module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauritz van Luijk, Alexander Stottmeister,
   Henrik Wilming, "Uniqueness of purifications is equivalent to Haag duality", arXiv:2509.12911
   (v1), https://arxiv.org/abs/2509.12911v1, DOI: https://doi.org/10.1103/d7nm-gx37. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Local Spin Algebras of Quantum Many-Body Systems

Formalization of the local spin algebra structure of Section 1.4 of van
Luijk, Stottmeister, and Wilming (`arXiv:2509.12911v1`):

* For a lattice $\Gamma$ of local $d$-dimensional quantum spins ($d \ge 1$), finitely excited
  configurations $\Omega = \Gamma \to_0 \mathrm{Fin}\,d$ span the reference Hilbert space
  $\mathcal{H}_{\mathrm{spin}} = \ell^2(\Omega, \mathbb{C})$.
* Operators with finite support in a finite region $\Lambda \subseteq \Gamma$ act on the
  $\Lambda$-coordinates and as the identity off $\Lambda$, forming the local unital
  $*$-subalgebra $\mathcal{A}_A \subseteq \mathcal{A}_\Gamma$ for any subsystem
  $A \subseteq \Gamma$.
* $\mathcal{A}_A$ satisfies isotony ($A_1 \subseteq A_2 \implies \mathcal{A}_{A_1} \le
  \mathcal{A}_{A_2}$), disjoint commutativity ($A_1 \cap A_2 = \emptyset \implies
  [\mathcal{A}_{A_1}, \mathcal{A}_{A_2}] = 0$), exhaustion by increasing finite subsets
  (`footnote 1`), and relative Haag duality at finite support
  ($\mathcal{A}_A' \cap \mathcal{A}_\Gamma = \mathcal{A}_B$ for any bipartition
  $\Gamma = A \sqcup B$).

## Main declarations

* `Papers.arxiv_2509_12911.SpinConfig`, `Papers.arxiv_2509_12911.SpinHilbert`,
  `Papers.arxiv_2509_12911.spinBasis`,
  `Papers.arxiv_2509_12911.HasFiniteSpinSupport`,
  `Papers.arxiv_2509_12911.localSpinStarSubalgebra`
* `Papers.arxiv_2509_12911.localSpinStarSubalgebra_mono`,
  `Papers.arxiv_2509_12911.localSpinStarSubalgebra_comm_of_disjoint`,
  `Papers.arxiv_2509_12911.localSpinStarSubalgebra_iSup_of_monotone`,
  `Papers.arxiv_2509_12911.localSpinStarSubalgebra_relCommutant_eq`
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct ENNReal lp ComplexOrder

namespace Papers.arxiv_2509_12911

section SpinLattice

variable (Γ : Type*) (d : ℕ) [NeZero d]

/-- Finitely excited spin configurations on a lattice `Γ` with local dimension `d ≥ 1`. -/
abbrev SpinConfig : Type _ := Γ →₀ Fin d

/-- Reference Hilbert space $\ell^2(\Gamma \to_0 \mathrm{Fin}\,d, \mathbb{C})$ of finitely
excited spin configurations on the lattice `Γ`. -/
abbrev SpinHilbert : Type _ := lp (fun _ : SpinConfig Γ d ↦ ℂ) 2

/-- Standard basis ket `|σ⟩ = lp.single 2 σ 1` in `SpinHilbert Γ d`. -/
noncomputable def spinBasis (σ : SpinConfig Γ d) : SpinHilbert Γ d := by
  classical exact lp.single 2 σ (1 : ℂ)

/-- Diagonal evaluation of `spinBasis Γ d`. -/
theorem spinBasis_apply_eq (σ : SpinConfig Γ d) : spinBasis Γ d σ σ = 1 := by
  classical
  simp [spinBasis]

/-- Off-diagonal evaluation of `spinBasis Γ d`. -/
theorem spinBasis_apply_ne {σ τ : SpinConfig Γ d} (h : τ ≠ σ) : spinBasis Γ d σ τ = 0 := by
  classical
  simpa [spinBasis] using
    lp.single_apply_ne (E := fun _ : SpinConfig Γ d ↦ ℂ) 2 σ (1 : ℂ) h

/-- Inner product of a vector `ψ : SpinHilbert Γ d` with `spinBasis Γ d σ` equals `ψ σ`. -/
@[simp]
theorem inner_spinBasis_left (σ : SpinConfig Γ d) (ψ : SpinHilbert Γ d) :
    ⟪spinBasis Γ d σ, ψ⟫_ℂ = ψ σ := by
  classical
  simpa [spinBasis] using
    lp.inner_single_left (𝕜 := ℂ) (G := fun _ : SpinConfig Γ d ↦ ℂ) σ (1 : ℂ) ψ

/-- Inner product of `spinBasis Γ d σ` with `ψ` equals `star (ψ σ)`. -/
@[simp]
theorem inner_spinBasis_right (σ : SpinConfig Γ d) (ψ : SpinHilbert Γ d) :
    ⟪ψ, spinBasis Γ d σ⟫_ℂ = star (ψ σ) := by
  rw [← inner_conj_symm, inner_spinBasis_left, RCLike.star_def]

/-- Orthonormality of `spinBasis Γ d`. -/
theorem inner_spinBasis_spinBasis [DecidableEq Γ] (σ τ : SpinConfig Γ d) :
    ⟪spinBasis Γ d σ, spinBasis Γ d τ⟫_ℂ = if σ = τ then 1 else 0 := by
  rw [inner_spinBasis_left]
  split_ifs with h
  · subst h; exact spinBasis_apply_eq Γ d _
  · exact spinBasis_apply_ne Γ d h

/-- A bounded operator `T` on `SpinHilbert Γ d` is **supported on a finite region `Λ : Finset Γ`**
if there exists a finite matrix `K : (Λ → Fin d) → (Λ → Fin d) → ℂ` such that for all
configurations `σ, τ : SpinConfig Γ d`, `⟪|σ⟩, T |τ⟩⟫` equals `K (σ|_Λ) (τ|_Λ)` when `σ` and `τ`
agree outside `Λ`, and `0` otherwise. -/
@[expose]
def HasFiniteSpinSupport (Λ : Finset Γ) (T : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) : Prop := by
  classical
  exact ∃ K : (Λ → Fin d) → (Λ → Fin d) → ℂ,
    ∀ σ τ : SpinConfig Γ d,
      ⟪spinBasis Γ d σ, T (spinBasis Γ d τ)⟫_ℂ =
        if (∀ x ∉ Λ, σ x = τ x) then
          K (fun x : Λ ↦ σ x) (fun x : Λ ↦ τ x) else 0

/-- Definitional unfolding of `HasFiniteSpinSupport`. -/
theorem hasFiniteSpinSupport_def (Λ : Finset Γ) (T : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) :
    HasFiniteSpinSupport Γ d Λ T = by
      classical
      exact (∃ K : (Λ → Fin d) → (Λ → Fin d) → ℂ,
        ∀ σ τ : SpinConfig Γ d,
          ⟪spinBasis Γ d σ, T (spinBasis Γ d τ)⟫_ℂ =
            if (∀ x ∉ Λ, σ x = τ x) then
              K (fun x : Λ ↦ σ x) (fun x : Λ ↦ τ x) else 0) := rfl

/-- The identity operator has empty spin support `∅`. -/
theorem hasFiniteSpinSupport_empty_one :
    HasFiniteSpinSupport Γ d ∅ (1 : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) := by
  classical
  refine ⟨fun _ _ ↦ 1, fun σ τ ↦ ?_⟩
  rw [one_apply_eq_self, inner_spinBasis_spinBasis]
  by_cases h1 : σ = τ
  · subst h1
    have h2 : ∀ x ∉ (∅ : Finset Γ), σ x = σ x := fun _ _ ↦ rfl
    rw [ite_eq_left_iff.mpr fun hp ↦ absurd rfl hp,
      ite_eq_left_iff.mpr fun hp ↦ absurd h2 hp]
  · have h2 : ¬ ∀ x ∉ (∅ : Finset Γ), σ x = τ x := fun hall ↦
      h1 (Finsupp.ext fun x ↦ hall x (Finset.notMem_empty x))
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h2]

/-- Finite spin support is monotone in the finite region `Λ : Finset Γ`. -/
theorem HasFiniteSpinSupport.mono {Λ₁ Λ₂ : Finset Γ} (hsub : Λ₁ ⊆ Λ₂)
    {T : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d} (hT : HasFiniteSpinSupport Γ d Λ₁ T) :
    HasFiniteSpinSupport Γ d Λ₂ T := by
  classical
  obtain ⟨K, hK⟩ := hT
  refine ⟨fun s t ↦ if (∀ x : Λ₂, x.1 ∉ Λ₁ → s x = t x) then
      K (fun x : Λ₁ ↦ s ⟨x.1, hsub x.2⟩) (fun x : Λ₁ ↦ t ⟨x.1, hsub x.2⟩) else 0,
    fun σ τ ↦ ?_⟩
  rw [hK σ τ]
  dsimp only
  by_cases h1 : ∀ x ∉ Λ₁, σ x = τ x
  · have h2 : ∀ x ∉ Λ₂, σ x = τ x := fun x hx ↦ h1 x fun hx1 ↦ hx (hsub hx1)
    have h3 : ∀ x : Λ₂, x.1 ∉ Λ₁ → σ x.1 = τ x.1 := fun x hx ↦ h1 x.1 hx
    rw [ite_eq_left_iff.mpr fun hp ↦ absurd h1 hp,
      ite_eq_left_iff.mpr fun hp ↦ absurd h2 hp,
      ite_eq_left_iff.mpr fun hp ↦ absurd h3 hp]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1]
    by_cases h2 : ∀ x ∉ Λ₂, σ x = τ x
    · have h3 : ¬ ∀ x : Λ₂, x.1 ∉ Λ₁ → σ x.1 = τ x.1 := by
        intro hall; apply h1; intro x hx1
        by_cases hx2 : x ∈ Λ₂
        · exact hall ⟨x, hx2⟩ hx1
        · exact h2 x hx2
      rw [ite_eq_left_iff.mpr fun hp ↦ absurd h2 hp,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp h3]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h2]

/-- Finite spin support is closed under scalar multiplication. -/
theorem HasFiniteSpinSupport.smul {Λ : Finset Γ} {T : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d}
    (hT : HasFiniteSpinSupport Γ d Λ T) (c : ℂ) :
    HasFiniteSpinSupport Γ d Λ (c • T) := by
  classical
  obtain ⟨K, hK⟩ := hT
  refine ⟨fun s t ↦ c * K s t, fun σ τ ↦ ?_⟩
  simp only [smul_apply, inner_smul_right, hK σ τ, mul_ite, mul_zero]

/-- Finite spin support is closed under addition (taking the union of supports). -/
theorem HasFiniteSpinSupport.add [DecidableEq Γ] {Λ₁ Λ₂ : Finset Γ}
    {T₁ T₂ : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d}
    (h₁ : HasFiniteSpinSupport Γ d Λ₁ T₁) (h₂ : HasFiniteSpinSupport Γ d Λ₂ T₂) :
    HasFiniteSpinSupport Γ d (Λ₁ ∪ Λ₂) (T₁ + T₂) := by
  classical
  obtain ⟨K₁, hK₁⟩ := HasFiniteSpinSupport.mono Γ d Finset.subset_union_left h₁
  obtain ⟨K₂, hK₂⟩ := HasFiniteSpinSupport.mono Γ d Finset.subset_union_right h₂
  refine ⟨fun s t ↦ K₁ s t + K₂ s t, fun σ τ ↦ ?_⟩
  simp only [add_apply, inner_add_right, hK₁ σ τ, hK₂ σ τ]
  split_ifs <;> ring

/-- Finite spin support is closed under adjoints. -/
theorem HasFiniteSpinSupport.star {Λ : Finset Γ} {T : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d}
    (hT : HasFiniteSpinSupport Γ d Λ T) :
    HasFiniteSpinSupport Γ d Λ (star T) := by
  classical
  obtain ⟨K, hK⟩ := hT
  refine ⟨fun s t ↦ (starRingEnd ℂ) (K t s), fun σ τ ↦ ?_⟩
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, hK τ σ]
  by_cases h : ∀ x ∉ Λ, σ x = τ x
  · have h' : ∀ x ∉ Λ, τ x = σ x := fun x hx ↦ (h x hx).symm
    rw [ite_eq_left_iff.mpr fun hp ↦ absurd h' hp,
      ite_eq_left_iff.mpr fun hp ↦ absurd h hp]
  · have h' : ¬ ∀ x ∉ Λ, τ x = σ x := fun hall ↦ h fun x hx ↦ (hall x hx).symm
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h',
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h, map_zero]

/-- Finite spin support is closed under operator multiplication (taking `Λ₁ ∪ Λ₂`). -/
theorem HasFiniteSpinSupport.mul [DecidableEq Γ] {Λ₁ Λ₂ : Finset Γ}
    {T₁ T₂ : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d}
    (h₁ : HasFiniteSpinSupport Γ d Λ₁ T₁) (h₂ : HasFiniteSpinSupport Γ d Λ₂ T₂) :
    HasFiniteSpinSupport Γ d (Λ₁ ∪ Λ₂) (T₁ * T₂) := by
  classical
  let Λ := Λ₁ ∪ Λ₂
  obtain ⟨K₁, hK₁⟩ := HasFiniteSpinSupport.mono Γ d Finset.subset_union_left h₁
  obtain ⟨K₂, hK₂⟩ := HasFiniteSpinSupport.mono Γ d Finset.subset_union_right h₂
  refine ⟨fun s t ↦ ∑ m : Λ → Fin d, K₁ s m * K₂ m t, fun σ τ ↦ ?_⟩
  rw [mul_apply_eq_comp, inner_spinBasis_left]
  let emb : (Λ → Fin d) → SpinConfig Γ d := fun m ↦
    Finsupp.onFinset (Λ ∪ τ.support)
      (fun x ↦ if hx : x ∈ Λ then m ⟨x, hx⟩ else τ x)
      (fun x hx ↦ by
        simp only [Finset.mem_union, Finsupp.mem_support_iff] at hx ⊢
        by_cases hxΛ : x ∈ Λ
        · exact Or.inl hxΛ
        · simp only [hxΛ, ↓reduceDIte] at hx; exact Or.inr hx)
  have hT₂_eq : T₂ (spinBasis Γ d τ) =
      ∑ m : Λ → Fin d, K₂ m (fun x : Λ ↦ τ x) • spinBasis Γ d (emb m) := by
    ext ρ
    rw [← inner_spinBasis_left, ← inner_spinBasis_left, hK₂ ρ τ, inner_sum]
    simp only [inner_smul_right, inner_spinBasis_spinBasis]
    by_cases hρ : ∀ x ∉ Λ, ρ x = τ x
    · rw [ite_eq_left_iff.mpr fun hp ↦ absurd hρ hp]
      have huniq : ∀ m : Λ → Fin d, (ρ = emb m) ↔ m = (fun x : Λ ↦ ρ x) := by
        intro m
        refine ⟨fun h ↦ funext fun x ↦ ?_, fun hm ↦ Finsupp.ext fun x ↦ ?_⟩
        · have := DFunLike.congr_fun h x.1
          dsimp [emb] at this
          simpa [x.2] using this.symm
        · subst hm; dsimp [emb]; by_cases hx : x ∈ Λ
          · simp [hx]
          · simp [hx, hρ x hx]
      simp only [huniq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rfl
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hρ]
      symm
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : ρ ≠ emb m := by
        intro heq; apply hρ; intro x hx
        have := DFunLike.congr_fun heq x
        dsimp [emb] at this
        simpa [hx] using this
      simp [hne]
  rw [hT₂_eq, map_sum, ← inner_spinBasis_left, inner_sum]
  simp only [map_smul, inner_smul_right]
  simp only [hK₁]
  by_cases hστ : ∀ x ∉ Λ, σ x = τ x
  · rw [ite_eq_left_iff.mpr fun hp ↦ absurd hστ hp]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hσm : ∀ x ∉ Λ, σ x = emb m x := fun x hx ↦ by
      dsimp [emb]; simp [hx, hστ x hx]
    have hemb : (fun x : Λ ↦ emb m x) = m := funext fun x ↦ by
      dsimp [emb]; simp [x.2]
    rw [ite_eq_left_iff.mpr fun hp ↦ absurd hσm hp, hemb, mul_comm]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hστ]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hσm : ¬ ∀ x ∉ Λ, σ x = emb m x := by
      intro hall; apply hστ; intro x hx
      have h1 := hall x hx
      dsimp [emb] at h1
      simpa [hx] using h1
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hσm, mul_zero]

/-- Operators with disjoint finite spin supports commute. -/
theorem commute_of_disjoint_hasFiniteSpinSupport {Λ₁ Λ₂ : Finset Γ} (hdisj : Disjoint Λ₁ Λ₂)
    {T₁ T₂ : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d}
    (h₁ : HasFiniteSpinSupport Γ d Λ₁ T₁) (h₂ : HasFiniteSpinSupport Γ d Λ₂ T₂) :
    T₁ * T₂ = T₂ * T₁ := by
  classical
  have hbasis : ∀ τ : SpinConfig Γ d,
      (T₁ * T₂) (spinBasis Γ d τ) = (T₂ * T₁) (spinBasis Γ d τ) := by
    intro τ
    ext σ
    rw [← inner_spinBasis_left, ← inner_spinBasis_left]
    obtain ⟨K₁, hK₁⟩ := h₁
    obtain ⟨K₂, hK₂⟩ := h₂
    let emb (Λ : Finset Γ) (m : Λ → Fin d) : SpinConfig Γ d :=
      Finsupp.onFinset (Λ ∪ τ.support)
        (fun x ↦ if hx : x ∈ Λ then m ⟨x, hx⟩ else τ x)
        (fun x hx ↦ by
          simp only [Finset.mem_union, Finsupp.mem_support_iff] at hx ⊢
          by_cases hxΛ : x ∈ Λ
          · exact Or.inl hxΛ
          · simp only [hxΛ, ↓reduceDIte] at hx; exact Or.inr hx)
    have expand (Λ : Finset Γ) (T : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d)
        (K : (Λ → Fin d) → (Λ → Fin d) → ℂ)
        (hK : ∀ a b, ⟪spinBasis Γ d a, T (spinBasis Γ d b)⟫_ℂ =
          if (∀ x ∉ Λ, a x = b x) then K (fun x : Λ ↦ a x) (fun x : Λ ↦ b x) else 0) :
        T (spinBasis Γ d τ) =
          ∑ m : Λ → Fin d, K m (fun x : Λ ↦ τ x) • spinBasis Γ d (emb Λ m) := by
      ext ρ
      rw [← inner_spinBasis_left, ← inner_spinBasis_left, hK ρ τ, inner_sum]
      simp only [inner_smul_right, inner_spinBasis_spinBasis]
      by_cases hρ : ∀ x ∉ Λ, ρ x = τ x
      · rw [ite_eq_left_iff.mpr fun hp ↦ absurd hρ hp]
        have huniq : ∀ m : Λ → Fin d, (ρ = emb Λ m) ↔ m = (fun x : Λ ↦ ρ x) := by
          intro m
          refine ⟨fun h ↦ funext fun x ↦ ?_, fun hm ↦ Finsupp.ext fun x ↦ ?_⟩
          · have := DFunLike.congr_fun h x.1
            dsimp [emb] at this
            simpa [x.2] using this.symm
          · subst hm; dsimp [emb]; by_cases hx : x ∈ Λ
            · simp [hx]
            · simp [hx, hρ x hx]
        simp only [huniq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hρ]
        symm
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hne : ρ ≠ emb Λ m := by
          intro heq; apply hρ; intro x hx
          have := DFunLike.congr_fun heq x
          dsimp [emb] at this
          simpa [hx] using this
        simp [hne]
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      expand Λ₂ T₂ K₂ hK₂, expand Λ₁ T₁ K₁ hK₁, map_sum, map_sum,
      inner_sum, inner_sum]
    simp only [map_smul, inner_smul_right, hK₁, hK₂]
    by_cases hστ : ∀ x ∉ Λ₁ ∪ Λ₂, σ x = τ x
    · have h1_term :
          ∑ m : Λ₂ → Fin d, K₂ m (fun x : Λ₂ ↦ τ x) *
            (if ∀ x ∉ Λ₁, σ x = emb Λ₂ m x then
              K₁ (fun x : Λ₁ ↦ σ x) (fun x : Λ₁ ↦ emb Λ₂ m x) else 0) =
          K₁ (fun x : Λ₁ ↦ σ x) (fun x : Λ₁ ↦ τ x) *
            K₂ (fun x : Λ₂ ↦ σ x) (fun x : Λ₂ ↦ τ x) := by
        have hcond : ∀ m : Λ₂ → Fin d,
            (∀ x ∉ Λ₁, σ x = emb Λ₂ m x) ↔ m = (fun x : Λ₂ ↦ σ x) := by
          intro m
          refine ⟨fun h ↦ funext fun x ↦ ?_, fun hm ↦ fun x hx ↦ ?_⟩
          · have hx1 : x.1 ∉ Λ₁ := Finset.disjoint_right.mp hdisj x.2
            have h1 := h x.1 hx1
            simpa [emb, x.2] using h1.symm
          · subst hm; by_cases hx2 : x ∈ Λ₂
            · simp [emb, hx2]
            · simp [emb, hx2, hστ x (by simp [hx, hx2])]
        simp only [hcond, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hemb1 : (fun x : Λ₁ ↦ emb Λ₂ (fun y : Λ₂ ↦ σ y) x) = (fun x : Λ₁ ↦ τ x) :=
          funext fun x ↦ by
            have hx2 : x.1 ∉ Λ₂ := Finset.disjoint_left.mp hdisj x.2
            simp [emb, hx2]
        rw [hemb1, mul_comm]
      have h2_term :
          ∑ m : Λ₁ → Fin d, K₁ m (fun x : Λ₁ ↦ τ x) *
            (if ∀ x ∉ Λ₂, σ x = emb Λ₁ m x then
              K₂ (fun x : Λ₂ ↦ σ x) (fun x : Λ₂ ↦ emb Λ₁ m x) else 0) =
          K₁ (fun x : Λ₁ ↦ σ x) (fun x : Λ₁ ↦ τ x) *
            K₂ (fun x : Λ₂ ↦ σ x) (fun x : Λ₂ ↦ τ x) := by
        have hcond : ∀ m : Λ₁ → Fin d,
            (∀ x ∉ Λ₂, σ x = emb Λ₁ m x) ↔ m = (fun x : Λ₁ ↦ σ x) := by
          intro m
          refine ⟨fun h ↦ funext fun x ↦ ?_, fun hm ↦ fun x hx ↦ ?_⟩
          · have hx2 : x.1 ∉ Λ₂ := Finset.disjoint_left.mp hdisj x.2
            have h1 := h x.1 hx2
            simpa [emb, x.2] using h1.symm
          · subst hm; by_cases hx1 : x ∈ Λ₁
            · simp [emb, hx1]
            · simp [emb, hx1, hστ x (by simp [hx1, hx])]
        simp only [hcond, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hemb2 : (fun x : Λ₂ ↦ emb Λ₁ (fun y : Λ₁ ↦ σ y) x) = (fun x : Λ₂ ↦ τ x) :=
          funext fun x ↦ by
            have hx1 : x.1 ∉ Λ₁ := Finset.disjoint_right.mp hdisj x.2
            simp [emb, hx1]
        rw [hemb2]
      rw [h1_term, h2_term]
    · have hz1 : ∑ m : Λ₂ → Fin d, K₂ m (fun x : Λ₂ ↦ τ x) *
          (if ∀ x ∉ Λ₁, σ x = emb Λ₂ m x then
            K₁ (fun x : Λ₁ ↦ σ x) (fun x : Λ₁ ↦ emb Λ₂ m x) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hnot : ¬ ∀ x ∉ Λ₁, σ x = emb Λ₂ m x := by
          intro hall; apply hστ; intro x hx
          simp only [Finset.mem_union, not_or] at hx
          have h1 := hall x hx.1
          simpa [emb, hx.2] using h1
        simp [hnot]
      have hz2 : ∑ m : Λ₁ → Fin d, K₁ m (fun x : Λ₁ ↦ τ x) *
          (if ∀ x ∉ Λ₂, σ x = emb Λ₁ m x then
            K₂ (fun x : Λ₂ ↦ σ x) (fun x : Λ₂ ↦ emb Λ₁ m x) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hnot : ¬ ∀ x ∉ Λ₂, σ x = emb Λ₁ m x := by
          intro hall; apply hστ; intro x hx
          simp only [Finset.mem_union, not_or] at hx
          have h1 := hall x hx.2
          simpa [emb, hx.1] using h1
        simp [hnot]
      rw [hz1, hz2]
  have hdense : DenseRange (Finsupp.linearCombination ℂ (spinBasis Γ d)) := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]; intro ψ
    rw [Metric.mem_closure_iff]; intro ε hε
    have hlim := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ψ
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim ε hε)
    let c : SpinConfig Γ d →₀ ℂ :=
      Finsupp.onFinset s (fun σ ↦ if σ ∈ s then ψ σ else 0) (fun σ hσ ↦ by
        by_cases h : σ ∈ s
        · exact h
        · simp [h] at hσ)
    refine ⟨Finsupp.linearCombination ℂ (spinBasis Γ d) c, ⟨c, rfl⟩, ?_⟩
    have hsum_eq :
        Finsupp.linearCombination ℂ (spinBasis Γ d) c = ∑ σ ∈ s, lp.single 2 σ (ψ σ) := by
      rw [Finsupp.linearCombination_apply]
      dsimp [c]
      rw [Finsupp.onFinset_sum (g := fun σ a ↦ a • spinBasis Γ d σ)
        (fun σ hσ ↦ by
          by_cases h : σ ∈ s
          · exact h
          · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hσ)
        (fun _ ↦ zero_smul _ _)]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      simp only [hσ, ↓reduceIte]
      ext ρ
      rw [← inner_spinBasis_left, inner_smul_right, inner_spinBasis_left]
      by_cases hρσ : ρ = σ
      · subst hρσ; rw [spinBasis_apply_eq Γ d, mul_one]; simp
      · rw [spinBasis_apply_ne Γ d hρσ, mul_zero]
        exact (lp.single_apply_ne (E := fun _ : SpinConfig Γ d ↦ ℂ) 2 σ (ψ σ) hρσ).symm
    rw [hsum_eq, dist_comm]; exact hs s le_rfl
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  exact congrFun (hdense.equalizer (T₁ * T₂).continuous (T₂ * T₁).continuous
    (funext fun c ↦ by
      simp only [Function.comp_apply, Finsupp.linearCombination_apply, map_finsuppSum,
        map_smul, hbasis])) ψ

/-- The unital `⋆`-subalgebra $\mathcal{A}_A \subseteq \mathcal{B}(\mathcal{H}_{\mathrm{spin}})$
of operators with finite support contained in a subsystem $A \subseteq \Gamma$. -/
@[expose] noncomputable def localSpinStarSubalgebra [DecidableEq Γ] (A : Set Γ) :
    StarSubalgebra ℂ (SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) where
  carrier := {T | ∃ Λ : Finset Γ, (Λ : Set Γ) ⊆ A ∧ HasFiniteSpinSupport Γ d Λ T}
  mul_mem' := fun ⟨Λ₁, hA₁, h₁⟩ ⟨Λ₂, hA₂, h₂⟩ ↦
    ⟨Λ₁ ∪ Λ₂, by rw [Finset.coe_union]; exact Set.union_subset hA₁ hA₂,
      HasFiniteSpinSupport.mul Γ d h₁ h₂⟩
  one_mem' := ⟨∅, by simp, hasFiniteSpinSupport_empty_one Γ d⟩
  add_mem' := fun ⟨Λ₁, hA₁, h₁⟩ ⟨Λ₂, hA₂, h₂⟩ ↦
    ⟨Λ₁ ∪ Λ₂, by rw [Finset.coe_union]; exact Set.union_subset hA₁ hA₂,
      HasFiniteSpinSupport.add Γ d h₁ h₂⟩
  zero_mem' := ⟨∅, by simp, by
    simpa using HasFiniteSpinSupport.smul Γ d (hasFiniteSpinSupport_empty_one Γ d) 0⟩
  algebraMap_mem' c := ⟨∅, by simp, by
    rw [Algebra.algebraMap_eq_smul_one]
    exact HasFiniteSpinSupport.smul Γ d (hasFiniteSpinSupport_empty_one Γ d) c⟩
  star_mem' := fun ⟨Λ, hA, h⟩ ↦ ⟨Λ, hA, HasFiniteSpinSupport.star Γ d h⟩

/-- Membership in `localSpinStarSubalgebra Γ d A`. -/
@[simp, grind =]
theorem mem_localSpinStarSubalgebra_iff [DecidableEq Γ] {A : Set Γ}
    {T : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d} :
    T ∈ localSpinStarSubalgebra Γ d A ↔
      ∃ Λ : Finset Γ, (Λ : Set Γ) ⊆ A ∧ HasFiniteSpinSupport Γ d Λ T := Iff.rfl

/-- **Isotony (monotonicity)** of local spin algebras: $A_1 \subseteq A_2 \implies
\mathcal{A}_{A_1} \le \mathcal{A}_{A_2}$. -/
theorem localSpinStarSubalgebra_mono [DecidableEq Γ] {A₁ A₂ : Set Γ} (hsub : A₁ ⊆ A₂) :
    localSpinStarSubalgebra Γ d A₁ ≤ localSpinStarSubalgebra Γ d A₂ :=
  fun _ ⟨Λ, hA₁, hΛ⟩ ↦ ⟨Λ, hA₁.trans hsub, hΛ⟩

/-- **Disjoint commutativity**: if $A_1 \cap A_2 = \emptyset$, then $\mathcal{A}_{A_1}$ and
$\mathcal{A}_{A_2}$ commute elementwise. -/
theorem localSpinStarSubalgebra_comm_of_disjoint [DecidableEq Γ] {A₁ A₂ : Set Γ}
    (hdisj : Disjoint A₁ A₂) {T₁ T₂ : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d}
    (h₁ : T₁ ∈ localSpinStarSubalgebra Γ d A₁) (h₂ : T₂ ∈ localSpinStarSubalgebra Γ d A₂) :
    T₁ * T₂ = T₂ * T₁ := by
  obtain ⟨Λ₁, hA₁, hΛ₁⟩ := h₁
  obtain ⟨Λ₂, hA₂, hΛ₂⟩ := h₂
  exact commute_of_disjoint_hasFiniteSpinSupport Γ d
    (Finset.disjoint_coe.mp (hdisj.mono hA₁ hA₂)) hΛ₁ hΛ₂

/-- **Exhaustion by increasing finite/local subsets**: if $B = \bigcup_{k : \mathbb{N}} B_k$ for a
monotone family $B_0 \subseteq B_1 \subseteq \dots$, then
$\mathcal{A}_B = \bigsqcup_{k : \mathbb{N}} \mathcal{A}_{B_k}$. -/
theorem localSpinStarSubalgebra_iSup_of_monotone [DecidableEq Γ] {B : ℕ → Set Γ}
    (hmono : Monotone B) :
    localSpinStarSubalgebra Γ d (⋃ k : ℕ, B k) =
      ⨆ k : ℕ, localSpinStarSubalgebra Γ d (B k) := by
  classical
  refine le_antisymm ?_ (iSup_le fun k ↦ localSpinStarSubalgebra_mono Γ d (Set.subset_iUnion B k))
  rintro T ⟨Λ, hΛ_sub, hT⟩
  have hex : ∀ x ∈ Λ, ∃ k : ℕ, x ∈ B k := fun x hx ↦ Set.mem_iUnion.mp (hΛ_sub hx)
  choose idx hidx using hex
  let N : ℕ := Λ.sup fun x ↦ if hx : x ∈ Λ then idx x hx else 0
  have hΛ_N : (Λ : Set Γ) ⊆ B N := fun x hx ↦ by
    have hle : idx x hx ≤ N := by
      have := Finset.le_sup (f := fun y ↦ if hy : y ∈ Λ then idx y hy else 0) hx
      split_ifs at this with hy
      · exact this
      · exact absurd hx hy
    exact hmono hle (hidx x hx)
  exact le_iSup (fun k ↦ localSpinStarSubalgebra Γ d (B k)) N ⟨Λ, hΛ_N, hT⟩

/-- **Relative Haag duality at finite support**: for any bipartition $\Gamma = A \sqcup B$
(`Disjoint A B` and `A ∪ B = Set.univ`), an operator $T \in \mathcal{A}_\Gamma$ commutes with
$\mathcal{A}_A$ if and only if $T \in \mathcal{A}_B$. -/
theorem localSpinStarSubalgebra_relCommutant_eq [DecidableEq Γ] {A B : Set Γ}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ) :
    (localSpinStarSubalgebra Γ d A : Set (SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d)).centralizer ∩
        (localSpinStarSubalgebra Γ d Set.univ : Set (SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d)) =
      (localSpinStarSubalgebra Γ d B : Set (SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d)) := by
  classical
  refine Set.Subset.antisymm ?_ fun T hTB ↦ ⟨fun a ha ↦ ?_,
    localSpinStarSubalgebra_mono Γ d (Set.subset_univ B) hTB⟩
  · rintro T ⟨hcommA, ⟨Λ, -, hT⟩⟩
    obtain ⟨K, hK⟩ := hT
    let Λ_B : Finset Γ := Λ.filter (· ∈ B)
    refine ⟨Λ_B, fun x hx ↦ (Finset.mem_filter.mp hx).2, ?_⟩
    let pad (s : Λ_B → Fin d) : Λ → Fin d := fun x ↦
      if hx : x.1 ∈ B then s ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩ else 0
    refine ⟨fun s t ↦ K (pad s) (pad t), fun σ τ ↦ ?_⟩
    rw [hK σ τ]
    by_cases hB_out : ∀ x ∉ Λ_B, σ x = τ x
    · have hΛ_out : ∀ x ∉ Λ, σ x = τ x := fun x hx ↦
        hB_out x (fun hxB ↦ hx (Finset.mem_filter.mp hxB).1)
      rw [ite_eq_left_iff.mpr fun hp ↦ absurd hΛ_out hp,
        ite_eq_left_iff.mpr fun hp ↦ absurd hB_out hp]
      have hagree_A : ∀ x : Λ, x.1 ∉ B → σ x.1 = τ x.1 := fun x hxB ↦
        hB_out x.1 (fun hx_filt ↦ hxB (Finset.mem_filter.mp hx_filt).2)
      let Λ_A : Finset Γ := Λ.filter (· ∈ A)
      let σ_A : Λ_A → Fin d := fun x ↦ σ x.1
      let swap_A (u : Λ_A → Fin d) : Λ_A → Fin d :=
        if u = σ_A then 0 else if u = 0 then σ_A else u
      have hswap_invol : ∀ u, swap_A (swap_A u) = u := fun u ↦ by
        dsimp [swap_A]; split_ifs with h1 h2 h3 <;> simp_all
      let actConfig (c : SpinConfig Γ d) : SpinConfig Γ d :=
        Finsupp.onFinset (Λ_A ∪ c.support)
          (fun x ↦ if hx : x ∈ Λ_A then
            swap_A (fun y : Λ_A ↦ c y.1) ⟨x, hx⟩ else c x)
          (fun x hx ↦ by
            simp only [Finset.mem_union, Finsupp.mem_support_iff] at hx ⊢
            by_cases hxA : x ∈ Λ_A
            · exact Or.inl hxA
            · simp only [hxA, ↓reduceDIte] at hx; exact Or.inr hx)
      have hact_invol : ∀ c : SpinConfig Γ d, actConfig (actConfig c) = c := fun c ↦ by
        ext x; by_cases hx : x ∈ Λ_A
        · have hsub : (fun y : Λ_A ↦ actConfig c y.1) = swap_A (fun y : Λ_A ↦ c y.1) :=
            funext fun y ↦ by simp [actConfig, y.2]
          simp [actConfig, hx, hswap_invol]
        · simp [actConfig, hx]
      have hmem_act : ∀ ψ : SpinHilbert Γ d,
          Memℓp (fun c ↦ ψ (actConfig c)) 2 := fun ψ ↦
        memℓp_gen' (C := ‖ψ‖ ^ (2 : ℝ≥0∞).toReal) fun s ↦ by
          have hinj : Set.InjOn actConfig (s : Set (SpinConfig Γ d)) :=
            (Function.Involutive.injective hact_invol).injOn
          have heq_sum : ∑ c ∈ s.image actConfig, ‖ψ c‖ ^ (2 : ℝ≥0∞).toReal =
              ∑ c ∈ s, ‖ψ (actConfig c)‖ ^ (2 : ℝ≥0∞).toReal :=
            Finset.sum_image hinj
          rw [← heq_sum]
          exact lp.sum_rpow_le_norm_rpow (by norm_num) ψ _
      let W_A_lin : SpinHilbert Γ d →ₗ[ℂ] SpinHilbert Γ d :=
        { toFun := fun ψ ↦ ⟨fun c ↦ ψ (actConfig c), hmem_act ψ⟩
          map_add' := fun _ _ ↦ by ext c; rfl
          map_smul' := fun _ _ ↦ by ext c; rfl }
      let W_A : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d :=
        W_A_lin.mkContinuous 1 fun ψ ↦ by
          rw [one_mul]
          refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg ψ) fun s ↦ ?_
          have hinj : Set.InjOn actConfig (s : Set (SpinConfig Γ d)) :=
            (Function.Involutive.injective hact_invol).injOn
          have heq_sum : ∑ c ∈ s.image actConfig, ‖ψ c‖ ^ (2 : ℝ≥0∞).toReal =
              ∑ c ∈ s, ‖(W_A_lin ψ) c‖ ^ (2 : ℝ≥0∞).toReal :=
            Finset.sum_image hinj
          rw [← heq_sum]
          exact lp.sum_rpow_le_norm_rpow (by norm_num) ψ _
      have hW_basis : ∀ c : SpinConfig Γ d,
          W_A (spinBasis Γ d c) = spinBasis Γ d (actConfig c) := by
        intro c; ext z
        change spinBasis Γ d c (actConfig z) = spinBasis Γ d (actConfig c) z
        by_cases hz : actConfig z = c
        · have hzc : z = actConfig c := by rw [← hz, hact_invol]
          subst hzc; rw [hact_invol, spinBasis_apply_eq, spinBasis_apply_eq]
        · have hzc : z ≠ actConfig c := fun h ↦ hz (by rw [h, hact_invol])
          rw [spinBasis_apply_ne Γ d hz, spinBasis_apply_ne Γ d hzc]
      have hWA_supp : HasFiniteSpinSupport Γ d Λ_A W_A := by
        refine ⟨fun u v ↦ if u = swap_A v then 1 else 0, fun a b ↦ ?_⟩
        dsimp only
        rw [hW_basis, inner_spinBasis_spinBasis]
        by_cases h_out : ∀ x ∉ Λ_A, a x = b x
        · have heq_iff :
              (a = actConfig b) ↔ (fun x : Λ_A ↦ a x) = swap_A (fun x : Λ_A ↦ b x) := by
            refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ Finsupp.ext fun x ↦ ?_⟩
            · have := DFunLike.congr_fun h x.1; simpa [actConfig, x.2] using this
            · by_cases hx : x ∈ Λ_A
              · have := congrFun h ⟨x, hx⟩; simpa [actConfig, hx] using this
              · simp [actConfig, hx, h_out x hx]
          rw [ite_eq_left_iff.mpr fun hp ↦ absurd h_out hp]
          by_cases h1 : a = actConfig b
          · have h2 := heq_iff.mp h1
            rw [ite_eq_left_iff.mpr fun hp ↦ absurd h1 hp,
              ite_eq_left_iff.mpr fun hp ↦ absurd h2 hp]
          · have h2 : (fun x : Λ_A ↦ a x) ≠ swap_A (fun x : Λ_A ↦ b x) :=
              fun h ↦ h1 (heq_iff.mpr h)
            rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1,
              ite_eq_right_iff.mpr fun hp ↦ absurd hp h2]
        · have hne : a ≠ actConfig b := fun h ↦ h_out fun x hx ↦ by
            have := DFunLike.congr_fun h x; simpa [actConfig, hx] using this
          rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h_out,
            ite_eq_right_iff.mpr fun hp ↦ absurd hp hne]
      have hWA_mem : W_A ∈ localSpinStarSubalgebra Γ d A :=
        ⟨Λ_A, fun x hx ↦ (Finset.mem_filter.mp hx).2, hWA_supp⟩
      have hcomm_WA : W_A * T = T * W_A := hcommA W_A hWA_mem
      have hinner_eq := congrArg (fun L : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d ↦
          ⟪spinBasis Γ d (actConfig σ), L (spinBasis Γ d τ)⟫_ℂ) hcomm_WA
      rw [mul_apply_eq_comp, mul_apply_eq_comp] at hinner_eq
      have hWA_adj : (W_A†) (spinBasis Γ d (actConfig σ)) = spinBasis Γ d σ := by
        ext z
        rw [← inner_spinBasis_left, ContinuousLinearMap.adjoint_inner_right,
          hW_basis, inner_spinBasis_spinBasis]
        split_ifs with hzs
        · have hzs' : z = σ := Function.Involutive.injective hact_invol hzs
          subst hzs'; exact (spinBasis_apply_eq Γ d _).symm
        · exact (spinBasis_apply_ne Γ d fun h ↦ hzs (congrArg actConfig h)).symm
      rw [← ContinuousLinearMap.adjoint_inner_left, hWA_adj, hW_basis,
        hK σ τ, hK (actConfig σ) (actConfig τ)] at hinner_eq
      have hact_out : ∀ x ∉ Λ, actConfig σ x = actConfig τ x := fun x hx ↦ by
        have hxA : x ∉ Λ_A := fun h ↦ hx (Finset.mem_filter.mp h).1
        simp [actConfig, hxA, hΛ_out x hx]
      rw [ite_eq_left_iff.mpr fun hp ↦ absurd hΛ_out hp,
        ite_eq_left_iff.mpr fun hp ↦ absurd hact_out hp] at hinner_eq
      have hact_σ_eq : (fun x : Λ ↦ actConfig σ x) = pad (fun x : Λ_B ↦ σ x) := by
        ext x
        by_cases hxB : x.1 ∈ B
        · have hxA : x.1 ∉ Λ_A := fun h ↦
            Set.disjoint_left.mp hdisj (Finset.mem_filter.mp h).2 hxB
          simp [actConfig, pad, hxB, hxA]
        · have hxA : x.1 ∈ A := by
            have := huniv ▸ Set.mem_univ x.1
            exact (Set.mem_union _ _ _).mp this |>.resolve_right hxB
          have hxΛA : x.1 ∈ Λ_A := Finset.mem_filter.mpr ⟨x.2, hxA⟩
          have hsub : (fun y : Λ_A ↦ σ y.1) = σ_A := rfl
          simp [actConfig, pad, hxB, hxΛA, hsub, swap_A]
      have hact_τ_eq : (fun x : Λ ↦ actConfig τ x) = pad (fun x : Λ_B ↦ τ x) := by
        ext x
        by_cases hxB : x.1 ∈ B
        · have hxA : x.1 ∉ Λ_A := fun h ↦
            Set.disjoint_left.mp hdisj (Finset.mem_filter.mp h).2 hxB
          simp [actConfig, pad, hxB, hxA]
        · have hxA : x.1 ∈ A := by
            have := huniv ▸ Set.mem_univ x.1
            exact (Set.mem_union _ _ _).mp this |>.resolve_right hxB
          have hxΛA : x.1 ∈ Λ_A := Finset.mem_filter.mpr ⟨x.2, hxA⟩
          have hsub : (fun y : Λ_A ↦ τ y.1) = σ_A :=
            funext fun y ↦ (hagree_A ⟨y.1, (Finset.mem_filter.mp y.2).1⟩
              (fun hyB ↦ Set.disjoint_left.mp hdisj (Finset.mem_filter.mp y.2).2 hyB)).symm
          simp [actConfig, pad, hxB, hxΛA, hsub, swap_A]
      rwa [hact_σ_eq, hact_τ_eq] at hinner_eq
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hB_out]
      by_cases hΛ_out : ∀ x ∉ Λ, σ x = τ x
      · rw [ite_eq_left_iff.mpr fun hp ↦ absurd hΛ_out hp]
        obtain ⟨x₀, hx₀_not_B, hne₀⟩ : ∃ x₀, x₀ ∉ Λ_B ∧ σ x₀ ≠ τ x₀ := by
          by_contra hall; push Not at hall; exact hB_out hall
        have hx₀_Λ : x₀ ∈ Λ := by
          by_contra hnot; exact hne₀ (hΛ_out x₀ hnot)
        have hx₀_not_B' : x₀ ∉ B := fun h ↦ hx₀_not_B (Finset.mem_filter.mpr ⟨hx₀_Λ, h⟩)
        have hx₀_A : x₀ ∈ A := by
          have := huniv ▸ Set.mem_univ x₀
          exact (Set.mem_union _ _ _).mp this |>.resolve_right hx₀_not_B'
        have hmem_Q₀ : ∀ ψ : SpinHilbert Γ d,
            Memℓp (fun c ↦ if c x₀ = σ x₀ then ψ c else 0) 2 := fun ψ ↦
          memℓp_gen' (C := ‖ψ‖ ^ (2 : ℝ≥0∞).toReal) fun s ↦ by
            calc ∑ c ∈ s, ‖if c x₀ = σ x₀ then ψ c else 0‖ ^ (2 : ℝ≥0∞).toReal
                ≤ ∑ c ∈ s, ‖ψ c‖ ^ (2 : ℝ≥0∞).toReal := by
                    refine Finset.sum_le_sum fun c _ ↦ ?_
                    split_ifs <;> simp
              _ ≤ ‖ψ‖ ^ (2 : ℝ≥0∞).toReal :=
                    lp.sum_rpow_le_norm_rpow (by norm_num) ψ _
        let Q₀_lin : SpinHilbert Γ d →ₗ[ℂ] SpinHilbert Γ d :=
          { toFun := fun ψ ↦ ⟨fun c ↦ if c x₀ = σ x₀ then ψ c else 0, hmem_Q₀ ψ⟩
            map_add' := fun ψ₁ ψ₂ ↦ by
              ext c
              change (if c x₀ = σ x₀ then (ψ₁ + ψ₂) c else 0) =
                (if c x₀ = σ x₀ then ψ₁ c else 0) + (if c x₀ = σ x₀ then ψ₂ c else 0)
              split_ifs <;> simp
            map_smul' := fun r ψ ↦ by
              ext c
              change (if c x₀ = σ x₀ then (r • ψ) c else 0) =
                r • (if c x₀ = σ x₀ then ψ c else 0)
              split_ifs <;> simp }
        let Q₀ : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d :=
          Q₀_lin.mkContinuous 1 fun ψ ↦ by
            rw [one_mul]
            refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg ψ) fun s ↦ ?_
            calc ∑ c ∈ s, ‖(Q₀_lin ψ) c‖ ^ (2 : ℝ≥0∞).toReal
                ≤ ∑ c ∈ s, ‖ψ c‖ ^ (2 : ℝ≥0∞).toReal := by
                    refine Finset.sum_le_sum fun c _ ↦ ?_
                    dsimp [Q₀_lin]
                    split_ifs <;> simp
              _ ≤ ‖ψ‖ ^ (2 : ℝ≥0∞).toReal :=
                    lp.sum_rpow_le_norm_rpow (by norm_num) ψ _
        have hQ₀_basis : ∀ c : SpinConfig Γ d,
            Q₀ (spinBasis Γ d c) = if c x₀ = σ x₀ then spinBasis Γ d c else 0 := by
          intro c
          split_ifs with hc
          · ext z
            change (if z x₀ = σ x₀ then spinBasis Γ d c z else 0) = spinBasis Γ d c z
            split_ifs with hz
            · rfl
            · have hzc : z ≠ c := fun h ↦ hz (h ▸ hc)
              exact (spinBasis_apply_ne Γ d hzc).symm
          · ext z
            change (if z x₀ = σ x₀ then spinBasis Γ d c z else 0) = 0
            split_ifs with hz
            · have hzc : z ≠ c := fun h ↦ hc (h ▸ hz)
              exact spinBasis_apply_ne Γ d hzc
            · rfl
        have hQ₀_supp : HasFiniteSpinSupport Γ d {x₀} Q₀ := by
          refine ⟨fun u v ↦ if u ⟨x₀, Finset.mem_singleton_self x₀⟩ = σ x₀ ∧
              v ⟨x₀, Finset.mem_singleton_self x₀⟩ = σ x₀ then 1 else 0,
            fun a b ↦ ?_⟩
          dsimp only
          rw [hQ₀_basis]
          by_cases h_out : ∀ x ∉ ({x₀} : Finset Γ), a x = b x
          · rw [ite_eq_left_iff.mpr fun hp ↦ absurd h_out hp]
            by_cases hb : b x₀ = σ x₀
            · rw [ite_eq_left_iff.mpr fun hp ↦ absurd hb hp, inner_spinBasis_spinBasis]
              by_cases ha : a x₀ = σ x₀
              · have hab : a = b := Finsupp.ext fun x ↦ by
                  by_cases hx : x = x₀
                  · subst hx; rw [ha, hb]
                  · exact h_out x (by simp [hx])
                rw [ite_eq_left_iff.mpr fun hp ↦ absurd hab hp,
                  ite_eq_left_iff.mpr fun hp ↦ absurd ⟨ha, hb⟩ hp]
              · have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
                rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hab,
                  ite_eq_right_iff.mpr fun hp ↦ absurd hp.1 ha]
            · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hb, inner_zero_right,
                ite_eq_right_iff.mpr fun hp ↦ absurd hp.2 hb]
          · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h_out]
            by_cases hb : b x₀ = σ x₀
            · rw [ite_eq_left_iff.mpr fun hp ↦ absurd hb hp, inner_spinBasis_spinBasis]
              have hab : a ≠ b := fun h ↦ h_out fun x _ ↦ DFunLike.congr_fun h x
              rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hab]
            · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hb, inner_zero_right]
        have hQ₀_mem : Q₀ ∈ localSpinStarSubalgebra Γ d A :=
          ⟨{x₀}, by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hx₀_A, hQ₀_supp⟩
        have hcomm_Q₀ := congrArg (fun L : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d ↦
            ⟪spinBasis Γ d σ, L (spinBasis Γ d τ)⟫_ℂ) (hcommA Q₀ hQ₀_mem)
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hQ₀_basis τ,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp hne₀.symm, map_zero, inner_zero_right,
          ← ContinuousLinearMap.adjoint_inner_left] at hcomm_Q₀
        have hQ₀_sa : Q₀† = Q₀ := by
          ext ψ z
          rw [← inner_spinBasis_left, ContinuousLinearMap.adjoint_inner_right, hQ₀_basis]
          split_ifs with hz
          · rw [inner_spinBasis_left]; dsimp [Q₀, Q₀_lin]; simp [hz]
          · rw [inner_zero_left]; dsimp [Q₀, Q₀_lin]; simp [hz]
        rw [hQ₀_sa, hQ₀_basis σ] at hcomm_Q₀
        simp only [↓reduceIte] at hcomm_Q₀
        rw [hK σ τ, ite_eq_left_iff.mpr fun hp ↦ absurd hΛ_out hp] at hcomm_Q₀
        exact hcomm_Q₀
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hΛ_out]
  · exact localSpinStarSubalgebra_comm_of_disjoint Γ d hdisj ha hTB

end SpinLattice

end Papers.arxiv_2509_12911
