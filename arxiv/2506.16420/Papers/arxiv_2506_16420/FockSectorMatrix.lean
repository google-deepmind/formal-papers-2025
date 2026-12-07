module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2506_16420.FockParityBasis
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `S_z = 0` Sector Subspace, Parity-Block Hamiltonian Matrices, and Zero-Order Spectrum

Formalizes invariance of `szZeroSubspace Np Nb` under `\widehat{H}_\eta`, the Hermitian
parity-sector matrices `fciPlusMatrix` / `fciMinusMatrix`, their real-analyticity and
`\eta = 0` derivatives, eigenvector lifting maps `fciPlusLift` / `fciMinusLift`, and
nondegeneracy of the zero-order ground, singlet, and triplet eigenvalues under Assumption `(H)`
(`arXiv:2506.16420v2`, Section 4.1 lines 697–736 and Appendix A.1 lines 1016–1035) under standard
Lean axioms.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.1
  (lines 697–736) and Appendix A.1 (lines 1016–1035).

## Formalization Notes

None.
-/
public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix
open scoped Matrix.Norms.Frobenius Topology

private theorem inv_sqrt_two_sq_mul_two :
    (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) * 2 = 1 := by
  have hc : (1 / Real.sqrt 2 : ℂ) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
  have hsq : starRingEnd ℂ (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  rw [hc, Complex.conj_ofReal] at hsq; rw [← hc] at hsq; rw [hsq]; norm_num

/-! ### 1. `S_z = 0` Invariant Subspace and Parity Spanning -/

/-- The `S_z = 0, N = 2 N_p` configuration subspace spanned by `configDet`. -/
def szZeroSubspace (Np Nb : ℕ) : Submodule ℂ (FermionFockSpace Nb) :=
  Submodule.span ℂ (Set.range (configDet (Np := Np) (Nb := Nb)))

theorem szZeroSubspace_def (Np Nb : ℕ) :
    szZeroSubspace Np Nb = Submodule.span ℂ (Set.range (configDet (Np := Np) (Nb := Nb))) := by
  rfl

private def spinCount {Nb : ℕ} (σ : Bool) (s : Finset (SpinOrbital Nb)) : ℕ :=
  (s.filter fun p ↦ (ofLex p).2 = σ).card

private theorem spinCount_configSpinSet {Np Nb : ℕ} (c : SzZeroConfig Np Nb) (σ : Bool) :
    spinCount σ (configSpinSet c) = Np := by
  have himg : ∀ S : Finset (Fin Nb),
      ((S.image fun i ↦ toLex (i, σ)).card) = S.card := fun S ↦
    Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst (toLex.injective h)
  cases σ
  · have h : (configSpinSet c).filter (fun p ↦ (ofLex p).2 = false) =
        c.1.1.image (fun i ↦ toLex (i, false)) := by
      ext p; obtain ⟨⟨k, τ⟩, rfl⟩ := toLex.surjective p; cases τ <;> simp [mem_configSpinSet]
    rw [spinCount, h, himg, c.1.2]
  · have h : (configSpinSet c).filter (fun p ↦ (ofLex p).2 = true) =
        c.2.1.image (fun i ↦ toLex (i, true)) := by
      ext p; obtain ⟨⟨k, τ⟩, rfl⟩ := toLex.surjective p; cases τ <;> simp [mem_configSpinSet]
    rw [spinCount, h, himg, c.2.2]

private theorem spinCount_erase {Nb : ℕ} {s : Finset (SpinOrbital Nb)} {k : Fin Nb} {σ τ : Bool}
    (hm : toLex (k, σ) ∈ s) :
    spinCount τ (s.erase (toLex (k, σ))) + (if σ = τ then 1 else 0) = spinCount τ s := by
  rw [spinCount, spinCount, Finset.filter_erase]; split_ifs with hστ
  · subst hστ; exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hm, rfl⟩)
  · have hnm : toLex (k, σ) ∉ s.filter fun p ↦ (ofLex p).2 = τ := fun h ↦
      hστ (Finset.mem_filter.mp h).2
    rw [add_zero, Finset.erase_eq_of_notMem hnm]

private theorem spinCount_insert {Nb : ℕ} {s : Finset (SpinOrbital Nb)} {k : Fin Nb} {σ τ : Bool}
    (hm : toLex (k, σ) ∉ s) :
    spinCount τ (insert (toLex (k, σ)) s) = spinCount τ s + (if σ = τ then 1 else 0) := by
  rw [spinCount, spinCount, Finset.filter_insert]; by_cases hστ : σ = τ
  · subst hστ; simp [Finset.card_insert_of_notMem (fun h ↦ hm (Finset.mem_filter.mp h).1)]
  · simp [hστ]

private theorem slaterDet_mem_szZeroSubspace {Np Nb : ℕ} {s : Finset (SpinOrbital Nb)}
    (hα : spinCount false s = Np) (hβ : spinCount true s = Np) :
    slaterDet s ∈ szZeroSubspace Np Nb := by
  let Sα := (s.filter fun p ↦ (ofLex p).2 = false).image fun p ↦ (ofLex p).1
  let Sβ := (s.filter fun p ↦ (ofLex p).2 = true).image fun p ↦ (ofLex p).1
  have inj : ∀ b : Bool, Set.InjOn (fun p : SpinOrbital Nb ↦ (ofLex p).1)
      (s.filter fun p ↦ (ofLex p).2 = b) := fun _ _ h1 _ h2 he ↦
    toLex.symm.injective (Prod.ext he ((Finset.mem_filter.mp h1).2.trans
      (Finset.mem_filter.mp h2).2.symm))
  let c : SzZeroConfig Np Nb :=
    (⟨Sα, (Finset.card_image_of_injOn (inj false)).trans hα⟩,
     ⟨Sβ, (Finset.card_image_of_injOn (inj true)).trans hβ⟩)
  have heq : configSpinSet c = s := by
    ext p; obtain ⟨⟨k, τ⟩, rfl⟩ := toLex.surjective p
    cases τ <;> simp [c, Sα, Sβ, mem_configSpinSet]
  rw [show slaterDet s = configDet c by rw [configDet_def, heq], szZeroSubspace_def]
  exact Submodule.subset_span ⟨c, rfl⟩

private theorem fourOp_configDet_mem_szZeroSubspace {Np Nb : ℕ} (κ l μ ν : Fin Nb)
    (σ σ' : Bool) (c : SzZeroConfig Np Nb) :
    fermionCreate (toLex (κ, σ)) (fermionCreate (toLex (l, σ'))
      (fermionAnnihilate (toLex (ν, σ')) (fermionAnnihilate (toLex (μ, σ)) (configDet c)))) ∈
      szZeroSubspace Np Nb := by
  rw [configDet_def, fermionAnnihilate_slaterDet]; split_ifs with h1
  · rw [map_smul, map_smul, map_smul, fermionAnnihilate_slaterDet]; split_ifs with h2
    · rw [map_smul, map_smul, fermionCreate_slaterDet]; split_ifs with h3
      · simp only [map_zero, smul_zero, Submodule.zero_mem]
      · rw [map_smul, fermionCreate_slaterDet]; split_ifs with h4
        · simp only [smul_zero, Submodule.zero_mem]
        · refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
            (Submodule.smul_mem _ _ (slaterDet_mem_szZeroSubspace ?_ ?_))))
          · have e1 := spinCount_erase (τ := false) h1; have e2 := spinCount_erase (τ := false) h2
            have e3 := spinCount_insert (τ := false) h3; have e4 := spinCount_insert (τ := false) h4
            have e0 := spinCount_configSpinSet c false; omega
          · have e1 := spinCount_erase (τ := true) h1; have e2 := spinCount_erase (τ := true) h2
            have e3 := spinCount_insert (τ := true) h3; have e4 := spinCount_insert (τ := true) h4
            have e0 := spinCount_configSpinSet c true; omega
    · simp only [map_zero, smul_zero, Submodule.zero_mem]
  · simp only [map_zero, Submodule.zero_mem]

/-- `\widehat{H}_\eta` leaves the `S_z = 0, N = 2 N_p` FCI subspace invariant. -/
theorem fockHamiltonian_mem_szZeroSubspace {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) {x : FermionFockSpace Nb}
    (hx : x ∈ szZeroSubspace Np Nb) : fockHamiltonian ε₀ V η x ∈ szZeroSubspace Np Nb := by
  have hgen : ∀ c : SzZeroConfig Np Nb,
      fockHamiltonian ε₀ V η (configDet c) ∈ szZeroSubspace Np Nb := fun c ↦ by
    rw [fockHamiltonian_def, LinearMap.add_apply, LinearMap.smul_apply]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · rw [fockOneBody_configDet]
      exact Submodule.smul_mem _ _ (szZeroSubspace_def Np Nb ▸ Submodule.subset_span ⟨c, rfl⟩)
    · rw [fockTwoBody_def, LinearMap.smul_apply]; refine Submodule.smul_mem _ _ ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      exact Submodule.sum_mem _ fun κ _ ↦ Submodule.sum_mem _ fun l _ ↦
        Submodule.sum_mem _ fun μ _ ↦ Submodule.sum_mem _ fun ν _ ↦
          Submodule.sum_mem _ fun σ _ ↦ Submodule.sum_mem _ fun σ' _ ↦
            Submodule.smul_mem _ _ (fourOp_configDet_mem_szZeroSubspace κ l μ ν σ σ' c)
  rw [szZeroSubspace_def] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨c, rfl⟩ := hy; exact hgen c
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem fciPlusBasis_mem_szZeroSubspace {Np Nb : ℕ} (i : Fin (fciPlusDim Np Nb)) :
    fciPlusBasis Np Nb i ∈ szZeroSubspace Np Nb := by
  rw [← (fciPlusEquiv Np Nb).apply_symm_apply i, szZeroSubspace_def]
  rcases (fciPlusEquiv Np Nb).symm i with _ | _
  · rw [fciPlusBasis_inl]; exact Submodule.subset_span ⟨_, rfl⟩
  · rw [fciPlusBasis_inr]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))

theorem fciMinusBasis_mem_szZeroSubspace {Np Nb : ℕ} (i : Fin (fciMinusDim Np Nb)) :
    fciMinusBasis Np Nb i ∈ szZeroSubspace Np Nb := by
  rw [← (fciMinusEquiv Np Nb).apply_symm_apply i, szZeroSubspace_def, fciMinusBasis_apply]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))

private theorem ordered_pair_mem_span {Np Nb : ℕ} {i j : Fin (Nb.choose Np)} (hij : i < j) :
    let e := subsetNpEquiv Np Nb
    configDet (e.symm i, e.symm j) ∈
      Submodule.span ℂ (Set.range (fciPlusBasis Np Nb)) ⊔
        Submodule.span ℂ (Set.range (fciMinusBasis Np Nb)) ∧
    configDet (e.symm j, e.symm i) ∈
      Submodule.span ℂ (Set.range (fciPlusBasis Np Nb)) ⊔
        Submodule.span ℂ (Set.range (fciMinusBasis Np Nb)) := by
  intro e; let p : MinusParityIdx (Nb.choose Np) := ⟨(i, j), hij⟩
  let sP := hlPlusSign (e.symm i) (e.symm j); let sM := hlMinusSign (e.symm i) (e.symm j)
  have hP : sP • fciPlusBasis Np Nb (fciPlusEquiv Np Nb (Sum.inr p)) =
      (1 / Real.sqrt 2 : ℂ) • (configDet (e.symm i, e.symm j) +
        pairParitySign (e.symm i) (e.symm j) • configDet (e.symm j, e.symm i)) := by
    rw [fciPlusBasis_inr, smul_smul, ← mul_assoc, hlPlusSign_sq, one_mul]
  have hM : sM • fciMinusBasis Np Nb (fciMinusEquiv Np Nb p) =
      (1 / Real.sqrt 2 : ℂ) • (configDet (e.symm i, e.symm j) -
        pairParitySign (e.symm i) (e.symm j) • configDet (e.symm j, e.symm i)) := by
    rw [fciMinusBasis_apply, smul_smul, ← mul_assoc, hlMinusSign_sq, one_mul]
  have h1 : (1 / Real.sqrt 2 : ℂ) • (sP • fciPlusBasis Np Nb (fciPlusEquiv Np Nb (Sum.inr p)) +
      sM • fciMinusBasis Np Nb (fciMinusEquiv Np Nb p)) = configDet (e.symm i, e.symm j) := by
    rw [hP, hM, ← smul_add, add_add_sub_cancel, smul_smul, ← two_smul ℂ, smul_smul,
      inv_sqrt_two_sq_mul_two, one_smul]
  have h2 : (pairParitySign (e.symm i) (e.symm j) * (1 / Real.sqrt 2 : ℂ)) •
      (sP • fciPlusBasis Np Nb (fciPlusEquiv Np Nb (Sum.inr p)) -
        sM • fciMinusBasis Np Nb (fciMinusEquiv Np Nb p)) = configDet (e.symm j, e.symm i) := by
    rw [hP, hM, ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ, smul_smul, smul_smul, smul_smul,
      show pairParitySign (e.symm i) (e.symm j) * (1 / Real.sqrt 2 : ℂ) *
          (1 / Real.sqrt 2 : ℂ) * 2 * pairParitySign (e.symm i) (e.symm j) =
          (pairParitySign (e.symm i) (e.symm j) * pairParitySign (e.symm i) (e.symm j)) *
          ((1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) * 2) by ring,
      pairParitySign_mul_self, inv_sqrt_two_sq_mul_two, mul_one, one_smul]
  refine ⟨h1 ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_),
    h2 ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)⟩ <;>
  first
  | exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  | exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- The `\Pi = +1` and `\Pi = -1` bases span `szZeroSubspace Np Nb`. -/
theorem span_fciPlusBasis_sup_fciMinusBasis (Np Nb : ℕ) :
    Submodule.span ℂ (Set.range (fciPlusBasis Np Nb)) ⊔
      Submodule.span ℂ (Set.range (fciMinusBasis Np Nb)) = szZeroSubspace Np Nb := by
  refine le_antisymm ?_ ?_
  · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; exact fciPlusBasis_mem_szZeroSubspace i
    · rintro _ ⟨i, rfl⟩; exact fciMinusBasis_mem_szZeroSubspace i
  · rw [szZeroSubspace_def, Submodule.span_le]; rintro _ ⟨c, rfl⟩
    let e := subsetNpEquiv Np Nb; let i := e c.1; let j := e c.2
    rw [show c = (e.symm i, e.symm j) by simp [i, j]]
    rcases lt_trichotomy i j with hij | heq | hji
    · exact (ordered_pair_mem_span hij).1
    · rw [heq, ← fciPlusBasis_inl Np Nb j]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)
    · exact (ordered_pair_mem_span hji).2

/-! ### 2. Sector Hamiltonian Matrices, Analyticity, and Eigenvector Lifting -/

/-- Matrix of `\widehat{H}_\eta` in the `\Pi = +1` orthonormal basis `fciPlusBasis`. -/
def fciPlusMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) : Matrix (Fin (fciPlusDim Np Nb)) (Fin (fciPlusDim Np Nb)) ℂ :=
  Matrix.of fun i j ↦ fockInner (fciPlusBasis Np Nb i)
    (fockHamiltonian ε₀ V η (fciPlusBasis Np Nb j))

/-- Matrix of `\widehat{H}_\eta` in the `\Pi = -1` orthonormal basis `fciMinusBasis`. -/
def fciMinusMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) : Matrix (Fin (fciMinusDim Np Nb)) (Fin (fciMinusDim Np Nb)) ℂ :=
  Matrix.of fun i j ↦ fockInner (fciMinusBasis Np Nb i)
    (fockHamiltonian ε₀ V η (fciMinusBasis Np Nb j))

/-- Full `S_z = 0, N = 2 N_p` FCI Hamiltonian matrix in the `configDet` basis. -/
def fciSzZeroMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) : Matrix (SzZeroConfig Np Nb) (SzZeroConfig Np Nb) ℂ :=
  Matrix.of fun c₁ c₂ ↦ fockInner (configDet c₁) (fockHamiltonian ε₀ V η (configDet c₂))

theorem fciPlusMatrix_def (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) : fciPlusMatrix Np ε₀ V η = Matrix.of fun i j ↦
      fockInner (fciPlusBasis Np Nb i) (fockHamiltonian ε₀ V η (fciPlusBasis Np Nb j)) := by rfl

theorem fciMinusMatrix_def (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) : fciMinusMatrix Np ε₀ V η = Matrix.of fun i j ↦
      fockInner (fciMinusBasis Np Nb i) (fockHamiltonian ε₀ V η (fciMinusBasis Np Nb j)) := by rfl

theorem fciSzZeroMatrix_def (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) : fciSzZeroMatrix Np ε₀ V η = Matrix.of fun c₁ c₂ ↦
      fockInner (configDet c₁) (fockHamiltonian ε₀ V η (configDet c₂)) := by rfl

@[simp]
theorem fciPlusMatrix_apply (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (i j : Fin (fciPlusDim Np Nb)) : fciPlusMatrix Np ε₀ V η i j =
      fockInner (fciPlusBasis Np Nb i) (fockHamiltonian ε₀ V η (fciPlusBasis Np Nb j)) := by rfl

@[simp]
theorem fciMinusMatrix_apply (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (i j : Fin (fciMinusDim Np Nb)) : fciMinusMatrix Np ε₀ V η i j =
      fockInner (fciMinusBasis Np Nb i) (fockHamiltonian ε₀ V η (fciMinusBasis Np Nb j)) := by rfl

@[simp]
theorem fciSzZeroMatrix_apply (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (c₁ c₂ : SzZeroConfig Np Nb) : fciSzZeroMatrix Np ε₀ V η c₁ c₂ =
      fockInner (configDet c₁) (fockHamiltonian ε₀ V η (configDet c₂)) := by rfl

private theorem isHermitian_fockBasisMatrix {Nb : ℕ} {ι : Type*}
    (b : ι → FermionFockSpace Nb) (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) (η : ℝ) :
    (Matrix.of fun i j ↦ fockInner (b i) (fockHamiltonian ε₀ V η (b j))).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
  rw [fockInner_conj_symm, fockInner_fockHamiltonian_left]

theorem fciPlusMatrix_isHermitian (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) : (fciPlusMatrix Np ε₀ V η).IsHermitian :=
  isHermitian_fockBasisMatrix (fciPlusBasis Np Nb) ε₀ V η

theorem fciMinusMatrix_isHermitian (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) : (fciMinusMatrix Np ε₀ V η).IsHermitian :=
  isHermitian_fockBasisMatrix (fciMinusBasis Np Nb) ε₀ V η

theorem fciSzZeroMatrix_isHermitian (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) : (fciSzZeroMatrix Np ε₀ V η).IsHermitian :=
  isHermitian_fockBasisMatrix (configDet (Np := Np) (Nb := Nb)) ε₀ V η

private theorem fockBasisMatrix_eq_add_smul {Nb : ℕ} {ι : Type*}
    (b : ι → FermionFockSpace Nb) (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) (η : ℝ) :
    (Matrix.of fun i j ↦ fockInner (b i) (fockHamiltonian ε₀ V η (b j))) =
      (Matrix.of fun i j ↦ fockInner (b i) (fockOneBody ε₀ (b j))) +
        (η : ℂ) • (Matrix.of fun i j ↦ fockInner (b i) (fockTwoBody V (b j))) := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
    fockHamiltonian_def, LinearMap.add_apply, LinearMap.smul_apply, fockInner_add_right,
    fockInner_smul_right, smul_eq_mul]

private def affineMatrixCLM {ι : Type*} (M₁ : Matrix ι ι ℂ) :
    ℝ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ (η : ℂ) • M₁
      map_add' := fun a b ↦ by push_cast; rw [add_smul]
      map_smul' := fun r a ↦ by simp [mul_smul] }

private theorem analyticAt_fockBasisMatrix {Nb : ℕ} {ι : Type*} [Fintype ι]
    (b : ι → FermionFockSpace Nb) (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) :
    AnalyticAt ℝ
      (fun η ↦ Matrix.of fun i j ↦ fockInner (b i) (fockHamiltonian ε₀ V η (b j))) 0 := by
  let M₀ := Matrix.of fun i j ↦ fockInner (b i) (fockOneBody ε₀ (b j))
  let M₁ := Matrix.of fun i j ↦ fockInner (b i) (fockTwoBody V (b j))
  have heq : (fun η : ℝ ↦ Matrix.of fun i j ↦ fockInner (b i) (fockHamiltonian ε₀ V η (b j))) =
      fun η : ℝ ↦ M₀ + affineMatrixCLM M₁ η := funext fun η ↦ fockBasisMatrix_eq_add_smul b ε₀ V η
  rw [heq]; exact (analyticAt_const (v := M₀)).add ((affineMatrixCLM M₁).analyticAt 0)

private theorem hasDerivAt_fockBasisMatrix {Nb m : ℕ}
    (b : Fin m → FermionFockSpace Nb) (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) :
    HasDerivAt (fun η ↦ Matrix.of fun i j ↦ fockInner (b i) (fockHamiltonian ε₀ V η (b j)))
      (Matrix.of fun i j ↦ fockInner (b i) (fockTwoBody V (b j))) 0 := by
  let M₀ := Matrix.of fun i j ↦ fockInner (b i) (fockOneBody ε₀ (b j))
  let M₁ := Matrix.of fun i j ↦ fockInner (b i) (fockTwoBody V (b j))
  have heq : (fun η : ℝ ↦ Matrix.of fun i j ↦ fockInner (b i) (fockHamiltonian ε₀ V η (b j))) =
      fun η : ℝ ↦ M₀ + affineMatrixCLM M₁ η := funext fun η ↦ fockBasisMatrix_eq_add_smul b ε₀ V η
  have h1 : (affineMatrixCLM M₁) 1 = M₁ := by change ((1 : ℝ) : ℂ) • M₁ = M₁; simp
  have hd : HasDerivAt (affineMatrixCLM M₁) M₁ 0 := by
    have h := (affineMatrixCLM M₁).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
    change HasDerivAt (affineMatrixCLM M₁) ((affineMatrixCLM M₁) 1) 0 at h
    rwa [h1] at h
  have hsum := (hasDerivAt_const (0 : ℝ) M₀).fun_add hd
  rw [zero_add] at hsum; rw [heq]; exact hsum

theorem analyticAt_fciPlusMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : AnalyticAt ℝ (fciPlusMatrix Np ε₀ V) 0 :=
  analyticAt_fockBasisMatrix (fciPlusBasis Np Nb) ε₀ V

theorem analyticAt_fciMinusMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : AnalyticAt ℝ (fciMinusMatrix Np ε₀ V) 0 :=
  analyticAt_fockBasisMatrix (fciMinusBasis Np Nb) ε₀ V

theorem analyticAt_fciSzZeroMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : AnalyticAt ℝ (fciSzZeroMatrix Np ε₀ V) 0 :=
  analyticAt_fockBasisMatrix (configDet (Np := Np) (Nb := Nb)) ε₀ V

theorem hasDerivAt_fciPlusMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : HasDerivAt (fciPlusMatrix Np ε₀ V)
      (Matrix.of fun i j ↦ fockInner (fciPlusBasis Np Nb i) (fockTwoBody V (fciPlusBasis Np Nb j)))
      0 :=
  hasDerivAt_fockBasisMatrix (fciPlusBasis Np Nb) ε₀ V

theorem hasDerivAt_fciMinusMatrix (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) : HasDerivAt (fciMinusMatrix Np ε₀ V)
      (Matrix.of fun i j ↦
        fockInner (fciMinusBasis Np Nb i) (fockTwoBody V (fciMinusBasis Np Nb j))) 0 :=
  hasDerivAt_fockBasisMatrix (fciMinusBasis Np Nb) ε₀ V

/-- Lift a coefficient vector in `EuclideanSpace ℂ (Fin (fciPlusDim Np Nb))` to
`FermionFockSpace Nb`. -/
def fciPlusLift (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (fciPlusDim Np Nb))) :
    FermionFockSpace Nb :=
  ∑ i, v.ofLp i • fciPlusBasis Np Nb i

/-- Lift a coefficient vector in `EuclideanSpace ℂ (Fin (fciMinusDim Np Nb))` to
`FermionFockSpace Nb`. -/
def fciMinusLift (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (fciMinusDim Np Nb))) :
    FermionFockSpace Nb :=
  ∑ i, v.ofLp i • fciMinusBasis Np Nb i

theorem fciPlusLift_def (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (fciPlusDim Np Nb))) :
    fciPlusLift Np Nb v = ∑ i, v.ofLp i • fciPlusBasis Np Nb i := by rfl

theorem fciMinusLift_def (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (fciMinusDim Np Nb))) :
    fciMinusLift Np Nb v = ∑ i, v.ofLp i • fciMinusBasis Np Nb i := by rfl

@[simp]
theorem fciPlusLift_single (Np Nb : ℕ) (i : Fin (fciPlusDim Np Nb)) :
    fciPlusLift Np Nb (EuclideanSpace.single i 1) = fciPlusBasis Np Nb i := by
  rw [fciPlusLift_def, Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

@[simp]
theorem fciMinusLift_single (Np Nb : ℕ) (i : Fin (fciMinusDim Np Nb)) :
    fciMinusLift Np Nb (EuclideanSpace.single i 1) = fciMinusBasis Np Nb i := by
  rw [fciMinusLift_def, Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

private theorem fockInner_orthonormal_sum {Nb m : ℕ} (b : Fin m → FermionFockSpace Nb)
    (hb : ∀ i j, fockInner (b i) (b j) = if i = j then 1 else 0)
    (v : EuclideanSpace ℂ (Fin m)) :
    fockInner (∑ i, v.ofLp i • b i) (∑ i, v.ofLp i • b i) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [fockInner_sum_left]
  simp_rw [fockInner_sum_right, fockInner_smul_left, fockInner_smul_right, hb]
  have hrow : ∀ i : Fin m,
      (∑ j : Fin m, starRingEnd ℂ (v.ofLp i) * (v.ofLp j * if i = j then 1 else 0)) =
        ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
    rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [ite_true, mul_one]; rw [← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
  simp_rw [hrow, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq]

theorem fockInner_fciPlusLift (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (fciPlusDim Np Nb))) :
    fockInner (fciPlusLift Np Nb v) (fciPlusLift Np Nb v) = ((‖v‖ ^ 2 : ℝ) : ℂ) :=
  fockInner_orthonormal_sum (fciPlusBasis Np Nb) fockInner_fciPlusBasis v

theorem fockInner_fciMinusLift (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (fciMinusDim Np Nb))) :
    fockInner (fciMinusLift Np Nb v) (fciMinusLift Np Nb v) = ((‖v‖ ^ 2 : ℝ) : ℂ) :=
  fockInner_orthonormal_sum (fciMinusBasis Np Nb) fockInner_fciMinusBasis v

@[simp]
theorem fockParity_fciPlusLift (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (fciPlusDim Np Nb))) :
    fockParity Np (fciPlusLift Np Nb v) = fciPlusLift Np Nb v := by
  rw [fciPlusLift_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, fockParity_fciPlusBasis]

@[simp]
theorem fockParity_fciMinusLift (Np Nb : ℕ) (v : EuclideanSpace ℂ (Fin (fciMinusDim Np Nb))) :
    fockParity Np (fciMinusLift Np Nb v) = -fciMinusLift Np Nb v := by
  rw [fciMinusLift_def, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, fockParity_fciMinusBasis, smul_neg]

private theorem eq_sum_fockInner_smul_of_mem_span {Nb : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → FermionFockSpace Nb)
    (hb : ∀ i j, fockInner (b i) (b j) = if i = j then 1 else 0)
    {x : FermionFockSpace Nb} (hx : x ∈ Submodule.span ℂ (Set.range b)) :
    x = ∑ i : ι, fockInner (b i) x • b i := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy; symm
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hb i j, hi])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [hb j j]
  | zero => simp
  | add _ _ _ _ hx hy =>
    conv_lhs => rw [hx, hy]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fockInner_add_right, add_smul]
  | smul c x _ hx =>
    conv_lhs => rw [hx]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fockInner_smul_right, smul_smul]

private theorem mem_szZeroSubspace_full_expansion {Np Nb : ℕ} {x : FermionFockSpace Nb}
    (hx : x ∈ szZeroSubspace Np Nb) :
    x = ∑ i : Fin (fciPlusDim Np Nb), fockInner (fciPlusBasis Np Nb i) x • fciPlusBasis Np Nb i +
        ∑ j : Fin (fciMinusDim Np Nb),
          fockInner (fciMinusBasis Np Nb j) x • fciMinusBasis Np Nb j := by
  let bFull := Sum.elim (fciPlusBasis Np Nb) (fciMinusBasis Np Nb)
  have hbFull : ∀ p q, fockInner (bFull p) (bFull q) = if p = q then 1 else 0 := by
    rintro (i | i) (j | j)
    · simp [bFull]
    · simp [bFull]
    · rw [ite_eq_right (by simp), ← fockInner_conj_symm]; simp [bFull]
    · simp [bFull]
  have hspan : Submodule.span ℂ (Set.range bFull) = szZeroSubspace Np Nb := by
    have hr : Set.range bFull =
        Set.range (fciPlusBasis Np Nb) ∪ Set.range (fciMinusBasis Np Nb) := by ext y; simp [bFull]
    rw [hr, Submodule.span_union, span_fciPlusBasis_sup_fciMinusBasis]
  simpa [bFull, Fintype.sum_sum_type] using eq_sum_fockInner_smul_of_mem_span bFull hbFull
    (hspan ▸ hx)

private theorem fockInner_eq_zero_of_parity_opp (Np : ℕ) {Nb : ℕ} {x y : FermionFockSpace Nb}
    (hx : fockParity Np x = x) (hy : fockParity Np y = -y) : fockInner y x = 0 := by
  have hi : fockInner y x = -fockInner y x := calc
    fockInner y x = fockInner (-fockParity Np y) x := by rw [hy, neg_neg]
    _ = -fockInner (fockParity Np y) x := by rw [← neg_one_smul ℂ, fockInner_smul_left]; simp
    _ = -fockInner y (fockParity Np x) := by rw [fockInner_fockParity_left]
    _ = -fockInner y x := by rw [hx]
  exact (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hi :
    (2 : ℂ) * fockInner y x = 0)).resolve_left (by norm_num)

private theorem fockHamiltonian_fciPlusBasis {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (j : Fin (fciPlusDim Np Nb)) :
    fockHamiltonian ε₀ V η (fciPlusBasis Np Nb j) =
      ∑ i : Fin (fciPlusDim Np Nb), fciPlusMatrix Np ε₀ V η i j • fciPlusBasis Np Nb i := by
  have hx := fockHamiltonian_mem_szZeroSubspace ε₀ V η (fciPlusBasis_mem_szZeroSubspace j)
  have hpar : fockParity Np (fockHamiltonian ε₀ V η (fciPlusBasis Np Nb j)) =
      fockHamiltonian ε₀ V η (fciPlusBasis Np Nb j) := by
    rw [← LinearMap.comp_apply, ← fockHamiltonian_comm_fockParity, LinearMap.comp_apply,
      fockParity_fciPlusBasis]
  have hmin0 : ∀ i, fockInner (fciMinusBasis Np Nb i)
      (fockHamiltonian ε₀ V η (fciPlusBasis Np Nb j)) = 0 := fun i ↦
    fockInner_eq_zero_of_parity_opp Np hpar (fockParity_fciMinusBasis i)
  conv_lhs => rw [mem_szZeroSubspace_full_expansion hx]
  simp [hmin0]

private theorem fockHamiltonian_fciMinusBasis {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (j : Fin (fciMinusDim Np Nb)) :
    fockHamiltonian ε₀ V η (fciMinusBasis Np Nb j) =
      ∑ i : Fin (fciMinusDim Np Nb), fciMinusMatrix Np ε₀ V η i j • fciMinusBasis Np Nb i := by
  have hx := fockHamiltonian_mem_szZeroSubspace ε₀ V η (fciMinusBasis_mem_szZeroSubspace j)
  have hpar : fockParity Np (fockHamiltonian ε₀ V η (fciMinusBasis Np Nb j)) =
      -fockHamiltonian ε₀ V η (fciMinusBasis Np Nb j) := by
    rw [← LinearMap.comp_apply, ← fockHamiltonian_comm_fockParity, LinearMap.comp_apply,
      fockParity_fciMinusBasis, map_neg]
  have hplus0 : ∀ i, fockInner (fciPlusBasis Np Nb i)
      (fockHamiltonian ε₀ V η (fciMinusBasis Np Nb j)) = 0 := fun i ↦ by
    rw [← fockInner_conj_symm,
      fockInner_eq_zero_of_parity_opp Np (fockParity_fciPlusBasis i) hpar, map_zero]
  conv_lhs => rw [mem_szZeroSubspace_full_expansion hx]
  simp [hplus0]

private theorem fockLift_eigenvector {Nb m : ℕ} (T : FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb)
    (b : Fin m → FermionFockSpace Nb) (M : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ j, T (b j) = ∑ i, M i j • b i)
    (E : ℂ) (v : EuclideanSpace ℂ (Fin m)) (heig : Matrix.toEuclideanLin M v = E • v) :
    T (∑ i, v.ofLp i • b i) = E • ∑ i, v.ofLp i • b i := by
  rw [map_sum, Finset.smul_sum]
  have h1 : (∑ j : Fin m, T (v.ofLp j • b j)) =
      ∑ i : Fin m, (∑ j : Fin m, M i j * v.ofLp j) • b i := by
    simp_rw [map_smul, hT, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.sum_smul]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (∑ j : Fin m, M i j * v.ofLp j) = E * v.ofLp i := by
    simpa [Matrix.mulVec, dotProduct] using
      congrArg (fun x : EuclideanSpace ℂ (Fin m) ↦ x.ofLp i) heig
  rw [hi, smul_smul]

theorem fockHamiltonian_fciPlusLift_of_eigenvector {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (E : ℂ)
    (v : EuclideanSpace ℂ (Fin (fciPlusDim Np Nb)))
    (heig : Matrix.toEuclideanLin (fciPlusMatrix Np ε₀ V η) v = E • v) :
    fockHamiltonian ε₀ V η (fciPlusLift Np Nb v) = E • fciPlusLift Np Nb v :=
  fockLift_eigenvector (fockHamiltonian ε₀ V η) (fciPlusBasis Np Nb) (fciPlusMatrix Np ε₀ V η)
    (fockHamiltonian_fciPlusBasis ε₀ V η) E v heig

theorem fockHamiltonian_fciMinusLift_of_eigenvector {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (E : ℂ)
    (v : EuclideanSpace ℂ (Fin (fciMinusDim Np Nb)))
    (heig : Matrix.toEuclideanLin (fciMinusMatrix Np ε₀ V η) v = E • v) :
    fockHamiltonian ε₀ V η (fciMinusLift Np Nb v) = E • fciMinusLift Np Nb v :=
  fockLift_eigenvector (fockHamiltonian ε₀ V η) (fciMinusBasis Np Nb) (fciMinusMatrix Np ε₀ V η)
    (fockHamiltonian_fciMinusBasis ε₀ V η) E v heig

/-! ### 3. Zero-Order Spectrum & Nondegeneracy Under Assumption `(H)` -/

/-- Non-interacting FCI ground-state energy `E_0^{(0)} = 2 \sum_{j=1}^{N_p} \varepsilon_j^0`. -/
def fciGroundEnergy0 {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ) : ℝ :=
  2 * ∑ j ∈ occBelow Np Nb, ε₀ j

/-- Non-interacting HOMO–LUMO excitation energy `\varepsilon_{N_p+1}^0 - \varepsilon_{N_p}^0`. -/
def fciFirstExcitationEnergy0 {Np Nb : ℕ} (_hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (ε₀ : Fin Nb → ℝ) : ℝ :=
  ε₀ ⟨Np, hNb⟩ - ε₀ ⟨Np - 1, by omega⟩

theorem fciGroundEnergy0_def {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ) :
    fciGroundEnergy0 (Np := Np) ε₀ = 2 * ∑ j ∈ occBelow Np Nb, ε₀ j := by rfl

theorem fciFirstExcitationEnergy0_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (ε₀ : Fin Nb → ℝ) :
    fciFirstExcitationEnergy0 hNp hNb ε₀ = ε₀ ⟨Np, hNb⟩ - ε₀ ⟨Np - 1, by omega⟩ := by rfl

/-- Zero-order eigenvalues on the `\Pi = +1` sector. -/
def fciPlusEnergy0 (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (i : Fin (fciPlusDim Np Nb)) : ℝ :=
  match (fciPlusEquiv Np Nb).symm i with
  | Sum.inl a => 2 * ∑ p ∈ ((subsetNpEquiv Np Nb).symm a).1, ε₀ p
  | Sum.inr p => ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.1).1, ε₀ k +
      ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.2).1, ε₀ k

/-- Zero-order eigenvalues on the `\Pi = -1` sector. -/
def fciMinusEnergy0 (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (i : Fin (fciMinusDim Np Nb)) : ℝ :=
  let p := (fciMinusEquiv Np Nb).symm i
  ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.1).1, ε₀ k +
    ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.2).1, ε₀ k

theorem fciPlusEnergy0_def (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (i : Fin (fciPlusDim Np Nb)) :
    fciPlusEnergy0 Np ε₀ i = match (fciPlusEquiv Np Nb).symm i with
      | Sum.inl a => 2 * ∑ p ∈ ((subsetNpEquiv Np Nb).symm a).1, ε₀ p
      | Sum.inr p => ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.1).1, ε₀ k +
          ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.2).1, ε₀ k := by rfl

theorem fciMinusEnergy0_def (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (i : Fin (fciMinusDim Np Nb)) :
    fciMinusEnergy0 Np ε₀ i =
      let p := (fciMinusEquiv Np Nb).symm i
      ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.1).1, ε₀ k +
        ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.2).1, ε₀ k := by rfl

@[simp]
theorem fciPlusEnergy0_inl (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (a : Fin (Nb.choose Np)) :
    fciPlusEnergy0 Np ε₀ (fciPlusEquiv Np Nb (Sum.inl a)) =
      2 * ∑ p ∈ ((subsetNpEquiv Np Nb).symm a).1, ε₀ p := by simp [fciPlusEnergy0]

@[simp]
theorem fciPlusEnergy0_inr (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (p : MinusParityIdx (Nb.choose Np)) :
    fciPlusEnergy0 Np ε₀ (fciPlusEquiv Np Nb (Sum.inr p)) =
      ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.1).1, ε₀ k +
        ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.2).1, ε₀ k := by simp [fciPlusEnergy0]

@[simp]
theorem fciMinusEnergy0_apply (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (p : MinusParityIdx (Nb.choose Np)) :
    fciMinusEnergy0 Np ε₀ (fciMinusEquiv Np Nb p) =
      ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.1).1, ε₀ k +
        ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.2).1, ε₀ k := by simp [fciMinusEnergy0]

private theorem fockOneBody_pair {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ) (c s : ℂ)
    (p : MinusParityIdx (Nb.choose Np)) :
    let S₁ := (subsetNpEquiv Np Nb).symm p.1.1; let S₂ := (subsetNpEquiv Np Nb).symm p.1.2
    fockOneBody ε₀ ((c * (1 / Real.sqrt 2 : ℂ)) •
        (configDet (S₁, S₂) + s • pairParitySign S₁ S₂ • configDet (S₂, S₁))) =
      ((∑ k ∈ S₁.1, ε₀ k + ∑ k ∈ S₂.1, ε₀ k : ℝ) : ℂ) • ((c * (1 / Real.sqrt 2 : ℂ)) •
        (configDet (S₁, S₂) + s • pairParitySign S₁ S₂ • configDet (S₂, S₁))) := by
  intro S₁ S₂
  rw [map_smul, map_add, map_smul, map_smul, fockOneBody_configDet, fockOneBody_configDet]
  dsimp only
  have hadd : ∑ k ∈ S₂.1, ε₀ k + ∑ k ∈ S₁.1, ε₀ k = ∑ k ∈ S₁.1, ε₀ k + ∑ k ∈ S₂.1, ε₀ k :=
    add_comm _ _
  set E : ℂ := ((∑ k ∈ S₁.1, ε₀ k + ∑ k ∈ S₂.1, ε₀ k : ℝ) : ℂ)
  rw [hadd, smul_comm (pairParitySign S₁ S₂) E, smul_comm s E, ← smul_add E, smul_comm]

private theorem fockOneBody_fciPlusBasis {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (i : Fin (fciPlusDim Np Nb)) :
    fockOneBody ε₀ (fciPlusBasis Np Nb i) =
      (fciPlusEnergy0 Np ε₀ i : ℂ) • fciPlusBasis Np Nb i := by
  rw [← (fciPlusEquiv Np Nb).apply_symm_apply i]
  rcases (fciPlusEquiv Np Nb).symm i with a | p
  · rw [fciPlusBasis_inl, fciPlusEnergy0_inl, fockOneBody_configDet]; congr 2; ring
  · rw [fciPlusBasis_inr, fciPlusEnergy0_inr]; let e := subsetNpEquiv Np Nb
    simpa using fockOneBody_pair ε₀ (hlPlusSign (e.symm p.1.1) (e.symm p.1.2)) 1 p

private theorem fockOneBody_fciMinusBasis {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (i : Fin (fciMinusDim Np Nb)) :
    fockOneBody ε₀ (fciMinusBasis Np Nb i) =
      (fciMinusEnergy0 Np ε₀ i : ℂ) • fciMinusBasis Np Nb i := by
  rw [← (fciMinusEquiv Np Nb).apply_symm_apply i, fciMinusBasis_apply, fciMinusEnergy0_apply]
  let e := subsetNpEquiv Np Nb; let p := (fciMinusEquiv Np Nb).symm i
  simpa [neg_one_smul, ← sub_eq_add_neg] using
    fockOneBody_pair ε₀ (hlMinusSign (e.symm p.1.1) (e.symm p.1.2)) (-1) p

theorem fciPlusMatrix_zero (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) :
    fciPlusMatrix Np ε₀ V 0 = Matrix.diagonal (fun i ↦ (fciPlusEnergy0 Np ε₀ i : ℂ)) := by
  ext i j
  simp only [fciPlusMatrix_apply, fockHamiltonian_def, Complex.ofReal_zero, zero_smul, add_zero,
    fockOneBody_fciPlusBasis, fockInner_smul_right, fockInner_fciPlusBasis, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

theorem fciMinusMatrix_zero (Np : ℕ) {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb) :
    fciMinusMatrix Np ε₀ V 0 = Matrix.diagonal (fun i ↦ (fciMinusEnergy0 Np ε₀ i : ℂ)) := by
  ext i j
  simp only [fciMinusMatrix_apply, fockHamiltonian_def, Complex.ofReal_zero, zero_smul, add_zero,
    fockOneBody_fciMinusBasis, fockInner_smul_right, fockInner_fciMinusBasis, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

private theorem sum_hl_occ {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) (ε₀ : Fin Nb → ℝ) :
    ∑ k ∈ (alphaHLConfig hNp hNb).1.1, ε₀ k =
      ∑ k ∈ occBelow Np Nb, ε₀ k + fciFirstExcitationEnergy0 hNp hNb ε₀ := by
  have hm : (⟨Np - 1, by omega⟩ : Fin Nb) ∈ occBelow Np Nb := by rw [mem_occBelow]; dsimp; omega
  have hn : (⟨Np, hNb⟩ : Fin Nb) ∉ (occBelow Np Nb).erase ⟨Np - 1, by omega⟩ := fun h ↦ by
    have hlt := mem_occBelow.mp (Finset.mem_of_mem_erase h); dsimp at hlt; omega
  rw [alphaHLConfig_def, fciFirstExcitationEnergy0_def]; dsimp only
  rw [Finset.sum_insert hn, ← Finset.add_sum_erase (occBelow Np Nb) ε₀ hm]; ring

private theorem subset_energy_trichotomy {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    {ε₀ : Fin Nb → ℝ} (hH : HasNonDegenerateOrbitalSums Np Nb ε₀) (S : SubsetNp Np Nb) :
    (S = (gsConfig (Nat.le_of_succ_le hNb)).1 ∧
      ∑ p ∈ S.1, ε₀ p - ∑ p ∈ occBelow Np Nb, ε₀ p = 0) ∨
    (S = (alphaHLConfig hNp hNb).1 ∧
      ∑ p ∈ S.1, ε₀ p - ∑ p ∈ occBelow Np Nb, ε₀ p = fciFirstExcitationEnergy0 hNp hNb ε₀) ∨
    (fciFirstExcitationEnergy0 hNp hNb ε₀ <
      ∑ p ∈ S.1, ε₀ p - ∑ p ∈ occBelow Np Nb, ε₀ p) := by
  have hMono : StrictMono ε₀ := ((hasNonDegenerateOrbitalSums_iff Np Nb ε₀).mp hH).1
  let occ := occBelow Np Nb; let iH : Fin Nb := ⟨Np - 1, by omega⟩; let aL : Fin Nb := ⟨Np, hNb⟩
  let k := (S.1 \ occ).card
  have hk_eq : (occ \ S.1).card = k := by
    have h1 := Finset.card_inter_add_card_sdiff S.1 occ
    have h2 := Finset.card_inter_add_card_sdiff occ S.1
    rw [S.2] at h1; rw [card_occBelow (Nat.le_of_succ_le hNb), Finset.inter_comm] at h2; omega
  have hdiff : ∑ p ∈ S.1, ε₀ p - ∑ p ∈ occ, ε₀ p =
      ∑ x ∈ S.1 \ occ, ε₀ x - ∑ y ∈ occ \ S.1, ε₀ y := by
    have hS := (Finset.sum_inter_add_sum_sdiff S.1 occ ε₀).symm
    have hO := (Finset.sum_inter_add_sum_sdiff occ S.1 ε₀).symm
    rw [hS, hO, Finset.inter_comm occ S.1]; ring
  have hS_ge : ∀ x ∈ S.1 \ occ, ε₀ aL ≤ ε₀ x := fun x hx ↦ hMono.monotone
    (Fin.mk_le_mk.mpr (not_lt.mp (by simpa [occ, mem_occBelow] using (Finset.mem_sdiff.mp hx).2)))
  have hO_le : ∀ y ∈ occ \ S.1, ε₀ y ≤ ε₀ iH := fun y hy ↦
    hMono.monotone (Fin.mk_le_mk.mpr (by have := mem_occBelow.mp (Finset.mem_sdiff.mp hy).1; omega))
  have hΔpos : 0 < ε₀ aL - ε₀ iH := sub_pos.mpr (hMono (Fin.mk_lt_mk.mpr (by omega)))
  by_cases hk0 : k = 0
  · left; have heq : S.1 = occ := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk0))
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (hk_eq.trans hk0)))
    exact ⟨Subtype.ext (by rw [gsConfig_def]; exact heq), by rw [heq, sub_self]⟩
  · by_cases hk1 : k = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hk1
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hk_eq.trans hk1)
      have ha_ge := hS_ge a (ha ▸ Finset.mem_singleton_self a)
      have hi_le := hO_le i (hi ▸ Finset.mem_singleton_self i)
      have hd_eq : ∑ p ∈ S.1, ε₀ p - ∑ p ∈ occ, ε₀ p = ε₀ a - ε₀ i := by
        rw [hdiff, ha, hi, Finset.sum_singleton, Finset.sum_singleton]
      by_cases hpair : a = aL ∧ i = iH
      · rcases hpair with ⟨rfl, rfl⟩; right; left
        have hs_eq : S.1 = insert aL (occ.erase iH) := by
          ext x; have h1 : x ∈ S.1 \ occ ↔ x = aL := by rw [ha, Finset.mem_singleton]
          have h2 : x ∈ occ \ S.1 ↔ x = iH := by rw [hi, Finset.mem_singleton]
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at h1 h2 ⊢
          by_cases hxo : x ∈ occ
          · have hxa : x ≠ aL := fun h ↦ by
              have hm := mem_occBelow.mp hxo; rw [h] at hm; dsimp [aL] at hm; omega
            tauto
          · tauto
        exact ⟨Subtype.ext (by rw [alphaHLConfig_def]; exact hs_eq),
          by rw [hd_eq, fciFirstExcitationEnergy0_def]⟩
      · right; right
        have hlt_or : ε₀ aL < ε₀ a ∨ ε₀ i < ε₀ iH := by
          by_contra hcon; push Not at hcon
          exact hpair ⟨hMono.injective (le_antisymm hcon.1 ha_ge),
            hMono.injective (le_antisymm hi_le hcon.2)⟩
        rw [hd_eq, fciFirstExcitationEnergy0_def]; rcases hlt_or with h | h <;> linarith
    · right; right
      have hlow : (k : ℝ) * ε₀ aL ≤ ∑ x ∈ S.1 \ occ, ε₀ x := by
        simpa [k, nsmul_eq_mul] using Finset.card_nsmul_le_sum (S.1 \ occ) ε₀ (ε₀ aL) hS_ge
      have hup : ∑ y ∈ occ \ S.1, ε₀ y ≤ (k : ℝ) * ε₀ iH := by
        simpa [hk_eq, nsmul_eq_mul] using Finset.sum_le_card_nsmul (occ \ S.1) ε₀ (ε₀ iH) hO_le
      have hkreal : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      rw [hdiff, fciFirstExcitationEnergy0_def]; nlinarith

theorem fciGroundState0_strict_min_energy {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    {ε₀ : Fin Nb → ℝ} (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    {c : SzZeroConfig Np Nb} (hc : c ≠ gsConfig (Nat.le_of_succ_le hNb)) :
    fciGroundEnergy0 (Np := Np) ε₀ < ∑ p ∈ c.1.1, ε₀ p + ∑ p ∈ c.2.1, ε₀ p := by
  have hΔpos : 0 < fciFirstExcitationEnergy0 hNp hNb ε₀ :=
    hH.single_gap_pos (by dsimp; omega) (by dsimp; omega)
  have hne : c.1 ≠ (gsConfig (Nat.le_of_succ_le hNb)).1 ∨
      c.2 ≠ (gsConfig (Nat.le_of_succ_le hNb)).1 := by
    by_contra hcon; push Not at hcon
    exact hc (Prod.ext hcon.1 (hcon.2.trans (gsConfig_snd_eq_fst _).symm))
  rw [fciGroundEnergy0_def]
  rcases subset_energy_trichotomy hNp hNb hH c.1 with ⟨h1, _⟩ | ⟨_, _⟩ | _ <;>
  rcases subset_energy_trichotomy hNp hNb hH c.2 with ⟨h2, _⟩ | ⟨_, _⟩ | _
  · exact False.elim (hne.elim (fun h ↦ h h1) (fun h ↦ h h2))
  all_goals linarith

theorem fciPlusEnergy0_ground_lt {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    {ε₀ : Fin Nb → ℝ} (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    {i : Fin (fciPlusDim Np Nb)} (hi : i ≠ fciPlusGroundIdx (Nat.le_of_succ_le hNb)) :
    fciPlusEnergy0 Np ε₀ (fciPlusGroundIdx (Nat.le_of_succ_le hNb)) < fciPlusEnergy0 Np ε₀ i := by
  have hgs : fciPlusEnergy0 Np ε₀ (fciPlusGroundIdx (Nat.le_of_succ_le hNb)) =
      fciGroundEnergy0 (Np := Np) ε₀ := by
    rw [fciPlusGroundIdx_def, fciPlusEnergy0_inl, Equiv.symm_apply_apply, gsConfig_def,
      fciGroundEnergy0_def]
  rw [hgs, ← (fciPlusEquiv Np Nb).apply_symm_apply i]
  rcases ha : (fciPlusEquiv Np Nb).symm i with a | ⟨⟨i₁, j₁⟩, h₁⟩
  · rw [fciPlusEnergy0_inl]
    have hne : ((subsetNpEquiv Np Nb).symm a, (subsetNpEquiv Np Nb).symm a) ≠
        gsConfig (Nat.le_of_succ_le hNb) := fun h ↦ by
      apply hi; rw [fciPlusGroundIdx_def, ← (fciPlusEquiv Np Nb).apply_symm_apply i, ha]
      congr 2; exact (subsetNpEquiv Np Nb).symm_apply_eq.mp (Prod.ext_iff.mp h).1
    linarith [fciGroundState0_strict_min_energy hNp hNb hH hne]
  · rw [fciPlusEnergy0_inr]
    have hne : ((subsetNpEquiv Np Nb).symm i₁, (subsetNpEquiv Np Nb).symm j₁) ≠
        gsConfig (Nat.le_of_succ_le hNb) := fun h ↦ by
      have h1 := (Prod.ext_iff.mp h).1
      have h2 := (Prod.ext_iff.mp h).2.trans (gsConfig_snd_eq_fst _)
      exact h₁.ne ((subsetNpEquiv Np Nb).symm.injective (h1.trans h2.symm))
    exact fciGroundState0_strict_min_energy hNp hNb hH hne

theorem hlPairIdx_sum_energy {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (ε₀ : Fin Nb → ℝ) :
    let p := hlPairIdx hNp hNb
    ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.1).1, ε₀ k +
        ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.2).1, ε₀ k =
      fciGroundEnergy0 (Np := Np) ε₀ + fciFirstExcitationEnergy0 hNp hNb ε₀ := by
  intro p; dsimp only [p]; rw [hlPairIdx_def, fciGroundEnergy0_def]; dsimp only
  by_cases hlt : subsetNpEquiv Np Nb (gsConfig (Nat.le_of_succ_le hNb)).1 <
      subsetNpEquiv Np Nb (alphaHLConfig hNp hNb).1
  · simp only [hlt, ↓reduceDIte, Equiv.symm_apply_apply]
    rw [gsConfig_def, sum_hl_occ hNp hNb ε₀]; ring
  · simp only [hlt, ↓reduceDIte, Equiv.symm_apply_apply]
    rw [add_comm, gsConfig_def, sum_hl_occ hNp hNb ε₀]; ring

private theorem pair_energy_gt_hl {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    {ε₀ : Fin Nb → ℝ} (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    {p : MinusParityIdx (Nb.choose Np)} (hp : p ≠ hlPairIdx hNp hNb) :
    fciGroundEnergy0 (Np := Np) ε₀ + fciFirstExcitationEnergy0 hNp hNb ε₀ <
      ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.1).1, ε₀ k +
        ∑ k ∈ ((subsetNpEquiv Np Nb).symm p.1.2).1, ε₀ k := by
  have hΔpos : 0 < fciFirstExcitationEnergy0 hNp hNb ε₀ :=
    hH.single_gap_pos (by dsimp; omega) (by dsimp; omega)
  have hnp : ¬(((subsetNpEquiv Np Nb).symm p.1.1 = (gsConfig (Nat.le_of_succ_le hNb)).1 ∧
        (subsetNpEquiv Np Nb).symm p.1.2 = (alphaHLConfig hNp hNb).1) ∨
      ((subsetNpEquiv Np Nb).symm p.1.1 = (alphaHLConfig hNp hNb).1 ∧
        (subsetNpEquiv Np Nb).symm p.1.2 = (gsConfig (Nat.le_of_succ_le hNb)).1)) := by
    rintro (⟨hA, hB⟩ | ⟨hA, hB⟩) <;> apply hp <;>
      rw [hlPairIdx_def] <;> dsimp only <;>
      have hi' := (subsetNpEquiv Np Nb).symm_apply_eq.mp hA <;>
      have hj' := (subsetNpEquiv Np Nb).symm_apply_eq.mp hB
    · split_ifs with hlt
      · exact Subtype.ext (Prod.ext hi' hj')
      · exfalso; apply hlt; rw [← hi', ← hj']; exact p.2
    · split_ifs with hlt
      · exfalso; rw [← hi', ← hj'] at hlt; exact hlt.asymm p.2
      · exact Subtype.ext (Prod.ext hi' hj')
  have hne12 : (subsetNpEquiv Np Nb).symm p.1.1 ≠ (subsetNpEquiv Np Nb).symm p.1.2 :=
    (subsetNpEquiv Np Nb).symm.injective.ne p.2.ne
  rw [fciGroundEnergy0_def]
  rcases subset_energy_trichotomy hNp hNb hH ((subsetNpEquiv Np Nb).symm p.1.1) with
    ⟨h1gs, _⟩ | ⟨h1hl, _⟩ | _ <;>
  rcases subset_energy_trichotomy hNp hNb hH ((subsetNpEquiv Np Nb).symm p.1.2) with
    ⟨h2gs, _⟩ | ⟨h2hl, _⟩ | _
  · exact False.elim (hne12 (h1gs.trans h2gs.symm))
  · exact False.elim (hnp (Or.inl ⟨h1gs, h2hl⟩))
  · linarith
  · exact False.elim (hnp (Or.inr ⟨h1hl, h2gs⟩))
  all_goals linarith

theorem fciPlusEnergy0_singlet_ne {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    {ε₀ : Fin Nb → ℝ} (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    {i : Fin (fciPlusDim Np Nb)} (hi : i ≠ fciPlusHLIdx hNp hNb) :
    fciPlusEnergy0 Np ε₀ i ≠ fciPlusEnergy0 Np ε₀ (fciPlusHLIdx hNp hNb) := by
  have hΔpos : 0 < fciFirstExcitationEnergy0 hNp hNb ε₀ :=
    hH.single_gap_pos (by dsimp; omega) (by dsimp; omega)
  have hsing : fciPlusEnergy0 Np ε₀ (fciPlusHLIdx hNp hNb) =
      fciGroundEnergy0 (Np := Np) ε₀ + fciFirstExcitationEnergy0 hNp hNb ε₀ := by
    rw [fciPlusHLIdx_def, fciPlusEnergy0_inr]; exact hlPairIdx_sum_energy hNp hNb ε₀
  rw [hsing, ← (fciPlusEquiv Np Nb).apply_symm_apply i]
  rcases ha : (fciPlusEquiv Np Nb).symm i with a | p
  · rw [fciPlusEnergy0_inl, fciGroundEnergy0_def]
    rcases subset_energy_trichotomy hNp hNb hH ((subsetNpEquiv Np Nb).symm a) with
      ⟨_, _⟩ | ⟨_, _⟩ | _ <;> linarith
  · have hp : p ≠ hlPairIdx hNp hNb := fun heq ↦ hi (by
      rw [← (fciPlusEquiv Np Nb).apply_symm_apply i, ha, heq, fciPlusHLIdx_def])
    rw [fciPlusEnergy0_inr]; exact (pair_energy_gt_hl hNp hNb hH hp).ne'

theorem fciMinusEnergy0_triplet_lt {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    {ε₀ : Fin Nb → ℝ} (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    {i : Fin (fciMinusDim Np Nb)} (hi : i ≠ fciMinusHLIdx hNp hNb) :
    fciMinusEnergy0 Np ε₀ (fciMinusHLIdx hNp hNb) < fciMinusEnergy0 Np ε₀ i := by
  have htrip : fciMinusEnergy0 Np ε₀ (fciMinusHLIdx hNp hNb) =
      fciGroundEnergy0 (Np := Np) ε₀ + fciFirstExcitationEnergy0 hNp hNb ε₀ := by
    rw [fciMinusHLIdx_def, fciMinusEnergy0_apply]; exact hlPairIdx_sum_energy hNp hNb ε₀
  rw [htrip, ← (fciMinusEquiv Np Nb).apply_symm_apply i]
  rcases hp_eq : (fciMinusEquiv Np Nb).symm i with p
  have hp : p ≠ hlPairIdx hNp hNb := fun heq ↦ hi (by
    rw [← (fciMinusEquiv Np Nb).apply_symm_apply i, hp_eq, heq, fciMinusHLIdx_def])
  rw [fciMinusEnergy0_apply]; exact pair_energy_gt_hl hNp hNb hH hp

end Papers.arxiv_2506_16420
