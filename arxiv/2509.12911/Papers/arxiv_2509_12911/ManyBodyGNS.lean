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

public import PaperLib.Analysis.CStarAlgebra.PureState
public import Papers.arxiv_2509_12911.Defs
public import Papers.arxiv_2509_12911.ManyBody

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# GNS Representations and Automatic Local Tomography for Pure Spin States

Formalization of the GNS representation and pure-state local tomography results of Section 1.4
of van Luijk, Stottmeister, and Wilming (`arXiv:2509.12911v1`):

* The quasi-local spin $C^*$-algebra $\overline{\mathcal{A}_\Gamma}$ is the operator-norm
  closure of the finitely supported local algebra $\mathcal{A}_\Gamma$.
* In the GNS representation $(\mathcal{H}_\omega, \pi_\omega, \Omega_\omega)$ of any state $\omega$
  on $\overline{\mathcal{A}_\Gamma}$, disjoint regions $A \cap B = \emptyset$ yield commuting
  local von Neumann algebras $M_A = \pi_\omega(\mathcal{A}_A)''$ and
  $M_B = \pi_\omega(\mathcal{A}_B)''$.
* When $\omega$ is a **pure state**, its GNS representation $\pi_\omega$ is irreducible
  ($\pi_\omega(\overline{\mathcal{A}_\Gamma})'' = \mathcal{B}(\mathcal{H}_\omega)$), and
  **local tomography** $M_A \vee M_B = \mathcal{B}(\mathcal{H}_\omega)$ holds automatically for
  every bipartition $\Gamma = A \sqcup B$.

## Main declarations

* `Papers.arxiv_2509_12911.quasiLocalSpinCStarAlgebra`
* `Papers.arxiv_2509_12911.gnsSpinVonNeumann`
* `Papers.arxiv_2509_12911.gnsSpinVonNeumann_isCommutingPair`
* `Papers.arxiv_2509_12911.gnsSpinVonNeumann_hasLocalTomography_of_pure`
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct ENNReal lp ComplexOrder

namespace Papers.arxiv_2509_12911

section SpinGNS

variable (Γ : Type*) [DecidableEq Γ] (d : ℕ) [NeZero d]

/-- The **quasi-local spin $C^*$-algebra** $\overline{\mathcal{A}_\Gamma} \subseteq
\mathcal{B}(\mathcal{H}_{\mathrm{spin}})$, defined as the operator-norm topological closure of
the finitely supported algebra $\mathcal{A}_\Gamma$. -/
@[expose] noncomputable def quasiLocalSpinCStarAlgebra :
    StarSubalgebra ℂ (SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) :=
  (localSpinStarSubalgebra Γ d Set.univ).topologicalClosure

/-- Definitional unfolding of `quasiLocalSpinCStarAlgebra`. -/
theorem quasiLocalSpinCStarAlgebra_def :
    quasiLocalSpinCStarAlgebra Γ d =
      (localSpinStarSubalgebra Γ d Set.univ).topologicalClosure := rfl

/-- Membership in `quasiLocalSpinCStarAlgebra Γ d` is membership in the operator-norm closure of
`localSpinStarSubalgebra Γ d Set.univ`. -/
@[simp, grind =]
theorem mem_quasiLocalSpinCStarAlgebra_iff {T : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d} :
    T ∈ quasiLocalSpinCStarAlgebra Γ d ↔
      T ∈ closure (localSpinStarSubalgebra Γ d Set.univ :
        Set (SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d)) := Iff.rfl

instance instIsClosedQuasiLocal :
    IsClosed (quasiLocalSpinCStarAlgebra Γ d :
      Set (SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d)) :=
  StarSubalgebra.isClosed_topologicalClosure _

noncomputable instance instStarOrderedRingQuasiLocal :
    StarOrderedRing (quasiLocalSpinCStarAlgebra Γ d) where
  le_iff a b := by
    change (a : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) ≤ b ↔ _
    constructor
    · intro hab
      have hnonneg : (0 : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) ≤ (b - a : _) :=
        sub_nonneg.mpr hab
      have : StarModule ℝ (SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) :=
        ⟨fun r T ↦ by simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]⟩
      let dBA : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d :=
        ((b - a : quasiLocalSpinCStarAlgebra Γ d) : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d)
      let p : quasiLocalSpinCStarAlgebra Γ d :=
        ⟨cfc Real.sqrt dBA, cfc_mem Real.sqrt (b - a).2⟩
      refine ⟨star p * p, AddSubmonoid.subset_closure ⟨p, rfl⟩, ?_⟩
      apply Subtype.ext
      have hp_sa : IsSelfAdjoint (p : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) :=
        cfc_predicate Real.sqrt dBA
      have hp_sq : (p : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) * p = dBA := by
        change cfc Real.sqrt dBA * cfc Real.sqrt dBA = dBA
        rw [← cfc_mul Real.sqrt Real.sqrt dBA]
        have hcongr : (spectrum ℝ dBA).EqOn (fun t ↦ Real.sqrt t * Real.sqrt t) id :=
          fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hnonneg ht)
        rw [cfc_congr hcongr, cfc_id ℝ dBA]
      change (b : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) =
        (a : _) + star (p : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) * p
      rw [hp_sa.star_eq, hp_sq]
      exact (add_sub_cancel (a : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d) b).symm
    · rintro ⟨p, hp, rfl⟩
      rw [StarOrderedRing.le_iff]
      refine ⟨(p : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d), ?_, rfl⟩
      induction hp using AddSubmonoid.closure_induction with
      | mem _ hx =>
        obtain ⟨x, rfl⟩ := hx
        exact AddSubmonoid.subset_closure ⟨(x : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d), rfl⟩
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy

/-- GNS `⋆`-representation of the quasi-local spin algebra associated with a state `ω`. -/
@[expose] noncomputable def gnsRep
    (ω : quasiLocalSpinCStarAlgebra Γ d →ₚ[ℂ] ℂ) :
    quasiLocalSpinCStarAlgebra Γ d →⋆ₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) :=
  ω.gnsStarAlgHom

/-- Definitional unfolding of `gnsRep`. -/
theorem gnsRep_def (ω : quasiLocalSpinCStarAlgebra Γ d →ₚ[ℂ] ℂ) :
    gnsRep Γ d ω = ω.gnsStarAlgHom := rfl

/-- For a state $\omega$ on the quasi-local spin $C^*$-algebra $\overline{\mathcal{A}_\Gamma}$ and a
region $A \subseteq \Gamma$, `gnsSpinVonNeumann Γ d ω A` is the local von Neumann algebra
$M_A = \pi_\omega(\mathcal{A}_A)''$ acting on the GNS Hilbert space $\mathcal{H}_\omega$. -/
@[expose] noncomputable def gnsSpinVonNeumann
    (ω : quasiLocalSpinCStarAlgebra Γ d →ₚ[ℂ] ℂ) (A : Set Γ) :
    VonNeumannAlgebra ω.GNS :=
  VonNeumannAlgebra.adjoin
    (Set.range fun T : localSpinStarSubalgebra Γ d A ↦
      gnsRep Γ d ω ⟨T.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
        (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ A) T.2))⟩)

/-- Definitional unfolding of `gnsSpinVonNeumann`. -/
theorem gnsSpinVonNeumann_def (ω : quasiLocalSpinCStarAlgebra Γ d →ₚ[ℂ] ℂ) (A : Set Γ) :
    gnsSpinVonNeumann Γ d ω A =
      VonNeumannAlgebra.adjoin
        (Set.range fun T : localSpinStarSubalgebra Γ d A ↦
          gnsRep Γ d ω ⟨T.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
            (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ A) T.2))⟩) :=
  rfl

private theorem starAlgHom_adjoin_isCommutingPair
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : quasiLocalSpinCStarAlgebra Γ d →⋆ₐ[ℂ] (H →L[ℂ] H))
    {A B : Set Γ} (hdisj : Disjoint A B) :
    IsCommutingPair
      (VonNeumannAlgebra.adjoin
        (Set.range fun T : localSpinStarSubalgebra Γ d A ↦
          φ ⟨T.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
            (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ A) T.2))⟩))
      (VonNeumannAlgebra.adjoin
        (Set.range fun T : localSpinStarSubalgebra Γ d B ↦
          φ ⟨T.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
            (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ B) T.2))⟩)) := by
  refine VonNeumannAlgebra.adjoin_le_iff.mpr ?_
  rintro _ ⟨T_A, rfl⟩
  dsimp only
  let a_A : quasiLocalSpinCStarAlgebra Γ d :=
    ⟨T_A.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
      (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ A) T_A.2))⟩
  let x_A : H →L[ℂ] H := φ a_A
  have hB_le :
      VonNeumannAlgebra.adjoin
        (Set.range fun T : localSpinStarSubalgebra Γ d B ↦
          φ ⟨T.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
            (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ B) T.2))⟩) ≤
      (VonNeumannAlgebra.adjoin {x_A}).commutant := by
    refine VonNeumannAlgebra.adjoin_le_iff.mpr ?_
    rintro _ ⟨T_B, rfl⟩
    dsimp only
    let a_B : quasiLocalSpinCStarAlgebra Γ d :=
      ⟨T_B.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
        (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ B) T_B.2))⟩
    refine SetLike.mem_coe.mp ((VonNeumannAlgebra.coe_commutant_adjoin {x_A}).symm ▸
      Set.mem_centralizer_iff.mpr ?_)
    rintro g (hg | hg)
    · rw [Set.mem_singleton_iff.mp hg]
      change φ a_A * φ a_B = φ a_B * φ a_A
      rw [← map_mul φ, ← map_mul φ]
      congr 1; apply Subtype.ext
      exact localSpinStarSubalgebra_comm_of_disjoint Γ d hdisj T_A.2 T_B.2
    · rw [← star_eq_iff_star_eq.mp (Set.mem_singleton_iff.mp (Set.mem_star.mp hg))]
      change star (φ a_A) * φ a_B = φ a_B * star (φ a_A)
      rw [← map_star φ, ← map_mul φ, ← map_mul φ]
      congr 1; apply Subtype.ext
      exact localSpinStarSubalgebra_comm_of_disjoint Γ d hdisj (star_mem T_A.2) T_B.2
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun y hy ↦ ?_
  exact (VonNeumannAlgebra.mem_commutant_iff.mp (hB_le hy) x_A
    (VonNeumannAlgebra.subset_adjoin _ rfl)).symm

/-- **Disjoint regions yield commuting local von Neumann algebras** in the GNS representation of
any state $\omega$: if $A \cap B = \emptyset$, then $(M_A, M_B)$ is a commuting pair. -/
theorem gnsSpinVonNeumann_isCommutingPair
    (ω : quasiLocalSpinCStarAlgebra Γ d →ₚ[ℂ] ℂ) {A B : Set Γ} (hdisj : Disjoint A B) :
    IsCommutingPair (gnsSpinVonNeumann Γ d ω A) (gnsSpinVonNeumann Γ d ω B) :=
  starAlgHom_adjoin_isCommutingPair Γ d (gnsRep Γ d ω) hdisj

private def spinSubQ (R : Finset Γ) (q : R → Fin d) :
    Submodule ℂ (SpinHilbert Γ d) where
  carrier := {ψ | ∀ c : SpinConfig Γ d, (∃ x : R, c x.1 ≠ q x) → ψ c = 0}
  add_mem' ha hb c hc := by simp [ha c hc, hb c hc]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hψ c hc := by simp [hψ c hc]

omit [DecidableEq Γ] in
private theorem spinSubQ_closed (R : Finset Γ) (q : R → Fin d) :
    IsClosed (spinSubQ Γ d R q : Set (SpinHilbert Γ d)) := by
  have heq : (spinSubQ Γ d R q : Set (SpinHilbert Γ d)) =
      ⋂ c : {c : SpinConfig Γ d // ∃ x : R, c x.1 ≠ q x},
        {ψ : SpinHilbert Γ d | ψ c.1 = 0} := by ext ψ; simp [spinSubQ]
  rw [heq]; exact isClosed_iInter fun c ↦
    isClosed_eq ((lp.evalCLM ℂ (fun _ : SpinConfig Γ d ↦ ℂ) 2 c.1).continuous)
      continuous_const

private noncomputable def spinSet (R : Finset Γ) (p : R → Fin d) (c : SpinConfig Γ d) :
    SpinConfig Γ d :=
  Finsupp.onFinset (R ∪ c.support)
    (fun x ↦ if hx : x ∈ R then p ⟨x, hx⟩ else c x)
    (fun x hx ↦ by
      simp only [Finset.mem_union, Finsupp.mem_support_iff] at hx ⊢
      by_cases hxR : x ∈ R
      · exact Or.inl hxR
      · simp only [hxR, ↓reduceDIte] at hx; exact Or.inr hx)

@[simp]
private theorem spinSet_apply_mem {R : Finset Γ} (p : R → Fin d) (c : SpinConfig Γ d)
    {x : Γ} (hx : x ∈ R) : spinSet Γ d R p c x = p ⟨x, hx⟩ := by
  simp [spinSet, hx]

@[simp]
private theorem spinSet_apply_not_mem {R : Finset Γ} (p : R → Fin d) (c : SpinConfig Γ d)
    {x : Γ} (hx : x ∉ R) : spinSet Γ d R p c x = c x := by
  simp [spinSet, hx]

private noncomputable def spinSwap {R : Finset Γ} (p q u : R → Fin d) : R → Fin d := by
  classical
  exact if u = q then p else if u = p then q else u

omit [DecidableEq Γ] [NeZero d] in
private theorem spinSwap_involutive {R : Finset Γ} (p q u : R → Fin d) :
    spinSwap (Γ := Γ) (d := d) p q (spinSwap (Γ := Γ) (d := d) p q u) = u := by
  classical
  dsimp only [spinSwap]
  split_ifs <;> simp_all

private noncomputable def spinAct (R : Finset Γ) (p q : R → Fin d) (c : SpinConfig Γ d) :
    SpinConfig Γ d :=
  Finsupp.onFinset (R ∪ c.support)
    (fun x ↦ if hx : x ∈ R then spinSwap (Γ := Γ) (d := d) p q (fun y : R ↦ c y.1) ⟨x, hx⟩ else c x)
    (fun x hx ↦ by
      simp only [Finset.mem_union, Finsupp.mem_support_iff] at hx ⊢
      by_cases hxR : x ∈ R
      · exact Or.inl hxR
      · simp only [hxR, ↓reduceDIte] at hx; exact Or.inr hx)

private theorem spinAct_involutive (R : Finset Γ) (p q : R → Fin d) (c : SpinConfig Γ d) :
    spinAct Γ d R p q (spinAct Γ d R p q c) = c := by
  ext x; by_cases hx : x ∈ R
  · simp [spinAct, hx, spinSwap_involutive]
  · simp [spinAct, hx]

private theorem spinAct_eq_spinSet_of_eq (R : Finset Γ) (p q : R → Fin d)
    {c : SpinConfig Γ d} (hc : (fun x : R ↦ c x.1) = q) :
    spinAct Γ d R p q c = spinSet Γ d R p c := by
  classical
  have hswap_eq : spinSwap (Γ := Γ) (d := d) p q (fun x : R ↦ c x.1) = p := by
    dsimp only [spinSwap]; exact ite_eq_left_iff.mpr fun h ↦ absurd hc h
  ext w; by_cases hw : w ∈ R
  · simp only [spinAct, Finsupp.onFinset_apply, hw, ↓reduceDIte, hswap_eq, spinSet_apply_mem]
  · rw [spinAct, Finsupp.onFinset_apply, dite_eq_right_iff.mpr fun h ↦ absurd h hw,
      spinSet_apply_not_mem Γ d p c hw]

private noncomputable def spinUnit (R : Finset Γ) (p q : R → Fin d) :
    SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d :=
  have hmem_act : ∀ ψ : SpinHilbert Γ d, Memℓp (fun c ↦ ψ (spinAct Γ d R p q c)) 2 := fun ψ ↦
    memℓp_gen' (C := ‖ψ‖ ^ (2 : ℝ≥0∞).toReal) fun s ↦ by
      have hinj : Set.InjOn (spinAct Γ d R p q) (s : Set (SpinConfig Γ d)) :=
        (Function.Involutive.injective (spinAct_involutive Γ d R p q)).injOn
      have heq_sum : ∑ c ∈ s.image (spinAct Γ d R p q), ‖ψ c‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ c ∈ s, ‖ψ (spinAct Γ d R p q c)‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_image hinj
      rw [← heq_sum]
      exact lp.sum_rpow_le_norm_rpow (by norm_num) ψ _
  let W_lin : SpinHilbert Γ d →ₗ[ℂ] SpinHilbert Γ d :=
    { toFun := fun ψ ↦ ⟨fun c ↦ ψ (spinAct Γ d R p q c), hmem_act ψ⟩
      map_add' := fun _ _ ↦ by ext c; rfl
      map_smul' := fun _ _ ↦ by ext c; rfl }
  let W : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d :=
    W_lin.mkContinuous 1 fun ψ ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg ψ) fun s ↦ ?_
      have hinj : Set.InjOn (spinAct Γ d R p q) (s : Set (SpinConfig Γ d)) :=
        (Function.Involutive.injective (spinAct_involutive Γ d R p q)).injOn
      have heq_sum : ∑ c ∈ s.image (spinAct Γ d R p q), ‖ψ c‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ c ∈ s, ‖(W_lin ψ) c‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_image hinj
      rw [← heq_sum]
      exact lp.sum_rpow_le_norm_rpow (by norm_num) ψ _
  have : CompleteSpace (spinSubQ Γ d R q) := (spinSubQ_closed Γ d R q).completeSpace_coe
  W.comp (spinSubQ Γ d R q).starProjection

private theorem spinUnit_apply (R : Finset Γ) (p q : R → Fin d)
    (ψ : SpinHilbert Γ d) (z : SpinConfig Γ d) :
    spinUnit Γ d R p q ψ z =
      (have : CompleteSpace (spinSubQ Γ d R q) := (spinSubQ_closed Γ d R q).completeSpace_coe
       (spinSubQ Γ d R q).starProjection ψ) (spinAct Γ d R p q z) := rfl

private theorem spinUnit_basis (R : Finset Γ) (p q : R → Fin d) (c : SpinConfig Γ d) :
    spinUnit Γ d R p q (spinBasis Γ d c) =
      if (fun x : R ↦ c x.1) = q then spinBasis Γ d (spinSet Γ d R p c) else 0 := by
  classical
  have : CompleteSpace (spinSubQ Γ d R q) := (spinSubQ_closed Γ d R q).completeSpace_coe
  by_cases hc : (fun x : R ↦ c x.1) = q
  · simp only [hc, ↓reduceIte]
    have hmem : spinBasis Γ d c ∈ spinSubQ Γ d R q := by
      intro z ⟨x, hx⟩
      have hzc : z ≠ c := fun h ↦ hx (by rw [h, ← hc])
      exact spinBasis_apply_ne Γ d hzc
    have hproj : (spinSubQ Γ d R q).starProjection (spinBasis Γ d c) = spinBasis Γ d c :=
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := spinBasis Γ d c) hmem
        fun _ _ ↦ by simp
    refine lp.ext (funext fun z ↦ ?_)
    rw [spinUnit_apply, congrArg (fun ψ : SpinHilbert Γ d ↦ ψ (spinAct Γ d R p q z)) hproj]
    have hact_c_eq : spinAct Γ d R p q c = spinSet Γ d R p c :=
      spinAct_eq_spinSet_of_eq Γ d R p q hc
    by_cases hz : spinAct Γ d R p q z = c
    · have hzc : z = spinSet Γ d R p c :=
        ((spinAct_involutive Γ d R p q z).symm.trans (congrArg (spinAct Γ d R p q) hz)).trans
          hact_c_eq
      exact ((congrArg (spinBasis Γ d c) hz).trans (spinBasis_apply_eq Γ d c)).trans
        (((congrArg (spinBasis Γ d (spinSet Γ d R p c)) hzc).trans
          (spinBasis_apply_eq Γ d (spinSet Γ d R p c))).symm)
    · have hzc : z ≠ spinSet Γ d R p c := fun h ↦ hz (by rw [h, ← hact_c_eq, spinAct_involutive])
      exact (spinBasis_apply_ne Γ d hz).trans (spinBasis_apply_ne Γ d hzc).symm
  · simp only [hc, ↓reduceIte]
    have horth : spinBasis Γ d c ∈ (spinSubQ Γ d R q)ᗮ := by
      intro ψ hψ
      rw [inner_spinBasis_right]
      have hex : ∃ x : R, c x.1 ≠ q x := by
        by_contra hall; push Not at hall; exact hc (funext hall)
      rw [hψ c hex, star_zero]
    have hproj : (spinSubQ Γ d R q).starProjection (spinBasis Γ d c) = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _)
        (by simpa using horth)
    refine lp.ext (funext fun z ↦ ?_)
    rw [spinUnit_apply, congrArg (fun ψ : SpinHilbert Γ d ↦ ψ (spinAct Γ d R p q z)) hproj]
    rfl

private theorem spinUnit_supp (R : Finset Γ) (p q : R → Fin d) :
    HasFiniteSpinSupport Γ d R (spinUnit Γ d R p q) := by
  classical
  refine ⟨fun u v ↦ if u = p ∧ v = q then 1 else 0, fun σ τ ↦ ?_⟩
  rw [spinUnit_basis]
  by_cases hτ : (fun x : R ↦ τ x.1) = q
  · simp only [hτ, ↓reduceIte, inner_spinBasis_spinBasis, and_true]
    have hiff : σ = spinSet Γ d R p τ ↔
        ((∀ x ∉ R, σ x = τ x) ∧ (fun x : R ↦ σ x.1) = p) := by
      refine ⟨fun h1 ↦ ⟨fun x hx ↦ ?_, funext fun x ↦ ?_⟩, fun ⟨hout, hin⟩ ↦ ?_⟩
      · rw [h1, spinSet_apply_not_mem Γ d p τ hx]
      · rw [h1, spinSet_apply_mem Γ d p τ x.2]
      · refine Finsupp.ext fun x ↦ ?_
        by_cases hx : x ∈ R
        · rw [spinSet_apply_mem Γ d p τ hx]; exact congrFun hin ⟨x, hx⟩
        · rw [spinSet_apply_not_mem Γ d p τ hx]; exact hout x hx
    by_cases h1 : σ = spinSet Γ d R p τ
    · obtain ⟨hout, hin⟩ := hiff.mp h1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hout h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hin h)]
    · have h2 : ¬ ((∀ x ∉ R, σ x = τ x) ∧ (fun x : R ↦ σ x.1) = p) :=
        fun h ↦ h1 (hiff.mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      by_cases hout : ∀ x ∉ R, σ x = τ x
      · have hin : (fun x : R ↦ σ x.1) ≠ p := fun h ↦ h2 ⟨hout, h⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hout h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hin)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hout)]
  · simp only [hτ, ↓reduceIte, inner_zero_right, and_false]
    split_ifs <;> rfl

private theorem spinUnit_mul_inner_basis
    {Λ_A Λ_B Λ : Finset Γ} (hdisjAB : Disjoint Λ_A Λ_B) (hunion : Λ_A ∪ Λ_B = Λ)
    (u v : Λ → Fin d) (σ c : SpinConfig Γ d) :
    ⟪spinBasis Γ d σ,
      (spinUnit Γ d Λ_A
          (fun x : Λ_A ↦ u ⟨x.1, hunion ▸ Finset.mem_union_left _ x.2⟩)
          (fun x : Λ_A ↦ v ⟨x.1, hunion ▸ Finset.mem_union_left _ x.2⟩) *
        spinUnit Γ d Λ_B
          (fun x : Λ_B ↦ u ⟨x.1, hunion ▸ Finset.mem_union_right _ x.2⟩)
          (fun x : Λ_B ↦ v ⟨x.1, hunion ▸ Finset.mem_union_right _ x.2⟩))
        (spinBasis Γ d c)⟫_ℂ =
      if σ = spinSet Γ d Λ u c ∧ v = (fun x : Λ ↦ c x.1) then 1 else 0 := by
  let resA (w : Λ → Fin d) : Λ_A → Fin d := fun x ↦ w ⟨x.1, hunion ▸ Finset.mem_union_left _ x.2⟩
  let resB (w : Λ → Fin d) : Λ_B → Fin d := fun x ↦ w ⟨x.1, hunion ▸ Finset.mem_union_right _ x.2⟩
  change ⟪spinBasis Γ d σ,
      (spinUnit Γ d Λ_A (resA u) (resA v) * spinUnit Γ d Λ_B (resB u) (resB v))
        (spinBasis Γ d c)⟫_ℂ = _
  rw [mul_apply_eq_comp, spinUnit_basis Γ d Λ_B]
  by_cases hvB : (fun x : Λ_B ↦ c x.1) = resB v
  · simp only [hvB, ↓reduceIte, spinUnit_basis Γ d Λ_A]
    let cB : SpinConfig Γ d := spinSet Γ d Λ_B (resB u) c
    have hcB_A : (fun x : Λ_A ↦ cB x.1) = (fun x : Λ_A ↦ c x.1) := funext fun x ↦
      spinSet_apply_not_mem Γ d (resB u) c (Finset.disjoint_left.mp hdisjAB x.2)
    change ⟪spinBasis Γ d σ,
        if (fun x : Λ_A ↦ cB x.1) = resA v then
          spinBasis Γ d (spinSet Γ d Λ_A (resA u) cB) else 0⟫_ℂ = _
    rw [hcB_A]
    have hv_iff : (fun x : Λ_A ↦ c x.1) = resA v ↔ v = (fun x : Λ ↦ c x.1) := by
      refine ⟨fun hvA ↦ funext fun x ↦ ?_, fun hv ↦ funext fun x ↦ ?_⟩
      · have hx : x.1 ∈ Λ_A ∪ Λ_B := by rw [hunion]; exact x.2
        rcases Finset.mem_union.mp hx with hxA | hxB
        · exact (congrFun hvA ⟨x.1, hxA⟩).symm
        · exact (congrFun hvB ⟨x.1, hxB⟩).symm
      · dsimp only [resA]; rw [hv]
    by_cases hvA : (fun x : Λ_A ↦ c x.1) = resA v
    · have hv : v = (fun x : Λ ↦ c x.1) := hv_iff.mp hvA
      have hset_eq : spinSet Γ d Λ_A (resA u) cB = spinSet Γ d Λ u c := by
        refine Finsupp.ext fun x ↦ ?_
        by_cases hxA : x ∈ Λ_A
        · have hx : x ∈ Λ := hunion ▸ Finset.mem_union_left _ hxA
          rw [spinSet_apply_mem Γ d (resA u) cB hxA, spinSet_apply_mem Γ d u c hx]
        · rw [spinSet_apply_not_mem Γ d (resA u) cB hxA]
          by_cases hxB : x ∈ Λ_B
          · have hx : x ∈ Λ := hunion ▸ Finset.mem_union_right _ hxB
            rw [spinSet_apply_mem Γ d (resB u) c hxB, spinSet_apply_mem Γ d u c hx]
          · have hx : x ∉ Λ := fun hx ↦
              (Finset.mem_union.mp (by rw [hunion]; exact hx)).elim hxA hxB
            rw [spinSet_apply_not_mem Γ d (resB u) c hxB, spinSet_apply_not_mem Γ d u c hx]
      simp only [hvA, hv, hset_eq, ↓reduceIte, inner_spinBasis_spinBasis, and_true]
    · have hv : v ≠ (fun x : Λ ↦ c x.1) := fun h ↦ hvA (hv_iff.mpr h)
      simp only [hvA, hv, ↓reduceIte, inner_zero_right, and_false]
  · have hv : v ≠ (fun x : Λ ↦ c x.1) := fun h ↦ hvB (funext fun x ↦ by dsimp only [resB]; rw [h])
    simp only [hvB, hv, ↓reduceIte, map_zero, inner_zero_right, and_false]

private theorem starSubalgebra_sum_mem
    {R : Type*} [CommRing R] [StarRing R] {A : Type*} [Ring A] [StarRing A] [Algebra R A]
    [StarModule R A] (S : StarSubalgebra R A) {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, f i ∈ S) : (∑ i ∈ s, f i) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact S.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact S.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem starAlgHom_local_mem_sup
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : quasiLocalSpinCStarAlgebra Γ d →⋆ₐ[ℂ] (H →L[ℂ] H))
    {A B : Set Γ} (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ)
    (T : SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d)
    (hT_mem : T ∈ localSpinStarSubalgebra Γ d Set.univ) :
    φ ⟨T, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr (subset_closure hT_mem)⟩ ∈
      VonNeumannAlgebra.adjoin
        (Set.range fun S : localSpinStarSubalgebra Γ d A ↦
          φ ⟨S.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
            (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ A) S.2))⟩) ⊔
      VonNeumannAlgebra.adjoin
        (Set.range fun S : localSpinStarSubalgebra Γ d B ↦
          φ ⟨S.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
            (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ B) S.2))⟩) := by
  classical
  rcases hT_mem with ⟨Λ, -, ⟨K, hK⟩⟩
  let Λ_A : Finset Γ := Λ.filter (· ∈ A)
  let Λ_B : Finset Γ := Λ.filter (· ∈ B)
  have hΛ_union : Λ_A ∪ Λ_B = Λ := by
    ext y; simp only [Λ_A, Λ_B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      rcases (Set.mem_union _ _ _).mp (huniv ▸ Set.mem_univ y) with hyA | hyB
      · exact Or.inl ⟨hy, hyA⟩
      · exact Or.inr ⟨hy, hyB⟩
  have hdisjAB : Disjoint Λ_A Λ_B := Finset.disjoint_left.mpr fun y hyA hyB ↦
    Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hyA).2 (Finset.mem_filter.mp hyB).2
  let resA (u : Λ → Fin d) : Λ_A → Fin d :=
    fun x ↦ u ⟨x.1, hΛ_union ▸ Finset.mem_union_left _ x.2⟩
  let resB (u : Λ → Fin d) : Λ_B → Fin d :=
    fun x ↦ u ⟨x.1, hΛ_union ▸ Finset.mem_union_right _ x.2⟩
  have hT_eq : T = ∑ u : Λ → Fin d, ∑ v : Λ → Fin d,
      K u v • (spinUnit Γ d Λ_A (resA u) (resA v) * spinUnit Γ d Λ_B (resB u) (resB v)) := by
    have hbasis : ∀ c : SpinConfig Γ d,
        T (spinBasis Γ d c) =
          (∑ u : Λ → Fin d, ∑ v : Λ → Fin d,
            K u v • (spinUnit Γ d Λ_A (resA u) (resA v) * spinUnit Γ d Λ_B (resB u) (resB v)))
            (spinBasis Γ d c) := by
      intro c
      ext σ
      rw [← inner_spinBasis_left, ← inner_spinBasis_left, hK σ c]
      have happ :
          (∑ u : Λ → Fin d, ∑ v : Λ → Fin d,
            K u v • (spinUnit Γ d Λ_A (resA u) (resA v) * spinUnit Γ d Λ_B (resB u) (resB v)))
            (spinBasis Γ d c) =
          ∑ u : Λ → Fin d, ∑ v : Λ → Fin d,
            K u v • ((spinUnit Γ d Λ_A (resA u) (resA v) * spinUnit Γ d Λ_B (resB u) (resB v))
              (spinBasis Γ d c)) := by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
      rw [happ, inner_sum]
      by_cases hσc : ∀ x ∉ Λ, σ x = c x
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hσc h)]
        have hset_iff : ∀ u : Λ → Fin d, σ = spinSet Γ d Λ u c ↔ u = (fun x : Λ ↦ σ x.1) := by
          intro u
          refine ⟨fun hσ ↦ funext fun x ↦ ?_, fun hu ↦ Finsupp.ext fun x ↦ ?_⟩
          · rw [hσ, spinSet_apply_mem Γ d u c x.2]
          · by_cases hx : x ∈ Λ
            · rw [spinSet_apply_mem Γ d u c hx, hu]
            · rw [spinSet_apply_not_mem Γ d u c hx, hσc x hx]
        have hterm : ∀ u : Λ → Fin d,
            ⟪spinBasis Γ d σ, ∑ v : Λ → Fin d,
              K u v • ((spinUnit Γ d Λ_A (resA u) (resA v) * spinUnit Γ d Λ_B (resB u) (resB v))
                (spinBasis Γ d c))⟫_ℂ =
              if u = (fun x : Λ ↦ σ x.1) then K u (fun x : Λ ↦ c x.1) else 0 := by
          intro u
          rw [inner_sum]
          have hinner : ∀ v : Λ → Fin d,
              ⟪spinBasis Γ d σ,
                K u v • ((spinUnit Γ d Λ_A (resA u) (resA v) * spinUnit Γ d Λ_B (resB u) (resB v))
                  (spinBasis Γ d c))⟫_ℂ =
                if v = (fun x : Λ ↦ c x.1) then
                  if u = (fun x : Λ ↦ σ x.1) then K u v else 0 else 0 := by
            intro v
            rw [inner_smul_right, spinUnit_mul_inner_basis Γ d hdisjAB hΛ_union]
            simp only [hset_iff u]
            by_cases hu : u = (fun x : Λ ↦ σ x.1)
            · by_cases hv : v = (fun x : Λ ↦ c x.1)
              · simp only [hu, hv, and_self, ↓reduceIte, mul_one]
              · simp only [hu, hv, and_false, ↓reduceIte, mul_zero]
            · by_cases hv : v = (fun x : Λ ↦ c x.1)
              · simp only [hu, hv, false_and, ↓reduceIte, mul_zero]
              · simp only [hu, hv, false_and, ↓reduceIte, mul_zero]
          simp_rw [hinner]
          rw [Finset.sum_ite_eq']
          exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ (fun x : Λ ↦ c x.1)) h
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        exact (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ (fun x : Λ ↦ σ x.1)) h).symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσc)]
        symm
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hnot_set : σ ≠ spinSet Γ d Λ u c := fun hσ ↦ hσc fun x hx ↦ by
          rw [hσ, spinSet_apply_not_mem Γ d u c hx]
        rw [inner_smul_right, spinUnit_mul_inner_basis Γ d hdisjAB hΛ_union]
        simp only [hnot_set, false_and, ↓reduceIte, mul_zero]
    have hdense : DenseRange (Finsupp.linearCombination ℂ (spinBasis Γ d)) := by
      rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]; intro ψ
      rw [Metric.mem_closure_iff]; intro ε hε
      have hlim := lp.hasSum_single (E := fun _ : SpinConfig Γ d ↦ ℂ)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ψ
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
    exact ContinuousLinearMap.ext fun ψ ↦
      congrFun (hdense.equalizer T.continuous (ContinuousLinearMap.continuous _)
        (funext fun c ↦ by
          simp only [Function.comp_apply, Finsupp.linearCombination_apply, map_finsuppSum,
            map_smul, hbasis])) ψ
  let M_A := VonNeumannAlgebra.adjoin
    (Set.range fun S : localSpinStarSubalgebra Γ d A ↦
      φ ⟨S.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
        (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ A) S.2))⟩)
  let M_B := VonNeumannAlgebra.adjoin
    (Set.range fun S : localSpinStarSubalgebra Γ d B ↦
      φ ⟨S.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
        (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ B) S.2))⟩)
  let M_AB := M_A ⊔ M_B
  have hsub_eq : (⟨T, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
      (subset_closure ⟨Λ, Set.subset_univ _, ⟨K, hK⟩⟩)⟩ : quasiLocalSpinCStarAlgebra Γ d) =
      ∑ u : Λ → Fin d, ∑ v : Λ → Fin d,
        K u v •
          (⟨spinUnit Γ d Λ_A (resA u) (resA v), (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
              (subset_closure ⟨Λ_A, Set.subset_univ _, spinUnit_supp Γ d Λ_A _ _⟩)⟩ *
            ⟨spinUnit Γ d Λ_B (resB u) (resB v), (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
              (subset_closure ⟨Λ_B, Set.subset_univ _, spinUnit_supp Γ d Λ_B _ _⟩)⟩) := by
    apply Subtype.ext
    push_cast
    exact hT_eq
  have hpi_eq := congrArg φ hsub_eq
  refine (congrArg (· ∈ M_AB) hpi_eq).mpr ?_
  rw [map_sum φ]
  refine starSubalgebra_sum_mem M_AB.toStarSubalgebra _ _ fun u _ ↦ ?_
  rw [map_sum φ]
  refine starSubalgebra_sum_mem M_AB.toStarSubalgebra _ _ fun v _ ↦ ?_
  rw [map_smul φ, map_mul φ]
  refine M_AB.toStarSubalgebra.smul_mem (M_AB.toStarSubalgebra.mul_mem ?_ ?_) (K u v)
  · apply le_sup_left (a := M_A) (b := M_B)
    exact VonNeumannAlgebra.subset_adjoin _
      ⟨⟨spinUnit Γ d Λ_A (resA u) (resA v), ⟨Λ_A, fun y hy ↦ (Finset.mem_filter.mp hy).2,
        spinUnit_supp Γ d Λ_A _ _⟩⟩, rfl⟩
  · apply le_sup_right (a := M_A) (b := M_B)
    exact VonNeumannAlgebra.subset_adjoin _
      ⟨⟨spinUnit Γ d Λ_B (resB u) (resB v), ⟨Λ_B, fun y hy ↦ (Finset.mem_filter.mp hy).2,
        spinUnit_supp Γ d Λ_B _ _⟩⟩, rfl⟩

private theorem starAlgHom_adjoin_eq_top_of_dense
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : quasiLocalSpinCStarAlgebra Γ d →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : VonNeumannAlgebra.adjoin (Set.range φ) = ⊤)
    {A B : Set Γ} (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ) :
    VonNeumannAlgebra.adjoin
      (Set.range fun S : localSpinStarSubalgebra Γ d A ↦
        φ ⟨S.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
          (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ A) S.2))⟩) ⊔
    VonNeumannAlgebra.adjoin
      (Set.range fun S : localSpinStarSubalgebra Γ d B ↦
        φ ⟨S.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
          (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ B) S.2))⟩) = ⊤ := by
  let M_AB :=
    VonNeumannAlgebra.adjoin
      (Set.range fun S : localSpinStarSubalgebra Γ d A ↦
        φ ⟨S.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
          (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ A) S.2))⟩) ⊔
    VonNeumannAlgebra.adjoin
      (Set.range fun S : localSpinStarSubalgebra Γ d B ↦
        φ ⟨S.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr
          (subset_closure (localSpinStarSubalgebra_mono Γ d (Set.subset_univ B) S.2))⟩)
  have hcont : Continuous φ := by
    refine AddMonoidHomClass.continuous_of_bound φ 1 fun y ↦ ?_
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le φ y
  have hMAB_closed : IsClosed (M_AB : Set (H →L[ℂ] H)) := by
    rw [← Set.preimage_image_eq (M_AB : Set (H →L[ℂ] H)) ContinuousLinearMapWOT.ofCLM_injective]
    exact (VonNeumannAlgebra.isClosed_image_ofCLM M_AB).preimage
      ContinuousLinearMapWOT.continuous_ofCLM
  refine eq_top_iff.mpr (hirr ▸ VonNeumannAlgebra.adjoin_le_iff.mpr ?_)
  rintro _ ⟨x, rfl⟩
  have hx_cl : x.1 ∈ closure (localSpinStarSubalgebra Γ d Set.univ :
      Set (SpinHilbert Γ d →L[ℂ] SpinHilbert Γ d)) :=
    (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mp x.2
  let emb : (localSpinStarSubalgebra Γ d Set.univ) → quasiLocalSpinCStarAlgebra Γ d :=
    fun T ↦ ⟨T.1, (mem_quasiLocalSpinCStarAlgebra_iff Γ d).mpr (subset_closure T.2)⟩
  have hx_sub : x ∈ closure (Set.range emb) := by
    rw [Metric.mem_closure_iff] at hx_cl ⊢
    intro ε hε
    obtain ⟨t, ht_mem, ht_dist⟩ := hx_cl ε hε
    exact ⟨emb ⟨t, ht_mem⟩, ⟨⟨t, ht_mem⟩, rfl⟩, ht_dist⟩
  exact hMAB_closed.closure_subset_iff.mpr
    (by rintro _ ⟨_, ⟨⟨T, hT⟩, rfl⟩, rfl⟩; exact starAlgHom_local_mem_sup Γ d φ hdisj huniv T hT)
    (mem_closure_image hcont.continuousAt hx_sub)

/-- **Pure ground states satisfy local tomography for every bipartition**: if $\omega$ is a pure
state on the quasi-local spin algebra $\overline{\mathcal{A}_\Gamma}$ (i.e., an extreme point of
the state space), then its GNS representation $\pi_\omega$ is irreducible
($\pi_\omega(\overline{\mathcal{A}_\Gamma})'' = \top$), and hence for every bipartition
$\Gamma = A \sqcup B$, $M_A \vee M_B = \mathcal{B}(\mathcal{H}_\omega)$ (so in particular both
$M_A$ and $M_B$ are factors). -/
theorem gnsSpinVonNeumann_hasLocalTomography_of_pure
    (ω : quasiLocalSpinCStarAlgebra Γ d →ₚ[ℂ] ℂ)
    (hpure :
      ω.toWeakDual ∈ Set.extremePoints ℝ (TauCeti.stateSpace (quasiLocalSpinCStarAlgebra Γ d)))
    {A B : Set Γ} (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ) :
    HasLocalTomography (gnsSpinVonNeumann Γ d ω A) (gnsSpinVonNeumann Γ d ω B) := by
  have hω1 : ω 1 = 1 :=
    TauCeti.map_one_of_mem_stateSpace hpure.1
  have hirr_rep : ω.gnsStarAlgHom.IsIrreducible :=
    (PositiveLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_isIrreducible hω1).mp hpure
  have hirr : VonNeumannAlgebra.adjoin (Set.range ω.gnsStarAlgHom) = ⊤ :=
    (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_vonNeumannAlgebra_eq_top.mp hirr_rep).2
  exact starAlgHom_adjoin_eq_top_of_dense Γ d (gnsRep Γ d ω) hirr hdisj huniv

end SpinGNS

end Papers.arxiv_2509_12911
