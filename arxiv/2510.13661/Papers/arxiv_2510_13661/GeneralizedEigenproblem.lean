module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Information-Theoretic Security via Euclidean
   Geometry", arXiv:2510.13661 (v2), https://arxiv.org/abs/2510.13661. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13661.DualityAndKKT

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Generalized Eigenvalue Pencil and Diagonal LP Feasibility

Formalization of the restricted eigenvalue and generalized eigenvalue theory on the perturbation
subspace $\mathcal{S}^{\perp}$, simultaneous congruence diagonalization of the channel Gram pencil
$(V, \Lambda)$, spectral characterization of $\eta_{\mathrm{loc}}^{\mathrm{sec}}$, and Farkas-lemma
feasibility of the bounded diagonal multiplier LP for Emmanouil M. Athanasakos, Nicholas
Kalouptsidis, and Hariprasad Manjunath, *Local Information-Theoretic Security via Euclidean
Geometry* (`arXiv:2510.13661v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13661.finrank_perturbationSubspace`,
  `Papers.arxiv_2510_13661.maxEigOnPerturb`,
  `Papers.arxiv_2510_13661.IsGenEigenOnPerturb`,
  `Papers.arxiv_2510_13661.maxGenEigOnPerturb`,
  `Papers.arxiv_2510_13661.exists_genEigenBasis_on_perturb`,
  `Papers.arxiv_2510_13661.secretLocalContractionCoeff_eq_maxGenEigOnPerturb`:
  dimension $|\mathcal{X}| - 1$ of $\mathcal{S}^{\perp}$, restricted subspace eigenvalue and
  generalized eigenvalue problems, simultaneous congruence diagonalization, and equality
  $\eta_{\mathrm{loc}}^{\mathrm{sec}} = d_{\max}^{\perp}(V, \Lambda)$.
- `Papers.arxiv_2510_13661.sdpDualOpt_le_maxGenEigOnPerturb_mul`,
  `Papers.arxiv_2510_13661.sdpDualOpt_le_maxEigOnPerturb_mul`,
  `Papers.arxiv_2510_13661.sdpDualOpt_le_min_rate_leakage`:
  universal rate-dominant and leakage-dominant upper bounds on the dual SDP value.
- `Papers.arxiv_2510_13661.IsDiagLPFeasible`,
  `Papers.arxiv_2510_13661.IsPaperBoundedLPFeasible`,
  `Papers.arxiv_2510_13661.lp_feasibility_sufficient_condition`,
  `Papers.arxiv_2510_13661.lp_feasibility_sufficient_condition_on_perturb`:
  diagonal multiplier LP predicates and Farkas-lemma proof of the sufficient spectral feasibility
  condition $\lambda_{\max}^{\perp}(V) > (\Theta / R)\, d_{\max}^{\perp}(V, \Lambda)$.

## Source correspondence

- Section VII-B Theorem 12 (`thm:char_eta_loc_sec_final`, `eq:eta_loc_sec_is_lambda_max_final`) and
  Appendix J (`ath_SIC_EIT_v12.tex:1070-1079`, `1775-1804`):
  `secretLocalContractionCoeff_eq_maxGenEigOnPerturb`.
- Section V-C Theorem 8 (`thm:general_lp_for_multipliers`, `ath_SIC_EIT_v12.tex:837-850`), Lemma 9
  (`thm:lp_feasibility_condition_final_v2`, `eq:lp_feasibility_condition_formula_final_v2`), and
  Appendix F (`ath_SIC_EIT_v12.tex:856-865`, `1523-1583`):
  `IsDiagLPFeasible`, `IsPaperBoundedLPFeasible`, `lp_feasibility_sufficient_condition`,
  `lp_feasibility_sufficient_condition_on_perturb`.

## Formalization notes

See `Papers/arxiv_2510_13661/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
regarding the minimization vs. maximization sense and non-commuting LMI vs. diagonal LP
constraints in Section V-C Theorem 8 (`thm:general_lp_for_multipliers`).
-/

public section

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open Matrix Set

namespace Papers.arxiv_2510_13661

/-! ### Private Helpers -/

section Helpers

variable {X : Type*} [Fintype X]

private lemma dotProduct_self_nonneg' (v : X → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff' (v : X → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext x
    have hx : v x * v x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp h x (Finset.mem_univ x)
    exact mul_self_eq_zero.mp hx
  · rintro rfl
    simp

private lemma dotProduct_self_pos_of_ne_zero {v : X → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_nonneg' v) (Ne.symm (mt (dotProduct_self_eq_zero_iff' v).mp hv))

private lemma dotProduct_mulVec_comm_herm {A : Matrix X X ℝ} (hA : A.IsHermitian)
    (v w : X → ℝ) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  have hT : Aᵀ = A := by
    have := hA.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hT]

private lemma sum_smul_dotProduct_mulVec {ι : Type*} [Fintype ι] (A : Matrix X X ℝ)
    (v : ι → X → ℝ) (c d : ι → ℝ) :
    (∑ i, c i • v i) ⬝ᵥ (A *ᵥ ∑ j, d j • v j) =
      ∑ i, ∑ j, c i * d j * (v i ⬝ᵥ (A *ᵥ v j)) := by
  rw [Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

private lemma sum_smul_dotProduct {ι : Type*} [Fintype ι] (v : ι → X → ℝ) (c d : ι → ℝ) :
    (∑ i, c i • v i) ⬝ᵥ (∑ j, d j • v j) = ∑ i, ∑ j, c i * d j * (v i ⬝ᵥ v j) := by
  classical
  simpa only [Matrix.one_mulVec] using sum_smul_dotProduct_mulVec (1 : Matrix X X ℝ) v c d

private lemma eq_zero_of_card_le_one {pX : PMF X} (hcard : Fintype.card X ≤ 1)
    {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0) : L = 0 := by
  obtain ⟨x₀, _⟩ := pX.support_nonempty
  have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hcard
  have h1 : sqrtVec pX x₀ ≠ 0 := by
    intro h0
    have hsq := dotProduct_sqrtVec_self pX
    have hall : ∀ x : X, sqrtVec pX x * sqrtVec pX x = 0 := fun x ↦ by
      rw [Subsingleton.elim x x₀, h0, mul_zero]
    simp only [dotProduct, hall, Finset.sum_const_zero] at hsq
    norm_num at hsq
  have hLx0 : L x₀ * sqrtVec pX x₀ = 0 := by
    have hsum : L ⬝ᵥ sqrtVec pX = L x₀ * sqrtVec pX x₀ := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single x₀]
      · intro x _ hx; exact absurd (Subsingleton.elim x x₀) hx
      · intro hx; exact absurd (Finset.mem_univ x₀) hx
    rwa [hsum] at hL
  have hL0 : L x₀ = 0 := (mul_eq_zero.mp hLx0).resolve_right h1
  funext x
  rw [Subsingleton.elim x x₀, hL0]
  rfl

private lemma finset_sup'_eq_sSup_range {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    sSup (Set.range f) = Finset.univ.sup' Finset.univ_nonempty f := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty f) ?_
    rintro _ ⟨i, rfl⟩
    exact Finset.le_sup' f (Finset.mem_univ i)
  · rw [hi₀]
    refine le_csSup ⟨Finset.univ.sup' Finset.univ_nonempty f, ?_⟩ ⟨i₀, rfl⟩
    rintro _ ⟨i, rfl⟩
    exact Finset.le_sup' f (Finset.mem_univ i)

end Helpers

/-! ### 1. Maximum Eigenvalue and Generalized Eigenproblem on $\mathcal{S}^{\perp}$ -/

section GeneralizedEigen

variable {X : Type*}

/-- Dimension of the valid EIT perturbation subspace $\mathcal{S}^{\perp}$:
$\dim \mathcal{S}^{\perp} = |\mathcal{X}| - 1$. -/
theorem finrank_perturbationSubspace [Fintype X] (pX : PMF X) :
    Module.finrank ℝ (perturbationSubspace pX) = Fintype.card X - 1 := by
  have : Nonempty X := ⟨pX.support_nonempty.some⟩
  have hpos : 0 < Fintype.card X := Fintype.card_pos
  have hne : WithLp.toLp 2 (sqrtVec pX) ≠ 0 := by
    intro h0
    exact sqrtVec_ne_zero pX (congr_arg WithLp.ofLp h0)
  have hspan : Module.finrank ℝ (Submodule.span ℝ {WithLp.toLp 2 (sqrtVec pX)}) = 1 :=
    finrank_span_singleton hne
  have hadd :=
    Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {WithLp.toLp 2 (sqrtVec pX)})
  rw [finrank_euclideanSpace, hspan, ← perturbationSubspace_def] at hadd
  exact Nat.eq_sub_of_add_eq' hadd

/-- Largest eigenvalue $\lambda_{\max}^{\perp}(V)$ of a matrix `V` restricted to the valid EIT
perturbation subspace $\mathcal{S}^{\perp}$, defined as the supremum of subspace eigenvalues `d`
satisfying `w ⬝ᵥ (V *ᵥ L) = d * (w ⬝ᵥ L)` for all `w ∈ S^⊥` along some nonzero `L ∈ S^⊥`. -/
def maxEigOnPerturb [Fintype X] (pX : PMF X) (V : Matrix X X ℝ) : ℝ :=
  sSup {d : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧
    ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 → w ⬝ᵥ (V *ᵥ L) = d * (w ⬝ᵥ L)}

/-- Definitional unfolding of `maxEigOnPerturb`. -/
theorem maxEigOnPerturb_def [Fintype X] (pX : PMF X) (V : Matrix X X ℝ) :
    maxEigOnPerturb pX V =
      sSup {d : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧
        ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 → w ⬝ᵥ (V *ᵥ L) = d * (w ⬝ᵥ L)} := by rfl

/-- Generalized eigenpair `(d, L)` of the matrix pencil `(V, Λ)` restricted to the valid EIT
perturbation subspace $\mathcal{S}^{\perp}$: `L ∈ S^⊥ \ {0}` and
`w ⬝ᵥ (V *ᵥ L) = d * (w ⬝ᵥ (Λ *ᵥ L))` for all `w ∈ S^⊥`. -/
@[expose]
def IsGenEigenOnPerturb [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (d : ℝ) (L : X → ℝ) : Prop :=
  L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧
    ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 → w ⬝ᵥ (V *ᵥ L) = d * (w ⬝ᵥ (Λ *ᵥ L))

/-- Unfolding characterization of `IsGenEigenOnPerturb`. -/
@[simp, grind =]
theorem isGenEigenOnPerturb_iff [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (d : ℝ)
    (L : X → ℝ) :
    IsGenEigenOnPerturb pX V Λ d L ↔
      L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧
        ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 → w ⬝ᵥ (V *ᵥ L) = d * (w ⬝ᵥ (Λ *ᵥ L)) := by rfl

/-- When `V` and `Λ` are symmetric and fix `sqrtVec pX`, the variational generalized eigenpair
condition on $\mathcal{S}^{\perp}$ is equivalent to the full-space equation `V *ᵥ L = d • (Λ *ᵥ L)`
for `L ∈ S^⊥ \ {0}`. -/
theorem isGenEigenOnPerturb_iff_mulVec [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ} {d : ℝ}
    {L : X → ℝ} (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hV_eig : V *ᵥ sqrtVec pX = sqrtVec pX) (hΛ_eig : Λ *ᵥ sqrtVec pX = sqrtVec pX) :
    IsGenEigenOnPerturb pX V Λ d L ↔
      L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧ V *ᵥ L = d • (Λ *ᵥ L) := by
  rw [isGenEigenOnPerturb_iff]
  constructor
  · rintro ⟨hL, hLne, hall⟩
    refine ⟨hL, hLne, ?_⟩
    set r : X → ℝ := V *ᵥ L - d • (Λ *ᵥ L)
    have hVL : (V *ᵥ L) ⬝ᵥ sqrtVec pX = 0 := by
      rw [dotProduct_comm, dotProduct_mulVec_comm_herm hV, hV_eig, hL]
    have hΛL : (Λ *ᵥ L) ⬝ᵥ sqrtVec pX = 0 := by
      rw [dotProduct_comm, dotProduct_mulVec_comm_herm hΛ, hΛ_eig, hL]
    have hr_orth : r ⬝ᵥ sqrtVec pX = 0 := by
      simp only [r, sub_dotProduct, smul_dotProduct, smul_eq_mul, hVL, hΛL, mul_zero, sub_self]
    have hr_sq : r ⬝ᵥ r = 0 := by
      have h1 := hall r hr_orth
      simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linarith
    exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff' r).mp hr_sq)
  · rintro ⟨hL, hLne, heq⟩
    refine ⟨hL, hLne, fun w _ ↦ ?_⟩
    rw [heq, dotProduct_smul, smul_eq_mul]

/-- Largest generalized eigenvalue $d_{\max}^{\perp}(V, \Lambda)$ of the pencil $(V, \Lambda)$
restricted to $\mathcal{S}^{\perp}$. -/
def maxGenEigOnPerturb [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) : ℝ :=
  sSup {d : ℝ | ∃ L : X → ℝ, IsGenEigenOnPerturb pX V Λ d L}

/-- Definitional unfolding of `maxGenEigOnPerturb`. -/
theorem maxGenEigOnPerturb_def [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) :
    maxGenEigOnPerturb pX V Λ = sSup {d : ℝ | ∃ L : X → ℝ, IsGenEigenOnPerturb pX V Λ d L} := by rfl

/-- Simultaneous congruence diagonalization of `(V, Λ)` on the valid perturbation subspace
$\mathcal{S}^{\perp}$: under symmetry of `V, Λ` and positive definiteness of `Λ` on
$\mathcal{S}^{\perp}$, there exist `M = |X| - 1` generalized eigenvalues `d` and a
`Λ`-orthonormal spanning family `u` of generalized eigenvectors of `(V, Λ)` on
$\mathcal{S}^{\perp}$. -/
theorem exists_genEigenBasis_on_perturb [Fintype X] (pX : PMF X) {V Λ : Matrix X X ℝ}
    (hV : V.IsHermitian) (hΛ : Λ.IsHermitian) (hΛpos : IsPosDefOnPerturb pX Λ) :
    ∃ (d : Fin (Fintype.card X - 1) → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ),
      (∀ i, u i ⬝ᵥ sqrtVec pX = 0) ∧
      (∀ i, u i ≠ 0) ∧
      (∀ i j, u i ⬝ᵥ (Λ *ᵥ u j) = if i = j then 1 else 0) ∧
      (∀ i j, u i ⬝ᵥ (V *ᵥ u j) = if i = j then d i else 0) ∧
      (∀ i, IsGenEigenOnPerturb pX V Λ (d i) (u i)) ∧
      (∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 →
        ∃ c : Fin (Fintype.card X - 1) → ℝ, L = ∑ i, c i • u i) := by
  let M := Fintype.card X - 1
  let b : OrthonormalBasis (Fin M) ℝ (perturbationSubspace pX) :=
    (stdOrthonormalBasis ℝ (perturbationSubspace pX)).reindex
      (finCongr (finrank_perturbationSubspace pX))
  let v : Fin M → X → ℝ := fun i ↦ (b i : EuclideanSpace ℝ X).ofLp
  have hv_orth : ∀ i, v i ⬝ᵥ sqrtVec pX = 0 := fun i ↦
    (mem_perturbationSubspace_iff pX _).mp (b i).2
  have hv_onb : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0 := fun i j ↦ by
    have hor := orthonormal_iff_ite.mp b.orthonormal i j
    change inner ℝ (b i : EuclideanSpace ℝ X) (b j : EuclideanSpace ℝ X) = _ at hor
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hor
  have hv_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ i, (L ⬝ᵥ v i) • v i := fun L hL ↦ by
    let x : perturbationSubspace pX := ⟨WithLp.toLp 2 L, (mem_perturbationSubspace_iff pX _).mpr hL⟩
    have hx := b.sum_repr' x
    have hval := congr_arg (fun y : perturbationSubspace pX ↦ (y : EuclideanSpace ℝ X).ofLp) hx
    have hcoeff : ∀ i, inner ℝ (b i) x = L ⬝ᵥ v i := fun i ↦ by
      change inner ℝ (b i : EuclideanSpace ℝ X) (WithLp.toLp 2 L) = L ⬝ᵥ v i
      simp [v, EuclideanSpace.inner_eq_star_dotProduct]
    simpa [x, v, hcoeff] using hval.symm
  let Λ_res : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ v i ⬝ᵥ (Λ *ᵥ v j)
  let V_res : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ v i ⬝ᵥ (V *ᵥ v j)
  have hquad_res : ∀ (A : Matrix X X ℝ) (c e : Fin M → ℝ),
      (∑ i, c i • v i) ⬝ᵥ (A *ᵥ ∑ j, e j • v j) =
        c ⬝ᵥ ((Matrix.of fun i j ↦ v i ⬝ᵥ (A *ᵥ v j)) *ᵥ e) := fun A c e ↦ by
    rw [sum_smul_dotProduct_mulVec]
    change (∑ i, ∑ j, c i * e j * (v i ⬝ᵥ (A *ᵥ v j))) =
      ∑ i, c i * ∑ j, (v i ⬝ᵥ (A *ᵥ v j)) * e j
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hΛ_herm : Λ_res.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Λ_res, Matrix.of_apply]
    exact dotProduct_mulVec_comm_herm hΛ (v j) (v i)
  have hV_symm : V_res.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, V_res, Matrix.of_apply]
    exact dotProduct_mulVec_comm_herm hV (v j) (v i)
  have hΛ_posDef : Λ_res.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hΛ_herm, fun c hc ↦ ?_⟩
    simp only [star_trivial]
    rw [← hquad_res Λ c c]
    set L : X → ℝ := ∑ i, c i • v i
    have hL_orth : L ⬝ᵥ sqrtVec pX = 0 := by
      rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [smul_dotProduct, smul_eq_mul, hv_orth i, mul_zero]
    have hL_ne : L ≠ 0 := by
      intro h0
      have hsq : L ⬝ᵥ L = c ⬝ᵥ c := by
        rw [sum_smul_dotProduct]
        simp only [hv_onb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        rfl
      rw [h0, dotProduct_zero] at hsq
      exact hc ((dotProduct_self_eq_zero_iff' c).mp hsq.symm)
    exact hΛpos L hL_orth hL_ne
  obtain ⟨P, d, hP, hPΛP, hPVP⟩ := hΛ_posDef.exists_simultaneous_congruence_diag hV_symm
  let u : Fin M → X → ℝ := fun j ↦ ∑ k : Fin M, P k j • v k
  have hu_orth : ∀ j, u j ⬝ᵥ sqrtVec pX = 0 := fun j ↦ by
    dsimp only [u]
    rw [sum_dotProduct]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, hv_orth k, mul_zero]
  have hu_quad : ∀ (A : Matrix X X ℝ) (i j : Fin M),
      u i ⬝ᵥ (A *ᵥ u j) =
        (Pᵀ * (Matrix.of fun a b ↦ v a ⬝ᵥ (A *ᵥ v b)) * P) i j := fun A i j ↦ by
    dsimp only [u]
    rw [hquad_res A (fun k ↦ P k i) (fun l ↦ P l j)]
    change (∑ k, P k i * ∑ l, (v k ⬝ᵥ (A *ᵥ v l)) * P l j) =
      ∑ l, (∑ k, P k i * (v k ⬝ᵥ (A *ᵥ v l))) * P l j
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hu_Λ : ∀ i j, u i ⬝ᵥ (Λ *ᵥ u j) = if i = j then 1 else 0 := fun i j ↦ by
    rw [hu_quad Λ i j]
    change (Pᵀ * Λ_res * P) i j = if i = j then 1 else 0
    rw [hPΛP, Matrix.one_apply]
  have hu_V : ∀ i j, u i ⬝ᵥ (V *ᵥ u j) = if i = j then d i else 0 := fun i j ↦ by
    rw [hu_quad V i j]
    change (Pᵀ * V_res * P) i j = if i = j then d i else 0
    rw [hPVP, Matrix.diagonal_apply]
  have hu_ne : ∀ i, u i ≠ 0 := fun i h0 ↦ by
    have h1 := hu_Λ i i
    simp [h0] at h1
  have hu_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → ∃ c : Fin M → ℝ, L = ∑ i, c i • u i := by
    intro L hL
    have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    let a : Fin M → ℝ := fun k ↦ L ⬝ᵥ v k
    let c : Fin M → ℝ := P⁻¹ *ᵥ a
    have hPc : P *ᵥ c = a := by
      simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec]
    refine ⟨c, ?_⟩
    calc L = ∑ k, a k • v k := hv_span L hL
      _ = ∑ k, (∑ j, P k j * c j) • v k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk := congr_fun hPc k
            simpa only [Matrix.mulVec, dotProduct] using congr_arg (· • v k) hk.symm
      _ = ∑ j, c j • u j := by
            simp only [u, Finset.smul_sum, Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_smul, mul_comm]
  have hu_eig : ∀ i, IsGenEigenOnPerturb pX V Λ (d i) (u i) := fun i ↦ by
    refine ⟨hu_orth i, hu_ne i, fun w hw ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hu_span w hw
    rw [sum_dotProduct, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul, hu_V, hu_Λ]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  exact ⟨d, u, hu_orth, hu_ne, hu_Λ, hu_V, hu_eig, hu_span⟩

/-- For any `Λ`-orthonormal generalized eigenbasis `(d, u)` on $\mathcal{S}^{\perp}$ with
`M ≠ 0`, `maxGenEigOnPerturb pX V Λ` equals `Finset.univ.sup' _ d`. -/
theorem maxGenEigOnPerturb_eq_sup' [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    {M : ℕ} [NeZero M] {d : Fin M → ℝ} {u : Fin M → X → ℝ}
    (hu_orth : ∀ i, u i ⬝ᵥ sqrtVec pX = 0)
    (hu_Λ : ∀ i j, u i ⬝ᵥ (Λ *ᵥ u j) = if i = j then 1 else 0)
    (hu_V : ∀ i j, u i ⬝ᵥ (V *ᵥ u j) = if i = j then d i else 0)
    (hu_eig : ∀ i, IsGenEigenOnPerturb pX V Λ (d i) (u i))
    (hu_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → ∃ c : Fin M → ℝ, L = ∑ i, c i • u i) :
    maxGenEigOnPerturb pX V Λ = Finset.univ.sup' Finset.univ_nonempty d := by
  rw [maxGenEigOnPerturb_def, ← finset_sup'_eq_sSup_range]
  congr 1
  ext μ
  constructor
  · rintro ⟨L, hL_orth, hL_ne, hL_eig⟩
    obtain ⟨c, rfl⟩ := hu_span L hL_orth
    have hc_ne : ∃ k : Fin M, c k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hL_ne (by simp [hall])
    obtain ⟨k, hck⟩ := hc_ne
    have hkeq := hL_eig (u k) (hu_orth k)
    have h1 : u k ⬝ᵥ (V *ᵥ ∑ j, c j • u j) = c k * d k := by
      rw [Matrix.mulVec_sum, dotProduct_sum]
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hu_V]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : u k ⬝ᵥ (Λ *ᵥ ∑ j, c j • u j) = c k := by
      rw [Matrix.mulVec_sum, dotProduct_sum]
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hu_Λ]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h1, h2] at hkeq
    exact ⟨k, mul_right_cancel₀ hck (by linarith)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨u i, hu_eig i⟩

/-- Generalized Rayleigh quotient bound on $\mathcal{S}^{\perp}$: for all `L ∈ S^⊥`,
`L ⬝ᵥ (V *ᵥ L) ≤ maxGenEigOnPerturb pX V Λ * (L ⬝ᵥ (Λ *ᵥ L))`. -/
theorem dotProduct_mulVec_le_maxGenEigOnPerturb [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    (hV : V.IsHermitian) (hΛ : Λ.IsHermitian) (hΛpos : IsPosDefOnPerturb pX Λ)
    {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0) :
    L ⬝ᵥ (V *ᵥ L) ≤ maxGenEigOnPerturb pX V Λ * (L ⬝ᵥ (Λ *ᵥ L)) := by
  by_cases hcard : 2 ≤ Fintype.card X
  · have : NeZero (Fintype.card X - 1) := ⟨by omega⟩
    obtain ⟨d, u, hu_orth, _, hu_Λ, hu_V, hu_eig, hu_span⟩ :=
      exists_genEigenBasis_on_perturb pX hV hΛ hΛpos
    rw [maxGenEigOnPerturb_eq_sup' hu_orth hu_Λ hu_V hu_eig hu_span]
    obtain ⟨c, rfl⟩ := hu_span L hL
    have hLV : (∑ i, c i • u i) ⬝ᵥ (V *ᵥ ∑ j, c j • u j) = ∑ i, c i ^ 2 * d i := by
      rw [sum_smul_dotProduct_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hu_V, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    have hLΛ : (∑ i, c i • u i) ⬝ᵥ (Λ *ᵥ ∑ j, c j • u j) = ∑ i, c i ^ 2 := by
      rw [sum_smul_dotProduct_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hu_Λ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        sq]
    rw [hLV, hLΛ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : d i ≤ Finset.univ.sup' Finset.univ_nonempty d :=
      Finset.le_sup' d (Finset.mem_univ i)
    nlinarith [sq_nonneg (c i)]
  · rw [eq_zero_of_card_le_one (by omega) hL]
    simp

/-- Attainment of `maxGenEigOnPerturb pX V Λ` by a `Λ`-unit generalized eigenvector in
$\mathcal{S}^{\perp}$ whenever `2 ≤ Fintype.card X`. -/
theorem exists_maxGenEigOnPerturb_attained [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    (hcard : 2 ≤ Fintype.card X) (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hΛpos : IsPosDefOnPerturb pX Λ) :
    ∃ L : X → ℝ, IsGenEigenOnPerturb pX V Λ (maxGenEigOnPerturb pX V Λ) L ∧
      L ⬝ᵥ (Λ *ᵥ L) = 1 ∧ L ⬝ᵥ (V *ᵥ L) = maxGenEigOnPerturb pX V Λ := by
  have : NeZero (Fintype.card X - 1) := ⟨by omega⟩
  obtain ⟨d, u, hu_orth, _, hu_Λ, hu_V, hu_eig, hu_span⟩ :=
    exists_genEigenBasis_on_perturb pX hV hΛ hΛpos
  have hmax := maxGenEigOnPerturb_eq_sup' hu_orth hu_Λ hu_V hu_eig hu_span
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  refine ⟨u i₀, ?_, ?_, ?_⟩
  · rw [hmax, hi₀]; exact hu_eig i₀
  · simpa using hu_Λ i₀ i₀
  · rw [hmax, hi₀]; simpa using hu_V i₀ i₀

/-- `maxGenEigOnPerturb pX V Λ` is nonnegative whenever `V` is positive semidefinite and `Λ` is
positive definite on $\mathcal{S}^{\perp}$. -/
theorem maxGenEigOnPerturb_nonneg [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    (hV : V.PosSemidef) (hΛ : Λ.IsHermitian) (hΛpos : IsPosDefOnPerturb pX Λ) :
    0 ≤ maxGenEigOnPerturb pX V Λ := by
  by_cases hcard : 2 ≤ Fintype.card X
  · obtain ⟨L, _, _, hLV⟩ := exists_maxGenEigOnPerturb_attained hcard hV.isHermitian hΛ hΛpos
    rw [← hLV]
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV).2 L
  · rw [maxGenEigOnPerturb_def]
    have hemp : {d : ℝ | ∃ L : X → ℝ, IsGenEigenOnPerturb pX V Λ d L} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro L ⟨hL, hLne, _⟩
      exact hLne (eq_zero_of_card_le_one (by omega) hL)
    rw [hemp, Real.sSup_empty]

/-- Spectral characterization of the secret local contraction coefficient:
$\eta_{\mathrm{loc}}^{\mathrm{sec}} = d_{\max}^{\perp}(V, \Lambda)$ for any symmetric matrices `V`
and `Λ` with `Λ` positive definite on $\mathcal{S}^{\perp}$. -/
theorem secretLocalContractionCoeff_eq_maxGenEigOnPerturb [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hΛpos : IsPosDefOnPerturb pX Λ) :
    secretLocalContractionCoeff pX V Λ = maxGenEigOnPerturb pX V Λ := by
  by_cases hcard : 2 ≤ Fintype.card X
  · obtain ⟨L₀, hL₀_eig, hL₀_Λ, hL₀_V⟩ :=
      exists_maxGenEigOnPerturb_attained hcard hV hΛ hΛpos
    rw [secretLocalContractionCoeff_def]
    have hmem : maxGenEigOnPerturb pX V Λ ∈
        {r : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ 0 < L ⬝ᵥ (Λ *ᵥ L) ∧
          r = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L))} :=
      ⟨L₀, hL₀_eig.1, by linarith, by rw [hL₀_V, hL₀_Λ, div_one]⟩
    have hbd : ∀ r ∈ {r : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ 0 < L ⬝ᵥ (Λ *ᵥ L) ∧
        r = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L))}, r ≤ maxGenEigOnPerturb pX V Λ := by
      rintro _ ⟨L, hL, hLΛ, rfl⟩
      exact (div_le_iff₀ hLΛ).mpr (dotProduct_mulVec_le_maxGenEigOnPerturb hV hΛ hΛpos hL)
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hbd) (le_csSup ⟨_, hbd⟩ hmem)
  · rw [secretLocalContractionCoeff_def, maxGenEigOnPerturb_def]
    have h1 : {r : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ 0 < L ⬝ᵥ (Λ *ᵥ L) ∧
        r = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L))} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro L ⟨hL, hpos, _⟩
      rw [eq_zero_of_card_le_one (by omega) hL, Matrix.mulVec_zero, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have h2 : {d : ℝ | ∃ L : X → ℝ, IsGenEigenOnPerturb pX V Λ d L} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro L ⟨hL, hLne, _⟩
      exact hLne (eq_zero_of_card_le_one (by omega) hL)
    rw [h1, h2]

/-- The leakage-axis point `(0, maxGenEigOnPerturb pX V Λ)` is SDP-dual feasible whenever
`0 ≤ maxGenEigOnPerturb pX V Λ`. -/
theorem isSDPDualFeasible_zero_maxGenEigOnPerturb [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hΛpos : IsPosDefOnPerturb pX Λ) (hnn : 0 ≤ maxGenEigOnPerturb pX V Λ) :
    IsSDPDualFeasible pX V Λ 0 (maxGenEigOnPerturb pX V Λ) := by
  refine ⟨le_rfl, hnn, fun L hL ↦ ?_⟩
  rw [zero_mul, zero_add]
  exact dotProduct_mulVec_le_maxGenEigOnPerturb hV hΛ hΛpos hL

/-- Leakage-regime upper bound on `sdpDualOpt`:
`sdpDualOpt pX V Λ R Θ ≤ maxGenEigOnPerturb pX V Λ * Θ`. -/
theorem sdpDualOpt_le_maxGenEigOnPerturb_mul [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} {R Θ : ℝ} (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hΛpos : IsPosDefOnPerturb pX Λ) (hnn : 0 ≤ maxGenEigOnPerturb pX V Λ)
    (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) :
    sdpDualOpt pX V Λ R Θ ≤ maxGenEigOnPerturb pX V Λ * Θ := by
  rw [sdpDualOpt_def]
  have hfeas := isSDPDualFeasible_zero_maxGenEigOnPerturb hV hΛ hΛpos hnn
  have hbdd : BddBelow {v : ℝ | ∃ ρ ν : ℝ, IsSDPDualFeasible pX V Λ ρ ν ∧ v = ρ * R + ν * Θ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, ν, ⟨hρ, hν, _⟩, rfl⟩
    exact add_nonneg (mul_nonneg hρ hR) (mul_nonneg hν hΘ)
  exact (csInf_le hbdd ⟨0, maxGenEigOnPerturb pX V Λ, hfeas, rfl⟩).trans (by simp)

private lemma maxEigOnPerturb_eq_maxGenEig_one [Fintype X] [DecidableEq X]
    (pX : PMF X) (V : Matrix X X ℝ) :
    maxEigOnPerturb pX V = maxGenEigOnPerturb pX V (1 : Matrix X X ℝ) := by
  simp only [maxEigOnPerturb_def, maxGenEigOnPerturb_def, isGenEigenOnPerturb_iff,
    Matrix.one_mulVec]

/-- Standard Rayleigh quotient bound on $\mathcal{S}^{\perp}$: for every `L ∈ S^⊥`,
`L ⬝ᵥ (V *ᵥ L) ≤ maxEigOnPerturb pX V * (L ⬝ᵥ L)`. -/
theorem dotProduct_mulVec_le_maxEigOnPerturb [Fintype X] {pX : PMF X} {V : Matrix X X ℝ}
    (hV : V.IsHermitian) {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0) :
    L ⬝ᵥ (V *ᵥ L) ≤ maxEigOnPerturb pX V * (L ⬝ᵥ L) := by
  classical
  have h1pos : IsPosDefOnPerturb pX (1 : Matrix X X ℝ) := fun u _ hune ↦ by
    rw [Matrix.one_mulVec]
    exact dotProduct_self_pos_of_ne_zero hune
  rw [maxEigOnPerturb_eq_maxGenEig_one pX V]
  simpa only [Matrix.one_mulVec] using
    dotProduct_mulVec_le_maxGenEigOnPerturb hV Matrix.isHermitian_one h1pos hL

/-- `maxEigOnPerturb pX V` is nonnegative whenever `V` is positive semidefinite. -/
theorem maxEigOnPerturb_nonneg [Fintype X] {pX : PMF X} {V : Matrix X X ℝ} (hV : V.PosSemidef) :
    0 ≤ maxEigOnPerturb pX V := by
  classical
  have h1pos : IsPosDefOnPerturb pX (1 : Matrix X X ℝ) := fun u _ hune ↦ by
    rw [Matrix.one_mulVec]
    exact dotProduct_self_pos_of_ne_zero hune
  rw [maxEigOnPerturb_eq_maxGenEig_one pX V]
  exact maxGenEigOnPerturb_nonneg hV Matrix.isHermitian_one h1pos

/-- Attainment of `maxEigOnPerturb pX V` by a unit eigenvector in $\mathcal{S}^{\perp}$ whenever
`2 ≤ Fintype.card X`. -/
theorem exists_maxEigOnPerturb_attained [Fintype X] {pX : PMF X} {V : Matrix X X ℝ}
    (hcard : 2 ≤ Fintype.card X) (hV : V.IsHermitian) :
    ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧ L ⬝ᵥ L = 1 ∧
      L ⬝ᵥ (V *ᵥ L) = maxEigOnPerturb pX V ∧
      ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 → w ⬝ᵥ (V *ᵥ L) = maxEigOnPerturb pX V * (w ⬝ᵥ L) := by
  classical
  have h1pos : IsPosDefOnPerturb pX (1 : Matrix X X ℝ) := fun u _ hune ↦ by
    rw [Matrix.one_mulVec]
    exact dotProduct_self_pos_of_ne_zero hune
  obtain ⟨L, hLeig, hL1, hLV⟩ :=
    exists_maxGenEigOnPerturb_attained hcard hV Matrix.isHermitian_one h1pos
  rw [← maxEigOnPerturb_eq_maxGenEig_one pX V] at hLeig hLV
  refine ⟨L, hLeig.1, hLeig.2.1, ?_, hLV, fun w hw ↦ ?_⟩
  · simpa only [Matrix.one_mulVec] using hL1
  · simpa only [Matrix.one_mulVec] using hLeig.2.2 w hw

/-- The rate-axis point `(maxEigOnPerturb pX V, 0)` is SDP-dual feasible whenever
`0 ≤ maxEigOnPerturb pX V`. -/
theorem isSDPDualFeasible_maxEigOnPerturb_zero [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} (hV : V.IsHermitian) (hnn : 0 ≤ maxEigOnPerturb pX V) :
    IsSDPDualFeasible pX V Λ (maxEigOnPerturb pX V) 0 := by
  refine ⟨hnn, le_rfl, fun L hL ↦ ?_⟩
  rw [zero_mul, add_zero]
  exact dotProduct_mulVec_le_maxEigOnPerturb hV hL

/-- Rate-regime upper bound on `sdpDualOpt`:
`sdpDualOpt pX V Λ R Θ ≤ maxEigOnPerturb pX V * R`. -/
theorem sdpDualOpt_le_maxEigOnPerturb_mul [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} {R Θ : ℝ} (hV : V.IsHermitian) (hnn : 0 ≤ maxEigOnPerturb pX V)
    (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) :
    sdpDualOpt pX V Λ R Θ ≤ maxEigOnPerturb pX V * R := by
  rw [sdpDualOpt_def]
  have hfeas := isSDPDualFeasible_maxEigOnPerturb_zero (Λ := Λ) hV hnn
  have hbdd : BddBelow {v : ℝ | ∃ ρ ν : ℝ, IsSDPDualFeasible pX V Λ ρ ν ∧ v = ρ * R + ν * Θ} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, ν, ⟨hρ, hν, _⟩, rfl⟩
    exact add_nonneg (mul_nonneg hρ hR) (mul_nonneg hν hΘ)
  exact (csInf_le hbdd ⟨maxEigOnPerturb pX V, 0, hfeas, rfl⟩).trans (by simp)

/-- Combined rate/leakage universal upper bound for any wiretap channel:
`sdpDualOpt pX V Λ R Θ ≤ min (maxEigOnPerturb pX V * R) (maxGenEigOnPerturb pX V Λ * Θ)`. -/
theorem sdpDualOpt_le_min_rate_leakage [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    {R Θ : ℝ} (hV : V.PosSemidef) (hΛ : Λ.IsHermitian) (hΛpos : IsPosDefOnPerturb pX Λ)
    (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) :
    sdpDualOpt pX V Λ R Θ ≤
      min (maxEigOnPerturb pX V * R) (maxGenEigOnPerturb pX V Λ * Θ) :=
  le_min
    (sdpDualOpt_le_maxEigOnPerturb_mul hV.isHermitian (maxEigOnPerturb_nonneg hV) hR hΘ)
    (sdpDualOpt_le_maxGenEigOnPerturb_mul hV.isHermitian hΛ hΛpos
      (maxGenEigOnPerturb_nonneg hV hΛ hΛpos) hR hΘ)

end GeneralizedEigen

/-! ### 2. Diagonal Multiplier LP and Farkas Feasibility Condition -/

section DiagonalLPFeasibility

/-- Feasibility predicate for the 2-variable diagonal multiplier LP:
$\rho \ge 0$, $\nu \ge 0$, and $\rho + \nu a_j \ge b_j$ for all $j$. -/
@[expose]
def IsDiagLPFeasible {ι : Type*} (a b : ι → ℝ) (ρ ν : ℝ) : Prop :=
  0 ≤ ρ ∧ 0 ≤ ν ∧ ∀ j, b j ≤ ρ + ν * a j

/-- Unfolding characterization of `IsDiagLPFeasible`. -/
@[simp, grind =]
theorem isDiagLPFeasible_iff {ι : Type*} (a b : ι → ℝ) (ρ ν : ℝ) :
    IsDiagLPFeasible a b ρ ν ↔ 0 ≤ ρ ∧ 0 ≤ ν ∧ ∀ j, b j ≤ ρ + ν * a j := by rfl

/-- Feasibility predicate for the upper-bounded diagonal multiplier LP:
`IsDiagLPFeasible a b ρ ν` together with $\rho R + \nu \Theta \le C_{\max}$. -/
def IsPaperBoundedLPFeasible {ι : Type*} (a b : ι → ℝ) (R Θ Cmax ρ ν : ℝ) : Prop :=
  IsDiagLPFeasible a b ρ ν ∧ ρ * R + ν * Θ ≤ Cmax

/-- Definitional unfolding of `IsPaperBoundedLPFeasible`. -/
theorem isPaperBoundedLPFeasible_def {ι : Type*} (a b : ι → ℝ) (R Θ Cmax ρ ν : ℝ) :
    IsPaperBoundedLPFeasible a b R Θ Cmax ρ ν ↔
      IsDiagLPFeasible a b ρ ν ∧ ρ * R + ν * Θ ≤ Cmax := by rfl

/-- Expanded unfolding characterization of `IsPaperBoundedLPFeasible`. -/
@[simp, grind =]
theorem isPaperBoundedLPFeasible_iff {ι : Type*} (a b : ι → ℝ) (R Θ Cmax ρ ν : ℝ) :
    IsPaperBoundedLPFeasible a b R Θ Cmax ρ ν ↔
      0 ≤ ρ ∧ 0 ≤ ν ∧ (∀ j, b j ≤ ρ + ν * a j) ∧ ρ * R + ν * Θ ≤ Cmax := by
  rw [isPaperBoundedLPFeasible_def, isDiagLPFeasible_iff, and_assoc, and_assoc]

/-- Sufficient spectral condition for feasibility of the bounded diagonal multiplier LP: under
$\lambda_V^* > (\Theta / R) \max_j d_j$ with $\lambda_j > 0$, $d_j \ge 0$, $R > 0$, and
$\Theta > 0$, the bounded diagonal multiplier LP with $C_{\max} = \lambda_V^* R$ is feasible,
proved via Farkas' lemma (`Matrix.exists_mulVec_le_iff_not_exists_dual`). -/
theorem lp_feasibility_sufficient_condition {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam d : ι → ℝ} {R Θ lamVMax : ℝ}
    (hlam : ∀ j, 0 < lam j) (hd : ∀ j, 0 ≤ d j) (hR : 0 < R) (hΘ : 0 < Θ)
    (hcond : lamVMax > (Θ / R) * Finset.univ.sup' Finset.univ_nonempty d) :
    ∃ ρ ν : ℝ, IsPaperBoundedLPFeasible lam (fun j ↦ d j * lam j) R Θ (lamVMax * R) ρ ν := by
  let D : Matrix (ι ⊕ Unit ⊕ Fin 2) (Fin 2) ℝ := Matrix.of fun row col ↦
    match row with
    | Sum.inl j => if col = 0 then -lam j else -1
    | Sum.inr (Sum.inl ()) => if col = 0 then Θ else R
    | Sum.inr (Sum.inr k) => if col = k then -1 else 0
  let rhs : ι ⊕ Unit ⊕ Fin 2 → ℝ := fun row ↦
    match row with
    | Sum.inl j => -(d j * lam j)
    | Sum.inr (Sum.inl ()) => lamVMax * R
    | Sum.inr (Sum.inr _) => 0
  have hno_dual : ¬ ∃ w : ι ⊕ Unit ⊕ Fin 2 → ℝ, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ rhs < 0 := by
    rintro ⟨w, hw, hDw, hwd⟩
    let y : ι → ℝ := fun j ↦ w (Sum.inl j)
    let yM : ℝ := w (Sum.inr (Sum.inl ()))
    let s0 : ℝ := w (Sum.inr (Sum.inr 0))
    have hy : ∀ j, 0 ≤ y j := fun j ↦ hw (Sum.inl j)
    have hs0 : 0 ≤ s0 := hw (Sum.inr (Sum.inr 0))
    have hD0 : (Dᵀ *ᵥ w) 0 = 0 := congr_fun hDw 0
    have hD0_eq : (∑ j : ι, (-lam j) * y j) + (Θ * yM + (-s0)) = 0 := by
      change (∑ row : ι ⊕ Unit ⊕ Fin 2, D row 0 * w row) = 0 at hD0
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, D, Matrix.of_apply,
        ↓reduceIte, Fin.isValue, zero_ne_one, zero_mul, add_zero, neg_one_mul] at hD0
      exact hD0
    have hΘ_bound : ∑ j : ι, lam j * y j ≤ Θ * yM := by
      have hneg : ∑ j : ι, (-lam j) * y j = -(∑ j : ι, lam j * y j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hwd_eq : w ⬝ᵥ rhs = lamVMax * R * yM - ∑ j : ι, d j * lam j * y j := by
      change (∑ row : ι ⊕ Unit ⊕ Fin 2, w row * rhs row) = _
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, rhs, y, yM, mul_zero,
        add_zero]
      have hneg : ∑ j : ι, y j * -(d j * lam j) = -(∑ j : ι, d j * lam j * y j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    set dmax := Finset.univ.sup' Finset.univ_nonempty d
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    have hdmax_nn : 0 ≤ dmax := (hd j₀).trans (Finset.le_sup' d (Finset.mem_univ j₀))
    have hratio : dmax < lamVMax * R / Θ := by
      rw [lt_div_iff₀ hΘ]
      have hmul := (mul_lt_mul_iff_right₀ hR).mpr hcond
      have hsimp : Θ / R * dmax * R = dmax * Θ := by field_simp [hR.ne']
      linarith
    have hratio_pos : 0 < lamVMax * R / Θ := lt_of_le_of_lt hdmax_nn hratio
    have hsum_le : ∑ j : ι, d j * lam j * y j ≤ (lamVMax * R / Θ) * ∑ j : ι, lam j * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdj : d j ≤ lamVMax * R / Θ :=
        (Finset.le_sup' d (Finset.mem_univ j)).trans hratio.le
      have hly : 0 ≤ lam j * y j := mul_nonneg (hlam j).le (hy j)
      have hmul := mul_le_mul_of_nonneg_right hdj hly
      linarith
    have hbound : (lamVMax * R / Θ) * ∑ j : ι, lam j * y j ≤ lamVMax * R * yM := by
      calc (lamVMax * R / Θ) * ∑ j : ι, lam j * y j
          ≤ (lamVMax * R / Θ) * (Θ * yM) :=
            mul_le_mul_of_nonneg_left hΘ_bound hratio_pos.le
        _ = lamVMax * R * yM := by field_simp [hΘ.ne']
    linarith
  obtain ⟨x, hx⟩ := (Matrix.exists_mulVec_le_iff_not_exists_dual D rhs).mpr hno_dual
  refine ⟨x 1, x 0, ?_⟩
  rw [isPaperBoundedLPFeasible_iff]
  refine ⟨?_, ?_, fun j ↦ ?_, ?_⟩
  · have h1 := hx (Sum.inr (Sum.inr 1))
    change (∑ col : Fin 2, D (Sum.inr (Sum.inr 1)) col * x col) ≤ rhs (Sum.inr (Sum.inr 1)) at h1
    rw [Fin.sum_univ_two] at h1
    simp only [D, rhs, Matrix.of_apply, Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, zero_add,
      neg_one_mul] at h1
    linarith
  · have h0 := hx (Sum.inr (Sum.inr 0))
    change (∑ col : Fin 2, D (Sum.inr (Sum.inr 0)) col * x col) ≤ rhs (Sum.inr (Sum.inr 0)) at h0
    rw [Fin.sum_univ_two] at h0
    simp only [D, rhs, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_mul, add_zero,
      neg_one_mul] at h0
    linarith
  · have hj := hx (Sum.inl j)
    change (∑ col : Fin 2, D (Sum.inl j) col * x col) ≤ rhs (Sum.inl j) at hj
    rw [Fin.sum_univ_two] at hj
    simp only [D, rhs, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte] at hj
    linarith
  · have hM := hx (Sum.inr (Sum.inl ()))
    change (∑ col : Fin 2, D (Sum.inr (Sum.inl ())) col * x col) ≤
      rhs (Sum.inr (Sum.inl ())) at hM
    rw [Fin.sum_univ_two] at hM
    simp only [D, rhs, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte] at hM
    linarith

/-- Instantiation of the Farkas feasibility condition directly on a wiretap channel `(pX, V, Λ)`
and its generalized eigenbasis `(d, u)` on $\mathcal{S}^{\perp}$: setting
`lam j := (u j ⬝ᵥ u j)⁻¹`, the spectral condition
`maxEigOnPerturb pX V > (Θ / R) * maxGenEigOnPerturb pX V Λ` guarantees feasibility of the
bounded diagonal LP with `Cmax = maxEigOnPerturb pX V * R`. -/
theorem lp_feasibility_sufficient_condition_on_perturb {X : Type*} [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} {R Θ : ℝ} (hcard : 2 ≤ Fintype.card X)
    (hV : V.PosSemidef) (hΛ : Λ.IsHermitian) (hΛpos : IsPosDefOnPerturb pX Λ)
    (hR : 0 < R) (hΘ : 0 < Θ)
    (hcond : maxEigOnPerturb pX V > (Θ / R) * maxGenEigOnPerturb pX V Λ) :
    ∃ (d : Fin (Fintype.card X - 1) → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ) (ρ ν : ℝ),
      (∀ i, IsGenEigenOnPerturb pX V Λ (d i) (u i)) ∧
      (∀ i j, u i ⬝ᵥ (Λ *ᵥ u j) = if i = j then 1 else 0) ∧
      IsPaperBoundedLPFeasible (fun j ↦ (u j ⬝ᵥ u j)⁻¹)
        (fun j ↦ d j * (u j ⬝ᵥ u j)⁻¹) R Θ (maxEigOnPerturb pX V * R) ρ ν := by
  have : NeZero (Fintype.card X - 1) := ⟨by omega⟩
  obtain ⟨d, u, hu_orth, hu_ne, hu_Λ, hu_V, hu_eig, hu_span⟩ :=
    exists_genEigenBasis_on_perturb pX hV.isHermitian hΛ hΛpos
  have hmax := maxGenEigOnPerturb_eq_sup' hu_orth hu_Λ hu_V hu_eig hu_span
  rw [hmax] at hcond
  have hlam : ∀ j, 0 < (u j ⬝ᵥ u j)⁻¹ := fun j ↦
    inv_pos.mpr (dotProduct_self_pos_of_ne_zero (hu_ne j))
  have hd : ∀ j, 0 ≤ d j := fun j ↦ by
    have hVjj : u j ⬝ᵥ (V *ᵥ u j) = d j := by simpa using hu_V j j
    rw [← hVjj]
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV).2 (u j)
  obtain ⟨ρ, ν, hfeas⟩ := lp_feasibility_sufficient_condition hlam hd hR hΘ hcond
  exact ⟨d, u, ρ, ν, hu_eig, hu_Λ, hfeas⟩

end DiagonalLPFeasibility

end Papers.arxiv_2510_13661

end
