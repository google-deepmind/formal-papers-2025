module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García Meixide, "Covariance as a
   commutator", arXiv:2508.09102, https://arxiv.org/abs/2508.09102. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# Hilbert-Space Orthogonal Decomposition, Quotient, and $L^2(P)$ Commutators

This module formalizes the Hilbert-space algebra on $H = L^2(P)$ from Section 2 of
`arxiv.tex` (`arXiv:2508.09102`):

- The constant-one element `oneLp P`, scalar embedding `eta P : ℝ →L[ℝ] Lp ℝ 2 P`, expectation
  functional `expFunctional P : Lp ℝ 2 P →L[ℝ] ℝ`, and centering projection
  `centerOp P : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P`.
- The orthogonal direct-sum decomposition $H = \eta(\mathbb{R}) \oplus \ker P$
  (`prop_decomposition_orthogonal`, `prop_decomposition_isCompl`, `prop_decomposition_unique`).
- The parameter-space quotient isomorphism $H / \ker P \simeq_\mathbb{R} \eta(\mathbb{R})
  \simeq_\mathbb{R} \mathbb{R}$ (`paramQuotientEquiv`, `paramQuotientEquivReal`).
- The covariance commutator identity $[P, \otimes](X, Y) = \mathrm{Cov}_P(X, Y)$ (`prop_cov_lp2`)
  for all $X, Y \in L^2(P)$, and the product--centering commutator identity $[\otimes, T](X, Y)$
  both almost everywhere for $X, Y \in L^2(P)$ (`prop_prod_cent_ae`) and in $L^2(P)$ when
  $X, Y \in L^4(P)$ (`prop_prod_cent_hilbert`).

## Main declarations

- `Papers.arxiv_2508_09102.oneLp`, `eta`, `expFunctional`, `centerOp`
- `Papers.arxiv_2508_09102.prop_decomposition_isCompl`, `prop_decomposition_unique`
- `Papers.arxiv_2508_09102.paramQuotientEquiv`, `paramQuotientEquivReal`
- `Papers.arxiv_2508_09102.prop_cov_lp2`, `prop_prod_cent_ae`, `prop_prod_cent_hilbert`

## Source correspondence

Source: `arxiv.tex` (`arXiv:2508.09102`).

- Section 2 setup (L88–L94): `oneLp`, `eta`, `expFunctional`, `centerOp`, `mulLp2`.
- `\label{prop:decomposition}`: `expFunctional_eq_inner_one`, `zeroMeanL2_eq_ker_expFunctional`,
  `range_eta_eq_orthogonal_zeroMeanL2`, `prop_decomposition_orthogonal`,
  `prop_decomposition_isCompl`, `prop_decomposition_unique`.
- Remark "Parameters as quotient classes" (L111–L130): `paramQuotientEquiv`,
  `paramQuotientEquivReal`, `quotient_mk_eq_eta_expFunctional`, `quotient_mk_eq_iff`.
- `\label{def:comm}` (Hilbert-space reading): `hilbertCommExpMul`, `hilbertCommMulCenter`,
  `hilbertCommCenterExp`.
- `\label{prop:cov}`: `prop_cov_lp2`.
- `\label{prop:prod-cent}`: `prop_prod_cent_ae`, `prop_prod_cent_hilbert`.

## Formalization Notes

See `Papers/arxiv_2508_09102/Errata.lean` and `README.md#formalization-notes` for
counterexamples showing that $L^2(P)$ is not closed under pointwise multiplication and that the
literal centering operator $T_H = \mathrm{Id}_H - \eta \circ P$ annihilates $\eta(\mathbb{R})$.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2508_09102

section BasicOperators

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The constant-one element of $L^2(P)$ for a probability measure $P$. -/
@[expose] noncomputable def oneLp (P : Measure 𝒳) [IsProbabilityMeasure P] : Lp ℝ 2 P :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)

/-- Definitional unfolding of `oneLp`. -/
lemma oneLp_def (P : Measure 𝒳) [IsProbabilityMeasure P] :
    oneLp P = indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ) :=
  rfl

/-- Almost-everywhere equality `(oneLp P : 𝒳 → ℝ) =ᵐ[P] 1`. -/
theorem oneLp_ae_eq_one (P : Measure 𝒳) [IsProbabilityMeasure P] :
    (oneLp P : 𝒳 → ℝ) =ᵐ[P] fun _ ↦ 1 := by
  have h : (oneLp P : 𝒳 → ℝ) =ᵐ[P] Set.univ.indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [h] with x hx
  rw [hx, Set.indicator_of_mem (Set.mem_univ x)]

/-- Under a probability measure $P$, `oneLp P` has unit $L^2(P)$ inner product with itself. -/
theorem inner_oneLp_oneLp (P : Measure 𝒳) [IsProbabilityMeasure P] :
    ⟪oneLp P, oneLp P⟫_ℝ = 1 := by
  rw [oneLp_def, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    MeasurableSet.univ MeasurableSet.univ, Set.univ_inter, probReal_univ]

/-- Under a probability measure $P$, `oneLp P` has $L^2(P)$ norm $1$. -/
@[simp]
theorem norm_oneLp (P : Measure 𝒳) [IsProbabilityMeasure P] :
    ‖oneLp P‖ = 1 := by
  have hsq : ‖oneLp P‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_oneLp_oneLp]
  nlinarith [norm_nonneg (oneLp P)]

/-- Under a probability measure $P$, `oneLp P` is nonzero. -/
theorem oneLp_ne_zero (P : Measure 𝒳) [IsProbabilityMeasure P] :
    oneLp P ≠ 0 := by
  intro h0
  have h := norm_oneLp P
  rw [h0, norm_zero] at h
  norm_num at h

/-- The canonical scalar embedding $\eta : \mathbb{R} \to L^2(P)$ sending $a \mapsto a \cdot 1$. -/
@[expose] noncomputable def eta (P : Measure 𝒳) [IsProbabilityMeasure P] :
    ℝ →L[ℝ] Lp ℝ 2 P :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (oneLp P)

/-- Definitional unfolding of `eta`. -/
lemma eta_def (P : Measure 𝒳) [IsProbabilityMeasure P] :
    eta P = (ContinuousLinearMap.id ℝ ℝ).smulRight (oneLp P) :=
  rfl

/-- Evaluation of `eta P` on a scalar $a \in \mathbb{R}$. -/
@[simp]
theorem eta_apply (P : Measure 𝒳) [IsProbabilityMeasure P] (a : ℝ) :
    eta P a = a • oneLp P :=
  rfl

/-- Almost-everywhere evaluation of `eta P a`. -/
theorem eta_ae_eq_const (P : Measure 𝒳) [IsProbabilityMeasure P] (a : ℝ) :
    (eta P a : 𝒳 → ℝ) =ᵐ[P] fun _ ↦ a := by
  filter_upwards [Lp.coeFn_smul a (oneLp P), oneLp_ae_eq_one P] with x hx h1
  rw [eta_apply, hx, Pi.smul_apply, h1, smul_eq_mul, mul_one]

/-- `eta P` preserves norms up to absolute value. -/
theorem norm_eta (P : Measure 𝒳) [IsProbabilityMeasure P] (a : ℝ) :
    ‖eta P a‖ = |a| := by
  rw [eta_apply, norm_smul, Real.norm_eq_abs, norm_oneLp, mul_one]

/-- `eta P` is injective. -/
theorem eta_injective (P : Measure 𝒳) [IsProbabilityMeasure P] :
    Function.Injective (eta P) := by
  intro a b hab
  have h : eta P (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hn := congrArg norm h
  rw [norm_eta, norm_zero, abs_eq_zero, sub_eq_zero] at hn
  exact hn

/-- The expectation continuous linear functional $P : L^2(P) \to \mathbb{R}$,
$f \mapsto \mathbb{E}_P[f] = \langle f, 1 \rangle_{L^2(P)}$. -/
@[expose] noncomputable def expFunctional (P : Measure 𝒳) [IsProbabilityMeasure P] :
    Lp ℝ 2 P →L[ℝ] ℝ :=
  innerSL ℝ (oneLp P)

/-- Definitional unfolding of `expFunctional`. -/
lemma expFunctional_def (P : Measure 𝒳) [IsProbabilityMeasure P] :
    expFunctional P = innerSL ℝ (oneLp P) :=
  rfl

/-- Riesz representation identity for `prop:decomposition`: $Pf = \langle f, 1 \rangle$. -/
theorem expFunctional_eq_inner_one (P : Measure 𝒳) [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    expFunctional P f = ⟪f, oneLp P⟫_ℝ := by
  rw [expFunctional_def, innerSL_apply_apply, real_inner_comm]

/-- Evaluation of `expFunctional P` as the Bochner integral $\int f\,\mathrm{d}P$. -/
@[simp]
theorem expFunctional_apply (P : Measure 𝒳) [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    expFunctional P f = ∫ x, f x ∂P := by
  rw [expFunctional_def, innerSL_apply_apply, oneLp_def, L2.inner_indicatorConstLp_one,
    setIntegral_univ]

/-- `expFunctional P` is a left inverse to `eta P`. -/
theorem expFunctional_eta (P : Measure 𝒳) [IsProbabilityMeasure P] (a : ℝ) :
    expFunctional P (eta P a) = a := by
  rw [expFunctional_eq_inner_one, eta_apply, inner_smul_left, RCLike.conj_to_real,
    inner_oneLp_oneLp, mul_one]

/-- The centering operator $T = \mathrm{Id}_H - \eta \circ P : L^2(P) \to L^2(P)$. -/
@[expose] noncomputable def centerOp (P : Measure 𝒳) [IsProbabilityMeasure P] :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  ContinuousLinearMap.id ℝ (Lp ℝ 2 P) - (eta P).comp (expFunctional P)

/-- Definitional unfolding of `centerOp`. -/
lemma centerOp_def (P : Measure 𝒳) [IsProbabilityMeasure P] :
    centerOp P = ContinuousLinearMap.id ℝ (Lp ℝ 2 P) - (eta P).comp (expFunctional P) :=
  rfl

/-- Pointwise evaluation of `centerOp P`. -/
@[simp]
theorem centerOp_apply (P : Measure 𝒳) [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    centerOp P f = f - eta P (expFunctional P f) :=
  rfl

/-- `centerOp P` coincides with the orthogonal projection of $L^2(P)$ onto `zeroMeanL2 P`. -/
theorem centerOp_eq_starProjection (P : Measure 𝒳) [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    centerOp P f = ((zeroMeanL2 P).starProjection f : Lp ℝ 2 P) := by
  rw [centerOp_apply, eta_apply, expFunctional_apply, oneLp_def,
    starProjection_zeroMeanL2_apply P f]

/-- Almost-everywhere evaluation of `centerOp P f`. -/
theorem centerOp_ae_eq (P : Measure 𝒳) [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    (centerOp P f : 𝒳 → ℝ) =ᵐ[P] fun x ↦ f x - expFunctional P f := by
  filter_upwards [Lp.coeFn_sub f (eta P (expFunctional P f)),
    eta_ae_eq_const P (expFunctional P f)] with x hsub heta
  rw [centerOp_apply, hsub, Pi.sub_apply, heta]

/-- Every centered variable `centerOp P f` lies in `zeroMeanL2 P`. -/
theorem centerOp_mem_zeroMeanL2 (P : Measure 𝒳) [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    centerOp P f ∈ zeroMeanL2 P := by
  rw [centerOp_eq_starProjection]
  exact Submodule.starProjection_apply_mem (zeroMeanL2 P) f

/-- Expectation of a centered variable vanishes: $P(Tf) = 0$. -/
theorem expFunctional_centerOp (P : Measure 𝒳) [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    expFunctional P (centerOp P f) = 0 := by
  rw [expFunctional_apply]
  exact mem_zeroMeanL2_iff.mp (centerOp_mem_zeroMeanL2 P f)

/-- Centering annihilates constants: $T(\eta(a)) = 0$. -/
theorem centerOp_eta (P : Measure 𝒳) [IsProbabilityMeasure P] (a : ℝ) :
    centerOp P (eta P a) = 0 := by
  rw [centerOp_apply, expFunctional_eta, sub_self]

/-- Centering is idempotent: $T(Tf) = Tf$. -/
theorem centerOp_centerOp (P : Measure 𝒳) [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    centerOp P (centerOp P f) = centerOp P f := by
  rw [centerOp_apply, expFunctional_centerOp, map_zero, sub_zero]

end BasicOperators

section DecompositionAndQuotient

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `zeroMeanL2 P` coincides with the kernel of `expFunctional P`. -/
theorem zeroMeanL2_eq_ker_expFunctional (P : Measure 𝒳) [IsProbabilityMeasure P] :
    zeroMeanL2 P = LinearMap.ker (expFunctional P).toLinearMap := by
  ext f
  rw [mem_zeroMeanL2_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, expFunctional_apply]

/-- The range of $\eta$ is the orthogonal complement of `zeroMeanL2 P`. -/
theorem range_eta_eq_orthogonal_zeroMeanL2 (P : Measure 𝒳) [IsProbabilityMeasure P] :
    LinearMap.range (eta P).toLinearMap = (zeroMeanL2 P)ᗮ := by
  have hspan : LinearMap.range (eta P).toLinearMap = Submodule.span ℝ {oneLp P} := by
    ext f
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
    · simpa [eta_apply] using ha
    · simpa [eta_apply] using ha
  rw [hspan, zeroMeanL2_eq_orthogonal_span_one, oneLp_def]
  exact (Submodule.orthogonal_orthogonal (Submodule.span ℝ
    {indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)})).symm

/-- Decomposition (`prop:decomposition`): $\eta(\mathbb{R})$ and $\ker P = L^2_0(P)$ are
orthogonal subspaces of $L^2(P)$. -/
theorem prop_decomposition_orthogonal (P : Measure 𝒳) [IsProbabilityMeasure P] :
    LinearMap.range (eta P).toLinearMap ⟂ LinearMap.ker (expFunctional P).toLinearMap := by
  rw [← zeroMeanL2_eq_ker_expFunctional, range_eta_eq_orthogonal_zeroMeanL2]
  exact (Submodule.isOrtho_orthogonal_right (zeroMeanL2 P)).symm

/-- Decomposition (`prop:decomposition`): $H = \eta(\mathbb{R}) \oplus \ker P$ as a complementary
direct sum of subspaces of $L^2(P)$. -/
theorem prop_decomposition_isCompl (P : Measure 𝒳) [IsProbabilityMeasure P] :
    IsCompl (LinearMap.range (eta P).toLinearMap)
      (LinearMap.ker (expFunctional P).toLinearMap) := by
  rw [← zeroMeanL2_eq_ker_expFunctional, range_eta_eq_orthogonal_zeroMeanL2]
  exact (Submodule.isCompl_orthogonal (zeroMeanL2 P)).symm

/-- Decomposition uniqueness (`prop:decomposition` / Remark): every $X \in L^2(P)$ decomposes
uniquely as $X = \eta(c) + g$ with $c \in \mathbb{R}$ and $g \in \ker P$, namely $c = PX$ and
$g = TX$. -/
theorem prop_decomposition_unique (P : Measure 𝒳) [IsProbabilityMeasure P] (X : Lp ℝ 2 P) :
    ∃! p : ℝ × zeroMeanL2 P, X = eta P p.1 + (p.2 : Lp ℝ 2 P) := by
  refine ⟨⟨expFunctional P X, ⟨centerOp P X, centerOp_mem_zeroMeanL2 P X⟩⟩, ?_, ?_⟩
  · simp [centerOp_apply]
  · rintro ⟨c, ⟨g, hg⟩⟩ hX
    have hX' : X = eta P c + g := hX
    have hc : c = expFunctional P X := by
      have happ := congrArg (expFunctional P) hX'
      rw [map_add, expFunctional_eta] at happ
      have hg0 : expFunctional P g = 0 := by
        rw [expFunctional_apply]
        exact mem_zeroMeanL2_iff.mp hg
      rw [hg0, add_zero] at happ
      exact happ.symm
    have hg_eq : g = centerOp P X := by
      rw [centerOp_apply, ← hc, hX', add_sub_cancel_left]
    ext <;> simp [hc, hg_eq]

/-- Quotient isomorphism $H / \ker P \simeq_\mathbb{R} \mathbb{R}$ sending $[X] \mapsto PX$. -/
@[expose] noncomputable def paramQuotientEquivReal (P : Measure 𝒳) [IsProbabilityMeasure P] :
    (Lp ℝ 2 P ⧸ LinearMap.ker (expFunctional P).toLinearMap) ≃ₗ[ℝ] ℝ :=
  LinearMap.quotKerEquivOfSurjective (expFunctional P).toLinearMap
    fun r ↦ ⟨eta P r, expFunctional_eta P r⟩

/-- Evaluation of `paramQuotientEquivReal` on `[X]`. -/
@[simp]
theorem paramQuotientEquivReal_apply (P : Measure 𝒳) [IsProbabilityMeasure P] (X : Lp ℝ 2 P) :
    paramQuotientEquivReal P (Submodule.Quotient.mk X) = expFunctional P X :=
  rfl

/-- Quotient isomorphism from the Remark ("Parameters as quotient classes"):
$H / \ker P \simeq_\mathbb{R} \eta(\mathbb{R})$. -/
@[expose] noncomputable def paramQuotientEquiv (P : Measure 𝒳) [IsProbabilityMeasure P] :
    (Lp ℝ 2 P ⧸ LinearMap.ker (expFunctional P).toLinearMap) ≃ₗ[ℝ]
      LinearMap.range (eta P).toLinearMap :=
  (paramQuotientEquivReal P).trans
    (LinearEquiv.ofBijective
      (LinearMap.codRestrict (LinearMap.range (eta P).toLinearMap) (eta P).toLinearMap
        fun a ↦ ⟨a, rfl⟩)
      ⟨fun _ _ hab ↦ eta_injective P (congrArg Subtype.val hab),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩)

/-- Evaluation of `paramQuotientEquiv` on `[X]`. -/
@[simp]
theorem paramQuotientEquiv_apply_val (P : Measure 𝒳) [IsProbabilityMeasure P] (X : Lp ℝ 2 P) :
    ((paramQuotientEquiv P (Submodule.Quotient.mk X) : Lp ℝ 2 P)) =
      eta P (expFunctional P X) :=
  rfl

/-- Two variables in $L^2(P)$ define the same quotient class in $H / \ker P$ if and only if they
have the same expectation. -/
theorem quotient_mk_eq_iff (P : Measure 𝒳) [IsProbabilityMeasure P] (X Y : Lp ℝ 2 P) :
    Submodule.Quotient.mk (p := zeroMeanL2 P) X = Submodule.Quotient.mk Y ↔
      expFunctional P X = expFunctional P Y := by
  rw [Submodule.Quotient.eq, mem_zeroMeanL2_iff, integral_congr_ae (Lp.coeFn_sub X Y)]
  change ∫ x, (X x - Y x) ∂P = 0 ↔ _
  rw [integral_sub ((Lp.memLp X).integrable one_le_two) ((Lp.memLp Y).integrable one_le_two),
    sub_eq_zero, expFunctional_apply, expFunctional_apply]

/-- Every $X \in L^2(P)$ lies in the same class as $\eta(PX)$ in $H / \ker P$. -/
theorem quotient_mk_eq_eta_expFunctional (P : Measure 𝒳) [IsProbabilityMeasure P]
    (X : Lp ℝ 2 P) :
    Submodule.Quotient.mk (p := zeroMeanL2 P) X =
      Submodule.Quotient.mk (eta P (expFunctional P X)) := by
  rw [quotient_mk_eq_iff, expFunctional_eta]

end DecompositionAndQuotient

section HilbertCommutators

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Pointwise product of two functions in $L^2(P)$ when their product is square-integrable. -/
@[expose] noncomputable def mulLp2 (P : Measure 𝒳) {X Y : Lp ℝ 2 P}
    (hXY : MemLp (fun x ↦ X x * Y x) 2 P) : Lp ℝ 2 P :=
  hXY.toLp (fun x ↦ X x * Y x)

/-- Definitional unfolding of `mulLp2`. -/
lemma mulLp2_def (P : Measure 𝒳) {X Y : Lp ℝ 2 P}
    (hXY : MemLp (fun x ↦ X x * Y x) 2 P) :
    mulLp2 P hXY = hXY.toLp (fun x ↦ X x * Y x) :=
  rfl

/-- Almost-everywhere evaluation of `mulLp2`. -/
theorem mulLp2_ae_eq (P : Measure 𝒳) {X Y : Lp ℝ 2 P}
    (hXY : MemLp (fun x ↦ X x * Y x) 2 P) :
    (mulLp2 P hXY : 𝒳 → ℝ) =ᵐ[P] fun x ↦ X x * Y x :=
  hXY.coeFn_toLp

/-- Pointwise product of two $L^4(P)$ functions lies in $L^2(P)$. -/
theorem memLp_mul_two_of_four {P : Measure 𝒳} {X Y : 𝒳 → ℝ}
    (hX : MemLp X 4 P) (hY : MemLp Y 4 P) :
    MemLp (fun x ↦ X x * Y x) 2 P := by
  have htriple : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    have h4 : (4 : ℝ≥0) ≠ 0 := by norm_num
    have h2 : (2 : ℝ≥0) ≠ 0 := by norm_num
    have hinv : ((4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ : ℝ≥0) = (2 : ℝ≥0)⁻¹ := by norm_num
    have hcoe := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hinv
    rwa [ENNReal.coe_add, ENNReal.coe_inv h4, ENNReal.coe_inv h2] at hcoe
  simpa [Pi.mul_def, mul_comm] using hY.mul hX

/-- Centering preserves $L^4(P)$ membership. -/
theorem memLp_center_four_of_four {P : Measure 𝒳} [IsProbabilityMeasure P] {X : 𝒳 → ℝ}
    (hX : MemLp X 4 P) (c : ℝ) :
    MemLp (fun x ↦ X x - c) 4 P :=
  hX.sub (memLp_const c)

/-- If $X, Y \in L^4(P)$ represent elements of $L^2(P)$, then their centered product lies in
$L^2(P)$. -/
theorem memLp_center_mul_two_of_four {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : Lp ℝ 2 P} (hX4 : MemLp (X : 𝒳 → ℝ) 4 P) (hY4 : MemLp (Y : 𝒳 → ℝ) 4 P) :
    MemLp (fun x ↦ (centerOp P X) x * (centerOp P Y) x) 2 P := by
  have hcX : MemLp (centerOp P X : 𝒳 → ℝ) 4 P :=
    (memLp_center_four_of_four hX4 (expFunctional P X)).ae_eq (centerOp_ae_eq P X).symm
  have hcY : MemLp (centerOp P Y : 𝒳 → ℝ) 4 P :=
    (memLp_center_four_of_four hY4 (expFunctional P Y)).ae_eq (centerOp_ae_eq P Y).symm
  exact memLp_mul_two_of_four hcX hcY

/-- Hilbert-space commutator $[P, \otimes](X, Y) := P(XY) - (PX)(PY)$ for all $X, Y \in L^2(P)$,
using the canonical $L^1$ integral for $P(XY)$. -/
@[expose] noncomputable def hilbertCommExpMul (P : Measure 𝒳) [IsProbabilityMeasure P]
    (X Y : Lp ℝ 2 P) : ℝ :=
  (∫ x, X x * Y x ∂P) - expFunctional P X * expFunctional P Y

/-- Definitional unfolding of `hilbertCommExpMul`. -/
lemma hilbertCommExpMul_def (P : Measure 𝒳) [IsProbabilityMeasure P] (X Y : Lp ℝ 2 P) :
    hilbertCommExpMul P X Y = (∫ x, X x * Y x ∂P) - expFunctional P X * expFunctional P Y :=
  rfl

/-- Proposition (`prop:cov`): $[P, \otimes](X, Y) = P(XY) - (PX)(PY) = \mathrm{Cov}_P(X, Y)$
for all $X, Y \in L^2(P)$. -/
theorem prop_cov_lp2 (P : Measure 𝒳) [IsProbabilityMeasure P] (X Y : Lp ℝ 2 P) :
    hilbertCommExpMul P X Y = cov[X, Y; P] := by
  rw [hilbertCommExpMul_def, expFunctional_apply, expFunctional_apply,
    covariance_eq_sub (Lp.memLp X) (Lp.memLp Y)]
  rfl

/-- Hilbert-space commutator $[\otimes, T](X, Y) := (TX)(TY) - T(XY)$ in $L^2(P)$ when $XY$ and
$(TX)(TY)$ lie in $L^2(P)$. -/
@[expose] noncomputable def hilbertCommMulCenter (P : Measure 𝒳) [IsProbabilityMeasure P]
    {X Y : Lp ℝ 2 P} (hXY : MemLp (fun x ↦ X x * Y x) 2 P)
    (hT : MemLp (fun x ↦ (centerOp P X) x * (centerOp P Y) x) 2 P) : Lp ℝ 2 P :=
  mulLp2 P hT - centerOp P (mulLp2 P hXY)

/-- Definitional unfolding of `hilbertCommMulCenter`. -/
lemma hilbertCommMulCenter_def (P : Measure 𝒳) [IsProbabilityMeasure P]
    {X Y : Lp ℝ 2 P} (hXY : MemLp (fun x ↦ X x * Y x) 2 P)
    (hT : MemLp (fun x ↦ (centerOp P X) x * (centerOp P Y) x) 2 P) :
    hilbertCommMulCenter P hXY hT = mulLp2 P hT - centerOp P (mulLp2 P hXY) :=
  rfl

/-- Almost-everywhere form of Proposition (`prop:prod-cent`) for all $X, Y \in L^2(P)$:
$(TX)(TY) - T(XY) = (X - \mu_X)(Y - \mu_Y) - (XY - P(XY))$ a.e. -/
theorem prop_prod_cent_ae (P : Measure 𝒳) [IsProbabilityMeasure P] (X Y : Lp ℝ 2 P) :
    (fun x ↦ (centerOp P X) x * (centerOp P Y) x -
        (X x * Y x - ∫ y, X y * Y y ∂P)) =ᵐ[P]
      fun x ↦ (X x - expFunctional P X) * (Y x - expFunctional P Y) -
        (X x * Y x - ∫ y, X y * Y y ∂P) := by
  filter_upwards [centerOp_ae_eq P X, centerOp_ae_eq P Y] with x hX hY
  rw [hX, hY]

/-- Proposition (`prop:prod-cent`) in $L^2(P)$ when $X, Y \in L^4(P)$:
$[\otimes, T](X, Y) = (X - \mu_X)(Y - \mu_Y) - (XY - P(XY))$ in $L^2(P)$. -/
theorem prop_prod_cent_hilbert (P : Measure 𝒳) [IsProbabilityMeasure P]
    {X Y : Lp ℝ 2 P} (hX4 : MemLp (X : 𝒳 → ℝ) 4 P) (hY4 : MemLp (Y : 𝒳 → ℝ) 4 P) :
    let hXY : MemLp (fun x ↦ X x * Y x) 2 P := memLp_mul_two_of_four hX4 hY4
    let hT : MemLp (fun x ↦ (centerOp P X) x * (centerOp P Y) x) 2 P :=
      memLp_center_mul_two_of_four hX4 hY4
    (hilbertCommMulCenter P hXY hT : 𝒳 → ℝ) =ᵐ[P]
      fun x ↦ (X x - expFunctional P X) * (Y x - expFunctional P Y) -
        (X x * Y x - ∫ y, X y * Y y ∂P) := by
  intro hXY hT
  have h1 := Lp.coeFn_sub (mulLp2 P hT) (centerOp P (mulLp2 P hXY))
  have h2 := mulLp2_ae_eq P hT
  have h3 := centerOp_ae_eq P (mulLp2 P hXY)
  have h4 := mulLp2_ae_eq P hXY
  have h_int : expFunctional P (mulLp2 P hXY) = ∫ y, X y * Y y ∂P := by
    rw [expFunctional_apply]
    exact integral_congr_ae h4
  filter_upwards [h1, h2, h3, h4, centerOp_ae_eq P X, centerOp_ae_eq P Y] with x h1x h2x h3x h4x
    hXc hYc
  rw [hilbertCommMulCenter_def, h1x, Pi.sub_apply, h2x, h3x, h4x, h_int, hXc, hYc]

/-- Literal Hilbert-space bracket $[T_H, P](X, Y) := (T_H(\eta(PX)), T_H(\eta(PY)))$.
Under the literal Hilbert centering operator $T_H$, this collapses to $(0, 0)$. -/
@[expose] noncomputable def hilbertCommCenterExp (P : Measure 𝒳) [IsProbabilityMeasure P]
    (X Y : Lp ℝ 2 P) : Lp ℝ 2 P × Lp ℝ 2 P :=
  (centerOp P (eta P (expFunctional P X)), centerOp P (eta P (expFunctional P Y)))

/-- Literal collapse `[T_H, P](X, Y) = (0, 0)`. -/
@[simp]
theorem hilbertCommCenterExp_eq_zero (P : Measure 𝒳) [IsProbabilityMeasure P]
    (X Y : Lp ℝ 2 P) :
    hilbertCommCenterExp P X Y = (0, 0) := by
  rw [hilbertCommCenterExp, centerOp_eta, centerOp_eta]

/-- Product of the components of `hilbertCommCenterExp P X Y` lies unconditionally in $L^2(P)$,
because `hilbertCommCenterExp P X Y = (0, 0)`. -/
theorem memLp_hilbertCommCenterExp_mul (P : Measure 𝒳) [IsProbabilityMeasure P]
    (X Y : Lp ℝ 2 P) :
    MemLp (fun x ↦ (hilbertCommCenterExp P X Y).1 x * (hilbertCommCenterExp P X Y).2 x) 2 P := by
  rw [hilbertCommCenterExp_eq_zero]
  refine (MemLp.zero (p := 2) (μ := P)).ae_eq ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 P] with x hx
  rw [hx, Pi.zero_apply, zero_mul]

/-- Pointwise `Lp ℝ 2 P` product of the components of `hilbertCommCenterExp P X Y` vanishes. -/
theorem mulLp2_hilbertCommCenterExp_eq_zero {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : Lp ℝ 2 P}
    (hXY : MemLp
      (fun x ↦ (hilbertCommCenterExp P X Y).1 x * (hilbertCommCenterExp P X Y).2 x) 2 P) :
    mulLp2 P hXY = 0 := by
  refine Lp.ext ?_
  have hfst : ((hilbertCommCenterExp P X Y).1 : 𝒳 → ℝ) =ᵐ[P] 0 := by
    rw [hilbertCommCenterExp_eq_zero]
    exact Lp.coeFn_zero ℝ 2 P
  filter_upwards [mulLp2_ae_eq P hXY, Lp.coeFn_zero ℝ 2 P, hfst] with x hmx hz hfx
  rw [hmx, hfx, Pi.zero_apply, zero_mul, hz, Pi.zero_apply]

/-- Under the literal Hilbert-space centering operator $T_H$ (annihilating $\eta(\mathbb{R})$),
the Jacobi sum evaluates trivially as $-\eta(\mathrm{Cov}(X,Y)) + \eta(\mathrm{Cov}(X,Y)) + 0 = 0$.
See `thm_jacobi_probMeasureModel`, `thm_jacobi_dominated`, and `thm_jacobi_ae` for the nontrivial
EIC / functional realization. -/
theorem thm_jacobi_literal (P : Measure 𝒳) [IsProbabilityMeasure P] (X Y : Lp ℝ 2 P) :
    (centerOp P (eta P (hilbertCommExpMul P X Y)) -
        eta P (hilbertCommExpMul P (centerOp P X) (centerOp P Y))) +
      (eta P (cov[X, Y; P]) -
        mulLp2 P (memLp_hilbertCommCenterExp_mul P X Y) +
        centerOp P (eta P (expFunctional P X * expFunctional P Y))) +
      (mulLp2 P (memLp_hilbertCommCenterExp_mul P X Y) -
        centerOp P (eta P (∫ x, X x * Y x ∂P))) = 0 := by
  have hcov : hilbertCommExpMul P (centerOp P X) (centerOp P Y) = cov[X, Y; P] := by
    calc hilbertCommExpMul P (centerOp P X) (centerOp P Y)
        = (∫ x, (centerOp P X) x * (centerOp P Y) x ∂P) -
            expFunctional P (centerOp P X) * expFunctional P (centerOp P Y) := rfl
      _ = ∫ x, (centerOp P X) x * (centerOp P Y) x ∂P := by
            rw [expFunctional_centerOp, expFunctional_centerOp, mul_zero, sub_zero]
      _ = ∫ x, (X x - expFunctional P X) * (Y x - expFunctional P Y) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [centerOp_ae_eq P X, centerOp_ae_eq P Y] with x hx hy
            rw [hx, hy]
      _ = cov[X, Y; P] := by
            rw [covariance, expFunctional_apply, expFunctional_apply]
  rw [centerOp_eta, centerOp_eta, centerOp_eta, mulLp2_hilbertCommCenterExp_eq_zero, hcov]
  abel

end HilbertCommutators

end Papers.arxiv_2508_09102
