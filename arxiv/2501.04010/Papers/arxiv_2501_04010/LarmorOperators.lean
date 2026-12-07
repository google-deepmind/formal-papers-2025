module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, Jun Zhang, "Pairs of Subspaces,
   Split Quaternions and the Modular Operator", arXiv:2501.04010 (v2),
   https://arxiv.org/abs/2501.04010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04010.LarmorSpace
public import Papers.arxiv_2501_04010.ModularOperator
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Larmor Precession Modular Operators, Hamiltonian, and Harmonic ODEs

Formalization of the orthogonal eigenbasis $\{\mathbf{m}_i\}_{i=1}^4$, projections $P, Q$,
modulus $T = |P - Q|$, partial isometry $J$, Tomita involution $S$, modular operator $\Delta$,
Hamiltonian $H = \log \Delta$, and coupled harmonic ODEs from Section 3.9 (`kms24v5.tex`,
lines 2202--2309) of Jan Naudts and Jun Zhang,
*Pairs of Subspaces, Split Quaternions and the Modular Operator* (`arXiv:2501.04010v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_04010.larmorM`, `larmorMBasis`: the orthogonal eigenbasis
  $\{\mathbf{m}_i\}_{i=1}^4$.
* `Papers.arxiv_2501_04010.starProjection_larmorK_apply_e`,
  `starProjection_larmorL_apply_e`, `opT_larmor_apply_m`, `opJ_larmor_apply_e`,
  `tomitaS_larmor_apply_e`, `sqrt_modularDelta_larmor_apply_m`,
  `modularDelta_larmor_apply_m`: explicit actions of $P, Q, T, J, S, \Delta^{1/2}, \Delta$.
* `Papers.arxiv_2501_04010.larmorOmega`, `larmorH`, `larmorH_apply_m`, `larmorH_apply_e`,
  `larmorH_eigenvalue_ne_quarter_log`: modular Hamiltonian $H = \log \Delta$ and counterexample
  to the printed factor $1 / 4$ in $\omega$.
* `Papers.arxiv_2501_04010.hasDerivAt_larmorOscK`, `hasDerivAt_larmorOscL`,
  `eq_larmorOsc_of_hasDerivAt`: existence and uniqueness of harmonic solutions to the coupled
  vector ODE $\dot y = H z$, $\dot z = -H y$.
* `Papers.arxiv_2501_04010.larmorOmega_ne_zero`, `larmor_e3_eq_m`, `larmor_e4_eq_m`,
  `larmor_rpow_neg_half`, `larmor_rpow_three_halves`: shared basis-change and radical helpers.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

/-! ### Orthogonal Projections, Eigenbasis $\{\mathbf{m}_i\}_{i=1}^4$, and Modular Data -/

section LarmorOperators
variable (r : Set.Ioo (-1 : ℝ) 1)

/-- Orthogonal basis vector $\mathbf{m}_1 = \mathbf{e}_1$. -/
def larmorM1 : LarmorHilbert r := larmorE1 r
/-- Orthogonal basis vector $\mathbf{m}_2 = \mathbf{e}_2$. -/
def larmorM2 : LarmorHilbert r := larmorE2 r
/-- Orthogonal basis vector $\mathbf{m}_3 = \mathbf{e}_3 + \mathbf{e}_4$. -/
def larmorM3 : LarmorHilbert r := larmorE3 r + larmorE4 r
/-- Orthogonal basis vector $\mathbf{m}_4 = \mathbf{e}_3 - \mathbf{e}_4$. -/
def larmorM4 : LarmorHilbert r := larmorE3 r - larmorE4 r
theorem larmorM1_def : larmorM1 r = larmorE1 r := by rfl
theorem larmorM2_def : larmorM2 r = larmorE2 r := by rfl
theorem larmorM3_def : larmorM3 r = larmorE3 r + larmorE4 r := by rfl
theorem larmorM4_def : larmorM4 r = larmorE3 r - larmorE4 r := by rfl
@[simp] theorem toMatrix_larmorM1 : (larmorM1 r).toMatrix = mat2 1 0 0 0 := by
  rw [larmorM1_def, toMatrix_larmorE1]
@[simp] theorem toMatrix_larmorM2 : (larmorM2 r).toMatrix = mat2 0 0 0 1 := by
  rw [larmorM2_def, toMatrix_larmorE2]
@[simp] theorem toMatrix_larmorM3 : (larmorM3 r).toMatrix = mat2 0 (2 * (1 - (r : ℝ))) 0 0 :=
  mat2_ext (by simp [larmorM3_def]) (by simp [larmorM3_def]; ring)
    (by simp [larmorM3_def]) (by simp [larmorM3_def])
@[simp] theorem toMatrix_larmorM4 : (larmorM4 r).toMatrix = mat2 0 0 (2 * (1 + (r : ℝ))) 0 :=
  mat2_ext (by simp [larmorM4_def]) (by simp [larmorM4_def])
    (by simp [larmorM4_def]; ring) (by simp [larmorM4_def])

/-- Indexed orthogonal eigenbasis $\{\mathbf{m}_1, \mathbf{m}_2, \mathbf{m}_3, \mathbf{m}_4\}$. -/
def larmorM : Fin 4 → LarmorHilbert r
  | ⟨0, _⟩ => larmorM1 r | ⟨1, _⟩ => larmorM2 r | ⟨2, _⟩ => larmorM3 r | ⟨3, _⟩ => larmorM4 r
theorem larmorM_def : larmorM r = fun i : Fin 4 ↦ match i with
    | ⟨0, _⟩ => larmorM1 r | ⟨1, _⟩ => larmorM2 r
    | ⟨2, _⟩ => larmorM3 r | ⟨3, _⟩ => larmorM4 r := by rfl
@[simp] theorem larmorM_zero : larmorM r 0 = larmorM1 r := by rfl
@[simp] theorem larmorM_one : larmorM r 1 = larmorM2 r := by rfl
@[simp] theorem larmorM_two : larmorM r 2 = larmorM3 r := by rfl
@[simp] theorem larmorM_three : larmorM r 3 = larmorM4 r := by rfl

private lemma larmor_linComb_m (a b c d : ℝ) :
    (a • larmorM1 r + b • larmorM2 r + c • larmorM3 r + d • larmorM4 r).toMatrix =
      mat2 a (c * (2 * (1 - (r : ℝ)))) (d * (2 * (1 + (r : ℝ)))) b :=
  mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- Coordinate linear equivalence `LarmorHilbert r ≃ₗ[ℝ] (Fin 4 → ℝ)` for
$\{\mathbf{m}_i\}_{i=1}^4$. -/
def larmorMEquivFin4 : LarmorHilbert r ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x i := match i with
    | ⟨0, _⟩ => x.toMatrix 0 0 | ⟨1, _⟩ => x.toMatrix 1 1
    | ⟨2, _⟩ => x.toMatrix 0 1 / (2 * (1 - (r : ℝ)))
    | ⟨3, _⟩ => x.toMatrix 1 0 / (2 * (1 + (r : ℝ)))
  invFun c := c 0 • larmorM1 r + c 1 • larmorM2 r + c 2 • larmorM3 r + c 3 • larmorM4 r
  map_add' _ _ := fin4_ext (by simp) (by simp) (by simp; ring) (by simp; ring)
  map_smul' _ _ := fin4_ext (by simp) (by simp) (by simp; ring) (by simp; ring)
  left_inv x := by
    have hm := (one_sub_pos r).ne'; have hp := (one_add_pos r).ne'
    refine LarmorHilbert.ext ?_; rw [larmor_linComb_m]
    exact mat2_ext (by simp) (by simp; field_simp) (by simp; field_simp) (by simp)
  right_inv c := by
    have hm := (one_sub_pos r).ne'; have hp := (one_add_pos r).ne'
    refine fin4_ext ?_ ?_ ?_ ?_ <;> dsimp only <;> rw [larmor_linComb_m] <;> simp
    · field_simp
    · field_simp

/-- Bundled basis $\{\mathbf{m}_i\}_{i=1}^4$ of `LarmorHilbert r`. -/
def larmorMBasis : Module.Basis (Fin 4) ℝ (LarmorHilbert r) :=
  Module.Basis.ofEquivFun (larmorMEquivFin4 r)
theorem larmorMBasis_def : larmorMBasis r = Module.Basis.ofEquivFun (larmorMEquivFin4 r) := by rfl
@[simp] theorem larmorMBasis_apply (i : Fin 4) : larmorMBasis r i = larmorM r i := by
  fin_cases i <;> (dsimp [larmorMBasis, larmorMEquivFin4]; simp)

private lemma larmorCLM_ext_m {A B : LarmorHilbert r →L[ℝ] LarmorHilbert r}
    (h1 : A (larmorM1 r) = B (larmorM1 r)) (h2 : A (larmorM2 r) = B (larmorM2 r))
    (h3 : A (larmorM3 r) = B (larmorM3 r)) (h4 : A (larmorM4 r) = B (larmorM4 r)) : A = B := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hsum : (∑ i : Fin 4, (larmorMBasis r).repr x i • larmorM r i) = x := by
    simp_rw [← larmorMBasis_apply]; exact (larmorMBasis r).sum_repr x
  rw [← hsum, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]; fin_cases i <;> simp [h1, h2, h3, h4]

/-- Pairwise orthogonality of $\{\mathbf{m}_i\}_{i=1}^4$. -/
theorem inner_larmorM_eq_zero_of_ne {i j : Fin 4} (hij : i ≠ j) :
    ⟪larmorM r i, larmorM r j⟫_ℝ = 0 := by
  rw [larmor_inner_eq]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp

/-- Exact squared norms of the orthogonal basis $\{\mathbf{m}_i\}_{i=1}^4$. -/
theorem inner_larmorM_self (i : Fin 4) : ⟪larmorM r i, larmorM r i⟫_ℝ = match i.val with
    | 0 => 1 - (r : ℝ) | 1 => 1 + (r : ℝ)
    | 2 => 4 * (1 - (r : ℝ)) ^ 2 * (1 + (r : ℝ))
    | 3 => 4 * (1 + (r : ℝ)) ^ 2 * (1 - (r : ℝ)) | _ => 0 := by
  rw [larmor_inner_eq]; fin_cases i <;> simp <;> ring

/-- Every basis vector $\mathbf{m}_i$ is nonzero. -/
theorem larmorM_ne_zero (i : Fin 4) : larmorM r i ≠ 0 := by
  have pos_ne {x : LarmorHilbert r} (hx : 0 < ⟪x, x⟫_ℝ) : x ≠ 0 :=
    fun h ↦ hx.ne' (by rw [h, inner_zero_left])
  have hm := one_sub_pos r; have hp := one_add_pos r
  revert i; refine fin4_forall ?_ ?_ ?_ ?_ <;> refine pos_ne ?_ <;> rw [inner_larmorM_self]
  · exact hm
  · exact hp
  · exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hm)) hp
  · exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hp)) hm

private lemma isPositive_of_diag_m {A : LarmorHilbert r →L[ℝ] LarmorHilbert r} (lam : Fin 4 → ℝ)
    (hA : ∀ i, A (larmorM r i) = lam i • larmorM r i) (hlam : ∀ i, 0 ≤ lam i) : A.IsPositive := by
  have hinner (x y : LarmorHilbert r) : ⟪A x, y⟫_ℝ = ∑ i : Fin 4,
      lam i * ((larmorMBasis r).repr x i * (larmorMBasis r).repr y i) *
        ⟪larmorM r i, larmorM r i⟫_ℝ := by
    have hrepr (v : LarmorHilbert r) :
        v = ∑ i : Fin 4, (larmorMBasis r).repr v i • larmorM r i := by
      simp_rw [← larmorMBasis_apply]; exact ((larmorMBasis r).sum_repr v).symm
    conv_lhs => rw [hrepr x, hrepr y]
    simp only [map_sum, map_smul, hA, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji; rw [inner_larmorM_eq_zero_of_ne r hji, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ; conv_rhs => rw [real_inner_comm]
    rw [hinner x y, hinner y x]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [reApplyInnerSelf_apply, RCLike.re_to_real, hinner x x]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hlam i) (mul_self_nonneg _)) real_inner_self_nonneg

/-- Expansion $\mathbf{e}_3 = \frac{1}{2}(\mathbf{m}_3 + \mathbf{m}_4)$. -/
theorem larmor_e3_eq_m : larmorE3 r = (1 / 2 : ℝ) • (larmorM3 r + larmorM4 r) := by
  rw [larmorM3_def, larmorM4_def]; module

/-- Expansion $\mathbf{e}_4 = \frac{1}{2}(\mathbf{m}_3 - \mathbf{m}_4)$. -/
theorem larmor_e4_eq_m : larmorE4 r = (1 / 2 : ℝ) • (larmorM3 r - larmorM4 r) := by
  rw [larmorM3_def, larmorM4_def]; module

private lemma starProjection_eq_of_mem_of_sub_orthogonal (U : Submodule ℝ (LarmorHilbert r))
    {x y : LarmorHilbert r} (hy : y ∈ U) (hxy : x - y ∈ Uᗮ) : U.starProjection x = y := by
  have h1 : U.starProjection y = y := Submodule.starProjection_eq_self_iff.2 hy
  have h2 : U.starProjection (x - y) = 0 :=
    LinearMap.mem_ker.1 (Submodule.ker_starProjection U ▸ hxy)
  conv_lhs => rw [show x = y + (x - y) by abel]; rw [map_add, h1, h2, add_zero]

/-- Explicit action of $P = P_{\mathscr K}$ on $\{\mathbf{e}_i\}_{i=1}^4$. -/
theorem starProjection_larmorK_apply_e :
    let P := (larmorK r).starProjection
    P (larmorE1 r) = larmorE1 r ∧ P (larmorE2 r) = larmorE2 r ∧
      P (larmorE3 r) = larmorE3 r ∧ P (larmorE4 r) = -(r : ℝ) • larmorE3 r := by
  refine ⟨Submodule.starProjection_eq_self_iff.2 (larmorE1_mem_larmorK r),
    Submodule.starProjection_eq_self_iff.2 (larmorE2_mem_larmorK r),
    Submodule.starProjection_eq_self_iff.2 (larmorE3_mem_larmorK r), ?_⟩
  refine starProjection_eq_of_mem_of_sub_orthogonal r (larmorK r)
    ((larmorK r).smul_mem _ (larmorE3_mem_larmorK r)) ?_
  rw [larmorK_def, Submodule.mem_orthogonal]; intro y hy
  have h14 : ⟪larmorE1 r, larmorE4 r⟫_ℝ = 0 := by simpa using larmor_metric_tensor r 0 3
  have h13 : ⟪larmorE1 r, larmorE3 r⟫_ℝ = 0 := by simpa using larmor_metric_tensor r 0 2
  have h24 : ⟪larmorE2 r, larmorE4 r⟫_ℝ = 0 := by simpa using larmor_metric_tensor r 1 3
  have h23 : ⟪larmorE2 r, larmorE3 r⟫_ℝ = 0 := by simpa using larmor_metric_tensor r 1 2
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | rfl | rfl <;> rw [inner_sub_right, inner_smul_right]
    · rw [h14, h13]; ring
    · rw [h24, h23]; ring
    · rw [inner_larmorE3_larmorE4, inner_larmorE3_self]; ring
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]

/-- Explicit action of $Q = P_{\mathscr L}$ on $\{\mathbf{e}_i\}_{i=1}^4$. -/
theorem starProjection_larmorL_apply_e :
    let Q := (larmorL r).starProjection
    Q (larmorE1 r) = 0 ∧ Q (larmorE2 r) = 0 ∧
      Q (larmorE3 r) = -(r : ℝ) • larmorE4 r ∧ Q (larmorE4 r) = larmorE4 r := by
  have horth {x : LarmorHilbert r} (h : ⟪larmorE4 r, x⟫_ℝ = 0) :
      (larmorL r).starProjection x = 0 := by
    refine starProjection_eq_of_mem_of_sub_orthogonal r (larmorL r) (larmorL r).zero_mem ?_
    rw [sub_zero, larmorL_def, Submodule.mem_orthogonal]; intro y hy
    rcases Submodule.mem_span_singleton.1 hy with ⟨c, rfl⟩; rw [inner_smul_left, h, mul_zero]
  refine ⟨horth (by simpa using larmor_metric_tensor r 3 0),
    horth (by simpa using larmor_metric_tensor r 3 1), ?_,
    Submodule.starProjection_eq_self_iff.2 (larmorE4_mem_larmorL r)⟩
  refine starProjection_eq_of_mem_of_sub_orthogonal r (larmorL r)
    ((larmorL r).smul_mem _ (larmorE4_mem_larmorL r)) ?_
  rw [larmorL_def, Submodule.mem_orthogonal]; intro y hy
  rcases Submodule.mem_span_singleton.1 hy with ⟨c, rfl⟩
  rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_larmorE4_larmorE3,
    inner_larmorE4_self]; ring

/-- Explicit action of $P - Q$ on $\{\mathbf{e}_i\}_{i=1}^4$. -/
theorem sub_starProjection_larmor_apply_e :
    let P := (larmorK r).starProjection; let Q := (larmorL r).starProjection
    (P - Q) (larmorE1 r) = larmorE1 r ∧ (P - Q) (larmorE2 r) = larmorE2 r ∧
      (P - Q) (larmorE3 r) = larmorE3 r + (r : ℝ) • larmorE4 r ∧
      (P - Q) (larmorE4 r) = -(r : ℝ) • larmorE3 r - larmorE4 r := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := starProjection_larmorK_apply_e r
  obtain ⟨hq1, hq2, hq3, hq4⟩ := starProjection_larmorL_apply_e r
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sub_apply, hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4] <;>
    module

/-- Explicit action of $T^2 = (P - Q)^2$ on $\{\mathbf{e}_i\}_{i=1}^4$. -/
theorem opT_sq_larmor_apply_e :
    let T2 := opT (larmorK r).starProjection (larmorL r).starProjection ^ 2
    T2 (larmorE1 r) = larmorE1 r ∧ T2 (larmorE2 r) = larmorE2 r ∧
      T2 (larmorE3 r) = (1 - (r : ℝ) ^ 2) • larmorE3 r ∧
      T2 (larmorE4 r) = (1 - (r : ℝ) ^ 2) • larmorE4 r := by
  have hP : IsStarProjection (larmorK r).starProjection := isStarProjection_starProjection
  have hQ : IsStarProjection (larmorL r).starProjection := isStarProjection_starProjection
  rw [opT_sq_eq_sub_sq hP.isSelfAdjoint hQ.isSelfAdjoint]
  obtain ⟨h1, h2, h3, h4⟩ := sub_starProjection_larmor_apply_e r
  simp only [sq, mul_apply_eq_comp]
  refine ⟨by rw [h1, h1], by rw [h2, h2], ?_, ?_⟩
  · rw [h3, map_add, map_smul, h3, h4]; module
  · rw [h4, map_sub, map_smul, h3, h4]; module

/-- Explicit diagonal action of $T = |P - Q|$ on $\{\mathbf{m}_i\}_{i=1}^4$. -/
theorem opT_larmor_apply_m :
    let T := opT (larmorK r).starProjection (larmorL r).starProjection
    T (larmorM1 r) = larmorM1 r ∧ T (larmorM2 r) = larmorM2 r ∧
      T (larmorM3 r) = √(1 - (r : ℝ) ^ 2) • larmorM3 r ∧
      T (larmorM4 r) = √(1 - (r : ℝ) ^ 2) • larmorM4 r := by
  let P := (larmorK r).starProjection; let Q := (larmorL r).starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hQ : IsStarProjection Q := isStarProjection_starProjection
  let lam : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 1 else √(1 - (r : ℝ) ^ 2)
  let T0 : LarmorHilbert r →L[ℝ] LarmorHilbert r :=
    (larmorMBasis r).constrL (fun i ↦ lam i • larmorM r i)
  have hT0 (i : Fin 4) : T0 (larmorM r i) = lam i • larmorM r i := by
    dsimp only [T0]; conv_lhs => arg 2; rw [← larmorMBasis_apply r i]
    rw [Module.Basis.constrL_basis]
  have hpos : T0.IsPositive := isPositive_of_diag_m r lam hT0 fun i ↦ by
    dsimp only [lam]; split_ifs <;> positivity
  obtain ⟨he1, he2, he3, he4⟩ := opT_sq_larmor_apply_e r
  have h0 : T0 (larmorM1 r) = larmorM1 r := by simpa [lam] using hT0 0
  have h1 : T0 (larmorM2 r) = larmorM2 r := by simpa [lam] using hT0 1
  have h2 : T0 (larmorM3 r) = √(1 - (r : ℝ) ^ 2) • larmorM3 r := by simpa [lam] using hT0 2
  have h3 : T0 (larmorM4 r) = √(1 - (r : ℝ) ^ 2) • larmorM4 r := by simpa [lam] using hT0 3
  have hsq : T0 ∘L T0 = (P - Q)† ∘L (P - Q) := by
    have hsub : (P - Q)† = P - Q := hP.isSelfAdjoint.sub hQ.isSelfAdjoint
    rw [hsub]; change T0 ∘L T0 = (P - Q) ^ 2
    rw [← opT_sq_eq_sub_sq hP.isSelfAdjoint hQ.isSelfAdjoint]
    refine larmorCLM_ext_m r ?_ ?_ ?_ ?_
    · rw [comp_apply, h0, h0, larmorM1_def, he1]
    · rw [comp_apply, h1, h1, larmorM2_def, he2]
    · rw [comp_apply, h2, map_smul, h2, smul_smul, Real.mul_self_sqrt (one_sub_sq_pos r).le,
        larmorM3_def, map_add, he3, he4, smul_add]
    · rw [comp_apply, h3, map_smul, h3, smul_smul, Real.mul_self_sqrt (one_sub_sq_pos r).le,
        larmorM4_def, map_sub, he3, he4, smul_sub]
  have heq : opT P Q = T0 := by rw [opT_def]; exact (eq_modulus_iff.2 ⟨hpos, hsq⟩).symm
  rw [heq]; exact ⟨h0, h1, h2, h3⟩

/-- Explicit action of $T = |P - Q|$ on $\{\mathbf{e}_i\}_{i=1}^4$. -/
theorem opT_larmor_apply_e :
    let T := opT (larmorK r).starProjection (larmorL r).starProjection
    T (larmorE1 r) = larmorE1 r ∧ T (larmorE2 r) = larmorE2 r ∧
      T (larmorE3 r) = √(1 - (r : ℝ) ^ 2) • larmorE3 r ∧
      T (larmorE4 r) = √(1 - (r : ℝ) ^ 2) • larmorE4 r := by
  obtain ⟨hm1, hm2, hm3, hm4⟩ := opT_larmor_apply_m r
  refine ⟨hm1, hm2, ?_, ?_⟩
  · rw [larmor_e3_eq_m, map_smul, map_add, hm3, hm4]; module
  · rw [larmor_e4_eq_m, map_smul, map_sub, hm3, hm4]; module

/-- Power identity $(1 - r^2)^{-1/2} = 1 / \sqrt{1 - r^2}$ for $r \in (-1, 1)$. -/
theorem larmor_rpow_neg_half :
    (1 - (r : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / √(1 - (r : ℝ) ^ 2) := by
  rw [Real.rpow_neg (one_sub_sq_pos r).le, Real.sqrt_eq_rpow, ← one_div]

/-- Power identity $(1 - r^2)^{3/2} = (1 - r^2)\sqrt{1 - r^2}$ for $r \in (-1, 1)$. -/
theorem larmor_rpow_three_halves :
    (1 - (r : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (1 - (r : ℝ) ^ 2) * √(1 - (r : ℝ) ^ 2) := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (one_sub_sq_pos r),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- Explicit action of $J$ on $\{\mathbf{e}_i\}_{i=1}^4$. -/
theorem opJ_larmor_apply_e :
    let J := opJ (larmorK r).starProjection (larmorL r).starProjection
    J (larmorE1 r) = larmorE1 r ∧ J (larmorE2 r) = larmorE2 r ∧
      J (larmorE3 r) = (1 - (r : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) •
        (larmorE3 r + (r : ℝ) • larmorE4 r) ∧
      J (larmorE4 r) = -((1 - (r : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) •
        ((r : ℝ) • larmorE3 r + larmorE4 r) := by
  let P := (larmorK r).starProjection; let Q := (larmorL r).starProjection
  obtain ⟨ht1, ht2, ht3, ht4⟩ := opT_larmor_apply_e r
  obtain ⟨hpq1, hpq2, hpq3, hpq4⟩ := sub_starProjection_larmor_apply_e r
  have hsqrt_pos : 0 < √(1 - (r : ℝ) ^ 2) := Real.sqrt_pos.2 (one_sub_sq_pos r)
  have hinv : (√(1 - (r : ℝ) ^ 2))⁻¹ = (1 - (r : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [larmor_rpow_neg_half, one_div]
  refine ⟨by have h := opJ_opT_apply P Q (larmorE1 r); rwa [ht1, hpq1] at h,
    by have h := opJ_opT_apply P Q (larmorE2 r); rwa [ht2, hpq2] at h, ?_, ?_⟩
  · have h := opJ_opT_apply P Q (larmorE3 r); rw [ht3, map_smul, hpq3] at h
    have h3 := congrArg (fun v ↦ (√(1 - (r : ℝ) ^ 2))⁻¹ • v) h
    rwa [smul_smul, inv_mul_cancel₀ hsqrt_pos.ne', one_smul, hinv] at h3
  · have h := opJ_opT_apply P Q (larmorE4 r); rw [ht4, map_smul, hpq4] at h
    have h4 := congrArg (fun v ↦ (√(1 - (r : ℝ) ^ 2))⁻¹ • v) h
    rw [smul_smul, inv_mul_cancel₀ hsqrt_pos.ne', one_smul, hinv] at h4; rw [h4]; module

/-- Involution property $J^2 = 1$ in the Larmor example. -/
theorem opJ_sq_larmor : opJ (larmorK r).starProjection (larmorL r).starProjection ^ 2 = 1 :=
  opJ_sq_eq_one (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)

private lemma inner_opJ_e_pair {b : ℝ} {x : LarmorHilbert r}
    (h : ⟪opJ (larmorK r).starProjection (larmorL r).starProjection x, x⟫_ℝ =
      (1 / √(1 - (r : ℝ) ^ 2)) * (b * (1 - (r : ℝ) ^ 2) * (1 - (r : ℝ) ^ 2))) :
    ⟪opJ (larmorK r).starProjection (larmorL r).starProjection x, x⟫_ℝ =
        b * (1 - (r : ℝ) ^ 2) ^ ((3 : ℝ) / 2) ∧
      ⟪opJ (larmorK r).starProjection (larmorL r).starProjection x, x⟫_ℝ =
        b * (1 - (r : ℝ) ^ 2) * √(1 - (r : ℝ) ^ 2) := by
  have h1 := one_sub_sq_pos r
  have hs := (Real.sqrt_pos.2 h1).ne'; have hsq := Real.sq_sqrt h1.le
  have hval : ⟪opJ (larmorK r).starProjection (larmorL r).starProjection x, x⟫_ℝ =
      b * (1 - (r : ℝ) ^ 2) * √(1 - (r : ℝ) ^ 2) := by
    rw [h]
    calc (1 / √(1 - (r : ℝ) ^ 2)) * (b * (1 - (r : ℝ) ^ 2) * (1 - (r : ℝ) ^ 2))
        = (b * (1 - (r : ℝ) ^ 2) * √(1 - (r : ℝ) ^ 2) ^ 2) / √(1 - (r : ℝ) ^ 2) := by
            rw [hsq]; ring
      _ = b * (1 - (r : ℝ) ^ 2) * √(1 - (r : ℝ) ^ 2) := by field_simp
  exact ⟨by rw [hval, larmor_rpow_three_halves]; ring, hval⟩

/-- Sign check for $J$ on $\mathbf{e}_3 \in \mathscr K$:
$s(J\mathbf{e}_3, \mathbf{e}_3) = 2(1 - r^2)^{3/2} > 0$. -/
theorem inner_opJ_e3_e3 :
    let J := opJ (larmorK r).starProjection (larmorL r).starProjection
    ⟪J (larmorE3 r), larmorE3 r⟫_ℝ = 2 * (1 - (r : ℝ) ^ 2) ^ ((3 : ℝ) / 2) ∧
      ⟪J (larmorE3 r), larmorE3 r⟫_ℝ = 2 * (1 - (r : ℝ) ^ 2) * √(1 - (r : ℝ) ^ 2) ∧
      0 < ⟪J (larmorE3 r), larmorE3 r⟫_ℝ := by
  obtain ⟨_, _, hj3, _⟩ := opJ_larmor_apply_e r; have h1 := one_sub_sq_pos r
  have hp := inner_opJ_e_pair r (b := 2) (x := larmorE3 r) <| by
    rw [hj3, inner_smul_left, inner_add_left, inner_smul_left, inner_larmorE3_self,
      inner_larmorE4_larmorE3, larmor_rpow_neg_half]; simp only [conj_trivial]; ring
  exact ⟨hp.1, hp.2, by rw [hp.2]; positivity⟩

/-- Sign check for $J$ on $\mathbf{e}_4 \in \mathscr L$:
$s(J\mathbf{e}_4, \mathbf{e}_4) = -2(1 - r^2)^{3/2} < 0$. -/
theorem inner_opJ_e4_e4 :
    let J := opJ (larmorK r).starProjection (larmorL r).starProjection
    ⟪J (larmorE4 r), larmorE4 r⟫_ℝ = -2 * (1 - (r : ℝ) ^ 2) ^ ((3 : ℝ) / 2) ∧
      ⟪J (larmorE4 r), larmorE4 r⟫_ℝ = -2 * (1 - (r : ℝ) ^ 2) * √(1 - (r : ℝ) ^ 2) ∧
      ⟪J (larmorE4 r), larmorE4 r⟫_ℝ < 0 := by
  obtain ⟨_, _, _, hj4⟩ := opJ_larmor_apply_e r; have h1 := one_sub_sq_pos r
  have hp := inner_opJ_e_pair r (b := -2) (x := larmorE4 r) <| by
    rw [hj4, inner_smul_left, inner_add_left, inner_smul_left, inner_larmorE3_larmorE4,
      inner_larmorE4_self, larmor_rpow_neg_half]; simp only [conj_trivial]; ring
  exact ⟨hp.1, hp.2, by rw [hp.2]; nlinarith [mul_pos h1 (Real.sqrt_pos.2 h1)]⟩

/-- Explicit action of the Tomita involution $S$ on $\{\mathbf{e}_i\}_{i=1}^4$. -/
theorem tomitaS_larmor_apply_e :
    let S := tomitaS (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
    S (larmorE1 r) = larmorE1 r ∧ S (larmorE2 r) = larmorE2 r ∧
      S (larmorE3 r) = larmorE3 r ∧ S (larmorE4 r) = -larmorE4 r :=
  ⟨tomitaS_apply_of_mem_left _ _ _ (larmorE1_mem_larmorK r),
    tomitaS_apply_of_mem_left _ _ _ (larmorE2_mem_larmorK r),
    tomitaS_apply_of_mem_left _ _ _ (larmorE3_mem_larmorK r),
    tomitaS_apply_of_mem_right _ _ _ (larmorE4_mem_larmorL r)⟩

/-- Explicit action of $\Delta^{1/2} = J S$ on $\{\mathbf{e}_i\}_{i=1}^4$. -/
theorem sqrt_modularDelta_larmor_apply_e :
    let D := CFC.sqrt (modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r))
    D (larmorE1 r) = larmorE1 r ∧ D (larmorE2 r) = larmorE2 r ∧
      D (larmorE3 r) = (1 / √(1 - (r : ℝ) ^ 2)) • (larmorE3 r + (r : ℝ) • larmorE4 r) ∧
      D (larmorE4 r) = (1 / √(1 - (r : ℝ) ^ 2)) • ((r : ℝ) • larmorE3 r + larmorE4 r) := by
  rw [← opJ_mul_tomitaS (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)]
  obtain ⟨hj1, hj2, hj3, hj4⟩ := opJ_larmor_apply_e r
  obtain ⟨hs1, hs2, hs3, hs4⟩ := tomitaS_larmor_apply_e r
  refine ⟨?_, ?_, ?_, ?_⟩
  · change opJ _ _ (tomitaS _ _ _ (larmorE1 r)) = _; rw [hs1, hj1]
  · change opJ _ _ (tomitaS _ _ _ (larmorE2 r)) = _; rw [hs2, hj2]
  · change opJ _ _ (tomitaS _ _ _ (larmorE3 r)) = _; rw [hs3, hj3, larmor_rpow_neg_half]
  · change opJ _ _ (tomitaS _ _ _ (larmorE4 r)) = _
    rw [hs4, map_neg, hj4, larmor_rpow_neg_half, neg_smul, neg_neg]

private lemma pos_div_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / √(b * a) = √(a / b) := by
  rw [Real.sqrt_mul hb.le, Real.sqrt_div ha.le]
  have hsa := (Real.sqrt_pos.2 ha).ne'; have hsb := (Real.sqrt_pos.2 hb).ne'
  calc a / (√b * √a) = (√a * √a) / (√b * √a) := by rw [Real.mul_self_sqrt ha.le]
    _ = √a / √b := by field_simp

/-- Diagonal action of $\Delta^{1/2}$ on $\{\mathbf{m}_i\}_{i=1}^4$. -/
theorem sqrt_modularDelta_larmor_apply_m :
    let D := CFC.sqrt (modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r))
    D (larmorM1 r) = larmorM1 r ∧ D (larmorM2 r) = larmorM2 r ∧
      D (larmorM3 r) = √((1 + (r : ℝ)) / (1 - (r : ℝ))) • larmorM3 r ∧
      D (larmorM4 r) = √((1 - (r : ℝ)) / (1 + (r : ℝ))) • larmorM4 r := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := sqrt_modularDelta_larmor_apply_e r
  have hm := one_sub_pos r; have hp := one_add_pos r
  have h1 : (1 + (r : ℝ)) / √(1 - (r : ℝ) ^ 2) = √((1 + (r : ℝ)) / (1 - (r : ℝ))) := by
    rw [show 1 - (r : ℝ) ^ 2 = (1 - (r : ℝ)) * (1 + (r : ℝ)) by ring]; exact pos_div_sqrt_mul hp hm
  have h2 : (1 - (r : ℝ)) / √(1 - (r : ℝ) ^ 2) = √((1 - (r : ℝ)) / (1 + (r : ℝ))) := by
    rw [show 1 - (r : ℝ) ^ 2 = (1 + (r : ℝ)) * (1 - (r : ℝ)) by ring]; exact pos_div_sqrt_mul hm hp
  refine ⟨hd1, hd2, ?_, ?_⟩
  · rw [larmorM3_def, map_add, hd3, hd4, ← h1]; module
  · rw [larmorM4_def, map_sub, hd3, hd4, ← h2]; module

/-- Diagonal action of the modular operator $\Delta$ on $\{\mathbf{m}_i\}_{i=1}^4$. -/
theorem modularDelta_larmor_apply_m :
    let Δ := modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
    Δ (larmorM1 r) = larmorM1 r ∧ Δ (larmorM2 r) = larmorM2 r ∧
      Δ (larmorM3 r) = ((1 + (r : ℝ)) / (1 - (r : ℝ))) • larmorM3 r ∧
      Δ (larmorM4 r) = ((1 - (r : ℝ)) / (1 + (r : ℝ))) • larmorM4 r := by
  dsimp only; let Δ := modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
  have hsq : ∀ v, CFC.sqrt Δ (CFC.sqrt Δ v) = Δ v := fun v ↦
    congr($(CFC.sqrt_mul_sqrt_self Δ (modularDelta_nonneg _ _ _)) v)
  obtain ⟨hd1, hd2, hd3, hd4⟩ := sqrt_modularDelta_larmor_apply_m r
  refine ⟨by rw [← hsq, hd1, hd1], by rw [← hsq, hd2, hd2], ?_, ?_⟩
  · rw [← hsq, hd3, map_smul, hd3, smul_smul,
      Real.mul_self_sqrt (div_pos (one_add_pos r) (one_sub_pos r)).le]
  · rw [← hsq, hd4, map_smul, hd4, smul_smul,
      Real.mul_self_sqrt (div_pos (one_sub_pos r) (one_add_pos r)).le]

end LarmorOperators

/-! ### Hamiltonian $H = \log \Delta$, Frequency $\omega$, and Harmonic ODEs -/

section LarmorHamiltonianAndODE
variable (r : Set.Ioo (-1 : ℝ) 1)

/-- Larmor precession frequency $\omega = \log\frac{1 + r}{1 - r}$. -/
def larmorOmega : ℝ := Real.log ((1 + (r : ℝ)) / (1 - (r : ℝ)))
theorem larmorOmega_def : larmorOmega r = Real.log ((1 + (r : ℝ)) / (1 - (r : ℝ))) := by rfl

/-- Nonvanishing of the Larmor precession frequency $\omega$ for $r \ne 0$. -/
theorem larmorOmega_ne_zero (hr : (r : ℝ) ≠ 0) : larmorOmega r ≠ 0 := by
  rw [larmorOmega_def]; intro hl
  have hm := one_sub_pos r; have hdp := div_pos (one_add_pos r) hm
  have hdiv : (1 + (r : ℝ)) / (1 - (r : ℝ)) = 1 :=
    ((Real.log_eq_zero.1 hl).resolve_left hdp.ne').resolve_right (by linarith)
  exact hr (by linarith [(div_eq_one_iff_eq hm.ne').1 hdiv])

/-- Modular Hamiltonian $H = \log \Delta$ on `LarmorHilbert r`. -/
def larmorH : LarmorHilbert r →L[ℝ] LarmorHilbert r :=
  CFC.log (modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r))
theorem larmorH_def :
    larmorH r = CFC.log (modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)) := by rfl
@[simp] theorem isSelfAdjoint_larmorH : _root_.IsSelfAdjoint (larmorH r) := by
  rw [larmorH_def]; exact IsSelfAdjoint.log

private lemma cfc_apply_eq_smul_of_apply_eq_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (hA : _root_.IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ A)) {c : ℝ} {x : H} (hx : A x = c • x) :
    cfc f A x = f c • x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hc : c ∈ spectrum ℝ A := by
      rw [spectrum.mem_iff]; rintro ⟨u, hu_eq⟩
      have hux : (u : H →L[ℝ] H) x = 0 := by
        rw [hu_eq, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hx,
          sub_self]
      exact hx0 (by simpa [← mul_apply_eq_comp] using congr_arg (↑u⁻¹ : H →L[ℝ] H) hux)
    have hcpct : CompactSpace (spectrum ℝ A) :=
      isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum A)
    let c₀ : spectrum ℝ A := ⟨c, hc⟩
    have key (g : C(spectrum ℝ A, ℝ)) : cfcHom hA g x = g c₀ • x := by
      induction g using ContinuousMap.induction_on_of_compact with
      | const a =>
        have ha : ContinuousMap.const (spectrum ℝ A) a =
            algebraMap ℝ C(spectrum ℝ A, ℝ) a := by ext; simp
        simp [ha, Algebra.algebraMap_eq_smul_one]
      | id => simpa [c₀, cfcHom_id hA] using hx
      | star_id => simpa [c₀, star_trivial, cfcHom_id hA] using hx
      | add g₁ g₂ hg₁ hg₂ => rw [map_add, add_apply, hg₁, hg₂, ContinuousMap.add_apply, add_smul]
      | mul g₁ g₂ hg₁ hg₂ =>
        rw [map_mul, mul_apply_eq_comp, hg₂, ContinuousLinearMap.map_smul, hg₁,
          ContinuousMap.mul_apply, mul_comm (g₁ c₀), mul_smul]
      | frequently g hg =>
        have hclosed : IsClosed {g : C(spectrum ℝ A, ℝ) | cfcHom hA g x = g c₀ • x} :=
          isClosed_eq ((ContinuousLinearMap.apply ℝ H x).continuous.comp (cfcHom_continuous hA))
            (by fun_prop)
        exact hclosed.closure_subset_iff.mpr subset_rfl (mem_closure_iff_frequently.mpr hg)
    rw [cfc_apply f A hA hf]; exact key ⟨_, hf.domRestrict⟩

/-- Diagonal action of $H = \log \Delta$ on $\{\mathbf{m}_i\}_{i=1}^4$. -/
theorem larmorH_apply_m :
    larmorH r (larmorM1 r) = 0 ∧ larmorH r (larmorM2 r) = 0 ∧
      larmorH r (larmorM3 r) = larmorOmega r • larmorM3 r ∧
      larmorH r (larmorM4 r) = (-larmorOmega r) • larmorM4 r := by
  let Δ := modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
  have hΔsa : _root_.IsSelfAdjoint Δ := isSelfAdjoint_modularDelta _ _ _
  have h0 : (0 : ℝ) ∉ spectrum ℝ Δ := spectrum.zero_notMem ℝ (isUnit_modularDelta _ _ _)
  have hlog : ContinuousOn Real.log (spectrum ℝ Δ) :=
    fun x hx ↦ (Real.continuousAt_log (fun hx0 ↦ h0 (hx0 ▸ hx))).continuousWithinAt
  have hH {c : ℝ} {v : LarmorHilbert r} (hv : Δ v = c • v) :
      larmorH r v = Real.log c • v := by
    rw [larmorH_def, CFC.log]; exact cfc_apply_eq_smul_of_apply_eq_smul hΔsa hlog hv
  obtain ⟨hm1, hm2, hm3, hm4⟩ := modularDelta_larmor_apply_m r
  refine ⟨by rw [hH (c := 1) (by rw [one_smul]; exact hm1), Real.log_one, zero_smul],
    by rw [hH (c := 1) (by rw [one_smul]; exact hm2), Real.log_one, zero_smul],
    by rw [hH hm3, larmorOmega_def], ?_⟩
  rw [hH hm4, larmorOmega_def, ← inv_div, Real.log_inv]

/-- Action of $H = \log \Delta$ on $\{\mathbf{e}_i\}_{i=1}^4$. -/
theorem larmorH_apply_e :
    larmorH r (larmorE1 r) = 0 ∧ larmorH r (larmorE2 r) = 0 ∧
      larmorH r (larmorE3 r) = larmorOmega r • larmorE4 r ∧
      larmorH r (larmorE4 r) = larmorOmega r • larmorE3 r := by
  obtain ⟨hm1, hm2, hm3, hm4⟩ := larmorH_apply_m r
  refine ⟨hm1, hm2, ?_, ?_⟩
  · rw [larmor_e3_eq_m, map_smul, map_add, hm3, hm4, larmor_e4_eq_m]; module
  · rw [larmor_e4_eq_m, map_smul, map_sub, hm3, hm4, larmor_e3_eq_m]; module

/-- Exponential relation $\exp(H) = \Delta$ in `LarmorHilbert r`. -/
theorem normSpace_exp_larmorH : NormedSpace.exp (larmorH r) =
    modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r) := by
  rw [larmorH_def]; exact CFC.exp_log _ (isStrictlyPositive_modularDelta _ _ _)

/-- Counterexample showing $H \mathbf{m}_3 = \log\frac{1+r}{1-r}\,\mathbf{m}_3 \ne
\left(\frac{1}{4}\log\frac{1+r}{1-r}\right)\mathbf{m}_3$ for every $r \ne 0$. -/
theorem larmorH_eigenvalue_ne_quarter_log (hr : (r : ℝ) ≠ 0) : larmorH r (larmorM3 r) ≠
    ((1 / 4 : ℝ) * Real.log ((1 + (r : ℝ)) / (1 - (r : ℝ)))) • larmorM3 r := by
  obtain ⟨_, _, hm3, _⟩ := larmorH_apply_m r; rw [hm3]; intro heq
  have hlog := larmorOmega_ne_zero r hr
  have hzero : ((3 / 4 : ℝ) * larmorOmega r) • larmorM3 r = 0 := by
    rw [show (3 / 4 : ℝ) * larmorOmega r = larmorOmega r -
      (1 / 4 : ℝ) * Real.log ((1 + (r : ℝ)) / (1 - (r : ℝ))) by rw [larmorOmega_def]; ring,
      sub_smul, heq, sub_self]
  rcases smul_eq_zero.1 hzero with hscal | hm
  · exact hlog (by linarith)
  · exact larmorM_ne_zero r 2 hm

/-- Concrete witness at $r = 1 / 2$ of
$H \mathbf{m}_3 = \log 3 \cdot \mathbf{m}_3 \ne (\frac{1}{4}\log 3)\mathbf{m}_3$. -/
theorem larmorH_eigenvalue_ne_quarter_log_half :
    let r : Set.Ioo (-1 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    larmorH r (larmorM3 r) = Real.log 3 • larmorM3 r ∧
      larmorH r (larmorM3 r) ≠ ((1 / 4 : ℝ) * Real.log ((1 + (r : ℝ)) / (1 - (r : ℝ)))) •
        larmorM3 r := by
  intro r; have h3 : (1 + (r : ℝ)) / (1 - (r : ℝ)) = 3 := by norm_num [r]
  refine ⟨?_, larmorH_eigenvalue_ne_quarter_log r (by norm_num [r])⟩
  rw [(larmorH_apply_m r).2.2.1, larmorOmega_def, h3]

/-- Harmonic coefficient $a_3(t) = a_{3,0} \cos(\omega t) + a_{4,0} \sin(\omega t)$. -/
def larmorCoeff3 (a₃₀ a₄₀ t : ℝ) : ℝ :=
  a₃₀ * Real.cos (larmorOmega r * t) + a₄₀ * Real.sin (larmorOmega r * t)
/-- Harmonic coefficient $a_4(t) = -a_{3,0} \sin(\omega t) + a_{4,0} \cos(\omega t)$. -/
def larmorCoeff4 (a₃₀ a₄₀ t : ℝ) : ℝ :=
  -a₃₀ * Real.sin (larmorOmega r * t) + a₄₀ * Real.cos (larmorOmega r * t)
theorem larmorCoeff3_def (a₃₀ a₄₀ t : ℝ) : larmorCoeff3 r a₃₀ a₄₀ t =
    a₃₀ * Real.cos (larmorOmega r * t) + a₄₀ * Real.sin (larmorOmega r * t) := by rfl
theorem larmorCoeff4_def (a₃₀ a₄₀ t : ℝ) : larmorCoeff4 r a₃₀ a₄₀ t =
    -a₃₀ * Real.sin (larmorOmega r * t) + a₄₀ * Real.cos (larmorOmega r * t) := by rfl

/-- Trajectory $y(t) = a_1 \mathbf{e}_1 + a_2 \mathbf{e}_2 + a_3(t) \mathbf{e}_3 \in
\mathscr K$. -/
def larmorOscK (a₁ a₂ a₃₀ a₄₀ t : ℝ) : LarmorHilbert r :=
  a₁ • larmorE1 r + a₂ • larmorE2 r + larmorCoeff3 r a₃₀ a₄₀ t • larmorE3 r
/-- Trajectory $z(t) = a_4(t) \mathbf{e}_4 \in \mathscr L$. -/
def larmorOscL (a₃₀ a₄₀ t : ℝ) : LarmorHilbert r := larmorCoeff4 r a₃₀ a₄₀ t • larmorE4 r
theorem larmorOscK_def (a₁ a₂ a₃₀ a₄₀ t : ℝ) : larmorOscK r a₁ a₂ a₃₀ a₄₀ t =
    a₁ • larmorE1 r + a₂ • larmorE2 r + larmorCoeff3 r a₃₀ a₄₀ t • larmorE3 r := by rfl
theorem larmorOscL_def (a₃₀ a₄₀ t : ℝ) :
    larmorOscL r a₃₀ a₄₀ t = larmorCoeff4 r a₃₀ a₄₀ t • larmorE4 r := by rfl

theorem larmorOscK_mem_larmorK (a₁ a₂ a₃₀ a₄₀ t : ℝ) :
    larmorOscK r a₁ a₂ a₃₀ a₄₀ t ∈ larmorK r :=
  (larmorK r).add_mem ((larmorK r).add_mem ((larmorK r).smul_mem _ (larmorE1_mem_larmorK r))
    ((larmorK r).smul_mem _ (larmorE2_mem_larmorK r)))
    ((larmorK r).smul_mem _ (larmorE3_mem_larmorK r))
theorem larmorOscL_mem_larmorL (a₃₀ a₄₀ t : ℝ) :
    larmorOscL r a₃₀ a₄₀ t ∈ larmorL r := (larmorL r).smul_mem _ (larmorE4_mem_larmorL r)

private lemma hasDerivAt_omega_mul (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ larmorOmega r * u) (larmorOmega r) t := by
  simpa using (hasDerivAt_id t).const_mul (larmorOmega r)

/-- First harmonic coordinate ODE $\dot a_3(t) = \omega a_4(t)$. -/
theorem hasDerivAt_larmorCoeff3 (a₃₀ a₄₀ t : ℝ) :
    HasDerivAt (larmorCoeff3 r a₃₀ a₄₀) (larmorOmega r * larmorCoeff4 r a₃₀ a₄₀ t) t := by
  convert (((hasDerivAt_omega_mul r t).cos).const_mul a₃₀).add
    (((hasDerivAt_omega_mul r t).sin).const_mul a₄₀) using 1
  · funext u; exact larmorCoeff3_def r a₃₀ a₄₀ u
  · rw [larmorCoeff4_def]; ring

/-- Second harmonic coordinate ODE $\dot a_4(t) = -\omega a_3(t)$. -/
theorem hasDerivAt_larmorCoeff4 (a₃₀ a₄₀ t : ℝ) :
    HasDerivAt (larmorCoeff4 r a₃₀ a₄₀) (-larmorOmega r * larmorCoeff3 r a₃₀ a₄₀ t) t := by
  convert (((hasDerivAt_omega_mul r t).sin).const_mul (-a₃₀)).add
    (((hasDerivAt_omega_mul r t).cos).const_mul a₄₀) using 1
  · funext u; exact larmorCoeff4_def r a₃₀ a₄₀ u
  · rw [larmorCoeff3_def]; ring

/-- Coupled vector ODE $\dot y(t) = H z(t)$ in $\mathscr K$. -/
theorem hasDerivAt_larmorOscK (a₁ a₂ a₃₀ a₄₀ t : ℝ) :
    HasDerivAt (larmorOscK r a₁ a₂ a₃₀ a₄₀) (larmorH r (larmorOscL r a₃₀ a₄₀ t)) t := by
  convert (hasDerivAt_const t (a₁ • larmorE1 r + a₂ • larmorE2 r)).add
    ((hasDerivAt_larmorCoeff3 r a₃₀ a₄₀ t).smul_const (larmorE3 r)) using 1
  · funext u; exact larmorOscK_def r a₁ a₂ a₃₀ a₄₀ u
  · rw [larmorOscL_def, map_smul, (larmorH_apply_e r).2.2.2, zero_add, smul_smul, mul_comm]

/-- Coupled vector ODE $\dot z(t) = -H y(t)$ in $\mathscr L$. -/
theorem hasDerivAt_larmorOscL (a₁ a₂ a₃₀ a₄₀ t : ℝ) :
    HasDerivAt (larmorOscL r a₃₀ a₄₀) (-(larmorH r (larmorOscK r a₁ a₂ a₃₀ a₄₀ t))) t := by
  convert (hasDerivAt_larmorCoeff4 r a₃₀ a₄₀ t).smul_const (larmorE4 r) using 1
  · funext u; exact larmorOscL_def r a₃₀ a₄₀ u
  · obtain ⟨h1, h2, h3, _⟩ := larmorH_apply_e r
    rw [larmorOscK_def, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]; module

/-- Uniqueness of solutions to the coupled vector ODE $\dot y(t) = H z(t)$,
$\dot z(t) = -H y(t)$ on $\mathscr K \oplus \mathscr L$. -/
theorem eq_larmorOsc_of_hasDerivAt (a₁ a₂ a₃ a₄ : ℝ → ℝ)
    (hy : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦ a₁ u • larmorE1 r + a₂ u • larmorE2 r + a₃ u • larmorE3 r)
      (larmorH r (a₄ t • larmorE4 r)) t)
    (hz : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ a₄ u • larmorE4 r)
      (-(larmorH r (a₁ t • larmorE1 r + a₂ t • larmorE2 r + a₃ t • larmorE3 r))) t)
    (t : ℝ) :
    a₁ t = a₁ 0 ∧ a₂ t = a₂ 0 ∧
      a₃ t = larmorCoeff3 r (a₃ 0) (a₄ 0) t ∧ a₄ t = larmorCoeff4 r (a₃ 0) (a₄ 0) t := by
  obtain ⟨hH1, hH2, hH3, hH4⟩ := larmorH_apply_e r
  have hm := one_sub_pos r
  have hp := one_add_pos r
  have hn0 : ⟪larmorM r 0, larmorM r 0⟫_ℝ ≠ 0 := by rw [inner_larmorM_self]; exact hm.ne'
  have hn1 : ⟪larmorM r 1, larmorM r 1⟫_ℝ ≠ 0 := by rw [inner_larmorM_self]; exact hp.ne'
  have hn2 : ⟪larmorM r 2, larmorM r 2⟫_ℝ ≠ 0 := by
    rw [inner_larmorM_self]; exact (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hm)) hp).ne'
  have he1 : larmorE1 r = larmorM r 0 := (larmorM_zero r).symm.trans (larmorM1_def r)
  have he2 : larmorE2 r = larmorM r 1 := (larmorM_one r).symm.trans (larmorM2_def r)
  have he3 : larmorE3 r = (1 / 2 : ℝ) • (larmorM r 2 + larmorM r 3) := by
    rw [larmor_e3_eq_m, larmorM_two, larmorM_three]
  have he4 : larmorE4 r = (1 / 2 : ℝ) • (larmorM r 2 - larmorM r 3) := by
    rw [larmor_e4_eq_m, larmorM_two, larmorM_three]
  have ho01 : ⟪larmorM r 0, larmorM r 1⟫_ℝ = 0 := inner_larmorM_eq_zero_of_ne r (by decide)
  have ho02 : ⟪larmorM r 0, larmorM r 2⟫_ℝ = 0 := inner_larmorM_eq_zero_of_ne r (by decide)
  have ho03 : ⟪larmorM r 0, larmorM r 3⟫_ℝ = 0 := inner_larmorM_eq_zero_of_ne r (by decide)
  have ho10 : ⟪larmorM r 1, larmorM r 0⟫_ℝ = 0 := inner_larmorM_eq_zero_of_ne r (by decide)
  have ho12 : ⟪larmorM r 1, larmorM r 2⟫_ℝ = 0 := inner_larmorM_eq_zero_of_ne r (by decide)
  have ho13 : ⟪larmorM r 1, larmorM r 3⟫_ℝ = 0 := inner_larmorM_eq_zero_of_ne r (by decide)
  have ho20 : ⟪larmorM r 2, larmorM r 0⟫_ℝ = 0 := inner_larmorM_eq_zero_of_ne r (by decide)
  have ho21 : ⟪larmorM r 2, larmorM r 1⟫_ℝ = 0 := inner_larmorM_eq_zero_of_ne r (by decide)
  have ho23 : ⟪larmorM r 2, larmorM r 3⟫_ℝ = 0 := inner_larmorM_eq_zero_of_ne r (by decide)
  have ha₁ : ∀ u : ℝ, HasDerivAt a₁ 0 u := fun u ↦ by
    have hd := ((innerSL ℝ (larmorM r 0)).hasFDerivAt.comp_hasDerivAt u (hy u)).div_const
      ⟪larmorM r 0, larmorM r 0⟫_ℝ
    convert hd using 1
    · funext s
      simp only [Function.comp_apply, innerSL_apply_apply, he1, he2, he3, inner_add_right,
        inner_smul_right, ho01, ho02, ho03]
      field_simp; ring
    · simp only [map_smul, hH4, he3, innerSL_apply_apply, inner_add_right, ho02, ho03]
      norm_num
  have ha₂ : ∀ u : ℝ, HasDerivAt a₂ 0 u := fun u ↦ by
    have hd := ((innerSL ℝ (larmorM r 1)).hasFDerivAt.comp_hasDerivAt u (hy u)).div_const
      ⟪larmorM r 1, larmorM r 1⟫_ℝ
    convert hd using 1
    · funext s
      simp only [Function.comp_apply, innerSL_apply_apply, he1, he2, he3, inner_add_right,
        inner_smul_right, ho10, ho12, ho13]
      field_simp; ring
    · simp only [map_smul, hH4, he3, innerSL_apply_apply, inner_add_right, ho12, ho13]
      norm_num
  have ha₃ : ∀ u : ℝ, HasDerivAt a₃ (larmorOmega r * a₄ u) u := fun u ↦ by
    have hd := (((innerSL ℝ (larmorM r 2)).hasFDerivAt.comp_hasDerivAt u (hy u)).div_const
      ⟪larmorM r 2, larmorM r 2⟫_ℝ).const_mul (2 : ℝ)
    convert hd using 1
    · funext s
      simp only [Function.comp_apply, innerSL_apply_apply, he1, he2, he3, inner_add_right,
        inner_smul_right, ho20, ho21, ho23]
      field_simp; ring
    · simp only [map_smul, hH4, he3, innerSL_apply_apply, inner_add_right, ho23]
      field_simp; ring
  have ha₄ : ∀ u : ℝ, HasDerivAt a₄ (-larmorOmega r * a₃ u) u := fun u ↦ by
    have hd := (((innerSL ℝ (larmorM r 2)).hasFDerivAt.comp_hasDerivAt u (hz u)).div_const
      ⟪larmorM r 2, larmorM r 2⟫_ℝ).const_mul (2 : ℝ)
    convert hd using 1
    · funext s
      simp only [Function.comp_apply, innerSL_apply_apply, he4, inner_smul_right, inner_sub_right,
        ho23]
      field_simp; ring
    · simp only [map_add, map_smul, hH1, hH2, hH3, smul_zero, zero_add, innerSL_apply_apply,
        inner_neg_right, he4, inner_smul_right, inner_sub_right, ho23]
      field_simp; ring
  have hconst₁ : a₁ t = a₁ 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (ha₁ u).differentiableAt) (fun u ↦ (ha₁ u).deriv) t 0
  have hconst₂ : a₂ t = a₂ 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (ha₂ u).differentiableAt) (fun u ↦ (ha₂ u).deriv) t 0
  let d₃ : ℝ → ℝ := fun u ↦ a₃ u - larmorCoeff3 r (a₃ 0) (a₄ 0) u
  let d₄ : ℝ → ℝ := fun u ↦ a₄ u - larmorCoeff4 r (a₃ 0) (a₄ 0) u
  have hd₃ : ∀ u : ℝ, HasDerivAt d₃ (larmorOmega r * d₄ u) u := fun u ↦ by
    have hsub := (ha₃ u).sub (hasDerivAt_larmorCoeff3 r (a₃ 0) (a₄ 0) u)
    convert hsub using 1; dsimp only [d₄]; ring
  have hd₄ : ∀ u : ℝ, HasDerivAt d₄ (-larmorOmega r * d₃ u) u := fun u ↦ by
    have hsub := (ha₄ u).sub (hasDerivAt_larmorCoeff4 r (a₃ 0) (a₄ 0) u)
    convert hsub using 1; dsimp only [d₃]; ring
  let energy : ℝ → ℝ := fun u ↦ d₃ u * d₃ u + d₄ u * d₄ u
  have henergy : ∀ u : ℝ, HasDerivAt energy 0 u := fun u ↦ by
    have hsum := ((hd₃ u).mul (hd₃ u)).add ((hd₄ u).mul (hd₄ u))
    convert hsum using 1; ring
  have henergy_eq : energy t = energy 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (henergy u).differentiableAt)
      (fun u ↦ (henergy u).deriv) t 0
  have henergy_zero : energy 0 = 0 := by
    simp [energy, d₃, d₄, larmorCoeff3_def, larmorCoeff4_def]
  have hsq_sum : d₃ t * d₃ t + d₄ t * d₄ t = 0 := henergy_eq.trans henergy_zero
  have hd₃t : d₃ t = 0 :=
    mul_self_eq_zero.1 (le_antisymm (by linarith [mul_self_nonneg (d₄ t)]) (mul_self_nonneg (d₃ t)))
  have hd₄t : d₄ t = 0 :=
    mul_self_eq_zero.1 (le_antisymm (by linarith [mul_self_nonneg (d₃ t)]) (mul_self_nonneg (d₄ t)))
  exact ⟨hconst₁, hconst₂, sub_eq_zero.1 hd₃t, sub_eq_zero.1 hd₄t⟩

end LarmorHamiltonianAndODE

end Papers.arxiv_2501_04010
