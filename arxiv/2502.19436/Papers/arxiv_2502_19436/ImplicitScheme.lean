module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Yang, Fabrice Deluzet, "Multiscale
   numerical methods for isothermal fluid models of confined plasmas", arXiv:2502.19436 (v1),
   https://arxiv.org/abs/2502.19436v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19436.Model
public import Papers.arxiv_2502_19436.StaggeredGrid
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Basic and Alternative Implicit Schemes, Limit Singularities, and Solver-Residual Estimates

Formalizes Sections 3.1–3.2 of Chang Yang and Fabrice Deluzet, *Multiscale numerical methods for
isothermal fluid models of confined plasmas* (`arXiv:2502.19436v1`), under standard Lean axioms.

## Main declarations
- **Basic implicit**: `xiParam`, `basicImplicitBlockOp`, `basicImplicitPrintedBlockOp`,
  `basicImplicitScheme_wellPosed_quasineutral_and_singular_drift`,
  `basicImplicitPrintedScheme_wellPosed_quasineutral_and_singular_drift`,
  `staggered_basicImplicitScheme_wellPosed_and_singular`.
- **Alternative implicit & Hall comparison**: `altImplicitBlockOp`, `isUnit_altImplicitBlockOp`,
  `not_isUnit_altImplicitPrinted_staggered_drift`, `perpDiv_mobility_grad_ne_smul_laplacian`.
- **Solver residuals**: `boltzmannEdgeResidual`, `DiscretePoissonResidualEq`,
  `norm_quasineutral_charge_density_eq_norm_residual`, `norm_boltzmannEdgeResidual_le_drift`,
  `norm_implicitParallelMomentum_rate_eq`, `tendsto_implicitParallelMomentum_rate_atTop`.

## Source correspondence
`paper-arxiv.tex` (`arXiv:2502.19436v1`, lines 338–630): Sections 3.1–3.2 (Definitions 3.1–3.3,
Hypothesis 3.1, Propositions 3.1–3.5, Remarks 3.1–3.2, Eqs. (3.7)–(3.9), and Eqs. (3.12)–(3.22)).

## Formalization Notes
- Eq. (3.8b) (`paper-arxiv.tex:414`) prints `-[ξ Id - Δ_{∥,T_e}^h] n_e^{k+1} + ξ F_2` instead
  of `[ξ Id - Δ_{∥,T_e}^h] n_e^{k+1} - ξ F_2` from `E_∥ = -∇_∥ φ`, making Proposition 3.2
  (`paper-arxiv.tex:420–425`) false in the drift limit `ξ = 0, λ > 0`
  (`not_isUnit_altImplicitPrinted_staggered_drift`, repaired in `altImplicitBlockOp` and
  `isUnit_altImplicitBlockOp`).
- Consistent with the paper's isothermal constant-`T_e` assumption (`paper-arxiv.tex:134`),
  `isUnit_basicImplicitBlockOp_pos_xi` and `isUnit_altImplicitBlockOp` take `LTe = Te • L0` for
  `λ ≠ 0`, while all quasi-neutral (`λ = 0`) statements hold for arbitrary `LTe`.
- Eqs. (3.4a) and (3.7) (`paper-arxiv.tex:306, 364`) print `+n_e^k ∇_∥ φ^{k+1}` / positive
  off-diagonals; both `basicImplicitBlockOp` and `basicImplicitPrintedBlockOp` satisfy Prop. 3.1.
- Eq. (3.12) (`paper-arxiv.tex:494`) prints `-λ Δ_∥^h` instead of `-λ² Δ_∥^h`
  (`DiscretePoissonResidualEq` parameterizes `k_pow : ℕ`), and the proof of Prop. 3.4
  (`paper-arxiv.tex:602`) omits `Δy` before `ξ ∑` (`boltzmann_flux_telescoping`).
-/

public section
namespace Papers.arxiv_2502_19436
open Filter ContinuousLinearMap
open scoped BigOperators Topology InnerProductSpace Laplacian Matrix

/-! ### 1. Basic Implicit Scheme on Complete Real Hilbert Spaces -/

/-- Scaled acoustic parameter `ξ = ε_{M,e} / Δt²` entering the implicit block systems. -/
noncomputable def xiParam (εMe dt : ℝ) : ℝ := εMe / dt ^ 2
@[simp] theorem xiParam_zero_left (dt : ℝ) : xiParam 0 dt = 0 := by simp [xiParam]

private lemma existsUnique_of_isUnit_clm {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {M : E →L[ℝ] E} (hM : IsUnit M) (rhs : E) : ∃! u : E, M u = rhs := by
  obtain ⟨u, rfl⟩ := hM; refine ⟨(↑u⁻¹ : E →L[ℝ] E) rhs, ?_, fun x hx ↦ ?_⟩
  · simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun u.mul_inv rhs
  · calc x = ((↑u⁻¹ : E →L[ℝ] E) * (u : E →L[ℝ] E)) x := by rw [u.inv_mul]; rfl
      _ = (↑u⁻¹ : E →L[ℝ] E) rhs := by rw [mul_apply_eq_comp, hx]
private lemma surjective_of_isUnit_clm {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {M : E →L[ℝ] E} (hM : IsUnit M) : Function.Surjective M :=
  fun y ↦ ⟨_, (existsUnique_of_isUnit_clm hM y).choose_spec.1⟩
private lemma injective_of_isUnit_clm {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {M : E →L[ℝ] E} (hM : IsUnit M) : Function.Injective M :=
  fun _ _ hxy ↦ (existsUnique_of_isUnit_clm hM _).unique hxy rfl

section HilbertSchemes
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Physically consistent 1D basic implicit `2 × 2` block operator on `WithLp 2 (H × H)`. -/
noncomputable def basicImplicitBlockOp (lam xi : ℝ) (L0 Lne LTe : H →L[ℝ] H) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  blockOp ((xi * lam ^ 2) • L0 + Lne) (-LTe) (-Lne) (xi • 1 + LTe)
@[simp] theorem basicImplicitBlockOp_apply (lam xi : ℝ) (L0 Lne LTe : H →L[ℝ] H)
    (u : WithLp 2 (H × H)) : basicImplicitBlockOp lam xi L0 Lne LTe u =
      WithLp.toLp 2 (((xi * lam ^ 2) • L0 + Lne) u.fst - LTe u.snd,
        -Lne u.fst + (xi • 1 + LTe) u.snd) := by simp [basicImplicitBlockOp, sub_eq_add_neg]
/-- Summing both block rows of `basicImplicitBlockOp` recovers `(ξ λ²) L_0 φ + ξ n_e`. -/
theorem fst_basicImplicitBlockOp_add_snd (lam xi : ℝ) (L0 Lne LTe : H →L[ℝ] H)
    (u : WithLp 2 (H × H)) : (basicImplicitBlockOp lam xi L0 Lne LTe u).fst +
      (basicImplicitBlockOp lam xi L0 Lne LTe u).snd = (xi * lam ^ 2) • L0 u.fst + xi • u.snd := by
  simp only [basicImplicitBlockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, add_apply, smul_apply,
    one_apply_eq_self]; abel
/-- Basic implicit `2 × 2` block operator with positive `+LTe` and `+Lne` off-diagonal signs. -/
noncomputable def basicImplicitPrintedBlockOp (lam xi : ℝ) (L0 Lne LTe : H →L[ℝ] H) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  blockOp ((xi * lam ^ 2) • L0 + Lne) LTe Lne (xi • 1 + LTe)
@[simp] theorem basicImplicitPrintedBlockOp_apply (lam xi : ℝ) (L0 Lne LTe : H →L[ℝ] H)
    (u : WithLp 2 (H × H)) : basicImplicitPrintedBlockOp lam xi L0 Lne LTe u =
      WithLp.toLp 2 (((xi * lam ^ 2) • L0 + Lne) u.fst + LTe u.snd,
        Lne u.fst + (xi • 1 + LTe) u.snd) := by rfl

private lemma isUnit_smul_one_clm {c : ℝ} (hc : c ≠ 0) : IsUnit (c • (1 : H →L[ℝ] H)) :=
  isUnit_iff_exists.mpr ⟨c⁻¹ • (1 : H →L[ℝ] H), by ext x; simp [hc], by ext x; simp [hc]⟩
private noncomputable def blockColSwap : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  blockOp 0 (1 : H →L[ℝ] H) (1 : H →L[ℝ] H) 0
private lemma isUnit_blockColSwap : IsUnit (blockColSwap (H := H)) := by
  have hsq : blockColSwap * blockColSwap = (1 : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)) := by
    ext x; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [blockColSwap]
  exact isUnit_iff_exists.mpr ⟨blockColSwap, hsq, hsq⟩
private lemma isUnit_blockOp_of_inverse12 {A B B_inv C D : H →L[ℝ] H} (hB₁ : B ∘L B_inv = 1)
    (hB₂ : B_inv ∘L B = 1) (hS : IsUnit (C - D ∘L B_inv ∘L A)) : IsUnit (blockOp A B C D) := by
  rw [← IsUnit.mul_right_iff (isUnit_blockColSwap (H := H))]
  have hp : blockOp A B C D * blockColSwap = blockOp B A D C := by
    simp only [blockColSwap, blockOp_mul_blockOp, blockOp_eq_iff]
    exact ⟨by ext; simp, by ext; simp, by ext; simp, by ext; simp⟩
  rw [hp, isUnit_blockOp_iff_of_inverse11 A D C hB₁ hB₂]; exact hS
private lemma isUnit_ellipticSchur [CompleteSpace H] {L0 Lne : H →L[ℝ] H}
    (hL0 : IsStrictlyPositive L0) (hLne : IsStrictlyPositive Lne) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IsUnit (Lne + a • L0 + b • (L0 ∘L L0)) := by
  obtain ⟨hsa, c₀, hc₀, h0c⟩ := isStrictlyPositive_iff_exists_coercive.mp hL0
  obtain ⟨_, c, hc, hnec⟩ := isStrictlyPositive_iff_exists_coercive.mp hLne
  refine isUnit_of_coercive _ hc fun x ↦ ?_; have h0 : 0 ≤ ⟪L0 x, x⟫_ℝ := by
    rw [real_inner_comm]; exact (mul_nonneg hc₀.le (sq_nonneg _)).trans (by simpa using h0c x)
  have hsq : ⟪(L0 ∘L L0) x, x⟫_ℝ = ‖L0 x‖ ^ 2 := by
    rw [comp_apply, real_inner_comm, ← hsa.adjoint_eq, adjoint_inner_right, hsa.adjoint_eq,
      real_inner_self_eq_norm_sq]
  simp only [RCLike.re_to_real, add_apply, smul_apply, inner_add_left, real_inner_smul_left, hsq]
  nlinarith [mul_nonneg ha h0, mul_nonneg hb (sq_nonneg ‖L0 x‖),
    show c * ‖x‖ ^ 2 ≤ ⟪Lne x, x⟫_ℝ by rw [real_inner_comm]; simpa using hnec x]
private lemma isUnit_blockOp_schur_xi {Lne B : H →L[ℝ] H} (hLne : IsStrictlyPositive Lne)
    {xi s : ℝ} (hxi : xi ≠ 0) (hs : s * s = 1) :
    IsUnit (blockOp Lne (s • B) (s • Lne) (xi • 1 + B)) := by
  have hA₁ : Lne ∘L Ring.inverse Lne = 1 := Ring.mul_inverse_cancel Lne hLne.isUnit
  rw [isUnit_blockOp_iff_of_inverse11 (s • B) (s • Lne) (xi • 1 + B) hA₁
    (Ring.inverse_mul_cancel Lne hLne.isUnit)]
  have hS : opSchurComplement11 (Ring.inverse Lne) (s • B) (s • Lne) (xi • 1 + B) =
      xi • (1 : H →L[ℝ] H) := by
    ext x; have hx : Lne (Ring.inverse Lne (B x)) = B x := DFunLike.congr_fun hA₁ (B x)
    simp [opSchurComplement11_apply, hx, smul_smul, hs]
  rw [hS]; exact isUnit_smul_one_clm hxi

/-- Quasi-neutral limit (`λ = 0`, `ξ ≠ 0`) well-posedness of `basicImplicitBlockOp`. -/
theorem isUnit_basicImplicitBlockOp_zero_lam {L0 Lne LTe : H →L[ℝ] H}
    (hLne : IsStrictlyPositive Lne) {xi : ℝ} (hxi : xi ≠ 0) :
    IsUnit (basicImplicitBlockOp 0 xi L0 Lne LTe) ∧ ∀ rhs : WithLp 2 (H × H),
      ∃! u : WithLp 2 (H × H), basicImplicitBlockOp 0 xi L0 Lne LTe u = rhs := by
  refine (fun hu ↦ ⟨hu, existsUnique_of_isUnit_clm hu⟩) ?_
  simpa [basicImplicitBlockOp] using isUnit_blockOp_schur_xi hLne hxi (s := -1) (by norm_num)
/-- Quasi-neutral limit (`λ = 0`, `ξ ≠ 0`) well-posedness of `basicImplicitPrintedBlockOp`. -/
theorem isUnit_basicImplicitPrintedBlockOp_zero_lam {L0 Lne LTe : H →L[ℝ] H}
    (hLne : IsStrictlyPositive Lne) {xi : ℝ} (hxi : xi ≠ 0) :
    IsUnit (basicImplicitPrintedBlockOp 0 xi L0 Lne LTe) ∧ ∀ rhs : WithLp 2 (H × H),
      ∃! u : WithLp 2 (H × H), basicImplicitPrintedBlockOp 0 xi L0 Lne LTe u = rhs := by
  refine (fun hu ↦ ⟨hu, existsUnique_of_isUnit_clm hu⟩) ?_
  simpa [basicImplicitPrintedBlockOp] using isUnit_blockOp_schur_xi hLne hxi (s := 1) (by norm_num)
/-- Isothermal (`L_{T_e} = T_e • L_0`, `0 ≤ T_e`, `0 < ξ`) well-posedness for every `λ ∈ ℝ`. -/
theorem isUnit_basicImplicitBlockOp_pos_xi [CompleteSpace H] {L0 Lne : H →L[ℝ] H}
    (hL0 : IsStrictlyPositive L0) (hLne : IsStrictlyPositive Lne)
    {Te xi : ℝ} (hTe : 0 ≤ Te) (hxi : 0 < xi) (lam : ℝ) :
    IsUnit (basicImplicitBlockOp lam xi L0 Lne (Te • L0)) ∧ ∀ rhs : WithLp 2 (H × H),
      ∃! u : WithLp 2 (H × H), basicImplicitBlockOp lam xi L0 Lne (Te • L0) u = rhs := by
  refine (fun hu ↦ ⟨hu, existsUnique_of_isUnit_clm hu⟩) ?_
  let U := (upperBlockShear (1 : H →L[ℝ] H)).toContinuousLinearMap
  rw [← IsUnit.mul_left_iff (show IsUnit U from ⟨(upperBlockShear 1).toUnit, rfl⟩)]
  have hp : U * basicImplicitBlockOp lam xi L0 Lne (Te • L0) =
      blockOp ((xi * lam ^ 2) • L0) (xi • 1) (-Lne) (xi • 1 + Te • L0) := by
    simp only [U, toContinuousLinearMap_upperBlockShear, basicImplicitBlockOp,
      blockOp_mul_blockOp, blockOp_eq_iff]
    exact ⟨by ext; simp, by ext; simp, by ext; simp, by ext; simp⟩
  rw [hp]; refine isUnit_blockOp_of_inverse12 (B_inv := xi⁻¹ • (1 : H →L[ℝ] H))
    (by ext x; simp [hxi.ne']) (by ext x; simp [hxi.ne']) ?_
  have hS : -Lne - (xi • (1 : H →L[ℝ] H) + Te • L0) ∘L (xi⁻¹ • 1) ∘L ((xi * lam ^ 2) • L0) =
      -(Lne + (xi * lam ^ 2) • L0 + (lam ^ 2 * Te) • (L0 ∘L L0)) := by
    ext x; simp only [sub_apply, neg_apply, add_apply, comp_apply, smul_apply, one_apply_eq_self,
      map_smul, smul_add, smul_smul]
    rw [show xi * lam ^ 2 * xi⁻¹ * xi = xi * lam ^ 2 by field_simp,
        show xi * lam ^ 2 * xi⁻¹ * Te = lam ^ 2 * Te by field_simp]; abel
  rw [hS]; exact (isUnit_ellipticSchur hL0 hLne (by positivity) (by positivity)).neg
/-- Explicit kernel identity at `ξ = 0`: `(φ₀, L_{T_e}⁻¹ (L_{n_e} φ₀))` lies in the kernel. -/
theorem basicImplicitBlockOp_zero_xi_kernel {L0 Lne LTe : H →L[ℝ] H}
    (hLTe : IsStrictlyPositive LTe) (lam : ℝ) (φ₀ : H) :
    basicImplicitBlockOp lam 0 L0 Lne LTe (WithLp.toLp 2 (φ₀, Ring.inverse LTe (Lne φ₀))) = 0 := by
  have hinv : LTe (Ring.inverse LTe (Lne φ₀)) = Lne φ₀ :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel LTe hLTe.isUnit) (Lne φ₀)
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hinv]) (by simp [hinv]))
/-- Non-injectivity of `basicImplicitBlockOp` in the drift limit `ξ = 0` for every `λ ∈ ℝ`. -/
theorem not_injective_basicImplicitBlockOp_zero_xi [Nontrivial H] {L0 Lne LTe : H →L[ℝ] H}
    (hLTe : IsStrictlyPositive LTe) (lam : ℝ) :
    ¬ Function.Injective (basicImplicitBlockOp lam 0 L0 Lne LTe) := fun hinj ↦ by
  obtain ⟨φ₀, hφ₀⟩ := exists_ne (0 : H)
  have hv0 : (WithLp.toLp 2 (φ₀, Ring.inverse LTe (Lne φ₀)) : WithLp 2 (H × H)) = 0 :=
    hinj (by rw [basicImplicitBlockOp_zero_xi_kernel hLTe lam φ₀, map_zero])
  exact hφ₀ (congrArg WithLp.fst hv0)
/-- Non-surjectivity of `basicImplicitBlockOp` in the drift limit `ξ = 0` for every `λ ∈ ℝ`. -/
theorem not_surjective_basicImplicitBlockOp_zero_xi [Nontrivial H] (L0 Lne LTe : H →L[ℝ] H)
    (lam : ℝ) : ¬ Function.Surjective (basicImplicitBlockOp lam 0 L0 Lne LTe) := fun hsurj ↦ by
  obtain ⟨φ₀, hφ₀⟩ := exists_ne (0 : H); obtain ⟨u, hu⟩ := hsurj (WithLp.toLp 2 (φ₀, 0))
  exact hφ₀ (by simpa [hu] using fst_basicImplicitBlockOp_add_snd lam 0 L0 Lne LTe u)
/-- Singularity (`¬ IsUnit`) of `basicImplicitBlockOp` in the drift limit `ξ = 0`. -/
theorem not_isUnit_basicImplicitBlockOp_zero_xi [Nontrivial H] (L0 Lne LTe : H →L[ℝ] H)
    (lam : ℝ) : ¬ IsUnit (basicImplicitBlockOp lam 0 L0 Lne LTe) :=
  fun h ↦ not_surjective_basicImplicitBlockOp_zero_xi L0 Lne LTe lam (surjective_of_isUnit_clm h)
/-- Singularity (`¬ IsUnit`) of `basicImplicitPrintedBlockOp` in the drift limit `ξ = 0`. -/
theorem not_isUnit_basicImplicitPrintedBlockOp_zero_xi [Nontrivial H] (L0 Lne LTe : H →L[ℝ] H)
    (lam : ℝ) : ¬ IsUnit (basicImplicitPrintedBlockOp lam 0 L0 Lne LTe) := fun h ↦ by
  obtain ⟨φ₀, hφ₀⟩ := exists_ne (0 : H)
  obtain ⟨x, hx⟩ := surjective_of_isUnit_clm h (WithLp.toLp 2 (φ₀, 0))
  have hfst := congrArg WithLp.fst hx; have hsnd := congrArg WithLp.snd hx
  simp only [basicImplicitPrintedBlockOp_apply, zero_mul, zero_smul, zero_add,
    WithLp.toLp_fst, WithLp.toLp_snd] at hfst hsnd; exact hφ₀ (hfst.symm.trans hsnd)
/-- Quasi-neutral and positive-`ξ` well-posedness versus `ξ = 0` singularity of
`basicImplicitBlockOp` on complete real Hilbert spaces. -/
theorem basicImplicitScheme_wellPosed_quasineutral_and_singular_drift [CompleteSpace H]
    [Nontrivial H] {L0 Lne LTe : H →L[ℝ] H} (hL0 : IsStrictlyPositive L0)
    (hLne : IsStrictlyPositive Lne) (hLTe : IsStrictlyPositive LTe) :
    (∀ {xi : ℝ}, xi ≠ 0 → IsUnit (basicImplicitBlockOp 0 xi L0 Lne LTe)) ∧
      (∀ {Te xi : ℝ}, 0 ≤ Te → 0 < xi → ∀ lam : ℝ,
        IsUnit (basicImplicitBlockOp lam xi L0 Lne (Te • L0))) ∧
      (∀ lam : ℝ, (∃ v : WithLp 2 (H × H), v.fst ≠ 0 ∧ v.snd ≠ 0 ∧
          basicImplicitBlockOp lam 0 L0 Lne LTe v = 0) ∧
        ¬ Function.Injective (basicImplicitBlockOp lam 0 L0 Lne LTe) ∧
        ¬ Function.Surjective (basicImplicitBlockOp lam 0 L0 Lne LTe) ∧
        ¬ IsUnit (basicImplicitBlockOp lam 0 L0 Lne LTe)) := by
  refine ⟨fun hxi ↦ (isUnit_basicImplicitBlockOp_zero_lam hLne hxi).1,
    fun hTe hxi lam ↦ (isUnit_basicImplicitBlockOp_pos_xi hL0 hLne hTe hxi lam).1, fun lam ↦ ?_⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_ne (0 : H)
  have hsnd : Ring.inverse LTe (Lne φ₀) ≠ 0 := fun h0 ↦ hφ₀ <| by
    have h1 : Lne φ₀ = LTe (Ring.inverse LTe (Lne φ₀)) :=
      (DFunLike.congr_fun (Ring.mul_inverse_cancel LTe hLTe.isUnit) (Lne φ₀)).symm
    have h2 : φ₀ = Ring.inverse Lne (Lne φ₀) :=
      (DFunLike.congr_fun (Ring.inverse_mul_cancel Lne hLne.isUnit) φ₀).symm
    rw [h0, map_zero] at h1; rwa [h1, map_zero] at h2
  exact ⟨⟨WithLp.toLp 2 (φ₀, Ring.inverse LTe (Lne φ₀)), hφ₀, hsnd,
      basicImplicitBlockOp_zero_xi_kernel hLTe lam φ₀⟩,
    not_injective_basicImplicitBlockOp_zero_xi hLTe lam,
    not_surjective_basicImplicitBlockOp_zero_xi L0 Lne LTe lam,
    not_isUnit_basicImplicitBlockOp_zero_xi L0 Lne LTe lam⟩

private noncomputable def blockSignFlip : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  blockOp (1 : H →L[ℝ] H) 0 0 (-1 : H →L[ℝ] H)
private lemma isUnit_blockSignFlip : IsUnit (blockSignFlip (H := H)) := by
  have hsq : blockSignFlip * blockSignFlip = (1 : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)) := by
    ext x; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [blockSignFlip]
  exact isUnit_iff_exists.mpr ⟨blockSignFlip, hsq, hsq⟩
private lemma basicImplicitPrintedBlockOp_eq_conj (lam xi : ℝ) (L0 Lne LTe : H →L[ℝ] H) :
    basicImplicitPrintedBlockOp lam xi L0 Lne LTe =
      blockSignFlip * basicImplicitBlockOp lam xi L0 Lne LTe * blockSignFlip := by
  simp only [blockSignFlip, basicImplicitBlockOp, basicImplicitPrintedBlockOp,
    blockOp_mul_blockOp, blockOp_eq_iff]
  exact ⟨by ext; simp, by ext; simp, by ext; simp, by ext; simp [add_comm]⟩

/-- Quasi-neutral and positive-`ξ` well-posedness versus `ξ = 0` singularity of
`basicImplicitPrintedBlockOp` on complete real Hilbert spaces. -/
theorem basicImplicitPrintedScheme_wellPosed_quasineutral_and_singular_drift [CompleteSpace H]
    [Nontrivial H] {L0 Lne LTe : H →L[ℝ] H} (hL0 : IsStrictlyPositive L0)
    (hLne : IsStrictlyPositive Lne) (hLTe : IsStrictlyPositive LTe) :
    (∀ {xi : ℝ}, xi ≠ 0 → IsUnit (basicImplicitPrintedBlockOp 0 xi L0 Lne LTe)) ∧
      (∀ {Te xi : ℝ}, 0 ≤ Te → 0 < xi → ∀ lam : ℝ,
        IsUnit (basicImplicitPrintedBlockOp lam xi L0 Lne (Te • L0))) ∧
      (∀ lam : ℝ, (∃ v : WithLp 2 (H × H), v.fst ≠ 0 ∧ v.snd ≠ 0 ∧
          basicImplicitPrintedBlockOp lam 0 L0 Lne LTe v = 0) ∧
        ¬ Function.Injective (basicImplicitPrintedBlockOp lam 0 L0 Lne LTe) ∧
        ¬ Function.Surjective (basicImplicitPrintedBlockOp lam 0 L0 Lne LTe) ∧
        ¬ IsUnit (basicImplicitPrintedBlockOp lam 0 L0 Lne LTe)) := by
  obtain ⟨h0, hpos, hsing⟩ :=
    basicImplicitScheme_wellPosed_quasineutral_and_singular_drift hL0 hLne hLTe
  refine ⟨fun hxi ↦ (isUnit_basicImplicitPrintedBlockOp_zero_lam hLne hxi).1,
    fun hTe hxi lam ↦ ?_, fun lam ↦ ?_⟩
  · rw [basicImplicitPrintedBlockOp_eq_conj]
    exact (isUnit_blockSignFlip.mul (hpos hTe hxi lam)).mul isUnit_blockSignFlip
  · obtain ⟨⟨v, hv1, hv2, hv0⟩, _, _, _⟩ := hsing lam
    let w : WithLp 2 (H × H) := WithLp.toLp 2 (v.fst, -v.snd)
    have hbw : blockSignFlip w = v :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [blockSignFlip, w]) (by simp [blockSignFlip, w]))
    have hw0 : basicImplicitPrintedBlockOp lam 0 L0 Lne LTe w = 0 := by
      rw [basicImplicitPrintedBlockOp_eq_conj]; simp [mul_apply_eq_comp, hbw, hv0]
    refine ⟨⟨w, hv1, neg_ne_zero.mpr hv2, hw0⟩, fun hinj ↦ hv1 ?_, fun hsurj ↦ ?_,
      not_isUnit_basicImplicitPrintedBlockOp_zero_xi L0 Lne LTe lam⟩
    · exact congrArg WithLp.fst (hinj (hw0.trans (map_zero _).symm))
    · obtain ⟨φ₀, hφ₀⟩ := exists_ne (0 : H)
      obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 (φ₀, 0))
      have hfst := congrArg WithLp.fst hx; have hsnd := congrArg WithLp.snd hx
      simp only [basicImplicitPrintedBlockOp_apply, zero_mul, zero_smul, zero_add,
        WithLp.toLp_fst, WithLp.toLp_snd] at hfst hsnd
      exact hφ₀ (hfst.symm.trans hsnd)

/-! ### 2. Alternative Implicit Scheme, Counterexample, and Hall-Mobility Comparison -/
/-- Physically consistent alternative implicit `2 × 2` block operator on `WithLp 2 (H × H)`. -/
noncomputable def altImplicitBlockOp (lam xi : ℝ) (L0 Lne LTe : H →L[ℝ] H) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  blockOp (lam ^ 2 • L0) (1 : H →L[ℝ] H) Lne (-(xi • 1 + LTe))
@[simp] theorem altImplicitBlockOp_apply (lam xi : ℝ) (L0 Lne LTe : H →L[ℝ] H)
    (u : WithLp 2 (H × H)) : altImplicitBlockOp lam xi L0 Lne LTe u =
      WithLp.toLp 2 ((lam ^ 2 • L0) u.fst + u.snd, Lne u.fst - (xi • 1 + LTe) u.snd) := by
  simp [altImplicitBlockOp, sub_eq_add_neg]
/-- Alternative implicit `2 × 2` block operator with positive `+(ξ • 1 + LTe)` lower-right block. -/
noncomputable def altImplicitPrintedBlockOp (lam xi : ℝ) (L0 Lne LTe : H →L[ℝ] H) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  blockOp (lam ^ 2 • L0) (1 : H →L[ℝ] H) Lne (xi • 1 + LTe)
@[simp] theorem altImplicitPrintedBlockOp_apply (lam xi : ℝ) (L0 Lne LTe : H →L[ℝ] H)
    (u : WithLp 2 (H × H)) : altImplicitPrintedBlockOp lam xi L0 Lne LTe u =
      WithLp.toLp 2 ((lam ^ 2 • L0) u.fst + u.snd, Lne u.fst + (xi • 1 + LTe) u.snd) := by rfl
private lemma isUnit_blockOp_zero_one {Lne D : H →L[ℝ] H} (hLne : IsStrictlyPositive Lne) :
    IsUnit (blockOp 0 (1 : H →L[ℝ] H) Lne D) := isUnit_blockOp_of_inverse12 (B_inv := 1)
  (by ext; simp) (by ext; simp) (by simpa using hLne.isUnit)
/-- At `λ = 0` and any `ξ ∈ ℝ` (including `λ = 0, ξ = 0`), `altImplicitPrintedBlockOp` is a unit. -/
theorem isUnit_altImplicitPrintedBlockOp_zero_lam {L0 Lne LTe : H →L[ℝ] H}
    (hLne : IsStrictlyPositive Lne) (xi : ℝ) :
    IsUnit (altImplicitPrintedBlockOp 0 xi L0 Lne LTe) := by
  simpa [altImplicitPrintedBlockOp] using isUnit_blockOp_zero_one hLne
/-- At `λ = 0` and any `ξ ∈ ℝ` (including `λ = 0, ξ = 0`), `altImplicitBlockOp` is a unit. -/
theorem isUnit_altImplicitBlockOp_zero_lam {L0 Lne LTe : H →L[ℝ] H}
    (hLne : IsStrictlyPositive Lne) (xi : ℝ) : IsUnit (altImplicitBlockOp 0 xi L0 Lne LTe) := by
  simpa [altImplicitBlockOp] using isUnit_blockOp_zero_one hLne
/-- Invertibility and unique solvability of `altImplicitBlockOp` for all `λ` and `0 ≤ T_e, ξ`. -/
theorem isUnit_altImplicitBlockOp [CompleteSpace H] {L0 Lne : H →L[ℝ] H}
    (hL0 : IsStrictlyPositive L0) (hLne : IsStrictlyPositive Lne)
    {Te xi : ℝ} (hTe : 0 ≤ Te) (hxi : 0 ≤ xi) (lam : ℝ) :
    IsUnit (altImplicitBlockOp lam xi L0 Lne (Te • L0)) ∧ ∀ rhs : WithLp 2 (H × H),
      ∃! u : WithLp 2 (H × H), altImplicitBlockOp lam xi L0 Lne (Te • L0) u = rhs := by
  refine (fun hu ↦ ⟨hu, existsUnique_of_isUnit_clm hu⟩) <|
    isUnit_blockOp_of_inverse12 (B_inv := 1) (by ext; simp) (by ext; simp) ?_
  have hS : Lne - (-(xi • (1 : H →L[ℝ] H) + Te • L0)) ∘L 1 ∘L (lam ^ 2 • L0) =
      Lne + (lam ^ 2 * xi) • L0 + (lam ^ 2 * Te) • (L0 ∘L L0) := by
    ext x; simp only [sub_apply, neg_apply, add_apply, comp_apply, smul_apply, one_apply_eq_self,
      map_smul]; rw [smul_neg, sub_neg_eq_add, smul_add, smul_smul, smul_smul]; abel
  rw [hS]; exact isUnit_ellipticSchur hL0 hLne (by positivity) (by positivity)
end HilbertSchemes

/-- Staggered-grid well-posedness and drift-limit singularity of `basicImplicitBlockOp` on
`EuclideanSpace ℝ (Fin Nx × Fin Ny)`. -/
theorem staggered_basicImplicitScheme_wellPosed_and_singular {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dy Te : ℝ} (hdy : dy ≠ 0) (hTe : 0 < Te) {neFace : Fin Nx × Fin Ny → ℝ}
    (hne : ∀ p, 0 < neFace p) :
    let L0 := Matrix.toEuclideanCLM (𝕜 := ℝ) (negParallelLaplacianMatrix Nx Ny dy)
    let Lne := Matrix.toEuclideanCLM (𝕜 := ℝ) (negWeightedParallelLaplacianMatrix Nx Ny dy neFace)
    let LTe := Matrix.toEuclideanCLM (𝕜 := ℝ) (negTempParallelLaplacianMatrix Nx Ny dy Te)
    (∀ {xi : ℝ}, xi ≠ 0 → IsUnit (basicImplicitBlockOp 0 xi L0 Lne LTe)) ∧
      (∀ {xi : ℝ}, 0 < xi → ∀ lam : ℝ, IsUnit (basicImplicitBlockOp lam xi L0 Lne LTe)) ∧
      (∀ lam : ℝ, ¬ IsUnit (basicImplicitBlockOp lam 0 L0 Lne LTe)) := by
  intro L0 Lne LTe; have hL0 := isStrictlyPositive_toEuclideanCLM_of_posDef
    (posDef_negParallelLaplacianMatrix (Nx := Nx) (Ny := Ny) hdy)
  have hLne := isStrictlyPositive_toEuclideanCLM_of_posDef
    (posDef_negWeightedParallelLaplacianMatrix hdy hne)
  have hTe_eq : LTe = Te • L0 := by
    dsimp [LTe, L0]; rw [negTempParallelLaplacianMatrix_eq_smul, map_smul]
  exact ⟨fun hxi ↦ (isUnit_basicImplicitBlockOp_zero_lam hLne hxi).1,
    fun hxi lam ↦ hTe_eq ▸ (isUnit_basicImplicitBlockOp_pos_xi hL0 hLne hTe.le hxi lam).1,
    fun lam ↦ not_isUnit_basicImplicitBlockOp_zero_xi _ _ _ lam⟩
/-- Concrete 2D staggered-grid specialization of `isUnit_altImplicitBlockOp`. -/
theorem staggered_isUnit_altImplicitBlockOp {Nx Ny : ℕ} {dy Te xi : ℝ} (hdy : dy ≠ 0)
    (hTe : 0 < Te) (hxi : 0 ≤ xi) {neFace : Fin Nx × Fin Ny → ℝ} (hne : ∀ p, 0 < neFace p)
    (lam : ℝ) : IsUnit (altImplicitBlockOp lam xi
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (negParallelLaplacianMatrix Nx Ny dy))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (negWeightedParallelLaplacianMatrix Nx Ny dy neFace))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (negTempParallelLaplacianMatrix Nx Ny dy Te))) := by
  rw [negTempParallelLaplacianMatrix_eq_smul, map_smul]; exact (isUnit_altImplicitBlockOp
    (isStrictlyPositive_toEuclideanCLM_of_posDef
      (posDef_negParallelLaplacianMatrix (Nx := Nx) (Ny := Ny) hdy))
    (isStrictlyPositive_toEuclideanCLM_of_posDef
      (posDef_negWeightedParallelLaplacianMatrix hdy hne)) hTe.le hxi lam).1
/-- Staggered `Fin 1 × Fin 2` counterexample where `altImplicitPrintedBlockOp` fails at `ξ = 0`. -/
theorem not_isUnit_altImplicitPrinted_staggered_drift :
    let L0 := Matrix.toEuclideanCLM (𝕜 := ℝ) (negParallelLaplacianMatrix 1 2 1)
    let Lne := Matrix.toEuclideanCLM (𝕜 := ℝ) (negWeightedParallelLaplacianMatrix 1 2 1 fun _ ↦ 1)
    let LTe := Matrix.toEuclideanCLM (𝕜 := ℝ) (negTempParallelLaplacianMatrix 1 2 1 1)
    let lam := (Real.sqrt 5 - 1) / 2
    0 < lam ∧ IsStrictlyPositive L0 ∧ IsStrictlyPositive Lne ∧ IsStrictlyPositive LTe ∧
      (∃ u : WithLp 2 (EuclideanSpace ℝ (Fin 1 × Fin 2) × EuclideanSpace ℝ (Fin 1 × Fin 2)),
        u ≠ 0 ∧ altImplicitPrintedBlockOp lam 0 L0 Lne LTe u = 0) ∧
      ¬ IsUnit (altImplicitPrintedBlockOp lam 0 L0 Lne LTe) := by
  intro L0 Lne LTe lam; have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h15 : 1 < Real.sqrt 5 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hL0 := isStrictlyPositive_toEuclideanCLM_of_posDef
    (posDef_negParallelLaplacianMatrix (Nx := 1) (Ny := 2) one_ne_zero)
  have hLne : Lne = L0 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ))
    (Matrix.ext_of_mulVec_single fun _ ↦ by
      rw [negWeightedParallelLaplacianMatrix_mulVec, negParallelLaplacianMatrix_mulVec]; simp)
  have hLTe : LTe = L0 := by dsimp [LTe, L0]; rw [negTempParallelLaplacianMatrix_eq_smul, one_smul]
  let φv : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 2 else -1 - Real.sqrt 5
  let φ : EuclideanSpace ℝ (Fin 1 × Fin 2) := WithLp.toLp 2 φv
  have hmul : negParallelLaplacianMatrix 1 2 1 *ᵥ φv = ((3 + Real.sqrt 5) / 2) • φv := by
    ext ⟨i, j⟩; fin_cases i; fin_cases j <;>
      (rw [negParallelLaplacianMatrix_mulVec, Pi.neg_apply, staggeredDivY_extendZeroBottomFlux]
       simp [staggeredActiveGradY_apply, φv]; nlinarith)
  have hL0φ : L0 φ = ((3 + Real.sqrt 5) / 2) • φ := by dsimp [L0, φ]; rw [hmul]; rfl
  have hmu : lam ^ 2 * ((3 + Real.sqrt 5) / 2) = 1 := by dsimp [lam]; nlinarith
  let u : WithLp 2 (EuclideanSpace ℝ (Fin 1 × Fin 2) × EuclideanSpace ℝ (Fin 1 × Fin 2)) :=
    WithLp.toLp 2 (φ, -φ)
  have hu0 : u ≠ 0 := fun h0 ↦ by
    simpa [u, φ, φv] using congrFun (congrArg WithLp.ofLp (congrArg WithLp.fst h0)) (0, 0)
  have hker : altImplicitPrintedBlockOp lam 0 L0 Lne LTe u = 0 := by
    rw [hLne, hLTe]; refine WithLp.ofLp_injective 2 (Prod.ext ?_ (by simp [u]))
    simp only [altImplicitPrintedBlockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, u, smul_apply,
      hL0φ, smul_smul, hmu, one_smul, add_neg_cancel]; rfl
  exact ⟨by dsimp [lam]; linarith, hL0, hLne.symm ▸ hL0, hLTe.symm ▸ hL0, ⟨u, hu0, hker⟩,
    fun hu ↦ hu0 (injective_of_isUnit_clm hu (hker.trans (map_zero _).symm))⟩
/-- Non-conservative parallel velocity-divergence update with explicit charge-relaxation source. -/
noncomputable def alvarezVelocityDivStep (dt εMe lam divUt divP neNext ni : ℝ) : ℝ :=
  divUt - (dt / εMe) * (divP - lam⁻¹ ^ 2 * (neNext - ni))
/-- Algebraic decomposition of `alvarezVelocityDivStep` isolating the rate `(λ² ε_{M,e})⁻¹ > 0`. -/
theorem alvarezVelocityDivStep_eq_relaxation {dt εMe lam : ℝ} (hε : 0 < εMe) (hlam : lam ≠ 0)
    (divUt divP neNext ni : ℝ) : alvarezVelocityDivStep dt εMe lam divUt divP neNext ni =
      divUt - (dt / εMe) * divP + dt * (lam ^ 2 * εMe)⁻¹ * (neNext - ni) ∧ 0 < (lam ^ 2 * εMe)⁻¹ :=
  ⟨by simp only [alvarezVelocityDivStep]; field_simp; ring,
   inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hlam) hε)⟩
/-- Two-dimensional perpendicular divergence `∇_⊥ · F` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def perpDiv (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, lineDeriv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)
private lemma perpMobilityMatrix_mulVec_apply {dt εΩe : ℝ} (hε : εΩe ≠ 0) (v : Fin 2 → ℝ) :
    (perpMobilityMatrix dt εΩe *ᵥ v) 0 = (εΩe ^ 2 * v 0 + dt * εΩe * v 1) / (εΩe ^ 2 + dt ^ 2) ∧
      (perpMobilityMatrix dt εΩe *ᵥ v) 1 =
        (-(dt * εΩe) * v 0 + εΩe ^ 2 * v 1) / (εΩe ^ 2 + dt ^ 2) := by
  let rhs3 : Fin 3 → ℝ := ![v 0, 0, v 1]; set q : Fin 3 → ℝ := electronMobilityMatrix dt εΩe *ᵥ rhs3
  have hproj := perpComp_electronMobilityMatrix_mulVec dt εΩe rhs3
  rw [show perpComp rhs3 = v by ext i; fin_cases i <;> simp [rhs3]] at hproj
  have hstep := (electron_momentum_step_iff hε q rhs3).mpr rfl
  have h0 : q 0 - dt / εΩe * q 2 = v 0 := by
    simpa [cross_apply, rhs3, sub_eq_add_neg, mul_neg] using congrFun hstep 0
  have h2 : q 2 + dt / εΩe * q 0 = v 1 := by simpa [cross_apply, rhs3] using congrFun hstep 2
  have h0' : εΩe * q 0 - dt * q 2 = εΩe * v 0 := by field_simp at h0; linarith
  have h2' : εΩe * q 2 + dt * q 0 = εΩe * v 1 := by field_simp at h2; linarith
  have hd := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hε) (sq_nonneg dt)).ne'
  exact ⟨by rw [← hproj, perpComp_zero, eq_div_iff hd]
            linarith [congrArg (εΩe * ·) h0', congrArg (dt * ·) h2'],
         by rw [← hproj, perpComp_one, eq_div_iff hd]
            linarith [congrArg (dt * ·) h0', congrArg (εΩe * ·) h2']⟩
/-- Nonzero skew-symmetric Hall entries of `perpMobilityMatrix dt εΩe` for `dt, ε_{Ω,e} ≠ 0`. -/
theorem perpMobilityMatrix_offDiag_ne_zero {dt εΩe : ℝ} (hdt : dt ≠ 0) (hε : εΩe ≠ 0) :
    perpMobilityMatrix dt εΩe 0 1 = (dt * εΩe) / (εΩe ^ 2 + dt ^ 2) ∧
      perpMobilityMatrix dt εΩe 1 0 = -(dt * εΩe) / (εΩe ^ 2 + dt ^ 2) ∧
      perpMobilityMatrix dt εΩe 0 1 ≠ 0 ∧
      ∀ c : ℝ, perpMobilityMatrix dt εΩe ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hoff : (dt * εΩe) / (εΩe ^ 2 + dt ^ 2) ≠ 0 := div_ne_zero (mul_ne_zero hdt hε)
    (add_pos (sq_pos_of_ne_zero hε) (sq_pos_of_ne_zero hdt)).ne'
  have h01 : perpMobilityMatrix dt εΩe 0 1 = (dt * εΩe) / (εΩe ^ 2 + dt ^ 2) := by
    simpa [Matrix.mulVec_single_one] using
      (perpMobilityMatrix_mulVec_apply (dt := dt) hε (Pi.single 1 1)).1
  have h10 : perpMobilityMatrix dt εΩe 1 0 = -(dt * εΩe) / (εΩe ^ 2 + dt ^ 2) := by
    simpa [Matrix.mulVec_single_one, neg_div] using
      (perpMobilityMatrix_mulVec_apply (dt := dt) hε (Pi.single 0 1)).2
  exact ⟨h01, h10, h01 ▸ hoff, fun c hc ↦ hoff (by simpa [h01] using congrFun (congrFun hc 0) 1)⟩
/-- Nonzero Hall off-diagonal mobility prevents reducing `∇_⊥ · (n_e A_e^⊥ ∇φ)` to scalar
Laplacians on `EuclideanSpace ℝ (Fin 2)`. -/
theorem perpDiv_mobility_grad_ne_smul_laplacian {dt εΩe : ℝ} (hdt : 0 < dt) (hε : 0 < εΩe) :
    let ne : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.exp (q 1)
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(EuclideanSpace.proj (0 : Fin 2))
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (perpMobilityMatrix dt εΩe)
    (∀ q, 0 < ne q) ∧ Laplacian.laplacian φ = 0 ∧ perpDiv (fun q ↦ ne q • gradient φ q) = 0 ∧
      perpDiv (fun q ↦ ne q • A (gradient φ q)) 0 = -(dt * εΩe) / (εΩe ^ 2 + dt ^ 2) ∧
      ∀ c₁ c₂ : ℝ, perpDiv (fun q ↦ ne q • A (gradient φ q)) ≠
        c₁ • Laplacian.laplacian φ + c₂ • perpDiv (fun q ↦ ne q • gradient φ q) := by
  intro ne φ A; let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hgrad : gradient φ = fun _ ↦ e0 := gradient_eq fun q ↦ hasGradientAt_iff_hasFDerivAt.mpr
    <| (show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0 = L by
      ext w; simp [e0, L, PiLp.inner_apply]) ▸ L.hasFDerivAt
  have hlap : Laplacian.laplacian φ = 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    ext q; simp [iteratedFDeriv_two_apply, show fderiv ℝ φ = fun _ ↦ L from funext fun _ ↦ L.fderiv]
  have hdiv0 : perpDiv (fun q ↦ ne q • gradient φ q) = 0 := by
    ext q; simp [perpDiv, hgrad, Fin.sum_univ_two, lineDeriv, ne, e0]
  have hAe0 : A e0 = WithLp.toLp 2 (perpMobilityMatrix dt εΩe *ᵥ Pi.single 0 1) := by
    have he0 : e0 = WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) := by ext i; fin_cases i <;> simp [e0]
    dsimp [A]; rw [he0]; exact Matrix.toEuclideanCLM_toLp _ _
  have hm := perpMobilityMatrix_mulVec_apply (dt := dt) hε.ne' (Pi.single 0 1)
  have h0 : (A e0) 0 = εΩe ^ 2 / (εΩe ^ 2 + dt ^ 2) := by rw [hAe0]; simpa using hm.1
  have h1 : (A e0) 1 = -(dt * εΩe) / (εΩe ^ 2 + dt ^ 2) := by rw [hAe0]; simpa [neg_div] using hm.2
  have hdivA : perpDiv (fun q ↦ ne q • A (gradient φ q)) 0 = -(dt * εΩe) / (εΩe ^ 2 + dt ^ 2) := by
    simp [perpDiv, hgrad, Fin.sum_univ_two, lineDeriv, ne, h0, h1]
  refine ⟨fun q ↦ Real.exp_pos (q 1), hlap, hdiv0, hdivA, fun c₁ c₂ hEq ↦ ?_⟩
  have hval := congrFun hEq 0; rw [hdivA, hlap, hdiv0] at hval
  simp only [Pi.add_apply, Pi.zero_apply, smul_zero, add_zero] at hval
  exact (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hdt.ne' hε.ne')) (by positivity)) hval

/-! ### 3. Discrete Implicit Linear System, Solver Residuals, and Limit Estimates -/
section SolverResiduals
variable {Nx Ny : ℕ}
/-- Active-edge Boltzmann flux `Q_{i, j+1/2}^{k+1} = T_e ∇_∥^h n_e^{k+1} - n_e^k ∇_∥^h φ^{k+1}`. -/
noncomputable def boltzmannEdgeResidual (dy Te : ℝ)
    (neFace neNext φNext : Fin Nx × Fin Ny → ℝ) (p : Fin Nx × Fin Ny) : ℝ :=
  Te * staggeredActiveGradY dy neNext p - neFace p * staggeredActiveGradY dy φNext p
@[simp] theorem boltzmannEdgeResidual_apply (dy Te : ℝ)
    (neFace neNext φNext : Fin Nx × Fin Ny → ℝ) (p : Fin Nx × Fin Ny) :
    boltzmannEdgeResidual dy Te neFace neNext φNext p =
      Te * staggeredActiveGradY dy neNext p - neFace p * staggeredActiveGradY dy φNext p := by rfl
/-- Full parallel edge Boltzmann flux field on `Fin Nx × Fin (Ny + 1)` with `Q_{i, 1/2} = 0`. -/
noncomputable abbrev boltzmannFullEdgeFlux (dy Te : ℝ)
    (neFace neNext φNext : Fin Nx × Fin Ny → ℝ) : Fin Nx × Fin (Ny + 1) → ℝ :=
  extendZeroBottomFlux (boltzmannEdgeResidual dy Te neFace neNext φNext)
/-- Algebraic bridge `∇_∥^h · Q^{k+1} = (-Δ_{∥, n_e^k}^h) φ^{k+1} - (-Δ_{∥, T_e}^h) n_e^{k+1}`. -/
theorem staggeredDivY_boltzmannEdgeResidual_eq (dy Te : ℝ)
    (neFace neNext φNext : Fin Nx × Fin Ny → ℝ) :
    staggeredDivY dy (boltzmannFullEdgeFlux dy Te neFace neNext φNext) =
      negWeightedParallelLaplacianMatrix Nx Ny dy neFace *ᵥ φNext -
        negTempParallelLaplacianMatrix Nx Ny dy Te *ᵥ neNext := by
  ext ⟨i, j⟩; rw [Pi.sub_apply, negWeightedParallelLaplacianMatrix_mulVec,
    negTempParallelLaplacianMatrix_eq_smul, Matrix.smul_mulVec, negParallelLaplacianMatrix_mulVec]
  simp only [boltzmannFullEdgeFlux, staggeredDivY_extendZeroBottomFlux,
    boltzmannEdgeResidual_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
/-- Discrete Poisson solver-residual relation `λ^m L_0 φ^{k+1} + n_e^{k+1} = n_i^{k+1} + R_φ^h`. -/
def DiscretePoissonResidualEq (lam : ℝ) (k_pow : ℕ)
    (L0 : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ)
    (φNext neNext niNext Rφ : Fin Nx × Fin Ny → ℝ) : Prop :=
  lam ^ k_pow • (L0 *ᵥ φNext) + neNext = niNext + Rφ
/-- Pointwise quasi-neutral charge-density identity `neNext - niNext = Rφ` at `λ = 0`. -/
theorem quasineutral_charge_density_eq_residual {k_pow : ℕ} (hk : k_pow ≠ 0)
    {L0 : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ}
    {φNext neNext niNext Rφ : Fin Nx × Fin Ny → ℝ}
    (hres : DiscretePoissonResidualEq 0 k_pow L0 φNext neNext niNext Rφ) : neNext - niNext = Rφ :=
  sub_eq_of_eq_add' (by rwa [DiscretePoissonResidualEq, zero_pow hk, zero_smul, zero_add] at hres)
/-- Norm identity `‖neNext - niNext‖ = ‖Rφ‖` in the quasi-neutral limit `λ = 0`. -/
theorem norm_quasineutral_charge_density_eq_norm_residual {k_pow : ℕ} (hk : k_pow ≠ 0)
    {L0 : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ}
    {φNext neNext niNext Rφ : Fin Nx × Fin Ny → ℝ}
    (hres : DiscretePoissonResidualEq 0 k_pow L0 φNext neNext niNext Rφ) :
    ‖neNext - niNext‖ = ‖Rφ‖ := congrArg norm (quasineutral_charge_density_eq_residual hk hres)
/-- Exact finite-`ξ` telescoping identity under `∇_∥^h · Q = ξ (n_e^{k+1} - ñ_e^k) + R_{n_e}^h`. -/
theorem boltzmann_flux_telescoping {dy xi : ℝ} (hdy : dy ≠ 0) {Q : Fin Nx × Fin (Ny + 1) → ℝ}
    (hQ0 : ∀ i, Q (i, 0) = 0) {neNext neTilde Rne : Fin Nx × Fin Ny → ℝ}
    (hdiv : ∀ p, staggeredDivY dy Q p = xi * (neNext p - neTilde p) + Rne p) (i : Fin Nx)
    (J : Fin Ny) : Q (i, J.succ) =
      xi * dy * (∑ j ∈ Finset.univ.filter (· ≤ J), (neNext (i, j) - neTilde (i, j))) +
      dy * (∑ j ∈ Finset.univ.filter (· ≤ J), Rne (i, j)) := by
  rw [eq_dy_mul_sum_staggeredDivY_of_zero_bottom hdy hQ0 i J,
    Finset.sum_congr rfl fun j _ ↦ hdiv (i, j), Finset.sum_add_distrib, ← Finset.mul_sum]; ring
/-- Exact finite-`ξ` telescoping under `∇_∥^h · Q = ξ (ñ_e^k - n_e^{k+1}) + R_{n_e}^h`. -/
theorem boltzmann_flux_telescoping_printed {dy xi : ℝ} (hdy : dy ≠ 0)
    {Q : Fin Nx × Fin (Ny + 1) → ℝ} (hQ0 : ∀ i, Q (i, 0) = 0)
    {neNext neTilde Rne : Fin Nx × Fin Ny → ℝ}
    (hdiv : ∀ p, staggeredDivY dy Q p = xi * (neTilde p - neNext p) + Rne p) (i : Fin Nx)
    (J : Fin Ny) : Q (i, J.succ) =
      xi * dy * (∑ j ∈ Finset.univ.filter (· ≤ J), (neTilde (i, j) - neNext (i, j))) +
      dy * (∑ j ∈ Finset.univ.filter (· ≤ J), Rne (i, j)) :=
  boltzmann_flux_telescoping hdy hQ0 hdiv i J
private lemma norm_edge_le_of_div_linear [NeZero Nx] [NeZero Ny] {dy xi : ℝ} (hdy : 0 < dy)
    (hxi : 0 ≤ xi) {Q Δn Rne : Fin Nx × Fin Ny → ℝ}
    (hdiv : ∀ p, staggeredDivY dy (extendZeroBottomFlux Q) p = xi * Δn p + Rne p) :
    ‖Q‖ ≤ xi * ((Ny : ℝ) * dy) * ‖Δn‖ + (Ny : ℝ) * dy * ‖Rne‖ := by
  have h1 := norm_le_ny_mul_dy_mul_norm_staggeredDivY hdy Q
  rw [show staggeredDivY dy (extendZeroBottomFlux Q) = xi • Δn + Rne from funext hdiv] at h1
  have h2 : ‖xi • Δn + Rne‖ ≤ xi * ‖Δn‖ + ‖Rne‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hxi])
  nlinarith [mul_nonneg (Nat.cast_nonneg Ny) hdy.le]
/-- Finite-`ξ` `ℓ^∞` Boltzmann bound under `∇_∥^h · Q = ξ (n_e^{k+1} - ñ_e^k) + R_{n_e}^h`. -/
theorem norm_boltzmannEdgeResidual_le_of_div_eq [NeZero Nx] [NeZero Ny] {dy xi : ℝ}
    (hdy : 0 < dy) (hxi : 0 ≤ xi) (Te : ℝ) (neFace neNext φNext neTilde Rne : Fin Nx × Fin Ny → ℝ)
    (hdiv : ∀ p, staggeredDivY dy (boltzmannFullEdgeFlux dy Te neFace neNext φNext) p =
      xi * (neNext p - neTilde p) + Rne p) : ‖boltzmannEdgeResidual dy Te neFace neNext φNext‖ ≤
      xi * ((Ny : ℝ) * dy) * ‖neNext - neTilde‖ + (Ny : ℝ) * dy * ‖Rne‖ :=
  norm_edge_le_of_div_linear (Δn := neNext - neTilde) hdy hxi hdiv
/-- Finite-`ξ` `ℓ^∞` Boltzmann bound under `∇_∥^h · Q = ξ (ñ_e^k - n_e^{k+1}) + R_{n_e}^h`. -/
theorem norm_boltzmannEdgeResidual_le_of_div_eq_printed [NeZero Nx] [NeZero Ny] {dy xi : ℝ}
    (hdy : 0 < dy) (hxi : 0 ≤ xi) (Te : ℝ) (neFace neNext φNext neTilde Rne : Fin Nx × Fin Ny → ℝ)
    (hdiv : ∀ p, staggeredDivY dy (boltzmannFullEdgeFlux dy Te neFace neNext φNext) p =
      xi * (neTilde p - neNext p) + Rne p) : ‖boltzmannEdgeResidual dy Te neFace neNext φNext‖ ≤
      xi * ((Ny : ℝ) * dy) * ‖neNext - neTilde‖ + (Ny : ℝ) * dy * ‖Rne‖ :=
  norm_sub_rev neTilde neNext ▸ norm_edge_le_of_div_linear (Δn := neTilde - neNext) hdy hxi hdiv
/-- Drift-limit (`ξ = 0`) `ℓ^∞` bound controlling `boltzmannEdgeResidual` by `Ny * dy * ‖Rne‖`. -/
theorem norm_boltzmannEdgeResidual_le_drift [NeZero Nx] [NeZero Ny] {dy : ℝ} (hdy : 0 < dy)
    (Te : ℝ) (neFace neNext φNext Rne : Fin Nx × Fin Ny → ℝ)
    (hdiv : staggeredDivY dy (boltzmannFullEdgeFlux dy Te neFace neNext φNext) = Rne) :
    ‖boltzmannEdgeResidual dy Te neFace neNext φNext‖ ≤ (Ny : ℝ) * dy * ‖Rne‖ := by
  simpa [hdiv] using norm_le_ny_mul_dy_mul_norm_staggeredDivY hdy
    (boltzmannEdgeResidual dy Te neFace neNext φNext)
/-- Convergence of the finite-`ε_{M,e}` Boltzmann upper bound as `ε_{M,e} → 0`. -/
theorem tendsto_boltzmann_upper_bound_drift (dy dt : ℝ) (neNext neTilde Rne : Fin Nx × Fin Ny → ℝ) :
    Tendsto (fun εMe : ℝ ↦ |xiParam εMe dt| * ((Ny : ℝ) * dy) * ‖neNext - neTilde‖ +
        (Ny : ℝ) * dy * ‖Rne‖) (nhds 0) (nhds ((Ny : ℝ) * dy * ‖Rne‖)) := by
  simpa [xiParam] using ((((tendsto_id (x := nhds (0 : ℝ))).div_const (dt ^ 2)).abs.mul_const
    ((Ny : ℝ) * dy)).mul_const ‖neNext - neTilde‖).add_const ((Ny : ℝ) * dy * ‖Rne‖)
/-- Improved `C * dy * ‖Rne‖` Boltzmann residual bound under `C`-bounded cumulative partial sums. -/
theorem norm_boltzmannEdgeResidual_le_of_partialSum_le [NeZero Nx] [NeZero Ny] {dy C : ℝ}
    (hdy : 0 < dy) (hC : 0 ≤ C) (Te : ℝ) (neFace neNext φNext Rne : Fin Nx × Fin Ny → ℝ)
    (hdiv : staggeredDivY dy (boltzmannFullEdgeFlux dy Te neFace neNext φNext) = Rne)
    (hsum : ∀ (i : Fin Nx) (J : Fin Ny),
      |∑ j ∈ Finset.univ.filter (fun j : Fin Ny ↦ j ≤ J), Rne (i, j)| ≤ C * |Rne (i, J)|) :
    ‖boltzmannEdgeResidual dy Te neFace neNext φNext‖ ≤ C * dy * ‖Rne‖ := by
  have h := norm_le_mul_dy_norm_of_partialSum_le hdy hC
    (Q := boltzmannEdgeResidual dy Te neFace neNext φNext) (by rwa [hdiv]); rwa [hdiv] at h
/-- Parallel momentum reconstruction `(n_e u_e)_∥^{k+1} = (ñ_e u_e)_∥^k - (Δt / ε_{M,e}) Q`. -/
noncomputable def implicitParallelMomentumNext {ι : Type*} (dt εMe : ℝ)
    (momTilde Q : ι → ℝ) : ι → ℝ := momTilde - (dt / εMe) • Q
@[simp] theorem implicitParallelMomentumNext_apply {ι : Type*} (dt εMe : ℝ) (momTilde Q : ι → ℝ)
    (i : ι) : implicitParallelMomentumNext dt εMe momTilde Q i = momTilde i - (dt / εMe) * Q i := by
  rfl
/-- Exact `ε_{M,e}⁻¹` amplification identity for the parallel momentum update rate. -/
theorem norm_implicitParallelMomentum_rate_eq {ι : Type*} [Fintype ι] {dt εMe : ℝ}
    (hdt : 0 < dt) (hε : 0 < εMe) (momTilde Q : ι → ℝ) :
    ‖(1 / dt) • (implicitParallelMomentumNext dt εMe momTilde Q - momTilde)‖ = (1 / εMe) * ‖Q‖ := by
  have h : (1 / dt) • (implicitParallelMomentumNext dt εMe momTilde Q - momTilde) =
      -((1 / εMe) • Q) := by ext i; simp [implicitParallelMomentumNext]; field_simp
  rw [h, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
/-- Drift-limit parallel momentum residual amplification bound `((Ny * dy / εMe) * ‖Rne‖)`. -/
theorem norm_implicitParallelMomentum_rate_le_drift [NeZero Nx] [NeZero Ny] {dt dy εMe : ℝ}
    (hdt : 0 < dt) (hdy : 0 < dy) (hε : 0 < εMe) (Te : ℝ)
    (momTilde neFace neNext φNext Rne : Fin Nx × Fin Ny → ℝ)
    (hdiv : staggeredDivY dy (boltzmannFullEdgeFlux dy Te neFace neNext φNext) = Rne) :
    ‖(1 / dt) • (implicitParallelMomentumNext dt εMe momTilde
        (boltzmannEdgeResidual dy Te neFace neNext φNext) - momTilde)‖ ≤
      ((Ny : ℝ) * dy / εMe) * ‖Rne‖ := by
  rw [norm_implicitParallelMomentum_rate_eq hdt hε]
  have hb := norm_boltzmannEdgeResidual_le_drift hdy Te neFace neNext φNext Rne hdiv
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 / εMe by positivity),
    show (1 / εMe) * ((Ny : ℝ) * dy * ‖Rne‖) = ((Ny : ℝ) * dy / εMe) * ‖Rne‖ by ring]
/-- Realizability of any uniform cell residual `r` on every staggered mesh (`dy, Te ≠ 0`). -/
theorem exists_neNext_boltzmannEdgeResidual_const_div {dy Te : ℝ}
    (hdy : dy ≠ 0) (hTe : Te ≠ 0) (neFace φNext : Fin Nx × Fin Ny → ℝ) (r : ℝ) :
    ∃ neNext : Fin Nx × Fin Ny → ℝ,
      staggeredDivY dy (boltzmannFullEdgeFlux dy Te neFace neNext φNext) = fun _ ↦ r := by
  have hinj : Function.Injective (Matrix.mulVecLin (staggeredGradMatrix Nx Ny dy)) :=
    staggeredGradMatrix_mulVec_injective hdy
  obtain ⟨neNext, hne⟩ := (LinearMap.injective_iff_surjective.mp hinj) fun p ↦
    Te⁻¹ * (neFace p * staggeredActiveGradY dy φNext p + ((p.2.1 + 1 : ℝ) * dy) * r)
  have hQ : boltzmannEdgeResidual dy Te neFace neNext φNext =
      fun p ↦ ((p.2.1 + 1 : ℝ) * dy) * r := by
    ext p; have hp := congrFun hne p; rw [Matrix.mulVecLin_apply, staggeredGradMatrix_mulVec] at hp
    simp only [boltzmannEdgeResidual_apply, hp]; field_simp; ring
  exact ⟨neNext, by rw [boltzmannFullEdgeFlux, hQ]
                    exact staggeredDivY_extendZeroBottomFlux_linearProfile hdy r⟩
/-- Exact parallel momentum update-rate norm `((Ny * dy / εMe) * |r|)` on uniform residual `r`. -/
theorem norm_implicitParallelMomentum_rate_eq_of_const_residual [NeZero Nx] [NeZero Ny]
    {dt dy εMe : ℝ} (hdt : 0 < dt) (hdy : 0 < dy) (hε : 0 < εMe) (r : ℝ)
    (momTilde : Fin Nx × Fin Ny → ℝ) {Q : Fin Nx × Fin Ny → ℝ}
    (hdiv : staggeredDivY dy (extendZeroBottomFlux Q) = fun _ ↦ r) :
    ‖(1 / dt) • (implicitParallelMomentumNext dt εMe momTilde Q - momTilde)‖ =
      ((Ny : ℝ) * dy / εMe) * |r| := by
  rw [norm_implicitParallelMomentum_rate_eq hdt hε,
    (norm_eq_ny_mul_dy_mul_norm_of_const_residual hdy r hdiv).1]; ring
/-- Divergence to `+∞` of the parallel momentum update-rate norm as `ε_{M,e} → 0⁺` (`r ≠ 0`). -/
theorem tendsto_implicitParallelMomentum_rate_atTop [NeZero Nx] [NeZero Ny] {dt dy r : ℝ}
    (hdt : 0 < dt) (hdy : 0 < dy) (hr : r ≠ 0) (momTilde : Fin Nx × Fin Ny → ℝ)
    {Q : Fin Nx × Fin Ny → ℝ} (hdiv : staggeredDivY dy (extendZeroBottomFlux Q) = fun _ ↦ r) :
    Tendsto (fun εMe : ℝ ↦
      ‖(1 / dt) • (implicitParallelMomentumNext dt εMe momTilde Q - momTilde)‖) (𝓝[>] 0) atTop := by
  have hc : 0 < (Ny : ℝ) * dy * |r| :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos Ny)) hdy) (abs_pos.mpr hr)
  refine (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with εMe hε
  rw [norm_implicitParallelMomentum_rate_eq_of_const_residual hdt hdy hε r momTilde hdiv]; ring
end SolverResiduals

attribute [nolint defsWithUnderscore]
  xiParam basicImplicitBlockOp basicImplicitPrintedBlockOp altImplicitBlockOp
  altImplicitPrintedBlockOp alvarezVelocityDivStep perpDiv boltzmannEdgeResidual
  DiscretePoissonResidualEq boltzmannFullEdgeFlux implicitParallelMomentumNext
end Papers.arxiv_2502_19436
