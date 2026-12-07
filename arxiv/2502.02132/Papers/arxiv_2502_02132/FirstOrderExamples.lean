module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Boris Shigida, "How
   Memory in Optimization Algorithms Implicitly Modifies the Loss", arXiv:2502.02132 (v3),
   https://arxiv.org/abs/2502.02132v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02132.AdaptiveExamples
public import Papers.arxiv_2502_02132.GlobalErrorBound
public import Papers.arxiv_2502_02132.ModifiedEquationsAndMiniBatch
public import Papers.arxiv_2502_02132.MomentumVariables

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Examples 1.1–1.4, Memoryless Approximations, and Correction Terms

Formalization of Examples 1.1 and 1.2 (`ex:heavy-ball`, `ex:nesterov`), the Section 2 modified
loss identity (`eq:hb-mod-loss`), the Section D asymptotic correction terms, and Appendix I
Lemma I.1 (`heavyBall_global_error_bound`, together with its Nesterov counterpart
`nesterov_global_error_bound`) of Cattaneo and Shigida (`arXiv:2502.02132v3`) under standard
Lean axioms. Examples 1.3 and 1.4 (`ex:adamw`, `ex:nadamw`, `smoothedL1Norm`, Lemma I.2, and
Appendix K) are formalized in `Papers/arxiv_2502_02132/AdaptiveExamples.lean` and re-exported
here.

## Main declarations

- Heavy-ball GD (`ex:heavy-ball`, `eq:hb-mod-loss`, Lemma I.1): `heavyBallF_constHistory`,
  `lagPartial_heavyBallF`, `correctionTerm_heavyBallF`, `heavyBall_tendsto_correctionTerm`,
  `heavyBallModifiedLoss`, `heavyBallModifiedLoss_def`, `heavyBallModifiedLoss_eq`,
  `heavyBall_hasMomentumVarForm`, `heavyBall_isMemoryDecaying`, `heavyBall_memorylessIter_succ`,
  `heavyBall_global_error_bound`.
- Nesterov AGD (`ex:nesterov`): `nesterovF`, `nesterovF_def`, `nesterovF_apply`,
  `nesterovF_constHistory`, `lagPartial_nesterovF`, `correctionTerm_nesterovF`,
  `nesterov_tendsto_correctionTerm`, `nesterov_hasMomentumVarForm`, `nesterov_isMemoryDecaying`,
  `nesterov_memorylessIter_succ`, `nesterov_global_error_bound`.

## Source correspondence

- `momentum.tex:467-488`: Examples 1.1 (`heavyBallF`) and 1.2 (`nesterovF`).
- `momentum.tex:618-621`: `heavyBallModifiedLoss`,
  `heavyBallModifiedLoss_eq`.
- `momentum.tex:908-916`: Section D asymptotic correction terms
  (`heavyBall_tendsto_correctionTerm`, `nesterov_tendsto_correctionTerm`).
- `momentum.tex:1105-1129`: Lemma I.1 (`heavyBallF_constHistory`, `lagPartial_heavyBallF`,
  `correctionTerm_heavyBallF`, `heavyBall_global_error_bound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02132

open Filter Set Topology

/-! ### Shared linear-momentum helper family (`a ∑ β^k ∇ L(u_k) + c ∇ L(u_0)`) -/

section LinearMomentum

variable {d : ℕ}

private noncomputable def linMomF (L : (Fin d → ℝ) → ℝ) (β a c : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) : Fin d → ℝ :=
  a • (∑ k : Fin (n + 1), β ^ k.1 • coordGrad L (u k)) + c • coordGrad L (u 0)

private theorem heavyBallF_eq_linMomF (L : (Fin d → ℝ) → ℝ) (β : ℝ) :
    heavyBallF L β = linMomF L β 1 0 := by
  ext n u r
  simp [heavyBallF_apply, linMomF, Finset.sum_apply, coordGrad_apply]

private theorem linMomF_constHistory (L : (Fin d → ℝ) → ℝ) {β a c : ℝ}
    (hβ : β ≠ 1) (hac : a + c * (1 - β) = 1) (n : ℕ) (θ : Fin d → ℝ) :
    linMomF L β a c n (constHistory n θ) =
      ((1 - a * β ^ (n + 1)) / (1 - β)) • coordGrad L θ := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  ext r
  simp only [linMomF, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, constHistory_apply,
    smul_eq_mul, coordGrad_apply]
  rw [← Finset.sum_mul, geom_sum_fin_eq hβ n]
  have halg : a * ((1 - β ^ (n + 1)) / (1 - β)) + c = (1 - a * β ^ (n + 1)) / (1 - β) := by
    field_simp [h1β]
    linear_combination hac
  calc a * ((1 - β ^ (n + 1)) / (1 - β) * coordPartial L θ r) + c * coordPartial L θ r
      = (a * ((1 - β ^ (n + 1)) / (1 - β)) + c) * coordPartial L θ r := by ring
    _ = (1 - a * β ^ (n + 1)) / (1 - β) * coordPartial L θ r := by rw [halg]

private theorem lagPartial_linMomF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) (β a c : ℝ)
    {n : ℕ} {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (r : Fin d) (k : Fin (n + 1)) (i : Fin d) :
    lagPartial (linMomF L β a c n) u r k i =
      (a * β ^ k.1 + (if k = 0 then c else 0)) * coordHess L (u k) i r := by
  have hfn : (fun v : Fin (n + 1) → Fin d → ℝ ↦ linMomF L β a c n v r) =
      (fun v ↦ ∑ m : Fin (n + 1), a * β ^ m.1 * coordPartial L (v m) r) +
        (fun v ↦ c * coordPartial L (v 0) r) := by
    ext v
    simp only [linMomF, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      coordGrad_apply, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun m _ ↦ by ring)
  let Dm : Fin (n + 1) → (Fin (n + 1) → Fin d → ℝ) →L[ℝ] ℝ := fun m ↦
    ((ContinuousLinearMap.apply ℝ ℝ (coordBasis r)).comp (fderiv ℝ (fderiv ℝ L) (u m))).comp
      (ContinuousLinearMap.proj (R := ℝ) m)
  have hterm : ∀ m : Fin (n + 1), HasFDerivAt
      (fun v : Fin (n + 1) → Fin d → ℝ ↦ a * β ^ m.1 * coordPartial L (v m) r)
      ((a * β ^ m.1) • Dm m) u := fun m ↦ by
    have hm_mem : u m ∈ D := (mem_historyDomain_iff D n u).mp hu m
    exact ((hasFDerivAt_coordPartial hD hL hm_mem r).comp u
      (ContinuousLinearMap.proj (R := ℝ) m).hasFDerivAt).const_mul (a * β ^ m.1)
  have h0 : HasFDerivAt (fun v : Fin (n + 1) → Fin d → ℝ ↦ c * coordPartial L (v 0) r)
      (c • Dm 0) u := by
    have h0_mem : u 0 ∈ D := (mem_historyDomain_iff D n u).mp hu 0
    exact ((hasFDerivAt_coordPartial hD hL h0_mem r).comp u
      (ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt).const_mul c
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hterm m).add h0
  rw [lagPartial_def, hfn, hsum.fderiv]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  have hDm : ∀ m : Fin (n + 1),
      Dm m (lagBasis k i) = if m = k then coordHess L (u k) i r else 0 := fun m ↦ by
    by_cases hm : m = k
    · subst hm
      have hdiag : lagBasis m i m = coordBasis i := by rw [lagBasis_def, Pi.single_eq_same]
      simp only [Dm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.apply_apply, hdiag, ← coordHess_def, ite_true]
    · simp only [Dm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        show lagBasis k i m = 0 by rw [lagBasis_def, Pi.single_eq_of_ne hm],
        map_zero, ite_false, hm]
  have hmain : (∑ m : Fin (n + 1), a * β ^ m.1 * Dm m (lagBasis k i)) =
      a * β ^ k.1 * coordHess L (u k) i r := by
    rw [Finset.sum_eq_single k
        (fun m _ hm ↦ by rw [hDm m, ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k))),
      hDm k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [hmain]
  by_cases hk0 : k = 0
  · subst hk0
    rw [hDm 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    ring
  · rw [hDm 0, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hk0), mul_zero, add_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk0, add_zero]

private theorem sum_Icc_beta_sum_Ico_sub_pow (β p : ℝ) (n : ℕ) :
    (1 - β) ^ 3 * ∑ k ∈ Finset.Icc 1 n, β ^ k *
        ∑ s ∈ Finset.Ico (n - k) n, ((1 - p * β ^ (s + 1)) / (1 - β)) =
      β * (1 - (n + 1 : ℝ) * β ^ n + (n : ℝ) * β ^ (n + 1)) -
        p * β ^ (n + 1) * ((n : ℝ) * (1 - β) - β + β ^ (n + 1)) := by
  by_cases hβ : β = 1
  · subst hβ; simp
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have hinner : ∀ k ∈ Finset.Icc 1 n,
      (1 - β) * ∑ s ∈ Finset.Ico (n - k) n, (1 - p * β ^ (s + 1)) =
        (k : ℝ) * (1 - β) - p * (β ^ (n - k + 1) - β ^ (n + 1)) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsum1 : ∑ _s ∈ Finset.Ico (n - k) n, (1 : ℝ) = k := by
      simp [Nat.card_Ico, show n - (n - k) = k by omega]
    have htele : (1 - β) * ∑ s ∈ Finset.Ico (n - k) n, β ^ (s + 1) =
        β ^ (n - k + 1) - β ^ (n + 1) := by
      rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      have hterm : ∀ j : ℕ, (1 - β) * β ^ (n - k + j + 1) =
          β ^ (n - k + j + 1) - β ^ (n - k + (j + 1) + 1) := fun j ↦ by
        rw [show n - k + (j + 1) + 1 = (n - k + j + 1) + 1 by omega, pow_succ]; ring
      simp_rw [hterm]
      rw [Finset.sum_range_sub' (fun j ↦ β ^ (n - k + j + 1)), add_zero,
        show n - k + (n - (n - k)) + 1 = n + 1 by omega]
    simp only [Finset.sum_sub_distrib, hsum1, ← Finset.mul_sum, mul_sub]
    rw [mul_left_comm (1 - β) p, htele]; ring
  have hpow_sum : (1 - β) * ∑ k ∈ Finset.Icc 1 n, β ^ k * (β ^ (n - k + 1) - β ^ (n + 1)) =
      β ^ (n + 1) * ((n : ℝ) * (1 - β) - β + β ^ (n + 1)) := by
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        β ^ k * (β ^ (n - k + 1) - β ^ (n + 1)) = β ^ (n + 1) - β ^ (n + 1) * β ^ k := by
      intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [mul_sub, ← pow_add, show k + (n - k + 1) = n + 1 by omega, mul_comm (β ^ k)]
    have hIcc_geom : (1 - β) * ∑ k ∈ Finset.Icc 1 n, β ^ k = β - β ^ (n + 1) := by
      have hbij : ∑ k ∈ Finset.Icc 1 n, β ^ k = ∑ j ∈ Finset.range n, β ^ (j + 1) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
          (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun j hj ↦ by rw [Finset.mem_range] at hj; exact ⟨j + 1, by simp; omega, by omega⟩)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega)
      rw [hbij, show ∑ j ∈ Finset.range n, β ^ (j + 1) = β * ∑ j ∈ Finset.range n, β ^ j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ'],
        mul_left_comm, mul_comm (1 - β), geom_sum_mul_neg, pow_succ']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, show n + 1 - 1 = n by omega, ← Finset.mul_sum, mul_sub,
      mul_left_comm (1 - β) (β ^ (n + 1)), hIcc_geom]
    ring
  have hmain : (1 - β) ^ 2 * ∑ k ∈ Finset.Icc 1 n, β ^ k *
      ∑ s ∈ Finset.Ico (n - k) n, (1 - p * β ^ (s + 1)) =
      β * (1 - (n + 1 : ℝ) * β ^ n + (n : ℝ) * β ^ (n + 1)) -
        p * β ^ (n + 1) * ((n : ℝ) * (1 - β) - β + β ^ (n + 1)) := by
    have h1 : (1 - β) * ∑ k ∈ Finset.Icc 1 n, β ^ k *
        ∑ s ∈ Finset.Ico (n - k) n, (1 - p * β ^ (s + 1)) =
        (1 - β) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β ^ k -
          p * ∑ k ∈ Finset.Icc 1 n, β ^ k * (β ^ (n - k + 1) - β ^ (n + 1)) := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          (1 - β) * (β ^ k * ∑ s ∈ Finset.Ico (n - k) n, (1 - p * β ^ (s + 1))) =
            (1 - β) * ((k : ℝ) * β ^ k) - p * (β ^ k * (β ^ (n - k + 1) - β ^ (n + 1))) := by
        intro k hk
        rw [mul_left_comm (1 - β) (β ^ k), hinner k hk]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc (1 - β) ^ 2 * ∑ k ∈ Finset.Icc 1 n, β ^ k *
          ∑ s ∈ Finset.Ico (n - k) n, (1 - p * β ^ (s + 1))
        = (1 - β) * ((1 - β) * ∑ k ∈ Finset.Icc 1 n, β ^ k *
            ∑ s ∈ Finset.Ico (n - k) n, (1 - p * β ^ (s + 1))) := by ring
      _ = (1 - β) ^ 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β ^ k -
            p * ((1 - β) * ∑ k ∈ Finset.Icc 1 n, β ^ k * (β ^ (n - k + 1) - β ^ (n + 1))) := by
          rw [h1]; ring
      _ = β * (1 - (n + 1 : ℝ) * β ^ n + (n : ℝ) * β ^ (n + 1)) -
            p * β ^ (n + 1) * ((n : ℝ) * (1 - β) - β + β ^ (n + 1)) := by
          rw [sum_Icc_coe_mul_pow_eq β n, hpow_sum, pow_succ' β n, pow_succ' β (n + 1)]; ring
  have hdiv : (1 - β) ^ 3 * ∑ k ∈ Finset.Icc 1 n, β ^ k *
        ∑ s ∈ Finset.Ico (n - k) n, ((1 - p * β ^ (s + 1)) / (1 - β)) =
      (1 - β) ^ 2 * ∑ k ∈ Finset.Icc 1 n, β ^ k *
        ∑ s ∈ Finset.Ico (n - k) n, (1 - p * β ^ (s + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_div]
    field_simp [h1β]
  rw [hdiv, hmain]

private theorem correctionTerm_linMomF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β a c : ℝ} (hβ : β ≠ 1) (hac : a + c * (1 - β) = 1) (h : ℝ) (n : ℕ) (r : Fin d) :
    correctionTerm (linMomF L β a c) h n θ r =
      h * (a * (β * (1 - (n + 1 : ℝ) * β ^ n + (n : ℝ) * β ^ (n + 1)) -
          a * β ^ (n + 1) * ((n : ℝ) * (1 - β) - β + β ^ (n + 1))) / (2 * (1 - β) ^ 3)) *
        coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  rw [correctionTerm_apply]
  have hconst : constHistory n θ ∈ historyDomain D n :=
    (constHistory_mem_historyDomain_iff D n θ).mpr hθ
  have hdot : ∑ i : Fin d, coordHess L θ i r * coordPartial L θ i =
      (1 / 2 : ℝ) * coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r := by
    rw [coordPartial_norm_sq_coordGrad hD hL hθ r]; ring
  have hbij : ∀ (f : ℕ → ℝ), ∑ k : Fin n, f k.succ.1 = ∑ k ∈ Finset.Icc 1 n, f k := fun f ↦
    Finset.sum_bij (fun k _ ↦ k.1 + 1)
      (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.2⟩)
      (fun _ _ _ _ h' ↦ Fin.ext (Nat.succ.inj h'))
      (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _, by
        dsimp; have := Finset.mem_Icc.mp hm; omega⟩)
      (fun _ _ ↦ rfl)
  have hterm : ∀ k : Fin n, ∑ i : Fin d,
      lagPartial (linMomF L β a c n) (constHistory n θ) r k.succ i *
        ∑ s ∈ Finset.Ico (n - k.succ.1) n, linMomF L β a c s (constHistory s θ) i =
      (a * β ^ k.succ.1 * ∑ s ∈ Finset.Ico (n - k.succ.1) n, (1 - a * β ^ (s + 1)) / (1 - β)) *
        ((1 / 2 : ℝ) * coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r) := by
    intro k
    have hlag : ∀ i, lagPartial (linMomF L β a c n) (constHistory n θ) r k.succ i =
        a * β ^ k.succ.1 * coordHess L θ i r := fun i ↦ by
      rw [lagPartial_linMomF hD hL β a c hconst r k.succ i, constHistory_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero k), add_zero]
    have hinner : ∀ i, ∑ s ∈ Finset.Ico (n - k.succ.1) n, linMomF L β a c s (constHistory s θ) i =
        (∑ s ∈ Finset.Ico (n - k.succ.1) n, (1 - a * β ^ (s + 1)) / (1 - β)) *
          coordPartial L θ i := fun i ↦ by
      simp_rw [linMomF_constHistory L hβ hac, Pi.smul_apply, smul_eq_mul, coordGrad_apply,
        ← Finset.sum_mul]
    simp_rw [hlag, hinner]
    have hfactor : ∀ i : Fin d,
        (a * β ^ k.succ.1 * coordHess L θ i r) *
          ((∑ s ∈ Finset.Ico (n - k.succ.1) n, (1 - a * β ^ (s + 1)) / (1 - β)) *
            coordPartial L θ i) =
        (a * β ^ k.succ.1 * ∑ s ∈ Finset.Ico (n - k.succ.1) n,
          (1 - a * β ^ (s + 1)) / (1 - β)) * (coordHess L θ i r * coordPartial L θ i) :=
      fun i ↦ by ring
    simp_rw [hfactor, ← Finset.mul_sum, hdot]
  simp_rw [hterm, ← Finset.sum_mul]
  rw [hbij (fun k ↦ a * β ^ k * ∑ s ∈ Finset.Ico (n - k) n, (1 - a * β ^ (s + 1)) / (1 - β)),
    show (∑ k ∈ Finset.Icc 1 n,
        a * β ^ k * ∑ s ∈ Finset.Ico (n - k) n, (1 - a * β ^ (s + 1)) / (1 - β)) =
      a * ∑ k ∈ Finset.Icc 1 n,
        β ^ k * ∑ s ∈ Finset.Ico (n - k) n, (1 - a * β ^ (s + 1)) / (1 - β) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hpoly := sum_Icc_beta_sum_Ico_sub_pow β a n
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n, β ^ k *
        ∑ s ∈ Finset.Ico (n - k) n, (1 - a * β ^ (s + 1)) / (1 - β) =
      (β * (1 - (n + 1 : ℝ) * β ^ n + (n : ℝ) * β ^ (n + 1)) -
        a * β ^ (n + 1) * ((n : ℝ) * (1 - β) - β + β ^ (n + 1))) / (1 - β) ^ 3 := by
    rw [← hpoly, mul_div_cancel_left₀ _ (pow_ne_zero 3 h1β)]
  rw [hsum_eq]
  field_simp [h1β]

private theorem linMom_tendsto_correctionTerm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β : ℝ} (a c : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hac : a + c * (1 - β) = 1)
    (h : ℝ) (r : Fin d) :
    Tendsto (fun n ↦ correctionTerm (linMomF L β a c) h n θ r) atTop
      (nhds ((h * (a * β) / (2 * (1 - β) ^ 3)) *
        coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r)) := by
  have heq : (fun n ↦ correctionTerm (linMomF L β a c) h n θ r) = fun (n : ℕ) ↦
      h * (a * (β * (1 - ((n : ℝ) * β ^ n + β ^ n) + β * ((n : ℝ) * β ^ n)) -
          a * (β * (((n : ℝ) * β ^ n) * (1 - β)) - β ^ 2 * β ^ n +
            (β * β ^ n) ^ 2)) / (2 * (1 - β) ^ 3)) *
        coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r := by
    ext n
    rw [correctionTerm_linMomF hD hL hθ hβ₁.ne hac h n r, pow_succ' β n]
    ring
  rw [heq]
  have hβ : ‖β‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hβ₀] using hβ₁
  have hp0 : Tendsto (fun n : ℕ ↦ β ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hβ
  have hnp0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * β ^ n) atTop (nhds 0) :=
    tendsto_nat_mul_pow_zero hβ₀ hβ₁
  have hlim : Tendsto (fun (n : ℕ) ↦
      h * (a * (β * (1 - ((n : ℝ) * β ^ n + β ^ n) + β * ((n : ℝ) * β ^ n)) -
          a * (β * (((n : ℝ) * β ^ n) * (1 - β)) - β ^ 2 * β ^ n +
            (β * β ^ n) ^ 2)) / (2 * (1 - β) ^ 3)) *
        coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r) atTop
      (nhds (h * (a * (β * (1 - (0 + 0) + β * 0) -
          a * (β * (0 * (1 - β)) - β ^ 2 * 0 + (β * 0) ^ 2)) / (2 * (1 - β) ^ 3)) *
        coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r)) :=
    ((tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul
          ((tendsto_const_nhds.sub (hnp0.add hp0)).add (tendsto_const_nhds.mul hnp0))).sub
          (tendsto_const_nhds.mul
            (((tendsto_const_nhds.mul (hnp0.mul tendsto_const_nhds)).sub
              (tendsto_const_nhds.mul hp0)).add
              ((tendsto_const_nhds.mul hp0).pow 2))))).div_const _)).mul tendsto_const_nhds)
  convert hlim using 2; ring

private theorem linMom_hasMomentumVarForm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β a c : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (ha₀ : 0 ≤ a) (hc₀ : 0 ≤ c) :
    ∃ (M : Set (Fin d → ℝ)) (Φ : (Fin 2 → Fin d → ℝ) → (Fin d → ℝ))
      (g : Fin 2 → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (βv : Fin 2 → ℝ) (b : Fin 2 → ℕ → ℝ),
      HasMomentumVarForm D M Φ g βv b ∧ ∀ n, linMomF L β a c n = momFun Φ g βv b n := by
  rcases hG₁ with ⟨G₁', hG₁'⟩; rcases hG₂ with ⟨G₂', hG₂'⟩; rcases hG₃ with ⟨G₃', hG₃'⟩
  let G₁ := max G₁' 0; let G₂ := max G₂' 0; let G₃ := max G₃' 0
  have hG₁ : ∀ θ ∈ D, ∀ i, |coordPartial L θ i| ≤ G₁ := fun θ hθ i ↦
    (hG₁' θ hθ i).trans (le_max_left _ _)
  have hG₂ : ∀ θ ∈ D, ∀ i j, |coordHess L θ i j| ≤ G₂ := fun θ hθ i j ↦
    (hG₂' θ hθ i j).trans (le_max_left _ _)
  have hG₃ : ∀ θ ∈ D, ∀ i j k, |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃ :=
    fun θ hθ i j k ↦ (hG₃' θ hθ i j k).trans (le_max_left _ _)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let R : ℝ := (a * (1 - β)⁻¹ + c) * G₁ + 1
  have hR : 0 < R := by positivity
  let M : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-R) R
  let Φ : (Fin 2 → Fin d → ℝ) → (Fin d → ℝ) := fun m ↦ m 0 + m 1
  let g : Fin 2 → ℕ → (Fin d → ℝ) → (Fin d → ℝ) := fun _ _ ↦ coordGrad L
  let βv : Fin 2 → ℝ := fun ℓ ↦ if ℓ = 0 then β else 0
  let b : Fin 2 → ℕ → ℝ := fun ℓ _ ↦ if ℓ = 0 then a else c
  have hM_open : IsOpen M := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hM_bdd : Bornology.IsBounded M := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
    refine ⟨R, fun m hm ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
    intro r; rw [Real.norm_eq_abs, abs_le]
    have hmr := hm r (Set.mem_univ r); exact ⟨hmr.1.le, hmr.2.le⟩
  have hg_c2 : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D := fun _ _ ↦ contDiffOn_coordGrad hD_open hL
  have hβv : ∀ ℓ, 0 ≤ βv ℓ ∧ βv ℓ < 1 := fun ℓ ↦ by
    fin_cases ℓ
    · exact ⟨hβ₀, hβ₁⟩
    · exact ⟨le_rfl, zero_lt_one⟩
  have hm_mem : ∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ),
      u ∈ historyDomain D n → ∀ ℓ, momVar g βv b n u ℓ ∈ M := by
    intro n u hu ℓ r _
    have hu_mem := (mem_historyDomain_iff D n u).mp hu
    have hmom_bd : |momVar g βv b n u ℓ r| ≤ (a * (1 - β)⁻¹ + c) * G₁ := by
      fin_cases ℓ
      · have hmom0 : momVar g βv b n u 0 r =
            a * ∑ k : Fin (n + 1), β ^ k.1 * coordPartial L (u k) r := by
          simp [momVar_apply, βv, b, g, coordGrad_apply]
        have hgeom : ∑ k : Fin (n + 1), β ^ k.1 ≤ (1 - β)⁻¹ := by
          rw [geom_sum_fin_eq hβ₁.ne n, div_le_iff₀ h1β]
          have hpow : 0 ≤ β ^ (n + 1) := pow_nonneg hβ₀ (n + 1)
          rw [inv_mul_cancel₀ h1β.ne']; linarith
        change |momVar g βv b n u 0 r| ≤ _
        rw [hmom0]
        calc |a * ∑ k : Fin (n + 1), β ^ k.1 * coordPartial L (u k) r|
            = |a| * |∑ k : Fin (n + 1), β ^ k.1 * coordPartial L (u k) r| := abs_mul _ _
          _ ≤ a * ∑ k : Fin (n + 1), |β ^ k.1 * coordPartial L (u k) r| := by
              rw [abs_of_nonneg ha₀]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ha₀
          _ ≤ a * ∑ k : Fin (n + 1), β ^ k.1 * G₁ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) ha₀
              rw [abs_mul, abs_of_nonneg (pow_nonneg hβ₀ k.1)]
              exact mul_le_mul_of_nonneg_left (hG₁ (u k) (hu_mem k) r) (pow_nonneg hβ₀ k.1)
          _ = a * (∑ k : Fin (n + 1), β ^ k.1) * G₁ := by rw [← Finset.sum_mul]; ring
          _ ≤ a * (1 - β)⁻¹ * G₁ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgeom ha₀) (le_max_right _ _)
          _ ≤ (a * (1 - β)⁻¹ + c) * G₁ := by
              have : 0 ≤ c * G₁ := mul_nonneg hc₀ (le_max_right _ _)
              linarith
      · have hmom1 : momVar g βv b n u 1 r = c * coordPartial L (u 0) r := by
          rw [momVar_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Fin.sum_univ_succ]
          simp [βv, b, g, coordGrad_apply]
        change |momVar g βv b n u 1 r| ≤ _
        rw [hmom1, abs_mul, abs_of_nonneg hc₀]
        calc c * |coordPartial L (u 0) r| ≤ c * G₁ :=
            mul_le_mul_of_nonneg_left (hG₁ (u 0) (hu_mem 0) r) hc₀
          _ ≤ (a * (1 - β)⁻¹ + c) * G₁ := by
              have : 0 ≤ a * (1 - β)⁻¹ * G₁ := by positivity
              linarith
    exact abs_lt.mp (by linarith)
  let p0 : (Fin 2 → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.proj (R := ℝ) 0
  let p1 : (Fin 2 → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.proj (R := ℝ) 1
  let ΦCLM : (Fin 2 → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := p0 + p1
  have hΦ_eq : Φ = ⇑ΦCLM := rfl
  have hΦ_c2 : ContDiffOn ℝ 2 Φ (Set.pi Set.univ fun _ : Fin 2 ↦ M) :=
    hΦ_eq ▸ ΦCLM.contDiff.contDiffOn
  have hgb := linear_coordGrad_bounds hD_open hL hG₁ hG₂ hG₃ 0 1
  have hΦ_fderiv : ∀ m (r : Fin d), fderiv ℝ (fun z ↦ Φ z r) m =
      (ContinuousLinearMap.proj (R := ℝ) r : (Fin d → ℝ) →L[ℝ] ℝ).comp ΦCLM := fun m r ↦ by
    have hfn : (fun z ↦ Φ z r) =
        ⇑((ContinuousLinearMap.proj (R := ℝ) r : (Fin d → ℝ) →L[ℝ] ℝ).comp ΦCLM) := rfl
    rw [hfn, ContinuousLinearMap.fderiv]
  refine ⟨M, Φ, g, βv, b, ?_, fun n ↦ ?_⟩
  · rw [hasMomentumVarForm_def]
    refine ⟨hD_open, hD_conv, hM_open, hM_bdd, hg_c2, hβv, hm_mem, hΦ_c2,
      max a c, |0| + |1| * G₁, |1| * G₂, |1| * G₃, 2 * R, 1, 0,
      by positivity, by positivity, by positivity, by positivity, by positivity, zero_le_one,
      le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ℓ _; fin_cases ℓ
      · exact ⟨ha₀, le_max_left _ _⟩
      · exact ⟨hc₀, le_max_right _ _⟩
    · intro _ _ θ r hθ; simpa [g, coordGrad_apply] using hgb.2.1 θ hθ r
    · intro _ _ θ r i hθ; simpa [g, coordGrad_apply] using hgb.2.2.1 θ hθ r i
    · intro _ _ θ r i j hθ; simpa [g, coordGrad_apply] using hgb.2.2.2 θ hθ r i j
    · intro m hm r
      have h0 := abs_lt.mpr (hm 0 r (Set.mem_univ r))
      have h1 := abs_lt.mpr (hm 1 r (Set.mem_univ r))
      simp only [Φ, Pi.add_apply]
      exact (abs_add_le _ _).trans (by linarith)
    · intro m _ r ℓ i
      rw [hΦ_fderiv m r]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ΦCLM,
        add_apply, p0, p1]
      fin_cases ℓ <;> simp [coordBasis_apply] <;> split_ifs <;> norm_num
    · intro m _ r ℓ₁ i₁ ℓ₂ i₂
      have hfn : (fderiv ℝ (fun z ↦ Φ z r)) =
          fun _ ↦ (ContinuousLinearMap.proj (R := ℝ) r : (Fin d → ℝ) →L[ℝ] ℝ).comp ΦCLM :=
        funext fun z ↦ hΦ_fderiv z r
      rw [hfn, fderiv_const_apply]; simp
  · ext u r
    have hm0 : momVar g βv b n u 0 r =
        a * ∑ k : Fin (n + 1), β ^ k.1 * coordPartial L (u k) r := by
      simp [momVar_apply, βv, b, g, coordGrad_apply]
    have hm1 : momVar g βv b n u 1 r = c * coordPartial L (u 0) r := by
      rw [momVar_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Fin.sum_univ_succ]
      simp [βv, b, g, coordGrad_apply]
    rw [momFun_apply]
    simp only [linMomF, Φ, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      coordGrad_apply]
    rw [hm0, hm1, Finset.mul_sum]

end LinearMomentum

/-! ### Example 1.1: Heavy-Ball Momentum GD (`ex:heavy-ball`, `eq:hb-mod-loss`, Lemma I.1) -/

section HeavyBall

variable {d : ℕ}

/-- Exact constant-history evaluation of Heavy-Ball momentum (`momentum.tex:1120`). -/
theorem heavyBallF_constHistory (L : (Fin d → ℝ) → ℝ) {β : ℝ} (hβ : β ≠ 1)
    (n : ℕ) (θ : Fin d → ℝ) :
    heavyBallF L β n (constHistory n θ) =
      ((1 - β ^ (n + 1)) / (1 - β)) • coordGrad L θ := by
  rw [heavyBallF_eq_linMomF, linMomF_constHistory L hβ (by ring)]
  simp

/-- Exact lag partial derivative of Heavy-Ball momentum (`momentum.tex:1121`). -/
theorem lagPartial_heavyBallF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) (β : ℝ)
    {n : ℕ} {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (r : Fin d) (k : Fin (n + 1)) (i : Fin d) :
    lagPartial (heavyBallF L β n) u r k i = β ^ k.1 * coordHess L (u k) i r := by
  rw [heavyBallF_eq_linMomF, lagPartial_linMomF hD hL β 1 0 hu r k i]
  split_ifs <;> ring

/-- Exact finite-`n` memory correction term for Heavy-Ball momentum (`momentum.tex:1111, 1127`).
-/
theorem correctionTerm_heavyBallF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β : ℝ} (hβ : β ≠ 1) (h : ℝ) (n : ℕ) (r : Fin d) :
    correctionTerm (heavyBallF L β) h n θ r =
      h * (β * (1 - (2 * n + 1 : ℝ) * β ^ n * (1 - β) - β ^ (2 * n + 1)) /
          (2 * (1 - β) ^ 3)) *
        coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r := by
  rw [heavyBallF_eq_linMomF, correctionTerm_linMomF hD hL hθ hβ (by ring) h n r]
  have hpow : β ^ (2 * n + 1) = β ^ n * β ^ (n + 1) := by
    rw [show 2 * n + 1 = n + (n + 1) by omega, pow_add]
  rw [hpow]; ring_nf

/-- Asymptotic full-batch correction term for Heavy-Ball momentum (`momentum.tex:910`). -/
theorem heavyBall_tendsto_correctionTerm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (h : ℝ) (r : Fin d) :
    Tendsto (fun n ↦ correctionTerm (heavyBallF L β) h n θ r) atTop
      (nhds ((h * β / (2 * (1 - β) ^ 3)) *
        coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r)) := by
  simp_rw [heavyBallF_eq_linMomF]
  simpa [one_mul] using linMom_tendsto_correctionTerm hD hL hθ 1 0 hβ₀ hβ₁ (by ring) h r

/-- Section 2 heavy-ball modified loss (`eq:hb-mod-loss`, `momentum.tex:620`):
`L̃(θ) = L(θ) + (h β / (2 (1 - β)^2)) ‖∇ L(θ)‖_2^2`. -/
noncomputable def heavyBallModifiedLoss (L : (Fin d → ℝ) → ℝ) (h β : ℝ)
    (θ : Fin d → ℝ) : ℝ :=
  L θ + (h * β / (2 * (1 - β) ^ 2)) * ‖coordGradL2 L θ‖ ^ 2

/-- Definitional unfolding of `heavyBallModifiedLoss`. -/
theorem heavyBallModifiedLoss_def (L : (Fin d → ℝ) → ℝ) (h β : ℝ) (θ : Fin d → ℝ) :
    heavyBallModifiedLoss L h β θ =
      L θ + (h * β / (2 * (1 - β) ^ 2)) * ‖coordGradL2 L θ‖ ^ 2 := by
  rw [heavyBallModifiedLoss]

/-- Section 2 modified loss gradient identity (`eq:hb-mod-loss`, `momentum.tex:619-620`). -/
theorem heavyBallModifiedLoss_eq {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (h β : ℝ) (r : Fin d) :
    (1 - β)⁻¹ * coordPartial (heavyBallModifiedLoss L h β) θ r =
      (1 - β)⁻¹ * coordPartial L θ r +
        (h * β / (2 * (1 - β) ^ 3)) *
          coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r := by
  have hL_diff : DifferentiableAt ℝ L θ :=
    (hL.contDiffAt (hD.mem_nhds hθ)).differentiableAt (by norm_num)
  have hgrad_diff : DifferentiableAt ℝ (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ := by
    have heq : (fun x ↦ ‖coordGradL2 L x‖ ^ 2) =
        fun x ↦ ∑ i : Fin d, coordPartial L x i * coordPartial L x i := by
      ext x; rw [norm_sq_coordGradL2]; exact Finset.sum_congr rfl fun i _ ↦ sq _
    rw [heq]
    exact DifferentiableAt.fun_sum fun i _ ↦
      ((hasFDerivAt_coordPartial hD hL hθ i).mul
        (hasFDerivAt_coordPartial hD hL hθ i)).differentiableAt
  have hfd : HasFDerivAt (heavyBallModifiedLoss L h β)
      (fderiv ℝ L θ + (h * β / (2 * (1 - β) ^ 2)) •
        fderiv ℝ (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ) θ := by
    have hfn : heavyBallModifiedLoss L h β =
        fun x ↦ L x + (h * β / (2 * (1 - β) ^ 2)) * ‖coordGradL2 L x‖ ^ 2 := by
      ext x; rw [heavyBallModifiedLoss_def]
    rw [hfn]
    exact hL_diff.hasFDerivAt.add (hgrad_diff.hasFDerivAt.const_mul _)
  rw [coordPartial_def, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordPartial_def]
  by_cases h1β : 1 - β = 0
  · simp [h1β]
  · field_simp [h1β]

/-- Heavy-ball momentum admits a bounded momentum-variable representation
(`ass:fn-as-a-func-of-mom-vars`). -/
theorem heavyBall_hasMomentumVarForm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ (M : Set (Fin d → ℝ)) (Φ : (Fin 2 → Fin d → ℝ) → (Fin d → ℝ))
      (g : Fin 2 → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (βv : Fin 2 → ℝ) (b : Fin 2 → ℕ → ℝ),
      HasMomentumVarForm D M Φ g βv b ∧ ∀ n, heavyBallF L β n = momFun Φ g βv b n := by
  obtain ⟨M, Φ, g, βv, b, hForm, hEq⟩ :=
    linMom_hasMomentumVarForm hD_open hD_conv hL hG₁ hG₂ hG₃ hβ₀ hβ₁ zero_le_one le_rfl
  exact ⟨M, Φ, g, βv, b, hForm, fun n ↦ by rw [heavyBallF_eq_linMomF, hEq n]⟩

/-- Heavy-ball momentum satisfies `IsMemoryDecaying` (Lemma I.1, `momentum.tex:1105-1113`). -/
theorem heavyBall_isMemoryDecaying {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    IsMemoryDecaying D (heavyBallF L β) := by
  obtain ⟨M, Φ, g, βv, b, hForm, hEq⟩ :=
    heavyBall_hasMomentumVarForm hD_open hD_conv hL hG₁ hG₂ hG₃ hβ₀ hβ₁
  rw [show heavyBallF L β = momFun Φ g βv b from funext hEq]
  exact momFun_isMemoryDecaying hForm

/-- Explicit one-step formula for the heavy-ball memoryless iteration (`momentum.tex:1108-1111`).
-/
theorem heavyBall_memorylessIter_succ {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {β : ℝ} (hβ : β ≠ 1)
    (h : ℝ) (θ₀ : Fin d → ℝ) {n : ℕ}
    (hmem : memorylessIter (heavyBallF L β) h θ₀ n ∈ D) (r : Fin d) :
    memorylessIter (heavyBallF L β) h θ₀ (n + 1) r =
      memorylessIter (heavyBallF L β) h θ₀ n r -
        h * (((1 - β ^ (n + 1)) / (1 - β)) *
            coordPartial L (memorylessIter (heavyBallF L β) h θ₀ n) r +
          h * (β * (1 - (2 * n + 1 : ℝ) * β ^ n * (1 - β) - β ^ (2 * n + 1)) /
              (2 * (1 - β) ^ 3)) *
            coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2)
              (memorylessIter (heavyBallF L β) h θ₀ n) r) := by
  rw [memorylessIter_succ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    heavyBallF_constHistory L hβ, Pi.smul_apply, smul_eq_mul, coordGrad_apply,
    correctionTerm_heavyBallF hD hL hmem hβ h n r]

/-- **Lemma I.1 (`momentum.tex:1105-1113`)**: application of `cor:global-error`
(`global_memoryless_error_bound`) to heavy-ball momentum GD (`ex:heavy-ball`), with explicit
memoryless update (`momentum.tex:1108-1111`). -/
theorem heavyBall_global_error_bound {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin d → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        memoryIter (heavyBallF L β) h θ₀ n ∈ D ∧
        memorylessIter (heavyBallF L β) h θ₀ n ∈ D) →
      ((∀ n ≤ Nat.floor (T / h),
        ‖memoryIter (heavyBallF L β) h θ₀ n -
          memorylessIter (heavyBallF L β) h θ₀ n‖ ≤ C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (heavyBallF L β) h θ₀ n -
          memorylessIter (heavyBallF L β) h θ₀ n‖) ≤ C₂ * h ^ 2) ∧
      (∀ n ≤ Nat.floor (T / h), ∀ r : Fin d,
        memorylessIter (heavyBallF L β) h θ₀ (n + 1) r =
          memorylessIter (heavyBallF L β) h θ₀ n r -
            h * (((1 - β ^ (n + 1)) / (1 - β)) *
                coordPartial L (memorylessIter (heavyBallF L β) h θ₀ n) r +
              h * (β * (1 - (2 * n + 1 : ℝ) * β ^ n * (1 - β) - β ^ (2 * n + 1)) /
                  (2 * (1 - β) ^ 3)) *
                coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2)
                  (memorylessIter (heavyBallF L β) h θ₀ n) r)) := by
  have hDec := heavyBall_isMemoryDecaying hD_open hD_conv hL hG₁ hG₂ hG₃ hβ₀ hβ₁
  obtain ⟨C₂, hC₂, hBd⟩ := global_memoryless_error_bound hDec hT
  have hL2 : ContDiffOn ℝ 2 L D := hL.of_le (by norm_num)
  refine ⟨C₂, hC₂, fun h hh θ₀ hmem ↦ ⟨hBd h hh θ₀ hmem, fun n hn r ↦ ?_⟩⟩
  exact heavyBall_memorylessIter_succ hD_open hL2 hβ₁.ne h θ₀ (hmem n hn).2 r

end HeavyBall

/-! ### Example 1.2: Nesterov's Accelerated GD (`ex:nesterov`, `momentum.tex:479-488, 913-916`) -/

section Nesterov

variable {d : ℕ}

/-- Nesterov's accelerated gradient descent single-step map
(`ex:nesterov`, `momentum.tex:482-485`):
`F^{(n)}(u) = β ∑_{k=0}^n β^k ∇ L(u_k) + ∇ L(u_0)`. -/
noncomputable def nesterovF (L : (Fin d → ℝ) → ℝ) (β : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) : Fin d → ℝ :=
  β • (∑ k : Fin (n + 1), β ^ k.1 • coordGrad L (u k)) + coordGrad L (u 0)

/-- Definitional unfolding of `nesterovF`. -/
theorem nesterovF_def (L : (Fin d → ℝ) → ℝ) (β : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    nesterovF L β n u =
      β • (∑ k : Fin (n + 1), β ^ k.1 • coordGrad L (u k)) + coordGrad L (u 0) := by
  rw [nesterovF]

/-- Coordinate evaluation of `nesterovF`. -/
@[simp, grind =]
theorem nesterovF_apply (L : (Fin d → ℝ) → ℝ) (β : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) :
    nesterovF L β n u r =
      β * (∑ k : Fin (n + 1), β ^ k.1 * coordPartial L (u k) r) + coordPartial L (u 0) r := by
  rw [nesterovF_def]; simp [Finset.sum_apply, coordGrad_apply]

private theorem nesterovF_eq_linMomF (L : (Fin d → ℝ) → ℝ) (β : ℝ) :
    nesterovF L β = linMomF L β β 1 := by
  ext n u r
  simp [nesterovF_apply, linMomF, Finset.sum_apply, coordGrad_apply]

/-- Exact constant-history evaluation of Nesterov's accelerated GD (`ex:nesterov`). -/
theorem nesterovF_constHistory (L : (Fin d → ℝ) → ℝ) {β : ℝ} (hβ : β ≠ 1)
    (n : ℕ) (θ : Fin d → ℝ) :
    nesterovF L β n (constHistory n θ) =
      ((1 - β ^ (n + 2)) / (1 - β)) • coordGrad L θ := by
  rw [nesterovF_eq_linMomF, linMomF_constHistory L hβ (by ring)]
  simp [pow_succ']

/-- Exact positive-lag partial derivative of `nesterovF`. -/
theorem lagPartial_nesterovF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) (β : ℝ)
    {n : ℕ} {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (r : Fin d) (k : Fin n) (i : Fin d) :
    lagPartial (nesterovF L β n) u r k.succ i =
      β ^ (k.1 + 2) * coordHess L (u k.succ) i r := by
  rw [nesterovF_eq_linMomF, lagPartial_linMomF hD hL β β 1 hu r k.succ i,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero k), add_zero, Fin.val_succ,
    show k.1 + 2 = (k.1 + 1) + 1 by omega, pow_succ']
  ring

/-- Exact finite-`n` memory correction term for Nesterov's accelerated GD (`ex:nesterov`). -/
theorem correctionTerm_nesterovF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β : ℝ} (hβ : β ≠ 1) (h : ℝ) (n : ℕ) (r : Fin d) :
    correctionTerm (nesterovF L β) h n θ r =
      h * (β ^ 2 * (1 - (n + 1 : ℝ) * β ^ n * (1 - β ^ 2) - β ^ (2 * n + 2)) /
          (2 * (1 - β) ^ 3)) *
        coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r := by
  rw [nesterovF_eq_linMomF, correctionTerm_linMomF hD hL hθ hβ (by ring) h n r]
  have hpow : β ^ (2 * n + 2) = β ^ (n + 1) * β ^ (n + 1) := by
    rw [show 2 * n + 2 = (n + 1) + (n + 1) by omega, pow_add]
  rw [hpow]; ring_nf

/-- Asymptotic full-batch correction term for Nesterov's accelerated GD (`momentum.tex:915`). -/
theorem nesterov_tendsto_correctionTerm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (h : ℝ) (r : Fin d) :
    Tendsto (fun n ↦ correctionTerm (nesterovF L β) h n θ r) atTop
      (nhds ((h * β ^ 2 / (2 * (1 - β) ^ 3)) *
        coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r)) := by
  simp_rw [nesterovF_eq_linMomF]
  simpa [sq] using linMom_tendsto_correctionTerm hD hL hθ β 1 hβ₀ hβ₁ (by ring) h r

/-- Nesterov's accelerated GD admits a bounded momentum-variable representation. -/
theorem nesterov_hasMomentumVarForm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ (M : Set (Fin d → ℝ)) (Φ : (Fin 2 → Fin d → ℝ) → (Fin d → ℝ))
      (g : Fin 2 → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (βv : Fin 2 → ℝ) (b : Fin 2 → ℕ → ℝ),
      HasMomentumVarForm D M Φ g βv b ∧ ∀ n, nesterovF L β n = momFun Φ g βv b n := by
  obtain ⟨M, Φ, g, βv, b, hForm, hEq⟩ :=
    linMom_hasMomentumVarForm hD_open hD_conv hL hG₁ hG₂ hG₃ hβ₀ hβ₁ hβ₀ zero_le_one
  exact ⟨M, Φ, g, βv, b, hForm, fun n ↦ by rw [nesterovF_eq_linMomF, hEq n]⟩

/-- Nesterov's accelerated GD satisfies `IsMemoryDecaying`. -/
theorem nesterov_isMemoryDecaying {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    IsMemoryDecaying D (nesterovF L β) := by
  obtain ⟨M, Φ, g, βv, b, hForm, hEq⟩ :=
    nesterov_hasMomentumVarForm hD_open hD_conv hL hG₁ hG₂ hG₃ hβ₀ hβ₁
  rw [show nesterovF L β = momFun Φ g βv b from funext hEq]
  exact momFun_isMemoryDecaying hForm

/-- Explicit one-step formula for the Nesterov memoryless iteration. -/
theorem nesterov_memorylessIter_succ {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {β : ℝ} (hβ : β ≠ 1)
    (h : ℝ) (θ₀ : Fin d → ℝ) {n : ℕ}
    (hmem : memorylessIter (nesterovF L β) h θ₀ n ∈ D) (r : Fin d) :
    memorylessIter (nesterovF L β) h θ₀ (n + 1) r =
      memorylessIter (nesterovF L β) h θ₀ n r -
        h * (((1 - β ^ (n + 2)) / (1 - β)) *
            coordPartial L (memorylessIter (nesterovF L β) h θ₀ n) r +
          h * (β ^ 2 * (1 - (n + 1 : ℝ) * β ^ n * (1 - β ^ 2) - β ^ (2 * n + 2)) /
              (2 * (1 - β) ^ 3)) *
            coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2)
              (memorylessIter (nesterovF L β) h θ₀ n) r) := by
  rw [memorylessIter_succ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    nesterovF_constHistory L hβ, Pi.smul_apply, smul_eq_mul, coordGrad_apply,
    correctionTerm_nesterovF hD hL hmem hβ h n r]

/-- Global `O(h^2)` memoryless approximation error bound for Nesterov's accelerated GD
(`cor:global-error` applied to `ex:nesterov`). -/
theorem nesterov_global_error_bound {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin d → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        memoryIter (nesterovF L β) h θ₀ n ∈ D ∧
        memorylessIter (nesterovF L β) h θ₀ n ∈ D) →
      ((∀ n ≤ Nat.floor (T / h),
        ‖memoryIter (nesterovF L β) h θ₀ n -
          memorylessIter (nesterovF L β) h θ₀ n‖ ≤ C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (nesterovF L β) h θ₀ n -
          memorylessIter (nesterovF L β) h θ₀ n‖) ≤ C₂ * h ^ 2) ∧
      (∀ n ≤ Nat.floor (T / h), ∀ r : Fin d,
        memorylessIter (nesterovF L β) h θ₀ (n + 1) r =
          memorylessIter (nesterovF L β) h θ₀ n r -
            h * (((1 - β ^ (n + 2)) / (1 - β)) *
                coordPartial L (memorylessIter (nesterovF L β) h θ₀ n) r +
              h * (β ^ 2 * (1 - (n + 1 : ℝ) * β ^ n * (1 - β ^ 2) - β ^ (2 * n + 2)) /
                  (2 * (1 - β) ^ 3)) *
                coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2)
                  (memorylessIter (nesterovF L β) h θ₀ n) r)) := by
  have hDec := nesterov_isMemoryDecaying hD_open hD_conv hL hG₁ hG₂ hG₃ hβ₀ hβ₁
  obtain ⟨C₂, hC₂, hBd⟩ := global_memoryless_error_bound hDec hT
  have hL2 : ContDiffOn ℝ 2 L D := hL.of_le (by norm_num)
  refine ⟨C₂, hC₂, fun h hh θ₀ hmem ↦ ⟨hBd h hh θ₀ hmem, fun n hn r ↦ ?_⟩⟩
  exact nesterov_memorylessIter_succ hD_open hL2 hβ₁.ne h θ₀ (hmem n hn).2 r

end Nesterov

end Papers.arxiv_2502_02132
