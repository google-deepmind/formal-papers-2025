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

public import Papers.arxiv_2502_02132.FirstOrderExamples

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lion-`K` Optimization Algorithm, Memory Decay, and Uniform Asymptotic Correction

Formalization of Example 1.5 (`ex:lion-K`), the Heavy-Ball specialization up to step-size
rescaling `(1 - β)`, Lemma I.3 (`lionK_isMemoryDecaying`, `lionK_global_error_bound`), and the
uniform convergence to the Section D asymptotic correction formula
(`lionK_correctionTerm_uniform_tendsto`) of Cattaneo and Shigida (`arXiv:2502.02132v3`) under
standard Lean axioms.

## Main declarations

- `lionKF`, `lionKF_def`, `lionKF_apply`: single-step update map for Lion-`K`.
- `lionKF_heavyBall_eq`, `memoryIter_lionKF_heavyBall_eq`, `lionKF_heavyBall_rescaled_eq`:
  specialization to Heavy-Ball GD when `K(x) = (1 / 2) * ∑ i, (x i) ^ 2` and `ρ₁ = ρ₂ = β`,
  `lam = 0` (up to the `(1 - β)` factor between normalized and unnormalized EMA).
- `lionKF_constHistory`, `lagPartial_lionKF_succ`, `correctionTerm_lionKF`: exact
  constant-history value, positive-lag partial derivative, and finite-`n` memory correction term.
- `lionK_hasMemoryDecayBounds`, `lionK_isMemoryDecaying`, `lionK_memorylessIter_succ`,
  `lionK_global_error_bound`: direct proof of `HasMemoryDecayBounds` with
  `γ₁ k = C * ρ₂ ^ k` and `γ₂ k₁ k₂ = C * (Real.sqrt ρ₂) ^ (k₁ + k₂)`, yielding
  `IsMemoryDecaying` and the `O(h^2)` finite-horizon global error bound (`cor:global-error`).
- `lionK_correctionTerm_uniform_tendsto`: uniform convergence over `θ ∈ D` of
  `correctionTerm (lionKF K L ρ₁ ρ₂ lam) h n θ r` to the asymptotic Lion-`K` correction term.

## Source correspondence

- `momentum.tex:522-536`: `lionKF`, `lionKF_heavyBall_eq`,
  `memoryIter_lionKF_heavyBall_eq`, `lionKF_heavyBall_rescaled_eq`.
- `momentum.tex:929-932`, `1181-1183`, `1202-1220`: `lionK_correctionTerm_uniform_tendsto`.
- `momentum.tex:1175-1222` (Lemma I.3): `lionKF_constHistory`, `lagPartial_lionKF_succ`,
  `correctionTerm_lionKF`, `lionK_isMemoryDecaying`, `lionK_global_error_bound`.

## Formalization Notes

None. (Note: `momentum.tex:526` defines `m₁` with the normalized EMA factor `(1 - ρ₂)` whereas
`ex:heavy-ball` at `momentum.tex:471` omits `(1 - β)`, so `lionKF` with `K(x) = ‖x‖_2^2 / 2`,
`ρ₁ = ρ₂ = β`, `lam = 0` equals `(1 - β) • heavyBallF L β`, generating the same `memoryIter`
trajectory under step-size rescaling `(1 - β) * h`.)
-/

public section

namespace Papers.arxiv_2502_02132

open Filter Set Topology

/-! ### Definition and Heavy-Ball specialization of Lion-`K` (`ex:lion-K`) -/

section LionDef

variable {d : ℕ}

/-- Single-step update map for generalized Lion-`K` (`ex:lion-K`):
`F^{(n)}(u)_r = -∂_r K(-((1 - ρ₂) * (ρ₁ / ρ₂)) ∑_{k=0}^n ρ₂^k ∇L(u_k) - (1 - ρ₁ / ρ₂) ∇L(u_0))`
`+ lam * u_{0, r}`. -/
noncomputable def lionKF (K L : (Fin d → ℝ) → ℝ) (ρ₁ ρ₂ lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) : ℝ :=
  -coordPartial K
      (-((1 - ρ₂) * (ρ₁ / ρ₂)) • ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
        (1 - ρ₁ / ρ₂) • coordGrad L (u 0)) r +
    lam * u 0 r

/-- Definitional unfolding of `lionKF`. -/
theorem lionKF_def (K L : (Fin d → ℝ) → ℝ) (ρ₁ ρ₂ lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    lionKF K L ρ₁ ρ₂ lam n u = fun r ↦
      -coordPartial K
          (-((1 - ρ₂) * (ρ₁ / ρ₂)) • ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
            (1 - ρ₁ / ρ₂) • coordGrad L (u 0)) r +
        lam * u 0 r := by
  ext r; rw [lionKF]

/-- Coordinate evaluation of `lionKF`. -/
@[simp, grind =]
theorem lionKF_apply (K L : (Fin d → ℝ) → ℝ) (ρ₁ ρ₂ lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) :
    lionKF K L ρ₁ ρ₂ lam n u r =
      -coordPartial K
          (-((1 - ρ₂) * (ρ₁ / ρ₂)) • ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
            (1 - ρ₁ / ρ₂) • coordGrad L (u 0)) r +
        lam * u 0 r := by
  rw [lionKF]

private theorem coordPartial_c_mul_sum_sq (c : ℝ) (v : Fin d → ℝ) (r : Fin d) :
    coordPartial (fun x : Fin d → ℝ ↦ c * ∑ i : Fin d, (x i) ^ 2) v r = 2 * c * v r := by
  let p : Fin d → (Fin d → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj (R := ℝ) i
  have hterm : ∀ i : Fin d, HasFDerivAt (fun x : Fin d → ℝ ↦ (x i) ^ 2) ((2 * v i) • p i) v :=
    fun i ↦ by
      have hfn : (fun x : Fin d → ℝ ↦ (x i) ^ 2) = fun x ↦ p i x * p i x := by
        ext x; exact sq (x i)
      rw [hfn, two_mul, add_smul]; exact (p i).hasFDerivAt.mul (p i).hasFDerivAt
  have hsum : HasFDerivAt (fun x : Fin d → ℝ ↦ c * ∑ i : Fin d, (x i) ^ 2)
      (c • ∑ i : Fin d, (2 * v i) • p i) v :=
    (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul c
  rw [coordPartial_def, hsum.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, p,
    ContinuousLinearMap.proj_apply, coordBasis_apply]
  rw [Finset.sum_eq_single r
    (fun i _ hi ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), mul_zero])
    (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
  simp only [ite_true, mul_one]; ring

/-- With `K(x) = (1 / 2) * ∑ i, (x i) ^ 2`, `ρ₁ = ρ₂ = β` (`β ≠ 0`), and `lam = 0`,
`lionKF` equals `(1 - β) • heavyBallF L β` (normalized-EMA Heavy-Ball). -/
theorem lionKF_heavyBall_eq (L : (Fin d → ℝ) → ℝ) {β : ℝ} (hβ : β ≠ 0)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    lionKF (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, (x i) ^ 2) L β β 0 n u =
      (1 - β) • heavyBallF L β n u := by
  ext r
  rw [lionKF_apply, coordPartial_c_mul_sum_sq, Pi.smul_apply, heavyBallF_apply, smul_eq_mul]
  simp only [div_self hβ, mul_one, sub_self, zero_smul, sub_zero, zero_mul, add_zero,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, coordGrad_apply]
  ring

/-- The Lion-`K` trajectory with `K(x) = (1 / 2) * ∑ i, (x i) ^ 2`, `ρ₁ = ρ₂ = β`, `lam = 0`,
and step size `h` coincides identically with `heavyBallF` at step size `(1 - β) * h`. -/
theorem memoryIter_lionKF_heavyBall_eq (L : (Fin d → ℝ) → ℝ) {β : ℝ} (hβ : β ≠ 0)
    (h : ℝ) (θ₀ : Fin d → ℝ) (n : ℕ) :
    memoryIter (lionKF (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, (x i) ^ 2) L β β 0) h θ₀ n =
      memoryIter (heavyBallF L β) ((1 - β) * h) θ₀ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [memoryIter_succ, memoryIter_succ, ih m (Nat.lt_succ_self m)]
      have hvec :
          historyVec (memoryIter
            (lionKF (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, (x i) ^ 2) L β β 0) h θ₀) m =
          historyVec (memoryIter (heavyBallF L β) ((1 - β) * h) θ₀) m := by
        ext k j; rw [historyVec_apply, historyVec_apply]
        exact congrFun (ih (m - k.1) (Nat.lt_succ_of_le (Nat.sub_le m k.1))) j
      rw [hvec, lionKF_heavyBall_eq L hβ, smul_smul, mul_comm h (1 - β)]

/-- With rescaled quadratic `K(x) = (1 / (2 * (1 - β))) * ∑ i, (x i) ^ 2`, `ρ₁ = ρ₂ = β`,
and `lam = 0`, `lionKF` recovers `heavyBallF L β` identically. -/
theorem lionKF_heavyBall_rescaled_eq (L : (Fin d → ℝ) → ℝ) {β : ℝ}
    (hβ₀ : β ≠ 0) (hβ₁ : β ≠ 1) :
    lionKF (fun x ↦ (1 / (2 * (1 - β))) * ∑ i : Fin d, (x i) ^ 2) L β β 0 =
      heavyBallF L β := by
  ext n u r
  rw [lionKF_apply, coordPartial_c_mul_sum_sq, heavyBallF_apply]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ₁.symm
  simp only [div_self hβ₀, mul_one, sub_self, zero_smul, sub_zero, zero_mul, add_zero,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, coordGrad_apply]
  field_simp [h1β]

end LionDef

/-! ### Constant history, lag partial derivatives, and finite-`n` correction term -/

section LionDerivatives

variable {d : ℕ}

private noncomputable def lionMomArg (L : (Fin d → ℝ) → ℝ) (ρ₁ ρ₂ : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) : Fin d → ℝ :=
  -((1 - ρ₂) * (ρ₁ / ρ₂)) • ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
    (1 - ρ₁ / ρ₂) • coordGrad L (u 0)

private noncomputable def lionCoeff (ρ₁ ρ₂ : ℝ) {n : ℕ} (k : Fin (n + 1)) : ℝ :=
  -((1 - ρ₂) * (ρ₁ / ρ₂)) * ρ₂ ^ k.1 - (if k = 0 then 1 - ρ₁ / ρ₂ else 0)

private theorem lionMomArg_eq_sum (L : (Fin d → ℝ) → ℝ) (ρ₁ ρ₂ : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    lionMomArg L ρ₁ ρ₂ n u = ∑ k : Fin (n + 1), lionCoeff ρ₁ ρ₂ k • coordGrad L (u k) := by
  ext r
  simp only [lionMomArg, lionCoeff, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.mul_sum]
  exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem lionMomArg_constHistory (L : (Fin d → ℝ) → ℝ) {ρ₁ ρ₂ : ℝ} (hρ₂ : ρ₂ ≠ 0)
    (n : ℕ) (θ : Fin d → ℝ) :
    lionMomArg L ρ₁ ρ₂ n (constHistory n θ) = -(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ := by
  have hgeom : (1 - ρ₂) * ∑ k : Fin (n + 1), ρ₂ ^ k.1 = 1 - ρ₂ ^ (n + 1) := by
    rw [Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul_neg]
  have hcoeff : -((1 - ρ₂) * (ρ₁ / ρ₂)) * (∑ k : Fin (n + 1), ρ₂ ^ k.1) - (1 - ρ₁ / ρ₂) =
      -(1 - ρ₁ * ρ₂ ^ n) := by
    have hmul : -((1 - ρ₂) * (ρ₁ / ρ₂)) * (∑ k : Fin (n + 1), ρ₂ ^ k.1) =
        -(ρ₁ / ρ₂) * ((1 - ρ₂) * ∑ k : Fin (n + 1), ρ₂ ^ k.1) := by ring
    rw [hmul, hgeom, pow_succ]; field_simp [hρ₂]; ring
  ext r
  simp only [lionMomArg, constHistory_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, ← Finset.sum_mul]
  rw [← hcoeff]; ring

/-- Constant-history evaluation of `lionKF` (`momentum.tex:1191`). -/
theorem lionKF_constHistory (K L : (Fin d → ℝ) → ℝ) {ρ₁ ρ₂ : ℝ} (hρ₂ : ρ₂ ≠ 0)
    (lam : ℝ) (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    lionKF K L ρ₁ ρ₂ lam n (constHistory n θ) r =
      -coordPartial K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) r + lam * θ r := by
  rw [lionKF_apply, show -((1 - ρ₂) * (ρ₁ / ρ₂)) •
      ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (constHistory n θ k) -
      (1 - ρ₁ / ρ₂) • coordGrad L (constHistory n θ 0) =
      lionMomArg L ρ₁ ρ₂ n (constHistory n θ) from rfl,
    lionMomArg_constHistory L hρ₂ n θ, constHistory_apply]

private theorem differentiableAt_coordGrad {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D) :
    DifferentiableAt ℝ (coordGrad L) θ := by
  have hfn : coordGrad L = fun x r ↦ coordPartial L x r := by
    ext x r; exact coordGrad_apply L x r
  rw [hfn, differentiableAt_pi]
  exact fun r ↦ (hasFDerivAt_coordPartial hD hL hθ r).differentiableAt

private theorem contDiffOn_coordHess {K : (Fin d → ℝ) → ℝ} {M : Set (Fin d → ℝ)}
    (hM : IsOpen M) (hK : ContDiffOn ℝ 3 K M) (p r : Fin d) :
    ContDiffOn ℝ 1 (fun z ↦ coordHess K z p r) M := by
  rw [hM.contDiffOn_iff]
  intro y hy
  have hf2 : ContDiffAt ℝ 2 (fderiv ℝ K) y :=
    (hK.contDiffAt (hM.mem_nhds hy)).fderiv_right (m := 2) (by norm_num)
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ K)) y := hf2.fderiv_right (m := 1) (by norm_num)
  have heq : (fun z ↦ coordHess K z p r) =
      fun z ↦ (ContinuousLinearMap.apply ℝ ℝ (coordBasis r))
        ((ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ) (coordBasis p))
          (fderiv ℝ (fderiv ℝ K) z)) := by
    ext z; rw [coordHess_def]; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (coordBasis r)).contDiff.contDiffAt.comp y
    ((ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ) (coordBasis p)).contDiff.contDiffAt.comp
      y hf1)

private theorem contDiffOn_lionMomArg {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 3 L D) (ρ₁ ρ₂ : ℝ) (n : ℕ) :
    ContDiffOn ℝ 2 (lionMomArg L ρ₁ ρ₂ n) (historyDomain D n) := by
  rw [show lionMomArg L ρ₁ ρ₂ n =
    fun u ↦ ∑ k : Fin (n + 1), lionCoeff ρ₁ ρ₂ k • coordGrad L (u k) from
    funext (lionMomArg_eq_sum L ρ₁ ρ₂ n)]
  refine ContDiffOn.sum fun k _ ↦ ?_
  let pk : (Fin (n + 1) → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.proj (R := ℝ) k
  exact ((contDiffOn_coordGrad hD hL).comp pk.contDiff.contDiffOn
    fun u hu ↦ (mem_historyDomain_iff D n u).mp hu k).const_smul (lionCoeff ρ₁ ρ₂ k)

/-- On `historyDomain D n`, when the momentum argument takes values in open `M`, `lionKF` is
`C^2` whenever `L` is `C^3` on `D` and `K` is `C^3` on `M`. -/
theorem contDiffOn_lionKF {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 3 L D) (hM : IsOpen M) (hK : ContDiffOn ℝ 3 K M)
    (ρ₁ ρ₂ lam : ℝ) (n : ℕ)
    (hm : ∀ u ∈ historyDomain D n,
      -((1 - ρ₂) * (ρ₁ / ρ₂)) • ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
        (1 - ρ₁ / ρ₂) • coordGrad L (u 0) ∈ M) :
    ContDiffOn ℝ 2 (lionKF K L ρ₁ ρ₂ lam n) (historyDomain D n) := by
  rw [contDiffOn_pi]
  intro r
  rw [show (fun u ↦ lionKF K L ρ₁ ρ₂ lam n u r) =
      fun u ↦ -coordPartial K (lionMomArg L ρ₁ ρ₂ n u) r + lam * u 0 r by
    ext u; rw [lionKF_apply]; rfl]
  have h1 : ContDiffOn ℝ 2 (fun u ↦ -coordPartial K (lionMomArg L ρ₁ ρ₂ n u) r)
      (historyDomain D n) :=
    ((contDiffOn_coordPartial hM hK r).comp (contDiffOn_lionMomArg hD hL ρ₁ ρ₂ n) hm).neg
  let p0 : (Fin (n + 1) → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) r : (Fin d → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 1)))
  have h2 : ContDiffOn ℝ 2 (fun u : Fin (n + 1) → Fin d → ℝ ↦ lam * u 0 r)
      (historyDomain D n) :=
    (contDiffOn_const (c := lam)).mul p0.contDiff.contDiffOn
  exact h1.add h2

private theorem hasFDerivAt_lionMomArg {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) (ρ₁ ρ₂ : ℝ) {n : ℕ}
    {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n) :
    HasFDerivAt (lionMomArg L ρ₁ ρ₂ n)
      (∑ k : Fin (n + 1), lionCoeff ρ₁ ρ₂ k •
        ((fderiv ℝ (coordGrad L) (u k)).comp (ContinuousLinearMap.proj (R := ℝ) k))) u := by
  rw [show lionMomArg L ρ₁ ρ₂ n =
    fun v ↦ ∑ k : Fin (n + 1), lionCoeff ρ₁ ρ₂ k • coordGrad L (v k) from
    funext (lionMomArg_eq_sum L ρ₁ ρ₂ n)]
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  have hdiff :=
    (differentiableAt_coordGrad hD hL ((mem_historyDomain_iff D n u).mp hu k)).hasFDerivAt
  exact (hdiff.comp u (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt).const_smul
    (lionCoeff ρ₁ ρ₂ k)

private theorem fderiv_lionMomArg_lagBasis {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) (ρ₁ ρ₂ : ℝ) {n : ℕ}
    {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (k : Fin (n + 1)) (i p : Fin d) :
    (∑ m : Fin (n + 1), lionCoeff ρ₁ ρ₂ m •
        ((fderiv ℝ (coordGrad L) (u m)).comp (ContinuousLinearMap.proj (R := ℝ) m)))
      (lagBasis k i) p = lionCoeff ρ₁ ρ₂ k * coordHess L (u k) i p := by
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · have hdiag : lagBasis k i k = coordBasis i := by rw [lagBasis_def, Pi.single_eq_same]
    have huk : u k ∈ D := (mem_historyDomain_iff D n u).mp hu k
    have hL2 : ContDiffAt ℝ 2 L (u k) := hL.contDiffAt (hD.mem_nhds huk)
    rw [hdiag, fderiv_coordGrad_apply hD hL huk (coordBasis i) p]
    simp only [coordBasis_apply]
    rw [Finset.sum_eq_single i
      (fun q _ hq ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq), zero_mul])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    simp only [ite_true, one_mul, coordHess_comm hL2 p i]
  · intro m _ hm
    have hz : lagBasis k i m = 0 := by rw [lagBasis_def, Pi.single_eq_of_ne hm]
    simp [hz]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private theorem lagPartial_lionKF_gen {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) (hM : IsOpen M) (hK : ContDiffOn ℝ 2 K M)
    (ρ₁ ρ₂ lam : ℝ) {n : ℕ} {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (hm : lionMomArg L ρ₁ ρ₂ n u ∈ M) (r : Fin d) (k : Fin (n + 1)) (i : Fin d) :
    lagPartial (lionKF K L ρ₁ ρ₂ lam n) u r k i =
      -(lionCoeff ρ₁ ρ₂ k * ∑ j : Fin d,
        coordHess K (lionMomArg L ρ₁ ρ₂ n u) j r * coordHess L (u k) i j) +
      (if k = 0 ∧ r = i then lam else 0) := by
  have hm_der := hasFDerivAt_lionMomArg hD hL ρ₁ ρ₂ hu
  have hK_der := (hasFDerivAt_coordPartial hM hK hm r).comp u hm_der
  let lamCLM : (Fin (n + 1) → Fin d → ℝ) →L[ℝ] ℝ :=
    lam • ((ContinuousLinearMap.proj (R := ℝ) r : (Fin d → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 1)) :
        (Fin (n + 1) → Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
  have hfull : HasFDerivAt (fun v ↦ -coordPartial K (lionMomArg L ρ₁ ρ₂ n v) r + lam * v 0 r)
      (-(((ContinuousLinearMap.apply ℝ ℝ (coordBasis r)).comp
        (fderiv ℝ (fderiv ℝ K) (lionMomArg L ρ₁ ρ₂ n u))).comp _) + lamCLM) u :=
    hK_der.neg.add (show HasFDerivAt (fun v : Fin (n + 1) → Fin d → ℝ ↦ lam * v 0 r)
      lamCLM u from lamCLM.hasFDerivAt)
  rw [lagPartial_def, show (fun v ↦ lionKF K L ρ₁ ρ₂ lam n v r) =
      fun v ↦ -coordPartial K (lionMomArg L ρ₁ ρ₂ n v) r + lam * v 0 r by
    ext v; rw [lionKF_apply]; rfl, hfull.fderiv]
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  have hterm1 :
      fderiv ℝ (fderiv ℝ K) (lionMomArg L ρ₁ ρ₂ n u)
        ((∑ m : Fin (n + 1), lionCoeff ρ₁ ρ₂ m •
          ((fderiv ℝ (coordGrad L) (u m)).comp (ContinuousLinearMap.proj (R := ℝ) m)))
            (lagBasis k i))
        (coordBasis r) =
      lionCoeff ρ₁ ρ₂ k * ∑ j : Fin d,
        coordHess K (lionMomArg L ρ₁ ρ₂ n u) j r * coordHess L (u k) i j := by
    let w := (∑ m : Fin (n + 1), lionCoeff ρ₁ ρ₂ m •
      ((fderiv ℝ (coordGrad L) (u m)).comp (ContinuousLinearMap.proj (R := ℝ) m))) (lagBasis k i)
    change fderiv ℝ (fderiv ℝ K) (lionMomArg L ρ₁ ρ₂ n u) w (coordBasis r) = _
    conv_lhs => rw [(sum_smul_coordBasis w).symm, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.map_smul, smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwj : w j = lionCoeff ρ₁ ρ₂ k * coordHess L (u k) i j :=
      fderiv_lionMomArg_lagBasis hD hL ρ₁ ρ₂ hu k i j
    rw [hwj, ← coordHess_def]; ring
  have hterm2 : lamCLM (lagBasis k i) = if k = 0 ∧ r = i then lam else 0 := by
    simp only [lamCLM, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      lagBasis_apply, smul_eq_mul]
    by_cases hk : k = 0 <;> by_cases hr : r = i <;> simp [hk, hr, eq_comm]
  rw [hterm1, hterm2]

/-- Exact positive-lag partial derivative of `lionKF` at constant history
(`momentum.tex:1192`). -/
theorem lagPartial_lionKF_succ {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) (hM : IsOpen M) (hK : ContDiffOn ℝ 2 K M)
    {ρ₁ ρ₂ : ℝ} (hρ₂ : ρ₂ ≠ 0) (lam : ℝ) {n : ℕ} {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (hm : -(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ ∈ M) (r : Fin d) (k : Fin n) (i : Fin d) :
    lagPartial (lionKF K L ρ₁ ρ₂ lam n) (constHistory n θ) r k.succ i =
      (1 - ρ₂) * ρ₁ * ρ₂ ^ k.1 *
        ∑ j : Fin d, coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r *
          coordHess L θ i j := by
  have hconst : constHistory n θ ∈ historyDomain D n :=
    (constHistory_mem_historyDomain_iff D n θ).mpr hθ
  have hm_arg : lionMomArg L ρ₁ ρ₂ n (constHistory n θ) ∈ M := by
    rw [lionMomArg_constHistory L hρ₂ n θ]; exact hm
  rw [lagPartial_lionKF_gen hD hL hM hK ρ₁ ρ₂ lam hconst hm_arg r k.succ i,
    lionMomArg_constHistory L hρ₂ n θ, constHistory_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Fin.succ_ne_zero k), add_zero]
  have hcoeff : -lionCoeff ρ₁ ρ₂ k.succ = (1 - ρ₂) * ρ₁ * ρ₂ ^ k.1 := by
    simp only [lionCoeff, Fin.succ_ne_zero, ite_false, sub_zero, Fin.val_succ, pow_succ]
    field_simp [hρ₂]
  rw [neg_mul_eq_neg_mul, hcoeff]

/-- Exact finite-`n` memory correction term for `lionKF` (`momentum.tex:1179-1180`). -/
theorem correctionTerm_lionKF {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) (hM : IsOpen M) (hK : ContDiffOn ℝ 2 K M)
    {ρ₁ ρ₂ : ℝ} (hρ₂ : ρ₂ ≠ 0) (lam h : ℝ) (n : ℕ) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (hm : -(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ ∈ M) (r : Fin d) :
    correctionTerm (lionKF K L ρ₁ ρ₂ lam) h n θ r =
      h * ρ₁ * (1 - ρ₂) *
        ∑ i : Fin d, ∑ j : Fin d,
          coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r * coordHess L θ i j *
            ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) *
              ∑ s ∈ Finset.Ico (n - k) n,
                (-coordPartial K (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) i + lam * θ i) := by
  rw [correctionTerm_apply]
  let A : Fin d → Fin d → ℝ := fun i j ↦
    coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r * coordHess L θ i j
  let B : Fin d → ℕ → ℝ := fun i s ↦
    -coordPartial K (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) i + lam * θ i
  have hterm : ∀ k : Fin n, ∑ i : Fin d,
      lagPartial (lionKF K L ρ₁ ρ₂ lam n) (constHistory n θ) r k.succ i *
        ∑ s ∈ Finset.Ico (n - k.succ.1) n, lionKF K L ρ₁ ρ₂ lam s (constHistory s θ) i =
      (1 - ρ₂) * ρ₁ * ∑ i : Fin d, ∑ j : Fin d, A i j *
        (ρ₂ ^ k.1 * ∑ s ∈ Finset.Ico (n - k.succ.1) n, B i s) := fun k ↦ by
    have hlag : ∀ i, lagPartial (lionKF K L ρ₁ ρ₂ lam n) (constHistory n θ) r k.succ i =
        (1 - ρ₂) * ρ₁ * ρ₂ ^ k.1 * ∑ j : Fin d, A i j := fun i ↦
      lagPartial_lionKF_succ hD hL hM hK hρ₂ lam hθ hm r k i
    have hinner : ∀ i, ∑ s ∈ Finset.Ico (n - k.succ.1) n,
        lionKF K L ρ₁ ρ₂ lam s (constHistory s θ) i =
          ∑ s ∈ Finset.Ico (n - k.succ.1) n, B i s := fun i ↦
      Finset.sum_congr rfl fun s _ ↦ lionKF_constHistory K L hρ₂ lam s θ i
    simp_rw [hlag, hinner]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc ((1 - ρ₂) * ρ₁ * ρ₂ ^ k.1), Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show (∑ k : Fin n, ∑ i : Fin d,
      lagPartial (lionKF K L ρ₁ ρ₂ lam n) (constHistory n θ) r k.succ i *
        ∑ s ∈ Finset.Ico (n - k.succ.1) n, lionKF K L ρ₁ ρ₂ lam s (constHistory s θ) i) =
      (1 - ρ₂) * ρ₁ * ∑ k : Fin n, ∑ i : Fin d, ∑ j : Fin d, A i j *
        (ρ₂ ^ k.1 * ∑ s ∈ Finset.Ico (n - k.succ.1) n, B i s) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hterm k]
  have hswap :
      (∑ k : Fin n, ∑ i : Fin d, ∑ j : Fin d, A i j *
        (ρ₂ ^ k.1 * ∑ s ∈ Finset.Ico (n - k.succ.1) n, B i s)) =
      ∑ i : Fin d, ∑ j : Fin d, A i j *
        ∑ k : Fin n, ρ₂ ^ k.1 * ∑ s ∈ Finset.Ico (n - k.succ.1) n, B i s := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hbij : ∀ i : Fin d,
      (∑ k : Fin n, ρ₂ ^ k.1 * ∑ s ∈ Finset.Ico (n - k.succ.1) n, B i s) =
      ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, B i s := fun i ↦
    Finset.sum_bij (fun k _ ↦ k.1 + 1) (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.2⟩)
      (fun _ _ _ _ h' ↦ Fin.ext (Nat.succ.inj h'))
      (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _, by
        dsimp; have := Finset.mem_Icc.mp hm; omega⟩)
      (fun k _ ↦ by simp)
  rw [hswap]; simp_rw [hbij]; ring

end LionDerivatives

/-! ### Lemma I.3: Memory decay and `O(h^2)` global error bound for Lion-`K` -/

section LionDecayAndGlobal

variable {d : ℕ}

private theorem summable_pow_mul_sq_lion {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable fun k : ℕ ↦ ρ ^ k * (k : ℝ) ^ 2 := by
  have hnorm : ‖ρ‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hρ₀] using hρ₁
  simpa [mul_comm] using summable_pow_mul_geometric_of_norm_lt_one 2 hnorm

private theorem summable_sqrt_pow_prod_lion {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable fun p : ℕ × ℕ ↦ (Real.sqrt ρ) ^ (p.1 + p.2) * (p.1 : ℝ) * (p.2 : ℝ) := by
  have hs₀ : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  have hs₁ : Real.sqrt ρ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ₀ hρ₁
  have hnorm : ‖Real.sqrt ρ‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hs₀] using hs₁
  have h1 : Summable fun k : ℕ ↦ ‖(k : ℝ) * (Real.sqrt ρ) ^ k‖ := by
    refine (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    simp [Real.norm_eq_abs, abs_of_nonneg hs₀]
  exact (summable_mul_of_summable_norm h1 h1).congr fun p ↦ by rw [pow_add]; ring

private theorem lagPartial2_lionKF_gen {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 3 L D) (hM : IsOpen M) (hK : ContDiffOn ℝ 3 K M)
    (ρ₁ ρ₂ lam : ℝ) {n : ℕ}
    (hm : ∀ v ∈ historyDomain D n, lionMomArg L ρ₁ ρ₂ n v ∈ M)
    {u : Fin (n + 1) → Fin d → ℝ} (hu : u ∈ historyDomain D n)
    (r : Fin d) (k₁ k₂ : Fin (n + 1)) (i j : Fin d) :
    lagPartial2 (lionKF K L ρ₁ ρ₂ lam n) u r k₁ k₂ i j =
      -(lionCoeff ρ₁ ρ₂ k₁ * lionCoeff ρ₁ ρ₂ k₂ *
        ∑ p : Fin d, ∑ q : Fin d,
          coordHess L (u k₁) i p * coordHess L (u k₂) q j *
            coordPartial (fun y ↦ coordHess K y p r) (lionMomArg L ρ₁ ρ₂ n u) q) -
      (if k₁ = k₂ then
        lionCoeff ρ₁ ρ₂ k₁ *
          ∑ p : Fin d,
            coordPartial (fun x ↦ coordHess L x i p) (u k₁) j *
              coordHess K (lionMomArg L ρ₁ ρ₂ n u) p r
      else 0) := by
  have hL2 : ContDiffOn ℝ 2 L D := hL.of_le (by norm_num)
  have hK2 : ContDiffOn ℝ 2 K M := hK.of_le (by norm_num)
  have hF : ContDiffAt ℝ 2 (fun v ↦ lionKF K L ρ₁ ρ₂ lam n v r) u :=
    contDiffAt_component_of_contDiffOn (isOpen_historyDomain hD n)
      (contDiffOn_lionKF hD hL hM hK ρ₁ ρ₂ lam n hm) hu r
  rw [← fderiv_lagPartial_eq_lagPartial2 hF k₁ k₂ i j]
  let rhs : (Fin (n + 1) → Fin d → ℝ) → ℝ := fun v ↦
    -(lionCoeff ρ₁ ρ₂ k₁ * ∑ p : Fin d,
      coordHess L (v k₁) i p * coordHess K (lionMomArg L ρ₁ ρ₂ n v) p r) +
    (if k₁ = 0 ∧ r = i then lam else 0)
  have heq : (fun v ↦ lagPartial (lionKF K L ρ₁ ρ₂ lam n) v r k₁ i) =ᶠ[nhds u] rhs := by
    filter_upwards [(isOpen_historyDomain hD n).mem_nhds hu] with v hv
    rw [lagPartial_lionKF_gen hD hL2 hM hK2 ρ₁ ρ₂ lam hv (hm v hv) r k₁ i]
    exact congrArg (· + _) (congrArg Neg.neg
      (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)))
  rw [heq.fderiv_eq]
  have hu_k1 : u k₁ ∈ D := (mem_historyDomain_iff D n u).mp hu k₁
  have hmu : lionMomArg L ρ₁ ρ₂ n u ∈ M := hm u hu
  have hm_der := hasFDerivAt_lionMomArg hD hL2 ρ₁ ρ₂ hu
  have hterm : ∀ p : Fin d, HasFDerivAt
      (fun v : Fin (n + 1) → Fin d → ℝ ↦
        coordHess L (v k₁) i p * coordHess K (lionMomArg L ρ₁ ρ₂ n v) p r)
      (coordHess L (u k₁) i p •
          ((fderiv ℝ (fun y ↦ coordHess K y p r) (lionMomArg L ρ₁ ρ₂ n u)).comp
            (∑ m : Fin (n + 1), lionCoeff ρ₁ ρ₂ m •
              ((fderiv ℝ (coordGrad L) (u m)).comp (ContinuousLinearMap.proj (R := ℝ) m)))) +
        coordHess K (lionMomArg L ρ₁ ρ₂ n u) p r •
          ((fderiv ℝ (fun x ↦ coordHess L x i p) (u k₁)).comp
            (ContinuousLinearMap.proj (R := ℝ) k₁))) u := fun p ↦ by
    let pk₁ : (Fin (n + 1) → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.proj (R := ℝ) k₁
    have h1 : HasFDerivAt (fun v : Fin (n + 1) → Fin d → ℝ ↦ coordHess L (v k₁) i p)
        ((fderiv ℝ (fun x ↦ coordHess L x i p) (u k₁)).comp pk₁) u :=
      HasFDerivAt.comp (g := fun x ↦ coordHess L x i p) u
        (((contDiffOn_coordHess hD hL i p).contDiffAt
          (hD.mem_nhds hu_k1)).differentiableAt one_ne_zero).hasFDerivAt pk₁.hasFDerivAt
    have h2 : HasFDerivAt (fun v ↦ coordHess K (lionMomArg L ρ₁ ρ₂ n v) p r)
        ((fderiv ℝ (fun y ↦ coordHess K y p r) (lionMomArg L ρ₁ ρ₂ n u)).comp
          (∑ m : Fin (n + 1), lionCoeff ρ₁ ρ₂ m •
            ((fderiv ℝ (coordGrad L) (u m)).comp (ContinuousLinearMap.proj (R := ℝ) m)))) u :=
      (((contDiffOn_coordHess hM hK p r).contDiffAt
        (hM.mem_nhds hmu)).differentiableAt one_ne_zero).hasFDerivAt.comp u hm_der
    exact h1.mul h2
  have hsum : HasFDerivAt rhs
      (-(lionCoeff ρ₁ ρ₂ k₁ • ∑ p : Fin d,
        (coordHess L (u k₁) i p •
            ((fderiv ℝ (fun y ↦ coordHess K y p r) (lionMomArg L ρ₁ ρ₂ n u)).comp
              (∑ m : Fin (n + 1), lionCoeff ρ₁ ρ₂ m •
                ((fderiv ℝ (coordGrad L) (u m)).comp (ContinuousLinearMap.proj (R := ℝ) m)))) +
          coordHess K (lionMomArg L ρ₁ ρ₂ n u) p r •
            ((fderiv ℝ (fun x ↦ coordHess L x i p) (u k₁)).comp
              (ContinuousLinearMap.proj (R := ℝ) k₁))))) u :=
    ((HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hterm p).const_mul
      (lionCoeff ρ₁ ρ₂ k₁)).neg.add_const (if k₁ = 0 ∧ r = i then lam else 0)
  rw [hsum.fderiv]
  simp only [neg_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hpart1 : ∀ p : Fin d,
      fderiv ℝ (fun y ↦ coordHess K y p r) (lionMomArg L ρ₁ ρ₂ n u)
        (∑ m : Fin (n + 1), lionCoeff ρ₁ ρ₂ m • fderiv ℝ (coordGrad L) (u m) (lagBasis k₂ j m)) =
      lionCoeff ρ₁ ρ₂ k₂ * ∑ q : Fin d,
        coordHess L (u k₂) q j *
          coordPartial (fun y ↦ coordHess K y p r) (lionMomArg L ρ₁ ρ₂ n u) q := fun p ↦ by
    rw [fderiv_apply_eq_sum_coordPartial (fun y ↦ coordHess K y p r) (lionMomArg L ρ₁ ρ₂ n u),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hwq : (∑ m : Fin (n + 1),
        lionCoeff ρ₁ ρ₂ m • fderiv ℝ (coordGrad L) (u m) (lagBasis k₂ j m)) q =
        lionCoeff ρ₁ ρ₂ k₂ * coordHess L (u k₂) q j := by
      have h0 := fderiv_lionMomArg_lagBasis hD hL2 ρ₁ ρ₂ hu k₂ j q
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply] at h0
      have hk2 := hL2.contDiffAt (hD.mem_nhds ((mem_historyDomain_iff D n u).mp hu k₂))
      rw [Finset.sum_apply, h0, coordHess_comm hk2 q j]
    rw [hwq]; ring
  have hpart2 : ∀ p : Fin d,
      fderiv ℝ (fun x ↦ coordHess L x i p) (u k₁) (lagBasis k₂ j k₁) =
      if k₁ = k₂ then coordPartial (fun x ↦ coordHess L x i p) (u k₁) j else 0 := fun p ↦ by
    by_cases hkk : k₁ = k₂
    · subst hkk; simp [lagBasis_def, coordPartial_def]
    · have hz : lagBasis k₂ j k₁ = 0 := by rw [lagBasis_def, Pi.single_eq_of_ne hkk]
      simp [hz, hkk]
  simp_rw [hpart1, hpart2, Finset.sum_add_distrib]
  by_cases hkk : k₁ = k₂
  · subst hkk; simp only [ite_true, Finset.mul_sum]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← neg_add]
    refine congrArg Neg.neg (congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
      (Finset.sum_congr rfl fun p _ ↦ by ring))
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  · simp only [hkk, ite_false, mul_zero, Finset.sum_const_zero, add_zero, sub_zero,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

private theorem exists_pi_bound_of_isBounded {D : Set (Fin d → ℝ)} (hD : Bornology.IsBounded D) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ θ ∈ D, ∀ i : Fin d, |θ i| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp hD
  refine ⟨max R₀ 0, le_max_right _ _, fun θ hθ i ↦ ?_⟩
  have hnorm : ‖θ‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hθ
  have hi : |θ i| ≤ ‖θ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm θ i
  exact hi.trans (hnorm.trans (le_max_left _ _))

private theorem abs_sum_fin_le_const {f : Fin d → ℝ} {B : ℝ} (hf : ∀ j : Fin d, |f j| ≤ B) :
    |∑ j : Fin d, f j| ≤ (d : ℝ) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin d, |f j| ≤ ∑ _j : Fin d, B := Finset.sum_le_sum fun j _ ↦ hf j
    _ = (d : ℝ) * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Direct verification of `HasMemoryDecayBounds` for `lionKF` (Lemma I.3), with exponential
first-derivative rate `C * ρ₂ ^ k` and diagonal-aware second-derivative rate
`C * (Real.sqrt ρ₂) ^ (k₁ + k₂)`. -/
theorem lionK_hasMemoryDecayBounds {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hL : ContDiffOn ℝ 3 L D)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    (hM_open : IsOpen M) (hK : ContDiffOn ℝ 3 K M)
    (hK₁ : ∃ K₁ : ℝ, ∀ m ∈ M, ∀ i : Fin d, |coordPartial K m i| ≤ K₁)
    (hK₂ : ∃ K₂ : ℝ, ∀ m ∈ M, ∀ i j : Fin d, |coordHess K m i j| ≤ K₂)
    (hK₃ : ∃ K₃ : ℝ, ∀ m ∈ M, ∀ i j k : Fin d,
      |coordPartial (fun y ↦ coordHess K y i j) m k| ≤ K₃)
    {ρ₁ ρ₂ : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (lam : ℝ)
    (hm : ∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ), u ∈ historyDomain D n →
      -((1 - ρ₂) * (ρ₁ / ρ₂)) • ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
        (1 - ρ₁ / ρ₂) • coordGrad L (u 0) ∈ M) :
    ∃ C : ℝ, 0 < C ∧
      HasMemoryDecayBounds D (lionKF K L ρ₁ ρ₂ lam) C
        (fun k ↦ C * ρ₂ ^ k)
        (fun k₁ k₂ ↦ C * (Real.sqrt ρ₂) ^ (k₁ + k₂)) := by
  rcases exists_pi_bound_of_isBounded hD_bdd with ⟨R_D, _, hD_bd⟩
  rcases hG₂ with ⟨G₂', hG₂'⟩; rcases hG₃ with ⟨G₃', hG₃'⟩
  rcases hK₁ with ⟨K₁', hK₁'⟩; rcases hK₂ with ⟨K₂', hK₂'⟩; rcases hK₃ with ⟨K₃', hK₃'⟩
  let G₂ := max G₂' 0; let G₃ := max G₃' 0
  let K₁ := max K₁' 0; let K₂ := max K₂' 0; let K₃ := max K₃' 0
  have hG₂ : ∀ θ ∈ D, ∀ i j, |coordHess L θ i j| ≤ G₂ := fun θ hθ i j ↦
    (hG₂' θ hθ i j).trans (le_max_left _ _)
  have hG₃ : ∀ θ ∈ D, ∀ i j k, |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃ :=
    fun θ hθ i j k ↦ (hG₃' θ hθ i j k).trans (le_max_left _ _)
  have hK₁ : ∀ m ∈ M, ∀ i, |coordPartial K m i| ≤ K₁ := fun m hm' i ↦
    (hK₁' m hm' i).trans (le_max_left _ _)
  have hK₂ : ∀ m ∈ M, ∀ i j, |coordHess K m i j| ≤ K₂ := fun m hm' i j ↦
    (hK₂' m hm' i j).trans (le_max_left _ _)
  have hK₃ : ∀ m ∈ M, ∀ i j k, |coordPartial (fun y ↦ coordHess K y i j) m k| ≤ K₃ :=
    fun m hm' i j k ↦ (hK₃' m hm' i j k).trans (le_max_left _ _)
  let α : ℝ := |(1 - ρ₂) * (ρ₁ / ρ₂)| + |1 - ρ₁ / ρ₂|
  let C₀ : ℝ := K₁ + |lam| * R_D
  let C₁ : ℝ := (d : ℝ) * α * K₂ * G₂ + |lam|
  let C₂ : ℝ := (d : ℝ) * (d : ℝ) * α * α * G₂ * G₂ * K₃ + (d : ℝ) * α * G₃ * K₂
  let C : ℝ := max C₀ (max C₁ C₂) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ C₀ := by positivity
    have : 0 ≤ max C₀ (max C₁ C₂) := le_max_of_le_left this
    linarith
  have hC₀_le : C₀ ≤ C := by linarith [le_max_left C₀ (max C₁ C₂)]
  have hC₁_le : C₁ ≤ C := by linarith [le_trans (le_max_left C₁ C₂) (le_max_right C₀ (max C₁ C₂))]
  have hC₂_le : C₂ ≤ C := by
    linarith [le_trans (le_max_right C₁ C₂) (le_max_right C₀ (max C₁ C₂))]
  have hs_pos : 0 < Real.sqrt ρ₂ := Real.sqrt_pos.mpr hρ₂₀
  have hs_lt : Real.sqrt ρ₂ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ₂₀.le hρ₂₁
  have hρ_le_sq : ρ₂ ≤ Real.sqrt ρ₂ := by nlinarith [Real.mul_self_sqrt hρ₂₀.le, hs_lt, hs_pos]
  have hL2 : ContDiffOn ℝ 2 L D := hL.of_le (by norm_num)
  have hK2 : ContDiffOn ℝ 2 K M := hK.of_le (by norm_num)
  have hcoeff_bd : ∀ {n : ℕ} (k : Fin (n + 1)), |lionCoeff ρ₁ ρ₂ k| ≤ α * ρ₂ ^ k.1 := fun k ↦ by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_neg, abs_pow, abs_of_pos hρ₂₀]
    by_cases hk0 : k = 0
    · subst hk0; simp [α]
    · simp only [hk0, ite_false, abs_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
        (pow_nonneg hρ₂₀.le _)
  refine ⟨C, hC_pos, ?_⟩
  rw [hasMemoryDecayBounds_def]
  refine ⟨hC_pos, fun k ↦ mul_pos hC_pos (pow_pos hρ₂₀ k),
    fun k₁ k₂ ↦ mul_pos hC_pos (pow_pos hs_pos (k₁ + k₂)), ?_, ?_, ?_⟩
  · intro n u hu
    have hmu : lionMomArg L ρ₁ ρ₂ n u ∈ M := hm n u hu
    have hu_mem := (mem_historyDomain_iff D n u).mp hu
    refine ⟨fun r ↦ ?_, fun r k i ↦ ?_, fun r k₁ k₂ i j ↦ ?_⟩
    · rw [lionKF_apply]
      have h1 : |-coordPartial K (lionMomArg L ρ₁ ρ₂ n u) r| ≤ K₁ := by
        rw [abs_neg]; exact hK₁ _ hmu r
      have h2 : |lam * u 0 r| ≤ |lam| * R_D := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD_bd (u 0) (hu_mem 0) r) (abs_nonneg _)
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans hC₀_le
    · rw [lagPartial_lionKF_gen hD_open hL2 hM_open hK2 ρ₁ ρ₂ lam hu hmu r k i]
      have hsum_le : |∑ j : Fin d,
          coordHess K (lionMomArg L ρ₁ ρ₂ n u) j r * coordHess L (u k) i j| ≤
          (d : ℝ) * (K₂ * G₂) :=
        abs_sum_fin_le_const fun j ↦ by
          rw [abs_mul]
          exact mul_le_mul (hK₂ _ hmu j r) (hG₂ (u k) (hu_mem k) i j) (abs_nonneg _)
            (le_max_right K₂' 0)
      have h1 : |-(lionCoeff ρ₁ ρ₂ k * ∑ j : Fin d,
          coordHess K (lionMomArg L ρ₁ ρ₂ n u) j r * coordHess L (u k) i j)| ≤
          (d : ℝ) * α * K₂ * G₂ * ρ₂ ^ k.1 := by
        rw [abs_neg, abs_mul]
        have hmul := mul_le_mul (hcoeff_bd k) hsum_le (abs_nonneg _)
          (mul_nonneg (by positivity) (pow_nonneg hρ₂₀.le _))
        linarith
      have h2 : |if k = 0 ∧ r = i then lam else 0| ≤ |lam| * ρ₂ ^ k.1 := by
        split_ifs with hcond
        · rw [hcond.1, Fin.val_zero, pow_zero, mul_one]
        · rw [abs_zero]; positivity
      have htot := (abs_add_le _ _).trans (add_le_add h1 h2)
      have hc1 : (d : ℝ) * α * K₂ * G₂ * ρ₂ ^ k.1 + |lam| * ρ₂ ^ k.1 = C₁ * ρ₂ ^ k.1 := by
        dsimp only [C₁]; ring
      exact (htot.trans hc1.le).trans (mul_le_mul_of_nonneg_right hC₁_le (pow_nonneg hρ₂₀.le _))
    · rw [lagPartial2_lionKF_gen hD_open hL hM_open hK ρ₁ ρ₂ lam (hm n) hu r k₁ k₂ i j]
      have hpow_le : ρ₂ ^ (k₁.1 + k₂.1) ≤ (Real.sqrt ρ₂) ^ (k₁.1 + k₂.1) :=
        pow_le_pow_left₀ hρ₂₀.le hρ_le_sq (k₁.1 + k₂.1)
      have hoff_sum : |∑ p : Fin d, ∑ q : Fin d, coordHess L (u k₁) i p *
          coordHess L (u k₂) q j *
            coordPartial (fun y ↦ coordHess K y p r) (lionMomArg L ρ₁ ρ₂ n u) q| ≤
          (d : ℝ) * ((d : ℝ) * (G₂ * G₂ * K₃)) :=
        abs_sum_fin_le_const fun p ↦ abs_sum_fin_le_const fun q ↦ by
          rw [abs_mul, abs_mul]
          have h_1 := hG₂ (u k₁) (hu_mem k₁) i p
          have h_2 := hG₂ (u k₂) (hu_mem k₂) q j
          have h_3 := hK₃ _ hmu p r q
          gcongr
      have hoff : |-(lionCoeff ρ₁ ρ₂ k₁ * lionCoeff ρ₁ ρ₂ k₂ * ∑ p : Fin d, ∑ q : Fin d,
            coordHess L (u k₁) i p * coordHess L (u k₂) q j *
              coordPartial (fun y ↦ coordHess K y p r) (lionMomArg L ρ₁ ρ₂ n u) q)| ≤
          ((d : ℝ) * (d : ℝ) * α * α * G₂ * G₂ * K₃) * (Real.sqrt ρ₂) ^ (k₁.1 + k₂.1) := by
        rw [abs_neg, abs_mul, abs_mul]
        calc _ ≤ (α * ρ₂ ^ k₁.1) * (α * ρ₂ ^ k₂.1) * ((d : ℝ) * ((d : ℝ) * (G₂ * G₂ * K₃))) := by
              have hc1 := hcoeff_bd k₁; have hc2 := hcoeff_bd k₂; gcongr
          _ = ((d : ℝ) * (d : ℝ) * α * α * G₂ * G₂ * K₃) * ρ₂ ^ (k₁.1 + k₂.1) := by
              rw [pow_add]; ring
          _ ≤ _ := by gcongr
      have hdiag : |if k₁ = k₂ then lionCoeff ρ₁ ρ₂ k₁ * ∑ p : Fin d,
              coordPartial (fun x ↦ coordHess L x i p) (u k₁) j *
                coordHess K (lionMomArg L ρ₁ ρ₂ n u) p r else 0| ≤
          ((d : ℝ) * α * G₃ * K₂) * (Real.sqrt ρ₂) ^ (k₁.1 + k₂.1) := by
        split_ifs with hkk
        · have hsq : ρ₂ ^ k₁.1 = (Real.sqrt ρ₂) ^ (k₁.1 + k₂.1) := by
            rw [← hkk, ← two_mul, pow_mul, Real.sq_sqrt hρ₂₀.le]
          rw [abs_mul]
          have hsum_le : |∑ p : Fin d, coordPartial (fun x ↦ coordHess L x i p) (u k₁) j *
              coordHess K (lionMomArg L ρ₁ ρ₂ n u) p r| ≤ (d : ℝ) * (G₃ * K₂) :=
            abs_sum_fin_le_const fun p ↦ by
              rw [abs_mul]
              exact mul_le_mul (hG₃ (u k₁) (hu_mem k₁) i p j) (hK₂ _ hmu p r) (abs_nonneg _)
                (le_max_right G₃' 0)
          have hmul := mul_le_mul (hcoeff_bd k₁) hsum_le (abs_nonneg _)
            (mul_nonneg (by positivity) (pow_nonneg hρ₂₀.le _))
          linarith [show (α * ρ₂ ^ k₁.1) * ((d : ℝ) * (G₃ * K₂)) =
            ((d : ℝ) * α * G₃ * K₂) * (Real.sqrt ρ₂) ^ (k₁.1 + k₂.1) by rw [← hsq]; ring]
        · rw [abs_zero]; positivity
      have hc2 : ((d : ℝ) * (d : ℝ) * α * α * G₂ * G₂ * K₃) * (Real.sqrt ρ₂) ^ (k₁.1 + k₂.1) +
          ((d : ℝ) * α * G₃ * K₂) * (Real.sqrt ρ₂) ^ (k₁.1 + k₂.1) =
          C₂ * (Real.sqrt ρ₂) ^ (k₁.1 + k₂.1) := by dsimp only [C₂]; ring
      exact ((abs_sub _ _).trans ((add_le_add hoff hdiag).trans hc2.le)).trans
        (mul_le_mul_of_nonneg_right hC₂_le (pow_nonneg hs_pos.le _))
  · simpa [mul_assoc] using (summable_pow_mul_sq_lion hρ₂₀.le hρ₂₁).mul_left C
  · simpa [mul_assoc] using (summable_sqrt_pow_prod_lion hρ₂₀.le hρ₂₁).mul_left C

/-- Lemma I.3 (`momentum.tex:1175-1184`): Lion-`K` satisfies `IsMemoryDecaying`. -/
theorem lionK_isMemoryDecaying {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    (hL : ContDiffOn ℝ 3 L D)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    (hM_open : IsOpen M) (hK : ContDiffOn ℝ 3 K M)
    (hK₁ : ∃ K₁ : ℝ, ∀ m ∈ M, ∀ i : Fin d, |coordPartial K m i| ≤ K₁)
    (hK₂ : ∃ K₂ : ℝ, ∀ m ∈ M, ∀ i j : Fin d, |coordHess K m i j| ≤ K₂)
    (hK₃ : ∃ K₃ : ℝ, ∀ m ∈ M, ∀ i j k : Fin d,
      |coordPartial (fun y ↦ coordHess K y i j) m k| ≤ K₃)
    {ρ₁ ρ₂ : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (lam : ℝ)
    (hm : ∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ), u ∈ historyDomain D n →
      -((1 - ρ₂) * (ρ₁ / ρ₂)) • ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
        (1 - ρ₁ / ρ₂) • coordGrad L (u 0) ∈ M) :
    IsMemoryDecaying D (lionKF K L ρ₁ ρ₂ lam) := by
  rw [isMemoryDecaying_def]
  refine ⟨hD_open, hD_conv,
    fun n ↦ contDiffOn_lionKF hD_open hL hM_open hK ρ₁ ρ₂ lam n (hm n), ?_⟩
  obtain ⟨C, _, hb⟩ := lionK_hasMemoryDecayBounds hD_open hD_bdd hL hG₂ hG₃ hM_open
    hK hK₁ hK₂ hK₃ hρ₂₀ hρ₂₁ lam hm
  exact ⟨C, _, _, hb⟩

/-- Explicit one-step formula for the Lion-`K` memoryless iteration (`momentum.tex:1178`). -/
theorem lionK_memorylessIter_succ (K L : (Fin d → ℝ) → ℝ)
    {ρ₁ ρ₂ : ℝ} (hρ₂ : ρ₂ ≠ 0) (lam h : ℝ) (θ₀ : Fin d → ℝ) (n : ℕ) (r : Fin d) :
    memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ (n + 1) r =
      (1 - lam * h) * memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n r -
        h * (-coordPartial K (-(1 - ρ₁ * ρ₂ ^ n) •
            coordGrad L (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n)) r +
          correctionTerm (lionKF K L ρ₁ ρ₂ lam) h n
            (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n) r) := by
  rw [memorylessIter_succ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    lionKF_constHistory K L hρ₂ lam n]
  ring

/-- **Lemma I.3 (`momentum.tex:1175-1184`)**: application of `cor:global-error`
(`global_memoryless_error_bound`) to Lion-`K` (`ex:lion-K`), with explicit memoryless update
(`momentum.tex:1178-1180`). -/
theorem lionK_global_error_bound {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    (hL : ContDiffOn ℝ 3 L D)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    (hM_open : IsOpen M) (hK : ContDiffOn ℝ 3 K M)
    (hK₁ : ∃ K₁ : ℝ, ∀ m ∈ M, ∀ i : Fin d, |coordPartial K m i| ≤ K₁)
    (hK₂ : ∃ K₂ : ℝ, ∀ m ∈ M, ∀ i j : Fin d, |coordHess K m i j| ≤ K₂)
    (hK₃ : ∃ K₃ : ℝ, ∀ m ∈ M, ∀ i j k : Fin d,
      |coordPartial (fun y ↦ coordHess K y i j) m k| ≤ K₃)
    {ρ₁ ρ₂ : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (lam : ℝ)
    (hm : ∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ), u ∈ historyDomain D n →
      -((1 - ρ₂) * (ρ₁ / ρ₂)) • ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
        (1 - ρ₁ / ρ₂) • coordGrad L (u 0) ∈ M)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin d → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        memoryIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n ∈ D ∧
        memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n ∈ D) →
      ((∀ n ≤ Nat.floor (T / h),
        ‖memoryIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n -
          memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n‖ ≤ C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n -
          memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n‖) ≤ C₂ * h ^ 2) ∧
      (∀ n ≤ Nat.floor (T / h), ∀ r : Fin d,
        memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ (n + 1) r =
          (1 - lam * h) * memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n r -
            h * (-coordPartial K (-(1 - ρ₁ * ρ₂ ^ n) •
                coordGrad L (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n)) r +
              h * ρ₁ * (1 - ρ₂) *
                ∑ i : Fin d, ∑ j : Fin d,
                  coordHess K (-(1 - ρ₁ * ρ₂ ^ n) •
                      coordGrad L (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n)) j r *
                    coordHess L (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n) i j *
                    ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) *
                      ∑ s ∈ Finset.Ico (n - k) n,
                        (-coordPartial K (-(1 - ρ₁ * ρ₂ ^ s) •
                            coordGrad L (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n)) i +
                          lam * memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n i))) := by
  have hDec := lionK_isMemoryDecaying hD_open hD_conv hD_bdd hL hG₂ hG₃ hM_open
    hK hK₁ hK₂ hK₃ hρ₂₀ hρ₂₁ lam hm
  obtain ⟨C₂, hC₂, hBd⟩ := global_memoryless_error_bound hDec hT
  refine ⟨C₂, hC₂, fun h hh θ₀ hmem ↦ ⟨hBd h hh θ₀ hmem, fun n hn r ↦ ?_⟩⟩
  have hconst : constHistory n (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n) ∈
      historyDomain D n :=
    (constHistory_mem_historyDomain_iff D n _).mpr (hmem n hn).2
  have hm_n : -(1 - ρ₁ * ρ₂ ^ n) •
      coordGrad L (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n) ∈ M := by
    have := hm n (constHistory n (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n)) hconst
    rw [show -((1 - ρ₂) * (ρ₁ / ρ₂)) • ∑ k : Fin (n + 1), (ρ₂ ^ k.1) •
        coordGrad L (constHistory n (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n) k) -
        (1 - ρ₁ / ρ₂) • coordGrad L
          (constHistory n (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n) 0) =
        lionMomArg L ρ₁ ρ₂ n (constHistory n (memorylessIter (lionKF K L ρ₁ ρ₂ lam) h θ₀ n))
      from rfl, lionMomArg_constHistory L hρ₂₀.ne' n] at this
    exact this
  rw [lionK_memorylessIter_succ K L hρ₂₀.ne' lam h θ₀ n r,
    correctionTerm_lionKF hD_open (hL.of_le (by norm_num)) hM_open (hK.of_le (by norm_num))
      hρ₂₀.ne' lam h n (hmem n hn).2 hm_n r]

end LionDecayAndGlobal

/-! ### Uniform convergence of the Lion-`K` correction term (`momentum.tex:929-932, 1181-1220`)
-/

section LionUniformLimit

variable {d : ℕ}

private theorem abs_sub_le_norm_mul_of_segment {f : (Fin d → ℝ) → ℝ} {M : Set (Fin d → ℝ)}
    (hM : IsOpen M) (hf : ContDiffOn ℝ 1 f M) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ y ∈ M, ∀ i : Fin d, |coordPartial f y i| ≤ C)
    {a b : Fin d → ℝ} (hseg : segment ℝ a b ⊆ M) :
    |f b - f a| ≤ (d : ℝ) * C * ‖b - a‖ := by
  have hdiff : ∀ y ∈ segment ℝ a b, DifferentiableAt ℝ f y := fun y hy ↦
    (hf.contDiffAt (hM.mem_nhds (hseg hy))).differentiableAt one_ne_zero
  have hbound : ∀ y ∈ segment ℝ a b, ‖fderiv ℝ f y‖ ≤ (d : ℝ) * C := fun y hy ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg d) hC₀) fun v ↦ ?_
    rw [fderiv_apply_eq_sum_coordPartial, Real.norm_eq_abs]
    have hsum : |∑ i : Fin d, v i * coordPartial f y i| ≤ (d : ℝ) * (‖v‖ * C) :=
      abs_sum_fin_le_const fun i ↦ by
        rw [abs_mul]
        have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        exact mul_le_mul hvi (hC y (hseg hy) i) (abs_nonneg _) (norm_nonneg _)
    linarith
  simpa [Real.norm_eq_abs] using (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)

private theorem lionK_seg_diff {L : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ} {G₁ : ℝ} (hG₁₀ : 0 ≤ G₁)
    (hG₁ : ∀ i : Fin d, |coordPartial L θ i| ≤ G₁) {ρ₁ ρ₂ : ℝ} (hρ₂₀ : 0 < ρ₂) (s : ℕ) :
    ‖(-coordGrad L θ) - (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ)‖ ≤ |ρ₁| * G₁ * ρ₂ ^ s := by
  have heq : (-coordGrad L θ) - (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) =
      -(ρ₁ * ρ₂ ^ s) • coordGrad L θ := by ext p; simp; ring
  have hgrad : ‖coordGrad L θ‖ ≤ G₁ := (pi_norm_le_iff_of_nonneg hG₁₀).mpr fun p ↦ by
    rw [Real.norm_eq_abs, coordGrad_apply]; exact hG₁ p
  rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, abs_of_pos hρ₂₀]
  calc |ρ₁| * ρ₂ ^ s * ‖coordGrad L θ‖ ≤ |ρ₁| * ρ₂ ^ s * G₁ :=
      mul_le_mul_of_nonneg_left hgrad (by positivity)
    _ = |ρ₁| * G₁ * ρ₂ ^ s := by ring

private theorem lionK_delta_B {K L : (Fin d → ℝ) → ℝ} {M : Set (Fin d → ℝ)}
    (hM_open : IsOpen M) (hK : ContDiffOn ℝ 3 K M) {K₂ G₁ : ℝ} (hK₂₀ : 0 ≤ K₂) (hG₁₀ : 0 ≤ G₁)
    (hK₂ : ∀ m ∈ M, ∀ i j : Fin d, |coordHess K m i j| ≤ K₂)
    {ρ₁ ρ₂ lam : ℝ} (hρ₂₀ : 0 < ρ₂) {θ : Fin d → ℝ}
    (hG₁ : ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    {s : ℕ} (hseg : segment ℝ (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) (-coordGrad L θ) ⊆ M)
    (i : Fin d) :
    |(-coordPartial K (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) i + lam * θ i) -
      (-coordPartial K (-coordGrad L θ) i + lam * θ i)| ≤
      ((d : ℝ) * K₂ * |ρ₁| * G₁) * ρ₂ ^ s := by
  rw [show (-coordPartial K (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) i + lam * θ i) -
      (-coordPartial K (-coordGrad L θ) i + lam * θ i) =
      coordPartial K (-coordGrad L θ) i -
        coordPartial K (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) i by ring]
  have hK2 : ContDiffOn ℝ 2 K M := hK.of_le (by norm_num)
  have hK_c1 : ContDiffOn ℝ 1 (fun y ↦ coordPartial K y i) M :=
    (contDiffOn_coordPartial hM_open hK i).of_le (by norm_num)
  have hmvt := abs_sub_le_norm_mul_of_segment hM_open hK_c1 hK₂₀
    (fun y hy q ↦ by
      rw [coordPartial_def,
        fderiv_coordPartial_eq_coordHess (hK2.contDiffAt (hM_open.mem_nhds hy)) i q]
      exact hK₂ y hy i q) hseg
  calc |coordPartial K (-coordGrad L θ) i -
        coordPartial K (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) i|
      ≤ (d : ℝ) * K₂ * ‖(-coordGrad L θ) - (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ)‖ := hmvt
    _ ≤ (d : ℝ) * K₂ * (|ρ₁| * G₁ * ρ₂ ^ s) :=
        mul_le_mul_of_nonneg_left (lionK_seg_diff hG₁₀ hG₁ hρ₂₀ s) (by positivity)
    _ = ((d : ℝ) * K₂ * |ρ₁| * G₁) * ρ₂ ^ s := by ring

private theorem lionK_delta_H {K L : (Fin d → ℝ) → ℝ} {M : Set (Fin d → ℝ)}
    (hM_open : IsOpen M) (hK : ContDiffOn ℝ 3 K M) {K₃ G₁ : ℝ} (hK₃₀ : 0 ≤ K₃) (hG₁₀ : 0 ≤ G₁)
    (hK₃ : ∀ m ∈ M, ∀ i j k : Fin d, |coordPartial (fun y ↦ coordHess K y i j) m k| ≤ K₃)
    {ρ₁ ρ₂ : ℝ} (hρ₂₀ : 0 < ρ₂) {θ : Fin d → ℝ}
    (hG₁ : ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    {n : ℕ} (hseg : segment ℝ (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) (-coordGrad L θ) ⊆ M)
    (j r : Fin d) :
    |coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r -
      coordHess K (-coordGrad L θ) j r| ≤ ((d : ℝ) * K₃ * |ρ₁| * G₁) * ρ₂ ^ n := by
  have hmvt := abs_sub_le_norm_mul_of_segment hM_open (contDiffOn_coordHess hM_open hK j r) hK₃₀
    (fun y hy q ↦ hK₃ y hy j r q) hseg
  rw [abs_sub_comm] at hmvt
  calc |coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r -
        coordHess K (-coordGrad L θ) j r|
      ≤ (d : ℝ) * K₃ * ‖(-coordGrad L θ) - (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ)‖ := hmvt
    _ ≤ (d : ℝ) * K₃ * (|ρ₁| * G₁ * ρ₂ ^ n) :=
        mul_le_mul_of_nonneg_left (lionK_seg_diff hG₁₀ hG₁ hρ₂₀ n) (by positivity)
    _ = ((d : ℝ) * K₃ * |ρ₁| * G₁) * ρ₂ ^ n := by ring

private theorem lionK_errSeq_tendsto_zero {ρ₂ : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1)
    (C₁ C₂ C₃ : ℝ) :
    Tendsto (fun n : ℕ ↦
        C₁ * |(1 - ρ₂) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1)) - (1 - ρ₂)⁻¹| +
        C₂ * (∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, ρ₂ ^ s) +
        C₃ * ρ₂ ^ n) atTop (nhds 0) := by
  have h1ρ₂ : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂₁
  have hcoeff_eq : ∀ n : ℕ,
      (1 - ρ₂) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1) =
        (1 - (n + 1 : ℝ) * ρ₂ ^ n + (n : ℝ) * ρ₂ ^ (n + 1)) / (1 - ρ₂) := fun n ↦ by
    have hmul : ρ₂ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1) =
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [mul_left_comm, ← pow_succ', show k - 1 + 1 = k by omega]
    have hdiv : (1 - ρ₂) ^ 2 * ρ₂ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1) =
        ρ₂ * (1 - (n + 1 : ℝ) * ρ₂ ^ n + (n : ℝ) * ρ₂ ^ (n + 1)) := by
      calc (1 - ρ₂) ^ 2 * ρ₂ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1)
          = (1 - ρ₂) ^ 2 * (ρ₂ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1)) := by ring
        _ = (1 - ρ₂) ^ 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ k := by rw [hmul]
        _ = ρ₂ - (n + 1 : ℝ) * ρ₂ ^ (n + 1) + (n : ℝ) * ρ₂ ^ (n + 2) :=
            sum_Icc_coe_mul_pow_eq ρ₂ n
        _ = ρ₂ * (1 - (n + 1 : ℝ) * ρ₂ ^ n + (n : ℝ) * ρ₂ ^ (n + 1)) := by
            rw [pow_succ' ρ₂ n, pow_succ' ρ₂ (n + 1)]; ring
    field_simp [hρ₂₀.ne', h1ρ₂.ne'] at hdiv ⊢; linarith
  have hρ_norm : ‖ρ₂‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hρ₂₀] using hρ₂₁
  have hp0 : Tendsto (fun n : ℕ ↦ ρ₂ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hρ_norm
  have hnp0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ₂ ^ n) atTop (nhds 0) :=
    tendsto_nat_mul_pow_zero hρ₂₀.le hρ₂₁
  have hcoeff_lim :
      Tendsto (fun n : ℕ ↦ (1 - ρ₂) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1))
        atTop (nhds (1 - ρ₂)⁻¹) := by
    simp_rw [hcoeff_eq]
    have hnum : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) * ρ₂ ^ n + ρ₂ ^ n) + ρ₂ * ((n : ℝ) * ρ₂ ^ n))
        atTop (nhds (1 - (0 + 0) + ρ₂ * 0)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hnp0.add hp0)).add
        ((tendsto_const_nhds (x := ρ₂)).mul hnp0)
    have hdiv := hnum.div_const (1 - ρ₂)
    rw [show (fun n : ℕ ↦ (1 - (n + 1 : ℝ) * ρ₂ ^ n + (n : ℝ) * ρ₂ ^ (n + 1)) / (1 - ρ₂)) =
        fun (n : ℕ) ↦ (1 - ((n : ℝ) * ρ₂ ^ n + ρ₂ ^ n) + ρ₂ * ((n : ℝ) * ρ₂ ^ n)) / (1 - ρ₂) by
      ext n; rw [pow_succ']; ring]
    convert hdiv using 1
    rw [add_zero, sub_zero, mul_zero, add_zero, div_eq_mul_inv, one_mul]
  have ha_sum : Summable (fun k : ℕ ↦ |ρ₂ ^ (k - 1)|) :=
    (summable_nat_add_iff 1).mp
      (by simpa [abs_of_pos hρ₂₀] using summable_geometric_of_lt_one hρ₂₀.le hρ₂₁)
  have hb_sum : Summable (fun s : ℕ ↦ |ρ₂ ^ s|) := by
    simpa [abs_of_pos hρ₂₀] using summable_geometric_of_lt_one hρ₂₀.le hρ₂₁
  have htail := tendsto_sum_sum_sub_zero ha_sum hb_sum
  have h1 := tendsto_const_nhds.mul (a := C₁)
    (by simpa using (hcoeff_lim.sub (tendsto_const_nhds (x := (1 - ρ₂)⁻¹))).abs)
  have h2 := tendsto_const_nhds.mul (a := C₂) htail
  have h3 := tendsto_const_nhds.mul (a := C₃) hp0
  simpa using (h1.add h2).add h3

private theorem lionK_pointwise_err_bd {K L : (Fin d → ℝ) → ℝ} {M : Set (Fin d → ℝ)}
    {K₁ K₂ G₂ R_D ρ₁ ρ₂ lam h C_B C_H : ℝ} {n : ℕ} {r : Fin d}
    (hρ₂₀ : 0 < ρ₂) (h1ρ₂ : 0 < 1 - ρ₂) (hK₂₀ : 0 ≤ K₂) (hG₂₀ : 0 ≤ G₂)
    (hC_B₀ : 0 ≤ C_B) (hC_H₀ : 0 ≤ C_H) (hCg₀ : 0 ≤ K₁ + |lam| * R_D)
    {θ : Fin d → ℝ} (hθ_bd : ∀ i : Fin d, |θ i| ≤ R_D)
    (hG₂ : ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hm_lim : -coordGrad L θ ∈ M) (hm_n : -(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ ∈ M)
    (hK₁ : ∀ m ∈ M, ∀ i : Fin d, |coordPartial K m i| ≤ K₁)
    (hK₂ : ∀ m ∈ M, ∀ i j : Fin d, |coordHess K m i j| ≤ K₂)
    (hδB : ∀ s : ℕ, ∀ i : Fin d,
      |(-coordPartial K (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) i + lam * θ i) -
        (-coordPartial K (-coordGrad L θ) i + lam * θ i)| ≤ C_B * ρ₂ ^ s)
    (hδH : ∀ j : Fin d,
      |coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r -
        coordHess K (-coordGrad L θ) j r| ≤ C_H * ρ₂ ^ n) :
    |(h * ρ₁ * (1 - ρ₂) * ∑ i : Fin d, ∑ j : Fin d,
          coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r * coordHess L θ i j *
            ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n,
              (-coordPartial K (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) i + lam * θ i)) -
        (h * (ρ₁ / (1 - ρ₂)) * ∑ i : Fin d, ∑ j : Fin d,
          coordHess K (-coordGrad L θ) j r * coordHess L θ i j *
            (-coordPartial K (-coordGrad L θ) i + lam * θ i))| ≤
      (|h| * (d : ℝ) * (d : ℝ) * (K₂ * G₂ * (|ρ₁| * (K₁ + |lam| * R_D)))) *
          |(1 - ρ₂) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1)) - (1 - ρ₂)⁻¹| +
        (|h| * (d : ℝ) * (d : ℝ) * (K₂ * G₂ * (|ρ₁| * (1 - ρ₂) * C_B))) *
          (∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, ρ₂ ^ s) +
        (|h| * (d : ℝ) * (d : ℝ) * (C_H * G₂ * (|ρ₁| / (1 - ρ₂) * (K₁ + |lam| * R_D)))) *
          ρ₂ ^ n := by
  let g : Fin d → ℝ := fun i ↦ -coordPartial K (-coordGrad L θ) i + lam * θ i
  let gSeq : Fin d → ℕ → ℝ := fun i s ↦
    -coordPartial K (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) i + lam * θ i
  let S : Fin d → ℝ := fun i ↦
    ρ₁ * (1 - ρ₂) * ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, gSeq i s
  let S_lim : Fin d → ℝ := fun i ↦ (ρ₁ / (1 - ρ₂)) * g i
  let coeffSeq : ℝ := (1 - ρ₂) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1)
  let tailSeq : ℝ := ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, ρ₂ ^ s
  let C_g : ℝ := K₁ + |lam| * R_D
  let errS : ℝ := |ρ₁| * |coeffSeq - (1 - ρ₂)⁻¹| * C_g + |ρ₁| * (1 - ρ₂) * C_B * tailSeq
  have hg_bd : ∀ i, |g i| ≤ C_g := fun i ↦ by
    have h1 : |-coordPartial K (-coordGrad L θ) i| ≤ K₁ := by rw [abs_neg]; exact hK₁ _ hm_lim i
    have h2 : |lam * θ i| ≤ |lam| * R_D := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hθ_bd i) (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hS_diff : ∀ i, |S i - S_lim i| ≤ errS := fun i ↦ by
    have hsplit : (∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, gSeq i s) =
        (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1)) * g i +
        ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, (gSeq i s - g i) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hc : ∑ _s ∈ Finset.Ico (n - k) n, g i = (k : ℝ) * g i := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show n - (n - k) = k by omega]
      have hs_eq : ∑ s ∈ Finset.Ico (n - k) n, gSeq i s =
          (k : ℝ) * g i + ∑ s ∈ Finset.Ico (n - k) n, (gSeq i s - g i) := by
        rw [← hc, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs_eq]; ring
    have hrew : S i - S_lim i = ρ₁ * (coeffSeq - (1 - ρ₂)⁻¹) * g i +
        ρ₁ * (1 - ρ₂) * ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) *
          ∑ s ∈ Finset.Ico (n - k) n, (gSeq i s - g i) := by
      dsimp only [S, S_lim, coeffSeq]; rw [hsplit, div_eq_mul_inv]; ring
    have h1 : |ρ₁ * (coeffSeq - (1 - ρ₂)⁻¹) * g i| ≤ |ρ₁| * |coeffSeq - (1 - ρ₂)⁻¹| * C_g := by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hg_bd i) (by positivity)
    have htail_bd : |∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) *
        ∑ s ∈ Finset.Ico (n - k) n, (gSeq i s - g i)| ≤ C_B * tailSeq := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.Icc 1 n, |ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, (gSeq i s - g i)|
          ≤ ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, C_B * ρ₂ ^ s :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul, abs_pow, abs_of_pos hρ₂₀]
              exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun s _ ↦ hδB s i)) (pow_nonneg hρ₂₀.le _)
        _ = C_B * tailSeq := by
            dsimp only [tailSeq]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]; ring
    have h2 : |ρ₁ * (1 - ρ₂) * ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) *
        ∑ s ∈ Finset.Ico (n - k) n, (gSeq i s - g i)| ≤ |ρ₁| * (1 - ρ₂) * C_B * tailSeq := by
      rw [abs_mul, abs_mul, abs_of_pos h1ρ₂]
      linarith [mul_le_mul_of_nonneg_left htail_bd (mul_nonneg (abs_nonneg ρ₁) h1ρ₂.le)]
    rw [hrew]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hSlim_bd : ∀ i, |S_lim i| ≤ |ρ₁| / (1 - ρ₂) * C_g := fun i ↦ by
    dsimp only [S_lim]; rw [abs_mul, abs_div, abs_of_pos h1ρ₂]
    exact mul_le_mul_of_nonneg_left (hg_bd i) (by positivity)
  have hdiff :
      (h * ρ₁ * (1 - ρ₂) * ∑ i : Fin d, ∑ j : Fin d,
          coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r * coordHess L θ i j *
            ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, gSeq i s) -
        (h * (ρ₁ / (1 - ρ₂)) * ∑ i : Fin d, ∑ j : Fin d,
          coordHess K (-coordGrad L θ) j r * coordHess L θ i j * g i) =
      h * ∑ i : Fin d, ∑ j : Fin d,
        ((coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r -
            coordHess K (-coordGrad L θ) j r) * coordHess L θ i j * S_lim i +
          coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r * coordHess L θ i j *
            (S i - S_lim i)) := by
    rw [mul_assoc h ρ₁ (1 - ρ₂), mul_assoc h (ρ₁ * (1 - ρ₂)), mul_assoc h (ρ₁ / (1 - ρ₂)),
      ← mul_sub]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [S, S_lim]; ring
  rw [hdiff, abs_mul]
  have herr_nn : 0 ≤ errS := by
    have ht : 0 ≤ tailSeq := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg hρ₂₀.le _) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ₂₀.le _)
    exact add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hCg₀)
      (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) h1ρ₂.le) hC_B₀) ht)
  have hsum_ij : |∑ i : Fin d, ∑ j : Fin d,
      ((coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r -
          coordHess K (-coordGrad L θ) j r) * coordHess L θ i j * S_lim i +
        coordHess K (-(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ) j r * coordHess L θ i j *
          (S i - S_lim i))| ≤
      (d : ℝ) * ((d : ℝ) * (C_H * ρ₂ ^ n * G₂ * (|ρ₁| / (1 - ρ₂) * C_g) + K₂ * G₂ * errS)) :=
    abs_sum_fin_le_const fun i ↦ abs_sum_fin_le_const fun j ↦ by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul]; have := hδH j; have := hG₂ i j; have := hSlim_bd i; gcongr
      · rw [abs_mul, abs_mul]; have := hK₂ _ hm_n j r; have := hG₂ i j; have := hS_diff i; gcongr
  calc |h| * |∑ i : Fin d, ∑ j : Fin d, _|
      ≤ |h| * ((d : ℝ) * ((d : ℝ) *
          (C_H * ρ₂ ^ n * G₂ * (|ρ₁| / (1 - ρ₂) * C_g) + K₂ * G₂ * errS))) :=
          mul_le_mul_of_nonneg_left hsum_ij (abs_nonneg _)
    _ = _ := by dsimp only [errS, C_g, coeffSeq, tailSeq]; ring

/-- Uniform convergence over `θ ∈ D` of `correctionTerm (lionKF K L ρ₁ ρ₂ lam) h n θ r` to
the asymptotic Lion-`K` correction (`momentum.tex:931, 1181-1183, 1202-1220`). -/
theorem lionK_correctionTerm_uniform_tendsto {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hL : ContDiffOn ℝ 2 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hM_open : IsOpen M) (hK : ContDiffOn ℝ 3 K M)
    (hK₁ : ∃ K₁ : ℝ, ∀ m ∈ M, ∀ i : Fin d, |coordPartial K m i| ≤ K₁)
    (hK₂ : ∃ K₂ : ℝ, ∀ m ∈ M, ∀ i j : Fin d, |coordHess K m i j| ≤ K₂)
    (hK₃ : ∃ K₃ : ℝ, ∀ m ∈ M, ∀ i j k : Fin d,
      |coordPartial (fun y ↦ coordHess K y i j) m k| ≤ K₃)
    {ρ₁ ρ₂ : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (lam h : ℝ)
    (hm_seg : ∀ θ ∈ D, -coordGrad L θ ∈ M ∧
      ∀ s : ℕ, segment ℝ (-(1 - ρ₁ * ρ₂ ^ s) • coordGrad L θ) (-coordGrad L θ) ⊆ M)
    (r : Fin d) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ D,
      |correctionTerm (lionKF K L ρ₁ ρ₂ lam) h n θ r -
        h * (ρ₁ / (1 - ρ₂)) * ∑ i : Fin d, ∑ j : Fin d,
          coordHess K (-coordGrad L θ) j r * coordHess L θ i j *
            (-coordPartial K (-coordGrad L θ) i + lam * θ i)| < ε := by
  rcases exists_pi_bound_of_isBounded hD_bdd with ⟨R_D, hRD₀, hD_bd⟩
  rcases hG₁ with ⟨G₁', hG₁'⟩; rcases hG₂ with ⟨G₂', hG₂'⟩
  rcases hK₁ with ⟨K₁', hK₁'⟩; rcases hK₂ with ⟨K₂', hK₂'⟩; rcases hK₃ with ⟨K₃', hK₃'⟩
  let G₁ := max G₁' 0; let G₂ := max G₂' 0
  let K₁ := max K₁' 0; let K₂ := max K₂' 0; let K₃ := max K₃' 0
  have hG₁_nn : 0 ≤ G₁ := le_max_right _ _
  have hG₂_nn : 0 ≤ G₂ := le_max_right _ _
  have hK₁_nn : 0 ≤ K₁ := le_max_right _ _
  have hK₂_nn : 0 ≤ K₂ := le_max_right _ _
  have hK₃_nn : 0 ≤ K₃ := le_max_right _ _
  have hG₁ : ∀ θ ∈ D, ∀ i, |coordPartial L θ i| ≤ G₁ := fun θ hθ i ↦
    (hG₁' θ hθ i).trans (le_max_left _ _)
  have hG₂ : ∀ θ ∈ D, ∀ i j, |coordHess L θ i j| ≤ G₂ := fun θ hθ i j ↦
    (hG₂' θ hθ i j).trans (le_max_left _ _)
  have hK₁ : ∀ m ∈ M, ∀ i, |coordPartial K m i| ≤ K₁ := fun m hm' i ↦
    (hK₁' m hm' i).trans (le_max_left _ _)
  have hK₂ : ∀ m ∈ M, ∀ i j, |coordHess K m i j| ≤ K₂ := fun m hm' i j ↦
    (hK₂' m hm' i j).trans (le_max_left _ _)
  have hK₃ : ∀ m ∈ M, ∀ i j k, |coordPartial (fun y ↦ coordHess K y i j) m k| ≤ K₃ :=
    fun m hm' i j k ↦ (hK₃' m hm' i j k).trans (le_max_left _ _)
  let C_B : ℝ := (d : ℝ) * K₂ * |ρ₁| * G₁
  let C_H : ℝ := (d : ℝ) * K₃ * |ρ₁| * G₁
  let c₁ : ℝ := |h| * (d : ℝ) * (d : ℝ) * (K₂ * G₂ * (|ρ₁| * (K₁ + |lam| * R_D)))
  let c₂ : ℝ := |h| * (d : ℝ) * (d : ℝ) * (K₂ * G₂ * (|ρ₁| * (1 - ρ₂) * C_B))
  let c₃ : ℝ := |h| * (d : ℝ) * (d : ℝ) * (C_H * G₂ * (|ρ₁| / (1 - ρ₂) * (K₁ + |lam| * R_D)))
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (lionK_errSeq_tendsto_zero hρ₂₀ hρ₂₁ c₁ c₂ c₃) ε hε
  refine ⟨N, fun n hn θ hθ ↦ ?_⟩
  have hm_n : -(1 - ρ₁ * ρ₂ ^ n) • coordGrad L θ ∈ M :=
    (hm_seg θ hθ).2 n (left_mem_segment ℝ _ _)
  rw [correctionTerm_lionKF hD_open hL hM_open (hK.of_le (by norm_num))
    hρ₂₀.ne' lam h n hθ hm_n r]
  have hpt := lionK_pointwise_err_bd (r := r) (n := n) (h := h) (lam := lam)
    hρ₂₀ (sub_pos.mpr hρ₂₁) hK₂_nn hG₂_nn (by positivity) (by positivity)
    (add_nonneg hK₁_nn (mul_nonneg (abs_nonneg _) hRD₀)) (hD_bd θ hθ) (hG₂ θ hθ)
    (hm_seg θ hθ).1 hm_n hK₁ hK₂
    (fun s i ↦ lionK_delta_B hM_open hK hK₂_nn hG₁_nn hK₂ hρ₂₀ (hG₁ θ hθ)
      ((hm_seg θ hθ).2 s) i)
    (fun j ↦ lionK_delta_H hM_open hK hK₃_nn hG₁_nn hK₃ hρ₂₀ (hG₁ θ hθ)
      ((hm_seg θ hθ).2 n) j r)
  have hdist := hN n hn
  have herr_nn : 0 ≤
      c₁ * |(1 - ρ₂) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1)) - (1 - ρ₂)⁻¹| +
      c₂ * (∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) * ∑ s ∈ Finset.Ico (n - k) n, ρ₂ ^ s) +
      c₃ * ρ₂ ^ n := by
    have ht_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ (k - 1) *
        ∑ s ∈ Finset.Ico (n - k) n, ρ₂ ^ s := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg hρ₂₀.le _) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ₂₀.le _)
    have hc1 : 0 ≤ c₁ := by dsimp only [c₁]; positivity
    have hc2 : 0 ≤ c₂ := by
      dsimp only [c₂, C_B]; have : 0 ≤ 1 - ρ₂ := (sub_pos.mpr hρ₂₁).le; positivity
    have hc3 : 0 ≤ c₃ := by
      dsimp only [c₃, C_H]; have : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂₁; positivity
    exact add_nonneg (add_nonneg (mul_nonneg hc1 (abs_nonneg _)) (mul_nonneg hc2 ht_nn))
      (mul_nonneg hc3 (pow_nonneg hρ₂₀.le _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at hdist
  exact hpt.trans_lt hdist

end LionUniformLimit

end Papers.arxiv_2502_02132
