module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2504_05850.PropagatorConvolution

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Regularization
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Propagator Identities, Transition Matrices, Fourier Transforms, and Green's Identities

Formalizes the analytic propagator identities from Section 2 (`gft2.tex:315--398`) and Section 8
(`gft2.tex:930--935, 1338--1474`) of `arXiv:2504.05850v2`:

1. Homogeneous scaling and edge weight `propagatorWeight` (`gft2.tex:315--318`).
2. Numerator-to-differential transition expansion and diagonal entries `propagatorTransitionDiag`
   for $T^k_\nu$, matching $T^0_\nu$, $T^1_\nu$, $T^2_\nu$ (`\label{ex1}`, `gft2.tex:373--393`).
3. Momentum-space Fourier transform of Riesz and spin-$k$ propagators (`gft2.tex:328--334`).
4. Euclidean Laplacian Green's identity (`\label{Qdelta}`, `gft2.tex:360, 932`).
5. Iterated $(k + 1)$-edge scalar weight-1 chain (`\label{eqappendk}`, `gft2.tex:1409--1463`) and
   log-divergent convolution and $\epsilon$-expansion (`gft2.tex:1344, 1348`).

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), lines 315--398,
930--935, 1338--1352, and 1389--1474.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Topology ENNReal FourierTransform LineDeriv Nat Laplacian
  Gradient ContDiff Distributions
open MeasureTheory Real Set

namespace Papers.arxiv_2504_05850

/-! ### 1. Edge Weight and Homogeneous Scaling -/

/-- The propagator edge weight of $Q^\alpha_\nu$ and $Q_{\nu;\alpha}$ (`gft2.tex:317`). -/
def propagatorWeight (ν : ℝ) : ℝ := ν

/-- Unfolding `propagatorWeight`. -/
theorem propagatorWeight_def (ν : ℝ) : propagatorWeight ν = ν := rfl

private lemma rpow_sq_mul {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ 2) ^ s = a ^ (2 * s) := by
  rw [← rpow_natCast a 2, ← rpow_mul ha]; push_cast; rfl

private lemma one_div_sq_rpow {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (1 / a ^ 2) ^ s = a ^ (-2 * s) := by
  rw [one_div, inv_rpow (sq_nonneg a), ← rpow_neg (sq_nonneg a), rpow_sq_mul ha]; ring_nf

private lemma ae_ne_es {D : ℕ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin D)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin D), y ≠ x := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  rw [ae_iff]
  have hset : ({y : EuclideanSpace ℝ (Fin D) | ¬y ≠ x} : Set (EuclideanSpace ℝ (Fin D))) = {x} :=
    Set.ext fun _ ↦ not_not
  have hmp := (PiLp.volume_preserving_toLp (Fin D)).measure_preimage
    (s := ({x} : Set (EuclideanSpace ℝ (Fin D)))) (measurableSet_singleton x).nullMeasurableSet
  rw [hset, ← hmp,
    show (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) ⁻¹' {x} = {x.ofLp} from
      Set.ext fun u ↦ by simp [WithLp.ext_iff],
    measure_singleton]

private lemma norm_sub_rpow_contDiffAt {D : ℕ} {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y)
    (p : ℝ) : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u - x‖ ^ p) y :=
  ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxy.symm)).rpow_const_of_ne
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))

/-- Homogeneous scaling of the numerator propagator (`gft2.tex:315`):
$Q^\alpha_\nu(tx, ty) = t^{-2\lambda\nu} Q^\alpha_\nu(x, y)$ for $t > 0$. -/
theorem numPropagator_smul (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin D)) :
    numPropagator D ν α (t • x) (t • y) =
      t ^ (-2 * lambdaDim D * ν) * numPropagator D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have htxy : t • x ≠ t • y := fun h ↦ hxy (smul_right_injective _ ht.ne' h)
  rw [numPropagator_of_ne D ν α htxy, numPropagator_of_ne D ν α hxy]
  have hcoord : (∏ i : Fin k, ((t • y) (α i) - (t • x) (α i))) =
      t ^ k * ∏ i : Fin k, (y (α i) - x (α i)) := by
    simp [PiLp.smul_apply, smul_eq_mul, ← mul_sub, Finset.prod_mul_distrib]
  have hnorm : ‖t • y - t • x‖ = t * ‖y - x‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
  rw [hcoord, hnorm, Real.mul_rpow ht.le (norm_nonneg _), ← mul_assoc, mul_right_comm (t ^ k),
    ← Real.rpow_natCast t k, ← mul_assoc, ← Real.rpow_add ht]
  congr 2; congr 1; ring

/-- Homogeneous scaling of the differential propagator (`gft2.tex:315`):
$Q_{\nu;\alpha}(tx, ty) = t^{-2\lambda\nu} Q_{\nu;\alpha}(x, y)$ for $t > 0$. -/
theorem diffPropagator_smul (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin D)) :
    diffPropagator D ν α (t • x) (t • y) =
      t ^ (-2 * lambdaDim D * ν) * diffPropagator D ν α x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have htxy : t • x ≠ t • y := fun h ↦ hxy (smul_right_injective _ ht.ne' h)
  rw [diffPropagator_of_ne D ν α htxy, diffPropagator_of_ne D ν α hxy]
  set p : ℝ := -(2 * lambdaDim D * ν - (k : ℝ))
  set m : Fin k → EuclideanSpace ℝ (Fin D) := fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)
  have hL : iteratedFDeriv ℝ k (fun u ↦ ‖t • u - t • x‖ ^ p) y m =
      t ^ k * iteratedFDeriv ℝ k (fun u ↦ ‖u - t • x‖ ^ p) (t • y) m := by
    simpa [smul_eq_mul] using congrArg (· m)
      (TauCeti.iteratedFDeriv_comp_const_smul_apply (fun u ↦ ‖u - t • x‖ ^ p) t y k)
  have hsf : (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖t • u - t • x‖ ^ p) =
      (t ^ p) • fun u ↦ ‖u - x‖ ^ p := by
    ext u; simp [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, mul_rpow ht.le (norm_nonneg _)]
  have hR : iteratedFDeriv ℝ k (fun u ↦ ‖t • u - t • x‖ ^ p) y m =
      t ^ p * iteratedFDeriv ℝ k (fun u ↦ ‖u - x‖ ^ p) y m := by
    rw [hsf, iteratedFDeriv_const_smul_apply (a := t ^ p)
      ((norm_sub_rpow_contDiffAt hxy p).of_le (by simp))]; rfl
  have hdiv : (t ^ k)⁻¹ * t ^ p = t ^ (-2 * lambdaDim D * ν) := by
    rw [← Real.rpow_natCast t k, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 1; simp only [p]; ring
  calc iteratedFDeriv ℝ k (fun u ↦ ‖u - t • x‖ ^ p) (t • y) m
      = (t ^ k)⁻¹ * iteratedFDeriv ℝ k (fun u ↦ ‖t • u - t • x‖ ^ p) y m := by
          rw [hL, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k ht.ne'), one_mul]
    _ = ((t ^ k)⁻¹ * t ^ p) * iteratedFDeriv ℝ k (fun u ↦ ‖u - x‖ ^ p) y m := by rw [hR]; ring
    _ = _ := by rw [hdiv]

/-! ### 2. Numerator-to-Differential Transition Matrix $T^k_\nu$ -/

/-- Formal transition sum for $Q_{\nu;\alpha}$ into numerator propagators with metric contractions:
each state of spin `k` maps into lower-spin numerator sums via `partial_numPropagator`
(`gft2.tex:373--380`). -/
inductive NumPropTerm (D : ℕ) where
  | mk : ℝ → (k : ℕ) → (Fin k → Fin D) → NumPropTerm D

/-- Evaluate a formal numerator-propagator linear combination at `(ν, x, y)`. -/
def evalNumPropTerms (D : ℕ) (ν : ℝ) (x y : EuclideanSpace ℝ (Fin D))
    (terms : List (NumPropTerm D)) : ℝ :=
  (terms.map fun ⟨c, _, β⟩ ↦ c * numPropagator D ν β x y).sum

/-- Recursive expansion of $Q_{\nu;\alpha}$ into numerator propagators via `\label{partialQ}`. -/
def diffToNumTerms (D : ℕ) : (k : ℕ) → ℝ → (Fin k → Fin D) → List (NumPropTerm D)
  | 0, _, _ => [⟨1, 0, Fin.elim0⟩]
  | k + 1, lam, α =>
    let prev := diffToNumTerms D k (lam - 1 / 2) (Fin.tail α)
    prev.flatMap fun ⟨c, m, β⟩ ↦
      ⟨c * (-(2 * lam - 1 + (m : ℝ))), m + 1, Fin.cons (α 0) β⟩ ::
        ((List.finRange m).map fun i ↦
          ⟨c * (if α 0 = β i then 1 else 0), m - 1, dropIndex i β⟩)

/-- Diagonal entries of the upper-triangular transition matrix $T^k_\nu$ (`gft2.tex:379`):
$(T^k_\nu)_{j, j} = (-2)^{k - 2j} \frac{\Gamma(\lambda\nu + k/2 - j)}{\Gamma(\lambda\nu - k/2 + j)}$
for $0 \le j \le \lfloor k / 2 \rfloor$. -/
def propagatorTransitionDiag (lam ν : ℝ) (k j : ℕ) : ℝ :=
  (-2 : ℝ) ^ (k - 2 * j) * Real.Gamma (lam * ν + (k : ℝ) / 2 - j) /
    Real.Gamma (lam * ν - (k : ℝ) / 2 + j)

/-- Unfolding `propagatorTransitionDiag`. -/
theorem propagatorTransitionDiag_def (lam ν : ℝ) (k j : ℕ) :
    propagatorTransitionDiag lam ν k j =
      (-2 : ℝ) ^ (k - 2 * j) * Real.Gamma (lam * ν + (k : ℝ) / 2 - j) /
        Real.Gamma (lam * ν - (k : ℝ) / 2 + j) := rfl

private lemma gamma_ratio_step : ∀ (n : ℕ) {a : ℝ},
    (∀ m : ℕ, m < n → a - (n : ℝ) / 2 + (m : ℝ) ≠ 0) → Real.Gamma (a - (n : ℝ) / 2) ≠ 0 →
    (-2 : ℝ) ^ n * Real.Gamma (a + (n : ℝ) / 2) / Real.Gamma (a - (n : ℝ) / 2) =
      ∏ m ∈ Finset.range n, (-(2 * a - (n : ℝ) + 2 * (m : ℝ))) := by
  intro n; induction n with
  | zero => intro a _ hbot; simp only [Nat.cast_zero, zero_div, add_zero, sub_zero] at hbot ⊢
            simp [div_self hbot]
  | succ n ih =>
    intro a hn hb
    have hih := ih (a := a - 1 / 2)
      (fun m hm ↦ by convert hn m (Nat.lt_succ_of_lt hm) using 1; push_cast; ring)
      (by convert hb using 2; push_cast; ring)
    have hne : a + (n : ℝ) / 2 - 1 / 2 ≠ 0 := by
      convert hn n (Nat.lt_succ_self n) using 1; push_cast; ring
    rw [show a + ((n + 1 : ℕ) : ℝ) / 2 = (a + (n : ℝ) / 2 - 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one hne, pow_succ, Finset.prod_range_succ,
      show ∏ m ∈ Finset.range n, (-(2 * a - ((n + 1 : ℕ) : ℝ) + 2 * (m : ℝ))) =
          ∏ m ∈ Finset.range n, (-(2 * (a - 1 / 2) - (n : ℝ) + 2 * (m : ℝ))) from
        Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring,
      ← hih, show (a - 1 / 2) + (n : ℝ) / 2 = a + (n : ℝ) / 2 - 1 / 2 by ring,
      show (a - 1 / 2) - (n : ℝ) / 2 = a - ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
      show -(2 * a - ((n + 1 : ℕ) : ℝ) + 2 * (n : ℝ)) = -2 * (a + (n : ℝ) / 2 - 1 / 2) by
        push_cast; ring]
    ring

private lemma fderiv_evalNumPropTerms {D : ℕ} (hD : D ≠ 2) (ν : ℝ) (x y : EuclideanSpace ℝ (Fin D))
    (hxy : x ≠ y) (β0 : Fin D) (terms : List (NumPropTerm D)) :
    fderiv ℝ (fun u ↦ evalNumPropTerms D ν x u terms) y (EuclideanSpace.single β0 (1 : ℝ)) =
      evalNumPropTerms D (ν + 1 / (2 * lambdaDim D)) x y
        (terms.flatMap fun ⟨c, m, β⟩ ↦
          ⟨c * (-(2 * lambdaDim D * ν + (m : ℝ))), m + 1, Fin.cons β0 β⟩ ::
            ((List.finRange m).map fun i ↦
              ⟨c * (if β0 = β i then 1 else 0), m - 1, dropIndex i β⟩)) := by
  have hdiff1 : ∀ {r : ℕ} (γ : Fin r → Fin D), DifferentiableAt ℝ (numPropagator D ν γ x) y :=
    fun {r} γ ↦ DifferentiableAt.congr_of_eventuallyEq
      (((HasFDerivAt.finsetProd fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (γ i)).hasFDerivAt.sub_const
        _).differentiableAt).mul ((norm_sub_rpow_contDiffAt hxy _).differentiableAt (by simp)))
      (Filter.Eventually.mono (isOpen_ne.mem_nhds hxy.symm)
        fun u hu ↦ numPropagator_of_ne D ν γ (Ne.symm hu))
  have hdiff : ∀ ts : List (NumPropTerm D), DifferentiableAt ℝ (evalNumPropTerms D ν x · ts) y := by
    intro ts; induction ts with
    | nil => simp [evalNumPropTerms]
    | cons hd tl ih =>
      rcases hd with ⟨c, _, γ⟩
      exact (((hdiff1 γ).const_mul c).add ih).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp [evalNumPropTerms])
  induction terms with
  | nil => simp [evalNumPropTerms]
  | cons hd tl ih =>
    rcases hd with ⟨c, m, β⟩
    have hf : (fun u ↦ evalNumPropTerms D ν x u (⟨c, m, β⟩ :: tl)) =
        fun u ↦ c * numPropagator D ν β x u + evalNumPropTerms D ν x u tl :=
      funext fun u ↦ by simp [evalNumPropTerms]
    rw [hf, fderiv_fun_add ((hdiff1 β).const_mul c) (hdiff tl), add_apply,
      fderiv_const_mul (hdiff1 β), smul_apply, smul_eq_mul, ih, partial_numPropagator hD ν β β0 hxy]
    have hsum : ((List.finRange m).map fun i ↦ c * (if β0 = β i then (1 : ℝ) else 0) *
          numPropagator D (ν + 1 / (2 * lambdaDim D)) (dropIndex i β) x y).sum =
        c * ∑ i : Fin m, (if β0 = β i then (1 : ℝ) else 0) *
          numPropagator D (ν + 1 / (2 * lambdaDim D)) (dropIndex i β) x y := by
      rw [← Fin.sum_univ_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [evalNumPropTerms, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_map, Function.comp_def, List.sum_cons] at ih ⊢
    rw [hsum]; ring

/-- Expansion of `diffPropagator D ν α x y` into numerator propagators via `\label{partialQ}`. -/
theorem diffPropagator_eq_evalNumPropTerms {D : ℕ} (hD : D ≠ 2) (ν : ℝ) :
    ∀ (k : ℕ) (α : Fin k → Fin D) {x y : EuclideanSpace ℝ (Fin D)}, x ≠ y →
      diffPropagator D ν α x y =
        evalNumPropTerms D ν x y (diffToNumTerms D k (lambdaDim D * ν) α) := by
  intro k; induction k generalizing ν with
  | zero =>
    intro α x y _; obtain rfl : α = Fin.elim0 := Subsingleton.elim α Fin.elim0
    simp [diffPropagator_zero, evalNumPropTerms, diffToNumTerms]
  | succ k ih =>
    intro α x y hxy
    have hlam : lambdaDim D ≠ 0 := lambdaDim_ne_zero hD
    have harg : lambdaDim D * (ν - 1 / (2 * lambdaDim D)) = lambdaDim D * ν - 1 / 2 := by
      field_simp
    have hnhds : ∀ᶠ u in 𝓝 y,
        diffPropagator D (ν - 1 / (2 * lambdaDim D)) (Fin.tail α) x u =
          evalNumPropTerms D (ν - 1 / (2 * lambdaDim D)) x u
            (diffToNumTerms D k (lambdaDim D * ν - 1 / 2) (Fin.tail α)) := by
      filter_upwards [isOpen_ne.mem_nhds hxy.symm] with u hu
      rw [← harg]; exact ih (ν - 1 / (2 * lambdaDim D)) (Fin.tail α) (Ne.symm hu)
    have hsucc : diffPropagator D ν α x y =
        fderiv ℝ (diffPropagator D (ν - 1 / (2 * lambdaDim D)) (Fin.tail α) x) y
          (EuclideanSpace.single (α 0) (1 : ℝ)) := by
      set p : ℝ := -(2 * lambdaDim D * ν - ((k + 1 : ℕ) : ℝ))
      have hp : -(2 * lambdaDim D * (ν - 1 / (2 * lambdaDim D)) - (k : ℝ)) = p := by
        simp only [p]; push_cast; field_simp; ring
      have hn : ∀ᶠ u in 𝓝 y, diffPropagator D (ν - 1 / (2 * lambdaDim D)) (Fin.tail α) x u =
          iteratedFDeriv ℝ k (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z - x‖ ^ p) u
            (fun i ↦ EuclideanSpace.single (Fin.tail α i) (1 : ℝ)) := by
        filter_upwards [isOpen_ne.mem_nhds hxy.symm] with u hu
        rw [diffPropagator_of_ne D _ (Fin.tail α) (Ne.symm hu), hp]
      rw [Filter.EventuallyEq.fderiv_eq hn, diffPropagator_of_ne D ν α hxy]
      have hvec : (fun i : Fin (k + 1) ↦ (EuclideanSpace.single (α i) (1 : ℝ) :
            EuclideanSpace ℝ (Fin D))) = Fin.cons (EuclideanSpace.single (α 0) (1 : ℝ))
              (fun i ↦ EuclideanSpace.single (Fin.tail α i) (1 : ℝ)) := by
        ext i j; cases i using Fin.cases <;> rfl
      have hfk : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun z ↦ ‖z - x‖ ^ p)) y :=
        ((norm_sub_rpow_contDiffAt hxy p).iteratedFDeriv_right (i := k)
          (m := (1 : WithTop ℕ∞)) (by simp)).differentiableAt one_ne_zero
      rw [hvec, hfk.iteratedFDeriv_succ_apply_left']; simp [Fin.tail_cons]
    rw [hsucc, Filter.EventuallyEq.fderiv_eq hnhds, fderiv_evalNumPropTerms hD _ x y hxy (α 0),
      show ν - 1 / (2 * lambdaDim D) + 1 / (2 * lambdaDim D) = ν by ring]
    simp only [diffToNumTerms]; congr 1
    refine List.flatMap_congr fun ⟨c, m, β⟩ _ ↦ ?_
    dsimp only; rw [show 2 * lambdaDim D * (ν - 1 / (2 * lambdaDim D)) + (m : ℝ) =
      2 * (lambdaDim D * ν) - 1 + (m : ℝ) by field_simp]

/-- Explicit closed form of the diagonal entries of $T^k_\nu$ (`gft2.tex:379`) in terms of
rising products, matching the recursive bootstrap factor from `\label{partialQ}`. -/
theorem propagatorTransitionDiag_eq_prod (lam ν : ℝ) (k j : ℕ) (hj : 2 * j ≤ k)
    (hnonpole : ∀ m : ℕ, m < k - 2 * j → lam * ν - ((k - 2 * j : ℕ) : ℝ) / 2 + (m : ℝ) ≠ 0)
    (hbot : Real.Gamma (lam * ν - (k : ℝ) / 2 + j) ≠ 0) :
    propagatorTransitionDiag lam ν k j =
      ∏ m ∈ Finset.range (k - 2 * j),
        (-(2 * lam * ν - ((k - 2 * j : ℕ) : ℝ) + 2 * (m : ℝ))) := by
  rw [propagatorTransitionDiag_def]
  have hc : ((k - 2 * j : ℕ) : ℝ) = (k : ℝ) - 2 * (j : ℝ) := by
    rw [Nat.cast_sub hj]; push_cast; ring
  have hb : lam * ν - (k : ℝ) / 2 + (j : ℝ) = lam * ν - ((k - 2 * j : ℕ) : ℝ) / 2 := by
    rw [hc]; ring
  rw [show lam * ν + (k : ℝ) / 2 - (j : ℝ) = lam * ν + ((k - 2 * j : ℕ) : ℝ) / 2 by
    rw [hc]; ring, hb]
  convert gamma_ratio_step (k - 2 * j) hnonpole (hb ▸ hbot) using 1
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- At $j = 0$, `(T^k_ν)_{0,0}` equals the leading uncontracted coefficient of `diffToNumTerms`. -/
theorem propagatorTransitionDiag_zero_eq_prod (lam ν : ℝ) (k : ℕ)
    (hnonpole : ∀ m : ℕ, m < k → lam * ν - (k : ℝ) / 2 + (m : ℝ) ≠ 0)
    (hbot : Real.Gamma (lam * ν - (k : ℝ) / 2) ≠ 0) :
    propagatorTransitionDiag lam ν k 0 =
      ∏ m ∈ Finset.range k, (-(2 * lam * ν - (k : ℝ) + 2 * (m : ℝ))) := by
  simpa using
    propagatorTransitionDiag_eq_prod lam ν k 0 (Nat.zero_le k) hnonpole (by simpa using hbot)

/-- Match with Example `\label{ex1}` (`gft2.tex:382`) for $k = 0$: $(T^0_\nu)_{0,0} = 1$. -/
theorem propagatorTransitionDiag_zero (lam ν : ℝ) (h0 : Real.Gamma (lam * ν) ≠ 0) :
    propagatorTransitionDiag lam ν 0 0 = 1 := by
  simp [propagatorTransitionDiag_def, div_self h0]

/-- Match with Example `\label{ex1}` (`gft2.tex:383`) for $k = 1$:
$(T^1_\nu)_{0,0} = -2\lambda\nu + 1$, matching `diffPropagator_one`. -/
theorem propagatorTransitionDiag_one (lam ν : ℝ)
    (h1 : lam * ν - 1 / 2 ≠ 0) (hbot : Real.Gamma (lam * ν - 1 / 2) ≠ 0) :
    propagatorTransitionDiag lam ν 1 0 = -2 * lam * ν + 1 := by
  rw [propagatorTransitionDiag_zero_eq_prod lam ν 1
    (fun m hm ↦ by obtain rfl := Nat.lt_one_iff.mp hm; simpa using h1)
    (by simpa using hbot), Finset.prod_range_one]; ring

/-- Match with Example `\label{ex1}` (`gft2.tex:386--391`) for $k = 2$:
$(T^2_\nu)_{0,0} = 4\lambda\nu(\lambda\nu - 1)$ and $(T^2_\nu)_{1,1} = 1$,
matching `diffPropagator_two`. -/
theorem propagatorTransitionDiag_two_zero (lam ν : ℝ)
    (h0 : lam * ν - 1 ≠ 0) (h1 : lam * ν ≠ 0) (hbot : Real.Gamma (lam * ν - 1) ≠ 0) :
    propagatorTransitionDiag lam ν 2 0 = 4 * lam * ν * (lam * ν - 1) := by
  rw [propagatorTransitionDiag_zero_eq_prod lam ν 2 (fun m hm ↦ by
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · simpa using h0
      · convert h1 using 1; ring)
    (by simpa using hbot), Finset.prod_range_succ, Finset.prod_range_one]; ring

/-- Second diagonal entry $(T^2_\nu)_{1,1} = 1$ in Example `\label{ex1}` (`gft2.tex:391`). -/
theorem propagatorTransitionDiag_two_one (lam ν : ℝ) (hbot : Real.Gamma (lam * ν) ≠ 0) :
    propagatorTransitionDiag lam ν 2 1 = 1 := by
  simpa using propagatorTransitionDiag_eq_prod lam ν 2 1 (by decide) (fun _ hm ↦ by simp at hm)
    (by simpa using hbot)

/-- The leading term of `diffToNumTerms D k (lam * ν) α` (head of the expansion) has
multi-index `α` and coefficient equal to `propagatorTransitionDiag lam ν k 0`. -/
theorem diffToNumTerms_head_eq (D : ℕ) (lam : ℝ) :
    ∀ (k : ℕ) (α : Fin k → Fin D),
      ∃ rest : List (NumPropTerm D),
        diffToNumTerms D k lam α =
          ⟨∏ m ∈ Finset.range k, (-(2 * lam - (k : ℝ) + 2 * (m : ℝ))), k, α⟩ :: rest := by
  intro k; induction k generalizing lam with
  | zero =>
    intro α; obtain rfl : α = Fin.elim0 := Subsingleton.elim α Fin.elim0
    exact ⟨[], by simp [diffToNumTerms]⟩
  | succ k ih =>
    intro α; obtain ⟨rest, hrest⟩ := ih (lam - 1 / 2) (Fin.tail α)
    have hcoeff : (∏ m ∈ Finset.range k, -(2 * (lam - 1 / 2) - (k : ℝ) + 2 * (m : ℝ))) *
          (-(2 * lam - 1 + (k : ℝ))) =
        ∏ m ∈ Finset.range (k + 1), -(2 * lam - ((k + 1 : ℕ) : ℝ) + 2 * (m : ℝ)) := by
      rw [Finset.prod_range_succ]
      congr 1
      · exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
      · push_cast; ring
    rw [diffToNumTerms, hrest, List.flatMap_cons, List.cons_append, Fin.cons_self_tail α, hcoeff]
    exact ⟨_, rfl⟩

/-! ### 3. Momentum-Space Fourier Transform (`gft2.tex:328--334`) -/

private lemma fourierInv_apply_eq_integral {D : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ) (w : EuclideanSpace ℝ (Fin D)) :
    (𝓕⁻ f : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ) w =
      ∫ x : EuclideanSpace ℝ (Fin D),
        Complex.exp (((2 * π * ⟪x, w⟫ : ℝ) : ℂ) * Complex.I) * f x := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']; simp only [smul_eq_mul]

private lemma integrable_norm_rpow_mul_schwartz {D : ℕ} {s : ℝ} (hs : -(D : ℝ) < s)
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin D) ↦ ((‖p‖ ^ s : ℝ) : ℂ) * ψ p) := by
  have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) : ℝ) < s := by
    simpa [finrank_euclideanSpace_fin] using hs
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin D) ↦ ‖p‖ ^ s * ‖ψ p‖) volume :=
    ((continuous_norm.measurable.pow_const s).mul ψ.continuous.norm.measurable).aestronglyMeasurable
  have hball : IntegrableOn (fun p : EuclideanSpace ℝ (Fin D) ↦ ‖p‖ ^ s * ‖ψ p‖)
      (Metric.ball 0 1) := by
    refine ((TauCeti.integrableOn_norm_rpow_ball hs').const_mul
      (SchwartzMap.seminorm ℂ 0 0 ψ)).mono' hmeas.restrict (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ ψ p)
      (rpow_nonneg (norm_nonneg p) s)
  have hcompl : IntegrableOn (fun p : EuclideanSpace ℝ (Fin D) ↦ ‖p‖ ^ s * ‖ψ p‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1)ᶜ := by
    have hi := ((SchwartzMap.integrable_one_add_norm_sq_rpow_mul_norm
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin D)))) (max s 0 / 2) ψ).const_mul
      (2 ^ (|s| / 2)))
    refine hi.integrableOn.mono' hmeas.restrict
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun p hp ↦ ?_)
    have hp1 : 1 ≤ ‖p‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hp
    have h1 : (1 + ‖p‖ ^ 2) ^ (s / 2) ≤ (1 + ‖p‖ ^ 2) ^ (max s 0 / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖p‖])
        (div_le_div_of_nonneg_right (le_max_left s 0) two_pos.le)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖p‖ ^ s * ‖ψ p‖
        ≤ (2 ^ (|s| / 2) * (1 + ‖p‖ ^ 2) ^ (s / 2)) * ‖ψ p‖ :=
          mul_le_mul_of_nonneg_right (TauCeti.norm_rpow_le_one_add_norm_sq_rpow hp1 s)
            (norm_nonneg _)
      _ ≤ 2 ^ (|s| / 2) * ((1 + ‖p‖ ^ 2) ^ (max s 0 / 2) * ‖ψ p‖) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (by positivity)
  have hu := hball.union hcompl
  rw [Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 |>.union_compl_self, integrableOn_univ] at hu
  refine hu.mono' ((Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const s)).mul ψ.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg p) s)]

/-- Scalar momentum-space Fourier transform (`gft2.tex:330--333`, $k = 0$):
for $D \ge 3$ ($\lambda = (D-2)/2$) and $0 < \mu < D / 2 = \lambda + 1$,
$\int_{\mathbb{R}^D} \|p\|^{-2\mu} (\int_{\mathbb{R}^D} e^{\mathrm{i}\langle x, p\rangle}
f(x)\,\mathrm{d}^D x) \frac{\mathrm{d}^D p}{2^D \pi^{D/2}} =
\frac{\Gamma(\lambda + 1 - \mu)}{4^\mu \Gamma(\mu)}
\int_{\mathbb{R}^D} Q^\emptyset_{1 + (1 - \mu)/\lambda}(0, x)\,f(x)\,\mathrm{d}^D x$. -/
theorem fourier_rieszPropagator_scalar {D : ℕ} (hD : 3 ≤ D) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < lambdaDim D + 1) (f : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ) :
    (∫ p : EuclideanSpace ℝ (Fin D),
        ((‖p‖ ^ (-2 * μ) : ℝ) : ℂ) *
          (∫ x : EuclideanSpace ℝ (Fin D),
            Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * f x)) /
        ((2 : ℂ) ^ D * ((π ^ ((D : ℝ) / 2) : ℝ) : ℂ)) =
      ((Real.Gamma (lambdaDim D + 1 - μ) / ((4 : ℝ) ^ μ * Real.Gamma μ) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin D),
          (numPropagator D (1 + (1 - μ) / lambdaDim D) Fin.elim0 0 x : ℂ) * f x := by
  have hDpos : 0 < D := by omega
  have hlam : 0 < lambdaDim D := lambdaDim_pos (by omega)
  have hDhalf : (D : ℝ) / 2 = lambdaDim D + 1 := by rw [← two_mul_lambdaDim_add_two D]; ring
  have hpi_pos : 0 < 2 * π := by positivity
  have hp_scale :
      (∫ p : EuclideanSpace ℝ (Fin D), ((‖p‖ ^ (-2 * μ) : ℝ) : ℂ) *
        (∫ x : EuclideanSpace ℝ (Fin D), Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * f x)) =
      (((2 * π) ^ D * (2 * π) ^ (-2 * μ) : ℝ) : ℂ) *
        ∫ w : EuclideanSpace ℝ (Fin D), ((‖w‖ ^ (-2 * μ) : ℝ) : ℂ) * (𝓕⁻ f) w := by
    let F : EuclideanSpace ℝ (Fin D) → ℂ := fun p ↦ ((‖p‖ ^ (-2 * μ) : ℝ) : ℂ) *
      (∫ x : EuclideanSpace ℝ (Fin D), Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * f x)
    have hsmul := Measure.integral_comp_smul_of_nonneg
      (volume : Measure (EuclideanSpace ℝ (Fin D))) F (2 * π) (hR := hpi_pos.le)
    rw [finrank_euclideanSpace_fin] at hsmul
    have hFe : ∀ w : EuclideanSpace ℝ (Fin D), F ((2 * π) • w) =
        (((2 * π) ^ (-2 * μ) : ℝ) : ℂ) * (((‖w‖ ^ (-2 * μ) : ℝ) : ℂ) * (𝓕⁻ f) w) := fun w ↦ by
      dsimp only [F]
      rw [norm_smul, Real.norm_of_nonneg hpi_pos.le, Real.mul_rpow hpi_pos.le (norm_nonneg w),
        fourierInv_apply_eq_integral]
      simp_rw [fun x : EuclideanSpace ℝ (Fin D) ↦ real_inner_smul_right x w (2 * π)]
      push_cast; ring
    simp_rw [hFe, integral_const_mul] at hsmul
    have hinv := congrArg (((2 * π) ^ D : ℝ) • ·) hsmul
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero D hpi_pos.ne'), one_smul, Complex.real_smul] at hinv
    push_cast at hinv ⊢; rw [← hinv]; ring
  have hprod_w : Integrable
      (Function.uncurry fun (w : EuclideanSpace ℝ (Fin D)) (t : ℝ) ↦
        ((t ^ (μ - 1) * Real.exp (-(‖w‖ ^ 2 * t)) : ℝ) : ℂ) * (𝓕⁻ f) w)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hsm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin D) × ℝ ↦
        ((p.2 ^ (μ - 1) * Real.exp (-(‖p.1‖ ^ 2 * p.2)) : ℝ) : ℂ) * (𝓕⁻ f) p.1) :=
      ((Complex.continuous_ofReal.measurable.comp (((measurable_snd.pow_const _).mul
        (Real.continuous_exp.measurable.comp (((continuous_norm.measurable.comp
          measurable_fst).pow_const 2).mul measurable_snd).neg)))).mul
        ((𝓕⁻ f).continuous.measurable.comp measurable_fst)).stronglyMeasurable
    refine (integrable_prod_iff hsm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_ne_es hDpos (0 : EuclideanSpace ℝ (Fin D))] with w hw
      exact ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hμ0
        (pow_pos (norm_pos_iff.mpr hw) 2)).integrable.ofReal.mul_const ((𝓕⁻ f) w)).congr
        (ae_of_all _ fun _ ↦ rfl)
    · refine ((integrable_norm_rpow_mul_schwartz (by linarith : -(D : ℝ) < -2 * μ)
          (𝓕⁻ f)).norm.const_mul (Real.Gamma μ)).norm.congr'
        hsm.norm.integral_prod_right.aestronglyMeasurable ?_
      filter_upwards [ae_ne_es hDpos (0 : EuclideanSpace ℝ (Fin D))] with w hw
      have hn : ∀ t ∈ Ioi (0 : ℝ),
          ‖((t ^ (μ - 1) * Real.exp (-(‖w‖ ^ 2 * t)) : ℝ) : ℂ) * (𝓕⁻ f) w‖ =
          (t ^ (μ - 1) * Real.exp (-(‖w‖ ^ 2 * t))) * ‖(𝓕⁻ f) w‖ := fun t (ht : 0 < t) ↦ by
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht.le _) (Real.exp_pos _).le)]
      have hRHS_n : (∫ t in Ioi (0 : ℝ),
          ‖((t ^ (μ - 1) * Real.exp (-(‖w‖ ^ 2 * t)) : ℝ) : ℂ) * (𝓕⁻ f) w‖) =
          Real.Gamma μ * ‖w‖ ^ (-2 * μ) * ‖(𝓕⁻ f) w‖ := by
        rw [setIntegral_congr_fun measurableSet_Ioi hn, integral_mul_const,
          Real.integral_rpow_mul_exp_neg_mul_Ioi hμ0 (pow_pos (norm_pos_iff.mpr hw) 2),
          one_div_sq_rpow (norm_nonneg w)]; ring
      conv_lhs =>
        simp only [norm_mul, norm_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.Gamma_pos_of_pos hμ0).le,
          Real.norm_of_nonneg (rpow_nonneg (norm_nonneg w) _)]
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _),
        hRHS_n]
      ring
  have hLHS_fub :
      (∫ w : EuclideanSpace ℝ (Fin D), ((‖w‖ ^ (-2 * μ) : ℝ) : ℂ) * (𝓕⁻ f) w) =
      ((Real.Gamma μ)⁻¹ : ℂ) * ∫ t in Ioi (0 : ℝ), ((t ^ (μ - 1) : ℝ) : ℂ) *
        ∫ w : EuclideanSpace ℝ (Fin D), ((Real.exp (-(‖w‖ ^ 2 * t)) : ℝ) : ℂ) * (𝓕⁻ f) w := by
    have hae : (fun w : EuclideanSpace ℝ (Fin D) ↦ ((‖w‖ ^ (-2 * μ) : ℝ) : ℂ) * (𝓕⁻ f) w) =ᵐ[volume]
        fun w ↦ ((Real.Gamma μ)⁻¹ : ℂ) * ∫ t in Ioi (0 : ℝ),
          ((t ^ (μ - 1) * Real.exp (-(‖w‖ ^ 2 * t)) : ℝ) : ℂ) * (𝓕⁻ f) w := by
      filter_upwards [ae_ne_es hDpos (0 : EuclideanSpace ℝ (Fin D))] with w hw
      have hschw : ‖w‖ ^ (-2 * μ) = (Real.Gamma μ)⁻¹ *
          ∫ t in Ioi (0 : ℝ), t ^ (μ - 1) * Real.exp (-(‖w‖ ^ 2 * t)) := by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hμ0 (pow_pos (norm_pos_iff.mpr hw) 2),
          one_div_sq_rpow (norm_nonneg w), mul_comm (‖w‖ ^ (-2 * μ)),
          inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hμ0).ne']
      rw [hschw, integral_mul_const, integral_complex_ofReal]; push_cast; ring
    rw [integral_congr_ae hae, integral_const_mul, integral_integral_swap hprod_w]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)
  have hgauss : ∀ t : ℝ, 0 < t →
      (∫ w : EuclideanSpace ℝ (Fin D), ((Real.exp (-(‖w‖ ^ 2 * t)) : ℝ) : ℂ) * (𝓕⁻ f) w) =
      (((π / t) ^ ((D : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin D), ((Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / t)) : ℝ) : ℂ) * f x :=
    fun t ht ↦ by
      have hb : 0 < ((t : ℂ)).re := by simpa using ht
      let g := SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin D)) hb
      have hg : ∀ w, ((Real.exp (-(‖w‖ ^ 2 * t)) : ℝ) : ℂ) = g w := fun w ↦ by
        rw [SchwartzMap.gaussian_apply hb w, Complex.ofReal_exp]; congr 1; push_cast; ring
      have hfg : ∀ x, (𝓕⁻ g : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ) x =
          (((π / t) ^ ((D : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / t)) : ℝ) : ℂ) := fun x ↦ by
        rw [SchwartzMap.fourierInv_gaussian hb x, finrank_euclideanSpace_fin,
          Complex.ofReal_cpow (div_pos pi_pos ht).le, Complex.ofReal_div, Complex.ofReal_exp]
        push_cast; simp only [neg_div, neg_mul]
      simp_rw [hg, ← SchwartzMap.integral_fourierInv_mul_eq g f, hfg, mul_assoc, integral_const_mul]
  have hprod_x : Integrable
      (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) ↦
        ((π ^ ((D : ℝ) / 2) * t ^ (-(lambdaDim D + 1 - μ + 1)) *
          Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / t)) : ℝ) : ℂ) * f x)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hsm : StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦
        ((π ^ ((D : ℝ) / 2) * p.1 ^ (-(lambdaDim D + 1 - μ + 1)) *
          Real.exp (-(π ^ 2 * ‖p.2‖ ^ 2 / p.1)) : ℝ) : ℂ) * f p.2) :=
      ((Complex.continuous_ofReal.measurable.comp ((measurable_const.mul
        (measurable_fst.pow_const _)).mul (Real.continuous_exp.measurable.comp
          (((measurable_const.mul ((continuous_norm.measurable.comp measurable_snd).pow_const
            2)).div measurable_fst).neg)))).mul
        (f.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    refine (integrable_prod_iff' hsm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_ne_es hDpos (0 : EuclideanSpace ℝ (Fin D))] with x hx
      refine (((TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := lambdaDim D + 1 - μ)
        (by linarith) (mul_pos (sq_pos_of_pos pi_pos)
          (pow_pos (norm_pos_iff.mpr hx) 2))).integrable.const_mul
          (π ^ ((D : ℝ) / 2))).ofReal.mul_const (f x)).congr (ae_of_all _ fun t ↦ ?_)
      dsimp only [Function.uncurry_apply_pair]
      rw [mul_assoc]; rfl
    · refine ((integrable_norm_rpow_mul_schwartz
          (by linarith : -(D : ℝ) < -2 * (lambdaDim D + 1 - μ)) f).norm.const_mul
          (π ^ ((D : ℝ) / 2) * π ^ (-2 * (lambdaDim D + 1 - μ)) *
            Real.Gamma (lambdaDim D + 1 - μ))).norm.congr'
        hsm.norm.integral_prod_left.aestronglyMeasurable ?_
      filter_upwards [ae_ne_es hDpos (0 : EuclideanSpace ℝ (Fin D))] with x hx
      have hn : ∀ t ∈ Ioi (0 : ℝ),
          ‖((π ^ ((D : ℝ) / 2) * t ^ (-(lambdaDim D + 1 - μ + 1)) *
            Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / t)) : ℝ) : ℂ) * f x‖ =
            (π ^ ((D : ℝ) / 2) * ‖f x‖) * (t ^ (-(lambdaDim D + 1 - μ + 1)) *
              Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / t))) := fun t (ht : 0 < t) ↦ by
        simp only [norm_mul, Complex.norm_real]
        rw [Real.norm_of_nonneg (rpow_nonneg pi_pos.le _),
          Real.norm_of_nonneg (rpow_nonneg ht.le _),
          Real.norm_of_nonneg (Real.exp_pos _).le]; ring
      have hC_pos : 0 ≤ π ^ ((D : ℝ) / 2) * π ^ (-2 * (lambdaDim D + 1 - μ)) *
          Real.Gamma (lambdaDim D + 1 - μ) :=
        mul_nonneg (mul_nonneg (rpow_nonneg pi_pos.le _) (rpow_nonneg pi_pos.le _))
          (Real.Gamma_pos_of_pos (by linarith)).le
      have hLHS_n : ‖(π ^ ((D : ℝ) / 2) * π ^ (-2 * (lambdaDim D + 1 - μ)) *
              Real.Gamma (lambdaDim D + 1 - μ)) *
            ‖((‖x‖ ^ (-2 * (lambdaDim D + 1 - μ)) : ℝ) : ℂ) * f x‖‖ =
          π ^ ((D : ℝ) / 2) * π ^ (-2 * (lambdaDim D + 1 - μ)) *
            Real.Gamma (lambdaDim D + 1 - μ) * ‖x‖ ^ (-2 * (lambdaDim D + 1 - μ)) * ‖f x‖ := by
        rw [norm_mul, norm_norm, Real.norm_of_nonneg hC_pos, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (rpow_nonneg (norm_nonneg x) _)]; ring
      have hRHS_n : (∫ t in Ioi (0 : ℝ),
          ‖((π ^ ((D : ℝ) / 2) * t ^ (-(lambdaDim D + 1 - μ + 1)) *
            Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / t)) : ℝ) : ℂ) * f x‖) =
          π ^ ((D : ℝ) / 2) * π ^ (-2 * (lambdaDim D + 1 - μ)) *
            Real.Gamma (lambdaDim D + 1 - μ) * ‖x‖ ^ (-2 * (lambdaDim D + 1 - μ)) * ‖f x‖ := by
        rw [setIntegral_congr_fun measurableSet_Ioi hn, integral_const_mul,
          TauCeti.integral_rpow_mul_exp_neg_div_Ioi (by linarith)
            (mul_pos (sq_pos_of_pos pi_pos) (pow_pos (norm_pos_iff.mpr hx) 2)),
          one_div, mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← one_div, one_div_sq_rpow pi_pos.le, ← one_div, one_div_sq_rpow (norm_nonneg x)]; ring
      have hnn : 0 ≤ π ^ ((D : ℝ) / 2) * π ^ (-2 * (lambdaDim D + 1 - μ)) *
          Real.Gamma (lambdaDim D + 1 - μ) * ‖x‖ ^ (-2 * (lambdaDim D + 1 - μ)) * ‖f x‖ := by
        positivity
      rw [hLHS_n,
        Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _),
        hRHS_n, Real.norm_of_nonneg hnn]
  have hRHS_fub :
      (∫ t in Ioi (0 : ℝ), ((t ^ (μ - 1) : ℝ) : ℂ) *
        ∫ w : EuclideanSpace ℝ (Fin D), ((Real.exp (-(‖w‖ ^ 2 * t)) : ℝ) : ℂ) * (𝓕⁻ f) w) =
      (((π ^ ((D : ℝ) / 2) * π ^ (-2 * (lambdaDim D + 1 - μ)) *
          Real.Gamma (lambdaDim D + 1 - μ) : ℝ) : ℂ)) *
        ∫ x : EuclideanSpace ℝ (Fin D),
          (numPropagator D (1 + (1 - μ) / lambdaDim D) Fin.elim0 0 x : ℂ) * f x := by
    have hcongr_t : Set.EqOn
        (fun t : ℝ ↦ ((t ^ (μ - 1) : ℝ) : ℂ) *
          ∫ w : EuclideanSpace ℝ (Fin D), ((Real.exp (-(‖w‖ ^ 2 * t)) : ℝ) : ℂ) * (𝓕⁻ f) w)
        (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin D),
          ((π ^ ((D : ℝ) / 2) * t ^ (-(lambdaDim D + 1 - μ + 1)) *
            Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / t)) : ℝ) : ℂ) * f x) (Ioi 0) := fun t ht ↦ by
      dsimp only; rw [hgauss t ht, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have htexp : t ^ (μ - 1) * (π / t) ^ ((D : ℝ) / 2) =
          π ^ ((D : ℝ) / 2) * t ^ (-(lambdaDim D + 1 - μ + 1)) := by
        rw [Real.div_rpow pi_pos.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_left_comm,
          ← Real.rpow_add ht]; congr 2; rw [hDhalf]; ring
      dsimp only
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, htexp]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_t, integral_integral_swap hprod_x,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_es hDpos (0 : EuclideanSpace ℝ (Fin D))] with x hx
    have hprop : numPropagator D (1 + (1 - μ) / lambdaDim D) Fin.elim0 0 x =
        ‖x‖ ^ (-2 * (lambdaDim D + 1 - μ)) := by
      rw [numPropagator_of_ne D _ Fin.elim0 hx.symm, Fin.prod_univ_zero, one_mul, sub_zero]
      congr 1; push_cast; field_simp [hlam.ne']; ring
    rw [hprop, integral_mul_const, integral_complex_ofReal,
      show (fun t : ℝ ↦ π ^ ((D : ℝ) / 2) * t ^ (-(lambdaDim D + 1 - μ + 1)) *
          Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / t))) =
        fun t ↦ π ^ ((D : ℝ) / 2) * (t ^ (-(lambdaDim D + 1 - μ + 1)) *
          Real.exp (-(π ^ 2 * ‖x‖ ^ 2 / t))) from funext fun _ ↦ mul_assoc _ _ _,
      integral_const_mul, TauCeti.integral_rpow_mul_exp_neg_div_Ioi (by linarith)
        (mul_pos (sq_pos_of_pos pi_pos) (pow_pos (norm_pos_iff.mpr hx) 2)),
      one_div, mul_inv, Real.mul_rpow (by positivity) (by positivity),
      ← one_div, one_div_sq_rpow pi_pos.le, ← one_div, one_div_sq_rpow (norm_nonneg x)]
    push_cast; ring
  have hreal : (2 * π) ^ D * (2 * π) ^ (-2 * μ) * ((Real.Gamma μ)⁻¹ *
        (π ^ ((D : ℝ) / 2) * π ^ (-2 * (lambdaDim D + 1 - μ)) * Real.Gamma (lambdaDim D + 1 - μ))) /
      ((2 : ℝ) ^ D * π ^ ((D : ℝ) / 2)) =
      Real.Gamma (lambdaDim D + 1 - μ) / ((4 : ℝ) ^ μ * Real.Gamma μ) := by
    rw [mul_pow, Real.mul_rpow two_pos.le pi_pos.le,
      show (2 : ℝ) ^ (-2 * μ) = ((4 : ℝ) ^ μ)⁻¹ by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le]; congr 1; ring]
    have hpic : π ^ D * π ^ (-2 * μ) * π ^ (-2 * (lambdaDim D + 1 - μ)) = 1 := by
      rw [← Real.rpow_natCast π D, ← Real.rpow_add pi_pos, ← Real.rpow_add pi_pos,
        show (D : ℝ) + -2 * μ + -2 * (lambdaDim D + 1 - μ) = 0 by
          rw [← two_mul_lambdaDim_add_two D]; ring, Real.rpow_zero]
    have hne : (2 : ℝ) ^ D * π ^ ((D : ℝ) / 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero D two_ne_zero) (Real.rpow_pos_of_pos pi_pos _).ne'
    calc (2 ^ D * π ^ D * ((4 ^ μ)⁻¹ * π ^ (-2 * μ)) * ((Real.Gamma μ)⁻¹ *
          (π ^ ((D : ℝ) / 2) * π ^ (-2 * (lambdaDim D + 1 - μ)) *
            Real.Gamma (lambdaDim D + 1 - μ)))) /
        (2 ^ D * π ^ ((D : ℝ) / 2))
        = (π ^ D * π ^ (-2 * μ) * π ^ (-2 * (lambdaDim D + 1 - μ))) *
            ((2 ^ D * π ^ ((D : ℝ) / 2)) / (2 ^ D * π ^ ((D : ℝ) / 2))) *
            (Real.Gamma (lambdaDim D + 1 - μ) / ((4 : ℝ) ^ μ * Real.Gamma μ)) := by ring
      _ = _ := by rw [hpic, div_self hne, one_mul, one_mul]
  have hpref : (((2 * π) ^ D * (2 * π) ^ (-2 * μ) : ℝ) : ℂ) *
      (((Real.Gamma μ)⁻¹ : ℂ) * ((π ^ ((D : ℝ) / 2) * π ^ (-2 * (lambdaDim D + 1 - μ)) *
        Real.Gamma (lambdaDim D + 1 - μ) : ℝ) : ℂ)) /
      ((2 : ℂ) ^ D * ((π ^ ((D : ℝ) / 2) : ℝ) : ℂ)) =
      ((Real.Gamma (lambdaDim D + 1 - μ) / ((4 : ℝ) ^ μ * Real.Gamma μ) : ℝ) : ℂ) := by
    exact_mod_cast congrArg Complex.ofReal hreal
  rw [hp_scale, hLHS_fub, hRHS_fub, ← hpref]; ring

private lemma fourierInv_iteratedLineDerivOp_apply_eval {D : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ) {k : ℕ} (α : Fin k → Fin D)
    (w : EuclideanSpace ℝ (Fin D)) :
    (𝓕⁻ (∂^{fun j : Fin k ↦ EuclideanSpace.single (α j) (1 : ℝ)} f)) w =
      (-(2 * π * Complex.I)) ^ k * (∏ j : Fin k, ((w (α j) : ℝ) : ℂ)) * (𝓕⁻ f) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m : Fin (k + 1) → EuclideanSpace ℝ (Fin D) := fun j ↦ EuclideanSpace.single (α j) (1 : ℝ)
    change (𝓕⁻ (∂^{m} f)) w = _
    rw [LineDeriv.iteratedLineDerivOp_succ_left, SchwartzMap.fourierInv_lineDerivOp_eq,
      smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop : (inner ℝ · (m 0) :
        EuclideanSpace ℝ (Fin D) → ℝ).HasTemperateGrowth), smul_eq_mul,
      show Fin.tail m = fun j : Fin k ↦ EuclideanSpace.single (Fin.tail α j) (1 : ℝ) by
        ext j; simp [m, Fin.tail],
      ih (Fin.tail α),
      show inner ℝ w (m 0) = w (α 0) by simp [m, EuclideanSpace.inner_single_right],
      Complex.real_smul, pow_succ, Fin.prod_univ_succ]
    simp only [Fin.tail]; ring

private lemma integrable_rpow_deriv_mul_schwartz_away {D : ℕ} (hD : 0 < D)
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS_closed : IsClosed S) (h0S : 0 ∉ S)
    (j : ℕ) (m : Fin j → EuclideanSpace ℝ (Fin D)) (q : ℝ)
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ)
    (hψsupp : tsupport (ψ : EuclideanSpace ℝ (Fin D) → ℂ) ⊆ S) :
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦
      ((iteratedFDeriv ℝ j (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q) x m : ℝ) : ℂ) * ψ x) := by
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp (hS_closed.isOpen_compl.mem_nhds h0S)
  have hcd : ContDiffOn ℝ ∞ (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q) ({0}ᶜ) := fun x hx ↦
    (((contDiffAt_id.norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).of_le
      le_top).contDiffWithinAt
  have hcdj :
      ContinuousOn (iteratedFDeriv ℝ j (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q)) ({0}ᶜ) :=
    (hcd.continuousOn_iteratedFDerivWithin (mod_cast le_top)
      isOpen_compl_singleton.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton).symm
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin D)) 1).exists_bound_of_continuousOn
    (hcdj.mono fun x hx ↦ ne_zero_of_mem_unit_sphere ⟨x, hx⟩)
  have hCbound : ∀ x : EuclideanSpace ℝ (Fin D), x ≠ 0 →
      ‖iteratedFDeriv ℝ j (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q) x‖ ≤
        max C 0 * ‖x‖ ^ (q - (j : ℝ)) := fun x hx ↦ by
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsc := TauCeti.norm_iteratedFDeriv_smul_of_homogeneous
      (f := fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q) (j := j)
      (fun t ht u ↦ by
        rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg u), smul_eq_mul])
      hxp (x := ‖x‖⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hxp.ne', one_smul] at hsc
    rw [hsc, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC (‖x‖⁻¹ • x) (by simp [norm_smul, hxp.ne'])).trans
      (le_max_left _ _)) (rpow_nonneg hxp.le _)
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin D) ↦
      ((iteratedFDeriv ℝ j (fun u ↦ ‖u‖ ^ q) x m : ℝ) : ℂ) * ψ x) volume := by
    have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin D) ↦
        ((iteratedFDeriv ℝ j (fun u ↦ ‖u‖ ^ q) x m : ℝ) : ℂ)) ({0}ᶜ) :=
      Complex.continuous_ofReal.continuousOn.comp ((ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin D)) ℝ m).continuous.comp_continuousOn hcdj)
        (Set.mapsTo_univ _ _)
    exact (((aestronglyMeasurable_indicator_iff isOpen_compl_singleton.measurableSet).mpr
      (hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet)).congr <| by
        filter_upwards [ae_ne_es hD (0 : EuclideanSpace ℝ (Fin D))] with x hx
        simp [Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hx)]).mul
      ψ.continuous.aestronglyMeasurable
  let M : ℝ := max C 0 * (∏ i : Fin j, ‖m i‖) * max (δ ^ (q - (j : ℝ))) 1
  refine ((SchwartzMap.integrable_one_add_norm_sq_rpow_mul_norm
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin D)))) (max (q - (j : ℝ)) 0 / 2)
      ψ).const_mul M).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  by_cases hxS : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
  · have hx0 : x ≠ 0 := fun h0 ↦ h0S (h0 ▸ hψsupp hxS)
    have hxδ : δ ≤ ‖x‖ := by
      by_contra hlt
      exact hδball (by simpa [Metric.mem_ball, dist_zero_right] using hlt) (hψsupp hxS)
    have hop : ‖iteratedFDeriv ℝ j (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q) x m‖ ≤
        max C 0 * ‖x‖ ^ (q - (j : ℝ)) * (∏ i : Fin j, ‖m i‖) :=
      (ContinuousMultilinearMap.le_opNorm _ m).trans
        (mul_le_mul_of_nonneg_right (hCbound x hx0) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    have hrpow_le : ‖x‖ ^ (q - (j : ℝ)) ≤
        max (δ ^ (q - (j : ℝ))) 1 * (1 + ‖x‖ ^ 2) ^ (max (q - (j : ℝ)) 0 / 2) := by
      rcases le_total (q - (j : ℝ)) 0 with hq | hq
      · exact (Real.rpow_le_rpow_of_nonpos hδpos hxδ hq).trans
          ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity)
            (Real.one_le_rpow (by nlinarith [sq_nonneg ‖x‖]) (by positivity))))
      · have hle : ‖x‖ ≤ (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
        calc ‖x‖ ^ (q - (j : ℝ)) ≤ ((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (q - (j : ℝ)) :=
              Real.rpow_le_rpow (norm_nonneg x) hle hq
          _ = 1 * (1 + ‖x‖ ^ 2) ^ (max (q - (j : ℝ)) 0 / 2) := by
              rw [one_mul, ← Real.rpow_mul (by positivity), max_eq_left hq]; ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |iteratedFDeriv ℝ j (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q) x m| * ‖ψ x‖
        ≤ (max C 0 * ‖x‖ ^ (q - (j : ℝ)) * ∏ i : Fin j, ‖m i‖) * ‖ψ x‖ :=
          mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ ≤ (max C 0 * (max (δ ^ (q - (j : ℝ))) 1 * (1 + ‖x‖ ^ 2) ^ (max (q - (j : ℝ)) 0 / 2)) *
            ∏ i : Fin j, ‖m i‖) * ‖ψ x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_le (le_max_right _ _))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)
      _ = M * ((1 + ‖x‖ ^ 2) ^ (max (q - (j : ℝ)) 0 / 2) * ‖ψ x‖) := by simp only [M]; ring
  · simp only [image_eq_zero_of_notMem_tsupport hxS, mul_zero, norm_zero]; positivity

private lemma fderiv_rpow_norm_apply_eq {D : ℕ} (j : ℕ) (m : Fin j → EuclideanSpace ℝ (Fin D))
    (v x : EuclideanSpace ℝ (Fin D)) (q : ℝ) (hx : x ≠ 0) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin D) ↦
      ((iteratedFDeriv ℝ j (fun z ↦ ‖z‖ ^ q) u m : ℝ) : ℂ)) x v =
      ((iteratedFDeriv ℝ (j + 1) (fun z ↦ ‖z‖ ^ q) x (Fin.cons v m) : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ
      (iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖ ^ q)) x :=
    (((contDiffAt_id.norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).of_le
      (le_top : (j + 1 : WithTop ℕ∞) ≤ ω) |>.iteratedFDeriv_right (i := j) (m := 1)
        (by norm_cast; omega)).differentiableAt one_ne_zero
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin D)) ℝ m
  have hc := congrArg (· v)
    (Complex.ofRealCLM.hasFDerivAt.comp x (ev.hasFDerivAt.comp x hd.hasFDerivAt)).fderiv
  have hc' := congrArg (· v) (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  change fderiv ℝ (Complex.ofRealCLM ∘ ev ∘ iteratedFDeriv ℝ j (fun z ↦ ‖z‖ ^ q)) x v = _
  rw [hc]; simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  change _ = ((ev (fderiv ℝ (iteratedFDeriv ℝ j (fun z ↦ ‖z‖ ^ q)) x v) : ℝ) : ℂ)
  rw [← show (fderiv ℝ (ev ∘ iteratedFDeriv ℝ j (fun z ↦ ‖z‖ ^ q)) x v : ℝ) =
      ev (fderiv ℝ (iteratedFDeriv ℝ j (fun z ↦ ‖z‖ ^ q)) x v) from by simpa using hc']

private lemma iteratedFDeriv_rpow_norm_cons_eq_snoc {D : ℕ} (q : ℝ)
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) (j : ℕ)
    (m : Fin j → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    iteratedFDeriv ℝ (j + 1) (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖ ^ q) x (Fin.cons v m) =
      iteratedFDeriv ℝ (j + 1) (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖ ^ q) x (Fin.snoc m v) := by
  have han : ContDiffAt ℝ ω (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖ ^ q) x := by
    have hcomp := (contDiffAt_rpow_const_of_ne (n := ω) (p := q / 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
        (((contDiff_norm_sq ℝ).contDiffAt).of_le le_top)
    have heq : (fun t : ℝ ↦ t ^ (q / 2)) ∘ (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖ ^ 2) =
        fun z ↦ ‖z‖ ^ q := funext fun z ↦ rpow_sq_mul (norm_nonneg z) (q / 2) |>.trans (by ring_nf)
    rwa [heq] at hcomp
  let σ : Equiv.Perm (Fin (j + 1)) :=
    { toFun := Fin.cases (Fin.last j) Fin.castSucc
      invFun := Fin.lastCases 0 Fin.succ
      left_inv := fun i ↦ by cases i using Fin.cases <;> simp
      right_inv := fun i ↦ by cases i using Fin.lastCases <;> simp }
  rw [← show Fin.snoc m v ∘ σ = Fin.cons v m from funext fun i ↦ by
    cases i using Fin.cases <;> simp [σ], han.iteratedFDeriv_comp_perm (Fin.snoc m v) σ]

private lemma iteratedFDeriv_cast_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n₁ n₂ : ℕ} (h : n₁ = n₂) (g : E → F) (x : E)
    (m : Fin n₁ → E) :
    iteratedFDeriv ℝ n₁ g x m = iteratedFDeriv ℝ n₂ g x (m ∘ Fin.cast h.symm) := by
  subst h; rfl

private lemma integral_rpow_norm_mul_iteratedFDeriv_schwartz_ibp {D : ℕ} (hD : 0 < D)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ)
    (hsupp : (0 : EuclideanSpace ℝ (Fin D)) ∉ tsupport (f : EuclideanSpace ℝ (Fin D) → ℂ))
    (k : ℕ) (m : Fin k → EuclideanSpace ℝ (Fin D)) (q : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin D), ((‖x‖ ^ q : ℝ) : ℂ) * iteratedFDeriv ℝ k f x m =
      (-1 : ℂ) ^ k * ∫ x : EuclideanSpace ℝ (Fin D),
        ((iteratedFDeriv ℝ k (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q) x m : ℝ) : ℂ) * f x := by
  have haux : ∀ (r j : ℕ) (m₁ : Fin j → EuclideanSpace ℝ (Fin D))
      (m₂ : Fin r → EuclideanSpace ℝ (Fin D)),
      ∫ x : EuclideanSpace ℝ (Fin D),
        ((iteratedFDeriv ℝ j (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q) x m₁ : ℝ) : ℂ) *
          (∂^{m₂} f) x =
      (-1 : ℂ) ^ r * ∫ x : EuclideanSpace ℝ (Fin D),
        ((iteratedFDeriv ℝ (j + r) (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q) x
          (Fin.append m₁ m₂) : ℝ) : ℂ) * f x := by
    intro r; induction r with
    | zero =>
      intro j m₁ m₂; obtain rfl : m₂ = Fin.elim0 := Subsingleton.elim m₂ Fin.elim0
      simp [show Fin.append m₁ (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin D)) = m₁ from
        funext fun i ↦ by simp]
    | succ r ih =>
      intro j m₁ m₂
      let ψ : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ := ∂^{Fin.tail m₂} f
      have hψsupp : tsupport (ψ : EuclideanSpace ℝ (Fin D) → ℂ) ⊆
          tsupport (f : EuclideanSpace ℝ (Fin D) → ℂ) :=
        SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _
      let G : EuclideanSpace ℝ (Fin D) → ℂ := fun x ↦
        ((iteratedFDeriv ℝ j (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ q) x m₁ : ℝ) : ℂ)
      have hG_diff : ∀ x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin D) → ℂ),
          DifferentiableAt ℝ G x := fun x hx ↦ by
        have hx0 : x ≠ 0 := fun h0 ↦ hsupp (h0 ▸ hψsupp hx)
        have hd : DifferentiableAt ℝ
            (iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖ ^ q)) x :=
          (((contDiffAt_id.norm ℝ hx0).rpow_const_of_ne (norm_ne_zero_iff.mpr hx0)).of_le
            (le_top : (j + 1 : WithTop ℕ∞) ≤ ω) |>.iteratedFDeriv_right (i := j) (m := 1)
            (by norm_cast; omega)).differentiableAt one_ne_zero
        exact (Complex.ofRealCLM.hasFDerivAt.comp x
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin D))
            ℝ m₁).hasFDerivAt.comp x hd.hasFDerivAt)).differentiableAt
      have hGψ := integrable_rpow_deriv_mul_schwartz_away hD (isClosed_tsupport _) hsupp j m₁ q ψ
        hψsupp
      have hGψ' : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ G x * fderiv ℝ ψ x (m₂ 0)) := by
        simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
          integrable_rpow_deriv_mul_schwartz_away hD (isClosed_tsupport _) hsupp j m₁ q
            (∂_{m₂ 0} ψ) ((SchwartzMap.tsupport_lineDerivOp_subset (m₂ 0) ψ).trans hψsupp)
      have hG'ψ : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ fderiv ℝ G x (m₂ 0) * ψ x) := by
        refine (integrable_rpow_deriv_mul_schwartz_away hD (isClosed_tsupport _) hsupp
          (j + 1) (Fin.snoc m₁ (m₂ 0)) q ψ hψsupp).congr ?_
        filter_upwards [ae_ne_es hD (0 : EuclideanSpace ℝ (Fin D))] with x hx0
        rw [← iteratedFDeriv_rpow_norm_cons_eq_snoc q hx0 j m₁ (m₂ 0),
          ← fderiv_rpow_norm_apply_eq j m₁ (m₂ 0) x q hx0]
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hG'ψ hGψ' hGψ hG_diff
        (fun x _ ↦ ψ.differentiableAt)
      have hstep : ∫ x : EuclideanSpace ℝ (Fin D), G x * (∂^{m₂} f) x =
          (-1 : ℂ) * ∫ x : EuclideanSpace ℝ (Fin D),
            ((iteratedFDeriv ℝ (j + 1) (fun u ↦ ‖u‖ ^ q) x
              (Fin.snoc m₁ (m₂ 0)) : ℝ) : ℂ) * ψ x := by
        have hL : (fun x : EuclideanSpace ℝ (Fin D) ↦ G x * (∂^{m₂} f) x) =
            fun x ↦ G x * fderiv ℝ ψ x (m₂ 0) := funext fun x ↦ by
          rw [show (∂^{m₂} f : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ) = ∂_{m₂ 0} ψ from
            LineDeriv.iteratedLineDerivOp_succ_left m₂ f, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hR : (fun x : EuclideanSpace ℝ (Fin D) ↦ fderiv ℝ G x (m₂ 0) * ψ x) =ᵐ[volume]
            fun x ↦ ((iteratedFDeriv ℝ (j + 1) (fun u ↦ ‖u‖ ^ q) x
              (Fin.snoc m₁ (m₂ 0)) : ℝ) : ℂ) * ψ x := by
          filter_upwards [ae_ne_es hD (0 : EuclideanSpace ℝ (Fin D))] with x hx0
          rw [fderiv_rpow_norm_apply_eq j m₁ (m₂ 0) x q hx0,
            iteratedFDeriv_rpow_norm_cons_eq_snoc q hx0 j m₁ (m₂ 0)]
        rw [hL, hibp, integral_congr_ae hR]; ring
      have hcast : ∀ x : EuclideanSpace ℝ (Fin D),
          iteratedFDeriv ℝ (j + 1 + r) (fun u ↦ ‖u‖ ^ q) x
            (Fin.append (Fin.snoc m₁ (m₂ 0)) (Fin.tail m₂)) =
          iteratedFDeriv ℝ (j + (r + 1)) (fun u ↦ ‖u‖ ^ q) x (Fin.append m₁ m₂) := fun x ↦ by
        rw [iteratedFDeriv_cast_eq (by omega : j + 1 + r = j + (r + 1))]
        congr 1
        have hrc := Fin.append_right_cons m₁ (m₂ 0) (Fin.tail m₂)
        rw [Fin.cons_self_tail m₂] at hrc
        ext i; have hi := congrFun hrc i; simp only [Function.comp_apply] at hi; rw [hi]; rfl
      rw [hstep, ih (j + 1) (Fin.snoc m₁ (m₂ 0)) (Fin.tail m₂)]; simp_rw [hcast]
      rw [pow_succ]; ring
  have h0 := haux k 0 Fin.elim0 m
  have hcast : ∀ x : EuclideanSpace ℝ (Fin D),
      iteratedFDeriv ℝ (0 + k) (fun u ↦ ‖u‖ ^ q) x (Fin.append Fin.elim0 m) =
      iteratedFDeriv ℝ k (fun u ↦ ‖u‖ ^ q) x m := fun x ↦ by
    rw [iteratedFDeriv_cast_eq (Nat.zero_add k)]; congr 1; ext i; simp
  simp only [iteratedFDeriv_zero_apply, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv] at h0
  simp_rw [hcast] at h0; simp [h0]

/-- Spin-$k$ momentum-space Fourier transform (`gft2.tex:330--333`):
for $D \ge 3$ and $0 < \mu < \lambda + 1$ (on Schwartz functions supported away from `0`),
the momentum-space integral evaluates to
$\frac{\Gamma(\lambda + 1 - \mu)}{4^\mu \mathrm{i}^k \Gamma(\mu)}
\int Q_{1 + (1 + k/2 - \mu)/\lambda; \alpha}(0, x) f(x)\,\mathrm{d}^D x$. -/
theorem fourier_rieszPropagator_spin {D : ℕ} (hD : 3 ≤ D) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < lambdaDim D + 1) {k : ℕ} (α : Fin k → Fin D)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ)
    (hsupp : (0 : EuclideanSpace ℝ (Fin D)) ∉ tsupport (f : EuclideanSpace ℝ (Fin D) → ℂ)) :
    (∫ p : EuclideanSpace ℝ (Fin D),
        (∏ j : Fin k, ((p (α j) : ℝ) : ℂ)) * ((‖p‖ ^ (-2 * μ) : ℝ) : ℂ) *
          (∫ x : EuclideanSpace ℝ (Fin D),
            Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * f x)) /
        ((2 : ℂ) ^ D * ((π ^ ((D : ℝ) / 2) : ℝ) : ℂ)) =
      ((Real.Gamma (lambdaDim D + 1 - μ) : ℂ) /
          (((4 : ℝ) ^ μ : ℝ) * Complex.I ^ k * (Real.Gamma μ : ℂ))) *
        ∫ x : EuclideanSpace ℝ (Fin D),
          (diffPropagator D (1 + (1 + (k : ℝ) / 2 - μ) / lambdaDim D) α 0 x : ℂ) * f x := by
  have hDpos : 0 < D := by omega
  have hlam : 0 < lambdaDim D := lambdaDim_pos (by omega)
  let m : Fin k → EuclideanSpace ℝ (Fin D) := fun j ↦ EuclideanSpace.single (α j) (1 : ℝ)
  let g : SchwartzMap (EuclideanSpace ℝ (Fin D)) ℂ := ∂^{m} f
  have hfourier_eq : ∀ p : EuclideanSpace ℝ (Fin D),
      (∏ j : Fin k, ((p (α j) : ℝ) : ℂ)) *
        (∫ x : EuclideanSpace ℝ (Fin D), Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * f x) =
      Complex.I ^ k *
        (∫ x : EuclideanSpace ℝ (Fin D), Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * g x) :=
    fun p ↦ by
      let w : EuclideanSpace ℝ (Fin D) := (1 / (2 * π)) • p
      have hw : (2 * π) • w = p := by
        dsimp only [w]
        rw [smul_smul, mul_one_div_cancel (mul_ne_zero two_ne_zero pi_pos.ne'), one_smul]
      have hL : (∫ x, Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * f x) = (𝓕⁻ f) w := by
        rw [fourierInv_apply_eq_integral]; congr 1; ext x; rw [← hw, real_inner_smul_right]
      have hR : (∫ x, Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * g x) = (𝓕⁻ g) w := by
        rw [fourierInv_apply_eq_integral]; congr 1; ext x; rw [← hw, real_inner_smul_right]
      rw [hL, hR, fourierInv_iteratedLineDerivOp_apply_eval f α w]
      have hpw : (∏ j : Fin k, ((p (α j) : ℝ) : ℂ)) =
          ((2 * π : ℂ) ^ k) * ∏ j : Fin k, ((w (α j) : ℝ) : ℂ) := by
        have hpj : ∀ j : Fin k, ((p (α j) : ℝ) : ℂ) = (2 * (π : ℂ)) * ((w (α j) : ℝ) : ℂ) :=
          fun j ↦ by rw [← hw, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
        simp_rw [hpj, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_pow]
      rw [hpw, ← show Complex.I ^ k * (-(2 * ↑π * Complex.I)) ^ k = (2 * ↑π : ℂ) ^ k by
        rw [← mul_pow]; congr 1; linear_combination -2 * ↑π * Complex.I_sq]; ring
  have hLHS :
      (∫ p : EuclideanSpace ℝ (Fin D),
        (∏ j : Fin k, ((p (α j) : ℝ) : ℂ)) * ((‖p‖ ^ (-2 * μ) : ℝ) : ℂ) *
          (∫ x : EuclideanSpace ℝ (Fin D), Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * f x)) /
        ((2 : ℂ) ^ D * ((π ^ ((D : ℝ) / 2) : ℝ) : ℂ)) =
      Complex.I ^ k *
        ((Real.Gamma (lambdaDim D + 1 - μ) / ((4 : ℝ) ^ μ * Real.Gamma μ) : ℝ) : ℂ) *
          ∫ x : EuclideanSpace ℝ (Fin D),
            (numPropagator D (1 + (1 - μ) / lambdaDim D) Fin.elim0 0 x : ℂ) * g x := by
    simp_rw [fun p ↦ show (∏ j : Fin k, ((p (α j) : ℝ) : ℂ)) * ((‖p‖ ^ (-2 * μ) : ℝ) : ℂ) *
          (∫ x, Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * f x) =
        Complex.I ^ k * (((‖p‖ ^ (-2 * μ) : ℝ) : ℂ) *
          (∫ x, Complex.exp (((⟪x, p⟫ : ℝ) : ℂ) * Complex.I) * g x)) by
      rw [mul_right_comm, hfourier_eq p]; ring,
      integral_const_mul, mul_div_assoc, fourier_rieszPropagator_scalar hD hμ0 hμ1 g]; ring
  have hRHS_int :
      (∫ x : EuclideanSpace ℝ (Fin D),
        (numPropagator D (1 + (1 - μ) / lambdaDim D) Fin.elim0 0 x : ℂ) * g x) =
      (-1 : ℂ) ^ k * ∫ x : EuclideanSpace ℝ (Fin D),
        (diffPropagator D (1 + (1 + (k : ℝ) / 2 - μ) / lambdaDim D) α 0 x : ℂ) * f x := by
    have hae1 : (fun x : EuclideanSpace ℝ (Fin D) ↦
        (numPropagator D (1 + (1 - μ) / lambdaDim D) Fin.elim0 0 x : ℂ) * g x) =ᵐ[volume]
        fun x ↦ ((‖x‖ ^ (-2 * (lambdaDim D + 1 - μ)) : ℝ) : ℂ) * iteratedFDeriv ℝ k f x m := by
      filter_upwards [ae_ne_es hDpos (0 : EuclideanSpace ℝ (Fin D))] with x hx
      rw [numPropagator_of_ne D _ Fin.elim0 hx.symm, Fin.prod_univ_zero, one_mul, sub_zero,
        show -(2 * lambdaDim D * (1 + (1 - μ) / lambdaDim D) + ((0 : ℕ) : ℝ)) =
          -2 * (lambdaDim D + 1 - μ) by push_cast; field_simp [hlam.ne']; ring]
      dsimp only [g]; rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    have hae2 : (fun x : EuclideanSpace ℝ (Fin D) ↦
        ((iteratedFDeriv ℝ k (fun u : EuclideanSpace ℝ (Fin D) ↦
          ‖u‖ ^ (-2 * (lambdaDim D + 1 - μ))) x m : ℝ) : ℂ) * f x) =ᵐ[volume]
        fun x ↦ (diffPropagator D (1 + (1 + (k : ℝ) / 2 - μ) / lambdaDim D) α 0 x : ℂ) * f x := by
      filter_upwards [ae_ne_es hDpos (0 : EuclideanSpace ℝ (Fin D))] with x hx
      rw [diffPropagator_of_ne D _ α hx.symm,
        show -(2 * lambdaDim D * (1 + (1 + (k : ℝ) / 2 - μ) / lambdaDim D) - (k : ℝ)) =
          -2 * (lambdaDim D + 1 - μ) by field_simp [hlam.ne']; ring]
      simp only [sub_zero]; rfl
    rw [integral_congr_ae hae1,
      integral_rpow_norm_mul_iteratedFDeriv_schwartz_ibp hDpos f hsupp k m
        (-2 * (lambdaDim D + 1 - μ)), integral_congr_ae hae2]
  have hi : Complex.I ^ k * (-1 : ℂ) ^ k = (Complex.I ^ k)⁻¹ := eq_inv_of_mul_eq_one_left <| by
    rw [← mul_pow, ← mul_pow, show Complex.I * -1 * Complex.I = (1 : ℂ) by
      rw [mul_comm Complex.I (-1)]; simp, one_pow]
  rw [hLHS, hRHS_int]
  calc Complex.I ^ k * ((Real.Gamma (lambdaDim D + 1 - μ) / ((4 : ℝ) ^ μ * Real.Gamma μ) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ k *
          ∫ x, (diffPropagator D (1 + (1 + (k : ℝ) / 2 - μ) / lambdaDim D) α 0 x : ℂ) * f x)
      = (Complex.I ^ k * (-1 : ℂ) ^ k) * ((Real.Gamma (lambdaDim D + 1 - μ) : ℂ) /
          (((4 : ℝ) ^ μ : ℝ) * (Real.Gamma μ : ℂ))) *
          ∫ x, (diffPropagator D (1 + (1 + (k : ℝ) / 2 - μ) / lambdaDim D) α 0 x : ℂ) * f x := by
          push_cast; ring
    _ = _ := by rw [hi]; ring

/-! ### 4. Dirac-Delta Green's Identity (`\label{Qdelta}`, `gft2.tex:360, 932`) -/

/-- The Euclidean Laplacian $\Delta f(y) = \sum_{i=0}^{D-1} \partial_i^2 f(y)$
on `EuclideanSpace ℝ (Fin D)`. -/
def euclidLaplacian (D : ℕ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin D,
    fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))) y
      (EuclideanSpace.single i (1 : ℝ))

theorem euclidLaplacian_def (D : ℕ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (y : EuclideanSpace ℝ (Fin D)) :
    euclidLaplacian D f y =
      ∑ i : Fin D,
        fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))) y
          (EuclideanSpace.single i (1 : ℝ)) := rfl

lemma euclidLaplacian_eq_laplacian (D : ℕ) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {y : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f y) :
    euclidLaplacian D f y = Δ f y := by
  let b := EuclideanSpace.basisFun (Fin D) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : b i = EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
  rw [hb]

/-- Exact evaluation of $\int_{\mathbb{R}^D} (1 + \|u\|^2)^{-(\lambda + 2)} \, \mathrm{d}^D u =
\frac{\pi^{D/2}}{\lambda (\lambda + 1) \Gamma(\lambda)}$ for $D \ge 3$ and
$\lambda = (D - 2) / 2$. -/
theorem integral_one_add_norm_sq_neg_lambda_sub_two {D : ℕ} (hD : 3 ≤ D) :
    ∫ u : EuclideanSpace ℝ (Fin D), (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2)) =
      π ^ ((D : ℝ) / 2) / (lambdaDim D * (lambdaDim D + 1) * Real.Gamma (lambdaDim D)) := by
  have hlam : 0 < lambdaDim D := lambdaDim_pos (by omega)
  have hDhalf : (D : ℝ) / 2 = lambdaDim D + 1 := by rw [← two_mul_lambdaDim_add_two D]; ring
  have hlt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) : ℝ) < 2 * (lambdaDim D + 2) := by
    rw [finrank_euclideanSpace_fin, ← two_mul_lambdaDim_add_two D]; linarith
  have h := TauCeti.integral_rpow_neg_one_add_norm_sq (V := EuclideanSpace ℝ (Fin D)) hlt
  simp only [finrank_euclideanSpace_fin,
    show -(2 * (lambdaDim D + 2)) / 2 = -(lambdaDim D + 2) by ring,
    show (2 * (lambdaDim D + 2) - (D : ℝ)) / 2 = 1 by rw [← two_mul_lambdaDim_add_two D]; ring,
    Real.Gamma_one, mul_one] at h
  rw [h, show 2 * (lambdaDim D + 2) / 2 = (lambdaDim D + 1) + 1 by ring,
    Real.Gamma_add_one (by linarith), show lambdaDim D + 1 = (D : ℝ) / 2 by exact hDhalf.symm,
    show (D : ℝ) / 2 = lambdaDim D + 1 by exact hDhalf, Real.Gamma_add_one hlam.ne']
  have hGlam : Real.Gamma (lambdaDim D) ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
  field_simp

private lemma laplacian_reg_kernel {D : ℕ} {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin D)) :
    Δ (fun u : EuclideanSpace ℝ (Fin D) ↦ (‖u‖ ^ 2 + ε ^ 2) ^ (-lambdaDim D)) w =
      -4 * lambdaDim D * (lambdaDim D + 1) * ε ^ 2 *
        (‖w‖ ^ 2 + ε ^ 2) ^ (-(lambdaDim D + 2)) := by
  set lam : ℝ := lambdaDim D
  let ρ : ℝ → ℝ := fun s ↦ (s + ε ^ 2) ^ (-lam)
  let q : EuclideanSpace ℝ (Fin D) → ℝ := fun u ↦ ‖u‖ ^ 2
  have hwpos : 0 < ‖w‖ ^ 2 + ε ^ 2 := by positivity
  have hρ_cd : ContDiffAt ℝ 2 ρ (q w) :=
    ((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne hwpos.ne').of_le le_top
  have hq_cd : ContDiffAt ℝ 2 q w := (contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin D))).contDiffAt
  have hcomp := hρ_cd.laplacian_comp hq_cd
  have hgrad : ∇ q w = (2 : ℝ) • w := by
    simpa [q] using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin D)) w
  have hd1_nhds : ∀ s ∈ Set.Ioi (-(ε ^ 2)),
      deriv ρ s = -lam * (s + ε ^ 2) ^ (-lam - 1) := fun s (hs : -(ε ^ 2) < s) ↦
    (((hasDerivAt_id s).add_const (ε ^ 2)).rpow_const
      (Or.inl (by linarith : s + ε ^ 2 ≠ 0))).deriv.trans (by simp)
  have hd1 : deriv ρ (‖w‖ ^ 2) = -lam * (‖w‖ ^ 2 + ε ^ 2) ^ (-lam - 1) :=
    hd1_nhds _ (Set.mem_Ioi.mpr (by nlinarith [sq_pos_of_pos hε, sq_nonneg ‖w‖]))
  have hd2_eq : deriv ρ =ᶠ[𝓝 (‖w‖ ^ 2)] fun s ↦ -lam * (s + ε ^ 2) ^ (-lam - 1) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioi (-(ε ^ 2)),
        isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith [sq_pos_of_pos hε, sq_nonneg ‖w‖])),
        hd1_nhds⟩
  have hd2 : deriv (deriv ρ) (‖w‖ ^ 2) =
      lam * (lam + 1) * (‖w‖ ^ 2 + ε ^ 2) ^ (-(lam + 2)) := by
    rw [hd2_eq.deriv_eq]
    have hdv := (((hasDerivAt_id (‖w‖ ^ 2)).add_const (ε ^ 2)).rpow_const (p := -lam - 1)
        (Or.inl hwpos.ne')).const_mul (-lam)
    dsimp only [id_eq] at hdv
    rw [hdv.deriv, show (-lam - 1 - 1 : ℝ) = -(lam + 2) by ring]; ring
  have hsplit : (‖w‖ ^ 2 + ε ^ 2) ^ (-lam - 1) =
      (‖w‖ ^ 2 + ε ^ 2) * (‖w‖ ^ 2 + ε ^ 2) ^ (-(lam + 2)) := by
    conv_lhs => rw [show -lam - 1 = 1 + -(lam + 2) by ring]
    rw [Real.rpow_add hwpos, Real.rpow_one]
  change Δ (ρ ∘ q) w = _
  rw [hcomp, hgrad, show q w = ‖w‖ ^ 2 from rfl, hd1, hd2, TauCeti.laplacian_norm_sq w,
    finrank_euclideanSpace_fin, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow,
    show (2 : ℝ) ^ 2 = 4 by norm_num, hsplit, ← two_mul_lambdaDim_add_two D]
  have hl : (2 : ℝ) * lambdaDim D + 2 = 2 * lam + 2 := rfl
  rw [hl]; ring

/-- Euclidean Laplacian Green's identity (`\label{Qdelta}`, `gft2.tex:360`):
for $D \ge 3$ and every compactly supported $C^\infty$ function $f : \mathbb{R}^D \to \mathbb{R}$,
$\pi^{-D/2} \int_{\mathbb{R}^D} \|y - x\|^{-2\lambda} \Delta f(y) \, \mathrm{d}^D y =
-\frac{4}{\Gamma(\lambda)} f(x)$. -/
theorem integral_norm_sub_neg_two_mul_lambda_mul_laplacian {D : ℕ} (hD : 3 ≤ D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin D)) :
    (π : ℝ) ^ (-(D : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin D), ‖y - x‖ ^ (-2 * lambdaDim D) * euclidLaplacian D f y =
      -(4 / Real.Gamma (lambdaDim D)) * f x := by
  have hDpos : 0 < D := by omega
  have hlam : 0 < lambdaDim D := lambdaDim_pos (by omega)
  let g : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦ f (x + w)
  have hg_cd : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have hg_supp : HasCompactSupport g := hsupp.comp_homeomorph (Homeomorph.addLeft x)
  have hΔg : ∀ w, euclidLaplacian D f (x + w) = Δ g w := fun w ↦ by
    have heq : g = fun y ↦ f (y + x) := funext fun y ↦ by simp [g, add_comm]
    rw [euclidLaplacian_eq_laplacian D (hf.contDiffAt.of_le (by simp)), heq,
      TauCeti.laplacian_comp_add_right f x, add_comm]
  have hLHS_shift : (∫ y : EuclideanSpace ℝ (Fin D),
        ‖y - x‖ ^ (-2 * lambdaDim D) * euclidLaplacian D f y) =
      ∫ w : EuclideanSpace ℝ (Fin D), ‖w‖ ^ (-2 * lambdaDim D) * Δ g w := by
    rw [← integral_add_left_eq_self
      (fun y ↦ ‖y - x‖ ^ (-2 * lambdaDim D) * euclidLaplacian D f y) x]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp only [add_sub_cancel_left, hΔg w])
  let K : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun ε w ↦ (‖w‖ ^ 2 + ε ^ 2) ^ (-lambdaDim D)
  let K₀ : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦ ‖w‖ ^ (-2 * lambdaDim D)
  have hK₀_loc : LocallyIntegrable K₀ (volume : Measure (EuclideanSpace ℝ (Fin D))) := by
    have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) : ℝ) < -2 * lambdaDim D := by
      rw [finrank_euclideanSpace_fin, ← two_mul_lambdaDim_add_two D]; linarith
    simpa [K₀, norm_sub_rev, sub_zero] using TauCeti.locallyIntegrable_norm_sub_rpow
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin D)))) hs (0 : EuclideanSpace ℝ (Fin D))
  have hK₀_int : Integrable (fun w ↦ K₀ w * Δ g w) :=
    (hK₀_loc.integrable_smul_right_of_hasCompactSupport
      (hg_cd.of_le (by simp)).continuous_laplacian hg_supp.laplacian).congr
      (ae_of_all _ fun _ ↦ rfl)
  have hK_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ≠ 0, |K ε w| ≤ |K₀ w| :=
    eventually_nhdsWithin_of_forall fun ε _ w hw ↦ by
      rw [abs_of_nonneg (rpow_nonneg (by positivity) _),
        abs_of_nonneg (rpow_nonneg (norm_nonneg w) _)]
      have hK0eq : ‖w‖ ^ (-2 * lambdaDim D) = (‖w‖ ^ 2 + 0) ^ (-lambdaDim D) := by
        rw [add_zero, rpow_sq_mul (norm_nonneg w)]; simp [mul_neg]
      change (‖w‖ ^ 2 + ε ^ 2) ^ (-lambdaDim D) ≤ ‖w‖ ^ (-2 * lambdaDim D)
      rw [hK0eq]
      exact TauCeti.sq_add_rpow_le (norm_ne_zero_iff.mpr hw) (sq_nonneg ε) (by linarith)
  have hK_lim : ∀ w ≠ 0, Filter.Tendsto (fun ε ↦ K ε w) (𝓝[>] 0) (𝓝 (K₀ w)) := fun w hw ↦ by
    have hc0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).continuousAt.tendsto (x := (0 : ℝ))
    have hc : Filter.Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Filter.Tendsto.mono_left hc0 nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ (hε : 0 < _) ↦ sq_pos_of_pos hε)
    have hK0eq : (‖w‖ ^ 2 + 0) ^ (-lambdaDim D) = K₀ w := by
      rw [add_zero, rpow_sq_mul (norm_nonneg w)]; simp [K₀, mul_neg]
    exact hK0eq ▸ (TauCeti.tendsto_sq_add_rpow (norm_ne_zero_iff.mpr hw) (-lambdaDim D)).comp hc
  have hLHS_lim : Filter.Tendsto (fun ε ↦ ∫ w : EuclideanSpace ℝ (Fin D), K ε w * Δ g w)
      (𝓝[>] 0) (𝓝 (∫ w : EuclideanSpace ℝ (Fin D), K₀ w * Δ g w)) :=
    TauCeti.tendsto_integral_mul_of_dominated_away
      (by simpa using ae_iff.mp (ae_ne_es hDpos (0 : EuclideanSpace ℝ (Fin D))))
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
        ((continuous_norm.pow 2 |>.add continuous_const).rpow_const fun w ↦
          Or.inl (ne_of_gt (by positivity : 0 < ‖w‖ ^ 2 + ε ^ 2))).aestronglyMeasurable)
      hK₀_int hK_le hK_lim
  have hRHS_eq : ∀ ε : ℝ, 0 < ε →
      (∫ w : EuclideanSpace ℝ (Fin D), K ε w * Δ g w) =
        (-4 * lambdaDim D * (lambdaDim D + 1)) *
          ∫ u : EuclideanSpace ℝ (Fin D), (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2)) * g (ε • u) :=
    fun ε hε ↦ by
      let Ωtop : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin D)) := ⊤
      let phi : 𝓓(Ωtop, ℝ) := TestFunction.mk g (hg_cd.of_le (by simp)) hg_supp (Set.subset_univ _)
      have hKε_cd : ContDiffOn ℝ 2 (K ε) Ωtop := fun w _ ↦
        (((contDiff_norm_sq ℝ).contDiffAt (x := w).add contDiffAt_const).rpow_const_of_ne
          (ne_of_gt (by positivity : 0 < ‖w‖ ^ 2 + ε ^ 2))).of_le le_top |>.contDiffWithinAt
      have hgreen := hKε_cd.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) phi
      simp only [smul_eq_mul] at hgreen
      have h1 : ∀ w, g w * Δ (K ε) w =
          (-4 * lambdaDim D * (lambdaDim D + 1)) *
            (ε ^ 2 * (‖w‖ ^ 2 + ε ^ 2) ^ (-(lambdaDim D + 2)) * g w) := fun w ↦ by
        rw [laplacian_reg_kernel hε w]; ring
      have hch := Measure.integral_comp_smul_of_nonneg
        (volume : Measure (EuclideanSpace ℝ (Fin D)))
        (fun w : EuclideanSpace ℝ (Fin D) ↦
          ε ^ 2 * (‖w‖ ^ 2 + ε ^ 2) ^ (-(lambdaDim D + 2)) * g w) ε (hR := hε.le)
      rw [finrank_euclideanSpace_fin] at hch
      have hch' : (∫ w : EuclideanSpace ℝ (Fin D),
          ε ^ 2 * (‖w‖ ^ 2 + ε ^ 2) ^ (-(lambdaDim D + 2)) * g w) =
          ε ^ D * ∫ u : EuclideanSpace ℝ (Fin D),
            ε ^ 2 * (‖ε • u‖ ^ 2 + ε ^ 2) ^ (-(lambdaDim D + 2)) * g (ε • u) := by
        simpa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero D hε.ne')] using
          (congrArg (ε ^ D * ·) hch).symm
      have hΔK : (∫ w : EuclideanSpace ℝ (Fin D), g w * Δ (K ε) w) =
          (-4 * lambdaDim D * (lambdaDim D + 1)) *
            ∫ u : EuclideanSpace ℝ (Fin D),
              (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2)) * g (ε • u) := by
        simp_rw [h1, integral_const_mul]
        rw [hch', ← integral_const_mul]; congr 1
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have hscale : ε ^ D * (ε ^ 2 * (‖ε • u‖ ^ 2 + ε ^ 2) ^ (-(lambdaDim D + 2))) =
            (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2)) := by
          rw [norm_smul, Real.norm_of_nonneg hε.le, mul_pow,
            show ε ^ 2 * ‖u‖ ^ 2 + ε ^ 2 = ε ^ 2 * (1 + ‖u‖ ^ 2) by ring,
            Real.mul_rpow (sq_nonneg ε) (by positivity), ← Real.rpow_natCast ε 2,
            ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε D]
          calc ε ^ (D : ℝ) * (ε ^ (2 : ℝ) * (ε ^ ((2 : ℝ) * -(lambdaDim D + 2)) *
                  (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2))))
              = (ε ^ (D : ℝ) * ε ^ (2 : ℝ) * ε ^ ((2 : ℝ) * -(lambdaDim D + 2))) *
                  (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2)) := by ring
            _ = _ := by
                rw [← Real.rpow_add hε, ← Real.rpow_add hε,
                  show (D : ℝ) + 2 + 2 * -(lambdaDim D + 2) = 0 by
                    rw [← two_mul_lambdaDim_add_two D]; ring, Real.rpow_zero, one_mul]
        calc ε ^ D * (ε ^ 2 * (‖ε • u‖ ^ 2 + ε ^ 2) ^ (-(lambdaDim D + 2)) * g (ε • u))
            = (ε ^ D * (ε ^ 2 * (‖ε • u‖ ^ 2 + ε ^ 2) ^ (-(lambdaDim D + 2)))) * g (ε • u) := by
                ring
          _ = _ := by rw [hscale]
      have hsw : (∫ w : EuclideanSpace ℝ (Fin D), K ε w * Δ g w) =
          ∫ w : EuclideanSpace ℝ (Fin D), g w * Δ (K ε) w := by
        calc (∫ w, K ε w * Δ g w) = ∫ w, Δ g w * K ε w :=
              integral_congr_ae (ae_of_all _ fun w ↦ mul_comm _ _)
          _ = ∫ w, phi w * Δ (K ε) w := hgreen
          _ = ∫ w, g w * Δ (K ε) w := rfl
      exact hsw.trans hΔK
  obtain ⟨M, hM⟩ := hg_cd.continuous.bounded_above_of_compact_support hg_supp
  have hRHS_lim : Filter.Tendsto
      (fun ε : ℝ ↦ (-4 * lambdaDim D * (lambdaDim D + 1)) *
        ∫ u : EuclideanSpace ℝ (Fin D), (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2)) * g (ε • u))
      (𝓝[>] 0)
      (𝓝 ((-4 * lambdaDim D * (lambdaDim D + 1)) *
        ∫ u : EuclideanSpace ℝ (Fin D), (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2)) * g 0)) := by
    have hlt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) : ℝ) < 2 * (lambdaDim D + 2) := by
      rw [finrank_euclideanSpace_fin, ← two_mul_lambdaDim_add_two D]; linarith
    have hint_w : Integrable (fun u : EuclideanSpace ℝ (Fin D) ↦
        (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2))) := by
      simpa [show -(2 * (lambdaDim D + 2)) / 2 = -(lambdaDim D + 2) by ring] using
        integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin D)) (μ := volume) hlt
    refine Filter.Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2)) * M) ?_ ?_ (hint_w.mul_const M) ?_)
    · exact eventually_nhdsWithin_of_forall fun ε _ ↦
        ((hint_w.aestronglyMeasurable).mul
          (hg_cd.continuous.comp (continuous_const_smul ε)).aestronglyMeasurable)
    · exact eventually_nhdsWithin_of_forall fun ε _ ↦ ae_of_all _ fun u ↦ by
        rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg (by positivity) _)]
        exact mul_le_mul_of_nonneg_left (hM (ε • u)) (rpow_nonneg (by positivity) _)
    · exact ae_of_all _ fun u ↦ by
        refine Filter.Tendsto.const_mul _ ?_
        have hsm : Filter.Tendsto (fun ε : ℝ ↦ ε • u) (𝓝[>] 0) (𝓝 0) := by
          have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
            Filter.Tendsto.mono_left Filter.tendsto_id nhdsWithin_le_nhds
          simpa [zero_smul] using hid.smul (tendsto_const_nhds (x := u))
        exact hg_cd.continuous.continuousAt.tendsto.comp hsm
  have hRHS_val : (-4 * lambdaDim D * (lambdaDim D + 1)) *
        ∫ u : EuclideanSpace ℝ (Fin D), (1 + ‖u‖ ^ 2) ^ (-(lambdaDim D + 2)) * g 0 =
      -(4 / Real.Gamma (lambdaDim D)) * f x * π ^ ((D : ℝ) / 2) := by
    rw [integral_mul_const, integral_one_add_norm_sq_neg_lambda_sub_two hD]
    have hGlam : Real.Gamma (lambdaDim D) ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    have hlam1 : lambdaDim D + 1 ≠ 0 := by linarith
    simp only [g, add_zero]; field_simp
  have heq_lim := tendsto_nhds_unique hLHS_lim
    (hRHS_lim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (hRHS_eq ε hε).symm))
  rw [hLHS_shift, heq_lim, hRHS_val, ← mul_assoc, mul_comm ((π : ℝ) ^ (-(D : ℝ) / 2)),
    mul_assoc, ← rpow_add pi_pos, show -(D : ℝ) / 2 + (D : ℝ) / 2 = 0 by ring, rpow_zero, mul_one]

/-- Weight-1 scalar propagator Green's identity (`gft2.tex:360, 932`):
$\pi^{-D/2} \int_{\mathbb{R}^D} Q^\emptyset_1(x, y) \Delta f(y) \, \mathrm{d}^D y =
-\frac{4}{\Gamma(\lambda)} f(x)$. -/
theorem integral_numPropagator_one_mul_laplacian {D : ℕ} (hD : 3 ≤ D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin D)) :
    (π : ℝ) ^ (-(D : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin D), numPropagator D 1 Fin.elim0 x y * euclidLaplacian D f y =
      -(4 / Real.Gamma (lambdaDim D)) * f x := by
  have hDpos : 0 < D := by omega
  rw [← integral_norm_sub_neg_two_mul_lambda_mul_laplacian hD hf hsupp x]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_ne_es hDpos x] with y hyx
  rw [numPropagator_of_ne D 1 Fin.elim0 hyx.symm, Fin.prod_univ_zero, one_mul]
  simp only [Nat.cast_zero, add_zero, mul_one, neg_mul]

/-- Higher-spin Green's identity corollary (`\label{Qdelta}`, `gft2.tex:360, 932`):
pairing $Q^\emptyset_1(x, \cdot)$ with $\Delta (\partial^\alpha f)$ recovers
$-\frac{4}{\Gamma(\lambda)} \partial^\alpha f(x)$. -/
theorem green_laplacian_higher_spin_corollary {D : ℕ} (hD : 3 ≤ D) {k : ℕ} (α : Fin k → Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin D)) :
    (π : ℝ) ^ (-(D : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin D),
          numPropagator D 1 Fin.elim0 x y *
            euclidLaplacian D (fun z ↦ iteratedFDeriv ℝ k f z
              (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ))) y =
      -(4 / Real.Gamma (lambdaDim D)) *
        iteratedFDeriv ℝ k f x (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)) := by
  let v : Fin k → EuclideanSpace ℝ (Fin D) := fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)) ℝ v
  exact integral_numPropagator_one_mul_laplacian hD
    (ev.contDiff.comp (hf.iteratedFDeriv_right (i := k) (m := ∞) (by simp)))
    ((hsupp.iteratedFDeriv k).comp_left ev.map_zero) x

/-! ### 5. Iterated $(k + 1)$-Edge Weight-1 Chain & Log-Divergent Limits -/

/-- Recursive $(k + 1)$-edge chain of scalar weight-1 propagators (`\label{eqappendk}`,
`gft2.tex:1409--1463`). -/
def scalarWeightOneChain (D : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ
  | 0, x, z => numPropagator D 1 Fin.elim0 x z
  | k + 1, x, z =>
    (π : ℝ) ^ (-(D : ℝ) / 2) *
      ∫ y : EuclideanSpace ℝ (Fin D),
        scalarWeightOneChain D k x y * numPropagator D 1 Fin.elim0 y z

@[simp]
theorem scalarWeightOneChain_zero (D : ℕ) (x z : EuclideanSpace ℝ (Fin D)) :
    scalarWeightOneChain D 0 x z = numPropagator D 1 Fin.elim0 x z := rfl

theorem scalarWeightOneChain_succ (D k : ℕ) (x z : EuclideanSpace ℝ (Fin D)) :
    scalarWeightOneChain D (k + 1) x z =
      (π : ℝ) ^ (-(D : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin D),
          scalarWeightOneChain D k x y * numPropagator D 1 Fin.elim0 y z := rfl

/-- Exact $(k + 1)$-edge weight-1 chain representation (`\label{eqappendk}`, `gft2.tex:1409--1463`):
for $\lambda > k + 1$,
$Q^\emptyset_{1 - k/\lambda}(x, z) = \frac{\Gamma(\lambda)^{k + 1} k!}{\Gamma(\lambda - k)}
(\text{scalarWeightOneChain } D\ k\ x\ z)$. -/
theorem numPropagator_one_sub_div_eq_scalarWeightOneChain {D : ℕ} (hD : 3 ≤ D) :
    ∀ (k : ℕ), ((k + 1 : ℕ) : ℝ) < lambdaDim D →
      ∀ {x z : EuclideanSpace ℝ (Fin D)}, x ≠ z →
        numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 x z =
          (Real.Gamma (lambdaDim D) ^ (k + 1) * (k ! : ℝ) /
            Real.Gamma (lambdaDim D - (k : ℝ))) *
            scalarWeightOneChain D k x z := by
  intro k; induction k with
  | zero =>
    intro _ x z _; have hGlam : Real.Gamma (lambdaDim D) ≠ 0 :=
      (Real.Gamma_pos_of_pos (lambdaDim_pos (by omega))).ne'
    simp [div_self hGlam]
  | succ k ih =>
    intro hk x z hxz
    have hlam : 0 < lambdaDim D := lambdaDim_pos (by omega)
    have hk_lt : ((k + 1 : ℕ) : ℝ) < lambdaDim D :=
      (by norm_cast; omega : ((k + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ)).trans hk
    have hkl : (k : ℝ) < lambdaDim D :=
      (by norm_cast; omega : (k : ℝ) < ((k + 1 : ℕ) : ℝ)).trans hk_lt
    set c : ℝ := Real.Gamma (lambdaDim D) ^ (k + 1) * (k ! : ℝ) /
      Real.Gamma (lambdaDim D - (k : ℝ))
    have hconv := integral_scalar_chain_convolution hD
      (ν := 1 - (k : ℝ) / lambdaDim D) (μ := 1)
      (by rw [sub_pos, div_lt_one hlam]; exact hkl) one_pos
      (by linarith [div_nonneg (Nat.cast_nonneg k) hlam.le, div_pos one_pos hlam])
      (by linarith [div_pos one_pos hlam])
      (by
        have hk1 : (k : ℝ) + 1 < lambdaDim D := by exact_mod_cast hk_lt
        rw [show (1 - (k : ℝ) / lambdaDim D) + 1 = 1 + 1 - (k : ℝ) / lambdaDim D by ring,
          show 1 + 1 / lambdaDim D < 1 + 1 - (k : ℝ) / lambdaDim D ↔
            (k : ℝ) / lambdaDim D + 1 / lambdaDim D < 1 by constructor <;> intro h <;> linarith,
          ← add_div, div_lt_one hlam]; exact hk1) hxz
    have hν' : (1 - (k : ℝ) / lambdaDim D) + 1 - 1 - 1 / lambdaDim D =
        1 - ((k + 1 : ℕ) : ℝ) / lambdaDim D := by push_cast; ring
    have hlamk1 : Real.Gamma (lambdaDim D - ((k + 1 : ℕ) : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by push_cast at hk ⊢; linarith)).ne'
    have hGlam : Real.Gamma (lambdaDim D) ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    have hGk : Real.Gamma (lambdaDim D - (k : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by push_cast at hk_lt ⊢; linarith)).ne'
    have hk1ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hcoeff : chainConvolutionCoeff (lambdaDim D) (1 - (k : ℝ) / lambdaDim D) 1 0 0 =
        Real.Gamma (lambdaDim D - ((k + 1 : ℕ) : ℝ)) /
          (Real.Gamma (lambdaDim D - (k : ℝ)) * Real.Gamma (lambdaDim D) *
            ((k + 1 : ℕ) : ℝ)) := by
      rw [chainConvolutionCoeff_def]
      simp only [Nat.cast_zero, zero_div, add_zero, sub_zero, sub_self, mul_zero, add_zero, mul_one]
      rw [show 1 + lambdaDim D * (1 - (1 - (k : ℝ) / lambdaDim D)) = ((k : ℝ) + 1) by
          field_simp [hlam.ne']; ring,
        show lambdaDim D * (1 - (k : ℝ) / lambdaDim D + 1 - 1) - 1 =
          lambdaDim D - ((k + 1 : ℕ) : ℝ) by push_cast; field_simp [hlam.ne']; ring,
        show 2 + lambdaDim D * (2 - (1 - (k : ℝ) / lambdaDim D) - 1) = ((k : ℝ) + 1) + 1 by
          field_simp [hlam.ne']; ring,
        show lambdaDim D * (1 - (k : ℝ) / lambdaDim D) = lambdaDim D - (k : ℝ) by
          field_simp [hlam.ne'],
        Real.Gamma_one, mul_one, Real.Gamma_add_one (by positivity : (k : ℝ) + 1 ≠ 0),
        show Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) by simpa using Real.Gamma_nat_eq_factorial k]
      have hkfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      push_cast; field_simp
    have hae_int : (∫ y : EuclideanSpace ℝ (Fin D),
        numPropagator D (1 - (k : ℝ) / lambdaDim D) Fin.elim0 x y *
          numPropagator D 1 Fin.elim0 y z) =
        c * ∫ y : EuclideanSpace ℝ (Fin D),
          scalarWeightOneChain D k x y * numPropagator D 1 Fin.elim0 y z := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [ae_ne_es (by omega : 0 < D) x] with y hyx
      rw [ih hk_lt hyx.symm]; dsimp only [c]; ring
    rw [hν', hcoeff, hae_int] at hconv
    set S : ℝ := (π : ℝ) ^ (-(D : ℝ) / 2) *
      ∫ y : EuclideanSpace ℝ (Fin D), scalarWeightOneChain D k x y * numPropagator D 1 Fin.elim0 y z
    have hconv' : c * S =
        numPropagator D (1 - ((k + 1 : ℕ) : ℝ) / lambdaDim D) Fin.elim0 x z *
          (Real.Gamma (lambdaDim D - ((k + 1 : ℕ) : ℝ)) /
            (Real.Gamma (lambdaDim D - (k : ℝ)) * Real.Gamma (lambdaDim D) *
              ((k + 1 : ℕ) : ℝ))) := by
      calc c * S = (π : ℝ) ^ (-(D : ℝ) / 2) * (c * ∫ y, scalarWeightOneChain D k x y *
              numPropagator D 1 Fin.elim0 y z) := by dsimp only [S]; ring
        _ = _ := by rw [hconv]; ring
    have hQ := eq_div_of_mul_eq (by positivity) hconv'.symm
    rw [scalarWeightOneChain_succ]; change _ = _ * S
    rw [hQ, Nat.factorial_succ, Nat.cast_mul]; dsimp only [c]; rw [pow_succ]; push_cast
    field_simp; ring

/-- Exact log-divergent chain convolution identity (`gft2.tex:1344`):
for $D \ge 3$ and $-\lambda < a\varepsilon < 0$,
$\pi^{-D/2} \int_{\mathbb{R}^D} Q^\emptyset_{1 + (1 + a\varepsilon)/\lambda}(x, y)
Q^\emptyset_1(y, z) \, \mathrm{d}^D y =
-\frac{Q^\emptyset_{1 + a\varepsilon/\lambda}(x, z)}
{a\varepsilon (\lambda + a\varepsilon) \Gamma(\lambda)}$. -/
theorem integral_log_divergent_chain {D : ℕ} (hD : 3 ≤ D) {a ε : ℝ}
    (haε_lo : -lambdaDim D < a * ε) (haε_hi : a * ε < 0)
    {x z : EuclideanSpace ℝ (Fin D)} (hxz : x ≠ z) :
    (π : ℝ) ^ (-(D : ℝ) / 2) *
        (∫ y : EuclideanSpace ℝ (Fin D),
          numPropagator D (1 + (1 + a * ε) / lambdaDim D) Fin.elim0 x y *
            numPropagator D 1 Fin.elim0 y z) =
      -numPropagator D (1 + a * ε / lambdaDim D) Fin.elim0 x z /
        (a * ε * (lambdaDim D + a * ε) * Real.Gamma (lambdaDim D)) := by
  have hlam : 0 < lambdaDim D := lambdaDim_pos (by omega)
  have hconv := integral_scalar_chain_convolution hD
    (ν := 1 + (1 + a * ε) / lambdaDim D) (μ := 1)
    (by
      rw [show 1 + (1 + a * ε) / lambdaDim D = (lambdaDim D + (1 + a * ε)) / lambdaDim D by
        field_simp [hlam.ne']]; exact div_pos (by linarith) hlam)
    one_pos
    (by linarith [div_lt_div_of_pos_right (by linarith : 1 + a * ε < 1) hlam])
    (by linarith [div_pos one_pos hlam])
    (by
      have hpos : 0 < (lambdaDim D + a * ε) / lambdaDim D := div_pos (by linarith) hlam
      have heq : 1 + (1 + a * ε) / lambdaDim D + 1 - (1 + 1 / lambdaDim D) =
          (lambdaDim D + a * ε) / lambdaDim D := by field_simp [hlam.ne']; ring
      linarith) hxz
  have hν' : (1 + (1 + a * ε) / lambdaDim D) + 1 - 1 - 1 / lambdaDim D =
      1 + a * ε / lambdaDim D := by ring
  have hcoeff : chainConvolutionCoeff (lambdaDim D) (1 + (1 + a * ε) / lambdaDim D) 1 0 0 =
      -1 / (a * ε * (lambdaDim D + a * ε) * Real.Gamma (lambdaDim D)) := by
    rw [chainConvolutionCoeff_def]
    simp only [Nat.cast_zero, zero_div, add_zero, sub_zero, sub_self, mul_zero, add_zero, mul_one]
    rw [show 1 + lambdaDim D * (1 - (1 + (1 + a * ε) / lambdaDim D)) = -(a * ε) by
        field_simp [hlam.ne']; ring,
      show lambdaDim D * ((1 + (1 + a * ε) / lambdaDim D) + 1 - 1) - 1 = lambdaDim D + a * ε by
        field_simp [hlam.ne']; ring,
      show 2 + lambdaDim D * (2 - (1 + (1 + a * ε) / lambdaDim D) - 1) = -(a * ε) + 1 by
        field_simp [hlam.ne']; ring,
      show lambdaDim D * (1 + (1 + a * ε) / lambdaDim D) = (lambdaDim D + a * ε) + 1 by
        field_simp [hlam.ne']; ring,
      Real.Gamma_one, mul_one, Real.Gamma_add_one (by linarith : lambdaDim D + a * ε ≠ 0),
      Real.Gamma_add_one (by linarith : -(a * ε) ≠ 0)]
    have hG1 : Real.Gamma (-(a * ε)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (lambdaDim D + a * ε) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma (lambdaDim D) ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    field_simp
  rw [hconv, hν', hcoeff]; ring

/-- Second-order $\epsilon$-expansion of the log-divergent scalar propagator (`gft2.tex:1348`):
for $D \ge 3$ ($D = 2\lambda + 2$) and $x \neq y$,
$Q^\emptyset_{1 + (1 + a\varepsilon)/\lambda}(x, y) = \|y - x\|^{-D}(1 - 2a\varepsilon\log\|y - x\|)
+ O(\varepsilon^2)$ as $\varepsilon \to 0$. -/
theorem numPropagator_log_divergent_isBigO {D : ℕ} (hD : 3 ≤ D) (a : ℝ)
    {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y) :
    (fun ε : ℝ ↦
        numPropagator D (1 + (1 + a * ε) / lambdaDim D) Fin.elim0 x y -
          (1 / ‖y - x‖ ^ D) * (1 - 2 * a * ε * Real.log ‖y - x‖)) =O[𝓝 0]
      fun ε : ℝ ↦ ε ^ 2 := by
  have hlam : 0 < lambdaDim D := lambdaDim_pos (by omega)
  have hr : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy.symm
  have hval : ∀ ε : ℝ, numPropagator D (1 + (1 + a * ε) / lambdaDim D) Fin.elim0 x y =
      (1 / ‖y - x‖ ^ D) * Real.exp (-2 * a * Real.log ‖y - x‖ * ε) := fun ε ↦ by
    rw [numPropagator_of_ne D _ Fin.elim0 hxy, Fin.prod_univ_zero, one_mul,
      show -(2 * lambdaDim D * (1 + (1 + a * ε) / lambdaDim D) + ((0 : ℕ) : ℝ)) =
        -(D : ℝ) + -2 * a * ε by
          push_cast; field_simp [hlam.ne']; rw [← two_mul_lambdaDim_add_two D]; ring,
      Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_natCast, one_div, Real.rpow_def_of_pos hr]
    congr 1; congr 1; ring
  have hexp :
      (fun ε : ℝ ↦ Real.exp (-2 * a * Real.log ‖y - x‖ * ε) -
          (1 - 2 * a * ε * Real.log ‖y - x‖)) =O[𝓝 0]
        fun ε : ℝ ↦ (-2 * a * Real.log ‖y - x‖ * ε) ^ 2 := by
    have ht : Filter.Tendsto (fun ε : ℝ ↦ -2 * a * Real.log ‖y - x‖ * ε) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul (-2 * a * Real.log ‖y - x‖)).continuousAt.tendsto
        (x := (0 : ℝ))
    have h0 := (Real.exp_sub_sum_range_isBigO_pow 2).comp_tendsto ht
    refine h0.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, div_one]
    ring
  have hscale : (fun ε : ℝ ↦ (-2 * a * Real.log ‖y - x‖ * ε) ^ 2) =O[𝓝 0] fun ε : ℝ ↦ ε ^ 2 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(-2 * a * Real.log ‖y - x‖) ^ 2, Filter.Eventually.of_forall fun ε ↦ ?_⟩
    rw [mul_pow, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hres := (hexp.trans hscale).const_mul_left (1 / ‖y - x‖ ^ D)
  refine hres.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [hval ε]; ring

end Papers.arxiv_2504_05850
