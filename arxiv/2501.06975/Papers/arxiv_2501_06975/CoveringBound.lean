module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Kyeongsik Nam, Jinwon Sohn,
   "Monotone Curve Estimation via Convex Duality", arXiv:2501.06975 (v2),
   https://arxiv.org/abs/2501.06975v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06975.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Covering Bounds, Proximal Estimates, and Gaussian Tail Expectations

Analytical tools for the statistical error analysis of *Monotone Curve Estimation via Convex
Duality* (`arXiv:2501.06975v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- The simple inverse-root bound `\eqref{simplefact}` for $1$-strongly monotone functions and
  uniform growth/Lipschitz bounds on $\mathrm{prox}_{f}(s)$ for $f \in \mathcal{C}_{\mathbf{m}}$,
  plus $1$-Lipschitzness of differences of monotone $1$-Lipschitz functions.
- Explicit $\delta$-covering number bounds for `lipOneSet a₁ a₂ b₁ b₂` under the supremum norm
  (`Lemma \ref{coveringnum}` and `\eqref{entropy}`).
- Gaussian tail integral and layer-cake expectation bounds from a sub-Gaussian union bound.

## Main declarations

- `Papers.arxiv_2501_06975.abs_le_of_stronglyMonotone_eq_zero`: inverse-root bound
  `\eqref{simplefact}`.
- `Papers.arxiv_2501_06975.monotone_proximalMap_of_mem_admissibleClass`,
  `lipschitzWith_one_proximalMap`, `abs_proximalMap_zero_le_of_mem_admissibleClass`,
  `abs_proximalMap_le_of_mem_admissibleClass`, `abs_sub_proximalMap_le_of_mem_admissibleClass`:
  monotonicity, $1$-Lipschitzness, and uniform bounds for $\mathrm{prox}_f$ on
  $\mathcal{C}_{\mathbf{m}}$.
- `Papers.arxiv_2501_06975.lipschitzWith_one_sub_of_monotone_lipschitzWith_one`: the difference
  of two monotone $1$-Lipschitz real functions is $1$-Lipschitz.
- `Papers.arxiv_2501_06975.lipOneSet`, `coveringNumber_lipOneSet_le`,
  `coveringNumber_lipOneSet_ne_top`, `log_coveringNumber_lipOneSet_le_add`,
  `log_coveringNumber_lipOneSet_le`, `log_two_mul_coveringNumber_lipOneSet_le`,
  `exists_fin_cover_lipOneSet`: Lemma `coveringnum` and `\eqref{entropy}`.
- `Papers.arxiv_2501_06975.integral_gaussian_tail_le`, `expectation_le_of_tail_min_exp`,
  `expectation_le_of_tail_min_exp_sqrt_log`, `expectation_div_le_of_tail_min_exp_n`: Gaussian tail
  and layer-cake expectation bounds.

## Source correspondence

- `supp_monotone.tex` lines 46–79: `lipOneSet`, `coveringNumber_lipOneSet_le`,
  `log_coveringNumber_lipOneSet_le_add`, `log_coveringNumber_lipOneSet_le`,
  `log_two_mul_coveringNumber_lipOneSet_le`.
- `supp_monotone.tex` lines 202–212: `abs_le_of_stronglyMonotone_eq_zero`,
  `abs_proximalMap_zero_le_of_mem_admissibleClass`, `abs_proximalMap_le_of_mem_admissibleClass`,
  `lipschitzWith_one_sub_of_monotone_lipschitzWith_one`, `log_two_mul_coveringNumber_lipOneSet_le`.
- `supp_monotone.tex` lines 238–249: `integral_gaussian_tail_le`,
  `expectation_le_of_tail_min_exp`, `expectation_div_le_of_tail_min_exp_n`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_06975

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### Part 1: Inverse-root bound and proximal map regularity -/

section ProximalBounds

/-- Simple inverse-root bound: if `φ : ℝ → ℝ` satisfies `φ y - φ x ≥ y - x` for `x < y`
and `φ z = 0`, then `|z| ≤ |φ 0|`. -/
theorem abs_le_of_stronglyMonotone_eq_zero {φ : ℝ → ℝ} {z : ℝ}
    (hmono : ∀ x y : ℝ, x < y → y - x ≤ φ y - φ x) (hz : φ z = 0) :
    |z| ≤ |φ 0| := by
  rcases lt_trichotomy z 0 with hzlt | rfl | hzgt
  · have hstep := hmono z 0 hzlt; rw [hz, sub_zero, zero_sub] at hstep
    rw [abs_of_neg hzlt]; exact hstep.trans (le_abs_self (φ 0))
  · simp
  · have hstep := hmono 0 z hzgt; rw [hz, sub_zero, zero_sub] at hstep
    rw [abs_of_pos hzgt]; exact hstep.trans (neg_le_abs (φ 0))

/-- The proximal map of an admissible function `f ∈ admissibleClass m₀ m₁ m₂ m₃` is
`1`-Lipschitz. -/
theorem lipschitzWith_one_proximalMap {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) :
    LipschitzWith 1 (fun s : ℝ ↦ TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s) := by
  have hplc := isProperLscConvex_coe_of_mem_admissibleClass hf
  exact TauCeti.lipschitzWith_proximalMap hplc.isProper hplc.convex_epigraph
    hplc.lowerSemicontinuous one_pos

/-- The proximal map of an admissible function `f ∈ admissibleClass m₀ m₁ m₂ m₃` is
monotone nondecreasing. -/
theorem monotone_proximalMap_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) :
    Monotone (fun s : ℝ ↦ TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s) := by
  have hplc := isProperLscConvex_coe_of_mem_admissibleClass hf
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hsq := TauCeti.norm_proximalMap_sub_sq_le_inner hplc.isProper hplc.convex_epigraph
      hplc.lowerSemicontinuous one_pos y x
    have hinner : inner ℝ (TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 y -
        TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 x) (y - x) =
        (TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 y -
          TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 x) * (y - x) := by
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    linarith [nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (hsq.trans_eq hinner))
      (sub_pos.mpr hlt)]

/-- The difference of two monotone `1`-Lipschitz real functions is `1`-Lipschitz. -/
theorem lipschitzWith_one_sub_of_monotone_lipschitzWith_one {u v : ℝ → ℝ}
    (hu_mono : Monotone u) (hu_lip : LipschitzWith 1 u)
    (hv_mono : Monotone v) (hv_lip : LipschitzWith 1 v) :
    LipschitzWith 1 (fun s ↦ u s - v s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm (u x - v x), dist_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hu2 := hu_lip.dist_le_mul y x; have hv2 := hv_lip.dist_le_mul y x
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy),
    abs_of_nonneg (sub_nonneg.mpr (hu_mono hxy))] at hu2
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy),
    abs_of_nonneg (sub_nonneg.mpr (hv_mono hxy))] at hv2
  rw [abs_sub_comm, abs_le]; constructor <;> linarith [hu_mono hxy, hv_mono hxy]

private lemma deriv_add_proximalMap_eq {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) (s : ℝ) :
    deriv f (TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s) +
      TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s = s := by
  have hplc := isProperLscConvex_coe_of_mem_admissibleClass hf
  set p := TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hplc.isProper hplc.convex_epigraph
    hplc.lowerSemicontinuous one_pos s
  simp only [NNReal.coe_one, inv_one, one_smul] at hsub
  have hineq : ∀ t : ℝ, f p + (t - p) * (s - p) ≤ f t := fun t ↦ by
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ ℝ) f).mp hsub t
    change f p + inner ℝ (t - p) (s - p) ≤ f t at h1
    rw [RCLike.inner_apply, conj_trivial] at h1; linarith
  have hmin : IsLocalMin (fun t : ℝ ↦ f t - (s - p) * t) p :=
    Filter.Eventually.of_forall fun t ↦ by dsimp only; linarith [hineq t]
  have hdiff : DifferentiableAt ℝ f p :=
    ((mem_admissibleClass_iff.mp hf).1.differentiable (by decide)) p
  have hderiv : HasDerivAt (fun t : ℝ ↦ f t - (s - p) * t) (deriv f p - (s - p)) p := by
    simpa using hdiff.hasDerivAt.fun_sub ((hasDerivAt_id p).const_mul (s - p))
  linarith [hmin.hasDerivAt_eq_zero hderiv]

/-- For `f ∈ admissibleClass m₀ m₁ m₂ m₃`, `|prox_f(0)| ≤ m₁`. -/
theorem abs_proximalMap_zero_le_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) :
    |TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 0| ≤ m₁ := by
  have hmem := mem_admissibleClass_iff.mp hf
  have hconv : ConvexOn ℝ Set.univ f := convexOn_of_mem_admissibleClass hf
  have hdiff : Differentiable ℝ f := hmem.1.differentiable (by decide)
  have hmono : Monotone (deriv f) := fun x y hxy ↦
    hconv.monotoneOn_deriv (fun z _ ↦ hdiff z) (Set.mem_univ x) (Set.mem_univ y) hxy
  have hle := abs_le_of_stronglyMonotone_eq_zero (φ := fun t ↦ deriv f t + t)
    (fun x y hxy ↦ by linarith [hmono hxy.le]) (deriv_add_proximalMap_eq hf 0)
  rw [add_zero] at hle
  exact hle.trans hmem.2.2.1

/-- For `f ∈ admissibleClass m₀ m₁ m₂ m₃` and `s : ℝ`, `|prox_f(s)| ≤ m₁ + |s|`. -/
theorem abs_proximalMap_le_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) (s : ℝ) :
    |TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s| ≤ m₁ + |s| := by
  have h0 := abs_proximalMap_zero_le_of_mem_admissibleClass hf
  have hdist := (lipschitzWith_one_proximalMap hf).dist_le_mul s 0
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_zero] at hdist
  have htri := abs_sub_le (TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s)
    (TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 0) 0
  simp only [sub_zero] at htri; linarith

/-- For `f, g ∈ admissibleClass m₀ m₁ m₂ m₃` and `s : ℝ`, the difference of their proximal maps
satisfies `|prox_f(s) - prox_g(s)| ≤ 2 * m₁ + |s|`. -/
theorem abs_sub_proximalMap_le_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f g : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) (hg : g ∈ admissibleClass m₀ m₁ m₂ m₃) (s : ℝ) :
    |TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s -
        TauCeti.proximalMap (fun t ↦ (g t : EReal)) 1 s| ≤ 2 * m₁ + |s| := by
  set p := TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1
  set q := TauCeti.proximalMap (fun t ↦ (g t : EReal)) 1
  have huv := lipschitzWith_one_sub_of_monotone_lipschitzWith_one
    (monotone_proximalMap_of_mem_admissibleClass hf) (lipschitzWith_one_proximalMap hf)
    (monotone_proximalMap_of_mem_admissibleClass hg) (lipschitzWith_one_proximalMap hg)
  have hdist := huv.dist_le_mul s 0
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_zero] at hdist
  have hu0 := abs_proximalMap_zero_le_of_mem_admissibleClass hf
  have hv0 := abs_proximalMap_zero_le_of_mem_admissibleClass hg
  have htri := abs_sub_le (p s - q s) (p 0 - q 0) 0
  have huv0 := abs_sub_le (p 0) 0 (q 0)
  simp only [sub_zero, zero_sub, abs_neg] at htri huv0; linarith

end ProximalBounds

/-! ### Part 2: Covering number of `1`-Lipschitz functions on compact intervals -/

section CoveringNumber

/-- The set of `1`-Lipschitz bounded continuous functions on `[a₁, a₂]` taking values in
`[b₁, b₂]`. -/
def lipOneSet (a₁ a₂ b₁ b₂ : ℝ) : Set ((Set.Icc a₁ a₂) →ᵇ ℝ) :=
  {φ : (Set.Icc a₁ a₂) →ᵇ ℝ | (∀ x, φ x ∈ Set.Icc b₁ b₂) ∧ LipschitzWith 1 φ}

theorem lipOneSet_def (a₁ a₂ b₁ b₂ : ℝ) :
    lipOneSet a₁ a₂ b₁ b₂ =
      {φ : (Set.Icc a₁ a₂) →ᵇ ℝ | (∀ x, φ x ∈ Set.Icc b₁ b₂) ∧ LipschitzWith 1 φ} :=
  (rfl)

@[simp, grind =]
theorem mem_lipOneSet_iff {a₁ a₂ b₁ b₂ : ℝ} {φ : Set.Icc a₁ a₂ →ᵇ ℝ} :
    φ ∈ lipOneSet a₁ a₂ b₁ b₂ ↔ (∀ x, φ x ∈ Set.Icc b₁ b₂) ∧ LipschitzWith 1 φ :=
  Iff.rfl

/-- Whenever `b₁ ≤ b₂`, `lipOneSet a₁ a₂ b₁ b₂` is nonempty (containing the constant function
`b₁`). -/
theorem nonempty_lipOneSet {a₁ a₂ b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    (lipOneSet a₁ a₂ b₁ b₂).Nonempty := by
  refine ⟨BoundedContinuousFunction.const (Set.Icc a₁ a₂) b₁, fun _ ↦ ⟨le_rfl, hb⟩, ?_⟩
  simpa using (LipschitzWith.const b₁ : LipschitzWith 0 (fun _ : Set.Icc a₁ a₂ ↦ b₁)).weaken
    zero_le_one

private abbrev DiscreteLip (k m : ℕ) : Type :=
  { d : Fin (2 * k + 1) → Fin (2 * m + 1) //
    ∀ i : Fin (2 * k), Int.natAbs ((d i.succ : ℤ) - (d i.castSucc : ℤ)) ≤ 1 }

private lemma card_discreteLip_le (k m : ℕ) :
    Nat.card (DiscreteLip k m) ≤ (2 * m + 1) * 3 ^ (2 * k) := by
  classical
  let f : DiscreteLip k m → Fin (2 * m + 1) × (Fin (2 * k) → Fin 3) := fun d ↦
    (d.1 0, fun i ↦ ⟨((d.1 i.succ : ℤ) - (d.1 i.castSucc : ℤ) + 1).toNat, by
      have hi := d.2 i; omega⟩)
  have hf_inj : Function.Injective f := by
    intro d₁ d₂ heq
    have h0 : (d₁.1 0 : ℕ) = d₂.1 0 := congrArg (fun p ↦ (p.1 : ℕ)) heq
    have hstep : ∀ i : Fin (2 * k), (d₁.1 i.succ : ℤ) - (d₁.1 i.castSucc : ℤ) =
        (d₂.1 i.succ : ℤ) - (d₂.1 i.castSucc : ℤ) := fun i ↦ by
      have hfi := congrArg (fun p ↦ (p.2 i : ℕ)) heq; dsimp only [f] at hfi
      have h1 := d₁.2 i; have h2 := d₂.2 i; omega
    have hcast : ∀ n : ℕ, (hn : n < 2 * k + 1) → (d₁.1 ⟨n, hn⟩ : ℕ) = d₂.1 ⟨n, hn⟩ := fun n ↦ by
      induction n with
      | zero => intro _; simpa using h0
      | succ n ih =>
          intro hn; have hs := hstep ⟨n, by omega⟩; have := ih (by omega)
          simp only [Fin.succ_mk, Fin.castSucc_mk] at hs; omega
    exact Subtype.ext (funext fun j ↦ Fin.ext (by simpa [Fin.eta] using hcast j.1 j.2))
  simpa [Nat.card_prod, Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective f hf_inj

private lemma sum_ramp_eq (N : ℕ) (x₀ δ x : ℝ) (hδ : 0 ≤ δ) :
    ∑ i : Fin N, max 0 (min δ (x - (x₀ + (i : ℝ) * δ))) =
      max 0 (min ((N : ℝ) * δ) (x - x₀)) := by
  induction N with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
      rw [max_eq_left (min_le_left 0 (x - x₀))]
  | succ N ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add,
        Nat.cast_one]
      rw [ih]
      have hA : 0 ≤ (N : ℝ) * δ := mul_nonneg (Nat.cast_nonneg N) hδ
      set u := x - x₀; set A := (N : ℝ) * δ
      rw [show x - (x₀ + A) = u - A by ring, show (N + 1 : ℝ) * δ = A + δ by ring]
      simp only [max_def, min_def]; split_ifs <;> linarith

private lemma sum_fin_lt_sub {N : ℕ} (g : Fin (N + 1) → ℝ) (n : ℕ) (hn : n ≤ N) :
    (∑ i : Fin N, if (i : ℕ) < n then g i.succ - g i.castSucc else 0) =
      g ⟨n, Nat.lt_succ_of_le hn⟩ - g 0 := by
  induction n with
  | zero => simp [Fin.zero_eta]
  | succ n ih =>
      have hsplit : ∀ i : Fin N,
          (if (i : ℕ) < n + 1 then g i.succ - g i.castSucc else 0) =
            (if (i : ℕ) < n then g i.succ - g i.castSucc else 0) +
              (if i = ⟨n, hn⟩ then g i.succ - g i.castSucc else 0) := fun i ↦ by
        by_cases h1 : (i : ℕ) < n + 1
        · by_cases h2 : (i : ℕ) < n
          · have hne : i ≠ ⟨n, hn⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
            simp [h1, h2, hne]
          · have heq : i = ⟨n, hn⟩ := Fin.ext (by dsimp; omega)
            simp [heq]
        · have h2 : ¬(i : ℕ) < n := by omega
          have hne : i ≠ ⟨n, hn⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2, hne]
      rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, ih (by omega),
        Finset.sum_ite_eq' Finset.univ (⟨n, hn⟩ : Fin N) (fun i ↦ g i.succ - g i.castSucc)]
      simp only [Finset.mem_univ, ↓reduceIte, Fin.succ_mk, Fin.castSucc_mk]; ring

private def gridPoint (a₀ δ : ℝ) (k : ℕ) (i : Fin (2 * k + 1)) : ℝ :=
  a₀ + ((i : ℝ) - k) * δ

private def interpFun (a₀ b₀ δ : ℝ) (k m : ℕ) (d : DiscreteLip k m) (x : ℝ) : ℝ :=
  (b₀ + ((d.1 0 : ℝ) - m) * δ) +
    ∑ i : Fin (2 * k), ((d.1 i.succ : ℝ) - (d.1 i.castSucc : ℝ)) *
      max 0 (min δ (x - (a₀ - (k : ℝ) * δ + (i : ℝ) * δ)))

private lemma interpFun_lipschitzWith {a₀ b₀ δ : ℝ} {k m : ℕ} (hδ : 0 ≤ δ)
    (d : DiscreteLip k m) : LipschitzWith 1 (interpFun a₀ b₀ δ k m d) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm (interpFun _ _ _ _ _ _ x), dist_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm]
  let r : Fin (2 * k) → ℝ → ℝ := fun i t ↦ max 0 (min δ (t - (a₀ - (k : ℝ) * δ + (i : ℝ) * δ)))
  have hr_mono : ∀ i : Fin (2 * k), 0 ≤ r i y - r i x := fun i ↦
    sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right hxy _)))
  have hdiff : interpFun a₀ b₀ δ k m d y - interpFun a₀ b₀ δ k m d x =
      ∑ i : Fin (2 * k), ((d.1 i.succ : ℝ) - (d.1 i.castSucc : ℝ)) * (r i y - r i x) := by
    simp only [interpFun, r]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  have hterm : ∑ i : Fin (2 * k),
        |((d.1 i.succ : ℝ) - (d.1 i.castSucc : ℝ)) * (r i y - r i x)| ≤
      ∑ i : Fin (2 * k), (r i y - r i x) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hr_mono i)]
    have hz : |(d.1 i.succ : ℤ) - (d.1 i.castSucc : ℤ)| ≤ 1 := by
      rw [← Int.natCast_natAbs]; exact_mod_cast d.2 i
    have hcoef : |(d.1 i.succ : ℝ) - (d.1 i.castSucc : ℝ)| ≤ 1 := by
      rw [show (d.1 i.succ : ℝ) - (d.1 i.castSucc : ℝ) =
          (((d.1 i.succ : ℤ) - (d.1 i.castSucc : ℤ) : ℤ) : ℝ) by push_cast; ring, ← Int.cast_abs]
      exact_mod_cast hz
    exact mul_le_of_le_one_left (hr_mono i) hcoef
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hterm.trans ?_)
  rw [Finset.sum_sub_distrib, sum_ramp_eq (2 * k) (a₀ - (k : ℝ) * δ) δ y hδ,
    sum_ramp_eq (2 * k) (a₀ - (k : ℝ) * δ) δ x hδ]
  have h := ((LipschitzWith.id.const_min ((2 * k : ℕ) * δ)).const_max 0).dist_le_mul
    (y - (a₀ - (k : ℝ) * δ)) (x - (a₀ - (k : ℝ) * δ))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right,
    abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  exact (le_abs_self _).trans h

private lemma ramp_at_grid {a₀ δ : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (i : Fin (2 * k))
    (j : Fin (2 * k + 1)) :
    max 0 (min δ (gridPoint a₀ δ k j - (a₀ - (k : ℝ) * δ + (i : ℝ) * δ))) =
      if (i : ℕ) < (j : ℕ) then δ else 0 := by
  rw [show gridPoint a₀ δ k j - (a₀ - (k : ℝ) * δ + (i : ℝ) * δ) =
      ((j : ℝ) - (i : ℝ)) * δ by simp only [gridPoint]; ring]
  split_ifs with hij
  · have h1 : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
      have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
      linarith
    rw [min_eq_left (by nlinarith : δ ≤ ((j : ℝ) - (i : ℝ)) * δ), max_eq_right hδ]
  · have hle0 : (j : ℝ) - (i : ℝ) ≤ 0 := by
      have : (j.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast not_lt.mp hij
      linarith
    have hle := mul_nonpos_of_nonpos_of_nonneg hle0 hδ
    rw [min_eq_right (hle.trans hδ), max_eq_left hle]

private lemma interpFun_at_grid {a₀ b₀ δ : ℝ} {k m : ℕ} (hδ : 0 ≤ δ)
    (d : DiscreteLip k m) (j : Fin (2 * k + 1)) :
    interpFun a₀ b₀ δ k m d (gridPoint a₀ δ k j) = b₀ + ((d.1 j : ℝ) - m) * δ := by
  simp only [interpFun]
  have hterm : ∀ i : Fin (2 * k), ((d.1 i.succ : ℝ) - (d.1 i.castSucc : ℝ)) *
      max 0 (min δ (gridPoint a₀ δ k j - (a₀ - (k : ℝ) * δ + (i : ℝ) * δ))) =
      if (i : ℕ) < (j : ℕ) then (d.1 i.succ : ℝ) * δ - (d.1 i.castSucc : ℝ) * δ else 0 := by
    intro i; rw [ramp_at_grid hδ i j]
    by_cases hij : (i : ℕ) < (j : ℕ) <;> simp [hij, sub_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
    sum_fin_lt_sub (fun r : Fin (2 * k + 1) ↦ (d.1 r : ℝ) * δ) j.1 (Nat.le_of_lt_succ j.2)]
  simp only [Fin.eta]; ring

private lemma interpFun_linear_on {a₀ b₀ δ : ℝ} {k m : ℕ} (hδ : 0 < δ)
    (d : DiscreteLip k m) (j : Fin (2 * k)) {x : ℝ}
    (hx1 : gridPoint a₀ δ k j.castSucc ≤ x) (hx2 : x ≤ gridPoint a₀ δ k j.succ) :
    interpFun a₀ b₀ δ k m d x =
      (1 - (x - gridPoint a₀ δ k j.castSucc) / δ) *
          interpFun a₀ b₀ δ k m d (gridPoint a₀ δ k j.castSucc) +
        ((x - gridPoint a₀ δ k j.castSucc) / δ) *
          interpFun a₀ b₀ δ k m d (gridPoint a₀ δ k j.succ) := by
  have hgrid : ∀ i : Fin (2 * k), max 0 (min δ (x - (a₀ - (k : ℝ) * δ + (i : ℝ) * δ))) =
        if (i : ℕ) < (j : ℕ) then δ
        else if (i : ℕ) = (j : ℕ) then x - gridPoint a₀ δ k j.castSucc else 0 := fun i ↦ by
    simp only [gridPoint, Fin.val_castSucc, Fin.val_succ] at hx1 hx2 ⊢
    split_ifs with hij heq
    · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
      rw [min_eq_left (by nlinarith), max_eq_right hδ.le]
    · have hij_eq : i = j := Fin.ext heq
      subst hij_eq
      have hstep : a₀ + (↑(i.1 + 1) - (k : ℝ)) * δ = a₀ - (k : ℝ) * δ + (i : ℝ) * δ + δ := by
        push_cast; ring
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · have hgt : ((j.1 + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
      have hmul := mul_le_mul_of_nonneg_right hgt hδ.le
      have hstep : a₀ + (↑(j.1 + 1) - (k : ℝ)) * δ =
          a₀ - (k : ℝ) * δ + ((j.1 + 1 : ℕ) : ℝ) * δ := by push_cast; ring
      have hle0 : x - (a₀ - (k : ℝ) * δ + (i : ℝ) * δ) ≤ 0 := by linarith
      rw [min_eq_right (hle0.trans hδ.le), max_eq_left hle0]
  have hsum_j : interpFun a₀ b₀ δ k m d x =
      interpFun a₀ b₀ δ k m d (gridPoint a₀ δ k j.castSucc) +
        ((d.1 j.succ : ℝ) - (d.1 j.castSucc : ℝ)) * (x - gridPoint a₀ δ k j.castSucc) := by
    have hsingle : ∀ i : Fin (2 * k), ((d.1 i.succ : ℝ) - (d.1 i.castSucc : ℝ)) *
          max 0 (min δ (x - (a₀ - (k : ℝ) * δ + (i : ℝ) * δ))) =
        ((d.1 i.succ : ℝ) - (d.1 i.castSucc : ℝ)) *
          max 0 (min δ (gridPoint a₀ δ k j.castSucc - (a₀ - (k : ℝ) * δ + (i : ℝ) * δ))) +
        (if i = j then
          ((d.1 j.succ : ℝ) - (d.1 j.castSucc : ℝ)) * (x - gridPoint a₀ δ k j.castSucc) else 0) :=
      fun i ↦ by
        rw [hgrid i, ramp_at_grid hδ.le i j.castSucc]; simp only [Fin.val_castSucc]
        by_cases hlt : (i : ℕ) < (j : ℕ)
        · have hne : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
          simp [hlt, hne]
        · by_cases heq : i = j
          · subst heq; simp
          · have hneq : (i : ℕ) ≠ (j : ℕ) := fun h ↦ heq (Fin.ext h)
            simp [hlt, heq, hneq]
    simp only [interpFun]
    rw [Finset.sum_congr rfl fun i _ ↦ hsingle i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j _]
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  rw [hsum_j, interpFun_at_grid hδ.le d j.castSucc, interpFun_at_grid hδ.le d j.succ]
  field_simp [hδ.ne']; ring

private noncomputable def clampedInterpBcf (a₁ a₂ b₁ b₂ δ : ℝ) (hδ : 0 ≤ δ) (k m : ℕ)
    (d : DiscreteLip k m) : (Set.Icc a₁ a₂) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ max b₁ (min b₂ (interpFun ((a₁ + a₂) / 2) ((b₁ + b₂) / 2) δ k m d x.1)),
      continuous_const.max (continuous_const.min
        ((interpFun_lipschitzWith hδ d).continuous.comp continuous_subtype_val))⟩

private lemma clampedInterpBcf_mem_lipOneSet {a₁ a₂ b₁ b₂ δ : ℝ} (hb : b₁ ≤ b₂) (hδ : 0 ≤ δ)
    (k m : ℕ) (d : DiscreteLip k m) :
    clampedInterpBcf a₁ a₂ b₁ b₂ δ hδ k m d ∈ lipOneSet a₁ a₂ b₁ b₂ := by
  refine ⟨fun x ↦ ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩, ?_⟩
  have hclip : LipschitzWith 1 (fun y : ℝ ↦ max b₁ (min b₂ y)) :=
    (LipschitzWith.id.const_min b₂).const_max b₁
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  simpa [clampedInterpBcf, Function.comp_def] using
    ((hclip.comp (interpFun_lipschitzWith hδ d)).comp
      (LipschitzWith.subtype_val (Set.Icc a₁ a₂))).dist_le_mul x y

private lemma dist_clamp_le_of_mem_Icc {b₁ b₂ u v : ℝ} (hu : u ∈ Set.Icc b₁ b₂) :
    |u - max b₁ (min b₂ v)| ≤ |u - v| := by
  have hlip : LipschitzWith 1 (fun y : ℝ ↦ max b₁ (min b₂ y)) :=
    (LipschitzWith.id.const_min b₂).const_max b₁
  have hfix : max b₁ (min b₂ u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  have h := hlip.dist_le_mul u v
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, hfix] at h

private lemma convex_comb_approx_le {a c d u v t δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hδ : 0 ≤ δ) (hac : |a - c| ≤ t * δ) (had : |a - d| ≤ (1 - t) * δ)
    (hcu : |c - u| ≤ δ / 2) (hdv : |d - v| ≤ δ / 2) :
    |a - ((1 - t) * u + t * v)| ≤ δ := by
  have htri : |a - ((1 - t) * u + t * v)| ≤ |(1 - t) * (a - c)| + |t * (a - d)| +
      |(1 - t) * (c - u)| + |t * (d - v)| := by
    rw [show a - ((1 - t) * u + t * v) =
        ((1 - t) * (a - c) + t * (a - d) + (1 - t) * (c - u)) + t * (d - v) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  simp only [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg ht0] at htri
  have hle : (1 - t) * |a - c| + t * |a - d| + (1 - t) * |c - u| + t * |d - v| ≤
      (2 * t * (1 - t) + 1 / 2) * δ := by
    have hmul : (1 - t) * |a - c| + t * |a - d| + (1 - t) * |c - u| + t * |d - v| ≤
        (1 - t) * (t * δ) + t * ((1 - t) * δ) + (1 - t) * (δ / 2) + t * (δ / 2) := by gcongr
    linarith
  have hquad : 2 * t * (1 - t) + 1 / 2 ≤ 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
  exact htri.trans (hle.trans (by nlinarith))

/-- Explicit grid-cover bound for `lipOneSet a₁ a₂ b₁ b₂` (`Lemma \ref{coveringnum}`). -/
theorem coveringNumber_lipOneSet_le {a₁ a₂ b₁ b₂ δ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hδ : 0 < δ) :
    Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂) ≤
      (((2 * Nat.ceil ((b₂ - b₁) / (2 * δ)) + 1) *
        3 ^ (2 * Nat.ceil ((a₂ - a₁) / (2 * δ))) : ℕ) : ℕ∞) := by
  set a₀ := (a₁ + a₂) / 2; set b₀ := (b₁ + b₂) / 2
  set k := Nat.ceil ((a₂ - a₁) / (2 * δ)); set m := Nat.ceil ((b₂ - b₁) / (2 * δ))
  have hceil_mul : ∀ x : ℝ, x / 2 ≤ (Nat.ceil (x / (2 * δ)) : ℝ) * δ := fun x ↦
    (div_le_iff₀ hδ).mp (by
      rw [show x / 2 / δ = x / (2 * δ) by ring]
      exact Nat.le_ceil (x / (2 * δ)))
  have hk_ge := hceil_mul (a₂ - a₁); have hm_ge := hceil_mul (b₂ - b₁)
  let C : Set ((Set.Icc a₁ a₂) →ᵇ ℝ) := Set.range (clampedInterpBcf a₁ a₂ b₁ b₂ δ hδ.le k m)
  have hC_sub : C ⊆ lipOneSet a₁ a₂ b₁ b₂ := by
    rintro _ ⟨d, rfl⟩; exact clampedInterpBcf_mem_lipOneSet hb hδ.le k m d
  have hC_cov : Metric.IsCover ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂) C := by
    intro φ hφ
    rw [mem_lipOneSet_iff] at hφ; rcases hφ with ⟨hφ_ran, hφ_lip⟩
    let p : Fin (2 * k + 1) → Set.Icc a₁ a₂ := fun i ↦ Set.projIcc a₁ a₂ ha (gridPoint a₀ δ k i)
    let q : Fin (2 * k + 1) → ℝ := fun i ↦ (φ (p i) - b₀) / δ
    have hq_bdd : ∀ i, -(m : ℝ) ≤ q i ∧ q i ≤ m := fun i ↦
      ⟨(le_div_iff₀ hδ).mpr (by dsimp [b₀]; linarith [(hφ_ran (p i)).1]),
        (div_le_iff₀ hδ).mpr (by dsimp [b₀]; linarith [(hφ_ran (p i)).2])⟩
    have hround_bdd : ∀ i, -(m : ℤ) ≤ round (q i) ∧ round (q i) ≤ m := fun i ↦ by
      have rlo := sub_half_lt_round (q i); have rhi := round_le_add_half (q i)
      have h1 : (-(m : ℤ) - 1 : ℤ) < round (q i) := by
        exact_mod_cast (by linarith [(hq_bdd i).1] : -(m : ℝ) - 1 < round (q i))
      have h2 : round (q i) < (m : ℤ) + 1 := by
        exact_mod_cast (by linarith [(hq_bdd i).2] : (round (q i) : ℝ) < m + 1)
      omega
    have hround_step : ∀ i : Fin (2 * k),
        Int.natAbs (round (q i.succ) - round (q i.castSucc)) ≤ 1 := fun i ↦ by
      have hdist_φ : |φ (p i.succ) - φ (p i.castSucc)| ≤ δ := by
        have h1 := hφ_lip.dist_le_mul (p i.succ) (p i.castSucc)
        have h2 := (LipschitzWith.projIcc ha).dist_le_mul (gridPoint a₀ δ k i.succ)
          (gridPoint a₀ δ k i.castSucc)
        have h3 : dist (gridPoint a₀ δ k i.succ) (gridPoint a₀ δ k i.castSucc) = δ := by
          rw [Real.dist_eq]
          simp only [gridPoint, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
          rw [show a₀ + ((i : ℝ) + 1 - k) * δ - (a₀ + ((i : ℝ) - k) * δ) = δ by ring,
            abs_of_pos hδ]
        rw [NNReal.coe_one, one_mul] at h1 h2; exact h1.trans (h2.trans_eq h3)
      have hq_diff : |q i.succ - q i.castSucc| ≤ 1 := by
        rw [show q i.succ - q i.castSucc = (φ (p i.succ) - φ (p i.castSucc)) / δ by
          dsimp [q]; ring, abs_div, abs_of_pos hδ, div_le_one hδ]
        exact hdist_φ
      rw [abs_le] at hq_diff
      have r1 := round_le_add_half (q i.succ); have r2 := sub_half_lt_round (q i.castSucc)
      have r3 := sub_half_lt_round (q i.succ); have r4 := round_le_add_half (q i.castSucc)
      have h1 : round (q i.succ) - round (q i.castSucc) < 2 := by
        exact_mod_cast (by push_cast; linarith :
          ((round (q i.succ) - round (q i.castSucc) : ℤ) : ℝ) < 2)
      have h2 : (-2 : ℤ) < round (q i.succ) - round (q i.castSucc) := by
        exact_mod_cast (by push_cast; linarith :
          (-2 : ℝ) < ((round (q i.succ) - round (q i.castSucc) : ℤ) : ℝ))
      omega
    let d : DiscreteLip k m :=
      ⟨fun i ↦ ⟨(round (q i) + m).toNat, by have hb := hround_bdd i; omega⟩, fun i ↦ by
        have hs := hround_step i; have b1 := hround_bdd i.succ; have b2 := hround_bdd i.castSucc
        dsimp only; omega⟩
    have hgrid_close : ∀ i, |φ (p i) - interpFun a₀ b₀ δ k m d (gridPoint a₀ δ k i)| ≤ δ / 2 :=
      fun i ↦ by
        have b1 := hround_bdd i
        have eq1 : (d.1 i : ℝ) = (round (q i) : ℝ) + m := by
          exact_mod_cast (by dsimp [d]; omega : ((d.1 i : ℕ) : ℤ) = round (q i) + m)
        rw [interpFun_at_grid hδ.le d i, eq1,
          show φ (p i) - (b₀ + ((round (q i) : ℝ) + m - m) * δ) =
            (q i - (round (q i) : ℝ)) * δ by dsimp [q]; field_simp [hδ.ne']; ring,
          abs_mul, abs_of_pos hδ]
        nlinarith [abs_sub_round (q i)]
    let ε : ℝ≥0 := ⟨δ, hδ.le⟩
    refine ⟨clampedInterpBcf a₁ a₂ b₁ b₂ δ hδ.le k m d, ⟨d, rfl⟩, ?_⟩
    change edist φ (clampedInterpBcf a₁ a₂ b₁ b₂ δ hδ.le k m d) ≤ (ε : ℝ≥0∞)
    rw [edist_dist]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
    have : Nonempty (Set.Icc a₁ a₂) := ⟨⟨a₁, left_mem_Icc.mpr ha⟩⟩
    rw [show (ε : ℝ) = δ from rfl, BoundedContinuousFunction.dist_le hδ.le]
    intro x; rw [Real.dist_eq]
    refine (dist_clamp_le_of_mem_Icc (hφ_ran x)).trans ?_
    have hx_bounds : gridPoint a₀ δ k 0 ≤ x.1 ∧ x.1 ≤ gridPoint a₀ δ k ⟨2 * k, by omega⟩ := by
      simp only [gridPoint, Fin.val_zero, Nat.cast_zero, zero_sub]
      refine ⟨by dsimp [a₀]; linarith [x.2.1, hk_ge], ?_⟩
      rw [show ((2 * k : ℕ) : ℝ) - k = k by push_cast; ring]; dsimp [a₀]; linarith [x.2.2, hk_ge]
    by_cases hk0 : k = 0
    · have hx_eq : x.1 = gridPoint a₀ δ k 0 := by
        have h0 : (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) = 0 := Fin.ext (by simp [hk0])
        rw [h0] at hx_bounds; linarith
      have hproj : p 0 = x := by ext; simp [p, ← hx_eq, Set.projIcc_val]
      have hc := hgrid_close 0; rw [hproj, ← hx_eq] at hc; linarith
    · have hkpos : 0 < 2 * k := by omega
      let jNat := min (2 * k - 1) (Nat.floor ((x.1 - gridPoint a₀ δ k 0) / δ))
      let j : Fin (2 * k) := ⟨jNat, (min_le_left _ _).trans_lt (Nat.sub_lt hkpos zero_lt_one)⟩
      have hxj1 : gridPoint a₀ δ k j.castSucc ≤ x.1 := by
        have hmul := (le_div_iff₀ hδ).mp ((by exact_mod_cast min_le_right _ _ :
            (jNat : ℝ) ≤ _).trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx_bounds.1) hδ.le)))
        simp only [gridPoint, Fin.val_castSucc, Fin.val_zero, Nat.cast_zero, zero_sub] at hmul ⊢
        change a₀ + ((jNat : ℝ) - k) * δ ≤ x.1; linarith
      have hxj2 : x.1 ≤ gridPoint a₀ δ k j.succ := by
        by_cases hmin : Nat.floor ((x.1 - gridPoint a₀ δ k 0) / δ) < 2 * k - 1
        · have hfl_lt := Nat.lt_floor_add_one ((x.1 - gridPoint a₀ δ k 0) / δ)
          rw [← show jNat = Nat.floor ((x.1 - gridPoint a₀ δ k 0) / δ) from
            min_eq_right hmin.le] at hfl_lt
          have hmul := (div_lt_iff₀ hδ).mp hfl_lt
          simp only [gridPoint, Fin.val_succ, Fin.val_zero, Nat.cast_zero, zero_sub] at hmul ⊢
          change x.1 ≤ a₀ + (((jNat + 1 : ℕ) : ℝ) - k) * δ; push_cast; linarith
        · have hj_eq : jNat = 2 * k - 1 := min_eq_left (not_lt.mp hmin)
          rw [show gridPoint a₀ δ k j.succ = gridPoint a₀ δ k ⟨2 * k, by omega⟩ from
            congrArg _ (Fin.ext (by change jNat + 1 = 2 * k; omega))]
          exact hx_bounds.2
      rw [interpFun_linear_on hδ d j hxj1 hxj2]
      set t := (x.1 - gridPoint a₀ δ k j.castSucc) / δ
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxj1) hδ.le
      have hstep : gridPoint a₀ δ k j.succ - gridPoint a₀ δ k j.castSucc = δ := by
        simp only [gridPoint, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
      have ht1 : t ≤ 1 := (div_le_one hδ).mpr (by linarith)
      have hdiff1 : x.1 - gridPoint a₀ δ k j.castSucc = t * δ := by dsimp [t]; field_simp [hδ.ne']
      have hdiff2 : gridPoint a₀ δ k j.succ - x.1 = (1 - t) * δ := by linarith
      have hlip_p : ∀ r : Fin (2 * k + 1), |φ x - φ (p r)| ≤ |x.1 - gridPoint a₀ δ k r| := by
        intro r; have h1 := hφ_lip.dist_le_mul x (p r)
        have h2 := (LipschitzWith.projIcc ha).dist_le_mul x.1 (gridPoint a₀ δ k r)
        rw [NNReal.coe_one, one_mul] at h1 h2
        rw [Set.projIcc_val] at h2
        rw [Real.dist_eq] at h1 h2
        exact h1.trans h2
      have hd1 : |φ x - φ (p j.castSucc)| ≤ t * δ := (hlip_p j.castSucc).trans_eq
        (by rw [hdiff1, abs_of_nonneg (mul_nonneg ht0 hδ.le)])
      have hd2 : |φ x - φ (p j.succ)| ≤ (1 - t) * δ := (hlip_p j.succ).trans_eq
        (by rw [abs_sub_comm, hdiff2, abs_of_nonneg (mul_nonneg (by linarith) hδ.le)])
      exact convex_comb_approx_le ht0 ht1 hδ.le hd1 hd2
        (hgrid_close j.castSucc) (hgrid_close j.succ)
  have hcov_card := hC_cov.coveringNumber_le_encard hC_sub
  have hrange : C.encard ≤ (Nat.card (DiscreteLip k m) : ℕ∞) := by
    dsimp only [C]
    rw [← Set.image_univ (f := clampedInterpBcf a₁ a₂ b₁ b₂ δ hδ.le k m)]
    exact (Set.encard_image_le _ _).trans_eq (by rw [Set.encard_univ, ENat.card_eq_coe_natCard])
  exact hcov_card.trans (hrange.trans (by exact_mod_cast card_discreteLip_le k m))

theorem coveringNumber_lipOneSet_ne_top {a₁ a₂ b₁ b₂ δ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hδ : 0 < δ) :
    Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (coveringNumber_lipOneSet_le ha hb hδ)

theorem one_le_coveringNumber_lipOneSet_toNat {a₁ a₂ b₁ b₂ δ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hδ : 0 < δ) :
    1 ≤ (Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂)).toNat := by
  have hpos : 0 < Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂) :=
    Metric.coveringNumber_pos_iff.mpr (nonempty_lipOneSet hb)
  have hne := coveringNumber_lipOneSet_ne_top ha hb hδ
  have h0 : (Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂)).toNat ≠ 0 := by
    intro hz; exact hpos.ne' (by rw [← ENat.natCast_toNat hne, hz, Nat.cast_zero])
  omega

/-- First logarithmic covering number bound of `Lemma \ref{coveringnum}` (`supp_monotone.tex:49`).
-/
theorem log_coveringNumber_lipOneSet_le_add {a₁ a₂ b₁ b₂ δ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log ((Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂)).toNat : ℝ) ≤
      (a₂ - a₁) * Real.log 3 / δ + Real.log (1 / δ) + Real.log (9 * (b₂ - b₁) + 27) := by
  set k := Nat.ceil ((a₂ - a₁) / (2 * δ)); set m := Nat.ceil ((b₂ - b₁) / (2 * δ))
  set Nδ := (Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂)).toNat
  have hN_pos : (0 : ℝ) < Nδ := by exact_mod_cast one_le_coveringNumber_lipOneSet_toNat ha hb hδ
  have hne := coveringNumber_lipOneSet_ne_top ha hb hδ
  have hN_le : (Nδ : ℝ) ≤ (2 * (m : ℝ) + 1) * (3 : ℝ) ^ (2 * k) := by
    have h1 := coveringNumber_lipOneSet_le ha hb hδ
    rw [← ENat.natCast_toNat hne] at h1
    exact_mod_cast (by exact_mod_cast h1 : Nδ ≤ (2 * m + 1) * 3 ^ (2 * k))
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hlog_le : Real.log (Nδ : ℝ) ≤ Real.log (2 * (m : ℝ) + 1) + (2 * (k : ℝ)) * Real.log 3 :=
    (Real.log_le_log hN_pos hN_le).trans_eq (by
      rw [Real.log_mul hm_pos.ne' (by positivity), Real.log_pow]; push_cast; ring)
  have hk_lt := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr ha) (by positivity) :
    0 ≤ (a₂ - a₁) / (2 * δ))
  have hm_lt := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hb) (by positivity) :
    0 ≤ (b₂ - b₁) / (2 * δ))
  have hm_bd : 2 * (m : ℝ) + 1 ≤ ((b₂ - b₁) + 3) / δ := by
    have h1 : 2 * (m : ℝ) + 1 < (b₂ - b₁) / δ + 3 := by
      have : 2 * ((b₂ - b₁) / (2 * δ) + 1) + 1 = (b₂ - b₁) / δ + 3 := by field_simp [hδ.ne']; ring
      linarith
    have h3 : (3 : ℝ) ≤ 3 / δ := le_div_self (by norm_num) hδ hδ1
    linarith [show ((b₂ - b₁) + 3) / δ = (b₂ - b₁) / δ + 3 / δ by ring]
  have hk_bd : (2 * (k : ℝ)) * Real.log 3 ≤ (a₂ - a₁) * Real.log 3 / δ + 2 * Real.log 3 := by
    have h1 : 2 * (k : ℝ) ≤ (a₂ - a₁) / δ + 2 := by
      have : 2 * ((a₂ - a₁) / (2 * δ) + 1) = (a₂ - a₁) / δ + 2 := by field_simp [hδ.ne']
      linarith
    calc (2 * (k : ℝ)) * Real.log 3
        ≤ ((a₂ - a₁) / δ + 2) * Real.log 3 :=
          mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by norm_num))
      _ = (a₂ - a₁) * Real.log 3 / δ + 2 * Real.log 3 := by ring
  have hpos_b : 0 < (b₂ - b₁) + 3 := by linarith
  have hlog_m : Real.log (2 * (m : ℝ) + 1) ≤ Real.log (1 / δ) + Real.log ((b₂ - b₁) + 3) :=
    (Real.log_le_log hm_pos hm_bd).trans_eq (by
      rw [show ((b₂ - b₁) + 3) / δ = (1 / δ) * ((b₂ - b₁) + 3) by ring,
        Real.log_mul (div_pos one_pos hδ).ne' hpos_b.ne'])
  have hlog9 : 2 * Real.log 3 + Real.log ((b₂ - b₁) + 3) = Real.log (9 * (b₂ - b₁) + 27) := by
    have h9 : (2 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; norm_num
    rw [h9, ← Real.log_mul (by norm_num) hpos_b.ne']; congr 1; norm_num; ring
  linarith

/-- Second logarithmic covering number bound of `Lemma \ref{coveringnum}` (`supp_monotone.tex:76`).
-/
theorem log_coveringNumber_lipOneSet_le {a₁ a₂ b₁ b₂ δ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log ((Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂)).toNat : ℝ) ≤
      ((a₂ - a₁) * Real.log 3 + Real.log (9 * (b₂ - b₁) + 27)) / δ := by
  have h1 := log_coveringNumber_lipOneSet_le_add ha hb hδ hδ1
  set K := Real.log (9 * (b₂ - b₁) + 27)
  have hK : 1 ≤ K :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hlog_inv : Real.log (1 / δ) ≤ 1 / δ - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos hδ)
  have hmul := le_mul_of_one_le_left (sub_nonneg.mpr (one_le_one_div hδ hδ1)) hK
  linarith [show K * (1 / δ - 1) = K / δ - K by ring,
    show ((a₂ - a₁) * Real.log 3 + K) / δ = (a₂ - a₁) * Real.log 3 / δ + K / δ by ring]

/-- Combined covering entropy bound `\eqref{entropy}` (`supp_monotone.tex:78`). -/
theorem log_two_mul_coveringNumber_lipOneSet_le {a₁ a₂ b₁ b₂ δ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (2 * ((Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂)).toNat : ℝ)) ≤
      ((a₂ - a₁) * Real.log 3 + Real.log (18 * (b₂ - b₁) + 54)) / δ := by
  have hN_pos : (0 : ℝ) < (Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂)).toNat := by
    exact_mod_cast one_le_coveringNumber_lipOneSet_toNat ha hb hδ
  rw [Real.log_mul (by norm_num) hN_pos.ne']
  have hlog2 : Real.log 2 ≤ Real.log 2 / δ := le_div_self (Real.log_nonneg (by norm_num)) hδ hδ1
  have h2 := log_coveringNumber_lipOneSet_le ha hb hδ hδ1
  have hmerge : Real.log 2 + Real.log (9 * (b₂ - b₁) + 27) = Real.log (18 * (b₂ - b₁) + 54) := by
    rw [← Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < 9 * (b₂ - b₁) + 27).ne']
    congr 1; ring
  calc Real.log 2 + Real.log ((Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂)).toNat : ℝ)
      ≤ Real.log 2 / δ + ((a₂ - a₁) * Real.log 3 + Real.log (9 * (b₂ - b₁) + 27)) / δ := by
        linarith
    _ = ((a₂ - a₁) * Real.log 3 + Real.log (18 * (b₂ - b₁) + 54)) / δ := by
        rw [← hmerge]; ring

/-- Finite indexed `δ`-cover of `lipOneSet a₁ a₂ b₁ b₂` of size `Nδ`. -/
theorem exists_fin_cover_lipOneSet {a₁ a₂ b₁ b₂ δ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hδ : 0 < δ) :
    let Nδ := (Metric.coveringNumber ⟨δ, hδ.le⟩ (lipOneSet a₁ a₂ b₁ b₂)).toNat
    1 ≤ Nδ ∧ ∃ w : Fin Nδ → ((Set.Icc a₁ a₂) →ᵇ ℝ),
      (∀ ℓ, w ℓ ∈ lipOneSet a₁ a₂ b₁ b₂) ∧
      ∀ φ ∈ lipOneSet a₁ a₂ b₁ b₂, ∃ ℓ : Fin Nδ, dist φ (w ℓ) ≤ δ := by
  intro Nδ
  refine ⟨one_le_coveringNumber_lipOneSet_toNat ha hb hδ, ?_⟩
  let ε : ℝ≥0 := ⟨δ, hδ.le⟩
  have hne := coveringNumber_lipOneSet_ne_top ha hb hδ
  let C := Metric.minimalCover ε (lipOneSet a₁ a₂ b₁ b₂)
  have hC_sub : C ⊆ lipOneSet a₁ a₂ b₁ b₂ := Metric.minimalCover_subset
  have hC_fin : C.Finite := Metric.finite_minimalCover
  have hC_cov : Metric.IsCover ε (lipOneSet a₁ a₂ b₁ b₂) C := Metric.isCover_minimalCover hne
  have hC_enc : C.encard = Metric.coveringNumber ε (lipOneSet a₁ a₂ b₁ b₂) :=
    Metric.encard_minimalCover hne
  have : Finite C := hC_fin.to_subtype
  have hC_card : Nat.card C = Nδ := by
    apply Nat.cast_injective (R := ℕ∞)
    rw [← ENat.card_eq_coe_natCard, ENat.card_coe_set_eq, hC_enc, ENat.natCast_toNat hne]
  have hequiv : Fin Nδ ≃ C := (Finite.equivFinOfCardEq hC_card).symm
  refine ⟨fun ℓ ↦ (hequiv ℓ).1, fun ℓ ↦ hC_sub (hequiv ℓ).2, fun φ hφ ↦ ?_⟩
  obtain ⟨y, hyC, hyd⟩ := hC_cov hφ
  refine ⟨hequiv.symm ⟨y, hyC⟩, ?_⟩
  simp only [Equiv.apply_symm_apply]
  have hed : edist φ y ≤ (ε : ℝ≥0∞) := hyd
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal (p := ε)] at hed
  exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hed

end CoveringNumber

/-! ### Part 3: Gaussian tail integral and layer-cake expectation bounds -/

section GaussianTail

/-- Gaussian tail integral bound: for `σ > 0` and `u ≥ 0`,
`∫ t in Set.Ioi u, exp (-t^2 / (2 σ^2)) ≤ σ * √(2 π) * exp (-u^2 / (2 σ^2))`. -/
theorem integral_gaussian_tail_le {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) :
    ∫ t in Set.Ioi u, Real.exp (-t ^ 2 / (2 * σ ^ 2)) ≤
      σ * Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by
  have hshift : ∫ t in Set.Ioi u, Real.exp (-t ^ 2 / (2 * σ ^ 2)) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s + u) ^ 2 / (2 * σ ^ 2)) := by
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) u
    have hpre : (fun s : ℝ ↦ s + u) ⁻¹' Set.Ioi u = Set.Ioi (0 : ℝ) := by ext s; simp
    rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight u)
      (fun t ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2))) (Set.Ioi u)]
  rw [hshift]
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hint_full := integrable_exp_neg_mul_sq hb
  have hint_rhs : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-u ^ 2 / (2 * σ ^ 2)) * Real.exp (-(2 * σ ^ 2)⁻¹ * s ^ 2))
      (Set.Ioi 0) :=
    (hint_full.const_mul _).integrableOn
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ), Real.exp (-(s + u) ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (-u ^ 2 / (2 * σ ^ 2)) * Real.exp (-(2 * σ ^ 2)⁻¹ * s ^ 2) := fun s hs ↦ by
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hdiv : -(s + u) ^ 2 / (2 * σ ^ 2) ≤ -(u ^ 2 + s ^ 2) / (2 * σ ^ 2) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith [show -(u ^ 2 + s ^ 2) / (2 * σ ^ 2) =
        -u ^ 2 / (2 * σ ^ 2) + -(2 * σ ^ 2)⁻¹ * s ^ 2 by ring]
  have hint_lhs : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(s + u) ^ 2 / (2 * σ ^ 2))) (Set.Ioi 0) := by
    refine hint_rhs.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt s hs
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpt
  rw [integral_const_mul] at hmono
  have hset_le : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * σ ^ 2)⁻¹ * s ^ 2) ≤
      ∫ s : ℝ, Real.exp (-(2 * σ ^ 2)⁻¹ * s ^ 2) :=
    setIntegral_le_integral hint_full (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hgauss : ∫ s : ℝ, Real.exp (-(2 * σ ^ 2)⁻¹ * s ^ 2) = σ * Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian, div_inv_eq_mul, mul_comm Real.pi (2 * σ ^ 2),
      show 2 * σ ^ 2 * Real.pi = σ ^ 2 * (2 * Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  calc ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s + u) ^ 2 / (2 * σ ^ 2))
      ≤ Real.exp (-u ^ 2 / (2 * σ ^ 2)) *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * σ ^ 2)⁻¹ * s ^ 2) := hmono
    _ ≤ Real.exp (-u ^ 2 / (2 * σ ^ 2)) * (σ * Real.sqrt (2 * Real.pi)) := by
        gcongr; exact hset_le.trans_eq hgauss
    _ = σ * Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by ring

private lemma expectation_le_of_tail_min_exp_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZm : AEStronglyMeasurable Z P) (hZ0 : ∀ ω, 0 ≤ Z ω) {A σ u : ℝ}
    (hA : 0 < A) (hσ : 0 < σ) (hu : 0 ≤ u)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ Z ω} ≤ min 1 (A * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) :
    ∫ ω, Z ω ∂P ≤ u + A * σ * Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hint_exp : IntegrableOn
      (fun t : ℝ ↦ A * Real.exp (-t ^ 2 / (2 * σ ^ 2))) (Set.Ioi 0) := by
    have heq : (fun t : ℝ ↦ A * Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
        fun t ↦ A * Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2) := by ext t; congr 2; ring
    rw [heq]; exact ((integrable_exp_neg_mul_sq hb).const_mul A).integrableOn
  have hZ_int : Integrable Z P := by
    refine ⟨hZm, ?_⟩
    rw [hasFiniteIntegral_iff_norm]; simp_rw [Real.norm_of_nonneg (hZ0 _)]
    rw [lintegral_eq_lintegral_meas_le P (Eventually.of_forall hZ0) hZm.aemeasurable]
    have hmono_l : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ Z ω} ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (A * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | t ≤ Z ω}), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal ((htail t (le_of_lt ht)).trans (min_le_right _ _))
    exact lt_of_le_of_lt hmono_l hint_exp.lintegral_lt_top
  rw [hZ_int.integral_eq_integral_meas_le (Eventually.of_forall hZ0)]
  have hmeas_tail : Measurable (fun t : ℝ ↦ P.real {ω | t ≤ Z ω}) :=
    Antitone.measurable fun _ _ hle ↦ measureReal_mono fun _ hω ↦ hle.trans hω
  have hint_tail_Ioi : IntegrableOn (fun t : ℝ ↦ P.real {ω | t ≤ Z ω}) (Set.Ioi 0) := by
    refine hint_exp.mono' hmeas_tail.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (htail t (le_of_lt ht)).trans (min_le_right _ _)
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ P.real {ω | t ≤ Z ω}) (Set.Ioc 0 u) :=
    hint_tail_Ioi.mono_set Set.Ioc_subset_Ioi_self
  have hint_Ioi := hint_tail_Ioi.mono_set (Set.Ioi_subset_Ioi hu)
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), P.real {ω | t ≤ Z ω}) =
      (∫ t in Set.Ioc 0 u, P.real {ω | t ≤ Z ω}) + ∫ t in Set.Ioi u, P.real {ω | t ≤ Z ω} := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hu]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi
  rw [hsplit]
  have hleft : ∫ t in Set.Ioc 0 u, P.real {ω | t ≤ Z ω} ≤ u :=
    (setIntegral_mono_on hint_Ioc (integrableOn_const (by simp)) measurableSet_Ioc
      fun t ht ↦ (htail t ht.1.le).trans (min_le_left _ _)).trans_eq
      (by simp [Real.volume_real_Ioc_of_le hu])
  have hright : ∫ t in Set.Ioi u, P.real {ω | t ≤ Z ω} ≤
      A * σ * Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by
    have h2 : ∫ t in Set.Ioi u, P.real {ω | t ≤ Z ω} ≤
        ∫ t in Set.Ioi u, A * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
      setIntegral_mono_on hint_Ioi (hint_exp.mono_set (Set.Ioi_subset_Ioi hu)) measurableSet_Ioi
        fun t ht ↦ (htail t (hu.trans (le_of_lt ht))).trans (min_le_right _ _)
    rw [integral_const_mul] at h2
    calc ∫ t in Set.Ioi u, P.real {ω | t ≤ Z ω}
        ≤ A * ∫ t in Set.Ioi u, Real.exp (-t ^ 2 / (2 * σ ^ 2)) := h2
      _ ≤ A * (σ * Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left (integral_gaussian_tail_le hσ hu) hA.le
      _ = A * σ * Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by ring
  linarith

/-- Layer-cake expectation bound from a minimum-with-1 Gaussian tail bound
(`supp_monotone.tex:240`). -/
theorem expectation_le_of_tail_min_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z P)
    (hZ0 : ∀ ω, 0 ≤ Z ω) {A σ u : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hu : 0 < u)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ Z ω} ≤ min 1 (A * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) :
    ∫ ω, Z ω ∂P ≤ u + A * σ * Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) :=
  expectation_le_of_tail_min_exp_nonneg hZm hZ0 hA hσ hu.le htail

/-- Optimal cutoff `u = σ √(2 log A)` in `expectation_le_of_tail_min_exp` for `A ≥ 1`. -/
theorem expectation_le_of_tail_min_exp_sqrt_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZm : AEStronglyMeasurable Z P) (hZ0 : ∀ ω, 0 ≤ Z ω) {A σ : ℝ}
    (hA : 1 ≤ A) (hσ : 0 < σ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ Z ω} ≤ min 1 (A * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) :
    ∫ ω, Z ω ∂P ≤ σ * Real.sqrt 2 * (Real.sqrt Real.pi + Real.sqrt (Real.log A)) := by
  have hApos : 0 < A := by linarith
  set u := σ * Real.sqrt (2 * Real.log A)
  have hbound := expectation_le_of_tail_min_exp_nonneg hZm hZ0 hApos hσ
    (mul_nonneg hσ.le (Real.sqrt_nonneg (2 * Real.log A))) htail
  have hu_sq : u ^ 2 / (2 * σ ^ 2) = Real.log A := by
    dsimp [u]; rw [mul_pow, Real.sq_sqrt (by linarith [Real.log_nonneg hA])]; field_simp [hσ.ne']
  have hexp : A * Real.exp (-u ^ 2 / (2 * σ ^ 2)) = 1 := by
    rw [neg_div, hu_sq, Real.exp_neg, Real.exp_log hApos, mul_inv_cancel₀ hApos.ne']
  have hsplit_rt : σ * Real.sqrt 2 * (Real.sqrt Real.pi + Real.sqrt (Real.log A)) =
      u + σ * Real.sqrt (2 * Real.pi) := by
    dsimp [u]; rw [Real.sqrt_mul (by norm_num) Real.pi, Real.sqrt_mul (by norm_num) (Real.log A)]
    ring
  calc ∫ ω, Z ω ∂P
      ≤ u + σ * Real.sqrt (2 * Real.pi) * (A * Real.exp (-u ^ 2 / (2 * σ ^ 2))) := by
        linarith [hbound]
    _ = σ * Real.sqrt 2 * (Real.sqrt Real.pi + Real.sqrt (Real.log A)) := by
        rw [hexp, mul_one, hsplit_rt]

/-- Normalized Gaussian tail expectation bound (`supp_monotone.tex:248`) with `A = 2 Nδ` and
`σ = M^2 √n`. -/
theorem expectation_div_le_of_tail_min_exp_n {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZm : AEStronglyMeasurable Z P) (hZ0 : ∀ ω, 0 ≤ Z ω) {M : ℝ} (hM : 0 < M)
    {n Nδ : ℕ} (hn : 0 < n) (hN : 1 ≤ Nδ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ Z ω} ≤
        min 1 ((2 * (Nδ : ℝ)) * Real.exp (-t ^ 2 / (2 * M ^ 4 * (n : ℝ))))) :
    (∫ ω, Z ω ∂P) / (n : ℝ) ≤
      M ^ 2 * Real.sqrt (2 / (n : ℝ)) *
        (Real.sqrt Real.pi + Real.sqrt (Real.log (2 * (Nδ : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set σ := M ^ 2 * Real.sqrt n
  have hσ : 0 < σ := by positivity
  have hA : 1 ≤ 2 * (Nδ : ℝ) := by
    have h1 : (1 : ℝ) ≤ Nδ := by exact_mod_cast hN
    linarith
  have htail' : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ Z ω} ≤ min 1 ((2 * (Nδ : ℝ)) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
    intro t ht
    rw [show 2 * σ ^ 2 = 2 * M ^ 4 * (n : ℝ) by
      dsimp [σ]; rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring]
    exact htail t ht
  have hdiv := div_le_div_of_nonneg_right
    (expectation_le_of_tail_min_exp_sqrt_log hZm hZ0 hA hσ htail') hn_pos.le
  have hsqrt_n : Real.sqrt n * Real.sqrt 2 / (n : ℝ) = Real.sqrt (2 / (n : ℝ)) := by
    rw [Real.sqrt_div (by norm_num) (n : ℝ),
      div_eq_div_iff hn_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne']
    calc Real.sqrt n * Real.sqrt 2 * Real.sqrt n
        = Real.sqrt 2 * (Real.sqrt n * Real.sqrt n) := by ring
      _ = Real.sqrt 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  calc (∫ ω, Z ω ∂P) / (n : ℝ)
      ≤ σ * Real.sqrt 2 *
          (Real.sqrt Real.pi + Real.sqrt (Real.log (2 * (Nδ : ℝ)))) / (n : ℝ) := hdiv
    _ = M ^ 2 * (Real.sqrt n * Real.sqrt 2 / (n : ℝ)) *
          (Real.sqrt Real.pi + Real.sqrt (Real.log (2 * (Nδ : ℝ)))) := by
        dsimp [σ]; ring
    _ = M ^ 2 * Real.sqrt (2 / (n : ℝ)) *
          (Real.sqrt Real.pi + Real.sqrt (Real.log (2 * (Nδ : ℝ)))) := by
        rw [hsqrt_n]

end GaussianTail

end Papers.arxiv_2501_06975
