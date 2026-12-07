module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu S. Tharakan, Hayssam Dahrouj,
   Nour Kouzayha, Hesham ElSawy, Tareq Y. Al-Naffouri, "Personalized Federated Learning for
   Cellular VR: Online Learning and Dynamic Caching", arXiv:2501.11745 (v2),
   https://arxiv.org/abs/2501.11745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# System Model, Hierarchical DP-FL Caching Strategies, and Wireless Delay Constraints

Formalizes the cellular virtual reality (VR) edge-caching system model, hierarchical
temporal/intra-BS/inter-BS federated caching aggregations, and multicast/unicast wireless
delay constraints of Tharakan, Dahrouj, Kouzayha, ElSawy, and Al-Naffouri (`arXiv:2501.11745v2`).

## Main declarations

* `Papers.«arxiv-2501.11745».mse`, `Papers.«arxiv-2501.11745».tileUtility`,
  `Papers.«arxiv-2501.11745».cacheHit`, `Papers.«arxiv-2501.11745».logCacheHit`:
  mean squared error `(c - d)^2`, base-10 logarithmic tile utility, linear cache hit functional,
  and log-MSE cache hit objective.
* `Papers.«arxiv-2501.11745».IsSimplexWeights`: nonnegative normalized weight predicate on a
  finite index set, with pointwise bounds and deviation decomposition `sum_mul_eq_self_add`.
* `Papers.«arxiv-2501.11745».temporalStrategy`, `Papers.«arxiv-2501.11745».userStrategy`,
  `Papers.«arxiv-2501.11745».bsStrategy`: three-tier DP-FL aggregated caching strategies across
  past `τ` slots, associated users at a base station, and neighboring base stations, together with
  exact linearity identities under `cacheHit`.
* `Papers.«arxiv-2501.11745».sinrRate`, `Papers.«arxiv-2501.11745».multicastRate`,
  `Papers.«arxiv-2501.11745».unicastRate`, `Papers.«arxiv-2501.11745».totalInteractionDelay`,
  `Papers.«arxiv-2501.11745».SatisfiesDelayAwareConstraints`: wireless multicast/unicast
  achievable rates, rendering/transmission/fronthaul delays, and delay-aware cache constraints.

## Source correspondence

* `single_main.tex` (`arXiv:2501.11745v2`), Section
  `\label{sec:sys_model}` (Eqs. (153)–(178)), Section `\label{sec:online_algo}` (Eqs.
  (216)–(237)), and Section `\label{sec:theo_guarant}` (Eqs. (451)–(476)).

## Formalization notes

None in this module (see `README.md#formalization-notes` for downstream analytical notes).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2501_11745

/-! ### Mean squared error, tile utility, and cache hit metric -/

section CacheHitMetric

/-- Mean squared error `(c - d) ^ 2` between a cached FoV tile `c` and requested FoV tile `d`. -/
def mse (c d : ℝ) : ℝ := (c - d) ^ 2

/-- Defining formula for `mse`. -/
theorem mse_def (c d : ℝ) : mse c d = (c - d) ^ 2 := rfl

/-- Mean squared error is always nonnegative. -/
@[simp]
theorem mse_nonneg (c d : ℝ) : 0 ≤ mse c d := sq_nonneg (c - d)

/-- Mean squared error vanishes iff `c = d`. -/
@[simp, grind =]
theorem mse_eq_zero_iff {c d : ℝ} : mse c d = 0 ↔ c = d := by
  simp [mse_def, sub_eq_zero]

/-- Base-10 logarithmic tile quality metric `log_10(1 / mse c d)` (meaningful when `c ≠ d`, i.e.,
`0 < mse c d`). -/
noncomputable def tileUtility (c d : ℝ) : ℝ := Real.logb 10 (1 / mse c d)

/-- Defining formula for `tileUtility`. -/
theorem tileUtility_def (c d : ℝ) : tileUtility c d = Real.logb 10 (1 / mse c d) := rfl

/-- When `c ≠ d`, `tileUtility c d = -Real.logb 10 ((c - d) ^ 2)`. -/
theorem tileUtility_eq_neg_logb {c d : ℝ} (hcd : c ≠ d) :
    tileUtility c d = -Real.logb 10 ((c - d) ^ 2) := by
  rw [tileUtility_def, mse_def, Real.logb_div one_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hcd)),
    Real.logb_one, zero_sub]

/-- Linear cache hit metric `∑ i, ∑ f, φ i f * w i f` over finite user set `ι` and tile set
`κ` with per-tile weight kernel `w`. -/
def cacheHit {ι κ : Type*} [Fintype ι] [Fintype κ] (φ w : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, ∑ f : κ, φ i f * w i f

/-- Defining formula for `cacheHit`. -/
theorem cacheHit_def {ι κ : Type*} [Fintype ι] [Fintype κ] (φ w : ι → κ → ℝ) :
    cacheHit φ w = ∑ i : ι, ∑ f : κ, φ i f * w i f := rfl

section CacheHitProps

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Cache hit vanishes when the caching strategy is identically zero. -/
@[simp, grind =]
theorem cacheHit_zero_left (w : ι → κ → ℝ) : cacheHit (0 : ι → κ → ℝ) w = 0 := by
  simp [cacheHit_def]

/-- Cache hit vanishes when the utility kernel is identically zero. -/
@[simp, grind =]
theorem cacheHit_zero_right (φ : ι → κ → ℝ) : cacheHit φ (0 : ι → κ → ℝ) = 0 := by
  simp [cacheHit_def]

/-- Additivity of `cacheHit` in the caching strategy matrix. -/
@[simp]
theorem cacheHit_add_left (φ₁ φ₂ w : ι → κ → ℝ) :
    cacheHit (φ₁ + φ₂) w = cacheHit φ₁ w + cacheHit φ₂ w := by
  simp only [cacheHit_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `cacheHit` in the caching strategy matrix. -/
@[simp]
theorem cacheHit_smul_left (a : ℝ) (φ w : ι → κ → ℝ) :
    cacheHit (a • φ) w = a * cacheHit φ w := by
  simp only [cacheHit_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Linearity of `cacheHit` over finite weighted sums of caching strategy matrices. -/
theorem cacheHit_sum_left {α : Type*} (S : Finset α) (c : α → ℝ) (φ : α → ι → κ → ℝ)
    (w : ι → κ → ℝ) :
    cacheHit (fun i f ↦ ∑ a ∈ S, c a * φ a i f) w = ∑ a ∈ S, c a * cacheHit (φ a) w := by
  classical
  induction S using Finset.induction_on with
  | empty => exact cacheHit_zero_left w
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have hsplit : (fun i f ↦ c a * φ a i f + ∑ x ∈ S, c x * φ x i f) =
        c a • φ a + (fun i f ↦ ∑ x ∈ S, c x * φ x i f) := rfl
    rw [hsplit, cacheHit_add_left, cacheHit_smul_left, ih]

/-- Log-MSE cache hit utility `∑ i, ∑ f, φ i f * log_10(1 / (c i f - d i f)^2)`. -/
noncomputable def logCacheHit (φ c d : ι → κ → ℝ) : ℝ :=
  cacheHit φ (fun i f ↦ tileUtility (c i f) (d i f))

/-- Defining formula for `logCacheHit`. -/
theorem logCacheHit_def (φ c d : ι → κ → ℝ) :
    logCacheHit φ c d = ∑ i : ι, ∑ f : κ, φ i f * tileUtility (c i f) (d i f) := rfl

/-- Additivity of `logCacheHit` in the caching strategy matrix. -/
@[simp]
theorem logCacheHit_add_left (φ₁ φ₂ c d : ι → κ → ℝ) :
    logCacheHit (φ₁ + φ₂) c d = logCacheHit φ₁ c d + logCacheHit φ₂ c d :=
  cacheHit_add_left φ₁ φ₂ _

/-- Scalar homogeneity of `logCacheHit` in the caching strategy matrix. -/
@[simp]
theorem logCacheHit_smul_left (a : ℝ) (φ c d : ι → κ → ℝ) :
    logCacheHit (a • φ) c d = a * logCacheHit φ c d :=
  cacheHit_smul_left a φ _

/-- Linearity of `logCacheHit` over finite weighted sums of caching strategy matrices. -/
theorem logCacheHit_sum_left {α : Type*} (S : Finset α) (a : α → ℝ) (φ : α → ι → κ → ℝ)
    (c d : ι → κ → ℝ) :
    logCacheHit (fun i f ↦ ∑ x ∈ S, a x * φ x i f) c d =
      ∑ x ∈ S, a x * logCacheHit (φ x) c d :=
  cacheHit_sum_left S a φ _

end CacheHitProps

/-- Total demand `D_b^t = ∑ f, ∑ i ∈ U, d i f` over a user subset `U`. -/
def totalDemand {ι κ : Type*} [Fintype κ] (U : Finset ι) (d : ι → κ → ℝ) : ℝ :=
  ∑ f : κ, ∑ i ∈ U, d i f

/-- Defining formula for `totalDemand`. -/
theorem totalDemand_def {ι κ : Type*} [Fintype κ] (U : Finset ι) (d : ι → κ → ℝ) :
    totalDemand U d = ∑ f : κ, ∑ i ∈ U, d i f := rfl

/-- Storage capacity feasibility predicate `0 ≤ φ i f` and `∑ i, ∑ f, φ i f ≤ C`. -/
def SatisfiesCacheBudget {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : ι → κ → ℝ) (C : ℝ) : Prop :=
  (∀ i f, 0 ≤ φ i f) ∧ ∑ i : ι, ∑ f : κ, φ i f ≤ C

/-- Defining formula for `SatisfiesCacheBudget`. -/
theorem satisfiesCacheBudget_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : ι → κ → ℝ) (C : ℝ) :
    SatisfiesCacheBudget φ C = ((∀ i f, 0 ≤ φ i f) ∧ ∑ i : ι, ∑ f : κ, φ i f ≤ C) := rfl

/-- Characterization of `SatisfiesCacheBudget`. -/
@[simp, grind =]
theorem satisfiesCacheBudget_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {φ : ι → κ → ℝ} {C : ℝ} :
    SatisfiesCacheBudget φ C ↔ (∀ i f, 0 ≤ φ i f) ∧ ∑ i : ι, ∑ f : κ, φ i f ≤ C := Iff.rfl

end CacheHitMetric

/-! ### Simplex weights and hierarchical DP-FL caching aggregations -/

section HierarchicalCaching

/-- Nonnegative convex combination weights on a finite set `S : Finset α`: every weight is
nonnegative and the weights sum to `1`. -/
def IsSimplexWeights {α : Type*} (S : Finset α) (w : α → ℝ) : Prop :=
  (∀ a ∈ S, 0 ≤ w a) ∧ ∑ a ∈ S, w a = 1

/-- Defining formula for `IsSimplexWeights`. -/
theorem isSimplexWeights_def {α : Type*} (S : Finset α) (w : α → ℝ) :
    IsSimplexWeights S w = ((∀ a ∈ S, 0 ≤ w a) ∧ ∑ a ∈ S, w a = 1) := rfl

/-- Characterization of `IsSimplexWeights`. -/
@[simp, grind =]
theorem isSimplexWeights_iff {α : Type*} {S : Finset α} {w : α → ℝ} :
    IsSimplexWeights S w ↔ (∀ a ∈ S, 0 ≤ w a) ∧ ∑ a ∈ S, w a = 1 := Iff.rfl

namespace IsSimplexWeights

variable {α : Type*} {S : Finset α} {w : α → ℝ}

/-- Every weight in a simplex weight family is nonnegative. -/
theorem nonneg (hw : IsSimplexWeights S w) {a : α} (ha : a ∈ S) : 0 ≤ w a := hw.1 a ha

/-- The sum of simplex weights over `S` equals `1`. -/
theorem sum_eq_one (hw : IsSimplexWeights S w) : ∑ a ∈ S, w a = 1 := hw.2

/-- Every weight in a simplex weight family is at most `1`. -/
theorem le_one (hw : IsSimplexWeights S w) {a : α} (ha : a ∈ S) : w a ≤ 1 := by
  calc w a ≤ ∑ x ∈ S, w x := Finset.single_le_sum hw.1 ha
    _ = 1 := hw.2

/-- A simplex weight family requires `S` to be nonempty. -/
theorem nonempty (hw : IsSimplexWeights S w) : S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := hw.2
  rw [h, Finset.sum_empty] at hsum
  exact zero_ne_one hsum

/-- Key centering identity for simplex combinations: for any reference element `a₀ ∈ S`,
`∑ a ∈ S, w a * g a = g a₀ + ∑ a ∈ S, w a * (g a - g a₀)`. -/
theorem sum_mul_eq_self_add (hw : IsSimplexWeights S w) (a₀ : α) (g : α → ℝ) :
    ∑ a ∈ S, w a * g a = g a₀ + ∑ a ∈ S, w a * (g a - g a₀) := by
  have hsub : ∑ a ∈ S, w a * (g a - g a₀) =
      (∑ a ∈ S, w a * g a) - (∑ a ∈ S, w a) * g a₀ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsub, hw.2, one_mul]
  ring

/-- Punctured-sum version of `sum_mul_eq_self_add` over `S.erase a₀`. -/
theorem sum_mul_eq_self_add_erase [DecidableEq α] (hw : IsSimplexWeights S w)
    (a₀ : α) (g : α → ℝ) :
    ∑ a ∈ S, w a * g a = g a₀ + ∑ a ∈ S.erase a₀, w a * (g a - g a₀) := by
  rw [hw.sum_mul_eq_self_add a₀ g]
  congr 1
  by_cases ha₀ : a₀ ∈ S
  · rw [← Finset.add_sum_erase S (fun a ↦ w a * (g a - g a₀)) ha₀]
    simp
  · rw [Finset.erase_eq_of_notMem ha₀]

end IsSimplexWeights

/-- Temporal weighted caching strategy `φ̃_b^{T+1}` over a sliding window of `τ` slots ending at `T`
(slots `T + 1 - τ + k` for `k ∈ Finset.range τ`, i.e., `T - τ + 1, ..., T`). -/
def temporalStrategy {ι κ : Type*} (τ : ℕ) (σ : ℕ → ℝ) (φ : ℕ → ι → κ → ℝ) (T : ℕ) :
    ι → κ → ℝ :=
  fun i f ↦ ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * φ (T + 1 - τ + k) i f

/-- Defining formula for `temporalStrategy`. -/
theorem temporalStrategy_def {ι κ : Type*} (τ : ℕ) (σ : ℕ → ℝ) (φ : ℕ → ι → κ → ℝ)
    (T : ℕ) (i : ι) (f : κ) :
    temporalStrategy τ σ φ T i f =
      ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * φ (T + 1 - τ + k) i f := rfl

/-- When `τ ≤ T + 1`, `temporalStrategy` equals the interval sum over
`Finset.Ico (T + 1 - τ) (T + 1)`. -/
theorem temporalStrategy_eq_sum_Ico {ι κ : Type*} {τ T : ℕ} (hτ : τ ≤ T + 1)
    (σ : ℕ → ℝ) (φ : ℕ → ι → κ → ℝ) (i : ι) (f : κ) :
    temporalStrategy τ σ φ T i f =
      ∑ t ∈ Finset.Ico (T + 1 - τ) (T + 1), σ t * φ t i f := by
  rw [temporalStrategy_def, Finset.sum_Ico_eq_sum_range]
  have hlen : T + 1 - (T + 1 - τ) = τ := by omega
  rw [hlen]

/-- Intra-BS user-aggregated caching strategy `φ̄_b^{T+1}` combining strategies across users
`i' ∈ U` with weights `υ i'`. -/
def userStrategy {ι κ : Type*} (U : Finset ι) (υ : ι → ℝ) (φTilde : ι → ι → κ → ℝ) :
    ι → κ → ℝ :=
  fun i f ↦ ∑ i' ∈ U, υ i' * φTilde i' i f

/-- Defining formula for `userStrategy`. -/
theorem userStrategy_def {ι κ : Type*} (U : Finset ι) (υ : ι → ℝ)
    (φTilde : ι → ι → κ → ℝ) (i : ι) (f : κ) :
    userStrategy U υ φTilde i f = ∑ i' ∈ U, υ i' * φTilde i' i f := rfl

/-- Inter-BS aggregated caching strategy `(φ_b^{T+1})^{(av)}` combining user-aggregated strategies
across base stations `b' ∈ N` with weights `ρ b'`. -/
def bsStrategy {β ι κ : Type*} (N : Finset β) (ρ : β → ℝ) (φBar : β → ι → κ → ℝ) :
    ι → κ → ℝ :=
  fun i f ↦ ∑ b' ∈ N, ρ b' * φBar b' i f

/-- Defining formula for `bsStrategy`. -/
theorem bsStrategy_def {β ι κ : Type*} (N : Finset β) (ρ : β → ℝ)
    (φBar : β → ι → κ → ℝ) (i : ι) (f : κ) :
    bsStrategy N ρ φBar i f = ∑ b' ∈ N, ρ b' * φBar b' i f := rfl

/-- Linearity of `cacheHit` under temporal aggregation `temporalStrategy`. -/
theorem cacheHit_temporalStrategy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : ℕ) (σ : ℕ → ℝ) (φ : ℕ → ι → κ → ℝ) (T : ℕ) (w : ι → κ → ℝ) :
    cacheHit (temporalStrategy τ σ φ T) w =
      ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * cacheHit (φ (T + 1 - τ + k)) w :=
  cacheHit_sum_left (Finset.range τ) (fun k ↦ σ (T + 1 - τ + k))
    (fun k ↦ φ (T + 1 - τ + k)) w

/-- Linearity of `cacheHit` under intra-BS user aggregation `userStrategy`. -/
theorem cacheHit_userStrategy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Finset ι) (υ : ι → ℝ) (φTilde : ι → ι → κ → ℝ) (w : ι → κ → ℝ) :
    cacheHit (userStrategy U υ φTilde) w = ∑ i' ∈ U, υ i' * cacheHit (φTilde i') w :=
  cacheHit_sum_left U υ φTilde w

/-- Linearity of `cacheHit` under inter-BS aggregation `bsStrategy`. -/
theorem cacheHit_bsStrategy {β ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Finset β) (ρ : β → ℝ) (φBar : β → ι → κ → ℝ) (w : ι → κ → ℝ) :
    cacheHit (bsStrategy N ρ φBar) w = ∑ b' ∈ N, ρ b' * cacheHit (φBar b') w :=
  cacheHit_sum_left N ρ φBar w

/-- Linearity of `logCacheHit` under temporal aggregation `temporalStrategy`. -/
theorem logCacheHit_temporalStrategy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : ℕ) (σ : ℕ → ℝ) (φ : ℕ → ι → κ → ℝ) (T : ℕ) (c d : ι → κ → ℝ) :
    logCacheHit (temporalStrategy τ σ φ T) c d =
      ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * logCacheHit (φ (T + 1 - τ + k)) c d :=
  logCacheHit_sum_left (Finset.range τ) (fun k ↦ σ (T + 1 - τ + k))
    (fun k ↦ φ (T + 1 - τ + k)) c d

/-- Linearity of `logCacheHit` under intra-BS user aggregation `userStrategy`. -/
theorem logCacheHit_userStrategy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Finset ι) (υ : ι → ℝ) (φTilde : ι → ι → κ → ℝ) (c d : ι → κ → ℝ) :
    logCacheHit (userStrategy U υ φTilde) c d =
      ∑ i' ∈ U, υ i' * logCacheHit (φTilde i') c d :=
  logCacheHit_sum_left U υ φTilde c d

/-- Linearity of `logCacheHit` under inter-BS aggregation `bsStrategy`. -/
theorem logCacheHit_bsStrategy {β ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Finset β) (ρ : β → ℝ) (φBar : β → ι → κ → ℝ) (c d : ι → κ → ℝ) :
    logCacheHit (bsStrategy N ρ φBar) c d = ∑ b' ∈ N, ρ b' * logCacheHit (φBar b') c d :=
  logCacheHit_sum_left N ρ φBar c d

end HierarchicalCaching

/-! ### Wireless multicast/unicast rates and delay-aware caching constraints -/

section WirelessAndDelay

/-- Complex baseband multicast downlink signal `y_{b,ij,f}^t` (Eq. (153)):
desired beamformed tile symbol `(h^H v) * x` plus inter-group interference and AWGN noise `n`. -/
def multicastSignal {γ : Type*} {M : ℕ} (G : Finset γ) (h v : Fin M → ℂ) (x : ℂ)
    (hInter vInter : γ → Fin M → ℂ) (xInter : γ → ℂ) (n : ℂ) : ℂ :=
  (∑ m : Fin M, star (h m) * v m) * x +
    (∑ g ∈ G, (∑ m : Fin M, star (hInter g m) * vInter g m) * xInter g) + n

/-- Defining formula for `multicastSignal`. -/
theorem multicastSignal_def {γ : Type*} {M : ℕ} (G : Finset γ) (h v : Fin M → ℂ) (x : ℂ)
    (hInter vInter : γ → Fin M → ℂ) (xInter : γ → ℂ) (n : ℂ) :
    multicastSignal G h v x hInter vInter xInter n =
      (∑ m : Fin M, star (h m) * v m) * x +
        (∑ g ∈ G, (∑ m : Fin M, star (hInter g m) * vInter g m) * xInter g) + n := rfl

/-- Complex baseband unicast downlink signal `y_{b,il,f}^t` (Eq. (158)):
desired beamformed tile symbol `(g^H w) * x` plus inter-group interference and AWGN noise `n`. -/
def unicastSignal {γ : Type*} {M : ℕ} (G : Finset γ) (g w : Fin M → ℂ) (x : ℂ)
    (gInter wInter : γ → Fin M → ℂ) (xInter : γ → ℂ) (n : ℂ) : ℂ :=
  (∑ m : Fin M, star (g m) * w m) * x +
    (∑ s ∈ G, (∑ m : Fin M, star (gInter s m) * wInter s m) * xInter s) + n

/-- Defining formula for `unicastSignal`. -/
theorem unicastSignal_def {γ : Type*} {M : ℕ} (G : Finset γ) (g w : Fin M → ℂ) (x : ℂ)
    (gInter wInter : γ → Fin M → ℂ) (xInter : γ → ℂ) (n : ℂ) :
    unicastSignal G g w x gInter wInter xInter n =
      (∑ m : Fin M, star (g m) * w m) * x +
        (∑ s ∈ G, (∑ m : Fin M, star (gInter s m) * wInter s m) * xInter s) + n := rfl

/-- Aggregate inter-group interference power `I = ∑ g ∈ G, ‖h_g^H v_g‖^2` (Eqs. (455), (460)).
-/
noncomputable def groupInterferencePower {γ : Type*} {M : ℕ} (G : Finset γ)
    (hInter vInter : γ → Fin M → ℂ) : ℝ :=
  ∑ g ∈ G, ‖∑ m : Fin M, star (hInter g m) * vInter g m‖ ^ 2

/-- Defining formula for `groupInterferencePower`. -/
theorem groupInterferencePower_def {γ : Type*} {M : ℕ} (G : Finset γ)
    (hInter vInter : γ → Fin M → ℂ) :
    groupInterferencePower G hInter vInter =
      ∑ g ∈ G, ‖∑ m : Fin M, star (hInter g m) * vInter g m‖ ^ 2 := rfl

/-- `groupInterferencePower` is always nonnegative. -/
theorem groupInterferencePower_nonneg {γ : Type*} {M : ℕ} (G : Finset γ)
    (hInter vInter : γ → Fin M → ℂ) :
    0 ≤ groupInterferencePower G hInter vInter :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Shannon-type achievable transmission rate `log_2(1 + signal / (interference + noiseVar))`. -/
noncomputable def sinrRate (signal interference noiseVar : ℝ) : ℝ :=
  Real.logb 2 (1 + signal / (interference + noiseVar))

/-- Defining formula for `sinrRate`. -/
theorem sinrRate_def (signal interference noiseVar : ℝ) :
    sinrRate signal interference noiseVar =
      Real.logb 2 (1 + signal / (interference + noiseVar)) := rfl

/-- Nonnegativity of `sinrRate` whenever signal, interference, and noise variance are nonnegative
with `0 < interference + noiseVar`. -/
theorem sinrRate_nonneg {signal interference noiseVar : ℝ}
    (hsig : 0 ≤ signal) (hden : 0 < interference + noiseVar) :
    0 ≤ sinrRate signal interference noiseVar := by
  rw [sinrRate_def]
  refine Real.logb_nonneg one_lt_two ?_
  linarith [div_nonneg hsig hden.le]

/-- Multicast downlink achievable rate `R_{b,i,f}^t(m)` for Rayleigh channel vector `h`,
beamforming vector `v`, inter-BS interference `I`, and noise variance `σSq`. -/
noncomputable def multicastRate {M : ℕ} (h v : Fin M → ℂ) (I σSq : ℝ) : ℝ :=
  sinrRate (‖∑ m : Fin M, star (h m) * v m‖ ^ 2) I σSq

/-- Defining formula for `multicastRate`. -/
theorem multicastRate_def {M : ℕ} (h v : Fin M → ℂ) (I σSq : ℝ) :
    multicastRate h v I σSq = sinrRate (‖∑ m : Fin M, star (h m) * v m‖ ^ 2) I σSq := rfl

/-- Unicast downlink achievable rate `R_{b,i,f}^t(u)` for channel vector `g`, beamforming vector
`w`, inter-BS interference `I`, and noise variance `σSq`. -/
noncomputable def unicastRate {M : ℕ} (g w : Fin M → ℂ) (I σSq : ℝ) : ℝ :=
  sinrRate (‖∑ m : Fin M, star (g m) * w m‖ ^ 2) I σSq

/-- Defining formula for `unicastRate`. -/
theorem unicastRate_def {M : ℕ} (g w : Fin M → ℂ) (I σSq : ℝ) :
    unicastRate g w I σSq = sinrRate (‖∑ m : Fin M, star (g m) * w m‖ ^ 2) I σSq := rfl

/-- Edge GPU rendering delay `T_{b,i,f}(r) = cycles / gpuFreq`. -/
noncomputable def renderDelay (cycles gpuFreq : ℝ) : ℝ := cycles / gpuFreq

/-- Defining formula for `renderDelay`. -/
theorem renderDelay_def (cycles gpuFreq : ℝ) : renderDelay cycles gpuFreq = cycles / gpuFreq := rfl

/-- Compressed FoV transmission delay `fovSize / (compRatio * rate)`. -/
noncomputable def txDelay (fovSize compRatio rate : ℝ) : ℝ := fovSize / (compRatio * rate)

/-- Defining formula for `txDelay`. -/
theorem txDelay_def (fovSize compRatio rate : ℝ) :
    txDelay fovSize compRatio rate = fovSize / (compRatio * rate) := rfl

/-- Total VR interaction latency `renderDelay + txDelay`. -/
noncomputable def totalInteractionDelay (cycles gpuFreq fovSize compRatio rate : ℝ) : ℝ :=
  renderDelay cycles gpuFreq + txDelay fovSize compRatio rate

/-- Defining formula for `totalInteractionDelay`. -/
theorem totalInteractionDelay_def (cycles gpuFreq fovSize compRatio rate : ℝ) :
    totalInteractionDelay cycles gpuFreq fovSize compRatio rate =
      renderDelay cycles gpuFreq + txDelay fovSize compRatio rate := rfl

/-- Aggregate delay-aware slot latency
`∑ i, ∑ f, (φ i f * Tw i f + (1 - φ i f) * (Tw i f + Tfl i f))` where `Tw` is wireless access
delay and `Tfl` is fronthaul server fetch delay. -/
def expectedSlotDelay {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ Tw Tfl : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, ∑ f : κ, (φ i f * Tw i f + (1 - φ i f) * (Tw i f + Tfl i f))

/-- Defining formula for `expectedSlotDelay`. -/
theorem expectedSlotDelay_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ Tw Tfl : ι → κ → ℝ) :
    expectedSlotDelay φ Tw Tfl =
      ∑ i : ι, ∑ f : κ, (φ i f * Tw i f + (1 - φ i f) * (Tw i f + Tfl i f)) := rfl

/-- Algebraic simplification of `expectedSlotDelay` showing the fronthaul penalty `(1 - φ) * Tfl`.
-/
theorem expectedSlotDelay_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ Tw Tfl : ι → κ → ℝ) :
    expectedSlotDelay φ Tw Tfl = ∑ i : ι, ∑ f : κ, (Tw i f + (1 - φ i f) * Tfl i f) := by
  simp only [expectedSlotDelay_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  ring

/-- Joint storage budget and interaction latency constraints for the delay-aware DP-FL problem. -/
def SatisfiesDelayAwareConstraints {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ Tw Tfl Tth : ι → κ → ℝ) (C : ℝ) : Prop :=
  SatisfiesCacheBudget φ C ∧ expectedSlotDelay φ Tw Tfl ≤ ∑ i : ι, ∑ f : κ, Tth i f

/-- Defining formula for `SatisfiesDelayAwareConstraints`. -/
theorem satisfiesDelayAwareConstraints_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ Tw Tfl Tth : ι → κ → ℝ) (C : ℝ) :
    SatisfiesDelayAwareConstraints φ Tw Tfl Tth C =
      (SatisfiesCacheBudget φ C ∧ expectedSlotDelay φ Tw Tfl ≤ ∑ i : ι, ∑ f : κ, Tth i f) := rfl

/-- Characterization of `SatisfiesDelayAwareConstraints`. -/
@[simp, grind =]
theorem satisfiesDelayAwareConstraints_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {φ Tw Tfl Tth : ι → κ → ℝ} {C : ℝ} :
    SatisfiesDelayAwareConstraints φ Tw Tfl Tth C ↔
      SatisfiesCacheBudget φ C ∧ expectedSlotDelay φ Tw Tfl ≤ ∑ i : ι, ∑ f : κ, Tth i f :=
  Iff.rfl

end WirelessAndDelay

end Papers.arxiv_2501_11745
