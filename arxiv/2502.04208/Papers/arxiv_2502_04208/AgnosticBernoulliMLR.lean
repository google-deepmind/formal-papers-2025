module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04208.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Label-Agnostic Bernoulli Coarsening, Mixed Derivative, and MLR Property

This module formalizes the first part of Appendix B.3 ("Label Agnostic Bernoulli",
`\label{eq:agnostic.bernoulli}`) of Grünwald and Koolen (`arXiv:2502.04208v2`) in Lean with
standard axioms:

1. **Label-flip coarsening and sufficient statistic**: `agnosticObs`, `agnosticPrefixObs`,
   `agnosticTrueCount`, `agnosticMajCount`, `agnosticStat`, and `agnosticJointPMF`, proving
   invariance under global bit flips and exact probability normalization on the `2^n` atoms with
   `u 0 = true`.
2. **Exact mixed second derivative and monotone likelihood ratio property**: `agnosticStatPMF`,
   `agnosticStatSupp`, `agnosticStatMeasure`, `agnosticStatDensity`, the exact mixed partial
   derivative formula `(d/dθ)(d/dt) log f_θ(t)` in terms of `φ = θ / (1 - θ)`, nonnegativity on
   `(1 / 2, 1) × [m / 2, ∞)`, and `HasMLRProperty` (including boundary monotonicity at `θ = 1`
   and the reversed-parameter formulation `η = 1 - θ`).

## Main declarations

- `Papers.arxiv_2502_04208.agnosticObs`,
  `Papers.arxiv_2502_04208.agnosticPrefixObs`,
  `Papers.arxiv_2502_04208.agnosticTrueCount`,
  `Papers.arxiv_2502_04208.agnosticMajCount`,
  `Papers.arxiv_2502_04208.agnosticStat`,
  `Papers.arxiv_2502_04208.agnosticJointPMF`,
  `Papers.arxiv_2502_04208.agnosticStatPMF`,
  `Papers.arxiv_2502_04208.agnosticStatSupp`,
  `Papers.arxiv_2502_04208.agnosticStatCount`,
  `Papers.arxiv_2502_04208.agnosticStatMultiplicity`,
  `Papers.arxiv_2502_04208.agnosticStatMeasure`,
  `Papers.arxiv_2502_04208.agnosticStatDensity`,
  `Papers.arxiv_2502_04208.agnosticNegStat`,
  `Papers.arxiv_2502_04208.agnosticNegStatSupp`,
  `Papers.arxiv_2502_04208.agnosticNegStatMeasure`,
  `Papers.arxiv_2502_04208.agnosticNegStatDensity`.
- `Papers.arxiv_2502_04208.sum_agnosticJointPMF_eq_one`,
  `Papers.arxiv_2502_04208.hasDerivAt_log_agnosticStatPMF_t`,
  `Papers.arxiv_2502_04208.hasDerivAt_deriv_log_agnosticStatPMF_theta`,
  `Papers.arxiv_2502_04208.deriv_theta_deriv_t_log_agnosticStatPMF`,
  `Papers.arxiv_2502_04208.mixed_deriv_log_agnosticStatPMF_nonneg`,
  `Papers.arxiv_2502_04208.monotoneOn_agnosticStatPMF_div_of_lt_one`,
  `Papers.arxiv_2502_04208.monotoneOn_agnosticStatDensity_div`,
  `Papers.arxiv_2502_04208.isProbabilityMeasure_agnosticStatDensity`,
  `Papers.arxiv_2502_04208.hasMLRProperty_agnosticStatDensity`,
  `Papers.arxiv_2502_04208.hasMLRProperty_agnosticNegStatDensity`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`, Appendix B.3, Eq. (13)):

- Coarsening `U_i = 1_{Y_i = Y_1}`, majority count `T_n = max {∑ U_i, n - ∑ U_i}`, and joint PMF
  `f_θ(u^n)`: `agnosticObs`, `agnosticMajCount`, `agnosticJointPMF`, `sum_agnosticJointPMF_eq_one`.
- Mixed second partial derivative and monotone likelihood ratio property:
  `deriv_theta_deriv_t_log_agnosticStatPMF`, `mixed_deriv_log_agnosticStatPMF_nonneg`,
  `hasMLRProperty_agnosticStatDensity`, `hasMLRProperty_agnosticNegStatDensity`.
-/

public section

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04208

section CoarseningAndPMF

/-- Label-flip invariant coarsening `U_i = 1_{Y_i = Y_0}` of a binary sequence `Y : ℕ → Bool`. -/
@[expose] def agnosticObs (Y : ℕ → Bool) (i : ℕ) : Bool :=
  decide (Y i = Y 0)

lemma agnosticObs_def (Y : ℕ → Bool) (i : ℕ) : agnosticObs Y i = decide (Y i = Y 0) := rfl

@[simp, grind =]
lemma agnosticObs_apply (Y : ℕ → Bool) (i : ℕ) : agnosticObs Y i = decide (Y i = Y 0) := rfl

lemma agnosticObs_zero (Y : ℕ → Bool) : agnosticObs Y 0 = true := by simp [agnosticObs]

@[simp]
lemma agnosticObs_not (Y : ℕ → Bool) : agnosticObs (fun i ↦ !(Y i)) = agnosticObs Y := by
  ext i; simp only [agnosticObs_apply]; cases Y i <;> cases Y 0 <;> rfl

lemma measurable_agnosticObs (i : ℕ) :
    Measurable (fun Y : ℕ → Bool ↦ agnosticObs Y i) := by
  have heq : (fun Y : ℕ → Bool ↦ agnosticObs Y i) =
      fun Y : ℕ → Bool ↦ if Y i = Y 0 then true else false := by
    ext Y; simp [agnosticObs]
  rw [heq]
  exact (measurable_const (a := true)).ite
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply 0)) measurable_const

/-- Finite-prefix label-flip coarsening on `Fin (n + 1) → Bool`. -/
@[expose] def agnosticPrefixObs (n : ℕ) (y : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun i ↦ decide (y i = y 0)

lemma agnosticPrefixObs_def (n : ℕ) (y : Fin (n + 1) → Bool) :
    agnosticPrefixObs n y = fun i ↦ decide (y i = y 0) := rfl

@[simp, grind =]
lemma agnosticPrefixObs_apply (n : ℕ) (y : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    agnosticPrefixObs n y i = decide (y i = y 0) := rfl

lemma agnosticPrefixObs_zero (n : ℕ) (y : Fin (n + 1) → Bool) :
    agnosticPrefixObs n y 0 = true := by simp [agnosticPrefixObs]

@[simp]
lemma agnosticPrefixObs_not (n : ℕ) (y : Fin (n + 1) → Bool) :
    agnosticPrefixObs n (fun i ↦ !(y i)) = agnosticPrefixObs n y := by
  ext i; simp only [agnosticPrefixObs_apply]; cases y i <;> cases y 0 <;> rfl

lemma prefixObs_agnosticObs (Y : ℕ → Bool) (n : ℕ) :
    prefixObs (E := fun _ ↦ Bool) (fun i (Z : ℕ → Bool) ↦ agnosticObs Z i) (n + 1) Y =
      agnosticPrefixObs n (prefixObs (E := fun _ ↦ Bool) (fun i (Z : ℕ → Bool) ↦ Z i) (n + 1) Y) :=
  rfl

/-- Number of `true` coordinates in `u : Fin (n + 1) → Bool`. -/
@[expose] def agnosticTrueCount (n : ℕ) (u : Fin (n + 1) → Bool) : ℕ :=
  ∑ i : Fin (n + 1), if u i then 1 else 0

lemma agnosticTrueCount_def (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticTrueCount n u = ∑ i : Fin (n + 1), if u i then 1 else 0 := rfl

lemma agnosticTrueCount_le (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticTrueCount n u ≤ n + 1 := by
  rw [agnosticTrueCount]
  calc (∑ i : Fin (n + 1), if u i then 1 else 0)
      ≤ ∑ _i : Fin (n + 1), 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
    _ = n + 1 := by simp

@[simp]
lemma agnosticTrueCount_not (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticTrueCount n (fun i ↦ !(u i)) = (n + 1) - agnosticTrueCount n u := by
  have hsum : agnosticTrueCount n (fun i ↦ !(u i)) + agnosticTrueCount n u = n + 1 := by
    rw [agnosticTrueCount, agnosticTrueCount, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin (n + 1),
        (if (fun j ↦ !(u j)) i then 1 else 0) + (if u i then 1 else 0) = 1 :=
      fun i ↦ by dsimp only; by_cases h : u i = true <;> simp [h]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Majority outcome count `T_{n+1}(u) = max {∑ u_i, (n + 1) - ∑ u_i}` on `Fin (n + 1) → Bool`. -/
@[expose] def agnosticMajCount (n : ℕ) (u : Fin (n + 1) → Bool) : ℕ :=
  max (agnosticTrueCount n u) ((n + 1) - agnosticTrueCount n u)

lemma agnosticMajCount_def (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticMajCount n u = max (agnosticTrueCount n u) ((n + 1) - agnosticTrueCount n u) := rfl

lemma agnosticMajCount_le (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticMajCount n u ≤ n + 1 :=
  max_le (agnosticTrueCount_le n u) (Nat.sub_le _ _)

lemma two_mul_agnosticMajCount_ge (n : ℕ) (u : Fin (n + 1) → Bool) :
    n + 1 ≤ 2 * agnosticMajCount n u := by
  have h1 : agnosticTrueCount n u ≤ agnosticMajCount n u := le_max_left _ _
  have h2 : (n + 1) - agnosticTrueCount n u ≤ agnosticMajCount n u := le_max_right _ _
  have h3 := agnosticTrueCount_le n u
  omega

@[simp]
lemma agnosticMajCount_not (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticMajCount n (fun i ↦ !(u i)) = agnosticMajCount n u := by
  rw [agnosticMajCount, agnosticTrueCount_not, Nat.sub_sub_self (agnosticTrueCount_le n u),
    max_comm, ← agnosticMajCount]

@[simp]
lemma agnosticMajCount_zero (u : Fin 1 → Bool) : agnosticMajCount 0 u = 1 := by
  have h1 := agnosticMajCount_le 0 u
  have h2 := two_mul_agnosticMajCount_ge 0 u
  omega

/-- Real-valued sufficient statistic `tStat n u = (agnosticMajCount n u : ℝ)`. -/
@[expose] def agnosticStat (n : ℕ) (u : Fin (n + 1) → Bool) : ℝ :=
  (agnosticMajCount n u : ℝ)

lemma agnosticStat_def (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticStat n u = (agnosticMajCount n u : ℝ) := rfl

@[simp, grind =]
lemma agnosticStat_apply (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticStat n u = (agnosticMajCount n u : ℝ) := rfl

/-- Joint probability mass function `f_θ(u)` of the coarsened Bernoulli sequence `(U_0, ..., U_n)`
under counting measure on `Fin (n + 1) → Bool`, supported on the `2^n` sequences with `u 0 = true`.
-/
@[expose] def agnosticJointPMF (n : ℕ) (θ : ℝ) (u : Fin (n + 1) → Bool) : ℝ :=
  if u 0 = true then
    θ ^ agnosticMajCount n u * (1 - θ) ^ (n + 1 - agnosticMajCount n u) +
      (1 - θ) ^ agnosticMajCount n u * θ ^ (n + 1 - agnosticMajCount n u)
  else
    0

lemma agnosticJointPMF_def (n : ℕ) (θ : ℝ) (u : Fin (n + 1) → Bool) :
    agnosticJointPMF n θ u =
      if u 0 = true then
        θ ^ agnosticMajCount n u * (1 - θ) ^ (n + 1 - agnosticMajCount n u) +
          (1 - θ) ^ agnosticMajCount n u * θ ^ (n + 1 - agnosticMajCount n u)
      else
        0 := rfl

lemma agnosticJointPMF_one_sub (n : ℕ) (θ : ℝ) (u : Fin (n + 1) → Bool) :
    agnosticJointPMF n (1 - θ) u = agnosticJointPMF n θ u := by
  simp only [agnosticJointPMF, sub_sub_cancel]; split_ifs <;> [ring; rfl]

lemma agnosticJointPMF_nonneg {n : ℕ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (u : Fin (n + 1) → Bool) : 0 ≤ agnosticJointPMF n θ u := by
  rw [agnosticJointPMF]; split_ifs
  · positivity [hθ.1, sub_nonneg.2 hθ.2]
  · exact le_rfl

lemma agnosticJointPMF_pos {n : ℕ} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {u : Fin (n + 1) → Bool} (hu0 : u 0 = true) : 0 < agnosticJointPMF n θ u := by
  rw [agnosticJointPMF, ite_eq_left_iff.mpr fun h ↦ (h hu0).elim]
  have h1 : 0 < θ := hθ.1
  have h2 : 0 < 1 - θ := sub_pos.2 hθ.2
  positivity

private lemma prod_bernoulli_eq_pow (n : ℕ) (θ : ℝ) (y : Fin (n + 1) → Bool) :
    (∏ i : Fin (n + 1), if y i then θ else 1 - θ) =
      θ ^ agnosticTrueCount n y * (1 - θ) ^ ((n + 1) - agnosticTrueCount n y) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.card_filter]
  have hnc : (Finset.univ.filter fun i : Fin (n + 1) ↦ ¬(y i = true)).card =
      (n + 1) - agnosticTrueCount n y := by
    have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦ ¬(y i = true)) =
        Finset.univ.filter fun i : Fin (n + 1) ↦ (!y i) = true := by
      ext i; cases y i <;> simp
    rw [hfilt, Finset.card_filter, ← agnosticTrueCount, agnosticTrueCount_not]
  rw [hnc, ← agnosticTrueCount]

lemma agnosticJointPMF_eq_bernoulli_pair (n : ℕ) (θ : ℝ) {u : Fin (n + 1) → Bool}
    (hu0 : u 0 = true) :
    agnosticJointPMF n θ u =
      (∏ i : Fin (n + 1), if u i then θ else 1 - θ) +
        (∏ i : Fin (n + 1), if !(u i) then θ else 1 - θ) := by
  rw [agnosticJointPMF, ite_eq_left_iff.mpr fun h ↦ (h hu0).elim,
    prod_bernoulli_eq_pow, prod_bernoulli_eq_pow, agnosticTrueCount_not]
  have hle := agnosticTrueCount_le n u
  rw [Nat.sub_sub_self hle, agnosticMajCount]
  rcases le_total (agnosticTrueCount n u) ((n + 1) - agnosticTrueCount n u) with h | h
  · rw [max_eq_right h, Nat.sub_sub_self hle]; ring
  · rw [max_eq_left h]; ring

private def flipFiberEquiv (n : ℕ) :
    (Fin (n + 1) → Bool) ≃ Bool × {u : Fin (n + 1) → Bool // u 0 = true} where
  toFun y := (y 0, ⟨agnosticPrefixObs n y, agnosticPrefixObs_zero n y⟩)
  invFun p := fun i ↦ if p.1 then p.2.1 i else !(p.2.1 i)
  left_inv y := by ext i; cases h0 : y 0 <;> cases hi : y i <;> simp [agnosticPrefixObs, h0, hi]
  right_inv := fun ⟨b, ⟨u, hu0⟩⟩ ↦ Prod.ext (by cases b <;> simp [hu0])
    (Subtype.ext (funext fun i ↦ by
      cases b <;> cases hi : u i <;> simp [agnosticPrefixObs, hu0, hi]))

private lemma sum_prod_bernoulli_eq_one (n : ℕ) (θ : ℝ) :
    (∑ y : Fin (n + 1) → Bool, ∏ i : Fin (n + 1), if y i then θ else 1 - θ) = 1 := by
  induction n with
  | zero => rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]; simp
  | succ n ih =>
    let e : Bool × (Fin (n + 1) → Bool) ≃ (Fin (n + 2) → Bool) :=
      { toFun := fun p ↦ Fin.snoc p.2 p.1
        invFun := fun y ↦ (y (Fin.last (n + 1)), Fin.init y)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := Fin.snoc_init_self }
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    have hstep : ∀ b : Bool,
        (∑ f : Fin (n + 1) → Bool,
          ∏ i : Fin (n + 2), if Fin.snoc (α := fun _ ↦ Bool) f b i then θ else 1 - θ) =
          (if b then θ else 1 - θ) := fun b ↦ by
      simp only [Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc, ← Finset.sum_mul]
      have hre :
          (∑ f : Fin (n + 1) → Bool,
            (∏ i : Fin n, if f i.castSucc = true then θ else 1 - θ) *
              if f (Fin.last n) = true then θ else 1 - θ) =
          ∑ f : Fin (n + 1) → Bool, ∏ j : Fin (n + 1), if f j = true then θ else 1 - θ :=
        Finset.sum_congr rfl fun f _ ↦
          (Fin.prod_univ_castSucc fun j : Fin (n + 1) ↦ if f j = true then θ else 1 - θ).symm
      rw [hre, ih, one_mul]
    simp [hstep]

/-- The joint PMF `agnosticJointPMF n θ` sums to `1` over `u : Fin (n + 1) → Bool` for every
`θ : ℝ`. -/
theorem sum_agnosticJointPMF_eq_one (n : ℕ) (θ : ℝ) :
    (∑ u : Fin (n + 1) → Bool, agnosticJointPMF n θ u) = 1 := by
  have hsub :
      (∑ u : Fin (n + 1) → Bool, agnosticJointPMF n θ u) =
        ∑ u : {u : Fin (n + 1) → Bool // u 0 = true}, agnosticJointPMF n θ u.1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun u : Fin (n + 1) → Bool ↦ u 0 = true)]
    have hzero :
        (∑ u : {u : Fin (n + 1) → Bool // ¬(u 0 = true)}, agnosticJointPMF n θ u.1) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        rw [agnosticJointPMF, ite_eq_right_iff.mpr fun h0 ↦ (u.2 h0).elim]
    rw [hzero, add_zero]
  rw [hsub, ← sum_prod_bernoulli_eq_one n θ, ← Equiv.sum_comp (flipFiberEquiv n).symm,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_bool, agnosticJointPMF_eq_bernoulli_pair n θ u.2]
  simp [flipFiberEquiv]

end CoarseningAndPMF

section MixedDerivativeAndMLR

/-- Continuous extension `f_θ(t) = θ^t (1 - θ)^(m - t) + (1 - θ)^t θ^(m - t)` of the sufficient
statistic probability mass function on `t : ℝ`. -/
@[expose] noncomputable def agnosticStatPMF (m : ℕ) (θ t : ℝ) : ℝ :=
  θ ^ t * (1 - θ) ^ ((m : ℝ) - t) + (1 - θ) ^ t * θ ^ ((m : ℝ) - t)

lemma agnosticStatPMF_def (m : ℕ) (θ t : ℝ) :
    agnosticStatPMF m θ t =
      θ ^ t * (1 - θ) ^ ((m : ℝ) - t) + (1 - θ) ^ t * θ ^ ((m : ℝ) - t) := rfl

lemma agnosticStatPMF_one_sub (m : ℕ) (θ t : ℝ) :
    agnosticStatPMF m (1 - θ) t = agnosticStatPMF m θ t := by
  simp only [agnosticStatPMF, sub_sub_cancel]; ring

lemma agnosticStatPMF_natCast (m k : ℕ) (hk : k ≤ m) (θ : ℝ) :
    agnosticStatPMF m θ (k : ℝ) = θ ^ k * (1 - θ) ^ (m - k) + (1 - θ) ^ k * θ ^ (m - k) := by
  rw [agnosticStatPMF, ← Nat.cast_sub hk]; simp

lemma agnosticStatPMF_pos {m : ℕ} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < agnosticStatPMF m θ t := by
  rw [agnosticStatPMF]; have h1 : 0 < θ := hθ.1; have h2 : 0 < 1 - θ := sub_pos.2 hθ.2; positivity

lemma agnosticStatPMF_eq_phi (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    agnosticStatPMF m θ t =
      (1 - θ) ^ (m : ℝ) * (θ / (1 - θ)) ^ ((m : ℝ) - t) *
        ((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1) := by
  have h2 : 0 < 1 - θ := sub_pos.2 hθ.2
  have hφ : 0 < θ / (1 - θ) := div_pos hθ.1 h2
  have hθ_eq : θ = (θ / (1 - θ)) * (1 - θ) := (div_mul_cancel₀ θ h2.ne').symm
  have hpow1 : θ ^ t = (θ / (1 - θ)) ^ t * (1 - θ) ^ t := by
    conv_lhs => rw [hθ_eq]
    exact Real.mul_rpow hφ.le h2.le
  have hpow2 : θ ^ ((m : ℝ) - t) = (θ / (1 - θ)) ^ ((m : ℝ) - t) * (1 - θ) ^ ((m : ℝ) - t) := by
    conv_lhs => rw [hθ_eq]
    exact Real.mul_rpow hφ.le h2.le
  have h1m1 : (1 - θ) ^ t * (1 - θ) ^ ((m : ℝ) - t) = (1 - θ) ^ (m : ℝ) := by
    rw [← Real.rpow_add h2, add_sub_cancel]
  have hφ_add :
      (θ / (1 - θ)) ^ ((m : ℝ) - t) * (θ / (1 - θ)) ^ (2 * t - (m : ℝ)) =
        (θ / (1 - θ)) ^ t := by
    rw [← Real.rpow_add hφ]; congr 1; ring
  rw [agnosticStatPMF, hpow1, hpow2]
  calc
    (θ / (1 - θ)) ^ t * (1 - θ) ^ t * (1 - θ) ^ ((m : ℝ) - t) +
        (1 - θ) ^ t * ((θ / (1 - θ)) ^ ((m : ℝ) - t) * (1 - θ) ^ ((m : ℝ) - t)) =
      ((θ / (1 - θ)) ^ t + (θ / (1 - θ)) ^ ((m : ℝ) - t)) *
        ((1 - θ) ^ t * (1 - θ) ^ ((m : ℝ) - t)) := by ring
    _ = (1 - θ) ^ (m : ℝ) * (θ / (1 - θ)) ^ ((m : ℝ) - t) *
          ((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1) := by rw [h1m1, ← hφ_add]; ring

lemma log_agnosticStatPMF_eq (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    Real.log (agnosticStatPMF m θ t) =
      (m : ℝ) * Real.log (1 - θ) + ((m : ℝ) - t) * Real.log (θ / (1 - θ)) +
        Real.log ((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1) := by
  have h2 : 0 < 1 - θ := sub_pos.2 hθ.2
  have hφ : 0 < θ / (1 - θ) := div_pos hθ.1 h2
  have hp1 : 0 < (1 - θ) ^ (m : ℝ) := Real.rpow_pos_of_pos h2 _
  have hp2 : 0 < (θ / (1 - θ)) ^ ((m : ℝ) - t) := Real.rpow_pos_of_pos hφ _
  have hp3 : 0 < (θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1 :=
    add_pos (Real.rpow_pos_of_pos hφ _) zero_lt_one
  rw [agnosticStatPMF_eq_phi m hθ t, Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne',
    Real.log_mul hp1.ne' hp2.ne', Real.log_rpow h2, Real.log_rpow hφ]

/-- First partial derivative `(d/dt) log f_θ(t)` in terms of `φ = θ / (1 - θ)`. -/
theorem hasDerivAt_log_agnosticStatPMF_t (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun t' ↦ Real.log (agnosticStatPMF m θ t'))
      (Real.log (θ / (1 - θ)) *
        (((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) - 1) /
          ((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1))) t := by
  have hφ : 0 < θ / (1 - θ) := div_pos hθ.1 (sub_pos.2 hθ.2)
  let φ : ℝ := θ / (1 - θ)
  have hfun :
      (fun t' ↦ Real.log (agnosticStatPMF m θ t')) =
        fun t' ↦ (m : ℝ) * Real.log (1 - θ) + ((m : ℝ) - t') * Real.log φ +
          Real.log (Real.exp (Real.log φ * (2 * t' - (m : ℝ))) + 1) := by
    ext t'; rw [log_agnosticStatPMF_eq m hθ t', Real.rpow_def_of_pos hφ]
  rw [hfun]
  have hd1 : HasDerivAt (fun _ : ℝ ↦ (m : ℝ) * Real.log (1 - θ)) 0 t := hasDerivAt_const t _
  have hd2 : HasDerivAt (fun t' : ℝ ↦ ((m : ℝ) - t') * Real.log φ) (-Real.log φ) t := by
    simpa using ((hasDerivAt_const t (m : ℝ)).sub (hasDerivAt_id t)).mul_const (Real.log φ)
  have hlin : HasDerivAt (fun t' : ℝ ↦ Real.log φ * (2 * t' - (m : ℝ)))
      (Real.log φ * (2 * 1 - 0)) t :=
    (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t (m : ℝ))).const_mul (Real.log φ)
  have hexp :
      HasDerivAt (fun t' : ℝ ↦ Real.exp (Real.log φ * (2 * t' - (m : ℝ))) + 1)
        (Real.log φ * (2 * 1 - 0) * Real.exp (Real.log φ * (2 * t - (m : ℝ)))) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hlin.exp.add_const (1 : ℝ))
  have hd3 := hexp.log (by positivity : Real.exp (Real.log φ * (2 * t - (m : ℝ))) + 1 ≠ 0)
  refine ((hd1.add hd2).add hd3).congr_deriv ?_
  have hexp_eq : Real.exp (Real.log φ * (2 * t - (m : ℝ))) = φ ^ (2 * t - (m : ℝ)) :=
    (Real.rpow_def_of_pos hφ _).symm
  have hden_ne : φ ^ (2 * t - (m : ℝ)) + 1 ≠ 0 := by
    have : 0 < φ ^ (2 * t - (m : ℝ)) := Real.rpow_pos_of_pos hφ _; linarith
  rw [hexp_eq]; field_simp [hden_ne]; ring

lemma deriv_log_agnosticStatPMF_t (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    deriv (fun t' ↦ Real.log (agnosticStatPMF m θ t')) t =
      Real.log (θ / (1 - θ)) *
        (((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) - 1) /
          ((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1)) :=
  (hasDerivAt_log_agnosticStatPMF_t m hθ t).deriv

private lemma hasDerivAt_phi_log_ratio (s x : ℝ) (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦ Real.log y * ((Real.exp (s * Real.log y) - 1) / (Real.exp (s * Real.log y) + 1)))
      ((1 / (x * (x ^ s + 1) ^ 2)) * (2 * s * x ^ s * Real.log x + x ^ (2 * s) - 1)) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hexp :
      HasDerivAt (fun y : ℝ ↦ Real.exp (s * Real.log y))
        (s * x⁻¹ * Real.exp (s * Real.log x)) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hlog.const_mul s).exp
  have hquot := (hexp.sub_const 1).div (hexp.add_const 1)
    (by positivity : Real.exp (s * Real.log x) + 1 ≠ 0)
  refine (hlog.mul hquot).congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hexp1 : Real.exp (s * Real.log x) = x ^ s := by
    rw [mul_comm, ← Real.rpow_def_of_pos hx]
  have hexp2 : (x ^ s) ^ 2 = x ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; ring
  have hxs_den : x ^ s + 1 ≠ 0 := by
    have : 0 < x ^ s := Real.rpow_pos_of_pos hx _; linarith
  rw [hexp1, ← hexp2]; field_simp [hx.ne', hxs_den]; ring

private lemma hasDerivAt_odds {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun θ' : ℝ ↦ θ' / (1 - θ')) ((θ / (1 - θ) + 1) ^ 2) θ := by
  have h2 : 0 < 1 - θ := sub_pos.2 hθ.2
  have hd := (hasDerivAt_id θ).div ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)) h2.ne'
  refine hd.congr_deriv ?_
  dsimp only [Pi.sub_apply, id_eq]
  field_simp [h2.ne']; ring

/-- Exact mixed partial derivative `(d/dθ)(d/dt) log f_θ(t)` from Appendix B.3 of
`arXiv:2502.04208v2`, expressed in terms of `φ = θ / (1 - θ)`. -/
theorem hasDerivAt_deriv_log_agnosticStatPMF_theta (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) :
    HasDerivAt (fun θ' ↦ deriv (fun t' ↦ Real.log (agnosticStatPMF m θ' t')) t)
      ((((θ / (1 - θ)) + 1) ^ 2 /
          ((θ / (1 - θ)) * ((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1) ^ 2)) *
        (2 * (2 * t - (m : ℝ)) * (θ / (1 - θ)) ^ (2 * t - (m : ℝ)) * Real.log (θ / (1 - θ)) +
          (θ / (1 - θ)) ^ (2 * (2 * t - (m : ℝ))) - 1)) θ := by
  have hφ : 0 < θ / (1 - θ) := div_pos hθ.1 (sub_pos.2 hθ.2)
  let s : ℝ := 2 * t - (m : ℝ)
  let H : ℝ → ℝ := fun y ↦
    Real.log y * ((Real.exp (s * Real.log y) - 1) / (Real.exp (s * Real.log y) + 1))
  have hev :
      (fun θ' ↦ deriv (fun t' ↦ Real.log (agnosticStatPMF m θ' t')) t) =ᶠ[𝓝 θ]
        fun θ' ↦ H (θ' / (1 - θ')) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with θ' hθ'
    have hφ' : 0 < θ' / (1 - θ') := div_pos hθ'.1 (sub_pos.2 hθ'.2)
    rw [deriv_log_agnosticStatPMF_t m hθ' t]
    simp only [H, s, mul_comm _ (Real.log _), ← Real.rpow_def_of_pos hφ']
  rw [EventuallyEq.hasDerivAt_iff hev]
  refine ((hasDerivAt_phi_log_ratio s (θ / (1 - θ)) hφ).comp θ (hasDerivAt_odds hθ)).congr_deriv ?_
  dsimp only [s]; ring

/-- Exact `deriv` identity for `(d/dθ)(d/dt) log f_θ(t)` in Appendix B.3 of `arXiv:2502.04208v2`.
-/
theorem deriv_theta_deriv_t_log_agnosticStatPMF (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    deriv (fun θ' ↦ deriv (fun t' ↦ Real.log (agnosticStatPMF m θ' t')) t) θ =
      (((θ / (1 - θ)) + 1) ^ 2 /
          ((θ / (1 - θ)) * ((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1) ^ 2)) *
        (2 * (2 * t - (m : ℝ)) * (θ / (1 - θ)) ^ (2 * t - (m : ℝ)) * Real.log (θ / (1 - θ)) +
          (θ / (1 - θ)) ^ (2 * (2 * t - (m : ℝ))) - 1) :=
  (hasDerivAt_deriv_log_agnosticStatPMF_theta m hθ t).deriv

/-- Nonnegativity of the mixed partial derivative `(d/dθ)(d/dt) log f_θ(t)` for `θ ∈ (1 / 2, 1)`
and `2 * t ≥ m`. -/
theorem mixed_deriv_log_agnosticStatPMF_nonneg (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) 1)
    {t : ℝ} (ht : (m : ℝ) ≤ 2 * t) :
    0 ≤ deriv (fun θ' ↦ deriv (fun t' ↦ Real.log (agnosticStatPMF m θ' t')) t) θ := by
  have hθ01 : θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  rw [deriv_theta_deriv_t_log_agnosticStatPMF m hθ01 t]
  have h2 : 0 < 1 - θ := sub_pos.2 hθ.2
  have hφ_gt_one : 1 < θ / (1 - θ) := (one_lt_div h2).2 (by linarith [hθ.1])
  have hφ_pos : 0 < θ / (1 - θ) := zero_lt_one.trans hφ_gt_one
  have hs : 0 ≤ 2 * t - (m : ℝ) := sub_nonneg.2 ht
  have hlog : 0 ≤ Real.log (θ / (1 - θ)) := Real.log_nonneg hφ_gt_one.le
  have hr1 : 1 ≤ (θ / (1 - θ)) ^ (2 * t - (m : ℝ)) := Real.one_le_rpow hφ_gt_one.le hs
  have hr2 : 1 ≤ (θ / (1 - θ)) ^ (2 * (2 * t - (m : ℝ))) :=
    Real.one_le_rpow hφ_gt_one.le (by linarith)
  have hpref :
      0 ≤ ((θ / (1 - θ)) + 1) ^ 2 /
        ((θ / (1 - θ)) * ((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1) ^ 2) := by positivity
  have hterm1 : 0 ≤ 2 * (2 * t - (m : ℝ)) * (θ / (1 - θ)) ^ (2 * t - (m : ℝ)) *
      Real.log (θ / (1 - θ)) := by positivity
  exact mul_nonneg hpref (by linarith)

/-- Monotonicity in `t ≥ m / 2` of the log-likelihood ratio `t ↦ f_{θPlus}(t) / f_{θ₀}(t)` for
`1 / 2 ≤ θ₀ ≤ θPlus < 1`. -/
theorem monotoneOn_agnosticStatPMF_div_of_lt_one (m : ℕ) {θ₀ θPlus : ℝ}
    (hθ₀ : 1 / 2 ≤ θ₀) (hle : θ₀ ≤ θPlus) (hθPlus : θPlus < 1) :
    MonotoneOn (fun t ↦ agnosticStatPMF m θPlus t / agnosticStatPMF m θ₀ t)
      (Ici ((m : ℝ) / 2)) := by
  have hstep1 : ∀ t : ℝ, (m : ℝ) ≤ 2 * t →
      deriv (fun t' ↦ Real.log (agnosticStatPMF m θ₀ t')) t ≤
        deriv (fun t' ↦ Real.log (agnosticStatPMF m θPlus t')) t := by
    intro t ht
    let g : ℝ → ℝ := fun θ ↦ deriv (fun t' ↦ Real.log (agnosticStatPMF m θ t')) t
    have hcont : ContinuousOn g (Icc (1 / 2 : ℝ) θPlus) := by
      have hcont_open : ContinuousOn
          (fun θ : ℝ ↦ Real.log (θ / (1 - θ)) *
            (((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) - 1) /
              ((θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1)))
          (Ioo (0 : ℝ) 1) := by
        intro θ hθ
        have h2 : 0 < 1 - θ := sub_pos.2 hθ.2
        have hφ : 0 < θ / (1 - θ) := div_pos hθ.1 h2
        have hφ_cont : ContinuousAt (fun x : ℝ ↦ x / (1 - x)) θ :=
          continuousAt_id.div (continuousAt_const.sub continuousAt_id) h2.ne'
        have hpow_cont : ContinuousAt (fun x : ℝ ↦ (x / (1 - x)) ^ (2 * t - (m : ℝ))) θ :=
          hφ_cont.rpow_const (Or.inl hφ.ne')
        have hden_ne : (θ / (1 - θ)) ^ (2 * t - (m : ℝ)) + 1 ≠ 0 := by
          have : 0 < (θ / (1 - θ)) ^ (2 * t - (m : ℝ)) := Real.rpow_pos_of_pos hφ _; linarith
        exact (((Real.continuousAt_log hφ.ne').comp (f := fun x : ℝ ↦ x / (1 - x)) hφ_cont).mul
          ((hpow_cont.sub continuousAt_const).div
            (hpow_cont.add continuousAt_const) hden_ne)).continuousWithinAt
      exact (hcont_open.mono fun θ (hθ : θ ∈ Icc (1 / 2 : ℝ) θPlus) ↦
        ⟨by linarith [hθ.1], lt_of_le_of_lt hθ.2 hθPlus⟩).congr fun θ hθ ↦
          deriv_log_agnosticStatPMF_t m ⟨by linarith [hθ.1], lt_of_le_of_lt hθ.2 hθPlus⟩ t
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont ?_ ?_
      ⟨hθ₀, hle⟩ ⟨le_trans hθ₀ hle, le_rfl⟩ hle
    · rw [interior_Icc]
      exact fun θ hθ ↦ (hasDerivAt_deriv_log_agnosticStatPMF_theta m
        ⟨by linarith [hθ.1], lt_trans hθ.2 hθPlus⟩ t).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun θ hθ ↦ mixed_deriv_log_agnosticStatPMF_nonneg m ⟨hθ.1, lt_trans hθ.2 hθPlus⟩ ht
  have hθ₀01 : θ₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, lt_of_le_of_lt hle hθPlus⟩
  have hθPlus01 : θPlus ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hθPlus⟩
  let L : ℝ → ℝ := fun t ↦
    Real.log (agnosticStatPMF m θPlus t) - Real.log (agnosticStatPMF m θ₀ t)
  have hL_deriv : ∀ t : ℝ, HasDerivAt L
      (deriv (fun t' ↦ Real.log (agnosticStatPMF m θPlus t')) t -
        deriv (fun t' ↦ Real.log (agnosticStatPMF m θ₀ t')) t) t := fun t ↦ by
    have h1 := hasDerivAt_log_agnosticStatPMF_t m hθPlus01 t
    have h2 := hasDerivAt_log_agnosticStatPMF_t m hθ₀01 t
    rw [h1.deriv, h2.deriv]; exact h1.sub h2
  have hL_mono : MonotoneOn L (Ici ((m : ℝ) / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ ↦ (hL_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hL_deriv t).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro t ht; rw [(hL_deriv t).deriv]
    exact sub_nonneg.2 (hstep1 t (by linarith [show (m : ℝ) / 2 < t from ht]))
  intro t₁ ht₁ t₂ ht₂ ht12
  have hexp := Real.exp_le_exp.2 (hL_mono ht₁ ht₂ ht12)
  dsimp only [L] at hexp
  rwa [Real.exp_sub, Real.exp_sub,
    Real.exp_log (agnosticStatPMF_pos hθPlus01 t₁),
    Real.exp_log (agnosticStatPMF_pos hθ₀01 t₁),
    Real.exp_log (agnosticStatPMF_pos hθPlus01 t₂),
    Real.exp_log (agnosticStatPMF_pos hθ₀01 t₂)] at hexp

/-- Support `{k : ℝ | k ≤ n + 1 ∧ n + 1 ≤ 2 * k}` of the majority-count statistic `T_{n+1}`. -/
@[expose] def agnosticStatSupp (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ k : ℕ, k ≤ n + 1 ∧ n + 1 ≤ 2 * k ∧ t = (k : ℝ)}

lemma agnosticStatSupp_def (n : ℕ) :
    agnosticStatSupp n = {t : ℝ | ∃ k : ℕ, k ≤ n + 1 ∧ n + 1 ≤ 2 * k ∧ t = (k : ℝ)} := rfl

lemma measurableSet_agnosticStatSupp (n : ℕ) : MeasurableSet (agnosticStatSupp n) := by
  have hsub : agnosticStatSupp n ⊆ Set.range (fun k : Fin (n + 2) ↦ (k.val : ℝ)) := by
    rintro t ⟨k, hk1, _, rfl⟩; exact ⟨⟨k, Nat.lt_succ_of_le hk1⟩, rfl⟩
  exact ((Set.finite_range _).subset hsub).measurableSet

lemma agnosticStat_mem_agnosticStatSupp (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticStat n u ∈ agnosticStatSupp n :=
  ⟨agnosticMajCount n u, agnosticMajCount_le n u, two_mul_agnosticMajCount_ge n u, rfl⟩

/-- Combinatorial multiplicity `#{u : Fin (n + 1) → Bool | u 0 = true ∧ agnosticMajCount n u = k}`.
-/
@[expose] def agnosticStatCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin (n + 1) → Bool ↦ u 0 = true ∧ agnosticMajCount n u = k).card

/-- Pointwise multiplicity on `ℝ` supported on `agnosticStatSupp n`. -/
@[expose] noncomputable def agnosticStatMultiplicity (n : ℕ) (t : ℝ) : ℝ :=
  if h : ∃ k : ℕ, k ≤ n + 1 ∧ n + 1 ≤ 2 * k ∧ t = (k : ℝ) then
    (agnosticStatCount n (Classical.choose h) : ℝ)
  else
    0

lemma agnosticStatMultiplicity_natCast (n k : ℕ) (hk1 : k ≤ n + 1) (hk2 : n + 1 ≤ 2 * k) :
    agnosticStatMultiplicity n (k : ℝ) = (agnosticStatCount n k : ℝ) := by
  unfold agnosticStatMultiplicity
  split_ifs with hex
  · rw [← Nat.cast_injective (Classical.choose_spec hex).2.2]
  · exact (hex ⟨k, hk1, hk2, rfl⟩).elim

lemma measurable_agnosticStatMultiplicity (n : ℕ) :
    Measurable (agnosticStatMultiplicity n) := by
  have heq : agnosticStatMultiplicity n =
      (agnosticStatSupp n).indicator fun t : ℝ ↦
        ∑ k : Fin (n + 2), if t = (k.val : ℝ) then (agnosticStatCount n k.val : ℝ) else 0 := by
    ext t
    by_cases ht : t ∈ agnosticStatSupp n
    · rw [indicator_of_mem ht]
      rcases ht with ⟨k, hk1, hk2, rfl⟩
      rw [agnosticStatMultiplicity_natCast n k hk1 hk2,
        Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk1⟩]
      · simp
      · intro j _ hne
        exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext (Nat.cast_injective h.symm))).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [indicator_of_notMem ht]
      unfold agnosticStatMultiplicity
      split_ifs with hex
      · exact (ht hex).elim
      · rfl
  rw [heq]
  exact (Finset.measurable_sum _ fun _ _ ↦
    measurable_const.ite (measurableSet_singleton _) measurable_const).indicator
    (measurableSet_agnosticStatSupp n)

/-- Reference counting measure weighted by the combinatorial multiplicity `agnosticStatCount n k`,
which equals the pushforward of counting measure on `{u : Fin (n + 1) → Bool | u 0 = true}` along
`agnosticStat n`. -/
@[expose] noncomputable def agnosticStatMeasure (n : ℕ) : Measure ℝ :=
  Measure.count.withDensity fun t ↦ ENNReal.ofReal (agnosticStatMultiplicity n t)

/-- Sufficient-statistic density `f_θ(t) = θ^t (1 - θ)^(n + 1 - t) + (1 - θ)^t θ^(n + 1 - t)`
restricted to `agnosticStatSupp n`. -/
@[expose] noncomputable def agnosticStatDensity (n : ℕ) (θ t : ℝ) : ℝ :=
  by classical exact if t ∈ agnosticStatSupp n then agnosticStatPMF (n + 1) θ t else 0

lemma agnosticStatDensity_def (n : ℕ) (θ t : ℝ) :
    agnosticStatDensity n θ t =
      by classical exact if t ∈ agnosticStatSupp n then agnosticStatPMF (n + 1) θ t else 0 := rfl

lemma agnosticStatDensity_of_mem {n : ℕ} {t : ℝ} (ht : t ∈ agnosticStatSupp n) (θ : ℝ) :
    agnosticStatDensity n θ t = agnosticStatPMF (n + 1) θ t := by
  classical
  change (if t ∈ agnosticStatSupp n then agnosticStatPMF (n + 1) θ t else 0) = _
  exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim

lemma agnosticStatDensity_of_notMem {n : ℕ} {t : ℝ} (ht : t ∉ agnosticStatSupp n) (θ : ℝ) :
    agnosticStatDensity n θ t = 0 := by
  classical
  change (if t ∈ agnosticStatSupp n then agnosticStatPMF (n + 1) θ t else 0) = _
  exact ite_eq_right_iff.mpr fun h ↦ (ht h).elim

lemma measurable_agnosticStatDensity (n : ℕ) (θ : ℝ) :
    Measurable (agnosticStatDensity n θ) := by
  classical
  change Measurable fun t ↦ if t ∈ agnosticStatSupp n then agnosticStatPMF (n + 1) θ t else 0
  refine Measurable.ite (measurableSet_agnosticStatSupp n) ?_ measurable_const
  unfold agnosticStatPMF
  exact ((measurable_const.pow measurable_id).mul
    (measurable_const.pow (measurable_const.sub measurable_id))).add
    ((measurable_const.pow measurable_id).mul
      (measurable_const.pow (measurable_const.sub measurable_id)))

lemma agnosticStatDensity_pos {n : ℕ} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ agnosticStatSupp n) : 0 < agnosticStatDensity n θ t := by
  rw [agnosticStatDensity_of_mem ht]; exact agnosticStatPMF_pos hθ t

lemma agnosticStatDensity_nonneg {n : ℕ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 ≤ agnosticStatDensity n θ t := by
  by_cases ht : t ∈ agnosticStatSupp n
  · rw [agnosticStatDensity_of_mem ht]
    rcases ht with ⟨k, hk1, _, rfl⟩
    rw [agnosticStatPMF_natCast (n + 1) k hk1 θ]
    positivity [hθ.1, sub_nonneg.2 hθ.2]
  · rw [agnosticStatDensity_of_notMem ht]

lemma agnosticStatDensity_one_sub (n : ℕ) (θ t : ℝ) :
    agnosticStatDensity n (1 - θ) t = agnosticStatDensity n θ t := by
  by_cases ht : t ∈ agnosticStatSupp n
  · rw [agnosticStatDensity_of_mem ht, agnosticStatDensity_of_mem ht, agnosticStatPMF_one_sub]
  · rw [agnosticStatDensity_of_notMem ht, agnosticStatDensity_of_notMem ht]

lemma agnosticStatDensity_one_eq_zero_of_lt {n k : ℕ} (hk1 : k ≤ n + 1)
    (hk2 : n + 1 ≤ 2 * k) (hlt : k < n + 1) :
    agnosticStatDensity n 1 (k : ℝ) = 0 := by
  rw [agnosticStatDensity_of_mem ⟨k, hk1, hk2, rfl⟩, agnosticStatPMF_natCast (n + 1) k hk1 1]
  have hpos1 : 0 < n + 1 - k := by omega
  have hpos2 : 0 < k := by omega
  simp [zero_pow hpos1.ne', zero_pow hpos2.ne']

/-- Monotonicity of the likelihood ratio `t ↦ agnosticStatDensity n θPlus t /
agnosticStatDensity n θ₀ t` on `agnosticStatSupp n` for all `1 / 2 ≤ θ₀ ≤ θPlus ≤ 1`, including
the boundary `θPlus = 1`. -/
theorem monotoneOn_agnosticStatDensity_div (n : ℕ) {θ₀ θPlus : ℝ}
    (hθ₀ : θ₀ ∈ Icc (1 / 2 : ℝ) 1) (hθPlus : θPlus ∈ Icc (1 / 2 : ℝ) 1) (hle : θ₀ ≤ θPlus) :
    MonotoneOn (fun t ↦ agnosticStatDensity n θPlus t / agnosticStatDensity n θ₀ t)
      (agnosticStatSupp n) := by
  rcases eq_or_lt_of_le hθPlus.2 with rfl | hPlus_lt
  · have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h0_mem : θ₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ₀.1], hθ₀.2⟩
    intro t₁ ht₁ t₂ ht₂ ht12
    dsimp only
    rcases ht₁ with ⟨k₁, hk₁1, hk₁2, rfl⟩
    rcases ht₂ with ⟨k₂, hk₂1, hk₂2, rfl⟩
    by_cases heq1 : k₁ = n + 1
    · subst heq1
      have heq2 : k₂ = n + 1 := le_antisymm hk₂1 (Nat.cast_le.mp ht12)
      subst heq2; exact le_rfl
    · rw [agnosticStatDensity_one_eq_zero_of_lt hk₁1 hk₁2 (by omega), zero_div]
      exact div_nonneg (agnosticStatDensity_nonneg h1_mem _) (agnosticStatDensity_nonneg h0_mem _)
  · have hmono := monotoneOn_agnosticStatPMF_div_of_lt_one (n + 1) hθ₀.1 hle hPlus_lt
    intro t₁ ht₁ t₂ ht₂ ht12
    dsimp only
    rw [agnosticStatDensity_of_mem (t := t₁) ht₁, agnosticStatDensity_of_mem (t := t₂) ht₂,
      agnosticStatDensity_of_mem (t := t₁) ht₁, agnosticStatDensity_of_mem (t := t₂) ht₂]
    refine hmono ?_ ?_ ht12
    · rcases ht₁ with ⟨k₁, _, hk₁2, rfl⟩
      rw [mem_Ici, div_le_iff₀ zero_lt_two, mul_comm]; exact_mod_cast hk₁2
    · rcases ht₂ with ⟨k₂, _, hk₂2, rfl⟩
      rw [mem_Ici, div_le_iff₀ zero_lt_two, mul_comm]; exact_mod_cast hk₂2

lemma lintegral_agnosticStatMeasure_eq_sum (n : ℕ) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t) (hg_meas : Measurable g) :
    (∫⁻ t, ENNReal.ofReal (g t) ∂agnosticStatMeasure n) =
      ENNReal.ofReal
        (∑ u : Fin (n + 1) → Bool, if u 0 = true then g (agnosticStat n u) else 0) := by
  have hm_nonneg : ∀ t, 0 ≤ agnosticStatMultiplicity n t := fun t ↦ by
    unfold agnosticStatMultiplicity; split_ifs <;> positivity
  rw [agnosticStatMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_agnosticStatMultiplicity n).ennreal_ofReal hg_meas.ennreal_ofReal]
  dsimp only [Pi.mul_apply]
  have hcount :
      (∫⁻ t, ENNReal.ofReal (agnosticStatMultiplicity n t) * ENNReal.ofReal (g t) ∂Measure.count) =
        ∑' t : ℝ, ENNReal.ofReal (agnosticStatMultiplicity n t * g t) := by
    rw [lintegral_count]; exact tsum_congr fun t ↦ (ENNReal.ofReal_mul (hm_nonneg t)).symm
  let fEmbed : Fin (n + 2) → ℝ := fun k ↦ (k.val : ℝ)
  have hfInj : Function.Injective fEmbed := fun _ _ hab ↦ Fin.ext (Nat.cast_injective hab)
  have htsum :
      (∑' t : ℝ, ENNReal.ofReal (agnosticStatMultiplicity n t * g t)) =
        ∑ k : Fin (n + 2),
          ENNReal.ofReal (agnosticStatMultiplicity n (fEmbed k) * g (fEmbed k)) := by
    rw [tsum_eq_sum (s := Finset.univ.image fEmbed) ?_, Finset.sum_image hfInj.injOn]
    intro t ht; rw [Finset.mem_image] at ht
    have hzero : agnosticStatMultiplicity n t = 0 := by
      unfold agnosticStatMultiplicity; split_ifs with hex
      · rcases hex with ⟨k, hk1, _, rfl⟩
        exact (ht ⟨⟨k, Nat.lt_succ_of_le hk1⟩, Finset.mem_univ _, rfl⟩).elim
      · rfl
    simp [hzero]
  rw [hcount, htsum, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hm_nonneg _) (hg _)]
  congr 1
  have hpart :
      (∑ u : Fin (n + 1) → Bool, if u 0 = true then g (agnosticStat n u) else 0) =
        ∑ k : Fin (n + 2),
          ∑ u ∈ Finset.univ.filter (fun u : Fin (n + 1) → Bool ↦
            ⟨agnosticMajCount n u, Nat.lt_succ_of_le (agnosticMajCount_le n u)⟩ = k),
            if u 0 = true then g (agnosticStat n u) else 0 :=
    (Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk2 : n + 1 ≤ 2 * k.val
  · rw [agnosticStatMultiplicity_natCast n k.val (Nat.le_of_lt_succ k.isLt) hk2]
    have hrew :
        (∑ u ∈ Finset.univ.filter (fun u : Fin (n + 1) → Bool ↦
            ⟨agnosticMajCount n u, Nat.lt_succ_of_le (agnosticMajCount_le n u)⟩ = k),
          if u 0 = true then g (agnosticStat n u) else 0) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin (n + 1) → Bool ↦
            u 0 = true ∧ agnosticMajCount n u = k.val), g (fEmbed k) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext u; simp [Fin.ext_iff, and_comm]) fun u hu ↦ ?_
      rw [Finset.mem_filter] at hu; simp [agnosticStat, fEmbed, hu.2.2]
    rw [hrew, Finset.sum_const, nsmul_eq_mul, agnosticStatCount]
  · have hm : agnosticStatMultiplicity n (fEmbed k) = 0 := by
      unfold agnosticStatMultiplicity; split_ifs with hex
      · rcases hex with ⟨m, _, hm2, hm_eq⟩; have : k.val = m := Nat.cast_injective hm_eq; omega
      · rfl
    rw [hm, zero_mul]; symm
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_filter] at hu
    have hval : agnosticMajCount n u = k.val := congrArg Fin.val hu.2
    have hge := two_mul_agnosticMajCount_ge n u
    omega

lemma isProbabilityMeasure_agnosticStatDensity (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure
      ((agnosticStatMeasure n).withDensity fun t ↦ ENNReal.ofReal (agnosticStatDensity n θ t)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_agnosticStatMeasure_eq_sum n (agnosticStatDensity_nonneg hθ)
      (measurable_agnosticStatDensity n θ)]
  have hsum :
      (∑ u : Fin (n + 1) → Bool,
        if u 0 = true then agnosticStatDensity n θ (agnosticStat n u) else 0) =
        ∑ u : Fin (n + 1) → Bool, agnosticJointPMF n θ u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [agnosticStatDensity_of_mem (agnosticStat_mem_agnosticStatSupp n u), agnosticJointPMF]
    split_ifs
    · rw [agnosticStat, agnosticStatPMF_natCast (n + 1) (agnosticMajCount n u)
        (agnosticMajCount_le n u) θ]
    · rfl
  rw [hsum, sum_agnosticJointPMF_eq_one n θ, ENNReal.ofReal_one]

/-- **Monotone likelihood ratio property** of `agnosticStatDensity n` on `Δ = [1 / 2, 1)`. -/
theorem hasMLRProperty_agnosticStatDensity (n : ℕ) :
    HasMLRProperty (Ico (1 / 2 : ℝ) 1) (agnosticStatSupp n)
      (agnosticStatMeasure n) (agnosticStatDensity n) := by
  refine ⟨measurableSet_agnosticStatSupp n,
    fun θ _ ↦ measurable_agnosticStatDensity n θ,
    fun θ hθ t ht ↦ agnosticStatDensity_pos ⟨by linarith [hθ.1], hθ.2⟩ ht,
    fun θ _ t ht ↦ agnosticStatDensity_of_notMem ht θ,
    fun θ hθ ↦ isProbabilityMeasure_agnosticStatDensity n ⟨by linarith [hθ.1], hθ.2.le⟩,
    fun θ₀ hθ₀ θPlus hθPlus hle ↦
      monotoneOn_agnosticStatDensity_div n ⟨hθ₀.1, hθ₀.2.le⟩ ⟨hθPlus.1, hθPlus.2.le⟩ hle⟩

/-- Negated majority count `-T_{n+1}(u)` used as the MLR sufficient statistic under the
reversed parametrization `η = 1 - θ ∈ (0, 1 / 2]`. -/
@[expose] def agnosticNegStat (n : ℕ) (u : Fin (n + 1) → Bool) : ℝ :=
  -agnosticStat n u

lemma agnosticNegStat_def (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticNegStat n u = -agnosticStat n u := rfl

@[simp, grind =]
lemma agnosticNegStat_apply (n : ℕ) (u : Fin (n + 1) → Bool) :
    agnosticNegStat n u = -agnosticStat n u := rfl

/-- Support `{-t : t ∈ agnosticStatSupp n}` of `agnosticNegStat n`. -/
@[expose] def agnosticNegStatSupp (n : ℕ) : Set ℝ :=
  Neg.neg '' agnosticStatSupp n

/-- Pushforward reference measure of `agnosticStatMeasure n` under `t ↦ -t`. -/
@[expose] noncomputable def agnosticNegStatMeasure (n : ℕ) : Measure ℝ :=
  (agnosticStatMeasure n).map Neg.neg

lemma agnosticNegStatMeasure_def (n : ℕ) :
    agnosticNegStatMeasure n = (agnosticStatMeasure n).map Neg.neg := rfl

/-- Density `s ↦ agnosticStatDensity n (1 - η) (-s)` of `agnosticNegStat n` under `η = 1 - θ`. -/
@[expose] noncomputable def agnosticNegStatDensity (n : ℕ) (η s : ℝ) : ℝ :=
  agnosticStatDensity n (1 - η) (-s)

lemma agnosticNegStatDensity_def (n : ℕ) (η s : ℝ) :
    agnosticNegStatDensity n η s = agnosticStatDensity n (1 - η) (-s) := rfl

@[simp, grind =]
lemma agnosticNegStatDensity_apply (n : ℕ) (η s : ℝ) :
    agnosticNegStatDensity n η s = agnosticStatDensity n (1 - η) (-s) := rfl

/-- **Reversed-parameter monotone likelihood ratio property** of `agnosticNegStatDensity n` on
`Δ_rev = (0, 1 / 2]`, used for the upper-null direction `1 / 2 ≤ θPlus ≤ θ₀ ≤ θ ≤ 1`. -/
theorem hasMLRProperty_agnosticNegStatDensity (n : ℕ) :
    HasMLRProperty (Ioc (0 : ℝ) (1 / 2)) (agnosticNegStatSupp n)
      (agnosticNegStatMeasure n) (agnosticNegStatDensity n) := by
  have hmlr := hasMLRProperty_agnosticStatDensity n
  have hsupp_pre : agnosticNegStatSupp n = Neg.neg ⁻¹' agnosticStatSupp n := by
    ext x
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ by simpa using ht, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
  refine ⟨hsupp_pre ▸ hmlr.1.preimage measurable_neg,
    fun η _ ↦ (measurable_agnosticStatDensity n (1 - η)).comp measurable_neg,
    fun η hη s hs ↦ ?_, fun η _ s hs ↦ ?_, fun η hη ↦ ?_,
    fun η₀ hη₀ ηPlus hηPlus hle s₁ hs₁ s₂ hs₂ hs12 ↦ ?_⟩
  · rcases hs with ⟨t, ht, rfl⟩
    simp only [agnosticNegStatDensity, neg_neg]
    exact hmlr.2.2.1 (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩ t ht
  · apply agnosticStatDensity_of_notMem
    intro hneg; exact hs ⟨-s, hneg, neg_neg s⟩
  · refine ⟨?_⟩
    have hprob := (hmlr.2.2.2.2.1 (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩).measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, agnosticNegStatMeasure]
    change ∫⁻ x : ℝ,
        ENNReal.ofReal ((agnosticStatDensity n (1 - η) ∘ Neg.neg) x)
          ∂Measure.map Neg.neg (agnosticStatMeasure n) = 1
    rw [lintegral_map
      ((measurable_agnosticStatDensity n (1 - η)).comp measurable_neg).ennreal_ofReal
      measurable_neg]
    simpa [withDensity_apply _ MeasurableSet.univ] using hprob
  · rcases hs₁ with ⟨t₁, ht₁, rfl⟩
    rcases hs₂ with ⟨t₂, ht₂, rfl⟩
    have ht21 : t₂ ≤ t₁ := neg_le_neg_iff.1 hs12
    have hη₀01 : 1 - η₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hη₀.2], by linarith [hη₀.1]⟩
    have hηPlus01 : 1 - ηPlus ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hηPlus.2], by linarith [hηPlus.1]⟩
    have hstep := monotoneOn_agnosticStatDensity_div n
      (θ₀ := 1 - ηPlus) (θPlus := 1 - η₀)
      ⟨by linarith [hηPlus.2], by linarith [hηPlus.1]⟩
      ⟨by linarith [hη₀.2], by linarith [hη₀.1]⟩
      (by linarith) ht₂ ht₁ ht21
    have ha1 : 0 < agnosticStatDensity n (1 - η₀) t₁ := agnosticStatDensity_pos hη₀01 ht₁
    have ha2 : 0 < agnosticStatDensity n (1 - η₀) t₂ := agnosticStatDensity_pos hη₀01 ht₂
    have hb1 : 0 < agnosticStatDensity n (1 - ηPlus) t₁ := agnosticStatDensity_pos hηPlus01 ht₁
    have hb2 : 0 < agnosticStatDensity n (1 - ηPlus) t₂ := agnosticStatDensity_pos hηPlus01 ht₂
    simp only [agnosticNegStatDensity, neg_neg] at hstep ⊢
    rw [div_le_div_iff₀ hb2 hb1] at hstep
    rw [div_le_div_iff₀ ha1 ha2,
      mul_comm (agnosticStatDensity n (1 - ηPlus) t₁),
      mul_comm (agnosticStatDensity n (1 - ηPlus) t₂)]
    exact hstep

end MixedDerivativeAndMLR

end Papers.arxiv_2502_04208

end
