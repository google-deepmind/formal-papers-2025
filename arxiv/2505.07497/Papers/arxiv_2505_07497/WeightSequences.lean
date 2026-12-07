module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "Generalized upper and
   lower Legendre conjugates for weight functions", arXiv:2505.07497 (v2),
   https://arxiv.org/abs/2505.07497, DOI: https://doi.org/10.36045/j.bbms.250615. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Weight Sequences, Regularity Conditions, and Comparison Relations

Formalization of positive weight sequences, logarithmic convexity and concavity, the canonical class
$\mathcal{LC}$, moderate growth conditions, sequence comparison relations, and Gevrey sequences
from Gerhard Schindl, *Generalized upper and lower Legendre conjugates for weight functions*
(`arXiv:2505.07497v2`).

## Main declarations

* Sequence predicates and quotients: `IsPosSeq`, `seqQuot`, `IsNormalizedSeq`,
  `IsLogConvexSeq`, `IsLogConcaveSeq`, `InLC`, `inLCEquivQuot`, `HasModerateGrowthSeq`,
  `HasRootRatioLiminfGtOne`, `HasRootRatioTendstoTop`.
* Sequence relations and Gevrey examples: `SeqPreceq`, `SeqEquiv`, `SeqTriangle`,
  `exists_isNormalizedSeq_seqEquiv`, `exists_inLC_seqEquiv`, `gevreySeq`, `gevreyPowSeq`,
  `seqEquiv_gevreySeq_gevreyPowSeq`.

## Source correspondence

* `GeneralizedLegendreenvelope.tex`:
  - Section 2.2 ("On weight sequences", `preliminarysection`): `IsPosSeq`, `seqQuot`,
    `IsNormalizedSeq`, `IsLogConvexSeq`, `IsLogConcaveSeq`, `InLC`, `inLCEquivQuot`,
    `SeqPreceq`, `SeqEquiv`, `SeqTriangle`, Remark `Cinfremark`, and Gevrey sequences
    (`gevreySeq`, `gevreyPowSeq`). (Asymptotic sequence constants `seqIota`, `seqInf`,
    `seqConstSup`, `seqConstLimsup` and Section 2.5 associated functions appear in
    `AssociatedFunctions`.)
  - Section 5.3 (`supplsection`, sequence regularity predicates): `HasModerateGrowthSeq`,
    `HasRootRatioLiminfGtOne`, `HasRootRatioTendstoTop`, and power-growth monotonicity
    `InLC.pow_le_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal
open Filter Topology

namespace Papers.arxiv_2505_07497

/-! ### Positive Sequences, Quotients, and Log-Convexity (Section 2.2) -/

section BasicSequences

/-- A real sequence $M : \mathbb{N} \to \mathbb{R}$ is a positive weight sequence if $0 < M_p$ for
all $p \in \mathbb{N}$. -/
def IsPosSeq (M : ℕ → ℝ) : Prop := ∀ p : ℕ, 0 < M p

/-- Definitional unfolding of `IsPosSeq`. -/
lemma isPosSeq_def (M : ℕ → ℝ) : IsPosSeq M = (∀ p : ℕ, 0 < M p) := rfl

@[simp, grind =]
lemma isPosSeq_iff {M : ℕ → ℝ} : IsPosSeq M ↔ ∀ p : ℕ, 0 < M p := Iff.rfl

lemma IsPosSeq.pos {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) : 0 < M p := hM p
lemma IsPosSeq.ne_zero {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) : M p ≠ 0 := (hM p).ne'
lemma isPosSeq_one : IsPosSeq (1 : ℕ → ℝ) := fun _ ↦ one_pos
lemma IsPosSeq.mul {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    IsPosSeq (M * N) := fun p ↦ mul_pos (hM p) (hN p)
lemma IsPosSeq.div {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    IsPosSeq (M / N) := fun p ↦ div_pos (hM p) (hN p)
lemma IsPosSeq.inv {M : ℕ → ℝ} (hM : IsPosSeq M) :
    IsPosSeq M⁻¹ := fun p ↦ inv_pos.mpr (hM p)
lemma isPosSeq_pow {c : ℝ} (hc : 0 < c) :
    IsPosSeq (fun p : ℕ ↦ c ^ p) := fun p ↦ pow_pos hc p

/-- The quotient sequence $\mu_p = M_p / M_{p-1}$ for $p \ge 1$ and $\mu_0 = 1$. -/
noncomputable def seqQuot (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | p + 1 => M (p + 1) / M p

/-- Definitional unfolding of `seqQuot`. -/
lemma seqQuot_def (M : ℕ → ℝ) :
    seqQuot M = fun p ↦ match p with
      | 0 => 1
      | q + 1 => M (q + 1) / M q := by funext p; cases p <;> rfl

@[simp, grind =] lemma seqQuot_zero (M : ℕ → ℝ) : seqQuot M 0 = 1 := rfl
@[simp, grind =] lemma seqQuot_succ (M : ℕ → ℝ) (p : ℕ) :
    seqQuot M (p + 1) = M (p + 1) / M p := rfl

lemma seqQuot_pos {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) : 0 < seqQuot M p := by
  cases p with
  | zero => simp
  | succ q => exact div_pos (hM (q + 1)) (hM q)

lemma div_eq_prod_seqQuot {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    M p / M 0 = ∏ i ∈ Finset.Icc 1 p, seqQuot M i := by
  induction p with
  | zero => simp [div_self (hM.ne_zero 0)]
  | succ q ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos q), ← ih, seqQuot_succ]
    field_simp [hM.ne_zero q, hM.ne_zero 0]

private lemma div_eq_prod_Icc_seqQuot {M : ℕ → ℝ} (hM : IsPosSeq M) {a b : ℕ} (hab : a ≤ b) :
    M b / M a = ∏ i ∈ Finset.Icc (a + 1) b, seqQuot M i := by
  rw [← div_div_div_cancel_right₀ (hM.ne_zero 0) (M b) (M a),
    div_eq_prod_seqQuot hM b, div_eq_prod_seqQuot hM a]
  have hsub : Finset.Icc 1 a ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right hab
  have hsplit := Finset.prod_sdiff hsub (f := seqQuot M)
  have hsdiff : Finset.Icc 1 b \ Finset.Icc 1 a = Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  rw [hsdiff] at hsplit
  rw [← hsplit, mul_div_cancel_right₀ _
    (Finset.prod_ne_zero_iff.mpr fun x _ ↦ (seqQuot_pos hM x).ne')]

lemma prod_Icc_zero_seqQuot {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    M p / M 0 = ∏ i ∈ Finset.Icc 0 p, seqQuot M i := by
  rw [div_eq_prod_seqQuot hM p]
  have hset : Finset.Icc 0 p = insert 0 (Finset.Icc 1 p) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hset, Finset.prod_insert (by simp), seqQuot_zero, one_mul]

lemma prod_range_succ_seqQuot {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    M p / M 0 = ∏ i ∈ Finset.range (p + 1), seqQuot M i := by
  rw [prod_Icc_zero_seqQuot hM p]; congr 1; ext i; simp

lemma seqQuot_mul (M N : ℕ → ℝ) : seqQuot (M * N) = seqQuot M * seqQuot N := by
  funext p; cases p with
  | zero => simp
  | succ q => simp only [seqQuot_succ, Pi.mul_apply]; exact mul_div_mul_comm _ _ _ _

lemma seqQuot_div (M N : ℕ → ℝ) : seqQuot (M / N) = seqQuot M / seqQuot N := by
  funext p; cases p with
  | zero => simp
  | succ q => simp only [seqQuot_succ, Pi.div_apply]; exact div_div_div_comm _ _ _ _

/-- A sequence $M$ is normalized if $M_0 = 1$ and $1 \le M_1$. -/
def IsNormalizedSeq (M : ℕ → ℝ) : Prop := M 0 = 1 ∧ 1 ≤ M 1

/-- Definitional unfolding of `IsNormalizedSeq`. -/
lemma isNormalizedSeq_def (M : ℕ → ℝ) : IsNormalizedSeq M = (M 0 = 1 ∧ 1 ≤ M 1) := rfl

@[simp, grind =]
lemma isNormalizedSeq_iff {M : ℕ → ℝ} : IsNormalizedSeq M ↔ M 0 = 1 ∧ 1 ≤ M 1 := Iff.rfl

lemma IsNormalizedSeq.zero_eq_one {M : ℕ → ℝ} (hM : IsNormalizedSeq M) : M 0 = 1 := hM.1
lemma IsNormalizedSeq.one_le_one {M : ℕ → ℝ} (hM : IsNormalizedSeq M) : 1 ≤ M 1 := hM.2
lemma IsNormalizedSeq.mul {M N : ℕ → ℝ} (hM : IsNormalizedSeq M) (hN : IsNormalizedSeq N) :
    IsNormalizedSeq (M * N) :=
  ⟨by simp [hM.1, hN.1], by simpa using mul_le_mul hM.2 hN.2 zero_le_one (zero_le_one.trans hM.2)⟩

/-- A sequence $M$ is log-convex if $M_p^2 \le M_{p-1} M_{p+1}$ for all $p \ge 1$. -/
def IsLogConvexSeq (M : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → (M p) ^ 2 ≤ M (p - 1) * M (p + 1)

/-- Definitional unfolding of `IsLogConvexSeq`. -/
lemma isLogConvexSeq_def (M : ℕ → ℝ) :
    IsLogConvexSeq M = (∀ p : ℕ, 1 ≤ p → (M p) ^ 2 ≤ M (p - 1) * M (p + 1)) := rfl

@[simp, grind =]
lemma isLogConvexSeq_iff {M : ℕ → ℝ} :
    IsLogConvexSeq M ↔ ∀ p : ℕ, 1 ≤ p → (M p) ^ 2 ≤ M (p - 1) * M (p + 1) := Iff.rfl

lemma isLogConvexSeq_iff_succ {M : ℕ → ℝ} :
    IsLogConvexSeq M ↔ ∀ p : ℕ, (M (p + 1)) ^ 2 ≤ M p * M (p + 2) := by
  refine ⟨fun h p ↦ by simpa using h (p + 1) (Nat.succ_pos p), fun h p hp ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp) with ⟨q, rfl⟩
  simpa using h q

lemma IsLogConvexSeq.mul {M N : ℕ → ℝ} (hM : IsLogConvexSeq M) (hN : IsLogConvexSeq N) :
    IsLogConvexSeq (M * N) := by
  intro p hp
  have h1 : (M p * N p) ^ 2 = (M p) ^ 2 * (N p) ^ 2 := mul_pow _ _ 2
  have h2 : (M (p - 1) * N (p - 1)) * (M (p + 1) * N (p + 1)) =
      (M (p - 1) * M (p + 1)) * (N (p - 1) * N (p + 1)) := by ring
  simp only [Pi.mul_apply, h1, h2]
  exact mul_le_mul (hM p hp) (hN p hp) (sq_nonneg _) (le_trans (sq_nonneg _) (hM p hp))

lemma seqQuot_mono {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : seqQuot M i ≤ seqQuot M j := by
  have hstep : ∀ n : ℕ, seqQuot M (n + 1) ≤ seqQuot M (n + 2) := fun n ↦ by
    rw [seqQuot_succ, seqQuot_succ, div_le_div_iff₀ (hM n) (hM (n + 1))]
    simpa [sq, mul_comm] using hlog (n + 1) (Nat.succ_pos n)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ m ih =>
    refine (ih (Nat.le_add_right i m)).trans ?_
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : i + m ≠ 0) with ⟨n, hn⟩
    rw [← Nat.add_assoc, hn]; exact hstep n

lemma IsLogConvexSeq.sq_add_le_mul_two {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    (j k : ℕ) : (M (j + k)) ^ 2 ≤ M (2 * j) * M (2 * k) := by
  wlog hjk : j ≤ k generalizing j k
  · have := this k j (le_of_not_ge hjk); rwa [add_comm, mul_comm (M (2 * k))] at this
  have hshift : ∀ r a b : ℕ, a ≤ b → M (a + r) / M a ≤ M (b + r) / M b := fun r ↦ by
    induction r with
    | zero => intro a b _; simp [div_self (hM.ne_zero a), div_self (hM.ne_zero b)]
    | succ r ih =>
      intro a b hab
      have h1 : M (a + r + 1) / M a = (M (a + r) / M a) * seqQuot M (a + r + 1) := by
        rw [seqQuot_succ]; field_simp [hM.ne_zero a, hM.ne_zero (a + r)]
      have h2 : M (b + r + 1) / M b = (M (b + r) / M b) * seqQuot M (b + r + 1) := by
        rw [seqQuot_succ]; field_simp [hM.ne_zero b, hM.ne_zero (b + r)]
      rw [← Nat.add_assoc, h1, ← Nat.add_assoc, h2]
      exact mul_le_mul (ih a b hab) (seqQuot_mono hM hlog (by omega) (by omega))
        (seqQuot_pos hM _).le (div_pos (hM _) (hM _)).le
  have hdiv := hshift (k - j) (2 * j) (j + k) (by omega)
  rw [show 2 * j + (k - j) = j + k by omega, show j + k + (k - j) = 2 * k by omega,
    div_le_div_iff₀ (hM (2 * j)) (hM (j + k))] at hdiv
  simpa [sq, mul_comm] using hdiv

lemma IsLogConvexSeq.root_le_seqQuot {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    {p : ℕ} (hp : 1 ≤ p) : (M p / M 0) ^ ((p : ℝ)⁻¹) ≤ seqQuot M p := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hdiv_nonneg : 0 ≤ M p / M 0 := (div_pos (hM p) (hM 0)).le
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hdiv_nonneg _) (seqQuot_pos hM p).le hp_pos,
    ← Real.rpow_mul hdiv_nonneg, inv_mul_cancel₀ hp_pos.ne',
    Real.rpow_one, Real.rpow_natCast, div_eq_prod_seqQuot hM p]
  calc ∏ i ∈ Finset.Icc 1 p, seqQuot M i
      ≤ ∏ _ ∈ Finset.Icc 1 p, seqQuot M p :=
        Finset.prod_le_prod₀ (fun i _ ↦ (seqQuot_pos hM i).le)
          fun i hi ↦ seqQuot_mono hM hlog (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    _ = seqQuot M p ^ p := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

lemma IsLogConvexSeq.root_mono {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (M i / M 0) ^ ((i : ℝ)⁻¹) ≤ (M j / M 0) ^ ((j : ℝ)⁻¹) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ m ih =>
    refine (ih (Nat.le_add_right i m)).trans ?_
    set p := i + m
    have hp : 1 ≤ p := by omega
    have hdiv_nonneg : 0 ≤ M p / M 0 := (div_pos (hM p) (hM 0)).le
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have h1 : M p / M 0 ≤ seqQuot M (p + 1) ^ p := by
      have hle := (hlog.root_le_seqQuot hM hp).trans (seqQuot_mono hM hlog hp (Nat.le_succ p))
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hdiv_nonneg _) hle hp_pos.le
      rwa [← Real.rpow_mul hdiv_nonneg, inv_mul_cancel₀ hp_pos.ne',
        Real.rpow_one, Real.rpow_natCast] at hpow
    have h2 : (M p / M 0) ^ (p + 1) ≤ (M (p + 1) / M 0) ^ p := by
      rw [pow_succ (M p / M 0) p]
      have hmul2 : (M (p + 1) / M 0) ^ p = (M p / M 0) ^ p * seqQuot M (p + 1) ^ p := by
        rw [← mul_pow, seqQuot_succ]; congr 1; field_simp [hM.ne_zero 0, hM.ne_zero p]
      rw [hmul2]
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hdiv_nonneg p)
    have hprod_pos : (0 : ℝ) < (p : ℝ) * (p + 1 : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow (pow_nonneg hdiv_nonneg (p + 1)) h2 (inv_nonneg.mpr hprod_pos.le)
    rw [← Real.rpow_natCast (M p / M 0) (p + 1), ← Real.rpow_natCast (M (p + 1) / M 0) p,
      ← Real.rpow_mul hdiv_nonneg, ← Real.rpow_mul (div_pos (hM (p + 1)) (hM 0)).le] at hpow
    rwa [show ((p + 1 : ℕ) : ℝ) * ((p : ℝ) * (p + 1 : ℝ))⁻¹ = (p : ℝ)⁻¹ by push_cast; field_simp,
      show (p : ℝ) * ((p : ℝ) * (p + 1 : ℝ))⁻¹ = ((p + 1 : ℕ) : ℝ)⁻¹ by push_cast; field_simp]
      at hpow

/-- A sequence $M$ is log-concave if $M_{p-1} M_{p+1} \le M_p^2$ for all $p \ge 1$. -/
def IsLogConcaveSeq (M : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → M (p - 1) * M (p + 1) ≤ (M p) ^ 2

/-- Definitional unfolding of `IsLogConcaveSeq`. -/
lemma isLogConcaveSeq_def (M : ℕ → ℝ) :
    IsLogConcaveSeq M = (∀ p : ℕ, 1 ≤ p → M (p - 1) * M (p + 1) ≤ (M p) ^ 2) := rfl

@[simp, grind =]
lemma isLogConcaveSeq_iff {M : ℕ → ℝ} :
    IsLogConcaveSeq M ↔ ∀ p : ℕ, 1 ≤ p → M (p - 1) * M (p + 1) ≤ (M p) ^ 2 := Iff.rfl

end BasicSequences

/-! ### The Class $\mathcal{LC}$ and Moderate Growth (Section 2.2 and Section 5.1) -/

section LCAndModerateGrowth

/-- The canonical class $\mathcal{LC}$ of positive, normalized, log-convex sequences with
$(M_p)^{1/p} \to +\infty$. -/
def InLC (M : ℕ → ℝ) : Prop :=
  IsPosSeq M ∧ IsNormalizedSeq M ∧ IsLogConvexSeq M ∧
    Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop

/-- Definitional unfolding of `InLC`. -/
lemma inLC_def (M : ℕ → ℝ) :
    InLC M = (IsPosSeq M ∧ IsNormalizedSeq M ∧ IsLogConvexSeq M ∧
      Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop) := rfl

@[simp, grind =]
lemma inLC_iff {M : ℕ → ℝ} :
    InLC M ↔ IsPosSeq M ∧ IsNormalizedSeq M ∧ IsLogConvexSeq M ∧
      Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop := Iff.rfl

lemma InLC.isPosSeq {M : ℕ → ℝ} (hM : InLC M) : IsPosSeq M := hM.1
lemma InLC.isNormalizedSeq {M : ℕ → ℝ} (hM : InLC M) : IsNormalizedSeq M := hM.2.1
lemma InLC.isLogConvexSeq {M : ℕ → ℝ} (hM : InLC M) : IsLogConvexSeq M := hM.2.2.1
lemma InLC.tendsto_root {M : ℕ → ℝ} (hM : InLC M) :
    Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop := hM.2.2.2

lemma InLC.one_le_seqQuot {M : ℕ → ℝ} (hM : InLC M) (p : ℕ) : 1 ≤ seqQuot M p := by
  cases p with
  | zero => simp
  | succ q =>
    have h1 : 1 ≤ seqQuot M 1 := by
      rw [seqQuot_succ, hM.isNormalizedSeq.zero_eq_one, div_one]
      exact hM.isNormalizedSeq.one_le_one
    exact h1.trans (seqQuot_mono hM.isPosSeq hM.isLogConvexSeq (le_refl 1) (Nat.succ_pos q))

lemma InLC.one_le {M : ℕ → ℝ} (hM : InLC M) (p : ℕ) : 1 ≤ M p := by
  have hdiv := div_eq_prod_seqQuot hM.isPosSeq p
  rw [hM.isNormalizedSeq.zero_eq_one, div_one] at hdiv
  rw [hdiv]
  exact Finset.one_le_prod₀ fun i _ ↦ hM.one_le_seqQuot i

lemma InLC.monotone {M : ℕ → ℝ} (hM : InLC M) : Monotone M :=
  monotone_nat_of_le_succ fun p ↦ by
    have hq := hM.one_le_seqQuot (p + 1)
    rwa [seqQuot_succ, one_le_div (hM.isPosSeq p)] at hq

lemma InLC.mul {M N : ℕ → ℝ} (hM : InLC M) (hN : InLC N) : InLC (M * N) := by
  refine ⟨hM.isPosSeq.mul hN.isPosSeq, hM.isNormalizedSeq.mul hN.isNormalizedSeq,
    hM.isLogConvexSeq.mul hN.isLogConvexSeq, ?_⟩
  have heq : (fun p : ℕ ↦ ((M * N) p) ^ ((p : ℝ)⁻¹)) =
      fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹) * (N p) ^ ((p : ℝ)⁻¹) := by
    funext p; exact Real.mul_rpow (hM.isPosSeq p).le (hN.isPosSeq p).le
  rw [heq]
  exact hM.tendsto_root.atTop_mul_atTop₀ hN.tendsto_root

lemma InLC.pow_le_mul {M : ℕ → ℝ} (hM : InLC M) {c : ℕ} (_hc : 1 ≤ c) (p : ℕ) :
    (M p) ^ c ≤ M (c * p) := by
  have hadd : ∀ a r : ℕ, M a * M r ≤ M (a + r) := fun a r ↦ by
    induction r with
    | zero => simp [hM.isNormalizedSeq.zero_eq_one]
    | succ r ih =>
      rw [← Nat.add_assoc, show M (a + r + 1) = M (a + r) * seqQuot M (a + r + 1) by
        rw [seqQuot_succ]; field_simp [hM.isPosSeq.ne_zero (a + r)],
        show M (r + 1) = M r * seqQuot M (r + 1) by
          rw [seqQuot_succ]; field_simp [hM.isPosSeq.ne_zero r]]
      calc M a * (M r * seqQuot M (r + 1)) = (M a * M r) * seqQuot M (r + 1) := by ring
        _ ≤ M (a + r) * seqQuot M (a + r + 1) :=
            mul_le_mul ih (seqQuot_mono hM.isPosSeq hM.isLogConvexSeq (Nat.succ_pos r)
              (by omega)) (seqQuot_pos hM.isPosSeq _).le (hM.isPosSeq (a + r)).le
  have hpow : ∀ k : ℕ, (M p) ^ k ≤ M (k * p) := fun k ↦ by
    induction k with
    | zero => simp [hM.isNormalizedSeq.zero_eq_one]
    | succ k ih =>
      calc (M p) ^ (k + 1) = (M p) ^ k * M p := pow_succ (M p) k
        _ ≤ M (k * p) * M p := mul_le_mul_of_nonneg_right ih (hM.isPosSeq p).le
        _ ≤ M (k * p + p) := hadd (k * p) p
        _ = M ((k + 1) * p) := by ring_nf
  exact hpow c

private lemma tendsto_rpow_inv_atTop_of_pow_sub {f : ℕ → ℝ}
    (h : ∀ C : ℝ, 1 ≤ C → ∃ K ≥ 1, ∀ p ≥ 2 * K, C ^ (p - K) ≤ f p) :
    Tendsto (fun p : ℕ ↦ (f p) ^ ((p : ℝ)⁻¹)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨K, _, hK⟩ := h (max 1 (B ^ 2 + 1)) (le_max_left _ _)
  refine Filter.eventually_atTop.mpr ⟨2 * K, fun p hp ↦ ?_⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2 * K) hp
  have hbase : 1 ≤ max 1 (B ^ 2 + 1) := le_max_left _ _
  have hhalf : (1 / 2 : ℝ) ≤ ((p - K : ℕ) : ℝ) * (p : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp_pos]
    have : (p : ℝ) ≤ 2 * ((p - K : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ 2 * (p - K))
    linarith
  have hexp : (max 1 (B ^ 2 + 1)) ^ ((p - K : ℕ) : ℝ) ≤ f p := by
    simpa [Real.rpow_natCast] using hK p hp
  have hpow : (max 1 (B ^ 2 + 1)) ^ (1 / 2 : ℝ) ≤ (f p) ^ ((p : ℝ)⁻¹) :=
    (Real.rpow_le_rpow_of_exponent_le hbase hhalf).trans
      ((Real.rpow_mul (zero_le_one.trans hbase) _ _).symm ▸
        Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hbase) _) hexp
          (inv_nonneg.mpr hp_pos.le))
  have hB : B ≤ (max 1 (B ^ 2 + 1)) ^ (1 / 2 : ℝ) := by
    by_cases hB0 : B ≤ 0
    · exact hB0.trans (Real.rpow_nonneg (zero_le_one.trans hbase) _)
    · push Not at hB0
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (le_max_of_le_right (by linarith))
  exact hB.trans hpow

lemma inLC_prod_of_seqQuot {M : ℕ → ℝ} (hM : InLC M) (p : ℕ) :
    M p = ∏ i ∈ Finset.range (p + 1), seqQuot M i := by
  have h := prod_range_succ_seqQuot hM.isPosSeq p
  rwa [hM.isNormalizedSeq.zero_eq_one, div_one] at h

lemma inLC_of_monotone_quot {μ : ℕ → ℝ} (h0 : μ 0 = 1) (hmono : Monotone μ)
    (htop : Tendsto μ atTop atTop) :
    InLC (fun p ↦ ∏ i ∈ Finset.range (p + 1), μ i) ∧
      seqQuot (fun p ↦ ∏ i ∈ Finset.range (p + 1), μ i) = μ := by
  set M : ℕ → ℝ := fun p ↦ ∏ i ∈ Finset.range (p + 1), μ i
  have h1le : ∀ i : ℕ, 1 ≤ μ i := fun i ↦ h0 ▸ hmono (Nat.zero_le i)
  have hpos : IsPosSeq M := fun p ↦ Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (h1le i)
  have hquot : seqQuot M = μ := by
    funext p; cases p with
    | zero => simp [h0]
    | succ q =>
      rw [seqQuot_succ]; simp only [M]; rw [Finset.prod_range_succ]
      exact mul_div_cancel_left₀ _ (hpos q).ne'
  have hlog : IsLogConvexSeq M := by
    rw [isLogConvexSeq_iff_succ]; intro p
    have hle := hmono (Nat.le_succ (p + 1))
    rw [← hquot, seqQuot_succ, seqQuot_succ, div_le_div_iff₀ (hpos p) (hpos (p + 1))] at hle
    simpa [sq, mul_comm] using hle
  have hroot : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop := by
    refine tendsto_rpow_inv_atTop_of_pow_sub fun C hC1 ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htop C)
    refine ⟨max 1 N, le_max_left 1 N, fun p hp ↦ ?_⟩
    have hsub : Finset.Ico (max 1 N + 1) (p + 1) ⊆ Finset.range (p + 1) := fun i hi ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    have hsub_prod : ∏ i ∈ Finset.Ico (max 1 N + 1) (p + 1), μ i ≤ M p :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun _ _ ↦ zero_le_one.trans (h1le _)) (fun i _ _ ↦ h1le i)
    have hcard : (Finset.Ico (max 1 N + 1) (p + 1)).card = p - max 1 N := by
      rw [Nat.card_Ico]; omega
    calc C ^ (p - max 1 N)
        = ∏ _ ∈ Finset.Ico (max 1 N + 1) (p + 1), C := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ i ∈ Finset.Ico (max 1 N + 1) (p + 1), μ i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans hC1) fun i hi ↦
            hN i (le_trans (le_max_right 1 N) (by have := (Finset.mem_Ico.mp hi).1; omega))
      _ ≤ M p := hsub_prod
  have hM1 : 1 ≤ M 1 := by
    simp only [M, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, h0]
    exact h1le 1
  exact ⟨⟨hpos, ⟨by simp [M, h0], hM1⟩, hlog, hroot⟩, hquot⟩

/-- The one-to-one correspondence between $\mathcal{LC}$ and monotone divergent sequences $\mu$
with $\mu_0 = 1$, via $M_p = \prod_{i=0}^p \mu_i$ and $\mu = \mathrm{seqQuot}(M)$. -/
noncomputable def inLCEquivQuot :
    {M : ℕ → ℝ // InLC M} ≃
      {μ : ℕ → ℝ // μ 0 = 1 ∧ Monotone μ ∧ Tendsto μ atTop atTop} where
  toFun M := ⟨seqQuot M.1, seqQuot_zero M.1,
    monotone_nat_of_le_succ fun p ↦ by
      cases p with
      | zero => simpa using M.2.one_le_seqQuot 1
      | succ q =>
        exact seqQuot_mono M.2.isPosSeq M.2.isLogConvexSeq (Nat.succ_pos q) (Nat.le_succ _),
    by
      rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp M.2.tendsto_root B)
      refine Filter.eventually_atTop.mpr ⟨max 1 N, fun p hp ↦ ?_⟩
      have h := hN p (le_trans (le_max_right 1 N) hp)
      have hdiv : (M.1 p / M.1 0) ^ ((p : ℝ)⁻¹) = (M.1 p) ^ ((p : ℝ)⁻¹) := by
        rw [M.2.isNormalizedSeq.zero_eq_one, div_one]
      rw [← hdiv] at h
      exact h.trans
        (M.2.isLogConvexSeq.root_le_seqQuot M.2.isPosSeq (le_trans (le_max_left 1 N) hp))⟩
  invFun μ := ⟨fun p ↦ ∏ i ∈ Finset.range (p + 1), μ.1 i,
    (inLC_of_monotone_quot μ.2.1 μ.2.2.1 μ.2.2.2).1⟩
  left_inv M := by ext p; exact (inLC_prod_of_seqQuot M.2 p).symm
  right_inv μ := Subtype.ext (inLC_of_monotone_quot μ.2.1 μ.2.2.1 μ.2.2.2).2

/-- Moderate growth `(mg)` / `(M.2)`:
$\exists C \ge 1, \forall p, q,\ M_{p+q} \le C^{p+q} M_p M_q$. -/
def HasModerateGrowthSeq (M : ℕ → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ p q : ℕ, M (p + q) ≤ C ^ (p + q) * M p * M q

/-- Definitional unfolding of `HasModerateGrowthSeq`. -/
lemma hasModerateGrowthSeq_def (M : ℕ → ℝ) :
    HasModerateGrowthSeq M =
      (∃ C ≥ (1 : ℝ), ∀ p q : ℕ, M (p + q) ≤ C ^ (p + q) * M p * M q) := rfl

@[simp, grind =]
lemma hasModerateGrowthSeq_iff {M : ℕ → ℝ} :
    HasModerateGrowthSeq M ↔
      ∃ C ≥ (1 : ℝ), ∀ p q : ℕ, M (p + q) ≤ C ^ (p + q) * M p * M q := Iff.rfl

theorem hasModerateGrowthSeq_iff_seqQuot_bdd {M : ℕ → ℝ} (hM : InLC M) :
    HasModerateGrowthSeq M ↔ ∃ A ≥ (1 : ℝ), ∀ p : ℕ, seqQuot M (2 * p) / seqQuot M p ≤ A := by
  constructor
  · rintro ⟨C, hC1, hmg⟩
    refine ⟨C ^ 4, one_le_pow₀ hC1, fun p ↦ ?_⟩
    cases p with
    | zero => simp only [Nat.mul_zero, seqQuot_zero, div_one]; exact one_le_pow₀ hC1
    | succ k =>
      set q := k + 1
      have h1 : seqQuot M (2 * q) ^ (2 * q) ≤ M (4 * q) / M (2 * q) := by
        rw [div_eq_prod_Icc_seqQuot hM.isPosSeq (by omega : 2 * q ≤ 4 * q)]
        have hcard : (Finset.Icc (2 * q + 1) (4 * q)).card = 2 * q := by simp; omega
        calc seqQuot M (2 * q) ^ (2 * q)
            = ∏ _ ∈ Finset.Icc (2 * q + 1) (4 * q), seqQuot M (2 * q) := by
              rw [Finset.prod_const, hcard]
          _ ≤ ∏ i ∈ Finset.Icc (2 * q + 1) (4 * q), seqQuot M i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (seqQuot_pos hM.isPosSeq _).le) fun i hi ↦
                seqQuot_mono hM.isPosSeq hM.isLogConvexSeq (by omega)
                  (by have := (Finset.mem_Icc.mp hi).1; omega)
      have h2 : M (4 * q) / M (2 * q) ≤ C ^ (4 * q) * M (2 * q) := by
        have h := hmg (2 * q) (2 * q)
        rw [show 2 * q + 2 * q = 4 * q by ring] at h
        rw [div_le_iff₀ (hM.isPosSeq (2 * q))]; simpa [mul_assoc] using h
      have h3 : M (2 * q) ≤ C ^ (2 * q) * (M q) ^ 2 := by
        simpa [two_mul, sq, mul_assoc] using hmg q q
      have h4 : M q ≤ seqQuot M q ^ q := by
        have hdiv := div_eq_prod_seqQuot hM.isPosSeq q
        rw [hM.isNormalizedSeq.zero_eq_one, div_one] at hdiv
        have hcard : (Finset.Icc 1 q).card = q := by simp
        calc M q = ∏ i ∈ Finset.Icc 1 q, seqQuot M i := hdiv
          _ ≤ ∏ _ ∈ Finset.Icc 1 q, seqQuot M q :=
              Finset.prod_le_prod₀ (fun i _ ↦ (seqQuot_pos hM.isPosSeq i).le) fun i hi ↦
                seqQuot_mono hM.isPosSeq hM.isLogConvexSeq (Finset.mem_Icc.mp hi).1
                  (Finset.mem_Icc.mp hi).2
          _ = seqQuot M q ^ q := by rw [Finset.prod_const, hcard]
      have h5 : seqQuot M (2 * q) ^ (2 * q) ≤ (C ^ 3 * seqQuot M q) ^ (2 * q) := by
        have hC6 : C ^ (4 * q) * (C ^ (2 * q) * (seqQuot M q ^ q) ^ 2) =
            (C ^ 3 * seqQuot M q) ^ (2 * q) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show q * 2 = 2 * q by ring, ← mul_assoc, ← pow_add,
            show 4 * q + 2 * q = 3 * (2 * q) by ring]
        have _ := (hM.isPosSeq q).le
        calc seqQuot M (2 * q) ^ (2 * q)
            ≤ M (4 * q) / M (2 * q) := h1
          _ ≤ C ^ (4 * q) * M (2 * q) := h2
          _ ≤ C ^ (4 * q) * (C ^ (2 * q) * (M q) ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (pow_nonneg (zero_le_one.trans hC1) _)
          _ ≤ C ^ (4 * q) * (C ^ (2 * q) * (seqQuot M q ^ q) ^ 2) := by gcongr
          _ = (C ^ 3 * seqQuot M q) ^ (2 * q) := hC6
      have hroot := le_of_pow_le_pow_left₀ (by omega)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hC1) 3) (seqQuot_pos hM.isPosSeq q).le) h5
      rw [div_le_iff₀ (seqQuot_pos hM.isPosSeq q)]
      exact hroot.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (by norm_num))
        (seqQuot_pos hM.isPosSeq q).le)
  · rintro ⟨A, hA1, hbdd⟩
    refine ⟨A, hA1, fun p q ↦ ?_⟩
    have hdouble : ∀ n : ℕ, M (2 * n) ≤ A ^ (2 * n) * (M n) ^ 2 := fun n ↦ by
      induction n with
      | zero => simp [hM.isNormalizedSeq.zero_eq_one]
      | succ m ih =>
        have hstep1 : M (2 * (m + 1)) =
            M (2 * m) * seqQuot M (2 * m + 1) * seqQuot M (2 * m + 2) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by ring, seqQuot_succ, seqQuot_succ]
          field_simp [hM.isPosSeq.ne_zero (2 * m), hM.isPosSeq.ne_zero (2 * m + 1)]
        have hle1 := seqQuot_mono hM.isPosSeq hM.isLogConvexSeq (by omega)
          (by omega : 2 * m + 1 ≤ 2 * m + 2)
        have hle2 : seqQuot M (2 * m + 2) ≤ A * seqQuot M (m + 1) := by
          rw [← div_le_iff₀ (seqQuot_pos hM.isPosSeq (m + 1))]
          simpa [Nat.mul_add] using hbdd (m + 1)
        have hstep2 : M (m + 1) = M m * seqQuot M (m + 1) := by
          rw [seqQuot_succ]; field_simp [hM.isPosSeq.ne_zero m]
        have hpos1 := (seqQuot_pos hM.isPosSeq (2 * m + 2)).le
        have hpos2 := mul_nonneg (zero_le_one.trans hA1) (seqQuot_pos hM.isPosSeq (m + 1)).le
        calc M (2 * (m + 1))
            = M (2 * m) * (seqQuot M (2 * m + 1) * seqQuot M (2 * m + 2)) := by rw [hstep1]; ring
          _ ≤ (A ^ (2 * m) * (M m) ^ 2) * (seqQuot M (2 * m + 2) * seqQuot M (2 * m + 2)) :=
              mul_le_mul ih (mul_le_mul_of_nonneg_right hle1 hpos1)
                (mul_nonneg (seqQuot_pos hM.isPosSeq _).le hpos1)
                (mul_nonneg (pow_nonneg (zero_le_one.trans hA1) _) (sq_nonneg _))
          _ ≤ (A ^ (2 * m) * (M m) ^ 2) * ((A * seqQuot M (m + 1)) * (A * seqQuot M (m + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hle2 hle2 hpos1 hpos2)
                (mul_nonneg (pow_nonneg (zero_le_one.trans hA1) _) (sq_nonneg _))
          _ = (A ^ (2 * m) * A ^ 2) * (M m * seqQuot M (m + 1)) ^ 2 := by ring
          _ = A ^ (2 * (m + 1)) * (M (m + 1)) ^ 2 := by
              rw [← pow_add, ← hstep2, show 2 * m + 2 = 2 * (m + 1) by ring]
    have hsq_le : (M (p + q)) ^ 2 ≤ (A ^ (p + q) * M p * M q) ^ 2 := by
      calc (M (p + q)) ^ 2
          ≤ M (2 * p) * M (2 * q) := hM.isLogConvexSeq.sq_add_le_mul_two hM.isPosSeq p q
        _ ≤ (A ^ (2 * p) * (M p) ^ 2) * (A ^ (2 * q) * (M q) ^ 2) :=
            mul_le_mul (hdouble p) (hdouble q) (hM.isPosSeq (2 * q)).le
              (mul_nonneg (pow_nonneg (zero_le_one.trans hA1) _) (sq_nonneg _))
        _ = (A ^ (p + q) * M p * M q) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul]
            calc A ^ (2 * p) * M p ^ 2 * (A ^ (2 * q) * M q ^ 2)
                = (A ^ (2 * p) * A ^ (2 * q)) * M p ^ 2 * M q ^ 2 := by ring
              _ = A ^ (2 * p + 2 * q) * M p ^ 2 * M q ^ 2 := by rw [← pow_add]
              _ = A ^ ((p + q) * 2) * M p ^ 2 * M q ^ 2 := by
                  rw [show 2 * p + 2 * q = (p + q) * 2 by ring]
    exact le_of_pow_le_pow_left₀ (by norm_num)
      (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hA1) _) (hM.isPosSeq p).le)
        (hM.isPosSeq q).le) hsq_le

theorem hasModerateGrowthSeq_iff_iSup_seqQuot_lt_top {M : ℕ → ℝ} (hM : InLC M) :
    HasModerateGrowthSeq M ↔
      ⨆ p : ℕ, ENNReal.ofReal (seqQuot M (2 * p) / seqQuot M p) < ⊤ := by
  rw [hasModerateGrowthSeq_iff_seqQuot_bdd hM]
  refine ⟨fun ⟨A, _, hA⟩ ↦
    lt_of_le_of_lt (iSup_le fun p ↦ ENNReal.ofReal_le_ofReal (hA p)) ENNReal.ofReal_lt_top,
    fun hlt ↦ ?_⟩
  let B := (⨆ p : ℕ, ENNReal.ofReal (seqQuot M (2 * p) / seqQuot M p)).toReal
  refine ⟨max 1 B, le_max_left 1 B, fun p ↦ ?_⟩
  have hle := ENNReal.toReal_mono hlt.ne
    (le_iSup (fun q ↦ ENNReal.ofReal (seqQuot M (2 * q) / seqQuot M q)) p)
  rw [ENNReal.toReal_ofReal (div_nonneg (seqQuot_pos hM.isPosSeq _).le
    (seqQuot_pos hM.isPosSeq _).le)] at hle
  exact hle.trans (le_max_right 1 B)

theorem exists_pow_mul_le_of_hasModerateGrowthSeq {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hmg : HasModerateGrowthSeq M) :
    ∃ C ≥ (1 : ℝ), ∀ Q : ℕ, 1 ≤ Q → ∀ p : ℕ, M (Q * p) ≤ C ^ (2 * p * Q ^ 2) * (M p) ^ Q := by
  obtain ⟨C, hC1, hC⟩ := hmg
  refine ⟨C, hC1, fun Q hQ p ↦ ?_⟩
  have hiter : ∀ k : ℕ, 1 ≤ k → M (k * p) ≤ C ^ (p * (k * (k + 1) / 2)) * (M p) ^ k := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp only [zero_add, one_mul, pow_one]
        exact le_mul_of_one_le_left (hM p).le (one_le_pow₀ hC1)
      · have hstep := hC (m * p) p
        rw [show m * p + p = (m + 1) * p by ring] at hstep
        have hm2 : 2 ∣ m * (m + 1) := by
          rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨r * (r + r + 1), by ring⟩
          · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
        have hm2' : 2 ∣ (m + 1) * (m + 2) := by
          rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [hr]; exact ⟨r * (m + 2), by ring⟩
          · rw [show m + 2 = 2 * (r + 1) by omega]; exact ⟨(m + 1) * (r + 1), by ring⟩
        have hexp : (m + 1) * p + p * (m * (m + 1) / 2) = p * ((m + 1) * (m + 2) / 2) := by
          zify [hm2, hm2']; nlinarith [Nat.div_mul_cancel hm2, Nat.div_mul_cancel hm2']
        have _ := pow_nonneg (zero_le_one.trans hC1) ((m + 1) * p)
        have _ := (hM p).le
        have ihm := ih (Nat.pos_of_ne_zero hm0)
        calc M ((m + 1) * p) ≤ C ^ ((m + 1) * p) * M (m * p) * M p := hstep
          _ ≤ C ^ ((m + 1) * p) * (C ^ (p * (m * (m + 1) / 2)) * (M p) ^ m) * M p := by gcongr
          _ = (C ^ ((m + 1) * p) * C ^ (p * (m * (m + 1) / 2))) * ((M p) ^ m * M p) := by ring
          _ = C ^ (p * ((m + 1) * (m + 2) / 2)) * (M p) ^ (m + 1) := by
              rw [← pow_add, ← pow_succ, hexp]
  refine (hiter Q hQ).trans ?_
  have hexp_le : p * (Q * (Q + 1) / 2) ≤ 2 * p * Q ^ 2 := by
    have h1 : Q * (Q + 1) / 2 ≤ 2 * Q ^ 2 := Nat.div_le_of_le_mul (by nlinarith)
    calc p * (Q * (Q + 1) / 2) ≤ p * (2 * Q ^ 2) := Nat.mul_le_mul_left p h1
      _ = 2 * p * Q ^ 2 := by ring
  have _ := pow_nonneg (hM p).le Q
  gcongr

/-- Root-ratio condition Eq. `(liminfom1)` from Section 5.1:
$\exists Q \ge 2,\ \liminf_{p \to \infty} M_{Qp}^{1/(Qp)} / M_p^{1/p} > 1$. -/
def HasRootRatioLiminfGtOne (M : ℕ → ℝ) : Prop :=
  ∃ Q : ℕ, 2 ≤ Q ∧
    1 < Filter.liminf
      (fun p : ℕ ↦ ENNReal.ofReal ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹)))
      atTop

/-- Definitional unfolding of `HasRootRatioLiminfGtOne`. -/
lemma hasRootRatioLiminfGtOne_def (M : ℕ → ℝ) :
    HasRootRatioLiminfGtOne M =
      (∃ Q : ℕ, 2 ≤ Q ∧
        1 < Filter.liminf
          (fun p : ℕ ↦ ENNReal.ofReal ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹)))
          atTop) := rfl

@[simp, grind =]
lemma hasRootRatioLiminfGtOne_iff {M : ℕ → ℝ} :
    HasRootRatioLiminfGtOne M ↔
      ∃ Q : ℕ, 2 ≤ Q ∧
        1 < Filter.liminf
          (fun p : ℕ ↦ ENNReal.ofReal ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹)))
          atTop := Iff.rfl

/-- Root-ratio divergence condition Eq. `(om1om6preservelemmaequ)` from Section 5.1:
$\exists Q \ge 2,\ \lim_{p \to \infty} M_{Qp}^{1/(Qp)} / M_p^{1/p} = +\infty$. -/
def HasRootRatioTendstoTop (M : ℕ → ℝ) : Prop :=
  ∃ Q : ℕ, 2 ≤ Q ∧
    Tendsto
      (fun p : ℕ ↦ (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹))
      atTop atTop

/-- Definitional unfolding of `HasRootRatioTendstoTop`. -/
lemma hasRootRatioTendstoTop_def (M : ℕ → ℝ) :
    HasRootRatioTendstoTop M =
      (∃ Q : ℕ, 2 ≤ Q ∧
        Tendsto
          (fun p : ℕ ↦ (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹))
          atTop atTop) := rfl

@[simp, grind =]
lemma hasRootRatioTendstoTop_iff {M : ℕ → ℝ} :
    HasRootRatioTendstoTop M ↔
      ∃ Q : ℕ, 2 ≤ Q ∧
        Tendsto
          (fun p : ℕ ↦ (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹))
          atTop atTop := Iff.rfl

end LCAndModerateGrowth

/-! ### Sequence Relations, Remark 2.1, and Gevrey Sequences (Section 2.2) -/

section SequenceRelations

/-- The sequence preorder $\mathbf{M} \preceq \mathbf{N}$ defined by
$\sup_{p \ge 1} (M_p / N_p)^{1/p} < +\infty$. -/
noncomputable def SeqPreceq (M N : ℕ → ℝ) : Prop :=
  ⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p / N p) ^ ((p.1 : ℝ)⁻¹)) < ⊤

/-- Definitional unfolding of `SeqPreceq`. -/
lemma seqPreceq_def (M N : ℕ → ℝ) :
    SeqPreceq M N =
      (⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p / N p) ^ ((p.1 : ℝ)⁻¹)) < ⊤) := rfl

@[simp, grind =]
lemma seqPreceq_iff {M N : ℕ → ℝ} :
    SeqPreceq M N ↔
      ⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p / N p) ^ ((p.1 : ℝ)⁻¹)) < ⊤ := Iff.rfl

theorem seqPreceq_iff_exists {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    SeqPreceq M N ↔ ∃ C ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ C ^ (p + 1) * N p := by
  constructor
  · intro hlt
    let B := (⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p / N p) ^ ((p.1 : ℝ)⁻¹))).toReal
    let C := max 1 (max (M 0 / N 0) B)
    refine ⟨C, le_max_left 1 _, fun p ↦ ?_⟩
    cases p with
    | zero =>
      simp only [zero_add, pow_one]
      exact (div_le_iff₀ (hN 0)).mp ((le_max_left _ B).trans (le_max_right 1 _))
    | succ q =>
      set n := q + 1
      have hle := ENNReal.toReal_mono hlt.ne (le_iSup
        (fun p : {p : ℕ // 1 ≤ p} ↦ ENNReal.ofReal ((M p / N p) ^ ((p.1 : ℝ)⁻¹)))
        ⟨n, Nat.succ_pos q⟩)
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (div_pos (hM n) (hN n)).le _)] at hle
      have hC : (M n / N n) ^ ((n : ℝ)⁻¹) ≤ C :=
        hle.trans ((le_max_right _ B).trans (le_max_right 1 _))
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.succ_pos q
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (hM n) (hN n)).le _) hC hn_pos.le
      rw [← Real.rpow_mul (div_pos (hM n) (hN n)).le, inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one, Real.rpow_natCast, div_le_iff₀ (hN n)] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_max_left 1 _) (Nat.le_succ n)) (hN n).le)
  · rintro ⟨C, hC1, hle⟩
    refine lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal (C ^ (2 : ℝ)))
      fun ⟨p, hp⟩ ↦ ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_lt_top
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have h1 : M p / N p ≤ C ^ (2 * p) :=
      ((div_le_iff₀ (hN p)).mpr (hle p)).trans (pow_le_pow_right₀ hC1 (by omega))
    calc (M p / N p) ^ ((p : ℝ)⁻¹)
        ≤ (C ^ (2 * p)) ^ ((p : ℝ)⁻¹) :=
          Real.rpow_le_rpow (div_pos (hM p) (hN p)).le h1 (inv_nonneg.mpr hp_pos.le)
      _ = (C ^ ((2 * p : ℕ) : ℝ)) ^ ((p : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ = C ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (zero_le_one.trans hC1),
            show ((2 * p : ℕ) : ℝ) * (p : ℝ)⁻¹ = 2 by push_cast; field_simp]

lemma SeqPreceq.refl (M : ℕ → ℝ) : SeqPreceq M M := by
  refine lt_of_le_of_lt (iSup_le fun p ↦ ?_) ENNReal.one_lt_top
  by_cases hp0 : M p.1 = 0
  · have hne : ((p.1 : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.pos_iff_ne_zero.mp p.2))
    rw [hp0, zero_div, Real.zero_rpow hne]; simp
  · simp [div_self hp0]

lemma SeqPreceq.trans {M N K : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) (hK : IsPosSeq K)
    (hMN : SeqPreceq M N) (hNK : SeqPreceq N K) : SeqPreceq M K := by
  rw [seqPreceq_iff_exists hM hK]
  obtain ⟨C₁, hC₁, h1⟩ := (seqPreceq_iff_exists hM hN).mp hMN
  obtain ⟨C₂, hC₂, h2⟩ := (seqPreceq_iff_exists hN hK).mp hNK
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, fun p ↦ ?_⟩
  calc M p ≤ C₁ ^ (p + 1) * N p := h1 p
    _ ≤ C₁ ^ (p + 1) * (C₂ ^ (p + 1) * K p) :=
        mul_le_mul_of_nonneg_left (h2 p) (pow_nonneg (zero_le_one.trans hC₁) _)
    _ = (C₁ * C₂) ^ (p + 1) * K p := by rw [mul_pow]; ring

/-- Sequence equivalence $\mathbf{M} \approx \mathbf{N}$ defined by
$\mathbf{M} \preceq \mathbf{N}$ and $\mathbf{N} \preceq \mathbf{M}$. -/
def SeqEquiv (M N : ℕ → ℝ) : Prop := SeqPreceq M N ∧ SeqPreceq N M

/-- Definitional unfolding of `SeqEquiv`. -/
lemma seqEquiv_def (M N : ℕ → ℝ) : SeqEquiv M N = (SeqPreceq M N ∧ SeqPreceq N M) := rfl

@[simp, grind =]
lemma seqEquiv_iff {M N : ℕ → ℝ} : SeqEquiv M N ↔ SeqPreceq M N ∧ SeqPreceq N M := Iff.rfl

lemma SeqEquiv.refl (M : ℕ → ℝ) : SeqEquiv M M := ⟨SeqPreceq.refl M, SeqPreceq.refl M⟩
lemma SeqEquiv.symm {M N : ℕ → ℝ} (h : SeqEquiv M N) : SeqEquiv N M := ⟨h.2, h.1⟩
lemma SeqEquiv.trans {M N K : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) (hK : IsPosSeq K)
    (hMN : SeqEquiv M N) (hNK : SeqEquiv N K) : SeqEquiv M K :=
  ⟨hMN.1.trans hM hN hK hNK.1, hNK.2.trans hK hN hM hMN.2⟩

theorem seqEquiv_iff_exists {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    SeqEquiv M N ↔
      ∃ C ≥ (1 : ℝ), ∀ p : ℕ, N p / C ^ (p + 1) ≤ M p ∧ M p ≤ C ^ (p + 1) * N p := by
  rw [seqEquiv_iff, seqPreceq_iff_exists hM hN, seqPreceq_iff_exists hN hM]
  constructor
  · rintro ⟨⟨C₁, hC₁, h1⟩, ⟨C₂, hC₂, h2⟩⟩
    have hC12 : 1 ≤ max C₁ C₂ := le_max_of_le_left hC₁
    refine ⟨max C₁ C₂, hC12, fun p ↦ ⟨?_, ?_⟩⟩
    · rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hC12) _), mul_comm]
      exact (h2 p).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans hC₂) (le_max_right C₁ C₂) _) (hM p).le)
    · exact (h1 p).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans hC₁) (le_max_left C₁ C₂) _) (hN p).le)
  · rintro ⟨C, hC1, h⟩
    exact ⟨⟨C, hC1, fun p ↦ (h p).2⟩, ⟨C, hC1, fun p ↦ by
      have hp := (div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hC1) _)).mp (h p).1
      simpa [mul_comm] using hp⟩⟩

theorem seqEquiv_iff_inf_sup {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    SeqEquiv M N ↔
      0 < ⨅ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p / N p) ^ ((p.1 : ℝ)⁻¹)) ∧
        ⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p / N p) ^ ((p.1 : ℝ)⁻¹)) < ⊤ := by
  rw [seqEquiv_iff, seqPreceq_iff, seqPreceq_iff, and_comm]
  have h_inv : ∀ p : {p : ℕ // 1 ≤ p},
      (ENNReal.ofReal ((N p / M p) ^ ((p.1 : ℝ)⁻¹)))⁻¹ =
        ENNReal.ofReal ((M p / N p) ^ ((p.1 : ℝ)⁻¹)) := fun p ↦ by
    have hpos : 0 < (N p / M p) ^ ((p.1 : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos (div_pos (hN p.1) (hM p.1)) _
    rw [← ENNReal.ofReal_inv_of_pos hpos, ← Real.inv_rpow (div_pos (hN p.1) (hM p.1)).le, inv_div]
  have hinf_eq :
      (⨅ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((M p / N p) ^ ((p.1 : ℝ)⁻¹))) =
        (⨆ p : {p : ℕ // 1 ≤ p}, ENNReal.ofReal ((N p / M p) ^ ((p.1 : ℝ)⁻¹)))⁻¹ := by
    rw [ENNReal.inv_iSup]; congr 1; funext p; exact (h_inv p).symm
  rw [hinf_eq, ENNReal.inv_pos, lt_top_iff_ne_top]

/-- The strict sequence relation $\mathbf{M} \vartriangleleft \mathbf{N}$ defined by
$\lim_{p \to \infty} (M_p / N_p)^{1/p} = 0$. -/
def SeqTriangle (M N : ℕ → ℝ) : Prop :=
  Tendsto (fun p : ℕ ↦ (M p / N p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 0)

/-- Definitional unfolding of `SeqTriangle`. -/
lemma seqTriangle_def (M N : ℕ → ℝ) :
    SeqTriangle M N = Tendsto (fun p : ℕ ↦ (M p / N p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 0) := rfl

@[simp, grind =]
lemma seqTriangle_iff {M N : ℕ → ℝ} :
    SeqTriangle M N ↔ Tendsto (fun p : ℕ ↦ (M p / N p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 0) := Iff.rfl

theorem seqTriangle_iff_forall {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    SeqTriangle M N ↔ ∀ h : ℝ, 0 < h → ∃ C ≥ (1 : ℝ), ∀ p : ℕ, M p ≤ C * h ^ p * N p := by
  constructor
  · intro ht h hh
    obtain ⟨P₀, hP₀⟩ := Metric.tendsto_atTop.mp ht h hh
    set P := max 1 P₀
    let C := max 1 ((Finset.range P).sup' ⟨0, Finset.mem_range.mpr (le_max_left 1 P₀)⟩
      (fun p ↦ M p / (h ^ p * N p)))
    refine ⟨C, le_max_left 1 _, fun p ↦ ?_⟩
    by_cases hp : p < P
    · have hle := (Finset.le_sup' (fun q ↦ M q / (h ^ q * N q)) (Finset.mem_range.mpr hp)).trans
        (le_max_right 1 _)
      rw [div_le_iff₀ (mul_pos (pow_pos hh p) (hN p))] at hle
      simpa [mul_assoc] using hle
    · have hPp : P ≤ p := Nat.le_of_not_lt hp
      have hdist := hP₀ p (le_trans (le_max_right 1 P₀) hPp)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (Real.rpow_nonneg (div_pos (hM p) (hN p)).le _)] at hdist
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (le_max_left 1 P₀).trans hPp
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (hM p) (hN p)).le _)
        hdist.le hp_pos.le
      rw [← Real.rpow_mul (div_pos (hM p) (hN p)).le, inv_mul_cancel₀ hp_pos.ne',
        Real.rpow_one, Real.rpow_natCast, div_le_iff₀ (hN p)] at hpow
      calc M p ≤ h ^ p * N p := hpow
        _ ≤ C * (h ^ p * N p) :=
            le_mul_of_one_le_left (mul_nonneg (pow_nonneg hh.le p) (hN p).le) (le_max_left 1 _)
        _ = C * h ^ p * N p := by ring
  · intro hall
    rw [seqTriangle_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨C, hC1, hC⟩ := hall (ε / 3) (by linarith)
    obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) C)
    refine ⟨max 1 P₀, fun p hp ↦ ?_⟩
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast le_trans (le_max_left 1 P₀) hp
    have hCp : C ≤ (2 : ℝ) ^ (p : ℝ) := by
      simpa [Real.rpow_natCast] using hP₀ p (le_trans (le_max_right 1 P₀) hp)
    have hCrpow : C ^ ((p : ℝ)⁻¹) ≤ 2 := by
      calc C ^ ((p : ℝ)⁻¹) ≤ ((2 : ℝ) ^ (p : ℝ)) ^ ((p : ℝ)⁻¹) :=
            Real.rpow_le_rpow (zero_le_one.trans hC1) hCp (inv_nonneg.mpr hp_pos.le)
        _ = 2 := by rw [← Real.rpow_mul zero_le_two, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    have hrpow_le : (M p / N p) ^ ((p : ℝ)⁻¹) ≤ 2 * (ε / 3) := by
      calc (M p / N p) ^ ((p : ℝ)⁻¹)
          ≤ (C * (ε / 3) ^ p) ^ ((p : ℝ)⁻¹) :=
            Real.rpow_le_rpow (div_pos (hM p) (hN p)).le ((div_le_iff₀ (hN p)).mpr (hC p))
              (inv_nonneg.mpr hp_pos.le)
        _ = C ^ ((p : ℝ)⁻¹) * (ε / 3) := by
            rw [Real.mul_rpow (zero_le_one.trans hC1) (pow_nonneg (by positivity) p),
              ← Real.rpow_natCast (ε / 3) p, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
        _ ≤ 2 * (ε / 3) := mul_le_mul_of_nonneg_right hCrpow (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (div_pos (hM p) (hN p)).le _)]
    linarith

lemma SeqTriangle.seqPreceq {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (h : SeqTriangle M N) : SeqPreceq M N := by
  rw [seqPreceq_iff_exists hM hN]
  obtain ⟨C, hC1, hC⟩ := (seqTriangle_iff_forall hM hN).mp h 1 one_pos
  refine ⟨C, hC1, fun p ↦ ?_⟩
  have hp := hC p; simp only [one_pow, mul_one] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC1 (Nat.succ_ne_zero p)) (hN p).le)

lemma not_seqTriangle_self {M : ℕ → ℝ} (hM : IsPosSeq M) : ¬ SeqTriangle M M := by
  intro h
  have h1 : ∀ᶠ p : ℕ in atTop, (M p / M p) ^ ((p : ℝ)⁻¹) = 1 :=
    Filter.eventually_atTop.mpr ⟨1, fun p _ ↦ by simp [div_self (hM.ne_zero p)]⟩
  have h01 : (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp ((Filter.tendsto_congr' h1).mp h)
  norm_num at h01

lemma SeqTriangle.asymm {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hMN : SeqTriangle M N) : ¬ SeqTriangle N M := by
  intro hNM
  obtain ⟨C₁, _, h1⟩ := (seqTriangle_iff_forall hM hN).mp hMN (1 / 2) (by norm_num)
  obtain ⟨C₂, _, h2⟩ := (seqTriangle_iff_forall hN hM).mp hNM (1 / 2) (by norm_num)
  have hpow : ∀ p : ℕ, (1 : ℝ) ≤ (C₁ * C₂) * (1 / 4 : ℝ) ^ p := fun p ↦ by
    have hle : M p ≤ (C₁ * C₂) * (1 / 4 : ℝ) ^ p * M p := by
      calc M p ≤ C₁ * (1 / 2 : ℝ) ^ p * N p := h1 p
        _ ≤ C₁ * (1 / 2 : ℝ) ^ p * (C₂ * (1 / 2 : ℝ) ^ p * M p) :=
            mul_le_mul_of_nonneg_left (h2 p) (by positivity)
        _ = (C₁ * C₂) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ p * M p := by rw [mul_pow]; ring
        _ = (C₁ * C₂) * (1 / 4 : ℝ) ^ p * M p := by norm_num
    exact le_of_mul_le_mul_right (by simpa [one_mul] using hle) (hM p)
  have ht : Tendsto (fun p : ℕ ↦ (C₁ * C₂) * (1 / 4 : ℝ) ^ p) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (C₁ * C₂)
  obtain ⟨p, hp⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  linarith [hpow p]

/-- Remark `Cinfremark` (part 1): scaling $M$ by $1 / M_0$ produces an equivalent sequence
normalized to take value $1$ at $0$. -/
lemma seqEquiv_div_zero {M : ℕ → ℝ} (hM : IsPosSeq M) : SeqEquiv M (fun p ↦ M p / M 0) := by
  rw [seqEquiv_iff_exists hM (fun p ↦ div_pos (hM p) (hM 0))]
  have hC1 : 1 ≤ max (M 0) (M 0)⁻¹ := le_max_iff.mpr <|
    Or.symm ((le_total (M 0) 1).imp (fun h ↦ (one_le_inv₀ (hM 0)).mpr h) id)
  refine ⟨max (M 0) (M 0)⁻¹, hC1, fun p ↦ ?_⟩
  set C := max (M 0) (M 0)⁻¹
  constructor
  · rw [div_div, div_le_iff₀ (mul_pos (hM 0) (pow_pos (lt_of_lt_of_le zero_lt_one hC1) _))]
    have hinv_le : (M 0)⁻¹ ≤ C ^ (p + 1) :=
      (le_max_right (M 0) (M 0)⁻¹).trans (le_self_pow₀ hC1 (Nat.succ_ne_zero p))
    have h1 : 1 ≤ M 0 * C ^ (p + 1) := by
      have := mul_le_mul_of_nonneg_left hinv_le (hM 0).le
      rwa [mul_inv_cancel₀ (hM.ne_zero 0)] at this
    exact le_mul_of_one_le_right (hM p).le h1
  · have hM0_le : M 0 ≤ C ^ (p + 1) :=
      (le_max_left (M 0) (M 0)⁻¹).trans (le_self_pow₀ hC1 (Nat.succ_ne_zero p))
    calc M p = M 0 * (M p / M 0) := by field_simp [hM.ne_zero 0]
      _ ≤ C ^ (p + 1) * (M p / M 0) := mul_le_mul_of_nonneg_right hM0_le (div_pos (hM p) (hM 0)).le

private lemma seqEquiv_scale_normalized {M : ℕ → ℝ} (hM : IsPosSeq M) :
    let C := max 1 (M 0 / M 1)
    let N : ℕ → ℝ := fun p ↦ C ^ p * (M p / M 0)
    IsPosSeq N ∧ IsNormalizedSeq N ∧ SeqEquiv M N := by
  intro C N
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hNpos : IsPosSeq N := fun p ↦ mul_pos (pow_pos hCpos p) (div_pos (hM p) (hM 0))
  have hNnorm : IsNormalizedSeq N := by
    refine ⟨by simp [N, div_self (hM.ne_zero 0)], ?_⟩
    simp only [N, pow_one]
    have hle : M 0 / M 1 ≤ C := le_max_right 1 _
    rw [div_le_iff₀ (hM 1)] at hle
    rwa [mul_div_assoc', one_le_div (hM 0)]
  refine ⟨hNpos, hNnorm, (seqEquiv_div_zero hM).trans hM (fun p ↦ div_pos (hM p) (hM 0)) hNpos ?_⟩
  rw [seqEquiv_iff_exists (fun p ↦ div_pos (hM p) (hM 0)) hNpos]
  refine ⟨C, hC1, fun p ↦ ?_⟩
  constructor
  · rw [div_le_iff₀ (pow_pos hCpos (p + 1))]
    calc C ^ p * (M p / M 0) ≤ C ^ (p + 1) * (M p / M 0) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (Nat.le_succ p))
            (div_pos (hM p) (hM 0)).le
      _ = M p / M 0 * C ^ (p + 1) := by ring
  · have hmul : 1 ≤ C ^ (p + 1) * C ^ p :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC1) (one_le_pow₀ hC1)
    simpa [N, mul_assoc] using le_mul_of_one_le_left (div_pos (hM p) (hM 0)).le hmul

/-- Remark `Cinfremark` (part 2): every positive sequence is equivalent to a normalized positive
sequence. -/
theorem exists_isNormalizedSeq_seqEquiv {M : ℕ → ℝ} (hM : IsPosSeq M) :
    ∃ N : ℕ → ℝ, IsPosSeq N ∧ IsNormalizedSeq N ∧ SeqEquiv M N :=
  ⟨_, seqEquiv_scale_normalized hM⟩

/-- Remark `Cinfremark` (part 3): any positive log-convex sequence with $(M_p)^{1/p} \to +\infty$
is equivalent to a sequence in $\mathcal{LC}$. -/
theorem exists_inLC_seqEquiv {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    (htop : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop) :
    ∃ N : ℕ → ℝ, InLC N ∧ SeqEquiv M N := by
  let C := max 1 (M 0 / M 1)
  let N : ℕ → ℝ := fun p ↦ C ^ p * (M p / M 0)
  obtain ⟨hNpos, hNnorm, hNeq⟩ := seqEquiv_scale_normalized hM
  have hNlog : IsLogConvexSeq N := by
    have hpowlog : IsLogConvexSeq (fun p ↦ C ^ p) := fun p hp ↦ by
      rw [← pow_add, show (p - 1) + (p + 1) = 2 * p by omega, ← pow_mul, mul_comm 2 p]
    have hdivlog : IsLogConvexSeq (fun p ↦ M p / M 0) := fun p hp ↦ by
      rw [div_pow, show (M (p - 1) / M 0) * (M (p + 1) / M 0) =
        (M (p - 1) * M (p + 1)) / (M 0) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (hlog p hp) (sq_nonneg _)
    exact hpowlog.mul hdivlog
  have hNtop : Tendsto (fun p : ℕ ↦ (N p) ^ ((p : ℝ)⁻¹)) atTop atTop := by
    have hM0_tend : Tendsto (fun p : ℕ ↦ (M 0) ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := M 0)).rpow
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl (hM.ne_zero 0))
    have hroot_div : Tendsto (fun p : ℕ ↦ (M p / M 0) ^ ((p : ℝ)⁻¹)) atTop atTop := by
      have heq : (fun p : ℕ ↦ (M p / M 0) ^ ((p : ℝ)⁻¹)) =
          fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹) * ((M 0) ^ ((p : ℝ)⁻¹))⁻¹ := by
        funext p; rw [Real.div_rpow (hM p).le (hM 0).le, div_eq_mul_inv]
      rw [heq]
      exact htop.atTop_mul_pos (by norm_num : (0 : ℝ) < 1⁻¹) (hM0_tend.inv₀ one_ne_zero)
    refine Filter.tendsto_atTop_mono (fun p ↦ ?_) hroot_div
    by_cases hp0 : p = 0
    · subst hp0; simp [N, div_self (hM.ne_zero 0)]
    · have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
      exact Real.rpow_le_rpow (div_pos (hM p) (hM 0)).le
        (le_mul_of_one_le_left (div_pos (hM p) (hM 0)).le (one_le_pow₀ (le_max_left 1 _)))
        (inv_nonneg.mpr hp_pos.le)
  exact ⟨N, ⟨hNpos, hNnorm, hNlog, hNtop⟩, hNeq⟩

/-- The Gevrey sequence $\mathbf{G}^s = (p!^s)_{p \in \mathbb{N}}$. -/
noncomputable def gevreySeq (s : ℝ) (p : ℕ) : ℝ := (p.factorial : ℝ) ^ s

/-- Definitional unfolding of `gevreySeq`. -/
lemma gevreySeq_def (s : ℝ) (p : ℕ) : gevreySeq s p = (p.factorial : ℝ) ^ s := rfl

@[simp, grind =]
lemma gevreySeq_apply (s : ℝ) (p : ℕ) : gevreySeq s p = (p.factorial : ℝ) ^ s := rfl

/-- The Stirling-equivalent Gevrey sequence
$\overline{\mathbf{G}}^s = (p^{ps})_{p \in \mathbb{N}}$. -/
noncomputable def gevreyPowSeq (s : ℝ) (p : ℕ) : ℝ := ((p : ℝ) ^ p) ^ s

/-- Definitional unfolding of `gevreyPowSeq`. -/
lemma gevreyPowSeq_def (s : ℝ) (p : ℕ) : gevreyPowSeq s p = ((p : ℝ) ^ p) ^ s := rfl

@[simp, grind =]
lemma gevreyPowSeq_apply (s : ℝ) (p : ℕ) : gevreyPowSeq s p = ((p : ℝ) ^ p) ^ s := rfl

lemma isPosSeq_gevreySeq (s : ℝ) : IsPosSeq (gevreySeq s) :=
  fun p ↦ Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos p) s

lemma isPosSeq_gevreyPowSeq (s : ℝ) : IsPosSeq (gevreyPowSeq s) := fun p ↦ by
  cases p with
  | zero => simp
  | succ q => exact Real.rpow_pos_of_pos (pow_pos (by positivity) _) s

lemma seqQuot_gevreySeq (s : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    seqQuot (gevreySeq s) p = (p : ℝ) ^ s := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp) with ⟨q, rfl⟩
  rw [seqQuot_succ, gevreySeq_apply, gevreySeq_apply, Nat.factorial_succ, Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]
  exact mul_div_cancel_right₀ _
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos q) s).ne'

lemma inLC_gevreySeq {s : ℝ} (hs : 0 < s) : InLC (gevreySeq s) := by
  refine ⟨isPosSeq_gevreySeq s, ⟨by simp, by simp⟩, ?_, ?_⟩
  · rw [isLogConvexSeq_iff_succ]; intro p; simp only [gevreySeq_apply]
    have hfac : ((p + 1).factorial : ℝ) ^ 2 ≤ (p.factorial : ℝ) * ((p + 2).factorial : ℝ) := by
      exact_mod_cast (by
        rw [sq, Nat.factorial_succ (p + 1), Nat.factorial_succ p]
        nlinarith [Nat.factorial_pos p] :
        ((p + 1).factorial) ^ 2 ≤ p.factorial * (p + 2).factorial)
    have hpow := Real.rpow_le_rpow (by positivity) hfac hs.le
    rwa [← Real.rpow_natCast ((p + 1).factorial : ℝ) 2, ← Real.rpow_mul (by positivity),
      mul_comm ((2 : ℕ) : ℝ) s, Real.rpow_mul (by positivity), Real.rpow_natCast,
      Real.mul_rpow (by positivity) (by positivity)] at hpow
  · have heq : (fun p : ℕ ↦ (gevreySeq s p) ^ ((p : ℝ)⁻¹)) =
        fun p : ℕ ↦ ((p.factorial : ℝ) ^ ((p : ℝ)⁻¹)) ^ s := by
      funext p; rw [gevreySeq_apply, ← Real.rpow_mul (by positivity), mul_comm s _,
        Real.rpow_mul (by positivity)]
    rw [heq]
    refine (tendsto_rpow_atTop hs).comp (tendsto_rpow_inv_atTop_of_pow_sub fun C hC1 ↦ ?_)
    obtain ⟨K, hK⟩ := exists_nat_gt C
    have hK1 : 1 ≤ K := by exact_mod_cast (hC1.trans_lt hK).le
    refine ⟨K, hK1, fun p hp ↦ ?_⟩
    have hkn : ∀ n : ℕ, K ^ n ≤ (K + n).factorial := fun n ↦ by
      induction n with
      | zero => simp [Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero K)]
      | succ m ih =>
        rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (K + m + 1)]
        exact mul_le_mul ih (by omega) (Nat.zero_le _) (Nat.zero_le _)
    have hnat : K ^ (p - K) ≤ p.factorial := by
      have hpK : K + (p - K) = p := by omega
      simpa [hpK] using hkn (p - K)
    exact (pow_le_pow_left₀ (zero_le_one.trans hC1) hK.le _).trans (by exact_mod_cast hnat)

theorem seqEquiv_gevreySeq_gevreyPowSeq {s : ℝ} (hs : 0 < s) :
    SeqEquiv (gevreySeq s) (gevreyPowSeq s) := by
  rw [seqEquiv_iff_exists (isPosSeq_gevreySeq s) (isPosSeq_gevreyPowSeq s)]
  refine ⟨Real.exp s, Real.one_le_exp hs.le, fun p ↦ ?_⟩
  have h1 : (p.factorial : ℝ) ≤ (p : ℝ) ^ p := by exact_mod_cast Nat.factorial_le_pow p
  have h2 : (p : ℝ) ^ p ≤ Real.exp p * (p.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (p : ℝ)) (Nat.cast_nonneg p) p
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos p)] at h
    simpa [mul_comm] using h
  have h2s : gevreyPowSeq s p ≤ (Real.exp s) ^ (p + 1) * gevreySeq s p := by
    have hexp_s :
        (Real.exp p * (p.factorial : ℝ)) ^ s = (Real.exp s) ^ p * (p.factorial : ℝ) ^ s := by
      rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul, ← Real.exp_nat_mul]
    have hpow := Real.rpow_le_rpow (by positivity) h2 hs.le
    rw [hexp_s] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Real.one_le_exp hs.le) (Nat.le_succ p))
      (isPosSeq_gevreySeq s p).le)
  refine ⟨(div_le_iff₀ (pow_pos (Real.exp_pos s) (p + 1))).mpr (h2s.trans (by rw [mul_comm])),
    (Real.rpow_le_rpow (by positivity) h1 hs.le).trans (le_mul_of_one_le_left
      (isPosSeq_gevreyPowSeq s p).le (one_le_pow₀ (Real.one_le_exp hs.le)))⟩

lemma gevreySeq_div_gevreySeq (s₁ s₂ : ℝ) :
    gevreySeq s₁ / gevreySeq s₂ = gevreySeq (s₁ - s₂) := by
  funext p; simp only [Pi.div_apply, gevreySeq_apply]
  rw [← Real.rpow_sub (by exact_mod_cast Nat.factorial_pos p)]

lemma inLC_gevreySeq_div {s₁ s₂ : ℝ} (h : s₁ < s₂) : InLC (gevreySeq s₂ / gevreySeq s₁) := by
  rw [gevreySeq_div_gevreySeq]; exact inLC_gevreySeq (sub_pos.mpr h)

lemma isLogConcaveSeq_gevreySeq_div {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    IsLogConcaveSeq (gevreySeq s₁ / gevreySeq s₂) := by
  rw [gevreySeq_div_gevreySeq]
  intro p hp
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp) with ⟨q, rfl⟩
  simp only [Nat.succ_sub_one, gevreySeq_apply]
  have h1 : ((q + 1).factorial : ℝ) ^ (2 : ℝ) ≤ (q.factorial : ℝ) * ((q + 2).factorial : ℝ) := by
    rw [Real.rpow_two]
    exact_mod_cast (by
      rw [sq, Nat.factorial_succ (q + 1), Nat.factorial_succ q]
      nlinarith [Nat.factorial_pos q] :
      ((q + 1).factorial) ^ 2 ≤ q.factorial * (q + 2).factorial)
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (sub_nonpos.mpr hs)
  rwa [← Real.rpow_mul (by positivity), mul_comm (2 : ℝ) (s₁ - s₂), Real.rpow_mul (by positivity),
    Real.rpow_two, Real.mul_rpow (by positivity) (by positivity)] at hpow

lemma not_isLogConvexSeq_gevreySeq_div {s₁ s₂ : ℝ} (hs : s₁ < s₂) :
    ¬ IsLogConvexSeq (gevreySeq s₁ / gevreySeq s₂) := by
  rw [gevreySeq_div_gevreySeq]
  intro hlog
  have h1 := hlog 1 (le_refl 1)
  simp only [Nat.sub_self, gevreySeq_apply, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
    one_mul, Nat.factorial_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at h1
  linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hs)]

end SequenceRelations

end Papers.arxiv_2505_07497
