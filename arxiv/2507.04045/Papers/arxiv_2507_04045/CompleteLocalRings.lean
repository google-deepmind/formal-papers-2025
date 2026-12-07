module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adya Musson-Leymarie, "Computing in
   complete local equicharacteristic Noetherian rings via topological rewriting on commutative
   formal power series", arXiv:2507.04045v1, https://arxiv.org/abs/2507.04045, DOI:
   https://doi.org/10.1007/s11786-025-00618-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LocalRing.CohenStructure
public import Papers.arxiv_2507_04045.PowerSeriesOrder
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.MetricSpace.Completion

public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-!
# Complete Local Noetherian Rings and Formal Power Series

This module formalizes Section 1.1 and the commutative-algebra results of Section 1.2 of Adya
Musson-Leymarie, *Computing in complete local equicharacteristic Noetherian rings via topological
rewriting on commutative formal power series* (arXiv:2507.04045v1), covering:

1. The $I$-adic order `adicOrder`, ultrametric `adicDist`, and `adicMetricSpace` on a Noetherian
   ring that is a domain or local ring (`prop:adic-topology-metric`), and equivalence with
   `Ideal.adicTopology`;
2. The metric completion `UniformSpace.Completion` of `(K, adicMetricSpace)`
   (`def:adic-completion`), equality of the completion metric topology with the $\hat{I}$-adic
   topology, and `IsAdicComplete` of the completion;
3. Equivalence between metric completeness under `adicMetricSpace (maximalIdeal K)` and
   `IsAdicComplete (maximalIdeal K) K` (`def:complete-local-ring`);
4. Equicharacteristic local ring bridges (`isEquicharacteristic_iff_exists_field_ringHom`,
   `isEquicharacteristic_iff_exists_isField_subring`, `def:equicharacteristic`) and Zariski
   closedness of ideals under both `adicMetricSpace` (`prop:local-ring-is-zariski`) and
   `fpsMetricSpace`;
5. Identification of `MvPowerSeries σ K` with the `I(x)`-adic completion of `MvPolynomial σ K`;
6. Non-finite-generation of `MvPowerSeries σ K` over `K` (`prop:Kxx-not-finitely-generated`);
7. The metric-complete Cohen structure theorem (`thm:cohen-structure`), the Artin–Tate lemma
   (`lem:Artin-Tate`), non-finite-generation of positive-dimensional complete local
   equicharacteristic Noetherian rings (`prop:comp-loc-equi-noeth-ring-not-finitely-generated`),
   and a concrete witness.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2507_04045

universe u

open Filter
open scoped Topology

public section

private lemma exists_two_pow_inv_lt (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, ((2 : ℝ) ^ k)⁻¹ < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact ⟨k, by rwa [inv_pow] at hk⟩

private lemma enat_le_iff_forall_nat {a b : ℕ∞} :
    a ≤ b ↔ ∀ k : ℕ, (k : ℕ∞) ≤ a → (k : ℕ∞) ≤ b := by
  cases a with
  | top =>
    cases b with
    | top => simp
    | coe n =>
      simp only [top_le_iff, ENat.natCast_ne_top, false_iff, not_forall, not_le]
      exact ⟨n + 1, le_top, by exact_mod_cast Nat.lt_succ_self n⟩
  | coe m =>
    exact ⟨fun h k hk ↦ hk.trans h, fun h ↦ h m le_rfl⟩

private lemma tendsto_finset_sum_seq {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) (f : ι → ℕ → β) (g : ι → β)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (g i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. The $I$-adic ultrametric (`prop:adic-topology-metric`) -/

/-- The $I$-adic order of an element `x : K` with respect to an ideal `I : Ideal K`, defined as
the supremum in `ℕ∞` of `{k : ℕ | x ∈ I ^ k}` (taking `⊤` when `x ∈ I ^ k` for all `k`). -/
noncomputable def adicOrder {K : Type*} [CommRing K] (I : Ideal K) (x : K) : ℕ∞ := by
  classical
  exact if h : ∃ k : ℕ, x ∉ I ^ k then ((Nat.find h - 1 : ℕ) : ℕ∞) else ⊤

/-- `adicOrder I x = ⊤` if and only if `x ∈ I ^ k` for every `k : ℕ`. -/
theorem adicOrder_eq_top_iff {K : Type*} [CommRing K] (I : Ideal K) (x : K) :
    adicOrder I x = ⊤ ↔ ∀ k : ℕ, x ∈ I ^ k := by
  classical
  unfold adicOrder
  split_ifs with h
  · constructor
    · intro heq
      exact absurd heq (ENat.natCast_ne_top _)
    · intro hall
      rcases h with ⟨k, hk⟩
      exact absurd (hall k) hk
  · push Not at h
    exact iff_of_true rfl h

/-- `adicOrder I x = ⊤` if and only if `x ∈ ⨅ k : ℕ, I ^ k`. -/
theorem adicOrder_eq_top_iff_mem_iInf {K : Type*} [CommRing K] (I : Ideal K) (x : K) :
    adicOrder I x = ⊤ ↔ x ∈ ⨅ k : ℕ, I ^ k := by
  rw [adicOrder_eq_top_iff, Ideal.mem_iInf]

/-- `(k : ℕ∞) ≤ adicOrder I x` if and only if `x ∈ I ^ k`. -/
theorem le_adicOrder_iff {K : Type*} [CommRing K] (I : Ideal K) (x : K) (k : ℕ) :
    (k : ℕ∞) ≤ adicOrder I x ↔ x ∈ I ^ k := by
  classical
  unfold adicOrder
  split_ifs with h
  · have hpos : 0 < Nat.find h := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      have hspec : x ∉ I ^ 0 := h0 ▸ Nat.find_spec h
      rw [pow_zero, Ideal.one_eq_top] at hspec
      exact hspec Submodule.mem_top
    rw [Nat.cast_le]
    constructor
    · intro hk
      have hlt : k < Nat.find h := by omega
      by_contra hnot
      exact Nat.find_min h hlt hnot
    · intro hx
      by_contra hnot
      have hle : Nat.find h ≤ k := by omega
      exact Nat.find_spec h (Ideal.pow_le_pow_right hle hx)
  · push Not at h
    exact iff_of_true le_top (h k)

/-- `(k : ℕ∞) < adicOrder I x` if and only if `x ∈ I ^ (k + 1)`. -/
theorem lt_adicOrder_iff {K : Type*} [CommRing K] (I : Ideal K) (x : K) (k : ℕ) :
    (k : ℕ∞) < adicOrder I x ↔ x ∈ I ^ (k + 1) := by
  have hsucc : (k : ℕ∞) < adicOrder I x ↔ ((k + 1 : ℕ) : ℕ∞) ≤ adicOrder I x := by
    cases adicOrder I x with
    | top => simp
    | coe n => norm_cast
  rw [hsucc, le_adicOrder_iff]

/-- The $I$-adic order of `0` is `⊤`. -/
@[simp]
theorem adicOrder_zero {K : Type*} [CommRing K] (I : Ideal K) :
    adicOrder I (0 : K) = ⊤ :=
  (adicOrder_eq_top_iff I 0).mpr fun _ ↦ zero_mem _

/-- Negation preserves the $I$-adic order. -/
@[simp]
theorem adicOrder_neg {K : Type*} [CommRing K] (I : Ideal K) (x : K) :
    adicOrder I (-x) = adicOrder I x := by
  apply le_antisymm
  · rw [enat_le_iff_forall_nat]
    intro k hk
    rw [le_adicOrder_iff] at hk ⊢
    exact (Ideal.neg_mem_iff _).mp hk
  · rw [enat_le_iff_forall_nat]
    intro k hk
    rw [le_adicOrder_iff] at hk ⊢
    exact neg_mem hk

/-- Ultrametric inequality for `adicOrder`:
`min (adicOrder I x) (adicOrder I y) ≤ adicOrder I (x + y)`. -/
theorem min_adicOrder_le_add {K : Type*} [CommRing K] (I : Ideal K) (x y : K) :
    min (adicOrder I x) (adicOrder I y) ≤ adicOrder I (x + y) := by
  rw [enat_le_iff_forall_nat]
  intro k hk
  rw [le_min_iff, le_adicOrder_iff, le_adicOrder_iff] at hk
  rw [le_adicOrder_iff]
  exact add_mem hk.1 hk.2

/-- Multiplying on the left does not decrease the $I$-adic order. -/
theorem adicOrder_le_mul_left {K : Type*} [CommRing K] (I : Ideal K) (c x : K) :
    adicOrder I x ≤ adicOrder I (c * x) := by
  rw [enat_le_iff_forall_nat]
  intro k hk
  rw [le_adicOrder_iff] at hk ⊢
  exact Ideal.mul_mem_left (I ^ k) c hk

/-- The $I$-adic distance $d_I(a, b) = 2^{-\mathrm{adicOrder}_I(a - b)}$ (with
$2^{-\infty} = 0$). -/
noncomputable def adicDist {K : Type*} [CommRing K] (I : Ideal K) (a b : K) : ℝ :=
  @ite ℝ (adicOrder I (a - b) = ⊤) (Classical.propDecidable _) 0
    ((2 : ℝ) ^ (adicOrder I (a - b)).toNat)⁻¹

/-- Definitional formula for `adicDist`. -/
theorem adicDist_def {K : Type*} [CommRing K] (I : Ideal K) (a b : K) :
    adicDist I a b =
      @ite ℝ (adicOrder I (a - b) = ⊤) (Classical.propDecidable _) 0
        ((2 : ℝ) ^ (adicOrder I (a - b)).toNat)⁻¹ := by
  rfl

/-- `adicDist I a a = 0`. -/
@[simp]
theorem adicDist_self {K : Type*} [CommRing K] (I : Ideal K) (a : K) :
    adicDist I a a = 0 := by
  rw [adicDist_def]
  exact @ite_eq_left_iff ℝ (adicOrder I (a - a) = ⊤) (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ absurd (by rw [sub_self, adicOrder_zero]) h

/-- Evaluation of `adicDist` when `adicOrder I (a - b) ≠ ⊤`. -/
theorem adicDist_of_ne_top {K : Type*} [CommRing K] {I : Ideal K} {a b : K}
    (h : adicOrder I (a - b) ≠ ⊤) :
    adicDist I a b = ((2 : ℝ) ^ (adicOrder I (a - b)).toNat)⁻¹ := by
  rw [adicDist_def]
  exact @ite_eq_right_iff ℝ (adicOrder I (a - b) = ⊤) (Classical.propDecidable _) _ _ |>.mpr
    fun heq ↦ absurd heq h

/-- `adicDist` is nonnegative. -/
theorem adicDist_nonneg {K : Type*} [CommRing K] (I : Ideal K) (a b : K) :
    0 ≤ adicDist I a b := by
  by_cases h : adicOrder I (a - b) = ⊤
  · rw [adicDist_def]
    rw [@ite_eq_left_iff ℝ (adicOrder I (a - b) = ⊤) (Classical.propDecidable _) _ _ |>.mpr
      fun h' ↦ absurd h h']
  · rw [adicDist_of_ne_top h]
    positivity

/-- `adicDist` is symmetric. -/
theorem adicDist_comm {K : Type*} [CommRing K] (I : Ideal K) (a b : K) :
    adicDist I a b = adicDist I b a := by
  have hord : adicOrder I (a - b) = adicOrder I (b - a) := by
    rw [← adicOrder_neg I (b - a), neg_sub]
  by_cases h : adicOrder I (a - b) = ⊤
  · have h' : adicOrder I (b - a) = ⊤ := hord.symm.trans h
    rw [adicDist_def, adicDist_def]
    rw [@ite_eq_left_iff ℝ (adicOrder I (a - b) = ⊤) (Classical.propDecidable _) _ _ |>.mpr
      fun ht ↦ absurd h ht]
    rw [@ite_eq_left_iff ℝ (adicOrder I (b - a) = ⊤) (Classical.propDecidable _) _ _ |>.mpr
      fun ht ↦ absurd h' ht]
  · have h' : adicOrder I (b - a) ≠ ⊤ := fun ht ↦ h (hord.trans ht)
    rw [adicDist_of_ne_top h, adicDist_of_ne_top h', hord]

/-- `adicDist I a b = adicDist I (a - b) 0`. -/
theorem adicDist_sub_zero {K : Type*} [CommRing K] (I : Ideal K) (a b : K) :
    adicDist I a b = adicDist I (a - b) 0 := by
  rw [adicDist_def, adicDist_def, sub_zero]

/-- `adicDist I a b = 0` if and only if `adicOrder I (a - b) = ⊤`. -/
theorem adicDist_eq_zero_iff_adicOrder_eq_top {K : Type*} [CommRing K] {I : Ideal K}
    {a b : K} : adicDist I a b = 0 ↔ adicOrder I (a - b) = ⊤ := by
  by_cases h : adicOrder I (a - b) = ⊤
  · rw [adicDist_def]
    have h0 := @ite_eq_left_iff ℝ (adicOrder I (a - b) = ⊤) (Classical.propDecidable _) 0
      ((2 : ℝ) ^ (adicOrder I (a - b)).toNat)⁻¹ |>.mpr fun ht ↦ absurd h ht
    exact iff_of_true h0 h
  · rw [adicDist_of_ne_top h]
    exact ⟨fun h0 ↦ absurd h0 (ne_of_gt (by positivity)), fun ht ↦ absurd ht h⟩

/-- `adicDist I a b < (2 ^ k)⁻¹` if and only if `a - b ∈ I ^ (k + 1)`. -/
theorem adicDist_lt_pow_inv_iff {K : Type*} [CommRing K] {I : Ideal K} {a b : K} {k : ℕ} :
    adicDist I a b < ((2 : ℝ) ^ k)⁻¹ ↔ a - b ∈ I ^ (k + 1) := by
  rw [← lt_adicOrder_iff]
  by_cases h : adicOrder I (a - b) = ⊤
  · have h0 : adicDist I a b = 0 := adicDist_eq_zero_iff_adicOrder_eq_top.mpr h
    rw [h0, h]
    exact iff_of_true (by positivity) (WithTop.coe_lt_top k)
  · rw [adicDist_of_ne_top h]
    have hcoe : ((adicOrder I (a - b)).toNat : ℕ∞) = adicOrder I (a - b) :=
      ENat.natCast_toNat h
    rw [inv_lt_inv₀ (by positivity) (by positivity),
      pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2), ← Nat.cast_lt (α := ℕ∞), hcoe]

/-- `adicDist I a b ≤ (2 ^ k)⁻¹` if and only if `a - b ∈ I ^ k`. -/
theorem adicDist_le_pow_inv_iff {K : Type*} [CommRing K] {I : Ideal K} {a b : K} {k : ℕ} :
    adicDist I a b ≤ ((2 : ℝ) ^ k)⁻¹ ↔ a - b ∈ I ^ k := by
  rw [← le_adicOrder_iff]
  by_cases h : adicOrder I (a - b) = ⊤
  · have h0 : adicDist I a b = 0 := adicDist_eq_zero_iff_adicOrder_eq_top.mpr h
    rw [h0, h]
    exact iff_of_true (by positivity) le_top
  · rw [adicDist_of_ne_top h]
    have hcoe : ((adicOrder I (a - b)).toNat : ℕ∞) = adicOrder I (a - b) :=
      ENat.natCast_toNat h
    rw [inv_le_inv₀ (by positivity) (by positivity),
      pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2), ← Nat.cast_le (α := ℕ∞), hcoe]

/-- `adicDist` satisfies the strong (ultrametric) triangle inequality. -/
theorem adicDist_triangle_ultrametric {K : Type*} [CommRing K] (I : Ideal K) (a b c : K) :
    adicDist I a c ≤ max (adicDist I a b) (adicDist I b c) := by
  by_cases hac : adicOrder I (a - c) = ⊤
  · rw [adicDist_eq_zero_iff_adicOrder_eq_top.mpr hac]
    exact le_max_of_le_left (adicDist_nonneg I a b)
  by_cases hab : adicOrder I (a - b) = ⊤
  · have hbc : adicOrder I (b - c) ≠ ⊤ := by
      intro hbc
      apply hac
      rw [show a - c = (a - b) + (b - c) by abel]
      have hmin := min_adicOrder_le_add I (a - b) (b - c)
      rw [hab, hbc, min_self] at hmin
      exact top_unique hmin
    have hle : adicOrder I (b - c) ≤ adicOrder I (a - c) := by
      rw [show a - c = (a - b) + (b - c) by abel]
      have hmin := min_adicOrder_le_add I (a - b) (b - c)
      rwa [hab, min_top_left] at hmin
    have hnat : (adicOrder I (b - c)).toNat ≤ (adicOrder I (a - c)).toNat :=
      ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat hac] using hle)
    rw [adicDist_of_ne_top hac, adicDist_of_ne_top hbc]
    exact le_max_of_le_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hnat))
  by_cases hbc : adicOrder I (b - c) = ⊤
  · have hle : adicOrder I (a - b) ≤ adicOrder I (a - c) := by
      rw [show a - c = (a - b) + (b - c) by abel]
      have hmin := min_adicOrder_le_add I (a - b) (b - c)
      rwa [hbc, min_top_right] at hmin
    have hnat : (adicOrder I (a - b)).toNat ≤ (adicOrder I (a - c)).toNat :=
      ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat hac] using hle)
    rw [adicDist_of_ne_top hac, adicDist_of_ne_top hab]
    exact le_max_of_le_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hnat))
  rw [adicDist_of_ne_top hac, adicDist_of_ne_top hab, adicDist_of_ne_top hbc]
  have hmin : min (adicOrder I (a - b)) (adicOrder I (b - c)) ≤ adicOrder I (a - c) := by
    rw [show a - c = (a - b) + (b - c) by abel]
    exact min_adicOrder_le_add I (a - b) (b - c)
  have hcoe1 : ((adicOrder I (a - b)).toNat : ℕ∞) = adicOrder I (a - b) := ENat.natCast_toNat hab
  have hcoe2 : ((adicOrder I (b - c)).toNat : ℕ∞) = adicOrder I (b - c) := ENat.natCast_toNat hbc
  have hcoe3 : ((adicOrder I (a - c)).toNat : ℕ∞) = adicOrder I (a - c) := ENat.natCast_toNat hac
  have hnat : min (adicOrder I (a - b)).toNat (adicOrder I (b - c)).toNat ≤
      (adicOrder I (a - c)).toNat := by
    rw [← Nat.cast_le (α := ℕ∞), (Nat.mono_cast (α := ℕ∞)).map_min, hcoe1, hcoe2, hcoe3]
    exact hmin
  rcases min_le_iff.mp hnat with hle | hle
  · exact le_max_of_le_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle))
  · exact le_max_of_le_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle))

/-- `adicDist` satisfies the triangle inequality. -/
theorem adicDist_triangle {K : Type*} [CommRing K] (I : Ideal K) (a b c : K) :
    adicDist I a c ≤ adicDist I a b + adicDist I b c :=
  (adicDist_triangle_ultrametric I a b c).trans
    (max_le_add_of_nonneg (adicDist_nonneg I a b) (adicDist_nonneg I b c))

/-- Multiplying on the left does not increase `adicDist · 0`. -/
theorem adicDist_mul_zero_le {K : Type*} [CommRing K] (I : Ideal K) (c x : K) :
    adicDist I (c * x) 0 ≤ adicDist I x 0 := by
  by_cases hx : adicOrder I (x - 0) = ⊤
  · have hcx : adicOrder I (c * x - 0) = ⊤ := by
      rw [sub_zero] at hx ⊢
      exact top_unique (hx ▸ adicOrder_le_mul_left I c x)
    rw [adicDist_eq_zero_iff_adicOrder_eq_top.mpr hx,
      adicDist_eq_zero_iff_adicOrder_eq_top.mpr hcx]
  · by_cases hcx : adicOrder I (c * x - 0) = ⊤
    · rw [adicDist_eq_zero_iff_adicOrder_eq_top.mpr hcx]
      exact adicDist_nonneg I x 0
    · rw [adicDist_of_ne_top hcx, adicDist_of_ne_top hx]
      have hle : adicOrder I (x - 0) ≤ adicOrder I (c * x - 0) := by
        simpa [sub_zero] using adicOrder_le_mul_left I c x
      have hcoe : ((adicOrder I (c * x - 0)).toNat : ℕ∞) = adicOrder I (c * x - 0) :=
        ENat.natCast_toNat hcx
      have hnat : (adicOrder I (x - 0)).toNat ≤ (adicOrder I (c * x - 0)).toNat := by
        refine ENat.toNat_le_of_le_natCast ?_
        rw [hcoe]
        exact hle
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hnat)

/-- By Krull's intersection theorem, for a proper ideal `I` of a Noetherian ring `K` that is a
domain or local ring, `adicDist I a b = 0 ↔ a = b`. -/
theorem adicDist_eq_zero_iff {K : Type*} [CommRing K] [IsNoetherianRing K] {I : Ideal K}
    (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) {a b : K} :
    adicDist I a b = 0 ↔ a = b := by
  rw [adicDist_eq_zero_iff_adicOrder_eq_top, adicOrder_eq_top_iff_mem_iInf]
  have hbot : ⨅ k : ℕ, I ^ k = ⊥ := by
    rcases hKL with hdom | hloc
    · exact Ideal.iInf_pow_eq_bot_of_isDomain I hI
    · exact Ideal.iInf_pow_eq_bot_of_isLocalRing I hI
  rw [hbot, Ideal.mem_bot, sub_eq_zero]

/-- The metric space on a Noetherian ring `K` (which is a domain or local ring) induced by
`adicDist` for a proper ideal `I`. Defined as an explicit `def` (with `@[instance_reducible]`) to
avoid global topology/metric clashes. -/
@[instance_reducible]
noncomputable def adicMetricSpace {K : Type*} [CommRing K] [IsNoetherianRing K] (I : Ideal K)
    (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) : MetricSpace K where
  dist := adicDist I
  dist_self := adicDist_self I
  dist_comm := adicDist_comm I
  dist_triangle := adicDist_triangle I
  eq_of_dist_eq_zero h := (adicDist_eq_zero_iff hI hKL).mp h

/-- The distance function of `adicMetricSpace` is `adicDist I`. -/
@[simp]
theorem adicMetricSpace_dist {K : Type*} [CommRing K] [IsNoetherianRing K] {I : Ideal K}
    {hI : I ≠ ⊤} {hKL : IsDomain K ∨ IsLocalRing K} (a b : K) :
    @dist K (adicMetricSpace I hI hKL).toDist a b = adicDist I a b := by
  rfl

/-- The metric topology of `adicMetricSpace I hI hKL` equals `I.adicTopology`. -/
theorem adicMetricSpace_toTopologicalSpace_eq_adicTopology {K : Type*} [CommRing K]
    [IsNoetherianRing K] (I : Ideal K) (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) :
    (adicMetricSpace I hI hKL).toUniformSpace.toTopologicalSpace = I.adicTopology := by
  let t₁ : TopologicalSpace K := (adicMetricSpace I hI hKL).toUniformSpace.toTopologicalSpace
  let t₂ : TopologicalSpace K := I.adicTopology
  change t₁ = t₂
  refine TopologicalSpace.ext_nhds fun a ↦ Filter.ext fun s ↦ ?_
  have h1 : s ∈ @nhds K t₁ a ↔ ∃ ε > 0, ∀ b, adicDist I b a < ε → b ∈ s := by
    let _ : MetricSpace K := adicMetricSpace I hI hKL
    exact Metric.mem_nhds_iff
  have h2 : s ∈ @nhds K t₂ a ↔ ∃ k : ℕ, ∀ b, b - a ∈ I ^ k → b ∈ s := by
    rw [(Ideal.hasBasis_nhds_adic I a).mem_iff]
    constructor
    · rintro ⟨k, -, hsub⟩
      exact ⟨k, fun b hb ↦ hsub ⟨b - a, hb, add_sub_cancel a b⟩⟩
    · rintro ⟨k, hsub⟩
      refine ⟨k, trivial, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hsub (a + y) (by simpa using hy)
  rw [h1, h2]
  constructor
  · rintro ⟨ε, hε, hball⟩
    obtain ⟨k, hk⟩ := exists_two_pow_inv_lt ε hε
    refine ⟨k + 1, fun b hb ↦ hball b ?_⟩
    exact lt_trans (adicDist_lt_pow_inv_iff.mpr hb) hk
  · rintro ⟨k, hsub⟩
    refine ⟨((2 : ℝ) ^ k)⁻¹, by positivity, fun b hb ↦ hsub b ?_⟩
    exact Ideal.pow_le_pow_right (Nat.le_succ k) (adicDist_lt_pow_inv_iff.mp hb)

/-- `(K, adicMetricSpace I hI hKL)` is a uniform additive group. -/
theorem isUniformAddGroup_adicMetricSpace {K : Type*} [CommRing K] [IsNoetherianRing K]
    (I : Ideal K) (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) :
    @IsUniformAddGroup K (adicMetricSpace I hI hKL).toUniformSpace _ := by
  let _ : MetricSpace K := adicMetricSpace I hI hKL
  refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {p q} hpq ↦ ?_⟩⟩
  rw [Prod.dist_eq, adicMetricSpace_dist, adicMetricSpace_dist] at hpq
  have h1 : adicDist I p.1 q.1 < ε := lt_of_le_of_lt (le_max_left _ _) hpq
  have h2 : adicDist I p.2 q.2 < ε := lt_of_le_of_lt (le_max_right _ _) hpq
  change adicDist I (p.1 - p.2) (q.1 - q.2) < ε
  rw [adicDist_sub_zero, show (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) by abel,
    ← adicDist_sub_zero I (p.1 - q.1) (p.2 - q.2)]
  have htri := adicDist_triangle_ultrametric I (p.1 - q.1) 0 (p.2 - q.2)
  have hleft : adicDist I (p.1 - q.1) 0 = adicDist I p.1 q.1 := (adicDist_sub_zero I p.1 q.1).symm
  have hright : adicDist I 0 (p.2 - q.2) = adicDist I p.2 q.2 := by
    rw [adicDist_comm, ← adicDist_sub_zero]
  rw [hleft, hright] at htri
  exact lt_of_le_of_lt htri (max_lt h1 h2)

/-- `(K, adicMetricSpace I hI hKL)` is a topological ring. -/
theorem isTopologicalRing_adicMetricSpace {K : Type*} [CommRing K] [IsNoetherianRing K]
    (I : Ideal K) (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) :
    @IsTopologicalRing K (adicMetricSpace I hI hKL).toUniformSpace.toTopologicalSpace _ := by
  rw [adicMetricSpace_toTopologicalSpace_eq_adicTopology]
  exact I.nonarchimedean.toIsTopologicalRing

/-! ### 2. $I$-adic completion and its topology (`def:adic-completion`) -/

private lemma adicCompletion_dist_sub_zero {K : Type*} [CommRing K] [IsNoetherianRing K]
    (I : Ideal K) (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) :
    let _ : MetricSpace K := adicMetricSpace I hI hKL
    have _ : IsUniformAddGroup K := isUniformAddGroup_adicMetricSpace I hI hKL
    have _ : IsTopologicalRing K := isTopologicalRing_adicMetricSpace I hI hKL
    ∀ x y : UniformSpace.Completion K, dist x y = dist (x - y) 0 := by
  intro _ _ _ x y
  refine UniformSpace.Completion.induction_on₂ x y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a b ↦ ?_
  rw [← UniformSpace.Completion.coe_sub, ← UniformSpace.Completion.coe_zero,
    UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
  exact adicDist_sub_zero I a b

private lemma adicCompletion_dist_ultrametric {K : Type*} [CommRing K] [IsNoetherianRing K]
    (I : Ideal K) (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) :
    let _ : MetricSpace K := adicMetricSpace I hI hKL
    have _ : IsUniformAddGroup K := isUniformAddGroup_adicMetricSpace I hI hKL
    have _ : IsTopologicalRing K := isTopologicalRing_adicMetricSpace I hI hKL
    ∀ x y z : UniformSpace.Completion K, dist x z ≤ max (dist x y) (dist y z) := by
  intro _ _ _ x y z
  refine UniformSpace.Completion.induction_on₃ x y z
    (isClosed_le (by fun_prop) (by fun_prop)) fun a b c ↦ ?_
  simp only [UniformSpace.Completion.dist_eq]
  exact adicDist_triangle_ultrametric I a b c

private lemma adicCompletion_dist_mul_zero_le {K : Type*} [CommRing K] [IsNoetherianRing K]
    (I : Ideal K) (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) :
    let _ : MetricSpace K := adicMetricSpace I hI hKL
    have _ : IsUniformAddGroup K := isUniformAddGroup_adicMetricSpace I hI hKL
    have _ : IsTopologicalRing K := isTopologicalRing_adicMetricSpace I hI hKL
    ∀ z w : UniformSpace.Completion K, dist (z * w) 0 ≤ dist w 0 := by
  intro _ _ _ z w
  refine UniformSpace.Completion.induction_on₂ z w
    (isClosed_le (by fun_prop) (by fun_prop)) fun c x ↦ ?_
  rw [← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_zero,
    UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
  exact adicDist_mul_zero_le I c x

private lemma exists_finset_sum_mem_mul {K : Type*} [CommRing K]
    (J : Ideal K) (S : Finset K) {x : K}
    (hx : x ∈ J * Ideal.span (S : Set K)) :
    ∃ u : K → K, (∀ a ∈ S, u a ∈ J) ∧ ∑ a ∈ S, u a * a = x := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro m hm n hn
    rw [Submodule.mem_span_finset] at hn
    obtain ⟨c, -, hc⟩ := hn
    refine ⟨fun a ↦ m * c a, fun a _ ↦ J.mul_mem_right (c a) hm, ?_⟩
    simp_rw [mul_assoc, ← Finset.mul_sum, ← hc]
    rfl
  · rintro x y ⟨u₁, hu₁, hx₁⟩ ⟨u₂, hu₂, hy₂⟩
    refine ⟨fun a ↦ u₁ a + u₂ a, fun a ha ↦ add_mem (hu₁ a ha) (hu₂ a ha), ?_⟩
    simp_rw [add_mul, Finset.sum_add_distrib, hx₁, hy₂]

private lemma mem_pow_map_coeRingHom_of_dist_lt {K : Type*} [CommRing K] [IsNoetherianRing K]
    (I : Ideal K) (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) :
    let _ : MetricSpace K := adicMetricSpace I hI hKL
    have _ : IsUniformAddGroup K := isUniformAddGroup_adicMetricSpace I hI hKL
    have _ : IsTopologicalRing K := isTopologicalRing_adicMetricSpace I hI hKL
    ∀ (r : ℕ) (w : UniformSpace.Completion K), dist w 0 < ((2 : ℝ) ^ r)⁻¹ →
      w ∈ (I.map (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K)) ^ r := by
  classical
  intro _ _ _ r w hw
  let Khat := UniformSpace.Completion K
  let f : K →+* Khat := UniformSpace.Completion.coeRingHom
  have hdense : DenseRange ((↑) : K → Khat) := UniformSpace.Completion.denseRange_coe
  have happrox : ∀ n : ℕ, ∃ z : K, dist (z : Khat) w < ((2 : ℝ) ^ (r + n + 1))⁻¹ := fun n ↦ by
    obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp hdense w ((2 : ℝ) ^ (r + n + 1))⁻¹ (by positivity)
    exact ⟨z, by rwa [dist_comm] at hz⟩
  choose z hz using happrox
  have hz0 : z 0 ∈ I ^ r := by
    have h1 : dist (z 0 : Khat) 0 < ((2 : ℝ) ^ r)⁻¹ := by
      have htri := adicCompletion_dist_ultrametric I hI hKL (z 0 : Khat) w 0
      have hz0_lt : dist (z 0 : Khat) w < ((2 : ℝ) ^ r)⁻¹ := by
        refine lt_of_lt_of_le (hz 0) ?_
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      exact lt_of_le_of_lt htri (max_lt hz0_lt hw)
    have h1' : adicDist I (z 0) 0 < ((2 : ℝ) ^ r)⁻¹ := by
      rwa [← UniformSpace.Completion.coe_zero, UniformSpace.Completion.dist_eq,
        adicMetricSpace_dist] at h1
    have hmem := adicDist_lt_pow_inv_iff.mp h1'
    rw [sub_zero] at hmem
    exact Ideal.pow_le_pow_right (Nat.le_succ r) hmem
  have hzdiff : ∀ n : ℕ, z (n + 1) - z n ∈ I ^ (n + 1) * I ^ r := by
    intro n
    have hle1 : ((2 : ℝ) ^ (r + (n + 1) + 1))⁻¹ ≤ ((2 : ℝ) ^ (r + n + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have htri := adicCompletion_dist_ultrametric I hI hKL (z (n + 1) : Khat) w (z n : Khat)
    have hlt : dist (z (n + 1) : Khat) (z n : Khat) < ((2 : ℝ) ^ (r + n + 1))⁻¹ := by
      have hleft : dist (z (n + 1) : Khat) w < ((2 : ℝ) ^ (r + n + 1))⁻¹ :=
        lt_of_lt_of_le (hz (n + 1)) hle1
      have hright : dist w (z n : Khat) < ((2 : ℝ) ^ (r + n + 1))⁻¹ := by
        rw [dist_comm]; exact hz n
      exact lt_of_le_of_lt htri (max_lt hleft hright)
    have hlt' : adicDist I (z (n + 1)) (z n) < ((2 : ℝ) ^ (r + n + 1))⁻¹ := by
      rwa [UniformSpace.Completion.dist_eq, adicMetricSpace_dist] at hlt
    have hmem : z (n + 1) - z n ∈ I ^ (r + n + 1 + 1) := adicDist_lt_pow_inv_iff.mp hlt'
    have hmem' : z (n + 1) - z n ∈ I ^ ((n + 1) + r) :=
      Ideal.pow_le_pow_right (by omega) hmem
    rwa [pow_add] at hmem'
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (I ^ r)
  have hz0_span : z 0 ∈ Ideal.span (S : Set K) := by
    change z 0 ∈ Submodule.span K (S : Set K)
    rw [hS]
    exact hz0
  rw [Submodule.mem_span_finset] at hz0_span
  obtain ⟨c₀, -, hc₀⟩ := hz0_span
  have hdecomp : ∀ n : ℕ, ∃ u : K → K, (∀ a ∈ S, u a ∈ I ^ (n + 1)) ∧
      ∑ a ∈ S, u a * a = z (n + 1) - z n := fun n ↦ by
    refine exists_finset_sum_mem_mul (I ^ (n + 1)) S ?_
    change z (n + 1) - z n ∈ I ^ (n + 1) * Submodule.span K (S : Set K)
    rw [hS]
    exact hzdiff n
  choose u hu_mem hu_sum using hdecomp
  let s : K → ℕ → K := fun a N ↦ c₀ a + ∑ n ∈ Finset.range N, u n a
  have hs_sum : ∀ N : ℕ, ∑ a ∈ S, s a N * a = z N := by
    intro N
    induction N with
    | zero =>
      simp only [s, Finset.range_zero, Finset.sum_empty, add_zero]
      simpa [smul_eq_mul] using hc₀
    | succ N ih =>
      have hstep : ∀ a : K, s a (N + 1) = s a N + u N a := fun a ↦ by
        simp only [s, Finset.sum_range_succ, add_assoc]
      simp_rw [hstep, add_mul, Finset.sum_add_distrib, ih, hu_sum N, add_sub_cancel]
  have hs_cauchy : ∀ a ∈ S, CauchySeq (fun N ↦ (s a N : Khat)) := by
    intro a _
    refine (UniformSpace.Completion.uniformContinuous_coe K).comp_cauchySeq ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_two_pow_inv_lt ε hε
    refine ⟨M, fun p hp q hq ↦ ?_⟩
    suffices hle : ∀ i j : ℕ, M ≤ i → i ≤ j → dist (s a j) (s a i) < ε by
      rcases le_total p q with hpq | hqp
      · rw [dist_comm]; exact hle p q hp hpq
      · exact hle q p hq hqp
    intro i j hi hij
    have hdiff_eq : s a j - s a i = ∑ n ∈ Finset.Ico i j, u n a := by
      simp only [s, add_sub_add_left_eq_sub]
      rw [← Finset.sum_range_add_sum_Ico (fun n ↦ u n a) hij, add_sub_cancel_left]
    have hmem_I : s a j - s a i ∈ I ^ (M + 1) := by
      rw [hdiff_eq]
      refine Ideal.sum_mem _ fun n hn ↦ ?_
      have hn' : M ≤ n := hi.trans (Finset.mem_Ico.mp hn).1
      exact Ideal.pow_le_pow_right (by omega) (hu_mem n a ‹_›)
    exact lt_trans (adicDist_lt_pow_inv_iff.mpr hmem_I) hM
  choose L hL using fun (a : K) (ha : a ∈ S) ↦ cauchySeq_tendsto_of_complete (hs_cauchy a ha)
  have hw_eq : w = ∑ a : S, L a.1 a.2 * (a.1 : Khat) := by
    have htend1 : Filter.Tendsto (fun N : ℕ ↦ (z N : Khat)) Filter.atTop
        (𝓝 (∑ a : S, L a.1 a.2 * (a.1 : Khat))) := by
      have heq : (fun N : ℕ ↦ (z N : Khat)) =
          fun N ↦ ∑ a : S, (s a.1 N : Khat) * (a.1 : Khat) := by
        funext N
        rw [← hs_sum N]
        change (UniformSpace.Completion.coeRingHom (∑ a ∈ S, s a N * a) : Khat) = _
        rw [map_sum]
        simp_rw [map_mul]
        exact (Finset.sum_coe_sort S (fun a ↦ (s a N : Khat) * (a : Khat))).symm
      rw [heq]
      refine tendsto_finset_sum_seq Finset.univ
        (fun (a : S) (N : ℕ) ↦ (s a.1 N : Khat) * (a.1 : Khat))
        (fun a : S ↦ L a.1 a.2 * (a.1 : Khat)) fun a _ ↦ ?_
      exact (hL a.1 a.2).mul_const (a.1 : Khat)
    have htend2 : Filter.Tendsto (fun N ↦ (z N : Khat)) Filter.atTop (𝓝 w) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_two_pow_inv_lt ε hε
      refine ⟨M, fun n hn ↦ ?_⟩
      have hle : ((2 : ℝ) ^ (r + n + 1))⁻¹ ≤ ((2 : ℝ) ^ M)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      exact lt_trans (lt_of_lt_of_le (hz n) hle) hM
    exact tendsto_nhds_unique htend2 htend1
  rw [hw_eq, ← Ideal.map_pow]
  refine Ideal.sum_mem _ fun a _ ↦ Ideal.mul_mem_left _ _ ?_
  have haIr : a.1 ∈ I ^ r := hS ▸ Ideal.subset_span a.2
  exact Ideal.mem_map_of_mem f haIr

/-- For the completion of `(K, adicMetricSpace I hI hKL)`, the metric topology on
`UniformSpace.Completion K` equals the $\hat{I}$-adic topology, where $\hat{I}$ is the extension
of `I` to `UniformSpace.Completion K`. -/
theorem adicCompletion_toTopologicalSpace_eq_adicTopology {K : Type*} [CommRing K]
    [IsNoetherianRing K] (I : Ideal K) (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) :
    let _ : MetricSpace K := adicMetricSpace I hI hKL
    have _ : IsUniformAddGroup K := isUniformAddGroup_adicMetricSpace I hI hKL
    have _ : IsTopologicalRing K := isTopologicalRing_adicMetricSpace I hI hKL
    (UniformSpace.Completion.instMetricSpace (α := K)).toUniformSpace.toTopologicalSpace =
      (I.map
        (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K)).adicTopology := by
  intro _ _ _
  let Khat := UniformSpace.Completion K
  let Ihat : Ideal Khat := I.map UniformSpace.Completion.coeRingHom
  let t₁ : TopologicalSpace Khat :=
    (UniformSpace.Completion.instMetricSpace (α := K)).toUniformSpace.toTopologicalSpace
  let t₂ : TopologicalSpace Khat := Ihat.adicTopology
  change t₁ = t₂
  refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun s ↦ ?_
  have h1 : s ∈ @nhds Khat t₁ x ↔ ∃ ρ > 0, ∀ y : Khat, dist y x < ρ → y ∈ s :=
    Metric.mem_nhds_iff
  have h2 : s ∈ @nhds Khat t₂ x ↔ ∃ r : ℕ, ∀ y : Khat, y - x ∈ Ihat ^ r → y ∈ s := by
    rw [(Ideal.hasBasis_nhds_adic Ihat x).mem_iff]
    constructor
    · rintro ⟨r, -, hsub⟩
      exact ⟨r, fun y hy ↦ hsub ⟨y - x, hy, add_sub_cancel x y⟩⟩
    · rintro ⟨r, hsub⟩
      refine ⟨r, trivial, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hsub (x + w) (by simpa using hw)
  rw [h1, h2]
  constructor
  · rintro ⟨ρ, hρ, hball⟩
    obtain ⟨r, hr⟩ := exists_two_pow_inv_lt ρ hρ
    refine ⟨r, fun y hy ↦ hball y ?_⟩
    have hw : dist (y - x) 0 ≤ ((2 : ℝ) ^ r)⁻¹ := by
      rw [← Ideal.map_pow] at hy
      have hspan : (I ^ r).map (UniformSpace.Completion.coeRingHom : K →+* Khat) =
          Ideal.span (UniformSpace.Completion.coeRingHom '' ((I ^ r : Ideal K) : Set K)) := rfl
      rw [hspan] at hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨a, ha, rfl⟩
        change dist (a : Khat) 0 ≤ ((2 : ℝ) ^ r)⁻¹
        rw [← UniformSpace.Completion.coe_zero, UniformSpace.Completion.dist_eq]
        exact adicDist_le_pow_inv_iff.mpr (by simpa [sub_zero] using ha)
      · rw [dist_self]; positivity
      · intro w₁ w₂ _ _ hw₁ hw₂
        exact (adicCompletion_dist_ultrametric I hI hKL (w₁ + w₂) w₁ 0).trans
          (max_le (by
            rw [adicCompletion_dist_sub_zero I hI hKL, add_sub_cancel_left]
            exact hw₂) hw₁)
      · intro z w₀ _ hw₀
        exact (adicCompletion_dist_mul_zero_le I hI hKL z w₀).trans hw₀
    rw [adicCompletion_dist_sub_zero I hI hKL]
    exact lt_of_le_of_lt hw hr
  · rintro ⟨r, hsub⟩
    refine ⟨((2 : ℝ) ^ r)⁻¹, by positivity, fun y hy ↦ hsub y ?_⟩
    rw [adicCompletion_dist_sub_zero I hI hKL] at hy
    exact mem_pow_map_coeRingHom_of_dist_lt I hI hKL r (y - x) hy

/-- The completion `UniformSpace.Completion K` of `(K, adicMetricSpace I hI hKL)` is
`Ihat`-adically complete. -/
theorem isAdicComplete_adicCompletion_of_metric {K : Type*} [CommRing K] [IsNoetherianRing K]
    (I : Ideal K) (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) :
    let _ : MetricSpace K := adicMetricSpace I hI hKL
    have _ : IsUniformAddGroup K := isUniformAddGroup_adicMetricSpace I hI hKL
    have _ : IsTopologicalRing K := isTopologicalRing_adicMetricSpace I hI hKL
    IsAdicComplete (I.map (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K))
      (UniformSpace.Completion K) := by
  intro _ _ _
  have hAdic : IsAdic
      (I.map (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K)) :=
    adicCompletion_toTopologicalSpace_eq_adicTopology I hI hKL
  exact hAdic.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

/-! ### 3. Complete local Noetherian rings (`def:complete-local-ring`) -/

/-- For any proper ideal `I` of a Noetherian ring `K` that is a domain or local ring, metric
completeness under `adicMetricSpace I` is equivalent to `IsAdicComplete I K`. -/
theorem completeSpace_adicMetricSpace_iff_isAdicComplete_of_ideal {K : Type*} [CommRing K]
    [IsNoetherianRing K] (I : Ideal K) (hI : I ≠ ⊤) (hKL : IsDomain K ∨ IsLocalRing K) :
    @CompleteSpace K (adicMetricSpace I hI hKL).toUniformSpace ↔ IsAdicComplete I K := by
  let _ : MetricSpace K := adicMetricSpace I hI hKL
  have _ : IsUniformAddGroup K := isUniformAddGroup_adicMetricSpace I hI hKL
  have hAdic : IsAdic I := adicMetricSpace_toTopologicalSpace_eq_adicTopology I hI hKL
  rw [hAdic.isAdicComplete_iff]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- A Noetherian local ring `(K, 𝔪)` is complete as a metric space under
`adicMetricSpace (maximalIdeal K)` if and only if it is `maximalIdeal K`-adically complete
(`def:complete-local-ring`). -/
theorem completeSpace_adicMetricSpace_iff_isAdicComplete {K : Type*} [CommRing K]
    [IsLocalRing K] [IsNoetherianRing K] :
    @CompleteSpace K (adicMetricSpace (IsLocalRing.maximalIdeal K)
      (IsLocalRing.maximalIdeal.isMaximal K).ne_top (Or.inr inferInstance)).toUniformSpace ↔
      IsAdicComplete (IsLocalRing.maximalIdeal K) K :=
  completeSpace_adicMetricSpace_iff_isAdicComplete_of_ideal
    (IsLocalRing.maximalIdeal K) (IsLocalRing.maximalIdeal.isMaximal K).ne_top
    (Or.inr inferInstance)

/-! ### 4. Equicharacteristic local rings and Zariski closedness (`def:equicharacteristic`,
`prop:local-ring-is-zariski`) -/

/-- A local ring is equicharacteristic if and only if it admits a ring homomorphism from a
field (`def:equicharacteristic` / Remark). -/
theorem isEquicharacteristic_iff_exists_field_ringHom (K : Type*) [CommRing K] [IsLocalRing K] :
    IsLocalRing.IsEquicharacteristic K ↔ ∃ (k : Type) (_ : Field k), Nonempty (k →+* K) :=
  IsLocalRing.isEquicharacteristic_iff_exists_field_ringHom K

/-- A local ring is equicharacteristic if and only if it contains a subring that is a field
(Remark following `def:equicharacteristic`). -/
theorem isEquicharacteristic_iff_exists_isField_subring (K : Type*) [CommRing K]
    [IsLocalRing K] :
    IsLocalRing.IsEquicharacteristic K ↔ ∃ S : Subring K, IsField S :=
  IsLocalRing.isEquicharacteristic_iff_exists_isField_subring K

/-- Every ideal of a Noetherian local ring `(K, 𝔪)` is topologically closed for the metric
topology induced by `adicMetricSpace (maximalIdeal K)` (`prop:local-ring-is-zariski`). -/
theorem isClosed_ideal_adicMetricSpace {K : Type*} [CommRing K] [IsLocalRing K]
    [IsNoetherianRing K] (J : Ideal K) :
    @IsClosed K (adicMetricSpace (IsLocalRing.maximalIdeal K)
      (IsLocalRing.maximalIdeal.isMaximal K).ne_top
      (Or.inr inferInstance)).toUniformSpace.toTopologicalSpace (J : Set K) := by
  let _ : TopologicalSpace K := (adicMetricSpace (IsLocalRing.maximalIdeal K)
    (IsLocalRing.maximalIdeal.isMaximal K).ne_top
    (Or.inr inferInstance)).toUniformSpace.toTopologicalSpace
  have hI : IsAdic (IsLocalRing.maximalIdeal K) :=
    adicMetricSpace_toTopologicalSpace_eq_adicTopology (IsLocalRing.maximalIdeal K)
      (IsLocalRing.maximalIdeal.isMaximal K).ne_top (Or.inr inferInstance)
  exact IsLocalRing.isClosed_ideal_of_isAdic hI J

/-- Every ideal of `MvPowerSeries σ K` (for `[Finite σ] [Field K]`) is topologically closed
for the topology induced by `fpsMetricSpace σ K` (Section 1.2). -/
theorem isClosed_ideal_fpsMetricSpace {σ K : Type*} [Finite σ] [Field K]
    (J : Ideal (MvPowerSeries σ K)) :
    @IsClosed (MvPowerSeries σ K) (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace
      (J : Set (MvPowerSeries σ K)) := by
  let _ : TopologicalSpace (MvPowerSeries σ K) :=
    (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace
  have hI : IsAdic (IsLocalRing.maximalIdeal (MvPowerSeries σ K)) :=
    fpsMetricSpace_toTopologicalSpace_eq_adicTopology
  exact IsLocalRing.isClosed_ideal_of_isAdic hI J

/-! ### 5. `MvPowerSeries σ K` as the `I(x)`-adic completion of `MvPolynomial σ K` -/

/-- The ideal $I(\mathbf{x})$ of `MvPolynomial σ K` generated by the indeterminates `X i`. -/
noncomputable def mvPolyVarIdeal (σ K : Type*) [CommRing K] : Ideal (MvPolynomial σ K) :=
  Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K))

/-- Definitional characterization of `mvPolyVarIdeal`. -/
theorem mvPolyVarIdeal_def (σ K : Type*) [CommRing K] :
    mvPolyVarIdeal σ K = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) := by
  rfl

/-- Over a nontrivial ring `K`, `mvPolyVarIdeal σ K` is a proper ideal. -/
theorem mvPolyVarIdeal_ne_top (σ K : Type*) [CommRing K] [Nontrivial K] :
    mvPolyVarIdeal σ K ≠ ⊤ := by
  intro htop
  have hle : mvPolyVarIdeal σ K ≤ RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := K)) := by
    rw [mvPolyVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  have h1 : (1 : MvPolynomial σ K) ∈ mvPolyVarIdeal σ K := htop ▸ Submodule.mem_top
  have hker := hle h1
  rw [RingHom.mem_ker, map_one] at hker
  exact one_ne_zero hker

/-- A polynomial lies in `mvPolyVarIdeal σ K ^ k` if and only if all coefficients of total degree
strictly less than `k` vanish. -/
theorem mem_mvPolyVarIdeal_pow_iff_coeff_eq_zero {σ K : Type*} [CommRing K] (k : ℕ)
    (p : MvPolynomial σ K) :
    p ∈ mvPolyVarIdeal σ K ^ k ↔ ∀ d : σ →₀ ℕ, d.degree < k → p.coeff d = 0 := by
  classical
  constructor
  · induction k generalizing p with
    | zero =>
      intro _ d hd
      exact absurd hd (Nat.not_lt_zero _)
    | succ k ih =>
      intro hp d hd
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on hp (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hsum : q.1 + q.2 = d := Finset.mem_antidiagonal.mp hq
        have hdeg : q.1.degree + q.2.degree = d.degree := by
          rw [← map_add, hsum]
        by_cases h1 : q.1.degree < k
        · rw [ih a ha q.1 h1, zero_mul]
        · have h2 : q.2.degree = 0 := by omega
          have hq2_zero : q.2 = 0 := by
            ext i
            have hle : q.2 i ≤ 0 := h2 ▸ Finsupp.le_degree i q.2
            simp [Nat.le_zero.mp hle]
          have hker : mvPolyVarIdeal σ K ≤ RingHom.ker MvPolynomial.constantCoeff := by
            rw [mvPolyVarIdeal_def, Ideal.span_le]
            rintro _ ⟨i, rfl⟩
            simp [RingHom.mem_ker]
          have hb0 : b.coeff 0 = 0 := by
            simpa [RingHom.mem_ker, MvPolynomial.constantCoeff_eq] using hker hb
          rw [hq2_zero, hb0, mul_zero]
      · simp [AddMonoidAlgebra.coeff_add, hx, hy]
  · intro hcoeff
    have hmon : ∀ d : σ →₀ ℕ,
        (MvPolynomial.monomial d (1 : K)) ∈ mvPolyVarIdeal σ K ^ d.degree := by
      intro d
      induction d using Finsupp.induction with
      | zero =>
        simp
      | single_add i n d' hi hn ih =>
        have hsplit : MvPolynomial.monomial (Finsupp.single i n + d') (1 : K) =
            (MvPolynomial.X i) ^ n * MvPolynomial.monomial d' (1 : K) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        have hdeg : (Finsupp.single i n + d').degree = n + d'.degree := by
          rw [map_add, Finsupp.degree_single]
        rw [hsplit, hdeg, pow_add]
        have hXn : (MvPolynomial.X i : MvPolynomial σ K) ^ n ∈ mvPolyVarIdeal σ K ^ n :=
          Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n
        exact Ideal.mul_mem_mul hXn ih
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hk : k ≤ d.degree := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp hd) (hcoeff d (not_le.mp hlt))
    have hC : MvPolynomial.monomial d (p.coeff d) =
        MvPolynomial.C (p.coeff d) * MvPolynomial.monomial d (1 : K) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hC]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hk (hmon d))

/-- The `mvPolyVarIdeal σ K`-adic order of `p : MvPolynomial σ K` equals the power-series order
of `MvPolynomial.coeToMvPowerSeries.ringHom p`. -/
theorem adicOrder_mvPolyVarIdeal_eq_order {σ K : Type*} [CommRing K] (p : MvPolynomial σ K) :
    adicOrder (mvPolyVarIdeal σ K) p =
      (MvPolynomial.coeToMvPowerSeries.ringHom p).order := by
  apply le_antisymm
  · rw [enat_le_iff_forall_nat]
    intro k hk
    rw [le_adicOrder_iff, mem_mvPolyVarIdeal_pow_iff_coeff_eq_zero] at hk
    apply MvPowerSeries.nat_le_order
    intro d hd
    simpa [MvPolynomial.coeToMvPowerSeries.ringHom_apply] using hk d hd
  · rw [enat_le_iff_forall_nat]
    intro k hk
    rw [le_adicOrder_iff, mem_mvPolyVarIdeal_pow_iff_coeff_eq_zero]
    intro d hd
    have hlt : (d.degree : ℕ∞) < (MvPolynomial.coeToMvPowerSeries.ringHom p).order :=
      lt_of_lt_of_le (Nat.cast_lt.mpr hd) hk
    simpa [MvPolynomial.coeToMvPowerSeries.ringHom_apply] using
      MvPowerSeries.coeff_of_lt_order hlt

/-- The canonical embedding `MvPolynomial.coeToMvPowerSeries.ringHom` is an isometry from
`(MvPolynomial σ K, adicMetricSpace (mvPolyVarIdeal σ K))` to
`(MvPowerSeries σ K, fpsMetricSpace σ K)`. -/
theorem isometry_coeToMvPowerSeries (σ K : Type*) [Finite σ] [Field K] :
    @Isometry (MvPolynomial σ K) (MvPowerSeries σ K)
      (adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K)
        (Or.inl inferInstance)).toPseudoEMetricSpace
      (fpsMetricSpace σ K).toPseudoEMetricSpace
      MvPolynomial.coeToMvPowerSeries.ringHom := by
  let _ : MetricSpace (MvPolynomial σ K) :=
    adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K) (Or.inl inferInstance)
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  refine Isometry.of_dist_eq fun p q ↦ ?_
  rw [fpsMetricSpace_dist, adicMetricSpace_dist]
  have hinj : Function.Injective
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial σ K →+* MvPowerSeries σ K) := by
    intro a b hab
    ext d
    have := congrArg (MvPowerSeries.coeff d) hab
    simpa [MvPolynomial.coeToMvPowerSeries.ringHom_apply] using this
  by_cases hpq : p = q
  · subst hpq; simp
  · have hpq' : MvPolynomial.coeToMvPowerSeries.ringHom p ≠
        MvPolynomial.coeToMvPowerSeries.ringHom q := fun h ↦ hpq (hinj h)
    have hord : adicOrder (mvPolyVarIdeal σ K) (p - q) =
        (MvPolynomial.coeToMvPowerSeries.ringHom p -
          MvPolynomial.coeToMvPowerSeries.ringHom q).order := by
      rw [← map_sub, adicOrder_mvPolyVarIdeal_eq_order]
    have hne_top : adicOrder (mvPolyVarIdeal σ K) (p - q) ≠ ⊤ := by
      intro htop
      have h0 : adicDist (mvPolyVarIdeal σ K) p q = 0 :=
        adicDist_eq_zero_iff_adicOrder_eq_top.mpr htop
      exact hpq ((adicDist_eq_zero_iff (mvPolyVarIdeal_ne_top σ K) (Or.inl inferInstance)).mp h0)
    rw [fpsDist_of_ne hpq', adicDist_of_ne_top hne_top, hord]

/-- `MvPolynomial.coeToMvPowerSeries.ringHom` has dense range in
`(MvPowerSeries σ K, fpsMetricSpace σ K)`. -/
theorem denseRange_coeToMvPowerSeries (σ K : Type*) [Finite σ] [CommRing K] :
    @DenseRange (MvPowerSeries σ K) (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace _
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial σ K →+* MvPowerSeries σ K) := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨k, hk⟩ := exists_two_pow_inv_lt ε hε
  refine ⟨MvPowerSeries.truncTotal (k + 1) f, ?_⟩
  rw [fpsMetricSpace_dist, fpsDist_comm]
  refine lt_trans (fpsDist_lt_pow_inv_iff_coeff.mpr fun d hd ↦ ?_) hk
  have hd' : d.degree < k + 1 := Nat.lt_succ_of_le hd
  simpa [MvPolynomial.coeToMvPowerSeries.ringHom_apply] using
    MvPowerSeries.coeff_truncTotal f hd'

private lemma isUniformAddGroup_fpsMetricSpace (σ K : Type*) [CommRing K] :
    @IsUniformAddGroup (MvPowerSeries σ K) (fpsMetricSpace σ K).toUniformSpace _ := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {p q} hpq ↦ ?_⟩⟩
  rw [Prod.dist_eq, fpsMetricSpace_dist, fpsMetricSpace_dist] at hpq
  have h1 : fpsDist p.1 q.1 < ε := lt_of_le_of_lt (le_max_left _ _) hpq
  have h2 : fpsDist p.2 q.2 < ε := lt_of_le_of_lt (le_max_right _ _) hpq
  change @dist (MvPowerSeries σ K) (fpsMetricSpace σ K).toDist (p.1 - p.2) (q.1 - q.2) < ε
  rw [fpsMetricSpace_dist]
  have hsub : ∀ a b : MvPowerSeries σ K, fpsDist a b = fpsDist (a - b) 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · have hab0 : a - b ≠ 0 := sub_ne_zero.mpr hab
      rw [fpsDist_of_ne hab, fpsDist_of_ne hab0, sub_zero]
  rw [hsub, show (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) by abel,
    ← hsub (p.1 - q.1) (p.2 - q.2)]
  have htri := fpsDist_triangle_ultrametric (p.1 - q.1) 0 (p.2 - q.2)
  have hleft : fpsDist (p.1 - q.1) 0 = fpsDist p.1 q.1 := (hsub p.1 q.1).symm
  have hright : fpsDist 0 (p.2 - q.2) = fpsDist p.2 q.2 := by
    rw [fpsDist_comm, ← hsub]
  rw [hleft, hright] at htri
  exact lt_of_le_of_lt htri (max_lt h1 h2)

/-- The `I(x)`-adic completion of `MvPolynomial σ K` is isomorphic as a ring to
`MvPowerSeries σ K`. -/
noncomputable def mvPolynomialCompletionRingEquiv (σ K : Type*) [Finite σ] [Field K] :
    let _ : MetricSpace (MvPolynomial σ K) :=
      adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K) (Or.inl inferInstance)
    UniformSpace.Completion (MvPolynomial σ K) ≃+* MvPowerSeries σ K := by
  intro _
  have _ : IsUniformAddGroup (MvPolynomial σ K) :=
    isUniformAddGroup_adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K)
      (Or.inl inferInstance)
  have _ : IsTopologicalRing (MvPolynomial σ K) :=
    isTopologicalRing_adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K)
      (Or.inl inferInstance)
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  have _ : CompleteSpace (MvPowerSeries σ K) := completeSpace_fpsMetricSpace
  have _ : IsTopologicalRing (MvPowerSeries σ K) := isTopologicalRing_fpsMetricSpace
  have _ : IsUniformAddGroup (MvPowerSeries σ K) := isUniformAddGroup_fpsMetricSpace σ K
  let ι : MvPolynomial σ K →+* MvPowerSeries σ K := MvPolynomial.coeToMvPowerSeries.ringHom
  have hι : Isometry ι := isometry_coeToMvPowerSeries σ K
  let Φ : UniformSpace.Completion (MvPolynomial σ K) →+* MvPowerSeries σ K :=
    UniformSpace.Completion.extensionHom ι hι.continuous
  have hΦ_iso : Isometry Φ := hι.completion_extension
  have hΦ_inj : Function.Injective Φ := hΦ_iso.injective
  have hΦ_surj : Function.Surjective Φ := by
    intro f
    have hdense := denseRange_coeToMvPowerSeries σ K
    have hseq : ∀ n : ℕ, ∃ p : MvPolynomial σ K, dist f (ι p) < ((2 : ℝ) ^ n)⁻¹ := fun n ↦
      (Metric.denseRange_iff.mp hdense) f ((2 : ℝ) ^ n)⁻¹ (by positivity)
    choose p hp using hseq
    have htend : Filter.Tendsto (fun n ↦ ι (p n)) Filter.atTop (𝓝 f) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_two_pow_inv_lt ε hε
      refine ⟨M, fun n hn ↦ ?_⟩
      have hle : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ M)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      rw [dist_comm]
      exact lt_trans (lt_of_lt_of_le (hp n) hle) hM
    have hcauchy_img : CauchySeq (fun n ↦ ι (p n)) := htend.cauchySeq
    have hcauchy_p : CauchySeq p := by
      rw [Metric.cauchySeq_iff] at hcauchy_img ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_img ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [← hι.dist_eq]
      exact hN m hm n hn
    have hcauchy_compl :
        CauchySeq (fun n ↦ (p n : UniformSpace.Completion (MvPolynomial σ K))) :=
      (UniformSpace.Completion.uniformContinuous_coe (MvPolynomial σ K)).comp_cauchySeq
        hcauchy_p
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy_compl
    have htend_Φ : Filter.Tendsto (fun n ↦ ι (p n)) Filter.atTop (𝓝 (Φ x)) := by
      have heq : (fun n ↦ ι (p n)) =
          fun n ↦ Φ (p n : UniformSpace.Completion (MvPolynomial σ K)) := by
        funext n
        exact (UniformSpace.Completion.extensionHom_coe ι hι.continuous (p n)).symm
      rw [heq]
      exact hΦ_iso.continuous.continuousAt.tendsto.comp hx
    exact ⟨x, tendsto_nhds_unique htend_Φ htend⟩
  exact RingEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩

/-- On embedded polynomials, `mvPolynomialCompletionRingEquiv` agrees with
`MvPolynomial.coeToMvPowerSeries.ringHom`. -/
@[simp]
theorem mvPolynomialCompletionRingEquiv_coe (σ K : Type*) [Finite σ] [Field K]
    (p : MvPolynomial σ K) :
    let _ : MetricSpace (MvPolynomial σ K) :=
      adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K) (Or.inl inferInstance)
    mvPolynomialCompletionRingEquiv σ K (p : UniformSpace.Completion (MvPolynomial σ K)) =
      MvPolynomial.coeToMvPowerSeries.ringHom p := by
  intro _
  have _ : IsUniformAddGroup (MvPolynomial σ K) :=
    isUniformAddGroup_adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K)
      (Or.inl inferInstance)
  have _ : IsTopologicalRing (MvPolynomial σ K) :=
    isTopologicalRing_adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K)
      (Or.inl inferInstance)
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  have _ : CompleteSpace (MvPowerSeries σ K) := completeSpace_fpsMetricSpace
  have _ : IsTopologicalRing (MvPowerSeries σ K) := isTopologicalRing_fpsMetricSpace
  have _ : IsUniformAddGroup (MvPowerSeries σ K) := isUniformAddGroup_fpsMetricSpace σ K
  exact UniformSpace.Completion.extensionHom_coe MvPolynomial.coeToMvPowerSeries.ringHom
    (isometry_coeToMvPowerSeries σ K).continuous p

/-- `mvPolynomialCompletionRingEquiv` is an isometry onto
`(MvPowerSeries σ K, fpsMetricSpace)`. -/
theorem mvPolynomialCompletionRingEquiv_isometry (σ K : Type*) [Finite σ] [Field K] :
    let _ : MetricSpace (MvPolynomial σ K) :=
      adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K) (Or.inl inferInstance)
    @Isometry (UniformSpace.Completion (MvPolynomial σ K)) (MvPowerSeries σ K)
      (UniformSpace.Completion.instMetricSpace).toPseudoEMetricSpace
      (fpsMetricSpace σ K).toPseudoEMetricSpace
      (mvPolynomialCompletionRingEquiv σ K) := by
  intro _
  have _ : IsUniformAddGroup (MvPolynomial σ K) :=
    isUniformAddGroup_adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K)
      (Or.inl inferInstance)
  have _ : IsTopologicalRing (MvPolynomial σ K) :=
    isTopologicalRing_adicMetricSpace (mvPolyVarIdeal σ K) (mvPolyVarIdeal_ne_top σ K)
      (Or.inl inferInstance)
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  have _ : CompleteSpace (MvPowerSeries σ K) := completeSpace_fpsMetricSpace
  have _ : IsTopologicalRing (MvPowerSeries σ K) := isTopologicalRing_fpsMetricSpace
  have _ : IsUniformAddGroup (MvPowerSeries σ K) := isUniformAddGroup_fpsMetricSpace σ K
  have hι : Isometry (MvPolynomial.coeToMvPowerSeries.ringHom :
      MvPolynomial σ K →+* MvPowerSeries σ K) := isometry_coeToMvPowerSeries σ K
  exact hι.completion_extension

/-! ### 6. Non-finite-generation of `MvPowerSeries σ K` (`prop:Kxx-not-finitely-generated`) -/

/-- Any finitely generated `K`-algebra (over a field `K`) that is a local integral domain must
be a field (`prop:Kxx-not-finitely-generated`, intermediate claim). -/
theorem isField_of_finiteType_of_isLocalRing_of_isDomain {K A : Type*} [Field K] [CommRing A]
    [IsLocalRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] : IsField A := by
  have hjac : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K) (B := A)
  have hbot_jac : (⊥ : Ideal A).jacobson = ⊥ :=
    (isJacobsonRing_iff_prime_eq.mp hjac) ⊥ inferInstance
  have hmax_jac : (⊥ : Ideal A).jacobson = IsLocalRing.maximalIdeal A :=
    IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
  exact IsLocalRing.isField_iff_maximalIdeal_eq.mpr (hmax_jac.symm.trans hbot_jac)

/-- For a field `K` and nonempty index set `σ`, `MvPowerSeries σ K` is not finitely generated
as a `K`-algebra (`prop:Kxx-not-finitely-generated`). -/
theorem mvPowerSeries_not_finiteType (σ K : Type*) [Field K] [Nonempty σ] :
    ¬ Algebra.FiniteType K (MvPowerSeries σ K) := by
  intro hft
  have hisField : IsField (MvPowerSeries σ K) :=
    isField_of_finiteType_of_isLocalRing_of_isDomain (K := K) (A := MvPowerSeries σ K)
  have hmax_bot : IsLocalRing.maximalIdeal (MvPowerSeries σ K) = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp hisField
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have hmem : MvPowerSeries.X i₀ ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) :=
    MvPowerSeries.X_mem_maximalIdeal K i₀
  rw [hmax_bot, Ideal.mem_bot] at hmem
  have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single i₀ 1)) hmem
  simp at hcoeff

/-! ### 7. Cohen structure theorem (`thm:cohen-structure`) -/

/-- **Cohen Structure Theorem** for metric-complete local equicharacteristic Noetherian rings
(`thm:cohen-structure`, all five statements including the coefficient subring field). -/
theorem cohen_structure_theorem {K : Type u} [CommRing K] [IsLocalRing K] [IsNoetherianRing K]
    (hcomp : @CompleteSpace K (adicMetricSpace (IsLocalRing.maximalIdeal K)
      (IsLocalRing.maximalIdeal.isMaximal K).ne_top (Or.inr inferInstance)).toUniformSpace)
    (heq : IsLocalRing.IsEquicharacteristic K) {d : ℕ} (hd : ringKrullDim K = d) :
    ∃ s : IsLocalRing.ResidueField K →+* K,
      (∀ a, IsLocalRing.residue K (s a) = a) ∧
      IsField s.range ∧
      Function.Bijective ((IsLocalRing.residue K).comp s.range.subtype) ∧
      let _ : Algebra (IsLocalRing.ResidueField K) K := s.toAlgebra
      (∃ I : Ideal (MvPowerSeries
          (Fin (Module.finrank (IsLocalRing.ResidueField K) (IsLocalRing.CotangentSpace K)))
          (IsLocalRing.ResidueField K)),
        Nonempty ((MvPowerSeries
          (Fin (Module.finrank (IsLocalRing.ResidueField K) (IsLocalRing.CotangentSpace K)))
          (IsLocalRing.ResidueField K) ⧸ I) ≃ₐ[IsLocalRing.ResidueField K] K)) ∧
      (∃ K₀ : Subalgebra (IsLocalRing.ResidueField K) K,
        Nonempty (MvPowerSeries (Fin d) (IsLocalRing.ResidueField K)
          ≃ₐ[IsLocalRing.ResidueField K] K₀) ∧
          Module.Finite K₀ K) ∧
      (Module.finrank (IsLocalRing.ResidueField K) (IsLocalRing.CotangentSpace K) = d →
        Nonempty (MvPowerSeries (Fin d) (IsLocalRing.ResidueField K)
          ≃ₐ[IsLocalRing.ResidueField K] K)) := by
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal K) K :=
    completeSpace_adicMetricSpace_iff_isAdicComplete.mp hcomp
  obtain ⟨s, hs, hquot, hsub, hreg⟩ := IsLocalRing.cohen_structure_equicharacteristic heq hd
  refine ⟨s, hs, ?_, ?_, hquot, hsub, fun hdim ↦ ?_⟩
  · let e : s.range ≃* IsLocalRing.ResidueField K := (RingEquiv.ofBijective s.rangeRestrict
      ⟨fun a b h ↦ s.injective (congr_arg Subtype.val h),
        s.rangeRestrict_surjective⟩).symm.toMulEquiv
    exact e.isField (Field.toIsField (IsLocalRing.ResidueField K))
  · refine ⟨?_, ?_⟩
    · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ hxy
      simp only [RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype, hs] at hxy
      subst hxy
      rfl
    · intro a
      exact ⟨⟨s a, a, rfl⟩, hs a⟩
  · have hisreg : IsRegularLocalRing K := by
      rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hd, hdim]
    exact hreg hisreg

/-! ### 8. Artin–Tate lemma (`lem:Artin-Tate`) -/

/-- **Artin–Tate Lemma** (`lem:Artin-Tate`): if `K` is Noetherian, `A` is a finitely generated
`K`-algebra, `A₀` is a `K`-subalgebra of `A`, and `A` is a finitely generated `A₀`-module, then
`A₀` is a finitely generated `K`-algebra. -/
theorem artin_tate_lemma {K A : Type*} [CommRing K] [IsNoetherianRing K] [CommRing A]
    [Algebra K A] (A₀ : Subalgebra K A) [Algebra.FiniteType K A] [Module.Finite A₀ A] :
    Algebra.FiniteType K A₀ :=
  ⟨fg_of_fg_of_fg (A := K) (B := A₀) (C := A) Algebra.FiniteType.out Module.Finite.fg_top
    Subtype.val_injective⟩

/-! ### 9. Complete local equicharacteristic Noetherian rings are not finitely generated
(`prop:comp-loc-equi-noeth-ring-not-finitely-generated`) -/

/-- Given any coefficient field `s : ResidueField K →+* K` of a complete local Noetherian ring
`K` of positive Krull dimension, `K` is not finitely generated as a `ResidueField K`-algebra. -/
theorem completeLocal_not_finiteType_of_section {K : Type u} [CommRing K] [IsLocalRing K]
    [IsNoetherianRing K]
    (hcomp : @CompleteSpace K (adicMetricSpace (IsLocalRing.maximalIdeal K)
      (IsLocalRing.maximalIdeal.isMaximal K).ne_top (Or.inr inferInstance)).toUniformSpace)
    (hdim : 0 < ringKrullDim K) (s : IsLocalRing.ResidueField K →+* K)
    (hs : ∀ a, IsLocalRing.residue K (s a) = a) :
    let _ : Algebra (IsLocalRing.ResidueField K) K := s.toAlgebra
    ¬ Algebra.FiniteType (IsLocalRing.ResidueField K) K := by
  intro _ hft
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal K) K :=
    completeSpace_adicMetricSpace_iff_isAdicComplete.mp hcomp
  obtain ⟨d, s₀, hsop⟩ := IsLocalRing.exists_isSystemOfParameters K
  have hd : ringKrullDim K = d :=
    (IsLocalRing.IsSystemOfParameters.natCast_eq_ringKrullDim hsop).symm
  have hd_pos : 0 < d := by
    rw [hd] at hdim
    exact_mod_cast hdim
  have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hs' : ∀ a, IsLocalRing.residue K (algebraMap (IsLocalRing.ResidueField K) K a) = a := hs
  obtain ⟨K₀, ⟨eK₀⟩, hfin_K₀⟩ :=
    IsLocalRing.exists_finite_mvPowerSeries_subalgebra_of_section hs' hd
  have hft_K₀ : Algebra.FiniteType (IsLocalRing.ResidueField K) K₀ := artin_tate_lemma K₀
  have hft_fps : Algebra.FiniteType (IsLocalRing.ResidueField K)
      (MvPowerSeries (Fin d) (IsLocalRing.ResidueField K)) :=
    Algebra.FiniteType.equiv hft_K₀ eK₀.symm
  exact mvPowerSeries_not_finiteType (Fin d) (IsLocalRing.ResidueField K) hft_fps

/-- A complete local equicharacteristic Noetherian ring `(K, 𝔪)` of positive Krull dimension
admits a coefficient field `s : ResidueField K →+* K` (from Cohen structure Part 1) for which `K`
is not finitely generated as a `ResidueField K`-algebra
(`prop:comp-loc-equi-noeth-ring-not-finitely-generated`). -/
theorem completeLocal_equichar_not_finiteType {K : Type u} [CommRing K] [IsLocalRing K]
    [IsNoetherianRing K]
    (hcomp : @CompleteSpace K (adicMetricSpace (IsLocalRing.maximalIdeal K)
      (IsLocalRing.maximalIdeal.isMaximal K).ne_top (Or.inr inferInstance)).toUniformSpace)
    (heq : IsLocalRing.IsEquicharacteristic K) (hdim : 0 < ringKrullDim K) :
    ∃ s : IsLocalRing.ResidueField K →+* K,
      (∀ a, IsLocalRing.residue K (s a) = a) ∧
      let _ : Algebra (IsLocalRing.ResidueField K) K := s.toAlgebra
      ¬ Algebra.FiniteType (IsLocalRing.ResidueField K) K := by
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal K) K :=
    completeSpace_adicMetricSpace_iff_isAdicComplete.mp hcomp
  obtain ⟨s, hs⟩ := IsLocalRing.exists_residueFieldSection_of_isEquicharacteristic heq
  exact ⟨s, hs, completeLocal_not_finiteType_of_section hcomp hdim s hs⟩

/-- Non-vacuity witness: `MvPowerSeries (Fin 2) (ZMod 3)` satisfies all hypotheses of
`completeLocal_equichar_not_finiteType` (complete under `adicMetricSpace`, equicharacteristic,
Noetherian local ring of positive Krull dimension `2`) and is not finitely generated over its
residue field. -/
theorem witness_mvPowerSeries_finTwo_zmodThree_not_finiteType :
    let R := MvPowerSeries (Fin 2) (ZMod 3)
    @CompleteSpace R (adicMetricSpace (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Or.inr inferInstance)).toUniformSpace ∧
      IsLocalRing.IsEquicharacteristic R ∧
      0 < ringKrullDim R ∧
      ∃ s : IsLocalRing.ResidueField R →+* R,
        (∀ a, IsLocalRing.residue R (s a) = a) ∧
        let _ : Algebra (IsLocalRing.ResidueField R) R := s.toAlgebra
        ¬ Algebra.FiniteType (IsLocalRing.ResidueField R) R := by
  let R := MvPowerSeries (Fin 2) (ZMod 3)
  obtain ⟨heq, _, hadic⟩ := IsLocalRing.isEquicharacteristic_mvPowerSeries_finTwo_zmodThree
  have hcomp : @CompleteSpace R (adicMetricSpace (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Or.inr inferInstance)).toUniformSpace :=
    completeSpace_adicMetricSpace_iff_isAdicComplete.mpr hadic
  have hdim : 0 < ringKrullDim R := by
    rw [MvPowerSeries.ringKrullDim_fin_of_field (ZMod 3) 2]
    decide
  exact ⟨hcomp, heq, hdim, completeLocal_equichar_not_finiteType hcomp heq hdim⟩

end

end Papers.arxiv_2507_04045
