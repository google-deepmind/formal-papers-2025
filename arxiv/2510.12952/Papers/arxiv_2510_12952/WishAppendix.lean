module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maneesha Papireddygari, Xintong Wang, Bo
   Waggoner, David M. Pennock, "Efficiency of Constant Log Utility Market Makers",
   arXiv:2510.12952, https://arxiv.org/abs/2510.12952. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12952.CLUM
public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Probability.PairwiseIndependentHash.Affine
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternative WISH-Based Approximation Scheme (Appendix A)

This module formalizes Appendix A (`sec:other_approx`, `main.tex:1058-1187`) of Papireddygari,
Wang, Waggoner, and Pennock, *"Efficiency of Constant Log Utility Market Makers"*
(`arXiv:2510.12952`):

* **CLUM weight realizability** (`exists_clum_realizing_weights`): every strictly positive weight
  function `w : (Fin n → ZMod 2) → ℝ` arises from an exact CLUM market state `(C₀, q)`.
* **Lemma `lemma:limits` (`main.tex:1147-1149`)**: proved unconditionally in
  `wishU'_le_two_pow_mul_wishL'` (`U' ≤ 2 ^ (c + 1) * L'`).
* **Unnumbered Lemma (`main.tex:1175-1177`)**: the literal claim `U ≤ 2 ^ (c + 1) * L` is disproved
  on strictly positive nonincreasing weights in `not_wishU_le_two_pow_succ_mul_wishL`, and its
  sharp repair `U ≤ 2 ^ (c + 2) * L` is proved in `wishU_le_two_pow_add_two_mul_wishL`.
* **Lemma `lemma:unequal-limits` (`main.tex:1101-1106`)** and **Unnumbered Lemma
  (`main.tex:1167-1172`)**: both median concentration bounds against global quantiles `b_j` are
  disproved under all standing hypotheses (including genuine CLUM weights and a disjunction of two
  distinct events) in `not_lemma_unequal_limits_negS` and `not_lemma_unequal_limits_S`.
* **Unnumbered Theorem (`main.tex:1180-1182`)**: Algorithm 7 (`alg:wish`) is disproved as a
  64-approximation scheme in `not_wish_sixtyfour_approx`, showing on an explicit CLUM-realizable
  `n = 7` instance with `k = 12`, `δ = 1 / 2`, and `α = 0.000762` that the probability of a
  64-approximation is strictly below `1 / 4` (refuting both `≥ δ` and `≥ 1 - δ`).
-/

public section

namespace Papers.arxiv_2510_12952

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped Matrix

section WishAppendix

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The `n`-bit outcome space `Ω = (ZMod 2)^n` of cardinality `2 ^ n` (`main.tex:1069`). -/
abbrev BitVecSpace (n : ℕ) : Type := Fin n → ZMod 2

/-- A security `S ⊆ Ω` is a disjunction of two distinct elementary coordinate events
(`main.tex:1067`). -/
def IsTwoEventDisjunction {n : ℕ} (S : Finset (BitVecSpace n)) : Prop :=
  ∃ (i₁ i₂ : Fin n) (v₁ v₂ : ZMod 2), i₁ ≠ i₂ ∧
    S = Finset.univ.filter fun ω : BitVecSpace n ↦ ω i₁ = v₁ ∨ ω i₂ = v₂

/-- Exact security price induced by a positive weight function `w : Ω → ℝ` (`main.tex:1069, 1088`).
-/
noncomputable def securityPrice {n : ℕ} (w : BitVecSpace n → ℝ) (S : Finset (BitVecSpace n)) : ℝ :=
  (∑ ω ∈ S, w ω) / ∑ ω : BitVecSpace n, w ω

/-- Every strictly positive weight function on `BitVecSpace n` is realized exactly by a CLUM market
`(C₀, q)` with `C₀ > 0`. -/
theorem exists_clum_realizing_weights {n : ℕ} (w : BitVecSpace n → ℝ)
    (hw : ∀ ω, 0 < w ω) :
    ∃ (C₀ : ℝ) (q : BitVecSpace n → ℝ), 0 < C₀ ∧
      (∀ ω, clumPrice C₀ q ω = w ω / ∑ τ, w τ) ∧
      (∀ S, clumSecurityPrice C₀ q S = securityPrice w S) := by
  let invSum : ℝ := ∑ ω : BitVecSpace n, (w ω)⁻¹
  let M : ℝ := invSum + 1
  let q : BitVecSpace n → ℝ := fun ω ↦ M - (w ω)⁻¹
  let avgLog : ℝ := (Fintype.card (BitVecSpace n) : ℝ)⁻¹ * ∑ ω, Real.log (w ω)⁻¹
  let C₀ : ℝ := Real.exp avgLog
  have hC₀ : 0 < C₀ := Real.exp_pos avgLog
  have hM_gt : ∀ ω, q ω < M := fun ω ↦ by
    dsimp only [q]
    have : 0 < (w ω)⁻¹ := inv_pos.mpr (hw ω)
    linarith
  have hM_max : maxShares q < M := by
    obtain ⟨ω₀, hω₀⟩ := exists_eq_maxShares q
    rw [← hω₀]
    exact hM_gt ω₀
  have hutil : clumUtility q M = Real.log C₀ := by
    rw [clumUtility_eq, Real.log_exp]
    dsimp only [avgLog]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    dsimp only [q]
    ring_nf
  have hcost : clumCost C₀ q = M := clumCost_eq_of_clumUtility_eq hC₀ hM_max hutil
  have hsub : ∀ τ : BitVecSpace n, clumCost C₀ q - q τ = (w τ)⁻¹ := fun τ ↦ by
    rw [hcost]; dsimp only [q]; ring
  have hprice : ∀ ω, clumPrice C₀ q ω = w ω / ∑ τ, w τ := fun ω ↦ by
    have hinv := inv_clumPrice_eq C₀ q ω
    simp only [hsub, div_inv_eq_mul] at hinv
    rw [← Finset.mul_sum] at hinv
    have h := congrArg Inv.inv hinv
    rw [inv_inv, mul_inv_rev, inv_inv, mul_comm, ← div_eq_mul_inv] at h
    exact h
  refine ⟨C₀, q, hC₀, hprice, ?_⟩
  intro S
  rw [clumSecurityPrice_eq_div]
  unfold securityPrice
  simp only [hsub, inv_inv]

/-- `ord : Fin (2 ^ n) ≃ BitVecSpace n` orders outcomes in nonincreasing order of weight
(`main.tex:1098`). -/
def IsDescendingOrder {n : ℕ} (w : BitVecSpace n → ℝ)
    (ord : Fin (2 ^ n) ≃ BitVecSpace n) : Prop :=
  ∀ j₁ j₂ : Fin (2 ^ n), j₁ ≤ j₂ → w (ord j₂) ≤ w (ord j₁)

/-- Every real-valued weight function on a finite set admits a nonincreasing enumeration. -/
private theorem exists_descending_equiv_fin {α : Type*} (s : Finset α)
    (w : α → ℝ) :
    ∃ e : Fin s.card ≃ {a // a ∈ s},
      ∀ j₁ j₂ : Fin s.card, j₁ ≤ j₂ → w (e j₂).1 ≤ w (e j₁).1 := by
  classical
  induction hn : s.card generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp hn
    subst hs
    refine ⟨Equiv.equivOfIsEmpty (Fin 0) {a // a ∈ (∅ : Finset α)}, fun j₁ ↦ j₁.elim0⟩
  | succ m ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image s w hne
    have hcard : (s.erase a₀).card = m := by
      rw [Finset.card_erase_of_mem ha₀, hn]; omega
    obtain ⟨e', he'⟩ := ih (s.erase a₀) hcard
    let toFun : Fin (m + 1) → {a // a ∈ s} := fun j ↦
      if h0 : j = 0 then ⟨a₀, ha₀⟩
      else
        let x := e' ⟨j.1 - 1, by have : j.1 ≠ 0 := fun hz ↦ h0 (Fin.ext hz); omega⟩
        ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    let invFun : {a // a ∈ s} → Fin (m + 1) := fun x ↦
      if hx : x.1 = a₀ then 0
      else
        let k := e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
        ⟨k.1 + 1, by omega⟩
    have hleft : Function.LeftInverse invFun toFun := by
      intro j
      by_cases h0 : j = 0
      · subst h0; simp [toFun, invFun]
      · have hjne : j.1 ≠ 0 := fun hz ↦ h0 (Fin.ext hz)
        have hto : toFun j =
            ⟨(e' ⟨j.1 - 1, by omega⟩).1,
              Finset.mem_of_mem_erase (e' ⟨j.1 - 1, by omega⟩).2⟩ := by
          simp [toFun, h0]
        rw [hto]
        have hne : (e' ⟨j.1 - 1, by omega⟩).1 ≠ a₀ :=
          (Finset.mem_erase.mp (e' ⟨j.1 - 1, by omega⟩).2).1
        simp only [invFun, hne, ↓reduceDIte]
        have hsimp : (⟨(e' ⟨j.1 - 1, by omega⟩).1,
            Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e' ⟨j.1 - 1, by omega⟩).2⟩⟩ :
            {a // a ∈ s.erase a₀}) = e' ⟨j.1 - 1, by omega⟩ := Subtype.ext rfl
        apply Fin.ext
        change (e'.symm _).1 + 1 = j.1
        rw [hsimp, Equiv.symm_apply_apply]
        dsimp only; omega
    have hright : Function.RightInverse invFun toFun := by
      intro x
      by_cases hx : x.1 = a₀
      · have hinv : invFun x = 0 := by simp [invFun, hx]
        rw [hinv]; simp only [toFun, ↓reduceDIte]
        exact Subtype.ext hx.symm
      · have hinv : invFun x =
            ⟨(e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 + 1, by omega⟩ := by
          simp [invFun, hx]
        rw [hinv]
        have hne0 : (⟨(e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 + 1, by omega⟩ :
            Fin (m + 1)) ≠ 0 := by
          intro hz; have := congrArg Fin.val hz; simp at this
        simp only [toFun, hne0, ↓reduceDIte]
        apply Subtype.ext
        have hidx : (⟨(e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 + 1 - 1,
            by omega⟩ : Fin m) =
            e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, Equiv.apply_symm_apply]
    refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
    intro j₁ j₂ hle
    change w (toFun j₂).1 ≤ w (toFun j₁).1
    by_cases h1 : j₁ = 0
    · subst h1; simp only [toFun, ↓reduceDIte]
      by_cases h2 : j₂ = 0
      · subst h2; simp
      · simp only [h2, ↓reduceDIte]
        exact hmax _ (Finset.mem_of_mem_erase (e' ⟨j₂.1 - 1, by
          have : j₂.1 ≠ 0 := fun hz ↦ h2 (Fin.ext hz); omega⟩).2)
    · have h1v : j₁.1 ≠ 0 := fun hz ↦ h1 (Fin.ext hz)
      have h2 : j₂ ≠ 0 := fun hz ↦ by subst hz; have : j₁.1 ≤ 0 := hle; omega
      simp only [toFun, h1, h2, ↓reduceDIte]
      exact he' ⟨j₁.1 - 1, by omega⟩ ⟨j₂.1 - 1, by
        have : j₂.1 ≠ 0 := fun hz ↦ h2 (Fin.ext hz); omega⟩ (by
        change j₁.1 - 1 ≤ j₂.1 - 1; exact Nat.sub_le_sub_right hle 1)

/-- Every weight function on `BitVecSpace n` admits a nonincreasing ordering `ord`. -/
theorem exists_isDescendingOrder {n : ℕ} (w : BitVecSpace n → ℝ) :
    ∃ ord : Fin (2 ^ n) ≃ BitVecSpace n, IsDescendingOrder w ord := by
  obtain ⟨e, he⟩ := exists_descending_equiv_fin (Finset.univ : Finset (BitVecSpace n)) w
  have hcard : (Finset.univ : Finset (BitVecSpace n)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  let eqFin : Fin (2 ^ n) ≃ Fin (Finset.univ : Finset (BitVecSpace n)).card :=
    finCongr hcard.symm
  let eqUniv : {a : BitVecSpace n // a ∈ (Finset.univ : Finset (BitVecSpace n))} ≃
      BitVecSpace n :=
    { toFun := Subtype.val
      invFun := fun a ↦ ⟨a, Finset.mem_univ a⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨(eqFin.trans e).trans eqUniv, fun j₁ j₂ hle ↦ ?_⟩
  exact he (eqFin j₁) (eqFin j₂)
    (Fin.le_iff_val_le_val.mpr (show (eqFin j₁).1 ≤ (eqFin j₂).1 from by
      change j₁.1 ≤ j₂.1; exact Fin.le_iff_val_le_val.mp hle))

/-- Quantile weight `b_i = w(ω_{2^i})` (`main.tex:1099`, 0-based index `2^i - 1`). -/
def quantileWeight {n : ℕ} (w : BitVecSpace n → ℝ) (ord : Fin (2 ^ n) ≃ BitVecSpace n)
    (i : Fin (n + 1)) : ℝ :=
  w (ord ⟨2 ^ i.1 - 1, by
    have hpow : 2 ^ i.1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp i.2)
    have hpos : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
    omega⟩)

theorem quantileWeight_antitone {n : ℕ} {w : BitVecSpace n → ℝ}
    {ord : Fin (2 ^ n) ≃ BitVecSpace n} (hord : IsDescendingOrder w ord) :
    Antitone (quantileWeight w ord) := by
  intro i₁ i₂ hle
  unfold quantileWeight
  apply hord
  change 2 ^ i₁.1 - 1 ≤ 2 ^ i₂.1 - 1
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hle) 1

/-! ### Deterministic Quantile Sum Bounds (`lemma:limits`, `main.tex:1147-1177`) -/

/-- `L' = b₀ + ∑_{i=0}^{n-1} b_{min(i + c + 1, n)} * 2^i` (`main.tex:1148`). -/
def wishL' {n : ℕ} (c : ℕ) (b : Fin (n + 1) → ℝ) : ℝ :=
  b 0 + ∑ i : Fin n, b ⟨min (i.1 + c + 1) n, by omega⟩ * (2 : ℝ) ^ i.1

/-- `U' = b₀ + ∑_{i=0}^{n-1} b_i * 2^i` (`main.tex:1148`). -/
def wishU' {n : ℕ} (b : Fin (n + 1) → ℝ) : ℝ :=
  b 0 + ∑ i : Fin n, b ⟨i.1, by omega⟩ * (2 : ℝ) ^ i.1

/-- `L = b₀ + ∑_{i=0}^{n-1} b_{min(i + 2, n)} * 2^i` (`main.tex:1176`). -/
def wishL {n : ℕ} (b : Fin (n + 1) → ℝ) : ℝ :=
  b 0 + ∑ i : Fin n, b ⟨min (i.1 + 2) n, by omega⟩ * (2 : ℝ) ^ i.1

/-- `U = b₀ + ∑_{i=0}^{n-1} b_{max(i - c, 0)} * 2^i` (`main.tex:1176`). -/
def wishU {n : ℕ} (c : ℕ) (b : Fin (n + 1) → ℝ) : ℝ :=
  b 0 + ∑ i : Fin n, b ⟨i.1 - c, by omega⟩ * (2 : ℝ) ^ i.1

/-- Geometric sum helper: `∑_{i < k} (2 : ℝ)^i = 2^k - 1`. -/
private theorem sum_range_two_pow_real (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 : ℝ) ^ i = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Shared quantile-shift bound: if `f i` and `g j` satisfy `f (j + s) = g j` for `j + s < n`,
then `b 0 + ∑_{i < n} b (f i) * 2^i ≤ 2^s * (b 0 + ∑_{j < n} b (g j) * 2^j)`. -/
private theorem wish_shift_sum_bound {n : ℕ} (s : ℕ) {b : Fin (n + 1) → ℝ}
    (hb_nonneg : ∀ i, 0 ≤ b i) (hb_anti : Antitone b)
    (f g : Fin n → Fin (n + 1))
    (hshift : ∀ (j : ℕ) (hj : j + s < n), f ⟨j + s, hj⟩ = g ⟨j, by omega⟩) :
    b 0 + ∑ i : Fin n, b (f i) * (2 : ℝ) ^ i.1 ≤
      (2 : ℝ) ^ s * (b 0 + ∑ i : Fin n, b (g i) * (2 : ℝ) ^ i.1) := by
  let F : ℕ → ℝ := fun i ↦ if h : i < n then b (f ⟨i, h⟩) * (2 : ℝ) ^ i else 0
  let G : ℕ → ℝ := fun i ↦ if h : i < n then b (g ⟨i, h⟩) * (2 : ℝ) ^ i else 0
  have hF : ∑ i : Fin n, b (f i) * (2 : ℝ) ^ i.1 = ∑ i ∈ Finset.range n, F i := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [F, i.2]
  have hG : ∑ i : Fin n, b (g i) * (2 : ℝ) ^ i.1 = ∑ i ∈ Finset.range n, G i := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [G, i.2]
  rw [hF, hG]
  have hsplit : ∑ i ∈ Finset.range n, F i =
      (∑ i ∈ Finset.range (min n s), F i) + ∑ j ∈ Finset.range (n - s), F (j + s) := by
    have hsum := Finset.sum_range_add F (min n s) (n - s)
    rw [show min n s + (n - s) = n by omega] at hsum
    rw [hsum]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < n - s := Finset.mem_range.mp hj
    rw [show min n s = s by omega, add_comm s j]
  rw [hsplit]
  have hpart1 : b 0 + ∑ i ∈ Finset.range (min n s), F i ≤ (2 : ℝ) ^ s * b 0 := by
    have hle : ∑ i ∈ Finset.range (min n s), F i ≤ ∑ i ∈ Finset.range s, b 0 * (2 : ℝ) ^ i := by
      calc ∑ i ∈ Finset.range (min n s), F i
          ≤ ∑ i ∈ Finset.range (min n s), b 0 * (2 : ℝ) ^ i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.min_le_left _ _)
            simp only [F, hi', ↓reduceDIte]
            exact mul_le_mul_of_nonneg_right (hb_anti (Fin.zero_le _)) (by positivity)
        _ ≤ ∑ i ∈ Finset.range s, b 0 * (2 : ℝ) ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.min_le_right _ _))
              fun i _ _ ↦ mul_nonneg (hb_nonneg 0) (by positivity)
    rw [← Finset.mul_sum, sum_range_two_pow_real] at hle
    linarith
  have hpart2 : ∑ j ∈ Finset.range (n - s), F (j + s) ≤
      (2 : ℝ) ^ s * ∑ j ∈ Finset.range n, G j := by
    have heq : ∑ j ∈ Finset.range (n - s), F (j + s) =
        (2 : ℝ) ^ s * ∑ j ∈ Finset.range (n - s), G j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < n - s := Finset.mem_range.mp hj
      have h1 : j + s < n := by omega
      have h2 : j < n := by omega
      simp only [F, G, h1, h2, ↓reduceDIte, hshift j h1, pow_add]
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) fun j _ _ ↦ ?_)
      (by positivity)
    dsimp only [G]; split_ifs
    · exact mul_nonneg (hb_nonneg _) (by positivity)
    · exact le_rfl
  linarith

/-- **Appendix A Lemma `lemma:limits` (`main.tex:1147-1149`)**:
For every `n, c : ℕ` and every nonnegative nonincreasing sequence `b : Fin (n + 1) → ℝ`,
`U' ≤ 2 ^ (c + 1) * L'`. -/
theorem wishU'_le_two_pow_mul_wishL' {n : ℕ} (c : ℕ) {b : Fin (n + 1) → ℝ}
    (hb_nonneg : ∀ i, 0 ≤ b i) (hb_anti : Antitone b) :
    wishU' b ≤ (2 : ℝ) ^ (c + 1) * wishL' c b :=
  wish_shift_sum_bound (c + 1) hb_nonneg hb_anti
    (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨min (i.1 + c + 1) n, by omega⟩)
    (fun j hj ↦ Fin.ext (by dsimp only; omega))

/-- **Counterexample to Unnumbered Lemma (`main.tex:1175-1177`)**:
The literal inequality `U ≤ 2 ^ (c + 1) * L` is false even for `c = 2`, `n = 4`, and a strictly
positive nonincreasing sequence `b = [1, 1, 1/100, 1/100, 1/100]`, where `L = 1.15`,
`2 ^ (c + 1) * L = 9.2`, and `U = 16 > 9.2`. -/
theorem not_wishU_le_two_pow_succ_mul_wishL :
    ∃ (n c : ℕ) (b : Fin (n + 1) → ℝ),
      2 ≤ c ∧ (∀ i, 0 < b i) ∧ Antitone b ∧ (2 : ℝ) ^ (c + 1) * wishL b < wishU c b := by
  let b : Fin 5 → ℝ := fun i ↦ if i.1 ≤ 1 then 1 else 1 / 100
  refine ⟨4, 2, b, le_rfl, ?_, ?_, ?_⟩
  · intro i
    dsimp only [b]
    split_ifs <;> norm_num
  · intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    dsimp only [b]
    split_ifs <;> first | omega | norm_num
  · unfold wishL wishU
    simp only [Fin.sum_univ_four, b]
    norm_num

/-- **Sharp Repair of Unnumbered Lemma (`main.tex:1175-1177`)**:
For every `n, c : ℕ` and every nonnegative nonincreasing sequence `b : Fin (n + 1) → ℝ`,
`U ≤ 2 ^ (c + 2) * L`. -/
theorem wishU_le_two_pow_add_two_mul_wishL {n : ℕ} (c : ℕ) {b : Fin (n + 1) → ℝ}
    (hb_nonneg : ∀ i, 0 ≤ b i) (hb_anti : Antitone b) :
    wishU c b ≤ (2 : ℝ) ^ (c + 2) * wishL b :=
  wish_shift_sum_bound (c + 2) hb_nonneg hb_anti
    (fun i ↦ ⟨i.1 - c, by omega⟩) (fun i ↦ ⟨min (i.1 + 2) n, by omega⟩)
    (fun j hj ↦ Fin.ext (by dsimp only; omega))

/-! ### Algorithm 7 (`alg:wish`, `main.tex:1073-1092`) Formalization -/

/-- Seed `(A, b)` for a level-`i` affine parity hash `A ω = b (mod 2)` (`main.tex:1080-1082`). -/
abbrev HashSeed (i n : ℕ) : Type := Matrix (Fin i) (Fin n) (ZMod 2) × (Fin i → ZMod 2)

/-- Affine hash slice `{ω | A ω = b (mod 2)}` (`main.tex:1081-1082`). -/
def hashSlice {i n : ℕ} (p : HashSeed i n) : Finset (BitVecSpace n) :=
  Finset.univ.filter fun ω : BitVecSpace n ↦ p.1 *ᵥ ω = p.2

private theorem zmod2_add_eq_zero_iff : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide

theorem mem_hashSlice_iff_affineHash_eq_zero {i n : ℕ} (p : HashSeed i n) (ω : BitVecSpace n) :
    ω ∈ hashSlice p ↔ affineHash p ω = 0 := by
  simp only [hashSlice, Finset.mem_filter, Finset.mem_univ, true_and, affineHash, funext_iff,
    Pi.add_apply, Pi.zero_apply, zmod2_add_eq_zero_iff]

/-- Top-`k` elements of a slice `H` under descending weight order `ord` (unconstrained `k`-MAP
oracle, `main.tex:1081-1082, 1091-1092`). -/
def topKSlice {n : ℕ} (ord : Fin (2 ^ n) ≃ BitVecSpace n) (k : ℕ)
    (H : Finset (BitVecSpace n)) : Finset (BitVecSpace n) :=
  ((((List.finRange (2 ^ n)).map ord).filter (fun ω ↦ decide (ω ∈ H))).take k).toFinset

theorem topKSlice_subset {n : ℕ} (ord : Fin (2 ^ n) ≃ BitVecSpace n) (k : ℕ)
    (H : Finset (BitVecSpace n)) : topKSlice ord k H ⊆ H := by
  intro ω hω
  unfold topKSlice at hω
  rw [List.mem_toFinset] at hω
  have hfilt := List.mem_of_mem_take hω
  exact of_decide_eq_true (List.mem_filter.mp hfilt).2

/-- If `A ⊆ H` has at least `k` elements and every element of `A` strictly outweighs every element
of `H \ A`, then `topKSlice ord k H ⊆ A` independently of tie-breaking in `ord`. -/
theorem topKSlice_subset_of_strictly_heavier {n : ℕ} {w : BitVecSpace n → ℝ}
    {ord : Fin (2 ^ n) ≃ BitVecSpace n} (hord : IsDescendingOrder w ord)
    {k : ℕ} {H A : Finset (BitVecSpace n)} (hAH : A ⊆ H) (hk : k ≤ A.card)
    (hheavy : ∀ a ∈ A, ∀ b ∈ H, b ∉ A → w b < w a) :
    topKSlice ord k H ⊆ A := by
  let L : List (BitVecSpace n) := ((List.finRange (2 ^ n)).map ord).filter (fun ω ↦ decide (ω ∈ H))
  have hnodup : L.Nodup :=
    ((List.nodup_finRange (2 ^ n)).map ord.injective).filter _
  have hmemL : ∀ ω, ω ∈ L ↔ ω ∈ H := fun ω ↦ by
    simp only [L, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ord.symm ω, Equiv.apply_symm_apply ord ω⟩, h⟩⟩
  -- Every index in `L` belonging to `A` precedes every index in `L` belonging to `H \ A`.
  have hord_L : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j → w L[j] ≤ w L[i] := by
    have hpair : L.Pairwise (fun x y ↦ w y ≤ w x) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {a b} hab ↦ hord a b (le_of_lt hab)) ?_
      exact List.pairwise_lt_finRange (2 ^ n)
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.mp hpair i j hi hj hij
  -- Suppose some `b ∈ L.take k` satisfies `b ∉ A`; then `b = L[idx]` for `idx < k`.
  intro b hb
  by_contra hbA
  unfold topKSlice at hb
  rw [List.mem_toFinset] at hb
  have hbH : b ∈ H := (hmemL b).mp (List.mem_of_mem_take hb)
  obtain ⟨idx, hidx_lt_take, hget_take⟩ := List.mem_iff_getElem.mp hb
  have hidx_k : idx < k := lt_of_lt_of_le hidx_lt_take (List.length_take_le k L)
  have hidx_L : idx < L.length := lt_of_lt_of_le hidx_lt_take (List.length_take_le' k L)
  have hb_eq : L[idx] = b := by
    simpa [List.getElem_take] using hget_take
  -- Every element of `A` must occur in `L` at some index `< idx`.
  have hsub_take : A ⊆ (L.take idx).toFinset := by
    intro a ha
    rw [List.mem_toFinset]
    have haL : a ∈ L := (hmemL a).mpr (hAH ha)
    obtain ⟨j, hjL, hja⟩ := List.mem_iff_getElem.mp haL
    have hj_lt : j < idx := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [← hb_eq, hja] at hbA
        exact hbA ha
      · have hle := hord_L idx j hidx_L hjL hgt
        rw [hb_eq, hja] at hle
        linarith [hheavy a ha b hbH hbA]
    exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, by
      rw [List.getElem_take]; exact hja⟩
  have hcard_le : A.card ≤ idx := by
    calc A.card ≤ (L.take idx).toFinset.card := Finset.card_le_card hsub_take
      _ ≤ (L.take idx).length := List.toFinset_card_le _
      _ ≤ idx := List.length_take_le _ _
  omega

/-- Maximum weight among the top-`k` elements of `H` that also lie in `T` (or `0` if none exist;
`main.tex:1081-1082`). -/
def filteredTopKMax {n : ℕ} (w : BitVecSpace n → ℝ) (ord : Fin (2 ^ n) ≃ BitVecSpace n)
    (k : ℕ) (H T : Finset (BitVecSpace n)) : ℝ :=
  if h : (topKSlice ord k H ∩ T).Nonempty then
    (topKSlice ord k H ∩ T).sup' h w
  else 0

/-- Exact constrained MAP value `max {w ω | ω ∈ H ∩ T}` (or `0` if empty). -/
def constrainedMax {n : ℕ} (w : BitVecSpace n → ℝ) (H T : Finset (BitVecSpace n)) : ℝ :=
  if h : (H ∩ T).Nonempty then (H ∩ T).sup' h w else 0

theorem filteredTopKMax_nonneg {n : ℕ} {w : BitVecSpace n → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (ord : Fin (2 ^ n) ≃ BitVecSpace n) (k : ℕ) (H T : Finset (BitVecSpace n)) :
    0 ≤ filteredTopKMax w ord k H T := by
  unfold filteredTopKMax
  split_ifs with h
  · obtain ⟨ω, hω⟩ := h
    exact (hw ω).trans (Finset.le_sup' w hω)
  · exact le_rfl

theorem filteredTopKMax_le_of_forall {n : ℕ} {w : BitVecSpace n → ℝ}
    (ord : Fin (2 ^ n) ≃ BitVecSpace n) (k : ℕ) (H T : Finset (BitVecSpace n))
    {M : ℝ} (hM0 : 0 ≤ M) (hMT : ∀ ω ∈ T, w ω ≤ M) :
    filteredTopKMax w ord k H T ≤ M := by
  unfold filteredTopKMax
  split_ifs with h
  · exact Finset.sup'_le h w fun ω hω ↦ hMT ω (Finset.mem_inter.mp hω).2
  · exact hM0

theorem constrainedMax_le_of_forall {n : ℕ} {w : BitVecSpace n → ℝ}
    (H T : Finset (BitVecSpace n)) {M : ℝ} (hM0 : 0 ≤ M) (hMT : ∀ ω ∈ T, w ω ≤ M) :
    constrainedMax w H T ≤ M := by
  unfold constrainedMax
  split_ifs with h
  · exact Finset.sup'_le h w fun ω hω ↦ hMT ω (Finset.mem_inter.mp hω).2
  · exact hM0

/-- Number of trials per hash level `T = ⌈ln(n / δ) / α⌉` in Algorithm 7 (`main.tex:1077`). -/
noncomputable def wishNumTrials (n : ℕ) (δ α : ℝ) : ℕ :=
  Nat.ceil (Real.log ((n : ℝ) / δ) / α)

/-- Full random sample tape for Algorithm 7: for each level `i ∈ {0, ..., n}` and trial
`t ∈ {0, ..., T - 1}`, a hash seed `(A, b)` for `Fin i → ZMod 2`. -/
abbrev WishSample (n T : ℕ) : Type := ∀ i : Fin (n + 1), Fin T → HashSeed i.1 n

/-- Uniform independent sampling distribution over all levels and trials in Algorithm 7
(`main.tex:1078-1080`). -/
noncomputable def wishSamplePMF (n T : ℕ) : PMF (WishSample n T) :=
  Cslib.Probability.PMF.pi fun i : Fin (n + 1) ↦
    Cslib.Probability.PMF.pi fun _ : Fin T ↦
      uniformOfFintype (HashSeed i.1 n)

/-- Median `M_i` of `w_i^1, ..., w_i^T` on security `S` (`main.tex:1084`). -/
noncomputable def wishMedianS {n T : ℕ} (w : BitVecSpace n → ℝ)
    (ord : Fin (2 ^ n) ≃ BitVecSpace n) (k : ℕ) (S : Finset (BitVecSpace n))
    (sample : WishSample n T) (i : Fin (n + 1)) : ℝ :=
  Cslib.median fun t : Fin T ↦ filteredTopKMax w ord k (hashSlice (sample i t)) S

/-- Median `M_i'` of `w_i^{1'}, ..., w_i^{T'}` on complement `Sᶜ` (`main.tex:1085`). -/
noncomputable def wishMedianCompl {n T : ℕ} (w : BitVecSpace n → ℝ)
    (ord : Fin (2 ^ n) ≃ BitVecSpace n) (k : ℕ) (S : Finset (BitVecSpace n))
    (sample : WishSample n T) (i : Fin (n + 1)) : ℝ :=
  Cslib.median fun t : Fin T ↦ filteredTopKMax w ord k (hashSlice (sample i t)) Sᶜ

/-- Median `M_i'` under exact constrained MAP oracle on `Sᶜ`. -/
noncomputable def wishConstrainedMedianCompl {n T : ℕ} (w : BitVecSpace n → ℝ)
    (S : Finset (BitVecSpace n)) (sample : WishSample n T) (i : Fin (n + 1)) : ℝ :=
  Cslib.median fun t : Fin T ↦ constrainedMax w (hashSlice (sample i t)) Sᶜ

/-- Median `M_i` under exact constrained MAP oracle on `S`. -/
noncomputable def wishConstrainedMedianS {n T : ℕ} (w : BitVecSpace n → ℝ)
    (S : Finset (BitVecSpace n)) (sample : WishSample n T) (i : Fin (n + 1)) : ℝ :=
  Cslib.median fun t : Fin T ↦ constrainedMax w (hashSlice (sample i t)) S

/-- Weight-sum estimate `N = M_0 + ∑_{i=0}^{n-1} M_{i+1} * 2^i` (`main.tex:1087`). -/
noncomputable def wishEstN {n T : ℕ} (w : BitVecSpace n → ℝ)
    (ord : Fin (2 ^ n) ≃ BitVecSpace n) (k : ℕ) (S : Finset (BitVecSpace n))
    (sample : WishSample n T) : ℝ :=
  wishMedianS w ord k S sample 0 +
    ∑ i : Fin n, wishMedianS w ord k S sample i.succ * (2 : ℝ) ^ i.1

/-- Weight-sum estimate `N' = M_0' + ∑_{i=0}^{n-1} M_{i+1}' * 2^i` (`main.tex:1087`). -/
noncomputable def wishEstN' {n T : ℕ} (w : BitVecSpace n → ℝ)
    (ord : Fin (2 ^ n) ≃ BitVecSpace n) (k : ℕ) (S : Finset (BitVecSpace n))
    (sample : WishSample n T) : ℝ :=
  wishMedianCompl w ord k S sample 0 +
    ∑ i : Fin n, wishMedianCompl w ord k S sample i.succ * (2 : ℝ) ^ i.1

/-- Deterministic price estimate `N / (N + N')` of Algorithm 7 on sample `sample`
(`main.tex:1088`). -/
noncomputable def wishEstimate {n T : ℕ} (w : BitVecSpace n → ℝ)
    (ord : Fin (2 ^ n) ≃ BitVecSpace n) (k : ℕ) (S : Finset (BitVecSpace n))
    (sample : WishSample n T) : ℝ :=
  let N := wishEstN w ord k S sample
  let N' := wishEstN' w ord k S sample
  N / (N + N')

/-- Output distribution of Algorithm 7 (`alg:wish`, `main.tex:1073-1089`). -/
noncomputable def wishOutputPMF {n : ℕ} (w : BitVecSpace n → ℝ)
    (ord : Fin (2 ^ n) ≃ BitVecSpace n) (k : ℕ) (S : Finset (BitVecSpace n))
    (δ α : ℝ) : PMF ℝ :=
  (wishSamplePMF n (wishNumTrials n δ α)).map (wishEstimate w ord k S)

/-! ### Refutation of Lemma `lemma:unequal-limits` (`main.tex:1101-1106`) and
Unnumbered Lemma (`main.tex:1167-1172`) -/

/-- Disjunction of the first two bits `ω 0 = 1 ∨ ω 1 = 1` on `BitVecSpace n` (`n ≥ 2`). -/
def firstTwoOrSecurity (n : ℕ) (hn : 2 ≤ n) : Finset (BitVecSpace n) :=
  Finset.univ.filter fun ω : BitVecSpace n ↦ ω ⟨0, by omega⟩ = 1 ∨ ω ⟨1, by omega⟩ = 1

theorem isTwoEventDisjunction_firstTwoOrSecurity {n : ℕ} (hn : 2 ≤ n) :
    IsTwoEventDisjunction (firstTwoOrSecurity n hn) :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, 1, 1, by simp [Fin.ext_iff], rfl⟩

/-- Helper: cardinality of `{ω : BitVecSpace n | ω 0 = 0 ∧ ω 1 = 0}` is `2 ^ (n - 2)`. -/
private theorem card_firstTwoOrSecurity_compl {n : ℕ} (hn : 2 ≤ n) :
    (firstTwoOrSecurity n hn)ᶜ.card = 2 ^ (n - 2) := by
  let e : (Fin (n - 2) → ZMod 2) ≃ {ω : BitVecSpace n // ω ∈ (firstTwoOrSecurity n hn)ᶜ} :=
    { toFun := fun v ↦
        ⟨fun j ↦ if h : j.1 < 2 then 0 else v ⟨j.1 - 2, by omega⟩, by
          simp only [Finset.mem_compl, firstTwoOrSecurity, Finset.mem_filter, Finset.mem_univ,
            true_and, not_or]
          constructor <;> simp⟩
      invFun := fun ω j ↦ ω.1 ⟨j.1 + 2, by omega⟩
      left_inv := fun v ↦ by
        ext j; dsimp only
        have hnot : ¬ (j.1 + 2 < 2) := by omega
        simp [hnot]
      right_inv := fun ω ↦ by
        apply Subtype.ext; ext j
        have hmem := ω.2
        simp only [Finset.mem_compl, firstTwoOrSecurity, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or] at hmem
        dsimp only
        by_cases hj : j.1 < 2
        · simp only [hj, ↓reduceDIte]
          have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
          rcases hj01 with h0 | h1
          · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext h0
            rw [hj_eq]
            have h0v : ω.1 ⟨0, by omega⟩ = 0 := by
              have hne := hmem.1
              generalize hval : ω.1 ⟨0, by omega⟩ = z at hne ⊢
              fin_cases z
              · rfl
              · exact absurd rfl hne
            exact h0v.symm
          · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext h1
            rw [hj_eq]
            have h1v : ω.1 ⟨1, by omega⟩ = 0 := by
              have hne := hmem.2
              generalize hval : ω.1 ⟨1, by omega⟩ = z at hne ⊢
              fin_cases z
              · rfl
              · exact absurd rfl hne
            exact h1v.symm
        · simp only [hj, ↓reduceDIte]
          exact congrArg ω.1 (Fin.ext (by dsimp only; omega)) }
  have h1 : Fintype.card {ω : BitVecSpace n // ω ∈ (firstTwoOrSecurity n hn)ᶜ} = 2 ^ (n - 2) := by
    rw [← Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simpa only [Fintype.card_coe] using h1

private theorem card_firstTwoOrSecurity {n : ℕ} (hn : 2 ≤ n) :
    (firstTwoOrSecurity n hn).card = 2 ^ n - 2 ^ (n - 2) := by
  have htot : (firstTwoOrSecurity n hn).card + (firstTwoOrSecurity n hn)ᶜ.card = 2 ^ n := by
    rw [Finset.card_add_card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [card_firstTwoOrSecurity_compl hn] at htot
  omega

/-- If at least `m` elements of `BitVecSpace n` satisfy `w ω = hi` and all others satisfy
`w ω < hi`, then any descending order `ord` satisfies `w (ord j) = hi` for all `j.1 < m`. -/
private theorem isDescendingOrder_eq_of_card_ge {n : ℕ} {w : BitVecSpace n → ℝ}
    {ord : Fin (2 ^ n) ≃ BitVecSpace n} (hord : IsDescendingOrder w ord)
    {A : Finset (BitVecSpace n)} {hi : ℝ}
    (hA : ∀ ω ∈ A, w ω = hi) (hAc : ∀ ω, ω ∉ A → w ω < hi)
    {j : Fin (2 ^ n)} (hj : j.1 < A.card) : w (ord j) = hi := by
  by_contra hne
  have hnotA : ord j ∉ A := fun hmem ↦ hne (hA _ hmem)
  have hlt : w (ord j) < hi := hAc _ hnotA
  have hsub : A ⊆ (Finset.univ.filter fun i : Fin (2 ^ n) ↦ i.1 < j.1).image ord := by
    intro a ha
    rw [Finset.mem_image]
    refine ⟨ord.symm a, ?_, Equiv.apply_symm_apply ord a⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    push Not at hge
    have hle := hord j (ord.symm a) hge
    rw [Equiv.apply_symm_apply, hA a ha] at hle
    linarith
  have hcard : A.card ≤ j.1 := by
    calc A.card ≤ ((Finset.univ.filter fun i : Fin (2 ^ n) ↦ i.1 < j.1).image ord).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun i : Fin (2 ^ n) ↦ i.1 < j.1).card := Finset.card_image_le
      _ ≤ j.1 := by
          have hinj : (Finset.univ.filter fun i : Fin (2 ^ n) ↦ i.1 < j.1).card ≤
              (Finset.range j.1).card := by
            refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          simpa using hinj
  omega

/-- **Refutation of Lemma `lemma:unequal-limits` (`main.tex:1101-1106`)**:
Because `b_j` is defined globally over all of `Ω` (`main.tex:1098-1099`) while `M_i'` is the median
of weights restricted to `Sᶜ`, placing larger weights on `S` (12 outcomes of weight `100`) than on
`Sᶜ` (4 outcomes of weight `1`) on `n = 4` (with `S` a disjunction of two distinct events, and
realizable by an exact CLUM market) forces `M_0' ≤ 1 < 100 = b_{min(0 + c, 4)}` deterministically
for `c = 2`, `k = 12`, and every `T ≥ 1`, giving event probability `0 < 1 - exp(-Tα)` for every
`α > 0` (under both the filtered `k`-MAP oracle and the exact constrained MAP oracle). -/
theorem not_lemma_unequal_limits_negS :
    ∃ (n : ℕ) (S : Finset (BitVecSpace n)) (w : BitVecSpace n → ℝ),
      IsTwoEventDisjunction S ∧
      (∀ ω, 0 < w ω) ∧
      (∃ C₀ q, 0 < C₀ ∧ ∀ T, clumSecurityPrice C₀ q T = securityPrice w T) ∧
      ∀ (ord : Fin (2 ^ n) ≃ BitVecSpace n), IsDescendingOrder w ord →
        ∀ (c : ℕ), c = 2 →
          ∀ (T : ℕ), 1 ≤ T →
            ∀ (α : ℝ), 0 < α →
              let lo := quantileWeight w ord ⟨min (0 + c) n, by omega⟩
              let hi := quantileWeight w ord ⟨0, Nat.succ_pos n⟩
              ((wishSamplePMF n T).toOuterMeasure
                {s | lo ≤ wishMedianCompl w ord 12 S s 0 ∧
                  wishMedianCompl w ord 12 S s 0 ≤ hi}).toReal = 0 ∧
              ((wishSamplePMF n T).toOuterMeasure
                {s | lo ≤ wishConstrainedMedianCompl w S s 0 ∧
                  wishConstrainedMedianCompl w S s 0 ≤ hi}).toReal = 0 ∧
              (0 : ℝ) < 1 - Real.exp (-(T : ℝ) * α) := by
  let S := firstTwoOrSecurity 4 (by norm_num)
  let w : BitVecSpace 4 → ℝ := fun ω ↦ if ω ∈ S then 100 else 1
  have hw_pos : ∀ ω, 0 < w ω := fun ω ↦ by dsimp only [w]; split_ifs <;> norm_num
  obtain ⟨C₀, q, hC₀, _, hclum⟩ := exists_clum_realizing_weights w hw_pos
  refine ⟨4, S, w, isTwoEventDisjunction_firstTwoOrSecurity (by norm_num), hw_pos,
    ⟨C₀, q, hC₀, hclum⟩, ?_⟩
  intro ord hord c hc T hT α hα
  subst hc
  have hScard : S.card = 12 := by
    have := card_firstTwoOrSecurity (n := 4) (by norm_num)
    simpa [S] using this
  have hlo_eq : quantileWeight w ord ⟨min (0 + 2) 4, by omega⟩ = 100 := by
    unfold quantileWeight
    apply isDescendingOrder_eq_of_card_ge hord (A := S) (hi := 100)
    · intro ω hω; simp [w, hω]
    · intro ω hω; simp [w, hω]
    · rw [hScard]; norm_num
  have hM'_le : ∀ s : WishSample 4 T, wishMedianCompl w ord 12 S s 0 ≤ 1 := fun s ↦ by
    unfold wishMedianCompl
    apply Cslib.median_le
    have h1 : ∀ t : Fin T, filteredTopKMax w ord 12 (hashSlice (s 0 t)) Sᶜ ≤ 1 := fun t ↦
      filteredTopKMax_le_of_forall ord 12 _ Sᶜ zero_le_one fun ω hω ↦ by
        simp [w, Finset.mem_compl.mp hω]
    rw [Finset.filter_true_of_mem fun t _ ↦ h1 t, Finset.card_univ, Fintype.card_fin]
    omega
  have hMc'_le : ∀ s : WishSample 4 T, wishConstrainedMedianCompl w S s 0 ≤ 1 := fun s ↦ by
    unfold wishConstrainedMedianCompl
    apply Cslib.median_le
    have h1 : ∀ t : Fin T, constrainedMax w (hashSlice (s 0 t)) Sᶜ ≤ 1 := fun t ↦
      constrainedMax_le_of_forall _ Sᶜ zero_le_one fun ω hω ↦ by
        simp [w, Finset.mem_compl.mp hω]
    rw [Finset.filter_true_of_mem fun t _ ↦ h1 t, Finset.card_univ, Fintype.card_fin]
    omega
  have hempty1 : {s : WishSample 4 T |
      quantileWeight w ord ⟨min (0 + 2) 4, by omega⟩ ≤ wishMedianCompl w ord 12 S s 0 ∧
      wishMedianCompl w ord 12 S s 0 ≤ quantileWeight w ord ⟨0, Nat.succ_pos 4⟩} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle _
    linarith [hM'_le s]
  have hempty2 : {s : WishSample 4 T |
      quantileWeight w ord ⟨min (0 + 2) 4, by omega⟩ ≤ wishConstrainedMedianCompl w S s 0 ∧
      wishConstrainedMedianCompl w S s 0 ≤ quantileWeight w ord ⟨0, Nat.succ_pos 4⟩} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle _
    linarith [hMc'_le s]
  have hpos : (0 : ℝ) < 1 - Real.exp (-(T : ℝ) * α) := by
    have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hneg : -(T : ℝ) * α < 0 := by
      rw [neg_mul]
      exact neg_lt_zero.mpr (mul_pos hTR hα)
    linarith [Real.exp_lt_one_iff.mpr hneg]
  refine ⟨?_, ?_, hpos⟩
  · rw [hempty1]; simp
  · rw [hempty2]; simp

/-- **Refutation of Unnumbered Lemma (`main.tex:1167-1172`)**:
Symmetrically, placing larger weights on `Sᶜ` (4 outcomes of weight `100`) than on `S` (12 outcomes
of weight `1`) on `n = 4` forces `M_0 ≤ 1 < 100 = b_{min(0 + 1, 4)}` deterministically for every
`c ≥ 2`, `k = 12`, and `T ≥ 1`, giving event probability `0 < 1 - exp(-Tα)` for every `α > 0`
(under both the filtered `k`-MAP oracle and the exact constrained MAP oracle). -/
theorem not_lemma_unequal_limits_S :
    ∃ (n : ℕ) (S : Finset (BitVecSpace n)) (w : BitVecSpace n → ℝ),
      IsTwoEventDisjunction S ∧
      (∀ ω, 0 < w ω) ∧
      (∃ C₀ q, 0 < C₀ ∧ ∀ T, clumSecurityPrice C₀ q T = securityPrice w T) ∧
      ∀ (ord : Fin (2 ^ n) ≃ BitVecSpace n), IsDescendingOrder w ord →
        ∀ (c : ℕ), 2 ≤ c →
          ∀ (T : ℕ), 1 ≤ T →
            ∀ (α : ℝ), 0 < α →
              let lo := quantileWeight w ord ⟨min (0 + 1) n, by omega⟩
              let hi := quantileWeight w ord ⟨0 - c, by omega⟩
              ((wishSamplePMF n T).toOuterMeasure
                {s | lo ≤ wishMedianS w ord 12 S s 0 ∧
                  wishMedianS w ord 12 S s 0 ≤ hi}).toReal = 0 ∧
              ((wishSamplePMF n T).toOuterMeasure
                {s | lo ≤ wishConstrainedMedianS w S s 0 ∧
                  wishConstrainedMedianS w S s 0 ≤ hi}).toReal = 0 ∧
              (0 : ℝ) < 1 - Real.exp (-(T : ℝ) * α) := by
  let S := firstTwoOrSecurity 4 (by norm_num)
  let w : BitVecSpace 4 → ℝ := fun ω ↦ if ω ∈ S then 1 else 100
  have hw_pos : ∀ ω, 0 < w ω := fun ω ↦ by dsimp only [w]; split_ifs <;> norm_num
  obtain ⟨C₀, q, hC₀, _, hclum⟩ := exists_clum_realizing_weights w hw_pos
  refine ⟨4, S, w, isTwoEventDisjunction_firstTwoOrSecurity (by norm_num), hw_pos,
    ⟨C₀, q, hC₀, hclum⟩, ?_⟩
  intro ord hord c _hc T hT α hα
  have hSccard : Sᶜ.card = 4 := by
    have := card_firstTwoOrSecurity_compl (n := 4) (by norm_num)
    simpa [S] using this
  have hlo_eq : quantileWeight w ord ⟨min (0 + 1) 4, by omega⟩ = 100 := by
    unfold quantileWeight
    apply isDescendingOrder_eq_of_card_ge hord (A := Sᶜ) (hi := 100)
    · intro ω hω; simp [w, Finset.mem_compl.mp hω]
    · intro ω hω
      have hmem : ω ∈ S := by simpa using hω
      simp [w, hmem]
    · rw [hSccard]; norm_num
  have hM_le : ∀ s : WishSample 4 T, wishMedianS w ord 12 S s 0 ≤ 1 := fun s ↦ by
    unfold wishMedianS
    apply Cslib.median_le
    have h1 : ∀ t : Fin T, filteredTopKMax w ord 12 (hashSlice (s 0 t)) S ≤ 1 := fun t ↦
      filteredTopKMax_le_of_forall ord 12 _ S zero_le_one fun ω hω ↦ by simp [w, hω]
    rw [Finset.filter_true_of_mem fun t _ ↦ h1 t, Finset.card_univ, Fintype.card_fin]
    omega
  have hMc_le : ∀ s : WishSample 4 T, wishConstrainedMedianS w S s 0 ≤ 1 := fun s ↦ by
    unfold wishConstrainedMedianS
    apply Cslib.median_le
    have h1 : ∀ t : Fin T, constrainedMax w (hashSlice (s 0 t)) S ≤ 1 := fun t ↦
      constrainedMax_le_of_forall _ S zero_le_one fun ω hω ↦ by simp [w, hω]
    rw [Finset.filter_true_of_mem fun t _ ↦ h1 t, Finset.card_univ, Fintype.card_fin]
    omega
  have hempty1 : {s : WishSample 4 T |
      quantileWeight w ord ⟨min (0 + 1) 4, by omega⟩ ≤ wishMedianS w ord 12 S s 0 ∧
      wishMedianS w ord 12 S s 0 ≤ quantileWeight w ord ⟨0 - c, by omega⟩} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle _
    linarith [hM_le s]
  have hempty2 : {s : WishSample 4 T |
      quantileWeight w ord ⟨min (0 + 1) 4, by omega⟩ ≤ wishConstrainedMedianS w S s 0 ∧
      wishConstrainedMedianS w S s 0 ≤ quantileWeight w ord ⟨0 - c, by omega⟩} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle _
    linarith [hMc_le s]
  have hpos : (0 : ℝ) < 1 - Real.exp (-(T : ℝ) * α) := by
    have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hneg : -(T : ℝ) * α < 0 := by
      rw [neg_mul]
      exact neg_lt_zero.mpr (mul_pos hTR hα)
    linarith [Real.exp_lt_one_iff.mpr hneg]
  refine ⟨?_, ?_, hpos⟩
  · rw [hempty1]; simp
  · rw [hempty2]; simp

/-! ### Refutation of Unnumbered Theorem (`main.tex:1180-1182`, Algorithm 7 `alg:wish`) -/

/-- Counterexample target outcome `ω* = (1, 1, 0, 0, 0, 0, 0) ∈ S` for `n = 7`. -/
private def wishCounterStar : BitVecSpace 7 :=
  fun j ↦ if j.1 < 2 then 1 else 0

/-- Counterexample weight function on `BitVecSpace 7`: weight `2` on `Sᶜ` (32 outcomes),
weight `1` on `ω* ∈ S`, and weight `10⁻⁶` on `S \ {ω*}` (95 outcomes). -/
private noncomputable def wishCounterWeight (ω : BitVecSpace 7) : ℝ :=
  if ω ∉ firstTwoOrSecurity 7 (by norm_num) then 2
  else if ω = wishCounterStar then 1
  else (1 : ℝ) / 1000000

private theorem wishCounterStar_mem :
    wishCounterStar ∈ firstTwoOrSecurity 7 (by norm_num) := by
  simp [firstTwoOrSecurity, wishCounterStar]

private theorem wishCounterWeight_pos (ω : BitVecSpace 7) : 0 < wishCounterWeight ω := by
  unfold wishCounterWeight
  split_ifs <;> norm_num

private theorem wishCounter_securityPrice_gt :
    (1 : ℝ) / 65 < securityPrice wishCounterWeight (firstTwoOrSecurity 7 (by norm_num)) := by
  let S := firstTwoOrSecurity 7 (by norm_num)
  have hScard : S.card = 96 := by
    have := card_firstTwoOrSecurity (n := 7) (by norm_num)
    simpa [S] using this
  have hSccard : Sᶜ.card = 32 := by
    have := card_firstTwoOrSecurity_compl (n := 7) (by norm_num)
    simpa [S] using this
  have hsumS : ∑ ω ∈ S, wishCounterWeight ω = 1 + 95 * ((1 : ℝ) / 1000000) := by
    rw [← Finset.add_sum_erase _ _ wishCounterStar_mem]
    have hstar : wishCounterWeight wishCounterStar = 1 := by
      simp [wishCounterWeight, wishCounterStar_mem]
    have hrest : ∑ ω ∈ S.erase wishCounterStar, wishCounterWeight ω =
        95 * ((1 : ℝ) / 1000000) := by
      calc ∑ ω ∈ S.erase wishCounterStar, wishCounterWeight ω
          = ∑ _ω ∈ S.erase wishCounterStar, ((1 : ℝ) / 1000000) :=
            Finset.sum_congr rfl fun ω hω ↦ by
              have hne : ω ≠ wishCounterStar := (Finset.mem_erase.mp hω).1
              have hmem : ω ∈ firstTwoOrSecurity 7 (by norm_num) := (Finset.mem_erase.mp hω).2
              simp [wishCounterWeight, hmem, hne]
        _ = (S.erase wishCounterStar).card * ((1 : ℝ) / 1000000) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 95 * ((1 : ℝ) / 1000000) := by
            rw [Finset.card_erase_of_mem wishCounterStar_mem, hScard]; norm_num
    rw [hstar, hrest]
  have hsumSc : ∑ ω ∈ Sᶜ, wishCounterWeight ω = 64 := by
    calc ∑ ω ∈ Sᶜ, wishCounterWeight ω
        = ∑ _ω ∈ Sᶜ, (2 : ℝ) := Finset.sum_congr rfl fun ω hω ↦ by
            have hnot : ω ∉ firstTwoOrSecurity 7 (by norm_num) := Finset.mem_compl.mp hω
            simp [wishCounterWeight, hnot]
      _ = Sᶜ.card * (2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 64 := by rw [hSccard]; norm_num
  have htot : ∑ ω : BitVecSpace 7, wishCounterWeight ω = 65 + 95 * ((1 : ℝ) / 1000000) := by
    rw [← Finset.sum_add_sum_compl S wishCounterWeight, hsumS, hsumSc]
    ring
  unfold securityPrice
  change (∑ ω ∈ S, wishCounterWeight ω) / ∑ ω : BitVecSpace 7, wishCounterWeight ω > 1 / 65
  rw [hsumS, htot]
  norm_num

/-- At level `i = 1`, if `A 0 j₀ ≠ 0` for some `j₀ ≥ 2`, then the affine slice hits `Sᶜ` in at
least `16` points (so at least `12`). -/
private theorem card_hashSlice_inter_compl_ge_16 {p : HashSeed 1 7}
    (hnonzero : ∃ j₀ : Fin 7, 2 ≤ j₀.1 ∧ p.1 0 j₀ ≠ 0) :
    16 ≤ (hashSlice p ∩ (firstTwoOrSecurity 7 (by norm_num))ᶜ).card := by
  obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hnonzero
  have hj₀_one : p.1 0 j₀ = 1 := by
    generalize hv : p.1 0 j₀ = z at hj₀_ne ⊢
    fin_cases z
    · exact absurd rfl hj₀_ne
    · rfl
  let restSet : Finset (Fin 7) := (Finset.univ.filter fun j : Fin 7 ↦ 2 ≤ j.1).erase j₀
  have hrest_card : restSet.card = 4 := by
    have hfive : (Finset.univ.filter fun j : Fin 7 ↦ 2 ≤ j.1).card = 5 := by decide
    have hj₀_in : j₀ ∈ Finset.univ.filter fun j : Fin 7 ↦ 2 ≤ j.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_ge⟩
    rw [Finset.card_erase_of_mem hj₀_in, hfive]
  let embed : (restSet → ZMod 2) → BitVecSpace 7 := fun f j ↦
    if hj : j ∈ restSet then f ⟨j, hj⟩
    else if j = j₀ then
      p.2 0 - ∑ r : restSet, p.1 0 r.1 * f r
    else 0
  have hinj : Function.Injective embed := by
    intro f₁ f₂ heq
    ext ⟨j, hj⟩
    have h := congrFun heq j
    simpa [embed, hj] using h
  have hmem : ∀ f : restSet → ZMod 2,
      embed f ∈ hashSlice p ∩ (firstTwoOrSecurity 7 (by norm_num))ᶜ := by
    intro f
    rw [Finset.mem_inter]
    constructor
    · simp only [hashSlice, Finset.mem_filter, Finset.mem_univ, true_and]
      ext row
      have hrow : row = 0 := Subsingleton.elim row 0
      subst hrow
      simp only [Matrix.mulVec, dotProduct]
      have hj₀_not : j₀ ∉ restSet := Finset.notMem_erase j₀ _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hterm0 : p.1 0 j₀ * embed f j₀ = p.2 0 - ∑ r : restSet, p.1 0 r.1 * f r := by
        simp [embed, hj₀_not, hj₀_one]
      have hsum_rest : ∑ j ∈ Finset.univ.erase j₀, p.1 0 j * embed f j =
          ∑ r : restSet, p.1 0 r.1 * f r := by
        have hsub : restSet ⊆ Finset.univ.erase j₀ := by
          intro x hx; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
        rw [← Finset.sum_subset hsub]
        · rw [← Finset.sum_coe_sort restSet (fun x ↦ p.1 0 x * embed f x)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [embed, r.2]
        · intro x hx hnot
          have hne : x ≠ j₀ := (Finset.mem_erase.mp hx).1
          simp [embed, hnot, hne]
      rw [hterm0, hsum_rest]
      ring
    · simp only [Finset.mem_compl, firstTwoOrSecurity, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or]
      have h0not : (0 : Fin 7) ∉ restSet := by simp [restSet]
      have h1not : (1 : Fin 7) ∉ restSet := by simp [restSet]
      have h0ne : (0 : Fin 7) ≠ j₀ := by
        intro h; have hv := congrArg Fin.val h; omega
      have h1ne : (1 : Fin 7) ≠ j₀ := by
        intro h; have hv := congrArg Fin.val h; omega
      have he0 : embed f 0 = 0 := by simp [embed, h0not, h0ne]
      have he1 : embed f 1 = 0 := by simp [embed, h1not, h1ne]
      change ¬ embed f 0 = 1 ∧ ¬ embed f 1 = 1
      rw [he0, he1]
      exact ⟨by decide, by decide⟩
  have hcard : Fintype.card (restSet → ZMod 2) ≤
      (hashSlice p ∩ (firstTwoOrSecurity 7 (by norm_num))ᶜ).card := by
    have h1 : (Finset.univ.image embed).card ≤
        (hashSlice p ∩ (firstTwoOrSecurity 7 (by norm_num))ᶜ).card :=
      Finset.card_le_card fun ω hω ↦ by
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hω
        exact hmem f
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h1
    exact h1
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hrest_card] at hcard
  norm_num at hcard
  exact hcard

/-- Predicate that rows `2..6` of a level-`1` hash matrix are zero. -/
private def isTailZeroSeed (seed : HashSeed 1 7) : Prop :=
  ∀ j : Fin 7, 2 ≤ j.1 → seed.1 0 j = 0

/-- Density of `HashSeed 1 7` with `A 0 2 = ... = A 0 6 = 0` is `1 / 32`. -/
private theorem uniform_tailZero_prob :
    ((uniformOfFintype (HashSeed 1 7)).toOuterMeasure
      {seed : HashSeed 1 7 | isTailZeroSeed seed}).toReal = 1 / 32 := by
  classical
  rw [toOuterMeasure_uniformOfFintype_toReal]
  let equivSeed : (ZMod 2 × ZMod 2 × ZMod 2) ≃ {seed : HashSeed 1 7 // isTailZeroSeed seed} :=
    { toFun := fun ⟨a0, a1, b0⟩ ↦
        ⟨(Matrix.of fun _ j ↦ if j.1 = 0 then a0 else if j.1 = 1 then a1 else 0, fun _ ↦ b0), by
          intro j hj
          simp only [Matrix.of_apply]
          have h0 : j.1 ≠ 0 := by omega
          have h1 : j.1 ≠ 1 := by omega
          simp [h0, h1]⟩
      invFun := fun s ↦ (s.1.1 0 ⟨0, by norm_num⟩, s.1.1 0 ⟨1, by norm_num⟩, s.1.2 0)
      left_inv := fun ⟨a0, a1, b0⟩ ↦ by simp
      right_inv := fun ⟨⟨A, b⟩, hp⟩ ↦ by
        apply Subtype.ext
        apply Prod.ext
        · ext row j
          have hrow : row = 0 := Subsingleton.elim row 0
          subst hrow
          simp only [Matrix.of_apply]
          by_cases h0 : j.1 = 0
          · have hj : j = ⟨0, by norm_num⟩ := Fin.ext h0; subst hj; simp
          · by_cases h1 : j.1 = 1
            · have hj : j = ⟨1, by norm_num⟩ := Fin.ext h1; subst hj; simp
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
                ite_eq_right_iff.mpr fun h ↦ absurd h h1]
              exact (hp j (by omega)).symm
        · ext row
          have hrow : row = 0 := Subsingleton.elim row 0
          subst hrow; rfl }
  have hnum : (Finset.univ.filter fun seed : HashSeed 1 7 ↦
      seed ∈ {s : HashSeed 1 7 | isTailZeroSeed s}).card = 8 := by
    have h1 : Fintype.card {seed : HashSeed 1 7 // isTailZeroSeed seed} = 8 := by
      rw [← Fintype.card_congr equivSeed]
      simp [ZMod.card]
    rw [Fintype.card_subtype] at h1
    simpa only [Set.mem_ofPred_eq] using h1
  have hden : Fintype.card (HashSeed 1 7) = 256 := by
    change Fintype.card ((Fin 1 → Fin 7 → ZMod 2) × (Fin 1 → ZMod 2)) = 256
    simp [ZMod.card]
  rw [hnum, hden]
  norm_num

/-- For any level `i ∈ {1, ..., 7}`, a single trial exceeds `10⁻⁶` on `S` with probability `≤ 1/4`.
-/
private theorem wishCounter_single_trial_gt_le {ord : Fin (2 ^ 7) ≃ BitVecSpace 7}
    (hord : IsDescendingOrder wishCounterWeight ord) {i : Fin 8} (hi : 1 ≤ i.1) :
    ((uniformOfFintype (HashSeed i.1 7)).toOuterMeasure
      {p : HashSeed i.1 7 |
        (1 : ℝ) / 1000000 <
          filteredTopKMax wishCounterWeight ord 12 (hashSlice p)
            (firstTwoOrSecurity 7 (by norm_num))}).toReal ≤ 1 / 4 := by
  let S := firstTwoOrSecurity 7 (by norm_num)
  by_cases hi1 : i.1 = 1
  · have hi_eq : i = ⟨1, by norm_num⟩ := Fin.ext hi1
    subst hi_eq
    have hsub : {p : HashSeed 1 7 |
        (1 : ℝ) / 1000000 < filteredTopKMax wishCounterWeight ord 12 (hashSlice p) S} ⊆
        {p : HashSeed 1 7 | isTailZeroSeed p} := by
      intro p hp
      rw [Set.mem_ofPred_eq] at hp ⊢
      unfold isTailZeroSeed
      by_contra hnot
      push Not at hnot
      have hcard16 : 16 ≤ (hashSlice p ∩ Sᶜ).card := card_hashSlice_inter_compl_ge_16 hnot
      have htop : topKSlice ord 12 (hashSlice p) ⊆ hashSlice p ∩ Sᶜ := by
        apply topKSlice_subset_of_strictly_heavier hord Finset.inter_subset_left
          (by omega)
        intro a ha b hb hbnot
        have haSc : a ∉ firstTwoOrSecurity 7 (by norm_num) :=
          Finset.mem_compl.mp (Finset.mem_inter.mp ha).2
        have hbS : b ∈ firstTwoOrSecurity 7 (by norm_num) := by
          by_contra hbSc
          exact hbnot (Finset.mem_inter.mpr ⟨hb, Finset.mem_compl.mpr hbSc⟩)
        unfold wishCounterWeight
        simp only [haSc, hbS, not_false_eq_true, not_true_eq_false, ↓reduceIte]
        split_ifs <;> norm_num
      have hdisj : topKSlice ord 12 (hashSlice p) ∩ S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ω hω
        have h1 := Finset.mem_compl.mp (Finset.mem_inter.mp (htop (Finset.mem_inter.mp hω).1)).2
        exact h1 (Finset.mem_inter.mp hω).2
      have hval0 : filteredTopKMax wishCounterWeight ord 12 (hashSlice p) S = 0 := by
        unfold filteredTopKMax
        rw [hdisj]
        simp
      linarith
    have hmono : ((uniformOfFintype (HashSeed 1 7)).toOuterMeasure
        {p | (1 : ℝ) / 1000000 < filteredTopKMax wishCounterWeight ord 12 (hashSlice p) S}).toReal ≤
        ((uniformOfFintype (HashSeed 1 7)).toOuterMeasure
          {p : HashSeed 1 7 | isTailZeroSeed p}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
    rw [uniform_tailZero_prob] at hmono
    linarith
  · have hi2 : 2 ≤ i.1 := by omega
    have hsub : {p : HashSeed i.1 7 |
        (1 : ℝ) / 1000000 < filteredTopKMax wishCounterWeight ord 12 (hashSlice p) S} ⊆
        {p : HashSeed i.1 7 | affineHash p wishCounterStar = 0} := by
      intro p hp
      rw [Set.mem_ofPred_eq] at hp ⊢
      rw [← mem_hashSlice_iff_affineHash_eq_zero]
      unfold filteredTopKMax at hp
      split_ifs at hp with hne
      · have hex : ∃ ω ∈ topKSlice ord 12 (hashSlice p) ∩ S,
            (1 : ℝ) / 1000000 < wishCounterWeight ω := by
          by_contra hall
          push Not at hall
          have hle := Finset.sup'_le hne wishCounterWeight hall
          linarith
        obtain ⟨ω, hω, hgt⟩ := hex
        have hωS : ω ∈ firstTwoOrSecurity 7 (by norm_num) := (Finset.mem_inter.mp hω).2
        have hω_eq : ω = wishCounterStar := by
          by_contra hne_star
          have hw : wishCounterWeight ω = (1 : ℝ) / 1000000 := by
            simp [wishCounterWeight, hωS, hne_star]
          linarith
        rw [← hω_eq]
        exact topKSlice_subset ord 12 (hashSlice p) (Finset.mem_inter.mp hω).1
      · norm_num at hp
    have hmono : ((uniformOfFintype (HashSeed i.1 7)).toOuterMeasure
        {p | (1 : ℝ) / 1000000 < filteredTopKMax wishCounterWeight ord 12 (hashSlice p) S}).toReal ≤
        ((uniformOfFintype (HashSeed i.1 7)).toOuterMeasure
          {p : HashSeed i.1 7 | affineHash p wishCounterStar = 0}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
    have hhash : ((uniformOfFintype (HashSeed i.1 7)).toOuterMeasure
        {p : HashSeed i.1 7 | affineHash p wishCounterStar = 0}).toReal =
        ((2 : ℝ) ^ i.1)⁻¹ := by
      rw [toOuterMeasure_uniformOfFintype_toReal]
      have hdens := (isPairwiseIndependentHash_affineHash
        (F := ZMod 2) (m := Fin i.1) (n := Fin 7)).dens_filter_apply_eq wishCounterStar 0
      simp only [Finset.dens, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hdens
      have hcast := congrArg (fun q : NNRat ↦ (q : ℝ)) hdens
      simp only [NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_inv] at hcast
      push_cast at hcast
      simpa only [Set.mem_ofPred_eq] using hcast
    rw [hhash] at hmono
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ i.1 := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ i.1 := pow_le_pow_right₀ (by norm_num) hi2
      linarith
    have hinv : ((2 : ℝ) ^ i.1)⁻¹ ≤ 1 / 4 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hpow4
    linarith

/-- Union bound for a finite family of events under a PMF. -/
private theorem pmf_toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α) (J : Finset ι)
    (B : ι → Set α) :
    (p.toOuterMeasure (⋃ j ∈ J, B j)).toReal ≤ ∑ j ∈ J, (p.toOuterMeasure (B j)).toReal := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hset : (⋃ j ∈ insert a s, B j) = B a ∪ ⋃ j ∈ s, B j := by
      ext x; simp
    rw [hset, Finset.sum_insert ha]
    have hadd := ENNReal.toReal_le_add (MeasureTheory.measure_union_le (B a) (⋃ j ∈ s, B j))
      (toOuterMeasure_ne_top p _) (toOuterMeasure_ne_top p _)
    linarith

/-- **Refutation of Unnumbered Theorem (`main.tex:1180-1182`, Algorithm 7 `alg:wish`)**:
On the `n = 7` CLUM-realizable instance `(S, w)` with `S = {ω | ω 0 = 1 ∨ ω 1 = 1}` (a disjunction
of two distinct events), `k = 12`, `δ = 1 / 2`, and `α = 0.000762`, Algorithm 7 outputs a
64-approximation of `p_S` with probability strictly less than `1 / 4`, simultaneously refuting both
the literal `"at least δ"` (`= 1 / 2`) and the intended `"at least 1 - δ"` (`= 1 / 2`) claims for
every descending tie-breaking order `ord` of `w`. -/
theorem not_wish_sixtyfour_approx :
    ∃ (n : ℕ) (S : Finset (BitVecSpace n)) (w : BitVecSpace n → ℝ) (δ α : ℝ),
      IsTwoEventDisjunction S ∧
      (∀ ω, 0 < w ω) ∧
      (∃ C₀ q, 0 < C₀ ∧ ∀ T, clumSecurityPrice C₀ q T = securityPrice w T) ∧
      0 < δ ∧ δ = 1 / 2 ∧ 0 < α ∧ α ≤ 762 / 1000000 ∧
      ∀ (ord : Fin (2 ^ n) ≃ BitVecSpace n), IsDescendingOrder w ord →
        ((wishOutputPMF w ord 12 S δ α).toOuterMeasure
          {pHat | securityPrice w S / 64 ≤ pHat ∧ pHat ≤ 64 * securityPrice w S}).toReal <
          1 / 4 := by
  let S := firstTwoOrSecurity 7 (by norm_num)
  let δ : ℝ := 1 / 2
  let α : ℝ := 762 / 1000000
  obtain ⟨C₀, q, hC₀, _, hclum⟩ :=
    exists_clum_realizing_weights wishCounterWeight wishCounterWeight_pos
  refine ⟨7, S, wishCounterWeight, δ, α,
    isTwoEventDisjunction_firstTwoOrSecurity (by norm_num), wishCounterWeight_pos,
    ⟨C₀, q, hC₀, hclum⟩, by norm_num [δ], rfl, by norm_num [α], le_rfl, ?_⟩
  intro ord hord
  set T : ℕ := wishNumTrials 7 δ α
  have hT_ge : 2624 ≤ T := by
    have hexp2 : Real.exp 2 < 14 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hlog14 : (2 : ℝ) < Real.log ((7 : ℝ) / δ) := by
      have hval : (7 : ℝ) / δ = 14 := by norm_num [δ]
      rw [hval, Real.lt_log_iff_exp_lt (by norm_num)]
      exact hexp2
    have hdiv : (2624 : ℝ) ≤ Real.log ((7 : ℝ) / δ) / α := by
      have : (2624 : ℝ) * α < 2 := by norm_num [α]
      rw [le_div_iff₀ (by norm_num [α])]
      linarith
    have hT_real : (2624 : ℝ) ≤ (T : ℝ) := hdiv.trans (Nat.le_ceil _)
    exact_mod_cast hT_real
  -- At level `i = 0`, `M_0 = 0` and `M_0' = 2` deterministically.
  have hlevel0 : ∀ s : WishSample 7 T,
      wishMedianS wishCounterWeight ord 12 S s 0 = 0 ∧
      wishMedianCompl wishCounterWeight ord 12 S s 0 = 2 := by
    intro s
    have hslice : ∀ t : Fin T, hashSlice (s 0 t) = Finset.univ := fun t ↦ by
      ext ω
      simp only [hashSlice, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      ext row; exact row.elim0
    have hSccard : Sᶜ.card = 32 := by
      have := card_firstTwoOrSecurity_compl (n := 7) (by norm_num)
      simpa [S] using this
    have htop0 : topKSlice ord 12 Finset.univ ⊆ Sᶜ := by
      apply topKSlice_subset_of_strictly_heavier hord (Finset.subset_univ _) (by omega)
      intro a ha b _ hbnot
      have haSc : a ∉ firstTwoOrSecurity 7 (by norm_num) := Finset.mem_compl.mp ha
      have hbS : b ∈ firstTwoOrSecurity 7 (by norm_num) := by simpa [S] using hbnot
      unfold wishCounterWeight
      simp only [haSc, hbS, not_false_eq_true, not_true_eq_false, ↓reduceIte]
      split_ifs <;> norm_num
    have htop0_nonempty : (topKSlice ord 12 Finset.univ).Nonempty := by
      unfold topKSlice
      rw [List.toFinset_nonempty_iff]
      have hlen : ((((List.finRange (2 ^ 7)).map ord).filter
          (fun ω ↦ decide (ω ∈ (Finset.univ : Finset (BitVecSpace 7))))).take 12).length = 12 := by
        rw [List.length_take]
        have hfl : (((List.finRange (2 ^ 7)).map ord).filter
            (fun ω ↦ decide (ω ∈ (Finset.univ : Finset (BitVecSpace 7))))).length = 128 := by
          rw [List.filter_eq_self.mpr fun _ _ ↦ by simp]
          simp
        omega
      exact List.ne_nil_of_length_pos (by omega)
    have hS0 : ∀ t : Fin T, filteredTopKMax wishCounterWeight ord 12 (hashSlice (s 0 t)) S = 0 := by
      intro t
      rw [hslice t]
      unfold filteredTopKMax
      have hdisj : topKSlice ord 12 Finset.univ ∩ S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ω hω
        exact Finset.mem_compl.mp (htop0 (Finset.mem_inter.mp hω).1) (Finset.mem_inter.mp hω).2
      rw [hdisj]; simp
    have hSc0 : ∀ t : Fin T,
        filteredTopKMax wishCounterWeight ord 12 (hashSlice (s 0 t)) Sᶜ = 2 := by
      intro t
      rw [hslice t]
      unfold filteredTopKMax
      have hinter : topKSlice ord 12 Finset.univ ∩ Sᶜ = topKSlice ord 12 Finset.univ :=
        Finset.inter_eq_left.mpr htop0
      rw [hinter]
      simp only [htop0_nonempty, ↓reduceDIte]
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun ω hω ↦ by
          have hωSc : ω ∉ firstTwoOrSecurity 7 (by norm_num) := Finset.mem_compl.mp (htop0 hω)
          simp [wishCounterWeight, hωSc]
      · obtain ⟨ω, hω⟩ := htop0_nonempty
        have hωSc : ω ∉ firstTwoOrSecurity 7 (by norm_num) := Finset.mem_compl.mp (htop0 hω)
        have hval : wishCounterWeight ω = 2 := by simp [wishCounterWeight, hωSc]
        exact hval ▸ Finset.le_sup' wishCounterWeight hω
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp (by omega)
    constructor
    · unfold wishMedianS
      simp [hS0]
    · unfold wishMedianCompl
      simp [hSc0]
  -- For each level `i ∈ {1, ..., 7}`, Hoeffding bounds `Pr[M_i > 10⁻⁶] ≤ exp(-T / 8)`.
  have hlevel_tail : ∀ i : Fin 8, 1 ≤ i.1 →
      ((wishSamplePMF 7 T).toOuterMeasure
        {s | (1 : ℝ) / 1000000 < wishMedianS wishCounterWeight ord 12 S s i}).toReal ≤
        Real.exp (-(T : ℝ) / 8) := by
    intro i hi
    let p_i : PMF (HashSeed i.1 7) := uniformOfFintype (HashSeed i.1 7)
    let prod_i : PMF (Fin T → HashSeed i.1 7) := Cslib.Probability.PMF.pi fun _ : Fin T ↦ p_i
    have hmarg : (wishSamplePMF 7 T).map (fun s : WishSample 7 T ↦ s i) = prod_i :=
      pi_map_eval _ i
    have hpre : ((wishSamplePMF 7 T).toOuterMeasure
        {s | (1 : ℝ) / 1000000 < wishMedianS wishCounterWeight ord 12 S s i}).toReal =
        (prod_i.toOuterMeasure
          {v : Fin T → HashSeed i.1 7 | (1 : ℝ) / 1000000 <
            Cslib.median fun t ↦
              filteredTopKMax wishCounterWeight ord 12 (hashSlice (v t)) S}).toReal := by
      rw [← hmarg, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hpre]
    let ind : HashSeed i.1 7 → ℝ := fun p ↦
      if (1 : ℝ) / 1000000 <
          filteredTopKMax wishCounterWeight ord 12 (hashSlice p) S then 1 else 0
    have hmean_one : ∑ p : HashSeed i.1 7, (p_i p).toReal * ind p ≤ 1 / 4 := by
      have heq : ∑ p : HashSeed i.1 7, (p_i p).toReal * ind p =
          (p_i.toOuterMeasure
            {p | (1 : ℝ) / 1000000 <
              filteredTopKMax wishCounterWeight ord 12 (hashSlice p) S}).toReal := by
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [ind]
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> ring
      rw [heq]
      exact wishCounter_single_trial_gt_le hord hi
    have hmean_sum :
        ∑ _t : Fin T, ∑ p : HashSeed i.1 7, (p_i p).toReal * ind p ≤ (T : ℝ) / 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hT_nn : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      nlinarith
    have hsub : {v : Fin T → HashSeed i.1 7 | (1 : ℝ) / 1000000 <
        Cslib.median fun t ↦ filteredTopKMax wishCounterWeight ord 12 (hashSlice (v t)) S} ⊆
        {v : Fin T → HashSeed i.1 7 |
          (∑ _t : Fin T, ∑ p : HashSeed i.1 7, (p_i p).toReal * ind p) +
            (T : ℝ) * (1 / 4) ≤ ∑ t : Fin T, ind (v t)} := by
      intro v hv
      rw [Set.mem_ofPred_eq] at hv ⊢
      have hnot_maj : ¬ Fintype.card (Fin T) < 2 *
          (Finset.univ.filter fun t : Fin T ↦
            filteredTopKMax wishCounterWeight ord 12 (hashSlice (v t)) S ≤
              (1 : ℝ) / 1000000).card := by
        intro hmaj
        have hle := Cslib.median_le hmaj
        linarith
      have hcompl_card : (Finset.univ.filter fun t : Fin T ↦
            (1 : ℝ) / 1000000 <
              filteredTopKMax wishCounterWeight ord 12 (hashSlice (v t)) S).card +
          (Finset.univ.filter fun t : Fin T ↦
            filteredTopKMax wishCounterWeight ord 12 (hashSlice (v t)) S ≤
              (1 : ℝ) / 1000000).card =
          T := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
          (p := fun t ↦ (1 : ℝ) / 1000000 <
            filteredTopKMax wishCounterWeight ord 12 (hashSlice (v t)) S)
        simpa only [not_lt, Finset.card_univ, Fintype.card_fin] using h1
      have hgt_ge : T ≤ 2 * (Finset.univ.filter fun t : Fin T ↦
          (1 : ℝ) / 1000000 <
            filteredTopKMax wishCounterWeight ord 12 (hashSlice (v t)) S).card := by
        rw [Fintype.card_fin] at hnot_maj
        omega
      have hsum_ind : ∑ t : Fin T, ind (v t) =
          ((Finset.univ.filter fun t : Fin T ↦
            (1 : ℝ) / 1000000 <
              filteredTopKMax wishCounterWeight ord 12
                (hashSlice (v t)) S).card : ℝ) := by
        simp only [ind, Finset.sum_boole]
      have hsum_ge_half : (T : ℝ) / 2 ≤ ∑ t : Fin T, ind (v t) := by
        rw [hsum_ind]
        have hR : (T : ℝ) ≤ 2 * ((Finset.univ.filter fun t : Fin T ↦
            (1 : ℝ) / 1000000 <
              filteredTopKMax wishCounterWeight ord 12
                (hashSlice (v t)) S).card : ℝ) := by
          exact_mod_cast hgt_ge
        linarith
      linarith
    have hmono : (prod_i.toOuterMeasure
        {v : Fin T → HashSeed i.1 7 | (1 : ℝ) / 1000000 <
          Cslib.median fun t ↦
            filteredTopKMax wishCounterWeight ord 12 (hashSlice (v t)) S}).toReal ≤
        (prod_i.toOuterMeasure
          {v : Fin T → HashSeed i.1 7 |
            (∑ _t : Fin T, ∑ p : HashSeed i.1 7, (p_i p).toReal * ind p) +
              (T : ℝ) * (1 / 4) ≤ ∑ t : Fin T, ind (v t)}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
    have hhoeff := pi_sum_ge_mean_add_card_mul (fun _ : Fin T ↦ p_i) (fun _ p ↦ ind p)
      (fun _ p _ ↦ by dsimp only [ind]; split_ifs <;> norm_num) (γ := 1 / 4) (by norm_num)
    simp only [Fintype.card_fin] at hhoeff
    have hexp_eq : -2 * (T : ℝ) * (1 / 4 : ℝ) ^ 2 = -(T : ℝ) / 8 := by ring
    rw [hexp_eq] at hhoeff
    exact hmono.trans hhoeff
  -- Whenever all levels `i ≥ 1` have `M_i ≤ 10⁻⁶`, `wishEstimate < p_S / 64`.
  let badLevels : Finset (Fin 8) := Finset.univ.filter fun i : Fin 8 ↦ 1 ≤ i.1
  have hsub_bad : {s : WishSample 7 T |
      securityPrice wishCounterWeight S / 64 ≤ wishEstimate wishCounterWeight ord 12 S s ∧
      wishEstimate wishCounterWeight ord 12 S s ≤ 64 * securityPrice wishCounterWeight S} ⊆
      ⋃ i ∈ badLevels,
        {s : WishSample 7 T | (1 : ℝ) / 1000000 < wishMedianS wishCounterWeight ord 12 S s i} := by
    intro s hs
    rw [Set.mem_ofPred_eq] at hs
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnone
    have hM_le : ∀ j : Fin 7, wishMedianS wishCounterWeight ord 12 S s j.succ ≤ 1 / 1000000 :=
      fun j ↦ hnone j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩)
    have hM_nonneg : ∀ i : Fin 8, 0 ≤ wishMedianS wishCounterWeight ord 12 S s i := fun i ↦ by
      unfold wishMedianS
      apply Cslib.le_median
      have hnn : ∀ t : Fin T, 0 ≤ filteredTopKMax wishCounterWeight ord 12 (hashSlice (s i t)) S :=
        fun t ↦ filteredTopKMax_nonneg (fun ω ↦ le_of_lt (wishCounterWeight_pos ω)) _ _ _ _
      rw [Finset.filter_true_of_mem fun t _ ↦ hnn t, Finset.card_univ, Fintype.card_fin]
      omega
    have hM'_nonneg : ∀ i : Fin 8, 0 ≤ wishMedianCompl wishCounterWeight ord 12 S s i := fun i ↦ by
      unfold wishMedianCompl
      apply Cslib.le_median
      have hnn : ∀ t : Fin T,
          0 ≤ filteredTopKMax wishCounterWeight ord 12 (hashSlice (s i t)) Sᶜ :=
        fun t ↦ filteredTopKMax_nonneg (fun ω ↦ le_of_lt (wishCounterWeight_pos ω)) _ _ _ _
      rw [Finset.filter_true_of_mem fun t _ ↦ hnn t, Finset.card_univ, Fintype.card_fin]
      omega
    have hN_nonneg : 0 ≤ wishEstN wishCounterWeight ord 12 S s := by
      unfold wishEstN
      exact add_nonneg (hM_nonneg 0)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM_nonneg j.succ) (by positivity))
    have hN_le : wishEstN wishCounterWeight ord 12 S s ≤ 127 / 1000000 := by
      unfold wishEstN
      rw [(hlevel0 s).1, zero_add]
      calc ∑ j : Fin 7, wishMedianS wishCounterWeight ord 12 S s j.succ * (2 : ℝ) ^ j.1
          ≤ ∑ j : Fin 7, ((1 : ℝ) / 1000000) * (2 : ℝ) ^ j.1 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hM_le j) (by positivity)
        _ = 127 / 1000000 := by simp [Fin.sum_univ_succ]; norm_num
    have hN'_ge : (2 : ℝ) ≤ wishEstN' wishCounterWeight ord 12 S s := by
      unfold wishEstN'
      rw [(hlevel0 s).2]
      have hsum_nn : 0 ≤ ∑ j : Fin 7,
          wishMedianCompl wishCounterWeight ord 12 S s j.succ * (2 : ℝ) ^ j.1 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM'_nonneg j.succ) (by positivity)
      linarith
    have hest_le : wishEstimate wishCounterWeight ord 12 S s ≤ 127 / 2000000 := by
      unfold wishEstimate
      have hdenom : (2 : ℝ) ≤ wishEstN wishCounterWeight ord 12 S s +
          wishEstN' wishCounterWeight ord 12 S s := by linarith
      calc wishEstN wishCounterWeight ord 12 S s /
              (wishEstN wishCounterWeight ord 12 S s + wishEstN' wishCounterWeight ord 12 S s)
          ≤ (127 / 1000000 : ℝ) / 2 :=
            div_le_div₀ (by norm_num) hN_le (by norm_num) hdenom
        _ = 127 / 2000000 := by norm_num
    have hpS := wishCounter_securityPrice_gt
    linarith [hs.1]
  unfold wishOutputPMF
  rw [PMF.toOuterMeasure_map_apply]
  change ((wishSamplePMF 7 T).toOuterMeasure
    {s : WishSample 7 T |
      securityPrice wishCounterWeight S / 64 ≤ wishEstimate wishCounterWeight ord 12 S s ∧
      wishEstimate wishCounterWeight ord 12 S s ≤ 64 * securityPrice wishCounterWeight S}).toReal <
    1 / 4
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top (wishSamplePMF 7 T) _)
    (MeasureTheory.measure_mono hsub_bad)
  have hunion := pmf_toOuterMeasure_biUnion_toReal_le (wishSamplePMF 7 T) badLevels
    (fun i ↦ {s | (1 : ℝ) / 1000000 < wishMedianS wishCounterWeight ord 12 S s i})
  have hsum_le : ∑ i ∈ badLevels, ((wishSamplePMF 7 T).toOuterMeasure
      {s | (1 : ℝ) / 1000000 < wishMedianS wishCounterWeight ord 12 S s i}).toReal ≤
      7 * Real.exp (-(T : ℝ) / 8) := by
    have hcard7 : badLevels.card = 7 := by decide
    calc ∑ i ∈ badLevels, ((wishSamplePMF 7 T).toOuterMeasure
            {s | (1 : ℝ) / 1000000 < wishMedianS wishCounterWeight ord 12 S s i}).toReal
        ≤ ∑ _i ∈ badLevels, Real.exp (-(T : ℝ) / 8) :=
          Finset.sum_le_sum fun i hi ↦ hlevel_tail i (Finset.mem_filter.mp hi).2
      _ = 7 * Real.exp (-(T : ℝ) / 8) := by
          rw [Finset.sum_const, hcard7, nsmul_eq_mul]; norm_num
  have hexp_lt : 7 * Real.exp (-(T : ℝ) / 8) < 1 / 4 := by
    have hTR : (2624 : ℝ) ≤ T := by exact_mod_cast hT_ge
    have hadd : 1 + (T : ℝ) / 8 ≤ Real.exp ((T : ℝ) / 8) := by
      linarith [Real.add_one_le_exp ((T : ℝ) / 8)]
    have hinv : Real.exp (-(T : ℝ) / 8) ≤ (1 + (T : ℝ) / 8)⁻¹ := by
      have : -(T : ℝ) / 8 = -((T : ℝ) / 8) := by ring
      rw [this, Real.exp_neg]
      exact inv_anti₀ (by linarith) hadd
    have hlt : (1 + (T : ℝ) / 8)⁻¹ < 1 / 28 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) (by linarith)
    linarith
  linarith

/-- Non-vacuity witness: the standing hypotheses of Appendix A (`IsTwoEventDisjunction`, strictly
positive CLUM-realizable weights, nonincreasing ordering, and `c ≥ 2`) are jointly inhabited. -/
theorem wish_standing_hypotheses_inhabited :
    ∃ (n : ℕ) (S : Finset (BitVecSpace n)) (w : BitVecSpace n → ℝ)
      (ord : Fin (2 ^ n) ≃ BitVecSpace n),
      IsTwoEventDisjunction S ∧ (∀ ω, 0 < w ω) ∧ IsDescendingOrder w ord := by
  let S := firstTwoOrSecurity 2 le_rfl
  let w : BitVecSpace 2 → ℝ := fun _ ↦ 1
  obtain ⟨ord, hord⟩ := exists_isDescendingOrder w
  exact ⟨2, S, w, ord, isTwoEventDisjunction_firstTwoOrSecurity le_rfl, fun _ ↦ one_pos, hord⟩

end WishAppendix

end Papers.arxiv_2510_12952
