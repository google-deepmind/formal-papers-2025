module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabi Biswas, Nipen Saikia, "Some New
   Congruences and Partition-Theoretic Interpretations for the Coefficients of Some
   Rogers-Ramanujan Type Identities", arXiv:2507.10020v1, https://arxiv.org/abs/2507.10020v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10020.Defs
public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.Partition.Restricted
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Partition-Theoretic Interpretations for `g_k(n)` and `h(n)` (`arXiv:2507.10020`)

Combinatorial interpretations of the coefficients $g_k(n)$ of $G_k(q)$ and $h(n)$ of $H(q)$ for
Sabi Biswas and Nipen Saikia, *Some New Congruences and Partition-Theoretic Interpretations for
the Coefficients of Some Rogers-Ramanujan Type Identities* (`arXiv:2507.10020`):

* **Restricted overpartitions and $g_k(n)$**: `restrictedOverpartitionCount`,
  `gkOverpartitionCount`, the bilateral product decomposition
  `gSeries_eq_ell_overpartition_quot` (`\eqref{r1}`), the generating series equality
  `powerSeriesMk_gkOverpartitionCount_eq_gSeries`, and `theorem_3_1` ($g_k(n)$ equals the number of
  overpartitions of $n$ into parts $\not\equiv 0 \pmod{2k}$ where parts $\equiv k \pmod{2k}$ have
  two colours).
* **Two-colour restricted partitions and $h(n)$**: `hPartitionCount`, the base-$q^8$ product
  splittings `ell_two_eq_tprod_mod_eight`, `ell_four_eq_tprod_mod_eight`, and
  `ell_one_eq_tprod_mod_eight` (`\eqref{c3}`–`\eqref{c5}`), the generating series equality
  `powerSeriesMk_hPartitionCount_eq_hSeries`, and `theorem_4_1` ($h(n)$ equals the number of
  partitions of $n$ into parts $\not\equiv 0 \pmod{8}$ where parts $\equiv 2, 6 \pmod{8}$ have
  one colour and parts $\equiv 1, 3, 4, 5, 7 \pmod{8}$ have two colours).

## Main declarations

* `Papers.arxiv_2507_10020.restrictedOverpartitionCount`,
  `Papers.arxiv_2507_10020.gkOverpartitionCount`,
  `Papers.arxiv_2507_10020.powerSeriesMk_gkOverpartitionCount_eq_gSeries`,
  `Papers.arxiv_2507_10020.gCoeff_eq_gkOverpartitionCount`,
  `Papers.arxiv_2507_10020.theorem_3_1`.
* `Papers.arxiv_2507_10020.hPartitionCount`,
  `Papers.arxiv_2507_10020.powerSeriesMk_hPartitionCount_eq_hSeries`,
  `Papers.arxiv_2507_10020.hCoeff_eq_hPartitionCount`,
  `Papers.arxiv_2507_10020.theorem_4_1`.

## Source correspondence

* Section 3, Theorem 3.1 (`\label{r1}`): `restrictedOverpartitionCount`, `gkOverpartitionCount`,
  `gSeries_eq_ell_overpartition_quot`, `powerSeriesMk_gkOverpartitionCount_eq_gSeries`,
  `gCoeff_eq_gkOverpartitionCount`, `theorem_3_1`.
* Section 4, Theorem 4.1 (`\label{c2}`–`\label{c5}`): `hPartitionCount`,
  `ell_two_eq_tprod_mod_eight`, `ell_four_eq_tprod_mod_eight`, `ell_one_eq_tprod_mod_eight`,
  `powerSeriesMk_hPartitionCount_eq_hSeries`, `hCoeff_eq_hPartitionCount`, `theorem_4_1`.
-/

@[expose] public section

open PowerSeries QAnalogue
open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

/-! ### Private Infinite-Product and Power-Series Helpers -/

section Helpers

private lemma expand_ell_eq {k m r : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hkm : k * m = r)
    (R : Type*) [CommRing R] :
    expand k hk (ell m hm R) = ell r hr R := by
  rw [expand_ell hk hm R]
  exact ell_congr (mul_ne_zero hk hm) hr hkm R

private lemma ringInverse_mul {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse a * Ring.inverse b := by
  have hmul : (a * b) * (Ring.inverse a * Ring.inverse b) = 1 := by
    calc (a * b) * (Ring.inverse a * Ring.inverse b)
        = (a * Ring.inverse a) * (b * Ring.inverse b) := by ring
      _ = 1 := by rw [Ring.mul_inverse_cancel _ ha, Ring.mul_inverse_cancel _ hb, mul_one]
  calc Ring.inverse (a * b)
      = Ring.inverse (a * b) * ((a * b) * (Ring.inverse a * Ring.inverse b)) := by
          rw [hmul, mul_one]
    _ = (Ring.inverse (a * b) * (a * b)) * (Ring.inverse a * Ring.inverse b) := by ring
    _ = Ring.inverse a * Ring.inverse b := by
          rw [Ring.inverse_mul_cancel _ (ha.mul hb), one_mul]

private lemma eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b
      = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private lemma expand_ringInverse {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0) {a : R⟦X⟧}
    (ha : IsUnit a) :
    expand k hk (Ring.inverse a) = Ring.inverse (expand k hk a) := by
  have he : IsUnit (expand k hk a) := (expand k hk).isUnit_map ha
  calc expand k hk (Ring.inverse a)
      = expand k hk (Ring.inverse a) * (expand k hk a * Ring.inverse (expand k hk a)) := by
          rw [Ring.mul_inverse_cancel _ he, mul_one]
    _ = expand k hk (Ring.inverse a * a) * Ring.inverse (expand k hk a) := by
          rw [map_mul, mul_assoc]
    _ = Ring.inverse (expand k hk a) := by
          rw [Ring.inverse_mul_cancel _ ha, map_one, one_mul]

private lemma tsum_X_pow_mul_eq_ringInverse {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {m : ℕ} (hm : m ≠ 0) :
    (∑' j : ℕ, (X : R⟦X⟧) ^ (m * j)) = Ring.inverse (1 - X ^ m : R⟦X⟧) := by
  symm
  refine eq_ringInverse_of_mul_eq_one (R := R) ?_
  simp_rw [pow_mul]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp [hm])

private lemma dvd_one_sub_X_pow_linear {R : Type*} [CommRing R] {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (c * i + b)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩

private lemma dvd_one_add_X_pow_linear {R : Type*} [CommRing R] {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ (c * i + b)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [add_sub_cancel_left]
    exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩

private lemma isUnit_tprod_of_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℕ → R⟦X⟧} (hf : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ f i - 1)
    (hcc : ∀ i, constantCoeff (f i) = 1) :
    IsUnit (∏' i : ℕ, f i) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
  choose B hB using hf
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n))
    fun n i hi ↦ hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [hp.tprod_eq, coeff_mk, coeff_zero_eq_constantCoeff, map_prod]
  rw [Finset.prod_eq_one fun i _ ↦ hcc i]
  exact isUnit_one

private lemma ringInverse_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℕ → R⟦X⟧} (hf : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ f i - 1)
    (hcc : ∀ i, constantCoeff (f i) = 1) :
    (∏' i : ℕ, Ring.inverse (f i)) = Ring.inverse (∏' i : ℕ, f i) := by
  have hu : ∀ i, IsUnit (f i) := fun i ↦
    isUnit_iff_constantCoeff.mpr (by rw [hcc i]; exact isUnit_one)
  have hfinv : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ Ring.inverse (f i) - 1 := by
    intro d
    obtain ⟨B, hB⟩ := hf d
    refine ⟨B, fun i hi ↦ ?_⟩
    have hid : Ring.inverse (f i) - 1 = -(f i - 1) * Ring.inverse (f i) := by
      calc Ring.inverse (f i) - 1
          = Ring.inverse (f i) - f i * Ring.inverse (f i) := by
              rw [Ring.mul_inverse_cancel _ (hu i)]
        _ = -(f i - 1) * Ring.inverse (f i) := by ring
    rw [hid]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (hB i hi)) _
  have hmul : (∏' i : ℕ, Ring.inverse (f i)) * (∏' i : ℕ, f i) = 1 := by
    rw [tprod_mul_tprod hfinv hf]
    have h1 : (fun i : ℕ ↦ Ring.inverse (f i) * f i) = fun _ ↦ (1 : R⟦X⟧) :=
      funext fun i ↦ Ring.inverse_mul_cancel _ (hu i)
    rw [h1, tprod_one]
  exact (eq_ringInverse_of_mul_eq_one hmul).symm

private lemma tprod_ite_eq_prod_filter {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {m : ℕ} (hm : m ≠ 0) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n r, P (m * n + r + 1) ↔ P (r + 1)) {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) :
    (∏' i : ℕ, if P (i + 1) then g i else 1) =
      ∏ r ∈ (Finset.range m).filter (fun r ↦ P (r + 1)), ∏' n : ℕ, g (m * n + r) := by
  have hg_ite : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (if P (i + 1) then g i else 1) - 1 := by
    intro d
    obtain ⟨B, hB⟩ := hg d
    refine ⟨B, fun i hi ↦ ?_⟩
    split_ifs
    · exact hB i hi
    · simp
  rw [tprod_eq_prod_range_tprod_mul_add (R := R) hm hg_ite]
  have hfactor : ∀ r : ℕ,
      (∏' n : ℕ, if P (m * n + r + 1) then g (m * n + r) else 1) =
        if P (r + 1) then ∏' n : ℕ, g (m * n + r) else 1 := by
    intro r
    by_cases hPr : P (r + 1)
    · have h1 : (fun n : ℕ ↦ if P (m * n + r + 1) then g (m * n + r) else 1) =
          fun n : ℕ ↦ g (m * n + r) := by
        funext n
        have hPn : P (m * n + r + 1) := (hP n r).mpr hPr
        simp only [hPn, ↓reduceIte]
      rw [h1]
      simp only [hPr, ↓reduceIte]
    · have h1 : (fun n : ℕ ↦ if P (m * n + r + 1) then g (m * n + r) else 1) =
          fun _ : ℕ ↦ (1 : R⟦X⟧) := by
        funext n
        have hPn : ¬ P (m * n + r + 1) := mt (hP n r).mp hPr
        simp only [hPn, ↓reduceIte]
      rw [h1, tprod_one]
      simp only [hPr, ↓reduceIte]
  simp_rw [hfactor]
  rw [← Finset.prod_filter]

private lemma powerSeriesMk_mul_three {a b c : ℕ → ℕ} :
    PowerSeries.mk (fun n ↦ (a n : ℤ)) *
      (PowerSeries.mk (fun n ↦ (b n : ℤ)) * PowerSeries.mk (fun n ↦ (c n : ℤ))) =
      PowerSeries.mk fun n ↦
        ((∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.2, a x.1 * b y.1 * c y.2 : ℕ) :
          ℤ) := by
  ext n
  rw [coeff_mul, coeff_mk, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_mk, coeff_mul, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [coeff_mk, Nat.cast_mul]
  ring

end Helpers

/-! ### Overpartition Interpretation of `g_k(n)` (`\eqref{r1}`) -/

section OverpartitionInterpretation

/-- Number of overpartitions of `n` whose parts all satisfy `P`. -/
def restrictedOverpartitionCount (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  ((Nat.Partition.overpartitions n).filter fun op ↦ ∀ a ∈ op.1.parts, P a).card

lemma restrictedOverpartitionCount_def (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    restrictedOverpartitionCount P n =
      ((Nat.Partition.overpartitions n).filter fun op ↦ ∀ a ∈ op.1.parts, P a).card := rfl

@[simp, grind =] lemma restrictedOverpartitionCount_zero (P : ℕ → Prop) [DecidablePred P] :
    restrictedOverpartitionCount P 0 = 1 := by
  rw [restrictedOverpartitionCount_def, Finset.card_eq_one]
  refine ⟨(default, ∅), ?_⟩
  ext ⟨p, S⟩
  simp only [Finset.mem_filter, Nat.Partition.mem_overpartitions,
    Nat.Partition.isOverpartition_iff, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨hS, _⟩ ↦ ⟨Subsingleton.elim p default, ?_⟩, ?_⟩
  · ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    have := hS ha
    simp at this
  · rintro ⟨rfl, rfl⟩
    refine ⟨Finset.empty_subset _, fun a ha ↦ ?_⟩
    simp at ha

/-- Fiberwise expression for `restrictedOverpartitionCount P n` over `Nat.Partition n`. -/
theorem restrictedOverpartitionCount_eq_sum_two_pow (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    restrictedOverpartitionCount P n =
      ∑ p : Nat.Partition n, if ∀ a ∈ p.parts, P a then 2 ^ p.parts.toFinset.card else 0 := by
  rw [restrictedOverpartitionCount_def]
  have hcard :
      ((Nat.Partition.overpartitions n).filter fun op ↦ ∀ a ∈ op.1.parts, P a).card =
        ((Finset.univ.filter fun p : Nat.Partition n ↦ ∀ a ∈ p.parts, P a).sigma
          fun p ↦ p.parts.toFinset.powerset).card := by
    refine Finset.card_bij (fun op _ ↦ ⟨op.1, op.2⟩) (fun op hop ↦ ?_)
      (fun op₁ _ op₂ _ h ↦ Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
      (fun x hx ↦ ?_)
    · rw [Finset.mem_filter, Nat.Partition.mem_overpartitions,
        Nat.Partition.isOverpartition_iff] at hop
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨⟨Finset.mem_univ _, hop.2⟩, hop.1⟩
    · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx
      refine ⟨(x.1, x.2), ?_, rfl⟩
      rw [Finset.mem_filter, Nat.Partition.mem_overpartitions, Nat.Partition.isOverpartition_iff]
      exact ⟨hx.2, hx.1.2⟩
  rw [hcard, Finset.card_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · exact Finset.card_powerset _
  · rfl

private lemma finsupp_prod_ite_two_eq (P : ℕ → Prop) [DecidablePred P] {n : ℕ}
    (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (fun a _ ↦ if P a then (2 : ℤ) else 0) =
      ((if ∀ a ∈ p.parts, P a then 2 ^ p.parts.toFinset.card else 0 : ℕ) : ℤ) := by
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  by_cases hp : ∀ a ∈ p.parts, P a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, Nat.cast_pow, Nat.cast_ofNat]
    have hprod : ∏ a ∈ p.parts.toFinset, (if P a then (2 : ℤ) else 0) =
        ∏ _a ∈ p.parts.toFinset, (2 : ℤ) :=
      Finset.prod_congr rfl fun a ha ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (hp a (Multiset.mem_toFinset.mp ha)) h
    rw [hprod, Finset.prod_const]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, Nat.cast_zero]
    push Not at hp
    obtain ⟨a, ha, hna⟩ := hp
    refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr ha) ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hna

/-- Generating series of `restrictedOverpartitionCount P` via `Nat.Partition.genFun`. -/
theorem powerSeriesMk_restrictedOverpartitionCount_eq_genFun
    (P : ℕ → Prop) [DecidablePred P] :
    PowerSeries.mk (fun n ↦ (restrictedOverpartitionCount P n : ℤ)) =
      Nat.Partition.genFun (fun a _ ↦ if P a then (2 : ℤ) else 0) := by
  ext n
  rw [coeff_mk, Nat.Partition.coeff_genFun, restrictedOverpartitionCount_eq_sum_two_pow,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ (finsupp_prod_ite_two_eq P p).symm

/-- Infinite product representation of the generating series of `restrictedOverpartitionCount P`:
`∑_{n ≥ 0} c_P(n) X^n = ∏'_{i ≥ 0} (if P(i+1) then (1 + X^{i+1}) / (1 - X^{i+1}) else 1)`. -/
theorem powerSeriesMk_restrictedOverpartitionCount_eq_tprod
    (P : ℕ → Prop) [DecidablePred P] :
    PowerSeries.mk (fun n ↦ (restrictedOverpartitionCount P n : ℤ)) =
      ∏' i : ℕ, if P (i + 1) then
        (1 + (X : ℤ⟦X⟧) ^ (i + 1)) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1))
      else 1 := by
  rw [powerSeriesMk_restrictedOverpartitionCount_eq_genFun P,
    (Nat.Partition.hasProd_genFun (R := ℤ) (fun a _ ↦ if P a then (2 : ℤ) else 0)).tprod_eq.symm]
  congr 1
  funext i
  by_cases hP : P (i + 1)
  · simp only [hP, ↓reduceIte]
    have hs : Summable fun j : ℕ ↦ (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) := by
      apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
      refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n, ?_⟩
      intro m hm
      rw [order_X_pow]
      norm_cast
      have := Nat.le_mul_of_pos_left (m + 1) (show 0 < i + 1 by omega)
      omega
    have hsum_full : (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) =
        1 + ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) := by
      rw [tsum_eq_zero_add' (f := fun j : ℕ ↦ (X : ℤ⟦X⟧) ^ ((i + 1) * j)) hs,
        Nat.mul_zero, pow_zero]
    have hinv := tsum_X_pow_mul_eq_ringInverse (R := ℤ) (Nat.succ_ne_zero i)
    have htsum_sub : (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
        Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1 := by
      calc (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))
          = (1 + ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) - 1 := by ring
        _ = (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) - 1 := by rw [← hsum_full]
        _ = Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1 := by rw [hinv]
    have hsmul : (∑' j : ℕ, (2 : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
        2 * ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) := by
      have hadd : (fun j : ℕ ↦ (2 : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
          fun j : ℕ ↦ (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) + (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) := by
        funext j; exact two_zsmul _
      rw [hadd, hs.tsum_add hs, two_mul]
    have hu : IsUnit (1 - (X : ℤ⟦X⟧) ^ (i + 1)) :=
      isUnit_iff_constantCoeff.mpr (by simp)
    calc 1 + ∑' j : ℕ, (2 : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))
        = 1 + 2 * (Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1) := by rw [hsmul, htsum_sub]
      _ = 2 * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) -
            (1 - (X : ℤ⟦X⟧) ^ (i + 1)) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
            rw [Ring.mul_inverse_cancel _ hu]; ring
      _ = (1 + (X : ℤ⟦X⟧) ^ (i + 1)) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by ring
  · simp only [hP, ↓reduceIte]
    rw [congrArg tsum (funext fun _ ↦ show _ = (0 : ℤ⟦X⟧) by ext d; simp), tsum_zero, add_zero]

/-- Number of overpartitions of `n` into parts not divisible by `2 * k` where parts congruent to
`k (mod 2 * k)` have two colours. -/
def gkOverpartitionCount (k n : ℕ) : ℕ :=
  ∑ x ∈ Finset.antidiagonal n,
    restrictedOverpartitionCount (fun a ↦ ¬ (2 * k ∣ a)) x.1 *
      restrictedOverpartitionCount (fun a ↦ a % (2 * k) = k) x.2

lemma gkOverpartitionCount_def (k n : ℕ) :
    gkOverpartitionCount k n =
      ∑ x ∈ Finset.antidiagonal n,
        restrictedOverpartitionCount (fun a ↦ ¬ (2 * k ∣ a)) x.1 *
          restrictedOverpartitionCount (fun a ↦ a % (2 * k) = k) x.2 := rfl

@[simp, grind =] lemma gkOverpartitionCount_zero (k : ℕ) :
    gkOverpartitionCount k 0 = 1 := by
  simp [gkOverpartitionCount_def]

/-- Bilateral product representation of $G_k(q)$ (`\eqref{r1}`):
$G_k(q) = \frac{(-q; q)_\infty (-q^k; q^{2k})_\infty (q^{2k}; q^{2k})_\infty}
{(q; q)_\infty (q^k; q^{2k})_\infty (-q^{2k}; q^{2k})_\infty}$. -/
theorem gSeries_eq_ell_overpartition_quot (k : ℕ) (hk : k ≠ 0) :
    gSeries k hk =
      (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
        ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * n + k))) *
          Ring.inverse (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * k * n + k))) *
          (ell (2 * k) (mul_ne_zero (NeZero.ne 2) hk) ℤ *
            Ring.inverse (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1)))))) := by
  have hk2 : 2 * k ≠ 0 := mul_ne_zero (NeZero.ne 2) hk
  have hk4 : 4 * k ≠ 0 := mul_ne_zero (NeZero.ne 4) hk
  have hphi : expand k hk (ramanujanPhi ℤ) =
      ell (2 * k) hk2 ℤ ^ 5 *
        Ring.inverse (ell k hk ℤ ^ 2) * Ring.inverse (ell (4 * k) hk4 ℤ ^ 2) := by
    rw [ramanujanPhi_eq_ell_quot, map_mul, map_mul, map_pow,
      expand_ell_eq (m := 2) hk (NeZero.ne 2) hk2 (by ring) ℤ,
      expand_ringInverse hk ((isUnit_ell 1 one_ne_zero ℤ).pow 2),
      expand_ringInverse hk ((isUnit_ell 4 (NeZero.ne 4) ℤ).pow 2),
      map_pow, map_pow,
      expand_ell_eq (m := 1) hk one_ne_zero hk (mul_one k) ℤ,
      expand_ell_eq (m := 4) hk (NeZero.ne 4) hk4 (by ring) ℤ]
  have hadd_odd : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * n + k))) =
      ell (2 * k) hk2 ℤ ^ 2 * Ring.inverse (ell k hk ℤ) * Ring.inverse (ell (4 * k) hk4 ℤ) := by
    have h := congrArg (expand k hk) (tprod_one_add_odd_eq_ell_quot (R := ℤ))
    have hm : Multipliable fun n : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (2 * n + 1) :=
      (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [add_sub_cancel_left]; refine pow_dvd_pow (X : ℤ⟦X⟧) ?_
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
    rw [expand_tprod hm, map_mul, map_mul, map_pow,
      expand_ell_eq (m := 2) hk (NeZero.ne 2) hk2 (by ring) ℤ,
      expand_ringInverse hk (isUnit_ell 1 one_ne_zero ℤ),
      expand_ringInverse hk (isUnit_ell 4 (NeZero.ne 4) ℤ),
      expand_ell_eq (m := 1) hk one_ne_zero hk (mul_one k) ℤ,
      expand_ell_eq (m := 4) hk (NeZero.ne 4) hk4 (by ring) ℤ] at h
    have h1 : (∏' n : ℕ, expand k hk (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * n + k)) := by
      congr 1; funext n; rw [map_add, map_one, map_pow, expand_X, ← pow_mul]; congr 2; ring
    rwa [h1] at h
  have hsub_odd : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * k * n + k))) =
      ell k hk ℤ * Ring.inverse (ell (2 * k) hk2 ℤ) := by
    have h := congrArg (expand k hk) (tprod_one_sub_odd_eq_ell_quot (R := ℤ))
    have hm : Multipliable fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * n + 1) :=
      (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) ?_)
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
    rw [expand_tprod hm, map_mul,
      expand_ell_eq (m := 1) hk one_ne_zero hk (mul_one k) ℤ,
      expand_ringInverse hk (isUnit_ell 2 (NeZero.ne 2) ℤ),
      expand_ell_eq (m := 2) hk (NeZero.ne 2) hk2 (by ring) ℤ] at h
    have h1 : (∏' n : ℕ, expand k hk (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * k * n + k)) := by
      congr 1; funext n; rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; ring
    rwa [h1] at h
  have hadd_even : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1)))) * ell (2 * k) hk2 ℤ =
      ell (4 * k) hk4 ℤ := by
    have h := congrArg (expand (2 * k) hk2) (tprod_one_add_succ_mul_pentagonalSeries (R := ℤ))
    have hm : Multipliable fun n : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (n + 1) :=
      (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [add_sub_cancel_left]; refine pow_dvd_pow (X : ℤ⟦X⟧) ?_
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
    rw [map_mul, expand_tprod hm, ← ell_one ℤ,
      expand_ell_eq (m := 1) hk2 one_ne_zero hk2 (mul_one _) ℤ,
      expand_ell_eq (m := 1) (NeZero.ne 2) one_ne_zero (NeZero.ne 2) (mul_one 2) ℤ,
      expand_ell_eq (m := 2) hk2 (NeZero.ne 2) hk4 (by ring) ℤ] at h
    have h1 : (∏' n : ℕ, expand (2 * k) hk2 (1 + (X : ℤ⟦X⟧) ^ (n + 1))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1))) := by
      congr 1; funext n; rw [map_add, map_one, map_pow, expand_X, ← pow_mul]
    rwa [h1] at h
  have hu_k := isUnit_ell k hk ℤ
  have hu_2k := isUnit_ell (2 * k) hk2 ℤ
  have hu_4k := isUnit_ell (4 * k) hk4 ℤ
  have hinv_sub : Ring.inverse (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * k * n + k))) =
      ell (2 * k) hk2 ℤ * Ring.inverse (ell k hk ℤ) := by
    have hu_inv_2k : IsUnit (Ring.inverse (ell (2 * k) hk2 ℤ)) :=
      .of_mul_eq_one _ (Ring.inverse_mul_cancel _ hu_2k)
    rw [hsub_odd, ringInverse_mul hu_k hu_inv_2k]
    have hinv2 : Ring.inverse (Ring.inverse (ell (2 * k) hk2 ℤ)) = ell (2 * k) hk2 ℤ :=
      eq_ringInverse_of_mul_eq_one (Ring.mul_inverse_cancel _ hu_2k)
    rw [hinv2, mul_comm]
  have hinv_even : Ring.inverse (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1)))) =
      ell (2 * k) hk2 ℤ * Ring.inverse (ell (4 * k) hk4 ℤ) := by
    refine eq_ringInverse_of_mul_eq_one (R := ℤ) ?_
    calc (ell (2 * k) hk2 ℤ * Ring.inverse (ell (4 * k) hk4 ℤ)) *
          (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1))))
        = ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1)))) * ell (2 * k) hk2 ℤ) *
            Ring.inverse (ell (4 * k) hk4 ℤ) := by ring
      _ = 1 := by rw [hadd_even, Ring.mul_inverse_cancel _ hu_4k]
  have hg_def : gSeries k hk =
      (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
        expand k hk (ramanujanPhi ℤ) := rfl
  rw [hg_def, hphi, hadd_odd, hinv_sub, hinv_even]
  have hsq_k : Ring.inverse (ell k hk ℤ) * Ring.inverse (ell k hk ℤ) =
      Ring.inverse (ell k hk ℤ ^ 2) := by
    rw [sq, ringInverse_mul hu_k hu_k]
  have hsq_4k : Ring.inverse (ell (4 * k) hk4 ℤ) * Ring.inverse (ell (4 * k) hk4 ℤ) =
      Ring.inverse (ell (4 * k) hk4 ℤ ^ 2) := by
    rw [sq, ringInverse_mul hu_4k hu_4k]
  calc (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
        (ell (2 * k) hk2 ℤ ^ 5 * Ring.inverse (ell k hk ℤ ^ 2) *
          Ring.inverse (ell (4 * k) hk4 ℤ ^ 2))
      = (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
          (ell (2 * k) hk2 ℤ ^ 5 *
            (Ring.inverse (ell k hk ℤ) * Ring.inverse (ell k hk ℤ)) *
            (Ring.inverse (ell (4 * k) hk4 ℤ) * Ring.inverse (ell (4 * k) hk4 ℤ))) := by
            rw [hsq_k, hsq_4k]
    _ = (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
          ((ell (2 * k) hk2 ℤ ^ 2 * Ring.inverse (ell k hk ℤ) *
              Ring.inverse (ell (4 * k) hk4 ℤ)) *
            (ell (2 * k) hk2 ℤ * Ring.inverse (ell k hk ℤ)) *
            (ell (2 * k) hk2 ℤ * (ell (2 * k) hk2 ℤ * Ring.inverse (ell (4 * k) hk4 ℤ)))) := by
            ring

/-- Generating series identity for `gkOverpartitionCount k` (`\eqref{r1}`):
$\sum_{n=0}^\infty g_k(n) X^n = G_k(X)$ in `ℤ⟦X⟧` for every $k \ne 0$. -/
theorem powerSeriesMk_gkOverpartitionCount_eq_gSeries (k : ℕ) (hk : k ≠ 0) :
    PowerSeries.mk (fun n ↦ (gkOverpartitionCount k n : ℤ)) = gSeries k hk := by
  have hk2 : 2 * k ≠ 0 := mul_ne_zero (NeZero.ne 2) hk
  have hk2_pos : 0 < 2 * k := Nat.pos_of_ne_zero hk2
  have hmk : PowerSeries.mk (fun n ↦ (gkOverpartitionCount k n : ℤ)) =
      PowerSeries.mk (fun n ↦ (restrictedOverpartitionCount (fun a ↦ ¬ (2 * k ∣ a)) n : ℤ)) *
        PowerSeries.mk
          (fun n ↦ (restrictedOverpartitionCount (fun a ↦ a % (2 * k) = k) n : ℤ)) := by
    ext n
    rw [coeff_mk, coeff_mul, gkOverpartitionCount_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [coeff_mk]
  let g : ℕ → ℤ⟦X⟧ := fun i ↦
    (1 + (X : ℤ⟦X⟧) ^ (i + 1)) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1))
  have hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1 := by
    intro d
    refine ⟨d + 1, fun i hi ↦ ?_⟩
    have hu : IsUnit (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := isUnit_iff_constantCoeff.mpr (by simp)
    have hdiff : g i - 1 = 2 * (X : ℤ⟦X⟧) ^ (i + 1) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
      calc g i - 1
          = (1 + (X : ℤ⟦X⟧) ^ (i + 1)) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) -
              (1 - (X : ℤ⟦X⟧) ^ (i + 1)) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
                rw [Ring.mul_inverse_cancel _ hu]
        _ = 2 * (X : ℤ⟦X⟧) ^ (i + 1) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by ring
    rw [hdiff]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _) _
  have hfull : (∏' i : ℕ, g i) =
      (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) := by
    have hadd_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + (X : ℤ⟦X⟧) ^ (i + 1)) - 1 := by
      simpa only [one_mul] using dvd_one_add_X_pow_linear (R := ℤ) one_ne_zero 1
    have hsub_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1 := by
      simpa only [one_mul] using dvd_one_sub_X_pow_linear (R := ℤ) one_ne_zero 1
    have hinv_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
        X ^ (d + 1) ∣ Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1 := by
      intro d
      obtain ⟨B, hB⟩ := hsub_dvd d
      refine ⟨B, fun i hi ↦ ?_⟩
      have hu : IsUnit (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := isUnit_iff_constantCoeff.mpr (by simp)
      have hid : Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1 =
          -((1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
        calc Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1
            = Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) -
                (1 - (X : ℤ⟦X⟧) ^ (i + 1)) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
                  rw [Ring.mul_inverse_cancel _ hu]
          _ = -((1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1) *
                Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by ring
      rw [hid]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr (hB i hi)) _
    rw [← tprod_mul_tprod hadd_dvd hinv_dvd,
      ringInverse_tprod hsub_dvd (fun i ↦ by simp),
      ell_eq_tprod 1 one_ne_zero]
    simp only [one_mul]
  have hpart1 :
      PowerSeries.mk (fun n ↦ (restrictedOverpartitionCount (fun a ↦ ¬ (2 * k ∣ a)) n : ℤ)) *
        (∏' n : ℕ, g (2 * k * n + (2 * k - 1))) =
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) := by
    have h_not_dvd :
        PowerSeries.mk (fun n ↦ (restrictedOverpartitionCount (fun a ↦ ¬ (2 * k ∣ a)) n : ℤ)) =
          ∏ r ∈ (Finset.range (2 * k)).erase (2 * k - 1), ∏' n : ℕ, g (2 * k * n + r) := by
      rw [powerSeriesMk_restrictedOverpartitionCount_eq_tprod]
      have hsplit := tprod_ite_eq_prod_filter (R := ℤ) hk2 (fun a ↦ ¬ (2 * k ∣ a))
        (fun n r ↦ by
          refine not_iff_not.mpr ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
          · have hle : 2 * k * n ≤ 2 * k * q := by omega
            refine ⟨q - n, ?_⟩
            calc r + 1 = 2 * k * q - 2 * k * n := by omega
              _ = 2 * k * (q - n) := (Nat.mul_sub _ _ _).symm
          · refine ⟨n + q, ?_⟩
            rw [Nat.mul_add]; omega) hg
      rw [hsplit]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, ne_eq]
      refine ⟨fun ⟨hr, hndvd⟩ ↦ ⟨fun hreq ↦ hndvd ⟨1, by omega⟩, hr⟩, fun ⟨hne, hr⟩ ↦ ⟨hr, ?_⟩⟩
      rintro ⟨q, hq⟩
      rcases q with _ | q
      · omega
      · rcases q with _ | q
        · omega
        · have hge : 2 * k * 2 ≤ 2 * k * (q + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
    rw [h_not_dvd, mul_comm,
      Finset.mul_prod_erase (Finset.range (2 * k)) (fun r ↦ ∏' n : ℕ, g (2 * k * n + r))
        (Finset.mem_range.mpr (by omega)),
      ← tprod_eq_prod_range_tprod_mul_add (R := ℤ) hk2 hg, hfull]
  have hpart2 :
      PowerSeries.mk (fun n ↦ (restrictedOverpartitionCount (fun a ↦ a % (2 * k) = k) n : ℤ)) =
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * n + k))) *
          Ring.inverse (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * k * n + k))) := by
    rw [powerSeriesMk_restrictedOverpartitionCount_eq_tprod]
    have hsplit := tprod_ite_eq_prod_filter (R := ℤ) hk2 (fun a ↦ a % (2 * k) = k)
      (fun n r ↦ by
        have : 2 * k * n + r + 1 = 2 * k * n + (r + 1) := by omega
        rw [this, Nat.mul_add_mod]) hg
    have hfilt : (Finset.range (2 * k)).filter (fun r ↦ (r + 1) % (2 * k) = k) = {k - 1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨hr, hmod⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with h1 | h1
        · have h1' : r + 1 = 2 * k := h1
          rw [h1', Nat.mod_self] at hmod; omega
        · rw [Nat.mod_eq_of_lt h1] at hmod; omega
      · rintro rfl; refine ⟨by omega, ?_⟩
        rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hsplit, hfilt, Finset.prod_singleton]
    have hadd_k : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + (X : ℤ⟦X⟧) ^ (2 * k * i + k)) - 1 :=
      dvd_one_add_X_pow_linear (R := ℤ) hk2 k
    have hsub_k : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) - 1 :=
      dvd_one_sub_X_pow_linear (R := ℤ) hk2 k
    have hinv_k : ∀ d, ∃ B, ∀ i, B ≤ i →
        X ^ (d + 1) ∣ Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) - 1 := by
      intro d
      obtain ⟨B, hB⟩ := hsub_k d
      refine ⟨B, fun i hi ↦ ?_⟩
      have hu : IsUnit (1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) :=
        isUnit_iff_constantCoeff.mpr (by simp [hk])
      have hid : Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) - 1 =
          -((1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) - 1) *
            Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) := by
        calc Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) - 1
            = Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) -
                (1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) *
                  Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) := by
                    rw [Ring.mul_inverse_cancel _ hu]
          _ = -((1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) - 1) *
                Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * i + k)) := by ring
      rw [hid]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr (hB i hi)) _
    have hidx : (fun n : ℕ ↦ g (2 * k * n + (k - 1))) =
        fun n : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (2 * k * n + k)) *
          Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * n + k)) := by
      funext n
      have heq : 2 * k * n + (k - 1) + 1 = 2 * k * n + k := by omega
      simp only [g, heq]
    rw [hidx, ← tprod_mul_tprod hadd_k hinv_k, ringInverse_tprod hsub_k (fun i ↦ by simp [hk])]
  have hadd_2k : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦ by
      have := Nat.le_mul_of_pos_left (i + 1) hk2_pos
      rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)⟩
  have hsub_2k : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦ by
      have := Nat.le_mul_of_pos_left (i + 1) hk2_pos
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩
  have hlast : (∏' n : ℕ, g (2 * k * n + (2 * k - 1))) =
      (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1)))) *
        Ring.inverse (ell (2 * k) hk2 ℤ) := by
    have hinv_2k : ∀ d, ∃ B, ∀ i, B ≤ i →
        X ^ (d + 1) ∣ Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) - 1 := by
      intro d
      obtain ⟨B, hB⟩ := hsub_2k d
      refine ⟨B, fun i hi ↦ ?_⟩
      have hu : IsUnit (1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) :=
        isUnit_iff_constantCoeff.mpr (by simp [hk2])
      have hid : Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) - 1 =
          -((1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) - 1) *
            Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) := by
        calc Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) - 1
            = Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) -
                (1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) *
                  Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) := by
                    rw [Ring.mul_inverse_cancel _ hu]
          _ = -((1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) - 1) *
                Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * (i + 1))) := by ring
      rw [hid]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr (hB i hi)) _
    have hidx : (fun n : ℕ ↦ g (2 * k * n + (2 * k - 1))) =
        fun n : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1))) *
          Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (2 * k * (n + 1))) := by
      funext n
      have heq : 2 * k * n + (2 * k - 1) + 1 = 2 * k * (n + 1) := by
        calc 2 * k * n + (2 * k - 1) + 1 = 2 * k * n + 2 * k := by omega
          _ = 2 * k * (n + 1) := by ring
      simp only [g, heq]
    rw [hidx, ← tprod_mul_tprod hadd_2k hinv_2k,
      ringInverse_tprod hsub_2k (fun i ↦ by simp [hk2]),
      ell_eq_tprod (2 * k) hk2]
  have hu_add : IsUnit (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1)))) :=
    isUnit_tprod_of_dvd hadd_2k (fun i ↦ by simp [hk2])
  have hu_2k := isUnit_ell (2 * k) hk2 ℤ
  have hpart1_solved :
      PowerSeries.mk (fun n ↦ (restrictedOverpartitionCount (fun a ↦ ¬ (2 * k ∣ a)) n : ℤ)) =
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
          (ell (2 * k) hk2 ℤ * Ring.inverse (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1))))) := by
    have h1 :
        PowerSeries.mk (fun n ↦ (restrictedOverpartitionCount (fun a ↦ ¬ (2 * k ∣ a)) n : ℤ)) *
          ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1)))) * Ring.inverse (ell (2 * k) hk2 ℤ)) =
          (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) := by
      rwa [hlast] at hpart1
    calc PowerSeries.mk (fun n ↦ (restrictedOverpartitionCount (fun a ↦ ¬ (2 * k ∣ a)) n : ℤ))
        = PowerSeries.mk
              (fun n ↦ (restrictedOverpartitionCount (fun a ↦ ¬ (2 * k ∣ a)) n : ℤ)) *
            ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1)))) *
              Ring.inverse (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1))))) *
            (Ring.inverse (ell (2 * k) hk2 ℤ) * ell (2 * k) hk2 ℤ) := by
            rw [Ring.mul_inverse_cancel _ hu_add, Ring.inverse_mul_cancel _ hu_2k, mul_one, mul_one]
      _ = (PowerSeries.mk
              (fun n ↦ (restrictedOverpartitionCount (fun a ↦ ¬ (2 * k ∣ a)) n : ℤ)) *
            ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1)))) *
              Ring.inverse (ell (2 * k) hk2 ℤ))) *
            (ell (2 * k) hk2 ℤ *
              Ring.inverse (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1))))) := by ring
      _ = (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
            (ell (2 * k) hk2 ℤ *
              Ring.inverse (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * k * (n + 1))))) := by rw [h1]
  rw [hmk, hpart1_solved, hpart2, gSeries_eq_ell_overpartition_quot k hk]
  ring

/-- Equality `gCoeff k hk n = (gkOverpartitionCount k n : ℤ)` for all $n \in \mathbb{N}$ and
$k \ne 0$. -/
theorem gCoeff_eq_gkOverpartitionCount (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    gCoeff k hk n = (gkOverpartitionCount k n : ℤ) := by
  rw [gCoeff_def, ← powerSeriesMk_gkOverpartitionCount_eq_gSeries k hk, coeff_mk]

/-- Partition-theoretic interpretation of $g_k(n)$ (`\eqref{gk}`): for all $n \in \mathbb{N}$
(in particular every positive integer $n$) and $k \ne 0$, $g_k(n)$ is the number of overpartitions
of $n$ into parts not divisible by $2k$ where parts congruent to $k \pmod{2k}$ have two colours.
-/
theorem theorem_3_1 (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    gCoeff k hk n = (gkOverpartitionCount k n : ℤ) :=
  gCoeff_eq_gkOverpartitionCount k hk n

end OverpartitionInterpretation

/-! ### Partition-Theoretic Interpretation of `h(n)` (`\eqref{c1}`–`\eqref{c5}`) -/

section HPartitionInterpretation

/-- Number of partitions of `n` into parts not congruent to `0 (mod 8)` where parts congruent to
`2, 6 (mod 8)` have one colour and parts congruent to `1, 3, 4, 5, 7 (mod 8)` have two colours. -/
noncomputable def hPartitionCount (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.2,
    Nat.Partition.restrictedCount {a : ℕ | a % 8 = 2 ∨ a % 8 = 6} x.1 *
      Nat.Partition.restrictedCount {a : ℕ | a % 8 ∈ ({1, 3, 4, 5, 7} : Finset ℕ)} y.1 *
      Nat.Partition.restrictedCount {a : ℕ | a % 8 ∈ ({1, 3, 4, 5, 7} : Finset ℕ)} y.2

lemma hPartitionCount_def (n : ℕ) :
    hPartitionCount n =
      ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.2,
        Nat.Partition.restrictedCount {a : ℕ | a % 8 = 2 ∨ a % 8 = 6} x.1 *
          Nat.Partition.restrictedCount {a : ℕ | a % 8 ∈ ({1, 3, 4, 5, 7} : Finset ℕ)} y.1 *
          Nat.Partition.restrictedCount {a : ℕ | a % 8 ∈ ({1, 3, 4, 5, 7} : Finset ℕ)} y.2 := rfl

@[simp, grind =] lemma hPartitionCount_zero : hPartitionCount 0 = 1 := by
  simp [hPartitionCount_def]

/-- Infinite product representation of the generating series of
`Nat.Partition.restrictedCount {a | P a}` via
`Nat.Partition.hasProd_powerSeriesMk_card_restricted`. -/
theorem powerSeriesMk_restrictedCount_eq_tprod (P : ℕ → Prop) [DecidablePred P] :
    PowerSeries.mk (fun n ↦ (Nat.Partition.restrictedCount {a : ℕ | P a} n : ℤ)) =
      ∏' i : ℕ, if P (i + 1) then Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) else 1 := by
  have hmk : PowerSeries.mk (fun n ↦ (Nat.Partition.restrictedCount {a : ℕ | P a} n : ℤ)) =
      PowerSeries.mk (fun n ↦ ((Nat.Partition.restricted n P).card : ℤ)) := by
    ext n
    simp [Nat.Partition.restrictedCount_eq_card_restricted]
  rw [hmk, (Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ P).tprod_eq.symm]
  congr 1
  funext i
  by_cases hP : P (i + 1)
  · simp only [hP, ↓reduceIte]
    exact tsum_X_pow_mul_eq_ringInverse (R := ℤ) (Nat.succ_ne_zero i)
  · simp only [hP, ↓reduceIte]

/-- Base-$q^8$ splitting of $\ell_2 = (q^2; q^2)_\infty$ (`\eqref{c3}`):
$\ell_2 = (q^2, q^4, q^6, q^8; q^8)_\infty$. -/
theorem ell_two_eq_tprod_mod_eight :
    ell 2 (NeZero.ne 2) ℤ =
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 2))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 4))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 6))) *
        ell 8 (NeZero.ne 8) ℤ := by
  rw [ell_eq_tprod 2 (NeZero.ne 2),
    tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 4)
      (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1)))
      (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩),
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  have h0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (4 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 2)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (4 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 4)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (4 * n + 2 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 6)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (4 * n + 3 + 1)))) =
      ell 8 (NeZero.ne 8) ℤ := by
    rw [ell_eq_tprod 8 (NeZero.ne 8)]
    exact congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  rw [h0, h1, h2, h3]

/-- Base-$q^8$ splitting of $\ell_4 = (q^4; q^4)_\infty$ (`\eqref{c4}`):
$\ell_4 = (q^4, q^8; q^8)_\infty$. -/
theorem ell_four_eq_tprod_mod_eight :
    ell 4 (NeZero.ne 4) ℤ =
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 4))) * ell 8 (NeZero.ne 8) ℤ := by
  rw [ell_eq_tprod 4 (NeZero.ne 4),
    tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 2)
      (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1)))
      (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩),
    Finset.prod_range_succ, Finset.prod_range_one]
  have h0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * (2 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 4)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * (2 * n + 1 + 1)))) =
      ell 8 (NeZero.ne 8) ℤ := by
    rw [ell_eq_tprod 8 (NeZero.ne 8)]
    exact congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  rw [h0, h1]

/-- Base-$q^8$ splitting of $\ell_1 = (q; q)_\infty$ (`\eqref{c5}`):
$\ell_1 = (q, q^2, q^3, q^4, q^5, q^6, q^7, q^8; q^8)_\infty$. -/
theorem ell_one_eq_tprod_mod_eight :
    ell 1 one_ne_zero ℤ =
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 1))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 2))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 3))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 4))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 5))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 6))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 7))) *
        ell 8 (NeZero.ne 8) ℤ := by
  rw [ell_eq_tprod 1 one_ne_zero,
    tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 8)
      (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (1 * (i + 1)))
      (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩),
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one]
  have h0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (1 * (8 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 1)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (1 * (8 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 2)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (1 * (8 * n + 2 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 3)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (1 * (8 * n + 3 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 4)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h4 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (1 * (8 * n + 4 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 5)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h5 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (1 * (8 * n + 5 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 6)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h6 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (1 * (8 * n + 6 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + 7)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  have h7 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (1 * (8 * n + 7 + 1)))) =
      ell 8 (NeZero.ne 8) ℤ := by
    rw [ell_eq_tprod 8 (NeZero.ne 8)]
    exact congrArg tprod (funext fun n ↦ congrArg (fun k ↦ 1 - (X : ℤ⟦X⟧) ^ k) (by omega))
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Generating series identity for `hPartitionCount` (`\eqref{c2}`–`\eqref{c5}`):
$\sum_{n=0}^\infty h(n) X^n = H(X)$ in `ℤ⟦X⟧`. -/
theorem powerSeriesMk_hPartitionCount_eq_hSeries :
    PowerSeries.mk (fun n ↦ (hPartitionCount n : ℤ)) = hSeries := by
  let P (r : ℕ) : ℤ⟦X⟧ := ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (8 * n + r))
  have hP_unit : ∀ r, 1 ≤ r → IsUnit (P r) := fun r hr ↦
    isUnit_tprod_of_dvd (dvd_one_sub_X_pow_linear (R := ℤ) (NeZero.ne 8) r) fun _ ↦ by
      have hr0 : r ≠ 0 := by omega
      simp [hr0]
  have hP_inv : ∀ r, 1 ≤ r →
      (∏' n : ℕ, Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (8 * n + r))) = Ring.inverse (P r) :=
    fun r hr ↦ ringInverse_tprod (dvd_one_sub_X_pow_linear (R := ℤ) (NeZero.ne 8) r) fun _ ↦ by
      have hr0 : r ≠ 0 := by omega
      simp [hr0]
  have hinv_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      X ^ (d + 1) ∣ Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1 := by
    intro d
    refine ⟨d + 1, fun i hi ↦ ?_⟩
    have hu : IsUnit (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := isUnit_iff_constantCoeff.mpr (by simp)
    have hid : Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1 =
        -((1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
      calc Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1
          = Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) -
              (1 - (X : ℤ⟦X⟧) ^ (i + 1)) * Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
                rw [Ring.mul_inverse_cancel _ hu]
        _ = -((1 - (X : ℤ⟦X⟧) ^ (i + 1)) - 1) *
              Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by ring
    rw [hid, sub_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)))) _
  have hS26 :
      PowerSeries.mk
          (fun n ↦ (Nat.Partition.restrictedCount {a : ℕ | a % 8 = 2 ∨ a % 8 = 6} n : ℤ)) =
        Ring.inverse (P 2) * Ring.inverse (P 6) := by
    rw [powerSeriesMk_restrictedCount_eq_tprod]
    have hsplit := tprod_ite_eq_prod_filter (R := ℤ) (NeZero.ne 8)
      (fun a ↦ a % 8 = 2 ∨ a % 8 = 6)
      (fun n r ↦ by
        have : 8 * n + r + 1 = 8 * n + (r + 1) := by omega
        rw [this, Nat.mul_add_mod]) hinv_dvd
    have hfilt :
        (Finset.range 8).filter (fun r ↦ (r + 1) % 8 = 2 ∨ (r + 1) % 8 = 6) = {1, 5} := by
      decide
    rw [hsplit, hfilt, Finset.prod_pair (by decide), hP_inv 2 (by decide), hP_inv 6 (by decide)]
  have hS_other :
      PowerSeries.mk (fun n ↦
          (Nat.Partition.restrictedCount {a : ℕ | a % 8 ∈ ({1, 3, 4, 5, 7} : Finset ℕ)} n : ℤ)) =
        Ring.inverse (P 1) * Ring.inverse (P 3) * Ring.inverse (P 4) *
          Ring.inverse (P 5) * Ring.inverse (P 7) := by
    rw [powerSeriesMk_restrictedCount_eq_tprod]
    have hsplit := tprod_ite_eq_prod_filter (R := ℤ) (NeZero.ne 8)
      (fun a ↦ a % 8 ∈ ({1, 3, 4, 5, 7} : Finset ℕ))
      (fun n r ↦ by
        have : 8 * n + r + 1 = 8 * n + (r + 1) := by omega
        rw [this, Nat.mul_add_mod]) hinv_dvd
    have hfilt :
        (Finset.range 8).filter (fun r ↦ (r + 1) % 8 ∈ ({1, 3, 4, 5, 7} : Finset ℕ)) =
          {0, 2, 3, 4, 6} := by
      decide
    rw [hsplit, hfilt,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton,
      hP_inv 1 (by decide), hP_inv 3 (by decide), hP_inv 4 (by decide),
      hP_inv 5 (by decide), hP_inv 7 (by decide)]
    ring
  have hmk : PowerSeries.mk (fun n ↦ (hPartitionCount n : ℤ)) =
      (Ring.inverse (P 2) * Ring.inverse (P 6)) *
        (Ring.inverse (P 1) * Ring.inverse (P 3) * Ring.inverse (P 4) *
          Ring.inverse (P 5) * Ring.inverse (P 7)) ^ 2 := by
    simp_rw [hPartitionCount_def]
    rw [← powerSeriesMk_mul_three, hS26, hS_other, sq]
  have hinv_ell1 : Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) =
      Ring.inverse (P 1) ^ 2 * Ring.inverse (P 2) ^ 2 * Ring.inverse (P 3) ^ 2 *
        Ring.inverse (P 4) ^ 2 * Ring.inverse (P 5) ^ 2 * Ring.inverse (P 6) ^ 2 *
        Ring.inverse (P 7) ^ 2 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) := by
    have hu8 := isUnit_ell 8 (NeZero.ne 8) ℤ
    refine eq_ringInverse_of_mul_eq_one (R := ℤ) ?_
    rw [ell_one_eq_tprod_mod_eight]
    change _ * (P 1 * P 2 * P 3 * P 4 * P 5 * P 6 * P 7 * ell 8 (NeZero.ne 8) ℤ) ^ 2 = 1
    calc (Ring.inverse (P 1) ^ 2 * Ring.inverse (P 2) ^ 2 * Ring.inverse (P 3) ^ 2 *
            Ring.inverse (P 4) ^ 2 * Ring.inverse (P 5) ^ 2 * Ring.inverse (P 6) ^ 2 *
            Ring.inverse (P 7) ^ 2 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)) *
          (P 1 * P 2 * P 3 * P 4 * P 5 * P 6 * P 7 * ell 8 (NeZero.ne 8) ℤ) ^ 2
        = (Ring.inverse (P 1) * P 1) ^ 2 * (Ring.inverse (P 2) * P 2) ^ 2 *
            (Ring.inverse (P 3) * P 3) ^ 2 * (Ring.inverse (P 4) * P 4) ^ 2 *
            (Ring.inverse (P 5) * P 5) ^ 2 * (Ring.inverse (P 6) * P 6) ^ 2 *
            (Ring.inverse (P 7) * P 7) ^ 2 *
            (Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) * ell 8 (NeZero.ne 8) ℤ ^ 2) := by ring
      _ = 1 := by
          rw [Ring.inverse_mul_cancel _ (hP_unit 1 (by decide)),
            Ring.inverse_mul_cancel _ (hP_unit 2 (by decide)),
            Ring.inverse_mul_cancel _ (hP_unit 3 (by decide)),
            Ring.inverse_mul_cancel _ (hP_unit 4 (by decide)),
            Ring.inverse_mul_cancel _ (hP_unit 5 (by decide)),
            Ring.inverse_mul_cancel _ (hP_unit 6 (by decide)),
            Ring.inverse_mul_cancel _ (hP_unit 7 (by decide)),
            Ring.inverse_mul_cancel _ (hu8.pow 2)]
          norm_num
  have hinv_ell4 : Ring.inverse (ell 4 (NeZero.ne 4) ℤ) =
      Ring.inverse (P 4) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ) := by
    have hu8 := isUnit_ell 8 (NeZero.ne 8) ℤ
    refine eq_ringInverse_of_mul_eq_one (R := ℤ) ?_
    rw [ell_four_eq_tprod_mod_eight]
    change (Ring.inverse (P 4) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ)) *
      (P 4 * ell 8 (NeZero.ne 8) ℤ) = 1
    calc (Ring.inverse (P 4) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ)) *
          (P 4 * ell 8 (NeZero.ne 8) ℤ)
        = (Ring.inverse (P 4) * P 4) *
            (Ring.inverse (ell 8 (NeZero.ne 8) ℤ) * ell 8 (NeZero.ne 8) ℤ) := by ring
      _ = 1 := by
          rw [Ring.inverse_mul_cancel _ (hP_unit 4 (by decide)),
            Ring.inverse_mul_cancel _ hu8, mul_one]
  have hu8 := isUnit_ell 8 (NeZero.ne 8) ℤ
  rw [hmk, hSeries_eq_ell, ell_two_eq_tprod_mod_eight, hinv_ell1, hinv_ell4]
  change (Ring.inverse (P 2) * Ring.inverse (P 6)) *
      (Ring.inverse (P 1) * Ring.inverse (P 3) * Ring.inverse (P 4) *
        Ring.inverse (P 5) * Ring.inverse (P 7)) ^ 2 =
    (P 2 * P 4 * P 6 * ell 8 (NeZero.ne 8) ℤ) * ell 8 (NeZero.ne 8) ℤ ^ 2 *
      (Ring.inverse (P 1) ^ 2 * Ring.inverse (P 2) ^ 2 * Ring.inverse (P 3) ^ 2 *
        Ring.inverse (P 4) ^ 2 * Ring.inverse (P 5) ^ 2 * Ring.inverse (P 6) ^ 2 *
        Ring.inverse (P 7) ^ 2 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)) *
      (Ring.inverse (P 4) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ))
  calc (Ring.inverse (P 2) * Ring.inverse (P 6)) *
        (Ring.inverse (P 1) * Ring.inverse (P 3) * Ring.inverse (P 4) *
          Ring.inverse (P 5) * Ring.inverse (P 7)) ^ 2
      = (Ring.inverse (P 2) * Ring.inverse (P 6)) *
          (Ring.inverse (P 1) * Ring.inverse (P 3) * Ring.inverse (P 4) *
            Ring.inverse (P 5) * Ring.inverse (P 7)) ^ 2 *
          (P 2 * Ring.inverse (P 2)) * (P 6 * Ring.inverse (P 6)) *
          (P 4 * Ring.inverse (P 4)) *
          (ell 8 (NeZero.ne 8) ℤ ^ 2 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)) *
          (ell 8 (NeZero.ne 8) ℤ * Ring.inverse (ell 8 (NeZero.ne 8) ℤ)) := by
          rw [Ring.mul_inverse_cancel _ (hP_unit 2 (by decide)),
            Ring.mul_inverse_cancel _ (hP_unit 6 (by decide)),
            Ring.mul_inverse_cancel _ (hP_unit 4 (by decide)),
            Ring.mul_inverse_cancel _ (hu8.pow 2),
            Ring.mul_inverse_cancel _ hu8, mul_one, mul_one, mul_one, mul_one, mul_one]
    _ = (P 2 * P 4 * P 6 * ell 8 (NeZero.ne 8) ℤ) * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          (Ring.inverse (P 1) ^ 2 * Ring.inverse (P 2) ^ 2 * Ring.inverse (P 3) ^ 2 *
            Ring.inverse (P 4) ^ 2 * Ring.inverse (P 5) ^ 2 * Ring.inverse (P 6) ^ 2 *
            Ring.inverse (P 7) ^ 2 * Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2)) *
          (Ring.inverse (P 4) * Ring.inverse (ell 8 (NeZero.ne 8) ℤ)) := by ring

/-- Equality `hCoeff n = (hPartitionCount n : ℤ)` for all $n \in \mathbb{N}$. -/
theorem hCoeff_eq_hPartitionCount (n : ℕ) :
    hCoeff n = (hPartitionCount n : ℤ) := by
  rw [hCoeff_def, ← powerSeriesMk_hPartitionCount_eq_hSeries, coeff_mk]

/-- Partition-theoretic interpretation of $h(n)$ (`\eqref{c1}`): for all $n \in \mathbb{N}$ (in
particular every positive integer $n$), $h(n)$ is the number of partitions of $n$ into parts not
congruent to $0 \pmod{8}$ where parts congruent to $2, 6 \pmod{8}$ have one colour and parts
congruent to $1, 3, 4, 5, 7 \pmod{8}$ have two colours. -/
theorem theorem_4_1 (n : ℕ) :
    hCoeff n = (hPartitionCount n : ℤ) :=
  hCoeff_eq_hPartitionCount n

end HPartitionInterpretation

end Papers.arxiv_2507_10020
