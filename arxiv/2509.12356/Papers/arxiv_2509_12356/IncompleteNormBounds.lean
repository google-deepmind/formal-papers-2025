module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.BinomialCountBounds
public import Papers.arxiv_2509_12356.GenUStatAssumptions

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2509_12356.HoeffdingOrthogonality
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Empirical-Count vs. Horvitz--Thompson Normalization Bounds

Hit/avoid combinatorial fraction bounds (`eq:hit_fraction_bound`), exchangeable Bernoulli
conditioning helpers, and finite-sample $L^2$ error bounds transferring empirical Bernoulli-count
normalization ($\hat N$, $\hat N_\ell^\circ$) to Horvitz--Thompson normalization ($N$,
$N_d^\circ$) (`eq:full_norm_error_bound`, `eq:deleted_norm_error_bound`) under standard Lean
axioms.

## Main declarations

- `avoidChoose_div_choose_le`, `one_sub_avoidChoose_div_choose_le_two_mul`,
  `tendsto_avoidChoose_div_choose_one`: hit/avoid fraction bounds (`eq:hit_fraction_bound`).
- `countOn`, `integral_inv_count_sub_sq_sum_le`: subset Bernoulli-count inverse-deviation $L^2$
  estimate.
- `integral_genUStat_sub_htGenUStat_sq_le`, `integral_genUStatDel_sub_htGenUStatDel_sq_le`:
  full-sample and deleted-sample normalization $L^2$ error bounds (`eq:full_norm_error_bound`,
  `eq:deleted_norm_error_bound`).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_VarEst_incompl.tex`, lines 519--720) under standard Lean
axioms:

- Eq. (6.93): `integral_genUStat_sub_htGenUStat_sq_le`.
- Eq. (6.95): `integral_genUStatDel_sub_htGenUStatDel_sq_le`.
- Eq. (6.99): `avoidChoose_div_choose_le`,
  `one_sub_avoidChoose_div_choose_le_two_mul`, `tendsto_avoidChoose_div_choose_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

lemma nullMeasurableSet_preimage_discrete {Ω δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace δ] [DiscreteMeasurableSpace δ] {P : Measure Ω} {f : Ω → δ}
    (hf : AEMeasurable f P) (S : Set δ) : NullMeasurableSet (f ⁻¹' S) P :=
  (hf.measurable_mk (MeasurableSet.of_discrete (s := S))).nullMeasurableSet.congr
    (hf.ae_eq_mk.mono fun _ h ↦ iff_of_eq (congrArg (· ∈ S) h.symm))

lemma integrable_comp_finite {Ω δ : Type*} [MeasurableSpace Ω] [MeasurableSpace δ]
    [DiscreteMeasurableSpace δ] [Finite δ] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → δ} (hf : AEMeasurable f P) (g : δ → ℝ) : Integrable (fun ω ↦ g (f ω)) P := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun x ↦ |g x|
  refine (integrable_const B).mono' ?_ (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hB (f ω))
  exact (Measurable.of_discrete.comp_aemeasurable hf).aestronglyMeasurable

lemma memLp_comp_hasLaw {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] {P : Measure Ω} {ν : Measure α} {X : Ω → α} {q : ℝ≥0∞}
    (hX : HasLaw X ν P) (f : α → E) (hf : MemLp f q ν) : MemLp (fun ω ↦ f (X ω)) q P :=
  (memLp_map_measure_iff (hX.map_eq.symm ▸ hf.aestronglyMeasurable) hX.aemeasurable).mp
    (hX.map_eq.symm ▸ hf)

lemma hasLaw_natCast_binomial_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → ℕ} {m : ℕ} {p : unitInterval} (hB : HasLaw B Bin(m, p) P) :
    HasLaw (fun ω ↦ (B ω : ℝ)) Bin(ℝ, m, p) P :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, p) Bin(m, p)).fun_comp hB

lemma memLp_natCast_binomial_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → ℕ} {m : ℕ} {p : unitInterval} (hB : HasLaw B Bin(m, p) P) :
    MemLp (fun ω ↦ (B ω : ℝ)) 2 P :=
  memLp_comp_hasLaw (hasLaw_natCast_binomial_of_hasLaw hB) id
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_map_cast_binomial _))

/-! ### 1. Avoid and Hit Fraction Bounds (`eq:hit_fraction_bound`) -/

section HitFractionBounds

private lemma one_sub_prod_one_sub_le {a : ℕ → ℝ} :
    ∀ {k : ℕ}, (∀ m < k, 0 ≤ a m ∧ a m ≤ 1) →
      0 ≤ ∏ m ∈ Finset.range k, (1 - a m) ∧ ∏ m ∈ Finset.range k, (1 - a m) ≤ 1 ∧
        1 - ∏ m ∈ Finset.range k, (1 - a m) ≤ ∑ m ∈ Finset.range k, a m
  | 0, _ => by simp
  | k + 1, ha => by
      obtain ⟨hP0, hP1, hPsum⟩ := one_sub_prod_one_sub_le (k := k) fun m hm ↦
        ha m (Nat.lt_succ_of_lt hm)
      obtain ⟨hak0, hak1⟩ := ha k (Nat.lt_succ_self k)
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      refine ⟨mul_nonneg hP0 (by linarith), ?_, ?_⟩
      · calc (∏ m ∈ Finset.range k, (1 - a m)) * (1 - a k) ≤ 1 * 1 :=
              mul_le_mul hP1 (by linarith) (by linarith) zero_le_one
          _ = 1 := one_mul 1
      · nlinarith

/-- Avoid-tuple fraction bound (`eq:hit_fraction_bound`): for `s + d ≤ n`,
`((n - d).choose s) / (n.choose s) ≤ 1` and
`1 - ((n - d).choose s) / (n.choose s) ≤ s * d / (n - s + 1)`. -/
theorem avoidChoose_div_choose_le {s d n : ℕ} (hsd : s + d ≤ n) :
    ((n - d).choose s : ℝ) / (n.choose s : ℝ) ≤ 1 ∧
      1 - ((n - d).choose s : ℝ) / (n.choose s : ℝ) ≤
        (s : ℝ) * (d : ℝ) / ((n : ℝ) - (s : ℝ) + 1) := by
  have hsn : s ≤ n := by omega
  have hs_nd : s ≤ n - d := by omega
  have hsf_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hdesc : ∀ a, s ≤ a →
      (a.choose s : ℝ) * s.factorial = ∏ m ∈ Finset.range s, ((a : ℝ) - m) := fun a hsa ↦ by
    have h1 : ((a.descFactorial s : ℕ) : ℝ) = (a.choose s : ℝ) * s.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
    rw [← h1, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun m hm ↦ Nat.cast_sub ((Finset.mem_range.mp hm).le.trans hsa)
  let a : ℕ → ℝ := fun m ↦ (d : ℝ) / ((n : ℝ) - m)
  have hprod_eq : ((n - d).choose s : ℝ) / (n.choose s : ℝ) =
      ∏ m ∈ Finset.range s, (1 - a m) := by
    rw [← mul_div_mul_right _ _ hsf_pos.ne', hdesc (n - d) hs_nd, hdesc n hsn,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hmn : (m : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hm) hsn
    have hden : (n : ℝ) - m ≠ 0 := (sub_pos.mpr hmn).ne'
    dsimp only [a]; rw [Nat.cast_sub (by omega : d ≤ n)]; field_simp [hden]; ring
  have ha_bnd : ∀ m < s, 0 ≤ a m ∧ a m ≤ 1 := fun m hm ↦ by
    have hdm : (d : ℝ) ≤ (n : ℝ) - m := by
      rw [← Nat.cast_sub (by omega : m ≤ n)]; exact_mod_cast (by omega : d ≤ n - m)
    have hden : 0 < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast lt_of_lt_of_le hm hsn)
    exact ⟨div_nonneg (Nat.cast_nonneg d) hden.le, (div_le_one hden).mpr hdm⟩
  obtain ⟨_, hP1, hPsum⟩ := one_sub_prod_one_sub_le ha_bnd
  have hden_pos : 0 < (n : ℝ) - (s : ℝ) + 1 := by
    have : (s : ℝ) ≤ n := by exact_mod_cast hsn
    linarith
  have hsum_le : ∑ m ∈ Finset.range s, a m ≤ (s : ℝ) * (d : ℝ) / ((n : ℝ) - (s : ℝ) + 1) := by
    calc ∑ m ∈ Finset.range s, a m
        ≤ ∑ _ ∈ Finset.range s, (d : ℝ) / ((n : ℝ) - (s : ℝ) + 1) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : (m : ℝ) + 1 ≤ s := by
            have := Finset.mem_range.mp hm; exact_mod_cast (by omega : m + 1 ≤ s)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) hden_pos (by linarith)
      _ = (s : ℝ) * (d : ℝ) / ((n : ℝ) - (s : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc']
  rw [hprod_eq]; exact ⟨hP1, hPsum.trans hsum_le⟩

/-- Simplified hit-fraction bound `1 - (n - d).choose s / n.choose s ≤ 2 * s * d / n`
when `s + d ≤ n` and `2 * s ≤ n + 1`. -/
theorem one_sub_avoidChoose_div_choose_le_two_mul {s d n : ℕ} (hsd : s + d ≤ n)
    (h2s : 2 * s ≤ n + 1) :
    1 - ((n - d).choose s : ℝ) / (n.choose s : ℝ) ≤ 2 * (s : ℝ) * (d : ℝ) / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hs0; subst hd0; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden_pos : 0 < (n : ℝ) - (s : ℝ) + 1 := by
      have : (s : ℝ) ≤ n := by exact_mod_cast (by omega : s ≤ n)
      linarith
    have hle_den : (n : ℝ) ≤ 2 * ((n : ℝ) - (s : ℝ) + 1) := by
      have : (2 : ℝ) * s ≤ (n : ℝ) + 1 := by exact_mod_cast h2s
      linarith
    have hfrac : (s : ℝ) * (d : ℝ) / ((n : ℝ) - (s : ℝ) + 1) ≤
        2 * (s : ℝ) * (d : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hn_pos]
      have : 0 ≤ (s : ℝ) * (d : ℝ) := by positivity
      nlinarith
    exact (avoidChoose_div_choose_le hsd).2.trans hfrac

/-- Convergence `(n - d n).choose (s n) / n.choose (s n) → 1` when `s n + d n ≤ n` eventually
and `s n * d n / n → 0`. -/
theorem tendsto_avoidChoose_div_choose_one {s d : ℕ → ℕ}
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_lim : Tendsto (fun n : ℕ ↦ (s n : ℝ) * (d n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((n - d n).choose (s n) : ℝ) / (n.choose (s n) : ℝ)) atTop (𝓝 1) := by
  have hlo : ∀ᶠ n in atTop,
      1 - 2 * ((s n : ℝ) * (d n : ℝ) / (n : ℝ)) ≤
        ((n - d n).choose (s n) : ℝ) / (n.choose (s n) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hsd,
      (Metric.tendsto_nhds.mp hsd_lim) (1 / 2) (by norm_num)] with n hn hsdn hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    by_cases hd0 : d n = 0
    · have hch_ne : (n.choose (s n) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : s n ≤ n)).ne'
      rw [hd0, Nat.sub_zero, div_self hch_ne]
      have : 0 ≤ 2 * ((s n : ℝ) * ((0 : ℕ) : ℝ) / (n : ℝ)) := by positivity
      linarith
    · have hd1 : (1 : ℝ) ≤ d n := by exact_mod_cast Nat.pos_of_ne_zero hd0
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hs_lt : (s n : ℝ) / (n : ℝ) < 1 / 2 :=
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hd1)
          hn_pos.le).trans_lt hlt
      have h2s : 2 * s n ≤ n + 1 := by
        have : (s n : ℝ) < (1 / 2) * n := (div_lt_iff₀ hn_pos).mp hs_lt
        exact_mod_cast (by linarith : (2 : ℝ) * s n ≤ (n : ℝ) + 1)
      have h := one_sub_avoidChoose_div_choose_le_two_mul hsdn h2s
      linarith [show 2 * (s n : ℝ) * (d n : ℝ) / (n : ℝ) =
        2 * ((s n : ℝ) * (d n : ℝ) / (n : ℝ)) from by ring]
  have hhi : ∀ᶠ n in atTop, ((n - d n).choose (s n) : ℝ) / (n.choose (s n) : ℝ) ≤ 1 :=
    hsd.mono fun _ hsdn ↦ (avoidChoose_div_choose_le hsdn).1
  have hlo_tend : Tendsto (fun n : ℕ ↦ 1 - 2 * ((s n : ℝ) * (d n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hsd_lim)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds hlo hhi

end HitFractionBounds

/-! ### 2. Exchangeable / Product Conditioning Core -/

section ConditioningCore

/-- Number of Bernoulli-selected tuples `e ∈ S` satisfying `r e = true`. -/
noncomputable def countOn {s n : ℕ} (S : Finset (Fin s ↪o Fin n))
    (r : (Fin s ↪o Fin n) → Bool) : ℕ :=
  (S.filter fun e ↦ r e = true).card

lemma countOn_def {s n : ℕ} (S : Finset (Fin s ↪o Fin n))
    (r : (Fin s ↪o Fin n) → Bool) :
    countOn S r = (S.filter fun e ↦ r e = true).card := (rfl)

lemma countOn_univ {s n : ℕ} (r : (Fin s ↪o Fin n) → Bool) :
    countOn (Finset.univ : Finset (Fin s ↪o Fin n)) r = realizedCount r := by
  rw [countOn_def, realizedCount_def]

lemma countOn_avoid {s d n : ℕ} (r : (Fin s ↪o Fin n) → Bool) (ℓ : Fin d ↪o Fin n) :
    countOn (avoidingTuples s d n ℓ) r = realizedAvoidCount r ℓ := by
  rw [countOn_def, realizedAvoidCount_def]

lemma countOn_hit {s d n : ℕ} (r : (Fin s ↪o Fin n) → Bool) (ℓ : Fin d ↪o Fin n) :
    countOn (hittingTuples s d n ℓ) r = realizedHitCount r ℓ := by
  rw [countOn_def, realizedHitCount_def]

lemma countOn_eq_sum {s n : ℕ} (S : Finset (Fin s ↪o Fin n))
    (r : (Fin s ↪o Fin n) → Bool) :
    (countOn S r : ℝ) = ∑ e ∈ S, if r e then (1 : ℝ) else 0 := by
  rw [countOn_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by cases r e <;> simp

private lemma countOn_eq_one_add_erase {s n : ℕ} [DecidableEq (Fin s ↪o Fin n)]
    {S : Finset (Fin s ↪o Fin n)} {e : Fin s ↪o Fin n} (he : e ∈ S)
    {r : (Fin s ↪o Fin n) → Bool} (hre : r e = true) :
    countOn S r = 1 + countOn (S.erase e) r := by
  have hfilt : S.filter (fun e' ↦ r e' = true) =
      insert e ((S.erase e).filter (fun e' ↦ r e' = true)) := by
    ext e'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨heS, hre'⟩
      by_cases heq : e' = e
      · exact Or.inl heq
      · exact Or.inr ⟨⟨heq, heS⟩, hre'⟩
    · rintro (rfl | ⟨⟨_, heS⟩, hre'⟩)
      · exact ⟨he, hre⟩
      · exact ⟨heS, hre'⟩
  have hnot : e ∉ (S.erase e).filter (fun e' ↦ r e' = true) := by simp
  rw [countOn_def, countOn_def, hfilt, Finset.card_insert_of_notMem hnot, Nat.add_comm 1 _]

private lemma countOn_mono {s n : ℕ} {T S : Finset (Fin s ↪o Fin n)} (hTS : T ⊆ S)
    (r : (Fin s ↪o Fin n) → Bool) : countOn T r ≤ countOn S r := by
  rw [countOn_def, countOn_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hTS)

lemma sq_sum_ite_le_countOn_mul {s n : ℕ} (T : Finset (Fin s ↪o Fin n))
    (r : (Fin s ↪o Fin n) → Bool) (f : (Fin s ↪o Fin n) → ℝ) :
    (∑ e ∈ T, if r e then f e else 0) ^ 2 ≤
      (countOn T r : ℝ) * ∑ e ∈ T, if r e then (f e) ^ 2 else 0 := by
  let T' := T.filter fun e ↦ r e = true
  have h1 : ∑ e ∈ T, (if r e then f e else 0) = ∑ e ∈ T', f e :=
    (Finset.sum_filter (fun e ↦ r e = true) f).symm
  have h2 : ∑ e ∈ T', (f e) ^ 2 = ∑ e ∈ T, if r e then (f e) ^ 2 else 0 :=
    Finset.sum_filter (fun e ↦ r e = true) (fun e ↦ (f e) ^ 2)
  have hcard : (T'.card : ℝ) = (countOn T r : ℝ) := by rw [countOn_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T' (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rwa [← h1, h2, hcard] at hcs

lemma hasLaw_countOn {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n : ℕ}
    {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (S : Finset (Fin s ↪o Fin n)) :
    HasLaw (fun ω ↦ countOn S (fun e ↦ ρ e ω)) Bin(S.card, p) P := by
  have := hD.prob_P
  let Y : {e : Fin s ↪o Fin n // e ∈ S} → Ω → ℕ := fun e ω ↦ if ρ e.1 ω then 1 else 0
  have hind : iIndepFun Y P := (hD.indep_ρ.precomp Subtype.val_injective).comp
    (fun _ b ↦ if b then 1 else 0) fun _ ↦ measurable_of_finite _
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind
    (fun e ↦ hD.hasLaw_rho_nat e.1)
  rw [Fintype.card_coe] at hsum
  refine hsum.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [countOn_def, Finset.card_filter]
  exact (Finset.sum_coe_sort S fun e ↦ if ρ e ω = true then 1 else 0).symm

private lemma hasLaw_ZW_comp_design {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (e : Fin s ↪o Fin n) :
    HasLaw (fun ω ↦ (fun i ↦ Z (e i) ω, W e ω)) ((Measure.pi fun _ : Fin s ↦ μ).prod ν) P := by
  have := hD.prob_μ; have := hD.prob_ν
  exact ((TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) e.toEmbedding).prod
    (measurePreserving_eval (fun _ ↦ ν) e)).hasLaw.comp hD.hasLaw_joint

private lemma memLp_two_ite_rho_mul_kernel {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (e : Fin s ↪o Fin n) :
    MemLp (fun ω ↦ if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0) 2 P := by
  have hterm : MemLp (fun ω ↦ h (fun i ↦ Z (e i) ω) (W e ω)) 2 P :=
    memLp_comp_hasLaw (hasLaw_ZW_comp_design hD.toIsCompleteGenUStatDesign e)
      (Function.uncurry h) hh2
  have hset : NullMeasurableSet {ω | ρ e ω = true} P :=
    nullMeasurableSet_preimage_discrete (hD.hasLaw_ρ e).aemeasurable {true}
  refine (memLp_congr_ae (Eventually.of_forall fun ω ↦ ?_)).mp (hterm.indicator hset)
  by_cases hω : ρ e ω = true <;> simp [hω, Set.indicator]

lemma memLp_two_finite_rho_mul_sum_ite {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (T : Finset (Fin s ↪o Fin n)) (c : ((Fin s ↪o Fin n) → Bool) → ℝ) :
    MemLp (fun ω ↦ c (fun e ↦ ρ e ω) *
      ∑ e ∈ T, if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0) 2 P := by
  have hsum := memLp_finset_sum_fun T fun e _ ↦ memLp_two_ite_rho_mul_kernel hD hh2 e
  obtain ⟨B, hB⟩ := Finite.exists_le fun r ↦ |c r|
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB default)
  have hc_aem : AEMeasurable (fun ω ↦ c fun e ↦ ρ e ω) P :=
    Measurable.of_discrete.comp_aemeasurable
      (AEMeasurable.of_eval fun e ↦ (hD.hasLaw_ρ e).aemeasurable)
  refine (hsum.const_mul B).mono (hc_aem.aestronglyMeasurable.mul hsum.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hB0]
  exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)

lemma integral_fun_rho_mul_kernel_sq {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (g : ((Fin s ↪o Fin n) → Bool) → ℝ) (e : Fin s ↪o Fin n) :
    Integrable (fun ω ↦ g (fun e' ↦ ρ e' ω) * (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2) P ∧
      ∫ ω, g (fun e' ↦ ρ e' ω) * (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 ∂P =
        (∫ q : (Fin s → α) × β, (h q.1 q.2) ^ 2 ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν)) *
          ∫ ω, g (fun e' ↦ ρ e' ω) ∂P := by
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  let ZW : Ω → (Fin n → α) × ((Fin s ↪o Fin n) → β) := fun ω ↦ (fun i ↦ Z i ω, fun e' ↦ W e' ω)
  let ρfun : Ω → (Fin s ↪o Fin n) → Bool := fun ω e' ↦ ρ e' ω
  let proj_e : (Fin n → α) × ((Fin s ↪o Fin n) → β) → (Fin s → α) × β :=
    fun q ↦ (fun i ↦ q.1 (e i), q.2 e)
  have hmp_e : MeasurePreserving proj_e
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin s ↪o Fin n ↦ ν))
      ((Measure.pi fun _ : Fin s ↦ μ).prod ν) :=
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) e.toEmbedding).prod
      (measurePreserving_eval (fun _ ↦ ν) e)
  let Φ : (Fin n → α) × ((Fin s ↪o Fin n) → β) → ℝ := fun q ↦ (h (proj_e q).1 (proj_e q).2) ^ 2
  have hΦ_int_prod : Integrable Φ
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin s ↪o Fin n ↦ ν)) :=
    (hh2.comp_measurePreserving hmp_e).integrable_sq
  have hΦ_aes : AEStronglyMeasurable Φ (P.map ZW) :=
    hD.hasLaw_joint.map_eq.symm ▸ hΦ_int_prod.aestronglyMeasurable
  have hg_aes : AEStronglyMeasurable g (P.map ρfun) := Measurable.of_discrete.aestronglyMeasurable
  have hZW_aem : AEMeasurable ZW P := hD.hasLaw_joint.aemeasurable
  have hρ_aem : AEMeasurable ρfun P := AEMeasurable.of_eval fun e' ↦ (hD.hasLaw_ρ e').aemeasurable
  have hind : (Φ ∘ ZW) ⟂ᵢ[P] (g ∘ ρfun) :=
    hD.indep_ZW_ρ.comp₀ hZW_aem hρ_aem hΦ_aes.aemeasurable hg_aes.aemeasurable
  have hΦ_int : Integrable (Φ ∘ ZW) P :=
    (integrable_map_measure hΦ_aes hZW_aem).mp (hD.hasLaw_joint.map_eq.symm ▸ hΦ_int_prod)
  have hg_int : Integrable (g ∘ ρfun) P := integrable_comp_finite hρ_aem g
  have hint_prod : Integrable (fun ω ↦ g (ρfun ω) * (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2) P :=
    (hind.integrable_mul hΦ_int hg_int).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hM2 : ∫ ω, Φ (ZW ω) ∂P =
      ∫ q : (Fin s → α) × β, (h q.1 q.2) ^ 2 ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) :=
    integral_comp_hasLaw (hasLaw_ZW_comp_design hD.toIsCompleteGenUStatDesign e)
      hh2.integrable_sq.aestronglyMeasurable
  refine ⟨hint_prod, ?_⟩
  calc ∫ ω, g (ρfun ω) * Φ (ZW ω) ∂P
      = ∫ ω, Φ (ZW ω) * g (ρfun ω) ∂P := integral_congr_ae (Eventually.of_forall fun _ ↦
          mul_comm _ _)
    _ = (∫ ω, Φ (ZW ω) ∂P) * ∫ ω, g (ρfun ω) ∂P :=
        hD.indep_ZW_ρ.integral_fun_comp_mul_comp hZW_aem hρ_aem hΦ_aes hg_aes
    _ = (∫ q : (Fin s → α) × β, (h q.1 q.2) ^ 2 ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν)) *
          ∫ ω, g (ρfun ω) ∂P := by rw [hM2]

lemma integral_ite_rho_mul_countOn {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n : ℕ}
    {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    {S : Finset (Fin s ↪o Fin n)} {e : Fin s ↪o Fin n} (he : e ∈ S) (G : ℕ → ℝ) :
    ∫ ω, (if ρ e ω then G (countOn S (fun e' ↦ ρ e' ω)) else 0) ∂P =
      (p : ℝ) * ∫ ω, G (1 + countOn (@Finset.erase _ (Classical.decEq _) S e)
        (fun e' ↦ ρ e' ω)) ∂P := by
  classical
  have := hD.prob_P
  let A : Finset (Fin s ↪o Fin n) := {e}
  let B : Finset (Fin s ↪o Fin n) := S.erase e
  have hdisj : Disjoint A B := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase e S)
  have hind : IndepFun (fun ω (x : A) ↦ ρ x.1 ω) (fun ω (x : B) ↦ ρ x.1 ω) P :=
    hD.indep_ρ.indepFun_finset₀ A B hdisj fun e' ↦ (hD.hasLaw_ρ e').aemeasurable
  have hA_aem : AEMeasurable (fun ω (x : A) ↦ ρ x.1 ω) P :=
    AEMeasurable.of_eval fun x ↦ (hD.hasLaw_ρ x.1).aemeasurable
  have hB_aem : AEMeasurable (fun ω (x : B) ↦ ρ x.1 ω) P :=
    AEMeasurable.of_eval fun x ↦ (hD.hasLaw_ρ x.1).aemeasurable
  let fA : (A → Bool) → ℝ := fun r ↦ if r ⟨e, Finset.mem_singleton_self e⟩ then 1 else 0
  let fB : (B → Bool) → ℝ := fun r ↦ G (1 + ∑ x : B, if r x = true then 1 else 0)
  have hpt : ∀ ω, (if ρ e ω then G (countOn S (fun e' ↦ ρ e' ω)) else 0) =
      fA (fun x : A ↦ ρ x.1 ω) * fB (fun x : B ↦ ρ x.1 ω) := fun ω ↦ by
    have hcnt : countOn B (fun e' ↦ ρ e' ω) = ∑ x : B, if ρ x.1 ω = true then 1 else 0 := by
      rw [countOn_def, Finset.card_filter]
      exact (Finset.sum_coe_sort B fun e' ↦ if ρ e' ω = true then 1 else 0).symm
    cases hre : ρ e ω
    · simp [fA, hre]
    · simp only [hre, ↓reduceIte, fA, fB, one_mul]
      rw [countOn_eq_one_add_erase he (r := fun e' ↦ ρ e' ω) hre, hcnt]
  have hp_int : ∫ ω, fA (fun x : A ↦ ρ x.1 ω) ∂P = (p : ℝ) := by
    have h1 : (fun ω ↦ fA (fun x : A ↦ ρ x.1 ω)) =
        fun ω ↦ (fun b : Bool ↦ if b then (1 : ℝ) else 0) (ρ e ω) := rfl
    have hf_aes : AEStronglyMeasurable (fun b : Bool ↦ if b then (1 : ℝ) else 0)
        Ber(true, false, p) := Measurable.of_discrete.aestronglyMeasurable
    rw [h1, integral_comp_hasLaw (hD.hasLaw_ρ e) hf_aes, integral_bernoulliMeasure]
    simp
  rw [integral_congr_ae (Eventually.of_forall hpt),
    hind.integral_fun_comp_mul_comp hA_aem hB_aem
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable,
    hp_int]
  refine congrArg ((p : ℝ) * ·) (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
  have hcnt : countOn B (fun e' ↦ ρ e' ω) = ∑ x : B, if ρ x.1 ω = true then 1 else 0 := by
    rw [countOn_def, Finset.card_filter]
    exact (Finset.sum_coe_sort B fun e' ↦ if ρ e' ω = true then 1 else 0).symm
  dsimp only [fB]; rw [hcnt]

private lemma integral_ite_rho_sub_sq_div_count_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hp : 0 < (p : ℝ)) {S : Finset (Fin s ↪o Fin n)} {e : Fin s ↪o Fin n} (he : e ∈ S) :
    let μ_S : ℝ := (p : ℝ) * (S.card : ℝ)
    ∫ ω, (if ρ e ω then (μ_S - (countOn S (fun e' ↦ ρ e' ω) : ℝ)) ^ 2 /
        (μ_S ^ 2 * (countOn S (fun e' ↦ ρ e' ω) : ℝ)) else 0) ∂P ≤ (p : ℝ) / μ_S ^ 2 := by
  classical
  intro μ_S
  have := hD.prob_P
  have hS : 1 ≤ S.card := Finset.card_pos.mpr ⟨e, he⟩
  have hcond := integral_ite_rho_mul_countOn hD he
    (fun k ↦ (μ_S - (k : ℝ)) ^ 2 / (μ_S ^ 2 * (k : ℝ)))
  have hB_law : HasLaw (fun ω ↦ countOn (S.erase e) (fun e' ↦ ρ e' ω)) Bin(S.card - 1, p) P := by
    simpa only [Finset.card_erase_of_mem he] using hasLaw_countOn hD (S.erase e)
  have hb := integral_sub_sq_div_one_add_le_of_hasLaw_binomial hS hp hB_law
  rw [show (S.card : ℝ) * (p : ℝ) = μ_S from mul_comm _ _] at hb
  have hdiv : (fun ω ↦ (μ_S - ((1 + countOn (S.erase e) (fun e' ↦ ρ e' ω) : ℕ) : ℝ)) ^ 2 /
      (μ_S ^ 2 * ((1 + countOn (S.erase e) (fun e' ↦ ρ e' ω) : ℕ) : ℝ))) =
      fun ω ↦ (μ_S ^ 2)⁻¹ *
        ((μ_S - ((1 + countOn (S.erase e) (fun e' ↦ ρ e' ω) : ℕ) : ℝ)) ^ 2 /
          ((1 + countOn (S.erase e) (fun e' ↦ ρ e' ω) : ℕ) : ℝ)) := funext fun ω ↦ by ring
  rw [hcond, hdiv, integral_const_mul]
  calc (p : ℝ) * ((μ_S ^ 2)⁻¹ * ∫ ω, (μ_S - ((1 + countOn (S.erase e)
          (fun e' ↦ ρ e' ω) : ℕ) : ℝ)) ^ 2 /
          ((1 + countOn (S.erase e) (fun e' ↦ ρ e' ω) : ℕ) : ℝ) ∂P)
      ≤ (p : ℝ) * ((μ_S ^ 2)⁻¹ * (1 - (p : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) p.2.1
    _ ≤ (p : ℝ) * ((μ_S ^ 2)⁻¹ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [p.2.1]) (by positivity))
          p.2.1
    _ = (p : ℝ) / μ_S ^ 2 := by ring

/-- Inverse-count deviation bound summed over a subset `T ⊆ S`. -/
theorem integral_inv_count_sub_sq_sum_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hp : 0 < (p : ℝ)) {S T : Finset (Fin s ↪o Fin n)} (hTS : T ⊆ S) (hS : 1 ≤ S.card)
    {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    let μ_S : ℝ := (p : ℝ) * (S.card : ℝ)
    let M2 : ℝ := ∫ q : (Fin s → α) × β, (h q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν)
    ∫ ω, ((if countOn S (fun e' ↦ ρ e' ω) = 0 then 0
        else (countOn S (fun e' ↦ ρ e' ω) : ℝ)⁻¹ - μ_S⁻¹) *
        ∑ e ∈ T, if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0) ^ 2 ∂P ≤
      ((p : ℝ) * (T.card : ℝ) / μ_S ^ 2) * M2 := by
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  let μ_S : ℝ := (p : ℝ) * (S.card : ℝ)
  let M2 : ℝ := ∫ q : (Fin s → α) × β, (h q.1 q.2) ^ 2 ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν)
  have hμ_pos : 0 < μ_S := mul_pos hp (Nat.cast_pos.mpr (by omega))
  let g : ((Fin s ↪o Fin n) → Bool) → ℝ := fun r ↦
    if countOn S r = 0 then 0 else (countOn S r : ℝ)⁻¹ - μ_S⁻¹
  have hF_mlp : MemLp (fun ω ↦ g (fun e' ↦ ρ e' ω) *
      ∑ e ∈ T, if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0) 2 P :=
    memLp_two_finite_rho_mul_sum_ite hD hh2 T g
  let w : (Fin s ↪o Fin n) → ((Fin s ↪o Fin n) → Bool) → ℝ := fun e r ↦
    if r e then (μ_S - (countOn S r : ℝ)) ^ 2 / (μ_S ^ 2 * (countOn S r : ℝ)) else 0
  have hpt : ∀ ω, (g (fun e' ↦ ρ e' ω) *
      ∑ e ∈ T, if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0) ^ 2 ≤
      ∑ e ∈ T, w e (fun e' ↦ ρ e' ω) * (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 := fun ω ↦ by
    let r : (Fin s ↪o Fin n) → Bool := fun e' ↦ ρ e' ω
    by_cases hS0 : countOn S r = 0
    · have hT0 : countOn T r = 0 := Nat.eq_zero_of_le_zero (hS0 ▸ countOn_mono hTS r)
      have hcs := sq_sum_ite_le_countOn_mul T r (fun e ↦ h (fun i ↦ Z (e i) ω) (W e ω))
      rw [hT0, Nat.cast_zero, zero_mul] at hcs
      have hsq0 : (∑ e ∈ T, if r e then h (fun i ↦ Z (e i) ω) (W e ω) else 0) ^ 2 = 0 :=
        le_antisymm hcs (sq_nonneg _)
      rw [mul_pow, hsq0, mul_zero]
      exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (by dsimp only [w]; split_ifs <;> positivity)
        (sq_nonneg _)
    · have hS_pos : (0 : ℝ) < countOn S r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
      have hcs := sq_sum_ite_le_countOn_mul T r (fun e ↦ h (fun i ↦ Z (e i) ω) (W e ω))
      have hT_le : (countOn T r : ℝ) ≤ countOn S r := by exact_mod_cast countOn_mono hTS r
      have hg_sq : (g r) ^ 2 * countOn S r =
          (μ_S - (countOn S r : ℝ)) ^ 2 / (μ_S ^ 2 * (countOn S r : ℝ)) := by
        dsimp only [g]; rw [ite_eq_right hS0]; field_simp [hμ_pos.ne', hS_pos.ne']
      calc (g r * ∑ e ∈ T, if r e then h (fun i ↦ Z (e i) ω) (W e ω) else 0) ^ 2
          = (g r) ^ 2 * (∑ e ∈ T, if r e then h (fun i ↦ Z (e i) ω) (W e ω) else 0) ^ 2 := by ring
        _ ≤ (g r) ^ 2 * ((countOn T r : ℝ) *
              ∑ e ∈ T, if r e then (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 else 0) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ ≤ (g r) ^ 2 * ((countOn S r : ℝ) *
              ∑ e ∈ T, if r e then (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 else 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT_le
              (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)) (sq_nonneg _)
        _ = ((g r) ^ 2 * (countOn S r : ℝ)) *
              ∑ e ∈ T, (if r e then (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 else 0) := by ring
        _ = ∑ e ∈ T, w e r * (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 := by
            rw [hg_sq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ ↦ by cases hre : r e <;> simp [w, hre]
  have hw_int : ∀ e ∈ T,
      Integrable (fun ω ↦ w e (fun e' ↦ ρ e' ω) * (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2) P :=
    fun e _ ↦ (integral_fun_rho_mul_kernel_sq hD hh2 (w e) e).1
  have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hterm_le : ∀ e ∈ T,
      ∫ ω, w e (fun e' ↦ ρ e' ω) * (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 ∂P ≤
        ((p : ℝ) / μ_S ^ 2) * M2 := fun e heT ↦ by
    have hsplit := (integral_fun_rho_mul_kernel_sq hD hh2 (w e) e).2
    have hcond := integral_ite_rho_sub_sq_div_count_le hD hp (hTS heT)
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_left hcond hM2_nn).trans_eq (mul_comm _ _)
  calc ∫ ω, (g (fun e' ↦ ρ e' ω) *
          ∑ e ∈ T, if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0) ^ 2 ∂P
      ≤ ∫ ω, ∑ e ∈ T, w e (fun e' ↦ ρ e' ω) * (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 ∂P :=
        integral_mono hF_mlp.integrable_sq (integrable_finset_sum_fun T hw_int) hpt
    _ = ∑ e ∈ T, ∫ ω, w e (fun e' ↦ ρ e' ω) * (h (fun i ↦ Z (e i) ω) (W e ω)) ^ 2 ∂P :=
        integral_finset_sum_fun T hw_int
    _ ≤ ∑ _ ∈ T, ((p : ℝ) / μ_S ^ 2) * M2 := Finset.sum_le_sum hterm_le
    _ = ((p : ℝ) * (T.card : ℝ) / μ_S ^ 2) * M2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end ConditioningCore

/-! ### 3. Full and Deleted Normalization Error Bounds -/

section NormErrorBounds

/-- Full-sample empirical vs. Horvitz--Thompson normalization error bound
(`eq:full_norm_error_bound`):
`E[(U_{n,s,N,ω}(D_{[n]}) - Ubar_{n,s,ρ,ω}(D_{[n]}))^2] ≤ M_2 / N`. -/
theorem integral_genUStat_sub_htGenUStat_sq_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hp : 0 < (p : ℝ)) (hsn : s ≤ n) {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    let N : ℝ := (p : ℝ) * (n.choose s : ℝ)
    let M2 : ℝ := ∫ q : (Fin s → α) × β, (h q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν)
    ∫ ω, (genUStat s n h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) -
      htGenUStat s n N h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω)) ^ 2 ∂P ≤ M2 / N := by
  intro N M2
  have hS_card : (Finset.univ : Finset (Fin s ↪o Fin n)).card = n.choose s := by
    rw [Finset.card_univ, card_orderEmbedding_fin]
  have hS1 : 1 ≤ (Finset.univ : Finset (Fin s ↪o Fin n)).card := by
    rw [hS_card]; exact Nat.choose_pos hsn
  have hbnd := integral_inv_count_sub_sq_sum_le hD hp Subset.rfl hS1 hh2
  rw [hS_card] at hbnd
  have heq : (fun ω ↦ (genUStat s n h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) -
      htGenUStat s n N h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω)) ^ 2) =
      fun ω ↦ ((if countOn Finset.univ (fun e' ↦ ρ e' ω) = 0 then 0
        else (countOn Finset.univ (fun e' ↦ ρ e' ω) : ℝ)⁻¹ - N⁻¹) *
        ∑ e ∈ Finset.univ, if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0) ^ 2 := by
    ext ω; rw [genUStat_def, htGenUStat_def, countOn_univ]
    by_cases h0 : realizedCount (fun e' ↦ ρ e' ω) = 0
    · have hsum0 : ∑ e : Fin s ↪o Fin n,
          (if ρ e ω then h ((fun i ↦ Z i ω) ∘ e) (W e ω) else 0) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by
          have hf : ρ e ω = false := Bool.eq_false_iff.mpr fun ht ↦ by
            have : 0 < realizedCount (fun e' ↦ ρ e' ω) := by
              rw [realizedCount_def, Finset.card_pos]
              exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
            omega
          simp [hf]
      rw [ite_eq_left h0, ite_eq_left h0, zero_mul, hsum0, mul_zero, sub_zero]
    · simp only [h0, ↓reduceIte, Function.comp_def]; ring
  rw [heq]; refine hbnd.trans_eq ?_
  have hN_ne : N ≠ 0 := (mul_pos hp (Nat.cast_pos.mpr (Nat.choose_pos hsn))).ne'
  dsimp only [N, M2]; field_simp [hN_ne]

/-- Deleted-sample empirical vs. Horvitz--Thompson normalization error bound
(`eq:deleted_norm_error_bound`):
$\mathbb{E}[(U_{n,s,N,\omega}(D_{[n],-\ell}) - \overline{U}_{n,s,\rho,\omega}(D_{[n],-\ell}))^2]
\le M_2 / N_d^\circ$. -/
theorem integral_genUStatDel_sub_htGenUStatDel_sq_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (hp : 0 < (p : ℝ)) (hsd : s + d ≤ n) {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    let Nd : ℝ := (p : ℝ) * ((n - d).choose s : ℝ)
    let M2 : ℝ := ∫ q : (Fin s → α) × β, (h q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν)
    ∫ ω, (genUStatDel s d n h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) ℓ -
      htGenUStatDel s d n Nd h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) ℓ) ^ 2 ∂P ≤
        M2 / Nd := by
  intro Nd M2
  have hS_card : (avoidingTuples s d n ℓ).card = (n - d).choose s := card_avoidingTuples ℓ
  have hS1 : 1 ≤ (avoidingTuples s d n ℓ).card := by
    rw [hS_card]; exact Nat.choose_pos (by omega)
  have hbnd := integral_inv_count_sub_sq_sum_le hD hp Subset.rfl hS1 hh2
  rw [hS_card] at hbnd
  have heq : (fun ω ↦ (genUStatDel s d n h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) ℓ -
      htGenUStatDel s d n Nd h (fun i ↦ Z i ω) (fun e ↦ W e ω) (fun e ↦ ρ e ω) ℓ) ^ 2) =
      fun ω ↦ ((if countOn (avoidingTuples s d n ℓ) (fun e' ↦ ρ e' ω) = 0 then 0
        else (countOn (avoidingTuples s d n ℓ) (fun e' ↦ ρ e' ω) : ℝ)⁻¹ - Nd⁻¹) *
        ∑ e ∈ avoidingTuples s d n ℓ,
          if ρ e ω then h (fun i ↦ Z (e i) ω) (W e ω) else 0) ^ 2 := by
    ext ω; rw [genUStatDel_def, htGenUStatDel_def, countOn_avoid]
    by_cases h0 : realizedAvoidCount (fun e' ↦ ρ e' ω) ℓ = 0
    · have hsum0 : ∑ e ∈ avoidingTuples s d n ℓ,
          (if ρ e ω then h ((fun i ↦ Z i ω) ∘ e) (W e ω) else 0) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have hf : ρ e ω = false := Bool.eq_false_iff.mpr fun ht ↦ by
            have : 0 < realizedAvoidCount (fun e' ↦ ρ e' ω) ℓ := by
              rw [realizedAvoidCount_def, Finset.card_pos]
              exact ⟨e, Finset.mem_filter.mpr ⟨he, ht⟩⟩
            omega
          simp [hf]
      rw [ite_eq_left h0, ite_eq_left h0, zero_mul, hsum0, mul_zero, sub_zero]
    · simp only [h0, ↓reduceIte, Function.comp_def]; ring
  rw [heq]; refine hbnd.trans_eq ?_
  have hNd_ne : Nd ≠ 0 := (mul_pos hp (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).ne'
  dsimp only [Nd, M2]; field_simp [hNd_ne]

end NormErrorBounds

end Papers.arxiv_2509_12356
