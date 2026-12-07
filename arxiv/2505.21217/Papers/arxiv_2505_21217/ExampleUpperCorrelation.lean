module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth J. Falconer, Shuqin Zhang,
   "Frostman and Fourier characterisations of fractal dimensions", arXiv:2505.21217v2,
   https://arxiv.org/abs/2505.21217v1, DOI: https://doi.org/10.1007/s00209-026-03961-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21217.CantorSetDim

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Separation of Upper Correlation Dimension and Packing Dimension

Formalization of Proposition 3.3 (`\label{propeq}`) from Falconer and Zhang, *Frostman and
Fourier characterisations of fractal dimensions*: for every ambient dimension $d \ge 1$ and reals
$0 < t < s < 1$, there exists a compact set $E \subseteq \mathbb{R}^d$ with
$$
  \overline{\dim}_{\mathrm{C}} E = t \quad \text{and} \quad \dim_{\mathrm{P}} E = s.
$$

We construct a dyadic designated-interval Cantor set $E_1 \subseteq \mathbb{R}^1$ whose designated
interval sweeps cyclically through active intervals, yielding $\overline{\dim}_{\mathrm{C}} E_1
\le t$ and $\dim_{\mathrm{P}} E_1 = s$. Taking the union with a compact self-similar Cantor set
$E_0 \subseteq \mathbb{R}^1$ of dimension $t$ (from `CantorSetDim.lean`) and lifting
isometrically into $\mathbb{R}^d$ ($d \ge 1$) produces the required compact set.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `exists_compact_upperCorrelationDimSet_eq_and_packingDim_eq`: Proposition 3.3 (`\label{propeq}`)
  in arbitrary ambient dimension $d \ge 1$.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, §3.2, Proposition
3.3 (`\label{propeq}`, lines 812–942). The tacit positive ambient dimension `1 ≤ d` is stated
explicitly.
-/

public section

namespace Papers.arxiv_2505_21217

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Arithmetic Helpers and Parameter Sequences `scaleN` and `scaleM` -/

section ScaleSeq

private lemma mul_add_div_eq {a b c : ℕ} (hb : 0 < b) (hc : c < b) : (a * b + c) / b = a := by
  rw [mul_comm a b, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, add_zero]

private lemma div_pow_add_eq (i a b : ℕ) : i / 2 ^ (a + b) = (i / 2 ^ a) / 2 ^ b := by
  rw [pow_add, Nat.div_div_eq_div_mul]

private lemma tendsto_nat_mul_two_rpow_neg {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * (2 : ℝ) ^ (-ε * (m : ℝ))) atTop (𝓝 0) := by
  have hlog : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hlog)
  have h2 : (fun m : ℕ ↦ (m : ℝ) * (2 : ℝ) ^ (-ε * (m : ℝ))) =
      fun m : ℕ ↦ (ε * Real.log 2)⁻¹ *
        ((((m : ℝ) * (ε * Real.log 2)) ^ 1) * Real.exp (-((m : ℝ) * (ε * Real.log 2)))) := by
    ext m
    rw [pow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show Real.log 2 * (-ε * (m : ℝ)) = -((m : ℝ) * (ε * Real.log 2)) by ring]
    field_simp [hlog.ne']
  rw [h2]; simpa using h1.const_mul (ε * Real.log 2)⁻¹

private noncomputable def scaleN0 (t s : ℝ) : ℕ :=
  max 2 (max ⌈t / (s - t)⌉₊ ⌈(1 - s) / s⌉₊ + 1)

private noncomputable def scaleN (t s : ℝ) : ℕ → ℕ
  | 0 => scaleN0 t s
  | k + 1 => ⌊s * (⌊(scaleN t s k : ℝ) / (1 - s)⌋₊ : ℝ) / t⌋₊

private noncomputable def scaleM (t s : ℝ) (k : ℕ) : ℕ :=
  ⌊(scaleN t s k : ℝ) / (1 - s)⌋₊

private lemma scaleN_ge_and_lt {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    ∀ k : ℕ, scaleN0 t s ≤ scaleN t s k ∧ scaleN t s k < scaleM t s k ∧
      scaleM t s k < scaleN t s (k + 1) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hst : 0 < s - t := sub_pos.mpr hts
  have hstep : ∀ N : ℕ, scaleN0 t s ≤ N →
      N < ⌊(N : ℝ) / (1 - s)⌋₊ ∧
        ⌊(N : ℝ) / (1 - s)⌋₊ < ⌊s * (⌊(N : ℝ) / (1 - s)⌋₊ : ℝ) / t⌋₊ := by
    intro N hN
    have hN1 : (1 - s) / s + 1 ≤ (N : ℝ) := by
      have hle : ⌈(1 - s) / s⌉₊ + 1 ≤ N :=
        (Nat.add_le_add_right (le_max_right _ _) 1).trans ((le_max_right _ _).trans hN)
      have hcast : ((⌈(1 - s) / s⌉₊ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hle
      linarith [Nat.le_ceil ((1 - s) / s)]
    have hNM_real : (N : ℝ) + 1 ≤ (N : ℝ) / (1 - s) := by
      rw [le_div_iff₀ h1s]
      have := (div_le_iff₀ (ht.trans hts)).mp (by linarith : (1 - s) / s ≤ (N : ℝ))
      nlinarith
    have hNM : N + 1 ≤ ⌊(N : ℝ) / (1 - s)⌋₊ := Nat.le_floor (by exact_mod_cast hNM_real)
    let M : ℕ := ⌊(N : ℝ) / (1 - s)⌋₊
    have hM1 : t / (s - t) ≤ (M : ℝ) := by
      have hle : ⌈t / (s - t)⌉₊ ≤ M :=
        ((le_max_left _ _).trans (Nat.le_succ _)).trans
          (((le_max_right _ _).trans hN).trans (Nat.le_of_succ_le hNM))
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have hMN_real : (M : ℝ) + 1 ≤ s * (M : ℝ) / t := by
      rw [le_div_iff₀ ht]; have := (div_le_iff₀ hst).mp hM1; nlinarith
    exact ⟨Nat.lt_of_succ_le hNM, Nat.lt_of_succ_le (Nat.le_floor (by exact_mod_cast hMN_real))⟩
  intro k
  induction k with
  | zero => exact ⟨le_rfl, (hstep _ le_rfl).1, (hstep _ le_rfl).2⟩
  | succ k ih =>
    have hge : scaleN0 t s ≤ scaleN t s (k + 1) := ih.1.trans (ih.2.1.le.trans ih.2.2.le)
    exact ⟨hge, (hstep _ hge).1, (hstep _ hge).2⟩

private lemma scaleN_lt_scaleM {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) (k : ℕ) :
    scaleN t s k < scaleM t s k := (scaleN_ge_and_lt ht hts hs k).2.1

private lemma scaleM_lt_scaleN_succ {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) (k : ℕ) :
    scaleM t s k < scaleN t s (k + 1) := (scaleN_ge_and_lt ht hts hs k).2.2

private lemma scaleN_strictMono {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    StrictMono (scaleN t s) :=
  strictMono_nat_of_lt_succ fun k ↦
    (scaleN_lt_scaleM ht hts hs k).trans (scaleM_lt_scaleN_succ ht hts hs k)

private lemma add_two_le_scaleN {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) (k : ℕ) :
    k + 2 ≤ scaleN t s k := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have h1 := scaleN_lt_scaleM ht hts hs k
    have h2 := scaleM_lt_scaleN_succ ht hts hs k
    omega

private lemma one_le_s_mul_scaleN0 {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    1 ≤ s * (scaleN t s 0 : ℝ) := by
  have hs0 : 0 < s := ht.trans hts
  have hle : ⌈(1 - s) / s⌉₊ + 1 ≤ scaleN0 t s :=
    (Nat.add_le_add_right (le_max_right _ _) 1).trans (le_max_right _ _)
  have hN : (1 - s) / s + 1 ≤ (scaleN t s 0 : ℝ) := by
    have : ((⌈(1 - s) / s⌉₊ : ℝ) + 1) ≤ (scaleN t s 0 : ℝ) := by exact_mod_cast hle
    linarith [Nat.le_ceil ((1 - s) / s)]
  have h1 := mul_le_mul_of_nonneg_left hN hs0.le
  rw [mul_add, mul_div_cancel₀ _ hs0.ne', mul_one] at h1
  linarith

private lemma scaleM_sub_scaleN_le {t s : ℝ} (hs : s < 1) (k : ℕ) :
    (scaleM t s k : ℝ) - (scaleN t s k : ℝ) ≤ s * (scaleM t s k : ℝ) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hfl : (scaleM t s k : ℝ) ≤ (scaleN t s k : ℝ) / (1 - s) := Nat.floor_le (by positivity)
  have hmul : (scaleM t s k : ℝ) * (1 - s) ≤ (scaleN t s k : ℝ) := (le_div_iff₀ h1s).mp hfl
  linarith

private lemma scaleM_sub_scaleN_gt {t s : ℝ} (hs : s < 1) (k : ℕ) :
    s * (scaleM t s k : ℝ) - (1 - s) < (scaleM t s k : ℝ) - (scaleN t s k : ℝ) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hlt : (scaleN t s k : ℝ) / (1 - s) < (scaleM t s k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul : (scaleN t s k : ℝ) < ((scaleM t s k : ℝ) + 1) * (1 - s) := (div_lt_iff₀ h1s).mp hlt
  linarith

private lemma scaleN_succ_mul_t_gt {t s : ℝ} (ht : 0 < t) (k : ℕ) :
    s * (scaleM t s k : ℝ) - t < (scaleN t s (k + 1) : ℝ) * t := by
  have hlt : s * (scaleM t s k : ℝ) / t < (scaleN t s (k + 1) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul : s * (scaleM t s k : ℝ) < ((scaleN t s (k + 1) : ℝ) + 1) * t := (div_lt_iff₀ ht).mp hlt
  linarith

end ScaleSeq

/-! ### 2. Combinatorial Dyadic Tree and Designated-Interval Sweep -/

section DyadicTree

private noncomputable def treeState (t s : ℝ) : ℕ → Finset ℕ × ℕ
  | 0 => ({0, 1}, 0)
  | k + 1 =>
    let st := treeState t s k
    let p := scaleM t s k - scaleN t s k
    let q := scaleN t s (k + 1) - scaleM t s k
    let AM : Finset ℕ :=
      ((Finset.range (2 ^ p)).image (fun c ↦ st.2 * 2 ^ p + c)) ∪
        (st.1.erase st.2).image (· * 2 ^ p)
    let A' : Finset ℕ := AM.image (· * 2 ^ q)
    let R : Finset ℕ := A'.filter (fun i ↦ (st.2 + 1) * 2 ^ (p + q) ≤ i)
    (A', if hR : R.Nonempty then R.min' hR else 0)

private noncomputable def activeN (t s : ℝ) (k : ℕ) : Finset ℕ := (treeState t s k).1

private noncomputable def desig (t s : ℝ) (k : ℕ) : ℕ := (treeState t s k).2

private noncomputable def activeM (t s : ℝ) (k : ℕ) : Finset ℕ :=
  let p := scaleM t s k - scaleN t s k
  ((Finset.range (2 ^ p)).image (fun c ↦ desig t s k * 2 ^ p + c)) ∪
    ((activeN t s k).erase (desig t s k)).image (· * 2 ^ p)

private lemma activeN_succ_eq (t s : ℝ) (k : ℕ) :
    activeN t s (k + 1) =
      (activeM t s k).image (· * 2 ^ (scaleN t s (k + 1) - scaleM t s k)) := rfl

private lemma mem_activeM_iff {t s : ℝ} {k i : ℕ} :
    i ∈ activeM t s k ↔
      (∃ c < 2 ^ (scaleM t s k - scaleN t s k),
        desig t s k * 2 ^ (scaleM t s k - scaleN t s k) + c = i) ∨
      (∃ j ∈ activeN t s k, j ≠ desig t s k ∧
        j * 2 ^ (scaleM t s k - scaleN t s k) = i) := by
  simp only [activeM, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_erase,
    ne_eq]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨j, ⟨hne, hj⟩, rfl⟩)
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨j, hj, hne, rfl⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨j, hj, hne, rfl⟩)
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨j, ⟨hne, hj⟩, rfl⟩

private lemma mul_mem_activeN_succ {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {k j : ℕ} (hj : j ∈ activeN t s k) :
    j * 2 ^ (scaleN t s (k + 1) - scaleN t s k) ∈ activeN t s (k + 1) := by
  have h1 := scaleN_lt_scaleM ht hts hs k
  have h2 := scaleM_lt_scaleN_succ ht hts hs k
  have hpow : scaleN t s (k + 1) - scaleN t s k =
      (scaleM t s k - scaleN t s k) + (scaleN t s (k + 1) - scaleM t s k) := by omega
  rw [activeN_succ_eq, hpow, pow_add, ← mul_assoc]
  refine Finset.mem_image_of_mem _ (mem_activeM_iff.mpr ?_)
  by_cases hjd : j = desig t s k
  · exact Or.inl ⟨0, by positivity, by simp [hjd]⟩
  · exact Or.inr ⟨j, hj, hjd, rfl⟩

private lemma activeN_zero_and_desig {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    ∀ k : ℕ, 0 ∈ activeN t s k ∧ desig t s k ∈ activeN t s k := by
  intro k
  induction k with
  | zero => simp [activeN, desig, treeState]
  | succ k ih =>
    have h0 : 0 ∈ activeN t s (k + 1) := by simpa using mul_mem_activeN_succ ht hts hs ih.1
    refine ⟨h0, ?_⟩
    change (if hR : _ then _ else 0) ∈ activeN t s (k + 1)
    split_ifs with hR
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ hR)).1
    · exact h0

private lemma div_mem_activeN_of_mem_activeN_succ {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) {k i : ℕ} (hi : i ∈ activeN t s (k + 1)) :
    i / 2 ^ (scaleN t s (k + 1) - scaleN t s k) ∈ activeN t s k := by
  have h1 := scaleN_lt_scaleM ht hts hs k
  have h2 := scaleM_lt_scaleN_succ ht hts hs k
  have hpow : scaleN t s (k + 1) - scaleN t s k =
      (scaleN t s (k + 1) - scaleM t s k) + (scaleM t s k - scaleN t s k) := by omega
  rw [activeN_succ_eq, Finset.mem_image] at hi
  rcases hi with ⟨u, huM, rfl⟩
  rw [hpow, div_pow_add_eq, Nat.mul_div_cancel _ (by positivity)]
  rcases mem_activeM_iff.mp huM with ⟨c, hc, rfl⟩ | ⟨j, hj, _, rfl⟩
  · rw [mul_add_div_eq (by positivity) hc]
    exact (activeN_zero_and_desig ht hts hs k).2
  · rwa [Nat.mul_div_cancel _ (by positivity)]

private lemma mul_mem_activeN_of_le {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {k₁ k₂ j : ℕ} (hle : k₁ ≤ k₂) (hj : j ∈ activeN t s k₁) :
    j * 2 ^ (scaleN t s k₂ - scaleN t s k₁) ∈ activeN t s k₂ := by
  induction k₂, hle using Nat.le_induction with
  | base => simpa using hj
  | succ k hle ih =>
    have hmono := (scaleN_strictMono ht hts hs).monotone hle
    have hlt := (scaleN_strictMono ht hts hs) (Nat.lt_add_one k)
    have hsub : scaleN t s (k + 1) - scaleN t s k₁ =
        (scaleN t s k - scaleN t s k₁) + (scaleN t s (k + 1) - scaleN t s k) := by omega
    rw [hsub, pow_add, ← mul_assoc]
    exact mul_mem_activeN_succ ht hts hs ih

private lemma div_mem_activeN_of_le {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {k₁ k₂ i : ℕ} (hle : k₁ ≤ k₂) (hi : i ∈ activeN t s k₂) :
    i / 2 ^ (scaleN t s k₂ - scaleN t s k₁) ∈ activeN t s k₁ := by
  induction k₂, hle using Nat.le_induction generalizing i with
  | base => simpa using hi
  | succ k hle ih =>
    have hmono := (scaleN_strictMono ht hts hs).monotone hle
    have hlt := (scaleN_strictMono ht hts hs) (Nat.lt_add_one k)
    have hsub : scaleN t s (k + 1) - scaleN t s k₁ =
        (scaleN t s (k + 1) - scaleN t s k) + (scaleN t s k - scaleN t s k₁) := by omega
    rw [hsub, div_pow_add_eq]
    exact ih (div_mem_activeN_of_mem_activeN_succ ht hts hs hi)

private lemma activeN_card_le_and_activeM_card_le {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) (k : ℕ) :
    ((activeN t s k).card : ℝ) ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (s * (scaleN t s k : ℝ)) ∧
      ((activeM t s k).card : ℝ) ≤ ((k : ℝ) + 2) * (2 : ℝ) ^ (s * (scaleM t s k : ℝ)) := by
  have hs0 : 0 < s := ht.trans hts
  have hM_from_N : ∀ m : ℕ,
      ((activeN t s m).card : ℝ) ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ (s * (scaleN t s m : ℝ)) →
      ((activeM t s m).card : ℝ) ≤ ((m : ℝ) + 2) * (2 : ℝ) ^ (s * (scaleM t s m : ℝ)) := by
    intro m hN
    have hcard_le : (activeM t s m).card ≤
        2 ^ (scaleM t s m - scaleN t s m) + (activeN t s m).card :=
      (Finset.card_union_le _ _).trans <| Nat.add_le_add
        (Finset.card_image_le.trans_eq (Finset.card_range _))
        (Finset.card_image_le.trans Finset.card_erase_le)
    have hpow_le : ((2 ^ (scaleM t s m - scaleN t s m) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (s * (scaleM t s m : ℝ)) := by
      calc ((2 ^ (scaleM t s m - scaleN t s m) : ℕ) : ℝ)
          = (2 : ℝ) ^ ((scaleM t s m : ℝ) - (scaleN t s m : ℝ)) := by
            rw [← Nat.cast_sub (scaleN_lt_scaleM ht hts hs m).le, Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ (s * (scaleM t s m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (scaleM_sub_scaleN_le hs m)
    have hmono : (2 : ℝ) ^ (s * (scaleN t s m : ℝ)) ≤ (2 : ℝ) ^ (s * (scaleM t s m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) <|
        mul_le_mul_of_nonneg_left (by exact_mod_cast (scaleN_lt_scaleM ht hts hs m).le) hs0.le
    calc ((activeM t s m).card : ℝ)
        ≤ ((2 ^ (scaleM t s m - scaleN t s m) : ℕ) : ℝ) + ((activeN t s m).card : ℝ) := by
          exact_mod_cast hcard_le
      _ ≤ (2 : ℝ) ^ (s * (scaleM t s m : ℝ)) +
            ((m : ℝ) + 1) * (2 : ℝ) ^ (s * (scaleN t s m : ℝ)) := add_le_add hpow_le hN
      _ ≤ (2 : ℝ) ^ (s * (scaleM t s m : ℝ)) +
            ((m : ℝ) + 1) * (2 : ℝ) ^ (s * (scaleM t s m : ℝ)) := by gcongr
      _ = ((m : ℝ) + 2) * (2 : ℝ) ^ (s * (scaleM t s m : ℝ)) := by ring
  induction k with
  | zero =>
    have hN0 : ((activeN t s 0).card : ℝ) ≤
        (((0 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (s * (scaleN t s 0 : ℝ)) := by
      have hc : (activeN t s 0).card = 2 := by simp [activeN, treeState]
      rw [hc]; push_cast
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (s * (scaleN t s 0 : ℝ)) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (one_le_s_mul_scaleN0 ht hts)
      linarith
    exact ⟨hN0, hM_from_N 0 hN0⟩
  | succ k ih =>
    have hNsucc : ((activeN t s (k + 1)).card : ℝ) ≤
        (((k + 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (s * (scaleN t s (k + 1) : ℝ)) := by
      have hcard : (activeN t s (k + 1)).card ≤ (activeM t s k).card := Finset.card_image_le
      have hmono : (2 : ℝ) ^ (s * (scaleM t s k : ℝ)) ≤
          (2 : ℝ) ^ (s * (scaleN t s (k + 1) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) <|
          mul_le_mul_of_nonneg_left
            (by exact_mod_cast (scaleM_lt_scaleN_succ ht hts hs k).le) hs0.le
      calc ((activeN t s (k + 1)).card : ℝ)
          ≤ ((activeM t s k).card : ℝ) := by exact_mod_cast hcard
        _ ≤ ((k : ℝ) + 2) * (2 : ℝ) ^ (s * (scaleM t s k : ℝ)) := ih.2
        _ ≤ (((k + 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (s * (scaleN t s (k + 1) : ℝ)) := by
            push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; gcongr
    exact ⟨hNsucc, hM_from_N (k + 1) hNsucc⟩

/-! #### Arbitrary-level active intervals `activeLevel` -/

private noncomputable def stageIdx (t s : ℝ) (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, m < scaleN t s (k + 1) then Nat.find h else 0

private lemma stageIdx_spec {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {m : ℕ} (hm : scaleN t s 0 ≤ m) :
    scaleN t s (stageIdx t s m) ≤ m ∧ m < scaleN t s (stageIdx t s m + 1) := by
  have hex : ∃ k : ℕ, m < scaleN t s (k + 1) :=
    ⟨m, lt_of_lt_of_le (by omega : m < m + 1 + 2) (add_two_le_scaleN ht hts hs (m + 1))⟩
  classical
  have hdef : stageIdx t s m = Nat.find hex := by unfold stageIdx; split_ifs; rfl
  rw [hdef]
  refine ⟨?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => exact hm
  | succ k => exact le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))

private noncomputable def activeLevel (t s : ℝ) (m : ℕ) : Finset ℕ :=
  let k := stageIdx t s m
  if m ≤ scaleM t s k then
    let p := m - scaleN t s k
    ((Finset.range (2 ^ p)).image (fun c ↦ desig t s k * 2 ^ p + c)) ∪
      ((activeN t s k).erase (desig t s k)).image (· * 2 ^ p)
  else
    (activeM t s k).image (· * 2 ^ (m - scaleM t s k))

private lemma activeLevel_card_le {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {m : ℕ} (hm : scaleN t s 0 ≤ m) :
    ((activeLevel t s m).card : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (s * (m : ℝ)) := by
  have hs0 : 0 < s := ht.trans hts
  have ⟨hNk_le, _⟩ := stageIdx_spec ht hts hs hm
  generalize hk : stageIdx t s m = k at hNk_le
  have hk2 : ((k : ℝ) + 2) ≤ (m : ℝ) := by
    exact_mod_cast (add_two_le_scaleN ht hts hs k).trans hNk_le
  have hN_card := (activeN_card_le_and_activeM_card_le ht hts hs k).1
  have hM_card := (activeN_card_le_and_activeM_card_le ht hts hs k).2
  unfold activeLevel; rw [hk]; dsimp only
  split_ifs with hle
  · have hcard : (((Finset.range (2 ^ (m - scaleN t s k))).image
        (fun c ↦ desig t s k * 2 ^ (m - scaleN t s k) + c)) ∪
        ((activeN t s k).erase (desig t s k)).image (· * 2 ^ (m - scaleN t s k))).card ≤
        2 ^ (m - scaleN t s k) + (activeN t s k).card :=
      (Finset.card_union_le _ _).trans <| Nat.add_le_add
        (Finset.card_image_le.trans_eq (Finset.card_range _))
        (Finset.card_image_le.trans Finset.card_erase_le)
    have hdiff : (m : ℝ) - (scaleN t s k : ℝ) ≤ s * (m : ℝ) := by
      have h1s : 0 < 1 - s := sub_pos.mpr hs
      have hm_le : (m : ℝ) ≤ (scaleN t s k : ℝ) / (1 - s) :=
        (by exact_mod_cast hle : (m : ℝ) ≤ (scaleM t s k : ℝ)).trans (Nat.floor_le (by positivity))
      linarith [(le_div_iff₀ h1s).mp hm_le]
    have hpow : ((2 ^ (m - scaleN t s k) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s * (m : ℝ)) := by
      calc ((2 ^ (m - scaleN t s k) : ℕ) : ℝ)
          = (2 : ℝ) ^ ((m : ℝ) - (scaleN t s k : ℝ)) := by
            rw [← Nat.cast_sub hNk_le, Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ (s * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiff
    have hmono : (2 : ℝ) ^ (s * (scaleN t s k : ℝ)) ≤ (2 : ℝ) ^ (s * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) <|
        mul_le_mul_of_nonneg_left (by exact_mod_cast hNk_le) hs0.le
    calc (_ : ℝ)
        ≤ ((2 ^ (m - scaleN t s k) : ℕ) : ℝ) + ((activeN t s k).card : ℝ) := by
          exact_mod_cast hcard
      _ ≤ (2 : ℝ) ^ (s * (m : ℝ)) + ((k : ℝ) + 1) * (2 : ℝ) ^ (s * (scaleN t s k : ℝ)) :=
          add_le_add hpow hN_card
      _ ≤ (2 : ℝ) ^ (s * (m : ℝ)) + ((k : ℝ) + 1) * (2 : ℝ) ^ (s * (m : ℝ)) := by gcongr
      _ = ((k : ℝ) + 2) * (2 : ℝ) ^ (s * (m : ℝ)) := by ring
      _ ≤ (m : ℝ) * (2 : ℝ) ^ (s * (m : ℝ)) := by gcongr
  · have hlt : scaleM t s k < m := not_le.mp hle
    have hmono : (2 : ℝ) ^ (s * (scaleM t s k : ℝ)) ≤ (2 : ℝ) ^ (s * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) <|
        mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) hs0.le
    calc (_ : ℝ) ≤ ((activeM t s k).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ ((k : ℝ) + 2) * (2 : ℝ) ^ (s * (scaleM t s k : ℝ)) := hM_card
      _ ≤ (m : ℝ) * (2 : ℝ) ^ (s * (m : ℝ)) :=
          mul_le_mul hk2 hmono (by positivity) (by positivity)

private lemma div_mem_activeLevel_of_mem_activeN_succ {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) {m i : ℕ} (hm : scaleN t s 0 ≤ m)
    (hi : i ∈ activeN t s (stageIdx t s m + 1)) :
    i / 2 ^ (scaleN t s (stageIdx t s m + 1) - m) ∈ activeLevel t s m := by
  have ⟨hNk_le, hm_lt⟩ := stageIdx_spec ht hts hs hm
  generalize hk : stageIdx t s m = k at hNk_le hm_lt hi ⊢
  have h1 := scaleN_lt_scaleM ht hts hs k
  have h2 := scaleM_lt_scaleN_succ ht hts hs k
  rw [activeN_succ_eq, Finset.mem_image] at hi
  rcases hi with ⟨u, huM, rfl⟩
  unfold activeLevel; rw [hk]; dsimp only
  split_ifs with hle
  · have hsub1 : scaleN t s (k + 1) - m =
        (scaleN t s (k + 1) - scaleM t s k) + (scaleM t s k - m) := by omega
    have hsub2 : scaleM t s k - scaleN t s k = (m - scaleN t s k) + (scaleM t s k - m) := by omega
    rw [hsub1, div_pow_add_eq, Nat.mul_div_cancel _ (by positivity)]
    rcases mem_activeM_iff.mp huM with ⟨c, hc, rfl⟩ | ⟨j, hj, hne, rfl⟩
    · rw [hsub2, pow_add, ← mul_assoc, mul_comm _ (2 ^ (scaleM t s k - m)),
        Nat.mul_add_div (by positivity)]
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c / 2 ^ (scaleM t s k - m),
        Finset.mem_range.mpr ?_, rfl⟩)
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← hsub2]; exact hc
    · rw [hsub2, pow_add, ← mul_assoc, Nat.mul_div_cancel _ (by positivity)]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hj⟩))
  · have hlt : scaleM t s k < m := not_le.mp hle
    have hsub : scaleN t s (k + 1) - scaleM t s k =
        (m - scaleM t s k) + (scaleN t s (k + 1) - m) := by omega
    rw [hsub, pow_add, ← mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    exact Finset.mem_image_of_mem _ huM

private lemma mul_mem_activeN_succ_of_mem_activeLevel {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) {m i : ℕ} (hm : scaleN t s 0 ≤ m) (hi : i ∈ activeLevel t s m) :
    i * 2 ^ (scaleN t s (stageIdx t s m + 1) - m) ∈ activeN t s (stageIdx t s m + 1) := by
  have ⟨hNk_le, hm_lt⟩ := stageIdx_spec ht hts hs hm
  generalize hk : stageIdx t s m = k at hNk_le hm_lt ⊢
  have h1 := scaleN_lt_scaleM ht hts hs k
  have h2 := scaleM_lt_scaleN_succ ht hts hs k
  unfold activeLevel at hi; rw [hk] at hi; dsimp only at hi
  split_ifs at hi with hle
  · have hsub1 : scaleN t s (k + 1) - m =
        (scaleM t s k - m) + (scaleN t s (k + 1) - scaleM t s k) := by omega
    have hsub2 : scaleM t s k - scaleN t s k = (m - scaleN t s k) + (scaleM t s k - m) := by omega
    rw [activeN_succ_eq, hsub1, pow_add, ← mul_assoc]
    refine Finset.mem_image_of_mem _ (mem_activeM_iff.mpr ?_)
    rcases Finset.mem_union.mp hi with hiL | hiR
    · rcases Finset.mem_image.mp hiL with ⟨c, hc, rfl⟩
      rw [Finset.mem_range] at hc
      refine Or.inl ⟨c * 2 ^ (scaleM t s k - m), ?_, ?_⟩
      · rw [hsub2, pow_add]; exact Nat.mul_lt_mul_of_pos_right hc (by positivity)
      · rw [hsub2, pow_add, ← mul_assoc, add_mul]
    · rcases Finset.mem_image.mp hiR with ⟨j, hj, rfl⟩
      rcases Finset.mem_erase.mp hj with ⟨hne, hjN⟩
      exact Or.inr ⟨j, hjN, hne, by rw [hsub2, pow_add, ← mul_assoc]⟩
  · have hlt : scaleM t s k < m := not_le.mp hle
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hsub : scaleN t s (k + 1) - scaleM t s k =
        (m - scaleM t s k) + (scaleN t s (k + 1) - m) := by omega
    rw [activeN_succ_eq, mul_assoc, ← pow_add, ← hsub]
    exact Finset.mem_image_of_mem _ hj

/-! #### Quiet-block cardinality bound -/

private lemma filter_activeN_succ_eq_of_desig_ne {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) {k₀ r j₀ : ℕ} (hkr : k₀ ≤ r)
    (hne : desig t s r / 2 ^ (scaleN t s r - scaleN t s k₀) ≠ j₀) :
    (activeN t s (r + 1)).filter
        (fun i ↦ i / 2 ^ (scaleN t s (r + 1) - scaleN t s k₀) = j₀) =
      ((activeN t s r).filter
        (fun a ↦ a / 2 ^ (scaleN t s r - scaleN t s k₀) = j₀)).image
        (· * 2 ^ (scaleN t s (r + 1) - scaleN t s r)) := by
  have h1 := scaleN_lt_scaleM ht hts hs r
  have h2 := scaleM_lt_scaleN_succ ht hts hs r
  have hNk₀ := (scaleN_strictMono ht hts hs).monotone hkr
  have hsubP : scaleN t s (r + 1) - scaleN t s r =
      (scaleM t s r - scaleN t s r) + (scaleN t s (r + 1) - scaleM t s r) := by omega
  have hsubP' : scaleN t s (r + 1) - scaleN t s r =
      (scaleN t s (r + 1) - scaleM t s r) + (scaleM t s r - scaleN t s r) := by omega
  have hsubAll : scaleN t s (r + 1) - scaleN t s k₀ =
      (scaleN t s (r + 1) - scaleN t s r) + (scaleN t s r - scaleN t s k₀) := by omega
  ext i
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hiN, hidiv⟩
    rw [activeN_succ_eq, Finset.mem_image] at hiN
    rcases hiN with ⟨u, huM, rfl⟩
    rcases mem_activeM_iff.mp huM with ⟨c, hc, rfl⟩ | ⟨a, haN, _, rfl⟩
    · exfalso
      rw [hsubAll, div_pow_add_eq, hsubP', div_pow_add_eq, Nat.mul_div_cancel _ (by positivity),
        mul_add_div_eq (by positivity) hc] at hidiv
      exact hne hidiv
    · refine ⟨a, ⟨haN, ?_⟩, by rw [hsubP, pow_add, ← mul_assoc]⟩
      rw [mul_assoc, ← pow_add, ← hsubP, hsubAll, div_pow_add_eq,
        Nat.mul_div_cancel _ (by positivity)] at hidiv
      exact hidiv
  · rintro ⟨a, ⟨haN, hadiv⟩, rfl⟩
    have had : a ≠ desig t s r := fun h ↦ hne (h ▸ hadiv)
    refine ⟨?_, ?_⟩
    · rw [activeN_succ_eq, hsubP, pow_add, ← mul_assoc]
      exact Finset.mem_image_of_mem _ (mem_activeM_iff.mpr (Or.inr ⟨a, haN, had, rfl⟩))
    · rw [hsubAll, div_pow_add_eq, Nat.mul_div_cancel _ (by positivity)]
      exact hadiv

private lemma card_filter_activeLevel_le_of_desig_ne {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) {k₀ m j₀ : ℕ} (hm : scaleN t s 0 ≤ m) (hkm : k₀ ≤ stageIdx t s m)
    (hne : desig t s (stageIdx t s m) /
        2 ^ (scaleN t s (stageIdx t s m) - scaleN t s k₀) ≠ j₀) :
    ((activeLevel t s m).filter (fun i ↦ i / 2 ^ (m - scaleN t s k₀) = j₀)).card ≤
      ((activeN t s (stageIdx t s m)).filter
        (fun a ↦ a / 2 ^ (scaleN t s (stageIdx t s m) - scaleN t s k₀) = j₀)).card := by
  have ⟨hNj_le, _⟩ := stageIdx_spec ht hts hs hm
  generalize hj : stageIdx t s m = j at hNj_le hkm hne ⊢
  have hNk₀ := (scaleN_strictMono ht hts hs).monotone hkm
  have hsubAll : m - scaleN t s k₀ = (m - scaleN t s j) + (scaleN t s j - scaleN t s k₀) := by
    omega
  have hsub : (activeLevel t s m).filter (fun i ↦ i / 2 ^ (m - scaleN t s k₀) = j₀) ⊆
      ((activeN t s j).filter
        (fun a ↦ a / 2 ^ (scaleN t s j - scaleN t s k₀) = j₀)).image
        (· * 2 ^ (m - scaleN t s j)) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiL, hidiv⟩
    unfold activeLevel at hiL; rw [hj] at hiL; dsimp only at hiL
    split_ifs at hiL with hle
    · rcases Finset.mem_union.mp hiL with hi1 | hi2
      · rcases Finset.mem_image.mp hi1 with ⟨c, hc, rfl⟩
        rw [Finset.mem_range] at hc
        rw [hsubAll, div_pow_add_eq, mul_add_div_eq (by positivity) hc] at hidiv
        exact absurd hidiv hne
      · rcases Finset.mem_image.mp hi2 with ⟨a, ha, rfl⟩
        rw [hsubAll, div_pow_add_eq, Nat.mul_div_cancel _ (by positivity)] at hidiv
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ha).2, hidiv⟩)
    · have hlt : scaleM t s j < m := not_le.mp hle
      have h1 := scaleN_lt_scaleM ht hts hs j
      have hsubM : m - scaleN t s j = (scaleM t s j - scaleN t s j) + (m - scaleM t s j) := by
        omega
      have hsubM' : m - scaleN t s j = (m - scaleM t s j) + (scaleM t s j - scaleN t s j) := by
        omega
      rcases Finset.mem_image.mp hiL with ⟨u, huM, rfl⟩
      rcases mem_activeM_iff.mp huM with ⟨c, hc, rfl⟩ | ⟨a, haN, _, rfl⟩
      · rw [hsubAll, div_pow_add_eq, hsubM', div_pow_add_eq, Nat.mul_div_cancel _ (by positivity),
          mul_add_div_eq (by positivity) hc] at hidiv
        exact absurd hidiv hne
      · rw [mul_assoc, ← pow_add, ← hsubM] at hidiv ⊢
        rw [hsubAll, div_pow_add_eq, Nat.mul_div_cancel _ (by positivity)] at hidiv
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨haN, hidiv⟩)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma card_filter_activeLevel_quiet_le {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {k₀ m j₀ : ℕ} (hm : scaleN t s (k₀ + 1) ≤ m)
    (hne : desig t s (stageIdx t s m) /
        2 ^ (scaleN t s (stageIdx t s m) - scaleN t s k₀) ≠ j₀) :
    (((activeLevel t s m).filter (fun i ↦ i / 2 ^ (m - scaleN t s k₀) = j₀)).card : ℝ) ≤
      (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * t + 1) := by
  have hm0 : scaleN t s 0 ≤ m :=
    ((scaleN_strictMono ht hts hs).monotone (Nat.zero_le _)).trans hm
  have ⟨hNj_le, hm_lt⟩ := stageIdx_spec ht hts hs hm0
  let j := stageIdx t s m
  have hk₀_lt_j : k₀ < j := by
    by_contra! hle
    exact (((scaleN_strictMono ht hts hs).monotone (Nat.succ_le_succ hle)).trans_lt
      (hm.trans_lt hm_lt)).false
  have hstep1 := card_filter_activeLevel_le_of_desig_ne ht hts hs hm0 hk₀_lt_j.le hne
  have hpres : ∀ a b : ℕ, k₀ ≤ a → a ≤ b →
      (∀ r, a ≤ r → r < b → desig t s r / 2 ^ (scaleN t s r - scaleN t s k₀) ≠ j₀) →
      ((activeN t s b).filter (fun i ↦ i / 2 ^ (scaleN t s b - scaleN t s k₀) = j₀)).card =
      ((activeN t s a).filter (fun i ↦ i / 2 ^ (scaleN t s a - scaleN t s k₀) = j₀)).card := by
    intro a b hka hab hall
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ r har ih =>
      rw [filter_activeN_succ_eq_of_desig_ne ht hts hs (hka.trans har)
        (hall r har (Nat.lt_add_one r)),
        Finset.card_image_of_injective _ (mul_left_injective₀ (by positivity))]
      exact ih (fun r' hr'1 hr'2 ↦ hall r' hr'1 (hr'2.trans (Nat.lt_add_one r)))
  classical
  let S : Finset ℕ := (Finset.Icc k₀ j).filter
    (fun r ↦ desig t s r / 2 ^ (scaleN t s r - scaleN t s k₀) = j₀)
  by_cases hS : S.Nonempty
  · let r := S.max' hS
    have hr_mem : r ∈ S := Finset.max'_mem S hS
    have hr_k₀ : k₀ ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1).1
    have hr_le_j : r ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1).2
    have hr_ne_j : r ≠ j := by
      intro h; have h2 := (Finset.mem_filter.mp hr_mem).2; rw [h] at h2; exact hne h2
    have hr_lt_j : r < j := lt_of_le_of_ne hr_le_j hr_ne_j
    have hnone : ∀ u, r + 1 ≤ u → u < j →
        desig t s u / 2 ^ (scaleN t s u - scaleN t s k₀) ≠ j₀ := by
      intro u hu1 hu2 heq
      have := Finset.le_max' S u (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr_k₀.trans (Nat.le_of_succ_le hu1), hu2.le⟩, heq⟩)
      omega
    have heq_card := hpres (r + 1) j (hr_k₀.trans (Nat.le_succ r)) hr_lt_j hnone
    have hle_M : ((activeN t s j).filter
        (fun i ↦ i / 2 ^ (scaleN t s j - scaleN t s k₀) = j₀)).card ≤
        (activeM t s r).card := by
      rw [heq_card]; exact (Finset.card_filter_le _ _).trans Finset.card_image_le
    have hNr1_le_m : scaleN t s (r + 1) ≤ m :=
      ((scaleN_strictMono ht hts hs).monotone hr_lt_j).trans hNj_le
    have hr2_le_m : ((r : ℝ) + 2) ≤ (m : ℝ) := by
      exact_mod_cast (add_two_le_scaleN ht hts hs r).trans
        (((scaleN_strictMono ht hts hs).monotone (Nat.le_succ r)).trans hNr1_le_m)
    have hexp : s * (scaleM t s r : ℝ) ≤ (m : ℝ) * t + 1 := by
      have h1 := scaleN_succ_mul_t_gt (s := s) ht r
      have h2 : (scaleN t s (r + 1) : ℝ) * t ≤ (m : ℝ) * t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hNr1_le_m) ht.le
      linarith [hts.trans hs]
    calc (((activeLevel t s m).filter (fun i ↦ i / 2 ^ (m - scaleN t s k₀) = j₀)).card : ℝ)
        ≤ ((activeM t s r).card : ℝ) := by exact_mod_cast hstep1.trans hle_M
      _ ≤ ((r : ℝ) + 2) * (2 : ℝ) ^ (s * (scaleM t s r : ℝ)) :=
          (activeN_card_le_and_activeM_card_le ht hts hs r).2
      _ ≤ (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * t + 1) :=
          mul_le_mul hr2_le_m (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
            (by positivity) (by positivity)
  · have hnone : ∀ u, k₀ ≤ u → u < j →
        desig t s u / 2 ^ (scaleN t s u - scaleN t s k₀) ≠ j₀ := fun u hu1 hu2 heq ↦
      hS ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu2.le⟩, heq⟩⟩
    have heq_card := hpres k₀ j le_rfl hk₀_lt_j.le hnone
    have hcard_k₀ : ((activeN t s k₀).filter
        (fun i ↦ i / 2 ^ (scaleN t s k₀ - scaleN t s k₀) = j₀)).card ≤ 1 := by
      refine (Finset.card_le_card (t := {j₀}) fun i hi ↦ ?_).trans (by simp)
      simp only [Nat.sub_self, pow_zero, Nat.div_one, Finset.mem_filter] at hi
      exact Finset.mem_singleton.mpr hi.2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 2 ≤ m := (add_two_le_scaleN ht hts hs 0).trans hm0
      exact_mod_cast (show 1 ≤ m by omega)
    calc (((activeLevel t s m).filter (fun i ↦ i / 2 ^ (m - scaleN t s k₀) = j₀)).card : ℝ)
        ≤ 1 := by exact_mod_cast hstep1.trans (heq_card ▸ hcard_k₀)
      _ = 1 * 1 := by ring
      _ ≤ (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * t + 1) :=
          mul_le_mul hm1 (Real.one_le_rpow (by norm_num) (by positivity)) zero_le_one
            (by positivity)

/-! #### Sweep coverage of `desig` -/

private lemma filter_activeN_succ_right_eq {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    (k : ℕ) :
    (activeN t s (k + 1)).filter
        (fun i ↦ (desig t s k + 1) * 2 ^ (scaleN t s (k + 1) - scaleN t s k) ≤ i) =
      ((activeN t s k).filter (fun j ↦ desig t s k < j)).image
        (· * 2 ^ (scaleN t s (k + 1) - scaleN t s k)) := by
  have h1 := scaleN_lt_scaleM ht hts hs k
  have h2 := scaleM_lt_scaleN_succ ht hts hs k
  have hsubP : scaleN t s (k + 1) - scaleN t s k =
      (scaleM t s k - scaleN t s k) + (scaleN t s (k + 1) - scaleM t s k) := by omega
  ext i
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hiN, hge⟩
    rw [activeN_succ_eq, Finset.mem_image] at hiN
    rcases hiN with ⟨u, huM, rfl⟩
    rcases mem_activeM_iff.mp huM with ⟨c, hc, rfl⟩ | ⟨j, hjN, _, rfl⟩
    · exfalso
      have hlt : (desig t s k * 2 ^ (scaleM t s k - scaleN t s k) + c) *
          2 ^ (scaleN t s (k + 1) - scaleM t s k) <
          (desig t s k + 1) * 2 ^ (scaleN t s (k + 1) - scaleN t s k) := by
        rw [hsubP, pow_add, ← mul_assoc]
        refine Nat.mul_lt_mul_of_pos_right ?_ (by positivity)
        rw [add_mul, one_mul]; exact Nat.add_lt_add_left hc _
      omega
    · refine ⟨j, ⟨hjN, ?_⟩, by rw [hsubP, pow_add, ← mul_assoc]⟩
      rw [mul_assoc, ← pow_add, ← hsubP] at hge
      have := Nat.le_of_mul_le_mul_right hge (by positivity :
        0 < 2 ^ (scaleN t s (k + 1) - scaleN t s k))
      omega
  · rintro ⟨j, ⟨hjN, hlt⟩, rfl⟩
    refine ⟨?_, Nat.mul_le_mul_right _ hlt⟩
    rw [activeN_succ_eq, hsubP, pow_add, ← mul_assoc]
    exact Finset.mem_image_of_mem _ (mem_activeM_iff.mpr (Or.inr ⟨j, hjN, hlt.ne', rfl⟩))

private lemma desig_succ_eq (t s : ℝ) (k : ℕ) :
    desig t s (k + 1) =
      let R := (activeN t s (k + 1)).filter
        (fun i ↦ (desig t s k + 1) *
          2 ^ ((scaleM t s k - scaleN t s k) + (scaleN t s (k + 1) - scaleM t s k)) ≤ i)
      if hR : R.Nonempty then R.min' hR else 0 := rfl

private lemma desig_succ_of_right_nonempty {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {k : ℕ} (hR : ((activeN t s k).filter (fun j ↦ desig t s k < j)).Nonempty) :
    desig t s (k + 1) =
      ((activeN t s k).filter (fun j ↦ desig t s k < j)).min' hR *
        2 ^ (scaleN t s (k + 1) - scaleN t s k) := by
  have h1 := scaleN_lt_scaleM ht hts hs k
  have h2 := scaleM_lt_scaleN_succ ht hts hs k
  have hsubP : (scaleM t s k - scaleN t s k) + (scaleN t s (k + 1) - scaleM t s k) =
      scaleN t s (k + 1) - scaleN t s k := by omega
  have heq := filter_activeN_succ_right_eq ht hts hs k
  have hR' : ((activeN t s (k + 1)).filter
      (fun i ↦ (desig t s k + 1) * 2 ^ (scaleN t s (k + 1) - scaleN t s k) ≤ i)).Nonempty :=
    heq ▸ hR.image _
  rw [desig_succ_eq]; dsimp only
  split_ifs with hR0
  · refine le_antisymm ?_ ?_
    · refine Finset.min'_le _ _ ?_
      have hmem : ((activeN t s k).filter (fun j ↦ desig t s k < j)).min' hR *
          2 ^ (scaleN t s (k + 1) - scaleN t s k) ∈
          (activeN t s (k + 1)).filter
            (fun i ↦ (desig t s k + 1) * 2 ^ (scaleN t s (k + 1) - scaleN t s k) ≤ i) :=
        heq ▸ Finset.mem_image_of_mem _ (Finset.min'_mem _ hR)
      simpa only [hsubP] using hmem
    · refine Finset.le_min' _ _ _ fun i hi ↦ ?_
      have hi' : i ∈ (activeN t s (k + 1)).filter
          (fun i ↦ (desig t s k + 1) * 2 ^ (scaleN t s (k + 1) - scaleN t s k) ≤ i) := by
        simpa only [hsubP] using hi
      rw [heq, Finset.mem_image] at hi'
      rcases hi' with ⟨j, hj, rfl⟩
      exact Nat.mul_le_mul_right _ (Finset.min'_le _ j hj)
  · exfalso; apply hR0; simpa only [hsubP] using hR'

private lemma desig_succ_of_right_empty {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {k : ℕ} (hR : ¬ ((activeN t s k).filter (fun j ↦ desig t s k < j)).Nonempty) :
    desig t s (k + 1) = 0 := by
  have h1 := scaleN_lt_scaleM ht hts hs k
  have h2 := scaleM_lt_scaleN_succ ht hts hs k
  have hsubP : (scaleM t s k - scaleN t s k) + (scaleN t s (k + 1) - scaleM t s k) =
      scaleN t s (k + 1) - scaleN t s k := by omega
  have heq := filter_activeN_succ_right_eq ht hts hs k
  rw [desig_succ_eq]; dsimp only
  split_ifs with hR0
  · exfalso; apply hR
    have hR' : ((activeN t s (k + 1)).filter
        (fun i ↦ (desig t s k + 1) * 2 ^ (scaleN t s (k + 1) - scaleN t s k) ≤ i)).Nonempty := by
      simpa only [hsubP] using hR0
    rw [heq] at hR'
    exact Finset.Nonempty.of_image hR'
  · rfl

private lemma exists_ge_desig_eq_zero {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    (K : ℕ) : ∃ k ≥ K, desig t s k = 0 := by
  suffices ∀ n k : ℕ, ((activeN t s k).filter (fun j ↦ desig t s k < j)).card ≤ n →
      ∃ k' ≥ k, desig t s k' = 0 from this _ K le_rfl
  intro n
  induction n with
  | zero =>
    intro k hcard
    have hnot : ¬ ((activeN t s k).filter (fun j ↦ desig t s k < j)).Nonempty := by
      rw [← Finset.card_pos]; omega
    exact ⟨k + 1, Nat.le_succ k, desig_succ_of_right_empty ht hts hs hnot⟩
  | succ n ih =>
    intro k hcard
    by_cases hR : ((activeN t s k).filter (fun j ↦ desig t s k < j)).Nonempty
    · set R := (activeN t s k).filter (fun j ↦ desig t s k < j)
      set m := R.min' hR
      have hd1 : desig t s (k + 1) = m * 2 ^ (scaleN t s (k + 1) - scaleN t s k) :=
        desig_succ_of_right_nonempty ht hts hs hR
      have hm_gt : desig t s k < m := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
      have hsub : (activeN t s (k + 1)).filter (fun i ↦ desig t s (k + 1) < i) ⊆
          (R.erase m).image (· * 2 ^ (scaleN t s (k + 1) - scaleN t s k)) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiN, hgt⟩
        have hge : (desig t s k + 1) * 2 ^ (scaleN t s (k + 1) - scaleN t s k) ≤ i :=
          (Nat.mul_le_mul_right _ hm_gt).trans (hd1 ▸ hgt.le)
        have hiR := (filter_activeN_succ_right_eq ht hts hs k) ▸ Finset.mem_filter.mpr ⟨hiN, hge⟩
        rcases Finset.mem_image.mp hiR with ⟨j, hjR, rfl⟩
        refine Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨?_, hjR⟩)
        intro hjm; subst hjm; omega
      have hcard1 : ((activeN t s (k + 1)).filter (fun i ↦ desig t s (k + 1) < i)).card ≤ n := by
        have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
        have h2 : (R.erase m).card = R.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem R hR)
        have hpos : 0 < R.card := Finset.card_pos.mpr hR
        omega
      obtain ⟨k', hk', hd0⟩ := ih (k + 1) hcard1
      exact ⟨k', (Nat.le_succ k).trans hk', hd0⟩
    · exact ⟨k + 1, Nat.le_succ k, desig_succ_of_right_empty ht hts hs hR⟩

private lemma exists_ge_desig_div_eq {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {k₀ j₀ : ℕ} (hj₀ : j₀ ∈ activeN t s k₀) (K : ℕ) :
    ∃ k ≥ max k₀ K, desig t s k = j₀ * 2 ^ (scaleN t s k - scaleN t s k₀) := by
  obtain ⟨k₁, hk₁, hd₁⟩ := exists_ge_desig_eq_zero ht hts hs (max k₀ K)
  have hk₀_le_k₁ : k₀ ≤ k₁ := (le_max_left k₀ K).trans hk₁
  suffices ∀ n k : ℕ, k₁ ≤ k →
      desig t s k ≤ j₀ * 2 ^ (scaleN t s k - scaleN t s k₀) →
      ((activeN t s k).filter
        (fun i ↦ desig t s k < i ∧ i ≤ j₀ * 2 ^ (scaleN t s k - scaleN t s k₀))).card ≤ n →
      ∃ k' ≥ k, desig t s k' = j₀ * 2 ^ (scaleN t s k' - scaleN t s k₀) by
    obtain ⟨k', hk', heq⟩ := this _ k₁ le_rfl (by simp [hd₁]) le_rfl
    exact ⟨k', hk₁.trans hk', heq⟩
  intro n
  induction n with
  | zero =>
    intro k hk hle hcard
    by_cases heq : desig t s k = j₀ * 2 ^ (scaleN t s k - scaleN t s k₀)
    · exact ⟨k, le_rfl, heq⟩
    · exfalso
      have hmem : j₀ * 2 ^ (scaleN t s k - scaleN t s k₀) ∈ (activeN t s k).filter
          (fun i ↦ desig t s k < i ∧ i ≤ j₀ * 2 ^ (scaleN t s k - scaleN t s k₀)) :=
        Finset.mem_filter.mpr ⟨mul_mem_activeN_of_le ht hts hs (hk₀_le_k₁.trans hk) hj₀,
          lt_of_le_of_ne hle heq, le_rfl⟩
      have := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
  | succ n ih =>
    intro k hk hle hcard
    by_cases heq : desig t s k = j₀ * 2 ^ (scaleN t s k - scaleN t s k₀)
    · exact ⟨k, le_rfl, heq⟩
    · have hlt : desig t s k < j₀ * 2 ^ (scaleN t s k - scaleN t s k₀) := lt_of_le_of_ne hle heq
      set ak := j₀ * 2 ^ (scaleN t s k - scaleN t s k₀)
      have hak : ak ∈ activeN t s k := mul_mem_activeN_of_le ht hts hs (hk₀_le_k₁.trans hk) hj₀
      set R := (activeN t s k).filter (fun j ↦ desig t s k < j)
      have hR : R.Nonempty := ⟨ak, Finset.mem_filter.mpr ⟨hak, hlt⟩⟩
      set m := R.min' hR
      have hm_gt : desig t s k < m := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
      have hm_le : m ≤ ak := Finset.min'_le R ak (Finset.mem_filter.mpr ⟨hak, hlt⟩)
      have hd1 : desig t s (k + 1) = m * 2 ^ (scaleN t s (k + 1) - scaleN t s k) :=
        desig_succ_of_right_nonempty ht hts hs hR
      have hmono := (scaleN_strictMono ht hts hs).monotone (hk₀_le_k₁.trans hk)
      have hltN := (scaleN_strictMono ht hts hs) (Nat.lt_add_one k)
      have hsubN : scaleN t s (k + 1) - scaleN t s k₀ =
          (scaleN t s k - scaleN t s k₀) + (scaleN t s (k + 1) - scaleN t s k) := by omega
      have hle1 : desig t s (k + 1) ≤ j₀ * 2 ^ (scaleN t s (k + 1) - scaleN t s k₀) := by
        rw [hd1, hsubN, pow_add, ← mul_assoc]; exact Nat.mul_le_mul_right _ hm_le
      set W := (activeN t s k).filter (fun i ↦ desig t s k < i ∧ i ≤ ak)
      have hm_W : m ∈ W :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.min'_mem R hR)).1, hm_gt, hm_le⟩
      have hsub : (activeN t s (k + 1)).filter
          (fun i ↦ desig t s (k + 1) < i ∧ i ≤ j₀ * 2 ^ (scaleN t s (k + 1) - scaleN t s k₀)) ⊆
          (W.erase m).image (· * 2 ^ (scaleN t s (k + 1) - scaleN t s k)) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiN, hi_gt, hi_le⟩
        have hge : (desig t s k + 1) * 2 ^ (scaleN t s (k + 1) - scaleN t s k) ≤ i :=
          (Nat.mul_le_mul_right _ hm_gt).trans (hd1 ▸ hi_gt.le)
        have hiR := (filter_activeN_succ_right_eq ht hts hs k) ▸ Finset.mem_filter.mpr ⟨hiN, hge⟩
        rcases Finset.mem_image.mp hiR with ⟨j, hjR, rfl⟩
        rw [hsubN, pow_add, ← mul_assoc] at hi_le
        have hj_le : j ≤ ak := Nat.le_of_mul_le_mul_right hi_le (by positivity)
        have hj_ne : j ≠ m := by intro h; subst h; omega
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hjR).1, (Finset.mem_filter.mp hjR).2, hj_le⟩⟩)
      have hcard1 : ((activeN t s (k + 1)).filter
          (fun i ↦ desig t s (k + 1) < i ∧
            i ≤ j₀ * 2 ^ (scaleN t s (k + 1) - scaleN t s k₀))).card ≤ n := by
        have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
        have h2 : (W.erase m).card = W.card - 1 := Finset.card_erase_of_mem hm_W
        have hpos : 0 < W.card := Finset.card_pos.mpr ⟨m, hm_W⟩
        omega
      obtain ⟨k', hk', heq'⟩ := ih (k + 1) (hk.trans (Nat.le_succ k)) hle1 hcard1
      exact ⟨k', (Nat.le_succ k).trans hk', heq'⟩

end DyadicTree

/-! ### 3. The Compact Set $E_1 \subseteq \mathbb{R}^1$ and Its Dimension Bounds -/

section CantorExSet

private noncomputable def toEuc1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x)

private lemma isometry_toEuc1 : Isometry toEuc1 :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
    simp [toEuc1, Real.dist_eq, Real.sqrt_sq_eq_abs]

private noncomputable def dyadIcc (n j : ℕ) : Set ℝ :=
  Set.Icc ((j : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)

private noncomputable def dyadIoo (n j : ℕ) : Set ℝ :=
  Set.Ioo ((j : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)

private lemma dyadIcc_subset_dyadIcc_div {m n i : ℕ} (hmn : m ≤ n) :
    dyadIcc n i ⊆ dyadIcc m (i / 2 ^ (n - m)) := by
  intro x ⟨hx1, hx2⟩
  have hq : (0 : ℝ) < (2 : ℝ) ^ (n - m) := by positivity
  have hpow : (2 : ℝ)⁻¹ ^ m = (2 : ℝ) ^ (n - m) * (2 : ℝ)⁻¹ ^ n := by
    rw [inv_pow, inv_pow, show (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) by
      rw [← pow_add, Nat.add_sub_of_le hmn]]
    field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ m).ne', hq.ne']
  have hdiv_le : ((i / 2 ^ (n - m) : ℕ) : ℝ) * (2 : ℝ) ^ (n - m) ≤ (i : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self i (2 ^ (n - m))
  have hlt_div : (i : ℝ) + 1 ≤ (((i / 2 ^ (n - m) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (n - m) := by
    have : i + 1 ≤ (i / 2 ^ (n - m) + 1) * 2 ^ (n - m) := by
      have := Nat.lt_div_mul_add (a := i) (b := 2 ^ (n - m)) (by positivity)
      rw [add_mul, one_mul]; omega
    exact_mod_cast this
  have h1 : ((i / 2 ^ (n - m) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ (i : ℝ) * (2 : ℝ)⁻¹ ^ n := by
    rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hdiv_le (by positivity)
  have h2 : ((i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n ≤ (((i / 2 ^ (n - m) : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m := by
    rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hlt_div (by positivity)
  exact ⟨h1.trans hx1, hx2.trans h2⟩

private noncomputable def stageCover (t s : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ j ∈ activeN t s k, toEuc1 '' dyadIcc (scaleN t s k) j

private noncomputable def cantorExSet (t s : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋂ k : ℕ, stageCover t s k

private lemma isCompact_cantorExSet (t s : ℝ) : IsCompact (cantorExSet t s) := by
  have hcomp : ∀ k : ℕ, IsCompact (stageCover t s k) := fun k ↦
    (activeN t s k).finite_toSet.isCompact_biUnion fun j _ ↦
      isCompact_Icc.image isometry_toEuc1.continuous
  exact (hcomp 0).of_isClosed_subset (isClosed_iInter fun k ↦ (hcomp k).isClosed)
    (Set.iInter_subset _ 0)

private lemma leftEndpoint_mem_dyadIcc (n j : ℕ) : (j : ℝ) * (2 : ℝ)⁻¹ ^ n ∈ dyadIcc n j := by
  rw [dyadIcc, Set.mem_Icc, add_mul, one_mul]
  exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩

private lemma mul_pow_two_inv_eq {m n i : ℕ} (hmn : m ≤ n) :
    ((i * 2 ^ (n - m) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n = (i : ℝ) * (2 : ℝ)⁻¹ ^ m := by
  have hpow : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ (n - m))⁻¹ := by
    rw [← inv_pow, ← pow_add, Nat.add_sub_of_le hmn]
  push_cast; rw [hpow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (n - m)).ne']

private lemma leftEndpoint_mem_cantorExSet {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {k j : ℕ} (hj : j ∈ activeN t s k) :
    toEuc1 ((j : ℝ) * (2 : ℝ)⁻¹ ^ (scaleN t s k)) ∈ cantorExSet t s := by
  refine Set.mem_iInter.mpr fun r ↦ ?_
  by_cases hkr : k ≤ r
  · refine Set.mem_iUnion₂.mpr ⟨j * 2 ^ (scaleN t s r - scaleN t s k),
      mul_mem_activeN_of_le ht hts hs hkr hj, (j : ℝ) * (2 : ℝ)⁻¹ ^ (scaleN t s k), ?_, rfl⟩
    rw [← mul_pow_two_inv_eq ((scaleN_strictMono ht hts hs).monotone hkr)]
    exact leftEndpoint_mem_dyadIcc _ _
  · have hrk : r ≤ k := le_of_not_ge hkr
    exact Set.mem_iUnion₂.mpr ⟨j / 2 ^ (scaleN t s k - scaleN t s r),
      div_mem_activeN_of_le ht hts hs hrk hj, (j : ℝ) * (2 : ℝ)⁻¹ ^ (scaleN t s k),
      dyadIcc_subset_dyadIcc_div ((scaleN_strictMono ht hts hs).monotone hrk)
        (leftEndpoint_mem_dyadIcc _ _), rfl⟩

private lemma leftEndpoint_activeM_mem_cantorExSet {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) {k i : ℕ} (hi : i ∈ activeM t s k) :
    toEuc1 ((i : ℝ) * (2 : ℝ)⁻¹ ^ (scaleM t s k)) ∈ cantorExSet t s := by
  have hmem : i * 2 ^ (scaleN t s (k + 1) - scaleM t s k) ∈ activeN t s (k + 1) := by
    rw [activeN_succ_eq]; exact Finset.mem_image_of_mem _ hi
  have hpt := leftEndpoint_mem_cantorExSet ht hts hs hmem
  rwa [mul_pow_two_inv_eq (scaleM_lt_scaleN_succ ht hts hs k).le] at hpt

private lemma leftEndpoint_activeLevel_mem_cantorExSet {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) {m i : ℕ} (hm : scaleN t s 0 ≤ m) (hi : i ∈ activeLevel t s m) :
    toEuc1 ((i : ℝ) * (2 : ℝ)⁻¹ ^ m) ∈ cantorExSet t s := by
  have hpt := leftEndpoint_mem_cantorExSet ht hts hs
    (mul_mem_activeN_succ_of_mem_activeLevel ht hts hs hm hi)
  rwa [mul_pow_two_inv_eq (stageIdx_spec ht hts hs hm).2.le] at hpt

private lemma cantorExSet_subset_activeLevel_biUnion {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) {m : ℕ} (hm : scaleN t s 0 ≤ m) :
    cantorExSet t s ⊆ ⋃ i ∈ activeLevel t s m, toEuc1 '' dyadIcc m i := by
  intro x hx
  rcases Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx (stageIdx t s m + 1)) with ⟨j, hj, y, hy, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨j / 2 ^ (scaleN t s (stageIdx t s m + 1) - m),
    div_mem_activeLevel_of_mem_activeN_succ ht hts hs hm hj, y,
    dyadIcc_subset_dyadIcc_div (stageIdx_spec ht hts hs hm).2.le hy, rfl⟩

/-! #### Upper bound $\dim_{\mathrm{P}} E_1 \le \overline{\dim}_{\mathrm{B}} E_1 \le s$ -/

private lemma packingDim_cantorExSet_le {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    Metric.packingDim (cantorExSet t s) ≤ ENNReal.ofReal s := by
  refine (Metric.packingDim_le_upperBoxDim _).trans ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have hs0 : 0 < s := ht.trans hts
  let u : ℝ≥0 := ⟨s + (ε : ℝ), by positivity⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_nat_mul_two_rpow_neg hε0).eventually (ge_mem_nhds zero_lt_one))
  let m₀ : ℕ := max (scaleN t s 0) M₀
  let C_real : ℝ := max ((activeLevel t s m₀).card : ℝ) ((2 : ℝ) ^ (u : ℝ))
  have hC_pos : 0 < C_real := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let C : ℝ≥0 := ⟨C_real, hC_pos.le⟩
  have hscaling : HasBoxScaling C u (cantorExSet t s) := by
    rw [hasBoxScaling_iff]
    refine ⟨(isCompact_cantorExSet t s).isBounded, fun r hr0 hr1 ↦ ?_⟩
    have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr0
    have hcov_level : ∀ m : ℕ, scaleN t s 0 ≤ m → (2 : ℝ)⁻¹ ^ m ≤ (r : ℝ) →
        Metric.coveringNumber r (cantorExSet t s) ≤ ((activeLevel t s m).card : ℕ∞) := by
      intro m hm hmr
      let f : ℕ → EuclideanSpace ℝ (Fin 1) := fun i ↦ toEuc1 ((i : ℝ) * (2 : ℝ)⁻¹ ^ m)
      let S : Finset (EuclideanSpace ℝ (Fin 1)) := (activeLevel t s m).image f
      have hS_sub : (S : Set (EuclideanSpace ℝ (Fin 1))) ⊆ cantorExSet t s := by
        intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx
        rcases hx with ⟨i, hi, rfl⟩
        exact leftEndpoint_activeLevel_mem_cantorExSet ht hts hs hm hi
      have hS_cov : Metric.IsCover r (cantorExSet t s) (S : Set (EuclideanSpace ℝ (Fin 1))) := by
        intro x hx
        rcases Set.mem_iUnion₂.mp (cantorExSet_subset_activeLevel_biUnion ht hts hs hm hx) with
          ⟨i, hi, y, ⟨hy1, hy2⟩, rfl⟩
        refine ⟨f i, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hi), ?_⟩
        change edist (toEuc1 y) (f i) ≤ (r : ℝ≥0∞)
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [isometry_toEuc1.dist_eq, Real.dist_eq]
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hmr
      calc Metric.coveringNumber r (cantorExSet t s)
          ≤ (S : Set (EuclideanSpace ℝ (Fin 1))).encard := hS_cov.coveringNumber_le_encard hS_sub
        _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
        _ ≤ ((activeLevel t s m).card : ℕ∞) := by exact_mod_cast Finset.card_image_le
    by_cases hr_big : (2 : ℝ)⁻¹ ^ m₀ ≤ (r : ℝ)
    · have h1 : (1 : ℝ) ≤ (r : ℝ)⁻¹ ^ (u : ℝ) :=
        Real.one_le_rpow ((one_le_inv₀ hr_pos).mpr (by exact_mod_cast hr1)) u.2
      have hCr : ((activeLevel t s m₀).card : ℝ) ≤ C_real * (r : ℝ)⁻¹ ^ (u : ℝ) := by
        calc ((activeLevel t s m₀).card : ℝ) ≤ C_real := le_max_left _ _
          _ = C_real * 1 := (mul_one _).symm
          _ ≤ C_real * (r : ℝ)⁻¹ ^ (u : ℝ) := mul_le_mul_of_nonneg_left h1 hC_pos.le
      calc (Metric.coveringNumber r (cantorExSet t s) : ℝ≥0∞)
          ≤ (((activeLevel t s m₀).card : ℕ∞) : ℝ≥0∞) := by
            exact_mod_cast hcov_level m₀ (le_max_left _ _) hr_big
        _ = ENNReal.ofReal ((activeLevel t s m₀).card : ℝ) := by simp
        _ ≤ ENNReal.ofReal (C_real * (r : ℝ)⁻¹ ^ (u : ℝ)) := ENNReal.ofReal_le_ofReal hCr
        _ = ↑(C * r⁻¹ ^ (u : ℝ)) := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
    · push Not at hr_big
      have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m ≤ (r : ℝ) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
          (by norm_num)).eventually (ge_mem_nhds hr_pos)).exists
      classical
      let m := Nat.find hex
      have hm_le : (2 : ℝ)⁻¹ ^ m ≤ (r : ℝ) := Nat.find_spec hex
      have hm_ge : m₀ < m := by
        by_contra! hle
        linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hle]
      have h1_le_m : 1 ≤ m := by
        have h2 : 2 ≤ scaleN t s 0 := add_two_le_scaleN ht hts hs 0
        have : scaleN t s 0 ≤ m₀ := le_max_left _ _
        omega
      have hprev : (r : ℝ) < (2 : ℝ)⁻¹ ^ (m - 1) :=
        lt_of_not_ge (Nat.find_min hex (show m - 1 < m by omega))
      have hm_bound : ((activeLevel t s m).card : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) * (m : ℝ)) := by
        have hmul : (m : ℝ) * (2 : ℝ) ^ (s * (m : ℝ)) =
            ((m : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * (m : ℝ))) * (2 : ℝ) ^ ((u : ℝ) * (m : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; change s * (m : ℝ) = -(ε : ℝ) * (m : ℝ) + (s + (ε : ℝ)) * (m : ℝ); ring
        calc ((activeLevel t s m).card : ℝ)
            ≤ (m : ℝ) * (2 : ℝ) ^ (s * (m : ℝ)) :=
              activeLevel_card_le ht hts hs ((le_max_left _ _).trans hm_ge.le)
          _ = ((m : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * (m : ℝ))) * (2 : ℝ) ^ ((u : ℝ) * (m : ℝ)) := hmul
          _ ≤ 1 * (2 : ℝ) ^ ((u : ℝ) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right (hM₀ m ((le_max_right _ _).trans hm_ge.le)) (by positivity)
          _ = (2 : ℝ) ^ ((u : ℝ) * (m : ℝ)) := one_mul _
      have h2m_le : (2 : ℝ) ^ ((u : ℝ) * (m : ℝ)) ≤ C_real * (r : ℝ)⁻¹ ^ (u : ℝ) := by
        have h2m1 : (2 : ℝ) ^ (m - 1) ≤ (r : ℝ)⁻¹ := by
          simpa [inv_pow] using inv_anti₀ hr_pos hprev.le
        have hpow_u : (2 : ℝ) ^ ((u : ℝ) * ((m - 1 : ℕ) : ℝ)) ≤ (r : ℝ)⁻¹ ^ (u : ℝ) := by
          rw [show (2 : ℝ) ^ ((u : ℝ) * ((m - 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (m - 1)) ^ (u : ℝ) by
            rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]]
          exact Real.rpow_le_rpow (by positivity) h2m1 u.2
        have hsplit : (2 : ℝ) ^ ((u : ℝ) * (m : ℝ)) =
            (2 : ℝ) ^ (u : ℝ) * (2 : ℝ) ^ ((u : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub h1_le_m]; congr 1; ring
        rw [hsplit]; exact mul_le_mul (le_max_right _ _) hpow_u (by positivity) hC_pos.le
      calc (Metric.coveringNumber r (cantorExSet t s) : ℝ≥0∞)
          ≤ (((activeLevel t s m).card : ℕ∞) : ℝ≥0∞) := by
            exact_mod_cast hcov_level m ((le_max_left _ _).trans hm_ge.le) hm_le
        _ = ENNReal.ofReal ((activeLevel t s m).card : ℝ) := by simp
        _ ≤ ENNReal.ofReal (C_real * (r : ℝ)⁻¹ ^ (u : ℝ)) :=
            ENNReal.ofReal_le_ofReal (hm_bound.trans h2m_le)
        _ = ↑(C * r⁻¹ ^ (u : ℝ)) := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  calc upperBoxDim (cantorExSet t s) ≤ (u : ℝ≥0∞) := upperBoxDim_le_of_hasBoxScaling hscaling
    _ = ENNReal.ofReal s + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := ε),
          ← ENNReal.ofReal_add hs0.le hε0.le]; rfl

/-! #### Upper bound $\overline{\dim}_{\mathrm{C}} E_1 \le t$ -/

private lemma upperCorrelationDimSet_cantorExSet_le {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) :
    upperCorrelationDimSet (cantorExSet t s) ≤ ENNReal.ofReal t := by
  rw [upperCorrelationDimSet_eq_iSup_exists_dyadicCube_le]
  refine iSup_le fun u ↦ iSup_le fun _ ↦ iSup_le fun ⟨μ, hμ, m_seq, hm_mono, hcube⟩ ↦ ?_
  by_contra! hgt
  have hu_gt : t < u := by by_contra! h; exact hgt.not_ge (ENNReal.ofReal_le_ofReal h)
  have hu_pos : 0 < u := ht.trans hu_gt
  have hε : 0 < u - t := sub_pos.mpr hu_gt
  have : IsProbabilityMeasure μ := hμ.1
  have hμ_sing : ∀ x : EuclideanSpace ℝ (Fin 1), μ {x} = 0 := by
    intro x
    have hle_seq : ∀ l : ℕ, μ {x} ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (m_seq l)) ^ u) := fun l ↦
      (measure_mono (Set.singleton_subset_iff.mpr
        (mem_euclideanDyadicCubeOf_self (m_seq l) x))).trans
        (hcube l _ (euclideanDyadicCube_mem_euclideanDyadicCubes _ _))
    have htend : Tendsto (fun l : ℕ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (m_seq l)) ^ u))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun l : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m_seq l)) ^ u) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hu_pos.ne'] using
          ((Real.continuous_rpow_const hu_pos.le).tendsto 0).comp
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
              (by norm_num)).comp hm_mono.tendsto_atTop)
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h1
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_seq) zero_le
  have htwo_supp : ∃ x ∈ μ.support, ∃ y ∈ μ.support, x ≠ y := by
    by_contra! hsub
    have hsupp1 : μ μ.support = 1 := by
      rw [← measure_univ (μ := μ)]
      exact le_antisymm (measure_mono (Set.subset_univ _)) <|
        (measure_mono (show Set.univ ⊆ μ.support ∪ (μ.support)ᶜ by simp)).trans <|
          (measure_union_le _ _).trans (by rw [Measure.measure_compl_support, add_zero])
    rcases Set.eq_empty_or_nonempty μ.support with hemp | ⟨x, hx⟩
    · rw [hemp, measure_empty] at hsupp1; exact zero_ne_one hsupp1
    · have := (hsupp1.symm.trans_le (measure_mono fun y hy ↦
        Set.mem_singleton_iff.mpr (hsub y hy x hx))).trans_eq (hμ_sing x)
      exact one_ne_zero (le_antisymm this zero_le)
  obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := htwo_supp
  let δ : ℝ := dist x₁ x₂ / 4
  have hδ_pos : 0 < δ := div_pos (dist_pos.mpr hne12) (by norm_num)
  obtain ⟨k₀, hk₀_lt⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
    (by norm_num)).comp (scaleN_strictMono ht hts hs).tendsto_atTop).eventually
    (gt_mem_nhds hδ_pos)).exists
  dsimp only [Function.comp_def] at hk₀_lt
  have hfind_block : ∀ x ∈ μ.support, ∃ j ∈ activeN t s k₀,
      0 < μ (Metric.ball x δ ∩ toEuc1 '' dyadIcc (scaleN t s k₀) j) := by
    intro x hx
    have hball_pos : 0 < μ (Metric.ball x δ) :=
      (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hδ_pos)
    have hsub : Metric.ball x δ ⊆
        (⋃ j ∈ activeN t s k₀, Metric.ball x δ ∩ toEuc1 '' dyadIcc (scaleN t s k₀) j) ∪
          (cantorExSet t s)ᶜ := by
      intro z hz
      by_cases hzE : z ∈ cantorExSet t s
      · rcases Set.mem_iUnion₂.mp (Set.mem_iInter.mp hzE k₀) with ⟨j, hj, hy⟩
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj, hz, hy⟩)
      · exact Or.inr hzE
    by_contra! hzero
    have hnull : μ (Metric.ball x δ) ≤ 0 := by
      calc μ (Metric.ball x δ)
          ≤ μ (⋃ j ∈ activeN t s k₀, Metric.ball x δ ∩ toEuc1 '' dyadIcc (scaleN t s k₀) j) +
              μ (cantorExSet t s)ᶜ := (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ (∑ j ∈ activeN t s k₀, μ (Metric.ball x δ ∩ toEuc1 '' dyadIcc (scaleN t s k₀) j)) +
              0 := by rw [hμ.2]; exact add_le_add_left (measure_biUnion_finset_le _ _) _
        _ = 0 := by
            rw [add_zero, Finset.sum_eq_zero fun j hj ↦ nonpos_iff_eq_zero.mp (hzero j hj)]
    exact hball_pos.not_ge hnull
  obtain ⟨j₁, hj₁, hpos₁⟩ := hfind_block x₁ hx₁
  obtain ⟨j₂, hj₂, hpos₂⟩ := hfind_block x₂ hx₂
  have hj₁₂ : j₁ ≠ j₂ := by
    intro heq; subst heq
    have hne1 : (Metric.ball x₁ δ ∩ toEuc1 '' dyadIcc (scaleN t s k₀) j₁).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hpos₁; exact hpos₁.false
    have hne2 : (Metric.ball x₂ δ ∩ toEuc1 '' dyadIcc (scaleN t s k₀) j₁).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hpos₂; exact hpos₂.false
    obtain ⟨_, hz₁B, y₁, hy₁, rfl⟩ := hne1
    obtain ⟨_, hz₂B, y₂, hy₂, rfl⟩ := hne2
    have hd1 : dist (toEuc1 y₁) x₁ < δ := Metric.mem_ball.mp hz₁B
    have hd2 : dist (toEuc1 y₂) x₂ < δ := Metric.mem_ball.mp hz₂B
    have hd12 : dist (toEuc1 y₁) (toEuc1 y₂) ≤ (2 : ℝ)⁻¹ ^ (scaleN t s k₀) := by
      rw [isometry_toEuc1.dist_eq, Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
    linarith [dist_triangle x₁ (toEuc1 y₁) x₂, dist_triangle (toEuc1 y₁) (toEuc1 y₂) x₂,
      dist_comm x₁ (toEuc1 y₁), show dist x₁ x₂ = 4 * δ by dsimp [δ]; ring]
  have hμ_Ioo_pos : ∀ j : ℕ, 0 < μ (toEuc1 '' dyadIcc (scaleN t s k₀) j) →
      0 < μ (toEuc1 '' dyadIoo (scaleN t s k₀) j) := by
    intro j hpos
    have hsub : toEuc1 '' dyadIcc (scaleN t s k₀) j ⊆
        toEuc1 '' dyadIoo (scaleN t s k₀) j ∪
          {toEuc1 ((j : ℝ) * (2 : ℝ)⁻¹ ^ (scaleN t s k₀))} ∪
          {toEuc1 (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (scaleN t s k₀))} := by
      rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
      rcases lt_or_eq_of_le hy1 with h1 | rfl
      · rcases lt_or_eq_of_le hy2 with h2 | rfl
        · exact Or.inl (Or.inl ⟨y, ⟨h1, h2⟩, rfl⟩)
        · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl)
    by_contra! hzero
    have hle : μ (toEuc1 '' dyadIcc (scaleN t s k₀) j) ≤ 0 := by
      calc μ (toEuc1 '' dyadIcc (scaleN t s k₀) j)
          ≤ μ (toEuc1 '' dyadIoo (scaleN t s k₀) j) +
              μ {toEuc1 ((j : ℝ) * (2 : ℝ)⁻¹ ^ (scaleN t s k₀))} +
              μ {toEuc1 (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (scaleN t s k₀))} :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans
              (add_le_add_left (measure_union_le _ _) _))
        _ = 0 := by rw [nonpos_iff_eq_zero.mp hzero, hμ_sing, hμ_sing]; simp
    exact hpos.not_ge hle
  have hIoo₁_pos : 0 < μ (toEuc1 '' dyadIoo (scaleN t s k₀) j₁) :=
    hμ_Ioo_pos j₁ (hpos₁.trans_le (measure_mono Set.inter_subset_right))
  have hIoo₂_pos : 0 < μ (toEuc1 '' dyadIoo (scaleN t s k₀) j₂) :=
    hμ_Ioo_pos j₂ (hpos₂.trans_le (measure_mono Set.inter_subset_right))
  have hblock_bound : ∀ (l j : ℕ), scaleN t s (k₀ + 1) ≤ m_seq l →
      desig t s (stageIdx t s (m_seq l)) /
        2 ^ (scaleN t s (stageIdx t s (m_seq l)) - scaleN t s k₀) ≠ j →
      μ (toEuc1 '' dyadIoo (scaleN t s k₀) j) ≤
        ENNReal.ofReal (2 * (m_seq l : ℝ) * (2 : ℝ) ^ (-(u - t) * (m_seq l : ℝ))) := by
    intro l j hml hne
    let m := m_seq l
    have hm0 : scaleN t s 0 ≤ m :=
      ((scaleN_strictMono ht hts hs).monotone (Nat.zero_le _)).trans hml
    have hNk₀_le_m : scaleN t s k₀ ≤ m :=
      ((scaleN_strictMono ht hts hs).monotone (Nat.le_succ k₀)).trans hml
    let F := (activeLevel t s m).filter (fun i ↦ i / 2 ^ (m - scaleN t s k₀) = j)
    have hsub : toEuc1 '' dyadIoo (scaleN t s k₀) j ⊆
        (⋃ i ∈ F, toEuc1 '' dyadIcc m i) ∪ (cantorExSet t s)ᶜ := by
      rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
      by_cases hxE : toEuc1 y ∈ cantorExSet t s
      · rcases Set.mem_iUnion₂.mp (cantorExSet_subset_activeLevel_biUnion ht hts hs hm0 hxE) with
          ⟨i, hiL, y', ⟨hy'1, hy'2⟩, heq⟩
        have hyy' : y' = y := isometry_toEuc1.injective heq
        subst hyy'
        refine Or.inl (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hiL, ?_⟩, y', ⟨hy'1, hy'2⟩,
          rfl⟩)
        have hpow : (2 : ℝ)⁻¹ ^ (scaleN t s k₀) =
            (2 : ℝ) ^ (m - scaleN t s k₀) * (2 : ℝ)⁻¹ ^ m := by
          rw [inv_pow, inv_pow, show (2 : ℝ) ^ m =
            (2 : ℝ) ^ (scaleN t s k₀) * (2 : ℝ) ^ (m - scaleN t s k₀) by
              rw [← pow_add, Nat.add_sub_of_le hNk₀_le_m]]
          field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (scaleN t s k₀)).ne']
        have hposm : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
        have hlt1 : (j : ℝ) * (2 : ℝ) ^ (m - scaleN t s k₀) < (i : ℝ) + 1 :=
          lt_of_mul_lt_mul_right (by rw [mul_assoc, ← hpow]; exact hy1.trans_le hy'2) hposm.le
        have hlt2 : (i : ℝ) < ((j : ℝ) + 1) * (2 : ℝ) ^ (m - scaleN t s k₀) :=
          lt_of_mul_lt_mul_right (by rw [mul_assoc, ← hpow]; exact hy'1.trans_lt hy2) hposm.le
        have hnat1 : j * 2 ^ (m - scaleN t s k₀) ≤ i := by
          have : j * 2 ^ (m - scaleN t s k₀) < i + 1 := by exact_mod_cast hlt1
          omega
        have hnat2 : i < (j + 1) * 2 ^ (m - scaleN t s k₀) := by exact_mod_cast hlt2
        exact le_antisymm
          (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hnat2))
          ((Nat.le_div_iff_mul_le (by positivity)).mpr hnat1)
      · exact Or.inr hxE
    have hcube_Icc : ∀ i : ℕ, μ (toEuc1 '' dyadIcc m i) ≤
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ u) := by
      intro i
      have hsub_cube : toEuc1 '' dyadIcc m i ⊆
          euclideanDyadicCube m (fun _ : Fin 1 ↦ (i : ℤ)) ∪
            {toEuc1 ((i : ℝ) * (2 : ℝ)⁻¹ ^ m)} := by
        rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
        rcases lt_or_eq_of_le hy1 with h1 | rfl
        · exact Or.inl fun idx ↦ by fin_cases idx; simpa [toEuc1] using And.intro h1 hy2
        · exact Or.inr rfl
      calc μ (toEuc1 '' dyadIcc m i)
          ≤ μ (euclideanDyadicCube m (fun _ : Fin 1 ↦ (i : ℤ))) +
              μ {toEuc1 ((i : ℝ) * (2 : ℝ)⁻¹ ^ m)} :=
            (measure_mono hsub_cube).trans (measure_union_le _ _)
        _ = μ (euclideanDyadicCube m (fun _ : Fin 1 ↦ (i : ℤ))) := by rw [hμ_sing, add_zero]
        _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ u) :=
            hcube l _ (euclideanDyadicCube_mem_euclideanDyadicCubes _ _)
    calc μ (toEuc1 '' dyadIoo (scaleN t s k₀) j)
        ≤ μ (⋃ i ∈ F, toEuc1 '' dyadIcc m i) + μ (cantorExSet t s)ᶜ :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ (∑ i ∈ F, μ (toEuc1 '' dyadIcc m i)) + 0 := by
          rw [hμ.2]; exact add_le_add_left (measure_biUnion_finset_le _ _) _
      _ ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ u) := by
          rw [add_zero]; exact (Finset.sum_le_sum fun i _ ↦ hcube_Icc i).trans_eq (by simp)
      _ = ENNReal.ofReal ((F.card : ℝ) * (((2 : ℝ)⁻¹ ^ m) ^ u)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) * t + 1)) * (((2 : ℝ)⁻¹ ^ m) ^ u)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (card_filter_activeLevel_quiet_le ht hts hs hml hne) (by positivity))
      _ = ENNReal.ofReal (2 * (m : ℝ) * (2 : ℝ) ^ (-(u - t) * (m : ℝ))) := by
          congr 1
          have hpow : ((2 : ℝ)⁻¹ ^ m) ^ u = (2 : ℝ) ^ (-(m : ℝ) * u) := by
            rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          rw [hpow, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show (m : ℝ) * t + 1 + -(m : ℝ) * u = 1 + (-(u - t) * (m : ℝ)) by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          ring
  have hlim_zero : Tendsto
      (fun l : ℕ ↦ ENNReal.ofReal (2 * (m_seq l : ℝ) * (2 : ℝ) ^ (-(u - t) * (m_seq l : ℝ))))
      atTop (𝓝 0) := by
    have hreal : Tendsto
        (fun l : ℕ ↦ 2 * (m_seq l : ℝ) * (2 : ℝ) ^ (-(u - t) * (m_seq l : ℝ))) atTop (𝓝 0) := by
      have h1 := ((tendsto_nat_mul_two_rpow_neg hε).comp hm_mono.tendsto_atTop).const_mul (2 : ℝ)
      simpa [Function.comp_def, mul_assoc] using h1
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp <|
    (hm_mono.tendsto_atTop.eventually (eventually_ge_atTop (scaleN t s (k₀ + 1)))).and
      (hlim_zero.eventually (gt_mem_nhds (lt_min hIoo₁_pos hIoo₂_pos)))
  have hspec := hL₁ L₁ le_rfl
  by_cases h1 : desig t s (stageIdx t s (m_seq L₁)) /
      2 ^ (scaleN t s (stageIdx t s (m_seq L₁)) - scaleN t s k₀) = j₁
  · exact (hspec.2.trans_le (min_le_right _ _)).not_ge
      (hblock_bound L₁ j₂ hspec.1 (by rw [h1]; exact hj₁₂))
  · exact (hspec.2.trans_le (min_le_left _ _)).not_ge (hblock_bound L₁ j₁ hspec.1 h1)

/-! #### Lower bound $s \le \dim_{\mathrm{P}} E_1$ via Baire's Category Theorem -/

private lemma ofReal_le_packingDim_cantorExSet {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    ENNReal.ofReal s ≤ Metric.packingDim (cantorExSet t s) := by
  by_contra! hlt
  obtain ⟨s', hs'_lt, hpack0⟩ := Metric.exists_packingOuterMeasure_eq_zero_of_packingDim_lt hlt
  have hs'_lt_real : (s' : ℝ) < s := by
    rw [← ENNReal.ofReal_coe_nnreal] at hs'_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hts)).mp hs'_lt
  rw [MeasureTheory.packingOuterMeasure_apply] at hpack0
  have hlt1 : (⨅ (F : ℕ → Set (EuclideanSpace ℝ (Fin 1))) (_ : cantorExSet t s ⊆ ⋃ i, F i),
      ∑' i, MeasureTheory.packingPreMeasure (s' : ℝ) (F i)) < 1 := by
    rw [hpack0]; exact zero_lt_one
  obtain ⟨F, hF_cov, hF_sum⟩ := by simpa only [iInf_lt_iff] using hlt1
  let E := cantorExSet t s
  have : CompleteSpace ↥E := (isCompact_cantorExSet t s).isClosed.completeSpace_coe
  have : Nonempty ↥E :=
    ⟨⟨toEuc1 ((0 : ℕ) * (2 : ℝ)⁻¹ ^ (scaleN t s 0)),
      leftEndpoint_mem_cantorExSet ht hts hs (activeN_zero_and_desig ht hts hs 0).1⟩⟩
  obtain ⟨i, ⟨⟨x₀, hx₀E⟩, hx₀_int⟩⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i ↦ isClosed_closure.preimage continuous_subtype_val) (by
      ext ⟨x, hx⟩
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hF_cov hx)
      exact ⟨j, subset_closure hj⟩)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  obtain ⟨k₀, hk₀_lt⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
    (by norm_num)).comp (scaleN_strictMono ht hts hs).tendsto_atTop).eventually
    (gt_mem_nhds (half_pos hη_pos))).exists
  dsimp only [Function.comp_def] at hk₀_lt
  rcases Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx₀E k₀) with ⟨j₀, hj₀, y₀, hy₀, hy₀_eq⟩
  have hpre_fin : MeasureTheory.packingPreMeasure (s' : ℝ) (closure (F i)) < ⊤ := by
    rw [MeasureTheory.packingPreMeasure_closure]
    exact (le_tsum (fun j ↦ MeasureTheory.packingPreMeasure (s' : ℝ) (F j)) i).trans_lt
      (hF_sum.trans ENNReal.one_lt_top)
  have hpre_top : ∀ B : ℝ, 0 < B →
      ENNReal.ofReal B ≤ MeasureTheory.packingPreMeasure (s' : ℝ) (closure (F i)) := by
    intro B _
    rw [MeasureTheory.le_packingPreMeasure_iff]
    intro δ hδ
    have hM_mono : StrictMono (scaleM t s) := strictMono_nat_of_lt_succ fun k ↦
      (scaleM_lt_scaleN_succ ht hts hs k).trans (scaleN_lt_scaleM ht hts hs (k + 1))
    have htend_exp : Tendsto
        (fun k : ℕ ↦ (2 : ℝ) ^ ((s - (s' : ℝ)) * (scaleM t s k : ℝ) - (1 - s) - (s' : ℝ)))
        atTop atTop := by
      have hlin : Tendsto
          (fun k : ℕ ↦ (s - (s' : ℝ)) * (scaleM t s k : ℝ) - (1 - s) - (s' : ℝ)) atTop atTop :=
        (((tendsto_natCast_atTop_atTop.comp hM_mono.tendsto_atTop).const_mul_atTop
          (sub_pos.mpr hs'_lt_real)).atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
      have h2top : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atTop atTop := by
        have heq : (fun x : ℝ ↦ (2 : ℝ) ^ x) = fun x : ℝ ↦ Real.exp (Real.log 2 * x) := by
          ext x; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [heq]; exact Real.tendsto_exp_atTop.comp
          (tendsto_id.const_mul_atTop (Real.log_pos (by norm_num)))
      exact h2top.comp hlin
    have htend_rad : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (scaleM t s k + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
        ((strictMono_id.add_const 2).comp hM_mono).tendsto_atTop
    obtain ⟨K, hK⟩ := eventually_atTop.mp <|
      (htend_rad.eventually (ge_mem_nhds hδ)).and (htend_exp.eventually (eventually_ge_atTop B))
    obtain ⟨k, hk, hdk_eq⟩ := exists_ge_desig_div_eq ht hts hs hj₀ K
    have hk₀_le_k : k₀ ≤ k := (le_max_left k₀ K).trans hk
    have hspec := hK k ((le_max_right k₀ K).trans hk)
    let p : ℕ := scaleM t s k - scaleN t s k
    let pts : Fin (2 ^ p) → EuclideanSpace ℝ (Fin 1) :=
      fun c ↦ toEuc1 (((desig t s k * 2 ^ p + c.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (scaleM t s k))
    let rad : Fin (2 ^ p) → ℝ := fun _ ↦ (2 : ℝ)⁻¹ ^ (scaleM t s k + 2)
    have hpack : Metric.IsClosedBallPacking δ (closure (F i)) pts rad := by
      rw [Metric.isClosedBallPacking_iff]
      refine ⟨fun c ↦ ?_, fun _ ↦ ⟨by positivity, hspec.1⟩, fun c₁ c₂ hne ↦ ?_⟩
      · have hmemE : pts c ∈ E := leftEndpoint_activeM_mem_cantorExSet ht hts hs
          (mem_activeM_iff.mpr (Or.inl ⟨c.1, c.2, rfl⟩))
        have hNk₀ := (scaleN_strictMono ht hts hs).monotone hk₀_le_k
        have hNkM := (scaleN_lt_scaleM ht hts hs k).le
        have hdiv : (desig t s k * 2 ^ p + c.1) / 2 ^ (scaleM t s k - scaleN t s k₀) = j₀ := by
          have hsub : scaleM t s k - scaleN t s k₀ = p + (scaleN t s k - scaleN t s k₀) := by
            dsimp [p]; omega
          rw [hsub, div_pow_add_eq, mul_add_div_eq (by positivity) c.2, hdk_eq,
            Nat.mul_div_cancel _ (by positivity)]
        have hsub_dyad : ((desig t s k * 2 ^ p + c.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (scaleM t s k) ∈
            dyadIcc (scaleN t s k₀) j₀ :=
          hdiv ▸ dyadIcc_subset_dyadIcc_div (hNk₀.trans hNkM) (leftEndpoint_mem_dyadIcc _ _)
        refine hη_sub (show dist (⟨pts c, hmemE⟩ : ↥E) ⟨x₀, hx₀E⟩ < η from ?_)
        change dist (pts c) x₀ < η
        rw [← hy₀_eq, isometry_toEuc1.dist_eq, Real.dist_eq]
        have hle_len : |((desig t s k * 2 ^ p + c.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (scaleM t s k) -
            y₀| ≤ (2 : ℝ)⁻¹ ^ (scaleN t s k₀) :=
          abs_le.mpr ⟨by linarith [hsub_dyad.1, hy₀.2], by linarith [hsub_dyad.2, hy₀.1]⟩
        linarith
      · change Disjoint (Metric.closedBall (pts c₁) (rad c₁)) (Metric.closedBall (pts c₂) (rad c₂))
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        rw [Metric.mem_closedBall] at hz₁ hz₂
        have htri : dist (pts c₁) (pts c₂) ≤ rad c₁ + rad c₂ :=
          (dist_triangle_left _ _ z).trans (add_le_add hz₁ hz₂)
        have hsep : (2 : ℝ)⁻¹ ^ (scaleM t s k) ≤ dist (pts c₁) (pts c₂) := by
          rw [isometry_toEuc1.dist_eq, Real.dist_eq,
            show ((desig t s k * 2 ^ p + c₁.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (scaleM t s k) -
              ((desig t s k * 2 ^ p + c₂.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (scaleM t s k) =
              ((c₁.1 : ℝ) - (c₂.1 : ℝ)) * (2 : ℝ)⁻¹ ^ (scaleM t s k) by push_cast; ring,
            abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (scaleM t s k))]
          have habs1 : (1 : ℝ) ≤ |(c₁.1 : ℝ) - (c₂.1 : ℝ)| := by
            rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
            · have : (c₁.1 : ℝ) + 1 ≤ (c₂.1 : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have : (c₂.1 : ℝ) + 1 ≤ (c₁.1 : ℝ) := by exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]; linarith
          simpa using mul_le_mul_of_nonneg_right habs1 (by positivity :
            (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (scaleM t s k))
        have hrad_sum : rad c₁ + rad c₂ = (2 : ℝ)⁻¹ ^ (scaleM t s k + 1) := by
          dsimp [rad]; rw [pow_succ]; ring
        have hlt_pow : (2 : ℝ)⁻¹ ^ (scaleM t s k + 1) < (2 : ℝ)⁻¹ ^ (scaleM t s k) :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self _)
        linarith
    have hsum_le :=
      MeasureTheory.le_packingPreMeasureAux_of_isClosedBallPacking (s := (s' : ℝ)) hpack
    have hlhs : ENNReal.ofReal B ≤ ∑ c : Fin (2 ^ p), ENNReal.ofReal (2 * rad c) ^ (s' : ℝ) := by
      dsimp only [rad]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * (2 : ℝ)⁻¹ ^ (scaleM t s k + 2)),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show 2 * (2 : ℝ)⁻¹ ^ (scaleM t s k + 2) = (2 : ℝ)⁻¹ ^ (scaleM t s k + 1) by
        rw [pow_succ]; ring]
      have h2p : ((2 ^ p : ℕ) : ℝ) = (2 : ℝ) ^ ((scaleM t s k : ℝ) - (scaleN t s k : ℝ)) := by
        rw [← Nat.cast_sub (scaleN_lt_scaleM ht hts hs k).le, Real.rpow_natCast]; push_cast; rfl
      have hrp : ((2 : ℝ)⁻¹ ^ (scaleM t s k + 1)) ^ (s' : ℝ) =
          (2 : ℝ) ^ (-(s' : ℝ) * ((scaleM t s k : ℝ) + 1)) := by
        rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; push_cast; ring
      rw [h2p, hrp, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine hspec.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      linarith [scaleM_sub_scaleN_gt (t := t) hs k]
    exact hlhs.trans hsum_le
  have hcontra := hpre_top ((MeasureTheory.packingPreMeasure (s' : ℝ) (closure (F i))).toReal + 1)
    (by positivity)
  have hlt_top : MeasureTheory.packingPreMeasure (s' : ℝ) (closure (F i)) <
      ENNReal.ofReal ((MeasureTheory.packingPreMeasure (s' : ℝ) (closure (F i))).toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
      ENNReal.ofReal_toReal hpre_fin.ne, ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hpre_fin.ne one_ne_zero
  exact hlt_top.not_ge hcontra

end CantorExSet

/-! ### 4. Proposition 3.3 in Arbitrary Dimension $d \ge 1$ -/

/-- For every ambient dimension $d \ge 1$ and reals $0 < t < s < 1$, there exists a compact set
$E \subseteq \mathbb{R}^d$ such that $\overline{\dim}_{\mathrm{C}} E = t$ and
$\dim_{\mathrm{P}} E = s$. -/
theorem exists_compact_upperCorrelationDimSet_eq_and_packingDim_eq
    {d : ℕ} (hd : 1 ≤ d) {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E ∧
      upperCorrelationDimSet E = ENNReal.ofReal t ∧
      Metric.packingDim E = ENNReal.ofReal s := by
  obtain ⟨E₀, hE₀_comp, _, hE₀_ucd, hE₀_pk⟩ :=
    exists_compact_dimH_eq_packingDim_euclideanOne ht (hts.trans hs)
  let E₁ := cantorExSet t s
  have hE₁_comp : IsCompact E₁ := isCompact_cantorExSet t s
  have hE₁_ucd : upperCorrelationDimSet E₁ ≤ ENNReal.ofReal t :=
    upperCorrelationDimSet_cantorExSet_le ht hts hs
  have hE₁_pk : Metric.packingDim E₁ = ENNReal.ofReal s :=
    le_antisymm (packingDim_cantorExSet_le ht hts hs) (ofReal_le_packingDim_cantorExSet ht hts hs)
  let U : Set (EuclideanSpace ℝ (Fin 1)) := E₁ ∪ E₀
  have hU_comp : IsCompact U := hE₁_comp.union hE₀_comp
  have hU_ucd : upperCorrelationDimSet U = ENNReal.ofReal t := by
    rw [upperCorrelationDimSet_union_of_measurableSet
      hE₁_comp.isClosed.measurableSet hE₀_comp.isClosed.measurableSet, hE₀_ucd]
    exact max_eq_right hE₁_ucd
  have hU_pk : Metric.packingDim U = ENNReal.ofReal s := by
    rw [Metric.packingDim_union, hE₁_pk, hE₀_pk]
    exact max_eq_left (ENNReal.ofReal_le_ofReal hts.le)
  let emb : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ if i.1 = 0 then x 0 else 0)
  have hemb_iso : Isometry emb := Isometry.of_dist_eq fun x y ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_one]
    congr 1
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [emb]
    · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); simp [emb, hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hemb_meas : MeasurableEmbedding emb := hemb_iso.isClosedEmbedding.measurableEmbedding
  refine ⟨emb '' U, hU_comp.image hemb_iso.continuous, ?_, ?_⟩
  · rw [upperCorrelationDimSet_image_of_isometry hemb_iso hemb_meas U, hU_ucd]
  · rw [hemb_iso.packingDim_image U, hU_pk]

end Papers.arxiv_2505_21217

end
