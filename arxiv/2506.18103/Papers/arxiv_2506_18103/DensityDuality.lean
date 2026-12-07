module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A study of a family of
   self-referential sequences", arXiv:2506.18103 (v2), https://arxiv.org/abs/2506.18103.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Papers.arxiv_2506_18103.Defs

/-!
# Density-Counting Duality (`lem:density`)

Formalizes Lemma 2.2 (`lem:density`) of Benoit Cloitre, *A study of a family of self-referential
sequences* (`arXiv:2506.18103v2`), establishing the duality between the asymptotic growth rates
$\overline{r} = \limsup_{n \to \infty} a(n)/n$, $\underline{r} = \liminf_{n \to \infty} a(n)/n$
of a strictly increasing sequence $(a(n))_{n \ge 1}$ tending to $+\infty$ and its counting function
$N(t) = \max\{k \ge 1 \mid a(k) \le t\}$:
$$\limsup_{t \to \infty} \frac{N(t)}{t} = \frac{1}{\underline{r}}, \qquad
  \liminf_{t \to \infty} \frac{N(t)}{t} = \frac{1}{\overline{r}}.$$
Both the unconditional `ENNReal`-valued identity (`density_counting_duality_ennreal`, valid for
arbitrary strictly increasing `a` with `a n → +∞`, allowing $\underline{r} = 0$ or
$\overline{r} = +\infty$) and the real-valued linear-growth form (`density_counting_duality`)
are proved, together with discrete-continuous `limsup`/`liminf` bridge theorems for $N(n)/n$.
-/

public section

namespace Papers.arxiv_2506_18103

open Filter Topology

/-- Counting function $N(t) = \max\{k \ge 1 \mid a(k) \le t\}$ (returning `0` if $t < a(1)$)
for a sequence `a : ℕ → ℝ` tending to $+\infty$. -/
noncomputable def countingFn (a : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ t < a k then
    Nat.find h - 1
  else
    0

/-- When $t < a(1)$, the counting function vanishes: `countingFn a t = 0`. -/
theorem countingFn_eq_zero_of_lt {a : ℕ → ℝ} {t : ℝ} (ht : t < a 1) :
    countingFn a t = 0 := by
  classical
  dsimp [countingFn]
  have hex : ∃ k : ℕ, 1 ≤ k ∧ t < a k := ⟨1, le_rfl, ht⟩
  rw [dite_eq_left hex]
  have hle : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨le_rfl, ht⟩
  have h1 : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
  omega

/-- Shifting a sequence by a constant shifts its counting function argument by the same constant. -/
theorem countingFn_add_const (a : ℕ → ℝ) (c t : ℝ) :
    countingFn (fun n ↦ a n + c) (t + c) = countingFn a t := by
  classical
  have heq_ex : (∃ k : ℕ, 1 ≤ k ∧ t < a k) ↔ (∃ k : ℕ, 1 ≤ k ∧ t + c < a k + c) := by
    constructor <;> rintro ⟨k, hk, hlt⟩ <;> exact ⟨k, hk, by linarith⟩
  dsimp [countingFn]
  by_cases h1 : ∃ k : ℕ, 1 ≤ k ∧ t < a k
  · have h2 : ∃ k : ℕ, 1 ≤ k ∧ t + c < a k + c := heq_ex.mp h1
    rw [dite_eq_left h2, dite_eq_left h1]
    congr 1
    apply Nat.find_congr'
    intro k
    exact ⟨fun ⟨hk, hlt⟩ ↦ ⟨hk, by linarith⟩, fun ⟨hk, hlt⟩ ↦ ⟨hk, by linarith⟩⟩
  · have h2 : ¬ ∃ k : ℕ, 1 ≤ k ∧ t + c < a k + c := mt heq_ex.mpr h1
    rw [dite_eq_right h2, dite_eq_right h1]

/-- Fundamental sandwich inequality $a(N(t)) \le t < a(N(t) + 1)$ for $t \ge a(1)$
when $a(n) \to +\infty$ (Step 1 of Lemma 2.2). -/
theorem countingFn_sandwich {a : ℕ → ℝ}
    (htend : Tendsto a atTop atTop) {t : ℝ} (ht : a 1 ≤ t) :
    1 ≤ countingFn a t ∧ a (countingFn a t) ≤ t ∧ t < a (countingFn a t + 1) := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ t < a k := by
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp htend) (t + 1)
    refine ⟨max 1 M, le_max_left _ _, ?_⟩
    have := hM (max 1 M) (le_max_right _ _)
    linarith
  have hdef : countingFn a t = Nat.find hex - 1 := dite_eq_left hex
  have hspec : 1 ≤ Nat.find hex ∧ t < a (Nat.find hex) := Nat.find_spec hex
  have hne1 : Nat.find hex ≠ 1 := by
    intro h1
    rw [h1] at hspec
    linarith
  have hge2 : 2 ≤ Nat.find hex := by omega
  have hsucc : countingFn a t + 1 = Nat.find hex := by omega
  have hnot : ¬ (1 ≤ Nat.find hex - 1 ∧ t < a (Nat.find hex - 1)) :=
    Nat.find_min hex (by omega)
  have hle : a (countingFn a t) ≤ t := by
    rw [hdef]
    by_contra! hgt
    exact hnot ⟨by omega, hgt⟩
  refine ⟨by omega, hle, ?_⟩
  rw [hsucc]
  exact hspec.2

/-- Exact characterization of `countingFn a t` for $t \ge a(1)$: `countingFn a t = m` iff
$1 \le m$ and $a(m) \le t < a(m + 1)$. -/
theorem countingFn_eq_iff {a : ℕ → ℝ} (hmono : StrictMonoOn a (Set.Ici 1))
    (htend : Tendsto a atTop atTop) {t : ℝ} (ht : a 1 ≤ t) {m : ℕ} :
    countingFn a t = m ↔ 1 ≤ m ∧ a m ≤ t ∧ t < a (m + 1) := by
  obtain ⟨hN1, hNlo, hNhi⟩ := countingFn_sandwich htend ht
  constructor
  · rintro rfl
    exact ⟨hN1, hNlo, hNhi⟩
  · rintro ⟨hm1, hmlo, hmhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a (countingFn a t + 1) ≤ a m :=
        hmono.monotoneOn (by simp) hm1 (by omega)
      linarith
    · have : a (m + 1) ≤ a (countingFn a t) :=
        hmono.monotoneOn (by simp) hN1 (by omega)
      linarith

/-- Surjectivity onto $\{k \in \mathbb{N} \mid 1 \le k\}$: $N(a(k)) = k$ for every $k \ge 1$. -/
theorem countingFn_apply_self {a : ℕ → ℝ} (hmono : StrictMonoOn a (Set.Ici 1))
    (htend : Tendsto a atTop atTop) {k : ℕ} (hk : 1 ≤ k) :
    countingFn a (a k) = k := by
  have ha1 : a 1 ≤ a k := hmono.monotoneOn (by simp) hk hk
  rw [countingFn_eq_iff hmono htend ha1]
  exact ⟨hk, le_rfl, hmono hk (by simp) (by omega)⟩

/-- Monotonicity of $N(t)$ for $t \ge a(1)$. -/
theorem countingFn_mono {a : ℕ → ℝ} (hmono : StrictMonoOn a (Set.Ici 1))
    (htend : Tendsto a atTop atTop) {t₁ t₂ : ℝ} (ht₁ : a 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    countingFn a t₁ ≤ countingFn a t₂ := by
  obtain ⟨hN1, _, _⟩ := countingFn_sandwich htend ht₁
  obtain ⟨_, _, hhi2⟩ := countingFn_sandwich htend (le_trans ht₁ ht₁₂)
  by_contra! hgt
  have : a (countingFn a t₂ + 1) ≤ a (countingFn a t₁) :=
    hmono.monotoneOn (by simp) hN1 (by omega)
  linarith

/-- $N(t) \to +\infty$ as $t \to +\infty$. -/
theorem tendsto_countingFn_atTop {a : ℕ → ℝ} (hmono : StrictMonoOn a (Set.Ici 1))
    (htend : Tendsto a atTop atTop) :
    Tendsto (countingFn a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  let k₀ := max 1 K
  refine ⟨a k₀, fun t ht ↦ ?_⟩
  have ha1 : a 1 ≤ a k₀ := hmono.monotoneOn (by simp) (by simp [k₀]) (le_max_left _ _)
  have hle := countingFn_mono hmono htend ha1 ht
  rw [countingFn_apply_self hmono htend (le_max_left _ _)] at hle
  exact le_trans (le_max_right 1 K) hle

/-- A sequence bounded below by $c_1 n$ with $c_1 > 0$ tends to $+\infty$. -/
theorem tendsto_atTop_of_linear_lower {a : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ≤ a n) :
    Tendsto a atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max 1 (Nat.ceil (B / c₁) + 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : Nat.ceil (B / c₁) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have h1 : B / c₁ ≤ (n : ℝ) := by
    have := Nat.le_ceil (B / c₁)
    have : (Nat.ceil (B / c₁) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (B / c₁) ≤ n)
    linarith
  have h2 : B ≤ c₁ * (n : ℝ) := by linarith [(div_le_iff₀ hc₁).mp h1]
  linarith [hlo n hn1]

/-- Upper and lower filter boundedness of $a(n) / n$ from linear sandwich bounds. -/
theorem isBounded_seq_div {a : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hbounds : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ≤ a n ∧ a n ≤ c₂ * (n : ℝ)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ a n / (n : ℝ)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ a n / (n : ℝ)) := by
  refine ⟨⟨c₂, ?_⟩, ⟨c₁, ?_⟩⟩
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_iff₀ hn_pos).mpr (by linarith [(hbounds n hn).2])
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (le_div_iff₀ hn_pos).mpr (by linarith [(hbounds n hn).1])

private theorem isBounded_countingFn_div {a : ℕ → ℝ}
    (htend : Tendsto a atTop atTop) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ≤ a n) :
    IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ (countingFn a t : ℝ) / t) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ (countingFn a t : ℝ) / t) := by
  refine ⟨⟨1 / c₁, ?_⟩, ⟨0, ?_⟩⟩
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop (max (a 1) 1)] with t ht
    have ha1 : a 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
    obtain ⟨hN1, hNlo, _⟩ := countingFn_sandwich htend ha1
    have h1 : c₁ * (countingFn a t : ℝ) ≤ t := le_trans (hlo _ hN1) hNlo
    rw [div_le_div_iff₀ ht_pos hc₁]
    linarith
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact div_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one ht)

private theorem eventually_real_ge_of_atTop (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B ≤ (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil B + 1))] with n hn
  have := Nat.le_ceil B
  have : (Nat.ceil B : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_trans (by omega : Nat.ceil B ≤ Nat.ceil B + 1)
      (le_trans (le_max_right _ _) hn))
  linarith

/-- Upper and lower filter boundedness of $N(n) / n$ along $\mathbb{N}$ under linear lower
bounds. -/
theorem isBounded_nat_countingFn_div {a : ℕ → ℝ}
    (htend : Tendsto a atTop atTop) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ≤ a n) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (countingFn a n : ℝ) / (n : ℝ)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (countingFn a n : ℝ) / (n : ℝ)) := by
  obtain ⟨⟨M₂, hM₂⟩, _⟩ := isBounded_countingFn_div htend hc₁ hlo
  rw [eventually_map] at hM₂
  obtain ⟨B, hB⟩ := eventually_atTop.mp hM₂
  refine ⟨⟨M₂, ?_⟩, ⟨0, ?_⟩⟩
  · rw [eventually_map]
    exact (eventually_real_ge_of_atTop B).mono fun n hnB ↦ hB (n : ℝ) hnB
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with n _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Discrete-to-continuous equivalence for $\limsup N(t)/t$ under linear lower bounds
(Lemma 2.2 Step 3). -/
theorem countingFn_div_limsup_nat_eq_real {a : ℕ → ℝ} (hmono : StrictMonoOn a (Set.Ici 1))
    (htend : Tendsto a atTop atTop) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ≤ a n) :
    Filter.limsup (fun n : ℕ ↦ (countingFn a n : ℝ) / (n : ℝ)) atTop =
      Filter.limsup (fun t : ℝ ↦ (countingFn a t : ℝ) / t) atTop := by
  obtain ⟨hbN_le, hbN_ge⟩ := isBounded_nat_countingFn_div htend hc₁ hlo
  obtain ⟨hbR_le, hbR_ge⟩ := isBounded_countingFn_div htend hc₁ hlo
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun q hq ↦ ?_
    have hev := eventually_lt_of_limsup_lt hq hbR_le
    obtain ⟨B, hB⟩ := eventually_atTop.mp hev
    refine limsup_le_of_le hbN_ge.isCoboundedUnder_le ?_
    exact (eventually_real_ge_of_atTop B).mono fun n hnB ↦ le_of_lt (hB (n : ℝ) hnB)
  · let L := Filter.limsup (fun n : ℕ ↦ (countingFn a n : ℝ) / (n : ℝ)) atTop
    have hL_nonneg : 0 ≤ L := by
      apply le_limsup_of_frequently_le _ hbN_le
      refine Frequently.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine le_of_forall_gt_imp_ge_of_dense fun q hq ↦ ?_
    obtain ⟨s, hLs, hsq⟩ := exists_between hq
    have hs_pos : 0 < s := lt_of_le_of_lt hL_nonneg hLs
    have hev_N := eventually_lt_of_limsup_lt hLs hbN_le
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_N
    have hlim_ratio : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) / (m : ℝ)) * s) atTop (nhds s) := by
      have heq : ∀ᶠ m : ℕ in atTop, (((m : ℝ) + 1) / (m : ℝ)) * s = s + s / (m : ℝ) := by
        filter_upwards [eventually_gt_atTop 0] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [tendsto_congr' heq]
      have h0 := (tendsto_const_nhds (x := s)).add
        ((tendsto_const_nhds (x := s)).div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h0
      exact h0
    have hev_rat := hlim_ratio.eventually (Iio_mem_nhds hsq)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hev_rat
    let K := max (max K₀ K₁) 2
    refine limsup_le_of_le hbR_ge.isCoboundedUnder_le ?_
    filter_upwards [eventually_ge_atTop (max (a 1 + 1) ((K : ℝ) + 1))] with t ht
    have ha1 : a 1 ≤ t := by linarith [le_max_left (a 1 + 1) ((K : ℝ) + 1)]
    have ht_ge_K : (K : ℝ) + 1 ≤ t := le_trans (le_max_right _ _) ht
    let m : ℕ := Nat.floor t
    have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right (max K₀ K₁) 2
    have hm_le_t : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
    have ht_lt_m1 : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    have hm_ge_K : K ≤ m := by
      have : ((K + 1 : ℕ) : ℝ) ≤ t := by push_cast; linarith
      have : K + 1 ≤ m := Nat.le_floor this
      omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (le_max_right _ 2) hm_ge_K)
      linarith
    have ht_pos : 0 < t := lt_of_lt_of_le hm_pos hm_le_t
    have hN_mono : countingFn a t ≤ countingFn a ((m + 1 : ℕ) : ℝ) :=
      countingFn_mono hmono htend ha1 (by push_cast; linarith)
    have hN_m1 : (countingFn a ((m + 1 : ℕ) : ℝ) : ℝ) < s * ((m + 1 : ℕ) : ℝ) := by
      have h1 := hK₀ (m + 1) (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (div_lt_iff₀ hm1_pos).mp h1
    have hdiv_le : (countingFn a t : ℝ) / t ≤ (((m : ℝ) + 1) / (m : ℝ)) * s := by
      have h1 : (countingFn a t : ℝ) ≤ (countingFn a ((m + 1 : ℕ) : ℝ) : ℝ) :=
        Nat.cast_le.mpr hN_mono
      have h2 : (countingFn a t : ℝ) / t ≤ (countingFn a ((m + 1 : ℕ) : ℝ) : ℝ) / (m : ℝ) :=
        div_le_div₀ (Nat.cast_nonneg _) h1 hm_pos hm_le_t
      have h3 : (countingFn a ((m + 1 : ℕ) : ℝ) : ℝ) / (m : ℝ) ≤
          (s * ((m + 1 : ℕ) : ℝ)) / (m : ℝ) :=
        div_le_div_of_nonneg_right (le_of_lt hN_m1) (le_of_lt hm_pos)
      have h4 : (s * ((m + 1 : ℕ) : ℝ)) / (m : ℝ) = (((m : ℝ) + 1) / (m : ℝ)) * s := by
        push_cast; ring
      linarith
    have hrat_lt : (((m : ℝ) + 1) / (m : ℝ)) * s < q := hK₁ m (by omega)
    linarith

/-- Discrete-to-continuous equivalence for $\liminf N(t)/t$ under linear lower bounds
(Lemma 2.2 Step 3). -/
theorem countingFn_div_liminf_nat_eq_real {a : ℕ → ℝ} (hmono : StrictMonoOn a (Set.Ici 1))
    (htend : Tendsto a atTop atTop) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ≤ a n) :
    Filter.liminf (fun n : ℕ ↦ (countingFn a n : ℝ) / (n : ℝ)) atTop =
      Filter.liminf (fun t : ℝ ↦ (countingFn a t : ℝ) / t) atTop := by
  obtain ⟨hbN_le, hbN_ge⟩ := isBounded_nat_countingFn_div htend hc₁ hlo
  obtain ⟨hbR_le, hbR_ge⟩ := isBounded_countingFn_div htend hc₁ hlo
  apply le_antisymm
  · let L := Filter.liminf (fun n : ℕ ↦ (countingFn a n : ℝ) / (n : ℝ)) atTop
    have hL_nonneg : 0 ≤ L := by
      refine le_liminf_of_le hbN_le.isCoboundedUnder_ge ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
    rcases le_or_gt q 0 with hq0 | hq_pos
    · refine le_liminf_of_le hbR_le.isCoboundedUnder_ge ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact le_trans hq0 (div_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one ht))
    · obtain ⟨s, hqs, hsL⟩ := exists_between hq
      have hs_pos : 0 < s := lt_trans hq_pos hqs
      have hev_N := eventually_lt_of_lt_liminf hsL hbN_ge
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_N
      have hlim_ratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m : ℝ) + 1)) * s) atTop (nhds s) := by
        have heq : ∀ᶠ m : ℕ in atTop,
            ((m : ℝ) / ((m : ℝ) + 1)) * s = s - s / ((m : ℝ) + 1) := by
          filter_upwards [eventually_ge_atTop 1] with m _
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        rw [tendsto_congr' heq]
        have hden : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h0 := (tendsto_const_nhds (x := s)).sub
          ((tendsto_const_nhds (x := s)).div_atTop hden)
        rw [sub_zero] at h0
        exact h0
      have hev_rat := hlim_ratio.eventually (Ioi_mem_nhds hqs)
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hev_rat
      let K := max (max K₀ K₁) 2
      refine le_liminf_of_le hbR_le.isCoboundedUnder_ge ?_
      filter_upwards [eventually_ge_atTop (max (a 1 + 1) ((K : ℝ) + 1))] with t ht
      have ht_ge_K : (K : ℝ) + 1 ≤ t := le_trans (le_max_right _ _) ht
      let m : ℕ := Nat.floor t
      have hm_ge_K : K ≤ m := by
        have : ((K + 1 : ℕ) : ℝ) ≤ t := by push_cast; linarith
        have : K + 1 ≤ m := Nat.le_floor this
        omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (le_max_right _ 2) hm_ge_K)
        linarith
      have hm_le_t : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
      have ht_lt_m1 : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
      have ht_pos : 0 < t := lt_of_lt_of_le hm_pos hm_le_t
      have ha1_m : a 1 ≤ (m : ℝ) := by
        have h1 : a 1 + 1 ≤ t := le_trans (le_max_left _ _) ht
        linarith
      have hN_mono : countingFn a (m : ℝ) ≤ countingFn a t :=
        countingFn_mono hmono htend ha1_m hm_le_t
      have hN_m : s * (m : ℝ) < (countingFn a (m : ℝ) : ℝ) :=
        (lt_div_iff₀ hm_pos).mp (hK₀ m (by omega))
      have hdiv_ge : ((m : ℝ) / ((m : ℝ) + 1)) * s ≤ (countingFn a t : ℝ) / t := by
        have h1 : (countingFn a (m : ℝ) : ℝ) ≤ (countingFn a t : ℝ) := Nat.cast_le.mpr hN_mono
        have h2 : (countingFn a (m : ℝ) : ℝ) / ((m : ℝ) + 1) ≤ (countingFn a t : ℝ) / t :=
          div_le_div₀ (Nat.cast_nonneg _) h1 ht_pos (le_of_lt ht_lt_m1)
        have h3 : (s * (m : ℝ)) / ((m : ℝ) + 1) ≤ (countingFn a (m : ℝ) : ℝ) / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_right (le_of_lt hN_m) (by linarith)
        have h4 : ((m : ℝ) / ((m : ℝ) + 1)) * s = (s * (m : ℝ)) / ((m : ℝ) + 1) := by ring
        linarith
      have hrat_gt : q < ((m : ℝ) / ((m : ℝ) + 1)) * s := hK₁ m (by omega)
      linarith
  · refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
    have hev := eventually_lt_of_lt_liminf hq hbR_ge
    obtain ⟨B, hB⟩ := eventually_atTop.mp hev
    refine le_liminf_of_le hbN_le.isCoboundedUnder_ge ?_
    exact (eventually_real_ge_of_atTop B).mono fun n hnB ↦ le_of_lt (hB (n : ℝ) hnB)

/-- **Lemma 2.2 (`lem:density`, Density-counting duality)**: For any strictly increasing
sequence $a : \mathbb{N} \to \mathbb{R}$ on $\{n \ge 1\}$ with linear sandwich bounds
$c_1 n \le a(n) \le c_2 n$ ($0 < c_1$), let
$\overline{r} = \limsup_{n \to \infty} a(n)/n$ and $\underline{r} = \liminf_{n \to \infty} a(n)/n$.
Then the counting function $N(t) = \max\{k \ge 1 \mid a(k) \le t\}$ satisfies
$$\limsup_{t \to \infty} \frac{N(t)}{t} = \frac{1}{\underline{r}}, \qquad
  \liminf_{t \to \infty} \frac{N(t)}{t} = \frac{1}{\overline{r}}.$$ -/
theorem density_counting_duality {a : ℕ → ℝ} (hmono : StrictMonoOn a (Set.Ici 1))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hbounds : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ≤ a n ∧ a n ≤ c₂ * (n : ℝ)) :
    Filter.limsup (fun t : ℝ ↦ (countingFn a t : ℝ) / t) atTop =
        1 / Filter.liminf (fun n : ℕ ↦ a n / (n : ℝ)) atTop ∧
      Filter.liminf (fun t : ℝ ↦ (countingFn a t : ℝ) / t) atTop =
        1 / Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ)) atTop := by
  have htend : Tendsto a atTop atTop :=
    tendsto_atTop_of_linear_lower hc₁ fun n hn ↦ (hbounds n hn).1
  obtain ⟨hb_seq_le, hb_seq_ge⟩ := isBounded_seq_div hbounds
  obtain ⟨hbN_le, hbN_ge⟩ := isBounded_countingFn_div htend hc₁ fun n hn ↦ (hbounds n hn).1
  let rSup := Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ)) atTop
  let rInf := Filter.liminf (fun n : ℕ ↦ a n / (n : ℝ)) atTop
  have hrInf_ge : c₁ ≤ rInf := by
    refine le_liminf_of_le hb_seq_le.isCoboundedUnder_ge ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (le_div_iff₀ hn_pos).mpr (by linarith [(hbounds n hn).1])
  have hrInf_pos : 0 < rInf := lt_of_lt_of_le hc₁ hrInf_ge
  have hrSup_ge : rInf ≤ rSup := liminf_le_limsup hb_seq_le hb_seq_ge
  have hrSup_pos : 0 < rSup := lt_of_lt_of_le hrInf_pos hrSup_ge
  constructor
  · apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun q hq ↦ ?_
      have hq_pos : 0 < q := lt_trans (one_div_pos.mpr hrInf_pos) hq
      have h1q_lt : 1 / q < rInf := (one_div_lt hrInf_pos hq_pos).mp hq
      obtain ⟨s, h1qs, hsrInf⟩ := exists_between h1q_lt
      have hs_pos : 0 < s := lt_trans (one_div_pos.mpr hq_pos) h1qs
      have hev_a := eventually_lt_of_lt_liminf hsrInf hb_seq_ge
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_a
      have hev_N := (tendsto_countingFn_atTop hmono htend).eventually (eventually_ge_atTop K₀)
      refine limsup_le_of_le hbN_ge.isCoboundedUnder_le ?_
      filter_upwards [hev_N, eventually_ge_atTop (max (a 1) 1)] with t htN ht1
      have ha1 : a 1 ≤ t := le_trans (le_max_left _ _) ht1
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht1)
      obtain ⟨hN1, hNlo, _⟩ := countingFn_sandwich htend ha1
      have hNm_pos : (0 : ℝ) < (countingFn a t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsm : s * (countingFn a t : ℝ) < t := by
        have h1 := (lt_div_iff₀ hNm_pos).mp (hK₀ _ htN)
        linarith
      have hdiv_lt : (countingFn a t : ℝ) / t < 1 / s := by
        rw [div_lt_div_iff₀ ht_pos hs_pos]
        linarith
      have h1s_lt : 1 / s < q := (one_div_lt hq_pos hs_pos).mp h1qs
      linarith
    · refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
      rcases le_or_gt q 0 with hq0 | hq_pos
      · apply le_limsup_of_frequently_le _ hbN_le
        refine (eventually_ge_atTop (1 : ℝ)).frequently.mono fun t ht ↦ ?_
        exact le_trans hq0 (div_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one ht))
      · have hrInf_lt : rInf < 1 / q :=
          (lt_one_div hq_pos hrInf_pos).mp (by dsimp [rInf] at *; exact hq)
        obtain ⟨s, hrInfs, hs1q⟩ := exists_between hrInf_lt
        have hs_pos : 0 < s := lt_of_lt_of_le hrInf_pos (le_of_lt hrInfs)
        have hq_lt_1s : q < 1 / s := (lt_one_div hs_pos hq_pos).mp hs1q
        have hfreq : ∃ᶠ m : ℕ in atTop, a m / (m : ℝ) < s := by
          rw [Filter.frequently_atTop]
          by_contra! hnot
          obtain ⟨N₀, hN₀⟩ := hnot
          have hge_s : s ≤ rInf := by
            refine le_liminf_of_le hb_seq_le.isCoboundedUnder_ge ?_
            filter_upwards [eventually_ge_atTop N₀] with m hm
            exact hN₀ m hm
          linarith
        apply le_limsup_of_frequently_le _ hbN_le
        rw [Filter.frequently_atTop] at hfreq ⊢
        intro B
        obtain ⟨M₀, hM₀⟩ := (tendsto_atTop_atTop.mp htend) (max B (max (a 1) 1))
        obtain ⟨m, hm_ge, hm_lt⟩ := hfreq (max M₀ 2)
        refine ⟨a m, le_trans (le_max_left _ _) (hM₀ m (le_trans (le_max_left _ _) hm_ge)), ?_⟩
        have hm1 : 1 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have ham_ge1 : 1 ≤ a m :=
          le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (hM₀ m (le_trans (le_max_left _ _) hm_ge)))
        rw [countingFn_apply_self hmono htend hm1]
        have ham_lt : a m < s * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hm_lt
        have hdiv_gt : 1 / s < (m : ℝ) / a m := by
          rw [div_lt_div_iff₀ hs_pos (by linarith)]
          linarith
        linarith
  · apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun q hq ↦ ?_
      have hq_pos : 0 < q := lt_trans (one_div_pos.mpr hrSup_pos) hq
      have h1q_lt : 1 / q < rSup := (one_div_lt hrSup_pos hq_pos).mp hq
      obtain ⟨s, h1qs, hsrSup⟩ := exists_between h1q_lt
      have hs_pos : 0 < s := lt_trans (one_div_pos.mpr hq_pos) h1qs
      have h1s_lt : 1 / s < q := (one_div_lt hq_pos hs_pos).mp h1qs
      have hfreq : ∃ᶠ m : ℕ in atTop, s < a m / (m : ℝ) := by
        rw [Filter.frequently_atTop]
        by_contra! hnot
        obtain ⟨N₀, hN₀⟩ := hnot
        have hle_s : rSup ≤ s := by
          refine limsup_le_of_le hb_seq_ge.isCoboundedUnder_le ?_
          filter_upwards [eventually_ge_atTop N₀] with m hm
          exact hN₀ m hm
        linarith
      have hlim_rat : Tendsto (fun m : ℕ ↦ ((m : ℝ) / (s * (m : ℝ) - 1))) atTop (nhds (1 / s)) := by
        have heq : ∀ᶠ m : ℕ in atTop, (m : ℝ) / (s * (m : ℝ) - 1) = 1 / (s - 1 / (m : ℝ)) := by
          filter_upwards [eventually_ge_atTop (Nat.ceil (2 / s) + 2)] with m hm
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have hsub_ne : s - 1 / (m : ℝ) ≠ 0 := by
            have h1 : 2 / s ≤ (m : ℝ) := by
              have := Nat.le_ceil (2 / s)
              have : (Nat.ceil (2 / s) : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast (by omega : Nat.ceil (2 / s) ≤ m)
              linarith
            have h2 : 2 ≤ (m : ℝ) * s := (div_le_iff₀ hs_pos).mp h1
            have h3 : 1 / (m : ℝ) ≤ s / 2 := by
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) zero_lt_two]
              linarith
            linarith
          field_simp
        rw [tendsto_congr' heq]
        have hden : Tendsto (fun m : ℕ ↦ s - 1 / (m : ℝ)) atTop (nhds s) := by
          have h0 := (tendsto_const_nhds (x := s)).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
          rw [sub_zero] at h0
          exact h0
        exact tendsto_const_nhds.div hden (ne_of_gt hs_pos)
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hlim_rat.eventually (Iio_mem_nhds h1s_lt))
      refine liminf_le_of_le hbN_ge ?_
      intro b hb
      obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hb
      rw [Filter.frequently_atTop] at hfreq
      obtain ⟨M₀, hM₀⟩ := (tendsto_atTop_atTop.mp htend) (max (B₀ + 2) (max (a 1 + 2) 2))
      obtain ⟨m, hm_ge, hm_gt⟩ := hfreq (max (max M₀ K₁) (Nat.ceil (2 / s) + 3))
      have hm2 : 2 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have ham_gt : s * (m : ℝ) < a m := (lt_div_iff₀ hm_pos).mp hm_gt
      have hsm_gt2 : 2 < s * (m : ℝ) := by
        have h1 : 2 / s + 1 ≤ (m : ℝ) := by
          have := Nat.le_ceil (2 / s)
          have : ((Nat.ceil (2 / s) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil (2 / s) + 1 ≤ m)
          push_cast at this
          linarith
        have h2 : (2 / s + 1) * s ≤ (m : ℝ) * s := mul_le_mul_of_nonneg_right h1 (le_of_lt hs_pos)
        have h3 : (2 / s + 1) * s = 2 + s := by field_simp
        linarith
      have hM₀_le : M₀ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm_ge)
      have ht_ge_B₀ : B₀ ≤ a m - 1 := by
        have := hM₀ m hM₀_le
        linarith [le_max_left (B₀ + 2) (max (a 1 + 2) 2)]
      have ha1_le : a 1 ≤ a m - 1 := by
        have := hM₀ m hM₀_le
        linarith [le_max_left (a 1 + 2) (2 : ℝ), le_max_right (B₀ + 2) (max (a 1 + 2) 2)]
      have hN_le : countingFn a (a m - 1) ≤ m - 1 := by
        by_contra! hgt
        obtain ⟨hN1, hNlo, _⟩ := countingFn_sandwich htend ha1_le
        have : a m ≤ a (countingFn a (a m - 1)) :=
          hmono.monotoneOn (show m ∈ Set.Ici 1 by simp; omega) hN1 (by omega)
        linarith
      have hN_cast : (countingFn a (a m - 1) : ℝ) ≤ (m : ℝ) := by
        have : countingFn a (a m - 1) ≤ m := by omega
        exact_mod_cast this
      have h1 : (countingFn a (a m - 1) : ℝ) / (a m - 1) ≤ (m : ℝ) / (s * (m : ℝ) - 1) :=
        div_le_div₀ (Nat.cast_nonneg _) hN_cast (by linarith) (by linarith)
      have h2 : (m : ℝ) / (s * (m : ℝ) - 1) < q := hK₁ m (by omega)
      have h3 : b ≤ (countingFn a (a m - 1) : ℝ) / (a m - 1) := hB₀ (a m - 1) ht_ge_B₀
      linarith
    · refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
      rcases le_or_gt q 0 with hq0 | hq_pos
      · refine le_liminf_of_le hbN_le.isCoboundedUnder_ge ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        exact le_trans hq0 (div_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one ht))
      · have hrSup_lt : rSup < 1 / q :=
          (lt_one_div hq_pos hrSup_pos).mp (by dsimp [rSup] at *; exact hq)
        obtain ⟨s, hrSups, hs1q⟩ := exists_between hrSup_lt
        have hs_pos : 0 < s := lt_of_lt_of_le hrSup_pos (le_of_lt hrSups)
        have hq_lt_1s : q < 1 / s := (lt_one_div hs_pos hq_pos).mp hs1q
        have hev_a := eventually_lt_of_limsup_lt hrSups hb_seq_le
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_a
        have hlim_rat : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m : ℝ) + 1)) * (1 / s))
            atTop (nhds (1 / s)) := by
          have heq : ∀ᶠ m : ℕ in atTop,
              ((m : ℝ) / ((m : ℝ) + 1)) * (1 / s) = (1 / s) - (1 / s) / ((m : ℝ) + 1) := by
            filter_upwards [eventually_ge_atTop 1] with m _
            have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp
            ring
          rw [tendsto_congr' heq]
          have hden : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have h0 := (tendsto_const_nhds (x := 1 / s)).sub
            ((tendsto_const_nhds (x := 1 / s)).div_atTop hden)
          rw [sub_zero] at h0
          exact h0
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hlim_rat.eventually (Ioi_mem_nhds hq_lt_1s))
        have hev_N := (tendsto_countingFn_atTop hmono htend).eventually
          (eventually_ge_atTop (max K₀ K₁))
        refine le_liminf_of_le hbN_le.isCoboundedUnder_ge ?_
        filter_upwards [hev_N, eventually_ge_atTop (max (a 1) 1)] with t htN ht1
        have ha1 : a 1 ≤ t := le_trans (le_max_left _ _) ht1
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht1)
        obtain ⟨hN1, _, hNhi⟩ := countingFn_sandwich htend ha1
        let m := countingFn a t
        have hNhi' : t < a (m + 1) := hNhi
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have ham1_lt : a (m + 1) < s * ((m + 1 : ℕ) : ℝ) :=
          (div_lt_iff₀ hm1_pos).mp (hK₀ (m + 1) (by omega))
        have ht_lt : t < s * ((m : ℝ) + 1) := by
          have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          nlinarith [hNhi', ham1_lt, hm1_cast]
        have hdiv_ge : ((m : ℝ) / ((m : ℝ) + 1)) * (1 / s) ≤ (m : ℝ) / t := by
          have h1 : (m : ℝ) / (s * ((m : ℝ) + 1)) ≤ (m : ℝ) / t :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht_pos (le_of_lt ht_lt)
          have h2 : ((m : ℝ) / ((m : ℝ) + 1)) * (1 / s) = (m : ℝ) / (s * ((m : ℝ) + 1)) := by
            field_simp
          linarith
        have hrat_gt : q < ((m : ℝ) / ((m : ℝ) + 1)) * (1 / s) := hK₁ m (by omega)
        linarith

/-- **Lemma 2.2 (`lem:density`, unconditional `ENNReal` form)**: For any strictly increasing
sequence $a : \mathbb{N} \to \mathbb{R}$ on $\{n \ge 1\}$ with $\lim_{n \to \infty} a(n) = +\infty$,
let $\overline{r} = \limsup_{n \to \infty} a(n)/n$ and
$\underline{r} = \liminf_{n \to \infty} a(n)/n$ in $\mathbb{R}_{\ge 0} \cup \{\infty\}$.
Then without any linear-growth assumption:
$$\limsup_{t \to \infty} \frac{N(t)}{t} = \frac{1}{\underline{r}}, \qquad
  \liminf_{t \to \infty} \frac{N(t)}{t} = \frac{1}{\overline{r}}.$$ -/
theorem density_counting_duality_ennreal {a : ℕ → ℝ} (hmono : StrictMonoOn a (Set.Ici 1))
    (htend : Tendsto a atTop atTop) :
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal ((countingFn a t : ℝ) / t)) atTop =
        1 / Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (a n / (n : ℝ))) atTop ∧
      Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal ((countingFn a t : ℝ) / t)) atTop =
        1 / Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (a n / (n : ℝ))) atTop := by
  let fN : ℝ → ENNReal := fun t ↦ ENNReal.ofReal ((countingFn a t : ℝ) / t)
  let u : ℕ → ENNReal := fun k ↦ ENNReal.ofReal ((k : ℝ) / a k)
  let v : ℕ → ENNReal := fun k ↦ ENNReal.ofReal (a k / (k : ℝ))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop (1 : ℝ))
  let K₁ : ℕ := max K₀ 1
  have hu_inv : (fun k ↦ (v k)⁻¹) =ᶠ[atTop] u := by
    filter_upwards [eventually_ge_atTop K₁] with k hk
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_pos : 0 < a k := lt_of_lt_of_le zero_lt_one (hK₀ k (le_trans (le_max_left _ _) hk))
    dsimp only [v, u]
    rw [← ENNReal.ofReal_inv_of_pos (div_pos ha_pos hk_pos), inv_div]
  have hfN_self : (fun k ↦ fN (a k)) =ᶠ[atTop] u := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp only [fN, u]
    rw [countingFn_apply_self hmono htend hk]
  have htendN : Tendsto (countingFn a) atTop atTop := tendsto_countingFn_atTop hmono htend
  have hsup_eq : Filter.limsup fN atTop = Filter.limsup u atTop := by
    apply le_antisymm
    · have hle : fN ≤ᶠ[atTop] fun t ↦ u (countingFn a t) := by
        filter_upwards [eventually_ge_atTop (max (a 1) 1),
          htendN.eventually (eventually_ge_atTop K₁)] with t ht1 htN
        have ha1 : a 1 ≤ t := le_trans (le_max_left _ _) ht1
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht1)
        obtain ⟨_, hNlo, _⟩ := countingFn_sandwich htend ha1
        have haN_pos : 0 < a (countingFn a t) :=
          lt_of_lt_of_le zero_lt_one (hK₀ (countingFn a t) (le_trans (le_max_left _ _) htN))
        dsimp only [fN, u]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Nat.cast_nonneg _) haN_pos hNlo)
      refine le_of_forall_gt_imp_ge_of_dense fun q hq ↦ ?_
      have hev := htendN.eventually (eventually_lt_of_limsup_lt hq (by isBoundedDefault))
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hle, hev] with t hlt1 hlt2
      exact le_trans hlt1 (le_of_lt hlt2)
    · refine le_of_forall_gt_imp_ge_of_dense fun q hq ↦ ?_
      have hev := htend.eventually (eventually_lt_of_limsup_lt hq (by isBoundedDefault))
      rw [← limsup_congr hfN_self]
      exact limsup_le_of_le (by isBoundedDefault) (hev.mono fun k hk ↦ le_of_lt hk)
  have hinf_eq : Filter.liminf fN atTop = Filter.liminf u atTop := by
    apply le_antisymm
    · refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
      have hev : ∀ᶠ k in atTop, q < fN (a k) := htend.eventually (eventually_lt_of_lt_liminf hq)
      rw [← liminf_congr hfN_self]
      exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun k hk ↦ le_of_lt hk)
    · let w : ℝ → ENNReal := fun t ↦
        ENNReal.ofReal ((countingFn a t : ℝ) / ((countingFn a t + 1 : ℕ) : ℝ))
      have hw_lim_nat : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
        have heq : ∀ᶠ m : ℕ in atTop,
            (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 - 1 / ((m : ℝ) + 1) := by
          filter_upwards [eventually_ge_atTop 1] with m _
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp; ring
        rw [tendsto_congr' heq]
        have hden : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
        rwa [sub_zero] at h0
      have hw_comp : Tendsto (fun t : ℝ ↦ (countingFn a t : ℝ) / ((countingFn a t + 1 : ℕ) : ℝ))
          atTop (nhds 1) := hw_lim_nat.comp htendN
      have hw_lim : Tendsto w atTop (nhds 1) := by
        simpa only [w, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hw_comp
      have hinf_w : Filter.liminf w atTop = 1 := hw_lim.liminf_eq
      have htendN1 : Tendsto (fun t : ℝ ↦ countingFn a t + 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun K ↦
          (tendsto_atTop_atTop.mp htendN K).imp fun B hB t ht ↦ le_trans (hB t ht) (Nat.le_succ _)
      have hinf_uN1 : Filter.liminf u atTop ≤
          Filter.liminf (fun t : ℝ ↦ u (countingFn a t + 1)) atTop := by
        refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
        have hev : ∀ᶠ t in atTop, q < u (countingFn a t + 1) :=
          htendN1.eventually (eventually_lt_of_lt_liminf hq)
        exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun t ht ↦ le_of_lt ht)
      have hle_mul : (fun t : ℝ ↦ w t * u (countingFn a t + 1)) ≤ᶠ[atTop] fN := by
        filter_upwards [eventually_ge_atTop (max (a 1) 1),
          htendN.eventually (eventually_ge_atTop K₁)] with t ht1 htN
        have ha1 : a 1 ≤ t := le_trans (le_max_left _ _) ht1
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht1)
        obtain ⟨_, _, hNhi⟩ := countingFn_sandwich htend ha1
        have haN1_pos : 0 < a (countingFn a t + 1) :=
          lt_of_lt_of_le zero_lt_one
            (hK₀ (countingFn a t + 1) (le_trans (le_max_left _ _) (le_trans htN (Nat.le_succ _))))
        have hN1_pos : (0 : ℝ) < ((countingFn a t + 1 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.succ_pos _)
        have hmul_eq : ((countingFn a t : ℝ) / ((countingFn a t + 1 : ℕ) : ℝ)) *
            (((countingFn a t + 1 : ℕ) : ℝ) / a (countingFn a t + 1)) =
            (countingFn a t : ℝ) / a (countingFn a t + 1) := by
          have hne : ((countingFn a t + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN1_pos
          field_simp
        dsimp only [w, u, fN]
        rw [← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN1_pos)), hmul_eq]
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht_pos (le_of_lt hNhi))
      calc Filter.liminf u atTop
          = 1 * Filter.liminf u atTop := (one_mul _).symm
        _ ≤ Filter.liminf w atTop * Filter.liminf (fun t : ℝ ↦ u (countingFn a t + 1)) atTop := by
            rw [hinf_w, one_mul, one_mul]; exact hinf_uN1
        _ ≤ Filter.liminf (fun t : ℝ ↦ w t * u (countingFn a t + 1)) atTop :=
            ENNReal.le_liminf_mul
        _ ≤ Filter.liminf fN atTop := liminf_le_liminf hle_mul
  refine ⟨?_, ?_⟩
  · rw [one_div, ENNReal.inv_liminf, limsup_congr hu_inv, hsup_eq]
  · rw [one_div, ENNReal.inv_limsup, liminf_congr hu_inv, hinf_eq]

end Papers.arxiv_2506_18103
