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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2506_18103.Defs
public import Papers.arxiv_2506_18103.DensityDuality

import PaperLib.Order.Filter.LiminfLimsup

/-!
# Asymptotic Linearity for $S(x, y, z)$ when $y > z > 0$

Formalizes Section 2 (`sec:asymptotic`) of Benoit Cloitre, *A study of a family of self-referential
sequences* (`arXiv:2506.18103v2`), building on Lemma 2.2 (`DensityDuality`):
- **Theorem 2.1 (`thm:main`)**: For $S(x, y, z)$ with $y > z > 0$ and either $z \ge 2$ or $x \ge 2$
  (so $a(k) > k$ eventually),
  $$\lim_{n \to \infty} \frac{a(n)}{n} = r_0 = \frac{z + \sqrt{z^2 + 4(y - z)}}{2}.$$
- **Degenerate boundary ($z = 1, x \in \{0, 1\}, y > 1$)**: Proves $\lim_{n \to \infty} a(n)/n = 1$
  (`tendsto_cloitreSeq_div_one_of_z_eq_one`) and refutes convergence to $r_0$ at $(1, 2, 1)$
  (`cloitreSeq_z_eq_one_counterexample`, `README.md#formalization-notes` §3).
-/

public section

namespace Papers.arxiv_2506_18103

open Filter Topology

/-- The positive root $r_0 = \frac{z + \sqrt{z^2 + 4(y - z)}}{2}$ of $r^2 - z r - (y - z) = 0$
(Section 2, Equation (2)). -/
noncomputable def slopeRoot (y z : ℤ) : ℝ :=
  ((z : ℝ) + Real.sqrt ((z : ℝ) ^ 2 + 4 * ((y : ℝ) - (z : ℝ)))) / 2

/-- Characteristic equation $r_0^2 - z r_0 - (y - z) = 0$ satisfied by `slopeRoot y z`. -/
theorem slopeRoot_sq {y z : ℤ} (hyz : z ≤ y) :
    slopeRoot y z ^ 2 - (z : ℝ) * slopeRoot y z - ((y : ℝ) - (z : ℝ)) = 0 := by
  have hyz' : (z : ℝ) ≤ (y : ℝ) := by exact_mod_cast hyz
  have hnonneg : (0 : ℝ) ≤ (z : ℝ) ^ 2 + 4 * ((y : ℝ) - (z : ℝ)) := by nlinarith
  have hsq : Real.sqrt ((z : ℝ) ^ 2 + 4 * ((y : ℝ) - (z : ℝ))) ^ 2 =
      (z : ℝ) ^ 2 + 4 * ((y : ℝ) - (z : ℝ)) := Real.sq_sqrt hnonneg
  dsimp [slopeRoot]
  calc (((z : ℝ) + Real.sqrt ((z : ℝ) ^ 2 + 4 * ((y : ℝ) - (z : ℝ)))) / 2) ^ 2 -
        (z : ℝ) * (((z : ℝ) + Real.sqrt ((z : ℝ) ^ 2 + 4 * ((y : ℝ) - (z : ℝ)))) / 2) -
        ((y : ℝ) - (z : ℝ))
      = (Real.sqrt ((z : ℝ) ^ 2 + 4 * ((y : ℝ) - (z : ℝ))) ^ 2 -
          ((z : ℝ) ^ 2 + 4 * ((y : ℝ) - (z : ℝ)))) / 4 := by ring
    _ = 0 := by rw [hsq]; ring

/-- Positivity $z < r_0$ when $y > z > 0$. -/
theorem lt_slopeRoot {y z : ℤ} (hyz : z < y) (hz : 0 < z) :
    (z : ℝ) < slopeRoot y z := by
  have hyz' : (z : ℝ) < (y : ℝ) := by exact_mod_cast hyz
  have hz' : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hlt : (z : ℝ) < Real.sqrt ((z : ℝ) ^ 2 + 4 * ((y : ℝ) - (z : ℝ))) := by
    calc (z : ℝ) = Real.sqrt ((z : ℝ) ^ 2) := (Real.sqrt_sq (le_of_lt hz')).symm
      _ < Real.sqrt ((z : ℝ) ^ 2 + 4 * ((y : ℝ) - (z : ℝ))) :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith)
  dsimp [slopeRoot]
  linarith

/-- Equilibrium identity $r_0 = z + \frac{y - z}{r_0}$ when $y > z > 0$. -/
theorem slopeRoot_eq_add_div {y z : ℤ} (hyz : z < y) (hz : 0 < z) :
    slopeRoot y z = (z : ℝ) + ((y : ℝ) - (z : ℝ)) / slopeRoot y z := by
  have hz' : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hrpos : 0 < slopeRoot y z := lt_trans hz' (lt_slopeRoot hyz hz)
  have hrne : slopeRoot y z ≠ 0 := ne_of_gt hrpos
  have hsq := slopeRoot_sq (le_of_lt hyz)
  field_simp
  linarith

section PrivateHelpers

private theorem limsup_add_tendsto {u v : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto u atTop (nhds c))
    (hv_le : IsBoundedUnder (· ≤ ·) atTop v)
    (hv_ge : IsBoundedUnder (· ≥ ·) atTop v) :
    Filter.limsup (fun n ↦ u n + v n) atTop = c + Filter.limsup v atTop := by
  have hle : Filter.limsup (fun n ↦ u n + v n) atTop ≤
      Filter.limsup u atTop + Filter.limsup v atTop :=
    limsup_add_le hu.isBoundedUnder_ge hu.isBoundedUnder_le hv_ge.isCoboundedUnder_le hv_le
  have hge := Filter.liminf_add_limsup_le_limsup_add hu.isBoundedUnder_le
    hu.isBoundedUnder_ge hv_le hv_ge.isCoboundedUnder_le
  rw [hu.limsup_eq] at hle
  rw [hu.liminf_eq] at hge
  exact le_antisymm hle hge

private theorem liminf_add_tendsto {u v : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto u atTop (nhds c))
    (hv_le : IsBoundedUnder (· ≤ ·) atTop v)
    (hv_ge : IsBoundedUnder (· ≥ ·) atTop v) :
    Filter.liminf (fun n ↦ u n + v n) atTop = c + Filter.liminf v atTop := by
  have hge : Filter.liminf u atTop + Filter.liminf v atTop ≤
      Filter.liminf (fun n ↦ u n + v n) atTop :=
    le_liminf_add hu.isBoundedUnder_ge hu.isBoundedUnder_le hv_ge hv_le.isCoboundedUnder_ge
  have hle := Filter.liminf_add_le_liminf_add_limsup hv_ge hv_le.isCoboundedUnder_ge
    hu.isBoundedUnder_ge hu.isBoundedUnder_le
  have hcomm : (fun n ↦ v n + u n) = fun n ↦ u n + v n := by ext n; ring
  rw [hcomm, hu.limsup_eq, add_comm] at hle
  rw [hu.liminf_eq] at hge
  exact le_antisymm hle hge

private theorem hitCount_sub_countingFn_bounded {x y z : ℤ} (hyz : z ≤ y) (hz : 0 < z)
    (hlarge : ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → (k : ℤ) < cloitreSeq x y z k) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ n : ℕ, K ≤ n →
      |(hitCount x y z n : ℝ) -
        (countingFn (fun k : ℕ ↦ (cloitreSeq x y z k : ℝ)) (n : ℝ) : ℝ)| ≤ (K : ℝ) := by
  obtain ⟨K₀, hK₀2, hK₀⟩ := hlarge
  have hy : 0 < y := lt_of_lt_of_le hz hyz
  have hmono : StrictMonoOn (cloitreSeq x y z) (Set.Ici 1) := cloitreSeq_strictMonoOn hy hz
  let aR : ℕ → ℝ := fun k ↦ (cloitreSeq x y z k : ℝ)
  have hmonoR : StrictMonoOn aR (Set.Ici 1) := fun a ha b hb hab ↦
    Int.cast_lt.mpr (hmono ha hb hab)
  have htendR : Tendsto aR atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨max 1 (Nat.ceil (B - (x : ℝ)) + 2), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : Nat.ceil (B - (x : ℝ)) + 2 ≤ n := le_trans (le_max_right _ _) hn
    have hlo := (cloitreSeq_bounds_of_le (x := x) hyz hn1).1
    have hloR : (x : ℝ) + (z : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ aR n := by
      dsimp [aR]; exact_mod_cast hlo
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hceil : B - (x : ℝ) ≤ (Nat.ceil (B - (x : ℝ)) : ℝ) := Nat.le_ceil _
    have hnm1 : (Nat.ceil (B - (x : ℝ)) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (B - (x : ℝ)) ≤ n - 1)
    nlinarith
  let K := max K₀ (max 2 (x.natAbs + 2))
  refine ⟨K, le_trans (le_max_left 2 _) (le_max_right K₀ _), fun n hn ↦ ?_⟩
  have hnK₀ : K₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnx : x.natAbs + 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have ha1_le_n : aR 1 ≤ (n : ℝ) := by
    dsimp [aR]
    rw [cloitreSeq_one]
    have : x ≤ (n : ℤ) := by omega
    exact_mod_cast this
  let m := countingFn aR (n : ℝ)
  obtain ⟨hm1, hmlo, _⟩ := countingFn_sandwich htendR ha1_le_n
  have hm_lt_n : m < n := by
    by_contra! hnm
    have hle_m : aR n ≤ aR m := hmonoR.monotoneOn (by simp; omega) hm1 hnm
    have hgt_n : (n : ℝ) < aR n := by
      dsimp [aR]; exact_mod_cast hK₀ n hnK₀
    linarith
  let S_idx : Finset ℕ :=
    (Finset.Icc 1 m).filter (fun j ↦ (j : ℤ) < cloitreSeq x y z j)
  let S_hit : Finset ℕ :=
    (Finset.Icc 2 n).filter (fun k ↦ (k : ℤ) ∈ prefixSet (cloitreSeq x y z) (k - 1))
  have hbij : S_idx.card = S_hit.card := by
    refine Finset.card_bij (fun j _ ↦ (cloitreSeq x y z j).toNat) ?_ ?_ ?_
    · intro j hj
      simp only [S_idx, Finset.mem_filter, Finset.mem_Icc] at hj
      obtain ⟨⟨hj1, hjm⟩, hjlt⟩ := hj
      have hle_m : aR j ≤ aR m := hmonoR.monotoneOn hj1 hm1 hjm
      have hle_n : cloitreSeq x y z j ≤ (n : ℤ) := by
        have : aR j ≤ (n : ℝ) := le_trans hle_m hmlo
        dsimp [aR] at this
        exact Int.cast_le.mp this
      let k := (cloitreSeq x y z j).toNat
      have hk_cast : (k : ℤ) = cloitreSeq x y z j :=
        Int.toNat_of_nonneg (by omega)
      simp only [S_hit, Finset.mem_filter, Finset.mem_Icc, mem_prefixSet]
      refine ⟨⟨by omega, by omega⟩, j, ⟨hj1, by omega⟩, hk_cast.symm⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [S_idx, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
      have h1 : ((cloitreSeq x y z j₁).toNat : ℤ) = cloitreSeq x y z j₁ :=
        Int.toNat_of_nonneg (by omega)
      have h2 : ((cloitreSeq x y z j₂).toNat : ℤ) = cloitreSeq x y z j₂ :=
        Int.toNat_of_nonneg (by omega)
      have hval : cloitreSeq x y z j₁ = cloitreSeq x y z j₂ := by
        rw [← h1, ← h2, heq]
      exact hmono.injOn hj₁.1.1 hj₂.1.1 hval
    · intro k hk
      simp only [S_hit, Finset.mem_filter, Finset.mem_Icc, mem_prefixSet] at hk
      obtain ⟨⟨hk2, hkn⟩, j, ⟨hj1, _⟩, hval⟩ := hk
      have hjm : j ≤ m := by
        by_contra! hmj
        have h1 : aR (m + 1) ≤ aR j := hmonoR.monotoneOn (by simp) hj1 (by omega)
        have h2 : aR j = (k : ℝ) := by dsimp [aR]; exact_mod_cast hval
        have h3 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        obtain ⟨_, _, hmhi⟩ := countingFn_sandwich htendR ha1_le_n
        linarith
      refine ⟨j, ?_, ?_⟩
      · simp only [S_idx, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hj1, hjm⟩, by omega⟩
      · rw [hval, Int.toNat_natCast]
  have hhit_eq : hitCount x y z n = S_idx.card := by
    have hcard_eq : ∀ m : ℕ, hitCount x y z m =
        ((Finset.Icc 2 m).filter fun k ↦ (k : ℤ) ∈ prefixSet (cloitreSeq x y z) (k - 1)).card := by
      intro m
      induction m with
      | zero =>
        rw [hitCount_eq_zero_of_le_one x y z (by omega)]
        simp
      | succ m ihm =>
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
        · rw [hitCount_eq_zero_of_le_one x y z le_rfl]
          simp
        · rw [hitCount_succ x y z hm, ihm]
          have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
          simp only [hIcc, Finset.filter_insert, Nat.add_sub_cancel]
          split_ifs with h
          · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]
          · omega
    rw [hcard_eq n]
    exact hbij.symm
  have hcard_le : S_idx.card ≤ m := by
    calc S_idx.card ≤ (Finset.Icc 1 m).card := Finset.card_filter_le _ _
      _ = m := by rw [Nat.card_Icc]; omega
  have hcard_ge : m + 1 - K₀ ≤ S_idx.card := by
    have hsub : Finset.Icc K₀ m ⊆ S_idx := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [S_idx, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hj.2⟩, hK₀ j hj.1⟩
    calc m + 1 - K₀ = (Finset.Icc K₀ m).card := by rw [Nat.card_Icc]
      _ ≤ S_idx.card := Finset.card_le_card hsub
  have hK₀_le_K : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_left K₀ _)
  have hm_cast_lo : (m : ℝ) - (K₀ : ℝ) ≤ (S_idx.card : ℝ) := by
    have : m ≤ S_idx.card + K₀ := by omega
    have : (m : ℝ) ≤ (S_idx.card : ℝ) + (K₀ : ℝ) := by exact_mod_cast this
    linarith
  have hm_cast_hi : (S_idx.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hcard_le
  rw [hhit_eq, abs_le]
  constructor <;> linarith

end PrivateHelpers

/-- **Theorem 2.1 (`thm:main`)**: Let $x, y, z \in \mathbb{Z}$ with $y > z > 0$ and either
$z \ge 2$ or $x \ge 2$ (so $S(x, y, z)(k) > k$ eventually). Then
$$\lim_{n \to \infty} \frac{S(x, y, z)(n)}{n} = r_0 = \frac{z + \sqrt{z^2 + 4(y - z)}}{2}.$$ -/
theorem tendsto_cloitreSeq_div_slopeRoot {x y z : ℤ} (hyz : z < y) (hz : 0 < z)
    (hnondeg : 2 ≤ z ∨ 2 ≤ x) :
    Tendsto (fun n : ℕ ↦ (cloitreSeq x y z n : ℝ) / (n : ℝ)) atTop (nhds (slopeRoot y z)) := by
  have hy : 0 < y := lt_trans hz hyz
  have hlarge : ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → (k : ℤ) < cloitreSeq x y z k := by
    rcases hnondeg with hz2 | hx2
    · refine ⟨max 2 (3 - x).toNat, le_max_left _ _, fun k hk ↦ ?_⟩
      have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
      have hkx : 3 - x ≤ (k : ℤ) := by
        have : (3 - x).toNat ≤ k := le_trans (le_max_right _ _) hk
        omega
      exact index_lt_cloitreSeq_of_two_le (by omega) hz2 hk2 hkx
    · rcases eq_or_lt_of_le (show 1 ≤ z by omega) with hz1 | hz2
      · rw [← hz1] at hyz ⊢
        exact ⟨2, le_rfl, fun k hk ↦ index_lt_cloitreSeq_of_z_eq_one (by omega) hx2 (by omega)⟩
      · refine ⟨max 2 (3 - x).toNat, le_max_left _ _, fun k hk ↦ ?_⟩
        have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
        have hkx : 3 - x ≤ (k : ℤ) := by
          have : (3 - x).toNat ≤ k := le_trans (le_max_right _ _) hk
          omega
        exact index_lt_cloitreSeq_of_two_le (by omega) hz2 hk2 hkx
  let C : ℤ := max 0 (z - x)
  let D : ℤ := max 0 (x + C - y)
  let a : ℕ → ℝ := fun n ↦ ((cloitreSeq x y z n + C : ℤ) : ℝ)
  have hmono : StrictMonoOn a (Set.Ici 1) := fun m hm k hk hmk ↦ by
    have hlt : cloitreSeq x y z m + C < cloitreSeq x y z k + C := by
      linarith [cloitreSeq_strictMonoOn (x := x) hy hz hm hk hmk]
    dsimp [a]
    exact_mod_cast hlt
  have hc₁ : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hbounds : ∀ n : ℕ, 1 ≤ n → (z : ℝ) * (n : ℝ) ≤ a n ∧ a n ≤ (y + D : ℝ) * (n : ℝ) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := cloitreSeq_bounds_of_le (x := x) (le_of_lt hyz) hn
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub hn
    rw [hsub] at hlo hhi
    have hlo_int : z * (n : ℤ) ≤ cloitreSeq x y z n + C := by
      nlinarith [le_max_left 0 (z - x), le_max_right 0 (z - x)]
    have hhi_int : cloitreSeq x y z n + C ≤ (y + D) * (n : ℤ) := by
      have hD0 : 0 ≤ D := le_max_left 0 (x + C - y)
      have hD1 : x + C - y ≤ D := le_max_right 0 (x + C - y)
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      nlinarith
    dsimp [a]
    refine ⟨?_, ?_⟩
    · exact_mod_cast hlo_int
    · exact_mod_cast hhi_int
  have htend : Tendsto a atTop atTop :=
    tendsto_atTop_of_linear_lower hc₁ fun n hn ↦ (hbounds n hn).1
  let aR : ℕ → ℝ := fun n ↦ (cloitreSeq x y z n : ℝ)
  have hshift_N : ∀ t : ℝ, countingFn aR t = countingFn a (t + (C : ℝ)) := by
    intro t
    have ha_eq : a = fun n ↦ aR n + (C : ℝ) := by ext n; dsimp [a, aR]; push_cast; ring
    rw [ha_eq, countingFn_add_const]
  have hshift_div :
      Tendsto (fun n : ℕ ↦ a n / (n : ℝ) - aR n / (n : ℝ)) atTop (nhds 0) := by
    have heq : ∀ᶠ n : ℕ in atTop, a n / (n : ℝ) - aR n / (n : ℝ) = (C : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [a, aR]; push_cast; field_simp; ring
    rw [tendsto_congr' heq]
    exact (tendsto_const_nhds (x := (C : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨hb_a_le, hb_a_ge⟩ := isBounded_seq_div hbounds
  have hbR_le : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ aR n / (n : ℝ)) := by
    obtain ⟨M, hM⟩ := hb_a_le
    rw [eventually_map] at hM
    refine ⟨M, ?_⟩
    rw [eventually_map]
    filter_upwards [hM, eventually_ge_atTop 1] with n hn _
    have h1 : aR n / (n : ℝ) ≤ a n / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      dsimp [aR, a]; push_cast
      have : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_left 0 (z - x)
      linarith
    linarith
  have hbR_ge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ aR n / (n : ℝ)) := by
    obtain ⟨M, hM⟩ := hb_a_ge
    rw [eventually_map] at hM
    refine ⟨M - (C.natAbs : ℝ), ?_⟩
    rw [eventually_map]
    filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
    have h1 : a n / (n : ℝ) - (C.natAbs : ℝ) ≤ aR n / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hC_le : (C : ℝ) ≤ (C.natAbs : ℝ) := Int.cast_le.mpr Int.le_natAbs
      rw [sub_le_iff_le_add]
      calc a n / (n : ℝ)
          = aR n / (n : ℝ) + (C : ℝ) / (n : ℝ) := by
              dsimp [a, aR]; push_cast; field_simp
        _ ≤ aR n / (n : ℝ) + (C.natAbs : ℝ) := by
              have : (C : ℝ) / (n : ℝ) ≤ (C.natAbs : ℝ) / 1 :=
                div_le_div₀ (Nat.cast_nonneg C.natAbs) hC_le zero_lt_one hn1R
              linarith
    linarith
  have hrSup_eq :
      Filter.limsup (fun n : ℕ ↦ a n / (n : ℝ)) atTop =
        Filter.limsup (fun n : ℕ ↦ aR n / (n : ℝ)) atTop := by
    have h1 := limsup_add_tendsto hshift_div hbR_le hbR_ge
    have hrew : (fun n : ℕ ↦ (a n / (n : ℝ) - aR n / (n : ℝ)) + aR n / (n : ℝ)) =
        fun n ↦ a n / (n : ℝ) := by ext n; ring
    rw [hrew, zero_add] at h1
    exact h1
  have hrInf_eq :
      Filter.liminf (fun n : ℕ ↦ a n / (n : ℝ)) atTop =
        Filter.liminf (fun n : ℕ ↦ aR n / (n : ℝ)) atTop := by
    have h1 := liminf_add_tendsto hshift_div hbR_le hbR_ge
    have hrew : (fun n : ℕ ↦ (a n / (n : ℝ) - aR n / (n : ℝ)) + aR n / (n : ℝ)) =
        fun n ↦ a n / (n : ℝ) := by ext n; ring
    rw [hrew, zero_add] at h1
    exact h1
  have hN_shift_lim :
      Tendsto (fun n : ℕ ↦ (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / ((n : ℝ) + (C : ℝ)) -
        (countingFn a (n : ℝ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hdiff_bound : ∀ᶠ n : ℕ in atTop,
        |(countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / ((n : ℝ) + (C : ℝ)) -
          (countingFn a (n : ℝ) : ℝ) / (n : ℝ)| ≤
          ((C.natAbs + 1 : ℕ) : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (max 2 (C.natAbs + x.natAbs + z.natAbs + 2))] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnC_pos : (0 : ℝ) < (n : ℝ) + (C : ℝ) := by
        have : (0 : ℤ) ≤ C := le_max_left 0 (z - x)
        have : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast this
        linarith
      have ha1_le : a 1 ≤ (n : ℝ) := by
        dsimp [a]; rw [cloitreSeq_one]
        have : x + C ≤ (n : ℤ) := by
          have h1 : x + C ≤ max x z := by dsimp [C]; omega
          have h2 : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
          have h3 : z ≤ (z.natAbs : ℤ) := Int.le_natAbs
          omega
        exact_mod_cast this
      have hC_nonneg : 0 ≤ C := le_max_left 0 (z - x)
      have ha1_leC : a 1 ≤ (n : ℝ) + (C : ℝ) := by
        have : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_nonneg
        linarith
      have hleC : (n : ℝ) ≤ (n : ℝ) + (C : ℝ) := by
        have : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_nonneg
        linarith
      have hN_ge : countingFn a (n : ℝ) ≤ countingFn a ((n : ℝ) + (C : ℝ)) :=
        countingFn_mono hmono htend ha1_le hleC
      have hN_step : countingFn a ((n : ℝ) + (C : ℝ)) ≤ countingFn a (n : ℝ) + C.natAbs + 1 := by
        by_contra! hgt
        obtain ⟨hN1, hNlo, _⟩ := countingFn_sandwich htend ha1_leC
        obtain ⟨hM1, _, hMhi⟩ := countingFn_sandwich htend ha1_le
        let M := countingFn a (n : ℝ)
        have hstep_a : a (M + 1) + (z : ℝ) * ((C.natAbs + 1 : ℕ) : ℝ) ≤
            a (M + C.natAbs + 2) := by
          dsimp [a]
          have hsub : cloitreSeq x y z (M + 1) + C + z * ((C.natAbs + 1 : ℕ) : ℤ) ≤
              cloitreSeq x y z (M + C.natAbs + 2) + C := by
            have hinc : ∀ d : ℕ, cloitreSeq x y z (M + 1) + z * (d : ℤ) ≤
                cloitreSeq x y z (M + 1 + d) := by
              intro d
              induction d with
              | zero => simp
              | succ d ihd =>
                have hk2 : 2 ≤ M + 1 + (d + 1) := by omega
                rw [cloitreSeq_succ_of_two_le x y z hk2]
                have hsub1 : M + 1 + (d + 1) - 1 = M + 1 + d := by omega
                rw [hsub1]
                split_ifs <;> push_cast <;> nlinarith
            have hrew : M + 1 + (C.natAbs + 1) = M + C.natAbs + 2 := by omega
            have h1 := hinc (C.natAbs + 1)
            rw [hrew] at h1
            linarith
          have hsubR : ((cloitreSeq x y z (M + 1) + C : ℤ) : ℝ) +
              (z : ℝ) * ((C.natAbs + 1 : ℕ) : ℝ) ≤
              ((cloitreSeq x y z (M + C.natAbs + 2) + C : ℤ) : ℝ) := by
            have h1 : ((cloitreSeq x y z (M + 1) + C +
                z * ((C.natAbs + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤
                ((cloitreSeq x y z (M + C.natAbs + 2) + C : ℤ) : ℝ) := Int.cast_le.mpr hsub
            simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h1 ⊢
            exact h1
          exact hsubR
        have hle_a : a (M + C.natAbs + 2) ≤ a (countingFn a ((n : ℝ) + (C : ℝ))) :=
          hmono.monotoneOn (by simp) hN1 (by omega)
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
        have hC_le : (C : ℝ) ≤ ((C.natAbs + 1 : ℕ) : ℝ) := by
          have h2 : (C : ℝ) ≤ (C.natAbs : ℝ) := Int.cast_le.mpr Int.le_natAbs
          push_cast
          linarith
        nlinarith
      have hN_le_n : (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) ≤ ((n : ℝ) + (C : ℝ)) / (z : ℝ) := by
        obtain ⟨hN1, hNlo, _⟩ := countingFn_sandwich htend ha1_leC
        have h1 : (z : ℝ) * (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) ≤ (n : ℝ) + (C : ℝ) :=
          le_trans (hbounds _ hN1).1 hNlo
        exact (le_div_iff₀ hc₁).mpr (by linarith)
      have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hN_le_n' : (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) ≤ (n : ℝ) + (C : ℝ) := by
        have h1 : ((n : ℝ) + (C : ℝ)) / (z : ℝ) ≤ (n : ℝ) + (C : ℝ) :=
          div_le_self (by linarith) hz1
        linarith
      have hC_nonnegR : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_nonneg
      have hC_leR : (C : ℝ) ≤ ((C.natAbs + 1 : ℕ) : ℝ) := by
        have h2 : (C : ℝ) ≤ (C.natAbs : ℝ) := Int.cast_le.mpr Int.le_natAbs
        push_cast
        linarith
      have hN_geR : (countingFn a (n : ℝ) : ℝ) ≤ (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) :=
        Nat.cast_le.mpr hN_ge
      have hN_stepR : (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) ≤
          (countingFn a (n : ℝ) : ℝ) + ((C.natAbs + 1 : ℕ) : ℝ) := by
        exact_mod_cast hN_step
      rw [abs_le]
      constructor
      · have h1 : (countingFn a (n : ℝ) : ℝ) / ((n : ℝ) + (C : ℝ)) ≤
            (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / ((n : ℝ) + (C : ℝ)) :=
          div_le_div_of_nonneg_right hN_geR (le_of_lt hnC_pos)
        have h2 : (countingFn a (n : ℝ) : ℝ) / ((n : ℝ) + (C : ℝ)) -
            (countingFn a (n : ℝ) : ℝ) / (n : ℝ) =
            -((C : ℝ) * ((countingFn a (n : ℝ) : ℝ) / ((n : ℝ) + (C : ℝ)))) / (n : ℝ) := by
          have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          have hnC0 : (n : ℝ) + (C : ℝ) ≠ 0 := ne_of_gt hnC_pos
          field_simp; ring
        have h3 : (countingFn a (n : ℝ) : ℝ) / ((n : ℝ) + (C : ℝ)) ≤ 1 := by
          rw [div_le_one hnC_pos]; linarith
        have h4 : (C : ℝ) * ((countingFn a (n : ℝ) : ℝ) / ((n : ℝ) + (C : ℝ))) ≤
            ((C.natAbs + 1 : ℕ) : ℝ) := by nlinarith
        have h5 : -(((C.natAbs + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
            -((C : ℝ) * ((countingFn a (n : ℝ) : ℝ) / ((n : ℝ) + (C : ℝ)))) / (n : ℝ) := by
          rw [neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos))
        linarith
      · have h1 : (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / ((n : ℝ) + (C : ℝ)) ≤
            (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_pos (by linarith)
        have h2 : (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / (n : ℝ) -
            (countingFn a (n : ℝ) : ℝ) / (n : ℝ) ≤
            ((C.natAbs + 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
        linarith
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff_bound ?_
    exact (tendsto_const_nhds (x := ((C.natAbs + 1 : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hN_R_eq : ∀ᶠ n : ℕ in atTop,
      (countingFn aR (n : ℝ) : ℝ) / (n : ℝ) =
        (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / ((n : ℝ) + (C : ℝ)) *
          (((n : ℝ) + (C : ℝ)) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hnC0 : (n : ℝ) + (C : ℝ) ≠ 0 := by
      have : (0 : ℤ) ≤ C := le_max_left 0 (z - x)
      have : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast this
      linarith
    rw [hshift_N]
    field_simp
  obtain ⟨K, _, hK⟩ := hitCount_sub_countingFn_bounded (le_of_lt hyz) hz hlarge
  have hH_sub_N :
      Tendsto (fun n : ℕ ↦ (hitCount x y z n : ℝ) / (n : ℝ) -
        (countingFn aR (n : ℝ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := (K : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop K] with n hn
    have hn_pos : 0 < n := lt_of_lt_of_le (show 0 < K by omega) hn
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn_posR]
    exact div_le_div_of_nonneg_right (hK n hn) (Nat.cast_nonneg _)
  have hN_aR_sub_a :
      Tendsto (fun n : ℕ ↦ (countingFn aR (n : ℝ) : ℝ) / (n : ℝ) -
        (countingFn a (n : ℝ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hdiff2 : ∀ᶠ n : ℕ in atTop,
        (countingFn aR (n : ℝ) : ℝ) / (n : ℝ) - (countingFn a (n : ℝ) : ℝ) / (n : ℝ) =
          ((countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / ((n : ℝ) + (C : ℝ)) -
            (countingFn a (n : ℝ) : ℝ) / (n : ℝ)) +
          ((countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / ((n : ℝ) + (C : ℝ))) * ((C : ℝ) / (n : ℝ)) := by
      filter_upwards [hN_R_eq, eventually_gt_atTop 0] with n hrew hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hrew]
      have : ((n : ℝ) + (C : ℝ)) / (n : ℝ) = 1 + (C : ℝ) / (n : ℝ) := by field_simp
      rw [this]
      ring
    rw [tendsto_congr' hdiff2]
    have hprod_zero : Tendsto
        (fun n : ℕ ↦ ((countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / ((n : ℝ) + (C : ℝ))) *
          ((C : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((tendsto_const_nhds (x := ((C.natAbs : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hC_int0 : 0 ≤ C := le_max_left 0 (z - x)
      have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_int0
      have hnC_pos : (0 : ℝ) < (n : ℝ) + (C : ℝ) := by linarith
      have hN_le1 : (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / ((n : ℝ) + (C : ℝ)) ≤ 1 := by
        rw [div_le_one hnC_pos]
        by_cases ha1 : a 1 ≤ (n : ℝ) + (C : ℝ)
        · obtain ⟨hN1, hNlo, _⟩ := countingFn_sandwich htend ha1
          have h1 : (z : ℝ) * (countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) ≤ (n : ℝ) + (C : ℝ) :=
            le_trans (hbounds _ hN1).1 hNlo
          have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
          nlinarith
        · have h0 : countingFn a ((n : ℝ) + (C : ℝ)) = 0 :=
            countingFn_eq_zero_of_lt (lt_of_not_ge ha1)
          rw [h0]; simp; linarith [le_of_lt hnC_pos]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hnC_pos)),
        abs_div, abs_of_pos hn_pos]
      have hC_abs : |(C : ℝ)| ≤ ((C.natAbs : ℕ) : ℝ) := by
        rw [abs_of_nonneg hC_nonneg]
        exact Int.cast_le.mpr Int.le_natAbs
      calc ((countingFn a ((n : ℝ) + (C : ℝ)) : ℝ) / ((n : ℝ) + (C : ℝ))) * (|(C : ℝ)| / (n : ℝ))
          ≤ 1 * (((C.natAbs : ℕ) : ℝ) / (n : ℝ)) :=
            mul_le_mul hN_le1 (div_le_div_of_nonneg_right hC_abs (le_of_lt hn_pos))
              (div_nonneg (abs_nonneg _) (le_of_lt hn_pos)) zero_le_one
        _ = ((C.natAbs : ℕ) : ℝ) / (n : ℝ) := one_mul _
    have hsum := hN_shift_lim.add hprod_zero
    rw [zero_add] at hsum
    exact hsum
  have hH_sub_a :
      Tendsto (fun n : ℕ ↦ (hitCount x y z n : ℝ) / (n : ℝ) -
        (countingFn a (n : ℝ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h := hH_sub_N.add hN_aR_sub_a
    rw [zero_add] at h
    convert h using 1
    ext n; ring
  obtain ⟨hbN_le, hbN_ge⟩ :=
    isBounded_nat_countingFn_div htend hc₁ fun n hn ↦ (hbounds n hn).1
  have hH_limsup :
      Filter.limsup (fun n : ℕ ↦ (hitCount x y z n : ℝ) / (n : ℝ)) atTop =
        Filter.limsup (fun n : ℕ ↦ (countingFn a (n : ℝ) : ℝ) / (n : ℝ)) atTop := by
    have h1 := limsup_add_tendsto hH_sub_a hbN_le hbN_ge
    have hrew : (fun n : ℕ ↦ ((hitCount x y z n : ℝ) / (n : ℝ) -
        (countingFn a (n : ℝ) : ℝ) / (n : ℝ)) + (countingFn a (n : ℝ) : ℝ) / (n : ℝ)) =
        fun n ↦ (hitCount x y z n : ℝ) / (n : ℝ) := by ext n; ring
    rw [hrew, zero_add] at h1
    exact h1
  have hH_liminf :
      Filter.liminf (fun n : ℕ ↦ (hitCount x y z n : ℝ) / (n : ℝ)) atTop =
        Filter.liminf (fun n : ℕ ↦ (countingFn a (n : ℝ) : ℝ) / (n : ℝ)) atTop := by
    have h1 := liminf_add_tendsto hH_sub_a hbN_le hbN_ge
    have hrew : (fun n : ℕ ↦ ((hitCount x y z n : ℝ) / (n : ℝ) -
        (countingFn a (n : ℝ) : ℝ) / (n : ℝ)) + (countingFn a (n : ℝ) : ℝ) / (n : ℝ)) =
        fun n ↦ (hitCount x y z n : ℝ) / (n : ℝ) := by ext n; ring
    rw [hrew, zero_add] at h1
    exact h1
  have hH_bound_le :
      IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (hitCount x y z n : ℝ) / (n : ℝ)) := by
    refine ⟨1, ?_⟩
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hitCount_le_self x y z n
  have hH_bound_ge :
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (hitCount x y z n : ℝ) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with n _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hyz_pos : (0 : ℝ) < (y : ℝ) - (z : ℝ) := by
    have : 0 < y - z := by omega
    exact_mod_cast this
  have hH_scaled_le : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((y : ℝ) - (z : ℝ)) * ((hitCount x y z n : ℝ) / (n : ℝ))) := by
    obtain ⟨M, hM⟩ := hH_bound_le
    rw [eventually_map] at hM
    refine ⟨((y : ℝ) - (z : ℝ)) * M, ?_⟩
    rw [eventually_map]
    exact hM.mono fun n hn ↦ mul_le_mul_of_nonneg_left hn (le_of_lt hyz_pos)
  have hH_scaled_ge : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ ((y : ℝ) - (z : ℝ)) * ((hitCount x y z n : ℝ) / (n : ℝ))) := by
    obtain ⟨M, hM⟩ := hH_bound_ge
    rw [eventually_map] at hM
    refine ⟨((y : ℝ) - (z : ℝ)) * M, ?_⟩
    rw [eventually_map]
    exact hM.mono fun n hn ↦ mul_le_mul_of_nonneg_left hn (le_of_lt hyz_pos)
  have hbase_lim : Tendsto
      (fun n : ℕ ↦ ((x + z * ((n - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (n : ℝ)) atTop (nhds (z : ℝ)) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        ((x + z * ((n - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (n : ℝ) =
          (z : ℝ) + ((x : ℝ) - (z : ℝ)) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub hn
      rw [hsub]; push_cast; field_simp; ring
    rw [tendsto_congr' heq]
    have h0 := (tendsto_const_nhds (x := (z : ℝ))).add
      ((tendsto_const_nhds (x := (x : ℝ) - (z : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    exact h0
  have hdecomp : ∀ᶠ n : ℕ in atTop,
      aR n / (n : ℝ) =
        ((x + z * ((n - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (n : ℝ) +
          ((y : ℝ) - (z : ℝ)) * ((hitCount x y z n : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [aR]
    rw [cloitreSeq_eq_hitCount x y z hn]
    push_cast
    ring
  obtain ⟨hdual_sup, hdual_inf⟩ := density_counting_duality hmono hc₁ hbounds
  have hN_limsup := countingFn_div_limsup_nat_eq_real hmono htend hc₁ fun n hn ↦ (hbounds n hn).1
  have hN_liminf := countingFn_div_liminf_nat_eq_real hmono htend hc₁ fun n hn ↦ (hbounds n hn).1
  let rSup := Filter.limsup (fun n : ℕ ↦ aR n / (n : ℝ)) atTop
  let rInf := Filter.liminf (fun n : ℕ ↦ aR n / (n : ℝ)) atTop
  have heq_sup : rSup = (z : ℝ) + ((y : ℝ) - (z : ℝ)) * (1 / rInf) := by
    dsimp [rSup]
    rw [limsup_congr hdecomp, limsup_add_tendsto hbase_lim hH_scaled_le hH_scaled_ge,
      Filter.limsup_const_mul_of_nonneg (le_of_lt hyz_pos) hH_bound_le
        hH_bound_ge.isCoboundedUnder_le,
      hH_limsup, hN_limsup, hdual_sup, hrInf_eq]
  have heq_inf : rInf = (z : ℝ) + ((y : ℝ) - (z : ℝ)) * (1 / rSup) := by
    dsimp [rInf]
    rw [liminf_congr hdecomp, liminf_add_tendsto hbase_lim hH_scaled_le hH_scaled_ge,
      Filter.liminf_const_mul_of_nonneg (le_of_lt hyz_pos) hH_bound_ge
        hH_bound_le.isCoboundedUnder_ge,
      hH_liminf, hN_liminf, hdual_inf, hrSup_eq]
  have hrInf_pos : 0 < rInf := by
    dsimp [rInf]
    rw [← hrInf_eq]
    have : (z : ℝ) ≤ Filter.liminf (fun n : ℕ ↦ a n / (n : ℝ)) atTop := by
      refine le_liminf_of_le hb_a_le.isCoboundedUnder_ge ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by linarith [(hbounds n hn).1])
    linarith
  have hrSup_pos : 0 < rSup := by
    have : rInf ≤ rSup := by
      dsimp [rInf, rSup]
      rw [← hrInf_eq, ← hrSup_eq]
      exact liminf_le_limsup hb_a_le hb_a_ge
    linarith
  have hmul1 : rSup * rInf = (z : ℝ) * rInf + ((y : ℝ) - (z : ℝ)) := by
    have hrInf_ne : rInf ≠ 0 := ne_of_gt hrInf_pos
    calc rSup * rInf = ((z : ℝ) + ((y : ℝ) - (z : ℝ)) * (1 / rInf)) * rInf := by rw [heq_sup]
      _ = (z : ℝ) * rInf + ((y : ℝ) - (z : ℝ)) := by field_simp
  have hmul2 : rInf * rSup = (z : ℝ) * rSup + ((y : ℝ) - (z : ℝ)) := by
    have hrSup_ne : rSup ≠ 0 := ne_of_gt hrSup_pos
    calc rInf * rSup = ((z : ℝ) + ((y : ℝ) - (z : ℝ)) * (1 / rSup)) * rSup := by rw [heq_inf]
      _ = (z : ℝ) * rSup + ((y : ℝ) - (z : ℝ)) := by field_simp
  have hr_eq : rSup = rInf := by
    have hz_ne : (z : ℝ) ≠ 0 := ne_of_gt hc₁
    have : (z : ℝ) * rSup = (z : ℝ) * rInf := by linarith
    exact mul_left_cancel₀ hz_ne this
  have hquad : rSup ^ 2 - (z : ℝ) * rSup - ((y : ℝ) - (z : ℝ)) = 0 := by
    nlinarith [hmul1, hr_eq]
  have hr0_sq : slopeRoot y z ^ 2 - (z : ℝ) * slopeRoot y z - ((y : ℝ) - (z : ℝ)) = 0 :=
    slopeRoot_sq (le_of_lt hyz)
  have hr0_pos : 0 < slopeRoot y z := lt_trans hc₁ (lt_slopeRoot hyz hz)
  have hrSup_eq_r0 : rSup = slopeRoot y z := by
    have hfac : (rSup - slopeRoot y z) * (rSup + slopeRoot y z - (z : ℝ)) = 0 := by
      calc (rSup - slopeRoot y z) * (rSup + slopeRoot y z - (z : ℝ))
          = (rSup ^ 2 - (z : ℝ) * rSup - ((y : ℝ) - (z : ℝ))) -
              (slopeRoot y z ^ 2 - (z : ℝ) * slopeRoot y z - ((y : ℝ) - (z : ℝ))) := by ring
        _ = 0 := by rw [hquad, hr0_sq]; ring
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exfalso
      have : (z : ℝ) < slopeRoot y z := lt_slopeRoot hyz hz
      linarith
  exact tendsto_of_liminf_eq_limsup (by linarith [hr_eq, hrSup_eq_r0])
    (by linarith [hrSup_eq_r0]) hbR_le hbR_ge

/-- **Degenerate boundary case ($z = 1, x \in \{0, 1\}$)**: When $z = 1$ and
$x \in \{0, 1\}$, no hits ever occur ($S(x, y, 1)(n) = n - 1 + x$), so
$\lim_{n \to \infty} S(x, y, 1)(n)/n = 1$ rather than $r_0 = \frac{1 + \sqrt{4y - 3}}{2}$. -/
theorem tendsto_cloitreSeq_div_one_of_z_eq_one {x y : ℤ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun n : ℕ ↦ (cloitreSeq x y 1 n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (cloitreSeq x y 1 n : ℝ) / (n : ℝ) = 1 + ((x : ℝ) - 1) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [cloitreSeq_eq_of_z_eq_one_le_one hx0 hx1 hn]
    push_cast
    field_simp
    ring
  rw [tendsto_congr' heq]
  have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (x : ℝ) - 1)).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h0
  exact h0

/-- **Counterexample to Theorem 2.1 for $z = 1, x \in \{0, 1\}$ (`README.md#formalization-notes`
§3)**:
For $x = 1, y = 2, z = 1$ (which satisfies $y > z > 0$), $S(1, 2, 1)(n) = n$ for all $n \ge 1$,
so $\lim_{n \to \infty} S(1, 2, 1)(n)/n = 1 \neq r_0(2, 1)$ and the limit cannot equal
$r_0(2, 1)$. -/
theorem cloitreSeq_z_eq_one_counterexample :
    Tendsto (fun n : ℕ ↦ (cloitreSeq 1 2 1 n : ℝ) / (n : ℝ)) atTop (nhds 1) ∧
      (1 : ℝ) ≠ slopeRoot 2 1 ∧
      ¬ Tendsto (fun n : ℕ ↦ (cloitreSeq 1 2 1 n : ℝ) / (n : ℝ)) atTop (nhds (slopeRoot 2 1)) := by
  have ht1 : Tendsto (fun n : ℕ ↦ (cloitreSeq 1 2 1 n : ℝ) / (n : ℝ)) atTop (nhds 1) :=
    tendsto_cloitreSeq_div_one_of_z_eq_one zero_le_one le_rfl
  have hne : (1 : ℝ) ≠ slopeRoot 2 1 := by
    have hlt : ((1 : ℤ) : ℝ) < slopeRoot 2 1 := lt_slopeRoot (y := 2) (z := 1) (by omega) (by omega)
    norm_num at hlt
    linarith
  exact ⟨ht1, hne, fun ht2 ↦ hne (tendsto_nhds_unique ht1 ht2)⟩

end Papers.arxiv_2506_18103
