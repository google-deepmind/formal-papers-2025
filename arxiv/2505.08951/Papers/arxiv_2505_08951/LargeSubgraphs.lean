module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Asensio, Yuval Filmus, Ignacio
   García-Marco, Kolja Knauer, "Sensitivity and Hamming graphs", arXiv:2505.08951v1,
   https://arxiv.org/abs/2505.08951v1, DOI: https://doi.org/10.1002/jgt.70034. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2505_08951.Defs
public import Papers.arxiv_2505_08951.Partitions

import PaperLib.Combinatorics.SimpleGraph.CayleyInducedSubgraph

/-!
# Maximum Degree of Large Induced Subgraphs of Hamming Graphs

This module formalizes Section 3 (*The maximum degree of large subgraphs of the Hamming graph*) of
Sara Asensio, Yuval Filmus, Ignacio García-Marco, and Kolja Knauer, *Sensitivity and Hamming
graphs* (`arXiv:2505.08951v1`):

1. **Lifted low-degree subgraphs**: `exists_liftSubgraph_card_and_maxDegree_le`, the $1 \le d < n$
   lifted degree-$1$ construction `exists_induce_uniformHammingGraph_of_lt` of size
   $m^{n-1} + m^{\lfloor (d - 1) n / d \rfloor}$, and the $n \le d \le (m - 1) n$ lifted
   complete-graph construction `exists_induce_uniformHammingGraph_of_ge` of size
   $\lceil (d + 1) / n \rceil m^{n-1}$.
2. **Repaired density-to-degree upper bound & boundary/rounding counterexamples**: `obs_ub` (for
   $m \ge 3$, $n \ge 1$, $0 < \varepsilon \le \frac{m - 1}{m}$, with integer rounding
   $\lceil n / \lfloor \log_m(1/\varepsilon) \rfloor \rceil$ on $(0, 1/m)$), the exact-power
   subregime `obs_ub_exact_pow`, and counterexamples
   `not_exists_induce_uniformHammingGraph_density_three_one_one`,
   `not_exists_induce_uniformHammingGraph_printed_ub_three_one_quarter`, and
   `not_exists_induce_uniformHammingGraph_printed_ub_three_two_sixth`.
3. **Lower bounds & joint witness**: the $K_m$-fiber supersaturation bound `prop_lb`, the
   Potechin–Tsang abelian Cayley bound `obs_potechin_tsang`, the Rodemich/domination threshold
   bound `obs_rodemich`, and the concrete $H(2, 3)$ witness `largeSubgraphs_two_three_witness`.

## Main declarations

- `Papers.arxiv_2505_08951.exists_liftSubgraph_card_and_maxDegree_le`,
  `Papers.arxiv_2505_08951.exists_induce_uniformHammingGraph_of_lt`,
  `Papers.arxiv_2505_08951.exists_induce_uniformHammingGraph_of_ge`.
- `Papers.arxiv_2505_08951.obs_ub`,
  `Papers.arxiv_2505_08951.obs_ub_exact_pow`,
  `Papers.arxiv_2505_08951.not_exists_induce_uniformHammingGraph_density_three_one_one`,
  `Papers.arxiv_2505_08951.not_exists_induce_uniformHammingGraph_printed_ub_three_one_quarter`,
  `Papers.arxiv_2505_08951.not_exists_induce_uniformHammingGraph_printed_ub_three_two_sixth`.
- `Papers.arxiv_2505_08951.prop_lb`,
  `Papers.arxiv_2505_08951.obs_potechin_tsang`,
  `Papers.arxiv_2505_08951.obs_rodemich`,
  `Papers.arxiv_2505_08951.obs_rodemich_one`,
  `Papers.arxiv_2505_08951.largeSubgraphs_two_three_witness`.

## Source correspondence

Section 3 of `main2.tex`: `main2.tex:380-382`
(lifted subgraphs for $d < n$ and $n \le d \le (m-1)n$), `main2.tex:383-387`,
`main2.tex:391` (lifting remark), `main2.tex:434-459`, `main2.tex:465-467`
(Potechin–Tsang observation), and `main2.tex:470-472` (Rodemich domination observation). See
`README.md` (`## Formalization Notes`) for the $\varepsilon \le \frac{m - 1}{m}$ range bound and
$\lceil n / \lfloor \log_m(1/\varepsilon) \rfloor \rceil$ rounding note on Observation 3.1.
-/

public section

namespace Papers.arxiv_2505_08951

open _root_.SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Lifted Low-Degree Subgraphs in Both Degree Regimes -/

/-- General subgraph lifting: lifting a vertex set `S' ⊆ V(H(n', m))` with `1 ≤ n' ≤ n` and
`Δ(H(n', m)[S']) ≤ d'` yields `S ⊆ V(H(n, m))` of exact cardinality `S'.card * m ^ (n - n')` and
maximum degree at most `⌈(n : ℝ) / n'⌉₊ * d'`. -/
theorem exists_liftSubgraph_card_and_maxDegree_le {n n' m d' : ℕ} (hm : 1 ≤ m) (hn' : 1 ≤ n')
    (hnn' : n' ≤ n) (S' : Finset (Fin n' → Fin m))
    (hdeg' : ((uniformHammingGraph n' m).induce (S' : Set (Fin n' → Fin m))).maxDegree ≤ d') :
    ∃ S : Finset (Fin n → Fin m),
      S.card = S'.card * m ^ (n - n') ∧
      ((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree ≤
        Nat.ceil ((n : ℝ) / (n' : ℝ)) * d' :=
  ⟨liftSubgraph n hm S', card_liftSubgraph hm hnn' S',
    (maxDegree_induce_liftSubgraph_le hm hn' S').trans (Nat.mul_le_mul_left _ hdeg')⟩

/-- Subgraph construction for `1 ≤ d < n` (`main2.tex:381`): lifting part `1` of
`firstConstructionPartition ⌈n / d⌉ m` yields `S ⊆ V(H(n, m))` of exact cardinality
`m ^ (n - 1) + m ^ ⌊n (d - 1) / d⌋` with `Δ(H(n, m)[S]) ≤ d`. -/
theorem exists_induce_uniformHammingGraph_of_lt {m n d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d)
    (hdn : d < n) :
    ∃ S : Finset (Fin n → Fin m),
      S.card = m ^ (n - 1) + m ^ Nat.floor (((n * (d - 1) : ℕ) : ℝ) / (d : ℝ)) ∧
      S.card = m ^ (n - 1) + m ^ ((n * (d - 1)) / d) ∧
      ((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree ≤ d := by
  set n' := Nat.ceil ((n : ℝ) / (d : ℝ))
  have hn1 : 1 ≤ n := hd.trans hdn.le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn'2 : 2 ≤ n' := by
    have h1 : (1 : ℝ) < (n : ℝ) / (d : ℝ) := (one_lt_div hd_pos).mpr (by exact_mod_cast hdn)
    have hlt : 1 < n' := by exact_mod_cast h1.trans_le (Nat.le_ceil _)
    omega
  have hn'1 : 1 ≤ n' := by omega
  have hn'_le_n : n' ≤ n := Nat.ceil_le.mpr <| (div_le_iff₀ hd_pos).mpr
    (by have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
  have hceil_le_d : Nat.ceil ((n : ℝ) / (n' : ℝ)) ≤ d := by
    refine Nat.ceil_le.mpr ((div_le_iff₀ (by positivity : (0 : ℝ) < (n' : ℝ))).mpr ?_)
    linarith [(div_le_iff₀ hd_pos).mp (Nat.le_ceil ((n : ℝ) / (d : ℝ)))]
  set S' := (firstConstructionPartition n' m (by omega)).parts ⟨1, by omega⟩
  have hcard' : S'.card = m ^ (n' - 1) + 1 := card_firstConstructionPartition_part_one hm hn'1
  have hdeg' : ((uniformHammingGraph n' m).induce (S' : Set (Fin n' → Fin m))).maxDegree ≤ 1 :=
    maxDegree_induce_firstConstructionPartition_part_one_le_one hm
  obtain ⟨S, hcardS, hdegS⟩ :=
    exists_liftSubgraph_card_and_maxDegree_le (by omega : 1 ≤ m) hn'1 hn'_le_n S' hdeg'
  have hpow_eq : (n' - 1) + (n - n') = n - 1 := by omega
  have hsub_eq := sub_ceil_div_eq_floor_mul_pred_div n hd
  refine ⟨S, ?_, ?_, hdegS.trans (by simpa [mul_one] using hceil_le_d)⟩
  · rw [hcardS, hcard', add_mul, one_mul, ← pow_add, hpow_eq, ← hsub_eq.1]
  · rw [hcardS, hcard', add_mul, one_mul, ← pow_add, hpow_eq, ← hsub_eq.2, ← hsub_eq.1]

/-- Subgraph construction for `n ≤ d ≤ (m - 1) * n` (`main2.tex:381`): lifting part `0` of
`completePartition m (d / n)` yields `S ⊆ V(H(n, m))` of exact cardinality
`⌈(d + 1) / n⌉₊ * m ^ (n - 1)` with `Δ(H(n, m)[S]) ≤ d`. -/
theorem exists_induce_uniformHammingGraph_of_ge {m n d : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (hnd : n ≤ d) (hdm : d ≤ (m - 1) * n) :
    ∃ S : Finset (Fin n → Fin m),
      S.card = Nat.ceil (((d + 1 : ℕ) : ℝ) / (n : ℝ)) * m ^ (n - 1) ∧
      S.card = (d / n + 1) * m ^ (n - 1) ∧
      ((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree ≤ d := by
  have hm1 : 1 ≤ m := by omega
  set k := d / n
  have hk_le : k + 1 ≤ m := by
    have hk_pred : k ≤ m - 1 := Nat.div_le_of_le_mul (by rwa [mul_comm])
    omega
  have hnk_le_d : n * k ≤ d := by
    rw [mul_comm]
    exact Nat.div_mul_le_self d n
  set S' := (completePartition m k).parts ⟨0, hm1⟩
  have hcard' : S'.card = k + 1 := by
    rw [card_completePartition_part_zero k hm1, min_eq_right hk_le]
  have hdeg' : ((uniformHammingGraph 1 m).induce (S' : Set (Fin 1 → Fin m))).maxDegree ≤ k :=
    HammingPartition.maxDegree_le_iff.mp (completePartition_maxDegree_le m k) ⟨0, hm1⟩
  obtain ⟨S, hcardS, hdegS⟩ :=
    exists_liftSubgraph_card_and_maxDegree_le hm1 le_rfl hn S' hdeg'
  have hceil_eq : Nat.ceil (((d + 1 : ℕ) : ℝ) / (n : ℝ)) = k + 1 := by
    rw [ceil_div_eq_add_pred_div hn, show (d + 1) + n - 1 = d + n by omega,
      Nat.add_div_right d hn]
  have hceil_n1 : Nat.ceil ((n : ℝ) / ((1 : ℕ) : ℝ)) = n := by simp
  rw [hceil_n1] at hdegS
  refine ⟨S, ?_, ?_, hdegS.trans hnk_le_d⟩
  · rw [hcardS, hcard', hceil_eq]
  · rw [hcardS, hcard']

/-! ### 2. Repaired Upper Bound and Boundary/Rounding Counterexamples -/

/-- **Repaired Large Induced Subgraphs Upper Bound** (Observation 3.1, `main2.tex:383-387`): for
all `m ≥ 3`, `n ≥ 1`, and `0 < ε ≤ (m - 1) / m`, there exists `S ⊆ V(H(n, m))` of size at least
`(1 / m + ε) * m ^ n` such that
- when `ε < 1 / m`, `Δ(H(n, m)[S]) ≤ ⌈n / ⌊log_m(1 / ε)⌋⌉`, and
- when `1 / m ≤ ε`, `Δ(H(n, m)[S]) ≤ ⌈ε m⌉ n`. -/
theorem obs_ub {m n : ℕ} {ε : ℝ} (hm : 3 ≤ m) (hn : 1 ≤ n) (hε_pos : 0 < ε)
    (hε_ub : ε ≤ ((m : ℝ) - 1) / (m : ℝ)) :
    ∃ S : Finset (Fin n → Fin m),
      ((1 : ℝ) / (m : ℝ) + ε) * (m : ℝ) ^ n ≤ (S.card : ℝ) ∧
      (ε < 1 / (m : ℝ) →
        ((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree ≤
          Nat.ceil ((n : ℝ) / (Nat.floor (Real.logb (m : ℝ) (1 / ε)) : ℝ))) ∧
      (1 / (m : ℝ) ≤ ε →
        ((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree ≤
          Nat.ceil (ε * (m : ℝ)) * n) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_ne1 : (m : ℝ) ≠ 1 := hm_gt1.ne'
  by_cases hlt : ε < 1 / (m : ℝ)
  · have hinv_gt_m : (m : ℝ) < 1 / ε := (lt_div_iff₀ hε_pos).mpr <| by
      have hmul := (lt_div_iff₀ hm_pos).mp hlt
      linarith
    have hlog_gt1 : 1 < Real.logb (m : ℝ) (1 / ε) :=
      (Real.lt_logb_iff_rpow_lt hm_gt1 (by positivity)).mpr (by simpa using hinv_gt_m)
    set k := Nat.floor (Real.logb (m : ℝ) (1 / ε))
    have hk_pos : 1 ≤ k := Nat.le_floor (by exact_mod_cast hlog_gt1.le)
    have hk_le_log : (k : ℝ) ≤ Real.logb (m : ℝ) (1 / ε) := Nat.floor_le (by linarith)
    rcases le_or_gt n k with hnk | hkn
    · have hceil_one : Nat.ceil ((n : ℝ) / (k : ℝ)) = 1 := by
        refine (Nat.ceil_eq_iff (by decide)).mpr ⟨?_, ?_⟩
        · simpa using div_pos (by exact_mod_cast hn) (by exact_mod_cast hk_pos)
        · simpa using (div_le_one (by exact_mod_cast hk_pos : (0 : ℝ) < k)).mpr
            (by exact_mod_cast hnk : (n : ℝ) ≤ (k : ℝ))
      have hn_le_log : (n : ℝ) ≤ Real.logb (m : ℝ) (1 / ε) :=
        (by exact_mod_cast hnk : (n : ℝ) ≤ k).trans hk_le_log
      have hpow_le : (m : ℝ) ^ n ≤ 1 / ε := by
        have hr := (Real.le_logb_iff_rpow_le hm_gt1 (by positivity : (0 : ℝ) < 1 / ε)).mp hn_le_log
        simpa [Real.rpow_natCast] using hr
      have hε_mul_le : ε * (m : ℝ) ^ n ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hpow_le hε_pos.le
        rwa [mul_one_div_cancel hε_pos.ne'] at this
      have hm_pow : (1 : ℝ) / (m : ℝ) * (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) := by
        have hpow_split : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        rw [hpow_split, one_div, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
      rcases eq_or_lt_of_le hn with rfl | hn2
      · obtain ⟨S, hcardS, -, hdegS⟩ :=
          exists_induce_uniformHammingGraph_of_ge (m := m) (n := 1) (d := 1) hm le_rfl le_rfl
            (by omega)
        refine ⟨S, ?_, fun _ ↦ ?_, fun h ↦ absurd h (not_le.mpr hlt)⟩
        · rw [hcardS, show Nat.ceil (((1 + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 2 by norm_num,
            pow_one, Nat.sub_self, pow_zero, mul_one]
          push_cast
          nlinarith [show ε * (m : ℝ) < 1 by exact (lt_div_iff₀ hm_pos).mp hlt]
        · have hceil_inv : Nat.ceil ((k : ℝ)⁻¹) = 1 := by simpa using hceil_one
          simpa [hceil_inv] using hdegS
      · set S := (firstConstructionPartition n m (by omega)).parts ⟨1, by omega⟩
        refine ⟨S, ?_, fun _ ↦ ?_, fun h ↦ absurd h (not_le.mpr hlt)⟩
        · rw [card_firstConstructionPartition_part_one hm hn, Nat.cast_add, Nat.cast_pow,
            Nat.cast_one, add_mul, hm_pow]
          linarith
        · rw [hceil_one]
          exact maxDegree_induce_firstConstructionPartition_part_one_le_one hm
    · set d := Nat.ceil ((n : ℝ) / (k : ℝ))
      have hk_pos_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hd_pos : 1 ≤ d := by
        have hgt1 : (1 : ℝ) < (n : ℝ) / (k : ℝ) :=
          (one_lt_div hk_pos_real).mpr (by exact_mod_cast hkn)
        have h1 : 1 ≤ d := by exact_mod_cast hgt1.le.trans (Nat.le_ceil _)
        exact h1
      rcases eq_or_lt_of_le hk_pos with hk1 | hk2
      · have hdn_eq : d = n := by
          dsimp only [d]
          rw [← hk1]
          simp
        obtain ⟨S, -, hcardS, hdegS⟩ :=
          exists_induce_uniformHammingGraph_of_ge (m := m) (n := n) (d := n) hm hn le_rfl
            (Nat.le_mul_of_pos_left n (by omega))
        refine ⟨S, ?_, fun _ ↦ ?_, fun h ↦ absurd h (not_le.mpr hlt)⟩
        · rw [hcardS, Nat.div_self hn]
          have hpow_split : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hn]
          have hm_pow : (1 : ℝ) / (m : ℝ) * (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) := by
            rw [hpow_split, one_div, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
          have hε_mul : ε * (m : ℝ) ^ n ≤ (m : ℝ) ^ (n - 1) :=
            (mul_le_mul_of_nonneg_right hlt.le (pow_nonneg hm_pos.le n)).trans_eq hm_pow
          push_cast
          linarith [show ((1 + 1 : ℕ) : ℝ) * (m : ℝ) ^ (n - 1) =
            (m : ℝ) ^ (n - 1) + (m : ℝ) ^ (n - 1) by push_cast; ring]
        · simpa [d, hdn_eq] using hdegS
      · have hd_lt_n : d < n := by
          dsimp only [d]
          rw [ceil_div_eq_add_pred_div hk_pos, Nat.div_lt_iff_lt_mul hk_pos]
          have hk2_le : 2 ≤ k := hk2
          have hmul : n + k ≤ n * k := by nlinarith
          omega
        obtain ⟨S, hcardS, -, hdegS⟩ := exists_induce_uniformHammingGraph_of_lt hm hd_pos hd_lt_n
        have hsub_eq := sub_ceil_div_eq_floor_mul_pred_div n hd_pos
        have hceil_nd_le_k : Nat.ceil ((n : ℝ) / (d : ℝ)) ≤ k := by
          refine Nat.ceil_le.mpr ((div_le_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < d)).mpr ?_)
          have h1 := (div_le_iff₀ hk_pos_real).mp (Nat.le_ceil ((n : ℝ) / (k : ℝ)))
          linarith
        have hexp_le : (n : ℝ) - Real.logb (m : ℝ) (1 / ε) ≤
            ((Nat.floor (((n * (d - 1) : ℕ) : ℝ) / (d : ℝ)) : ℕ) : ℝ) := by
          rw [← hsub_eq.1]
          have hle_n : Nat.ceil ((n : ℝ) / (d : ℝ)) ≤ n :=
            Nat.ceil_le.mpr ((div_le_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < d)).mpr
              (by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd_pos]))
          rw [Nat.cast_sub hle_n]
          have h1 : (Nat.ceil ((n : ℝ) / (d : ℝ)) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hceil_nd_le_k
          linarith
        have hrpow_le : (m : ℝ) ^ ((n : ℝ) - Real.logb (m : ℝ) (1 / ε)) ≤
            (m : ℝ) ^ Nat.floor (((n * (d - 1) : ℕ) : ℝ) / (d : ℝ)) := by
          rw [← Real.rpow_natCast (m : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hm_gt1.le hexp_le
        have hε_eq : (m : ℝ) ^ ((n : ℝ) - Real.logb (m : ℝ) (1 / ε)) = ε * (m : ℝ) ^ n := by
          rw [Real.rpow_sub hm_pos, Real.rpow_natCast,
            Real.rpow_logb hm_pos hm_ne1 (by positivity : (0 : ℝ) < 1 / ε), div_div_eq_mul_div,
            div_one, mul_comm]
        have hm_pow : (1 : ℝ) / (m : ℝ) * (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) := by
          have hpow_split : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hn]
          rw [hpow_split, one_div, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
        refine ⟨S, ?_, fun _ ↦ hdegS, fun h ↦ absurd h (not_le.mpr hlt)⟩
        rw [hcardS, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, add_mul, hm_pow]
        linarith [hε_eq ▸ hrpow_le]
  · have hge : 1 / (m : ℝ) ≤ ε := not_lt.mp hlt
    set c := Nat.ceil (ε * (m : ℝ))
    have hc_pos : 1 ≤ c := by
      have h1 : (1 : ℝ) ≤ ε * (m : ℝ) := (div_le_iff₀ hm_pos).mp hge
      exact_mod_cast h1.trans (Nat.le_ceil _)
    have hc_le : c ≤ m - 1 := by
      refine Nat.ceil_le.mpr ?_
      have hle : ε * (m : ℝ) ≤ (m : ℝ) - 1 := (le_div_iff₀ hm_pos).mp hε_ub
      rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    set d := c * n
    have hnd : n ≤ d := Nat.le_mul_of_pos_left n hc_pos
    have hdm : d ≤ (m - 1) * n := Nat.mul_le_mul_right n hc_le
    obtain ⟨S, -, hcardS, hdegS⟩ := exists_induce_uniformHammingGraph_of_ge hm hn hnd hdm
    refine ⟨S, ?_, fun h ↦ absurd h hlt, fun _ ↦ hdegS⟩
    rw [hcardS, show d / n = c from Nat.mul_div_cancel c hn, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_pow]
    have hpow_split : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hεm : ε * (m : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
    calc
      ((1 : ℝ) / (m : ℝ) + ε) * (m : ℝ) ^ n = (1 + ε * (m : ℝ)) * (m : ℝ) ^ (n - 1) := by
        rw [hpow_split]; field_simp [hm_pos.ne']
      _ ≤ (1 + (c : ℝ)) * (m : ℝ) ^ (n - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hm_pos.le _)
      _ = ((c : ℝ) + 1) * (m : ℝ) ^ (n - 1) := by ring

/-- Exact-power subregime (`ε = m ^ (-k)` with `1 ≤ k` and `k ∣ n`) in which the literal
unrounded formula `n / log_m(1 / ε)` of Observation 3.1 holds without rounding loss. -/
theorem obs_ub_exact_pow {m n k : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hk_dvd : k ∣ n) :
    let ε : ℝ := (m : ℝ) ^ (-(k : ℤ))
    ∃ S : Finset (Fin n → Fin m),
      ((1 : ℝ) / (m : ℝ) + ε) * (m : ℝ) ^ n ≤ (S.card : ℝ) ∧
      (((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree : ℝ) ≤
        (n : ℝ) / Real.logb (m : ℝ) (1 / ε) := by
  intro ε
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_ne1 : (m : ℝ) ≠ 1 := hm_gt1.ne'
  have hε_pos : 0 < ε := zpow_pos hm_pos _
  have hε_ub : ε ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    have hpow_le : (m : ℝ) ^ (1 : ℤ) ≤ (m : ℝ) ^ (k : ℤ) :=
      zpow_le_zpow_right₀ hm_gt1.le (by exact_mod_cast hk)
    have hinv : ε ≤ 1 / (m : ℝ) := by
      dsimp only [ε]
      rw [zpow_neg, one_div]
      exact inv_anti₀ hm_pos (by simpa using hpow_le)
    have h1m : (1 : ℝ) / (m : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [show (3 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
        hm_pos.le
    exact hinv.trans h1m
  have hinv_ε : 1 / ε = (m : ℝ) ^ (k : ℝ) := by
    dsimp only [ε]
    rw [one_div, zpow_neg, inv_inv, ← Real.rpow_intCast, Int.cast_natCast]
  have hlog_eq : Real.logb (m : ℝ) (1 / ε) = (k : ℝ) := by
    rw [hinv_ε, Real.logb_rpow hm_pos hm_ne1]
  obtain ⟨S, hcard, hlt_deg, hge_deg⟩ := obs_ub hm hn hε_pos hε_ub
  refine ⟨S, hcard, ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hε_eq : ε = 1 / (m : ℝ) := by simp [ε]
    have hdeg := hge_deg hε_eq.ge
    rw [hε_eq, one_div_mul_cancel hm_pos.ne', Nat.ceil_one, one_mul] at hdeg
    rw [hlog_eq, Nat.cast_one, div_one]
    exact_mod_cast hdeg
  · have hm_lt_pow : (m : ℝ) < (m : ℝ) ^ (k : ℕ) := by
      calc
        (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ < (m : ℝ) ^ k := pow_lt_pow_right₀ hm_gt1 hk2
    have hε_lt : ε < 1 / (m : ℝ) := by
      dsimp only [ε]
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_strictAnti₀ hm_pos hm_lt_pow
    have hdeg := hlt_deg hε_lt
    rw [hlog_eq] at hdeg ⊢
    have hfloor_eq : Nat.floor (k : ℝ) = k := Nat.floor_natCast k
    obtain ⟨q, hnq⟩ := hk_dvd
    have hceil_eq : Nat.ceil ((n : ℝ) / (k : ℝ)) = q := by
      rw [hnq, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
      exact Nat.ceil_natCast q
    rw [hfloor_eq, hceil_eq] at hdeg
    have hdiv_eq : (n : ℝ) / (k : ℝ) = (q : ℝ) := by
      rw [hnq, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
    rw [hdiv_eq]
    exact_mod_cast hdeg

/-- Counterexample (`(m, n, ε) = (3, 1, 1)`, outside `ε ≤ (m - 1) / m`) for Observation 3.1:
no induced subgraph of $H(1, 3)$ has at least `(1 / 3 + 1) * 3^1 = 4` vertices. -/
theorem not_exists_induce_uniformHammingGraph_density_three_one_one :
    ¬ ∃ S : Finset (Fin 1 → Fin 3), ((1 : ℝ) / 3 + 1) * (3 : ℝ) ^ 1 ≤ (S.card : ℝ) := by
  rintro ⟨S, hS⟩
  have hle : S.card ≤ 3 := by
    calc
      S.card ≤ Fintype.card (Fin 1 → Fin 3) := Finset.card_le_univ S
      _ = 3 := by simp
  have hleR : (S.card : ℝ) ≤ 3 := by exact_mod_cast hle
  linarith

/-- Counterexample (`(m, n, ε) = (3, 1, 1 / 4)`, inside `0 < ε < 1 / m`) for the unrounded
statement of Observation 3.1: no induced subgraph `S` of $H(1, 3)$ satisfies
`(1 / 3 + 1 / 4) * 3 ≤ |S|` and `Δ(H(1, 3)[S]) ≤ 1 / log_3(4)`. -/
theorem not_exists_induce_uniformHammingGraph_printed_ub_three_one_quarter :
    ¬ ∃ S : Finset (Fin 1 → Fin 3),
      ((1 : ℝ) / 3 + (1 / 4 : ℝ)) * (3 : ℝ) ^ 1 ≤ (S.card : ℝ) ∧
      (((uniformHammingGraph 1 3).induce (S : Set (Fin 1 → Fin 3))).maxDegree : ℝ) ≤
        (1 : ℝ) / Real.logb 3 (1 / (1 / 4 : ℝ)) := by
  rintro ⟨S, hcard, hdeg⟩
  have hcard2 : 2 ≤ S.card := by
    by_contra hlt
    have h1 : S.card ≤ 1 := by omega
    have h1R : (S.card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hadj : (uniformHammingGraph 1 3).Adj x y := by
    refine uniformHammingGraph_adj.mpr ⟨0, fun h0 ↦ hxy (funext fun i ↦ ?_),
      fun j hj ↦ absurd (Subsingleton.elim j 0) hj⟩
    rw [Subsingleton.elim i 0, h0]
  have hy_mem : y ∈ (uniformHammingGraph 1 3).neighborFinset x ∩ S :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj, hy⟩
  have hdeg1 : 1 ≤ ((uniformHammingGraph 1 3).induce (S : Set (Fin 1 → Fin 3))).maxDegree :=
    (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨y, hy_mem⟩)).trans
      (card_neighborFinset_inter_le_maxDegree_induce (uniformHammingGraph 1 3) hx)
  have hlog_gt1 : 1 < Real.logb 3 (1 / (1 / 4 : ℝ)) :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hrhs_lt1 : (1 : ℝ) / Real.logb 3 (1 / (1 / 4 : ℝ)) < 1 :=
    (div_lt_one (by linarith)).mpr hlog_gt1
  have hdeg1R : (1 : ℝ) ≤
      (((uniformHammingGraph 1 3).induce (S : Set (Fin 1 → Fin 3))).maxDegree : ℝ) := by
    exact_mod_cast hdeg1
  linarith

private lemma card_le_four_of_maxDegree_induce_two_three_le_one (S : Finset (Fin 2 → Fin 3))
    (hdeg : ((uniformHammingGraph 2 3).induce (S : Set (Fin 2 → Fin 3))).maxDegree ≤ 1) :
    S.card ≤ 4 := by
  let pt (r c : Fin 3) : Fin 2 → Fin 3 := fun i ↦ if i.1 = 0 then r else c
  let row (r : Fin 3) : Finset (Fin 3) := Finset.univ.filter fun c ↦ pt r c ∈ S
  have hpt_inj : ∀ r : Fin 3, Function.Injective (pt r) := fun r c₁ c₂ h ↦ by
    have hval := congrFun h 1
    simpa [pt] using hval
  have hpt_row_adj : ∀ (r : Fin 3) {c₁ c₂ : Fin 3}, c₁ ≠ c₂ →
      (uniformHammingGraph 2 3).Adj (pt r c₁) (pt r c₂) := fun r c₁ c₂ hne ↦ by
    refine uniformHammingGraph_adj.mpr ⟨1, ?_, fun j hj ↦ ?_⟩
    · simpa [pt] using hne
    · have hj0 : j = 0 := by fin_cases j <;> simp_all
      simp [pt, hj0]
  have hpt_col_adj : ∀ {r₁ r₂ : Fin 3} (c : Fin 3), r₁ ≠ r₂ →
      (uniformHammingGraph 2 3).Adj (pt r₁ c) (pt r₂ c) := fun {r₁ r₂} c hne ↦ by
    refine uniformHammingGraph_adj.mpr ⟨0, ?_, fun j hj ↦ ?_⟩
    · simpa [pt] using hne
    · have hj1 : j = 1 := by fin_cases j <;> simp_all
      simp [pt, hj1]
  have hcard_eq_sum : S.card = ∑ r : Fin 3, (row r).card := by
    have hbi : S = (Finset.univ : Finset (Fin 3)).biUnion
        (fun r ↦ (row r).image (pt r)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, row,
        Finset.mem_filter]
      refine ⟨fun hx ↦ ⟨x 0, x 1, ?_, ?_⟩, fun ⟨r, c, hrc, hxeq⟩ ↦ hxeq ▸ hrc⟩
      · have heq : pt (x 0) (x 1) = x := funext fun j ↦ by fin_cases j <;> rfl
        rwa [heq]
      · exact funext fun j ↦ by fin_cases j <;> rfl
    have hdisj : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        (fun r ↦ (row r).image (pt r)) := fun r₁ _ r₂ _ hne ↦
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨c₂, -, heq⟩ := Finset.mem_image.mp hx₂
        have h0 := congrFun heq 0
        simp [pt] at h0
        exact hne h0.symm
    rw [hbi, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.card_image_of_injective _ (hpt_inj r)
  have hrow_le2 : ∀ r : Fin 3, (row r).card ≤ 2 := fun r ↦ by
    by_contra hgt
    have hcard_le : (row r).card ≤ 3 := (row r).card_le_univ.trans_eq (by simp)
    have huniv : row r = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp only [Fintype.card_fin]; omega)
    have hmem0 : (0 : Fin 3) ∈ row r := huniv.symm ▸ Finset.mem_univ _
    have hmem1 : (1 : Fin 3) ∈ row r := huniv.symm ▸ Finset.mem_univ _
    have hmem2 : (2 : Fin 3) ∈ row r := huniv.symm ▸ Finset.mem_univ _
    have h0 : pt r 0 ∈ S := (Finset.mem_filter.mp hmem0).2
    have h1 : pt r 1 ∈ S := (Finset.mem_filter.mp hmem1).2
    have h2 : pt r 2 ∈ S := (Finset.mem_filter.mp hmem2).2
    have hsub : ({pt r 1, pt r 2} : Finset (Fin 2 → Fin 3)) ⊆
        (uniformHammingGraph 2 3).neighborFinset (pt r 0) ∩ S := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨(mem_neighborFinset _ _ _).mpr (hpt_row_adj r (by decide)), h1⟩
      · exact Finset.mem_inter.mpr
          ⟨(mem_neighborFinset _ _ _).mpr (hpt_row_adj r (by decide)), h2⟩
    have hpair : ({pt r 1, pt r 2} : Finset (Fin 2 → Fin 3)).card = 2 :=
      Finset.card_pair fun h ↦ absurd (hpt_inj r h) (by decide)
    have h2le := hpair ▸ (Finset.card_le_card hsub).trans
      (card_neighborFinset_inter_le_maxDegree_induce (uniformHammingGraph 2 3) h0)
    omega
  by_cases hex2 : ∃ r₀ : Fin 3, (row r₀).card = 2
  · obtain ⟨r₀, hr₀⟩ := hex2
    have hother_le1 : ∀ r : Fin 3, r ≠ r₀ → (row r).card ≤ 1 := fun r hne ↦ by
      have hdisj : Disjoint (row r) (row r₀) := by
        refine Finset.disjoint_left.mpr fun c hc_r hc_r₀ ↦ ?_
        have hex_other : ∃ c' ∈ row r₀, c' ≠ c := by
          by_contra! hall
          have hsub : row r₀ ⊆ {c} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
          have := (Finset.card_le_card hsub).trans (Finset.card_singleton c).le
          omega
        obtain ⟨c', hc', hcc'⟩ := hex_other
        have hx0 : pt r₀ c ∈ S := (Finset.mem_filter.mp hc_r₀).2
        have hx1 : pt r₀ c' ∈ S := (Finset.mem_filter.mp hc').2
        have hx2 : pt r c ∈ S := (Finset.mem_filter.mp hc_r).2
        have hsub : ({pt r₀ c', pt r c} : Finset (Fin 2 → Fin 3)) ⊆
            (uniformHammingGraph 2 3).neighborFinset (pt r₀ c) ∩ S := fun y hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_inter.mpr
              ⟨(mem_neighborFinset _ _ _).mpr (hpt_row_adj r₀ hcc'.symm), hx1⟩
          · exact Finset.mem_inter.mpr
              ⟨(mem_neighborFinset _ _ _).mpr (hpt_col_adj c hne.symm), hx2⟩
        have hpair : ({pt r₀ c', pt r c} : Finset (Fin 2 → Fin 3)).card = 2 :=
          Finset.card_pair fun h ↦ by
            have h0 := congrFun h 0
            simp [pt] at h0
            exact hne h0.symm
        have h2le := hpair ▸ (Finset.card_le_card hsub).trans
          (card_neighborFinset_inter_le_maxDegree_induce (uniformHammingGraph 2 3) hx0)
        omega
      have hunion : (row r).card + (row r₀).card ≤ 3 :=
        (Finset.card_union_of_disjoint hdisj).symm.trans_le
          ((row r ∪ row r₀).card_le_univ.trans_eq (by simp))
      omega
    rw [hcard_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hr₀]
    have hsum_er : ∑ r ∈ (Finset.univ : Finset (Fin 3)).erase r₀, (row r).card ≤ 2 := by
      calc
        ∑ r ∈ (Finset.univ : Finset (Fin 3)).erase r₀, (row r).card ≤
            ∑ _r ∈ (Finset.univ : Finset (Fin 3)).erase r₀, 1 :=
          Finset.sum_le_sum fun r hr ↦ hother_le1 r (Finset.ne_of_mem_erase hr)
        _ = 2 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ r₀)]
    omega
  · push Not at hex2
    have hle1 : ∀ r : Fin 3, (row r).card ≤ 1 := fun r ↦ by
      have := hrow_le2 r
      have := hex2 r
      omega
    rw [hcard_eq_sum]
    calc
      ∑ r : Fin 3, (row r).card ≤ ∑ _r : Fin 3, 1 := Finset.sum_le_sum fun r _ ↦ hle1 r
      _ = 3 := by simp
      _ ≤ 4 := by decide

/-- Counterexample (`(m, n, ε) = (3, 2, 1 / 6)`, inside `0 < ε < 1 / m` and `n ≥ 2`) for the
unrounded statement of Observation 3.1: no induced subgraph `S` of $H(2, 3)$ satisfies
`(1 / 3 + 1 / 6) * 3^2 ≤ |S|` and `Δ(H(2, 3)[S]) ≤ 2 / log_3(6)`. -/
theorem not_exists_induce_uniformHammingGraph_printed_ub_three_two_sixth :
    ¬ ∃ S : Finset (Fin 2 → Fin 3),
      ((1 : ℝ) / 3 + (1 / 6 : ℝ)) * (3 : ℝ) ^ 2 ≤ (S.card : ℝ) ∧
      (((uniformHammingGraph 2 3).induce (S : Set (Fin 2 → Fin 3))).maxDegree : ℝ) ≤
        (2 : ℝ) / Real.logb 3 (1 / (1 / 6 : ℝ)) := by
  rintro ⟨S, hcard, hdeg⟩
  have hpow : (3 : ℝ) ^ (3 / 2 : ℝ) < 6 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlog : (3 / 2 : ℝ) < Real.logb 3 (1 / (1 / 6 : ℝ)) :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr (by simpa using hpow)
  have hdiv_lt : (2 : ℝ) / Real.logb 3 (1 / (1 / 6 : ℝ)) < 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hdeg_lt2 : (((uniformHammingGraph 2 3).induce (S : Set (Fin 2 → Fin 3))).maxDegree : ℝ) <
      2 := hdeg.trans_lt hdiv_lt
  have hdeg_le1 : ((uniformHammingGraph 2 3).induce (S : Set (Fin 2 → Fin 3))).maxDegree ≤ 1 := by
    have hnat : ((uniformHammingGraph 2 3).induce (S : Set (Fin 2 → Fin 3))).maxDegree < 2 := by
      exact_mod_cast hdeg_lt2
    omega
  have hS_le4 : S.card ≤ 4 := card_le_four_of_maxDegree_induce_two_three_le_one S hdeg_le1
  have hS_le4R : (S.card : ℝ) ≤ 4 := by exact_mod_cast hS_le4
  linarith

/-! ### 3. Supersaturation, Potechin–Tsang, and Rodemich Lower Bounds -/

private abbrev ZeroAt (n m : ℕ) (i : Fin n) : Type :=
  {u : Fin n → Fin m // (u i).1 = 0}

private noncomputable instance instFintypeZeroAt (n m : ℕ) (i : Fin n) :
    Fintype (ZeroAt n m i) :=
  Subtype.fintype (fun u : Fin n → Fin m ↦ (u i).1 = 0)

private def zeroAtEquiv (n m : ℕ) (hm : 1 ≤ m) (i : Fin n) :
    (Fin n → Fin m) ≃ ZeroAt n m i × Fin m where
  toFun x := (⟨Function.update x i ⟨0, hm⟩, by simp⟩, x i)
  invFun p := Function.update p.1.1 i p.2
  left_inv x := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (by simp)
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
      exact p.1.2.symm
    · simp [hj]

private lemma card_zeroAt {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (i : Fin n) :
    Fintype.card (ZeroAt n m i) = m ^ (n - 1) := by
  have hcard : Fintype.card (Fin n → Fin m) = Fintype.card (ZeroAt n m i) * Fintype.card (Fin m) :=
    (Fintype.card_congr (zeroAtEquiv n m hm i)).trans (Fintype.card_prod _ _)
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    show m ^ n = m ^ (n - 1) * m from by rw [← pow_succ, Nat.sub_add_cancel hn]] at hcard
  exact (Nat.eq_of_mul_eq_mul_right hm hcard).symm

private def fiberCount {n m : ℕ} (S : Finset (Fin n → Fin m)) (i : Fin n)
    (u : ZeroAt n m i) : ℕ :=
  (Finset.univ.filter fun a : Fin m ↦ Function.update u.1 i a ∈ S).card

private lemma fiberCount_le {n m : ℕ} (S : Finset (Fin n → Fin m)) (i : Fin n)
    (u : ZeroAt n m i) : fiberCount S i u ≤ m := by
  simpa [fiberCount] using (Finset.filter (fun a : Fin m ↦ Function.update u.1 i a ∈ S)
    Finset.univ).card_le_univ

private lemma sum_fiberCount_eq_card {n m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin n → Fin m))
    (i : Fin n) : (∑ u : ZeroAt n m i, fiberCount S i u) = S.card := by
  classical
  have hsum_ind : ∀ u : ZeroAt n m i,
      fiberCount S i u = ∑ a : Fin m, if Function.update u.1 i a ∈ S then 1 else 0 := fun u ↦ by
    rw [fiberCount, Finset.card_filter]
  have hrew : (∑ u : ZeroAt n m i, fiberCount S i u) =
      ∑ p : ZeroAt n m i × Fin m, if Function.update p.1.1 i p.2 ∈ S then 1 else 0 := by
    calc
      ∑ u : ZeroAt n m i, fiberCount S i u =
          ∑ u : ZeroAt n m i, ∑ a : Fin m, if Function.update u.1 i a ∈ S then 1 else 0 :=
        Finset.sum_congr rfl fun u _ ↦ hsum_ind u
      _ = ∑ p : ZeroAt n m i × Fin m, if Function.update p.1.1 i p.2 ∈ S then 1 else 0 :=
        (Fintype.sum_prod_type'
          (fun (u : ZeroAt n m i) (a : Fin m) ↦ if Function.update u.1 i a ∈ S then 1 else 0)).symm
  have hcomp : (∑ p : ZeroAt n m i × Fin m, if Function.update p.1.1 i p.2 ∈ S then 1 else 0) =
      ∑ x : Fin n → Fin m, if x ∈ S then 1 else 0 :=
    Equiv.sum_comp (zeroAtEquiv n m hm i).symm (fun x : Fin n → Fin m ↦ if x ∈ S then 1 else 0)
  rw [hrew, hcomp]
  simp

private lemma card_neighborFinset_inter_eq_sum_fiberCount_sub_one {n m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin n → Fin m)) {x : Fin n → Fin m} (hx : x ∈ S) :
    ((uniformHammingGraph n m).neighborFinset x ∩ S).card =
      ∑ i : Fin n,
        (fiberCount S i ⟨Function.update x i ⟨0, hm⟩, by simp⟩ - 1) := by
  classical
  let E : Finset ((_ : Fin n) × Fin m) := (Finset.univ : Finset (Fin n)).sigma
    (fun i ↦ Finset.univ.filter fun a : Fin m ↦ a ≠ x i ∧ Function.update x i a ∈ S)
  have hbij : ((uniformHammingGraph n m).neighborFinset x ∩ S).card = E.card := by
    refine (Finset.card_bij (fun p _ ↦ Function.update x p.1 p.2) ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨-, hne, hmem⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
      exact Finset.mem_inter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr (adj_uniformHammingGraph_update x p.1 hne), hmem⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨-, hne₁, -⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2
      obtain ⟨-, hne₂, -⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2
      have hi : p₁.1 = p₂.1 := by
        by_contra hne_i
        have hval := congrFun heq p₁.1
        rw [Function.update_self, Function.update_of_ne hne_i] at hval
        exact hne₁ hval
      rcases p₁ with ⟨i₁, a₁⟩
      rcases p₂ with ⟨i₂, a₂⟩
      dsimp only at hi
      subst hi
      have ha : a₁ = a₂ := by
        have hval := congrFun heq i₁
        rwa [Function.update_self, Function.update_self] at hval
      subst ha
      rfl
    · intro y hy
      obtain ⟨hadj, hyS⟩ := Finset.mem_inter.mp hy
      rw [mem_neighborFinset, uniformHammingGraph_eq_hammingGraph, hammingGraph_eq_piHammingGraph,
        piHammingGraph_adj_iff_exists_update] at hadj
      obtain ⟨i, a, hne, rfl⟩ := hadj
      exact ⟨⟨i, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne, hyS⟩⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let u : ZeroAt n m i := ⟨Function.update x i ⟨0, hm⟩, by simp⟩
  have hupd_eq : ∀ a : Fin m, Function.update u.1 i a = Function.update x i a := fun a ↦ by
    ext j
    by_cases hj : j = i
    · subst hj; simp [u]
    · simp [u, hj]
  have hx_mem : x i ∈ Finset.univ.filter (fun a : Fin m ↦ Function.update u.1 i a ∈ S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hupd_eq] using hx⟩
  have hfilt_er : (Finset.univ.filter fun a : Fin m ↦ a ≠ x i ∧ Function.update x i a ∈ S) =
      (Finset.univ.filter fun a : Fin m ↦ Function.update u.1 i a ∈ S).erase (x i) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hupd_eq]
  rw [hfilt_er, Finset.card_erase_of_mem hx_mem]
  rfl

private lemma sum_degree_induce_uniformHammingGraph_eq {n m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin n → Fin m)) :
    (∑ x ∈ S, ((uniformHammingGraph n m).neighborFinset x ∩ S).card) =
      ∑ i : Fin n, ∑ u : ZeroAt n m i, fiberCount S i u * (fiberCount S i u - 1) := by
  classical
  calc
    (∑ x ∈ S, ((uniformHammingGraph n m).neighborFinset x ∩ S).card) =
        ∑ x ∈ S, ∑ i : Fin n,
          (fiberCount S i ⟨Function.update x i ⟨0, hm⟩, by simp⟩ - 1) := by
      refine Finset.sum_congr rfl fun x hx ↦
        card_neighborFinset_inter_eq_sum_fiberCount_sub_one hm S hx
    _ = ∑ i : Fin n, ∑ x ∈ S,
          (fiberCount S i ⟨Function.update x i ⟨0, hm⟩, by simp⟩ - 1) := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ u : ZeroAt n m i, fiberCount S i u * (fiberCount S i u - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let g : (Fin n → Fin m) → ℕ :=
        fun x ↦ fiberCount S i ⟨Function.update x i ⟨0, hm⟩, by simp⟩ - 1
      have hS_filt : S = Finset.univ.filter (· ∈ S) := by ext x; simp
      have hsplit : (∑ x ∈ S, g x) = ∑ x : Fin n → Fin m, if x ∈ S then g x else 0 := by
        conv_lhs => rw [hS_filt]
        exact Finset.sum_filter (· ∈ S) g
      change (∑ x ∈ S, g x) = _
      rw [hsplit, ← Equiv.sum_comp (zeroAtEquiv n m hm i).symm
        (fun x ↦ if x ∈ S then g x else 0), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change (∑ a : Fin m, if Function.update u.1 i a ∈ S then g (Function.update u.1 i a)
        else 0) = _
      have hterm : ∀ a : Fin m,
          (if Function.update u.1 i a ∈ S then g (Function.update u.1 i a) else 0) =
            if Function.update u.1 i a ∈ S then fiberCount S i u - 1 else 0 := fun a ↦ by
        have hsub : (⟨Function.update (Function.update u.1 i a) i ⟨0, hm⟩, by simp⟩ :
            ZeroAt n m i) = u := by
          apply Subtype.ext
          ext j
          rcases eq_or_ne j i with rfl | hj
          · simp only [Function.update_self]
            exact u.2.symm
          · simp [hj]
        dsimp only [g]
        rw [hsub]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rfl

/-- **Supersaturation Lower Bound** (Proposition 3.2, `main2.tex:434-459`): for all `m ≥ 2`,
`n ≥ 1`, and `ε > 0`, every induced subgraph `S` of $H(n, m)$ on strictly more than
`(1 / m + ε) * m ^ n` vertices has maximum degree at least `2 * ε * n / ((m - 1) * (1 / m + ε))`. -/
theorem prop_lb {m n : ℕ} {ε : ℝ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hε : 0 < ε)
    (S : Finset (Fin n → Fin m)) (hS : ((1 : ℝ) / (m : ℝ) + ε) * (m : ℝ) ^ n < (S.card : ℝ)) :
    2 * ε * (n : ℝ) / (((m : ℝ) - 1) * ((1 : ℝ) / (m : ℝ) + ε)) ≤
      (((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree : ℝ) := by
  classical
  have hm1 : 1 ≤ m := by omega
  let Pairs := (Finset.univ : Finset (Σ i : Fin n, ZeroAt n m i))
  let P₁ := Pairs.filter fun p ↦ fiberCount S p.1 p.2 ≤ 1
  let P₂ := Pairs.filter fun p ↦ 2 ≤ fiberCount S p.1 p.2
  have hPairs_card : Pairs.card = n * m ^ (n - 1) := by
    simp [Pairs, card_zeroAt hn hm1]
  have hP_add : P₁.card + P₂.card = n * m ^ (n - 1) := by
    rw [← hPairs_card]
    have hneg : P₂ = Pairs.filter fun p ↦ ¬ (fiberCount S p.1 p.2 ≤ 1) := by
      ext p; simp [P₂]; omega
    rw [hneg]
    exact Finset.card_filter_add_card_filter_not _
  have hsum_all : (∑ p ∈ Pairs, fiberCount S p.1 p.2) = n * S.card := by
    change (∑ p : Σ i : Fin n, ZeroAt n m i, fiberCount S p.1 p.2) = n * S.card
    rw [Fintype.sum_sigma]
    simp_rw [sum_fiberCount_eq_card hm1 S]
    simp
  have hsum_def : (∑ p ∈ Pairs, (m - fiberCount S p.1 p.2)) + n * S.card = n * m ^ n := by
    rw [← hsum_all, ← Finset.sum_add_distrib]
    have hcongr : (∑ p ∈ Pairs, (m - fiberCount S p.1 p.2 + fiberCount S p.1 p.2)) =
        ∑ _p ∈ Pairs, m :=
      Finset.sum_congr rfl fun p _ ↦ Nat.sub_add_cancel (fiberCount_le S p.1 p.2)
    rw [hcongr, Finset.sum_const, hPairs_card, smul_eq_mul, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel hn]
  have hmarkov : (m - 1) * P₁.card ≤ n * m ^ n - n * S.card := by
    have hP₁_le : (m - 1) * P₁.card ≤ ∑ p ∈ P₁, (m - fiberCount S p.1 p.2) := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp ↦ by
        have hp1 := (Finset.mem_filter.mp hp).2
        omega
    have hsub_le : ∑ p ∈ P₁, (m - fiberCount S p.1 p.2) ≤
        ∑ p ∈ Pairs, (m - fiberCount S p.1 p.2) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hN₂_int : (n : ℤ) * ((S.card : ℤ) - (m : ℤ) ^ (n - 1)) ≤
      ((m : ℤ) - 1) * (P₂.card : ℤ) := by
    have hle_tot : n * S.card ≤ n * m ^ n := by omega
    have hmarkovZ : ((m : ℤ) - 1) * (P₁.card : ℤ) ≤
        (n : ℤ) * (m : ℤ) ^ n - (n : ℤ) * (S.card : ℤ) := by
      have hz : (((m - 1) * P₁.card : ℕ) : ℤ) ≤ ((n * m ^ n - n * S.card : ℕ) : ℤ) := by
        exact_mod_cast hmarkov
      push_cast [Nat.cast_sub hm1, Nat.cast_sub hle_tot] at hz
      exact hz
    have hP_addZ : (P₁.card : ℤ) + (P₂.card : ℤ) = (n : ℤ) * (m : ℤ) ^ (n - 1) := by
      exact_mod_cast hP_add
    have hpowZ : (m : ℤ) ^ n = (m : ℤ) * (m : ℤ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    nlinarith
  set Δ := ((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree
  have hdeg_sum_le : (∑ x ∈ S, ((uniformHammingGraph n m).neighborFinset x ∩ S).card) ≤
      S.card * Δ := by
    calc
      (∑ x ∈ S, ((uniformHammingGraph n m).neighborFinset x ∩ S).card) ≤ ∑ _x ∈ S, Δ :=
        Finset.sum_le_sum fun x hx ↦
          card_neighborFinset_inter_le_maxDegree_induce (uniformHammingGraph n m) hx
      _ = S.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
  have h2P₂_le_sum : 2 * P₂.card ≤
      ∑ p ∈ Pairs, fiberCount S p.1 p.2 * (fiberCount S p.1 p.2 - 1) := by
    calc
      2 * P₂.card = ∑ _p ∈ P₂, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ P₂, fiberCount S p.1 p.2 * (fiberCount S p.1 p.2 - 1) :=
        Finset.sum_le_sum fun p hp ↦ by
          have hp2 := (Finset.mem_filter.mp hp).2
          nlinarith [show 1 ≤ fiberCount S p.1 p.2 - 1 by omega]
      _ ≤ ∑ p ∈ Pairs, fiberCount S p.1 p.2 * (fiberCount S p.1 p.2 - 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_pairs_eq : (∑ p ∈ Pairs, fiberCount S p.1 p.2 * (fiberCount S p.1 p.2 - 1)) =
      ∑ x ∈ S, ((uniformHammingGraph n m).neighborFinset x ∩ S).card := by
    change (∑ p : Σ i : Fin n, ZeroAt n m i, fiberCount S p.1 p.2 * (fiberCount S p.1 p.2 - 1)) = _
    rw [Fintype.sum_sigma, sum_degree_induce_uniformHammingGraph_eq hm1 S]
  have h2P₂_le_SΔ : 2 * P₂.card ≤ S.card * Δ :=
    h2P₂_le_sum.trans (hsum_pairs_eq ▸ hdeg_sum_le)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_sub1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_trans (by positivity) hS
  have hN₂_real : (n : ℝ) * ((S.card : ℝ) - (m : ℝ) ^ (n - 1)) ≤
      ((m : ℝ) - 1) * (P₂.card : ℝ) := by
    exact_mod_cast hN₂_int
  have h2P₂_real : 2 * (P₂.card : ℝ) ≤ (S.card : ℝ) * (Δ : ℝ) := by
    exact_mod_cast h2P₂_le_SΔ
  have hmul_ineq : 2 * (n : ℝ) * ((S.card : ℝ) - (m : ℝ) ^ (n - 1)) ≤
      ((m : ℝ) - 1) * (S.card : ℝ) * (Δ : ℝ) := by
    nlinarith
  have havg_ge : 2 * (n : ℝ) * (1 - (m : ℝ) ^ (n - 1) / (S.card : ℝ)) / ((m : ℝ) - 1) ≤
      (Δ : ℝ) := by
    rw [div_le_iff₀ hm_sub1_pos]
    have hrew : 2 * (n : ℝ) * (1 - (m : ℝ) ^ (n - 1) / (S.card : ℝ)) =
        2 * (n : ℝ) * ((S.card : ℝ) - (m : ℝ) ^ (n - 1)) / (S.card : ℝ) := by
      field_simp [hS_pos.ne']
    rw [hrew, div_le_iff₀ hS_pos]
    linarith
  have hm_pow : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hdens_pos : (0 : ℝ) < (1 : ℝ) / (m : ℝ) + ε := by positivity
  have hratio_lt : (m : ℝ) ^ (n - 1) / (S.card : ℝ) <
      ((1 : ℝ) / (m : ℝ)) / ((1 : ℝ) / (m : ℝ) + ε) := by
    rw [div_lt_div_iff₀ hS_pos hdens_pos]
    have hlhs : (m : ℝ) ^ (n - 1) * ((1 : ℝ) / (m : ℝ) + ε) =
        ((1 : ℝ) / (m : ℝ) + ε) * (m : ℝ) ^ n / (m : ℝ) := by
      rw [hm_pow]
      field_simp [hm_pos.ne']
    have hrhs : (1 : ℝ) / (m : ℝ) * (S.card : ℝ) = (S.card : ℝ) / (m : ℝ) := by ring
    rw [hlhs, hrhs]
    exact div_lt_div_of_pos_right hS hm_pos
  have hcomp_gt : ε / ((1 : ℝ) / (m : ℝ) + ε) <
      1 - (m : ℝ) ^ (n - 1) / (S.card : ℝ) := by
    have heq1 : 1 - ((1 : ℝ) / (m : ℝ)) / ((1 : ℝ) / (m : ℝ) + ε) =
        ε / ((1 : ℝ) / (m : ℝ) + ε) := by
      field_simp [hdens_pos.ne']
      ring
    linarith
  have hfin : 2 * ε * (n : ℝ) / (((m : ℝ) - 1) * ((1 : ℝ) / (m : ℝ) + ε)) ≤
      2 * (n : ℝ) * (1 - (m : ℝ) ^ (n - 1) / (S.card : ℝ)) / ((m : ℝ) - 1) := by
    have hrew : 2 * ε * (n : ℝ) / (((m : ℝ) - 1) * ((1 : ℝ) / (m : ℝ) + ε)) =
        2 * (n : ℝ) * (ε / ((1 : ℝ) / (m : ℝ) + ε)) / ((m : ℝ) - 1) := by
      field_simp [hm_sub1_pos.ne', hdens_pos.ne']
    rw [hrew]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp_gt.le (by positivity))
      hm_sub1_pos.le
  exact hfin.trans havg_ge

/-- **Potechin–Tsang Density-$1/2$ Observation** (`main2.tex:465-467`): for all `m ≥ 3` and
`n : ℕ`, every induced subgraph `S` of $H(n, m)$ on strictly more than `(1 / 2) * m ^ n` vertices
satisfies `√((m - 1) n / 2) ≤ Δ(H(n, m)[S])`. -/
theorem obs_potechin_tsang {m n : ℕ} (hm : 3 ≤ m)
    (S : Finset (Fin n → Fin m)) (hS : (1 / 2 : ℝ) * (m : ℝ) ^ n < (S.card : ℝ)) :
    Real.sqrt (((m : ℝ) - 1) * (n : ℝ) / 2) ≤
      (((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree : ℝ) := by
  have hlt : m ^ n < 2 * S.card := by
    have h2 : ((m ^ n : ℕ) : ℝ) < ((2 * S.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have hcast : (((m - 1) * n : ℕ) : ℝ) = ((m : ℝ) - 1) * (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  exact hcast ▸
    sqrt_le_maxDegree_induce_uniformHammingGraph_of_half_lt (by omega) hlt

/-- **Rodemich / Domination-Number Observation** (`main2.tex:470-472`): for all `m ≥ 2` and
`n ≥ 2` (ensuring `n - 1 > 0`), every induced subgraph `S` of $H(n, m)$ on strictly more than
`m ^ n - max (m ^ (n - 1) / (n - 1)) (m ^ n / ((m - 1) n + 1))` vertices has maximum degree
at least `(m - 1) * n` (and in fact equal to `(m - 1) * n`). -/
theorem obs_rodemich {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (S : Finset (Fin n → Fin m))
    (hS : (m : ℝ) ^ n - max ((m : ℝ) ^ (n - 1) / ((n : ℝ) - 1))
        ((m : ℝ) ^ n / (((m : ℝ) - 1) * (n : ℝ) + 1)) < (S.card : ℝ)) :
    (m - 1) * n ≤
      ((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree := by
  have hcast : (((m - 1) * n + 1 : ℕ) : ℝ) = ((m : ℝ) - 1) * (n : ℝ) + 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    rfl
  exact (maxDegree_induce_uniformHammingGraph_eq_of_sub_max_lt_card hn
    (by omega : 1 ≤ m) (S := S) (by rwa [hcast])).ge

/-- **Rodemich / Domination-Number Observation for $n = 1$** (`main2.tex:470-472`): for all
`m ≥ 2`, every induced subgraph `S` of $H(1, m) \cong K_m$ on strictly more than
`m - 1 = m^1 - γ(H(1, m))` vertices has maximum degree at least `m - 1`. -/
theorem obs_rodemich_one {m : ℕ} (hm : 2 ≤ m) (S : Finset (Fin 1 → Fin m))
    (hS : (m : ℝ) - 1 < (S.card : ℝ)) :
    m - 1 ≤ ((uniformHammingGraph 1 m).induce (S : Set (Fin 1 → Fin m))).maxDegree := by
  have hnat : Fintype.card (Fin 1 → Fin m) - dominationNumber (uniformHammingGraph 1 m) <
      S.card := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      dominationNumber_uniformHammingGraph_one (by omega : 1 ≤ m)]
    have hreal : ((m - 1 : ℕ) : ℝ) < (S.card : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      exact hS
    exact_mod_cast hreal
  have hne : Nonempty (Fin 1 → Fin m) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hreg := _root_.SimpleGraph.isRegularOfDegree_uniformHammingGraph 1 m
  simpa using (maxDegree_induce_eq_of_sub_dominationNumber_lt_card
    (uniformHammingGraph 1 m) hreg hnat).ge

/-- **Concrete Joint Witness on $H(2, 3)$**: verifies `obs_ub`, `prop_lb`, `obs_potechin_tsang`,
and `obs_rodemich` on the $3 \times 3$ rook graph $H(2, 3)$ ($m = 3$, $n = 2$). -/
theorem largeSubgraphs_two_three_witness :
    (∃ S : Finset (Fin 2 → Fin 3),
      ((1 : ℝ) / 3 + (1 / 3 : ℝ)) * (3 : ℝ) ^ 2 ≤ (S.card : ℝ) ∧
      ((uniformHammingGraph 2 3).induce (S : Set (Fin 2 → Fin 3))).maxDegree ≤
        Nat.ceil ((1 / 3 : ℝ) * 3) * 2) ∧
    (∀ S : Finset (Fin 2 → Fin 3),
      ((1 : ℝ) / 3 + (1 / 6 : ℝ)) * (3 : ℝ) ^ 2 < (S.card : ℝ) →
      Real.sqrt (((3 : ℝ) - 1) * 2 / 2) ≤
        (((uniformHammingGraph 2 3).induce
          (S : Set (Fin 2 → Fin 3))).maxDegree : ℝ) ∧
      2 * (1 / 6 : ℝ) * 2 / ((3 - 1) * ((1 : ℝ) / 3 + 1 / 6)) ≤
        (((uniformHammingGraph 2 3).induce
          (S : Set (Fin 2 → Fin 3))).maxDegree : ℝ)) ∧
    (∀ S : Finset (Fin 2 → Fin 3),
      (3 : ℝ) ^ 2 - max ((3 : ℝ) ^ (2 - 1) / ((2 : ℝ) - 1))
        ((3 : ℝ) ^ 2 / (((3 : ℝ) - 1) * 2 + 1)) < (S.card : ℝ) →
      (3 - 1) * 2 ≤
        ((uniformHammingGraph 2 3).induce (S : Set (Fin 2 → Fin 3))).maxDegree) := by
  refine ⟨?_, fun S hS ↦ ⟨?_, ?_⟩, fun S hS ↦ obs_rodemich (by decide) (by decide) S hS⟩
  · obtain ⟨S, hcard, -, hge⟩ :=
      obs_ub (m := 3) (n := 2) (ε := (1 / 3 : ℝ)) (by decide) (by decide)
        (by norm_num) (by norm_num)
    exact ⟨S, hcard, hge (by norm_num)⟩
  · exact obs_potechin_tsang (by decide) S (by linarith)
  · exact prop_lb (by decide) (by decide) (by norm_num) S hS

end Papers.arxiv_2505_08951
