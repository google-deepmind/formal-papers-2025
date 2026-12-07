module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Kroesche, Lance L. Littlejohn,
   Graeme Reinhart, "Carl Størmer and his Numbers", arXiv:2511.03030 (v3),
   https://arxiv.org/abs/2511.03030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03030.StormerNumbers

import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Full Verification of Tables 1, 2, and 3 (`N = 100`)

This module exhaustively certifies Tables 1 and 2 and the `N = 100` entry of Table 3 from
Sections 2 and 3 of
`Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex` (`arXiv:2511.03030v3`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_03030.table1Pairs`,
  `Papers.arxiv_2511_03030.table1_certified`,
  `Papers.arxiv_2511_03030.table1_complete_le_373`: complete verification of all `35` pairs
  `(p, S(p))` in Table 1 (`p ≡ 1 [MOD 4]`, `p ≤ 373`), together with all `26` individual
  `stormerFun_*` theorems not already listed in `Basic.lean` or `StormerNumbers.lean`.
- `Papers.arxiv_2511_03030.table2_all_mem_stormerNumbers`,
  `Papers.arxiv_2511_03030.table2_exact_Icc_107_stormerNumbers`,
  `Papers.arxiv_2511_03030.table2_exact_Icc_107_stormerSet`,
  `Papers.arxiv_2511_03030.table2_card_76`: complete verification that all `75` entries in
  Table 2 are Størmer numbers and that `insert 89 table2List.toFinset` coincides exactly with
  `Set.Icc 1 107 ∩ Nat.stormerNumbers` (`76` elements; `75` under Definition 2.1).
- `Papers.arxiv_2511_03030.table3_100_exact`,
  `Papers.arxiv_2511_03030.table3_100_weak_bound_eq_86`: exact counts for `N = 100` (`70` in
  `Nat.stormerNumbers`, `69` in `stormerSet`), plus verification that `86` counts positive integers
  `≤ 100` satisfying the weaker bound `n ≤ (n ^ 2 + 1).maxPrimeFac`.

## Source correspondence

- `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex`:
  - Section 2, Table 1 (L206–225): `table1Pairs`, `table1_certified`, `table1_complete_le_373`,
    `stormerFun_41` through `stormerFun_373`.
  - Section 2, Table 2 (L228–245): `table2_all_mem_stormerNumbers`,
    `table2_exact_Icc_107_stormerNumbers`, `table2_exact_Icc_107_stormerSet`, `table2_card_76`.
  - Section 3, Table 3 (`N = 100`, L367): `table3_100_exact`, `table3_100_weak_bound_eq_86`.
-/

namespace Papers.arxiv_2511_03030

public section

/-! ### Bounded-Depth Search and Small Primality Certificates -/

section SmallPrimeCert

private def forallPow2 (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => f lo
  | k + 1 => forallPow2 f lo k && forallPow2 f (lo + 2 ^ k) k

private lemma forallPow2_spec (f : ℕ → Bool) :
    ∀ (k lo : ℕ), forallPow2 f lo k = true →
      ∀ n : ℕ, lo ≤ n → n < lo + 2 ^ k → f n = true := by
  intro k
  induction k with
  | zero =>
    intro lo h n hlo hhi
    have heq : n = lo := by omega
    subst heq
    exact h
  | succ k ih =>
    intro lo h n hlo hhi
    simp only [forallPow2, Bool.and_eq_true] at h
    rcases lt_or_ge n (lo + 2 ^ k) with hlt | hge
    · exact ih lo h.1 n hlo hlt
    · exact ih (lo + 2 ^ k) h.2 n hge (by rw [pow_succ, mul_two] at hhi; omega)

private def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlySorted (b :: t)

private lemma nodup_of_isStrictlySorted :
    ∀ l : List ℕ, isStrictlySorted l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a t ih =>
    cases t with
    | nil => intro _; exact List.nodup_singleton a
    | cons b t' =>
      intro h
      simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hnodup : (b :: t').Nodup := ih h.2
      have hlt_all : ∀ x ∈ b :: t', a < x := by
        clear hnodup ih
        have hchain : ∀ (u : ℕ) (us : List ℕ),
            isStrictlySorted (u :: us) = true → ∀ x ∈ us, u < x := by
          intro u us
          induction us generalizing u with
          | nil => intro _ _ hx; cases hx
          | cons v vs ihs =>
            intro hs x hx
            simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hs.1
            · exact hs.1.trans (ihs v hs.2 x hx')
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h.1
        · exact h.1.trans (hchain b t' h.2 x hx')
      refine List.nodup_cons.mpr ⟨fun ha ↦ ?_, hnodup⟩
      exact absurd (hlt_all a ha) (lt_irrefl a)

private def primesUpTo107 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97, 101, 103, 107]

private lemma primesUpTo107_complete :
    ∀ q : ℕ, q ≤ 107 → q.Prime → q ∈ primesUpTo107 := by
  have hchk :
      forallPow2 (fun q ↦
        decide (q ≤ 1 ∨ 107 < q ∨ q ∈ primesUpTo107) ||
          [2, 3, 5, 7].any (fun d ↦ decide (d * d ≤ q ∧ q % d = 0))) 0 7 = true := by
    decide
  intro q hq107 hqp
  have hmem := forallPow2_spec _ 7 0 hchk q (Nat.zero_le q) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hmem
  rcases hmem with (h1 | hgt | hmem) | ⟨d, hd, hd2, hmod⟩
  · have := hqp.two_le; omega
  · omega
  · exact hmem
  · exfalso
    have hd_prime : d.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> decide
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hqp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · exact hd_prime.ne_one rfl
    · have := hd_prime.two_le; nlinarith

private def isPrimeBelow11881 (p : ℕ) : Bool :=
  decide (2 ≤ p) && primesUpTo107.all (fun q ↦ decide (p < q * q ∨ p % q ≠ 0))

private lemma prime_of_isPrimeBelow11881 {p : ℕ} (hlt : p < 109 * 109)
    (hchk : isPrimeBelow11881 p = true) : p.Prime := by
  by_contra hnp
  simp only [isPrimeBelow11881, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  have hp_pos : 0 < p := by omega
  have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self hp_pos hnp
  have hmf_lt109 : p.minFac < 109 := by nlinarith
  have hmf_ne108 : p.minFac ≠ 108 := by
    intro h108
    rw [h108] at hmf_prime
    exact absurd hmf_prime (by decide)
  have hmf_le107 : p.minFac ≤ 107 := by omega
  have hmf_mem : p.minFac ∈ primesUpTo107 :=
    primesUpTo107_complete p.minFac hmf_le107 hmf_prime
  have hq := hchk.2 p.minFac hmf_mem
  have hmod0 : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt' | hne0
  · rw [sq] at hmf_sq; omega
  · exact hne0 hmod0

end SmallPrimeCert

/-! ### Table 1 Certification (All `35` Pairs for `p ≤ 373`, L206–225) -/

section Table1

/-- Complete list of the `35` pairs `(p, S(p))` printed in Table 1 (`L206–225`). -/
def table1Pairs : List (ℕ × ℕ) :=
  [(5, 2), (13, 5), (17, 4), (29, 12), (37, 6), (41, 9), (53, 23), (61, 11), (73, 27), (89, 34),
   (97, 22), (101, 10), (109, 33), (113, 15), (137, 37), (149, 44), (157, 28), (173, 80),
   (181, 19), (193, 81), (197, 14), (229, 107), (233, 89), (241, 64), (257, 16), (269, 82),
   (277, 60), (281, 53), (293, 138), (313, 25), (317, 114), (337, 148), (349, 136), (353, 42),
   (373, 104)]

/-- Definitional unfolding of `table1Pairs`. -/
theorem table1Pairs_def :
    table1Pairs =
      [(5, 2), (13, 5), (17, 4), (29, 12), (37, 6), (41, 9), (53, 23), (61, 11), (73, 27),
       (89, 34), (97, 22), (101, 10), (109, 33), (113, 15), (137, 37), (149, 44), (157, 28),
       (173, 80), (181, 19), (193, 81), (197, 14), (229, 107), (233, 89), (241, 64), (257, 16),
       (269, 82), (277, 60), (281, 53), (293, 138), (313, 25), (317, 114), (337, 148), (349, 136),
       (353, 42), (373, 104)] := by
  rfl

private def table1Certs : List (ℕ × ℕ × ℕ) :=
  [(5, 2, 1), (13, 5, 2), (17, 4, 1), (29, 12, 5), (37, 6, 1), (41, 9, 2), (53, 23, 10),
   (61, 11, 2), (73, 27, 10), (89, 34, 13), (97, 22, 5), (101, 10, 1), (109, 33, 10),
   (113, 15, 2), (137, 37, 10), (149, 44, 13), (157, 28, 5), (173, 80, 37), (181, 19, 2),
   (193, 81, 34), (197, 14, 1), (229, 107, 50), (233, 89, 34), (241, 64, 17), (257, 16, 1),
   (269, 82, 25), (277, 60, 13), (281, 53, 10), (293, 138, 65), (313, 25, 2), (317, 114, 41),
   (337, 148, 65), (349, 136, 53), (353, 42, 5), (373, 104, 29)]

private lemma table1Certs_spec :
    ∀ c ∈ table1Certs, IsPrimeOneModFour c.1 ∧ stormerFun c.1 = c.2.1 := by
  have hchk :
      table1Certs.all (fun c ↦
        isPrimeBelow11881 c.1 &&
        decide (c.1 < 109 * 109 ∧ c.1 % 4 = 1 ∧ 1 < c.2.1 ∧
          2 * c.2.1 ≤ c.1 - 1 ∧ c.2.1 ^ 2 + 1 = c.1 * c.2.2)) = true := by
    decide
  intro c hc
  have h := (List.all_eq_true.mp hchk) c hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hp_chk, hlt, hmod, hx1, hle, hsq⟩
  have hp14 : IsPrimeOneModFour c.1 :=
    isPrimeOneModFour_iff.mpr ⟨prime_of_isPrimeBelow11881 hlt hp_chk, hmod⟩
  refine ⟨hp14, IsStormerPair.stormerFun_eq ?_⟩
  rw [isStormerPair_iff_half_dvd]
  exact ⟨hp14, hx1, by omega, ⟨c.2.2, hsq⟩⟩

/-- **Table 1 certification**: `table1Pairs` has length `35` and every `(p, x₀) ∈ table1Pairs`
satisfies `IsPrimeOneModFour p` and `stormerFun p = x₀`. -/
theorem table1_certified :
    table1Pairs.length = 35 ∧
      ∀ px ∈ table1Pairs, IsPrimeOneModFour px.1 ∧ stormerFun px.1 = px.2 := by
  have hmap : table1Pairs = table1Certs.map (fun c ↦ (c.1, c.2.1)) := by
    rfl
  refine ⟨by decide, ?_⟩
  intro px hpx
  rw [hmap, List.mem_map] at hpx
  rcases hpx with ⟨c, hc, rfl⟩
  exact table1Certs_spec c hc

/-- **Completeness of Table 1 up to `373`**: every prime `p ≤ 373` with `p ≡ 1 [MOD 4]` appears
in `table1Pairs` with value `stormerFun p`. -/
theorem table1_complete_le_373 {p : ℕ} (hp_le : p ≤ 373) (hp : IsPrimeOneModFour p) :
    (p, stormerFun p) ∈ table1Pairs := by
  have hchk :
      forallPow2 (fun q ↦
        decide (373 < q ∨ q ∈ table1Pairs.map Prod.fst) ||
          !decide (2 ≤ q ∧ q % 4 = 1) ||
          [2, 3, 5, 7, 11, 13, 17, 19].any
            (fun d ↦ decide (d * d ≤ q ∧ q % d = 0))) 0 9 = true := by
    decide
  have hmem := forallPow2_spec _ 9 0 hchk p (Nat.zero_le p) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.any_eq_true] at hmem
  have hp_fst : p ∈ table1Pairs.map Prod.fst := by
    rcases hmem with ((hgt | hmem) | hnot) | ⟨d, hd, hd2, hmod0⟩
    · omega
    · exact hmem
    · exfalso
      exact hnot ⟨hp.prime.two_le, hp.mod_four⟩
    · exfalso
      have hd_prime : d.Prime := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hd_lt : d < p := by
        have := hd_prime.two_le
        nlinarith
      rcases hp.prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod0) with h1 | hEq
      · exact hd_prime.ne_one h1
      · omega
  obtain ⟨px, hpx, rfl⟩ := List.mem_map.mp hp_fst
  have hval := (table1_certified.2 px hpx).2
  simpa [hval] using hpx

/-- `S(41) = 9` (Table 1). -/
theorem stormerFun_41 : stormerFun 41 = 9 := (table1Certs_spec (41, 9, 2) (by decide)).2

/-- `S(53) = 23` (Table 1). -/
theorem stormerFun_53 : stormerFun 53 = 23 := (table1Certs_spec (53, 23, 10) (by decide)).2

/-- `S(61) = 11` (Table 1). -/
theorem stormerFun_61 : stormerFun 61 = 11 := (table1Certs_spec (61, 11, 2) (by decide)).2

/-- `S(73) = 27` (Table 1). -/
theorem stormerFun_73 : stormerFun 73 = 27 := (table1Certs_spec (73, 27, 10) (by decide)).2

/-- `S(89) = 34` (Table 1). -/
theorem stormerFun_89 : stormerFun 89 = 34 := (table1Certs_spec (89, 34, 13) (by decide)).2

/-- `S(97) = 22` (Table 1). -/
theorem stormerFun_97 : stormerFun 97 = 22 := (table1Certs_spec (97, 22, 5) (by decide)).2

/-- `S(101) = 10` (Table 1). -/
theorem stormerFun_101 : stormerFun 101 = 10 := (table1Certs_spec (101, 10, 1) (by decide)).2

/-- `S(109) = 33` (Table 1). -/
theorem stormerFun_109 : stormerFun 109 = 33 := (table1Certs_spec (109, 33, 10) (by decide)).2

/-- `S(137) = 37` (Table 1). -/
theorem stormerFun_137 : stormerFun 137 = 37 := (table1Certs_spec (137, 37, 10) (by decide)).2

/-- `S(149) = 44` (Table 1). -/
theorem stormerFun_149 : stormerFun 149 = 44 := (table1Certs_spec (149, 44, 13) (by decide)).2

/-- `S(173) = 80` (Table 1). -/
theorem stormerFun_173 : stormerFun 173 = 80 := (table1Certs_spec (173, 80, 37) (by decide)).2

/-- `S(181) = 19` (Table 1). -/
theorem stormerFun_181 : stormerFun 181 = 19 := (table1Certs_spec (181, 19, 2) (by decide)).2

/-- `S(193) = 81` (Table 1). -/
theorem stormerFun_193 : stormerFun 193 = 81 := (table1Certs_spec (193, 81, 34) (by decide)).2

/-- `S(197) = 14` (Table 1). -/
theorem stormerFun_197 : stormerFun 197 = 14 := (table1Certs_spec (197, 14, 1) (by decide)).2

/-- `S(229) = 107` (Table 1). -/
theorem stormerFun_229 : stormerFun 229 = 107 := (table1Certs_spec (229, 107, 50) (by decide)).2

/-- `S(241) = 64` (Table 1). -/
theorem stormerFun_241 : stormerFun 241 = 64 := (table1Certs_spec (241, 64, 17) (by decide)).2

/-- `S(257) = 16` (Table 1). -/
theorem stormerFun_257 : stormerFun 257 = 16 := (table1Certs_spec (257, 16, 1) (by decide)).2

/-- `S(269) = 82` (Table 1). -/
theorem stormerFun_269 : stormerFun 269 = 82 := (table1Certs_spec (269, 82, 25) (by decide)).2

/-- `S(277) = 60` (Table 1). -/
theorem stormerFun_277 : stormerFun 277 = 60 := (table1Certs_spec (277, 60, 13) (by decide)).2

/-- `S(281) = 53` (Table 1). -/
theorem stormerFun_281 : stormerFun 281 = 53 := (table1Certs_spec (281, 53, 10) (by decide)).2

/-- `S(293) = 138` (Table 1). -/
theorem stormerFun_293 : stormerFun 293 = 138 := (table1Certs_spec (293, 138, 65) (by decide)).2

/-- `S(313) = 25` (Table 1). -/
theorem stormerFun_313 : stormerFun 313 = 25 := (table1Certs_spec (313, 25, 2) (by decide)).2

/-- `S(317) = 114` (Table 1). -/
theorem stormerFun_317 : stormerFun 317 = 114 := (table1Certs_spec (317, 114, 41) (by decide)).2

/-- `S(337) = 148` (Table 1). -/
theorem stormerFun_337 : stormerFun 337 = 148 := (table1Certs_spec (337, 148, 65) (by decide)).2

/-- `S(349) = 136` (Table 1). -/
theorem stormerFun_349 : stormerFun 349 = 136 := (table1Certs_spec (349, 136, 53) (by decide)).2

/-- `S(373) = 104` (Table 1). -/
theorem stormerFun_373 : stormerFun 373 = 104 := (table1Certs_spec (373, 104, 29) (by decide)).2

end Table1

/-! ### Table 2 Exhaustive Certification (`1..107`, L228–245) and Table 3 (`N = 100`, L367) -/

section Table2AndTable3

private def stormerCerts107 : List (ℕ × ℕ × ℕ) :=
  [(1, 2, 1), (2, 5, 1), (4, 17, 1), (5, 13, 2), (6, 37, 1), (9, 41, 2), (10, 101, 1),
   (11, 61, 2), (12, 29, 5), (14, 197, 1), (15, 113, 2), (16, 257, 1), (19, 181, 2),
   (20, 401, 1), (22, 97, 5), (23, 53, 10), (24, 577, 1), (25, 313, 2), (26, 677, 1),
   (27, 73, 10), (28, 157, 5), (29, 421, 2), (33, 109, 10), (34, 89, 13), (35, 613, 2),
   (36, 1297, 1), (37, 137, 10), (39, 761, 2), (40, 1601, 1), (42, 353, 5), (44, 149, 13),
   (45, 1013, 2), (48, 461, 5), (49, 1201, 2), (51, 1301, 2), (52, 541, 5), (53, 281, 10),
   (54, 2917, 1), (56, 3137, 1), (58, 673, 5), (59, 1741, 2), (60, 277, 13), (61, 1861, 2),
   (62, 769, 5), (63, 397, 10), (64, 241, 17), (65, 2113, 2), (66, 4357, 1), (67, 449, 10),
   (69, 2381, 2), (71, 2521, 2), (74, 5477, 1), (77, 593, 10), (78, 1217, 5), (79, 3121, 2),
   (80, 173, 37), (81, 193, 34), (82, 269, 25), (84, 7057, 1), (85, 3613, 2), (86, 569, 13),
   (87, 757, 10), (88, 1549, 5), (89, 233, 34), (90, 8101, 1), (92, 1693, 5), (94, 8837, 1),
   (95, 4513, 2), (96, 709, 13), (97, 941, 10), (101, 5101, 2), (102, 2081, 5),
   (103, 1061, 10), (104, 373, 29), (106, 661, 17), (107, 229, 50)]

private def nonStormerCerts107 : List (ℕ × List ℕ) :=
  [(3, [2, 5]), (7, [2, 5, 5]), (8, [5, 13]), (13, [2, 5, 17]), (17, [2, 5, 29]),
   (18, [5, 5, 13]), (21, [2, 13, 17]), (30, [17, 53]), (31, [2, 13, 37]), (32, [5, 5, 41]),
   (38, [5, 17, 17]), (41, [2, 29, 29]), (43, [2, 5, 5, 37]), (46, [29, 73]),
   (47, [2, 5, 13, 17]), (50, [41, 61]), (55, [2, 17, 89]), (57, [2, 5, 5, 5, 13]),
   (68, [5, 5, 5, 37]), (70, [13, 13, 29]), (72, [5, 17, 61]), (73, [2, 5, 13, 41]),
   (75, [2, 29, 97]), (76, [53, 109]), (83, [2, 5, 13, 53]), (91, [2, 41, 101]),
   (93, [2, 5, 5, 173]), (98, [5, 17, 113]), (99, [2, 13, 13, 29]), (100, [73, 137]),
   (105, [2, 37, 149])]

private lemma stormerCerts107_spec :
    ∀ c ∈ stormerCerts107, c.1 ∈ Nat.stormerNumbers := by
  have hchk :
      stormerCerts107.all (fun c ↦
        isPrimeBelow11881 c.2.1 &&
        decide (1 ≤ c.1 ∧ c.2.1 < 109 * 109 ∧ c.1 ^ 2 + 1 = c.2.1 * c.2.2 ∧
          2 * c.1 ≤ c.2.1)) = true := by
    decide
  intro c hc
  have h := (List.all_eq_true.mp hchk) c hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hp_chk, h1, hlt, hsq, hle⟩
  exact Nat.mem_stormerNumbers_iff.mpr
    (Nat.isStormerNumber_iff.mpr
      ⟨h1, c.2.1, prime_of_isPrimeBelow11881 hlt hp_chk, ⟨c.2.2, hsq⟩, hle⟩)

private lemma prime_dvd_prod_mem {p : ℕ} (hp : p.Prime) :
    ∀ ps : List ℕ, p ∣ ps.prod → (∀ q ∈ ps, q.Prime) → p ∈ ps := by
  intro ps hdvd hprime
  induction ps with
  | nil =>
    rw [List.prod_nil] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | cons a l ih =>
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpl
    · have ha : a.Prime := hprime a List.mem_cons_self
      rcases (Nat.dvd_prime ha).mp hpa with h1 | rfl
      · exact absurd h1 hp.ne_one
      · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a
        (ih hpl (fun q hq ↦ hprime q (List.mem_cons_of_mem a hq)))

private lemma not_mem_stormerNumbers_of_cert {n : ℕ} {ps : List ℕ}
    (hprod : ps.prod = n ^ 2 + 1) (hprime : ∀ p ∈ ps, p.Prime ∧ p < 2 * n) :
    n ∉ Nat.stormerNumbers := by
  rw [Nat.mem_stormerNumbers_iff, Nat.isStormerNumber_iff]
  rintro ⟨_, p, hp, hdvd, hle⟩
  rw [← hprod] at hdvd
  have hmem := prime_dvd_prod_mem hp ps hdvd (fun q hq ↦ (hprime q hq).1)
  have hlt := (hprime p hmem).2
  omega

private lemma nonStormerCerts107_spec :
    ∀ c ∈ nonStormerCerts107, c.1 ∉ Nat.stormerNumbers := by
  have hchk :
      nonStormerCerts107.all (fun c ↦
        decide (c.2.prod = c.1 ^ 2 + 1) &&
        c.2.all (fun p ↦ isPrimeBelow11881 p && decide (p < 109 * 109 ∧ p < 2 * c.1))) = true := by
    decide
  intro c hc
  have h := (List.all_eq_true.mp hchk) c hc
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine not_mem_stormerNumbers_of_cert h.1 fun p hp ↦ ?_
  have hp_chk := h.2 p hp
  rw [Bool.and_eq_true, decide_eq_true_eq] at hp_chk
  exact ⟨prime_of_isPrimeBelow11881 hp_chk.2.1 hp_chk.1, hp_chk.2.2⟩

/-- All `75` integers listed in `table2List` (Table 2, L229–241) belong to
`Nat.stormerNumbers`. -/
theorem table2_all_mem_stormerNumbers :
    ∀ n ∈ table2List, n ∈ Nat.stormerNumbers := by
  have hsub : table2List ⊆ stormerCerts107.map Prod.fst := by
    rw [table2List_def]
    decide
  intro n hn
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hsub hn)
  exact stormerCerts107_spec c hc

/-- **Exact Table 2 characterization over `Nat.stormerNumbers`**: the set of Størmer numbers in
`1..107` equals `insert 89 table2List.toFinset`. -/
theorem table2_exact_Icc_107_stormerNumbers :
    Set.Icc 1 107 ∩ Nat.stormerNumbers = ((insert 89 table2List.toFinset : Finset ℕ) : Set ℕ) := by
  have hpart :
      forallPow2 (fun n ↦
        decide (n = 0 ∨ 107 < n ∨ n ∈ stormerCerts107.map Prod.fst ∨
          n ∈ nonStormerCerts107.map Prod.fst)) 0 7 = true := by
    decide
  have hdisj :
      (stormerCerts107.map Prod.fst).all (fun n ↦ decide (1 ≤ n ∧ n ≤ 107)) = true := by
    decide
  have ht2 :
      (stormerCerts107.map Prod.fst).all (fun m ↦ decide (m = 89 ∨ m ∈ table2List)) = true := by
    rw [table2List_def]
    decide
  have ht_sub : table2List.all (fun m ↦ decide (m ∈ stormerCerts107.map Prod.fst)) = true := by
    rw [table2List_def]
    decide
  ext n
  simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_insert,
    List.mem_toFinset]
  constructor
  · rintro ⟨⟨hn1, hn107⟩, hns⟩
    have hmem := forallPow2_spec _ 7 0 hpart n (Nat.zero_le n) (by omega)
    rw [decide_eq_true_iff] at hmem
    rcases hmem with rfl | hgt | hs | hns_list
    · omega
    · omega
    · exact decide_eq_true_iff.mp ((List.all_eq_true.mp ht2) n hs)
    · exfalso
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hns_list
      exact nonStormerCerts107_spec c hc hns
  · rintro (rfl | hmem_t2)
    · refine ⟨⟨by decide, by decide⟩, Nat.mem_stormerNumbers_iff.mpr ?_⟩
      rw [← mem_conwayGuyStormerSet_iff_isStormerNumber]
      exact mem_conwayGuyStormerSet_of_mem_stormerSet mem_stormerSet_89
    · have hmem_sc : n ∈ stormerCerts107.map Prod.fst :=
        decide_eq_true_iff.mp ((List.all_eq_true.mp ht_sub) n hmem_t2)
      have hbd := decide_eq_true_iff.mp ((List.all_eq_true.mp hdisj) n hmem_sc)
      exact ⟨hbd, table2_all_mem_stormerNumbers n hmem_t2⟩

/-- **Exact Table 2 characterization over `stormerSet`** (Definition 2.1, excluding `1`):
the set of elements of `stormerSet` in `1..107` equals `(insert 89 table2List.toFinset).erase 1`. -/
theorem table2_exact_Icc_107_stormerSet :
    Set.Icc 1 107 ∩ stormerSet =
      (((insert 89 table2List.toFinset).erase 1 : Finset ℕ) : Set ℕ) := by
  have h107 := table2_exact_Icc_107_stormerNumbers
  rw [stormerSet_eq_stormerNumbers_sdiff_one]
  ext n
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe,
    Finset.mem_erase]
  constructor
  · rintro ⟨hn, hns, hne⟩
    have hmem : n ∈ Set.Icc 1 107 ∩ Nat.stormerNumbers := ⟨hn, hns⟩
    rw [h107, Finset.mem_coe] at hmem
    exact ⟨hne, hmem⟩
  · rintro ⟨hne, hmem⟩
    have hmem' : n ∈ Set.Icc 1 107 ∩ Nat.stormerNumbers := by
      rw [h107, Finset.mem_coe]
      exact hmem
    exact ⟨hmem'.1, hmem'.2, hne⟩

/-- **Exact Table 2 counts**: there are `76` Størmer numbers in `Nat.stormerNumbers ∩ [1, 107]`
and `75` in `stormerSet ∩ [1, 107]`. -/
theorem table2_card_76 :
    (Set.Icc 1 107 ∩ Nat.stormerNumbers).ncard = 76 ∧
      (Set.Icc 1 107 ∩ stormerSet).ncard = 75 := by
  have hsort : isStrictlySorted table2List = true := by
    rw [table2List_def]
    decide
  have hnodup : table2List.Nodup := nodup_of_isStrictlySorted table2List hsort
  have hlen : table2List.length = 75 := by
    rw [table2List_def]
    decide
  have h89 : 89 ∉ table2List := table2_omits_89.2.2
  have h1 : 1 ∈ table2List := by
    rw [table2List_def]
    decide
  have hcard1 : (insert 89 table2List.toFinset).card = 76 := by
    rw [Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using h89),
      List.toFinset_card_of_nodup hnodup, hlen]
  have hcard2 : ((insert 89 table2List.toFinset).erase 1).card = 75 := by
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1)), hcard1]
  rw [table2_exact_Icc_107_stormerNumbers, table2_exact_Icc_107_stormerSet,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨hcard1, hcard2⟩

/-- **Exact Table 3 count for `N = 100`** (`70` in `Nat.stormerNumbers`, `69` in `stormerSet`,
refuting the printed `86`). -/
theorem table3_100_exact :
    (Set.Icc 1 100 ∩ Nat.stormerNumbers).ncard = 70 ∧
      (Set.Icc 1 100 ∩ stormerSet).ncard = 69 := by
  let list100 : List ℕ := table2List.filter (· ≤ 100)
  have hfin100 :
      (Set.Icc 1 100 ∩ Nat.stormerNumbers) =
        ((insert 89 list100.toFinset : Finset ℕ) : Set ℕ) := by
    have heq :
        Set.Icc 1 100 ∩ Nat.stormerNumbers =
          Set.Icc 1 100 ∩ (Set.Icc 1 107 ∩ Nat.stormerNumbers) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨h1.1, by omega⟩, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hbd : list100.all (fun m ↦ decide (1 ≤ m ∧ m ≤ 100)) = true := by
      dsimp only [list100]
      rw [table2List_def]
      decide
    rw [heq, table2_exact_Icc_107_stormerNumbers]
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_insert,
      List.mem_toFinset, list100, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, hn100⟩, rfl | hmem⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hmem, hn100⟩
    · rintro (rfl | ⟨hmem, hn100⟩)
      · exact ⟨⟨by decide, by decide⟩, Or.inl rfl⟩
      · have h1 := decide_eq_true_iff.mp
          ((List.all_eq_true.mp hbd) n (List.mem_filter.mpr ⟨hmem, decide_eq_true hn100⟩))
        exact ⟨h1, Or.inr hmem⟩
  have hsort100 : isStrictlySorted list100 = true := by
    dsimp only [list100]
    rw [table2List_def]
    decide
  have hnodup100 : list100.Nodup := nodup_of_isStrictlySorted list100 hsort100
  have hlen100 : list100.length = 69 := by
    dsimp only [list100]
    rw [table2List_def]
    decide
  have h89_not : 89 ∉ list100 := fun h ↦
    table2_omits_89.2.2 (List.mem_filter.mp h).1
  have h1 : (Set.Icc 1 100 ∩ Nat.stormerNumbers).ncard = 70 := by
    rw [hfin100, Set.ncard_coe_finset,
      Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using h89_not),
      List.toFinset_card_of_nodup hnodup100, hlen100]
  have hdiff := card_Icc_stormerNumbers_eq_card_Icc_stormerSet_add_one (N := 100) (by decide)
  omega

/-- Verification that `86` in Table 3 (`N = 100`, L367) is the exact count of integers
`n ∈ 1..100` satisfying the weaker bound `n ≤ (n ^ 2 + 1).maxPrimeFac`. -/
theorem table3_100_weak_bound_eq_86 :
    (Set.Icc 1 100 ∩ {n : ℕ | 1 ≤ n ∧ n ≤ (n ^ 2 + 1).maxPrimeFac}).ncard = 86 := by
  let weakExtra : List ℕ := [3, 8, 13, 17, 30, 31, 32, 46, 50, 55, 75, 76, 91, 93, 98, 100]
  let stormer100 : List ℕ := 89 :: table2List.filter (· ≤ 100)
  let weak100 : Finset ℕ := (stormer100 ++ weakExtra).toFinset
  have hns_chk :
      nonStormerCerts107.all (fun c ↦
        decide (c.2.prod = c.1 ^ 2 + 1) &&
        c.2.all (fun p ↦ isPrimeBelow11881 p && decide (p < 109 * 109))) = true := by
    decide
  have hpart :
      forallPow2 (fun n ↦
        decide (n = 0 ∨ 100 < n ∨ n ∈ stormerCerts107.map Prod.fst ∨
          n ∈ nonStormerCerts107.map Prod.fst)) 0 7 = true := by
    decide
  have hw_chk :
      weakExtra.all (fun n ↦
        decide (1 ≤ n ∧ n ≤ 100) &&
        nonStormerCerts107.any (fun c ↦
          decide (c.1 = n) && c.2.any (fun p ↦ decide (n ≤ p)))) = true := by
    decide
  have hns_weak :
      nonStormerCerts107.all (fun c ↦
        decide (100 < c.1 ∨ c.1 ∈ weakExtra ∨ c.2.all (fun p ↦ decide (p < c.1)))) = true := by
    decide
  have hs_100 :
      stormer100.all (fun n ↦
        decide (1 ≤ n ∧ n ≤ 100 ∧ n ∈ stormerCerts107.map Prod.fst)) = true := by
    dsimp only [stormer100]
    simp only [table2List_def]
    decide
  have hs_cov :
      (stormerCerts107.map Prod.fst).all (fun n ↦
        decide (100 < n ∨ n ∈ stormer100)) = true := by
    dsimp only [stormer100]
    simp only [table2List_def]
    decide
  have hset :
      Set.Icc 1 100 ∩ {n : ℕ | 1 ≤ n ∧ n ≤ (n ^ 2 + 1).maxPrimeFac} = (weak100 : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Finset.mem_coe,
      List.mem_toFinset, List.mem_append, weak100]
    constructor
    · rintro ⟨⟨hn1, hn100⟩, _, hn_max⟩
      have hmem := forallPow2_spec _ 7 0 hpart n (Nat.zero_le n) (by omega)
      rw [decide_eq_true_iff] at hmem
      rcases hmem with rfl | hgt | hs | hns
      · omega
      · omega
      · left
        have hc := decide_eq_true_iff.mp ((List.all_eq_true.mp hs_cov) n hs)
        rcases hc with h101 | hmem_s
        · omega
        · exact hmem_s
      · right
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hns
        have h1 := decide_eq_true_iff.mp ((List.all_eq_true.mp hns_weak) c hc)
        rcases h1 with hgt | hmem_w | hall
        · omega
        · exact hmem_w
        · exfalso
          have hspec := (List.all_eq_true.mp hns_chk) c hc
          rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hspec
          have hp_max_prime : ((c.1 ^ 2 + 1).maxPrimeFac).Prime :=
            Nat.prime_maxPrimeFac_of_one_lt (by nlinarith)
          have hdvd : (c.1 ^ 2 + 1).maxPrimeFac ∣ c.2.prod := by
            rw [hspec.1]
            exact Nat.maxPrimeFac_dvd
          have hmem_p := prime_dvd_prod_mem hp_max_prime c.2 hdvd fun q hq ↦ by
            have hq_chk := hspec.2 q hq
            rw [Bool.and_eq_true, decide_eq_true_eq] at hq_chk
            exact prime_of_isPrimeBelow11881 hq_chk.2 hq_chk.1
          have hlt := decide_eq_true_iff.mp ((List.all_eq_true.mp hall) _ hmem_p)
          omega
    · rintro (hs | hw)
      · have hbd := decide_eq_true_iff.mp ((List.all_eq_true.mp hs_100) n hs)
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hbd.2.2
        have hst := stormerCerts107_spec c hc
        rw [Nat.mem_stormerNumbers_iff, Nat.isStormerNumber_iff_two_mul_le_maxPrimeFac] at hst
        exact ⟨⟨hbd.1, hbd.2.1⟩, hbd.1, by omega⟩
      · have h1 := (List.all_eq_true.mp hw_chk) n hw
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
        rcases h1 with ⟨⟨hn1, hn100⟩, c, hc, rfl, p, hp_mem, hnp⟩
        have hspec := (List.all_eq_true.mp hns_chk) c hc
        rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hspec
        have hp_chk := hspec.2 p hp_mem
        rw [Bool.and_eq_true, decide_eq_true_eq] at hp_chk
        have hp_prime : p.Prime := prime_of_isPrimeBelow11881 hp_chk.2 hp_chk.1
        have hp_dvd : p ∣ c.1 ^ 2 + 1 := by
          rw [← hspec.1]
          exact List.dvd_prod hp_mem
        exact ⟨⟨hn1, hn100⟩, hn1,
          hnp.trans (Nat.le_maxPrimeFac (Nat.succ_ne_zero _) hp_prime hp_dvd)⟩
  have hsort_f : isStrictlySorted (table2List.filter (· ≤ 100)) = true := by
    rw [table2List_def]
    decide
  have hnodup_s : stormer100.Nodup := by
    dsimp only [stormer100]
    exact List.nodup_cons.mpr ⟨fun h ↦ table2_omits_89.2.2 (List.mem_filter.mp h).1,
      nodup_of_isStrictlySorted _ hsort_f⟩
  have hnodup_w : weakExtra.Nodup :=
    nodup_of_isStrictlySorted weakExtra (by dsimp only [weakExtra]; decide)
  have hdisj : List.Disjoint stormer100 weakExtra := by
    intro x hxs hxw
    have hchk_d : stormer100.all (fun m ↦ decide (m ∉ weakExtra)) = true := by
      dsimp only [stormer100, weakExtra]
      simp only [table2List_def]
      decide
    exact (decide_eq_true_iff.mp ((List.all_eq_true.mp hchk_d) x hxs)) hxw
  have hnodup_all : (stormer100 ++ weakExtra).Nodup :=
    List.Nodup.append hnodup_s hnodup_w hdisj
  have hlen_all : (stormer100 ++ weakExtra).length = 86 := by
    dsimp only [stormer100, weakExtra]
    rw [table2List_def]
    decide
  rw [hset, Set.ncard_coe_finset]
  dsimp only [weak100]
  rw [List.toFinset_card_of_nodup hnodup_all, hlen_all]

end Table2AndTable3

end

end Papers.arxiv_2511_03030
