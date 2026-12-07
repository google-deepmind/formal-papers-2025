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
public import Mathlib.Data.Int.ModEq
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2506_18103.Defs

/-!
# Linear Recurrences and Ultimate Periodicity for $S(x, 0, z)$ ($z \ge 2$)

Formalizes Section 4 (`sec:recurrence`, Theorem 4.1 `thm:recurrence`) of Benoit Cloitre,
*A study of a family of self-referential sequences* (`arXiv:2506.18103v2`), establishing:
1. Modular invariance $a(j) \equiv x \pmod z$ for all $j \ge 1$,
2. Ultimate hit characterization $k \in \mathcal{A}_{k-1} \iff k \equiv x \pmod z$,
3. Ultimate periodicity of increments $\Delta a(k)$ with period $z$,
4. The linear recurrence $a(k) - a(k-1) - a(k-z) + a(k-z-1) = 0$ for sufficiently large $k$,
5. The asymptotic slope $\lim_{k \to \infty} a(k) / k = z - 1$.
-/

public section

namespace Papers.arxiv_2506_18103

open Filter Topology

/-- **Property 1 (Modular invariance)**: For $S(x, 0, z)$ with any $x, z \in \mathbb{Z}$,
every term $a(j)$ ($j \ge 1$) satisfies $a(j) \equiv x \pmod z$. -/
theorem cloitreSeq_zero_hit_modEq (x z : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    cloitreSeq x 0 z j ≡ x [ZMOD z] := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [cloitreSeq_one]
  | succ m hm ih =>
    have hk : 2 ≤ m + 1 := by omega
    rw [cloitreSeq_succ_of_two_le x 0 z hk, Nat.add_sub_cancel]
    split_ifs
    · simpa using ih
    · have hmod : cloitreSeq x 0 z m + z ≡ cloitreSeq x 0 z m + 0 [ZMOD z] :=
        Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
      rw [add_zero] at hmod
      exact hmod.trans ih

/-- For $z \ge 0$, the sequence $S(x, 0, z)$ is monotone non-decreasing on $\{n \mid 1 \le n\}$. -/
theorem cloitreSeq_zero_hit_monoOn {x z : ℤ} (hz : 0 ≤ z) :
    MonotoneOn (cloitreSeq x 0 z) (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  induction b, hb using Nat.le_induction with
  | base =>
    have : a = 1 := by omega
    subst this; exact le_rfl
  | succ m hm ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hk : 2 ≤ m + 1 := by omega
      have hstep : cloitreSeq x 0 z m ≤ cloitreSeq x 0 z (m + 1) := by
        rw [cloitreSeq_succ_of_two_le x 0 z hk, Nat.add_sub_cancel]
        split_ifs <;> linarith
      exact le_trans (ih (by omega)) hstep

/-- Each step of $S(x, 0, z)$ ($z \ge 0$) increases by at most $z$. -/
theorem cloitreSeq_zero_hit_step_le {x z : ℤ} (hz : 0 ≤ z) {k : ℕ} (hk : 2 ≤ k) :
    cloitreSeq x 0 z k - cloitreSeq x 0 z (k - 1) ≤ z := by
  rw [cloitreSeq_succ_of_two_le x 0 z hk]
  split_ifs <;> linarith

/-- When $z \ge 2$, the sequence $S(x, 0, z)$ is unbounded above. -/
theorem cloitreSeq_zero_hit_unbounded (x : ℤ) {z : ℤ} (hz : 2 ≤ z) (B : ℤ) :
    ∃ n : ℕ, 1 ≤ n ∧ B < cloitreSeq x 0 z n := by
  by_contra! hbound
  let M : ℕ := max 2 (max B.toNat x.toNat + 2)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMB : B < (M : ℤ) := by
    have : B.toNat + 2 ≤ M := le_trans (by omega) (le_max_right _ _)
    omega
  have hmiss : ∀ t : ℕ,
      cloitreSeq x 0 z (M + t) = cloitreSeq x 0 z M + z * (t : ℤ) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have hk : 2 ≤ M + t + 1 := by omega
      rw [← Nat.add_assoc, cloitreSeq_succ_of_two_le x 0 z hk, Nat.add_sub_cancel]
      have hnotmem : ((M + t + 1 : ℕ) : ℤ) ∉ prefixSet (cloitreSeq x 0 z) (M + t) := by
        rw [mem_prefixSet]
        rintro ⟨j, hj, hval⟩
        rw [Finset.mem_Icc] at hj
        have hle := hbound j hj.1
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotmem), iht]
      push_cast
      ring
  have h1 := hmiss ((B - cloitreSeq x 0 z M).toNat + 1)
  have hrew : M + ((B - cloitreSeq x 0 z M).toNat + 1) =
      M + (B - cloitreSeq x 0 z M).toNat + 1 := by omega
  rw [hrew] at h1
  have hbig : B < cloitreSeq x 0 z (M + (B - cloitreSeq x 0 z M).toNat + 1) := by
    rw [h1]
    have hself : B - cloitreSeq x 0 z M ≤ ((B - cloitreSeq x 0 z M).toNat : ℤ) :=
      Int.self_le_toNat _
    have hnonneg : (0 : ℤ) ≤ ((B - cloitreSeq x 0 z M).toNat : ℤ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  exact not_lt_of_ge (hbound _ (by omega)) hbig

/-- When $z \ge 2$, every integer $x + z \cdot q$ ($q \in \mathbb{N}$) occurs as a value
of $S(x, 0, z)$ at some index $m \ge 1$. -/
theorem exists_cloitreSeq_zero_hit_eq_add_mul (x : ℤ) {z : ℤ} (hz : 2 ≤ z) (q : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ cloitreSeq x 0 z m = x + z * (q : ℤ) := by
  induction q with
  | zero =>
    exact ⟨1, le_rfl, by simp⟩
  | succ q ih =>
    obtain ⟨m, hm1, hmeq⟩ := ih
    obtain ⟨N, hN1, hNgt⟩ := cloitreSeq_zero_hit_unbounded x hz (x + z * ((q + 1 : ℕ) : ℤ))
    have hmN : m < N := by
      by_contra! hNm
      have hle := cloitreSeq_zero_hit_monoOn (x := x) (by omega : 0 ≤ z) hN1 hm1 hNm
      push_cast at hNgt
      nlinarith
    have hex : ∃ r : ℕ, m < r ∧ x + z * ((q + 1 : ℕ) : ℤ) ≤ cloitreSeq x 0 z r :=
      ⟨N, hmN, le_of_lt hNgt⟩
    classical
    let r := Nat.find hex
    have hr_spec : m < r ∧ x + z * ((q + 1 : ℕ) : ℤ) ≤ cloitreSeq x 0 z r := Nat.find_spec hex
    have hr_min : ∀ s < r, ¬ (m < s ∧ x + z * ((q + 1 : ℕ) : ℤ) ≤ cloitreSeq x 0 z s) :=
      fun s hs ↦ Nat.find_min hex hs
    have hmr : m < r := hr_spec.1
    have hrm1_ge : m ≤ r - 1 := Nat.le_sub_one_of_lt hmr
    have hrm1_lt : cloitreSeq x 0 z (r - 1) < x + z * ((q + 1 : ℕ) : ℤ) := by
      rcases eq_or_lt_of_le hrm1_ge with h_eq | h_lt
      · rw [← h_eq, hmeq]
        push_cast
        linarith
      · by_contra! hge
        have hr_sub_lt : r - 1 < r :=
          Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hmr) zero_lt_one
        exact hr_min (r - 1) hr_sub_lt ⟨h_lt, hge⟩
    have hrm1_ge_val : x + z * (q : ℤ) ≤ cloitreSeq x 0 z (r - 1) := by
      rw [← hmeq]
      exact cloitreSeq_zero_hit_monoOn (x := x) (by omega : 0 ≤ z)
        (by simp; omega) (by simp; omega) hrm1_ge
    have hstep : cloitreSeq x 0 z r = cloitreSeq x 0 z (r - 1) + z := by
      have hr2 : 2 ≤ r := by omega
      have hr_le := hr_spec.2
      rw [cloitreSeq_succ_of_two_le x 0 z hr2] at hr_le ⊢
      split_ifs at hr_le ⊢ with hhit
      · linarith
      · rfl
    have hmod_rm1 : cloitreSeq x 0 z (r - 1) ≡ x [ZMOD z] :=
      cloitreSeq_zero_hit_modEq x z (by omega)
    have hdvd : z ∣ cloitreSeq x 0 z (r - 1) - (x + z * (q : ℤ)) := by
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod_rm1.symm
      exact ⟨c - q, by linarith⟩
    have heq_rm1 : cloitreSeq x 0 z (r - 1) = x + z * (q : ℤ) := by
      obtain ⟨c, hc⟩ := hdvd
      have hc0 : c = 0 := by
        by_contra hne
        rcases lt_trichotomy c 0 with hlt | rfl | hgt
        · nlinarith
        · exact hne rfl
        · push_cast at hrm1_lt
          nlinarith
      rw [hc0, mul_zero] at hc
      omega
    refine ⟨r, by omega, ?_⟩
    rw [hstep, heq_rm1]
    push_cast
    ring

section PrivateHelpers

private theorem card_filter_not_modEq_block (x : ℤ) (zn : ℕ) (hzn : 2 ≤ zn) (base : ℕ) :
    ((Finset.Icc (base + 1) (base + zn)).filter
      (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)]))).card = zn - 1 := by
  let S := Finset.Icc (base + 1) (base + zn)
  let Shits := S.filter (fun i : ℕ ↦ (i : ℤ) ≡ x [ZMOD (zn : ℤ)])
  have hcard_S : S.card = zn := by dsimp [S]; rw [Nat.card_Icc]; omega
  have hcard_hits : Shits.card = 1 := by
    rw [Finset.card_eq_one]
    let r₀ : ℕ := ((x - ((base : ℤ) + 1)) % (zn : ℤ)).toNat
    have hr₀_lt : r₀ < zn := by
      have hmod_nonneg : 0 ≤ (x - ((base : ℤ) + 1)) % (zn : ℤ) :=
        Int.emod_nonneg _ (by omega)
      have hmod_lt : (x - ((base : ℤ) + 1)) % (zn : ℤ) < (zn : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
      omega
    refine ⟨base + 1 + r₀, ?_⟩
    ext u
    simp only [Shits, S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hu1, hu2⟩, humod⟩
      have hr₀_int : (r₀ : ℤ) = (x - ((base : ℤ) + 1)) % (zn : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hdvd : (zn : ℤ) ∣ (u : ℤ) - ((base + 1 + r₀ : ℕ) : ℤ) := by
        have hd1 : (zn : ℤ) ∣ (u : ℤ) - x := Int.modEq_iff_dvd.mp humod.symm
        have hd2 : (zn : ℤ) ∣ ((base + 1 + r₀ : ℕ) : ℤ) - x := by
          push_cast; rw [hr₀_int]
          have hdiv := Int.emod_add_mul_ediv (x - ((base : ℤ) + 1)) (zn : ℤ)
          exact ⟨-((x - ((base : ℤ) + 1)) / (zn : ℤ)), by linarith⟩
        have hd3 := dvd_sub hd1 hd2
        convert hd3 using 1; ring
      rcases lt_trichotomy (u : ℤ) ((base + 1 + r₀ : ℕ) : ℤ) with hlt | heq | hgt
      · have hle := Int.le_of_dvd (by omega) (dvd_neg.mpr hdvd)
        push_cast at hlt hle; omega
      · omega
      · have hle := Int.le_of_dvd (by omega) hdvd
        push_cast at hgt hle; omega
    · rintro rfl
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Int.modEq_iff_dvd]
      have hr₀_int : (r₀ : ℤ) = (x - ((base : ℤ) + 1)) % (zn : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hdiv := Int.emod_add_mul_ediv (x - ((base : ℤ) + 1)) (zn : ℤ)
      push_cast; rw [hr₀_int]
      exact ⟨(x - ((base : ℤ) + 1)) / (zn : ℤ), by linarith⟩
  have htot := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun i : ℕ ↦ (i : ℤ) ≡ x [ZMOD (zn : ℤ)])
  have htot' : Shits.card +
      ((Finset.Icc (base + 1) (base + zn)).filter
        (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)]))).card = S.card := htot
  omega

private theorem exists_index_lt_cloitreSeq_zero_hit (x : ℤ) (zn : ℕ) (hzn : 2 ≤ zn) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ (j₀ : ℤ) < cloitreSeq x 0 zn j₀ := by
  by_contra! hall
  have hmiss_all : ∀ t : ℕ, cloitreSeq x 0 zn (1 + t) = x + (zn : ℤ) * (t : ℤ) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have hk : 2 ≤ 1 + (t + 1) := by omega
      rw [cloitreSeq_succ_of_two_le x 0 zn hk]
      have hsub : 1 + (t + 1) - 1 = 1 + t := by omega
      rw [hsub]
      have hnotmem : ((1 + (t + 1) : ℕ) : ℤ) ∉ prefixSet (cloitreSeq x 0 zn) (1 + t) := by
        rw [mem_prefixSet]
        rintro ⟨j, hj, hval⟩
        rw [Finset.mem_Icc] at hj
        have hmono := cloitreSeq_zero_hit_monoOn (x := x) (by omega : (0 : ℤ) ≤ (zn : ℤ))
        have h1 : cloitreSeq x 0 zn j ≤ cloitreSeq x 0 zn (1 + t) :=
          hmono (by simp; omega) (by simp) hj.2
        have h2 := hall (1 + t) (by omega)
        push_cast at hval h2
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotmem), iht]
      push_cast
      ring
  let t₀ : ℕ := (2 - x).toNat + 2
  have h1 := hmiss_all t₀
  have h2 := hall (1 + t₀) (by omega)
  rw [h1] at h2
  have hself : 2 - x ≤ ((2 - x).toNat : ℤ) := Int.self_le_toNat _
  have hnonneg : (0 : ℤ) ≤ ((2 - x).toNat : ℤ) := Nat.cast_nonneg _
  have hzn2 : (2 : ℤ) ≤ (zn : ℤ) := by exact_mod_cast hzn
  have ht₀ : (t₀ : ℤ) = ((2 - x).toNat : ℤ) + 2 := rfl
  push_cast at h2
  nlinarith

end PrivateHelpers

/-- **Property 2 (Ultimate membership characterization)**: For $S(x, 0, z)$ with $z \ge 2$,
for all sufficiently large $k$, $k \in \mathcal{A}_{k-1} \iff k \equiv x \pmod z$. -/
theorem cloitreSeq_zero_hit_eventually_mem_iff (x : ℤ) {z : ℤ} (hz : 2 ≤ z) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ((k : ℤ) ∈ prefixSet (cloitreSeq x 0 z) (k - 1) ↔ (k : ℤ) ≡ x [ZMOD z]) := by
  obtain ⟨zn, rfl⟩ : ∃ zn : ℕ, (zn : ℤ) = z := ⟨z.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hzn2 : 2 ≤ zn := by omega
  obtain ⟨j₀, hj₀1, hj₀_gt⟩ := exists_index_lt_cloitreSeq_zero_hit x zn hzn2
  let K : ℕ := max (j₀ + 2) (x.toNat + 2)
  refine ⟨K, by omega, fun k hk ↦ ?_⟩
  constructor
  · intro hmem
    rw [mem_prefixSet] at hmem
    obtain ⟨j, hj, hval⟩ := hmem
    rw [Finset.mem_Icc] at hj
    exact hval ▸ cloitreSeq_zero_hit_modEq x zn hj.1
  · intro hmod
    have hkx : x ≤ (k : ℤ) := by
      have : x.toNat + 2 ≤ K := le_max_right _ _
      omega
    obtain ⟨q_int, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hq_nonneg : 0 ≤ q_int := by nlinarith
    obtain ⟨m₀, hm₀1, hm₀eq⟩ := exists_cloitreSeq_zero_hit_eq_add_mul x hz q_int.toNat
    have hqnat : (q_int.toNat : ℤ) = q_int := Int.toNat_of_nonneg hq_nonneg
    have hex_m : ∃ m : ℕ, 1 ≤ m ∧ cloitreSeq x 0 zn m = (k : ℤ) :=
      ⟨m₀, hm₀1, by rw [hm₀eq, hqnat]; linarith⟩
    classical
    let m := Nat.find hex_m
    have hm_spec : 1 ≤ m ∧ cloitreSeq x 0 zn m = (k : ℤ) := Nat.find_spec hex_m
    have hm_min : ∀ j < m, ¬ (1 ≤ j ∧ cloitreSeq x 0 zn j = (k : ℤ)) :=
      fun j hj ↦ Nat.find_min hex_m hj
    have hk_ge_j₀ : j₀ + 2 ≤ k := le_trans (le_max_left _ _) hk
    have hmk : m < k := by
      by_contra! hkm
      have hmono := cloitreSeq_zero_hit_monoOn (x := x) (by omega : (0 : ℤ) ≤ (zn : ℤ))
      have hnotmem_k : (k : ℤ) ∉ prefixSet (cloitreSeq x 0 zn) (k - 1) := by
        rw [mem_prefixSet]
        rintro ⟨j, hj, hval⟩
        rw [Finset.mem_Icc] at hj
        exact hm_min j (by omega) ⟨hj.1, hval⟩
      let S := Finset.Icc (j₀ + 1) k
      let misses := S.filter (fun i : ℕ ↦ (i : ℤ) ∉ prefixSet (cloitreSeq x 0 zn) (i - 1))
      have hsub_misses : insert k (S.filter (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)]))) ⊆
          misses := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_filter, S, misses, Finset.mem_Icc] at hu ⊢
        rcases hu with rfl | ⟨⟨hu1, hu2⟩, hunmod⟩
        · exact ⟨⟨by omega, le_rfl⟩, hnotmem_k⟩
        · refine ⟨⟨hu1, hu2⟩, fun hmem ↦ ?_⟩
          rw [mem_prefixSet] at hmem
          obtain ⟨j, hj, hval⟩ := hmem
          rw [Finset.mem_Icc] at hj
          exact hunmod (hval ▸ cloitreSeq_zero_hit_modEq x zn hj.1)
      have hk_not_in_filter : k ∉ S.filter (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)])) := by
        simp [hmod]
      let bmax := (k - j₀) / zn
      have hblocks : ∀ b ≤ bmax, b * (zn - 1) ≤
          ((Finset.Icc (k - b * zn + 1) k).filter
            (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)]))).card := by
        intro b hb
        induction b with
        | zero => simp
        | succ b ihb =>
          have hb_mul : (b + 1) * zn ≤ k - j₀ :=
            le_trans (Nat.mul_le_mul_right zn hb) (Nat.div_mul_le_self (k - j₀) zn)
          have hb_le : b * zn ≤ (b + 1) * zn := Nat.mul_le_mul_right zn (by omega)
          let base := k - (b + 1) * zn
          have hblock_eq : k - b * zn = base + zn := by
            have hmul : (b + 1) * zn = b * zn + zn := by ring
            dsimp [base]; omega
          have hunion : Finset.Icc (base + 1) k =
              Finset.Icc (base + 1) (base + zn) ∪ Finset.Icc (k - b * zn + 1) k := by
            ext u
            simp only [Finset.mem_Icc, Finset.mem_union]
            omega
          have hdisj : Disjoint
              ((Finset.Icc (base + 1) (base + zn)).filter
                (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)])))
              ((Finset.Icc (k - b * zn + 1) k).filter
                (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)]))) := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            simp only [Finset.mem_filter, Finset.mem_Icc] at hu1 hu2
            omega
          have hfilter_union :
              (Finset.Icc (base + 1) k).filter (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)])) =
              (Finset.Icc (base + 1) (base + zn)).filter
                (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)])) ∪
              (Finset.Icc (k - b * zn + 1) k).filter
                (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)])) := by
            rw [hunion, Finset.filter_union]
          change (b + 1) * (zn - 1) ≤
            ((Finset.Icc (base + 1) k).filter (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)]))).card
          rw [hfilter_union, Finset.card_union_of_disjoint hdisj,
            card_filter_not_modEq_block x zn hzn2 base]
          have ih_val := ihb (by omega)
          have hmul_step : (b + 1) * (zn - 1) = (zn - 1) + b * (zn - 1) := by ring
          omega
      have hbmax_sub : Finset.Icc (k - bmax * zn + 1) k ⊆ S := by
        intro u hu
        simp only [Finset.mem_Icc, S] at hu ⊢
        have : bmax * zn ≤ k - j₀ := Nat.div_mul_le_self (k - j₀) zn
        omega
      have hmisses_ge : bmax + 1 ≤ misses.card := by
        have h1 := Finset.card_le_card hsub_misses
        rw [Finset.card_insert_of_notMem hk_not_in_filter] at h1
        have h2 := Finset.card_le_card (Finset.filter_subset_filter
          (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)])) hbmax_sub)
        have h3 := hblocks bmax le_rfl
        have h4 : bmax ≤ bmax * (zn - 1) := Nat.le_mul_of_pos_right bmax (by omega)
        omega
      -- Telescoping from j₀ to k: a(k) ≥ a(j₀) + zn * misses.card
      have htel : cloitreSeq x 0 zn j₀ + (zn : ℤ) * (misses.card : ℤ) ≤ cloitreSeq x 0 zn k := by
        have hgen : ∀ r : ℕ, j₀ ≤ r →
            cloitreSeq x 0 zn j₀ + (zn : ℤ) * (((Finset.Icc (j₀ + 1) r).filter
              (fun i : ℕ ↦ (i : ℤ) ∉ prefixSet (cloitreSeq x 0 zn) (i - 1))).card : ℤ) ≤
              cloitreSeq x 0 zn r := by
          intro r hr
          induction r, hr using Nat.le_induction with
          | base =>
            have hempty : Finset.Icc (j₀ + 1) j₀ = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hempty]
            simp
          | succ r hr ihr =>
            have hIcc : Finset.Icc (j₀ + 1) (r + 1) = insert (r + 1) (Finset.Icc (j₀ + 1) r) := by
              ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hstep := cloitreSeq_succ_of_two_le x 0 zn (k := r + 1) (by omega)
            rw [Nat.add_sub_cancel] at hstep
            simp only [hIcc, Finset.filter_insert, Nat.add_sub_cancel]
            by_cases hnot : ((r + 1 : ℕ) : ℤ) ∉ prefixSet (cloitreSeq x 0 zn) r
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnot h)]
              rw [Finset.card_insert_of_notMem (by simp)]
              rw [hstep, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
              push_cast
              linarith
            · have hmem_r : ((r + 1 : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x 0 zn) r := by
                by_contra h; exact hnot h
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
              rw [hstep, ite_eq_left_iff.mpr (fun h ↦ absurd hmem_r h)]
              linarith
        exact hgen k (by omega)
      have hak_le_k : cloitreSeq x 0 zn k ≤ (k : ℤ) := by
        have := hmono (by simp; omega) (by simp; omega) hkm
        linarith
      have hdiv_gt : k - j₀ < zn * (bmax + 1) := Nat.lt_mul_div_succ (k - j₀) (by omega)
      have hmisses_int : ((bmax + 1 : ℕ) : ℤ) ≤ (misses.card : ℤ) := Nat.cast_le.mpr hmisses_ge
      have hdiv_int : ((k - j₀ : ℕ) : ℤ) < (zn : ℤ) * ((bmax + 1 : ℕ) : ℤ) := by
        exact_mod_cast hdiv_gt
      have hsub_cast : ((k - j₀ : ℕ) : ℤ) = (k : ℤ) - (j₀ : ℤ) := by omega
      have hzn_pos : (0 : ℤ) < (zn : ℤ) := by omega
      nlinarith
    rw [mem_prefixSet]
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm_spec.1, by omega⟩, hm_spec.2⟩

/-- **Property 3 (Periodic increments)**: For $S(x, 0, z)$ with $x \in \mathbb{Z}$ and $z \ge 2$,
for all sufficiently large $k$, $\Delta a(k) = a(k) - a(k - 1)$ equals `0` when $k \equiv x \pmod z$
and `z` otherwise. -/
theorem cloitreSeq_zero_hit_eventually_sub_pred (x : ℤ) {z : ℤ} (hz : 2 ≤ z) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      cloitreSeq x 0 z k - cloitreSeq x 0 z (k - 1) =
        if (k : ℤ) ≡ x [ZMOD z] then 0 else z := by
  classical
  obtain ⟨K, hK2, hiff⟩ := cloitreSeq_zero_hit_eventually_mem_iff x hz
  refine ⟨K, hK2, fun k hk ↦ ?_⟩
  rw [cloitreSeq_succ_of_two_le x 0 z (by omega)]
  have hcond := hiff k hk
  by_cases hmod : (k : ℤ) ≡ x [ZMOD z]
  · have hmem := hcond.mpr hmod
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
    ring
  · have hnot : ¬ ((k : ℤ) ∈ prefixSet (cloitreSeq x 0 z) (k - 1)) := fun h ↦ hmod (hcond.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), ite_eq_right_iff.mpr (fun h ↦ absurd h hmod)]
    ring

/-- **Property 3 & Property 4 (Ultimate periodicity and linear recurrence)**:
For $S(x, 0, z)$ with $x \in \mathbb{Z}$ and $z \ge 2$, for all sufficiently large $k$,
$a(k) - a(k-1) - a(k-z) + a(k-z-1) = 0$. -/
theorem cloitreSeq_zero_hit_linear_recurrence (x : ℤ) {z : ℤ} (hz : 2 ≤ z) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      cloitreSeq x 0 z k - cloitreSeq x 0 z (k - 1) -
        cloitreSeq x 0 z (k - z.toNat) + cloitreSeq x 0 z (k - z.toNat - 1) = 0 := by
  obtain ⟨zn, rfl⟩ : ∃ zn : ℕ, (zn : ℤ) = z := ⟨z.toNat, Int.toNat_of_nonneg (by omega)⟩
  rw [Int.toNat_natCast]
  have hzn2 : 2 ≤ zn := by omega
  obtain ⟨K₀, _, hiff⟩ := cloitreSeq_zero_hit_eventually_mem_iff x hz
  refine ⟨K₀ + zn + 2, fun k hk ↦ ?_⟩
  have hk1 : 2 ≤ k := by omega
  have hk2 : 2 ≤ k - zn := by omega
  have hstep1 := cloitreSeq_succ_of_two_le x 0 zn hk1
  have hstep2 := cloitreSeq_succ_of_two_le x 0 zn hk2
  have h1 : ((k : ℤ) ∈ prefixSet (cloitreSeq x 0 zn) (k - 1)) ↔ (k : ℤ) ≡ x [ZMOD (zn : ℤ)] :=
    hiff k (by omega)
  have h2 : (((k - zn : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x 0 zn) (k - zn - 1)) ↔
      ((k - zn : ℕ) : ℤ) ≡ x [ZMOD (zn : ℤ)] :=
    hiff (k - zn) (by omega)
  have hmod_shift : ((k - zn : ℕ) : ℤ) ≡ (k : ℤ) [ZMOD (zn : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hsub : (k : ℤ) - ((k - zn : ℕ) : ℤ) = (zn : ℤ) := by omega
    rw [hsub]
  have hmod_iff : ((k : ℤ) ≡ x [ZMOD (zn : ℤ)]) ↔ (((k - zn : ℕ) : ℤ) ≡ x [ZMOD (zn : ℤ)]) :=
    ⟨fun h ↦ hmod_shift.trans h, fun h ↦ hmod_shift.symm.trans h⟩
  have hcond : ((k : ℤ) ∈ prefixSet (cloitreSeq x 0 zn) (k - 1)) ↔
      (((k - zn : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x 0 zn) (k - zn - 1)) :=
    h1.trans (hmod_iff.trans h2.symm)
  rw [hstep1, hstep2]
  by_cases hh1 : (k : ℤ) ∈ prefixSet (cloitreSeq x 0 zn) (k - 1)
  · have hh2 := hcond.mp hh1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hh1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hh2 h)]
    ring
  · have hh2 : ¬ (((k - zn : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x 0 zn) (k - zn - 1)) :=
      fun h ↦ hh1 (hcond.mpr h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hh1), ite_eq_right_iff.mpr (fun h ↦ absurd h hh2)]
    ring

/-- **Property 5 (Theorem 4.1 asymptotic slope)**: For $S(x, 0, z)$ with $x \in \mathbb{Z}$
and $z \ge 2$, $\lim_{k \to \infty} \frac{a(k)}{k} = z - 1$. -/
theorem tendsto_cloitreSeq_zero_hit_div (x : ℤ) {z : ℤ} (hz : 2 ≤ z) :
    Tendsto (fun k : ℕ ↦ (cloitreSeq x 0 z k : ℝ) / (k : ℝ)) atTop (nhds ((z : ℝ) - 1)) := by
  obtain ⟨zn, rfl⟩ : ∃ zn : ℕ, (zn : ℤ) = z := ⟨z.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hzn2 : 2 ≤ zn := by omega
  obtain ⟨K₀, _, hiff⟩ := cloitreSeq_zero_hit_eventually_mem_iff x hz
  have hperiod : ∀ t : ℕ,
      cloitreSeq x 0 zn (K₀ + zn * (t + 1)) - cloitreSeq x 0 zn (K₀ + zn * t) =
        ((zn : ℤ) - 1) * (zn : ℤ) := by
    intro t
    let base := K₀ + zn * t
    have hsum : cloitreSeq x 0 zn (base + zn) - cloitreSeq x 0 zn base =
        ∑ i ∈ Finset.Icc (base + 1) (base + zn),
          (if (i : ℤ) ≡ x [ZMOD (zn : ℤ)] then (0 : ℤ) else (zn : ℤ)) := by
      have hgen : ∀ m : ℕ,
          cloitreSeq x 0 zn (base + m) - cloitreSeq x 0 zn base =
            ∑ i ∈ Finset.Icc (base + 1) (base + m),
              (if (i : ℤ) ≡ x [ZMOD (zn : ℤ)] then (0 : ℤ) else (zn : ℤ)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have hIcc : Finset.Icc (base + 1) (base + (m + 1)) =
              insert (base + m + 1) (Finset.Icc (base + 1) (base + m)) := by
            ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hstep := cloitreSeq_succ_of_two_le x 0 zn (k := base + m + 1) (by omega)
          rw [Nat.add_sub_cancel] at hstep
          have hcond := hiff (base + m + 1) (by omega)
          have hite : (if ((base + m + 1 : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x 0 zn) (base + m)
              then (0 : ℤ) else (zn : ℤ)) =
              if ((base + m + 1 : ℕ) : ℤ) ≡ x [ZMOD (zn : ℤ)] then 0 else (zn : ℤ) := by
            by_cases hh1 : ((base + m + 1 : ℕ) : ℤ) ∈ prefixSet (cloitreSeq x 0 zn) (base + m)
            · have hh2 := hcond.mp hh1
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hh1 h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hh2 h)]
            · have hh2 : ¬ (((base + m + 1 : ℕ) : ℤ) ≡ x [ZMOD (zn : ℤ)]) :=
                fun h ↦ hh1 (hcond.mpr h)
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hh1),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hh2)]
          have hassoc : base + (m + 1) = base + m + 1 := by ring
          rw [hassoc, hstep, hite]
          linarith
      exact hgen zn
    have hrew : K₀ + zn * (t + 1) = base + zn := by dsimp [base]; ring
    rw [hrew, hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    let S := Finset.Icc (base + 1) (base + zn)
    have hcard_S : S.card = zn := by dsimp [S]; rw [Nat.card_Icc]; omega
    have hnot_card : (S.filter (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)]))).card = zn - 1 :=
      card_filter_not_modEq_block x zn hzn2 base
    change (S.filter (fun i : ℕ ↦ ¬ ((i : ℤ) ≡ x [ZMOD (zn : ℤ)]))).card • (zn : ℤ) = _
    rw [nsmul_eq_mul, hnot_card]
    have hcast : ((zn - 1 : ℕ) : ℤ) = (zn : ℤ) - 1 := by omega
    rw [hcast]
  have hblock_exact : ∀ t : ℕ,
      cloitreSeq x 0 zn (K₀ + zn * t) =
        cloitreSeq x 0 zn K₀ + ((zn : ℤ) - 1) * (zn : ℤ) * (t : ℤ) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have hp := hperiod t
      push_cast
      linarith
  have hmono := cloitreSeq_zero_hit_monoOn (x := x) (by omega : (0 : ℤ) ≤ (zn : ℤ))
  have hbounds : ∀ k : ℕ, K₀ ≤ k →
      (cloitreSeq x 0 zn K₀ : ℝ) + ((zn : ℝ) - 1) * ((k : ℝ) - (K₀ : ℝ) - (zn : ℝ)) ≤
        (cloitreSeq x 0 zn k : ℝ) ∧
      (cloitreSeq x 0 zn k : ℝ) ≤
        (cloitreSeq x 0 zn K₀ : ℝ) + ((zn : ℝ) - 1) * ((k : ℝ) - (K₀ : ℝ) + (zn : ℝ)) := by
    intro k hk
    let t := (k - K₀) / zn
    have hmul_le : zn * t ≤ k - K₀ := Nat.mul_div_le (k - K₀) zn
    have hlt_succ : k - K₀ < zn * (t + 1) := Nat.lt_mul_div_succ (k - K₀) (by omega)
    have hlo_idx : K₀ + zn * t ≤ k := by
      have : zn * t + K₀ ≤ k := Nat.add_le_of_le_sub hk hmul_le
      omega
    have hhi_idx : k ≤ K₀ + zn * (t + 1) := by
      have : k - K₀ ≤ zn * (t + 1) := le_of_lt hlt_succ
      omega
    have hlo_val : cloitreSeq x 0 zn (K₀ + zn * t) ≤ cloitreSeq x 0 zn k :=
      hmono (by simp; omega) (by simp; omega) hlo_idx
    have hhi_val : cloitreSeq x 0 zn k ≤ cloitreSeq x 0 zn (K₀ + zn * (t + 1)) :=
      hmono (by simp; omega) (by simp; omega) hhi_idx
    rw [hblock_exact t] at hlo_val
    rw [hblock_exact (t + 1)] at hhi_val
    have hlo_r : (cloitreSeq x 0 zn K₀ : ℝ) + ((zn : ℝ) - 1) * (zn : ℝ) * (t : ℝ) ≤
        (cloitreSeq x 0 zn k : ℝ) := by exact_mod_cast hlo_val
    have hhi_r : (cloitreSeq x 0 zn k : ℝ) ≤
        (cloitreSeq x 0 zn K₀ : ℝ) + ((zn : ℝ) - 1) * (zn : ℝ) * ((t : ℝ) + 1) := by
      exact_mod_cast hhi_val
    have ht_lo : (k : ℝ) - (K₀ : ℝ) - (zn : ℝ) ≤ (zn : ℝ) * (t : ℝ) := by
      have hcast : ((k - K₀ : ℕ) : ℝ) < ((zn * (t + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_succ
      push_cast at hcast
      have hksub : ((k - K₀ : ℕ) : ℝ) = (k : ℝ) - (K₀ : ℝ) := Nat.cast_sub hk
      linarith
    have ht_hi : (zn : ℝ) * ((t : ℝ) + 1) ≤ (k : ℝ) - (K₀ : ℝ) + (zn : ℝ) := by
      have hcast : ((zn * t : ℕ) : ℝ) ≤ ((k - K₀ : ℕ) : ℝ) := Nat.cast_le.mpr hmul_le
      push_cast at hcast
      have hksub : ((k - K₀ : ℕ) : ℝ) = (k : ℝ) - (K₀ : ℝ) := Nat.cast_sub hk
      linarith
    have hz1_pos : (0 : ℝ) < (zn : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (zn : ℝ) := by exact_mod_cast hzn2
      linarith
    constructor <;> nlinarith
  have hlim_lo : Tendsto (fun k : ℕ ↦
      ((cloitreSeq x 0 zn K₀ : ℝ) + ((zn : ℝ) - 1) * ((k : ℝ) - (K₀ : ℝ) - (zn : ℝ))) / (k : ℝ))
      atTop (nhds ((zn : ℝ) - 1)) := by
    have heq : ∀ᶠ k : ℕ in atTop,
        ((cloitreSeq x 0 zn K₀ : ℝ) + ((zn : ℝ) - 1) * ((k : ℝ) - (K₀ : ℝ) - (zn : ℝ))) / (k : ℝ) =
        ((zn : ℝ) - 1) +
          ((cloitreSeq x 0 zn K₀ : ℝ) - ((zn : ℝ) - 1) * ((K₀ : ℝ) + (zn : ℝ))) / (k : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    rw [tendsto_congr' heq]
    have h0 := (tendsto_const_nhds (x := (zn : ℝ) - 1)).add
      ((tendsto_const_nhds
        (x := (cloitreSeq x 0 zn K₀ : ℝ) - ((zn : ℝ) - 1) * ((K₀ : ℝ) + (zn : ℝ)))).div_atTop
        tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    exact h0
  have hlim_hi : Tendsto (fun k : ℕ ↦
      ((cloitreSeq x 0 zn K₀ : ℝ) + ((zn : ℝ) - 1) * ((k : ℝ) - (K₀ : ℝ) + (zn : ℝ))) / (k : ℝ))
      atTop (nhds ((zn : ℝ) - 1)) := by
    have heq : ∀ᶠ k : ℕ in atTop,
        ((cloitreSeq x 0 zn K₀ : ℝ) + ((zn : ℝ) - 1) * ((k : ℝ) - (K₀ : ℝ) + (zn : ℝ))) / (k : ℝ) =
        ((zn : ℝ) - 1) +
          ((cloitreSeq x 0 zn K₀ : ℝ) - ((zn : ℝ) - 1) * ((K₀ : ℝ) - (zn : ℝ))) / (k : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    rw [tendsto_congr' heq]
    have h0 := (tendsto_const_nhds (x := (zn : ℝ) - 1)).add
      ((tendsto_const_nhds
        (x := (cloitreSeq x 0 zn K₀ : ℝ) - ((zn : ℝ) - 1) * ((K₀ : ℝ) - (zn : ℝ)))).div_atTop
        tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    exact h0
  push_cast
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop K₀] with k hk
    exact div_le_div_of_nonneg_right (hbounds k hk).1 (Nat.cast_nonneg k)
  · filter_upwards [eventually_ge_atTop K₀] with k hk
    exact div_le_div_of_nonneg_right (hbounds k hk).2 (Nat.cast_nonneg k)

end Papers.arxiv_2506_18103
