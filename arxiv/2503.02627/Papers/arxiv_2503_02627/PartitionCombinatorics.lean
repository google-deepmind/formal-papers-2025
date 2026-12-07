module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MarcinkiewiczCumulantExt

/-!
# Partition Combinatorics

This module formalizes the combinatorial partition cancellation identities and the signed
factorial partition
count identity used across the bounded-variance and heavy-tailed cumulant analyses in Section
3.2 and Section 4.1 of Gabriel Mastrilli, *Asymptotic
fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`. The general-dimension iterated Fourier-convolution expansion lemmas live in
`Papers.arxiv_2503_02627.IteratedConvExpand`.

## Main declarations

- `Papers.arxiv_2503_02627.sum_finpartition_prod_linear_card`,
  `Papers.arxiv_2503_02627.lemma_cmb_one_of_two_le`,
  `Papers.arxiv_2503_02627.sum_Icc_two_finpartition_eq_neg_one`,
  `Papers.arxiv_2503_02627.lemma_cmb_one`, `Papers.arxiv_2503_02627.lemma_cmb_two`,
  `Papers.arxiv_2503_02627.lemma_cmb_three`, `Papers.arxiv_2503_02627.lemma_cmb`:
  algebraic cumulant generating identity for $a_k(t) = t k + 1$ and the three partition-sum
  cancellations Eq. (13), Eq. (14), and Eq. (15).

## Source correspondence

- `main.tex`:
  - Section 3.2.1, Lemma 3.2, Eq. (13)–(15): `sum_finpartition_prod_linear_card`,
    `lemma_cmb_one_of_two_le`, `lemma_cmb_one`, `lemma_cmb_two`, `lemma_cmb_three`, `lemma_cmb`.
  - Section 3.2.1, Eq. (17):
    `sum_Icc_two_finpartition_eq_neg_one`.
-/

public section

namespace Papers.arxiv_2503_02627

open Filter ProbabilityTheory
open scoped Topology

/-! ### 1. Combinatorial Partition Identities -/

private lemma finpartition_heq_parts {α : Type*} [DecidableEq α] {S T : Finset α}
    {P : Finpartition S} {Q : Finpartition T} (hST : S = T) (hp : P.parts = Q.parts) :
    HEq P Q := by
  subst hST; exact heq_of_eq (Finpartition.ext hp)

private def finpartitionAnchorEquiv {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∈ S) :
    Finpartition S ≃ (K : (S.erase a).powerset) × Finpartition (S.erase a \ K.1) where
  toFun P :=
    ⟨⟨(P.part a).erase a,
        Finset.mem_powerset.mpr (Finset.erase_subset_erase a (P.le (P.part_mem.mpr ha)))⟩,
      P.ofSubset (Finset.erase_subset (P.part a) P.parts) (by
        ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
        exact ⟨fun ⟨I, ⟨hIA, hIP⟩, hxI⟩ ↦
            ⟨⟨fun h ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha)
                (h ▸ hxI) (P.mem_part_self.mpr ha)), P.le hIP hxI⟩,
              fun ⟨_, hxA⟩ ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha) hxI hxA)⟩,
          fun ⟨⟨hxa, hxS⟩, hxnot⟩ ↦
            ⟨P.part x, ⟨fun h ↦ hxnot ⟨hxa, h ▸ P.mem_part_self.mpr hxS⟩,
              P.part_mem.mpr hxS⟩, P.mem_part_self.mpr hxS⟩⟩)⟩
  invFun x := x.2.extend (Finset.insert_ne_empty a x.1.1)
    (Finset.disjoint_left.mpr fun _ hz hzi ↦ (Finset.mem_insert.mp hzi).elim
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1 (Finset.mem_sdiff.mp hz).2)
    (by
      ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim (·.1.2) (·.elim (· ▸ ha) fun hzK ↦
          (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.2 hzK)).2),
        fun hzS ↦ by by_cases hza : z = a <;> by_cases hzK : z ∈ x.1.1 <;> tauto⟩)
  left_inv P := by
    ext I
    simp [Finset.insert_erase (P.mem_part_self.mpr ha), Finset.insert_erase (P.part_mem.mpr ha)]
  right_inv x := by
    set P : Finpartition S := x.2.extend (Finset.insert_ne_empty a x.1.1) _ _
    have haK : a ∉ x.1.1 := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.2 h)).1 rfl
    have hPa := P.eq_of_mem_parts (P.part_mem.mpr ha) (Finset.mem_insert_self _ _)
      (P.mem_part_self.mpr ha) (Finset.mem_insert_self a x.1.1)
    have hK : (P.part a).erase a = x.1.1 := by rw [hPa, Finset.erase_insert haK]
    have hnot : insert a x.1.1 ∉ x.2.parts := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp
        (x.2.le h (Finset.mem_insert_self a x.1.1))).1).1 rfl
    exact Sigma.ext (Subtype.ext hK) (finpartition_heq_parts
      (by change S.erase a \ (P.part a).erase a = S.erase a \ x.1.1; rw [hK])
      (by change P.parts.erase (P.part a) = x.2.parts; rw [hPa]; exact Finset.erase_insert hnot))

private lemma sum_finpartition_prod_empty {α : Type*} [DecidableEq α] (g : ℕ → ℝ) :
    (∑ P : Finpartition (∅ : Finset α), ∏ I ∈ P.parts, g I.card) = 1 := by
  rw [show (Finset.univ : Finset (Finpartition (∅ : Finset α))) = {Finpartition.empty _} by
    ext P; simp [Finpartition.ext_iff, Finpartition.parts_eq_empty_iff.mpr rfl]]
  simp

private lemma sum_finpartition_prod_anchor {α : Type*} [DecidableEq α] (g : ℕ → ℝ) {S : Finset α}
    {a : α} (ha : a ∈ S) :
    (∑ P : Finpartition S, ∏ I ∈ P.parts, g I.card) =
      ∑ K ∈ (S.erase a).powerset,
        g (K.card + 1) * ∑ Q : Finpartition (S.erase a \ K), ∏ I ∈ Q.parts, g I.card := by
  rw [← Equiv.sum_comp (finpartitionAnchorEquiv ha).symm, Fintype.sum_sigma,
    ← Finset.sum_coe_sort (S.erase a).powerset]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have haK : a ∉ K.1 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp K.2 h)).1 rfl
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
  have hnot : insert a K.1 ∉ Q.parts := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp
      (Q.le h (Finset.mem_insert_self a K.1))).1).1 rfl
  change ∏ I ∈ insert (insert a K.1) Q.parts, g I.card = _
  rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem haK]

private lemma sum_powerset_card {α : Type*} (T : Finset α) (n : ℕ) (hT : T.card = n)
    (f : ℕ → ℝ) :
    ∑ K ∈ T.powerset, f K.card = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1)) fun K hK ↦
    Finset.mem_range.mpr (by have := Finset.card_le_card (Finset.mem_powerset.mp hK); omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.powersetCard_eq_filter,
    Finset.sum_congr rfl fun K hK ↦ by rw [(Finset.mem_powersetCard.mp hK).2],
    Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hT]

private lemma setCumulant_card_invariant {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (hcard : S.card = T.card) (a : ℕ → ℝ) :
    setCumulant S (fun I ↦ a I.card) = setCumulant T (fun I ↦ a I.card) := by
  let e : S ≃ T := Fintype.equivOfCardEq (by simp [hcard])
  let emb : S ↪ β := ⟨fun x ↦ (e x).1, fun x y hxy ↦ e.injective (Subtype.ext hxy)⟩
  have hmapS : S.attach.map emb = T := by
    ext b; simp only [Finset.mem_map, Finset.mem_attach, true_and, emb]
    refine ⟨by rintro ⟨x, rfl⟩; exact (e x).2, fun hb ↦ ⟨e.symm ⟨b, hb⟩, ?_⟩⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)
  rw [← hmapS, setCumulant_map]
  have hmap0 : S.attach.map (Function.Embedding.subtype fun x ↦ x ∈ S) = S :=
    Finset.attach_map_val
  conv_lhs => rw [← hmap0, setCumulant_map]
  exact setCumulant_congr fun I _ _ ↦ by simp

private lemma choose_mul_factorial_mul_sub {n k : ℕ} (hk : k + 1 ≤ n) :
    n.choose k * k.factorial * (n - k) = n.choose (k + 1) * (k + 1).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
  have h2 := Nat.choose_mul_factorial_mul_factorial hk
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  rw [hsub, Nat.factorial_succ] at h1
  exact Nat.mul_right_cancel (Nat.factorial_pos (n - (k + 1))) (by
    calc n.choose k * k.factorial * (n - k) * (n - (k + 1)).factorial
        = n.choose k * k.factorial * ((n - (k + 1) + 1) * (n - (k + 1)).factorial) := by
          rw [← hsub]; ring
      _ = n.factorial := h1
      _ = n.choose (k + 1) * (k + 1).factorial * (n - (k + 1)).factorial := h2.symm)

private lemma setCumulant_linear_card :
    ∀ (m : ℕ), 2 ≤ m → ∀ t : ℝ,
      setCumulant (Finset.univ : Finset (Fin m)) (fun I ↦ t * (I.card : ℝ) + 1) =
        (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) * t ^ m := by
  intro m hm t
  let a : ℕ → ℝ := fun k ↦ t * (k : ℝ) + 1
  let c : ℕ → ℝ := fun r ↦ setCumulant (Finset.univ : Finset (Fin r)) (fun I ↦ a I.card)
  have hc1 : c 1 = t + 1 := by
    have hu1 : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
    change setCumulant (Finset.univ : Finset (Fin 1)) (fun I ↦ a I.card) = t + 1
    rw [hu1, setCumulant_singleton]
    simp [a]
  have hrec : ∀ n : ℕ, a (n + 1) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a (n - k) * c (k + 1) := by
    intro n
    let S : Finset (Fin (n + 1)) := Finset.univ
    set T := S.erase 0
    have hT : T.card = n := by simp [T, S]
    have hm1 := eq_sum_finpartition_prod_setCumulant
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
      (fun I ↦ a I.card)
    simp only [Finset.card_univ, Fintype.card_fin] at hm1
    have hinv : ∀ (U : Finset (Fin (n + 1))) (Q : Finpartition U),
        (∏ I ∈ Q.parts, setCumulant I (fun J ↦ a J.card)) = ∏ I ∈ Q.parts, c I.card :=
      fun U Q ↦ Finset.prod_congr rfl fun I _ ↦ setCumulant_card_invariant (by simp) a
    simp_rw [hinv S] at hm1
    rw [hm1, sum_finpartition_prod_anchor c (Finset.mem_univ (0 : Fin (n + 1)))]
    have hsub : ∀ K ∈ T.powerset,
        (∑ Q : Finpartition (T \ K), ∏ I ∈ Q.parts, c I.card) = a (n - K.card) := by
      intro K hK
      have hc_card : (T \ K).card = n - K.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hK), hT]
      rcases (T \ K).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, sum_finpartition_prod_empty c, ← hc_card, hemp]; simp [a]
      · have hm2 := eq_sum_finpartition_prod_setCumulant hne (fun I ↦ a I.card)
        simp_rw [hinv (T \ K)] at hm2; rw [← hm2, hc_card]
    rw [Finset.sum_congr rfl fun K hK ↦ by rw [hsub K hK],
      sum_powerset_card T n hT (fun k ↦ c (k + 1) * a (n - k))]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  suffices hstrong : ∀ n : ℕ, 1 ≤ n →
      c (n + 1) = (-1 : ℝ) ^ n * (n.factorial : ℝ) * t ^ (n + 1) by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simpa [c, a] using hstrong n (by omega)
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let u : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ k * t ^ (k + 1)
    have hu_step : ∀ k < n,
        (n.choose k : ℝ) * a (n - k) * ((-1 : ℝ) ^ k * (k.factorial : ℝ) * t ^ (k + 1)) =
          u k - u (k + 1) := by
      intro k hk
      have hnat : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k : ℕ) : ℝ) =
          (n.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) := by
        exact_mod_cast choose_mul_factorial_mul_sub (by omega : k + 1 ≤ n)
      dsimp only [u, a]
      calc (n.choose k : ℝ) * (t * ((n - k : ℕ) : ℝ) + 1) *
              ((-1 : ℝ) ^ k * (k.factorial : ℝ) * t ^ (k + 1))
          = (n.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ k * t ^ (k + 1) +
              ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k : ℕ) : ℝ)) *
                (-1 : ℝ) ^ k * t ^ (k + 2) := by ring
        _ = (n.choose k : ℝ) * (k.factorial : ℝ) * (-1 : ℝ) ^ k * t ^ (k + 1) +
              ((n.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ)) *
                (-1 : ℝ) ^ k * t ^ (k + 2) := by rw [hnat]
        _ = u k - u (k + 1) := by dsimp only [u]; rw [pow_succ (-1 : ℝ) k]; ring
    have hsum_init : ∑ k ∈ Finset.range n, (n.choose k : ℝ) * a (n - k) * c (k + 1) =
        a n + (u 0 - u n) := by
      obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [Finset.sum_range_succ']
      have h0 : ((m' + 1).choose 0 : ℝ) * a (m' + 1 - 0) * c 1 = a (m' + 1) + (u 0 - u 1) := by
        have hstep0 := hu_step 0 (by omega)
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero,
          Nat.factorial_zero, one_mul] at hstep0 ⊢
        rw [hc1, ← hstep0]; ring
      have hrest : ∑ j ∈ Finset.range m',
          ((m' + 1).choose (j + 1) : ℝ) * a (m' + 1 - (j + 1)) * c (j + 1 + 1) =
            ∑ j ∈ Finset.range m', (u (j + 1) - u (j + 2)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j + 1 < m' + 1 := by have := Finset.mem_range.mp hj; omega
        rw [ih (j + 1) hjm (by omega)]; exact hu_step (j + 1) hjm
      have htel : ∀ r : ℕ, ∑ j ∈ Finset.range r, (u (j + 1) - u (j + 2)) = u 1 - u (r + 1) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr => rw [Finset.sum_range_succ, ihr]; ring
      rw [h0, hrest, htel m']; ring
    have hrn := hrec n
    rw [Finset.sum_range_succ, hsum_init] at hrn
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, one_mul] at hrn
    have ha0 : a 0 = 1 := by simp [a]
    have hu0 : u 0 = t := by simp [u]
    have hun : u n = (-1 : ℝ) ^ n * (n.factorial : ℝ) * t ^ (n + 1) := by
      dsimp only [u]; simp only [Nat.choose_self, Nat.cast_one, one_mul]; ring
    have han : a (n + 1) = a n + t := by dsimp only [a]; push_cast; ring
    rw [ha0, one_mul, hu0, hun, han] at hrn
    linarith

private lemma sum_finpartition_fiberwise_card_parts {m : ℕ} (hm : 1 ≤ m)
    (F : Finpartition (Finset.univ : Finset (Fin m)) → ℝ) :
    ∑ Q : Finpartition (Finset.univ : Finset (Fin m)),
        (-1 : ℝ) ^ (Q.parts.card - 1) * ((Q.parts.card - 1).factorial : ℝ) * F Q =
      ∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
          (fun Q ↦ Q.parts.card = n), F Q := by
  have hrange : ∀ Q : Finpartition (Finset.univ : Finset (Fin m)),
      Q.parts.card ∈ Finset.Icc 1 m := by
    intro Q; rw [Finset.mem_Icc]
    have hsum := Q.sum_card_parts; rw [Finset.card_univ, Fintype.card_fin] at hsum
    refine ⟨?_, ?_⟩
    · by_contra h0
      have hcard0 : Q.parts.card = 0 := by omega
      rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty] at hsum; omega
    · calc Q.parts.card = ∑ _B ∈ Q.parts, 1 := by simp
        _ ≤ ∑ B ∈ Q.parts, B.card :=
            Finset.sum_le_sum fun B hB ↦ Finset.one_le_card.mpr (Q.nonempty_of_mem_parts hB)
        _ = m := hsum
  rw [← Finset.sum_fiberwise_of_maps_to fun Q _ ↦ hrange Q]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2]

/-- Algebraic cumulant generating polynomial identity for $a_k(t) = t k + 1$ ($m \ge 2$) from the
proof of Lemma 3.2:
$$\sum_{n=1}^m (-1)^{n-1} (n-1)! \sum_{B_1, \dots, B_n} \prod_{i=1}^n (t |B_i| + 1)
  = (-1)^{m-1} (m - 1)! \, t^m.$$ -/
theorem sum_finpartition_prod_linear_card {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
      ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
        (fun Q ↦ Q.parts.card = n),
        ∏ B ∈ Q.parts, (t * (B.card : ℝ) + 1) =
      (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) * t ^ m := by
  rw [← sum_finpartition_fiberwise_card_parts (by omega : 1 ≤ m),
    ← setCumulant_eq_sum_finpartition]
  exact setCumulant_linear_card m hm t

/-- First partition identity Eq. (13), valid for all $m \ge 2$. -/
theorem lemma_cmb_one_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
      (((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
        (fun Q ↦ Q.parts.card = n)).card : ℝ) = 0 := by
  have h0 := sum_finpartition_prod_linear_card hm 0
  rw [zero_pow (by omega : m ≠ 0), mul_zero] at h0
  simpa using h0

/-- Sum of signed factorial partition counts over $n \in \{2, \dots, m\}$ equals $-1$ for
$m \ge 2$ (used in Eq. (17)). -/
theorem sum_Icc_two_finpartition_eq_neg_one {m : ℕ} (hm : 2 ≤ m) :
    ∑ n ∈ Finset.Icc 2 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
      (((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
        (fun Q ↦ Q.parts.card = n)).card : ℝ) = -1 := by
  have hall := lemma_cmb_one_of_two_le hm
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hall
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hcard1 : ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
      (fun Q ↦ Q.parts.card = 1)) = {Finpartition.indiscrete hne.ne_empty} := by
    ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h1 ↦ ?_, fun hQ ↦ by subst hQ; simp⟩
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
    have hsup := Q.sup_parts; rw [hB, Finset.sup_singleton, id_eq] at hsup
    subst hsup; ext C; simp [hB]
  rw [hcard1] at hall
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
    Finset.card_singleton] at hall
  linarith

/-- First partition cancellation identity Eq. (13) for
$m \ge 3$. -/
theorem lemma_cmb_one {m : ℕ} (hm : 3 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
      (((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
        (fun Q ↦ Q.parts.card = n)).card : ℝ) = 0 :=
  lemma_cmb_one_of_two_le (by omega)

private lemma prod_linear_expand_two {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t : ℝ,
      (∏ b ∈ A, (t * f b + 1)) =
        1 + t * (∑ b ∈ A, f b) +
          (t ^ 2 / 2) * (∑ b₁ ∈ A, ∑ b₂ ∈ A.erase b₁, f b₁ * f b₂) + t ^ 3 * R t := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, continuous_const, fun t ↦ by simp⟩
  | insert a A ha ih =>
    rcases ih with ⟨R, hR_cont, hR⟩
    let S₁ : ℝ := ∑ b ∈ A, f b
    let S₂ : ℝ := ∑ b₁ ∈ A, ∑ b₂ ∈ A.erase b₁, f b₁ * f b₂
    refine ⟨fun t ↦ (1 / 2 : ℝ) * f a * S₂ + R t + t * f a * R t, by fun_prop, fun t ↦ ?_⟩
    have hoff : (∑ b₁ ∈ insert a A, ∑ b₂ ∈ (insert a A).erase b₁, f b₁ * f b₂) =
        2 * f a * S₁ + S₂ := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      have h1 : ∑ b₂ ∈ A, f a * f b₂ = f a * S₁ := (Finset.mul_sum A f (f a)).symm
      have h2 : ∑ b₁ ∈ A, ∑ b₂ ∈ (insert a A).erase b₁, f b₁ * f b₂ = f a * S₁ + S₂ := by
        have hcongr : ∀ b₁ ∈ A, (∑ b₂ ∈ (insert a A).erase b₁, f b₁ * f b₂) =
            f b₁ * f a + ∑ b₂ ∈ A.erase b₁, f b₁ * f b₂ := fun b₁ hb₁ ↦ by
          have hab : a ≠ b₁ := fun h ↦ ha (h ▸ hb₁)
          rw [Finset.erase_insert_of_ne hab,
            Finset.sum_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.sum_mul,
          mul_comm _ (f a)]
      rw [h1, h2]; ring
    rw [Finset.prod_insert ha, hR t, Finset.sum_insert ha, hoff]
    dsimp only [S₁, S₂]; ring

/-- Third partition cancellation identity Eq. (15) for
$m \ge 3$. -/
theorem lemma_cmb_three {m : ℕ} (hm : 3 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
      ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
        (fun Q ↦ Q.parts.card = n),
        ∑ B₁ ∈ Q.parts, ∑ B₂ ∈ Q.parts.erase B₁, (B₁.card : ℝ) * (B₂.card : ℝ) = 0 := by
  rw [← sum_finpartition_fiberwise_card_parts (by omega : 1 ≤ m)]
  let U : Finset (Finpartition (Finset.univ : Finset (Fin m))) := Finset.univ
  let w : Finpartition (Finset.univ : Finset (Fin m)) → ℝ :=
    fun Q ↦ (-1 : ℝ) ^ (Q.parts.card - 1) * ((Q.parts.card - 1).factorial : ℝ)
  choose R hR_cont hR using fun Q : Finpartition (Finset.univ : Finset (Fin m)) ↦
    prod_linear_expand_two Q.parts (fun B ↦ (B.card : ℝ))
  have hw0 : ∑ Q ∈ U, w Q = 0 := by
    have h := lemma_cmb_one hm
    have hfib := sum_finpartition_fiberwise_card_parts (by omega : 1 ≤ m) (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
    rw [← hfib] at h
    simpa [U, w] using h
  have hw1 : ∑ Q ∈ U, w Q * (∑ B ∈ Q.parts, (B.card : ℝ)) = 0 := by
    have hsum_m : ∀ Q : Finpartition (Finset.univ : Finset (Fin m)),
        (∑ B ∈ Q.parts, (B.card : ℝ)) = (m : ℝ) := fun Q ↦ by
      exact_mod_cast (Q.sum_card_parts.trans (by simp))
    simp_rw [hsum_m, ← Finset.sum_mul, hw0, zero_mul]
  let C₂ : ℝ := ∑ Q ∈ U, w Q *
    ∑ B₁ ∈ Q.parts, ∑ B₂ ∈ Q.parts.erase B₁, (B₁.card : ℝ) * (B₂.card : ℝ)
  let R_tot : ℝ → ℝ := fun t ↦ ∑ Q ∈ U, w Q * R Q t
  have hpoly : ∀ t : ℝ,
      (t ^ 2 / 2) * C₂ + t ^ 3 * R_tot t =
        (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) * t ^ m := by
    intro t
    have hgen := setCumulant_linear_card m (by omega) t
    rw [setCumulant_eq_sum_finpartition] at hgen
    have hlhs : (∑ Q ∈ U, w Q * ∏ B ∈ Q.parts, (t * (B.card : ℝ) + 1)) =
        (∑ Q ∈ U, w Q) + t * (∑ Q ∈ U, w Q * ∑ B ∈ Q.parts, (B.card : ℝ)) +
          (t ^ 2 / 2) * C₂ + t ^ 3 * R_tot t := by
      simp_rw [hR _ t]
      have hcongr1 : (∑ x ∈ U, w x * (1 + t * ∑ b ∈ x.parts, (b.card : ℝ) +
            (t ^ 2 / 2) *
              ∑ b₁ ∈ x.parts, ∑ b₂ ∈ x.parts.erase b₁, (b₁.card : ℝ) * (b₂.card : ℝ) +
            t ^ 3 * R x t)) =
          ∑ x ∈ U, (w x + t * (w x * ∑ b ∈ x.parts, (b.card : ℝ)) +
            (t ^ 2 / 2) * (w x *
              ∑ b₁ ∈ x.parts, ∑ b₂ ∈ x.parts.erase b₁, (b₁.card : ℝ) * (b₂.card : ℝ)) +
            t ^ 3 * (w x * R x t)) := Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcongr1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hw0, hw1, zero_add, mul_zero, zero_add] at hlhs
    exact hlhs.symm.trans hgen
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := Nat.exists_eq_add_of_le' hm
  have hdiv : ∀ t : ℝ, t ≠ 0 →
      C₂ / 2 + t * R_tot t = (-1 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) * t ^ (k + 1) := by
    intro t ht
    have hp := hpoly t
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    calc C₂ / 2 + t * R_tot t
        = ((t ^ 2 / 2) * C₂ + t ^ 3 * R_tot t) / t ^ 2 := by field_simp [ht2]
      _ = ((-1 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) * t ^ (k + 3)) / t ^ 2 := by
          rw [hp, show k + 3 - 1 = k + 2 by omega]
      _ = (-1 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) * t ^ (k + 1) := by
          have hpow : t ^ (k + 3) = t ^ (k + 1) * t ^ 2 := by ring
          rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ ht2]
  have hlimL : Tendsto (fun t : ℝ ↦ C₂ / 2 + t * R_tot t) (𝓝[≠] 0) (𝓝 (C₂ / 2)) := by
    have hc : Continuous (fun t : ℝ ↦ C₂ / 2 + t * R_tot t) := by dsimp only [R_tot]; fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlimR : Tendsto (fun t : ℝ ↦ (-1 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) * t ^ (k + 1))
      (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦
        (-1 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) * t ^ (k + 1)) := by fun_prop
    simpa [zero_pow (by omega : k + 1 ≠ 0)] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ C₂ / 2 + t * R_tot t) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t ↦ (-1 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) * t ^ (k + 1) :=
    Filter.eventually_iff_exists_mem.mpr ⟨{0}ᶜ, self_mem_nhdsWithin, fun t ht ↦ hdiv t ht⟩
  have heq0 : C₂ / 2 = 0 := tendsto_nhds_unique (hlimL.congr' hev) hlimR
  change C₂ = 0; linarith

/-- Second partition cancellation identity Eq. (14) for
$m \ge 3$. -/
theorem lemma_cmb_two {m : ℕ} (hm : 3 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
      ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
        (fun Q ↦ Q.parts.card = n),
        ∑ B ∈ Q.parts, (B.card : ℝ) ^ 2 = 0 := by
  have h1 : ∑ Q : Finpartition (Finset.univ : Finset (Fin m)),
      (-1 : ℝ) ^ (Q.parts.card - 1) * ((Q.parts.card - 1).factorial : ℝ) * 1 = 0 := by
    have h1' := lemma_cmb_one hm
    have hfib := sum_finpartition_fiberwise_card_parts (by omega : 1 ≤ m) (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
    rw [← hfib] at h1'
    simpa using h1'
  have h3 := lemma_cmb_three hm
  rw [← sum_finpartition_fiberwise_card_parts (by omega : 1 ≤ m)] at h3 ⊢
  have hsq : ∀ Q : Finpartition (Finset.univ : Finset (Fin m)),
      (∑ B ∈ Q.parts, (B.card : ℝ) ^ 2) =
        (m : ℝ) ^ 2 * 1 -
          ∑ B₁ ∈ Q.parts, ∑ B₂ ∈ Q.parts.erase B₁, (B₁.card : ℝ) * (B₂.card : ℝ) := by
    intro Q
    have hsum : (∑ B ∈ Q.parts, (B.card : ℝ)) = (m : ℝ) := by
      exact_mod_cast (Q.sum_card_parts.trans (by simp))
    have hexp : (∑ B ∈ Q.parts, (B.card : ℝ)) ^ 2 =
        (∑ B ∈ Q.parts, (B.card : ℝ) ^ 2) +
          ∑ B₁ ∈ Q.parts, ∑ B₂ ∈ Q.parts.erase B₁, (B₁.card : ℝ) * (B₂.card : ℝ) := by
      classical
      rw [sq, Finset.sum_mul_sum]
      have hsplit : ∀ B₁ ∈ Q.parts,
          (∑ B₂ ∈ Q.parts, (B₁.card : ℝ) * (B₂.card : ℝ)) =
            (B₁.card : ℝ) ^ 2 + ∑ B₂ ∈ Q.parts.erase B₁, (B₁.card : ℝ) * (B₂.card : ℝ) :=
        fun B₁ hB₁ ↦ by rw [← Finset.add_sum_erase Q.parts _ hB₁, sq]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    rw [hsum] at hexp; linarith
  simp_rw [hsq, mul_sub]
  rw [Finset.sum_sub_distrib, h3, sub_zero]
  have hm2 : (∑ Q : Finpartition (Finset.univ : Finset (Fin m)),
      (-1 : ℝ) ^ (Q.parts.card - 1) * ((Q.parts.card - 1).factorial : ℝ) * ((m : ℝ) ^ 2 * 1)) =
      (m : ℝ) ^ 2 * ∑ Q : Finpartition (Finset.univ : Finset (Fin m)),
        (-1 : ℝ) ^ (Q.parts.card - 1) * ((Q.parts.card - 1).factorial : ℝ) * 1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hm2, h1, mul_zero]

/-- Bundled combinatorial partition cancellation identities:
Eq. (13), Eq. (14), and Eq. (15) for all $m \ge 3$. -/
theorem lemma_cmb {m : ℕ} (hm : 3 ≤ m) :
    (∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
      (((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
        (fun Q ↦ Q.parts.card = n)).card : ℝ) = 0) ∧
    (∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
      ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
        (fun Q ↦ Q.parts.card = n),
        ∑ B ∈ Q.parts, (B.card : ℝ) ^ 2 = 0) ∧
    (∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
      ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
        (fun Q ↦ Q.parts.card = n),
        ∑ B₁ ∈ Q.parts, ∑ B₂ ∈ Q.parts.erase B₁, (B₁.card : ℝ) * (B₂.card : ℝ) = 0) :=
  ⟨lemma_cmb_one hm, lemma_cmb_two hm, lemma_cmb_three hm⟩

end Papers.arxiv_2503_02627
