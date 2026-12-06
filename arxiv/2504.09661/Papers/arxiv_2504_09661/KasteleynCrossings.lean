module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.KasteleynLattice

/-!
# Vertical-Cut Decomposition and Crossing-Count Lemmas for Lattice Matchings

Combinatorial vertical-cut helpers and crossing-count lemmas (Lemmas L1–L3) supporting the
unconditional lattice matching-sign formula in `Papers.«arxiv-2504.09661».KasteleynSignFormula`
for Sections 3.2 and 3.4 of "Ising 100: review of solutions" (`arXiv:2504.09661v1`).

## Main declarations
- `vcut`, `hwAt`, `finPrev`: column-cut vertical edge set, horizontal-wrap indicator, and cyclic
  predecessor on `Fin N`.
- `matchingWeight_latticeSignMatrix` (Lemma L1): product of lattice Kasteleyn edge signs along a
  matching in terms of horizontal/vertical wrap counts and row indices of vertical cuts.
- `even_hv_crossings` (Lemma L2): horizontal-vertical crossings in column-major order are even.
- `vv_crossings_eq` (Lemma L3): exact count of vertical-vertical crossings in terms of vertical
  cuts.
-/

public section

namespace Papers.arxiv_2504_09661

open scoped Matrix
open TauCeti Equiv

/-! ### 1. Shared Combinatorial and Vertical-Cut Helpers -/

/-- Addition of an element with itself vanishes in `ZMod 2`. -/
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

/-- Multiplication is idempotent in `ZMod 2`. -/
lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> dsimp <;> first | exact mul_zero _ | exact mul_one _

/-- Powers of `-1 : ℤ` depend only on the exponent modulo `2`. -/
lemma neg_one_pow_eq_of_zmod2 {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have hmod : a % 2 = b % 2 := by
    have ha : (a : ZMod 2) = ((a % 2 : ℕ) : ZMod 2) := by
      conv_lhs => rw [← Nat.div_add_mod a 2]
      push_cast; simp [show (2 : ZMod 2) = 0 by decide]
    have hb : (b : ZMod 2) = ((b % 2 : ℕ) : ZMod 2) := by
      conv_lhs => rw [← Nat.div_add_mod b 2]
      push_cast; simp [show (2 : ZMod 2) = 0 by decide]
    rw [ha, hb] at h
    have ha2 := Nat.mod_lt a (by omega : 0 < 2)
    have hb2 := Nat.mod_lt b (by omega : 0 < 2)
    interval_cases (a % 2) <;> interval_cases (b % 2) <;> first | rfl | exact absurd h (by decide)
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hmod, pow_add, pow_add, pow_mul, pow_mul,
    neg_one_sq, one_pow, one_pow, one_mul]

/-- Cyclic predecessor `j - 1 mod N` on `Fin N`. -/
def finPrev {N : ℕ} (j : Fin N) : Fin N := ⟨(j.val + N - 1) % N, Nat.mod_lt _ j.pos⟩

/-- Definitional value of `finPrev`. -/
lemma finPrev_val {N : ℕ} (j : Fin N) : (finPrev j).val = (j.val + N - 1) % N := by rfl

/-- `finPrev` is a left inverse to `finNext`. -/
lemma finPrev_finNext {N : ℕ} (j : Fin N) : finPrev (finNext j) = j := by
  have hN := j.pos; have hj := j.isLt
  apply Fin.ext; simp only [finPrev, finNext_val]
  by_cases hlt : j.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt, show j.val + 1 + N - 1 = j.val + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rw [show j.val + 1 = N by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (by omega)]; omega

private lemma finNext_finPrev {N : ℕ} (j : Fin N) : finNext (finPrev j) = j := by
  have hN := j.pos; have hj := j.isLt
  apply Fin.ext; simp only [finPrev, finNext_val]
  by_cases h0 : j.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (show N - 1 < N by omega),
      show N - 1 + 1 = N by omega, Nat.mod_self]
  · rw [show j.val + N - 1 = (j.val - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show j.val - 1 < N by omega),
      show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

/-- The number of strictly ordered pairs in a finite linearly ordered set `s` is `s.card.choose 2`.
-/
lemma card_lt_pairs_eq_choose_two {α : Type*} [LinearOrder α] (s : Finset α) :
    ((s ×ˢ s).filter fun p : α × α ↦ p.1 < p.2).card = s.card.choose 2 := by
  have h1 : 2 * ((s ×ˢ s).filter fun p : α × α ↦ p.1 < p.2).card = s.card * (s.card - 1) := by
    let Lt := (s ×ˢ s).filter fun p : α × α ↦ p.1 < p.2
    let Gt := (s ×ˢ s).filter fun p : α × α ↦ p.2 < p.1
    let EqS := (s ×ˢ s).filter fun p : α × α ↦ p.1 = p.2
    have hGt : Gt.card = Lt.card := Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simp only [Lt, Gt, Finset.mem_filter, Finset.mem_product] at hp ⊢
                     exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by simp only [Lt, Gt, Finset.mem_filter, Finset.mem_product] at hq ⊢
                                  exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩)
    have hEq : EqS.card = s.card := Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
        ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
      (fun a ha ↦ ⟨(a, a), by simp [EqS, ha], rfl⟩)
    have hpart : Lt.card + Gt.card + EqS.card = s.card * s.card := by
      have hd1 : Disjoint Lt Gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      have hd2 : Disjoint (Lt ∪ Gt) EqS := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_union.mp h1 with h1 | h1
        · exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        · exact ne_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hu : (Lt ∪ Gt) ∪ EqS = s ×ˢ s := by
        ext p; simp only [Lt, Gt, EqS, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((h | h) | h) <;> exact h.1
        · intro hp; rcases lt_trichotomy p.1 p.2 with h | h | h
          · exact Or.inl (Or.inl ⟨hp, h⟩)
          · exact Or.inr ⟨hp, h⟩
          · exact Or.inl (Or.inr ⟨hp, h⟩)
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu,
        Finset.card_product]
    rw [hGt, hEq] at hpart
    dsimp only [Lt] at hpart
    cases hsc : s.card with
    | zero => rw [hsc] at hpart; simp at hpart ⊢; omega
    | succ k => rw [hsc] at hpart; simp only [Nat.add_sub_cancel]; nlinarith
  rw [Nat.choose_two_right, ← h1, Nat.mul_div_cancel_left _ (by decide)]

/-- Rows `i` in which matching `M` has a vertical dimer bridging column `j` to `finNext j`
(respecting vertical wrap flag `vw`). -/
def vcut {m N : ℕ} (vw : Bool) (M : PerfectMatching (Fin (2 * (m * N))))
    (j : Fin N) : Finset (Fin (2 * m)) :=
  if j.val + 1 < N ∨ (vw = true ∧ 3 ≤ N) then
    Finset.univ.filter fun i : Fin (2 * m) ↦
      M.val (evenGridEquiv m N (i, j)) = evenGridEquiv m N (i, finNext j)
  else ∅

/-- Definitional formula for `vcut`. -/
lemma vcut_def {m N : ℕ} (vw : Bool) (M : PerfectMatching (Fin (2 * (m * N)))) (j : Fin N) :
    vcut vw M j =
      if j.val + 1 < N ∨ (vw = true ∧ 3 ≤ N) then
        Finset.univ.filter fun i : Fin (2 * m) ↦
          M.val (evenGridEquiv m N (i, j)) = evenGridEquiv m N (i, finNext j)
      else ∅ := by rfl

/-- Boolean indicator for a horizontal wrap dimer in column `j` (respecting wrap flag `hw`). -/
def hwAt {m N : ℕ} (hw : Bool) (M : PerfectMatching (Fin (2 * (m * N))))
    (j : Fin N) : Bool :=
  if hm : 3 ≤ 2 * m then
    hw && decide (M.val (evenGridEquiv m N (⟨0, by omega⟩, j)) =
      evenGridEquiv m N (⟨2 * m - 1, by omega⟩, j))
  else false

/-- Definitional formula for `hwAt`. -/
lemma hwAt_def {m N : ℕ} (hw : Bool) (M : PerfectMatching (Fin (2 * (m * N)))) (j : Fin N) :
    hwAt hw M j =
      if hm : 3 ≤ 2 * m then
        hw && decide (M.val (evenGridEquiv m N (⟨0, by omega⟩, j)) =
          evenGridEquiv m N (⟨2 * m - 1, by omega⟩, j))
      else false := by rfl

/-- `horizWrapCount M` equals the number of columns `j` with `hwAt hw M j = true`. -/
lemma horizWrapCount_eq_sum_hwAt {m N : ℕ} {hw vw : Bool}
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M) :
    horizWrapCount M = (Finset.univ.filter fun j : Fin N ↦ hwAt hw M j = true).card := by
  rw [horizWrapCount_def]; split_ifs with hm
  · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwAt, hm, ↓reduceDIte,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro heq; refine ⟨?_, heq⟩
      have hlt : evenGridEquiv m N (⟨0, by omega⟩, j) <
          M.val (evenGridEquiv m N (⟨0, by omega⟩, j)) := by
        rw [heq]; exact (evenGridEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, Fin.mk_lt_mk.mpr (by omega)⟩)
      rcases lattice_edge_lt_cases hM hlt with ⟨_, h1 | ⟨hhw, _⟩⟩ | ⟨h1, _⟩
      · rw [heq] at h1; simp at h1; omega
      · exact hhw
      · rw [heq] at h1; simp only [Equiv.symm_apply_apply, Fin.ext_iff] at h1; omega
    · exact And.right
  · symm; refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ ?_)
    simp [hwAt, hm]

/-- `vertWrapCount M` equals the size of the wrap vertical cut at column `N - 1`. -/
lemma vertWrapCount_eq_vcut_last {m N : ℕ} {hw vw : Bool} (hN : 0 < N)
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M) :
    vertWrapCount M = (vcut vw M ⟨N - 1, by omega⟩).card := by
  rw [vertWrapCount_def]; unfold vcut
  have hnotlt : ¬((⟨N - 1, by omega⟩ : Fin N).val + 1 < N) := by dsimp; omega
  have hfn : finNext (⟨N - 1, by omega⟩ : Fin N) = ⟨0, hN⟩ :=
    Fin.ext (by rw [finNext_val]; dsimp; rw [Nat.sub_add_cancel hN, Nat.mod_self])
  by_cases hN3 : 3 ≤ N
  · by_cases hvw : vw = true
    · simp only [hN3, ↓reduceDIte, hnotlt, hvw, and_self, or_true, ↓reduceIte, hfn]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by rw [← h, M.apply_apply], fun h ↦ by rw [← h, M.apply_apply]⟩
    · simp only [hN3, ↓reduceDIte, hnotlt, hvw, Bool.false_eq_true, false_and, or_self, ↓reduceIte,
        Finset.card_empty, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        forall_true_left]
      intro i heq
      have hlt : evenGridEquiv m N (i, ⟨0, by omega⟩) <
          M.val (evenGridEquiv m N (i, ⟨0, by omega⟩)) := by
        rw [heq]; exact (evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.mk_lt_mk.mpr (by omega)))
      rcases lattice_edge_lt_cases hM hlt with ⟨h2, _⟩ | ⟨_, h2 | ⟨hvw', _⟩⟩
      · rw [heq] at h2; simp only [Equiv.symm_apply_apply, Fin.ext_iff] at h2; omega
      · rw [heq] at h2; simp at h2; omega
      · exact hvw hvw'
  · simp [hN3, hnotlt]

private def vL {m N : ℕ} (hN : 0 < N) (p : Fin (2 * m) × Fin N) : Fin (2 * (m * N)) :=
  if p.2.val + 1 < N then evenGridEquiv m N (p.1, p.2) else evenGridEquiv m N (p.1, ⟨0, hN⟩)

private def vR {m N : ℕ} (p : Fin (2 * m) × Fin N) : Fin (2 * (m * N)) :=
  if h : p.2.val + 1 < N then evenGridEquiv m N (p.1, ⟨p.2.val + 1, h⟩)
  else evenGridEquiv m N (p.1, p.2)

private lemma vL_lt_vR {m N : ℕ} {vw : Bool} (hN : 0 < N)
    {M : PerfectMatching (Fin (2 * (m * N)))} {p : Fin (2 * m) × Fin N}
    (hp : p.1 ∈ vcut vw M p.2) :
    vL hN p < vR p ∧ M.val (vL hN p) = vR p := by
  unfold vcut at hp; split_ifs at hp with hcond
  · have hMeq := (Finset.mem_filter.mp hp).2
    by_cases hlt : p.2.val + 1 < N
    · have hfn : finNext p.2 = ⟨p.2.val + 1, hlt⟩ :=
        Fin.ext (by rw [finNext_val, Nat.mod_eq_of_lt hlt])
      simp only [vL, vR, hlt, ↓reduceIte, ↓reduceDIte, ← hfn]
      exact ⟨(evenGridEquiv_lt_iff _ _).mpr
        (Or.inl (by rw [hfn]; exact Fin.lt_def.mpr (by dsimp; omega))), hMeq⟩
    · have hN3 : 3 ≤ N := (hcond.resolve_left hlt).2
      have hlast : p.2.val + 1 = N := by omega
      have hfn : finNext p.2 = ⟨0, hN⟩ := Fin.ext (by rw [finNext_val, hlast, Nat.mod_self])
      simp only [vL, vR, hlt, ↓reduceIte, ↓reduceDIte]
      rw [hfn] at hMeq
      exact ⟨(evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.lt_def.mpr (by dsimp; omega))),
        by rw [← hMeq, M.apply_apply]⟩
  · exact absurd hp (Finset.notMem_empty _)

private lemma vL_injOn_vset {m N : ℕ} {vw : Bool} (hN : 0 < N)
    {M : PerfectMatching (Fin (2 * (m * N)))}
    {p₁ p₂ : Fin (2 * m) × Fin N} (hp₁ : p₁.1 ∈ vcut vw M p₁.2) (hp₂ : p₂.1 ∈ vcut vw M p₂.2)
    (heq : vL hN p₁ = vL hN p₂) : p₁ = p₂ := by
  have h1 := (vL_lt_vR hN hp₁).2; have h2 := (vL_lt_vR hN hp₂).2
  have hReq : vR p₁ = vR p₂ := by rw [← h1, heq, h2]
  by_cases hlt₁ : p₁.2.val + 1 < N <;> by_cases hlt₂ : p₂.2.val + 1 < N
  · simp only [vL, hlt₁, hlt₂, ↓reduceIte] at heq; exact (evenGridEquiv m N).injective heq
  · exfalso
    have hN3 : 3 ≤ N := by
      unfold vcut at hp₂; split_ifs at hp₂ with hc
      · exact (hc.resolve_left hlt₂).2
      · exact absurd hp₂ (Finset.notMem_empty _)
    simp only [vL, hlt₁, hlt₂, ↓reduceIte] at heq
    have hp12 : p₁.2.val = 0 := congrArg (fun q : Fin (2 * m) × Fin N ↦ q.2.val)
      ((evenGridEquiv m N).injective heq)
    simp only [vR, hlt₁, hlt₂, ↓reduceDIte] at hReq
    have hR2 := congrArg (fun q : Fin (2 * m) × Fin N ↦ q.2.val)
      ((evenGridEquiv m N).injective hReq)
    dsimp at hR2; omega
  · exfalso
    have hN3 : 3 ≤ N := by
      unfold vcut at hp₁; split_ifs at hp₁ with hc
      · exact (hc.resolve_left hlt₁).2
      · exact absurd hp₁ (Finset.notMem_empty _)
    simp only [vL, hlt₁, hlt₂, ↓reduceIte] at heq
    have hp22 : 0 = p₂.2.val := congrArg (fun q : Fin (2 * m) × Fin N ↦ q.2.val)
      ((evenGridEquiv m N).injective heq)
    simp only [vR, hlt₁, hlt₂, ↓reduceDIte] at hReq
    have hR2 := congrArg (fun q : Fin (2 * m) × Fin N ↦ q.2.val)
      ((evenGridEquiv m N).injective hReq)
    dsimp at hR2; omega
  · simp only [vR, hlt₁, hlt₂, ↓reduceDIte] at hReq; exact (evenGridEquiv m N).injective hReq

private lemma exists_vset_of_vert_lt {m N : ℕ} {hw vw : Bool} (hN : 0 < N)
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M)
    {u : Fin (2 * (m * N))} (hlt : u < M.val u)
    (hvert : ((evenGridEquiv m N).symm u).2 ≠ ((evenGridEquiv m N).symm (M.val u)).2) :
    ∃ p : Fin (2 * m) × Fin N, p.1 ∈ vcut vw M p.2 ∧ vL hN p = u := by
  rcases lattice_edge_lt_cases hM hlt with ⟨h2, _⟩ | ⟨h1, h2 | ⟨hvw, hN3, h0, hN1⟩⟩
  · exact absurd h2 hvert
  · refine ⟨(((evenGridEquiv m N).symm u).1, ((evenGridEquiv m N).symm u).2), ?_, ?_⟩
    · have hlt2 : ((evenGridEquiv m N).symm u).2.val + 1 < N := by
        rw [h2]; exact ((evenGridEquiv m N).symm (M.val u)).2.isLt
      have hfn : finNext ((evenGridEquiv m N).symm u).2 =
          ((evenGridEquiv m N).symm (M.val u)).2 :=
        Fin.ext (by
          rw [finNext_val, h2, Nat.mod_eq_of_lt ((evenGridEquiv m N).symm (M.val u)).2.isLt])
      simp only [vcut, hlt2, true_or, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.eta, Equiv.apply_symm_apply, hfn]
      rw [h1, Prod.mk.eta, Equiv.apply_symm_apply]
    · have hlt2 : ((evenGridEquiv m N).symm u).2.val + 1 < N := by
        rw [h2]; exact ((evenGridEquiv m N).symm (M.val u)).2.isLt
      simp [vL, hlt2]
  · refine ⟨(((evenGridEquiv m N).symm u).1, ((evenGridEquiv m N).symm (M.val u)).2), ?_, ?_⟩
    · have hfn : finNext ((evenGridEquiv m N).symm (M.val u)).2 =
          ((evenGridEquiv m N).symm u).2 :=
        Fin.ext (by rw [finNext_val, hN1, Nat.mod_self, h0])
      simp only [vcut, hvw, hN3, and_self, or_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and, hfn]
      rw [h1, Prod.mk.eta, Equiv.apply_symm_apply, M.apply_apply, ← h1, Prod.mk.eta,
        Equiv.apply_symm_apply]
    · have hnot : ¬(((evenGridEquiv m N).symm (M.val u)).2.val + 1 < N) := by omega
      simp only [vL, hnot, ↓reduceIte]
      apply (evenGridEquiv m N).symm.injective
      rw [Equiv.symm_apply_apply]; exact Prod.ext rfl (Fin.ext h0.symm)

/-- In each column `j` of `G(2m, N)`, the number of vertices matched outside column `j` is even. -/
lemma col_T_even {m N : ℕ} (M : PerfectMatching (Fin (2 * (m * N)))) (j : Fin N) :
    Even (Finset.univ.filter fun i : Fin (2 * m) ↦
      ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 ≠ j).card := by
  let S : Finset (Fin (2 * (m * N))) :=
    Finset.univ.filter fun u ↦ ((evenGridEquiv m N).symm u).2 = j
  let S_in := S.filter fun u ↦ ((evenGridEquiv m N).symm (M.val u)).2 = j
  let S_out := S.filter fun u ↦ ((evenGridEquiv m N).symm (M.val u)).2 ≠ j
  have hScard : S.card = 2 * m := by
    refine (Finset.card_bij (fun u _ ↦ ((evenGridEquiv m N).symm u).1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u₁ hu₁ u₂ hu₂ h1 ↦ (evenGridEquiv m N).symm.injective (Prod.ext h1
        ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm)))
      (fun i _ ↦ ⟨evenGridEquiv m N (i, j), by simp [S], by simp⟩)).trans (by simp)
  have hSin_even : Even S_in.card := M.prop.even_card_of_mapsTo fun u hu ↦ by
    simp only [S_in, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.2, by rw [M.apply_apply]; exact hu.1⟩
  have hSout_even : Even S_out.card := by
    have htot : S_in.card + S_out.card = 2 * m := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
        Finset.filter_union_filter_not_eq, hScard]
    obtain ⟨a, ha⟩ := hSin_even; exact ⟨m - a, by omega⟩
  have hbij : S_out.card = (Finset.univ.filter fun i : Fin (2 * m) ↦
      ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 ≠ j).card :=
    Finset.card_bij (fun u _ ↦ ((evenGridEquiv m N).symm u).1)
      (fun u hu ↦ by
        simp only [S_out, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hu_eq : evenGridEquiv m N (((evenGridEquiv m N).symm u).1, j) = u := by
          rw [← hu.1]; exact (evenGridEquiv m N).apply_symm_apply u
        rw [hu_eq]; exact hu.2)
      (fun u₁ hu₁ u₂ hu₂ h1 ↦ (evenGridEquiv m N).symm.injective (Prod.ext h1
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2.symm)))
      (fun i hi ↦ ⟨evenGridEquiv m N (i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          (Finset.mem_filter.mp hi).2⟩, by simp⟩)
  rwa [← hbij]

/-- Adjacent vertical cuts `vcut vw M (finPrev j)` and `vcut vw M j` are disjoint. -/
lemma vcut_disjoint {m N : ℕ} {vw : Bool}
    (M : PerfectMatching (Fin (2 * (m * N)))) (j : Fin N) :
    Disjoint (vcut vw M (finPrev j)) (vcut vw M j) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  unfold vcut at h1 h2; split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
  · have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    rw [finNext_finPrev] at hm1
    have heq : evenGridEquiv m N (i, finPrev j) = evenGridEquiv m N (i, finNext j) := by
      rw [← hm2, ← hm1, M.apply_apply]
    have hj := congrArg (fun p : Fin (2 * m) × Fin N ↦ p.2.val) ((evenGridEquiv m N).injective heq)
    dsimp [finPrev] at hj; simp only [finNext_val] at hj
    have hN3 : 3 ≤ N := by
      rcases hc1 with hlt1 | ⟨_, h3⟩
      · rcases hc2 with hlt2 | ⟨_, h3⟩
        · have hjlt := j.isLt; dsimp [finPrev] at hlt1
          by_cases h0 : j.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hlt1; omega
          · omega
        · exact h3
      · exact h3
    have hjlt := j.isLt
    by_cases h0 : j.val = 0
    · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hj
      omega
    · rw [show j.val + N - 1 = (j.val - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hj
      by_cases hlast : j.val + 1 < N
      · rw [Nat.mod_eq_of_lt hlast] at hj; omega
      · rw [show j.val + 1 = N by omega, Nat.mod_self] at hj; omega
  · exact Finset.notMem_empty _ h2
  · exact Finset.notMem_empty _ h1
  · exact Finset.notMem_empty _ h1

/-- The union of adjacent vertical cuts at column `j` equals the set of rows matched outside `j`. -/
lemma vcut_union_eq {m N : ℕ} {hw vw : Bool}
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M) (j : Fin N) :
    vcut vw M (finPrev j) ∪ vcut vw M j =
      Finset.univ.filter fun i : Fin (2 * m) ↦
        ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 ≠ j := by
  ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpos : 0 < N := j.pos; have hjlt := j.isLt
  constructor
  · rintro (h | h)
    · unfold vcut at h; split_ifs at h with hc
      · have hm := (Finset.mem_filter.mp h).2; rw [finNext_finPrev] at hm
        rw [← hm, M.apply_apply, Equiv.symm_apply_apply]; dsimp
        intro heq; have hv := congrArg Fin.val heq; simp only [finPrev] at hv
        by_cases h0 : j.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv
          have hN2 : 2 ≤ N := by
            rcases hc with hlt1 | ⟨_, h3⟩
            · dsimp [finPrev] at hlt1; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hlt1
              omega
            · omega
          omega
        · rw [show j.val + N - 1 = (j.val - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
      · exact absurd h (Finset.notMem_empty _)
    · unfold vcut at h; split_ifs at h with hc
      · have hm := (Finset.mem_filter.mp h).2
        rw [hm, Equiv.symm_apply_apply]; dsimp
        intro heq; have hv := congrArg Fin.val heq; rw [finNext_val] at hv
        have hN2 : 2 ≤ N := by rcases hc with hlt | ⟨_, h3⟩ <;> omega
        by_cases hlt : j.val + 1 < N
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show j.val + 1 = N by omega, Nat.mod_self] at hv; omega
      · exact absurd h (Finset.notMem_empty _)
  · intro hne
    rcases lattice_edge_cases hM (evenGridEquiv m N (i, j)) with ⟨h2, _⟩ | ⟨h1, h2⟩
    · simp only [Equiv.symm_apply_apply] at h2; exact absurd h2.symm hne
    · simp only [Equiv.symm_apply_apply] at h1 h2
      have hMeq : M.val (evenGridEquiv m N (i, j)) = evenGridEquiv m N
          (i, ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2) := by
        apply (evenGridEquiv m N).symm.injective
        rw [Equiv.symm_apply_apply]; exact Prod.ext h1.symm rfl
      rcases h2 with h | h | ⟨hvw, hN3, ⟨hlast, h0⟩ | ⟨hlast, h0⟩⟩
      · right
        have hlt : j.val + 1 < N := by
          rw [h]; exact ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2.isLt
        have hfn : finNext j =
            ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 :=
          Fin.ext (by rw [finNext_val, h, Nat.mod_eq_of_lt (by omega)])
        simp only [vcut, hlt, true_or, ↓reduceIte, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hfn]; exact hMeq⟩
      · left
        have hpv : finPrev j =
            ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 :=
          Fin.ext (by
            simp only [finPrev]
            rw [show j.val + N - 1 = ((evenGridEquiv m N).symm
              (M.val (evenGridEquiv m N (i, j)))).2.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        have hlt : (finPrev j).val + 1 < N := by rw [hpv]; omega
        simp only [vcut, hlt, true_or, ↓reduceIte, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [finNext_finPrev, hpv, ← hMeq, M.apply_apply]⟩
      · right
        have hfn : finNext j =
            ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 :=
          Fin.ext (by rw [finNext_val, hlast, Nat.mod_self, h0])
        simp only [vcut, hvw, hN3, and_self, or_true, ↓reduceIte, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hfn]; exact hMeq⟩
      · left
        have hpv : finPrev j =
            ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 :=
          Fin.ext (by
            simp only [finPrev, h0, zero_add]
            rw [Nat.mod_eq_of_lt (show N - 1 < N by omega)]; omega)
        simp only [vcut, hvw, hN3, and_self, or_true, ↓reduceIte, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [finNext_finPrev, hpv, ← hMeq, M.apply_apply]⟩

/-! ### 2. Lemma L1: Product of Lattice Kasteleyn Signs Along a Matching -/

/-- **Lemma L1**: the product of `latticeSignMatrix` entries along a lattice matching `M` equals
`(-1)^(h + v + ∑ j, ∑ i ∈ vcut vw M j, (i + 1)) * s₁^h * s₂^v`. -/
lemma matchingWeight_latticeSignMatrix {m N : ℕ} {hw vw : Bool} (hN : 0 < N) (s₁ s₂ : ℤ)
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M) :
    matchingWeight (latticeSignMatrix m N hw vw s₁ s₂) M =
      (-1 : ℤ) ^ (horizWrapCount M + vertWrapCount M +
        ∑ j : Fin N, ∑ i ∈ vcut vw M j, (i.val + 1)) *
        s₁ ^ horizWrapCount M * s₂ ^ vertWrapCount M := by
  let L := Finset.univ.filter fun u : Fin (2 * (m * N)) ↦ u < M.val u
  let LH := L.filter fun u ↦ ((evenGridEquiv m N).symm u).2 =
    ((evenGridEquiv m N).symm (M.val u)).2
  let LV := L.filter fun u ↦ ((evenGridEquiv m N).symm u).2 ≠
    ((evenGridEquiv m N).symm (M.val u)).2
  have hsplitL : matchingWeight (latticeSignMatrix m N hw vw s₁ s₂) M =
      (∏ u ∈ LH, latticeSignMatrix m N hw vw s₁ s₂ u (M.val u)) *
        ∏ u ∈ LV, latticeSignMatrix m N hw vw s₁ s₂ u (M.val u) := by
    rw [matchingWeight_def, ← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      Finset.filter_union_filter_not_eq]
  rw [hsplitL]
  have hLH : ∏ u ∈ LH, latticeSignMatrix m N hw vw s₁ s₂ u (M.val u) =
      (-1 : ℤ) ^ horizWrapCount M * s₁ ^ horizWrapCount M := by
    let LHw := LH.filter fun u ↦
      ((evenGridEquiv m N).symm u).1.val + 1 ≠ ((evenGridEquiv m N).symm (M.val u)).1.val
    have hsub : ∏ u ∈ LH, latticeSignMatrix m N hw vw s₁ s₂ u (M.val u) =
        ∏ u ∈ LHw, latticeSignMatrix m N hw vw s₁ s₂ u (M.val u) := by
      symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun u hu hnot ↦ ?_
      have h2 := (Finset.mem_filter.mp hu).2
      have h1 : ((evenGridEquiv m N).symm u).1.val + 1 =
          ((evenGridEquiv m N).symm (M.val u)).1.val :=
        not_not.mp fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)
      simp [latticeSignMatrix_apply, latticeKasteleynSign_def, lineSign_def, h2, h1]
    rw [hsub]
    have hval : ∀ u ∈ LHw, latticeSignMatrix m N hw vw s₁ s₂ u (M.val u) = -s₁ := fun u hu ↦ by
      obtain ⟨huLH, hne1⟩ := Finset.mem_filter.mp hu
      obtain ⟨huL, h2⟩ := Finset.mem_filter.mp huLH
      have hlt := (Finset.mem_filter.mp huL).2
      rcases lattice_edge_lt_cases hM hlt with ⟨_, h1 | ⟨hhw, hm3, h0, h2m⟩⟩ | ⟨h1, _⟩
      · exact absurd h1 hne1
      · simp only [latticeSignMatrix_apply, latticeKasteleynSign_def, h2, ↓reduceIte,
          lineSign_def, hhw, Bool.true_and, decide_eq_true_eq]
        split_ifs <;> omega
      · exact absurd h2 (by
          rcases (evenGridEquiv_symm_lt_iff u (M.val u)).mp hlt with hlt2 | ⟨_, hlt1⟩
          · exact ne_of_lt hlt2
          · exact absurd h1 (ne_of_lt hlt1))
    have hLHw_card : LHw.card = horizWrapCount M := by
      rw [horizWrapCount_eq_sum_hwAt hM]
      refine Finset.card_bij (fun u _ ↦ ((evenGridEquiv m N).symm u).2)
        (fun u hu ↦ by
          obtain ⟨huLH, hne1⟩ := Finset.mem_filter.mp hu
          obtain ⟨huL, h2⟩ := Finset.mem_filter.mp huLH
          have hlt := (Finset.mem_filter.mp huL).2
          rcases lattice_edge_lt_cases hM hlt with ⟨_, h1 | ⟨hhw, hm3, h0, h2m⟩⟩ | ⟨h1, _⟩
          · exact absurd h1 hne1
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwAt, hm3, ↓reduceDIte,
              hhw, Bool.true_and, decide_eq_true_eq]
            have hu_eq : evenGridEquiv m N (⟨0, by omega⟩, ((evenGridEquiv m N).symm u).2) = u := by
              apply (evenGridEquiv m N).symm.injective
              rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext h0.symm) rfl
            rw [hu_eq]; apply (evenGridEquiv m N).symm.injective
            rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext (by dsimp; omega)) h2.symm
          · exact absurd h2 (by
              rcases (evenGridEquiv_symm_lt_iff u (M.val u)).mp hlt with hlt2 | ⟨_, hlt1⟩
              · exact ne_of_lt hlt2
              · exact absurd h1 (ne_of_lt hlt1)))
        (fun u₁ hu₁ u₂ hu₂ heq ↦ by
          have h0 : ∀ u ∈ LHw, ((evenGridEquiv m N).symm u).1.val = 0 := fun u hu ↦ by
            obtain ⟨huLH, hne1⟩ := Finset.mem_filter.mp hu
            obtain ⟨huL, h2⟩ := Finset.mem_filter.mp huLH
            rcases lattice_edge_lt_cases hM (Finset.mem_filter.mp huL).2 with
              ⟨_, h1 | ⟨_, _, h0, _⟩⟩ | ⟨h1, _⟩
            · exact absurd h1 hne1
            · exact h0
            · exact absurd h2 (by
                rcases (evenGridEquiv_symm_lt_iff u (M.val u)).mp
                  (Finset.mem_filter.mp huL).2 with hlt2 | ⟨_, hlt1⟩
                · exact ne_of_lt hlt2
                · exact absurd h1 (ne_of_lt hlt1))
          exact (evenGridEquiv m N).symm.injective
            (Prod.ext (Fin.ext (by rw [h0 u₁ hu₁, h0 u₂ hu₂])) heq))
        (fun j hj ↦ by
          have hj' := (Finset.mem_filter.mp hj).2
          unfold hwAt at hj'; split_ifs at hj' with hm3
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
          refine ⟨evenGridEquiv m N (⟨0, by omega⟩, j), ?_, by simp⟩
          simp only [LHw, LH, L, Finset.mem_filter, Finset.mem_univ, true_and, hj'.2,
            Equiv.symm_apply_apply]
          exact ⟨⟨(evenGridEquiv_lt_iff _ _).mpr
            (Or.inr ⟨rfl, Fin.mk_lt_mk.mpr (by omega)⟩), trivial⟩, by omega⟩)
    rw [Finset.prod_congr rfl hval, Finset.prod_const, hLHw_card,
      show (-s₁ : ℤ) = (-1 : ℤ) * s₁ by ring, mul_pow]
  let Vset : Finset (Fin (2 * m) × Fin N) := Finset.univ.filter fun p ↦ p.1 ∈ vcut vw M p.2
  have hLV : ∏ u ∈ LV, latticeSignMatrix m N hw vw s₁ s₂ u (M.val u) =
      (-1 : ℤ) ^ (vertWrapCount M + ∑ j : Fin N, ∑ i ∈ vcut vw M j, (i.val + 1)) *
        s₂ ^ vertWrapCount M := by
    have hbij : ∏ u ∈ LV, latticeSignMatrix m N hw vw s₁ s₂ u (M.val u) =
        ∏ p ∈ Vset, ((-1 : ℤ) ^ (p.1.val + 1) * if p.2.val + 1 < N then 1 else -s₂) := by
      symm; refine Finset.prod_bij (fun p _ ↦ vL hN p)
        (fun p hp ↦ by
          have hp' := (Finset.mem_filter.mp hp).2
          have ⟨hlt, hMeq⟩ := vL_lt_vR hN hp'
          simp only [LV, L, Finset.mem_filter, Finset.mem_univ, true_and, hMeq]
          refine ⟨hlt, ?_⟩
          by_cases hlt2 : p.2.val + 1 < N
          · simp [vL, vR, hlt2, Fin.ext_iff]
          · have hN3 : 3 ≤ N := by
              unfold vcut at hp'; split_ifs at hp' with hc
              · exact (hc.resolve_left hlt2).2
              · exact absurd hp' (Finset.notMem_empty _)
            simp only [vL, vR, hlt2, ↓reduceIte, ↓reduceDIte, Equiv.symm_apply_apply, ne_eq,
              Fin.ext_iff]
            omega)
        (fun p₁ hp₁ p₂ hp₂ heq ↦
          vL_injOn_vset hN (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 heq)
        (fun u hu ↦ by
          obtain ⟨huL, hne2⟩ := Finset.mem_filter.mp hu
          obtain ⟨p, hp, hvL⟩ := exists_vset_of_vert_lt hN hM (Finset.mem_filter.mp huL).2 hne2
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, hvL⟩)
        (fun p hp ↦ by
          have hp' := (Finset.mem_filter.mp hp).2
          rw [(vL_lt_vR hN hp').2]
          by_cases hlt2 : p.2.val + 1 < N
          · simp [vL, vR, hlt2, latticeSignMatrix_apply, latticeKasteleynSign_def, lineSign_def,
              Fin.ext_iff]
          · have hcond : vw = true ∧ 3 ≤ N := by
              unfold vcut at hp'; split_ifs at hp' with hc
              · exact hc.resolve_left hlt2
              · exact absurd hp' (Finset.notMem_empty _)
            have hlast : p.2.val + 1 = N := by omega
            have h0ne : (0 : ℕ) ≠ p.2.val := by omega
            have h1ne : (0 : ℕ) + 1 ≠ p.2.val := by omega
            have hN0 : N ≠ 0 := by omega
            have h0lt : ¬((0 : ℕ) + 1 = N ∧ p.2.val = 0) := by omega
            simp only [vL, vR, hlt2, ↓reduceIte, ↓reduceDIte, latticeSignMatrix_apply,
              latticeKasteleynSign_def, Equiv.symm_apply_apply, lineSign_def, hcond.1,
              hcond.2, decide_true, Bool.true_and, Fin.ext_iff]
            simp only [h0ne, h1ne, hlast, hN0, h0lt, and_true, ↓reduceIte])
    rw [hbij, Finset.prod_mul_distrib]
    have hrow : ∏ p ∈ Vset, (-1 : ℤ) ^ (p.1.val + 1) =
        (-1 : ℤ) ^ ∑ j : Fin N, ∑ i ∈ vcut vw M j, (i.val + 1) := by
      have hsum : ∑ p ∈ Vset, (p.1.val + 1) = ∑ j : Fin N, ∑ i ∈ vcut vw M j, (i.val + 1) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only; rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [Finset.prod_pow_eq_pow_sum, hsum]
    have hwrap : ∏ p ∈ Vset, (if p.2.val + 1 < N then (1 : ℤ) else -s₂) =
        (-1 : ℤ) ^ vertWrapCount M * s₂ ^ vertWrapCount M := by
      let Vw := Vset.filter fun p ↦ ¬(p.2.val + 1 < N)
      have hsub : ∏ p ∈ Vset, (if p.2.val + 1 < N then (1 : ℤ) else -s₂) = ∏ _p ∈ Vw, (-s₂) := by
        rw [← Finset.prod_subset (Finset.filter_subset (fun p : Fin (2 * m) × Fin N ↦
            ¬(p.2.val + 1 < N)) Vset)]
        · exact Finset.prod_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
        · intro p hp hnot
          have hlt : p.2.val + 1 < N := not_not.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
          simp [hlt]
      rw [hsub, Finset.prod_const, show (-s₂ : ℤ) = (-1 : ℤ) * s₂ by ring, mul_pow,
        vertWrapCount_eq_vcut_last hN hM]
      have hcard : Vw.card = (vcut vw M ⟨N - 1, by omega⟩).card :=
        Finset.card_bij (fun p _ ↦ p.1)
          (fun p hp ↦ by
            obtain ⟨hpV, hnot⟩ := Finset.mem_filter.mp hp
            have hlast : p.2 = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [← hlast]; exact (Finset.mem_filter.mp hpV).2)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq (Fin.ext (by
            have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
            omega)))
          (fun i hi ↦ ⟨(i, ⟨N - 1, by omega⟩), by
            simp only [Vw, Vset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hi, by omega⟩, rfl⟩)
      rw [hcard]
    rw [hrow, hwrap, pow_add]; ring
  rw [hLH, hLV, pow_add, pow_add]; ring

/-! ### 3. Lemma L2: Horizontal-Vertical Crossings Are Even -/

/-- **Lemma L2**: the number of crossing pairs between horizontal and vertical dimers in a lattice
matching `M` is always even. -/
lemma even_hv_crossings {m N : ℕ} {hw vw : Bool}
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M) :
    let P := (Finset.univ : Finset (Fin (2 * (m * N)) × Fin (2 * (m * N)))).filter fun p ↦
      p.1 < p.2 ∧ p.2 < M.val p.1 ∧ M.val p.1 < M.val p.2 ∧
        ((((evenGridEquiv m N).symm p.1).2 = ((evenGridEquiv m N).symm (M.val p.1)).2 ∧
          ((evenGridEquiv m N).symm p.2).2 ≠ ((evenGridEquiv m N).symm (M.val p.2)).2) ∨
         (((evenGridEquiv m N).symm p.1).2 ≠ ((evenGridEquiv m N).symm (M.val p.1)).2 ∧
          ((evenGridEquiv m N).symm p.2).2 = ((evenGridEquiv m N).symm (M.val p.2)).2))
    Even P.card := by
  intro P
  let hcol : Fin (2 * (m * N)) × Fin (2 * (m * N)) → Fin N := fun p ↦
    if ((evenGridEquiv m N).symm p.1).2 = ((evenGridEquiv m N).symm (M.val p.1)).2 then
      ((evenGridEquiv m N).symm p.1).2
    else ((evenGridEquiv m N).symm p.2).2
  have hpart : P.card = ∑ j : Fin N, (P.filter fun p ↦ hcol p = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hpart]; refine Finset.even_sum _ fun j _ ↦ ?_
  have hno_nonwrap : ∀ u w : Fin (2 * (m * N)), u < w → w < M.val u →
      ((evenGridEquiv m N).symm u).2 = ((evenGridEquiv m N).symm (M.val u)).2 →
      hw = true ∧ 3 ≤ 2 * m ∧ ((evenGridEquiv m N).symm u).1.val = 0 ∧
        ((evenGridEquiv m N).symm (M.val u)).1.val + 1 = 2 * m := fun u w huw hwM h2 ↦ by
    rcases lattice_edge_lt_cases hM (lt_trans huw hwM) with ⟨_, h1 | ⟨hhw, hm3, h0, h2m⟩⟩ | ⟨h1, _⟩
    · exfalso
      have h1' := (evenGridEquiv_symm_lt_iff u w).mp huw
      have h2' := (evenGridEquiv_symm_lt_iff w (M.val u)).mp hwM
      rcases h1' with hlt2 | ⟨heq2, hlt1⟩ <;> rcases h2' with hlt2' | ⟨heq2', hlt1'⟩
      · exact absurd h2 (ne_of_lt (lt_trans hlt2 hlt2'))
      · rw [heq2'] at hlt2; exact absurd h2 (ne_of_lt hlt2)
      · rw [← heq2] at hlt2'; exact absurd h2 (ne_of_lt hlt2')
      · have : ((evenGridEquiv m N).symm u).1.val < ((evenGridEquiv m N).symm w).1.val := hlt1
        have : ((evenGridEquiv m N).symm w).1.val <
            ((evenGridEquiv m N).symm (M.val u)).1.val := hlt1'
        omega
    · exact ⟨hhw, hm3, h0, h2m⟩
    · exact absurd h2 (by
        rcases (evenGridEquiv_symm_lt_iff u (M.val u)).mp (lt_trans huw hwM) with hlt2 | ⟨_, hlt1⟩
        · exact ne_of_lt hlt2
        · exact absurd h1 (ne_of_lt hlt1))
  by_cases hhw : hwAt hw M j = true
  · have hm3 : 3 ≤ 2 * m := by
      unfold hwAt at hhw; split_ifs at hhw with h
      exact h
    have hhw' : hw = true ∧ M.val (evenGridEquiv m N (⟨0, by omega⟩, j)) =
        evenGridEquiv m N (⟨2 * m - 1, by omega⟩, j) := by
      unfold hwAt at hhw; simp only [hm3, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hhw
      exact hhw
    let wL := evenGridEquiv m N (⟨0, by omega⟩, j)
    let wR := evenGridEquiv m N (⟨2 * m - 1, by omega⟩, j)
    have hMwL : M.val wL = wR := hhw'.2
    have hbetween : ∀ z : Fin (2 * (m * N)), wL < z → z < wR →
        ((evenGridEquiv m N).symm z).2 = j := fun z h1 h2 ↦ by
      have ha := (evenGridEquiv_symm_lt_iff wL z).mp h1
      have hb := (evenGridEquiv_symm_lt_iff z wR).mp h2
      simp only [wL, wR, Equiv.symm_apply_apply] at ha hb
      rcases ha with ha | ⟨ha, _⟩ <;> rcases hb with hb | ⟨hb, _⟩
      · exact absurd (lt_trans ha hb) (lt_irrefl _)
      · exact absurd (hb ▸ ha) (lt_irrefl _)
      · exact absurd (ha.symm ▸ hb) (lt_irrefl _)
      · exact hb
    have hclass : ∀ p ∈ P.filter (fun p ↦ hcol p = j),
        (p.1 = wL ∧ ((evenGridEquiv m N).symm p.2).2 = j ∧
          j < ((evenGridEquiv m N).symm (M.val p.2)).2) ∨
        (p.2 = wL ∧ ((evenGridEquiv m N).symm (M.val p.1)).2 = j ∧
          ((evenGridEquiv m N).symm p.1).2 < j) := fun p hp ↦ by
      obtain ⟨hpP, hjcol⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, h12, h2M1, hM1M2, hor⟩ := Finset.mem_filter.mp hpP
      rcases hor with ⟨h1H, _⟩ | ⟨h1V, h2H⟩
      · left
        have hj1 : ((evenGridEquiv m N).symm p.1).2 = j := by simpa [hcol, h1H] using hjcol
        have ⟨_, _, h0, _⟩ := hno_nonwrap p.1 p.2 h12 h2M1 h1H
        have hp1 : p.1 = wL := (evenGridEquiv m N).symm.injective (by
          rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext h0) hj1)
        have h12' : wL < p.2 := hp1 ▸ h12
        have h2R : p.2 < wR := hMwL ▸ (hp1 ▸ h2M1)
        have hRM2 : wR < M.val p.2 := hMwL ▸ (hp1 ▸ hM1M2)
        have hM2gt : j < ((evenGridEquiv m N).symm (M.val p.2)).2 := by
          have hc := (evenGridEquiv_symm_lt_iff wR (M.val p.2)).mp hRM2
          simp only [wR, Equiv.symm_apply_apply] at hc
          rcases hc with hc | ⟨_, hc⟩
          · exact hc
          · have := ((evenGridEquiv m N).symm (M.val p.2)).1.isLt
            have : 2 * m - 1 < ((evenGridEquiv m N).symm (M.val p.2)).1.val := hc; omega
        exact ⟨hp1, hbetween p.2 h12' h2R, hM2gt⟩
      · right
        have hj2 : ((evenGridEquiv m N).symm p.2).2 = j := by simpa [hcol, h1V] using hjcol
        have ⟨_, _, h0, _⟩ := hno_nonwrap p.2 (M.val p.1) h2M1 hM1M2 h2H
        have hp2 : p.2 = wL := (evenGridEquiv m N).symm.injective (by
          rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext h0) hj2)
        have h1L : p.1 < wL := hp2 ▸ h12
        have hLM1 : wL < M.val p.1 := hp2 ▸ h2M1
        have hM1R : M.val p.1 < wR := hMwL ▸ (hp2 ▸ hM1M2)
        have hp1lt : ((evenGridEquiv m N).symm p.1).2 < j := by
          have hc := (evenGridEquiv_symm_lt_iff p.1 wL).mp h1L
          simp only [wL, Equiv.symm_apply_apply] at hc
          rcases hc with hc | ⟨_, hc⟩
          · exact hc
          · have : ((evenGridEquiv m N).symm p.1).1.val < 0 := hc; omega
        exact ⟨hp2, hbetween (M.val p.1) hLM1 hM1R, hp1lt⟩
    let Tj := Finset.univ.filter fun i : Fin (2 * m) ↦
      ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 ≠ j
    have hcard : (P.filter fun p ↦ hcol p = j).card = Tj.card :=
      Finset.card_bij
        (fun p _ ↦ if p.1 = wL then ((evenGridEquiv m N).symm p.2).1
          else ((evenGridEquiv m N).symm (M.val p.1)).1)
        (fun p hp ↦ by
          simp only [Tj, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hclass p hp with ⟨hp1, hp2col, hgt⟩ | ⟨_hp2, hM1col, hlt⟩
          · simp only [hp1, ↓reduceIte]
            have heq : evenGridEquiv m N (((evenGridEquiv m N).symm p.2).1, j) = p.2 := by
              rw [← hp2col]; exact (evenGridEquiv m N).apply_symm_apply p.2
            rw [heq]; exact ne_of_gt hgt
          · have hne : p.1 ≠ wL := fun h ↦ by rw [h] at hlt; simp [wL] at hlt
            simp only [hne, ↓reduceIte]
            have heq : evenGridEquiv m N (((evenGridEquiv m N).symm (M.val p.1)).1, j) =
                M.val p.1 := by
              rw [← hM1col]; exact (evenGridEquiv m N).apply_symm_apply (M.val p.1)
            rw [heq, M.apply_apply]; exact ne_of_lt hlt)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          rcases hclass p₁ hp₁ with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;>
            rcases hclass p₂ hp₂ with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩
          · simp only [h1a, h2a, ↓reduceIte] at heq
            exact Prod.ext (h1a.trans h2a.symm)
              ((evenGridEquiv m N).symm.injective (Prod.ext heq (h1b.trans h2b.symm)))
          · exfalso
            have hne2 : p₂.1 ≠ wL := fun h ↦ by rw [h] at h2c; simp [wL] at h2c
            simp only [h1a, hne2, ↓reduceIte] at heq
            have hsame : p₁.2 = M.val p₂.1 :=
              (evenGridEquiv m N).symm.injective (Prod.ext heq (h1b.trans h2b.symm))
            have hM : M.val p₁.2 = p₂.1 := by rw [hsame, M.apply_apply]
            rw [hM] at h1c; exact lt_asymm h1c h2c
          · exfalso
            have hne1 : p₁.1 ≠ wL := fun h ↦ by rw [h] at h1c; simp [wL] at h1c
            simp only [hne1, h2a, ↓reduceIte] at heq
            have hsame : M.val p₁.1 = p₂.2 :=
              (evenGridEquiv m N).symm.injective (Prod.ext heq (h1b.trans h2b.symm))
            have hM : p₁.1 = M.val p₂.2 := by rw [← hsame, M.apply_apply]
            rw [hM] at h1c; exact lt_asymm h1c h2c
          · have hne1 : p₁.1 ≠ wL := fun h ↦ by rw [h] at h1c; simp [wL] at h1c
            have hne2 : p₂.1 ≠ wL := fun h ↦ by rw [h] at h2c; simp [wL] at h2c
            simp only [hne1, hne2, ↓reduceIte] at heq
            have hM : M.val p₁.1 = M.val p₂.1 :=
              (evenGridEquiv m N).symm.injective (Prod.ext heq (h1b.trans h2b.symm))
            exact Prod.ext (M.val.injective hM) (h1a.trans h2a.symm))
        (fun i hi ↦ by
          have hne : ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 ≠ j :=
            (Finset.mem_filter.mp hi).2
          have hi0 : 0 < i.val := by
            by_contra h0; have hi0' : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi0'] at hne; change ((evenGridEquiv m N).symm (M.val wL)).2 ≠ j at hne
            rw [hMwL] at hne; simp [wR] at hne
          have hi2m : i.val < 2 * m - 1 := by
            by_contra hlast; have hil : i = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hil] at hne; change ((evenGridEquiv m N).symm (M.val wR)).2 ≠ j at hne
            rw [← hMwL, M.apply_apply] at hne; simp [wL] at hne
          have hltL : wL < evenGridEquiv m N (i, j) :=
            (evenGridEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hi0⟩)
          have hltR : evenGridEquiv m N (i, j) < wR :=
            (evenGridEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hi2m⟩)
          rcases lt_or_gt_of_ne hne with hltj | hgtj
          · let u := M.val (evenGridEquiv m N (i, j))
            have huwL : u < wL :=
              (evenGridEquiv_symm_lt_iff u wL).mpr (Or.inl (by simpa [wL] using hltj))
            have hMu : M.val u = evenGridEquiv m N (i, j) := M.apply_apply _
            have h1V : ((evenGridEquiv m N).symm u).2 ≠ j := ne_of_lt hltj
            have h1V' : ((evenGridEquiv m N).symm u).2 ≠
                ((evenGridEquiv m N).symm (M.val u)).2 := by
              rw [hMu, Equiv.symm_apply_apply]; exact h1V
            refine ⟨(u, wL), ?_, ?_⟩
            · refine Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huwL, ?_, ?_, ?_⟩, ?_⟩
              · rw [hMu]; exact hltL
              · rw [hMu, hMwL]; exact hltR
              · exact Or.inr ⟨h1V', by rw [hMwL]; simp [wL, wR]⟩
              · simp [hcol, h1V', wL]
            · have hne_u : u ≠ wL := ne_of_lt huwL
              simp [hne_u, hMu]
          · refine ⟨(wL, evenGridEquiv m N (i, j)), ?_, by simp⟩
            have hRlt : wR < M.val (evenGridEquiv m N (i, j)) :=
              (evenGridEquiv_symm_lt_iff wR _).mpr (Or.inl (by simpa [wR] using hgtj))
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hMwL]
            refine ⟨⟨hltL, hltR, hRlt, Or.inl ⟨by simp [wL, wR], by simpa using hne.symm⟩⟩, ?_⟩
            simp [hcol, wL])
    rw [hcard]; exact col_T_even M j
  · have hemp : P.filter (fun p ↦ hcol p = j) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun p hp hjcol ↦ ?_
      obtain ⟨_, h12, h2M1, hM1M2, hor⟩ := Finset.mem_filter.mp hp
      have hwrap : ∀ u w : Fin (2 * (m * N)), u < w → w < M.val u →
          ((evenGridEquiv m N).symm u).2 = ((evenGridEquiv m N).symm (M.val u)).2 →
          ((evenGridEquiv m N).symm u).2 = j → False := fun u w huw hwM h2 hu2 ↦ by
        obtain ⟨hhw', hm3, h0, h2m⟩ := hno_nonwrap u w huw hwM h2
        apply hhw
        simp only [hwAt, hm3, ↓reduceDIte, hhw', Bool.true_and, decide_eq_true_eq]
        have hu_eq : evenGridEquiv m N (⟨0, by omega⟩, j) = u := by
          apply (evenGridEquiv m N).symm.injective
          rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext h0.symm) hu2.symm
        rw [hu_eq]; apply (evenGridEquiv m N).symm.injective
        rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext (by dsimp; omega)) (h2.symm.trans hu2)
      rcases hor with ⟨h1H, _⟩ | ⟨h1V, h2H⟩
      · exact hwrap p.1 p.2 h12 h2M1 h1H (by simpa [hcol, h1H] using hjcol)
      · exact hwrap p.2 (M.val p.1) h2M1 hM1M2 h2H (by simpa [hcol, h1V] using hjcol)
    rw [hemp]; simp

/-! ### 4. Lemma L3: Exact Count of Vertical-Vertical Crossings -/

/-- **Lemma L3**: the number of crossing pairs of vertical dimers in a lattice matching `M` equals
the sum of same-cut pairs `∑ j, (vcut vw M j).card.choose 2` plus adjacent-cut inversions. -/
lemma vv_crossings_eq {m N : ℕ} {hw vw : Bool} (hN : 0 < N)
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M) :
    ((Finset.univ : Finset (Fin (2 * (m * N)) × Fin (2 * (m * N)))).filter fun p ↦
      p.1 < p.2 ∧ p.2 < M.val p.1 ∧ M.val p.1 < M.val p.2 ∧
        ((evenGridEquiv m N).symm p.1).2 ≠ ((evenGridEquiv m N).symm (M.val p.1)).2 ∧
        ((evenGridEquiv m N).symm p.2).2 ≠ ((evenGridEquiv m N).symm (M.val p.2)).2).card =
      (∑ j : Fin N, (vcut vw M j).card.choose 2) +
        ∑ j : Fin N, ((vcut vw M j ×ˢ vcut vw M (finNext j)).filter fun r ↦ r.2 < r.1).card := by
  let Vset : Finset (Fin (2 * m) × Fin N) := Finset.univ.filter fun p ↦ p.1 ∈ vcut vw M p.2
  let Q := (Vset ×ˢ Vset).filter fun q ↦
    vL hN q.1 < vL hN q.2 ∧ vL hN q.2 < vR q.1 ∧ vR q.1 < vR q.2
  have hvL_ne_vR_col : ∀ p : Fin (2 * m) × Fin N, p.1 ∈ vcut vw M p.2 →
      ((evenGridEquiv m N).symm (vL hN p)).2 ≠ ((evenGridEquiv m N).symm (vR p)).2 := fun p hp ↦ by
    by_cases hlt : p.2.val + 1 < N
    · simp [vL, vR, hlt, Fin.ext_iff]
    · have hN3 : 3 ≤ N := by
        unfold vcut at hp; split_ifs at hp with hc
        · exact (hc.resolve_left hlt).2
        · exact absurd hp (Finset.notMem_empty _)
      simp only [vL, vR, hlt, ↓reduceIte, ↓reduceDIte, Equiv.symm_apply_apply]
      intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hPVQ : ((Finset.univ : Finset (Fin (2 * (m * N)) × Fin (2 * (m * N)))).filter fun p ↦
      p.1 < p.2 ∧ p.2 < M.val p.1 ∧ M.val p.1 < M.val p.2 ∧
        ((evenGridEquiv m N).symm p.1).2 ≠ ((evenGridEquiv m N).symm (M.val p.1)).2 ∧
        ((evenGridEquiv m N).symm p.2).2 ≠ ((evenGridEquiv m N).symm (M.val p.2)).2).card =
      Q.card := by
    symm; refine Finset.card_bij (fun q _ ↦ (vL hN q.1, vL hN q.2))
      (fun q hq ↦ by
        obtain ⟨hqV, h1, h2, h3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqV
        have hv1 := vL_lt_vR hN (Finset.mem_filter.mp hq1).2
        have hv2 := vL_lt_vR hN (Finset.mem_filter.mp hq2).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv1.2, hv2.2]
        exact ⟨h1, h2, h3, hvL_ne_vR_col _ (Finset.mem_filter.mp hq1).2,
          hvL_ne_vR_col _ (Finset.mem_filter.mp hq2).2⟩)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by
        obtain ⟨hq1a, hq1b⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1
        obtain ⟨hq2a, hq2b⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1
        exact Prod.ext
          (vL_injOn_vset hN (Finset.mem_filter.mp hq1a).2 (Finset.mem_filter.mp hq2a).2
            (congrArg Prod.fst heq))
          (vL_injOn_vset hN (Finset.mem_filter.mp hq1b).2 (Finset.mem_filter.mp hq2b).2
            (congrArg Prod.snd heq)))
      (fun p hp ↦ by
        obtain ⟨_, h12, h2M1, hM1M2, hv1, hv2⟩ := Finset.mem_filter.mp hp
        obtain ⟨q₁, hq₁, heq₁⟩ := exists_vset_of_vert_lt hN hM (lt_trans h12 h2M1) hv1
        obtain ⟨q₂, hq₂, heq₂⟩ := exists_vset_of_vert_lt hN hM (lt_trans h2M1 hM1M2) hv2
        refine ⟨(q₁, q₂), ?_, Prod.ext heq₁ heq₂⟩
        simp only [Q, Vset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        rw [← (vL_lt_vR hN hq₁).2, ← (vL_lt_vR hN hq₂).2, heq₁, heq₂]
        exact ⟨⟨hq₁, hq₂⟩, h12, h2M1, hM1M2⟩)
  rw [hPVQ, ← Finset.filter_union_filter_not_eq (fun q ↦ q.1.2 = q.2.2) Q,
    Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  congr 1
  · have hsame : (Q.filter fun q ↦ q.1.2 = q.2.2).card =
        ∑ j : Fin N, ((vcut vw M j ×ˢ vcut vw M j).filter fun r ↦ r.1 < r.2).card := by
      have hpart : (Q.filter fun q ↦ q.1.2 = q.2.2).card =
          ∑ j : Fin N, ((Q.filter fun q ↦ q.1.2 = q.2.2).filter fun q ↦ q.1.2 = j).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext q; simp
        · intro j₁ _ j₂ _ hne
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      rw [hpart]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.card_bij (fun q _ ↦ (q.1.1, q.2.1))
        (fun q hq ↦ by
          obtain ⟨hq1, hj1⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqQ, hjeq⟩ := Finset.mem_filter.mp hq1
          obtain ⟨hqV, h1, _, _⟩ := Finset.mem_filter.mp hqQ
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hqV
          simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product] at ha hb ⊢
          refine ⟨⟨hj1 ▸ ha, (hj1 ▸ hjeq) ▸ hb⟩, ?_⟩
          by_cases hlt : j.val + 1 < N
          · have h1' : evenGridEquiv m N (q.1.1, j) < evenGridEquiv m N (q.2.1, j) := by
              simpa [vL, hj1, ← hjeq, hlt] using h1
            rcases (evenGridEquiv_lt_iff _ _).mp h1' with hltj | ⟨_, hlti⟩
            · exact absurd hltj (lt_irrefl _)
            · exact hlti
          · have h1' : evenGridEquiv m N (q.1.1, ⟨0, hN⟩) <
                evenGridEquiv m N (q.2.1, ⟨0, hN⟩) := by
              simpa [vL, hj1, ← hjeq, hlt] using h1
            rcases (evenGridEquiv_lt_iff _ _).mp h1' with hltj | ⟨_, hlti⟩
            · exact absurd hltj (lt_irrefl _)
            · exact hlti)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          obtain ⟨hq1a, hj1⟩ := Finset.mem_filter.mp hq₁
          obtain ⟨hq2a, hj2⟩ := Finset.mem_filter.mp hq₂
          have hjeq1 := (Finset.mem_filter.mp hq1a).2
          have hjeq2 := (Finset.mem_filter.mp hq2a).2
          obtain ⟨hf1, hf2⟩ := Prod.mk.inj heq
          exact Prod.ext (Prod.ext hf1 (hj1.trans hj2.symm))
            (Prod.ext hf2 ((hjeq1.symm.trans hj1).trans (hjeq2.symm.trans hj2).symm)))
        (fun r hr ↦ by
          obtain ⟨hrp, hlt⟩ := Finset.mem_filter.mp hr
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hrp
          refine ⟨((r.1, j), (r.2, j)), ?_, rfl⟩
          simp only [Q, Vset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            and_true]
          refine ⟨⟨ha, hb⟩, ?_, ?_, ?_⟩
          · by_cases hjlt : j.val + 1 < N <;>
              (simp only [vL, hjlt, ↓reduceIte]
               exact (evenGridEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hlt⟩))
          · by_cases hjlt : j.val + 1 < N
            · simp only [vL, vR, hjlt, ↓reduceIte, ↓reduceDIte]
              exact (evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.lt_def.mpr (by dsimp; omega)))
            · have hN3 : 3 ≤ N := by
                unfold vcut at ha; split_ifs at ha with hc
                · exact (hc.resolve_left hjlt).2
                · exact absurd ha (Finset.notMem_empty _)
              simp only [vL, vR, hjlt, ↓reduceIte, ↓reduceDIte]
              exact (evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.lt_def.mpr (by dsimp; omega)))
          · by_cases hjlt : j.val + 1 < N <;>
              (simp only [vR, hjlt, ↓reduceDIte]
               exact (evenGridEquiv_lt_iff _ _).mpr (Or.inr ⟨rfl, hlt⟩)))
    rw [hsame]; exact Finset.sum_congr rfl fun j _ ↦ card_lt_pairs_eq_choose_two _
  · let T : Finset (Fin N × Fin (2 * m) × Fin (2 * m)) :=
      Finset.univ.filter fun t ↦
        t.2.1 ∈ vcut vw M t.1 ∧ t.2.2 ∈ vcut vw M (finNext t.1) ∧ t.2.2 < t.2.1
    have hT_N3 : ∀ t ∈ T, 3 ≤ N := fun t ht ↦ by
      obtain ⟨_, ha, hb, _⟩ := Finset.mem_filter.mp ht
      by_contra hlt3
      have h2 : N = 1 ∨ N = 2 := by omega
      rcases h2 with rfl | rfl
      · simp [vcut] at ha
      · have ht1 : t.1.val = 0 ∨ t.1.val = 1 := by omega
        rcases ht1 with h0 | h1
        · have hfn : (finNext t.1).val = 1 := by rw [finNext_val, h0]
          unfold vcut at hb; rw [hfn] at hb; simp at hb
        · unfold vcut at ha; rw [h1] at ha; simp at ha
    have hTcard : T.card =
        ∑ j : Fin N, ((vcut vw M j ×ˢ vcut vw M (finNext j)).filter fun r ↦ r.2 < r.1).card := by
      have hpart : T.card = ∑ j : Fin N, (T.filter fun t ↦ t.1 = j).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext t; simp
        · intro j₁ _ j₂ _ hne
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      rw [hpart]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.card_bij (fun t _ ↦ t.2)
        (fun t ht ↦ by
          obtain ⟨htT, hj⟩ := Finset.mem_filter.mp ht
          obtain ⟨_, h1, h2, hlt⟩ := Finset.mem_filter.mp htT
          subst hj; simp [h1, h2, hlt])
        (fun t₁ ht₁ t₂ ht₂ heq ↦ Prod.ext
          ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm) heq)
        (fun r hr ↦ by
          obtain ⟨hrp, hlt⟩ := Finset.mem_filter.mp hr
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hrp
          exact ⟨(j, r), by simp [T, h1, h2, hlt], rfl⟩)
    rw [← hTcard]
    let f : Fin N × Fin (2 * m) × Fin (2 * m) → (Fin (2 * m) × Fin N) × (Fin (2 * m) × Fin N) :=
      fun t ↦ if t.1.val + 2 < N then ((t.2.1, t.1), (t.2.2, finNext t.1))
        else ((t.2.2, finNext t.1), (t.2.1, t.1))
    symm; refine Finset.card_bij (fun t _ ↦ f t)
      (fun t ht ↦ by
        have hN3 := hT_N3 t ht
        obtain ⟨_, ha, hb, hba⟩ := Finset.mem_filter.mp ht
        simp only [Q, Vset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, f]
        by_cases h2 : t.1.val + 2 < N
        · have h1 : t.1.val + 1 < N := by omega
          have hfn : (finNext t.1).val = t.1.val + 1 := by
            rw [finNext_val, Nat.mod_eq_of_lt h1]
          have hfn1 : (finNext t.1).val + 1 < N := by omega
          simp only [h2, ↓reduceIte, vL, vR, h1, hfn1, ↓reduceDIte]
          refine ⟨⟨⟨ha, hb⟩, ?_, ?_, ?_⟩, fun heq ↦ by have := congrArg Fin.val heq; omega⟩
          · exact (evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.lt_def.mpr (by dsimp only; omega)))
          · exact (evenGridEquiv_lt_iff _ _).mpr (Or.inr ⟨Fin.ext hfn, hba⟩)
          · exact (evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.lt_def.mpr (by dsimp only; omega)))
        · simp only [h2, ↓reduceIte]
          by_cases h1 : t.1.val + 1 < N
          · have _hlast : t.1.val + 2 = N := by omega
            have hfn : (finNext t.1).val = N - 1 := by
              rw [finNext_val, Nat.mod_eq_of_lt h1]; omega
            have hfnnot : ¬((finNext t.1).val + 1 < N) := by omega
            simp only [vL, vR, h1, hfnnot, ↓reduceIte, ↓reduceDIte]
            refine ⟨⟨⟨hb, ha⟩, ?_, ?_, ?_⟩, fun heq ↦ by have := congrArg Fin.val heq; omega⟩
            · exact (evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.lt_def.mpr (by dsimp only; omega)))
            · exact (evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.lt_def.mpr (by dsimp only; omega)))
            · exact (evenGridEquiv_lt_iff _ _).mpr (Or.inr ⟨Fin.ext (by dsimp only; omega), hba⟩)
          · have hlast : t.1.val + 1 = N := by omega
            have hfn : (finNext t.1).val = 0 := by rw [finNext_val, hlast, Nat.mod_self]
            have hfn1 : (finNext t.1).val + 1 < N := by omega
            simp only [vL, vR, h1, hfn1, ↓reduceIte, ↓reduceDIte]
            refine ⟨⟨⟨hb, ha⟩, ?_, ?_, ?_⟩, fun heq ↦ by have := congrArg Fin.val heq; omega⟩
            · exact (evenGridEquiv_lt_iff _ _).mpr (Or.inr ⟨Fin.ext hfn, hba⟩)
            · exact (evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.lt_def.mpr (by dsimp only; omega)))
            · exact (evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.lt_def.mpr (by dsimp only; omega))))
      (fun t₁ ht₁ t₂ _ht₂ heq ↦ by
        have _hN3 := hT_N3 t₁ ht₁
        simp only [f] at heq
        split_ifs at heq with h1 h2 h2
        · obtain ⟨h1', h2'⟩ := Prod.mk.inj heq
          obtain ⟨ha, hj⟩ := Prod.mk.inj h1'; obtain ⟨hb, _⟩ := Prod.mk.inj h2'
          exact Prod.ext hj (Prod.ext ha hb)
        · exfalso
          obtain ⟨h1', h2'⟩ := Prod.mk.inj heq
          have hj1 := congrArg (fun p : Fin (2 * m) × Fin N ↦ p.2.val) h1'
          have hj2 := congrArg (fun p : Fin (2 * m) × Fin N ↦ p.2.val) h2'
          dsimp at hj1 hj2; simp only [finNext_val] at hj1 hj2
          have ht1 := t₁.1.isLt; have ht2 := t₂.1.isLt
          rw [Nat.mod_eq_of_lt (by omega)] at hj2
          by_cases ht2' : t₂.1.val + 1 < N
          · rw [Nat.mod_eq_of_lt ht2'] at hj1; omega
          · rw [show t₂.1.val + 1 = N by omega, Nat.mod_self] at hj1; omega
        · exfalso
          obtain ⟨h1', h2'⟩ := Prod.mk.inj heq
          have hj1 := congrArg (fun p : Fin (2 * m) × Fin N ↦ p.2.val) h1'
          have hj2 := congrArg (fun p : Fin (2 * m) × Fin N ↦ p.2.val) h2'
          dsimp at hj1 hj2; simp only [finNext_val] at hj1 hj2
          have ht1 := t₁.1.isLt; have ht2 := t₂.1.isLt
          rw [Nat.mod_eq_of_lt (by omega)] at hj2
          by_cases ht1' : t₁.1.val + 1 < N
          · rw [Nat.mod_eq_of_lt ht1'] at hj1; omega
          · rw [show t₁.1.val + 1 = N by omega, Nat.mod_self] at hj1; omega
        · obtain ⟨h1', h2'⟩ := Prod.mk.inj heq
          obtain ⟨hb, _⟩ := Prod.mk.inj h1'; obtain ⟨ha, hj⟩ := Prod.mk.inj h2'
          exact Prod.ext hj (Prod.ext ha hb))
      (fun q hq ↦ by
        obtain ⟨hqQ, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqV, h1, h2, h3⟩ := Finset.mem_filter.mp hqQ
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hqV
        have hpa := (Finset.mem_filter.mp ha).2
        have hpb := (Finset.mem_filter.mp hb).2
        by_cases hlt1 : q.1.2.val + 1 < N <;> by_cases hlt2 : q.2.2.val + 1 < N
        · simp only [vL, vR, hlt1, hlt2, ↓reduceIte, ↓reduceDIte] at h1 h2 h3
          have h1' := (evenGridEquiv_lt_iff _ _).mp h1
          have h2' := (evenGridEquiv_lt_iff _ _).mp h2
          have hj1lt : q.1.2.val < q.2.2.val := by
            rcases h1' with hlt | ⟨heq, _⟩
            · exact hlt
            · exact absurd heq hne
          have hj2eq : q.2.2.val = q.1.2.val + 1 ∧ q.2.1 < q.1.1 := by
            rcases h2' with hlt | ⟨heq, hlti⟩
            · exfalso; have : q.2.2.val < q.1.2.val + 1 := hlt; omega
            · exact ⟨congrArg Fin.val heq, hlti⟩
          have hfn : finNext q.1.2 = q.2.2 :=
            Fin.ext (by rw [finNext_val, Nat.mod_eq_of_lt hlt1, hj2eq.1])
          have h2lt : q.1.2.val + 2 < N := by omega
          refine ⟨(q.1.2, (q.1.1, q.2.1)), ?_, by simp [f, h2lt, hfn]⟩
          simp [T, hpa, hfn, hpb, hj2eq.2]
        · have _hN3 : 3 ≤ N := by
            unfold vcut at hpb; split_ifs at hpb with hc
            · exact (hc.resolve_left hlt2).2
            · exact absurd hpb (Finset.notMem_empty _)
          simp only [vL, vR, hlt1, hlt2, ↓reduceIte, ↓reduceDIte] at h1 h2 h3
          have h1' := (evenGridEquiv_lt_iff _ _).mp h1
          have hj10 : q.1.2.val = 0 ∧ q.1.1 < q.2.1 := by
            rcases h1' with hlt | ⟨heq, hlti⟩
            · exfalso; have : q.1.2.val < 0 := hlt; omega
            · exact ⟨congrArg Fin.val heq, hlti⟩
          have hfn : finNext q.2.2 = q.1.2 :=
            Fin.ext (by rw [finNext_val, show q.2.2.val + 1 = N by omega, Nat.mod_self, hj10.1])
          have hnot2 : ¬(q.2.2.val + 2 < N) := by omega
          refine ⟨(q.2.2, (q.2.1, q.1.1)), ?_, by simp [f, hnot2, hfn]⟩
          simp [T, hpa, hfn, hpb, hj10.2]
        · have _hN3 : 3 ≤ N := by
            unfold vcut at hpa; split_ifs at hpa with hc
            · exact (hc.resolve_left hlt1).2
            · exact absurd hpa (Finset.notMem_empty _)
          simp only [vL, vR, hlt1, hlt2, ↓reduceIte, ↓reduceDIte] at h1 h2 h3
          have h3' := (evenGridEquiv_lt_iff _ _).mp h3
          have hj2last : q.2.2.val + 2 = N ∧ q.1.1 < q.2.1 := by
            rcases h3' with hlt | ⟨heq, hlti⟩
            · exfalso; have : q.1.2.val < q.2.2.val + 1 := hlt; omega
            · have hv := congrArg Fin.val heq; dsimp at hv; exact ⟨by omega, hlti⟩
          have hfn : finNext q.2.2 = q.1.2 :=
            Fin.ext (by rw [finNext_val, Nat.mod_eq_of_lt hlt2]; omega)
          have hnot2 : ¬(q.2.2.val + 2 < N) := by omega
          refine ⟨(q.2.2, (q.2.1, q.1.1)), ?_, by simp [f, hnot2, hfn]⟩
          simp [T, hpa, hfn, hpb, hj2last.2]
        · exfalso; exact hne (Fin.ext (by omega)))

end Papers.arxiv_2504_09661
