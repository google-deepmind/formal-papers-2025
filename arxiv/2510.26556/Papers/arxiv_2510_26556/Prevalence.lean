module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claus Kadelka, "On the number of
   non-degenerate canalizing Boolean functions", arXiv:2510.26556 (v1),
   https://arxiv.org/abs/2510.26556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26556.Enumeration
import Papers.arxiv_2510_26556.DepthRecurrence

/-!
# Small-$n$ Stratifications and Prevalence Bias Comparisons (Section 3)

This module formalizes the exact small-$n$ enumerations, structural remarks, and prevalence
bias comparisons from Section 3 of Claus Kadelka,
*"On the number of non-degenerate canalizing Boolean functions"* (`arXiv:2510.26556v1`):

- **Remark 3.2**: Exact values of $C(n, k)$ for $0 \le k \le n \le 3$.
- **Example 3.6**: Exact values of $N(n, m, k)$ for $n \in \{1, 2, 3\}$.
- **Remark 3.7**: $N(n, n, n - 1) = 0$ for all $n \ge 1$ and $1 \le r \le n - 1$ for every
  nested canalizing function on $n \ge 2$ inputs.
- **Remark 3.8**: $N(n, n, n) = C(n, n)$,
  $\Delta_{\text{canalizing}}(1) = \Delta_{\text{NCF}}(1) = -1$,
  $P_{\text{NCF}}(n) > \tilde{P}_{\text{NCF}}(n)$ for all $n \ge 1$ (with equality at $n = 0$),
  and sign reversal of the canalizing prevalence bias between $n \in \{1, 2\}$ and
  $n \in \{3, 4, 5\}$.
-/

public section

namespace Papers.arxiv_2510_26556

open BooleanFunction

/-! ### Computable Truth-Table Encoding & Canalizing Depth for Small $n$ -/

section ComputableDepth

private def insertCoordEquiv {m : ℕ} (i : Fin (m + 1)) :
    Fin m ≃ {u : Fin (m + 1) // u ≠ i} where
  toFun j := ⟨i.succAbove j, Fin.succAbove_ne i j⟩
  invFun u :=
    if hlt : u.1.1 < i.1 then ⟨u.1.1, by omega⟩
    else ⟨u.1.1 - 1, by
      have := u.1.2
      have : u.1.1 ≠ i.1 := Fin.val_ne_of_ne u.2
      omega⟩
  left_inv j := by
    ext
    dsimp only [Fin.succAbove]
    split_ifs with h1 h2 h2
    · rfl
    · simp only [Fin.lt_def, Fin.val_castSucc] at h1
      omega
    · simp only [Fin.lt_def, Fin.val_castSucc] at h1
      simp only [Fin.val_succ] at h2
      omega
    · simp
  right_inv u := by
    ext
    dsimp only [Fin.succAbove]
    split_ifs with h1 h2 h2
    · rfl
    · simp only [Fin.lt_def, Fin.val_castSucc] at h2
      omega
    · simp only [Fin.lt_def, Fin.val_castSucc] at h2
      omega
    · simp only [Fin.val_succ]
      have hne : u.1.1 ≠ i.1 := Fin.val_ne_of_ne u.2
      omega

private def inputIdx : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | m + 1, x => (if x 0 then 1 else 0) + 2 * inputIdx (fun j : Fin m ↦ x j.succ)

private lemma inputIdx_lt :
    ∀ {n : ℕ} (x : Fin n → Bool), inputIdx x < 2 ^ n
  | 0, _ => by simp [inputIdx]
  | m + 1, x => by
    dsimp only [inputIdx]
    have ih := inputIdx_lt (fun j : Fin m ↦ x j.succ)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    cases x 0 <;> simp <;> omega

private def idxToInput : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _ => Fin.elim0
  | m + 1, idx => Fin.cons (idx % 2 == 1) (idxToInput m (idx / 2))

private lemma idxToInput_inputIdx :
    ∀ {n : ℕ} (x : Fin n → Bool), idxToInput n (inputIdx x) = x
  | 0, x => by
    ext i
    exact Fin.elim0 i
  | m + 1, x => by
    dsimp only [idxToInput, inputIdx]
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      cases x 0 <;> simp
    | succ j =>
      simp only [Fin.cons_succ]
      have hdiv : ((if x 0 then 1 else 0) + 2 * inputIdx (fun k : Fin m ↦ x k.succ)) / 2 =
          inputIdx (fun k : Fin m ↦ x k.succ) := by
        cases x 0 <;> simp; omega
      rw [hdiv, idxToInput_inputIdx]

private lemma inputIdx_idxToInput :
    ∀ {n idx : ℕ} (_hidx : idx < 2 ^ n), inputIdx (idxToInput n idx) = idx
  | 0, idx, hidx => by
    simp at hidx
    simp [inputIdx, hidx]
  | m + 1, idx, hidx => by
    dsimp only [inputIdx, idxToInput]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have ih := inputIdx_idxToInput (n := m) (idx := idx / 2) (by omega)
    rw [ih]
    by_cases hmod : idx % 2 = 1 <;> simp [hmod] <;> omega

private lemma geomSum_two :
    ∀ M : ℕ, ∑ i ∈ Finset.range M, 2 ^ i = 2 ^ M - 1
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, geomSum_two M]
    have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have h2 : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by ring
    omega

private lemma testBit_eq_false_of_lt {x j : ℕ} (h : x < 2 ^ j) :
    x.testBit j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  simp

private def decodeCode (n c : ℕ) (x : Fin n → Bool) : Bool :=
  c.testBit (inputIdx x)

private noncomputable def encodeFun {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  ∑ x : Fin n → Bool, if f x then 2 ^ inputIdx x else 0

private lemma encodeFun_lt {n : ℕ} (f : (Fin n → Bool) → Bool) :
    encodeFun f < 2 ^ (2 ^ n) := by
  dsimp only [encodeFun]
  have hsum_le :
      (∑ x : Fin n → Bool, if f x then 2 ^ inputIdx x else 0) ≤
        ∑ x : Fin n → Bool, 2 ^ inputIdx x :=
    Finset.sum_le_sum fun x _ ↦ by split_ifs <;> simp
  have hbij :
      (∑ x : Fin n → Bool, 2 ^ inputIdx x) = ∑ idx ∈ Finset.range (2 ^ n), 2 ^ idx := by
    refine Finset.sum_bij (fun x _ ↦ inputIdx x) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (inputIdx_lt x)
    · intro x₁ _ x₂ _ heq
      rw [← idxToInput_inputIdx x₁, ← idxToInput_inputIdx x₂, heq]
    · intro idx hidx
      exact ⟨idxToInput n idx, Finset.mem_univ _, inputIdx_idxToInput (Finset.mem_range.mp hidx)⟩
    · intro _ _
      rfl
  rw [hbij, geomSum_two] at hsum_le
  have hpow : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_two_pow
  omega

private lemma testBit_range_two_pow_sum (g : ℕ → Bool) :
    ∀ (M j : ℕ), j < M →
      (∑ i ∈ Finset.range M, if g i then 2 ^ i else 0).testBit j = g j
  | 0, j, hj => False.elim (Nat.not_lt_zero j hj)
  | M + 1, j, hj => by
    rw [Finset.sum_range_succ]
    have hlt_M : (∑ i ∈ Finset.range M, if g i then 2 ^ i else 0) < 2 ^ M := by
      have hle :
          (∑ i ∈ Finset.range M, if g i then 2 ^ i else 0) ≤
            ∑ i ∈ Finset.range M, 2 ^ i :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
      rw [geomSum_two] at hle
      have hpow : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      omega
    by_cases hjM : j = M
    · subst hjM
      cases hg : g j
      · simp [testBit_eq_false_of_lt hlt_M]
      · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt_M, zero_add]
    · have hj_lt : j < M := by omega
      have ih := testBit_range_two_pow_sum g M j hj_lt
      cases hg : g M
      · simpa using ih
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq] at ih
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow_split : 2 ^ M = 2 ^ j * 2 ^ (M - j) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj_lt)]
        rw [hpow_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M - j ≠ 0)
        rw [hd, pow_succ']
        simpa [Nat.add_mod] using ih

private lemma decodeCode_encodeFun {n : ℕ} (f : (Fin n → Bool) → Bool) :
    decodeCode n (encodeFun f) = f := by
  funext x
  dsimp only [decodeCode, encodeFun]
  have hbij :
      (∑ y : Fin n → Bool, if f y then 2 ^ inputIdx y else 0) =
        ∑ idx ∈ Finset.range (2 ^ n), if f (idxToInput n idx) then 2 ^ idx else 0 := by
    refine Finset.sum_bij (fun y _ ↦ inputIdx y) ?_ ?_ ?_ ?_
    · intro y _
      exact Finset.mem_range.mpr (inputIdx_lt y)
    · intro y₁ _ y₂ _ heq
      rw [← idxToInput_inputIdx y₁, ← idxToInput_inputIdx y₂, heq]
    · intro idx hidx
      exact ⟨idxToInput n idx, Finset.mem_univ _, inputIdx_idxToInput (Finset.mem_range.mp hidx)⟩
    · intro y _
      rw [idxToInput_inputIdx]
  rw [hbij, testBit_range_two_pow_sum _ (2 ^ n) (inputIdx x) (inputIdx_lt x), idxToInput_inputIdx]

private lemma encodeFun_decodeCode {n c : ℕ} (hc : c < 2 ^ (2 ^ n)) :
    encodeFun (decodeCode n c) = c := by
  have hbij :
      encodeFun (decodeCode n c) =
        ∑ idx ∈ Finset.range (2 ^ n), if c.testBit idx then 2 ^ idx else 0 := by
    dsimp only [encodeFun]
    refine Finset.sum_bij (fun x _ ↦ inputIdx x) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (inputIdx_lt x)
    · intro x₁ _ x₂ _ heq
      rw [← idxToInput_inputIdx x₁, ← idxToInput_inputIdx x₂, heq]
    · intro idx hidx
      exact ⟨idxToInput n idx, Finset.mem_univ _, inputIdx_idxToInput (Finset.mem_range.mp hidx)⟩
    · intro _ _
      rfl
  rw [hbij]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2 ^ n
  · rw [testBit_range_two_pow_sum (fun idx ↦ c.testBit idx) (2 ^ n) j hj]
  · have hsum_lt :
        (∑ idx ∈ Finset.range (2 ^ n), if c.testBit idx then 2 ^ idx else 0) < 2 ^ j := by
      have hle :
          (∑ idx ∈ Finset.range (2 ^ n), if c.testBit idx then 2 ^ idx else 0) ≤
            ∑ idx ∈ Finset.range (2 ^ n), 2 ^ idx :=
        Finset.sum_le_sum fun idx _ ↦ by split_ifs <;> simp
      rw [geomSum_two] at hle
      have hpow1 : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_two_pow
      have hpow2 : 2 ^ (2 ^ n) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hc_lt : c < 2 ^ j :=
      lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
    rw [testBit_eq_false_of_lt hsum_lt, testBit_eq_false_of_lt hc_lt]

private def isCanVarCode (n c : ℕ) (i : Fin n) (a b : Bool) : Bool :=
  ((List.range (2 ^ n)).all fun idx ↦
    let x := idxToInput n idx
    !(x i == a) || (c.testBit idx == b)) &&
  ((List.range (2 ^ n)).any fun idx ↦
    let x := idxToInput n idx
    (x i != a) && (c.testBit idx != b))

private lemma isCanVarCode_eq_true_iff (n c : ℕ) (i : Fin n) (a b : Bool) :
    isCanVarCode n c i a b = true ↔ IsCanalizingVar (decodeCode n c) i a b := by
  rw [isCanalizingVar_def]
  dsimp only [isCanVarCode, decodeCode]
  rw [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hall, idx, hidx_mem, hcand⟩
    rw [List.mem_range] at hidx_mem
    rw [Bool.and_eq_true] at hcand
    refine ⟨fun x hxa' ↦ ?_, ⟨idxToInput n idx, ?_, ?_⟩⟩
    · have h1 := hall (inputIdx x) (List.mem_range.mpr (inputIdx_lt x))
      rw [idxToInput_inputIdx] at h1
      simp only [hxa', beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
      exact h1
    · simpa using hcand.1
    · rw [inputIdx_idxToInput hidx_mem]
      simpa using hcand.2
  · rintro ⟨hall, x, hxa, hxb⟩
    refine ⟨fun idx _ ↦ ?_,
      ⟨inputIdx x, List.mem_range.mpr (inputIdx_lt x),
        by rw [idxToInput_inputIdx]; simp [hxa, hxb]⟩⟩
    by_cases hxa' : idxToInput n idx i = a
    · have hval : c.testBit idx = b := by
        have h := hall (idxToInput n idx) hxa'
        rwa [inputIdx_idxToInput (List.mem_range.mp ‹_›)] at h
      simp [hxa', hval]
    · simp [hxa']

private def restrictCode (m c : ℕ) (i : Fin (m + 1)) (v : Bool) : ℕ :=
  (List.range (2 ^ m)).foldr
    (fun idx acc ↦
      if c.testBit (inputIdx (i.insertNth v (idxToInput m idx))) then acc + 2 ^ idx else acc)
    0

private lemma foldr_add_two_pow_range (p : ℕ → Bool) :
    ∀ M : ℕ,
      (List.range M).foldr (fun idx acc ↦ if p idx then acc + 2 ^ idx else acc) 0 =
        ∑ idx ∈ Finset.range M, if p idx then 2 ^ idx else 0
  | 0 => rfl
  | M + 1 => by
    rw [List.range_succ, List.foldr_append, Finset.sum_range_succ]
    simp only [List.foldr_cons, List.foldr_nil, zero_add]
    have hstep :
        ∀ (l : List ℕ) (init : ℕ),
          l.foldr (fun idx acc ↦ if p idx then acc + 2 ^ idx else acc) init =
            l.foldr (fun idx acc ↦ if p idx then acc + 2 ^ idx else acc) 0 + init := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a rest ih =>
        intro init
        rw [List.foldr_cons, List.foldr_cons, ih init]
        split_ifs <;> ring
    rw [hstep, foldr_add_two_pow_range p M]

private lemma decodeCode_restrictCode (m c : ℕ) (i : Fin (m + 1)) (v : Bool) :
    decodeCode m (restrictCode m c i v) =
      fun y : Fin m → Bool ↦ decodeCode (m + 1) c (i.insertNth v y) := by
  funext y
  dsimp only [decodeCode, restrictCode]
  rw [foldr_add_two_pow_range]
  rw [testBit_range_two_pow_sum _ (2 ^ m) (inputIdx y) (inputIdx_lt y), idxToInput_inputIdx]

private def depthCode : (n : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | m + 1, c =>
    match (List.finRange (m + 1)).find?
      (fun i ↦ [false, true].any fun a ↦ [false, true].any fun b ↦
        isCanVarCode (m + 1) c i a b) with
    | none => 0
    | some i =>
      let a :=
        if [false, true].any (fun b ↦ isCanVarCode (m + 1) c i false b) then false else true
      depthCode m (restrictCode m c i (!a)) + 1

private lemma depthCode_eq_canalizingDepth :
    ∀ (n c : ℕ), depthCode n c = BooleanFunction.canalizingDepth (decodeCode n c)
  | 0, c => by
    dsimp only [depthCode]
    symm
    rw [canalizingDepth_eq_zero_iff]
    exact not_isCanalizing_of_isEmpty _
  | m + 1, c => by
    dsimp only [depthCode]
    set p : Fin (m + 1) → Bool := fun i ↦
      [false, true].any fun a ↦ [false, true].any fun b ↦ isCanVarCode (m + 1) c i a b
    cases hfind : (List.finRange (m + 1)).find? p with
    | none =>
      symm
      rw [canalizingDepth_eq_zero_iff]
      rintro ⟨i, a, b, hiab⟩
      have hp : p i ≠ true := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      have htrue : p i = true := by
        dsimp only [p]
        rw [List.any_eq_true]
        refine ⟨a, by cases a <;> simp, ?_⟩
        rw [List.any_eq_true]
        refine ⟨b, by cases b <;> simp, (isCanVarCode_eq_true_iff (m + 1) c i a b).mpr hiab⟩
      exact hp htrue
    | some i =>
      dsimp only
      have hp : p i = true := List.find?_some hfind
      let a : Bool :=
        if [false, true].any (fun b ↦ isCanVarCode (m + 1) c i false b) then false else true
      have hex_b : ∃ b : Bool, IsCanalizingVar (decodeCode (m + 1) c) i a b := by
        dsimp only [p] at hp
        by_cases hfalse : [false, true].any (fun b ↦ isCanVarCode (m + 1) c i false b) = true
        · have ha : a = false := ite_eq_left hfalse
          rw [ha]
          rw [List.any_eq_true] at hfalse
          obtain ⟨b, _, hb⟩ := hfalse
          exact ⟨b, (isCanVarCode_eq_true_iff (m + 1) c i false b).mp hb⟩
        · have ha : a = true := ite_eq_right hfalse
          rw [ha]
          rw [List.any_eq_true] at hp
          obtain ⟨a', ha'_mem, ha'⟩ := hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'_mem
          rcases ha'_mem with rfl | rfl
          · exact False.elim (hfalse ha')
          · rw [List.any_eq_true] at ha'
            obtain ⟨b, _, hb⟩ := ha'
            exact ⟨b, (isCanVarCode_eq_true_iff (m + 1) c i true b).mp hb⟩
      obtain ⟨b, hiab⟩ := hex_b
      let e := insertCoordEquiv i
      have hsub_eq :
          decodeCode m (restrictCode m c i (!a)) =
            relabelVars e (restrictVar i (!a) (decodeCode (m + 1) c)) := by
        rw [decodeCode_restrictCode]
        funext y
        change decodeCode (m + 1) c (i.insertNth (!a) y) =
          restrictVar i (!a) (decodeCode (m + 1) c) (fun u ↦ y (e.symm u))
        rw [restrictVar_apply]
        congr 1
        funext u
        by_cases hui : u = i
        · subst hui
          rw [Fin.insertNth_apply_same, extendVar_apply_self]
        · have hne : u ≠ i := hui
          have heq_u : u = i.succAbove (e.symm ⟨u, hne⟩) :=
            congrArg Subtype.val (e.apply_symm_apply ⟨u, hne⟩).symm
          conv_lhs => rw [heq_u]
          rw [Fin.insertNth_apply_succAbove, extendVar_apply_ne i (!a) _ ⟨u, hne⟩]
      change depthCode m (restrictCode m c i (!a)) + 1 =
        BooleanFunction.canalizingDepth (decodeCode (m + 1) c)
      rw [depthCode_eq_canalizingDepth, hsub_eq, canalizingDepth_relabelVars,
        canalizingDepth_eq_succ_of_isCanalizingVar hiab]

private def sumTree : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, base, f => f base
  | d + 1, base, f => sumTree d base f + sumTree d (base + 2 ^ d) f

private lemma sumTree_eq_sum_range :
    ∀ (d base : ℕ) (f : ℕ → ℕ),
      sumTree d base f = ∑ idx ∈ Finset.range (2 ^ d), f (base + idx)
  | 0, base, f => by simp [sumTree]
  | d + 1, base, f => by
    dsimp only [sumTree]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hpow, Finset.sum_range_add, sumTree_eq_sum_range d base f,
      sumTree_eq_sum_range d (base + 2 ^ d) f]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Nat.add_assoc]

private lemma numDepthBooleanFuns_eq_sumTree (n k : ℕ) :
    numDepthBooleanFuns n k =
      sumTree (2 ^ n) 0 (fun c ↦ if depthCode n c == k then 1 else 0) := by
  rw [numDepthBooleanFuns_def, sumTree_eq_sum_range]
  classical
  rw [Finset.card_filter]
  refine Finset.sum_bij (fun f _ ↦ encodeFun f) ?_ ?_ ?_ ?_
  · intro f _
    exact Finset.mem_range.mpr (encodeFun_lt f)
  · intro f₁ _ f₂ _ heq
    rw [← decodeCode_encodeFun f₁, ← decodeCode_encodeFun f₂, heq]
  · intro c hc
    exact ⟨decodeCode n c, Finset.mem_univ _, encodeFun_decodeCode (Finset.mem_range.mp hc)⟩
  · intro f _
    simp only [zero_add, depthCode_eq_canalizingDepth, decodeCode_encodeFun, beq_iff_eq]

end ComputableDepth

/-! ### Remark 3.2 & Example 3.6: Exact Values of $C(n, k)$ and $N(n, m, k)$ for $n \le 3$ -/

section SmallNValues

/-- **Remark 3.2**: Exact values of $C(n, k)$ for $n = 0, 1, 2, 3$. -/
theorem numDepthBooleanFuns_small :
    numDepthBooleanFuns 0 0 = 2 ∧
    numDepthBooleanFuns 1 0 = 2 ∧
    numDepthBooleanFuns 1 1 = 2 ∧
    numDepthBooleanFuns 2 0 = 4 ∧
    numDepthBooleanFuns 2 1 = 4 ∧
    numDepthBooleanFuns 2 2 = 8 ∧
    numDepthBooleanFuns 3 0 = 138 ∧
    numDepthBooleanFuns 3 1 = 30 ∧
    numDepthBooleanFuns 3 2 = 24 ∧
    numDepthBooleanFuns 3 3 = 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [numDepthBooleanFuns_eq_sumTree]
      decide

/-- **Example 3.6 ($n = 1$)**: $N(1, 0, 0) = 2$, $N(1, 1, 1) = 2$, and $N(1, 1, 0) = 0$. -/
theorem numEssentialDepthBooleanFuns_n1 :
    numEssentialDepthBooleanFuns 1 0 0 = 2 ∧
    numEssentialDepthBooleanFuns 1 1 1 = 2 ∧
    numEssentialDepthBooleanFuns 1 1 0 = 0 := by
  have h100 : numEssentialDepthBooleanFuns 1 0 0 = 2 :=
    numEssentialDepthBooleanFuns_zero_zero 1
  have h01 : numEssentialDepthBooleanFuns 1 0 1 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h111 : numEssentialDepthBooleanFuns 1 1 1 = 2 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_one, h01,
      numDepthBooleanFuns_small.2.2.1]
  have h110 : numEssentialDepthBooleanFuns 1 1 0 = 0 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_one, h100,
      numDepthBooleanFuns_small.2.1]
  exact ⟨h100, h111, h110⟩

/-- **Example 3.6 ($n = 2$)**:
$N(2, 0, 0) = 2$, $N(2, 1, 0) = 0$, $N(2, 1, 1) = 4$,
$N(2, 2, 0) = 2$, $N(2, 2, 1) = 0$, and $N(2, 2, 2) = 8$. -/
theorem numEssentialDepthBooleanFuns_n2 :
    numEssentialDepthBooleanFuns 2 0 0 = 2 ∧
    numEssentialDepthBooleanFuns 2 1 0 = 0 ∧
    numEssentialDepthBooleanFuns 2 1 1 = 4 ∧
    numEssentialDepthBooleanFuns 2 2 0 = 2 ∧
    numEssentialDepthBooleanFuns 2 2 1 = 0 ∧
    numEssentialDepthBooleanFuns 2 2 2 = 8 := by
  have h200 : numEssentialDepthBooleanFuns 2 0 0 = 2 :=
    numEssentialDepthBooleanFuns_zero_zero 2
  have h210 : numEssentialDepthBooleanFuns 2 1 0 = 0 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n1.2.2]
    norm_num
  have h211 : numEssentialDepthBooleanFuns 2 1 1 = 4 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n1.2.1]
    norm_num
  have h201 : numEssentialDepthBooleanFuns 2 0 1 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h202 : numEssentialDepthBooleanFuns 2 0 2 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h212 : numEssentialDepthBooleanFuns 2 1 2 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h220 : numEssentialDepthBooleanFuns 2 2 0 = 2 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_one,
      h200, h210, numDepthBooleanFuns_small.2.2.2.1]
    norm_num
  have h221 : numEssentialDepthBooleanFuns 2 2 1 = 0 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_one,
      h201, h211, numDepthBooleanFuns_small.2.2.2.2.1]
    norm_num
  have h222 : numEssentialDepthBooleanFuns 2 2 2 = 8 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_one,
      h202, h212, numDepthBooleanFuns_small.2.2.2.2.2.1]
    norm_num
  exact ⟨h200, h210, h211, h220, h221, h222⟩

/-- **Example 3.6 ($n = 3$)**:
$N(3, 3, 0) = 130$, $N(3, 3, 1) = 24$, $N(3, 3, 2) = 0$, and $N(3, 3, 3) = 64$. -/
theorem numEssentialDepthBooleanFuns_n3 :
    numEssentialDepthBooleanFuns 3 3 0 = 130 ∧
    numEssentialDepthBooleanFuns 3 3 1 = 24 ∧
    numEssentialDepthBooleanFuns 3 3 2 = 0 ∧
    numEssentialDepthBooleanFuns 3 3 3 = 64 := by
  have h300 : numEssentialDepthBooleanFuns 3 0 0 = 2 :=
    numEssentialDepthBooleanFuns_zero_zero 3
  have h310 : numEssentialDepthBooleanFuns 3 1 0 = 0 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n1.2.2]
    norm_num
  have h320 : numEssentialDepthBooleanFuns 3 2 0 = 6 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n2.2.2.2.1]
    norm_num
  have h301 : numEssentialDepthBooleanFuns 3 0 1 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h311 : numEssentialDepthBooleanFuns 3 1 1 = 6 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n1.2.1]
    norm_num
  have h321 : numEssentialDepthBooleanFuns 3 2 1 = 0 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n2.2.2.2.2.1]
    norm_num
  have h302 : numEssentialDepthBooleanFuns 3 0 2 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h312 : numEssentialDepthBooleanFuns 3 1 2 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h322 : numEssentialDepthBooleanFuns 3 2 2 = 24 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n2.2.2.2.2.2]
    norm_num
  have h303 : numEssentialDepthBooleanFuns 3 0 3 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h313 : numEssentialDepthBooleanFuns 3 1 3 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h323 : numEssentialDepthBooleanFuns 3 2 3 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h330 : numEssentialDepthBooleanFuns 3 3 0 = 130 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h300, h310, h320, numDepthBooleanFuns_small.2.2.2.2.2.2.1]
    norm_num
  have h331 : numEssentialDepthBooleanFuns 3 3 1 = 24 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h301, h311, h321, numDepthBooleanFuns_small.2.2.2.2.2.2.2.1]
    norm_num
  have h332 : numEssentialDepthBooleanFuns 3 3 2 = 0 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h302, h312, h322, numDepthBooleanFuns_small.2.2.2.2.2.2.2.2.1]
    norm_num
  have h333 : numEssentialDepthBooleanFuns 3 3 3 = 64 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h303, h313, h323, numDepthBooleanFuns_small.2.2.2.2.2.2.2.2.2]
    norm_num
  exact ⟨h330, h331, h332, h333⟩

end SmallNValues


/-! ### Exact Values for $n \in \{4, 5\}$ -/

section LargeNValues

/-- Exact values of $C(4, k)$ for $k \in \{0, 1, 2, 3, 4\}$. -/
theorem numDepthBooleanFuns_n4 :
    numDepthBooleanFuns 4 1 = 2184 ∧
    numDepthBooleanFuns 4 2 = 336 ∧
    numDepthBooleanFuns 4 3 = 256 ∧
    numDepthBooleanFuns 4 4 = 736 ∧
    numDepthBooleanFuns 4 0 = 62024 := by
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hIcc3 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hIcc4 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hC41 : numDepthBooleanFuns 4 1 = 2184 := by
    rw [numDepthBooleanFuns_rec_of_pos (by decide) (by decide), hIcc1, Finset.sum_singleton]
    simp [numDepthBooleanFuns_small.2.2.2.2.2.2.1]
  have hC42 : numDepthBooleanFuns 4 2 = 336 := by
    rw [numDepthBooleanFuns_rec_of_pos (by decide) (by decide), hIcc2, Finset.sum_pair (by decide)]
    have hch41 : Nat.choose 4 1 = 4 := by decide
    have hch42 : Nat.choose 4 2 = 6 := by decide
    simp [hch41, hch42, numDepthBooleanFuns_small.2.2.2.2.2.2.2.1,
      numDepthBooleanFuns_small.2.2.2.1]
  have hC43 : numDepthBooleanFuns 4 3 = 256 := by
    rw [numDepthBooleanFuns_rec_of_pos (by decide) (by decide), hIcc3,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hch41 : Nat.choose 4 1 = 4 := by decide
    have hch42 : Nat.choose 4 2 = 6 := by decide
    simp [hch41, hch42, numDepthBooleanFuns_small.2.2.2.2.2.2.2.2.1,
      numDepthBooleanFuns_small.2.2.2.2.1, numDepthBooleanFuns_small.2.1]
  have hC44 : numDepthBooleanFuns 4 4 = 736 := by
    rw [numDepthBooleanFuns_rec_of_pos (by decide) (by decide), hIcc4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hch41 : Nat.choose 4 1 = 4 := by decide
    have hch42 : Nat.choose 4 2 = 6 := by decide
    simp [hch41, hch42, numDepthBooleanFuns_small.2.2.2.2.2.2.2.2.2,
      numDepthBooleanFuns_small.2.2.2.2.2.1, numDepthBooleanFuns_small.2.2.1,
      numDepthBooleanFuns_small.1]
  have hC40 : numDepthBooleanFuns 4 0 = 62024 := by
    rw [numDepthBooleanFuns_zero_eq_sub, hIcc4, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), hC41, hC42, hC43, hC44]
    norm_num
  exact ⟨hC41, hC42, hC43, hC44, hC40⟩

/-- Exact values of $C(5, k)$ for $k \in \{1, 2, 3, 4, 5\}$. -/
theorem numDepthBooleanFuns_n5 :
    numDepthBooleanFuns 5 1 = 1240450 ∧
    numDepthBooleanFuns 5 2 = 32720 ∧
    numDepthBooleanFuns 5 3 = 4800 ∧
    numDepthBooleanFuns 5 4 = 3680 ∧
    numDepthBooleanFuns 5 5 = 10624 := by
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hIcc3 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hIcc4 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hIcc5 : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  have hC51 : numDepthBooleanFuns 5 1 = 1240450 := by
    rw [numDepthBooleanFuns_rec_of_pos (by decide) (by decide), hIcc1, Finset.sum_singleton]
    simp [numDepthBooleanFuns_n4.2.2.2.2]
  have hC52 : numDepthBooleanFuns 5 2 = 32720 := by
    rw [numDepthBooleanFuns_rec_of_pos (by decide) (by decide), hIcc2, Finset.sum_pair (by decide)]
    have hch51 : Nat.choose 5 1 = 5 := by decide
    have hch52 : Nat.choose 5 2 = 10 := by decide
    simp [hch51, hch52, numDepthBooleanFuns_n4.1, numDepthBooleanFuns_small.2.2.2.2.2.2.1]
  have hC53 : numDepthBooleanFuns 5 3 = 4800 := by
    rw [numDepthBooleanFuns_rec_of_pos (by decide) (by decide), hIcc3,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hch51 : Nat.choose 5 1 = 5 := by decide
    have hch52 : Nat.choose 5 2 = 10 := by decide
    have hch53 : Nat.choose 5 3 = 10 := by decide
    simp [hch51, hch52, hch53, numDepthBooleanFuns_n4.2.1,
      numDepthBooleanFuns_small.2.2.2.2.2.2.2.1, numDepthBooleanFuns_small.2.2.2.1]
  have hC54 : numDepthBooleanFuns 5 4 = 3680 := by
    rw [numDepthBooleanFuns_rec_of_pos (by decide) (by decide), hIcc4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hch51 : Nat.choose 5 1 = 5 := by decide
    have hch52 : Nat.choose 5 2 = 10 := by decide
    have hch53 : Nat.choose 5 3 = 10 := by decide
    simp [hch51, hch52, hch53, numDepthBooleanFuns_n4.2.2.1,
      numDepthBooleanFuns_small.2.2.2.2.2.2.2.2.1, numDepthBooleanFuns_small.2.2.2.2.1,
      numDepthBooleanFuns_small.2.1]
  have hC55 : numDepthBooleanFuns 5 5 = 10624 := by
    rw [numDepthBooleanFuns_rec_of_pos (by decide) (by decide), hIcc5,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hch51 : Nat.choose 5 1 = 5 := by decide
    have hch52 : Nat.choose 5 2 = 10 := by decide
    have hch53 : Nat.choose 5 3 = 10 := by decide
    simp [hch51, hch52, hch53, numDepthBooleanFuns_n4.2.2.2.1,
      numDepthBooleanFuns_small.2.2.2.2.2.2.2.2.2, numDepthBooleanFuns_small.2.2.2.2.2.1,
      numDepthBooleanFuns_small.2.2.1, numDepthBooleanFuns_small.1]
  exact ⟨hC51, hC52, hC53, hC54, hC55⟩

/-- Exact values of $N(4, 4, k)$ for $k \in \{1, 2, 3, 4\}$. -/
theorem numEssentialDepthBooleanFuns_n4 :
    numEssentialDepthBooleanFuns 4 4 1 = 2080 ∧
    numEssentialDepthBooleanFuns 4 4 2 = 288 ∧
    numEssentialDepthBooleanFuns 4 4 3 = 0 ∧
    numEssentialDepthBooleanFuns 4 4 4 = 736 := by
  have h401 : numEssentialDepthBooleanFuns 4 0 1 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h411 : numEssentialDepthBooleanFuns 4 1 1 = 8 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n1.2.1]
    norm_num
  have h421 : numEssentialDepthBooleanFuns 4 2 1 = 0 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n2.2.2.2.2.1]
    norm_num
  have h431 : numEssentialDepthBooleanFuns 4 3 1 = 96 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n3.2.1]
    norm_num
  have h441 : numEssentialDepthBooleanFuns 4 4 1 = 2080 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h401, h411, h421, h431, numDepthBooleanFuns_n4.1]
    norm_num
  have h402 : numEssentialDepthBooleanFuns 4 0 2 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h412 : numEssentialDepthBooleanFuns 4 1 2 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h422 : numEssentialDepthBooleanFuns 4 2 2 = 48 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n2.2.2.2.2.2]
    have hch42 : Nat.choose 4 2 = 6 := by decide
    rw [hch42]
  have h432 : numEssentialDepthBooleanFuns 4 3 2 = 0 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n3.2.2.1]
    norm_num
  have h442 : numEssentialDepthBooleanFuns 4 4 2 = 288 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h402, h412, h422, h432,
      numDepthBooleanFuns_n4.2.1]
    norm_num
  have h403 : numEssentialDepthBooleanFuns 4 0 3 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h413 : numEssentialDepthBooleanFuns 4 1 3 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h423 : numEssentialDepthBooleanFuns 4 2 3 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h433 : numEssentialDepthBooleanFuns 4 3 3 = 256 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n3.2.2.2]
    norm_num
  have h443 : numEssentialDepthBooleanFuns 4 4 3 = 0 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h403, h413, h423, h433,
      numDepthBooleanFuns_n4.2.2.1]
    norm_num
  have h404 : numEssentialDepthBooleanFuns 4 0 4 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h414 : numEssentialDepthBooleanFuns 4 1 4 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h424 : numEssentialDepthBooleanFuns 4 2 4 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h434 : numEssentialDepthBooleanFuns 4 3 4 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h444 : numEssentialDepthBooleanFuns 4 4 4 = 736 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h404, h414, h424, h434,
      numDepthBooleanFuns_n4.2.2.2.1]
    norm_num
  exact ⟨h441, h442, h443, h444⟩

/-- Exact value of $N(5, 5) = 4294642034$. -/
theorem numEssentialBooleanFuns_self_five :
    numEssentialBooleanFuns 5 5 = 4294642034 := by
  rw [numEssentialBooleanFuns_self_eq_sub, numBooleanFuns_eq_two_pow_two_pow,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, numEssentialBooleanFuns_zero,
    numEssentialBooleanFuns_eq_choose_mul 5 1, numEssentialBooleanFuns_self_one,
    numEssentialBooleanFuns_eq_choose_mul 5 2, numEssentialBooleanFuns_self_two,
    numEssentialBooleanFuns_eq_choose_mul 5 3, numEssentialBooleanFuns_self_three,
    numEssentialBooleanFuns_eq_choose_mul 5 4, numEssentialBooleanFuns_self_four]
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  rw [hc52, hc53]
  norm_num

/-- Exact values of $N(5, 5, k)$ for $k \in \{1, 2, 3, 4, 5\}$. -/
theorem numEssentialDepthBooleanFuns_n5 :
    numEssentialDepthBooleanFuns 5 5 1 = 1229800 ∧
    numEssentialDepthBooleanFuns 5 5 2 = 31200 ∧
    numEssentialDepthBooleanFuns 5 5 3 = 4160 ∧
    numEssentialDepthBooleanFuns 5 5 4 = 0 ∧
    numEssentialDepthBooleanFuns 5 5 5 = 10624 := by
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have h501 : numEssentialDepthBooleanFuns 5 0 1 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h511 : numEssentialDepthBooleanFuns 5 1 1 = 10 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n1.2.1]
    norm_num
  have h521 : numEssentialDepthBooleanFuns 5 2 1 = 0 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n2.2.2.2.2.1]
    norm_num
  have h531 : numEssentialDepthBooleanFuns 5 3 1 = 240 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n3.2.1, hc53]
  have h541 : numEssentialDepthBooleanFuns 5 4 1 = 10400 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n4.1]
    norm_num
  have h551 : numEssentialDepthBooleanFuns 5 5 1 = 1229800 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h501, h511, h521, h531, h541, numDepthBooleanFuns_n5.1]
    norm_num
  have h502 : numEssentialDepthBooleanFuns 5 0 2 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h512 : numEssentialDepthBooleanFuns 5 1 2 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h522 : numEssentialDepthBooleanFuns 5 2 2 = 80 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n2.2.2.2.2.2,
      hc52]
  have h532 : numEssentialDepthBooleanFuns 5 3 2 = 0 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n3.2.2.1]
    norm_num
  have h542 : numEssentialDepthBooleanFuns 5 4 2 = 1440 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n4.2.1]
    norm_num
  have h552 : numEssentialDepthBooleanFuns 5 5 2 = 31200 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h502, h512, h522, h532, h542, numDepthBooleanFuns_n5.2.1]
    norm_num
  have h503 : numEssentialDepthBooleanFuns 5 0 3 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h513 : numEssentialDepthBooleanFuns 5 1 3 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h523 : numEssentialDepthBooleanFuns 5 2 3 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h533 : numEssentialDepthBooleanFuns 5 3 3 = 640 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n3.2.2.2, hc53]
  have h543 : numEssentialDepthBooleanFuns 5 4 3 = 0 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n4.2.2.1]
    norm_num
  have h553 : numEssentialDepthBooleanFuns 5 5 3 = 4160 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h503, h513, h523, h533, h543, numDepthBooleanFuns_n5.2.2.1]
    norm_num
  have h504 : numEssentialDepthBooleanFuns 5 0 4 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h514 : numEssentialDepthBooleanFuns 5 1 4 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h524 : numEssentialDepthBooleanFuns 5 2 4 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h534 : numEssentialDepthBooleanFuns 5 3 4 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h544 : numEssentialDepthBooleanFuns 5 4 4 = 3680 := by
    rw [numEssentialDepthBooleanFuns_eq_choose_mul, numEssentialDepthBooleanFuns_n4.2.2.2]
    norm_num
  have h554 : numEssentialDepthBooleanFuns 5 5 4 = 0 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h504, h514, h524, h534, h544, numDepthBooleanFuns_n5.2.2.2.1]
    norm_num
  have h505 : numEssentialDepthBooleanFuns 5 0 5 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h515 : numEssentialDepthBooleanFuns 5 1 5 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h525 : numEssentialDepthBooleanFuns 5 2 5 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h535 : numEssentialDepthBooleanFuns 5 3 5 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h545 : numEssentialDepthBooleanFuns 5 4 5 = 0 :=
    numEssentialDepthBooleanFuns_eq_zero_of_lt (by omega)
  have h555 : numEssentialDepthBooleanFuns 5 5 5 = 10624 := by
    rw [numEssentialDepthBooleanFuns_self_eq_sub, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h505, h515, h525, h535, h545, numDepthBooleanFuns_n5.2.2.2.2]
    norm_num
  exact ⟨h551, h552, h553, h554, h555⟩

end LargeNValues

/-! ### Remark 3.7 & Remark 3.8: Depth $n - 1$ Vanishing, Layer Bounds, and Prevalence Bias -/

section Remarks37And38

/-- **Remark 3.7 (part 1)**: For every $n \ge 1$, $N(n, n, n - 1) = 0$; no non-degenerate
$n$-input Boolean function has canalizing depth $n - 1$. -/
theorem numEssentialDepthBooleanFuns_self_sub_one_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    numEssentialDepthBooleanFuns n n (n - 1) = 0 := by
  rw [numEssentialDepthBooleanFuns_def]
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ ⟨hm, hk⟩
  have hnd : BooleanFunction.IsNonDegenerate f := by
    rw [isNonDegenerate_iff_numEssentialVars_eq, Fintype.card_fin]
    exact hm
  have hne := canalizingDepth_ne_card_sub_one_of_isNonDegenerate (by simpa using hn) hnd
  rw [Fintype.card_fin] at hne
  exact hne hk

/-- **Remark 3.7 (boundary at $n = 0$)**: The hypothesis `1 ≤ n` in
`numEssentialDepthBooleanFuns_self_sub_one_eq_zero` is sharp, since in natural-number subtraction
$0 - 1 = 0$ and $N(0, 0, 0) = 2 \ne 0$. -/
theorem numEssentialDepthBooleanFuns_zero_sub_one :
    numEssentialDepthBooleanFuns 0 0 (0 - 1) = 2 :=
  numEssentialDepthBooleanFuns_zero_zero 0

/-- **Remark 3.7 (part 2)**: Every nested canalizing function on $n \ge 2$ inputs has
$r \in \{1, 2, \dots, n - 1\}$ canalizing layers (since the last layer contains at least two
variables). -/
theorem numCanalizingLayers_bounds_of_nested {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → Bool) → Bool} (hf : IsNestedCanalizing f) :
    1 ≤ numCanalizingLayers f ∧ numCanalizingLayers f ≤ n - 1 := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [isNestedCanalizing_def, canalizingDepth_def] at hf
  have hdep : BooleanFunction.canalizingDepth f = Fintype.card (Fin n) := by
    simpa using hf
  have h := numCanalizingLayers_le_card_sub_one_of_nested hcard hdep
  rw [numCanalizingLayers_def]
  simpa using h

/-- **Remark 3.7 (boundaries at $n = 0$ and $n = 1$)**: The hypothesis `2 ≤ n` in
`numCanalizingLayers_bounds_of_nested` is sharp: for $n = 0$, constant functions are nested
canalizing with $r = 0$ layers, and for $n = 1$, $f(x_1) = x_1$ is nested canalizing with
$r = 1 > 1 - 1$ layers. -/
theorem numCanalizingLayers_nested_n0_n1 :
    (IsNestedCanalizing (fun _ : Fin 0 → Bool ↦ false) ∧
      numCanalizingLayers (fun _ : Fin 0 → Bool ↦ false) = 0) ∧
    (IsNestedCanalizing (fun x : Fin 1 → Bool ↦ x 0) ∧
      numCanalizingLayers (fun x : Fin 1 → Bool ↦ x 0) = 1) := by
  have h0_nc : ¬ BooleanFunction.IsCanalizing (fun _ : Fin 0 → Bool ↦ false) :=
    BooleanFunction.not_isCanalizing_const false
  have h0_dep : canalizingDepth (fun _ : Fin 0 → Bool ↦ false) = 0 :=
    (BooleanFunction.canalizingDepth_eq_zero_iff _).mpr h0_nc
  have h0_lay : numCanalizingLayers (fun _ : Fin 0 → Bool ↦ false) = 0 :=
    (BooleanFunction.numCanalizingLayers_eq_zero_iff _).mpr h0_nc
  let f1 : (Fin 1 → Bool) → Bool := fun x ↦ x 0
  have h1_can : IsCanalizingVar f1 0 true true :=
    ⟨fun _ h ↦ h, ⟨fun _ ↦ false, by decide, by decide⟩⟩
  have h1_res : restrictVar (0 : Fin 1) (!true) f1 = fun _ ↦ false := by
    funext y
    rw [restrictVar_apply]
    simp [f1]
  have h1_dep : canalizingDepth f1 = 1 := by
    rw [canalizingDepth_def, BooleanFunction.canalizingDepth_eq_succ_of_isCanalizingVar h1_can,
      h1_res, (BooleanFunction.canalizingDepth_eq_zero_iff _).mpr
        (BooleanFunction.not_isCanalizing_const false)]
  have h1_lay : numCanalizingLayers f1 = 1 := by
    have : IsEmpty { j // j ∉ canalizingLayerSet f1 } :=
      ⟨fun ⟨j, hj⟩ ↦ hj (by
        rw [Fin.eq_zero j]
        exact mem_canalizingLayerSet_iff.mpr ⟨true, true, h1_can⟩)⟩
    have hpeel_nc : ¬ BooleanFunction.IsCanalizing (peelFirstLayer f1) :=
      not_isCanalizing_of_isEmpty _
    rw [numCanalizingLayers_def,
      BooleanFunction.numCanalizingLayers_of_isCanalizing ⟨0, true, true, h1_can⟩,
      (BooleanFunction.numCanalizingLayers_eq_zero_iff _).mpr hpeel_nc]
  exact ⟨⟨h0_dep, h0_lay⟩, ⟨h1_dep, h1_lay⟩⟩

/-- **Remark 3.8**: $N(n, n, n) = C(n, n)$ for every $n \ge 0$, because every nested canalizing
function is automatically non-degenerate. -/
theorem numEssentialDepthBooleanFuns_self_self_eq_numDepthBooleanFuns (n : ℕ) :
    numEssentialDepthBooleanFuns n n n = numDepthBooleanFuns n n := by
  rw [numEssentialDepthBooleanFuns_def, numDepthBooleanFuns_def]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hk
  have hle1 := canalizingDepth_le_numEssentialVars f
  have hle2 : numEssentialVars f ≤ n := by simpa using numEssentialVars_le f
  omega

/-- **Remark 3.8**: $P_{\text{NCF}}(n) = C(n, n) / N(n, n)$ for every $n \ge 0$. -/
theorem prevalenceNCF_eq_numDepthBooleanFuns_div (n : ℕ) :
    prevalenceNCF n =
      (numDepthBooleanFuns n n : ℝ) / (numEssentialBooleanFuns n n : ℝ) := by
  rw [prevalenceNCF_def, numEssentialDepthBooleanFuns_self_self_eq_numDepthBooleanFuns]

/-- **Remark 3.8**: For any $n \ge 1$, the prevalence of nested canalizing functions is strictly
higher among non-degenerate functions than among all Boolean functions:
$\tilde{P}_{\text{NCF}}(n) < P_{\text{NCF}}(n)$. -/
theorem naivePrevalenceNCF_lt_prevalenceNCF {n : ℕ} (hn : 1 ≤ n) :
    naivePrevalenceNCF n < prevalenceNCF n := by
  rw [prevalenceNCF_eq_numDepthBooleanFuns_div, naivePrevalenceNCF_def]
  have hpos_Cnn : (0 : ℝ) < (numDepthBooleanFuns n n : ℝ) := by
    rw [Nat.cast_pos, numDepthBooleanFuns_def]
    classical
    refine Finset.card_pos.mpr ⟨orBool, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle1 : BooleanFunction.canalizingDepth (orBool (ι := Fin n)) ≤ n := by
      simpa using (canalizingDepth_le_card (orBool (ι := Fin n)))
    have hle2 : n ≤ BooleanFunction.canalizingDepth (orBool (ι := Fin n)) := by
      rw [← isKCanalizing_iff_le_canalizingDepth]
      clear hle1
      induction n with
      | zero => omega
      | succ m ih =>
        rw [isKCanalizing_succ]
        refine ⟨0, true, true, ⟨fun x hx ↦ orBool_eq_true_of_eq_true (i := 0) hx,
          ⟨fun _ ↦ false, by simp, by simp⟩⟩, ?_⟩
        by_cases hm : 1 ≤ m
        · let e := insertCoordEquiv (0 : Fin (m + 1))
          rw [← isKCanalizing_relabelVars_iff e (restrictVar (0 : Fin (m + 1)) (!true) orBool)]
          have hrel :
              relabelVars e (restrictVar (0 : Fin (m + 1)) (!true) orBool) =
                (orBool (ι := Fin m)) := by
            funext y
            change restrictVar (0 : Fin (m + 1)) (!true) orBool (fun u ↦ y (e.symm u)) =
              orBool y
            rw [restrictVar_apply]
            by_cases hy : ∃ j : Fin m, y j = true
            · obtain ⟨j, hj⟩ := hy
              have h1 : orBool (extendVar (0 : Fin (m + 1)) (!true)
                  (fun u ↦ y (e.symm u))) = true := by
                refine orBool_eq_true_of_eq_true (i := (e j).1) ?_
                rw [extendVar_apply_ne]
                simpa using hj
              have h2 : orBool y = true := orBool_eq_true_of_eq_true (i := j) hj
              rw [h1, h2]
            · push Not at hy
              have hyf : ∀ j : Fin m, y j = false := fun j ↦ Bool.eq_false_iff.mpr (hy j)
              have h1 : extendVar (0 : Fin (m + 1)) (!true) (fun u ↦ y (e.symm u)) =
                  fun _ ↦ false := by
                funext k
                by_cases hk : k = 0
                · subst hk; rw [extendVar_apply_self]; decide
                · rw [extendVar_apply_ne (0 : Fin (m + 1)) (!true) _ ⟨k, hk⟩, hyf]
              have h2 : y = fun _ ↦ false := funext hyf
              rw [h1, h2, orBool_false, orBool_false]
          rw [hrel]
          exact ih hm
        · have hm0 : m = 0 := by omega
          subst hm0
          rw [isKCanalizing_zero]
          trivial
    omega
  have hpos_Nnn : (0 : ℝ) < (numEssentialBooleanFuns n n : ℝ) := by
    rw [Nat.cast_pos, numEssentialBooleanFuns_def]
    classical
    refine Finset.card_pos.mpr ⟨orBool, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp
  have hlt_N : (numEssentialBooleanFuns n n : ℝ) < (numBooleanFuns n : ℝ) := by
    rw [Nat.cast_lt, numEssentialBooleanFuns_self_eq_sub, numBooleanFuns_eq_two_pow_two_pow]
    have hsum_pos : 0 < ∑ m ∈ Finset.range n, numEssentialBooleanFuns n m := by
      refine lt_of_lt_of_le (by norm_num : 0 < 2) ?_
      rw [← numEssentialBooleanFuns_zero n]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn)
    have hpow_pos : 0 < 2 ^ (2 ^ n) := Nat.pow_pos (by decide)
    omega
  exact div_lt_div_of_pos_left hpos_Cnn hpos_Nnn hlt_N

/-- **Remark 3.8 (boundary at $n = 0$)**: At $n = 0$, $N(0, 0) = N(0) = 2$ and
$\tilde{P}_{\text{NCF}}(0) = P_{\text{NCF}}(0) = 1$, showing `1 ≤ n` is sharp for strict `<`. -/
theorem naivePrevalenceNCF_zero_eq_prevalenceNCF_zero :
    naivePrevalenceNCF 0 = 1 ∧ prevalenceNCF 0 = 1 := by
  rw [naivePrevalenceNCF_def, prevalenceNCF_eq_numDepthBooleanFuns_div,
    numDepthBooleanFuns_small.1, numBooleanFuns_eq_two_pow_two_pow,
    numEssentialBooleanFuns_self_zero]
  norm_num

/-- **Remark 3.8 (all $n \ge 0$)**: For every $n \ge 0$, $\tilde{P}_{\text{NCF}}(n) \le
P_{\text{NCF}}(n)$. -/
theorem naivePrevalenceNCF_le_prevalenceNCF (n : ℕ) :
    naivePrevalenceNCF n ≤ prevalenceNCF n := by
  cases n with
  | zero =>
    rw [naivePrevalenceNCF_zero_eq_prevalenceNCF_zero.1,
      naivePrevalenceNCF_zero_eq_prevalenceNCF_zero.2]
  | succ m =>
    exact le_of_lt (naivePrevalenceNCF_lt_prevalenceNCF (Nat.succ_pos m))

/-- **Remark 3.8 ($n = 1$)**: $\Delta_{\text{canalizing}}(1) = \Delta_{\text{NCF}}(1) = -1$. -/
theorem log2FoldChange_n1 :
    log2FoldChangeCanalizing 1 = -1 ∧ log2FoldChangeNCF 1 = -1 := by
  have hp_can : prevalenceCanalizing 1 = 1 := by
    rw [prevalenceCanalizing_def, Finset.Icc_self, Finset.sum_singleton,
      numEssentialDepthBooleanFuns_n1.2.1, numEssentialBooleanFuns_self_one]
    norm_num
  have hp_ncf : prevalenceNCF 1 = 1 := by
    rw [prevalenceNCF_def, numEssentialDepthBooleanFuns_n1.2.1, numEssentialBooleanFuns_self_one]
    norm_num
  have htp_can : naivePrevalenceCanalizing 1 = (1 : ℝ) / 2 := by
    rw [naivePrevalenceCanalizing_def, Finset.Icc_self, Finset.sum_singleton,
      numDepthBooleanFuns_small.2.2.1, numBooleanFuns_eq_two_pow_two_pow]
    norm_num
  have htp_ncf : naivePrevalenceNCF 1 = (1 : ℝ) / 2 := by
    rw [naivePrevalenceNCF_def, numDepthBooleanFuns_small.2.2.1,
      numBooleanFuns_eq_two_pow_two_pow]
    norm_num
  rw [log2FoldChangeCanalizing_def, log2FoldChangeNCF_def, hp_can, htp_can, hp_ncf, htp_ncf]
  have hdiv : ((1 : ℝ) / 2) / 1 = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
  rw [hdiv, Real.logb_rpow (by norm_num) (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- **Remark 3.8 (Sign reversal of canalizing prevalence bias)**:
For $n \in \{1, 2\}$, canalizing functions are more frequent among non-degenerate functions
($\tilde{P}_{\text{canalizing}}(n) < P_{\text{canalizing}}(n)$), whereas for $n \in \{3, 4, 5\}$,
canalizing functions are less frequent among non-degenerate functions
($P_{\text{canalizing}}(n) < \tilde{P}_{\text{canalizing}}(n)$). -/
theorem canalizingPrevalence_bias_reversal :
    naivePrevalenceCanalizing 1 < prevalenceCanalizing 1 ∧
    naivePrevalenceCanalizing 2 < prevalenceCanalizing 2 ∧
    prevalenceCanalizing 3 < naivePrevalenceCanalizing 3 ∧
    prevalenceCanalizing 4 < naivePrevalenceCanalizing 4 ∧
    prevalenceCanalizing 5 < naivePrevalenceCanalizing 5 := by
  have h1 : naivePrevalenceCanalizing 1 < prevalenceCanalizing 1 := by
    rw [naivePrevalenceCanalizing_def, prevalenceCanalizing_def,
      Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
      numDepthBooleanFuns_small.2.2.1, numBooleanFuns_eq_two_pow_two_pow,
      numEssentialDepthBooleanFuns_n1.2.1, numEssentialBooleanFuns_self_one]
    norm_num
  have h2 : naivePrevalenceCanalizing 2 < prevalenceCanalizing 2 := by
    rw [naivePrevalenceCanalizing_def, prevalenceCanalizing_def]
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      numDepthBooleanFuns_small.2.2.2.2.1, numDepthBooleanFuns_small.2.2.2.2.2.1,
      numBooleanFuns_eq_two_pow_two_pow,
      numEssentialDepthBooleanFuns_n2.2.2.2.2.1, numEssentialDepthBooleanFuns_n2.2.2.2.2.2,
      numEssentialBooleanFuns_self_two]
    norm_num
  have h3 : prevalenceCanalizing 3 < naivePrevalenceCanalizing 3 := by
    rw [naivePrevalenceCanalizing_def, prevalenceCanalizing_def]
    have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      numDepthBooleanFuns_small.2.2.2.2.2.2.2.1,
      numDepthBooleanFuns_small.2.2.2.2.2.2.2.2.1,
      numDepthBooleanFuns_small.2.2.2.2.2.2.2.2.2,
      numBooleanFuns_eq_two_pow_two_pow,
      numEssentialDepthBooleanFuns_n3.2.1,
      numEssentialDepthBooleanFuns_n3.2.2.1,
      numEssentialDepthBooleanFuns_n3.2.2.2,
      numEssentialBooleanFuns_self_three]
    norm_num
  have h4 : prevalenceCanalizing 4 < naivePrevalenceCanalizing 4 := by
    rw [naivePrevalenceCanalizing_def, prevalenceCanalizing_def]
    have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide),
      numDepthBooleanFuns_n4.1, numDepthBooleanFuns_n4.2.1,
      numDepthBooleanFuns_n4.2.2.1, numDepthBooleanFuns_n4.2.2.2.1,
      numBooleanFuns_eq_two_pow_two_pow,
      numEssentialDepthBooleanFuns_n4.1, numEssentialDepthBooleanFuns_n4.2.1,
      numEssentialDepthBooleanFuns_n4.2.2.1, numEssentialDepthBooleanFuns_n4.2.2.2,
      numEssentialBooleanFuns_self_four]
    norm_num
  have h5 : prevalenceCanalizing 5 < naivePrevalenceCanalizing 5 := by
    rw [naivePrevalenceCanalizing_def, prevalenceCanalizing_def]
    have hIcc5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [hIcc5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      numDepthBooleanFuns_n5.1, numDepthBooleanFuns_n5.2.1, numDepthBooleanFuns_n5.2.2.1,
      numDepthBooleanFuns_n5.2.2.2.1, numDepthBooleanFuns_n5.2.2.2.2,
      numBooleanFuns_eq_two_pow_two_pow,
      numEssentialDepthBooleanFuns_n5.1, numEssentialDepthBooleanFuns_n5.2.1,
      numEssentialDepthBooleanFuns_n5.2.2.1, numEssentialDepthBooleanFuns_n5.2.2.2.1,
      numEssentialDepthBooleanFuns_n5.2.2.2.2,
      numEssentialBooleanFuns_self_five]
    norm_num
  exact ⟨h1, h2, h3, h4, h5⟩

end Remarks37And38

end Papers.arxiv_2510_26556
