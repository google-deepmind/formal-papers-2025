module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, "A Recursive Block Pillar
   Structure in the Kolakoski Sequence K(1,3)", arXiv:2504.13433 (v2),
   https://arxiv.org/abs/2504.13433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Smirnov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Basic Parity Properties of Blocks and Pillars for K(1,3)

This module formalizes the run-length generation operator `𝒢(R, s)` on the alphabet `{1, 3}`,
the recursive block sequences `B_n` and pillar sequences `P_n`, and their basic parity and
terminal-symbol properties for the Kolakoski sequence `K(1,3)` (`arXiv:2504.13433v2`).

## Main declarations

- `Papers.arxiv_2504_13433.altSkeleton13`: alternating word of length `m` on `{1, 3}` starting at
  `s` and alternating `s, 4 - s, s, ...`.
- `Papers.arxiv_2504_13433.genOp`: run-length generation operator `𝒢(R, s)` expanding a run-length
  vector `R : List ℕ` into runs of `s` and `4 - s`.
- `Papers.arxiv_2504_13433.block` and `Papers.arxiv_2504_13433.pillar`: mutually recursive block
  sequences `B_n` and pillar sequences `P_n` (`n ≥ 1`).
- `Papers.arxiv_2504_13433.odd_pillarLen`, `Papers.arxiv_2504_13433.getLast?_block`, and
  `Papers.arxiv_2504_13433.getLast?_pillar`: oddness of `|P_n|`, last symbol `1` of `B_n`, and
  last symbol `3` of `P_n`.

## Source correspondence

- `altSkeleton13`, `genOp`: Definition 2.1 (`def:gen_op`, `main.tex:94-100`).
- `r0`, `block`, `pillar`: Definition 2.2 (`def:B-P`, `main.tex:102-116`).
- `odd_pillarLen`, `getLast?_block`, `getLast?_pillar`: Lemma 3.1 (`lem:basic-properties`,
  `main.tex:128-135`).
- `odd_blockLen`, `getLast?_genOp_block_consistent`: Consistency-check remark
  (`main.tex:158-160`).
-/

public section

namespace Papers.arxiv_2504_13433

/-! ### Alternating Skeleton and Run-Length Generation Operator -/

/-- Alternating word of length `m` on `{1, 3}` starting with `s` at index `0` and alternating
between `s` and `4 - s`. -/
@[expose] def altSkeleton13 (s m : ℕ) : List ℕ :=
  List.ofFn fun i : Fin m ↦ if Even i.1 then s else 4 - s

/-- Definitional unfolding of `altSkeleton13`. -/
theorem altSkeleton13_def (s m : ℕ) :
    altSkeleton13 s m = List.ofFn fun i : Fin m ↦ if Even i.1 then s else 4 - s :=
  rfl

@[simp, grind =]
theorem altSkeleton13_zero (s : ℕ) : altSkeleton13 s 0 = [] := by
  simp [altSkeleton13]

@[simp, grind =]
theorem altSkeleton13_length (s m : ℕ) : (altSkeleton13 s m).length = m := by
  simp [altSkeleton13]

@[simp, grind =]
theorem altSkeleton13_succ {s : ℕ} (hs : s ≤ 4) (m : ℕ) :
    altSkeleton13 s (m + 1) = s :: altSkeleton13 (4 - s) m := by
  simp only [altSkeleton13, List.ofFn_succ, Fin.val_zero, Even.zero, ↓reduceIte,
    Fin.val_succ, Nat.even_add_one]
  refine congrArg (s :: ·) (congrArg List.ofFn (funext fun i ↦ ?_))
  by_cases hi : Even i.1
  · simp [hi]
  · simp [hi]
    omega

private theorem isChain_ne_altSkeleton13 {s : ℕ} (hs : s = 1 ∨ s = 3) (m : ℕ) :
    (altSkeleton13 s m).IsChain (· ≠ ·) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hs4 : s ≤ 4 := by omega
    rw [altSkeleton13_succ hs4]
    have hs' : 4 - s = 1 ∨ 4 - s = 3 := by omega
    cases m with
    | zero => simp
    | succ k =>
      have hs'4 : 4 - s ≤ 4 := by omega
      rw [altSkeleton13_succ hs'4, List.isChain_cons_cons]
      refine ⟨by omega, ?_⟩
      simpa [altSkeleton13_succ hs'4] using ih hs'

/-- Run-length generation operator `𝒢(R, s)` on the alphabet `{1, 3}`, expanding the run-length
vector `R : List ℕ` into consecutive runs alternating between `s` and `4 - s`. -/
@[expose] def genOp : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: R, s => List.replicate r s ++ genOp R (4 - s)

/-- Definitional unfolding of `genOp` on the empty list. -/
@[simp, grind =]
theorem genOp_nil (s : ℕ) : genOp [] s = [] := rfl

/-- Definitional unfolding of `genOp` on a cons list. -/
@[simp, grind =]
theorem genOp_cons (r : ℕ) (R : List ℕ) (s : ℕ) :
    genOp (r :: R) s = List.replicate r s ++ genOp R (4 - s) := rfl

private theorem expandRuns_eq_of_eq {c₁ c₂ : List ℕ} (h : c₁ = c₂)
    {ρ₁ : Fin c₁.length → ℕ} {ρ₂ : Fin c₂.length → ℕ}
    (hρ : ∀ t : Fin c₁.length, ρ₁ t = ρ₂ (t.cast (congrArg List.length h))) :
    List.expandRuns c₁ ρ₁ = List.expandRuns c₂ ρ₂ := by
  subst h
  exact congrArg (List.expandRuns c₁) (funext hρ)

/-- Characterization of `genOp` in terms of `List.expandRuns` on `altSkeleton13`. -/
theorem genOp_eq_expandRuns (R : List ℕ) {s : ℕ} (hs : s ≤ 4) :
    genOp R s = List.expandRuns (altSkeleton13 s R.length)
      (fun t ↦ R[t.1]'(by simpa [altSkeleton13_length] using t.isLt)) := by
  induction R generalizing s with
  | nil => simp [List.expandRuns_def]
  | cons r R ih =>
    rw [genOp_cons, ih (by omega)]
    have hskel : altSkeleton13 s (r :: R).length = s :: altSkeleton13 (4 - s) R.length := by
      rw [List.length_cons, altSkeleton13_succ hs]
    have hstep := expandRuns_eq_of_eq hskel
      (ρ₂ := fun t : Fin (s :: altSkeleton13 (4 - s) R.length).length ↦
        (r :: R)[t.1]'(by simpa [altSkeleton13_length] using t.isLt))
      (fun _ ↦ rfl)
    exact (hstep.trans (List.expandRuns_cons ..)).symm

@[simp, grind =]
theorem genOp_length (R : List ℕ) (s : ℕ) : (genOp R s).length = R.sum := by
  induction R generalizing s with
  | nil => simp
  | cons r R ih => simp [ih]

/-- Concatenation law for `genOp`: expanding `R₁ ++ R₂` from `s` expands `R₁` from `s` followed by
`R₂` from `s` if `R₁.length` is even and from `4 - s` if `R₁.length` is odd. -/
theorem genOp_append (R₁ R₂ : List ℕ) {s : ℕ} (hs : s = 1 ∨ s = 3) :
    genOp (R₁ ++ R₂) s = genOp R₁ s ++ genOp R₂ (if Even R₁.length then s else 4 - s) := by
  induction R₁ generalizing s with
  | nil => simp
  | cons r R₁ ih =>
    have hs' : 4 - s = 1 ∨ 4 - s = 3 := by omega
    rw [List.cons_append, genOp_cons, ih hs', genOp_cons, List.append_assoc, List.length_cons]
    by_cases h : Even R₁.length
    · simp [Nat.even_add_one, h]
    · have h4 : 4 - (4 - s) = s := by omega
      simp [Nat.even_add_one, h, h4]

/-- Applying `List.runLengths` to `genOp R s` recovers `R` whenever `s ∈ {1, 3}` and all run
lengths in `R` are positive. -/
theorem runLengths_genOp {R : List ℕ} {s : ℕ} (hs : s = 1 ∨ s = 3) (hR : ∀ r ∈ R, 1 ≤ r) :
    (genOp R s).runLengths = R := by
  rw [genOp_eq_expandRuns R (by omega),
    List.runLengths_expandRuns (isChain_ne_altSkeleton13 hs R.length)]
  · apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  · intro t
    exact hR _ (List.getElem_mem _)

/-- Every symbol appearing in `genOp R s` belongs to `{1, 3}` when `s ∈ {1, 3}`. -/
theorem mem_genOp_or {R : List ℕ} {s x : ℕ} (hs : s = 1 ∨ s = 3) (hx : x ∈ genOp R s) :
    x = 1 ∨ x = 3 := by
  induction R generalizing s with
  | nil => simp at hx
  | cons r R ih =>
    rw [genOp_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx'
    · exact hs
    · exact ih (by omega) hx'

private theorem count_genOp_one_aux (R : List ℕ) :
    (genOp R 1).count 1 = (∑ t : Fin R.length with Even t.1, R[t.1]) ∧
    (genOp R 3).count 1 = (∑ t : Fin R.length with Odd t.1, R[t.1]) := by
  induction R with
  | nil => simp
  | cons r R ih =>
    have h1 : (genOp (r :: R) 1).count 1 = r + (genOp R 3).count 1 := by
      simp [genOp_cons, List.count_append]
    have h3 : (genOp (r :: R) 3).count 1 = (genOp R 1).count 1 := by
      simp [genOp_cons, List.count_append, List.count_replicate]
    have hs1 : (∑ t : Fin (r :: R).length with Even t.1, (r :: R)[t.1]) =
        r + ∑ t : Fin R.length with Odd t.1, R[t.1] := by
      rw [Finset.sum_filter]
      change (∑ t : Fin (R.length + 1), if Even t.1 then (r :: R)[t.1] else 0) = _
      rw [Fin.sum_univ_succ]
      simp [Finset.sum_filter, Nat.even_add_one, Nat.not_even_iff_odd]
    have hs3 : (∑ t : Fin (r :: R).length with Odd t.1, (r :: R)[t.1]) =
        ∑ t : Fin R.length with Even t.1, R[t.1] := by
      rw [Finset.sum_filter]
      change (∑ t : Fin (R.length + 1), if Odd t.1 then (r :: R)[t.1] else 0) = _
      rw [Fin.sum_univ_succ]
      simp [Finset.sum_filter, Nat.odd_add_one, Nat.not_odd_iff_even]
    exact ⟨by rw [h1, ih.2, hs1], by rw [h3, ih.1, hs3]⟩

/-- Count of `1`s in `genOp R 3` equals the sum of entries of `R` at odd zero-based indices
(corresponding to even one-based indices). -/
theorem count_genOp_three_one (R : List ℕ) :
    (genOp R 3).count 1 = ∑ t : Fin R.length with Odd t.1, R[t.1] :=
  (count_genOp_one_aux R).2

private theorem getLast?_genOp_aux {R : List ℕ} {s : ℕ} (hs : s = 1 ∨ s = 3)
    (hR : ∀ r ∈ R, 1 ≤ r) (hne : R ≠ []) :
    (genOp R s).getLast? = some (if Odd R.length then s else 4 - s) := by
  induction R generalizing s with
  | nil => exact absurd rfl hne
  | cons r R ih =>
    have hr : 1 ≤ r := hR r (List.mem_cons_self ..)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    cases R with
    | nil =>
      simp [genOp_cons, List.getLast?_replicate]
    | cons r' R' =>
      have hs' : 4 - s = 1 ∨ 4 - s = 3 := by omega
      have hne' : r' :: R' ≠ [] := List.cons_ne_nil _ _
      have hlen_pos : 0 < (genOp (r' :: R') (4 - s)).length := by
        have hr' : 1 ≤ r' := hR r' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [genOp_length, List.sum_cons]
        omega
      have hnonempty : genOp (r' :: R') (4 - s) ≠ [] := List.length_pos_iff.mp hlen_pos
      rw [genOp_cons, List.getLast?_append_of_ne_nil _ hnonempty,
        ih hs' (fun x hx ↦ hR x (List.mem_cons_of_mem _ hx)) hne']
      simp only [List.length_cons]
      by_cases hodd : Odd R'.length
      · have hnot1 : ¬Odd (R'.length + 1) := by
          obtain ⟨m, hm⟩ := hodd
          rw [Nat.not_odd_iff_even]
          exact ⟨m + 1, by omega⟩
        have hodd2 : Odd (R'.length + 1 + 1) := by
          obtain ⟨m, hm⟩ := hodd
          exact ⟨m + 1, by omega⟩
        have h4 : 4 - (4 - s) = s := by omega
        simp [hnot1, hodd2, h4]
      · have heven : Even R'.length := Nat.not_odd_iff_even.mp hodd
        have hodd1 : Odd (R'.length + 1) := by
          obtain ⟨m, hm⟩ := heven
          exact ⟨m, by omega⟩
        have hnot2 : ¬Odd (R'.length + 1 + 1) := by
          obtain ⟨m, hm⟩ := heven
          rw [Nat.not_odd_iff_even]
          exact ⟨m + 1, by omega⟩
        simp [hodd1, hnot2]

/-- Terminal symbol of `genOp R s` when `s ∈ {1, 3}` and all run lengths in `R` are positive:
it equals `s` if `R.length` is odd and `4 - s` if `R.length` is even. -/
theorem getLast?_genOp {R : List ℕ} {s : ℕ} (hs : s = 1 ∨ s = 3)
    (hR : ∀ r ∈ R, 1 ≤ r) (hne : R ≠ []) :
    (genOp R s).getLast? = some (if Odd R.length then s else 4 - s) :=
  getLast?_genOp_aux hs hR hne

/-! ### Recursive Blocks and Pillars -/

/-- Initial run-length vector `R_0 = ⟨1, 3, 3, 3, 1⟩` corresponding to the first five terms of
`K(1,3)`. -/
@[expose] def r0 : List ℕ := [1, 3, 3, 3, 1]

/-- Definitional unfolding of `r0`. -/
theorem r0_def : r0 = [1, 3, 3, 3, 1] := rfl

mutual
  /-- Block sequence `B_n` (`n ≥ 1`) for `K(1,3)`, with `B_0 = []` by convention,
  `B_1 = 𝒢(R_0, 1)`, and `B_{n+1} = B_n · P_n · B_n` for `n ≥ 1`. -/
  @[expose] def block : ℕ → List ℕ
    | 0 => []
    | 1 => genOp r0 1
    | n + 2 => block (n + 1) ++ pillar (n + 1) ++ block (n + 1)

  /-- Pillar sequence `P_n` (`n ≥ 1`) for `K(1,3)`, with `P_0 = []` by convention,
  `P_1 = ⟨3⟩`, and `P_{n+1} = 𝒢(P_n, 3)` for `n ≥ 1`. -/
  @[expose] def pillar : ℕ → List ℕ
    | 0 => []
    | 1 => [3]
    | n + 2 => genOp (pillar (n + 1)) 3
end

@[simp, grind =]
theorem block_zero : block 0 = [] := rfl

@[simp, grind =]
theorem pillar_zero : pillar 0 = [] := rfl

@[simp, grind =]
theorem block_one : block 1 = [1, 3, 3, 3, 1, 1, 1, 3, 3, 3, 1] := by
  decide

@[simp, grind =]
theorem pillar_one : pillar 1 = [3] := rfl

/-- Recursive step for `block (n + 1)` when `1 ≤ n`. -/
theorem block_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    block (n + 1) = block n ++ pillar n ++ block n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Recursive step for `pillar (n + 1)` when `1 ≤ n`. -/
theorem pillar_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    pillar (n + 1) = genOp (pillar n) 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Length `L_n = |B_n|` of the `n`-th block. -/
@[expose] def blockLen (n : ℕ) : ℕ := (block n).length

/-- Length `m_n = |P_n|` of the `n`-th pillar. -/
@[expose] def pillarLen (n : ℕ) : ℕ := (pillar n).length

/-- Count `c_n = N_1(B_n)` of symbol `1` in the `n`-th block. -/
@[expose] def blockOneCount (n : ℕ) : ℕ := (block n).count 1

/-- Count `o_n = N_1(P_n)` of symbol `1` in the `n`-th pillar. -/
@[expose] def pillarOneCount (n : ℕ) : ℕ := (pillar n).count 1

/-- Count `N_3(B_n)` of symbol `3` in the `n`-th block. -/
@[expose] def blockThreeCount (n : ℕ) : ℕ := (block n).count 3

/-- Count `N_3(P_n)` of symbol `3` in the `n`-th pillar. -/
@[expose] def pillarThreeCount (n : ℕ) : ℕ := (pillar n).count 3

/-- Definitional unfolding of `blockLen`. -/
theorem blockLen_def (n : ℕ) : blockLen n = (block n).length := rfl

/-- Definitional unfolding of `pillarLen`. -/
theorem pillarLen_def (n : ℕ) : pillarLen n = (pillar n).length := rfl

/-- Definitional unfolding of `blockOneCount`. -/
theorem blockOneCount_def (n : ℕ) : blockOneCount n = (block n).count 1 := rfl

/-- Definitional unfolding of `pillarOneCount`. -/
theorem pillarOneCount_def (n : ℕ) : pillarOneCount n = (pillar n).count 1 := rfl

/-- Definitional unfolding of `blockThreeCount`. -/
theorem blockThreeCount_def (n : ℕ) : blockThreeCount n = (block n).count 3 := rfl

/-- Definitional unfolding of `pillarThreeCount`. -/
theorem pillarThreeCount_def (n : ℕ) : pillarThreeCount n = (pillar n).count 3 := rfl

/-! ### Alphabet Membership, Parity, and Terminal-Symbol Properties (Lemma 3.1) -/

/-- Every symbol appearing in `pillar n` belongs to `{1, 3}`. -/
theorem mem_pillar_or (n : ℕ) {x : ℕ} (hx : x ∈ pillar n) : x = 1 ∨ x = 3 := by
  induction n generalizing x with
  | zero => rw [pillar_zero] at hx; cases hx
  | succ n ih =>
    cases n with
    | zero =>
      rw [pillar_one] at hx
      simp only [List.mem_singleton] at hx
      exact Or.inr hx
    | succ k =>
      rw [pillar_succ_of_one_le (by omega)] at hx
      exact mem_genOp_or (Or.inr rfl) hx

/-- Every symbol appearing in `block n` belongs to `{1, 3}`. -/
theorem mem_block_or (n : ℕ) {x : ℕ} (hx : x ∈ block n) : x = 1 ∨ x = 3 := by
  induction n generalizing x with
  | zero => rw [block_zero] at hx; cases hx
  | succ n ih =>
    cases n with
    | zero =>
      rw [block_one] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    | succ k =>
      rw [block_succ_of_one_le (by omega), List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact ih hx
      · exact mem_pillar_or (k + 1) hx
      · exact ih hx

/-- Every entry of `pillar n` is at least `1`. -/
theorem one_le_of_mem_pillar (n : ℕ) {x : ℕ} (hx : x ∈ pillar n) : 1 ≤ x := by
  rcases mem_pillar_or n hx with rfl | rfl <;> omega

/-- Every entry of `block n` is at least `1`. -/
theorem one_le_of_mem_block (n : ℕ) {x : ℕ} (hx : x ∈ block n) : 1 ≤ x := by
  rcases mem_block_or n hx with rfl | rfl <;> omega

/-- For every `n ≥ 1`, the pillar length `m_n = |P_n|` is at least `1`. -/
theorem one_le_pillarLen {n : ℕ} (hn : 1 ≤ n) : 1 ≤ pillarLen n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => rw [pillarLen_def, pillar_one]; rfl
  | succ k ih =>
    have ih' : 1 ≤ (pillar (k + 1)).length := ih (by omega)
    rw [pillarLen_def, pillar_succ_of_one_le (by omega), genOp_length]
    have hne : pillar (k + 1) ≠ [] := List.length_pos_iff.mp (by omega)
    obtain ⟨a, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    have ha : 1 ≤ a := one_le_of_mem_pillar (k + 1) (by simp [hcons])
    rw [hcons, List.sum_cons]
    omega

/-- For every `n ≥ 1`, `pillar n` is nonempty. -/
theorem pillar_ne_nil {n : ℕ} (hn : 1 ≤ n) : pillar n ≠ [] := by
  have h := one_le_pillarLen hn
  rw [pillarLen_def] at h
  exact List.length_pos_iff.mp (by omega)

private theorem count_one_add_count_three {l : List ℕ} (hl : ∀ x ∈ l, x = 1 ∨ x = 3) :
    l.count 1 + l.count 3 = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : a = 1 ∨ a = 3 := hl a (List.mem_cons_self ..)
    have htl := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    rcases ha with rfl | rfl
    · rw [List.count_cons, List.count_cons, List.length_cons]
      simp only [beq_iff_eq, ↓reduceIte, OfNat.one_ne_ofNat]
      omega
    · rw [List.count_cons, List.count_cons, List.length_cons]
      simp only [beq_iff_eq, ↓reduceIte, OfNat.ofNat_ne_one]
      omega

private theorem sum_eq_count_one_add_three_mul_count_three {l : List ℕ}
    (hl : ∀ x ∈ l, x = 1 ∨ x = 3) :
    l.sum = l.count 1 + 3 * l.count 3 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : a = 1 ∨ a = 3 := hl a (List.mem_cons_self ..)
    have htl := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    rcases ha with rfl | rfl
    · rw [List.sum_cons, List.count_cons, List.count_cons]
      simp only [beq_iff_eq, ↓reduceIte, OfNat.one_ne_ofNat]
      omega
    · rw [List.sum_cons, List.count_cons, List.count_cons]
      simp only [beq_iff_eq, ↓reduceIte, OfNat.ofNat_ne_one]
      omega

/-- Partition of `pillarLen n` into counts of `1`s and `3`s. -/
theorem pillarOneCount_add_pillarThreeCount (n : ℕ) :
    pillarOneCount n + pillarThreeCount n = pillarLen n :=
  count_one_add_count_three fun _ hx ↦ mem_pillar_or n hx

/-- Partition of `blockLen n` into counts of `1`s and `3`s. -/
theorem blockOneCount_add_blockThreeCount (n : ℕ) :
    blockOneCount n + blockThreeCount n = blockLen n :=
  count_one_add_count_three fun _ hx ↦ mem_block_or n hx

/-- Sum of entries of `pillar n` in terms of symbol counts. -/
theorem sum_pillar_eq (n : ℕ) :
    (pillar n).sum = pillarOneCount n + 3 * pillarThreeCount n :=
  sum_eq_count_one_add_three_mul_count_three fun _ hx ↦ mem_pillar_or n hx

/-- Sum of entries of `block n` in terms of symbol counts. -/
theorem sum_block_eq (n : ℕ) :
    (block n).sum = blockOneCount n + 3 * blockThreeCount n :=
  sum_eq_count_one_add_three_mul_count_three fun _ hx ↦ mem_block_or n hx

/-- **Lemma 3.1 (i)**: For every `n ≥ 1`, the pillar length `|P_n|` is odd. -/
theorem odd_pillarLen {n : ℕ} (hn : 1 ≤ n) : Odd (pillarLen n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    rw [pillarLen_def, pillar_one]
    exact odd_one
  | succ k ih =>
    have hlen : pillarLen (k + 2) = pillarLen (k + 1) + 2 * pillarThreeCount (k + 1) := by
      have h1 := sum_pillar_eq (k + 1)
      have h2 := pillarOneCount_add_pillarThreeCount (k + 1)
      rw [pillarLen_def, pillar_succ_of_one_le (by omega), genOp_length]
      omega
    rw [hlen]
    obtain ⟨m, hm⟩ := ih (by omega)
    exact ⟨m + pillarThreeCount (k + 1), by omega⟩

/-- **Lemma 3.1 (ii)**: For every `n ≥ 1`, the last symbol of `B_n` is `1`. -/
theorem getLast?_block {n : ℕ} (hn : 1 ≤ n) : (block n).getLast? = some 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' := ih (by omega)
    have hne : block (k + 1) ≠ [] := fun h ↦ by simp [h] at ih'
    rw [block_succ_of_one_le (by omega),
      List.getLast?_append_of_ne_nil (block (k + 1) ++ pillar (k + 1)) hne]
    exact ih'

/-- **Lemma 3.1 (iii)**: For every `n ≥ 1`, the last symbol of `P_n` is `3`. -/
theorem getLast?_pillar {n : ℕ} (hn : 1 ≤ n) : (pillar n).getLast? = some 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pillar_succ_of_one_le (by omega),
      getLast?_genOp (Or.inr rfl) (fun _ hx ↦ one_le_of_mem_pillar (k + 1) hx)
        (pillar_ne_nil (by omega))]
    have hodd : Odd (pillar (k + 1)).length := by
      simpa [pillarLen_def] using odd_pillarLen (by omega : 1 ≤ k + 1)
    simp [hodd]

/-- For every `n ≥ 1`, `block n` is nonempty. -/
theorem block_ne_nil {n : ℕ} (hn : 1 ≤ n) : block n ≠ [] := by
  have h := getLast?_block hn
  exact fun hnil ↦ by simp [hnil] at h

/-- For every `n ≥ 1`, the block length `L_n = |B_n|` is at least `11`. -/
theorem eleven_le_blockLen {n : ℕ} (hn : 1 ≤ n) : 11 ≤ blockLen n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' := ih (by omega)
    rw [blockLen_def, block_succ_of_one_le (by omega), List.length_append, List.length_append]
    rw [blockLen_def] at ih'
    have hp := one_le_pillarLen (by omega : 1 ≤ k + 1)
    rw [pillarLen_def] at hp
    omega

/-- **Remark (Consistency check)**: For every `n ≥ 1`, the block length `L_n = |B_n|` is odd. -/
theorem odd_blockLen {n : ℕ} (hn : 1 ≤ n) : Odd (blockLen n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hlen : blockLen (k + 2) = 2 * blockLen (k + 1) + pillarLen (k + 1) := by
      rw [blockLen_def, block_succ_of_one_le (by omega), List.length_append, List.length_append,
        blockLen_def, pillarLen_def]
      omega
    rw [hlen]
    obtain ⟨m, hm⟩ := odd_pillarLen (by omega : 1 ≤ k + 1)
    exact ⟨blockLen (k + 1) + m, by omega⟩

/-- **Remark (Consistency check)**: Because `|B_n|` is odd and `B_n` ends in `1`, `𝒢(R(B_n), 1)`
also ends in `1`. -/
theorem getLast?_genOp_block_consistent {n : ℕ} (hn : 1 ≤ n) :
    (genOp (block n) 1).getLast? = some 1 := by
  rw [getLast?_genOp (Or.inl rfl) (fun _ hx ↦ one_le_of_mem_block n hx) (block_ne_nil hn)]
  have hodd : Odd (block n).length := by
    simpa [blockLen_def] using odd_blockLen hn
  simp [hodd]

end Papers.arxiv_2504_13433
