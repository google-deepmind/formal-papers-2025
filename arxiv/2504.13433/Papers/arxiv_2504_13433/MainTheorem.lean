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

public import Papers.arxiv_2504_13433.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Constructions

/-!
# Main Theorem: Recursive Block–Pillar Generation of K(1,3)

This module proves the main structural theorem of `arXiv:2504.13433v2`: every block `B_n` (`n ≥ 1`)
is a prefix of the Kolakoski sequence `K(1,3)`, satisfies the self-generation relation
`B_{n+1} = 𝒢(R(B_n), 1)`, and converges to `K(1,3)` as `n → ∞`. It also establishes existence and
uniqueness of `K(1,3)` from its defining run-length self-consistency property.

## Main declarations

- `Papers.arxiv_2504_13433.IsKolakoski13`: defining predicate for the infinite Kolakoski sequence
  `K(1,3)` over `{1, 3}` starting with `1` and equaling its own run-length encoding.
- `Papers.arxiv_2504_13433.kolakoski13`: constructive definition of `K(1,3) : ℕ → ℕ` from the
  nested tower of blocks `B_n`.
- `Papers.arxiv_2504_13433.block_succ_eq_genOp`: Theorem 4.1 (ii), `B_{n+1} = 𝒢(R(B_n), 1)`.
- `Papers.arxiv_2504_13433.block_eq_prefix_kolakoski13`: Theorem 4.1 (i), `B_n` is the prefix of
  `K(1,3)` of length `|B_n|`.
- `Papers.arxiv_2504_13433.tendsto_extendBlock_kolakoski13`: convergence
  `lim_{n → ∞} B_n = K(1,3)` in the product topology on `ℕ → ℕ`.
- `Papers.arxiv_2504_13433.isKolakoski13_kolakoski13` and
  `Papers.arxiv_2504_13433.kolakoski13_unique`: existence and uniqueness of `K(1,3)`.

## Source correspondence

- `IsKolakoski13`, `isKolakoski13_kolakoski13`, `kolakoski13_unique`: Section 1 (`main.tex:69-82`).
- `block_eq_prefix_kolakoski13`, `block_succ_eq_genOp`, `tendsto_extendBlock_kolakoski13`:
  Theorem 4.1 (`thm:main`, `main.tex:165-172`).
-/

public section

namespace Papers.arxiv_2504_13433

/-! ### Prefix Tower of Blocks and Theorem 4.1 (ii) -/

/-- Each block `B_n` (`n ≥ 1`) is a prefix of `B_{n+1}`. -/
theorem block_prefix_block_succ {n : ℕ} (hn : 1 ≤ n) : block n <+: block (n + 1) := by
  rw [block_succ_of_one_le hn, List.append_assoc]
  exact List.prefix_append (block n) (pillar n ++ block n)

/-- For `1 ≤ m ≤ n`, `B_m` is a prefix of `B_n`. -/
theorem block_prefix_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : block m <+: block n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact List.prefix_refl _
    · exact (ih (by omega)).trans (block_prefix_block_succ (by omega))

/-- Agreement of entries between `B_m` and `B_n` for `1 ≤ m ≤ n`. -/
theorem getElem_block_eq_of_le {m n i : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hi : i < blockLen m) :
    (block m)[i]'hi =
      (block n)[i]'(lt_of_lt_of_le hi (block_prefix_of_le hm hmn).length_le) :=
  (block_prefix_of_le hm hmn).getElem hi

/-- Linear lower bound `i + 11 ≤ blockLen (i + 1)`, ensuring `i < blockLen (i + 1)`. -/
theorem add_eleven_le_blockLen_succ (i : ℕ) : i + 11 ≤ blockLen (i + 1) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hlen : blockLen (i + 1 + 1) = 2 * blockLen (i + 1) + pillarLen (i + 1) := by
      rw [blockLen_def, block_succ_of_one_le (by omega : 1 ≤ i + 1), List.length_append,
        List.length_append, blockLen_def, pillarLen_def]
      omega
    have hp := one_le_pillarLen (by omega : 1 ≤ i + 1)
    omega

/-- Index `i` is strictly less than `blockLen (i + 1)`. -/
theorem index_lt_blockLen_succ (i : ℕ) : i < blockLen (i + 1) := by
  have h := add_eleven_le_blockLen_succ i
  omega

/-- **Theorem 4.1 (ii)**: For all `n ≥ 1`, `B_{n+1} = 𝒢(R(B_n), 1)`. -/
theorem block_succ_eq_genOp {n : ℕ} (hn : 1 ≤ n) : block (n + 1) = genOp (block n) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' : block (k + 2) = genOp (block (k + 1)) 1 := ih (by omega)
    have hoddB : ¬Even (block (k + 1)).length :=
      Nat.not_even_iff_odd.mpr
        (by simpa [blockLen_def] using odd_blockLen (by omega : 1 ≤ k + 1))
    have hoddP : ¬Even (pillar (k + 1)).length :=
      Nat.not_even_iff_odd.mpr
        (by simpa [pillarLen_def] using odd_pillarLen (by omega : 1 ≤ k + 1))
    calc
      block (k + 1 + 1 + 1)
          = block (k + 2) ++ pillar (k + 2) ++ block (k + 2) :=
            block_succ_of_one_le (by omega : 1 ≤ k + 2)
      _ = genOp (block (k + 1)) 1 ++ genOp (pillar (k + 1)) 3 ++ genOp (block (k + 1)) 1 := by
            rw [ih', pillar_succ_of_one_le (by omega : 1 ≤ k + 1)]
      _ = genOp (block (k + 1)) 1 ++ (genOp (pillar (k + 1)) 3 ++ genOp (block (k + 1)) 1) := by
            rw [List.append_assoc]
      _ = genOp (block (k + 1)) 1 ++ genOp (pillar (k + 1) ++ block (k + 1)) 3 := by
            rw [genOp_append (pillar (k + 1)) (block (k + 1)) (Or.inr rfl),
              ite_eq_right (fun h ↦ absurd h hoddP)]
      _ = genOp (block (k + 1) ++ (pillar (k + 1) ++ block (k + 1))) 1 := by
            rw [genOp_append (block (k + 1)) (pillar (k + 1) ++ block (k + 1)) (Or.inl rfl),
              ite_eq_right (fun h ↦ absurd h hoddB)]
      _ = genOp (block (k + 1 + 1)) 1 := by
            rw [block_succ_of_one_le (by omega : 1 ≤ k + 1), List.append_assoc]

/-! ### Construction of K(1,3), Uniqueness, and Theorem 4.1 (i) -/

/-- Defining predicate for the infinite Kolakoski sequence `K(1,3)` over `{1, 3}`:
all entries lie in `{1, 3}`, the initial entry is `1`, and for every `m ≥ 1`, expanding the first
`m` entries as run lengths starting with `1` reproduces the corresponding prefix of `s`. -/
def IsKolakoski13 (s : ℕ → ℕ) : Prop :=
  (∀ i : ℕ, s i = 1 ∨ s i = 3) ∧
  s 0 = 1 ∧
  ∀ m : ℕ, 1 ≤ m →
    let R := List.ofFn fun i : Fin m ↦ s i.1
    List.ofFn (fun i : Fin (genOp R 1).length ↦ s i.1) = genOp R 1

/-- Definitional unfolding of `IsKolakoski13`. -/
theorem isKolakoski13_def (s : ℕ → ℕ) :
    IsKolakoski13 s ↔
      (∀ i : ℕ, s i = 1 ∨ s i = 3) ∧
      s 0 = 1 ∧
      ∀ m : ℕ, 1 ≤ m →
        let R := List.ofFn fun i : Fin m ↦ s i.1
        List.ofFn (fun i : Fin (genOp R 1).length ↦ s i.1) = genOp R 1 :=
  Iff.rfl

/-- Constructive definition of the Kolakoski sequence `K(1,3) : ℕ → ℕ` from the growing tower
of blocks `B_n`. -/
@[expose] def kolakoski13 (i : ℕ) : ℕ :=
  (block (i + 1))[i]'(index_lt_blockLen_succ i)

/-- Definitional unfolding of `kolakoski13`. -/
theorem kolakoski13_def (i : ℕ) :
    kolakoski13 i = (block (i + 1))[i]'(index_lt_blockLen_succ i) := rfl

/-- Every entry `kolakoski13 i` agrees with `(block n)[i]` whenever `n ≥ 1` and `i < |B_n|`. -/
theorem kolakoski13_eq_getElem_block {n i : ℕ} (hn : 1 ≤ n) (hi : i < blockLen n) :
    kolakoski13 i = (block n)[i]'hi := by
  unfold kolakoski13
  by_cases hle : i + 1 ≤ n
  · exact getElem_block_eq_of_le (by omega) hle (index_lt_blockLen_succ i)
  · exact (getElem_block_eq_of_le hn (by omega) hi).symm

/-- **Theorem 4.1 (i)**: For every `n ≥ 1`, `B_n` is the prefix of `K(1,3)` of length `|B_n|`. -/
theorem block_eq_prefix_kolakoski13 {n : ℕ} (hn : 1 ≤ n) :
    block n = List.ofFn fun i : Fin (blockLen n) ↦ kolakoski13 i.1 := by
  apply List.ext_getElem
  · simp [blockLen_def]
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    exact (kolakoski13_eq_getElem_block hn h₁).symm

/-- Zero-padded sequence representation of the `n`-th block `B_n` as a function `ℕ → ℕ`. -/
@[expose] def extendBlock (n i : ℕ) : ℕ :=
  (block n).getD i 0

/-- Definitional unfolding of `extendBlock`. -/
theorem extendBlock_def (n i : ℕ) : extendBlock n i = (block n).getD i 0 := rfl

/-- **Theorem 4.1 (Limit)**: Every coordinate of `B_n` eventually stabilizes to `K(1,3)`, so
`B_n → K(1,3)` as `n → ∞` in the product topology on `ℕ → ℕ`. -/
theorem tendsto_extendBlock_kolakoski13 :
    Filter.Tendsto extendBlock Filter.atTop (nhds kolakoski13) := by
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_atTop_nhds.mpr fun U hU hUi ↦ ?_
  refine ⟨i + 1, fun n hn ↦ ?_⟩
  have hlt : i < blockLen n := lt_of_lt_of_le (index_lt_blockLen_succ i)
    ((block_prefix_of_le (by omega) hn).length_le)
  have heq : extendBlock n i = kolakoski13 i := by
    simp only [extendBlock, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
    exact (kolakoski13_eq_getElem_block (by omega) hlt).symm
  rwa [heq]

private theorem genOp_prefix_of_prefix {R₁ R₂ : List ℕ} (h : R₁ <+: R₂) (s : ℕ) :
    genOp R₁ s <+: genOp R₂ s := by
  obtain ⟨T, rfl⟩ := h
  induction R₁ generalizing s with
  | nil => simp
  | cons r R₁ ih =>
    rw [List.cons_append, genOp_cons, genOp_cons]
    obtain ⟨U, hU⟩ := ih (4 - s)
    refine ⟨U, ?_⟩
    rw [List.append_assoc, hU]

/-- `kolakoski13` satisfies the defining Kolakoski self-generation predicate `IsKolakoski13`. -/
theorem isKolakoski13_kolakoski13 : IsKolakoski13 kolakoski13 := by
  refine ⟨fun i ↦ mem_block_or (i + 1) (List.getElem_mem _), by decide, fun m hm ↦ ?_⟩
  set R := List.ofFn fun i : Fin m ↦ kolakoski13 i.1
  have hR_pref : R <+: block m := by
    have hpref_len : m ≤ blockLen m := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h := add_eleven_le_blockLen_succ k
      omega
    rw [block_eq_prefix_kolakoski13 hm]
    refine ⟨List.ofFn fun i : Fin (blockLen m - m) ↦ kolakoski13 (m + i.1), ?_⟩
    apply List.ext_getElem
    · simp only [R, List.length_append, List.length_ofFn]
      omega
    · intro i h₁ h₂
      have hR_len : R.length = m := by simp [R]
      by_cases hi : i < m
      · have hiR : i < R.length := by omega
        rw [List.getElem_append_left hiR]
        simp [R]
      · have hge : R.length ≤ i := by omega
        rw [List.getElem_append_right hge]
        simp [R, hR_len, Nat.add_sub_of_le (Nat.not_lt.mp hi)]
  have hgen_pref : genOp R 1 <+: block (m + 1) := by
    rw [block_succ_eq_genOp hm]
    exact genOp_prefix_of_prefix hR_pref 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    have hlt_block : i < blockLen (m + 1) := lt_of_lt_of_le h₂ hgen_pref.length_le
    rw [kolakoski13_eq_getElem_block (by omega) hlt_block]
    exact (hgen_pref.getElem h₂).symm

private theorem isKolakoski13_prefix_r0 {s : ℕ → ℕ} (hs : IsKolakoski13 s) :
    (List.ofFn fun i : Fin 5 ↦ s i.1) = r0 := by
  rcases hs with ⟨hmem, hs0, hself⟩
  have hgen11 : genOp [1, 1] 1 = [1, 3] := by decide
  have hgen13 : genOp [1, 3] 1 = [1, 3, 3, 3] := by decide
  have hgen1333 : genOp [1, 3, 3, 3] 1 = [1, 3, 3, 3, 1, 1, 1, 3, 3, 3] := by decide
  have hs1 : s 1 = 3 := by
    rcases hmem 1 with h1 | h3
    · exfalso
      have h2 := hself 2 (by omega)
      dsimp only at h2
      have hR2 : (List.ofFn fun i : Fin 2 ↦ s i.1) = [1, 1] := by
        apply List.ext_getElem
        · simp
        · intro i h₁ h₂
          rcases i with _ | _ | i <;> simp [hs0, h1]
      rw [hR2, hgen11] at h2
      have h1_eq := congrArg (fun l : List ℕ ↦ l[1]?) h2
      simp only [List.getElem?_ofFn, List.length_cons, List.length_nil, Nat.reduceAdd,
        Nat.one_lt_ofNat, ↓reduceDIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h1_eq
      omega
    · exact h3
  have h2 := hself 2 (by omega)
  dsimp only at h2
  have hR2 : (List.ofFn fun i : Fin 2 ↦ s i.1) = [1, 3] := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rcases i with _ | _ | i <;> simp [hs0, hs1]
  rw [hR2, hgen13] at h2
  have hs2 : s 2 = 3 := by
    have h2_eq := congrArg (fun l : List ℕ ↦ l[2]?) h2
    simpa only [List.getElem?_ofFn, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceLT, ↓reduceDIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] using h2_eq
  have hs3 : s 3 = 3 := by
    have h3_eq := congrArg (fun l : List ℕ ↦ l[3]?) h2
    simpa only [List.getElem?_ofFn, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceLT, ↓reduceDIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] using h3_eq
  have h4 := hself 4 (by omega)
  dsimp only at h4
  have hR4 : (List.ofFn fun i : Fin 4 ↦ s i.1) = [1, 3, 3, 3] := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rcases i with _ | _ | _ | _ | i <;> simp [hs0, hs1, hs2, hs3]
  rw [hR4, hgen1333] at h4
  have hs4 : s 4 = 1 := by
    have h4_eq := congrArg (fun l : List ℕ ↦ l[4]?) h4
    simpa only [List.getElem?_ofFn, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceLT, ↓reduceDIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] using h4_eq
  apply List.ext_getElem
  · simp [r0_def]
  · intro i h₁ h₂
    rcases i with _ | _ | _ | _ | _ | i <;> simp [r0_def, hs0, hs1, hs2, hs3, hs4]

/-- Any sequence `s` satisfying `IsKolakoski13 s` has `B_n` as its prefix of length `|B_n|`
for every `n ≥ 1`. -/
theorem block_eq_prefix_of_isKolakoski13 {s : ℕ → ℕ} (hs : IsKolakoski13 s) {n : ℕ} (hn : 1 ≤ n) :
    block n = List.ofFn fun i : Fin (blockLen n) ↦ s i.1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    have h5 := hs.2.2 5 (by omega)
    rw [isKolakoski13_prefix_r0 hs] at h5
    exact h5.symm
  | succ k ih =>
    have ih' := ih (by omega)
    have hlen_pos : 1 ≤ blockLen (k + 1) := le_trans (by omega) (eleven_le_blockLen (by omega))
    have hstep := hs.2.2 (blockLen (k + 1)) hlen_pos
    dsimp only at hstep
    have hR : (List.ofFn fun i : Fin (blockLen (k + 1)) ↦ s i.1) = block (k + 1) := ih'.symm
    rw [hR, ← block_succ_eq_genOp (by omega)] at hstep
    exact hstep.symm

/-- **Uniqueness of K(1,3)**: `kolakoski13` is the unique sequence over `{1, 3}` beginning with `1`
that equals its own run-length encoding. -/
theorem kolakoski13_unique {s : ℕ → ℕ} (hs : IsKolakoski13 s) : s = kolakoski13 := by
  funext i
  have h1 := block_eq_prefix_of_isKolakoski13 hs (by omega : 1 ≤ i + 1)
  have h2 := block_eq_prefix_kolakoski13 (by omega : 1 ≤ i + 1)
  have hi : i < blockLen (i + 1) := index_lt_blockLen_succ i
  have h1i := congrArg (fun l : List ℕ ↦ l[i]?) h1
  have h2i := congrArg (fun l : List ℕ ↦ l[i]?) h2
  simp only [List.getElem?_ofFn, hi, ↓reduceDIte] at h1i h2i
  exact Option.some.inj (h1i.symm.trans h2i)

/-- Existence and uniqueness of the Kolakoski sequence `K(1,3)`. -/
theorem existsUnique_isKolakoski13 : ∃! s : ℕ → ℕ, IsKolakoski13 s :=
  ⟨kolakoski13, isKolakoski13_kolakoski13, fun _ hs ↦ kolakoski13_unique hs⟩

end Papers.arxiv_2504_13433
