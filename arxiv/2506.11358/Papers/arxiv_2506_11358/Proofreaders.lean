module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Cardinalities in
   proofreading", arXiv:2506.11358, https://arxiv.org/abs/2506.11358. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.PiLex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Realistic Models of Proofreaders

Formalizes Section 1 (Definitions 1.1 and 1.3, Propositions 1.2 and 1.4) of Martin Klazar,
"Cardinalities in proofreading" (`arXiv:2506.11358`).

## Main declarations

- `Papers.arxiv_2506_11358.hammingWeight`: number of `1`s in a binary $n$-tuple.
- `Papers.arxiv_2506_11358.coordProd`: coordinatewise product $P(\overline{a}, \overline{b})$
  on binary $n$-tuples.
- `Papers.arxiv_2506_11358.lexTuple` and `Papers.arxiv_2506_11358.lexTupleEquiv`:
  lexicographic enumeration of $[l]^n$.
- `Papers.arxiv_2506_11358.Proofreader` and
  `Papers.arxiv_2506_11358.canonicalProofreader`: the $(p, n)$-proofreader
  $\mathcal{P} = (P, \overline{s})$ (Definition 1.1).
- `Papers.arxiv_2506_11358.prop_runs`: exact detection frequency $p^{|I|}$ across the $N = l^n$
  runs of a $(p, n)$-proofreader (Proposition 1.2).
- `Papers.arxiv_2506_11358.TwoProofreaders` and
  `Papers.arxiv_2506_11358.canonicalTwoProofreaders`: two $(p, q, n)$-proofreaders
  $\mathcal{R} = (P, \overline{S})$ (Definition 1.3).
- `Papers.arxiv_2506_11358.prop_twoProof_fst`, `Papers.arxiv_2506_11358.prop_twoProof_snd`,
  `Papers.arxiv_2506_11358.prop_twoProof_both`: marginal and joint detection frequencies
  $p^{|I|}$, $q^{|I|}$, and $(pq)^{|I|}$ across the $MN$ paired runs (Proposition 1.4).

## Source correspondence

- Definition 1.1 (`proofread2.tex:94-126`): `Proofreader`,
  `canonicalProofreader`.
- Proposition 1.2 (`proofread2.tex:151-160`): `prop_runs`.
- Definition 1.3 (`proofread2.tex:180-203`): `TwoProofreaders`,
  `canonicalTwoProofreaders`.
- Proposition 1.4 (`proofread2.tex:217-250`): `prop_twoProof_fst`,
  `prop_twoProof_snd`, `prop_twoProof_both`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2506_11358

/-! ### Binary $n$-tuples, Hamming weight, and coordinatewise detection -/

/-- Number of `1` entries in a binary $n$-tuple $\overline{b} \in \{0, 1\}^n$. -/
@[expose] def hammingWeight {n : ℕ} (b : Fin n → Fin 2) : ℕ :=
  ∑ i : Fin n, (b i).val

theorem hammingWeight_def {n : ℕ} (b : Fin n → Fin 2) :
    hammingWeight b = ∑ i : Fin n, (b i).val := rfl

@[simp]
lemma hammingWeight_zero (n : ℕ) : hammingWeight (fun _ : Fin n ↦ (0 : Fin 2)) = 0 := by
  simp [hammingWeight]

lemma hammingWeight_eq_card_ones {n : ℕ} (b : Fin n → Fin 2) :
    hammingWeight b = (Finset.univ.filter (fun i : Fin n ↦ b i = 1)).card := by
  rw [hammingWeight, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize b i = x
  fin_cases x <;> simp

/-- Coordinatewise detection map $P(\overline{a}, \overline{b})_i = \overline{a}_i \overline{b}_i$
on binary $n$-tuples. -/
@[expose] def coordProd {n : ℕ} (a b : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i ↦ a i * b i

theorem coordProd_def {n : ℕ} (a b : Fin n → Fin 2) :
    coordProd a b = fun i ↦ a i * b i := rfl

@[simp]
lemma coordProd_apply {n : ℕ} (a b : Fin n → Fin 2) (i : Fin n) :
    coordProd a b i = a i * b i := rfl

lemma coordProd_eq_one_iff {n : ℕ} (a b : Fin n → Fin 2) (i : Fin n) :
    coordProd a b i = 1 ↔ a i = 1 ∧ b i = 1 := by
  simp only [coordProd_apply]
  generalize a i = x
  generalize b i = y
  fin_cases x <;> fin_cases y <;> simp

lemma hammingWeight_coordProd_eq_card {n : ℕ} (s t : Fin n → Fin 2) :
    hammingWeight (coordProd s t) =
      ((Finset.univ.filter (fun i : Fin n ↦ t i = 1)).filter (fun i ↦ s i = 1)).card := by
  rw [hammingWeight_eq_card_ones, Finset.filter_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, coordProd_eq_one_iff, and_comm]

lemma hammingWeight_coordProd_nested_eq_card {n : ℕ} (s u t : Fin n → Fin 2) :
    hammingWeight (coordProd s (coordProd u t)) =
      ((Finset.univ.filter (fun i : Fin n ↦ t i = 1)).filter
        (fun i ↦ s i = 1 ∧ u i = 1)).card := by
  rw [hammingWeight_eq_card_ones, Finset.filter_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, coordProd_eq_one_iff]
  tauto

/-! ### Lexicographic enumeration of $[l]^n$ -/

/-- Lexicographic enumeration of $n$-tuples over `Fin l`, mapping `0 ↦ (0, ..., 0)` up to
`l ^ n - 1 ↦ (l - 1, ..., l - 1)`. -/
@[expose] def lexTuple (l : ℕ) : (n : ℕ) → Fin (l ^ n) → (Fin n → Fin l)
  | 0, _ => Fin.elim0
  | n + 1, j =>
    have hl : 0 < l := Nat.pos_of_ne_zero fun h ↦ by
      subst h
      simp at j
      exact Nat.not_lt_zero _ j.isLt
    have hpow : 0 < l ^ n := Nat.pow_pos hl
    Fin.cons ⟨j.val / l ^ n, (Nat.div_lt_iff_lt_mul hpow).mpr
      (by simpa [pow_succ'] using j.isLt)⟩
      (lexTuple l n ⟨j.val % l ^ n, Nat.mod_lt _ hpow⟩)

/-- Inverse of `lexTuple`, sending an $n$-tuple over `Fin l` to its lexicographic index in
`Fin (l ^ n)`. -/
@[expose] def lexTupleInv (l : ℕ) : (n : ℕ) → (Fin n → Fin l) → Fin (l ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, u =>
    have hl : 0 < l := Fin.pos (u 0)
    have hpow : 0 < l ^ n := Nat.pow_pos hl
    ⟨(u 0).val * l ^ n + (lexTupleInv l n (Fin.tail u)).val, by
      have h1 : (u 0).val + 1 ≤ l := (u 0).isLt
      have h2 : (lexTupleInv l n (Fin.tail u)).val < l ^ n :=
        (lexTupleInv l n (Fin.tail u)).isLt
      calc (u 0).val * l ^ n + (lexTupleInv l n (Fin.tail u)).val
        _ < (u 0).val * l ^ n + l ^ n := Nat.add_lt_add_left h2 _
        _ = ((u 0).val + 1) * l ^ n := by ring
        _ ≤ l * l ^ n := Nat.mul_le_mul_right _ h1
        _ = l ^ (n + 1) := (pow_succ' l n).symm⟩

lemma lexTuple_left_inv (l : ℕ) :
    ∀ (n : ℕ) (j : Fin (l ^ n)), lexTupleInv l n (lexTuple l n j) = j
  | 0, j => by
    have hj : j.val < 1 := by simpa using j.isLt
    ext
    simp only [lexTupleInv]
    omega
  | n + 1, j => by
    ext
    simp only [lexTuple, lexTupleInv, Fin.cons_zero, Fin.tail_cons]
    rw [lexTuple_left_inv l n]
    simpa [Nat.mul_comm] using Nat.div_add_mod j.val (l ^ n)

lemma lexTuple_right_inv (l : ℕ) :
    ∀ (n : ℕ) (u : Fin n → Fin l), lexTuple l n (lexTupleInv l n u) = u
  | 0, u => by
    ext i
    exact Fin.elim0 i
  | n + 1, u => by
    have hl : 0 < l := Fin.pos (u 0)
    have hpow : 0 < l ^ n := Nat.pow_pos hl
    have htail := (lexTupleInv l n (Fin.tail u)).isLt
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [lexTuple, lexTupleInv, Fin.cons_zero]
      rw [Nat.mul_comm, Nat.mul_add_div hpow, Nat.div_eq_of_lt htail, add_zero]
    · intro k
      simp only [lexTuple, lexTupleInv, Fin.cons_succ]
      have hmod : ((u 0).val * l ^ n + (lexTupleInv l n (Fin.tail u)).val) % l ^ n =
          (lexTupleInv l n (Fin.tail u)).val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt htail]
      have hfin : (⟨((u 0).val * l ^ n + (lexTupleInv l n (Fin.tail u)).val) % l ^ n,
          Nat.mod_lt _ hpow⟩ : Fin (l ^ n)) = lexTupleInv l n (Fin.tail u) :=
        Fin.ext hmod
      rw [hfin, lexTuple_right_inv l n]
      exact rfl

/-- Bijection between `Fin (l ^ n)` and `Fin n → Fin l` via lexicographic order. -/
@[expose] def lexTupleEquiv (l n : ℕ) : Fin (l ^ n) ≃ (Fin n → Fin l) where
  toFun := lexTuple l n
  invFun := lexTupleInv l n
  left_inv := lexTuple_left_inv l n
  right_inv := lexTuple_right_inv l n

theorem lexTupleEquiv_apply (l n : ℕ) (j : Fin (l ^ n)) :
    lexTupleEquiv l n j = lexTuple l n j := rfl

theorem lexTupleEquiv_symm_apply (l n : ℕ) (u : Fin n → Fin l) :
    (lexTupleEquiv l n).symm u = lexTupleInv l n u := rfl

theorem lexTuple_strictMono_lex (l : ℕ) :
    ∀ (n : ℕ) {j₁ j₂ : Fin (l ^ n)},
      Pi.Lex (· < ·) (· < ·) (lexTuple l n j₁) (lexTuple l n j₂) ↔ j₁ < j₂
  | 0, j₁, j₂ => by
    have hj₁ : j₁.val < 1 := by simpa using j₁.isLt
    have hj₂ : j₂.val < 1 := by simpa using j₂.isLt
    have hj : j₁ = j₂ := by ext; omega
    subst hj
    simp only [Pi.Lex]
    exact ⟨fun ⟨i, _, _⟩ ↦ Fin.elim0 i, fun h ↦ absurd h (lt_irrefl _)⟩
  | n + 1, j₁, j₂ => by
    have hl : 0 < l := Nat.pos_of_ne_zero fun h ↦ by
      subst h
      simp at j₁
      exact Nat.not_lt_zero _ j₁.isLt
    have hpow : 0 < l ^ n := Nat.pow_pos hl
    constructor
    · rintro ⟨i, heq, hlt⟩
      refine Fin.cases ?_ ?_ i heq hlt
      · intro _ hlt0
        simp only [lexTuple, Fin.cons_zero] at hlt0
        exact Fin.lt_def.mpr (Nat.lt_of_div_lt_div hlt0)
      · intro k heq hlt
        have h0 : j₁.val / l ^ n = j₂.val / l ^ n := by
          have := heq 0 (Fin.succ_pos k)
          simpa [lexTuple] using this
        have htail_lex : Pi.Lex (· < ·) (· < ·)
            (lexTuple l n ⟨j₁.val % l ^ n, Nat.mod_lt _ hpow⟩)
            (lexTuple l n ⟨j₂.val % l ^ n, Nat.mod_lt _ hpow⟩) := by
          refine ⟨k, fun r hr ↦ ?_, ?_⟩
          · have := heq r.succ (Fin.succ_lt_succ_iff.mpr hr)
            simpa [lexTuple] using this
          · simpa [lexTuple] using hlt
        have hmod : j₁.val % l ^ n < j₂.val % l ^ n :=
          (lexTuple_strictMono_lex l n).mp htail_lex
        rw [Fin.lt_def, ← Nat.div_add_mod j₁.val (l ^ n), ← Nat.div_add_mod j₂.val (l ^ n), h0]
        exact Nat.add_lt_add_left hmod _
    · intro hj
      rw [Fin.lt_def] at hj
      by_cases hdiv : j₁.val / l ^ n < j₂.val / l ^ n
      · refine ⟨0, fun r hr ↦ (Fin.not_lt_zero r hr).elim, ?_⟩
        simpa [lexTuple, Fin.lt_def] using hdiv
      · have hdiv_eq : j₁.val / l ^ n = j₂.val / l ^ n := by
          have := Nat.div_le_div_right (c := l ^ n) hj.le
          omega
        have hmod : j₁.val % l ^ n < j₂.val % l ^ n := by
          have h1 := Nat.div_add_mod j₁.val (l ^ n)
          have h2 := Nat.div_add_mod j₂.val (l ^ n)
          rw [hdiv_eq] at h1
          omega
        have hfin_lt : (⟨j₁.val % l ^ n, Nat.mod_lt _ hpow⟩ : Fin (l ^ n)) <
            ⟨j₂.val % l ^ n, Nat.mod_lt _ hpow⟩ := Fin.lt_def.mpr hmod
        obtain ⟨k, heq, hlt⟩ := (lexTuple_strictMono_lex l n).mpr hfin_lt
        refine ⟨k.succ, fun r hr ↦ ?_, ?_⟩
        · refine Fin.cases ?_ ?_ r hr
          · intro _
            simpa [lexTuple, Fin.ext_iff] using hdiv_eq
          · intro r' hr'
            simpa [lexTuple] using heq r' (Fin.succ_lt_succ_iff.mp hr')
        · simpa [lexTuple] using hlt

/-! ### Definition 1.1 and Proposition 1.2: $(p, n)$-proofreaders -/

/-- Step indicator $f : [l] \to \{0, 1\}$ taking value `1` on the first $k$ indices and `0` on
the remaining $l - k$ indices. -/
@[expose] def indicatorStep (k l : ℕ) (x : Fin l) : Fin 2 :=
  if x.val < k then 1 else 0

@[simp]
lemma indicatorStep_eq_one_iff (k l : ℕ) (x : Fin l) :
    indicatorStep k l x = 1 ↔ x.val < k := by
  simp only [indicatorStep]
  split_ifs with h <;> simp [h]

/-- The $N$-tuple of binary $n$-tuple runs $\overline{s} = (f(\overline{u}_1), \dots,
f(\overline{u}_N))$ of a $(p, n)$-proofreader, where $p = k / l$ in lowest terms and
$N = l^n$. -/
@[expose] def proofreaderRuns (p : ℚ) (n : ℕ) : Fin (p.den ^ n) → (Fin n → Fin 2) :=
  fun j i ↦ indicatorStep p.num.natAbs p.den (lexTuple p.den n j i)

/-- A $(p, n)$-proofreader $\mathcal{P} = (P, \overline{s})$ (Definition 1.1). -/
structure Proofreader (p : ℚ) (n : ℕ) where
  /-- Coordinatewise detection map $P : B_n \times B_n \to B_n$. -/
  detect : (Fin n → Fin 2) → (Fin n → Fin 2) → (Fin n → Fin 2)
  /-- The $N = l^n$ runs $\overline{s} = (\overline{s}_1, \dots, \overline{s}_N)$ in $B_n$. -/
  runs : Fin (p.den ^ n) → (Fin n → Fin 2)

/-- The canonical $(p, n)$-proofreader uniquely determined by $p \in (0, 1] \cap \mathbb{Q}$ and
$n \in \mathbb{N}$ (Definition 1.1). -/
@[expose] def canonicalProofreader (p : ℚ) (n : ℕ) : Proofreader p n where
  detect := coordProd
  runs := proofreaderRuns p n

lemma rational_num_natAbs_div_den {p : ℚ} (hp0 : 0 ≤ p) :
    (p.num.natAbs : ℚ) / (p.den : ℚ) = p := by
  have hnum : (p.num.natAbs : ℤ) = p.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hp0)
  rw [← Int.cast_natCast, hnum, Rat.num_div_den]

lemma rational_num_natAbs_le_den {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p.num.natAbs ≤ p.den := by
  have hden : (0 : ℚ) < p.den := Nat.cast_pos.mpr p.pos
  have hdiv : (p.num.natAbs : ℚ) / (p.den : ℚ) ≤ 1 := by
    rw [rational_num_natAbs_div_den hp0]
    exact hp1
  exact Nat.cast_le.mp ((div_le_one hden).mp hdiv)

/-- **Proposition 1.2**: for every subset $I \subseteq [n]$ of text
positions, the $(p, n)$-proofreader pays attention to all positions in $I$ in a $p^{|I|}$ fraction
of its $N = l^n$ runs. -/
theorem prop_runs {p : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) (I : Finset (Fin n)) :
    ((p.den ^ n : ℚ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (p.den ^ n) ↦
        ∀ i ∈ I, (canonicalProofreader p n).runs j i = 1)).card : ℚ) =
      p ^ I.card := by
  have hkl : p.num.natAbs ≤ p.den := rational_num_natAbs_le_den hp0.le hp1
  have hl_pos : 0 < p.den := p.pos
  have hcard_runs :
      (Finset.univ.filter (fun j : Fin (p.den ^ n) ↦
        ∀ i ∈ I, (canonicalProofreader p n).runs j i = 1)).card =
      (Finset.univ.filter (fun u : Fin n → Fin p.den ↦
        ∀ i ∈ I, (u i).val < p.num.natAbs)).card := by
    refine Finset.card_bij (fun j _ ↦ lexTupleEquiv p.den n j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalProofreader,
        proofreaderRuns, indicatorStep_eq_one_iff] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact (lexTupleEquiv p.den n).injective h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨(lexTupleEquiv p.den n).symm u, ?_, (lexTupleEquiv p.den n).apply_symm_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalProofreader,
        proofreaderRuns, indicatorStep_eq_one_iff]
      intro i hi
      have happly : lexTuple p.den n ((lexTupleEquiv p.den n).symm u) = u :=
        (lexTupleEquiv p.den n).apply_symm_apply u
      rw [happly]
      exact hu i hi
  have hcard_pi :
      (Finset.univ.filter (fun u : Fin n → Fin p.den ↦
        ∀ i ∈ I, (u i).val < p.num.natAbs)).card =
      p.num.natAbs ^ I.card * p.den ^ (n - I.card) := by
    let S : Fin n → Finset (Fin p.den) := fun i ↦
      if i ∈ I then Finset.univ.filter (fun x : Fin p.den ↦ x.val < p.num.natAbs) else Finset.univ
    have hfilter_pi :
        Finset.univ.filter (fun u : Fin n → Fin p.den ↦ ∀ i ∈ I, (u i).val < p.num.natAbs) =
        Fintype.piFinset S := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
      constructor
      · intro hu i
        split_ifs with hi
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu i hi⟩
        · exact Finset.mem_univ _
      · intro hu i hi
        have := hu i
        simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
    rw [hfilter_pi, Fintype.card_piFinset]
    have hS : ∀ i : Fin n, (S i).card = if i ∈ I then p.num.natAbs else p.den := by
      intro i
      simp only [S]
      split_ifs with hi
      · have hbij : (Finset.univ.filter (fun x : Fin p.den ↦ x.val < p.num.natAbs)).card =
            (Finset.univ : Finset (Fin p.num.natAbs)).card := by
          refine Finset.card_bij
            (fun x hx ↦ (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin p.num.natAbs))
            ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h
            exact Fin.ext (congrArg (Fin.val : Fin p.num.natAbs → ℕ) h)
          · intro y _
            refine ⟨⟨y.val, lt_of_lt_of_le y.isLt hkl⟩, ?_, by ext; rfl⟩
            simp [y.isLt]
        rw [hbij, Finset.card_fin]
      · simp
    simp_rw [hS]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · congr 1
      ext i
      simp
    · have hfilter_out : (Finset.univ.filter (fun i : Fin n ↦ i ∉ I)) = Finset.univ \ I := by
        ext i
        simp
      rw [hfilter_out, Finset.card_sdiff]
      simp [Finset.subset_univ I]
  have hI_le : I.card ≤ n := by
    simpa using Finset.card_le_univ I
  rw [hcard_runs, hcard_pi]
  push_cast
  have hl_ne : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
  have hpow_split : (p.den : ℚ) ^ n = (p.den : ℚ) ^ I.card * (p.den : ℚ) ^ (n - I.card) := by
    rw [← pow_add, Nat.add_sub_of_le hI_le]
  rw [hpow_split]
  conv_rhs => rw [← rational_num_natAbs_div_den hp0.le, div_pow]
  rw [inv_mul_eq_div,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hl_ne) (pow_ne_zero _ hl_ne))
      (pow_ne_zero _ hl_ne)]
  ring

/-! ### Definition 1.3 and Proposition 1.4: Two $(p, q, n)$-proofreaders -/

/-- The $MN$-tuple of paired runs $\overline{S} = ((\overline{s}_1, \overline{u}_1), \dots,
(\overline{s}_M, \overline{u}_N))$ of two $(p, q, n)$-proofreaders (Definition 1.3). -/
@[expose] def twoProofreaderRuns (p q : ℚ) (n : ℕ) :
    Fin (p.den ^ n * q.den ^ n) → (Fin n → Fin 2) × (Fin n → Fin 2) :=
  fun j ↦
    let vw := finProdFinEquiv.symm j
    (proofreaderRuns p n vw.1, proofreaderRuns q n vw.2)

/-- Two $(p, q, n)$-proofreaders $\mathcal{R} = (P, \overline{S})$ (Definition 1.3). -/
structure TwoProofreaders (p q : ℚ) (n : ℕ) where
  /-- Coordinatewise detection map $P : B_n \times B_n \to B_n$. -/
  detect : (Fin n → Fin 2) → (Fin n → Fin 2) → (Fin n → Fin 2)
  /-- The $MN$-tuple of paired runs $\overline{S}$ in $(B_n \times B_n)^{MN}$. -/
  runs : Fin (p.den ^ n * q.den ^ n) → (Fin n → Fin 2) × (Fin n → Fin 2)

/-- The canonical pair of $(p, q, n)$-proofreaders uniquely determined by $p, q \in (0, 1] \cap
\mathbb{Q}$ and $n \in \mathbb{N}$ (Definition 1.3). -/
@[expose] def canonicalTwoProofreaders (p q : ℚ) (n : ℕ) : TwoProofreaders p q n where
  detect := coordProd
  runs := twoProofreaderRuns p q n

/-- **Proposition 1.4(1)**: the first proofreader in $\mathcal{R}$
attends to all positions in $I \subseteq [n]$ in a $p^{|I|}$ fraction of the $MN$ paired runs. -/
theorem prop_twoProof_fst {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) (I : Finset (Fin n)) :
    (((p.den ^ n * q.den ^ n : ℕ) : ℚ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        ∀ i ∈ I, ((canonicalTwoProofreaders p q n).runs j).1 i = 1)).card : ℚ) =
      p ^ I.card := by
  let A : Finset (Fin (p.den ^ n)) :=
    Finset.univ.filter (fun v : Fin (p.den ^ n) ↦
      ∀ i ∈ I, (canonicalProofreader p n).runs v i = 1)
  have hcard :
      (Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        ∀ i ∈ I, ((canonicalTwoProofreaders p q n).runs j).1 i = 1)).card =
      A.card * (Finset.univ : Finset (Fin (q.den ^ n))).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun j _ ↦ finProdFinEquiv.symm j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      simpa [canonicalProofreader, canonicalTwoProofreaders, twoProofreaderRuns] using hj.2
    · intro j₁ _ j₂ _ h
      exact finProdFinEquiv.symm.injective h
    · intro vw hvw
      obtain ⟨hv, _⟩ := Finset.mem_product.mp hvw
      refine ⟨finProdFinEquiv vw, ?_, finProdFinEquiv.symm_apply_apply vw⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [canonicalProofreader, canonicalTwoProofreaders, twoProofreaderRuns] using
        (Finset.mem_filter.mp hv).2
  rw [hcard, Finset.card_univ, Fintype.card_fin]
  push_cast
  have hq_ne : (q.den : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr q.pos.ne')
  calc (((p.den : ℚ) ^ n * (q.den : ℚ) ^ n))⁻¹ * ((A.card : ℚ) * (q.den : ℚ) ^ n)
    _ = ((p.den : ℚ) ^ n)⁻¹ * (A.card : ℚ) := by
      rw [mul_inv, mul_comm (((p.den : ℚ) ^ n)⁻¹) (((q.den : ℚ) ^ n)⁻¹)]
      calc (((q.den : ℚ) ^ n)⁻¹ * ((p.den : ℚ) ^ n)⁻¹) * ((A.card : ℚ) * (q.den : ℚ) ^ n)
        _ = (((p.den : ℚ) ^ n)⁻¹ * (A.card : ℚ)) * (((q.den : ℚ) ^ n)⁻¹ * (q.den : ℚ) ^ n) := by
          ring
        _ = ((p.den : ℚ) ^ n)⁻¹ * (A.card : ℚ) := by rw [inv_mul_cancel₀ hq_ne, mul_one]
    _ = p ^ I.card := prop_runs hp0 hp1 n I

/-- **Proposition 1.4(2)**: the second proofreader in $\mathcal{R}$
attends to all positions in $I \subseteq [n]$ in a $q^{|I|}$ fraction of the $MN$ paired runs. -/
theorem prop_twoProof_snd {p q : ℚ} (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) (I : Finset (Fin n)) :
    (((p.den ^ n * q.den ^ n : ℕ) : ℚ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        ∀ i ∈ I, ((canonicalTwoProofreaders p q n).runs j).2 i = 1)).card : ℚ) =
      q ^ I.card := by
  let B : Finset (Fin (q.den ^ n)) :=
    Finset.univ.filter (fun w : Fin (q.den ^ n) ↦
      ∀ i ∈ I, (canonicalProofreader q n).runs w i = 1)
  have hcard :
      (Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        ∀ i ∈ I, ((canonicalTwoProofreaders p q n).runs j).2 i = 1)).card =
      (Finset.univ : Finset (Fin (p.den ^ n))).card * B.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun j _ ↦ finProdFinEquiv.symm j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [canonicalProofreader, canonicalTwoProofreaders, twoProofreaderRuns] using hj.2
    · intro j₁ _ j₂ _ h
      exact finProdFinEquiv.symm.injective h
    · intro vw hvw
      obtain ⟨_, hw⟩ := Finset.mem_product.mp hvw
      refine ⟨finProdFinEquiv vw, ?_, finProdFinEquiv.symm_apply_apply vw⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [canonicalProofreader, canonicalTwoProofreaders, twoProofreaderRuns] using
        (Finset.mem_filter.mp hw).2
  rw [hcard, Finset.card_univ, Fintype.card_fin]
  push_cast
  have hp_ne : (p.den : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.pos.ne')
  calc (((p.den : ℚ) ^ n * (q.den : ℚ) ^ n))⁻¹ * ((p.den : ℚ) ^ n * (B.card : ℚ))
    _ = ((q.den : ℚ) ^ n)⁻¹ * (B.card : ℚ) := by
      rw [mul_inv]
      calc (((p.den : ℚ) ^ n)⁻¹ * ((q.den : ℚ) ^ n)⁻¹) * ((p.den : ℚ) ^ n * (B.card : ℚ))
        _ = (((q.den : ℚ) ^ n)⁻¹ * (B.card : ℚ)) * (((p.den : ℚ) ^ n)⁻¹ * (p.den : ℚ) ^ n) := by
          ring
        _ = ((q.den : ℚ) ^ n)⁻¹ * (B.card : ℚ) := by rw [inv_mul_cancel₀ hp_ne, mul_one]
    _ = q ^ I.card := prop_runs hq0 hq1 n I

/-- **Proposition 1.4(3)**: both proofreaders in $\mathcal{R}$
simultaneously attend to all positions in $I \subseteq [n]$ in a $(pq)^{|I|}$ fraction of the $MN$
paired runs. -/
theorem prop_twoProof_both {p q : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) (I : Finset (Fin n)) :
    (((p.den ^ n * q.den ^ n : ℕ) : ℚ))⁻¹ *
      ((Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        ∀ i ∈ I, ((canonicalTwoProofreaders p q n).runs j).1 i = 1 ∧
          ((canonicalTwoProofreaders p q n).runs j).2 i = 1)).card : ℚ) =
      (p * q) ^ I.card := by
  let A : Finset (Fin (p.den ^ n)) :=
    Finset.univ.filter (fun v : Fin (p.den ^ n) ↦
      ∀ i ∈ I, (canonicalProofreader p n).runs v i = 1)
  let B : Finset (Fin (q.den ^ n)) :=
    Finset.univ.filter (fun w : Fin (q.den ^ n) ↦
      ∀ i ∈ I, (canonicalProofreader q n).runs w i = 1)
  have hcard :
      (Finset.univ.filter (fun j : Fin (p.den ^ n * q.den ^ n) ↦
        ∀ i ∈ I, ((canonicalTwoProofreaders p q n).runs j).1 i = 1 ∧
          ((canonicalTwoProofreaders p q n).runs j).2 i = 1)).card =
      A.card * B.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun j _ ↦ finProdFinEquiv.symm j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩⟩
      · simpa [canonicalProofreader, canonicalTwoProofreaders, twoProofreaderRuns] using
          (hj.2 i hi).1
      · simpa [canonicalProofreader, canonicalTwoProofreaders, twoProofreaderRuns] using
          (hj.2 i hi).2
    · intro j₁ _ j₂ _ h
      exact finProdFinEquiv.symm.injective h
    · intro vw hvw
      obtain ⟨hv, hw⟩ := Finset.mem_product.mp hvw
      refine ⟨finProdFinEquiv vw, ?_, finProdFinEquiv.symm_apply_apply vw⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
      simpa [canonicalProofreader, canonicalTwoProofreaders, twoProofreaderRuns] using
        And.intro ((Finset.mem_filter.mp hv).2 i hi) ((Finset.mem_filter.mp hw).2 i hi)
  rw [hcard]
  push_cast
  calc (((p.den : ℚ) ^ n * (q.den : ℚ) ^ n))⁻¹ * ((A.card : ℚ) * (B.card : ℚ))
    _ = (((p.den : ℚ) ^ n)⁻¹ * (A.card : ℚ)) * (((q.den : ℚ) ^ n)⁻¹ * (B.card : ℚ)) := by
      rw [mul_inv]
      ring
    _ = p ^ I.card * q ^ I.card := by rw [prop_runs hp0 hp1 n I, prop_runs hq0 hq1 n I]
    _ = (p * q) ^ I.card := (mul_pow p q I.card).symm

end Papers.arxiv_2506_11358
