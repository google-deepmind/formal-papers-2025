module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Intersections of
   sumsets in additive number theory", arXiv:2512.23574 (v3), https://arxiv.org/abs/2512.23574,
   DOI: https://doi.org/10.1017/S0004972726101270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetIntersection

/-!
# Intersections of Sumsets in Discrete Semigroups and Groups (Theorems 1–3)

This module formalizes Section 1 and Section 2 (Theorems 1–3) of M. B. Nathanson,
*Intersections of sumsets in additive number theory* (`arXiv:2512.23574v3`,
`Intersections_of_sumsets.tex`, lines 212–408), establishing
foundational characterizations and positive criteria for when the `h`-fold sumset operator
`Set.iterAdd h` commutes with countable decreasing intersections `⋂ q, A_q q` in additive
commutative semigroups. All results are proved under standard Lean axioms.

1. **Bases, asymptotically strictly decreasing sequences, and integer exterior counterexamples**:
   A subset `A ⊆ S` is a sumset basis of order `h` iff every `x : S` satisfies
   `1 ≤ Set.iterAddRepCount A h x` (`isSumsetBasisOfOrder_iff_forall_one_le_repCount`); a
   decreasing sequence is asymptotically strictly decreasing iff it is not eventually constant
   (`isAsympStrictAnti_iff_not_eventually_const`), and every such sequence admits a strictly
   decreasing subsequence (`exists_strictAnti_subseq_of_isAsympStrictAnti`). For every sequence
   `A_q : ℕ+ → Set S` and `h : ℕ+`, `Set.iterAdd h (⋂ q, A_q q) ⊆ ⋂ q, Set.iterAdd h (A_q q)`
   (`iterAdd_iInter_subset_seq`). In `ℤ`, the exterior sets
   `intSharpSeq q = {r : ℤ | (q : ℤ) ≤ |r|}` are sumset bases of every order `h ≥ 2`, yielding
   asymptotically strictly decreasing approximations `A_q q = A ∪ intSharpSeq q` of any finite
   subset `A ⊆ ℤ` for which commutation fails at every order `h ≥ 2`.
2. **Finite ambient representations and nonnegative integer lattices (Theorems 1–2)**:
   Whenever every ambient element has finitely many `h`-tuple sum representations,
   `Set.iterAdd h` commutes with antitone intersections; in particular, `ℕ` has
   `(n + h - 1).choose (h - 1)` representations of `n`, `Fin d → ℕ` has
   `∏ i, (v i + h - 1).choose (h - 1)` representations of `v` (factoring as
   `∏ i, r_{ℕ, h}(v i)` in `ℕ∞`), and `Set.iterAdd h` commutes with antitone intersections on
   `Fin d → ℕ`.
3. **Full-semigroup bases and role of an additive identity (Theorem 3)**:
   Commutation holds at `h₀` whenever `A` is a basis of order `h₀`, and at all `h ≥ h₀` when `S`
   admits a two-sided additive zero, whereas `Set.univ` in `ℕ+` is a basis of order `1` and of no
   order `h ≥ 2`.

## Main declarations

* `Papers.arxiv_2512_23574.isSumsetBasisOfOrder_iff_forall_one_le_repCount`
* `Papers.arxiv_2512_23574.isAsympStrictAnti_iff_not_eventually_const`
* `Papers.arxiv_2512_23574.exists_strictAnti_subseq_of_isAsympStrictAnti`
* `Papers.arxiv_2512_23574.iterAdd_iInter_subset_seq`
* `Papers.arxiv_2512_23574.intSharpSeq`
* `Papers.arxiv_2512_23574.intSharpSeq_def`
* `Papers.arxiv_2512_23574.mem_intSharpSeq_iff`
* `Papers.arxiv_2512_23574.isSumsetBasisOfOrder_intSharpSeq`
* `Papers.arxiv_2512_23574.finite_subset_intSharpSeq_iterAdd_ne`
* `Papers.arxiv_2512_23574.exists_asympStrictAnti_singleton_zero_iterAdd_ne`
* `Papers.arxiv_2512_23574.thm1_iterAdd_iInter_eq_of_finite_reps`
* `Papers.arxiv_2512_23574.thm1_iterAdd_iInter_eq_of_repCount_lt_top`
* `Papers.arxiv_2512_23574.ncard_iterAddRepSet_univ_nat`
* `Papers.arxiv_2512_23574.iterAddRepCount_univ_nat`
* `Papers.arxiv_2512_23574.finite_iterAddRepSet_univ_natVec`
* `Papers.arxiv_2512_23574.ncard_iterAddRepSet_univ_natVec`
* `Papers.arxiv_2512_23574.iterAddRepCount_univ_natVec`
* `Papers.arxiv_2512_23574.thm2_iterAdd_iInter_eq_natVec`
* `Papers.arxiv_2512_23574.thm2_witness_natVec_two`
* `Papers.arxiv_2512_23574.thm3_part1_iterAdd_iInter_eq_of_basis`
* `Papers.arxiv_2512_23574.thm3_part2_iterAdd_iInter_eq_of_basis_of_exists_zero`
* `Papers.arxiv_2512_23574.pnat_semigroup_no_identity_basis_example`
* `Papers.arxiv_2512_23574.thm3_witness_int_even_or_nonneg`

## Source correspondence

* `Intersections_of_sumsets.tex` (lines 212–408):
  - Basis representation-count equivalence (lines 228–229):
    `isSumsetBasisOfOrder_iff_forall_one_le_repCount`.
  - Sequence-decreasing characterizations (lines 242–243):
    `isAsympStrictAnti_iff_not_eventually_const`,
    `exists_strictAnti_subseq_of_isAsympStrictAnti`.
  - Eq. `\eqref{intersect:h-intersect}` (lines 252–254): `iterAdd_iInter_subset_seq`.
  - Eq. `\eqref{intersect:Asharp}` and finite-set counterexample (lines 256–284): `intSharpSeq`,
    `intSharpSeq_def`, `mem_intSharpSeq_iff`, `isSumsetBasisOfOrder_intSharpSeq`,
    `finite_subset_intSharpSeq_iterAdd_ne`, `exists_asympStrictAnti_singleton_zero_iterAdd_ne`.
  - Theorem 1 `\label{intersect:theorem:finiteReps}` (lines 306–315):
    `thm1_iterAdd_iInter_eq_of_finite_reps`, `thm1_iterAdd_iInter_eq_of_repCount_lt_top`.
  - Theorem 2 `\label{intersect:theorem:nonnegative-Zd}` and proof formulas (lines 353–373):
    `ncard_iterAddRepSet_univ_nat`, `iterAddRepCount_univ_nat`,
    `finite_iterAddRepSet_univ_natVec`, `ncard_iterAddRepSet_univ_natVec`,
    `iterAddRepCount_univ_natVec`, `thm2_iterAdd_iInter_eq_natVec`, `thm2_witness_natVec_two`.
  - Theorem 3 `\label{intersect:theorem:basis-S}` and post-proof `ℕ+` remarks (lines 377–408):
    `thm3_part1_iterAdd_iInter_eq_of_basis`,
    `thm3_part2_iterAdd_iInter_eq_of_basis_of_exists_zero`,
    `pnat_semigroup_no_identity_basis_example`, `thm3_witness_int_even_or_nonneg`.

## Exposition notes

* Lines 265 and 269 write `n = (n + q) + (h - 2)q + (-(h - 1)q) ∈ h A_q^♯`, where `(h - 2)q`
  denotes the `(h - 2)`-fold sum `q + ⋯ + q` (empty at `h = 2`, not the single integer `0 ∉
  A_q^♯`); our proof decomposes `n = (n + (h - 1)q) + (h - 1) • (-q)` uniformly for all `h ≥ 2`.
* Line 385 writes "subgroup `S` contains an additive identity" where "semigroup `S`" is meant
  (cf. lines 378 and 407). Moreover, `d ≥ 1` in Theorem 2 and `Antitone A_q` in Theorem 3 are
  mathematically redundant and omitted from those signatures so every binder is used.
-/

public section

namespace Papers.arxiv_2512_23574

open scoped Pointwise

/-! ### 1. Basic Characterizations, Forward Inclusion, and the Integer Exterior Sequence `A_q^♯` -/

/-- A subset `A` of an additive commutative semigroup `S` is a sumset basis of order `h` if and
only if every element of `S` has at least one `h`-tuple representation from `A`. -/
theorem isSumsetBasisOfOrder_iff_forall_one_le_repCount {S : Type*} [AddCommSemigroup S]
    {h : ℕ+} {A : Set S} :
    Set.IsSumsetBasisOfOrder h A ↔ ∀ x : S, 1 ≤ Set.iterAddRepCount A h x := by
  rw [Set.isSumsetBasisOfOrder_iff, Set.eq_univ_iff_forall]
  refine forall_congr' fun x ↦ ?_
  rw [Set.iterAddRepCount_def, Set.one_le_encard_iff_nonempty, Set.mem_iterAdd_iff_exists_tupleAdd]
  rfl

/-- A decreasing sequence of subsets `A_q : ℕ+ → Set S` is asymptotically strictly decreasing if
and only if it is antitone and not eventually constant. -/
theorem isAsympStrictAnti_iff_not_eventually_const {S : Type*} {A_q : ℕ+ → Set S} :
    Filter.IsAsympStrictAnti A_q ↔ Antitone A_q ∧ ¬ ∃ N : ℕ+, ∀ q ≥ N, A_q q = A_q N :=
  Filter.isAsympStrictAnti_iff_not_eventually_const

/-- Every asymptotically strictly decreasing sequence of subsets `A_q : ℕ+ → Set S` contains a
strictly decreasing subsequence. -/
theorem exists_strictAnti_subseq_of_isAsympStrictAnti {S : Type*} {A_q : ℕ+ → Set S}
    (hA : Filter.IsAsympStrictAnti A_q) :
    ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ StrictAnti (A_q ∘ φ) :=
  hA.exists_strictAnti_subseq

/-- Forward sumset-intersection inclusion for any `ℕ+`-indexed sequence of subsets in an additive
commutative semigroup. -/
theorem iterAdd_iInter_subset_seq {S : Type*} [AddCommSemigroup S]
    (A_q : ℕ+ → Set S) (h : ℕ+) :
    Set.iterAdd h (⋂ q, A_q q) ⊆ ⋂ q, Set.iterAdd h (A_q q) :=
  Set.iterAdd_iInter_subset A_q h

/-- The integer exterior sequence `{r : ℤ | (q : ℤ) ≤ |r|}` of integers of absolute value at least
`q`. -/
@[expose]
def intSharpSeq (q : ℕ+) : Set ℤ :=
  {r : ℤ | (q : ℤ) ≤ |r|}

/-- Definitional unfolding of `intSharpSeq`. -/
theorem intSharpSeq_def (q : ℕ+) :
    intSharpSeq q = {r : ℤ | (q : ℤ) ≤ |r|} :=
  rfl

/-- Membership characterization for `intSharpSeq`. -/
@[simp]
theorem mem_intSharpSeq_iff {q : ℕ+} {r : ℤ} :
    r ∈ intSharpSeq q ↔ (q : ℤ) ≤ |r| :=
  Iff.rfl

private lemma add_nsmul_pred_mem_iterAdd {M : Type*} [AddCommMonoid M] {B : Set M}
    {h : ℕ+} {y z : M} (hy : y ∈ B) (hz : z ∈ B) :
    y + ((h : ℕ) - 1) • z ∈ Set.iterAdd h B := by
  classical
  rw [Set.mem_iterAdd_iff_exists_fin_sum]
  let i₀ : Fin h := ⟨0, h.pos⟩
  let f : Fin h → M := fun i ↦ if i = i₀ then y else z
  refine ⟨f, fun i ↦ ?_, ?_⟩
  · dsimp only [f]
    split_ifs
    · exact hy
    · exact hz
  · rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
    have hi₀ : f i₀ = y := by simp only [f, ↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, f i = ((h : ℕ) - 1) • z := by
      have heq : ∑ i ∈ Finset.univ.erase i₀, f i = ∑ _i ∈ Finset.univ.erase i₀, z :=
        Finset.sum_congr rfl fun i hi ↦ by simp only [f, Finset.ne_of_mem_erase hi, ↓reduceIte]
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    rw [hi₀, hrest]

private lemma finite_iterAdd {M : Type*} [Add M] {A : Set M} (hA : A.Finite) (h : ℕ+) :
    (Set.iterAdd h A).Finite := by
  induction h using PNat.recOn with
  | one => simpa only [Set.iterAdd_one] using hA
  | succ k ih =>
    rw [Set.iterAdd_succ]
    exact ih.add hA

/-- For every `q : ℕ+` and every order `h : ℕ+` with `2 ≤ (h : ℕ)`, the exterior integer set
`intSharpSeq q` is a sumset basis of order `h` for `ℤ`. -/
theorem isSumsetBasisOfOrder_intSharpSeq (q : ℕ+) {h : ℕ+} (hh : 2 ≤ (h : ℕ)) :
    Set.IsSumsetBasisOfOrder h (intSharpSeq q) := by
  rw [Set.isSumsetBasisOfOrder_iff]
  ext n
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have h1 : (1 : ℤ) ≤ (((h : ℕ) - 1 : ℕ) : ℤ) := by omega
  have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr q.pos
  have hprod : (q : ℤ) ≤ (((h : ℕ) - 1 : ℕ) : ℤ) * (q : ℤ) := by
    nlinarith
  rcases le_total 0 n with hn | hn
  · let y : ℤ := n + (((h : ℕ) - 1 : ℕ) : ℤ) * (q : ℤ)
    let z : ℤ := -(q : ℤ)
    have hy : y ∈ intSharpSeq q := by
      rw [mem_intSharpSeq_iff, abs_of_nonneg (by linarith)]
      linarith
    have hz : z ∈ intSharpSeq q := by
      rw [mem_intSharpSeq_iff]
      simp only [z, abs_neg, abs_of_pos hq_pos, le_refl]
    have hmem := add_nsmul_pred_mem_iterAdd (h := h) hy hz
    have heq : y + ((h : ℕ) - 1) • z = n := by
      dsimp only [y, z]
      rw [nsmul_eq_mul]
      ring
    rwa [heq] at hmem
  · let y : ℤ := n - (((h : ℕ) - 1 : ℕ) : ℤ) * (q : ℤ)
    let z : ℤ := (q : ℤ)
    have hy : y ∈ intSharpSeq q := by
      rw [mem_intSharpSeq_iff, abs_of_nonpos (by linarith)]
      linarith
    have hz : z ∈ intSharpSeq q := by
      rw [mem_intSharpSeq_iff, abs_of_pos hq_pos]
    have hmem := add_nsmul_pred_mem_iterAdd (h := h) hy hz
    have heq : y + ((h : ℕ) - 1) • z = n := by
      dsimp only [y, z]
      rw [nsmul_eq_mul]
      ring
    rwa [heq] at hmem

/-- Adjoining `intSharpSeq q` to any finite set `A ⊆ ℤ` produces an asymptotically strictly
decreasing sequence with intersection `A` whose `h`-fold sumsets fail to commute with the
intersection for every `h ≥ 2`. -/
theorem finite_subset_intSharpSeq_iterAdd_ne {A : Set ℤ} (hA : A.Finite) :
    let A_q : ℕ+ → Set ℤ := fun q ↦ A ∪ intSharpSeq q
    Filter.IsAsympStrictAnti A_q ∧
      (⋂ q, A_q q) = A ∧
      ∀ h : ℕ+, 2 ≤ (h : ℕ) → Set.iterAdd h A ≠ ⋂ q, Set.iterAdd h (A_q q) := by
  intro A_q
  have hanti : Antitone A_q := by
    intro p q hpq r hr
    rcases hr with hrA | hrS
    · exact Or.inl hrA
    · refine Or.inr ?_
      rw [mem_intSharpSeq_iff] at hrS ⊢
      have hpq' : (p : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hpq
      exact hpq'.trans hrS
  have hasymp : Filter.IsAsympStrictAnti A_q := by
    rw [Filter.isAsympStrictAnti_iff_forall_exists_ge]
    refine ⟨hanti, fun N ↦ ?_⟩
    let shift : ℕ → ℤ := fun k ↦ ((N : ℕ) + k : ℤ)
    have hshift_inj : Function.Injective shift := by
      intro a b hab
      dsimp only [shift] at hab
      omega
    have hpre_fin : (shift ⁻¹' A).Finite := hA.preimage hshift_inj.injOn
    have hnot_univ : shift ⁻¹' A ≠ Set.univ := fun huniv ↦
      Set.infinite_univ (huniv ▸ hpre_fin)
    obtain ⟨k, hk⟩ := Set.nonempty_compl.mpr hnot_univ
    let q : ℕ+ := ⟨(N : ℕ) + k, Nat.add_pos_left N.pos k⟩
    refine ⟨q, Nat.le_add_right (N : ℕ) k, fun heq ↦ ?_⟩
    have hq_in : (q : ℤ) ∈ A_q q := by
      refine Or.inr ?_
      rw [mem_intSharpSeq_iff, abs_of_nonneg (Int.natCast_nonneg q)]
    have hq_in_succ : (q : ℤ) ∈ A_q (q + 1) := heq ▸ hq_in
    rcases hq_in_succ with hqA | hqS
    · have hqk : (q : ℤ) = shift k := by
        change (((N : ℕ) + k : ℕ) : ℤ) = ((N : ℕ) : ℤ) + (k : ℤ)
        push_cast
        rfl
      have hkA : k ∈ shift ⁻¹' A := by
        rw [Set.mem_preimage, ← hqk]
        exact hqA
      exact hk hkA
    · rw [mem_intSharpSeq_iff, abs_of_nonneg (Int.natCast_nonneg q)] at hqS
      have hcast : ((q + 1 : ℕ+) : ℤ) = (q : ℤ) + 1 := by norm_cast
      omega
  have hinter : (⋂ q, A_q q) = A := by
    refine Set.Subset.antisymm (fun r hr ↦ ?_)
      (Set.subset_iInter fun _ ↦ Set.subset_union_left)
    let q : ℕ+ := ⟨r.natAbs + 1, Nat.succ_pos _⟩
    rcases Set.mem_iInter.mp hr q with hrA | hrS
    · exact hrA
    · exfalso
      rw [mem_intSharpSeq_iff, Int.abs_eq_natAbs] at hrS
      have hq : (q : ℤ) = (r.natAbs : ℤ) + 1 := by norm_cast
      omega
  refine ⟨hasymp, hinter, fun h hh heq ↦ ?_⟩
  have h_univ : ∀ q : ℕ+, Set.iterAdd h (A_q q) = Set.univ := fun q ↦
    Set.isSumsetBasisOfOrder_iff.mp
      ((isSumsetBasisOfOrder_intSharpSeq q hh).mono_set Set.subset_union_right)
  have hinter_univ : (⋂ q, Set.iterAdd h (A_q q)) = Set.univ := by
    simp only [h_univ, Set.iInter_univ]
  rw [hinter_univ] at heq
  exact Set.infinite_univ (heq ▸ finite_iterAdd hA h)

/-- Concrete nonempty witness at `{0} ⊆ ℤ` exhibiting an asymptotically strictly decreasing
sequence `A_q` with `⋂ q, A_q q = {0}` whose `h`-fold sumsets fail to commute with the
intersection for every `h ≥ 2`. -/
theorem exists_asympStrictAnti_singleton_zero_iterAdd_ne :
    ∃ A_q : ℕ+ → Set ℤ,
      Filter.IsAsympStrictAnti A_q ∧
      (⋂ q, A_q q) = {0} ∧
      ∀ h : ℕ+, 2 ≤ (h : ℕ) → Set.iterAdd h {0} ≠ ⋂ q, Set.iterAdd h (A_q q) :=
  ⟨fun q ↦ {0} ∪ intSharpSeq q, finite_subset_intSharpSeq_iterAdd_ne (Set.finite_singleton 0)⟩

/-! ### 2. Finite Ambient Representations and Nonnegative Integer Lattices -/

/-- In an additive commutative semigroup where every element has finitely many ambient `h`-tuple
sum representations, `Set.iterAdd h` commutes with any antitone `ℕ+`-indexed intersection. -/
theorem thm1_iterAdd_iInter_eq_of_finite_reps {S : Type*} [AddCommSemigroup S] {h : ℕ+}
    {A : Set S} {A_q : ℕ+ → Set S} (hanti : Antitone A_q) (hinter : ⋂ q, A_q q = A)
    (hfin : ∀ x : S, (Set.iterAddRepSet Set.univ h x).Finite) :
    Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q) :=
  hinter ▸ Set.iterAdd_iInter_eq_of_finite_rep hfin hanti

/-- Extended representation-count formulation of sumset-intersection commutation under
`Set.iterAddRepCount Set.univ h x < ⊤` for all `x : S`. -/
theorem thm1_iterAdd_iInter_eq_of_repCount_lt_top {S : Type*} [AddCommSemigroup S] {h : ℕ+}
    {A : Set S} {A_q : ℕ+ → Set S} (hanti : Antitone A_q) (hinter : ⋂ q, A_q q = A)
    (hfin : ∀ x : S, Set.iterAddRepCount Set.univ h x < ⊤) :
    Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q) :=
  hinter ▸ Set.iterAdd_iInter_eq_of_repCount_lt_top hfin hanti

private def natRepFinset (k n : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Iic n).filter fun f ↦ ∑ i, f i = n

private lemma sum_choose_range (k n : ℕ) :
    ∑ b ∈ Finset.range (n + 1), (b + k).choose k = (n + k + 1).choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + k + 1 = (n + k + 1) + 1 := by omega
    have h2 : n + 1 + k = n + k + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (n + k + 1) k, add_comm]

private lemma card_natRepFinset (k : ℕ) :
    ∀ n : ℕ, (natRepFinset k n).card = (n + k).choose k := by
  induction k with
  | zero =>
    intro n
    have heq : natRepFinset 0 n = {fun _ ↦ n} := by
      ext f
      simp only [natRepFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
        Finset.mem_singleton]
      rw [Fin.sum_univ_one]
      constructor
      · rintro ⟨_, hf0⟩
        ext i
        rw [Fin.eq_zero i]
        exact hf0
      · rintro rfl
        exact ⟨fun _ ↦ le_rfl, rfl⟩
    rw [heq, Finset.card_singleton, Nat.choose_zero_right]
  | succ k ih =>
    intro n
    have hbij : (natRepFinset (k + 1) n).card =
        ((Finset.Iic n).sigma fun a ↦ natRepFinset k (n - a)).card := by
      refine Finset.card_bij (fun f _ ↦ ⟨f (Fin.last (k + 1)), Fin.init f⟩) ?_ ?_ ?_
      · intro f hf
        simp only [natRepFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hf
        obtain ⟨hf_le, hf_sum⟩ := hf
        rw [Fin.sum_univ_castSucc] at hf_sum
        simp only [Finset.mem_sigma, Finset.mem_Iic, natRepFinset, Finset.mem_filter,
          Fintype.mem_piFinset]
        refine ⟨hf_le (Fin.last (k + 1)), fun i ↦ ?_, ?_⟩
        · have hsum_le : ∑ j : Fin (k + 1), Fin.init f j ≤ n - f (Fin.last (k + 1)) := by
            simp only [Fin.init]
            omega
          exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum_le
        · simp only [Fin.init]
          omega
      · intro f₁ _ f₂ _ heq
        simp only [Sigma.mk.inj_iff] at heq
        obtain ⟨hlast, hinit_eq⟩ := heq
        have hinit_eq' : Fin.init f₁ = Fin.init f₂ := eq_of_heq hinit_eq
        ext i
        refine Fin.lastCases ?_ ?_ i
        · exact hlast
        · intro j
          exact congrFun hinit_eq' j
      · rintro ⟨a, g⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_Iic, natRepFinset, Finset.mem_filter,
          Fintype.mem_piFinset] at hmem
        obtain ⟨ha, hg_le, hg_sum⟩ := hmem
        refine ⟨Fin.snoc g a, ?_, ?_⟩
        · simp only [natRepFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
          refine ⟨fun i ↦ ?_, ?_⟩
          · refine Fin.lastCases ?_ ?_ i
            · simpa only [Fin.snoc_last] using ha
            · intro j
              simpa only [Fin.snoc_castSucc] using (hg_le j).trans (Nat.sub_le n a)
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            omega
        · ext
          · simp only [Fin.snoc_last]
          · refine heq_of_eq ?_
            ext j
            simp only [Fin.init, Fin.snoc_castSucc]
    rw [hbij, Finset.card_sigma]
    have hIic : Finset.Iic n = Finset.range (n + 1) := by
      ext a
      simp only [Finset.mem_Iic, Finset.mem_range, Nat.lt_succ_iff]
    rw [hIic]
    have hcongr : ∑ a ∈ Finset.range (n + 1), (natRepFinset k (n - a)).card =
        ∑ a ∈ Finset.range (n + 1), (n + 1 - 1 - a + k).choose k := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ih (n - a), Nat.add_sub_cancel]
    rw [hcongr, Finset.sum_range_reflect (fun b ↦ (b + k).choose k) (n + 1), sum_choose_range,
      Nat.add_assoc]

/-- Stars-and-bars formula for the number of ordered `h`-tuple representations of `n : ℕ` as a sum
of nonnegative integers. -/
theorem ncard_iterAddRepSet_univ_nat (h : ℕ+) (n : ℕ) :
    (Set.iterAddRepSet (Set.univ : Set ℕ) h n).ncard =
      (n + (h : ℕ) - 1).choose ((h : ℕ) - 1) := by
  let k : ℕ := (h : ℕ) - 1
  have hk : k + 1 = (h : ℕ) := Nat.sub_add_cancel h.pos
  let e : (Fin (k + 1) → ℕ) ≃ (Fin h → ℕ) := Equiv.arrowCongr (finCongr hk) (Equiv.refl ℕ)
  have hset : Set.iterAddRepSet (Set.univ : Set ℕ) h n = e '' (natRepFinset k n : Set _) := by
    ext f
    simp only [Set.mem_iterAddRepSet_iff, Set.mem_univ, implies_true, true_and,
      Set.tupleAdd_eq_sum, Set.mem_image, Finset.mem_coe, natRepFinset, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Iic]
    constructor
    · intro hsum
      refine ⟨e.symm f, ⟨fun i ↦ ?_, ?_⟩, e.apply_symm_apply f⟩
      · rw [← hsum]
        change f (finCongr hk i) ≤ ∑ x, f x
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (finCongr hk i))
      · rw [← hsum]
        exact Fintype.sum_equiv (finCongr hk) (fun i : Fin (k + 1) ↦ e.symm f i) f fun _ ↦ rfl
    · rintro ⟨g, ⟨_, hg_sum⟩, rfl⟩
      rw [← hg_sum]
      exact (Fintype.sum_equiv (finCongr hk) g (e g) fun i ↦ by
        simp [e]).symm
  have hank : n + (h : ℕ) - 1 = n + k := by omega
  rw [hset, Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset,
    card_natRepFinset k n, hank]

/-- Extended-cardinality formula `r_{ℕ, h}(n) = (n + h - 1).choose (h - 1)` in `ℕ∞`. -/
theorem iterAddRepCount_univ_nat (h : ℕ+) (n : ℕ) :
    Set.iterAddRepCount (Set.univ : Set ℕ) h n =
      (((n + (h : ℕ) - 1).choose ((h : ℕ) - 1) : ℕ) : ℕ∞) := by
  rw [Set.iterAddRepCount_def, ← (Set.finite_iterAddRepSet_univ_nat h n).cast_ncard_eq,
    ncard_iterAddRepSet_univ_nat]

private lemma image_piComm_iterAddRepSet_natVec (d : ℕ) (h : ℕ+) (v : Fin d → ℕ) :
    Equiv.piComm (fun _ : Fin h ↦ fun _ : Fin d ↦ ℕ) ''
      Set.iterAddRepSet (Set.univ : Set (Fin d → ℕ)) h v =
      Set.univ.pi (fun i : Fin d ↦ Set.iterAddRepSet (Set.univ : Set ℕ) h (v i)) := by
  ext g
  simp only [Set.mem_image, Set.mem_iterAddRepSet_iff, Set.mem_univ, implies_true, true_and,
    Set.tupleAdd_eq_sum, Set.mem_pi]
  constructor
  · rintro ⟨f, hsum, rfl⟩ i _
    have hi := congrFun hsum i
    rwa [Finset.sum_apply] at hi
  · intro hg
    refine ⟨(Equiv.piComm _).symm g, ?_, (Equiv.piComm _).apply_symm_apply g⟩
    ext i
    rw [Finset.sum_apply]
    exact hg i trivial

/-- Every vector `v : Fin d → ℕ` has finitely many `h`-tuple sum representations in
`Fin d → ℕ`. -/
theorem finite_iterAddRepSet_univ_natVec (d : ℕ) (h : ℕ+) (v : Fin d → ℕ) :
    (Set.iterAddRepSet (Set.univ : Set (Fin d → ℕ)) h v).Finite := by
  have himg : (Equiv.piComm (fun _ : Fin h ↦ fun _ : Fin d ↦ ℕ) ''
      Set.iterAddRepSet (Set.univ : Set (Fin d → ℕ)) h v).Finite := by
    rw [image_piComm_iterAddRepSet_natVec]
    exact Set.Finite.pi fun i ↦ Set.finite_iterAddRepSet_univ_nat h (v i)
  exact himg.of_finite_image (Equiv.piComm _).injective.injOn

/-- Product-of-binomials formula for the number of `h`-tuple sum representations of
`v : Fin d → ℕ`. -/
theorem ncard_iterAddRepSet_univ_natVec (d : ℕ) (h : ℕ+) (v : Fin d → ℕ) :
    (Set.iterAddRepSet (Set.univ : Set (Fin d → ℕ)) h v).ncard =
      ∏ i : Fin d, (v i + (h : ℕ) - 1).choose ((h : ℕ) - 1) := by
  classical
  let S : Fin d → Finset (Fin h → ℕ) := fun i ↦
    (Set.finite_iterAddRepSet_univ_nat h (v i)).toFinset
  have hpi : Set.univ.pi (fun i : Fin d ↦ Set.iterAddRepSet (Set.univ : Set ℕ) h (v i)) =
      ((Fintype.piFinset S : Finset (Fin d → Fin h → ℕ)) : Set (Fin d → Fin h → ℕ)) := by
    ext g
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe, Fintype.mem_piFinset,
      S, Set.Finite.mem_toFinset]
  rw [← Set.ncard_image_of_injective _
      (Equiv.piComm (fun _ : Fin h ↦ fun _ : Fin d ↦ ℕ)).injective,
    image_piComm_iterAddRepSet_natVec, hpi, Set.ncard_coe_finset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_iterAddRepSet_univ_nat]

/-- Product formula `r_{ℕ^d, h}(v) = ∏ i, r_{ℕ, h}(v i)` in `ℕ∞` for the number of `h`-tuple
sum representations of `v : Fin d → ℕ`. -/
theorem iterAddRepCount_univ_natVec (d : ℕ) (h : ℕ+) (v : Fin d → ℕ) :
    Set.iterAddRepCount (Set.univ : Set (Fin d → ℕ)) h v =
      ∏ i : Fin d, Set.iterAddRepCount (Set.univ : Set ℕ) h (v i) := by
  rw [Set.iterAddRepCount_def, ← (finite_iterAddRepSet_univ_natVec d h v).cast_ncard_eq,
    ncard_iterAddRepSet_univ_natVec, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (iterAddRepCount_univ_nat h (v i)).symm

/-- On the nonnegative integer lattice `Fin d → ℕ`, `Set.iterAdd h` commutes with any antitone
`ℕ+`-indexed intersection for every `d : ℕ` and `h : ℕ+`. -/
theorem thm2_iterAdd_iInter_eq_natVec {d : ℕ} {A : Set (Fin d → ℕ)}
    {A_q : ℕ+ → Set (Fin d → ℕ)} (hanti : Antitone A_q) (hinter : ⋂ q, A_q q = A)
    (h : ℕ+) :
    Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q) :=
  thm1_iterAdd_iInter_eq_of_finite_reps hanti hinter (finite_iterAddRepSet_univ_natVec d h)

/-- Concrete two-dimensional non-vacuity witness on `Fin 2 → ℕ`: the box `{0, 1}²` with strictly
decreasing upper-tail supersets commutes with `Set.iterAdd h` for every `h : ℕ+`. -/
theorem thm2_witness_natVec_two :
    let A : Set (Fin 2 → ℕ) := {v | v 0 ≤ 1 ∧ v 1 ≤ 1}
    let A_q : ℕ+ → Set (Fin 2 → ℕ) := fun q ↦ A ∪ {v | (q : ℕ) + 1 ≤ v 0}
    A.Nonempty ∧ StrictAnti A_q ∧ (⋂ q, A_q q) = A ∧
      ∀ h : ℕ+, Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q) := by
  intro A A_q
  have hne : A.Nonempty := ⟨0, Nat.zero_le 1, Nat.zero_le 1⟩
  have hstrict : StrictAnti A_q := by
    intro p q hpq
    refine ⟨?_, fun hsub ↦ ?_⟩
    · rintro v (hvA | hv)
      · exact Or.inl hvA
      · refine Or.inr ?_
        have hpq' : (p : ℕ) + 1 ≤ (q : ℕ) + 1 := Nat.add_le_add_right hpq.le 1
        exact hpq'.trans hv
    · let w : Fin 2 → ℕ := fun i ↦ if i = 0 then (p : ℕ) + 1 else 0
      have hw_p : w ∈ A_q p := Or.inr (by simp [w])
      have hw_q : w ∈ A_q q := hsub hw_p
      rcases hw_q with hwA | hw_ge
      · have hle : (p : ℕ) + 1 ≤ 1 := by simpa [w] using hwA.1
        have hp_pos := p.pos
        omega
      · have hge : (q : ℕ) + 1 ≤ (p : ℕ) + 1 := by simpa [w] using hw_ge
        have hpq' : (p : ℕ) < (q : ℕ) := hpq
        omega
  have hinter : (⋂ q, A_q q) = A := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_)
      (Set.subset_iInter fun _ ↦ Set.subset_union_left)
    let q : ℕ+ := ⟨v 0 + 1, Nat.succ_pos _⟩
    rcases Set.mem_iInter.mp hv q with hvA | hv_ge
    · exact hvA
    · exfalso
      change (v 0 + 1) + 1 ≤ v 0 at hv_ge
      omega
  exact ⟨hne, hstrict, hinter, thm2_iterAdd_iInter_eq_natVec hstrict.antitone hinter⟩

/-! ### 3. Full-Semigroup Bases and Role of an Additive Identity -/

/-- If `A = ⋂ q, A_q q` is a sumset basis of order `h₀` for an additive commutative semigroup `S`,
then `Set.iterAdd h₀ A = ⋂ q, Set.iterAdd h₀ (A_q q)`. -/
theorem thm3_part1_iterAdd_iInter_eq_of_basis {S : Type*} [AddCommSemigroup S]
    {A : Set S} {A_q : ℕ+ → Set S} (hinter : ⋂ q, A_q q = A) {h₀ : ℕ+}
    (hbasis : Set.IsSumsetBasisOfOrder h₀ A) :
    Set.iterAdd h₀ A = ⋂ q, Set.iterAdd h₀ (A_q q) := by
  rw [← hinter] at hbasis ⊢
  exact hbasis.iterAdd_iInter_eq

/-- If an additive commutative semigroup `S` admits a two-sided additive zero and `A = ⋂ q, A_q q`
is a sumset basis of order `h₀` for `S`, then `Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q)` for
every `h ≥ h₀`. -/
theorem thm3_part2_iterAdd_iInter_eq_of_basis_of_exists_zero {S : Type*} [AddCommSemigroup S]
    (he : ∃ e : S, ∀ x : S, e + x = x ∧ x + e = x) {A : Set S} {A_q : ℕ+ → Set S}
    (hinter : ⋂ q, A_q q = A) {h₀ : ℕ+} (hbasis : Set.IsSumsetBasisOfOrder h₀ A) :
    ∀ h : ℕ+, h₀ ≤ h → Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q) := by
  intro h hh
  rw [← hinter] at hbasis ⊢
  exact hbasis.iterAdd_iInter_eq_of_exists_id he hh

private lemma coe_ge_of_mem_iterAdd_pnat (h : ℕ+) {x : ℕ+}
    (hx : x ∈ Set.iterAdd h (Set.univ : Set ℕ+)) : (h : ℕ) ≤ (x : ℕ) := by
  induction h using PNat.recOn generalizing x with
  | one => exact x.pos
  | succ k ih =>
    rw [Set.iterAdd_succ, Set.mem_add] at hx
    obtain ⟨u, hu, v, _, rfl⟩ := hx
    have hu' : (k : ℕ) ≤ (u : ℕ) := ih hu
    have hv' : 1 ≤ (v : ℕ) := v.pos
    change (k : ℕ) + 1 ≤ (u : ℕ) + (v : ℕ)
    omega

/-- The additive semigroup `ℕ+` has no identity element, and `Set.univ : Set ℕ+` is a sumset basis
of order `1` for `ℕ+` while failing to be a sumset basis of order `h` for every `h ≥ 2`. -/
theorem pnat_semigroup_no_identity_basis_example :
    (¬ ∃ e : ℕ+, ∀ x : ℕ+, e + x = x) ∧
      Set.IsSumsetBasisOfOrder 1 (Set.univ : Set ℕ+) ∧
      ∀ h : ℕ+, 2 ≤ (h : ℕ) → ¬ Set.IsSumsetBasisOfOrder h (Set.univ : Set ℕ+) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e, he⟩
    have hval : (e : ℕ) + 1 = 1 := congrArg PNat.val (he 1)
    have hpos := e.pos
    omega
  · rw [Set.isSumsetBasisOfOrder_iff, Set.iterAdd_one]
  · intro h hh hbasis
    have h1 : (1 : ℕ+) ∈ Set.iterAdd h (Set.univ : Set ℕ+) := by
      rw [Set.isSumsetBasisOfOrder_iff.mp hbasis]
      trivial
    have hle : (h : ℕ) ≤ 1 := coe_ge_of_mem_iterAdd_pnat h h1
    omega

/-- Concrete joint non-vacuity witness on `ℤ` for full-semigroup basis commutation: the proper
subset `A = {n : ℤ | Even n ∨ 0 ≤ n}` has infinite complement, fails to be a basis of order `1`,
is a sumset basis of order `2`, and commutes with a strictly decreasing approximating intersection
for every order `h ≥ 2`. -/
theorem thm3_witness_int_even_or_nonneg :
    let A : Set ℤ := {n : ℤ | Even n ∨ 0 ≤ n}
    (∃ e : ℤ, ∀ x : ℤ, e + x = x ∧ x + e = x) ∧
      A.Nonempty ∧
      ¬ Set.IsSumsetBasisOfOrder 1 A ∧
      Set.IsSumsetBasisOfOrder 2 A ∧
      ∃ A_q : ℕ+ → Set ℤ,
        StrictAnti A_q ∧
        (⋂ q, A_q q) = A ∧
        ∀ h : ℕ+, 2 ≤ (h : ℕ) → Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q) := by
  intro A
  have he : ∃ e : ℤ, ∀ x : ℤ, e + x = x ∧ x + e = x := ⟨0, fun x ↦ ⟨zero_add x, add_zero x⟩⟩
  have hne : A.Nonempty := ⟨0, Or.inr le_rfl⟩
  have hnot1 : ¬ Set.IsSumsetBasisOfOrder 1 A := by
    intro hbasis
    rw [Set.isSumsetBasisOfOrder_iff, Set.iterAdd_one] at hbasis
    have h1 : (-1 : ℤ) ∈ A := hbasis ▸ trivial
    rcases h1 with hev | hnonneg
    · exact (Int.not_even_iff_odd.mpr ⟨-1, by ring⟩) hev
    · omega
  have h2 : Set.IsSumsetBasisOfOrder 2 A := by
    rw [Set.isSumsetBasisOfOrder_iff]
    have htwo : (2 : ℕ+) = 1 + 1 := rfl
    rw [htwo, Set.iterAdd_succ, Set.iterAdd_one]
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases Int.even_or_odd x with hx | hx
    · exact Set.mem_add.mpr ⟨x, Or.inl hx, 0, Or.inr le_rfl, add_zero x⟩
    · have hsub : Even (x - 1) := hx.sub_odd (Int.odd_iff.mpr rfl)
      exact Set.mem_add.mpr ⟨x - 1, Or.inl hsub, 1, Or.inr zero_le_one, sub_add_cancel x 1⟩
  have hinf : Aᶜ.Infinite := by
    have hinj : Function.Injective (fun k : ℕ ↦ -(2 * (k : ℤ) + 1)) := by
      intro a b hab
      dsimp only at hab
      omega
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro y ⟨k, rfl⟩ hmem
      rcases hmem with hev | hnonneg
      · exact (Int.not_even_iff_odd.mpr ⟨-(k : ℤ) - 1, by ring⟩) hev
      · dsimp only at hnonneg
        omega)
  obtain ⟨A_q, hstrict, hinter⟩ := (Set.exists_strictAnti_iInter_eq_iff_infinite_compl A).mpr hinf
  exact ⟨he, hne, hnot1, h2, A_q, hstrict, hinter, fun h hh ↦
    thm3_part2_iterAdd_iInter_eq_of_basis_of_exists_zero he hinter h2 h
      (by rw [← PNat.coe_le_coe]; exact hh)⟩

end Papers.arxiv_2512_23574
