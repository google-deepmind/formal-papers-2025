module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Pilar Páez-Guillán, Andrés
   Pérez-Rodríguez, "On the subalgebra lattice of solvable evolution algebras",
   arXiv:2502.05619, https://arxiv.org/abs/2502.05619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05619.SolvableSupersolvableMatrix

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Block Projections, Absolute Nilpotents, and Prefix Rank Bounds (`Corollary 6.11`)

Definitions and structural lemmas preparatory to **Corollary 6.11** and **Remark 6.12** of Ladra,
Páez-Guillán, and Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras*
(`arXiv:2502.05619`, `main.tex:860–925`):
- `twoByTwoBlockStarts`: set `Λ` of `2 × 2` blocks `[[1, 1], [-1, -1]]` on the diagonal;
- `pairProj`: linear projection `π_{ij}` onto `span_K {e_i, e_j}`;
- `ForbiddenSubalgCondition` (sharp repaired condition with `e_j^2, e_{j+1}^2`) and
  `ForbiddenSubalgConditionLiteral` (literal `main.tex:868` wording with `e_j, e_{j+1}`);
- Absolute nilpotent and minimal-subalgebra classification in `1 × 1` / `2 × 2` leading blocks;
- Prefix row-space rank bounds (`row_next_notMem_prefix_span_one`,
  `row_add_next_notMem_prefix_span_two`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Diagonal `2 × 2` block set `Λ`, projections `π_{ij}`, and forbidden subalgebras -/

section BlockProjectionDefs

/-- Set of starting indices `i` (representing `(i, i + 1) ∈ Λ` in `main.tex:862`) where the
`2 × 2` diagonal submatrix of `M` equals `[[1, 1], [-1, -1]]`. -/
noncomputable def twoByTwoBlockStarts {n : ℕ} {K : Type*} [One K] [Neg K]
    (M : Matrix (Fin n) (Fin n) K) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter fun i ↦
    ∃ h : i.val + 1 < n,
      M i i = 1 ∧ M i ⟨i.val + 1, h⟩ = 1 ∧
      M ⟨i.val + 1, h⟩ i = -1 ∧ M ⟨i.val + 1, h⟩ ⟨i.val + 1, h⟩ = -1).image Fin.val

@[simp] theorem mem_twoByTwoBlockStarts {n : ℕ} {K : Type*} [One K] [Neg K]
    (M : Matrix (Fin n) (Fin n) K) {s : ℕ} :
    s ∈ twoByTwoBlockStarts M ↔
      ∃ hs : s + 1 < n,
        M ⟨s, by omega⟩ ⟨s, by omega⟩ = 1 ∧
        M ⟨s, by omega⟩ ⟨s + 1, hs⟩ = 1 ∧
        M ⟨s + 1, hs⟩ ⟨s, by omega⟩ = -1 ∧
        M ⟨s + 1, hs⟩ ⟨s + 1, hs⟩ = -1 := by
  classical
  simp only [twoByTwoBlockStarts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i, ⟨h, h00, h01, h10, h11⟩, rfl⟩
    exact ⟨h, h00, h01, h10, h11⟩
  · rintro ⟨hs, h00, h01, h10, h11⟩
    exact ⟨⟨s, by omega⟩, ⟨hs, h00, h01, h10, h11⟩, rfl⟩

theorem twoByTwoBlockStarts_eq_of_isBlockLowerTriangularWithBlocks {n : ℕ} {K : Type*}
    [Field K] {M : Matrix (Fin n) (Fin n) K} {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks M starts) :
    twoByTwoBlockStarts M = starts := by
  ext s
  rw [mem_twoByTwoBlockStarts]
  constructor
  · rintro ⟨hs, h00, h01, _, _⟩
    by_contra hs_not
    by_cases hprev : 0 < s ∧ s - 1 ∈ starts
    · rcases hblocks.2.1 ⟨s, by omega⟩ ⟨s + 1, hs⟩ (by dsimp; omega) with
        ⟨r, hr, hrs, _⟩ | hzero
      · dsimp at hrs; exact hs_not (hrs ▸ hr)
      · rw [hzero] at h01; exact one_ne_zero h01.symm
    · have hzero := hblocks.2.2.2 ⟨s, by omega⟩ hs_not hprev
      rw [hzero] at h00; exact one_ne_zero h00.symm
  · intro hs
    obtain ⟨hs_lt, _⟩ := hblocks.1 s hs
    obtain ⟨h, h00, h01, h10, h11⟩ := hblocks.2.2.1 ⟨s, by omega⟩ hs
    exact ⟨hs_lt, h00, h01, h10, h11⟩

/-- Linear projection `π_{ij}` onto `span_K {b i, b j}` along the natural basis `b`
(for `i ≠ j`). -/
noncomputable def pairProj {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) (i j : Fin n) : A →ₗ[K] A where
  toFun x := b.repr x i • b i + b.repr x j • b j
  map_add' x y := by simp [add_smul]; abel
  map_smul' r x := by simp [smul_smul, smul_add]

@[simp] theorem pairProj_apply {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) (i j : Fin n) (x : A) :
    pairProj b i j x = b.repr x i • b i + b.repr x j • b j := by
  dsimp [pairProj]

theorem pairProj_basis_of_ne {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    pairProj b i j (b k) = 0 := by
  simp [pairProj_apply, b.repr_self, Finsupp.single_eq_of_ne' hki,
    Finsupp.single_eq_of_ne' hkj]

theorem pairProj_mem_span_sub_iff {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) {i j : Fin n} (hij : i ≠ j) (x : A) :
    pairProj b i j x ∈ Submodule.span K {b i - b j} ↔ b.repr x i + b.repr x j = 0 := by
  rw [pairProj_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hi := congrArg (fun y ↦ b.repr y i) hc
    have hj := congrArg (fun y ↦ b.repr y j) hc
    simp only [map_add, map_sub, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne hij.symm, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      sub_zero, zero_sub] at hi hj
    linear_combination -hi - hj
  · intro hsum
    refine ⟨b.repr x i, ?_⟩
    have hj : b.repr x j = -b.repr x i := eq_neg_of_add_eq_zero_right hsum
    rw [hj, neg_smul, smul_sub, sub_eq_add_neg]

/-- **Literal** forbidden-subalgebra condition from `main.tex:868` (with un-squared `b j`,
`b (j + 1)` instead of `b j * b j`, `b (j + 1) * b (j + 1)`). -/
@[expose] def ForbiddenSubalgConditionLiteral {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {n : ℕ} (b : Module.Basis (Fin n) K A) : Prop :=
  ∃ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
    i < j ∧ i ∈ twoByTwoBlockStarts (structureMatrix b) ∧
    j ∈ twoByTwoBlockStarts (structureMatrix b) ∧
    ∃ (S₀ : Set (Fin n)),
      (∀ s ∈ S₀, s.val ≠ i ∧ s.val ≠ i + 1 ∧ s.val ≠ j ∧ s.val ≠ j + 1) ∧
      (∃ (ε : K), (ε = 1 ∨ ε = -1) ∧
        ∃ U : NonUnitalSubalgebra K A,
          U.toSubmodule = Submodule.span K (b '' S₀) ⊔
            Submodule.span K
              {b ⟨i, by omega⟩ - b ⟨i + 1, hi⟩, b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj⟩}) ∧
      (pairProj b ⟨i, by omega⟩ ⟨i + 1, hi⟩ (b ⟨j, by omega⟩) ∉
          Submodule.span K {b ⟨i, by omega⟩ - b ⟨i + 1, hi⟩} ∨
       pairProj b ⟨i, by omega⟩ ⟨i + 1, hi⟩ (b ⟨j + 1, hj⟩) ∉
          Submodule.span K {b ⟨i, by omega⟩ - b ⟨i + 1, hi⟩})

/-- **Repaired sharp** forbidden-subalgebra condition for **Corollary 6.11** (`main.tex:868`,
matching `main.tex:873–878` and **Remark 6.12**): there exists a subalgebra
`U = K₀ + span {e_i - e_{i+1}, e_j ± e_{j+1}}` (`i < j`, `(i, i + 1), (j, j + 1) ∈ Λ`, `K₀`
spanned by natural basis elements disjoint from `{e_i, e_{i+1}, e_j, e_{j+1}}`) such that
`π_{i(i+1)}(e_j^2) ∉ ⟨e_i - e_{i+1}⟩` or `π_{i(i+1)}(e_{j+1}^2) ∉ ⟨e_i - e_{i+1}⟩`. -/
@[expose] def ForbiddenSubalgCondition {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {n : ℕ} (b : Module.Basis (Fin n) K A) : Prop :=
  ∃ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
    i < j ∧ i ∈ twoByTwoBlockStarts (structureMatrix b) ∧
    j ∈ twoByTwoBlockStarts (structureMatrix b) ∧
    ∃ (S₀ : Set (Fin n)),
      (∀ s ∈ S₀, s.val ≠ i ∧ s.val ≠ i + 1 ∧ s.val ≠ j ∧ s.val ≠ j + 1) ∧
      (∃ (ε : K), (ε = 1 ∨ ε = -1) ∧
        ∃ U : NonUnitalSubalgebra K A,
          U.toSubmodule = Submodule.span K (b '' S₀) ⊔
            Submodule.span K
              {b ⟨i, by omega⟩ - b ⟨i + 1, hi⟩, b ⟨j, by omega⟩ + ε • b ⟨j + 1, hj⟩}) ∧
      (pairProj b ⟨i, by omega⟩ ⟨i + 1, hi⟩ (b ⟨j, by omega⟩ * b ⟨j, by omega⟩) ∉
          Submodule.span K {b ⟨i, by omega⟩ - b ⟨i + 1, hi⟩} ∨
       pairProj b ⟨i, by omega⟩ ⟨i + 1, hi⟩ (b ⟨j + 1, hj⟩ * b ⟨j + 1, hj⟩) ∉
          Submodule.span K {b ⟨i, by omega⟩ - b ⟨i + 1, hi⟩})

end BlockProjectionDefs

/-! ### 2. Absolute nilpotents and minimal subalgebras in leading blocks -/

section AbsoluteNilpotentsAndRank

theorem exists_nonzero_mul_self_eq_zero_of_subalgebra_ne_bot
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (hsolv : IsSolvable K A)
    {W : NonUnitalSubalgebra K A} (hW : W ≠ ⊥) :
    ∃ w : A, w ∈ W ∧ w ≠ 0 ∧ w * w = 0 := by
  have hW_solv : IsSolvable K W := by
    rcases hsolv with ⟨m, hm⟩
    refine ⟨m, eq_bot_iff.mpr fun x hx ↦ ?_⟩
    have hincl : ∀ r : ℕ, ∀ y ∈ derivedSeries K W r, (y : A) ∈ derivedSeries K A r := by
      intro r; induction r with
      | zero => intro y _; trivial
      | succ r ihr =>
        intro y hy
        rw [derivedSeries_succ] at hy ⊢
        rw [mulSubmodule_def] at hy
        refine Submodule.span_induction (p := fun (z : W) _ ↦
            (z : A) ∈ mulSubmodule K (derivedSeries K A r) (derivedSeries K A r))
          ?_ (by simp) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
          (fun k _ _ ha ↦ Submodule.smul_mem _ _ ha) hy
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact mul_mem_mulSubmodule (ihr u hu) (ihr v hv)
    have hxA := hincl m x hx
    rw [hm, Submodule.mem_bot] at hxA
    exact (Submodule.mem_bot K).mpr (Subtype.ext hxA)
  have hW_nt : ∃ w : W, w ≠ 0 := by
    by_contra hall; push Not at hall
    apply hW; rw [eq_bot_iff]; intro x hx
    exact NonUnitalAlgebra.mem_bot.mpr (congrArg Subtype.val (hall ⟨x, hx⟩))
  have hstep : ∀ k : ℕ, derivedSeries K W k = ⊥ → ∃ w : W, w ≠ 0 ∧ w * w = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk0
      obtain ⟨w, hw⟩ := hW_nt
      exfalso; apply hw
      have hmem : w ∈ derivedSeries K W 0 := trivial
      rwa [hk0, Submodule.mem_bot] at hmem
    | succ k ih =>
      intro hk1
      by_cases hk : derivedSeries K W k = ⊥
      · exact ih hk
      · have hex : ∃ w : W, w ∈ derivedSeries K W k ∧ w ≠ 0 := by
          by_contra hall; push Not at hall
          exact hk (eq_bot_iff.mpr fun w hw ↦ (Submodule.mem_bot K).mpr (hall w hw))
        obtain ⟨w, hw, hw_ne⟩ := hex
        refine ⟨w, hw_ne, ?_⟩
        have hwsq : w * w ∈ derivedSeries K W (k + 1) := by
          rw [derivedSeries_succ]; exact mul_mem_mulSubmodule hw hw
        rwa [hk1, Submodule.mem_bot] at hwsq
  rcases hW_solv with ⟨m, hm⟩
  obtain ⟨w, hw_ne, hw_sq⟩ := hstep m hm
  exact ⟨w, w.2, fun h0 ↦ hw_ne (Subtype.ext h0), congrArg Subtype.val hw_sq⟩

theorem mul_self_tailOne_linearIndependent {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {n : ℕ} (hn : 1 ≤ n) (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hb0_sq : b ⟨0, hn⟩ * b ⟨0, hn⟩ = 0) :
    LinearIndependent K (fun j : Fin (n - 1) ↦
      b ⟨j.val + 1, by omega⟩ * b ⟨j.val + 1, by omega⟩) := by
  have hEvo : IsEvolutionAlgebra K A := IsEvolutionAlgebra.of_basis b hb
  have hdim : Module.finrank K A = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsq_dim : Module.finrank K (squareSubmodule K A) = n - 1 := by
    have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvo hsolv
      (by rw [hdim]; exact hn)).mp hmax
    omega
  let f : Fin (n - 1) → A := fun j ↦ b ⟨j.val + 1, by omega⟩ * b ⟨j.val + 1, by omega⟩
  have hsp : Submodule.span K (Set.range f) = squareSubmodule K A := by
    rw [squareSubmodule_eq_span_mul_self b hb]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨⟨j.val + 1, by omega⟩, rfl⟩
    · rintro _ ⟨i, rfl⟩
      dsimp only
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, hn⟩ from Fin.ext hi0, hb0_sq]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i.val - 1, by omega⟩, by
          simp only [f]
          exact congrArg (fun k ↦ b k * b k) (Fin.ext (by dsimp; omega))⟩
  exact linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Fintype.card_fin, Set.finrank, hsp, hsq_dim])

theorem mem_span_zero_of_mul_self_eq_zero_tailOne {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hb0_sq : b ⟨0, hn⟩ * b ⟨0, hn⟩ = 0) {w : A} (hw : w * w = 0) :
    w ∈ Submodule.span K {b ⟨0, hn⟩} := by
  have hli := mul_self_tailOne_linearIndependent hn b hb hsolv hmax hb0_sq
  have hsum_eq : ∑ j : Fin (n - 1), (b.repr w ⟨j.val + 1, by omega⟩ ^ 2) •
      (b ⟨j.val + 1, by omega⟩ * b ⟨j.val + 1, by omega⟩) = 0 := by
    have hrepr : w = ∑ i : Fin n, b.repr w i • b i := (b.sum_repr w).symm
    have hmul : w * w = ∑ i : Fin n, (b.repr w i ^ 2) • (b i * b i) := by
      conv_lhs => rw [hrepr]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
      · intro j _ hji
        rw [smul_mul_assoc, mul_smul_comm, hb i j hji.symm, smul_zero, smul_zero]
      · intro hni; exact (hni (Finset.mem_univ i)).elim
    rw [hw] at hmul
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
      hb0_sq, smul_zero, zero_add] at hmul
    have herase : (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩ =
        Finset.univ.image (fun j : Fin (n - 1) ↦ (⟨j.val + 1, by omega⟩ : Fin n)) := by
      ext k; simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true,
        Finset.mem_image]
      constructor
      · intro hk
        exact ⟨⟨k.val - 1, by have := k.isLt; omega⟩, trivial, by dsimp; omega⟩
      · rintro ⟨j, _, hj⟩
        omega
    rw [herase, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega))] at hmul
    exact hmul.symm
  have hzero : ∀ j : Fin (n - 1), b.repr w ⟨j.val + 1, by omega⟩ = 0 := fun j ↦
    sq_eq_zero_iff.mp (Fintype.linearIndependent_iff.mp hli _ hsum_eq j)
  rw [Submodule.mem_span_singleton]
  refine ⟨b.repr w ⟨0, hn⟩, ?_⟩
  have h1 := (b.sum_repr w).symm
  conv_rhs => rw [h1]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · intro i _ hi0
    have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
    have hz := hzero ⟨i.val - 1, by omega⟩
    rw [show (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hz
    rw [hz, zero_smul]
  · intro hni; exact (hni (Finset.mem_univ _)).elim

theorem mem_of_ne_bot_tailOne {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {n : ℕ} (hn : 1 ≤ n) (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hb0_sq : b ⟨0, hn⟩ * b ⟨0, hn⟩ = 0)
    {W : NonUnitalSubalgebra K A} (hW : W ≠ ⊥) :
    b ⟨0, hn⟩ ∈ W := by
  obtain ⟨w, hwW, hw_ne, hw_sq⟩ := exists_nonzero_mul_self_eq_zero_of_subalgebra_ne_bot hsolv hW
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (mem_span_zero_of_mul_self_eq_zero_tailOne hn b hb hsolv hmax hb0_sq hw_sq)
  have hc_ne : c ≠ 0 := fun h ↦ hw_ne (by rw [← hc, h, zero_smul])
  have hmem := W.smul_mem c⁻¹ hwW
  rwa [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hmem

theorem mul_self_tailTwo_linearIndependent {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hb1_sq : b ⟨1, by omega⟩ * b ⟨1, by omega⟩ = -(b ⟨0, by omega⟩ * b ⟨0, by omega⟩)) :
    LinearIndependent K (fun j : Fin (n - 1) ↦
      if j.val = 0 then b ⟨0, by omega⟩ * b ⟨0, by omega⟩
      else b ⟨j.val + 1, by omega⟩ * b ⟨j.val + 1, by omega⟩) := by
  have hEvo : IsEvolutionAlgebra K A := IsEvolutionAlgebra.of_basis b hb
  have hdim : Module.finrank K A = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsq_dim : Module.finrank K (squareSubmodule K A) = n - 1 := by
    have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvo hsolv
      (by rw [hdim]; omega)).mp hmax
    omega
  let f : Fin (n - 1) → A := fun j ↦
    if j.val = 0 then b ⟨0, by omega⟩ * b ⟨0, by omega⟩
    else b ⟨j.val + 1, by omega⟩ * b ⟨j.val + 1, by omega⟩
  have hsp : Submodule.span K (Set.range f) = squareSubmodule K A := by
    rw [squareSubmodule_eq_span_mul_self b hb]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      dsimp only [f]; split_ifs
      · exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨j.val + 1, by omega⟩, rfl⟩
    · rintro _ ⟨i, rfl⟩
      dsimp only
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
        exact Submodule.subset_span ⟨⟨0, by omega⟩, by simp [f]⟩
      · by_cases hi1 : i.val = 1
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, hb1_sq]
          exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [f]⟩)
        · exact Submodule.subset_span ⟨⟨i.val - 1, by omega⟩, by
            simp only [f, show i.val - 1 ≠ 0 by omega, ↓reduceIte]
            exact congrArg (fun k ↦ b k * b k) (Fin.ext (by dsimp; omega))⟩
  exact linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Fintype.card_fin, Set.finrank, hsp, hsq_dim])

theorem mem_span_pair_of_mul_self_eq_zero_tailTwo {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] {n : ℕ} (hn : 2 ≤ n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hb1_sq : b ⟨1, by omega⟩ * b ⟨1, by omega⟩ = -(b ⟨0, by omega⟩ * b ⟨0, by omega⟩))
    {w : A} (hw : w * w = 0) :
    w ∈ Submodule.span K {b ⟨0, by omega⟩ + b ⟨1, by omega⟩} ∨
      w ∈ Submodule.span K {b ⟨0, by omega⟩ - b ⟨1, by omega⟩} := by
  have hli := mul_self_tailTwo_linearIndependent hn b hb hsolv hmax hb1_sq
  let f : Fin (n - 1) → A := fun j ↦
    if j.val = 0 then b ⟨0, by omega⟩ * b ⟨0, by omega⟩
    else b ⟨j.val + 1, by omega⟩ * b ⟨j.val + 1, by omega⟩
  let c : Fin (n - 1) → K := fun j ↦
    if j.val = 0 then b.repr w ⟨0, by omega⟩ ^ 2 - b.repr w ⟨1, by omega⟩ ^ 2
    else b.repr w ⟨j.val + 1, by omega⟩ ^ 2
  have hsum_eq : ∑ j : Fin (n - 1), c j • f j = 0 := by
    have hrepr : w = ∑ i : Fin n, b.repr w i • b i := (b.sum_repr w).symm
    have hmul : w * w = ∑ i : Fin n, (b.repr w i ^ 2) • (b i * b i) := by
      conv_lhs => rw [hrepr]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
      · intro j _ hji
        rw [smul_mul_assoc, mul_smul_comm, hb i j hji.symm, smul_zero, smul_zero]
      · intro hni; exact (hni (Finset.mem_univ i)).elim
    rw [hw] at hmul
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at hmul
    have h1_mem : (⟨1, by omega⟩ : Fin n) ∈
        (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1_mem, ← add_assoc, hb1_sq, smul_neg,
      ← sub_eq_add_neg, ← sub_smul] at hmul
    have herase : ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ =
        ((Finset.univ : Finset (Fin (n - 1))).erase ⟨0, by omega⟩).image
          (fun j : Fin (n - 1) ↦ (⟨j.val + 1, by omega⟩ : Fin n)) := by
      ext k; simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true,
        Finset.mem_image]
      constructor
      · rintro ⟨hk1, hk0⟩
        refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, ?_, ?_⟩
        · change (k.val - 1) ≠ 0; omega
        · change (k.val - 1) + 1 = k.val; omega
      · rintro ⟨j, hj0, hjk⟩
        omega
    rw [herase, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega))] at hmul
    have hsplit : ∑ j : Fin (n - 1), c j • f j =
        c ⟨0, by omega⟩ • f ⟨0, by omega⟩ +
          ∑ j ∈ (Finset.univ : Finset (Fin (n - 1))).erase ⟨0, by omega⟩, c j • f j :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - 1)))).symm
    rw [hsplit]
    have h0_eq : c ⟨0, by omega⟩ • f ⟨0, by omega⟩ =
        (b.repr w ⟨0, by omega⟩ ^ 2 - b.repr w ⟨1, by omega⟩ ^ 2) •
          (b ⟨0, by omega⟩ * b ⟨0, by omega⟩) := by
      simp [c, f]
    have htail_eq :
        ∑ j ∈ (Finset.univ : Finset (Fin (n - 1))).erase ⟨0, by omega⟩, c j • f j =
        ∑ j ∈ (Finset.univ : Finset (Fin (n - 1))).erase ⟨0, by omega⟩,
          (b.repr w ⟨j.val + 1, by omega⟩ ^ 2) •
            (b ⟨j.val + 1, by omega⟩ * b ⟨j.val + 1, by omega⟩) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [c, f, hj0]
    rw [h0_eq, htail_eq]; exact hmul.symm
  have hzero : ∀ j : Fin (n - 1), c j = 0 := Fintype.linearIndependent_iff.mp hli c hsum_eq
  have hw_tail : ∀ i : Fin n, 2 ≤ i.val → b.repr w i = 0 := fun i hi ↦ by
    have hz := hzero ⟨i.val - 1, by omega⟩
    simp only [c, show i.val - 1 ≠ 0 by omega, ↓reduceIte] at hz
    rw [show (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hz
    exact sq_eq_zero_iff.mp hz
  have hw01 : b.repr w ⟨0, by omega⟩ = b.repr w ⟨1, by omega⟩ ∨
      b.repr w ⟨0, by omega⟩ = -b.repr w ⟨1, by omega⟩ := by
    have hz0 := hzero ⟨0, by omega⟩
    simp only [c, ↓reduceIte] at hz0
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hz0)
  have hw_eq : w = b.repr w ⟨0, by omega⟩ • b ⟨0, by omega⟩ +
      b.repr w ⟨1, by omega⟩ • b ⟨1, by omega⟩ := by
    have h1 := (b.sum_repr w).symm
    conv_lhs => rw [h1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    have h1_mem : (⟨1, by omega⟩ : Fin n) ∈
        (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1_mem, ← add_assoc]
    have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase
        ⟨1, by omega⟩, b.repr w i • b i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rcases Finset.mem_erase.mp hi with ⟨hi1, hi0'⟩
      have hi0 := (Finset.mem_erase.mp hi0').1
      have hi_ge : 2 ≤ i.val := by
        have hne0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hne1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
        omega
      rw [hw_tail i hi_ge, zero_smul]
    rw [hrest, add_zero]
  rcases hw01 with hpos | hneg
  · left
    have heq : b.repr w ⟨0, by omega⟩ • (b ⟨0, by omega⟩ + b ⟨1, by omega⟩) = w := by
      conv_rhs => rw [hw_eq]
      rw [smul_add, hpos]
    exact Submodule.mem_span_singleton.mpr ⟨b.repr w ⟨0, by omega⟩, heq⟩
  · right
    have h10 : b.repr w ⟨1, by omega⟩ = -(b.repr w ⟨0, by omega⟩) := by rw [hneg, neg_neg]
    have heq : b.repr w ⟨0, by omega⟩ • (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) = w := by
      conv_rhs => rw [hw_eq]
      rw [h10, neg_smul, ← sub_eq_add_neg, smul_sub]
    exact Submodule.mem_span_singleton.mpr ⟨b.repr w ⟨0, by omega⟩, heq⟩

end AbsoluteNilpotentsAndRank

/-! ### 3. Prefix row-space rank bounds -/

section PrefixRankAndDownward

private theorem prefix_row_span_finrank_le {n t : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K} {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks M starts)
    (ht1 : 1 ≤ t) (ht_le : t ≤ n) (htprev_not : t - 1 ∉ starts) :
    Module.finrank K
      (Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < t ∧ v = M.row i}) ≤ t - 1 := by
  let R_t : Submodule K (Fin n → K) :=
    Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < t ∧ v = M.row i}
  let K_t : Submodule K (Fin n → K) :=
    { carrier := {v : Fin n → K | (∀ k : Fin n, t ≤ k.val → v k = 0) ∧
        (if 2 ≤ t ∧ t - 2 ∈ starts then v ⟨t - 2, by omega⟩ = v ⟨t - 1, by omega⟩
         else v ⟨t - 1, by omega⟩ = 0)}
      add_mem' := fun {u v} hu hv ↦ ⟨fun k hk ↦ by simp [hu.1 k hk, hv.1 k hk], by
        split_ifs with h2
        · have hu2 := hu.2; simp only [h2, and_self, ↓reduceIte] at hu2
          have hv2 := hv.2; simp only [h2, and_self, ↓reduceIte] at hv2
          simp [hu2, hv2]
        · have hu2 := hu.2; simp only [h2, ↓reduceIte] at hu2
          have hv2 := hv.2; simp only [h2, ↓reduceIte] at hv2
          simp [hu2, hv2]⟩
      zero_mem' := ⟨fun _ _ ↦ rfl, by split_ifs <;> rfl⟩
      smul_mem' := fun r {u} hu ↦ ⟨fun k hk ↦ by simp [hu.1 k hk], by
        split_ifs with h2
        · have hu2 := hu.2; simp only [h2, and_self, ↓reduceIte] at hu2
          simp [hu2]
        · have hu2 := hu.2; simp only [h2, ↓reduceIte] at hu2
          simp [hu2]⟩ }
  have hRt_le : R_t ≤ K_t := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi_lt, rfl⟩
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rcases hblocks.2.1 i k (by omega) with ⟨s, hs, his, hks⟩ | hz
      · exfalso
        have : s = t - 1 := by omega
        exact htprev_not (this ▸ hs)
      · exact hz
    · split_ifs with h2
      · by_cases hi_eq : i.val = t - 2
        · obtain ⟨h_lt2, m00, m01, _, _⟩ :=
            hblocks.2.2.1 ⟨t - 2, by omega⟩ h2.2
          have hrow : ∀ col : Fin n, M i col = M ⟨t - 2, by omega⟩ col :=
            fun col ↦ congrFun (congrArg M (Fin.ext hi_eq)) col
          have hcol1 : (⟨t - 1, by omega⟩ : Fin n) =
              ⟨(⟨t - 2, by omega⟩ : Fin n).val + 1, h_lt2⟩ := Fin.ext (by dsimp; omega)
          change M i ⟨t - 2, by omega⟩ = M i ⟨t - 1, by omega⟩
          rw [hrow _, hrow _, hcol1, m00, m01]
        · by_cases hi_eq1 : i.val = t - 1
          · obtain ⟨h_lt2, _, _, m10, m11⟩ := hblocks.2.2.1 ⟨t - 2, by omega⟩ h2.2
            have hrow : ∀ col : Fin n,
                M i col = M ⟨(⟨t - 2, by omega⟩ : Fin n).val + 1, h_lt2⟩ col :=
              fun col ↦ congrFun (congrArg M (Fin.ext (by dsimp; omega))) col
            have hcol1 : (⟨t - 1, by omega⟩ : Fin n) =
                ⟨(⟨t - 2, by omega⟩ : Fin n).val + 1, h_lt2⟩ := Fin.ext (by dsimp; omega)
            change M i ⟨t - 2, by omega⟩ = M i ⟨t - 1, by omega⟩
            rw [hrow _, hrow _, hcol1, m10, m11]
          · have hlt2 : i.val < t - 2 := by omega
            have h0 : M i ⟨t - 2, by omega⟩ = 0 := by
              rcases hblocks.2.1 i ⟨t - 2, by omega⟩ (by dsimp; omega) with
                ⟨s, hs, his, hks⟩ | hz
              · exfalso; dsimp at his hks
                have hno := (hblocks.1 s hs).2
                rw [← hks] at hno
                exact hno h2.2
              · exact hz
            have h1 : M i ⟨t - 1, by omega⟩ = 0 := by
              rcases hblocks.2.1 i ⟨t - 1, by omega⟩ (by dsimp; omega) with
                ⟨s, _, his, hks⟩ | hz
              · exfalso; dsimp at his hks; omega
              · exact hz
            change M i ⟨t - 2, by omega⟩ = M i ⟨t - 1, by omega⟩; rw [h0, h1]
      · have hnot2 : ¬ (0 < t - 1 ∧ (t - 1) - 1 ∈ starts) := by
          rintro ⟨hp, hs⟩
          rw [show t - 1 - 1 = t - 2 by omega] at hs
          exact h2 ⟨by omega, hs⟩
        by_cases hi_eq : i.val = t - 1
        · rw [show i = ⟨t - 1, by omega⟩ from Fin.ext hi_eq]
          exact hblocks.2.2.2 ⟨t - 1, by omega⟩ htprev_not hnot2
        · rcases hblocks.2.1 i ⟨t - 1, by omega⟩ (by dsimp; omega) with
            ⟨s, hs, _, hks⟩ | hz
          · exfalso; dsimp at hks
            have : s = t - 2 := by omega
            exact h2 ⟨by omega, this ▸ hs⟩
          · exact hz
  let φ : K_t →ₗ[K] (Fin (t - 1) → K) :=
    { toFun := fun v j ↦ v.1 ⟨j.val, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    have hsub : ∀ w ∈ K_t, (∀ j : Fin (t - 1), w ⟨j.val, by omega⟩ = 0) → w = 0 := by
      intro w hw hw0
      ext k
      by_cases hk_ge : t ≤ k.val
      · exact hw.1 k hk_ge
      · by_cases hk_last : k.val = t - 1
        · rw [show k = ⟨t - 1, by omega⟩ from Fin.ext hk_last]
          by_cases h2 : 2 ≤ t ∧ t - 2 ∈ starts
          · have hw2 := hw.2; simp only [h2, and_self, ↓reduceIte] at hw2
            rw [← hw2]
            exact hw0 ⟨t - 2, by omega⟩
          · have hw2 := hw.2; simp only [h2, ↓reduceIte] at hw2
            exact hw2
        · exact hw0 ⟨k.val, by omega⟩
    have hdiff_zero := hsub (u.1 - v.1) (K_t.sub_mem u.2 v.2) fun j ↦ by
      have hj := congrFun huv j
      dsimp [φ] at hj
      exact sub_eq_zero.mpr hj
    exact Subtype.ext (sub_eq_zero.mp hdiff_zero)
  have hKt_dim : Module.finrank K K_t ≤ t - 1 := by
    have h := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rwa [Module.finrank_fin_fun] at h
  exact (Submodule.finrank_mono hRt_le).trans hKt_dim

/-- For a `1 × 1` zero block at index `t ≥ 1`, row `t` cannot lie in the span of rows
`< t` when `M.rank = n - 1`. -/
theorem row_next_notMem_prefix_span_one {n t : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K} {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks M starts) (hrk : M.rank = n - 1)
    (ht1 : 1 ≤ t) (ht_lt : t < n) (_ht_not : t ∉ starts) (htprev_not : t - 1 ∉ starts) :
    M.row ⟨t, ht_lt⟩ ∉
      Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < t ∧ v = M.row i} := by
  intro hmem
  let R_t : Submodule K (Fin n → K) :=
    Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < t ∧ v = M.row i}
  have hRt_dim : Module.finrank K ↥R_t ≤ t - 1 :=
    prefix_row_span_finrank_le hblocks ht1 (by omega) htprev_not
  let tail : Fin (n - t - 1) → (Fin n → K) := fun j ↦ M.row ⟨t + 1 + j.val, by omega⟩
  have hRn_le : Submodule.span K (Set.range M.row) ≤ R_t ⊔ Submodule.span K (Set.range tail) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi_lt : i.val < t
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi_lt, rfl⟩)
    · by_cases hi_eq : i.val = t
      · rw [show i = ⟨t, ht_lt⟩ from Fin.ext hi_eq]; exact Submodule.mem_sup_left hmem
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i.val - (t + 1), by omega⟩, by
          simp only [tail]; congr 1; exact Fin.ext (by dsimp; omega)⟩)
  have hRn_dim : Module.finrank K (Submodule.span K (Set.range M.row)) = n - 1 := by
    rw [← Matrix.rank_eq_finrank_span_row]; exact hrk
  have hmono := Submodule.finrank_mono hRn_le
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq R_t (Submodule.span K (Set.range tail))
  have htail_dim : Module.finrank K (Submodule.span K (Set.range tail)) ≤ n - t - 1 :=
    (finrank_range_le_card (R := K) tail).trans (by simp)
  omega

/-- For a `2 × 2` block starting at `t ∈ starts` (`t ≥ 1`), `M.row t + M.row (t + 1)` cannot
lie in the span of rows `< t` when `M.rank = n - 1`. -/
theorem row_add_next_notMem_prefix_span_two {n t : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K} {starts : Finset ℕ}
    (hblocks : IsBlockLowerTriangularWithBlocks M starts) (hrk : M.rank = n - 1)
    (ht1 : 1 ≤ t) (ht_in : t ∈ starts) :
    M.row ⟨t, Nat.lt_of_succ_lt (hblocks.1 t ht_in).1⟩ +
        M.row ⟨t + 1, (hblocks.1 t ht_in).1⟩ ∉
      Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < t ∧ v = M.row i} := by
  intro hmem
  have ht_lt1 : t + 1 < n := (hblocks.1 t ht_in).1
  have htprev_not : t - 1 ∉ starts := fun hprev ↦ by
    have hno := (hblocks.1 (t - 1) hprev).2
    rw [show t - 1 + 1 = t by omega] at hno; exact hno ht_in
  let R_t : Submodule K (Fin n → K) :=
    Submodule.span K {v : Fin n → K | ∃ i : Fin n, i.val < t ∧ v = M.row i}
  have hRt_dim : Module.finrank K ↥R_t ≤ t - 1 :=
    prefix_row_span_finrank_le hblocks ht1 (by omega) htprev_not
  let tail : Fin (n - (t + 1)) → (Fin n → K) := fun j ↦
    if j.val = 0 then M.row ⟨t, by omega⟩
    else M.row ⟨t + 1 + j.val, by omega⟩
  have hRn_le : Submodule.span K (Set.range M.row) ≤ R_t ⊔ Submodule.span K (Set.range tail) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi_lt : i.val < t
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi_lt, rfl⟩)
    · by_cases hi_eq : i.val = t
      · rw [show i = ⟨t, by omega⟩ from Fin.ext hi_eq]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [tail]⟩)
      · by_cases hi_eq1 : i.val = t + 1
        · have hrow_t : M.row ⟨t, by omega⟩ ∈ R_t ⊔ Submodule.span K (Set.range tail) :=
            Submodule.mem_sup_right (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [tail]⟩)
          have hsum_in : M.row ⟨t, by omega⟩ + M.row ⟨t + 1, ht_lt1⟩ ∈
              R_t ⊔ Submodule.span K (Set.range tail) :=
            Submodule.mem_sup_left hmem
          have hdiff := Submodule.sub_mem _ hsum_in hrow_t
          rw [add_sub_cancel_left] at hdiff
          rwa [show i = ⟨t + 1, ht_lt1⟩ from Fin.ext hi_eq1]
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i.val - (t + 1), by omega⟩, by
            simp only [tail, show i.val - (t + 1) ≠ 0 by omega, ↓reduceIte]
            congr 1; exact Fin.ext (by dsimp; omega)⟩)
  have hRn_dim : Module.finrank K (Submodule.span K (Set.range M.row)) = n - 1 := by
    rw [← Matrix.rank_eq_finrank_span_row]; exact hrk
  have hmono := Submodule.finrank_mono hRn_le
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq R_t (Submodule.span K (Set.range tail))
  have htail_dim : Module.finrank K (Submodule.span K (Set.range tail)) ≤ n - (t + 1) :=
    (finrank_range_le_card (R := K) tail).trans (by simp)
  omega

end PrefixRankAndDownward

end Papers.arxiv_2502_05619
end
