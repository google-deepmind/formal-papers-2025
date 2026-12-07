module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Varonka, Kazuki Watanabe, "On
   Piecewise Affine Reachability with Bellman Operators", arXiv:2502.19923 (v3),
   https://arxiv.org/abs/2502.19923v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2502_19923.Defs
public import Papers.arxiv_2502_19923.RationalFixedPoint

/-!
# Matrix Semigroups and Product Family Reachability

Formalization of Section 3.3 of Varonka and Watanabe (`arXiv:2502.19923v3`),
connecting Bellman operator iterations on incomparable vectors (via tight actions) to the Product
Family Reachability (PFR) problem over semigroups of rational substochastic matrices, and proving
polynomial-time decidability in the single-matrix (unique tight action) case.

## Main declarations

- `Papers.arxiv_2502_19923.IsSubstochasticMat`: entrywise nonnegative rational matrices whose
  rows sum to at most `1`.
- `Papers.arxiv_2502_19923.ProductFamily`, `Papers.arxiv_2502_19923.ProductFamily.matrices`:
  product families of substochastic row sets and the induced finite matrix set $\mathcal{F}$.
- `Papers.arxiv_2502_19923.pfrMax`, `Papers.arxiv_2502_19923.pfrMin`,
  `Papers.arxiv_2502_19923.pfrOp`, `Papers.arxiv_2502_19923.IsPFRYes`: maximum and minimum
  PFR operators $F_{\max}, F_{\min}$ and zero-reachability predicate.
- `Papers.arxiv_2502_19923.tightProductFamily`,
  `Papers.arxiv_2502_19923.exists_tightActionRat_of_eq_uniqueFixedPoint`,
  `Papers.arxiv_2502_19923.bellmanOp_sub_eq_pfrOp_of_tight_traj`,
  `Papers.arxiv_2502_19923.bellmanOp_sub_eq_pfrOp_of_linfDist_lt`,
  `Papers.arxiv_2502_19923.bor_iff_pfr_of_tight_traj`,
  `Papers.arxiv_2502_19923.bor_iff_pfr_of_linfDist_lt`: reduction from BOR inside
  $U_\delta(\mu\Phi)$ (and along tight-action trajectories) to PFR (`Claim \ref{eps-facts}` and
  `Proposition \ref{probequiv}`).
- `Papers.arxiv_2502_19923.InSemigroupAt`,
  `Papers.arxiv_2502_19923.iterate_pfrMax_eq_zero_iff`,
  `Papers.arxiv_2502_19923.iterate_pfrMin_eq_zero_iff`: semigroup-product characterization of PFR
  and one-sided inequalities (`Remark \ref{not-just-reach}`).
- `Papers.arxiv_2502_19923.ker_pow_mulVecLin_mono_step`,
  `Papers.arxiv_2502_19923.ker_pow_mulVecLin_stabilize`,
  `Papers.arxiv_2502_19923.exists_pow_mulVec_eq_zero_iff_le_card`,
  `Papers.arxiv_2502_19923.decidableExistsPowMulVecEqZero`: ascending kernel chain bound and
  computable decision procedure for single-matrix zero reachability
  (`Proposition \ref{position-dec}`).

## Source correspondence

Corresponds to `main.tex`, Section 3.3 (`\label{sec:incomp}`, lines
669–893):
- `main.tex:715-737` (Substochastic matrices, product families, PFR problem):
  `IsSubstochasticMat`, `ProductFamily`, `ProductFamily.matrices`, `pfrMax`, `pfrMin`, `pfrOp`,
  `IsPFRYes`.
- `main.tex:744-796` (`Claim \ref{eps-facts}` and `Proposition \ref{probequiv}`):
  `tightProductFamily`, `exists_tightActionRat_of_eq_uniqueFixedPoint`,
  `actionVal_sub_eq_sum_of_isTightActionRat`, `bellmanOp_sub_eq_pfrOp_of_tight_step`,
  `bellmanOp_sub_eq_pfrOp_of_tight_traj`, `bellmanOp_sub_eq_pfrOp_of_linfDist_lt`,
  `bor_iff_pfr_of_tight_traj`, `bor_iff_pfr_of_linfDist_lt`.
- `main.tex:817-845` (`Remark \ref{not-just-reach}`): `InSemigroupAt`,
  `iterate_pfrMax_eq_zero_iff`, `iterate_pfrMin_eq_zero_iff`,
  `iterate_pfrMax_nonneg_of_inSemigroupAt_mulVec_eq_zero`,
  `iterate_pfrMin_nonpos_of_inSemigroupAt_mulVec_eq_zero`.
- `main.tex:857-883` (`Proposition \ref{position-dec}`): `ker_pow_mulVecLin_mono_step`,
  `ker_pow_mulVecLin_stabilize`, `finrank_ker_pow_mulVecLin_le_card`,
  `exists_ker_pow_mulVecLin_eq_succ_le_card`, `exists_pow_mulVec_eq_zero_iff_le_card`,
  `decidableExistsPowMulVecEqZero`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_19923

/-! ### Substochastic Matrices and Product Families -/

section ProductFamilyDefs

/-- A rational square matrix `A` is *substochastic* if every entry is nonnegative and every row
sum is at most `1`. -/
def IsSubstochasticMat {ι : Type*} [Fintype ι] (A : Matrix ι ι ℚ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j ≤ 1

/-- Definitional characterization of `IsSubstochasticMat`. -/
lemma isSubstochasticMat_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℚ) :
    IsSubstochasticMat A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j ≤ 1 :=
  Iff.rfl

/-- The identity matrix is substochastic. -/
lemma isSubstochasticMat_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsSubstochasticMat (1 : Matrix ι ι ℚ) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  · simp [Matrix.one_apply]

/-- The product of two substochastic matrices is substochastic. -/
lemma IsSubstochasticMat.mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℚ}
    (hA : IsSubstochasticMat A) (hB : IsSubstochasticMat B) :
    IsSubstochasticMat (A * B) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.1 i k) (hB.1 k j)
  · calc
      ∑ j, (A * B) i j = ∑ j, ∑ k, A i k * B k j := by
        simp only [Matrix.mul_apply]
      _ = ∑ k, ∑ j, A i k * B k j := Finset.sum_comm
      _ = ∑ k, A i k * ∑ j, B k j := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ k, A i k * 1 := by
        gcongr with k
        · exact hA.1 i k
        · exact hB.2 k
      _ = ∑ k, A i k := by simp
      _ ≤ 1 := hA.2 i

/-- A *product family* `F` specifies for each coordinate `i : ι` a nonempty finite set `F.rows i`
of substochastic rational row vectors. -/
structure ProductFamily (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Finite set of admissible rational row vectors for each row index `i`. -/
  rows : ι → Finset (ι → ℚ)
  /-- Every row set is nonempty. -/
  rows_nonempty : ∀ i, (rows i).Nonempty
  /-- Every admissible row vector is nonnegative with sum at most `1`. -/
  rows_substoch : ∀ i, ∀ r ∈ rows i, (∀ j, 0 ≤ r j) ∧ ∑ j, r j ≤ 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of matrices `A : Matrix ι ι ℚ` whose `i`-th row `A i` lies in `F.rows i` for every
`i`. -/
def ProductFamily.matrices (F : ProductFamily ι) : Set (Matrix ι ι ℚ) :=
  {A | ∀ i, A i ∈ F.rows i}

/-- Membership characterization for `ProductFamily.matrices`. -/
@[simp, grind =]
lemma ProductFamily.mem_matrices_iff (F : ProductFamily ι) (A : Matrix ι ι ℚ) :
    A ∈ F.matrices ↔ ∀ i, A i ∈ F.rows i :=
  Iff.rfl

/-- `ProductFamily.matrices` is always nonempty. -/
lemma ProductFamily.matrices_nonempty (F : ProductFamily ι) : F.matrices.Nonempty := by
  choose r hr using F.rows_nonempty
  refine ⟨Matrix.of r, fun i ↦ ?_⟩
  have hrow : Matrix.of r i = r i := funext fun _ ↦ rfl
  rw [hrow]
  exact hr i

/-- Every matrix in `F.matrices` is substochastic. -/
lemma ProductFamily.isSubstochasticMat_of_mem_matrices {F : ProductFamily ι}
    {A : Matrix ι ι ℚ} (hA : A ∈ F.matrices) :
    IsSubstochasticMat A :=
  ⟨fun i j ↦ (F.rows_substoch i (A i) (hA i)).1 j,
   fun i ↦ (F.rows_substoch i (A i) (hA i)).2⟩

/-- Maximum PFR operator `F_max(v)_i = max_{r ∈ F.rows i} ∑_j r_j v_j` on `ι → ℝ`. -/
def pfrMax (F : ProductFamily ι) (v : ι → ℝ) (i : ι) : ℝ :=
  (F.rows i).sup' (F.rows_nonempty i) (fun r ↦ ∑ j, (r j : ℝ) * v j)

/-- Definitional unfolding of `pfrMax`. -/
lemma pfrMax_def (F : ProductFamily ι) (v : ι → ℝ) :
    pfrMax F v = fun i ↦ (F.rows i).sup' (F.rows_nonempty i) (fun r ↦ ∑ j, (r j : ℝ) * v j) :=
  (rfl)

/-- Componentwise evaluation of `pfrMax`. -/
lemma pfrMax_apply (F : ProductFamily ι) (v : ι → ℝ) (i : ι) :
    pfrMax F v i = (F.rows i).sup' (F.rows_nonempty i) (fun r ↦ ∑ j, (r j : ℝ) * v j) :=
  (rfl)

/-- Minimum PFR operator `F_min(v)_i = min_{r ∈ F.rows i} ∑_j r_j v_j` on `ι → ℝ`. -/
def pfrMin (F : ProductFamily ι) (v : ι → ℝ) (i : ι) : ℝ :=
  (F.rows i).inf' (F.rows_nonempty i) (fun r ↦ ∑ j, (r j : ℝ) * v j)

/-- Definitional unfolding of `pfrMin`. -/
lemma pfrMin_def (F : ProductFamily ι) (v : ι → ℝ) :
    pfrMin F v = fun i ↦ (F.rows i).inf' (F.rows_nonempty i) (fun r ↦ ∑ j, (r j : ℝ) * v j) :=
  (rfl)

/-- Componentwise evaluation of `pfrMin`. -/
lemma pfrMin_apply (F : ProductFamily ι) (v : ι → ℝ) (i : ι) :
    pfrMin F v i = (F.rows i).inf' (F.rows_nonempty i) (fun r ↦ ∑ j, (r j : ℝ) * v j) :=
  (rfl)

/-- The PFR operator `F_kind ∈ {F_max, F_min}` on `ι → ℝ`. -/
def pfrOp (F : ProductFamily ι) (kind : BellmanKind) (v : ι → ℝ) : ι → ℝ :=
  match kind with
  | .max => pfrMax F v
  | .min => pfrMin F v

/-- `pfrOp` for `.max` reduces to `pfrMax`. -/
@[simp, grind =]
lemma pfrOp_max (F : ProductFamily ι) (v : ι → ℝ) :
    pfrOp F .max v = pfrMax F v :=
  (rfl)

/-- `pfrOp` for `.min` reduces to `pfrMin`. -/
@[simp, grind =]
lemma pfrOp_min (F : ProductFamily ι) (v : ι → ℝ) :
    pfrOp F .min v = pfrMin F v :=
  (rfl)

/-- Reachability predicate for the Product Family Reachability (PFR) problem: does there exist
`n : ℕ` such that `(pfrOp F kind)^[n] (toRealVec eps) = 0`? -/
def IsPFRYes (F : ProductFamily ι) (kind : BellmanKind) (eps : ι → ℚ) : Prop :=
  ∃ n : ℕ, ((pfrOp F kind)^[n]) (toRealVec eps) = 0

/-- Definitional characterization of `IsPFRYes`. -/
lemma isPFRYes_iff (F : ProductFamily ι) (kind : BellmanKind) (eps : ι → ℚ) :
    IsPFRYes F kind eps ↔ ∃ n : ℕ, ((pfrOp F kind)^[n]) (toRealVec eps) = 0 :=
  Iff.rfl

/-- For every `A ∈ F.matrices` and `v : ι → ℝ`, `A *ᵥ v ≤ pfrMax F v` componentwise. -/
lemma mulVec_le_pfrMax {F : ProductFamily ι} {A : Matrix ι ι ℚ} (hA : A ∈ F.matrices)
    (v : ι → ℝ) :
    A.map (Rat.cast : ℚ → ℝ) *ᵥ v ≤ pfrMax F v := by
  intro i
  rw [Matrix.mulVec, dotProduct, pfrMax_apply]
  exact Finset.le_sup' (fun r ↦ ∑ j, (r j : ℝ) * v j) (hA i)

/-- For every `A ∈ F.matrices` and `v : ι → ℝ`, `pfrMin F v ≤ A *ᵥ v` componentwise. -/
lemma pfrMin_le_mulVec {F : ProductFamily ι} {A : Matrix ι ι ℚ} (hA : A ∈ F.matrices)
    (v : ι → ℝ) :
    pfrMin F v ≤ A.map (Rat.cast : ℚ → ℝ) *ᵥ v := by
  intro i
  rw [Matrix.mulVec, dotProduct, pfrMin_apply]
  exact Finset.inf'_le (fun r ↦ ∑ j, (r j : ℝ) * v j) (hA i)

/-- For every `v : ι → ℝ`, there exists `A ∈ F.matrices` achieving `A *ᵥ v = pfrMax F v`. -/
lemma exists_mem_matrices_mulVec_eq_pfrMax (F : ProductFamily ι) (v : ι → ℝ) :
    ∃ A ∈ F.matrices, A.map (Rat.cast : ℚ → ℝ) *ᵥ v = pfrMax F v := by
  choose r hr_mem hr_eq using fun i ↦
    Finset.exists_mem_eq_sup' (F.rows_nonempty i) (fun r ↦ ∑ j, (r j : ℝ) * v j)
  have hrow : ∀ i, Matrix.of r i = r i := fun i ↦ funext fun _ ↦ rfl
  refine ⟨Matrix.of r, fun i ↦ by rw [hrow]; exact hr_mem i, ?_⟩
  ext i
  rw [Matrix.mulVec, dotProduct, pfrMax_apply, hr_eq i]
  simp

/-- For every `v : ι → ℝ`, there exists `A ∈ F.matrices` achieving `A *ᵥ v = pfrMin F v`. -/
lemma exists_mem_matrices_mulVec_eq_pfrMin (F : ProductFamily ι) (v : ι → ℝ) :
    ∃ A ∈ F.matrices, A.map (Rat.cast : ℚ → ℝ) *ᵥ v = pfrMin F v := by
  choose r hr_mem hr_eq using fun i ↦
    Finset.exists_mem_eq_inf' (F.rows_nonempty i) (fun r ↦ ∑ j, (r j : ℝ) * v j)
  have hrow : ∀ i, Matrix.of r i = r i := fun i ↦ funext fun _ ↦ rfl
  refine ⟨Matrix.of r, fun i ↦ by rw [hrow]; exact hr_mem i, ?_⟩
  ext i
  rw [Matrix.mulVec, dotProduct, pfrMin_apply, hr_eq i]
  simp

/-- `pfrMax F` is monotone with respect to the componentwise order on `ι → ℝ`. -/
lemma pfrMax_mono (F : ProductFamily ι) : Monotone (pfrMax F) := by
  intro u v huv i
  rw [pfrMax_apply, pfrMax_apply, Finset.sup'_le_iff]
  intro r hr
  have hsum : ∑ j, (r j : ℝ) * u j ≤ ∑ j, (r j : ℝ) * v j := by
    gcongr with j
    · exact Rat.cast_nonneg.mpr ((F.rows_substoch i r hr).1 j)
    · exact huv j
  exact hsum.trans (Finset.le_sup' (fun r' ↦ ∑ j, (r' j : ℝ) * v j) hr)

/-- `pfrMin F` is monotone with respect to the componentwise order on `ι → ℝ`. -/
lemma pfrMin_mono (F : ProductFamily ι) : Monotone (pfrMin F) := by
  intro u v huv i
  rw [pfrMin_apply, pfrMin_apply, Finset.le_inf'_iff]
  intro r hr
  have hsum : ∑ j, (r j : ℝ) * u j ≤ ∑ j, (r j : ℝ) * v j := by
    gcongr with j
    · exact Rat.cast_nonneg.mpr ((F.rows_substoch i r hr).1 j)
    · exact huv j
  exact (Finset.inf'_le (fun r' ↦ ∑ j, (r' j : ℝ) * u j) hr).trans hsum

/-- `pfrOp F kind` is monotone with respect to the componentwise order on `ι → ℝ`. -/
lemma pfrOp_mono (F : ProductFamily ι) (kind : BellmanKind) : Monotone (pfrOp F kind) := by
  cases kind
  · exact pfrMax_mono F
  · exact pfrMin_mono F

end ProductFamilyDefs

/-! ### Reduction from BOR to PFR (`Claim \ref{eps-facts}` and `Proposition \ref{probequiv}`) -/

section TightReduction

variable {S : Type*} {Act : S → Type*} [Fintype S] [DecidableEq S] [∀ s, Fintype (Act s)]

/-- The product family on `M.NonSink` whose `s`-th row set consists of the non-sink transition
distributions `fun s' ↦ M.prob s.1 a s'.1` over all rational-tight actions `a` at `s`. -/
def tightProductFamily (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (htight : ∀ s : M.NonSink, ∃ a : Act s.1, IsTightActionRat M tRat s a) :
    ProductFamily M.NonSink where
  rows s :=
    (Finset.univ.filter (fun a : Act s.1 ↦ IsTightActionRat M tRat s a)).image
      (fun a s' ↦ M.prob s.1 a s'.1)
  rows_nonempty s := by
    obtain ⟨a, ha⟩ := htight s
    exact ⟨fun s' ↦ M.prob s.1 a s'.1,
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, rfl⟩⟩
  rows_substoch s r hr := by
    rcases Finset.mem_image.mp hr with ⟨a, _, rfl⟩
    exact ⟨fun s' ↦ M.prob_nonneg s.1 a s'.1, M.sum_nonSink_prob_le_one s.1 a⟩

/-- Membership characterization for the row sets of `tightProductFamily`. -/
@[simp, grind =]
lemma mem_tightProductFamily_rows_iff (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (htight : ∀ s : M.NonSink, ∃ a : Act s.1, IsTightActionRat M tRat s a)
    (s : M.NonSink) (r : M.NonSink → ℚ) :
    r ∈ (tightProductFamily M tRat htight).rows s ↔
      ∃ a : Act s.1, IsTightActionRat M tRat s a ∧ (fun s' ↦ M.prob s.1 a s'.1) = r := by
  simp [tightProductFamily]

/-- First identity of `Claim \ref{eps-facts}`: for a tight action `a` at `s`, centering `actionVal`
at `tRat` eliminates the target transition probability `ℙ(s, a, target)`. -/
lemma actionVal_sub_eq_sum_of_isTightActionRat (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    {s : M.NonSink} {a : Act s.1} (ha : IsTightActionRat M tRat s a) (x : M.NonSink → ℝ) :
    actionVal M s a x - toRealVec tRat s =
      ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (x s' - toRealVec tRat s') := by
  have ht : actionVal M s a (toRealVec tRat) = toRealVec tRat s :=
    (isTightAction_iff M (toRealVec tRat) s a).mp
      ((isTightAction_toRealVec_iff M tRat s a).mpr ha)
  calc
    actionVal M s a x - toRealVec tRat s
      = actionVal M s a x - actionVal M s a (toRealVec tRat) := by rw [ht]
    _ = (∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * x s' + (M.prob s.1 a M.target : ℝ)) -
          (∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * toRealVec tRat s' +
            (M.prob s.1 a M.target : ℝ)) := by
          simp only [actionVal_def]
    _ = ∑ s' : M.NonSink,
          ((M.prob s.1 a s'.1 : ℝ) * x s' - (M.prob s.1 a s'.1 : ℝ) * toRealVec tRat s') := by
          rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    _ = ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (x s' - toRealVec tRat s') := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          ring

/-- Matrix-tuple form of the first identity in `Claim \ref{eps-facts}`: for any tuple `π` of
tight actions, `L_π(x) - t = M_π *ᵥ (x - t)`. -/
lemma actionTuple_sub_eq_mulVec (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (π : ∀ s : M.NonSink, Act s.1) (hπ : ∀ s, IsTightActionRat M tRat s (π s))
    (x : M.NonSink → ℝ) :
    (fun s ↦ actionVal M s (π s) x) - toRealVec tRat =
      (Matrix.of (fun s s' : M.NonSink ↦ (M.prob s.1 (π s) s'.1 : ℝ))) *ᵥ
        (x - toRealVec tRat) := by
  ext s
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact actionVal_sub_eq_sum_of_isTightActionRat M tRat (hπ s) x

/-- Second identity of `Claim \ref{eps-facts}`: at any vector `x` where optimal actions for
`bellmanOp M kind x` can be chosen tight, `Φ(x) - t = F(x - t)`. -/
lemma bellmanOp_sub_eq_pfrOp_of_tight_step (M : ReachMDP S Act) (kind : BellmanKind)
    (tRat : M.NonSink → ℚ) (htight : ∀ s : M.NonSink, ∃ a : Act s.1, IsTightActionRat M tRat s a)
    (x : M.NonSink → ℝ)
    (hx : ∀ s : M.NonSink, ∃ a : Act s.1,
      IsTightActionRat M tRat s a ∧ actionVal M s a x = bellmanOp M kind x s) :
    bellmanOp M kind x - toRealVec tRat =
      pfrOp (tightProductFamily M tRat htight) kind (x - toRealVec tRat) := by
  ext s
  cases kind
  · simp only [Pi.sub_apply, pfrOp_max, pfrMax_apply]
    refine le_antisymm ?_ ?_
    · obtain ⟨a, ha_tight, ha_val⟩ := hx s
      rw [← ha_val, actionVal_sub_eq_sum_of_isTightActionRat M tRat ha_tight x]
      have hmem : (fun s' ↦ M.prob s.1 a s'.1) ∈ (tightProductFamily M tRat htight).rows s :=
        (mem_tightProductFamily_rows_iff M tRat htight s _).mpr ⟨a, ha_tight, rfl⟩
      exact Finset.le_sup' (fun r ↦ ∑ s', (r s' : ℝ) * (x s' - toRealVec tRat s')) hmem
    · refine Finset.sup'_le _ _ fun r hr ↦ ?_
      rcases (mem_tightProductFamily_rows_iff M tRat htight s r).mp hr with ⟨a, ha_tight, rfl⟩
      rw [← actionVal_sub_eq_sum_of_isTightActionRat M tRat ha_tight x,
        bellmanOp_max, maxBellmanOp_apply]
      exact sub_le_sub_right
        (Finset.le_sup' (fun b : Act s.1 ↦ actionVal M s b x) (Finset.mem_univ a)) _
  · simp only [Pi.sub_apply, pfrOp_min, pfrMin_apply]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun r hr ↦ ?_
      rcases (mem_tightProductFamily_rows_iff M tRat htight s r).mp hr with ⟨a, ha_tight, rfl⟩
      rw [← actionVal_sub_eq_sum_of_isTightActionRat M tRat ha_tight x,
        bellmanOp_min, minBellmanOp_apply]
      exact sub_le_sub_right
        (Finset.inf'_le (fun b : Act s.1 ↦ actionVal M s b x) (Finset.mem_univ a)) _
    · obtain ⟨a, ha_tight, ha_val⟩ := hx s
      rw [← ha_val, actionVal_sub_eq_sum_of_isTightActionRat M tRat ha_tight x]
      have hmem : (fun s' ↦ M.prob s.1 a s'.1) ∈ (tightProductFamily M tRat htight).rows s :=
        (mem_tightProductFamily_rows_iff M tRat htight s _).mpr ⟨a, ha_tight, rfl⟩
      exact Finset.inf'_le (fun r ↦ ∑ s', (r s' : ℝ) * (x s' - toRealVec tRat s')) hmem

/-- Third identity of `Claim \ref{eps-facts}`: if every iterate along the trajectory from
`toRealVec sRat` admits tight optimal actions, then for all `n : ℕ`,
`Φ^[n](s) - t = F^[n](s - t)`. -/
theorem bellmanOp_sub_eq_pfrOp_of_tight_traj (M : ReachMDP S Act) (kind : BellmanKind)
    (tRat sRat : M.NonSink → ℚ)
    (htight : ∀ s : M.NonSink, ∃ a : Act s.1, IsTightActionRat M tRat s a)
    (htraj : ∀ k (s : M.NonSink), ∃ a : Act s.1,
      IsTightActionRat M tRat s a ∧
        actionVal M s a (((bellmanOp M kind)^[k]) (toRealVec sRat)) =
          bellmanOp M kind (((bellmanOp M kind)^[k]) (toRealVec sRat)) s)
    (n : ℕ) :
    ((bellmanOp M kind)^[n]) (toRealVec sRat) - toRealVec tRat =
      ((pfrOp (tightProductFamily M tRat htight) kind)^[n])
        (toRealVec (fun s ↦ sRat s - tRat s)) := by
  induction n with
  | zero =>
    ext s
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      bellmanOp_sub_eq_pfrOp_of_tight_step M kind tRat htight _ (htraj n), ih]

/-- `Proposition \ref{probequiv}`: when the Bellman trajectory starting from `sRat` uses only
tight actions with respect to `tRat`, the BOR instance `(M, kind, sRat, tRat)` is positive if and
only if the PFR instance `(tightProductFamily M tRat htight, kind, sRat - tRat)` is positive. -/
theorem bor_iff_pfr_of_tight_traj (M : ReachMDP S Act) (kind : BellmanKind)
    (tRat sRat : M.NonSink → ℚ)
    (htight : ∀ s : M.NonSink, ∃ a : Act s.1, IsTightActionRat M tRat s a)
    (htraj : ∀ k (s : M.NonSink), ∃ a : Act s.1,
      IsTightActionRat M tRat s a ∧
        actionVal M s a (((bellmanOp M kind)^[k]) (toRealVec sRat)) =
          bellmanOp M kind (((bellmanOp M kind)^[k]) (toRealVec sRat)) s) :
    IsBORYes M kind sRat tRat ↔
      IsPFRYes (tightProductFamily M tRat htight) kind (fun s ↦ sRat s - tRat s) := by
  simp only [isBORYes_iff, isPFRYes_iff]
  refine exists_congr fun n ↦ ?_
  rw [← sub_eq_zero, bellmanOp_sub_eq_pfrOp_of_tight_traj M kind tRat sRat htight htraj n]

/-- When `toRealVec tRat = uniqueFixedPoint M kind`, every non-sink state has at least one
rational-tight action with respect to `tRat`. -/
lemma exists_tightActionRat_of_eq_uniqueFixedPoint (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) (kind : BellmanKind) {tRat : M.NonSink → ℚ}
    (ht : toRealVec tRat = uniqueFixedPoint M kind) (s : M.NonSink) :
    ∃ a : Act s.1, IsTightActionRat M tRat s a := by
  obtain ⟨a, ha⟩ := exists_actionVal_eq_bellmanOp M kind (toRealVec tRat) s
  have hfp : bellmanOp M kind (toRealVec tRat) = toRealVec tRat := by
    rw [ht, bellmanOp_uniqueFixedPoint M hnec kind]
  rw [hfp] at ha
  exact ⟨a, (isTightAction_toRealVec_iff M tRat s a).mp
    ((isTightAction_iff M (toRealVec tRat) s a).mpr ha)⟩

/-- Whenever `sRat` lies in the tight-action neighborhood `U_δ(t)` around
`t = uniqueFixedPoint M kind`, every step along the trajectory from `sRat` uses only tight actions,
so `Φ^[n](sRat) - t = F^[n](sRat - t)` for all `n : ℕ` (`Claim \ref{eps-facts}`). -/
theorem bellmanOp_sub_eq_pfrOp_of_linfDist_lt (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) (kind : BellmanKind) {tRat sRat : M.NonSink → ℚ}
    (ht : toRealVec tRat = uniqueFixedPoint M kind)
    (hs : linfDist (toRealVec sRat) (uniqueFixedPoint M kind) <
      (tightActionThresholdRat M tRat : ℝ))
    (n : ℕ) :
    ((bellmanOp M kind)^[n]) (toRealVec sRat) - toRealVec tRat =
      ((pfrOp (tightProductFamily M tRat
        (exists_tightActionRat_of_eq_uniqueFixedPoint M hnec kind ht)) kind)^[n])
        (toRealVec (fun s ↦ sRat s - tRat s)) := by
  have hfp : bellmanOp M kind (toRealVec tRat) = toRealVec tRat := by
    rw [ht, bellmanOp_uniqueFixedPoint M hnec kind]
  refine bellmanOp_sub_eq_pfrOp_of_tight_traj M kind tRat sRat
    (exists_tightActionRat_of_eq_uniqueFixedPoint M hnec kind ht) (fun k s ↦ ?_) n
  obtain ⟨a, ha⟩ := exists_actionVal_eq_bellmanOp M kind
    (((bellmanOp M kind)^[k]) (toRealVec sRat)) s
  have hdist :
      linfDist (((bellmanOp M kind)^[k]) (toRealVec sRat)) (toRealVec tRat) <
        (tightActionThresholdRat M tRat : ℝ) := by
    rw [ht]
    exact (antitone_linfDist_iterate_bellmanOp_uniqueFixedPoint M hnec kind
      (toRealVec sRat) (Nat.zero_le k)).trans_lt hs
  have htight_real := isTightAction_of_actionVal_eq_bellmanOp_of_linfDist_lt
    M kind tRat hfp hdist ha
  exact ⟨a, (isTightAction_toRealVec_iff M tRat s a).mp htight_real, ha⟩

/-- `Proposition \ref{probequiv}` (`main.tex:744-748`): for any `d`-dimensional BOR instance with
`toRealVec tRat = uniqueFixedPoint M kind` and `sRat ∈ U_δ(t)`, the BOR instance
`(M, kind, sRat, tRat)` is equivalent to the PFR instance
`(tightProductFamily M tRat _, kind, sRat - tRat)`. -/
theorem bor_iff_pfr_of_linfDist_lt (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) (kind : BellmanKind) {tRat sRat : M.NonSink → ℚ}
    (ht : toRealVec tRat = uniqueFixedPoint M kind)
    (hs : linfDist (toRealVec sRat) (uniqueFixedPoint M kind) <
      (tightActionThresholdRat M tRat : ℝ)) :
    IsBORYes M kind sRat tRat ↔
      IsPFRYes (tightProductFamily M tRat
        (exists_tightActionRat_of_eq_uniqueFixedPoint M hnec kind ht))
        kind (fun s ↦ sRat s - tRat s) := by
  simp only [isBORYes_iff, isPFRYes_iff]
  refine exists_congr fun n ↦ ?_
  rw [← sub_eq_zero, bellmanOp_sub_eq_pfrOp_of_linfDist_lt M hnec kind ht hs n]

/-- When `sRat ∈ [0, 1]^{S_d}` and `toRealVec tRat = uniqueFixedPoint M kind`, the shifted vector
`eps := sRat - tRat` lies in `[-1, 1]^{S_d} ∩ ℚ^{S_d}` (`main.tex:794`). -/
lemma sub_uniqueFixedPoint_mem_Icc_neg_one_one (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) (kind : BellmanKind) {tRat sRat : M.NonSink → ℚ}
    (hs : ∀ s, sRat s ∈ Set.Icc (0 : ℚ) 1)
    (ht : toRealVec tRat = uniqueFixedPoint M kind) (s : M.NonSink) :
    sRat s - tRat s ∈ Set.Icc (-1 : ℚ) 1 := by
  have ht_mem := (mem_unitCube_iff _).mp (uniqueFixedPoint_mem_unitCube M hnec kind) s
  rw [← ht, toRealVec_apply] at ht_mem
  have ht0 : 0 ≤ tRat s := Rat.cast_nonneg.mp ht_mem.1
  have ht1 : tRat s ≤ 1 := by exact_mod_cast ht_mem.2
  exact ⟨by linarith [(hs s).1], by linarith [(hs s).2]⟩

end TightReduction

/-! ### Semigroup Products and One-Sided Bounds (`Remark \ref{not-just-reach}`) -/

section SemigroupRemark

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Length-`n` product predicate for the matrix semigroup generated by `F.matrices`:
`InSemigroupAt F 0 P ↔ P = 1`, and `InSemigroupAt F (n + 1) P` holds iff `P = A * P'` for some
`A ∈ F.matrices` and `InSemigroupAt F n P'`. -/
def InSemigroupAt (F : ProductFamily ι) : ℕ → Matrix ι ι ℚ → Prop
  | 0, P => P = 1
  | n + 1, P => ∃ A ∈ F.matrices, ∃ P', InSemigroupAt F n P' ∧ P = A * P'

/-- Base case `n = 0` of `InSemigroupAt`. -/
@[simp, grind =]
lemma inSemigroupAt_zero (F : ProductFamily ι) (P : Matrix ι ι ℚ) :
    InSemigroupAt F 0 P ↔ P = 1 :=
  Iff.rfl

/-- Inductive step `n + 1` of `InSemigroupAt`. -/
@[simp, grind =]
lemma inSemigroupAt_succ (F : ProductFamily ι) (n : ℕ) (P : Matrix ι ι ℚ) :
    InSemigroupAt F (n + 1) P ↔ ∃ A ∈ F.matrices, ∃ P', InSemigroupAt F n P' ∧ P = A * P' :=
  Iff.rfl

/-- Explicit disjunctive characterization of `InSemigroupAt`. -/
lemma inSemigroupAt_iff (F : ProductFamily ι) (n : ℕ) (P : Matrix ι ι ℚ) :
    InSemigroupAt F n P ↔
      (n = 0 ∧ P = 1) ∨
        (∃ n' A P', n = n' + 1 ∧ A ∈ F.matrices ∧ InSemigroupAt F n' P' ∧ P = A * P') := by
  cases n with
  | zero => simp
  | succ n' => simp

/-- Every length-`n` semigroup product of matrices in `F.matrices` is substochastic. -/
lemma InSemigroupAt.isSubstochasticMat {F : ProductFamily ι} {n : ℕ} {P : Matrix ι ι ℚ}
    (hP : InSemigroupAt F n P) :
    IsSubstochasticMat P := by
  induction n generalizing P with
  | zero =>
    rw [inSemigroupAt_zero] at hP
    subst hP
    exact isSubstochasticMat_one
  | succ n ih =>
    rcases (inSemigroupAt_succ F n P).mp hP with ⟨A, hA, P', hP', rfl⟩
    exact (F.isSubstochasticMat_of_mem_matrices hA).mul (ih hP')

omit [DecidableEq ι] in
private lemma cast_mul_ratCast (A B : Matrix ι ι ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) =
      A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma mulVec_mono_of_mem_matrices {F : ProductFamily ι} {A : Matrix ι ι ℚ}
    (hA : A ∈ F.matrices) {u v : ι → ℝ} (huv : u ≤ v) :
    A.map (Rat.cast : ℚ → ℝ) *ᵥ u ≤ A.map (Rat.cast : ℚ → ℝ) *ᵥ v := by
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  gcongr with j
  · exact Rat.cast_nonneg.mpr ((F.rows_substoch i (A i) (hA i)).1 j)
  · exact huv j

/-- Every length-`n` product `P` from `F.matrices` satisfies `P *ᵥ v ≤ (pfrMax F)^[n] v`. -/
lemma mulVec_le_iterate_pfrMax {F : ProductFamily ι} {n : ℕ} {P : Matrix ι ι ℚ}
    (hP : InSemigroupAt F n P) (v : ι → ℝ) :
    P.map (Rat.cast : ℚ → ℝ) *ᵥ v ≤ ((pfrMax F)^[n]) v := by
  induction n generalizing P with
  | zero =>
    rw [inSemigroupAt_zero] at hP
    subst hP
    simp
  | succ n ih =>
    rcases (inSemigroupAt_succ F n P).mp hP with ⟨A, hA, P', hP', rfl⟩
    rw [cast_mul_ratCast, ← Matrix.mulVec_mulVec, Function.iterate_succ_apply']
    exact (mulVec_mono_of_mem_matrices hA (ih hP')).trans (mulVec_le_pfrMax hA _)

/-- Every length-`n` product `P` from `F.matrices` satisfies `(pfrMin F)^[n] v ≤ P *ᵥ v`. -/
lemma iterate_pfrMin_le_mulVec {F : ProductFamily ι} {n : ℕ} {P : Matrix ι ι ℚ}
    (hP : InSemigroupAt F n P) (v : ι → ℝ) :
    ((pfrMin F)^[n]) v ≤ P.map (Rat.cast : ℚ → ℝ) *ᵥ v := by
  induction n generalizing P with
  | zero =>
    rw [inSemigroupAt_zero] at hP
    subst hP
    simp
  | succ n ih =>
    rcases (inSemigroupAt_succ F n P).mp hP with ⟨A, hA, P', hP', rfl⟩
    rw [cast_mul_ratCast, ← Matrix.mulVec_mulVec, Function.iterate_succ_apply']
    exact (pfrMin_le_mulVec hA _).trans (mulVec_mono_of_mem_matrices hA (ih hP'))

/-- For every `n : ℕ` and `v : ι → ℝ`, there exists a length-`n` product `P` from `F.matrices`
realizing `P *ᵥ v = (pfrMax F)^[n] v`. -/
lemma exists_inSemigroupAt_mulVec_eq_iterate_pfrMax (F : ProductFamily ι) (n : ℕ) (v : ι → ℝ) :
    ∃ P, InSemigroupAt F n P ∧ P.map (Rat.cast : ℚ → ℝ) *ᵥ v = ((pfrMax F)^[n]) v := by
  induction n with
  | zero =>
    exact ⟨1, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨P', hP', hP'_eq⟩ := ih
    obtain ⟨A, hA, hA_eq⟩ := exists_mem_matrices_mulVec_eq_pfrMax F (((pfrMax F)^[n]) v)
    refine ⟨A * P', (inSemigroupAt_succ F n (A * P')).mpr ⟨A, hA, P', hP', rfl⟩, ?_⟩
    rw [cast_mul_ratCast, ← Matrix.mulVec_mulVec, hP'_eq, hA_eq, Function.iterate_succ_apply']

/-- For every `n : ℕ` and `v : ι → ℝ`, there exists a length-`n` product `P` from `F.matrices`
realizing `P *ᵥ v = (pfrMin F)^[n] v`. -/
lemma exists_inSemigroupAt_mulVec_eq_iterate_pfrMin (F : ProductFamily ι) (n : ℕ) (v : ι → ℝ) :
    ∃ P, InSemigroupAt F n P ∧ P.map (Rat.cast : ℚ → ℝ) *ᵥ v = ((pfrMin F)^[n]) v := by
  induction n with
  | zero =>
    exact ⟨1, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨P', hP', hP'_eq⟩ := ih
    obtain ⟨A, hA, hA_eq⟩ := exists_mem_matrices_mulVec_eq_pfrMin F (((pfrMin F)^[n]) v)
    refine ⟨A * P', (inSemigroupAt_succ F n (A * P')).mpr ⟨A, hA, P', hP', rfl⟩, ?_⟩
    rw [cast_mul_ratCast, ← Matrix.mulVec_mulVec, hP'_eq, hA_eq, Function.iterate_succ_apply']

/-- Part (b)(1) of `Remark \ref{not-just-reach}`: if some length-`n` semigroup product `P` maps
`eps` to `0`, then `0 ≤ (pfrMax F)^[n] eps`. -/
theorem iterate_pfrMax_nonneg_of_inSemigroupAt_mulVec_eq_zero (F : ProductFamily ι) (n : ℕ)
    (eps : ι → ℝ) (h : ∃ P, InSemigroupAt F n P ∧ P.map (Rat.cast : ℚ → ℝ) *ᵥ eps = 0) :
    0 ≤ ((pfrMax F)^[n]) eps := by
  obtain ⟨P, hP, hP0⟩ := h
  calc
    (0 : ι → ℝ) = P.map (Rat.cast : ℚ → ℝ) *ᵥ eps := hP0.symm
    _ ≤ ((pfrMax F)^[n]) eps := mulVec_le_iterate_pfrMax hP eps

/-- Part (b)(2) of `Remark \ref{not-just-reach}`: if some length-`n` semigroup product `P` maps
`eps` to `0`, then `(pfrMin F)^[n] eps ≤ 0`. -/
theorem iterate_pfrMin_nonpos_of_inSemigroupAt_mulVec_eq_zero (F : ProductFamily ι) (n : ℕ)
    (eps : ι → ℝ) (h : ∃ P, InSemigroupAt F n P ∧ P.map (Rat.cast : ℚ → ℝ) *ᵥ eps = 0) :
    ((pfrMin F)^[n]) eps ≤ 0 := by
  obtain ⟨P, hP, hP0⟩ := h
  calc
    ((pfrMin F)^[n]) eps ≤ P.map (Rat.cast : ℚ → ℝ) *ᵥ eps := iterate_pfrMin_le_mulVec hP eps
    _ = 0 := hP0

/-- Part (a)(1) of `Remark \ref{not-just-reach}`: `(pfrMax F)^[n] eps = 0` iff some length-`n`
semigroup product maps `eps` to `0` and every length-`n` semigroup product maps `eps` to `≤ 0`. -/
theorem iterate_pfrMax_eq_zero_iff (F : ProductFamily ι) (n : ℕ) (eps : ι → ℝ) :
    ((pfrMax F)^[n]) eps = 0 ↔
      (∃ P, InSemigroupAt F n P ∧ P.map (Rat.cast : ℚ → ℝ) *ᵥ eps = 0) ∧
        (∀ P', InSemigroupAt F n P' → P'.map (Rat.cast : ℚ → ℝ) *ᵥ eps ≤ 0) := by
  constructor
  · intro h0
    refine ⟨?_, fun P' hP' ↦ h0 ▸ mulVec_le_iterate_pfrMax hP' eps⟩
    obtain ⟨P, hP, hP_eq⟩ := exists_inSemigroupAt_mulVec_eq_iterate_pfrMax F n eps
    exact ⟨P, hP, hP_eq.trans h0⟩
  · rintro ⟨hex, hall⟩
    refine le_antisymm ?_ (iterate_pfrMax_nonneg_of_inSemigroupAt_mulVec_eq_zero F n eps hex)
    obtain ⟨P', hP', hP'_eq⟩ := exists_inSemigroupAt_mulVec_eq_iterate_pfrMax F n eps
    rw [← hP'_eq]
    exact hall P' hP'

/-- Part (a)(2) of `Remark \ref{not-just-reach}`: `(pfrMin F)^[n] eps = 0` iff some length-`n`
semigroup product maps `eps` to `0` and every length-`n` semigroup product maps `eps` to `≥ 0`. -/
theorem iterate_pfrMin_eq_zero_iff (F : ProductFamily ι) (n : ℕ) (eps : ι → ℝ) :
    ((pfrMin F)^[n]) eps = 0 ↔
      (∃ P, InSemigroupAt F n P ∧ P.map (Rat.cast : ℚ → ℝ) *ᵥ eps = 0) ∧
        (∀ P', InSemigroupAt F n P' → 0 ≤ P'.map (Rat.cast : ℚ → ℝ) *ᵥ eps) := by
  constructor
  · intro h0
    refine ⟨?_, fun P' hP' ↦ h0 ▸ iterate_pfrMin_le_mulVec hP' eps⟩
    obtain ⟨P, hP, hP_eq⟩ := exists_inSemigroupAt_mulVec_eq_iterate_pfrMin F n eps
    exact ⟨P, hP, hP_eq.trans h0⟩
  · rintro ⟨hex, hall⟩
    refine le_antisymm (iterate_pfrMin_nonpos_of_inSemigroupAt_mulVec_eq_zero F n eps hex) ?_
    obtain ⟨P', hP', hP'_eq⟩ := exists_inSemigroupAt_mulVec_eq_iterate_pfrMin F n eps
    rw [← hP'_eq]
    exact hall P' hP'

end SemigroupRemark

/-! ### Single-Matrix Kernel Chain and Decidability (`Proposition \ref{position-dec}`) -/

section SingleMatrixDecidability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ascending kernel chain step (`Proposition \ref{position-dec}`):
`ker (A ^ n) ≤ ker (A ^ (n + 1))` for every rational square matrix `A` and `n : ℕ`. -/
lemma ker_pow_mulVecLin_mono_step (A : Matrix ι ι ℚ) (n : ℕ) :
    LinearMap.ker (Matrix.mulVecLin (A ^ n)) ≤
      LinearMap.ker (Matrix.mulVecLin (A ^ (n + 1))) := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  rw [pow_succ', ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- Monotonicity of the kernel sequence `n ↦ ker (A ^ n)`. -/
lemma ker_pow_mulVecLin_mono (A : Matrix ι ι ℚ) :
    Monotone (fun n ↦ LinearMap.ker (Matrix.mulVecLin (A ^ n))) :=
  monotone_nat_of_le_succ (ker_pow_mulVecLin_mono_step A)

/-- Kernel stabilization (`Proposition \ref{position-dec}`): once `ker (A ^ n) = ker (A ^ (n + 1))`,
the kernel chain remains constant at all subsequent powers `n + k`. -/
theorem ker_pow_mulVecLin_stabilize (A : Matrix ι ι ℚ) (n : ℕ)
    (heq : LinearMap.ker (Matrix.mulVecLin (A ^ n)) =
      LinearMap.ker (Matrix.mulVecLin (A ^ (n + 1)))) (k : ℕ) :
    LinearMap.ker (Matrix.mulVecLin (A ^ (n + k))) =
      LinearMap.ker (Matrix.mulVecLin (A ^ n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_antisymm ?_ (ker_pow_mulVecLin_mono A (Nat.le_add_right n (k + 1)))
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hsplit : n + (k + 1) = (n + 1) + k := by omega
    rw [hsplit, pow_add, ← Matrix.mulVec_mulVec] at hx
    have hmem : A ^ k *ᵥ x ∈ LinearMap.ker (Matrix.mulVecLin (A ^ (n + 1))) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hx
    rw [← heq, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_add] at hmem
    have hmem_nk : x ∈ LinearMap.ker (Matrix.mulVecLin (A ^ (n + k))) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hmem
    rwa [ih] at hmem_nk

/-- Dimension bound for `ker (A ^ n)`: `Module.finrank ℚ (ker (A ^ n)) ≤ Fintype.card ι`. -/
lemma finrank_ker_pow_mulVecLin_le_card (A : Matrix ι ι ℚ) (n : ℕ) :
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A ^ n))) ≤ Fintype.card ι := by
  calc
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A ^ n)))
      ≤ Module.finrank ℚ (ι → ℚ) := Submodule.finrank_le _
    _ = Fintype.card ι := Module.finrank_pi ℚ

/-- By the ascending chain of subspace dimensions bounded by `Fintype.card ι`, the kernel chain
`n ↦ ker (A ^ n)` must stabilize at some index `m ≤ Fintype.card ι`. -/
lemma exists_ker_pow_mulVecLin_eq_succ_le_card (A : Matrix ι ι ℚ) :
    ∃ m ≤ Fintype.card ι,
      LinearMap.ker (Matrix.mulVecLin (A ^ m)) =
        LinearMap.ker (Matrix.mulVecLin (A ^ (m + 1))) := by
  by_contra hno
  push Not at hno
  have hgrow : ∀ m ≤ Fintype.card ι + 1,
      m ≤ Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A ^ m))) := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hm_le : m ≤ Fintype.card ι := Nat.lt_succ_iff.mp hm
      have hle_sub :
          LinearMap.ker (Matrix.mulVecLin (A ^ m)) ≤
            LinearMap.ker (Matrix.mulVecLin (A ^ (m + 1))) :=
        ker_pow_mulVecLin_mono_step A m
      have hlt_finrank :
          Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A ^ m))) <
            Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A ^ (m + 1)))) := by
        refine lt_of_le_of_ne (Submodule.finrank_mono hle_sub) fun hfin ↦ ?_
        exact hno m hm_le (Submodule.eq_of_le_of_finrank_eq hle_sub hfin)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_succ_of_le hm_le)) hlt_finrank)
  have hcontra := hgrow (Fintype.card ι + 1) le_rfl
  have hbound := finrank_ker_pow_mulVecLin_le_card A (Fintype.card ι + 1)
  omega

/-- Every power `A ^ n` has kernel contained in `ker (A ^ Fintype.card ι)`. -/
lemma ker_pow_mulVecLin_le_card (A : Matrix ι ι ℚ) (n : ℕ) :
    LinearMap.ker (Matrix.mulVecLin (A ^ n)) ≤
      LinearMap.ker (Matrix.mulVecLin (A ^ Fintype.card ι)) := by
  by_cases hn : n ≤ Fintype.card ι
  · exact ker_pow_mulVecLin_mono A hn
  · obtain ⟨m, hm_le, hm_eq⟩ := exists_ker_pow_mulVecLin_eq_succ_le_card A
    have hmn : m ≤ n := le_trans hm_le (le_of_not_ge hn)
    have hstab : LinearMap.ker (Matrix.mulVecLin (A ^ n)) =
        LinearMap.ker (Matrix.mulVecLin (A ^ m)) := by
      have hdecomp : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
      rw [hdecomp]
      exact ker_pow_mulVecLin_stabilize A m hm_eq (n - m)
    rw [hstab]
    exact ker_pow_mulVecLin_mono A hm_le

/-- `Proposition \ref{position-dec}` (bounded horizon): there exists `n : ℕ` with `A ^ n *ᵥ eps = 0`
if and only if there exists `n ≤ Fintype.card ι` with `A ^ n *ᵥ eps = 0`. -/
theorem exists_pow_mulVec_eq_zero_iff_le_card (A : Matrix ι ι ℚ) (eps : ι → ℚ) :
    (∃ n : ℕ, A ^ n *ᵥ eps = 0) ↔ (∃ n ≤ Fintype.card ι, A ^ n *ᵥ eps = 0) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨Fintype.card ι, le_rfl, ?_⟩
    have hmem : eps ∈ LinearMap.ker (Matrix.mulVecLin (A ^ n)) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hn
    have hmem_card := ker_pow_mulVecLin_le_card A n hmem
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem_card
    exact hmem_card
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-- `Proposition \ref{position-dec}` (computable decidability): whether there exists `n : ℕ`
satisfying `A ^ n *ᵥ eps = 0` is decidable by bounded search over `n ≤ Fintype.card ι`. -/
def decidableExistsPowMulVecEqZero (A : Matrix ι ι ℚ) (eps : ι → ℚ) :
    Decidable (∃ n : ℕ, A ^ n *ᵥ eps = 0) :=
  decidable_of_iff (∃ n : Fin (Fintype.card ι + 1), A ^ (n : ℕ) *ᵥ eps = 0) <| by
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, hn⟩
    · intro hex
      obtain ⟨n, hle, hn⟩ := (exists_pow_mulVec_eq_zero_iff_le_card A eps).mp hex
      exact ⟨⟨n, Nat.lt_succ_of_le hle⟩, hn⟩

end SingleMatrixDecidability

end Papers.arxiv_2502_19923
