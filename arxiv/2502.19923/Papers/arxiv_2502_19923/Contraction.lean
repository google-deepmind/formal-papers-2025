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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2502_19923.Defs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# $\ell^\infty$ Contraction, Unique Fixed Points, and Convergence Bounds for Bellman Operators

Formalization of the $\ell^\infty$ metric on finite index types, the quantitative $d$-step escape
bound $1 - B^d$ in finite MDPs without end components, $d$-step Banach contraction and unique fixed
point existence for reachability Bellman operators, global value iteration convergence, the
analytical Haddad--Monmege logarithmic step bound, the computable rational step bound, and the
decidability bound when $t \neq \mu\Phi$.

## Main declarations

- `Papers.arxiv_2502_19923.linfDist`, `Papers.arxiv_2502_19923.linfDistRat`: $\ell^\infty$
  distances on finite index types over $\mathbb{R}$ and $\mathbb{Q}$.
- `Papers.arxiv_2502_19923.minPosProb`, `Papers.arxiv_2502_19923.policyMat`,
  `Papers.arxiv_2502_19923.policyTargetVec`, `Papers.arxiv_2502_19923.policyProdMat`,
  `Papers.arxiv_2502_19923.noEndComponents_policyProdMat_rowSum_le`,
  `Papers.arxiv_2502_19923.noEndComponents_pow_rowSum_le`: minimum positive transition
  probability, positional policy matrices, matrix products, and the $d$-step escape bound
  $1 - B^d$ in MDPs without end components.
- `Papers.arxiv_2502_19923.linfDist_bellmanOp_le`,
  `Papers.arxiv_2502_19923.linfDist_iterate_bellmanOp_le`,
  `Papers.arxiv_2502_19923.uniqueFixedPoint`,
  `Papers.arxiv_2502_19923.linfDist_bellmanOp_uniqueFixedPoint_le`,
  `Papers.arxiv_2502_19923.tendsto_iterate_bellmanOp`,
  `Papers.arxiv_2502_19923.monotone_iterate_bellmanOp_zero`,
  `Papers.arxiv_2502_19923.tendsto_iterate_bellmanOp_zero`,
  `Papers.arxiv_2502_19923.uniqueFixedPoint_mem_unitCube`: non-expansiveness, $d$-step
  contraction, unique fixed point in $[0, 1]^{S_d}$, and global convergence.
- `Papers.arxiv_2502_19923.exists_iterate_linfDist_lt_log_bound`,
  `Papers.arxiv_2502_19923.convergenceStepBoundRat`,
  `Papers.arxiv_2502_19923.linfDist_iterate_convergenceStepBoundRat_lt`,
  `Papers.arxiv_2502_19923.exists_bound_of_iterate_eq_target`: analytical logarithmic step bound,
  computable rational step bound, and reachability step bound when $t \neq \mu\Phi$.

## Source correspondence

Corresponds to `main.tex`:
- `main.tex:151-155` ($\ell^\infty$-metric): `linfDist`, `linfDistRat`.
- `main.tex:158-160` (Monotone VI from $\mathbf{0}$): `monotone_iterate_bellmanOp_zero`,
  `tendsto_iterate_bellmanOp_zero`.
- `main.tex:168-171` (`Proposition \ref{all-converge}`): `tendsto_iterate_bellmanOp`.
- `main.tex:217-278` (`Lemma \ref{Phi-lip-like}`): `linfDist_bellmanOp_uniqueFixedPoint_le`.
- `main.tex:280-310` (`Proposition \ref{t-not-fp}`): `exists_bound_of_iterate_eq_target`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal Topology
open Filter

namespace Papers.arxiv_2502_19923

/-! ### $\ell^\infty$ Distance on Finite Index Types -/

private lemma fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private lemma le_fold_max_zero {ι : Type*} {s : Finset ι} {f : ι → ℚ} {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih his)

private lemma fold_max_zero_le {ι : Type*} {s : Finset ι} {f : ι → ℚ} {c : ℚ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, f i ≤ c) :
    s.fold max 0 f ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

section LinfDist

variable {ι : Type*} [Fintype ι]

/-- The $\ell^\infty$-distance `max_{i} |x_i - y_i|` between real vectors on a finite index type
`ι`. -/
def linfDist (x y : ι → ℝ) : ℝ :=
  ((Finset.univ.sup fun i : ι ↦ ‖x i - y i‖₊ : NNReal) : ℝ)

/-- Definitional unfolding of `linfDist`. -/
lemma linfDist_def (x y : ι → ℝ) :
    linfDist x y = ((Finset.univ.sup fun i : ι ↦ ‖x i - y i‖₊ : NNReal) : ℝ) := (rfl)

/-- Rational $\ell^\infty$-distance `max_{i} |x_i - y_i|` between rational vectors on a finite
index type `ι`. -/
def linfDistRat (x y : ι → ℚ) : ℚ :=
  Finset.univ.fold max 0 fun i : ι ↦ |x i - y i|

/-- Definitional unfolding of `linfDistRat`. -/
lemma linfDistRat_def (x y : ι → ℚ) :
    linfDistRat x y = Finset.univ.fold max 0 fun i : ι ↦ |x i - y i| := (rfl)

/-- `linfDist` is nonnegative. -/
lemma linfDist_nonneg (x y : ι → ℝ) : 0 ≤ linfDist x y :=
  NNReal.coe_nonneg _

/-- `linfDist` from a vector to itself is zero. -/
@[simp, grind =]
lemma linfDist_self (x : ι → ℝ) : linfDist x x = 0 := by
  simp [linfDist_def]

/-- `linfDist` is symmetric. -/
lemma linfDist_comm (x y : ι → ℝ) : linfDist x y = linfDist y x := by
  rw [linfDist_def, linfDist_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [← neg_sub, nnNorm_neg]

/-- Each coordinate difference `|x i - y i|` is bounded by `linfDist x y`. -/
lemma abs_sub_le_linfDist (x y : ι → ℝ) (i : ι) : |x i - y i| ≤ linfDist x y := by
  rw [linfDist_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j : ι ↦ ‖x j - y j‖₊) (Finset.mem_univ i))

/-- If `|x i - y i| ≤ c` for all `i` with `0 ≤ c`, then `linfDist x y ≤ c`. -/
lemma linfDist_le_of_forall {x y : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i - y i| ≤ c) :
    linfDist x y ≤ c := by
  rw [linfDist_def]
  lift c to NNReal using hc
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact h i

/-- Triangle inequality for `linfDist`. -/
lemma linfDist_triangle (x y z : ι → ℝ) : linfDist x z ≤ linfDist x y + linfDist y z := by
  refine linfDist_le_of_forall (add_nonneg (linfDist_nonneg x y) (linfDist_nonneg y z)) fun i ↦ ?_
  calc
    |x i - z i| ≤ |x i - y i| + |y i - z i| := abs_sub_le (x i) (y i) (z i)
    _ ≤ linfDist x y + linfDist y z :=
        add_le_add (abs_sub_le_linfDist x y i) (abs_sub_le_linfDist y z i)

/-- `linfDist x y = 0` if and only if `x = y`. -/
@[simp, grind =]
lemma linfDist_eq_zero_iff (x y : ι → ℝ) : linfDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ linfDist_self x⟩
  have hi : |x i - y i| ≤ 0 := h ▸ abs_sub_le_linfDist x y i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

/-- `linfDist` coincides with the product metric `dist` on `ι → ℝ`. -/
lemma linfDist_eq_dist (x y : ι → ℝ) : linfDist x y = dist x y := by
  refine le_antisymm ?_ ?_
  · refine linfDist_le_of_forall dist_nonneg fun i ↦ ?_
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  · rw [dist_pi_le_iff (linfDist_nonneg x y)]
    intro i
    rw [Real.dist_eq]
    exact abs_sub_le_linfDist x y i

/-- Rational `linfDistRat` is nonnegative. -/
lemma linfDistRat_nonneg (x y : ι → ℚ) : 0 ≤ linfDistRat x y :=
  fold_max_zero_nonneg Finset.univ _

/-- Coordinate bound for `linfDistRat`. -/
lemma abs_sub_le_linfDistRat (x y : ι → ℚ) (i : ι) : |x i - y i| ≤ linfDistRat x y :=
  le_fold_max_zero (Finset.mem_univ i)

/-- Upper bound criterion for `linfDistRat`. -/
lemma linfDistRat_le_of_forall {x y : ι → ℚ} {c : ℚ} (hc : 0 ≤ c) (h : ∀ i, |x i - y i| ≤ c) :
    linfDistRat x y ≤ c :=
  fold_max_zero_le hc fun i _ ↦ h i

/-- `linfDist` on cast rational vectors equals the cast of `linfDistRat`. -/
@[simp, grind =]
lemma linfDist_toRealVec (x y : ι → ℚ) :
    linfDist (toRealVec x) (toRealVec y) = (linfDistRat x y : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine linfDist_le_of_forall (Rat.cast_nonneg.mpr (linfDistRat_nonneg x y)) fun i ↦ ?_
    simp only [toRealVec_apply, ← Rat.cast_sub, ← Rat.cast_abs]
    exact Rat.cast_mono (abs_sub_le_linfDistRat x y i)
  · rw [linfDistRat_def]
    have hfold : ∀ s : Finset ι,
        ((s.fold max 0 fun i ↦ |x i - y i| : ℚ) : ℝ) ≤
          linfDist (toRealVec x) (toRealVec y) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using linfDist_nonneg (toRealVec x) (toRealVec y)
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha, Rat.cast_max, max_le_iff]
        refine ⟨?_, ih⟩
        rw [Rat.cast_abs, Rat.cast_sub, ← toRealVec_apply, ← toRealVec_apply]
        exact abs_sub_le_linfDist (toRealVec x) (toRealVec y) a
    exact hfold Finset.univ

/-- Rational `linfDistRat x y = 0` if and only if `x = y`. -/
@[simp, grind =]
lemma linfDistRat_eq_zero_iff (x y : ι → ℚ) : linfDistRat x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · have hi : |x i - y i| ≤ 0 := h ▸ abs_sub_le_linfDistRat x y i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
  · subst h
    exact le_antisymm (linfDistRat_le_of_forall le_rfl fun _ ↦ by simp) (linfDistRat_nonneg x x)

/-- Order-sandwich inequality for `linfDist`: if `u ≤ x ≤ v` and `u ≤ y ≤ v`, then
`linfDist x y ≤ linfDist u v`. -/
lemma linfDist_le_of_le_of_le {u v x y : ι → ℝ} (hx : u ≤ x ∧ x ≤ v) (hy : u ≤ y ∧ y ≤ v) :
    linfDist x y ≤ linfDist u v := by
  refine linfDist_le_of_forall (linfDist_nonneg u v) fun i ↦ ?_
  have h1 : x i - y i ≤ |u i - v i| := by
    linarith [hx.2 i, hy.1 i, neg_abs_le (u i - v i)]
  have h2 : -(x i - y i) ≤ |u i - v i| := by
    linarith [hx.1 i, hy.2 i, neg_abs_le (u i - v i)]
  exact (abs_le.mpr ⟨by linarith, h1⟩).trans (abs_sub_le_linfDist u v i)

/-- Any two vectors in `unitCube ι` have `linfDist` at most `1`. -/
lemma linfDist_le_one_of_mem_unitCube {x y : ι → ℝ} (hx : x ∈ unitCube ι) (hy : y ∈ unitCube ι) :
    linfDist x y ≤ 1 := by
  rw [mem_unitCube_iff] at hx hy
  refine linfDist_le_of_forall zero_le_one fun i ↦ ?_
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

end LinfDist

/-! ### Minimum Positive Transition Probability and Escape Bound -/

section EscapeBound

variable {S : Type*} {Act : S → Type*} [Fintype S] [DecidableEq S] [∀ s, Fintype (Act s)]

/-- Minimum positive transition probability in `M`, defaulting to `1` if all transition
probabilities are zero. -/
def minPosProb (M : ReachMDP S Act) : ℚ :=
  let posSet : Finset (Σ s : S, Act s × S) :=
    Finset.univ.filter fun sas ↦ 0 < M.prob sas.1 sas.2.1 sas.2.2
  if h : posSet.Nonempty then
    posSet.inf' h fun sas ↦ M.prob sas.1 sas.2.1 sas.2.2
  else
    1

/-- `minPosProb M` is strictly positive. -/
lemma minPosProb_pos (M : ReachMDP S Act) : 0 < minPosProb M := by
  unfold minPosProb
  dsimp only
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro sas hsas
    exact (Finset.mem_filter.mp hsas).2
  · exact zero_lt_one

/-- Every nonzero transition probability in `M` is at least `minPosProb M`. -/
lemma minPosProb_le (M : ReachMDP S Act) {s : S} {a : Act s} {s' : S} (h : M.prob s a s' ≠ 0) :
    minPosProb M ≤ M.prob s a s' := by
  have hpos : 0 < M.prob s a s' := lt_of_le_of_ne (M.prob_nonneg s a s') (Ne.symm h)
  unfold minPosProb
  dsimp only
  have hmem : (⟨s, a, s'⟩ : Σ u : S, Act u × S) ∈
      Finset.univ.filter (fun sas ↦ 0 < M.prob sas.1 sas.2.1 sas.2.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
  have _hne : (Finset.univ.filter (fun sas : Σ u : S, Act u × S ↦
      0 < M.prob sas.1 sas.2.1 sas.2.2)).Nonempty := ⟨_, hmem⟩
  split_ifs
  exact Finset.inf'_le _ hmem

/-- `minPosProb M` is at most `1`. -/
lemma minPosProb_le_one (M : ReachMDP S Act) : minPosProb M ≤ 1 := by
  unfold minPosProb
  dsimp only
  split_ifs with h
  · obtain ⟨sas, hsas⟩ := h
    exact (Finset.inf'_le _ hsas).trans (M.prob_le_one sas.1 sas.2.1 sas.2.2)
  · exact le_rfl

/-- Sub-stochastic transition matrix `P_π` on non-sink states induced by positional scheduler
`π`. -/
def policyMat (M : ReachMDP S Act) (π : PositionalScheduler M) :
    Matrix M.NonSink M.NonSink ℚ :=
  Matrix.of fun s s' ↦ M.prob s.1 (π s) s'.1

/-- Componentwise evaluation of `policyMat`. -/
@[simp, grind =]
lemma policyMat_apply (M : ReachMDP S Act) (π : PositionalScheduler M) (s s' : M.NonSink) :
    policyMat M π s s' = M.prob s.1 (π s) s'.1 := (rfl)

/-- Direct target transition vector `b_π(s) = ℙ(s, π(s), target)` on non-sink states induced by
positional scheduler `π`. -/
def policyTargetVec (M : ReachMDP S Act) (π : PositionalScheduler M) : M.NonSink → ℚ :=
  fun s ↦ M.prob s.1 (π s) M.target

/-- Componentwise evaluation of `policyTargetVec`. -/
@[simp, grind =]
lemma policyTargetVec_apply (M : ReachMDP S Act) (π : PositionalScheduler M) (s : M.NonSink) :
    policyTargetVec M π s = M.prob s.1 (π s) M.target := (rfl)

/-- Product `Q 0 * Q 1 * ... * Q (k - 1)` of a sequence of policy transition matrices. -/
def policyProdMat (M : ReachMDP S Act) (Q : ℕ → Matrix M.NonSink M.NonSink ℚ) :
    ℕ → Matrix M.NonSink M.NonSink ℚ
  | 0 => 1
  | k + 1 => policyProdMat M Q k * Q k

/-- Base case of `policyProdMat` at `0`. -/
@[simp, grind =]
lemma policyProdMat_zero (M : ReachMDP S Act) (Q : ℕ → Matrix M.NonSink M.NonSink ℚ) :
    policyProdMat M Q 0 = 1 := (rfl)

/-- Recursive step of `policyProdMat` at `k + 1`. -/
@[simp, grind =]
lemma policyProdMat_succ (M : ReachMDP S Act) (Q : ℕ → Matrix M.NonSink M.NonSink ℚ) (k : ℕ) :
    policyProdMat M Q (k + 1) = policyProdMat M Q k * Q k := (rfl)

/-- Constant sequences in `policyProdMat` reduce to matrix powers. -/
lemma policyProdMat_const (M : ReachMDP S Act) (π : PositionalScheduler M) (k : ℕ) :
    policyProdMat M (fun _ ↦ policyMat M π) k = (policyMat M π) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [policyProdMat, ih, pow_succ]

private lemma policyProdMat_succ_left (M : ReachMDP S Act)
    (Q : ℕ → Matrix M.NonSink M.NonSink ℚ) (k : ℕ) :
    policyProdMat M Q (k + 1) = Q 0 * policyProdMat M (fun m ↦ Q (m + 1)) k := by
  induction k with
  | zero =>
    simp [policyProdMat]
  | succ k ih =>
    change policyProdMat M Q (k + 1) * Q (k + 1) =
      Q 0 * (policyProdMat M (fun m ↦ Q (m + 1)) k * Q (k + 1))
    rw [ih, Matrix.mul_assoc]

/-- Entries of a product of positional policy matrices are nonnegative. -/
lemma policyProdMat_nonneg (M : ReachMDP S Act)
    {Q : ℕ → Matrix M.NonSink M.NonSink ℚ}
    (hQ : ∀ m, ∃ π : PositionalScheduler M, Q m = policyMat M π) (k : ℕ) (s s' : M.NonSink) :
    0 ≤ policyProdMat M Q k s s' := by
  induction k generalizing s s' with
  | zero =>
    simp only [policyProdMat, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    simp only [policyProdMat, Matrix.mul_apply]
    refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (ih s u) ?_
    obtain ⟨π, hπ⟩ := hQ k
    rw [hπ, policyMat_apply]
    exact M.prob_nonneg u.1 (π u) s'.1

private lemma policyProdMat_rowSum_le_one (M : ReachMDP S Act)
    {Q : ℕ → Matrix M.NonSink M.NonSink ℚ}
    (hQ : ∀ m, ∃ π : PositionalScheduler M, Q m = policyMat M π) (k : ℕ) (s : M.NonSink) :
    ∑ s' : M.NonSink, policyProdMat M Q k s s' ≤ 1 := by
  induction k generalizing s with
  | zero =>
    simp [policyProdMat, Matrix.one_apply]
  | succ k ih =>
    simp only [policyProdMat, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ u : M.NonSink, ∑ s' : M.NonSink, policyProdMat M Q k s u * Q k u s'
        = ∑ u : M.NonSink, policyProdMat M Q k s u * ∑ s' : M.NonSink, Q k u s' := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ u : M.NonSink, policyProdMat M Q k s u * 1 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (policyProdMat_nonneg M hQ k s u)
          obtain ⟨π, hπ⟩ := hQ k
          simp only [hπ, policyMat_apply]
          exact M.sum_nonSink_prob_le_one u.1 (π u)
      _ ≤ 1 := by
          simpa only [mul_one] using ih s

private lemma policyProdMat_rowSum_succ_le (M : ReachMDP S Act)
    {Q : ℕ → Matrix M.NonSink M.NonSink ℚ}
    (hQ : ∀ m, ∃ π : PositionalScheduler M, Q m = policyMat M π) (k : ℕ) (s : M.NonSink) :
    ∑ s' : M.NonSink, policyProdMat M Q (k + 1) s s' ≤
      ∑ s' : M.NonSink, policyProdMat M Q k s s' := by
  simp only [policyProdMat, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [← Finset.mul_sum]
  obtain ⟨π, hπ⟩ := hQ k
  simp only [hπ, policyMat_apply]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (M.sum_nonSink_prob_le_one u.1 (π u))
      (policyProdMat_nonneg M hQ k s u)

private lemma policyProdMat_rowSum_antitone (M : ReachMDP S Act)
    {Q : ℕ → Matrix M.NonSink M.NonSink ℚ}
    (hQ : ∀ m, ∃ π : PositionalScheduler M, Q m = policyMat M π) (s : M.NonSink) :
    Antitone (fun k ↦ ∑ s' : M.NonSink, policyProdMat M Q k s s') :=
  antitone_nat_of_succ_le fun k ↦ policyProdMat_rowSum_succ_le M hQ k s

private lemma noEndComponents_policyProdMat_rowSum_lt_one (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) {Q : ℕ → Matrix M.NonSink M.NonSink ℚ}
    (hQ : ∀ m, ∃ π : PositionalScheduler M, Q m = policyMat M π) (s : M.NonSink) :
    ∑ s' : M.NonSink, policyProdMat M Q (Fintype.card M.NonSink) s s' < 1 := by
  classical
  set d := Fintype.card M.NonSink
  by_contra hnot
  have hge : 1 ≤ ∑ s' : M.NonSink, policyProdMat M Q d s s' := not_lt.mp hnot
  have hrow_one : ∀ m ≤ d, ∑ s' : M.NonSink, policyProdMat M Q m s s' = 1 := fun m hm ↦
    le_antisymm (policyProdMat_rowSum_le_one M hQ m s)
      (hge.trans (policyProdMat_rowSum_antitone M hQ s hm))
  let R : ℕ → Finset M.NonSink := fun m ↦
    Finset.univ.filter fun u ↦ policyProdMat M Q m s u ≠ 0
  let U : ℕ → Finset M.NonSink := fun k ↦
    (Finset.range (k + 1)).biUnion R
  have hU_mono : Monotone U := fun a b hab ↦
    Finset.biUnion_subset_biUnion_of_subset_left R (Finset.range_mono (Nat.succ_le_succ hab))
  have hU0 : (U 0).card = 1 := by
    have hR0 : R 0 = {s} := by
      ext u
      simp [R, policyProdMat, Matrix.one_apply, eq_comm]
    simp [U, hR0]
  have hstab : ∃ k < d, U (k + 1) = U k := by
    by_contra hstrict
    push Not at hstrict
    have hcard : ∀ k ≤ d, k + 1 ≤ (U k).card := by
      intro k hk
      induction k with
      | zero => simp [hU0]
      | succ k ih =>
        have hlt : (U k).card < (U (k + 1)).card :=
          Finset.card_lt_card ⟨hU_mono (Nat.le_succ k), fun hsub ↦
            hstrict k hk (Finset.Subset.antisymm hsub (hU_mono (Nat.le_succ k)))⟩
        have := ih (Nat.le_of_succ_le hk)
        omega
    have hd_le : d + 1 ≤ (U d).card := hcard d le_rfl
    have hsub : (U d).card ≤ d := Finset.card_le_univ (U d)
    omega
  obtain ⟨k, hkd, hUk⟩ := hstab
  have hR_step : ∀ m < d, ∀ u ∈ R m, ∑ v : M.NonSink, Q m u v = 1 := by
    intro m hm u hu
    have hsum1 : ∑ v : M.NonSink, policyProdMat M Q m s v * ∑ w : M.NonSink, Q m v w = 1 := by
      have h1 := hrow_one (m + 1) (Nat.succ_le_of_lt hm)
      simp only [policyProdMat, Matrix.mul_apply] at h1
      rw [Finset.sum_comm] at h1
      simpa only [Finset.mul_sum] using h1
    have hsum2 : ∑ v : M.NonSink, policyProdMat M Q m s v = 1 := hrow_one m (Nat.le_of_lt hm)
    by_contra hne1
    obtain ⟨π, hπ⟩ := hQ m
    have hlt1 : ∑ w : M.NonSink, Q m u w < 1 := by
      refine lt_of_le_of_ne ?_ hne1
      simp only [hπ, policyMat_apply]
      exact M.sum_nonSink_prob_le_one u.1 (π u)
    have hpos : 0 < policyProdMat M Q m s u :=
      lt_of_le_of_ne (policyProdMat_nonneg M hQ m s u) (Ne.symm (Finset.mem_filter.mp hu).2)
    have hstrict_sum :
        ∑ v : M.NonSink, policyProdMat M Q m s v * ∑ w : M.NonSink, Q m v w <
          ∑ v : M.NonSink, policyProdMat M Q m s v * 1 := by
      refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨u, Finset.mem_univ u, ?_⟩
      · obtain ⟨πv, hπv⟩ := hQ m
        refine mul_le_mul_of_nonneg_left ?_ (policyProdMat_nonneg M hQ m s v)
        simp only [hπv, policyMat_apply]
        exact M.sum_nonSink_prob_le_one v.1 (πv v)
      · exact mul_lt_mul_of_pos_left hlt1 hpos
    simp only [mul_one] at hstrict_sum
    linarith
  have hmem_Uk : ∀ u ∈ U k, ∃ j ≤ k, u ∈ R j := by
    intro u hu
    obtain ⟨j, hj, hju⟩ := Finset.mem_biUnion.mp hu
    exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hju⟩
  choose idx hidx_le hidx_mem using fun u : {u // u ∈ U k} ↦ hmem_Uk u.1 u.2
  obtain ⟨π_seq, hπ_seq⟩ := Classical.axiom_of_choice hQ
  let π_fix : PositionalScheduler M := fun u ↦
    if hu : u ∈ U k then π_seq (idx ⟨u, hu⟩) u else Classical.arbitrary (Act u.1)
  have hUk_closed : ∀ u ∈ U k, ∀ s' : S, M.prob u.1 (π_fix u) s' ≠ 0 →
      ∃ (hs' : s' ≠ M.target ∧ s' ≠ M.fail), ⟨s', hs'⟩ ∈ U k := by
    intro u hu s' hprob
    have hfix : π_fix u = π_seq (idx ⟨u, hu⟩) u := by simp [π_fix, hu]
    rw [hfix] at hprob
    set j := idx ⟨u, hu⟩
    have hj_lt : j < d := lt_of_le_of_lt (hidx_le ⟨u, hu⟩) hkd
    have hrow_u : ∑ v : M.NonSink, Q j u v = 1 := hR_step j hj_lt u (hidx_mem ⟨u, hu⟩)
    simp only [hπ_seq j, policyMat_apply] at hrow_u
    have hsinks := M.sum_nonSink_prob_add_sinks u.1 (π_seq j u)
    have htarget0 : M.prob u.1 (π_seq j u) M.target = 0 := by
      linarith [M.prob_nonneg u.1 (π_seq j u) M.target, M.prob_nonneg u.1 (π_seq j u) M.fail]
    have hfail0 : M.prob u.1 (π_seq j u) M.fail = 0 := by
      linarith [M.prob_nonneg u.1 (π_seq j u) M.target, M.prob_nonneg u.1 (π_seq j u) M.fail]
    have hs't : s' ≠ M.target := fun h ↦ hprob (h ▸ htarget0)
    have hs'f : s' ≠ M.fail := fun h ↦ hprob (h ▸ hfail0)
    refine ⟨⟨hs't, hs'f⟩, ?_⟩
    have hsucc_pos : 0 < policyProdMat M Q (j + 1) s ⟨s', hs't, hs'f⟩ := by
      simp only [policyProdMat, Matrix.mul_apply]
      refine Finset.sum_pos' (fun w _ ↦ mul_nonneg (policyProdMat_nonneg M hQ j s w) ?_)
        ⟨u, Finset.mem_univ u, mul_pos ?_ ?_⟩
      · simp only [hπ_seq j, policyMat_apply]
        exact M.prob_nonneg w.1 (π_seq j w) s'
      · exact lt_of_le_of_ne (policyProdMat_nonneg M hQ j s u)
          (Ne.symm (Finset.mem_filter.mp (hidx_mem ⟨u, hu⟩)).2)
      · simp only [hπ_seq j, policyMat_apply]
        exact lt_of_le_of_ne (M.prob_nonneg u.1 (π_seq j u) s') (Ne.symm hprob)
    have hmem_Rj1 : ⟨s', hs't, hs'f⟩ ∈ R (j + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hsucc_pos⟩
    have hmem_Uk1 : ⟨s', hs't, hs'f⟩ ∈ U (k + 1) :=
      Finset.mem_biUnion.mpr ⟨j + 1,
        Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.lt_succ_of_le (hidx_le ⟨u, hu⟩))), hmem_Rj1⟩
    rwa [hUk] at hmem_Uk1
  let step : M.NonSink → M.NonSink → Prop := fun x y ↦
    x ∈ U k ∧ M.prob x.1 (π_fix x) y.1 ≠ 0
  let reachFinset : M.NonSink → Finset M.NonSink := fun x ↦
    Finset.univ.filter fun y ↦ Relation.ReflTransGen step x y
  have hreach_mem : ∀ x ∈ U k, ∀ y, Relation.ReflTransGen step x y → y ∈ U k := by
    intro x hx y hrt
    induction hrt with
    | refl => exact hx
    | @tail b c _ hstep ih =>
      exact (hUk_closed b ih c.1 hstep.2).2
  have hreach_sub : ∀ x ∈ U k, reachFinset x ⊆ U k := fun x hx y hy ↦
    hreach_mem x hx y (Finset.mem_filter.mp hy).2
  have hs_Uk : s ∈ U k :=
    Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k),
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, by simp [policyProdMat]⟩⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    Finset.exists_min_image (U k) (fun x ↦ (reachFinset x).card) ⟨s, hs_Uk⟩
  let S' : Set S := {x : S | ∃ (hx : x ≠ M.target ∧ x ≠ M.fail), ⟨x, hx⟩ ∈ reachFinset u₀}
  let Act' : ∀ x : S, Set (Act x) := fun x ↦
    if hx : x ≠ M.target ∧ x ≠ M.fail then {π_fix ⟨x, hx⟩} else ∅
  rw [hasNoEndComponents_iff] at hnec
  refine hnec S' Act' ?_
  rw [isEndComponent_iff]
  refine ⟨⟨u₀.1, u₀.2, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, .refl⟩⟩,
    ⟨u₀.1, ⟨u₀.2, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, .refl⟩⟩,
      π_fix u₀, by simp [Act', u₀.2]⟩, ?_, ?_⟩
  · intro x ⟨hx, hxu⟩ a ha y hprob
    have ha_eq : a = π_fix ⟨x, hx⟩ := by
      simpa [Act', hx] using ha
    subst ha_eq
    obtain ⟨hy, hy_Uk⟩ := hUk_closed ⟨x, hx⟩ (hreach_sub u₀ hu₀_mem hxu) y hprob
    refine ⟨hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (Finset.mem_filter.mp hxu).2.tail ⟨hreach_sub u₀ hu₀_mem hxu, hprob⟩
  · intro x ⟨hx, hxu⟩ y ⟨hy, hyu⟩
    have hvx_Uk : ⟨x, hx⟩ ∈ U k := hreach_sub u₀ hu₀_mem hxu
    have hsub_reach : reachFinset ⟨x, hx⟩ ⊆ reachFinset u₀ := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hxu).2.trans (Finset.mem_filter.mp hz).2⟩
    have heq_reach : reachFinset ⟨x, hx⟩ = reachFinset u₀ :=
      Finset.eq_of_subset_of_card_le hsub_reach (hu₀_min ⟨x, hx⟩ hvx_Uk)
    have hxy_rt : Relation.ReflTransGen step ⟨x, hx⟩ ⟨y, hy⟩ :=
      (Finset.mem_filter.mp (heq_reach ▸ hyu)).2
    have hrt_lift : ∀ u v : M.NonSink,
        Relation.ReflTransGen step u v → u ∈ reachFinset u₀ →
        Relation.ReflTransGen
          (fun a b ↦ ∃ (_ha : a ∈ S') (act : Act a), act ∈ Act' a ∧ M.prob a act b ≠ 0)
          u.1 v.1 := by
      intro u v huv hu_reach
      induction huv with
      | refl => exact .refl
      | @tail b c hab hbc ih =>
        have hb_reach : b ∈ reachFinset u₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu_reach).2.trans hab⟩
        have hb_S' : b.1 ∈ S' := ⟨b.2, hb_reach⟩
        refine ih.tail ⟨hb_S', π_fix b, ?_, hbc.2⟩
        simp [Act', b.2]
    exact hrt_lift ⟨x, hx⟩ ⟨y, hy⟩ hxy_rt hxu

private lemma one_sub_policyProdMat_rowSum_ge (M : ReachMDP S Act) :
    ∀ (k : ℕ) (Q : ℕ → Matrix M.NonSink M.NonSink ℚ),
      (∀ m, ∃ π : PositionalScheduler M, Q m = policyMat M π) →
      ∀ s : M.NonSink,
        ∑ s' : M.NonSink, policyProdMat M Q k s s' < 1 →
        (minPosProb M) ^ k ≤ 1 - ∑ s' : M.NonSink, policyProdMat M Q k s s'
  | 0, _, _, s, hlt => by
    simp [policyProdMat, Matrix.one_apply] at hlt
  | k + 1, Q, hQ, s, hlt => by
    have hB_pos : 0 < minPosProb M := minPosProb_pos M
    have hB_le1 : minPosProb M ≤ 1 := minPosProb_le_one M
    let Q' : ℕ → Matrix M.NonSink M.NonSink ℚ := fun m ↦ Q (m + 1)
    have hQ' : ∀ m, ∃ π : PositionalScheduler M, Q' m = policyMat M π := fun m ↦ hQ (m + 1)
    have hdecomp :
        1 - ∑ s' : M.NonSink, policyProdMat M Q (k + 1) s s' =
          (1 - ∑ u : M.NonSink, Q 0 s u) +
            ∑ u : M.NonSink, Q 0 s u * (1 - ∑ s' : M.NonSink, policyProdMat M Q' k u s') := by
      rw [policyProdMat_succ_left]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have h1 :
          ∑ u : M.NonSink, ∑ s' : M.NonSink, Q 0 s u * policyProdMat M Q' k u s' =
            ∑ u : M.NonSink, Q 0 s u * ∑ s' : M.NonSink, policyProdMat M Q' k u s' :=
        Finset.sum_congr rfl fun u _ ↦ by rw [Finset.mul_sum]
      have h2 :
          ∑ u : M.NonSink, Q 0 s u * (1 - ∑ s' : M.NonSink, policyProdMat M Q' k u s') =
            ∑ u : M.NonSink, Q 0 s u -
              ∑ u : M.NonSink, Q 0 s u * ∑ s' : M.NonSink, policyProdMat M Q' k u s' := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
    obtain ⟨π₀, hπ₀⟩ := hQ 0
    have hrow0_le : ∑ u : M.NonSink, Q 0 s u ≤ 1 := by
      simp only [hπ₀, policyMat_apply]
      exact M.sum_nonSink_prob_le_one s.1 (π₀ s)
    have htail_nonneg :
        0 ≤ ∑ u : M.NonSink, Q 0 s u * (1 - ∑ s' : M.NonSink, policyProdMat M Q' k u s') := by
      refine Finset.sum_nonneg fun u _ ↦ mul_nonneg ?_ ?_
      · simp only [hπ₀, policyMat_apply]
        exact M.prob_nonneg s.1 (π₀ s) u.1
      · linarith [policyProdMat_rowSum_le_one M hQ' k u]
    by_cases hrow0_lt : ∑ u : M.NonSink, Q 0 s u < 1
    · have hsinks := M.sum_nonSink_prob_add_sinks s.1 (π₀ s)
      simp only [hπ₀, policyMat_apply] at hrow0_lt
      have hsink_nz : M.prob s.1 (π₀ s) M.target ≠ 0 ∨ M.prob s.1 (π₀ s) M.fail ≠ 0 := by
        by_contra hboth
        push Not at hboth
        linarith
      have hB_le_gap : minPosProb M ≤ 1 - ∑ u : M.NonSink, Q 0 s u := by
        simp only [hπ₀, policyMat_apply]
        rcases hsink_nz with ht | hf
        · linarith [minPosProb_le M ht, M.prob_nonneg s.1 (π₀ s) M.fail]
        · linarith [minPosProb_le M hf, M.prob_nonneg s.1 (π₀ s) M.target]
      have hpow_le : (minPosProb M) ^ (k + 1) ≤ minPosProb M := by
        simpa only [pow_one] using pow_le_pow_of_le_one hB_pos.le hB_le1 (Nat.le_add_left 1 k)
      linarith
    · have hrow0_eq : ∑ u : M.NonSink, Q 0 s u = 1 := le_antisymm hrow0_le (not_lt.mp hrow0_lt)
      have hex_u : ∃ u : M.NonSink,
          Q 0 s u ≠ 0 ∧ ∑ s' : M.NonSink, policyProdMat M Q' k u s' < 1 := by
        by_contra hall
        push Not at hall
        have heq1 :
            ∑ s' : M.NonSink, policyProdMat M Q (k + 1) s s' = ∑ u : M.NonSink, Q 0 s u := by
          rw [policyProdMat_succ_left]
          simp only [Matrix.mul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.mul_sum]
          by_cases hzu : Q 0 s u = 0
          · simp [hzu]
          · have hge1 := hall u hzu
            have hle1 := policyProdMat_rowSum_le_one M hQ' k u
            rw [le_antisymm hle1 hge1, mul_one]
        linarith
      obtain ⟨u, hu_nz, hu_lt⟩ := hex_u
      have hB_le_Qu : minPosProb M ≤ Q 0 s u := by
        rw [hπ₀, policyMat_apply] at hu_nz ⊢
        exact minPosProb_le M hu_nz
      have hih := one_sub_policyProdMat_rowSum_ge M k Q' hQ' u hu_lt
      have hsingle :
          Q 0 s u * (1 - ∑ s' : M.NonSink, policyProdMat M Q' k u s') ≤
            ∑ v : M.NonSink, Q 0 s v * (1 - ∑ s' : M.NonSink, policyProdMat M Q' k v s') := by
        refine Finset.single_le_sum (f := fun v : M.NonSink ↦
            Q 0 s v * (1 - ∑ s' : M.NonSink, policyProdMat M Q' k v s'))
          (fun v _ ↦ mul_nonneg ?_ ?_) (Finset.mem_univ u)
        · simp only [hπ₀, policyMat_apply]
          exact M.prob_nonneg s.1 (π₀ s) v.1
        · linarith [policyProdMat_rowSum_le_one M hQ' k v]
      have hmul :
          (minPosProb M) ^ (k + 1) ≤
            Q 0 s u * (1 - ∑ s' : M.NonSink, policyProdMat M Q' k u s') := by
        rw [pow_succ']
        exact mul_le_mul hB_le_Qu hih (pow_nonneg hB_pos.le k)
          (by rw [hπ₀, policyMat_apply]; exact M.prob_nonneg s.1 (π₀ s) u.1)
      linarith

/-- Quantitative escape bound for any non-stationary sequence of positional policy matrices in an
MDP without end components: after `d = Fintype.card M.NonSink` steps, every row sum is at most
`1 - (minPosProb M) ^ d`. -/
theorem noEndComponents_policyProdMat_rowSum_le (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) {Q : ℕ → Matrix M.NonSink M.NonSink ℚ}
    (hQ : ∀ m, ∃ π : PositionalScheduler M, Q m = policyMat M π) (s : M.NonSink) :
    ∑ s' : M.NonSink, policyProdMat M Q (Fintype.card M.NonSink) s s' ≤
      1 - (minPosProb M) ^ Fintype.card M.NonSink := by
  have hlt := noEndComponents_policyProdMat_rowSum_lt_one M hnec hQ s
  have hge := one_sub_policyProdMat_rowSum_ge M (Fintype.card M.NonSink) Q hQ s hlt
  linarith

/-- Quantitative escape bound in MDPs without end components: for every positional scheduler `π`
and non-sink state `s`, the `d`-step transition mass remaining in `M.NonSink` is at most
`1 - (minPosProb M) ^ d` where `d = Fintype.card M.NonSink`. -/
theorem noEndComponents_pow_rowSum_le (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (π : PositionalScheduler M) (s : M.NonSink) :
    ∑ s' : M.NonSink, ((policyMat M π) ^ Fintype.card M.NonSink) s s' ≤
      1 - (minPosProb M) ^ Fintype.card M.NonSink := by
  have h := noEndComponents_policyProdMat_rowSum_le M hnec
    (Q := fun _ ↦ policyMat M π) (fun _ ↦ ⟨π, rfl⟩) s
  simpa only [policyProdMat_const] using h

/-! ### $d$-Step Contraction, Unique Fixed Point, and Convergence Bounds -/

private lemma bellmanOp_sub_le_exists_action (M : ReachMDP S Act) (kind : BellmanKind)
    (x y : M.NonSink → ℝ) (s : M.NonSink) :
    ∃ a : Act s.1,
      bellmanOp M kind x s - bellmanOp M kind y s ≤
        ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (x s' - y s') := by
  cases kind
  · obtain ⟨a, ha⟩ := exists_actionVal_eq_bellmanOp M .max x s
    refine ⟨a, ?_⟩
    have hy_le : actionVal M s a y ≤ bellmanOp M .max y s := by
      rw [bellmanOp_max, maxBellmanOp_apply]
      exact Finset.le_sup' (fun b ↦ actionVal M s b y) (Finset.mem_univ a)
    have hdiff :
        actionVal M s a x - actionVal M s a y =
          ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (x s' - y s') := by
      simp only [actionVal_def, mul_sub, Finset.sum_sub_distrib]
      ring
    linarith
  · obtain ⟨a, ha⟩ := exists_actionVal_eq_bellmanOp M .min y s
    refine ⟨a, ?_⟩
    have hx_le : bellmanOp M .min x s ≤ actionVal M s a x := by
      rw [bellmanOp_min, minBellmanOp_apply]
      exact Finset.inf'_le (fun b ↦ actionVal M s b x) (Finset.mem_univ a)
    have hdiff :
        actionVal M s a x - actionVal M s a y =
          ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (x s' - y s') := by
      simp only [actionVal_def, mul_sub, Finset.sum_sub_distrib]
      ring
    linarith

private lemma policyProdMat_congr_prefix (M : ReachMDP S Act)
    (Q₁ Q₂ : ℕ → Matrix M.NonSink M.NonSink ℚ) :
    ∀ k : ℕ, (∀ m < k, Q₁ m = Q₂ m) → policyProdMat M Q₁ k = policyProdMat M Q₂ k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [policyProdMat]
    rw [policyProdMat_congr_prefix M Q₁ Q₂ k fun m hm ↦ h m (Nat.lt_succ_of_lt hm),
      h k (Nat.lt_succ_self k)]

private lemma iterate_bellmanOp_sub_le_policyProdMat (M : ReachMDP S Act) (kind : BellmanKind) :
    ∀ (k : ℕ) (x y : M.NonSink → ℝ) (s : M.NonSink),
      ∃ Q : ℕ → Matrix M.NonSink M.NonSink ℚ,
        (∀ m, ∃ π : PositionalScheduler M, Q m = policyMat M π) ∧
        ((bellmanOp M kind)^[k]) x s - ((bellmanOp M kind)^[k]) y s ≤
          ∑ s' : M.NonSink, (policyProdMat M Q k s s' : ℝ) * (x s' - y s')
  | 0, x, y, s => by
    let π₀ : PositionalScheduler M := fun u ↦ Classical.arbitrary (Act u.1)
    refine ⟨fun _ ↦ policyMat M π₀, fun _ ↦ ⟨π₀, rfl⟩, ?_⟩
    simp [policyProdMat, Matrix.one_apply, apply_ite]
  | k + 1, x, y, s => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    obtain ⟨Q₀, hQ₀, hih⟩ :=
      iterate_bellmanOp_sub_le_policyProdMat M kind k (bellmanOp M kind x) (bellmanOp M kind y) s
    choose a_act ha_act using fun u : M.NonSink ↦ bellmanOp_sub_le_exists_action M kind x y u
    let π_k : PositionalScheduler M := fun u ↦ a_act u
    let Q : ℕ → Matrix M.NonSink M.NonSink ℚ := fun m ↦ if m < k then Q₀ m else policyMat M π_k
    refine ⟨Q, fun m ↦ ?_, ?_⟩
    · dsimp only [Q]
      split_ifs with hm
      · exact hQ₀ m
      · exact ⟨π_k, rfl⟩
    · have hQ_eq : policyProdMat M Q (k + 1) = policyProdMat M Q₀ k * policyMat M π_k := by
        simp only [policyProdMat]
        rw [policyProdMat_congr_prefix M Q Q₀ k fun m hm ↦ by simp [Q, hm]]
        simp [Q]
      rw [hQ_eq]
      calc
        ((bellmanOp M kind)^[k]) (bellmanOp M kind x) s -
            ((bellmanOp M kind)^[k]) (bellmanOp M kind y) s
          ≤ ∑ u : M.NonSink, (policyProdMat M Q₀ k s u : ℝ) *
              (bellmanOp M kind x u - bellmanOp M kind y u) := hih
        _ ≤ ∑ u : M.NonSink, (policyProdMat M Q₀ k s u : ℝ) *
              ∑ v : M.NonSink, (policyMat M π_k u v : ℝ) * (x v - y v) := by
            refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
            · exact ha_act u
            · exact Rat.cast_nonneg.mpr (policyProdMat_nonneg M hQ₀ k s u)
        _ = ∑ v : M.NonSink,
              ((policyProdMat M Q₀ k * policyMat M π_k) s v : ℝ) * (x v - y v) := by
            simp only [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

/-- One-step non-expansiveness of `bellmanOp M kind` in the $\ell^\infty$ metric (in particular
yielding `Lemma \ref{Phi-lip-like}`). -/
theorem linfDist_bellmanOp_le (M : ReachMDP S Act) (kind : BellmanKind) (x y : M.NonSink → ℝ) :
    linfDist (bellmanOp M kind x) (bellmanOp M kind y) ≤ linfDist x y := by
  refine linfDist_le_of_forall (linfDist_nonneg x y) fun s ↦ ?_
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := bellmanOp_sub_le_exists_action M kind y x s
    have hle : bellmanOp M kind y s - bellmanOp M kind x s ≤ linfDist x y := by
      calc
        bellmanOp M kind y s - bellmanOp M kind x s
          ≤ ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (y s' - x s') := ha
        _ ≤ ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * linfDist x y := by
            refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
            · exact (le_abs_self _).trans ((abs_sub_comm (y s') (x s')).le.trans
                (abs_sub_le_linfDist x y s'))
            · exact Rat.cast_nonneg.mpr (M.prob_nonneg s.1 a s'.1)
        _ = (∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ)) * linfDist x y := by
            rw [← Finset.sum_mul]
        _ ≤ 1 * linfDist x y := by
            refine mul_le_mul_of_nonneg_right ?_ (linfDist_nonneg x y)
            have hq := Rat.cast_mono (K := ℝ) (M.sum_nonSink_prob_le_one s.1 a)
            simpa only [Rat.cast_sum, Rat.cast_one] using hq
        _ = linfDist x y := one_mul _
    linarith
  · obtain ⟨a, ha⟩ := bellmanOp_sub_le_exists_action M kind x y s
    calc
      bellmanOp M kind x s - bellmanOp M kind y s
        ≤ ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (x s' - y s') := ha
      _ ≤ ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * linfDist x y := by
          refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
          · exact (le_abs_self _).trans (abs_sub_le_linfDist x y s')
          · exact Rat.cast_nonneg.mpr (M.prob_nonneg s.1 a s'.1)
      _ = (∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ)) * linfDist x y := by
          rw [← Finset.sum_mul]
      _ ≤ 1 * linfDist x y := by
          refine mul_le_mul_of_nonneg_right ?_ (linfDist_nonneg x y)
          have hq := Rat.cast_mono (K := ℝ) (M.sum_nonSink_prob_le_one s.1 a)
          simpa only [Rat.cast_sum, Rat.cast_one] using hq
      _ = linfDist x y := one_mul _

/-- Non-expansiveness of arbitrary iterates `Φ^[k]` in the $\ell^\infty$ metric. -/
lemma linfDist_iterate_bellmanOp_nonexpansive (M : ReachMDP S Act) (kind : BellmanKind) (k : ℕ)
    (x y : M.NonSink → ℝ) :
    linfDist (((bellmanOp M kind)^[k]) x) (((bellmanOp M kind)^[k]) y) ≤ linfDist x y := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (linfDist_bellmanOp_le M kind _ _).trans ih

/-- `d`-step $\ell^\infty$ contraction of `bellmanOp M kind` for MDPs without end components,
where `d = Fintype.card M.NonSink`. -/
theorem linfDist_iterate_bellmanOp_le (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (x y : M.NonSink → ℝ) :
    linfDist (((bellmanOp M kind)^[Fintype.card M.NonSink]) x)
        (((bellmanOp M kind)^[Fintype.card M.NonSink]) y) ≤
      (1 - (minPosProb M : ℝ) ^ Fintype.card M.NonSink) * linfDist x y := by
  set d := Fintype.card M.NonSink
  have hB_pos : (0 : ℝ) < (minPosProb M : ℝ) := Rat.cast_pos.mpr (minPosProb_pos M)
  have hB_le1 : (minPosProb M : ℝ) ≤ 1 := by
    simpa only [Rat.cast_one] using Rat.cast_mono (K := ℝ) (minPosProb_le_one M)
  have hc_nonneg : 0 ≤ 1 - (minPosProb M : ℝ) ^ d := by
    linarith [pow_le_one₀ hB_pos.le hB_le1 (n := d)]
  have hcoord : ∀ u v : M.NonSink → ℝ, ∀ s : M.NonSink,
      ((bellmanOp M kind)^[d]) u s - ((bellmanOp M kind)^[d]) v s ≤
        (1 - (minPosProb M : ℝ) ^ d) * linfDist u v := by
    intro u v s
    obtain ⟨Q, hQ, hle⟩ := iterate_bellmanOp_sub_le_policyProdMat M kind d u v s
    have hrow : ∑ s' : M.NonSink, (policyProdMat M Q d s s' : ℝ) ≤
        1 - (minPosProb M : ℝ) ^ d := by
      have hq := Rat.cast_mono (K := ℝ) (noEndComponents_policyProdMat_rowSum_le M hnec hQ s)
      simpa only [Rat.cast_sum, Rat.cast_sub, Rat.cast_one, Rat.cast_pow] using hq
    calc
      ((bellmanOp M kind)^[d]) u s - ((bellmanOp M kind)^[d]) v s
        ≤ ∑ s' : M.NonSink, (policyProdMat M Q d s s' : ℝ) * (u s' - v s') := hle
      _ ≤ ∑ s' : M.NonSink, (policyProdMat M Q d s s' : ℝ) * linfDist u v := by
          refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
          · exact (le_abs_self _).trans (abs_sub_le_linfDist u v s')
          · exact Rat.cast_nonneg.mpr (policyProdMat_nonneg M hQ d s s')
      _ = (∑ s' : M.NonSink, (policyProdMat M Q d s s' : ℝ)) * linfDist u v := by
          rw [← Finset.sum_mul]
      _ ≤ (1 - (minPosProb M : ℝ) ^ d) * linfDist u v :=
          mul_le_mul_of_nonneg_right hrow (linfDist_nonneg u v)
  refine linfDist_le_of_forall (mul_nonneg hc_nonneg (linfDist_nonneg x y)) fun s ↦ ?_
  rw [abs_le]
  refine ⟨?_, hcoord x y s⟩
  have hswap := hcoord y x s
  rw [linfDist_comm] at hswap
  linarith

private lemma contractingWith_iterate_bellmanOp (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) :
    ∃ K : NNReal, ContractingWith K ((bellmanOp M kind)^[Fintype.card M.NonSink]) := by
  set d := Fintype.card M.NonSink
  by_cases hd : d = 0
  · have hemp : IsEmpty M.NonSink := Fintype.card_eq_zero_iff.mp hd
    refine ⟨0, zero_lt_one, fun x y ↦ ?_⟩
    have hxy : x = y := funext fun s ↦ hemp.elim s
    simp [hxy]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hB_pos : (0 : ℝ) < (minPosProb M : ℝ) := Rat.cast_pos.mpr (minPosProb_pos M)
    have hB_le1 : (minPosProb M : ℝ) ≤ 1 := by
      simpa only [Rat.cast_one] using Rat.cast_mono (K := ℝ) (minPosProb_le_one M)
    have hc_nonneg : 0 ≤ 1 - (minPosProb M : ℝ) ^ d := by
      linarith [pow_le_one₀ hB_pos.le hB_le1 (n := d)]
    have hc_lt1 : 1 - (minPosProb M : ℝ) ^ d < 1 := by
      linarith [pow_pos hB_pos d]
    let K : NNReal := ⟨1 - (minPosProb M : ℝ) ^ d, hc_nonneg⟩
    refine ⟨K, hc_lt1, fun x y ↦ ?_⟩
    rw [edist_dist, edist_dist]
    have hdist : dist (((bellmanOp M kind)^[d]) x) (((bellmanOp M kind)^[d]) y) ≤
        (K : ℝ) * dist x y := by
      rw [← linfDist_eq_dist, ← linfDist_eq_dist]
      exact linfDist_iterate_bellmanOp_le M hnec kind x y
    exact ENNReal.ofReal_le_ofReal hdist |>.trans_eq
      (ENNReal.ofReal_mul (NNReal.coe_nonneg K)) |>.trans
      (by simp [ENNReal.ofReal_coe_nnreal])

/-- The unique fixed point `μΦ` of `bellmanOp M kind` in `[0, 1]^{S_d}` for an MDP without end
components. -/
noncomputable def uniqueFixedPoint (M : ReachMDP S Act) (kind : BellmanKind) :
    M.NonSink → ℝ :=
  @dite _ (∃ K : NNReal, ContractingWith K ((bellmanOp M kind)^[Fintype.card M.NonSink]))
    (Classical.propDecidable _)
    (fun h ↦ h.choose_spec.fixedPoint ((bellmanOp M kind)^[Fintype.card M.NonSink]))
    (fun _ ↦ 0)

/-- Definitional unfolding of `uniqueFixedPoint`. -/
lemma uniqueFixedPoint_def (M : ReachMDP S Act) (kind : BellmanKind) :
    uniqueFixedPoint M kind =
      @dite _ (∃ K : NNReal, ContractingWith K ((bellmanOp M kind)^[Fintype.card M.NonSink]))
        (Classical.propDecidable _)
        (fun h ↦ h.choose_spec.fixedPoint ((bellmanOp M kind)^[Fintype.card M.NonSink]))
        (fun _ ↦ 0) := (rfl)

/-- `uniqueFixedPoint M kind` is a fixed point of `bellmanOp M kind`. -/
theorem bellmanOp_uniqueFixedPoint (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) :
    bellmanOp M kind (uniqueFixedPoint M kind) = uniqueFixedPoint M kind := by
  classical
  have hex := contractingWith_iterate_bellmanOp M hnec kind
  have hdef : uniqueFixedPoint M kind =
      hex.choose_spec.fixedPoint ((bellmanOp M kind)^[Fintype.card M.NonSink]) := by
    unfold uniqueFixedPoint
    split_ifs
    rfl
  rw [hdef]
  have hx₀ : ((bellmanOp M kind)^[Fintype.card M.NonSink])
      (hex.choose_spec.fixedPoint ((bellmanOp M kind)^[Fintype.card M.NonSink])) =
    hex.choose_spec.fixedPoint ((bellmanOp M kind)^[Fintype.card M.NonSink]) :=
    hex.choose_spec.fixedPoint_isFixedPt
  have hfx₀ : ((bellmanOp M kind)^[Fintype.card M.NonSink])
      (bellmanOp M kind
        (hex.choose_spec.fixedPoint ((bellmanOp M kind)^[Fintype.card M.NonSink]))) =
    bellmanOp M kind
      (hex.choose_spec.fixedPoint ((bellmanOp M kind)^[Fintype.card M.NonSink])) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hx₀]
  exact hex.choose_spec.fixedPoint_unique hfx₀

/-- Every iterate `Φ^[n]` preserves `uniqueFixedPoint M kind`. -/
lemma iterate_bellmanOp_uniqueFixedPoint (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (n : ℕ) :
    ((bellmanOp M kind)^[n]) (uniqueFixedPoint M kind) = uniqueFixedPoint M kind :=
  Function.IsFixedPt.iterate (bellmanOp_uniqueFixedPoint M hnec kind) n

/-- Any fixed point of `bellmanOp M kind` coincides with `uniqueFixedPoint M kind`. -/
theorem eq_uniqueFixedPoint_of_bellmanOp_eq (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) {x : M.NonSink → ℝ} (hx : bellmanOp M kind x = x) :
    x = uniqueFixedPoint M kind := by
  classical
  have hex := contractingWith_iterate_bellmanOp M hnec kind
  have hdef : uniqueFixedPoint M kind =
      hex.choose_spec.fixedPoint ((bellmanOp M kind)^[Fintype.card M.NonSink]) := by
    unfold uniqueFixedPoint
    split_ifs
    rfl
  rw [hdef]
  exact hex.choose_spec.fixedPoint_unique (Function.IsFixedPt.iterate hx _)

/-- `Lemma \ref{Phi-lip-like}`: distance to `uniqueFixedPoint M kind` never increases under one
application of `bellmanOp M kind`. -/
theorem linfDist_bellmanOp_uniqueFixedPoint_le (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (x : M.NonSink → ℝ) :
    linfDist (bellmanOp M kind x) (uniqueFixedPoint M kind) ≤
      linfDist x (uniqueFixedPoint M kind) := by
  conv_lhs => rw [← bellmanOp_uniqueFixedPoint M hnec kind]
  exact linfDist_bellmanOp_le M kind x (uniqueFixedPoint M kind)

/-- Distance to `uniqueFixedPoint M kind` is antitone along the value iteration trajectory. -/
lemma antitone_linfDist_iterate_bellmanOp_uniqueFixedPoint (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) (kind : BellmanKind) (x : M.NonSink → ℝ) :
    Antitone (fun n ↦ linfDist (((bellmanOp M kind)^[n]) x) (uniqueFixedPoint M kind)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  exact linfDist_bellmanOp_uniqueFixedPoint_le M hnec kind _

/-- Geometric decay bound `linfDist (Φ^[n] x) x* ≤ (1 - B^d)^(n / d) * linfDist x x*`. -/
theorem linfDist_iterate_bellmanOp_uniqueFixedPoint_le (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) (kind : BellmanKind) (x : M.NonSink → ℝ) (n : ℕ) :
    linfDist (((bellmanOp M kind)^[n]) x) (uniqueFixedPoint M kind) ≤
      (1 - (minPosProb M : ℝ) ^ Fintype.card M.NonSink) ^ (n / Fintype.card M.NonSink) *
        linfDist x (uniqueFixedPoint M kind) := by
  set d := Fintype.card M.NonSink
  set c : ℝ := 1 - (minPosProb M : ℝ) ^ d
  have hB_pos : (0 : ℝ) < (minPosProb M : ℝ) := Rat.cast_pos.mpr (minPosProb_pos M)
  have hB_le1 : (minPosProb M : ℝ) ≤ 1 := by
    simpa only [Rat.cast_one] using Rat.cast_mono (K := ℝ) (minPosProb_le_one M)
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]
    linarith [pow_le_one₀ hB_pos.le hB_le1 (n := d)]
  have hblock : ∀ q : ℕ, ∀ u : M.NonSink → ℝ,
      linfDist (((bellmanOp M kind)^[d * q]) u) (uniqueFixedPoint M kind) ≤
        c ^ q * linfDist u (uniqueFixedPoint M kind) := by
    intro q
    induction q with
    | zero =>
      intro u
      simp
    | succ q ih =>
      intro u
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      calc
        linfDist (((bellmanOp M kind)^[d]) (((bellmanOp M kind)^[d * q]) u))
            (uniqueFixedPoint M kind)
          = linfDist (((bellmanOp M kind)^[d]) (((bellmanOp M kind)^[d * q]) u))
              (((bellmanOp M kind)^[d]) (uniqueFixedPoint M kind)) := by
            rw [iterate_bellmanOp_uniqueFixedPoint M hnec kind d]
        _ ≤ c * linfDist (((bellmanOp M kind)^[d * q]) u) (uniqueFixedPoint M kind) :=
            linfDist_iterate_bellmanOp_le M hnec kind _ _
        _ ≤ c * (c ^ q * linfDist u (uniqueFixedPoint M kind)) :=
            mul_le_mul_of_nonneg_left (ih u) hc_nonneg
        _ = c ^ (q + 1) * linfDist u (uniqueFixedPoint M kind) := by
            rw [pow_succ', mul_assoc]
  have hsplit : n % d + d * (n / d) = n := Nat.mod_add_div n d
  conv_lhs => rw [← hsplit, Function.iterate_add_apply]
  calc
    linfDist (((bellmanOp M kind)^[n % d]) (((bellmanOp M kind)^[d * (n / d)]) x))
        (uniqueFixedPoint M kind)
      = linfDist (((bellmanOp M kind)^[n % d]) (((bellmanOp M kind)^[d * (n / d)]) x))
          (((bellmanOp M kind)^[n % d]) (uniqueFixedPoint M kind)) := by
        rw [iterate_bellmanOp_uniqueFixedPoint M hnec kind (n % d)]
    _ ≤ linfDist (((bellmanOp M kind)^[d * (n / d)]) x) (uniqueFixedPoint M kind) :=
        linfDist_iterate_bellmanOp_nonexpansive M kind (n % d) _ _
    _ ≤ c ^ (n / d) * linfDist x (uniqueFixedPoint M kind) := hblock (n / d) x

/-- `Proposition \ref{all-converge}`: value iteration `Φ^[n] x` converges to
`uniqueFixedPoint M kind` from any initial vector `x`. -/
theorem tendsto_iterate_bellmanOp (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (x : M.NonSink → ℝ) :
    Tendsto (fun n ↦ ((bellmanOp M kind)^[n]) x) atTop (nhds (uniqueFixedPoint M kind)) := by
  set d := Fintype.card M.NonSink
  by_cases hd : d = 0
  · have hemp : IsEmpty M.NonSink := Fintype.card_eq_zero_iff.mp hd
    have hconst : (fun n ↦ ((bellmanOp M kind)^[n]) x) = fun _ ↦ uniqueFixedPoint M kind := by
      funext n
      funext s
      exact hemp.elim s
    rw [hconst]
    exact tendsto_const_nhds
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    set c : ℝ := 1 - (minPosProb M : ℝ) ^ d
    have hB_pos : (0 : ℝ) < (minPosProb M : ℝ) := Rat.cast_pos.mpr (minPosProb_pos M)
    have hB_le1 : (minPosProb M : ℝ) ≤ 1 := by
      simpa only [Rat.cast_one] using Rat.cast_mono (K := ℝ) (minPosProb_le_one M)
    have hc_nonneg : 0 ≤ c := by
      dsimp only [c]
      linarith [pow_le_one₀ hB_pos.le hB_le1 (n := d)]
    have hc_lt1 : c < 1 := by
      dsimp only [c]
      linarith [pow_pos hB_pos d]
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ c ^ (n / d) * linfDist x (uniqueFixedPoint M kind))
      (fun _ ↦ dist_nonneg)
      (fun n ↦ (linfDist_eq_dist _ _).symm.trans_le
        (linfDist_iterate_bellmanOp_uniqueFixedPoint_le M hnec kind x n)) ?_
    have hdiv : Tendsto (fun n : ℕ ↦ n / d) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨d * b, fun n hn ↦ (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith [mul_comm d b])⟩
    have hpow : Tendsto (fun n : ℕ ↦ c ^ (n / d)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt1).comp hdiv
    simpa only [zero_mul] using hpow.mul_const (linfDist x (uniqueFixedPoint M kind))

/-- Monotonicity of value iteration starting from `0`. -/
theorem monotone_iterate_bellmanOp_zero (M : ReachMDP S Act) (kind : BellmanKind) :
    Monotone (fun n ↦ ((bellmanOp M kind)^[n]) (0 : M.NonSink → ℝ)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero =>
    have h0 : (0 : M.NonSink → ℝ) ∈ unitCube M.NonSink := by
      rw [mem_unitCube_iff]
      intro _
      exact ⟨le_rfl, zero_le_one⟩
    have h1 := bellmanOp_mapsTo_unitCube M kind h0
    rw [mem_unitCube_iff] at h1
    intro s
    exact (h1 s).1
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact bellmanOp_mono M kind ih

/-- Convergence of value iteration starting from `0` to `uniqueFixedPoint M kind`. -/
theorem tendsto_iterate_bellmanOp_zero (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) :
    Tendsto (fun n ↦ ((bellmanOp M kind)^[n]) (0 : M.NonSink → ℝ)) atTop
      (nhds (uniqueFixedPoint M kind)) :=
  tendsto_iterate_bellmanOp M hnec kind 0

/-- `uniqueFixedPoint M kind` lies in the unit hypercube `[0, 1]^{S_d}`. -/
theorem uniqueFixedPoint_mem_unitCube (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) :
    uniqueFixedPoint M kind ∈ unitCube M.NonSink := by
  rw [mem_unitCube_iff]
  intro s
  have hmem : ∀ n : ℕ, ((bellmanOp M kind)^[n]) (0 : M.NonSink → ℝ) ∈ unitCube M.NonSink := by
    have h0 : (0 : M.NonSink → ℝ) ∈ unitCube M.NonSink := by
      rw [mem_unitCube_iff]
      intro _
      exact ⟨le_rfl, zero_le_one⟩
    intro n
    exact (bellmanOp_mapsTo_unitCube M kind).iterate n h0
  have ht := (continuous_apply s).tendsto _ |>.comp (tendsto_iterate_bellmanOp_zero M hnec kind)
  exact isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun n ↦ by
    have hn := hmem n
    rw [mem_unitCube_iff] at hn
    exact hn s)

/-- Analytical Haddad--Monmege logarithmic step bound: for `1 ≤ d`, `minPosProb M < 1`, and
`0 < eps < 1`, there exists `N ≤ d * (Nat.ceil (Real.log eps / Real.log (1 - B^d)) + 1)` such that
`linfDist (Φ^[N] x) x* < eps` for all `x ∈ unitCube M.NonSink`. -/
theorem exists_iterate_linfDist_lt_log_bound (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) (hd : 1 ≤ Fintype.card M.NonSink) (hB_lt1 : minPosProb M < 1)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) :
    ∃ N : ℕ,
      N ≤ Fintype.card M.NonSink *
        (Nat.ceil (Real.log eps / Real.log (1 - (minPosProb M : ℝ) ^ Fintype.card M.NonSink)) + 1) ∧
      ∀ x ∈ unitCube M.NonSink,
        linfDist (((bellmanOp M kind)^[N]) x) (uniqueFixedPoint M kind) < eps := by
  set d := Fintype.card M.NonSink
  set c : ℝ := 1 - (minPosProb M : ℝ) ^ d
  have hB_pos : (0 : ℝ) < (minPosProb M : ℝ) := Rat.cast_pos.mpr (minPosProb_pos M)
  have hB_lt1' : (minPosProb M : ℝ) < 1 := by
    simpa only [Rat.cast_one] using Rat.cast_lt (K := ℝ).mpr hB_lt1
  have hBd_pos : 0 < (minPosProb M : ℝ) ^ d := pow_pos hB_pos d
  have hBd_lt1 : (minPosProb M : ℝ) ^ d < 1 := pow_lt_one₀ hB_pos.le hB_lt1' (by omega)
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  have hlogc_neg : Real.log c < 0 := Real.log_neg hc_pos hc_lt1
  set q : ℕ := Nat.ceil (Real.log eps / Real.log c) + 1
  refine ⟨d * q, le_rfl, fun x hx ↦ ?_⟩
  have hq_gt : Real.log eps / Real.log c < (q : ℝ) := by
    have hceil := Nat.le_ceil (Real.log eps / Real.log c)
    push_cast [q]
    linarith
  have hmul_lt : (q : ℝ) * Real.log c < Real.log eps := by
    have := (div_lt_iff_of_neg hlogc_neg).mp hq_gt
    linarith
  have hpow_lt : c ^ q < eps := by
    rw [← Real.log_pow] at hmul_lt
    exact (Real.log_lt_log_iff (pow_pos hc_pos q) heps0).mp hmul_lt
  have hdist1 : linfDist x (uniqueFixedPoint M kind) ≤ 1 :=
    linfDist_le_one_of_mem_unitCube hx (uniqueFixedPoint_mem_unitCube M hnec kind)
  have hdiv_eq : (d * q) / d = q := Nat.mul_div_right q hd
  calc
    linfDist (((bellmanOp M kind)^[d * q]) x) (uniqueFixedPoint M kind)
      ≤ c ^ ((d * q) / d) * linfDist x (uniqueFixedPoint M kind) :=
        linfDist_iterate_bellmanOp_uniqueFixedPoint_le M hnec kind x (d * q)
    _ = c ^ q * linfDist x (uniqueFixedPoint M kind) := by rw [hdiv_eq]
    _ ≤ c ^ q * 1 := mul_le_mul_of_nonneg_left hdist1 (pow_nonneg hc_pos.le q)
    _ < eps := by simpa only [mul_one] using hpow_lt

/-- Computable rational step bound `N` guaranteeing `linfDist (Φ^[N] x) x* < eps` for all
`x ∈ unitCube M.NonSink` whenever `0 < eps` and `M` has no end components. -/
def convergenceStepBoundRat (M : ReachMDP S Act) (eps : ℚ) : ℕ :=
  let d := Fintype.card M.NonSink
  let r : ℚ := 1 - (minPosProb M) ^ d
  if 0 < r ∧ 0 < eps then
    let delta : ℚ := (1 - r) / r
    d * (Nat.ceil (1 / (eps * delta)) + 1)
  else
    d

/-- Definitional unfolding of `convergenceStepBoundRat`. -/
lemma convergenceStepBoundRat_def (M : ReachMDP S Act) (eps : ℚ) :
    convergenceStepBoundRat M eps =
      let d := Fintype.card M.NonSink
      let r : ℚ := 1 - (minPosProb M) ^ d
      if 0 < r ∧ 0 < eps then
        let delta : ℚ := (1 - r) / r
        d * (Nat.ceil (1 / (eps * delta)) + 1)
      else
        d := (rfl)

/-- Correctness of the computable rational step bound `convergenceStepBoundRat`. -/
theorem linfDist_iterate_convergenceStepBoundRat_lt (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) (kind : BellmanKind) {eps : ℚ} (heps : 0 < eps)
    {x : M.NonSink → ℝ} (hx : x ∈ unitCube M.NonSink) :
    linfDist (((bellmanOp M kind)^[convergenceStepBoundRat M eps]) x)
        (uniqueFixedPoint M kind) < (eps : ℝ) := by
  set d := Fintype.card M.NonSink
  set r : ℚ := 1 - (minPosProb M) ^ d
  have hB_pos : 0 < minPosProb M := minPosProb_pos M
  have hB_le1 : minPosProb M ≤ 1 := minPosProb_le_one M
  have hr_nonneg : 0 ≤ r := by
    dsimp only [r]
    linarith [pow_le_one₀ hB_pos.le hB_le1 (n := d)]
  have hdist1 : linfDist x (uniqueFixedPoint M kind) ≤ 1 :=
    linfDist_le_one_of_mem_unitCube hx (uniqueFixedPoint_mem_unitCube M hnec kind)
  by_cases hd : d = 0
  · have hemp : IsEmpty M.NonSink := Fintype.card_eq_zero_iff.mp hd
    have hzero : linfDist (((bellmanOp M kind)^[convergenceStepBoundRat M eps]) x)
        (uniqueFixedPoint M kind) = 0 := by
      rw [linfDist_eq_zero_iff]
      funext s
      exact hemp.elim s
    rw [hzero]
    exact Rat.cast_pos.mpr heps
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      linarith [pow_pos hB_pos d]
    by_cases hr_pos : 0 < r
    · have hcond : 0 < r ∧ 0 < eps := ⟨hr_pos, heps⟩
      let delta : ℚ := (1 - r) / r
      let q : ℕ := Nat.ceil (1 / (eps * delta)) + 1
      have hbound_eq : convergenceStepBoundRat M eps = d * q := by
        unfold convergenceStepBoundRat
        dsimp only
        split_ifs with h
        · rfl
        · exact absurd hcond h
      have hdelta_pos : 0 < delta := div_pos (sub_pos.mpr hr_lt1) hr_pos
      have hq_gt : 1 / (eps * delta) < (q : ℚ) := by
        have hceil := Nat.le_ceil (1 / (eps * delta))
        push_cast [q]
        linarith
      have hq_delta : 1 / eps < (q : ℚ) * delta := by
        have h1 : 1 < (q : ℚ) * (eps * delta) := (div_lt_iff₀ (mul_pos heps hdelta_pos)).mp hq_gt
        rw [div_lt_iff₀ heps]
        linarith [show (q : ℚ) * (eps * delta) = (q : ℚ) * delta * eps by ring]
      have hbern : 1 + (q : ℚ) * delta ≤ (1 + delta) ^ q :=
        one_add_mul_le_pow (by linarith) q
      have h1_add : 1 + delta = 1 / r := by
        dsimp only [delta]
        field_simp [ne_of_gt hr_pos]
        ring
      have hr_pow_lt : r ^ q < eps := by
        have h1 : 1 / eps < (1 / r) ^ q := by
          rw [← h1_add]
          linarith
        rw [one_div_pow] at h1
        have h2 : r ^ q < eps := by
          have hpos_rq : 0 < r ^ q := pow_pos hr_pos q
          have h3 := (div_lt_div_iff₀ heps hpos_rq).mp h1
          simpa only [one_mul] using h3
        exact h2
      have hdiv_eq : (d * q) / d = q := Nat.mul_div_right q hd_pos
      rw [hbound_eq]
      calc
        linfDist (((bellmanOp M kind)^[d * q]) x) (uniqueFixedPoint M kind)
          ≤ (r : ℝ) ^ ((d * q) / d) * linfDist x (uniqueFixedPoint M kind) := by
            have hc_eq : 1 - (minPosProb M : ℝ) ^ d = (r : ℝ) := by
              simp [r]
            rw [← hc_eq]
            exact linfDist_iterate_bellmanOp_uniqueFixedPoint_le M hnec kind x (d * q)
        _ = (r : ℝ) ^ q * linfDist x (uniqueFixedPoint M kind) := by rw [hdiv_eq]
        _ ≤ (r : ℝ) ^ q * 1 := mul_le_mul_of_nonneg_left hdist1
            (pow_nonneg (Rat.cast_nonneg.mpr hr_nonneg) q)
        _ < (eps : ℝ) := by
            rw [mul_one, ← Rat.cast_pow]
            exact Rat.cast_lt.mpr hr_pow_lt
    · have hr_eq0 : r = 0 := le_antisymm (not_lt.mp hr_pos) hr_nonneg
      have hbound_eq : convergenceStepBoundRat M eps = d := by
        unfold convergenceStepBoundRat
        dsimp only
        split_ifs with h
        · exact absurd h.1 hr_pos
        · rfl
      rw [hbound_eq]
      have hc_eq0 : 1 - (minPosProb M : ℝ) ^ d = 0 := by
        have hq0 : (r : ℝ) = 0 := by exact_mod_cast hr_eq0
        simpa [r] using hq0
      have hzero : linfDist (((bellmanOp M kind)^[d]) x) (uniqueFixedPoint M kind) ≤ 0 := by
        calc
          linfDist (((bellmanOp M kind)^[d]) x) (uniqueFixedPoint M kind)
            = linfDist (((bellmanOp M kind)^[d]) x)
                (((bellmanOp M kind)^[d]) (uniqueFixedPoint M kind)) := by
              rw [iterate_bellmanOp_uniqueFixedPoint M hnec kind d]
          _ ≤ (1 - (minPosProb M : ℝ) ^ d) * linfDist x (uniqueFixedPoint M kind) :=
              linfDist_iterate_bellmanOp_le M hnec kind x (uniqueFixedPoint M kind)
          _ = 0 := by rw [hc_eq0, zero_mul]
      exact lt_of_le_of_lt hzero (Rat.cast_pos.mpr heps)

/-- `Proposition \ref{t-not-fp}`: for any `s, t ∈ unitCube M.NonSink` with
`t ≠ uniqueFixedPoint M kind`, there exists an effectively computable bound `N` such that
`Φ^[n] s = t` can only hold for `n < N`. -/
theorem exists_bound_of_iterate_eq_target (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) {s t : M.NonSink → ℝ} (hs : s ∈ unitCube M.NonSink)
    (ht : t ≠ uniqueFixedPoint M kind) :
    ∃ N : ℕ, (∃ n : ℕ, ((bellmanOp M kind)^[n]) s = t) ↔
      (∃ n < N, ((bellmanOp M kind)^[n]) s = t) := by
  have hdelta_pos : 0 < linfDist t (uniqueFixedPoint M kind) :=
    lt_of_le_of_ne (linfDist_nonneg _ _) (Ne.symm (mt (linfDist_eq_zero_iff _ _).mp ht))
  obtain ⟨eps, heps_pos, heps_lt⟩ := exists_rat_btwn hdelta_pos
  refine ⟨convergenceStepBoundRat M eps, ?_⟩
  refine ⟨?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rintro ⟨n, hn⟩
  by_cases hlt : n < convergenceStepBoundRat M eps
  · exact ⟨n, hlt, hn⟩
  · exfalso
    have hge : convergenceStepBoundRat M eps ≤ n := not_lt.mp hlt
    have hdist_lt :
        linfDist (((bellmanOp M kind)^[n]) s) (uniqueFixedPoint M kind) <
          linfDist t (uniqueFixedPoint M kind) :=
      (antitone_linfDist_iterate_bellmanOp_uniqueFixedPoint M hnec kind s hge).trans_lt
        ((linfDist_iterate_convergenceStepBoundRat_lt M hnec kind
          (Rat.cast_pos.mp heps_pos) hs).trans heps_lt)
    rw [hn] at hdist_lt
    exact lt_irrefl _ hdist_lt

end EscapeBound

end Papers.arxiv_2502_19923
