module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Lazar, "A lattice point counting
   approach for the study of the number of self-avoiding walks on $\mathbb{Z}^{d}$",
   arXiv:2504.13093v2, https://arxiv.org/abs/2504.13093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.SelfAvoidingWalk
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Point Counting and Shell Domains for Self-Avoiding Walks

Formalization under standard Lean axioms of Sections 1.2, 2.1, and 2.2 of Youssef Lazar's
preprint `arXiv:2504.13093v2` (*"A lattice point counting approach for the study of the number of
self-avoiding walks on $\mathbb{Z}^{d}$"*), generalized across arbitrary dimension $d$ and
walk length $n$.

## Main declarations

- `EuclideanLatticeConfig`, `IntegerLatticeConfig`, `latticeEmbed`, `latticeEmbed_apply`,
  `latticeEmbed_injective`, `norm_sq_latticeEmbed`, `walkVertexFromSteps`,
  `walkVertexFromSteps_zero`, `walkVertexFromSteps_succ`, `walkVertexFromSteps_sub`,
  `walkVertexFromSteps_stepVector`: Euclidean and integer step-configuration spaces, canonical
  lattice embedding $\mathbb{Z}^{dn} \hookrightarrow \mathbb{R}^{dn}$, and cumulative walk
  vertex maps.
- `sawUniformPMF`, `sawUniformPMF_apply`, `sawUniformProb`, `sawUniformProb_eq_sum`,
  `sawUniformProb_univ`, `latticeCountProb`, `latticeCountProb_eq_sum`, `latticeCountProb_univ`,
  `latticeCountProb_domainE`: discrete uniform probability measure and counting probability on
  `Combinatorics.SelfAvoidingWalk d n` and finite integer lattice subsets.
- `intVertexAt`, `intVertexAt_zero`, `intVertexAt_succ`,
  `sawCount_eq_tsum_vertex_indicators`, `sawCount_eq_sum_bounded_vertex_indicators`,
  `sawCount_eq_tsum_step_indicators`, `sawCount_eq_sum_bounded_step_indicators`: arithmetic
  indicator-product identities for $c_d(n)$ in both vertex-position and step-increment
  coordinates.
- `pairStepQuadForm`, `pairStepQuadForm_nonneg`, `pairStepQuadForm_neg`,
  `continuous_pairStepQuadForm`, `pairStepQuadForm_eq_zero_iff`, `unitHypercube`,
  `mem_unitHypercube_iff`, `shellDomainE`, `mem_shellDomainE_iff`, `domainE`, `mem_domainE_iff`,
  `isClosed_unitHypercube`, `isClosed_domainE`, `domainE_subset_closedBall`, `isCompact_domainE`,
  `neg_mem_domainE_iff`, `not_convex_domainE`, `sawEquivDomainELattice`,
  `sawEquivDomainELattice_apply`, `sawEquivDomainELattice_symm_apply`,
  `sawCount_eq_tsum_domainE`, `volume_domainE_eq_zero`: degenerate pair quadratic forms $Q_{jk}$,
  shell domains $\mathcal{E}_{jk}$, total intersection domain $\mathcal{E}_n$, topological
  compactness and central symmetry, failure of convexity, bijection between $n$-step
  self-avoiding walks and $\mathcal{E}_n \cap \mathbb{Z}^{dn}$, and vanishing Lebesgue measure.

## Source correspondence

- **Section 1.2 (Set-up and uniform distribution)**: `sawUniformPMF`, `sawUniformProb`,
  `sawUniformProb_eq_sum`, `sawUniformProb_univ`, `latticeCountProb`, `latticeCountProb_eq_sum`.
- **Section 2.1 (Arithmetical interpretation, `\ref{defcn}` and `\ref{defcnx}`)**:
  `intVertexAt`, `sawCount_eq_tsum_vertex_indicators`,
  `sawCount_eq_sum_bounded_vertex_indicators`, `sawCount_eq_tsum_step_indicators`,
  `sawCount_eq_sum_bounded_step_indicators`.
- **Section 2.2 (Shell domains $\mathcal{E}_{jk}$ and $\mathcal{E}_n$)**: `pairStepQuadForm`,
  `pairStepQuadForm_eq_zero_iff`, `unitHypercube`, `shellDomainE`, `domainE`,
  `isClosed_domainE`, `domainE_subset_closedBall`, `isCompact_domainE`,
  `neg_mem_domainE_iff`, `not_convex_domainE`, `sawEquivDomainELattice`,
  `sawCount_eq_tsum_domainE`, `volume_domainE_eq_zero`.

## Formalization Notes

- In Section 2.2 of `arXiv:2504.13093v2`, the prose states that $\mathcal{E}_n$ is a convex
  body whose volume asymptotically approximates $c_n$. On the canonical domain `domainE d n`,
  `not_convex_domainE` proves that `domainE d n` is not convex whenever $d \ge 1$ and $n \ge 2$
  (by central symmetry `neg_mem_domainE_iff`, both $x$ and $-x$ belong to `domainE d n`, whereas
  their midpoint $0$ fails $1 \le Q_{01}(0)$), and `volume_domainE_eq_zero` proves that
  `MeasureTheory.volume (domainE d n) = 0` whenever $d \ge 1$ and $n \ge 1$ (because
  $1 \le Q_{01}(x) \le 1$ restricts the first step vector to the unit sphere in $\mathbb{R}^d$,
  which has Lebesgue measure zero).
- In Section 2.2 of `arXiv:2504.13093v2`, the display
  $\mathcal{E}_{jk} = \{1 \le Q_{jk} \le k - j\}$ omits the square on $k - j$ present in the
  preceding inequality $1 \le Q_{jk}(x) \le (k - j)^2$; `shellDomainE` uses $(k - j)^2$.
-/

@[expose] public section

namespace Papers.arxiv_2504_13093

open scoped ENNReal

/-! ### Canonical Euclidean and integer lattice carriers -/

/-- Real Euclidean configuration space $\mathbb{R}^{dn}$ of $n$-step displacements in
$\mathbb{R}^d$. -/
abbrev EuclideanLatticeConfig (d n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d × Fin n)

/-- Integer lattice configuration space $\mathbb{Z}^{dn}$ of $n$-step integer vectors in
$\mathbb{Z}^d$. -/
abbrev IntegerLatticeConfig (d n : ℕ) : Type :=
  Fin d × Fin n → ℤ

/-- Canonical additive embedding $\mathbb{Z}^{dn} \hookrightarrow \mathbb{R}^{dn}$ sending an
integer step configuration to the corresponding vector in Euclidean space. -/
def latticeEmbed (d n : ℕ) : IntegerLatticeConfig d n →+ EuclideanLatticeConfig d n where
  toFun x := (WithLp.equiv 2 (Fin d × Fin n → ℝ)).symm (fun p ↦ (x p : ℝ))
  map_zero' := by ext p; simp
  map_add' x y := by ext p; simp

/-- Coordinate evaluation of `latticeEmbed d n x` at `p : Fin d × Fin n`. -/
@[simp, grind =]
theorem latticeEmbed_apply (d n : ℕ) (x : IntegerLatticeConfig d n) (p : Fin d × Fin n) :
    latticeEmbed d n x p = (x p : ℝ) :=
  rfl

/-- The canonical lattice embedding `latticeEmbed d n` is injective. -/
theorem latticeEmbed_injective (d n : ℕ) : Function.Injective (latticeEmbed d n) := by
  intro x y h
  ext p
  have hp := congrArg (fun z : EuclideanLatticeConfig d n ↦ z p) h
  simp only [latticeEmbed_apply, Int.cast_inj] at hp
  exact hp

/-- Squared Euclidean norm of `latticeEmbed d n x` as the sum of squared integer coordinates. -/
theorem norm_sq_latticeEmbed (d n : ℕ) (x : IntegerLatticeConfig d n) :
    ‖latticeEmbed d n x‖ ^ 2 = ∑ p : Fin d × Fin n, (x p : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [latticeEmbed_apply]

/-- Cumulative walk vertex position at step `k : Fin (n + 1)` and coordinate `a : Fin d`
obtained by summing step displacements `x (a, i)` for `i < k`. -/
def walkVertexFromSteps {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (x : Fin d × Fin n → R) (k : Fin (n + 1)) (a : Fin d) : R :=
  ∑ i : Fin n, if (i : ℕ) < k then x (a, i) else 0

/-- At step `0`, `walkVertexFromSteps` vanishes in every coordinate. -/
@[simp, grind =]
theorem walkVertexFromSteps_zero {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (x : Fin d × Fin n → R) (a : Fin d) :
    walkVertexFromSteps x 0 a = 0 := by
  simp [walkVertexFromSteps]

/-- Recursive step relation `walkVertexFromSteps x m.succ a = walkVertexFromSteps x m.castSucc a +
x (a, m)`. -/
@[simp, grind =]
theorem walkVertexFromSteps_succ {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (x : Fin d × Fin n → R) (m : Fin n) (a : Fin d) :
    walkVertexFromSteps x m.succ a = walkVertexFromSteps x m.castSucc a + x (a, m) := by
  simp only [walkVertexFromSteps, Fin.val_succ, Fin.val_castSucc]
  have hterm : ∀ i : Fin n,
      (if (i : ℕ) < (m : ℕ) + 1 then x (a, i) else 0) =
        (if (i : ℕ) < (m : ℕ) then x (a, i) else 0) + (if i = m then x (a, i) else 0) := by
    intro i
    by_cases him : i = m
    · subst him; simp
    · have hne : (i : ℕ) ≠ (m : ℕ) := fun h ↦ him (Fin.ext h)
      split_ifs <;> simp <;> omega
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]

/-- For `j ≤ k`, the displacement `walkVertexFromSteps x k a - walkVertexFromSteps x j a` equals
the sum of `x (a, i)` over `j ≤ i < k`. -/
theorem walkVertexFromSteps_sub {d n : ℕ} {R : Type*} [AddCommGroup R]
    (x : Fin d × Fin n → R) {j k : Fin (n + 1)} (hjk : j ≤ k) (a : Fin d) :
    walkVertexFromSteps x k a - walkVertexFromSteps x j a =
      ∑ i : Fin n, if (j : ℕ) ≤ i ∧ (i : ℕ) < k then x (a, i) else 0 := by
  rw [walkVertexFromSteps, walkVertexFromSteps, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hjle : (j : ℕ) ≤ (k : ℕ) := hjk
  split_ifs <;> simp <;> omega

/-- Summing the step vectors of a `Combinatorics.SelfAvoidingWalk` recovers its vertex positions. -/
theorem walkVertexFromSteps_stepVector {d n : ℕ} (w : Combinatorics.SelfAvoidingWalk d n)
    (k : Fin (n + 1)) (a : Fin d) :
    walkVertexFromSteps (fun p : Fin d × Fin n ↦ w.stepVector p.2 p.1) k a = w k a :=
  (w.apply_eq_sum_stepVector k a).symm

private lemma walkVertexFromSteps_latticeEmbed (d n : ℕ) (x : IntegerLatticeConfig d n)
    (k : Fin (n + 1)) (a : Fin d) :
    walkVertexFromSteps (WithLp.ofLp (latticeEmbed d n x)) k a =
      ((walkVertexFromSteps x k a : ℤ) : ℝ) := by
  simp only [walkVertexFromSteps, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-! ### Uniform probability distribution and lattice-point counting -/

/-- Discrete uniform probability mass function on `n`-step self-avoiding walks on $\mathbb{Z}^d$
for positive dimension `d`. -/
noncomputable def sawUniformPMF (d n : ℕ) (hd : 0 < d) :
    PMF (Combinatorics.SelfAvoidingWalk d n) :=
  PMF.ofFintype (fun _ ↦ (Combinatorics.sawCount d n : ℝ≥0∞)⁻¹) (by
    have hne_d : NeZero d := ⟨hd.ne'⟩
    have hpos : 0 < Combinatorics.sawCount d n := by
      rw [Combinatorics.sawCount_def]
      exact Fintype.card_pos_iff.mpr (Combinatorics.nonempty_selfAvoidingWalk d n)
    rw [Finset.sum_const, Finset.card_univ, ← Combinatorics.sawCount_def, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)])

/-- Point mass of `sawUniformPMF d n hd` at any walk `w`. -/
@[simp, grind =]
theorem sawUniformPMF_apply (d n : ℕ) (hd : 0 < d) (w : Combinatorics.SelfAvoidingWalk d n) :
    sawUniformPMF d n hd w = (Combinatorics.sawCount d n : ℝ≥0∞)⁻¹ :=
  rfl

/-- Real-valued discrete uniform probability `|A| / c_d(n)` of an event `A` on `n`-step
self-avoiding walks in $\mathbb{Z}^d$. -/
noncomputable def sawUniformProb (d n : ℕ) (A : Set (Combinatorics.SelfAvoidingWalk d n))
    [DecidablePred (· ∈ A)] : ℝ :=
  ((Finset.univ.filter (· ∈ A)).card : ℝ) / (Combinatorics.sawCount d n : ℝ)

/-- Expression of `sawUniformProb d n A` as the normalized sum of the indicator of `A`. -/
theorem sawUniformProb_eq_sum (d n : ℕ) (A : Set (Combinatorics.SelfAvoidingWalk d n))
    [DecidablePred (· ∈ A)] :
    sawUniformProb d n A =
      (1 / (Combinatorics.sawCount d n : ℝ)) *
        ∑ w : Combinatorics.SelfAvoidingWalk d n, A.indicator (fun _ ↦ (1 : ℝ)) w := by
  classical
  rw [sawUniformProb, one_div, mul_comm, ← div_eq_mul_inv]
  congr 1
  simp only [Set.indicator_apply, Finset.sum_boole]

/-- For `0 < d`, the total uniform probability of `Set.univ` equals `1`. -/
theorem sawUniformProb_univ (d n : ℕ) (hd : 0 < d) :
    sawUniformProb d n Set.univ = 1 := by
  have hne_d : NeZero d := ⟨hd.ne'⟩
  have hpos : 0 < Combinatorics.sawCount d n := by
    rw [Combinatorics.sawCount_def]
    exact Fintype.card_pos_iff.mpr (Combinatorics.nonempty_selfAvoidingWalk d n)
  rw [sawUniformProb, Finset.filter_true_of_mem (fun _ _ ↦ Set.mem_univ _), Finset.card_univ,
    ← Combinatorics.sawCount_def]
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

/-- Lattice-point counting probability `|B ∩ E_lat| / |E_lat|` for a finite integer configuration
set `E_lat` and a target subset `B` of Euclidean space. -/
noncomputable def latticeCountProb {ι : Type*}
    (E_lat : Finset (ι → ℤ)) (B : Set (EuclideanSpace ℝ ι)) : ℝ := by
  classical
  exact ((E_lat.filter (fun z ↦
    (WithLp.equiv 2 (ι → ℝ)).symm (fun i ↦ (z i : ℝ)) ∈ B)).card : ℝ) / (E_lat.card : ℝ)

/-- Expression of `latticeCountProb E_lat B` as the normalized sum of the indicator of `B`
over `E_lat`. -/
theorem latticeCountProb_eq_sum {ι : Type*}
    (E_lat : Finset (ι → ℤ)) (B : Set (EuclideanSpace ℝ ι)) :
    latticeCountProb E_lat B =
      (1 / (E_lat.card : ℝ)) *
        ∑ z ∈ E_lat, B.indicator (fun _ ↦ (1 : ℝ))
          ((WithLp.equiv 2 (ι → ℝ)).symm (fun i ↦ (z i : ℝ))) := by
  classical
  rw [latticeCountProb, one_div, mul_comm, ← div_eq_mul_inv]
  congr 1
  simp only [Set.indicator_apply, Finset.sum_boole]

/-- For any nonempty finite lattice set `E_lat`, `latticeCountProb E_lat Set.univ = 1`. -/
theorem latticeCountProb_univ {ι : Type*}
    (E_lat : Finset (ι → ℤ)) (hE : E_lat.Nonempty) :
    latticeCountProb E_lat Set.univ = 1 := by
  rw [latticeCountProb_eq_sum]
  simp only [Set.indicator_univ, Finset.sum_const, nsmul_eq_mul, mul_one, one_div]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hE.card_pos.ne')

/-! ### Arithmetic indicator-product formulas -/

/-- Vertex position `w_k(a)` encoded by `w : IntegerLatticeConfig d n`, with `w_0 = 0` and
`w_{m+1}(a) = w (a, m)`. -/
def intVertexAt {d n : ℕ} (w : IntegerLatticeConfig d n) (k : Fin (n + 1)) (a : Fin d) : ℤ :=
  if hk : (k : ℕ) = 0 then 0 else w (a, ⟨k - 1, by omega⟩)

/-- At step `0`, `intVertexAt w 0 a = 0`. -/
@[simp, grind =]
theorem intVertexAt_zero {d n : ℕ} (w : IntegerLatticeConfig d n) (a : Fin d) :
    intVertexAt w 0 a = 0 := by
  simp [intVertexAt]

/-- At successor step `m.succ`, `intVertexAt w m.succ a = w (a, m)`. -/
@[simp, grind =]
theorem intVertexAt_succ {d n : ℕ} (w : IntegerLatticeConfig d n) (m : Fin n) (a : Fin d) :
    intVertexAt w m.succ a = w (a, m) := by
  simp [intVertexAt]

private def vertexPairCondition (d n : ℕ) (w : IntegerLatticeConfig d n) : Prop :=
  ∀ j k : Fin (n + 1), j < k →
    1 ≤ ∑ a : Fin d, (intVertexAt w k a - intVertexAt w j a) ^ 2 ∧
      ∑ a : Fin d, (intVertexAt w k a - intVertexAt w j a) ^ 2 ≤ ((k : ℤ) - j) ^ 2

private noncomputable instance instDecidableVertexPairCondition (d n : ℕ) :
    DecidablePred (vertexPairCondition d n) :=
  Classical.decPred _

private def sawEquivVertexPairBounds (d n : ℕ) :
    Combinatorics.SelfAvoidingWalk d n ≃
      { w : IntegerLatticeConfig d n // vertexPairCondition d n w } where
  toFun s :=
    ⟨fun p ↦ s p.2.succ p.1, fun j k hjk ↦ by
      have hval : ∀ (m : Fin (n + 1)) (a : Fin d),
          intVertexAt (fun p : Fin d × Fin n ↦ s p.2.succ p.1) m a = s m a := fun m a ↦
        Fin.cases (s.apply_zero_coord a).symm (fun r ↦ intVertexAt_succ _ r a) m
      simp_rw [hval]
      exact ⟨s.one_le_sum_sq_sub hjk, s.sum_sq_sub_le hjk⟩⟩
  invFun w :=
    (Combinatorics.selfAvoidingWalkEquivPairBounds d n).symm
      ⟨fun k a ↦ intVertexAt w.1 k a, funext fun a ↦ intVertexAt_zero w.1 a, w.2⟩
  left_inv s := by
    refine DFunLike.ext _ s fun k ↦ funext fun a ↦ ?_
    change ⇑((Combinatorics.selfAvoidingWalkEquivPairBounds d n).symm _) k a = s k a
    rw [Combinatorics.selfAvoidingWalkEquivPairBounds_symm_apply]
    cases k using Fin.cases with
    | zero => exact (s.apply_zero_coord a).symm
    | succ m => exact intVertexAt_succ (fun p : Fin d × Fin n ↦ s p.2.succ p.1) m a
  right_inv w := by
    apply Subtype.ext
    ext ⟨a, m⟩
    change ⇑((Combinatorics.selfAvoidingWalkEquivPairBounds d n).symm _) m.succ a = w.1 (a, m)
    rw [Combinatorics.selfAvoidingWalkEquivPairBounds_symm_apply]
    exact intVertexAt_succ w.1 m a

private lemma mem_vertexBox_of_cond (d n : ℕ) (w : IntegerLatticeConfig d n)
    (hw : vertexPairCondition d n w) :
    w ∈ Fintype.piFinset (fun _ : Fin d × Fin n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
  refine Fintype.mem_piFinset.mpr fun ⟨a, m⟩ ↦ ?_
  let s := (sawEquivVertexPairBounds d n).symm ⟨w, hw⟩
  have hsm : s m.succ a = w (a, m) :=
    congrArg (fun u ↦ u.1 (a, m)) ((sawEquivVertexPairBounds d n).right_inv ⟨w, hw⟩)
  have habs := s.abs_apply_le_nat m.succ a
  rw [hsm] at habs
  exact Finset.mem_Icc.mpr ⟨neg_le_of_abs_le habs, le_of_abs_le habs⟩

private lemma vertexPairProd_eq_ite (d n : ℕ) (w : IntegerLatticeConfig d n) :
    (∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
      if j < k then
        Set.indicator (Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
          (∑ a : Fin d, ((intVertexAt w k a : ℝ) - (intVertexAt w j a : ℝ)) ^ 2)
      else 1) = if vertexPairCondition d n w then (1 : ℝ) else 0 := by
  classical
  have hfactor : ∀ j k : Fin (n + 1), j < k →
      (Set.indicator (Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
        (∑ a : Fin d, ((intVertexAt w k a : ℝ) - (intVertexAt w j a : ℝ)) ^ 2)) =
      if (1 ≤ ∑ a : Fin d, (intVertexAt w k a - intVertexAt w j a) ^ 2 ∧
          ∑ a : Fin d, (intVertexAt w k a - intVertexAt w j a) ^ 2 ≤ ((k : ℤ) - j) ^ 2)
      then (1 : ℝ) else 0 := fun j k _ ↦ by
    have hmem_iff :
        (∑ a : Fin d, ((intVertexAt w k a : ℝ) - (intVertexAt w j a : ℝ)) ^ 2) ∈
          Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2) ↔
        (1 ≤ ∑ a : Fin d, (intVertexAt w k a - intVertexAt w j a) ^ 2 ∧
          ∑ a : Fin d, (intVertexAt w k a - intVertexAt w j a) ^ 2 ≤ ((k : ℤ) - j) ^ 2) := by
      rw [Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
    by_cases hP :
        1 ≤ ∑ a : Fin d, (intVertexAt w k a - intVertexAt w j a) ^ 2 ∧
          ∑ a : Fin d, (intVertexAt w k a - intVertexAt w j a) ^ 2 ≤ ((k : ℤ) - j) ^ 2
    · rw [Set.indicator_of_mem (hmem_iff.mpr hP)]; simp [hP]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hP)]; simp [hP]
  by_cases hw : vertexPairCondition d n w
  · simp only [hw, reduceIte]
    refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun k _ ↦ ?_
    by_cases hjk : j < k
    · simp only [hjk, reduceIte, hfactor j k hjk]; simp [hw j k hjk]
    · simp [hjk]
  · simp only [hw, reduceIte]
    have hw' := hw
    simp only [vertexPairCondition, not_forall, not_and] at hw'
    rcases hw' with ⟨j₀, k₀, hjk₀, hbad⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀)
      (Finset.prod_eq_zero (Finset.mem_univ k₀) ?_)
    simp only [hjk₀, reduceIte, hfactor j₀ k₀ hjk₀]
    have hnot : ¬ (1 ≤ ∑ a : Fin d, (intVertexAt w k₀ a - intVertexAt w j₀ a) ^ 2 ∧
        ∑ a : Fin d, (intVertexAt w k₀ a - intVertexAt w j₀ a) ^ 2 ≤ ((k₀ : ℤ) - j₀) ^ 2) :=
      fun hgood ↦ (hbad hgood.1) hgood.2
    simp [hnot]

/-- Finite box indicator-product formula for `sawCount d n` in vertex coordinates over `[-n, n]`. -/
theorem sawCount_eq_sum_bounded_vertex_indicators (d n : ℕ) :
    (Combinatorics.sawCount d n : ℝ) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin d × Fin n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)),
        ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
          if j < k then
            Set.indicator (Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
              (∑ a : Fin d, ((intVertexAt w k a : ℝ) - (intVertexAt w j a : ℝ)) ^ 2)
          else 1 := by
  classical
  simp_rw [vertexPairProd_eq_ite]
  let box : Finset (IntegerLatticeConfig d n) :=
    Fintype.piFinset (fun _ : Fin d × Fin n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ))
  have hsum : (∑ w ∈ box, if vertexPairCondition d n w then (1 : ℝ) else 0) =
      ((box.filter (vertexPairCondition d n)).card : ℝ) := by
    simp only [Finset.sum_boole]
  rw [hsum, Combinatorics.sawCount_def]
  congr 1
  symm
  refine Finset.card_bij
    (fun w hw ↦ (sawEquivVertexPairBounds d n).symm ⟨w, (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.mk.inj ((sawEquivVertexPairBounds d n).symm.injective h))
    (fun s _ ↦ ⟨(sawEquivVertexPairBounds d n s).1,
      Finset.mem_filter.mpr ⟨mem_vertexBox_of_cond d n _ (sawEquivVertexPairBounds d n s).2,
        (sawEquivVertexPairBounds d n s).2⟩,
      (sawEquivVertexPairBounds d n).symm_apply_apply s⟩)

/-- Infinite series indicator-product formula for `sawCount d n` over $\mathbb{Z}^{dn}$ in
vertex-position coordinates. -/
theorem sawCount_eq_tsum_vertex_indicators (d n : ℕ) :
    (Combinatorics.sawCount d n : ℝ) =
      ∑' w : IntegerLatticeConfig d n,
        ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
          if j < k then
            Set.indicator (Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
              (∑ a : Fin d, ((intVertexAt w k a : ℝ) - (intVertexAt w j a : ℝ)) ^ 2)
          else 1 := by
  rw [sawCount_eq_sum_bounded_vertex_indicators d n, eq_comm]
  refine tsum_eq_sum fun w hw ↦ ?_
  rw [vertexPairProd_eq_ite]
  by_cases hcond : vertexPairCondition d n w
  · exact False.elim (hw (mem_vertexBox_of_cond d n w hcond))
  · simp [hcond]

/-! ### Shell domains $\mathcal{E}_{jk}$ and $\mathcal{E}_n$ -/

/-- Degenerate pair quadratic form $Q_{jk}(x) = \sum_{a=1}^d (w_k(a) - w_j(a))^2$ on
`EuclideanLatticeConfig d n`, where $w_k$ is the cumulative displacement after $k$ steps. -/
def pairStepQuadForm (d n : ℕ) (j k : Fin (n + 1)) (x : EuclideanLatticeConfig d n) : ℝ :=
  ∑ a : Fin d, (walkVertexFromSteps x k a - walkVertexFromSteps x j a) ^ 2

/-- Nonnegativity of `pairStepQuadForm d n j k x`. -/
theorem pairStepQuadForm_nonneg (d n : ℕ) (j k : Fin (n + 1)) (x : EuclideanLatticeConfig d n) :
    0 ≤ pairStepQuadForm d n j k x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Central symmetry `pairStepQuadForm d n j k (-x) = pairStepQuadForm d n j k x`. -/
@[simp]
theorem pairStepQuadForm_neg (d n : ℕ) (j k : Fin (n + 1)) (x : EuclideanLatticeConfig d n) :
    pairStepQuadForm d n j k (-x) = pairStepQuadForm d n j k x := by
  simp only [pairStepQuadForm, walkVertexFromSteps, PiLp.neg_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hneg : ∀ m : Fin (n + 1),
      (∑ i : Fin n, if (i : ℕ) < m then -x (a, i) else 0) =
        -(∑ i : Fin n, if (i : ℕ) < m then x (a, i) else 0) := fun m ↦ by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hneg k, hneg j]
  ring

private lemma continuous_finset_sum_fun {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_walkVertexFromSteps (d n : ℕ) (k : Fin (n + 1)) (a : Fin d) :
    Continuous (fun x : EuclideanLatticeConfig d n ↦ walkVertexFromSteps x k a) := by
  refine continuous_finset_sum_fun Finset.univ _ fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < (k : ℕ)
  · simp only [hi, reduceIte]
    exact PiLp.continuous_apply 2 (fun _ : Fin d × Fin n ↦ ℝ) (a, i)
  · simp only [hi, reduceIte]
    exact continuous_const

/-- Continuity of `pairStepQuadForm d n j k` on `EuclideanLatticeConfig d n`. -/
theorem continuous_pairStepQuadForm (d n : ℕ) (j k : Fin (n + 1)) :
    Continuous (pairStepQuadForm d n j k) :=
  continuous_finset_sum_fun Finset.univ _ fun a _ ↦
    Continuous.pow
      ((continuous_walkVertexFromSteps d n k a).sub (continuous_walkVertexFromSteps d n j a)) 2

/-- Characterization of the isotropic cone `{ x | pairStepQuadForm d n j k x = 0 }` as the
intersection of hyperplanes where `walkVertexFromSteps x k a = walkVertexFromSteps x j a` for
all `a : Fin d`. -/
theorem pairStepQuadForm_eq_zero_iff (d n : ℕ) (j k : Fin (n + 1))
    (x : EuclideanLatticeConfig d n) :
    pairStepQuadForm d n j k x = 0 ↔
      ∀ a : Fin d, walkVertexFromSteps x k a - walkVertexFromSteps x j a = 0 := by
  rw [pairStepQuadForm, Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

/-- Closed unit hypercube $[-1, 1]^{dn}$ in `EuclideanLatticeConfig d n`. -/
def unitHypercube (d n : ℕ) : Set (EuclideanLatticeConfig d n) :=
  { x | ∀ p, x p ∈ Set.Icc (-1 : ℝ) 1 }

/-- Membership characterization for `unitHypercube d n`. -/
@[simp]
theorem mem_unitHypercube_iff (d n : ℕ) (x : EuclideanLatticeConfig d n) :
    x ∈ unitHypercube d n ↔ ∀ p, x p ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- Ellipsoidal shell domain $\mathcal{E}_{jk} = \{ x \in [-1, 1]^{dn} \mid 1 \le Q_{jk}(x) \le
(k - j)^2 \}$ for $0 \le j < k \le n$. -/
def shellDomainE (d n : ℕ) (j k : Fin (n + 1)) : Set (EuclideanLatticeConfig d n) :=
  { x ∈ unitHypercube d n |
    1 ≤ pairStepQuadForm d n j k x ∧ pairStepQuadForm d n j k x ≤ ((k : ℝ) - j) ^ 2 }

/-- Membership characterization for `shellDomainE d n j k`. -/
@[simp]
theorem mem_shellDomainE_iff (d n : ℕ) (j k : Fin (n + 1)) (x : EuclideanLatticeConfig d n) :
    x ∈ shellDomainE d n j k ↔
      x ∈ unitHypercube d n ∧
        1 ≤ pairStepQuadForm d n j k x ∧ pairStepQuadForm d n j k x ≤ ((k : ℝ) - j) ^ 2 :=
  Iff.rfl

/-- Intersection domain $\mathcal{E}_n = [-1, 1]^{dn} \cap \bigcap_{0 \le j < k \le n}
\mathcal{E}_{jk}$ whose integer lattice points correspond bijectively to `n`-step self-avoiding
walks on $\mathbb{Z}^d$. -/
def domainE (d n : ℕ) : Set (EuclideanLatticeConfig d n) :=
  unitHypercube d n ∩ { x | ∀ j k : Fin (n + 1), j < k → x ∈ shellDomainE d n j k }

/-- Membership characterization for `domainE d n`. -/
theorem mem_domainE_iff (d n : ℕ) (x : EuclideanLatticeConfig d n) :
    x ∈ domainE d n ↔
      x ∈ unitHypercube d n ∧
        ∀ j k : Fin (n + 1), j < k →
          1 ≤ pairStepQuadForm d n j k x ∧ pairStepQuadForm d n j k x ≤ ((k : ℝ) - j) ^ 2 := by
  simp only [domainE, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_shellDomainE_iff]
  exact ⟨fun ⟨hx, hjk⟩ ↦ ⟨hx, fun j k h ↦ (hjk j k h).2⟩,
    fun ⟨hx, hjk⟩ ↦ ⟨hx, fun j k h ↦ ⟨hx, hjk j k h⟩⟩⟩

/-- `unitHypercube d n` is closed in `EuclideanLatticeConfig d n`. -/
theorem isClosed_unitHypercube (d n : ℕ) : IsClosed (unitHypercube d n) := by
  have heq : unitHypercube d n =
      ⋂ p : Fin d × Fin n, (fun x : EuclideanLatticeConfig d n ↦ x p) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x; simp [unitHypercube]
  rw [heq]
  exact isClosed_iInter fun p ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d × Fin n ↦ ℝ) p)

/-- `domainE d n` is closed in `EuclideanLatticeConfig d n`. -/
theorem isClosed_domainE (d n : ℕ) : IsClosed (domainE d n) := by
  have heq : domainE d n =
      unitHypercube d n ∩
        ⋂ (j : Fin (n + 1)) (k : Fin (n + 1)) (_ : j < k),
          (pairStepQuadForm d n j k) ⁻¹' Set.Icc 1 (((k : ℝ) - j) ^ 2) := by
    ext x
    rw [mem_domainE_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc]
  rw [heq]
  exact (isClosed_unitHypercube d n).inter
    (isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_Icc.preimage (continuous_pairStepQuadForm d n j k))

/-- Every point of `domainE d n` lies in the closed Euclidean ball of radius $\sqrt{dn}$ centered
at the origin. -/
theorem domainE_subset_closedBall (d n : ℕ) :
    domainE d n ⊆ Metric.closedBall (0 : EuclideanLatticeConfig d n) (√(d * n : ℝ)) := by
  intro x hx
  have hcube : x ∈ unitHypercube d n := (mem_domainE_iff d n x).mp hx |>.1
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ p : Fin d × Fin n, x p ^ 2 ≤ 1 := fun p ↦ by
    have hp := hcube p
    rw [Set.mem_Icc] at hp
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hp)
  calc
    ∑ p : Fin d × Fin n, x p ^ 2
        ≤ ∑ _ : Fin d × Fin n, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ hcoord p
    _ = (d * n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]

/-- `domainE d n` is compact in `EuclideanLatticeConfig d n`. -/
theorem isCompact_domainE (d n : ℕ) : IsCompact (domainE d n) :=
  (isCompact_closedBall (0 : EuclideanLatticeConfig d n) (√(d * n : ℝ))).of_isClosed_subset
    (isClosed_domainE d n) (domainE_subset_closedBall d n)

/-- `domainE d n` is centrally symmetric: `-x ∈ domainE d n ↔ x ∈ domainE d n`. -/
theorem neg_mem_domainE_iff (d n : ℕ) (x : EuclideanLatticeConfig d n) :
    -x ∈ domainE d n ↔ x ∈ domainE d n := by
  rw [mem_domainE_iff, mem_domainE_iff]
  have hcube : (-x ∈ unitHypercube d n) ↔ (x ∈ unitHypercube d n) := by
    simp only [mem_unitHypercube_iff, PiLp.neg_apply, Set.mem_Icc]
    refine forall_congr' fun p ↦
      ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  simp_rw [hcube, pairStepQuadForm_neg]

private lemma pairStepQuadForm_latticeEmbed (d n : ℕ) (j k : Fin (n + 1))
    (x : IntegerLatticeConfig d n) :
    pairStepQuadForm d n j k (latticeEmbed d n x) =
      ((∑ a : Fin d, (walkVertexFromSteps x k a - walkVertexFromSteps x j a) ^ 2 : ℤ) : ℝ) := by
  simp only [pairStepQuadForm, walkVertexFromSteps_latticeEmbed]
  push_cast
  rfl

/-- Bijection between `Combinatorics.SelfAvoidingWalk d n` and the integer lattice points
`{ x : IntegerLatticeConfig d n // latticeEmbed d n x ∈ domainE d n }`. -/
def sawEquivDomainELattice (d n : ℕ) :
    Combinatorics.SelfAvoidingWalk d n ≃
      { x : IntegerLatticeConfig d n // latticeEmbed d n x ∈ domainE d n } where
  toFun w :=
    ⟨fun p ↦ w.stepVector p.2 p.1, (mem_domainE_iff d n _).mpr ⟨fun p ↦ by
      rw [latticeEmbed_apply, Set.mem_Icc]
      have habs := abs_le.mp (w.abs_stepVector_le_one p.2 p.1)
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩,
    fun j k hjk ↦ by
      rw [pairStepQuadForm_latticeEmbed]
      simp_rw [walkVertexFromSteps_stepVector w]
      have h2 : ((∑ a : Fin d, (w k a - w j a) ^ 2 : ℤ) : ℝ) ≤ ((k : ℝ) - j) ^ 2 := by
        simpa using (show ((∑ a : Fin d, (w k a - w j a) ^ 2 : ℤ) : ℝ) ≤
          ((((k : ℤ) - j) ^ 2 : ℤ) : ℝ) from by exact_mod_cast w.sum_sq_sub_le hjk)
      exact ⟨by exact_mod_cast w.one_le_sum_sq_sub hjk, h2⟩⟩⟩
  invFun x :=
    (Combinatorics.selfAvoidingWalkEquivPairBounds d n).symm
      ⟨fun k a ↦ walkVertexFromSteps x.1 k a,
        funext fun a ↦ walkVertexFromSteps_zero x.1 a,
        fun j k hjk ↦ by
          have hmem := ((mem_domainE_iff d n _).mp x.2).2 j k hjk
          rw [pairStepQuadForm_latticeEmbed] at hmem
          have h2 : ∑ a : Fin d,
              (walkVertexFromSteps x.1 k a - walkVertexFromSteps x.1 j a) ^ 2 ≤
                ((k : ℤ) - j) ^ 2 := by
            exact_mod_cast (by simpa using hmem.2 : ((∑ a : Fin d,
              (walkVertexFromSteps x.1 k a - walkVertexFromSteps x.1 j a) ^ 2 : ℤ) : ℝ) ≤
              ((((k : ℤ) - j) ^ 2 : ℤ) : ℝ))
          exact ⟨by exact_mod_cast hmem.1, h2⟩⟩
  left_inv w := by
    refine DFunLike.ext _ w fun k ↦ funext fun a ↦ ?_
    change ⇑((Combinatorics.selfAvoidingWalkEquivPairBounds d n).symm _) k a = w k a
    rw [Combinatorics.selfAvoidingWalkEquivPairBounds_symm_apply]
    exact walkVertexFromSteps_stepVector w k a
  right_inv x := by
    apply Subtype.ext
    ext ⟨a, m⟩
    change ⇑((Combinatorics.selfAvoidingWalkEquivPairBounds d n).symm _) m.succ a -
      ⇑((Combinatorics.selfAvoidingWalkEquivPairBounds d n).symm _) m.castSucc a = x.1 (a, m)
    rw [Combinatorics.selfAvoidingWalkEquivPairBounds_symm_apply]
    change walkVertexFromSteps x.1 m.succ a - walkVertexFromSteps x.1 m.castSucc a = x.1 (a, m)
    rw [walkVertexFromSteps_succ, add_sub_cancel_left]

/-- Coordinate evaluation of `sawEquivDomainELattice d n w`. -/
@[simp, grind =]
theorem sawEquivDomainELattice_apply (d n : ℕ) (w : Combinatorics.SelfAvoidingWalk d n)
    (p : Fin d × Fin n) :
    (sawEquivDomainELattice d n w).1 p = w.stepVector p.2 p.1 :=
  rfl

/-- Vertex evaluation of `(sawEquivDomainELattice d n).symm x`. -/
@[simp, grind =]
theorem sawEquivDomainELattice_symm_apply (d n : ℕ)
    (x : { x : IntegerLatticeConfig d n // latticeEmbed d n x ∈ domainE d n })
    (k : Fin (n + 1)) (a : Fin d) :
    (sawEquivDomainELattice d n).symm x k a = walkVertexFromSteps x.1 k a :=
  rfl

/-- For positive dimension `d ≥ 1` and walk length `n ≥ 2`, `domainE d n` is not convex. -/
theorem not_convex_domainE (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    ¬ Convex ℝ (domainE d n) := by
  intro hconv
  let a₀ : Fin d := ⟨0, hd⟩
  let w : Combinatorics.SelfAvoidingWalk d n :=
    { toFun := fun k a ↦ if a = a₀ then (k : ℤ) else 0
      start_eq := by ext a; simp
      step_unit := fun i ↦ by
        simp only [Fin.val_succ, Fin.val_castSucc]
        have hterm : ∀ a : Fin d,
            ((if a = a₀ then ((i : ℕ) + 1 : ℤ) else 0) -
              (if a = a₀ then (i : ℤ) else 0)) ^ 2 = if a = a₀ then 1 else 0 := fun a ↦ by
          by_cases ha : a = a₀ <;> simp [ha]
        simp [hterm]
      injective := fun j k hjk ↦ Fin.ext (by
        have h0 := congrFun hjk a₀
        simp only [reduceIte] at h0
        exact_mod_cast h0) }
  let x : EuclideanLatticeConfig d n := latticeEmbed d n (sawEquivDomainELattice d n w).1
  have hx : x ∈ domainE d n := (sawEquivDomainELattice d n w).2
  have hneg : -x ∈ domainE d n := (neg_mem_domainE_iff d n x).mpr hx
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) ∈ domainE d n :=
    hconv hx hneg (by norm_num) (by norm_num) (by norm_num)
  have hzero_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by rw [smul_neg, add_neg_cancel]
  rw [hzero_eq] at hmid
  let j₀ : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let k₀ : Fin (n + 1) := ⟨1, by omega⟩
  have h1 : 1 ≤ pairStepQuadForm d n j₀ k₀ 0 :=
    ((mem_domainE_iff d n 0).mp hmid).2 j₀ k₀ (by simp [Fin.lt_def, j₀, k₀]) |>.1
  have h0 : pairStepQuadForm d n j₀ k₀ 0 = 0 := by simp [pairStepQuadForm, walkVertexFromSteps]
  linarith

private lemma mem_unitBox_of_mem_domainE (d n : ℕ) (x : IntegerLatticeConfig d n)
    (hx : latticeEmbed d n x ∈ domainE d n) :
    x ∈ Fintype.piFinset (fun _ : Fin d × Fin n ↦ Finset.Icc (-1 : ℤ) 1) := by
  have hcube := ((mem_domainE_iff d n _).mp hx).1
  refine Fintype.mem_piFinset.mpr fun p ↦ ?_
  have hp := hcube p
  rw [latticeEmbed_apply, Set.mem_Icc] at hp
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩

private lemma domainE_indicator_latticeEmbed_eq_prod (d n : ℕ) (x : IntegerLatticeConfig d n) :
    (domainE d n).indicator (fun _ ↦ (1 : ℝ)) (latticeEmbed d n x) =
      ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
        if j < k then
          Set.indicator (Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
            (∑ a : Fin d,
              (((walkVertexFromSteps x k a : ℤ) : ℝ) -
                ((walkVertexFromSteps x j a : ℤ) : ℝ)) ^ 2)
        else 1 := by
  classical
  have hquad : ∀ j k : Fin (n + 1),
      (∑ a : Fin d,
        (((walkVertexFromSteps x k a : ℤ) : ℝ) - ((walkVertexFromSteps x j a : ℤ) : ℝ)) ^ 2) =
        pairStepQuadForm d n j k (latticeEmbed d n x) := fun j k ↦ by
    simp only [pairStepQuadForm, walkVertexFromSteps_latticeEmbed]
  simp_rw [hquad]
  by_cases hx : latticeEmbed d n x ∈ domainE d n
  · rw [Set.indicator_of_mem hx, eq_comm]
    refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun k _ ↦ ?_
    split_ifs with hjk
    · exact Set.indicator_of_mem (Set.mem_Icc.mpr (((mem_domainE_iff d n _).mp hx).2 j k hjk))
        (fun _ ↦ (1 : ℝ))
    · rfl
  · rw [Set.indicator_of_notMem hx, eq_comm]
    by_cases hcube : latticeEmbed d n x ∈ unitHypercube d n
    · have hnot : ¬ ∀ j k : Fin (n + 1), j < k →
          1 ≤ pairStepQuadForm d n j k (latticeEmbed d n x) ∧
            pairStepQuadForm d n j k (latticeEmbed d n x) ≤ ((k : ℝ) - j) ^ 2 :=
        fun h ↦ hx ((mem_domainE_iff d n _).mpr ⟨hcube, h⟩)
      push Not at hnot
      rcases hnot with ⟨j₀, k₀, hjk₀, hbad⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀)
        (Finset.prod_eq_zero (Finset.mem_univ k₀) ?_)
      simp only [hjk₀, reduceIte]
      exact Set.indicator_of_notMem (s := Set.Icc (1 : ℝ) (((k₀ : ℝ) - j₀) ^ 2))
        (fun hmem ↦ not_le.mpr (hbad hmem.1) hmem.2) _
    · simp only [mem_unitHypercube_iff, latticeEmbed_apply, Set.mem_Icc, not_forall, not_and,
        not_le] at hcube
      rcases hcube with ⟨⟨a₀, i₀⟩, hbad⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀.castSucc)
        (Finset.prod_eq_zero (Finset.mem_univ i₀.succ) ?_)
      simp only [Fin.castSucc_lt_succ, reduceIte]
      apply Set.indicator_of_notMem
      intro hmem
      have hle1 : pairStepQuadForm d n i₀.castSucc i₀.succ (latticeEmbed d n x) ≤ 1 := by
        have hbound : ((i₀.succ : ℝ) - i₀.castSucc) ^ 2 = 1 := by simp [Fin.val_castSucc]
        linarith [hmem.2]
      have hstep : pairStepQuadForm d n i₀.castSucc i₀.succ (latticeEmbed d n x) =
          ∑ a : Fin d, (x (a, i₀) : ℝ) ^ 2 := by
        simp only [pairStepQuadForm, walkVertexFromSteps_succ, latticeEmbed_apply,
          add_sub_cancel_left]
      have ha₀_sq : (x (a₀, i₀) : ℝ) ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun a _ ↦ sq_nonneg (x (a, i₀) : ℝ))
          (Finset.mem_univ a₀)).trans (by linarith)
      have habs : |(x (a₀, i₀) : ℝ)| ≤ 1 := by
        by_contra! hgt
        have h1 : 1 < |(x (a₀, i₀) : ℝ)| ^ 2 := one_lt_pow₀ hgt (by norm_num)
        rw [sq_abs] at h1
        linarith
      exact absurd (abs_le.mp habs).2 (not_le.mpr (hbad (abs_le.mp habs).1))

/-- Expression of `sawCount d n` as the infinite series of the indicator of `domainE d n`
evaluated along `latticeEmbed d n`. -/
theorem sawCount_eq_tsum_domainE (d n : ℕ) :
    (Combinatorics.sawCount d n : ℝ) =
      ∑' x : IntegerLatticeConfig d n,
        (domainE d n).indicator (fun _ ↦ (1 : ℝ)) (latticeEmbed d n x) := by
  classical
  let box : Finset (IntegerLatticeConfig d n) :=
    Fintype.piFinset (fun _ : Fin d × Fin n ↦ Finset.Icc (-1 : ℤ) 1)
  rw [tsum_eq_sum fun x hx ↦
    Set.indicator_of_notMem (fun hmem ↦ hx (mem_unitBox_of_mem_domainE d n x hmem)) _]
  simp only [Set.indicator_apply, Finset.sum_boole]
  rw [Combinatorics.sawCount_def]
  congr 1
  symm
  refine Finset.card_bij
    (fun x hx ↦ (sawEquivDomainELattice d n).symm ⟨x, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.mk.inj ((sawEquivDomainELattice d n).symm.injective h))
    (fun w _ ↦ ⟨(sawEquivDomainELattice d n w).1,
      Finset.mem_filter.mpr ⟨mem_unitBox_of_mem_domainE d n _ (sawEquivDomainELattice d n w).2,
        (sawEquivDomainELattice d n w).2⟩,
      (sawEquivDomainELattice d n).symm_apply_apply w⟩)

/-- Finite sum indicator-product formula for `sawCount d n` over `[-1, 1]^{dn}` in
step-increment coordinates. -/
theorem sawCount_eq_sum_bounded_step_indicators (d n : ℕ) :
    (Combinatorics.sawCount d n : ℝ) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin d × Fin n ↦ Finset.Icc (-1 : ℤ) 1),
        ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
          if j < k then
            Set.indicator (Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
              (∑ a : Fin d,
                (((walkVertexFromSteps x k a : ℤ) : ℝ) -
                  ((walkVertexFromSteps x j a : ℤ) : ℝ)) ^ 2)
          else 1 := by
  simp_rw [← domainE_indicator_latticeEmbed_eq_prod]
  rw [sawCount_eq_tsum_domainE]
  exact tsum_eq_sum fun x hx ↦
    Set.indicator_of_notMem (fun hmem ↦ hx (mem_unitBox_of_mem_domainE d n x hmem)) _

/-- Infinite series indicator-product formula for `sawCount d n` over $\mathbb{Z}^{dn}$ in
step-increment coordinates. -/
theorem sawCount_eq_tsum_step_indicators (d n : ℕ) :
    (Combinatorics.sawCount d n : ℝ) =
      ∑' x : IntegerLatticeConfig d n,
        ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
          if j < k then
            Set.indicator (Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
              (∑ a : Fin d,
                (((walkVertexFromSteps x k a : ℤ) : ℝ) -
                  ((walkVertexFromSteps x j a : ℤ) : ℝ)) ^ 2)
          else 1 := by
  simp_rw [← domainE_indicator_latticeEmbed_eq_prod]
  exact sawCount_eq_tsum_domainE d n

/-- Normalized lattice counting probability of `domainE d n` inside the discrete cube
`{-1, 0, 1}^{dn}`. -/
theorem latticeCountProb_domainE (d n : ℕ) :
    latticeCountProb (Fintype.piFinset (fun _ : Fin d × Fin n ↦ Finset.Icc (-1 : ℤ) 1))
        (domainE d n) =
      (Combinatorics.sawCount d n : ℝ) / ((3 : ℝ) ^ (d * n)) := by
  classical
  let box : Finset (IntegerLatticeConfig d n) :=
    Fintype.piFinset (fun _ : Fin d × Fin n ↦ Finset.Icc (-1 : ℤ) 1)
  have hbox_card : (box.card : ℝ) = (3 : ℝ) ^ (d * n) := by
    have hcard : box.card = 3 ^ (d * n) := by
      rw [Fintype.card_piFinset]; simp [Finset.prod_const, Fintype.card_prod]
    exact_mod_cast hcard
  have hnum :
      ((box.filter (fun z : IntegerLatticeConfig d n ↦
        (WithLp.equiv 2 (Fin d × Fin n → ℝ)).symm (fun i ↦ (z i : ℝ)) ∈ domainE d n)).card : ℝ) =
        (Combinatorics.sawCount d n : ℝ) := by
    have hsum := sawCount_eq_sum_bounded_step_indicators d n
    simp_rw [← domainE_indicator_latticeEmbed_eq_prod] at hsum
    rw [hsum]
    simp only [Set.indicator_apply, Finset.sum_boole]; rfl
  rw [latticeCountProb, hbox_card, hnum]

/-- For positive dimension `d ≥ 1` and walk length `n ≥ 1`, `domainE d n` has Lebesgue measure zero,
because the shell constraint `1 ≤ Q_{01}(x) ≤ 1` confines the first step vector to the unit
sphere in $\mathbb{R}^d$. -/
theorem volume_domainE_eq_zero (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    MeasureTheory.volume (domainE d n) = 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let p : Fin d × Fin n → Prop := fun q ↦ q.2 = i₀
  let e₀ : Fin d ≃ { q : Fin d × Fin n // p q } :=
    { toFun := fun a ↦ ⟨(a, i₀), rfl⟩, invFun := fun q ↦ q.1.1,
      left_inv := fun _ ↦ rfl, right_inv := fun q ↦ Subtype.ext (Prod.ext rfl q.2.symm) }
  let ePi := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d × Fin n ↦ ℝ) p)
  let eLeft :=
    (MeasurableEquiv.piCongrLeft (fun _ : { q : Fin d × Fin n // p q } ↦ ℝ) e₀).symm.trans
      (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  let Φ : EuclideanLatticeConfig d n →
      EuclideanSpace ℝ (Fin d) × ({ q : Fin d × Fin n // ¬ p q } → ℝ) :=
    fun x ↦ (WithLp.toLp 2 (fun a ↦ x (a, i₀)), fun q ↦ x q.1)
  have hmp_left : MeasureTheory.MeasurePreserving eLeft
      MeasureTheory.volume MeasureTheory.volume :=
    (PiLp.volume_preserving_toLp (Fin d)).comp
      (MeasureTheory.volume_measurePreserving_piCongrLeft
        (fun _ : { q : Fin d × Fin n // p q } ↦ ℝ) e₀).symm
  have hmp : MeasureTheory.MeasurePreserving Φ MeasureTheory.volume MeasureTheory.volume :=
    (hmp_left.prod (MeasureTheory.MeasurePreserving.id MeasureTheory.volume)).comp
      ((MeasureTheory.volume_preserving_piEquivPiSubtypeProd
        (fun _ : Fin d × Fin n ↦ ℝ) p).comp
        (PiLp.volume_preserving_ofLp (Fin d × Fin n)))
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have hsub : domainE d n ⊆ Φ ⁻¹' (S ×ˢ Set.univ) := by
    intro x hx
    refine ⟨?_, Set.mem_univ _⟩
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.real_norm_sq_eq]
    have hmem := ((mem_domainE_iff d n x).mp hx).2 i₀.castSucc i₀.succ
      (Fin.castSucc_lt_succ (i := i₀))
    have hbound : ((i₀.succ : ℝ) - i₀.castSucc) ^ 2 = 1 := by simp [Fin.val_castSucc]
    have hquad : pairStepQuadForm d n i₀.castSucc i₀.succ x = ∑ a : Fin d, x (a, i₀) ^ 2 := by
      simp only [pairStepQuadForm, walkVertexFromSteps_succ, add_sub_cancel_left]
    have heq1 : pairStepQuadForm d n i₀.castSucc i₀.succ x = 1 := by linarith
    simpa [Φ, hquad] using heq1
  have hmeas : MeasureTheory.NullMeasurableSet
      (S ×ˢ (Set.univ : Set ({ q : Fin d × Fin n // ¬ p q } → ℝ))) MeasureTheory.volume :=
    ((Metric.isClosed_sphere.measurableSet : MeasurableSet S).prod
      MeasurableSet.univ).nullMeasurableSet
  have hne_zero : (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) h0
    simp at hcoord
  have hnontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨_, 0, hne_zero⟩⟩
  rw [← le_zero_iff]
  calc
    MeasureTheory.volume (domainE d n)
        ≤ MeasureTheory.volume (Φ ⁻¹' (S ×ˢ Set.univ)) := MeasureTheory.measure_mono hsub
    _ = MeasureTheory.volume (S ×ˢ (Set.univ : Set ({ q : Fin d × Fin n // ¬ p q } → ℝ))) :=
          hmp.measure_preimage hmeas
    _ = MeasureTheory.volume S *
          MeasureTheory.volume (Set.univ : Set ({ q : Fin d × Fin n // ¬ p q } → ℝ)) :=
          MeasureTheory.Measure.prod_prod S Set.univ
    _ = 0 * MeasureTheory.volume (Set.univ : Set ({ q : Fin d × Fin n // ¬ p q } → ℝ)) := by
          rw [MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume
            (0 : EuclideanSpace ℝ (Fin d)) 1]
    _ = 0 := zero_mul _

end Papers.arxiv_2504_13093
