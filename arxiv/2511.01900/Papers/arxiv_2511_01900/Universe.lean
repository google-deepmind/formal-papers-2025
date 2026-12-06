module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Boris Zilber (B. Zilber), "Dirac - von Neumann axioms in the setting of Continuous
Model Theory", arXiv:2511.01900, https://arxiv.org/abs/2511.01900. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.RandomWalk.TorusWalk
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Continuous and Finite Metric Universes and Test-Function Spaces (`arXiv:2511.01900`)

This module formalizes the continuous universe $\mathbb{U}(\infty) = \mathbb{R}$ and discrete
cyclic lattice universes $\mathbb{U}(n) = [-(n/2), (n+1)/2) \cap \mathbb{Z}$, together with the
metric characterization of bounded closed intervals, the test-function spaces $\Phi_r(\infty)$ and
$\Phi_1(n)$, their inner products, and their embeddings into $L^2(\mathbb{R}^r)$ under standard
Lean axioms, following Section 4 (`\label{defHstr}`, lines 501–541) of Boris Zilber,
*Dirac - von Neumann axioms in the setting of Continuous Model Theory* (`arXiv:2511.01900`,
`afterDaxioms.tex`).

## Main declarations

* `Papers.arxiv_2511_01900.latticeStep`: grid spacing $\mathrm{dx}_n = \sqrt{2\pi / n}$.
* `Papers.arxiv_2511_01900.FiniteLattice`: discrete cyclic lattice
  $[-(n/2), (n+1)/2) \cap \mathbb{Z}$, equipped with equivalences to `Fin n` and `ZMod n` and a
  `MetricSpace` structure induced by `ProbabilityTheory.torusCoordDist`.
* `Papers.arxiv_2511_01900.latticeCoord`: coordinate embedding $k \mapsto \mathrm{dx}_n \cdot k$
  from `FiniteLattice n` into $\mathbb{R}$.
* `Papers.arxiv_2511_01900.metricSegment`, `Papers.arxiv_2511_01900.metricSegment_real_eq_Icc`:
  metric geodesic interval $\{u \mid \mathrm{dist}(k, u) + \mathrm{dist}(u, m) = m - k\}$ and its
  identification with $[k, m]$ in $\mathbb{R}$.
* `Papers.arxiv_2511_01900.boxSet`, `Papers.arxiv_2511_01900.testSubmodule`,
  `Papers.arxiv_2511_01900.compactLipschitzSubmodule`,
  `Papers.arxiv_2511_01900.contTestSubmodule`: box-supported and compactly supported globally
  Lipschitz test-function spaces $\Phi_r(\infty)$.
* `Papers.arxiv_2511_01900.testToLp`, `Papers.arxiv_2511_01900.testLpSubmodule`,
  `Papers.arxiv_2511_01900.contTestLpSubmodule`,
  `Papers.arxiv_2511_01900.injective_contTestToLp`: canonical $L^2(\mathbb{R}^r)$ embedding and
  its injectivity on continuous compactly supported test functions.
* `Papers.arxiv_2511_01900.DiscTestSpace`, `Papers.arxiv_2511_01900.restrictToDisc`: discrete
  $n$-dimensional inner product space $\Phi_1(n)$ and lattice restriction map.

## Source correspondence

* `afterDaxioms.tex`, Section 4 (`\label{defHstr}`, lines 501–541):
  `latticeStep`, `FiniteLattice`, `finiteLatticeEquivFin`, `finiteLatticeEquivZMod`,
  `latticeCoord`, `metricSegment`, `metricSegment_real_eq_Icc`, `boxSet`,
  `testSubmodule`, `compactLipschitzSubmodule`, `contTestSubmodule`, `testToLp`,
  `testLpSubmodule`, `contTestLpSubmodule`, `injective_contTestToLp`, `DiscTestSpace`,
  `restrictToDisc`.

## Formalization Notes

* Zero-extended box-Lipschitz predicates in `testSubmodule 1` (`\label{defHstr}`, lines 524–541)
  include functions supported only on box boundaries, so `testToLp 1` has a nontrivial kernel
  (proved in `RiggedHilbert.lean` via `exists_zero_norm_nonzero_testSubmodule`), whereas
  `injective_contTestToLp` establishes injectivity on continuous compactly supported test
  functions.
-/

@[expose] public section

namespace Papers.arxiv_2511_01900

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### 1. Continuous Universe `U(∞)` and Finite Lattice `U(n)` -/

/-- Grid spacing `dx = √(2 * π / n)` on the finite lattice `U(n)`. -/
noncomputable def latticeStep (n : ℕ) : ℝ :=
  √(2 * Real.pi / n)

lemma latticeStep_def (n : ℕ) : latticeStep n = √(2 * Real.pi / n) := rfl

lemma latticeStep_nonneg (n : ℕ) : 0 ≤ latticeStep n :=
  Real.sqrt_nonneg _

lemma latticeStep_pos {n : ℕ} (hn : 0 < n) : 0 < latticeStep n := by
  rw [latticeStep_def]
  exact Real.sqrt_pos.2 (div_pos Real.two_pi_pos (Nat.cast_pos.2 hn))

lemma latticeStep_sq {n : ℕ} : latticeStep n ^ 2 = 2 * Real.pi / n := by
  rw [latticeStep_def]
  exact Real.sq_sqrt (div_nonneg Real.two_pi_pos.le (Nat.cast_nonneg n))

/-- The finite cyclic lattice `U(n) = [-(n/2), (n+1)/2) ∩ ℤ`, which for even `n = 2 * m` is
`[-n/2, n/2) ∩ ℤ` and has cardinality `n` for every `n : ℕ`. -/
@[ext]
structure FiniteLattice (n : ℕ) : Type where
  /-- Integer coordinate in `[-(n/2), (n+1)/2)`. -/
  val : ℤ
  /-- Lower bound `-(n/2) ≤ val`. -/
  lower_le : -((n : ℤ) / 2) ≤ val
  /-- Upper bound `val < (n+1)/2`. -/
  lt_upper : val < ((n : ℤ) + 1) / 2

/-- Coercion from `FiniteLattice n` to its underlying integer coordinate `ℤ`. -/
instance (n : ℕ) : CoeOut (FiniteLattice n) ℤ where
  coe := FiniteLattice.val

/-- Decidable equality on `FiniteLattice n` induced by integer coordinates. -/
instance (n : ℕ) : DecidableEq (FiniteLattice n) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) FiniteLattice.ext_iff.symm

lemma FiniteLattice.abs_sub_lt {n : ℕ} (a b : FiniteLattice n) : |a.val - b.val| < n := by
  have ha1 := a.lower_le
  have ha2 := a.lt_upper
  have hb1 := b.lower_le
  have hb2 := b.lt_upper
  rw [abs_lt]
  constructor <;> omega

/-- Canonical equivalence between `FiniteLattice n` and `Fin n`. -/
def finiteLatticeEquivFin (n : ℕ) : FiniteLattice n ≃ Fin n where
  toFun k := ⟨(k.val + (n : ℤ) / 2).toNat, by
    have hk1 := k.lower_le
    have hk2 := k.lt_upper
    omega⟩
  invFun i := ⟨(i.1 : ℤ) - (n : ℤ) / 2, by
    have hi := i.2
    omega, by
    have hi := i.2
    omega⟩
  left_inv k := by
    ext
    have hk1 := k.lower_le
    dsimp
    omega
  right_inv i := by
    ext
    dsimp
    omega

/-- Finite-type instance on `FiniteLattice n` transported along `finiteLatticeEquivFin`. -/
instance (n : ℕ) : Fintype (FiniteLattice n) :=
  Fintype.ofEquiv (Fin n) (finiteLatticeEquivFin n).symm

@[simp]
lemma card_finiteLattice (n : ℕ) : Fintype.card (FiniteLattice n) = n := by
  rw [Fintype.card_congr (finiteLatticeEquivFin n), Fintype.card_fin]

/-- Canonical equivalence between `FiniteLattice n` and `ZMod n` for `n ≠ 0`. -/
def finiteLatticeEquivZMod (n : ℕ) [NeZero n] : FiniteLattice n ≃ ZMod n where
  toFun k := (k.val : ZMod n)
  invFun z := ⟨((z.val : ℤ) + (n : ℤ) / 2) % (n : ℤ) - (n : ℤ) / 2, by
    have hn : (0 : ℤ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hmod1 : 0 ≤ ((z.val : ℤ) + (n : ℤ) / 2) % (n : ℤ) := Int.emod_nonneg _ hn.ne'
    have hmod2 : ((z.val : ℤ) + (n : ℤ) / 2) % (n : ℤ) < n := Int.emod_lt_of_pos _ hn
    omega, by
    have hn : (0 : ℤ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hmod2 : ((z.val : ℤ) + (n : ℤ) / 2) % (n : ℤ) < n := Int.emod_lt_of_pos _ hn
    omega⟩
  left_inv k := by
    ext
    have hk1 := k.lower_le
    have hk2 := k.lt_upper
    have hn : (0 : ℤ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hval : ((k.val : ZMod n).val : ℤ) = k.val % (n : ℤ) := ZMod.val_intCast k.val
    dsimp
    rw [hval, Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  right_inv z := by
    dsimp
    have hmod : ((((z.val : ℤ) + (n : ℤ) / 2) % (n : ℤ) : ℤ) : ZMod n) =
        (((z.val : ℤ) + (n : ℤ) / 2 : ℤ) : ZMod n) :=
      ZMod.intCast_mod ((z.val : ℤ) + (n : ℤ) / 2) n
    rw [Int.cast_sub, hmod, Int.cast_add, add_sub_cancel_right, Int.cast_natCast,
      ZMod.natCast_zmod_val]

private lemma torusCoordDist_le_natAbs {n : ℕ} {x y : ZMod n} {m : ℤ}
    (hm : (m : ZMod n) = x - y) : ProbabilityTheory.torusCoordDist n x y ≤ m.natAbs := by
  rw [ProbabilityTheory.torusCoordDist_def]
  rcases Int.natAbs_eq m with hpos | hneg
  · have hm_nat : ((m.natAbs : ℕ) : ZMod n) = x - y := by
      rw [← Int.cast_natCast, ← hpos, hm]
    have hval : (x - y).val ≤ m.natAbs := by
      rw [← hm_nat, ZMod.val_natCast]
      exact Nat.mod_le _ _
    exact (min_le_left _ _).trans hval
  · have hm_nat : ((m.natAbs : ℕ) : ZMod n) = y - x := by
      rw [← Int.cast_natCast, show (m.natAbs : ℤ) = -m by omega, Int.cast_neg, hm, neg_sub]
    have hval : (y - x).val ≤ m.natAbs := by
      rw [← hm_nat, ZMod.val_natCast]
      exact Nat.mod_le _ _
    exact (min_le_right _ _).trans hval

private lemma exists_int_natAbs_eq_torusCoordDist {n : ℕ} [NeZero n] (x y : ZMod n) :
    ∃ m : ℤ, (m : ZMod n) = x - y ∧ m.natAbs = ProbabilityTheory.torusCoordDist n x y := by
  cases le_total (x - y).val (y - x).val with
  | inl h =>
    refine ⟨((x - y).val : ℤ), by simp, ?_⟩
    rw [Int.natAbs_natCast, ProbabilityTheory.torusCoordDist_def, min_eq_left h]
  | inr h =>
    refine ⟨-((y - x).val : ℤ), by simp, ?_⟩
    rw [Int.natAbs_neg, Int.natAbs_natCast, ProbabilityTheory.torusCoordDist_def, min_eq_right h]

/-- Metric space structure on `FiniteLattice n` (`n ≠ 0`) with cyclic Lee distance scaled by
`latticeStep n`. -/
noncomputable instance (n : ℕ) [NeZero n] : MetricSpace (FiniteLattice n) where
  dist a b :=
    latticeStep n * (ProbabilityTheory.torusCoordDist n (a.val : ZMod n) (b.val : ZMod n) : ℝ)
  dist_self a := by simp
  dist_comm a b := by rw [ProbabilityTheory.torusCoordDist_comm]
  dist_triangle a b c := by
    have htri :
        (ProbabilityTheory.torusCoordDist n (a.val : ZMod n) (c.val : ZMod n) : ℝ) ≤
          (ProbabilityTheory.torusCoordDist n (a.val : ZMod n) (b.val : ZMod n) : ℝ) +
            (ProbabilityTheory.torusCoordDist n (b.val : ZMod n) (c.val : ZMod n) : ℝ) := by
      exact_mod_cast ProbabilityTheory.torusCoordDist_triangle n
        (a.val : ZMod n) (b.val : ZMod n) (c.val : ZMod n)
    calc
      latticeStep n *
          (ProbabilityTheory.torusCoordDist n (a.val : ZMod n) (c.val : ZMod n) : ℝ) ≤
          latticeStep n *
            ((ProbabilityTheory.torusCoordDist n (a.val : ZMod n) (b.val : ZMod n) : ℝ) +
              (ProbabilityTheory.torusCoordDist n (b.val : ZMod n) (c.val : ZMod n) : ℝ)) :=
        mul_le_mul_of_nonneg_left htri (latticeStep_nonneg n)
      _ = _ := mul_add _ _ _
  eq_of_dist_eq_zero {a b} hab := by
    have hstep : latticeStep n ≠ 0 := (latticeStep_pos (NeZero.pos n)).ne'
    have hcd : (ProbabilityTheory.torusCoordDist n (a.val : ZMod n) (b.val : ZMod n) : ℝ) = 0 :=
      (mul_eq_zero.1 hab).resolve_left hstep
    have hcd0 : ProbabilityTheory.torusCoordDist n (a.val : ZMod n) (b.val : ZMod n) = 0 := by
      exact_mod_cast hcd
    have hz : (a.val : ZMod n) = (b.val : ZMod n) :=
      (ProbabilityTheory.torusCoordDist_eq_zero_iff n).1 hcd0
    exact (finiteLatticeEquivZMod n).injective hz

lemma finiteLattice_dist_def {n : ℕ} [NeZero n] (a b : FiniteLattice n) :
    dist a b = latticeStep n *
      (ProbabilityTheory.torusCoordDist n (a.val : ZMod n) (b.val : ZMod n) : ℝ) :=
  rfl

lemma finiteLattice_dist_eq_abs {n : ℕ} [NeZero n] {a b : FiniteLattice n}
    (hle : |a.val - b.val| ≤ (n : ℤ) / 2) :
    dist a b = latticeStep n * |(a.val : ℝ) - b.val| := by
  rw [finiteLattice_dist_def]
  have hle_ab : -(n / 2 : ℤ) ≤ a.val - b.val ∧ a.val - b.val ≤ (n / 2 : ℤ) := abs_le.1 hle
  have hle_nat : (a.val - b.val).natAbs ≤ n / 2 := by omega
  have hcd_le :
      ProbabilityTheory.torusCoordDist n (a.val : ZMod n) (b.val : ZMod n) ≤
        (a.val - b.val).natAbs :=
    torusCoordDist_le_natAbs (by push_cast; rfl)
  obtain ⟨m, hm, hmnat⟩ := exists_int_natAbs_eq_torusCoordDist (a.val : ZMod n) (b.val : ZMod n)
  have hm_le : m.natAbs ≤ n / 2 := hmnat.symm ▸ hcd_le.trans hle_nat
  have hdvd : (n : ℤ) ∣ m - (a.val - b.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hm]
    push_cast; ring
  have hcd_eq :
      ProbabilityTheory.torusCoordDist n (a.val : ZMod n) (b.val : ZMod n) =
        (a.val - b.val).natAbs := by
    rcases hdvd with ⟨q, hq⟩
    have hq_abs : q.natAbs * n = (m - (a.val - b.val)).natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    have hdiff_le : (m - (a.val - b.val)).natAbs ≤ n := by
      have : (m - (a.val - b.val)).natAbs ≤ m.natAbs + (a.val - b.val).natAbs :=
        Int.natAbs_sub_le m (a.val - b.val)
      omega
    by_cases hq0 : q = 0
    · have : m = a.val - b.val := by
        rw [hq0, mul_zero, sub_eq_zero] at hq
        exact hq
      rw [← hmnat, this]
    · have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.2 hq0
      have hn_pos : 0 < n := NeZero.pos n
      have hq_le1 : q.natAbs ≤ 1 := by
        nlinarith
      have hq_eq1 : q.natAbs = 1 := by omega
      have hdiff_eq : (m - (a.val - b.val)).natAbs = n := by
        rw [← hq_abs, hq_eq1, one_mul]
      have hsum_eq : m.natAbs + (a.val - b.val).natAbs = n := by
        have := Int.natAbs_sub_le m (a.val - b.val)
        omega
      have hm_eq : m.natAbs = n / 2 := by omega
      rw [← hmnat, hm_eq]
      omega
  rw [hcd_eq]
  congr 1
  have habs_int : ((a.val - b.val).natAbs : ℝ) = |(a.val : ℝ) - b.val| := by
    rw [← Int.cast_natCast (a.val - b.val).natAbs, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
  exact habs_int

/-- Lattice coordinate embedding `k ↦ latticeStep n * k` from `FiniteLattice n` into `ℝ`. -/
noncomputable def latticeCoord (n : ℕ) (k : FiniteLattice n) : ℝ :=
  latticeStep n * k.val

lemma latticeCoord_def (n : ℕ) (k : FiniteLattice n) :
    latticeCoord n k = latticeStep n * k.val := rfl

lemma latticeCoord_injective {n : ℕ} (hn : 0 < n) : Function.Injective (latticeCoord n) := by
  intro a b hab
  have hstep : latticeStep n ≠ 0 := (latticeStep_pos hn).ne'
  have hz : (a.val : ℝ) = b.val := mul_left_cancel₀ hstep hab
  exact FiniteLattice.ext (Int.cast_injective hz)

lemma latticeCoord_sub {n : ℕ} (a b : FiniteLattice n) :
    latticeCoord n a - latticeCoord n b = latticeStep n * (a.val - b.val) := by
  simp only [latticeCoord_def]
  ring

lemma latticeCoord_dist_ge {n : ℕ} {a b : FiniteLattice n} (hab : a ≠ b) :
    latticeStep n ≤ dist (latticeCoord n a) (latticeCoord n b) := by
  have habZ : a.val ≠ b.val := fun h ↦ hab (FiniteLattice.ext h)
  have hge1 : (1 : ℝ) ≤ |a.val - b.val| := by
    have h1 : 1 ≤ (a.val - b.val).natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 habZ)
    have h2 : ((1 : ℕ) : ℝ) ≤ (a.val - b.val).natAbs := by exact_mod_cast h1
    rw [← Int.cast_natCast (a.val - b.val).natAbs, Int.natCast_natAbs, Int.cast_abs] at h2
    exact_mod_cast h2
  rw [Real.dist_eq, latticeCoord_sub, abs_mul, abs_of_nonneg (latticeStep_nonneg n)]
  calc
    latticeStep n = latticeStep n * 1 := (mul_one _).symm
    _ ≤ latticeStep n * |(a.val : ℝ) - b.val| := by
      gcongr
      · exact latticeStep_nonneg n
      · exact_mod_cast hge1

/-- Metric geodesic interval $\{u \in X \mid \mathrm{dist}(a, u) + \mathrm{dist}(u, b) = c\}$
in a metric space `X`. -/
def metricSegment {X : Type*} [Dist X] (a b : X) (c : ℝ) : Set X :=
  { u : X | dist a u + dist u b = c }

lemma mem_metricSegment_iff {X : Type*} [Dist X] {a b u : X} {c : ℝ} :
    u ∈ metricSegment a b c ↔ dist a u + dist u b = c := Iff.rfl

/-- In `ℝ`, for `k ≤ m`, the metric geodesic interval
`{u : ℝ | dist k u + dist u m = m - k}` coincides with `Set.Icc k m`. -/
theorem metricSegment_real_eq_Icc {k m : ℝ} (hkm : k ≤ m) :
    metricSegment k m (m - k) = Set.Icc k m := by
  ext u
  simp only [mem_metricSegment_iff, Real.dist_eq, Set.mem_Icc]
  constructor
  · intro h
    constructor
    · by_contra hlt
      push Not at hlt
      rw [abs_of_pos (sub_pos.2 hlt), abs_of_neg (by linarith)] at h
      linarith
    · by_contra hgt
      push Not at hgt
      rw [abs_of_neg (by linarith), abs_of_pos (sub_pos.2 hgt)] at h
      linarith
  · rintro ⟨hku, hum⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

/-! ### 2. Test-Function Spaces `Φ_r(∞)` and `Φ_1(n)` -/

/-- Closed coordinate box `[a₀, b₀] × ⋯ × [a_{r-1}, b_{r-1}]` in `Fin r → ℝ`. -/
def boxSet {r : ℕ} (a b : Fin r → ℝ) : Set (Fin r → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

lemma boxSet_def {r : ℕ} (a b : Fin r → ℝ) :
    boxSet a b = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := rfl

lemma isCompact_boxSet {r : ℕ} (a b : Fin r → ℝ) : IsCompact (boxSet a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma isClosed_boxSet {r : ℕ} (a b : Fin r → ℝ) : IsClosed (boxSet a b) :=
  (isCompact_boxSet a b).isClosed

lemma measurableSet_boxSet {r : ℕ} (a b : Fin r → ℝ) : MeasurableSet (boxSet a b) :=
  (isClosed_boxSet a b).measurableSet

lemma mem_boxSet_of_dist_le {r : ℕ} {R : ℝ} {x : Fin r → ℝ} (hx : dist x 0 ≤ R) :
    x ∈ boxSet (fun _ ↦ -R) (fun _ ↦ R) := by
  intro i _
  have hi : |x i| ≤ R := by
    have h1 : dist (x i) (0 : ℝ) ≤ dist x 0 := dist_le_pi_dist x 0 i
    simpa [Real.dist_eq] using h1.trans hx
  exact abs_le.1 hi

/-- Submodule `Φ_r(∞)` of finite `ℂ`-linear combinations of box-supported Lipschitz predicates
on `Fin r → ℝ`. -/
def testSubmodule (r : ℕ) : Submodule ℂ ((Fin r → ℝ) → ℂ) :=
  Submodule.span ℂ { φ | ∃ a b : Fin r → ℝ,
    (∀ i, a i < b i) ∧ (∀ x ∉ boxSet a b, φ x = 0) ∧ ∃ K : ℝ≥0, LipschitzOnWith K φ (boxSet a b) }

/-- Submodule of compactly supported globally Lipschitz `ℂ`-valued functions on a pseudometric
space `M`. -/
def compactLipschitzSubmodule (M : Type*) [PseudoMetricSpace M] : Submodule ℂ (M → ℂ) where
  carrier := { φ | HasCompactSupport φ ∧ ∃ K : ℝ≥0, LipschitzWith K φ }
  zero_mem' := ⟨HasCompactSupport.zero, 0, LipschitzWith.const 0⟩
  add_mem' := by
    rintro φ ψ ⟨hφs, Kφ, hφL⟩ ⟨hψs, Kψ, hψL⟩
    exact ⟨hφs.add hψs, Kφ + Kψ, hφL.add hψL⟩
  smul_mem' := by
    rintro c φ ⟨hφs, Kφ, hφL⟩
    refine ⟨hφs.smul_left, ‖c‖₊ * Kφ, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa [smul_eq_mul, Complex.dist_eq, ← mul_sub, norm_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (hφL.dist_le_mul x y) (norm_nonneg c)

/-- Submodule of continuous compactly supported globally Lipschitz test functions on
`Fin r → ℝ`. -/
def contTestSubmodule (r : ℕ) : Submodule ℂ ((Fin r → ℝ) → ℂ) :=
  compactLipschitzSubmodule (Fin r → ℝ)

lemma mem_compactLipschitzSubmodule_iff {M : Type*} [PseudoMetricSpace M] {φ : M → ℂ} :
    φ ∈ compactLipschitzSubmodule M ↔ HasCompactSupport φ ∧ ∃ K : ℝ≥0, LipschitzWith K φ :=
  Iff.rfl

lemma mem_contTestSubmodule_iff {r : ℕ} {φ : (Fin r → ℝ) → ℂ} :
    φ ∈ contTestSubmodule r ↔ HasCompactSupport φ ∧ ∃ K : ℝ≥0, LipschitzWith K φ :=
  Iff.rfl

lemma contTestSubmodule_le_testSubmodule (r : ℕ) : contTestSubmodule r ≤ testSubmodule r := by
  intro φ hφ
  rcases hφ with ⟨hsupp, K, hK⟩
  obtain ⟨R, hR⟩ := (hsupp.isBounded.subset (subset_tsupport φ)).subset_closedBall 0
  set R₁ : ℝ := max R 1
  have hR₁ : 0 < R₁ := by positivity
  refine Submodule.subset_span ?_
  refine ⟨fun _ ↦ -R₁, fun _ ↦ R₁, fun _ ↦ by linarith, fun x hx ↦ ?_, K, hK.lipschitzOnWith⟩
  by_contra hx0
  have hdist : dist x 0 ≤ R₁ := (mem_closedBall.1 (hR (Function.mem_support.2 hx0))).trans
    (le_max_left _ _)
  exact hx (mem_boxSet_of_dist_le hdist)

private lemma generator_memLp_and_integrable {r : ℕ} {φ : (Fin r → ℝ) → ℂ}
    (hgen : ∃ a b : Fin r → ℝ, (∀ i, a i < b i) ∧
      (∀ x ∉ boxSet a b, φ x = 0) ∧ ∃ K : ℝ≥0, LipschitzOnWith K φ (boxSet a b)) :
    MemLp φ 2 (volume : Measure (Fin r → ℝ)) ∧ Integrable φ (volume : Measure (Fin r → ℝ)) := by
  rcases hgen with ⟨a, b, _, hzero, K, hK⟩
  have hcont : ContinuousOn φ (boxSet a b) := hK.continuousOn
  have hind : φ = (boxSet a b).indicator φ := by
    ext x
    by_cases hx : x ∈ boxSet a b <;> simp [hx, hzero]
  have hint_on : IntegrableOn φ (boxSet a b) volume :=
    hcont.integrableOn_compact (isCompact_boxSet a b)
  have hint : Integrable φ volume := by
    rw [hind]
    exact (integrable_indicator_iff (measurableSet_boxSet a b)).2 hint_on
  have hsq_on : IntegrableOn (fun x ↦ ‖φ x‖ ^ 2) (boxSet a b) volume :=
    (hcont.norm.pow 2).integrableOn_compact (isCompact_boxSet a b)
  have hsq_int : Integrable (fun x ↦ ‖φ x‖ ^ 2) volume := by
    have heq : (fun x ↦ ‖φ x‖ ^ 2) = (boxSet a b).indicator (fun x ↦ ‖φ x‖ ^ 2) := by
      ext x
      by_cases hx : x ∈ boxSet a b <;> simp [hx, hzero]
    rw [heq]
    exact (integrable_indicator_iff (measurableSet_boxSet a b)).2 hsq_on
  exact ⟨(memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).2 hsq_int, hint⟩

lemma testSubmodule_memLp (r : ℕ) {φ : (Fin r → ℝ) → ℂ} (hφ : φ ∈ testSubmodule r) :
    MemLp φ 2 (volume : Measure (Fin r → ℝ)) := by
  induction hφ using Submodule.span_induction with
  | mem _ h => exact (generator_memLp_and_integrable h).1
  | zero => exact MemLp.zero
  | add _ _ _ _ hf hg => exact hf.add hg
  | smul c _ _ hf => exact hf.const_smul c

lemma testSubmodule_integrable (r : ℕ) {φ : (Fin r → ℝ) → ℂ} (hφ : φ ∈ testSubmodule r) :
    Integrable φ (volume : Measure (Fin r → ℝ)) := by
  induction hφ using Submodule.span_induction with
  | mem _ h => exact (generator_memLp_and_integrable h).2
  | zero => exact integrable_zero _ _ _
  | add _ _ _ _ hf hg => exact hf.add hg
  | smul c _ _ hf => exact hf.smul c

/-- Canonical linear embedding of `testSubmodule r` into `Lp ℂ 2 volume`. -/
noncomputable def testToLp (r : ℕ) :
    testSubmodule r →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Fin r → ℝ)) where
  toFun φ := (testSubmodule_memLp r φ.2).toLp φ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma testToLp_ae_eq (r : ℕ) (φ : testSubmodule r) :
    (testToLp r φ : (Fin r → ℝ) → ℂ) =ᵐ[volume] φ.1 :=
  (testSubmodule_memLp r φ.2).coeFn_toLp

lemma testToLp_inner (r : ℕ) (φ ψ : testSubmodule r) :
    inner ℂ (testToLp r φ) (testToLp r ψ) = ∫ x, ψ.1 x * conj (φ.1 x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [testToLp_ae_eq r φ, testToLp_ae_eq r ψ] with x hxφ hxψ
  simp [hxφ, hxψ]

/-- Image of `testSubmodule r` in `Lp ℂ 2 volume`. -/
noncomputable def testLpSubmodule (r : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin r → ℝ))) :=
  LinearMap.range (testToLp r)

/-- Image of `contTestSubmodule r` in `Lp ℂ 2 volume`. -/
noncomputable def contTestLpSubmodule (r : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin r → ℝ))) :=
  LinearMap.range ((testToLp r).comp (Submodule.inclusion (contTestSubmodule_le_testSubmodule r)))

lemma contTestLpSubmodule_le_testLpSubmodule (r : ℕ) :
    contTestLpSubmodule r ≤ testLpSubmodule r := by
  rintro x ⟨φ, rfl⟩
  exact ⟨⟨φ.1, contTestSubmodule_le_testSubmodule r φ.2⟩, rfl⟩

/-- Continuous compactly supported globally Lipschitz test functions embed injectively into
`Lp ℂ 2 volume`. -/
lemma injective_contTestToLp (r : ℕ) :
    Function.Injective
      ((testToLp r).comp (Submodule.inclusion (contTestSubmodule_le_testSubmodule r))) := by
  intro φ ψ h
  have hae : φ.1 =ᵐ[volume] ψ.1 := by
    have h1 := testToLp_ae_eq r ⟨φ.1, contTestSubmodule_le_testSubmodule r φ.2⟩
    have h2 := testToLp_ae_eq r ⟨ψ.1, contTestSubmodule_le_testSubmodule r ψ.2⟩
    have h3 : ((testToLp r ⟨φ.1, contTestSubmodule_le_testSubmodule r φ.2⟩ :
        Lp ℂ 2 (volume : Measure (Fin r → ℝ))) : (Fin r → ℝ) → ℂ) =
        (testToLp r ⟨ψ.1, contTestSubmodule_le_testSubmodule r ψ.2⟩ :
        (Fin r → ℝ) → ℂ) := by
      exact congrArg (fun u : Lp ℂ 2 (volume : Measure (Fin r → ℝ)) ↦ (u : (Fin r → ℝ) → ℂ)) h
    exact h1.symm.trans (h3.symm ▸ h2)
  have hcontφ : Continuous φ.1 := φ.2.2.choose_spec.continuous
  have hcontψ : Continuous ψ.1 := ψ.2.2.choose_spec.continuous
  exact Subtype.ext ((Continuous.ae_eq_iff_eq volume hcontφ hcontψ).1 hae)

/-- Discrete `n`-dimensional Hilbert space `Φ₁(n)` on `FiniteLattice n` with inner product
`dx * ∑ k, ψ k * conj (φ k)`. -/
@[ext]
structure DiscTestSpace (n : ℕ) : Type where
  /-- Pointwise values on the finite lattice `FiniteLattice n`. -/
  toFun : FiniteLattice n → ℂ

/-- Function coercion evaluating a discrete test vector at a lattice point. -/
instance (n : ℕ) : CoeFun (DiscTestSpace n) (fun _ ↦ FiniteLattice n → ℂ) where
  coe := DiscTestSpace.toFun

/-- Pointwise additive commutative group structure on `DiscTestSpace n`. -/
instance (n : ℕ) : AddCommGroup (DiscTestSpace n) where
  add f g := ⟨f.toFun + g.toFun⟩
  add_assoc a b c := by ext k; exact add_assoc (a k) (b k) (c k)
  zero := ⟨0⟩
  zero_add a := by ext k; exact zero_add (a k)
  add_zero a := by ext k; exact add_zero (a k)
  neg f := ⟨-f.toFun⟩
  neg_add_cancel a := by ext k; exact neg_add_cancel (a k)
  add_comm a b := by ext k; exact add_comm (a k) (b k)
  nsmul m f := ⟨m • f.toFun⟩
  zsmul z f := ⟨z • f.toFun⟩
  nsmul_zero a := by ext k; exact zero_nsmul (a k)
  nsmul_succ m a := by ext k; exact succ_nsmul (a k) m
  zsmul_zero' a := by ext k; exact zero_zsmul (a k)
  zsmul_succ' m a := by
    ext k
    change ((m.succ : ℤ) • a k) = (m : ℤ) • a k + a k
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' m a := by
    ext k
    change ((Int.negSucc m) • a k) = -(((m + 1 : ℕ) : ℤ) • a k)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one]

/-- Pointwise `ℂ`-module structure on `DiscTestSpace n`. -/
instance (n : ℕ) : Module ℂ (DiscTestSpace n) where
  smul c f := ⟨c • f.toFun⟩
  one_smul a := by ext k; exact one_smul ℂ (a k)
  mul_smul c d a := by ext k; exact mul_smul c d (a k)
  smul_zero c := by ext k; exact smul_zero c
  smul_add c a b := by ext k; exact smul_add c (a k) (b k)
  add_smul c d a := by ext k; exact add_smul c d (a k)
  zero_smul a := by ext k; exact zero_smul ℂ (a k)

@[simp]
lemma discTestSpace_zero_apply (n : ℕ) (k : FiniteLattice n) :
    (0 : DiscTestSpace n).toFun k = 0 := rfl

@[simp]
lemma discTestSpace_add_apply {n : ℕ} (f g : DiscTestSpace n) (k : FiniteLattice n) :
    (f + g).toFun k = f.toFun k + g.toFun k := rfl

@[simp]
lemma discTestSpace_smul_apply {n : ℕ} (c : ℂ) (f : DiscTestSpace n) (k : FiniteLattice n) :
    (c • f).toFun k = c * f.toFun k := rfl

/-- Pre-Hilbert core on `DiscTestSpace n` weighted by `latticeStep n`. -/
noncomputable instance (n : ℕ) : InnerProductSpace.Core ℂ (DiscTestSpace n) where
  inner f g := (latticeStep n : ℂ) * ∑ k : FiniteLattice n, g k * conj (f k)
  conj_inner_symm f g := by
    simp only [map_mul, Complex.conj_ofReal, map_sum, Complex.conj_conj]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact mul_comm _ _
  add_left f₁ f₂ g := by
    simp only [discTestSpace_add_apply, map_add, mul_add, Finset.sum_add_distrib]
  smul_left f g c := by
    simp only [discTestSpace_smul_apply, map_mul]
    rw [Finset.sum_congr rfl (fun k _ ↦ by ring : ∀ k ∈ Finset.univ,
      g k * (conj c * conj (f k)) = conj c * (g k * conj (f k)))]
    rw [← Finset.mul_sum]
    ring
  re_inner_nonneg f := by
    simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
    exact mul_nonneg (latticeStep_nonneg n) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  definite f hf := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext k
      exfalso
      have h1 := k.lower_le
      have h2 := k.lt_upper
      omega
    · have hstep : (latticeStep n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (latticeStep_pos hn).ne'
      have hsum : ∑ k : FiniteLattice n, f k * conj (f k) = 0 :=
        (mul_eq_zero.1 hf).resolve_left hstep
      have hre : ∑ k : FiniteLattice n, ‖f k‖ ^ 2 = 0 := by
        have h := congrArg Complex.re hsum
        simpa only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
          Complex.ofReal_re, Complex.zero_re] using h
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hre
      ext k
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hre k (Finset.mem_univ k)))

/-- Normed additive commutative group structure on `DiscTestSpace n` induced by its inner
product. -/
noncomputable instance (n : ℕ) : NormedAddCommGroup (DiscTestSpace n) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

/-- Complex inner product space structure on `DiscTestSpace n`. -/
noncomputable instance (n : ℕ) : InnerProductSpace ℂ (DiscTestSpace n) :=
  InnerProductSpace.ofCore _

lemma discTestSpace_inner_def {n : ℕ} (f g : DiscTestSpace n) :
    inner ℂ f g = (latticeStep n : ℂ) * ∑ k : FiniteLattice n, g k * conj (f k) := rfl

/-- Restriction map `Φ₁(∞) → Φ₁(n)` sending `φ` to `k ↦ φ (latticeCoord n k)`. -/
noncomputable def restrictToDisc (n : ℕ) : testSubmodule 1 →ₗ[ℂ] DiscTestSpace n where
  toFun φ := ⟨fun k ↦ φ.1 (fun _ ↦ latticeCoord n k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrictToDisc_apply {n : ℕ} (φ : testSubmodule 1) (k : FiniteLattice n) :
    restrictToDisc n φ k = φ.1 (fun _ ↦ latticeCoord n k) := rfl

end Papers.arxiv_2511_01900
