module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng You, "Approximate Synchronization
   of Memristive Hopfield Neural Networks", arXiv:2506.23279, https://arxiv.org/abs/2506.23279.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2506_23279.HebbianDefs

import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Closed-Ball Local Lipschitz Estimate for the mHHNN Vector Field

This module proves closed-ball local Lipschitz continuity for the memristive Hopfield–Hebbian
neural network (mHHNN) vector field `MHHNNParams.field` (`\eqref{Heq}`–`\eqref{Ast}`) from
Yuncheng You, *Approximate Synchronization of Memristive Hopfield Neural Networks*
(`arXiv:2506.23279v1`):

- `MHHNNParams.exists_lipschitzOnWith_field_closedBall`: closed-ball `LipschitzOnWith` bound for
  `p.field` on `Metric.closedBall (0 : MHHNNState m) R` for every `R ≥ 0`.
-/

public section

namespace Papers.arxiv_2506_23279

namespace MHHNNParams

open Filter Finset Metric Real Set
open scoped NNReal Topology

variable {m : ℕ} (p : MHHNNParams m)

private noncomputable def aMax : ℝ := Finset.univ.sup' p.univ_nonempty p.a

private lemma a_le_aMax (i : Fin m) : p.a i ≤ p.aMax :=
  Finset.le_sup' p.a (Finset.mem_univ i)

private lemma aMax_nonneg : 0 ≤ p.aMax :=
  (p.a_pos p.firstNeuron).le.trans (p.a_le_aMax p.firstNeuron)

private noncomputable def cMax : ℝ :=
  Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
    fun ij : Fin m × Fin m ↦ p.c ij.1 ij.2

private lemma c_le_cMax (i j : Fin m) : p.c i j ≤ p.cMax :=
  Finset.le_sup' (fun ij : Fin m × Fin m ↦ p.c ij.1 ij.2) (Finset.mem_univ (i, j))

private lemma cMax_nonneg : 0 ≤ p.cMax :=
  (p.c_pos p.firstNeuron p.firstNeuron).le.trans (p.c_le_cMax p.firstNeuron p.firstNeuron)

private lemma abs_f_hebbianPotential_sub_le {R : ℝ}
    {Lf : Fin m → ℝ≥0} (hLf : ∀ j, LipschitzOnWith (Lf j) (p.f j) (Metric.closedBall 0 R))
    {LfMax : ℝ} (hLfMax : ∀ j, (Lf j : ℝ) ≤ LfMax)
    {x y : MHHNNState m} (hx : x ∈ Metric.closedBall (0 : MHHNNState m) R)
    (hy : y ∈ Metric.closedBall (0 : MHHNNState m) R) (j : Fin m) :
    |p.f j (hebbianPotential x j) - p.f j (hebbianPotential y j)| ≤ LfMax * ‖x - y‖ := by
  have hLfMax_nonneg : 0 ≤ LfMax := (Lf p.firstNeuron).2.trans (hLfMax p.firstNeuron)
  have hmx : hebbianPotential x j ∈ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact abs_hebbianPotential_le_of_mem_closedBall hx j
  have hmy : hebbianPotential y j ∈ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact abs_hebbianPotential_le_of_mem_closedBall hy j
  have hd := (hLf j).dist_le_mul _ hmx _ hmy
  rw [Real.dist_eq, Real.dist_eq] at hd
  have hxj : |hebbianPotential x j - hebbianPotential y j| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y) (Sum.inl j)
  exact hd.trans (mul_le_mul (hLfMax j) hxj (abs_nonneg _) hLfMax_nonneg)

private lemma abs_synapticSum_sub_le {R : ℝ} (hR : 0 ≤ R)
    {Lf : Fin m → ℝ≥0} (hLf : ∀ j, LipschitzOnWith (Lf j) (p.f j) (Metric.closedBall 0 R))
    {LfMax : ℝ} (hLfMax : ∀ j, (Lf j : ℝ) ≤ LfMax)
    {x y : MHHNNState m} (hx : x ∈ Metric.closedBall (0 : MHHNNState m) R)
    (hy : y ∈ Metric.closedBall (0 : MHHNNState m) R) (i : Fin m) :
    |(∑ j : Fin m, hebbianWeight x i j * p.f j (hebbianPotential x j)) -
        (∑ j : Fin m, hebbianWeight y i j * p.f j (hebbianPotential y j))| ≤
      (m : ℝ) * (p.beta + R * LfMax) * ‖x - y‖ := by
  have hyw : ∀ j, |hebbianWeight y i j| ≤ R :=
    fun j ↦ abs_hebbianWeight_le_of_mem_closedBall hy i j
  have hcoord : ∀ idx : Fin m ⊕ (Fin m × Fin m) ⊕ Unit, |x idx - y idx| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      |hebbianWeight x i j * p.f j (hebbianPotential x j) -
        hebbianWeight y i j * p.f j (hebbianPotential y j)| ≤
        (p.beta + R * LfMax) * ‖x - y‖ := by
    intro j _
    have hid :
        hebbianWeight x i j * p.f j (hebbianPotential x j) -
          hebbianWeight y i j * p.f j (hebbianPotential y j) =
        (hebbianWeight x i j - hebbianWeight y i j) * p.f j (hebbianPotential x j) +
          hebbianWeight y i j *
            (p.f j (hebbianPotential x j) - p.f j (hebbianPotential y j)) := by ring
    rw [hid]
    have hpart1 :
        |(hebbianWeight x i j - hebbianWeight y i j) * p.f j (hebbianPotential x j)| ≤
          p.beta * ‖x - y‖ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (p.abs_f_le j _) (hcoord (Sum.inr (Sum.inl (i, j))))
        (abs_nonneg _) p.beta_pos.le
    have hpart2 :
        |hebbianWeight y i j *
          (p.f j (hebbianPotential x j) - p.f j (hebbianPotential y j))| ≤
          R * LfMax * ‖x - y‖ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hyw j) (p.abs_f_hebbianPotential_sub_le hLf hLfMax hx hy j)
        (abs_nonneg _) hR
    calc |_ + _|
      _ ≤ |_| + |_| := abs_add_le _ _
      _ ≤ p.beta * ‖x - y‖ + R * LfMax * ‖x - y‖ := add_le_add hpart1 hpart2
      _ = (p.beta + R * LfMax) * ‖x - y‖ := by ring
  calc ∑ j : Fin m,
          |hebbianWeight x i j * p.f j (hebbianPotential x j) -
            hebbianWeight y i j * p.f j (hebbianPotential y j)|
    _ ≤ ∑ _j : Fin m, (p.beta + R * LfMax) * ‖x - y‖ := Finset.sum_le_sum hterm
    _ = (m : ℝ) * (p.beta + R * LfMax) * ‖x - y‖ := by simp [mul_assoc]

private lemma abs_hebbianWindow_term_sub_le {R : ℝ} (hR : 0 ≤ R)
    {x y : MHHNNState m} (hx : x ∈ Metric.closedBall (0 : MHHNNState m) R)
    (hy : y ∈ Metric.closedBall (0 : MHHNNState m) R) (i : Fin m) :
    |p.k * hebbianWindow (p.eta i) (hebbianMemductance x) * hebbianPotential x i -
        p.k * hebbianWindow (p.eta i) (hebbianMemductance y) * hebbianPotential y i| ≤
      p.k * (p.etaMax * R + R ^ 2 + (p.etaMax + 2 * R) * R) * ‖x - y‖ := by
  have hxr : |hebbianMemductance x| ≤ R := abs_hebbianMemductance_le_of_mem_closedBall hx
  have hyr : |hebbianMemductance y| ≤ R := abs_hebbianMemductance_le_of_mem_closedBall hy
  have hyui : |hebbianPotential y i| ≤ R := abs_hebbianPotential_le_of_mem_closedBall hy i
  have hxi_le : |hebbianPotential x i - hebbianPotential y i| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y) (Sum.inl i)
  have hrho_le : |hebbianMemductance x - hebbianMemductance y| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y) (Sum.inr (Sum.inr ()))
  have hid :
      p.k * hebbianWindow (p.eta i) (hebbianMemductance x) * hebbianPotential x i -
        p.k * hebbianWindow (p.eta i) (hebbianMemductance y) * hebbianPotential y i =
      p.k * (hebbianMemductance x * (p.eta i - hebbianMemductance x) *
          (hebbianPotential x i - hebbianPotential y i) +
        (p.eta i - (hebbianMemductance x + hebbianMemductance y)) *
          (hebbianMemductance x - hebbianMemductance y) * hebbianPotential y i) := by
    simp only [hebbianWindow_apply]; ring
  rw [hid, abs_mul, abs_of_pos p.k_pos]
  have hetai : p.eta i ≤ p.etaMax := p.eta_le_etaMax i
  have hetaMax_nonneg : 0 ≤ p.etaMax := p.etaMax_pos.le
  have hwin_b : |hebbianMemductance x * (p.eta i - hebbianMemductance x)| ≤
      p.etaMax * R + R ^ 2 := by
    rw [abs_mul]
    have hsub_b : |p.eta i - hebbianMemductance x| ≤ p.etaMax + R := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (p.eta_pos i)]
      exact add_le_add hetai hxr
    calc |hebbianMemductance x| * |p.eta i - hebbianMemductance x|
      _ ≤ R * (p.etaMax + R) := mul_le_mul hxr hsub_b (abs_nonneg _) hR
      _ = p.etaMax * R + R ^ 2 := by ring
  have hdiff_b :
      |(p.eta i - (hebbianMemductance x + hebbianMemductance y)) *
          (hebbianMemductance x - hebbianMemductance y) * hebbianPotential y i| ≤
        (p.etaMax + 2 * R) * R * ‖x - y‖ := by
    rw [abs_mul, abs_mul]
    have hfac1 : |p.eta i - (hebbianMemductance x + hebbianMemductance y)| ≤
        p.etaMax + 2 * R := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (p.eta_pos i)]
      linarith [abs_add_le (hebbianMemductance x) (hebbianMemductance y)]
    have hprod12 :
        |p.eta i - (hebbianMemductance x + hebbianMemductance y)| *
            |hebbianMemductance x - hebbianMemductance y| * |hebbianPotential y i| ≤
          (p.etaMax + 2 * R) * ‖x - y‖ * R := by
      gcongr
    linarith
  have hinner :
      |hebbianMemductance x * (p.eta i - hebbianMemductance x) *
          (hebbianPotential x i - hebbianPotential y i) +
        (p.eta i - (hebbianMemductance x + hebbianMemductance y)) *
          (hebbianMemductance x - hebbianMemductance y) * hebbianPotential y i| ≤
        (p.etaMax * R + R ^ 2 + (p.etaMax + 2 * R) * R) * ‖x - y‖ := by
    calc |_ + _|
      _ ≤ |_| + |_| := abs_add_le _ _
      _ ≤ (p.etaMax * R + R ^ 2) * ‖x - y‖ + (p.etaMax + 2 * R) * R * ‖x - y‖ := by
          rw [abs_mul]
          exact add_le_add
            (mul_le_mul hwin_b hxi_le (abs_nonneg _) (by positivity)) hdiff_b
      _ = (p.etaMax * R + R ^ 2 + (p.etaMax + 2 * R) * R) * ‖x - y‖ := by ring
  calc p.k *
          |hebbianMemductance x * (p.eta i - hebbianMemductance x) *
              (hebbianPotential x i - hebbianPotential y i) +
            (p.eta i - (hebbianMemductance x + hebbianMemductance y)) *
              (hebbianMemductance x - hebbianMemductance y) * hebbianPotential y i|
    _ ≤ p.k * ((p.etaMax * R + R ^ 2 + (p.etaMax + 2 * R) * R) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hinner p.k_pos.le
    _ = p.k * (p.etaMax * R + R ^ 2 + (p.etaMax + 2 * R) * R) * ‖x - y‖ := by ring

private lemma abs_linearCoupling_sub_le (x y : MHHNNState m) (i : Fin m) :
    |p.P * (∑ j : Fin m, (hebbianPotential x i - hebbianPotential x j)) -
        p.P * (∑ j : Fin m, (hebbianPotential y i - hebbianPotential y j))| ≤
      2 * (m : ℝ) * p.P * ‖x - y‖ := by
  have hcoord : ∀ idx : Fin m ⊕ (Fin m × Fin m) ⊕ Unit, |x idx - y idx| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y)
  have hxi_le : |hebbianPotential x i - hebbianPotential y i| ≤ ‖x - y‖ := hcoord (Sum.inl i)
  have hid :
      p.P * (∑ j : Fin m, (hebbianPotential x i - hebbianPotential x j)) -
        p.P * (∑ j : Fin m, (hebbianPotential y i - hebbianPotential y j)) =
      p.P * ∑ j : Fin m, ((hebbianPotential x i - hebbianPotential y i) -
        (hebbianPotential x j - hebbianPotential y j)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (p.P * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  rw [hid, abs_mul, abs_of_pos p.P_pos]
  have hinner :
      |∑ j : Fin m, ((hebbianPotential x i - hebbianPotential y i) -
        (hebbianPotential x j - hebbianPotential y j))| ≤
        2 * (m : ℝ) * ‖x - y‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin m,
            |(hebbianPotential x i - hebbianPotential y i) -
              (hebbianPotential x j - hebbianPotential y j)|
      _ ≤ ∑ _j : Fin m, 2 * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ by
          have hxj_le : |hebbianPotential x j - hebbianPotential y j| ≤ ‖x - y‖ :=
            hcoord (Sum.inl j)
          linarith [abs_sub (hebbianPotential x i - hebbianPotential y i)
            (hebbianPotential x j - hebbianPotential y j)]
      _ = 2 * (m : ℝ) * ‖x - y‖ := by simp [mul_assoc, mul_comm]
  calc p.P *
          |∑ j : Fin m, ((hebbianPotential x i - hebbianPotential y i) -
            (hebbianPotential x j - hebbianPotential y j))|
    _ ≤ p.P * (2 * (m : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left hinner p.P_pos.le
    _ = 2 * (m : ℝ) * p.P * ‖x - y‖ := by ring

private lemma abs_hebbianPotential_field_sub_le {R : ℝ} (hR : 0 ≤ R)
    {Lf : Fin m → ℝ≥0} (hLf : ∀ j, LipschitzOnWith (Lf j) (p.f j) (Metric.closedBall 0 R))
    {LfMax : ℝ} (hLfMax : ∀ j, (Lf j : ℝ) ≤ LfMax)
    {x y : MHHNNState m} (hx : x ∈ Metric.closedBall (0 : MHHNNState m) R)
    (hy : y ∈ Metric.closedBall (0 : MHHNNState m) R) (i : Fin m) :
    |hebbianPotential (p.field x) i - hebbianPotential (p.field y) i| ≤
      (p.aMax + (m : ℝ) * (p.beta + R * LfMax) +
        p.k * (p.etaMax * R + R ^ 2 + (p.etaMax + 2 * R) * R) +
        2 * (m : ℝ) * p.P) * ‖x - y‖ := by
  have hxi_le : |hebbianPotential x i - hebbianPotential y i| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y) (Sum.inl i)
  have ht1 : |-p.a i * hebbianPotential x i - -p.a i * hebbianPotential y i| ≤
      p.aMax * ‖x - y‖ := by
    have heq : -p.a i * hebbianPotential x i - -p.a i * hebbianPotential y i =
        -p.a i * (hebbianPotential x i - hebbianPotential y i) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (p.a_pos i)]
    exact mul_le_mul (p.a_le_aMax i) hxi_le (abs_nonneg _) p.aMax_nonneg
  have ht2 := p.abs_synapticSum_sub_le hR hLf hLfMax hx hy i
  have ht3 := p.abs_hebbianWindow_term_sub_le hR hx hy i
  have ht4 := p.abs_linearCoupling_sub_le x y i
  have hsplit : hebbianPotential (p.field x) i - hebbianPotential (p.field y) i =
      (-p.a i * hebbianPotential x i - -p.a i * hebbianPotential y i) +
      ((∑ j : Fin m, hebbianWeight x i j * p.f j (hebbianPotential x j)) -
        (∑ j : Fin m, hebbianWeight y i j * p.f j (hebbianPotential y j))) +
      (p.k * hebbianWindow (p.eta i) (hebbianMemductance x) * hebbianPotential x i -
        p.k * hebbianWindow (p.eta i) (hebbianMemductance y) * hebbianPotential y i) -
      (p.P * (∑ j : Fin m, (hebbianPotential x i - hebbianPotential x j)) -
        p.P * (∑ j : Fin m, (hebbianPotential y i - hebbianPotential y j))) := by
    simp only [hebbianPotential_field]; ring
  rw [hsplit]
  have habs := abs_sub
    ((-p.a i * hebbianPotential x i - -p.a i * hebbianPotential y i) +
      ((∑ j : Fin m, hebbianWeight x i j * p.f j (hebbianPotential x j)) -
        (∑ j : Fin m, hebbianWeight y i j * p.f j (hebbianPotential y j))) +
      (p.k * hebbianWindow (p.eta i) (hebbianMemductance x) * hebbianPotential x i -
        p.k * hebbianWindow (p.eta i) (hebbianMemductance y) * hebbianPotential y i))
    (p.P * (∑ j : Fin m, (hebbianPotential x i - hebbianPotential x j)) -
      p.P * (∑ j : Fin m, (hebbianPotential y i - hebbianPotential y j)))
  have habs2 := abs_add_le
    ((-p.a i * hebbianPotential x i - -p.a i * hebbianPotential y i) +
      ((∑ j : Fin m, hebbianWeight x i j * p.f j (hebbianPotential x j)) -
        (∑ j : Fin m, hebbianWeight y i j * p.f j (hebbianPotential y j))))
    (p.k * hebbianWindow (p.eta i) (hebbianMemductance x) * hebbianPotential x i -
      p.k * hebbianWindow (p.eta i) (hebbianMemductance y) * hebbianPotential y i)
  have habs3 := abs_add_le
    (-p.a i * hebbianPotential x i - -p.a i * hebbianPotential y i)
    ((∑ j : Fin m, hebbianWeight x i j * p.f j (hebbianPotential x j)) -
      (∑ j : Fin m, hebbianWeight y i j * p.f j (hebbianPotential y j)))
  linarith

private lemma abs_hebbianWeight_field_sub_le {R : ℝ}
    {Lf : Fin m → ℝ≥0} (hLf : ∀ j, LipschitzOnWith (Lf j) (p.f j) (Metric.closedBall 0 R))
    {LfMax : ℝ} (hLfMax : ∀ j, (Lf j : ℝ) ≤ LfMax)
    {x y : MHHNNState m} (hx : x ∈ Metric.closedBall (0 : MHHNNState m) R)
    (hy : y ∈ Metric.closedBall (0 : MHHNNState m) R) (i j : Fin m) :
    |hebbianWeight (p.field x) i j - hebbianWeight (p.field y) i j| ≤
      (p.cMax + 2 * p.lamMax * p.beta * LfMax) * ‖x - y‖ := by
  have hLfMax_nonneg : 0 ≤ LfMax := (Lf p.firstNeuron).2.trans (hLfMax p.firstNeuron)
  have hwij_le : |hebbianWeight x i j - hebbianWeight y i j| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y) (Sum.inr (Sum.inl (i, j)))
  have hsplit : hebbianWeight (p.field x) i j - hebbianWeight (p.field y) i j =
      -p.c i j * (hebbianWeight x i j - hebbianWeight y i j) +
        p.lam i j * ((p.f i (hebbianPotential x i) - p.f i (hebbianPotential y i)) *
          p.f j (hebbianPotential x j) +
          p.f i (hebbianPotential y i) *
            (p.f j (hebbianPotential x j) - p.f j (hebbianPotential y j))) := by
    simp only [hebbianWeight_field]; ring
  rw [hsplit]
  have h1 : |-p.c i j * (hebbianWeight x i j - hebbianWeight y i j)| ≤ p.cMax * ‖x - y‖ := by
    rw [abs_mul, abs_neg, abs_of_pos (p.c_pos i j)]
    exact mul_le_mul (p.c_le_cMax i j) hwij_le (abs_nonneg _) p.cMax_nonneg
  have h2 :
      |p.lam i j * ((p.f i (hebbianPotential x i) - p.f i (hebbianPotential y i)) *
          p.f j (hebbianPotential x j) +
          p.f i (hebbianPotential y i) *
            (p.f j (hebbianPotential x j) - p.f j (hebbianPotential y j)))| ≤
        2 * p.lamMax * p.beta * LfMax * ‖x - y‖ := by
    rw [abs_mul]
    have hfi := p.abs_f_hebbianPotential_sub_le hLf hLfMax hx hy i
    have hfj := p.abs_f_hebbianPotential_sub_le hLf hLfMax hx hy j
    have hterm1 :
        |(p.f i (hebbianPotential x i) - p.f i (hebbianPotential y i)) *
          p.f j (hebbianPotential x j)| ≤ LfMax * ‖x - y‖ * p.beta := by
      rw [abs_mul]
      exact mul_le_mul hfi (p.abs_f_le j _) (abs_nonneg _) (by positivity)
    have hterm2 :
        |p.f i (hebbianPotential y i) *
          (p.f j (hebbianPotential x j) - p.f j (hebbianPotential y j))| ≤
          p.beta * (LfMax * ‖x - y‖) := by
      rw [abs_mul]
      exact mul_le_mul (p.abs_f_le i _) hfj (abs_nonneg _) p.beta_pos.le
    have hbr :
        |(p.f i (hebbianPotential x i) - p.f i (hebbianPotential y i)) *
            p.f j (hebbianPotential x j) +
          p.f i (hebbianPotential y i) *
            (p.f j (hebbianPotential x j) - p.f j (hebbianPotential y j))| ≤
          2 * p.beta * LfMax * ‖x - y‖ := by
      calc |_ + _|
        _ ≤ |_| + |_| := abs_add_le _ _
        _ ≤ LfMax * ‖x - y‖ * p.beta + p.beta * (LfMax * ‖x - y‖) := add_le_add hterm1 hterm2
        _ = 2 * p.beta * LfMax * ‖x - y‖ := by ring
    calc |p.lam i j| * |_ + _|
      _ ≤ p.lamMax * (2 * p.beta * LfMax * ‖x - y‖) :=
          mul_le_mul (p.abs_lam_le_lamMax i j) hbr (abs_nonneg _) p.lamMax_nonneg
      _ = 2 * p.lamMax * p.beta * LfMax * ‖x - y‖ := by ring
  calc |_ + _|
    _ ≤ |_| + |_| := abs_add_le _ _
    _ ≤ p.cMax * ‖x - y‖ + 2 * p.lamMax * p.beta * LfMax * ‖x - y‖ := add_le_add h1 h2
    _ = (p.cMax + 2 * p.lamMax * p.beta * LfMax) * ‖x - y‖ := by ring

private lemma abs_hebbianMemductance_field_sub_le (x y : MHHNNState m) :
    |hebbianMemductance (p.field x) - hebbianMemductance (p.field y)| ≤
      ((m : ℝ) * p.gammaMax + p.b) * ‖x - y‖ := by
  have hcoord : ∀ idx : Fin m ⊕ (Fin m × Fin m) ⊕ Unit, |x idx - y idx| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y)
  have hsplit : hebbianMemductance (p.field x) - hebbianMemductance (p.field y) =
      (∑ i : Fin m, p.gamma i * (hebbianPotential x i - hebbianPotential y i)) -
        p.b * (hebbianMemductance x - hebbianMemductance y) := by
    simp only [hebbianMemductance_field]
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [hsplit]
  have h1 : |∑ i : Fin m, p.gamma i * (hebbianPotential x i - hebbianPotential y i)| ≤
      (m : ℝ) * p.gammaMax * ‖x - y‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin m, |p.gamma i * (hebbianPotential x i - hebbianPotential y i)|
      _ ≤ ∑ _i : Fin m, p.gammaMax * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (p.abs_gamma_le_gammaMax i) (hcoord (Sum.inl i))
            (abs_nonneg _) p.gammaMax_nonneg
      _ = (m : ℝ) * p.gammaMax * ‖x - y‖ := by simp [mul_assoc]
  have h2 : |p.b * (hebbianMemductance x - hebbianMemductance y)| ≤ p.b * ‖x - y‖ := by
    rw [abs_mul, abs_of_pos p.b_pos]
    exact mul_le_mul_of_nonneg_left (hcoord (Sum.inr (Sum.inr ()))) p.b_pos.le
  calc |_ - _|
    _ ≤ |_| + |_| := abs_sub _ _
    _ ≤ (m : ℝ) * p.gammaMax * ‖x - y‖ + p.b * ‖x - y‖ := add_le_add h1 h2
    _ = ((m : ℝ) * p.gammaMax + p.b) * ‖x - y‖ := by ring

private lemma exists_lipschitzOnWith_of_coord_bounds {R C₁ C₂ C₃ : ℝ}
    (v : MHHNNState m → MHHNNState m) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hpot : ∀ x ∈ Metric.closedBall (0 : MHHNNState m) R,
      ∀ y ∈ Metric.closedBall (0 : MHHNNState m) R,
      ∀ i : Fin m, |hebbianPotential (v x) i - hebbianPotential (v y) i| ≤ C₁ * ‖x - y‖)
    (hwt : ∀ x ∈ Metric.closedBall (0 : MHHNNState m) R,
      ∀ y ∈ Metric.closedBall (0 : MHHNNState m) R,
      ∀ i j : Fin m, |hebbianWeight (v x) i j - hebbianWeight (v y) i j| ≤ C₂ * ‖x - y‖)
    (hmem : ∀ x ∈ Metric.closedBall (0 : MHHNNState m) R,
      ∀ y ∈ Metric.closedBall (0 : MHHNNState m) R,
      |hebbianMemductance (v x) - hebbianMemductance (v y)| ≤ C₃ * ‖x - y‖) :
    ∃ K : ℝ≥0, LipschitzOnWith K v (Metric.closedBall (0 : MHHNNState m) R) := by
  let K : ℝ≥0 := ⟨(m : ℝ) * C₁ + (m : ℝ) * (m : ℝ) * C₂ + C₃, by positivity⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖v x - v y‖
    _ ≤ ∑ idx : Fin m ⊕ (Fin m × Fin m) ⊕ Unit, |(v x - v y) idx| :=
        euclideanSpace_norm_le_sum_abs (v x - v y)
    _ = (∑ i : Fin m, |hebbianPotential (v x) i - hebbianPotential (v y) i|) +
          (∑ i : Fin m, ∑ j : Fin m,
            |hebbianWeight (v x) i j - hebbianWeight (v y) i j|) +
          |hebbianMemductance (v x) - hebbianMemductance (v y)| := by
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
          PiLp.sub_apply, add_assoc]
        rfl
    _ ≤ (∑ _i : Fin m, C₁ * ‖x - y‖) +
          (∑ _i : Fin m, ∑ _j : Fin m, C₂ * ‖x - y‖) + C₃ * ‖x - y‖ :=
        add_le_add
          (add_le_add (Finset.sum_le_sum fun i _ ↦ hpot x hx y hy i)
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hwt x hx y hy i j))
          (hmem x hx y hy)
    _ = (K : ℝ) * ‖x - y‖ := by
        change (∑ _i : Fin m, C₁ * ‖x - y‖) +
          (∑ _i : Fin m, ∑ _j : Fin m, C₂ * ‖x - y‖) + C₃ * ‖x - y‖ =
          ((m : ℝ) * C₁ + (m : ℝ) * (m : ℝ) * C₂ + C₃) * ‖x - y‖
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `p.field` is Lipschitz on every closed ball `Metric.closedBall (0 : MHHNNState m) R`. -/
lemma exists_lipschitzOnWith_field_closedBall {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K p.field (Metric.closedBall (0 : MHHNNState m) R) := by
  have _ : Nonempty (Fin m) := ⟨p.firstNeuron⟩
  classical
  choose Lf hLf using fun i ↦ p.exists_lipschitzOnWith_f_closedBall i R
  let LfMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ (Lf i : ℝ)
  have hLfMax : ∀ j : Fin m, (Lf j : ℝ) ≤ LfMax :=
    fun j ↦ Finset.le_sup' (fun i : Fin m ↦ (Lf i : ℝ)) (Finset.mem_univ j)
  have hLfMax_nonneg : 0 ≤ LfMax := (Lf p.firstNeuron).2.trans (hLfMax p.firstNeuron)
  let C₁ : ℝ :=
    p.aMax + (m : ℝ) * (p.beta + R * LfMax) +
      p.k * (p.etaMax * R + R ^ 2 + (p.etaMax + 2 * R) * R) + 2 * (m : ℝ) * p.P
  let C₂ : ℝ := p.cMax + 2 * p.lamMax * p.beta * LfMax
  let C₃ : ℝ := (m : ℝ) * p.gammaMax + p.b
  have hC₁ : 0 ≤ C₁ := by
    have := p.aMax_nonneg; have := p.beta_pos.le; have := p.k_pos.le
    have := p.etaMax_pos.le; have := p.P_pos.le
    positivity
  have hC₂ : 0 ≤ C₂ := by
    have := p.cMax_nonneg; have := p.lamMax_nonneg; have := p.beta_pos.le
    positivity
  have hC₃ : 0 ≤ C₃ := by
    have := p.gammaMax_nonneg; have := p.b_pos.le
    positivity
  exact exists_lipschitzOnWith_of_coord_bounds p.field hC₁ hC₂ hC₃
    (fun _ hx _ hy i ↦ p.abs_hebbianPotential_field_sub_le hR hLf hLfMax hx hy i)
    (fun _ hx _ hy i j ↦ p.abs_hebbianWeight_field_sub_le hLf hLfMax hx hy i j)
    (fun x _ y _ ↦ p.abs_hebbianMemductance_field_sub_le x y)

end MHHNNParams

end Papers.arxiv_2506_23279
