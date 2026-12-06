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

public import «Papers».arxiv_2506_23279.Defs

import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Closed-Ball Local Lipschitz Estimates for mHNN Vector Fields

This module proves closed-ball local Lipschitz continuity for the memristive Hopfield neural
network vector fields `MHNNParams.field` (`\eqref{pb}`–`\eqref{opf}`) and
`MHNNParams.linearCouplingField` (`\eqref{wP}`) from Yuncheng You, *Approximate Synchronization of
Memristive Hopfield Neural Networks* (`arXiv:2506.23279v1`):

1. `MHNNParams.exists_lipschitzOnWith_field_closedBall`: closed-ball `LipschitzOnWith` bound for
   `p.field` on `Metric.closedBall (0 : MHNNState m) R` for every `R ≥ 0`.
2. `MHNNParams.exists_lipschitzOnWith_linearCouplingField_closedBall`: closed-ball
   `LipschitzOnWith` bound for `p.linearCouplingField` on `Metric.closedBall (0 : MHNNState m) R`
   for every `R ≥ 0`.
-/

public section

open Filter Finset Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2506_23279.MHNNParams

variable {m : ℕ} (p : MHNNParams m)

private noncomputable def aMax : ℝ := Finset.univ.sup' p.univ_nonempty p.a

private lemma a_le_aMax (i : Fin m) : p.a i ≤ p.aMax :=
  Finset.le_sup' p.a (Finset.mem_univ i)

private lemma aMax_nonneg : 0 ≤ p.aMax :=
  (p.a_pos p.firstNeuron).le.trans (p.a_le_aMax p.firstNeuron)

private noncomputable def etaMax : ℝ := Finset.univ.sup' p.univ_nonempty p.eta

private lemma eta_le_etaMax (i : Fin m) : p.eta i ≤ p.etaMax :=
  Finset.le_sup' p.eta (Finset.mem_univ i)

private lemma etaMax_nonneg : 0 ≤ p.etaMax :=
  (p.eta_pos p.firstNeuron).le.trans (p.eta_le_etaMax p.firstNeuron)

private lemma abs_memductance_field_sub_le (x y : MHNNState m) :
    |((∑ i : Fin m, p.gamma i * neuronPotential x i) - p.b * memductance x) -
      ((∑ i : Fin m, p.gamma i * neuronPotential y i) - p.b * memductance y)| ≤
      ((m : ℝ) * p.gammaMax + p.b) * ‖x - y‖ := by
  have hcoord : ∀ idx : Fin m ⊕ Unit, |x idx - y idx| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y)
  have hsplit :
      ((∑ i : Fin m, p.gamma i * neuronPotential x i) - p.b * memductance x) -
        ((∑ i : Fin m, p.gamma i * neuronPotential y i) - p.b * memductance y) =
      (∑ i : Fin m, p.gamma i * (neuronPotential x i - neuronPotential y i)) -
        p.b * (memductance x - memductance y) := by
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [hsplit]
  have h1 : |∑ i : Fin m, p.gamma i * (neuronPotential x i - neuronPotential y i)| ≤
      (m : ℝ) * p.gammaMax * ‖x - y‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin m, |p.gamma i * (neuronPotential x i - neuronPotential y i)|
      _ ≤ ∑ _i : Fin m, p.gammaMax * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (p.abs_gamma_le_gammaMax i) (hcoord (Sum.inl i)) (abs_nonneg _)
          p.gammaMax_nonneg
      _ = (m : ℝ) * p.gammaMax * ‖x - y‖ := by simp [mul_assoc]
  have h2 : |p.b * (memductance x - memductance y)| ≤ p.b * ‖x - y‖ := by
    rw [abs_mul, abs_of_pos p.b_pos]
    exact mul_le_mul_of_nonneg_left (hcoord (Sum.inr ())) p.b_pos.le
  calc |(∑ i : Fin m, p.gamma i * (neuronPotential x i - neuronPotential y i)) -
          p.b * (memductance x - memductance y)|
    _ ≤ |∑ i : Fin m, p.gamma i * (neuronPotential x i - neuronPotential y i)| +
          |p.b * (memductance x - memductance y)| := abs_sub _ _
    _ ≤ (m : ℝ) * p.gammaMax * ‖x - y‖ + p.b * ‖x - y‖ := add_le_add h1 h2
    _ = ((m : ℝ) * p.gammaMax + p.b) * ‖x - y‖ := by ring

private lemma abs_baseNeuron_sub_le {R : ℝ} (hR : 0 ≤ R)
    {Lf : Fin m → ℝ≥0} (hLf : ∀ j, LipschitzOnWith (Lf j) (p.f j) (Metric.closedBall 0 R))
    {LfMax : ℝ} (hLfMax : ∀ j, (Lf j : ℝ) ≤ LfMax)
    {x y : MHNNState m} (hx : x ∈ Metric.closedBall (0 : MHNNState m) R)
    (hy : y ∈ Metric.closedBall (0 : MHNNState m) R) (i : Fin m) :
    |(-p.a i * neuronPotential x i +
        (∑ j : Fin m, p.w i j * p.f j (neuronPotential x j)) +
        p.k * memristorWindow (p.eta i) (memductance x) * neuronPotential x i + p.J i) -
      (-p.a i * neuronPotential y i +
        (∑ j : Fin m, p.w i j * p.f j (neuronPotential y j)) +
        p.k * memristorWindow (p.eta i) (memductance y) * neuronPotential y i + p.J i)| ≤
      (p.aMax + (m : ℝ) * p.wMax * LfMax + p.k * (1 + 3 * p.etaMax * R ^ 2)) * ‖x - y‖ := by
  have hxu : ∀ j, |neuronPotential x j| ≤ R := abs_neuronPotential_le_of_mem_closedBall hx
  have hyu : ∀ j, |neuronPotential y j| ≤ R := abs_neuronPotential_le_of_mem_closedBall hy
  have hxr : |memductance x| ≤ R := abs_memductance_le_of_mem_closedBall hx
  have hyr : |memductance y| ≤ R := abs_memductance_le_of_mem_closedBall hy
  have hcoord : ∀ idx : Fin m ⊕ Unit, |x idx - y idx| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y)
  have hxi_le : |neuronPotential x i - neuronPotential y i| ≤ ‖x - y‖ := hcoord (Sum.inl i)
  have hrho_le : |memductance x - memductance y| ≤ ‖x - y‖ := hcoord (Sum.inr ())
  have hLfMax_nonneg : 0 ≤ LfMax := (Lf p.firstNeuron).2.trans (hLfMax p.firstNeuron)
  have ht1 : |-p.a i * neuronPotential x i - -p.a i * neuronPotential y i| ≤
      p.aMax * ‖x - y‖ := by
    have heq : -p.a i * neuronPotential x i - -p.a i * neuronPotential y i =
        -p.a i * (neuronPotential x i - neuronPotential y i) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (p.a_pos i)]
    exact mul_le_mul (p.a_le_aMax i) hxi_le (abs_nonneg _) p.aMax_nonneg
  have ht2 : |(∑ j : Fin m, p.w i j * p.f j (neuronPotential x j)) -
      (∑ j : Fin m, p.w i j * p.f j (neuronPotential y j))| ≤
      (m : ℝ) * p.wMax * LfMax * ‖x - y‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        |p.w i j * p.f j (neuronPotential x j) - p.w i j * p.f j (neuronPotential y j)| ≤
          p.wMax * LfMax * ‖x - y‖ := by
      intro j _
      have hmx : neuronPotential x j ∈ Metric.closedBall (0 : ℝ) R := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hxu j
      have hmy : neuronPotential y j ∈ Metric.closedBall (0 : ℝ) R := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hyu j
      have hd := (hLf j).dist_le_mul _ hmx _ hmy
      rw [Real.dist_eq, Real.dist_eq] at hd
      have hfj : |p.f j (neuronPotential x j) - p.f j (neuronPotential y j)| ≤
          LfMax * ‖x - y‖ :=
        hd.trans (mul_le_mul (hLfMax j) (hcoord (Sum.inl j)) (abs_nonneg _) hLfMax_nonneg)
      rw [← mul_sub, abs_mul]
      calc |p.w i j| * |p.f j (neuronPotential x j) - p.f j (neuronPotential y j)|
        _ ≤ p.wMax * (LfMax * ‖x - y‖) :=
          mul_le_mul (p.abs_w_le_wMax i j) hfj (abs_nonneg _) p.wMax_nonneg
        _ = p.wMax * LfMax * ‖x - y‖ := by ring
    calc ∑ j : Fin m, |p.w i j * p.f j (neuronPotential x j) -
            p.w i j * p.f j (neuronPotential y j)|
      _ ≤ ∑ _j : Fin m, p.wMax * LfMax * ‖x - y‖ := Finset.sum_le_sum hterm
      _ = (m : ℝ) * p.wMax * LfMax * ‖x - y‖ := by simp [mul_assoc]
  have ht3 : |p.k * memristorWindow (p.eta i) (memductance x) * neuronPotential x i -
      p.k * memristorWindow (p.eta i) (memductance y) * neuronPotential y i| ≤
      p.k * (1 + 3 * p.etaMax * R ^ 2) * ‖x - y‖ := by
    have hid :
        p.k * memristorWindow (p.eta i) (memductance x) * neuronPotential x i -
          p.k * memristorWindow (p.eta i) (memductance y) * neuronPotential y i =
        p.k * ((1 - p.eta i * (memductance x) ^ 2) * (neuronPotential x i - neuronPotential y i) -
          p.eta i * (memductance x + memductance y) * neuronPotential y i *
            (memductance x - memductance y)) := by
      simp only [memristorWindow_apply]; ring
    rw [hid, abs_mul, abs_of_pos p.k_pos]
    have hetaMax_nonneg : 0 ≤ p.etaMax := p.etaMax_nonneg
    have h1 : |(1 - p.eta i * (memductance x) ^ 2) *
        (neuronPotential x i - neuronPotential y i)| ≤
        (1 + p.etaMax * R ^ 2) * ‖x - y‖ := by
      rw [abs_mul]
      have hfac : |1 - p.eta i * (memductance x) ^ 2| ≤ 1 + p.etaMax * R ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_one, abs_mul, abs_of_pos (p.eta_pos i), abs_pow]
        have hsq : |memductance x| ^ 2 ≤ R ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hR])
        have hetai : p.eta i ≤ p.etaMax := p.eta_le_etaMax i
        nlinarith [sq_nonneg R]
      exact mul_le_mul hfac hxi_le (abs_nonneg _) (by positivity)
    have h2 : |p.eta i * (memductance x + memductance y) * neuronPotential y i *
        (memductance x - memductance y)| ≤ (2 * p.etaMax * R ^ 2) * ‖x - y‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (p.eta_pos i)]
      have hyui : |neuronPotential y i| ≤ R := hyu i
      have hsum_r : |memductance x + memductance y| ≤ 2 * R := by
        linarith [abs_add_le (memductance x) (memductance y)]
      have hetai : p.eta i ≤ p.etaMax := p.eta_le_etaMax i
      have hprod : p.eta i * |memductance x + memductance y| * |neuronPotential y i| ≤
          2 * p.etaMax * R ^ 2 := by
        have hle : p.eta i * |memductance x + memductance y| * |neuronPotential y i| ≤
            p.etaMax * (2 * R) * R := by
          gcongr
        linarith
      exact mul_le_mul hprod hrho_le (abs_nonneg _) (by positivity)
    have hinner :
        |(1 - p.eta i * (memductance x) ^ 2) * (neuronPotential x i - neuronPotential y i) -
          p.eta i * (memductance x + memductance y) * neuronPotential y i *
            (memductance x - memductance y)| ≤
        (1 + 3 * p.etaMax * R ^ 2) * ‖x - y‖ := by
      calc |_ - _|
        _ ≤ |_| + |_| := abs_sub _ _
        _ ≤ (1 + p.etaMax * R ^ 2) * ‖x - y‖ + (2 * p.etaMax * R ^ 2) * ‖x - y‖ :=
            add_le_add h1 h2
        _ = (1 + 3 * p.etaMax * R ^ 2) * ‖x - y‖ := by ring
    calc p.k *
            |(1 - p.eta i * (memductance x) ^ 2) * (neuronPotential x i - neuronPotential y i) -
              p.eta i * (memductance x + memductance y) * neuronPotential y i *
                (memductance x - memductance y)|
      _ ≤ p.k * ((1 + 3 * p.etaMax * R ^ 2) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hinner p.k_pos.le
      _ = p.k * (1 + 3 * p.etaMax * R ^ 2) * ‖x - y‖ := by ring
  have hsplit :
      (-p.a i * neuronPotential x i +
          (∑ j : Fin m, p.w i j * p.f j (neuronPotential x j)) +
          p.k * memristorWindow (p.eta i) (memductance x) * neuronPotential x i + p.J i) -
        (-p.a i * neuronPotential y i +
          (∑ j : Fin m, p.w i j * p.f j (neuronPotential y j)) +
          p.k * memristorWindow (p.eta i) (memductance y) * neuronPotential y i + p.J i) =
      (-p.a i * neuronPotential x i - -p.a i * neuronPotential y i) +
        ((∑ j : Fin m, p.w i j * p.f j (neuronPotential x j)) -
          (∑ j : Fin m, p.w i j * p.f j (neuronPotential y j))) +
        (p.k * memristorWindow (p.eta i) (memductance x) * neuronPotential x i -
          p.k * memristorWindow (p.eta i) (memductance y) * neuronPotential y i) := by
    ring
  rw [hsplit]
  have habs12 :
      |(-p.a i * neuronPotential x i - -p.a i * neuronPotential y i) +
        ((∑ j : Fin m, p.w i j * p.f j (neuronPotential x j)) -
          (∑ j : Fin m, p.w i j * p.f j (neuronPotential y j)))| ≤
      (p.aMax + (m : ℝ) * p.wMax * LfMax) * ‖x - y‖ := by
    refine (abs_add_le _ _).trans ?_
    linarith [ht1, ht2]
  have habs123 :
      |(-p.a i * neuronPotential x i - -p.a i * neuronPotential y i) +
        ((∑ j : Fin m, p.w i j * p.f j (neuronPotential x j)) -
          (∑ j : Fin m, p.w i j * p.f j (neuronPotential y j))) +
        (p.k * memristorWindow (p.eta i) (memductance x) * neuronPotential x i -
          p.k * memristorWindow (p.eta i) (memductance y) * neuronPotential y i)| ≤
      (p.aMax + (m : ℝ) * p.wMax * LfMax + p.k * (1 + 3 * p.etaMax * R ^ 2)) * ‖x - y‖ := by
    refine (abs_add_le _ _).trans ?_
    linarith [habs12, ht3]
  exact habs123

private lemma abs_sigmoidCoupling_sub_le {R : ℝ} (hR : 0 ≤ R)
    {x y : MHNNState m} (hy : y ∈ Metric.closedBall (0 : MHNNState m) R) (i : Fin m) :
    |p.P * neuronPotential x i * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential x j)) -
      p.P * neuronPotential y i * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential y j))| ≤
      p.P * (m : ℝ) * (1 + R * p.r) * ‖x - y‖ := by
  have hyu : ∀ j, |neuronPotential y j| ≤ R := abs_neuronPotential_le_of_mem_closedBall hy
  have hcoord : ∀ idx : Fin m ⊕ Unit, |x idx - y idx| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y)
  have hid :
      p.P * neuronPotential x i * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential x j)) -
        p.P * neuronPotential y i * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential y j)) =
      p.P * ((neuronPotential x i - neuronPotential y i) *
          (∑ j : Fin m, sigmoid p.r p.V (neuronPotential x j)) +
        neuronPotential y i *
          ∑ j : Fin m, (sigmoid p.r p.V (neuronPotential x j) -
            sigmoid p.r p.V (neuronPotential y j))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hid, abs_mul, abs_of_pos p.P_pos]
  have hsig_sum : |∑ j : Fin m, sigmoid p.r p.V (neuronPotential x j)| ≤ (m : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin m, |sigmoid p.r p.V (neuronPotential x j)|
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_of_pos (sigmoid_pos _ _ _)]; exact (sigmoid_lt_one _ _ _).le
      _ = (m : ℝ) := by simp
  have hsig_diff : |∑ j : Fin m, (sigmoid p.r p.V (neuronPotential x j) -
      sigmoid p.r p.V (neuronPotential y j))| ≤ (m : ℝ) * p.r * ‖x - y‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hlip := lipschitzWith_sigmoid p.r p.V
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        |sigmoid p.r p.V (neuronPotential x j) - sigmoid p.r p.V (neuronPotential y j)| ≤
          p.r * ‖x - y‖ := by
      intro j _
      have hd := hlip.dist_le_mul (neuronPotential x j) (neuronPotential y j)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal |p.r| (abs_nonneg p.r),
        abs_of_pos p.r_pos] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (hcoord (Sum.inl j)) p.r_pos.le)
    calc ∑ j : Fin m, |sigmoid p.r p.V (neuronPotential x j) -
            sigmoid p.r p.V (neuronPotential y j)|
      _ ≤ ∑ _j : Fin m, p.r * ‖x - y‖ := Finset.sum_le_sum hterm
      _ = (m : ℝ) * p.r * ‖x - y‖ := by simp [mul_assoc]
  have hpart1 : |(neuronPotential x i - neuronPotential y i) *
      (∑ j : Fin m, sigmoid p.r p.V (neuronPotential x j))| ≤ (m : ℝ) * ‖x - y‖ := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hsig_sum (hcoord (Sum.inl i)) (abs_nonneg _) (Nat.cast_nonneg m)
  have hpart2 : |neuronPotential y i *
      ∑ j : Fin m, (sigmoid p.r p.V (neuronPotential x j) -
        sigmoid p.r p.V (neuronPotential y j))| ≤ R * ((m : ℝ) * p.r * ‖x - y‖) := by
    rw [abs_mul]
    exact mul_le_mul (hyu i) hsig_diff (abs_nonneg _) hR
  have hinner :
      |(neuronPotential x i - neuronPotential y i) *
          (∑ j : Fin m, sigmoid p.r p.V (neuronPotential x j)) +
        neuronPotential y i *
          ∑ j : Fin m, (sigmoid p.r p.V (neuronPotential x j) -
            sigmoid p.r p.V (neuronPotential y j))| ≤
      (m : ℝ) * (1 + R * p.r) * ‖x - y‖ := by
    calc |_ + _|
      _ ≤ |_| + |_| := abs_add_le _ _
      _ ≤ (m : ℝ) * ‖x - y‖ + R * ((m : ℝ) * p.r * ‖x - y‖) := add_le_add hpart1 hpart2
      _ = (m : ℝ) * (1 + R * p.r) * ‖x - y‖ := by ring
  calc p.P *
          |(neuronPotential x i - neuronPotential y i) *
              (∑ j : Fin m, sigmoid p.r p.V (neuronPotential x j)) +
            neuronPotential y i *
              ∑ j : Fin m, (sigmoid p.r p.V (neuronPotential x j) -
                sigmoid p.r p.V (neuronPotential y j))|
    _ ≤ p.P * ((m : ℝ) * (1 + R * p.r) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left hinner p.P_pos.le
    _ = p.P * (m : ℝ) * (1 + R * p.r) * ‖x - y‖ := by ring

private lemma abs_linearCoupling_sub_le (x y : MHNNState m) (i : Fin m) :
    |p.P * (∑ j : Fin m, (neuronPotential x i - neuronPotential x j)) -
      p.P * (∑ j : Fin m, (neuronPotential y i - neuronPotential y j))| ≤
      2 * (m : ℝ) * p.P * ‖x - y‖ := by
  have hcoord : ∀ idx : Fin m ⊕ Unit, |x idx - y idx| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y)
  have hid :
      p.P * (∑ j : Fin m, (neuronPotential x i - neuronPotential x j)) -
        p.P * (∑ j : Fin m, (neuronPotential y i - neuronPotential y j)) =
      p.P * ∑ j : Fin m, ((neuronPotential x i - neuronPotential y i) -
        (neuronPotential x j - neuronPotential y j)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (p.P * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  rw [hid, abs_mul, abs_of_pos p.P_pos]
  have hinner :
      |∑ j : Fin m, ((neuronPotential x i - neuronPotential y i) -
        (neuronPotential x j - neuronPotential y j))| ≤
      2 * (m : ℝ) * ‖x - y‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin m, |(neuronPotential x i - neuronPotential y i) -
            (neuronPotential x j - neuronPotential y j)|
      _ ≤ ∑ _j : Fin m, 2 * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ by
        calc |(neuronPotential x i - neuronPotential y i) -
                (neuronPotential x j - neuronPotential y j)|
          _ ≤ |neuronPotential x i - neuronPotential y i| +
                |neuronPotential x j - neuronPotential y j| := abs_sub _ _
          _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add (hcoord (Sum.inl i)) (hcoord (Sum.inl j))
          _ = 2 * ‖x - y‖ := by ring
      _ = 2 * (m : ℝ) * ‖x - y‖ := by simp [mul_assoc, mul_comm]
  calc p.P *
          |∑ j : Fin m, ((neuronPotential x i - neuronPotential y i) -
            (neuronPotential x j - neuronPotential y j))|
    _ ≤ p.P * (2 * (m : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left hinner p.P_pos.le
    _ = 2 * (m : ℝ) * p.P * ‖x - y‖ := by ring

private lemma exists_lipschitzOnWith_of_coord_bounds {R : ℝ} (v : MHNNState m → MHNNState m)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hpot : ∀ x ∈ Metric.closedBall (0 : MHNNState m) R,
      ∀ y ∈ Metric.closedBall (0 : MHNNState m) R,
      ∀ i : Fin m, |neuronPotential (v x) i - neuronPotential (v y) i| ≤ C₁ * ‖x - y‖)
    (hmem : ∀ x ∈ Metric.closedBall (0 : MHNNState m) R,
      ∀ y ∈ Metric.closedBall (0 : MHNNState m) R,
      |memductance (v x) - memductance (v y)| ≤ C₂ * ‖x - y‖) :
    ∃ K : ℝ≥0, LipschitzOnWith K v (Metric.closedBall (0 : MHNNState m) R) := by
  let K : ℝ≥0 := ⟨(m : ℝ) * C₁ + C₂, by positivity⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖v x - v y‖
    _ ≤ ∑ idx : Fin m ⊕ Unit, |(v x - v y) idx| := euclideanSpace_norm_le_sum_abs (v x - v y)
    _ = (∑ i : Fin m, |neuronPotential (v x) i - neuronPotential (v y) i|) +
          |memductance (v x) - memductance (v y)| := by
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, PiLp.sub_apply]
        rfl
    _ ≤ (∑ _i : Fin m, C₁ * ‖x - y‖) + C₂ * ‖x - y‖ :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ hpot x hx y hy i) (hmem x hx y hy)
    _ = (K : ℝ) * ‖x - y‖ := by
        change (∑ _i : Fin m, C₁ * ‖x - y‖) + C₂ * ‖x - y‖ = ((m : ℝ) * C₁ + C₂) * ‖x - y‖
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `p.field` is Lipschitz on every closed ball `Metric.closedBall (0 : MHNNState m) R`. -/
lemma exists_lipschitzOnWith_field_closedBall {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K p.field (Metric.closedBall (0 : MHNNState m) R) := by
  have _ : Nonempty (Fin m) := ⟨p.firstNeuron⟩
  classical
  choose Lf hLf using fun i ↦ p.exists_lipschitzOnWith_f_closedBall i R
  let LfMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ (Lf i : ℝ)
  have hLfMax : ∀ j : Fin m, (Lf j : ℝ) ≤ LfMax :=
    fun j ↦ Finset.le_sup' (fun i : Fin m ↦ (Lf i : ℝ)) (Finset.mem_univ j)
  have hLfMax_nonneg : 0 ≤ LfMax := (Lf p.firstNeuron).2.trans (hLfMax p.firstNeuron)
  let C₁ : ℝ :=
    p.aMax + (m : ℝ) * p.wMax * LfMax + p.k * (1 + 3 * p.etaMax * R ^ 2) +
      p.P * (m : ℝ) * (1 + R * p.r)
  let C₂ : ℝ := (m : ℝ) * p.gammaMax + p.b
  have hC₁ : 0 ≤ C₁ := by
    have := p.aMax_nonneg; have := p.wMax_nonneg; have := p.k_pos.le
    have := p.etaMax_nonneg; have := p.P_pos.le; have := p.r_pos.le
    positivity
  have hC₂ : 0 ≤ C₂ := by
    have := p.gammaMax_nonneg; have := p.b_pos.le
    positivity
  refine exists_lipschitzOnWith_of_coord_bounds p.field hC₁ hC₂ (fun x hx y hy i ↦ ?_)
    (fun x _ y _ ↦ ?_)
  · have hsplit : neuronPotential (p.field x) i - neuronPotential (p.field y) i =
        ((-p.a i * neuronPotential x i +
            (∑ j : Fin m, p.w i j * p.f j (neuronPotential x j)) +
            p.k * memristorWindow (p.eta i) (memductance x) * neuronPotential x i + p.J i) -
          (-p.a i * neuronPotential y i +
            (∑ j : Fin m, p.w i j * p.f j (neuronPotential y j)) +
            p.k * memristorWindow (p.eta i) (memductance y) * neuronPotential y i + p.J i)) -
        (p.P * neuronPotential x i * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential x j)) -
          p.P * neuronPotential y i * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential y j))) := by
      simp only [neuronPotential_field]; ring
    rw [hsplit]
    calc |_ - _|
      _ ≤ |_| + |_| := abs_sub _ _
      _ ≤ (p.aMax + (m : ℝ) * p.wMax * LfMax + p.k * (1 + 3 * p.etaMax * R ^ 2)) * ‖x - y‖ +
            p.P * (m : ℝ) * (1 + R * p.r) * ‖x - y‖ :=
          add_le_add (p.abs_baseNeuron_sub_le hR hLf hLfMax hx hy i)
            (p.abs_sigmoidCoupling_sub_le hR hy i)
      _ = C₁ * ‖x - y‖ := by dsimp only [C₁]; ring
  · rw [memductance_field, memductance_field]
    exact p.abs_memductance_field_sub_le x y

/-- `p.linearCouplingField` is Lipschitz on every closed ball
`Metric.closedBall (0 : MHNNState m) R`. -/
lemma exists_lipschitzOnWith_linearCouplingField_closedBall {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K p.linearCouplingField (Metric.closedBall (0 : MHNNState m) R) := by
  have _ : Nonempty (Fin m) := ⟨p.firstNeuron⟩
  classical
  choose Lf hLf using fun i ↦ p.exists_lipschitzOnWith_f_closedBall i R
  let LfMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ (Lf i : ℝ)
  have hLfMax : ∀ j : Fin m, (Lf j : ℝ) ≤ LfMax :=
    fun j ↦ Finset.le_sup' (fun i : Fin m ↦ (Lf i : ℝ)) (Finset.mem_univ j)
  have hLfMax_nonneg : 0 ≤ LfMax := (Lf p.firstNeuron).2.trans (hLfMax p.firstNeuron)
  let C₁ : ℝ :=
    p.aMax + (m : ℝ) * p.wMax * LfMax + p.k * (1 + 3 * p.etaMax * R ^ 2) +
      2 * (m : ℝ) * p.P
  let C₂ : ℝ := (m : ℝ) * p.gammaMax + p.b
  have hC₁ : 0 ≤ C₁ := by
    have := p.aMax_nonneg; have := p.wMax_nonneg; have := p.k_pos.le
    have := p.etaMax_nonneg; have := p.P_pos.le
    positivity
  have hC₂ : 0 ≤ C₂ := by
    have := p.gammaMax_nonneg; have := p.b_pos.le
    positivity
  refine exists_lipschitzOnWith_of_coord_bounds p.linearCouplingField hC₁ hC₂
    (fun x hx y hy i ↦ ?_) (fun x _ y _ ↦ ?_)
  · have hsplit :
        neuronPotential (p.linearCouplingField x) i -
          neuronPotential (p.linearCouplingField y) i =
        ((-p.a i * neuronPotential x i +
            (∑ j : Fin m, p.w i j * p.f j (neuronPotential x j)) +
            p.k * memristorWindow (p.eta i) (memductance x) * neuronPotential x i + p.J i) -
          (-p.a i * neuronPotential y i +
            (∑ j : Fin m, p.w i j * p.f j (neuronPotential y j)) +
            p.k * memristorWindow (p.eta i) (memductance y) * neuronPotential y i + p.J i)) -
        (p.P * (∑ j : Fin m, (neuronPotential x i - neuronPotential x j)) -
          p.P * (∑ j : Fin m, (neuronPotential y i - neuronPotential y j))) := by
      simp only [neuronPotential_linearCouplingField]; ring
    rw [hsplit]
    calc |_ - _|
      _ ≤ |_| + |_| := abs_sub _ _
      _ ≤ (p.aMax + (m : ℝ) * p.wMax * LfMax + p.k * (1 + 3 * p.etaMax * R ^ 2)) * ‖x - y‖ +
            2 * (m : ℝ) * p.P * ‖x - y‖ :=
          add_le_add (p.abs_baseNeuron_sub_le hR hLf hLfMax hx hy i)
            (p.abs_linearCoupling_sub_le x y i)
      _ = C₁ * ‖x - y‖ := by dsimp only [C₁]; ring
  · rw [memductance_linearCouplingField, memductance_linearCouplingField]
    exact p.abs_memductance_field_sub_le x y

end Papers.arxiv_2506_23279.MHNNParams
