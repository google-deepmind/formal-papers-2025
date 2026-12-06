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
# Definitions and Vector Field for Memristive Hopfield–Hebbian Neural Networks

Section 4 setup for the memristive Hopfield–Hebbian neural network (mHHNN) model in Yuncheng You,
*Approximate Synchronization of Memristive Hopfield Neural Networks* (`arXiv:2506.23279v1`):

1. **State space** `MHHNNState m` (`ℝ^{m(1+m)+1}` realized as
   `EuclideanSpace ℝ (Fin m ⊕ (Fin m × Fin m) ⊕ Unit)`) with coordinate accessors
   `hebbianPotential`, `hebbianWeight`, and `hebbianMemductance`.
2. **Strukov–Williams memristor window** `hebbianWindow η s = s (η - s)` (`\eqref{Ast}`) and its
   quadratic completion bound `hebbianWindow_le_half_sq_sub_half_sq`.
3. **Parameters and vector field** `MHHNNParams m` and `MHHNNParams.field` (`\eqref{Heq}`,
   `\eqref{Ast}`), closed-ball activation Lipschitz bound `exists_lipschitzOnWith_f_closedBall`,
   coordinate bounds on closed balls, and the non-degenerate witness `sampleMHHNNParams`.

## Main declarations

- `Papers.«arxiv-2506.23279».MHHNNState`, `Papers.«arxiv-2506.23279».mkMHHNNState`: state space
  $\mathbb{R}^{m(1+m)+1}$ for the memristive Hopfield–Hebbian network.
- `Papers.«arxiv-2506.23279».hebbianWindow`: Strukov–Williams memristor window function.
- `Papers.«arxiv-2506.23279».MHHNNParams`, `Papers.«arxiv-2506.23279».MHHNNParams.field`:
  parameters, standing hypotheses, and evolutionary vector field (`\eqref{Heq}`, `\eqref{Ast}`).
- `Papers.«arxiv-2506.23279».sampleMHHNNParams`: non-degenerate heterogeneous mHHNN parameter
  witness.

## Source correspondence

- `\label{Heq}` (`Approximate_Synchronization_of_Memristive_Hopfield_Neural_Networks.tex`):
  `Papers.«arxiv-2506.23279».MHHNNState`, `Papers.«arxiv-2506.23279».MHHNNParams.field`.
- `\label{Ast}`: `Papers.«arxiv-2506.23279».MHHNNParams`,
  `Papers.«arxiv-2506.23279».hebbianWindow`.
-/

public section

open Filter Finset Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2506_23279

/-! ### 1. Memristive Hopfield–Hebbian Neural Network State Space -/

/-- State space $\mathbb{R}^{m(1+m)+1}$ of an $m$-neuron memristive Hopfield–Hebbian neural
network (`\eqref{Heq}`), realized as `EuclideanSpace ℝ (Fin m ⊕ (Fin m × Fin m) ⊕ Unit)`. -/
abbrev MHHNNState (m : ℕ) :=
  EuclideanSpace ℝ (Fin m ⊕ (Fin m × Fin m) ⊕ Unit)

/-- Neuron potential $u_i$ in a Hopfield–Hebbian state `g : MHHNNState m`. -/
@[expose] def hebbianPotential {m : ℕ} (g : MHHNNState m) (i : Fin m) : ℝ :=
  g (Sum.inl i)

/-- Dynamic synaptic weight $w_{ij}$ in a Hopfield–Hebbian state `g : MHHNNState m`. -/
@[expose] def hebbianWeight {m : ℕ} (g : MHHNNState m) (i j : Fin m) : ℝ :=
  g (Sum.inr (Sum.inl (i, j)))

/-- Memductance $\rho$ in a Hopfield–Hebbian state `g : MHHNNState m`. -/
@[expose] def hebbianMemductance {m : ℕ} (g : MHHNNState m) : ℝ :=
  g (Sum.inr (Sum.inr ()))

/-- Constructor for `MHHNNState m` from potentials `u`, weights `w`, and memductance `ρ`. -/
@[expose] noncomputable def mkMHHNNState {m : ℕ} (u : Fin m → ℝ) (w : Fin m → Fin m → ℝ)
    (ρ : ℝ) : MHHNNState m :=
  (WithLp.equiv 2 (Fin m ⊕ (Fin m × Fin m) ⊕ Unit → ℝ)).symm
    (Sum.elim u (Sum.elim (fun ij : Fin m × Fin m ↦ w ij.1 ij.2) (fun _ ↦ ρ)))

@[simp]
lemma hebbianPotential_mkMHHNNState {m : ℕ} (u : Fin m → ℝ) (w : Fin m → Fin m → ℝ) (ρ : ℝ)
    (i : Fin m) :
    hebbianPotential (mkMHHNNState u w ρ) i = u i :=
  rfl

@[simp]
lemma hebbianWeight_mkMHHNNState {m : ℕ} (u : Fin m → ℝ) (w : Fin m → Fin m → ℝ) (ρ : ℝ)
    (i j : Fin m) :
    hebbianWeight (mkMHHNNState u w ρ) i j = w i j :=
  rfl

@[simp]
lemma hebbianMemductance_mkMHHNNState {m : ℕ} (u : Fin m → ℝ) (w : Fin m → Fin m → ℝ) (ρ : ℝ) :
    hebbianMemductance (mkMHHNNState u w ρ) = ρ :=
  rfl

/-- Expansion of the Euclidean norm squared on `MHHNNState m`:
$\|g\|^2 = \sum_{i=1}^m u_i^2 + \sum_{i,j=1}^m w_{ij}^2 + \rho^2$. -/
lemma norm_sq_mhhnnState {m : ℕ} (g : MHHNNState m) :
    ‖g‖ ^ 2 =
      (∑ i : Fin m, (hebbianPotential g i) ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, (hebbianWeight g i j) ^ 2) +
        (hebbianMemductance g) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type, add_assoc]
  rfl

/-! ### 2. Strukov–Williams Memristor Window and Parameters -/

/-- Strukov–Williams memristor window function $\psi_i(s) = s(\eta_i - s)$ (`\eqref{Ast}`). -/
@[expose] def hebbianWindow (η s : ℝ) : ℝ :=
  s * (η - s)

@[simp]
lemma hebbianWindow_apply (η s : ℝ) : hebbianWindow η s = s * (η - s) :=
  rfl

/-- Elementary square-completion bound:
$s(\eta_i - s) \le \frac{1}{2} \eta_i^2 - \frac{1}{2} s^2$. -/
lemma hebbianWindow_le_half_sq_sub_half_sq (η s : ℝ) :
    hebbianWindow η s ≤ (1 / 2) * η ^ 2 - (1 / 2) * s ^ 2 := by
  simp only [hebbianWindow_apply]
  nlinarith [sq_nonneg (s - η)]

/-- Parameters and assumptions (`\eqref{Heq}`, `\eqref{Ast}`) for an $m$-neuron memristive
Hopfield–Hebbian neural network. -/
structure MHHNNParams (m : ℕ) where
  /-- Number of neurons is at least 2. -/
  two_le_m : 2 ≤ m
  /-- Self-decay rates $a_i > 0$. -/
  a : Fin m → ℝ
  /-- Synaptic weight decay rates $c_{ij} > 0$. -/
  c : Fin m → Fin m → ℝ
  /-- Hebbian/anti-Hebbian learning coefficients $\lambda_{ij} \in \mathbb{R}$. -/
  lam : Fin m → Fin m → ℝ
  /-- Memductance decay rate $b > 0$. -/
  b : ℝ
  /-- Activation uniform bound $\beta > 0$. -/
  beta : ℝ
  /-- Memristor window parameters $\eta_i > 0$. -/
  eta : Fin m → ℝ
  /-- Memristive coupling strength $k > 0$. -/
  k : ℝ
  /-- External input potentials $J_i \in \mathbb{R}$. -/
  J : Fin m → ℝ
  /-- Memductance feedback coefficients $\gamma_i \in \mathbb{R}$. -/
  gamma : Fin m → ℝ
  /-- Network interneuron coupling strength $P > 0$. -/
  P : ℝ
  /-- Heterogeneous activation functions $f_i : \mathbb{R} \to \mathbb{R}$. -/
  f : Fin m → ℝ → ℝ
  /-- Positivity of $c_{ij}$. -/
  c_pos : ∀ i j, 0 < c i j
  /-- Positivity of $b$. -/
  b_pos : 0 < b
  /-- Positivity of $\beta$. -/
  beta_pos : 0 < beta
  /-- Positivity of $\eta_i$. -/
  eta_pos : ∀ i, 0 < eta i
  /-- Positivity of $k$. -/
  k_pos : 0 < k
  /-- Positivity of $P$. -/
  P_pos : 0 < P
  /-- Dissipative dominance $a_i > \frac{1}{2} k \eta_j^2$ for all $i, j$ (`\eqref{Ast}`). -/
  half_k_eta_sq_lt_a : ∀ i j, (1 / 2) * k * (eta j) ^ 2 < a i
  /-- Uniform bound $|f_i(s)| \le \beta$ (`\eqref{Ast}`). -/
  abs_f_le : ∀ i s, |f i s| ≤ beta
  /-- Local Lipschitz continuity of each activation function $f_i$. -/
  locallyLipschitz_f : ∀ i, LocallyLipschitz (f i)

namespace MHHNNParams

variable {m : ℕ} (p : MHHNNParams m)

/-- Canonical first neuron index `0 : Fin m`. -/
@[expose] def firstNeuron : Fin m :=
  ⟨0, by have := p.two_le_m; omega⟩

section
include p
/-- `(Finset.univ : Finset (Fin m))` is nonempty. -/
lemma univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty :=
  ⟨p.firstNeuron, Finset.mem_univ _⟩
end

lemma a_pos (i : Fin m) : 0 < p.a i := by
  have hk := p.k_pos
  have hnonneg : 0 ≤ (1 / 2) * p.k * (p.eta i) ^ 2 := by positivity
  linarith [p.half_k_eta_sq_lt_a i i]

/-- Minimum self-decay rate $a = \min_i a_i$. -/
@[expose] noncomputable def aMin : ℝ :=
  Finset.univ.inf' p.univ_nonempty p.a

lemma aMin_def : p.aMin = Finset.univ.inf' p.univ_nonempty p.a := rfl

lemma aMin_le (i : Fin m) : p.aMin ≤ p.a i :=
  Finset.inf'_le p.a (Finset.mem_univ i)

/-- Minimum memristor window parameter $\eta_{\min} = \min_i \eta_i$. -/
@[expose] noncomputable def etaMin : ℝ :=
  Finset.univ.inf' p.univ_nonempty p.eta

lemma etaMin_def : p.etaMin = Finset.univ.inf' p.univ_nonempty p.eta := rfl

lemma etaMin_pos : 0 < p.etaMin := by
  apply (Finset.lt_inf'_iff _).mpr
  intro i _
  exact p.eta_pos i

/-- Maximum memristor window parameter $\eta_{\max} = \max_i \eta_i$. -/
@[expose] noncomputable def etaMax : ℝ :=
  Finset.univ.sup' p.univ_nonempty p.eta

lemma etaMax_def : p.etaMax = Finset.univ.sup' p.univ_nonempty p.eta := rfl

lemma etaMax_pos : 0 < p.etaMax :=
  lt_of_lt_of_le (p.eta_pos p.firstNeuron)
    (Finset.le_sup' p.eta (Finset.mem_univ p.firstNeuron))

lemma eta_le_etaMax (i : Fin m) : p.eta i ≤ p.etaMax :=
  Finset.le_sup' p.eta (Finset.mem_univ i)

lemma half_k_etaMax_sq_lt_aMin : (1 / 2) * p.k * p.etaMax ^ 2 < p.aMin := by
  apply (Finset.lt_inf'_iff _).mpr
  intro i _
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' p.univ_nonempty p.eta
  have heq : p.etaMax = p.eta j := hj
  rw [heq]
  exact p.half_k_eta_sq_lt_a i j

lemma aMin_sub_half_k_etaMax_sq_pos : 0 < p.aMin - (1 / 2) * p.k * p.etaMax ^ 2 :=
  sub_pos.mpr p.half_k_etaMax_sq_lt_aMin

/-- Minimum synaptic decay rate $c = \min_{i,j} c_{ij} > 0$. -/
@[expose] noncomputable def cMin : ℝ :=
  Finset.univ.inf' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
    fun ij : Fin m × Fin m ↦ p.c ij.1 ij.2

lemma cMin_def :
    p.cMin =
      Finset.univ.inf' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
        fun ij : Fin m × Fin m ↦ p.c ij.1 ij.2 :=
  rfl

lemma cMin_pos : 0 < p.cMin := by
  apply (Finset.lt_inf'_iff _).mpr
  intro ij _
  exact p.c_pos ij.1 ij.2

lemma cMin_le (i j : Fin m) : p.cMin ≤ p.c i j :=
  Finset.inf'_le (fun ij : Fin m × Fin m ↦ p.c ij.1 ij.2) (Finset.mem_univ (i, j))

/-- Maximum Hebbian coefficient magnitude $\lambda = \max_{i,j} |\lambda_{ij}|$. -/
@[expose] noncomputable def lamMax : ℝ :=
  Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
    fun ij : Fin m × Fin m ↦ |p.lam ij.1 ij.2|

lemma lamMax_def :
    p.lamMax =
      Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
        fun ij : Fin m × Fin m ↦ |p.lam ij.1 ij.2| :=
  rfl

lemma lamMax_nonneg : 0 ≤ p.lamMax :=
  le_trans (abs_nonneg (p.lam p.firstNeuron p.firstNeuron))
    (Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.lam ij.1 ij.2|)
      (Finset.mem_univ (p.firstNeuron, p.firstNeuron)))

lemma abs_lam_le_lamMax (i j : Fin m) : |p.lam i j| ≤ p.lamMax :=
  Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.lam ij.1 ij.2|) (Finset.mem_univ (i, j))

/-- Maximum external input magnitude $J = \max_i |J_i|$. -/
@[expose] noncomputable def jMax : ℝ :=
  Finset.univ.sup' p.univ_nonempty fun i : Fin m ↦ |p.J i|

lemma jMax_def : p.jMax = Finset.univ.sup' p.univ_nonempty fun i : Fin m ↦ |p.J i| := rfl

lemma jMax_nonneg : 0 ≤ p.jMax :=
  le_trans (abs_nonneg (p.J p.firstNeuron))
    (Finset.le_sup' (fun i : Fin m ↦ |p.J i|) (Finset.mem_univ p.firstNeuron))

lemma abs_J_le_jMax (i : Fin m) : |p.J i| ≤ p.jMax :=
  Finset.le_sup' (fun i : Fin m ↦ |p.J i|) (Finset.mem_univ i)

/-- Maximum memductance feedback magnitude $\gamma = \max_i |\gamma_i|$. -/
@[expose] noncomputable def gammaMax : ℝ :=
  Finset.univ.sup' p.univ_nonempty fun i : Fin m ↦ |p.gamma i|

lemma gammaMax_def :
    p.gammaMax = Finset.univ.sup' p.univ_nonempty fun i : Fin m ↦ |p.gamma i| :=
  rfl

lemma gammaMax_nonneg : 0 ≤ p.gammaMax :=
  le_trans (abs_nonneg (p.gamma p.firstNeuron))
    (Finset.le_sup' (fun i : Fin m ↦ |p.gamma i|) (Finset.mem_univ p.firstNeuron))

lemma abs_gamma_le_gammaMax (i : Fin m) : |p.gamma i| ≤ p.gammaMax :=
  Finset.le_sup' (fun i : Fin m ↦ |p.gamma i|) (Finset.mem_univ i)

lemma gamma_sq_le_gammaMax_sq (i : Fin m) : (p.gamma i) ^ 2 ≤ p.gammaMax ^ 2 := by
  have h := p.abs_gamma_le_gammaMax i
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg p.gammaMax_nonneg])

/-- Maximum pairwise decay mismatch $a^* = \max_{i,j} |a_i - a_j|$. -/
@[expose] noncomputable def aDiffMax : ℝ :=
  Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
    fun ij : Fin m × Fin m ↦ |p.a ij.1 - p.a ij.2|

lemma aDiffMax_def :
    p.aDiffMax =
      Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
        fun ij : Fin m × Fin m ↦ |p.a ij.1 - p.a ij.2| :=
  rfl

lemma aDiffMax_nonneg : 0 ≤ p.aDiffMax :=
  le_trans (abs_nonneg (p.a p.firstNeuron - p.a p.firstNeuron))
    (Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.a ij.1 - p.a ij.2|)
      (Finset.mem_univ (p.firstNeuron, p.firstNeuron)))

lemma abs_a_sub_le_aDiffMax (i j : Fin m) : |p.a i - p.a j| ≤ p.aDiffMax :=
  Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.a ij.1 - p.a ij.2|) (Finset.mem_univ (i, j))

/-- Maximum pairwise window mismatch $\eta^* = \max_{i,j} |\eta_i - \eta_j|$. -/
@[expose] noncomputable def etaDiffMax : ℝ :=
  Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
    fun ij : Fin m × Fin m ↦ |p.eta ij.1 - p.eta ij.2|

lemma etaDiffMax_def :
    p.etaDiffMax =
      Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
        fun ij : Fin m × Fin m ↦ |p.eta ij.1 - p.eta ij.2| :=
  rfl

lemma etaDiffMax_nonneg : 0 ≤ p.etaDiffMax :=
  le_trans (abs_nonneg (p.eta p.firstNeuron - p.eta p.firstNeuron))
    (Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.eta ij.1 - p.eta ij.2|)
      (Finset.mem_univ (p.firstNeuron, p.firstNeuron)))

lemma abs_eta_sub_le_etaDiffMax (i j : Fin m) : |p.eta i - p.eta j| ≤ p.etaDiffMax :=
  Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.eta ij.1 - p.eta ij.2|) (Finset.mem_univ (i, j))

/-- Maximum pairwise input mismatch $J^* = \max_{i,j} |J_i - J_j|$. -/
@[expose] noncomputable def jDiffMax : ℝ :=
  Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
    fun ij : Fin m × Fin m ↦ |p.J ij.1 - p.J ij.2|

lemma jDiffMax_def :
    p.jDiffMax =
      Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
        fun ij : Fin m × Fin m ↦ |p.J ij.1 - p.J ij.2| :=
  rfl

lemma jDiffMax_nonneg : 0 ≤ p.jDiffMax :=
  le_trans (abs_nonneg (p.J p.firstNeuron - p.J p.firstNeuron))
    (Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.J ij.1 - p.J ij.2|)
      (Finset.mem_univ (p.firstNeuron, p.firstNeuron)))

lemma abs_J_sub_le_jDiffMax (i j : Fin m) : |p.J i - p.J j| ≤ p.jDiffMax :=
  Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.J ij.1 - p.J ij.2|) (Finset.mem_univ (i, j))

/-- Vector field of the memristive Hopfield–Hebbian neural network (`\eqref{Heq}`, `\eqref{Ast}`).
Note two source discrepancies in `\eqref{Heq}`–`\eqref{Ast}` (`arXiv:2506.23279v1`): (i)
`\eqref{Ast}`
writes $a > \frac{1}{2} k \eta^2$ with $\eta = \min_i \eta_i$ whereas `MHHNNParams` enforces the
sharp uniform bound $a_i > \frac{1}{2} k \eta_j^2$ for all $i, j$ (equivalently
$a_{\min} > \frac{1}{2} k \eta_{\max}^2$), and (ii) `\eqref{Heq}` prints $k_i$ in the
$u_i$-equation whereas `\eqref{Ast}` and all subsequent equations in Section 4 use the scalar
memristive coupling constant $k$. -/
@[expose] noncomputable def field (g : MHHNNState m) : MHHNNState m :=
  mkMHHNNState
    (fun i ↦
      -p.a i * hebbianPotential g i +
        (∑ j : Fin m, hebbianWeight g i j * p.f j (hebbianPotential g j)) +
        p.k * hebbianWindow (p.eta i) (hebbianMemductance g) * hebbianPotential g i +
        p.J i -
        p.P * (∑ j : Fin m, (hebbianPotential g i - hebbianPotential g j)))
    (fun i j ↦
      -p.c i j * hebbianWeight g i j +
        p.lam i j * p.f i (hebbianPotential g i) * p.f j (hebbianPotential g j))
    ((∑ i : Fin m, p.gamma i * hebbianPotential g i) - p.b * hebbianMemductance g)

@[simp]
lemma hebbianPotential_field (g : MHHNNState m) (i : Fin m) :
    hebbianPotential (p.field g) i =
      -p.a i * hebbianPotential g i +
        (∑ j : Fin m, hebbianWeight g i j * p.f j (hebbianPotential g j)) +
        p.k * hebbianWindow (p.eta i) (hebbianMemductance g) * hebbianPotential g i +
        p.J i -
        p.P * (∑ j : Fin m, (hebbianPotential g i - hebbianPotential g j)) :=
  rfl

@[simp]
lemma hebbianWeight_field (g : MHHNNState m) (i j : Fin m) :
    hebbianWeight (p.field g) i j =
      -p.c i j * hebbianWeight g i j +
        p.lam i j * p.f i (hebbianPotential g i) * p.f j (hebbianPotential g j) :=
  rfl

@[simp]
lemma hebbianMemductance_field (g : MHHNNState m) :
    hebbianMemductance (p.field g) =
      (∑ i : Fin m, p.gamma i * hebbianPotential g i) - p.b * hebbianMemductance g :=
  rfl

lemma exists_lipschitzOnWith_f_closedBall (i : Fin m) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (p.f i) (Metric.closedBall 0 R) :=
  (p.locallyLipschitz_f i).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)

lemma abs_hebbianPotential_le_of_mem_closedBall {R : ℝ} {g : MHHNNState m}
    (hg : g ∈ Metric.closedBall (0 : MHHNNState m) R) (i : Fin m) :
    |hebbianPotential g i| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hg
  exact (euclideanSpace_abs_apply_le_norm g (Sum.inl i)).trans hg

lemma abs_hebbianWeight_le_of_mem_closedBall {R : ℝ} {g : MHHNNState m}
    (hg : g ∈ Metric.closedBall (0 : MHHNNState m) R) (i j : Fin m) :
    |hebbianWeight g i j| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hg
  exact (euclideanSpace_abs_apply_le_norm g (Sum.inr (Sum.inl (i, j)))).trans hg

lemma abs_hebbianMemductance_le_of_mem_closedBall {R : ℝ} {g : MHHNNState m}
    (hg : g ∈ Metric.closedBall (0 : MHHNNState m) R) :
    |hebbianMemductance g| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hg
  exact (euclideanSpace_abs_apply_le_norm g (Sum.inr (Sum.inr ()))).trans hg

end MHHNNParams

/-! ### 3. Concrete Non-Degenerate mHHNN Parameter Witness -/

/-- Non-degenerate 2-neuron heterogeneous memristive Hopfield–Hebbian neural network parameter
witness (`m = 2`, `a₀ = 3`, `a₁ = 4`, `k = 1`, `η₀ = 1`, `η₁ = 2`, so
$a_i > \frac{1}{2} k \eta_j^2$). -/
@[expose] noncomputable def sampleMHHNNParams : MHHNNParams 2 where
  two_le_m := le_rfl
  a := fun i ↦ if i = 0 then 3 else 4
  c := fun i j ↦ if i = j then 1 else 2
  lam := fun i j ↦ if i = j then 1 else -1
  b := 1
  beta := 1
  eta := fun i ↦ if i = 0 then 1 else 2
  k := 1
  J := fun i ↦ if i = 0 then 1 else -1
  gamma := fun i ↦ if i = 0 then 1 else 2
  P := 5
  f := fun i s ↦ if i = 0 then sigmoid 1 0 s else sigmoid 2 1 s - 1 / 2
  c_pos := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  b_pos := zero_lt_one
  beta_pos := zero_lt_one
  eta_pos := fun i ↦ by fin_cases i <;> norm_num
  k_pos := zero_lt_one
  P_pos := by norm_num
  half_k_eta_sq_lt_a := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  abs_f_le := fun i s ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte]
      rw [abs_of_pos (sigmoid_pos 1 0 s)]
      exact (sigmoid_lt_one 1 0 s).le
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [abs_le]
      constructor <;> linarith [sigmoid_pos 2 1 s, sigmoid_lt_one 2 1 s]
  locallyLipschitz_f := fun i ↦ by
    fin_cases i
    · exact (lipschitzWith_sigmoid 1 0).locallyLipschitz
    · exact ((lipschitzWith_sigmoid 2 1).sub (LipschitzWith.const _)).locallyLipschitz

end Papers.arxiv_2506_23279
