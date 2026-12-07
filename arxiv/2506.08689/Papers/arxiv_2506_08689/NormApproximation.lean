module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Figueiredo, Steven Adams, Peyman
   Mohajerin Esfahani, Luca Laurenti, "Efficient Uncertainty Propagation with Guarantees in
   Wasserstein Distance", arXiv:2506.08689 (v2), https://arxiv.org/abs/2506.08689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2506_08689.ErrorBounds

/-!
# Norm Approximation and Bound Selection Algorithms

This module formalizes Subsection 6.1 (`\label{subsection:approx-algo}`) and the Theorem 5.2
bound comparison in Subsection 6.2 eq. (24) (`\label{def:h-function}`) of *Efficient Uncertainty
Propagation with Guarantees in Wasserstein Distance* (`arXiv:2506.08689v2`). All results are
proved under standard Lean axioms.

1. **Coordinatewise bound propagation and binary selection**:
   - `piLp_norm_rpow_le_sum_of_sandwich` and `piLp_norm_rpow_le_max_of_sandwich_fin1` bounding the
     $L_\rho$ norm of a coordinatewise sandwiched vector in $\mathbb{R}^q$, together with global
     (`hasGlobalNormLinearization_of_linearBounds`, `hasGlobalNormLinearization_of_constBounds`)
     and cellwise local (`hasLocalNormLinearization_of_linearBounds`,
     `hasLocalNormLinearization_of_constBounds`) bound-propagation certificates.
   - `hasGlobalNormLinearization_of_binaryChoice` and `hasLocalNormLinearization_of_binaryChoice`
     (with subset forms `hasGlobalNormLinearization_of_subset` and
     `hasLocalNormLinearization_of_subset`) combining per-location $(\alpha_k, 0)$ and
     $(0, \beta_k)$ certificates.
2. **Algorithm 1 (`\label{alg:compute-bound}`)**:
   - `alg1InitialBound` (raw line 4 missing $1/\rho$), `alg1FixedInitial` (repaired $k = 0$
     candidate), `alg1ExtendedAlpha`, `alg1PartialBias`, `alg1Candidate`, `alg1SubsetBound`,
     `repairedAlg1Bound`, and the permutation-free canonical bound `alg1OptBound` (via
     `Tuple.sortDesc`), each equipped with an explicit `_def` rewrite lemma.
   - Soundness (`worstCasePushforwardDist_le_alg1Candidate`,
     `worstCasePushforwardDist_le_repairedAlg1Bound`, `worstCasePushforwardDist_le_alg1OptBound`)
     and global optimality over all $2^N$ binary selections (`repairedAlg1Bound_le_subsetBound`,
     `repairedAlg1Bound_eq_sInf_subset`, `alg1OptBound_le_subsetBound`,
     `alg1OptBound_eq_sInf_subset`), along with counterexample witnesses
     (`alg1InitialBound_lt_worstCasePushforwardDist_witness`,
     `alg1EarlyBreak_suboptimal_witness`).
3. **Zero-ambiguity ($\theta = 0$) binary selection and eq. (24) (`\label{def:h-function}`)**:
   - `zeroAmbiguitySubsetBound` and `zeroAmbiguityOptimalBinaryBound` selecting cellwise between
     $(\alpha_k, 0)$ and $(0, \beta_k)$ for Theorem 5.2 (`\label{th:bound-zero-ball}`).
   - Pushforward Wasserstein soundness (`wassersteinDist_map_le_zeroAmbiguityOptimalBinaryBound`),
     global $2^N$-subset optimality (`zeroAmbiguityOptimalBinaryBound_eq_sInf_subset`), and the
     Subsection 6.2 eq. (24) comparison against $\mathcal{L}_f \theta_d$
     (`zeroAmbiguityOptimalBinaryBound_le_lipschitz_quantizationError`).

## Main declarations

- `Papers.«arxiv-2506.08689».piLp_norm_rpow_le_sum_of_sandwich`,
  `Papers.«arxiv-2506.08689».piLp_norm_rpow_le_max_of_sandwich_fin1`,
  `Papers.«arxiv-2506.08689».hasGlobalNormLinearization_of_linearBounds`,
  `Papers.«arxiv-2506.08689».hasGlobalNormLinearization_of_constBounds`,
  `Papers.«arxiv-2506.08689».hasLocalNormLinearization_of_linearBounds`,
  `Papers.«arxiv-2506.08689».hasLocalNormLinearization_of_constBounds`,
  `Papers.«arxiv-2506.08689».hasGlobalNormLinearization_of_binaryChoice`,
  `Papers.«arxiv-2506.08689».hasLocalNormLinearization_of_binaryChoice`.
- `Papers.«arxiv-2506.08689».alg1InitialBound`, `Papers.«arxiv-2506.08689».alg1FixedInitial`,
  `Papers.«arxiv-2506.08689».alg1ExtendedAlpha`, `Papers.«arxiv-2506.08689».alg1PartialBias`,
  `Papers.«arxiv-2506.08689».alg1Candidate`, `Papers.«arxiv-2506.08689».alg1SubsetBound`,
  `Papers.«arxiv-2506.08689».repairedAlg1Bound`, `Papers.«arxiv-2506.08689».alg1OptBound`,
  `Papers.«arxiv-2506.08689».alg1OptBound_def`,
  `Papers.«arxiv-2506.08689».worstCasePushforwardDist_le_alg1Candidate`,
  `Papers.«arxiv-2506.08689».worstCasePushforwardDist_le_repairedAlg1Bound`,
  `Papers.«arxiv-2506.08689».worstCasePushforwardDist_le_alg1OptBound`,
  `Papers.«arxiv-2506.08689».repairedAlg1Bound_le_subsetBound`,
  `Papers.«arxiv-2506.08689».repairedAlg1Bound_eq_sInf_subset`,
  `Papers.«arxiv-2506.08689».alg1OptBound_le_subsetBound`,
  `Papers.«arxiv-2506.08689».alg1OptBound_eq_sInf_subset`,
  `Papers.«arxiv-2506.08689».alg1InitialBound_lt_worstCasePushforwardDist_witness`,
  `Papers.«arxiv-2506.08689».alg1EarlyBreak_suboptimal_witness`.
- `Papers.«arxiv-2506.08689».zeroAmbiguitySubsetBound`,
  `Papers.«arxiv-2506.08689».zeroAmbiguityOptimalBinaryBound`,
  `Papers.«arxiv-2506.08689».wassersteinDist_map_le_zeroAmbiguityOptimalBinaryBound`,
  `Papers.«arxiv-2506.08689».zeroAmbiguityOptimalBinaryBound_eq_sInf_subset`,
  `Papers.«arxiv-2506.08689».zeroAmbiguityOptimalBinaryBound_le_lipschitz_quantizationError`.

## Source correspondence

- `method_discretization.tex`: Subsection 6.1 (`\label{subsection:approx-algo}`, Footnote 6 on
  line 14, eqs. (18)–(21) `\label{eq:linear-maps-condition}`, `\label{eq:heuristics-for-alpha}`,
  `\label{eq:heuristics-for-beta}`, local bound propagation on line 32, Algorithm 1
  `\label{alg:compute-bound}`, and the $\theta = 0$ binary selection procedure on line 34),
  together with Subsection 6.2 eq. (24) (`\label{def:h-function}`).

## Formalization notes

1. **Algorithm 1 (`\label{alg:compute-bound}`, line 4 and lines 8–12 in `arXiv:2506.08689v2`)**:
   - Line 4 sets $\mathcal{W} \gets \max_{\alpha \in \bar{\alpha}} \alpha (\theta + \theta_d)$,
     omitting the $1/\rho$ power on $\alpha_{\max}$ from Theorem 5.1 (`\label{th:bound}`,
     `alg1InitialBound` vs. `alg1FixedInitial`), which underestimates the bound whenever
     $\rho > 1$ and $\alpha_{\max} < 1$ (witnessed in
     `alg1InitialBound_lt_worstCasePushforwardDist_witness`).
   - Line 8 accesses $\bar{\alpha}_{\mathrm{sorted}, k+1}$ at $k = |\bm{\mathcal{C}}|$, requiring
     zero-padding of $\bar{\alpha}_{\mathrm{sorted}}$ at index $N$ (`alg1ExtendedAlpha`).
   - Lines 9–12 break as soon as $\mathcal{W} \le \tilde{\mathcal{W}}$, whereas the candidate
     sequence is not unimodal: for $f(x) = \min(10x, 9)$ over $[0, 1]$ with $N = 2$, $\rho = 1$,
     $c = (0, 1)$, $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, and $\theta = 2$, the tight
     suprema $\alpha = (10, 9)$ and $\beta = (9, 9)$ produce candidates $(20, 45/2, 9)$
     (witnessed in `alg1EarlyBreak_suboptimal_witness`). Taking the minimum over all
     $k \in \{0, \dots, N\}$ (`repairedAlg1Bound`) is both sound and globally optimal over all
     $2^N$ subsets.
2. **Coordinatewise bound propagation (eqs. (20)–(21) in `arXiv:2506.08689v2`)**:
   - For output dimension $q \ge 2$ under the $L_\rho$ norm, coordinatewise bounds
     $\check{v} \preceq y \preceq \hat{v}$ yield $\|y\|_\rho^\rho \le \|\check{v}\|_\rho^\rho +
     \|\hat{v}\|_\rho^\rho$ (`piLp_norm_rpow_le_sum_of_sandwich`), whereas
     $\|y\|_\rho^\rho \le \max(\|\check{v}\|_\rho^\rho, \|\hat{v}\|_\rho^\rho)$ holds for $q = 1$
     (`piLp_norm_rpow_le_max_of_sandwich_fin1`) but can fail for $q \ge 2$ (e.g.,
     $\check{v} = (-1, 0)$, $\hat{v} = (0, 1)$, $y = (-1, 1)$).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_08689

/-! ### 1. Coordinatewise Bound Propagation and Binary Linearization Selection (Subsection 6.1) -/

section BoundPropagation

private lemma piLp_norm_rpow_eq_sum {q : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (z : PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ)) :
    ‖z‖ ^ ρ = ∑ i : Fin q, |z i| ^ ρ := by
  have hp_pos : 0 < (ENNReal.ofReal ρ).toReal := by
    simpa [ENNReal.toReal_ofReal hρ.le] using hρ
  rw [PiLp.norm_eq_sum hp_pos, ENNReal.toReal_ofReal hρ.le,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ),
    one_div_mul_cancel hρ.ne', Real.rpow_one]
  simp [Real.norm_eq_abs]

private lemma abs_rpow_le_max_of_sandwich {a y b ρ : ℝ} (hρ : 0 < ρ) (hay : a ≤ y)
    (hyb : y ≤ b) :
    |y| ^ ρ ≤ max (|a| ^ ρ) (|b| ^ ρ) := by
  have habs : |y| ≤ max |a| |b| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; exact hyb.trans ((le_abs_self b).trans (le_max_right _ _))
    · rw [abs_of_nonpos hy]; exact (neg_le_neg hay).trans ((neg_le_abs a).trans (le_max_left _ _))
  refine (Real.rpow_le_rpow (abs_nonneg y) habs hρ.le).trans ?_
  rcases le_total |a| |b| with hle | hle
  · rw [max_eq_right hle]; exact le_max_right _ _
  · rw [max_eq_left hle]; exact le_max_left _ _

/-- Coordinatewise bound propagation in `PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ)`:
if `vLo i ≤ y i ≤ vHi i` for every coordinate `i`, then `‖y‖ ^ ρ ≤ ‖vLo‖ ^ ρ + ‖vHi‖ ^ ρ`. -/
theorem piLp_norm_rpow_le_sum_of_sandwich {q : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    {vLo y vHi : PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ)}
    (h : ∀ i : Fin q, vLo i ≤ y i ∧ y i ≤ vHi i) :
    ‖y‖ ^ ρ ≤ ‖vLo‖ ^ ρ + ‖vHi‖ ^ ρ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rw [piLp_norm_rpow_eq_sum hρ_pos y, piLp_norm_rpow_eq_sum hρ_pos vLo,
    piLp_norm_rpow_eq_sum hρ_pos vHi, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (abs_rpow_le_max_of_sandwich hρ_pos (h i).1 (h i).2).trans (max_le
    (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) ρ))
    (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) ρ)))

/-- Tighter coordinatewise bound propagation in dimension `q = 1` (`Fin 1 → ℝ`):
if `vLo i ≤ y i ≤ vHi i`, then `‖y‖ ^ ρ ≤ max (‖vLo‖ ^ ρ) (‖vHi‖ ^ ρ)`. -/
theorem piLp_norm_rpow_le_max_of_sandwich_fin1 {ρ : ℝ} (hρ : 1 ≤ ρ)
    {vLo y vHi : PiLp (ENNReal.ofReal ρ) (fun _ : Fin 1 ↦ ℝ)}
    (h : ∀ i : Fin 1, vLo i ≤ y i ∧ y i ≤ vHi i) :
    ‖y‖ ^ ρ ≤ max (‖vLo‖ ^ ρ) (‖vHi‖ ^ ρ) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rw [piLp_norm_rpow_eq_sum hρ_pos y, piLp_norm_rpow_eq_sum hρ_pos vLo,
    piLp_norm_rpow_eq_sum hρ_pos vHi]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  exact abs_rpow_le_max_of_sandwich hρ_pos (h 0).1 (h 0).2

/-- Local pure-slope norm linearization `(α, 0)` on cells `R` induced by cellwise covers `S k`
and coordinatewise linear upper and lower bounding maps `A_lo, A_hi`. -/
theorem hasLocalNormLinearization_of_linearBounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)]
    {N : ℕ} (R : Fin N → Set E) {f : E → PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ)}
    (c : Fin N → E) {M : ℕ} (S : Fin N → Fin M → Set E) (hS : ∀ k, R k ⊆ ⋃ m, S k m)
    (A_lo A_hi : Fin N → Fin M → (E →L[ℝ] PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ)))
    (hBound : ∀ k : Fin N, ∀ m : Fin M, ∀ x ∈ S k m, ∀ i : Fin q,
      (A_lo k m (x - c k)) i ≤ (f x - f (c k)) i ∧
      (f x - f (c k)) i ≤ (A_hi k m (x - c k)) i) :
    let α : Fin N → ℝ := fun k ↦ if hM : 0 < M then
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun m ↦ ‖A_lo k m‖ ^ ρ + ‖A_hi k m‖ ^ ρ)
      else 0
    HasLocalNormLinearization ρ R f c α (fun _ ↦ 0) := by
  intro α
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rw [hasLocalNormLinearization_def]
  refine ⟨fun k ↦ ?_, fun _ ↦ le_rfl, fun k x hx ↦ ?_⟩
  · dsimp only [α]; split_ifs with hM
    · exact le_trans (by positivity)
        (Finset.le_sup' (fun m ↦ ‖A_lo k m‖ ^ ρ + ‖A_hi k m‖ ^ ρ) (Finset.mem_univ ⟨0, hM⟩))
    · exact le_rfl
  · obtain ⟨m, hm⟩ := mem_iUnion.1 (hS k hx)
    have hlo : ‖A_lo k m (x - c k)‖ ^ ρ ≤ ‖A_lo k m‖ ^ ρ * ‖x - c k‖ ^ ρ :=
      (Real.mul_rpow (norm_nonneg (A_lo k m)) (norm_nonneg (x - c k))).symm ▸
        Real.rpow_le_rpow (norm_nonneg _) ((A_lo k m).le_opNorm (x - c k)) hρ_pos.le
    have hhi : ‖A_hi k m (x - c k)‖ ^ ρ ≤ ‖A_hi k m‖ ^ ρ * ‖x - c k‖ ^ ρ :=
      (Real.mul_rpow (norm_nonneg (A_hi k m)) (norm_nonneg (x - c k))).symm ▸
        Real.rpow_le_rpow (norm_nonneg _) ((A_hi k m).le_opNorm (x - c k)) hρ_pos.le
    have hsup : ‖A_lo k m‖ ^ ρ + ‖A_hi k m‖ ^ ρ ≤ α k := by
      dsimp only [α]; rw [dite_eq_left m.pos]
      exact Finset.le_sup' (fun m' ↦ ‖A_lo k m'‖ ^ ρ + ‖A_hi k m'‖ ^ ρ) (Finset.mem_univ m)
    rw [add_zero]
    exact (piLp_norm_rpow_le_sum_of_sandwich hρ (hBound k m x hm)).trans
      ((add_le_add hlo hhi).trans_eq (add_mul _ _ _).symm |>.trans
        (mul_le_mul_of_nonneg_right hsup (Real.rpow_nonneg (norm_nonneg _) ρ)))

/-- Local pure-bias norm linearization `(0, β)` on cells `R` induced by cellwise covers `S k`
and coordinatewise constant upper and lower bounding vectors `b_lo, b_hi`. -/
theorem hasLocalNormLinearization_of_constBounds {E : Type*} [NormedAddCommGroup E] {q : ℕ}
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)] {N : ℕ} (R : Fin N → Set E)
    {f : E → PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ)} (c : Fin N → E) {M : ℕ}
    (S : Fin N → Fin M → Set E) (hS : ∀ k, R k ⊆ ⋃ m, S k m)
    (b_lo b_hi : Fin N → Fin M → PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ))
    (hBound : ∀ k : Fin N, ∀ m : Fin M, ∀ x ∈ S k m, ∀ i : Fin q,
      (b_lo k m) i ≤ (f x - f (c k)) i ∧ (f x - f (c k)) i ≤ (b_hi k m) i) :
    let β : Fin N → ℝ := fun k ↦ if hM : 0 < M then
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun m ↦ ‖b_lo k m‖ ^ ρ + ‖b_hi k m‖ ^ ρ)
      else 0
    HasLocalNormLinearization ρ R f c (fun _ ↦ 0) β := by
  intro β
  rw [hasLocalNormLinearization_def]
  refine ⟨fun _ ↦ le_rfl, fun k ↦ ?_, fun k x hx ↦ ?_⟩
  · dsimp only [β]; split_ifs with hM
    · exact le_trans (by positivity)
        (Finset.le_sup' (fun m ↦ ‖b_lo k m‖ ^ ρ + ‖b_hi k m‖ ^ ρ) (Finset.mem_univ ⟨0, hM⟩))
    · exact le_rfl
  · obtain ⟨m, hm⟩ := mem_iUnion.1 (hS k hx)
    have hsup : ‖b_lo k m‖ ^ ρ + ‖b_hi k m‖ ^ ρ ≤ β k := by
      dsimp only [β]; rw [dite_eq_left m.pos]
      exact Finset.le_sup' (fun m' ↦ ‖b_lo k m'‖ ^ ρ + ‖b_hi k m'‖ ^ ρ) (Finset.mem_univ m)
    rw [zero_mul, zero_add]
    exact (piLp_norm_rpow_le_sum_of_sandwich hρ (hBound k m x hm)).trans hsup

/-- Global pure-slope norm linearization `(α, 0)` induced by partition-wise linear upper and lower
bounding maps `A_lo, A_hi`. -/
theorem hasGlobalNormLinearization_of_linearBounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)]
    {X : Set E} {f : E → PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ)} {N : ℕ}
    (c : Fin N → E) {M : ℕ} (S : Fin M → Set E) (hS : X ⊆ ⋃ m, S m)
    (A_lo A_hi : Fin N → Fin M → (E →L[ℝ] PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ)))
    (hBound : ∀ k : Fin N, ∀ m : Fin M, ∀ x ∈ S m, ∀ i : Fin q,
      (A_lo k m (x - c k)) i ≤ (f x - f (c k)) i ∧
      (f x - f (c k)) i ≤ (A_hi k m (x - c k)) i) :
    let α : Fin N → ℝ := fun k ↦ if hM : 0 < M then
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun m ↦ ‖A_lo k m‖ ^ ρ + ‖A_hi k m‖ ^ ρ)
      else 0
    HasGlobalNormLinearization ρ X f c α (fun _ ↦ 0) := by
  intro α
  rw [hasGlobalNormLinearization_def, ← hasLocalNormLinearization_def (R := fun _ ↦ X)]
  exact hasLocalNormLinearization_of_linearBounds hρ (fun _ ↦ X) c (fun _ ↦ S) (fun _ ↦ hS)
    A_lo A_hi hBound

/-- Global pure-bias norm linearization `(0, β)` induced by partition-wise constant upper and
lower bounding vectors `b_lo, b_hi`. -/
theorem hasGlobalNormLinearization_of_constBounds {E : Type*} [NormedAddCommGroup E] {q : ℕ}
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)]
    {X : Set E} {f : E → PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ)} {N : ℕ}
    (c : Fin N → E) {M : ℕ} (S : Fin M → Set E) (hS : X ⊆ ⋃ m, S m)
    (b_lo b_hi : Fin N → Fin M → PiLp (ENNReal.ofReal ρ) (fun _ : Fin q ↦ ℝ))
    (hBound : ∀ k : Fin N, ∀ m : Fin M, ∀ x ∈ S m, ∀ i : Fin q,
      (b_lo k m) i ≤ (f x - f (c k)) i ∧ (f x - f (c k)) i ≤ (b_hi k m) i) :
    let β : Fin N → ℝ := fun k ↦ if hM : 0 < M then
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun m ↦ ‖b_lo k m‖ ^ ρ + ‖b_hi k m‖ ^ ρ)
      else 0
    HasGlobalNormLinearization ρ X f c (fun _ ↦ 0) β := by
  intro β
  rw [hasGlobalNormLinearization_def, ← hasLocalNormLinearization_def (R := fun _ ↦ X)]
  exact hasLocalNormLinearization_of_constBounds hρ (fun _ ↦ X) c (fun _ ↦ S) (fun _ ↦ hS)
    b_lo b_hi hBound

/-- Combining per-location pure-slope `(α k, 0)` and pure-bias `(0, β k)` global
norm-linearization certificates into a single global certificate for any binary selection
`useBeta : Fin N → Bool`. -/
theorem hasGlobalNormLinearization_of_binaryChoice {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {ρ : ℝ} {X : Set E} {f : E → F} {N : ℕ} {c : Fin N → E}
    {α β : Fin N → ℝ} (hα : HasGlobalNormLinearization ρ X f c α (fun _ ↦ 0))
    (hβ : HasGlobalNormLinearization ρ X f c (fun _ ↦ 0) β) (useBeta : Fin N → Bool) :
    HasGlobalNormLinearization ρ X f c (fun k ↦ if useBeta k then 0 else α k)
      (fun k ↦ if useBeta k then β k else 0) := by
  rw [hasGlobalNormLinearization_def] at hα hβ ⊢
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k x hx ↦ ?_⟩
  · cases useBeta k with | false => simp [hα.1 k] | true => simp
  · cases useBeta k with | false => simp | true => simp [hβ.2.1 k]
  · cases useBeta k with
    | false => simpa using hα.2.2 k x hx
    | true => simpa using hβ.2.2 k x hx

/-- Subset form of `hasGlobalNormLinearization_of_binaryChoice`: replacing `(α k, 0)` with
`(0, β k)` on a subset `S : Finset (Fin N)`. -/
theorem hasGlobalNormLinearization_of_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {ρ : ℝ} {X : Set E} {f : E → F} {N : ℕ} {c : Fin N → E}
    {α β : Fin N → ℝ} (hα : HasGlobalNormLinearization ρ X f c α (fun _ ↦ 0))
    (hβ : HasGlobalNormLinearization ρ X f c (fun _ ↦ 0) β) (S : Finset (Fin N)) :
    HasGlobalNormLinearization ρ X f c (fun k ↦ if k ∈ S then 0 else α k)
      (fun k ↦ if k ∈ S then β k else 0) := by
  classical
  simpa using hasGlobalNormLinearization_of_binaryChoice hα hβ (fun k ↦ decide (k ∈ S))

/-- Combining per-location pure-slope `(α k, 0)` and pure-bias `(0, β k)` local
norm-linearization certificates into a single local certificate for any binary selection
`useBeta : Fin N → Bool`. -/
theorem hasLocalNormLinearization_of_binaryChoice {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {ρ : ℝ} {N : ℕ} {R : Fin N → Set E} {f : E → F} {c : Fin N → E}
    {α β : Fin N → ℝ} (hα : HasLocalNormLinearization ρ R f c α (fun _ ↦ 0))
    (hβ : HasLocalNormLinearization ρ R f c (fun _ ↦ 0) β) (useBeta : Fin N → Bool) :
    HasLocalNormLinearization ρ R f c (fun k ↦ if useBeta k then 0 else α k)
      (fun k ↦ if useBeta k then β k else 0) := by
  rw [hasLocalNormLinearization_def] at hα hβ ⊢
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k x hx ↦ ?_⟩
  · cases useBeta k with | false => simp [hα.1 k] | true => simp
  · cases useBeta k with | false => simp | true => simp [hβ.2.1 k]
  · cases useBeta k with
    | false => simpa using hα.2.2 k x hx
    | true => simpa using hβ.2.2 k x hx

/-- Subset form of `hasLocalNormLinearization_of_binaryChoice`: replacing `(α k, 0)` with
`(0, β k)` on a subset `S : Finset (Fin N)`. -/
theorem hasLocalNormLinearization_of_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {ρ : ℝ} {N : ℕ} {R : Fin N → Set E} {f : E → F} {c : Fin N → E}
    {α β : Fin N → ℝ} (hα : HasLocalNormLinearization ρ R f c α (fun _ ↦ 0))
    (hβ : HasLocalNormLinearization ρ R f c (fun _ ↦ 0) β) (S : Finset (Fin N)) :
    HasLocalNormLinearization ρ R f c (fun k ↦ if k ∈ S then 0 else α k)
      (fun k ↦ if k ∈ S then β k else 0) := by
  classical
  simpa using hasLocalNormLinearization_of_binaryChoice hα hβ (fun k ↦ decide (k ∈ S))

end BoundPropagation

/-! ### 2. Sorted Prefix Bound Selection: Soundness and Global Subset Optimality (Algorithm 1) -/

section Algorithm1

/-- Unexponentiated initial bound $\alpha_{\max} (\theta + \theta_d)$, omitting the $1/\rho$
exponent on $\alpha_{\max}$. -/
def alg1InitialBound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (α : Fin N → ℝ) (θ : ℝ) : ℝ :=
  (if hN : 0 < N then Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α else 0) *
    (θ + quantizationError ρ μ R c)

/-- Definitional equation for `alg1InitialBound`. -/
theorem alg1InitialBound_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (α : Fin N → ℝ) (θ : ℝ) :
    alg1InitialBound ρ μ R c α θ =
      (if hN : 0 < N then Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α else 0) *
        (θ + quantizationError ρ μ R c) := rfl

/-- Pure-slope initial bound ($k = 0$ candidate) $\alpha_{\max}^{1/\rho} (\theta + \theta_d)$. -/
def alg1FixedInitial {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (α : Fin N → ℝ) (θ : ℝ) : ℝ :=
  (if hN : 0 < N then Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α else 0) ^ (1 / ρ) *
    (θ + quantizationError ρ μ R c)

/-- Definitional equation for `alg1FixedInitial`. -/
theorem alg1FixedInitial_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (α : Fin N → ℝ) (θ : ℝ) :
    alg1FixedInitial ρ μ R c α θ =
      (if hN : 0 < N then Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α else 0) ^ (1 / ρ) *
        (θ + quantizationError ρ μ R c) := rfl

/-- Permuted slope vector `α ∘ σ` extended with `0` at index `N`. -/
def alg1ExtendedAlpha {N : ℕ} (α : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin (N + 1)) : ℝ :=
  if hk : (k : ℕ) < N then α (σ ⟨k, hk⟩) else 0

/-- Definitional equation for `alg1ExtendedAlpha`. -/
theorem alg1ExtendedAlpha_def {N : ℕ} (α : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (k : Fin (N + 1)) :
    alg1ExtendedAlpha α σ k = if hk : (k : ℕ) < N then α (σ ⟨k, hk⟩) else 0 := rfl

/-- Cumulative bias sum $b_k = \sum_{j < k} \mathbb{P}(\mathcal{R}_{\sigma(j)}) \beta_{\sigma(j)}$
after replacing the first $k$ permuted slopes with biases. -/
def alg1PartialBias {E : Type*} [MeasurableSpace E] (μ : Measure E) {N : ℕ}
    (R : Fin N → Set E) (β : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin (N + 1)) : ℝ :=
  ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then (μ (R (σ j))).toReal * β (σ j) else 0

/-- Definitional equation for `alg1PartialBias`. -/
theorem alg1PartialBias_def {E : Type*} [MeasurableSpace E] (μ : Measure E) {N : ℕ}
    (R : Fin N → Set E) (β : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin (N + 1)) :
    alg1PartialBias μ R β σ k =
      ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then (μ (R (σ j))).toReal * β (σ j) else 0 := rfl

/-- Prefix candidate bound at step `k : Fin (N + 1)`:
$\big(\alpha_{\mathrm{ext}}(k) (\theta + \theta_d)^\rho + b_k\big)^{1/\rho}$. -/
def alg1Candidate {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ) (μ : Measure E)
    {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (θ : ℝ) (α β : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (k : Fin (N + 1)) : ℝ :=
  (alg1ExtendedAlpha α σ k * (θ + quantizationError ρ μ R c) ^ ρ +
    alg1PartialBias μ R β σ k) ^ (1 / ρ)

/-- Definitional equation for `alg1Candidate`. -/
theorem alg1Candidate_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (θ : ℝ) (α β : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (k : Fin (N + 1)) :
    alg1Candidate ρ μ R c θ α β σ k =
      (alg1ExtendedAlpha α σ k * (θ + quantizationError ρ μ R c) ^ ρ +
        alg1PartialBias μ R β σ k) ^ (1 / ρ) := rfl

/-- Worst-case pushforward bound induced by replacing `(α j, 0)` with `(0, β j)` for `j ∈ S`. -/
def alg1SubsetBound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ) (μ : Measure E)
    {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (θ : ℝ) (α β : Fin N → ℝ)
    (S : Finset (Fin N)) : ℝ :=
  ((if hN : 0 < N then
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ if j ∈ S then 0 else α j)
    else 0) * (θ + quantizationError ρ μ R c) ^ ρ +
    ∑ j ∈ S, (μ (R j)).toReal * β j) ^ (1 / ρ)

/-- Definitional equation for `alg1SubsetBound`. -/
theorem alg1SubsetBound_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (θ : ℝ) (α β : Fin N → ℝ)
    (S : Finset (Fin N)) :
    alg1SubsetBound ρ μ R c θ α β S =
      ((if hN : 0 < N then
          Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ if j ∈ S then 0 else α j)
        else 0) * (θ + quantizationError ρ μ R c) ^ ρ +
        ∑ j ∈ S, (μ (R j)).toReal * β j) ^ (1 / ρ) := rfl

/-- Optimal prefix bound minimizing `alg1Candidate` over all `k : Fin (N + 1)`. -/
def repairedAlg1Bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (θ : ℝ) (α β : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (alg1Candidate ρ μ R c θ α β σ)

/-- Definitional equation for `repairedAlg1Bound`. -/
theorem repairedAlg1Bound_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (θ : ℝ) (α β : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    repairedAlg1Bound ρ μ R c θ α β σ =
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (alg1Candidate ρ μ R c θ α β σ) := rfl

private lemma sup'_perm_eq {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (hSort : Antitone (α ∘ σ)) :
    Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α = α (σ ⟨0, hN⟩) := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (Finset.le_sup' α (Finset.mem_univ (σ ⟨0, hN⟩)))
  have h0 : (⟨0, hN⟩ : Fin N) ≤ σ.symm i := Fin.mk_le_mk.2 (Nat.zero_le _)
  simpa using hSort h0

/-- At `k = 0`, when `α ≥ 0` and `α ∘ σ` is antitone, `alg1Candidate` equals
`alg1FixedInitial`. -/
theorem alg1Candidate_zero_eq_alg1FixedInitial {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {ρ : ℝ} (hρ : 0 < ρ) (μ : Measure E) {N : ℕ}
    (R : Fin N → Set E) (c : Fin N → E) {θ : ℝ} (hθ : 0 ≤ θ) {α : Fin N → ℝ}
    (hα : ∀ j, 0 ≤ α j) (β : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (hSort : Antitone (α ∘ σ)) :
    alg1Candidate ρ μ R c θ α β σ 0 = alg1FixedInitial ρ μ R c α θ := by
  rw [alg1Candidate_def, alg1FixedInitial_def]
  have hbias : alg1PartialBias μ R β σ 0 = 0 := by simp [alg1PartialBias_def]
  have hα_ext : alg1ExtendedAlpha α σ 0 =
      if hN : 0 < N then Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α else 0 := by
    rw [alg1ExtendedAlpha_def, Fin.val_zero]
    split_ifs with hN
    · exact (sup'_perm_eq hN α σ hSort).symm
    · rfl
  rw [hbias, add_zero, hα_ext]
  set αMax : ℝ := if hN : 0 < N then Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α else 0
  have hαMax : 0 ≤ αMax := by
    dsimp only [αMax]; split_ifs with hN
    · exact le_trans (hα ⟨0, hN⟩) (Finset.le_sup' α (Finset.mem_univ ⟨0, hN⟩))
    · exact le_rfl
  have hθd : 0 ≤ θ + quantizationError ρ μ R c := add_nonneg hθ (quantizationError_nonneg _ _ _ _)
  rw [Real.mul_rpow hαMax (Real.rpow_nonneg hθd ρ), ← Real.rpow_mul hθd,
    mul_one_div_cancel hρ.ne', Real.rpow_one]

/-- Every subset bound `alg1SubsetBound` upper-bounds `worstCasePushforwardDist`. -/
theorem worstCasePushforwardDist_le_alg1SubsetBound {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) {α β : Fin N → ℝ}
    (hα : HasGlobalNormLinearization ρ X f c α (fun _ ↦ 0))
    (hβ : HasGlobalNormLinearization ρ X f c (fun _ ↦ 0) β) {θ : ℝ} (hθ : 0 ≤ θ)
    (S : Finset (Fin N)) :
    worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤
      alg1SubsetBound ρ μ R c θ α β S := by
  have hN : 0 < N := pos_of_isFiniteMomentProb_isPartitionOf hμ hR.1
  have hthm := ambiguityBall_pushforward_bound hρ hf hμ hR c
    (hasGlobalNormLinearization_of_subset hα hβ S) hθ
  dsimp only at hthm
  rw [alg1SubsetBound_def, dite_eq_left hN]
  have hsum : (∑ k : Fin N, (μ (R k)).toReal * (if k ∈ S then β k else 0)) =
      ∑ k ∈ S, (μ (R k)).toReal * β k := by
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
  rwa [hsum] at hthm

/-- When `α ≥ 0` and `α ∘ σ` is antitone, every candidate `alg1Candidate k` equals
`alg1SubsetBound` on the prefix of the first `k` sorted locations. -/
theorem alg1SubsetBound_eq_alg1Candidate {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ρ : ℝ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (θ : ℝ)
    {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) (β : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (hSort : Antitone (α ∘ σ)) (k : Fin (N + 1)) :
    let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ (σ.symm i : ℕ) < (k : ℕ)
    alg1SubsetBound ρ μ R c θ α β S = alg1Candidate ρ μ R c θ α β σ k := by
  intro S
  rw [alg1SubsetBound_def, alg1Candidate_def]
  have hbias : (∑ j ∈ S, (μ (R j)).toReal * β j) = alg1PartialBias μ R β σ k := by
    rw [Finset.sum_filter, alg1PartialBias_def]
    exact Fintype.sum_equiv σ.symm
      (fun i ↦ if (σ.symm i : ℕ) < (k : ℕ) then (μ (R i)).toReal * β i else 0)
      (fun j ↦ if (j : ℕ) < (k : ℕ) then (μ (R (σ j))).toReal * β (σ j) else 0)
      fun i ↦ by simp only [Equiv.apply_symm_apply]
  have halpha :
      (if hN : 0 < N then
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ if j ∈ S then 0 else α j)
      else 0) = alg1ExtendedAlpha α σ k := by
    rw [alg1ExtendedAlpha_def]
    by_cases hk : (k : ℕ) < N
    · have hN : 0 < N := Nat.zero_lt_of_lt hk
      rw [dite_eq_left hN, dite_eq_left hk]
      let k' : Fin N := ⟨k, hk⟩
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]; exact hα (σ k')
        · simp only [hi, ↓reduceIte]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          have hle : k' ≤ σ.symm i := Fin.mk_le_mk.2 hi
          simpa [k'] using hSort hle
      · have hk'_notMem : σ k' ∉ S := by simp [S, k']
        simpa [hk'_notMem, k'] using
          Finset.le_sup' (fun j ↦ if j ∈ S then 0 else α j) (Finset.mem_univ (σ k'))
    · have hk_eq : (k : ℕ) = N := by omega
      rw [dite_eq_right hk]
      split_ifs with hN
      · refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
        · have hi : i ∈ S := by simp [S, hk_eq]
          simp [hi]
        · have hmem : (⟨0, hN⟩ : Fin N) ∈ S := by simp [S, hk_eq]
          simpa [hmem] using
            Finset.le_sup' (fun j ↦ if j ∈ S then 0 else α j) (Finset.mem_univ ⟨0, hN⟩)
      · rfl
  rw [halpha, hbias]

/-- **Soundness of sorted prefix candidates**: every candidate `alg1Candidate` at step
`k : Fin (N + 1)` upper-bounds `worstCasePushforwardDist` whenever `α ∘ σ` is antitone. -/
theorem worstCasePushforwardDist_le_alg1Candidate {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) {α β : Fin N → ℝ}
    (hα : HasGlobalNormLinearization ρ X f c α (fun _ ↦ 0))
    (hβ : HasGlobalNormLinearization ρ X f c (fun _ ↦ 0) β) {θ : ℝ} (hθ : 0 ≤ θ)
    (σ : Equiv.Perm (Fin N)) (hSort : Antitone (α ∘ σ)) (k : Fin (N + 1)) :
    worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤
      alg1Candidate ρ μ R c θ α β σ k := by
  rw [← alg1SubsetBound_eq_alg1Candidate ρ μ R c θ hα.1 β σ hSort k]
  exact worstCasePushforwardDist_le_alg1SubsetBound hρ hf hμ hR c hα hβ hθ _

/-- **Soundness of the minimum prefix bound**: `repairedAlg1Bound` upper-bounds
`worstCasePushforwardDist` whenever `α ∘ σ` is antitone. -/
theorem worstCasePushforwardDist_le_repairedAlg1Bound {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) {α β : Fin N → ℝ}
    (hα : HasGlobalNormLinearization ρ X f c α (fun _ ↦ 0))
    (hβ : HasGlobalNormLinearization ρ X f c (fun _ ↦ 0) β) {θ : ℝ} (hθ : 0 ≤ θ)
    (σ : Equiv.Perm (Fin N)) (hSort : Antitone (α ∘ σ)) :
    worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤
      repairedAlg1Bound ρ μ R c θ α β σ := by
  rw [repairedAlg1Bound_def]
  exact Finset.le_inf' _ _ fun k _ ↦
    worstCasePushforwardDist_le_alg1Candidate hρ hf hμ hR c hα hβ hθ σ hSort k

/-- **Global subset optimality (inequality)**: for any permutation `σ`, `repairedAlg1Bound` is at
most `alg1SubsetBound` for every subset `S : Finset (Fin N)`. -/
theorem repairedAlg1Bound_le_subsetBound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ρ : ℝ} (hρ : 1 ≤ ρ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E)
    {θ : ℝ} (hθ : 0 ≤ θ) {α β : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j)
    (σ : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    repairedAlg1Bound ρ μ R c θ α β σ ≤ alg1SubsetBound ρ μ R c θ α β S := by
  classical
  rw [repairedAlg1Bound_def]
  have hθd : 0 ≤ (θ + quantizationError ρ μ R c) ^ ρ :=
    Real.rpow_nonneg (add_nonneg hθ (quantizationError_nonneg _ _ _ _)) ρ
  let T : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ σ j ∉ S
  by_cases hT : T.Nonempty
  · let k₀ : Fin N := T.min' hT
    have hk₀_notMem : σ k₀ ∉ S := (Finset.mem_filter.1 (T.min'_mem hT)).2
    have hN : 0 < N := k₀.pos
    let k : Fin (N + 1) := k₀.castSucc
    refine (Finset.inf'_le (alg1Candidate ρ μ R c θ α β σ) (Finset.mem_univ k)).trans ?_
    rw [alg1Candidate_def, alg1SubsetBound_def, dite_eq_left hN]
    have hα_le : alg1ExtendedAlpha α σ k ≤
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ if j ∈ S then 0 else α j) := by
      rw [alg1ExtendedAlpha_def, Fin.val_castSucc, dite_eq_left k₀.isLt]
      simpa [hk₀_notMem] using
        Finset.le_sup' (fun j ↦ if j ∈ S then 0 else α j) (Finset.mem_univ (σ k₀))
    have hbias_le : alg1PartialBias μ R β σ k ≤ ∑ j ∈ S, (μ (R j)).toReal * β j := by
      rw [alg1PartialBias_def, ← Finset.sum_filter]
      let F : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < (k : ℕ)
      have hsub : F.image σ ⊆ S := by
        rintro i hi
        obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.1 hi
        by_contra hnot
        exact absurd (T.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hnot⟩))
          (not_le_of_gt (Finset.mem_filter.1 hjF).2)
      rw [← Finset.sum_image (f := fun i ↦ (μ (R i)).toReal * β i)
        (fun a _ b _ hab ↦ σ.injective hab)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (hβ i)
    have hbase_nonneg : 0 ≤ alg1ExtendedAlpha α σ k * (θ + quantizationError ρ μ R c) ^ ρ +
        alg1PartialBias μ R β σ k := by
      rw [alg1PartialBias_def]
      refine add_nonneg (mul_nonneg ?_ hθd) (Finset.sum_nonneg fun j _ ↦ ?_)
      · rw [alg1ExtendedAlpha_def]; split_ifs <;> [exact hα _; exact le_rfl]
      · split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (hβ _); exact le_rfl]
    have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
    exact Real.rpow_le_rpow hbase_nonneg
      (add_le_add (mul_le_mul_of_nonneg_right hα_le hθd) hbias_le) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    have hall : ∀ i : Fin N, i ∈ S := fun i ↦ by
      have hnot : σ.symm i ∉ T := by rw [hT]; simp
      by_contra hi
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hi⟩)
    let k : Fin (N + 1) := Fin.last N
    refine (Finset.inf'_le (alg1Candidate ρ μ R c θ α β σ) (Finset.mem_univ k)).trans ?_
    rw [alg1Candidate_def, alg1SubsetBound_def]
    have hα_ext : alg1ExtendedAlpha α σ k = 0 := by
      rw [alg1ExtendedAlpha_def, dite_eq_right (by simp [k])]
    have hα_sub : (if hN : 0 < N then
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ if j ∈ S then 0 else α j)
      else 0) = 0 := by
      split_ifs with hN
      · refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by simp [hall j]) ?_
        simpa [hall ⟨0, hN⟩] using
          Finset.le_sup' (fun j ↦ if j ∈ S then 0 else α j) (Finset.mem_univ ⟨0, hN⟩)
      · rfl
    have hbias_eq : alg1PartialBias μ R β σ k = ∑ j ∈ S, (μ (R j)).toReal * β j := by
      rw [alg1PartialBias_def]
      have hlt : ∀ j : Fin N, (j : ℕ) < (k : ℕ) := fun j ↦ j.isLt
      simp only [hlt, ↓reduceIte]
      rw [Finset.eq_univ_iff_forall.2 hall]
      exact Fintype.sum_equiv σ (fun j ↦ (μ (R (σ j))).toReal * β (σ j))
        (fun i ↦ (μ (R i)).toReal * β i) fun _ ↦ rfl
    rw [hα_ext, hα_sub, hbias_eq]

/-- **Global subset optimality (exact minimum)**: when `α ∘ σ` is antitone, `repairedAlg1Bound`
equals the infimum of `alg1SubsetBound` over all subsets `S : Finset (Fin N)`. -/
theorem repairedAlg1Bound_eq_sInf_subset {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ρ : ℝ} (hρ : 1 ≤ ρ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E)
    {θ : ℝ} (hθ : 0 ≤ θ) {α β : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j)
    (σ : Equiv.Perm (Fin N)) (hSort : Antitone (α ∘ σ)) :
    repairedAlg1Bound ρ μ R c θ α β σ =
      sInf {v : ℝ | ∃ S : Finset (Fin N), v = alg1SubsetBound ρ μ R c θ α β S} := by
  let U : Set ℝ := {v : ℝ | ∃ S : Finset (Fin N), v = alg1SubsetBound ρ μ R c θ α β S}
  have hU_bdd : BddBelow U := ⟨repairedAlg1Bound ρ μ R c θ α β σ, by
    rintro v ⟨S, rfl⟩; exact repairedAlg1Bound_le_subsetBound hρ μ R c hθ hα hβ σ S⟩
  refine le_antisymm (le_csInf ⟨_, ∅, rfl⟩ fun v ⟨S, hv⟩ ↦
    hv ▸ repairedAlg1Bound_le_subsetBound hρ μ R c hθ hα hβ σ S) ?_
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ _⟩ (alg1Candidate ρ μ R c θ α β σ)
  rw [repairedAlg1Bound_def, hk, ← alg1SubsetBound_eq_alg1Candidate ρ μ R c θ hα β σ hSort k]
  exact csInf_le hU_bdd ⟨_, rfl⟩

/-- Permutation-free canonical optimal Algorithm 1 bound obtained by sorting `α` in descending
order via `Tuple.sortDesc α`. -/
def alg1OptBound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ) (μ : Measure E)
    {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (θ : ℝ) (α β : Fin N → ℝ) : ℝ :=
  repairedAlg1Bound ρ μ R c θ α β (Tuple.sortDesc α)

/-- Definitional equation for `alg1OptBound`. -/
theorem alg1OptBound_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (θ : ℝ) (α β : Fin N → ℝ) :
    alg1OptBound ρ μ R c θ α β = repairedAlg1Bound ρ μ R c θ α β (Tuple.sortDesc α) :=
  rfl

/-- **Soundness of the canonical Algorithm 1 bound**: `alg1OptBound` upper-bounds
`worstCasePushforwardDist` without requiring an externally supplied sorting permutation. -/
theorem worstCasePushforwardDist_le_alg1OptBound {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) {α β : Fin N → ℝ}
    (hα : HasGlobalNormLinearization ρ X f c α (fun _ ↦ 0))
    (hβ : HasGlobalNormLinearization ρ X f c (fun _ ↦ 0) β) {θ : ℝ} (hθ : 0 ≤ θ) :
    worstCasePushforwardDist ρ X f μ (quantizedDist μ R c) θ ≤
      alg1OptBound ρ μ R c θ α β :=
  worstCasePushforwardDist_le_repairedAlg1Bound hρ hf hμ hR c hα hβ hθ (Tuple.sortDesc α)
    (Tuple.antitone_sortDesc α)

/-- **Global subset optimality (inequality) for `alg1OptBound`**: `alg1OptBound` is at most
`alg1SubsetBound` for every subset `S : Finset (Fin N)`. -/
theorem alg1OptBound_le_subsetBound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ρ : ℝ} (hρ : 1 ≤ ρ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E)
    {θ : ℝ} (hθ : 0 ≤ θ) {α β : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j)
    (S : Finset (Fin N)) :
    alg1OptBound ρ μ R c θ α β ≤ alg1SubsetBound ρ μ R c θ α β S :=
  repairedAlg1Bound_le_subsetBound hρ μ R c hθ hα hβ (Tuple.sortDesc α) S

/-- **Global subset optimality (exact minimum) for `alg1OptBound`**: `alg1OptBound` equals the
infimum of `alg1SubsetBound` over all subsets `S : Finset (Fin N)`. -/
theorem alg1OptBound_eq_sInf_subset {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ρ : ℝ} (hρ : 1 ≤ ρ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E)
    {θ : ℝ} (hθ : 0 ≤ θ) {α β : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) :
    alg1OptBound ρ μ R c θ α β =
      sInf {v : ℝ | ∃ S : Finset (Fin N), v = alg1SubsetBound ρ μ R c θ α β S} :=
  repairedAlg1Bound_eq_sInf_subset hρ μ R c hθ hα hβ (Tuple.sortDesc α)
    (Tuple.antitone_sortDesc α)

/-- Witness showing that the unexponentiated initial bound `alg1InitialBound` (omitting the
`1 / ρ` exponent on `α_max`) can strictly underestimate `worstCasePushforwardDist` when `ρ > 1`
and `α_max < 1`. -/
theorem alg1InitialBound_lt_worstCasePushforwardDist_witness :
    let E := ℝ
    let ρ : ℝ := 2
    let f : E → E := fun x ↦ (1 / 2 : ℝ) * x
    let μ : Measure E := Measure.dirac 0
    let R : Fin 1 → Set E := fun _ ↦ Set.univ
    let c : Fin 1 → E := fun _ ↦ 0
    let α : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let θ : ℝ := 1
    HasGlobalNormLinearization ρ Set.univ f c α (fun _ ↦ 0) ∧
    alg1InitialBound ρ μ R c α θ = 1 / 4 ∧
    alg1FixedInitial ρ μ R c α θ = 1 / 2 ∧
    alg1InitialBound ρ μ R c α θ <
      worstCasePushforwardDist ρ Set.univ f μ (quantizedDist μ R c) θ := by
  intro E ρ f μ R c α θ
  have hρ : (1 : ℝ) ≤ ρ := by norm_num
  have hlin : HasGlobalNormLinearization ρ Set.univ f c α (fun _ ↦ 0) := by
    rw [hasGlobalNormLinearization_def]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl, fun _ x _ ↦ ?_⟩
    dsimp only [f, c, α, ρ]
    have hle : ‖(1 / 2 : ℝ) * x - (1 / 2 : ℝ) * 0‖ ^ (2 : ℝ) ≤
        ((1 / 2 : ℝ) * ‖x‖) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _)
        (by rw [mul_zero, sub_zero, norm_mul, Real.norm_of_nonneg (by norm_num)]) (by norm_num)
    refine hle.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (norm_nonneg x), add_zero]; norm_num
  have hR : IsMeasurablePartitionOf Set.univ R :=
    ⟨⟨fun _ _ _ ↦ trivial, by ext x; simp [R], fun i j hij ↦
      (hij (Subsingleton.elim i j)).elim⟩, fun _ ↦ MeasurableSet.univ⟩
  have hq : quantizedDist μ R c = Measure.dirac 0 := by
    rw [quantizedDist_eq_sum_dirac hR c (by simp [μ])]; simp [R, c]
  have herr : quantizationError ρ μ R c = 0 := by
    rw [quantizationError_def]; simp [R, c, μ, ρ]
  have hinit : alg1InitialBound ρ μ R c α θ = 1 / 4 := by
    simp [alg1InitialBound_def, α, θ, herr]
  have hfix : alg1FixedInitial ρ μ R c α θ = 1 / 2 := by
    rw [alg1FixedInitial_def, dite_eq_left zero_lt_one]
    have hsup : Finset.univ.sup' ⟨⟨0, zero_lt_one⟩, Finset.mem_univ _⟩ α = 1 / 4 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [α])
        (Finset.le_sup' α (Finset.mem_univ 0))
    rw [hsup, herr, add_zero, mul_one,
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    norm_num
  have hQ : Measure.dirac (1 : ℝ) ∈ ambiguityBall ρ Set.univ μ θ := by
    rw [mem_ambiguityBall_iff]
    refine ⟨Measure.dirac.isProbabilityMeasure, by simp, ?_⟩
    rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num), edist_dist, Real.dist_eq]; simp [θ]
  have hfin : worstCasePushforwardEDist ρ Set.univ f μ (quantizedDist μ R c) θ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ambiguityBall_pushforward_bound_edist hρ (by fun_prop)
        ⟨Measure.dirac.isProbabilityMeasure, by simp, TauCeti.hasFiniteMoment_dirac _ _⟩
        hR c hlin (by norm_num))
  have hW_ge : (1 / 2 : ℝ) ≤ worstCasePushforwardDist ρ Set.univ f μ (quantizedDist μ R c) θ := by
    have hle := wassersteinDist_map_le_worstCasePushforwardDist hfin hQ
    rw [hq, Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop),
      wassersteinDist_def, TauCeti.wassersteinEDist_dirac_dirac (by norm_num), edist_dist,
      Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _),
      show |f 1 - f 0| = 1 / 2 by norm_num [f]] at hle
    rwa [hq]
  exact ⟨hlin, hinit, hfix, by linarith⟩

/-- Witness showing that greedy early termination at the first non-decreasing candidate step can
miss the global minimum: for `f x = min (10 * x) 9` on `X = Set.Icc 0 1` with `ρ = 1`,
`R = ![Set.Icc 0 (1 / 2), Set.Ioc (1 / 2) 1]`, `c = ![0, 1]`, uniform two-point mass `μ` on
`{0, 1}`, and `θ = 2`, the tight global slope and bias suprema `α = ![10, 9]` and `β = ![9, 9]`
yield the candidate sequence `(20, 45 / 2, 9)`, which increases at `k = 1` before dropping to the
global minimum `9` at `k = 2`. -/
theorem alg1EarlyBreak_suboptimal_witness :
    let f : ℝ → ℝ := fun x ↦ min (10 * x) 9
    let X : Set ℝ := Set.Icc 0 1
    let ρ : ℝ := 1
    let R : Fin 2 → Set ℝ := ![Set.Icc 0 (1 / 2), Set.Ioc (1 / 2) 1]
    let c : Fin 2 → ℝ := ![0, 1]
    let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let α : Fin 2 → ℝ := ![10, 9]
    let β : Fin 2 → ℝ := ![9, 9]
    let θ : ℝ := 2
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    IsFiniteMomentProb ρ X μ ∧
    IsMeasurablePartitionOf X R ∧
    Measurable f ∧
    HasGlobalNormLinearization ρ X f c α (fun _ ↦ 0) ∧
    HasGlobalNormLinearization ρ X f c (fun _ ↦ 0) β ∧
    (∀ k : Fin 2,
      IsLeast {a : ℝ | 0 ≤ a ∧ ∀ x ∈ X, ‖f x - f (c k)‖ ^ ρ ≤ a * ‖x - c k‖ ^ ρ} (α k)) ∧
    (∀ k : Fin 2, IsLeast {b : ℝ | 0 ≤ b ∧ ∀ x ∈ X, ‖f x - f (c k)‖ ^ ρ ≤ b} (β k)) ∧
    Antitone (α ∘ σ) ∧
    alg1Candidate ρ μ R c θ α β σ 0 = 20 ∧
    alg1Candidate ρ μ R c θ α β σ 1 = 45 / 2 ∧
    alg1Candidate ρ μ R c θ α β σ 2 = 9 ∧
    repairedAlg1Bound ρ μ R c θ α β σ = 9 := by
  intro f X ρ R c μ α β θ σ
  have h0_X : (0 : ℝ) ∈ X := ⟨le_rfl, zero_le_one⟩
  have h1_X : (1 : ℝ) ∈ X := ⟨zero_le_one, le_rfl⟩
  have hμ : IsFiniteMomentProb ρ X μ := by
    rw [isFiniteMomentProb_def]
    let _ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
    refine ⟨inferInstance, ?_, ?_⟩
    · have hXc : MeasurableSet Xᶜ := measurableSet_Icc.compl
      simp [μ, Measure.dirac_apply' _ hXc, h0_X, h1_X]
    · let S : Finset ℝ := {0, 1}
      refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) (0 : ℝ) ?_
      have hSc : MeasurableSet {x : ℝ | x ∉ S} := S.measurableSet.compl
      have h0S : (0 : ℝ) ∉ {x : ℝ | x ∉ S} := by simp [S]
      have h1S : (1 : ℝ) ∉ {x : ℝ | x ∉ S} := by simp [S]
      rw [ae_iff]
      simp [μ, Measure.dirac_apply' _ hSc, indicator_of_notMem h0S, indicator_of_notMem h1S]
  have hR : IsMeasurablePartitionOf X R := by
    rw [isMeasurablePartitionOf_def, isPartitionOf_def]
    refine ⟨⟨Fin.forall_fin_two.2 ⟨Icc_subset_Icc_right (by norm_num),
        Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))⟩, ?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨measurableSet_Icc, measurableSet_Ioc⟩⟩
    · ext x
      simp only [mem_iUnion, Fin.exists_fin_two, R, Matrix.cons_val_zero, Matrix.cons_val_one, X]
      rw [← mem_union, Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)]
    · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h ↦ (h rfl).elim, fun _ ↦ ?_⟩,
        Fin.forall_fin_two.2 ⟨fun _ ↦ ?_, fun h ↦ (h rfl).elim⟩⟩
      · exact Set.disjoint_left.2 fun x hx0 hx1 ↦ not_lt_of_ge hx0.2 hx1.1
      · exact Set.disjoint_left.2 fun x hx1 hx0 ↦ not_lt_of_ge hx0.2 hx1.1
  have hf : Measurable f := (measurable_const.mul measurable_id).min measurable_const
  have hf_c0 : f (c 0) = 0 := by simp [f, c]
  have hf_c1 : f (c 1) = 9 := by dsimp [f, c]; norm_num
  have hf_nonneg : ∀ x ∈ X, 0 ≤ f x := fun x hx ↦
    le_min (by linarith [hx.1]) (by norm_num)
  have hα_ineq : ∀ k : Fin 2, ∀ x ∈ X, ‖f x - f (c k)‖ ^ ρ ≤ α k * ‖x - c k‖ ^ ρ := by
    refine Fin.forall_fin_two.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hf_c0]
      dsimp only [ρ, α, c]
      simp only [Matrix.cons_val_zero, sub_zero, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonneg (hf_nonneg x hx), abs_of_nonneg hx.1]
      exact min_le_left _ _
    · rw [hf_c1]
      have hfx_le : f x ≤ 9 := min_le_right _ _
      have hfx_ge : 9 * x ≤ f x := le_min (by linarith [hx.1]) (by linarith [hx.2])
      dsimp only [ρ, α, c]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.2 hfx_le), abs_of_nonpos (sub_nonpos.2 hx.2)]
      linarith
  have hβ_ineq : ∀ k : Fin 2, ∀ x ∈ X, ‖f x - f (c k)‖ ^ ρ ≤ β k := by
    refine Fin.forall_fin_two.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hf_c0]
      dsimp only [ρ, β]
      simp only [Matrix.cons_val_zero, sub_zero, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonneg (hf_nonneg x hx)]
      exact min_le_right _ _
    · rw [hf_c1]
      have hfx_le : f x ≤ 9 := min_le_right _ _
      have hfx_ge : 0 ≤ f x := hf_nonneg x hx
      dsimp only [ρ, β]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.2 hfx_le)]
      linarith
  have hα_pos : ∀ k : Fin 2, 0 ≤ α k := Fin.forall_fin_two.2 ⟨by norm_num [α], by norm_num [α]⟩
  have hβ_pos : ∀ k : Fin 2, 0 ≤ β k := Fin.forall_fin_two.2 ⟨by norm_num [β], by norm_num [β]⟩
  have hα : HasGlobalNormLinearization ρ X f c α (fun _ ↦ 0) := by
    rw [hasGlobalNormLinearization_def]
    exact ⟨hα_pos, fun _ ↦ le_rfl, fun k x hx ↦ (hα_ineq k x hx).trans_eq (add_zero _).symm⟩
  have hβ : HasGlobalNormLinearization ρ X f c (fun _ ↦ 0) β := by
    rw [hasGlobalNormLinearization_def]
    exact ⟨fun _ ↦ le_rfl, hβ_pos, fun k x hx ↦ (hβ_ineq k x hx).trans_eq (by ring)⟩
  have hα_least : ∀ k : Fin 2,
      IsLeast {a : ℝ | 0 ≤ a ∧ ∀ x ∈ X, ‖f x - f (c k)‖ ^ ρ ≤ a * ‖x - c k‖ ^ ρ} (α k) := by
    refine Fin.forall_fin_two.2 ⟨⟨⟨hα_pos 0, hα_ineq 0⟩, fun a ha ↦ ?_⟩,
      ⟨⟨hα_pos 1, hα_ineq 1⟩, fun a ha ↦ ?_⟩⟩
    · have hhalf : (1 / 2 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
      have hval := ha.2 (1 / 2) hhalf
      dsimp only [f, c, ρ, α] at hval ⊢
      simp only [Matrix.cons_val_zero, Real.rpow_one, Real.norm_eq_abs] at hval ⊢
      norm_num at hval
      linarith
    · have hval := ha.2 0 h0_X
      dsimp only [f, c, ρ, α] at hval ⊢
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.rpow_one,
        Real.norm_eq_abs] at hval ⊢
      norm_num at hval
      linarith
  have hβ_least : ∀ k : Fin 2,
      IsLeast {b : ℝ | 0 ≤ b ∧ ∀ x ∈ X, ‖f x - f (c k)‖ ^ ρ ≤ b} (β k) := by
    refine Fin.forall_fin_two.2 ⟨⟨⟨hβ_pos 0, hβ_ineq 0⟩, fun b hb ↦ ?_⟩,
      ⟨⟨hβ_pos 1, hβ_ineq 1⟩, fun b hb ↦ ?_⟩⟩
    · have hval := hb.2 1 h1_X
      dsimp only [f, c, ρ, β] at hval ⊢
      simp only [Matrix.cons_val_zero, Real.rpow_one, Real.norm_eq_abs] at hval ⊢
      norm_num at hval
      linarith
    · have hval := hb.2 0 h0_X
      dsimp only [f, c, ρ, β] at hval ⊢
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.rpow_one,
        Real.norm_eq_abs] at hval ⊢
      norm_num at hval
      linarith
  have hSort : Antitone (α ∘ σ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> [exact le_rfl; norm_num [α, σ];
      exact absurd hij (by decide); exact le_rfl]
  have h0_R0 : (0 : ℝ) ∈ R 0 := by simp [R]
  have h1_R0 : (1 : ℝ) ∉ R 0 := by simp [R]; norm_num
  have h0_R1 : (0 : ℝ) ∉ R 1 := by simp [R]
  have h1_R1 : (1 : ℝ) ∈ R 1 := by simp [R]; norm_num
  have hμR0 : μ (R 0) = 1 / 2 := by simp [μ, h0_R0, h1_R0]
  have hμR1 : μ (R 1) = 1 / 2 := by simp [μ, h0_R1, h1_R1]
  have herr : quantizationError ρ μ R c = 0 := by
    have hres0 : μ.restrict (R 0) = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.restrict_apply hs]
      by_cases hs0 : (0 : ℝ) ∈ s <;>
        simp [μ, Measure.dirac_apply' _ hs, hs0, h0_R0, h1_R0]
    have hres1 : μ.restrict (R 1) = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.restrict_apply hs]
      by_cases hs1 : (1 : ℝ) ∈ s <;>
        simp [μ, Measure.dirac_apply' _ hs, hs1, h0_R1, h1_R1]
    dsimp only [ρ]; rw [quantizationError_def, Fin.sum_univ_two, hres0, hres1]; simp [c]
  have hc0 : alg1Candidate ρ μ R c θ α β σ 0 = 20 := by
    dsimp only [ρ, α, θ, σ]
    rw [alg1Candidate_def, alg1ExtendedAlpha_def, alg1PartialBias_def, herr]; norm_num
  have hc1 : alg1Candidate ρ μ R c θ α β σ 1 = 45 / 2 := by
    dsimp only [ρ, α, β, θ, σ]
    rw [alg1Candidate_def, alg1ExtendedAlpha_def, alg1PartialBias_def, herr]
    simp [hμR0]; norm_num
  have hc2 : alg1Candidate ρ μ R c θ α β σ 2 = 9 := by
    dsimp only [ρ, β, θ, σ]
    rw [alg1Candidate_def, alg1ExtendedAlpha_def, alg1PartialBias_def, herr]
    simp [Fin.sum_univ_two, hμR0, hμR1]; norm_num
  have hrep : repairedAlg1Bound ρ μ R c θ α β σ = 9 := by
    rw [repairedAlg1Bound_def]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 2)).trans_eq hc2)
      (Finset.le_inf' _ _ fun k _ ↦ ?_)
    fin_cases k <;>
      [exact hc0.ge.trans' (by norm_num); exact hc1.ge.trans' (by norm_num); exact hc2.ge]
  exact ⟨hμ, hR, hf, hα, hβ, hα_least, hβ_least, hSort, hc0, hc1, hc2, hrep⟩

end Algorithm1

/-! ### 3. Zero-Ambiguity ($\theta = 0$) Optimal Binary Selection and Eq. (24) Comparison -/

section ZeroAmbiguitySelection

/-- Zero-ambiguity pushforward bound induced by replacing pure-slope `(α k, 0)` with pure-bias
`(0, β k)` on a subset `S : Finset (Fin N)`. -/
def zeroAmbiguitySubsetBound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ρ : ℝ)
    (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (α β : Fin N → ℝ)
    (S : Finset (Fin N)) : ℝ :=
  (∑ k : Fin N, (if k ∈ S then 0 else α k) * (∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) +
    ∑ k ∈ S, (μ (R k)).toReal * β k) ^ (1 / ρ)

/-- Definitional equation for `zeroAmbiguitySubsetBound`. -/
theorem zeroAmbiguitySubsetBound_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ρ : ℝ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E) (α β : Fin N → ℝ)
    (S : Finset (Fin N)) :
    zeroAmbiguitySubsetBound ρ μ R c α β S =
      (∑ k : Fin N, (if k ∈ S then 0 else α k) * (∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) +
        ∑ k ∈ S, (μ (R k)).toReal * β k) ^ (1 / ρ) :=
  rfl

/-- Cellwise optimal binary selection bound under zero ambiguity:
$\left(\sum_{k=1}^N \min\left(\alpha_k \int_{\mathcal{R}_k} \|x - c_k\|^\rho d\mu,\,
\mu(\mathcal{R}_k) \beta_k\right)\right)^{1/\rho}$. -/
def zeroAmbiguityOptimalBinaryBound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ρ : ℝ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E)
    (α β : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, min (α k * ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) ((μ (R k)).toReal * β k)) ^ (1 / ρ)

/-- Definitional equation for `zeroAmbiguityOptimalBinaryBound`. -/
theorem zeroAmbiguityOptimalBinaryBound_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (ρ : ℝ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E)
    (α β : Fin N → ℝ) :
    zeroAmbiguityOptimalBinaryBound ρ μ R c α β =
      (∑ k : Fin N, min (α k * ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ)
        ((μ (R k)).toReal * β k)) ^ (1 / ρ) :=
  rfl

private lemma zeroAmbiguitySubsetSum_eq_sum_ite {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (ρ : ℝ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E)
    (α β : Fin N → ℝ) (S : Finset (Fin N)) :
    ∑ k : Fin N, (if k ∈ S then 0 else α k) * (∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) +
      ∑ k ∈ S, (μ (R k)).toReal * β k =
    ∑ k : Fin N,
      if k ∈ S then (μ (R k)).toReal * β k else α k * ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ := by
  have h1 : (∑ k ∈ S, (μ (R k)).toReal * β k) =
      ∑ k : Fin N, if k ∈ S then (μ (R k)).toReal * β k else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ S <;> simp [hk]

private lemma exists_zeroAmbiguitySubsetBound_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (ρ : ℝ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E) (c : Fin N → E)
    (α β : Fin N → ℝ) :
    ∃ S : Finset (Fin N),
      zeroAmbiguitySubsetBound ρ μ R c α β S =
        zeroAmbiguityOptimalBinaryBound ρ μ R c α β := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦
    (μ (R k)).toReal * β k ≤ α k * ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ
  refine ⟨S, ?_⟩
  rw [zeroAmbiguitySubsetBound_def, zeroAmbiguitySubsetSum_eq_sum_ite,
    zeroAmbiguityOptimalBinaryBound_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]
    exact (min_eq_right (Finset.mem_filter.1 hk).2).symm
  · simp only [hk, ↓reduceIte]
    exact (min_eq_left (le_of_not_ge fun hle ↦
      hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, hle⟩))).symm

/-- Every subset bound `zeroAmbiguitySubsetBound` upper-bounds the pushforward Wasserstein
distance between `μ.map f` and `(quantizedDist μ R c).map f`. -/
theorem wassersteinDist_map_le_zeroAmbiguitySubsetBound {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E} (hμ : IsFiniteMomentProb ρ X μ)
    {N : ℕ} {R : Fin N → Set E} (hR : IsMeasurablePartitionOf X R) (c : Fin N → E)
    {α β : Fin N → ℝ} (hα : HasLocalNormLinearization ρ R f c α (fun _ ↦ 0))
    (hβ : HasLocalNormLinearization ρ R f c (fun _ ↦ 0) β) (S : Finset (Fin N)) :
    wassersteinDist ρ (μ.map f) ((quantizedDist μ R c).map f) ≤
      zeroAmbiguitySubsetBound ρ μ R c α β S := by
  have hthm := zeroAmbiguity_pushforward_bound hρ hf hμ hR c
    (hasLocalNormLinearization_of_subset hα hβ S)
  rw [zeroAmbiguitySubsetBound_def]
  have hsum : (∑ k : Fin N, (μ (R k)).toReal * (if k ∈ S then β k else 0)) =
      ∑ k ∈ S, (μ (R k)).toReal * β k := by
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
  rwa [hsum] at hthm

/-- **Soundness of optimal zero-ambiguity binary selection**: combining local pure-slope
`HasLocalNormLinearization ρ R f c α (fun _ ↦ 0)` and local pure-bias
`HasLocalNormLinearization ρ R f c (fun _ ↦ 0) β` certificates bounds the pushforward Wasserstein
distance by `zeroAmbiguityOptimalBinaryBound`. -/
theorem wassersteinDist_map_le_zeroAmbiguityOptimalBinaryBound {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {f : E → F} (hf : Measurable f) {μ : Measure E}
    (hμ : IsFiniteMomentProb ρ X μ) {N : ℕ} {R : Fin N → Set E}
    (hR : IsMeasurablePartitionOf X R) (c : Fin N → E) {α β : Fin N → ℝ}
    (hα : HasLocalNormLinearization ρ R f c α (fun _ ↦ 0))
    (hβ : HasLocalNormLinearization ρ R f c (fun _ ↦ 0) β) :
    wassersteinDist ρ (μ.map f) ((quantizedDist μ R c).map f) ≤
      zeroAmbiguityOptimalBinaryBound ρ μ R c α β := by
  obtain ⟨S, hS⟩ := exists_zeroAmbiguitySubsetBound_eq ρ μ R c α β
  rw [← hS]
  exact wassersteinDist_map_le_zeroAmbiguitySubsetBound hρ hf hμ hR c hα hβ S

/-- **Zero-ambiguity subset optimality (inequality)**: `zeroAmbiguityOptimalBinaryBound` is at
most `zeroAmbiguitySubsetBound` for every subset `S : Finset (Fin N)`. -/
theorem zeroAmbiguityOptimalBinaryBound_le_subsetBound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {ρ : ℝ} (hρ : 1 ≤ ρ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E)
    (c : Fin N → E) {α β : Fin N → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (S : Finset (Fin N)) :
    zeroAmbiguityOptimalBinaryBound ρ μ R c α β ≤
      zeroAmbiguitySubsetBound ρ μ R c α β S := by
  rw [zeroAmbiguityOptimalBinaryBound_def, zeroAmbiguitySubsetBound_def,
    zeroAmbiguitySubsetSum_eq_sum_ite]
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hnonneg : 0 ≤ ∑ k : Fin N,
      min (α k * ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) ((μ (R k)).toReal * β k) :=
    Finset.sum_nonneg fun k _ ↦ le_min
      (mul_nonneg (hα k) (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ))
      (mul_nonneg ENNReal.toReal_nonneg (hβ k))
  refine Real.rpow_le_rpow hnonneg (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]; exact min_le_right _ _
  · simp only [hk, ↓reduceIte]; exact min_le_left _ _

/-- **Zero-ambiguity subset optimality (exact minimum)**: `zeroAmbiguityOptimalBinaryBound` equals
the infimum of `zeroAmbiguitySubsetBound` over all subsets `S : Finset (Fin N)`. -/
theorem zeroAmbiguityOptimalBinaryBound_eq_sInf_subset {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {ρ : ℝ} (hρ : 1 ≤ ρ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E)
    (c : Fin N → E) {α β : Fin N → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) :
    zeroAmbiguityOptimalBinaryBound ρ μ R c α β =
      sInf {v : ℝ | ∃ S : Finset (Fin N), v = zeroAmbiguitySubsetBound ρ μ R c α β S} := by
  let U : Set ℝ := {v : ℝ | ∃ S : Finset (Fin N), v = zeroAmbiguitySubsetBound ρ μ R c α β S}
  have hU_bdd : BddBelow U := ⟨zeroAmbiguityOptimalBinaryBound ρ μ R c α β, by
    rintro v ⟨S, rfl⟩; exact zeroAmbiguityOptimalBinaryBound_le_subsetBound hρ μ R c hα hβ S⟩
  refine le_antisymm (le_csInf ⟨_, ∅, rfl⟩ fun v ⟨S, hv⟩ ↦
    hv ▸ zeroAmbiguityOptimalBinaryBound_le_subsetBound hρ μ R c hα hβ S) ?_
  obtain ⟨S₀, hS₀⟩ := exists_zeroAmbiguitySubsetBound_eq ρ μ R c α β
  rw [← hS₀]
  exact csInf_le hU_bdd ⟨S₀, rfl⟩

/-- Whenever all local slope coefficients satisfy `0 ≤ α k ≤ L ^ ρ` (`0 ≤ L`, `1 ≤ ρ`) and all
bias coefficients satisfy `0 ≤ β k`, `zeroAmbiguityOptimalBinaryBound` is bounded above by
`L * quantizationError ρ μ R c`. -/
theorem zeroAmbiguityOptimalBinaryBound_le_of_alpha_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {ρ : ℝ} (hρ : 1 ≤ ρ) (μ : Measure E) {N : ℕ} (R : Fin N → Set E)
    (c : Fin N → E) {L : ℝ} (hL : 0 ≤ L) {α β : Fin N → ℝ} (hα0 : ∀ k, 0 ≤ α k)
    (hαL : ∀ k, α k ≤ L ^ ρ) (hβ : ∀ k, 0 ≤ β k) :
    zeroAmbiguityOptimalBinaryBound ρ μ R c α β ≤ L * quantizationError ρ μ R c := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rw [zeroAmbiguityOptimalBinaryBound_def, quantizationError_def]
  have hint_nonneg : ∀ k : Fin N, 0 ≤ ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ :=
    fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ρ
  have hmin_nonneg : 0 ≤ ∑ k : Fin N,
      min (α k * ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) ((μ (R k)).toReal * β k) :=
    Finset.sum_nonneg fun k _ ↦ le_min
      (mul_nonneg (hα0 k) (hint_nonneg k))
      (mul_nonneg ENNReal.toReal_nonneg (hβ k))
  have hsum_le : (∑ k : Fin N,
      min (α k * ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) ((μ (R k)).toReal * β k)) ≤
      L ^ ρ * ∑ k : Fin N, ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ (min_le_left _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hαL k) (hint_nonneg k)
  calc (∑ k : Fin N, min (α k * ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) ((μ (R k)).toReal * β k)) ^ (1 / ρ)
      ≤ (L ^ ρ * ∑ k : Fin N, ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) ^ (1 / ρ) :=
        Real.rpow_le_rpow hmin_nonneg hsum_le (by positivity)
    _ = (L ^ ρ) ^ (1 / ρ) * (∑ k : Fin N, ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) ^ (1 / ρ) :=
        Real.mul_rpow (Real.rpow_nonneg hL ρ) (Finset.sum_nonneg fun k _ ↦ hint_nonneg k)
    _ = L * (∑ k : Fin N, ∫ x in R k, ‖x - c k‖ ^ ρ ∂μ) ^ (1 / ρ) := by
        rw [← Real.rpow_mul hL, mul_one_div_cancel hρ_pos.ne', Real.rpow_one]

/-- **Dominance over global Lipschitz quantization error**: with constant Lipschitz slopes
`α = fun _ ↦ L ^ ρ` (`0 ≤ L`, `1 ≤ ρ`) and nonnegative biases `0 ≤ β k`,
`zeroAmbiguityOptimalBinaryBound` is at most `L * quantizationError ρ μ R c`. -/
theorem zeroAmbiguityOptimalBinaryBound_le_lipschitz_quantizationError {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] {ρ : ℝ} (hρ : 1 ≤ ρ) (μ : Measure E) {N : ℕ}
    (R : Fin N → Set E) (c : Fin N → E) {L : ℝ} (hL : 0 ≤ L) {β : Fin N → ℝ}
    (hβ : ∀ k, 0 ≤ β k) :
    zeroAmbiguityOptimalBinaryBound ρ μ R c (fun _ ↦ L ^ ρ) β ≤
      L * quantizationError ρ μ R c :=
  zeroAmbiguityOptimalBinaryBound_le_of_alpha_le hρ μ R c hL
    (fun _ ↦ Real.rpow_nonneg hL ρ) (fun _ ↦ le_rfl) hβ

end ZeroAmbiguitySelection

end Papers.arxiv_2506_08689
