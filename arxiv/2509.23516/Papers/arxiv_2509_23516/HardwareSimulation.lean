module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, "Network-Optimised Spiking
   Neural Network for Event-Driven Networking", arXiv:2509.23516 (v4),
   https://arxiv.org/abs/2509.23516v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2509_23516.Defs
public import Papers.arxiv_2509_23516.DelayGershgorin
public import Papers.arxiv_2509_23516.Equilibrium
public import Papers.arxiv_2509_23516.ScalingGates
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Neuromorphic Quantisation, Synchrony, Queueing Calibration, and NOS Simulation

This module formalizes the digital neuromorphic implementation bounds, Kuramoto synchrony order
parameter, M/M/1 light-load nonlinear equilibrium calibration and zero-shot fluid baseline update,
and coupled four-stage discrete-time forward-Euler network simulation algorithm of the
Network-Optimised Spiking (NOS) architecture under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_23516.realClip`, `intRound`, `qmnQuantize`, `qmnQuantize_mem_unit_Icc`,
  `abs_mul_qmnQuantize_sub_le`, `aerDelayTicks`, `activePresyn`, `rowNonzeroCount`,
  `maxRowNonzero`: fixed-point $Q_{m.n}$ quantisation, unit-interval and physical half-LSB accuracy,
  order-preserving AER delay ticks, and per-core spike-rate admission budget.
- `Papers.arxiv_2509_23516.nm_margin_crossterm_table3_counterexample`,
  `quantised_stability_of_repaired_nm_margin`,
  `quantised_stability_of_repaired_nm_margin_of_abs`: Table-4 cross-term counterexample on genuine
  coupling matrices and repaired sufficiency for operational margin under quantisation.
- `Papers.arxiv_2509_23516.kuramotoOrderParam_splay`, `kuramotoOrderParam_phaseLocked`,
  `periodAverage_kuramotoOrderParam_mem_Icc_of_continuous`,
  `periodAverage_kuramotoOrderParam_phaseLocked`, `periodAverage_kuramotoOrderParam_splay`,
  `spikePhaseInterp`: balanced $N$-splay desynchronisation, phase-locked synchrony, period-average
  order-parameter bounds for canonical `Dynamics.kuramotoOrderParam` and `Dynamics.periodAverage`,
  and inter-spike phase interpolation.
- `Papers.arxiv_2509_23516.mm1MeanQueue`, `nosLightLoadScale`,
  `tendsto_nosCalibrated_nonlinear_div_mm1MeanQueue`,
  `exists_nonlinear_nos_branch_calibrated_mm1`, `fluidQueueStep`: M/M/1 mean queue occupancy,
  light-load nonlinear NOS equilibrium calibration, and zero-shot clipped fluid update.
- `Papers.arxiv_2509_23516.NosSimState`, `one_le_natCeil_div`, `nosSimSpikeVec`,
  `nosSimNetworkStep`, `nosSimNetworkRun`, `nosSimNetworkStep_invariants`,
  `nosSimNetworkRun_invariants`, `delayBufPop_nosSimNetworkRun_add_delay`: coupled Algorithm 1
  (`L2280`) discrete-time network simulator with positive delay-tick ceiling, joint single- and
  multi-step state-box and buffer-length invariance, causal $L_{ji}$-tick spike delivery, and
  first-order ODE consistency.

## Source correspondence

- `references.tex` (`arXiv:2509.23516v4`): Appendices D.1, H, O, P, and R (Algorithm 1, `L2280`).

## Formalization notes

- See `## Formalization Notes` (Item 6, Equation (24) at `L939`) in `README.md` for the bilinear
  perturbation cross-term $g \rho(W) \delta_W \delta_g$, formalized via
  `nm_margin_crossterm_table3_counterexample`, `quantised_stability_of_repaired_nm_margin`, and
  `quantised_stability_of_repaired_nm_margin_of_abs`.
-/

public section
namespace Papers.arxiv_2509_23516
open Filter Topology
open scoped Matrix

/-! ### Neuromorphic fixed-point quantisation, LUT pullback error, and rate budget -/

/-- Two-sided interval clipping $\max(\mathrm{lo}, \min(\mathrm{hi}, x))$. -/
noncomputable def realClip (lo hi x : ℝ) : ℝ := max lo (min hi x)
theorem realClip_eq (lo hi x : ℝ) : realClip lo hi x = max lo (min hi x) := by rfl
theorem realClip_eq_self {lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    realClip lo hi x = x := by rw [realClip_eq, min_eq_right hhi, max_eq_right hlo]
theorem realClip_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    realClip lo hi x ∈ Set.Icc lo hi := by
  rw [realClip_eq]; exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
theorem monotone_realClip (lo hi : ℝ) : Monotone (realClip lo hi) := fun _ _ hxy ↦ by
  rw [realClip_eq, realClip_eq]; exact max_le_max_left lo (min_le_min_left hi hxy)

/-- Nearest-integer rounding $\mathrm{round}(x) = \lfloor x + 1/2 \rfloor$ via Mathlib `round`. -/
noncomputable abbrev intRound (x : ℝ) : ℤ := round x
theorem intRound_eq (x : ℝ) : intRound x = ⌊x + 1 / 2⌋ := round_eq x
theorem monotone_intRound : Monotone intRound := fun _ _ hxy ↦ by
  rw [intRound_eq, intRound_eq]; exact Int.floor_mono (by linarith)
theorem abs_intRound_sub_le_half (x : ℝ) : |(intRound x : ℝ) - x| ≤ 1 / 2 := by
  simpa [intRound, abs_sub_comm] using abs_sub_round x

private theorem intRound_mem_Icc_of_int_bounds {a b : ℤ} {y : ℝ}
    (ha : (a : ℝ) ≤ y) (hb : y ≤ (b : ℝ)) :
    (a : ℝ) ≤ (intRound y : ℝ) ∧ (intRound y : ℝ) ≤ (b : ℝ) := by
  rw [intRound_eq]
  have ha' : a ≤ ⌊y + 1 / 2⌋ := Int.le_floor.mpr (by linarith)
  have hb' : ⌊y + 1 / 2⌋ < b + 1 := Int.floor_lt.mpr (by push_cast; linarith)
  exact ⟨by exact_mod_cast ha', by exact_mod_cast Int.lt_add_one_iff.mp hb'⟩

/-- Unsigned $Q_{m.n}$ fixed-point quantiser
$q_{m,n}(x) = 2^{-n} \mathrm{clip}(\mathrm{round}((x / V) 2^n), 0, 2^m - 1)$. -/
noncomputable def qmnQuantize (m n : ℕ) (V x : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * realClip 0 ((2 : ℝ) ^ m - 1) (intRound ((x / V) * (2 : ℝ) ^ n))
theorem qmnQuantize_eq (m n : ℕ) (V x : ℝ) :
    qmnQuantize m n V x =
      (1 / (2 : ℝ) ^ n) * realClip 0 ((2 : ℝ) ^ m - 1) (intRound ((x / V) * (2 : ℝ) ^ n)) := by
  rfl

/-- Range bound: $Q_{m.n}$ quantised values always lie in $[0, (2^m - 1) / 2^n]$. -/
theorem qmnQuantize_mem_Icc (m n : ℕ) (V x : ℝ) :
    qmnQuantize m n V x ∈ Set.Icc 0 (((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ n) := by
  have hm : (0 : ℝ) ≤ (2 : ℝ) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hclip := realClip_mem_Icc hm (intRound ((x / V) * (2 : ℝ) ^ n) : ℝ)
  have hscale : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ n := by positivity
  rw [qmnQuantize_eq]
  exact ⟨mul_nonneg hscale hclip.1,
    by simpa [div_eq_inv_mul, mul_comm] using mul_le_mul_of_nonneg_left hclip.2 hscale⟩

theorem monotone_qmnQuantize (m n : ℕ) {V : ℝ} (hV : 0 < V) :
    Monotone (qmnQuantize m n V) := fun x y hxy ↦ by
  rw [qmnQuantize_eq, qmnQuantize_eq]
  have hscaled : (x / V) * (2 : ℝ) ^ n ≤ (y / V) * (2 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hxy hV.le) (by positivity)
  have hround : (intRound ((x / V) * (2 : ℝ) ^ n) : ℝ) ≤
      (intRound ((y / V) * (2 : ℝ) ^ n) : ℝ) := by exact_mod_cast monotone_intRound hscaled
  exact mul_le_mul_of_nonneg_left (monotone_realClip 0 ((2 : ℝ) ^ m - 1) hround) (by positivity)

/-- Half-LSB unclipped $Q_{m.n}$ quantisation error bound when $(x / V) 2^n \in [0, 2^m - 1]$. -/
theorem abs_qmnQuantize_sub_div_le (m n : ℕ) {V x : ℝ}
    (hlo : 0 ≤ (x / V) * (2 : ℝ) ^ n) (hhi : (x / V) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m - 1) :
    |qmnQuantize m n V x - x / V| ≤ 1 / (2 * (2 : ℝ) ^ n) := by
  set y := (x / V) * (2 : ℝ) ^ n
  have hb_cast : (((2 : ℤ) ^ m - 1 : ℤ) : ℝ) = (2 : ℝ) ^ m - 1 := by push_cast; rfl
  have hbnd := intRound_mem_Icc_of_int_bounds (a := 0) (b := (2 : ℤ) ^ m - 1)
    (by simpa using hlo) (by simpa [hb_cast] using hhi)
  have hclip : realClip 0 ((2 : ℝ) ^ m - 1) (intRound y) = (intRound y : ℝ) :=
    realClip_eq_self (by simpa using hbnd.1) (by simpa [hb_cast] using hbnd.2)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiff : qmnQuantize m n V x - x / V = ((intRound y : ℝ) - y) / (2 : ℝ) ^ n := by
    rw [qmnQuantize_eq, hclip]; dsimp [y]; field_simp
  rw [hdiff, abs_div, abs_of_pos h2n]
  linarith [div_le_div_of_nonneg_right (abs_intRound_sub_le_half y) h2n.le,
    show (1 / 2 : ℝ) / (2 : ℝ) ^ n = 1 / (2 * (2 : ℝ) ^ n) by ring]

theorem abs_qmnQuantize_sub_div_le_of_mem_Icc (m n : ℕ) {V x : ℝ} (hV : 0 < V)
    (hx : x ∈ Set.Icc 0 (V * ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ n)) :
    |qmnQuantize m n V x - x / V| ≤ 1 / (2 * (2 : ℝ) ^ n) := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine abs_qmnQuantize_sub_div_le m n (mul_nonneg (div_nonneg hx.1 hV.le) h2n.le) ?_
  have hx' : x * (2 : ℝ) ^ n ≤ V * ((2 : ℝ) ^ m - 1) := (le_div_iff₀ h2n).mp hx.2
  rw [div_mul_eq_mul_div, div_le_iff₀ hV]; linarith

/-- Unit-interval range bound: when $m \le n$, $Q_{m.n}$ quantised values lie in $[0, 1]$. -/
theorem qmnQuantize_mem_unit_Icc {m n : ℕ} (hmn : m ≤ n) (V x : ℝ) :
    qmnQuantize m n V x ∈ Set.Icc 0 1 := by
  have hmem := qmnQuantize_mem_Icc m n V x
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hmn
  exact ⟨hmem.1, hmem.2.trans ((div_le_one h2n).mpr (by linarith))⟩

/-- Physical-unit half-LSB $Q_{m.n}$ quantisation error bound
$|V\,q_{m,n}(x) - x| \le V / (2 \cdot 2^n)$ on the unclipped range. -/
theorem abs_mul_qmnQuantize_sub_le (m n : ℕ) {V x : ℝ} (hV : 0 < V)
    (hx : x ∈ Set.Icc 0 (V * ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ n)) :
    |V * qmnQuantize m n V x - x| ≤ V / (2 * (2 : ℝ) ^ n) := by
  have hfac : V * qmnQuantize m n V x - x = V * (qmnQuantize m n V x - x / V) := by
    rw [mul_sub, mul_div_cancel₀ _ hV.ne']
  rw [hfac, abs_mul, abs_of_pos hV]
  have hle := mul_le_mul_of_nonneg_left (abs_qmnQuantize_sub_div_le_of_mem_Icc m n hV hx) hV.le
  exact hle.trans_eq (mul_one_div V (2 * (2 : ℝ) ^ n))

/-- Induced drift error bound on the continuous logistic pullback under sigmoid LUT error
$\varepsilon_{\mathrm{LUT}}$. -/
theorem abs_contPullback_sub_lut_le {rReset κσ vTh c v εLut : ℝ} {σHat : ℝ → ℝ}
    (hr : 0 ≤ rReset) (hLut : |logisticSigmoid κσ (v - vTh) - σHat (v - vTh)| ≤ εLut) :
    |contPullback rReset κσ vTh c v - (-rReset * σHat (v - vTh) * (v - c))| ≤
      rReset * |v - c| * εLut := by
  rw [contPullback_eq]
  have hfac : -rReset * logisticSigmoid κσ (v - vTh) * (v - c) -
      (-rReset * σHat (v - vTh) * (v - c)) =
      -(rReset * (v - c) * (logisticSigmoid κσ (v - vTh) - σHat (v - vTh))) := by ring
  rw [hfac, abs_neg, abs_mul, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left hLut (by positivity)

/-- Address-event routing (AER) integer delay-tick quantiser
$\tilde{\tau} = \mathrm{toNat}(\mathrm{round}(\tau / T))$. -/
noncomputable def aerDelayTicks (T τ : ℝ) : ℕ := Int.toNat (intRound (τ / T))
theorem aerDelayTicks_eq (T τ : ℝ) : aerDelayTicks T τ = Int.toNat (intRound (τ / T)) := by rfl
theorem monotone_aerDelayTicks {T : ℝ} (hT : 0 < T) : Monotone (aerDelayTicks T) :=
    fun _ _ hτ ↦ by
  rw [aerDelayTicks_eq, aerDelayTicks_eq]
  exact Int.toNat_le_toNat (monotone_intRound (div_le_div_of_nonneg_right hτ hT.le))

/-- Physical timing error of AER delay-tick quantisation is at most $T / 2$ for $\tau \ge 0$ and
$T > 0$. -/
theorem abs_aerDelayTicks_mul_sub_le {T τ : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) :
    |(aerDelayTicks T τ : ℝ) * T - τ| ≤ T / 2 := by
  have hround : 0 ≤ intRound (τ / T) := by
    rw [intRound_eq]; exact Int.le_floor.mpr (by linarith [div_nonneg hτ hT.le])
  have hcast : ((aerDelayTicks T τ : ℕ) : ℝ) = (intRound (τ / T) : ℝ) := by
    rw [aerDelayTicks_eq]; exact_mod_cast Int.toNat_of_nonneg hround
  have hfac : (intRound (τ / T) : ℝ) * T - τ = ((intRound (τ / T) : ℝ) - τ / T) * T := by
    field_simp [hT.ne']
  rw [hcast, hfac, abs_mul, abs_of_pos hT]
  linarith [mul_le_mul_of_nonneg_right (abs_intRound_sub_le_half (τ / T)) hT.le]

/-- Active presynaptic support $\{j \mid W_{ij} \ne 0\}$ of neuron $i$. -/
noncomputable def activePresyn {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (i : ι) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ W i j ≠ 0
@[simp] theorem mem_activePresyn {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (i j : ι) :
    j ∈ activePresyn W i ↔ W i j ≠ 0 := by classical simp [activePresyn]

/-- Incoming nonzero synaptic fan-in count $|\{j \mid W_{ij} \ne 0\}|$ for neuron $i$. -/
noncomputable def rowNonzeroCount {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (i : ι) : ℕ :=
  (activePresyn W i).card
theorem rowNonzeroCount_eq {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (i : ι) :
    rowNonzeroCount W i = (activePresyn W i).card := by rfl

/-- Maximum row-wise nonzero count $\|W\|_{0,1} = \max_i |\{j \mid W_{ij} \ne 0\}|$. -/
noncomputable def maxRowNonzero {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) : ℕ :=
  Finset.univ.sup (rowNonzeroCount W)
theorem maxRowNonzero_eq {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) :
    maxRowNonzero W = Finset.univ.sup (rowNonzeroCount W) := by rfl
theorem rowNonzeroCount_le_maxRowNonzero {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (i : ι) :
    rowNonzeroCount W i ≤ maxRowNonzero W := Finset.le_sup (Finset.mem_univ i)

/-- Deployment-wide core spike-rate admission bound under
$\|W\|_{0,1} \bar r_{\max} \le R_{\max}$. -/
theorem incoming_rate_mem_Icc_of_maxRowNonzero {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ)
    {rBar : ι → ℝ} {rMax rCap : ℝ} (hrMax : 0 ≤ rMax)
    (hrBar : ∀ j, 0 ≤ rBar j ∧ rBar j ≤ rMax)
    (hCap : (maxRowNonzero W : ℝ) * rMax ≤ rCap) (i : ι) :
    (∑ j ∈ activePresyn W i, rBar j) ∈ Set.Icc 0 rCap := by
  refine ⟨Finset.sum_nonneg fun j _ ↦ (hrBar j).1, ?_⟩
  have hsum : ∑ j ∈ activePresyn W i, rBar j ≤ (rowNonzeroCount W i : ℝ) * rMax :=
    (Finset.sum_le_sum fun j _ ↦ (hrBar j).2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, rowNonzeroCount_eq])
  have hrow : (rowNonzeroCount W i : ℝ) ≤ (maxRowNonzero W : ℝ) := by
    exact_mod_cast rowNonzeroCount_le_maxRowNonzero W i
  exact hsum.trans ((mul_le_mul_of_nonneg_right hrow hrMax).trans hCap)

theorem sum_indicator_incoming_rate_le {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ)
    {rBar : ι → ℝ} {rMax rCap : ℝ} (hrMax : 0 ≤ rMax) (hrBar : ∀ j, 0 ≤ rBar j ∧ rBar j ≤ rMax)
    (hCap : (maxRowNonzero W : ℝ) * rMax ≤ rCap) (i : ι) :
    ∑ j : ι, ({k : ι | W i k ≠ 0} : Set ι).indicator rBar j ≤ rCap := by
  classical
  have heq : (∑ j : ι, ({k : ι | W i k ≠ 0} : Set ι).indicator rBar j) =
      ∑ j ∈ activePresyn W i, rBar j := by
    rw [activePresyn, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Set.indicator]
  rw [heq]; exact (incoming_rate_mem_Icc_of_maxRowNonzero W hrMax hrBar hCap i).2

/-! ### Operational margin under quantisation: cross-term counterexample and repair -/

/-- **Counterexample to the first-order quantisation margin bound, Equation (24)**: on the
two-node swap graph $W = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$
($\rho(W) = 1$) with Table 4 parameters ($\alpha = 7/10$, $\kappa = 2$, $\beta = 0$, $\gamma = 0$,
$\lambda = 3/10$, $\chi = 1/20$, $v_{\mathrm{rest}} = 0$, $a = 9/5$, $b = 8/5$, $\mu = 0$, $g = 1$,
steady state $v^* = u^* = I^* = 0 \in [0, 1]$), $\Delta_{\mathrm{net}} = 19/20 > 0$, yet at
$\delta_{f'} = 0$, $\delta_W = \delta_g = 9/20 > 0$, $\varepsilon_{\mathrm{LUT}} = 0$,
$\mathbb{E}|v - c| = 1/10$, $\widehat{W} = \frac{29}{20} W$, and $\widehat{g} = 29/20$,
Equation (24) holds while $\widehat{g}\,\rho(\widehat{W}) + \widehat{f}' > \Lambda$. -/
theorem nm_margin_crossterm_table3_counterexample :
    let α : ℝ := 7 / 10; let κ : ℝ := 2; let β : ℝ := 0; let γ : ℝ := 0
    let lam : ℝ := 3 / 10; let χ : ℝ := 1 / 20; let vRest : ℝ := 0
    let a : ℝ := 9 / 5; let b : ℝ := 8 / 5; let μ : ℝ := 0
    let IStar : ℝ := 0; let vStar : ℝ := 0; let uStar : ℝ := 0
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
    let WHat : Matrix (Fin 2) (Fin 2) ℝ := (29 / 20 : ℝ) • W
    let ρW : ℝ := Matrix.perronRoot W; let ρWHat : ℝ := Matrix.perronRoot WHat
    let g : ℝ := 1; let gHat : ℝ := 29 / 20; let fHat : ℝ := 0
    let δf : ℝ := 0; let δW : ℝ := 9 / 20; let δg : ℝ := 9 / 20
    let εLut : ℝ := 0; let meanAbsVC : ℝ := 1 / 10
    (α ∈ Set.Icc (2 / 5 : ℝ) 1 ∧ κ ∈ ({1 / 2, 2} : Set ℝ) ∧
      β ∈ Set.Icc (-1 / 10 : ℝ) (4 / 5) ∧ γ ∈ Set.Icc (0 : ℝ) (3 / 20) ∧
      lam ∈ Set.Icc (1 / 10 : ℝ) (3 / 10) ∧ χ ∈ Set.Icc (0 : ℝ) (2 / 25) ∧
      a ∈ Set.Icc (3 / 5 : ℝ) (9 / 5) ∧ b ∈ Set.Icc (3 / 5 : ℝ) (8 / 5) ∧
      μ ∈ Set.Icc (0 : ℝ) (7 / 20) ∧ g * ρW ∈ Set.Icc (0 : ℝ) (9 / 5)) ∧
    (∀ i j : Fin 2, 0 ≤ W i j ∧ 0 ≤ WHat i j) ∧ (∀ i : Fin 2, W i i = 0) ∧
    ρW = 1 ∧ ρWHat = 29 / 20 ∧ vStar ∈ Set.Icc (0 : ℝ) 1 ∧
    nosVDrift α κ β γ lam χ vRest IStar vStar uStar = 0 ∧ nosUDrift a b μ vStar uStar = 0 ∧
    0 < netMargin α κ β lam χ a b μ g ρW vStar ∧
    0 ≤ g ∧ 0 ≤ δf ∧ 0 < δW ∧ 0 < δg ∧ 0 ≤ εLut ∧ 0 ≤ meanAbsVC ∧
    0 ≤ fHat ∧ 0 ≤ gHat ∧ 0 ≤ ρWHat ∧
    |fHat - fSatDeriv α κ vStar| ≤ δf * fSatDeriv α κ vStar ∧
    |gHat - g| ≤ δg * g ∧ |ρWHat - ρW| ≤ δW * ρW ∧
    fSatDeriv α κ vStar * δf + g * ρW * (δW + δg) + εLut * ρW * meanAbsVC <
      netMargin α κ β lam χ a b μ g ρW vStar ∧
    netDrain β lam χ a b μ < gHat * ρWHat + fHat := by
  intro α κ β γ lam χ vRest a b μ IStar vStar uStar W WHat ρW ρWHat g gHat fHat δf δW δg εLut
    meanAbsVC
  have hW_nn : ∀ i j : Fin 2, 0 ≤ W i j := fun i j ↦ by dsimp [W]; split_ifs <;> norm_num
  have hW_norm : Matrix.linftyOpNorm W = 1 := by
    rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [W, Fin.sum_univ_two])
      ((by simp [W, Fin.sum_univ_two] : (1 : ℝ) ≤ ∑ j : Fin 2, |W 0 j|).trans
        (Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, |W i j|) (Finset.mem_univ 0)))
  have hρW : ρW = 1 := by
    dsimp [ρW]; refine le_antisymm ((Matrix.perronRoot_le_linftyOpNorm W).trans_eq hW_norm) ?_
    have hle : (1 : ℝ) • (fun _ : Fin 2 ↦ (1 : ℝ)) ≤ W *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) := fun i ↦ by
      fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hW_nn (fun _ ↦ zero_le_one)
      (fun h0 ↦ one_ne_zero (congr_fun h0 0)) hle
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot W] at hspec
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg W)).mp hspec
  have hρWHat : ρWHat = 29 / 20 := by
    dsimp [ρWHat, WHat]
    rw [perronRoot_smul_of_nonneg (by norm_num) hW_nn, show Matrix.perronRoot W = 1 from hρW]
    norm_num
  refine ⟨?_, fun i j ↦ ⟨hW_nn i j, mul_nonneg (by norm_num) (hW_nn i j)⟩, fun i ↦ by simp [W],
    hρW, hρWHat, ?_⟩
  · rw [hρW]; norm_num [α, κ, β, γ, lam, χ, a, b, μ, g]
  · rw [netMargin_eq, netDrain_eq, fSatDeriv_eq, hρW, hρWHat, nosVDrift_eq, nosUDrift_eq, fSat_eq]
    norm_num [α, κ, β, γ, lam, χ, vRest, a, b, μ, IStar, vStar, uStar, g, gHat, fHat, δf, δW, δg,
      εLut, meanAbsVC]

/-- Repaired quantisation robustness theorem: including $g \rho(W) \delta_W \delta_g$ strictly
preserves $\widehat{g} \widehat{\rho}_W + \widehat{f}' + \Delta_{\mathrm{LUT}} < \Lambda$. -/
theorem quantised_stability_of_repaired_nm_margin
    {α κ β lam χ a b μ g ρW vStar δf δW δg εLut meanAbsVC fHat gHat ρWHat lutShift : ℝ}
    (hg : 0 ≤ g) (hδg : 0 ≤ δg) (hρWHat0 : 0 ≤ ρWHat)
    (hfHat : fHat ≤ fSatDeriv α κ vStar * (1 + δf))
    (hgHat : gHat ≤ g * (1 + δg)) (hρWHat : ρWHat ≤ ρW * (1 + δW))
    (hLut : lutShift ≤ εLut * ρW * meanAbsVC)
    (hMargin : fSatDeriv α κ vStar * δf + g * ρW * (δW + δg + δW * δg) +
        εLut * ρW * meanAbsVC < netMargin α κ β lam χ a b μ g ρW vStar) :
    gHat * ρWHat + fHat + lutShift < netDrain β lam χ a b μ := by
  have hprod : gHat * ρWHat ≤ g * (1 + δg) * (ρW * (1 + δW)) :=
    mul_le_mul hgHat hρWHat hρWHat0 (mul_nonneg hg (by linarith))
  rw [netMargin_eq] at hMargin
  linarith [show g * (1 + δg) * (ρW * (1 + δW)) = g * ρW + g * ρW * (δW + δg + δW * δg) by ring,
    show fSatDeriv α κ vStar * (1 + δf) = fSatDeriv α κ vStar + fSatDeriv α κ vStar * δf by ring]

/-- Repaired quantisation robustness theorem in two-sided relative-error form on genuine coupling
matrices $W, \widehat{W} \in M_\iota(\mathbb{R})$. -/
theorem quantised_stability_of_repaired_nm_margin_of_abs {ι : Type*} [Fintype ι]
    {W WHat : Matrix ι ι ℝ}
    {α κ β lam χ a b μ g vStar δf δW δg εLut meanAbsVC fHat gHat lutShift : ℝ}
    (hg : 0 ≤ g) (hδg : 0 ≤ δg)
    (hf : |fHat - fSatDeriv α κ vStar| ≤ δf * fSatDeriv α κ vStar)
    (hgAbs : |gHat - g| ≤ δg * g)
    (hWAbs : |Matrix.perronRoot WHat - Matrix.perronRoot W| ≤ δW * Matrix.perronRoot W)
    (hLut : lutShift ≤ εLut * Matrix.perronRoot W * meanAbsVC)
    (hMargin : fSatDeriv α κ vStar * δf +
        g * Matrix.perronRoot W * (δW + δg + δW * δg) +
        εLut * Matrix.perronRoot W * meanAbsVC <
        netMargin α κ β lam χ a b μ g (Matrix.perronRoot W) vStar) :
    gHat * Matrix.perronRoot WHat + fHat + lutShift < netDrain β lam χ a b μ := by
  have hfHat : fHat ≤ fSatDeriv α κ vStar * (1 + δf) := by
    linarith [(le_abs_self _).trans hf,
      show fSatDeriv α κ vStar * (1 + δf) = fSatDeriv α κ vStar + δf * fSatDeriv α κ vStar by ring]
  have hgHat : gHat ≤ g * (1 + δg) := by
    linarith [(le_abs_self _).trans hgAbs, show g * (1 + δg) = g + δg * g by ring]
  have hρWHat : Matrix.perronRoot WHat ≤ Matrix.perronRoot W * (1 + δW) := by
    linarith [(le_abs_self _).trans hWAbs,
      show Matrix.perronRoot W * (1 + δW) =
        Matrix.perronRoot W + δW * Matrix.perronRoot W by ring]
  exact quantised_stability_of_repaired_nm_margin hg hδg (Matrix.perronRoot_nonneg WHat)
    hfHat hgHat hρWHat hLut hMargin

/-! ### Kuramoto synchrony order parameter and inter-spike phase interpolation -/

/-- Complete desynchronisation of the balanced $N$-splay state ($N \ge 2$) for canonical
`Dynamics.kuramotoOrderParam`: $\varphi_j = 2\pi j / N$ yields $R(\varphi) = 0$. -/
theorem kuramotoOrderParam_splay {N : ℕ} (hN : 2 ≤ N) :
    Dynamics.kuramotoOrderParam N (fun j : Fin N ↦ 2 * Real.pi * (j : ℝ) / (N : ℝ)) = 0 := by
  set ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_c : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨m, hm⟩
    have him := congrArg Complex.im hm
    have hR : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      have ha : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
      rw [ha]; simp
    simp only [Complex.I_mul_im, Complex.ofReal_re] at him
    rw [hR] at him
    have hpi : 0 < 2 * Real.pi := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [div_pos hpi hN_pos]
    have hm_lt : (m : ℝ) < 1 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith [(div_lt_iff₀ hN_pos).mpr (show 2 * Real.pi < 1 * (2 * Real.pi) * N by nlinarith)]
    have hm_z0 : (0 : ℤ) < m := by exact_mod_cast hm_pos
    have hm_z1 : m < (1 : ℤ) := by exact_mod_cast hm_lt
    omega
  have hζ_pow : ζ ^ N = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    have hexp : (N : ℂ) * (Complex.I * ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I := by push_cast; field_simp [hN_c]
    rw [hexp]; exact Complex.exp_two_pi_mul_I
  have hsum_zero : (∑ j : Fin N,
      Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) = 0 := by
    have hterm : ∀ j : Fin N,
        Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) = ζ ^ (j : ℕ) := by
      intro j; dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hterm]; rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) N]
    have hgeom : (∑ k ∈ Finset.range N, ζ ^ k) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
  rw [Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def, hsum_zero, mul_zero,
    norm_zero]

/-- Maximal synchrony of a phase-locked configuration ($N \ge 1$): $\varphi_j = \psi$ yields
$R(\varphi) = 1$. -/
theorem kuramotoOrderParam_phaseLocked {N : ℕ} (hN : 0 < N) (ψ : ℝ) :
    Dynamics.kuramotoOrderParam N (fun _ : Fin N ↦ ψ) = 1 :=
  Dynamics.kuramotoOrderParam_const hN ψ

/-- Time-averaged Kuramoto order parameter bound $\langle R \rangle_T \in [0, 1]$ over any
window $[0, T]$ ($T \ge 0$) for any continuous phase trajectory
$\varphi : \mathbb{R} \to \mathrm{Fin}\,N \to \mathbb{R}$. -/
theorem periodAverage_kuramotoOrderParam_mem_Icc_of_continuous {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {φ : ℝ → Fin N → ℝ} (hφ : Continuous φ) :
    Dynamics.periodAverage T (fun t ↦ Dynamics.kuramotoOrderParam N (φ t)) ∈ Set.Icc 0 1 := by
  refine ⟨Dynamics.periodAverage_nonneg hT
    (fun t _ ↦ Dynamics.kuramotoOrderParam_nonneg N (φ t)), ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp
  · have hcont : Continuous (fun t ↦ Dynamics.kuramotoOrderParam N (φ t)) := by
      simp only [Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def]
      fun_prop
    have hle := Dynamics.periodAverage_mono hTpos.le (hcont.intervalIntegrable 0 T)
      intervalIntegrable_const (fun t _ ↦ Dynamics.kuramotoOrderParam_le_one N (φ t))
    simpa [hTpos.ne'] using hle

/-- Time-averaged Kuramoto order parameter of a phase-locked configuration ($N \ge 1$) over any
nonzero window $[0, T]$ ($T \ne 0$) equals $1$. -/
theorem periodAverage_kuramotoOrderParam_phaseLocked {N : ℕ} {T : ℝ} (hN : 0 < N) (hT : T ≠ 0)
    (ψ : ℝ) :
    Dynamics.periodAverage T (fun _ : ℝ ↦ Dynamics.kuramotoOrderParam N (fun _ : Fin N ↦ ψ)) =
      1 := by
  rw [kuramotoOrderParam_phaseLocked hN ψ, Dynamics.periodAverage_const hT]

/-- Time-averaged Kuramoto order parameter of the balanced $N$-splay configuration ($N \ge 2$)
over any window $[0, T]$ equals $0$. -/
theorem periodAverage_kuramotoOrderParam_splay {N : ℕ} (hN : 2 ≤ N) (T : ℝ) :
    Dynamics.periodAverage T (fun _ : ℝ ↦
      Dynamics.kuramotoOrderParam N (fun j : Fin N ↦ 2 * Real.pi * (j : ℝ) / (N : ℝ))) = 0 := by
  rw [kuramotoOrderParam_splay hN, Dynamics.periodAverage_zero]

/-- Linear inter-spike phase interpolation $\phi(t) = 2\pi \frac{t - t_0}{t_1 - t_0}$. -/
noncomputable def spikePhaseInterp (t₀ t₁ t : ℝ) : ℝ := 2 * Real.pi * (t - t₀) / (t₁ - t₀)
theorem spikePhaseInterp_eq (t₀ t₁ t : ℝ) :
    spikePhaseInterp t₀ t₁ t = 2 * Real.pi * (t - t₀) / (t₁ - t₀) := by rfl
@[simp] theorem spikePhaseInterp_left (t₀ t₁ : ℝ) : spikePhaseInterp t₀ t₁ t₀ = 0 := by
  simp [spikePhaseInterp]
theorem spikePhaseInterp_right {t₀ t₁ : ℝ} (h : t₀ < t₁) :
    spikePhaseInterp t₀ t₁ t₁ = 2 * Real.pi := by
  rw [spikePhaseInterp_eq, mul_div_assoc, div_self (sub_ne_zero.mpr h.ne'), mul_one]

theorem strictMono_spikePhaseInterp {t₀ t₁ : ℝ} (h : t₀ < t₁) :
    StrictMono (spikePhaseInterp t₀ t₁) := fun _ _ hxy ↦ by
  rw [spikePhaseInterp_eq, spikePhaseInterp_eq]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy t₀) (by positivity)) (sub_pos.mpr h)

theorem spikePhaseInterp_mem_Icc {t₀ t₁ t : ℝ} (h : t₀ < t₁) (ht : t ∈ Set.Icc t₀ t₁) :
    spikePhaseInterp t₀ t₁ t ∈ Set.Icc 0 (2 * Real.pi) := by
  have hmono := (strictMono_spikePhaseInterp h).monotone
  exact ⟨by simpa [spikePhaseInterp_left] using hmono ht.1,
    by simpa [spikePhaseInterp_right h] using hmono ht.2⟩

/-! ### Queueing M/M/1 light-load calibration and zero-shot fluid update -/

/-- Analytic M/M/1 mean occupancy $\rho / (1 - \rho)$ for utilisation $\rho \in [0, 1)$. -/
noncomputable def mm1MeanQueue (ρ : ℝ) : ℝ := ρ / (1 - ρ)
theorem mm1MeanQueue_eq (ρ : ℝ) : mm1MeanQueue ρ = ρ / (1 - ρ) := by rfl
@[simp] theorem mm1MeanQueue_zero : mm1MeanQueue 0 = 0 := by simp [mm1MeanQueue]

theorem strictMonoOn_mm1MeanQueue : StrictMonoOn mm1MeanQueue (Set.Ico 0 1) :=
    fun _ hx _ hy hxy ↦ by
  rw [mm1MeanQueue_eq, mm1MeanQueue_eq, div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]
  nlinarith

theorem tendsto_mm1MeanQueue_left_one : Tendsto mm1MeanQueue (𝓝[<] 1) atTop := by
  rw [Filter.tendsto_atTop]; intro B
  set M := max B 0 + 1; have hM_pos : 0 < M := by positivity
  set δ := 1 / (M + 1); have hδ_pos : 0 < δ := by positivity
  have hnhds : Set.Ioo (1 - δ) (1 + δ) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with ρ hρ_near hρ_lt
  have hρ1 : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hBM : B ≤ M := (le_max_left B 0).trans (by linarith)
  have hmul : (1 - ρ) * (M + 1) < 1 := (lt_div_iff₀ (by positivity)).mp (by linarith [hρ_near.1])
  rw [mm1MeanQueue_eq]; exact hBM.trans ((lt_div_iff₀ hρ1).mpr (by linarith)).le

theorem tendsto_mm1MeanQueue_div_zero :
    Tendsto (fun ρ ↦ mm1MeanQueue ρ / ρ) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun ρ : ℝ ↦ (1 - ρ)⁻¹) 0 :=
    ContinuousAt.inv₀ (by fun_prop) (by norm_num)
  refine (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun ρ : ℝ ↦ (1 - ρ)⁻¹) (𝓝[≠] 0) (𝓝 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [mm1MeanQueue_eq, div_right_comm, div_self (Set.mem_compl_singleton_iff.mp hρ), one_div]

/-- Arrival-only NOS light-load output calibration scale $(-L) / g_I$. -/
noncomputable def nosLightLoadScale (gainI L : ℝ) : ℝ := (-L) / gainI
theorem nosLightLoadScale_eq (gainI L : ℝ) : nosLightLoadScale gainI L = (-L) / gainI := by rfl

private theorem nosLightLoadScale_mul_linResponse {gainI L : ℝ} (hG : gainI ≠ 0) (hL : L < 0)
    (ρ : ℝ) : nosLightLoadScale gainI L * (gainI * ρ / (-L)) = ρ := by
  have hne : gainI * (-L) ≠ 0 := mul_ne_zero hG (neg_ne_zero.mpr hL.ne)
  rw [nosLightLoadScale_eq, div_mul_div_comm]
  convert mul_div_cancel_right₀ ρ hne using 2; ring

/-- Light-load M/M/1 calibration along any differentiable nonlinear NOS steady-state branch
$\rho \mapsto v^*(\rho)$ solving `nosEqMap α κ L (gainI * ρ) (vStar ρ) = 0` near $\rho = 0$ with
$v^*(0) = 0$: the calibrated nonlinear equilibrium `nosLightLoadScale gainI L * vStar ρ` matches
`mm1MeanQueue ρ` to first order as $\rho \to 0$. -/
theorem tendsto_nosCalibrated_nonlinear_div_mm1MeanQueue {α κ L gainI : ℝ} {vStar : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hG : gainI ≠ 0) (hL : L < 0) (hv0 : vStar 0 = 0)
    (hdiff : DifferentiableAt ℝ vStar 0)
    (heq : ∀ᶠ ρ in 𝓝 0, nosEqMap α κ L (gainI * ρ) (vStar ρ) = 0) :
    Tendsto (fun ρ ↦ (nosLightLoadScale gainI L * vStar ρ) / mm1MeanQueue ρ)
      (𝓝[≠] 0) (𝓝 1) := by
  have hv := hdiff.hasDerivAt
  have hf := (hasDerivAt_fSat (α := α) (κ := κ) (v := vStar 0) (by positivity)).comp 0 hv
  have hI : HasDerivAt (fun ρ : ℝ ↦ gainI * ρ) gainI 0 := by
    simpa using (hasDerivAt_id 0).const_mul gainI
  have htotal : HasDerivAt (fun ρ ↦ nosEqMap α κ L (gainI * ρ) (vStar ρ))
      ((fSatDeriv α κ (vStar 0) + L) * deriv vStar 0 + gainI) 0 := by
    rw [show (fun ρ ↦ nosEqMap α κ L (gainI * ρ) (vStar ρ)) =
        fun ρ ↦ fSat α κ (vStar ρ) + L * vStar ρ + gainI * ρ from funext fun ρ ↦
      nosEqMap_eq α κ L (gainI * ρ) (vStar ρ)]
    exact ((hf.add (hv.const_mul L)).add hI).congr_deriv (by ring)
  have hzero := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq
  have hd_eq : deriv vStar 0 = gainI / (-L) := by
    have huniq := htotal.unique hzero
    rw [hv0, fSatDeriv_zero, zero_add] at huniq
    exact (eq_div_iff (neg_ne_zero.mpr hL.ne)).mpr (by linarith)
  have hv_der : HasDerivAt vStar (gainI / (-L)) 0 := hd_eq ▸ hv
  have hslope : Tendsto (fun ρ : ℝ ↦ vStar ρ / ρ) (𝓝[≠] 0) (𝓝 (gainI / (-L))) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hv_der).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ _
    rw [zero_add, hv0, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hnum : Tendsto (fun ρ : ℝ ↦ (nosLightLoadScale gainI L * vStar ρ) / ρ) (𝓝[≠] 0) (𝓝 1) := by
    have hmul := hslope.const_mul (nosLightLoadScale gainI L)
    have hval := nosLightLoadScale_mul_linResponse hG hL 1
    rw [mul_one] at hval; rw [hval] at hmul
    exact hmul.congr fun ρ ↦ (mul_div_assoc _ _ _).symm
  have hdiv := hnum.div tendsto_mm1MeanQueue_div_zero one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact div_div_div_cancel_right₀ (Set.mem_compl_singleton_iff.mp hρ) _ _

/-- Existence of a genuine nonlinear NOS subthreshold equilibrium branch $\rho \mapsto v^*(\rho)$
around $\rho = 0$ whose calibrated output asymptotically matches `mm1MeanQueue ρ` as
$\rho \to 0$. -/
theorem exists_nonlinear_nos_branch_calibrated_mm1 (α : ℝ) {κ L gainI : ℝ}
    (hκ : 0 ≤ κ) (hG : gainI ≠ 0) (hL : L < 0) :
    ∃ vStar : ℝ → ℝ, vStar 0 = 0 ∧
      (∀ᶠ ρ in 𝓝 0, nosEqMap α κ L (gainI * ρ) (vStar ρ) = 0) ∧
      Tendsto (fun ρ ↦ (nosLightLoadScale gainI L * vStar ρ) / mm1MeanQueue ρ)
        (𝓝[≠] 0) (𝓝 1) := by
  have heq0 : nosEqMap α κ L (nosConstDrive 0 0 0 0) 0 = 0 := by
    rw [nosEqMap_zero, nosConstDrive_eq]; ring
  have hslope0 : fSatDeriv α κ 0 + L ≠ 0 := by rw [fSatDeriv_zero, zero_add]; exact hL.ne
  obtain ⟨uStar, hu0, hueq, huder⟩ :=
    exists_local_equilibrium_branch_hasStrictDerivAt hκ heq0 hslope0
  set vStar : ℝ → ℝ := fun ρ ↦ uStar (gainI * ρ)
  have hv0 : vStar 0 = 0 := by dsimp [vStar]; rw [mul_zero, hu0]
  have hveq : ∀ᶠ ρ in 𝓝 0, nosEqMap α κ L (gainI * ρ) (vStar ρ) = 0 := by
    have hcont : ContinuousAt (fun ρ : ℝ ↦ gainI * ρ) 0 := by fun_prop
    filter_upwards [hcont.tendsto.eventually (by simpa [mul_zero] using hueq)] with ρ hρ
    simpa [vStar, nosConstDrive_eq] using hρ
  have hvdiff : DifferentiableAt ℝ vStar 0 :=
    (by simpa [mul_zero] using huder.hasDerivAt.differentiableAt :
      DifferentiableAt ℝ uStar (gainI * 0)).comp 0 (by fun_prop)
  exact ⟨vStar, hv0, hveq,
    tendsto_nosCalibrated_nonlinear_div_mm1MeanQueue hκ hG hL hv0 hvdiff hveq⟩

/-- Label-free physics fluid queue predictor
$q_{t+1} = \mathrm{clip}(q_t + a_t - \mu \Delta t, 0, q_{\max})$. -/
noncomputable def fluidQueueStep (qMax μ dt q a : ℝ) : ℝ := realClip 0 qMax (q + a - μ * dt)
theorem fluidQueueStep_eq (qMax μ dt q a : ℝ) :
    fluidQueueStep qMax μ dt q a = realClip 0 qMax (q + a - μ * dt) := by rfl

theorem fluidQueueStep_mem_Icc {qMax : ℝ} (hqMax : 0 ≤ qMax) (μ dt q a : ℝ) :
    fluidQueueStep qMax μ dt q a ∈ Set.Icc 0 qMax := realClip_mem_Icc hqMax _
theorem monotone_fluidQueueStep_queue (qMax μ dt a : ℝ) :
    Monotone (fun q ↦ fluidQueueStep qMax μ dt q a) := fun _ _ hq ↦
  monotone_realClip 0 qMax (by linarith)
theorem monotone_fluidQueueStep_arrival (qMax μ dt q : ℝ) :
    Monotone (fun a ↦ fluidQueueStep qMax μ dt q a) := fun _ _ ha ↦
  monotone_realClip 0 qMax (by linarith)
theorem antitone_fluidQueueStep_service {dt : ℝ} (qMax q a : ℝ) (hdt : 0 ≤ dt) :
    Antitone (fun μ ↦ fluidQueueStep qMax μ dt q a) := fun _ _ hμ ↦
  monotone_realClip 0 qMax (by nlinarith)

/-! ### Four-stage discrete-time NOS simulation algorithm and ODE consistency -/

/-- Head pop from a per-edge FIFO spike-delay buffer (defaulting to $0$ on an empty buffer). -/
def delayBufPop (buf : List ℝ) : ℝ := buf.headD 0
theorem delayBufPop_eq (buf : List ℝ) : delayBufPop buf = buf.headD 0 := by rfl
@[simp] theorem delayBufPop_nil : delayBufPop [] = 0 := by rfl
@[simp] theorem delayBufPop_cons (x : ℝ) (xs : List ℝ) : delayBufPop (x :: xs) = x := by rfl

/-- Single-tick FIFO shift pushing scheduled outgoing spike `s` to the back of `buf`. -/
def delayBufStep (buf : List ℝ) (s : ℝ) : List ℝ := buf.tail ++ [s]
theorem delayBufStep_eq (buf : List ℝ) (s : ℝ) : delayBufStep buf s = buf.tail ++ [s] := by rfl
@[simp] theorem delayBufStep_cons (x : ℝ) (xs : List ℝ) (s : ℝ) :
    delayBufStep (x :: xs) s = xs ++ [s] := by rfl

/-- Multi-tick evolution of a per-edge delay buffer driven by an arrival stream `arr : ℕ → ℝ`. -/
def delayBufRun (buf₀ : List ℝ) (arr : ℕ → ℝ) : ℕ → List ℝ
  | 0 => buf₀
  | t + 1 => delayBufStep (delayBufRun buf₀ arr t) (arr t)
@[simp] theorem delayBufRun_zero (buf₀ : List ℝ) (arr : ℕ → ℝ) :
    delayBufRun buf₀ arr 0 = buf₀ := by rfl
@[simp] theorem delayBufRun_succ (buf₀ : List ℝ) (arr : ℕ → ℝ) (t : ℕ) :
    delayBufRun buf₀ arr (t + 1) = delayBufStep (delayBufRun buf₀ arr t) (arr t) := by rfl

theorem delayBufStep_length {buf : List ℝ} {L : ℕ} (hL : 1 ≤ L) (hlen : buf.length = L) (s : ℝ) :
    (delayBufStep buf s).length = L := by
  cases buf with
  | nil => simp at hlen; omega
  | cons _ _ => rw [delayBufStep_cons]; simp at hlen ⊢; omega

theorem delayBufRun_length {buf₀ : List ℝ} {L : ℕ} (hL : 1 ≤ L) (hlen : buf₀.length = L)
    (arr : ℕ → ℝ) (t : ℕ) : (delayBufRun buf₀ arr t).length = L := by
  induction t with | zero => exact hlen | succ t ih => exact delayBufStep_length hL ih (arr t)

private theorem delayBufRun_add (buf₀ : List ℝ) (arr : ℕ → ℝ) (t m : ℕ) :
    delayBufRun buf₀ arr (t + m) =
      delayBufRun (delayBufRun buf₀ arr t) (fun k ↦ arr (t + k)) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, delayBufRun_succ, delayBufRun_succ, ih]

private theorem delayBufRun_shift_one (buf₀ : List ℝ) (arr : ℕ → ℝ) (n : ℕ) :
    delayBufRun buf₀ arr (n + 1) =
      delayBufRun (delayBufStep buf₀ (arr 0)) (fun k ↦ arr (k + 1)) n := by
  simpa [Nat.add_comm] using delayBufRun_add buf₀ arr 1 n

private theorem delayBufRun_prefix_shift (xs : List ℝ) (s : ℝ) (rest : List ℝ) (arr : ℕ → ℝ) :
    ∃ tail', delayBufRun (xs ++ s :: rest) arr xs.length = s :: tail' := by
  induction xs generalizing rest arr with
  | nil => exact ⟨rest, rfl⟩
  | cons _ xs ih =>
    simp only [List.cons_append, List.length_cons]
    rw [delayBufRun_shift_one, delayBufStep_cons, List.append_assoc, List.cons_append]
    exact ih (rest ++ [arr 0]) (fun k ↦ arr (k + 1))

/-- Exact $L$-tick impulse propagation through an $L$-tick zero buffer ($L \ge 1$). -/
theorem delayBufPop_iterate_zero {L : ℕ} (hL : 1 ≤ L) (s : ℝ) :
    delayBufPop ((fun b ↦ delayBufStep b 0)^[L - 1]
      (delayBufStep (List.replicate L 0) s)) = s := by
  have hrep : List.replicate L (0 : ℝ) = 0 :: List.replicate (L - 1) 0 := by
    cases L with | zero => omega | succ m => simp [List.replicate_succ]
  have hiter : ∀ (n : ℕ) (b : List ℝ),
      (fun buf ↦ delayBufStep buf 0)^[n] b = delayBufRun b (fun _ ↦ 0) n := by
    intro n b; induction n generalizing b with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ih, delayBufRun_shift_one]
  rw [hrep, delayBufStep_cons, hiter]
  rcases delayBufRun_prefix_shift (List.replicate (L - 1) 0) s [] (fun _ ↦ 0) with ⟨tail', ht⟩
  simp only [List.length_replicate] at ht; rw [ht, delayBufPop_cons]

/-- Exact causal $L$-tick shift-register propagation for any spike stream `arr : ℕ → ℝ`. -/
theorem delayBufPop_delayBufRun_add_delay {L : ℕ} (hL : 1 ≤ L) (arr : ℕ → ℝ) (t : ℕ) :
    delayBufPop (delayBufRun (List.replicate L 0) arr (t + L)) = arr t := by
  have hlen : (delayBufRun (List.replicate L 0) arr t).length = L :=
    delayBufRun_length hL List.length_replicate arr t
  have htL : t + L = (t + 1) + (L - 1) := by omega
  rw [htL, delayBufRun_add, delayBufRun_succ, delayBufStep_eq]
  set xs := (delayBufRun (List.replicate L 0) arr t).tail
  have hxs : xs.length = L - 1 := by dsimp [xs]; rw [List.length_tail, hlen]
  rw [← hxs]
  rcases delayBufRun_prefix_shift xs (arr t) [] (fun k ↦ arr (t + 1 + k)) with ⟨tail', ht⟩
  rw [ht, delayBufPop_cons]

/-- Stage (1) delivered synaptic input $I^{\mathrm{syn}}_i = \sum_j W_{ij} g_{ij}
S^{\mathrm{del}}_{j \to i}$. -/
def nosSimSynInput {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (gate : ι → ι → ℝ)
    (buf : ι → ι → List ℝ) (i : ι) : ℝ :=
  ∑ j : ι, W i j * gate i j * delayBufPop (buf j i)
theorem nosSimSynInput_eq {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (gate : ι → ι → ℝ)
    (buf : ι → ι → List ℝ) (i : ι) :
    nosSimSynInput W gate buf i = ∑ j : ι, W i j * gate i j * delayBufPop (buf j i) := by rfl
theorem nosSimSynInput_eq_effWeight {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ)
    (gate : ι → ι → ℝ) (buf : ι → ι → List ℝ) (i : ι) :
    nosSimSynInput W gate buf i = ∑ j : ι, effWeight W gate i j * delayBufPop (buf j i) := by
  simp [nosSimSynInput_eq, effWeight_apply]

/-- Stage (3) clamped forward-Euler $v$-state update. -/
noncomputable def nosEulerClampV (dt α κ β γ lam χ vRest vMax I v u : ℝ) : ℝ :=
  realClip vRest vMax (v + dt * nosVDrift α κ β γ lam χ vRest I v u)
theorem nosEulerClampV_eq (dt α κ β γ lam χ vRest vMax I v u : ℝ) :
    nosEulerClampV dt α κ β γ lam χ vRest vMax I v u =
      realClip vRest vMax (v + dt * nosVDrift α κ β γ lam χ vRest I v u) := by rfl
theorem nosEulerClampV_mem_Icc {vRest vMax : ℝ} (hvBox : vRest ≤ vMax)
    (dt α κ β γ lam χ I v u : ℝ) :
    nosEulerClampV dt α κ β γ lam χ vRest vMax I v u ∈ Set.Icc vRest vMax :=
  realClip_mem_Icc hvBox _

/-- Stage (3) clamped forward-Euler $u$-state update. -/
noncomputable def nosEulerClampU (dt a b μ uMin uMax v u : ℝ) : ℝ :=
  realClip uMin uMax (u + dt * nosUDrift a b μ v u)
theorem nosEulerClampU_eq (dt a b μ uMin uMax v u : ℝ) :
    nosEulerClampU dt a b μ uMin uMax v u =
      realClip uMin uMax (u + dt * nosUDrift a b μ v u) := by rfl
theorem nosEulerClampU_mem_Icc {uMin uMax : ℝ} (huBox : uMin ≤ uMax) (dt a b μ v u : ℝ) :
    nosEulerClampU dt a b μ uMin uMax v u ∈ Set.Icc uMin uMax := realClip_mem_Icc huBox _

/-- Stage (4) jittered threshold spike indicator
$S = \mathbf{1}\{v \ge v_{\mathrm{th}} + \sigma \xi\} \in \{0, 1\}$. -/
noncomputable def nosSpikeIndicator (vTh σ ξ v : ℝ) : ℝ := by
  classical exact if vTh + σ * ξ ≤ v then 1 else 0
theorem nosSpikeIndicator_of_le {vTh σ ξ v : ℝ} (h : vTh + σ * ξ ≤ v) :
    nosSpikeIndicator vTh σ ξ v = 1 := by classical simp [nosSpikeIndicator, h]
theorem nosSpikeIndicator_of_lt {vTh σ ξ v : ℝ} (h : v < vTh + σ * ξ) :
    nosSpikeIndicator vTh σ ξ v = 0 := by classical simp [nosSpikeIndicator, not_le.mpr h]
theorem nosSpikeIndicator_mem_Icc (vTh σ ξ v : ℝ) :
    nosSpikeIndicator vTh σ ξ v ∈ Set.Icc 0 1 := by
  classical dsimp [nosSpikeIndicator]; split_ifs <;> constructor <;> norm_num

/-- Stage (4) post-reset membrane state update combining threshold detection and exponential soft
reset. -/
noncomputable def nosSimPostV (c rReset dt vTh σ ξ vClamped : ℝ) : ℝ :=
  discreteSoftResetV c rReset dt (nosSpikeIndicator vTh σ ξ vClamped) vClamped
theorem nosSimPostV_eq (c rReset dt vTh σ ξ vClamped : ℝ) :
    nosSimPostV c rReset dt vTh σ ξ vClamped =
      discreteSoftResetV c rReset dt (nosSpikeIndicator vTh σ ξ vClamped) vClamped := by rfl
theorem nosSimPostV_of_le {c rReset dt vTh σ ξ vClamped : ℝ} (h : vTh + σ * ξ ≤ vClamped) :
    nosSimPostV c rReset dt vTh σ ξ vClamped = softExpResetV c rReset dt vClamped := by
  rw [nosSimPostV_eq, nosSpikeIndicator_of_le h, discreteSoftResetV_one]
theorem nosSimPostV_of_lt {c rReset dt vTh σ ξ vClamped : ℝ} (h : vClamped < vTh + σ * ξ) :
    nosSimPostV c rReset dt vTh σ ξ vClamped = vClamped := by
  rw [nosSimPostV_eq, nosSpikeIndicator_of_lt h, discreteSoftResetV_zero]

/-- Stage (4) post-reset recovery state update $u^+ = \tilde u + d \cdot S$. -/
noncomputable def nosSimPostU (d vTh σ ξ vClamped uClamped : ℝ) : ℝ :=
  uClamped + d * nosSpikeIndicator vTh σ ξ vClamped
theorem nosSimPostU_eq (d vTh σ ξ vClamped uClamped : ℝ) :
    nosSimPostU d vTh σ ξ vClamped uClamped =
      uClamped + d * nosSpikeIndicator vTh σ ξ vClamped := by rfl

/-- State-box invariance of the full discrete-time NOS membrane update. -/
theorem nosSimPostV_nosEulerClampV_mem_Icc {vRest vMax c rReset dt : ℝ}
    (hvBox : vRest ≤ vMax) (hc : c ∈ Set.Icc vRest vMax) (hr : 0 ≤ rReset * dt)
    (α κ β γ lam χ I vTh σ ξ v u : ℝ) :
    nosSimPostV c rReset dt vTh σ ξ
      (nosEulerClampV dt α κ β γ lam χ vRest vMax I v u) ∈ Set.Icc vRest vMax := by
  rw [nosSimPostV_eq]
  exact discreteSoftResetV_mem_Icc (nosSpikeIndicator_mem_Icc vTh σ ξ _) hc
    (nosEulerClampV_mem_Icc hvBox dt α κ β γ lam χ I v u) hr

theorem nosSimPostU_nosEulerClampU_mem_Icc {uMin uMax d : ℝ}
    (huBox : uMin ≤ uMax) (hd : 0 ≤ d) (dt a b μ vTh σ ξ vClamped v u : ℝ) :
    nosSimPostU d vTh σ ξ vClamped
      (nosEulerClampU dt a b μ uMin uMax v u) ∈ Set.Icc uMin (uMax + d) := by
  have hu := nosEulerClampU_mem_Icc huBox dt a b μ v u
  have hs := nosSpikeIndicator_mem_Icc vTh σ ξ vClamped
  rw [nosSimPostU_eq]; exact ⟨by nlinarith [hu.1, hs.1], by nlinarith [hu.2, hs.2]⟩

/-- Emitted spike vector $S_i = \mathbf{1}\{\tilde v_i \ge v_{\mathrm{th}} + \sigma \xi_i\}$ at
Stage (4) of Algorithm 1 (`L2280`). -/
noncomputable def nosSimSpikeVec {ι : Type*} [Fintype ι]
    (dt α κ β γ lam χ vRest vMax vTh σ : ℝ) (W : Matrix ι ι ℝ)
    (gate : ι → ι → ℝ) (η ξ : ι → ℝ) (st : NosSimState ι) (i : ι) : ℝ :=
  nosSpikeIndicator vTh σ (ξ i) (nosEulerClampV dt α κ β γ lam χ vRest vMax
    (nosSimSynInput W gate st.buf i + η i) (st.v i) (st.u i))

/-- Complete coupled four-stage discrete-time NOS network step (Algorithm 1, `L2280`):
pops delayed spikes in Stage (1), adds exogenous drive in Stage (2), applies clamped Euler updates
in Stage (3), and in Stage (4) pushes outgoing spikes `S j` into `st.buf j i` via `delayBufStep`
and applies soft exponential reset and recovery jump `d`. -/
noncomputable def nosSimNetworkStep {ι : Type*} [Fintype ι]
    (dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ : ℝ)
    (W : Matrix ι ι ℝ) (gate : ι → ι → ℝ) (η ξ : ι → ℝ) (st : NosSimState ι) : NosSimState ι :=
  let vClamped : ι → ℝ := fun i ↦ nosEulerClampV dt α κ β γ lam χ vRest vMax
    (nosSimSynInput W gate st.buf i + η i) (st.v i) (st.u i)
  let uClamped : ι → ℝ := fun i ↦ nosEulerClampU dt a b μ uMin uMax (st.v i) (st.u i)
  let S : ι → ℝ := fun i ↦ nosSpikeIndicator vTh σ (ξ i) (vClamped i)
  { v := fun i ↦ nosSimPostV c rReset dt vTh σ (ξ i) (vClamped i)
    u := fun i ↦ nosSimPostU d vTh σ (ξ i) (vClamped i) (uClamped i)
    buf := fun j i ↦ delayBufStep (st.buf j i) (S j) }

theorem nosSimNetworkStep_buf {ι : Type*} [Fintype ι]
    (dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ : ℝ)
    (W : Matrix ι ι ℝ) (gate : ι → ι → ℝ) (η ξ : ι → ℝ) (st : NosSimState ι) (j i : ι) :
    (nosSimNetworkStep dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
      gate η ξ st).buf j i = delayBufStep (st.buf j i)
        (nosSimSpikeVec dt α κ β γ lam χ vRest vMax vTh σ W gate η ξ st j) := by rfl

/-- Joint state-box and per-edge buffer-length preservation of `nosSimNetworkStep`. -/
theorem nosSimNetworkStep_invariants {ι : Type*} [Fintype ι]
    {dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ : ℝ}
    (hvBox : vRest ≤ vMax) (hc : c ∈ Set.Icc vRest vMax) (hr : 0 ≤ rReset * dt)
    (huBox : uMin ≤ uMax) (hd : 0 ≤ d) (W : Matrix ι ι ℝ) (gate : ι → ι → ℝ) (η ξ : ι → ℝ)
    {L : ι → ι → ℕ} {st : NosSimState ι}
    (hL : ∀ j i, 1 ≤ L j i ∧ (st.buf j i).length = L j i) :
    let st' := nosSimNetworkStep dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
      gate η ξ st
    (∀ i, st'.v i ∈ Set.Icc vRest vMax) ∧ (∀ i, st'.u i ∈ Set.Icc uMin (uMax + d)) ∧
    (∀ j i, (st'.buf j i).length = L j i) :=
  ⟨fun i ↦ nosSimPostV_nosEulerClampV_mem_Icc hvBox hc hr α κ β γ lam χ _ vTh σ (ξ i) (st.v i)
      (st.u i),
   fun i ↦ nosSimPostU_nosEulerClampU_mem_Icc huBox hd dt a b μ vTh σ (ξ i) _ (st.v i) (st.u i),
   fun j i ↦ delayBufStep_length (hL j i).1 (hL j i).2 _⟩

/-- Multi-step execution of the coupled Algorithm 1 network simulator over `t : ℕ` ticks. -/
noncomputable def nosSimNetworkRun {ι : Type*} [Fintype ι]
    (dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ : ℝ)
    (W : Matrix ι ι ℝ) (gate : ℕ → ι → ι → ℝ) (η ξ : ℕ → ι → ℝ) (st₀ : NosSimState ι) :
    ℕ → NosSimState ι
  | 0 => st₀
  | t + 1 => nosSimNetworkStep dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
      (gate t) (η t) (ξ t) (nosSimNetworkRun dt α κ β γ lam χ vRest vMax a b μ uMin uMax c
        rReset d vTh σ W gate η ξ st₀ t)

private theorem nosSimNetworkRun_buf_eq_delayBufRun {ι : Type*} [Fintype ι]
    (dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ : ℝ)
    (W : Matrix ι ι ℝ) (gate : ℕ → ι → ι → ℝ) (η ξ : ℕ → ι → ℝ) (st₀ : NosSimState ι)
    (j i : ι) (t : ℕ) :
    (nosSimNetworkRun dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
      gate η ξ st₀ t).buf j i = delayBufRun (st₀.buf j i)
        (fun τ ↦ nosSimSpikeVec dt α κ β γ lam χ vRest vMax vTh σ W (gate τ) (η τ) (ξ τ)
          (nosSimNetworkRun dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
            gate η ξ st₀ τ) j) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [nosSimNetworkRun, nosSimNetworkStep_buf, delayBufRun_succ, ih]

/-- Exact $L_{ji}$-tick causal spike delivery in `nosSimNetworkRun`: when `st₀.buf j i =
List.replicate L 0` (`1 ≤ L`), the arrival popped at `t + L` equals the spike emitted at `t`. -/
theorem delayBufPop_nosSimNetworkRun_add_delay {ι : Type*} [Fintype ι]
    (dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ : ℝ)
    (W : Matrix ι ι ℝ) (gate : ℕ → ι → ι → ℝ) (η ξ : ℕ → ι → ℝ)
    {st₀ : NosSimState ι} {L : ℕ} {j i : ι}
    (hL : 1 ≤ L) (hbuf₀ : st₀.buf j i = List.replicate L 0) (t : ℕ) :
    delayBufPop ((nosSimNetworkRun dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
      gate η ξ st₀ (t + L)).buf j i) =
      nosSimSpikeVec dt α κ β γ lam χ vRest vMax vTh σ W (gate t) (η t) (ξ t)
        (nosSimNetworkRun dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
          gate η ξ st₀ t) j := by
  rw [nosSimNetworkRun_buf_eq_delayBufRun, hbuf₀]; exact delayBufPop_delayBufRun_add_delay hL _ t

/-- Positive propagation delay $\tau > 0$ and time step $\Delta t > 0$ yield a strictly positive
integer delay-buffer length $\lceil \tau / \Delta t \rceil \ge 1$. -/
theorem one_le_natCeil_div {τ dt : ℝ} (hτ : 0 < τ) (hdt : 0 < dt) : 1 ≤ Nat.ceil (τ / dt) :=
  Nat.ceil_pos.mpr (div_pos hτ hdt)

/-- Multi-step state-box and per-edge buffer-length invariance of `nosSimNetworkRun`: buffer
lengths are preserved at every tick `t : ℕ`, and post-step states at every tick `t + 1` lie in
$[v_{\mathrm{rest}}, v_{\max}] \times [u_{\min}, u_{\max} + d]$. -/
theorem nosSimNetworkRun_invariants {ι : Type*} [Fintype ι]
    {dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ : ℝ}
    (hvBox : vRest ≤ vMax) (hc : c ∈ Set.Icc vRest vMax) (hr : 0 ≤ rReset * dt)
    (huBox : uMin ≤ uMax) (hd : 0 ≤ d) (W : Matrix ι ι ℝ)
    (gate : ℕ → ι → ι → ℝ) (η ξ : ℕ → ι → ℝ)
    {L : ι → ι → ℕ} {st₀ : NosSimState ι}
    (hL : ∀ j i, 1 ≤ L j i ∧ (st₀.buf j i).length = L j i) :
    (∀ t j i, ((nosSimNetworkRun dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
        gate η ξ st₀ t).buf j i).length = L j i) ∧
    (∀ t,
      (∀ i, (nosSimNetworkRun dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
          gate η ξ st₀ (t + 1)).v i ∈ Set.Icc vRest vMax) ∧
      (∀ i, (nosSimNetworkRun dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
          gate η ξ st₀ (t + 1)).u i ∈ Set.Icc uMin (uMax + d))) := by
  have hbuf : ∀ t j i,
      ((nosSimNetworkRun dt α κ β γ lam χ vRest vMax a b μ uMin uMax c rReset d vTh σ W
        gate η ξ st₀ t).buf j i).length = L j i := by
    intro t j i
    rw [nosSimNetworkRun_buf_eq_delayBufRun]
    exact delayBufRun_length (hL j i).1 (hL j i).2 _ t
  refine ⟨hbuf, fun t ↦ ?_⟩
  have hstep := nosSimNetworkStep_invariants (α := α) (κ := κ) (β := β) (γ := γ) (lam := lam)
    (χ := χ) (a := a) (b := b) (μ := μ) (vTh := vTh) (σ := σ) hvBox hc hr huBox hd W
    (gate t) (η t) (ξ t) (fun j i ↦ ⟨(hL j i).1, hbuf t j i⟩)
  exact ⟨hstep.1, hstep.2.1⟩

private theorem tendsto_euler_div_sub_zero {f : ℝ → ℝ} {t f' : ℝ} (hf : HasDerivAt f f' t) :
    Tendsto (fun dt : ℝ ↦ (f (t + dt) - (f t + dt * f')) / dt) (𝓝[≠] 0) (𝓝 0) := by
  have hsub : Tendsto (fun dt : ℝ ↦ dt⁻¹ • (f (t + dt) - f t) - f') (𝓝[≠] 0) (𝓝 (f' - f')) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hf).sub tendsto_const_nhds
  rw [sub_self] at hsub; refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt hdt
  have hdt0 : dt ≠ 0 := Set.mem_compl_singleton_iff.mp hdt
  simp only [smul_eq_mul]; field_simp [hdt0]; ring

theorem tendsto_nosEuler_v_truncation_zero {vu : ℝ → ℝ × ℝ} {α κ β γ lam χ vRest I t : ℝ}
    (hv : HasDerivAt (Prod.fst ∘ vu) (nosVDrift α κ β γ lam χ vRest I (vu t).1 (vu t).2) t) :
    Tendsto (fun dt : ℝ ↦
      ((vu (t + dt)).1 -
        ((vu t).1 + dt * nosVDrift α κ β γ lam χ vRest I (vu t).1 (vu t).2)) / dt)
      (𝓝[≠] 0) (𝓝 0) := tendsto_euler_div_sub_zero hv

theorem tendsto_nosEuler_u_truncation_zero {vu : ℝ → ℝ × ℝ} {a b μ t : ℝ}
    (hu : HasDerivAt (Prod.snd ∘ vu) (nosUDrift a b μ (vu t).1 (vu t).2) t) :
    Tendsto (fun dt : ℝ ↦ ((vu (t + dt)).2 -
      ((vu t).2 + dt * nosUDrift a b μ (vu t).1 (vu t).2)) / dt) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_euler_div_sub_zero hu

/-- Joint first-order continuous-time ODE consistency of the two-state forward-Euler NOS step. -/
theorem tendsto_nosEuler_truncation_zero {vu : ℝ → ℝ × ℝ} {α κ β γ lam χ vRest I a b μ t : ℝ}
    (hv : HasDerivAt (Prod.fst ∘ vu) (nosVDrift α κ β γ lam χ vRest I (vu t).1 (vu t).2) t)
    (hu : HasDerivAt (Prod.snd ∘ vu) (nosUDrift a b μ (vu t).1 (vu t).2) t) :
    Tendsto (fun dt : ℝ ↦ ((vu (t + dt)).1 -
      ((vu t).1 + dt * nosVDrift α κ β γ lam χ vRest I (vu t).1 (vu t).2)) / dt) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun dt : ℝ ↦ ((vu (t + dt)).2 -
      ((vu t).2 + dt * nosUDrift a b μ (vu t).1 (vu t).2)) / dt) (𝓝[≠] 0) (𝓝 0) :=
  ⟨tendsto_nosEuler_v_truncation_zero hv, tendsto_nosEuler_u_truncation_zero hu⟩

end Papers.arxiv_2509_23516
end
