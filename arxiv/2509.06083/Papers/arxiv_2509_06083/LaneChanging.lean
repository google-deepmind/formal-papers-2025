module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Piu, Giuseppe Visconti, Gabriella
   Puppo, "Second-order multilane traffic flow models: from the microscopic to the macroscopic
   scale", arXiv:2509.06083 (v2), https://arxiv.org/abs/2509.06083, DOI:
   https://doi.org/10.1051/m2an/2026055. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2509_06083.Defs

/-!
# Macroscopic Lane-Changing Probabilities and Coupling Terms

Macroscopic lane-changing criteria, raw and tie-broken transition probabilities, and balance-law
coupling terms $S_j, C_j, R_j, Q_j$ from Section 3 of Matteo Piu, Giuseppe Visconti, and Gabriella
Puppo, *Second-order multilane traffic flow models: from the microscopic to the macroscopic scale*
(`arXiv:2509.06083v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_06083.laneChangeIndicator`,
  `Papers.arxiv_2509_06083.linearTransferFraction`,
  `Papers.arxiv_2509_06083.rawLaneChangeProb`: macroscopic indicator $\mathbf{1}_{lc}$, mass
  fraction $g(\rho)$, and raw probability $\tilde\pi^{h \to k}$, with mutual exclusion of opposite
  lane changes (`rawLaneChangeProb_reverse_eq_zero`).
* `Papers.arxiv_2509_06083.laneEventProb`, `Papers.arxiv_2509_06083.syncLaneChangeProb`:
  prioritized per-lane probability $\pi^{h \to k}$ in lane $j$ under the paper's tie-breaking
  hierarchy, and globally synchronized kernel reconciling adjacent-lane priorities for any $J$.
* `Papers.arxiv_2509_06083.massSource`, `Papers.arxiv_2509_06083.convectiveCoupling`,
  `Papers.arxiv_2509_06083.relaxationShift`, `Papers.arxiv_2509_06083.momentumSource`:
  macroscopic balance-law coupling terms $S_j, C_j, R_j, Q_j$, with total mass conservation
  `sum_massSource_eq_zero` and unit-interval bounds $C_j \in [0, 1]$ and $C_j < 1$.

## Source correspondence

* Macroscopic lane-changing probabilities and tie-breaking (`arxiv.tex:591-625`).
* Source and coupling terms $C_j, R_j, Q_j, S_j$ (`arxiv.tex:518-528`,
  `arxiv.tex:576-579`, `arxiv.tex:689-697`).

## Formalization Notes

* In `\label{def:prob}` (`arxiv.tex:598-603`), the prose introduces the probability of jumping
  from lane $j$ to lane $j'$, $\tilde\pi^{j \to j'}$, under $v_{j'} > (1 + \eta) v_j$ and
  $\rho_{j'} < \mu$, whereas the display equation header writes $\tilde\pi^{j' \to j}$; we index
  `rawLaneChangeProb` consistently as $(h, k) \mapsto \tilde\pi^{h \to k}$ from source lane $h$ to
  target lane $k$.
* In the tie-breaking rules (`arxiv.tex:620-624`), item 2 writes $\tilde\pi^{j \to j+1} = 0$
  instead of $\tilde\pi^{j+1 \to j} = 0$ on an incoming tie, and item 3 sets outgoing symbols to
  zero in its inline equations while stating in prose that outgoing transitions are prioritized over
  incoming ones; `laneEventProb` follows the prose priority order (outgoing left $j \to j + 1$,
  outgoing right $j \to j - 1$, incoming from right $j - 1 \to j$, incoming from left
  $j + 1 \to j$), guaranteeing $C_j \in [0, 1]$, and `syncLaneChangeProb` reconciles adjacent
  interior lanes for $J \ge 4$ so $\sum_j S_j = 0$ and $C_j \in [0, 1]$ hold simultaneously.
-/

public section

namespace Papers.arxiv_2509_06083

open Finset Set

/-! ### Macroscopic lane-changing probabilities and tie-breaking -/

/-- Macroscopic lane-change indicator
$\mathbf{1}_{lc}(\rho_{\mathrm{tgt}}, \rho_{\mathrm{src}}, v_{\mathrm{src}}, v_{\mathrm{tgt}}) =
\max\{0, \min\{\mathrm{sign}(v_{\mathrm{tgt}} - (1 + \eta) v_{\mathrm{src}}),
\mathrm{sign}(\mu - \rho_{\mathrm{tgt}})\}\}$ encoding the incentive criterion
$v_{\mathrm{tgt}} > (1 + \eta) v_{\mathrm{src}}$ and safety criterion
$\rho_{\mathrm{tgt}} < \mu$. -/
noncomputable def laneChangeIndicator (η μ ρTarget vSource vTarget : ℝ) : ℝ :=
  max 0 (min (Real.sign (vTarget - (1 + η) * vSource)) (Real.sign (μ - ρTarget)))

@[simp, grind =]
theorem laneChangeIndicator_apply (η μ ρTarget vSource vTarget : ℝ) :
    laneChangeIndicator η μ ρTarget vSource vTarget =
      max 0 (min (Real.sign (vTarget - (1 + η) * vSource)) (Real.sign (μ - ρTarget))) := by
  rfl

/-- `laneChangeIndicator` evaluates to $1$ when both the incentive condition
$v_{\mathrm{tgt}} > (1 + \eta) v_{\mathrm{src}}$ and safety condition $\rho_{\mathrm{tgt}} < \mu$
hold, and to $0$ otherwise. -/
theorem laneChangeIndicator_eq_ite (η μ ρTarget vSource vTarget : ℝ) :
    laneChangeIndicator η μ ρTarget vSource vTarget =
      if (1 + η) * vSource < vTarget ∧ ρTarget < μ then 1 else 0 := by
  rw [laneChangeIndicator_apply]
  split_ifs with h
  · rcases h with ⟨hv, hρ⟩
    rw [Real.sign_of_pos (sub_pos.mpr hv), Real.sign_of_pos (sub_pos.mpr hρ)]
    norm_num
  · rw [not_and_or] at h
    rcases h with hv | hρ
    · have hv' : vTarget - (1 + η) * vSource ≤ 0 := sub_nonpos.mpr (not_lt.mp hv)
      have hs : Real.sign (vTarget - (1 + η) * vSource) ≤ 0 := by
        rcases eq_or_lt_of_le hv' with heq | hlt
        · simp [heq]
        · simp [Real.sign_of_neg hlt]
      exact max_eq_left (le_trans (min_le_left _ _) hs)
    · have hρ' : μ - ρTarget ≤ 0 := sub_nonpos.mpr (not_lt.mp hρ)
      have hs : Real.sign (μ - ρTarget) ≤ 0 := by
        rcases eq_or_lt_of_le hρ' with heq | hlt
        · simp [heq]
        · simp [Real.sign_of_neg hlt]
      exact max_eq_left (le_trans (min_le_right _ _) hs)

theorem laneChangeIndicator_nonneg (η μ ρTarget vSource vTarget : ℝ) :
    0 ≤ laneChangeIndicator η μ ρTarget vSource vTarget := by
  rw [laneChangeIndicator_apply]
  exact le_max_left _ _

theorem laneChangeIndicator_le_one (η μ ρTarget vSource vTarget : ℝ) :
    laneChangeIndicator η μ ρTarget vSource vTarget ≤ 1 := by
  rw [laneChangeIndicator_eq_ite]
  split_ifs <;> norm_num

/-- Linear mass-transfer fraction $g(\rho) = 1 - 2 \rho / \rho^{\max}$ (`arxiv.tex:697`). -/
noncomputable def linearTransferFraction (ρmax ρ : ℝ) : ℝ :=
  1 - 2 * (ρ / ρmax)

@[simp, grind =]
theorem linearTransferFraction_apply (ρmax ρ : ℝ) :
    linearTransferFraction ρmax ρ = 1 - 2 * (ρ / ρmax) := by
  rfl

/-- Strict upper bound $g(\rho) < 1$ on `linearTransferFraction` whenever $\rho > 0$ and
$\rho^{\max} > 0$. -/
theorem linearTransferFraction_lt_one {ρmax ρ : ℝ} (hρmax : 0 < ρmax) (hρ : 0 < ρ) :
    linearTransferFraction ρmax ρ < 1 := by
  rw [linearTransferFraction_apply]
  linarith [div_pos hρ hρmax]

/-- Nonnegativity $g(\rho) \ge 0$ of `linearTransferFraction` in the safe target regime
$\rho < \mu \le \rho^{\max} / 2$. -/
theorem linearTransferFraction_nonneg_of_lt {ρmax μ ρ : ℝ} (hρmax : 0 < ρmax)
    (hμ : μ ≤ ρmax / 2) (hρ : ρ < μ) :
    0 ≤ linearTransferFraction ρmax ρ := by
  rw [linearTransferFraction_apply]
  have h1 : 2 * ρ ≤ ρmax := by linarith
  have h2 : 2 * (ρ / ρmax) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hρmax]
    exact h1
  linarith

/-- Upper bound $g(\rho) \le 1$ on `linearTransferFraction` whenever $\rho \ge 0$ and
$\rho^{\max} > 0$. -/
theorem linearTransferFraction_le_one {ρmax ρ : ℝ} (hρmax : 0 < ρmax) (hρ : 0 ≤ ρ) :
    linearTransferFraction ρmax ρ ≤ 1 := by
  rw [linearTransferFraction_apply]
  linarith [div_nonneg hρ hρmax.le]

/-- Raw (unprioritized) probability $\tilde\pi^{h \to k} = g(\rho_k) \mathbf{1}_{lc}$ of a lane
change from source lane $h$ to target lane $k$ when $k \in T_h$, and $0$ when $k \notin T_h$. -/
noncomputable def rawLaneChangeProb {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ)
    (h k : Fin J) : ℝ :=
  if k ∈ interactingLanes h then
    g (ρ k) * laneChangeIndicator η μ (ρ k) (v h) (v k)
  else
    0

@[simp, grind =]
theorem rawLaneChangeProb_apply {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ)
    (h k : Fin J) :
    rawLaneChangeProb g η μ ρ v h k =
      if k ∈ interactingLanes h then
        g (ρ k) * laneChangeIndicator η μ (ρ k) (v h) (v k)
      else
        0 := by
  rfl

theorem rawLaneChangeProb_of_notMem {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ)
    {h k : Fin J} (hk : k ∉ interactingLanes h) :
    rawLaneChangeProb g η μ ρ v h k = 0 := by
  simp [hk]

/-- Nonnegativity of `rawLaneChangeProb` assuming $g(\rho_k) \ge 0$ only on safe target lanes
$\rho_k < \mu$; congested lanes with $\rho_k \ge \mu$ are annihilated by the safety indicator. -/
theorem rawLaneChangeProb_nonneg {J : ℕ} {g : ℝ → ℝ} {η μ : ℝ} {ρ v : Fin J → ℝ}
    (hg0 : ∀ k, ρ k < μ → 0 ≤ g (ρ k)) (a b : Fin J) :
    0 ≤ rawLaneChangeProb g η μ ρ v a b := by
  rw [rawLaneChangeProb_apply]
  split_ifs
  · rw [laneChangeIndicator_eq_ite]
    split_ifs with h
    · rw [mul_one]
      exact hg0 b h.2
    · rw [mul_zero]
  · exact le_rfl

/-- Upper bound $\tilde\pi^{a \to b} \le 1$ assuming $g(\rho_k) \le 1$ only on safe target lanes
$\rho_k < \mu$. -/
theorem rawLaneChangeProb_le_one {J : ℕ} {g : ℝ → ℝ} {η μ : ℝ} {ρ v : Fin J → ℝ}
    (hg1 : ∀ k, ρ k < μ → g (ρ k) ≤ 1) (a b : Fin J) :
    rawLaneChangeProb g η μ ρ v a b ≤ 1 := by
  rw [rawLaneChangeProb_apply]
  split_ifs
  · rw [laneChangeIndicator_eq_ite]
    split_ifs with h
    · rw [mul_one]
      exact hg1 b h.2
    · rw [mul_zero]
      norm_num
  · norm_num

/-- Strict upper bound $\tilde\pi^{a \to b} < 1$ assuming $g(\rho_k) < 1$ only on safe target lanes
$\rho_k < \mu$. -/
theorem rawLaneChangeProb_lt_one {J : ℕ} {g : ℝ → ℝ} {η μ : ℝ} {ρ v : Fin J → ℝ}
    (hg1 : ∀ k, ρ k < μ → g (ρ k) < 1) (a b : Fin J) :
    rawLaneChangeProb g η μ ρ v a b < 1 := by
  rw [rawLaneChangeProb_apply]
  split_ifs
  · rw [laneChangeIndicator_eq_ite]
    split_ifs with h
    · rw [mul_one]
      exact hg1 b h.2
    · rw [mul_zero]
      norm_num
  · norm_num

/-- Mutual exclusion of opposite lane changes (`arxiv.tex:609-610`): when $\eta \ge 0$ and
velocities are nonnegative, if $\tilde\pi^{j' \to j} > 0$ then $\tilde\pi^{j \to j'} = 0$. -/
theorem rawLaneChangeProb_reverse_eq_zero {J : ℕ} {g : ℝ → ℝ} {η μ : ℝ} {ρ v : Fin J → ℝ}
    {j j' : Fin J} (hη : 0 ≤ η) (hvj' : 0 ≤ v j')
    (hpos : 0 < rawLaneChangeProb g η μ ρ v j' j) :
    rawLaneChangeProb g η μ ρ v j j' = 0 := by
  rw [rawLaneChangeProb_apply] at hpos ⊢
  split_ifs at hpos with hmem
  · rw [laneChangeIndicator_eq_ite] at hpos
    split_ifs at hpos with hcond
    · rcases hcond with ⟨hinc, _⟩
      have hrev_not : ¬ ((1 + η) * v j < v j' ∧ ρ j' < μ) := by
        rintro ⟨hinc_rev, _⟩
        have hvj_pos : 0 < v j := lt_of_le_of_lt (mul_nonneg (by linarith) hvj') hinc
        nlinarith
      split_ifs with hmem'
      · rw [laneChangeIndicator_eq_ite]
        split_ifs
        exact mul_zero _
      · rfl
    · simp at hpos
  · simp at hpos

/-- Raw probability of outgoing left ($j \to j + 1$) in lane $j$, or $0$ at $j = J - 1$. -/
noncomputable def rawOutLeft {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) : ℝ :=
  if h : (j : ℕ) + 1 < J then
    rawLaneChangeProb g η μ ρ v j ⟨(j : ℕ) + 1, h⟩
  else 0

@[simp]
theorem rawOutLeft_apply {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) :
    rawOutLeft g η μ ρ v j =
      if h : (j : ℕ) + 1 < J then rawLaneChangeProb g η μ ρ v j ⟨(j : ℕ) + 1, h⟩ else 0 := by
  rfl

/-- Raw probability of outgoing right ($j \to j - 1$) in lane $j$, or $0$ at $j = 0$. -/
noncomputable def rawOutRight {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) : ℝ :=
  if h : 0 < (j : ℕ) then
    rawLaneChangeProb g η μ ρ v j ⟨(j : ℕ) - 1, by omega⟩
  else 0

@[simp]
theorem rawOutRight_apply {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) :
    rawOutRight g η μ ρ v j =
      if h : 0 < (j : ℕ) then rawLaneChangeProb g η μ ρ v j ⟨(j : ℕ) - 1, by omega⟩ else 0 := by
  rfl

/-- Raw probability of incoming from right ($j - 1 \to j$) into lane $j$, or $0$ at $j = 0$. -/
noncomputable def rawInRight {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) : ℝ :=
  if h : 0 < (j : ℕ) then
    rawLaneChangeProb g η μ ρ v ⟨(j : ℕ) - 1, by omega⟩ j
  else 0

@[simp]
theorem rawInRight_apply {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) :
    rawInRight g η μ ρ v j =
      if h : 0 < (j : ℕ) then rawLaneChangeProb g η μ ρ v ⟨(j : ℕ) - 1, by omega⟩ j else 0 := by
  rfl

/-- Raw probability of incoming from left ($j + 1 \to j$) into lane $j$, or $0$ at $j = J - 1$. -/
noncomputable def rawInLeft {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) : ℝ :=
  if h : (j : ℕ) + 1 < J then
    rawLaneChangeProb g η μ ρ v ⟨(j : ℕ) + 1, h⟩ j
  else 0

@[simp]
theorem rawInLeft_apply {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) :
    rawInLeft g η μ ρ v j =
      if h : (j : ℕ) + 1 < J then rawLaneChangeProb g η μ ρ v ⟨(j : ℕ) + 1, h⟩ j else 0 := by
  rfl

/-- Maximum raw probability $\pi^{\max}$ among the four candidate lane-change events involving
lane $j$ (`arxiv.tex:617`). -/
noncomputable def maxLaneEventProb {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ)
    (j : Fin J) : ℝ :=
  max (max (rawOutLeft g η μ ρ v j) (rawOutRight g η μ ρ v j))
    (max (rawInRight g η μ ρ v j) (rawInLeft g η μ ρ v j))

@[simp]
theorem maxLaneEventProb_apply {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) :
    maxLaneEventProb g η μ ρ v j =
      max (max (rawOutLeft g η μ ρ v j) (rawOutRight g η μ ρ v j))
        (max (rawInRight g η μ ρ v j) (rawInLeft g η μ ρ v j)) := by
  rfl

/-- Prioritized lane-change probability $\pi^{h \to k}$ from the perspective of reference lane $j$
(`arxiv.tex:613-624`), selecting the unique maximum event under the
paper's tie-breaking hierarchy:
1. Outgoing left ($j \to j + 1$) beats outgoing right ($j \to j - 1$) and all incoming events;
2. Outgoing right ($j \to j - 1$) beats all incoming events;
3. Incoming from right ($j - 1 \to j$) beats incoming from left ($j + 1 \to j$). -/
noncomputable def laneEventProb {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ)
    (j h k : Fin J) : ℝ :=
  let pOL := rawOutLeft g η μ ρ v j
  let pOR := rawOutRight g η μ ρ v j
  let pIR := rawInRight g η μ ρ v j
  let pIL := rawInLeft g η μ ρ v j
  let pMax := maxLaneEventProb g η μ ρ v j
  if h = j ∧ (j : ℕ) + 1 = (k : ℕ) then
    if pOL = pMax then pOL else 0
  else if h = j ∧ (k : ℕ) + 1 = (j : ℕ) then
    if pOR = pMax ∧ pOL < pMax then pOR else 0
  else if (h : ℕ) + 1 = (j : ℕ) ∧ k = j then
    if pIR = pMax ∧ pOL < pMax ∧ pOR < pMax then pIR else 0
  else if (j : ℕ) + 1 = (h : ℕ) ∧ k = j then
    if pIL = pMax ∧ pOL < pMax ∧ pOR < pMax ∧ pIR < pMax then pIL else 0
  else
    0

theorem laneEventProb_apply {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ)
    (j h k : Fin J) :
    laneEventProb g η μ ρ v j h k =
      let pOL := rawOutLeft g η μ ρ v j
      let pOR := rawOutRight g η μ ρ v j
      let pIR := rawInRight g η μ ρ v j
      let pIL := rawInLeft g η μ ρ v j
      let pMax := maxLaneEventProb g η μ ρ v j
      if h = j ∧ (j : ℕ) + 1 = (k : ℕ) then
        if pOL = pMax then pOL else 0
      else if h = j ∧ (k : ℕ) + 1 = (j : ℕ) then
        if pOR = pMax ∧ pOL < pMax then pOR else 0
      else if (h : ℕ) + 1 = (j : ℕ) ∧ k = j then
        if pIR = pMax ∧ pOL < pMax ∧ pOR < pMax then pIR else 0
      else if (j : ℕ) + 1 = (h : ℕ) ∧ k = j then
        if pIL = pMax ∧ pOL < pMax ∧ pOR < pMax ∧ pIR < pMax then pIL else 0
      else 0 := by
  rfl

/-- Globally synchronized transition probability kernel $(h, k) \mapsto \pi^{h \to k}$, retaining
a candidate transition only when it is simultaneously selected by source lane $h$ and target lane
$k$. This yields a single reference-independent matrix `Fin J → Fin J → ℝ` satisfying both exact
mass conservation $\sum_j S_j = 0$ and $C_j \in [0, 1]$ for arbitrary $J$. -/
noncomputable def syncLaneChangeProb {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ)
    (h k : Fin J) : ℝ :=
  min (laneEventProb g η μ ρ v h h k) (laneEventProb g η μ ρ v k h k)

@[simp, grind =]
theorem syncLaneChangeProb_apply {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) (ρ v : Fin J → ℝ)
    (h k : Fin J) :
    syncLaneChangeProb g η μ ρ v h k =
      min (laneEventProb g η μ ρ v h h k) (laneEventProb g η μ ρ v k h k) := by
  rfl

/-- Every prioritized event probability $\pi^{h \to k}$ in lane $j$ is nonnegative whenever
$g(\rho_k) \ge 0$ on every safe target lane $\rho_k < \mu$. -/
theorem laneEventProb_nonneg {J : ℕ} {g : ℝ → ℝ} {η μ : ℝ} {ρ v : Fin J → ℝ}
    (hg : ∀ k, ρ k < μ → 0 ≤ g (ρ k)) (j h k : Fin J) :
    0 ≤ laneEventProb g η μ ρ v j h k := by
  have hraw : ∀ a b, 0 ≤ rawLaneChangeProb g η μ ρ v a b := rawLaneChangeProb_nonneg hg
  have hOL : 0 ≤ rawOutLeft g η μ ρ v j := by
    rw [rawOutLeft_apply]; split_ifs <;> [exact hraw _ _; exact le_rfl]
  have hOR : 0 ≤ rawOutRight g η μ ρ v j := by
    rw [rawOutRight_apply]; split_ifs <;> [exact hraw _ _; exact le_rfl]
  have hIR : 0 ≤ rawInRight g η μ ρ v j := by
    rw [rawInRight_apply]; split_ifs <;> [exact hraw _ _; exact le_rfl]
  have hIL : 0 ≤ rawInLeft g η μ ρ v j := by
    rw [rawInLeft_apply]; split_ifs <;> [exact hraw _ _; exact le_rfl]
  rw [laneEventProb_apply]
  dsimp only
  split_ifs
  all_goals first | exact hOL | exact hOR | exact hIR | exact hIL | exact le_refl (0 : ℝ)

/-- On a two-lane road ($J = 2$) with $\eta \ge 0$ and $v \ge 0$, at most one direction between
lanes $0$ and $1$ can be positive, so `laneEventProb` agrees identically across both lanes and
equals `rawLaneChangeProb`. -/
theorem laneEventProb_fin_two_eq_raw {g : ℝ → ℝ} {η μ : ℝ} {ρ v : Fin 2 → ℝ}
    (hg : ∀ k, ρ k < μ → 0 ≤ g (ρ k)) (hη : 0 ≤ η) (hv : ∀ k, 0 ≤ v k)
    (j j' : Fin 2) (hmem : j' ∈ interactingLanes j) :
    laneEventProb g η μ ρ v j j j' = rawLaneChangeProb g η μ ρ v j j' ∧
      laneEventProb g η μ ρ v j j' j = rawLaneChangeProb g η μ ρ v j' j := by
  set r01 := rawLaneChangeProb g η μ ρ v 0 1 with hr01_def
  set r10 := rawLaneChangeProb g η μ ρ v 1 0 with hr10_def
  have h01 : 0 ≤ r01 := rawLaneChangeProb_nonneg hg 0 1
  have h10 : 0 ≤ r10 := rawLaneChangeProb_nonneg hg 1 0
  have hexcl : r01 = 0 ∨ r10 = 0 := by
    rcases eq_or_lt_of_le h10 with h0 | hpos
    · exact Or.inr h0.symm
    · exact Or.inl (rawLaneChangeProb_reverse_eq_zero hη (hv 1) hpos)
  fin_cases j <;> fin_cases j'
  · simp at hmem
  · change laneEventProb g η μ ρ v 0 0 1 = r01 ∧ laneEventProb g η μ ρ v 0 1 0 = r10
    have hOR : rawOutRight g η μ ρ v 0 = 0 := by simp [rawOutRight_apply]
    have hIR : rawInRight g η μ ρ v 0 = 0 := by simp [rawInRight_apply]
    have hOL : rawOutLeft g η μ ρ v 0 = r01 := by
      rw [rawOutLeft_apply]; split_ifs with h <;> [exact hr01_def.symm; omega]
    have hIL : rawInLeft g η μ ρ v 0 = r10 := by
      rw [rawInLeft_apply]; split_ifs with h <;> [exact hr10_def.symm; omega]
    have he1 : laneEventProb g η μ ρ v 0 0 1 =
        if rawOutLeft g η μ ρ v 0 = maxLaneEventProb g η μ ρ v 0 then
          rawOutLeft g η μ ρ v 0 else 0 := by
      rw [laneEventProb_apply]; simp
    have he2 : laneEventProb g η μ ρ v 0 1 0 =
        if rawInLeft g η μ ρ v 0 = maxLaneEventProb g η μ ρ v 0 ∧
            rawOutLeft g η μ ρ v 0 < maxLaneEventProb g η μ ρ v 0 ∧
            rawOutRight g η μ ρ v 0 < maxLaneEventProb g η μ ρ v 0 ∧
            rawInRight g η μ ρ v 0 < maxLaneEventProb g η μ ρ v 0 then
          rawInLeft g η μ ρ v 0 else 0 := by
      rw [laneEventProb_apply]; simp
    rw [he1, he2, maxLaneEventProb_apply, hOR, hIR, hOL, hIL]
    have hmax_zero_r10 : max (max (0 : ℝ) 0) (max 0 r10) = r10 := by
      rw [max_self, max_eq_right h10, max_eq_right h10]
    have hmax_r01_zero : max (max r01 0) (max (0 : ℝ) 0) = r01 := by
      rw [max_self, max_eq_left h01, max_eq_left h01]
    rcases hexcl with hzero | hzero
    · rw [hzero, hmax_zero_r10]
      rcases eq_or_lt_of_le h10 with h10z | h10p
      · rw [← h10z]; simp
      · constructor
        · split_ifs with hc <;> [exact absurd hc h10p.ne; rfl]
        · split_ifs with hc
          · rfl
          · exfalso; exact hc ⟨rfl, h10p, h10p, h10p⟩
    · rw [hzero, hmax_r01_zero]
      constructor
      · simp
      · split_ifs with hc
        · exfalso; exact lt_irrefl _ hc.2.1
        · rfl
  · change laneEventProb g η μ ρ v 1 1 0 = r10 ∧ laneEventProb g η μ ρ v 1 0 1 = r01
    have hOL : rawOutLeft g η μ ρ v 1 = 0 := by simp [rawOutLeft_apply]
    have hIL : rawInLeft g η μ ρ v 1 = 0 := by simp [rawInLeft_apply]
    have hOR : rawOutRight g η μ ρ v 1 = r10 := by
      rw [rawOutRight_apply]; split_ifs with h <;> [exact hr10_def.symm; omega]
    have hIR : rawInRight g η μ ρ v 1 = r01 := by
      rw [rawInRight_apply]; split_ifs with h <;> [exact hr01_def.symm; omega]
    have he1 : laneEventProb g η μ ρ v 1 1 0 =
        if rawOutRight g η μ ρ v 1 = maxLaneEventProb g η μ ρ v 1 ∧
            rawOutLeft g η μ ρ v 1 < maxLaneEventProb g η μ ρ v 1 then
          rawOutRight g η μ ρ v 1 else 0 := by
      rw [laneEventProb_apply]; simp
    have he2 : laneEventProb g η μ ρ v 1 0 1 =
        if rawInRight g η μ ρ v 1 = maxLaneEventProb g η μ ρ v 1 ∧
            rawOutLeft g η μ ρ v 1 < maxLaneEventProb g η μ ρ v 1 ∧
            rawOutRight g η μ ρ v 1 < maxLaneEventProb g η μ ρ v 1 then
          rawInRight g η μ ρ v 1 else 0 := by
      rw [laneEventProb_apply]; simp
    rw [he1, he2, maxLaneEventProb_apply, hOL, hIL, hOR, hIR]
    have hmax_zero_r01 : max (max (0 : ℝ) 0) (max r01 0) = r01 := by
      rw [max_self, max_eq_left h01, max_eq_right h01]
    have hmax_r10_zero : max (max 0 r10) (max (0 : ℝ) 0) = r10 := by
      rw [max_self, max_eq_right h10, max_eq_left h10]
    rcases hexcl with hzero | hzero
    · rw [hzero, hmax_r10_zero]
      rcases eq_or_lt_of_le h10 with h10z | h10p
      · rw [← h10z]; simp
      · constructor
        · split_ifs with hc
          · rfl
          · exfalso; exact hc ⟨rfl, h10p⟩
        · split_ifs with hc
          · exfalso; exact lt_irrefl _ hc.2.2
          · rfl
    · rw [hzero, hmax_zero_r01]
      rcases eq_or_lt_of_le h01 with h01z | h01p
      · rw [← h01z]; simp
      · constructor
        · split_ifs with hc
          · exfalso; exact h01p.ne hc.1
          · rfl
        · split_ifs with hc
          · rfl
          · exfalso; exact hc ⟨rfl, h01p, h01p⟩
  · simp at hmem

/-! ### Macroscopic source and coupling terms $S_j, C_j, R_j, Q_j$ -/

/-- Mass-exchange source term
$S_j = \sum_{j' \in T_j} (\pi^{j' \to j} A(\rho_{j'}, \rho_j) \rho_j -
\pi^{j \to j'} A(\rho_j, \rho_{j'}) \rho_{j'})$ (`arxiv.tex:689-691`),
parameterized by a transition-probability kernel `prob : Fin J → Fin J → ℝ`. -/
noncomputable def massSource {J : ℕ} (prob : Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (ρ : Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ j' ∈ interactingLanes j,
    (prob j' j * A (ρ j') (ρ j) * ρ j - prob j j' * A (ρ j) (ρ j') * ρ j')

@[simp, grind =]
theorem massSource_apply {J : ℕ} (prob : Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (ρ : Fin J → ℝ) (j : Fin J) :
    massSource prob A ρ j =
      ∑ j' ∈ interactingLanes j,
        (prob j' j * A (ρ j') (ρ j) * ρ j - prob j j' * A (ρ j) (ρ j') * ρ j') := by
  rfl

/-- Convective coupling coefficient
$C_j = \sum_{j' \in T_j} (\pi^{j' \to j} + \pi^{j \to j'})$ in Model 1 (`arxiv.tex:520`). -/
noncomputable def convectiveCoupling {J : ℕ} (prob : Fin J → Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ j' ∈ interactingLanes j, (prob j' j + prob j j')

@[simp, grind =]
theorem convectiveCoupling_apply {J : ℕ} (prob : Fin J → Fin J → ℝ) (j : Fin J) :
    convectiveCoupling prob j = ∑ j' ∈ interactingLanes j, (prob j' j + prob j j') := by
  rfl

/-- Relaxation velocity shift
$R_j = \sum_{j' \in T_j} (\pi^{j' \to j} (V_j(\rho_j^G) - V_j(\rho_j)) +
\pi^{j \to j'} (V_j(\rho_j^L) - V_j(\rho_j)))$ in Model 1 (`arxiv.tex:521`). -/
noncomputable def relaxationShift {J : ℕ} (prob : Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (ρ : Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ j' ∈ interactingLanes j,
    (prob j' j * (V j (gainDensity A (ρ j) (ρ j')) - V j (ρ j)) +
      prob j j' * (V j (lossDensity A (ρ j) (ρ j')) - V j (ρ j)))

@[simp, grind =]
theorem relaxationShift_apply {J : ℕ} (prob : Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (ρ : Fin J → ℝ) (j : Fin J) :
    relaxationShift prob A V ρ j =
      ∑ j' ∈ interactingLanes j,
        (prob j' j * (V j (gainDensity A (ρ j) (ρ j')) - V j (ρ j)) +
          prob j j' * (V j (lossDensity A (ρ j) (ρ j')) - V j (ρ j))) := by
  rfl

/-- Generalized-momentum lane-change source term
$Q_j = \sum_{j' \in T_j} (\pi^{j' \to j} (\rho_j^G (v_j + P(\rho_j^G)) - y_j) +
\pi^{j \to j'} (\rho_j^L (v_j + P(\rho_j^L)) - y_j))$ in Model 2 (`arxiv.tex:577-578`). -/
noncomputable def momentumSource {J : ℕ} (prob : Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (P : ℝ → ℝ) (ρ v : Fin J → ℝ) (j : Fin J) : ℝ :=
  let yj := macroGenMomentum P (ρ j) (v j)
  ∑ j' ∈ interactingLanes j,
    (prob j' j * (macroGenMomentum P (gainDensity A (ρ j) (ρ j')) (v j) - yj) +
      prob j j' * (macroGenMomentum P (lossDensity A (ρ j) (ρ j')) (v j) - yj))

@[simp, grind =]
theorem momentumSource_apply {J : ℕ} (prob : Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (P : ℝ → ℝ) (ρ v : Fin J → ℝ) (j : Fin J) :
    momentumSource prob A P ρ v j =
      ∑ j' ∈ interactingLanes j,
        (prob j' j * (macroGenMomentum P (gainDensity A (ρ j) (ρ j')) (v j) -
            macroGenMomentum P (ρ j) (v j)) +
          prob j j' * (macroGenMomentum P (lossDensity A (ρ j) (ρ j')) (v j) -
            macroGenMomentum P (ρ j) (v j))) := by
  rfl

/-- Single-lane vanishing: when $J = 1$, all four lane-changing coupling terms $S_0, C_0, R_0, Q_0$
vanish identically, reducing both Model 1 and Model 2 to the single-lane Aw-Rascle-Zhang system. -/
theorem coupling_terms_fin_one (prob : Fin 1 → Fin 1 → ℝ) (A : ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (V : Fin 1 → ℝ → ℝ) (ρ v : Fin 1 → ℝ) (j : Fin 1) :
    massSource prob A ρ j = 0 ∧
      convectiveCoupling prob j = 0 ∧
      relaxationShift prob A V ρ j = 0 ∧
      momentumSource prob A P ρ v j = 0 := by
  simp [massSource_apply, convectiveCoupling_apply, relaxationShift_apply, momentumSource_apply]

/-- Vanishing of all lane-change terms whenever all transition probabilities involving lane $j$
are zero. -/
theorem coupling_terms_eq_zero_of_prob_zero {J : ℕ} {prob : Fin J → Fin J → ℝ} (A : ℝ → ℝ → ℝ)
    (P : ℝ → ℝ) (V : Fin J → ℝ → ℝ) (ρ v : Fin J → ℝ) {j : Fin J}
    (hprob : ∀ j' ∈ interactingLanes j, prob j' j = 0 ∧ prob j j' = 0) :
    massSource prob A ρ j = 0 ∧
      convectiveCoupling prob j = 0 ∧
      relaxationShift prob A V ρ j = 0 ∧
      momentumSource prob A P ρ v j = 0 := by
  rw [massSource_apply, convectiveCoupling_apply, relaxationShift_apply, momentumSource_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun j' hj' ↦ ?_
    rcases hprob j' hj' with ⟨h1, h2⟩; simp [h1, h2]
  · refine Finset.sum_eq_zero fun j' hj' ↦ ?_
    rcases hprob j' hj' with ⟨h1, h2⟩; simp [h1, h2]
  · refine Finset.sum_eq_zero fun j' hj' ↦ ?_
    rcases hprob j' hj' with ⟨h1, h2⟩; simp [h1, h2]
  · refine Finset.sum_eq_zero fun j' hj' ↦ ?_
    rcases hprob j' hj' with ⟨h1, h2⟩; simp [h1, h2]

/-- Exact total mass conservation across lanes (`arxiv.tex:335`): for any shared transition-rate
matrix $\pi^{h \to k}$, the sum of the mass-exchange source terms across all $J$ lanes vanishes
identically: $\sum_{j=1}^J S_j = 0$. -/
theorem sum_massSource_eq_zero {J : ℕ} (prob : Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (ρ : Fin J → ℝ) :
    ∑ j : Fin J, massSource prob A ρ j = 0 := by
  have hsum_ite : ∀ (f : Fin J → Fin J → ℝ) (j : Fin J),
      ∑ j' ∈ interactingLanes j, f j j' =
        ∑ j' : Fin J, if j' ∈ interactingLanes j then f j j' else 0 := by
    intro f j
    rw [← Finset.sum_filter]
    congr 1
    ext j'
    simp
  have hexpand :
      ∑ j : Fin J, massSource prob A ρ j =
        (∑ j : Fin J, ∑ j' : Fin J,
            if j' ∈ interactingLanes j then prob j' j * A (ρ j') (ρ j) * ρ j else 0) -
          ∑ j : Fin J, ∑ j' : Fin J,
            if j' ∈ interactingLanes j then prob j j' * A (ρ j) (ρ j') * ρ j' else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [massSource_apply, Finset.sum_sub_distrib,
      hsum_ite (fun a b ↦ prob b a * A (ρ b) (ρ a) * ρ a) j,
      hsum_ite (fun a b ↦ prob a b * A (ρ a) (ρ b) * ρ b) j]
  rw [hexpand, sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mem_interactingLanes_comm]

/-- Crucial upper bound `convectiveCoupling (laneEventProb ...) j ≤ maxLaneEventProb ... j`:
under `laneEventProb`, at most one of the four adjacent events in lane $j$ is active. -/
theorem convectiveCoupling_laneEventProb_le_max {J : ℕ} {g : ℝ → ℝ} {η μ : ℝ}
    {ρ v : Fin J → ℝ} (hg0 : ∀ k, ρ k < μ → 0 ≤ g (ρ k)) (j : Fin J) :
    convectiveCoupling (laneEventProb g η μ ρ v j) j ≤ maxLaneEventProb g η μ ρ v j := by
  have hraw0 : ∀ a b, 0 ≤ rawLaneChangeProb g η μ ρ v a b := rawLaneChangeProb_nonneg hg0
  have hOL0 : 0 ≤ rawOutLeft g η μ ρ v j := by
    rw [rawOutLeft_apply]; split_ifs <;> [exact hraw0 _ _; exact le_rfl]
  have hOR0 : 0 ≤ rawOutRight g η μ ρ v j := by
    rw [rawOutRight_apply]; split_ifs <;> [exact hraw0 _ _; exact le_rfl]
  have hIR0 : 0 ≤ rawInRight g η μ ρ v j := by
    rw [rawInRight_apply]; split_ifs <;> [exact hraw0 _ _; exact le_rfl]
  have hIL0 : 0 ≤ rawInLeft g η μ ρ v j := by
    rw [rawInLeft_apply]; split_ifs <;> [exact hraw0 _ _; exact le_rfl]
  let pOL := rawOutLeft g η μ ρ v j
  let pOR := rawOutRight g η μ ρ v j
  let pIR := rawInRight g η μ ρ v j
  let pIL := rawInLeft g η μ ρ v j
  let pMax := maxLaneEventProb g η μ ρ v j
  let bOL : ℝ := if pOL = pMax then pOL else 0
  let bOR : ℝ := if pOR = pMax ∧ pOL < pMax then pOR else 0
  let bIR : ℝ := if pIR = pMax ∧ pOL < pMax ∧ pOR < pMax then pIR else 0
  let bIL : ℝ := if pIL = pMax ∧ pOL < pMax ∧ pOR < pMax ∧ pIR < pMax then pIL else 0
  have hMax_eq : pMax = max (max pOL pOR) (max pIR pIL) := maxLaneEventProb_apply g η μ ρ v j
  have hfour_le : bOL + bOR + bIR + bIL ≤ pMax := by
    dsimp only [bOL, bOR, bIR, bIL]
    by_cases h1 : pOL = pMax
    · simp [h1]
    · have hlt1 : pOL < pMax := lt_of_le_of_ne
        (hMax_eq ▸ le_trans (le_max_left _ _) (le_max_left _ _)) h1
      by_cases h2 : pOR = pMax
      · simp [h1, hlt1, h2]
      · have hlt2 : pOR < pMax := lt_of_le_of_ne
          (hMax_eq ▸ le_trans (le_max_right _ _) (le_max_left _ _)) h2
        by_cases h3 : pIR = pMax
        · simp [h1, hlt1, h2, hlt2, h3]
        · have hlt3 : pIR < pMax := lt_of_le_of_ne
            (hMax_eq ▸ le_trans (le_max_left _ _) (le_max_right _ _)) h3
          by_cases h4 : pIL = pMax
          · simp [h1, hlt1, h2, hlt2, h3, hlt3, h4]
          · have hlt4 : pIL < pMax := lt_of_le_of_ne
              (hMax_eq ▸ le_trans (le_max_right _ _) (le_max_right _ _)) h4
            exfalso
            exact lt_irrefl _ (hMax_eq ▸ max_lt (max_lt hlt1 hlt2) (max_lt hlt3 hlt4))
  let sR := Finset.univ.filter fun k : Fin J ↦ (k : ℕ) + 1 = (j : ℕ)
  let sL := Finset.univ.filter fun k : Fin J ↦ (j : ℕ) + 1 = (k : ℕ)
  have hdisj : Disjoint sR sL := by
    rw [Finset.disjoint_left]
    intro k hkR hkL
    simp only [sR, sL, Finset.mem_filter, Finset.mem_univ, true_and] at hkR hkL
    omega
  have hunion : interactingLanes j = sR ∪ sL := by
    ext k
    simp [sR, sL]
  have hsum_le : convectiveCoupling (laneEventProb g η μ ρ v j) j ≤ bOL + bOR + bIR + bIL := by
    rw [convectiveCoupling_apply, hunion, Finset.sum_union hdisj]
    calc (∑ j' ∈ sR, (laneEventProb g η μ ρ v j j' j + laneEventProb g η μ ρ v j j j')) +
          (∑ j' ∈ sL, (laneEventProb g η μ ρ v j j' j + laneEventProb g η μ ρ v j j j'))
      _ ≤ (bIR + bOR) + (bIL + bOL) := by
        refine add_le_add ?_ ?_
        · by_cases hj0 : 0 < (j : ℕ)
          · let kR : Fin J := ⟨(j : ℕ) - 1, by omega⟩
            have hfilt : sR = {kR} := by
              ext k; simp only [sR, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff, kR]; omega
            rw [hfilt, Finset.sum_singleton]
            have hkR_ne : kR ≠ j := by
              intro heq; have := congr_arg Fin.val heq; dsimp [kR] at this; omega
            have hkR_lt : ¬ (j : ℕ) + 1 = (kR : ℕ) := by dsimp [kR]; omega
            have hkR_eq : (kR : ℕ) + 1 = (j : ℕ) := by dsimp [kR]; omega
            have he1 : laneEventProb g η μ ρ v j kR j = bIR := by
              rw [laneEventProb_apply]; dsimp only [bIR, pOL, pOR, pIR, pMax]
              simp [hkR_ne, hkR_eq]
            have he2 : laneEventProb g η μ ρ v j j kR = bOR := by
              rw [laneEventProb_apply]; dsimp only [bOR, pOL, pOR, pMax]
              simp [hkR_lt, hkR_eq]
            rw [he1, he2]
          · have hfilt : sR = ∅ := by
              ext k; simp only [sR, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]; omega
            rw [hfilt, Finset.sum_empty]
            have hbIR0 : 0 ≤ bIR := by dsimp [bIR]; split_ifs <;> [exact hIR0; exact le_rfl]
            have hbOR0 : 0 ≤ bOR := by dsimp [bOR]; split_ifs <;> [exact hOR0; exact le_rfl]
            exact add_nonneg hbIR0 hbOR0
        · by_cases hjJ : (j : ℕ) + 1 < J
          · let kL : Fin J := ⟨(j : ℕ) + 1, hjJ⟩
            have hfilt : sL = {kL} := by
              ext k; simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff, kL]; omega
            rw [hfilt, Finset.sum_singleton]
            have hkL_ne : kL ≠ j := by
              intro heq; have := congr_arg Fin.val heq; dsimp [kL] at this; omega
            have hkL_gt : ¬ (kL : ℕ) + 1 = (j : ℕ) := by dsimp [kL]; omega
            have hkL_eq : (j : ℕ) + 1 = (kL : ℕ) := rfl
            have he1 : laneEventProb g η μ ρ v j kL j = bIL := by
              rw [laneEventProb_apply]; dsimp only [bIL, pOL, pOR, pIR, pIL, pMax]
              simp [hkL_ne, hkL_gt, hkL_eq]
            have he2 : laneEventProb g η μ ρ v j j kL = bOL := by
              rw [laneEventProb_apply]; dsimp only [bOL, pOL, pMax]
              simp [hkL_eq]
            rw [he1, he2]
          · have hfilt : sL = ∅ := by
              ext k; simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]; omega
            rw [hfilt, Finset.sum_empty]
            have hbIL0 : 0 ≤ bIL := by dsimp [bIL]; split_ifs <;> [exact hIL0; exact le_rfl]
            have hbOL0 : 0 ≤ bOL := by dsimp [bOL]; split_ifs <;> [exact hOL0; exact le_rfl]
            exact add_nonneg hbIL0 hbOL0
      _ = bOL + bOR + bIR + bIL := by ring
  exact le_trans hsum_le hfour_le

/-- Unit-interval bound $C_j \in [0, 1]$ for `convectiveCoupling` (`arxiv.tex:735`, used in the
proof of Proposition 1): whenever $0 \le g(\rho_k) \le 1$ on every safe target lane
$\rho_k < \mu$, we have $0 \le C_j \le 1$. -/
theorem convectiveCoupling_laneEventProb_mem_Icc {J : ℕ} {g : ℝ → ℝ} (η μ : ℝ)
    {ρ : Fin J → ℝ} (v : Fin J → ℝ) (hg0 : ∀ k, ρ k < μ → 0 ≤ g (ρ k))
    (hg1 : ∀ k, ρ k < μ → g (ρ k) ≤ 1) (j : Fin J) :
    convectiveCoupling (laneEventProb g η μ ρ v j) j ∈ Icc (0 : ℝ) 1 := by
  have hraw1 : ∀ a b, rawLaneChangeProb g η μ ρ v a b ≤ 1 := rawLaneChangeProb_le_one hg1
  constructor
  · rw [convectiveCoupling_apply]
    exact Finset.sum_nonneg fun j' _ ↦
      add_nonneg (laneEventProb_nonneg hg0 j j' j) (laneEventProb_nonneg hg0 j j j')
  · refine le_trans (convectiveCoupling_laneEventProb_le_max hg0 j) ?_
    rw [maxLaneEventProb_apply]
    have hOL1 : rawOutLeft g η μ ρ v j ≤ 1 := by
      rw [rawOutLeft_apply]; split_ifs <;> [exact hraw1 _ _; norm_num]
    have hOR1 : rawOutRight g η μ ρ v j ≤ 1 := by
      rw [rawOutRight_apply]; split_ifs <;> [exact hraw1 _ _; norm_num]
    have hIR1 : rawInRight g η μ ρ v j ≤ 1 := by
      rw [rawInRight_apply]; split_ifs <;> [exact hraw1 _ _; norm_num]
    have hIL1 : rawInLeft g η μ ρ v j ≤ 1 := by
      rw [rawInLeft_apply]; split_ifs <;> [exact hraw1 _ _; norm_num]
    exact max_le (max_le hOL1 hOR1) (max_le hIR1 hIL1)

/-- Strict upper bound $C_j < 1$ on `convectiveCoupling` whenever $0 \le g(\rho_k) < 1$ on every
safe target lane $\rho_k < \mu$ (for instance when all lane densities are positive under
$g(\rho) = 1 - 2\rho / \rho^{\max}$ and $\mu \le \rho^{\max} / 2$). -/
theorem convectiveCoupling_laneEventProb_lt_one {J : ℕ} {g : ℝ → ℝ} (η μ : ℝ)
    {ρ : Fin J → ℝ} (v : Fin J → ℝ) (hg0 : ∀ k, ρ k < μ → 0 ≤ g (ρ k))
    (hg1 : ∀ k, ρ k < μ → g (ρ k) < 1) (j : Fin J) :
    convectiveCoupling (laneEventProb g η μ ρ v j) j < 1 := by
  have hraw1 : ∀ a b, rawLaneChangeProb g η μ ρ v a b < 1 := rawLaneChangeProb_lt_one hg1
  refine lt_of_le_of_lt (convectiveCoupling_laneEventProb_le_max hg0 j) ?_
  rw [maxLaneEventProb_apply]
  have hOL1 : rawOutLeft g η μ ρ v j < 1 := by
    rw [rawOutLeft_apply]; split_ifs <;> [exact hraw1 _ _; norm_num]
  have hOR1 : rawOutRight g η μ ρ v j < 1 := by
    rw [rawOutRight_apply]; split_ifs <;> [exact hraw1 _ _; norm_num]
  have hIR1 : rawInRight g η μ ρ v j < 1 := by
    rw [rawInRight_apply]; split_ifs <;> [exact hraw1 _ _; norm_num]
  have hIL1 : rawInLeft g η μ ρ v j < 1 := by
    rw [rawInLeft_apply]; split_ifs <;> [exact hraw1 _ _; norm_num]
  exact max_lt (max_lt hOL1 hOR1) (max_lt hIR1 hIL1)

/-- `syncLaneChangeProb` simultaneously satisfies $C_j \in [0, 1]$ across all lanes $j$ and exact
total mass conservation $\sum_j S_j = 0$ for any number of lanes $J$, assuming
$0 \le g(\rho_k) \le 1$ on every safe target lane $\rho_k < \mu$. -/
theorem syncLaneChangeProb_mem_Icc_and_mass_conserved {J : ℕ} {g : ℝ → ℝ} (η μ : ℝ)
    {ρ : Fin J → ℝ} (v : Fin J → ℝ) (hg0 : ∀ k, ρ k < μ → 0 ≤ g (ρ k))
    (hg1 : ∀ k, ρ k < μ → g (ρ k) ≤ 1) (A : ℝ → ℝ → ℝ) :
    (∀ j : Fin J, convectiveCoupling (syncLaneChangeProb g η μ ρ v) j ∈ Icc (0 : ℝ) 1) ∧
      ∑ j : Fin J, massSource (syncLaneChangeProb g η μ ρ v) A ρ j = 0 := by
  refine ⟨fun j ↦ ?_, sum_massSource_eq_zero _ _ _⟩
  constructor
  · rw [convectiveCoupling_apply]
    exact Finset.sum_nonneg fun j' _ ↦ add_nonneg
      (le_min (laneEventProb_nonneg hg0 j' j' j) (laneEventProb_nonneg hg0 j j' j))
      (le_min (laneEventProb_nonneg hg0 j j j') (laneEventProb_nonneg hg0 j' j j'))
  · refine le_trans ?_ (convectiveCoupling_laneEventProb_mem_Icc η μ v hg0 hg1 j).2
    rw [convectiveCoupling_apply, convectiveCoupling_apply]
    exact Finset.sum_le_sum fun j' _ ↦
      add_le_add (min_le_right _ _) (min_le_left _ _)

/-- Full-domain unit-interval bound $C_j \in [0, 1]$ for `linearTransferFraction` under
$\mu \le \rho^{\max} / 2$ and arbitrary nonnegative densities (including congested lanes with
$\rho_k > \rho^{\max} / 2$). -/
theorem convectiveCoupling_laneEventProb_linearTransferFraction_mem_Icc {J : ℕ} {ρmax : ℝ}
    (η : ℝ) {μ : ℝ} {ρ : Fin J → ℝ} (v : Fin J → ℝ) (hρmax : 0 < ρmax) (hμ : μ ≤ ρmax / 2)
    (hρ0 : ∀ k, 0 ≤ ρ k) (j : Fin J) :
    convectiveCoupling (laneEventProb (linearTransferFraction ρmax) η μ ρ v j) j ∈
      Icc (0 : ℝ) 1 :=
  convectiveCoupling_laneEventProb_mem_Icc η μ v
    (fun _ hk ↦ linearTransferFraction_nonneg_of_lt hρmax hμ hk)
    (fun k _ ↦ linearTransferFraction_le_one hρmax (hρ0 k)) j

/-- Full-domain strict upper bound $C_j < 1$ for `linearTransferFraction` under
$\mu \le \rho^{\max} / 2$ and arbitrary positive densities (including congested lanes with
$\rho_k > \rho^{\max} / 2$). -/
theorem convectiveCoupling_laneEventProb_linearTransferFraction_lt_one {J : ℕ} {ρmax : ℝ}
    (η : ℝ) {μ : ℝ} {ρ : Fin J → ℝ} (v : Fin J → ℝ) (hρmax : 0 < ρmax) (hμ : μ ≤ ρmax / 2)
    (hρ0 : ∀ k, 0 < ρ k) (j : Fin J) :
    convectiveCoupling (laneEventProb (linearTransferFraction ρmax) η μ ρ v j) j < 1 :=
  convectiveCoupling_laneEventProb_lt_one η μ v
    (fun _ hk ↦ linearTransferFraction_nonneg_of_lt hρmax hμ hk)
    (fun k _ ↦ linearTransferFraction_lt_one hρmax (hρ0 k)) j

/-- Full-domain synchronized unit-interval bound $C_j \in [0, 1]$ and exact mass conservation
$\sum_j S_j = 0$ for `linearTransferFraction` under $\mu \le \rho^{\max} / 2$ and arbitrary
nonnegative densities (including congested lanes with $\rho_k > \rho^{\max} / 2$). -/
theorem syncLaneChangeProb_linearTransferFraction_mem_Icc_and_mass_conserved {J : ℕ} {ρmax : ℝ}
    (η : ℝ) {μ : ℝ} {ρ : Fin J → ℝ} (v : Fin J → ℝ) (hρmax : 0 < ρmax) (hμ : μ ≤ ρmax / 2)
    (hρ0 : ∀ k, 0 ≤ ρ k) (A : ℝ → ℝ → ℝ) :
    (∀ j : Fin J,
      convectiveCoupling (syncLaneChangeProb (linearTransferFraction ρmax) η μ ρ v) j ∈
        Icc (0 : ℝ) 1) ∧
      ∑ j : Fin J,
        massSource (syncLaneChangeProb (linearTransferFraction ρmax) η μ ρ v) A ρ j = 0 :=
  syncLaneChangeProb_mem_Icc_and_mass_conserved η μ v
    (fun _ hk ↦ linearTransferFraction_nonneg_of_lt hρmax hμ hk)
    (fun k _ ↦ linearTransferFraction_le_one hρmax (hρ0 k)) A

end Papers.arxiv_2509_06083
