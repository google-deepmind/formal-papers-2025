module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guowei Dai, Yingxin Sun, "Complete spectrum
   of the Robin eigenvalue problem on the ball", arXiv:2510.26331,
   https://arxiv.org/abs/2510.26331. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2510_26331.BallRobinDefs
import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ordering, Ratios, Asymptotics, and Errata for the Ball Robin Spectrum

This module formalizes the spectral ordering, exact negative-eigenvalue count, eigenvalue ratio
identities, parameter asymptotics, radial nodal properties, and Theorem 1.1 errata counterexamples
for the two-parameter eigenvalue array `ballRobinEigenvalue N α l m` ($\mu_{l, m}$) from Guowei
Dai and Yingxin Sun, *"Complete spectrum of the Robin eigenvalue problem on the ball"*
(`arXiv:2510.26331v3`, `Robin_spectral.tex`, Theorem 1.1(a)–(e), Section 1 ratios, and Section 3):

1. **Monotonicity and divergence (Theorem 1.1(a), (c))**:
   - Strict monotonicity in $m \ge 1$ and divergence $\mu_{l, m} \to +\infty$ as $m \to \infty$
     across all $\alpha \in \mathbb{R}$.
   - Strict monotonicity in $l \ge 0$ across all $\alpha \in \mathbb{R}$ and $m \ge 1$.
2. **Bessel recurrence identity and second-eigenvalue separation**:
   - $\widetilde{h}_{\nu+1}(j_{\nu, 1}) = 2\nu + 1$ for $\nu \ge 0$.
   - $k_{\nu+1, 1} < j_{\nu, 1} < k_{\nu, 2}$ for $-1 < \alpha < 2\nu + 1$ (in particular
     $\alpha \in (-1, 0]$).
3. **Global first and second eigenvalues across all five regimes (Theorem 1.1(d)–(e))**:
   - Universal strict minimality of $\mu_{0, 1}$ and second-smallest characterization of
     $\mu_{1, 1}$ for $\alpha > 0$, $\alpha = 0$, $\alpha \in (-1, 0)$, $\alpha = -1$, and
     $\alpha < -1$.
   - Exact negative-eigenvalue set and cardinality $L$ on $[-L, 1 - L)$ with unique zero
     eigenvalue at $\alpha = -L$.
   - Exact ratio formulas $\mu_{1, 1} / \mu_{0, 1}$ for $\alpha > 0$, $\alpha = -1$, and
     $\alpha \in (-1, 0)$, plus $\alpha \to \pm\infty$ asymptotics.
   - Strict positivity of `ballRobinMode N α 0 1 1` on $\overline{B}$ and exact $m - 1$ simple
     interior zeros of the radial profiles for $m \ge 2$.
4. **Errata counterexamples for Theorem 1.1**:
   - Non-positivity of $\mu_{0, 1}$ for $\alpha \le 0$ (`Robin_spectral.tex`, line 225).
   - Non-simplicity of $\mu_{0, 2}$ in dimension $N = 2$ at a boundary parameter $\alpha$ where
     $\mu_{0, 2} = \mu_{20, 1}$, witnessed by two linearly independent classical eigenfunctions
     (`Robin_spectral.tex`, line 237).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_26331

open Filter Set Real Topology

/-! ## Section 1: Monotonicity in $m$ and $l$, and Divergence in $m$ (Theorem 1.1(a), (c)) -/

/-- For any dimension $N \ge 2$, boundary parameter $\alpha \in \mathbb{R}$, and angular degree
$l \in \mathbb{N}$, the Robin eigenvalues $\mu_{l, m}$ are strictly increasing in $m \ge 1$
(`Robin_spectral.tex`, Theorem 1.1(c), lines 240, 615). -/
theorem ballRobinEigenvalue_strictMono_m {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (h : m₁ < m₂) :
    ballRobinEigenvalue N α l m₁ < ballRobinEigenvalue N α l m₂ := by
  have hν : 0 ≤ ballNu N := ballNu_nonneg hN
  have hm₂ : 2 ≤ m₂ := by omega
  by_cases hgt : -(l : ℝ) < α ∨ 2 ≤ m₁
  · rw [ballRobinEigenvalue_of_two_le N α l hm₂]
    have h1 : ballRobinEigenvalue N α l m₁ = (robinRootPos (ballNu N) l α m₁) ^ 2 := by
      rcases hgt with hα | hm1
      · exact ballRobinEigenvalue_of_gt N hα m₁
      · exact ballRobinEigenvalue_of_two_le N α l hm1
    rw [h1]
    have hnonneg : 0 ≤ robinRootPos (ballNu N) l α m₁ := by
      rcases eq_or_lt_of_le hm₁ with rfl | hm1'
      · exact robinRootPos_one_nonneg hν l α
      · exact le_of_lt (robinRootPos_pos_of_two_le hν l α hm1')
    have hlt := robinRootPos_strictMono_m hν l α hm₁ h
    nlinarith
  · push Not at hgt
    have hm1_eq : m₁ = 1 := by omega
    subst hm1_eq
    have hpos2 : 0 < ballRobinEigenvalue N α l m₂ :=
      ballRobinEigenvalue_pos_of_two_le hN α l hm₂
    rcases eq_or_lt_of_le hgt.1 with hα_eq | hα_lt
    · rw [ballRobinEigenvalue_one_of_eq N hα_eq]
      exact hpos2
    · exact lt_trans (ballRobinEigenvalue_one_neg_of_lt hN hα_lt) hpos2

/-- For any dimension $N \ge 2$, boundary parameter $\alpha \in \mathbb{R}$, and angular degree
$l \in \mathbb{N}$, $\mu_{l, m} \to +\infty$ as $m \to \infty$ (`Robin_spectral.tex`,
Theorem 1.1(c), lines 240, 619). -/
theorem tendsto_ballRobinEigenvalue_m_atTop {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ) :
    Tendsto (ballRobinEigenvalue N α l) atTop atTop := by
  have hsq : Tendsto (fun m : ℕ ↦ (robinRootPos (ballNu N) l α m) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_robinRootPos_atTop (ballNu_nonneg hN) l α)
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact (ballRobinEigenvalue_of_two_le N α l hm).symm

/-- When $\alpha < -(l + 1)$, the negative-spectrum eigenvalues satisfy
$\mu_{l, 1} < \mu_{l + 1, 1}$ (`Robin_spectral.tex`, Theorem 1.1(e), lines 651–653). -/
theorem ballRobinEigenvalue_strictMono_l_neg {N : ℕ} (hN : 2 ≤ N) {α : ℝ} {l : ℕ}
    (hα : α < -((l + 1 : ℕ) : ℝ)) :
    ballRobinEigenvalue N α l 1 < ballRobinEigenvalue N α (l + 1) 1 := by
  have hν : 0 ≤ ballNu N := ballNu_nonneg hN
  have hα_l : α < -(l : ℝ) := by push_cast at hα; linarith
  rw [ballRobinEigenvalue_one_of_lt N hα_l, ballRobinEigenvalue_one_of_lt N hα]
  have hk_lt := robinRootNeg_succ_lt_robinRootNeg hν l hα
  have hk_pos := robinRootNeg_pos hν (l + 1) hα
  nlinarith

/-- One-step strict monotonicity $\mu_{l, m} < \mu_{l + 1, m}$ in angular degree $l$ holds for
every dimension $N \ge 2$, every radial index $m \ge 1$, and every $\alpha \in \mathbb{R}$
(`Robin_spectral.tex`, Theorem 1.1(c), (e), lines 240, 621, 653). -/
theorem ballRobinEigenvalue_lt_succ_l {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    ballRobinEigenvalue N α l m < ballRobinEigenvalue N α (l + 1) m := by
  have hν : 0 ≤ ballNu N := ballNu_nonneg hN
  rcases le_or_gt (-(l : ℝ)) α with hα | hα
  · have hα_succ : -((l + 1 : ℕ) : ℝ) < α := by push_cast; linarith
    rw [ballRobinEigenvalue_of_gt N hα_succ m]
    rcases eq_or_lt_of_le hα with rfl | hα_gt
    · rcases eq_or_lt_of_le hm with rfl | hm2
      · rw [ballRobinEigenvalue_one_of_eq N rfl]
        exact sq_pos_of_pos (robinRootPos_one_pos hν (l + 1) hα_succ)
      · rw [ballRobinEigenvalue_of_two_le N _ l hm2]
        have hlt := robinRootPos_lt_robinRootPos_succ hν l le_rfl hm
        have hpos := robinRootPos_pos_of_two_le hν l (-(l : ℝ)) hm2
        nlinarith
    · rw [ballRobinEigenvalue_of_gt N hα_gt m]
      have hlt := robinRootPos_lt_robinRootPos_succ hν l (le_of_lt hα_gt) hm
      have hnonneg : 0 ≤ robinRootPos (ballNu N) l α m := by
        rcases eq_or_lt_of_le hm with rfl | hm2
        · exact robinRootPos_one_nonneg hν l α
        · exact le_of_lt (robinRootPos_pos_of_two_le hν l α hm2)
      nlinarith
  · rcases eq_or_lt_of_le hm with rfl | hm2
    · rcases lt_or_ge α (-((l + 1 : ℕ) : ℝ)) with hα_succ | hα_succ
      · exact ballRobinEigenvalue_strictMono_l_neg hN hα_succ
      · exact lt_of_lt_of_le (ballRobinEigenvalue_one_neg_of_lt hN hα)
          (ballRobinEigenvalue_nonneg_of_le hN hα_succ le_rfl)
    · rw [ballRobinEigenvalue_of_two_le N α l hm2,
        ballRobinEigenvalue_of_two_le N α (l + 1) hm2]
      have h1 := (robinRootPos_lt_besselJOrderZero_add_one hν l hα hm2).2
      have h2 := besselJOrderZero_sub_one_lt_robinRootPos hν (l + 1) α hm2
      have hshift : ballNu N + ((l + 1 : ℕ) : ℝ) = ballNu N + (l : ℝ) + 1 := by
        push_cast; ring
      rw [hshift] at h2
      have hlt : robinRootPos (ballNu N) l α m < robinRootPos (ballNu N) (l + 1) α m :=
        lt_trans h1 h2
      have hpos := robinRootPos_pos_of_two_le hν l α hm2
      nlinarith

/-- Strict monotonicity of $\mu_{l, m}$ with respect to $l \in \mathbb{N}$ for every dimension
$N \ge 2$, every radial index $m \ge 1$, and every $\alpha \in \mathbb{R}$ (`Robin_spectral.tex`,
Theorem 1.1(c), lines 240, 621). -/
theorem ballRobinEigenvalue_strictMono_l {N : ℕ} (hN : 2 ≤ N) (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (fun l : ℕ ↦ ballRobinEigenvalue N α l m) :=
  strictMono_nat_of_lt_succ fun l ↦ ballRobinEigenvalue_lt_succ_l hN α l hm

/-! ## Section 2: Bessel Recurrence Identity and Separation for $\alpha \in (-1, 0)$ -/

/-- Exact value $\widetilde{h}_{\nu + 1}(j_{\nu, 1}) = 2\nu + 1$ for every $\nu \ge 0$, derived
from the Bessel three-term recurrence at the first positive zero $j_{\nu, 1}$ of $J_\nu$. -/
theorem tildeH_one_besselJOrderZero_one {ν : ℝ} (hν : 0 ≤ ν) :
    tildeH ν 1 (besselJOrderZero ν 1) = 2 * ν + 1 := by
  have hν' : -1 < ν := by linarith
  have hν1 : -1 < ν + 1 := by linarith
  set k := besselJOrderZero ν 1
  have hk_pos : 0 < k := Real.besselJOrderZero_pos hν' le_rfl
  have hJ0 : besselJ ν k = 0 := Real.besselJ_besselJOrderZero hν' le_rfl
  have hk_lt : k < besselJOrderZero (ν + 1) 1 :=
    (Real.besselJOrderZero_lt_add_one_lt_succ hν' le_rfl).1
  have hJ1_ne : besselJ (ν + 1) k ≠ 0 :=
    ne_of_gt (Real.besselJ_pos_of_pos_of_lt_first_zero hν1 hk_pos hk_lt)
  have hrec := Real.two_mul_self_mul_besselJ (ν + 1) k
  rw [show ν + 1 - 1 = ν by ring, hJ0, mul_zero, zero_add] at hrec
  rw [tildeH_of_ne_zero ν 1 (ne_of_gt hk_pos), Nat.cast_one, ← hrec,
    mul_div_cancel_right₀ _ hJ1_ne]
  ring

/-- Key separation inequality $k_{\nu + 1, 1} < j_{\nu, 1} < k_{\nu, 2}$ for $\nu \ge 0$ and
$-1 < \alpha < 2\nu + 1$ (covering $\alpha \in (-1, 0]$ in Theorem 1.1(e)). -/
theorem robinRootPos_one_one_lt_besselJOrderZero_lt_robinRootPos_zero_two {ν : ℝ} (hν : 0 ≤ ν)
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 2 * ν + 1) :
    robinRootPos ν 1 α 1 < besselJOrderZero ν 1 ∧
      besselJOrderZero ν 1 < robinRootPos ν 0 α 2 := by
  have hν' : -1 < ν := by linarith
  have hα1 : -((1 : ℕ) : ℝ) < α := by simpa using hα_gt
  have hr := robinRootPos_one_mem_Ioo_and_tildeH_eq hν 1 hα1
  set z := besselJOrderZero ν 1
  have hz_pos : 0 < z := Real.besselJOrderZero_pos hν' le_rfl
  have hz_lt : z < besselJOrderZero (ν + (1 : ℕ)) 1 := by
    rw [Nat.cast_one]
    exact (Real.besselJOrderZero_lt_add_one_lt_succ hν' le_rfl).1
  have hr_mem : robinRootPos ν 1 α 1 ∈ Ico 0 (besselJOrderZero (ν + (1 : ℕ)) 1) :=
    ⟨le_of_lt hr.1.1, hr.1.2⟩
  have hz_mem : z ∈ Ico 0 (besselJOrderZero (ν + (1 : ℕ)) 1) :=
    ⟨le_of_lt hz_pos, hz_lt⟩
  have htilde_lt : tildeH ν 1 (robinRootPos ν 1 α 1) < tildeH ν 1 z := by
    rw [hr.2, tildeH_one_besselJOrderZero_one hν]
    exact hα_lt
  have h1 : robinRootPos ν 1 α 1 < z :=
    ((strictMonoOn_tildeH_Ico_first_zero hν 1).lt_iff_lt hr_mem hz_mem).mp htilde_lt
  have h2 : z < robinRootPos ν 0 α 2 := by
    simpa [z] using besselJOrderZero_sub_one_lt_robinRootPos hν 0 α (m := 2) le_rfl
  exact ⟨h1, h2⟩

/-- Separation inequality $k_{\nu + 1, 1} < j_{\nu, 1} < k_{\nu, 2}$ for $\nu \ge 0$ and
$-1 < \alpha < 0$, establishing that $\mu_{1, 1} = k_{\nu + 1, 1}^2$ is the second Robin
eigenvalue on $(-1, 0)$ (`Robin_spectral.tex`, Theorem 1.1(e), lines 250, 645). -/
theorem robinRootPos_one_one_lt_besselJOrderZero_lt_robinRootPos_zero_two_of_neg_one_lt_lt_zero
    {ν : ℝ} (hν : 0 ≤ ν) {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 0) :
    robinRootPos ν 1 α 1 < besselJOrderZero ν 1 ∧
      besselJOrderZero ν 1 < robinRootPos ν 0 α 2 :=
  robinRootPos_one_one_lt_besselJOrderZero_lt_robinRootPos_zero_two hν hα_gt (by linarith)

/-! ## Section 3: First and Second Eigenvalues, Negative Count, Ratios, and Asymptotics -/

/-- **Universal first eigenvalue**: for every dimension $N \ge 2$ and every boundary parameter
$\alpha \in \mathbb{R}$, $\mu_{0, 1}$ is strictly smaller than every other entry $\mu_{l, m}$
with $m \ge 1$ and $(l, m) \neq (0, 1)$ (`Robin_spectral.tex`, Theorem 1.1(b), (d), (e)). -/
theorem ballRobinEigenvalue_zero_one_lt {N : ℕ} (hN : 2 ≤ N) (α : ℝ) {l m : ℕ}
    (hm : 1 ≤ m) (hne : (l, m) ≠ (0, 1)) :
    ballRobinEigenvalue N α 0 1 < ballRobinEigenvalue N α l m := by
  by_cases hl : l = 0
  · subst hl
    have hm2 : 1 < m := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact False.elim (hne rfl)
      · exact hlt
    exact ballRobinEigenvalue_strictMono_m hN α 0 le_rfl hm2
  · have hl_pos : 0 < l := Nat.pos_of_ne_zero hl
    have h1 : ballRobinEigenvalue N α 0 1 < ballRobinEigenvalue N α l 1 :=
      ballRobinEigenvalue_strictMono_l hN α le_rfl hl_pos
    rcases eq_or_lt_of_le hm with rfl | hm2
    · exact h1
    · exact lt_trans h1 (ballRobinEigenvalue_strictMono_m hN α l le_rfl hm2)

/-- Strict inequality $\mu_{1, 1} < \mu_{0, 2}$ holds across all boundary parameters
$\alpha \in \mathbb{R}$ and dimensions $N \ge 2$. -/
theorem ballRobinEigenvalue_one_one_lt_zero_two {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    ballRobinEigenvalue N α 1 1 < ballRobinEigenvalue N α 0 2 := by
  have hν : 0 ≤ ballNu N := ballNu_nonneg hN
  rw [ballRobinEigenvalue_of_two_le N α 0 le_rfl]
  by_cases hpos : 0 < α
  · have hα1 : -((1 : ℕ) : ℝ) < α := by push_cast; linarith
    rw [ballRobinEigenvalue_of_gt N hα1 1]
    have hsep := robinRootPos_one_lt_besselJOrderZero_lt_robinRootPos_two hν hpos
    have hlt := lt_trans hsep.1 hsep.2
    have h0 := robinRootPos_one_pos hν 1 hα1
    nlinarith
  · push Not at hpos
    rcases lt_trichotomy α (-1 : ℝ) with hlt1 | rfl | hgt1
    · have hneg : ballRobinEigenvalue N α 1 1 < 0 :=
        ballRobinEigenvalue_one_neg_of_lt hN (by simpa using hlt1)
      have hpos2 : 0 < (robinRootPos (ballNu N) 0 α 2) ^ 2 :=
        sq_pos_of_pos (robinRootPos_pos_of_two_le hν 0 α le_rfl)
      linarith
    · rw [ballRobinEigenvalue_one_of_eq N (l := 1) (by norm_num)]
      exact sq_pos_of_pos (robinRootPos_pos_of_two_le hν 0 (-1) le_rfl)
    · have hα1 : -((1 : ℕ) : ℝ) < α := by simpa using hgt1
      rw [ballRobinEigenvalue_of_gt N hα1 1]
      have hsep :=
        robinRootPos_one_one_lt_besselJOrderZero_lt_robinRootPos_zero_two hν hgt1 (by linarith)
      have hlt := lt_trans hsep.1 hsep.2
      have h0 := robinRootPos_one_pos hν 1 hα1
      nlinarith

/-- **Universal second eigenvalue**: for every dimension $N \ge 2$ and every boundary parameter
$\alpha \in \mathbb{R}$, $\mu_{1, 1}$ is strictly smaller than every entry $\mu_{l, m}$ with
$m \ge 1$ and $(l, m) \notin \{(0, 1), (1, 1)\}$ (`Robin_spectral.tex`, Theorem 1.1(d)–(e),
lines 246, 250, 640, 645–654). -/
theorem ballRobinEigenvalue_one_one_lt {N : ℕ} (hN : 2 ≤ N) (α : ℝ) {l m : ℕ}
    (hm : 1 ≤ m) (hne0 : (l, m) ≠ (0, 1)) (hne1 : (l, m) ≠ (1, 1)) :
    ballRobinEigenvalue N α 1 1 < ballRobinEigenvalue N α l m := by
  match l with
  | 0 =>
    have hm2 : 2 ≤ m := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact False.elim (hne0 rfl)
      · omega
    have h02 := ballRobinEigenvalue_one_one_lt_zero_two hN α
    rcases eq_or_lt_of_le hm2 with rfl | hgt
    · exact h02
    · exact lt_trans h02 (ballRobinEigenvalue_strictMono_m hN α 0 (by omega) hgt)
  | 1 =>
    have hm2 : 1 < m := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact False.elim (hne1 rfl)
      · exact hlt
    exact ballRobinEigenvalue_strictMono_m hN α 1 le_rfl hm2
  | l' + 2 =>
    have h1 : ballRobinEigenvalue N α 1 1 < ballRobinEigenvalue N α (l' + 2) 1 :=
      ballRobinEigenvalue_strictMono_l hN α le_rfl (by omega)
    rcases eq_or_lt_of_le hm with rfl | hm2
    · exact h1
    · exact lt_trans h1 (ballRobinEigenvalue_strictMono_m hN α (l' + 2) le_rfl hm2)

/-- Regime 1 ($\alpha > 0$, Theorem 1.1(d)): exact values and strict ordering of the first two
eigenvalues $\mu_{0, 1} = k_{\nu, 1}^2 > 0$ and $\mu_{1, 1} = k_{\nu + 1, 1}^2$
(`Robin_spectral.tex`, lines 246, 636–640). -/
theorem ballRobinEigenvalue_first_two_of_pos {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α) :
    ballRobinEigenvalue N α 0 1 = (robinRootPos (ballNu N) 0 α 1) ^ 2 ∧
      ballRobinEigenvalue N α 1 1 = (robinRootPos (ballNu N) 1 α 1) ^ 2 ∧
      0 < ballRobinEigenvalue N α 0 1 ∧
      ballRobinEigenvalue N α 0 1 < ballRobinEigenvalue N α 1 1 ∧
      ∀ l m, 1 ≤ m → (l, m) ≠ (0, 1) → (l, m) ≠ (1, 1) →
        ballRobinEigenvalue N α 1 1 < ballRobinEigenvalue N α l m := by
  have hα0 : -((0 : ℕ) : ℝ) < α := by simpa using hα
  have hα1 : -((1 : ℕ) : ℝ) < α := by push_cast; linarith
  refine ⟨ballRobinEigenvalue_of_gt N hα0 1, ballRobinEigenvalue_of_gt N hα1 1,
    ballRobinEigenvalue_pos_of_gt hN hα0 le_rfl,
    ballRobinEigenvalue_lt_succ_l hN α 0 le_rfl,
    fun l m hm h0 h1 ↦ ballRobinEigenvalue_one_one_lt hN α hm h0 h1⟩

/-- Regime 2 ($\alpha = 0$, Neumann case): exact values and strict ordering of the first two
eigenvalues $\mu_{0, 1} = 0$ and $\mu_{1, 1} = k_{\nu + 1, 1}^2 > 0$. -/
theorem ballRobinEigenvalue_first_two_of_zero {N : ℕ} (hN : 2 ≤ N) :
    ballRobinEigenvalue N 0 0 1 = 0 ∧
      ballRobinEigenvalue N 0 1 1 = (robinRootPos (ballNu N) 1 0 1) ^ 2 ∧
      0 < ballRobinEigenvalue N 0 1 1 ∧
      ∀ l m, 1 ≤ m → (l, m) ≠ (0, 1) → (l, m) ≠ (1, 1) →
        ballRobinEigenvalue N 0 1 1 < ballRobinEigenvalue N 0 l m := by
  have hα1 : -((1 : ℕ) : ℝ) < (0 : ℝ) := by norm_num
  refine ⟨ballRobinEigenvalue_one_of_eq N (l := 0) (by norm_num),
    ballRobinEigenvalue_of_gt N hα1 1,
    ballRobinEigenvalue_pos_of_gt hN hα1 le_rfl,
    fun l m hm h0 h1 ↦ ballRobinEigenvalue_one_one_lt hN 0 hm h0 h1⟩

/-- Regime 3 ($-1 < \alpha < 0$, Theorem 1.1(e)): exact values and strict ordering of the first
two eigenvalues $\mu_{0, 1} = -\widehat{k}_{\nu, 1}^2 < 0$ and
$\mu_{1, 1} = k_{\nu + 1, 1}^2 > 0$ (`Robin_spectral.tex`, lines 250, 645). -/
theorem ballRobinEigenvalue_first_two_of_neg_one_lt_lt_zero {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 0) :
    ballRobinEigenvalue N α 0 1 = -(robinRootNeg (ballNu N) 0 α) ^ 2 ∧
      ballRobinEigenvalue N α 0 1 < 0 ∧
      ballRobinEigenvalue N α 1 1 = (robinRootPos (ballNu N) 1 α 1) ^ 2 ∧
      0 < ballRobinEigenvalue N α 1 1 ∧
      ∀ l m, 1 ≤ m → (l, m) ≠ (0, 1) → (l, m) ≠ (1, 1) →
        ballRobinEigenvalue N α 1 1 < ballRobinEigenvalue N α l m := by
  have hα0 : α < -((0 : ℕ) : ℝ) := by simpa using hα_lt
  have hα1 : -((1 : ℕ) : ℝ) < α := by simpa using hα_gt
  refine ⟨ballRobinEigenvalue_one_of_lt N hα0,
    ballRobinEigenvalue_one_neg_of_lt hN hα0,
    ballRobinEigenvalue_of_gt N hα1 1,
    ballRobinEigenvalue_pos_of_gt hN hα1 le_rfl,
    fun l m hm h0 h1 ↦ ballRobinEigenvalue_one_one_lt hN α hm h0 h1⟩

/-- Regime 4 ($\alpha = -1$, Theorem 1.1(e)): exact values and strict ordering of the first two
eigenvalues $\mu_{0, 1} = -\widehat{k}_{\nu, 1}^2 < 0$ and $\mu_{1, 1} = 0$
(`Robin_spectral.tex`, lines 250, 646). -/
theorem ballRobinEigenvalue_first_two_of_neg_one {N : ℕ} (hN : 2 ≤ N) :
    ballRobinEigenvalue N (-1) 0 1 = -(robinRootNeg (ballNu N) 0 (-1)) ^ 2 ∧
      ballRobinEigenvalue N (-1) 0 1 < 0 ∧
      ballRobinEigenvalue N (-1) 1 1 = 0 ∧
      ∀ l m, 1 ≤ m → (l, m) ≠ (0, 1) → (l, m) ≠ (1, 1) →
        ballRobinEigenvalue N (-1) 1 1 < ballRobinEigenvalue N (-1) l m := by
  have hα0 : (-1 : ℝ) < -((0 : ℕ) : ℝ) := by norm_num
  refine ⟨ballRobinEigenvalue_one_of_lt N hα0,
    ballRobinEigenvalue_one_neg_of_lt hN hα0,
    ballRobinEigenvalue_one_of_eq N (l := 1) (by norm_num),
    fun l m hm h0 h1 ↦ ballRobinEigenvalue_one_one_lt hN (-1) hm h0 h1⟩

/-- Regime 5 ($\alpha < -1$, Theorem 1.1(e)): exact values and strict ordering of the first two
eigenvalues $\mu_{0, 1} = -\widehat{k}_{\nu, 1}^2 < \mu_{1, 1} = -\widehat{k}_{\nu + 1, 1}^2 < 0$
(`Robin_spectral.tex`, line 654). -/
theorem ballRobinEigenvalue_first_two_of_lt_neg_one {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα : α < -1) :
    ballRobinEigenvalue N α 0 1 = -(robinRootNeg (ballNu N) 0 α) ^ 2 ∧
      ballRobinEigenvalue N α 1 1 = -(robinRootNeg (ballNu N) 1 α) ^ 2 ∧
      ballRobinEigenvalue N α 0 1 < ballRobinEigenvalue N α 1 1 ∧
      ballRobinEigenvalue N α 1 1 < 0 ∧
      ∀ l m, 1 ≤ m → (l, m) ≠ (0, 1) → (l, m) ≠ (1, 1) →
        ballRobinEigenvalue N α 1 1 < ballRobinEigenvalue N α l m := by
  have hα0 : α < -((0 : ℕ) : ℝ) := by norm_num; linarith
  have hα1 : α < -((1 : ℕ) : ℝ) := by simpa using hα
  refine ⟨ballRobinEigenvalue_one_of_lt N hα0,
    ballRobinEigenvalue_one_of_lt N hα1,
    ballRobinEigenvalue_strictMono_l_neg hN (l := 0) (by simpa using hα),
    ballRobinEigenvalue_one_neg_of_lt hN hα1,
    fun l m hm h0 h1 ↦ ballRobinEigenvalue_one_one_lt hN α hm h0 h1⟩

/-! ### Exact Negative Eigenvalue Set, Count, and Zero Eigenvalue (Theorem 1.1(e)) -/

/-- Exact sign characterization: $\mu_{l, m} < 0$ if and only if $m = 1$ and $\alpha < -l$. -/
theorem ballRobinEigenvalue_lt_zero_iff {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    ballRobinEigenvalue N α l m < 0 ↔ m = 1 ∧ α < -(l : ℝ) := by
  constructor
  · intro hneg
    have hnot : ¬ (-(l : ℝ) ≤ α) := fun hle ↦
      not_lt_of_ge (ballRobinEigenvalue_nonneg_of_le hN hle hm) hneg
    have hnot2 : ¬ (2 ≤ m) := fun hm2 ↦
      not_lt_of_ge (le_of_lt (ballRobinEigenvalue_pos_of_two_le hN α l hm2)) hneg
    exact ⟨by omega, lt_of_not_ge hnot⟩
  · rintro ⟨rfl, hα⟩
    exact ballRobinEigenvalue_one_neg_of_lt hN hα

/-- Exact zero characterization: $\mu_{l, m} = 0$ if and only if $m = 1$ and $\alpha = -l$. -/
theorem ballRobinEigenvalue_eq_zero_iff {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    ballRobinEigenvalue N α l m = 0 ↔ m = 1 ∧ α = -(l : ℝ) := by
  constructor
  · intro hz
    have hnot_gt : ¬ (-(l : ℝ) < α) := fun hgt ↦
      ne_of_gt (ballRobinEigenvalue_pos_of_gt hN hgt hm) hz
    have hnot2 : ¬ (2 ≤ m) := fun hm2 ↦
      ne_of_gt (ballRobinEigenvalue_pos_of_two_le hN α l hm2) hz
    have hm1 : m = 1 := by omega
    subst hm1
    have hnot_lt : ¬ (α < -(l : ℝ)) := fun hlt ↦
      ne_of_lt (ballRobinEigenvalue_one_neg_of_lt hN hlt) hz
    exact ⟨rfl, le_antisymm (not_lt.mp hnot_gt) (not_lt.mp hnot_lt)⟩
  · rintro ⟨rfl, hα⟩
    exact ballRobinEigenvalue_one_of_eq N hα

/-- Strict monotonicity of the negative eigenvalues $i \mapsto -\widehat{k}_{\nu + i, 1}^2$ on
$\{0, \dots, L - 1\}$ whenever $\alpha < 1 - L$ (`Robin_spectral.tex`, Theorem 1.1(e),
lines 248, 653). -/
theorem strictMonoOn_neg_sq_robinRootNeg {N L : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα : α < 1 - (L : ℝ)) :
    StrictMonoOn (fun i : ℕ ↦ -(robinRootNeg (ballNu N) i α) ^ 2) (Iio L) := by
  intro i (hi : i < L) j (hj : j < L) hij
  have hα_i : α < -(i : ℝ) := by
    have hle : (i : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show i + 1 ≤ L by omega)
    linarith
  have hα_j : α < -(j : ℝ) := by
    have hle : (j : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show j + 1 ≤ L by omega)
    linarith
  dsimp only
  rw [← ballRobinEigenvalue_one_of_lt N hα_i, ← ballRobinEigenvalue_one_of_lt N hα_j]
  exact ballRobinEigenvalue_strictMono_l hN α le_rfl hij

/-- Exact description of the set of negative Robin eigenvalues when $-L \le \alpha < 1 - L$
($L \ge 1$): it equals the image of `Finset.range L` under
$i \mapsto -\widehat{k}_{\nu + i, 1}^2$ (`Robin_spectral.tex`, Theorem 1.1(e), lines 248–250). -/
theorem setOf_ballRobinEigenvalue_neg_eq {N L : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα_ge : -(L : ℝ) ≤ α) (hα_lt : α < 1 - (L : ℝ)) :
    {μ : ℝ | (∃ l m, 1 ≤ m ∧ μ = ballRobinEigenvalue N α l m) ∧ μ < 0} =
      ↑((Finset.range L).image (fun i : ℕ ↦ -(robinRootNeg (ballNu N) i α) ^ 2)) := by
  ext μ
  simp only [mem_ofPred_eq, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨⟨l, m, hm, rfl⟩, hneg⟩
    obtain ⟨rfl, hαl⟩ := (ballRobinEigenvalue_lt_zero_iff hN α l hm).mp hneg
    have hl_lt : l < L := by
      have : (l : ℝ) < (L : ℝ) := by linarith
      exact_mod_cast this
    exact ⟨l, hl_lt, (ballRobinEigenvalue_one_of_lt N hαl).symm⟩
  · rintro ⟨i, hi, rfl⟩
    have hαi : α < -(i : ℝ) := by
      have hle : (i : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show i + 1 ≤ L by omega)
      linarith
    refine ⟨⟨i, 1, le_rfl, (ballRobinEigenvalue_one_of_lt N hαi).symm⟩, ?_⟩
    rw [← ballRobinEigenvalue_one_of_lt N hαi]
    exact ballRobinEigenvalue_one_neg_of_lt hN hαi

/-- Exact negative eigenvalue count (Theorem 1.1(e)): when $-L \le \alpha < 1 - L$, there are
precisely $L$ distinct negative eigenvalues in the array `ballRobinEigenvalue N α`
(`Robin_spectral.tex`, lines 248–250). -/
theorem natCard_ballRobinEigenvalue_neg {N L : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα_ge : -(L : ℝ) ≤ α) (hα_lt : α < 1 - (L : ℝ)) :
    Nat.card {μ : ℝ | (∃ l m, 1 ≤ m ∧ μ = ballRobinEigenvalue N α l m) ∧ μ < 0} = L := by
  have hinj : Set.InjOn (fun i : ℕ ↦ -(robinRootNeg (ballNu N) i α) ^ 2)
      (↑(Finset.range L) : Set ℕ) := by
    rw [Finset.coe_range]
    exact (strictMonoOn_neg_sq_robinRootNeg hN hα_lt).injOn
  rw [setOf_ballRobinEigenvalue_neg_eq hN hα_ge hα_lt, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Theorem 1.1(e) open interval case ($-L < \alpha < 1 - L$, $L \ge 1$): there are $L$ strictly
increasing negative eigenvalues $-\widehat{k}_{\nu + i, 1}^2$ ($0 \le i < L$), and $0$ is not an
eigenvalue (`Robin_spectral.tex`, line 248). -/
theorem ballRobinEigenvalue_neg_and_ne_zero_of_Ioo {N L : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα_gt : -(L : ℝ) < α) (hα_lt : α < 1 - (L : ℝ)) :
    Nat.card {μ : ℝ | (∃ l m, 1 ≤ m ∧ μ = ballRobinEigenvalue N α l m) ∧ μ < 0} = L ∧
      (∀ l m, 1 ≤ m → ballRobinEigenvalue N α l m ≠ 0) := by
  refine ⟨natCard_ballRobinEigenvalue_neg hN (le_of_lt hα_gt) hα_lt, ?_⟩
  intro l m hm hz
  obtain ⟨rfl, hαl⟩ := (ballRobinEigenvalue_eq_zero_iff hN α l hm).mp hz
  have hl_lt : (l : ℝ) < (L : ℝ) := by linarith
  have hL_lt : (L : ℝ) - 1 < (l : ℝ) := by linarith
  have hl_nat : l < L := by exact_mod_cast hl_lt
  have hle : (l : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show l + 1 ≤ L by omega)
  linarith

/-- Theorem 1.1(e) integer boundary case ($\alpha = -L$, $L \ge 1$): besides the $L$ strictly
increasing negative eigenvalues, $0$ is attained uniquely at $(l, m) = (L, 1)$
(`Robin_spectral.tex`, line 249). -/
theorem ballRobinEigenvalue_neg_and_zero_of_eq_neg_natCast {N L : ℕ} (hN : 2 ≤ N) :
    Nat.card {μ : ℝ | (∃ l m, 1 ≤ m ∧ μ = ballRobinEigenvalue N (-(L : ℝ)) l m) ∧ μ < 0} = L ∧
      ballRobinEigenvalue N (-(L : ℝ)) L 1 = 0 ∧
      (∀ l m, 1 ≤ m → (ballRobinEigenvalue N (-(L : ℝ)) l m = 0 ↔ l = L ∧ m = 1)) := by
  refine ⟨natCard_ballRobinEigenvalue_neg hN le_rfl (by linarith),
    ballRobinEigenvalue_one_of_eq N rfl, ?_⟩
  intro l m hm
  rw [ballRobinEigenvalue_eq_zero_iff hN (-(L : ℝ)) l hm]
  constructor
  · rintro ⟨rfl, h⟩
    have hl : (l : ℝ) = (L : ℝ) := by linarith
    exact ⟨by exact_mod_cast hl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-! ### Section 1 Ratio Formulas and Parameter Asymptotics -/

/-- Section 1 eigenvalue ratio for $\alpha > 0$:
$\mu_{1, 1} / \mu_{0, 1} = k_{\nu + 1, 1}^2 / k_{\nu, 1}^2$ (`Robin_spectral.tex`, line 257). -/
theorem ballRobinEigenvalue_ratio_of_pos {N : ℕ} {α : ℝ} (hα : 0 < α) :
    ballRobinEigenvalue N α 1 1 / ballRobinEigenvalue N α 0 1 =
      robinRootPos (ballNu N) 1 α 1 ^ 2 / robinRootPos (ballNu N) 0 α 1 ^ 2 := by
  have hα0 : -((0 : ℕ) : ℝ) < α := by simpa using hα
  have hα1 : -((1 : ℕ) : ℝ) < α := by push_cast; linarith
  rw [ballRobinEigenvalue_of_gt N hα1 1, ballRobinEigenvalue_of_gt N hα0 1]

/-- Section 1 eigenvalue ratio for $\alpha = -1$: $\mu_{1, 1} / \mu_{0, 1} = 0$
(`Robin_spectral.tex`, line 282). -/
theorem ballRobinEigenvalue_ratio_neg_one (N : ℕ) :
    ballRobinEigenvalue N (-1) 1 1 / ballRobinEigenvalue N (-1) 0 1 = 0 := by
  rw [ballRobinEigenvalue_one_of_eq N (l := 1) (by norm_num), zero_div]

/-- Section 1 eigenvalue ratio for $-1 < \alpha < 0$:
$\mu_{1, 1} / \mu_{0, 1} = -k_{\nu + 1, 1}^2 / \widehat{k}_{\nu, 1}^2$
(`Robin_spectral.tex`, line 285). -/
theorem ballRobinEigenvalue_ratio_of_neg_one_lt_lt_zero {N : ℕ} {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 0) :
    ballRobinEigenvalue N α 1 1 / ballRobinEigenvalue N α 0 1 =
      -(robinRootPos (ballNu N) 1 α 1 ^ 2 / robinRootNeg (ballNu N) 0 α ^ 2) := by
  have hα0 : α < -((0 : ℕ) : ℝ) := by simpa using hα_lt
  have hα1 : -((1 : ℕ) : ℝ) < α := by simpa using hα_gt
  rw [ballRobinEigenvalue_of_gt N hα1 1, ballRobinEigenvalue_one_of_lt N hα0, div_neg]

/-- Strict monotonicity of $\alpha \mapsto \mu_{l, m}(\alpha)$ on $\mathbb{R}$ for $m \ge 1$
and $N \ge 2$ (`Robin_spectral.tex`, Theorem 1.1(d) and post-proof remark, lines 246, 642, 659). -/
theorem ballRobinEigenvalue_strictMono_alpha {N : ℕ} (hN : 2 ≤ N) (l : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (fun α : ℝ ↦ ballRobinEigenvalue N α l m) := by
  have hν : 0 ≤ ballNu N := ballNu_nonneg hN
  intro α₁ α₂ hlt
  dsimp only
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rcases lt_trichotomy α₁ (-(l : ℝ)) with h1 | rfl | h1
    · rcases lt_trichotomy α₂ (-(l : ℝ)) with h2 | rfl | h2
      · rw [ballRobinEigenvalue_one_of_lt N h1, ballRobinEigenvalue_one_of_lt N h2]
        have hk_lt := robinRootNeg_strictAntiOn_alpha hν l h1 h2 hlt
        have hk_pos := robinRootNeg_pos hν l h2
        nlinarith
      · rw [ballRobinEigenvalue_one_of_eq N rfl]
        exact ballRobinEigenvalue_one_neg_of_lt hN h1
      · exact lt_trans (ballRobinEigenvalue_one_neg_of_lt hN h1)
          (ballRobinEigenvalue_pos_of_gt hN h2 le_rfl)
    · rw [ballRobinEigenvalue_one_of_eq N rfl]
      exact ballRobinEigenvalue_pos_of_gt hN hlt le_rfl
    · have h2 : -(l : ℝ) < α₂ := lt_trans h1 hlt
      rw [ballRobinEigenvalue_of_gt N h1 1, ballRobinEigenvalue_of_gt N h2 1]
      have hk_lt := robinRootPos_strictMonoOn_alpha hν l le_rfl (le_of_lt h1) (le_of_lt h2) hlt
      have hk_pos := robinRootPos_one_pos hν l h1
      nlinarith
  · rw [ballRobinEigenvalue_of_two_le N α₁ l hm2, ballRobinEigenvalue_of_two_le N α₂ l hm2]
    have hk_lt := robinRootPos_strictMono_alpha_of_two_le hν l hm2 hlt
    have hk_pos := robinRootPos_pos_of_two_le hν l α₁ hm2
    nlinarith

/-- Strict monotonicity of $\alpha \mapsto \mu_{l, 1}(\alpha)$ on $(-\infty, -l)$
(`Robin_spectral.tex`, line 659). -/
theorem ballRobinEigenvalue_one_strictMonoOn_alpha_Iio {N : ℕ} (hN : 2 ≤ N) (l : ℕ) :
    StrictMonoOn (fun α : ℝ ↦ ballRobinEigenvalue N α l 1) (Iio (-(l : ℝ))) :=
  (ballRobinEigenvalue_strictMono_alpha hN l le_rfl).strictMonoOn _

/-- Dirichlet limit $\lim_{\alpha \to +\infty} \mu_{l, m}(\alpha) = j_{\nu + l, m}^2$ for $m \ge 1$
and $N \ge 2$ (`Robin_spectral.tex`, Theorem 1.1(d), lines 246, 642). -/
theorem tendsto_ballRobinEigenvalue_alpha_atTop {N : ℕ} (hN : 2 ≤ N) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    Tendsto (fun α : ℝ ↦ ballRobinEigenvalue N α l m) atTop
      (𝓝 (besselJOrderZero (ballNu N + (l : ℝ)) m ^ 2)) := by
  have hsq : Tendsto (fun α : ℝ ↦ (robinRootPos (ballNu N) l α m) ^ 2) atTop
      (𝓝 (besselJOrderZero (ballNu N + (l : ℝ)) m ^ 2)) :=
    (tendsto_robinRootPos_alpha_atTop (ballNu_nonneg hN) l hm).pow 2
  refine hsq.congr' ?_
  filter_upwards [eventually_gt_atTop (-(l : ℝ))] with α hα
  exact (ballRobinEigenvalue_of_gt N hα m).symm

/-- Post-proof negative-parameter asymptotics (`Robin_spectral.tex`, line 659): for any fixed
$l \in \mathbb{N}$ and $N \ge 2$, $\mu_{l, 1}(\alpha) \to -\infty$ as $\alpha \to -\infty$. -/
theorem tendsto_ballRobinEigenvalue_one_alpha_atBot {N : ℕ} (hN : 2 ≤ N) (l : ℕ) :
    Tendsto (fun α : ℝ ↦ ballRobinEigenvalue N α l 1) atBot atBot := by
  have hsq : Tendsto (fun α : ℝ ↦ -(robinRootNeg (ballNu N) l α) ^ 2) atBot atBot :=
    tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_robinRootNeg_alpha_atBot (ballNu_nonneg hN) l))
  refine hsq.congr' ?_
  filter_upwards [eventually_lt_atBot (-(l : ℝ))] with α hα
  exact (ballRobinEigenvalue_one_of_lt N hα).symm

/-! ### Radial ($l = 0$) Positivity and Exact $(m - 1)$ Simple Zeros (Theorem 1.1(b)) -/

/-- Strict positivity of the ground-state radial eigenfunction `ballRobinMode N α 0 1 1` on the
entire closed unit ball $\overline{B} \subset \mathbb{R}^N$ for every $\alpha \in \mathbb{R}$
and $N \ge 2$ (`Robin_spectral.tex`, Theorem 1.1(b), lines 236, 608). -/
theorem ballRobinMode_zero_one_pos {N : ℕ} (hN : 2 ≤ N) (α : ℝ)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :
    0 < ballRobinMode N α 0 1 1 x := by
  have hν : 0 ≤ ballNu N := ballNu_nonneg hN
  rcases lt_trichotomy α 0 with hlt | rfl | hgt
  · have hα0 : α < -((0 : ℕ) : ℝ) := by simpa using hlt
    rw [ballRobinMode_one_of_lt N hα0 1]
    exact ballCartesianNegMode_zero_one_pos hN (robinRootNeg_pos hν 0 hα0)
  · rw [ballRobinMode_one_of_eq N (l := 0) (by norm_num) 1, ballCartesianZeroMode_apply, map_one]
    exact zero_lt_one
  · have hα0 : -((0 : ℕ) : ℝ) < α := by simpa using hgt
    rw [ballRobinMode_of_gt_or_two_le N (Or.inl hα0) 1]
    have hlt1 : robinRootPos (ballNu N) 0 α 1 < besselJOrderZero (ballNu N) 1 := by
      simpa using robinRootPos_one_lt_besselJOrderZero hν 0 hα0
    exact ballCartesianPosMode_zero_one_pos_of_lt_first_zero hN
      (robinRootPos_one_pos hν 0 hα0) hlt1 hx

/-- Away from the origin, the radial eigenfunction `ballRobinMode N α 0 m 1` ($m \ge 2$) agrees
with `ballRadialPosProfile N 0 (robinRootPos (ballNu N) 0 α m) ‖x‖`. -/
theorem ballRobinMode_zero_eq_ballRadialPosProfile {N : ℕ} (hN : 2 ≤ N) (α : ℝ) {m : ℕ}
    (hm : 2 ≤ m) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ballRobinMode N α 0 m 1 x =
      ballRadialPosProfile N 0 (robinRootPos (ballNu N) 0 α m) ‖x‖ := by
  rw [ballRobinMode_of_gt_or_two_le N (Or.inr hm) 1,
    ballCartesianPosMode_eq_radial_mul_sphereEval
      (robinRootPos_pos_of_two_le (ballNu_nonneg hN) 0 α hm)
      (MvPolynomial.isHomogeneous_one (Fin N) ℝ) hx,
    MvPolynomial.sphereEval_apply, map_one, mul_one]

/-- Exact interior nodal count for the $m$-th radial Robin eigenfunction ($m \ge 2$, all
$\alpha \in \mathbb{R}$, $N \ge 2$): `ballRadialPosProfile N 0 (robinRootPos (ballNu N) 0 α m)`
has precisely $m - 1$ zeros in $(0, 1)$ (`Robin_spectral.tex`, Theorem 1.1(b), lines 237–238,
611). -/
theorem natCard_ballRadialPosProfile_zero_robinRootPos_zeros {N : ℕ} (hN : 2 ≤ N) (α : ℝ)
    {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {r : ℝ | r ∈ Ioo (0 : ℝ) 1 ∧
        ballRadialPosProfile N 0 (robinRootPos (ballNu N) 0 α m) r = 0} = m - 1 := by
  have hmem := robinRootPos_mem_Ioo_of_two_le (ballNu_nonneg hN) 0 α hm
  simp only [Nat.cast_zero, add_zero] at hmem
  exact natCard_ballRadialPosProfile_zero_zeros hN (by omega) hmem.1 hmem.2

/-- Every interior zero of the $m$-th radial Robin profile ($m \ge 2$, all $\alpha \in \mathbb{R}$,
$N \ge 2$) is simple (`Robin_spectral.tex`, Theorem 1.1(b), lines 238, 611). -/
theorem deriv_ballRadialPosProfile_zero_robinRootPos_ne_zero {N : ℕ} (hN : 2 ≤ N) (α : ℝ)
    {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hz : ballRadialPosProfile N 0 (robinRootPos (ballNu N) 0 α m) r = 0) :
    deriv (ballRadialPosProfile N 0 (robinRootPos (ballNu N) 0 α m)) r ≠ 0 :=
  deriv_ballRadialPosProfile_zero_ne_zero_of_eq_zero hN
    (robinRootPos_pos_of_two_le (ballNu_nonneg hN) 0 α hm) hr.1 hz

/-! ## Section 4: Errata Counterexamples for Theorem 1.1 -/

/-- **Erratum 1 (`Robin_spectral.tex`, Theorem 1.1 preamble, line 225)**: contrary to the preamble
phrase *"a unique sequence of positive eigenvalues"*, for every dimension $N \ge 2$ and every
$\alpha \le 0$, the first Robin eigenvalue $\mu_{0, 1}$ is not positive ($\mu_{0, 1} = 0$ at
$\alpha = 0$, and $\mu_{0, 1} < 0$ for $\alpha < 0$). -/
theorem not_ballRobinEigenvalue_zero_one_pos_of_nonpos {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα : α ≤ 0) :
    ¬ (0 < ballRobinEigenvalue N α 0 1) := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · rw [ballRobinEigenvalue_one_of_eq N (l := 0) (by norm_num)]
    exact lt_irrefl 0
  · exact not_lt_of_gt (ballRobinEigenvalue_one_neg_of_lt hN (by simpa using hlt))

/-- Witnessing non-positive classical Robin eigenvalues on the unit ball for every $N \ge 2$ and
$\alpha \le 0$ (`Robin_spectral.tex`, Theorem 1.1 preamble, line 225). -/
theorem exists_nonpos_ballRobinEigenvalue_of_nonpos {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : α ≤ 0) :
    ∃ μ : ℝ, IsBallRobinEigenvalue N α μ ∧ ¬ (0 < μ) :=
  ⟨ballRobinEigenvalue N α 0 1,
    isBallRobinEigenvalue_ballRobinEigenvalue hN α 0 le_rfl,
    not_ballRobinEigenvalue_zero_one_pos_of_nonpos hN hα⟩

private lemma besselJOrderZero_zero_two_lt_twenty_one :
    besselJOrderZero 0 2 < besselJOrderZero 20 1 := by
  have hj01_lt : besselJOrderZero 0 1 < 5 / 2 := Real.besselJOrderZero_zero_one_lt_five_div_two
  obtain ⟨r, ⟨hr_ge, hr_le⟩, hJr⟩ :=
    Real.exists_besselJ_order_zero_mem_Icc (ν := 0) (a := 5 / 2) (by norm_num) (by norm_num)
  have hr_gt : besselJOrderZero 0 1 < r := lt_of_lt_of_le hj01_lt hr_ge
  have hj02_le_r : besselJOrderZero 0 2 ≤ r := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Real.besselJOrderZero_succ]
    exact csInf_le ⟨besselJOrderZero 0 1, fun x hx ↦ le_of_lt hx.1⟩ ⟨hr_gt, hJr⟩
  have hsqrt2 : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi : π < 4 := Real.pi_lt_four
  have hprod : √2 * π < (3 / 2 : ℝ) * 4 :=
    mul_lt_mul'' hsqrt2 hpi (Real.sqrt_nonneg 2) (le_of_lt Real.pi_pos)
  have hlt_sqrt21 : (17 / 2 : ℝ) < 2 * √((20 : ℝ) + 1) := by
    have hsq : ((17 / 2 : ℝ) / 2) ^ 2 < (20 : ℝ) + 1 := by norm_num
    have h1 : (17 / 2 : ℝ) / 2 < √((20 : ℝ) + 1) :=
      (Real.lt_sqrt (by norm_num)).mpr hsq
    linarith
  have h20 : 2 * √((20 : ℝ) + 1) < besselJOrderZero 20 1 :=
    Real.two_mul_sqrt_lt_besselJOrderZero_one (by norm_num)
  calc
    besselJOrderZero 0 2 ≤ r := hj02_le_r
    _ ≤ 5 / 2 + √2 * π := hr_le
    _ < 5 / 2 + (3 / 2 : ℝ) * 4 := by linarith
    _ = 17 / 2 := by norm_num
    _ < 2 * √((20 : ℝ) + 1) := hlt_sqrt21
    _ < besselJOrderZero 20 1 := h20

/-- **Erratum 2 (`Robin_spectral.tex`, Theorem 1.1(b), line 237)**: contrary to the unqualified
claim that $\mu_{0, m}$ is simple for every $m \ge 2$ (and every $\alpha$), in dimension $N = 2$
there exists a boundary parameter $\alpha \in \mathbb{R}$ such that the radial eigenvalue
$\mu_{0, 2}$ coincides with the non-radial angular-degree-$20$ eigenvalue $\mu_{20, 1}$, admitting
two linearly independent classical Robin eigenfunctions on the unit disk (one radial and one
non-radial). -/
theorem exists_alpha_ballRobinEigenvalue_zero_two_eq_nonradial :
    ∃ α : ℝ,
      ballRobinEigenvalue 2 α 0 2 = ballRobinEigenvalue 2 α 20 1 ∧
      ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
        IsBallRobinEigenpair 2 α (ballRobinEigenvalue 2 α 0 2) u₁ ∧
        IsBallRobinEigenpair 2 α (ballRobinEigenvalue 2 α 0 2) u₂ ∧
        (¬ ∃ c : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, u₂ x = c * u₁ x) ∧
        (∀ c₁ c₂ : ℝ,
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, c₁ * u₁ x + c₂ * u₂ x = 0) →
          c₁ = 0 ∧ c₂ = 0) := by
  have hnu2 : ballNu 2 = 0 := by rw [ballNu_def]; norm_num
  set z₁ := besselJOrderZero 0 1
  set z₂ := besselJOrderZero 0 2
  set w₁ := besselJOrderZero (0 + (20 : ℕ)) 1
  have hz₁_pos : 0 < z₁ := Real.besselJOrderZero_pos (by norm_num) le_rfl
  have hz₁₂ : z₁ < z₂ := Real.strictMono_besselJOrderZero (by norm_num) (by omega)
  have hz₂_lt_w₁ : z₂ < w₁ := by
    simpa [z₂, w₁] using besselJOrderZero_zero_two_lt_twenty_one
  let g : ℝ → ℝ := fun k ↦ tildeH 0 0 k - tildeH 0 20 k
  have hg_cont : ContinuousOn g (Ioo z₁ z₂) := by
    have h0 : ContinuousOn (tildeH 0 0) (Ioo z₁ z₂) := by
      simpa [z₁, z₂] using continuousOn_tildeH_Ioo_besselJOrderZero (ν := 0) le_rfl 0 (m := 2)
        (by omega)
    have h20 : ContinuousOn (tildeH 0 20) (Ioo z₁ z₂) :=
      (continuousOn_tildeH_Ico_first_zero (ν := 0) le_rfl 20).mono
        (fun k hk ↦ ⟨le_of_lt (lt_trans hz₁_pos hk.1), lt_trans hk.2 hz₂_lt_w₁⟩)
    exact h0.sub h20
  have h20_cont_z₁ : ContinuousAt (tildeH 0 20) z₁ := by
    have hmem : Ioo 0 w₁ ∈ 𝓝 z₁ := Ioo_mem_nhds hz₁_pos (lt_trans hz₁₂ hz₂_lt_w₁)
    exact (continuousOn_tildeH_Ico_first_zero (ν := 0) le_rfl 20).continuousAt
      (Filter.mem_of_superset hmem (fun x hx ↦ ⟨le_of_lt hx.1, hx.2⟩))
  have h20_cont_z₂ : ContinuousAt (tildeH 0 20) z₂ := by
    have hmem : Ioo 0 w₁ ∈ 𝓝 z₂ := Ioo_mem_nhds (lt_trans hz₁_pos hz₁₂) hz₂_lt_w₁
    exact (continuousOn_tildeH_Ico_first_zero (ν := 0) le_rfl 20).continuousAt
      (Filter.mem_of_superset hmem (fun x hx ↦ ⟨le_of_lt hx.1, hx.2⟩))
  have hg_bot : Tendsto g (𝓝[>] z₁) atBot := by
    have h0 : Tendsto (tildeH 0 0) (𝓝[>] z₁) atBot := by
      simpa [z₁] using tendsto_tildeH_nhdsGT_besselJOrderZero (ν := 0) le_rfl 0 (m := 1) le_rfl
    have h20 : Tendsto (fun k ↦ -tildeH 0 20 k) (𝓝[>] z₁) (𝓝 (-tildeH 0 20 z₁)) :=
      (h20_cont_z₁.tendsto.mono_left nhdsWithin_le_nhds).neg
    simpa [g, sub_eq_add_neg] using Tendsto.atBot_add h0 h20
  have hg_top : Tendsto g (𝓝[<] z₂) atTop := by
    have h0 : Tendsto (tildeH 0 0) (𝓝[<] z₂) atTop := by
      simpa [z₂] using tendsto_tildeH_nhdsLT_besselJOrderZero (ν := 0) le_rfl 0 (m := 2)
        (by omega)
    have h20 : Tendsto (fun k ↦ -tildeH 0 20 k) (𝓝[<] z₂) (𝓝 (-tildeH 0 20 z₂)) :=
      (h20_cont_z₂.tendsto.mono_left nhdsWithin_le_nhds).neg
    simpa [g, sub_eq_add_neg] using Tendsto.atTop_add h0 h20
  rcases (Filter.Eventually.and (Ioo_mem_nhdsGT hz₁₂)
    (hg_bot.eventually_le_atBot 0)).exists with ⟨x₁, hx₁_Ioo, hx₁_le⟩
  rcases (Filter.Eventually.and (Ioo_mem_nhdsLT hz₁₂)
    (hg_top.eventually_ge_atTop 0)).exists with ⟨x₂, hx₂_Ioo, hx₂_ge⟩
  have hsub : uIcc x₁ x₂ ⊆ Ioo z₁ z₂ := fun x hx ↦
    ⟨lt_of_lt_of_le (lt_min hx₁_Ioo.1 hx₂_Ioo.1) hx.1,
      lt_of_le_of_lt hx.2 (max_lt hx₁_Ioo.2 hx₂_Ioo.2)⟩
  obtain ⟨k, hk_uIcc, hgk⟩ :=
    intermediate_value_uIcc (hg_cont.mono hsub) (mem_uIcc_of_le hx₁_le hx₂_ge)
  have hk_Ioo : k ∈ Ioo z₁ z₂ := hsub hk_uIcc
  have hk_pos : 0 < k := lt_trans hz₁_pos hk_Ioo.1
  have hk_lt_w₁ : k < w₁ := lt_trans hk_Ioo.2 hz₂_lt_w₁
  have htilde_eq : tildeH 0 0 k = tildeH 0 20 k := sub_eq_zero.mp hgk
  set α := tildeH 0 0 k
  have hα20 : -((20 : ℕ) : ℝ) < α := by
    have hlt := strictMonoOn_tildeH_Ico_first_zero (ν := 0) le_rfl 20
      ⟨le_rfl, lt_trans hk_pos hk_lt_w₁⟩ ⟨le_of_lt hk_pos, hk_lt_w₁⟩ hk_pos
    rw [tildeH_zero] at hlt
    simpa [α, htilde_eq] using hlt
  have hk_eq02 : k = robinRootPos 0 0 α 2 :=
    eq_robinRootPos_of_tildeH_eq (ν := 0) le_rfl 0 α (m := 2) le_rfl
      (by simpa [z₁, z₂] using hk_Ioo) rfl
  have hk_eq20 : k = robinRootPos 0 20 α 1 :=
    eq_robinRootPos_one_of_tildeH_eq (ν := 0) le_rfl 20 hα20 ⟨hk_pos, hk_lt_w₁⟩ htilde_eq.symm
  have heig_eq : ballRobinEigenvalue 2 α 0 2 = ballRobinEigenvalue 2 α 20 1 := by
    rw [ballRobinEigenvalue_of_two_le 2 α 0 le_rfl, ballRobinEigenvalue_of_gt 2 hα20 1,
      hnu2, ← hk_eq02, ← hk_eq20]
  obtain ⟨P, hP, hP_ne⟩ := exists_nonzero_harmonicSubmodule (N := 2) le_rfl 20
  let u₁ := ballRobinMode 2 α 0 2 1
  let u₂ := ballRobinMode 2 α 20 1 P
  have hu₁ : IsBallRobinEigenpair 2 α (ballRobinEigenvalue 2 α 0 2) u₁ :=
    isBallRobinEigenpair_ballRobinMode le_rfl α 0 (by omega)
      (one_mem_harmonicSubmodule_zero 2) one_ne_zero
  have hu₂ : IsBallRobinEigenpair 2 α (ballRobinEigenvalue 2 α 0 2) u₂ := by
    rw [heig_eq]
    exact isBallRobinEigenpair_ballRobinMode le_rfl α 20 le_rfl hP hP_ne
  have hu₁_zero : u₁ 0 = 1 := by
    dsimp only [u₁]
    rw [ballRobinMode_of_gt_or_two_le 2 (Or.inr le_rfl) 1, ballCartesianPosMode_apply, hnu2]
    simp [Real.besselJOrderReduced_zero, Real.Gamma_one]
  have hu₂_zero : u₂ 0 = 0 := by
    have hP_eval0 : MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin 2)) P = 0 := by
      have heuler := fderiv_eval_mvPolynomial_self
        (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1 0
      rw [map_zero] at heuler
      push_cast at heuler
      linarith
    dsimp only [u₂]
    rw [ballRobinMode_of_gt_or_two_le 2 (Or.inl hα20) P, ballCartesianPosMode_apply, hP_eval0,
      mul_zero]
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_ball_self zero_lt_one
  have hlin : ∀ c₁ c₂ : ℝ,
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, c₁ * u₁ x + c₂ * u₂ x = 0) →
      c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hcomb
    have hc₁ : c₁ = 0 := by
      have h0 := hcomb 0 hzero_mem
      rw [hu₁_zero, hu₂_zero] at h0
      linarith
    refine ⟨hc₁, ?_⟩
    obtain ⟨_, ⟨x, hx_mem, hx_ne⟩, _, _⟩ := (isBallRobinEigenpair_iff ..).mp hu₂
    have hx := hcomb x hx_mem
    rw [hc₁, zero_mul, zero_add, mul_eq_zero] at hx
    exact hx.resolve_right hx_ne
  refine ⟨α, heig_eq, u₁, u₂, hu₁, hu₂, ?_, hlin⟩
  rintro ⟨c, hc⟩
  have hcomb : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      c * u₁ x + (-1) * u₂ x = 0 := by
    intro x hx
    linarith [hc x hx]
  have hcontra := (hlin c (-1) hcomb).2
  norm_num at hcontra

/-! ## Section 6: Divergence of $\mu_{l, 1}$ in $l$ and Finite Multiplicity -/

private lemma hasSum_besselJOrderReduced_four_mul (μ x : ℝ) :
    HasSum (fun n : ℕ ↦ (-x) ^ n / ((n.factorial : ℝ) * Gamma (μ + 1 + n)))
      (besselJOrderReduced μ (4 * x)) := by
  rw [besselJOrderReduced_def,
    show (μ : ℂ) + 1 = ((μ + 1 : ℝ) : ℂ) by push_cast; ring,
    show -((4 * x : ℝ) : ℂ) / 4 = ((-x : ℝ) : ℂ) by push_cast; ring]
  exact Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (μ + 1) (-x)

private lemma besselSeries_pair_eq {q x : ℝ} (_hq : 0 < q) (n : ℕ) :
    (-x) ^ n / ((n.factorial : ℝ) * Gamma (q + n)) +
        (-x) ^ (n + 1) / (((n + 1).factorial : ℝ) * Gamma (q + (n + 1 : ℕ))) =
      ((-x) ^ n / ((n.factorial : ℝ) * Gamma (q + n))) * (1 - x / (((n : ℝ) + 1) * (q + n))) := by
  have hpos : 0 < q + (n : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  have hG1 : Gamma (q + ((n + 1 : ℕ) : ℝ)) = (q + (n : ℝ)) * Gamma (q + (n : ℝ)) := by
    rw [show q + ((n + 1 : ℕ) : ℝ) = (q + (n : ℝ)) + 1 by push_cast; ring, Gamma_add_one hpos.ne']
  rw [pow_succ, Nat.factorial_succ, hG1]; push_cast
  field_simp [(Gamma_pos_of_pos hpos).ne', (by positivity : (n.factorial : ℝ) ≠ 0),
    (by positivity : ((n : ℝ) + 1) ≠ 0), hpos.ne']; ring

private lemma besselJOrderReduced_lower_bound {p x : ℝ} (hp : -1 < p) (hx : x ≤ (p + 1) / 2) :
    (2 * Gamma (p + 1))⁻¹ ≤ besselJOrderReduced p (4 * x) := by
  have hp1 : 0 < p + 1 := by linarith
  have hGp : 0 < Gamma (p + 1) := Gamma_pos_of_pos hp1
  have hsum := hasSum_besselJOrderReduced_four_mul p x
  let t : ℕ → ℝ := fun n ↦ (-x) ^ n / ((n.factorial : ℝ) * Gamma (p + 1 + n))
  have hse : Summable (fun j : ℕ ↦ t (2 * j)) :=
    hsum.summable.comp_injective fun _ _ h ↦ by omega
  have hso : Summable (fun j : ℕ ↦ t (2 * j + 1)) :=
    hsum.summable.comp_injective fun _ _ h ↦ by omega
  have hpair (j : ℕ) : 0 ≤ t (2 * j) + t (2 * j + 1) := by
    rw [show t (2 * j) + t (2 * j + 1) = _ from besselSeries_pair_eq hp1 (2 * j)]
    have heven : 0 ≤ t (2 * j) := by
      dsimp only [t]; rw [pow_mul, neg_sq]
      have hG := Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 * j)] :
        0 < p + 1 + ((2 * j : ℕ) : ℝ))
      positivity
    refine mul_nonneg heven (sub_nonneg.mpr ?_)
    have hj : (0 : ℝ) ≤ ((2 * j : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [div_le_one (by nlinarith)]; nlinarith
  rw [← hsum.tsum_eq, ← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
  have h0_val : t 0 + t 1 = (1 - x / (p + 1)) / Gamma (p + 1) := by
    dsimp only [t]; rw [besselSeries_pair_eq hp1 0]; simp; ring
  have hx_div : x / (p + 1) ≤ 1 / 2 := (div_le_iff₀ hp1).mpr (by linarith)
  have hbound : (2 * Gamma (p + 1))⁻¹ ≤ (1 - x / (p + 1)) / Gamma (p + 1) := by
    rw [inv_eq_one_div, show (1 : ℝ) / (2 * Gamma (p + 1)) = (1 / 2) / Gamma (p + 1) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hGp.le
  exact hbound.trans (h0_val ▸ (hse.add hso).le_tsum 0 fun j _ ↦ hpair j)

private lemma besselJOrderReduced_upper_bound {p x : ℝ} (hp : -1 < p)
    (hx0 : 0 ≤ x) (hx : x ≤ (p + 1) / 2) :
    besselJOrderReduced (p + 1) (4 * x) ≤ ((p + 1) * Gamma (p + 1))⁻¹ := by
  have hp1 : 0 < p + 1 := by linarith
  have hp2 : 0 < p + 1 + 1 := by linarith
  have hsum := hasSum_besselJOrderReduced_four_mul (p + 1) x
  let u : ℕ → ℝ := fun n ↦ (-x) ^ n / ((n.factorial : ℝ) * Gamma (p + 1 + 1 + n))
  have hsu1 : Summable (fun n ↦ u (n + 1)) := (summable_nat_add_iff 1).mpr hsum.summable
  have hse : Summable (fun j : ℕ ↦ u (2 * j + 1)) := hsu1.comp_injective fun _ _ h ↦ by omega
  have hso : Summable (fun j : ℕ ↦ u (2 * j + 2)) := hsu1.comp_injective fun _ _ h ↦ by omega
  have hpair (j : ℕ) : u (2 * j + 1) + u (2 * j + 2) ≤ 0 := by
    rw [show u (2 * j + 1) + u (2 * j + 2) = _ from besselSeries_pair_eq hp2 (2 * j + 1)]
    have hodd : u (2 * j + 1) ≤ 0 := by
      dsimp only [u]; rw [pow_succ, pow_mul, neg_sq]
      have hG := Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 * j + 1)] :
        0 < p + 1 + 1 + ((2 * j + 1 : ℕ) : ℝ))
      exact div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [pow_nonneg (sq_nonneg x) j]) (by positivity)
    refine mul_nonpos_of_nonpos_of_nonneg hodd (sub_nonneg.mpr ?_)
    have hj : (0 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [div_le_one (by nlinarith)]; nlinarith
  have htsum_nonpos : ∑' j, (u (2 * j + 1) + u (2 * j + 2)) ≤ 0 := tsum_nonpos hpair
  rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add, ← tsum_even_add_odd hse hso,
    ← hse.tsum_add hso]
  have hu0 : u 0 = ((p + 1) * Gamma (p + 1))⁻¹ := by simp [u, Gamma_add_one hp1.ne']
  change u 0 + _ ≤ _; linarith

/-- Explicit linear-in-$l$ lower bound on the first eigenvalue of angular degree $l$:
whenever $2 - l < \alpha$, $\mu_{l, 1} > 2(\nu + l + 1)$. -/
theorem ballRobinEigenvalue_one_gt_of_gt {N : ℕ} (hN : 2 ≤ N) {α : ℝ} {l : ℕ}
    (hα : 2 - (l : ℝ) < α) :
    2 * (ballNu N + (l : ℝ) + 1) < ballRobinEigenvalue N α l 1 := by
  have hν := ballNu_nonneg hN; have hνl := neg_one_lt_ballNu_add_nat hN l
  have hp : 0 < ballNu N + (l : ℝ) + 1 := by linarith
  have hα_gt : -(l : ℝ) < α := by linarith
  set k₀ : ℝ := √(2 * (ballNu N + (l : ℝ) + 1))
  have hk₀_pos : 0 < k₀ := sqrt_pos.mpr (by positivity)
  have hk₀_sq : k₀ ^ 2 = 2 * (ballNu N + (l : ℝ) + 1) := sq_sqrt (by positivity)
  have hk₀_lt_j1 : k₀ < besselJOrderZero (ballNu N + (l : ℝ)) 1 := by
    have hsq : k₀ ^ 2 < (2 * √(ballNu N + (l : ℝ) + 1)) ^ 2 := by
      rw [hk₀_sq, mul_pow, sq_sqrt hp.le]; linarith
    exact lt_trans (by nlinarith [sqrt_nonneg (ballNu N + (l : ℝ) + 1)])
      (two_mul_sqrt_lt_besselJOrderZero_one hνl)
  have htilde_le : tildeH (ballNu N) l k₀ ≤ 2 - (l : ℝ) := by
    rw [tildeH_eq_besselJOrderReduced_ratio (ballNu N) l hk₀_pos.le]
    set p : ℝ := ballNu N + (l : ℝ); set x : ℝ := (p + 1) / 2
    have h4x : k₀ ^ 2 = 4 * x := by rw [hk₀_sq]; dsimp only [x, p]; ring
    have hlo := besselJOrderReduced_lower_bound (p := p) hνl le_rfl
    have hhi := besselJOrderReduced_upper_bound (p := p) hνl (by positivity) le_rfl
    have hGp : 0 < Gamma (p + 1) := Gamma_pos_of_pos hp
    have hΦ_pos : 0 < besselJOrderReduced p (4 * x) :=
      lt_of_lt_of_le (inv_pos.mpr (by positivity)) hlo
    rw [h4x]
    have hmul_le : (4 * x / 2) * besselJOrderReduced (p + 1) (4 * x) ≤
        2 * besselJOrderReduced p (4 * x) :=
      calc (4 * x / 2) * besselJOrderReduced (p + 1) (4 * x)
          ≤ (4 * x / 2) * ((p + 1) * Gamma (p + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = 2 * (2 * Gamma (p + 1))⁻¹ := by dsimp only [x]; field_simp [hp.ne', hGp.ne']; norm_num
        _ ≤ 2 * besselJOrderReduced p (4 * x) := mul_le_mul_of_nonneg_left hlo zero_le_two
    linarith [(div_le_iff₀ hΦ_pos).mpr hmul_le]
  have hlt_tilde :
      tildeH (ballNu N) l k₀ < tildeH (ballNu N) l (robinRootPos (ballNu N) l α 1) := by
    rw [tildeH_robinRootPos_one hν l hα_gt]; exact lt_of_le_of_lt htilde_le hα
  have hmem_r := robinRootPos_one_mem_Ioo hν l hα_gt
  have hk_lt : k₀ < robinRootPos (ballNu N) l α 1 :=
    ((strictMonoOn_tildeH_Ico_first_zero hν l).lt_iff_lt
      ⟨hk₀_pos.le, hk₀_lt_j1⟩ ⟨hmem_r.1.le, hmem_r.2⟩).mp hlt_tilde
  rw [ballRobinEigenvalue_of_gt N hα_gt 1, ← hk₀_sq]; nlinarith

/-- Divergence of the minimal angular-degree-$l$ Robin eigenvalue: $\mu_{l, 1} \to +\infty$ as
$l \to \infty$ for every dimension $N \ge 2$ and boundary parameter $\alpha \in \mathbb{R}$. -/
theorem tendsto_ballRobinEigenvalue_l_atTop {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    Tendsto (fun l : ℕ ↦ ballRobinEigenvalue N α l 1) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨L, hL⟩ := exists_nat_gt (max (2 - α) (b / 2))
  refine ⟨L, fun l hl ↦ ?_⟩
  have hlR : (L : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hgt := ballRobinEigenvalue_one_gt_of_gt hN (α := α) (l := l)
    (by linarith [le_max_left (2 - α) (b / 2)])
  linarith [le_max_right (2 - α) (b / 2), ballNu_nonneg hN]

/-- Every scalar $\mu \in \mathbb{R}$ is attained by at most finitely many index pairs $(l, m)$
with $m \ge 1$ in the Robin eigenvalue array `ballRobinEigenvalue N α`. -/
theorem finite_ballRobinEigenvalue_eq {N : ℕ} (hN : 2 ≤ N) (α μ : ℝ) :
    Set.Finite {p : ℕ × ℕ | 1 ≤ p.2 ∧ ballRobinEigenvalue N α p.1 p.2 = μ} := by
  obtain ⟨L, hL⟩ := tendsto_atTop_atTop.mp (tendsto_ballRobinEigenvalue_l_atTop hN α) (μ + 1)
  have hinj : Set.InjOn Prod.fst {p : ℕ × ℕ | 1 ≤ p.2 ∧ ballRobinEigenvalue N α p.1 p.2 = μ} := by
    rintro ⟨l₁, m₁⟩ ⟨hm₁, heq₁⟩ ⟨l₂, m₂⟩ ⟨hm₂, heq₂⟩ hfst; dsimp only at hfst; subst hfst
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact ((ballRobinEigenvalue_strictMono_m hN α l₁ hm₁ hlt).ne (heq₁.trans heq₂.symm)).elim
    · rfl
    · exact ((ballRobinEigenvalue_strictMono_m hN α l₁ hm₂ hgt).ne (heq₂.trans heq₁.symm)).elim
  have hsub : Prod.fst '' {p : ℕ × ℕ | 1 ≤ p.2 ∧ ballRobinEigenvalue N α p.1 p.2 = μ} ⊆ Iio L := by
    rintro _ ⟨⟨l, m⟩, ⟨hm, heq⟩, rfl⟩
    change l < L; by_contra hge
    have h1 := hL l (not_lt.mp hge)
    have h2 : ballRobinEigenvalue N α l 1 ≤ ballRobinEigenvalue N α l m :=
      (eq_or_lt_of_le hm).elim (fun h ↦ h ▸ le_rfl)
        (fun hlt ↦ (ballRobinEigenvalue_strictMono_m hN α l le_rfl hlt).le)
    linarith
  exact Set.Finite.of_finite_image ((finite_Iio L).subset hsub) hinj

end Papers.arxiv_2510_26331
