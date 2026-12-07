module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Preeti Kumari, P. Muthukumar, Jaydeb
   Sarkar, "New norm estimate for composition operators", arXiv:2509.14655 (v2),
   https://arxiv.org/abs/2509.14655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Papers.arxiv_2509_14655.Defs

/-!
# Sharper Norm Estimates and Boundary Equality Characterization

Formalizes Section 3 ("On sharper estimates") and Theorem 1.2 of `arXiv:2509.14655v2`:
- Theorem 3.1: if $\varphi$ is an analytic self-map of $\mathbb{D}$ with
  $\varphi(0) \ne 0$ and $\|\varphi\|_\infty < 1$, then the new norm estimate is strictly smaller
  than the classical Littlewood estimate.
- Origin-fixing case $\varphi(0) = 0$: both the new and classical estimates equal $1$.
- Equation (3.1) and Proposition 3.2: exact supremum
  norm, self-map criterion, exact new norm estimate, equality criterion, and image/boundary
  geometry for monomial-plus-constant symbols $\varphi(z) = a z^n + b$ ($n \ge 1$).
- Theorem 3.3 and Theorem 1.2: for any self-map $\varphi$ of $\mathbb{D}$, the
  new norm estimate equals the classical Littlewood estimate if and only if $\varphi(0) = 0$ or
  $\varphi(0) / |\varphi(0)| \in \partial(\varphi(\mathbb{D}))$ (equivalently,
  $\varphi(0) / |\varphi(0)| \in \partial(\overline{\varphi(\mathbb{D})})$).

## Source correspondence

- `bddCO.tex:157-166`: Theorem 1.2
  (`newNormEstimate_eq_classicalNormEstimate_iff_frontier_closure`).
- `bddCO.tex:387-415`: Theorem 3.1
  (`newNormEstimate_lt_classicalNormEstimate_of_discSupNorm_lt_one`) and $\varphi(0) = 0$ equality.
- `bddCO.tex:420-452`: Equation (3.1)
  (`discSupNorm_monomialPlusConst`, `isDiscSelfMap_monomialPlusConst_iff`).
- `bddCO.tex:456-515`: Proposition 3.2 (`newNormEstimate_monomialPlusConst`,
  `newNormEstimate_monomialPlusConst_eq_classicalNormEstimate_iff`) and boundary geometry of
  $\varphi(z) = a z^n + b$.
- `bddCO.tex:523-584`: Theorem 3.3
  (`newNormEstimate_eq_classicalNormEstimate_iff_frontier`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2509_14655

/-! ### Section 3.1: Strict Inequality for $\|\varphi\|_\infty < 1$ and $\varphi(0) \ne 0$ -/

/-- For a self-map $\varphi$ of $\mathbb{D}$, $0 < 1 - \|\varphi(0)\| \|\varphi\|_\infty$. -/
theorem IsDiscSelfMap.one_sub_norm_zero_mul_discSupNorm_pos
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    0 < 1 - ‖φ 0‖ * discSupNorm φ := by
  have h1 : ‖φ 0‖ * discSupNorm φ ≤ ‖φ 0‖ * 1 :=
    mul_le_mul_of_nonneg_left hφ.discSupNorm_le_one (norm_nonneg (φ 0))
  linarith [hφ.norm_zero_lt_one]

/-- Strengthened lower bound on $1 - \|\varphi(0)\| \|\varphi(z)\|$ over $z \in \mathbb{D}$
(`bddCO.tex:397, 408-412`):
$$1 - \|\varphi(0)\| \|\varphi\|_\infty \le 1 - \|\varphi(0)\| \|\varphi(z)\|.$$ -/
theorem IsDiscSelfMap.one_sub_norm_zero_mul_discSupNorm_le_one_sub_norm_zero_mul
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖φ 0‖ * discSupNorm φ ≤ 1 - ‖φ 0‖ * ‖φ z‖ := by
  have hle : ‖φ 0‖ * ‖φ z‖ ≤ ‖φ 0‖ * discSupNorm φ :=
    mul_le_mul_of_nonneg_left (hφ.norm_le_discSupNorm hz) (norm_nonneg (φ 0))
  linarith

/-- Reverse triangle inequality lower bound
$1 - \|\varphi(0)\| \|\varphi(z)\| \le \|1 - \overline{\varphi(0)}\varphi(z)\|$
(`bddCO.tex:287, 408`). -/
theorem one_sub_norm_zero_mul_le_norm_one_sub_conj_mul (φ : ℂ → ℂ) (z : ℂ) :
    1 - ‖φ 0‖ * ‖φ z‖ ≤ ‖1 - starRingEnd ℂ (φ 0) * φ z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (φ 0) * φ z)
  simpa only [norm_one, norm_mul, Complex.norm_conj] using h

/-- Strengthened denominator lower bound for a self-map $\varphi$ of $\mathbb{D}$ and
$z \in \mathbb{D}$ (`bddCO.tex:408-412`):
$$1 - \|\varphi(0)\| \|\varphi\|_\infty \le \|1 - \overline{\varphi(0)}\varphi(z)\|.$$ -/
theorem IsDiscSelfMap.one_sub_norm_zero_mul_discSupNorm_le_norm_one_sub_conj_mul
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖φ 0‖ * discSupNorm φ ≤ ‖1 - starRingEnd ℂ (φ 0) * φ z‖ :=
  (hφ.one_sub_norm_zero_mul_discSupNorm_le_one_sub_norm_zero_mul hz).trans
    (one_sub_norm_zero_mul_le_norm_one_sub_conj_mul φ z)

/-- Refined upper bound on `newNormEstimate φ` in terms of `discSupNorm φ` (`bddCO.tex:408-414`):
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  \le \frac{\sqrt{1 - |\varphi(0)|^2}}{1 - |\varphi(0)| \|\varphi\|_\infty}.$$ -/
theorem newNormEstimate_le_sqrt_div_one_sub_mul_discSupNorm
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    newNormEstimate φ ≤
      Real.sqrt (1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖ * discSupNorm φ) := by
  rw [newNormEstimate_def]
  refine discSupNorm_le_of_forall_le fun z hz ↦ ?_
  rw [norm_newNormEstimateFun]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
    hφ.one_sub_norm_zero_mul_discSupNorm_pos
    (hφ.one_sub_norm_zero_mul_discSupNorm_le_norm_one_sub_conj_mul hz)

/-- Theorem 3.1 (`bddCO.tex:391-404`): if $\varphi$ is an analytic
self-map of $\mathbb{D}$ with $\varphi(0) \ne 0$ and $\|\varphi\|_\infty < 1$, then
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  < \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$ -/
theorem newNormEstimate_lt_classicalNormEstimate_of_discSupNorm_lt_one
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 ≠ 0) (hsup : discSupNorm φ < 1) :
    newNormEstimate φ < classicalNormEstimate φ := by
  have hle := newNormEstimate_le_sqrt_div_one_sub_mul_discSupNorm hφ
  have hpos0 : 0 < ‖φ 0‖ := norm_pos_iff.mpr hφ0
  have hmul : ‖φ 0‖ * discSupNorm φ < ‖φ 0‖ := by
    simpa using mul_lt_mul_of_pos_left hsup hpos0
  have hden : 1 - ‖φ 0‖ < 1 - ‖φ 0‖ * discSupNorm φ := by linarith
  have hnum : 0 < Real.sqrt (1 - ‖φ 0‖ ^ 2) :=
    Real.sqrt_pos.mpr hφ.one_sub_norm_zero_sq_pos
  have hlt :
      Real.sqrt (1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖ * discSupNorm φ) <
        Real.sqrt (1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖) :=
    div_lt_div_of_pos_left hnum hφ.one_sub_norm_zero_pos hden
  rw [hφ.sqrt_one_sub_sq_div_eq_classicalNormEstimate] at hlt
  exact hle.trans_lt hlt

/-- If $\varphi(0) = 0$, the classical Littlewood estimate equals $1$ (`bddCO.tex:155, 538`). -/
theorem classicalNormEstimate_eq_one_of_map_zero {φ : ℂ → ℂ} (hφ0 : φ 0 = 0) :
    classicalNormEstimate φ = 1 := by
  simp [classicalNormEstimate_def, hφ0]

/-- If $\varphi$ is a self-map of $\mathbb{D}$ with $\varphi(0) = 0$, the new norm estimate
equals $1$ (`bddCO.tex:155, 538`). -/
theorem newNormEstimate_eq_one_of_map_zero {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hφ0 : φ 0 = 0) : newNormEstimate φ = 1 := by
  have hupper : newNormEstimate φ ≤ 1 := by
    calc newNormEstimate φ ≤ classicalNormEstimate φ :=
          hφ.newNormEstimate_le_classicalNormEstimate
      _ = 1 := classicalNormEstimate_eq_one_of_map_zero hφ0
  have hlower : 1 ≤ newNormEstimate φ := by
    have h := hφ.inv_sqrt_one_sub_sq_le_newNormEstimate
    simpa [hφ0] using h
  exact le_antisymm hupper hlower

/-- If $\varphi$ is a self-map of $\mathbb{D}$ with $\varphi(0) = 0$, the new and classical
norm estimates coincide (`bddCO.tex:155, 538`). -/
theorem newNormEstimate_eq_classicalNormEstimate_of_map_zero
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 = 0) :
    newNormEstimate φ = classicalNormEstimate φ := by
  rw [newNormEstimate_eq_one_of_map_zero hφ hφ0,
    classicalNormEstimate_eq_one_of_map_zero hφ0]

/-! ### Section 3.2: Monomial-Plus-Constant Self-Maps $\varphi(z) = a z^n + b$ -/

/-- Unit direction vector $c / |c|$ (with value $1$ at $c = 0$). -/
private noncomputable def unitDir (c : ℂ) : ℂ :=
  if c = 0 then 1 else c / (‖c‖ : ℂ)

private theorem norm_unitDir (c : ℂ) : ‖unitDir c‖ = 1 := by
  dsimp [unitDir]
  split_ifs with hc
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c)]
    exact div_self (norm_ne_zero_iff.mpr hc)

private theorem ofReal_norm_mul_unitDir (c : ℂ) : (‖c‖ : ℂ) * unitDir c = c := by
  dsimp [unitDir]
  split_ifs with hc
  · simp [hc]
  · have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    exact mul_div_cancel₀ c hne

private theorem mul_conj_unitDir_self (c : ℂ) :
    c * starRingEnd ℂ (unitDir c) = (‖c‖ : ℂ) := by
  calc c * starRingEnd ℂ (unitDir c)
      = ((‖c‖ : ℂ) * unitDir c) * starRingEnd ℂ (unitDir c) := by
        rw [ofReal_norm_mul_unitDir]
    _ = (‖c‖ : ℂ) * (unitDir c * starRingEnd ℂ (unitDir c)) := by ring
    _ = (‖c‖ : ℂ) := by
        rw [Complex.mul_conj', norm_unitDir]
        simp

/-- For $0 < n$, the power map $z \mapsto z^n$ maps the open unit disc $\mathbb{D}$ onto
$\mathbb{D}$ (`bddCO.tex:432`). -/
private theorem image_pow_ball_zero_one {n : ℕ} (hn : 0 < n) :
    (fun z : ℂ ↦ z ^ n) '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
  ext w
  simp only [mem_image, mem_ball_zero_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz hn.ne'
  · intro hw
    by_cases hw0 : w = 0
    · refine ⟨0, by simp, ?_⟩
      rw [hw0, zero_pow hn.ne']
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
      let r : ℝ := ‖w‖ ^ ((n : ℝ)⁻¹)
      let θ : ℝ := Complex.arg w / (n : ℝ)
      have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (norm_nonneg w) _
      have hr_pow : r ^ n = ‖w‖ := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w), inv_mul_cancel₀ hnne,
          Real.rpow_one]
      have hr_lt : r < 1 := by
        by_contra hge
        push Not at hge
        have h1 : (1 : ℝ) ≤ r ^ n := one_le_pow₀ hge
        linarith
      refine ⟨(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), ?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nonneg,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr_lt
      · rw [mul_pow, ← Complex.ofReal_pow, hr_pow, ← Complex.exp_nat_mul]
        have hθ : (n : ℂ) * ((θ : ℂ) * Complex.I) = (Complex.arg w : ℂ) * Complex.I := by
          dsimp [θ]
          push_cast
          have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          calc (n : ℂ) * ((Complex.arg w : ℂ) / (n : ℂ) * Complex.I)
              = ((n : ℂ) * ((Complex.arg w : ℂ) / (n : ℂ))) * Complex.I := by ring
            _ = (Complex.arg w : ℂ) * Complex.I := by rw [mul_div_cancel₀ _ hnc]
        rw [hθ, Complex.norm_mul_exp_arg_mul_I]

/-- Equation (3.1) (`bddCO.tex:429-452`): for $0 < n$ and
$a, b \in \mathbb{C}$, the supremum norm of $\varphi(z) = a z^n + b$ on $\mathbb{D}$ is
$$\|\varphi\|_\infty = \|a\| + \|b\|.$$ -/
theorem discSupNorm_monomialPlusConst {n : ℕ} (hn : 0 < n) (a b : ℂ) :
    discSupNorm (monomialPlusConst n a b) = ‖a‖ + ‖b‖ := by
  refine le_antisymm ?_ ?_
  · refine discSupNorm_le_of_forall_le fun z hz ↦ ?_
    rw [monomialPlusConst_apply]
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have hpow : ‖z ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hz1
    calc ‖a * z ^ n + b‖
        ≤ ‖a * z ^ n‖ + ‖b‖ := norm_add_le _ _
      _ = ‖a‖ * ‖z ^ n‖ + ‖b‖ := by rw [norm_mul]
      _ ≤ ‖a‖ * 1 + ‖b‖ := by gcongr
      _ = ‖a‖ + ‖b‖ := by ring
  · have hbdd :
        BddAbove ((fun z : ℂ ↦ ‖monomialPlusConst n a b z‖) '' ball (0 : ℂ) 1) := by
      refine bddAbove_norm_image_ball_of_forall_le (M := ‖a‖ + ‖b‖) fun z hz ↦ ?_
      rw [monomialPlusConst_apply]
      have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
      calc ‖a * z ^ n + b‖ ≤ ‖a‖ * ‖z‖ ^ n + ‖b‖ := by
            simpa [norm_mul, norm_pow] using norm_add_le (a * z ^ n) b
        _ ≤ ‖a‖ * 1 + ‖b‖ := by
            gcongr
            exact pow_le_one₀ (norm_nonneg z) hz1
        _ = ‖a‖ + ‖b‖ := by ring
    by_contra hlt
    push Not at hlt
    by_cases ha : a = 0
    · subst ha
      have h0 : ‖monomialPlusConst n 0 b 0‖ ≤ discSupNorm (monomialPlusConst n 0 b) :=
        norm_le_discSupNorm hbdd (mem_ball_self zero_lt_one)
      simp only [monomialPlusConst_zero hn, norm_zero, zero_add] at h0 hlt
      linarith
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      let r : ℝ := max 0 ((discSupNorm (monomialPlusConst n a b) - ‖b‖ + (‖a‖ + ‖b‖) - ‖b‖) /
        (2 * ‖a‖))
      have hr0 : 0 ≤ r := le_max_left _ _
      have hr1 : r < 1 := by
        dsimp [r]
        rw [max_lt_iff]
        refine ⟨zero_lt_one, ?_⟩
        rw [div_lt_one (by positivity)]
        linarith
      let u : ℂ := starRingEnd ℂ (unitDir a) * unitDir b
      have hu : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_mul, Complex.norm_conj, norm_unitDir, norm_unitDir, mul_one]
      have hw : (r : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hu, mul_one]
        exact hr1
      rw [← image_pow_ball_zero_one hn] at hw
      rcases hw with ⟨z, hz, hzn⟩
      dsimp at hzn
      have hval : monomialPlusConst n a b z = ((‖a‖ * r + ‖b‖ : ℝ) : ℂ) * unitDir b := by
        rw [monomialPlusConst_apply, hzn]
        dsimp [u]
        calc a * ((r : ℂ) * (starRingEnd ℂ (unitDir a) * unitDir b)) + b
            = (r : ℂ) * (a * starRingEnd ℂ (unitDir a)) * unitDir b +
                (‖b‖ : ℂ) * unitDir b := by
              rw [ofReal_norm_mul_unitDir b]
              ring
          _ = ((‖a‖ * r + ‖b‖ : ℝ) : ℂ) * unitDir b := by
              rw [mul_conj_unitDir_self a]
              push_cast
              ring
      have hnorm : ‖monomialPlusConst n a b z‖ = ‖a‖ * r + ‖b‖ := by
        rw [hval, norm_mul, norm_unitDir, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hle : ‖monomialPlusConst n a b z‖ ≤ discSupNorm (monomialPlusConst n a b) :=
        norm_le_discSupNorm hbdd hz
      rw [hnorm] at hle
      have hr_ge :
          (discSupNorm (monomialPlusConst n a b) - ‖b‖ + (‖a‖ + ‖b‖) - ‖b‖) / (2 * ‖a‖) ≤ r :=
        le_max_right _ _
      have hmul :
          (discSupNorm (monomialPlusConst n a b) + ‖a‖ - ‖b‖) / 2 ≤ ‖a‖ * r := by
        have h2 := mul_le_mul_of_nonneg_left hr_ge ha_pos.le
        have h3 :
            ‖a‖ * ((discSupNorm (monomialPlusConst n a b) - ‖b‖ + (‖a‖ + ‖b‖) - ‖b‖) /
              (2 * ‖a‖)) =
              (discSupNorm (monomialPlusConst n a b) + ‖a‖ - ‖b‖) / 2 := by
          field_simp [ha_pos.ne']
          ring
        linarith
      linarith

/-- Self-map characterization for $\varphi(z) = a z^n + b$ with $0 < n$ (`bddCO.tex:424-432`):
$\varphi$ is a self-map of $\mathbb{D}$ if and only if $\|b\| < 1$ and $\|a\| + \|b\| \le 1$. -/
theorem isDiscSelfMap_monomialPlusConst_iff {n : ℕ} (hn : 0 < n) (a b : ℂ) :
    IsDiscSelfMap (monomialPlusConst n a b) ↔ ‖b‖ < 1 ∧ ‖a‖ + ‖b‖ ≤ 1 := by
  constructor
  · intro hφ
    refine ⟨?_, ?_⟩
    · have h0 := hφ.norm_zero_lt_one
      rwa [monomialPlusConst_zero hn] at h0
    · rw [← discSupNorm_monomialPlusConst hn a b]
      exact hφ.discSupNorm_le_one
  · rintro ⟨hb, hab⟩
    rw [isDiscSelfMap_iff]
    refine ⟨?_, ?_⟩
    · have hfun : monomialPlusConst n a b = fun z : ℂ ↦ a * z ^ n + b := by
        ext z
        exact monomialPlusConst_apply n a b z
      rw [hfun]
      fun_prop
    · intro z hz
      rw [mem_ball_zero_iff, monomialPlusConst_apply]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      by_cases ha : a = 0
      · simpa [ha] using hb
      · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hpow : ‖z‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg z) hz1 hn.ne'
        calc ‖a * z ^ n + b‖
            ≤ ‖a * z ^ n‖ + ‖b‖ := norm_add_le _ _
          _ = ‖a‖ * ‖z‖ ^ n + ‖b‖ := by rw [norm_mul, norm_pow]
          _ < ‖a‖ * 1 + ‖b‖ := by gcongr
          _ ≤ 1 := by linarith

/-- Positivity of the denominator $1 - \|b\|^2 - \|a b\|$ for a monomial-plus-constant self-map
(`bddCO.tex:470-473`). -/
theorem one_sub_norm_sq_sub_norm_mul_pos {n : ℕ} (hn : 0 < n) {a b : ℂ}
    (hφ : IsDiscSelfMap (monomialPlusConst n a b)) :
    0 < 1 - ‖b‖ ^ 2 - ‖a * b‖ := by
  rcases (isDiscSelfMap_monomialPlusConst_iff hn a b).mp hφ with ⟨hb, hab⟩
  rw [norm_mul]
  have h1 : ‖a‖ * ‖b‖ ≤ (1 - ‖b‖) * ‖b‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg b)
  nlinarith

/-- Proposition 3.2, Part 1 (`bddCO.tex:469-473`): for $0 < n$ and a self-map
$\varphi(z) = a z^n + b$ of $\mathbb{D}$,
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  = \frac{\sqrt{1 - |b|^2}}{1 - |b|^2 - |a b|}.$$ -/
theorem newNormEstimate_monomialPlusConst {n : ℕ} (hn : 0 < n) {a b : ℂ}
    (hφ : IsDiscSelfMap (monomialPlusConst n a b)) :
    newNormEstimate (monomialPlusConst n a b) =
      Real.sqrt (1 - ‖b‖ ^ 2) / (1 - ‖b‖ ^ 2 - ‖a * b‖) := by
  rcases (isDiscSelfMap_monomialPlusConst_iff hn a b).mp hφ with ⟨hb, hab⟩
  have hden_pos : 0 < 1 - ‖b‖ ^ 2 - ‖a * b‖ := one_sub_norm_sq_sub_norm_mul_pos hn hφ
  have hnum_pos : 0 < Real.sqrt (1 - ‖b‖ ^ 2) := by
    rw [Real.sqrt_pos]
    nlinarith [norm_nonneg b]
  have hpointwise :
      ∀ z ∈ ball (0 : ℂ) 1,
        1 - ‖b‖ ^ 2 - ‖a * b‖ ≤
          ‖1 - starRingEnd ℂ (monomialPlusConst n a b 0) * monomialPlusConst n a b z‖ := by
    intro z hz
    rw [monomialPlusConst_zero hn, monomialPlusConst_apply]
    have hrew :
        (1 : ℂ) - starRingEnd ℂ b * (a * z ^ n + b) =
          ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) - (a * starRingEnd ℂ b) * z ^ n := by
      have hbb : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj']
        norm_cast
      calc (1 : ℂ) - starRingEnd ℂ b * (a * z ^ n + b)
          = 1 - starRingEnd ℂ b * b - (a * starRingEnd ℂ b) * z ^ n := by ring
        _ = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) - (a * starRingEnd ℂ b) * z ^ n := by
          rw [hbb]
          push_cast
          ring
    rw [hrew]
    have htri := norm_sub_norm_le ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) ((a * starRingEnd ℂ b) * z ^ n)
    have h1 : ‖((1 - ‖b‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖b‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg b])]
    have h2 : ‖(a * starRingEnd ℂ b) * z ^ n‖ ≤ ‖a * b‖ := by
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, ← norm_mul]
      have hz1 : ‖z‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
      exact mul_le_of_le_one_right (norm_nonneg (a * b)) hz1
    linarith
  refine le_antisymm ?_ ?_
  · rw [newNormEstimate_def]
    refine discSupNorm_le_of_forall_le fun z hz ↦ ?_
    rw [norm_newNormEstimateFun]
    have hp := hpointwise z hz
    rw [monomialPlusConst_zero hn] at hp ⊢
    exact div_le_div_of_nonneg_left hnum_pos.le hden_pos hp
  · by_contra hlt
    push Not at hlt
    by_cases hab0 : a * b = 0
    · have h0 :
          ‖newNormEstimateFun (monomialPlusConst n a b) 0‖ ≤
            newNormEstimate (monomialPlusConst n a b) := by
        rw [newNormEstimate_def]
        exact norm_le_discSupNorm hφ.bddAbove_newNormEstimateFun (mem_ball_self zero_lt_one)
      rw [norm_newNormEstimateFun, monomialPlusConst_zero hn] at h0
      have hbb : ‖(1 : ℂ) - starRingEnd ℂ b * b‖ = 1 - ‖b‖ ^ 2 := by
        have hmul : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj']
          norm_cast
        rw [hmul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by nlinarith [norm_nonneg b])]
      rw [hbb] at h0
      simp only [hab0, norm_zero, sub_zero] at hlt
      linarith
    · have hab_pos : 0 < ‖a * b‖ := norm_pos_iff.mpr hab0
      let c : ℂ := a * starRingEnd ℂ b
      have hc_norm : ‖c‖ = ‖a * b‖ := by
        dsimp [c]
        rw [norm_mul, Complex.norm_conj, ← norm_mul]
      let u : ℂ := starRingEnd ℂ (unitDir c)
      have hu : ‖u‖ = 1 := by
        dsimp [u]
        rw [Complex.norm_conj, norm_unitDir]
      have hpos_est : 0 < newNormEstimate (monomialPlusConst n a b) :=
        lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr hφ.one_sub_norm_zero_sq_pos))
          hφ.inv_sqrt_one_sub_sq_le_newNormEstimate
      have htarget_gt :
          1 - ‖b‖ ^ 2 - ‖a * b‖ <
            Real.sqrt (1 - ‖b‖ ^ 2) / newNormEstimate (monomialPlusConst n a b) := by
        have h1 := (lt_div_iff₀ hden_pos).mp hlt
        exact (lt_div_iff₀ hpos_est).mpr (by linarith)
      let δ : ℝ :=
        min ‖a * b‖
          ((Real.sqrt (1 - ‖b‖ ^ 2) / newNormEstimate (monomialPlusConst n a b) -
            (1 - ‖b‖ ^ 2 - ‖a * b‖)) / 2)
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        refine lt_min hab_pos ?_
        linarith
      have hδ_le : δ ≤ ‖a * b‖ := min_le_left _ _
      let r : ℝ := 1 - δ / ‖a * b‖
      have hr0 : 0 ≤ r := by
        dsimp [r]
        have : δ / ‖a * b‖ ≤ 1 := (div_le_one hab_pos).mpr hδ_le
        linarith
      have hr1 : r < 1 := by
        dsimp [r]
        have : 0 < δ / ‖a * b‖ := div_pos hδ_pos hab_pos
        linarith
      have hw : (r : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hu, mul_one]
        exact hr1
      rw [← image_pow_ball_zero_one hn] at hw
      rcases hw with ⟨z, hz, hzn⟩
      dsimp at hzn
      have hden_z :
          1 - starRingEnd ℂ (monomialPlusConst n a b 0) * monomialPlusConst n a b z =
            ((1 - ‖b‖ ^ 2 - ‖a * b‖ * r : ℝ) : ℂ) := by
        rw [monomialPlusConst_zero hn, monomialPlusConst_apply, hzn]
        have hbb : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj']
          norm_cast
        have hcu : c * u = (‖a * b‖ : ℂ) := by
          dsimp [u]
          rw [mul_conj_unitDir_self c, hc_norm]
        calc (1 : ℂ) - starRingEnd ℂ b * (a * ((r : ℂ) * u) + b)
            = 1 - starRingEnd ℂ b * b - (r : ℂ) * (c * u) := by
              dsimp [c]
              ring
          _ = ((1 - ‖b‖ ^ 2 - ‖a * b‖ * r : ℝ) : ℂ) := by
              rw [hbb, hcu]
              push_cast
              ring
      have hden_z_pos : 0 < 1 - ‖b‖ ^ 2 - ‖a * b‖ * r := by
        have : ‖a * b‖ * r ≤ ‖a * b‖ * 1 :=
          mul_le_mul_of_nonneg_left hr1.le hab_pos.le
        linarith
      have hnorm_z :
          ‖newNormEstimateFun (monomialPlusConst n a b) z‖ =
            Real.sqrt (1 - ‖b‖ ^ 2) / (1 - ‖b‖ ^ 2 - ‖a * b‖ * r) := by
        rw [norm_newNormEstimateFun, hden_z, monomialPlusConst_zero hn, Complex.norm_real,
          Real.norm_of_nonneg hden_z_pos.le]
      have hle_z :
          ‖newNormEstimateFun (monomialPlusConst n a b) z‖ ≤
            newNormEstimate (monomialPlusConst n a b) := by
        rw [newNormEstimate_def]
        exact norm_le_discSupNorm hφ.bddAbove_newNormEstimateFun hz
      rw [hnorm_z, div_le_iff₀ hden_z_pos] at hle_z
      have hden_ge :
          Real.sqrt (1 - ‖b‖ ^ 2) / newNormEstimate (monomialPlusConst n a b) ≤
            1 - ‖b‖ ^ 2 - ‖a * b‖ * r :=
        (div_le_iff₀ hpos_est).mpr (by linarith)
      have habr : ‖a * b‖ * r = ‖a * b‖ - δ := by
        dsimp [r]
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hab_pos.ne']
      have hδ_bound :
          δ ≤ (Real.sqrt (1 - ‖b‖ ^ 2) / newNormEstimate (monomialPlusConst n a b) -
            (1 - ‖b‖ ^ 2 - ‖a * b‖)) / 2 :=
        min_le_right _ _
      linarith

/-- Proposition 3.2, Part 2 (`bddCO.tex:456-483`): for $0 < n$ and a self-map
$\varphi(z) = a z^n + b$ of $\mathbb{D}$, the new norm estimate equals the classical Littlewood
estimate if and only if $b = 0$ or $\|a\| + \|b\| = 1$. -/
theorem newNormEstimate_monomialPlusConst_eq_classicalNormEstimate_iff
    {n : ℕ} (hn : 0 < n) {a b : ℂ}
    (hφ : IsDiscSelfMap (monomialPlusConst n a b)) :
    newNormEstimate (monomialPlusConst n a b) =
      classicalNormEstimate (monomialPlusConst n a b) ↔
      b = 0 ∨ ‖a‖ + ‖b‖ = 1 := by
  rw [newNormEstimate_monomialPlusConst hn hφ,
    ← hφ.sqrt_one_sub_sq_div_eq_classicalNormEstimate, monomialPlusConst_zero hn]
  rcases (isDiscSelfMap_monomialPlusConst_iff hn a b).mp hφ with ⟨hb, _⟩
  have hnum_pos : 0 < Real.sqrt (1 - ‖b‖ ^ 2) := by
    rw [Real.sqrt_pos]
    nlinarith [norm_nonneg b]
  have hden1_pos : 0 < 1 - ‖b‖ ^ 2 - ‖a * b‖ := one_sub_norm_sq_sub_norm_mul_pos hn hφ
  have hden2_pos : 0 < 1 - ‖b‖ := sub_pos.mpr hb
  constructor
  · intro heq
    have hden_eq : 1 - ‖b‖ ^ 2 - ‖a * b‖ = 1 - ‖b‖ := by
      have h1 :
          Real.sqrt (1 - ‖b‖ ^ 2) * (1 - ‖b‖) =
            Real.sqrt (1 - ‖b‖ ^ 2) * (1 - ‖b‖ ^ 2 - ‖a * b‖) :=
        (div_eq_div_iff hden1_pos.ne' hden2_pos.ne').mp heq
      exact (mul_right_inj' hnum_pos.ne').mp h1.symm
    rw [norm_mul] at hden_eq
    have hmul : ‖b‖ * (‖a‖ + ‖b‖ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hb0 | hab1
    · exact Or.inl (norm_eq_zero.mp hb0)
    · exact Or.inr (by linarith)
  · rintro (rfl | hab1)
    · simp
    · congr 1
      rw [norm_mul]
      have : ‖a‖ = 1 - ‖b‖ := by linarith
      rw [this]
      ring

/-- For $0 < n$ and $a \ne 0$, the image of the open unit disc $\mathbb{D}$ under
$\varphi(z) = a z^n + b$ is the open ball $B(b, \|a\|)$ (`bddCO.tex:485-515`). -/
theorem image_monomialPlusConst_ball {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    monomialPlusConst n a b '' ball (0 : ℂ) 1 = ball b ‖a‖ := by
  have hcomp :
      monomialPlusConst n a b = (fun w : ℂ ↦ a * w + b) ∘ (fun z : ℂ ↦ z ^ n) := by
    ext z
    simp [monomialPlusConst_apply]
  rw [hcomp, image_comp, image_pow_ball_zero_one hn]
  ext y
  simp only [mem_image, mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [add_sub_cancel_right, norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hw
  · intro hy
    refine ⟨a⁻¹ * (y - b), ?_, ?_⟩
    · rw [norm_mul, norm_inv]
      exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr ha)).mpr (by simpa [mul_comm] using hy)
    · rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]

/-- For $0 < n$ and $a \ne 0$, the frontier of $\varphi(\mathbb{D})$ for
$\varphi(z) = a z^n + b$ is the sphere $S(b, \|a\|)$ (`bddCO.tex:485-515`). -/
theorem frontier_image_monomialPlusConst_ball {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0)
    (b : ℂ) :
    frontier (monomialPlusConst n a b '' ball (0 : ℂ) 1) = sphere b ‖a‖ := by
  rw [image_monomialPlusConst_ball hn ha b,
    frontier_ball b (norm_ne_zero_iff.mpr ha)]

/-- Geometric boundary interpretation after Proposition 3.2 (`bddCO.tex:485-515`): for $0 < n$
and a self-map $\varphi(z) = a z^n + b$ of $\mathbb{D}$ with $b \ne 0$,
$$\|a\| + \|b\| = 1 \iff \frac{b}{\|b\|} \in \partial(\varphi(\mathbb{D})).$$ -/
theorem norm_add_norm_eq_one_iff_div_norm_mem_frontier_image_monomialPlusConst
    {n : ℕ} (hn : 0 < n) {a b : ℂ} (hφ : IsDiscSelfMap (monomialPlusConst n a b))
    (hb : b ≠ 0) :
    ‖a‖ + ‖b‖ = 1 ↔
      b / (‖b‖ : ℂ) ∈ frontier (monomialPlusConst n a b '' ball (0 : ℂ) 1) := by
  rcases (isDiscSelfMap_monomialPlusConst_iff hn a b).mp hφ with ⟨hb_lt, _⟩
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  by_cases ha : a = 0
  · subst ha
    have himg : monomialPlusConst n 0 b '' ball (0 : ℂ) 1 = {b} := by
      ext y
      simp only [mem_image, monomialPlusConst_apply, zero_mul, zero_add, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, mem_ball_self zero_lt_one, hy.symm⟩⟩
    rw [himg, norm_zero, zero_add]
    constructor
    · intro h1
      exfalso
      linarith
    · intro hdiv
      have hmem : b / (‖b‖ : ℂ) ∈ ({b} : Set ℂ) := by
        rw [← isClosed_singleton.closure_eq]
        exact frontier_subset_closure hdiv
      rw [mem_singleton_iff] at hmem
      have hnorm := congrArg norm hmem
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
        div_self hb_pos.ne'] at hnorm
      exact hnorm.symm
  · rw [frontier_image_monomialPlusConst_ball hn ha b, mem_sphere, dist_eq_norm]
    have hdiff : b / (‖b‖ : ℂ) - b = ((1 - ‖b‖ : ℝ) : ℂ) * (b / (‖b‖ : ℂ)) := by
      have hbc : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
      push_cast
      calc b / (‖b‖ : ℂ) - b
          = b / (‖b‖ : ℂ) - (‖b‖ : ℂ) * (b / (‖b‖ : ℂ)) := by
            rw [mul_div_cancel₀ b hbc]
        _ = (1 - (‖b‖ : ℂ)) * (b / (‖b‖ : ℂ)) := by ring
    have hnorm_diff : ‖b / (‖b‖ : ℂ) - b‖ = 1 - ‖b‖ := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
        div_self hb_pos.ne', mul_one]
    rw [hnorm_diff]
    constructor <;> intro h <;> linarith

/-! ### Section 3.3: Boundary Equality Characterization (Theorems 3.3 and 1.2) -/

/-- For a self-map $\varphi$ of $\mathbb{D}$ and any unit vector $u \in \partial \mathbb{D}$
($\|u\| = 1$), $u \in \partial(\varphi(\mathbb{D}))$ if and only if
$u \in \overline{\varphi(\mathbb{D})}$. -/
theorem unit_mem_frontier_image_iff_mem_closure
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {u : ℂ} (hu : ‖u‖ = 1) :
    u ∈ frontier (φ '' ball (0 : ℂ) 1) ↔
      u ∈ closure (φ '' ball (0 : ℂ) 1) := by
  rw [frontier, Set.mem_sdiff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hint ↦ ?_⟩⟩
  have hmem : u ∈ φ '' ball (0 : ℂ) 1 := interior_subset hint
  rcases hmem with ⟨z, hz, rfl⟩
  exact (hφ.norm_apply_lt_one hz).ne hu

/-- For a self-map $\varphi$ of $\mathbb{D}$ and any unit vector $u \in \partial \mathbb{D}$
($\|u\| = 1$), $u \in \partial(\overline{\varphi(\mathbb{D})})$ if and only if
$u \in \partial(\varphi(\mathbb{D}))$. -/
theorem unit_mem_frontier_closure_image_iff_mem_frontier
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {u : ℂ} (hu : ‖u‖ = 1) :
    u ∈ frontier (closure (φ '' ball (0 : ℂ) 1)) ↔
      u ∈ frontier (φ '' ball (0 : ℂ) 1) := by
  rw [unit_mem_frontier_image_iff_mem_closure hφ hu, frontier, closure_closure, Set.mem_sdiff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hint ↦ ?_⟩⟩
  have hsub : closure (φ '' ball (0 : ℂ) 1) ⊆ closedBall (0 : ℂ) 1 := by
    refine closure_minimal ?_ isClosed_closedBall
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hφ.norm_apply_le_one hz)
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨ε, hε, hball⟩
  let w : ℂ := ((1 + ε / 2 : ℝ) : ℂ) * u
  have hw_ball : w ∈ ball u ε := by
    rw [mem_ball, dist_eq_norm]
    have hdiff : w - u = ((ε / 2 : ℝ) : ℂ) * u := by
      dsimp [w]
      push_cast
      ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu, mul_one]
    linarith
  have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hsub (hball hw_ball))
  have hw_norm : ‖w‖ = 1 + ε / 2 := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu, mul_one]
  linarith

/-- Quantitative norm-squared identity underlying the proof of Theorem 3.3
(`bddCO.tex:556-580`): for any $b, w \in \mathbb{C}$,
$$\|b\| \left(\|1 - \bar{b} w\|^2 - (1 - \|b\|)^2\right)
  = \|\|b\| w - b\|^2 + \|b\|^2 (1 - \|b\|) (1 - \|w\|^2).$$ -/
private theorem norm_mul_sq_one_sub_conj_mul_sub_sq (b w : ℂ) :
    ‖b‖ * (‖1 - starRingEnd ℂ b * w‖ ^ 2 - (1 - ‖b‖) ^ 2) =
      ‖(‖b‖ : ℂ) * w - b‖ ^ 2 + ‖b‖ ^ 2 * (1 - ‖b‖) * (1 - ‖w‖ ^ 2) := by
  have hb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h1 :
      ‖1 - starRingEnd ℂ b * w‖ ^ 2 =
        (1 - (b.re * w.re + b.im * w.im)) ^ 2 + (b.re * w.im - b.im * w.re) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  have h2 :
      ‖(‖b‖ : ℂ) * w - b‖ ^ 2 =
        (‖b‖ * w.re - b.re) ^ 2 + (‖b‖ * w.im - b.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [h1, h2, hw]
  calc ‖b‖ * (((1 - (b.re * w.re + b.im * w.im)) ^ 2 + (b.re * w.im - b.im * w.re) ^ 2) -
          (1 - ‖b‖) ^ 2)
      = ‖b‖ * (1 - 2 * (b.re * w.re + b.im * w.im) +
          (b.re ^ 2 + b.im ^ 2) * (w.re ^ 2 + w.im ^ 2) - (1 - ‖b‖) ^ 2) := by ring
    _ = ‖b‖ * (1 - 2 * (b.re * w.re + b.im * w.im) +
          ‖b‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) - (1 - ‖b‖) ^ 2) := by rw [← hb]
    _ = ‖b‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) - 2 * ‖b‖ * (b.re * w.re + b.im * w.im) +
          (b.re ^ 2 + b.im ^ 2) +
          ‖b‖ ^ 2 * (1 - ‖b‖) * (1 - (w.re ^ 2 + w.im ^ 2)) := by
        rw [← hb]
        ring
    _ = ((‖b‖ * w.re - b.re) ^ 2 + (‖b‖ * w.im - b.im) ^ 2) +
          ‖b‖ ^ 2 * (1 - ‖b‖) * (1 - (w.re ^ 2 + w.im ^ 2)) := by ring

/-- Closure characterization in the proof of Theorem 3.3 (`bddCO.tex:538-584`): for a self-map
$\varphi$ of $\mathbb{D}$ with $\varphi(0) \ne 0$, the new and classical norm estimates coincide
if and only if $\varphi(0) / \|\varphi(0)\| \in \overline{\varphi(\mathbb{D})}$. -/
theorem newNormEstimate_eq_classicalNormEstimate_iff_mem_closure
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 ≠ 0) :
    newNormEstimate φ = classicalNormEstimate φ ↔
      φ 0 / (‖φ 0‖ : ℂ) ∈ closure (φ '' ball (0 : ℂ) 1) := by
  let b : ℂ := φ 0
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hφ0
  have hb_lt : ‖b‖ < 1 := hφ.norm_zero_lt_one
  have hnum_pos : 0 < Real.sqrt (1 - ‖b‖ ^ 2) :=
    Real.sqrt_pos.mpr hφ.one_sub_norm_zero_sq_pos
  have hden_pos : 0 < 1 - ‖b‖ := hφ.one_sub_norm_zero_pos
  constructor
  · intro heq
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ‖b‖ * ε ^ 2 / 4
    have hδ_pos : 0 < δ := by positivity
    have hlt_sup :
        Real.sqrt (1 - ‖b‖ ^ 2) / (1 - ‖b‖ + δ) < newNormEstimate φ := by
      rw [heq, ← hφ.sqrt_one_sub_sq_div_eq_classicalNormEstimate]
      exact div_lt_div_of_pos_left hnum_pos hden_pos (by linarith)
    rw [newNormEstimate_def, discSupNorm_def] at hlt_sup
    rcases (lt_csSup_iff hφ.bddAbove_newNormEstimateFun
      (norm_image_ball_nonempty (newNormEstimateFun φ))).mp hlt_sup with ⟨_, ⟨z, hz, rfl⟩, hz_gt⟩
    dsimp at hz_gt
    rw [norm_newNormEstimateFun] at hz_gt
    have hden_z_pos : 0 < ‖1 - starRingEnd ℂ b * φ z‖ :=
      lt_of_lt_of_le hden_pos (hφ.one_sub_norm_zero_le_norm_one_sub_conj_mul hz)
    have hden_z_lt : ‖1 - starRingEnd ℂ b * φ z‖ < 1 - ‖b‖ + δ :=
      (div_lt_div_iff_of_pos_left hnum_pos (add_pos hden_pos hδ_pos) hden_z_pos).mp hz_gt
    have hden_z_le2 : ‖1 - starRingEnd ℂ b * φ z‖ ≤ 2 := by
      have h1 := norm_sub_le (1 : ℂ) (starRingEnd ℂ b * φ z)
      rw [norm_one, norm_mul, Complex.norm_conj] at h1
      nlinarith [hb_lt.le, hφ.norm_apply_le_one hz, norm_nonneg b, norm_nonneg (φ z)]
    have hid := norm_mul_sq_one_sub_conj_mul_sub_sq b (φ z)
    have hnonneg_rem : 0 ≤ ‖b‖ ^ 2 * (1 - ‖b‖) * (1 - ‖φ z‖ ^ 2) := by
      have h1 : ‖φ z‖ ^ 2 ≤ 1 := by
        nlinarith [hφ.norm_apply_le_one hz, norm_nonneg (φ z)]
      positivity
    have hbound_sq : ‖(‖b‖ : ℂ) * φ z - b‖ ^ 2 < (‖b‖ * ε) ^ 2 := by
      have hsum : ‖1 - starRingEnd ℂ b * φ z‖ + (1 - ‖b‖) < 4 := by linarith
      have hdiff : ‖1 - starRingEnd ℂ b * φ z‖ - (1 - ‖b‖) < δ := by linarith
      have hdiff_nonneg : 0 ≤ ‖1 - starRingEnd ℂ b * φ z‖ - (1 - ‖b‖) := by
        linarith [hφ.one_sub_norm_zero_le_norm_one_sub_conj_mul hz]
      have hprod : (‖1 - starRingEnd ℂ b * φ z‖ - (1 - ‖b‖)) *
          (‖1 - starRingEnd ℂ b * φ z‖ + (1 - ‖b‖)) < δ * 4 := by
        nlinarith
      have hd4 : ‖b‖ * (δ * 4) = (‖b‖ * ε) ^ 2 := by
        dsimp [δ]
        ring
      nlinarith
    have hbound_norm : ‖(‖b‖ : ℂ) * φ z - b‖ < ‖b‖ * ε := by
      nlinarith [norm_nonneg ((‖b‖ : ℂ) * φ z - b), mul_pos hb_pos hε]
    refine ⟨φ z, ⟨z, hz, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hscale :
        ‖b‖ * ‖b / (‖b‖ : ℂ) - φ z‖ = ‖(‖b‖ : ℂ) * φ z - b‖ := by
      have hbc : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
      calc ‖b‖ * ‖b / (‖b‖ : ℂ) - φ z‖
          = ‖(‖b‖ : ℂ) * (b / (‖b‖ : ℂ) - φ z)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
        _ = ‖b - (‖b‖ : ℂ) * φ z‖ := by
            congr 1
            rw [mul_sub, mul_div_cancel₀ b hbc]
        _ = ‖(‖b‖ : ℂ) * φ z - b‖ := norm_sub_rev _ _
    exact lt_of_mul_lt_mul_left (by rwa [hscale]) hb_pos.le
  · intro hmem
    refine le_antisymm hφ.newNormEstimate_le_classicalNormEstimate ?_
    rw [← hφ.sqrt_one_sub_sq_div_eq_classicalNormEstimate]
    by_contra hlt
    push Not at hlt
    have hpos_est : 0 < newNormEstimate φ :=
      lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr hφ.one_sub_norm_zero_sq_pos))
        hφ.inv_sqrt_one_sub_sq_le_newNormEstimate
    have hden_lt :
        1 - ‖b‖ < Real.sqrt (1 - ‖b‖ ^ 2) / newNormEstimate φ := by
      have h1 := (lt_div_iff₀ hden_pos).mp hlt
      exact (lt_div_iff₀ hpos_est).mpr (by linarith)
    let δ : ℝ := (Real.sqrt (1 - ‖b‖ ^ 2) / newNormEstimate φ - (1 - ‖b‖)) / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      linarith
    rcases Metric.mem_closure_iff.mp hmem δ hδ_pos with ⟨_, ⟨z, hz, rfl⟩, hz_dist⟩
    rw [dist_eq_norm] at hz_dist
    have hrew :
        1 - starRingEnd ℂ b * φ z =
          ((1 - ‖b‖ : ℝ) : ℂ) + starRingEnd ℂ b * (b / (‖b‖ : ℂ) - φ z) := by
      have hbc : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
      have hbb : starRingEnd ℂ b * (b / (‖b‖ : ℂ)) = (‖b‖ : ℂ) := by
        rw [mul_div_assoc', mul_comm, Complex.mul_conj', sq, mul_div_cancel_right₀ _ hbc]
      calc 1 - starRingEnd ℂ b * φ z
          = 1 - starRingEnd ℂ b * (b / (‖b‖ : ℂ)) +
              starRingEnd ℂ b * (b / (‖b‖ : ℂ) - φ z) := by ring
        _ = ((1 - ‖b‖ : ℝ) : ℂ) + starRingEnd ℂ b * (b / (‖b‖ : ℂ) - φ z) := by
            rw [hbb]
            push_cast
            ring
    have hden_z_lt : ‖1 - starRingEnd ℂ b * φ z‖ < 1 - ‖b‖ + δ := by
      rw [hrew]
      have hmul_le : ‖b‖ * ‖b / (‖b‖ : ℂ) - φ z‖ ≤ 1 * ‖b / (‖b‖ : ℂ) - φ z‖ :=
        mul_le_mul_of_nonneg_right hb_lt.le (norm_nonneg _)
      calc ‖((1 - ‖b‖ : ℝ) : ℂ) + starRingEnd ℂ b * (b / (‖b‖ : ℂ) - φ z)‖
          ≤ ‖((1 - ‖b‖ : ℝ) : ℂ)‖ + ‖starRingEnd ℂ b * (b / (‖b‖ : ℂ) - φ z)‖ :=
            norm_add_le _ _
        _ = (1 - ‖b‖) + ‖b‖ * ‖b / (‖b‖ : ℂ) - φ z‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hden_pos.le, norm_mul,
              Complex.norm_conj]
        _ ≤ (1 - ‖b‖) + 1 * ‖b / (‖b‖ : ℂ) - φ z‖ := by linarith
        _ < 1 - ‖b‖ + δ := by linarith
    have hden_z_pos : 0 < ‖1 - starRingEnd ℂ b * φ z‖ :=
      lt_of_lt_of_le hden_pos (hφ.one_sub_norm_zero_le_norm_one_sub_conj_mul hz)
    have hle_z : ‖newNormEstimateFun φ z‖ ≤ newNormEstimate φ := by
      rw [newNormEstimate_def]
      exact norm_le_discSupNorm hφ.bddAbove_newNormEstimateFun hz
    rw [norm_newNormEstimateFun, div_le_iff₀ hden_z_pos] at hle_z
    have hge_z :
        Real.sqrt (1 - ‖b‖ ^ 2) / newNormEstimate φ ≤ ‖1 - starRingEnd ℂ b * φ z‖ :=
      (div_le_iff₀ hpos_est).mpr (by linarith)
    dsimp [δ] at hden_z_lt
    linarith

/-- Theorem 3.3 (`bddCO.tex:523-536`): for any analytic self-map $\varphi$ of
$\mathbb{D}$,
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  = \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}$$
if and only if either $\varphi(0) = 0$ or
$\frac{\varphi(0)}{|\varphi(0)|} \in \partial(\varphi(\mathbb{D}))$. -/
theorem newNormEstimate_eq_classicalNormEstimate_iff_frontier
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    newNormEstimate φ = classicalNormEstimate φ ↔
      φ 0 = 0 ∨ φ 0 / (‖φ 0‖ : ℂ) ∈ frontier (φ '' ball (0 : ℂ) 1) := by
  by_cases hφ0 : φ 0 = 0
  · exact ⟨fun _ ↦ Or.inl hφ0,
      fun _ ↦ newNormEstimate_eq_classicalNormEstimate_of_map_zero hφ hφ0⟩
  · have hu : ‖φ 0 / (‖φ 0‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (φ 0)),
        div_self (norm_ne_zero_iff.mpr hφ0)]
    rw [unit_mem_frontier_image_iff_mem_closure hφ hu,
      newNormEstimate_eq_classicalNormEstimate_iff_mem_closure hφ hφ0]
    exact ⟨ Or.inr, fun h ↦ h.resolve_left hφ0⟩

/-- Theorem 1.2 (`bddCO.tex:157-166, 733, 804`): for any analytic self-map $\varphi$ of
$\mathbb{D}$, the new norm estimate equals the classical Littlewood estimate if and only if
either $\varphi(0) = 0$ or
$\frac{\varphi(0)}{|\varphi(0)|} \in \partial(\overline{\varphi(\mathbb{D})})$
(equivalent on $\partial\mathbb{D}$ to $\partial(\varphi(\mathbb{D}))$ stated at
`bddCO.tex:164`). -/
theorem newNormEstimate_eq_classicalNormEstimate_iff_frontier_closure
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    newNormEstimate φ = classicalNormEstimate φ ↔
      φ 0 = 0 ∨ φ 0 / (‖φ 0‖ : ℂ) ∈ frontier (closure (φ '' ball (0 : ℂ) 1)) := by
  by_cases hφ0 : φ 0 = 0
  · exact ⟨fun _ ↦ Or.inl hφ0,
      fun _ ↦ newNormEstimate_eq_classicalNormEstimate_of_map_zero hφ hφ0⟩
  · have hu : ‖φ 0 / (‖φ 0‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (φ 0)),
        div_self (norm_ne_zero_iff.mpr hφ0)]
    rw [unit_mem_frontier_closure_image_iff_mem_frontier hφ hu,
      ← newNormEstimate_eq_classicalNormEstimate_iff_frontier hφ]

/-- Contrapositive strict-inequality form of Theorem 3.3 (`bddCO.tex:523-536`): for any
analytic self-map $\varphi$ of $\mathbb{D}$,
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  < \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}$$
if and only if $\varphi(0) \ne 0$ and
$\frac{\varphi(0)}{|\varphi(0)|} \notin \partial(\varphi(\mathbb{D}))$. -/
theorem newNormEstimate_lt_classicalNormEstimate_iff_not_mem_frontier
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    newNormEstimate φ < classicalNormEstimate φ ↔
      φ 0 ≠ 0 ∧ φ 0 / (‖φ 0‖ : ℂ) ∉ frontier (φ '' ball (0 : ℂ) 1) := by
  rw [lt_iff_le_and_ne, and_iff_right hφ.newNormEstimate_le_classicalNormEstimate,
    ne_eq, newNormEstimate_eq_classicalNormEstimate_iff_frontier hφ, not_or]

/-- Closure form of the strict-inequality characterization (`bddCO.tex:523-536`): for any
analytic self-map $\varphi$ of $\mathbb{D}$,
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  < \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}$$
if and only if $\varphi(0) \ne 0$ and
$\frac{\varphi(0)}{|\varphi(0)|} \notin \overline{\varphi(\mathbb{D})}$. -/
theorem newNormEstimate_lt_classicalNormEstimate_iff_not_mem_closure
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    newNormEstimate φ < classicalNormEstimate φ ↔
      φ 0 ≠ 0 ∧ φ 0 / (‖φ 0‖ : ℂ) ∉ closure (φ '' ball (0 : ℂ) 1) := by
  rw [newNormEstimate_lt_classicalNormEstimate_iff_not_mem_frontier hφ]
  by_cases hφ0 : φ 0 = 0
  · simp [hφ0]
  · have hu : ‖φ 0 / (‖φ 0‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (φ 0)),
        div_self (norm_ne_zero_iff.mpr hφ0)]
    rw [unit_mem_frontier_image_iff_mem_closure hφ hu]

end Papers.arxiv_2509_14655
