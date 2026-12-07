module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lambert, David Simmons, Jiajie Zheng,
   "McMullen's game for equicontinuously-twisted badly approximable points in continued
   fractions and beta expansions", arXiv:2512.04236 (v1), https://arxiv.org/abs/2512.04236.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2512_04236.GameCommon
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Section 2.3: Continued-Fraction Cylinder Calculus and McMullen Strategy for System II

Continued-fraction cylinder calculus, derivative distortion, trichotomy, constant selection, and
stateful McMullen strategy for Section 2.3 (`secproof3`, `main-4.tex:509-685`) of
`arXiv:2512.04236v1` on System II (`x ↦ 1 / x mod 1`, `0 ↦ 0`) under standard Lean axioms:

- **Lemmas 3 and 4 (`sysII_expandii`, `sysII_bdii`, `main-4.tex:515-541`)**: differentiability,
  expansion `|deriv (GenContFract.gaussMap^[n]) x| ≥ (1 / ψ) * ψ ^ n` (`ψ > 2`), and distortion
  `1 / 4 ≤ |D_x T^n| / |D_y T^n| ≤ 4` on open `n`-th order cylinders (see
  `README.md`, `## Formalization Notes`).
- **Vertex-free interior balls (`subset_openCylinder_of_vertexFree_ball`)**: cylinder inclusion,
  interval images (`sysIIImageLeft`, `sysIIImageRight`), and continuant diameter bounds.
- **Trichotomy, constants, and Moore machine (`main-4.tex:355-361, 547-684`)**:
  `sysIIRightmostDenom`, `IsSysIITypeI`, `IsSysIITypeII`, `IsSysIITypeIII`, `sysII_trichotomy`,
  `SysIIConstants` (`exists_sysIIConstants`), and `sysIIStrategy`.
-/

public section

namespace Papers.arxiv_2512_04236

open Filter Function Metric Set Topology
open MetricSchmidtGame McMullenGame

/-! ### Golden-ratio expansion rate `ψ` and continuant lower bounds -/

/-- Squared golden ratio `ψ = ((1 + √5) / 2) ^ 2` governing expansion of `gaussMap^[n]`. -/
noncomputable def sysIIPsi : ℝ := ((1 + √5) / 2) ^ 2
theorem sysIIPsi_def : sysIIPsi = ((1 + √5) / 2) ^ 2 := by rfl
/-- `sysIIPsi` strictly exceeds `2`. -/
theorem two_lt_sysIIPsi : 2 < sysIIPsi := by
  have h2lt : (2 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [sysIIPsi_def]; nlinarith
theorem sysIIPsi_pos : 0 < sysIIPsi := by linarith [two_lt_sysIIPsi]
private lemma golden_ratio_sq : ((1 + √5) / 2 : ℝ) ^ 2 = (1 + √5) / 2 + 1 := by
  linear_combination (1 / 4 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))
private lemma golden_pow_le_cfDenSeq {a : ℕ → ℕ} :
    ∀ {n : ℕ}, 1 ≤ n → (∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) →
      ((1 + √5) / 2 : ℝ) ^ (n - 1) ≤ (GenContFract.cfDenSeq a n : ℝ) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn ha; rcases n with _ | _ | _ | k
    · omega
    · rw [show 0 + 1 = 1 from rfl, Nat.sub_self, pow_zero, GenContFract.cfDenSeq_one]
      exact_mod_cast ha 1 le_rfl le_rfl
    · rw [show 0 + 1 + 1 = 2 from rfl, show 2 - 1 = 1 from rfl, pow_one]
      have hq2 : 2 ≤ GenContFract.cfDenSeq a 2 := by
        rw [show (2 : ℕ) = 0 + 2 from rfl, GenContFract.cfDenSeq_add_two,
          GenContFract.cfDenSeq_one, GenContFract.cfDenSeq_zero]
        nlinarith [ha 1 le_rfl (by omega), ha 2 (by omega) le_rfl]
      linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num : (5 : ℝ) < 3 ^ 2),
        show (2 : ℝ) ≤ GenContFract.cfDenSeq a 2 by exact_mod_cast hq2]
    · rw [show k + 1 + 1 + 1 = k + 3 from rfl] at ha ⊢
      have ih1 := ih (k + 2) (by omega) (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      have ih0 := ih (k + 1) (by omega) (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      have hrec : GenContFract.cfDenSeq a (k + 1) + GenContFract.cfDenSeq a (k + 2) ≤
          GenContFract.cfDenSeq a (k + 3) := by
        rw [show k + 3 = (k + 1) + 2 from rfl, GenContFract.cfDenSeq_add_two a (k + 1), add_comm]
        exact Nat.add_le_add_right
          (Nat.le_mul_of_pos_left _ (ha ((k + 1) + 2) (by omega) le_rfl)) _
      calc ((1 + √5) / 2 : ℝ) ^ (k + 3 - 1)
          = ((1 + √5) / 2 : ℝ) ^ k + ((1 + √5) / 2 : ℝ) ^ (k + 1) := by
            rw [show k + 3 - 1 = k + 2 from rfl, pow_add, golden_ratio_sq, pow_succ]; ring
        _ ≤ (GenContFract.cfDenSeq a (k + 3) : ℝ) :=
            (add_le_add ih0 ih1).trans (by exact_mod_cast hrec)
/-- Golden-ratio lower bound `(1 / sysIIPsi) * sysIIPsi ^ n ≤ (cfDenSeq a n : ℝ) ^ 2`. -/
theorem sysIIPsi_pow_le_cfDenSeq_sq {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    (1 / sysIIPsi) * sysIIPsi ^ n ≤ (GenContFract.cfDenSeq a n : ℝ) ^ 2 := by
  have hpsi_pos := sysIIPsi_pos; cases n with
  | zero =>
    simp only [pow_zero, mul_one, GenContFract.cfDenSeq_zero, Nat.cast_one, one_pow]
    rw [div_le_one hpsi_pos]; linarith [two_lt_sysIIPsi]
  | succ k =>
    have hsq := pow_le_pow_left₀ (by positivity) (golden_pow_le_cfDenSeq (Nat.succ_pos k) ha) 2
    have hid : (1 / sysIIPsi) * sysIIPsi ^ (k + 1) = (((1 + √5) / 2 : ℝ) ^ k) ^ 2 := by
      rw [pow_succ', ← mul_assoc, one_div_mul_cancel hpsi_pos.ne', one_mul, sysIIPsi_def,
        ← pow_mul, mul_comm 2 k, pow_mul]
    rwa [hid]

/-! ### Exact calculus and chordal distortion of `gaussMap^[n]` on `openCylinder` -/

/-- Exact inverse and range of `gaussMap^[n]` on `openCylinder a n`. -/
theorem iterate_gaussMap_on_openCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {x : ℝ} (hx : x ∈ GenContFract.openCylinder a n) :
    0 < GenContFract.gaussMap^[n] x ∧ GenContFract.gaussMap^[n] x < 1 ∧
      GenContFract.cylinderParamEval a n (GenContFract.gaussMap^[n] x) = x := by
  rw [GenContFract.openCylinder_eq_image ha] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  have hgm := (GenContFract.cfDigit_eq_of_cylinderParamEval ha ht0.le ht1 (Or.inr (Or.inl ht0))).1
  exact ⟨by rwa [hgm], by rwa [hgm], congrArg (GenContFract.cylinderParamEval a n) hgm⟩
/-- Exact real derivative of `GenContFract.gaussMap^[n]` on `openCylinder a n`. -/
theorem hasDerivAt_iterate_gaussMap_on_openCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {x : ℝ} (hx : x ∈ GenContFract.openCylinder a n) :
    HasDerivAt (GenContFract.gaussMap^[n]) ((-1 : ℝ) ^ n * ((GenContFract.cfDenSeq a n : ℝ) +
      GenContFract.gaussMap^[n] x * (GenContFract.cfDenPrev a n : ℝ)) ^ 2) x := by
  let p : ℝ := (GenContFract.cfNumSeqInt 0 a n : ℝ)
  let p' : ℝ := (GenContFract.cfNumZeroPrev a n : ℝ)
  let q : ℝ := (GenContFract.cfDenSeq a n : ℝ); let q' : ℝ := (GenContFract.cfDenPrev a n : ℝ)
  have hcas : p' * q - p * q' = (-1 : ℝ) ^ n := by
    dsimp [p, p', q, q']; exact_mod_cast GenContFract.cfNumZeroPrev_mul_cfDenSeq_sub a n
  have hneg1_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hneg1_sq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have hrel_on : ∀ z ∈ GenContFract.openCylinder a n,
      (p' - z * q') * (q + GenContFract.gaussMap^[n] z * q') = (-1 : ℝ) ^ n ∧
        (z * q - p) / (p' - z * q') = GenContFract.gaussMap^[n] z := fun z hz ↦ by
    obtain ⟨ht0, _, hparam⟩ := iterate_gaussMap_on_openCylinder ha hz
    set t := GenContFract.gaussMap^[n] z
    have hden_t : 0 < q + t * q' := GenContFract.cylinderParamEval_den_pos ha ht0.le
    have hz_eq := (div_eq_iff hden_t.ne').mp (GenContFract.cylinderParamEval_def a n t ▸ hparam)
    have hprod : (p' - z * q') * (q + t * q') = (-1 : ℝ) ^ n := by
      linear_combination hcas + q' * hz_eq
    have hnum : (z * q - p) * (q + t * q') = t * (-1 : ℝ) ^ n := by
      linear_combination t * hcas - q * hz_eq
    have hden_z_ne : p' - z * q' ≠ 0 := fun h0 ↦ hneg1_ne (by rw [← hprod, h0, zero_mul])
    exact ⟨hprod, (div_eq_iff hden_z_ne).mpr <|
      mul_right_cancel₀ hden_t.ne' (by linear_combination hnum - t * hprod)⟩
  obtain ⟨hprod_x, _⟩ := hrel_on x hx
  have hden_x_ne : p' - x * q' ≠ 0 := fun h0 ↦ hneg1_ne (by rw [← hprod_x, h0, zero_mul])
  have hc : HasDerivAt (fun z : ℝ ↦ z * q - p) q x := by
    simpa using ((hasDerivAt_id x).mul_const q).sub_const p
  have hd : HasDerivAt (fun z : ℝ ↦ p' - z * q') (-q') x := by
    simpa [sub_eq_add_neg, mul_neg, add_comm] using
      (((hasDerivAt_id x).mul_const (-q')).add_const p')
  have hψ_deriv := hc.div hd hden_x_ne
  have hval : (q * (p' - x * q') - (x * q - p) * -q') / (p' - x * q') ^ 2 =
      (-1 : ℝ) ^ n * (q + GenContFract.gaussMap^[n] x * q') ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 hden_x_ne)]
    have hsq : (p' - x * q') ^ 2 * (q + GenContFract.gaussMap^[n] x * q') ^ 2 = 1 := by
      rw [← mul_pow, hprod_x, hneg1_sq]
    linear_combination hcas - (-1 : ℝ) ^ n * hsq
  rw [hval] at hψ_deriv
  exact hψ_deriv.congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem ((GenContFract.isOpen_openCylinder a n).mem_nhds hx)
      fun z hz ↦ (hrel_on z hz).2.symm
/-- Continuant bounds `q_n^2 ≤ |deriv (gaussMap^[n]) x| ≤ 4 * q_n^2` on `openCylinder a n`. -/
theorem abs_deriv_iterate_gaussMap_bounds {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {x : ℝ} (hx : x ∈ GenContFract.openCylinder a n) :
    DifferentiableAt ℝ (GenContFract.gaussMap^[n]) x ∧
      (GenContFract.cfDenSeq a n : ℝ) ^ 2 ≤ |deriv (GenContFract.gaussMap^[n]) x| ∧
      |deriv (GenContFract.gaussMap^[n]) x| ≤ 4 * (GenContFract.cfDenSeq a n : ℝ) ^ 2 := by
  have hd := hasDerivAt_iterate_gaussMap_on_openCylinder ha hx
  obtain ⟨ht0, ht1, _⟩ := iterate_gaussMap_on_openCylinder ha hx
  have hqp : (0 : ℝ) ≤ GenContFract.cfDenPrev a n := Nat.cast_nonneg _
  have hqle : (GenContFract.cfDenPrev a n : ℝ) ≤ GenContFract.cfDenSeq a n := by
    exact_mod_cast GenContFract.cfDenPrev_le_cfDenSeq ha
  set s : ℝ := (GenContFract.cfDenSeq a n : ℝ) +
    GenContFract.gaussMap^[n] x * (GenContFract.cfDenPrev a n : ℝ)
  have hs_lo : (GenContFract.cfDenSeq a n : ℝ) ≤ s := by
    dsimp [s]; linarith [mul_nonneg ht0.le hqp]
  have hs_hi : s ≤ 2 * (GenContFract.cfDenSeq a n : ℝ) := by dsimp [s]; nlinarith
  have habs : |deriv (GenContFract.gaussMap^[n]) x| = s ^ 2 := by
    rw [hd.deriv, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sq_nonneg s)]
  exact ⟨hd.differentiableAt, by rw [habs]; nlinarith, by rw [habs]; nlinarith⟩
/-- **Lemma 3 (`expandii`, cylinder form)**: on `openCylinder a n`, `gaussMap^[n]` is
differentiable and `|deriv (gaussMap^[n]) x| ≥ (1 / ψ) * ψ ^ n`. -/
theorem sysII_expandii_cylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {x : ℝ} (hx : x ∈ GenContFract.openCylinder a n) :
    DifferentiableAt ℝ (GenContFract.gaussMap^[n]) x ∧
      (1 / sysIIPsi) * sysIIPsi ^ n ≤ |deriv (GenContFract.gaussMap^[n]) x| := by
  obtain ⟨hdiff, hlo, _⟩ := abs_deriv_iterate_gaussMap_bounds ha hx
  exact ⟨hdiff, (sysIIPsi_pow_le_cfDenSeq_sq ha).trans hlo⟩
/-- **Lemma 3 (`expandii`)**: `∃ R > 0` (`R = 1 / ψ`) with `|deriv (gaussMap^[n]) x| ≥ R * ψ ^ n`
at every `x ∈ (0, 1)` free of jump discontinuities up to order `n`. -/
theorem sysII_expandii :
    ∃ R : ℝ, 0 < R ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ k, 1 ≤ k → k ≤ n → GenContFract.gaussMap^[k] x ≠ 0) →
      DifferentiableAt ℝ (GenContFract.gaussMap^[n]) x ∧
        R * sysIIPsi ^ n ≤ |deriv (GenContFract.gaussMap^[n]) x| := by
  refine ⟨1 / sysIIPsi, div_pos one_pos sysIIPsi_pos, fun {n} hn {x} hx hne ↦ ?_⟩
  have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ GenContFract.cfDigit x j := fun j hj1 hjn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [GenContFract.one_le_cfDigit_succ_iff hx_Ico m]
    cases m with
    | zero => exact hx.1
    | succ r =>
      exact lt_of_le_of_ne (GenContFract.iterate_gaussMap_mem_Ico hx_Ico (r + 1)).1
        (hne (r + 1) (Nat.succ_pos r) (by omega)).symm
  have ht_Ico := GenContFract.iterate_gaussMap_mem_Ico hx_Ico n
  refine sysII_expandii_cylinder ha (by
    rw [GenContFract.openCylinder_eq_image ha]
    refine ⟨GenContFract.gaussMap^[n] x,
      ⟨lt_of_le_of_ne ht_Ico.1 (hne n hn le_rfl).symm, ht_Ico.2⟩, ?_⟩
    rw [GenContFract.cylinderParamEval_eq_foldr ha ht_Ico.1,
      ← GenContFract.eq_foldr_gaussBranch_cfDigit hx_Ico n])
/-- **Lemma 4 (`bdii`)**: bounded distortion `1 / 4 ≤ |D_x T^n| / |D_y T^n| ≤ 4` on
`openCylinder a n`. -/
theorem sysII_bdii {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    {x y : ℝ} (hx : x ∈ GenContFract.openCylinder a n) (hy : y ∈ GenContFract.openCylinder a n) :
    1 / 4 ≤ |deriv (GenContFract.gaussMap^[n]) x| / |deriv (GenContFract.gaussMap^[n]) y| ∧
      |deriv (GenContFract.gaussMap^[n]) x| / |deriv (GenContFract.gaussMap^[n]) y| ≤ 4 := by
  obtain ⟨_, hx_lo, hx_hi⟩ := abs_deriv_iterate_gaussMap_bounds ha hx
  obtain ⟨_, hy_lo, hy_hi⟩ := abs_deriv_iterate_gaussMap_bounds ha hy
  have hq : (0 : ℝ) < GenContFract.cfDenSeq a n := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos ha)
  have hy_pos := lt_of_lt_of_le (sq_pos_of_pos hq) hy_lo
  exact ⟨(div_le_div_iff₀ (by norm_num) hy_pos).mpr (by linarith),
    (div_le_iff₀ hy_pos).mpr (by linarith)⟩
/-- Chordal bounds `q_m^2 * |y - x| ≤ |gaussMap^[m] y - gaussMap^[m] x| ≤ 4 * q_m^2 * |y - x|`
on `openCylinder a m`. -/
theorem abs_sub_iterate_gaussMap_bounds {a : ℕ → ℕ} {m : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j)
    {x y : ℝ} (hx : x ∈ GenContFract.openCylinder a m) (hy : y ∈ GenContFract.openCylinder a m) :
    (GenContFract.cfDenSeq a m : ℝ) ^ 2 * |y - x| ≤
        |GenContFract.gaussMap^[m] y - GenContFract.gaussMap^[m] x| ∧
      |GenContFract.gaussMap^[m] y - GenContFract.gaussMap^[m] x| ≤
        4 * (GenContFract.cfDenSeq a m : ℝ) ^ 2 * |y - x| := by
  obtain ⟨hs0, hs1, hxs⟩ := iterate_gaussMap_on_openCylinder ha hx
  obtain ⟨ht0, ht1, hyt⟩ := iterate_gaussMap_on_openCylinder ha hy
  set s := GenContFract.gaussMap^[m] x; set t := GenContFract.gaussMap^[m] y
  have hq : (0 : ℝ) < GenContFract.cfDenSeq a m := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ GenContFract.cfDenPrev a m := Nat.cast_nonneg _
  have hqle : (GenContFract.cfDenPrev a m : ℝ) ≤ GenContFract.cfDenSeq a m := by
    exact_mod_cast GenContFract.cfDenPrev_le_cfDenSeq ha
  have hsub := GenContFract.cylinderParamEval_sub ha hs0.le ht0.le; rw [hxs, hyt] at hsub
  set D : ℝ := ((GenContFract.cfDenSeq a m : ℝ) + t * (GenContFract.cfDenPrev a m : ℝ)) *
    ((GenContFract.cfDenSeq a m : ℝ) + s * (GenContFract.cfDenPrev a m : ℝ))
  have hD_lo : (GenContFract.cfDenSeq a m : ℝ) ^ 2 ≤ D := by
    dsimp [D]; nlinarith [mul_nonneg ht0.le hqp, mul_nonneg hs0.le hqp]
  have hD_hi : D ≤ 4 * (GenContFract.cfDenSeq a m : ℝ) ^ 2 := by
    dsimp [D]
    have h1 : (GenContFract.cfDenSeq a m : ℝ) + t * (GenContFract.cfDenPrev a m : ℝ) ≤
        2 * (GenContFract.cfDenSeq a m : ℝ) := by nlinarith
    have h2 : (GenContFract.cfDenSeq a m : ℝ) + s * (GenContFract.cfDenPrev a m : ℝ) ≤
        2 * (GenContFract.cfDenSeq a m : ℝ) := by nlinarith
    nlinarith [mul_nonneg ht0.le hqp, mul_nonneg hs0.le hqp]
  have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hq) hD_lo
  have hrel : D * |y - x| = |t - s| := by
    rw [hsub, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hD_pos,
      mul_div_cancel₀ _ hD_pos.ne']
  exact ⟨by nlinarith [abs_nonneg (y - x)], by nlinarith [abs_nonneg (y - x)]⟩
/-- Parity-determined strict monotonicity or antitonicity of `gaussMap^[m]` on `openCylinder`. -/
theorem strictMono_or_strictAnti_on_openCylinder {a : ℕ → ℕ} {m : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) {x y : ℝ}
    (hx : x ∈ GenContFract.openCylinder a m) (hy : y ∈ GenContFract.openCylinder a m)
    (hxy : x < y) :
    (Even m → GenContFract.gaussMap^[m] x < GenContFract.gaussMap^[m] y) ∧
      (Odd m → GenContFract.gaussMap^[m] y < GenContFract.gaussMap^[m] x) := by
  obtain ⟨hs0, _, hxs⟩ := iterate_gaussMap_on_openCylinder ha hx
  obtain ⟨ht0, _, hyt⟩ := iterate_gaussMap_on_openCylinder ha hy
  refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
  · by_contra hge; push Not at hge
    have hle := (GenContFract.strictMonoOn_cylinderParamEval_of_even ha he).monotoneOn
      ht0.le hs0.le hge
    rw [hxs, hyt] at hle; linarith
  · by_contra hge; push Not at hge
    have hle := (GenContFract.strictAntiOn_cylinderParamEval_of_odd ha ho).antitoneOn
      hs0.le ht0.le hge
    rw [hxs, hyt] at hle; linarith
private lemma mono_or_anti_on_openCylinder {a : ℕ → ℕ} {m : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) {x y : ℝ}
    (hx : x ∈ GenContFract.openCylinder a m) (hy : y ∈ GenContFract.openCylinder a m)
    (hxy : x ≤ y) :
    (Even m → GenContFract.gaussMap^[m] x ≤ GenContFract.gaussMap^[m] y) ∧
      (Odd m → GenContFract.gaussMap^[m] y ≤ GenContFract.gaussMap^[m] x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · exact ⟨fun he ↦ ((strictMono_or_strictAnti_on_openCylinder ha hx hy hlt).1 he).le,
      fun ho ↦ ((strictMono_or_strictAnti_on_openCylinder ha hx hy hlt).2 ho).le⟩

/-! ### Order-$n$ vertices and cylinder geometry on vertex-free interior balls -/

/-- Every order-`n` vertex of `systemIIMap` is also an order-`m` vertex for all `m ≥ n`. -/
theorem IsOrderVertex.mono_systemIIMap {n m : ℕ} (hnm : n ≤ m) {x : UnitInterval}
    (hx : IsOrderVertex systemIIMap n x) : IsOrderVertex systemIIMap m x := by
  rw [isOrderVertex_iff] at hx ⊢; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; clear hnm
  rw [Nat.add_comm n d, Function.iterate_add_apply, hx]
  induction d with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, systemIIMap_zero]
private lemma gaussMap_iterate_cylinderEndpoint_eq_zero :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {a : ℕ → ℕ}, (∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) →
      GenContFract.gaussMap^[m] (GenContFract.cylinderParamEval a m 0) = 0 ∧
        GenContFract.gaussMap^[m] (GenContFract.cylinderParamEval a m 1) = 0 := by
  intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
    intro a _
    rw [GenContFract.cylinderParamEval_one, GenContFract.cylinderParamEval_one,
      GenContFract.gaussBranch_eq_inv, GenContFract.gaussBranch_eq_inv, add_zero]
    have h2 : ((a 1 : ℝ) + 1)⁻¹ = ((a 1 + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rfl
    rw [Function.iterate_one, GenContFract.gaussMap_inv_natCast, h2,
      GenContFract.gaussMap_inv_natCast]; exact ⟨rfl, rfl⟩
  | succ r ih =>
    intro a ha
    have har : ∀ j, 1 ≤ j → j ≤ r + 1 → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
    have ha_last : 1 ≤ a (r + 2) := ha (r + 2) (by omega) le_rfl
    have ha_r : (1 : ℝ) ≤ (a (r + 2) : ℝ) := by exact_mod_cast ha_last
    rw [show r + 1 + 1 = (r + 1) + 1 from rfl,
      GenContFract.cylinderParamEval_succ a (r + 1) (by linarith : 0 < (a (r + 2) : ℝ) + 0),
      GenContFract.cylinderParamEval_succ a (r + 1) (by linarith : 0 < (a (r + 2) : ℝ) + 1),
      GenContFract.gaussBranch_eq_inv, GenContFract.gaussBranch_eq_inv, add_zero]
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ha_last with heq1 | hgt1
      · rw [← heq1, Nat.cast_one, inv_one, Function.iterate_succ_apply', (ih har).2,
          GenContFract.gaussMap_zero]
      · have hu0 : (0 : ℝ) < ((a (r + 2) : ℝ))⁻¹ := inv_pos.mpr (by linarith)
        have hu1 : ((a (r + 2) : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hgt1)
        rw [Function.iterate_succ_apply', (GenContFract.cfDigit_eq_of_cylinderParamEval har
          hu0.le hu1 (Or.inr (Or.inl hu0))).1, GenContFract.gaussMap_inv_natCast]
    · have hv0 : (0 : ℝ) < ((a (r + 2) : ℝ) + 1)⁻¹ := inv_pos.mpr (by linarith)
      have hv1 : ((a (r + 2) : ℝ) + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hcast : ((a (r + 2) : ℝ) + 1)⁻¹ = ((a (r + 2) + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rfl
      rw [Function.iterate_succ_apply', (GenContFract.cfDigit_eq_of_cylinderParamEval har
        hv0.le hv1 (Or.inr (Or.inl hv0))).1, hcast, GenContFract.gaussMap_inv_natCast]
/-- Every `IsInteriorBall P` free of order-`m` vertices lies inside
`GenContFract.openCylinder (GenContFract.cfDigit (P.center : ℝ)) m`. -/
theorem subset_openCylinder_of_vertexFree_ball {m : ℕ} {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z) :
    let a := GenContFract.cfDigit (P.center : ℝ)
    (∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) ∧
      (Subtype.val '' P.toSet : Set ℝ) ⊆ GenContFract.openCylinder a m := by
  intro a; obtain ⟨hPr, _, _⟩ := isInteriorBall_iff.mp hP
  have hc_mem : P.center ∈ P.toSet := ClosedBall.center_mem_toSet hPr.le
  have hc_Ioo := hP.coe_mem_Ioo hc_mem
  have hc_Ico : (P.center : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨hc_Ioo.1.le, hc_Ioo.2⟩
  have hc_ne0 : ∀ k ≤ m, GenContFract.gaussMap^[k] (P.center : ℝ) ≠ 0 := fun k hkm h0 ↦ by
    have hv_k : IsOrderVertex systemIIMap k P.center := by
      rw [isOrderVertex_iff, Subtype.ext_iff, coe_iterate_systemIIMap, coe_unitZero]; exact h0
    exact hfree P.center hc_mem (hv_k.mono_systemIIMap hkm)
  have ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j := fun j hj1 hjm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    exact (GenContFract.one_le_cfDigit_succ_iff hc_Ico k).mpr <|
      lt_of_le_of_ne (GenContFract.iterate_gaussMap_mem_Ico hc_Ico k).1 (hc_ne0 k (by omega)).symm
  refine ⟨ha, ?_⟩; cases m with
  | zero => rw [GenContFract.openCylinder_zero]; rintro _ ⟨x, hx, rfl⟩; exact hP.coe_mem_Ioo hx
  | succ k =>
    have hc_in_open : (P.center : ℝ) ∈ GenContFract.openCylinder a (k + 1) := by
      rw [GenContFract.openCylinder_eq_image ha]
      have ht_Ico := GenContFract.iterate_gaussMap_mem_Ico hc_Ico (k + 1)
      refine ⟨GenContFract.gaussMap^[k + 1] (P.center : ℝ),
        ⟨lt_of_le_of_ne ht_Ico.1 (hc_ne0 (k + 1) le_rfl).symm, ht_Ico.2⟩, ?_⟩
      rw [GenContFract.cylinderParamEval_eq_foldr ha ht_Ico.1,
        ← GenContFract.eq_foldr_gaussBranch_cfDigit hc_Ico (k + 1)]
    rw [GenContFract.openCylinder_def] at hc_in_open ⊢
    obtain ⟨h0_end, h1_end⟩ := gaussMap_iterate_cylinderEndpoint_eq_zero (Nat.succ_pos k) ha
    have hL_zero : GenContFract.gaussMap^[k + 1] (GenContFract.cylinderLeft a (k + 1)) = 0 := by
      rw [GenContFract.cylinderLeft_def]; split_ifs <;> assumption
    have hR_zero : GenContFract.gaussMap^[k + 1] (GenContFract.cylinderRight a (k + 1)) = 0 := by
      rw [GenContFract.cylinderRight_def]; split_ifs <;> assumption
    have hcl_Icc := GenContFract.closedCylinder_subset_Icc_zero_one ha
    have hLR_le := GenContFract.cylinderLeft_le_cylinderRight ha
    have hL_Icc := hcl_Icc (by rw [GenContFract.closedCylinder_def]; exact ⟨le_rfl, hLR_le⟩)
    have hR_Icc := hcl_Icc (by rw [GenContFract.closedCylinder_def]; exact ⟨hLR_le, le_rfl⟩)
    obtain ⟨hcL, hcR⟩ := mem_ball_toSet_iff.mp hc_mem
    have hL_lt_bL : GenContFract.cylinderLeft a (k + 1) < ballLeft P := by
      by_contra hge; push Not at hge
      exact hfree ⟨GenContFract.cylinderLeft a (k + 1), hL_Icc⟩
        (mem_ball_toSet_iff.mpr ⟨hge, hc_in_open.1.le.trans hcR⟩)
        (isOrderVertex_iff.mpr <| Subtype.ext <| by
          rw [coe_iterate_systemIIMap, coe_unitZero, hL_zero])
    have hbR_lt_R : ballRight P < GenContFract.cylinderRight a (k + 1) := by
      by_contra hle; push Not at hle
      exact hfree ⟨GenContFract.cylinderRight a (k + 1), hR_Icc⟩
        (mem_ball_toSet_iff.mpr ⟨hcL.trans hc_in_open.2.le, hle⟩)
        (isOrderVertex_iff.mpr <| Subtype.ext <| by
          rw [coe_iterate_systemIIMap, coe_unitZero, hR_zero])
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨hxL, hxR⟩ := mem_ball_toSet_iff.mp hx
    exact ⟨lt_of_lt_of_le hL_lt_bL hxL, lt_of_le_of_lt hxR hbR_lt_R⟩
/-- Left real endpoint of `systemIIMap^[m] '' P.toSet` on a vertex-free interior ball. -/
noncomputable def sysIIImageLeft (m : ℕ) (P : ClosedBall UnitInterval) : ℝ :=
  min (systemIIMap^[m] (clampToUnit (ballLeft P)) : ℝ)
      (systemIIMap^[m] (clampToUnit (ballRight P)) : ℝ)
theorem sysIIImageLeft_def (m : ℕ) (P : ClosedBall UnitInterval) :
    sysIIImageLeft m P = min (systemIIMap^[m] (clampToUnit (ballLeft P)) : ℝ)
      (systemIIMap^[m] (clampToUnit (ballRight P)) : ℝ) := by rfl
/-- Right real endpoint of `systemIIMap^[m] '' P.toSet` on a vertex-free interior ball. -/
noncomputable def sysIIImageRight (m : ℕ) (P : ClosedBall UnitInterval) : ℝ :=
  max (systemIIMap^[m] (clampToUnit (ballLeft P)) : ℝ)
      (systemIIMap^[m] (clampToUnit (ballRight P)) : ℝ)
theorem sysIIImageRight_def (m : ℕ) (P : ClosedBall UnitInterval) :
    sysIIImageRight m P = max (systemIIMap^[m] (clampToUnit (ballLeft P)) : ℝ)
      (systemIIMap^[m] (clampToUnit (ballRight P)) : ℝ) := by rfl
/-- Parity-aware endpoint values, `(0, 1)` bounds, and exact interval image of `P.toSet`. -/
theorem image_coe_iterate_systemIIMap {m : ℕ} {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z) :
    0 < sysIIImageLeft m P ∧ sysIIImageLeft m P < sysIIImageRight m P ∧
      sysIIImageRight m P < 1 ∧
      (Even m → sysIIImageLeft m P = (systemIIMap^[m] hP.leftUnit : ℝ) ∧
        sysIIImageRight m P = (systemIIMap^[m] hP.rightUnit : ℝ)) ∧
      (Odd m → sysIIImageLeft m P = (systemIIMap^[m] hP.rightUnit : ℝ) ∧
        sysIIImageRight m P = (systemIIMap^[m] hP.leftUnit : ℝ)) ∧
      (Subtype.val '' (systemIIMap^[m] '' P.toSet) : Set ℝ) =
        Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) := by
  obtain ⟨_, hPL, hPR⟩ := isInteriorBall_iff.mp hP
  obtain ⟨ha, hsub⟩ := subset_openCylinder_of_vertexFree_ball hP hfree
  set a := GenContFract.cfDigit (P.center : ℝ)
  have hclL : clampToUnit (ballLeft P) = hP.leftUnit := Subtype.ext <|
    (coe_clampToUnit_of_mem hPL.le (hP.ballLeft_lt_ballRight.trans hPR).le).trans
      hP.coe_leftUnit.symm
  have hclR : clampToUnit (ballRight P) = hP.rightUnit := Subtype.ext <|
    (coe_clampToUnit_of_mem (hPL.trans hP.ballLeft_lt_ballRight).le hPR.le).trans
      hP.coe_rightUnit.symm
  have hL_open := hsub ⟨hP.leftUnit, hP.leftUnit_mem, hP.coe_leftUnit⟩
  have hR_open := hsub ⟨hP.rightUnit, hP.rightUnit_mem, hP.coe_rightUnit⟩
  obtain ⟨hgmL0, hgmL1, hparamL⟩ := iterate_gaussMap_on_openCylinder ha hL_open
  obtain ⟨hgmR0, hgmR1, hparamR⟩ := iterate_gaussMap_on_openCylinder ha hR_open
  obtain ⟨he_lt, ho_lt⟩ := strictMono_or_strictAnti_on_openCylinder ha hL_open hR_open
    hP.ballLeft_lt_ballRight
  have hev_fn : Even m → sysIIImageLeft m P = (systemIIMap^[m] hP.leftUnit : ℝ) ∧
      sysIIImageRight m P = (systemIIMap^[m] hP.rightUnit : ℝ) := fun he ↦ by
    rw [sysIIImageLeft_def, sysIIImageRight_def, hclL, hclR]
    have hlt : (systemIIMap^[m] hP.leftUnit : ℝ) < (systemIIMap^[m] hP.rightUnit : ℝ) := by
      simpa [coe_iterate_systemIIMap] using he_lt he
    exact ⟨min_eq_left hlt.le, max_eq_right hlt.le⟩
  have hod_fn : Odd m → sysIIImageLeft m P = (systemIIMap^[m] hP.rightUnit : ℝ) ∧
      sysIIImageRight m P = (systemIIMap^[m] hP.leftUnit : ℝ) := fun ho ↦ by
    rw [sysIIImageLeft_def, sysIIImageRight_def, hclL, hclR]
    have hlt : (systemIIMap^[m] hP.rightUnit : ℝ) < (systemIIMap^[m] hP.leftUnit : ℝ) := by
      simpa [coe_iterate_systemIIMap] using ho_lt ho
    exact ⟨min_eq_right hlt.le, max_eq_left hlt.le⟩
  have hbounds : 0 < sysIIImageLeft m P ∧ sysIIImageLeft m P < sysIIImageRight m P ∧
      sysIIImageRight m P < 1 := by
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨h1, h2⟩ := hev_fn he; rw [h1, h2, coe_iterate_systemIIMap, coe_iterate_systemIIMap,
        hP.coe_leftUnit, hP.coe_rightUnit]; exact ⟨hgmL0, he_lt he, hgmR1⟩
    · obtain ⟨h1, h2⟩ := hod_fn ho; rw [h1, h2, coe_iterate_systemIIMap, coe_iterate_systemIIMap,
        hP.coe_leftUnit, hP.coe_rightUnit]; exact ⟨hgmR0, ho_lt ho, hgmL1⟩
  refine ⟨hbounds.1, hbounds.2.1, hbounds.2.2, hev_fn, hod_fn, ?_⟩
  ext y; simp only [Set.mem_image, Set.mem_Icc]; constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨hxL, hxR⟩ := mem_ball_toSet_iff.mp hx; have hx_open := hsub ⟨x, hx, rfl⟩
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨h1, h2⟩ := hev_fn he; rw [h1, h2]
      exact ⟨by simpa [coe_iterate_systemIIMap] using
        (mono_or_anti_on_openCylinder ha hL_open hx_open hxL).1 he,
        by simpa [coe_iterate_systemIIMap] using
          (mono_or_anti_on_openCylinder ha hx_open hR_open hxR).1 he⟩
    · obtain ⟨h1, h2⟩ := hod_fn ho; rw [h1, h2]
      exact ⟨by simpa [coe_iterate_systemIIMap] using
        (mono_or_anti_on_openCylinder ha hx_open hR_open hxR).2 ho,
        by simpa [coe_iterate_systemIIMap] using
          (mono_or_anti_on_openCylinder ha hL_open hx_open hxL).2 ho⟩
  · rintro ⟨hyL, hyR⟩
    have hy0 : 0 < y := lt_of_lt_of_le hbounds.1 hyL
    have hy1 : y < 1 := lt_of_le_of_lt hyR hbounds.2.2
    let xval := GenContFract.cylinderParamEval a m y
    have hx_btwn : ballLeft P ≤ xval ∧ xval ≤ ballRight P := by
      rcases Nat.even_or_odd m with he | ho
      · obtain ⟨h1, h2⟩ := hev_fn he
        rw [h1, coe_iterate_systemIIMap, hP.coe_leftUnit] at hyL
        rw [h2, coe_iterate_systemIIMap, hP.coe_rightUnit] at hyR
        have hm := (GenContFract.strictMonoOn_cylinderParamEval_of_even ha he).monotoneOn
        exact ⟨hparamL ▸ hm hgmL0.le hy0.le hyL, hparamR ▸ hm hy0.le hgmR0.le hyR⟩
      · obtain ⟨h1, h2⟩ := hod_fn ho
        rw [h1, coe_iterate_systemIIMap, hP.coe_rightUnit] at hyL
        rw [h2, coe_iterate_systemIIMap, hP.coe_leftUnit] at hyR
        have hm := (GenContFract.strictAntiOn_cylinderParamEval_of_odd ha ho).antitoneOn
        exact ⟨hparamL ▸ hm hy0.le hgmL0.le hyR, hparamR ▸ hm hgmR0.le hy0.le hyL⟩
    let x : UnitInterval := ⟨xval, hPL.le.trans hx_btwn.1, hx_btwn.2.trans hPR.le⟩
    refine ⟨systemIIMap^[m] x, ⟨x, mem_ball_toSet_iff.mpr hx_btwn, rfl⟩, ?_⟩
    rw [coe_iterate_systemIIMap]
    exact (GenContFract.cfDigit_eq_of_cylinderParamEval ha hy0.le hy1 (Or.inr (Or.inl hy0))).1

/-- Exact diameter `Metric.diam (systemIIMap^[m] '' P.toSet)` and continuant bounds
`q_m^2 * (2 * P.radius) ≤ diam ≤ 4 * q_m^2 * (2 * P.radius)`. -/
theorem diam_image_iterate_systemIIMap {m : ℕ} {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z) :
    let q := (GenContFract.cfDenSeq (GenContFract.cfDigit (P.center : ℝ)) m : ℝ)
    Metric.diam (systemIIMap^[m] '' P.toSet) = sysIIImageRight m P - sysIIImageLeft m P ∧
      q ^ 2 * (2 * P.radius) ≤ sysIIImageRight m P - sysIIImageLeft m P ∧
      sysIIImageRight m P - sysIIImageLeft m P ≤ 4 * q ^ 2 * (2 * P.radius) := by
  intro q; obtain ⟨_, hlt, _, hev, hod, himg⟩ := image_coe_iterate_systemIIMap hP hfree
  obtain ⟨ha, hsub⟩ := subset_openCylinder_of_vertexFree_ball hP hfree
  have hiso : Isometry (Subtype.val : UnitInterval → ℝ) := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hdiam : Metric.diam (systemIIMap^[m] '' P.toSet) =
      sysIIImageRight m P - sysIIImageLeft m P := by
    rw [← hiso.diam_image, himg, Real.diam_Icc hlt.le]
  obtain ⟨hlo, hhi⟩ := abs_sub_iterate_gaussMap_bounds ha
    (hsub ⟨hP.leftUnit, hP.leftUnit_mem, hP.coe_leftUnit⟩)
    (hsub ⟨hP.rightUnit, hP.rightUnit_mem, hP.coe_rightUnit⟩)
  have hdiff_x : |ballRight P - ballLeft P| = 2 * P.radius := by
    rw [ballRight_sub_ballLeft, abs_of_pos (by linarith [hP.isPosBall.radius_pos])]
  have hdiff_y : |GenContFract.gaussMap^[m] (ballRight P) -
      GenContFract.gaussMap^[m] (ballLeft P)| = sysIIImageRight m P - sysIIImageLeft m P := by
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨h1, h2⟩ := hev he; rw [coe_iterate_systemIIMap, hP.coe_leftUnit] at h1
      rw [coe_iterate_systemIIMap, hP.coe_rightUnit] at h2
      rw [← h1, ← h2, abs_of_pos (sub_pos.mpr hlt)]
    · obtain ⟨h1, h2⟩ := hod ho; rw [coe_iterate_systemIIMap, hP.coe_rightUnit] at h1
      rw [coe_iterate_systemIIMap, hP.coe_leftUnit] at h2
      rw [← h1, ← h2, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
  rw [hdiff_x, hdiff_y] at hlo hhi; exact ⟨hdiam, hlo, hhi⟩

/-- Clamp point `z ∈ P.toSet` for `systemIIMap^[m]` on an order-`m` vertex-free interior ball. -/
noncomputable def sysIIClampPoint (m : ℕ) (P : ClosedBall UnitInterval)
    (y : UnitInterval) : UnitInterval := by
  classical
  exact if h : ∃ z ∈ P.toSet,
      (systemIIMap^[m] z : ℝ) = max (sysIIImageLeft m P) (min (sysIIImageRight m P) (y : ℝ))
    then h.choose else P.center
theorem sysIIClampPoint_def (m : ℕ) (P : ClosedBall UnitInterval) (y : UnitInterval) :
    sysIIClampPoint m P y = (by
      classical
      exact if h : ∃ z ∈ P.toSet,
          (systemIIMap^[m] z : ℝ) = max (sysIIImageLeft m P) (min (sysIIImageRight m P) (y : ℝ))
        then h.choose else P.center) := by rfl

/-! ### Order-`(m + 1)` reciprocals, `sysIIRightmostDenom`, and Statement 1 trichotomy -/

/-- On `(0, 1)`, `gaussMap y = 0` iff `y = 1 / k` for some integer `k ≥ 2`. -/
theorem gaussMap_eq_zero_iff_exists_inv_nat {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    GenContFract.gaussMap y = 0 ↔ ∃ k : ℕ, 2 ≤ k ∧ y = 1 / (k : ℝ) := by
  constructor
  · intro h0; rw [GenContFract.gaussMap_eq_fract_inv, Int.fract_eq_iff] at h0
    obtain ⟨_, _, k, hk⟩ := h0; have hinv_eq : y⁻¹ = (k : ℝ) := by linarith
    have hk_gt1 : 1 < k := by exact_mod_cast (hinv_eq ▸ (one_lt_inv₀ hy0).mpr hy1 : (1 : ℝ) < k)
    have hkn : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    exact ⟨k.toNat, by omega, by rw [hkn, ← hinv_eq, one_div, inv_inv]⟩
  · rintro ⟨k, _, rfl⟩; rw [one_div, GenContFract.gaussMap_inv_natCast]
/-- On an order-`m` vertex-free `IsInteriorBall P`, `z ∈ P.toSet` is an order-`(m + 1)` vertex iff
`(systemIIMap^[m] z : ℝ) = 1 / k` (`2 ≤ k`), and `systemIIMap^[m]` is injective on `P.toSet`. -/
theorem isOrderVertex_succ_iff_on_vertexFree_ball {m : ℕ} {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z) :
    Set.InjOn (systemIIMap^[m]) P.toSet ∧
      (∀ z ∈ P.toSet, IsOrderVertex systemIIMap (m + 1) z ↔
        ∃ k : ℕ, 2 ≤ k ∧ (systemIIMap^[m] z : ℝ) = 1 / (k : ℝ)) ∧
      ((∃ z ∈ P.toSet, IsOrderVertex systemIIMap (m + 1) z) ↔
        ∃ k : ℕ, 2 ≤ k ∧ 1 / (k : ℝ) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P)) := by
  obtain ⟨ha, hsub⟩ := subset_openCylinder_of_vertexFree_ball hP hfree
  obtain ⟨hu0, _, hv1, _, _, himg⟩ := image_coe_iterate_systemIIMap hP hfree
  have hinj : Set.InjOn (systemIIMap^[m]) P.toSet := fun x hx y hy hxy ↦ by
    obtain ⟨_, _, hpx⟩ := iterate_gaussMap_on_openCylinder ha (hsub ⟨x, hx, rfl⟩)
    obtain ⟨_, _, hpy⟩ := iterate_gaussMap_on_openCylinder ha (hsub ⟨y, hy, rfl⟩)
    have hgm_eq : GenContFract.gaussMap^[m] (x : ℝ) = GenContFract.gaussMap^[m] (y : ℝ) := by
      simpa [coe_iterate_systemIIMap] using congrArg Subtype.val hxy
    exact Subtype.ext (by rw [← hpx, ← hpy, hgm_eq])
  have hv_iff : ∀ z ∈ P.toSet, IsOrderVertex systemIIMap (m + 1) z ↔
      ∃ k : ℕ, 2 ≤ k ∧ (systemIIMap^[m] z : ℝ) = 1 / (k : ℝ) := fun z hz ↦ by
    have hz_Icc : (systemIIMap^[m] z : ℝ) ∈
        Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) := by
      rw [← himg]; exact ⟨systemIIMap^[m] z, ⟨z, hz, rfl⟩, rfl⟩
    rw [isOrderVertex_iff, Function.iterate_succ_apply', Subtype.ext_iff, coe_systemIIMap,
      coe_unitZero, gaussMap_eq_zero_iff_exists_inv_nat (lt_of_lt_of_le hu0 hz_Icc.1)
        (lt_of_le_of_lt hz_Icc.2 hv1)]
  refine ⟨hinj, hv_iff, ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, hv⟩; obtain ⟨k, hk2, hk_eq⟩ := (hv_iff z hz).mp hv
    exact ⟨k, hk2, by rw [← hk_eq, ← himg]; exact ⟨systemIIMap^[m] z, ⟨z, hz, rfl⟩, rfl⟩⟩
  · rintro ⟨k, hk2, hk_mem⟩; rw [← himg] at hk_mem; obtain ⟨_, ⟨z, hz, rfl⟩, hz_eq⟩ := hk_mem
    exact ⟨z, hz, (hv_iff z hz).mpr ⟨k, hk2, hz_eq⟩⟩
/-- Denominator `N^{(n)} ≥ 2` of the rightmost order-`1` vertex `1 / N^{(n)}` in `[u, v]`. -/
noncomputable def sysIIRightmostDenom (m : ℕ) (P : ClosedBall UnitInterval) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 2 ≤ k ∧ 1 / (k : ℝ) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P)
    then Nat.find h else 2
/-- Specification of `N := sysIIRightmostDenom m P` when `P` has an order-`(m + 1)` vertex. -/
theorem sysIIRightmostDenom_spec {m : ℕ} {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P) (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z)
    (hex : ∃ z ∈ P.toSet, IsOrderVertex systemIIMap (m + 1) z) :
    let N := sysIIRightmostDenom m P
    2 ≤ N ∧ 1 / (N : ℝ) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) ∧
      (∀ k : ℕ, 2 ≤ k → 1 / (k : ℝ) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) →
        N ≤ k) ∧
      sysIIImageRight m P < 1 / ((N : ℝ) - 1) ∧ sysIIImageRight m P < 2 / (N : ℝ) := by
  classical
  intro N; obtain ⟨_, _, hv1, _, _, _⟩ := image_coe_iterate_systemIIMap hP hfree
  have hex_k := (isOrderVertex_succ_iff_on_vertexFree_ball hP hfree).2.2.mp hex
  have hN_eq : N = Nat.find hex_k := by
    dsimp only [N, sysIIRightmostDenom]; rw [dite_eq_left_of_eq_true (eq_true hex_k)]
  obtain ⟨hN2, hN_mem⟩ := hN_eq ▸ Nat.find_spec hex_k
  have hmin : ∀ k : ℕ, 2 ≤ k →
      1 / (k : ℝ) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) → N ≤ k := fun k hk2 hkm ↦
    hN_eq ▸ Nat.find_min' hex_k ⟨hk2, hkm⟩
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hv_lt_pred : sysIIImageRight m P < 1 / ((N : ℝ) - 1) := by
    rcases eq_or_lt_of_le hN2 with hN_two | hN_gt2
    · rw [← hN_two]; norm_num; exact hv1
    · have hnot : 1 / ((N - 1 : ℕ) : ℝ) ∉ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) :=
        fun hmem ↦ by have := hmin (N - 1) (by omega) hmem; omega
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hnot
      have hlt_inv := one_div_lt_one_div_of_lt (by linarith) (by linarith : (N : ℝ) - 1 < N)
      by_contra hge; push Not at hge; exact hnot ⟨hN_mem.1.trans hlt_inv.le, hge⟩
  exact ⟨hN2, hN_mem, hmin, hv_lt_pred,
    hv_lt_pred.trans_le ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))⟩
/-- Level `m` (`0`-indexed, `n = m + 1`) is **Type I** in System II. -/
def IsSysIITypeI (m : ℕ) (P : ClosedBall UnitInterval) : Prop :=
  ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap (m + 1) z
@[simp] theorem isSysIITypeI_iff {m : ℕ} {P : ClosedBall UnitInterval} :
    IsSysIITypeI m P ↔ ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap (m + 1) z := .rfl
/-- Level `m` (`n = m + 1`) is **Type II** in System II. -/
def IsSysIITypeII (β : ℝ) (m : ℕ) (P : ClosedBall UnitInterval) : Prop :=
  (∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z) ∧
    (∃! z : UnitInterval, z ∈ P.toSet ∧ IsOrderVertex systemIIMap (m + 1) z) ∧
    Metric.diam (systemIIMap^[m] '' P.toSet) < β ^ 2 / (4 * (sysIIRightmostDenom m P : ℝ) ^ 2)
@[simp] theorem isSysIITypeII_iff {β : ℝ} {m : ℕ} {P : ClosedBall UnitInterval} :
    IsSysIITypeII β m P ↔
      (∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z) ∧
        (∃! z : UnitInterval, z ∈ P.toSet ∧ IsOrderVertex systemIIMap (m + 1) z) ∧
        Metric.diam (systemIIMap^[m] '' P.toSet) <
          β ^ 2 / (4 * (sysIIRightmostDenom m P : ℝ) ^ 2) := .rfl
/-- Level `m` (`n = m + 1`) is **Type III** in System II. -/
def IsSysIITypeIII (β : ℝ) (m : ℕ) (P : ClosedBall UnitInterval) : Prop :=
  (∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z) ∧
    (∃ z ∈ P.toSet, IsOrderVertex systemIIMap (m + 1) z) ∧
    β ^ 2 / (4 * (sysIIRightmostDenom m P : ℝ) ^ 2) ≤ Metric.diam (systemIIMap^[m] '' P.toSet)
@[simp] theorem isSysIITypeIII_iff {β : ℝ} {m : ℕ} {P : ClosedBall UnitInterval} :
    IsSysIITypeIII β m P ↔
      (∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z) ∧
        (∃ z ∈ P.toSet, IsOrderVertex systemIIMap (m + 1) z) ∧
        β ^ 2 / (4 * (sysIIRightmostDenom m P : ℝ) ^ 2) ≤
          Metric.diam (systemIIMap^[m] '' P.toSet) := .rfl
/-- **Statement 1 (`sysII_trichotomy`)**: for `0 < β < 1 / 3`, every order-`m` vertex-free
`IsInteriorBall P` belongs to Type I, Type II, or Type III. -/
theorem sysII_trichotomy {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {m : ℕ}
    {P : ClosedBall UnitInterval} (hP : IsInteriorBall P)
    (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap m z) :
    IsSysIITypeI m P ∨ IsSysIITypeII β m P ∨ IsSysIITypeIII β m P := by
  by_cases hex : ∃ z ∈ P.toSet, IsOrderVertex systemIIMap (m + 1) z
  · set N := sysIIRightmostDenom m P
    by_cases hdiam : β ^ 2 / (4 * (N : ℝ) ^ 2) ≤ Metric.diam (systemIIMap^[m] '' P.toSet)
    · exact Or.inr (Or.inr ⟨hfree, hex, hdiam⟩)
    · push Not at hdiam; obtain ⟨z₀, hz₀_mem, hz₀_v⟩ := hex
      obtain ⟨hN2, hN_mem, hN_min, _, _⟩ := sysIIRightmostDenom_spec hP hfree ⟨z₀, hz₀_mem, hz₀_v⟩
      obtain ⟨hinj, hv_iff, _⟩ := isOrderVertex_succ_iff_on_vertexFree_ball hP hfree
      obtain ⟨hd_eq, _, _⟩ := diam_image_iterate_systemIIMap hP hfree
      obtain ⟨_, _, _, _, _, himg⟩ := image_coe_iterate_systemIIMap hP hfree
      refine Or.inr (Or.inl ⟨hfree, ⟨z₀, ⟨hz₀_mem, hz₀_v⟩, fun z ⟨hz_mem, hz_v⟩ ↦ ?_⟩, hdiam⟩)
      by_contra hne
      obtain ⟨kz, hkz2, hkz_eq⟩ := (hv_iff z hz_mem).mp hz_v
      obtain ⟨kz₀, hkz₀2, hkz₀_eq⟩ := (hv_iff z₀ hz₀_mem).mp hz₀_v
      have hkz_ne : kz ≠ kz₀ := fun heq ↦ hne <| hinj hz_mem hz₀_mem <|
        Subtype.ext (by rw [hkz_eq, hkz₀_eq, heq])
      have hmem_z : 1 / (kz : ℝ) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) := by
        rw [← hkz_eq, ← himg]; exact ⟨systemIIMap^[m] z, ⟨z, hz_mem, rfl⟩, rfl⟩
      have hmem_z₀ : 1 / (kz₀ : ℝ) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) := by
        rw [← hkz₀_eq, ← himg]; exact ⟨systemIIMap^[m] z₀, ⟨z₀, hz₀_mem, rfl⟩, rfl⟩
      obtain ⟨K, hNK, hK_mem⟩ : ∃ K : ℕ, N + 1 ≤ K ∧
          1 / (K : ℝ) ∈ Set.Icc (sysIIImageLeft m P) (sysIIImageRight m P) := by
        have := hN_min kz hkz2 hmem_z; have := hN_min kz₀ hkz₀2 hmem_z₀
        exact if heN : kz = N then ⟨kz₀, by omega, hmem_z₀⟩ else ⟨kz, by omega, hmem_z⟩
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hKr : (N : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hNK
      have hinv_le : 1 / (K : ℝ) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by linarith) hKr
      have hdiff : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
        field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) + 1 ≠ 0 by linarith]; ring
      have h3N2 : 1 / (3 * (N : ℝ) ^ 2) ≤ 1 / ((N : ℝ) * ((N : ℝ) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hβ_lt : β ^ 2 / (4 * (N : ℝ) ^ 2) < 1 / (3 * (N : ℝ) ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show β ^ 2 < 1 / 9 by nlinarith, sq_pos_of_pos (show (0 : ℝ) < N by linarith)]
      rw [hd_eq] at hdiam; linarith [hK_mem.1, hN_mem.2]
  · push Not at hex; exact Or.inl hex

/-- Explicit branch formula for `GenContFract.gaussMap` on a reciprocal-free subinterval. -/
theorem gaussMap_on_reciprocalFree_Icc {u v : ℝ} (hu0 : 0 < u) (huv : u < v) (hv1 : v < 1)
    (hfree : ∀ k : ℕ, 2 ≤ k → 1 / (k : ℝ) ∉ Set.Icc u v) : let k₀ := ⌊v⁻¹⌋₊
    1 ≤ k₀ ∧ 1 / ((k₀ : ℝ) + 1) < u ∧ v < 1 / (k₀ : ℝ) ∧
      ∀ y ∈ Set.Icc u v, GenContFract.gaussMap y = 1 / y - (k₀ : ℝ) := by
  intro k₀; have hv0 : 0 < v := hu0.trans huv; have hk₀_ge1 : 1 ≤ k₀ :=
    Nat.le_floor (by exact_mod_cast ((one_lt_inv₀ hv0).mpr hv1).le : ((1 : ℕ) : ℝ) ≤ v⁻¹)
  have hv_lt : v < 1 / (k₀ : ℝ) := lt_of_le_of_ne
    (one_div (k₀ : ℝ) ▸ (le_inv_comm₀ (by exact_mod_cast hk₀_ge1) hv0).mp
      (Nat.floor_le (inv_nonneg.mpr hv0.le))) fun heq ↦ by
    rcases eq_or_lt_of_le hk₀_ge1 with hk1 | hk2
    · rw [← hk1, Nat.cast_one, div_one] at heq; linarith
    · exact hfree k₀ hk2 ⟨huv.le.trans_eq heq, heq.ge⟩
  have hu_gt : 1 / ((k₀ : ℝ) + 1) < u := by
    have hinv_lt_v : 1 / ((k₀ : ℝ) + 1) < v := one_div ((k₀ : ℝ) + 1) ▸
      (inv_lt_comm₀ (by positivity : (0 : ℝ) < k₀ + 1) hv0).mpr (Nat.lt_floor_add_one v⁻¹)
    by_contra hle; push Not at hle
    exact hfree (k₀ + 1) (by omega) ⟨by push_cast; exact hle, by push_cast; exact hinv_lt_v.le⟩
  refine ⟨hk₀_ge1, hu_gt, hv_lt, fun y hy ↦ ?_⟩
  have hy_Ioo : y ∈ Set.Ioo (1 / (((k₀ : ℤ) : ℝ) + 1)) (1 / ((k₀ : ℤ) : ℝ)) := by
    rw [Int.cast_natCast]; exact ⟨lt_of_lt_of_le hu_gt hy.1, lt_of_le_of_lt hy.2 hv_lt⟩
  rw [GenContFract.gaussMap_def, (GenContFract.genGaussMap_eq_on_Ioo one_pos
    (by exact_mod_cast hk₀_ge1) hy_Ioo).2, Int.cast_natCast]

/-- Exact image endpoints and diameter `(v - u) / (u * v)` at an order-`(m + 1)` vertex-free
interior ball `Q`. -/
theorem diam_succ_eq_div_mul_on_vertexFree_ball {m : ℕ} {Q : ClosedBall UnitInterval}
    (hQ : IsInteriorBall Q) (hfree1 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap (m + 1) z) :
    let u := sysIIImageLeft m Q; let v := sysIIImageRight m Q; let k₀ := ⌊v⁻¹⌋₊
    sysIIImageLeft (m + 1) Q = 1 / v - (k₀ : ℝ) ∧ sysIIImageRight (m + 1) Q = 1 / u - (k₀ : ℝ) ∧
      Metric.diam (systemIIMap^[m + 1] '' Q.toSet) = (v - u) / (u * v) := by
  intro u v k₀; have hfree0 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap m z :=
    fun z hz hv ↦ hfree1 z hz (hv.mono_systemIIMap (Nat.le_succ m))
  obtain ⟨hu0, huv, hv1, hev0, hod0, _⟩ := image_coe_iterate_systemIIMap hQ hfree0
  obtain ⟨_, _, _, hev1, hod1, _⟩ := image_coe_iterate_systemIIMap hQ hfree1
  obtain ⟨_, _, _, hgm_eq⟩ := gaussMap_on_reciprocalFree_Icc hu0 huv hv1 fun k hk2 hm ↦
    let ⟨z, hz, hv⟩ := (isOrderVertex_succ_iff_on_vertexFree_ball hQ hfree0).2.2.mpr ⟨k, hk2, hm⟩
    hfree1 z hz hv
  have hstep (z : UnitInterval) (hz : (systemIIMap^[m] z : ℝ) ∈ Set.Icc u v) :
      (systemIIMap^[m + 1] z : ℝ) = 1 / (systemIIMap^[m] z : ℝ) - (k₀ : ℝ) := by
    rw [Function.iterate_succ_apply', coe_systemIIMap]; exact hgm_eq _ hz
  have hends : sysIIImageLeft (m + 1) Q = 1 / v - (k₀ : ℝ) ∧
      sysIIImageRight (m + 1) Q = 1 / u - (k₀ : ℝ) := by
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨hL0, hR0⟩ := hev0 he; obtain ⟨hL1, hR1⟩ := hod1 (Even.add_one he)
      exact ⟨by rw [hL1, hstep _ (hR0 ▸ ⟨huv.le, le_rfl⟩), ← hR0],
        by rw [hR1, hstep _ (hL0 ▸ ⟨le_rfl, huv.le⟩), ← hL0]⟩
    · obtain ⟨hL0, hR0⟩ := hod0 ho; obtain ⟨hL1, hR1⟩ := hev1 (Odd.add_one ho)
      exact ⟨by rw [hL1, hstep _ (hR0 ▸ ⟨huv.le, le_rfl⟩), ← hR0],
        by rw [hR1, hstep _ (hL0 ▸ ⟨le_rfl, huv.le⟩), ← hL0]⟩
  refine ⟨hends.1, hends.2, ?_⟩; rw [(diam_image_iterate_systemIIMap hQ hfree1).1,
    hends.1, hends.2, eq_div_iff (mul_ne_zero hu0.ne' (hu0.trans huv).ne')]
  linear_combination v * (mul_one_div_cancel hu0.ne') -
    u * (mul_one_div_cancel (hu0.trans huv).ne')

/-- Expansion across a Type-II level: if `P` is a Type-II interior ball for `β ∈ (0, 1 / 3)`
and `Q ⊆ P` is a positive-radius ball with `β * P.radius ≤ Q.radius` free of order-`(m + 1)`
vertices, then `β * diam (systemIIMap^[m] '' P.toSet) ≤ diam (systemIIMap^[m + 1] '' Q.toSet)`.
-/
theorem diam_succ_ge_beta_mul_of_typeII {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {m : ℕ}
    {P Q : ClosedBall UnitInterval} (hP : IsInteriorBall P) (hQpos : IsPosBall Q)
    (hsub : Q.toSet ⊆ P.toSet) (hQrad : β * P.radius ≤ Q.radius)
    (hII : IsSysIITypeII β m P) (hfreeQ1 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap (m + 1) z) :
    β * Metric.diam (systemIIMap^[m] '' P.toSet) ≤
      Metric.diam (systemIIMap^[m + 1] '' Q.toSet) := by
  obtain ⟨hQ, _, _, _⟩ := hP.of_subset hQpos hsub
  obtain ⟨hfree_m, ⟨v₀, hv₀, _⟩, hd_lt⟩ := isSysIITypeII_iff.mp hII
  have hfreeQ0 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap m z :=
    fun z hz hv ↦ hfreeQ1 z hz (hv.mono_systemIIMap (Nat.le_succ m))
  obtain ⟨hu, huv, _, hevP, hodP, himgP⟩ := image_coe_iterate_systemIIMap hP hfree_m
  obtain ⟨hu', huv', _, hevQ, hodQ, himgQ⟩ := image_coe_iterate_systemIIMap hQ hfreeQ0
  set u := sysIIImageLeft m P; set v := sysIIImageRight m P
  set u' := sysIIImageLeft m Q; set v' := sysIIImageRight m Q
  have hIcc : Set.Icc u' v' ⊆ Set.Icc u v := himgQ ▸ himgP ▸ Set.image_mono (Set.image_mono hsub)
  have hu_le : u ≤ u' := (hIcc ⟨le_rfl, huv'.le⟩).1
  have hv_le : v' ≤ v := (hIcc ⟨huv'.le, le_rfl⟩).2
  obtain ⟨hN2, hN_mem, _, _, _⟩ := sysIIRightmostDenom_spec hP hfree_m ⟨v₀, hv₀⟩
  set N := sysIIRightmostDenom m P
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  obtain ⟨hdP, _, _⟩ := diam_image_iterate_systemIIMap hP hfree_m
  rw [hdP] at hd_lt
  have hβ2 : β ^ 2 < 1 / 9 := by nlinarith
  have hN2_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hvu_lt : v - u < 1 / 144 := hd_lt.trans <|
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
  have h1N : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN_ge2
  have hv'_lt_73 : v' < 73 / 144 := by linarith [hN_mem.1]
  let a := GenContFract.cfDigit (P.center : ℝ)
  obtain ⟨ha, hsubP⟩ := subset_openCylinder_of_vertexFree_ball hP hfree_m
  let q : ℝ := (GenContFract.cfDenSeq a m : ℝ)
  let q' : ℝ := (GenContFract.cfDenPrev a m : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos ha)
  have hqp_nn : 0 ≤ q' := Nat.cast_nonneg _
  have hqp_le : q' ≤ q := by dsimp [q, q', a]; exact_mod_cast GenContFract.cfDenPrev_le_cfDenSeq ha
  have hrad_formula : ∀ {R : ClosedBall UnitInterval} (hR : IsInteriorBall R),
      R.toSet ⊆ P.toSet →
      (Even m → sysIIImageLeft m R = (systemIIMap^[m] hR.leftUnit : ℝ) ∧
        sysIIImageRight m R = (systemIIMap^[m] hR.rightUnit : ℝ)) →
      (Odd m → sysIIImageLeft m R = (systemIIMap^[m] hR.rightUnit : ℝ) ∧
        sysIIImageRight m R = (systemIIMap^[m] hR.leftUnit : ℝ)) →
      0 < sysIIImageLeft m R → sysIIImageLeft m R < sysIIImageRight m R →
      2 * R.radius = (sysIIImageRight m R - sysIIImageLeft m R) /
        ((q + sysIIImageRight m R * q') * (q + sysIIImageLeft m R * q')) := by
    intro R hR hRP hevR hodR huR huvR
    obtain ⟨_, _, hpL⟩ := iterate_gaussMap_on_openCylinder ha
      (hsubP ⟨hR.leftUnit, hRP hR.leftUnit_mem, hR.coe_leftUnit⟩)
    obtain ⟨_, _, hpR⟩ := iterate_gaussMap_on_openCylinder ha
      (hsubP ⟨hR.rightUnit, hRP hR.rightUnit_mem, hR.coe_rightUnit⟩)
    simp only [coe_iterate_systemIIMap, hR.coe_leftUnit, hR.coe_rightUnit] at hevR hodR
    rw [← ballRight_sub_ballLeft R, ← hpR, ← hpL]
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨hL, hR'⟩ := hevR he
      rw [← hL, ← hR', GenContFract.cylinderParamEval_sub ha huR.le (huR.trans huvR).le,
        he.neg_one_pow, one_mul]
    · obtain ⟨hL, hR'⟩ := hodR ho
      have hsub_ev := GenContFract.cylinderParamEval_sub ha (huR.trans huvR).le huR.le
      rw [ho.neg_one_pow, neg_one_mul] at hsub_ev
      rw [← hL, ← hR', hsub_ev, neg_sub]
      dsimp only [q, q', a]
      have hden_ne1 : (GenContFract.cfDenSeq (GenContFract.cfDigit ↑P.center) m : ℝ) +
          sysIIImageLeft m R * (GenContFract.cfDenPrev (GenContFract.cfDigit ↑P.center) m : ℝ) ≠
          0 := (add_pos_of_pos_of_nonneg hq_pos (mul_nonneg huR.le hqp_nn)).ne'
      have hden_ne2 : (GenContFract.cfDenSeq (GenContFract.cfDigit ↑P.center) m : ℝ) +
          sysIIImageRight m R * (GenContFract.cfDenPrev (GenContFract.cfDigit ↑P.center) m : ℝ) ≠
          0 := (add_pos_of_pos_of_nonneg hq_pos (mul_nonneg (huR.trans huvR).le hqp_nn)).ne'
      field_simp [hden_ne1, hden_ne2]
  have hradP := hrad_formula hP Set.Subset.rfl hevP hodP hu huv
  have hradQ := hrad_formula hQ hsub hevQ hodQ hu' huv'
  have hqu_pos : 0 < q + u * q' := add_pos_of_pos_of_nonneg hq_pos (mul_nonneg hu.le hqp_nn)
  have hqv_pos : 0 < q + v * q' :=
    add_pos_of_pos_of_nonneg hq_pos (mul_nonneg (hu.trans huv).le hqp_nn)
  have hqu'_pos : 0 < q + u' * q' := add_pos_of_pos_of_nonneg hq_pos (mul_nonneg hu'.le hqp_nn)
  have hqv'_pos : 0 < q + v' * q' :=
    add_pos_of_pos_of_nonneg hq_pos (mul_nonneg (hu'.trans huv').le hqp_nn)
  have hqu_le : q + u * q' ≤ q + u' * q' := by
    linarith [mul_le_mul_of_nonneg_right hu_le hqp_nn]
  have hqv_le : q + v * q' ≤ (145 / 144) * (q + v' * q') := by
    have hvv' : (v - v') * q' ≤ (1 / 144) * q :=
      (mul_le_mul_of_nonneg_right (by linarith : v - v' ≤ 1 / 144) hqp_nn).trans
        (mul_le_mul_of_nonneg_left hqp_le (by norm_num))
    linarith [mul_nonneg (hu'.trans huv').le hqp_nn]
  have hden_le : (q + u * q') * (q + v * q') ≤ (145 / 144) * ((q + u' * q') * (q + v' * q')) :=
    (mul_le_mul hqu_le hqv_le hqv_pos.le hqu'_pos.le).trans_eq (by ring)
  have hv'u'_ge : (144 / 145) * β * (v - u) ≤ v' - u' := by
    have h2Qrad : β * (2 * P.radius) ≤ 2 * Q.radius := by linarith
    rw [hradP, hradQ] at h2Qrad
    have h1 := mul_le_mul_of_nonneg_left h2Qrad (mul_pos hqv'_pos hqu'_pos).le
    rw [mul_div_cancel₀ _ (mul_pos hqv'_pos hqu'_pos).ne'] at h1
    have h2 : β * (v - u) * ((q + u' * q') * (q + v' * q')) ≤
        (v' - u') * ((q + u * q') * (q + v * q')) := by
      have hid : ((q + v' * q') * (q + u' * q')) * (β * ((v - u) /
          ((q + v * q') * (q + u * q')))) =
          (β * (v - u) * ((q + u' * q') * (q + v' * q'))) /
            ((q + u * q') * (q + v * q')) := by ring
      rw [hid, div_le_iff₀ (mul_pos hqu_pos hqv_pos)] at h1
      linarith
    have h3 : (144 / 145) * β * (v - u) * ((q + u * q') * (q + v * q')) ≤
        (v' - u') * ((q + u * q') * (q + v * q')) := by
      calc (144 / 145) * β * (v - u) * ((q + u * q') * (q + v * q'))
          ≤ (144 / 145) * β * (v - u) * ((145 / 144) * ((q + u' * q') * (q + v' * q'))) :=
            mul_le_mul_of_nonneg_left hden_le (mul_nonneg (mul_nonneg (by norm_num) hβ0.le)
              (sub_pos.mpr huv).le)
        _ = β * (v - u) * ((q + u' * q') * (q + v' * q')) := by ring
        _ ≤ (v' - u') * ((q + u * q') * (q + v * q')) := h2
    exact le_of_mul_le_mul_right h3 (mul_pos hqu_pos hqv_pos)
  rw [hdP, (diam_succ_eq_div_mul_on_vertexFree_ball hQ hfreeQ1).2.2,
    le_div_iff₀ (mul_pos hu' (hu'.trans huv'))]
  have huv'_prod : u' * v' ≤ (73 / 144) ^ 2 := by
    calc u' * v' ≤ (73 / 144) * (73 / 144) :=
          mul_le_mul (huv'.trans hv'_lt_73).le hv'_lt_73.le (hu'.trans huv').le (by norm_num)
      _ = (73 / 144) ^ 2 := by ring
  calc β * (v - u) * (u' * v')
      ≤ β * (v - u) * (73 / 144) ^ 2 :=
        mul_le_mul_of_nonneg_left huv'_prod (mul_nonneg hβ0.le (sub_pos.mpr huv).le)
    _ ≤ (144 / 145) * β * (v - u) := by
        rw [show (144 / 145) * β * (v - u) = β * (v - u) * (144 / 145) by ring]
        exact mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg hβ0.le (sub_pos.mpr huv).le)
    _ ≤ v' - u' := hv'u'_ge

/-! ### System II constant selection (`SysIIConstants`) -/

/-- Constant pair `(ρ, k)` for System II with `λ = 2 ^ k` (`K = k + 1` halving rounds). -/
structure SysIIConstants (β d₀ : ℝ) where
  /-- Positive lower diameter scale `ρ > 0`. -/
  rho : ℝ
  /-- Exponent `k : ℕ` setting `lam = 2 ^ k`. -/
  expK : ℕ
  rho_pos : 0 < rho
  rho_le_d0 : rho ≤ d₀
  proj_bound : rho ≤ β ^ (expK + 6) / 16384
  expand_bound : 4 < β * ((1 / sysIIPsi) * sysIIPsi ^ (2 ^ expK - 1)) * rho
/-- Existence of valid System II constants `(ρ, k)` for every `β > 0` and `d₀ > 0`. -/
theorem exists_sysIIConstants {β d₀ : ℝ} (hβ : 0 < β) (hd₀ : 0 < d₀) :
    Nonempty (SysIIConstants β d₀) := by
  have hpsi2 : (2 : ℝ) ≤ sysIIPsi := two_lt_sysIIPsi.le; have hpsi_pos := sysIIPsi_pos
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 / β ≤ (2 : ℝ) ^ M := by
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / β)
    exact ⟨N, hN.trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)⟩
  let C₀ : ℝ := max (131072 * sysIIPsi / β ^ 7) (8 * sysIIPsi / (β * d₀))
  obtain ⟨D, hD⟩ : ∃ D : ℕ, C₀ < (2 : ℝ) ^ D := by
    obtain ⟨N, hN⟩ := exists_nat_gt C₀
    exact ⟨N, hN.trans_le (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)⟩
  have hquad2 : ∀ m : ℕ, m * (m + 1) + 2 ≤ 2 ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ j ih =>
      have hj2 : 2 * (j + 1) ≤ 2 ^ (j + 1) := by
        have := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j)); rw [pow_succ]; omega
      calc (j + 1) * (j + 1 + 1) + 2 = (j * (j + 1) + 2) + 2 * (j + 1) := by ring
        _ ≤ 2 ^ (j + 1) + 2 ^ (j + 1) := Nat.add_le_add ih hj2
        _ = 2 ^ (j + 1 + 1) := by rw [pow_succ]; ring
  let m₀ : ℕ := 2 * M + D + 4; let k : ℕ := m₀ + 1
  have hk : M * k + D ≤ 2 ^ k - 1 := by
    have hmul : 2 * (M * (m₀ + 1) + D + 1) ≤ m₀ * (m₀ + 1) + 2 := by dsimp [m₀]; nlinarith
    have h2 : M * k + D + 1 ≤ 2 ^ k := by dsimp [k]; have := hmul.trans (hquad2 m₀); omega
    omega
  set ρ : ℝ := min d₀ (β ^ (k + 6) / 16384)
  refine ⟨⟨ρ, k, lt_min hd₀ (by positivity), min_le_left _ _, min_le_right _ _, ?_⟩⟩
  have hpow2 : (2 : ℝ) ^ (M * k + D) ≤ sysIIPsi ^ (2 ^ k - 1) :=
    (pow_le_pow_right₀ (by norm_num) hk).trans (pow_le_pow_left₀ (by norm_num) hpsi2 _)
  rcases le_total d₀ (β ^ (k + 6) / 16384) with hle | hle
  · rw [show ρ = d₀ from min_eq_left hle]
    have h2 : 8 * sysIIPsi / (β * d₀) < sysIIPsi ^ (2 ^ k - 1) :=
      ((le_max_right _ _).trans_lt hD).trans_le <|
        (le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ (M * k))).trans
          (pow_add (2 : ℝ) (M * k) D ▸ hpow2)
    have hmul := (div_lt_iff₀ (mul_pos hβ hd₀)).mp h2
    have hrew : β * ((1 / sysIIPsi) * sysIIPsi ^ (2 ^ k - 1)) * d₀ =
        (sysIIPsi ^ (2 ^ k - 1) * (β * d₀)) / sysIIPsi := by ring
    rw [hrew, lt_div_iff₀ hpsi_pos]; linarith
  · rw [show ρ = β ^ (k + 6) / 16384 from min_eq_right hle]
    have hMk : (1 / β) ^ k ≤ (2 : ℝ) ^ (M * k) := pow_mul (2 : ℝ) M k ▸
      pow_le_pow_left₀ (by positivity) hM k
    have hβk_pos : 0 < β ^ k := pow_pos hβ k; have hβ7_pos : 0 < β ^ 7 := pow_pos hβ 7
    have h1 : 1 ≤ β ^ k * (2 : ℝ) ^ (M * k) := by
      rw [one_div, inv_pow] at hMk; exact (inv_le_iff_one_le_mul₀' hβk_pos).mp hMk
    have h2 : 131072 * sysIIPsi < β ^ 7 * (2 : ℝ) ^ D := by
      have := (div_lt_iff₀ hβ7_pos).mp ((le_max_left _ _).trans_lt hD); linarith
    have hprod : 131072 * sysIIPsi < (β ^ k * β ^ 7) * sysIIPsi ^ (2 ^ k - 1) := by
      calc 131072 * sysIIPsi = 1 * (131072 * sysIIPsi) := (one_mul _).symm
        _ < (β ^ k * (2 : ℝ) ^ (M * k)) * (β ^ 7 * (2 : ℝ) ^ D) :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 h2 (by positivity)
              (mul_pos hβk_pos (by positivity))
        _ = (β ^ k * β ^ 7) * (2 : ℝ) ^ (M * k + D) := by rw [pow_add 2 (M * k) D]; ring
        _ ≤ (β ^ k * β ^ 7) * sysIIPsi ^ (2 ^ k - 1) :=
            mul_le_mul_of_nonneg_left hpow2 (mul_pos hβk_pos hβ7_pos).le
    have hrew : β * ((1 / sysIIPsi) * sysIIPsi ^ (2 ^ k - 1)) * (β ^ (k + 6) / 16384) =
        ((β ^ k * β ^ 7) * sysIIPsi ^ (2 ^ k - 1)) / (16384 * sysIIPsi) := by ring
    rw [hrew, lt_div_iff₀ (by positivity)]; linarith

/-! ### Stateful Moore-machine controller for System II -/

/-- Endpoint of `P` mapped to `sysIIImageLeft m P` under `systemIIMap^[m]`. -/
def sysIILeftPreimageEndpoint (m : ℕ) (P : ClosedBall UnitInterval) : UnitInterval :=
  if Even m then clampToUnit (ballLeft P) else clampToUnit (ballRight P)
theorem sysIILeftPreimageEndpoint_def (m : ℕ) (P : ClosedBall UnitInterval) :
    sysIILeftPreimageEndpoint m P =
      if Even m then clampToUnit (ballLeft P) else clampToUnit (ballRight P) := by rfl
/-- Image-diameter shrink threshold `(β ^ 3 / 256) / N ^ 2` for Case III Sub-phase IIIa. -/
noncomputable def sysIIThreshold (β : ℝ) (N : ℕ) : ℝ := (β ^ 3 / 256) / (N : ℝ) ^ 2
theorem sysIIThreshold_def (β : ℝ) (N : ℕ) :
    sysIIThreshold β N = (β ^ 3 / 256) / (N : ℝ) ^ 2 := by rfl
/-- Controller phase of Alice's System II Moore machine. -/
inductive SysIIPhase where
  /-- Round 0: remove `unitZero`. -/
  | trimZero : SysIIPhase
  /-- Round 1: remove `unitOne`. -/
  | trimOne : SysIIPhase
  /-- Start of game round at level `m` (fast-forwarding past all Type-I levels). -/
  | atLevelStart : SysIIPhase
  /-- Inside Case III Sub-phase IIIa, followed on exit by clearing the remaining vertex. -/
  | caseIIIShrink (targets : Finset UnitInterval) (rightDenom : ℕ) : SysIIPhase
/-- Full machine state for System II. -/
structure SysIIState (β : ℝ) where
  /-- Current sub-phase. -/
  phase : SysIIPhase
  /-- Current active `0`-indexed level `m`. -/
  level : ℕ
  /-- Parameter `ρ > 0` (set upon observing `B 2`). -/
  rho : ℝ
  /-- Exponent `k` with `λ = 2 ^ k` (set upon observing `B 2`). -/
  expK : ℕ
  /-- Recorded starting balls `B_start j` for `j ≤ level`. -/
  hist : ℕ → ClosedBall UnitInterval
/-- Extending history `hist` constantly by `P` across a fast-forwarded block `[m, m']`. -/
def sysIIExtendHist (hist : ℕ → ClosedBall UnitInterval) (m : ℕ)
    (P : ClosedBall UnitInterval) (j : ℕ) : ClosedBall UnitInterval :=
  if j < m then hist j else P
theorem sysIIExtendHist_def (hist : ℕ → ClosedBall UnitInterval) (m : ℕ)
    (P : ClosedBall UnitInterval) (j : ℕ) :
    sysIIExtendHist hist m P j = if j < m then hist j else P := by rfl
/-- Smallest `m' ≥ m` where `P` contains an order-`(m' + 1)` vertex of `systemIIMap`. -/
noncomputable def nextSysIINonTypeILevel (m : ℕ) (P : ClosedBall UnitInterval) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, ∃ z ∈ P.toSet, IsOrderVertex systemIIMap (m + d + 1) z
    then m + Nat.find h else m
theorem nextSysIINonTypeILevel_def (m : ℕ) (P : ClosedBall UnitInterval) :
    nextSysIINonTypeILevel m P = (by
      classical
      exact if h : ∃ d : ℕ, ∃ z ∈ P.toSet, IsOrderVertex systemIIMap (m + d + 1) z
        then m + Nat.find h else m) := by rfl
/-- Choose an order-`k` vertex of `systemIIMap` in `P.toSet` if one exists, else `P.center`. -/
noncomputable def pickSysIIOrderVertexOrCenter (k : ℕ) (P : ClosedBall UnitInterval) :
    UnitInterval := by
  classical
  exact if h : ∃ z ∈ P.toSet, IsOrderVertex systemIIMap k z then h.choose else P.center
theorem pickSysIIOrderVertexOrCenter_def (k : ℕ) (P : ClosedBall UnitInterval) :
    pickSysIIOrderVertexOrCenter k P = (by
      classical
      exact if h : ∃ z ∈ P.toSet, IsOrderVertex systemIIMap k z then h.choose else P.center) := by
  rfl
/-- Build the Case III target `Finset` of size `≤ 2 ^ expK` over `[m + 1 - 2 ^ expK, m]`. -/
noncomputable def buildSysIITargets (f : ℕ → UnitInterval → UnitInterval)
    (hist : ℕ → ClosedBall UnitInterval) (m expK : ℕ) : Finset UnitInterval := by
  classical
  exact (Finset.Icc (m + 1 - 2 ^ expK) m).image
    (fun j ↦ sysIIClampPoint j (hist j) (f j (hist j).center))
theorem buildSysIITargets_def (f : ℕ → UnitInterval → UnitInterval)
    (hist : ℕ → ClosedBall UnitInterval) (m expK : ℕ) :
    buildSysIITargets f hist m expK = (by
      classical
      exact (Finset.Icc (m + 1 - 2 ^ expK) m).image
        (fun j ↦ sysIIClampPoint j (hist j) (f j (hist j).center))) := by rfl
/-- Canonical `(ρ, expK)` pair chosen at `B 2` (`0 < P.radius`). -/
noncomputable def chooseSysIIRhoExpK (β : ℝ) (hβ : 0 < β) (P : ClosedBall UnitInterval) : ℝ × ℕ :=
  if hp : 0 < P.radius then
    let p := Classical.choice (exists_sysIIConstants hβ (show 0 < 2 * P.radius by linarith))
    (p.rho, p.expK)
  else (1, 0)
theorem chooseSysIIRhoExpK_of_pos {β : ℝ} (hβ : 0 < β) {P : ClosedBall UnitInterval}
    (hp : 0 < P.radius) :
    ∃ p : SysIIConstants β (2 * P.radius), chooseSysIIRhoExpK β hβ P = (p.rho, p.expK) := by
  refine ⟨Classical.choice (exists_sysIIConstants hβ (by linarith)), ?_⟩
  dsimp only [chooseSysIIRhoExpK]; rw [dite_eq_left_of_eq_true (eq_true hp)]
/-- Single-round transition function for System II's Moore machine (`0 < β < 1 / 3`). -/
noncomputable def sysIIStep (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hβ : 0 < β) (s : SysIIState β) (P : ClosedBall UnitInterval) :
    UnitInterval × SysIIState β := by
  classical
  exact match s.phase with
  | .trimZero => (unitZero, { s with phase := .trimOne })
  | .trimOne => (unitOne, { s with phase := .atLevelStart, level := 0 })
  | .atLevelStart =>
    let rk := chooseSysIIRhoExpK β hβ P
    let rho := if s.level = 0 then rk.1 else s.rho
    let expK := if s.level = 0 then rk.2 else s.expK
    let m' := nextSysIINonTypeILevel s.level P; let hist' := sysIIExtendHist s.hist s.level P
    let N := sysIIRightmostDenom m' P
    if sysIIImageRight m' P - sysIIImageLeft m' P < β ^ 2 / (4 * (N : ℝ) ^ 2) then
      (pickSysIIOrderVertexOrCenter (m' + 1) P, ⟨.atLevelStart, m' + 1, rho, expK, hist'⟩)
    else
      (sysIILeftPreimageEndpoint m' P,
        ⟨.caseIIIShrink (buildSysIITargets f hist' m' expK) N, m', rho, expK, hist'⟩)
  | .caseIIIShrink F N =>
    let active := activeTargets β P F
    if ¬ (sysIIImageRight s.level P - sysIIImageLeft s.level P < sysIIThreshold β N ∧
        active = ∅) then
      (if active.Nonempty then finsetMedian P.center active else P.center,
        ⟨.caseIIIShrink F N, s.level, s.rho, s.expK, s.hist⟩)
    else
      (pickSysIIOrderVertexOrCenter (s.level + 1) P,
        ⟨.atLevelStart, s.level + 1, s.rho, s.expK, s.hist⟩)
@[simp] theorem sysIIStep_trimZero (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hβ : 0 < β) (lv : ℕ) (rh : ℝ) (ek : ℕ) (hi : ℕ → ClosedBall UnitInterval)
    (P : ClosedBall UnitInterval) :
    sysIIStep β f hβ ⟨.trimZero, lv, rh, ek, hi⟩ P =
      (unitZero, ⟨.trimOne, lv, rh, ek, hi⟩) := by rfl
@[simp] theorem sysIIStep_trimOne (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hβ : 0 < β) (lv : ℕ) (rh : ℝ) (ek : ℕ) (hi : ℕ → ClosedBall UnitInterval)
    (P : ClosedBall UnitInterval) :
    sysIIStep β f hβ ⟨.trimOne, lv, rh, ek, hi⟩ P =
      (unitOne, ⟨.atLevelStart, 0, rh, ek, hi⟩) := by rfl
theorem sysIIStep_atLevelStart (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hβ : 0 < β) (lv : ℕ) (rh : ℝ) (ek : ℕ) (hi : ℕ → ClosedBall UnitInterval)
    (P : ClosedBall UnitInterval) :
    sysIIStep β f hβ ⟨.atLevelStart, lv, rh, ek, hi⟩ P = (by
      classical
      exact
        let rk := chooseSysIIRhoExpK β hβ P
        let rho := if lv = 0 then rk.1 else rh
        let expK := if lv = 0 then rk.2 else ek
        let m' := nextSysIINonTypeILevel lv P; let hist' := sysIIExtendHist hi lv P
        let N := sysIIRightmostDenom m' P
        if sysIIImageRight m' P - sysIIImageLeft m' P < β ^ 2 / (4 * (N : ℝ) ^ 2) then
          (pickSysIIOrderVertexOrCenter (m' + 1) P, ⟨.atLevelStart, m' + 1, rho, expK, hist'⟩)
        else
          (sysIILeftPreimageEndpoint m' P,
            ⟨.caseIIIShrink (buildSysIITargets f hist' m' expK) N, m', rho, expK, hist'⟩)) := by
  rfl
theorem sysIIStep_caseIIIShrink (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hβ : 0 < β) (F : Finset UnitInterval) (N : ℕ) (lv : ℕ) (rh : ℝ) (ek : ℕ)
    (hi : ℕ → ClosedBall UnitInterval) (P : ClosedBall UnitInterval) :
    sysIIStep β f hβ ⟨.caseIIIShrink F N, lv, rh, ek, hi⟩ P = (by
      classical
      exact
        let active := activeTargets β P F
        if ¬ (sysIIImageRight lv P - sysIIImageLeft lv P < sysIIThreshold β N ∧ active = ∅) then
          (if active.Nonempty then finsetMedian P.center active else P.center,
            ⟨.caseIIIShrink F N, lv, rh, ek, hi⟩)
        else
          (pickSysIIOrderVertexOrCenter (lv + 1) P,
            ⟨.atLevelStart, lv + 1, rh, ek, hi⟩)) := by rfl
/-- Initial state of System II's Moore machine. -/
def sysIIInitState (β : ℝ) : SysIIState β := ⟨.trimZero, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩⟩
theorem sysIIInitState_def (β : ℝ) :
    sysIIInitState β = ⟨.trimZero, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩⟩ := by rfl
/-- Alice's full-history McMullen strategy for System II. -/
noncomputable def sysIIStrategy (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hβ : 0 < β) : AliceStrategy UnitInterval :=
  machineStrategy β (sysIIInitState β) (sysIIStep β f hβ)
theorem sysIIStrategy_def (β : ℝ) (f : ℕ → UnitInterval → UnitInterval) (hβ : 0 < β) :
    sysIIStrategy β f hβ = machineStrategy β (sysIIInitState β) (sysIIStep β f hβ) := by rfl
/-- `sysIIStrategy` is unconditionally a legal McMullen `β`-strategy. -/
theorem isLegalAbsAliceStrategy_sysIIStrategy {β : ℝ}
    (f : ℕ → UnitInterval → UnitInterval) (hβ : 0 < β) :
    IsLegalAbsAliceStrategy β (sysIIStrategy β f hβ) :=
  isLegalAbsAliceStrategy_machineStrategy hβ _ _

end Papers.arxiv_2512_04236
