module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Li, Ao-Li Zhu, "Coefficient estimates
   for the class of q-starlike functions", arXiv:2508.03223 (v2),
   https://arxiv.org/abs/2508.03223v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03223.OmittedValue
public import PaperLib.Analysis.UnivalentFunctions.ProkhorovSzynalD1
public import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Preliminaries and Initial Coefficient Estimates on $S_q^*$

Formalization of Sections 2 and 3 of `arXiv:2508.03223v2` (*Coefficient estimates for the class of
$q$-starlike functions*, Ming Li and Ao-Li Zhu) under standard Lean axioms:

1. **Carathéodory–Schwarz preliminaries (Section 2)**: Taylor coefficient bridges between
   $\mathcal{P}$ and $\mathcal{B}_0$ (Equations (5)–(6)), Libera–Złotkiewicz and Schur
   parameterizations (Equations (7)–(9), Lemma 2.1), boundary extremal characterizations
   (Remarks 1–2), and Prokhorov–Szynal's $D_1$ estimate on `taylorCoeffZero` (Lemma 2.2).
2. **Initial coefficient bounds on $S_q^*$ (Section 3)**: general convolution recurrence,
   Equations (14)–(16) for $a_2, a_3, a_4$, Theorem 3.1 (both weak bounds and strict interior
   inequalities via the omitted-value obstruction of `OmittedValue`, plus the uniform strict gap
   bound for $|a_2|$), and the classical $q \to 1^-$ limits (Remark 3).
3. **Proposed extremal function (12), Remark 4, and non-analyticity disproof**:
   `paperExtremalFun` on `Metric.ball 0 (q / (2 - q))`, its $q$-functional Equations (17)–(18)
   and Taylor coefficients (Remark 4, Equation (20)), together with the pole blowup at
   $z_0 = q / (2 - q) \in \mathbb{D}$ disproving membership in $S_q^*$ and proving
   non-attainment of Theorem 3.1 on $S_q^*$.

## Main declarations

- `Papers.arxiv_2508_03223.two_mul_taylorCoeffZero_cayleySchwarzMap_one`,
  `Papers.arxiv_2508_03223.four_mul_taylorCoeffZero_cayleySchwarzMap_two`,
  `Papers.arxiv_2508_03223.eight_mul_taylorCoeffZero_cayleySchwarzMap_three`.
- `Papers.arxiv_2508_03223.exists_schwarz_coeff_two_three_repr`,
  `Papers.arxiv_2508_03223.exists_schwarz_coeff_two_three_repr_of_im_zero`,
  `Papers.arxiv_2508_03223.eqOn_of_coeff_two_eq_sq_sub_two`,
  `Papers.arxiv_2508_03223.eqOn_id_of_taylorCoeffZero_one_eq_one`,
  `Papers.arxiv_2508_03223.norm_prokhorovSzynal_taylorCoeffZero_le`.
- `Papers.arxiv_2508_03223.qStarlike_taylorCoeffZero_two_eq`,
  `Papers.arxiv_2508_03223.qStarlike_taylorCoeffZero_three_eq`,
  `Papers.arxiv_2508_03223.qStarlike_taylorCoeffZero_four_eq`.
- `Papers.arxiv_2508_03223.qStarlike_norm_taylorCoeffZero_two_lt`,
  `Papers.arxiv_2508_03223.qStarlike_norm_taylorCoeffZero_three_lt`,
  `Papers.arxiv_2508_03223.qStarlike_norm_taylorCoeffZero_four_lt`,
  `Papers.arxiv_2508_03223.qStarlike_norm_taylorCoeffZero_two_le_omitted`.
- `Papers.arxiv_2508_03223.paperExtremalFun`,
  `Papers.arxiv_2508_03223.taylorCoeffZero_paperExtremalFun_eq_prod`,
  `Papers.arxiv_2508_03223.not_isQStarlike_paperExtremalFun`,
  `Papers.arxiv_2508_03223.not_exists_isQStarlike_eqOn_paperExtremalFun`.

## Formalization notes

See `Papers/arxiv_2508_03223/README.md` (`## Formalization Notes`) for the pole of Equation
(12) at $z_0 = q / (2 - q)$ inside the open unit disc and the resulting strictness (`<`) of
Theorem 3.1 on $S_q^*$.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_03223

/-! ### Auxiliary Taylor Coefficient and Real-Parameter Helpers -/

section Helpers

private lemma taylorCoeffZero_two (f : ℂ → ℂ) : taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]; norm_num

private lemma taylorCoeffZero_three (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeffZero_def]; norm_num

private lemma taylorCoeffZero_congr {f g : ℂ → ℂ} (heq : f =ᶠ[𝓝 (0 : ℂ)] g) (n : ℕ) :
    taylorCoeffZero f n = taylorCoeffZero g n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, heq.iteratedDeriv_eq]

private lemma taylorCoeffZero_add_at {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z + g z) n = taylorCoeffZero f n + taylorCoeffZero g n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def,
    iteratedDeriv_fun_add (hf.contDiffAt : ContDiffAt ℂ n f 0)
      (hg.contDiffAt : ContDiffAt ℂ n g 0), add_div]

private lemma taylorCoeffZero_sub_at {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z - g z) n = taylorCoeffZero f n - taylorCoeffZero g n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def,
    iteratedDeriv_fun_sub (hf.contDiffAt : ContDiffAt ℂ n f 0)
      (hg.contDiffAt : ContDiffAt ℂ n g 0), sub_div]

private lemma taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeffZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k * taylorCoeffZero g (n - k) := by
  change iteratedDeriv n (f * g) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul (hf.contDiffAt : ContDiffAt ℂ n f 0)
    (hg.contDiffAt : ContDiffAt ℂ n g 0), Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfac : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hk))
  simp only [taylorCoeffZero_def]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  rw [← hfac]; ring

private lemma taylorCoeffZero_id_mul {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (fun z ↦ z * g z) n = taylorCoeffZero g (n - 1) := by
  change taylorCoeffZero (fun z : ℂ ↦ (id : ℂ → ℂ) z * g z) n = _
  rw [taylorCoeffZero_mul analyticAt_id hg n, Finset.sum_eq_single 1]
  · simp [taylorCoeffZero_one]
  · intro k _ hk
    change iteratedDeriv k (fun z : ℂ ↦ z) 0 / (k.factorial : ℂ) * taylorCoeffZero g (n - k) = 0
    rw [iteratedDeriv_fun_id_zero]; simp [hk]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma differentiableOn_iteratedDeriv_ball {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n f) (Metric.ball 0 r)
  | 0 => by simpa using hf
  | n + 1 => by
      rw [iteratedDeriv_succ]
      exact (differentiableOn_iteratedDeriv_ball hf n).deriv isOpen_ball

private lemma iteratedDeriv_comp_const_mul_ball {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {c : ℂ} (hc : ‖c‖ ≤ 1) (n : ℕ) :
    ∀ z ∈ Metric.ball (0 : ℂ) r,
      iteratedDeriv n (fun w ↦ f (c * w)) z = c ^ n * iteratedDeriv n f (c * z) := by
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have hcz : c * z ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans_lt (mem_ball_zero_iff.mp hz)
    have hev : iteratedDeriv n (fun w ↦ f (c * w)) =ᶠ[𝓝 z]
        fun w ↦ c ^ n * iteratedDeriv n f (c * w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ ih w hw
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul_field]
    have hfn : DifferentiableAt ℂ (iteratedDeriv n f) (c * z) :=
      (differentiableOn_iteratedDeriv_ball hf n).differentiableAt (isOpen_ball.mem_nhds hcz)
    have hcomp : HasDerivAt (fun w ↦ iteratedDeriv n f (c * w))
        (deriv (iteratedDeriv n f) (c * z) * (c * 1)) z :=
      hfn.hasDerivAt.comp z ((hasDerivAt_id z).const_mul c)
    rw [hcomp.deriv, iteratedDeriv_succ, pow_succ]; ring

private lemma taylorCoeffZero_comp_const_mul {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {c : ℂ} (hc : ‖c‖ ≤ 1) (n : ℕ) :
    taylorCoeffZero (fun w ↦ f (c * w)) n = c ^ n * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def,
    iteratedDeriv_comp_const_mul_ball hf hc n 0 (mem_ball_self hr), mul_zero, mul_div_assoc]

private lemma norm_ofReal_q_lt_one {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2

private lemma q_ne_zero_c {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (q : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr hq.1.ne'

private lemma one_add_q_ne_zero_c {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (1 : ℂ) + (q : ℂ) ≠ 0 := by
  rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]; linarith [hq.1]

private lemma one_add_q_sq_ne_zero_c {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 : ℂ) + (q : ℂ) + (q : ℂ) ^ 2 ≠ 0 := by
  rw [show (1 : ℂ) + (q : ℂ) + (q : ℂ) ^ 2 = ((1 + q + q ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ofReal_ne_zero]; nlinarith [hq.1]

private lemma qInt_two_eq (z : ℂ) : QAnalogue.qInt z 2 = 1 + z := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]

private lemma qInt_three_eq (z : ℂ) : QAnalogue.qInt z 3 = 1 + z + z ^ 2 := by
  rw [QAnalogue.qInt_succ, qInt_two_eq]

private lemma qInt_four_eq (z : ℂ) : QAnalogue.qInt z 4 = 1 + z + z ^ 2 + z ^ 3 := by
  rw [QAnalogue.qInt_succ, qInt_three_eq]

end Helpers

/-! ### 1. Preliminaries: Carathéodory–Schwarz Bridges, Lemmas 2.1–2.2, Remarks 1–2 -/

section Preliminaries

/-- For every normalized Carathéodory function `p`, `cayleySchwarzMap p` is a Schwarz map. -/
theorem isSchwarzMap_cayleySchwarzMap {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    IsSchwarzMap (cayleySchwarzMap p) := by
  obtain ⟨hdiff, h0, hnorm, _⟩ := hp.cayleySchwarzMap_spec
  exact isSchwarzMap_iff.mpr
    ⟨hdiff, fun z hz ↦ mem_ball_zero_iff.mpr ((hnorm z hz).trans_lt (mem_ball_zero_iff.mp hz)), h0⟩

private lemma cayleySchwarzMap_coeff_rec {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero p n =
      (∑ k ∈ Finset.range (n + 1),
        taylorCoeffZero (cayleySchwarzMap p) k * taylorCoeffZero p (n - k)) +
        taylorCoeffZero (cayleySchwarzMap p) n := by
  let ω := cayleySchwarzMap p
  have hω : IsSchwarzMap ω := isSchwarzMap_cayleySchwarzMap hp
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp_an : AnalyticAt ℂ p 0 := hp_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hω_an : AnalyticAt ℂ ω 0 := hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have heq : (fun z ↦ p z - 1) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ω z * p z + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    have hspec := hp.cayleySchwarzMap_spec.2.2.2 z hz
    change p z = (1 + ω z) / (1 - ω z) at hspec
    rw [eq_div_iff h1ω] at hspec; linear_combination hspec
  have hL : taylorCoeffZero (fun z ↦ p z - 1) n = taylorCoeffZero p n := by
    rw [taylorCoeffZero_sub_at hp_an analyticAt_const, taylorCoeffZero_def (fun _ ↦ (1 : ℂ)),
      iteratedDeriv_const]
    have hne : n ≠ 0 := by omega
    simp [hne]
  rw [← hL, taylorCoeffZero_congr heq n,
    taylorCoeffZero_add_at (hω_an.fun_mul hp_an) hω_an n, taylorCoeffZero_mul hω_an hp_an n]

/-- First Carathéodory–Schwarz Taylor coefficient relation (Equation (6)): `2 * b₁ = p₁`. -/
theorem two_mul_taylorCoeffZero_cayleySchwarzMap_one {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    2 * taylorCoeffZero (cayleySchwarzMap p) 1 = taylorCoeffZero p 1 := by
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hω := isSchwarzMap_cayleySchwarzMap hp
  have h1 := cayleySchwarzMap_coeff_rec hp (n := 1) le_rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self,
    taylorCoeffZero_zero, hp0, hω.map_zero, zero_mul, mul_one] at h1
  linear_combination -h1

/-- Second Carathéodory–Schwarz Taylor coefficient relation (Equation (6)):
`4 * b₂ = 2 * p₂ - p₁ ^ 2`. -/
theorem four_mul_taylorCoeffZero_cayleySchwarzMap_two {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    4 * taylorCoeffZero (cayleySchwarzMap p) 2 =
      2 * taylorCoeffZero p 2 - taylorCoeffZero p 1 ^ 2 := by
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have h1 := two_mul_taylorCoeffZero_cayleySchwarzMap_one hp
  have hω := isSchwarzMap_cayleySchwarzMap hp
  have h2 := cayleySchwarzMap_coeff_rec hp (n := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub,
    Nat.sub_self, taylorCoeffZero_zero, hp0, hω.map_zero, zero_mul, mul_one] at h2
  linear_combination -2 * h2 - taylorCoeffZero p 1 * h1

/-- Third Carathéodory–Schwarz Taylor coefficient relation (Equation (6)):
`8 * b₃ = 4 * p₃ - 4 * p₁ * p₂ + p₁ ^ 3`. -/
theorem eight_mul_taylorCoeffZero_cayleySchwarzMap_three {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    8 * taylorCoeffZero (cayleySchwarzMap p) 3 =
      4 * taylorCoeffZero p 3 - 4 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        taylorCoeffZero p 1 ^ 3 := by
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have h1 := two_mul_taylorCoeffZero_cayleySchwarzMap_one hp
  have h2 := four_mul_taylorCoeffZero_cayleySchwarzMap_two hp
  have hω := isSchwarzMap_cayleySchwarzMap hp
  have h3 := cayleySchwarzMap_coeff_rec hp (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub,
    Nat.sub_self, taylorCoeffZero_zero, hp0, hω.map_zero, zero_mul, mul_one] at h3
  linear_combination -4 * h3 - 2 * taylorCoeffZero p 2 * h1 - taylorCoeffZero p 1 * h2

/-- Libera–Złotkiewicz coefficient parameterization on `Complex.taylorCoeffZero` for
`p ∈ IsNormalizedCaratheodory` with real first coefficient (Equations (7)–(8)). -/
theorem exists_liberaZlotkiewicz_taylorCoeffZero_of_im_zero {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (him : (taylorCoeffZero p 1).im = 0) :
    ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
      2 * taylorCoeffZero p 2 = taylorCoeffZero p 1 ^ 2 + (4 - taylorCoeffZero p 1 ^ 2) * x ∧
      4 * taylorCoeffZero p 3 =
        taylorCoeffZero p 1 ^ 3 + 2 * (4 - taylorCoeffZero p 1 ^ 2) * taylorCoeffZero p 1 * x -
          taylorCoeffZero p 1 * (4 - taylorCoeffZero p 1 ^ 2) * x ^ 2 +
          2 * (4 - taylorCoeffZero p 1 ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y := by
  simpa only [taylorCoeffZero_one, taylorCoeffZero_two, taylorCoeffZero_three] using
    hp.exists_liberaZlotkiewicz_repr_of_im_zero (by simpa only [taylorCoeffZero_one] using him)

/-- **Schwarz lemma boundary rigidity (Remark 2, general rotation).** If `ω ∈ IsSchwarzMap`
satisfies `‖taylorCoeffZero ω 1‖ = 1`, then `ω z = taylorCoeffZero ω 1 * z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_mul_of_norm_taylorCoeffZero_one_eq_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (h1 : ‖taylorCoeffZero ω 1‖ = 1) :
    EqOn ω (fun z ↦ taylorCoeffZero ω 1 * z) (Metric.ball 0 1) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hψ0 : dslope ω 0 0 = taylorCoeffZero ω 1 := by rw [dslope_same, taylorCoeffZero_one]
  have hconst : EqOn (dslope ω 0) (Function.const ℂ (dslope ω 0 0)) (Metric.ball 0 1) :=
    eq_const_of_exists_max hψ_diff h0 fun z hz ↦ by
      change ‖dslope ω 0 z‖ ≤ ‖dslope ω 0 0‖; rw [hψ0, h1]; exact hω.norm_dslope_le_one hz
  intro z hz
  have h := sub_smul_dslope ω 0 z
  rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
  rw [← h, hconst hz, Function.const_apply, hψ0, mul_comm]

/-- When `ω ∈ IsSchwarzMap` satisfies `‖taylorCoeffZero ω 1‖ = 1`, all higher Taylor coefficients
`taylorCoeffZero ω n` (`n ≥ 2`) vanish. -/
theorem taylorCoeffZero_eq_zero_of_norm_one_of_two_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (h1 : ‖taylorCoeffZero ω 1‖ = 1) {n : ℕ} (hn : 2 ≤ n) :
    taylorCoeffZero ω n = 0 := by
  have hev := (eqOn_mul_of_norm_taylorCoeffZero_one_eq_one hω h1).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [taylorCoeffZero_congr hev n, taylorCoeffZero_def, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_id_zero]
  have hne : n ≠ 1 := by omega
  simp [hne]

/-- **Remark 2.** If `ω ∈ IsSchwarzMap` satisfies `taylorCoeffZero ω 1 = 1`, then
`EqOn ω id (Metric.ball 0 1)`. -/
theorem eqOn_id_of_taylorCoeffZero_one_eq_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (h1 : taylorCoeffZero ω 1 = 1) : EqOn ω id (Metric.ball 0 1) := fun _ hz ↦ by
  simpa [h1] using eqOn_mul_of_norm_taylorCoeffZero_one_eq_one hω (by rw [h1, norm_one]) hz

/-- **Remark 2 (higher coefficients).** If `ω ∈ IsSchwarzMap` satisfies `taylorCoeffZero ω 1 = 1`,
then `taylorCoeffZero ω 2 = 0` and `taylorCoeffZero ω 3 = 0`. -/
theorem taylorCoeffZero_two_three_eq_zero_of_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (h1 : taylorCoeffZero ω 1 = 1) : taylorCoeffZero ω 2 = 0 ∧ taylorCoeffZero ω 3 = 0 :=
  have hnorm : ‖taylorCoeffZero ω 1‖ = 1 := by rw [h1, norm_one]
  ⟨taylorCoeffZero_eq_zero_of_norm_one_of_two_le hω hnorm (by decide),
    taylorCoeffZero_eq_zero_of_norm_one_of_two_le hω hnorm (by decide)⟩

/-- **General Schur parameterization of $b_2, b_3$ on $\mathcal{B}_0$ (Lemma 2.1, complex form).**
For every `ω ∈ IsSchwarzMap`, there exist `x, y : ℂ` with `‖x‖ ≤ 1`, `‖y‖ ≤ 1`,
`b₂ = x * (1 - ‖b₁‖ ^ 2)`, and `b₃ = (1 - ‖b₁‖ ^ 2) * ((1 - ‖x‖ ^ 2) * y - conj b₁ * x ^ 2)`. -/
theorem exists_schwarz_coeff_two_three_repr {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
      taylorCoeffZero ω 2 = x * ((1 - ‖taylorCoeffZero ω 1‖ ^ 2 : ℝ) : ℂ) ∧
      taylorCoeffZero ω 3 =
        ((1 - ‖taylorCoeffZero ω 1‖ ^ 2 : ℝ) : ℂ) *
          (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y - starRingEnd ℂ (taylorCoeffZero ω 1) * x ^ 2) := by
  have hb₁_le : ‖taylorCoeffZero ω 1‖ ≤ 1 := by
    simpa [taylorCoeffZero_one, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rcases hb₁_le.eq_or_lt with hb₁_eq | hb₁_lt
  · refine ⟨0, 0, by norm_num, by norm_num, ?_, ?_⟩
    · rw [taylorCoeffZero_eq_zero_of_norm_one_of_two_le hω hb₁_eq (by decide), zero_mul]
    · rw [taylorCoeffZero_eq_zero_of_norm_one_of_two_le hω hb₁_eq (by decide), hb₁_eq]; norm_num
  · obtain ⟨g, _, hd₁_le, hd₂_le, h2_rep, h3_rep⟩ :=
      hω.exists_schur_coeff_two_three_repr (by simpa only [taylorCoeffZero_one] using hb₁_lt)
    set d₁ : ℂ := deriv g 0; set d₂ : ℂ := iteratedDeriv 2 g 0 / 2
    rw [← taylorCoeffZero_one, ← taylorCoeffZero_two] at h2_rep
    rw [← taylorCoeffZero_one, ← taylorCoeffZero_three] at h3_rep
    rcases hd₁_le.eq_or_lt with hd₁_eq | hd₁_lt
    · have hd₂0 : d₂ = 0 := norm_eq_zero.mp (le_antisymm
        (by rw [hd₁_eq] at hd₂_le; linarith) (norm_nonneg d₂))
      refine ⟨d₁, 0, hd₁_le, by norm_num, by rw [h2_rep]; push_cast; ring,
        by rw [h3_rep, hd₂0]; push_cast; ring⟩
    · have h1d₁ : 0 < 1 - ‖d₁‖ ^ 2 := by nlinarith [norm_nonneg d₁]
      let y : ℂ := d₂ / ((1 - ‖d₁‖ ^ 2 : ℝ) : ℂ)
      have hy_le : ‖y‖ ≤ 1 := by
        dsimp only [y]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1d₁.le, div_le_one h1d₁]; exact hd₂_le
      have hy_mul : ((1 - ‖d₁‖ ^ 2 : ℝ) : ℂ) * y = d₂ :=
        mul_div_cancel₀ d₂ (ofReal_ne_zero.mpr h1d₁.ne')
      exact ⟨d₁, y, hd₁_le, hy_le, by rw [h2_rep]; push_cast; ring,
        by rw [h3_rep, hy_mul]; push_cast; ring⟩

/-- **Lemma 2.1 (real first coefficient).** For every `ω ∈ IsSchwarzMap` with
`(taylorCoeffZero ω 1).im = 0` (in particular for `b₁ > 0`), there exist `x, y : ℂ` with `‖x‖ ≤ 1`,
`‖y‖ ≤ 1`, `b₂ = x * (1 - b₁ ^ 2)`, and `b₃ = (1 - b₁ ^ 2) * ((1 - ‖x‖ ^ 2) * y - b₁ * x ^ 2)`. -/
theorem exists_schwarz_coeff_two_three_repr_of_im_zero {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (him : (taylorCoeffZero ω 1).im = 0) :
    ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
      taylorCoeffZero ω 2 = x * (1 - taylorCoeffZero ω 1 ^ 2) ∧
      taylorCoeffZero ω 3 =
        (1 - taylorCoeffZero ω 1 ^ 2) *
          (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y - taylorCoeffZero ω 1 * x ^ 2) := by
  obtain ⟨x, y, hx, hy, h2, h3⟩ := exists_schwarz_coeff_two_three_repr hω
  have hre : taylorCoeffZero ω 1 = ((taylorCoeffZero ω 1).re : ℂ) :=
    Complex.ext rfl (by rw [him, ofReal_im])
  have hconj : starRingEnd ℂ (taylorCoeffZero ω 1) = taylorCoeffZero ω 1 := by
    conv_lhs => rw [hre, conj_ofReal]; exact hre.symm
  have hns : ((1 - ‖taylorCoeffZero ω 1‖ ^ 2 : ℝ) : ℂ) = 1 - taylorCoeffZero ω 1 ^ 2 := by
    have hnorm_sq : ‖taylorCoeffZero ω 1‖ ^ 2 = (taylorCoeffZero ω 1).re ^ 2 := by
      conv_lhs => rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq, ofReal_sub, ofReal_one, ofReal_pow, ← hre]
  rw [hns] at h2 h3; rw [hconj] at h3; exact ⟨x, y, hx, hy, h2, h3⟩

/-- **Lemma 2.1 (explicit real parameter `b₁ : ℝ`).** -/
theorem exists_schwarz_coeff_two_three_repr_of_eq_ofReal {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {b₁ : ℝ} (hb₁ : taylorCoeffZero ω 1 = (b₁ : ℂ)) :
    ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
      taylorCoeffZero ω 2 = x * (1 - (b₁ : ℂ) ^ 2) ∧
      taylorCoeffZero ω 3 =
        (1 - (b₁ : ℂ) ^ 2) * (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y - (b₁ : ℂ) * x ^ 2) := by
  simpa only [hb₁] using exists_schwarz_coeff_two_three_repr_of_im_zero hω (by rw [hb₁, ofReal_im])

/-- **Remark 1 (Carathéodory–Schwarz extremal with `x = -1`).** If `p ∈ IsNormalizedCaratheodory`
has `(taylorCoeffZero p 1).im = 0` and `p₂ = p₁ ^ 2 - 2`, then on `Metric.ball (0 : ℂ) 1` we have
`p z = (1 - z ^ 2) / (1 - p₁ * z + z ^ 2)` and
`ω z = z * (2 * z - p₁) / (p₁ * z - 2) = z * (z - b₁) / (b₁ * z - 1)`. -/
theorem eqOn_of_coeff_two_eq_sq_sub_two {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    (him : (taylorCoeffZero p 1).im = 0)
    (hp₂ : taylorCoeffZero p 2 = taylorCoeffZero p 1 ^ 2 - 2) :
    EqOn p (fun z ↦ (1 - z ^ 2) / (1 - taylorCoeffZero p 1 * z + z ^ 2)) (Metric.ball 0 1) ∧
      EqOn (cayleySchwarzMap p)
        (fun z ↦ z * (2 * z - taylorCoeffZero p 1) / (taylorCoeffZero p 1 * z - 2))
        (Metric.ball 0 1) ∧
      EqOn (cayleySchwarzMap p)
        (fun z ↦ z * (z - taylorCoeffZero (cayleySchwarzMap p) 1) /
          (taylorCoeffZero (cayleySchwarzMap p) 1 * z - 1))
        (Metric.ball 0 1) := by
  set b₁ : ℂ := taylorCoeffZero (cayleySchwarzMap p) 1
  set p₁ : ℂ := taylorCoeffZero p 1
  have hp₁_eq : p₁ = 2 * b₁ := (two_mul_taylorCoeffZero_cayleySchwarzMap_one hp).symm
  have hω : IsSchwarzMap (cayleySchwarzMap p) := isSchwarzMap_cayleySchwarzMap hp
  have hb₁_le : ‖b₁‖ ≤ 1 := by
    simpa [b₁, taylorCoeffZero_one, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  have hb₁_im : b₁.im = 0 := by
    have h := congrArg Complex.im hp₁_eq; simp [him] at h; linarith
  have hb₁_re : b₁ = (b₁.re : ℂ) := Complex.ext rfl (by simp [hb₁_im])
  have hb₁_conj : starRingEnd ℂ b₁ = b₁ := by
    conv_lhs => rw [hb₁_re, conj_ofReal]; exact hb₁_re.symm
  have hp_eq : EqOn p (fun z ↦ (1 - z ^ 2) / (1 - p₁ * z + z ^ 2)) (Metric.ball 0 1) := by
    rcases hb₁_le.eq_or_lt with hb₁_eq | hb₁_lt
    · have heq := hp.eqOn_caratheodoryExtremalOne_of_deriv_zero hb₁_eq
        (by rw [← taylorCoeffZero_one]; exact hp₁_eq)
      intro z hz
      have h1bz : 1 - b₁ * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
        rw [norm_mul, hb₁_eq, one_mul]; exact mem_ball_zero_iff.mp hz)).ne_zero
      have hb₁_sq : b₁ ^ 2 = 1 := by
        have hns : b₁.re ^ 2 = 1 := by
          have : ‖b₁‖ ^ 2 = 1 := by rw [hb₁_eq, one_pow]
          rwa [hb₁_re, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
        rw [hb₁_re, ← ofReal_pow, hns, ofReal_one]
      change p z = (1 - z ^ 2) / (1 - p₁ * z + z ^ 2)
      rw [heq hz, caratheodoryExtremalOne_apply, hp₁_eq]
      rw [show 1 - 2 * b₁ * z + z ^ 2 = (1 - b₁ * z) ^ 2 by linear_combination -(z ^ 2) * hb₁_sq,
        show 1 - z ^ 2 = (1 - b₁ * z) * (1 + b₁ * z) by linear_combination (z ^ 2) * hb₁_sq,
        sq, mul_div_mul_left _ _ h1bz]
    · have hns : ((1 - ‖b₁‖ ^ 2 : ℝ) : ℂ) = 1 - b₁ ^ 2 := by
        have : ‖b₁‖ ^ 2 = b₁.re ^ 2 := by
          conv_lhs => rw [hb₁_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [this, ofReal_sub, ofReal_one, ofReal_pow, ← hb₁_re]
      have heq := hp.eqOn_caratheodoryExtremalTwo_of_coeff hb₁_lt (t₂ := -1) (by norm_num)
        (by rw [← taylorCoeffZero_one]; exact hp₁_eq)
        (by rw [← taylorCoeffZero_two, hp₂, hp₁_eq, hns]; ring)
      intro z hz
      change p z = (1 - z ^ 2) / (1 - p₁ * z + z ^ 2)
      rw [heq hz, caratheodoryExtremalTwo_apply, hb₁_conj, hp₁_eq]
      congr 1 <;> ring
  have hω_p₁ : EqOn (cayleySchwarzMap p) (fun z ↦ z * (2 * z - p₁) / (p₁ * z - 2))
      (Metric.ball 0 1) := fun z hz ↦ by
    change cayleySchwarzMap p z = z * (2 * z - p₁) / (p₁ * z - 2)
    have hpz : p z = (1 - z ^ 2) / (1 - p₁ * z + z ^ 2) := hp_eq hz
    have hden_ne : 1 - p₁ * z + z ^ 2 ≠ 0 := fun h0 ↦
      hp.ne_zero hz (by rw [hpz, h0, div_zero])
    have h2p₁ : p₁ * z - 2 ≠ 0 := fun h0 ↦ by
      have h1 : ‖p₁ * z‖ = 2 := by rw [show p₁ * z = 2 by linear_combination h0, norm_ofNat]
      have hlt : ‖p₁ * z‖ < 2 := by
        rw [hp₁_eq, mul_assoc, norm_mul, norm_ofNat, norm_mul]
        nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
      linarith
    have hnum1 : p z - 1 = (p₁ * z - 2 * z ^ 2) / (1 - p₁ * z + z ^ 2) := by
      rw [hpz, div_sub_one hden_ne]; congr 1; ring
    have hden1 : p z + 1 = (2 - p₁ * z) / (1 - p₁ * z + z ^ 2) := by
      rw [hpz, div_add_one hden_ne]; congr 1; ring
    rw [cayleySchwarzMap_apply, hnum1, hden1, div_div_div_cancel_right₀ hden_ne]
    rw [show p₁ * z - 2 * z ^ 2 = -(z * (2 * z - p₁)) by ring,
      show 2 - p₁ * z = -(p₁ * z - 2) by ring, neg_div_neg_eq]
  refine ⟨hp_eq, hω_p₁, fun z hz ↦ ?_⟩
  change cayleySchwarzMap p z = z * (z - b₁) / (b₁ * z - 1)
  have hden : b₁ * z - 1 ≠ 0 := fun h0 ↦ by
    have hlt : ‖b₁ * z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hb₁_le).trans_lt (mem_ball_zero_iff.mp hz)
    have h1 : ‖b₁ * z‖ = 1 := by rw [show b₁ * z = 1 by linear_combination h0, norm_one]
    linarith
  have h2z : cayleySchwarzMap p z = z * (2 * z - p₁) / (p₁ * z - 2) := hω_p₁ hz
  rw [h2z, hp₁_eq]; field_simp [hden]

/-- **Remark 1 (Schwarz-class form).** If `ω ∈ IsSchwarzMap` satisfies
`(taylorCoeffZero ω 1).im = 0` and `taylorCoeffZero ω 2 = -(1 - taylorCoeffZero ω 1 ^ 2)`, then
`ω z = z * (z - b₁) / (b₁ * z - 1)` on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_of_schwarz_coeff_two_eq_neg_one_sub_sq {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (him : (taylorCoeffZero ω 1).im = 0)
    (hω₂ : taylorCoeffZero ω 2 = -(1 - taylorCoeffZero ω 1 ^ 2)) :
    EqOn ω (fun z ↦ z * (z - taylorCoeffZero ω 1) / (taylorCoeffZero ω 1 * z - 1))
      (Metric.ball 0 1) := by
  let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hp : IsNormalizedCaratheodory p := isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have hω_eq : EqOn (cayleySchwarzMap p) ω (Metric.ball 0 1) := fun z hz ↦ by
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    rw [cayleySchwarzMap_apply]; dsimp only [p]; field_simp [h1ω]; ring
  have hev := hω_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hc1 := taylorCoeffZero_congr hev 1
  have hc2 := taylorCoeffZero_congr hev 2
  have hp1 : taylorCoeffZero p 1 = 2 * taylorCoeffZero ω 1 := by
    rw [← hc1]; exact (two_mul_taylorCoeffZero_cayleySchwarzMap_one hp).symm
  have hp1_im : (taylorCoeffZero p 1).im = 0 := by rw [hp1, mul_im, re_ofNat, im_ofNat, him]; ring
  have hp2 : taylorCoeffZero p 2 = taylorCoeffZero p 1 ^ 2 - 2 := by
    have hrel := four_mul_taylorCoeffZero_cayleySchwarzMap_two hp
    rw [hc2, hω₂] at hrel
    linear_combination -hrel / 2 - (taylorCoeffZero p 1 + 2 * taylorCoeffZero ω 1) * hp1 / 2
  have hres := (eqOn_of_coeff_two_eq_sq_sub_two hp hp1_im hp2).2.2
  intro z hz; rw [← hω_eq hz, hres hz, hc1]

/-- **Lemma 2.2 (Prokhorov–Szynal on $D_1$, `taylorCoeffZero` form).** For every
`ω ∈ IsSchwarzMap` and `μ, ν : ℝ` in `Complex.ProkhorovSzynalD1 μ ν`,
`‖b₃ + μ * b₁ * b₂ + ν * b₁ ^ 3‖ ≤ |ν|`. -/
theorem norm_prokhorovSzynal_taylorCoeffZero_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {μ ν : ℝ} (hD : ProkhorovSzynalD1 μ ν) :
    ‖taylorCoeffZero ω 3 + (μ : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
      (ν : ℂ) * taylorCoeffZero ω 1 ^ 3‖ ≤ |ν| := by
  simpa only [taylorCoeffZero_one, taylorCoeffZero_two, taylorCoeffZero_three] using
    hω.norm_prokhorovSzynal_le_abs hD

/-- **Strict interior Prokhorov–Szynal inequality on `taylorCoeffZero`.** Whenever
`ω ∈ IsSchwarzMap` satisfies `‖taylorCoeffZero ω 1‖ < 1`, `4 ≤ |μ|`, and
`(2 / 3) * (|μ| - 1) < ν`, the cubic functional is strictly less than `ν`. -/
theorem norm_prokhorovSzynal_taylorCoeffZero_lt_of_four_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hlt : ‖taylorCoeffZero ω 1‖ < 1) {μ ν : ℝ} (hμ : 4 ≤ |μ|)
    (hν : (2 / 3) * (|μ| - 1) < ν) :
    ‖taylorCoeffZero ω 3 + (μ : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
      (ν : ℂ) * taylorCoeffZero ω 1 ^ 3‖ < ν := by
  simpa only [taylorCoeffZero_one, taylorCoeffZero_two, taylorCoeffZero_three] using
    hω.norm_prokhorovSzynal_lt_of_four_le_of_norm_deriv_lt_one
      (by simpa only [taylorCoeffZero_one] using hlt) hμ hν

end Preliminaries

/-! ### 2. Coefficient Recurrence, Theorem 3.1, and Remark 3 on $S_q^*$ -/

section InitialCoefficients

/-- General Taylor-coefficient convolution recurrence on `IsZetaStarlikeOfOrder`: for `‖ζ‖ ≤ 1`
and `hf : IsZetaStarlikeOfOrder ζ α f` with `ω := zetaSchwarzMap ζ α f`,
`([n]_ζ - 1) * a_n = ∑_{k=0}^n b_k * (([n - k]_ζ + (1 - 2 α)) * a_{n - k})`. -/
theorem IsZetaStarlikeOfOrder.taylorCoeffZero_recurrence {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ}
    {f : ℂ → ℂ} (hf : IsZetaStarlikeOfOrder ζ α f) (n : ℕ) :
    (QAnalogue.qInt ζ n - 1) * taylorCoeffZero f n =
      ∑ k ∈ Finset.range (n + 1),
        taylorCoeffZero (zetaSchwarzMap ζ α f) k *
          ((QAnalogue.qInt ζ (n - k) + ((1 - 2 * α : ℝ) : ℂ)) * taylorCoeffZero f (n - k)) := by
  let ω := zetaSchwarzMap ζ α f
  have hω : IsSchwarzMap ω := hf.isSchwarzMap_zetaSchwarzMap hζ
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_diff := hf.isNormalizedAnalytic.differentiableOn
  have hL := taylorCoeffZero_eq_of_hasSum_on_ball
    (fun _ hz ↦ hasSum_mul_zetaDeriv_sub hζ hf_diff hz) n
  have hG : ∀ m : ℕ, taylorCoeffZero
      (fun z ↦ z * zetaDeriv ζ f z + ((1 - 2 * α : ℝ) : ℂ) * f z) m =
      (QAnalogue.qInt ζ m + ((1 - 2 * α : ℝ) : ℂ)) * taylorCoeffZero f m := fun m ↦
    taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_mul_zetaDeriv_add hζ α hf_diff hz) m
  have hG_diff : DifferentiableOn ℂ
      (fun z ↦ z * zetaDeriv ζ f z + ((1 - 2 * α : ℝ) : ℂ) * f z) (Metric.ball 0 1) :=
    (differentiableOn_id.mul (differentiableOn_zetaDeriv hζ hf_diff)).add
      ((differentiableOn_const _).mul hf_diff)
  have hev : (fun z ↦ z * zetaDeriv ζ f z - f z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ ω z * (z * zetaDeriv ζ f z + ((1 - 2 * α : ℝ) : ℂ) * f z) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun _ hz ↦
      hf.mul_zetaDeriv_sub_eq_zetaSchwarzMap_mul hζ hz
  rw [← hL, taylorCoeffZero_congr hev n,
    taylorCoeffZero_mul (hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0))
      (hG_diff.analyticAt (isOpen_ball.mem_nhds h0))]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hG (n - k)]

/-- Convolution Taylor-coefficient recurrence on `IsQStarlike q` for `q ∈ Set.Ioo 0 1`. -/
theorem IsQStarlike.taylorCoeffZero_recurrence {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) (n : ℕ) :
    (QAnalogue.qInt (q : ℂ) n - 1) * taylorCoeffZero f n =
      ∑ k ∈ Finset.range (n + 1),
        taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) k *
          ((QAnalogue.qInt (q : ℂ) (n - k) + 1) * taylorCoeffZero f (n - k)) := by
  simpa using hf.isZetaStarlikeOfOrder.taylorCoeffZero_recurrence (norm_ofReal_q_lt_one hq).le n

/-- **Equation (14).** For `q ∈ Set.Ioo 0 1` and `hf : IsQStarlike q f`,
`taylorCoeffZero f 2 = 2 * b₁ / q`. -/
theorem qStarlike_taylorCoeffZero_two_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    taylorCoeffZero f 2 = 2 * taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 1 / (q : ℂ) := by
  have hω := hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap (norm_ofReal_q_lt_one hq).le
  have ha1 : taylorCoeffZero f 1 = 1 := by
    rw [taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  have hrec := hf.taylorCoeffZero_recurrence hq 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub,
    Nat.sub_self, taylorCoeffZero_zero, hf.isNormalizedAnalytic.map_zero, hω.map_zero, ha1,
    zero_mul, mul_zero, mul_one, QAnalogue.qInt_one_right, qInt_two_eq] at hrec
  rw [eq_div_iff (q_ne_zero_c hq)]
  linear_combination hrec

/-- **Equation (15).** For `q ∈ Set.Ioo 0 1` and `hf : IsQStarlike q f`,
`a₃ = (2 * b₂ * q + 4 * b₁ ^ 2 + 2 * b₁ ^ 2 * q) / (q ^ 2 * (1 + q))`. -/
theorem qStarlike_taylorCoeffZero_three_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    taylorCoeffZero f 3 =
      (2 * taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 2 * (q : ℂ) +
        4 * taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 1 ^ 2 +
        2 * taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 1 ^ 2 * (q : ℂ)) /
        ((q : ℂ) ^ 2 * (1 + (q : ℂ))) := by
  have hω := hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap (norm_ofReal_q_lt_one hq).le
  have ha1 : taylorCoeffZero f 1 = 1 := by
    rw [taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  have hrec := hf.taylorCoeffZero_recurrence hq 3
  have ha2 := qStarlike_taylorCoeffZero_two_eq hq hf
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub,
    Nat.sub_self, taylorCoeffZero_zero, hf.isNormalizedAnalytic.map_zero, hω.map_zero, ha1,
    zero_mul, mul_zero, mul_one, QAnalogue.qInt_one_right, qInt_two_eq, qInt_three_eq] at hrec
  rw [ha2] at hrec
  field_simp [q_ne_zero_c hq, one_add_q_ne_zero_c hq] at hrec ⊢
  linear_combination hrec

/-- **Equation (16).** For `q ∈ Set.Ioo 0 1` and `hf : IsQStarlike q f`,
`a₄ = (2 q² (1 + q) b₃ + 4 q (2 + 2 q + q²) b₁ b₂ + 2 (4 + 4 q + 3 q² + q³) b₁³) /`
`(q³ (1 + q) (1 + q + q²))`. -/
theorem qStarlike_taylorCoeffZero_four_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    taylorCoeffZero f 4 =
      (2 * (q : ℂ) ^ 2 * (1 + (q : ℂ)) * taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 3 +
        4 * (q : ℂ) * (2 + 2 * (q : ℂ) + (q : ℂ) ^ 2) *
          taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 1 *
          taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 2 +
        2 * (4 + 4 * (q : ℂ) + 3 * (q : ℂ) ^ 2 + (q : ℂ) ^ 3) *
          taylorCoeffZero (zetaSchwarzMap (q : ℂ) 0 f) 1 ^ 3) /
        ((q : ℂ) ^ 3 * (1 + (q : ℂ)) * (1 + (q : ℂ) + (q : ℂ) ^ 2)) := by
  have hω := hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap (norm_ofReal_q_lt_one hq).le
  have ha1 : taylorCoeffZero f 1 = 1 := by
    rw [taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  have hrec := hf.taylorCoeffZero_recurrence hq 4
  have ha2 := qStarlike_taylorCoeffZero_two_eq hq hf
  have ha3 := qStarlike_taylorCoeffZero_three_eq hq hf
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub,
    Nat.sub_self, taylorCoeffZero_zero, hf.isNormalizedAnalytic.map_zero, hω.map_zero, ha1,
    zero_mul, mul_zero, mul_one, QAnalogue.qInt_one_right, qInt_two_eq, qInt_three_eq,
    qInt_four_eq] at hrec
  rw [ha2, ha3] at hrec
  field_simp [q_ne_zero_c hq, one_add_q_ne_zero_c hq, one_add_q_sq_ne_zero_c hq] at hrec ⊢
  linear_combination hrec

/-- **Uniform strict gap bound for `|a₂|` on $S_q^*$.** Combining Equation (14) with the
omitted-value bound of `OmittedValue` yields a uniform bound strictly below `2 / q`. -/
theorem qStarlike_norm_taylorCoeffZero_two_le_omitted {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsQStarlike q f) :
    ‖taylorCoeffZero f 2‖ ≤
      (2 / q) * (2 * (q / (2 - q)) * (-Real.log (q / (2 - q))) / (1 - (q / (2 - q)) ^ 2)) := by
  rw [qStarlike_taylorCoeffZero_two_eq hq hf, norm_div, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hq.1.le, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [taylorCoeffZero_one] using hf.norm_deriv_zetaSchwarzMap_zero_le hq)
    (div_nonneg (by norm_num) hq.1.le)

/-- The uniform omitted-value bound on `|a₂|` is strictly below `2 / q` for `q ∈ Set.Ioo 0 1`. -/
theorem qStarlike_norm_taylorCoeffZero_two_gap_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (2 / q) * (2 * (q / (2 - q)) * (-Real.log (q / (2 - q))) / (1 - (q / (2 - q)) ^ 2)) <
      2 / q := by
  simpa only [mul_one] using mul_lt_mul_of_pos_left (two_mul_q_div_two_sub_neg_log_div_lt_one hq)
    (div_pos two_pos hq.1)

/-- **Theorem 3.1 ($a_2$, strict inequality).** Every `f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`)
satisfies `‖taylorCoeffZero f 2‖ < 2 / q`. -/
theorem qStarlike_norm_taylorCoeffZero_two_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) : ‖taylorCoeffZero f 2‖ < 2 / q :=
  (qStarlike_norm_taylorCoeffZero_two_le_omitted hq hf).trans_lt
    (qStarlike_norm_taylorCoeffZero_two_gap_lt hq)

/-- **Theorem 3.1 ($a_2$).** Every `f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`) satisfies
`‖taylorCoeffZero f 2‖ ≤ 2 / q`. -/
theorem qStarlike_norm_taylorCoeffZero_two_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) : ‖taylorCoeffZero f 2‖ ≤ 2 / q :=
  (qStarlike_norm_taylorCoeffZero_two_lt hq hf).le

/-- **Theorem 3.1 ($a_3$, strict inequality).** Every `f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`)
satisfies `‖taylorCoeffZero f 3‖ < (4 + 2 * q) / (q ^ 2 * (1 + q))`. -/
theorem qStarlike_norm_taylorCoeffZero_three_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) : ‖taylorCoeffZero f 3‖ < (4 + 2 * q) / (q ^ 2 * (1 + q)) := by
  let ω := zetaSchwarzMap (q : ℂ) 0 f
  have hω : IsSchwarzMap ω :=
    hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap (norm_ofReal_q_lt_one hq).le
  have hb1_lt : ‖taylorCoeffZero ω 1‖ < 1 := by
    simpa only [taylorCoeffZero_one] using hf.norm_deriv_zetaSchwarzMap_zero_lt_one hq
  have hb2_le : ‖taylorCoeffZero ω 2‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 := by
    simpa only [taylorCoeffZero_one, taylorCoeffZero_two] using hω.norm_coeff_two_le
  have hq0 := hq.1
  have hden_pos : 0 < q ^ 2 * (1 + q) := by positivity
  rw [qStarlike_taylorCoeffZero_three_eq hq hf,
    show 2 * taylorCoeffZero ω 2 * (q : ℂ) + 4 * taylorCoeffZero ω 1 ^ 2 +
        2 * taylorCoeffZero ω 1 ^ 2 * (q : ℂ) =
      ((2 * q : ℝ) : ℂ) * taylorCoeffZero ω 2 + ((4 + 2 * q : ℝ) : ℂ) * taylorCoeffZero ω 1 ^ 2 by
      push_cast; ring,
    show (q : ℂ) ^ 2 * (1 + (q : ℂ)) = ((q ^ 2 * (1 + q) : ℝ) : ℂ) by push_cast; ring,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  refine (div_lt_div_iff_of_pos_right hden_pos).mpr ?_
  have htri : ‖((2 * q : ℝ) : ℂ) * taylorCoeffZero ω 2 +
      ((4 + 2 * q : ℝ) : ℂ) * taylorCoeffZero ω 1 ^ 2‖ ≤
      (2 * q) * ‖taylorCoeffZero ω 2‖ + (4 + 2 * q) * ‖taylorCoeffZero ω 1‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  have hstep : (2 * q) * ‖taylorCoeffZero ω 2‖ + (4 + 2 * q) * ‖taylorCoeffZero ω 1‖ ^ 2 ≤
      2 * q + 4 * ‖taylorCoeffZero ω 1‖ ^ 2 := by nlinarith
  have hsq : ‖taylorCoeffZero ω 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (taylorCoeffZero ω 1)]
  linarith

/-- **Theorem 3.1 ($a_3$).** Every `f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`) satisfies
`‖taylorCoeffZero f 3‖ ≤ (4 + 2 * q) / (q ^ 2 * (1 + q))`. -/
theorem qStarlike_norm_taylorCoeffZero_three_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) : ‖taylorCoeffZero f 3‖ ≤ (4 + 2 * q) / (q ^ 2 * (1 + q)) :=
  (qStarlike_norm_taylorCoeffZero_three_lt hq hf).le

/-- Parameter verification for Theorem 3.1 ($a_4$): for `q ∈ Set.Ioo 0 1`, the Prokhorov–Szynal
parameters lie strictly in the upper-tail branch of `Complex.ProkhorovSzynalD1`. -/
theorem qStarlike_prokhorovSzynalD1_params {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let μ : ℝ := (4 + 4 * q + 2 * q ^ 2) / (q * (1 + q))
    let ν : ℝ := (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 2 * (1 + q))
    4 < μ ∧ (2 / 3) * (|μ| - 1) < ν ∧ ProkhorovSzynalD1 μ ν := by
  intro μ ν
  have hq0 := hq.1; have hq1 := hq.2
  have hμ : 4 < μ := by dsimp only [μ]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hμ_abs : |μ| = μ := abs_of_pos (by linarith)
  have hν : (2 / 3) * (|μ| - 1) < ν := by
    rw [hμ_abs]; dsimp only [μ, ν]
    have hdiff : (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 2 * (1 + q)) -
        (2 / 3) * ((4 + 4 * q + 2 * q ^ 2) / (q * (1 + q)) - 1) =
        (12 + 4 * q + 3 * q ^ 2 + q ^ 3) / (3 * q ^ 2 * (1 + q)) := by
      field_simp [hq0.ne', (show 1 + q ≠ 0 by linarith)]; ring
    have hpos : 0 < (12 + 4 * q + 3 * q ^ 2 + q ^ 3) / (3 * q ^ 2 * (1 + q)) := by positivity
    linarith
  exact ⟨hμ, hν, prokhorovSzynalD1_iff.mpr (Or.inr ⟨by rw [hμ_abs]; exact hμ.le, hν.le⟩)⟩

/-- **Theorem 3.1 ($a_4$, strict inequality).** Every `f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`)
satisfies `‖taylorCoeffZero f 4‖ < 2 * (4 + 4 q + 3 q² + q³) / (q³ (1 + q + q²) (1 + q))`. -/
theorem qStarlike_norm_taylorCoeffZero_four_lt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    ‖taylorCoeffZero f 4‖ <
      2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) := by
  let ω := zetaSchwarzMap (q : ℂ) 0 f
  have hω : IsSchwarzMap ω :=
    hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap (norm_ofReal_q_lt_one hq).le
  have hb1_lt : ‖taylorCoeffZero ω 1‖ < 1 := by
    simpa only [taylorCoeffZero_one] using hf.norm_deriv_zetaSchwarzMap_zero_lt_one hq
  set μ : ℝ := (4 + 4 * q + 2 * q ^ 2) / (q * (1 + q))
  set ν : ℝ := (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 2 * (1 + q))
  obtain ⟨hμ, hν, _⟩ := qStarlike_prokhorovSzynalD1_params hq
  have hps := norm_prokhorovSzynal_taylorCoeffZero_lt_of_four_le hω hb1_lt
    (by rw [abs_of_pos (by linarith)]; exact hμ.le) hν
  have hfac : taylorCoeffZero f 4 =
      ((2 / (q * (1 + q + q ^ 2)) : ℝ) : ℂ) *
        (taylorCoeffZero ω 3 + (μ : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          (ν : ℂ) * taylorCoeffZero ω 1 ^ 3) := by
    rw [qStarlike_taylorCoeffZero_four_eq hq hf]; dsimp only [μ, ν]; push_cast
    field_simp [q_ne_zero_c hq, one_add_q_ne_zero_c hq, one_add_q_sq_ne_zero_c hq]; ring
  have hq0 := hq.1
  have hscale_pos : 0 < 2 / (q * (1 + q + q ^ 2)) := by positivity
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le]
  have hrhs : (2 / (q * (1 + q + q ^ 2))) * ν =
      2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) := by
    dsimp only [ν]
    field_simp [hq0.ne', (show 1 + q ≠ 0 by linarith), (show 1 + q + q ^ 2 ≠ 0 by nlinarith)]
  rw [← hrhs]
  exact mul_lt_mul_of_pos_left hps hscale_pos

/-- **Theorem 3.1 ($a_4$).** Every `f ∈ IsQStarlike q` (`q ∈ Set.Ioo 0 1`) satisfies
`‖taylorCoeffZero f 4‖ ≤ 2 * (4 + 4 q + 3 q² + q³) / (q³ (1 + q + q²) (1 + q))`. -/
theorem qStarlike_norm_taylorCoeffZero_four_le {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    ‖taylorCoeffZero f 4‖ ≤
      2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) :=
  (qStarlike_norm_taylorCoeffZero_four_lt hq hf).le

/-- **Remark 3 ($a_2$ limit).** As `q → 1⁻`, `2 / q → 2`. -/
theorem tendsto_qStarlike_bound_two_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ 2 / q) (𝓝[<] (1 : ℝ)) (𝓝 (2 : ℝ)) := by
  have h : ContinuousAt (fun q : ℝ ↦ 2 / q) 1 := continuousAt_const.div continuousAt_id one_ne_zero
  convert h.tendsto.mono_left nhdsWithin_le_nhds; norm_num

/-- **Remark 3 ($a_3$ limit).** As `q → 1⁻`, `(4 + 2 * q) / (q ^ 2 * (1 + q)) → 3`. -/
theorem tendsto_qStarlike_bound_three_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ (4 + 2 * q) / (q ^ 2 * (1 + q))) (𝓝[<] (1 : ℝ)) (𝓝 (3 : ℝ)) := by
  have h : ContinuousAt (fun q : ℝ ↦ (4 + 2 * q) / (q ^ 2 * (1 + q))) 1 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      ((continuousAt_id.pow 2).mul (continuousAt_const.add continuousAt_id)) (by norm_num)
  convert h.tendsto.mono_left nhdsWithin_le_nhds; norm_num

/-- **Remark 3 ($a_4$ limit).** As `q → 1⁻`,
`2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) → 4`. -/
theorem tendsto_qStarlike_bound_four_nhdsLT_one :
    Tendsto
      (fun q : ℝ ↦ 2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q)))
      (𝓝[<] (1 : ℝ)) (𝓝 (4 : ℝ)) := by
  have h : ContinuousAt
      (fun q : ℝ ↦ 2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q)))
      1 :=
    (continuousAt_const.mul
      (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
        (continuousAt_const.mul (continuousAt_id.pow 2))).add (continuousAt_id.pow 3))).div
      (((continuousAt_id.pow 3).mul ((continuousAt_const.add continuousAt_id).add
        (continuousAt_id.pow 2))).mul (continuousAt_const.add continuousAt_id)) (by norm_num)
  convert h.tendsto.mono_left nhdsWithin_le_nhds; norm_num

end InitialCoefficients

/-! ### 3. Proposed Extremal Function (12), Remark 4, and Non-Analyticity Disproof -/

section PaperExtremalFun

/-- The infinite product $z \prod_{k=0}^\infty \frac{q - q^{k+1} z}{q - q^k (2 - q) z} =
\frac{z (z; q)_\infty}{(\frac{2 - q}{q} z; q)_\infty}$ proposed in Equation (12) of
`arXiv:2508.03223v2`. It is holomorphic on `Metric.ball 0 (q / (2 - q))`, with a pole at
$z_0 = q / (2 - q) \in \mathbb{D}$. -/
noncomputable def paperExtremalFun (q : ℝ) (z : ℂ) : ℂ :=
  z * TauCeti.qPochhammerInf z (q : ℂ) /
    TauCeti.qPochhammerInf ((((2 - q) / q : ℝ) : ℂ) * z) (q : ℂ)

/-- Function-level unfolding of `paperExtremalFun`. -/
theorem paperExtremalFun_def (q : ℝ) :
    paperExtremalFun q = fun z ↦
      z * TauCeti.qPochhammerInf z (q : ℂ) /
        TauCeti.qPochhammerInf ((((2 - q) / q : ℝ) : ℂ) * z) (q : ℂ) := by
  ext z; rw [paperExtremalFun]

/-- Pointwise evaluation formula for `paperExtremalFun`. -/
@[simp, grind =]
theorem paperExtremalFun_apply (q : ℝ) (z : ℂ) :
    paperExtremalFun q z =
      z * TauCeti.qPochhammerInf z (q : ℂ) /
        TauCeti.qPochhammerInf ((((2 - q) / q : ℝ) : ℂ) * z) (q : ℂ) := by
  rw [paperExtremalFun]

/-- Each factor of the infinite product in Equation (12) simplifies to the corresponding
$q$-Pochhammer ratio when `q ≠ 0`. -/
theorem paperExtremalFun_factor_eq {q : ℝ} (hq0 : q ≠ 0) (z : ℂ) (k : ℕ) :
    ((q : ℂ) - (q : ℂ) ^ (k + 1) * z) / ((q : ℂ) - (q : ℂ) ^ k * (2 - (q : ℂ)) * z) =
      (1 - z * (q : ℂ) ^ k) / (1 - ((((2 - q) / q : ℝ) : ℂ) * z) * (q : ℂ) ^ k) := by
  have hqc : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0
  rw [show (q : ℂ) - (q : ℂ) ^ (k + 1) * z = (q : ℂ) * (1 - z * (q : ℂ) ^ k) by
      rw [pow_succ']; ring,
    show (q : ℂ) - (q : ℂ) ^ k * (2 - (q : ℂ)) * z =
      (q : ℂ) * (1 - ((((2 - q) / q : ℝ) : ℂ) * z) * (q : ℂ) ^ k) by
      push_cast; field_simp [hqc],
    mul_div_mul_left _ _ hqc]

private lemma paperExtremalFun_den_ne_zero {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (q / (2 - q))) :
    TauCeti.qPochhammerInf ((((2 - q) / q : ℝ) : ℂ) * z) (q : ℂ) ≠ 0 := by
  have h2q : 0 < 2 - q := by linarith [hq.2]
  refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_ofReal_q_lt_one hq) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos h2q hq.1).le]
  calc ((2 - q) / q) * ‖z‖ < ((2 - q) / q) * (q / (2 - q)) :=
        mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) (div_pos h2q hq.1)
    _ = 1 := by field_simp [hq.1.ne', h2q.ne']

/-- On `Metric.ball (0 : ℂ) (q / (2 - q))`, the finite partial products of Equation (12) converge
to `paperExtremalFun q z`. -/
theorem tendsto_prod_paperExtremalFun {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (q / (2 - q))) :
    Tendsto
      (fun N : ℕ ↦ z * ∏ k ∈ Finset.range N,
        ((q : ℂ) - (q : ℂ) ^ (k + 1) * z) / ((q : ℂ) - (q : ℂ) ^ k * (2 - (q : ℂ)) * z))
      atTop (𝓝 (paperExtremalFun q z)) := by
  have hq_lt := norm_ofReal_q_lt_one hq
  have hterm : (fun N : ℕ ↦ z * ∏ k ∈ Finset.range N,
      ((q : ℂ) - (q : ℂ) ^ (k + 1) * z) / ((q : ℂ) - (q : ℂ) ^ k * (2 - (q : ℂ)) * z)) =
      fun N : ℕ ↦ z * TauCeti.qPochhammer z (q : ℂ) N /
        TauCeti.qPochhammer ((((2 - q) / q : ℝ) : ℂ) * z) (q : ℂ) N := by
    ext N
    rw [Finset.prod_congr rfl fun k _ ↦ paperExtremalFun_factor_eq hq.1.ne' z k,
      Finset.prod_div_distrib, ← TauCeti.qPochhammer_def, ← TauCeti.qPochhammer_def, mul_div_assoc]
  rw [hterm, paperExtremalFun_apply]
  exact ((TauCeti.tendsto_qPochhammer hq_lt z).const_mul z).div
    (TauCeti.tendsto_qPochhammer hq_lt _) (paperExtremalFun_den_ne_zero hq hz)

/-- For `q ∈ Set.Ioo 0 1`, `paperExtremalFun q` is holomorphic on `Metric.ball 0 (q / (2 - q))`. -/
theorem differentiableOn_paperExtremalFun {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (paperExtremalFun q) (Metric.ball 0 (q / (2 - q))) := by
  have hq_lt := norm_ofReal_q_lt_one hq
  rw [paperExtremalFun_def]
  exact (differentiableOn_id.mul
    (TauCeti.differentiable_qPochhammerInf_left hq_lt).differentiableOn).div
    (((TauCeti.differentiable_qPochhammerInf_left hq_lt).comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn)
    fun _ hz ↦ paperExtremalFun_den_ne_zero hq hz

/-- `paperExtremalFun q` vanishes at `0`. -/
theorem paperExtremalFun_zero (q : ℝ) : paperExtremalFun q 0 = 0 := by
  simp [paperExtremalFun_apply]

/-- For `q ∈ Set.Ioo 0 1`, `deriv (paperExtremalFun q) 0 = 1`. -/
theorem deriv_paperExtremalFun_zero {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (paperExtremalFun q) 0 = 1 := by
  have hr : 0 < q / (2 - q) := div_pos hq.1 (by linarith [hq.2])
  have hq_lt := norm_ofReal_q_lt_one hq
  let g : ℂ → ℂ := fun z ↦
    TauCeti.qPochhammerInf z (q : ℂ) /
      TauCeti.qPochhammerInf ((((2 - q) / q : ℝ) : ℂ) * z) (q : ℂ)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (q / (2 - q))) :=
    (TauCeti.differentiable_qPochhammerInf_left hq_lt).differentiableOn.div
      (((TauCeti.differentiable_qPochhammerInf_left hq_lt).comp
        ((differentiable_const _).mul differentiable_id)).differentiableOn)
      fun _ hz ↦ paperExtremalFun_den_ne_zero hq hz
  rw [show paperExtremalFun q = fun z ↦ z * g z from funext fun z ↦ by
    rw [paperExtremalFun_apply]; dsimp only [g]; rw [mul_div_assoc]]
  have hd := (hasDerivAt_id' (0 : ℂ)).fun_mul
    ((hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt)
  rw [hd.deriv]; simp [g]

/-- **Functional equation (18) for `paperExtremalFun q`.** On `Metric.ball 0 (q / (2 - q))`,
`f (q * z) = f z * (q * (1 + z) - 2 * z) / (1 - z)`. -/
theorem paperExtremalFun_mul_q {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (q / (2 - q))) :
    paperExtremalFun q ((q : ℂ) * z) =
      paperExtremalFun q z * ((q : ℂ) * (1 + z) - 2 * z) / (1 - z) := by
  have hq_lt := norm_ofReal_q_lt_one hq
  have hr_lt : q / (2 - q) < 1 := (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
  have h1z : 1 - z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one ((mem_ball_zero_iff.mp hz).trans hr_lt)).ne_zero
  have hqz : (q : ℂ) * z ∈ Metric.ball (0 : ℂ) (q / (2 - q)) := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hq_lt.le).trans_lt (mem_ball_zero_iff.mp hz)
  have hs1 := TauCeti.qPochhammerInf_eq_mul_shift hq_lt z
  have hs2 := TauCeti.qPochhammerInf_eq_mul_shift hq_lt ((((2 - q) / q : ℝ) : ℂ) * z)
  rw [mul_comm z (q : ℂ)] at hs1
  rw [show ((((2 - q) / q : ℝ) : ℂ) * z) * (q : ℂ) =
    ((((2 - q) / q : ℝ) : ℂ) * ((q : ℂ) * z)) by ring] at hs2
  have hlin : (q : ℂ) * (1 - ((((2 - q) / q : ℝ) : ℂ) * z)) = (q : ℂ) * (1 + z) - 2 * z := by
    push_cast; field_simp [q_ne_zero_c hq]; ring
  rw [paperExtremalFun_apply, paperExtremalFun_apply, div_mul_eq_mul_div, div_div,
    div_eq_div_iff (paperExtremalFun_den_ne_zero hq hqz)
      (mul_ne_zero (paperExtremalFun_den_ne_zero hq hz) h1z), hs1, hs2, ← hlin]
  ring

/-- **Equation (17).** For nonzero `z ∈ Metric.ball 0 (q / (2 - q))`,
`z * QCalculus.qDeriv q (paperExtremalFun q) z / paperExtremalFun q z = (1 + z) / (1 - z)`. -/
theorem mul_qDeriv_paperExtremalFun_div {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (q / (2 - q))) (hz0 : z ≠ 0) :
    z * QCalculus.qDeriv (q : ℂ) (paperExtremalFun q) z / paperExtremalFun q z =
      (1 + z) / (1 - z) := by
  have hq_lt := norm_ofReal_q_lt_one hq
  have hr_lt : q / (2 - q) < 1 := (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
  have h1z : 1 - z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one ((mem_ball_zero_iff.mp hz).trans hr_lt)).ne_zero
  have h1q : 1 - (q : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith [hq.2]
  have hf_ne : paperExtremalFun q z ≠ 0 := by
    rw [paperExtremalFun_apply]
    exact div_ne_zero (mul_ne_zero hz0
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_lt ((mem_ball_zero_iff.mp hz).trans hr_lt)))
      (paperExtremalFun_den_ne_zero hq hz)
  rw [QCalculus.qDeriv_of_ne_zero hz0, paperExtremalFun_mul_q hq hz]
  field_simp [hz0, h1q, h1z, hf_ne]; ring

/-- **Two-term Taylor recurrence for `paperExtremalFun q` (Remark 4).** For `q ∈ Set.Ioo 0 1`
and `n ≥ 1`, `([n]_q - 1) * a_n = (1 + [n - 1]_q) * a_{n - 1}`. -/
theorem taylorCoeffZero_paperExtremalFun_recurrence {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (QAnalogue.qInt (q : ℂ) n - 1) * taylorCoeffZero (paperExtremalFun q) n =
      (1 + QAnalogue.qInt (q : ℂ) (n - 1)) * taylorCoeffZero (paperExtremalFun q) (n - 1) := by
  set f := paperExtremalFun q
  have hr : 0 < q / (2 - q) := div_pos hq.1 (by linarith [hq.2])
  have hq_norm := (norm_ofReal_q_lt_one hq).le
  have hf_diff := differentiableOn_paperExtremalFun hq
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (q / (2 - q)) := mem_ball_self hr
  have hf_an : AnalyticAt ℂ f 0 := hf_diff.analyticAt (isOpen_ball.mem_nhds h0_mem)
  have hfq_an : AnalyticAt ℂ (fun z ↦ f ((q : ℂ) * z)) 0 :=
    (by simpa [mul_zero] using hf_an : AnalyticAt ℂ f ((q : ℂ) * 0)).comp
      (analyticAt_const.fun_mul analyticAt_id)
  have hdiff_an : AnalyticAt ℂ (fun z ↦ f z - f ((q : ℂ) * z)) 0 := hf_an.fun_sub hfq_an
  have heq : (fun z ↦ (f z - f ((q : ℂ) * z)) - z * (f z - f ((q : ℂ) * z))) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (1 - (q : ℂ)) * (f z + z * f z) := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have hr_lt : q / (2 - q) < 1 := (div_lt_one (by linarith [hq.2])).mpr (by linarith [hq.2])
    have h1z : 1 - z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one ((mem_ball_zero_iff.mp hz).trans hr_lt)).ne_zero
    have hmq := paperExtremalFun_mul_q hq hz
    change f ((q : ℂ) * z) = f z * ((q : ℂ) * (1 + z) - 2 * z) / (1 - z) at hmq
    rw [eq_div_iff h1z] at hmq; linear_combination -hmq
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hL : taylorCoeffZero (fun z ↦ (f z - f ((q : ℂ) * z)) - z * (f z - f ((q : ℂ) * z))) n =
      (1 - (q : ℂ)) * (QAnalogue.qInt (q : ℂ) n * taylorCoeffZero f n -
        QAnalogue.qInt (q : ℂ) (n - 1) * taylorCoeffZero f (n - 1)) := by
    rw [taylorCoeffZero_sub_at hdiff_an (hid_an.fun_mul hdiff_an) n,
      taylorCoeffZero_id_mul hdiff_an hn, taylorCoeffZero_sub_at hf_an hfq_an n,
      taylorCoeffZero_sub_at hf_an hfq_an (n - 1),
      taylorCoeffZero_comp_const_mul hr hf_diff hq_norm n,
      taylorCoeffZero_comp_const_mul hr hf_diff hq_norm (n - 1)]
    linear_combination -taylorCoeffZero f n * QAnalogue.one_sub_mul_qInt (q : ℂ) n +
      taylorCoeffZero f (n - 1) * QAnalogue.one_sub_mul_qInt (q : ℂ) (n - 1)
  have hR : taylorCoeffZero (fun z ↦ (1 - (q : ℂ)) * (f z + z * f z)) n =
      (1 - (q : ℂ)) * (taylorCoeffZero f n + taylorCoeffZero f (n - 1)) := by
    rw [taylorCoeffZero_const_mul, taylorCoeffZero_add_at hf_an (hid_an.fun_mul hf_an) n,
      taylorCoeffZero_id_mul hf_an hn]
  have h1q : 1 - (q : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith [hq.2]
  have hcancel := mul_left_cancel₀ h1q (hL.symm.trans ((taylorCoeffZero_congr heq n).trans hR))
  linear_combination hcancel

/-- **Sum recurrence of Remark 4 (line 311).** For `q ∈ Set.Ioo 0 1` and `n ≥ 1`,
`([n]_q - 1) * a_n = 2 * ∑ k ∈ Finset.Ico 1 n, a_k`. -/
theorem taylorCoeffZero_paperExtremalFun_sum_recurrence {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ {n : ℕ}, 1 ≤ n →
      (QAnalogue.qInt (q : ℂ) n - 1) * taylorCoeffZero (paperExtremalFun q) n =
        2 * ∑ k ∈ Finset.Ico 1 n, taylorCoeffZero (paperExtremalFun q) k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [QAnalogue.qInt_one_right]
  | succ m hm ih =>
    have hrec := taylorCoeffZero_paperExtremalFun_recurrence hq (n := m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hrec
    rw [Finset.sum_Ico_succ_top hm, mul_add, ← ih, hrec]; ring

/-- **Closed product formula of Remark 4 (Equation (20)).** For `q ∈ Set.Ioo 0 1` and `n ≥ 1`,
`taylorCoeffZero (paperExtremalFun q) n = ∏ k ∈ Finset.Icc 2 n, (1 + [k - 1]_q) / ([k]_q - 1)`. -/
theorem taylorCoeffZero_paperExtremalFun_eq_prod {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ {n : ℕ}, 1 ≤ n →
      taylorCoeffZero (paperExtremalFun q) n =
        ∏ k ∈ Finset.Icc 2 n,
          (1 + QAnalogue.qInt (q : ℂ) (k - 1)) / (QAnalogue.qInt (q : ℂ) k - 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [taylorCoeffZero_one, deriv_paperExtremalFun_zero hq]
  | succ m hm ih =>
    have hrec := taylorCoeffZero_paperExtremalFun_recurrence hq (n := m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hrec
    have hden_ne : QAnalogue.qInt (q : ℂ) (m + 1) - 1 ≠ 0 := by
      have hreal : QAnalogue.qInt (q : ℂ) (m + 1) - 1 =
          ((QAnalogue.qInt q (m + 1) - 1 : ℝ) : ℂ) := by
        rw [ofReal_sub, ofReal_one]; congr 1; simp [QAnalogue.qInt_def]
      rw [hreal, ofReal_ne_zero]
      have hgt : 1 < QAnalogue.qInt q (m + 1) := by
        rw [QAnalogue.qInt_def, Finset.sum_range_succ']; simp only [pow_zero]
        linarith [Finset.sum_pos (fun k _ ↦ pow_pos hq.1 (k + 1))
          (Finset.nonempty_range_iff.mpr (by omega : m ≠ 0))]
      linarith
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), Nat.add_sub_cancel, mul_comm, ← ih,
      ← mul_div_assoc, eq_div_iff hden_ne]
    linear_combination hrec

/-- Explicit initial Taylor coefficients of `paperExtremalFun q` (Remark 4):
`a₂ = 2 / q`, `a₃ = (4 + 2 q) / (q² (1 + q))`,
`a₄ = 2 (4 + 4 q + 3 q² + q³) / (q³ (1 + q + q²) (1 + q))`. -/
theorem taylorCoeffZero_paperExtremalFun_two_three_four {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    taylorCoeffZero (paperExtremalFun q) 2 = ((2 / q : ℝ) : ℂ) ∧
      taylorCoeffZero (paperExtremalFun q) 3 = (((4 + 2 * q) / (q ^ 2 * (1 + q)) : ℝ) : ℂ) ∧
      taylorCoeffZero (paperExtremalFun q) 4 =
        ((2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) : ℝ) : ℂ) := by
  have h2 := taylorCoeffZero_paperExtremalFun_eq_prod hq (n := 2) (by decide)
  have h3 := taylorCoeffZero_paperExtremalFun_eq_prod hq (n := 3) (by decide)
  have h4 := taylorCoeffZero_paperExtremalFun_eq_prod hq (n := 4) (by decide)
  rw [show Finset.Icc 2 2 = {2} by decide, Finset.prod_singleton] at h2
  rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by decide)] at h3
  rw [show Finset.Icc 2 4 = {2, 3, 4} by decide, Finset.prod_insert (by decide),
    Finset.prod_pair (by decide)] at h4
  simp only [Nat.reduceSub, QAnalogue.qInt_one_right, qInt_two_eq, qInt_three_eq,
    qInt_four_eq] at h2 h3 h4
  have hd2 : (1 : ℂ) + (q : ℂ) - 1 = (q : ℂ) := by ring
  have hd3 : (1 : ℂ) + (q : ℂ) + (q : ℂ) ^ 2 - 1 = (q : ℂ) * (1 + (q : ℂ)) := by ring
  have hd4 : (1 : ℂ) + (q : ℂ) + (q : ℂ) ^ 2 + (q : ℂ) ^ 3 - 1 =
      (q : ℂ) * (1 + (q : ℂ) + (q : ℂ) ^ 2) := by ring
  rw [hd2] at h2 h3 h4; rw [hd3] at h3 h4; rw [hd4] at h4
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]; push_cast; field_simp [q_ne_zero_c hq]; ring
  · rw [h3]; push_cast; field_simp [q_ne_zero_c hq, one_add_q_ne_zero_c hq]; ring
  · rw [h4]; push_cast
    field_simp [q_ne_zero_c hq, one_add_q_ne_zero_c hq, one_add_q_sq_ne_zero_c hq]; ring

/-- **Pole blowup of Equation (12) inside the unit disc.** For `q ∈ Set.Ioo 0 1`, the point
`z₀ = q / (2 - q)` lies in `Metric.ball (0 : ℂ) 1` and `‖paperExtremalFun q z‖ → ∞` as
`z → z₀` (`z ≠ z₀`). -/
theorem tendsto_norm_paperExtremalFun_atTop {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ((q / (2 - q) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      Tendsto (fun z : ℂ ↦ ‖paperExtremalFun q z‖)
        (𝓝[≠] ((q / (2 - q) : ℝ) : ℂ)) atTop := by
  set z₀ : ℂ := ((q / (2 - q) : ℝ) : ℂ)
  have h2q : 0 < 2 - q := by linarith [hq.2]
  have hqc := q_ne_zero_c hq
  have h2qc : (2 : ℂ) - (q : ℂ) ≠ 0 := by
    rw [← ofReal_ofNat, ← ofReal_sub, ofReal_ne_zero]; exact h2q.ne'
  have hz₀_pos : 0 < q / (2 - q) := div_pos hq.1 h2q
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le]
    exact (div_lt_one h2q).mpr (by linarith [hq.2])
  have hq_lt := norm_ofReal_q_lt_one hq
  let N : ℂ → ℂ := fun z ↦
    -z₀ * (z * TauCeti.qPochhammerInf z (q : ℂ)) /
      TauCeti.qPochhammerInf ((((2 - q) / q : ℝ) : ℂ) * z * (q : ℂ)) (q : ℂ)
  have hden0_ne : TauCeti.qPochhammerInf ((((2 - q) / q : ℝ) : ℂ) * z₀ * (q : ℂ)) (q : ℂ) ≠ 0 := by
    rw [show (((2 - q) / q : ℝ) : ℂ) * z₀ * (q : ℂ) = (q : ℂ) by
      dsimp only [z₀]; push_cast; field_simp [hqc, h2qc]]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_lt hq_lt
  have hN0_ne : N z₀ ≠ 0 := div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hz₀_pos.ne'))
      (mul_ne_zero (ofReal_ne_zero.mpr hz₀_pos.ne')
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_lt (mem_ball_zero_iff.mp hz₀_mem))))
    hden0_ne
  have hN_cont : ContinuousAt N z₀ :=
    (continuousAt_const.mul (continuousAt_id.mul
      (TauCeti.continuous_qPochhammerInf_left hq_lt).continuousAt)).div
      (((TauCeti.continuous_qPochhammerInf_left hq_lt).comp
        (((continuous_const.mul continuous_id).mul continuous_const))).continuousAt) hden0_ne
  have hsub_tend : Tendsto (fun z : ℂ ↦ ‖z - z₀‖) (𝓝[≠] z₀) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ ↦ ‖z - z₀‖) (𝓝 z₀) (𝓝 ‖z₀ - z₀‖) :=
      (continuous_id.sub continuous_const).norm.tendsto z₀
    simpa [sub_self] using h.mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ))
  have hinv_tend : Tendsto (fun z : ℂ ↦ ‖z - z₀‖⁻¹) (𝓝[≠] z₀) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsub_tend,
      eventually_nhdsWithin_of_forall fun z hz ↦
        norm_pos_iff.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz))⟩)
  have hprod_tend := Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hN0_ne)
    ((hN_cont.norm.tendsto).mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ))) hinv_tend
  refine ⟨hz₀_mem, hprod_tend.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z _
  have hfac : (1 : ℂ) - ((((2 - q) / q : ℝ) : ℂ) * z) = -((((2 - q) / q : ℝ) : ℂ) * (z - z₀)) := by
    dsimp only [z₀]; push_cast; field_simp [hqc, h2qc]; ring
  have hinv_c : ((((2 - q) / q : ℝ) : ℂ)) * z₀ = 1 := by
    dsimp only [z₀]; push_cast; field_simp [hqc, h2qc]
  have hval : paperExtremalFun q z = N z / (z - z₀) := by
    rw [paperExtremalFun_apply,
      TauCeti.qPochhammerInf_eq_mul_shift hq_lt ((((2 - q) / q : ℝ) : ℂ) * z), hfac]
    dsimp only [N]
    set c : ℂ := (((2 - q) / q : ℝ) : ℂ)
    set P1 : ℂ := TauCeti.qPochhammerInf z (q : ℂ)
    set P2 : ℂ := TauCeti.qPochhammerInf (c * z * (q : ℂ)) (q : ℂ)
    have hne : -c ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr (div_pos h2q hq.1).ne')
    have hnum : z * P1 = -c * (-z₀ * (z * P1)) := by
      linear_combination -(z * P1) * hinv_c
    have hden : -(c * (z - z₀)) * P2 = -c * (P2 * (z - z₀)) := by ring
    conv_lhs => rw [hnum, hden, mul_div_mul_left _ _ hne]
    rw [div_div]
  rw [hval, norm_div (N z) (z - z₀), div_eq_mul_inv]

/-- For `q ∈ Set.Ioo 0 1`, `paperExtremalFun q` is discontinuous at `z₀ = q / (2 - q)`. -/
theorem not_continuousAt_paperExtremalFun_pole {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ContinuousAt (paperExtremalFun q) ((q / (2 - q) : ℝ) : ℂ) := fun hcont ↦
  not_tendsto_nhds_of_tendsto_atTop (tendsto_norm_paperExtremalFun_atTop hq).2 _
    ((hcont.norm.tendsto).mono_left nhdsWithin_le_nhds)

/-- **Equation (12) is not holomorphic on the unit disc.** For every `q ∈ Set.Ioo 0 1`,
`paperExtremalFun q` fails to be differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem not_differentiableOn_paperExtremalFun_ball {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ DifferentiableOn ℂ (paperExtremalFun q) (Metric.ball 0 1) := fun hdiff ↦
  not_continuousAt_paperExtremalFun_pole hq
    ((hdiff.differentiableAt (isOpen_ball.mem_nhds
      (tendsto_norm_paperExtremalFun_atTop hq).1)).continuousAt)

/-- **Equation (12) does not belong to $S_q^*$.** For every `q ∈ Set.Ioo 0 1`,
`¬ IsQStarlike q (paperExtremalFun q)`. -/
theorem not_isQStarlike_paperExtremalFun {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsQStarlike q (paperExtremalFun q) := fun hf ↦
  not_differentiableOn_paperExtremalFun_ball hq hf.isNormalizedAnalytic.differentiableOn

/-- **Non-extension of Equation (12) to $S_q^*$.** For every `q ∈ Set.Ioo 0 1`, no
function `f ∈ IsQStarlike q` can agree with `paperExtremalFun q` on its disc of convergence
`Metric.ball (0 : ℂ) (q / (2 - q))`. -/
theorem not_exists_isQStarlike_eqOn_paperExtremalFun {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
      Set.EqOn f (paperExtremalFun q) (Metric.ball (0 : ℂ) (q / (2 - q))) := by
  rintro ⟨f, hf, heq⟩
  set r : ℝ := q / (2 - q)
  set z₀ : ℂ := (r : ℂ)
  have hr_pos : 0 < r := div_pos hq.1 (by linarith [hq.2])
  have hf_cont : ContinuousAt f z₀ :=
    (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (tendsto_norm_paperExtremalFun_atTop hq).1)).continuousAt
  have h_real_tend : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] r) (𝓝 z₀) :=
    (Complex.continuous_ofReal.tendsto r).mono_left nhdsWithin_le_nhds
  have h_nhds : Tendsto (fun t : ℝ ↦ ‖f (t : ℂ)‖) (𝓝[<] r) (𝓝 ‖f z₀‖) :=
    hf_cont.norm.tendsto.comp h_real_tend
  have h_tend_ne : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] r) (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h_real_tend, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mem_compl_singleton_iff.mpr (Complex.ofReal_injective.ne (ne_of_lt ht))
  have h_top : Tendsto (fun t : ℝ ↦ ‖f (t : ℂ)‖) (𝓝[<] r) atTop := by
    refine ((tendsto_norm_paperExtremalFun_atTop hq).2.comp h_tend_ne).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr_pos] with t ht
    have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    simp only [Function.comp_apply, heq ht_mem]
  exact not_tendsto_nhds_of_tendsto_atTop h_top _ h_nhds

/-- **Non-attainment of Theorem 3.1 ($a_2$).** No `f ∈ IsQStarlike q` attains `‖a₂‖ = 2 / q`. -/
theorem not_exists_isQStarlike_norm_taylorCoeffZero_two_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧ ‖taylorCoeffZero f 2‖ = 2 / q := by
  rintro ⟨f, hf, heq⟩; exact (qStarlike_norm_taylorCoeffZero_two_lt hq hf).ne heq

/-- **Non-attainment of Theorem 3.1 ($a_3$).** No `f ∈ IsQStarlike q` attains
`‖a₃‖ = (4 + 2 * q) / (q ^ 2 * (1 + q))`. -/
theorem not_exists_isQStarlike_norm_taylorCoeffZero_three_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
      ‖taylorCoeffZero f 3‖ = (4 + 2 * q) / (q ^ 2 * (1 + q)) := by
  rintro ⟨f, hf, heq⟩; exact (qStarlike_norm_taylorCoeffZero_three_lt hq hf).ne heq

/-- **Non-attainment of Theorem 3.1 ($a_4$).** No `f ∈ IsQStarlike q` attains
`‖a₄‖ = 2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q))`. -/
theorem not_exists_isQStarlike_norm_taylorCoeffZero_four_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
      ‖taylorCoeffZero f 4‖ =
        2 * (4 + 4 * q + 3 * q ^ 2 + q ^ 3) / (q ^ 3 * (1 + q + q ^ 2) * (1 + q)) := by
  rintro ⟨f, hf, heq⟩; exact (qStarlike_norm_taylorCoeffZero_four_lt hq hf).ne heq

end PaperExtremalFun

end Papers.arxiv_2508_03223
