module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.ElementaryWaves
public import Papers.arxiv_2502_17205.ShockWaves
public import Papers.arxiv_2502_17205.Diagonalization
public import Papers.arxiv_2502_17205.RiemannCase1
public import Papers.arxiv_2502_17205.RiemannCase2
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_17205.EntropyPairs

/-!
# Complete Riemann Solver, Wave-Speed Ordering, and Self-Similar Profile (Sections 5.2, 6.1)

Formalizes the fourth-wave classification (`4Srelations`), four-regime wave-speed ordering
(Cases 1(a), 1(b), 2(a), 2(b)), centered 2-rarefaction fan profile, complete self-similar
Riemann solution $\mathbf{U}(x/t)$, Section 6.1 left-state admissibility, and non-vacuity
witnesses in Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow
with a perfectly soluble anti-surfactant* (`arXiv:2502.17205`, DOI `10.1137/25m1736992`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

/-! ### Fourth-wave classification (`4Srelations`) -/

/-- Critical threshold $\sqrt{g_L g_R q_R / q_L}$ separating $S_4$ from $R_4$ (`4Srelations`). -/
def fourthWaveThresh (UL UR : State) : ℝ :=
  Real.sqrt (UL 2 * UR 2 * UR 3 / UL 3)

lemma fourthWaveThresh_def (UL UR : State) :
    fourthWaveThresh UL UR = Real.sqrt (UL 2 * UR 2 * UR 3 / UL 3) := by
  unfold fourthWaveThresh; rfl

theorem fourthWave_shock_iff {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    {gM : ℝ} (hgM : 0 < gM) :
    (fourthWaveThresh UL UR < gM ↔
      UR 2 * UR 3 < riemannURStar UL UR gM 2 * riemannURStar UL UR gM 3) ∧
    (UR 2 * UR 3 < riemannURStar UL UR gM 2 * riemannURStar UL UR gM 3 ↔
      InShock4Curve (riemannURStar UL UR gM) UR) := by
  have hprod := riemannURStar_prod_two_three hUL hUR gM
  have hdiv := riemannURStar_div_three_two hUL hUR hgM.ne'
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨_, _, hgL, hqL, _⟩; rcases hUR with ⟨_, _, hgR, hqR, _⟩
  refine ⟨?_, by rw [inShock4Curve_iff]; exact ⟨fun h ↦ ⟨hdiv.symm, by simp, by simp, h⟩,
    fun h ↦ h.2.2.2⟩⟩
  rw [fourthWaveThresh_def, hprod]; constructor
  · intro hlt
    have hlt2 : UL 2 * UR 2 * UR 3 / UL 3 < gM ^ 2 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ UL 2 * UR 2 * UR 3 / UL 3),
        Real.sqrt_nonneg (UL 2 * UR 2 * UR 3 / UL 3)]
    rw [div_lt_iff₀ hqL] at hlt2; rw [mul_div_assoc', lt_div_iff₀ hgL]; linarith
  · intro hlt; rw [mul_div_assoc', lt_div_iff₀ hgL] at hlt; nth_rw 1 [← Real.sqrt_sq hgM.le]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_iff₀ hqL).mpr (by linarith))

theorem fourthWave_rarefaction_iff {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) {gM : ℝ} (hgM : 0 < gM) :
    (gM ≤ fourthWaveThresh UL UR ↔
      riemannURStar UL UR gM 2 * riemannURStar UL UR gM 3 ≤ UR 2 * UR 3) ∧
    (riemannURStar UL UR gM 2 * riemannURStar UL UR gM 3 ≤ UR 2 * UR 3 ↔
      InRarefaction4Curve (riemannURStar UL UR gM) UR) := by
  have hdiv : UR 2 / UR 3 = riemannURStar UL UR gM 2 / riemannURStar UL UR gM 3 := by
    simpa [inv_div] using (congrArg Inv.inv (riemannURStar_div_three_two hUL hUR hgM.ne')).symm
  exact ⟨by rw [← not_lt, ← not_lt]; exact not_congr (fourthWave_shock_iff hUL hUR hgM).1,
    by rw [inRarefaction4Curve_iff]; exact ⟨fun h ↦ ⟨hdiv, by simp, by simp, h⟩, fun h ↦ h.2.2.2⟩⟩

/-! ### Four-regime classification (`subsec: 5.1.1`–`5.1.2`) -/

/-- Active Case 1(a) regime ($f_L b_L \le f_R b_R$, fourth wave is a 4-shock $S_4$). -/
def IsCase1a (UL UR : State) : Prop :=
  UL 0 * UL 1 ≤ UR 0 * UR 1 ∧ fourthWaveThresh UL UR < case1GMStar UL UR

/-- Active Case 1(b) regime ($f_L b_L \le f_R b_R$, fourth wave is a 4-rarefaction $R_4$). -/
def IsCase1b (UL UR : State) : Prop :=
  UL 0 * UL 1 ≤ UR 0 * UR 1 ∧ case1GMStar UL UR ≤ fourthWaveThresh UL UR

/-- Active Case 2(a) regime ($f_R b_R < f_L b_L$, fourth wave is a 4-shock $S_4$). -/
def IsCase2a (UL UR : State) : Prop :=
  UR 0 * UR 1 < UL 0 * UL 1 ∧ fourthWaveThresh UL UR < case2GMStar UL UR

/-- Active Case 2(b) regime ($f_R b_R < f_L b_L$, fourth wave is a 4-rarefaction $R_4$). -/
def IsCase2b (UL UR : State) : Prop :=
  UR 0 * UR 1 < UL 0 * UL 1 ∧ case2GMStar UL UR ≤ fourthWaveThresh UL UR

lemma isCase1a_iff (UL UR : State) :
    IsCase1a UL UR ↔ UL 0 * UL 1 ≤ UR 0 * UR 1 ∧ fourthWaveThresh UL UR < case1GMStar UL UR :=
  Iff.rfl

lemma isCase1b_iff (UL UR : State) :
    IsCase1b UL UR ↔ UL 0 * UL 1 ≤ UR 0 * UR 1 ∧ case1GMStar UL UR ≤ fourthWaveThresh UL UR :=
  Iff.rfl

lemma isCase2a_iff (UL UR : State) :
    IsCase2a UL UR ↔ UR 0 * UR 1 < UL 0 * UL 1 ∧ fourthWaveThresh UL UR < case2GMStar UL UR :=
  Iff.rfl

lemma isCase2b_iff (UL UR : State) :
    IsCase2b UL UR ↔ UR 0 * UR 1 < UL 0 * UL 1 ∧ case2GMStar UL UR ≤ fourthWaveThresh UL UR :=
  Iff.rfl

/-- Exhaustive partition into the four wave-fan configurations. -/
theorem riemann_regime_exhaustive (UL UR : State) :
    IsCase1a UL UR ∨ IsCase1b UL UR ∨ IsCase2a UL UR ∨ IsCase2b UL UR := by
  by_cases h1 : UL 0 * UL 1 ≤ UR 0 * UR 1
  · by_cases h4 : fourthWaveThresh UL UR < case1GMStar UL UR
    · exact Or.inl ⟨h1, h4⟩
    · exact Or.inr (Or.inl ⟨h1, le_of_not_gt h4⟩)
  · have h2 : UR 0 * UR 1 < UL 0 * UL 1 := lt_of_not_ge h1
    by_cases h4 : fourthWaveThresh UL UR < case2GMStar UL UR
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h4⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, le_of_not_gt h4⟩))

/-- Unified intermediate depth $g_M^*(\mathbf{U}_L, \mathbf{U}_R)$ for Cases 1 and 2. -/
def riemannGMStar (UL UR : State) : ℝ :=
  if UL 0 * UL 1 ≤ UR 0 * UR 1 then case1GMStar UL UR else case2GMStar UL UR

lemma riemannGMStar_case1 {UL UR : State} (h : UL 0 * UL 1 ≤ UR 0 * UR 1) :
    riemannGMStar UL UR = case1GMStar UL UR := ite_eq_left_iff.mpr fun h' ↦ absurd h h'

lemma riemannGMStar_case2 {UL UR : State} (h : UR 0 * UR 1 < UL 0 * UL 1) :
    riemannGMStar UL UR = case2GMStar UL UR :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h (not_lt_of_ge h')

/-! ### Wave-speed ordering across all four regimes -/

/-- In Case 2 ($f_R b_R < f_L b_L$), $\sigma_2(\mathbf{U}_L^*, \mathbf{U}_M^*) <
\lambda_3(\mathbf{U}_M^*)$. -/
theorem case2_shock2Speed_lt_contact3Speed {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hcase2 : UR 0 * UR 1 < UL 0 * UL 1) :
    shock2Speed (riemannULStar UL UR) (riemannUMStar UL UR (case2GMStar UL UR)) <
      contact3Speed (riemannUMStar UL UR (case2GMStar UL UR)) := by
  have hs := case2GMStar_spec hUL hUR hcase2; set gM := case2GMStar UL UR
  have hprod01 := riemannULStar_prod_zero_one hUL hUR
  have hdiv01 := riemannULStar_div_zero_one hUL hUR
  rcases (inStateSpace_iff _).mp hUL with ⟨hfL, hbL, hgL, _, hfbL⟩
  rcases (inStateSpace_iff _).mp hUR with ⟨hfR, hbR, _, _, _⟩
  rcases (inStateSpace_iff _).mp (riemannULStar_mem_inStateSpace hUL hUR) with ⟨hfS, hbS, _, _, _⟩
  set a := Real.sqrt (UL 0 * UL 1); set b := Real.sqrt (UR 0 * UR 1)
  set d := a - b; set t := gM / UL 2 - 1
  have hb : 0 < b := Real.sqrt_pos.mpr (mul_pos hfR hbR)
  have hd : 0 < d := sub_pos.mpr (Real.sqrt_lt_sqrt (mul_pos hfR hbR).le hcase2)
  have ht : 0 < t := sub_pos.mpr ((one_lt_div hgL).mpr hs.1)
  have ha2 : a ^ 2 = UL 0 * UL 1 := Real.sq_sqrt (mul_pos hfL hbL).le
  have hb2 : b ^ 2 = UR 0 * UR 1 := Real.sq_sqrt (mul_pos hfR hbR).le
  have hab : a * b = Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) := by
    rw [← Real.sqrt_mul (mul_pos hfL hbL).le]; ring_nf
  have hcross1 : riemannULStar UL UR 1 * UR 0 = riemannULStar UL UR 0 * UR 1 := by
    have := (div_eq_div_iff hbS.ne' hbR.ne').mp hdiv01; linarith
  have hcross2 : riemannULStar UL UR 1 * UR 0 = a * b := by
    rw [hab, riemannULStar_one, show Real.sqrt (UL 0 * UL 1 * UR 1 / UR 0) * UR 0 =
        Real.sqrt (UL 0 * UL 1 * UR 1 / UR 0) * Real.sqrt (UR 0 ^ 2) by rw [Real.sqrt_sq hfR.le],
      ← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hfR.ne']
  have hsig2 : shock2Speed (riemannULStar UL UR) (riemannUMStar UL UR gM) =
      (a ^ 2 + a * b + b ^ 2) / 2 := by
    rw [shock2Speed_apply]; simp only [riemannUMStar_zero]
    have h1 : riemannULStar UL UR 0 * riemannULStar UL UR 1 = a ^ 2 := by rw [hprod01, ha2]
    have hnum : riemannULStar UL UR 1 * (riemannULStar UL UR 0 ^ 2 +
        riemannULStar UL UR 0 * UR 0 + UR 0 ^ 2) =
        riemannULStar UL UR 0 * (a ^ 2 + a * b + b ^ 2) := by
      linear_combination riemannULStar UL UR 0 * h1 + riemannULStar UL UR 0 * hcross2 +
        UR 0 * hcross1 - riemannULStar UL UR 0 * hb2
    rw [hnum]; field_simp [hfS.ne', hbS.ne']
  have hgM_eq : gM = (1 + t) * UL 2 := by dsimp [t]; field_simp [hgL.ne']; ring
  have hsig3 : contact3Speed (riemannUMStar UL UR gM) =
      b ^ 2 + (1 + t) ^ 2 * (UL 2 * UL 3) / 2 := by
    rw [contact3Speed_apply]; simp only [riemannUMStar_zero, riemannUMStar_one,
      riemannUMStar_two, riemannUMStar_three, ← hb2, hgM_eq]; field_simp [hgL.ne']
  set P : ℝ := t ^ 3 + 3 * t ^ 2 + 3 * t; have hP : 0 < P := by positivity
  have hcubic : P * (UL 2 * UL 3) = t * a * b + (t + 2) * (a ^ 2 - b ^ 2) := by
    have hF : UL 2 ^ 2 * (P * (UL 2 * UL 3) - (t * a * b + (t + 2) * (a ^ 2 - b ^ 2))) = 0 := by
      rw [← hs.2.1, case2Func_def, hgM_eq, ← hab, ← ha2, ← hb2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hF).resolve_left (sq_pos_of_pos hgL).ne')
  have hpos : 0 < 2 * P * (contact3Speed (riemannUMStar UL UR gM) -
      shock2Speed (riemannULStar UL UR) (riemannUMStar UL UR gM)) := by
    rw [show 2 * P * (contact3Speed (riemannUMStar UL UR gM) -
          shock2Speed (riemannULStar UL UR) (riemannUMStar UL UR gM)) =
        P * (UL 2 * UL 3 - a ^ 2) + P * (b ^ 2 - a * b) +
          (t ^ 2 + 2 * t) * (P * (UL 2 * UL 3)) by rw [hsig2, hsig3]; dsimp [P]; ring,
      hcubic, show P * (UL 2 * UL 3 - a ^ 2) + P * (b ^ 2 - a * b) +
          (t ^ 2 + 2 * t) * (t * a * b + (t + 2) * (a ^ 2 - b ^ 2)) =
        P * (UL 2 * UL 3 - a ^ 2) + (t ^ 3 + 2 * t ^ 2) * b ^ 2 +
          (2 * t ^ 3 + 7 * t ^ 2 + 5 * t) * b * d + (t ^ 3 + 4 * t ^ 2 + 4 * t) * d ^ 2 by
        dsimp [P]; rw [show a = b + d by dsimp [d]; ring]; ring]
    have hgap : 0 < UL 2 * UL 3 - a ^ 2 := by linarith [ha2]
    positivity
  linarith [pos_of_mul_pos_right hpos (by positivity)]

private lemma shock4_bounds {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    {gM : ℝ} (hgM : 0 < gM) (hURs : InStateSpace (riemannURStar UL UR gM))
    (hlt : fourthWaveThresh UL UR < gM) :
    contact3Speed (riemannUMStar UL UR gM) < shock4Speed (riemannURStar UL UR gM) UR ∧
      eigenval4 UR < shock4Speed (riemannURStar UL UR gM) UR ∧
      shock4Speed (riemannURStar UL UR gM) UR < eigenval4 (riemannURStar UL UR gM) := by
  have hs4 := fourthWave_shock_iff hUL hUR hgM; have hS4 := (hs4.1.trans hs4.2).mp hlt
  rw [inShock4Curve_iff] at hS4
  have hL := (laxEntropy4_iff hURs hUR hS4.2.1 hS4.2.2.1 hS4.1).mpr hS4.2.2.2
  have h3 := contact3Speed_eq_eigenval3_right (case1_intermediate_relations hUL hUR gM).2
  exact ⟨by linarith [h3, hL.2.2], hL.1, hL.2.1⟩

private lemma raref4_bounds {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    {gM : ℝ} (hgM : 0 < gM) (hURs : InStateSpace (riemannURStar UL UR gM))
    (hle : gM ≤ fourthWaveThresh UL UR) :
    InRarefaction4Curve (riemannURStar UL UR gM) UR ∧
      contact3Speed (riemannUMStar UL UR gM) < eigenval4 (riemannURStar UL UR gM) ∧
      eigenval4 (riemannURStar UL UR gM) ≤ eigenval4 UR := by
  have hr4 := fourthWave_rarefaction_iff hUL hUR hgM; have hR4 := (hr4.1.trans hr4.2).mp hle
  have h3 := contact3Speed_eq_eigenval3_right (case1_intermediate_relations hUL hUR gM).2
  have he34 := (eigenval_strictMono hURs).2.2
  exact ⟨hR4, by linarith, rarefaction4Speed_mono_of_inRarefaction4Curve hR4⟩

private lemma case1_left_bounds {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    (hAdm : Case1Admissible UL UR) :
    let gM := case1GMStar UL UR; let ULStar := riemannULStar UL UR
    let UMStar := riemannUMStar UL UR gM
    0 < gM ∧ InStateSpace (riemannURStar UL UR gM) ∧ contact1Speed UL < eigenval2 ULStar ∧
      eigenval2 ULStar ≤ eigenval2 UMStar ∧ eigenval2 UMStar < contact3Speed UMStar := by
  have hs := case1GMStar_spec hUL hUR hAdm
  have h1 := contact1Speed_eq_eigenval1_right (case1_intermediate_relations hUL hUR 0).1
  have h12 := (eigenval_strictMono (riemannULStar_mem_inStateSpace hUL hUR)).1
  have h23 := (eigenval_strictMono hs.2.2.2.1).2.1; dsimp only; rw [contact3Speed_eq_eigenval3]
  exact ⟨lt_of_le_of_lt (Real.sqrt_nonneg _) hs.1, hs.2.2.2.2.1, by linarith,
    rarefaction2Speed_mono_of_inRarefaction2Curve hs.2.2.2.2.2, h23⟩

private lemma case2_left_bounds {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    (hcase2 : UR 0 * UR 1 < UL 0 * UL 1) :
    let gM := case2GMStar UL UR; let ULStar := riemannULStar UL UR
    let UMStar := riemannUMStar UL UR gM
    0 < gM ∧ InStateSpace (riemannURStar UL UR gM) ∧
      contact1Speed UL < shock2Speed ULStar UMStar ∧
      shock2Speed ULStar UMStar < contact3Speed UMStar := by
  have hs := case2GMStar_spec hUL hUR hcase2; have hUL' := (inStateSpace_iff _).mp hUL
  have h1 := contact1Speed_eq_eigenval1_right (case1_intermediate_relations hUL hUR 0).1
  exact ⟨lt_trans hUL'.2.2.1 hs.1, hs.2.2.2.1,
    by linarith [(case2GMStar_laxEntropy2 hUL hUR hcase2).2.2],
    case2_shock2Speed_lt_contact3Speed hUL hUR hcase2⟩

/-- Complete wave-speed ordering in Case 1(a) ($J_1 + R_2 + J_3 + S_4$). -/
theorem riemann_speed_order_case1a {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hAdm : Case1Admissible UL UR)
    (hlt : fourthWaveThresh UL UR < case1GMStar UL UR) :
    let gM := case1GMStar UL UR; let ULStar := riemannULStar UL UR
    let UMStar := riemannUMStar UL UR gM; let URStar := riemannURStar UL UR gM
    contact1Speed UL < eigenval2 ULStar ∧ eigenval2 ULStar ≤ eigenval2 UMStar ∧
      eigenval2 UMStar < contact3Speed UMStar ∧ contact3Speed UMStar < shock4Speed URStar UR ∧
      eigenval4 UR < shock4Speed URStar UR ∧ shock4Speed URStar UR < eigenval4 URStar := by
  obtain ⟨hgM, hURs, h12, h2M, h23⟩ := case1_left_bounds hUL hUR hAdm
  obtain ⟨h34, h4l, h4u⟩ := shock4_bounds hUL hUR hgM hURs hlt; exact ⟨h12, h2M, h23, h34, h4l, h4u⟩

/-- Complete wave-speed ordering in Case 1(b) ($J_1 + R_2 + J_3 + R_4$). -/
theorem riemann_speed_order_case1b {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hAdm : Case1Admissible UL UR)
    (hle : case1GMStar UL UR ≤ fourthWaveThresh UL UR) :
    let gM := case1GMStar UL UR; let ULStar := riemannULStar UL UR
    let UMStar := riemannUMStar UL UR gM; let URStar := riemannURStar UL UR gM
    contact1Speed UL < eigenval2 ULStar ∧ eigenval2 ULStar ≤ eigenval2 UMStar ∧
      eigenval2 UMStar < contact3Speed UMStar ∧ contact3Speed UMStar < eigenval4 URStar ∧
      eigenval4 URStar ≤ eigenval4 UR := by
  obtain ⟨hgM, hURs, h12, h2M, h23⟩ := case1_left_bounds hUL hUR hAdm
  obtain ⟨_, h34, h44⟩ := raref4_bounds hUL hUR hgM hURs hle; exact ⟨h12, h2M, h23, h34, h44⟩

/-- Complete wave-speed ordering in Case 2(a) ($J_1 + S_2 + J_3 + S_4$). -/
theorem riemann_speed_order_case2a {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hcase2 : UR 0 * UR 1 < UL 0 * UL 1)
    (hlt : fourthWaveThresh UL UR < case2GMStar UL UR) :
    let gM := case2GMStar UL UR; let ULStar := riemannULStar UL UR
    let UMStar := riemannUMStar UL UR gM; let URStar := riemannURStar UL UR gM
    contact1Speed UL < shock2Speed ULStar UMStar ∧
      shock2Speed ULStar UMStar < contact3Speed UMStar ∧
      contact3Speed UMStar < shock4Speed URStar UR ∧
      eigenval4 UR < shock4Speed URStar UR ∧ shock4Speed URStar UR < eigenval4 URStar := by
  obtain ⟨hgM, hURs, h12, h23⟩ := case2_left_bounds hUL hUR hcase2
  obtain ⟨h34, h4l, h4u⟩ := shock4_bounds hUL hUR hgM hURs hlt; exact ⟨h12, h23, h34, h4l, h4u⟩

/-- Complete wave-speed ordering in Case 2(b) ($J_1 + S_2 + J_3 + R_4$). -/
theorem riemann_speed_order_case2b {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hcase2 : UR 0 * UR 1 < UL 0 * UL 1)
    (hle : case2GMStar UL UR ≤ fourthWaveThresh UL UR) :
    let gM := case2GMStar UL UR; let ULStar := riemannULStar UL UR
    let UMStar := riemannUMStar UL UR gM; let URStar := riemannURStar UL UR gM
    contact1Speed UL < shock2Speed ULStar UMStar ∧
      shock2Speed ULStar UMStar < contact3Speed UMStar ∧
      contact3Speed UMStar < eigenval4 URStar ∧ eigenval4 URStar ≤ eigenval4 UR := by
  obtain ⟨hgM, hURs, h12, h23⟩ := case2_left_bounds hUL hUR hcase2
  obtain ⟨_, h34, h44⟩ := raref4_bounds hUL hUR hgM hURs hle; exact ⟨h12, h23, h34, h44⟩

/-! ### Centered 2-rarefaction fan profile $R_2$ -/

/-- Centered 2-rarefaction fan $\mathbf{U}_{R_2}(\mathbf{U}_l, \xi)$ solving
$\lambda_2(\mathbf{U}) = \frac{3}{2} f b = \xi$ along $R_2(\mathbf{U}_l)$. -/
def rarefaction2Fan (Ul : State) (xi : ℝ) : State :=
  let u := (2 / 3 : ℝ) * xi; let v := solveV u (riemannInv4 Ul)
  mkState (Real.sqrt (u * Ul 0 / Ul 1)) (Real.sqrt (u * Ul 1 / Ul 0))
    (Real.sqrt (v * Ul 2 / Ul 3)) (Real.sqrt (v * Ul 3 / Ul 2))

@[simp] lemma rarefaction2Fan_zero (Ul : State) (xi : ℝ) :
    rarefaction2Fan Ul xi 0 = Real.sqrt (2 / 3 * xi * Ul 0 / Ul 1) := by simp [rarefaction2Fan]
@[simp] lemma rarefaction2Fan_one (Ul : State) (xi : ℝ) :
    rarefaction2Fan Ul xi 1 = Real.sqrt (2 / 3 * xi * Ul 1 / Ul 0) := by simp [rarefaction2Fan]
@[simp] lemma rarefaction2Fan_two (Ul : State) (xi : ℝ) :
    rarefaction2Fan Ul xi 2 = Real.sqrt (solveV (2 / 3 * xi) (riemannInv4 Ul) * Ul 2 / Ul 3) := by
  simp [rarefaction2Fan]
@[simp] lemma rarefaction2Fan_three (Ul : State) (xi : ℝ) :
    rarefaction2Fan Ul xi 3 = Real.sqrt (solveV (2 / 3 * xi) (riemannInv4 Ul) * Ul 3 / Ul 2) := by
  simp [rarefaction2Fan]

private lemma sqrt_prod_ratio {x y u v : ℝ} (hx : 0 < x) (hv : v ≠ 0) (h : x * v = u * y) :
    Real.sqrt (x * y * u / v) = x := by
  nth_rw 2 [← Real.sqrt_sq hx.le]; congr 1
  rw [div_eq_iff hv, show x ^ 2 * v = x * (x * v) by ring, h]; ring

private lemma rarefaction2Fan_eval_at {Ul U : State} (hUl : InStateSpace Ul) (hU : InStateSpace U)
    (hf_r : U 0 / U 1 = Ul 0 / Ul 1) (hg_r : U 2 / U 3 = Ul 2 / Ul 3)
    (heta : riemannInv4 U = riemannInv4 Ul) : rarefaction2Fan Ul (eigenval2 U) = U := by
  have hW := (inRiemannSpace_iff _).mp (riemannInvMap_mem_inRiemannSpace hU)
  simp only [riemannInvMap_one, riemannInvMap_three, riemannInv2_apply] at hW
  rcases (inStateSpace_iff _).mp hUl with ⟨hfl, hbl, hgl, hql, _⟩
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, hfg⟩
  have hu_eq : (2 / 3 : ℝ) * eigenval2 U = U 0 * U 1 := by simp [eigenval2_apply]; ring
  have hv_eq : solveV ((2 / 3 : ℝ) * eigenval2 U) (riemannInv4 Ul) = U 2 * U 3 := by
    rw [hu_eq]; exact solveV_unique (mul_pos hf hb) (by rw [← heta]; exact hW.2.2.2) hfg
      (by rw [← heta, riemannInv4_apply])
  have hc1 : U 0 * Ul 1 = Ul 0 * U 1 := (div_eq_div_iff hb.ne' hbl.ne').mp hf_r
  have hc2 : U 2 * Ul 3 = Ul 2 * U 3 := (div_eq_div_iff hq.ne' hql.ne').mp hg_r
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, rarefaction2Fan_zero, hu_eq]
    exact sqrt_prod_ratio hf hbl.ne' hc1
  · simp only [Fin.isValue, Fin.mk_one, rarefaction2Fan_one, hu_eq]
    rw [mul_comm (U 0) (U 1)]; exact sqrt_prod_ratio hb hfl.ne' (by linarith [hc1])
  · simp only [Fin.reduceFinMk, rarefaction2Fan_two, hv_eq]
    exact sqrt_prod_ratio hg hql.ne' hc2
  · simp only [Fin.reduceFinMk, rarefaction2Fan_three, hv_eq]
    rw [mul_comm (U 2) (U 3)]; exact sqrt_prod_ratio hq hgl.ne' (by linarith [hc2])

theorem rarefaction2Fan_left {Ul : State} (hUl : InStateSpace Ul) :
    rarefaction2Fan Ul (eigenval2 Ul) = Ul := rarefaction2Fan_eval_at hUl hUl rfl rfl rfl

theorem rarefaction2Fan_right {Ul Ur : State} (hUl : InStateSpace Ul) (hUr : InStateSpace Ur)
    (hR2 : InRarefaction2Curve Ul Ur) : rarefaction2Fan Ul (eigenval2 Ur) = Ur := by
  rw [inRarefaction2Curve_iff] at hR2
  exact rarefaction2Fan_eval_at hUl hUr hR2.1 hR2.2.1
    (by rw [riemannInv4_apply, riemannInv4_apply]; exact hR2.2.2.1)

private lemma sqrt_mul_ratio {u a b : ℝ} (hu : 0 < u) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (u * a / b) * Real.sqrt (u * b / a) = u := by
  rw [← Real.sqrt_mul (by positivity),
    show u * a / b * (u * b / a) = u ^ 2 by field_simp [ha.ne', hb.ne'], Real.sqrt_sq hu.le]

private lemma sqrt_div_ratio {u a b : ℝ} (hu : 0 < u) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (u * a / b) / Real.sqrt (u * b / a) = a / b := by
  rw [← Real.sqrt_div (by positivity),
    show u * a / b / (u * b / a) = (a / b) ^ 2 by field_simp [ha.ne', hb.ne'],
    Real.sqrt_sq (div_pos ha hb).le]

theorem rarefaction2Fan_spec {Ul Ur : State} (hUl : InStateSpace Ul) (hUr : InStateSpace Ur)
    (hR2 : InRarefaction2Curve Ul Ur) {xi : ℝ} (hlo : eigenval2 Ul ≤ xi)
    (hhi : xi ≤ eigenval2 Ur) :
    InStateSpace (rarefaction2Fan Ul xi) ∧ InRarefaction2Curve Ul (rarefaction2Fan Ul xi) ∧
      eigenval2 (rarefaction2Fan Ul xi) = xi := by
  have hWr := (inRiemannSpace_iff _).mp (riemannInvMap_mem_inRiemannSpace hUr)
  simp only [riemannInvMap_one, riemannInvMap_three, riemannInv2_apply] at hWr
  rw [inRarefaction2Curve_iff] at hR2
  have heta_eq : riemannInv4 Ur = riemannInv4 Ul := by
    rw [riemannInv4_apply, riemannInv4_apply]; exact hR2.2.2.1
  rcases (inStateSpace_iff _).mp hUl with ⟨hfl, hbl, hgl, hql, _⟩
  set u : ℝ := (2 / 3 : ℝ) * xi
  have hu_ge : Ul 0 * Ul 1 ≤ u := by simp only [u, eigenval2_apply] at *; linarith
  have hu_le : u ≤ Ur 0 * Ur 1 := by simp only [u, eigenval2_apply] at *; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos hfl hbl) hu_ge
  have heta_lt : 2 * u ^ (3 / 4 : ℝ) < riemannInv4 Ul := by
    have := Real.rpow_le_rpow hu_pos.le hu_le (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith [hWr.2.2.2, heta_eq]
  obtain ⟨huv, heta⟩ := solveV_spec hu_pos heta_lt
  set v : ℝ := solveV u (riemannInv4 Ul); have hv_pos : 0 < v := lt_trans hu_pos huv
  have hfb : rarefaction2Fan Ul xi 0 * rarefaction2Fan Ul xi 1 = u := by
    rw [rarefaction2Fan_zero, rarefaction2Fan_one]; exact sqrt_mul_ratio hu_pos hfl hbl
  have hgq : rarefaction2Fan Ul xi 2 * rarefaction2Fan Ul xi 3 = v := by
    rw [rarefaction2Fan_two, rarefaction2Fan_three]; exact sqrt_mul_ratio hv_pos hgl hql
  refine ⟨?_, ?_, by simp only [eigenval2_apply, mul_assoc, hfb, u]; ring⟩
  · rw [inStateSpace_iff, hfb, hgq]
    exact ⟨by rw [rarefaction2Fan_zero]; positivity, by rw [rarefaction2Fan_one]; positivity,
      by rw [rarefaction2Fan_two]; positivity, by rw [rarefaction2Fan_three]; positivity, huv⟩
  · rw [inRarefaction2Curve_iff]
    exact ⟨by rw [rarefaction2Fan_zero, rarefaction2Fan_one]; exact sqrt_div_ratio hu_pos hfl hbl,
      by rw [rarefaction2Fan_two, rarefaction2Fan_three]; exact sqrt_div_ratio hv_pos hgl hql,
      by rw [hfb, hgq, ← riemannInv4_apply Ul]; exact heta, by rw [hfb]; exact hu_ge⟩

private lemma rarefaction2Fan_eq_invRiemannInvMap {Ul : State} (hUl : InStateSpace Ul)
    (xi : ℝ) :
    rarefaction2Fan Ul xi =
      invRiemannInvMap (mkState (Ul 1 / Ul 0) ((2 / 3 : ℝ) * xi) (Ul 3 / Ul 2)
        (riemannInv4 Ul)) := by
  have hUl' := (inStateSpace_iff _).mp hUl
  have hf0 : Ul 0 ≠ 0 := hUl'.1.ne'; have hg0 : Ul 2 ≠ 0 := hUl'.2.2.1.ne'
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, rarefaction2Fan_zero, invRiemannInvMap_zero,
      mkState_zero, mkState_one]
    congr 1; field_simp
  · simp only [Fin.mk_one, Fin.isValue, rarefaction2Fan_one, invRiemannInvMap_one,
      mkState_zero, mkState_one]
    congr 1; field_simp
  · simp only [Fin.reduceFinMk, rarefaction2Fan_two, invRiemannInvMap_two,
      mkState_one, mkState_two, mkState_three]
    congr 1; field_simp
  · simp only [Fin.reduceFinMk, rarefaction2Fan_three, invRiemannInvMap_three,
      mkState_one, mkState_two, mkState_three]
    congr 1; field_simp

private lemma hasDerivAt_rarefaction2Fan {Ul : State} (hUl : InStateSpace Ul) {xi : ℝ}
    (hu : 0 < (2 / 3 : ℝ) * xi)
    (heta : 2 * ((2 / 3 : ℝ) * xi) ^ (3 / 4 : ℝ) < riemannInv4 Ul) :
    let U := rarefaction2Fan Ul xi
    HasDerivAt (rarefaction2Fan Ul)
      (((2 / 3 : ℝ) / dotProduct (gradRiemannInv2 U) (rightEigenvector2 U)) •
        rightEigenvector2 U) xi := by
  have hUl' := (inStateSpace_iff _).mp hUl
  let W : ℝ → State := fun s ↦
    mkState (Ul 1 / Ul 0) ((2 / 3 : ℝ) * s) (Ul 3 / Ul 2) (riemannInv4 Ul)
  have hW : InRiemannSpace (W xi) := by
    rw [inRiemannSpace_iff]; dsimp only [W]
    simp only [mkState_zero, mkState_one, mkState_two, mkState_three]
    exact ⟨div_pos hUl'.2.1 hUl'.1, hu, div_pos hUl'.2.2.2.1 hUl'.2.2.1, heta⟩
  have hU : InStateSpace (invRiemannInvMap (W xi)) := invRiemannInvMap_mem_inStateSpace hW
  have hU_eq : invRiemannInvMap (W xi) = rarefaction2Fan Ul xi :=
    (rarefaction2Fan_eq_invRiemannInvMap hUl xi).symm
  have hW_deriv : HasDerivAt W ((2 / 3 : ℝ) • Pi.single 1 1) xi := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt (fun s : ℝ ↦ fun i : Fin 4 ↦ W s i)
        (ContinuousLinearMap.pi fun i : Fin 4 ↦
          ContinuousLinearMap.toSpanSingleton ℝ
            (((2 / 3 : ℝ) • Pi.single (M := fun _ : Fin 4 ↦ ℝ) 1 1) i)) xi := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · simpa [W] using (hasDerivAt_const xi (Ul 1 / Ul 0)).hasFDerivAt
      · simpa [W] using (((hasDerivAt_id xi).const_mul (2 / 3 : ℝ)).congr_deriv
          (by ring)).hasFDerivAt
      · simpa [W] using (hasDerivAt_const xi (Ul 3 / Ul 2)).hasFDerivAt
      · simpa [W] using (hasDerivAt_const xi (riemannInv4 Ul)).hasFDerivAt
    exact hpi.congr_fderiv (by ext s; simp [ContinuousLinearMap.toSpanSingleton_apply])
  have hcomp :=
    ((hasFDerivAt_invRiemannInvMap hW).comp_hasDerivAt xi hW_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ rarefaction2Fan_eq_invRiemannInvMap hUl s)
  set U := invRiemannInvMap (W xi)
  have hsymm : (riemannInvCLE hU).symm ((2 / 3 : ℝ) • Pi.single 1 1) =
      ((2 / 3 : ℝ) / dotProduct (gradRiemannInv2 U) (rightEigenvector2 U)) •
        rightEigenvector2 U := by
    rw [map_smul, riemannInvCLE_symm_single hU 1, smul_smul, mul_one_div]
  rw [ContinuousLinearEquiv.coe_coe, hsymm, hU_eq] at hcomp
  exact hcomp

/-- Inside the 2-rarefaction fan ($t > 0$, $\lambda_2(\mathbf{U}_l) \le x/t$, and
$2(\frac{2}{3}x/t)^{3/4} < \eta_l$), the self-similar profile
$\mathbf{U}(x, t) = \mathbf{U}_{R_2}(\mathbf{U}_l, x/t)$ is a classical solution of the
quasilinear system $\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$. -/
theorem rarefaction2Fan_solves_quasilinear {Ul : State} (hUl : InStateSpace Ul) {x t : ℝ}
    (ht : 0 < t) (hlo : eigenval2 Ul ≤ x / t)
    (hhi : 2 * ((2 / 3 : ℝ) * (x / t)) ^ (3 / 4 : ℝ) < riemannInv4 Ul) :
    ∃ Ut Ux : State,
      HasDerivAt (fun τ : ℝ ↦ rarefaction2Fan Ul (x / τ)) Ut t ∧
      HasDerivAt (fun y : ℝ ↦ rarefaction2Fan Ul (y / t)) Ux x ∧
      Ut + fluxJacobian (rarefaction2Fan Ul (x / t)) *ᵥ Ux = 0 := by
  have hUl' := (inStateSpace_iff _).mp hUl
  have hu_pos : 0 < (2 / 3 : ℝ) * (x / t) := by
    have : Ul 0 * Ul 1 ≤ (2 / 3 : ℝ) * (x / t) := by simp only [eigenval2_apply] at hlo; linarith
    exact lt_of_lt_of_le (mul_pos hUl'.1 hUl'.2.1) this
  let W := mkState (Ul 1 / Ul 0) ((2 / 3 : ℝ) * (x / t)) (Ul 3 / Ul 2) (riemannInv4 Ul)
  have hW : InRiemannSpace W := by
    rw [inRiemannSpace_iff]; dsimp only [W]
    simp only [mkState_zero, mkState_one, mkState_two, mkState_three]
    exact ⟨div_pos hUl'.2.1 hUl'.1, hu_pos, div_pos hUl'.2.2.2.1 hUl'.2.2.1, hhi⟩
  have hU_eq : rarefaction2Fan Ul (x / t) = invRiemannInvMap W :=
    rarefaction2Fan_eq_invRiemannInvMap hUl (x / t)
  have hU_in : InStateSpace (rarefaction2Fan Ul (x / t)) :=
    hU_eq ▸ invRiemannInvMap_mem_inStateSpace hW
  have heig2 : eigenval2 (rarefaction2Fan Ul (x / t)) = x / t := by
    have h1 := congrFun (riemannInvMap_invRiemannInvMap hW) 1
    simp only [riemannInvMap_one, riemannInv2_apply, ← hU_eq, W, mkState_one] at h1
    simp only [eigenval2_apply, mul_assoc, h1]; ring
  have hV := hasDerivAt_rarefaction2Fan hUl hu_pos hhi
  set d := (2 / 3 : ℝ) /
    dotProduct (gradRiemannInv2 (rarefaction2Fan Ul (x / t)))
      (rightEigenvector2 (rarefaction2Fan Ul (x / t)))
  set V' : State := d • rightEigenvector2 (rarefaction2Fan Ul (x / t))
  have ht0 : t ≠ 0 := ht.ne'
  have h_inv_t : HasDerivAt (fun τ : ℝ ↦ x / τ) (-x / t ^ 2) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv ht0).const_mul x)
  have h_div_x : HasDerivAt (fun y : ℝ ↦ y / t) (1 / t) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const t⁻¹)
  have hUt : HasDerivAt (fun τ : ℝ ↦ rarefaction2Fan Ul (x / τ)) ((-x / t ^ 2) • V') t := by
    simpa only [Function.comp_def] using HasDerivAt.scomp t hV h_inv_t
  have hUx : HasDerivAt (fun y : ℝ ↦ rarefaction2Fan Ul (y / t)) ((1 / t) • V') x := by
    simpa only [Function.comp_def] using HasDerivAt.scomp x hV h_div_x
  refine ⟨(-x / t ^ 2) • V', (1 / t) • V', hUt, hUx, ?_⟩
  have heigvec := (fluxJacobian_mulVec_rightEigenvector hU_in).2.1
  have hmulV' : fluxJacobian (rarefaction2Fan Ul (x / t)) *ᵥ V' = (x / t) • V' := by
    calc fluxJacobian (rarefaction2Fan Ul (x / t)) *ᵥ (d • rightEigenvector2 _)
        = d • (fluxJacobian (rarefaction2Fan Ul (x / t)) *ᵥ rightEigenvector2 _) := by
          rw [Matrix.mulVec_smul]
      _ = d • (eigenval2 (rarefaction2Fan Ul (x / t)) • rightEigenvector2 _) := by rw [heigvec]
      _ = (x / t) • V' := by
          dsimp only [V']; rw [heig2, smul_smul, smul_smul, mul_comm]
  rw [Matrix.mulVec_smul, hmulV', smul_smul (1 / t) (x / t) V', ← add_smul]
  have hc : -x / t ^ 2 + 1 / t * (x / t) = 0 := by field_simp; ring
  rw [hc, zero_smul]

/-- Curve-bounded version of `rarefaction2Fan_solves_quasilinear`: whenever
$\mathbf{U}_r \in R_2(\mathbf{U}_l)$ and $\lambda_2(\mathbf{U}_l) \le x/t \le
\lambda_2(\mathbf{U}_r)$ ($t > 0$), $\mathbf{U}_{R_2}(\mathbf{U}_l, x/t)$ solves the
quasilinear system. -/
theorem rarefaction2Fan_solves_quasilinear_of_curve {Ul Ur : State} (hUl : InStateSpace Ul)
    (hUr : InStateSpace Ur) (hR2 : InRarefaction2Curve Ul Ur) {x t : ℝ} (ht : 0 < t)
    (hlo : eigenval2 Ul ≤ x / t) (hhi : x / t ≤ eigenval2 Ur) :
    ∃ Ut Ux : State,
      HasDerivAt (fun τ : ℝ ↦ rarefaction2Fan Ul (x / τ)) Ut t ∧
      HasDerivAt (fun y : ℝ ↦ rarefaction2Fan Ul (y / t)) Ux x ∧
      Ut + fluxJacobian (rarefaction2Fan Ul (x / t)) *ᵥ Ux = 0 := by
  have hWr := (inRiemannSpace_iff _).mp (riemannInvMap_mem_inRiemannSpace hUr)
  simp only [riemannInvMap_one, riemannInvMap_three, riemannInv2_apply] at hWr
  rw [inRarefaction2Curve_iff] at hR2
  have heta_eq : riemannInv4 Ur = riemannInv4 Ul := by
    rw [riemannInv4_apply, riemannInv4_apply]; exact hR2.2.2.1
  rcases (inStateSpace_iff _).mp hUl with ⟨hfl, hbl, _, _, _⟩
  have hu_pos : 0 < (2 / 3 : ℝ) * (x / t) := by
    simp only [eigenval2_apply] at hlo; linarith [mul_pos hfl hbl]
  have hu_le : (2 / 3 : ℝ) * (x / t) ≤ Ur 0 * Ur 1 := by
    simp only [eigenval2_apply] at hhi; linarith
  have heta_lt : 2 * ((2 / 3 : ℝ) * (x / t)) ^ (3 / 4 : ℝ) < riemannInv4 Ul := by
    have := Real.rpow_le_rpow hu_pos.le hu_le (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith [hWr.2.2.2, heta_eq]
  exact rarefaction2Fan_solves_quasilinear hUl ht hlo heta_lt

/-! ### Complete self-similar Riemann solver -/

private def riemannTail (UL UR : State) (gM xi : ℝ) : State :=
  let UMStar := riemannUMStar UL UR gM; let URStar := riemannURStar UL UR gM
  if xi < contact3Speed UMStar then UMStar
  else if fourthWaveThresh UL UR < gM then
    if xi < shock4Speed URStar UR then URStar else UR
  else if xi ≤ eigenval4 URStar then URStar
  else if xi < eigenval4 UR then rarefaction4Fan URStar xi
  else UR

/-- Complete self-similar Riemann solution $\mathbf{U}(x/t)$ covering all four wave
configurations `IsCase1a`, `IsCase1b`, `IsCase2a`, and `IsCase2b`. -/
def riemannSolution (UL UR : State) (xi : ℝ) : State :=
  let gM := riemannGMStar UL UR; let ULStar := riemannULStar UL UR
  let UMStar := riemannUMStar UL UR gM
  if xi < contact1Speed UL then UL
  else if UL 0 * UL 1 ≤ UR 0 * UR 1 then
    if xi ≤ eigenval2 ULStar then ULStar
    else if xi < eigenval2 UMStar then rarefaction2Fan ULStar xi
    else riemannTail UL UR gM xi
  else if xi < shock2Speed ULStar UMStar then ULStar
  else riemannTail UL UR gM xi

private lemma riemannTail_mem {UL UR : State} {gM : ℝ}
    (hUM : InStateSpace (riemannUMStar UL UR gM))
    (hURs : InStateSpace (riemannURStar UL UR gM)) (hUR : InStateSpace UR) (xi : ℝ) :
    InStateSpace (riemannTail UL UR gM xi) := by
  unfold riemannTail; dsimp only
  split_ifs with h3 h4 h4s h4l h4r <;> try first | exact hUM | exact hURs | exact hUR
  exact (rarefaction4Fan_spec hURs (lt_of_not_ge h4l).le).1

/-- The self-similar Riemann solution $\mathbf{U}(\xi)$ remains in $\mathcal{U}$ for every
ray speed $\xi \in \mathbb{R}$. -/
theorem riemannSolution_mem_inStateSpace {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR)
    (hAdm : UL 0 * UL 1 ≤ UR 0 * UR 1 → Case1Admissible UL UR) (xi : ℝ) :
    InStateSpace (riemannSolution UL UR xi) := by
  unfold riemannSolution; dsimp only; have hULS := riemannULStar_mem_inStateSpace hUL hUR
  split_ifs with h1 hc1 h2l h2r h2s <;> try first | exact hUL | exact hULS
  · have hs1 := case1GMStar_spec hUL hUR (hAdm hc1); rw [riemannGMStar_case1 hc1] at h2r
    exact (rarefaction2Fan_spec hULS hs1.2.2.2.1 hs1.2.2.2.2.2 (lt_of_not_ge h2l).le h2r.le).1
  · have hs1 := case1GMStar_spec hUL hUR (hAdm hc1); rw [riemannGMStar_case1 hc1]
    exact riemannTail_mem hs1.2.2.2.1 hs1.2.2.2.2.1 hUR xi
  · have hs2 := case2GMStar_spec hUL hUR (lt_of_not_ge hc1)
    rw [riemannGMStar_case2 (lt_of_not_ge hc1)]
    exact riemannTail_mem hs2.2.2.1 hs2.2.2.2.1 hUR xi

theorem riemannSolution_left {UL UR : State} {xi : ℝ} (hxi : xi < contact1Speed UL) :
    riemannSolution UL UR xi = UL := by
  unfold riemannSolution; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hxi h

private lemma riemannTail_right {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    {gM : ℝ} (hgM : 0 < gM) (hURs : InStateSpace (riemannURStar UL UR gM)) {xi : ℝ}
    (h4s : shock4Speed (riemannURStar UL UR gM) UR ≤ xi) (h4r : eigenval4 UR ≤ xi) :
    contact3Speed (riemannUMStar UL UR gM) < xi ∧ riemannTail UL UR gM xi = UR := by
  unfold riemannTail; dsimp only; by_cases hf4 : fourthWaveThresh UL UR < gM
  · obtain ⟨h34, _, _⟩ := shock4_bounds hUL hUR hgM hURs hf4
    exact ⟨by linarith, by split_ifs <;> first | rfl | linarith⟩
  · obtain ⟨hR4, h34, h44⟩ := raref4_bounds hUL hUR hgM hURs (le_of_not_gt hf4)
    refine ⟨by linarith, ?_⟩
    split_ifs <;> try first | rfl | linarith
    rw [← rarefaction4Fan_left hURs,
      show eigenval4 (riemannURStar UL UR gM) = eigenval4 UR by linarith,
      rarefaction4Fan_right hURs hUR hR4]

theorem riemannSolution_right {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    (hAdm : UL 0 * UL 1 ≤ UR 0 * UR 1 → Case1Admissible UL UR) {xi : ℝ}
    (h4s : shock4Speed (riemannURStar UL UR (riemannGMStar UL UR)) UR ≤ xi)
    (h4r : eigenval4 UR ≤ xi) : riemannSolution UL UR xi = UR := by
  unfold riemannSolution; dsimp only; by_cases hc1 : UL 0 * UL 1 ≤ UR 0 * UR 1
  · obtain ⟨hgM, hURs, h12, h2M, h23⟩ := case1_left_bounds hUL hUR (hAdm hc1)
    rw [riemannGMStar_case1 hc1] at h4s ⊢
    obtain ⟨h3xi, htail⟩ := riemannTail_right hUL hUR hgM hURs h4s h4r
    split_ifs <;> first | exact htail | linarith
  · have hc2 : UR 0 * UR 1 < UL 0 * UL 1 := lt_of_not_ge hc1
    obtain ⟨hgM, hURs, h12, h23⟩ := case2_left_bounds hUL hUR hc2
    rw [riemannGMStar_case2 hc2] at h4s ⊢
    obtain ⟨h3xi, htail⟩ := riemannTail_right hUL hUR hgM hURs h4s h4r
    split_ifs <;> first | exact htail | linarith

/-- Complete wave-consistency verification for `riemannSolution` across all four regimes. -/
theorem riemannSolution_wave_consistency {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR)
    (hAdm : UL 0 * UL 1 ≤ UR 0 * UR 1 → Case1Admissible UL UR) :
    let gM := riemannGMStar UL UR; let ULStar := riemannULStar UL UR
    let UMStar := riemannUMStar UL UR gM; let URStar := riemannURStar UL UR gM
    SatisfiesRankineHugoniot (contact1Speed UL) UL ULStar ∧
    SatisfiesRankineHugoniot (contact3Speed UMStar) UMStar URStar ∧
    (UL 0 * UL 1 ≤ UR 0 * UR 1 → InRarefaction2Curve ULStar UMStar ∧
      ∀ xi : ℝ, eigenval2 ULStar ≤ xi → xi ≤ eigenval2 UMStar →
        InRarefaction2Curve ULStar (rarefaction2Fan ULStar xi) ∧
        eigenval2 (rarefaction2Fan ULStar xi) = xi) ∧
    (UR 0 * UR 1 < UL 0 * UL 1 → InShock2Curve ULStar UMStar ∧
      SatisfiesRankineHugoniot (shock2Speed ULStar UMStar) ULStar UMStar) ∧
    (fourthWaveThresh UL UR < gM →
      InShock4Curve URStar UR ∧ SatisfiesRankineHugoniot (shock4Speed URStar UR) URStar UR) ∧
    (gM ≤ fourthWaveThresh UL UR → InRarefaction4Curve URStar UR ∧
      ∀ xi : ℝ, eigenval4 URStar ≤ xi → xi ≤ eigenval4 UR →
        InRarefaction4Curve URStar (rarefaction4Fan URStar xi) ∧
        eigenval4 (rarefaction4Fan URStar xi) = xi) := by
  dsimp only; have hJ := case1_intermediate_relations hUL hUR (riemannGMStar UL UR)
  have haux : 0 < riemannGMStar UL UR ∧
      InStateSpace (riemannURStar UL UR (riemannGMStar UL UR)) := by
    by_cases hc1 : UL 0 * UL 1 ≤ UR 0 * UR 1
    · have h := case1_left_bounds hUL hUR (hAdm hc1)
      rw [riemannGMStar_case1 hc1]; exact ⟨h.1, h.2.1⟩
    · have h := case2_left_bounds hUL hUR (lt_of_not_ge hc1)
      rw [riemannGMStar_case2 (lt_of_not_ge hc1)]; exact ⟨h.1, h.2.1⟩
  refine ⟨satisfiesRankineHugoniot_contact1 hJ.1, satisfiesRankineHugoniot_contact3 hJ.2,
    ?_, ?_, ?_, ?_⟩
  · intro hc1; rw [riemannGMStar_case1 hc1]; have hs1 := case1GMStar_spec hUL hUR (hAdm hc1)
    exact ⟨hs1.2.2.2.2.2, fun xi hlo hhi ↦ (rarefaction2Fan_spec
      (riemannULStar_mem_inStateSpace hUL hUR) hs1.2.2.2.1 hs1.2.2.2.2.2 hlo hhi).2⟩
  · intro hc2; rw [riemannGMStar_case2 hc2]; exact (case2GMStar_spec hUL hUR hc2).2.2.2.2
  · intro hf4; have hs4 := fourthWave_shock_iff hUL hUR haux.1
    exact ⟨(hs4.1.trans hs4.2).mp hf4,
      satisfiesRankineHugoniot_shock4 haux.2 hUR ((hs4.1.trans hs4.2).mp hf4)⟩
  · intro hf4; have hr4 := fourthWave_rarefaction_iff hUL hUR haux.1
    exact ⟨(hr4.1.trans hr4.2).mp hf4, fun xi hlo _ ↦ (rarefaction4Fan_spec haux.2 hlo).2⟩

/-! ### Section 6.1 left benchmark state and genuine four-regime witnesses -/

/-- The Section 6.1 left initial state $\mathbf{U}_L = (1.24, 0.90, 2.2, 2.50)^\top$ lies in
$\mathcal{U}$ (`1.116 < 5.5`). -/
theorem section61_leftState_mem_inStateSpace :
    InStateSpace (mkState (124 / 100) (90 / 100) (22 / 10) (250 / 100)) := by
  rw [inStateSpace_mkState_iff]; norm_num

private lemma rpow4 (a b k : ℝ) (ha : 0 ≤ a) (hab : b = a ^ (4 : ℕ)) :
    b ^ k = a ^ (4 * k) := by rw [hab, ← Real.rpow_natCast, ← Real.rpow_mul ha]; ring_nf

private lemma case1_witness_setup {g q : ℝ} (hg : 0 < g) (hq : 0 < q) (hgq : 16 < g * q) :
    let UL := mkState (2375 / 1296) 1 (361 / 36) (361 / 36); let UR := mkState 16 1 g q
    InStateSpace UL ∧ InStateSpace UR ∧ Case1Admissible UL UR ∧ 0 < case1GMStar UL UR ∧
      riemannURStar UL UR (case1GMStar UL UR) 2 *
        riemannURStar UL UR (case1GMStar UL UR) 3 = 81 := by
  let UL := mkState (2375 / 1296) 1 (361 / 36) (361 / 36); let UR := mkState 16 1 g q
  have hUL : InStateSpace UL := by rw [inStateSpace_mkState_iff]; norm_num
  have hUR : InStateSpace UR := by
    rw [inStateSpace_mkState_iff]; exact ⟨by norm_num, by norm_num, hg, hq, by simpa using hgq⟩
  have h19 := rpow4 (19 / 6) (130321 / 1296) (1 / 4) (by norm_num) (by norm_num)
  have h16 := rpow4 2 16 (3 / 4) (by norm_num) (by norm_num)
  have h81 := rpow4 3 81 (1 / 4) (by norm_num) (by norm_num)
  have heta : riemannInv4 UL = 97 / 3 := by
    simp only [UL, riemannInv4_apply, mkState_zero, mkState_one, mkState_two, mkState_three]
    norm_num [h19]
  have hAdm : Case1Admissible UL UR := by
    rw [case1Admissible_iff, heta]; simp only [UL, UR, mkState_zero, mkState_one]; norm_num [h16]
  have hsolve : solveV 16 (97 / 3) = 81 :=
    solveV_unique (by norm_num) (by norm_num [h16]) (by norm_num) (by norm_num [h81])
  have hp : riemannURStar UL UR (case1GMStar UL UR) 2 *
      riemannURStar UL UR (case1GMStar UL UR) 3 = 81 := by
    rw [riemannURStar_prod_two_three hUL hUR _, case1GMStar_def,
      show UR 0 * UR 1 = 16 by simp [UR], heta, hsolve, Real.sq_sqrt (by norm_num [UL])]
    norm_num [UL]
  exact ⟨hUL, hUR, hAdm, lt_of_le_of_lt (Real.sqrt_nonneg _) (case1GMStar_spec hUL hUR hAdm).1, hp⟩

/-- Non-vacuity witness for Case 1(a) ($J_1 + R_2 + J_3 + S_4$). -/
theorem nonempty_case1a_witness :
    ∃ UL UR : State, InStateSpace UL ∧ InStateSpace UR ∧ Case1Admissible UL UR ∧
      IsCase1a UL UR := by
  obtain ⟨hUL, hUR, hAdm, hgM, hp⟩ :=
    case1_witness_setup (g := 2) (q := 9) (by norm_num) (by norm_num) (by norm_num)
  let UL := mkState (2375 / 1296) 1 (361 / 36) (361 / 36); let UR := mkState 16 1 2 9
  have hf4 : fourthWaveThresh UL UR < case1GMStar UL UR := by
    rw [(fourthWave_shock_iff hUL hUR hgM).1, hp]; norm_num [UR]
  exact ⟨UL, UR, hUL, hUR, hAdm, by norm_num [UL, UR], hf4⟩

/-- Non-vacuity witness for Case 1(b) ($J_1 + R_2 + J_3 + R_4$). -/
theorem nonempty_case1b_witness :
    ∃ UL UR : State, InStateSpace UL ∧ InStateSpace UR ∧ Case1Admissible UL UR ∧
      IsCase1b UL UR := by
  obtain ⟨hUL, hUR, hAdm, hgM, hp⟩ :=
    case1_witness_setup (g := 9) (q := 9) (by norm_num) (by norm_num) (by norm_num)
  let UL := mkState (2375 / 1296) 1 (361 / 36) (361 / 36); let UR := mkState 16 1 9 9
  have hf4 : case1GMStar UL UR ≤ fourthWaveThresh UL UR := by
    rw [(fourthWave_rarefaction_iff hUL hUR hgM).1, hp]; norm_num [UR]
  exact ⟨UL, UR, hUL, hUR, hAdm, by norm_num [UL, UR], hf4⟩

private lemma case2_witness_setup {g : ℝ} (hg : 1 ≤ g) :
    let UL := mkState 1 1 2 2; let UR := mkState (1 / 4) 1 g g
    InStateSpace UL ∧ InStateSpace UR ∧ UR 0 * UR 1 < UL 0 * UL 1 ∧
      fourthWaveThresh UL UR = g := by
  let UL := mkState 1 1 2 2; let UR := mkState (1 / 4) 1 g g
  refine ⟨by rw [inStateSpace_mkState_iff]; norm_num,
    by rw [inStateSpace_mkState_iff]; exact ⟨by norm_num, by norm_num, by linarith, by linarith,
      by nlinarith⟩,
    by norm_num [UL, UR], ?_⟩
  rw [fourthWaveThresh_def]; simp only [mkState_two, mkState_three]
  rw [show (2 : ℝ) * g * g / 2 = g ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- Non-vacuity witness for Case 2(a) ($J_1 + S_2 + J_3 + S_4$). -/
theorem nonempty_case2a_witness :
    ∃ UL UR : State, InStateSpace UL ∧ InStateSpace UR ∧ UR 0 * UR 1 < UL 0 * UL 1 ∧
      IsCase2a UL UR := by
  obtain ⟨hUL, hUR, hcase2, hth⟩ := case2_witness_setup (g := 1) (by norm_num)
  let UL := mkState 1 1 2 2; let UR := mkState (1 / 4) 1 1 1
  have hf4 : fourthWaveThresh UL UR < case2GMStar UL UR := by
    have hs := (case2GMStar_spec hUL hUR hcase2).1; simp only [mkState_two] at hs; linarith
  exact ⟨UL, UR, hUL, hUR, hcase2, hcase2, hf4⟩

/-- Non-vacuity witness for Case 2(b) ($J_1 + S_2 + J_3 + R_4$). -/
theorem nonempty_case2b_witness :
    ∃ UL UR : State, InStateSpace UL ∧ InStateSpace UR ∧ UR 0 * UR 1 < UL 0 * UL 1 ∧
      IsCase2b UL UR := by
  obtain ⟨hUL, hUR, hcase2, hth⟩ := case2_witness_setup (g := 10) (by norm_num)
  let UL := mkState 1 1 2 2; let UR := mkState (1 / 4) 1 10 10
  have hf4 : case2GMStar UL UR ≤ fourthWaveThresh UL UR := by
    rw [hth]; by_contra hlt; push Not at hlt
    have hs := case2GMStar_spec hUL hUR hcase2
    have hpos : 0 < case2Func UL UR 10 := by
      rw [case2Func_def]; simp only [UL, UR, mkState_zero, mkState_one, mkState_two, mkState_three]
      rw [show (1 : ℝ) * 1 * (1 / 4) * 1 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    linarith [case2Func_strictMonoOn hUL hUR (by norm_num [UL]) hs.1.le hlt]
  exact ⟨UL, UR, hUL, hUR, hcase2, hcase2, hf4⟩

end Papers.arxiv_2502_17205
