module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Fernández, Isabel Lasheras, Cecilia
   Pola, "A mathematical perspective on the paradox that chemotherapy sometimes works
   backwards", arXiv:2503.10670 (v1), https://arxiv.org/abs/2503.10670v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Pharmacodynamic Tumor-Vasculature ODE Models

Core definitions, equilibria, nullcline monotonicity, and smoothness properties for the
Gompertz-Hahnfeldt-Norton-Simon tumor-vasculature ODE system studied in `arXiv:2503.10670v1`.

## Main declarations

- `Papers.arxiv_2503_10670.untreatedTumorRHS`: untreated Gompertz growth rate (Eq. (1)).
- `Papers.arxiv_2503_10670.untreatedVasculatureRHS`: Hahnfeldt vascular kinetics (Eq. (2)).
- `Papers.arxiv_2503_10670.untreatedField`: coupled untreated vector field (Eq. (9)).
- `Papers.arxiv_2503_10670.treatedTumorRHS`: Norton-Simon cytotoxic rate (Eq. (4)).
- `Papers.arxiv_2503_10670.treatedVasculatureRHS`: inhibited vascular kinetics (Eq. (6)).
- `Papers.arxiv_2503_10670.treatedField`: coupled therapy vector field (Eq. (10)).
- `Papers.arxiv_2503_10670.criticalVolume`: equilibrium volume `V_c = ((b - λ₂) / d)^(3/2)`.
- `Papers.arxiv_2503_10670.vasculatureNullcline`: nullcline `γ(V) = b V / (λ₂ + d V^(2/3))`.
- `Papers.arxiv_2503_10670.untreatedField_eq_zero_iff`: characterization of positive equilibria.
- `Papers.arxiv_2503_10670.contDiffOn_untreatedField`: `C^∞` smoothness on `(0, ∞)²`.

## Source correspondence

* `arxiv.tex`: Eqs. (1)–(10) (lines 62–137), critical point `(V_c, V_c)`, and nullcline `γ(V)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2503_10670

/-- Untreated Gompertz tumor growth rate `-λ₁ V log(V / K)` (Eq. (1)). -/
@[expose] def untreatedTumorRHS (lam1 V K : ℝ) : ℝ :=
  -lam1 * V * Real.log (V / K)

theorem untreatedTumorRHS_def (lam1 V K : ℝ) :
    untreatedTumorRHS lam1 V K = -lam1 * V * Real.log (V / K) := rfl

/-- Untreated Hahnfeldt vascular support rate `-λ₂ K + b V - d K V^(2/3)` (Eq. (2)). -/
@[expose] def untreatedVasculatureRHS (lam2 b d V K : ℝ) : ℝ :=
  -lam2 * K + b * V - d * K * V ^ ((2 : ℝ) / 3)

theorem untreatedVasculatureRHS_def (lam2 b d V K : ℝ) :
    untreatedVasculatureRHS lam2 b d V K = -lam2 * K + b * V - d * K * V ^ ((2 : ℝ) / 3) := rfl

/-- Coupled vector field of the untreated tumor-vasculature ODE system (Eq. (9)). -/
@[expose] def untreatedField (lam1 lam2 b d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (untreatedTumorRHS lam1 p.1 p.2, untreatedVasculatureRHS lam2 b d p.1 p.2)

theorem untreatedField_def (lam1 lam2 b d : ℝ) (p : ℝ × ℝ) :
    untreatedField lam1 lam2 b d p =
      (untreatedTumorRHS lam1 p.1 p.2, untreatedVasculatureRHS lam2 b d p.1 p.2) := rfl

@[simp]
theorem untreatedField_fst (lam1 lam2 b d : ℝ) (p : ℝ × ℝ) :
    (untreatedField lam1 lam2 b d p).1 = untreatedTumorRHS lam1 p.1 p.2 := rfl

@[simp]
theorem untreatedField_snd (lam1 lam2 b d : ℝ) (p : ℝ × ℝ) :
    (untreatedField lam1 lam2 b d p).2 = untreatedVasculatureRHS lam2 b d p.1 p.2 := rfl

/-- Log-kill cytotoxic tumor growth rate `-λ₁ V log(V / K) - E_c V` (Eq. (3)). -/
@[expose] def logKillTumorRHS (lam1 Ec V K : ℝ) : ℝ :=
  -lam1 * V * Real.log (V / K) - Ec * V

theorem logKillTumorRHS_def (lam1 Ec V K : ℝ) :
    logKillTumorRHS lam1 Ec V K = -lam1 * V * Real.log (V / K) - Ec * V := rfl

/-- Norton-Simon cytotoxic tumor growth rate `-λ₁ V log(V / K) (1 - E_c)` (Eq. (4)). -/
@[expose] def treatedTumorRHS (lam1 Ec V K : ℝ) : ℝ :=
  -lam1 * V * Real.log (V / K) * (1 - Ec)

theorem treatedTumorRHS_def (lam1 Ec V K : ℝ) :
    treatedTumorRHS lam1 Ec V K = -lam1 * V * Real.log (V / K) * (1 - Ec) := rfl

/-- Vessel-pruning antiangiogenic kinetics `-λ₂ K + b V - d K V^(2/3) - E_a K` (Eq. (5)). -/
@[expose] def vesselPruningVasculatureRHS (lam2 b d Ea V K : ℝ) : ℝ :=
  -lam2 * K + b * V - d * K * V ^ ((2 : ℝ) / 3) - Ea * K

theorem vesselPruningVasculatureRHS_def (lam2 b d Ea V K : ℝ) :
    vesselPruningVasculatureRHS lam2 b d Ea V K =
      -lam2 * K + b * V - d * K * V ^ ((2 : ℝ) / 3) - Ea * K := rfl

/-- Stimulation-inhibiting antiangiogenic kinetics `-λ₂ K + b V / (1 + E_a) - d K V^(2/3)`
(Eq. (6)). -/
@[expose] def treatedVasculatureRHS (lam2 b d Ea V K : ℝ) : ℝ :=
  -lam2 * K + b * V / (1 + Ea) - d * K * V ^ ((2 : ℝ) / 3)

theorem treatedVasculatureRHS_def (lam2 b d Ea V K : ℝ) :
    treatedVasculatureRHS lam2 b d Ea V K =
      -lam2 * K + b * V / (1 + Ea) - d * K * V ^ ((2 : ℝ) / 3) := rfl

/-- Coupled non-autonomous vector field of the treated system (Eq. (10)). -/
@[expose] def treatedField (lam1 lam2 b d : ℝ) (Ec Ea : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (treatedTumorRHS lam1 (Ec t) p.1 p.2, treatedVasculatureRHS lam2 b d (Ea t) p.1 p.2)

theorem treatedField_def (lam1 lam2 b d : ℝ) (Ec Ea : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    treatedField lam1 lam2 b d Ec Ea t p =
      (treatedTumorRHS lam1 (Ec t) p.1 p.2, treatedVasculatureRHS lam2 b d (Ea t) p.1 p.2) := rfl

@[simp]
theorem treatedField_fst (lam1 lam2 b d : ℝ) (Ec Ea : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    (treatedField lam1 lam2 b d Ec Ea t p).1 = treatedTumorRHS lam1 (Ec t) p.1 p.2 := rfl

@[simp]
theorem treatedField_snd (lam1 lam2 b d : ℝ) (Ec Ea : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    (treatedField lam1 lam2 b d Ec Ea t p).2 = treatedVasculatureRHS lam2 b d (Ea t) p.1 p.2 := rfl

/-- Emax cytotoxic drug effect `E_c(c) = k₁ c / (k₂ + c)` (Eq. (7)). -/
@[expose] def emaxCytotoxicEffect (k1 k2 c : ℝ) : ℝ :=
  k1 * c / (k2 + c)

theorem emaxCytotoxicEffect_def (k1 k2 c : ℝ) :
    emaxCytotoxicEffect k1 k2 c = k1 * c / (k2 + c) := rfl

/-- Linear antiangiogenic drug effect `E_a(c) = e_a c` (Eq. (8)). -/
@[expose] def linearAntiangiogenicEffect (ea c : ℝ) : ℝ :=
  ea * c

theorem linearAntiangiogenicEffect_def (ea c : ℝ) :
    linearAntiangiogenicEffect ea c = ea * c := rfl

/-- Positive equilibrium tumor/vascular volume `V_c = ((b - λ₂) / d)^(3/2)` when `b > λ₂`. -/
@[expose] def criticalVolume (lam2 b d : ℝ) : ℝ :=
  ((b - lam2) / d) ^ ((3 : ℝ) / 2)

theorem criticalVolume_def (lam2 b d : ℝ) :
    criticalVolume lam2 b d = ((b - lam2) / d) ^ ((3 : ℝ) / 2) := rfl

/-- Vascular nullcline `γ(V) = b V / (λ₂ + d V^(2/3))` where `K' = 0`. -/
@[expose] def vasculatureNullcline (lam2 b d V : ℝ) : ℝ :=
  b * V / (lam2 + d * V ^ ((2 : ℝ) / 3))

theorem vasculatureNullcline_def (lam2 b d V : ℝ) :
    vasculatureNullcline lam2 b d V = b * V / (lam2 + d * V ^ ((2 : ℝ) / 3)) := rfl

/-- Predicate stating that `(V, K)` lies in the open positive quadrant `(0, ∞)²`. -/
@[expose] def IsPositiveState (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ 0 < p.2

theorem isPositiveState_iff (p : ℝ × ℝ) :
    IsPositiveState p ↔ 0 < p.1 ∧ 0 < p.2 := Iff.rfl

/-- Solution predicate for the untreated system Eq. (9) on a time set `s ⊆ ℝ`. -/
@[expose] def IsUntreatedSolOn (lam1 lam2 b d : ℝ) (s : Set ℝ) (V K : ℝ → ℝ) : Prop :=
  ∀ t ∈ s, 0 < V t ∧ 0 < K t ∧
    HasDerivWithinAt V (untreatedTumorRHS lam1 (V t) (K t)) s t ∧
    HasDerivWithinAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) s t

/-- Solution predicate in `(W^{1,∞}[0, T])²` (Lipschitz continuous on `[0, T]`, solving
Eq. (10) off the finite jump set `D`) for piecewise continuous drug effects. -/
@[expose] def IsPiecewiseTreatedSol (lam1 lam2 b d : ℝ) (Ec Ea : ℝ → ℝ) (T : ℝ) (D : Finset ℝ)
    (V K : ℝ → ℝ) : Prop :=
  ContinuousOn V (Icc (0 : ℝ) T) ∧ ContinuousOn K (Icc (0 : ℝ) T) ∧
  (∃ L : ℝ≥0, LipschitzOnWith L V (Icc (0 : ℝ) T) ∧ LipschitzOnWith L K (Icc (0 : ℝ) T)) ∧
  (∀ t ∈ Icc (0 : ℝ) T, 0 < V t ∧ 0 < K t) ∧
  ∀ t ∈ Ioo (0 : ℝ) T, (t ∉ D →
    HasDerivAt V (treatedTumorRHS lam1 (Ec t) (V t) (K t)) t ∧
    HasDerivAt K (treatedVasculatureRHS lam2 b d (Ea t) (V t) (K t)) t)

/-- Zero drug effects reduce `treatedField` to `untreatedField`. -/
theorem treatedField_zero_eq_untreatedField (lam1 lam2 b d t : ℝ) (p : ℝ × ℝ) :
    treatedField lam1 lam2 b d (fun _ ↦ 0) (fun _ ↦ 0) t p = untreatedField lam1 lam2 b d p := by
  ext <;> simp [treatedField, untreatedField, treatedTumorRHS, untreatedTumorRHS,
    treatedVasculatureRHS, untreatedVasculatureRHS]

/-- Constant drug effects `(Ec₀, Ea₀)` reduce `treatedField` to `untreatedField` with rescaled
growth rate `λ₁ (1 - Ec₀)` and angiogenic rate `b / (1 + Ea₀)`. -/
theorem treatedField_const_eq_untreatedField (lam1 lam2 b d Ec₀ Ea₀ t : ℝ) (p : ℝ × ℝ) :
    treatedField lam1 lam2 b d (fun _ ↦ Ec₀) (fun _ ↦ Ea₀) t p =
      untreatedField (lam1 * (1 - Ec₀)) lam2 (b / (1 + Ea₀)) d p := by
  ext
  · simp only [treatedField_fst, untreatedField_fst, treatedTumorRHS, untreatedTumorRHS]
    ring
  · simp only [treatedField_snd, untreatedField_snd, treatedVasculatureRHS, untreatedVasculatureRHS]
    ring

/-- Positivity of `criticalVolume` when `b > λ₂` and `d > 0`. -/
theorem criticalVolume_pos {lam2 b d : ℝ} (hb : lam2 < b) (hd : 0 < d) :
    0 < criticalVolume lam2 b d :=
  rpow_pos_of_pos (div_pos (sub_pos.mpr hb) hd) _

/-- Identity `V_c^(2/3) = (b - λ₂) / d` for `b ≥ λ₂` and `d > 0`. -/
theorem criticalVolume_rpow_two_thirds {lam2 b d : ℝ} (hb : lam2 ≤ b) (hd : 0 < d) :
    criticalVolume lam2 b d ^ ((2 : ℝ) / 3) = (b - lam2) / d := by
  rw [criticalVolume, ← rpow_mul (div_nonneg (sub_nonneg.mpr hb) hd.le)]
  norm_num

/-- Factored form `K' = (λ₂ + d V^(2/3)) (γ(V) - K)` for positive `V` when `λ₂ ≥ 0, d > 0`. -/
theorem untreatedVasculatureRHS_eq_mul_sub_nullcline {lam2 b d V K : ℝ}
    (hlam2 : 0 ≤ lam2) (hd : 0 < d) (hV : 0 < V) :
    untreatedVasculatureRHS lam2 b d V K =
      (lam2 + d * V ^ ((2 : ℝ) / 3)) * (vasculatureNullcline lam2 b d V - K) := by
  have hden : 0 < lam2 + d * V ^ ((2 : ℝ) / 3) :=
    add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hV _))
  rw [untreatedVasculatureRHS, vasculatureNullcline, mul_sub, mul_div_cancel₀ _ hden.ne']
  ring

/-- Positivity of the vascular nullcline `γ(V)` on `V > 0`. -/
theorem vasculatureNullcline_pos {lam2 b d V : ℝ}
    (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hV : 0 < V) :
    0 < vasculatureNullcline lam2 b d V :=
  div_pos (mul_pos hb hV) (add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hV _)))

/-- Continuity of the vascular nullcline `γ(V)` on `V > 0`. -/
theorem continuousOn_vasculatureNullcline {lam2 b d : ℝ}
    (hlam2 : 0 ≤ lam2) (hd : 0 < d) :
    ContinuousOn (vasculatureNullcline lam2 b d) (Ioi 0) := by
  refine (continuous_const.mul continuous_id).continuousOn.div ?_ fun V hV ↦ ?_
  · exact continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hV ↦ Or.inl (ne_of_gt hV)))
  · exact (add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hV _))).ne'

/-- The vascular nullcline `γ(V)` is strictly increasing on `(0, ∞)`. -/
theorem vasculatureNullcline_strictMonoOn {lam2 b d : ℝ}
    (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) :
    StrictMonoOn (vasculatureNullcline lam2 b d) (Ioi 0) := by
  intro V₁ hV₁ V₂ hV₂ hlt
  have h1 : 0 < V₁ := hV₁
  have h2 : 0 < V₂ := hV₂
  have hden1 : 0 < lam2 + d * V₁ ^ ((2 : ℝ) / 3) :=
    add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos h1 _))
  have hden2 : 0 < lam2 + d * V₂ ^ ((2 : ℝ) / 3) :=
    add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos h2 _))
  rw [vasculatureNullcline, vasculatureNullcline, div_lt_div_iff₀ hden1 hden2]
  have hprod : V₁ * V₂ ^ ((2 : ℝ) / 3) < V₂ * V₁ ^ ((2 : ℝ) / 3) := by
    have hr1 : V₁ = (V₁ ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
      rw [← rpow_mul h1.le]; norm_num
    have hr2 : V₂ = (V₂ ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
      rw [← rpow_mul h2.le]; norm_num
    have h13 : V₁ ^ ((1 : ℝ) / 3) < V₂ ^ ((1 : ℝ) / 3) :=
      rpow_lt_rpow h1.le hlt (by norm_num)
    have h23_1 : V₁ ^ ((2 : ℝ) / 3) = (V₁ ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) := by
      rw [← rpow_mul h1.le]; norm_num
    have h23_2 : V₂ ^ ((2 : ℝ) / 3) = (V₂ ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) := by
      rw [← rpow_mul h2.le]; norm_num
    set a := V₁ ^ ((1 : ℝ) / 3)
    set c := V₂ ^ ((1 : ℝ) / 3)
    have ha : 0 < a := rpow_pos_of_pos h1 _
    have hc : 0 < c := rpow_pos_of_pos h2 _
    rw [h23_1, h23_2, hr1, hr2]
    norm_cast
    have ha2c2 : 0 < a ^ 2 * c ^ 2 := mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hc)
    have hdiff : 0 < a ^ 2 * c ^ 2 * (c - a) := mul_pos ha2c2 (sub_pos.mpr h13)
    linarith [show c ^ 3 * a ^ 2 - a ^ 3 * c ^ 2 = a ^ 2 * c ^ 2 * (c - a) by ring]
  have hbd : 0 < b * d := mul_pos hb hd
  have h1' : b * V₁ * (lam2 + d * V₂ ^ ((2 : ℝ) / 3)) =
      b * lam2 * V₁ + b * d * (V₁ * V₂ ^ ((2 : ℝ) / 3)) := by ring
  have h2' : b * V₂ * (lam2 + d * V₁ ^ ((2 : ℝ) / 3)) =
      b * lam2 * V₂ + b * d * (V₂ * V₁ ^ ((2 : ℝ) / 3)) := by ring
  rw [h1', h2']
  nlinarith [mul_nonneg hb.le hlam2]

/-- Fixed point of the vascular nullcline at `V_c`: `γ(V_c) = V_c` when `b > λ₂`. -/
theorem vasculatureNullcline_criticalVolume {lam2 b d : ℝ}
    (hb : lam2 ≤ b) (hb_pos : 0 < b) (hd : 0 < d) :
    vasculatureNullcline lam2 b d (criticalVolume lam2 b d) = criticalVolume lam2 b d := by
  rw [vasculatureNullcline, criticalVolume_rpow_two_thirds hb hd,
    mul_div_cancel₀ _ hd.ne', add_sub_cancel, mul_div_cancel_left₀ _ hb_pos.ne']

/-- Comparison `γ(V) < V` holds for `V > 0` iff either `b ≤ λ₂` or `V_c < V`. -/
theorem vasculatureNullcline_lt_self_iff {lam2 b d V : ℝ}
    (hlam2 : 0 ≤ lam2) (hd : 0 < d) (hV : 0 < V) :
    vasculatureNullcline lam2 b d V < V ↔ b ≤ lam2 ∨ criticalVolume lam2 b d < V := by
  have hden : 0 < lam2 + d * V ^ ((2 : ℝ) / 3) :=
    add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hV _))
  rw [vasculatureNullcline, div_lt_iff₀ hden]
  constructor
  · intro hlt
    by_cases hbl : b ≤ lam2
    · exact Or.inl hbl
    · push Not at hbl
      right
      have hpow : (b - lam2) / d < V ^ ((2 : ℝ) / 3) := by
        rw [div_lt_iff₀ hd]
        nlinarith [mul_pos hV hd]
      have h1 : ((b - lam2) / d) ^ ((3 : ℝ) / 2) < (V ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) :=
        rpow_lt_rpow (div_nonneg (sub_nonneg.mpr hbl.le) hd.le) hpow (by norm_num)
      rw [← rpow_mul hV.le] at h1
      norm_num at h1
      exact h1
  · rintro (hbl | hgt)
    · have hpos : 0 < d * V ^ ((2 : ℝ) / 3) * V :=
        mul_pos (mul_pos hd (rpow_pos_of_pos hV _)) hV
      nlinarith
    · by_cases hbl : b ≤ lam2
      · have hpos : 0 < d * V ^ ((2 : ℝ) / 3) * V :=
          mul_pos (mul_pos hd (rpow_pos_of_pos hV _)) hV
        nlinarith
      · push Not at hbl
        have h1 : criticalVolume lam2 b d ^ ((2 : ℝ) / 3) < V ^ ((2 : ℝ) / 3) :=
          rpow_lt_rpow (criticalVolume_pos hbl hd).le hgt (by norm_num)
        rw [criticalVolume_rpow_two_thirds hbl.le hd, div_lt_iff₀ hd] at h1
        nlinarith

/-- Comparison `V < γ(V)` holds for `V > 0` iff `λ₂ < b` and `V < V_c`. -/
theorem vasculatureNullcline_gt_self_iff {lam2 b d V : ℝ}
    (hlam2 : 0 ≤ lam2) (hd : 0 < d) (hV : 0 < V) :
    V < vasculatureNullcline lam2 b d V ↔ lam2 < b ∧ V < criticalVolume lam2 b d := by
  have hden : 0 < lam2 + d * V ^ ((2 : ℝ) / 3) :=
    add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hV _))
  rw [vasculatureNullcline, lt_div_iff₀ hden]
  constructor
  · intro hgt
    have hpos : 0 < d * V ^ ((2 : ℝ) / 3) * V :=
      mul_pos (mul_pos hd (rpow_pos_of_pos hV _)) hV
    have hbl : lam2 < b := by nlinarith
    refine ⟨hbl, ?_⟩
    have hpow : V ^ ((2 : ℝ) / 3) < (b - lam2) / d := by
      rw [lt_div_iff₀ hd]
      nlinarith
    have h1 : (V ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) < ((b - lam2) / d) ^ ((3 : ℝ) / 2) :=
      rpow_lt_rpow (rpow_nonneg hV.le _) hpow (by norm_num)
    rw [← rpow_mul hV.le] at h1
    norm_num at h1
    exact h1
  · rintro ⟨hbl, hlt⟩
    have h1 : V ^ ((2 : ℝ) / 3) < criticalVolume lam2 b d ^ ((2 : ℝ) / 3) :=
      rpow_lt_rpow hV.le hlt (by norm_num)
    rw [criticalVolume_rpow_two_thirds hbl.le hd, lt_div_iff₀ hd] at h1
    nlinarith

/-- `(V_c, V_c)` is a critical point of `untreatedField` when `b > λ₂`. -/
theorem untreatedField_criticalVolume {lam1 lam2 b d : ℝ}
    (hb : lam2 < b) (hd : 0 < d) :
    untreatedField lam1 lam2 b d (criticalVolume lam2 b d, criticalVolume lam2 b d) = (0, 0) := by
  have hVc : 0 < criticalVolume lam2 b d := criticalVolume_pos hb hd
  ext
  · simp [untreatedTumorRHS, div_self hVc.ne']
  · simp only [untreatedField_snd, untreatedVasculatureRHS,
      criticalVolume_rpow_two_thirds hb.le hd]
    field_simp [hd.ne']
    ring

/-- Characterization of equilibria of `untreatedField` in the open positive quadrant `(0, ∞)²`. -/
theorem untreatedField_eq_zero_iff {lam1 lam2 b d V K : ℝ}
    (hlam1 : lam1 ≠ 0) (hlam2 : 0 ≤ lam2) (hd : 0 < d) (hV : 0 < V) (hK : 0 < K) :
    untreatedField lam1 lam2 b d (V, K) = (0, 0) ↔
      lam2 < b ∧ V = criticalVolume lam2 b d ∧ K = criticalVolume lam2 b d := by
  constructor
  · intro hzero
    have h1 : -lam1 * V * Real.log (V / K) = 0 := congrArg Prod.fst hzero
    have h2 : untreatedVasculatureRHS lam2 b d V K = 0 := congrArg Prod.snd hzero
    have hlog : Real.log (V / K) = 0 := by
      rcases mul_eq_zero.mp h1 with h1a | hlog
      · rcases mul_eq_zero.mp h1a with hlam | hV0
        · exact absurd (neg_eq_zero.mp hlam) hlam1
        · linarith
      · exact hlog
    have hVK : V = K := by
      have hdiv : V / K = 1 := (log_eq_zero.mp hlog).resolve_left (div_pos hV hK).ne'
        |>.resolve_right (by linarith [div_pos hV hK])
      exact (div_eq_one_iff_eq hK.ne').mp hdiv
    subst hVK
    rw [untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd hV] at h2
    have hden : 0 < lam2 + d * V ^ ((2 : ℝ) / 3) :=
      add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hV _))
    have hnull : vasculatureNullcline lam2 b d V = V := by
      have hsub : vasculatureNullcline lam2 b d V - V = 0 :=
        (mul_eq_zero.mp h2).resolve_left hden.ne'
      linarith
    have hnot_lt : ¬ vasculatureNullcline lam2 b d V < V := by linarith
    have hnot_gt : ¬ V < vasculatureNullcline lam2 b d V := by linarith
    rw [vasculatureNullcline_lt_self_iff hlam2 hd hV, not_or] at hnot_lt
    rw [vasculatureNullcline_gt_self_iff hlam2 hd hV, not_and] at hnot_gt
    have hbl : lam2 < b := lt_of_not_ge hnot_lt.1
    refine ⟨hbl, ?_, ?_⟩ <;> linarith [hnot_gt hbl]
  · rintro ⟨hbl, rfl, rfl⟩
    exact untreatedField_criticalVolume hbl hd

/-- As `V → +∞`, the vascular nullcline `γ(V) → +∞`. -/
theorem vasculatureNullcline_tendsto_atTop {lam2 b d : ℝ}
    (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) :
    Tendsto (vasculatureNullcline lam2 b d) atTop atTop := by
  have h13 : Tendsto (fun V : ℝ ↦ (b / (lam2 + d)) * V ^ ((1 : ℝ) / 3)) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hb (add_pos_of_nonneg_of_pos hlam2 hd))
      (tendsto_rpow_atTop (by norm_num))
  refine tendsto_atTop_mono' atTop ?_ h13
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with V hV
  have hVpos : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hden1 : 0 < lam2 + d * V ^ ((2 : ℝ) / 3) :=
    add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hVpos _))
  have hden2 : 0 < lam2 + d := add_pos_of_nonneg_of_pos hlam2 hd
  rw [vasculatureNullcline, div_mul_eq_mul_div, div_le_div_iff₀ hden2 hden1]
  have hV_eq : V = V ^ ((1 : ℝ) / 3) * V ^ ((2 : ℝ) / 3) := by
    rw [← rpow_add hVpos]; norm_num
  have h13_le : V ^ ((1 : ℝ) / 3) ≤ V := by
    conv_rhs => rw [← rpow_one V]
    exact rpow_le_rpow_of_exponent_le hV (by norm_num)
  have hmul : V ^ ((1 : ℝ) / 3) * (lam2 + d * V ^ ((2 : ℝ) / 3)) ≤ (lam2 + d) * V := by
    calc V ^ ((1 : ℝ) / 3) * (lam2 + d * V ^ ((2 : ℝ) / 3))
        = lam2 * V ^ ((1 : ℝ) / 3) + d * (V ^ ((1 : ℝ) / 3) * V ^ ((2 : ℝ) / 3)) := by ring
      _ = lam2 * V ^ ((1 : ℝ) / 3) + d * V := by rw [← hV_eq]
      _ ≤ lam2 * V + d * V := by nlinarith
      _ = (lam2 + d) * V := by ring
  nlinarith [mul_pos hb hVpos]

/-- `untreatedField` is `C^∞` on the open positive quadrant `{p | 0 < p.1 ∧ 0 < p.2}`. -/
theorem contDiffOn_untreatedField (lam1 lam2 b d : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (untreatedField lam1 lam2 b d) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  refine ContDiffOn.prodMk ?_ ?_
  · have hdiv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 / p.2) {p | 0 < p.1 ∧ 0 < p.2} :=
      contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn fun _ hp ↦ hp.2.ne'
    have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Real.log (p.1 / p.2))
        {p | 0 < p.1 ∧ 0 < p.2} :=
      hdiv.log fun _ hp ↦ (div_pos hp.1 hp.2).ne'
    exact (contDiffOn_const.mul contDiff_fst.contDiffOn).mul hlog
  · have hrpow : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 ^ ((2 : ℝ) / 3))
        {p | 0 < p.1 ∧ 0 < p.2} :=
      contDiff_fst.contDiffOn.rpow contDiffOn_const fun _ hp ↦ hp.1.ne'
    exact ((contDiffOn_const.mul contDiff_snd.contDiffOn).add
      (contDiffOn_const.mul contDiff_fst.contDiffOn)).sub
      ((contDiffOn_const.mul contDiff_snd.contDiffOn).mul hrpow)

end Papers.arxiv_2503_10670
