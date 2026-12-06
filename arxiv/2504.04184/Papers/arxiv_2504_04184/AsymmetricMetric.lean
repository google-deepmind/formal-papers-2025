module

/- Source paper attribution (adapted work):
Tatsuhiko Yagasaki, "Note on the induced metric on power sets of groups",
arXiv:2504.04184 (2025-04-05), https://arxiv.org/abs/2504.04184.
Original paper copyright (c) 2025 Tatsuhiko Yagasaki, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Asymmetric Metrics and Hausdorff Metrics on Power Sets

This module develops the general theory of extended additive and multiplicative asymmetric metrics
taking values in `ℝ≥0∞`, together with symmetrization, isometric and quasi-isometric maps,
asymmetric metrics on function spaces, product asymmetric metrics, and asymmetric Hausdorff metrics
on power sets, including the discrete-valued case.

## Main declarations

- `Metric.asymExp`, `Metric.asymLog`: reciprocal order-preserving bijections between `ℝ≥0∞` and
  `{x : ℝ≥0∞ | 1 ≤ x}` converting between additive and multiplicative asymmetric metrics.
- `Metric.IsAsymMetric`, `Metric.IsNondegenerateAsymMetric`, `Metric.IsExtPseudoMetric`,
  `Metric.IsExtMetric`: extended additive asymmetric metrics, pseudometrics, and metrics.
- `Metric.IsMulAsymMetric`, `Metric.IsNondegenerateMulAsymMetric`, `Metric.IsMulPseudoMetric`,
  `Metric.IsMulMetric`: extended multiplicative asymmetric metrics, pseudometrics, and metrics.
- `Metric.symmetrize`: symmetrization `max (d x y) (d y x)` of a two-variable function.
- `Metric.IsAsymIsometric`, `Metric.IsAsymIsometry`, `Metric.IsAsymOneLipschitz`,
  `Metric.IsAsymQuasiIsometricMap`, `Metric.IsMulQuasiIsometricMap`, `Metric.IsCloseMaps`,
  `Metric.IsAsymQuasiIsometry`, `Metric.IsMulQuasiIsometry`: maps between asymmetric metric spaces.
- `Metric.QuasiLe`, `Metric.QuasiEquiv`: quasi-comparison and quasi-equivalence of extended
  nonnegative functions.
- `Metric.funcAddMetric`, `Metric.funcMulMetric`, `Metric.prodAsymMetric`,
  `Metric.prodMulAsymMetric`: asymmetric metrics on function spaces and products.
- `Metric.asymClosedBall`, `Metric.asymNbhd`, `Metric.asymInfBall`, `Metric.asymInfNbhd`,
  `Metric.asymHausdorff`, `Metric.asymHausdorffNbhd`, `Metric.asymHausdorffInfNbhd`,
  `Metric.IsAsymClosed`: balls, neighborhoods, and the asymmetric Hausdorff metric on power sets.
- `Metric.floorIn`: maximum element of a locally finite subset `J ⊆ ℝ≥0` below a bound, with
  simplifications of balls, neighborhoods, and `asymHausdorff` for discrete-valued asymmetric
  metrics.

## Source correspondence

Formalizes Section 2 ("Basics on asymmetric metrics and Hausdorff metrics") of Tatsuhiko Yagasaki,
*Note on the induced metric on power sets of groups*, `arXiv:2504.04184v1` (`Metric_SG.tex`,
Definitions 2.1–2.2, Notation 2.5, and Section 2.1–2.2).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2504_04184

namespace Metric

/-! ### Extended exponential and logarithm -/

section ExpLog

/-- The extended exponential map sending `x : ℝ≥0∞` to `exp x ∈ [1, ∞] ⊆ ℝ≥0∞`. -/
noncomputable def asymExp (x : ℝ≥0∞) : ℝ≥0∞ := EReal.exp (x : EReal)

lemma asymExp_def (x : ℝ≥0∞) : asymExp x = EReal.exp (x : EReal) := rfl

/-- The extended logarithm map sending `x : ℝ≥0∞` to `max 0 (log x) ∈ ℝ≥0∞`, agreeing with `log`
on `[1, ∞]`. -/
noncomputable def asymLog (x : ℝ≥0∞) : ℝ≥0∞ := (ENNReal.log x).toENNReal

lemma asymLog_def (x : ℝ≥0∞) : asymLog x = (ENNReal.log x).toENNReal := rfl

@[simp, grind =] lemma asymExp_zero : asymExp 0 = 1 := by simp [asymExp]
@[simp, grind =] lemma asymExp_top : asymExp ⊤ = ⊤ := by simp [asymExp]
@[simp, grind =] lemma asymExp_coe (r : ℝ≥0) :
    asymExp (r : ℝ≥0∞) = ENNReal.ofReal (Real.exp r) := by
  rw [asymExp, ← EReal.coe_ennreal_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal, EReal.exp_coe]
lemma one_le_asymExp (x : ℝ≥0∞) : 1 ≤ asymExp x :=
  (EReal.one_le_exp_iff).mpr (EReal.coe_ennreal_nonneg x)
@[simp] lemma asymExp_ne_zero (x : ℝ≥0∞) : asymExp x ≠ 0 :=
  (zero_lt_one.trans_le (one_le_asymExp x)).ne'
@[simp, grind =] lemma asymExp_eq_top_iff {x : ℝ≥0∞} : asymExp x = ⊤ ↔ x = ⊤ := by simp [asymExp]
@[simp, grind =] lemma asymExp_eq_one_iff {x : ℝ≥0∞} : asymExp x = 1 ↔ x = 0 := by
  rw [asymExp, ← EReal.exp_zero, EReal.exp_strictMono.injective.eq_iff,
    ← EReal.coe_ennreal_zero, EReal.coe_ennreal_eq_coe_ennreal_iff]
lemma asymExp_strictMono : StrictMono asymExp :=
  fun _ _ h ↦ EReal.exp_strictMono (EReal.coe_ennreal_strictMono h)
lemma asymExp_mono : Monotone asymExp := asymExp_strictMono.monotone
@[simp, grind =] lemma asymExp_le_asymExp_iff {x y : ℝ≥0∞} : asymExp x ≤ asymExp y ↔ x ≤ y :=
  asymExp_strictMono.le_iff_le
@[simp, grind =] lemma asymExp_lt_asymExp_iff {x y : ℝ≥0∞} : asymExp x < asymExp y ↔ x < y :=
  asymExp_strictMono.lt_iff_lt
@[simp, grind =] lemma asymExp_inj {x y : ℝ≥0∞} : asymExp x = asymExp y ↔ x = y :=
  asymExp_strictMono.injective.eq_iff
lemma asymExp_add (x y : ℝ≥0∞) : asymExp (x + y) = asymExp x * asymExp y := by
  rw [asymExp, EReal.coe_ennreal_add, EReal.exp_add, asymExp, asymExp]
lemma asymExp_rpow (x : ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c) :
    (asymExp x) ^ c = asymExp (ENNReal.ofReal c * x) := by
  rw [asymExp, ← EReal.exp_mul, asymExp]
  congr 1
  rw [mul_comm, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc]
lemma asymExp_nnreal_mul (c : ℝ≥0) (x : ℝ≥0∞) :
    asymExp ((c : ℝ≥0∞) * x) = (asymExp x) ^ (c : ℝ) := by
  rw [asymExp_rpow x c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
lemma asymExp_max (x y : ℝ≥0∞) : asymExp (max x y) = max (asymExp x) (asymExp y) :=
  asymExp_mono.map_max

@[simp, grind =] lemma asymLog_one : asymLog 1 = 0 := by simp [asymLog]
@[simp, grind =] lemma asymLog_top : asymLog ⊤ = ⊤ := by simp [asymLog]
lemma asymLog_of_le_one {x : ℝ≥0∞} (hx : x ≤ 1) : asymLog x = 0 :=
  EReal.toENNReal_of_nonpos (ENNReal.log_le_zero_iff.mpr hx)
@[simp, grind =] lemma asymLog_eq_top_iff {x : ℝ≥0∞} : asymLog x = ⊤ ↔ x = ⊤ := by simp [asymLog]
lemma asymLog_mono : Monotone asymLog :=
  fun _ _ h ↦ EReal.toENNReal_le_toENNReal (ENNReal.log_monotone h)
@[simp, grind =] lemma asymLog_asymExp (x : ℝ≥0∞) : asymLog (asymExp x) = x := by
  rw [asymLog, asymExp, EReal.log_exp, EReal.toENNReal_coe]
lemma asymExp_asymLog {x : ℝ≥0∞} (hx : 1 ≤ x) : asymExp (asymLog x) = x := by
  rw [asymExp, asymLog, EReal.coe_toENNReal (ENNReal.zero_le_log_iff.mpr hx), ENNReal.exp_log]
lemma asymLog_eq_zero_iff {x : ℝ≥0∞} (hx : 1 ≤ x) : asymLog x = 0 ↔ x = 1 :=
  ⟨fun h ↦ by rw [← asymExp_asymLog hx, h, asymExp_zero], fun h ↦ h ▸ asymLog_one⟩
lemma asymLog_le_asymLog_iff {x y : ℝ≥0∞} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    asymLog x ≤ asymLog y ↔ x ≤ y := by
  rw [← asymExp_le_asymExp_iff, asymExp_asymLog hx, asymExp_asymLog hy]
lemma asymLog_le_iff {x r : ℝ≥0∞} (hx : 1 ≤ x) : asymLog x ≤ r ↔ x ≤ asymExp r := by
  rw [← asymExp_le_asymExp_iff, asymExp_asymLog hx]
lemma le_asymLog_iff {r x : ℝ≥0∞} (hx : 1 ≤ x) : r ≤ asymLog x ↔ asymExp r ≤ x := by
  rw [← asymExp_le_asymExp_iff, asymExp_asymLog hx]
lemma asymLog_mul {x y : ℝ≥0∞} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    asymLog (x * y) = asymLog x + asymLog y := by
  have hxy : 1 ≤ x * y := one_mul (1 : ℝ≥0∞) ▸ mul_le_mul' hx hy
  rw [← asymExp_inj, asymExp_asymLog hxy, asymExp_add, asymExp_asymLog hx, asymExp_asymLog hy]
lemma asymLog_rpow {x : ℝ≥0∞} (hx : 1 ≤ x) {c : ℝ} (hc : 0 ≤ c) :
    asymLog (x ^ c) = ENNReal.ofReal c * asymLog x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [← asymExp_inj, asymExp_asymLog (ENNReal.one_le_rpow hx hc_pos),
      ← asymExp_rpow _ hc_pos.le, asymExp_asymLog hx]
lemma asymLog_max (x y : ℝ≥0∞) : asymLog (max x y) = max (asymLog x) (asymLog y) :=
  asymLog_mono.map_max
lemma asymExp_coe_toNNReal (r : ℝ≥0) : ((Real.exp r).toNNReal : ℝ≥0∞) = asymExp (r : ℝ≥0∞) := by
  rw [asymExp_coe, ENNReal.ofReal]
lemma one_le_exp_toNNReal (r : ℝ≥0) : (1 : ℝ≥0) ≤ (Real.exp r).toNNReal :=
  (Real.le_toNNReal_iff_coe_le (Real.exp_pos _).le).mpr (Real.one_le_exp r.coe_nonneg)
lemma asymLog_coe_of_one_le {D : ℝ≥0} (hD : 1 ≤ D) :
    asymLog (D : ℝ≥0∞) = ((Real.log D).toNNReal : ℝ≥0∞) := by
  rw [asymLog, ENNReal.log_of_nnreal (ne_of_gt (lt_of_lt_of_le zero_lt_one hD)),
    EReal.real_coe_toENNReal, ENNReal.ofReal]

private lemma ennreal_le_of_forall_nnreal_le {a b : ℝ≥0∞}
    (h : ∀ r : ℝ≥0, b ≤ r → a ≤ r) : a ≤ b := by
  by_cases hb : b = ⊤
  · simp [hb]
  · simpa [ENNReal.coe_toNNReal hb] using h b.toNNReal (ENNReal.coe_toNNReal hb).ge

end ExpLog

/-! ### Additive and multiplicative asymmetric metrics -/

section Definitions

variable {X : Type*}

/-- An extended additive asymmetric metric `d : X → X → ℝ≥0∞` satisfies `d x x = 0` and the
triangle inequality `d x z ≤ d x y + d y z`. -/
structure IsAsymMetric (d : X → X → ℝ≥0∞) : Prop where
  /-- Distance from a point to itself is zero. -/
  self : ∀ x, d x x = 0
  /-- Oriented triangle inequality. -/
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- A nondegenerate additive asymmetric metric additionally satisfies
`d x y = 0 ∧ d y x = 0 → x = y`. -/
structure IsNondegenerateAsymMetric (d : X → X → ℝ≥0∞) : Prop extends IsAsymMetric d where
  /-- Points at mutual distance zero coincide. -/
  eq_of_zero : ∀ {x y}, d x y = 0 → d y x = 0 → x = y

/-- An extended additive pseudometric is a symmetric asymmetric metric. -/
structure IsExtPseudoMetric (d : X → X → ℝ≥0∞) : Prop extends IsAsymMetric d where
  /-- Symmetry of distance. -/
  symm : ∀ x y, d x y = d y x

/-- An extended additive metric is a nondegenerate symmetric asymmetric metric. -/
structure IsExtMetric (d : X → X → ℝ≥0∞) : Prop extends IsNondegenerateAsymMetric d where
  /-- Symmetry of distance. -/
  symm : ∀ x y, d x y = d y x

/-- An extended multiplicative asymmetric metric `ρ : X → X → ℝ≥0∞` takes values in `[1, ∞]`
and satisfies `ρ x x = 1` and `ρ x z ≤ ρ x y * ρ y z`. -/
structure IsMulAsymMetric (ρ : X → X → ℝ≥0∞) : Prop where
  /-- Every value is at least `1`. -/
  one_le : ∀ x y, 1 ≤ ρ x y
  /-- Distance from a point to itself is `1`. -/
  self : ∀ x, ρ x x = 1
  /-- Oriented multiplicative triangle inequality. -/
  triangle : ∀ x y z, ρ x z ≤ ρ x y * ρ y z

/-- A nondegenerate multiplicative asymmetric metric additionally satisfies
`ρ x y = 1 ∧ ρ y x = 1 → x = y`. -/
structure IsNondegenerateMulAsymMetric (ρ : X → X → ℝ≥0∞) : Prop extends IsMulAsymMetric ρ where
  /-- Points at mutual multiplicative distance `1` coincide. -/
  eq_of_one : ∀ {x y}, ρ x y = 1 → ρ y x = 1 → x = y

/-- An extended multiplicative pseudometric is a symmetric multiplicative asymmetric metric. -/
structure IsMulPseudoMetric (ρ : X → X → ℝ≥0∞) : Prop extends IsMulAsymMetric ρ where
  /-- Symmetry of multiplicative distance. -/
  symm : ∀ x y, ρ x y = ρ y x

/-- An extended multiplicative metric is a nondegenerate symmetric multiplicative asymmetric
metric. -/
structure IsMulMetric (ρ : X → X → ℝ≥0∞) : Prop extends IsNondegenerateMulAsymMetric ρ where
  /-- Symmetry of multiplicative distance. -/
  symm : ∀ x y, ρ x y = ρ y x

lemma IsExtMetric.toIsExtPseudoMetric {d : X → X → ℝ≥0∞} (hd : IsExtMetric d) :
    IsExtPseudoMetric d := ⟨hd.toIsAsymMetric, hd.symm⟩
lemma IsExtMetric.eq_of_zero_single {d : X → X → ℝ≥0∞} (hd : IsExtMetric d) {x y : X}
    (h : d x y = 0) : x = y := hd.eq_of_zero h (hd.symm y x ▸ h)
lemma IsMulMetric.toIsMulPseudoMetric {ρ : X → X → ℝ≥0∞} (hρ : IsMulMetric ρ) :
    IsMulPseudoMetric ρ := ⟨hρ.toIsMulAsymMetric, hρ.symm⟩
lemma IsMulMetric.eq_of_one_single {ρ : X → X → ℝ≥0∞} (hρ : IsMulMetric ρ) {x y : X}
    (h : ρ x y = 1) : x = y := hρ.eq_of_one h (hρ.symm y x ▸ h)
lemma IsNondegenerateAsymMetric.zero_iff {d : X → X → ℝ≥0∞} (hd : IsNondegenerateAsymMetric d)
    {x y : X} : (d x y = 0 ∧ d y x = 0) ↔ x = y :=
  ⟨fun ⟨h1, h2⟩ ↦ hd.eq_of_zero h1 h2, fun h ↦ h ▸ ⟨hd.self x, hd.self x⟩⟩
lemma IsNondegenerateMulAsymMetric.one_iff {ρ : X → X → ℝ≥0∞}
    (hρ : IsNondegenerateMulAsymMetric ρ) {x y : X} : (ρ x y = 1 ∧ ρ y x = 1) ↔ x = y :=
  ⟨fun ⟨h1, h2⟩ ↦ hρ.eq_of_one h1 h2, fun h ↦ h ▸ ⟨hρ.self x, hρ.self x⟩⟩
lemma IsAsymMetric.restrict {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) (A : Set X) :
    IsAsymMetric (fun a b : A ↦ d a b) := ⟨fun a ↦ hd.self a, fun a b c ↦ hd.triangle a b c⟩
lemma IsNondegenerateAsymMetric.restrict {d : X → X → ℝ≥0∞} (hd : IsNondegenerateAsymMetric d)
    (A : Set X) : IsNondegenerateAsymMetric (fun a b : A ↦ d a b) :=
  ⟨hd.toIsAsymMetric.restrict A, fun h1 h2 ↦ Subtype.ext (hd.eq_of_zero h1 h2)⟩
lemma IsMulAsymMetric.restrict {ρ : X → X → ℝ≥0∞} (hρ : IsMulAsymMetric ρ) (A : Set X) :
    IsMulAsymMetric (fun a b : A ↦ ρ a b) :=
  ⟨fun a b ↦ hρ.one_le a b, fun a ↦ hρ.self a, fun a b c ↦ hρ.triangle a b c⟩
lemma IsNondegenerateMulAsymMetric.restrict {ρ : X → X → ℝ≥0∞}
    (hρ : IsNondegenerateMulAsymMetric ρ) (A : Set X) :
    IsNondegenerateMulAsymMetric (fun a b : A ↦ ρ a b) :=
  ⟨hρ.toIsMulAsymMetric.restrict A, fun h1 h2 ↦ Subtype.ext (hρ.eq_of_one h1 h2)⟩

lemma IsAsymMetric.asymExp {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) :
    IsMulAsymMetric (fun x y ↦ asymExp (d x y)) :=
  ⟨fun x y ↦ one_le_asymExp (d x y), fun x ↦ by rw [hd.self, asymExp_zero],
    fun x y z ↦ by rw [← asymExp_add]; exact asymExp_mono (hd.triangle x y z)⟩
lemma IsNondegenerateAsymMetric.asymExp {d : X → X → ℝ≥0∞} (hd : IsNondegenerateAsymMetric d) :
    IsNondegenerateMulAsymMetric (fun x y ↦ asymExp (d x y)) :=
  ⟨hd.toIsAsymMetric.asymExp, fun h1 h2 ↦
    hd.eq_of_zero (asymExp_eq_one_iff.mp h1) (asymExp_eq_one_iff.mp h2)⟩
lemma IsExtPseudoMetric.asymExp {d : X → X → ℝ≥0∞} (hd : IsExtPseudoMetric d) :
    IsMulPseudoMetric (fun x y ↦ asymExp (d x y)) :=
  ⟨hd.toIsAsymMetric.asymExp, fun x y ↦ by rw [hd.symm x y]⟩
lemma IsExtMetric.asymExp {d : X → X → ℝ≥0∞} (hd : IsExtMetric d) :
    IsMulMetric (fun x y ↦ asymExp (d x y)) :=
  ⟨hd.toIsNondegenerateAsymMetric.asymExp, fun x y ↦ by rw [hd.symm x y]⟩
lemma IsMulAsymMetric.asymLog {ρ : X → X → ℝ≥0∞} (hρ : IsMulAsymMetric ρ) :
    IsAsymMetric (fun x y ↦ asymLog (ρ x y)) :=
  ⟨fun x ↦ by rw [hρ.self, asymLog_one], fun x y z ↦ by
    rw [← asymLog_mul (hρ.one_le x y) (hρ.one_le y z)]
    exact asymLog_mono (hρ.triangle x y z)⟩
lemma IsNondegenerateMulAsymMetric.asymLog {ρ : X → X → ℝ≥0∞}
    (hρ : IsNondegenerateMulAsymMetric ρ) :
    IsNondegenerateAsymMetric (fun x y ↦ asymLog (ρ x y)) :=
  ⟨hρ.toIsMulAsymMetric.asymLog, fun h1 h2 ↦
    hρ.eq_of_one ((asymLog_eq_zero_iff (hρ.one_le _ _)).mp h1)
      ((asymLog_eq_zero_iff (hρ.one_le _ _)).mp h2)⟩
lemma IsMulPseudoMetric.asymLog {ρ : X → X → ℝ≥0∞} (hρ : IsMulPseudoMetric ρ) :
    IsExtPseudoMetric (fun x y ↦ asymLog (ρ x y)) :=
  ⟨hρ.toIsMulAsymMetric.asymLog, fun x y ↦ by rw [hρ.symm x y]⟩
lemma IsMulMetric.asymLog {ρ : X → X → ℝ≥0∞} (hρ : IsMulMetric ρ) :
    IsExtMetric (fun x y ↦ asymLog (ρ x y)) :=
  ⟨hρ.toIsNondegenerateMulAsymMetric.asymLog, fun x y ↦ by rw [hρ.symm x y]⟩

lemma isMulAsymMetric_iff_asymLog {ρ : X → X → ℝ≥0∞} :
    IsMulAsymMetric ρ ↔ (∀ x y, 1 ≤ ρ x y) ∧ IsAsymMetric (fun x y ↦ asymLog (ρ x y)) := by
  refine ⟨fun hρ ↦ ⟨hρ.one_le, hρ.asymLog⟩, fun ⟨h1, hlog⟩ ↦ ⟨h1, fun x ↦ ?_, fun x y z ↦ ?_⟩⟩
  · exact (asymLog_eq_zero_iff (h1 x x)).mp (hlog.self x)
  · rw [← asymLog_le_asymLog_iff (h1 x z) (one_mul (1 : ℝ≥0∞) ▸ mul_le_mul' (h1 x y) (h1 y z)),
      asymLog_mul (h1 x y) (h1 y z)]
    exact hlog.triangle x y z

lemma isNondegenerateMulAsymMetric_iff_asymLog {ρ : X → X → ℝ≥0∞} :
    IsNondegenerateMulAsymMetric ρ ↔
      (∀ x y, 1 ≤ ρ x y) ∧ IsNondegenerateAsymMetric (fun x y ↦ asymLog (ρ x y)) :=
  ⟨fun hρ ↦ ⟨hρ.one_le, hρ.asymLog⟩, fun ⟨h1, hlog⟩ ↦
    ⟨isMulAsymMetric_iff_asymLog.mpr ⟨h1, hlog.toIsAsymMetric⟩, fun hxy hyx ↦
      hlog.eq_of_zero (by rw [hxy, asymLog_one]) (by rw [hyx, asymLog_one])⟩⟩

end Definitions

/-! ### Symmetrization -/

section Symmetrize

variable {X : Type*}

/-- The symmetrization `d̂(x, y) = max (d x y) (d y x)` of a two-variable function into `ℝ≥0∞`. -/
def symmetrize (d : X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ := max (d x y) (d y x)

lemma symmetrize_def (d : X → X → ℝ≥0∞) (x y : X) : symmetrize d x y = max (d x y) (d y x) := rfl
@[simp, grind =] lemma symmetrize_apply (d : X → X → ℝ≥0∞) (x y : X) :
    symmetrize d x y = max (d x y) (d y x) := rfl
lemma symmetrize_comm (d : X → X → ℝ≥0∞) (x y : X) : symmetrize d x y = symmetrize d y x :=
  max_comm (d x y) (d y x)
lemma le_symmetrize_left (d : X → X → ℝ≥0∞) (x y : X) : d x y ≤ symmetrize d x y := le_max_left _ _
lemma le_symmetrize_right (d : X → X → ℝ≥0∞) (x y : X) : d y x ≤ symmetrize d x y :=
  le_max_right _ _
lemma symmetrize_le_iff (d : X → X → ℝ≥0∞) {x y : X} {r : ℝ≥0∞} :
    symmetrize d x y ≤ r ↔ d x y ≤ r ∧ d y x ≤ r := max_le_iff
lemma symmetrize_asymExp (d : X → X → ℝ≥0∞) (x y : X) :
    symmetrize (fun a b ↦ asymExp (d a b)) x y = asymExp (symmetrize d x y) :=
  (asymExp_max (d x y) (d y x)).symm
lemma symmetrize_asymLog (ρ : X → X → ℝ≥0∞) (x y : X) :
    symmetrize (fun a b ↦ asymLog (ρ a b)) x y = asymLog (symmetrize ρ x y) :=
  (asymLog_max (ρ x y) (ρ y x)).symm

lemma IsAsymMetric.symmetrize {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) :
    IsExtPseudoMetric (symmetrize d) where
  self x := by simp [hd.self]
  triangle x y z :=
    max_le
      ((hd.triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hd.triangle z y x).trans (by
        rw [add_comm]
        exact add_le_add (le_max_right _ _) (le_max_right _ _)))
  symm := symmetrize_comm d

/-- The symmetrization of an additive asymmetric metric is a metric if and only if the asymmetric
metric is nondegenerate. -/
theorem isExtMetric_symmetrize_iff {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) :
    IsExtMetric (symmetrize d) ↔ IsNondegenerateAsymMetric d := by
  refine ⟨fun h ↦ ⟨hd, fun hxy hyx ↦ h.eq_of_zero (by simp [hxy, hyx]) (by simp [hxy, hyx])⟩,
    fun h ↦ ⟨⟨hd.symmetrize.toIsAsymMetric, fun hxy _ ↦ ?_⟩, symmetrize_comm d⟩⟩
  have hle : symmetrize d _ _ ≤ 0 := hxy.le
  rw [symmetrize_le_iff, nonpos_iff_eq_zero, nonpos_iff_eq_zero] at hle
  exact h.eq_of_zero hle.1 hle.2

lemma IsMulAsymMetric.symmetrize {ρ : X → X → ℝ≥0∞} (hρ : IsMulAsymMetric ρ) :
    IsMulPseudoMetric (symmetrize ρ) where
  one_le x y := (hρ.one_le x y).trans (le_max_left _ _)
  self x := by simp [hρ.self]
  triangle x y z :=
    max_le
      ((hρ.triangle x y z).trans (mul_le_mul' (le_max_left _ _) (le_max_left _ _)))
      ((hρ.triangle z y x).trans (by
        rw [mul_comm]
        exact mul_le_mul' (le_max_right _ _) (le_max_right _ _)))
  symm := symmetrize_comm ρ

/-- The symmetrization of a multiplicative asymmetric metric is a multiplicative metric if and only
if the multiplicative asymmetric metric is nondegenerate. -/
theorem isMulMetric_symmetrize_iff {ρ : X → X → ℝ≥0∞} (hρ : IsMulAsymMetric ρ) :
    IsMulMetric (symmetrize ρ) ↔ IsNondegenerateMulAsymMetric ρ := by
  refine ⟨fun h ↦ ⟨hρ, fun hxy hyx ↦ h.eq_of_one (by simp [hxy, hyx]) (by simp [hxy, hyx])⟩,
    fun h ↦ ⟨⟨hρ.symmetrize.toIsMulAsymMetric, fun hxy _ ↦ ?_⟩, symmetrize_comm ρ⟩⟩
  have hle : symmetrize ρ _ _ ≤ 1 := hxy.le
  rw [symmetrize_le_iff] at hle
  exact h.eq_of_one (le_antisymm hle.1 (hρ.one_le _ _)) (le_antisymm hle.2 (hρ.one_le _ _))

end Symmetrize

/-! ### Maps, isometries, quasi-isometries, and quasi-equivalence -/

section Maps

variable {X Y Z W : Type*}

/-- A map `f : X → Y` is isometric with respect to `d` and `ρ` if it preserves distances. -/
def IsAsymIsometric (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  ∀ x x', ρ (f x) (f x') = d x x'
lemma isAsymIsometric_def (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsAsymIsometric d ρ f ↔ ∀ x x', ρ (f x) (f x') = d x x' := Iff.rfl
@[simp, grind =] lemma isAsymIsometric_iff (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsAsymIsometric d ρ f ↔ ∀ x x', ρ (f x) (f x') = d x x' := Iff.rfl

/-- An isometric map from a nondegenerate additive asymmetric metric space is injective. -/
theorem IsAsymIsometric.injective {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞} {f : X → Y}
    (hf : IsAsymIsometric d ρ f) (hd : IsNondegenerateAsymMetric d) (hρ : IsAsymMetric ρ) :
    Function.Injective f := fun x x' hfx ↦
  hd.eq_of_zero (by rw [← hf x x', hfx, hρ.self]) (by rw [← hf x' x, hfx, hρ.self])

/-- An isometric map from a nondegenerate multiplicative asymmetric metric space is injective. -/
theorem IsAsymIsometric.injective_mul {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞} {f : X → Y}
    (hf : IsAsymIsometric d ρ f) (hd : IsNondegenerateMulAsymMetric d) (hρ : IsMulAsymMetric ρ) :
    Function.Injective f := fun x x' hfx ↦
  hd.eq_of_one (by rw [← hf x x', hfx, hρ.self]) (by rw [← hf x' x, hfx, hρ.self])

/-- An isometry between asymmetric metric spaces is an isometric bijection. -/
def IsAsymIsometry (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  IsAsymIsometric d ρ f ∧ Function.Bijective f
lemma isAsymIsometry_def (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsAsymIsometry d ρ f ↔ IsAsymIsometric d ρ f ∧ Function.Bijective f := Iff.rfl
@[simp, grind =] lemma isAsymIsometry_iff (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsAsymIsometry d ρ f ↔ IsAsymIsometric d ρ f ∧ Function.Bijective f := Iff.rfl

/-- A `1`-Lipschitz (nonexpansive) map between asymmetric metric spaces. -/
def IsAsymOneLipschitz (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  ∀ x x', ρ (f x) (f x') ≤ d x x'
lemma isAsymOneLipschitz_def (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsAsymOneLipschitz d ρ f ↔ ∀ x x', ρ (f x) (f x') ≤ d x x' := Iff.rfl
@[simp, grind =] lemma isAsymOneLipschitz_iff (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsAsymOneLipschitz d ρ f ↔ ∀ x x', ρ (f x) (f x') ≤ d x x' := Iff.rfl

/-- An additive quasi-isometric map satisfies `ρ (f x) (f x') ≤ lam * d x x' + C` for some
`lam ≥ 1` and `C ≥ 0`. -/
def IsAsymQuasiIsometricMap (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  ∃ (lam C : ℝ≥0), 1 ≤ lam ∧ ∀ x x', ρ (f x) (f x') ≤ (lam : ℝ≥0∞) * d x x' + C
lemma isAsymQuasiIsometricMap_def (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsAsymQuasiIsometricMap d ρ f ↔
      ∃ (lam C : ℝ≥0), 1 ≤ lam ∧ ∀ x x', ρ (f x) (f x') ≤ (lam : ℝ≥0∞) * d x x' + C := Iff.rfl
@[simp, grind =] lemma isAsymQuasiIsometricMap_iff (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞)
    (f : X → Y) : IsAsymQuasiIsometricMap d ρ f ↔
      ∃ (lam C : ℝ≥0), 1 ≤ lam ∧ ∀ x x', ρ (f x) (f x') ≤ (lam : ℝ≥0∞) * d x x' + C := Iff.rfl

/-- A multiplicative quasi-isometric map satisfies `ρ (f x) (f x') ≤ D * (d x x') ^ lam` for some
`lam ≥ 1` and `D ≥ 1`. -/
def IsMulQuasiIsometricMap (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  ∃ (lam : ℝ) (D : ℝ≥0), 1 ≤ lam ∧ 1 ≤ D ∧ ∀ x x', ρ (f x) (f x') ≤ (D : ℝ≥0∞) * (d x x') ^ lam
lemma isMulQuasiIsometricMap_def (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsMulQuasiIsometricMap d ρ f ↔
      ∃ (lam : ℝ) (D : ℝ≥0), 1 ≤ lam ∧ 1 ≤ D ∧
        ∀ x x', ρ (f x) (f x') ≤ (D : ℝ≥0∞) * (d x x') ^ lam := Iff.rfl
@[simp, grind =] lemma isMulQuasiIsometricMap_iff (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞)
    (f : X → Y) : IsMulQuasiIsometricMap d ρ f ↔
      ∃ (lam : ℝ) (D : ℝ≥0), 1 ≤ lam ∧ 1 ≤ D ∧
        ∀ x x', ρ (f x) (f x') ≤ (D : ℝ≥0∞) * (d x x') ^ lam := Iff.rfl

/-- A map is a multiplicative quasi-isometric map if and only if it is an additive quasi-isometric
map after applying `asymLog`. -/
theorem isMulQuasiIsometricMap_iff_asymLog {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞} {f : X → Y}
    (hd : ∀ x x', 1 ≤ d x x') (hρ : ∀ y y', 1 ≤ ρ y y') :
    IsMulQuasiIsometricMap d ρ f ↔
      IsAsymQuasiIsometricMap (fun x x' ↦ asymLog (d x x'))
        (fun y y' ↦ asymLog (ρ y y')) f := by
  constructor
  · rintro ⟨lam, D, hlam, hD, hbound⟩
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    refine ⟨lam.toNNReal, (Real.log D).toNNReal,
      (Real.le_toNNReal_iff_coe_le hlam_pos.le).mpr hlam, fun x x' ↦ ?_⟩
    have hD1 : (1 : ℝ≥0∞) ≤ (D : ℝ≥0∞) := by exact_mod_cast hD
    have h1 := asymLog_mono (hbound x x')
    rw [asymLog_mul hD1 (ENNReal.one_le_rpow (hd x x') hlam_pos),
      asymLog_rpow (hd x x') hlam_pos.le, asymLog_coe_of_one_le hD, add_comm] at h1
    simpa [ENNReal.ofReal] using h1
  · rintro ⟨lam, C, hlam, hbound⟩
    refine ⟨(lam : ℝ), (Real.exp C).toNNReal, by exact_mod_cast hlam,
      one_le_exp_toNNReal C, fun x x' ↦ ?_⟩
    have h1 := asymExp_mono (hbound x x')
    rw [asymExp_asymLog (hρ (f x) (f x')), asymExp_add, asymExp_nnreal_mul,
      asymExp_asymLog (hd x x'), mul_comm, ← asymExp_coe_toNNReal] at h1
    exact h1

lemma IsAsymOneLipschitz.isAsymQuasiIsometricMap {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞}
    {f : X → Y} (hf : IsAsymOneLipschitz d ρ f) : IsAsymQuasiIsometricMap d ρ f :=
  ⟨1, 0, le_rfl, fun x x' ↦ by simpa using hf x x'⟩
lemma IsAsymIsometric.isAsymOneLipschitz {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞}
    {f : X → Y} (hf : IsAsymIsometric d ρ f) : IsAsymOneLipschitz d ρ f :=
  fun x x' ↦ (hf x x').le
lemma IsAsymQuasiIsometricMap.id (d : X → X → ℝ≥0∞) : IsAsymQuasiIsometricMap d d id :=
  ⟨1, 0, le_rfl, fun x x' ↦ by simp⟩
lemma IsAsymQuasiIsometricMap.comp {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞} {σ : Z → Z → ℝ≥0∞}
    {f : X → Y} {g : Y → Z} (hg : IsAsymQuasiIsometricMap ρ σ g)
    (hf : IsAsymQuasiIsometricMap d ρ f) : IsAsymQuasiIsometricMap d σ (g ∘ f) := by
  rcases hf with ⟨l1, C1, hl1, hf⟩
  rcases hg with ⟨l2, C2, hl2, hg⟩
  refine ⟨l2 * l1, l2 * C1 + C2, one_mul (1 : ℝ≥0) ▸ mul_le_mul' hl2 hl1, fun x x' ↦ ?_⟩
  calc
    σ (g (f x)) (g (f x')) ≤ (l2 : ℝ≥0∞) * ρ (f x) (f x') + C2 := hg (f x) (f x')
    _ ≤ (l2 : ℝ≥0∞) * ((l1 : ℝ≥0∞) * d x x' + C1) + C2 := by gcongr; exact hf x x'
    _ = ((l2 * l1 : ℝ≥0) : ℝ≥0∞) * d x x' + ((l2 * C1 + C2 : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rw [mul_add, mul_assoc, add_assoc]

/-- Two maps `h, h' : X → Y` are `r`-close with respect to `ρ` if
`symmetrize ρ (h x) (h' x) ≤ r` for all `x`. -/
def IsCloseMaps (ρ : Y → Y → ℝ≥0∞) (r : ℝ≥0) (h h' : X → Y) : Prop :=
  ∀ x, symmetrize ρ (h x) (h' x) ≤ r
lemma isCloseMaps_def (ρ : Y → Y → ℝ≥0∞) (r : ℝ≥0) (h h' : X → Y) :
    IsCloseMaps ρ r h h' ↔ ∀ x, symmetrize ρ (h x) (h' x) ≤ r := Iff.rfl
@[simp, grind =] lemma isCloseMaps_iff (ρ : Y → Y → ℝ≥0∞) (r : ℝ≥0) (h h' : X → Y) :
    IsCloseMaps ρ r h h' ↔ ∀ x, symmetrize ρ (h x) (h' x) ≤ r := Iff.rfl
lemma IsCloseMaps.mono {ρ : Y → Y → ℝ≥0∞} {r s : ℝ≥0} {h h' : X → Y}
    (hclose : IsCloseMaps ρ r h h') (hrs : r ≤ s) : IsCloseMaps ρ s h h' :=
  fun x ↦ (hclose x).trans (by exact_mod_cast hrs)
lemma IsCloseMaps.symm {ρ : Y → Y → ℝ≥0∞} {r : ℝ≥0} {h h' : X → Y}
    (hclose : IsCloseMaps ρ r h h') : IsCloseMaps ρ r h' h :=
  fun x ↦ by rw [symmetrize_comm]; exact hclose x
lemma IsCloseMaps.refl {ρ : Y → Y → ℝ≥0∞} (hρ : IsAsymMetric ρ) (r : ℝ≥0) (h : X → Y) :
    IsCloseMaps ρ r h h := fun x ↦ by simp [hρ.self]

/-- An additive quasi-isometry is a quasi-isometric map admitting a quasi-isometric coarse
inverse. -/
def IsAsymQuasiIsometry (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  IsAsymQuasiIsometricMap d ρ f ∧
    ∃ (g : Y → X) (r : ℝ≥0), IsAsymQuasiIsometricMap ρ d g ∧
      IsCloseMaps d r (g ∘ f) id ∧ IsCloseMaps ρ r (f ∘ g) id
lemma isAsymQuasiIsometry_def (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsAsymQuasiIsometry d ρ f ↔
      IsAsymQuasiIsometricMap d ρ f ∧
        ∃ (g : Y → X) (r : ℝ≥0), IsAsymQuasiIsometricMap ρ d g ∧
          IsCloseMaps d r (g ∘ f) id ∧ IsCloseMaps ρ r (f ∘ g) id := Iff.rfl
@[simp, grind =] lemma isAsymQuasiIsometry_iff (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsAsymQuasiIsometry d ρ f ↔
      IsAsymQuasiIsometricMap d ρ f ∧
        ∃ (g : Y → X) (r : ℝ≥0), IsAsymQuasiIsometricMap ρ d g ∧
          IsCloseMaps d r (g ∘ f) id ∧ IsCloseMaps ρ r (f ∘ g) id := Iff.rfl

/-- A multiplicative quasi-isometry is a multiplicative quasi-isometric map admitting a
multiplicative quasi-isometric coarse inverse at bounded multiplicative distance `D ≥ 1`. -/
def IsMulQuasiIsometry (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  IsMulQuasiIsometricMap d ρ f ∧
    ∃ (g : Y → X) (D : ℝ≥0), 1 ≤ D ∧ IsMulQuasiIsometricMap ρ d g ∧
      IsCloseMaps d D (g ∘ f) id ∧ IsCloseMaps ρ D (f ∘ g) id
lemma isMulQuasiIsometry_def (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsMulQuasiIsometry d ρ f ↔
      IsMulQuasiIsometricMap d ρ f ∧
        ∃ (g : Y → X) (D : ℝ≥0), 1 ≤ D ∧ IsMulQuasiIsometricMap ρ d g ∧
          IsCloseMaps d D (g ∘ f) id ∧ IsCloseMaps ρ D (f ∘ g) id := Iff.rfl
@[simp, grind =] lemma isMulQuasiIsometry_iff (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsMulQuasiIsometry d ρ f ↔
      IsMulQuasiIsometricMap d ρ f ∧
        ∃ (g : Y → X) (D : ℝ≥0), 1 ≤ D ∧ IsMulQuasiIsometricMap ρ d g ∧
          IsCloseMaps d D (g ∘ f) id ∧ IsCloseMaps ρ D (f ∘ g) id := Iff.rfl

/-- Multiplicative quasi-isometries coincide with additive quasi-isometries under `asymLog`. -/
theorem isMulQuasiIsometry_iff_asymLog {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞} {f : X → Y}
    (hd : ∀ x x', 1 ≤ d x x') (hρ : ∀ y y', 1 ≤ ρ y y') :
    IsMulQuasiIsometry d ρ f ↔
      IsAsymQuasiIsometry (fun x x' ↦ asymLog (d x x'))
        (fun y y' ↦ asymLog (ρ y y')) f := by
  constructor
  · rintro ⟨hf, g, D, hD, hg, hgf, hfg⟩
    refine ⟨(isMulQuasiIsometricMap_iff_asymLog hd hρ).mp hf, g, (Real.log D).toNNReal,
      (isMulQuasiIsometricMap_iff_asymLog hρ hd).mp hg, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [symmetrize_asymLog, ← asymLog_coe_of_one_le hD]; exact asymLog_mono (hgf x)
    · rw [symmetrize_asymLog, ← asymLog_coe_of_one_le hD]; exact asymLog_mono (hfg y)
  · rintro ⟨hf, g, r, hg, hgf, hfg⟩
    refine ⟨(isMulQuasiIsometricMap_iff_asymLog hd hρ).mpr hf, g, (Real.exp r).toNNReal,
      one_le_exp_toNNReal r, (isMulQuasiIsometricMap_iff_asymLog hρ hd).mpr hg,
      fun x ↦ ?_, fun y ↦ ?_⟩
    · have h1 := hgf x
      have hge : 1 ≤ symmetrize d ((g ∘ f) x) (id x) := (hd _ _).trans (le_symmetrize_left d _ _)
      rw [symmetrize_asymLog, asymLog_le_iff hge, ← asymExp_coe_toNNReal] at h1
      exact h1
    · have h1 := hfg y
      have hge : 1 ≤ symmetrize ρ ((f ∘ g) y) (id y) := (hρ _ _).trans (le_symmetrize_left ρ _ _)
      rw [symmetrize_asymLog, asymLog_le_iff hge, ← asymExp_coe_toNNReal] at h1
      exact h1

/-- Quasi-inequality `f ≤_q g` for extended nonnegative functions: `f ≤ lam * g + C` for some
`lam ≥ 1` and `C ≥ 0`. -/
def QuasiLe (f g : W → ℝ≥0∞) : Prop :=
  ∃ (lam C : ℝ≥0), 1 ≤ lam ∧ ∀ w, f w ≤ (lam : ℝ≥0∞) * g w + C
lemma quasiLe_def (f g : W → ℝ≥0∞) :
    QuasiLe f g ↔ ∃ (lam C : ℝ≥0), 1 ≤ lam ∧ ∀ w, f w ≤ (lam : ℝ≥0∞) * g w + C := Iff.rfl
@[simp, grind =] lemma quasiLe_iff (f g : W → ℝ≥0∞) :
    QuasiLe f g ↔ ∃ (lam C : ℝ≥0), 1 ≤ lam ∧ ∀ w, f w ≤ (lam : ℝ≥0∞) * g w + C := Iff.rfl

/-- Quasi-equivalence `f ∼_q g` for extended nonnegative functions: `f ≤_q g` and `g ≤_q f`. -/
def QuasiEquiv (f g : W → ℝ≥0∞) : Prop := QuasiLe f g ∧ QuasiLe g f
lemma quasiEquiv_def (f g : W → ℝ≥0∞) : QuasiEquiv f g ↔ QuasiLe f g ∧ QuasiLe g f := Iff.rfl
@[simp, grind =] lemma quasiEquiv_iff (f g : W → ℝ≥0∞) :
    QuasiEquiv f g ↔ QuasiLe f g ∧ QuasiLe g f := Iff.rfl

lemma QuasiLe.refl (f : W → ℝ≥0∞) : QuasiLe f f := ⟨1, 0, le_rfl, fun w ↦ by simp⟩
lemma QuasiLe.trans {f g h : W → ℝ≥0∞} (hfg : QuasiLe f g) (hgh : QuasiLe g h) : QuasiLe f h := by
  rcases hfg with ⟨l1, C1, hl1, hfg⟩
  rcases hgh with ⟨l2, C2, hl2, hgh⟩
  refine ⟨l1 * l2, l1 * C2 + C1, one_mul (1 : ℝ≥0) ▸ mul_le_mul' hl1 hl2, fun w ↦ ?_⟩
  calc
    f w ≤ (l1 : ℝ≥0∞) * g w + C1 := hfg w
    _ ≤ (l1 : ℝ≥0∞) * ((l2 : ℝ≥0∞) * h w + C2) + C1 := by gcongr; exact hgh w
    _ = ((l1 * l2 : ℝ≥0) : ℝ≥0∞) * h w + ((l1 * C2 + C1 : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rw [mul_add, mul_assoc, add_assoc]
lemma QuasiEquiv.refl (f : W → ℝ≥0∞) : QuasiEquiv f f := ⟨QuasiLe.refl f, QuasiLe.refl f⟩
lemma QuasiEquiv.symm {f g : W → ℝ≥0∞} (h : QuasiEquiv f g) : QuasiEquiv g f := ⟨h.2, h.1⟩
lemma QuasiEquiv.trans {f g h : W → ℝ≥0∞} (hfg : QuasiEquiv f g) (hgh : QuasiEquiv g h) :
    QuasiEquiv f h := ⟨hfg.1.trans hgh.1, hgh.2.trans hfg.2⟩

lemma quasiLe_symmetrize_of_quasiLe {d d' : X → X → ℝ≥0∞}
    (h : QuasiLe (Function.uncurry d) (Function.uncurry d')) :
    QuasiLe (Function.uncurry (symmetrize d)) (Function.uncurry (symmetrize d')) := by
  rcases h with ⟨lam, C, hlam, hle⟩
  refine ⟨lam, C, hlam, fun ⟨x, y⟩ ↦ ?_⟩
  simp only [Function.uncurry_apply_pair, symmetrize_apply, max_le_iff]
  exact ⟨(hle (x, y)).trans (by gcongr; exact le_max_left _ _),
    (hle (y, x)).trans (by gcongr; exact le_max_right _ _)⟩

lemma quasiEquiv_symmetrize_of_quasiEquiv {d d' : X → X → ℝ≥0∞}
    (h : QuasiEquiv (Function.uncurry d) (Function.uncurry d')) :
    QuasiEquiv (Function.uncurry (symmetrize d)) (Function.uncurry (symmetrize d')) :=
  ⟨quasiLe_symmetrize_of_quasiLe h.1, quasiLe_symmetrize_of_quasiLe h.2⟩

/-- Two asymmetric metrics `d, d'` on `X` are quasi-equivalent on `X × X` if and only if
`id : (X, d) → (X, d')` is a quasi-isometry. -/
theorem quasiEquiv_iff_isAsymQuasiIsometry_id {d d' : X → X → ℝ≥0∞}
    (hd : IsAsymMetric d) (hd' : IsAsymMetric d') :
    QuasiEquiv (Function.uncurry d) (Function.uncurry d') ↔ IsAsymQuasiIsometry d d' id := by
  constructor
  · rintro ⟨⟨l1, C1, hl1, h1⟩, ⟨l2, C2, hl2, h2⟩⟩
    exact ⟨⟨l2, C2, hl2, fun x x' ↦ h2 (x, x')⟩, id, 0, ⟨l1, C1, hl1, fun x x' ↦ h1 (x, x')⟩,
      IsCloseMaps.refl hd 0 id, IsCloseMaps.refl hd' 0 id⟩
  · rintro ⟨⟨l2, C2, hl2, h2⟩, g, r, ⟨l1, C1, hl1, h1⟩, hgf, _⟩
    refine ⟨⟨l1, C1 + 2 * r, hl1, fun ⟨x, x'⟩ ↦ ?_⟩, ⟨l2, C2, hl2, fun ⟨x, x'⟩ ↦ h2 x x'⟩⟩
    have hgx : d x (g x) ≤ r := (hgf x).trans' (le_max_right _ _)
    have hgx' : d (g x') x' ≤ r := (hgf x').trans' (le_max_left _ _)
    calc
      d x x' ≤ d x (g x) + d (g x) x' := hd.triangle x (g x) x'
      _ ≤ d x (g x) + (d (g x) (g x') + d (g x') x') := by gcongr; exact hd.triangle (g x) (g x') x'
      _ ≤ (r : ℝ≥0∞) + (((l1 : ℝ≥0∞) * d' x x' + C1) + r) := by gcongr; exact h1 x x'
      _ = (l1 : ℝ≥0∞) * d' x x' + ((C1 + 2 * r : ℝ≥0) : ℝ≥0∞) := by push_cast; ring

end Maps

/-! ### Function space and product asymmetric metrics -/

section FunctionAndProduct

variable {W X Y : Type*}

/-- The additive asymmetric metric `μ(f, f') = inf { r ≥ 0 | f' ≤ f + r }` on `W → ℝ≥0∞`. -/
noncomputable def funcAddMetric (f f' : W → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : ∀ w, f' w ≤ f w + r), (r : ℝ≥0∞)
lemma funcAddMetric_def (f f' : W → ℝ≥0∞) :
    funcAddMetric f f' = ⨅ (r : ℝ≥0) (_ : ∀ w, f' w ≤ f w + r), (r : ℝ≥0∞) := rfl

/-- The multiplicative asymmetric metric `λ(g, g') = inf { s ≥ 1 | g' ≤ s * g }` on `W → ℝ≥0∞`. -/
noncomputable def funcMulMetric (g g' : W → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : 1 ≤ s) (_ : ∀ w, g' w ≤ (s : ℝ≥0∞) * g w), (s : ℝ≥0∞)
lemma funcMulMetric_def (g g' : W → ℝ≥0∞) :
    funcMulMetric g g' =
      ⨅ (s : ℝ≥0) (_ : 1 ≤ s) (_ : ∀ w, g' w ≤ (s : ℝ≥0∞) * g w), (s : ℝ≥0∞) := rfl

@[simp, grind =]
lemma funcAddMetric_le_coe_iff (f f' : W → ℝ≥0∞) (r : ℝ≥0) :
    funcAddMetric f f' ≤ r ↔ ∀ w, f' w ≤ f w + r := by
  refine ⟨fun h w ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_, fun h ↦ iInf₂_le r h⟩
  have hlt : funcAddMetric f f' < ((r + ε : ℝ≥0) : ℝ≥0∞) :=
    lt_of_le_of_lt h (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right r hε))
  rw [funcAddMetric, iInf_lt_iff] at hlt
  rcases hlt with ⟨s, hs⟩
  rw [iInf_lt_iff] at hs
  rcases hs with ⟨hbound, hslt⟩
  calc
    f' w ≤ f w + s := hbound w
    _ ≤ f w + (r + ε : ℝ≥0) := by gcongr
    _ = f w + r + ε := by push_cast; rw [add_assoc]

lemma one_le_funcMulMetric (g g' : W → ℝ≥0∞) : 1 ≤ funcMulMetric g g' :=
  le_iInf fun _ ↦ le_iInf fun hs ↦ le_iInf fun _ ↦ by exact_mod_cast hs

@[simp, grind =]
lemma funcMulMetric_le_coe_iff (g g' : W → ℝ≥0∞) {s : ℝ≥0} (hs : 1 ≤ s) :
    funcMulMetric g g' ≤ s ↔ ∀ w, g' w ≤ (s : ℝ≥0∞) * g w := by
  refine ⟨fun h w ↦ ?_, fun h ↦ le_trans (iInf_le _ s) (le_trans (iInf_le _ hs) (iInf_le _ h))⟩
  by_cases hgw : g w = ⊤
  · simp [hgw, (zero_lt_one.trans_le hs).ne']
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    by_cases hgw0 : g w = 0
    · have hlt : funcMulMetric g g' < ((s + 1 : ℝ≥0) : ℝ≥0∞) :=
        lt_of_le_of_lt h (ENNReal.coe_lt_coe.mpr (lt_add_one s))
      rw [funcMulMetric, iInf_lt_iff] at hlt
      rcases hlt with ⟨t, ht⟩
      rw [iInf_lt_iff] at ht
      rcases ht with ⟨_, ht⟩
      rw [iInf_lt_iff] at ht
      rcases ht with ⟨hbound, _⟩
      have hfw := hbound w
      rw [hgw0, mul_zero, nonpos_iff_eq_zero] at hfw
      simp [hfw]
    · have hgw_pos : 0 < (g w).toNNReal := ENNReal.toNNReal_pos hgw0 hgw
      let δ : ℝ≥0 := ε / (g w).toNNReal
      have hδ : 0 < δ := div_pos hε hgw_pos
      have hlt : funcMulMetric g g' < ((s + δ : ℝ≥0) : ℝ≥0∞) :=
        lt_of_le_of_lt h (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right s hδ))
      rw [funcMulMetric, iInf_lt_iff] at hlt
      rcases hlt with ⟨t, ht⟩
      rw [iInf_lt_iff] at ht
      rcases ht with ⟨_, ht⟩
      rw [iInf_lt_iff] at ht
      rcases ht with ⟨hbound, htlt⟩
      have hprod : (δ : ℝ≥0∞) * g w = ε := by
        rw [← ENNReal.coe_toNNReal hgw, ← ENNReal.coe_mul]
        exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (div_mul_cancel₀ ε hgw_pos.ne')
      calc
        g' w ≤ (t : ℝ≥0∞) * g w := hbound w
        _ ≤ ((s + δ : ℝ≥0) : ℝ≥0∞) * g w := by gcongr
        _ = (s : ℝ≥0∞) * g w + (δ : ℝ≥0∞) * g w := by push_cast; rw [add_mul]
        _ = (s : ℝ≥0∞) * g w + ε := by rw [hprod]

/-- `funcAddMetric` is a nondegenerate additive asymmetric metric on `W → ℝ≥0∞`. -/
theorem isNondegenerateAsymMetric_funcAddMetric :
    IsNondegenerateAsymMetric (funcAddMetric (W := W)) where
  self f := le_antisymm ((funcAddMetric_le_coe_iff f f 0).mpr fun w ↦ by simp) zero_le
  triangle f g h := by
    by_cases hfg : funcAddMetric f g = ⊤
    · simp [hfg]
    by_cases hgh : funcAddMetric g h = ⊤
    · simp [hgh]
    have hfg' := (funcAddMetric_le_coe_iff f g _).mp (ENNReal.coe_toNNReal hfg).ge
    have hgh' := (funcAddMetric_le_coe_iff g h _).mp (ENNReal.coe_toNNReal hgh).ge
    have hsum : funcAddMetric f h ≤
        (((funcAddMetric f g).toNNReal + (funcAddMetric g h).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [funcAddMetric_le_coe_iff]
      intro w
      calc
        h w ≤ g w + (funcAddMetric g h).toNNReal := hgh' w
        _ ≤ (f w + (funcAddMetric f g).toNNReal) + (funcAddMetric g h).toNNReal := by
          gcongr; exact hfg' w
        _ = f w + ((funcAddMetric f g).toNNReal + (funcAddMetric g h).toNNReal : ℝ≥0) := by
          push_cast; rw [add_assoc]
    simpa [ENNReal.coe_toNNReal hfg, ENNReal.coe_toNNReal hgh] using hsum
  eq_of_zero {f f'} h1 h2 := by
    funext w
    have hle1 := (funcAddMetric_le_coe_iff f f' 0).mp h1.le w
    have hle2 := (funcAddMetric_le_coe_iff f' f 0).mp h2.le w
    simp only [ENNReal.coe_zero, add_zero] at hle1 hle2
    exact le_antisymm hle2 hle1

/-- `funcMulMetric` is a nondegenerate multiplicative asymmetric metric on `W → ℝ≥0∞`. -/
theorem isNondegenerateMulAsymMetric_funcMulMetric :
    IsNondegenerateMulAsymMetric (funcMulMetric (W := W)) where
  one_le := one_le_funcMulMetric
  self g := le_antisymm
    ((funcMulMetric_le_coe_iff g g (s := 1) le_rfl).mpr fun w ↦ by simp) (one_le_funcMulMetric g g)
  triangle f g h := by
    by_cases hfg : funcMulMetric f g = ⊤
    · rw [hfg, ENNReal.top_mul (zero_lt_one.trans_le (one_le_funcMulMetric g h)).ne']; exact le_top
    by_cases hgh : funcMulMetric g h = ⊤
    · rw [hgh, ENNReal.mul_top (zero_lt_one.trans_le (one_le_funcMulMetric f g)).ne']; exact le_top
    have h1fg : 1 ≤ (funcMulMetric f g).toNNReal := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal hfg]
      exact one_le_funcMulMetric f g
    have h1gh : 1 ≤ (funcMulMetric g h).toNNReal := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal hgh]
      exact one_le_funcMulMetric g h
    have hfg' := (funcMulMetric_le_coe_iff f g h1fg).mp (ENNReal.coe_toNNReal hfg).ge
    have hgh' := (funcMulMetric_le_coe_iff g h h1gh).mp (ENNReal.coe_toNNReal hgh).ge
    have hmul : funcMulMetric f h ≤
        (((funcMulMetric f g).toNNReal * (funcMulMetric g h).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [funcMulMetric_le_coe_iff _ _ (one_mul (1 : ℝ≥0) ▸ mul_le_mul' h1fg h1gh)]
      intro w
      calc
        h w ≤ ((funcMulMetric g h).toNNReal : ℝ≥0∞) * g w := hgh' w
        _ ≤ ((funcMulMetric g h).toNNReal : ℝ≥0∞) *
            (((funcMulMetric f g).toNNReal : ℝ≥0∞) * f w) := by gcongr; exact hfg' w
        _ = (((funcMulMetric f g).toNNReal * (funcMulMetric g h).toNNReal : ℝ≥0) : ℝ≥0∞) * f w := by
          push_cast; ring
    simpa [ENNReal.coe_toNNReal hfg, ENNReal.coe_toNNReal hgh] using hmul
  eq_of_one {g g'} h1 h2 := by
    funext w
    have hle1 := (funcMulMetric_le_coe_iff g g' (s := 1) le_rfl).mp h1.le w
    have hle2 := (funcMulMetric_le_coe_iff g' g (s := 1) le_rfl).mp h2.le w
    simp only [ENNReal.coe_one, one_mul] at hle1 hle2
    exact le_antisymm hle2 hle1

/-- The four-way equivalence relating `funcAddMetric` and `funcMulMetric` via `asymExp`. -/
theorem funcAddMetric_le_coe_tfae (f f' : W → ℝ≥0∞) (r : ℝ≥0) :
    List.TFAE [
      funcAddMetric f f' ≤ r,
      ∀ w, f' w ≤ f w + r,
      ∀ w, asymExp (f' w) ≤ asymExp (r : ℝ≥0∞) * asymExp (f w),
      funcMulMetric (fun w ↦ asymExp (f w)) (fun w ↦ asymExp (f' w)) ≤ asymExp (r : ℝ≥0∞)] := by
  tfae_have 1 ↔ 2 := funcAddMetric_le_coe_iff f f' r
  tfae_have 2 ↔ 3 := by
    refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
    · rw [← asymExp_add, add_comm]; exact asymExp_mono (h w)
    · have hw := h w; rw [← asymExp_add, add_comm, asymExp_le_asymExp_iff] at hw; exact hw
  tfae_have 3 ↔ 4 := by
    rw [← asymExp_coe_toNNReal r]
    exact (funcMulMetric_le_coe_iff (fun w ↦ asymExp (f w)) (fun w ↦ asymExp (f' w))
      (one_le_exp_toNNReal r)).symm
  tfae_finish

/-- `funcAddMetric` is the logarithm of `funcMulMetric` composed with `asymExp`. -/
theorem funcAddMetric_eq_asymLog_funcMulMetric (f f' : W → ℝ≥0∞) :
    funcAddMetric f f' =
      asymLog (funcMulMetric (fun w ↦ asymExp (f w)) (fun w ↦ asymExp (f' w))) := by
  refine le_antisymm ?_ ?_
  · refine ennreal_le_of_forall_nnreal_le fun r hr ↦ ?_
    rw [asymLog_le_iff (one_le_funcMulMetric _ _)] at hr
    exact ((funcAddMetric_le_coe_tfae f f' r).out 1 4).mpr hr
  · refine ennreal_le_of_forall_nnreal_le fun r hr ↦ ?_
    rw [asymLog_le_iff (one_le_funcMulMetric _ _)]
    exact ((funcAddMetric_le_coe_tfae f f' r).out 1 4).mp hr

/-- The product additive asymmetric metric `max (d x x') (ρ y y')` on `X × Y`. -/
def prodAsymMetric (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (p q : X × Y) : ℝ≥0∞ :=
  max (d p.1 q.1) (ρ p.2 q.2)
lemma prodAsymMetric_def (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (p q : X × Y) :
    prodAsymMetric d ρ p q = max (d p.1 q.1) (ρ p.2 q.2) := rfl
@[simp, grind =] lemma prodAsymMetric_apply (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (p q : X × Y) :
    prodAsymMetric d ρ p q = max (d p.1 q.1) (ρ p.2 q.2) := rfl

lemma IsAsymMetric.prod {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞}
    (hd : IsAsymMetric d) (hρ : IsAsymMetric ρ) : IsAsymMetric (prodAsymMetric d ρ) :=
  ⟨fun p ↦ by simp [hd.self, hρ.self], fun p q r ↦ max_le
    ((hd.triangle p.1 q.1 r.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((hρ.triangle p.2 q.2 r.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))⟩

lemma IsNondegenerateAsymMetric.prod {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞}
    (hd : IsNondegenerateAsymMetric d) (hρ : IsNondegenerateAsymMetric ρ) :
    IsNondegenerateAsymMetric (prodAsymMetric d ρ) := by
  refine ⟨hd.toIsAsymMetric.prod hρ.toIsAsymMetric, fun {p q} h1 h2 ↦ ?_⟩
  have h1' : prodAsymMetric d ρ p q ≤ 0 := h1.le
  have h2' : prodAsymMetric d ρ q p ≤ 0 := h2.le
  rw [prodAsymMetric_apply, max_le_iff, nonpos_iff_eq_zero, nonpos_iff_eq_zero] at h1' h2'
  exact Prod.ext (hd.eq_of_zero h1'.1 h2'.1) (hρ.eq_of_zero h1'.2 h2'.2)

/-- The product multiplicative asymmetric metric `max (d x x') (ρ y y')` on `X × Y`. -/
def prodMulAsymMetric (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (p q : X × Y) : ℝ≥0∞ :=
  max (d p.1 q.1) (ρ p.2 q.2)
lemma prodMulAsymMetric_def (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞) (p q : X × Y) :
    prodMulAsymMetric d ρ p q = max (d p.1 q.1) (ρ p.2 q.2) := rfl
@[simp, grind =] lemma prodMulAsymMetric_apply (d : X → X → ℝ≥0∞) (ρ : Y → Y → ℝ≥0∞)
    (p q : X × Y) : prodMulAsymMetric d ρ p q = max (d p.1 q.1) (ρ p.2 q.2) := rfl

lemma IsMulAsymMetric.prod {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞}
    (hd : IsMulAsymMetric d) (hρ : IsMulAsymMetric ρ) : IsMulAsymMetric (prodMulAsymMetric d ρ) :=
  ⟨fun p q ↦ (hd.one_le p.1 q.1).trans (le_max_left _ _), fun p ↦ by simp [hd.self, hρ.self],
    fun p q r ↦ max_le
      ((hd.triangle p.1 q.1 r.1).trans (mul_le_mul' (le_max_left _ _) (le_max_left _ _)))
      ((hρ.triangle p.2 q.2 r.2).trans (mul_le_mul' (le_max_right _ _) (le_max_right _ _)))⟩

lemma IsNondegenerateMulAsymMetric.prod {d : X → X → ℝ≥0∞} {ρ : Y → Y → ℝ≥0∞}
    (hd : IsNondegenerateMulAsymMetric d) (hρ : IsNondegenerateMulAsymMetric ρ) :
    IsNondegenerateMulAsymMetric (prodMulAsymMetric d ρ) := by
  refine ⟨hd.toIsMulAsymMetric.prod hρ.toIsMulAsymMetric, fun {p q} h1 h2 ↦ ?_⟩
  have h1' : prodMulAsymMetric d ρ p q ≤ 1 := h1.le
  have h2' : prodMulAsymMetric d ρ q p ≤ 1 := h2.le
  rw [prodMulAsymMetric_apply, max_le_iff] at h1' h2'
  exact Prod.ext
    (hd.eq_of_one (le_antisymm h1'.1 (hd.one_le _ _)) (le_antisymm h2'.1 (hd.one_le _ _)))
    (hρ.eq_of_one (le_antisymm h1'.2 (hρ.one_le _ _)) (le_antisymm h2'.2 (hρ.one_le _ _)))

end FunctionAndProduct

/-! ### Hausdorff asymmetric metric on power sets -/

section Hausdorff

variable {X : Type*}

/-- The closed `r`-ball `B_d(x, r) = { y | d x y ≤ r }` around `x` for `r : ℝ≥0`. -/
def asymClosedBall (d : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0) : Set X := {y | d x y ≤ r}
lemma asymClosedBall_def (d : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0) :
    asymClosedBall d x r = {y | d x y ≤ r} := rfl
@[simp, grind =] lemma mem_asymClosedBall_iff {d : X → X → ℝ≥0∞} {x y : X} {r : ℝ≥0} :
    y ∈ asymClosedBall d x r ↔ d x y ≤ r := Iff.rfl

/-- The `r`-neighborhood `B_d(A, r) = ⋃ a ∈ A, B_d(a, r)` of a subset `A ⊆ X` for `r : ℝ≥0`. -/
def asymNbhd (d : X → X → ℝ≥0∞) (A : Set X) (r : ℝ≥0) : Set X := ⋃ a ∈ A, asymClosedBall d a r
lemma asymNbhd_def (d : X → X → ℝ≥0∞) (A : Set X) (r : ℝ≥0) :
    asymNbhd d A r = ⋃ a ∈ A, asymClosedBall d a r := rfl
@[simp, grind =] lemma mem_asymNbhd_iff {d : X → X → ℝ≥0∞} {A : Set X} {y : X} {r : ℝ≥0} :
    y ∈ asymNbhd d A r ↔ ∃ a ∈ A, d a y ≤ r := by simp [asymNbhd]

/-- The finite-distance ball `B_d(x, ∞) = ⋃ r : ℝ≥0, B_d(x, r)`. -/
def asymInfBall (d : X → X → ℝ≥0∞) (x : X) : Set X := ⋃ r : ℝ≥0, asymClosedBall d x r
lemma asymInfBall_def (d : X → X → ℝ≥0∞) (x : X) :
    asymInfBall d x = ⋃ r : ℝ≥0, asymClosedBall d x r := rfl
@[simp, grind =] lemma mem_asymInfBall_iff {d : X → X → ℝ≥0∞} {x y : X} :
    y ∈ asymInfBall d x ↔ d x y ≠ ⊤ := by
  simp only [asymInfBall, Set.mem_iUnion, mem_asymClosedBall_iff]
  exact ⟨fun ⟨_, hr⟩ ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top hr,
    fun h ↦ ⟨(d x y).toNNReal, (ENNReal.coe_toNNReal h).ge⟩⟩

/-- The finite-distance neighborhood `B_d(A, ∞) = ⋃ a ∈ A, B_d(a, ∞)`. -/
def asymInfNbhd (d : X → X → ℝ≥0∞) (A : Set X) : Set X := ⋃ a ∈ A, asymInfBall d a
lemma asymInfNbhd_def (d : X → X → ℝ≥0∞) (A : Set X) :
    asymInfNbhd d A = ⋃ a ∈ A, asymInfBall d a := rfl
@[simp, grind =] lemma mem_asymInfNbhd_iff {d : X → X → ℝ≥0∞} {A : Set X} {y : X} :
    y ∈ asymInfNbhd d A ↔ ∃ a ∈ A, d a y ≠ ⊤ := by simp [asymInfNbhd]

lemma asymInfNbhd_eq_iUnion_asymNbhd (d : X → X → ℝ≥0∞) (A : Set X) :
    asymInfNbhd d A = ⋃ r : ℝ≥0, asymNbhd d A r := by
  ext y
  simp only [mem_asymInfNbhd_iff, Set.mem_iUnion, mem_asymNbhd_iff]
  exact ⟨fun ⟨a, ha, hfin⟩ ↦ ⟨(d a y).toNNReal, a, ha, (ENNReal.coe_toNNReal hfin).ge⟩,
    fun ⟨_, a, ha, hle⟩ ↦ ⟨a, ha, ne_top_of_le_ne_top ENNReal.coe_ne_top hle⟩⟩

lemma self_mem_asymClosedBall {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) (x : X) :
    x ∈ asymClosedBall d x 0 := by simp [hd.self]
lemma subset_asymNbhd_zero {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) (A : Set X) :
    A ⊆ asymNbhd d A 0 := fun a ha ↦ mem_asymNbhd_iff.mpr ⟨a, ha, by simp [hd.self]⟩
lemma asymNbhd_mono_left (d : X → X → ℝ≥0∞) {A A' : Set X} (h : A ⊆ A') (r : ℝ≥0) :
    asymNbhd d A r ⊆ asymNbhd d A' r := fun _ hy ↦
  let ⟨a, ha, hle⟩ := mem_asymNbhd_iff.mp hy
  mem_asymNbhd_iff.mpr ⟨a, h ha, hle⟩
lemma asymNbhd_mono_right (d : X → X → ℝ≥0∞) (A : Set X) {r s : ℝ≥0} (h : r ≤ s) :
    asymNbhd d A r ⊆ asymNbhd d A s := fun _ hy ↦
  let ⟨a, ha, hle⟩ := mem_asymNbhd_iff.mp hy
  mem_asymNbhd_iff.mpr ⟨a, ha, hle.trans (by exact_mod_cast h)⟩
lemma asymInfNbhd_mono (d : X → X → ℝ≥0∞) {A A' : Set X} (h : A ⊆ A') :
    asymInfNbhd d A ⊆ asymInfNbhd d A' := fun _ hy ↦
  let ⟨a, ha, hfin⟩ := mem_asymInfNbhd_iff.mp hy
  mem_asymInfNbhd_iff.mpr ⟨a, h ha, hfin⟩

lemma asymNbhd_asymNbhd_subset {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) (A : Set X)
    (r s : ℝ≥0) : asymNbhd d (asymNbhd d A r) s ⊆ asymNbhd d A (r + s) := by
  intro z hz
  rcases mem_asymNbhd_iff.mp hz with ⟨y, hy, hyz⟩
  rcases mem_asymNbhd_iff.mp hy with ⟨a, ha, hay⟩
  refine mem_asymNbhd_iff.mpr ⟨a, ha, (hd.triangle a y z).trans ?_⟩
  simpa [ENNReal.coe_add] using add_le_add hay hyz

lemma asymInfNbhd_asymInfNbhd_subset {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) (A : Set X) :
    asymInfNbhd d (asymInfNbhd d A) ⊆ asymInfNbhd d A := fun z hz ↦ by
  rcases mem_asymInfNbhd_iff.mp hz with ⟨y, hy, hyz⟩
  rcases mem_asymInfNbhd_iff.mp hy with ⟨a, ha, hay⟩
  exact mem_asymInfNbhd_iff.mpr ⟨a, ha,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hay, hyz⟩) (hd.triangle a y z)⟩

lemma asymNbhd_asymInfNbhd_subset {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) (A : Set X) (r : ℝ≥0) :
    asymNbhd d (asymInfNbhd d A) r ⊆ asymInfNbhd d A := fun z hz ↦ by
  rcases mem_asymNbhd_iff.mp hz with ⟨y, hy, hyz⟩
  rcases mem_asymInfNbhd_iff.mp hy with ⟨a, ha, hay⟩
  exact mem_asymInfNbhd_iff.mpr ⟨a, ha,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hay, ne_top_of_le_ne_top ENNReal.coe_ne_top hyz⟩)
      (hd.triangle a y z)⟩

lemma asymInfNbhd_asymNbhd_subset {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) (A : Set X) (r : ℝ≥0) :
    asymInfNbhd d (asymNbhd d A r) ⊆ asymInfNbhd d A := fun z hz ↦ by
  rcases mem_asymInfNbhd_iff.mp hz with ⟨y, hy, hyz⟩
  rcases mem_asymNbhd_iff.mp hy with ⟨a, ha, hay⟩
  exact mem_asymInfNbhd_iff.mpr ⟨a, ha,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top hay, hyz⟩)
      (hd.triangle a y z)⟩

/-- The asymmetric Hausdorff distance `d_H(A, A') = inf { r ≥ 0 | A' ⊆ B_d(A, r) }` on `Set X`. -/
noncomputable def asymHausdorff (d : X → X → ℝ≥0∞) (A A' : Set X) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : A' ⊆ asymNbhd d A r), (r : ℝ≥0∞)
lemma asymHausdorff_def (d : X → X → ℝ≥0∞) (A A' : Set X) :
    asymHausdorff d A A' = ⨅ (r : ℝ≥0) (_ : A' ⊆ asymNbhd d A r), (r : ℝ≥0∞) := rfl

/-- The Hausdorff `r`-neighborhood `B_H(A, r) = { x | d_H(A, {x}) ≤ r }` for `r : ℝ≥0`. -/
def asymHausdorffNbhd (d : X → X → ℝ≥0∞) (A : Set X) (r : ℝ≥0) : Set X :=
  {x | asymHausdorff d A {x} ≤ r}
lemma asymHausdorffNbhd_def (d : X → X → ℝ≥0∞) (A : Set X) (r : ℝ≥0) :
    asymHausdorffNbhd d A r = {x | asymHausdorff d A {x} ≤ r} := rfl
@[simp, grind =] lemma mem_asymHausdorffNbhd_iff {d : X → X → ℝ≥0∞} {A : Set X} {x : X} {r : ℝ≥0} :
    x ∈ asymHausdorffNbhd d A r ↔ asymHausdorff d A {x} ≤ r := Iff.rfl

/-- The Hausdorff finite-distance neighborhood `B_H(A, ∞) = ⋃ r : ℝ≥0, B_H(A, r)`. -/
def asymHausdorffInfNbhd (d : X → X → ℝ≥0∞) (A : Set X) : Set X :=
  ⋃ r : ℝ≥0, asymHausdorffNbhd d A r
lemma asymHausdorffInfNbhd_def (d : X → X → ℝ≥0∞) (A : Set X) :
    asymHausdorffInfNbhd d A = ⋃ r : ℝ≥0, asymHausdorffNbhd d A r := rfl
@[simp, grind =] lemma mem_asymHausdorffInfNbhd_iff {d : X → X → ℝ≥0∞} {A : Set X} {x : X} :
    x ∈ asymHausdorffInfNbhd d A ↔ asymHausdorff d A {x} ≠ ⊤ := by
  simp only [asymHausdorffInfNbhd, Set.mem_iUnion, mem_asymHausdorffNbhd_iff]
  exact ⟨fun ⟨_, hr⟩ ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top hr,
    fun h ↦ ⟨(asymHausdorff d A {x}).toNNReal, (ENNReal.coe_toNNReal h).ge⟩⟩

/-- A subset `A ⊆ X` is `d`-closed if `B_H(A, 0) = A`. -/
def IsAsymClosed (d : X → X → ℝ≥0∞) (A : Set X) : Prop := asymHausdorffNbhd d A 0 = A
lemma isAsymClosed_def (d : X → X → ℝ≥0∞) (A : Set X) :
    IsAsymClosed d A ↔ asymHausdorffNbhd d A 0 = A := Iff.rfl
@[simp, grind =] lemma isAsymClosed_iff (d : X → X → ℝ≥0∞) (A : Set X) :
    IsAsymClosed d A ↔ asymHausdorffNbhd d A 0 = A := Iff.rfl

lemma asymHausdorff_mono_right (d : X → X → ℝ≥0∞) (A : Set X) {A' A'' : Set X} (h : A' ⊆ A'') :
    asymHausdorff d A A' ≤ asymHausdorff d A A'' :=
  le_iInf fun r ↦ le_iInf fun hr ↦ iInf₂_le r (h.trans hr)

@[simp, grind =]
lemma asymHausdorff_singleton (d : X → X → ℝ≥0∞) (x y : X) :
    asymHausdorff d {x} {y} = d x y := by
  apply le_antisymm
  · by_cases htop : d x y = ⊤
    · simp [htop]
    · refine le_trans (iInf₂_le (d x y).toNNReal ?_) (ENNReal.coe_toNNReal htop).le
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact mem_asymNbhd_iff.mpr ⟨x, Set.mem_singleton x, (ENNReal.coe_toNNReal htop).ge⟩
  · refine le_iInf fun r ↦ le_iInf fun hr ↦ ?_
    rcases mem_asymNbhd_iff.mp (hr (Set.mem_singleton y)) with ⟨a, ha, hle⟩
    rwa [Set.mem_singleton_iff.mp ha] at hle

lemma asymHausdorff_le_coe_of_subset {d : X → X → ℝ≥0∞} {A A' : Set X} {r : ℝ≥0}
    (h : A' ⊆ asymNbhd d A r) : asymHausdorff d A A' ≤ r := iInf₂_le r h

/-- `d_H(A, A') ≤ r` if and only if `A' ⊆ B_d(A, s)` for every `s > r`. -/
theorem asymHausdorff_le_coe_iff_forall_gt (d : X → X → ℝ≥0∞) (A A' : Set X) (r : ℝ≥0) :
    asymHausdorff d A A' ≤ r ↔ ∀ s : ℝ≥0, r < s → A' ⊆ asymNbhd d A s := by
  constructor
  · intro h s hrs
    have hlt : asymHausdorff d A A' < s := lt_of_le_of_lt h (by exact_mod_cast hrs)
    rw [asymHausdorff, iInf_lt_iff] at hlt
    rcases hlt with ⟨t, ht⟩
    rw [iInf_lt_iff] at ht
    rcases ht with ⟨hsub, htlt⟩
    exact hsub.trans (asymNbhd_mono_right d A (ENNReal.coe_lt_coe.mp htlt).le)
  · intro h
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hsub := h (r + ε) (lt_add_of_pos_right r hε)
    simpa [ENNReal.coe_add] using asymHausdorff_le_coe_of_subset hsub

lemma asymNbhd_subset_asymHausdorffNbhd (d : X → X → ℝ≥0∞) (A : Set X) (r : ℝ≥0) :
    asymNbhd d A r ⊆ asymHausdorffNbhd d A r :=
  fun _ hx ↦ asymHausdorff_le_coe_of_subset (Set.singleton_subset_iff.mpr hx)

lemma asymHausdorffNbhd_subset_asymNbhd_of_lt (d : X → X → ℝ≥0∞) (A : Set X) {r s : ℝ≥0}
    (hrs : r < s) : asymHausdorffNbhd d A r ⊆ asymNbhd d A s :=
  fun x hx ↦ ((asymHausdorff_le_coe_iff_forall_gt d A {x} r).mp hx s hrs) (Set.mem_singleton x)

lemma asymHausdorffInfNbhd_eq_asymInfNbhd (d : X → X → ℝ≥0∞) (A : Set X) :
    asymHausdorffInfNbhd d A = asymInfNbhd d A := by
  ext x
  rw [asymInfNbhd_eq_iUnion_asymNbhd, Set.mem_iUnion, mem_asymHausdorffInfNbhd_iff]
  refine ⟨fun hx ↦ ⟨(asymHausdorff d A {x}).toNNReal + 1,
      asymHausdorffNbhd_subset_asymNbhd_of_lt d A (lt_add_one _) (ENNReal.coe_toNNReal hx).ge⟩,
    fun ⟨r, hr⟩ ↦ ?_⟩
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (asymNbhd_subset_asymHausdorffNbhd d A r hr)

/-- `d_H(A, A') ≤ r` if and only if `d_H(A, {a'}) ≤ r` for all `a' ∈ A'`. -/
theorem asymHausdorff_le_coe_iff_forall_singleton (d : X → X → ℝ≥0∞) (A A' : Set X) (r : ℝ≥0) :
    asymHausdorff d A A' ≤ r ↔ ∀ a' ∈ A', asymHausdorff d A {a'} ≤ r := by
  rw [asymHausdorff_le_coe_iff_forall_gt]
  exact ⟨fun h a' ha' ↦ (asymHausdorff_le_coe_iff_forall_gt d A {a'} r).mpr
      fun s hrs ↦ Set.singleton_subset_iff.mpr (h s hrs ha'),
    fun h s hrs _ ha' ↦ asymHausdorffNbhd_subset_asymNbhd_of_lt d A hrs (h _ ha')⟩

/-- `d_H(A, A') ≤ r` if and only if `A' ⊆ B_H(A, r)`. -/
theorem asymHausdorff_le_coe_iff_subset_asymHausdorffNbhd (d : X → X → ℝ≥0∞) (A A' : Set X)
    (r : ℝ≥0) : asymHausdorff d A A' ≤ r ↔ A' ⊆ asymHausdorffNbhd d A r :=
  asymHausdorff_le_coe_iff_forall_singleton d A A' r

lemma asymHausdorff_asymHausdorffNbhd_le (d : X → X → ℝ≥0∞) (A : Set X) (r : ℝ≥0) :
    asymHausdorff d A (asymHausdorffNbhd d A r) ≤ r :=
  (asymHausdorff_le_coe_iff_subset_asymHausdorffNbhd d A _ r).mpr subset_rfl

lemma asymHausdorffNbhd_asymHausdorffNbhd_subset {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d)
    (A : Set X) (r s : ℝ≥0) :
    asymHausdorffNbhd d (asymHausdorffNbhd d A r) s ⊆ asymHausdorffNbhd d A (r + s) := by
  intro x hx
  rw [mem_asymHausdorffNbhd_iff, asymHausdorff_le_coe_iff_forall_gt]
  intro t ht
  let ε : ℝ≥0 := (t - (r + s)) / 2
  have hε_pos : 0 < ε := half_pos (tsub_pos_of_lt ht)
  have hsum_le : (r + ε) + (s + ε) ≤ t := by
    have hcalc : (r + ε) + (s + ε) = (r + s) + (ε + ε) := by ring
    rw [hcalc, add_halves (t - (r + s)), add_tsub_cancel_of_le ht.le]
  have hx1 := asymHausdorffNbhd_subset_asymNbhd_of_lt d _ (lt_add_of_pos_right s hε_pos) hx
  have hsub1 := asymHausdorffNbhd_subset_asymNbhd_of_lt d A (lt_add_of_pos_right r hε_pos)
  exact Set.singleton_subset_iff.mpr <| asymNbhd_mono_right d A hsum_le <|
    asymNbhd_asymNbhd_subset hd A (r + ε) (s + ε) (asymNbhd_mono_left d hsub1 (s + ε) hx1)

/-- Triangle inequality for the asymmetric Hausdorff metric `asymHausdorff`. -/
theorem asymHausdorff_triangle {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) (A A' A'' : Set X) :
    asymHausdorff d A A'' ≤ asymHausdorff d A A' + asymHausdorff d A' A'' := by
  by_cases h1 : asymHausdorff d A A' = ⊤
  · simp [h1]
  by_cases h2 : asymHausdorff d A' A'' = ⊤
  · simp [h2]
  let r : ℝ≥0 := (asymHausdorff d A A').toNNReal
  let s : ℝ≥0 := (asymHausdorff d A' A'').toNNReal
  have hr : A' ⊆ asymHausdorffNbhd d A r :=
    (asymHausdorff_le_coe_iff_subset_asymHausdorffNbhd d A A' r).mp (ENNReal.coe_toNNReal h1).ge
  have hs : A'' ⊆ asymHausdorffNbhd d A' s :=
    (asymHausdorff_le_coe_iff_subset_asymHausdorffNbhd d A' A'' s).mp (ENNReal.coe_toNNReal h2).ge
  have hsub : A'' ⊆ asymHausdorffNbhd d A (r + s) := fun z hz ↦
    asymHausdorffNbhd_asymHausdorffNbhd_subset hd A r s <|
      (asymHausdorff_le_coe_iff_forall_gt d _ {z} s).mpr fun t ht ↦
        ((asymHausdorff_le_coe_iff_forall_gt d A' {z} s).mp (hs hz) t ht).trans
          (asymNbhd_mono_left d hr t)
  simpa [r, s, ENNReal.coe_toNNReal h1, ENNReal.coe_toNNReal h2] using
    (asymHausdorff_le_coe_iff_subset_asymHausdorffNbhd d A A'' (r + s)).mpr hsub

lemma asymHausdorff_eq_zero_iff_subset {d : X → X → ℝ≥0∞} (A A' : Set X) :
    asymHausdorff d A A' = 0 ↔ A' ⊆ asymHausdorffNbhd d A 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.coe_zero, asymHausdorff_le_coe_iff_subset_asymHausdorffNbhd]

lemma asymHausdorff_eq_zero_iff_nbhd_subset {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d)
    (A A' : Set X) :
    asymHausdorff d A A' = 0 ↔ asymHausdorffNbhd d A' 0 ⊆ asymHausdorffNbhd d A 0 := by
  rw [asymHausdorff_eq_zero_iff_subset]
  refine ⟨fun h x hx ↦ ?_, fun h ↦
    (subset_asymNbhd_zero hd A').trans ((asymNbhd_subset_asymHausdorffNbhd d A' 0).trans h)⟩
  have hx' : x ∈ asymHausdorffNbhd d (asymHausdorffNbhd d A 0) 0 :=
    (asymHausdorff_le_coe_iff_forall_gt d _ {x} 0).mpr fun t ht ↦
      ((asymHausdorff_le_coe_iff_forall_gt d A' {x} 0).mp hx t ht).trans (asymNbhd_mono_left d h t)
  simpa using asymHausdorffNbhd_asymHausdorffNbhd_subset hd A 0 0 hx'

lemma asymHausdorff_self {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) (A : Set X) :
    asymHausdorff d A A = 0 :=
  (asymHausdorff_eq_zero_iff_subset A A).mpr
    ((subset_asymNbhd_zero hd A).trans (asymNbhd_subset_asymHausdorffNbhd d A 0))

lemma asymHausdorff_eq_zero_and_iff {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) (A A' : Set X) :
    (asymHausdorff d A A' = 0 ∧ asymHausdorff d A' A = 0) ↔
      asymHausdorffNbhd d A 0 = asymHausdorffNbhd d A' 0 := by
  rw [asymHausdorff_eq_zero_iff_nbhd_subset hd A A',
    asymHausdorff_eq_zero_iff_nbhd_subset hd A' A, Set.Subset.antisymm_iff, and_comm]

/-- `asymHausdorff d` is an asymmetric metric on `Set X`. -/
theorem isAsymMetric_asymHausdorff {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) :
    IsAsymMetric (asymHausdorff d) := ⟨asymHausdorff_self hd, asymHausdorff_triangle hd⟩

/-- The symmetrization of `asymHausdorff d` is an extended pseudometric on `Set X`. -/
theorem isExtPseudoMetric_symmetrize_asymHausdorff {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) :
    IsExtPseudoMetric (symmetrize (asymHausdorff d)) := (isAsymMetric_asymHausdorff hd).symmetrize

/-- Restricted to `d`-closed subsets, `asymHausdorff d` is a nondegenerate asymmetric metric. -/
theorem isNondegenerateAsymMetric_asymHausdorff_closed {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) :
    IsNondegenerateAsymMetric
      (fun A B : {S : Set X // IsAsymClosed d S} ↦ asymHausdorff d A.1 B.1) where
  toIsAsymMetric := (isAsymMetric_asymHausdorff hd).restrict {S : Set X | IsAsymClosed d S}
  eq_of_zero {A B} h1 h2 := by
    have heq := (asymHausdorff_eq_zero_and_iff hd A.1 B.1).mp ⟨h1, h2⟩
    rw [A.2, B.2] at heq
    exact Subtype.ext heq

/-- Restricted to `d`-closed subsets, `symmetrize (asymHausdorff d)` is an extended metric. -/
theorem isExtMetric_symmetrize_asymHausdorff_closed {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d) :
    IsExtMetric
      (symmetrize (fun A B : {S : Set X // IsAsymClosed d S} ↦ asymHausdorff d A.1 B.1)) :=
  (isExtMetric_symmetrize_iff
    ((isAsymMetric_asymHausdorff hd).restrict {S : Set X | IsAsymClosed d S})).mpr
    (isNondegenerateAsymMetric_asymHausdorff_closed hd)

/-! #### Comparison of Hausdorff metrics under quasi-inequality -/

/-- If `d' ≤ lam * d + C` with `lam ≥ 1`, then `B_H^d(A, r) ⊆ B_H^{d'}(A, lam * r + C)`. -/
theorem asymHausdorffNbhd_subset_of_le_linear {d d' : X → X → ℝ≥0∞}
    {lam C : ℝ≥0} (hlam : 1 ≤ lam) (hle : ∀ x y, d' x y ≤ (lam : ℝ≥0∞) * d x y + C)
    (A : Set X) (r : ℝ≥0) :
    asymHausdorffNbhd d A r ⊆ asymHausdorffNbhd d' A (lam * r + C) := by
  intro x hx
  rw [mem_asymHausdorffNbhd_iff, asymHausdorff_le_coe_iff_forall_gt]
  intro s hs
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  let t : ℝ≥0 := (s - C) / lam
  have hrt : r < t := by rw [lt_div_iff₀ hlam_pos, mul_comm]; exact lt_tsub_iff_right.mpr hs
  rcases mem_asymNbhd_iff.mp (asymHausdorffNbhd_subset_asymNbhd_of_lt d A hrt hx) with ⟨a, ha, hdat⟩
  refine Set.singleton_subset_iff.mpr (mem_asymNbhd_iff.mpr ⟨a, ha, ?_⟩)
  have hC_le_s : C ≤ s := (le_add_self.trans_lt (by simpa [add_comm] using hs)).le
  have hmul : lam * t + C = s := by
    simp only [t, mul_div_cancel₀ _ hlam_pos.ne', tsub_add_cancel_of_le hC_le_s]
  calc
    d' a x ≤ (lam : ℝ≥0∞) * d a x + C := hle a x
    _ ≤ (lam : ℝ≥0∞) * t + C := by gcongr
    _ = ((lam * t + C : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    _ = s := by rw [hmul]

/-- If `d' ≤ lam * d + C` with `lam ≥ 1`, then `B_H^d(A, ∞) ⊆ B_H^{d'}(A, ∞)`. -/
theorem asymHausdorffInfNbhd_subset_of_le_linear {d d' : X → X → ℝ≥0∞}
    {lam C : ℝ≥0} (hlam : 1 ≤ lam) (hle : ∀ x y, d' x y ≤ (lam : ℝ≥0∞) * d x y + C)
    (A : Set X) : asymHausdorffInfNbhd d A ⊆ asymHausdorffInfNbhd d' A := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨r, hr⟩
  exact Set.mem_iUnion.mpr ⟨lam * r + C, asymHausdorffNbhd_subset_of_le_linear hlam hle A r hr⟩

/-- If `d' ≤ lam * d + C` with `lam ≥ 1`, then `d'_H ≤ lam * d_H + C`. -/
theorem asymHausdorff_le_linear {d d' : X → X → ℝ≥0∞}
    {lam C : ℝ≥0} (hlam : 1 ≤ lam) (hle : ∀ x y, d' x y ≤ (lam : ℝ≥0∞) * d x y + C)
    (A A' : Set X) : asymHausdorff d' A A' ≤ (lam : ℝ≥0∞) * asymHausdorff d A A' + C := by
  by_cases htop : asymHausdorff d A A' = ⊤
  · have hlam0 : (lam : ℝ≥0∞) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hlam).ne'
    simp [htop, ENNReal.mul_top hlam0]
  · let r : ℝ≥0 := (asymHausdorff d A A').toNNReal
    have hsub : A' ⊆ asymHausdorffNbhd d A r :=
      (asymHausdorff_le_coe_iff_subset_asymHausdorffNbhd d A A' r).mp
        (ENNReal.coe_toNNReal htop).ge
    have hle' := (asymHausdorff_le_coe_iff_subset_asymHausdorffNbhd d' A A' (lam * r + C)).mpr
      (hsub.trans (asymHausdorffNbhd_subset_of_le_linear hlam hle A r))
    simpa [r, ENNReal.coe_toNNReal htop] using hle'

/-- `d ≤_q d'` implies `d_H ≤_q d'_H`. -/
theorem quasiLe_asymHausdorff {d d' : X → X → ℝ≥0∞}
    (h : QuasiLe (Function.uncurry d) (Function.uncurry d')) :
    QuasiLe (Function.uncurry (asymHausdorff d)) (Function.uncurry (asymHausdorff d')) := by
  rcases h with ⟨lam, C, hlam, hle⟩
  exact ⟨lam, C, hlam, fun ⟨A, A'⟩ ↦ asymHausdorff_le_linear hlam (fun x y ↦ hle (x, y)) A A'⟩

/-- `d ∼_q d'` implies `d_H ∼_q d'_H`. -/
theorem quasiEquiv_asymHausdorff {d d' : X → X → ℝ≥0∞}
    (h : QuasiEquiv (Function.uncurry d) (Function.uncurry d')) :
    QuasiEquiv (Function.uncurry (asymHausdorff d)) (Function.uncurry (asymHausdorff d')) :=
  ⟨quasiLe_asymHausdorff h.1, quasiLe_asymHausdorff h.2⟩

/-- `d ∼_q d'` implies `symmetrize d_H ∼_q symmetrize d'_H`. -/
theorem quasiEquiv_symmetrize_asymHausdorff {d d' : X → X → ℝ≥0∞}
    (h : QuasiEquiv (Function.uncurry d) (Function.uncurry d')) :
    QuasiEquiv (Function.uncurry (symmetrize (asymHausdorff d)))
      (Function.uncurry (symmetrize (asymHausdorff d'))) :=
  quasiEquiv_symmetrize_of_quasiEquiv (quasiEquiv_asymHausdorff h)

/-! #### Discrete-valued asymmetric metrics -/

section Discrete

/-- A closed discrete subset `J ⊆ ℝ≥0` has finite intersection with `[0, r]` for every `r : ℝ≥0`. -/
theorem finite_sep_le_of_isClosed_discrete {J : Set ℝ≥0} (hclosed : IsClosed J)
    (hdisc : DiscreteTopology J) (r : ℝ≥0) : {k ∈ J | k ≤ r}.Finite := by
  have hfin : (J ∩ Set.Icc 0 r).Finite :=
    (isCompact_Icc.inter_left hclosed).finite
      ((isDiscrete_iff_discreteTopology.mpr hdisc).mono Set.inter_subset_left)
  convert hfin using 1
  ext k; simp [Set.mem_Icc]

/-- The natural numbers embedded in `ℝ≥0` have finite intersection with `[0, r]` for every
`r : ℝ≥0`. -/
theorem finite_sep_le_nat_range (r : ℝ≥0) :
    {k ∈ Set.range ((↑) : ℕ → ℝ≥0) | k ≤ r}.Finite := by
  have hsub : {k ∈ Set.range ((↑) : ℕ → ℝ≥0) | k ≤ r} ⊆
      ((↑) : ℕ → ℝ≥0) '' (Finset.range (Nat.floor (r : ℝ) + 1) : Set ℕ) := by
    rintro k ⟨⟨n, rfl⟩, hnr⟩
    exact ⟨n, by simpa [Nat.lt_succ_iff] using Nat.le_floor (by exact_mod_cast hnr), rfl⟩
  exact ((Finset.finite_toSet _).image _).subset hsub

/-- If a nonempty asymmetric metric space takes values in `J ∪ {∞}`, then `0 ∈ J`. -/
lemma zero_mem_of_asymMetric_values [Nonempty X] {d : X → X → ℝ≥0∞} (hd : IsAsymMetric d)
    {J : Set ℝ≥0} (hval : ∀ x y, d x y = ⊤ ∨ ∃ k ∈ J, d x y = k) : (0 : ℝ≥0) ∈ J := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rcases hval x x with htop | ⟨k, hk, hkx⟩
  · exact (ENNReal.zero_ne_top (hd.self x ▸ htop)).elim
  · rw [hd.self, eq_comm, ENNReal.coe_eq_zero] at hkx
    rwa [← hkx]

/-- The greatest element `⌊r⌋_J` of `{k ∈ J | k ≤ r}` when `0 ∈ J` and `{k ∈ J | k ≤ r}` is
finite (defaulting to `0` otherwise). -/
noncomputable def floorIn (J : Set ℝ≥0) (r : ℝ≥0) : ℝ≥0 := sSup {k ∈ J | k ≤ r}
lemma floorIn_def (J : Set ℝ≥0) (r : ℝ≥0) : floorIn J r = sSup {k ∈ J | k ≤ r} := rfl

lemma floorIn_mem {J : Set ℝ≥0} (h0 : (0 : ℝ≥0) ∈ J)
    (hfin : ∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite) (r : ℝ≥0) : floorIn J r ∈ J :=
  (Set.Nonempty.csSup_mem (s := {k ∈ J | k ≤ r}) ⟨0, h0, zero_le⟩ (hfin r)).1

lemma floorIn_le {J : Set ℝ≥0} (h0 : (0 : ℝ≥0) ∈ J)
    (hfin : ∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite) (r : ℝ≥0) : floorIn J r ≤ r :=
  (Set.Nonempty.csSup_mem (s := {k ∈ J | k ≤ r}) ⟨0, h0, zero_le⟩ (hfin r)).2

lemma le_floorIn {J : Set ℝ≥0} (hfin : ∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite)
    {r k : ℝ≥0} (hk : k ∈ J) (hkr : k ≤ r) : k ≤ floorIn J r :=
  le_csSup (hfin r).bddAbove ⟨hk, hkr⟩

lemma floorIn_eq_max {J : Set ℝ≥0} (h0 : (0 : ℝ≥0) ∈ J)
    (hfin : ∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite) (r : ℝ≥0) :
    IsGreatest {k ∈ J | k ≤ r} (floorIn J r) :=
  ⟨⟨floorIn_mem h0 hfin r, floorIn_le h0 hfin r⟩, fun _ ⟨hk, hkr⟩ ↦ le_floorIn hfin hk hkr⟩

@[simp, grind =]
lemma floorIn_nat_range (r : ℝ≥0) :
    floorIn (Set.range ((↑) : ℕ → ℝ≥0)) r = (Nat.floor (r : ℝ) : ℝ≥0) := by
  have h0 : (0 : ℝ≥0) ∈ Set.range ((↑) : ℕ → ℝ≥0) := ⟨0, Nat.cast_zero⟩
  refine le_antisymm ?_ ?_
  · rcases floorIn_mem h0 finite_sep_le_nat_range r with ⟨n, hn⟩
    have hle := floorIn_le h0 finite_sep_le_nat_range r
    rw [← hn] at hle ⊢
    exact_mod_cast Nat.le_floor (by exact_mod_cast hle)
  · refine le_floorIn finite_sep_le_nat_range ⟨Nat.floor (r : ℝ), rfl⟩ ?_
    exact_mod_cast Nat.floor_le r.coe_nonneg

/-- For a `J`-valued asymmetric metric, `B_d(A, r) = B_d(A, ⌊r⌋_J)`. -/
theorem asymNbhd_eq_floorIn {d : X → X → ℝ≥0∞} {J : Set ℝ≥0} (h0 : (0 : ℝ≥0) ∈ J)
    (hfin : ∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite)
    (hval : ∀ x y, d x y = ⊤ ∨ ∃ k ∈ J, d x y = k) (A : Set X) (r : ℝ≥0) :
    asymNbhd d A r = asymNbhd d A (floorIn J r) := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (asymNbhd_mono_right d A (floorIn_le h0 hfin r))
  rcases mem_asymNbhd_iff.mp hy with ⟨a, ha, hle⟩
  rcases hval a y with htop | ⟨k, hk, hdk⟩
  · rw [htop] at hle; exact (ENNReal.not_top_le_coe hle).elim
  · rw [hdk] at hle
    exact mem_asymNbhd_iff.mpr ⟨a, ha, hdk ▸ ENNReal.coe_le_coe.mpr
      (le_floorIn hfin hk (ENNReal.coe_le_coe.mp hle))⟩

/-- For a `J`-valued asymmetric metric, `d_H(A, A') ≤ r ↔ A' ⊆ B_d(A, r)`. -/
theorem asymHausdorff_le_coe_iff_subset_asymNbhd_discrete {d : X → X → ℝ≥0∞} {J : Set ℝ≥0}
    (hfin : ∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite)
    (hval : ∀ x y, d x y = ⊤ ∨ ∃ k ∈ J, d x y = k) (A A' : Set X) (r : ℝ≥0) :
    asymHausdorff d A A' ≤ r ↔ A' ⊆ asymNbhd d A r := by
  refine ⟨fun h ↦ ?_, asymHausdorff_le_coe_of_subset⟩
  have hlt : ∃ s : ℝ≥0, r < s ∧ ∀ k ∈ J, k ≤ s → k ≤ r := by
    let S : Set ℝ≥0 := {k ∈ J | r < k ∧ k ≤ r + 1}
    have hSfin : S.Finite := (hfin (r + 1)).subset fun _ hk ↦ ⟨hk.1, hk.2.2⟩
    by_cases hSne : S.Nonempty
    · obtain ⟨m, hm, hm_min⟩ := Set.exists_min_image S id hSfin hSne
      have hrm : (r : ℝ) < (m : ℝ) := hm.2.1
      have hmr1 : (m : ℝ) ≤ (r : ℝ) + 1 := hm.2.2
      have hmid_gt : r < (r + m) / 2 := by
        rw [← NNReal.coe_lt_coe]; push_cast; linarith
      have hmid_lt : (r + m) / 2 < m := by
        rw [← NNReal.coe_lt_coe]; push_cast; linarith
      refine ⟨(r + m) / 2, hmid_gt, fun k hk hks ↦ ?_⟩
      by_contra hkr; push Not at hkr
      have hkm : m ≤ k := hm_min k ⟨hk, hkr, hks.trans (hmid_lt.le.trans hm.2.2)⟩
      exact not_lt_of_ge (hkm.trans hks) hmid_lt
    · refine ⟨r + 1, lt_add_one r, fun k hk hks ↦ ?_⟩
      by_contra hkr; push Not at hkr
      exact hSne ⟨k, hk, hkr, hks⟩
  rcases hlt with ⟨s, hrs, hgap⟩
  intro y hy
  rcases mem_asymNbhd_iff.mp ((asymHausdorff_le_coe_iff_forall_gt d A A' r).mp h s hrs hy) with
    ⟨a, ha, hle⟩
  rcases hval a y with htop | ⟨k, hk, hdk⟩
  · rw [htop] at hle; exact (ENNReal.not_top_le_coe hle).elim
  · rw [hdk] at hle
    exact mem_asymNbhd_iff.mpr ⟨a, ha, hdk ▸ ENNReal.coe_le_coe.mpr
      (hgap k hk (ENNReal.coe_le_coe.mp hle))⟩

theorem asymHausdorff_le_coe_iff_le_floorIn {d : X → X → ℝ≥0∞} {J : Set ℝ≥0}
    (h0 : (0 : ℝ≥0) ∈ J) (hfin : ∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite)
    (hval : ∀ x y, d x y = ⊤ ∨ ∃ k ∈ J, d x y = k) (A A' : Set X) (r : ℝ≥0) :
    asymHausdorff d A A' ≤ r ↔ asymHausdorff d A A' ≤ floorIn J r := by
  rw [asymHausdorff_le_coe_iff_subset_asymNbhd_discrete hfin hval A A' r,
    asymHausdorff_le_coe_iff_subset_asymNbhd_discrete hfin hval A A' (floorIn J r),
    asymNbhd_eq_floorIn h0 hfin hval A r]

/-- If `d` takes values in `J ∪ {∞}`, then `asymHausdorff d` also takes values in `J ∪ {∞}`,
attaining the minimum over `{k ∈ J | A' ⊆ B_d(A, k)}` whenever finite. -/
theorem asymHausdorff_values_discrete {d : X → X → ℝ≥0∞} {J : Set ℝ≥0}
    (h0 : (0 : ℝ≥0) ∈ J) (hfin : ∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite)
    (hval : ∀ x y, d x y = ⊤ ∨ ∃ k ∈ J, d x y = k) (A A' : Set X) :
    asymHausdorff d A A' = ⊤ ∨
      ∃ k ∈ J, IsLeast {m ∈ J | A' ⊆ asymNbhd d A m} k ∧ asymHausdorff d A A' = k := by
  by_cases htop : asymHausdorff d A A' = ⊤
  · exact Or.inl htop
  · right
    let r : ℝ≥0 := (asymHausdorff d A A').toNNReal
    let k : ℝ≥0 := floorIn J r
    have hle_k : asymHausdorff d A A' ≤ k :=
      (asymHausdorff_le_coe_iff_le_floorIn h0 hfin hval A A' r).mp (ENNReal.coe_toNNReal htop).ge
    have heq : asymHausdorff d A A' = k := le_antisymm hle_k <| by
      rw [← ENNReal.coe_toNNReal htop, ENNReal.coe_le_coe]; exact floorIn_le h0 hfin r
    refine ⟨k, floorIn_mem h0 hfin r, ⟨⟨floorIn_mem h0 hfin r, ?_⟩, fun m ⟨_, hm⟩ ↦ ?_⟩, heq⟩
    · exact (asymHausdorff_le_coe_iff_subset_asymNbhd_discrete hfin hval A A' k).mp hle_k
    · have hle_m := asymHausdorff_le_coe_of_subset hm
      rw [heq, ENNReal.coe_le_coe] at hle_m
      exact hle_m

/-- For a `J`-valued asymmetric metric, `B_H(A, r) = B_d(A, r)`. -/
theorem asymHausdorffNbhd_eq_asymNbhd_discrete {d : X → X → ℝ≥0∞} {J : Set ℝ≥0}
    (hfin : ∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite)
    (hval : ∀ x y, d x y = ⊤ ∨ ∃ k ∈ J, d x y = k) (A : Set X) (r : ℝ≥0) :
    asymHausdorffNbhd d A r = asymNbhd d A r := by
  ext x
  rw [mem_asymHausdorffNbhd_iff,
    asymHausdorff_le_coe_iff_subset_asymNbhd_discrete hfin hval A {x} r, Set.singleton_subset_iff]

/-- For a `J`-valued asymmetric metric, `B_H(A, r) = B_H(A, ⌊r⌋_J)`. -/
theorem asymHausdorffNbhd_eq_floorIn {d : X → X → ℝ≥0∞} {J : Set ℝ≥0}
    (h0 : (0 : ℝ≥0) ∈ J) (hfin : ∀ r : ℝ≥0, {k ∈ J | k ≤ r}.Finite)
    (hval : ∀ x y, d x y = ⊤ ∨ ∃ k ∈ J, d x y = k) (A : Set X) (r : ℝ≥0) :
    asymHausdorffNbhd d A r = asymHausdorffNbhd d A (floorIn J r) := by
  rw [asymHausdorffNbhd_eq_asymNbhd_discrete hfin hval A r,
    asymHausdorffNbhd_eq_asymNbhd_discrete hfin hval A (floorIn J r),
    asymNbhd_eq_floorIn h0 hfin hval A r]

/-- Specialization to `ℕ`-valued asymmetric metrics: `B_H(A, r) = B_d(A, ⌊r⌋)`. -/
theorem asymHausdorffNbhd_eq_asymNbhd_nat {d : X → X → ℝ≥0∞}
    (hval : ∀ x y, d x y = ⊤ ∨ ∃ n : ℕ, d x y = n) (A : Set X) (r : ℝ≥0) :
    asymHausdorffNbhd d A r = asymNbhd d A (Nat.floor (r : ℝ) : ℝ≥0) := by
  have hval' : ∀ x y, d x y = ⊤ ∨ ∃ k ∈ Set.range ((↑) : ℕ → ℝ≥0), d x y = k := fun x y ↦
    (hval x y).imp_right fun ⟨n, hn⟩ ↦ ⟨(n : ℝ≥0), ⟨n, rfl⟩, by simpa using hn⟩
  have h0 : (0 : ℝ≥0) ∈ Set.range ((↑) : ℕ → ℝ≥0) := ⟨0, Nat.cast_zero⟩
  rw [asymHausdorffNbhd_eq_asymNbhd_discrete finite_sep_le_nat_range hval' A r,
    asymNbhd_eq_floorIn h0 finite_sep_le_nat_range hval' A r, floorIn_nat_range]

/-- Specialization to `ℕ`-valued asymmetric metrics: `asymHausdorff d` takes values in `ℕ ∪ {∞}`. -/
theorem asymHausdorff_values_nat {d : X → X → ℝ≥0∞}
    (hval : ∀ x y, d x y = ⊤ ∨ ∃ n : ℕ, d x y = n) (A A' : Set X) :
    asymHausdorff d A A' = ⊤ ∨
      ∃ n : ℕ, IsLeast {m : ℕ | A' ⊆ asymNbhd d A (m : ℝ≥0)} n ∧ asymHausdorff d A A' = n := by
  have hval' : ∀ x y, d x y = ⊤ ∨ ∃ k ∈ Set.range ((↑) : ℕ → ℝ≥0), d x y = k := fun x y ↦
    (hval x y).imp_right fun ⟨n, hn⟩ ↦ ⟨(n : ℝ≥0), ⟨n, rfl⟩, by simpa using hn⟩
  have h0 : (0 : ℝ≥0) ∈ Set.range ((↑) : ℕ → ℝ≥0) := ⟨0, Nat.cast_zero⟩
  rcases asymHausdorff_values_discrete h0 finite_sep_le_nat_range hval' A A' with
    htop | ⟨k, ⟨n, rfl⟩, ⟨⟨_, hn⟩, hmin⟩, heq⟩
  · exact Or.inl htop
  · exact Or.inr ⟨n, ⟨hn, fun m hm ↦ by exact_mod_cast hmin ⟨⟨m, rfl⟩, hm⟩⟩, by simpa using heq⟩

end Discrete

end Hausdorff

end Metric

end Papers.arxiv_2504_04184
