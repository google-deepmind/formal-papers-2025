module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, "Solving a Research Problem
   in Mathematical Statistics with AI Assistance", arXiv:2511.18828v3,
   https://arxiv.org/abs/2511.18828v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Definitions for Density Estimation under Wasserstein Contamination
Canonical carriers and problem definitions for pointwise nonparametric density estimation on `ℝ^p`
under `ℓ_q^r` Wasserstein contaminations (`arXiv:2511.18828`, Section 2): `LpVec`, `holderOrder`,
`IsHolderSmooth`, `IsProbDensity`, `densityMeasure`, `lpDensityMeasure`,
`IsWassersteinContaminated`, `IsHolderWassersteinContaminated`, `pointwiseSquaredRisk`,
`epointwiseSquaredRisk`, `eminimaxRisk`, `holderEminimaxRisk`, `minimaxRisk`,
`holderMinimaxRisk`, `optimalBandwidth`, and `minimaxRate`. -/

public section

namespace Papers.arxiv_2511_18828

open MeasureTheory Set Filter
open scoped ENNReal NNReal

/-- `ℝ^p` equipped with the `ℓ_q` norm (`q ∈ [1, ∞]`), realized as `PiLp q (fun _ : Fin p ↦ ℝ)`. -/
abbrev LpVec (q : ℝ≥0∞) (p : ℕ) : Type := PiLp q (fun _ : Fin p ↦ ℝ)
/-- Transfer map from `EuclideanSpace ℝ (Fin p)` to `LpVec q p` preserving coordinates. -/
@[expose] noncomputable def toLpVec (q : ℝ≥0∞) {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    LpVec q p := WithLp.toLp q (WithLp.ofLp x)
/-- Transfer map from `LpVec q p` to `EuclideanSpace ℝ (Fin p)` preserving coordinates. -/
@[expose] noncomputable def ofLpVec {q : ℝ≥0∞} {p : ℕ} (x : LpVec q p) :
    EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (WithLp.ofLp x)
@[simp] lemma toLpVec_ofLpVec (q : ℝ≥0∞) {p : ℕ} (x : LpVec q p) : toLpVec q (ofLpVec x) = x := rfl
@[simp] lemma ofLpVec_toLpVec (q : ℝ≥0∞) {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    ofLpVec (toLpVec q x) = x := rfl
lemma measurable_toLpVec (q : ℝ≥0∞) (p : ℕ) : Measurable (toLpVec q (p := p)) := by
  unfold toLpVec; fun_prop
lemma measurable_ofLpVec (q : ℝ≥0∞) (p : ℕ) : Measurable (ofLpVec (q := q) (p := p)) := by
  unfold ofLpVec; fun_prop

/-- For smoothness `s > 0`, the largest non-negative integer strictly smaller than `s`. -/
@[expose] noncomputable def holderOrder (s : ℝ) : ℕ := Nat.ceil s - 1
lemma holderOrder_def (s : ℝ) : holderOrder s = Nat.ceil s - 1 := rfl
lemma holderOrder_lt {s : ℝ} (hs : 0 < s) : (holderOrder s : ℝ) < s := by
  have h : 1 ≤ Nat.ceil s := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs).ne'
  rw [holderOrder_def, Nat.cast_sub h, Nat.cast_one]; linarith [Nat.ceil_lt_add_one hs.le]
lemma le_holderOrder_add_one {s : ℝ} (hs : 0 < s) : s ≤ (holderOrder s : ℝ) + 1 := by
  have h : 1 ≤ Nat.ceil s := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs).ne'
  rw [holderOrder_def, Nat.cast_sub h, Nat.cast_one]; linarith [Nat.le_ceil s]

/-- `s`-Hölder smoothness with constant `L` on `EuclideanSpace ℝ (Fin p)` (`s > 0`, `L > 0`). -/
@[expose] def IsHolderSmooth {p : ℕ} (s L : ℝ) (f : EuclideanSpace ℝ (Fin p) → ℝ) : Prop :=
  0 < s ∧ 0 < L ∧ ContDiff ℝ (holderOrder s) f ∧ ∀ x y : EuclideanSpace ℝ (Fin p),
    ‖iteratedFDeriv ℝ (holderOrder s) f x - iteratedFDeriv ℝ (holderOrder s) f y‖ ≤
      L * ‖x - y‖ ^ (s - (holderOrder s : ℝ))
lemma isHolderSmooth_iff {p : ℕ} {s L : ℝ} {f : EuclideanSpace ℝ (Fin p) → ℝ} :
    IsHolderSmooth s L f ↔ 0 < s ∧ 0 < L ∧ ContDiff ℝ (holderOrder s) f ∧
      ∀ x y : EuclideanSpace ℝ (Fin p),
        ‖iteratedFDeriv ℝ (holderOrder s) f x - iteratedFDeriv ℝ (holderOrder s) f y‖ ≤
          L * ‖x - y‖ ^ (s - (holderOrder s : ℝ)) := Iff.rfl

/-- A probability density with respect to Lebesgue `volume` on `ℝ^p`. -/
@[expose] def IsProbDensity {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1
lemma isProbDensity_iff {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ} :
    IsProbDensity f ↔ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1 := Iff.rfl

/-- The Borel measure on `ℝ^p` with Lebesgue density `max(f, 0)`. -/
@[expose] noncomputable def densityMeasure {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin p)) := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
lemma densityMeasure_def {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ) :
    densityMeasure f = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := rfl
lemma isProbabilityMeasure_densityMeasure {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) : IsProbabilityMeasure (densityMeasure f) := ⟨by
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.1 (ae_of_all _ hf.1), hf.2.2, ENNReal.ofReal_one]⟩
/-- The pushforward of `densityMeasure f` to `LpVec q p` (`ℝ^p` with the `ℓ_q` norm). -/
@[expose] noncomputable def lpDensityMeasure (q : ℝ≥0∞) {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ) :
    Measure (LpVec q p) := (densityMeasure f).map (toLpVec q)
lemma lpDensityMeasure_def (q : ℝ≥0∞) {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ) :
    lpDensityMeasure q f = (densityMeasure f).map (toLpVec q) := rfl
lemma isProbabilityMeasure_lpDensityMeasure (q : ℝ≥0∞) {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) : IsProbabilityMeasure (lpDensityMeasure q f) :=
  have := isProbabilityMeasure_densityMeasure hf
  ⟨by rw [lpDensityMeasure_def, Measure.map_apply (measurable_toLpVec q p) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- `(f, f̃)` belongs to the `ε`-bounded `W_{q,r}` Wasserstein contamination model with smoothness
parameters `(s, L)` on `f` and density envelope `M` on `f̃` (`q ∈ [1, ∞]`, `r ∈ [1, ∞)`). -/
@[expose] def IsWassersteinContaminated {p : ℕ} (s L M : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (f fTilde : EuclideanSpace ℝ (Fin p) → ℝ) : Prop :=
  1 ≤ r ∧ 0 ≤ ε ∧ IsProbDensity f ∧ IsProbDensity fTilde ∧ IsHolderSmooth s L f ∧
    (∀ x, fTilde x ≤ M) ∧ TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤ ENNReal.ofReal ε
lemma isWassersteinContaminated_iff {p : ℕ} {s L M : ℝ} {q : ℝ≥0∞} {r ε : ℝ}
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ} : IsWassersteinContaminated s L M q r ε f fTilde ↔
      1 ≤ r ∧ 0 ≤ ε ∧ IsProbDensity f ∧ IsProbDensity fTilde ∧ IsHolderSmooth s L f ∧
        (∀ x, fTilde x ≤ M) ∧ TauCeti.wassersteinEDist (ENNReal.ofReal r)
          (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤ ENNReal.ofReal ε := Iff.rfl
lemma isWassersteinContaminated_self {p : ℕ} {s L M r ε : ℝ} (hr : 1 ≤ r) (hε : 0 ≤ ε)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_dens : IsProbDensity f)
    (hf_hol : IsHolderSmooth s L f) (hf_bdd : ∀ x, f x ≤ M) :
    IsWassersteinContaminated s L M q r ε f f :=
  ⟨hr, hε, hf_dens, hf_dens, hf_hol, hf_bdd, by simp [TauCeti.wassersteinEDist_self]⟩

/-- `(f, f̃)` belongs to the `ε`-bounded `(s', L')`-Hölder `W_{q,r}` Wasserstein contamination
model (`GPT.tex:207-211`). -/
@[expose] def IsHolderWassersteinContaminated {p : ℕ} (s L s' L' : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (f fTilde : EuclideanSpace ℝ (Fin p) → ℝ) : Prop :=
  1 ≤ r ∧ 0 ≤ ε ∧ IsProbDensity f ∧ IsProbDensity fTilde ∧ IsHolderSmooth s L f ∧
    IsHolderSmooth s' L' fTilde ∧ TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤ ENNReal.ofReal ε
lemma isHolderWassersteinContaminated_iff {p : ℕ} {s L s' L' : ℝ} {q : ℝ≥0∞} {r ε : ℝ}
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ} :
    IsHolderWassersteinContaminated s L s' L' q r ε f fTilde ↔ 1 ≤ r ∧ 0 ≤ ε ∧ IsProbDensity f ∧
      IsProbDensity fTilde ∧ IsHolderSmooth s L f ∧ IsHolderSmooth s' L' fTilde ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal r)
        (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤ ENNReal.ofReal ε := Iff.rfl
lemma isHolderWassersteinContaminated_self {p : ℕ} {s L s' L' r ε : ℝ} (hr : 1 ≤ r)
    (hε : 0 ≤ ε) {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_dens : IsProbDensity f) (hf_hol : IsHolderSmooth s L f)
    (hf_hol' : IsHolderSmooth s' L' f) :
    IsHolderWassersteinContaminated s L s' L' q r ε f f :=
  ⟨hr, hε, hf_dens, hf_dens, hf_hol, hf_hol', by simp [TauCeti.wassersteinEDist_self]⟩

/-- Pointwise squared estimation risk at `x₀` of `fHat` under `n` i.i.d. observations from `f̃`. -/
noncomputable def pointwiseSquaredRisk {p n : ℕ} (fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ)
    (f fTilde : EuclideanSpace ℝ (Fin p) → ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ X, (fHat X - f x₀) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ densityMeasure fTilde)
lemma pointwiseSquaredRisk_def {p n : ℕ} (fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ)
    (f fTilde : EuclideanSpace ℝ (Fin p) → ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    pointwiseSquaredRisk fHat f fTilde x₀ =
      ∫ X, (fHat X - f x₀) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) := by rfl
/-- Extended non-negative real (`ℝ≥0∞`) pointwise squared estimation risk at `x₀`. -/
noncomputable def epointwiseSquaredRisk {p n : ℕ} (fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ)
    (f fTilde : EuclideanSpace ℝ (Fin p) → ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal ((fHat X - f x₀) ^ 2) ∂(Measure.pi fun _ : Fin n ↦ densityMeasure fTilde)
lemma epointwiseSquaredRisk_def {p n : ℕ} (fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ)
    (f fTilde : EuclideanSpace ℝ (Fin p) → ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    epointwiseSquaredRisk fHat f fTilde x₀ = ∫⁻ X, ENNReal.ofReal ((fHat X - f x₀) ^ 2)
      ∂(Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) := by rfl
lemma epointwiseSquaredRisk_eq_ofReal {p n : ℕ} {fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ}
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ} (x₀ : EuclideanSpace ℝ (Fin p))
    (hint : Integrable (fun X ↦ (fHat X - f x₀) ^ 2)
      (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde)) :
    epointwiseSquaredRisk fHat f fTilde x₀ =
      ENNReal.ofReal (pointwiseSquaredRisk fHat f fTilde x₀) := by
  rw [epointwiseSquaredRisk_def, pointwiseSquaredRisk_def,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
lemma epointwiseSquaredRisk_le_of_pointwiseSquaredRisk {p n : ℕ}
    {fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ} {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin p)} {R : ℝ} (hint : Integrable (fun X ↦ (fHat X - f x₀) ^ 2)
      (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde))
    (hR : pointwiseSquaredRisk fHat f fTilde x₀ ≤ R) :
    epointwiseSquaredRisk fHat f fTilde x₀ ≤ ENNReal.ofReal R := by
  rw [epointwiseSquaredRisk_eq_ofReal x₀ hint]; exact ENNReal.ofReal_le_ofReal hR

/-- Extended non-negative real (`ℝ≥0∞`) minimax pointwise squared risk at `x₀`. -/
noncomputable def eminimaxRisk (p n : ℕ) (s L M : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : ℝ≥0∞ :=
  ⨅ fHat : {g : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ // Measurable g},
    ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
        IsWassersteinContaminated s L M q r ε pair.1 pair.2},
      epointwiseSquaredRisk fHat.1 pair.1.1 pair.1.2 x₀
lemma eminimaxRisk_def (p n : ℕ) (s L M : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : eminimaxRisk p n s L M q r ε x₀ =
      ⨅ fHat : {g : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ // Measurable g},
        ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
            IsWassersteinContaminated s L M q r ε pair.1 pair.2},
          epointwiseSquaredRisk fHat.1 pair.1.1 pair.1.2 x₀ := by rfl
lemma eminimaxRisk_le_of_estimator {p n : ℕ} {s L M : ℝ} {q : ℝ≥0∞} {r ε : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin p)} {fHat : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ}
    (hfHat : Measurable fHat) {R : ℝ} (hR : 0 ≤ R)
    (hpair : ∀ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
        IsWassersteinContaminated s L M q r ε pair.1 pair.2},
      Integrable (fun X ↦ (fHat X - pair.1.1 x₀) ^ 2)
        (Measure.pi fun _ : Fin n ↦ densityMeasure pair.1.2) ∧
      pointwiseSquaredRisk fHat pair.1.1 pair.1.2 x₀ ≤ R) :
    eminimaxRisk p n s L M q r ε x₀ ≤ ENNReal.ofReal R := by
  rw [eminimaxRisk_def, ENNReal.ofReal_eq_coe_nnreal hR]
  exact (iInf_le _ ⟨fHat, hfHat⟩).trans (iSup_le fun pair ↦
    (epointwiseSquaredRisk_le_of_pointwiseSquaredRisk (hpair pair).1 (hpair pair).2).trans_eq
      (ENNReal.ofReal_eq_coe_nnreal hR))
/-- Minimax pointwise squared risk at `x₀`, defined via `eminimaxRisk` so estimators with infinite
second moment never default to zero risk. -/
noncomputable def minimaxRisk (p n : ℕ) (s L M : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : ℝ := (eminimaxRisk p n s L M q r ε x₀).toReal
lemma minimaxRisk_def (p n : ℕ) (s L M : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : minimaxRisk p n s L M q r ε x₀ =
      (eminimaxRisk p n s L M q r ε x₀).toReal := by rfl

/-- Extended non-negative real (`ℝ≥0∞`) minimax pointwise squared risk over `(s', L')`-Hölder
contaminated densities at `x₀`. -/
noncomputable def holderEminimaxRisk (p n : ℕ) (s L s' L' : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : ℝ≥0∞ :=
  ⨅ fHat : {g : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ // Measurable g},
    ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
        IsHolderWassersteinContaminated s L s' L' q r ε pair.1 pair.2},
      epointwiseSquaredRisk fHat.1 pair.1.1 pair.1.2 x₀
lemma holderEminimaxRisk_def (p n : ℕ) (s L s' L' : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : holderEminimaxRisk p n s L s' L' q r ε x₀ =
      ⨅ fHat : {g : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ // Measurable g},
        ⨆ pair : {pair : (EuclideanSpace ℝ (Fin p) → ℝ) × (EuclideanSpace ℝ (Fin p) → ℝ) //
            IsHolderWassersteinContaminated s L s' L' q r ε pair.1 pair.2},
          epointwiseSquaredRisk fHat.1 pair.1.1 pair.1.2 x₀ := by rfl
lemma holderEminimaxRisk_le_eminimaxRisk {p n : ℕ} {s L s' L' M : ℝ} {q : ℝ≥0∞} {r ε : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin p)} (hM : ∀ fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
      IsProbDensity fTilde → IsHolderSmooth s' L' fTilde → ∀ x, fTilde x ≤ M) :
    holderEminimaxRisk p n s L s' L' q r ε x₀ ≤ eminimaxRisk p n s L M q r ε x₀ := by
  rw [holderEminimaxRisk_def, eminimaxRisk_def]
  exact iInf_mono fun _ ↦ iSup_le fun ⟨⟨f, fTilde⟩, hp⟩ ↦ le_iSup_of_le ⟨⟨f, fTilde⟩,
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      hM fTilde hp.2.2.2.1 hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩⟩ le_rfl
/-- Minimax pointwise squared risk over `(s', L')`-Hölder contaminated densities at `x₀`. -/
noncomputable def holderMinimaxRisk (p n : ℕ) (s L s' L' : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : ℝ := (holderEminimaxRisk p n s L s' L' q r ε x₀).toReal
lemma holderMinimaxRisk_def (p n : ℕ) (s L s' L' : ℝ) (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : holderMinimaxRisk p n s L s' L' q r ε x₀ =
      (holderEminimaxRisk p n s L s' L' q r ε x₀).toReal := by rfl

/-- The minimax optimal bandwidth `h⋆ = max(n ^ (-1 / (2s + p)), ε ^ (1 / (s + 1 + p/r)))`. -/
@[expose] noncomputable def optimalBandwidth (p n : ℕ) (s r ε : ℝ) : ℝ :=
  max ((n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))) (ε ^ (1 / (s + 1 + (p : ℝ) / r)))
lemma optimalBandwidth_def (p n : ℕ) (s r ε : ℝ) : optimalBandwidth p n s r ε =
    max ((n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))) (ε ^ (1 / (s + 1 + (p : ℝ) / r))) := rfl
lemma optimalBandwidth_pos {p n : ℕ} (hn : 1 ≤ n) (s r ε : ℝ) :
    0 < optimalBandwidth p n s r ε :=
  lt_max_of_lt_left (Real.rpow_pos_of_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn) _)
/-- The minimax optimal convergence rate `max(n ^ (-2s / (2s + p)), ε ^ (2s / (s + 1 + p/r)))`. -/
@[expose] noncomputable def minimaxRate (p n : ℕ) (s r ε : ℝ) : ℝ :=
  max ((n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))) (ε ^ (2 * s / (s + 1 + (p : ℝ) / r)))
lemma minimaxRate_def (p n : ℕ) (s r ε : ℝ) : minimaxRate p n s r ε =
    max ((n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))) (ε ^ (2 * s / (s + 1 + (p : ℝ) / r))) := rfl
lemma minimaxRate_pos {p n : ℕ} (hn : 1 ≤ n) (s r ε : ℝ) : 0 < minimaxRate p n s r ε :=
  lt_max_of_lt_left (Real.rpow_pos_of_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn) _)

end Papers.arxiv_2511_18828
