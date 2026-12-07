module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hisanori Miyata, "Mass
   conservation and gelation for the Smoluchowski coagulation equation: a generalized moment
   approach", arXiv:2506.08017, https://arxiv.org/abs/2506.08017. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.UrysohnsLemma

/-!
# Generalized Moment Framework for the Smoluchowski Coagulation Equation

This module formalizes Section 2 of Kimura and Miyata (`arXiv:2506.08017v1`), introducing
classical and generalized truncated moments, extended-real and Bochner generalized moments, and
subadditivity/superadditivity criteria derived from concavity and convexity.

## Main declarations

* `Papers.«arxiv-2506.08017».truncGenMoment`: truncated generalized moment
  $m^b(r, t) = \int_0^r b(x) u(x, t) \, dx$.
* `Papers.«arxiv-2506.08017».genMomentENNReal` and `Papers.«arxiv-2506.08017».genMoment`:
  extended-real and real-valued generalized moments $M^b(t) = \int_0^\infty b(x) u(x, t) \, dx$.
* `Papers.«arxiv-2506.08017».truncMoment`, `Papers.«arxiv-2506.08017».momentENNReal`, and
  `Papers.«arxiv-2506.08017».moment`: $k$-th order moments ($b(x) = x^k$).
* `Papers.«arxiv-2506.08017».SubadditiveOn`, `Papers.«arxiv-2506.08017».SuperadditiveOn`,
  `Papers.«arxiv-2506.08017».StrictSubadditiveOn`, and
  `Papers.«arxiv-2506.08017».StrictSuperadditiveOn`.
* `Papers.«arxiv-2506.08017».concaveOn_add_le`, `Papers.«arxiv-2506.08017».strictConcaveOn_add_lt`,
  `Papers.«arxiv-2506.08017».convexOn_le_add`,
  and `Papers.«arxiv-2506.08017».strictConvexOn_lt_add`:
  subadditivity and superadditivity from concavity and convexity.

## Source correspondence

* Definition `\ref{moment}` (`Kimura-Miyata-SCE-v2.tex`, lines 188--198): `truncMoment`,
  `momentENNReal`, `moment`.
* Definition `\ref{gmoment}` (`Kimura-Miyata-SCE-v2.tex`, lines 208--217): `truncGenMoment`,
  `genMomentENNReal`, `genMoment`.
* Definition 2.4 (`Kimura-Miyata-SCE-v2.tex`, lines 221--225): `SubadditiveOn`,
  `SuperadditiveOn`, `StrictSubadditiveOn`, `StrictSuperadditiveOn`.
* Proposition `\ref{additive}` (`Kimura-Miyata-SCE-v2.tex`, lines 227--268):
  `concaveOn_add_le`, `concaveOn_subadditiveOn`, `strictConcaveOn_add_lt`,
  `strictConcaveOn_strictSubadditiveOn`, `convexOn_le_add`, `convexOn_superadditiveOn`,
  `strictConvexOn_lt_add`, `strictConvexOn_strictSuperadditiveOn`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08017

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

section Moments

/-- Truncated generalized moment $m^b(r, t) = \int_0^r b(x) u(x, t) \, dx$ for weight
$b : \mathbb{R} \to \mathbb{R}$, cutoff $r \ge 0$, and time $t$. -/
def truncGenMoment (u : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (r t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, b x * u x t

/-- Extended-real generalized moment $M^b(t) = \int_0^\infty b(x) u(x, t) \, dx \in [0, \infty]$
for a nonnegative integrand. -/
def genMomentENNReal (u : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (b x * u x t)

/-- Real-valued generalized moment $M^b(t) = \int_0^\infty b(x) u(x, t) \, dx$. -/
def genMoment (u : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), b x * u x t

/-- Truncated $k$-th order moment $m_k(r, t) = \int_0^r x^k u(x, t) \, dx$. -/
def truncMoment (u : ℝ → ℝ → ℝ) (k : ℕ) (r t : ℝ) : ℝ :=
  truncGenMoment u (fun x ↦ x ^ k) r t

/-- Extended-real $k$-th order moment $M_k(t) = \int_0^\infty x^k u(x, t) \, dx \in [0, \infty]$. -/
def momentENNReal (u : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  genMomentENNReal u (fun x ↦ x ^ k) t

/-- Real-valued $k$-th order moment $M_k(t) = \int_0^\infty x^k u(x, t) \, dx$. -/
def moment (u : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  genMoment u (fun x ↦ x ^ k) t

theorem truncGenMoment_def (u : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (r t : ℝ) :
    truncGenMoment u b r t = ∫ x in (0 : ℝ)..r, b x * u x t :=
  rfl

theorem genMomentENNReal_def (u : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t : ℝ) :
    genMomentENNReal u b t = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (b x * u x t) :=
  rfl

theorem genMoment_def (u : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t : ℝ) :
    genMoment u b t = ∫ x in Ioi (0 : ℝ), b x * u x t :=
  rfl

theorem truncMoment_def (u : ℝ → ℝ → ℝ) (k : ℕ) (r t : ℝ) :
    truncMoment u k r t = truncGenMoment u (fun x ↦ x ^ k) r t :=
  rfl

theorem momentENNReal_def (u : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    momentENNReal u k t = genMomentENNReal u (fun x ↦ x ^ k) t :=
  rfl

theorem moment_def (u : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    moment u k t = genMoment u (fun x ↦ x ^ k) t :=
  rfl

@[simp]
theorem truncGenMoment_zero (u : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t : ℝ) :
    truncGenMoment u b 0 t = 0 := by
  simp [truncGenMoment]

@[simp]
theorem truncMoment_zero (u : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    truncMoment u k 0 t = 0 :=
  truncGenMoment_zero u (fun x ↦ x ^ k) t

theorem truncGenMoment_eq_setIntegral {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {r t : ℝ} (hr : 0 ≤ r) :
    truncGenMoment u b r t = ∫ x in Ioc 0 r, b x * u x t :=
  intervalIntegral.integral_of_le hr

theorem truncMoment_zero_order (u : ℝ → ℝ → ℝ) (r t : ℝ) :
    truncMoment u 0 r t = truncGenMoment u (fun _ ↦ 1) r t := by
  simp [truncMoment]

theorem truncMoment_one_order (u : ℝ → ℝ → ℝ) (r t : ℝ) :
    truncMoment u 1 r t = truncGenMoment u (fun x ↦ x) r t := by
  simp [truncMoment]

theorem momentENNReal_zero_order (u : ℝ → ℝ → ℝ) (t : ℝ) :
    momentENNReal u 0 t = genMomentENNReal u (fun _ ↦ 1) t := by
  simp [momentENNReal]

theorem momentENNReal_one_order (u : ℝ → ℝ → ℝ) (t : ℝ) :
    momentENNReal u 1 t = genMomentENNReal u (fun x ↦ x) t := by
  simp [momentENNReal]

theorem moment_zero_order (u : ℝ → ℝ → ℝ) (t : ℝ) :
    moment u 0 t = genMoment u (fun _ ↦ 1) t := by
  simp [moment]

theorem moment_one_order (u : ℝ → ℝ → ℝ) (t : ℝ) :
    moment u 1 t = genMoment u (fun x ↦ x) t := by
  simp [moment]

theorem truncGenMoment_nonneg {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x ∈ Ioc 0 r, 0 ≤ b x) (hu : ∀ᵐ x ∂volume.restrict (Ioc 0 r), 0 ≤ u x t) :
    0 ≤ truncGenMoment u b r t := by
  rw [truncGenMoment_eq_setIntegral hr]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hu] with x hx hux
  exact mul_nonneg (hb x hx) hux

theorem truncGenMoment_mono {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {r₁ r₂ t : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hint : IntegrableOn (fun x ↦ b x * u x t) (Ioc 0 r₂))
    (hb : ∀ x ∈ Ioc 0 r₂, 0 ≤ b x)
    (hu : ∀ᵐ x ∂volume.restrict (Ioc 0 r₂), 0 ≤ u x t) :
    truncGenMoment u b r₁ t ≤ truncGenMoment u b r₂ t := by
  rw [truncGenMoment_eq_setIntegral hr₁, truncGenMoment_eq_setIntegral (hr₁.trans hr)]
  have hsub : Ioc 0 r₁ ⊆ Ioc 0 r₂ := Ioc_subset_Ioc_right hr
  have hnonneg : ∀ᵐ x ∂volume.restrict (Ioc 0 r₂), 0 ≤ b x * u x t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hu] with x hx hux
    exact mul_nonneg (hb x hx) hux
  exact setIntegral_mono_set hint hnonneg hsub.eventuallySubset

theorem ofReal_truncGenMoment_eq_setLIntegral {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {r t : ℝ}
    (hr : 0 ≤ r) (hint : IntegrableOn (fun x ↦ b x * u x t) (Ioc 0 r))
    (hnonneg : ∀ᵐ x ∂volume.restrict (Ioc 0 r), 0 ≤ b x * u x t) :
    ENNReal.ofReal (truncGenMoment u b r t) =
      ∫⁻ x in Ioc 0 r, ENNReal.ofReal (b x * u x t) := by
  rw [truncGenMoment_eq_setIntegral hr]
  exact ofReal_integral_eq_lintegral_ofReal hint hnonneg

theorem ofReal_truncGenMoment_le_genMomentENNReal {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {r t : ℝ}
    (hr : 0 ≤ r) (hint : IntegrableOn (fun x ↦ b x * u x t) (Ioc 0 r))
    (hnonneg : ∀ᵐ x ∂volume.restrict (Ioc 0 r), 0 ≤ b x * u x t) :
    ENNReal.ofReal (truncGenMoment u b r t) ≤ genMomentENNReal u b t := by
  rw [ofReal_truncGenMoment_eq_setLIntegral hr hint hnonneg, genMomentENNReal]
  exact lintegral_mono_set Ioc_subset_Ioi_self

/-- Monotone convergence of truncated generalized moments in `ℝ≥0∞`:
`ENNReal.ofReal (m^b(r, t)) → M^b(t)` as `r → ∞` whenever `x ↦ b x * u x t` is nonnegative a.e.
on `(0, ∞)` and locally integrable on `[0, ∞)`. -/
theorem tendsto_ofReal_truncGenMoment {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (hloc : ∀ r ≥ 0, IntegrableOn (fun x ↦ b x * u x t) (Ioc 0 r))
    (hnonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ b x * u x t) :
    Tendsto (fun r ↦ ENNReal.ofReal (truncGenMoment u b r t)) atTop
      (nhds (genMomentENNReal u b t)) := by
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n + 1)) = Ioi 0 := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hx, by linarith⟩
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (b x * u x t)) (volume.restrict (Ioi 0)) := by
    rw [← hunion]
    refine aemeasurable_iUnion_iff.mpr fun n ↦ ?_
    exact (hloc (n + 1) (by positivity)).aemeasurable.ennreal_ofReal
  have hseq : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (truncGenMoment u b (n + 1) t))
      atTop (nhds (genMomentENNReal u b t)) := by
    have heq : (fun n : ℕ ↦ ENNReal.ofReal (truncGenMoment u b (n + 1) t)) =
        fun n : ℕ ↦ ∫⁻ x in Ioi (0 : ℝ),
          (Ioc (0 : ℝ) (n + 1)).indicator (fun y ↦ ENNReal.ofReal (b y * u y t)) x := by
      ext n
      have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have hnn : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) ((n : ℝ) + 1)), 0 ≤ b x * u x t :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnonneg
      rw [ofReal_truncGenMoment_eq_setLIntegral hn (hloc ((n : ℝ) + 1) hn) hnn,
        lintegral_indicator measurableSet_Ioc]
      have hr : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioc 0 ((n : ℝ) + 1)) =
          volume.restrict (Ioc (0 : ℝ) ((n : ℝ) + 1)) := by
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr Ioc_subset_Ioi_self]
      rw [hr]
    rw [heq, genMomentENNReal]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ hmeas.indicator measurableSet_Ioc) ?_ ?_
    · refine ae_of_all _ fun x n m hnm ↦ ?_
      by_cases hx : x ∈ Ioc (0 : ℝ) (n + 1)
      · have hxm : x ∈ Ioc (0 : ℝ) (m + 1) :=
          ⟨hx.1, hx.2.trans (by exact_mod_cast Nat.add_le_add_right hnm 1)⟩
        simp [hx, hxm]
      · simp [hx]
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx0 ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt x
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hxn : x ∈ Ioc (0 : ℝ) ((n : ℝ) + 1) := by
        refine ⟨hx0, ?_⟩
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      simp [hxn]
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨N, hN⟩ := ((tendsto_order.mp hseq).1 a ha).exists
    filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with r hr
    refine hN.trans_le (ENNReal.ofReal_le_ofReal ?_)
    have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have hnn : ∀ᵐ x ∂volume.restrict (Ioc 0 r), 0 ≤ b x * u x t :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnonneg
    have hintr := hloc r (hN1.trans hr)
    rw [truncGenMoment_eq_setIntegral hN1, truncGenMoment_eq_setIntegral (hN1.trans hr)]
    exact setIntegral_mono_set hintr hnn (Ioc_subset_Ioc_right hr).eventuallySubset
  · intro a ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hnn : ∀ᵐ x ∂volume.restrict (Ioc 0 r), 0 ≤ b x * u x t :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnonneg
    exact (ofReal_truncGenMoment_le_genMomentENNReal hr (hloc r hr) hnn).trans_lt ha

/-- Finiteness of the extended-real generalized moment is equivalent to Bochner integrability
on `(0, ∞)` when `b x * u x t ≥ 0` a.e. -/
theorem genMomentENNReal_lt_top_iff {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (hmeas : AEMeasurable (fun x ↦ b x * u x t) (volume.restrict (Ioi 0)))
    (hnonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ b x * u x t) :
    genMomentENNReal u b t < ⊤ ↔ IntegrableOn (fun x ↦ b x * u x t) (Ioi (0 : ℝ)) := by
  rw [genMomentENNReal, IntegrableOn]
  refine ⟨fun h ↦ ⟨hmeas.aestronglyMeasurable, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) h
    filter_upwards [hnonneg] with x hx
    rw [Real.eNorm_eq_ofReal hx]
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) h
    filter_upwards [hnonneg] with x hx
    rw [Real.eNorm_eq_ofReal hx]

theorem genMoment_eq_toReal_genMomentENNReal {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (hint : IntegrableOn (fun x ↦ b x * u x t) (Ioi (0 : ℝ)))
    (hnonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ b x * u x t) :
    genMoment u b t = (genMomentENNReal u b t).toReal := by
  rw [genMoment, genMomentENNReal, ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

theorem tendsto_truncGenMoment {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (hint : IntegrableOn (fun x ↦ b x * u x t) (Ioi (0 : ℝ)))
    (hnonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ b x * u x t) :
    Tendsto (fun r ↦ truncGenMoment u b r t) atTop (nhds (genMoment u b t)) := by
  have hloc : ∀ r ≥ 0, IntegrableOn (fun x ↦ b x * u x t) (Ioc 0 r) :=
    fun r _ ↦ hint.mono_set Ioc_subset_Ioi_self
  have h1 := tendsto_ofReal_truncGenMoment hloc hnonneg
  have h2 := (ENNReal.continuousAt_toReal
    ((genMomentENNReal_lt_top_iff hint.aemeasurable hnonneg).mpr hint).ne).tendsto.comp h1
  rw [← genMoment_eq_toReal_genMomentENNReal hint hnonneg] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have hnn : ∀ᵐ x ∂volume.restrict (Ioc 0 r), 0 ≤ b x * u x t :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnonneg
  have hpos : 0 ≤ truncGenMoment u b r t := by
    rw [truncGenMoment_eq_setIntegral hr]
    exact integral_nonneg_of_ae hnn
  exact ENNReal.toReal_ofReal hpos

theorem tendsto_truncMoment {u : ℝ → ℝ → ℝ} {k : ℕ} {t : ℝ}
    (hint : IntegrableOn (fun x ↦ x ^ k * u x t) (Ioi (0 : ℝ)))
    (hnonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x ^ k * u x t) :
    Tendsto (fun r ↦ truncMoment u k r t) atTop (nhds (moment u k t)) :=
  tendsto_truncGenMoment hint hnonneg

theorem tendsto_ofReal_truncMoment {u : ℝ → ℝ → ℝ} {k : ℕ} {t : ℝ}
    (hloc : ∀ r ≥ 0, IntegrableOn (fun x ↦ x ^ k * u x t) (Ioc 0 r))
    (hnonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x ^ k * u x t) :
    Tendsto (fun r ↦ ENNReal.ofReal (truncMoment u k r t)) atTop
      (nhds (momentENNReal u k t)) :=
  tendsto_ofReal_truncGenMoment hloc hnonneg

end Moments

section SubSuperAdditivity

/-- A real-valued function `b` is subadditive on `s` if `b (x + y) ≤ b x + b y` for `x, y ∈ s`. -/
def SubadditiveOn (b : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, b (x + y) ≤ b x + b y

/-- A real-valued function `b` is superadditive on `s` if `b x + b y ≤ b (x + y)`
for `x, y ∈ s`. -/
def SuperadditiveOn (b : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, b x + b y ≤ b (x + y)

/-- A real-valued function `b` is strictly subadditive on `s` if `b (x + y) < b x + b y`
for `x, y ∈ s`. -/
def StrictSubadditiveOn (b : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, b (x + y) < b x + b y

/-- A real-valued function `b` is strictly superadditive on `s` if `b x + b y < b (x + y)`
for `x, y ∈ s`. -/
def StrictSuperadditiveOn (b : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, b x + b y < b (x + y)

theorem subadditiveOn_def (b : ℝ → ℝ) (s : Set ℝ) :
    SubadditiveOn b s ↔ ∀ x ∈ s, ∀ y ∈ s, b (x + y) ≤ b x + b y :=
  Iff.rfl

theorem superadditiveOn_def (b : ℝ → ℝ) (s : Set ℝ) :
    SuperadditiveOn b s ↔ ∀ x ∈ s, ∀ y ∈ s, b x + b y ≤ b (x + y) :=
  Iff.rfl

theorem strictSubadditiveOn_def (b : ℝ → ℝ) (s : Set ℝ) :
    StrictSubadditiveOn b s ↔ ∀ x ∈ s, ∀ y ∈ s, b (x + y) < b x + b y :=
  Iff.rfl

theorem strictSuperadditiveOn_def (b : ℝ → ℝ) (s : Set ℝ) :
    StrictSuperadditiveOn b s ↔ ∀ x ∈ s, ∀ y ∈ s, b x + b y < b (x + y) :=
  Iff.rfl

/-- **Proposition 2.5 (1), first part**: If `b` is concave on `[0, ∞)`, then
`b 0 + b (x + y) ≤ b x + b y` for all `x, y ≥ 0`. -/
theorem concaveOn_add_le {b : ℝ → ℝ} (hb : ConcaveOn ℝ (Ici (0 : ℝ)) b)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    b 0 + b (x + y) ≤ b x + b y := by
  rcases eq_or_lt_of_le hx with hx0 | hx_pos
  · rw [← hx0]
    simp
  rcases eq_or_lt_of_le hy with hy0 | hy_pos
  · rw [← hy0, add_zero, add_comm]
  have hxy_pos : 0 < x + y := add_pos hx_pos hy_pos
  have hxy_mem : x + y ∈ Ici (0 : ℝ) := hxy_pos.le
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have h1 := hb.2 hxy_mem h0_mem (div_nonneg hx_pos.le hxy_pos.le) (div_nonneg hy_pos.le hxy_pos.le)
    (by field_simp [hxy_pos.ne'])
  have h2 := hb.2 hxy_mem h0_mem (div_nonneg hy_pos.le hxy_pos.le) (div_nonneg hx_pos.le hxy_pos.le)
    (by field_simp [hxy_pos.ne']; ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h1 h2
  rw [div_mul_cancel₀ _ hxy_pos.ne'] at h1 h2
  have hsum : x / (x + y) * b (x + y) + y / (x + y) * b 0 +
      (y / (x + y) * b (x + y) + x / (x + y) * b 0) = b 0 + b (x + y) := by
    have : x / (x + y) + y / (x + y) = 1 := by field_simp [hxy_pos.ne']
    calc
      x / (x + y) * b (x + y) + y / (x + y) * b 0 +
          (y / (x + y) * b (x + y) + x / (x + y) * b 0)
        = (x / (x + y) + y / (x + y)) * b (x + y) +
            (x / (x + y) + y / (x + y)) * b 0 := by ring
      _ = 1 * b (x + y) + 1 * b 0 := by rw [this]
      _ = b 0 + b (x + y) := by ring
  linarith

/-- **Proposition 2.5 (1), second part**: If `b` is concave on `[0, ∞)` and `0 ≤ b 0`,
then `b` is subadditive on `[0, ∞)`. -/
theorem concaveOn_subadditiveOn {b : ℝ → ℝ} (hb : ConcaveOn ℝ (Ici (0 : ℝ)) b) (hb0 : 0 ≤ b 0) :
    SubadditiveOn b (Ici (0 : ℝ)) := by
  intro x hx y hy
  linarith [concaveOn_add_le hb hx hy]

/-- **Proposition 2.5 (2), first part**: If `b` is strictly concave on `[0, ∞)`, then
`b 0 + b (x + y) < b x + b y` for all `x, y > 0`. -/
theorem strictConcaveOn_add_lt {b : ℝ → ℝ} (hb : StrictConcaveOn ℝ (Ici (0 : ℝ)) b)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    b 0 + b (x + y) < b x + b y := by
  have hxy_pos : 0 < x + y := add_pos hx hy
  have hxy_mem : x + y ∈ Ici (0 : ℝ) := hxy_pos.le
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have h1 := hb.2 hxy_mem h0_mem hxy_pos.ne' (div_pos hx hxy_pos) (div_pos hy hxy_pos)
    (by field_simp [hxy_pos.ne'])
  have h2 := hb.2 hxy_mem h0_mem hxy_pos.ne' (div_pos hy hxy_pos) (div_pos hx hxy_pos)
    (by field_simp [hxy_pos.ne']; ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h1 h2
  rw [div_mul_cancel₀ _ hxy_pos.ne'] at h1 h2
  have hsum : x / (x + y) * b (x + y) + y / (x + y) * b 0 +
      (y / (x + y) * b (x + y) + x / (x + y) * b 0) = b 0 + b (x + y) := by
    have : x / (x + y) + y / (x + y) = 1 := by field_simp [hxy_pos.ne']
    calc
      x / (x + y) * b (x + y) + y / (x + y) * b 0 +
          (y / (x + y) * b (x + y) + x / (x + y) * b 0)
        = (x / (x + y) + y / (x + y)) * b (x + y) +
            (x / (x + y) + y / (x + y)) * b 0 := by ring
      _ = 1 * b (x + y) + 1 * b 0 := by rw [this]
      _ = b 0 + b (x + y) := by ring
  linarith

/-- **Proposition 2.5 (2), second part**: If `b` is strictly concave on `[0, ∞)` and `0 ≤ b 0`,
then `b` is strictly subadditive on `(0, ∞)`. -/
theorem strictConcaveOn_strictSubadditiveOn {b : ℝ → ℝ}
    (hb : StrictConcaveOn ℝ (Ici (0 : ℝ)) b) (hb0 : 0 ≤ b 0) :
    StrictSubadditiveOn b (Ioi (0 : ℝ)) := by
  intro x hx y hy
  linarith [strictConcaveOn_add_lt hb hx hy]

/-- **Proposition 2.5 (3), first part**: If `b` is convex on `[0, ∞)`, then
`b x + b y ≤ b 0 + b (x + y)` for all `x, y ≥ 0`. -/
theorem convexOn_le_add {b : ℝ → ℝ} (hb : ConvexOn ℝ (Ici (0 : ℝ)) b)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    b x + b y ≤ b 0 + b (x + y) := by
  have h := concaveOn_add_le hb.neg hx hy
  simp only [Pi.neg_apply] at h
  linarith

/-- **Proposition 2.5 (3), second part**: If `b` is convex on `[0, ∞)` and `b 0 ≤ 0`,
then `b` is superadditive on `[0, ∞)`. -/
theorem convexOn_superadditiveOn {b : ℝ → ℝ} (hb : ConvexOn ℝ (Ici (0 : ℝ)) b) (hb0 : b 0 ≤ 0) :
    SuperadditiveOn b (Ici (0 : ℝ)) := by
  intro x hx y hy
  linarith [convexOn_le_add hb hx hy]

/-- **Proposition 2.5 (4), first part**: If `b` is strictly convex on `[0, ∞)`, then
`b x + b y < b 0 + b (x + y)` for all `x, y > 0`. -/
theorem strictConvexOn_lt_add {b : ℝ → ℝ} (hb : StrictConvexOn ℝ (Ici (0 : ℝ)) b)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    b x + b y < b 0 + b (x + y) := by
  have h := strictConcaveOn_add_lt hb.neg hx hy
  simp only [Pi.neg_apply] at h
  linarith

/-- **Proposition 2.5 (4), second part**: If `b` is strictly convex on `[0, ∞)` and `b 0 ≤ 0`,
then `b` is strictly superadditive on `(0, ∞)`. -/
theorem strictConvexOn_strictSuperadditiveOn {b : ℝ → ℝ}
    (hb : StrictConvexOn ℝ (Ici (0 : ℝ)) b) (hb0 : b 0 ≤ 0) :
    StrictSuperadditiveOn b (Ioi (0 : ℝ)) := by
  intro x hx y hy
  linarith [strictConvexOn_lt_add hb hx hy]

end SubSuperAdditivity

section MeasureTestLemmas

/-- If $f \in L^1((0, r))$ satisfies $\int_0^r b(x) f(x)\,dx \ge 0$ for every continuous
nonnegative function $b : \mathbb{R} \to \mathbb{R}$, then $f(x) \ge 0$ for a.e.
$x \in (0, r]$. -/
theorem ae_nonneg_of_continuous_integral_nonneg {f : ℝ → ℝ} {r : ℝ}
    (hf : IntegrableOn f (Ioc 0 r))
    (hpos : ∀ b : ℝ → ℝ, Continuous b → (∀ x, 0 ≤ b x) → 0 ≤ ∫ x in Ioc 0 r, b x * f x) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 r), 0 ≤ f x := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 r)
  let g : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hf.congr hfg
  suffices h : ∀ᵐ x ∂μ, 0 ≤ g x by
    filter_upwards [h, hfg] with x hx heq
    rwa [heq]
  by_contra hnot
  let E : Set ℝ := Ioc 0 r ∩ {x | g x < 0}
  have hE_meas : MeasurableSet E := measurableSet_Ioc.inter (hg_meas measurableSet_Iio)
  have hE_pos : 0 < volume E := by
    rw [ae_iff] at hnot
    have hmeas_neg : MeasurableSet {x | ¬ 0 ≤ g x} := (hg_meas measurableSet_Ici).compl
    have hsub : Ioc 0 r ∩ {x | ¬ (0 ≤ g x)} ⊆ E := by
      intro x hx
      exact ⟨hx.1, not_le.mp hx.2⟩
    have hμ_pos : 0 < μ {x | ¬ (0 ≤ g x)} := pos_iff_ne_zero.mpr hnot
    rw [Measure.restrict_apply hmeas_neg, inter_comm] at hμ_pos
    exact lt_of_lt_of_le hμ_pos (measure_mono hsub)
  have hE_sub : E ⊆ Ioc 0 r := inter_subset_left
  have hE_lt_top : volume E < ⊤ :=
    lt_of_le_of_lt (measure_mono hE_sub) measure_Ioc_lt_top
  let φ : ℝ → ℝ := E.indicator (-g)
  have hφ_int : Integrable φ volume :=
    (IntegrableOn.mono_set (hf.congr hfg) hE_sub).neg.integrable_indicator hE_meas
  have hφ_nn : 0 ≤ᵐ[volume] φ := by
    refine ae_of_all _ fun x ↦ ?_
    change 0 ≤ φ x
    by_cases hx : x ∈ E
    · have hgx : g x < 0 := hx.2
      simp only [φ, indicator_of_mem hx, Pi.neg_apply]
      linarith
    · simp [φ, indicator_of_notMem hx]
  have hφ_supp : Function.support φ = E := by
    ext x
    simp only [Function.mem_support, φ, indicator_apply, Pi.neg_apply, ne_eq]
    by_cases hx : x ∈ E
    · have hgx : g x < 0 := hx.2
      simp only [hx, ↓reduceIte, neg_eq_zero, iff_true]
      exact hgx.ne
    · simp [hx]
  have hφ_pos : 0 < ∫ x, φ x :=
    (integral_pos_iff_support_of_nonneg_ae hφ_nn hφ_int).mpr (hφ_supp ▸ hE_pos)
  have hEg_neg : ∫ x in E, g x < 0 := by
    have h1 : (∫ x, φ x) = -∫ x in E, g x := by
      simp only [φ, integral_indicator hE_meas]
      exact integral_neg g
    linarith
  let δ : ℝ := -(∫ x in E, g x) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨ε, hε, h_lint⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg_int.2.ne
    (ENNReal.ofReal_pos.mpr hδ).ne'
  have hε2_ne : (ε / 2 : ℝ≥0∞) ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨K, hKE, hK_comp, hEK⟩ := hE_meas.exists_isCompact_sdiff_lt hE_lt_top.ne hε2_ne
  obtain ⟨U, hEU, hU_open, _, hUE⟩ := hE_meas.exists_isOpen_sdiff_lt hE_lt_top.ne hε2_ne
  have hKU : Disjoint K Uᶜ := disjoint_compl_right.mono_left (hKE.trans hEU)
  obtain ⟨b, hbK, hbU, _, hb_mem⟩ :=
    exists_continuous_one_zero_of_isCompact hK_comp hU_open.isClosed_compl hKU
  have hb_cont : Continuous (b : ℝ → ℝ) := b.continuous
  have hbf_nonneg : 0 ≤ ∫ x in Ioc 0 r, b x * f x :=
    hpos b hb_cont (fun x ↦ (hb_mem x).1)
  have hbf_eq : (∫ x in Ioc 0 r, b x * f x) = ∫ x in Ioc 0 r, b x * g x :=
    integral_congr_ae (hfg.mono fun x hx ↦ by dsimp only; rw [hx])
  have h_diff_int : Integrable (fun x ↦ (b x - E.indicator (1 : ℝ → ℝ) x) * g x) μ := by
    have h1 : Integrable (fun x ↦ b x * g x) μ :=
      hg_int.bdd_mul hb_cont.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hb_mem x).1]; exact (hb_mem x).2)
    have h2 : Integrable (fun x ↦ E.indicator (1 : ℝ → ℝ) x * g x) μ := by
      have heq : (fun x ↦ E.indicator (1 : ℝ → ℝ) x * g x) = E.indicator g := by
        ext x
        by_cases hx : x ∈ E <;> simp [hx]
      rw [heq]
      exact hg_int.indicator hE_meas
    exact (h1.sub h2).congr (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring)
  have h_ind_eq : (∫ x in Ioc 0 r, E.indicator (1 : ℝ → ℝ) x * g x) = ∫ x in E, g x := by
    have heq : (fun x ↦ E.indicator (1 : ℝ → ℝ) x * g x) = E.indicator g := by
      ext x
      by_cases hx : x ∈ E <;> simp [hx]
    rw [heq, setIntegral_indicator hE_meas, inter_eq_right.mpr hE_sub]
  let S : Set ℝ := (E \ K) ∪ (U \ E)
  have hS_lt : μ S < ε := by
    have h1 : μ S ≤ volume S := Measure.restrict_apply_le _ _
    have h2 : volume S ≤ volume (E \ K) + volume (U \ E) := measure_union_le _ _
    have h3 : volume (E \ K) + volume (U \ E) < ε / 2 + ε / 2 := ENNReal.add_lt_add hEK hUE
    rw [ENNReal.add_halves] at h3
    exact lt_of_le_of_lt (h1.trans h2) h3
  have h_norm_le : ‖(∫ x in Ioc 0 r, b x * g x) - ∫ x in E, g x‖ ≤ ∫ x in S, ‖g x‖ ∂μ := by
    have hsub_eq : (∫ x in Ioc 0 r, b x * g x) - ∫ x in E, g x =
        ∫ x in Ioc 0 r, (b x - E.indicator (1 : ℝ → ℝ) x) * g x := by
      rw [← h_ind_eq, ← integral_sub (hg_int.bdd_mul hb_cont.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hb_mem x).1]; exact (hb_mem x).2))
        (by
          have heq : (fun x ↦ E.indicator (1 : ℝ → ℝ) x * g x) = E.indicator g := by
            ext x; by_cases hx : x ∈ E <;> simp [hx]
          rw [heq]; exact hg_int.indicator hE_meas)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      ring
    rw [hsub_eq]
    calc ‖∫ x in Ioc 0 r, (b x - E.indicator (1 : ℝ → ℝ) x) * g x‖
        ≤ ∫ x in Ioc 0 r, ‖(b x - E.indicator (1 : ℝ → ℝ) x) * g x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioc 0 r, S.indicator (fun y ↦ ‖g y‖) x := by
          refine integral_mono_ae h_diff_int.norm (hg_int.norm.indicator
            ((hE_meas.diff hK_comp.measurableSet).union (hU_open.measurableSet.diff hE_meas))) ?_
          refine ae_of_all _ fun x ↦ ?_
          dsimp only
          by_cases hxS : x ∈ S
          · rw [indicator_of_mem hxS, norm_mul, Real.norm_eq_abs]
            have habs : |b x - E.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
              by_cases hxE : x ∈ E
              · simp only [indicator_of_mem hxE, Pi.one_apply, abs_le]
                exact ⟨by linarith [(hb_mem x).1], by linarith [(hb_mem x).2]⟩
              · simp only [indicator_of_notMem hxE, sub_zero, abs_of_nonneg (hb_mem x).1]
                exact (hb_mem x).2
            exact mul_le_of_le_one_left (norm_nonneg _) habs
          · have hzero : b x - E.indicator (1 : ℝ → ℝ) x = 0 := by
              by_cases hxE : x ∈ E
              · have hxK : x ∈ K := by
                  by_contra hxK
                  exact hxS (Or.inl ⟨hxE, hxK⟩)
                have hbx : b x = 1 := hbK hxK
                simp [indicator_of_mem hxE, hbx]
              · have hxU : x ∈ Uᶜ := by
                  intro hxU
                  exact hxS (Or.inr ⟨hxU, hxE⟩)
                have hbx : b x = 0 := hbU hxU
                simp [indicator_of_notMem hxE, hbx]
            rw [indicator_of_notMem hxS, hzero, zero_mul, norm_zero]
      _ = ∫ x in S, ‖g x‖ ∂μ :=
          integral_indicator ((hE_meas.diff hK_comp.measurableSet).union
            (hU_open.measurableSet.diff hE_meas))
  have hS_lt_δ : (∫ x in S, ‖g x‖ ∂μ) < δ := by
    have h1 := h_lint S hS_lt
    have h2 : ENNReal.ofReal (∫ x in S, ‖g x‖ ∂μ) = ∫⁻ x in S, ‖g x‖ₑ ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int.norm.integrableOn
        (ae_of_all _ fun _ ↦ norm_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm]
    rw [← h2] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp h1
  have hbg_lt : (∫ x in Ioc 0 r, b x * g x) < 0 := by
    have hle : (∫ x in Ioc 0 r, b x * g x) - ∫ x in E, g x ≤ ∫ x in S, ‖g x‖ ∂μ :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact h_norm_le)
    dsimp only [δ] at hS_lt_δ
    linarith
  linarith

/-- If $f, g \in L^1((0, r))$ satisfy $\int_0^r b(x) f(x)\,dx = \int_0^r b(x) g(x)\,dx$
for every continuous nonnegative function $b : \mathbb{R} \to \mathbb{R}$, then
$f = g$ almost everywhere on $(0, r]$. -/
theorem ae_eq_of_continuous_integral_eq {f g : ℝ → ℝ} {r : ℝ}
    (hf : IntegrableOn f (Ioc 0 r)) (hg : IntegrableOn g (Ioc 0 r))
    (heq : ∀ b : ℝ → ℝ, Continuous b → (∀ x, 0 ≤ b x) →
      (∫ x in Ioc 0 r, b x * f x) = ∫ x in Ioc 0 r, b x * g x) :
    f =ᵐ[volume.restrict (Ioc 0 r)] g := by
  have hint_mul : ∀ (h : ℝ → ℝ) (b : ℝ → ℝ), IntegrableOn h (Ioc 0 r) → Continuous b →
      IntegrableOn (fun x ↦ b x * h x) (Ioc 0 r) := by
    intro h b hh hb_cont
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hb_cont.continuousOn : ContinuousOn b (Icc 0 r))
    refine hh.bdd_mul (c := M) hb_cont.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    exact hM x (Ioc_subset_Icc_self hx)
  have hfg : ∀ᵐ x ∂volume.restrict (Ioc 0 r), 0 ≤ (f - g) x := by
    refine ae_nonneg_of_continuous_integral_nonneg (hf.sub hg) fun b hb_cont hb_nn ↦ ?_
    have heq_fun : (fun x ↦ b x * (f - g) x) = fun x ↦ b x * f x - b x * g x := by
      ext x; simp only [Pi.sub_apply]; ring
    rw [heq_fun, integral_sub (hint_mul f b hf hb_cont) (hint_mul g b hg hb_cont),
      heq b hb_cont hb_nn, sub_self]
  have hgf : ∀ᵐ x ∂volume.restrict (Ioc 0 r), 0 ≤ (g - f) x := by
    refine ae_nonneg_of_continuous_integral_nonneg (hg.sub hf) fun b hb_cont hb_nn ↦ ?_
    have heq_fun : (fun x ↦ b x * (g - f) x) = fun x ↦ b x * g x - b x * f x := by
      ext x; simp only [Pi.sub_apply]; ring
    rw [heq_fun, integral_sub (hint_mul g b hg hb_cont) (hint_mul f b hf hb_cont),
      heq b hb_cont hb_nn, sub_self]
  filter_upwards [hfg, hgf] with x h1 h2
  simp only [Pi.sub_apply] at h1 h2
  linarith

end MeasureTestLemmas

end Papers.arxiv_2506_08017
