module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rina Foygel Barber, Ashwin Pananjady,
   "Predictive inference for time series: why is split conformal effective despite temporal
   dependence?", arXiv:2510.02471 (v2), https://arxiv.org/abs/2510.02471. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02471.SplitConformal
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving-Average Regression Example and Intended-Domain Witnesses

This module formalizes the moving-average regression process `\mathsf{MA}(t; \mathbf{1})` with
absolute residual scores, its stationarity, finite-lag `\beta`-mixing vanishing, coverage
guarantee, and almost-sure score distinctness, together with intended-domain witnesses for
lag-`L` iid conformal prediction and split conformal prediction from Barber and Pananjady
(`arXiv:2510.02471v2`, Section 1.2 and Section 3.1).

## Main declarations

* `Papers.«arxiv-2510.02471».maNoise`, `Papers.«arxiv-2510.02471».MARFactor`,
  `Papers.«arxiv-2510.02471».MARSpace`, `Papers.«arxiv-2510.02471».marLaw`,
  `Papers.«arxiv-2510.02471».marProcess`, `Papers.«arxiv-2510.02471».absResidualScore`: the
  moving-average regression model `Y_i = f(X_i) + \sum_{j = i - t}^i W_j` with iid standard
  Gaussian innovations.
* `Papers.«arxiv-2510.02471».isStationaryTimeSeries_marProcess`,
  `Papers.«arxiv-2510.02471».betaMixingCoeff_marProcess_eq_zero`,
  `Papers.«arxiv-2510.02471».marProcess_coverage_lower`,
  `Papers.«arxiv-2510.02471».marProcess_scores_ae_injective`,
  `Papers.«arxiv-2510.02471».marProcess_coverage_upper`: stationarity, finite-lag
  `\beta`-mixing vanishing, `1 - \alpha - t/(n + 1)` coverage lower bound, almost-sure score
  distinctness, and coverage upper bound for the moving-average regression process.
* `Papers.«arxiv-2510.02471».pretrainedConformal_coverage_lower_of_betaMixing_zero`,
  `Papers.«arxiv-2510.02471».splitConformal_gaussian_witness`: lag-`L` zero-mixing coverage bound
  and joint intended-domain witness for split conformal prediction.

## Source correspondence

* Equation (`\label{eq:MAR}`, `main1.tex` line 141) & `Figure 1` (`main1.tex` line 148):
  `maNoise`, `MARFactor`, `MARSpace`, `marLaw`, `marProcess`, `absResidualScore`,
  `marProcess_coverage_lower`, `marProcess_coverage_upper`.
* Section 3.1 iid lag-`L` remark (`main1.tex` line 337):
  `pretrainedConformal_coverage_lower_of_betaMixing_zero`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_02471

universe u

section Examples

/-- Moving-average noise `\epsilon_i = \sum_{j = i - t}^i W_j` of order `t` with unit
coefficients driven by a doubly infinite sequence `w : \mathbb{Z} \to \mathbb{R}`. -/
def maNoise (t : ℕ) (w : ℤ → ℝ) (i : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (t + 1), w ((i : ℤ) - (r : ℤ))

/-- Coordinate type family for `MARSpace` over `ℤ ⊕ Fin m`: lifted Gaussian innovations on the
left and covariates `X` on the right. -/
abbrev MARFactor (m : ℕ) (X : Type u) : ℤ ⊕ Fin m → Type u
  | .inl _ => ULift.{u} ℝ
  | .inr _ => X

instance instMeasurableSpaceMARFactor (m : ℕ) (X : Type u) [MeasurableSpace X] :
    ∀ s : ℤ ⊕ Fin m, MeasurableSpace (MARFactor m X s)
  | .inl _ => inferInstance
  | .inr _ => inferInstance

/-- Product sample space `(W_j)_{j \in \mathbb{Z}} \times (X_i)_{i \in \mathrm{Fin}(n + 1)}` for
the moving-average regression model `\mathsf{MA}(t; \mathbf{1})`. -/
abbrev MARSpace (n : ℕ) (X : Type u) : Type u :=
  ∀ s : ℤ ⊕ Fin (n + 1), MARFactor (n + 1) X s

instance instMeasurableSpaceMARSpace (n : ℕ) (X : Type u) [MeasurableSpace X] :
    MeasurableSpace (MARSpace n X) :=
  MeasurableSpace.pi

/-- Coordinate probability measure family for `marLaw`: standard normal innovations on the left
and covariate law `\mu_X` on the right. -/
noncomputable def marFam (m : ℕ) {X : Type u} [MeasurableSpace X] (μX : Measure X) :
    ∀ s : ℤ ⊕ Fin m, Measure (MARFactor m X s)
  | .inl _ => (gaussianReal 0 1).map ULift.up
  | .inr _ => μX

instance instIsProbabilityMeasureMarFam (m : ℕ) {X : Type u} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] :
    ∀ s : ℤ ⊕ Fin m, IsProbabilityMeasure (marFam m μX s)
  | .inl _ => by
      dsimp only [marFam]
      exact (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
  | .inr _ => by
      dsimp only [marFam]
      infer_instance

/-- Joint probability law on `MARSpace n X` under which `(W_j)_{j \in \mathbb{Z}} \iidsim
\mathcal{N}(0, 1)` and `(X_i)_{i \in \mathrm{Fin}(n + 1)} \iidsim \mu_X` independently. -/
noncomputable def marLaw (n : ℕ) {X : Type u} [MeasurableSpace X] (μX : Measure X) :
    Measure (MARSpace n X) :=
  Measure.infinitePi (marFam (n + 1) μX)

private lemma isProbabilityMeasure_marLaw (n : ℕ) {X : Type u} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] :
    IsProbabilityMeasure (marLaw n μX) := by
  unfold marLaw
  exact inferInstance

/-- Moving-average regression process `Z_i = (X_i, f(X_i) + \epsilon_i)` where
`\epsilon_i = \sum_{j = i - t}^i W_j` (`\eqref{eq:MAR}`, `main1.tex` line 141). -/
def marProcess (n t : ℕ) {X : Type u} (f : X → ℝ) (ω : MARSpace n X) (i : Fin (n + 1)) :
    X × ℝ :=
  (ω (Sum.inr i), f (ω (Sum.inr i)) + maNoise t (fun j ↦ (ω (Sum.inl j)).down) i.1)

/-- Memoryless absolute residual score `s(x, y) = |y - f(x)|` for regression function `f`. -/
def absResidualScore {X : Type*} (f : X → ℝ) (p : X × ℝ) : ℝ :=
  |p.2 - f p.1|

private lemma measurable_maNoise (t i : ℕ) :
    Measurable (fun w : ℤ → ℝ ↦ maNoise t w i) := by
  refine Finset.measurable_sum _ fun r _ ↦ ?_
  exact measurable_pi_apply ((i : ℤ) - (r : ℤ))

private lemma measurable_marProcess (n t : ℕ) {X : Type u} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) :
    Measurable (marProcess n t f) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hX : Measurable (fun ω : MARSpace n X ↦ ω (Sum.inr i)) :=
    measurable_pi_apply (Sum.inr i)
  have hW : Measurable (fun ω : MARSpace n X ↦ fun j : ℤ ↦ (ω (Sum.inl j)).down) :=
    Measurable.of_eval fun j ↦
      measurable_down.comp (measurable_pi_apply (Sum.inl j))
  exact hX.prodMk ((hf.comp hX).add ((measurable_maNoise t i.1).comp hW))

private lemma measurable_absResidualScore {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) :
    Measurable (absResidualScore f) :=
  continuous_abs.measurable.comp (measurable_snd.sub (hf.comp measurable_fst))

/-- The moving-average regression process `marProcess n t f` is a stationary time series for
every measurable regression function `f` and covariate law `\mu_X`. -/
theorem isStationaryTimeSeries_marProcess (n t : ℕ) {X : Type u} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] {f : X → ℝ} (hf : Measurable f) :
    IsStationaryTimeSeries (marLaw n μX) (marProcess n t f) := by
  refine ⟨measurable_marProcess n t hf, fun len a b ha hb ↦ ?_⟩
  let evalBlock : (∀ s, MARFactor len X s) → (Fin len → X × ℝ) :=
    fun u i ↦ (u (Sum.inr i), f (u (Sum.inr i)) + maNoise t (fun j ↦ (u (Sum.inl j)).down) i.1)
  have heval : Measurable evalBlock := by
    refine Measurable.of_eval fun i ↦ ?_
    have hX : Measurable (fun u : ∀ s, MARFactor len X s ↦ u (Sum.inr i)) :=
      measurable_pi_apply (Sum.inr i)
    have hW : Measurable (fun u : ∀ s, MARFactor len X s ↦ fun j : ℤ ↦ (u (Sum.inl j)).down) :=
      Measurable.of_eval fun j ↦
        measurable_down.comp (measurable_pi_apply (Sum.inl j))
    exact hX.prodMk ((hf.comp hX).add ((measurable_maNoise t i.1).comp hW))
  have hshift (c : ℕ) (hc : c + len ≤ n + 1) :
      (marLaw n μX).map (fun ω (i : Fin len) ↦ marProcess n t f ω ⟨c + i.1, by omega⟩) =
        (Measure.infinitePi (marFam len μX)).map evalBlock := by
    let φ : (ℤ ⊕ Fin len) → (ℤ ⊕ Fin (n + 1)) := fun s ↦
      match s with
      | .inl j => .inl (j + (c : ℤ))
      | .inr i => .inr ⟨c + i.1, by omega⟩
    have hφ_inj : Function.Injective φ := by
      intro s₁ s₂ h
      cases s₁ with
      | inl j₁ =>
        cases s₂ with
        | inl j₂ =>
          simp only [φ, Sum.inl.injEq] at h
          exact congrArg Sum.inl (add_right_cancel h)
        | inr i₂ =>
          simp only [φ, reduceCtorEq] at h
      | inr i₁ =>
        cases s₂ with
        | inl j₂ =>
          simp only [φ, reduceCtorEq] at h
        | inr i₂ =>
          simp only [φ, Sum.inr.injEq, Fin.mk.injEq] at h
          exact congrArg Sum.inr (Fin.ext (by omega))
    let pull : MARSpace n X → (∀ s, MARFactor len X s) := fun ω s ↦
      match s with
      | .inl j => ω (Sum.inl (j + (c : ℤ)))
      | .inr i => ω (Sum.inr ⟨c + i.1, by omega⟩)
    have h_comp :
        (fun ω (i : Fin len) ↦ marProcess n t f ω ⟨c + i.1, by omega⟩) =
          evalBlock ∘ pull := by
      funext ω i
      simp only [Function.comp_apply, marProcess, evalBlock, pull, maNoise, Prod.mk.injEq, true_and]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact congrArg (fun z : ℤ ↦ (ω (Sum.inl z)).down) (by omega)
    have h_meas_shift : Measurable pull :=
      measurable_pi_iff.mpr fun s ↦ by
        cases s with
        | inl j => exact measurable_pi_apply (Sum.inl (j + (c : ℤ)))
        | inr i => exact measurable_pi_apply (Sum.inr (⟨c + i.1, by omega⟩ : Fin (n + 1)))
    rw [h_comp, ← Measure.map_map heval h_meas_shift]
    have h_eq_law : (marLaw n μX).map pull = Measure.infinitePi (marFam len μX) := by
      refine Measure.eq_infinitePi (marFam len μX) fun s tgt htgt ↦ ?_
      classical
      rw [Measure.map_apply h_meas_shift
        (MeasurableSet.pi s.countable_toSet fun x _ ↦ htgt x)]
      let tgt' : ∀ u : ℤ ⊕ Fin (n + 1), Set (MARFactor (n + 1) X u) := fun u ↦
        match u with
        | .inl j => tgt (.inl (j - (c : ℤ)))
        | .inr i => if hi : ∃ i' : Fin len, c + i'.1 = i.1
            then tgt (.inr (Classical.choose hi)) else Set.univ
      have htgt'_meas : ∀ u : ℤ ⊕ Fin (n + 1), MeasurableSet (tgt' u) := by
        intro u
        cases u with
        | inl j => exact htgt (.inl (j - (c : ℤ)))
        | inr i =>
          dsimp only [tgt']
          split_ifs with hi
          · exact htgt (.inr (Classical.choose hi))
          · exact MeasurableSet.univ
      have hpre :
          pull ⁻¹' ((s : Set (ℤ ⊕ Fin len)).pi tgt) =
            ((s.map ⟨φ, hφ_inj⟩ : Finset (ℤ ⊕ Fin (n + 1))) : Set (ℤ ⊕ Fin (n + 1))).pi tgt' := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
          Function.Embedding.coeFn_mk, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        refine forall₂_congr fun x _ ↦ ?_
        cases x with
        | inl j =>
          dsimp only [pull, φ, tgt']
          rw [add_sub_cancel_right]
        | inr i =>
          have hi : ∃ i' : Fin len, c + i'.1 = (⟨c + i.1, by omega⟩ : Fin (n + 1)).1 :=
            ⟨i, rfl⟩
          have hchoose : Classical.choose hi = i := by
            ext
            have hspec := Classical.choose_spec hi
            dsimp only at hspec
            omega
          dsimp only [pull, φ, tgt']
          rw [dite_eq_left hi, hchoose]
      rw [hpre]
      unfold marLaw
      rw [Measure.infinitePi_pi _ fun u _ ↦ htgt'_meas u, Finset.prod_map]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      cases x with
      | inl j =>
        dsimp only [Function.Embedding.coeFn_mk, φ, tgt', marFam]
        rw [add_sub_cancel_right]
      | inr i =>
        have hi : ∃ i' : Fin len, c + i'.1 = (⟨c + i.1, by omega⟩ : Fin (n + 1)).1 :=
          ⟨i, rfl⟩
        have hchoose : Classical.choose hi = i := by
          ext
          have hspec := Classical.choose_spec hi
          dsimp only at hspec
          omega
        dsimp only [Function.Embedding.coeFn_mk, φ, tgt', marFam]
        rw [dite_eq_left hi, hchoose]
    rw [h_eq_law]
  exact (hshift a ha).trans (hshift b hb).symm

/-- For lag `\tau \ge t`, the `\beta`-mixing coefficient of the order-`t` moving-average
regression process vanishes identically. -/
theorem betaMixingCoeff_marProcess_eq_zero (n t τ : ℕ) {X : Type u} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] {f : X → ℝ} (hf : Measurable f) (hτ : t ≤ τ) :
    betaMixingCoeff (marLaw n μX) (marProcess n t f) τ = 0 := by
  have _ := isProbabilityMeasure_marLaw n μX
  have hZ := measurable_marProcess n t hf
  refine le_antisymm ?_ (betaMixingCoeff_nonneg _ _ _)
  rw [betaMixingCoeff_def, Finset.fold_max_le]
  refine ⟨le_rfl, fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk
  rw [dite_eq_left hk]
  have hind_all :
      iIndepFun (fun (s : ℤ ⊕ Fin (n + 1)) (ω : MARSpace n X) ↦ ω s) (marLaw n μX) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  let S : Finset (ℤ ⊕ Fin (n + 1)) :=
    (Finset.Icc ((0 : ℤ) - (t : ℤ)) ((k - 1 : ℕ) : ℤ)).map Function.Embedding.inl ∪
      (Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < k).map Function.Embedding.inr
  let T : Finset (ℤ ⊕ Fin (n + 1)) :=
    (Finset.Icc (((k + τ : ℕ) : ℤ) - (t : ℤ)) ((n : ℕ) : ℤ)).map Function.Embedding.inl ∪
      (Finset.univ.filter fun i : Fin (n + 1) ↦ k + τ ≤ i.1).map Function.Embedding.inr
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro s hs ht
    simp only [S, T, Finset.mem_union, Finset.mem_map, Finset.mem_Icc,
      Function.Embedding.inl_apply, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.inr_apply] at hs ht
    rcases hs with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rcases ht with ⟨j', hj', h_eq⟩ | ⟨i', _, h_eq⟩
      · cases h_eq
        omega
      · cases h_eq
    · rcases ht with ⟨j', _, h_eq⟩ | ⟨i', hi', h_eq⟩
      · cases h_eq
      · cases h_eq
        omega
  have hind_ST := hind_all.indepFun_finset S T hST (fun s ↦ measurable_pi_apply s)
  let si_pref : Fin k → S := fun i ↦ ⟨Sum.inr ⟨i.1, by omega⟩, Finset.mem_union_right _
    (Finset.mem_map.mpr ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)⟩
  let sr_pref : Fin k → {r : ℕ // r ∈ Finset.range (t + 1)} → S := fun i r ↦
    ⟨Sum.inl ((i.1 : ℤ) - (r.1 : ℤ)), Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨(i.1 : ℤ) - (r.1 : ℤ),
        Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp r.2; omega,
          by have := i.2; omega⟩, rfl⟩)⟩
  let g_pref : (∀ s : S, MARFactor (n + 1) X s.1) → (Fin k → X × ℝ) :=
    fun u i ↦
      (u (si_pref i), f (u (si_pref i)) +
        ∑ r ∈ (Finset.range (t + 1)).attach, (u (sr_pref i r)).down)
  let si_suf : Fin (n + 1 - (k + τ)) → T := fun i ↦
    ⟨Sum.inr ⟨k + τ + i.1, by have := i.2; omega⟩, Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨⟨k + τ + i.1, by have := i.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)⟩
  let sr_suf : Fin (n + 1 - (k + τ)) → {r : ℕ // r ∈ Finset.range (t + 1)} → T := fun i r ↦
    ⟨Sum.inl (((k + τ + i.1 : ℕ) : ℤ) - (r.1 : ℤ)), Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨((k + τ + i.1 : ℕ) : ℤ) - (r.1 : ℤ),
        Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp r.2; omega,
          by have := i.2; omega⟩, rfl⟩)⟩
  let g_suf : (∀ s : T, MARFactor (n + 1) X s.1) → (Fin (n + 1 - (k + τ)) → X × ℝ) :=
    fun u i ↦
      (u (si_suf i), f (u (si_suf i)) +
        ∑ r ∈ (Finset.range (t + 1)).attach, (u (sr_suf i r)).down)
  have hg_pref : Measurable g_pref := by
    refine Measurable.of_eval fun i ↦ ?_
    have hX : Measurable (fun u : ∀ s : S, MARFactor (n + 1) X s.1 ↦ u (si_pref i)) :=
      measurable_pi_apply (si_pref i)
    have hE : Measurable (fun u : ∀ s : S, MARFactor (n + 1) X s.1 ↦
        ∑ r ∈ (Finset.range (t + 1)).attach, (u (sr_pref i r)).down) :=
      Finset.measurable_sum _ fun r _ ↦ measurable_down.comp (measurable_pi_apply (sr_pref i r))
    exact hX.prodMk ((hf.comp hX).add hE)
  have hg_suf : Measurable g_suf := by
    refine Measurable.of_eval fun i ↦ ?_
    have hX : Measurable (fun u : ∀ s : T, MARFactor (n + 1) X s.1 ↦ u (si_suf i)) :=
      measurable_pi_apply (si_suf i)
    have hE : Measurable (fun u : ∀ s : T, MARFactor (n + 1) X s.1 ↦
        ∑ r ∈ (Finset.range (t + 1)).attach, (u (sr_suf i r)).down) :=
      Finset.measurable_sum _ fun r _ ↦ measurable_down.comp (measurable_pi_apply (sr_suf i r))
    exact hX.prodMk ((hf.comp hX).add hE)
  have hpref_eq :
      prefixBlock (marProcess n t f) k (by omega) =
        g_pref ∘ (fun (ω : MARSpace n X) (s : S) ↦ ω s.1) := by
    funext ω i
    exact Prod.ext rfl (congrArg (f (ω (Sum.inr ⟨i.1, by omega⟩)) + ·) (Finset.sum_attach _ _).symm)
  have hsuf_eq :
      suffixBlock (marProcess n t f) k τ (by omega) =
        g_suf ∘ (fun (ω : MARSpace n X) (s : T) ↦ ω s.1) := by
    funext ω i
    exact Prod.ext rfl
      (congrArg (f (ω (Sum.inr ⟨k + τ + i.1, by have := i.2; omega⟩)) + ·)
        (Finset.sum_attach _ _).symm)
  have hind_blocks :
      IndepFun (prefixBlock (marProcess n t f) k (by omega))
        (suffixBlock (marProcess n t f) k τ (by omega)) (marLaw n μX) := by
    rw [hpref_eq, hsuf_eq]
    exact hind_ST.comp hg_pref hg_suf
  have hprod_eq := hind_blocks.map_prod_eq_prod_map_map
    (measurable_prefixBlock hZ k (by omega)).aemeasurable
    (measurable_suffixBlock hZ k τ (by omega)).aemeasurable
  rw [hprod_eq, probTvDist_self]

/-- Coverage guarantee for the moving-average regression model `\mathsf{MA}(t; \mathbf{1})`
(`\eqref{eq:MAR}`, `main1.tex` line 141): for `t \le n` and `\alpha \ge 0`, pretrained conformal
prediction with the absolute residual score `s(x, y) = |y - f(x)|` achieves coverage at least
`1 - \alpha - \frac{t}{n + 1}`. -/
theorem marProcess_coverage_lower (n t : ℕ) (ht : t ≤ n) {X : Type u} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] {f : X → ℝ} (hf : Measurable f)
    {α : ℝ} (hα : 0 ≤ α) :
    1 - α - (t : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
      (marLaw n μX).real {ω : MARSpace n X |
        (marProcess n t f ω ⟨n, by omega⟩).2 ∈
          memorylessConformalSet (absResidualScore f)
            (fun i : Fin n ↦ marProcess n t f ω ⟨i.1, by omega⟩) α
            (marProcess n t f ω ⟨n, by omega⟩).1} := by
  have _ := isProbabilityMeasure_marLaw n μX
  have hstat := isStationaryTimeSeries_marProcess n t μX hf
  have hs := measurable_absResidualScore hf
  have hcov := pretrainedConformal_coverage_lower_betaMixing (n := n) (L := 0) (marLaw n μX)
    (marProcess n t f) hstat (memorylessScore (absResidualScore f))
    (hs.comp measurable_fst) (by omega) hα
  have h_set_eq :
      {ω : MARSpace n X |
        (marProcess n t f ω ⟨n, by omega⟩).2 ∈
          memorylessConformalSet (absResidualScore f)
            (fun i : Fin n ↦ marProcess n t f ω ⟨i.1, by omega⟩) α
            (marProcess n t f ω ⟨n, by omega⟩).1} =
      {ω : MARSpace n X |
        (marProcess n t f ω ⟨n, by omega⟩).2 ∈
          pretrainedConformalSet (Nat.zero_le n) (memorylessScore (absResidualScore f))
            (fun i : Fin n ↦ marProcess n t f ω ⟨i.1, by omega⟩) α
            (marProcess n t f ω ⟨n, by omega⟩).1} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, memorylessConformalSet_eq_pretrainedConformalSet]
    rfl
  rw [h_set_eq]
  have hinf := Finset.inf'_le (f := fun τ : Fin (n - 2 * 0 + 1) ↦
    ((τ.1 + 0 : ℕ) : ℝ) / ((n - 0 + 1 : ℕ) : ℝ) +
      2 * betaMixingCoeff (marLaw n μX) (marProcess n t f) τ.1)
    (Finset.mem_univ (⟨t, by omega⟩ : Fin (n - 2 * 0 + 1)))
  dsimp only at hinf
  rw [betaMixingCoeff_marProcess_eq_zero n t t μX hf le_rfl] at hinf
  have ht_eq : ((t + 0 : ℕ) : ℝ) / ((n - 0 + 1 : ℕ) : ℝ) + 2 * 0 =
      (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by simp
  rw [ht_eq] at hinf
  linarith

private lemma measure_eq_zero_of_indepFun_nullSingleton {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableEq α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → α}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    (hnull : NullSingletonClass (μ.map X)) :
    μ {ω : Ω | X ω = Y ω} = 0 := by
  let diag : Set (α × α) := {p | p.1 = p.2}
  have hdiag : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {ω : Ω | X ω = Y ω} = (fun ω ↦ (X ω, Y ω)) ⁻¹' diag := rfl
  rw [hpre, ← Measure.map_apply (hX.prodMk hY) hdiag,
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    Measure.prod_apply_symm hdiag]
  have hsec : ∀ y : α, (μ.map X) ((fun x ↦ (x, y)) ⁻¹' diag) = 0 := by
    intro y
    have heq : ((fun x ↦ (x, y)) ⁻¹' diag) = ({y} : Set α) := by ext x; simp [diag]
    rw [heq, measure_singleton]
  simp_rw [hsec]
  simp

/-- Almost-sure score distinctness for the moving-average regression process: the sequence of
absolute residual scores `i \mapsto |Y_i - f(X_i)|` is injective almost surely under
`marLaw n \mu_X`, verifying that the distinct-score hypothesis holds on continuous time series. -/
theorem marProcess_scores_ae_injective (n t : ℕ) {X : Type u} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] {f : X → ℝ} :
    ∀ᵐ ω ∂(marLaw n μX),
      Function.Injective (fun i : Fin (n + 1) ↦ absResidualScore f (marProcess n t f ω i)) := by
  have _ := isProbabilityMeasure_marLaw n μX
  have hind_all :
      iIndepFun (fun (s : ℤ ⊕ Fin (n + 1)) (ω : MARSpace n X) ↦ ω s) (marLaw n μX) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have h_abs_eq :
      ∀ (ω : MARSpace n X) (i : Fin (n + 1)),
        absResidualScore f (marProcess n t f ω i) =
          |maNoise t (fun j ↦ (ω (Sum.inl j)).down) i.1| := by
    intro ω i
    simp [absResidualScore, marProcess]
  have hpair_null :
      ∀ (i j : Fin (n + 1)), i < j →
        (marLaw n μX) {ω : MARSpace n X |
          absResidualScore f (marProcess n t f ω i) =
            absResidualScore f (marProcess n t f ω j)} = 0 := by
    intro i j hij
    let S : Finset (ℤ ⊕ Fin (n + 1)) :=
      (Finset.Icc ((0 : ℤ) - (t : ℤ)) ((j.1 : ℤ) - 1)).map Function.Embedding.inl
    let T : Finset (ℤ ⊕ Fin (n + 1)) := {Sum.inl (j.1 : ℤ)}
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro s hs ht
      simp only [S, T, Finset.mem_map, Finset.mem_Icc, Function.Embedding.inl_apply,
        Finset.mem_singleton] at hs ht
      rcases hs with ⟨r, hr, rfl⟩
      cases ht
      omega
    have hind_ST := hind_all.indepFun_finset S T hST (fun s ↦ measurable_pi_apply s)
    let lead : MARSpace n X → ℝ := fun ω ↦ (ω (Sum.inl (j.1 : ℤ))).down
    let rest_j : MARSpace n X → ℝ := fun ω ↦
      ∑ r ∈ Finset.Icc 1 t, (ω (Sum.inl ((j.1 : ℤ) - (r : ℤ)))).down
    let score_i : MARSpace n X → ℝ := fun ω ↦
      |∑ r ∈ Finset.range (t + 1), (ω (Sum.inl ((i.1 : ℤ) - (r : ℤ)))).down|
    let gT : (∀ s : T, MARFactor (n + 1) X s.1) → ℝ :=
      fun u ↦ (u ⟨Sum.inl (j.1 : ℤ), Finset.mem_singleton_self _⟩).down
    have hgT : Measurable gT := measurable_down.comp (measurable_pi_apply _)
    have hlead_eq : lead = gT ∘ (fun (ω : MARSpace n X) (s : T) ↦ ω s.1) := rfl
    let s_j : {r : ℕ // r ∈ Finset.Icc 1 t} → S := fun r ↦
      ⟨Sum.inl ((j.1 : ℤ) - (r.1 : ℤ)), Finset.mem_map.mpr
        ⟨(j.1 : ℤ) - (r.1 : ℤ),
          Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp r.2; omega,
            by have := Finset.mem_Icc.mp r.2; omega⟩, rfl⟩⟩
    let s_i : {r : ℕ // r ∈ Finset.range (t + 1)} → S := fun r ↦
      ⟨Sum.inl ((i.1 : ℤ) - (r.1 : ℤ)), Finset.mem_map.mpr
        ⟨(i.1 : ℤ) - (r.1 : ℤ),
          Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp r.2; omega,
            by have := Fin.isLt i; have := Fin.isLt j; omega⟩, rfl⟩⟩
    let gS : (∀ s : S, MARFactor (n + 1) X s.1) → ℝ × ℝ := fun u ↦
      (∑ r ∈ (Finset.Icc 1 t).attach, (u (s_j r)).down,
       |∑ r ∈ (Finset.range (t + 1)).attach, (u (s_i r)).down|)
    have hgS : Measurable gS := by
      refine Measurable.prodMk ?_ ?_
      · exact Finset.measurable_sum _ fun r _ ↦ measurable_down.comp (measurable_pi_apply (s_j r))
      · exact continuous_abs.measurable.comp
          (Finset.measurable_sum _ fun r _ ↦ measurable_down.comp (measurable_pi_apply (s_i r)))
    have hS_eq : (fun ω ↦ (rest_j ω, score_i ω)) =
        gS ∘ (fun (ω : MARSpace n X) (s : S) ↦ ω s.1) := by
      funext ω
      dsimp only [Function.comp_apply, rest_j, score_i, gS, s_j, s_i]
      congr 1
      · exact (Finset.sum_attach (Finset.Icc 1 t)
          (fun r ↦ (ω (Sum.inl ((j.1 : ℤ) - (r : ℤ)))).down)).symm
      · exact congrArg abs (Finset.sum_attach (Finset.range (t + 1))
          (fun r ↦ (ω (Sum.inl ((i.1 : ℤ) - (r : ℤ)))).down)).symm
    have hind_lead : IndepFun lead (fun ω ↦ (rest_j ω, score_i ω)) (marLaw n μX) := by
      rw [hlead_eq, hS_eq]
      exact hind_ST.symm.comp hgT hgS
    have hlead_meas : Measurable lead :=
      measurable_down.comp (measurable_pi_apply (Sum.inl (j.1 : ℤ)))
    have hrest_meas : Measurable rest_j :=
      Finset.measurable_sum _ fun r _ ↦ measurable_down.comp (measurable_pi_apply _)
    have hscore_meas : Measurable score_i :=
      continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun r _ ↦ measurable_down.comp (measurable_pi_apply _))
    have hlead_law : (marLaw n μX).map lead = gaussianReal 0 1 := by
      have hcomp : lead = ULift.down ∘ (fun ω : MARSpace n X ↦ ω (Sum.inl (j.1 : ℤ))) := rfl
      rw [hcomp, ← Measure.map_map measurable_down (measurable_pi_apply _)]
      unfold marLaw
      rw [Measure.infinitePi_map_eval (μ := marFam (n + 1) μX) (Sum.inl (j.1 : ℤ))]
      simp only [marFam, Measure.map_map measurable_down measurable_up]
      have hid : (ULift.down ∘ ULift.up : ℝ → ℝ) = id := rfl
      rw [hid, Measure.map_id]
    have hnull : NullSingletonClass ((marLaw n μX).map lead) := by
      rw [hlead_law]
      exact nullSingletonClass_gaussianReal one_ne_zero
    have h_decomp :
        ∀ ω : MARSpace n X, maNoise t (fun m ↦ (ω (Sum.inl m)).down) j.1 = lead ω + rest_j ω := by
      intro ω
      dsimp only [maNoise, lead, rest_j]
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico (Nat.succ_pos t),
        Finset.sum_insert (by simp), Nat.cast_zero, sub_zero]
      congr 2
    have hsub :
        {ω : MARSpace n X |
          absResidualScore f (marProcess n t f ω i) =
            absResidualScore f (marProcess n t f ω j)} ⊆
        {ω : MARSpace n X | lead ω = score_i ω - rest_j ω} ∪
          {ω : MARSpace n X | lead ω = -score_i ω - rest_j ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, h_abs_eq, h_decomp] at hω
      change score_i ω = |lead ω + rest_j ω| at hω
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      rcases abs_cases (lead ω + rest_j ω) with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have h1 : (marLaw n μX) {ω : MARSpace n X | lead ω = score_i ω - rest_j ω} = 0 := by
      refine measure_eq_zero_of_indepFun_nullSingleton hlead_meas (hscore_meas.sub hrest_meas)
        ?_ hnull
      exact hind_lead.comp measurable_id (measurable_snd.sub measurable_fst)
    have h2 : (marLaw n μX) {ω : MARSpace n X | lead ω = -score_i ω - rest_j ω} = 0 := by
      refine measure_eq_zero_of_indepFun_nullSingleton hlead_meas
        (hscore_meas.neg.sub hrest_meas) ?_ hnull
      exact hind_lead.comp measurable_id (measurable_snd.neg.sub measurable_fst)
    exact measure_mono_null hsub (measure_union_null h1 h2)
  have hbad_null :
      (marLaw n μX) (⋃ (p ∈ (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2)),
        {ω : MARSpace n X |
          absResidualScore f (marProcess n t f ω p.1) =
            absResidualScore f (marProcess n t f ω p.2)}) = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun p hp ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hpair_null p.1 p.2 hp
  rw [ae_iff]
  refine measure_mono_null ?_ hbad_null
  intro ω hω
  simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hω
  rcases hω with ⟨i, j, heq, hne⟩
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact ⟨(i, j), hlt, heq⟩
  · exact absurd rfl hne
  · exact ⟨(j, i), hgt, heq.symm⟩

/-- Coverage upper bound witness for the moving-average regression model
`\mathsf{MA}(t; \mathbf{1})` (`Theorem 3`, `\label{thm:coverage_upperbd}`): for `t \le n` and
`\alpha \le 1`, almost-sure score distinctness yields the upper bound
`\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1})\} \le`
`\frac{\lceil (1 - \alpha)(n + 1) \rceil_+}{n + 1} + \frac{t}{n + 1}`. -/
theorem marProcess_coverage_upper (n t : ℕ) (ht : t ≤ n) {X : Type u} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] {f : X → ℝ} (hf : Measurable f)
    {α : ℝ} (hα : α ≤ 1) :
    (marLaw n μX).real {ω : MARSpace n X |
      (marProcess n t f ω ⟨n, by omega⟩).2 ∈
        memorylessConformalSet (absResidualScore f)
          (fun i : Fin n ↦ marProcess n t f ω ⟨i.1, by omega⟩) α
          (marProcess n t f ω ⟨n, by omega⟩).1} ≤
    (Nat.ceil ((1 - α) * ((n + 1 : ℕ) : ℝ)) : ℝ) / ((n + 1 : ℕ) : ℝ) +
      (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have _ := isProbabilityMeasure_marLaw n μX
  have hstat := isStationaryTimeSeries_marProcess n t μX hf
  have hs := measurable_absResidualScore hf
  have h_distinct :
      ∀ᵐ ω ∂(marLaw n μX),
        Function.Injective
          (lagScores (memorylessScore (absResidualScore f))
            (marProcess n t f ω ∘ Fin.cast (by omega : (n - 0 + 1) + 0 = n + 1))) := by
    refine (marProcess_scores_ae_injective n t μX (f := f)).mono fun ω hω i j hij ↦ ?_
    simp only [lagScores_apply, memorylessScore_apply, Function.comp_apply, Fin.cast_mk] at hij
    exact Fin.ext (Fin.mk.inj (hω hij))
  have hup := pretrainedConformal_coverage_upper (n := n) (L := 0) (marLaw n μX)
    (marProcess n t f) hstat.1 (memorylessScore (absResidualScore f))
    (hs.comp measurable_fst) (Nat.zero_le n) hα h_distinct
  dsimp only at hup
  have h_set_eq :
      {ω : MARSpace n X |
        (marProcess n t f ω ⟨n, by omega⟩).2 ∈
          memorylessConformalSet (absResidualScore f)
            (fun i : Fin n ↦ marProcess n t f ω ⟨i.1, by omega⟩) α
            (marProcess n t f ω ⟨n, by omega⟩).1} =
      {ω : MARSpace n X |
        (marProcess n t f ω ⟨n, by omega⟩).2 ∈
          pretrainedConformalSet (Nat.zero_le n) (memorylessScore (absResidualScore f))
            (fun i : Fin n ↦ marProcess n t f ω ⟨i.1, by omega⟩) α
            (marProcess n t f ω ⟨n, by omega⟩).1} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, memorylessConformalSet_eq_pretrainedConformalSet]
    rfl
  rw [h_set_eq]
  have hinf := Finset.inf'_le (f := fun τ : Fin (n - 0 + 1) ↦
    (τ.1 : ℝ) / ((n - 0 + 1 : ℕ) : ℝ) +
      avgSwitchCoeff (m := n - 0 + 1) (marLaw n μX)
        (fun ω ↦ lagScores (memorylessScore (absResidualScore f))
          (marProcess n t f ω ∘ Fin.cast (by omega))) τ.1 (by omega))
    (Finset.mem_univ (⟨t, by omega⟩ : Fin (n - 0 + 1)))
  dsimp only at hinf
  have havg_le :
      avgSwitchCoeff (m := n - 0 + 1) (marLaw n μX)
        (fun ω ↦ lagScores (memorylessScore (absResidualScore f))
          (marProcess n t f ω ∘ Fin.cast (by omega))) t (by omega) ≤ 0 := by
    refine (avgSwitchCoeff_lagScores_le_sum (marLaw n μX) (marProcess n t f) hstat.1
      (memorylessScore (absResidualScore f)) (hs.comp measurable_fst) (Nat.zero_le n) t
      (Nat.zero_le t) (by omega)).trans ?_
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    refine Finset.sum_nonpos fun k _ ↦ ?_
    by_cases hk_le : (k.1 + 1) + 0 ≤ n - (t - 0)
    · have hbm := switchCoeff_le_two_mul_betaMixing (marLaw n μX) (marProcess n t f) hstat
        ((k.1 + 1) + 0) (t - 0) (by omega) hk_le (by omega)
      rw [betaMixingCoeff_marProcess_eq_zero n t (t - 0) μX hf (by omega)] at hbm
      linarith
    · rw [switchCoeff_eq_zero_of_gt_sub (marLaw n μX) (marProcess n t f) hstat
        ((k.1 + 1) + 0) (t - 0) (by omega) (by omega) (by omega) (by omega)]
  have hcast : ((n - 0 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
  rw [hcast] at hup hinf
  linarith

/-- Specialization of Corollary 1 (`main1.tex` line 337) when `\beta(0) = 0` (in particular for
iid time series) with general memory `L \ge 0` and `2L \le n`: pretrained conformal prediction
achieves coverage at least `1 - \alpha - \frac{L}{n - L + 1}`. -/
theorem pretrainedConformal_coverage_lower_of_betaMixing_zero {n L : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → X × Y) (hstat : IsStationaryTimeSeries μ Z)
    (hbeta0 : betaMixingCoeff μ Z 0 = 0)
    (s : (X × Y) × (Fin L → X × Y) → ℝ) (hs : Measurable s)
    (h2L : 2 * L ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    1 - α - (L : ℝ) / ((n - L + 1 : ℕ) : ℝ) ≤
      μ.real {ω : Ω |
        (Z ω ⟨n, by omega⟩).2 ∈
          pretrainedConformalSet (by omega : L ≤ n) s (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
            (Z ω ⟨n, by omega⟩).1} := by
  have hcov := pretrainedConformal_coverage_lower_betaMixing μ Z hstat s hs h2L hα
  have hinf := Finset.inf'_le (f := fun τ : Fin (n - 2 * L + 1) ↦
    ((τ.1 + L : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) + 2 * betaMixingCoeff μ Z τ.1)
    (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - 2 * L + 1)))
  dsimp only at hinf
  rw [hbeta0] at hinf
  simp only [zero_add, mul_zero, add_zero] at hinf
  linarith

/-- Intended-domain witness for split conformal prediction (`\label{thm:coverage_split}` and
`\label{cor:coverage_split}`): on iid bivariate standard Gaussian observations `(X_i, Y_i)_{i \in
\mathrm{Fin}(n_0 + n_1 + 1)}` with `n_0 \ge 1`, `n_1 \ge 2L`, and a data-dependent lag-`L`
residual score trained on the first `n_0` samples, the split conformal prediction set achieves
coverage at least `1 - \alpha - \frac{L}{n_1 - L + 1}`. -/
theorem splitConformal_gaussian_witness (n₀ n₁ L : ℕ) (hn₀ : 1 ≤ n₀) (h2L : 2 * L ≤ n₁)
    {α : ℝ} (hα : 0 ≤ α) :
    let P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let μ : Measure (Fin ((n₀ + n₁) + 1) → ℝ × ℝ) := Measure.pi (fun _ ↦ P₀)
    let A : (Fin n₀ → ℝ × ℝ) → (ℝ × ℝ) × (Fin L → ℝ × ℝ) → ℝ := fun z_tr p ↦
      |p.1.2 - ((1 / (n₀ : ℝ)) * ∑ r : Fin n₀, (z_tr r).2) -
        (if h : 0 < L then (p.2 ⟨0, h⟩).2 else 0)|
    Measurable (Function.uncurry A) ∧
    IsStationaryTimeSeries μ id ∧
    1 - α - (L : ℝ) / ((n₁ - L + 1 : ℕ) : ℝ) ≤
      μ.real {ω : Fin ((n₀ + n₁) + 1) → ℝ × ℝ |
        (ω ⟨n₀ + n₁, by omega⟩).2 ∈
          splitConformalSet (by omega : L ≤ n₁) A
            (fun i : Fin (n₀ + n₁) ↦ ω ⟨i.1, by omega⟩) α
            (ω ⟨n₀ + n₁, by omega⟩).1} := by
  intro P₀ μ A
  have _ : IsProbabilityMeasure P₀ := Measure.prod.instIsProbabilityMeasure _ _
  have _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hA : Measurable (Function.uncurry A) := by
    dsimp only [A, Function.uncurry_def]
    have h1 : Measurable (fun q : (Fin n₀ → ℝ × ℝ) × ((ℝ × ℝ) × (Fin L → ℝ × ℝ)) ↦ q.2.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_snd)
    have h2 : Measurable (fun q : (Fin n₀ → ℝ × ℝ) × ((ℝ × ℝ) × (Fin L → ℝ × ℝ)) ↦
        (1 / (n₀ : ℝ)) * ∑ r : Fin n₀, (q.1 r).2) :=
      (Finset.measurable_sum _ fun r _ ↦
        measurable_snd.comp ((measurable_pi_apply r).comp measurable_fst)).const_mul _
    have h3 : Measurable (fun q : (Fin n₀ → ℝ × ℝ) × ((ℝ × ℝ) × (Fin L → ℝ × ℝ)) ↦
        if h : 0 < L then (q.2.2 ⟨0, h⟩).2 else 0) := by
      split_ifs with hL
      · exact measurable_snd.comp ((measurable_pi_apply (⟨0, hL⟩ : Fin L)).comp
          (measurable_snd.comp measurable_snd))
      · exact measurable_const
    exact continuous_abs.measurable.comp ((h1.sub h2).sub h3)
  have hind_all :
      iIndepFun (fun (i : Fin ((n₀ + n₁) + 1)) (ω : Fin ((n₀ + n₁) + 1) → ℝ × ℝ) ↦ ω i) μ :=
    iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hstat : IsStationaryTimeSeries μ id := by
    refine ⟨measurable_id, fun len a b ha hb ↦ ?_⟩
    have hmap_len (c : ℕ) (hc : c + len ≤ (n₀ + n₁) + 1) :
        μ.map (fun (ω : Fin ((n₀ + n₁) + 1) → ℝ × ℝ) (i : Fin len) ↦ ω ⟨c + i.1, by omega⟩) =
          Measure.pi (fun _ : Fin len ↦ P₀) := by
      have hinj :
          Function.Injective (fun i : Fin len ↦ (⟨c + i.1, by omega⟩ : Fin ((n₀ + n₁) + 1))) := by
        intro i j hij; ext; have := Fin.mk.inj hij; omega
      have hind_sub := hind_all.precomp hinj
      rw [hind_sub.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply _).aemeasurable)]
      congr 1
      funext i
      exact (measurePreserving_eval (fun _ ↦ P₀) _).map_eq
    dsimp only [id_eq]
    rw [hmap_len a ha, hmap_len b hb]
  have hbeta0 : betaMixingCoeff μ id 0 = 0 := by
    refine le_antisymm ?_ (betaMixingCoeff_nonneg _ _ _)
    rw [betaMixingCoeff_def, Finset.fold_max_le]
    refine ⟨le_rfl, fun k hk ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    rw [dite_eq_left hk]
    let S : Finset (Fin ((n₀ + n₁) + 1)) :=
      Finset.univ.filter fun i : Fin ((n₀ + n₁) + 1) ↦ i.1 < k
    let T : Finset (Fin ((n₀ + n₁) + 1)) :=
      Finset.univ.filter fun i : Fin ((n₀ + n₁) + 1) ↦ k + 0 ≤ i.1
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hind_ST := hind_all.indepFun_finset S T hST (fun i ↦ measurable_pi_apply i)
    let gp : (∀ i : S, ℝ × ℝ) → (Fin k → ℝ × ℝ) :=
      fun u i ↦ u ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
    let gs : (∀ i : T, ℝ × ℝ) → (Fin ((n₀ + n₁) + 1 - (k + 0)) → ℝ × ℝ) :=
      fun u i ↦ u ⟨⟨k + 0 + i.1, by have := i.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    have hgp : Measurable gp := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hgs : Measurable gs := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hind_blocks :
        IndepFun (prefixBlock id k (by omega)) (suffixBlock id k 0 (by omega)) μ :=
      hind_ST.comp hgp hgs
    rw [hind_blocks.map_prod_eq_prod_map_map
      (measurable_prefixBlock measurable_id k (by omega)).aemeasurable
      (measurable_suffixBlock measurable_id k 0 (by omega)).aemeasurable, probTvDist_self]
  refine ⟨hA, hstat, ?_⟩
  have hcov := splitConformal_coverage_lower_betaMixing μ id hstat A hA h2L hα
  dsimp only [id_eq] at hcov
  let validPairs2 :=
    (Finset.univ : Finset (Fin (n₁ - 2 * L + 1) × Fin (n₁ - 2 * L + 1))).filter
      (fun p ↦ p.1.1 + p.2.1 ≤ n₁ - 2 * L)
  have hmem0 : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ validPairs2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hinf := Finset.inf'_le (f := fun p : Fin (n₁ - 2 * L + 1) × Fin (n₁ - 2 * L + 1) ↦
    ((p.1.1 : ℝ) + α * (p.2.1 : ℝ) + (L : ℝ)) / ((n₁ - p.2.1 - L + 1 : ℕ) : ℝ) +
      2 * betaMixingCoeff μ id p.1.1 + 2 * betaMixingCoeff μ id p.2.1) hmem0
  dsimp only [validPairs2] at hinf
  rw [hbeta0] at hinf
  simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, Nat.sub_zero] at hinf
  linarith

end Examples

end Papers.arxiv_2510_02471
