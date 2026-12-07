module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Westphal, Stephen Hailes, Mirco
   Musolesi, "A Generalized Information Bottleneck Theory of Deep Learning", arXiv:2509.26327
   (v3), https://arxiv.org/abs/2509.26327v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2509_26327.Defs

import PaperLib.InformationTheory.Entropy.AdditiveGaussianNoise
import PaperLib.InformationTheory.KullbackLeibler.SelfMutualInfo

/-!
# GIB in the Infinite-Information Regime (Theorem 3)

This module formalizes Theorem 3 and the surrounding analysis of infinities in the Generalized
Information Bottleneck objective (Appendix D, lines 413–477) from:
Charles Westphal, Stephen Hailes, and Mirco Musolesi,
*A Generalized Information Bottleneck Theory of Deep Learning*, `arXiv:2509.26327v3` (2026).

## Main declarations

- `gibObjectiveEReal_eq_top_of_infinite_mi`: **Theorem 3** (Appendix D, lines 419–449):
  when $I(Z; Y) = \infty$, $\beta \in (0, \infty]$, $N = n + 1 \ge 1$, and
  $\frac{1}{N} \sum_{i=1}^N (I(\mathcal{X}^{-i}; Q) + I(X^i; Q)) < \infty$,
  the GIB functional equals $+\infty$ in $\overline{\mathbb{R}}$.
- `gibObjectiveEReal_eq_bot_of_infinite_feature_mi`: **Indeterminate $\infty - \infty$ regime**
  (Appendix D, lines 464–473): when $I(Z; Y) = \infty$, $\beta \in (0, \infty)$, and some
  feature $X^i$ or complement $\mathcal{X}^{-i}$ has infinite mutual information with $Q$,
  the GIB functional takes the indeterminate form $\infty - \infty = \bot$ in
  $\overline{\mathbb{R}}$.
- `exists_gaussian_infinite_gib_witness`: non-degenerate $2$-feature continuous Gaussian model
  $P = \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ with $Y = Z = Q = X^0 + X^1 \sim
  \mathcal{N}(0, 2)$, where $I(Z; Y) = \infty$ while $I(X^i; Q) = I(\mathcal{X}^{-i}; Q) =
  \frac{1}{2} \log 2 \in (0, \infty)$, yielding $\mathcal{L}_{\mathrm{GIB}} = +\infty$.
- `exists_gaussian_indeterminate_gib_witness`: non-degenerate $2$-feature continuous Gaussian
  model $P = \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ with single-feature sufficiency
  $Y = Z = Q = X^0$, where $I(X^0; Q) = \infty$ and $I(X^1; Q) = 0$, yielding
  $\mathcal{L}_{\mathrm{GIB}} = \infty - \infty = \bot$.

## Source correspondence

- `main_paper2.tex` lines 419–449 (Appendix D, Theorem 3):
  `gibObjectiveEReal_eq_top_of_infinite_mi`.
- `main_paper2.tex` lines 452–477 (Appendix D, Interpretation of Infinities in GIB):
  `gibObjectiveEReal_eq_bot_of_infinite_feature_mi`, `exists_gaussian_infinite_gib_witness`,
  `exists_gaussian_indeterminate_gib_witness`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2509_26327

open MeasureTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

section InfiniteGIB

variable {Ω η ζ κ : Type*} [MeasurableSpace Ω] [MeasurableSpace η] [MeasurableSpace ζ]
  [MeasurableSpace κ]

/-- **Theorem 3** (Appendix D, lines 419–449):
if the representation $Z$ achieves infinite mutual information $I(Z; Y) = \infty$ with the target
$Y$, $\beta \in (0, \infty]$, and no individual feature $X^i$ or complement $\mathcal{X}^{-i}$
has infinite mutual information with the PMI variable $Q$, i.e.,
$$\frac{1}{N} \sum_{i=1}^N \left(I(\mathcal{X}^{-i}; Q) + I(X^i; Q)\right) < \infty,$$
then $\mathcal{L}_{\mathrm{GIB}} = \infty$ in the extended real line $\overline{\mathbb{R}}$. -/
theorem gibObjectiveEReal_eq_top_of_infinite_mi
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ) (P : Measure Ω)
    {β : ℝ≥0∞} (hβ0 : β ≠ 0)
    (hZY : mutualInfoRV Z Y P = ⊤)
    (hpen : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) *
      ∑ i : Fin (n + 1),
        (mutualInfoRV (fun ω ↦ Fin.removeNth i (fun j ↦ X j ω)) Q P +
          mutualInfoRV (X i) Q P) < ⊤) :
    gibObjectiveEReal X Z Y Q P β = ⊤ := by
  have hinvN0 : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1))
  have hrem_eq : ∀ i : Fin (n + 1),
      (fun ω ↦ Fin.removeNth i (fun j ↦ X j ω)) = fun ω j ↦ X (i.succAbove j) ω :=
    fun _ ↦ rfl
  simp_rw [hrem_eq] at hpen
  have hS_ne_top : (∑ i : Fin (n + 1),
      (mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P +
        mutualInfoRV (X i) Q P)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hinvN0] at hpen
    exact lt_irrefl ⊤ hpen
  have hterm : ∀ i : Fin (n + 1),
      mutualInfoRV (fun ω j ↦ X (i.succAbove j) ω) Q P + mutualInfoRV (X i) Q P ≠ ⊤ := by
    intro i
    have hle := Finset.single_le_sum
      (f := fun k : Fin (n + 1) ↦
        mutualInfoRV (fun ω j ↦ X (k.succAbove j) ω) Q P + mutualInfoRV (X k) Q P)
      (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    exact ne_top_of_le_ne_top hS_ne_top hle
  exact PaperLib.InformationTheory.gibObjectiveEReal_eq_top_of_infinite_mi hβ0 hZY
    (fun i ↦ (ENNReal.add_ne_top.mp (hterm i)).1)
    (fun i ↦ (ENNReal.add_ne_top.mp (hterm i)).2)

/-- **Indeterminate $\infty - \infty$ regime in GIB** (Appendix D, lines 464–473):
when $I(Z; Y) = \infty$, $\beta \in (0, \infty)$, and some individual feature $X^i$ or its
complement $\mathcal{X}^{-i}$ satisfies $I(X^i; Q) = \infty$ or $I(\mathcal{X}^{-i}; Q) = \infty$,
both the prediction term and the complexity penalty equal $\infty$, so the GIB objective takes the
indeterminate form $\infty - \infty = \bot$ in $\overline{\mathbb{R}}$. -/
theorem gibObjectiveEReal_eq_bot_of_infinite_feature_mi
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin (n + 1), Ω → α i) (Z : Ω → ζ) (Y : Ω → η) (Q : Ω → κ) (P : Measure Ω)
    {β : ℝ≥0∞} (hβtop : β ≠ ⊤)
    (hZY : mutualInfoRV Z Y P = ⊤)
    (hinf : ∃ i : Fin (n + 1),
      mutualInfoRV (fun ω ↦ Fin.removeNth i (fun j ↦ X j ω)) Q P = ⊤ ∨
        mutualInfoRV (X i) Q P = ⊤) :
    (mutualInfoRV Z Y P : EReal) = ⊤ ∧
      ((((2 * β * (n + 1 : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) * ∑ i : Fin (n + 1),
        ((mutualInfoRV (fun ω ↦ Fin.removeNth i (fun j ↦ X j ω)) Q P : EReal) +
          (mutualInfoRV (X i) Q P : EReal))) = ⊤ ∧
      gibObjectiveEReal X Z Y Q P β = ⊥ := by
  have htop1 : (mutualInfoRV Z Y P : EReal) = ⊤ := by
    rw [hZY, EReal.coe_ennreal_top]
  rcases hinf with ⟨i, hi⟩
  have hbot : gibObjectiveEReal X Z Y Q P β = ⊥ :=
    PaperLib.InformationTheory.gibObjectiveEReal_eq_bot_of_infinite_feature_mi hβtop i hi.symm
  have htop2 :
      ((((2 * β * (n + 1 : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) * ∑ i : Fin (n + 1),
        ((mutualInfoRV (fun ω ↦ Fin.removeNth i (fun j ↦ X j ω)) Q P : EReal) +
          (mutualInfoRV (X i) Q P : EReal))) = ⊤ := by
    set p : EReal := (((2 * β * (n + 1 : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) * ∑ i : Fin (n + 1),
      ((mutualInfoRV (fun ω ↦ Fin.removeNth i (fun j ↦ X j ω)) Q P : EReal) +
        (mutualInfoRV (X i) Q P : EReal))
    have hsub : (⊤ : EReal) - p = ⊥ := by
      have hbot' := hbot
      rw [gibObjectiveEReal_def, htop1] at hbot'
      exact hbot'
    by_cases hp : p = ⊤
    · exact hp
    · have hp_bot : p ≠ ⊥ := by
        have hnn : 0 ≤ p := mul_nonneg (EReal.coe_ennreal_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦
            add_nonneg (EReal.coe_ennreal_nonneg _) (EReal.coe_ennreal_nonneg _))
        exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn)
      generalize hq : p = q at hsub hp hp_bot
      lift q to ℝ using ⟨hp, hp_bot⟩
      rw [EReal.top_sub_coe] at hsub
      exact absurd hsub (by simp)
  exact ⟨htop1, htop2, hbot⟩

/-- **Joint non-vacuity witness for Theorem 3 (perfect synergy infinite regime)**
(Appendix D, lines 419–463):
on the $2$-feature independent standard Gaussian space
$P = \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ with $X^0(p) = p_1$, $X^1(p) = p_2$, and
$Y = Z = Q = X^0 + X^1 \sim \mathcal{N}(0, 2)$, the full representation achieves
$I(Z; Y) = \infty$ while every individual coordinate and leave-one-out complement satisfies
$I(X^i; Q) = I(\mathcal{X}^{-i}; Q) = \frac{1}{2} \log 2 \in (0, \infty)$, yielding
$\mathcal{L}_{\mathrm{GIB}} = \infty$. -/
theorem exists_gaussian_infinite_gib_witness :
    let P : Measure (ℝ × ℝ) :=
      (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)
    let X : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.1 else p.2
    let Y : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    mutualInfoRV Y Y P = ⊤ ∧
      (∀ i : Fin 2, 0 < mutualInfoRV (X i) Y P ∧ mutualInfoRV (X i) Y P < ⊤) ∧
      (((1 + 1 : ℕ) : ℝ≥0∞)⁻¹) *
        ∑ i : Fin 2,
          (mutualInfoRV (fun ω ↦ Fin.removeNth i (fun j ↦ X j ω)) Y P +
            mutualInfoRV (X i) Y P) < ⊤ ∧
      gibObjectiveEReal X Y Y Y P 1 = ⊤ := by
  intro P X Y
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hY_meas : Measurable Y := measurable_fst.add measurable_snd
  have hY_map : P.map Y = ProbabilityTheory.gaussianReal 0 2 := by
    change (ProbabilityTheory.gaussianReal 0 1).conv (ProbabilityTheory.gaussianReal 0 1) =
      ProbabilityTheory.gaussianReal 0 2
    rw [ProbabilityTheory.gaussianReal_conv_gaussianReal]
    norm_num
  have hYY : mutualInfoRV Y Y P = ⊤ := by
    have : NullSingletonClass (P.map Y) := by
      rw [hY_map]
      exact ProbabilityTheory.nullSingletonClass_gaussianReal two_ne_zero
    exact InformationTheory.mutualInfoRV_self_eq_top (IsProbabilityMeasure.ne_zero P)
      hY_meas.aemeasurable
  have hX0_eq : X 0 = Prod.fst := rfl
  have hX1_eq : X 1 = Prod.snd := rfl
  have hX0 : mutualInfoRV (X 0) Y P = ENNReal.ofReal (2⁻¹ * Real.log 2) := by
    have hS : ProbabilityTheory.HasLaw (id ∘ Prod.fst : ℝ × ℝ → ℝ)
        (ProbabilityTheory.gaussianReal 0 1) P :=
      ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
    have hW : ProbabilityTheory.HasLaw (Prod.snd : ℝ × ℝ → ℝ)
        (ProbabilityTheory.gaussianReal 0 1) P :=
      ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
    have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        measurable_fst.aemeasurable measurable_snd.aemeasurable]
      change P.map id = P.fst.prod P.snd
      rw [Measure.map_id, Measure.fst_prod, Measure.snd_prod]
    have h := InformationTheory.mutualInfoRV_add_gaussianReal
      (f := id) (vS := 1) (v := 1) measurable_id measurable_fst.aemeasurable
      hS hW hind one_ne_zero
    have hnum : (1 : ℝ) / 2 * Real.log (1 + ((1 : ℝ≥0) : ℝ) / (1 : ℝ≥0)) =
        2⁻¹ * Real.log 2 := by norm_num
    rw [hnum] at h
    exact hX0_eq ▸ h
  have hX1 : mutualInfoRV (X 1) Y P = ENNReal.ofReal (2⁻¹ * Real.log 2) := by
    have hmap : P.map (fun p : ℝ × ℝ ↦ (X 1 p, Y p)) =
        P.map (fun p : ℝ × ℝ ↦ (X 0 p, Y p)) := by
      have hcomp : (fun p : ℝ × ℝ ↦ (p.2, Y p)) =
          (fun p : ℝ × ℝ ↦ (p.1, Y p)) ∘ Prod.swap := by
        ext p <;> simp [Y, add_comm]
      rw [hX1_eq, hX0_eq, hcomp,
        ← Measure.map_map (measurable_fst.prodMk hY_meas) measurable_swap]
      congr 1
      exact Measure.prod_swap
    rw [mutualInfoRV_def, hmap, ← mutualInfoRV_def, hX0]
  have hXi_eq : ∀ i : Fin 2, mutualInfoRV (X i) Y P = ENNReal.ofReal (2⁻¹ * Real.log 2) := by
    intro i
    fin_cases i
    · exact hX0
    · exact hX1
  have hlog2_pos : 0 < (2⁻¹ : ℝ) * Real.log 2 := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
    rw [Real.log_inv] at hlt
    linarith
  have hXi_bounds : ∀ i : Fin 2, 0 < mutualInfoRV (X i) Y P ∧ mutualInfoRV (X i) Y P < ⊤ := by
    intro i
    rw [hXi_eq i]
    exact ⟨ENNReal.ofReal_pos.mpr hlog2_pos, ENNReal.ofReal_lt_top⟩
  have hX_meas : ∀ i : Fin 2, Measurable (X i) := by
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  have hrem0 : mutualInfoRV (fun ω ↦ Fin.removeNth 0 (fun j ↦ X j ω)) Y P =
      mutualInfoRV (X 1) Y P := by
    let e0 : (∀ j : Fin 1, ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
    have hcomp1 : (e0 : (∀ j : Fin 1, ℝ) → ℝ) ∘
        (fun ω ↦ Fin.removeNth 0 (fun j ↦ X j ω)) = X 1 := rfl
    have hcomp2 : (e0.symm : ℝ → ∀ j : Fin 1, ℝ) ∘ X 1 =
        fun ω ↦ Fin.removeNth 0 (fun j ↦ X j ω) := by
      ext ω j
      fin_cases j
      rfl
    have hae0 : AEMeasurable (fun ω ↦ Fin.removeNth 0 (fun j ↦ X j ω)) P :=
      aemeasurable_pi_iff.mpr fun j ↦ (hX_meas ((0 : Fin 2).succAbove j)).aemeasurable
    refine le_antisymm ?_ ?_
    · have hle := mutualInfoRV_comp_le (P := P) (hX_meas 1).aemeasurable hY_meas.aemeasurable
        e0.symm.measurable measurable_id
      rwa [hcomp2, Function.id_comp] at hle
    · have hle := mutualInfoRV_comp_le (P := P) hae0 hY_meas.aemeasurable
        e0.measurable measurable_id
      rwa [hcomp1, Function.id_comp] at hle
  have hrem1 : mutualInfoRV (fun ω ↦ Fin.removeNth 1 (fun j ↦ X j ω)) Y P =
      mutualInfoRV (X 0) Y P := by
    let e1 : (∀ j : Fin 1, ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
    have hcomp1 : (e1 : (∀ j : Fin 1, ℝ) → ℝ) ∘
        (fun ω ↦ Fin.removeNth 1 (fun j ↦ X j ω)) = X 0 := rfl
    have hcomp2 : (e1.symm : ℝ → ∀ j : Fin 1, ℝ) ∘ X 0 =
        fun ω ↦ Fin.removeNth 1 (fun j ↦ X j ω) := by
      ext ω j
      fin_cases j
      rfl
    have hae1 : AEMeasurable (fun ω ↦ Fin.removeNth 1 (fun j ↦ X j ω)) P :=
      aemeasurable_pi_iff.mpr fun j ↦ (hX_meas ((1 : Fin 2).succAbove j)).aemeasurable
    refine le_antisymm ?_ ?_
    · have hle := mutualInfoRV_comp_le (P := P) (hX_meas 0).aemeasurable hY_meas.aemeasurable
        e1.symm.measurable measurable_id
      rwa [hcomp2, Function.id_comp] at hle
    · have hle := mutualInfoRV_comp_le (P := P) hae1 hY_meas.aemeasurable
        e1.measurable measurable_id
      rwa [hcomp1, Function.id_comp] at hle
  have hpen : (((1 + 1 : ℕ) : ℝ≥0∞)⁻¹) *
      ∑ i : Fin 2,
        (mutualInfoRV (fun ω ↦ Fin.removeNth i (fun j ↦ X j ω)) Y P +
          mutualInfoRV (X i) Y P) < ⊤ := by
    rw [Fin.sum_univ_two, hrem0, hrem1, hX0, hX1]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by norm_num)) ?_
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
        ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩
  exact ⟨hYY, hXi_bounds, hpen,
    gibObjectiveEReal_eq_top_of_infinite_mi X Y Y Y P one_ne_zero hYY hpen⟩

/-- **Joint non-vacuity witness for the indeterminate $\infty - \infty$ regime**
(Appendix D, lines 464–473):
on the $2$-feature independent standard Gaussian space
$P = \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ with $X^0(p) = p_1$, $X^1(p) = p_2$, and
single-feature sufficiency $Y = Z = Q = X^0$, we have $I(X^0; X^0) = \infty$ and
$I(X^1; X^0) = 0$, so $\mathcal{L}_{\mathrm{GIB}} = \infty - \infty = \bot$. -/
theorem exists_gaussian_indeterminate_gib_witness :
    let P : Measure (ℝ × ℝ) :=
      (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)
    let X : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.1 else p.2
    mutualInfoRV (X 0) (X 0) P = ⊤ ∧
      mutualInfoRV (X 1) (X 0) P = 0 ∧
      gibObjectiveEReal X (X 0) (X 0) (X 0) P 1 = ⊥ := by
  intro P X
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hX0_map : P.map (X 0) = ProbabilityTheory.gaussianReal 0 1 := by
    change P.fst = ProbabilityTheory.gaussianReal 0 1
    exact Measure.fst_prod
  have h00 : mutualInfoRV (X 0) (X 0) P = ⊤ := by
    have : NullSingletonClass (P.map (X 0)) := by
      rw [hX0_map]
      exact ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    exact InformationTheory.mutualInfoRV_self_eq_top (IsProbabilityMeasure.ne_zero P)
      measurable_fst.aemeasurable
  have h10 : mutualInfoRV (X 1) (X 0) P = 0 := by
    have hswap : (P.map fun p : ℝ × ℝ ↦ (X 1 p, X 0 p)) = P := by
      change P.map Prod.swap = P
      exact Measure.prod_swap
    rw [mutualInfoRV_def, hswap]
    exact mutualInfo_prod _ _
  exact ⟨h00, h10,
    (gibObjectiveEReal_eq_bot_of_infinite_feature_mi X (X 0) (X 0) (X 0) P
      ENNReal.one_ne_top h00 ⟨0, Or.inr h00⟩).2.2⟩

end InfiniteGIB

end Papers.arxiv_2509_26327
