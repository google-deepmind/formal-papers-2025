module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "Generalized upper and
   lower Legendre conjugates for weight functions", arXiv:2505.07497 (v2),
   https://arxiv.org/abs/2505.07497, DOI: https://doi.org/10.36045/j.bbms.250615. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2505_07497.WeightFunctions

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Generalized Lower Legendre Conjugate

Formalization of Section 3 of Gerhard Schindl, *Generalized upper and lower Legendre conjugates
for weight functions* (`arXiv:2505.07497v2`).

This module introduces the generalized lower Legendre conjugate $\sigma \check{\star} \tau$ both
on $[0, \infty)$-valued weights (`lowerConj`) and on $[0, \infty]$-valued functions
(`lowerConjENN`), establishes its elementary order, asymptotic comparison, weight-preservation,
and commutativity properties, computes $\log_+ \check{\star} \log_+ = \log_+$, relates
$\sigma \check{\star} \mathrm{id}^{1/\alpha}$ to the classical lower Legendre envelope
`lowerEnvelope`, proves preservation of $\preceq$, $\sim$, and $\vartriangleleft$, and determines
how $\check{\star}$ transforms the growth indices $\gamma(\cdot)$ and $\overline{\gamma}(\cdot)$.

## Main declarations

* `lowerConjENN`, `lowerConj`: generalized lower Legendre conjugate $\sigma \check{\star} \tau$
  with `@[simp, grind =]` zero rules, positive-pointwise infimum rules, `ℝ≥0`–`ℝ≥0∞` bridge
  `coe_lowerConj_eq_lowerConjENN`, and boundary-value analysis at $0$.
* `lowerConj_mul_le_min`, `weightPreceq_left_lowerConj`, `weightPreceq_right_lowerConj`,
  `IsWeightFun.lowerConj`, `lowerConj_comm`, `lowerConjENN_comm`: basic properties of
  $\check{\star}$.
* `lowerConj_logPlus_self`: idempotence $\log_+ \check{\star} \log_+ = \log_+$.
* `lowerEnvelope`, `lowerConj_id_pos`, `lowerConj_idRpow_pos`,
  `lowerConj_idRpow_eq_of_continuousWithinAt`, `weightEquiv_lowerConj_idRpow`,
  `lowerLegendregeneral_counterexample_at_zero`: connection with the classical lower Legendre
  envelope and exact boundary behavior at $0$.
* `WeightPreceq.lowerConj`, `WeightEquiv.lowerConj`, `WeightTriangle.lowerConj`: preservation of
  weight comparison relations.
* `lowertransformindexthm_i`, `lowertransformindexthm_ii`,
  `gammaIndex_add_le_gammaIndex_lowerConj`, `gammaBarIndex_lowerConj_le_add`,
  `lowertransformindexcor_i_lower`, `lowertransformindexcor_i_upper`, `lowertransformindexcor_ii`,
  `gevrey_add_indices`: growth-index inequalities and identities for $\sigma \check{\star} \tau$
  and lower Legendre envelopes.

## Source correspondence

Corresponds to Section 3 ("Generalized lower Legendre conjugate", `arblowertrafosect`) of
`GeneralizedLegendreenvelope.tex`:
* Section 3.1 ("Preliminaries"): `(lowertransformgen)`, Remark `lowerLegendrepoint0rem`, Lemma
  `wedgeproplemma`, Example `logexamplelower`, Eqs. `(lowerenvelope)` and
  `(lowerLegendregeneral)`, and Lemma `lowertransformrelationlemma`.
* Section 3.2 ("Main results on the growth indices"): Theorem `lowertransformindexthm`,
  Corollary `lowertransformindexcor`, Eqs. `(lowertransformindexcorequ)`–`(Gevreyadd)`, and
  Remark `indexnaturallowerrem`.

## Formalization Notes

* Section 3.1, Eq. `(lowerLegendregeneral)` (and the displayed identity immediately preceding it,
  `arXiv:2505.07497v2`): the identity
  $\sigma \check{\star} \mathrm{id}^{1/\alpha}(t) = (((\sigma^\iota)^\alpha)_\star)^{1/\alpha}(t)$
  is stated for all $\alpha > 0$ and all $t \ge 0$ without assuming continuity of $\sigma$ at $0$.
  While it holds unconditionally for all $t > 0$, at $t = 0$ one has
  $\sigma \check{\star} \mathrm{id}^{1/\alpha}(0) = \sigma(0)$ whereas
  $(((\sigma^\iota)^\alpha)_\star)^{1/\alpha}(0) = \inf_{s > 0} \sigma(s) = \lim_{s \to 0^+}
  \sigma(s)$. For the weight function $\sigma(t) := 0$ ($t = 0$), $t + 1$ ($t > 0$),
  `lowerLegendregeneral_counterexample_at_zero` shows $\sigma \check{\star} \mathrm{id}(0) = 0$
  while $(\sigma^\iota)_\star(0) = 1$. The identity holds for all $t \ge 0$ when $\sigma$ is
  right-continuous at $0$ (`lowerConj_idRpow_eq_of_continuousWithinAt`), and the growth-index
  consequences in Corollary `lowertransformindexcor` hold unconditionally because the two
  functions agree on $(0, \infty)$ and are therefore equivalent (`weightEquiv_lowerConj_idRpow`).
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2505_07497

/-! ### Preliminaries and behavior at `0` (Section 3.1) -/

/-- The generalized lower Legendre conjugate `(σ ⋆̌ τ)(t)` for `ℝ≥0∞`-valued functions on `[0, ∞)`,
defined as `σ 0 + τ 0` at `t = 0` and `⨅ s > 0, (σ s + τ (t / s))` for `t > 0`. -/
noncomputable def lowerConjENN (σ τ : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  if t = 0 then σ 0 + τ 0 else ⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ (t / s))

lemma lowerConjENN_def (σ τ : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    lowerConjENN σ τ t =
      if t = 0 then σ 0 + τ 0 else ⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ (t / s)) := rfl

@[simp, grind =] lemma lowerConjENN_zero (σ τ : ℝ≥0 → ℝ≥0∞) :
    lowerConjENN σ τ 0 = σ 0 + τ 0 := by
  simp [lowerConjENN_def]

lemma lowerConjENN_pos (σ τ : ℝ≥0 → ℝ≥0∞) {t : ℝ≥0} (ht : 0 < t) :
    lowerConjENN σ τ t = ⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ (t / s)) := by
  simp [lowerConjENN_def, ht.ne']

/-- The generalized lower Legendre conjugate `(σ ⋆̌ τ)(t)` for `ℝ≥0`-valued functions on `[0, ∞)`,
defined as `σ 0 + τ 0` at `t = 0` and `⨅ s > 0, (σ s + τ (t / s))` for `t > 0`. -/
noncomputable def lowerConj (σ τ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  if t = 0 then σ 0 + τ 0 else ⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ (t / s))

lemma lowerConj_def (σ τ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    lowerConj σ τ t =
      if t = 0 then σ 0 + τ 0 else ⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ (t / s)) := rfl

@[simp, grind =] lemma lowerConj_zero (σ τ : ℝ≥0 → ℝ≥0) :
    lowerConj σ τ 0 = σ 0 + τ 0 := by
  simp [lowerConj_def]

lemma lowerConj_pos (σ τ : ℝ≥0 → ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    lowerConj σ τ t = ⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ (t / s)) := by
  simp [lowerConj_def, ht.ne']

lemma lowerConj_le_add_div (σ τ : ℝ≥0 → ℝ≥0) {t s : ℝ≥0} (ht : 0 < t) (hs : 0 < s) :
    lowerConj σ τ t ≤ σ s + τ (t / s) := by
  rw [lowerConj_pos σ τ ht]
  exact ciInf_le (f := fun u : {u : ℝ≥0 // 0 < u} ↦ σ u.1 + τ (t / u.1))
    (OrderBot.bddBelow _) ⟨s, hs⟩

lemma coe_lowerConj_eq_lowerConjENN (σ τ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    (lowerConj σ τ t : ℝ≥0∞) =
      lowerConjENN (fun s ↦ (σ s : ℝ≥0∞)) (fun s ↦ (τ s : ℝ≥0∞)) t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [lowerConj_zero, lowerConjENN_zero]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    rw [lowerConj_pos σ τ ht, lowerConjENN_pos _ _ ht]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun s ↦ ?_
      exact_mod_cast ciInf_le (OrderBot.bddBelow _) s
    · set f : {s : ℝ≥0 // 0 < s} → ℝ≥0∞ :=
        fun s ↦ (σ s.1 : ℝ≥0∞) + (τ (t / s.1) : ℝ≥0∞)
      have hx_lt_top : ⨅ s, f s < ⊤ :=
        lt_of_le_of_lt (iInf_le f ⟨1, one_pos⟩) (by simp [f])
      rw [← ENNReal.coe_toNNReal hx_lt_top.ne, ENNReal.coe_le_coe]
      refine le_ciInf fun s ↦ ?_
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hx_lt_top.ne, ENNReal.coe_add]
      exact iInf_le f s

lemma lowerConjENN_eq_iInf_nonneg_of_pos (σ τ : ℝ≥0 → ℝ≥0∞) {t : ℝ≥0} (ht : 0 < t) :
    lowerConjENN σ τ t = ⨅ s : ℝ≥0, (σ s +
      if (t : ℝ≥0∞) / (s : ℝ≥0∞) = ⊤ then ⊤
      else τ ((t : ℝ≥0∞) / (s : ℝ≥0∞)).toNNReal) := by
  rw [lowerConjENN_pos σ τ ht]
  refine le_antisymm (le_iInf fun s ↦ ?_) (le_iInf fun s ↦ ?_)
  · rcases eq_or_ne s 0 with rfl | hs0
    · simp [ENNReal.div_zero (ENNReal.coe_ne_zero.2 ht.ne')]
    · have hs : 0 < s := pos_iff_ne_zero.2 hs0
      rw [← ENNReal.coe_div hs0]
      simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.toNNReal_coe]
      exact iInf_le (fun u : {u : ℝ≥0 // 0 < u} ↦ σ u.1 + τ (t / u.1)) ⟨s, hs⟩
  · have h1 := iInf_le (fun u : ℝ≥0 ↦ σ u +
      if (t : ℝ≥0∞) / (u : ℝ≥0∞) = ⊤ then ⊤
      else τ ((t : ℝ≥0∞) / (u : ℝ≥0∞)).toNNReal) s.1
    rw [← ENNReal.coe_div s.2.ne'] at h1
    simpa only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.toNNReal_coe] using h1

lemma lowerConjENN_eq_iInf_nonneg (σ τ : ℝ≥0 → ℝ≥0∞) (hσ : Monotone σ) (t : ℝ≥0) :
    lowerConjENN σ τ t = ⨅ s : ℝ≥0, (σ s +
      if (t : ℝ≥0∞) / (s : ℝ≥0∞) = ⊤ then ⊤
      else τ ((t : ℝ≥0∞) / (s : ℝ≥0∞)).toNNReal) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [lowerConjENN_zero]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun s ↦ ?_
      rw [ENNReal.coe_zero, ENNReal.zero_div]
      simp only [ENNReal.zero_ne_top, ↓reduceIte, ENNReal.toNNReal_zero]
      exact add_le_add (hσ bot_le) le_rfl
    · have h0 := iInf_le (fun u : ℝ≥0 ↦ σ u +
        if (0 : ℝ≥0∞) / (u : ℝ≥0∞) = ⊤ then ⊤
        else τ ((0 : ℝ≥0∞) / (u : ℝ≥0∞)).toNNReal) 0
      simpa using h0
  · exact lowerConjENN_eq_iInf_nonneg_of_pos σ τ (pos_iff_ne_zero.2 ht0)

private lemma iInf_add_const_nnreal {ι : Type*} [Nonempty ι] (f : ι → ℝ≥0) (c : ℝ≥0) :
    (⨅ i, f i) + c = ⨅ i, (f i + c) := by
  refine le_antisymm
    (le_ciInf fun i ↦ add_le_add (ciInf_le (OrderBot.bddBelow _) i) le_rfl) ?_
  rw [← tsub_le_iff_right]
  refine le_ciInf fun i ↦ ?_
  rw [tsub_le_iff_right]
  exact ciInf_le (OrderBot.bddBelow _) i

lemma lowerConj_zero_eq_iInf_nonneg (σ τ : ℝ≥0 → ℝ≥0) (hσ : Monotone σ) :
    lowerConj σ τ 0 = ⨅ s : ℝ≥0, (σ s + τ 0) := by
  rw [lowerConj_zero]
  refine le_antisymm (le_ciInf fun s ↦ add_le_add (hσ bot_le) le_rfl)
    (ciInf_le (OrderBot.bddBelow _) 0)

lemma lowerConj_zero_le_iInf_pos (σ τ : ℝ≥0 → ℝ≥0) (hσ : Monotone σ) :
    lowerConj σ τ 0 ≤ ⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ 0) := by
  rw [lowerConj_zero]
  exact le_ciInf fun s ↦ add_le_add (hσ bot_le) le_rfl

lemma iInf_pos_add_const_eq_iInf_add (σ : ℝ≥0 → ℝ≥0) (c : ℝ≥0) :
    (⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + c)) = (⨅ s : {s : ℝ≥0 // 0 < s}, σ s) + c :=
  (@iInf_add_const_nnreal {s : ℝ≥0 // 0 < s} ⟨⟨1, one_pos⟩⟩
    (fun s : {s : ℝ≥0 // 0 < s} ↦ σ s.1) c).symm

lemma tendsto_nhdsWithin_Ioi_zero_of_monotone (σ : ℝ≥0 → ℝ≥0) (hσ : Monotone σ) :
    Tendsto σ (𝓝[Set.Ioi 0] 0) (𝓝 (⨅ s : {s : ℝ≥0 // 0 < s}, σ s)) := by
  set L := ⨅ s : {s : ℝ≥0 // 0 < s}, σ s
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    exact ha.trans_le (ciInf_le (f := fun u : {u : ℝ≥0 // 0 < u} ↦ σ u.1)
      (OrderBot.bddBelow _) ⟨s, hs⟩)
  · have hex : ∃ s₀ : {s : ℝ≥0 // 0 < s}, σ s₀.1 < b := by
      by_contra hnone
      push Not at hnone
      exact not_lt_of_ge (le_ciInf fun s ↦ hnone s) hb
    obtain ⟨s₀, hs₀⟩ := hex
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds s₀.2)] with s hs
    exact (hσ hs.le).trans_lt hs₀

lemma iInf_pos_eq_of_continuousWithinAt (σ : ℝ≥0 → ℝ≥0) (hσ : Monotone σ)
    (hcont : ContinuousWithinAt σ (Set.Ioi 0) 0) :
    (⨅ s : {s : ℝ≥0 // 0 < s}, σ s) = σ 0 := by
  refine le_antisymm ?_ (le_ciInf fun s ↦ hσ bot_le)
  by_contra hlt
  push Not at hlt
  set L := ⨅ s : {s : ℝ≥0 // 0 < s}, σ s
  have hmem : σ ⁻¹' Set.Iio L ∈ 𝓝[Set.Ioi (0 : ℝ≥0)] 0 := hcont (Iio_mem_nhds hlt)
  have hne : (𝓝[Set.Ioi (0 : ℝ≥0)] 0).NeBot :=
    nhdsWithin_Ioi_neBot (le_refl (0 : ℝ≥0))
  obtain ⟨s, hs_pre, hs_pos⟩ := hne.nonempty_of_mem (inter_mem hmem self_mem_nhdsWithin)
  have hle : L ≤ σ s := ciInf_le (f := fun u : {u : ℝ≥0 // 0 < u} ↦ σ u.1)
    (OrderBot.bddBelow _) ⟨s, hs_pos⟩
  exact not_lt_of_ge hle hs_pre

lemma iInf_pos_add_zero_eq_lowerConj_zero_of_iInf_eq (σ τ : ℝ≥0 → ℝ≥0)
    (h0 : (⨅ s : {s : ℝ≥0 // 0 < s}, σ s) = σ 0) :
    (⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ 0)) = lowerConj σ τ 0 := by
  rw [iInf_pos_add_const_eq_iInf_add, h0, lowerConj_zero]

lemma iInf_pos_add_zero_eq_lowerConj_zero_of_continuousWithinAt (σ τ : ℝ≥0 → ℝ≥0)
    (hσ : Monotone σ) (hcont : ContinuousWithinAt σ (Set.Ioi 0) 0) :
    (⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ 0)) = lowerConj σ τ 0 :=
  iInf_pos_add_zero_eq_lowerConj_zero_of_iInf_eq σ τ
    (iInf_pos_eq_of_continuousWithinAt σ hσ hcont)

lemma iInf_pos_add_zero_eq_lowerConj_zero_of_continuousAt (σ τ : ℝ≥0 → ℝ≥0)
    (hσ : Monotone σ) (hcont : ContinuousAt σ 0) :
    (⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ 0)) = lowerConj σ τ 0 :=
  iInf_pos_add_zero_eq_lowerConj_zero_of_continuousWithinAt σ τ hσ hcont.continuousWithinAt

private lemma isWeightFun_jump_example :
    IsWeightFun (fun t : ℝ≥0 ↦ if t = 0 then 0 else t + 1) := by
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · exact False.elim (ha (le_antisymm (hab.trans hb.le) bot_le))
    · gcongr
  · refine tendsto_atTop_mono' atTop (eventually_ge_atTop (1 : ℝ≥0) |>.mono fun t ht ↦ ?_)
      tendsto_id
    simp only [(zero_lt_one.trans_le ht).ne', ↓reduceIte]
    exact le_self_add

lemma lowerLegendrepoint0rem_strict_ineq :
    let σ : ℝ≥0 → ℝ≥0 := fun t ↦ if t = 0 then 0 else t + 1
    let τ : ℝ≥0 → ℝ≥0 := idRpow 1
    IsWeightFun σ ∧ IsWeightFun τ ∧
      lowerConj σ τ 0 < ⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ (0 / s)) ∧
      (⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ (0 / s))) ≠
        (⨅ s : {s : ℝ≥0 // 0 < s}, (τ s + σ (0 / s))) := by
  intro σ τ
  have h1 : lowerConj σ τ 0 = 0 := by simp [lowerConj_zero, σ, τ]
  have h2 : (⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ (0 / s))) = 1 := by
    refine le_antisymm ?_ (le_ciInf fun s ↦ ?_)
    · by_contra hlt
      push Not at hlt
      set L := ⨅ s : {s : ℝ≥0 // 0 < s}, (σ s + τ (0 / s))
      have hpos : 0 < L - 1 := tsub_pos_of_lt hlt
      set s : {s : ℝ≥0 // 0 < s} := ⟨(L - 1) / 2, half_pos hpos⟩
      have hle : L ≤ σ s.1 + τ (0 / s.1) := ciInf_le
        (f := fun u : {u : ℝ≥0 // 0 < u} ↦ σ u.1 + τ (0 / u.1)) (OrderBot.bddBelow _) s
      have hs0 : s.1 ≠ 0 := s.2.ne'
      simp only [σ, τ, hs0, ↓reduceIte, zero_div, idRpow_zero one_pos, add_zero, s] at hle
      have hhalf : (L - 1) / 2 + 1 < (L - 1) + 1 := by gcongr; exact half_lt_self hpos
      rw [tsub_add_cancel_of_le hlt.le] at hhalf
      exact not_lt_of_ge hle hhalf
    · have hs0 : s.1 ≠ 0 := s.2.ne'
      simp only [σ, τ, hs0, ↓reduceIte, zero_div, idRpow_zero one_pos, add_zero]
      exact le_add_self
  have h3 : (⨅ s : {s : ℝ≥0 // 0 < s}, (τ s + σ (0 / s))) = 0 := by
    refine le_antisymm ?_ bot_le
    by_contra hlt
    push Not at hlt
    set M := ⨅ s : {s : ℝ≥0 // 0 < s}, (τ s + σ (0 / s))
    set s : {s : ℝ≥0 // 0 < s} := ⟨M / 2, half_pos hlt⟩
    have hle : M ≤ τ s.1 + σ (0 / s.1) := ciInf_le
      (f := fun u : {u : ℝ≥0 // 0 < u} ↦ τ u.1 + σ (0 / u.1)) (OrderBot.bddBelow _) s
    simp only [τ, σ, zero_div, ↓reduceIte, add_zero, idRpow_one, id_eq, s] at hle
    exact not_lt_of_ge hle (half_lt_self hlt)
  refine ⟨isWeightFun_jump_example, isWeightFun_idRpow one_pos, ?_, ?_⟩
  · rw [h1, h2]; exact one_pos
  · rw [h2, h3]; exact one_ne_zero

/-! ### Basic properties and `log_+(t)` example (Lemma `wedgeproplemma`, Example `logexamplelower`)
-/

lemma lowerConjENN_comm (σ τ : ℝ≥0 → ℝ≥0∞) :
    lowerConjENN σ τ = lowerConjENN τ σ := by
  funext t
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [lowerConjENN_zero, add_comm]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    rw [lowerConjENN_pos σ τ ht, lowerConjENN_pos τ σ ht]
    refine le_antisymm (le_iInf fun u ↦ ?_) (le_iInf fun u ↦ ?_)
    · have hle := iInf_le (fun s : {s : ℝ≥0 // 0 < s} ↦ σ s.1 + τ (t / s.1))
        ⟨t / u.1, div_pos ht u.2⟩
      simpa [div_div_eq_mul_div, mul_div_cancel_left₀ _ ht0, add_comm] using hle
    · have hle := iInf_le (fun s : {s : ℝ≥0 // 0 < s} ↦ τ s.1 + σ (t / s.1))
        ⟨t / u.1, div_pos ht u.2⟩
      simpa [div_div_eq_mul_div, mul_div_cancel_left₀ _ ht0, add_comm] using hle

/-- Commutativity of `lowerConj`. -/
lemma lowerConj_comm (σ τ : ℝ≥0 → ℝ≥0) :
    lowerConj σ τ = lowerConj τ σ := by
  funext t
  rw [← ENNReal.coe_inj, coe_lowerConj_eq_lowerConjENN, coe_lowerConj_eq_lowerConjENN,
    lowerConjENN_comm]

lemma lowerConjENN_monotone {σ τ : ℝ≥0 → ℝ≥0∞} (hσ : Monotone σ) (hτ : Monotone τ) :
    Monotone (lowerConjENN σ τ) := by
  intro t₁ t₂ ht
  rcases eq_or_ne t₁ 0 with rfl | ht₁
  · rcases eq_or_ne t₂ 0 with rfl | ht₂
    · exact le_rfl
    · rw [lowerConjENN_zero, lowerConjENN_pos σ τ (pos_iff_ne_zero.2 ht₂)]
      exact le_iInf fun s ↦ add_le_add (hσ bot_le) (hτ bot_le)
  · have ht₁_pos : 0 < t₁ := pos_iff_ne_zero.2 ht₁
    have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le ht
    rw [lowerConjENN_pos σ τ ht₁_pos, lowerConjENN_pos σ τ ht₂_pos]
    exact iInf_mono fun s ↦ add_le_add le_rfl (hτ (div_le_div_of_nonneg_right ht bot_le))

lemma lowerConj_mul_le_left {σ τ : ℝ≥0 → ℝ≥0} (hσ : Monotone σ) (hτ : Monotone τ)
    (t u : ℝ≥0) : lowerConj σ τ (t * u) ≤ σ t + τ u := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [zero_mul, lowerConj_zero]; exact add_le_add le_rfl (hτ bot_le)
  · rcases eq_or_ne u 0 with rfl | hu0
    · rw [mul_zero, lowerConj_zero]; exact add_le_add (hσ bot_le) le_rfl
    · have ht : 0 < t := pos_iff_ne_zero.2 ht0
      have hu : 0 < u := pos_iff_ne_zero.2 hu0
      have h := lowerConj_le_add_div σ τ (mul_pos ht hu) ht
      rwa [mul_div_cancel_left₀ u ht0] at h

lemma lowerConj_mul_le_right {σ τ : ℝ≥0 → ℝ≥0} (hσ : Monotone σ) (hτ : Monotone τ)
    (t u : ℝ≥0) : lowerConj σ τ (t * u) ≤ σ u + τ t := by
  rw [mul_comm]
  exact lowerConj_mul_le_left hσ hτ u t

/-- Pointwise bound `(σ ⋆̌ τ)(t * u) ≤ min (σ(t) + τ(u)) (σ(u) + τ(t))` for monotone
functions. -/
lemma lowerConj_mul_le_min {σ τ : ℝ≥0 → ℝ≥0} (hσ : Monotone σ) (hτ : Monotone τ)
    (t u : ℝ≥0) : lowerConj σ τ (t * u) ≤ min (σ t + τ u) (σ u + τ t) :=
  le_min (lowerConj_mul_le_left hσ hτ t u) (lowerConj_mul_le_right hσ hτ t u)

lemma weightPreceq_right_lowerConj {σ τ : ℝ≥0 → ℝ≥0} (hσ : Monotone σ) (hτ : IsWeightFun τ) :
    WeightPreceq τ (lowerConj σ τ) := by
  rw [weightPreceq_iff]
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [hτ.tendsto_atTop.eventually_ge_atTop (σ 1)] with t ht
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  have h1 : lowerConj σ τ t ≤ σ 1 + τ t := by
    simpa only [mul_one] using lowerConj_mul_le_right hσ hτ.monotone t 1
  have h2 : (lowerConj σ τ t : ℝ) ≤ (σ 1 : ℝ) + (τ t : ℝ) := by exact_mod_cast h1
  have htR : (σ 1 : ℝ) ≤ (τ t : ℝ) := NNReal.coe_le_coe.2 ht
  linarith

lemma weightPreceq_left_lowerConj {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : Monotone τ) :
    WeightPreceq σ (lowerConj σ τ) := by
  rw [lowerConj_comm]
  exact weightPreceq_right_lowerConj hτ hσ

/-- The generalized lower conjugate `lowerConj σ τ` of two weight functions is again a weight
function. -/
lemma IsWeightFun.lowerConj {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) :
    IsWeightFun (lowerConj σ τ) := by
  refine ⟨fun t₁ t₂ ht ↦ ?_, Filter.tendsto_atTop.2 fun M ↦ ?_⟩
  · rw [← ENNReal.coe_le_coe, coe_lowerConj_eq_lowerConjENN, coe_lowerConj_eq_lowerConjENN]
    exact lowerConjENN_monotone (fun a b h ↦ ENNReal.coe_le_coe.2 (hσ.monotone h))
      (fun a b h ↦ ENNReal.coe_le_coe.2 (hτ.monotone h)) ht
  · obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hσ.tendsto_atTop.eventually_ge_atTop M)
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hτ.tendsto_atTop.eventually_ge_atTop M)
    set T₁' := max T₁ 1
    have hT₁' : 0 < T₁' := zero_lt_one.trans_le (le_max_right T₁ 1)
    refine eventually_atTop.2 ⟨max 1 (T₁' * T₂), fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans_le (le_trans (le_max_left _ _) ht)
    rw [lowerConj_pos σ τ ht_pos]
    refine le_ciInf fun s ↦ ?_
    rcases le_total T₁' s.1 with hs | hs
    · exact (hT₁ s.1 ((le_max_left T₁ 1).trans hs)).trans le_self_add
    · have hdiv : T₂ ≤ t / s.1 := by
        calc T₂ = (T₁' * T₂) / T₁' := (mul_div_cancel_left₀ T₂ hT₁'.ne').symm
          _ ≤ t / T₁' := div_le_div_of_nonneg_right ((le_max_right _ _).trans ht) hT₁'.le
          _ ≤ t / s.1 := div_le_div_of_nonneg_left bot_le s.2 hs
      exact (hT₂ (t / s.1) hdiv).trans le_add_self

/-- Idempotence of the positive logarithm weight under `lowerConj`:
`lowerConj logPlus logPlus = logPlus`. -/
lemma lowerConj_logPlus_self : lowerConj logPlus logPlus = logPlus := by
  funext t
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [lowerConj_zero]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    rw [lowerConj_pos _ _ ht]
    refine le_antisymm ?_ (le_ciInf fun s ↦ ?_)
    · have h := ciInf_le (OrderBot.bddBelow _)
        (f := fun s : {s : ℝ≥0 // 0 < s} ↦ logPlus s.1 + logPlus (t / s.1)) ⟨1, one_pos⟩
      simpa [logPlus_eq_zero_of_le_one (le_refl (1 : ℝ≥0))] using h
    · rcases le_or_gt t 1 with ht1 | ht1
      · rw [logPlus_eq_zero_of_le_one ht1]; exact bot_le
      · rw [← NNReal.coe_le_coe, coe_logPlus_of_one_le ht1.le, NNReal.coe_add]
        have hsR : (0 : ℝ) < (s.1 : ℝ) := NNReal.coe_pos.2 s.2
        have htsR : (0 : ℝ) < ((t / s.1 : ℝ≥0) : ℝ) :=
          NNReal.coe_pos.2 (div_pos ht s.2)
        have hmul : (t : ℝ) = (s.1 : ℝ) * ((t / s.1 : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_div]; exact (mul_div_cancel₀ (t : ℝ) hsR.ne').symm
        calc Real.log (t : ℝ)
            = Real.log (s.1 : ℝ) + Real.log ((t / s.1 : ℝ≥0) : ℝ) := by
              rw [hmul, Real.log_mul hsR.ne' htsR.ne']
          _ ≤ (logPlus s.1 : ℝ) + (logPlus (t / s.1) : ℝ) :=
              add_le_add (Real.le_coe_toNNReal _) (Real.le_coe_toNNReal _)

/-! ### Classical lower Legendre envelope `(lowerenvelope)` & `(lowerLegendregeneral)` -/

/-- The classical lower Legendre envelope `h_⋆(t) = ⨅ u > 0, (h(u) + t * u)`. -/
noncomputable def lowerEnvelope (h : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  ⨅ u : {u : ℝ≥0 // 0 < u}, (h u + t * u)

lemma lowerEnvelope_def (h : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    lowerEnvelope h t = ⨅ u : {u : ℝ≥0 // 0 < u}, (h u + t * u) := rfl

/-- Identity `(lowerLegendregeneral)` for all `t > 0` without continuity assumptions at `0`. -/
lemma lowerConj_idRpow_pos (σ : ℝ≥0 → ℝ≥0) {α : ℝ} (hα : 0 < α) {t : ℝ≥0} (ht : 0 < t) :
    lowerConj σ (idRpow α) t =
      weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α t := by
  rw [lowerConj_pos σ (idRpow α) ht, weightRpow_apply, lowerEnvelope_def]
  have hα0 : α ≠ 0 := hα.ne'
  refine le_antisymm (le_ciInf fun u ↦ ?_) (le_ciInf fun s ↦ ?_)
  · set s : {s : ℝ≥0 // 0 < s} := ⟨(u.1 ^ α)⁻¹, inv_pos.2 (NNReal.rpow_pos u.2)⟩
    have hle := ciInf_le (OrderBot.bddBelow _)
      (f := fun s : {s : ℝ≥0 // 0 < s} ↦ σ s.1 + idRpow α (t / s.1)) s
    have hid : idRpow α (t / s.1) = t ^ (1 / α) * u.1 := by
      simp only [idRpow_apply, s, div_inv_eq_mul, NNReal.mul_rpow, ← NNReal.rpow_mul,
        mul_one_div_cancel hα0, NNReal.rpow_one]
    simpa only [weightPow_apply, weightInv_apply, s, hid] using hle
  · set u : {u : ℝ≥0 // 0 < u} := ⟨s.1⁻¹ ^ (1 / α), NNReal.rpow_pos (inv_pos.2 s.2)⟩
    have hle := ciInf_le (OrderBot.bddBelow _)
      (f := fun u : {u : ℝ≥0 // 0 < u} ↦
        weightPow (weightInv σ) α u.1 + t ^ (1 / α) * u.1) u
    have hinv : (u.1 ^ α)⁻¹ = s.1 := by
      dsimp only [u]
      rw [← NNReal.rpow_mul, one_div_mul_cancel hα0, NNReal.rpow_one, inv_inv]
    have hmul : t ^ (1 / α) * u.1 = idRpow α (t / s.1) := by
      simp only [idRpow_apply, u, div_eq_mul_inv, NNReal.mul_rpow]
    simpa only [weightPow_apply, weightInv_apply, hinv, hmul] using hle

private lemma weightPow_one (ω : ℝ≥0 → ℝ≥0) : weightPow ω 1 = ω := by
  funext t; simp [weightPow_apply]

private lemma weightRpow_one (ω : ℝ≥0 → ℝ≥0) : weightRpow ω 1 = ω := by
  funext t; simp [weightRpow_apply]

/-- Classical lower Legendre envelope identity `σ ⋆̌ id = (σ^ι)_⋆` for all `t > 0`. -/
lemma lowerConj_id_pos (σ : ℝ≥0 → ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    lowerConj σ id t = lowerEnvelope (weightInv σ) t := by
  have h := lowerConj_idRpow_pos σ one_pos ht
  simpa only [idRpow_one, weightPow_one, weightRpow_one] using h

lemma lowerConj_idRpow_zero (σ : ℝ≥0 → ℝ≥0) {α : ℝ} (hα : 0 < α) :
    lowerConj σ (idRpow α) 0 = σ 0 := by
  rw [lowerConj_zero, idRpow_zero hα, add_zero]

lemma weightRpow_lowerEnvelope_zero (σ : ℝ≥0 → ℝ≥0) {α : ℝ} (hα : 0 < α) :
    weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α 0 =
      ⨅ s : {s : ℝ≥0 // 0 < s}, σ s := by
  have hα0 : α ≠ 0 := hα.ne'
  rw [weightRpow_apply, NNReal.zero_rpow (one_div_pos.2 hα).ne', lowerEnvelope_def]
  refine le_antisymm (le_ciInf fun s ↦ ?_) (le_ciInf fun u ↦ ?_)
  · set u : {u : ℝ≥0 // 0 < u} := ⟨s.1⁻¹ ^ (1 / α), NNReal.rpow_pos (inv_pos.2 s.2)⟩
    have hle := ciInf_le (OrderBot.bddBelow _)
      (f := fun u : {u : ℝ≥0 // 0 < u} ↦
        weightPow (weightInv σ) α u.1 + (0 : ℝ≥0) * u.1) u
    have hinv : (u.1 ^ α)⁻¹ = s.1 := by
      dsimp only [u]
      rw [← NNReal.rpow_mul, one_div_mul_cancel hα0, NNReal.rpow_one, inv_inv]
    simpa only [weightPow_apply, weightInv_apply, zero_mul, add_zero, hinv] using hle
  · set s : {s : ℝ≥0 // 0 < s} := ⟨(u.1 ^ α)⁻¹, inv_pos.2 (NNReal.rpow_pos u.2)⟩
    have hle := ciInf_le (OrderBot.bddBelow _) (f := fun s : {s : ℝ≥0 // 0 < s} ↦ σ s.1) s
    simpa only [weightPow_apply, weightInv_apply, zero_mul, add_zero, s] using hle

lemma lowerConj_idRpow_eq_of_iInf_eq (σ : ℝ≥0 → ℝ≥0) {α : ℝ} (hα : 0 < α)
    (h0 : (⨅ s : {s : ℝ≥0 // 0 < s}, σ s) = σ 0) :
    lowerConj σ (idRpow α) = weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α := by
  funext t
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [lowerConj_idRpow_zero σ hα, weightRpow_lowerEnvelope_zero σ hα, h0]
  · exact lowerConj_idRpow_pos σ hα (pos_iff_ne_zero.2 ht0)

/-- Full-domain generalized lower Legendre envelope identity on `[0, ∞)` under right-continuity
at `0`. -/
lemma lowerConj_idRpow_eq_of_continuousWithinAt (σ : ℝ≥0 → ℝ≥0) (hσ : Monotone σ)
    (hcont : ContinuousWithinAt σ (Set.Ioi 0) 0) {α : ℝ} (hα : 0 < α) :
    lowerConj σ (idRpow α) = weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α :=
  lowerConj_idRpow_eq_of_iInf_eq σ hα (iInf_pos_eq_of_continuousWithinAt σ hσ hcont)

lemma lowerConj_idRpow_eq_of_continuousAt (σ : ℝ≥0 → ℝ≥0) (hσ : Monotone σ)
    (hcont : ContinuousAt σ 0) {α : ℝ} (hα : 0 < α) :
    lowerConj σ (idRpow α) = weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α :=
  lowerConj_idRpow_eq_of_continuousWithinAt σ hσ hcont.continuousWithinAt hα

/-- Full-domain classical lower Legendre envelope identity `σ ⋆̌ id = (σ^ι)_⋆` on `[0, ∞)` under
right-continuity at `0`. -/
lemma lowerConj_id_eq_of_continuousWithinAt (σ : ℝ≥0 → ℝ≥0) (hσ : Monotone σ)
    (hcont : ContinuousWithinAt σ (Set.Ioi 0) 0) :
    lowerConj σ id = lowerEnvelope (weightInv σ) := by
  have h := lowerConj_idRpow_eq_of_continuousWithinAt σ hσ hcont one_pos
  simpa only [idRpow_one, weightPow_one, weightRpow_one] using h

lemma weightEquiv_lowerConj_idRpow (σ : ℝ≥0 → ℝ≥0) {α : ℝ} (hα : 0 < α) :
    WeightEquiv (lowerConj σ (idRpow α))
      (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) := by
  have hev : (fun t : ℝ≥0 ↦ (lowerConj σ (idRpow α) t : ℝ)) =ᶠ[atTop]
      (fun t : ℝ≥0 ↦ (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α t : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    rw [lowerConj_idRpow_pos σ hα ht]
  exact ⟨(Asymptotics.isBigO_refl _ _).congr' hev EventuallyEq.rfl,
    (Asymptotics.isBigO_refl _ _).congr' hev.symm EventuallyEq.rfl⟩

lemma isWeightFun_lowerEnvelope_idRpow {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    {α : ℝ} (hα : 0 < α) :
    IsWeightFun (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) := by
  set g := weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α
  have hconj : IsWeightFun (lowerConj σ (idRpow α)) :=
    hσ.lowerConj (isWeightFun_idRpow hα)
  have heq : ∀ t : ℝ≥0, 0 < t → g t = lowerConj σ (idRpow α) t :=
    fun t ht ↦ (lowerConj_idRpow_pos σ hα ht).symm
  have hg0 : g 0 = ⨅ s : {s : ℝ≥0 // 0 < s}, σ s :=
    weightRpow_lowerEnvelope_zero σ hα
  refine ⟨fun t₁ t₂ ht ↦ ?_, ?_⟩
  · rcases eq_or_ne t₁ 0 with rfl | ht₁
    · rcases eq_or_ne t₂ 0 with rfl | ht₂
      · exact le_rfl
      · have ht₂_pos : 0 < t₂ := pos_iff_ne_zero.2 ht₂
        rw [hg0, heq t₂ ht₂_pos, lowerConj_pos σ (idRpow α) ht₂_pos]
        exact le_ciInf fun s ↦ (ciInf_le (OrderBot.bddBelow _) s).trans le_self_add
    · have ht₁_pos : 0 < t₁ := pos_iff_ne_zero.2 ht₁
      have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le ht
      rw [heq t₁ ht₁_pos, heq t₂ ht₂_pos]
      exact hconj.monotone ht
  · refine hconj.tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    exact (heq t ht).symm

/-- Counterexample showing that the lower Legendre envelope identity can fail at `t = 0` when the
weight function `σ` is discontinuous at `0`: for `σ(t) = 0` (`t = 0`) and `t + 1` (`t > 0`),
`IsWeightFun σ` holds while `(σ ⋆̌ id)(0) = 0 ≠ 1 = (σ^ι)_⋆(0)`. -/
lemma lowerLegendregeneral_counterexample_at_zero :
    let σ : ℝ≥0 → ℝ≥0 := fun t ↦ if t = 0 then 0 else t + 1
    IsWeightFun σ ∧
      lowerConj σ (idRpow 1) 0 = 0 ∧
      lowerEnvelope (weightInv σ) 0 = 1 ∧
      lowerConj σ (idRpow 1) 0 ≠
        weightRpow (lowerEnvelope (weightPow (weightInv σ) 1)) 1 0 := by
  intro σ
  have hconj0 : lowerConj σ (idRpow 1) 0 = 0 := by
    rw [lowerConj_idRpow_zero σ one_pos]
    simp [σ]
  have henv0 : lowerEnvelope (weightInv σ) 0 = 1 := by
    rw [lowerEnvelope_def]
    refine le_antisymm ?_ (le_ciInf fun u ↦ ?_)
    · by_contra hlt
      push Not at hlt
      set L := ⨅ u : {u : ℝ≥0 // 0 < u}, (weightInv σ u.1 + (0 : ℝ≥0) * u.1)
      have hpos : 0 < L - 1 := tsub_pos_of_lt hlt
      set u : {u : ℝ≥0 // 0 < u} := ⟨2 / (L - 1), div_pos (by norm_num) hpos⟩
      have hle : L ≤ weightInv σ u.1 + (0 : ℝ≥0) * u.1 := ciInf_le
        (f := fun v : {v : ℝ≥0 // 0 < v} ↦ weightInv σ v.1 + (0 : ℝ≥0) * v.1)
        (OrderBot.bddBelow _) u
      have huinv0 : u.1⁻¹ ≠ 0 := inv_ne_zero u.2.ne'
      simp only [weightInv_apply, σ, huinv0, ↓reduceIte, zero_mul, add_zero] at hle
      have hval : u.1⁻¹ = (L - 1) / 2 := by simp [u]
      rw [hval] at hle
      have hhalf : (L - 1) / 2 + 1 < (L - 1) + 1 := by gcongr; exact half_lt_self hpos
      rw [tsub_add_cancel_of_le hlt.le] at hhalf
      exact not_lt_of_ge hle hhalf
    · have huinv0 : u.1⁻¹ ≠ 0 := inv_ne_zero u.2.ne'
      simp only [weightInv_apply, σ, huinv0, ↓reduceIte, zero_mul, add_zero]
      exact le_add_self
  have hne : lowerConj σ (idRpow 1) 0 ≠
      weightRpow (lowerEnvelope (weightPow (weightInv σ) 1)) 1 0 := by
    rw [weightPow_one, weightRpow_one, hconj0, henv0]
    exact zero_ne_one
  exact ⟨isWeightFun_jump_example, hconj0, henv0, hne⟩

/-! ### Preservation of weight relations (Lemma `lowertransformrelationlemma`) -/

private lemma lowerConj_le_mul_add {σ σ₁ τ τ₁ : ℝ≥0 → ℝ≥0} {C D₁ D₂ : ℝ} (hC : 0 < C)
    (hσ : ∀ u : ℝ≥0, (σ₁ u : ℝ) ≤ C * (σ u : ℝ) + D₁)
    (hτ : ∀ u : ℝ≥0, (τ₁ u : ℝ) ≤ C * (τ u : ℝ) + D₂) (t : ℝ≥0) :
    (lowerConj σ₁ τ₁ t : ℝ) ≤ C * (lowerConj σ τ t : ℝ) + (D₁ + D₂) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [lowerConj_zero, NNReal.coe_add]
    linarith [hσ 0, hτ 0]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    set b : ℝ≥0 := Real.toNNReal (((lowerConj σ₁ τ₁ t : ℝ) - (D₁ + D₂)) / C)
    have hb_le : b ≤ lowerConj σ τ t := by
      rw [lowerConj_pos σ τ ht]
      refine le_ciInf fun s ↦ ?_
      rw [← NNReal.coe_le_coe]
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      rw [div_le_iff₀ hC, NNReal.coe_add]
      have hinf : (lowerConj σ₁ τ₁ t : ℝ) ≤ (σ₁ s.1 : ℝ) + (τ₁ (t / s.1) : ℝ) := by
        exact_mod_cast lowerConj_le_add_div σ₁ τ₁ ht s.2
      linarith [hσ s.1, hτ (t / s.1)]
    have hbR : ((lowerConj σ₁ τ₁ t : ℝ) - (D₁ + D₂)) / C ≤ (lowerConj σ τ t : ℝ) :=
      (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 hb_le)
    rw [div_le_iff₀ hC] at hbR
    linarith

/-- Preservation of `WeightPreceq` under `lowerConj`. -/
lemma WeightPreceq.lowerConj {σ σ₁ τ τ₁ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hσ₁ : IsWeightFun σ₁) (hτ : IsWeightFun τ) (hτ₁ : IsWeightFun τ₁)
    (h₁ : WeightPreceq σ σ₁) (h₂ : WeightPreceq τ τ₁) :
    WeightPreceq (lowerConj σ τ) (lowerConj σ₁ τ₁) := by
  obtain ⟨C₁, hC₁, D₁, hD₁, hb₁⟩ := (weightPreceq_iff_exists hσ hσ₁).1 h₁
  obtain ⟨C₂, hC₂, D₂, hD₂, hb₂⟩ := (weightPreceq_iff_exists hτ hτ₁).1 h₂
  set C := max C₁ C₂
  have hC : 1 ≤ C := le_trans hC₁ (le_max_left _ _)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine (weightPreceq_iff_exists (hσ.lowerConj hτ) (hσ₁.lowerConj hτ₁)).2
    ⟨C, hC, D₁ + D₂, by linarith, lowerConj_le_mul_add hC0 (fun u ↦ ?_) (fun u ↦ ?_)⟩
  · calc (σ₁ u : ℝ) ≤ C₁ * (σ u : ℝ) + D₁ := hb₁ u
      _ ≤ C * (σ u : ℝ) + D₁ := by gcongr; exact le_max_left _ _
  · calc (τ₁ u : ℝ) ≤ C₂ * (τ u : ℝ) + D₂ := hb₂ u
      _ ≤ C * (τ u : ℝ) + D₂ := by gcongr; exact le_max_right _ _

/-- Congruence of `WeightEquiv` under `lowerConj`. -/
lemma WeightEquiv.lowerConj {σ σ₁ τ τ₁ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hσ₁ : IsWeightFun σ₁) (hτ : IsWeightFun τ) (hτ₁ : IsWeightFun τ₁)
    (h₁ : WeightEquiv σ σ₁) (h₂ : WeightEquiv τ τ₁) :
    WeightEquiv (lowerConj σ τ) (lowerConj σ₁ τ₁) :=
  ⟨h₁.1.lowerConj hσ hσ₁ hτ hτ₁ h₂.1, h₁.2.lowerConj hσ₁ hσ hτ₁ hτ h₂.2⟩

/-- Preservation of `WeightTriangle` under `lowerConj`. -/
lemma WeightTriangle.lowerConj {σ σ₁ τ τ₁ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hσ₁ : IsWeightFun σ₁) (hτ : IsWeightFun τ) (hτ₁ : IsWeightFun τ₁)
    (h₁ : WeightTriangle σ σ₁) (h₂ : WeightTriangle τ τ₁) :
    WeightTriangle (lowerConj σ τ) (lowerConj σ₁ τ₁) := by
  refine (weightTriangle_iff_forall_pos (hσ.lowerConj hτ) (hσ₁.lowerConj hτ₁)).2 fun c hc ↦ ?_
  obtain ⟨D₁, hD₁, hb₁⟩ := (weightTriangle_iff_forall_pos hσ hσ₁).1 h₁ c hc
  obtain ⟨D₂, hD₂, hb₂⟩ := (weightTriangle_iff_forall_pos hτ hτ₁).1 h₂ c hc
  exact ⟨D₁ + D₂, by linarith, lowerConj_le_mul_add hc hb₁ hb₂⟩

/-! ### Growth indices under `lowerConj` (Section 3.2) -/

private lemma hasPropP_lowerConj_of_hasPropP {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hPσ : HasPropP σ γ) (hPτ : HasPropP τ δ) :
    HasPropP (lowerConj σ τ) (γ + δ) := by
  obtain ⟨K₀₁, hK₀₁, hb₁⟩ := hasPropP_eventually_K_bound hσ hγ hPσ
  obtain ⟨K₀₂, hK₀₂, hb₂⟩ := hasPropP_eventually_K_bound hτ hδ hPτ
  set K := max K₀₁ K₀₂
  have hK : 1 < K := lt_of_lt_of_le hK₀₁ (le_max_left _ _)
  have hK0 : 0 < K := zero_lt_one.trans hK
  obtain ⟨ε₁, hε₁, H₁, hH₁, hbound₁⟩ := hb₁ K (le_max_left _ _)
  obtain ⟨ε₂, hε₂, H₂, hH₂, hbound₂⟩ := hb₂ K (le_max_right _ _)
  set ε := min ε₁ ε₂
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₁.1 hε₂.1, lt_of_le_of_lt (min_le_left _ _) hε₁.2⟩
  set H := H₁ + H₂
  have hH : 1 ≤ H := by linarith
  have hKε₁ : K ^ (1 - ε₁) ≤ K ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hK.le (by linarith [min_le_left ε₁ ε₂])
  have hKε₂ : K ^ (1 - ε₂) ≤ K ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hK.le (by linarith [min_le_right ε₁ ε₂])
  have hKε_nonneg : 0 ≤ K ^ (1 - ε) := Real.rpow_nonneg hK0.le _
  set r₁ := Real.toNNReal (K ^ γ)
  set r₂ := Real.toNNReal (K ^ δ)
  have hr₁ : 0 < r₁ := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hK0 γ)
  have hr₂ : 0 < r₂ := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hK0 δ)
  have hr_mul : Real.toNNReal (K ^ (γ + δ)) = r₁ * r₂ := by
    rw [Real.rpow_add hK0, Real.toNNReal_mul (Real.rpow_nonneg hK0.le γ)]
  refine (hasPropP_iff_exists_bound (hσ.lowerConj hτ) (γ + δ)).2 ⟨K, hK, ε, hε, H, hH, fun t ↦ ?_⟩
  rw [hr_mul]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [mul_zero, lowerConj_zero, NNReal.coe_add]
    have hσ0 : (σ 0 : ℝ) ≤ K ^ (1 - ε) * (σ 0 : ℝ) + H₁ := by
      calc (σ 0 : ℝ) = (σ (r₁ * 0) : ℝ) := by rw [mul_zero]
        _ ≤ K ^ (1 - ε₁) * (σ 0 : ℝ) + H₁ := hbound₁ 0
        _ ≤ K ^ (1 - ε) * (σ 0 : ℝ) + H₁ := by gcongr
    have hτ0 : (τ 0 : ℝ) ≤ K ^ (1 - ε) * (τ 0 : ℝ) + H₂ := by
      calc (τ 0 : ℝ) = (τ (r₂ * 0) : ℝ) := by rw [mul_zero]
        _ ≤ K ^ (1 - ε₂) * (τ 0 : ℝ) + H₂ := hbound₂ 0
        _ ≤ K ^ (1 - ε) * (τ 0 : ℝ) + H₂ := by gcongr
    linarith
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    have hKε_pos : 0 < K ^ (1 - ε) := Real.rpow_pos_of_pos hK0 _
    set b : ℝ≥0 := Real.toNNReal (((lowerConj σ τ (r₁ * r₂ * t) : ℝ) - H) / K ^ (1 - ε))
    have hb_le : b ≤ lowerConj σ τ t := by
      rw [lowerConj_pos σ τ ht]
      refine le_ciInf fun u ↦ ?_
      rw [← NNReal.coe_le_coe]
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      rw [div_le_iff₀ hKε_pos, NNReal.coe_add]
      set s : {s : ℝ≥0 // 0 < s} := ⟨r₁ * u.1, mul_pos hr₁ u.2⟩
      have hdiv : (r₁ * r₂ * t) / s.1 = r₂ * (t / u.1) := by
        dsimp only [s]
        rw [mul_assoc r₁ r₂ t, mul_div_mul_left _ _ hr₁.ne', mul_div_assoc]
      have hinf : (lowerConj σ τ (r₁ * r₂ * t) : ℝ) ≤
          (σ (r₁ * u.1) : ℝ) + (τ (r₂ * (t / u.1)) : ℝ) := by
        rw [← hdiv]
        exact_mod_cast lowerConj_le_add_div σ τ (mul_pos (mul_pos hr₁ hr₂) ht) s.2
      have h1 : (σ (r₁ * u.1) : ℝ) ≤ K ^ (1 - ε) * (σ u.1 : ℝ) + H₁ :=
        (hbound₁ u.1).trans (by gcongr)
      have h2 : (τ (r₂ * (t / u.1)) : ℝ) ≤ K ^ (1 - ε) * (τ (t / u.1) : ℝ) + H₂ :=
        (hbound₂ (t / u.1)).trans (by gcongr)
      linarith
    have hbR : ((lowerConj σ τ (r₁ * r₂ * t) : ℝ) - H) / K ^ (1 - ε) ≤
        (lowerConj σ τ t : ℝ) :=
      (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 hb_le)
    rw [div_le_iff₀ hKε_pos] at hbR
    linarith

private lemma hasPropP_lowerConj_left {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) {γ : ℝ} (hPσ : HasPropP σ γ) :
    HasPropP (lowerConj σ τ) γ := by
  obtain ⟨K, hK, ε, hε, H, hH, hbound⟩ := (hasPropP_iff_exists_bound hσ γ).1 hPσ
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hKε_ge_one : 1 ≤ K ^ (1 - ε) := Real.one_le_rpow hK.le (sub_pos.2 hε.2).le
  have hKε_pos : 0 < K ^ (1 - ε) := zero_lt_one.trans_le hKε_ge_one
  set r := Real.toNNReal (K ^ γ)
  have hr : 0 < r := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hK0 γ)
  refine (hasPropP_iff_exists_bound (hσ.lowerConj hτ) γ).2 ⟨K, hK, ε, hε, H, hH, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [mul_zero, lowerConj_zero, NNReal.coe_add]
    have hσ0 : (σ 0 : ℝ) ≤ K ^ (1 - ε) * (σ 0 : ℝ) + H := by simpa using hbound 0
    have hτ0 : (τ 0 : ℝ) ≤ K ^ (1 - ε) * (τ 0 : ℝ) :=
      le_mul_of_one_le_left (NNReal.coe_nonneg _) hKε_ge_one
    linarith
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    set b : ℝ≥0 := Real.toNNReal (((lowerConj σ τ (r * t) : ℝ) - H) / K ^ (1 - ε))
    have hb_le : b ≤ lowerConj σ τ t := by
      rw [lowerConj_pos σ τ ht]
      refine le_ciInf fun u ↦ ?_
      rw [← NNReal.coe_le_coe]
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      rw [div_le_iff₀ hKε_pos, NNReal.coe_add]
      set s : {s : ℝ≥0 // 0 < s} := ⟨r * u.1, mul_pos hr u.2⟩
      have hdiv : (r * t) / s.1 = t / u.1 := by
        dsimp only [s]; exact mul_div_mul_left t u.1 hr.ne'
      have hinf : (lowerConj σ τ (r * t) : ℝ) ≤ (σ (r * u.1) : ℝ) + (τ (t / u.1) : ℝ) := by
        rw [← hdiv]; exact_mod_cast lowerConj_le_add_div σ τ (mul_pos hr ht) s.2
      have hτu : (τ (t / u.1) : ℝ) ≤ K ^ (1 - ε) * (τ (t / u.1) : ℝ) :=
        le_mul_of_one_le_left (NNReal.coe_nonneg _) hKε_ge_one
      linarith [hbound u.1]
    have hbR : ((lowerConj σ τ (r * t) : ℝ) - H) / K ^ (1 - ε) ≤ (lowerConj σ τ t : ℝ) :=
      (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 hb_le)
    rw [div_le_iff₀ hKε_pos] at hbR
    linarith

private lemma hasPropP_lowerConj_right {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) {δ : ℝ} (hPτ : HasPropP τ δ) :
    HasPropP (lowerConj σ τ) δ := by
  rw [lowerConj_comm]
  exact hasPropP_lowerConj_left hτ hσ hPτ

private lemma hasPropPBar_lowerConj_of_hasPropPBar {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hPσ : HasPropPBar σ γ) (hPτ : HasPropPBar τ δ) :
    HasPropPBar (lowerConj σ τ) (γ + δ) := by
  obtain ⟨A₀₁, hA₀₁, hb₁⟩ := hasPropPBar_eventually_A_bound hσ hγ hPσ
  obtain ⟨A₀₂, hA₀₂, hb₂⟩ := hasPropPBar_eventually_A_bound hτ hδ hPτ
  set A := max A₀₁ A₀₂
  have hA : 1 < A := lt_of_lt_of_le hA₀₁ (le_max_left _ _)
  have hA0 : 0 < A := zero_lt_one.trans hA
  obtain ⟨ε₁, hε₁, H₁, hH₁, hbound₁⟩ := hb₁ A (le_max_left _ _)
  obtain ⟨ε₂, hε₂, H₂, hH₂, hbound₂⟩ := hb₂ A (le_max_right _ _)
  set ε := min ε₁ ε₂
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₁.1 hε₂.1, lt_of_le_of_lt (min_le_left _ _) hε₁.2⟩
  set H := H₁ + H₂
  have hH : 1 ≤ H := by linarith
  have hAε₁ : A ^ (1 + ε) ≤ A ^ (1 + ε₁) :=
    Real.rpow_le_rpow_of_exponent_le hA.le (by linarith [min_le_left ε₁ ε₂])
  have hAε₂ : A ^ (1 + ε) ≤ A ^ (1 + ε₂) :=
    Real.rpow_le_rpow_of_exponent_le hA.le (by linarith [min_le_right ε₁ ε₂])
  set r₁ := Real.toNNReal (A ^ γ)
  set r₂ := Real.toNNReal (A ^ δ)
  have hr₁ : 0 < r₁ := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hA0 γ)
  have hr₂ : 0 < r₂ := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hA0 δ)
  have hr_mul : Real.toNNReal (A ^ (γ + δ)) = r₁ * r₂ := by
    rw [Real.rpow_add hA0, Real.toNNReal_mul (Real.rpow_nonneg hA0.le γ)]
  refine (hasPropPBar_iff_exists_bound (hσ.lowerConj hτ) (γ + δ)).2
    ⟨A, hA, ε, hε, H, hH, fun t ↦ ?_⟩
  rw [hr_mul]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [mul_zero, lowerConj_zero, NNReal.coe_add]
    have hσ0 : A ^ (1 + ε) * (σ 0 : ℝ) - H₁ ≤ (σ 0 : ℝ) := by
      calc A ^ (1 + ε) * (σ 0 : ℝ) - H₁ ≤ A ^ (1 + ε₁) * (σ 0 : ℝ) - H₁ := by gcongr
        _ ≤ (σ (r₁ * 0) : ℝ) := hbound₁ 0
        _ = (σ 0 : ℝ) := by rw [mul_zero]
    have hτ0 : A ^ (1 + ε) * (τ 0 : ℝ) - H₂ ≤ (τ 0 : ℝ) := by
      calc A ^ (1 + ε) * (τ 0 : ℝ) - H₂ ≤ A ^ (1 + ε₂) * (τ 0 : ℝ) - H₂ := by gcongr
        _ ≤ (τ (r₂ * 0) : ℝ) := hbound₂ 0
        _ = (τ 0 : ℝ) := by rw [mul_zero]
    linarith
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    have hAε_pos : 0 < A ^ (1 + ε) := Real.rpow_pos_of_pos hA0 _
    set b : ℝ≥0 := Real.toNNReal ((A ^ (1 + ε) * (lowerConj σ τ t : ℝ) - H))
    have hb_le : b ≤ lowerConj σ τ (r₁ * r₂ * t) := by
      rw [lowerConj_pos σ τ (mul_pos (mul_pos hr₁ hr₂) ht)]
      refine le_ciInf fun s ↦ ?_
      rw [← NNReal.coe_le_coe]
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      rw [NNReal.coe_add]
      set u : ℝ≥0 := s.1 / r₁
      have hu : 0 < u := div_pos s.2 hr₁
      have hs_eq : r₁ * u = s.1 := mul_div_cancel₀ s.1 hr₁.ne'
      have hdiv : (r₁ * r₂ * t) / s.1 = r₂ * (t / u) := by
        rw [← hs_eq, mul_assoc r₁ r₂ t, mul_div_mul_left _ _ hr₁.ne', mul_div_assoc]
      have hinf : (lowerConj σ τ t : ℝ) ≤ (σ u : ℝ) + (τ (t / u) : ℝ) := by
        exact_mod_cast lowerConj_le_add_div σ τ ht hu
      have h1 : A ^ (1 + ε) * (σ u : ℝ) - H₁ ≤ (σ s.1 : ℝ) := by
        rw [← hs_eq]
        exact (by gcongr : A ^ (1 + ε) * (σ u : ℝ) - H₁ ≤ A ^ (1 + ε₁) * (σ u : ℝ) - H₁).trans
          (hbound₁ u)
      have h2 : A ^ (1 + ε) * (τ (t / u) : ℝ) - H₂ ≤ (τ ((r₁ * r₂ * t) / s.1) : ℝ) := by
        rw [hdiv]
        exact (by gcongr : A ^ (1 + ε) * (τ (t / u) : ℝ) - H₂ ≤
          A ^ (1 + ε₂) * (τ (t / u) : ℝ) - H₂).trans (hbound₂ (t / u))
      have hmul_le : A ^ (1 + ε) * (lowerConj σ τ t : ℝ) ≤
          A ^ (1 + ε) * ((σ u : ℝ) + (τ (t / u) : ℝ)) :=
        mul_le_mul_of_nonneg_left hinf hAε_pos.le
      linarith
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 hb_le)

/-- Lower growth index inequality `γ(σ) + γ(τ) ≤ γ(σ ⋆̌ τ)` for positive indices. -/
lemma lowertransformindexthm_i {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hσ_pos : 0 < gammaIndex σ) (hτ_pos : 0 < gammaIndex τ) :
    gammaIndex σ + gammaIndex τ ≤ gammaIndex (lowerConj σ τ) := by
  refine le_of_forall_lt fun z hz ↦ ?_
  have hz_ne : z ≠ ⊤ := (lt_of_lt_of_le hz le_top).ne
  rcases eq_or_ne (gammaIndex σ) ⊤ with ha | ha
  · have hσ_all : ∀ γ : ℝ, 0 < γ → HasPropP σ γ := fun γ hγ ↦
      (ofReal_lt_gammaIndex_iff hσ hγ).1 (ha ▸ ENNReal.ofReal_lt_top)
    rw [gammaIndex_def, lt_sSup_iff] at hτ_pos
    obtain ⟨_, ⟨δ, hδ, hPτ, rfl⟩, _⟩ := hτ_pos
    set γ := z.toReal + 1
    have hγ : 0 < γ := by dsimp only [γ]; linarith [ENNReal.toReal_nonneg (a := z)]
    have hz_lt : z < ENNReal.ofReal (γ + δ) := by
      rw [← ENNReal.ofReal_toReal hz_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos hγ hδ)).2 (by dsimp only [γ]; linarith)
    exact hz_lt.trans_le
      (le_sSup ⟨γ + δ, add_pos hγ hδ,
        hasPropP_lowerConj_of_hasPropP hσ hτ hγ hδ (hσ_all γ hγ) hPτ, rfl⟩)
  · rcases eq_or_ne (gammaIndex τ) ⊤ with hb | hb
    · have hτ_all : ∀ δ : ℝ, 0 < δ → HasPropP τ δ := fun δ hδ ↦
        (ofReal_lt_gammaIndex_iff hτ hδ).1 (hb ▸ ENNReal.ofReal_lt_top)
      rw [gammaIndex_def, lt_sSup_iff] at hσ_pos
      obtain ⟨_, ⟨γ, hγ, hPσ, rfl⟩, _⟩ := hσ_pos
      set δ := z.toReal + 1
      have hδ : 0 < δ := by dsimp only [δ]; linarith [ENNReal.toReal_nonneg (a := z)]
      have hz_lt : z < ENNReal.ofReal (γ + δ) := by
        rw [← ENNReal.ofReal_toReal hz_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (add_pos hγ hδ)).2 (by dsimp only [δ]; linarith)
      exact hz_lt.trans_le
        (le_sSup ⟨γ + δ, add_pos hγ hδ,
          hasPropP_lowerConj_of_hasPropP hσ hτ hγ hδ hPσ (hτ_all δ hδ), rfl⟩)
    · have ha_pos : 0 < (gammaIndex σ).toReal := ENNReal.toReal_pos hσ_pos.ne' ha
      have hb_pos : 0 < (gammaIndex τ).toReal := ENNReal.toReal_pos hτ_pos.ne' hb
      have hz_ltR : z.toReal < (gammaIndex σ).toReal + (gammaIndex τ).toReal := by
        rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_toReal hz_ne] at hz
        exact (ENNReal.ofReal_lt_ofReal_iff (add_pos ha_pos hb_pos)).1 hz
      set ε := ((gammaIndex σ).toReal + (gammaIndex τ).toReal - z.toReal) / 2
      have hε : 0 < ε := half_pos (sub_pos.2 hz_ltR)
      set γ := max ((gammaIndex σ).toReal - ε / 2) ((gammaIndex σ).toReal / 2)
      set δ := max ((gammaIndex τ).toReal - ε / 2) ((gammaIndex τ).toReal / 2)
      have hγ_pos : 0 < γ := lt_of_lt_of_le (half_pos ha_pos) (le_max_right _ _)
      have hδ_pos : 0 < δ := lt_of_lt_of_le (half_pos hb_pos) (le_max_right _ _)
      have hγ_lt : γ < (gammaIndex σ).toReal :=
        max_lt (sub_lt_self _ (half_pos hε)) (half_lt_self ha_pos)
      have hδ_lt : δ < (gammaIndex τ).toReal :=
        max_lt (sub_lt_self _ (half_pos hε)) (half_lt_self hb_pos)
      have hPσ : HasPropP σ γ := by
        refine (ofReal_lt_gammaIndex_iff hσ hγ_pos).1 ?_
        rw [← ENNReal.ofReal_toReal ha]
        exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).2 hγ_lt
      have hPτ : HasPropP τ δ := by
        refine (ofReal_lt_gammaIndex_iff hτ hδ_pos).1 ?_
        rw [← ENNReal.ofReal_toReal hb]
        exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).2 hδ_lt
      have hz_lt_sum : z < ENNReal.ofReal (γ + δ) := by
        rw [← ENNReal.ofReal_toReal hz_ne]
        refine (ENNReal.ofReal_lt_ofReal_iff (add_pos hγ_pos hδ_pos)).2 ?_
        have h1 : (gammaIndex σ).toReal - ε / 2 ≤ γ := le_max_left _ _
        have h2 : (gammaIndex τ).toReal - ε / 2 ≤ δ := le_max_left _ _
        dsimp only [ε] at h1 h2
        linarith
      exact hz_lt_sum.trans_le
        (le_sSup ⟨γ + δ, add_pos hγ_pos hδ_pos,
          hasPropP_lowerConj_of_hasPropP hσ hτ hγ_pos hδ_pos hPσ hPτ, rfl⟩)

/-- Upper growth index inequality `γ̄(σ ⋆̌ τ) ≤ γ̄(σ) + γ̄(τ)` for finite upper indices. -/
lemma lowertransformindexthm_ii {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hσ_top : gammaBarIndex σ < ⊤) (hτ_top : gammaBarIndex τ < ⊤) :
    gammaBarIndex (lowerConj σ τ) ≤ gammaBarIndex σ + gammaBarIndex τ := by
  refine le_of_forall_gt fun z hz ↦ ?_
  rcases eq_or_ne z ⊤ with rfl | hz_ne
  · set γ := (gammaBarIndex σ).toReal + 1
    set δ := (gammaBarIndex τ).toReal + 1
    have hγ : 0 < γ := by dsimp only [γ]; linarith [ENNReal.toReal_nonneg (a := gammaBarIndex σ)]
    have hδ : 0 < δ := by dsimp only [δ]; linarith [ENNReal.toReal_nonneg (a := gammaBarIndex τ)]
    have hPσ : HasPropPBar σ γ := by
      refine (gammaBarIndex_lt_ofReal_iff hσ hγ).1 ?_
      rw [← ENNReal.ofReal_toReal hσ_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 (by dsimp only [γ]; linarith)
    have hPτ : HasPropPBar τ δ := by
      refine (gammaBarIndex_lt_ofReal_iff hτ hδ).1 ?_
      rw [← ENNReal.ofReal_toReal hτ_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by dsimp only [δ]; linarith)
    exact lt_of_le_of_lt
      (sInf_le ⟨γ + δ, add_pos hγ hδ,
        hasPropPBar_lowerConj_of_hasPropPBar hσ hτ hγ hδ hPσ hPτ, rfl⟩)
      ENNReal.ofReal_lt_top
  · have hz_pos : 0 < z.toReal := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hz).ne' hz_ne
    have hz_gtR : (gammaBarIndex σ).toReal + (gammaBarIndex τ).toReal < z.toReal := by
      rw [← ENNReal.ofReal_toReal hσ_top.ne, ← ENNReal.ofReal_toReal hτ_top.ne,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_toReal hz_ne] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff hz_pos).1 hz
    set ε := (z.toReal - ((gammaBarIndex σ).toReal + (gammaBarIndex τ).toReal)) / 2
    have hε : 0 < ε := half_pos (sub_pos.2 hz_gtR)
    set γ := (gammaBarIndex σ).toReal + ε
    set δ := (gammaBarIndex τ).toReal + ε
    have hγ : 0 < γ := by
      dsimp only [γ]; linarith [ENNReal.toReal_nonneg (a := gammaBarIndex σ)]
    have hδ : 0 < δ := by
      dsimp only [δ]; linarith [ENNReal.toReal_nonneg (a := gammaBarIndex τ)]
    have hPσ : HasPropPBar σ γ := by
      refine (gammaBarIndex_lt_ofReal_iff hσ hγ).1 ?_
      rw [← ENNReal.ofReal_toReal hσ_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 (by dsimp only [γ]; linarith)
    have hPτ : HasPropPBar τ δ := by
      refine (gammaBarIndex_lt_ofReal_iff hτ hδ).1 ?_
      rw [← ENNReal.ofReal_toReal hτ_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by dsimp only [δ]; linarith)
    have hsum_eq : ENNReal.ofReal (γ + δ) = z := by
      have h : γ + δ = z.toReal := by dsimp only [γ, δ, ε]; ring
      rw [h, ENNReal.ofReal_toReal hz_ne]
    rw [← hsum_eq]
    exact (gammaBarIndex_lt_ofReal_iff (hσ.lowerConj hτ) (add_pos hγ hδ)).2
      (hasPropPBar_lowerConj_of_hasPropPBar hσ hτ hγ hδ hPσ hPτ)

/-- Unrestricted lower growth index inequality `γ(σ) + γ(τ) ≤ γ(σ ⋆̌ τ)` for arbitrary weight
functions. -/
lemma gammaIndex_add_le_gammaIndex_lowerConj {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) :
    gammaIndex σ + gammaIndex τ ≤ gammaIndex (lowerConj σ τ) := by
  rcases eq_or_ne (gammaIndex σ) 0 with hσ0 | hσ0
  · rw [hσ0, zero_add]
    refine le_of_forall_lt fun x hx ↦ ?_
    rw [gammaIndex_def, lt_sSup_iff] at hx
    obtain ⟨_, ⟨δ, hδ, hPτ, rfl⟩, hlt⟩ := hx
    exact hlt.trans_le (le_sSup ⟨δ, hδ, hasPropP_lowerConj_right hσ hτ hPτ, rfl⟩)
  · rcases eq_or_ne (gammaIndex τ) 0 with hτ0 | hτ0
    · rw [hτ0, add_zero]
      refine le_of_forall_lt fun x hx ↦ ?_
      rw [gammaIndex_def, lt_sSup_iff] at hx
      obtain ⟨_, ⟨γ, hγ, hPσ, rfl⟩, hlt⟩ := hx
      exact hlt.trans_le (le_sSup ⟨γ, hγ, hasPropP_lowerConj_left hσ hτ hPσ, rfl⟩)
    · exact lowertransformindexthm_i hσ hτ (pos_iff_ne_zero.2 hσ0) (pos_iff_ne_zero.2 hτ0)

lemma gammaIndex_lowerConj_eq_top_of_left {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (h : gammaIndex σ = ⊤) :
    gammaIndex (lowerConj σ τ) = ⊤ := by
  rw [eq_top_iff, ← h]
  exact le_trans le_self_add (gammaIndex_add_le_gammaIndex_lowerConj hσ hτ)

lemma gammaIndex_lowerConj_eq_top_of_right {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (h : gammaIndex τ = ⊤) :
    gammaIndex (lowerConj σ τ) = ⊤ := by
  rw [eq_top_iff, ← h]
  exact le_trans le_add_self (gammaIndex_add_le_gammaIndex_lowerConj hσ hτ)

lemma gammaIndex_lowerConj_eq_top_of_left_or_right {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (h : gammaIndex σ = ⊤ ∨ gammaIndex τ = ⊤) :
    gammaIndex (lowerConj σ τ) = ⊤ := by
  rcases h with h | h
  · exact gammaIndex_lowerConj_eq_top_of_left hσ hτ h
  · exact gammaIndex_lowerConj_eq_top_of_right hσ hτ h

/-- Unrestricted upper growth index inequality `γ̄(σ ⋆̌ τ) ≤ γ̄(σ) + γ̄(τ)` for arbitrary weight
functions. -/
lemma gammaBarIndex_lowerConj_le_add {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) :
    gammaBarIndex (lowerConj σ τ) ≤ gammaBarIndex σ + gammaBarIndex τ := by
  rcases eq_or_ne (gammaBarIndex σ) ⊤ with hσt | hσt
  · rw [hσt, top_add]; exact le_top
  · rcases eq_or_ne (gammaBarIndex τ) ⊤ with hτt | hτt
    · rw [hτt, add_top]; exact le_top
    · exact lowertransformindexthm_ii hσ hτ (lt_top_iff_ne_top.2 hσt) (lt_top_iff_ne_top.2 hτt)

lemma gammaIndex_lowerEnvelope_idRpow_eq {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    {α : ℝ} (hα : 0 < α) :
    gammaIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) =
      gammaIndex (lowerConj σ (idRpow α)) :=
  gammaIndex_congr (isWeightFun_lowerEnvelope_idRpow hσ hα)
    (hσ.lowerConj (isWeightFun_idRpow hα)) (weightEquiv_lowerConj_idRpow σ hα).symm

lemma gammaBarIndex_lowerEnvelope_idRpow_eq {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    {α : ℝ} (hα : 0 < α) :
    gammaBarIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) =
      gammaBarIndex (lowerConj σ (idRpow α)) :=
  gammaBarIndex_congr (isWeightFun_lowerEnvelope_idRpow hσ hα)
    (hσ.lowerConj (isWeightFun_idRpow hα)) (weightEquiv_lowerConj_idRpow σ hα).symm

/-- Lower growth index bound for the lower Legendre envelope when `γ(σ) > 0`. -/
lemma lowertransformindexcor_i_lower {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hσ_pos : 0 < gammaIndex σ) {α : ℝ} (hα : 0 < α) :
    gammaIndex σ + ENNReal.ofReal α ≤
      gammaIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) := by
  have hid_pos : 0 < gammaIndex (idRpow α) := by
    rw [gammaIndex_idRpow hα]; exact ENNReal.ofReal_pos.2 hα
  rw [gammaIndex_lowerEnvelope_idRpow_eq hσ hα, ← gammaIndex_idRpow hα]
  exact lowertransformindexthm_i hσ (isWeightFun_idRpow hα) hσ_pos hid_pos

/-- Upper growth index bound for the lower Legendre envelope when `γ̄(σ) < ⊤`. -/
lemma lowertransformindexcor_i_upper {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hσ_top : gammaBarIndex σ < ⊤) {α : ℝ} (hα : 0 < α) :
    gammaBarIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) ≤
      gammaBarIndex σ + ENNReal.ofReal α := by
  have hid_top : gammaBarIndex (idRpow α) < ⊤ := by
    rw [gammaBarIndex_idRpow hα]; exact ENNReal.ofReal_lt_top
  rw [gammaBarIndex_lowerEnvelope_idRpow_eq hσ hα, ← gammaBarIndex_idRpow hα]
  exact lowertransformindexthm_ii hσ (isWeightFun_idRpow hα) hσ_top hid_top

/-- Unrestricted lower growth index bound for the lower Legendre envelope without assuming
`0 < γ(σ)` or continuity of `σ` at `0`. -/
lemma gammaIndex_add_le_gammaIndex_lowerEnvelope {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    {α : ℝ} (hα : 0 < α) :
    gammaIndex σ + ENNReal.ofReal α ≤
      gammaIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) := by
  rw [gammaIndex_lowerEnvelope_idRpow_eq hσ hα, ← gammaIndex_idRpow hα]
  exact gammaIndex_add_le_gammaIndex_lowerConj hσ (isWeightFun_idRpow hα)

/-- Unrestricted upper growth index bound for the lower Legendre envelope without assuming
`γ̄(σ) < ⊤` or continuity of `σ` at `0`. -/
lemma gammaBarIndex_lowerEnvelope_le_add {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    {α : ℝ} (hα : 0 < α) :
    gammaBarIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) ≤
      gammaBarIndex σ + ENNReal.ofReal α := by
  rw [gammaBarIndex_lowerEnvelope_idRpow_eq hσ hα, ← gammaBarIndex_idRpow hα]
  exact gammaBarIndex_lowerConj_le_add hσ (isWeightFun_idRpow hα)

/-- Additivity of matching finite positive growth indices under `lowerConj`. -/
lemma lowertransformindexcor_ii {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hσ_pos : 0 < gammaIndex σ) (hσ_eq : gammaIndex σ = gammaBarIndex σ)
    (hσ_top : gammaBarIndex σ < ⊤)
    (hτ_pos : 0 < gammaIndex τ) (hτ_eq : gammaIndex τ = gammaBarIndex τ)
    (hτ_top : gammaBarIndex τ < ⊤) :
    gammaIndex σ + gammaIndex τ = gammaIndex (lowerConj σ τ) ∧
      gammaIndex (lowerConj σ τ) = gammaBarIndex (lowerConj σ τ) ∧
      gammaBarIndex (lowerConj σ τ) = gammaBarIndex σ + gammaBarIndex τ := by
  have h1 : gammaIndex σ + gammaIndex τ ≤ gammaIndex (lowerConj σ τ) :=
    lowertransformindexthm_i hσ hτ hσ_pos hτ_pos
  have h2 : gammaIndex (lowerConj σ τ) ≤ gammaBarIndex (lowerConj σ τ) :=
    gammaIndex_le_gammaBarIndex (hσ.lowerConj hτ)
  have h3 : gammaBarIndex (lowerConj σ τ) ≤ gammaBarIndex σ + gammaBarIndex τ :=
    lowertransformindexthm_ii hσ hτ hσ_top hτ_top
  have h4 : gammaBarIndex σ + gammaBarIndex τ = gammaIndex σ + gammaIndex τ := by
    rw [hσ_eq, hτ_eq]
  have h123 : gammaIndex σ + gammaIndex τ = gammaBarIndex (lowerConj σ τ) :=
    le_antisymm (h1.trans h2) (h3.trans_eq h4)
  have h1_eq : gammaIndex σ + gammaIndex τ = gammaIndex (lowerConj σ τ) :=
    le_antisymm h1 (h2.trans_eq h123.symm)
  exact ⟨h1_eq, h1_eq.symm.trans h123, h123.symm.trans h4.symm⟩

/-- Unrestricted additivity when `γ(σ) = γ̄(σ)` and `γ(τ) = γ̄(τ)` in `ℝ≥0∞`. -/
lemma gammaIndex_lowerConj_eq_of_eq_gammaBarIndex {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hσ_eq : gammaIndex σ = gammaBarIndex σ) (hτ_eq : gammaIndex τ = gammaBarIndex τ) :
    gammaIndex σ + gammaIndex τ = gammaIndex (lowerConj σ τ) ∧
      gammaIndex (lowerConj σ τ) = gammaBarIndex (lowerConj σ τ) ∧
      gammaBarIndex (lowerConj σ τ) = gammaBarIndex σ + gammaBarIndex τ := by
  have h1 : gammaIndex σ + gammaIndex τ ≤ gammaIndex (lowerConj σ τ) :=
    gammaIndex_add_le_gammaIndex_lowerConj hσ hτ
  have h2 : gammaIndex (lowerConj σ τ) ≤ gammaBarIndex (lowerConj σ τ) :=
    gammaIndex_le_gammaBarIndex (hσ.lowerConj hτ)
  have h3 : gammaBarIndex (lowerConj σ τ) ≤ gammaBarIndex σ + gammaBarIndex τ :=
    gammaBarIndex_lowerConj_le_add hσ hτ
  have h4 : gammaBarIndex σ + gammaBarIndex τ = gammaIndex σ + gammaIndex τ := by
    rw [hσ_eq, hτ_eq]
  have h123 : gammaIndex σ + gammaIndex τ = gammaBarIndex (lowerConj σ τ) :=
    le_antisymm (h1.trans h2) (h3.trans_eq h4)
  have h1_eq : gammaIndex σ + gammaIndex τ = gammaIndex (lowerConj σ τ) :=
    le_antisymm h1 (h2.trans_eq h123.symm)
  exact ⟨h1_eq, h1_eq.symm.trans h123, h123.symm.trans h4.symm⟩

/-- Exact index shift `γ(σ) + α = γ(((σ^ι)^α)_⋆^{1/α}) = γ̄(((σ^ι)^α)_⋆^{1/α})` for finite
positive equal indices. -/
lemma lowertransformindexcorequ {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hσ_pos : 0 < gammaIndex σ) (hσ_eq : gammaIndex σ = gammaBarIndex σ)
    (hσ_top : gammaBarIndex σ < ⊤) {α : ℝ} (hα : 0 < α) :
    gammaIndex σ + ENNReal.ofReal α =
        gammaIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) ∧
      gammaIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) =
        gammaBarIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) := by
  have hid_pos : 0 < gammaIndex (idRpow α) := by
    rw [gammaIndex_idRpow hα]; exact ENNReal.ofReal_pos.2 hα
  have hid_eq : gammaIndex (idRpow α) = gammaBarIndex (idRpow α) := by
    rw [gammaIndex_idRpow hα, gammaBarIndex_idRpow hα]
  have hid_top : gammaBarIndex (idRpow α) < ⊤ := by
    rw [gammaBarIndex_idRpow hα]; exact ENNReal.ofReal_lt_top
  obtain ⟨h1, h2, _⟩ := lowertransformindexcor_ii hσ (isWeightFun_idRpow hα)
    hσ_pos hσ_eq hσ_top hid_pos hid_eq hid_top
  rw [gammaIndex_idRpow hα] at h1
  rw [gammaIndex_lowerEnvelope_idRpow_eq hσ hα, gammaBarIndex_lowerEnvelope_idRpow_eq hσ hα]
  exact ⟨h1, h2⟩

/-- Unrestricted index shift for the lower Legendre envelope when `γ(σ) = γ̄(σ)` in `ℝ≥0∞`. -/
lemma gammaIndex_lowerEnvelope_eq_of_eq_gammaBarIndex {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hσ_eq : gammaIndex σ = gammaBarIndex σ) {α : ℝ} (hα : 0 < α) :
    gammaIndex σ + ENNReal.ofReal α =
        gammaIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) ∧
      gammaIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) =
        gammaBarIndex (weightRpow (lowerEnvelope (weightPow (weightInv σ) α)) α) := by
  have hid_eq : gammaIndex (idRpow α) = gammaBarIndex (idRpow α) := by
    rw [gammaIndex_idRpow hα, gammaBarIndex_idRpow hα]
  obtain ⟨h1, h2, _⟩ := gammaIndex_lowerConj_eq_of_eq_gammaBarIndex hσ (isWeightFun_idRpow hα)
    hσ_eq hid_eq
  rw [gammaIndex_idRpow hα] at h1
  rw [gammaIndex_lowerEnvelope_idRpow_eq hσ hα, gammaBarIndex_lowerEnvelope_idRpow_eq hσ hα]
  exact ⟨h1, h2⟩

/-- Exact index additivity `α + β = γ(id^{1/α} ⋆̌ id^{1/β}) = γ̄(id^{1/α} ⋆̌ id^{1/β})`
for Gevrey-type power weights. -/
lemma gevrey_add_indices {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ENNReal.ofReal (α + β) = gammaIndex (lowerConj (idRpow α) (idRpow β)) ∧
      gammaIndex (lowerConj (idRpow α) (idRpow β)) =
        gammaBarIndex (lowerConj (idRpow α) (idRpow β)) := by
  have hα_pos : 0 < gammaIndex (idRpow α) := by
    rw [gammaIndex_idRpow hα]; exact ENNReal.ofReal_pos.2 hα
  have hβ_pos : 0 < gammaIndex (idRpow β) := by
    rw [gammaIndex_idRpow hβ]; exact ENNReal.ofReal_pos.2 hβ
  have hα_eq : gammaIndex (idRpow α) = gammaBarIndex (idRpow α) := by
    rw [gammaIndex_idRpow hα, gammaBarIndex_idRpow hα]
  have hβ_eq : gammaIndex (idRpow β) = gammaBarIndex (idRpow β) := by
    rw [gammaIndex_idRpow hβ, gammaBarIndex_idRpow hβ]
  have hα_top : gammaBarIndex (idRpow α) < ⊤ := by
    rw [gammaBarIndex_idRpow hα]; exact ENNReal.ofReal_lt_top
  have hβ_top : gammaBarIndex (idRpow β) < ⊤ := by
    rw [gammaBarIndex_idRpow hβ]; exact ENNReal.ofReal_lt_top
  obtain ⟨h1, h2, _⟩ := lowertransformindexcor_ii (isWeightFun_idRpow hα) (isWeightFun_idRpow hβ)
    hα_pos hα_eq hα_top hβ_pos hβ_eq hβ_top
  rw [gammaIndex_idRpow hα, gammaIndex_idRpow hβ, ← ENNReal.ofReal_add hα.le hβ.le] at h1
  exact ⟨h1, h2⟩

lemma gammaIndex_lowerConj_congr {σ σ₁ τ τ₁ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hσ₁ : IsWeightFun σ₁) (hτ : IsWeightFun τ) (hτ₁ : IsWeightFun τ₁)
    (h₁ : WeightEquiv σ σ₁) (h₂ : WeightEquiv τ τ₁) :
    gammaIndex (lowerConj σ τ) = gammaIndex (lowerConj σ₁ τ₁) :=
  gammaIndex_congr (hσ.lowerConj hτ) (hσ₁.lowerConj hτ₁) (h₁.lowerConj hσ hσ₁ hτ hτ₁ h₂)

lemma gammaBarIndex_lowerConj_congr {σ σ₁ τ τ₁ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hσ₁ : IsWeightFun σ₁) (hτ : IsWeightFun τ) (hτ₁ : IsWeightFun τ₁)
    (h₁ : WeightEquiv σ σ₁) (h₂ : WeightEquiv τ τ₁) :
    gammaBarIndex (lowerConj σ τ) = gammaBarIndex (lowerConj σ₁ τ₁) :=
  gammaBarIndex_congr (hσ.lowerConj hτ) (hσ₁.lowerConj hτ₁) (h₁.lowerConj hσ hσ₁ hτ hτ₁ h₂)

end Papers.arxiv_2505_07497
end
