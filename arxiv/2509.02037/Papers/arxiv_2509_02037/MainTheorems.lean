module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeon Cho, Byung-Hoon Hwang, Myeong-Su
   Lee, Seok-Bae Yun, "Relativistic BGK model for reactive gas mixtures", arXiv:2509.02037 (v1),
   https://arxiv.org/abs/2509.02037, DOI: https://doi.org/10.3934/krm.2026018. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02037.Defs
public import Papers.arxiv_2509_02037.LorentzInvariance
public import Papers.arxiv_2509_02037.BesselMoments
public import Papers.arxiv_2509_02037.PropositionJF1
public import Papers.arxiv_2509_02037.RootLemmaAndDomain
public import Papers.arxiv_2509_02037.PropositionJF2
public import Papers.arxiv_2509_02037.HTheorem

import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence and Classification of Reactive Jüttner Attractors and Intended-Domain Witnesses

This module completes Section 3 of `arXiv:2509.02037v1` under standard Lean axioms, establishing
existence in the non-generic case `ξ(β#) = 0`, uniqueness of the coupled parameter pair in the
generic case `ξ(β#) ≠ 0`, the full existence and classification theorem for the reactive Jüttner
attractor, concrete 3D relativistic non-vacuity witnesses with strict entropy dissipation, and
compiled proof-step discrepancy witnesses.

## Main declarations

* `feasibleMuDomain_eq_interval`, `strictMonoOn_muRelLHS_betaSharp`, `range_muRelLHS_betaSharp`,
  `remark_nonGeneric_existsUnique_on_betaSharp`, `remark_nonGeneric_exists`: interval structure
  of `D_μ`, strict monotonicity and `(0, ∞)` range of the reduced mass-action ratio at `β#`, and
  existence of a feasible chemical potential `μ̃₀ ∈ D_μ` when `ξ(β#) = 0`.
* `generic_coupledSystem_iff`, `generic_existsUnique_coupledSystem`: equivalence with the
  single-variable `Φ(β̃)` reduction and unique solvability of the coupled `(μ̃₀, β̃)` system on
  `D` when `ξ(β#) ≠ 0`.
* `theorem_JF3_generic`, `theorem_JF3_nonGeneric_on_betaSharp`, `theorem_JF3`: main existence,
  explicit four-velocity and chemical-potential determination, generic uniqueness, and
  non-generic solvability for the reactive Jüttner equilibrium parameters `(μ̃, Ũ, β̃)`.
* `restJuttnerFamily`, `betaSharp_restJuttnerFamily`,
  `intended_domain_generic_strict_dissipation_witness`,
  `intended_domain_nonGeneric_strict_dissipation_witness`: concrete 3D rest-frame scaled
  Maxwell–Jüttner mixtures inhabiting both generic (`ξ(β#) ≠ 0`, unequal masses, `Δm > 0`) and
  non-generic (`ξ(β#) = 0`, unequal masses) branches together with strict H-theorem dissipation.
* `errata_line439_mTildeIntegral_factor_two_false`,
  `errata_line469_550_negative_massDefect_signs`: self-contained counterexamples on genuine
  positive 3D relativistic distributions documenting two intermediate proof-step formula signs/
  prefactors while confirming that all main statements hold unchanged.

## Source correspondence

* `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`:
  Remark 3.2 (`\label{remark}`, L561–566) ↔ `remark_nonGeneric_existsUnique_on_betaSharp`,
  `remark_nonGeneric_exists`; Theorem 3.3 (`\label{JF3}`, L569–592) ↔ `theorem_JF3`.

## Formalization Notes

* Line 439 displays `(2 π m_i c / (c β̃)) K_1(m_i c² β̃)` for `M̃_i(β̃)`, missing a factor of `2`
  relative to line 438 (`4 π m_i / β̃ * K_1(m_i c² β̃)`, see `mTildeIntegral_eq_besselK_one` and
  `errata_line439_mTildeIntegral_factor_two_false`); the factor cancels in `M_i / M̃_i` on line
  450 because `(K_2 - K_0)(z) = (2 / z) K_1(z)`.
* Lines 469 and 504–555 state that `C_∞` is positive when `Δm ≠ 0` and assume `Δm > 0` without
  loss of generality on an unbounded interval `D_β = (β_l, ∞)` to write `L_1 = ∞`. For `Δm < 0`
  (`errata_line469_550_negative_massDefect_signs`), `C_∞ < 0`, `D_β = (β_l, ∞)` genuinely occurs,
  and `mTildeProdRatio → 0` (`L_1 = 0`) while `Φ(β̃) → +∞` as `β̃ → β_l⁺`, so the range of `Φ`
  remains `(0, ∞)` and Proposition 3.2 and Theorem 3.3 hold verbatim.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2509_02037

/-! ### Chemical-potential order bijection and non-generic solvability on `D_μ` -/

/-- Strict monotonicity of `μ ↦ mTildeIntegral c m β * juttnerCoeff h g μ β` for positive
physical parameters and inverse temperature `0 < β`. -/
theorem strictMono_mTildeIntegral_mul_juttnerCoeff {c h m g β : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : 0 < m) (hg : 0 < g) (hβ : 0 < β) :
    StrictMono (fun μ : ℝ ↦ mTildeIntegral c m β * juttnerCoeff h g μ β) := by
  intro μ₁ μ₂ hlt
  simp only [juttnerCoeff_apply, ← mul_assoc]
  have hK : 0 < mTildeIntegral c m β * (g / h ^ 3) :=
    mul_pos (mTildeIntegral_pos hc hm hβ) (div_pos hg (pow_pos hh 3))
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hβ)) hK

private def invJuttnerTerm (c h m g β y : ℝ) : ℝ :=
  Real.log (y / (mTildeIntegral c m β * (g / h ^ 3))) / β

private lemma rightInv_invJuttnerTerm {c h m g β y : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : 0 < m) (hg : 0 < g) (hβ : 0 < β) (hy : 0 < y) :
    mTildeIntegral c m β * juttnerCoeff h g (invJuttnerTerm c h m g β y) β = y := by
  have hK : 0 < mTildeIntegral c m β * (g / h ^ 3) :=
    mul_pos (mTildeIntegral_pos hc hm hβ) (div_pos hg (pow_pos hh 3))
  dsimp only [invJuttnerTerm]
  rw [juttnerCoeff_apply, ← mul_assoc, mul_div_cancel₀ _ hβ.ne', Real.exp_log (div_pos hy hK),
    mul_div_cancel₀ _ hK.ne']

/-- Unique chemical potential `μ : ℝ` realizing any positive target value of
`mTildeIntegral c m β * juttnerCoeff h g μ β`. -/
theorem existsUnique_mu_of_mTildeIntegral_mul_juttnerCoeff_eq {c h m g β y : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : 0 < m) (hg : 0 < g) (hβ : 0 < β) (hy : 0 < y) :
    ∃! μ : ℝ, mTildeIntegral c m β * juttnerCoeff h g μ β = y := by
  refine ⟨invJuttnerTerm c h m g β y, rightInv_invJuttnerTerm hc hh hm hg hβ hy, fun μ hμ ↦ ?_⟩
  exact (strictMono_mTildeIntegral_mul_juttnerCoeff hc hh hm hg hβ).injective
    (hμ.trans (rightInv_invJuttnerTerm hc hh hm hg hβ hy).symm)

private def muXLo (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : ℝ :=
  max 0 ((∫ p : Mom3, f 0 p / energy c (m 0) p) -
    (nu c m τ 1 / nu c m τ 0) * (∫ p : Mom3, f 1 p / energy c (m 1) p))

private def muXHi (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : ℝ :=
  (∫ p : Mom3, f 0 p / energy c (m 0) p) +
    min ((nu c m τ 2 / nu c m τ 0) * (∫ p : Mom3, f 2 p / energy c (m 2) p))
      ((nu c m τ 3 / nu c m τ 0) * (∫ p : Mom3, f 3 p / energy c (m 3) p))

private lemma muXLo_nonneg (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) :
    0 ≤ muXLo c m τ f :=
  le_max_left 0 _

private lemma muXLo_lt_muXHi {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    muXLo c m τ f < muXHi c m τ f := by
  have hI : ∀ i : Fin 4, 0 < ∫ p : Mom3, f i p / energy c (m i) p := fun i ↦
    integral_f_div_energy_pos hc (hm i) (hf_nonneg i) (hf_int i) (hf_ne i)
  have hnu : ∀ i : Fin 4, 0 < nu c m τ i := nu_pos hc hm hτ
  have h1 : 0 < (nu c m τ 1 / nu c m τ 0) * (∫ p : Mom3, f 1 p / energy c (m 1) p) :=
    mul_pos (div_pos (hnu 1) (hnu 0)) (hI 1)
  have h2 : 0 < (nu c m τ 2 / nu c m τ 0) * (∫ p : Mom3, f 2 p / energy c (m 2) p) :=
    mul_pos (div_pos (hnu 2) (hnu 0)) (hI 2)
  have h3 : 0 < (nu c m τ 3 / nu c m τ 0) * (∫ p : Mom3, f 3 p / energy c (m 3) p) :=
    mul_pos (div_pos (hnu 3) (hnu 0)) (hI 3)
  have hlo : muXLo c m τ f < ∫ p : Mom3, f 0 p / energy c (m 0) p :=
    max_lt (hI 0) (by linarith)
  have hhi : (∫ p : Mom3, f 0 p / energy c (m 0) p) < muXHi c m τ f := by
    dsimp only [muXHi]
    exact lt_add_of_pos_right _ (lt_min h2 h3)
  exact hlo.trans hhi

private lemma mem_feasibleMuDomain_iff_mem_Ioo {c h : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} {β : ℝ} (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i)
    (hg : ∀ i, 0 < g i) (hβ : 0 < β) (μ0 : ℝ) :
    μ0 ∈ feasibleMuDomain c h m τ g f β ↔
      mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β ∈
        Ioo (muXLo c m τ f) (muXHi c m τ f) := by
  rw [mem_feasibleMuDomain, mem_feasibleDomain, mem_Ioo, muXLo, muXHi, max_lt_iff]
  have hpos : 0 < mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β :=
    mul_pos (mTildeIntegral_pos hc (hm 0) hβ) (juttnerCoeff_pos hh (hg 0) μ0 β)
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨⟨hpos, by linarith⟩, by linarith⟩,
    fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨hβ, by linarith, by linarith⟩⟩

private lemma image_juttnerTerm_feasibleMuDomain {c h : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} {β : ℝ} (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i)
    (hg : ∀ i, 0 < g i) (hβ : 0 < β) :
    (fun μ0 : ℝ ↦ mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β) ''
        feasibleMuDomain c h m τ g f β =
      Ioo (muXLo c m τ f) (muXHi c m τ f) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨μ0, hμ0, rfl⟩
    exact (mem_feasibleMuDomain_iff_mem_Ioo hc hh hm hg hβ μ0).mp hμ0
  · intro x hx
    have hx_pos : 0 < x := (muXLo_nonneg c m τ f).trans_lt hx.1
    refine ⟨invJuttnerTerm c h (m 0) (g 0) β x, ?_,
      rightInv_invJuttnerTerm hc hh (hm 0) (hg 0) hβ hx_pos⟩
    rw [mem_feasibleMuDomain_iff_mem_Ioo hc hh hm hg hβ,
      rightInv_invJuttnerTerm hc hh (hm 0) (hg 0) hβ hx_pos]
    exact hx

/-- Interval classification of the reduced chemical-potential domain
`feasibleMuDomain c h m τ g f (betaSharp c m τ f)`: it is either a nonempty bounded open interval
`(sInf D_μ, sSup D_μ)` or a half-infinite open interval `(-∞, sSup D_μ)`. -/
theorem feasibleMuDomain_eq_interval {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    (BddBelow (feasibleMuDomain c h m τ g f (betaSharp c m τ f)) ∧
        feasibleMuDomain c h m τ g f (betaSharp c m τ f) =
          Ioo (sInf (feasibleMuDomain c h m τ g f (betaSharp c m τ f)))
            (sSup (feasibleMuDomain c h m τ g f (betaSharp c m τ f))) ∧
        sInf (feasibleMuDomain c h m τ g f (betaSharp c m τ f)) <
          sSup (feasibleMuDomain c h m τ g f (betaSharp c m τ f))) ∨
      (¬ BddBelow (feasibleMuDomain c h m τ g f (betaSharp c m τ f)) ∧
        feasibleMuDomain c h m τ g f (betaSharp c m τ f) =
          Iio (sSup (feasibleMuDomain c h m τ g f (betaSharp c m τ f)))) := by
  let βs := betaSharp c m τ f
  have hβs : 0 < βs := betaSharp_pos hc hm hτ hf_nonneg hf_int hf_ne
  have hmono := strictMono_mTildeIntegral_mul_juttnerCoeff hc hh (hm 0) (hg 0) hβs
  have hlt_x := muXLo_lt_muXHi hc hm hτ hf_nonneg hf_int hf_ne
  have hx_hi_pos : 0 < muXHi c m τ f := (muXLo_nonneg c m τ f).trans_lt hlt_x
  let μ_hi := invJuttnerTerm c h (m 0) (g 0) βs (muXHi c m τ f)
  have hψ_hi : mTildeIntegral c (m 0) βs * juttnerCoeff h (g 0) μ_hi βs = muXHi c m τ f :=
    rightInv_invJuttnerTerm hc hh (hm 0) (hg 0) hβs hx_hi_pos
  let d := (∫ p : Mom3, f 0 p / energy c (m 0) p) -
    (nu c m τ 1 / nu c m τ 0) * (∫ p : Mom3, f 1 p / energy c (m 1) p)
  by_cases hd : 0 < d
  · left
    have hx_lo_eq : muXLo c m τ f = d := max_eq_right hd.le
    have hx_lo_pos : 0 < muXLo c m τ f := hx_lo_eq ▸ hd
    let μ_lo := invJuttnerTerm c h (m 0) (g 0) βs (muXLo c m τ f)
    have hψ_lo : mTildeIntegral c (m 0) βs * juttnerCoeff h (g 0) μ_lo βs = muXLo c m τ f :=
      rightInv_invJuttnerTerm hc hh (hm 0) (hg 0) hβs hx_lo_pos
    have hμ_lt : μ_lo < μ_hi := hmono.lt_iff_lt.mp (by rw [hψ_lo, hψ_hi]; exact hlt_x)
    have hD_eq : feasibleMuDomain c h m τ g f βs = Ioo μ_lo μ_hi := by
      ext μ0
      rw [mem_feasibleMuDomain_iff_mem_Ioo hc hh hm hg hβs, mem_Ioo, mem_Ioo, ← hψ_lo, ← hψ_hi,
        hmono.lt_iff_lt, hmono.lt_iff_lt]
    rw [hD_eq, csInf_Ioo hμ_lt, csSup_Ioo hμ_lt]
    exact ⟨bddBelow_Ioo, rfl, hμ_lt⟩
  · right
    push Not at hd
    have hx_lo_eq : muXLo c m τ f = 0 := max_eq_left hd
    have hD_eq : feasibleMuDomain c h m τ g f βs = Iio μ_hi := by
      ext μ0
      rw [mem_feasibleMuDomain_iff_mem_Ioo hc hh hm hg hβs, mem_Ioo, mem_Iio, hx_lo_eq, ← hψ_hi,
        hmono.lt_iff_lt]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨mul_pos (mTildeIntegral_pos hc (hm 0) hβs)
        (juttnerCoeff_pos hh (hg 0) μ0 βs), h⟩⟩
    rw [hD_eq, csSup_Iio]
    exact ⟨not_bddBelow_Iio μ_hi, rfl⟩

/-- Nonemptiness of `feasibleMuDomain c h m τ g f (betaSharp c m τ f)`. -/
theorem feasibleMuDomain_nonempty {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    (feasibleMuDomain c h m τ g f (betaSharp c m τ f)).Nonempty := by
  rcases feasibleMuDomain_eq_interval (g := g) hc hh hm hτ hg hf_nonneg hf_int hf_ne with
    ⟨_, heq, hlt⟩ | ⟨_, heq⟩
  · rw [heq]; exact nonempty_Ioo.mpr hlt
  · rw [heq]; exact nonempty_Iio

/-- Openness of `feasibleMuDomain c h m τ g f (betaSharp c m τ f)`. -/
theorem isOpen_feasibleMuDomain {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    IsOpen (feasibleMuDomain c h m τ g f (betaSharp c m τ f)) := by
  rcases feasibleMuDomain_eq_interval (g := g) hc hh hm hτ hg hf_nonneg hf_int hf_ne with
    ⟨_, heq, _⟩ | ⟨_, heq⟩
  · rw [heq]; exact isOpen_Ioo
  · rw [heq]; exact isOpen_Iio

/-- Convexity of `feasibleMuDomain c h m τ g f (betaSharp c m τ f)`. -/
theorem convex_feasibleMuDomain {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    Convex ℝ (feasibleMuDomain c h m τ g f (betaSharp c m τ f)) := by
  rcases feasibleMuDomain_eq_interval (g := g) hc hh hm hτ hg hf_nonneg hf_int hf_ne with
    ⟨_, heq, _⟩ | ⟨_, heq⟩
  · rw [heq]; exact convex_Ioo _ _
  · rw [heq]; exact convex_Iio _

private def muRelNum (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β x : ℝ) : ℝ :=
  mTildeProdRatio c m β *
    (x * ((∫ p : Mom3, f 1 p / energy c (m 1) p) +
      (nu c m τ 0 / nu c m τ 1) * (x - ∫ p : Mom3, f 0 p / energy c (m 0) p)))

private def muRelDen (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (x : ℝ) : ℝ :=
  ((∫ p : Mom3, f 2 p / energy c (m 2) p) -
      (nu c m τ 0 / nu c m τ 2) * (x - ∫ p : Mom3, f 0 p / energy c (m 0) p)) *
    ((∫ p : Mom3, f 3 p / energy c (m 3) p) -
      (nu c m τ 0 / nu c m τ 3) * (x - ∫ p : Mom3, f 0 p / energy c (m 0) p))

private def muRelOfX (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β x : ℝ) : ℝ :=
  muRelNum c m τ f β x / muRelDen c m τ f x

private lemma muRelLHS_eq_muRelOfX (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ)
    (μ0 β : ℝ) :
    muRelLHS c h m τ g f μ0 β =
      muRelOfX c m τ f β (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β) := by
  rw [muRelLHS_def, muRelOfX, muRelNum, muRelDen, mTildeProdRatio_def]; ring

private lemma add_div_mul_pos {a b y0 y1 x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : y0 - (b / a) * y1 < x) :
    0 < y1 + (a / b) * (x - y0) := by
  have hmul := mul_pos (div_pos ha hb) (sub_pos.mpr h)
  have heq : (a / b) * (x - (y0 - (b / a) * y1)) = y1 + (a / b) * (x - y0) := by
    field_simp [ha.ne', hb.ne']; ring
  rwa [heq] at hmul

private lemma sub_div_mul_pos {a b yk dx : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : dx < (b / a) * yk) :
    0 < yk - (a / b) * dx := by
  have hmul := mul_pos (div_pos ha hb) (sub_pos.mpr h)
  have heq : (a / b) * ((b / a) * yk - dx) = yk - (a / b) * dx := by
    field_simp [ha.ne', hb.ne']
  rwa [heq] at hmul

private lemma muRelFactors_pos_on_Ioo {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    {x : ℝ} (hx : x ∈ Ioo (muXLo c m τ f) (muXHi c m τ f)) :
    0 < x ∧
      0 < (∫ p : Mom3, f 1 p / energy c (m 1) p) +
        (nu c m τ 0 / nu c m τ 1) * (x - ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
      0 < (∫ p : Mom3, f 2 p / energy c (m 2) p) -
        (nu c m τ 0 / nu c m τ 2) * (x - ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
      0 < (∫ p : Mom3, f 3 p / energy c (m 3) p) -
        (nu c m τ 0 / nu c m τ 3) * (x - ∫ p : Mom3, f 0 p / energy c (m 0) p) := by
  rcases hx with ⟨hlo, hhi⟩
  dsimp only [muXLo, muXHi] at hlo hhi
  rw [max_lt_iff] at hlo
  have hnu : ∀ i : Fin 4, 0 < nu c m τ i := nu_pos hc hm hτ
  have h23 : x - (∫ p : Mom3, f 0 p / energy c (m 0) p) <
      min ((nu c m τ 2 / nu c m τ 0) * (∫ p : Mom3, f 2 p / energy c (m 2) p))
        ((nu c m τ 3 / nu c m τ 0) * (∫ p : Mom3, f 3 p / energy c (m 3) p)) := by linarith
  rw [lt_min_iff] at h23
  exact ⟨hlo.1, add_div_mul_pos (hnu 0) (hnu 1) hlo.2,
    sub_div_mul_pos (hnu 0) (hnu 2) h23.1, sub_div_mul_pos (hnu 0) (hnu 3) h23.2⟩

private lemma strictMonoOn_muRelOfX {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    {β : ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hβ : 0 < β) :
    StrictMonoOn (muRelOfX c m τ f β) (Ioo (muXLo c m τ f) (muXHi c m τ f)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hxb, hxd2, hxd3⟩ := muRelFactors_pos_on_Ioo hc hm hτ hx
  obtain ⟨_, _, hyd2, hyd3⟩ := muRelFactors_pos_on_Ioo hc hm hτ hy
  have hnu : ∀ i : Fin 4, 0 < nu c m τ i := nu_pos hc hm hτ
  have hsub : x - (∫ p : Mom3, f 0 p / energy c (m 0) p) <
      y - ∫ p : Mom3, f 0 p / energy c (m 0) p := sub_lt_sub_right hxy _
  have hb_lt : (∫ p : Mom3, f 1 p / energy c (m 1) p) +
        (nu c m τ 0 / nu c m τ 1) * (x - ∫ p : Mom3, f 0 p / energy c (m 0) p) <
      (∫ p : Mom3, f 1 p / energy c (m 1) p) +
        (nu c m τ 0 / nu c m τ 1) * (y - ∫ p : Mom3, f 0 p / energy c (m 0) p) := by
    linarith [mul_lt_mul_of_pos_left hsub (div_pos (hnu 0) (hnu 1))]
  have hd2_lt : (∫ p : Mom3, f 2 p / energy c (m 2) p) -
        (nu c m τ 0 / nu c m τ 2) * (y - ∫ p : Mom3, f 0 p / energy c (m 0) p) <
      (∫ p : Mom3, f 2 p / energy c (m 2) p) -
        (nu c m τ 0 / nu c m τ 2) * (x - ∫ p : Mom3, f 0 p / energy c (m 0) p) := by
    linarith [mul_lt_mul_of_pos_left hsub (div_pos (hnu 0) (hnu 2))]
  have hd3_lt : (∫ p : Mom3, f 3 p / energy c (m 3) p) -
        (nu c m τ 0 / nu c m τ 3) * (y - ∫ p : Mom3, f 0 p / energy c (m 0) p) <
      (∫ p : Mom3, f 3 p / energy c (m 3) p) -
        (nu c m τ 0 / nu c m τ 3) * (x - ∫ p : Mom3, f 0 p / energy c (m 0) p) := by
    linarith [mul_lt_mul_of_pos_left hsub (div_pos (hnu 0) (hnu 3))]
  have hnum_pos : 0 < muRelNum c m τ f β x :=
    mul_pos (mTildeProdRatio_pos hc hm hβ) (mul_pos hx0 hxb)
  have hnum_lt : muRelNum c m τ f β x < muRelNum c m τ f β y :=
    mul_lt_mul_of_pos_left (mul_lt_mul'' hxy hb_lt hx0.le hxb.le) (mTildeProdRatio_pos hc hm hβ)
  have hden_pos_y : 0 < muRelDen c m τ f y := mul_pos hyd2 hyd3
  have hden_lt : muRelDen c m τ f y < muRelDen c m τ f x :=
    mul_lt_mul'' hd2_lt hd3_lt hyd2.le hyd3.le
  dsimp only [muRelOfX]
  exact (div_lt_div_of_pos_left hnum_pos hden_pos_y hden_lt).trans
    (div_lt_div_of_pos_right hnum_lt hden_pos_y)

/-- Strict monotonicity of the reduced mass-action ratio `μ0 ↦ muRelLHS c h m τ g f μ0 β#`
on `feasibleMuDomain c h m τ g f (betaSharp c m τ f)`. -/
theorem strictMonoOn_muRelLHS_betaSharp {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    StrictMonoOn (fun μ0 : ℝ ↦ muRelLHS c h m τ g f μ0 (betaSharp c m τ f))
      (feasibleMuDomain c h m τ g f (betaSharp c m τ f)) := by
  have hβs : 0 < betaSharp c m τ f := betaSharp_pos hc hm hτ hf_nonneg hf_int hf_ne
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  dsimp only
  rw [muRelLHS_eq_muRelOfX, muRelLHS_eq_muRelOfX]
  exact strictMonoOn_muRelOfX hc hm hτ hβs
    ((mem_feasibleMuDomain_iff_mem_Ioo hc hh hm hg hβs μ₁).mp hμ₁)
    ((mem_feasibleMuDomain_iff_mem_Ioo hc hh hm hg hβs μ₂).mp hμ₂)
    (strictMono_mTildeIntegral_mul_juttnerCoeff hc hh (hm 0) (hg 0) hβs hlt)

/-- Full `(0, ∞)` range of `μ0 ↦ muRelLHS c h m τ g f μ0 β#` across
`feasibleMuDomain c h m τ g f (betaSharp c m τ f)`. -/
theorem range_muRelLHS_betaSharp {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    (fun μ0 : ℝ ↦ muRelLHS c h m τ g f μ0 (betaSharp c m τ f)) ''
        feasibleMuDomain c h m τ g f (betaSharp c m τ f) =
      Ioi 0 := by
  let βs := betaSharp c m τ f
  have hβs : 0 < βs := betaSharp_pos hc hm hτ hf_nonneg hf_int hf_ne
  have hnu : ∀ i : Fin 4, 0 < nu c m τ i := nu_pos hc hm hτ
  have hlt_x := muXLo_lt_muXHi hc hm hτ hf_nonneg hf_int hf_ne
  have himg : (fun μ0 : ℝ ↦ muRelLHS c h m τ g f μ0 βs) '' feasibleMuDomain c h m τ g f βs =
      muRelOfX c m τ f βs '' Ioo (muXLo c m τ f) (muXHi c m τ f) := by
    rw [show (fun μ0 : ℝ ↦ muRelLHS c h m τ g f μ0 βs) =
        (muRelOfX c m τ f βs) ∘
          (fun μ0 : ℝ ↦ mTildeIntegral c (m 0) βs * juttnerCoeff h (g 0) μ0 βs)
      from funext fun μ0 ↦ muRelLHS_eq_muRelOfX c h m τ g f μ0 βs, Set.image_comp,
      image_juttnerTerm_feasibleMuDomain hc hh hm hg hβs]
  rw [himg]
  have hcont_num : Continuous (muRelNum c m τ f βs) := by unfold muRelNum; fun_prop
  have hcont_den : Continuous (muRelDen c m τ f) := by unfold muRelDen; fun_prop
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx0, hxb, hxd2, hxd3⟩ := muRelFactors_pos_on_Ioo hc hm hτ hx
    exact div_pos (mul_pos (mTildeProdRatio_pos hc hm hβs) (mul_pos hx0 hxb)) (mul_pos hxd2 hxd3)
  · intro y (hy : 0 < y)
    have hnum_lo : muRelNum c m τ f βs (muXLo c m τ f) = 0 := by
      dsimp only [muRelNum, muXLo]
      rcases max_cases 0 ((∫ p : Mom3, f 0 p / energy c (m 0) p) -
        (nu c m τ 1 / nu c m τ 0) * (∫ p : Mom3, f 1 p / energy c (m 1) p)) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq, zero_mul, mul_zero]
      · rw [heq]
        have hzero : (∫ p : Mom3, f 1 p / energy c (m 1) p) +
            (nu c m τ 0 / nu c m τ 1) *
              (((∫ p : Mom3, f 0 p / energy c (m 0) p) -
                (nu c m τ 1 / nu c m τ 0) * (∫ p : Mom3, f 1 p / energy c (m 1) p)) -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) = 0 := by
          field_simp [(hnu 0).ne', (hnu 1).ne']; ring
        rw [hzero, mul_zero, mul_zero]
    have hden_lo_pos : 0 < muRelDen c m τ f (muXLo c m τ f) := by
      have h23 : muXLo c m τ f - (∫ p : Mom3, f 0 p / energy c (m 0) p) <
          min ((nu c m τ 2 / nu c m τ 0) * (∫ p : Mom3, f 2 p / energy c (m 2) p))
            ((nu c m τ 3 / nu c m τ 0) * (∫ p : Mom3, f 3 p / energy c (m 3) p)) := by
        dsimp only [muXHi] at hlt_x; linarith
      rw [lt_min_iff] at h23
      exact mul_pos (sub_div_mul_pos (hnu 0) (hnu 2) h23.1)
        (sub_div_mul_pos (hnu 0) (hnu 3) h23.2)
    have htend_lo : Tendsto (muRelOfX c m τ f βs) (𝓝[>] (muXLo c m τ f)) (𝓝 0) := by
      have hcont_at : ContinuousAt (muRelOfX c m τ f βs) (muXLo c m τ f) :=
        hcont_num.continuousAt.div hcont_den.continuousAt hden_lo_pos.ne'
      have hval : muRelOfX c m τ f βs (muXLo c m τ f) = 0 := by
        dsimp only [muRelOfX]; rw [hnum_lo, zero_div]
      exact hval ▸ tendsto_nhdsWithin_of_tendsto_nhds hcont_at.tendsto
    obtain ⟨a, ha_lt, ha_mem⟩ :=
      ((htend_lo.eventually (eventually_lt_nhds hy)).and (Ioo_mem_nhdsGT hlt_x)).exists
    have hnum_hi_pos : 0 < muRelNum c m τ f βs (muXHi c m τ f) :=
      mul_pos (mTildeProdRatio_pos hc hm hβs)
        (mul_pos ((muXLo_nonneg c m τ f).trans_lt hlt_x)
          (add_div_mul_pos (hnu 0) (hnu 1) ((le_max_right 0 _).trans_lt hlt_x)))
    have hden_hi : muRelDen c m τ f (muXHi c m τ f) = 0 := by
      dsimp only [muRelDen, muXHi]; rw [add_sub_cancel_left]
      rcases min_cases ((nu c m τ 2 / nu c m τ 0) * (∫ p : Mom3, f 2 p / energy c (m 2) p))
        ((nu c m τ 3 / nu c m τ 0) * (∫ p : Mom3, f 3 p / energy c (m 3) p)) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]
        have hz : (∫ p : Mom3, f 2 p / energy c (m 2) p) -
            (nu c m τ 0 / nu c m τ 2) *
              ((nu c m τ 2 / nu c m τ 0) * ∫ p : Mom3, f 2 p / energy c (m 2) p) = 0 := by
          field_simp [(hnu 0).ne', (hnu 2).ne']; ring
        rw [hz, zero_mul]
      · rw [heq]
        have hz : (∫ p : Mom3, f 3 p / energy c (m 3) p) -
            (nu c m τ 0 / nu c m τ 3) *
              ((nu c m τ 3 / nu c m τ 0) * ∫ p : Mom3, f 3 p / energy c (m 3) p) = 0 := by
          field_simp [(hnu 0).ne', (hnu 3).ne']; ring
        rw [hz, mul_zero]
    have htend_den_hi : Tendsto (muRelDen c m τ f) (𝓝[<] (muXHi c m τ f)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hden_hi ▸ tendsto_nhdsWithin_of_tendsto_nhds hcont_den.continuousAt.tendsto) ?_
      filter_upwards [Ioo_mem_nhdsLT hlt_x] with x hx
      obtain ⟨_, _, hd2, hd3⟩ := muRelFactors_pos_on_Ioo hc hm hτ hx
      exact mul_pos hd2 hd3
    have htend_hi : Tendsto (muRelOfX c m τ f βs) (𝓝[<] (muXHi c m τ f)) atTop := by
      have hnum_lim : Tendsto (muRelNum c m τ f βs) (𝓝[<] (muXHi c m τ f))
          (𝓝 (muRelNum c m τ f βs (muXHi c m τ f))) :=
        tendsto_nhdsWithin_of_tendsto_nhds hcont_num.continuousAt.tendsto
      refine (hnum_lim.pos_mul_atTop hnum_hi_pos
        (tendsto_inv_nhdsGT_zero.comp htend_den_hi)).congr fun x ↦ ?_
      simp only [Function.comp_apply, muRelOfX, div_eq_mul_inv]
    obtain ⟨b, hb_gt, hb_mem⟩ :=
      ((htend_hi.eventually (eventually_gt_atTop y)).and (Ioo_mem_nhdsLT ha_mem.2)).exists
    have hcont_Icc : ContinuousOn (muRelOfX c m τ f βs) (Icc a b) := by
      refine hcont_num.continuousOn.div hcont_den.continuousOn fun x hx ↦ ?_
      obtain ⟨_, _, hd2, hd3⟩ := muRelFactors_pos_on_Ioo hc hm hτ
        ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
      exact (mul_pos hd2 hd3).ne'
    obtain ⟨x, hx_ab, hx_eq⟩ := intermediate_value_Icc hb_mem.1.le hcont_Icc
      ⟨(ha_lt : muRelOfX c m τ f βs a < y).le, (hb_gt : y < muRelOfX c m τ f βs b).le⟩
    exact ⟨x, ⟨ha_mem.1.trans_le hx_ab.1, hx_ab.2.trans_lt hb_mem.2⟩, hx_eq⟩

/-- Unique solvability of the reduced coupled system along the slice `β̃ = betaSharp c m τ f`
in the non-generic case `xiFun c m (betaSharp c m τ f) = 0`. -/
theorem remark_nonGeneric_existsUnique_on_betaSharp {c h : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hg : ∀ i, 0 < g i) (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ0 : xiFun c m (betaSharp c m τ f) = 0) :
    ∃! μ0 : ℝ,
      μ0 ∈ feasibleMuDomain c h m τ g f (betaSharp c m τ f) ∧
        nu c m τ 0 *
            (mTildeIntegral c (m 0) (betaSharp c m τ f) *
                juttnerCoeff h (g 0) μ0 (betaSharp c m τ f) -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) *
            xiFun c m (betaSharp c m τ f) =
          zInvariant c m τ f - sigmaFun c m τ f (betaSharp c m τ f) ∧
        muRelLHS c h m τ g f μ0 (betaSharp c m τ f) = (g 0 * g 1) / (g 2 * g 3) := by
  have hy_pos : 0 < (g 0 * g 1) / (g 2 * g 3) :=
    div_pos (mul_pos (hg 0) (hg 1)) (mul_pos (hg 2) (hg 3))
  have hy_mem : (g 0 * g 1) / (g 2 * g 3) ∈
      (fun μ0 : ℝ ↦ muRelLHS c h m τ g f μ0 (betaSharp c m τ f)) ''
        feasibleMuDomain c h m τ g f (betaSharp c m τ f) := by
    rw [range_muRelLHS_betaSharp hc hh hm hτ hg hf_nonneg hf_int hf_ne]
    exact mem_Ioi.mpr hy_pos
  rcases hy_mem with ⟨μ0, hμ0_mem, hμ0_eq⟩
  have hroot := zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne
  refine ⟨μ0, ⟨hμ0_mem, by rw [hξ0, mul_zero, hroot], hμ0_eq⟩,
    fun μ0' ⟨hμ0'_mem, _, hμ0'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_muRelLHS_betaSharp hc hh hm hτ hg hf_nonneg hf_int hf_ne).injOn
    hμ0'_mem hμ0_mem (hμ0'_eq.trans hμ0_eq.symm)

/-- Existence of a feasible pair `(μ̃₀, β#) ∈ feasibleDomain c h m τ g f` solving the coupled
temperature and mass-action equations when `xiFun c m (betaSharp c m τ f) = 0`. -/
theorem remark_nonGeneric_exists {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ0 : xiFun c m (betaSharp c m τ f) = 0) :
    ∃ μ0 : ℝ,
      μ0 ∈ feasibleMuDomain c h m τ g f (betaSharp c m τ f) ∧
        nu c m τ 0 *
            (mTildeIntegral c (m 0) (betaSharp c m τ f) *
                juttnerCoeff h (g 0) μ0 (betaSharp c m τ f) -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) *
            xiFun c m (betaSharp c m τ f) =
          zInvariant c m τ f - sigmaFun c m τ f (betaSharp c m τ f) ∧
        muRelLHS c h m τ g f μ0 (betaSharp c m τ f) = (g 0 * g 1) / (g 2 * g 3) :=
  (remark_nonGeneric_existsUnique_on_betaSharp hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ0).exists

/-! ### Generic coupled-system reduction and uniqueness -/

/-- Equivalence between the coupled `(μ̃₀, β̃)` equations on `feasibleDomain` and the reduced
`phiFun` equation on `feasibleBetaDomain` when `xiFun c m (betaSharp c m τ f) ≠ 0`. -/
theorem generic_coupledSystem_iff {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (μ0 β : ℝ) :
    ((μ0, β) ∈ feasibleDomain c h m τ g f ∧
        nu c m τ 0 *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) *
            xiFun c m β =
          zInvariant c m τ f - sigmaFun c m τ f β ∧
        muRelLHS c h m τ g f μ0 β = (g 0 * g 1) / (g 2 * g 3)) ↔
      (β ∈ feasibleBetaDomain c m τ f ∧
        phiFun c m τ f β = (g 0 * g 1) / (g 2 * g 3) ∧
        mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β =
          (∫ p : Mom3, f 0 p / energy c (m 0) p) +
            (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 0 * xiFun c m β)) := by
  have hnu0 : 0 < nu c m τ 0 := nu_pos hc hm hτ 0
  constructor
  · rintro ⟨hmem, hma2, hlhs⟩
    have hβ : 0 < β := ((mem_feasibleDomain c h m τ g f (μ0, β)).mp hmem).1
    have hxi : xiFun c m β ≠ 0 := by
      intro hxi0
      rw [hxi0, mul_zero] at hma2
      have hβ_eq : β = betaSharp c m τ f :=
        (zInvariant_sub_sigmaFun_eq_zero_iff hc hm hτ hf_nonneg hf_int hf_ne hβ).mp hma2.symm
      exact hξ (hβ_eq ▸ hxi0)
    have hm0 : mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β =
        (∫ p : Mom3, f 0 p / energy c (m 0) p) +
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 0 * xiFun c m β) := by
      have hdiv := congrArg (· / (nu c m τ 0 * xiFun c m β)) hma2
      have hsimp : nu c m τ 0 *
          (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
            ∫ p : Mom3, f 0 p / energy c (m 0) p) * xiFun c m β /
          (nu c m τ 0 * xiFun c m β) =
          mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
            ∫ p : Mom3, f 0 p / energy c (m 0) p := by
        field_simp [hnu0.ne', hxi]
      rw [hsimp] at hdiv
      linarith
    obtain ⟨hphi_eq, hdom_iff⟩ := phiFun_eq_muRelLHS hc hh hm hτ hg hβ hxi hm0
    exact ⟨hdom_iff.mp hmem, hphi_eq ▸ hlhs, hm0⟩
  · rintro ⟨hβD, hphi, hm0⟩
    have hβ : 0 < β := ((mem_feasibleBetaDomain c m τ f β).mp hβD).1
    have hxi : xiFun c m β ≠ 0 := ((mem_feasibleBetaDomain c m τ f β).mp hβD).2.1
    obtain ⟨hphi_eq, hdom_iff⟩ := phiFun_eq_muRelLHS hc hh hm hτ hg hβ hxi hm0
    refine ⟨hdom_iff.mpr hβD, ?_, hphi_eq.trans hphi⟩
    rw [hm0]
    field_simp [hnu0.ne', hxi]
    ring

/-- Unique solvability of the coupled `(μ̃₀, β̃)` system on `feasibleDomain c h m τ g f` in the
generic case `xiFun c m (betaSharp c m τ f) ≠ 0`. -/
theorem generic_existsUnique_coupledSystem {c h : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hg : ∀ i, 0 < g i) (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    ∃! x : ℝ × ℝ,
      x ∈ feasibleDomain c h m τ g f ∧
        nu c m τ 0 *
            (mTildeIntegral c (m 0) x.2 * juttnerCoeff h (g 0) x.1 x.2 -
              ∫ p : Mom3, f 0 p / energy c (m 0) p) *
            xiFun c m x.2 =
          zInvariant c m τ f - sigmaFun c m τ f x.2 ∧
        muRelLHS c h m τ g f x.1 x.2 = (g 0 * g 1) / (g 2 * g 3) := by
  obtain ⟨β, ⟨hβD, hphi⟩, hβ_uniq⟩ :=
    proposition_JF2 hc hm hτ hg hf_nonneg hf_int hf_ne hξ
  have hβ : 0 < β := ((mem_feasibleBetaDomain c m τ f β).mp hβD).1
  have hb0_pos : 0 < (∫ p : Mom3, f 0 p / energy c (m 0) p) +
      (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 0 * xiFun c m β) := by
    rw [← bFactor_zero]
    exact bFactor_pos hc hm hτ 0 hβD
  obtain ⟨μ0, hμ0, hμ0_uniq⟩ :=
    existsUnique_mu_of_mTildeIntegral_mul_juttnerCoeff_eq hc hh (hm 0) (hg 0) hβ hb0_pos
  have hex : (μ0, β) ∈ feasibleDomain c h m τ g f ∧
      nu c m τ 0 *
          (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
            ∫ p : Mom3, f 0 p / energy c (m 0) p) *
          xiFun c m β =
        zInvariant c m τ f - sigmaFun c m τ f β ∧
      muRelLHS c h m τ g f μ0 β = (g 0 * g 1) / (g 2 * g 3) :=
    (generic_coupledSystem_iff hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ μ0 β).mpr
      ⟨hβD, hphi, hμ0⟩
  refine ⟨(μ0, β), hex, ?_⟩
  rintro ⟨μ0', β'⟩ hex'
  obtain ⟨hβ'D, hphi', hμ0'⟩ :=
    (generic_coupledSystem_iff hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ μ0' β').mp hex'
  have hβ_eq : β' = β := hβ_uniq β' ⟨hβ'D, hphi'⟩
  subst hβ_eq
  exact Prod.ext (hμ0_uniq μ0' hμ0') rfl

/-! ### Main existence and classification of the reactive Jüttner attractor -/

private lemma neg_div_mul_lt_of_pos {a b y1 dx : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < y1 + (a / b) * dx) : -(b / a) * y1 < dx := by
  have hm := mul_pos (div_pos hb ha) h
  have heq : (b / a) * (y1 + (a / b) * dx) = (b / a) * y1 + dx := by field_simp [ha.ne', hb.ne']
  linarith

private lemma lt_div_mul_of_pos {a b yk dx : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < yk - (a / b) * dx) : dx < (b / a) * yk := by
  have hm := mul_pos (div_pos hb ha) h
  have heq : (b / a) * (yk - (a / b) * dx) = (b / a) * yk - dx := by field_simp [ha.ne', hb.ne']
  linarith

/-- Any solution `(μ, U, β)` of `ConservationConstraints` with positive inverse temperature and
normalized future-pointing four-velocity automatically satisfies
`(μ 0, β) ∈ feasibleDomain c h m τ g f`. -/
theorem mem_feasibleDomain_of_conservationConstraints {c h : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec} {β : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hβ : 0 < β) (hU0 : 0 < U.1)
    (hUc : TauCeti.minkowskiNormSq U = c ^ 2)
    (hcons : ConservationConstraints c h m τ g f μ U β) :
    (μ 0, β) ∈ feasibleDomain c h m τ g f := by
  obtain ⟨_, hma1, hma2, hma3, _⟩ :=
    proposition_JF1 hc hh hm hτ hg hf_nonneg hf_int hf_ne hβ hU0 hUc hcons
  have hnu : ∀ i : Fin 4, 0 < nu c m τ i := nu_pos hc hm hτ
  have hpos1 := hma1 ▸ mul_pos (mTildeIntegral_pos hc (hm 1) hβ) (juttnerCoeff_pos hh (hg 1) _ β)
  have hpos2 := hma2 ▸ mul_pos (mTildeIntegral_pos hc (hm 2) hβ) (juttnerCoeff_pos hh (hg 2) _ β)
  have hpos3 := hma3 ▸ mul_pos (mTildeIntegral_pos hc (hm 3) hβ) (juttnerCoeff_pos hh (hg 3) _ β)
  exact (mem_feasibleDomain c h m τ g f (μ 0, β)).mpr ⟨hβ,
    neg_div_mul_lt_of_pos (hnu 0) (hnu 1) hpos1,
    lt_min (lt_div_mul_of_pos (hnu 0) (hnu 2) hpos2) (lt_div_mul_of_pos (hnu 0) (hnu 3) hpos3)⟩

/-- Unique determination of all four chemical potentials `μ : Fin 4 → ℝ` from any feasible pair
`(μ0, β) ∈ feasibleDomain c h m τ g f` via the pairwise species-conservation relations. -/
theorem existsUnique_chemicalPotentials_of_feasibleDomain {c h : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} {μ0 β : ℝ} (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i) (hmem : (μ0, β) ∈ feasibleDomain c h m τ g f) :
    ∃! μ : Fin 4 → ℝ,
      μ 0 = μ0 ∧
        mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
          (∫ p : Mom3, f 1 p / energy c (m 1) p) +
            (nu c m τ 0 / nu c m τ 1) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
          (∫ p : Mom3, f 2 p / energy c (m 2) p) -
            (nu c m τ 0 / nu c m τ 2) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
          (∫ p : Mom3, f 3 p / energy c (m 3) p) -
            (nu c m τ 0 / nu c m τ 3) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) := by
  have hβ : 0 < β := ((mem_feasibleDomain c h m τ g f (μ0, β)).mp hmem).1
  have hx_mem : mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β ∈
      Ioo (muXLo c m τ f) (muXHi c m τ f) :=
    (mem_feasibleMuDomain_iff_mem_Ioo hc hh hm hg hβ μ0).mp
      ((mem_feasibleMuDomain c h m τ g f β μ0).mpr hmem)
  obtain ⟨_, hpos1, hpos2, hpos3⟩ := muRelFactors_pos_on_Ioo hc hm hτ hx_mem
  obtain ⟨μ1, hμ1, hμ1_uniq⟩ :=
    existsUnique_mu_of_mTildeIntegral_mul_juttnerCoeff_eq hc hh (hm 1) (hg 1) hβ hpos1
  obtain ⟨μ2, hμ2, hμ2_uniq⟩ :=
    existsUnique_mu_of_mTildeIntegral_mul_juttnerCoeff_eq hc hh (hm 2) (hg 2) hβ hpos2
  obtain ⟨μ3, hμ3, hμ3_uniq⟩ :=
    existsUnique_mu_of_mTildeIntegral_mul_juttnerCoeff_eq hc hh (hm 3) (hg 3) hβ hpos3
  refine ⟨![μ0, μ1, μ2, μ3], ⟨rfl, hμ1, hμ2, hμ3⟩, ?_⟩
  intro μ' ⟨h0, h1, h2, h3⟩
  rw [h0] at h1 h2 h3
  ext i; fin_cases i
  exacts [h0, hμ1_uniq (μ' 1) h1, hμ2_uniq (μ' 2) h2, hμ3_uniq (μ' 3) h3]

private lemma generic_params_iff_aux {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (μ : Fin 4 → ℝ) (U : FourVec) (β : ℝ) :
    (0 < β ∧ 0 < U.1 ∧ TauCeti.minkowskiNormSq U = c ^ 2 ∧
        MassActionLaw μ ∧ ConservationConstraints c h m τ g f μ U β) ↔
      (U = (zInvariant c m τ f)⁻¹ •
            ∑ i : Fin 4,
              (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
                eckartFourVelocity c (m i) (f i) ∧
        β ∈ feasibleBetaDomain c m τ f ∧
        phiFun c m τ f β = (g 0 * g 1) / (g 2 * g 3) ∧
        mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β =
          (∫ p : Mom3, f 0 p / energy c (m 0) p) +
            (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 0 * xiFun c m β) ∧
        mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
          (∫ p : Mom3, f 1 p / energy c (m 1) p) +
            (nu c m τ 0 / nu c m τ 1) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
          (∫ p : Mom3, f 2 p / energy c (m 2) p) -
            (nu c m τ 0 / nu c m τ 2) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
          (∫ p : Mom3, f 3 p / energy c (m 3) p) -
            (nu c m τ 0 / nu c m τ 3) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p)) := by
  constructor
  · rintro ⟨hβ, hU0, hUc, hmas, hcons⟩
    obtain ⟨hU_eq, hma1, hma2, hma3, hma_xi⟩ :=
      proposition_JF1 hc hh hm hτ hg hf_nonneg hf_int hf_ne hβ hU0 hUc hcons
    have hmem :=
      mem_feasibleDomain_of_conservationConstraints hc hh hm hτ hg hf_nonneg hf_int hf_ne
        hβ hU0 hUc hcons
    have hlhs := muRelLHS_eq_of_massActionLaw hc hh hm hg hmem hma1 hma2 hma3 hmas
    obtain ⟨hβD, hphi, hm0⟩ :=
      (generic_coupledSystem_iff hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ (μ 0) β).mp
        ⟨hmem, hma_xi, hlhs⟩
    exact ⟨hU_eq, hβD, hphi, hm0, hma1, hma2, hma3⟩
  · rintro ⟨rfl, hβD, hphi, hm0, hma1, hma2, hma3⟩
    have hβ : 0 < β := ((mem_feasibleBetaDomain c m τ f β).mp hβD).1
    have hU_fst := eckartMixtureFourVelocity_fst_pos hc hm hτ hf_nonneg hf_int hf_ne
    have hU_norm := minkowskiNormSq_eckartMixtureFourVelocity hc hm hτ hf_nonneg hf_int hf_ne
    obtain ⟨hmem, hma_xi, hlhs⟩ :=
      (generic_coupledSystem_iff hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ (μ 0) β).mpr
        ⟨hβD, hphi, hm0⟩
    exact ⟨hβ, hU_fst, hU_norm, massActionLaw_of_muRelLHS hc hh hm hg hmem hma1 hma2 hma3 hlhs,
      conservationConstraints_of_JF1 hc hm hτ hf_nonneg hf_int hf_ne
        hβ hU_fst hU_norm rfl hma1 hma2 hma3 hma_xi⟩

/-- Generic branch (`xiFun c m (betaSharp c m τ f) ≠ 0`): unique existence and explicit
characterization of the reactive Jüttner equilibrium parameters `(μ, U, β)`. -/
theorem theorem_JF3_generic {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    (∃! param : (Fin 4 → ℝ) × FourVec × ℝ,
      0 < param.2.2 ∧ 0 < param.2.1.1 ∧ TauCeti.minkowskiNormSq param.2.1 = c ^ 2 ∧
        MassActionLaw param.1 ∧
        ConservationConstraints c h m τ g f param.1 param.2.1 param.2.2) ∧
      ∀ (μ : Fin 4 → ℝ) (U : FourVec) (β : ℝ),
        (0 < β ∧ 0 < U.1 ∧ TauCeti.minkowskiNormSq U = c ^ 2 ∧
            MassActionLaw μ ∧ ConservationConstraints c h m τ g f μ U β) ↔
          (U = (zInvariant c m τ f)⁻¹ •
                ∑ i : Fin 4,
                  (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
                    eckartFourVelocity c (m i) (f i) ∧
            β ∈ feasibleBetaDomain c m τ f ∧
            phiFun c m τ f β = (g 0 * g 1) / (g 2 * g 3) ∧
            mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β =
              (∫ p : Mom3, f 0 p / energy c (m 0) p) +
                (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 0 * xiFun c m β) ∧
            mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
              (∫ p : Mom3, f 1 p / energy c (m 1) p) +
                (nu c m τ 0 / nu c m τ 1) *
                  (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                    ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
            mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
              (∫ p : Mom3, f 2 p / energy c (m 2) p) -
                (nu c m τ 0 / nu c m τ 2) *
                  (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                    ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
            mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
              (∫ p : Mom3, f 3 p / energy c (m 3) p) -
                (nu c m τ 0 / nu c m τ 3) *
                  (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                    ∫ p : Mom3, f 0 p / energy c (m 0) p)) := by
  have hiff := generic_params_iff_aux hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ
  refine ⟨?_, hiff⟩
  obtain ⟨⟨μ0, β⟩, hcoupled, hcoupled_uniq⟩ :=
    generic_existsUnique_coupledSystem hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ
  obtain ⟨hβD, hphi, hm0⟩ :=
    (generic_coupledSystem_iff hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ μ0 β).mp hcoupled
  obtain ⟨μ, ⟨hμ0_eq, hma1, hma2, hma3⟩, hμ_uniq⟩ :=
    existsUnique_chemicalPotentials_of_feasibleDomain hc hh hm hτ hg hcoupled.1
  refine ⟨(μ, _, β), (hiff μ _ β).mpr ⟨rfl, hβD, hphi, hμ0_eq ▸ hm0, hma1, hma2, hma3⟩, ?_⟩
  rintro ⟨μ', U', β'⟩ hsol'
  obtain ⟨rfl, hβ'D, hphi', hm0', hma1', hma2', hma3'⟩ := (hiff μ' U' β').mp hsol'
  have hpair_eq : (μ' 0, β') = (μ0, β) :=
    hcoupled_uniq (μ' 0, β')
      ((generic_coupledSystem_iff hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ (μ' 0) β').mpr
        ⟨hβ'D, hphi', hm0'⟩)
  have hμ'0 : μ' 0 = μ0 := congrArg Prod.fst hpair_eq
  have hβ' : β' = β := congrArg Prod.snd hpair_eq
  subst hβ'
  have hμ_eq : μ' = μ := hμ_uniq μ' ⟨hμ'0, hma1', hma2', hma3'⟩
  subst hμ_eq
  rfl

/-- Non-generic branch (`xiFun c m (betaSharp c m τ f) = 0`): along `β̃ = betaSharp c m τ f`,
there exists a unique chemical-potential vector `μ : Fin 4 → ℝ` with `μ 0 ∈ D_μ` solving both
`MassActionLaw` and `ConservationConstraints` with the explicit mixture Eckart four-velocity. -/
theorem theorem_JF3_nonGeneric_on_betaSharp {c h : ℝ} {m τ g : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hg : ∀ i, 0 < g i) (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ0 : xiFun c m (betaSharp c m τ f) = 0) :
    ∃! μ : Fin 4 → ℝ,
      μ 0 ∈ feasibleMuDomain c h m τ g f (betaSharp c m τ f) ∧
        muRelLHS c h m τ g f (μ 0) (betaSharp c m τ f) = (g 0 * g 1) / (g 2 * g 3) ∧
        MassActionLaw μ ∧
        ConservationConstraints c h m τ g f μ
          ((zInvariant c m τ f)⁻¹ •
            ∑ i : Fin 4,
              (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
                eckartFourVelocity c (m i) (f i))
          (betaSharp c m τ f) ∧
        mTildeIntegral c (m 1) (betaSharp c m τ f) *
            juttnerCoeff h (g 1) (μ 1) (betaSharp c m τ f) =
          (∫ p : Mom3, f 1 p / energy c (m 1) p) +
            (nu c m τ 0 / nu c m τ 1) *
              (mTildeIntegral c (m 0) (betaSharp c m τ f) *
                  juttnerCoeff h (g 0) (μ 0) (betaSharp c m τ f) -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 2) (betaSharp c m τ f) *
            juttnerCoeff h (g 2) (μ 2) (betaSharp c m τ f) =
          (∫ p : Mom3, f 2 p / energy c (m 2) p) -
            (nu c m τ 0 / nu c m τ 2) *
              (mTildeIntegral c (m 0) (betaSharp c m τ f) *
                  juttnerCoeff h (g 0) (μ 0) (betaSharp c m τ f) -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 3) (betaSharp c m τ f) *
            juttnerCoeff h (g 3) (μ 3) (betaSharp c m τ f) =
          (∫ p : Mom3, f 3 p / energy c (m 3) p) -
            (nu c m τ 0 / nu c m τ 3) *
              (mTildeIntegral c (m 0) (betaSharp c m τ f) *
                  juttnerCoeff h (g 0) (μ 0) (betaSharp c m τ f) -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) := by
  let βs := betaSharp c m τ f
  let U_star : FourVec :=
    (zInvariant c m τ f)⁻¹ •
      ∑ i : Fin 4,
        (nu c m τ i * eckartNumberDensity c (m i) (f i)) • eckartFourVelocity c (m i) (f i)
  have hβs : 0 < βs := betaSharp_pos hc hm hτ hf_nonneg hf_int hf_ne
  have hU_fst : 0 < U_star.1 := eckartMixtureFourVelocity_fst_pos hc hm hτ hf_nonneg hf_int hf_ne
  have hU_norm : TauCeti.minkowskiNormSq U_star = c ^ 2 :=
    minkowskiNormSq_eckartMixtureFourVelocity hc hm hτ hf_nonneg hf_int hf_ne
  obtain ⟨μ0, ⟨hμ0_mem, hma_xi, hlhs⟩, hμ0_uniq⟩ :=
    remark_nonGeneric_existsUnique_on_betaSharp hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ0
  have hμ0_dom : (μ0, βs) ∈ feasibleDomain c h m τ g f :=
    (mem_feasibleMuDomain c h m τ g f βs μ0).mp hμ0_mem
  obtain ⟨μ, ⟨hμ0_eq, hma1, hma2, hma3⟩, hμ_uniq⟩ :=
    existsUnique_chemicalPotentials_of_feasibleDomain hc hh hm hτ hg hμ0_dom
  have hμ_dom : (μ 0, βs) ∈ feasibleDomain c h m τ g f := hμ0_eq ▸ hμ0_dom
  have hμ_mem : μ 0 ∈ feasibleMuDomain c h m τ g f βs := hμ0_eq ▸ hμ0_mem
  have hmas : MassActionLaw μ :=
    massActionLaw_of_muRelLHS hc hh hm hg hμ_dom hma1 hma2 hma3 (hμ0_eq ▸ hlhs)
  have hcons : ConservationConstraints c h m τ g f μ U_star βs :=
    conservationConstraints_of_JF1 hc hm hτ hf_nonneg hf_int hf_ne hβs hU_fst hU_norm rfl
      hma1 hma2 hma3 (hμ0_eq ▸ hma_xi)
  refine ⟨μ, ⟨hμ_mem, hμ0_eq ▸ hlhs, hmas, hcons, hma1, hma2, hma3⟩, ?_⟩
  rintro μ' ⟨hμ'_mem, hlhs', _, hcons', hma1', hma2', hma3'⟩
  obtain ⟨_, _, _, _, hma_xi'⟩ :=
    proposition_JF1 hc hh hm hτ hg hf_nonneg hf_int hf_ne hβs hU_fst hU_norm hcons'
  have hμ'0 : μ' 0 = μ0 := hμ0_uniq (μ' 0) ⟨hμ'_mem, hma_xi', hlhs'⟩
  exact hμ_uniq μ' ⟨hμ'0, hma1', hma2', hma3'⟩

/-- Main existence and classification theorem for the reactive Jüttner attractor: under positive
physical parameters and non-trivial nonnegative integrable momentum distributions, there always
exists a reactive Jüttner distribution satisfying the mass-action law and BGK conservation
constraints with explicit mixture four-velocity and species chemical-potential relations, unique
in the generic case `xiFun c m (betaSharp c m τ f) ≠ 0` and constructible on `β#` via `D_μ` in
the non-generic case `xiFun c m (betaSharp c m τ f) = 0`. -/
theorem theorem_JF3 {c h : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    (∃ (μ : Fin 4 → ℝ) (U : FourVec) (β : ℝ),
      0 < β ∧ 0 < U.1 ∧ TauCeti.minkowskiNormSq U = c ^ 2 ∧
        MassActionLaw μ ∧ ConservationConstraints c h m τ g f μ U β ∧
        U = (zInvariant c m τ f)⁻¹ •
            ∑ i : Fin 4,
              (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
                eckartFourVelocity c (m i) (f i) ∧
        mTildeIntegral c (m 1) β * juttnerCoeff h (g 1) (μ 1) β =
          (∫ p : Mom3, f 1 p / energy c (m 1) p) +
            (nu c m τ 0 / nu c m τ 1) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 2) β * juttnerCoeff h (g 2) (μ 2) β =
          (∫ p : Mom3, f 2 p / energy c (m 2) p) -
            (nu c m τ 0 / nu c m τ 2) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 3) β * juttnerCoeff h (g 3) (μ 3) β =
          (∫ p : Mom3, f 3 p / energy c (m 3) p) -
            (nu c m τ 0 / nu c m τ 3) *
              (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) (μ 0) β -
                ∫ p : Mom3, f 0 p / energy c (m 0) p)) ∧
      (xiFun c m (betaSharp c m τ f) ≠ 0 →
        ∃! param : (Fin 4 → ℝ) × FourVec × ℝ,
          0 < param.2.2 ∧ 0 < param.2.1.1 ∧ TauCeti.minkowskiNormSq param.2.1 = c ^ 2 ∧
            MassActionLaw param.1 ∧
            ConservationConstraints c h m τ g f param.1 param.2.1 param.2.2) ∧
      (xiFun c m (betaSharp c m τ f) = 0 →
        ∃ μ : Fin 4 → ℝ,
          μ 0 ∈ feasibleMuDomain c h m τ g f (betaSharp c m τ f) ∧
            muRelLHS c h m τ g f (μ 0) (betaSharp c m τ f) = (g 0 * g 1) / (g 2 * g 3) ∧
            MassActionLaw μ ∧
            ConservationConstraints c h m τ g f μ
              ((zInvariant c m τ f)⁻¹ •
                ∑ i : Fin 4,
                  (nu c m τ i * eckartNumberDensity c (m i) (f i)) •
                    eckartFourVelocity c (m i) (f i))
              (betaSharp c m τ f)) := by
  refine ⟨?_, fun hξ ↦ (theorem_JF3_generic hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ).1,
    fun hξ0 ↦ ?_⟩
  · by_cases hξ : xiFun c m (betaSharp c m τ f) = 0
    · obtain ⟨μ, ⟨_, _, hmas, hcons, hma1, hma2, hma3⟩, _⟩ :=
        theorem_JF3_nonGeneric_on_betaSharp hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ
      exact ⟨μ, _, betaSharp c m τ f,
        betaSharp_pos hc hm hτ hf_nonneg hf_int hf_ne,
        eckartMixtureFourVelocity_fst_pos hc hm hτ hf_nonneg hf_int hf_ne,
        minkowskiNormSq_eckartMixtureFourVelocity hc hm hτ hf_nonneg hf_int hf_ne,
        hmas, hcons, rfl, hma1, hma2, hma3⟩
    · obtain ⟨⟨⟨μ, U, β⟩, hsol, _⟩, hiff⟩ :=
        theorem_JF3_generic hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ
      obtain ⟨hU, _, _, _, hma1, hma2, hma3⟩ := (hiff μ U β).mp hsol
      exact ⟨μ, U, β, hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2,
        hU, hma1, hma2, hma3⟩
  · obtain ⟨μ, ⟨hmem, hlhs, hmas, hcons, _, _, _⟩, _⟩ :=
      theorem_JF3_nonGeneric_on_betaSharp hc hh hm hτ hg hf_nonneg hf_int hf_ne hξ0
    exact ⟨μ, hmem, hlhs, hmas, hcons⟩

/-! ### Concrete 3D rest-frame scaled Maxwell–Jüttner family and non-vacuity witnesses -/

/-- Four-species rest-frame scaled Maxwell–Jüttner distribution family
`f_i(p) = a_i * exp (-c * β₀ * energy c (m_i) p)` on 3D momentum space `Mom3`. -/
def restJuttnerFamily (c : ℝ) (m : Fin 4 → ℝ) (β₀ : ℝ) (a : Fin 4 → ℝ) :
    Fin 4 → Mom3 → ℝ :=
  fun i p ↦ a i * Real.exp (-c * β₀ * energy c (m i) p)

/-- Unapplied formula for `restJuttnerFamily`. -/
theorem restJuttnerFamily_def (c : ℝ) (m : Fin 4 → ℝ) (β₀ : ℝ) (a : Fin 4 → ℝ) :
    restJuttnerFamily c m β₀ a = fun i p ↦ a i * Real.exp (-c * β₀ * energy c (m i) p) := by
  rfl

/-- Pointwise evaluation of `restJuttnerFamily`. -/
@[simp]
theorem restJuttnerFamily_apply (c : ℝ) (m : Fin 4 → ℝ) (β₀ : ℝ) (a : Fin 4 → ℝ)
    (i : Fin 4) (p : Mom3) :
    restJuttnerFamily c m β₀ a i p = a i * Real.exp (-c * β₀ * energy c (m i) p) := by
  rfl

/-- Pointwise strict positivity of `restJuttnerFamily` for positive amplitudes `a`. -/
theorem restJuttnerFamily_pos {c : ℝ} {m : Fin 4 → ℝ} {β₀ : ℝ} {a : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (i : Fin 4) (p : Mom3) :
    0 < restJuttnerFamily c m β₀ a i p := by
  rw [restJuttnerFamily_apply]
  exact mul_pos (ha i) (Real.exp_pos _)

/-- Continuity of each species distribution in `restJuttnerFamily`. -/
theorem continuous_restJuttnerFamily (c : ℝ) (m : Fin 4 → ℝ) (β₀ : ℝ) (a : Fin 4 → ℝ)
    (i : Fin 4) :
    Continuous (restJuttnerFamily c m β₀ a i) := by
  rw [show restJuttnerFamily c m β₀ a i =
      fun p : Mom3 ↦ a i * Real.exp (-c * β₀ * energy c (m i) p) from
    funext (restJuttnerFamily_apply c m β₀ a i)]
  exact continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_energy c (m i))))

/-- Integrability of each species distribution in `restJuttnerFamily` for `0 < c`, `0 < m_i`,
and `0 < β₀`. -/
theorem integrable_restJuttnerFamily {c : ℝ} {m : Fin 4 → ℝ} {β₀ : ℝ} {a : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hβ₀ : 0 < β₀) (i : Fin 4) :
    Integrable (restJuttnerFamily c m β₀ a i) := by
  rw [show restJuttnerFamily c m β₀ a i =
      fun p : Mom3 ↦ a i * Real.exp (-c * β₀ * energy c (m i) p) from
    funext (restJuttnerFamily_apply c m β₀ a i)]
  exact (integrable_exp_neg_energy hc (hm i) hβ₀).const_mul (a i)

private lemma integral_restJuttnerFamily_div_energy (c : ℝ) (m : Fin 4 → ℝ) (β₀ : ℝ)
    (a : Fin 4 → ℝ) (i : Fin 4) :
    (∫ p : Mom3, restJuttnerFamily c m β₀ a i p / energy c (m i) p) =
      a i * mTildeIntegral c (m i) β₀ := by
  have heq : (fun p : Mom3 ↦ restJuttnerFamily c m β₀ a i p / energy c (m i) p) =
      fun p : Mom3 ↦ a i * (Real.exp (-c * β₀ * energy c (m i) p) / energy c (m i) p) := by
    ext p
    rw [restJuttnerFamily_apply, mul_div_assoc]
  rw [heq, integral_const_mul, ← mTildeIntegral_def]

/-- Non-vanishing modulo null sets for each species in `restJuttnerFamily`. -/
theorem not_ae_eq_zero_restJuttnerFamily {c : ℝ} {m : Fin 4 → ℝ} {β₀ : ℝ} {a : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hβ₀ : 0 < β₀) (ha : ∀ i, 0 < a i) (i : Fin 4) :
    ¬ restJuttnerFamily c m β₀ a i =ᵐ[volume] 0 := by
  intro hae
  have hzero : (∫ p : Mom3, restJuttnerFamily c m β₀ a i p / energy c (m i) p) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with p hp
    change restJuttnerFamily c m β₀ a i p / energy c (m i) p = 0
    rw [hp, Pi.zero_apply, zero_div]
  rw [integral_restJuttnerFamily_div_energy] at hzero
  exact (mul_pos (ha i) (mTildeIntegral_pos hc (hm i) hβ₀)).ne' hzero

private lemma partialParticleFourFlow_restJuttnerFamily {c : ℝ} {m : Fin 4 → ℝ} {β₀ : ℝ}
    {a : Fin 4 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hβ₀ : 0 < β₀) (i : Fin 4) :
    partialParticleFourFlow c (m i) (restJuttnerFamily c m β₀ a i) =
      (c * a i * mIntegral c (m i) β₀, (0 : Mom3)) := by
  rw [partialParticleFourFlow_def]
  have heq : (fun p : Mom3 ↦
      (restJuttnerFamily c m β₀ a i p / energy c (m i) p) • fourMom c (m i) p) =
      fun p : Mom3 ↦ a i • ((Real.exp (-c * β₀ * energy c (m i) p) / energy c (m i) p) •
        fourMom c (m i) p) :=
    funext fun p ↦ by rw [restJuttnerFamily_apply, mul_div_assoc, mul_smul]
  rw [heq, integral_smul, integral_fourMom_smul_exp_neg_energy_div hc (hm i) hβ₀]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.smul_snd, smul_zero]

private lemma zInvariant_restJuttnerFamily {c : ℝ} {m τ : Fin 4 → ℝ} {β₀ : ℝ} {a : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hβ₀ : 0 < β₀)
    (ha : ∀ i, 0 < a i) :
    zInvariant c m τ (restJuttnerFamily c m β₀ a) =
      ∑ i : Fin 4, nu c m τ i * a i * mIntegral c (m i) β₀ := by
  rw [zInvariant_def]
  have hsum : (∑ i : Fin 4,
      nu c m τ i • partialParticleFourFlow c (m i) (restJuttnerFamily c m β₀ a i)) =
      (c * ∑ i : Fin 4, nu c m τ i * a i * mIntegral c (m i) β₀, (0 : Mom3)) := by
    simp_rw [partialParticleFourFlow_restJuttnerFamily hc hm hβ₀]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero]
  have hS_pos : 0 < ∑ i : Fin 4, nu c m τ i * a i * mIntegral c (m i) β₀ :=
    Finset.sum_pos (fun i _ ↦ mul_pos (mul_pos (nu_pos hc hm hτ i) (ha i))
      (mIntegral_pos hc (hm i) hβ₀)) Finset.univ_nonempty
  rw [hsum, TauCeti.minkowskiNormSq_def]
  have hsq : (c * ∑ i : Fin 4, nu c m τ i * a i * mIntegral c (m i) β₀) ^ 2 - ‖(0 : Mom3)‖ ^ 2 =
      (c * ∑ i : Fin 4, nu c m τ i * a i * mIntegral c (m i) β₀) ^ 2 := by
    rw [norm_zero]; ring
  rw [hsq, Real.sqrt_sq (mul_pos hc hS_pos).le, mul_div_cancel_left₀ _ hc.ne']

/-- Exact root identity `betaSharp c m τ (restJuttnerFamily c m β₀ a) = β₀` for arbitrary
positive species amplitudes `a : Fin 4 → ℝ`. -/
theorem betaSharp_restJuttnerFamily {c : ℝ} {m τ : Fin 4 → ℝ} {β₀ : ℝ} {a : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hβ₀ : 0 < β₀)
    (ha : ∀ i, 0 < a i) :
    betaSharp c m τ (restJuttnerFamily c m β₀ a) = β₀ := by
  have hf_nn : ∀ i p, 0 ≤ restJuttnerFamily c m β₀ a i p :=
    fun i p ↦ (restJuttnerFamily_pos ha i p).le
  have hf_int : ∀ i, Integrable (restJuttnerFamily c m β₀ a i) :=
    integrable_restJuttnerFamily hc hm hβ₀
  have hf_ne : ∀ i, ¬ restJuttnerFamily c m β₀ a i =ᵐ[volume] 0 :=
    not_ae_eq_zero_restJuttnerFamily hc hm hβ₀ ha
  symm
  rw [← zInvariant_sub_sigmaFun_eq_zero_iff hc hm hτ hf_nn hf_int hf_ne hβ₀,
    zInvariant_restJuttnerFamily hc hm hτ hβ₀ ha, sigmaFun_def]
  simp_rw [integral_restJuttnerFamily_div_energy, mRatio_apply]
  have hsum_eq : (∑ i : Fin 4, mIntegral c (m i) β₀ / mTildeIntegral c (m i) β₀ *
      nu c m τ i * (a i * mTildeIntegral c (m i) β₀)) =
      ∑ i : Fin 4, nu c m τ i * a i * mIntegral c (m i) β₀ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [(mTildeIntegral_pos hc (hm i) hβ₀).ne']
  rw [hsum_eq, sub_self]

private lemma integrable_bgkRelaxation_mul_log_restJuttnerFamily
    {c h β β₀ : ℝ} {m τ g a : Fin 4 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hg : ∀ i, 0 < g i)
    (hβ : 0 < β) (hβ₀ : 0 < β₀) (ha : ∀ i, 0 < a i) (hU0 : 0 < U.1)
    (hUc : TauCeti.minkowskiNormSq U = c ^ 2) (i : Fin 4) :
    Integrable (fun p : Mom3 ↦
      bgkRelaxation c h m τ g (restJuttnerFamily c m β₀ a) μ U β i p *
        Real.log (h ^ 3 * restJuttnerFamily c m β₀ a i p / g i)) := by
  let L := Real.log (h ^ 3 * a i / g i)
  have h1 : Integrable (fun p : Mom3 ↦
      juttner c h (g i) (m i) (μ i) U β p / energy c (m i) p -
        restJuttnerFamily c m β₀ a i p / energy c (m i) p) :=
    (integrable_juttner_div_energy hc (hm i) hβ hU0 hUc).sub
      (integrable_f_div_energy hc (hm i) (integrable_restJuttnerFamily hc hm hβ₀ i))
  have h2 : Integrable (fun p : Mom3 ↦
      juttner c h (g i) (m i) (μ i) U β p - restJuttnerFamily c m β₀ a i p) :=
    (integrable_juttner hc (hm i) hβ hU0 hUc).sub (integrable_restJuttnerFamily hc hm hβ₀ i)
  refine ((h1.const_mul (L * nu c m τ i)).sub
    (h2.const_mul (c * β₀ * nu c m τ i))).congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.sub_apply]
  have hpos_coef : 0 < h ^ 3 * a i / g i := div_pos (mul_pos (pow_pos hh 3) (ha i)) (hg i)
  have hlog : Real.log (h ^ 3 * restJuttnerFamily c m β₀ a i p / g i) =
      L - c * β₀ * energy c (m i) p := by
    rw [restJuttnerFamily_apply,
      show h ^ 3 * (a i * Real.exp (-c * β₀ * energy c (m i) p)) / g i =
        (h ^ 3 * a i / g i) * Real.exp (-c * β₀ * energy c (m i) p) by ring,
      Real.log_mul hpos_coef.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [L]; ring
  rw [bgkRelaxation_def, hlog]
  field_simp [(energy_pos hc (hm i) p).ne']

private lemma strict_dissipation_restJuttnerFamily
    {c h β β₀ : ℝ} {m τ g a : Fin 4 → ℝ} {μ : Fin 4 → ℝ} {U : FourVec}
    (hc : 0 < c) (hh : 0 < h) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hβ : 0 < β) (hβ₀ : 0 < β₀) (ha : ∀ i, 0 < a i)
    (hane : a 0 * a 1 / (a 2 * a 3) ≠ g 0 * g 1 / (g 2 * g 3))
    (hU0 : 0 < U.1) (hUc : TauCeti.minkowskiNormSq U = c ^ 2)
    (hma : MassActionLaw μ)
    (hcons : ConservationConstraints c h m τ g (restJuttnerFamily c m β₀ a) μ U β) :
    (∑ i : Fin 4, ∫ p : Mom3,
      bgkRelaxation c h m τ g (restJuttnerFamily c m β₀ a) μ U β i p *
        Real.log (h ^ 3 * restJuttnerFamily c m β₀ a i p / g i)) < 0 := by
  let f := restJuttnerFamily c m β₀ a
  have hH_int : ∀ i, Integrable (fun p : Mom3 ↦
      bgkRelaxation c h m τ g f μ U β i p * Real.log (h ^ 3 * f i p / g i)) :=
    integrable_bgkRelaxation_mul_log_restJuttnerFamily hc hh hm hg hβ hβ₀ ha hU0 hUc
  have hle := (theorem_htheorem2 hc hh hm hτ hg
    (fun i ↦ Eventually.of_forall (restJuttnerFamily_pos ha i))
    (integrable_restJuttnerFamily hc hm hβ₀) hH_int hβ hU0 hUc hma hcons).1
  have heq_iff := theorem_htheorem2_continuous_eq_iff hc hh hm hτ hg
    (continuous_restJuttnerFamily c m β₀ a) (restJuttnerFamily_pos ha)
    (integrable_restJuttnerFamily hc hm hβ₀) hH_int hβ hU0 hUc hma hcons
  refine lt_of_le_of_ne hle fun hzero ↦ ?_
  have hall : ∀ i p, restJuttnerFamily c m β₀ a i p = juttner c h (g i) (m i) (μ i) U β p :=
    heq_iff.mp hzero
  have hf_nn : ∀ i p, 0 ≤ f i p := fun i p ↦ (restJuttnerFamily_pos ha i p).le
  have hf_int : ∀ i, Integrable (f i) := integrable_restJuttnerFamily hc hm hβ₀
  have hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0 := not_ae_eq_zero_restJuttnerFamily hc hm hβ₀ ha
  obtain ⟨hU_eq, _, _, _, _⟩ :=
    proposition_JF1 hc hh hm hτ hg hf_nn hf_int hf_ne hβ hU0 hUc hcons
  have hU_snd : U.2 = 0 := by
    rw [hU_eq]
    have hterm : ∀ i : Fin 4,
        ((nu c m τ i * eckartNumberDensity c (m i) (f i)) •
          eckartFourVelocity c (m i) (f i)).2 = 0 := fun i ↦ by
      rw [mul_smul, eckartNumberDensity_smul_eckartFourVelocity hc (hm i) (hf_nn i)
        (hf_int i) (hf_ne i), partialParticleFourFlow_restJuttnerFamily hc hm hβ₀ i]
      simp only [Prod.smul_snd, smul_zero]
    simp only [Prod.smul_snd, Prod.snd_sum, hterm, Finset.sum_const_zero, smul_zero]
  have hU_fst : U.1 = c := by
    have hn := hUc
    rw [TauCeti.minkowskiNormSq_def, hU_snd, norm_zero, sq] at hn
    nlinarith [hU0, hc]
  have hU_pair : U = (c, (0 : Mom3)) := Prod.ext hU_fst hU_snd
  have hm0_int : ∀ i : Fin 4, a i * mTildeIntegral c (m i) β₀ =
      mTildeIntegral c (m i) β * juttnerCoeff h (g i) (μ i) β := fun i ↦ by
    have hcongr : (∫ p : Mom3, restJuttnerFamily c m β₀ a i p / energy c (m i) p) =
        ∫ p : Mom3, juttner c h (g i) (m i) (μ i) U β p / energy c (m i) p :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp only; rw [hall i p])
    rwa [integral_restJuttnerFamily_div_energy,
      integral_juttner_div_energy hc (hm i) hβ hU0 hUc] at hcongr
  have hlor : ∀ p : Mom3, lorentzInner (c, (0 : Mom3)) (fourMom c (m 0) p) =
      c * energy c (m 0) p := fun p ↦ by
    rw [lorentzInner_apply, fourMom_fst, fourMom_snd, inner_zero_left, sub_zero]
  have hlog_eq : ∀ p : Mom3,
      Real.log (a 0) - c * β₀ * energy c (m 0) p =
        Real.log (juttnerCoeff h (g 0) (μ 0) β) - c * β * energy c (m 0) p := fun p ↦ by
    have hp := hall 0 p
    rw [hU_pair, restJuttnerFamily_apply, juttner_eq_coeff_mul_exp, hlor p] at hp
    have hlogp := congrArg Real.log hp
    rw [Real.log_mul (ha 0).ne' (Real.exp_pos _).ne',
      Real.log_mul (juttnerCoeff_pos hh (hg 0) (μ 0) β).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hlogp
    linarith
  let p₁ : Mom3 := EuclideanSpace.single 0 1
  have hp1_pos : 0 < ‖p₁‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hcoord := congrArg (fun v : Mom3 ↦ v 0) h0
    simp [p₁] at hcoord
  have hE_lt : energy c (m 0) (0 : Mom3) < energy c (m 0) p₁ := by
    rw [energy_def, energy_def, norm_zero]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hp1_pos])
  have hdiff := congrArg₂ (· - ·) (hlog_eq 0) (hlog_eq p₁)
  have hβ_eq : β = β₀ := by
    have hmul0 : c * (β - β₀) * (energy c (m 0) p₁ - energy c (m 0) 0) = 0 := by linarith
    have hcβ : c * (β - β₀) = 0 := (mul_eq_zero.mp hmul0).resolve_right (sub_pos.mpr hE_lt).ne'
    linarith [(mul_eq_zero.mp hcβ).resolve_left hc.ne']
  subst hβ_eq
  have ha_eq : ∀ i : Fin 4, juttnerCoeff h (g i) (μ i) β = a i := fun i ↦
    mul_left_cancel₀ (mTildeIntegral_pos hc (hm i) hβ).ne' (by linarith [hm0_int i])
  have hrat := (massActionLaw_iff_juttnerCoeff_ratio hh hg hβ).mp hma
  simp_rw [ha_eq] at hrat
  exact hane hrat

/-- Concrete 3D unequal-mass reactive mixture witness (`m = ![2, 2, 1, 1]`, `massDefect m = 2`)
simultaneously inhabiting the generic branch `0 < xiFun 1 m (betaSharp 1 m τ f)` of the main
attractor theorem and strict H-theorem entropy dissipation `< 0`. -/
theorem intended_domain_generic_strict_dissipation_witness :
    let m : Fin 4 → ℝ := ![2, 2, 1, 1]
    let τ : Fin 4 → ℝ := ![1, 1, 1, 1]
    let g : Fin 4 → ℝ := ![1, 1, 1, 1]
    (∀ i, 0 < m i) ∧ m 0 ≠ m 2 ∧ massDefect m = 2 ∧
      ∃ (f : Fin 4 → Mom3 → ℝ) (μ : Fin 4 → ℝ) (U : FourVec) (β : ℝ),
        (∀ i p, 0 < f i p) ∧
        (∀ i, Continuous (f i)) ∧
        (∀ i, Integrable (f i)) ∧
        (∀ i, ¬ f i =ᵐ[volume] 0) ∧
        0 < xiFun 1 m (betaSharp 1 m τ f) ∧
        0 < β ∧ 0 < U.1 ∧ TauCeti.minkowskiNormSq U = 1 ^ 2 ∧
        MassActionLaw μ ∧
        ConservationConstraints 1 1 m τ g f μ U β ∧
        (∀ i, Integrable (fun p : Mom3 ↦
          bgkRelaxation 1 1 m τ g f μ U β i p * Real.log (1 ^ 3 * f i p / g i))) ∧
        (∑ i : Fin 4, ∫ p : Mom3,
          bgkRelaxation 1 1 m τ g f μ U β i p * Real.log (1 ^ 3 * f i p / g i)) < 0 := by
  let m : Fin 4 → ℝ := ![2, 2, 1, 1]
  let τ : Fin 4 → ℝ := ![1, 1, 1, 1]
  let g : Fin 4 → ℝ := ![1, 1, 1, 1]
  let a : Fin 4 → ℝ := ![2, 1, 1, 1]
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hτ : ∀ i, 0 < τ i := fun i ↦ by fin_cases i <;> norm_num [τ]
  have hg : ∀ i, 0 < g i := fun i ↦ by fin_cases i <;> norm_num [g]
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hΔ : massDefect m = 2 := by rw [massDefect_def]; norm_num [m]
  have hm02 : m 0 ≠ m 2 := by norm_num [m]
  have hlim : Tendsto (xiFun 1 m) atTop (𝓝 2) := by
    simpa [hΔ] using tendsto_xiFun_atTop (by norm_num : (0 : ℝ) < 1) hm
  obtain ⟨β₀, hxi_pos, hβ₀⟩ :=
    ((hlim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))).and
      (eventually_gt_atTop (0 : ℝ))).exists
  let f := restJuttnerFamily 1 m β₀ a
  have hf_pos : ∀ i p, 0 < f i p := restJuttnerFamily_pos ha
  have hf_nn : ∀ i p, 0 ≤ f i p := fun i p ↦ (hf_pos i p).le
  have hf_cont : ∀ i, Continuous (f i) := continuous_restJuttnerFamily 1 m β₀ a
  have hf_int : ∀ i, Integrable (f i) := integrable_restJuttnerFamily (by norm_num) hm hβ₀
  have hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0 := not_ae_eq_zero_restJuttnerFamily (by norm_num) hm hβ₀ ha
  have hbs : betaSharp 1 m τ f = β₀ := betaSharp_restJuttnerFamily (by norm_num) hm hτ hβ₀ ha
  have hxi_bs : 0 < xiFun 1 m (betaSharp 1 m τ f) := hbs ▸ hxi_pos
  obtain ⟨⟨μ, U, β, hβ, hU0, hUc, hma, hcons, _, _, _, _⟩, _, _⟩ :=
    theorem_JF3 (c := 1) (h := 1) (by norm_num) (by norm_num) hm hτ hg hf_nn hf_int hf_ne
  have hH_int : ∀ i, Integrable (fun p : Mom3 ↦
      bgkRelaxation 1 1 m τ g f μ U β i p * Real.log (1 ^ 3 * f i p / g i)) :=
    integrable_bgkRelaxation_mul_log_restJuttnerFamily (by norm_num) (by norm_num)
      hm hg hβ hβ₀ ha hU0 hUc
  have hane : a 0 * a 1 / (a 2 * a 3) ≠ g 0 * g 1 / (g 2 * g 3) := by norm_num [a, g]
  have hdiss := strict_dissipation_restJuttnerFamily (by norm_num) (by norm_num)
    hm hτ hg hβ hβ₀ ha hane hU0 hUc hma hcons
  exact ⟨hm, hm02, hΔ, f, μ, U, β, hf_pos, hf_cont, hf_int, hf_ne, hxi_bs,
    hβ, hU0, hUc, hma, hcons, hH_int, hdiss⟩

/-- Concrete 3D unequal-mass reactive mixture witness (`m = ![2, 1, 2, 1]`, `m 0 ≠ m 1`)
simultaneously inhabiting the non-generic branch `xiFun 1 m (betaSharp 1 m τ f) = 0`,
`feasibleMuDomain` solvability at `β# = 1`, and strict H-theorem entropy dissipation `< 0`. -/
theorem intended_domain_nonGeneric_strict_dissipation_witness :
    let m : Fin 4 → ℝ := ![2, 1, 2, 1]
    let τ : Fin 4 → ℝ := ![1, 1, 1, 1]
    let g : Fin 4 → ℝ := ![1, 1, 1, 1]
    (∀ i, 0 < m i) ∧ m 0 ≠ m 1 ∧
      ∃ (f : Fin 4 → Mom3 → ℝ) (μ : Fin 4 → ℝ) (U : FourVec),
        (∀ i p, 0 < f i p) ∧
        (∀ i, Continuous (f i)) ∧
        (∀ i, Integrable (f i)) ∧
        (∀ i, ¬ f i =ᵐ[volume] 0) ∧
        betaSharp 1 m τ f = 1 ∧
        xiFun 1 m (betaSharp 1 m τ f) = 0 ∧
        0 < U.1 ∧ TauCeti.minkowskiNormSq U = 1 ^ 2 ∧
        μ 0 ∈ feasibleMuDomain 1 1 m τ g f (betaSharp 1 m τ f) ∧
        MassActionLaw μ ∧
        ConservationConstraints 1 1 m τ g f μ U (betaSharp 1 m τ f) ∧
        (∀ i, Integrable (fun p : Mom3 ↦
          bgkRelaxation 1 1 m τ g f μ U (betaSharp 1 m τ f) i p *
            Real.log (1 ^ 3 * f i p / g i))) ∧
        (∑ i : Fin 4, ∫ p : Mom3,
          bgkRelaxation 1 1 m τ g f μ U (betaSharp 1 m τ f) i p *
            Real.log (1 ^ 3 * f i p / g i)) < 0 := by
  let m : Fin 4 → ℝ := ![2, 1, 2, 1]
  let τ : Fin 4 → ℝ := ![1, 1, 1, 1]
  let g : Fin 4 → ℝ := ![1, 1, 1, 1]
  let a : Fin 4 → ℝ := ![2, 1, 1, 1]
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hτ : ∀ i, 0 < τ i := fun i ↦ by fin_cases i <;> norm_num [τ]
  have hg : ∀ i, 0 < g i := fun i ↦ by fin_cases i <;> norm_num [g]
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hm01 : m 0 ≠ m 1 := by norm_num [m]
  let f := restJuttnerFamily 1 m 1 a
  have hf_pos : ∀ i p, 0 < f i p := restJuttnerFamily_pos ha
  have hf_nn : ∀ i p, 0 ≤ f i p := fun i p ↦ (hf_pos i p).le
  have hf_cont : ∀ i, Continuous (f i) := continuous_restJuttnerFamily 1 m 1 a
  have hf_int : ∀ i, Integrable (f i) :=
    integrable_restJuttnerFamily (by norm_num) hm (by norm_num)
  have hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0 :=
    not_ae_eq_zero_restJuttnerFamily (by norm_num) hm (by norm_num) ha
  have hbs : betaSharp 1 m τ f = 1 :=
    betaSharp_restJuttnerFamily (by norm_num) hm hτ (by norm_num) ha
  have hxi0 : xiFun 1 m (betaSharp 1 m τ f) = 0 := by
    have hm0 : m 0 = 2 := rfl; have hm1 : m 1 = 1 := rfl
    have hm2 : m 2 = 2 := rfl; have hm3 : m 3 = 1 := rfl
    rw [xiFun_def, hm0, hm1, hm2, hm3]; ring
  obtain ⟨_, _, hnonGen⟩ :=
    theorem_JF3 (c := 1) (h := 1) (by norm_num) (by norm_num) hm hτ hg hf_nn hf_int hf_ne
  obtain ⟨μ, hmem, _, hma, hcons⟩ := hnonGen hxi0
  let U : FourVec :=
    (zInvariant 1 m τ f)⁻¹ •
      ∑ i : Fin 4,
        (nu 1 m τ i * eckartNumberDensity 1 (m i) (f i)) • eckartFourVelocity 1 (m i) (f i)
  have hU0 : 0 < U.1 := eckartMixtureFourVelocity_fst_pos (by norm_num) hm hτ hf_nn hf_int hf_ne
  have hUc : TauCeti.minkowskiNormSq U = 1 ^ 2 :=
    minkowskiNormSq_eckartMixtureFourVelocity (by norm_num) hm hτ hf_nn hf_int hf_ne
  have hβ : 0 < betaSharp 1 m τ f := betaSharp_pos (by norm_num) hm hτ hf_nn hf_int hf_ne
  have hH_int : ∀ i, Integrable (fun p : Mom3 ↦
      bgkRelaxation 1 1 m τ g f μ U (betaSharp 1 m τ f) i p *
        Real.log (1 ^ 3 * f i p / g i)) :=
    integrable_bgkRelaxation_mul_log_restJuttnerFamily (by norm_num) (by norm_num)
      hm hg hβ (by norm_num) ha hU0 hUc
  have hane : a 0 * a 1 / (a 2 * a 3) ≠ g 0 * g 1 / (g 2 * g 3) := by norm_num [a, g]
  have hdiss := strict_dissipation_restJuttnerFamily (by norm_num) (by norm_num)
    hm hτ hg hβ (by norm_num) ha hane hU0 hUc hma hcons
  exact ⟨hm, hm01, f, μ, U, hf_pos, hf_cont, hf_int, hf_ne, hbs, hxi0,
    hU0, hUc, hmem, hma, hcons, hH_int, hdiss⟩

/-! ### Source proof-step discrepancy counterexamples on genuine physical carriers -/

/-- For all `0 < c`, `0 < m`, and `0 < β`, `mTildeIntegral c m β` is twice the expression
`2 * π * (m * c) / (c * β) * K_1(m * c² * β)`, and in particular strictly unequal to it. -/
theorem errata_line439_mTildeIntegral_factor_two_false {c m β : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hβ : 0 < β) :
    mTildeIntegral c m β ≠
        2 * Real.pi * (m * c) / (c * β) * Real.besselK 1 (m * c ^ 2 * β) ∧
      mTildeIntegral c m β =
        2 * (2 * Real.pi * (m * c) / (c * β) * Real.besselK 1 (m * c ^ 2 * β)) := by
  have heq : mTildeIntegral c m β =
      2 * (2 * Real.pi * (m * c) / (c * β) * Real.besselK 1 (m * c ^ 2 * β)) := by
    rw [mTildeIntegral_eq_besselK_one hc hm hβ]; field_simp [hc.ne', hβ.ne']; ring
  have hpos : 0 < mTildeIntegral c m β := mTildeIntegral_pos hc hm hβ
  exact ⟨fun hfalse ↦ by linarith, heq⟩

private lemma mTildeIntegral_anti_mass {c m₁ m₂ β : ℝ}
    (hc : 0 < c) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hβ : 0 < β) :
    mTildeIntegral c m₂ β ≤ mTildeIntegral c m₁ β := by
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  rw [mTildeIntegral_def, mTildeIntegral_def]
  refine integral_mono (integrable_exp_neg_energy_div hc hm₂ hβ)
    (integrable_exp_neg_energy_div hc hm₁ hβ) fun p ↦ ?_
  dsimp only
  have hE_le : energy c m₁ p ≤ energy c m₂ p := by
    rw [energy_def, energy_def]
    have hsq_le : (c * m₁) ^ 2 ≤ (c * m₂) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm₁₂ hc.le) 2
    exact Real.sqrt_le_sqrt (by linarith)
  have hexp_le : Real.exp (-c * β * energy c m₂ p) ≤ Real.exp (-c * β * energy c m₁ p) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_pos hc hβ])
  exact div_le_div₀ (Real.exp_pos _).le hexp_le (energy_pos hc hm₁ p) hE_le

/-- Concrete endothermic reactive mixture (`c = 1`, `m = ![1, 1, 2, 2]`, `massDefect m = -2 < 0`)
and genuine everywhere-positive smooth integrable 3D momentum distributions `f` with
`xiFun 1 m (betaSharp 1 m τ f) < 0` for which `feasibleBetaDomain 1 m τ f` is the unbounded
interval `(sInf D_β, ∞)`, `cInfinity 1 m τ f < 0`, and `mTildeProdRatio 1 m → 0` at `+∞`
(rather than `+∞`), while `phiFun 1 m τ f '' D_β = (0, ∞)` and unique solvability still hold. -/
theorem errata_line469_550_negative_massDefect_signs :
    let m : Fin 4 → ℝ := ![1, 1, 2, 2]
    let τ : Fin 4 → ℝ := ![1, 1, 1, 1]
    let g : Fin 4 → ℝ := ![1, 1, 1, 1]
    (∀ i, 0 < m i) ∧ (∀ i, 0 < τ i) ∧ (∀ i, 0 < g i) ∧
      massDefect m = -2 ∧
      Tendsto (mTildeProdRatio 1 m) atTop (𝓝 0) ∧
      ¬ Tendsto (mTildeProdRatio 1 m) atTop atTop ∧
      ∃ f : Fin 4 → Mom3 → ℝ,
        (∀ i p, 0 < f i p) ∧
        (∀ i, Continuous (f i)) ∧
        (∀ i, Integrable (f i)) ∧
        (∀ i, ¬ f i =ᵐ[volume] 0) ∧
        xiFun 1 m (betaSharp 1 m τ f) < 0 ∧
        ¬ BddAbove (feasibleBetaDomain 1 m τ f) ∧
        feasibleBetaDomain 1 m τ f = Ioi (sInf (feasibleBetaDomain 1 m τ f)) ∧
        cInfinity 1 m τ f < 0 ∧
        phiFun 1 m τ f '' feasibleBetaDomain 1 m τ f = Ioi 0 ∧
        ∃! β : ℝ, β ∈ feasibleBetaDomain 1 m τ f ∧
          phiFun 1 m τ f β = (g 0 * g 1) / (g 2 * g 3) := by
  let m : Fin 4 → ℝ := ![1, 1, 2, 2]
  let τ : Fin 4 → ℝ := ![1, 1, 1, 1]
  let g : Fin 4 → ℝ := ![1, 1, 1, 1]
  let a : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hc : (0 : ℝ) < 1 := by norm_num
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hτ : ∀ i, 0 < τ i := fun i ↦ by fin_cases i <;> norm_num [τ]
  have hg : ∀ i, 0 < g i := fun i ↦ by fin_cases i <;> norm_num [g]
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hΔ : massDefect m = -2 := by rw [massDefect_def]; norm_num [m]
  have hΔ_neg : massDefect m < 0 := by rw [hΔ]; norm_num
  have hprod0 : Tendsto (mTildeProdRatio 1 m) atTop (𝓝 0) :=
    tendsto_mTildeProdRatio_atTop_of_neg hc hm hΔ_neg
  have hnot_top : ¬ Tendsto (mTildeProdRatio 1 m) atTop atTop :=
    not_tendsto_atTop_of_tendsto_nhds hprod0
  have hxi_lim : Tendsto (xiFun 1 m) atTop (𝓝 (-2)) := by
    simpa [hΔ] using tendsto_xiFun_atTop hc hm
  have hR1 : Tendsto (fun β ↦ mRatio 1 1 β - 1) atTop (𝓝 0) := by
    simpa using (tendsto_mRatio_atTop hc (by norm_num : (0 : ℝ) < 1)).sub_const 1
  have hR2 : Tendsto (fun β ↦ mRatio 1 2 β - 2) atTop (𝓝 0) := by
    simpa using (tendsto_mRatio_atTop hc (by norm_num : (0 : ℝ) < 2)).sub_const 2
  have hcomb : Tendsto (fun β ↦ (mRatio 1 1 β - 1) + 2 * (mRatio 1 2 β - 2)) atTop (𝓝 0) := by
    simpa using hR1.add (hR2.const_mul 2)
  obtain ⟨β₀, ⟨⟨hxi_neg, hcomb_lt⟩, hβ₀⟩⟩ :=
    (((hxi_lim.eventually (Iio_mem_nhds (by norm_num : (-2 : ℝ) < 0))).and
      (hcomb.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).and
      (eventually_gt_atTop (0 : ℝ))).exists
  let f := restJuttnerFamily 1 m β₀ a
  have hf_pos : ∀ i p, 0 < f i p := restJuttnerFamily_pos ha
  have hf_nn : ∀ i p, 0 ≤ f i p := fun i p ↦ (hf_pos i p).le
  have hf_cont : ∀ i, Continuous (f i) := continuous_restJuttnerFamily 1 m β₀ a
  have hf_int : ∀ i, Integrable (f i) := integrable_restJuttnerFamily hc hm hβ₀
  have hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0 := not_ae_eq_zero_restJuttnerFamily hc hm hβ₀ ha
  have hbs : betaSharp 1 m τ f = β₀ := betaSharp_restJuttnerFamily hc hm hτ hβ₀ ha
  have hxi_bs : xiFun 1 m (betaSharp 1 m τ f) < 0 := hbs ▸ hxi_neg
  have hcInf_neg : cInfinity 1 m τ f < 0 := by
    rw [cInfinity_def]
    have hnum_pos : 0 < zInvariant 1 m τ f -
        1 * ∑ i : Fin 4, m i * nu 1 m τ i * (∫ p : Mom3, f i p / energy 1 (m i) p) :=
      sub_pos.mpr (sum_mul_nu_reducedDensity_lt_zInvariant hc hm hτ hf_nn hf_int hf_ne)
    exact div_neg_of_pos_of_neg hnum_pos (by rw [hΔ]; norm_num)
  have hcInf_gt_lo :
      max (-(nu 1 m τ 0 * (∫ p : Mom3, f 0 p / energy 1 (m 0) p)))
          (-(nu 1 m τ 1 * (∫ p : Mom3, f 1 p / energy 1 (m 1) p))) <
        cInfinity 1 m τ f := by
    have hmT1_pos : 0 < mTildeIntegral 1 1 β₀ := mTildeIntegral_pos hc (by norm_num) hβ₀
    have hmT2_pos : 0 < mTildeIntegral 1 2 β₀ := mTildeIntegral_pos hc (by norm_num) hβ₀
    have hmT_le : mTildeIntegral 1 2 β₀ ≤ mTildeIntegral 1 1 β₀ :=
      mTildeIntegral_anti_mass hc (by norm_num) (by norm_num) hβ₀
    have hM1 : mIntegral 1 1 β₀ = mRatio 1 1 β₀ * mTildeIntegral 1 1 β₀ := by
      rw [mRatio_apply, div_mul_cancel₀ _ hmT1_pos.ne']
    have hM2 : mIntegral 1 2 β₀ = mRatio 1 2 β₀ * mTildeIntegral 1 2 β₀ := by
      rw [mRatio_apply, div_mul_cancel₀ _ hmT2_pos.ne']
    have hm0 : m 0 = 1 := rfl; have hm1 : m 1 = 1 := rfl
    have hm2 : m 2 = 2 := rfl; have hm3 : m 3 = 2 := rfl
    have hτ0 : τ 0 = 1 := rfl; have hτ1 : τ 1 = 1 := rfl
    have hτ2 : τ 2 = 1 := rfl; have hτ3 : τ 3 = 1 := rfl
    have ha0 : a 0 = 1 := rfl; have ha1 : a 1 = 1 := rfl
    have ha2 : a 2 = 1 := rfl; have ha3 : a 3 = 1 := rfl
    have hlo_eq : max (-(nu 1 m τ 0 * (∫ p : Mom3, f 0 p / energy 1 (m 0) p)))
        (-(nu 1 m τ 1 * (∫ p : Mom3, f 1 p / energy 1 (m 1) p))) = -mTildeIntegral 1 1 β₀ := by
      dsimp only [f]
      rw [integral_restJuttnerFamily_div_energy, integral_restJuttnerFamily_div_energy,
        nu_def, nu_def, hm0, hm1, hτ0, hτ1, ha0, ha1]
      norm_num
    have hcInf_eq : cInfinity 1 m τ f =
        -((mRatio 1 1 β₀ - 1) * mTildeIntegral 1 1 β₀ +
          2 * (mRatio 1 2 β₀ - 2) * mTildeIntegral 1 2 β₀) := by
      dsimp only [f]
      rw [cInfinity_def, zInvariant_restJuttnerFamily hc hm hτ hβ₀ ha, hΔ,
        Fin.sum_univ_four, Fin.sum_univ_four]
      simp_rw [integral_restJuttnerFamily_div_energy, nu_def]
      rw [hm0, hm1, hm2, hm3, hτ0, hτ1, hτ2, hτ3, ha0, ha1, ha2, ha3, hM1, hM2]
      ring
    have hR2_pos : 0 < mRatio 1 2 β₀ - 2 := by
      linarith [mul_lt_mRatio hc (by norm_num : (0 : ℝ) < 2) hβ₀]
    have hterm_le : 2 * (mRatio 1 2 β₀ - 2) * mTildeIntegral 1 2 β₀ ≤
        2 * (mRatio 1 2 β₀ - 2) * mTildeIntegral 1 1 β₀ :=
      mul_le_mul_of_nonneg_left hmT_le (by positivity)
    have hsum_lt : (mRatio 1 1 β₀ - 1) * mTildeIntegral 1 1 β₀ +
        2 * (mRatio 1 2 β₀ - 2) * mTildeIntegral 1 2 β₀ < mTildeIntegral 1 1 β₀ := by
      calc (mRatio 1 1 β₀ - 1) * mTildeIntegral 1 1 β₀ +
            2 * (mRatio 1 2 β₀ - 2) * mTildeIntegral 1 2 β₀
          ≤ ((mRatio 1 1 β₀ - 1) + 2 * (mRatio 1 2 β₀ - 2)) * mTildeIntegral 1 1 β₀ := by
            linarith
        _ < 1 * mTildeIntegral 1 1 β₀ := mul_lt_mul_of_pos_right hcomb_lt hmT1_pos
        _ = mTildeIntegral 1 1 β₀ := one_mul _
    rw [hlo_eq, hcInf_eq]
    linarith
  have hcInf_lt_hi :
      cInfinity 1 m τ f <
        min (nu 1 m τ 2 * (∫ p : Mom3, f 2 p / energy 1 (m 2) p))
          (nu 1 m τ 3 * (∫ p : Mom3, f 3 p / energy 1 (m 3) p)) :=
    hcInf_neg.trans (lt_min
      (mul_pos (nu_pos hc hm hτ 2) (integral_f_div_energy_pos hc (hm 2) (hf_nn 2)
        (hf_int 2) (hf_ne 2)))
      (mul_pos (nu_pos hc hm hτ 3) (integral_f_div_energy_pos hc (hm 3) (hf_nn 3)
        (hf_int 3) (hf_ne 3))))
  have hunbdd : ¬ BddAbove (feasibleBetaDomain 1 m τ f) := by
    rintro ⟨B, hB⟩
    have hdiv_lim := tendsto_zSubSigma_div_xiFun_atTop (τ := τ) (f := f) hc hm hΔ_neg.ne
    have hev_in : ∀ᶠ β in atTop, β ∈ feasibleBetaDomain 1 m τ f := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hxi_lim.eventually (Iio_mem_nhds (by norm_num : (-2 : ℝ) < 0)),
        hdiv_lim.eventually (Ioo_mem_nhds hcInf_gt_lo hcInf_lt_hi)] with β hβ hxi hdiv
      exact (mem_feasibleBetaDomain 1 m τ f β).mpr ⟨hβ, hxi.ne, hdiv.1, hdiv.2⟩
    obtain ⟨β, hβ_mem, hβ_gt⟩ := (hev_in.and (eventually_gt_atTop B)).exists
    linarith [hB hβ_mem]
  have hIoi : feasibleBetaDomain 1 m τ f = Ioi (sInf (feasibleBetaDomain 1 m τ f)) := by
    rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nn hf_int hf_ne hxi_bs.ne with
      ⟨hbdd, _⟩ | ⟨_, heq, _⟩
    · exact absurd hbdd hunbdd
    · exact heq
  exact ⟨hm, hτ, hg, hΔ, hprod0, hnot_top, f, hf_pos, hf_cont, hf_int, hf_ne,
    hxi_bs, hunbdd, hIoi, hcInf_neg,
    range_phiFun_eq_Ioi hc hm hτ hf_nn hf_int hf_ne hxi_bs.ne,
    proposition_JF2 hc hm hτ hg hf_nn hf_int hf_ne hxi_bs.ne⟩

end Papers.arxiv_2509_02037

end
