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

public import Papers.arxiv_2505_07497.GeneralizedConjugates

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Non-Standard Lower Conjugate Cases, Threshold Optimality, and Self-Conjugate

Formalization of the remaining weight-sequence and lower-conjugate non-standard extensions of
Gerhard Schindl, *Generalized upper and lower Legendre conjugates for weight functions*
(`arXiv:2505.07497v2`): Section 3.2 (Eq. `(Gevreyadd)` equivalence for associated Gevrey
functions), Section 5.2 `(c)` and threshold optimality in Proposition `sequencenotslowly` `(II)`,
the degenerate self-conjugate `ω_M ⋆̂ ω_M`, and Appendix A.1 (`nonstandardlowersection`).
(Appendix A.2 and A.3 appear in `NonstandardExtensions`.)

## Main declarations

* `erealDiff_le_zero_of_le`, `continuousAt_assocFun_of_lt_seqIota`,
  `tendsto_erealDiff_assocFun_nhdsLT`: shared continuity and `erealDiff` bounds for associated
  functions below `seqIota`.
* `inv_seqConstLimsup_eq_seqIota_div`, `sequencenotslowly_II_threshold`, `propBomanLemma4inv_c`,
  `upperConjEReal_assocFun_self`: exact threshold `t_0 = (C_{N ≼ M})⁻¹ = (M / N)_ι`, boundary
  limits, and `ω_M ⋆̂ ω_M`.
* `gevreySeq_lowerConj_add_indices`: `α + β = γ(ω_{G^α} ⋆̌ ω_{G^β}) = γ̄(ω_{G^α} ⋆̌ ω_{G^β})`.
* `seqIota_logConvexMinorant_eq`, `sequencelowerlemma1`, `sequencelowercommlemma`,
  `seqIota_eq_zero_iff_forall_pos_eq_zero`, `propBomanLemma4_nonstandard`,
  `propBomanLemma4_nonstandard_seqIota_zero`: unrestricted non-standard lower conjugate
  identities on `[0, M_ι * N_ι)`, boundary values at `M_ι * N_ι`, and `M_ι = 0 ∨ N_ι = 0`.

## Source correspondence

* `GeneralizedLegendreenvelope.tex`: Section 3.2 (Eq. `(Gevreyadd)`
  equivalence for `ω_{G^α} ⋆̌ ω_{G^β}`), Section 5.2 (`sequencenotslowly` `(II)` threshold notes,
  `propBomanLemma4inv` `(c)` and self-conjugate notes), and Appendix A.1
  (`nonstandardlowersection`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2505_07497

section SharedHelpers

/-- Extended-real difference `erealDiff a b` is non-positive whenever `a ≤ b`. -/
lemma erealDiff_le_zero_of_le {a b : ℝ≥0∞} (hab : a ≤ b) : erealDiff a b ≤ 0 := by
  rw [erealDiff_def]
  rcases eq_or_ne b ⊤ with rfl | hb
  · by_cases ha : a = ⊤ <;> simp [ha]
  · have ha : a ≠ ⊤ := (lt_of_le_of_lt hab (lt_top_iff_ne_top.2 hb)).ne
    simp only [ha, hb, and_self, ↓reduceIte, EReal.coe_nonpos]
    exact sub_nonpos.2 (ENNReal.toReal_mono hb hab)

private lemma erealDiff_le_coe_of_le_add_of_lt_top {a b : ℝ≥0∞} {D : ℝ} (hD : 0 ≤ D)
    (hb : b < ⊤) (hle : a ≤ b + ENNReal.ofReal D) : erealDiff a b ≤ (D : EReal) := by
  have hfin_b : b ≠ ⊤ := hb.ne
  have hfin_a : a ≠ ⊤ := (hle.trans_lt (ENNReal.add_lt_top.2 ⟨hb, ENNReal.ofReal_lt_top⟩)).ne
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin_b, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add hfin_b ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hD] at hR
  rw [erealDiff_def, ite_eq_right (fun hc ↦ hfin_a hc.1), ite_eq_right hfin_a,
    ite_eq_right hfin_b, EReal.coe_le_coe_iff]
  linarith

/-- Continuity of `assocFun M` at any `s < seqIota M` when `M` is positive and log-convex. -/
lemma continuousAt_assocFun_of_lt_seqIota {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hMlog : IsLogConvexSeq M) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < seqIota M) :
    ContinuousAt (assocFun M) s := by
  have hsub : (fun x : ℝ≥0 ↦ (assocWeightFun M x : ℝ≥0∞)) =ᶠ[𝓝 s] assocFun M := by
    filter_upwards [(isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds hs] with x hx
    exact (assocFun_eq_coe_assocWeightFun (assocFun_lt_top_of_lt_seqIota hM hx)).symm
  have hc := (continuousOn_assocWeightFun_below_seqIota hM hMlog s hs).continuousAt
    ((isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds hs)
  have hlim := (ENNReal.continuous_coe.continuousAt.tendsto.comp hc.tendsto).congr' hsub
  rwa [← assocFun_eq_coe_assocWeightFun (assocFun_lt_top_of_lt_seqIota hM hs)] at hlim

/-- Left-hand limit of `u ↦ erealDiff (assocFun M u) (assocFun N (u / t))` at `s₀ = N_ι * t`
when `s₀ < M_ι` and `assocFun N N_ι < ⊤`. -/
lemma tendsto_erealDiff_assocFun_nhdsLT {M N : ℕ → ℝ} (hM : IsPosSeq M)
    (hMlog : IsLogConvexSeq M) (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hNlt : seqIota N < ⊤) {t : ℝ≥0} (ht : 0 < t)
    (hsM : ((seqIota N).toNNReal * t : ℝ≥0∞) < seqIota M)
    (hNfin : assocFun N (seqIota N).toNNReal ≠ ⊤) :
    let s₀ : ℝ≥0 := (seqIota N).toNNReal * t
    Tendsto (fun u : ℝ≥0 ↦ erealDiff (assocFun M u) (assocFun N (u / t)))
      (𝓝[<] s₀) (𝓝 (erealDiff (assocFun M s₀) (assocFun N (s₀ / t)))) := by
  intro s₀
  have hn_pos : 0 < (seqIota N).toNNReal :=
    ENNReal.toNNReal_pos (zero_lt_seqIota hN hNlog).ne' hNlt.ne
  have hs₀_M : (s₀ : ℝ≥0∞) < seqIota M := by simpa [s₀, ENNReal.coe_mul] using hsM
  have hfinM : assocFun M s₀ ≠ ⊤ := (assocFun_lt_top_of_lt_seqIota hM hs₀_M).ne
  have hst_eq : s₀ / t = (seqIota N).toNNReal := mul_div_cancel_right₀ _ ht.ne'
  have hMcont := continuousAt_assocFun_of_lt_seqIota hM hMlog hs₀_M
  have hNlim : Tendsto (assocFun N) (𝓝[<] (s₀ / t)) (𝓝 (assocFun N (s₀ / t))) :=
    hst_eq ▸ tendsto_assocFun_nhdsLT_seqIota hN hNlog hNlt
  have hdiv : Tendsto (fun u : ℝ≥0 ↦ u / t) (𝓝[<] s₀) (𝓝[<] (s₀ / t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_id.div_const t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u hu ↦ div_lt_div_of_pos_right hu ht⟩
  have hMreal : Tendsto (fun u : ℝ≥0 ↦ (assocFun M u).toReal) (𝓝[<] s₀)
      (𝓝 (assocFun M s₀).toReal) :=
    (ENNReal.continuousAt_toReal hfinM).tendsto.comp (hMcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hNreal : Tendsto (fun u : ℝ≥0 ↦ (assocFun N (u / t)).toReal) (𝓝[<] s₀)
      (𝓝 (assocFun N (s₀ / t)).toReal) :=
    (ENNReal.continuousAt_toReal (hst_eq ▸ hNfin)).tendsto.comp (hNlim.comp hdiv)
  have heq_f : (fun u : ℝ≥0 ↦ erealDiff (assocFun M u) (assocFun N (u / t))) =ᶠ[𝓝[<] s₀]
      fun u : ℝ≥0 ↦ ((assocFun M u).toReal - (assocFun N (u / t)).toReal : EReal) := by
    have hopen : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < seqIota M} :=
      isOpen_Iio.preimage ENNReal.continuous_coe
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hs₀_M), self_mem_nhdsWithin] with u huM hus
    have huN : ((u / t : ℝ≥0) : ℝ≥0∞) < seqIota N := by
      rw [← ENNReal.coe_toNNReal hNlt.ne, ← hst_eq, ENNReal.coe_lt_coe]
      exact div_lt_div_of_pos_right hus ht
    have hfinMu := (assocFun_lt_top_of_lt_seqIota hM huM).ne
    have hfinNu := (assocFun_lt_top_of_lt_seqIota hN huN).ne
    rw [erealDiff_def, ite_eq_right (fun hc ↦ hfinMu hc.1), ite_eq_right hfinMu,
      ite_eq_right hfinNu, EReal.coe_sub]
  have heq_s : erealDiff (assocFun M s₀) (assocFun N (s₀ / t)) =
      ((assocFun M s₀).toReal - (assocFun N (s₀ / t)).toReal : EReal) := by
    rw [erealDiff_def, ite_eq_right (fun hc ↦ hfinM hc.1), ite_eq_right hfinM,
      ite_eq_right (hst_eq ▸ hNfin), EReal.coe_sub]
  rw [heq_s]
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp (hMreal.sub hNreal)).congr' heq_f.symm

end SharedHelpers

/-! ### Section 5.2 `(c)`, Threshold Optimality, and Self-Conjugate -/

section Section52Extensions

/-- Unconditional identity `(seqConstLimsup N M)⁻¹ = seqIota (M / N)` for positive sequences. -/
lemma inv_seqConstLimsup_eq_seqIota_div {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    (seqConstLimsup N M)⁻¹ = seqIota (M / N) := by
  rw [seqConstLimsup_def, ENNReal.inv_limsup, seqIota_def]
  congr 1; funext p
  have hpos : 0 < ((N p / N 0) / (M p / M 0)) ^ ((p : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (div_pos (div_pos (hN p) (hN 0)) (div_pos (hM p) (hM 0))) _
  rw [← ENNReal.ofReal_inv_of_pos hpos,
    ← Real.inv_rpow (div_pos (div_pos (hN p) (hN 0)) (div_pos (hM p) (hM 0))).le, inv_div]
  simp only [Pi.div_apply, div_div_div_comm]

/-- Threshold characterization and well-definedness up to `(seqConstLimsup N M)⁻¹` in Proposition
`sequencenotslowly` `(II)` (without assuming `M` is log-convex or `N_ι = ∞`). -/
theorem sequencenotslowly_II_threshold {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hNlog : IsLogConvexSeq N) (hpre : SeqPreceq N M) :
    0 < (seqConstLimsup N M)⁻¹ ∧
      (seqConstLimsup N M)⁻¹ = seqIota (M / N) ∧
      (¬ SeqTriangle N M → (seqConstLimsup N M)⁻¹ < ⊤) ∧
      sSup {t₀ : ℝ≥0∞ | 0 < t₀ ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < t₀ → ∃ D ≥ (1 : ℝ), ∀ u : ℝ≥0,
        (u : ℝ≥0∞) < seqIota N → assocFun M (t * u) ≤ assocFun N u + ENNReal.ofReal D} =
        (seqConstLimsup N M)⁻¹ ∧
      seqIota N * (seqConstLimsup N M)⁻¹ ≤ seqIota M ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < (seqConstLimsup N M)⁻¹ →
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t < ⊤ := by
  have hlim_lt : seqConstLimsup N M < ⊤ := (seqPreceq_iff_seqConstLimsup_lt_top hN hM).1 hpre
  have hinv_pos : 0 < (seqConstLimsup N M)⁻¹ := ENNReal.inv_pos.2 hlim_lt.ne
  have hinv_eq : (seqConstLimsup N M)⁻¹ = seqIota (M / N) := inv_seqConstLimsup_eq_seqIota_div hM hN
  have hlt_top_of_not_tri : ¬ SeqTriangle N M → (seqConstLimsup N M)⁻¹ < ⊤ := fun hntri ↦ by
    have hpos : 0 < seqConstLimsup N M := by
      by_contra h0
      exact hntri ((seqConstLimsup_eq_zero_iff_seqTriangle hN hM).1
        (le_antisymm (not_lt.1 h0) bot_le))
    exact ENNReal.inv_lt_top.2 hpos
  have hsSup_eq : sSup {t₀ : ℝ≥0∞ | 0 < t₀ ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < t₀ → ∃ D ≥ (1 : ℝ),
      ∀ u : ℝ≥0, (u : ℝ≥0∞) < seqIota N → assocFun M (t * u) ≤ assocFun N u + ENNReal.ofReal D} =
      (seqConstLimsup N M)⁻¹ :=
    le_antisymm
      (sSup_le fun _ ht₀ ↦ le_inv_seqConstLimsup_of_assocFun_bound hM hN hNlog ht₀.1 ht₀.2)
      (le_sSup ⟨hinv_pos, fun t ht ↦ seqPreceq_assocFun_bound_explicit hM hN hNlog hpre t ht⟩)
  have hiota_le : seqIota N * (seqConstLimsup N M)⁻¹ ≤ seqIota M := by
    rcases eq_or_ne (seqConstLimsup N M) 0 with h0 | hne
    · have htri := (seqConstLimsup_eq_zero_iff_seqTriangle hN hM).1 h0
      rw [h0, ENNReal.inv_zero, htri.seqIota_eq_top hN hM (zero_lt_seqIota hN hNlog)]
      exact le_top
    · have hle := seqIota_le_seqConstLimsup_mul_seqIota hN hM (pos_iff_ne_zero.2 hne) hlim_lt
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hlim_lt.ne)] at hle
      simpa [div_eq_mul_inv] using hle
  refine ⟨hinv_pos, hinv_eq, hlt_top_of_not_tri, hsSup_eq, hiota_le, fun t ht ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [upperConjEReal_zero, assocFun_zero]
  · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
    obtain ⟨D, hD1, hD⟩ := seqPreceq_assocFun_bound_explicit hM hN hNlog hpre t ht
    rw [upperConjEReal_pos _ _ htpos]
    refine lt_of_le_of_lt (iSup_le fun s ↦ ?_) (EReal.coe_lt_top D)
    set u : ℝ≥0 := s / t
    have hsu : s = t * u := (mul_div_cancel₀ s ht0).symm
    rcases lt_trichotomy (u : ℝ≥0∞) (seqIota N) with hu_lt | hu_eq | hu_gt
    · rw [hsu]
      exact erealDiff_le_coe_of_le_add_of_lt_top (zero_le_one.trans hD1)
        (assocFun_lt_top_of_lt_seqIota hN hu_lt) (hD u hu_lt)
    · have hNlt : seqIota N < ⊤ := hu_eq ▸ ENNReal.coe_lt_top
      rcases eq_or_ne (assocFun N u) ⊤ with hNtop | hNne
      · exact (erealDiff_le_zero_of_le (by rw [hNtop]; exact le_top)).trans
          (EReal.coe_nonneg.2 (zero_le_one.trans hD1))
      · have hu_pos : 0 < u := ENNReal.coe_pos.1 (hu_eq.symm ▸ zero_lt_seqIota hN hNlog)
        have hN_toNN : (seqIota N).toNNReal = u := by rw [← hu_eq, ENNReal.toNNReal_coe]
        have hNlim := hN_toNN ▸ tendsto_assocFun_nhdsLT_seqIota hN hNlog hNlt
        have hmul_tend : Tendsto (fun x : ℝ≥0 ↦ t * x) (𝓝[<] u) (𝓝[<] (t * u)) :=
          tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds.mul tendsto_id).mono_left
            nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx ↦
              mul_lt_mul_of_pos_left hx htpos⟩
        have hMlim : Tendsto (fun x : ℝ≥0 ↦ assocFun M (t * x)) (𝓝[<] u)
            (𝓝 (assocFun M (t * u))) :=
          (tendsto_assocFun_nhdsLT hM (mul_pos htpos hu_pos)).comp hmul_tend
        have hnb : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
        have hev : ∀ᶠ x in 𝓝[<] u, assocFun M (t * x) ≤ assocFun N x + ENNReal.ofReal D :=
          eventually_nhdsWithin_of_forall fun x hx ↦
            hD x (by rw [← hu_eq, ENNReal.coe_lt_coe]; exact hx)
        have hle_bd : assocFun M (t * u) ≤ assocFun N u + ENNReal.ofReal D :=
          le_of_tendsto_of_tendsto hMlim (hNlim.add tendsto_const_nhds) hev
        rw [hsu]
        exact erealDiff_le_coe_of_le_add_of_lt_top (zero_le_one.trans hD1)
          (lt_top_iff_ne_top.2 hNne) hle_bd
    · have hNlt : seqIota N < ⊤ := hu_gt.trans ENNReal.coe_lt_top
      exact (erealDiff_le_zero_of_le
        (by rw [assofunctsectlemma_ii hN hNlt u hu_gt]; exact le_top)).trans
        (EReal.coe_nonneg.2 (zero_le_one.trans hD1))

/-- Theorem `propBomanLemma4inv` `(c)` and its notes: exact threshold
`(\underline{C}_{\mathbf{N}\preceq\mathbf{M}})^{-1} = (\mathbf{M}/\mathbf{N})_\iota`,
inequality and finiteness on `[0, (\mathbf{M}/\mathbf{N})_\iota)`, blowup on
`((\mathbf{M}/\mathbf{N})_\iota, \infty)`, and when `\mathbf{M}/\mathbf{N}` is log-convex,
matching `𝓝[<] (\mathbf{M}/\mathbf{N})_\iota` limits and pointwise equality at the boundary. -/
theorem propBomanLemma4inv_c {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMtop : seqIota M = ⊤)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) (hNtop : seqIota N = ⊤)
    (hpre : SeqPreceq N M) :
    ((seqConstLimsup N M)⁻¹ = seqIota (M / N) ∧ 0 < seqIota (M / N)) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (seqConstLimsup N M)⁻¹ →
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t < ⊤ ∧
          upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t ≤
            (assocFun (M / N) t : EReal)) ∧
      (∀ t : ℝ≥0, (seqConstLimsup N M)⁻¹ < (t : ℝ≥0∞) →
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = ⊤ ∧
          assocFun (M / N) t = ⊤) ∧
      (IsLogConvexSeq (M / N) →
        (∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota (M / N) →
          upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
            (assocFun (M / N) t : EReal)) ∧
        (∀ t : ℝ≥0, seqIota (M / N) < (t : ℝ≥0∞) →
          upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = ⊤ ∧
            assocFun (M / N) t = ⊤) ∧
        (seqIota (M / N) < ⊤ →
          let c := (seqIota (M / N)).toNNReal
          Tendsto (fun t : ℝ≥0 ↦ upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t)
            (𝓝[<] c) (𝓝 (assocFun (M / N) c : EReal)) ∧
          Tendsto (fun t : ℝ≥0 ↦ (assocFun (M / N) t : EReal))
            (𝓝[<] c) (𝓝 (assocFun (M / N) c : EReal)) ∧
          upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) c =
            (assocFun (M / N) c : EReal))) := by
  have hth := sequencenotslowly_II_threshold hM hN hNlog hpre
  have hinv_eq : (seqConstLimsup N M)⁻¹ = seqIota (M / N) := hth.2.1
  have hι_pos : 0 < seqIota (M / N) := hinv_eq ▸ hth.1
  have hle_below : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (seqConstLimsup N M)⁻¹ →
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t < ⊤ ∧
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t ≤
          (assocFun (M / N) t : EReal) := by
    intro t ht
    refine ⟨hth.2.2.2.2.2 t ht, ?_⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [upperConjEReal_zero, assocFun_zero]
    · exact upperConjEReal_assocFun_le hM hMlog hN hNlog (pos_iff_ne_zero.2 ht0)
        (Or.inr ⟨hMtop, hNtop⟩)
  have htop_above : ∀ t : ℝ≥0, (seqConstLimsup N M)⁻¹ < (t : ℝ≥0∞) →
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = ⊤ ∧
        assocFun (M / N) t = ⊤ := by
    intro t ht
    have hdiv_lt : seqIota (M / N) < ⊤ := (hinv_eq ▸ ht).trans ENNReal.coe_lt_top
    exact ⟨upperConjEReal_assocFun_eq_top_of_inv_seqConstLimsup_lt hM hN hNlog ht,
      assofunctsectlemma_ii (hM.div hN) hdiv_lt t (hinv_eq ▸ ht)⟩
  refine ⟨⟨hinv_eq, hι_pos⟩, hle_below, htop_above, fun hdiv_log ↦ ?_⟩
  have heq_below : ∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota (M / N) →
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
        (assocFun (M / N) t : EReal) := by
    intro t ht
    exact upperConjEReal_assocFun_eq_of_isLogConvexSeq hM hMlog hN hNlog hdiv_log ht
      (Or.inr (Or.inr ⟨hMtop, hNtop⟩))
  refine ⟨heq_below, fun t ht ↦ htop_above t (hinv_eq.symm ▸ ht), fun hlt ↦ ?_⟩
  dsimp only
  set c : ℝ≥0 := (seqIota (M / N)).toNNReal
  have hc_pos : 0 < c := ENNReal.toNNReal_pos hι_pos.ne' hlt.ne
  have hlim_rhs : Tendsto (fun t : ℝ≥0 ↦ (assocFun (M / N) t : EReal))
      (𝓝[<] c) (𝓝 (assocFun (M / N) c : EReal)) :=
    (continuous_coe_ennreal_ereal.continuousAt.tendsto).comp
      (tendsto_assocFun_nhdsLT_seqIota (hM.div hN) hdiv_log hlt)
  have hev_eq : (fun t : ℝ≥0 ↦ upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t) =ᶠ[
      𝓝[<] c] fun t : ℝ≥0 ↦ (assocFun (M / N) t : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_lt : (t : ℝ≥0∞) < seqIota (M / N) := by
      rw [← ENNReal.coe_toNNReal hlt.ne, ENNReal.coe_lt_coe]; exact ht
    exact heq_below t ht_lt
  have hlim_lhs : Tendsto (fun t : ℝ≥0 ↦
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t)
      (𝓝[<] c) (𝓝 (assocFun (M / N) c : EReal)) := hlim_rhs.congr' hev_eq.symm
  have hnb : (𝓝[<] c).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hc_pos⟩
  have hge_c : (assocFun (M / N) c : EReal) ≤
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) c := by
    refine le_of_tendsto hlim_rhs (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht_lt : (t : ℝ≥0∞) < seqIota (M / N) := by
      rw [← ENNReal.coe_toNNReal hlt.ne, ENNReal.coe_lt_coe]; exact ht
    exact (heq_below t ht_lt).symm.trans_le
      (monotone_upperConjEReal (assocFun_monotone hN) ht.le)
  have hle_c : upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) c ≤
      (assocFun (M / N) c : EReal) :=
    upperConjEReal_assocFun_le hM hMlog hN hNlog hc_pos (Or.inr ⟨hMtop, hNtop⟩)
  exact ⟨hlim_lhs, hlim_rhs, le_antisymm hle_c hge_c⟩

/-- Self-conjugate identity `ω_M ⋆̂ ω_M = ω_{M/M} = (0 on [0, 1], +∞ on (1, ∞))` for any
positive log-convex sequence `M` (without requiring `M_ι = ∞`). -/
theorem upperConjEReal_assocFun_self {M : ℕ → ℝ} (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M) :
    (∀ t : ℝ≥0, t ≤ 1 → upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun M s) t = 0) ∧
      (∀ t : ℝ≥0, 1 < t → upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun M s) t = ⊤) ∧
      ∀ t : ℝ≥0, upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun M s) t =
        (assocFun (M / M) t : EReal) := by
  have hlim_self : seqConstLimsup M M = 1 := by
    rw [seqConstLimsup_def]
    have hconst : (fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (M p / M 0)) ^ ((p : ℝ)⁻¹))) =ᶠ[
        atTop] fun _ ↦ 1 :=
      (eventually_ge_atTop (1 : ℕ)).mono fun p _ ↦ by
        simp [div_self (div_pos (hM p) (hM 0)).ne']
    exact (tendsto_const_nhds.congr' hconst.symm).limsup_eq
  have hle1 : ∀ t : ℝ≥0, t ≤ 1 →
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun M s) t = 0 := fun t ht ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [upperConjEReal_zero, assocFun_zero]
    · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
      refine le_antisymm ?_ ?_
      · rw [upperConjEReal_pos _ _ htpos]
        refine iSup_le fun s ↦ erealDiff_le_zero_of_le (assocFun_monotone hM ?_)
        exact le_div_iff₀ htpos |>.2 (mul_le_of_le_one_right s.coe_nonneg ht)
      · simpa [assocFun_zero] using
          le_upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun M s) htpos 0
  have hgt1 : ∀ t : ℝ≥0, 1 < t →
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun M s) t = ⊤ := fun t ht ↦
    upperConjEReal_assocFun_eq_top_of_inv_seqConstLimsup_lt hM hM hMlog
      (by rw [hlim_self, inv_one, ENNReal.one_lt_coe_iff]; exact ht)
  refine ⟨hle1, hgt1, fun t ↦ ?_⟩
  rcases le_or_gt t 1 with ht | ht
  · rw [hle1 t ht, (assocFun_div_self_eq_piecewise hM).1 t ht, EReal.coe_ennreal_zero]
  · rw [hgt1 t ht, (assocFun_div_self_eq_piecewise hM).2 t ht, EReal.coe_ennreal_top]

end Section52Extensions

/-! ### Section 3.2 Gevrey Associated-Function Index Identity -/

section Section32Gevrey

/-- Section 3.2 (Eq. `(Gevreyadd)` equivalence): for all `α, β > 0`,
`α + β = γ(ω_{G^α} ⋆̌ ω_{G^β}) = γ̄(ω_{G^α} ⋆̌ ω_{G^β})`. -/
theorem gevreySeq_lowerConj_add_indices {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ENNReal.ofReal (α + β) =
        gammaIndex (lowerConj (assocWeightFun (gevreySeq α)) (assocWeightFun (gevreySeq β))) ∧
      gammaIndex
          (lowerConj (assocWeightFun (gevreySeq α)) (assocWeightFun (gevreySeq β))) =
        gammaBarIndex
          (lowerConj (assocWeightFun (gevreySeq α)) (assocWeightFun (gevreySeq β))) := by
  have hlcα := inLC_gevreySeq hα
  have hlcβ := inLC_gevreySeq hβ
  have hwα := isWeightFun_assocWeightFun hlcα.isPosSeq hlcα.tendsto_root
  have hwβ := isWeightFun_assocWeightFun hlcβ.isPosSeq hlcβ.tendsto_root
  have heqα := weightEquiv_assocWeightFun_gevreySeq hα
  have heqβ := weightEquiv_assocWeightFun_gevreySeq hβ
  have hg1 := gammaIndex_lowerConj_congr hwα (isWeightFun_idRpow hα) hwβ (isWeightFun_idRpow hβ)
    heqα heqβ
  have hg2 := gammaBarIndex_lowerConj_congr hwα (isWeightFun_idRpow hα) hwβ (isWeightFun_idRpow hβ)
    heqα heqβ
  obtain ⟨h1, h2⟩ := gevrey_add_indices hα hβ
  exact ⟨h1.trans hg1.symm, hg1.trans (h2.trans hg2.symm)⟩

end Section32Gevrey

/-! ### Appendix A.1: Non-Standard Lower Conjugate (`nonstandardlowersection`) -/

section NonstandardLower

/-- For any positive sequence `M` with `M_ι > 0`, `seqIota (logConvexMinorant M) = seqIota M`. -/
lemma seqIota_logConvexMinorant_eq {M : ℕ → ℝ} (hM : IsPosSeq M) (hι : 0 < seqIota M) :
    seqIota (logConvexMinorant M) = seqIota M := by
  have hpos := isPosSeq_logConvexMinorant hM hι
  have hle : seqIota (logConvexMinorant M) ≤ seqIota M := by
    rw [seqIota_def, seqIota_def]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun p ↦ ENNReal.ofReal_le_ofReal ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    have hdiv : logConvexMinorant M p / logConvexMinorant M 0 ≤ M p / M 0 := by
      rw [logConvexMinorant_zero hM]
      exact div_le_div_of_nonneg_right (logConvexMinorant_le_self hM p) (hM 0).le
    exact Real.rpow_le_rpow (div_pos (hpos p) (hpos 0)).le hdiv (inv_nonneg.2 (Nat.cast_nonneg p))
  refine le_antisymm hle ?_
  by_contra hlt; push Not at hlt
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  have hy_ne : y ≠ ⊤ := (lt_of_lt_of_le hy2 le_top).ne
  set t : ℝ≥0 := y.toNNReal
  have ht1 : seqIota (logConvexMinorant M) < (t : ℝ≥0∞) := by
    rwa [ENNReal.coe_toNNReal hy_ne]
  have ht2 : (t : ℝ≥0∞) < seqIota M := by rwa [ENNReal.coe_toNNReal hy_ne]
  have hfin := assocFun_lt_top_of_lt_seqIota hM ht2
  have htop := assofunctsectlemma_ii hpos (ht1.trans ENNReal.coe_lt_top) t ht1
  rw [assocFun_logConvexMinorant hM hι] at htop
  exact hfin.ne htop

/-- Appendix A.1, Lemma `sequencelowerlemma1` and its surrounding notes (unrestricted: no
`IsLogConvexSeq` assumption on `M` or `N`). -/
theorem sequencelowerlemma1 {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hMι : 0 < seqIota M) (hNι : 0 < seqIota N) :
    (⨅ s : seqConjInterval M N 0, assocFun M s.1) = 0 ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota M * seqIota N →
        lowerConjENN (assocFun M) (assocFun N) t =
          ⨅ s : seqConjInterval M N t, (assocFun M s.1 + assocFun N (t / s.1)) ∧
        lowerConjENN (assocFun M) (assocFun N) t =
          ⨅ s : ℝ≥0, (assocFun M s +
            if s = 0 then (if t = 0 then 0 else ⊤) else assocFun N (t / s)) ∧
        lowerConjENN (assocFun M) (assocFun N) t < ⊤) ∧
      (seqIota M < ⊤ → seqIota N < ⊤ → ∀ t : ℝ≥0, seqIota M * seqIota N < (t : ℝ≥0∞) →
        lowerConjENN (assocFun M) (assocFun N) t = ⊤) ∧
      (∀ t u : ℝ≥0, (t : ℝ≥0∞) < seqIota M → (u : ℝ≥0∞) < seqIota N →
        lowerConjENN (assocFun M) (assocFun N) (t * u) ≤ assocFun M t + assocFun N u ∧
          assocFun M t + assocFun N u < ⊤) := by
  let Mlc := logConvexMinorant M
  let Nlc := logConvexMinorant N
  have hMlc_pos := isPosSeq_logConvexMinorant hM hMι
  have hMlc_log := isLogConvexSeq_logConvexMinorant hM hMι
  have hNlc_pos := isPosSeq_logConvexMinorant hN hNι
  have hNlc_log := isLogConvexSeq_logConvexMinorant hN hNι
  have hMlc_ι : seqIota Mlc = seqIota M := seqIota_logConvexMinorant_eq hM hMι
  have hNlc_ι : seqIota Nlc = seqIota N := seqIota_logConvexMinorant_eq hN hNι
  have hMlc_af : assocFun Mlc = assocFun M := assocFun_logConvexMinorant hM hMι
  have hNlc_af : assocFun Nlc = assocFun N := assocFun_logConvexMinorant hN hNι
  have hint_eq : ∀ t : ℝ≥0, seqConjInterval Mlc Nlc t = seqConjInterval M N t := fun t ↦ by
    simp [seqConjInterval_def, hMlc_ι, hNlc_ι]
  have hi0 : (⨅ s : seqConjInterval M N 0, assocFun M s.1) = 0 := by
    have h0 := lowerConjENN_assocFun_eq_of_lt_seqIota_mul hMlc_pos hMlc_log hNlc_pos hNlc_log
      (t := 0) (by rw [hMlc_ι, hNlc_ι, ENNReal.coe_zero]; exact ENNReal.mul_pos hMι.ne' hNι.ne')
    have hlow : lowerConjENN (assocFun Mlc) (assocFun Nlc) 0 =
        ⨅ s : seqConjInterval Mlc Nlc 0, (assocFun Mlc s.1 + assocFun Nlc (0 / s.1)) :=
      h0.1.symm.trans h0.2
    rw [lowerConjENN_zero, assocFun_zero, assocFun_zero, zero_add] at hlow
    have hcongr : (⨅ s : seqConjInterval Mlc Nlc 0, (assocFun Mlc s.1 + assocFun Nlc (0 / s.1))) =
        ⨅ s : seqConjInterval M N 0, assocFun M s.1 := by
      let e : seqConjInterval Mlc Nlc 0 ≃ seqConjInterval M N 0 :=
        ⟨fun s ↦ ⟨s.1, (hint_eq 0) ▸ s.2⟩, fun s ↦ ⟨s.1, (hint_eq 0).symm ▸ s.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← e.iInf_comp]
      exact iInf_congr fun s ↦ by simp [e, zero_div, assocFun_zero, hMlc_af]
    exact hcongr.symm.trans hlow.symm
  have hbelow : ∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota M * seqIota N →
      lowerConjENN (assocFun M) (assocFun N) t =
        ⨅ s : seqConjInterval M N t, (assocFun M s.1 + assocFun N (t / s.1)) ∧
      lowerConjENN (assocFun M) (assocFun N) t =
        ⨅ s : ℝ≥0, (assocFun M s +
          if s = 0 then (if t = 0 then 0 else ⊤) else assocFun N (t / s)) ∧
      lowerConjENN (assocFun M) (assocFun N) t < ⊤ := by
    intro t ht
    have hpair := lowerConjENN_assocFun_eq_of_lt_seqIota_mul hMlc_pos hMlc_log hNlc_pos hNlc_log
      (t := t) (by rwa [hMlc_ι, hNlc_ι])
    have heq1 : lowerConjENN (assocFun M) (assocFun N) t =
        ⨅ s : seqConjInterval M N t, (assocFun M s.1 + assocFun N (t / s.1)) := by
      let e : seqConjInterval Mlc Nlc t ≃ seqConjInterval M N t :=
        ⟨fun s ↦ ⟨s.1, (hint_eq t) ▸ s.2⟩, fun s ↦ ⟨s.1, (hint_eq t).symm ▸ s.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← hMlc_af, ← hNlc_af, ← hpair.1, hpair.2, ← e.iInf_comp]
      exact iInf_congr fun s ↦ rfl
    have heq2 : lowerConjENN (assocFun M) (assocFun N) t =
        ⨅ s : ℝ≥0, (assocFun M s +
          if s = 0 then (if t = 0 then 0 else ⊤) else assocFun N (t / s)) := by
      rw [lowerConjENN_eq_iInf_nonneg _ _ (assocFun_monotone hM) t]
      refine iInf_congr fun s ↦ ?_
      congr 1
      rcases eq_or_ne s 0 with rfl | hs0
      · rcases eq_or_ne t 0 with rfl | ht0
        · simp [assocFun_zero]
        · simp [ht0, ENNReal.div_zero (ENNReal.coe_ne_zero.2 ht0)]
      · rw [← ENNReal.coe_div hs0]
        simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.toNNReal_coe, hs0]
    have hfin : lowerConjENN (assocFun M) (assocFun N) t < ⊤ := by
      obtain ⟨s, hs⟩ := seqConjInterval_nonempty hMι hNι ht
      have hts_lt : ((t / s : ℝ≥0) : ℝ≥0∞) < seqIota N := by
        rcases eq_or_ne t 0 with rfl | ht0
        · simpa using hNι
        · have hs_pos : 0 < s := ENNReal.coe_pos.1 (lt_of_le_of_lt bot_le hs.1)
          rw [ENNReal.coe_div hs_pos.ne', ENNReal.div_lt_iff
            (Or.inl (ENNReal.coe_ne_zero.2 hs_pos.ne')) (Or.inl ENNReal.coe_ne_top)]
          rcases eq_or_ne (seqIota N) ⊤ with hNt | hNn
          · rw [hNt, ENNReal.top_mul (ENNReal.coe_ne_zero.2 hs_pos.ne')]
            exact ENNReal.coe_lt_top
          · have hs1 := hs.1
            rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl hNι.ne') (Or.inl hNn)] at hs1
            simpa [mul_comm] using hs1
      have hle_s : lowerConjENN (assocFun M) (assocFun N) t ≤ assocFun M s + assocFun N (t / s) :=
        heq1 ▸ iInf_le (fun u : seqConjInterval M N t ↦ assocFun M u.1 + assocFun N (t / u.1))
          ⟨s, hs⟩
      exact hle_s.trans_lt (ENNReal.add_lt_top.2
        ⟨assocFun_lt_top_of_lt_seqIota hM hs.2, assocFun_lt_top_of_lt_seqIota hN hts_lt⟩)
    exact ⟨heq1, heq2, hfin⟩
  refine ⟨hi0, hbelow, fun hMlt hNlt t ht ↦ lowerConjENN_assocFun_eq_top_of_gt hM hN hMlt hNlt ht,
    fun t u ht hu ↦ ?_⟩
  refine ⟨?_, ENNReal.add_lt_top.2
    ⟨assocFun_lt_top_of_lt_seqIota hM ht, assocFun_lt_top_of_lt_seqIota hN hu⟩⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [lowerConjENN_zero, assocFun_zero]
  · rcases eq_or_ne u 0 with rfl | hu0
    · simp [lowerConjENN_zero, assocFun_zero]
    · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
      have hupos : 0 < u := pos_iff_ne_zero.2 hu0
      rw [lowerConjENN_pos _ _ (mul_pos htpos hupos)]
      have hle := iInf_le (fun s : {s : ℝ≥0 // 0 < s} ↦
        assocFun M s.1 + assocFun N ((t * u) / s.1)) ⟨t, htpos⟩
      simpa only [mul_div_cancel_left₀ _ ht0] using hle

/-- Appendix A.1, Lemma `sequencelowercommlemma`: unrestricted commutativity of
`lowerConjENN (assocFun M) (assocFun N)` and of the `seqConjInterval` infimum on
`[0, M_ι * N_ι)`. -/
lemma sequencelowercommlemma {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hMι : 0 < seqIota M) (hNι : 0 < seqIota N) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < seqIota M * seqIota N) :
    lowerConjENN (assocFun M) (assocFun N) t = lowerConjENN (assocFun N) (assocFun M) t ∧
      (⨅ s : seqConjInterval M N t, assocFun M s.1 + assocFun N (t / s.1)) =
        ⨅ s : seqConjInterval N M t, assocFun N s.1 + assocFun M (t / s.1) := by
  have h1 := ((sequencelowerlemma1 hM hN hMι hNι).2.1 t ht).1
  have h2 := ((sequencelowerlemma1 hN hM hNι hMι).2.1 t
    (mul_comm (seqIota M) (seqIota N) ▸ ht)).1
  have hc : lowerConjENN (assocFun M) (assocFun N) t =
      lowerConjENN (assocFun N) (assocFun M) t := congrFun (lowerConjENN_comm _ _) t
  exact ⟨hc, h1.symm.trans (hc.trans h2)⟩

/-- Characterization of `seqIota M = 0` for non-negative log-convex sequences with `M 0 > 0`:
`seqIota M = 0 ↔ ∀ p ≥ 1, M p = 0`. -/
lemma seqIota_eq_zero_iff_forall_pos_eq_zero {M : ℕ → ℝ} (hM0 : 0 < M 0)
    (hMnn : ∀ p : ℕ, 0 ≤ M p) (hMlog : IsLogConvexSeq M) :
    seqIota M = 0 ↔ ∀ p : ℕ, 1 ≤ p → M p = 0 := by
  constructor
  · intro h0
    have hM1 : M 1 = 0 := by
      by_contra h1
      have hM1_pos : 0 < M 1 := lt_of_le_of_ne (hMnn 1) (Ne.symm h1)
      have hpos : IsPosSeq M := fun p ↦ by
        induction p using Nat.strong_induction_on with
        | ind p ih =>
          cases p with
          | zero => exact hM0
          | succ q =>
            cases q with
            | zero => exact hM1_pos
            | succ r =>
              have hlc := hMlog (r + 1) (by omega)
              simp only [Nat.add_sub_cancel] at hlc
              have hsq : 0 < (M (r + 1)) ^ 2 := sq_pos_of_pos (ih (r + 1) (by omega))
              have hm : 0 < M r * M (r + 2) := hsq.trans_le hlc
              exact (mul_pos_iff_of_pos_left (ih r (by omega))).1 hm
      exact (zero_lt_seqIota hpos hMlog).ne' h0
    intro p hp
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      cases p with
      | zero => omega
      | succ q =>
        cases q with
        | zero => exact hM1
        | succ r =>
          have hlc := hMlog (r + 2) (by omega)
          have hsub : r + 2 - 1 = r + 1 := by omega
          rw [hsub] at hlc
          have hq0 : M (r + 1) = 0 := ih (r + 1) (by omega) (by omega)
          have hsq : (M (r + 2)) ^ 2 ≤ 0 := by simpa [hq0] using hlc
          have hsq0 : (M (r + 2)) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
          exact sq_eq_zero_iff.1 hsq0
  · intro hz
    rw [seqIota_def]
    have hconst : (fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹))) =ᶠ[atTop] fun _ ↦ 0 :=
      (eventually_ge_atTop (1 : ℕ)).mono fun p hp ↦ by
        have hp_ne : ((p : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : p ≠ 0))
        simp [hz p hp, Real.zero_rpow hp_ne]
    exact (tendsto_const_nhds.congr' hconst.symm).liminf_eq

private lemma assocFun_at_seqIota_mul_ge_add {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMlt : seqIota M < ⊤)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) (hNlt : seqIota N < ⊤) :
    let m : ℝ≥0 := (seqIota M).toNNReal
    let n : ℝ≥0 := (seqIota N).toNNReal
    assocFun M m + assocFun N n ≤ assocFun (M * N) (m * n) := by
  intro m n
  have hmono : ∀ {K : ℕ → ℝ}, IsPosSeq K → IsLogConvexSeq K → seqIota K < ⊤ →
      ∀ p : ℕ, 1 ≤ K 0 * ((seqIota K).toNNReal : ℝ) ^ p / K p ∧
        ∀ q : ℕ, p ≤ q → K 0 * ((seqIota K).toNNReal : ℝ) ^ p / K p ≤
          K 0 * ((seqIota K).toNNReal : ℝ) ^ q / K q := by
    intro K hK hKlog hKlt p
    set k : ℝ≥0 := (seqIota K).toNNReal
    have hk_mono : Monotone fun r : ℕ ↦ K 0 * (k : ℝ) ^ r / K r := by
      refine monotone_nat_of_le_succ fun r ↦ ?_
      have hqr : seqQuot K (r + 1) ≤ (k : ℝ) := by
        have hle := ge_of_tendsto (tendsto_seqQuot_seqIota hK hKlog)
          ((eventually_ge_atTop (r + 1)).mono fun s hs ↦
            ENNReal.ofReal_le_ofReal (seqQuot_mono hK hKlog (Nat.succ_pos r) hs))
        rw [← ENNReal.coe_toNNReal hKlt.ne, ← ENNReal.ofReal_coe_nnreal] at hle
        exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)).1 hle
      rw [seqQuot_succ, div_le_iff₀ (hK r)] at hqr
      rw [div_le_div_iff₀ (hK r) (hK (r + 1)), pow_succ']
      have h0 : 0 ≤ K 0 * (k : ℝ) ^ r := mul_nonneg (hK 0).le (pow_nonneg k.coe_nonneg r)
      nlinarith
    refine ⟨?_, fun q hpq ↦ hk_mono hpq⟩
    have h0 := hk_mono (Nat.zero_le p)
    simpa [div_self (hK.ne_zero 0)] using h0
  rw [assocFun_def, assocFun_def, ENNReal.iSup_add]
  refine iSup_le fun p ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun q ↦ ?_
  set r := max p q
  have hm_pos : 0 < m := ENNReal.toNNReal_pos (zero_lt_seqIota hM hMlog).ne' hMlt.ne
  have hn_pos : 0 < n := ENNReal.toNNReal_pos (zero_lt_seqIota hN hNlog).ne' hNlt.ne
  have hMp := hmono hM hMlog hMlt p
  have hNq := hmono hN hNlog hNlt q
  have hMr := hmono hM hMlog hMlt r
  have hNr := hmono hN hNlog hNlt r
  have hp_r : M 0 * (m : ℝ) ^ p / M p ≤ M 0 * (m : ℝ) ^ r / M r := hMp.2 r (le_max_left p q)
  have hq_r : N 0 * (n : ℝ) ^ q / N q ≤ N 0 * (n : ℝ) ^ r / N r := hNq.2 r (le_max_right p q)
  have hA_le : Real.log (M 0 * (m : ℝ) ^ p / M p) ≤ Real.log (M 0 * (m : ℝ) ^ r / M r) :=
    Real.log_le_log (div_pos (mul_pos (hM 0) (pow_pos (NNReal.coe_pos.2 hm_pos) p)) (hM p)) hp_r
  have hB_le : Real.log (N 0 * (n : ℝ) ^ q / N q) ≤ Real.log (N 0 * (n : ℝ) ^ r / N r) :=
    Real.log_le_log (div_pos (mul_pos (hN 0) (pow_pos (NNReal.coe_pos.2 hn_pos) q)) (hN q)) hq_r
  calc ENNReal.ofReal (Real.log (M 0 * (m : ℝ) ^ p / M p)) +
        ENNReal.ofReal (Real.log (N 0 * (n : ℝ) ^ q / N q))
      ≤ ENNReal.ofReal (Real.log (M 0 * (m : ℝ) ^ r / M r)) +
          ENNReal.ofReal (Real.log (N 0 * (n : ℝ) ^ r / N r)) :=
        add_le_add (ENNReal.ofReal_le_ofReal hA_le) (ENNReal.ofReal_le_ofReal hB_le)
    _ = ENNReal.ofReal (Real.log (M 0 * (m : ℝ) ^ r / M r) +
          Real.log (N 0 * (n : ℝ) ^ r / N r)) :=
        (ENNReal.ofReal_add (Real.log_nonneg hMr.1) (Real.log_nonneg hNr.1)).symm
    _ = ENNReal.ofReal (Real.log ((M * N) 0 * ((m * n : ℝ≥0) : ℝ) ^ r / (M * N) r)) := by
        rw [← Real.log_mul
          (div_pos (mul_pos (hM 0) (pow_pos (NNReal.coe_pos.2 hm_pos) r)) (hM r)).ne'
          (div_pos (mul_pos (hN 0) (pow_pos (NNReal.coe_pos.2 hn_pos) r)) (hN r)).ne']
        congr 2; simp only [Pi.mul_apply, NNReal.coe_mul, mul_pow]
        field_simp [(hM r).ne', (hN r).ne']
    _ ≤ assocFun (M * N) (m * n) :=
        assocFun_def (M * N) (m * n) ▸ le_iSup
          (fun k : ℕ ↦ ENNReal.ofReal (Real.log ((M * N) 0 * ((m * n : ℝ≥0) : ℝ) ^ k /
            (M * N) k))) r

/-- Appendix A.1 (`nonstandardlowersection`), extension of Theorem `propBomanLemma4`:
on `[0, M_ι * N_ι)`, `ω_{M·N} = ω_M ⋆̌ ω_N`; when `M_ι, N_ι < ∞`, both equal `∞` on
`(M_ι * N_ι, ∞)`, share matching `𝓝[<] (M_ι * N_ι)` limits, and coincide pointwise at
`M_ι * N_ι`. -/
theorem propBomanLemma4_nonstandard {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) :
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota M * seqIota N →
      assocFun (M * N) t = lowerConjENN (assocFun M) (assocFun N) t ∧
        assocFun (M * N) t =
          ⨅ s : seqConjInterval M N t, (assocFun M s.1 + assocFun N (t / s.1))) ∧
      (seqIota M < ⊤ → seqIota N < ⊤ →
        let c : ℝ≥0 := (seqIota M * seqIota N).toNNReal
        (∀ t : ℝ≥0, seqIota M * seqIota N < (t : ℝ≥0∞) →
          assocFun (M * N) t = ⊤ ∧ lowerConjENN (assocFun M) (assocFun N) t = ⊤) ∧
        Tendsto (assocFun (M * N)) (𝓝[<] c) (𝓝 (assocFun (M * N) c)) ∧
        Tendsto (lowerConjENN (assocFun M) (assocFun N)) (𝓝[<] c)
          (𝓝 (assocFun (M * N) c)) ∧
        assocFun (M * N) c = lowerConjENN (assocFun M) (assocFun N) c) := by
  refine ⟨fun t ht ↦ lowerConjENN_assocFun_eq_of_lt_seqIota_mul hM hMlog hN hNlog ht,
    fun hMlt hNlt ↦ ?_⟩
  dsimp only
  set c : ℝ≥0 := (seqIota M * seqIota N).toNNReal
  have hι_mul : seqIota (M * N) = seqIota M * seqIota N := seqIota_mul_eq hM hMlog hN hNlog
  have hMN_lt : seqIota (M * N) < ⊤ := hι_mul ▸ ENNReal.mul_lt_top hMlt hNlt
  have hm_pos : 0 < (seqIota M).toNNReal :=
    ENNReal.toNNReal_pos (zero_lt_seqIota hM hMlog).ne' hMlt.ne
  have hn_pos : 0 < (seqIota N).toNNReal :=
    ENNReal.toNNReal_pos (zero_lt_seqIota hN hNlog).ne' hNlt.ne
  have hc_eq : c = (seqIota M).toNNReal * (seqIota N).toNNReal := by
    simp only [c, ENNReal.toNNReal_mul]
  have hc_pos : 0 < c := hc_eq ▸ mul_pos hm_pos hn_pos
  have hc_toNN : (seqIota (M * N)).toNNReal = c := by simp [c, hι_mul]
  have hlim_lhs : Tendsto (assocFun (M * N)) (𝓝[<] c) (𝓝 (assocFun (M * N) c)) :=
    hc_toNN ▸ tendsto_assocFun_nhdsLT_seqIota (hM.mul hN) (hMlog.mul hNlog) hMN_lt
  have hev_eq : (lowerConjENN (assocFun M) (assocFun N)) =ᶠ[𝓝[<] c] assocFun (M * N) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_lt : (t : ℝ≥0∞) < seqIota M * seqIota N := by
      rw [← ENNReal.coe_toNNReal (ENNReal.mul_lt_top hMlt hNlt).ne, ENNReal.coe_lt_coe]
      exact ht
    exact (lowerConjENN_assocFun_eq_of_lt_seqIota_mul hM hMlog hN hNlog ht_lt).1.symm
  have hlim_rhs : Tendsto (lowerConjENN (assocFun M) (assocFun N)) (𝓝[<] c)
      (𝓝 (assocFun (M * N) c)) := hlim_lhs.congr' hev_eq.symm
  have hnb : (𝓝[<] c).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hc_pos⟩
  have hle_c : assocFun (M * N) c ≤ lowerConjENN (assocFun M) (assocFun N) c := by
    refine le_of_tendsto hlim_lhs (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht_lt : (t : ℝ≥0∞) < seqIota M * seqIota N := by
      rw [← ENNReal.coe_toNNReal (ENNReal.mul_lt_top hMlt hNlt).ne, ENNReal.coe_lt_coe]
      exact ht
    exact (lowerConjENN_assocFun_eq_of_lt_seqIota_mul hM hMlog hN hNlog ht_lt).1.trans_le
      (lowerConjENN_monotone (assocFun_monotone hM) (assocFun_monotone hN) ht.le)
  have hge_c : lowerConjENN (assocFun M) (assocFun N) c ≤ assocFun (M * N) c := by
    rw [lowerConjENN_pos _ _ hc_pos]
    have hinf := iInf_le (fun s : {s : ℝ≥0 // 0 < s} ↦
      assocFun M s.1 + assocFun N (c / s.1)) ⟨(seqIota M).toNNReal, hm_pos⟩
    have hdiv : c / (seqIota M).toNNReal = (seqIota N).toNNReal := by
      rw [hc_eq, mul_div_cancel_left₀ _ hm_pos.ne']
    rw [hdiv] at hinf
    exact hinf.trans ((assocFun_at_seqIota_mul_ge_add hM hMlog hMlt hN hNlog hNlt).trans_eq
      (by rw [hc_eq]))
  refine ⟨fun t ht ↦ ⟨assofunctsectlemma_ii (hM.mul hN) hMN_lt t (hι_mul ▸ ht),
      lowerConjENN_assocFun_eq_top_of_gt hM hN hMlt hNlt ht⟩,
    hlim_lhs, hlim_rhs, le_antisymm hle_c hge_c⟩

/-- Appendix A.1 (`(ii)`): extreme `M_ι = 0 ∨ N_ι = 0` cases for positive sequences (via
`assocFun` and `logConvexMinorant`) and for non-negative log-convex sequences (`(M * N)_p = 0`
for all `p ≥ 1`). -/
theorem propBomanLemma4_nonstandard_seqIota_zero :
    (∀ {M N : ℕ → ℝ}, IsPosSeq M → IsPosSeq N → (seqIota M = 0 ∨ seqIota N = 0) →
      lowerConjENN (assocFun M) (assocFun N) 0 = 0 ∧
        (∀ t : ℝ≥0, 0 < t → lowerConjENN (assocFun M) (assocFun N) t = ⊤) ∧
        ∀ p : ℕ, 1 ≤ p → logConvexMinorant M p * logConvexMinorant N p = 0) ∧
    (∀ {M N : ℕ → ℝ}, 0 < M 0 → (∀ p : ℕ, 0 ≤ M p) → IsLogConvexSeq M →
      0 < N 0 → (∀ p : ℕ, 0 ≤ N p) → IsLogConvexSeq N →
      (seqIota M = 0 ∨ seqIota N = 0) →
      (∀ p : ℕ, 1 ≤ p → (M * N) p = 0) ∧ seqIota (M * N) = 0 ∧ IsLogConvexSeq (M * N)) := by
  refine ⟨fun {M N} hM hN h0 ↦ ?_, fun {M N} hM0 hMnn hMlog hN0 hNnn hNlog h0 ↦ ?_⟩
  · obtain ⟨h_zero, h_pos⟩ := lowerConjENN_assocFun_of_seqIota_zero hM hN h0
    refine ⟨h_zero, h_pos, fun p hp ↦ ?_⟩
    rcases h0 with hMι | hNι
    · simp [logConvexMinorant_eq_zero_of_seqIota_eq_zero hM hMι hp]
    · simp [logConvexMinorant_eq_zero_of_seqIota_eq_zero hN hNι hp]
  · have hmul_zero : ∀ p : ℕ, 1 ≤ p → (M * N) p = 0 := fun p hp ↦ by
      rcases h0 with hMι | hNι
      · simp [(seqIota_eq_zero_iff_forall_pos_eq_zero hM0 hMnn hMlog).1 hMι p hp]
      · simp [(seqIota_eq_zero_iff_forall_pos_eq_zero hN0 hNnn hNlog).1 hNι p hp]
    have hmul_nn : ∀ p : ℕ, 0 ≤ (M * N) p := fun p ↦ mul_nonneg (hMnn p) (hNnn p)
    have hmul_log : IsLogConvexSeq (M * N) := hMlog.mul hNlog
    exact ⟨hmul_zero, (seqIota_eq_zero_iff_forall_pos_eq_zero (mul_pos hM0 hN0) hmul_nn
      hmul_log).2 hmul_zero, hmul_log⟩

end NonstandardLower

end Papers.arxiv_2505_07497

end
