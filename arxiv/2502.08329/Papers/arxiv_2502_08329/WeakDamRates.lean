module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.WeakDamBridge

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vacuum-Tolerant Wave Chains and `τ = 0` Rate Reduction for `IsWeakDamSolution`

Establishes vacuum-tolerant wave-chain collapse (`VacEq`, `VacChainValid`,
`isSWChain_cont_collapse`, `isSWChain_step_collapse`, `isSWChain_rightVac_collapse`) and the
forward energy-rate reduction at `τ = 0` (`damConnection_and_rate_of_weakDamSolution_zero`): any
`IsWeakDamSolution` induces an admissible dam-break connection `(V₀', V₁')` from `Vₗ` whose
forward time derivative of `intervalTotalEnergy` at `t = 0` equals the exact Riemann wave-fan
energy rate (for arbitrary bed values `b_lo, b_hi` on `x < 0` and `x ≥ 0`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology

/-! ### 1. Dry-vacuum equivalence and vacuum-tolerant ordered wave chains -/

section VacChains

/-- Equivalence up to dry vacuum (`h = 0`): states either coincide or both have zero depth. -/
@[expose] def VacEq (U V : Fin 2 → ℝ) : Prop :=
  U = V ∨ (U 0 = 0 ∧ V 0 = 0)

theorem vacEq_refl (U : Fin 2 → ℝ) : VacEq U U := Or.inl rfl

theorem vacEq_symm {U V : Fin 2 → ℝ} (h : VacEq U V) : VacEq V U :=
  h.elim (fun heq ↦ Or.inl heq.symm) (fun ⟨hU, hV⟩ ↦ Or.inr ⟨hV, hU⟩)

theorem vacEq_trans {U V W : Fin 2 → ℝ} (h1 : VacEq U V) (h2 : VacEq V W) : VacEq U W := by
  rcases h1 with rfl | ⟨hU, hV⟩
  · exact h2
  · rcases h2 with rfl | ⟨_, hW⟩
    · exact Or.inr ⟨hU, hV⟩
    · exact Or.inr ⟨hU, hW⟩

theorem vacEq_eq_of_pos_left {U V : Fin 2 → ℝ} (h : VacEq U V) (hU : 0 < U 0) : U = V := by
  rcases h with heq | ⟨h0, _⟩
  · exact heq
  · linarith

theorem vacEq_eq_of_pos_right {U V : Fin 2 → ℝ} (h : VacEq U V) (hV : 0 < V 0) : U = V := by
  rcases h with heq | ⟨_, h0⟩
  · exact heq
  · linarith

theorem swLitEnergyFlux_eq_of_vacEq (g b : ℝ) {U V : Fin 2 → ℝ} (h : VacEq U V) :
    swLitEnergyFlux g b U = swLitEnergyFlux g b V := by
  rcases h with rfl | ⟨hU, hV⟩
  · rfl
  · simp [swLitEnergyFlux_def, swEnergyFlux_def, hU, hV]

theorem swEnergyFlux_eq_of_vacEq (g b : ℝ) {U V : Fin 2 → ℝ} (h : VacEq U V) :
    swEnergyFlux g b U = swEnergyFlux g b V := by
  rcases h with rfl | ⟨hU, hV⟩
  · rfl
  · simp [swEnergyFlux_def, hU, hV]

/-- Vacuum-tolerant ordered wave chain validity allowing `VacEq` joins across dry states. -/
@[expose] def VacChainValid (g : ℝ) :
    (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ → List WaveSeg → Prop
  | A, B, lo, hi, [] => VacEq A B ∧ lo ≤ hi
  | A, B, lo, hi, s :: rest =>
      s.Valid g ∧ VacEq A s.A ∧ lo ≤ s.lo ∧ VacChainValid g s.B B s.hi hi rest

private lemma waveSeg_lo_le_hi' {g : ℝ} (hg : 0 < g) {s : WaveSeg} (hs : s.Valid g) :
    s.lo ≤ s.hi := by
  cases hk : s.kind with
  | const =>
    rw [waveSeg_valid_const hk] at hs
    exact hs.2
  | shock dc =>
    rw [waveSeg_valid_shock hk] at hs
    rw [hs.2.1, hs.2.2]
  | raref1 =>
    rw [waveSeg_valid_raref1 hk] at hs
    rcases hs with ⟨hR1, hlo, hhi⟩
    rw [hlo, hhi, PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.swEigenvalues_zero,
      PDE.ShallowWater.waveSpeed_def, PDE.ShallowWater.waveSpeed_def]
    have hu := hR1.2.2
    rw [oneRarefactionVelocity_def] at hu
    have hsq : Real.sqrt (g * s.B 0) < Real.sqrt (g * s.A 0) :=
      Real.sqrt_lt_sqrt (mul_nonneg hg.le hR1.1.le) (mul_lt_mul_of_pos_left hR1.2.1 hg)
    linarith
  | raref2 =>
    rw [waveSeg_valid_raref2 hk] at hs
    rcases hs with ⟨hR2, hlo, hhi⟩
    rw [hlo, hhi, PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.swEigenvalues_one,
      PDE.ShallowWater.waveSpeed_def, PDE.ShallowWater.waveSpeed_def]
    have hu := hR2.2.2
    rw [twoRarefactionVelocity_def] at hu
    have hsq : Real.sqrt (g * s.A 0) < Real.sqrt (g * s.B 0) :=
      Real.sqrt_lt_sqrt (mul_nonneg hg.le hR2.1.le) (mul_lt_mul_of_pos_left hR2.2.1 hg)
    linarith
  | raref1Vac =>
    rw [waveSeg_valid_raref1Vac hk] at hs
    rcases hs with ⟨hVac, _, hlo, hhi⟩
    rw [hlo, hhi, PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
    have hsq : 0 ≤ Real.sqrt (g * s.A 0) := Real.sqrt_nonneg _
    linarith

theorem vacChainValid_lo_le_hi {g : ℝ} (hg : 0 < g) {A B : Fin 2 → ℝ} {lo hi : ℝ}
    {c : List WaveSeg} (hc : VacChainValid g A B lo hi c) : lo ≤ hi := by
  induction c generalizing A lo with
  | nil => exact hc.2
  | cons s rest ih =>
    rcases hc with ⟨hs, _, hlo, hrest⟩
    exact hlo.trans ((waveSeg_lo_le_hi' hg hs).trans (ih hrest))

private lemma vacChainValid_append_plain {g : ℝ} {A X B : Fin 2 → ℝ} {lo m hi : ℝ}
    {u v : List WaveSeg} (hu : VacChainValid g A X lo m u) (hv : VacChainValid g X B m hi v) :
    VacChainValid g A B lo hi (u ++ v) := by
  induction u generalizing A lo with
  | nil =>
    rcases hu with ⟨hAX, hlm⟩
    cases v with
    | nil => exact ⟨vacEq_trans hAX hv.1, hlm.trans hv.2⟩
    | cons s rest =>
      rcases hv with ⟨hs, hXA, hms, hrest⟩
      exact ⟨hs, vacEq_trans hAX hXA, hlm.trans hms, hrest⟩
  | cons s rest ih =>
    rcases hu with ⟨hs, hAs, hls, hrest⟩
    exact ⟨hs, hAs, hls, ih hrest⟩

private lemma vacChainValid_relabel_right {g : ℝ} {B_L A_R : Fin 2 → ℝ}
    (hBL0 : B_L 0 = 0) (hAR0 : A_R 0 = 0) :
    ∀ {A : Fin 2 → ℝ} {lo mid : ℝ} {c₁ : List WaveSeg},
      VacChainValid g A B_L lo mid c₁ → VacChainValid g A A_R lo mid c₁
  | _, _, _, [], h => ⟨vacEq_trans h.1 (Or.inr ⟨hBL0, hAR0⟩), h.2⟩
  | _, _, _, _ :: _, h => ⟨h.1, h.2.1, h.2.2.1, vacChainValid_relabel_right hBL0 hAR0 h.2.2.2⟩

theorem vacChainValid_append {g : ℝ} {A B_L A_R B : Fin 2 → ℝ} {lo mid hi : ℝ}
    {c₁ iface c₂ : List WaveSeg}
    (h1 : VacChainValid g A B_L lo mid c₁)
    (h2 : VacChainValid g A_R B mid hi c₂)
    (hif : (B_L = A_R ∧ iface = []) ∨
      (B_L 0 = 0 ∧ A_R 0 = 0 ∧ iface = []) ∨
      (IsLaxShock g mid B_L A_R ∧ iface = [⟨.shock mid, B_L, A_R, mid, mid⟩])) :
    VacChainValid g A B lo hi (c₁ ++ iface ++ c₂) := by
  rcases hif with ⟨rfl, rfl⟩ | ⟨hBL0, hAR0, rfl⟩ | ⟨hLax, rfl⟩
  · simpa using vacChainValid_append_plain h1 h2
  · simpa using vacChainValid_append_plain (vacChainValid_relabel_right hBL0 hAR0 h1) h2
  · have hseg : VacChainValid g B_L B mid hi (⟨.shock mid, B_L, A_R, mid, mid⟩ :: c₂) :=
      ⟨(waveSeg_valid_shock rfl).mpr ⟨hLax, rfl, rfl⟩, vacEq_refl B_L, le_rfl, h2⟩
    simpa [List.append_assoc] using vacChainValid_append_plain h1 hseg

private lemma waveSeg_valid_of_nonpos_depth {g : ℝ} {s : WaveSeg} (hs : s.Valid g)
    (hA : s.A 0 ≤ 0) : s.kind = .const ∧ s.B = s.A := by
  cases hk : s.kind with
  | const =>
    rw [waveSeg_valid_const hk] at hs
    exact ⟨rfl, hs.1.symm⟩
  | shock dc =>
    rw [waveSeg_valid_shock hk] at hs
    linarith [hs.1.2.1]
  | raref1 =>
    rw [waveSeg_valid_raref1 hk] at hs
    linarith [hs.1.1.trans hs.1.2.1]
  | raref2 =>
    rw [waveSeg_valid_raref2 hk] at hs
    linarith [hs.1.1]
  | raref1Vac =>
    rw [waveSeg_valid_raref1Vac hk] at hs
    linarith [hs.1.1]

theorem vacChainValid_zero_depth {g b : ℝ} {A B : Fin 2 → ℝ} {lo hi : ℝ}
    {c : List WaveSeg} (hc : VacChainValid g A B lo hi c) (hA : A 0 = 0) :
    B 0 = 0 ∧ (c.map (segEnergyProd g b)).sum = 0 := by
  induction c generalizing A lo with
  | nil =>
    rcases hc.1 with rfl | ⟨_, hB0⟩
    · exact ⟨hA, by simp⟩
    · exact ⟨hB0, by simp⟩
  | cons s rest ih =>
    rcases hc with ⟨hs, hAs, _, hrest⟩
    have hsA0 : s.A 0 = 0 := by
      rcases hAs with rfl | ⟨_, h0⟩ <;> [exact hA; exact h0]
    obtain ⟨hk, hsBA⟩ := waveSeg_valid_of_nonpos_depth hs hsA0.le
    have hsB0 : s.B 0 = 0 := by rw [hsBA, hsA0]
    have hprod : segEnergyProd g b s = 0 := segEnergyProd_const g b hk
    obtain ⟨hB0, hsum⟩ := ih hrest hsB0
    exact ⟨hB0, by simp [hprod, hsum]⟩

theorem vacChainValid_to_chainValid {g b : ℝ} (hg : 0 < g) {A B : Fin 2 → ℝ} {lo hi : ℝ}
    {c : List WaveSeg} (hc : VacChainValid g A B lo hi c)
    (hA : 0 < A 0) (hB : 0 < B 0 ∨ B = ![0, 0]) :
    ∃ c' : List WaveSeg, ChainValid g A B lo hi c' ∧
      (c'.map (segEnergyProd g b)).sum = (c.map (segEnergyProd g b)).sum := by
  induction c generalizing A lo with
  | nil =>
    exact ⟨[], ⟨vacEq_eq_of_pos_left hc.1 hA, hc.2⟩, rfl⟩
  | cons s rest ih =>
    rcases hc with ⟨hs, hAs, hlo, hrest⟩
    have hsA_eq : A = s.A := vacEq_eq_of_pos_left hAs hA
    have hsA_pos : 0 < s.A 0 := by rw [← hsA_eq]; exact hA
    rcases le_or_gt (s.B 0) 0 with hsB_le | hsB_pos
    · have hsB_0 : s.B 0 = 0 := by
        cases hk : s.kind with
        | const =>
          rw [waveSeg_valid_const hk] at hs
          linarith [congrArg (fun V ↦ V 0) hs.1]
        | shock dc => rw [waveSeg_valid_shock hk] at hs; linarith [hs.1.2.2.1]
        | raref1 => rw [waveSeg_valid_raref1 hk] at hs; linarith [hs.1.1]
        | raref2 => rw [waveSeg_valid_raref2 hk] at hs; linarith [hs.1.1.trans hs.1.2.1]
        | raref1Vac => rw [waveSeg_valid_raref1Vac hk] at hs; simp [hs.2.1]
      obtain ⟨hB0, hrest_sum⟩ := vacChainValid_zero_depth (b := b) hrest hsB_0
      have hB_vac : B = ![0, 0] := by
        rcases hB with hBpos | rfl
        · linarith
        · rfl
      have hsB_vac : s.B = ![0, 0] := by
        cases hk : s.kind with
        | const =>
          rw [waveSeg_valid_const hk] at hs
          linarith [congrArg (fun V ↦ V 0) hs.1]
        | shock dc => rw [waveSeg_valid_shock hk] at hs; linarith [hs.1.2.2.1]
        | raref1 => rw [waveSeg_valid_raref1 hk] at hs; linarith [hs.1.1]
        | raref2 => rw [waveSeg_valid_raref2 hk] at hs; linarith [hs.1.1.trans hs.1.2.1]
        | raref1Vac => rw [waveSeg_valid_raref1Vac hk] at hs; exact hs.2.1
      have hhi : s.hi ≤ hi := vacChainValid_lo_le_hi hg hrest
      refine ⟨[s], ⟨hs, hsA_eq.symm, hlo, by rw [hsB_vac, hB_vac]; exact ⟨rfl, hhi⟩⟩, ?_⟩
      simp [hrest_sum]
    · obtain ⟨rest', hc_rest', hsum_rest'⟩ := ih hrest hsB_pos
      exact ⟨s :: rest', ⟨hs, hsA_eq.symm, hlo, hc_rest'⟩, by simp [hsum_rest']⟩

theorem vacChainValid_collapse_same {g b : ℝ} (hg : 0 < g) {A B : Fin 2 → ℝ} {lo hi : ℝ}
    {c : List WaveSeg} (hc : VacChainValid g A B lo hi c) (hAB : VacEq A B) :
    (c.map (segEnergyProd g b)).sum = 0 := by
  rcases lt_trichotomy (A 0) 0 with hA_neg | hA_0 | hA_pos
  · clear hAB
    induction c generalizing A lo with
    | nil => simp
    | cons s rest ih =>
      rcases hc with ⟨hs, hAs, _, hrest⟩
      have hsA_neg : s.A 0 < 0 := by
        rcases hAs with rfl | ⟨h0, _⟩ <;> [exact hA_neg; linarith]
      obtain ⟨hk, hsBA⟩ := waveSeg_valid_of_nonpos_depth hs hsA_neg.le
      have hsB_neg : s.B 0 < 0 := by rw [hsBA]; exact hsA_neg
      have hprod : segEnergyProd g b s = 0 := segEnergyProd_const g b hk
      simp [hprod, ih hrest hsB_neg]
  · exact (vacChainValid_zero_depth hc hA_0).2
  · have hAB_eq : A = B := vacEq_eq_of_pos_left hAB hA_pos
    subst hAB_eq
    obtain ⟨c', hc', hsum'⟩ := vacChainValid_to_chainValid hg hc hA_pos (Or.inl hA_pos)
    rw [← hsum']
    exact chainValid_collapse_same hg hc'

end VacChains

/-! ### 2. Strip edge extraction and point-in-time chain decomposition -/

section ChainCollapse

private lemma ae_ne_real_rates (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  simp [ae_iff]

theorem continuousOn_eqOn_closure {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {f g : α → β} {s t : Set α} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hfg : EqOn f g t) (hts : t ⊆ s) : EqOn f g (closure t ∩ s) := by
  intro x hx
  have : (𝓝[t] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx.1
  exact tendsto_nhds_unique ((hf x hx.2).mono_left (nhdsWithin_mono x hts))
    (((hg x hx.2).mono_left (nhdsWithin_mono x hts)).congr'
      (eventually_nhdsWithin_of_forall fun _ hy ↦ (hfg hy).symm))

theorem eq_of_continuousOn_integral_eq {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hint : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b → ∫ x in p..q, f x = ∫ x in p..q, g x) :
    ∀ x ∈ Icc a b, f x = g x := by
  have hdiff_nonneg : ∀ f₁ f₂ : ℝ → ℝ,
      ContinuousOn f₁ (Icc a b) → ContinuousOn f₂ (Icc a b) →
      (∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b → ∫ x in p..q, f₁ x = ∫ x in p..q, f₂ x) →
      ∀ x ∈ Ioo a b, f₁ x ≤ f₂ x := by
    intro f₁ f₂ hf₁ hf₂ heq_int x hx
    by_contra hlt
    have hgt : f₂ x < f₁ x := lt_of_not_ge hlt
    have hcont : ContinuousWithinAt (fun y ↦ f₁ y - f₂ y) (Icc a b) x :=
      (hf₁ x (Ioo_subset_Icc_self hx)).sub (hf₂ x (Ioo_subset_Icc_self hx))
    have hpos : 0 < f₁ x - f₂ x := sub_pos.mpr hgt
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont
    obtain ⟨r, hr, hball⟩ := hcont ((f₁ x - f₂ x) / 2) (half_pos hpos)
    let δ := min (r / 2) (min (x - a) (b - x))
    have hδ : 0 < δ := lt_min (half_pos hr) (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    let p := x - δ
    let q := x + δ
    have hp_mem : p ∈ Icc a b :=
      ⟨by dsimp [p, δ]; linarith [min_le_right (r / 2) (min (x - a) (b - x)),
          min_le_left (x - a) (b - x)],
       by linarith [hx.2]⟩
    have hq_mem : q ∈ Icc a b :=
      ⟨by linarith [hx.1],
       by dsimp [q, δ]; linarith [min_le_right (r / 2) (min (x - a) (b - x)),
          min_le_right (x - a) (b - x)]⟩
    have hpos_on : ∀ y ∈ Icc p q, 0 < f₁ y - f₂ y := by
      intro y hy
      have hy_mem : y ∈ Icc a b := ⟨hp_mem.1.trans hy.1, hy.2.trans hq_mem.2⟩
      have hdist : dist y x < r := by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ ≤ r / 2 := min_le_left _ _
        constructor <;> linarith [hy.1, hy.2]
      have hd := hball hy_mem hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hc_on : ContinuousOn (fun y ↦ f₁ y - f₂ y) (Icc p q) :=
      (hf₁.sub hf₂).mono (Icc_subset_Icc hp_mem.1 hq_mem.2)
    have hint_pos : 0 < ∫ y in p..q, (f₁ y - f₂ y) :=
      intervalIntegral.integral_pos (by linarith) hc_on
        (fun y hy ↦ (hpos_on y (Ioc_subset_Icc_self hy)).le) ⟨x, ⟨by linarith, by linarith⟩, hpos⟩
    rw [intervalIntegral.integral_sub
        ((hf₁.mono (Icc_subset_Icc hp_mem.1 hq_mem.2)).intervalIntegrable_of_Icc (by linarith))
        ((hf₂.mono (Icc_subset_Icc hp_mem.1 hq_mem.2)).intervalIntegrable_of_Icc (by linarith)),
      heq_int p q hp_mem.1 (by linarith) hq_mem.2, sub_self] at hint_pos
    exact lt_irrefl 0 hint_pos
  have hIoo : ∀ x ∈ Ioo a b, f x = g x := fun x hx ↦
    le_antisymm (hdiff_nonneg f g hf hg hint x hx)
      (hdiff_nonneg g f hg hf (fun p q hp hpq hqb ↦ (hint p q hp hpq hqb).symm) x hx)
  intro x hx
  exact continuousOn_eqOn_closure hf hg hIoo Ioo_subset_Icc_self
    ⟨by rw [closure_Ioo hab.ne]; exact hx, hx⟩

theorem isSWStrip_edges_eq_fn_of_integral {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {U_ref : ℝ → Fin 2 → ℝ}
    (hs : IsSWStrip g b_bed τ δ W α β α' β' A B) (hlt : α τ < β τ)
    (hcont_ref : ContinuousOn U_ref (Icc (α τ) (β τ)))
    (hint : ∀ p q : ℝ, α τ ≤ p → p ≤ q → q ≤ β τ → ∀ i : Fin 2,
      ∫ x in p..q, W x τ i = ∫ x in p..q, U_ref x i) :
    A = U_ref (α τ) ∧ B = U_ref (β τ) := by
  obtain ⟨W_ext, U, hU, hSW, _, _, hA_tend, hB_tend, htau⟩ := hs.has_ext
  obtain ⟨hsub_tau, hW_tau⟩ := htau hlt
  have hW_ext_cont : ContinuousOn (fun x ↦ W_ext x τ) (Icc (α τ) (β τ)) :=
    hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ hsub_tau x hx
  have hW_ext_eq : ∀ x ∈ Icc (α τ) (β τ), W_ext x τ = U_ref x := by
    intro x hx
    ext i
    have h1 : ContinuousOn (fun y ↦ W_ext y τ i) (Icc (α τ) (β τ)) :=
      (continuous_apply i).comp_continuousOn hW_ext_cont
    have h2 : ContinuousOn (fun y ↦ U_ref y i) (Icc (α τ) (β τ)) :=
      (continuous_apply i).comp_continuousOn hcont_ref
    refine eq_of_continuousOn_integral_eq hlt h1 h2 (fun p q hp hpq hqb ↦ ?_) x hx
    have h_ae : ∀ᵐ y ∂volume, y ∈ uIoc p q → W_ext y τ i = W y τ i := by
      rw [uIoc_of_le hpq]
      filter_upwards [ae_ne_real_rates q] with y hyq hy_mem
      have hy_oo : y ∈ Ioo (α τ) (β τ) :=
        ⟨hp.trans_lt hy_mem.1, (lt_of_le_of_ne hy_mem.2 hyq).trans_le hqb⟩
      exact congrArg (fun V ↦ V i) (hW_tau y hy_oo).symm
    rw [intervalIntegral.integral_congr_ae h_ae, hint p q hp hpq hqb i]
  have hcont_U : ContinuousOn (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) U := hSW.1.continuousOn
  have hα_lim : Tendsto (fun t ↦ (α t, t)) (𝓝[>] τ) (𝓝 (α τ, τ)) :=
    ((hs.hα_tau.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto).prodMk_nhds
      continuousWithinAt_id.tendsto
  have hβ_lim : Tendsto (fun t ↦ (β t, t)) (𝓝[>] τ) (𝓝 (β τ, τ)) :=
    ((hs.hβ_tau.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto).prodMk_nhds
      continuousWithinAt_id.tendsto
  have hW_α : Tendsto (fun t ↦ W_ext (α t) t) (𝓝[>] τ) (𝓝 (W_ext (α τ) τ)) :=
    (hcont_U.continuousAt (hU.mem_nhds (hsub_tau (α τ) (left_mem_Icc.mpr hlt.le)))).tendsto.comp
      hα_lim
  have hW_β : Tendsto (fun t ↦ W_ext (β t) t) (𝓝[>] τ) (𝓝 (W_ext (β τ) τ)) :=
    (hcont_U.continuousAt (hU.mem_nhds (hsub_tau (β τ) (right_mem_Icc.mpr hlt.le)))).tendsto.comp
      hβ_lim
  have hA_eq : A = W_ext (α τ) τ := tendsto_nhds_unique hA_tend hW_α
  have hB_eq : B = W_ext (β τ) τ := tendsto_nhds_unique hB_tend hW_β
  exact ⟨hA_eq.trans (hW_ext_eq (α τ) (left_mem_Icc.mpr hlt.le)),
    hB_eq.trans (hW_ext_eq (β τ) (right_mem_Icc.mpr hlt.le))⟩

theorem isDegenerateStripWave_vacChainValid {g : ℝ} {α' β' : ℝ → ℝ} {τ : ℝ}
    {A B : Fin 2 → ℝ} {segs : List WaveSeg}
    (hwave : IsDegenerateStripWave g α' β' τ A B segs) :
    VacChainValid g A B (α' τ) (β' τ) segs := by
  rcases hwave with ⟨rfl, hle, rfl⟩ | ⟨hR1, rfl, hα, hβ⟩ |
      ⟨hR2, rfl, hα, hβ⟩ | ⟨hVac, hB0, rfl, hα, hβ⟩
  · exact ⟨⟨rfl, hle⟩, vacEq_refl _, le_rfl, vacEq_refl _, le_rfl⟩
  · exact ⟨⟨hR1, hα, hβ⟩, vacEq_refl _, le_rfl, vacEq_refl _, le_rfl⟩
  · exact ⟨⟨hR2, hα, hβ⟩, vacEq_refl _, le_rfl, vacEq_refl _, le_rfl⟩
  · exact ⟨⟨hVac, rfl, hα, hβ⟩, vacEq_refl _, le_rfl, Or.inr ⟨by simp, hB0⟩, le_rfl⟩

theorem isSWChain_cont_collapse {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {U_ref : ℝ → Fin 2 → ℝ} {segs : List WaveSeg}
    (hg : 0 < g) (hδ : 0 < δ) (hc : IsSWChain g b_bed τ δ W α β α' β' A B segs)
    (hcont_ref : ContinuousOn U_ref (Icc (α τ) (β τ)))
    (hint : ∀ p q : ℝ, α τ ≤ p → p ≤ q → q ≤ β τ → ∀ i : Fin 2,
      ∫ x in p..q, W x τ i = ∫ x in p..q, U_ref x i) :
    (α τ = β τ → VacChainValid g A B (α' τ) (β' τ) segs) ∧
    (α τ < β τ → ∃ segs_L segs_R hi_L lo_R,
      VacChainValid g A (U_ref (α τ)) (α' τ) hi_L segs_L ∧
      VacChainValid g (U_ref (β τ)) B lo_R (β' τ) segs_R ∧
      (segs.map (segEnergyProd g b_bed)).sum =
        (segs_L.map (segEnergyProd g b_bed)).sum + (segs_R.map (segEnergyProd g b_bed)).sum) := by
  induction hc with
  | @nondeg α β α' β' A B hlt hs =>
    refine ⟨fun heq ↦ absurd heq hlt.ne, fun _ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := isSWStrip_edges_eq_fn_of_integral hs hlt hcont_ref hint
    exact ⟨[], [], α' τ, β' τ, ⟨vacEq_refl _, le_rfl⟩, ⟨vacEq_refl _, le_rfl⟩, by simp⟩
  | @deg α β α' β' A B segs heq hwave _ =>
    exact ⟨fun _ ↦ isDegenerateStripWave_vacChainValid hwave, fun hlt ↦ absurd heq hlt.ne⟩
  | @join α γ β α' γ' β' A B_L A_R B segs₁ iface segs₂ hc₁ hc₂ hif ih1 ih2 =>
    have hαγ : α τ ≤ γ τ := isSWChain_hle hc₁ τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩
    have hγβ : γ τ ≤ β τ := isSWChain_hle hc₂ τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩
    have ih1' := ih1 (hcont_ref.mono (Icc_subset_Icc le_rfl hγβ))
      (fun p q hp hpq hq ↦ hint p q hp hpq (hq.trans hγβ))
    have ih2' := ih2 (hcont_ref.mono (Icc_subset_Icc hαγ le_rfl))
      (fun p q hp hpq hq ↦ hint p q (hαγ.trans hp) hpq hq)
    constructor
    · intro hαβ
      have hαγ_eq : α τ = γ τ := le_antisymm hαγ (hγβ.trans hαβ.symm.le)
      have hγβ_eq : γ τ = β τ := le_antisymm hγβ (hαβ.symm.le.trans hαγ)
      exact vacChainValid_append (ih1'.1 hαγ_eq) (ih2'.1 hγβ_eq) hif
    · intro hαβ
      rcases eq_or_lt_of_le hαγ with hαγ_eq | hαγ_lt <;>
        rcases eq_or_lt_of_le hγβ with hγβ_eq | hγβ_lt
      · exfalso; linarith
      · obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ := ih2'.2 hγβ_lt
        rw [← hαγ_eq] at hc2L
        refine ⟨segs₁ ++ iface ++ s2L, s2R, hi2L, lo2R,
          vacChainValid_append (ih1'.1 hαγ_eq) hc2L hif, hc2R, ?_⟩
        simp only [List.append_assoc, chainShockProd_append] at hsum2 ⊢; linarith
      · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ := ih1'.2 hαγ_lt
        rw [hγβ_eq] at hc1R
        refine ⟨s1L, s1R ++ iface ++ segs₂, hi1L, lo1R, hc1L,
          vacChainValid_append hc1R (ih2'.1 hγβ_eq) hif, ?_⟩
        simp only [List.append_assoc, chainShockProd_append] at hsum1 ⊢; linarith
      · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ := ih1'.2 hαγ_lt
        obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ := ih2'.2 hγβ_lt
        have hmid := vacChainValid_append hc1R hc2L hif
        have hmid_zero : ((s1R ++ iface ++ s2L).map (segEnergyProd g b_bed)).sum = 0 :=
          vacChainValid_collapse_same hg hmid (vacEq_refl _)
        refine ⟨s1L, s2R, hi1L, lo2R, hc1L, hc2R, ?_⟩
        simp only [List.append_assoc, chainShockProd_append] at hsum1 hsum2 hmid_zero ⊢
        linarith

theorem isSWChain_const_collapse {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B U₀ : Fin 2 → ℝ} {segs : List WaveSeg}
    (hg : 0 < g) (hδ : 0 < δ) (hc : IsSWChain g b_bed τ δ W α β α' β' A B segs)
    (hint : ∀ p q : ℝ, α τ ≤ p → p ≤ q → q ≤ β τ → ∀ i : Fin 2,
      ∫ x in p..q, W x τ i = ∫ _ in p..q, U₀ i) :
    (α τ = β τ → VacChainValid g A B (α' τ) (β' τ) segs) ∧
    (α τ < β τ → ∃ segs_L segs_R hi_L lo_R,
      VacChainValid g A U₀ (α' τ) hi_L segs_L ∧
      VacChainValid g U₀ B lo_R (β' τ) segs_R ∧
      (segs.map (segEnergyProd g b_bed)).sum =
        (segs_L.map (segEnergyProd g b_bed)).sum + (segs_R.map (segEnergyProd g b_bed)).sum) :=
  isSWChain_cont_collapse hg hδ hc continuousOn_const hint

theorem isSWChain_step_collapse {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B Vₗ V₀ : Fin 2 → ℝ} {x₀ : ℝ} {segs : List WaveSeg}
    (hg : 0 < g) (hδ : 0 < δ) (hc : IsSWChain g b_bed τ δ W α β α' β' A B segs)
    (hS1 : IsOneShock g Vₗ V₀)
    (hintL : ∀ p q : ℝ, α τ ≤ p → p ≤ q → q ≤ min (β τ) x₀ → ∀ i : Fin 2,
      ∫ x in p..q, W x τ i = ∫ _ in p..q, Vₗ i)
    (hintR : ∀ p q : ℝ, max (α τ) x₀ ≤ p → p ≤ q → q ≤ β τ → ∀ i : Fin 2,
      ∫ x in p..q, W x τ i = ∫ _ in p..q, V₀ i) :
    (α τ = β τ → VacChainValid g A B (α' τ) (β' τ) segs) ∧
    (α τ < β τ → β τ ≤ x₀ → ∃ sL sR hiL loR,
      VacChainValid g A Vₗ (α' τ) hiL sL ∧ VacChainValid g Vₗ B loR (β' τ) sR ∧
      (segs.map (segEnergyProd g b_bed)).sum =
        (sL.map (segEnergyProd g b_bed)).sum + (sR.map (segEnergyProd g b_bed)).sum) ∧
    (α τ < β τ → x₀ ≤ α τ → ∃ sL sR hiL loR,
      VacChainValid g A V₀ (α' τ) hiL sL ∧ VacChainValid g V₀ B loR (β' τ) sR ∧
      (segs.map (segEnergyProd g b_bed)).sum =
        (sL.map (segEnergyProd g b_bed)).sum + (sR.map (segEnergyProd g b_bed)).sum) ∧
    (α τ < x₀ → x₀ < β τ → ∃ sL sR hiL loR,
      VacChainValid g A Vₗ (α' τ) hiL sL ∧ VacChainValid g V₀ B loR (β' τ) sR ∧
      (segs.map (segEnergyProd g b_bed)).sum =
        (sL.map (segEnergyProd g b_bed)).sum + (sR.map (segEnergyProd g b_bed)).sum +
          (-oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * (swEnergy g b_bed V₀ - swEnergy g b_bed Vₗ) +
            (swLitEnergyFlux g b_bed V₀ - swLitEnergyFlux g b_bed Vₗ))) := by
  induction hc with
  | @nondeg α β α' β' A B hlt hs =>
    refine ⟨fun heq ↦ absurd heq hlt.ne, ?_, ?_, ?_⟩
    · intro _ hβx
      have hint' : ∀ p q : ℝ, α τ ≤ p → p ≤ q → q ≤ β τ → ∀ i : Fin 2,
          ∫ x in p..q, W x τ i = ∫ x in p..q, Vₗ i :=
        fun p q hp hpq hqb i ↦ hintL p q hp hpq (le_min hqb (hqb.trans hβx)) i
      obtain ⟨rfl, rfl⟩ := isSWStrip_edges_eq_fn_of_integral hs hlt continuousOn_const hint'
      exact ⟨[], [], α' τ, β' τ, ⟨vacEq_refl _, le_rfl⟩, ⟨vacEq_refl _, le_rfl⟩, by simp⟩
    · intro _ hxα
      have hint' : ∀ p q : ℝ, α τ ≤ p → p ≤ q → q ≤ β τ → ∀ i : Fin 2,
          ∫ x in p..q, W x τ i = ∫ x in p..q, V₀ i :=
        fun p q hp hpq hqb i ↦ hintR p q (max_le hp (hxα.trans hp)) hpq hqb i
      obtain ⟨rfl, rfl⟩ := isSWStrip_edges_eq_fn_of_integral hs hlt continuousOn_const hint'
      exact ⟨[], [], α' τ, β' τ, ⟨vacEq_refl _, le_rfl⟩, ⟨vacEq_refl _, le_rfl⟩, by simp⟩
    · intro hαx hxβ
      exfalso
      obtain ⟨W_ext, U, hU, hSW, _, _, _, _, htau⟩ := hs.has_ext
      obtain ⟨hsub_tau, hW_tau⟩ := htau hlt
      have hW_ext_cont : ContinuousOn (fun x ↦ W_ext x τ) (Icc (α τ) (β τ)) :=
        hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx ↦ hsub_tau x hx
      have hL_val : W_ext x₀ τ 0 = Vₗ 0 := by
        have h1 : ContinuousOn (fun y ↦ W_ext y τ 0) (Icc (α τ) x₀) :=
          ((continuous_apply 0).comp_continuousOn hW_ext_cont).mono (Icc_subset_Icc le_rfl hxβ.le)
        refine eq_of_continuousOn_integral_eq hαx h1 continuousOn_const ?_
          x₀ (right_mem_Icc.mpr hαx.le)
        intro p q hp hpq hqx
        have h_ae : ∀ᵐ y ∂volume, y ∈ uIoc p q → W_ext y τ 0 = W y τ 0 := by
          rw [uIoc_of_le hpq]
          filter_upwards [ae_ne_real_rates q] with y hyq hy_mem
          have hy_oo : y ∈ Ioo (α τ) (β τ) :=
            ⟨hp.trans_lt hy_mem.1, (lt_of_le_of_ne hy_mem.2 hyq).trans_le (hqx.trans hxβ.le)⟩
          exact congrArg (fun V ↦ V 0) (hW_tau y hy_oo).symm
        rw [intervalIntegral.integral_congr_ae h_ae]
        exact hintL p q hp hpq (le_min (hqx.trans hxβ.le) hqx) 0
      have hR_val : W_ext x₀ τ 0 = V₀ 0 := by
        have h1 : ContinuousOn (fun y ↦ W_ext y τ 0) (Icc x₀ (β τ)) :=
          ((continuous_apply 0).comp_continuousOn hW_ext_cont).mono (Icc_subset_Icc hαx.le le_rfl)
        refine eq_of_continuousOn_integral_eq hxβ h1 continuousOn_const ?_
          x₀ (left_mem_Icc.mpr hxβ.le)
        intro p q hxp hpq hqb
        have h_ae : ∀ᵐ y ∂volume, y ∈ uIoc p q → W_ext y τ 0 = W y τ 0 := by
          rw [uIoc_of_le hpq]
          filter_upwards [ae_ne_real_rates q] with y hyq hy_mem
          have hy_oo : y ∈ Ioo (α τ) (β τ) :=
            ⟨(hαx.le.trans hxp).trans_lt hy_mem.1, (lt_of_le_of_ne hy_mem.2 hyq).trans_le hqb⟩
          exact congrArg (fun V ↦ V 0) (hW_tau y hy_oo).symm
        rw [intervalIntegral.integral_congr_ae h_ae]
        exact hintR p q (max_le (hαx.le.trans hxp) hxp) hpq hqb 0
      linarith [hS1.2.1, hL_val, hR_val]
  | @deg α β α' β' A B segs heq hwave _ =>
    exact ⟨fun _ ↦ isDegenerateStripWave_vacChainValid hwave,
      fun hlt _ ↦ absurd heq hlt.ne, fun hlt _ ↦ absurd heq hlt.ne,
      fun h1 h2 ↦ absurd (heq ▸ (h1.trans h2)) (lt_irrefl _)⟩
  | @join α γ β α' γ' β' A B_L A_R B segs₁ iface segs₂ hc₁ hc₂ hif ih1 ih2 =>
    have hαγ : α τ ≤ γ τ := isSWChain_hle hc₁ τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩
    have hγβ : γ τ ≤ β τ := isSWChain_hle hc₂ τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩
    have ih1' := ih1 (fun p q hp hpq hq ↦ hintL p q hp hpq (hq.trans (min_le_min_right x₀ hγβ)))
      (fun p q hp hpq hq ↦ hintR p q hp hpq (hq.trans hγβ))
    have ih2' := ih2 (fun p q hp hpq hq ↦ hintL p q (hαγ.trans hp) hpq hq)
      (fun p q hp hpq hq ↦ hintR p q ((max_le_max_right x₀ hαγ).trans hp) hpq hq)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hαβ
      exact vacChainValid_append (ih1'.1 (le_antisymm hαγ (hγβ.trans hαβ.symm.le)))
        (ih2'.1 (le_antisymm hγβ (hαβ.symm.le.trans hαγ))) hif
    · intro hαβ hβx
      rcases eq_or_lt_of_le hαγ with hαγ_eq | hαγ_lt <;>
        rcases eq_or_lt_of_le hγβ with hγβ_eq | hγβ_lt
      · exfalso; linarith
      · obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ := ih2'.2.1 hγβ_lt hβx
        refine ⟨segs₁ ++ iface ++ s2L, s2R, hi2L, lo2R,
          vacChainValid_append (ih1'.1 hαγ_eq) hc2L hif, hc2R, ?_⟩
        simp only [List.append_assoc, chainShockProd_append] at hsum2 ⊢; linarith
      · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ := ih1'.2.1 hαγ_lt (hγβ.trans hβx)
        refine ⟨s1L, s1R ++ iface ++ segs₂, hi1L, lo1R, hc1L,
          vacChainValid_append hc1R (ih2'.1 hγβ_eq) hif, ?_⟩
        simp only [List.append_assoc, chainShockProd_append] at hsum1 ⊢; linarith
      · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ := ih1'.2.1 hαγ_lt (hγβ.trans hβx)
        obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ := ih2'.2.1 hγβ_lt hβx
        have hmid_zero := vacChainValid_collapse_same (b := b_bed) hg
          (vacChainValid_append hc1R hc2L hif) (vacEq_refl _)
        refine ⟨s1L, s2R, hi1L, lo2R, hc1L, hc2R, ?_⟩
        simp only [chainShockProd_append] at hsum1 hsum2 hmid_zero ⊢; linarith
    · intro hαβ hxα
      rcases eq_or_lt_of_le hαγ with hαγ_eq | hαγ_lt <;>
        rcases eq_or_lt_of_le hγβ with hγβ_eq | hγβ_lt
      · exfalso; linarith
      · obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ := ih2'.2.2.1 hγβ_lt (hxα.trans hαγ)
        refine ⟨segs₁ ++ iface ++ s2L, s2R, hi2L, lo2R,
          vacChainValid_append (ih1'.1 hαγ_eq) hc2L hif, hc2R, ?_⟩
        simp only [List.append_assoc, chainShockProd_append] at hsum2 ⊢; linarith
      · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ := ih1'.2.2.1 hαγ_lt hxα
        refine ⟨s1L, s1R ++ iface ++ segs₂, hi1L, lo1R, hc1L,
          vacChainValid_append hc1R (ih2'.1 hγβ_eq) hif, ?_⟩
        simp only [List.append_assoc, chainShockProd_append] at hsum1 ⊢; linarith
      · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ := ih1'.2.2.1 hαγ_lt hxα
        obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ := ih2'.2.2.1 hγβ_lt (hxα.trans hαγ)
        have hmid_zero := vacChainValid_collapse_same (b := b_bed) hg
          (vacChainValid_append hc1R hc2L hif) (vacEq_refl _)
        refine ⟨s1L, s2R, hi1L, lo2R, hc1L, hc2R, ?_⟩
        simp only [chainShockProd_append] at hsum1 hsum2 hmid_zero ⊢; linarith
    · intro hαx hxβ
      rcases lt_trichotomy (γ τ) x₀ with hγx | hγx | hxγ
      · obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ := ih2'.2.2.2 hγx hxβ
        rcases eq_or_lt_of_le hαγ with hαγ_eq | hαγ_lt
        · refine ⟨segs₁ ++ iface ++ s2L, s2R, hi2L, lo2R,
            vacChainValid_append (ih1'.1 hαγ_eq) hc2L hif, hc2R, ?_⟩
          simp only [List.append_assoc, chainShockProd_append] at hsum2 ⊢; linarith
        · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ := ih1'.2.1 hαγ_lt hγx.le
          have hmid_zero := vacChainValid_collapse_same (b := b_bed) hg
            (vacChainValid_append hc1R hc2L hif) (vacEq_refl _)
          refine ⟨s1L, s2R, hi1L, lo2R, hc1L, hc2R, ?_⟩
          simp only [chainShockProd_append] at hsum1 hsum2 hmid_zero ⊢; linarith
      · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ :=
          ih1'.2.1 (by rwa [hγx]) (by rw [hγx])
        obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ :=
          ih2'.2.2.1 (by rwa [hγx]) (by rw [hγx])
        have hmid := vacChainValid_append hc1R hc2L hif
        obtain ⟨c_mid, hc_mid, hsum_mid⟩ :=
          vacChainValid_to_chainValid (b := b_bed) hg hmid hS1.1 (Or.inl (hS1.1.trans hS1.2.1))
        have hshock_mid := chainValid_collapse_oneShock (b := b_bed) hg hS1 hc_mid
        rw [hsum_mid] at hshock_mid
        refine ⟨s1L, s2R, hi1L, lo2R, hc1L, hc2R, ?_⟩
        simp only [chainShockProd_append] at hsum1 hsum2 hshock_mid ⊢; linarith
      · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ := ih1'.2.2.2 hαx hxγ
        rcases eq_or_lt_of_le hγβ with hγβ_eq | hγβ_lt
        · refine ⟨s1L, s1R ++ iface ++ segs₂, hi1L, lo1R, hc1L,
            vacChainValid_append hc1R (ih2'.1 hγβ_eq) hif, ?_⟩
          simp only [List.append_assoc, chainShockProd_append] at hsum1 ⊢; linarith
        · obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ := ih2'.2.2.1 hγβ_lt hxγ.le
          have hmid_zero := vacChainValid_collapse_same (b := b_bed) hg
            (vacChainValid_append hc1R hc2L hif) (vacEq_refl _)
          refine ⟨s1L, s2R, hi1L, lo2R, hc1L, hc2R, ?_⟩
          simp only [chainShockProd_append] at hsum1 hsum2 hmid_zero ⊢; linarith

/-- Continuous extension of the right-going `1`-rarefaction-to-vacuum fan up to the vacuum
front `r₁ * τ`. -/
@[expose] def rightFanCont (g h₁ u₁ l₁ : ℝ) (V₁ : Fin 2 → ℝ) (τ x : ℝ) : Fin 2 → ℝ :=
  if x < l₁ * τ then V₁ else rarefactionOneFan g h₁ u₁ (x / τ)

theorem continuousOn_rightFanCont {g : ℝ} {V₁ : Fin 2 → ℝ} {τ : ℝ}
    (hg : 0 < g) (hh₁ : 0 < V₁ 0) (hτ : 0 < τ) (hl₁_nn : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0)) :
    let l₁ := V₁ 1 - Real.sqrt (g * V₁ 0)
    let r₁ := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
    ContinuousOn (rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ) (Icc 0 (r₁ * τ)) ∧
      rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ 0 = V₁ ∧
      rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ (r₁ * τ) = ![0, r₁] := by
  intro l₁ r₁
  have hcont_fan : Continuous (fun x ↦ rarefactionOneFan g (V₁ 0) (V₁ 1) (x / τ)) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · change Continuous (fun x ↦ rarefactionOneFan g (V₁ 0) (V₁ 1) (x / τ) 0)
      simp only [rarefactionOneFan_zero]; fun_prop
    · change Continuous (fun x ↦ rarefactionOneFan g (V₁ 0) (V₁ 1) (x / τ) 1)
      simp only [rarefactionOneFan_one]; fun_prop
  have hmatch : ∀ x ∈ Icc 0 (r₁ * τ), x = l₁ * τ →
      V₁ = rarefactionOneFan g (V₁ 0) (V₁ 1) (x / τ) := by
    rintro x _ rfl
    rw [mul_div_cancel_right₀ _ hτ.ne']
    have heq := rarefactionOneFan_left_eq hg hh₁.le (u₁ := V₁ 1)
    have hvec : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
    exact (heq.trans hvec).symm
  have hcont : ContinuousOn (rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ) (Icc 0 (r₁ * τ)) := by
    let G : ℝ → Fin 2 → ℝ := fun x ↦
      if x ∈ Iic (l₁ * τ) then V₁ else rarefactionOneFan g (V₁ 0) (V₁ 1) (x / τ)
    have hG : ContinuousOn G (Icc 0 (r₁ * τ)) := by
      refine ContinuousOn.if (fun x hx ↦ ?_) continuousOn_const hcont_fan.continuousOn
      change x ∈ Icc 0 (r₁ * τ) ∩ frontier (Iic (l₁ * τ)) at hx
      rw [frontier_Iic] at hx
      exact hmatch x hx.1 hx.2
    refine hG.congr fun x hx ↦ ?_
    dsimp [G, rightFanCont]
    rcases lt_trichotomy x (l₁ * τ) with hlt | heq | hgt
    · simp [hlt, hlt.le]
    · subst heq
      simp only [lt_self_iff_false, ↓reduceIte, mem_Iic, le_refl]
      exact (hmatch _ hx rfl).symm
    · simp [hgt.not_gt, hgt.not_ge]
  have h0_val : rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ 0 = V₁ := by
    dsimp [rightFanCont]
    rcases eq_or_lt_of_le hl₁_nn with hl0 | hl_pos
    · have h0 : l₁ * τ = 0 := by dsimp [l₁]; rw [← hl0, zero_mul]
      rw [h0]
      simp only [lt_irrefl, ↓reduceIte, zero_div]
      have heq := rarefactionOneFan_left_eq hg hh₁.le (u₁ := V₁ 1)
      have hvec : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
      rw [← hl0] at heq
      exact heq.trans hvec
    · have h0lt : 0 < l₁ * τ := mul_pos hl_pos hτ
      simp [h0lt]
  have hr_val : rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ (r₁ * τ) = ![0, r₁] := by
    have hlt : l₁ < r₁ := by
      have hsq : 0 < Real.sqrt (g * V₁ 0) := Real.sqrt_pos.mpr (mul_pos hg hh₁)
      dsimp [l₁, r₁]; linarith
    have hnot : ¬ r₁ * τ < l₁ * τ := not_lt_of_gt (mul_lt_mul_of_pos_right hlt hτ)
    simp only [rightFanCont, hnot, ↓reduceIte, mul_div_cancel_right₀ _ hτ.ne']
    exact rarefactionOneFan_right_eq g (V₁ 0) (V₁ 1)
  exact ⟨hcont, h0_val, hr_val⟩

theorem isSWChain_rightVac_collapse {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B V₁ : Fin 2 → ℝ} {segs : List WaveSeg}
    (hg : 0 < g) (hδ : 0 < δ) (hτ : 0 < τ) (hh₁ : 0 < V₁ 0)
    (hl₁_nn : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0))
    (hc : IsSWChain g b_bed τ δ W α β α' β' A B segs)
    (h0_le : 0 ≤ α τ)
    (hint : ∀ p q : ℝ, α τ ≤ p → p ≤ q → q ≤ β τ → ∀ i : Fin 2,
      ∫ x in p..q, W x τ i = ∫ x in p..q, rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x τ i) :
    let l₁ := V₁ 1 - Real.sqrt (g * V₁ 0)
    let r₁ := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
    let uL : ℝ → Fin 2 → ℝ := fun x ↦
      if x ≤ r₁ * τ then rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ x else ![0, 0]
    let uR : ℝ → Fin 2 → ℝ := fun x ↦
      if x < r₁ * τ then rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ x else ![0, 0]
    (α τ = β τ → VacChainValid g A B (α' τ) (β' τ) segs) ∧
    (α τ < β τ → ∃ sL sR hiL loR,
      VacChainValid g A (uR (α τ)) (α' τ) hiL sL ∧
      VacChainValid g (uL (β τ)) B loR (β' τ) sR ∧
      (segs.map (segEnergyProd g b_bed)).sum =
        (sL.map (segEnergyProd g b_bed)).sum + (sR.map (segEnergyProd g b_bed)).sum) := by
  intro l₁ r₁ uL uR
  obtain ⟨hcont_fan, _, hr_val⟩ := continuousOn_rightFanCont hg hh₁ hτ hl₁_nn
  have hr_pos : 0 < r₁ := by
    have hsq : 0 < Real.sqrt (g * V₁ 0) := Real.sqrt_pos.mpr (mul_pos hg hh₁)
    dsimp [l₁, r₁] at hl₁_nn ⊢; linarith
  have hfan_eq_rvp : ∀ x, x < r₁ * τ →
      rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x τ = rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ x := by
    intro x hx
    have hvec : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
    simp [rarefactionVacuumProfile_def, hτ.not_ge, hx, rightFanCont, l₁, r₁, hvec]
  have hvac_eq_rvp : ∀ x, r₁ * τ ≤ x →
      rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x τ = ![0, 0] := by
    intro x hx
    have h1 : ¬ x < (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * τ := hx.not_gt
    have hlt : l₁ ≤ r₁ := by
      have hsq : 0 ≤ Real.sqrt (g * V₁ 0) := Real.sqrt_nonneg _
      dsimp [l₁, r₁]; linarith
    have h2 : ¬ x < (V₁ 1 - Real.sqrt (g * V₁ 0)) * τ :=
      not_lt_of_ge ((mul_le_mul_of_nonneg_right hlt hτ.le).trans hx)
    simp [rarefactionVacuumProfile_def, hτ.not_ge, h1, h2]
  have hvac_lr : ∀ x, VacEq (uL x) (uR x) := by
    intro x
    rcases lt_trichotomy x (r₁ * τ) with hlt | rfl | hgt
    · exact Or.inl (by simp [uL, uR, hlt, hlt.le])
    · refine Or.inr ⟨?_, ?_⟩
      · have h0 : rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ (r₁ * τ) 0 = 0 := by rw [hr_val]; rfl
        simp [uL, h0]
      · simp [uR]
    · exact Or.inl (by simp [uL, uR, hgt.not_ge, hgt.not_gt])
  induction hc with
  | @nondeg α β α' β' A B hlt hs =>
    have hvac_eq_fn : ∀ p q, α τ ≤ p → p ≤ q → q ≤ β τ →
        (q ≤ r₁ * τ → ∀ i, ∫ x in p..q, W x τ i =
          ∫ x in p..q, rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ x i) ∧
        (r₁ * τ ≤ p → ∀ i, ∫ x in p..q, W x τ i = ∫ x in p..q, (![0, 0] : Fin 2 → ℝ) i) := by
      intro p q hp hpq hqb
      refine ⟨?_, ?_⟩
      · intro hqr i
        rw [hint p q hp hpq hqb i]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hpq]
        filter_upwards [ae_ne_real_rates (r₁ * τ)] with x hxr hx_mem
        rw [hfan_eq_rvp x (lt_of_le_of_ne (hx_mem.2.trans hqr) hxr)]
      · intro hrp i
        rw [hint p q hp hpq hqb i]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hpq]
        filter_upwards with x hx_mem
        rw [hvac_eq_rvp x (hrp.trans hx_mem.1.le)]
    refine ⟨fun heq ↦ absurd heq hlt.ne, fun _ ↦ ?_⟩
    by_cases hβr : β τ ≤ r₁ * τ
    · have hsub : Icc (α τ) (β τ) ⊆ Icc 0 (r₁ * τ) := Icc_subset_Icc h0_le hβr
      obtain ⟨hA_eq, hB_eq⟩ := isSWStrip_edges_eq_fn_of_integral hs hlt (hcont_fan.mono hsub)
        (fun p q hp hpq hqb i ↦ (hvac_eq_fn p q hp hpq hqb).1 (hqb.trans hβr) i)
      have hα_lt : α τ < r₁ * τ := hlt.trans_le hβr
      refine ⟨[], [], α' τ, β' τ,
        ⟨Or.inl (by simp [uR, hα_lt, hA_eq, l₁]), le_rfl⟩,
        ⟨Or.inl (by simp [uL, hβr, hB_eq, l₁]), le_rfl⟩, by simp⟩
    · have hrβ : r₁ * τ < β τ := lt_of_not_ge hβr
      by_cases hrα : r₁ * τ ≤ α τ
      · obtain ⟨rfl, rfl⟩ := isSWStrip_edges_eq_fn_of_integral hs hlt continuousOn_const
          (fun p q hp hpq hqb i ↦ (hvac_eq_fn p q hp hpq hqb).2 (hrα.trans hp) i)
        have hα_not : ¬ α τ < r₁ * τ := hrα.not_gt
        have hβ_not : ¬ β τ ≤ r₁ * τ := hrβ.not_ge
        refine ⟨[], [], α' τ, β' τ, ⟨Or.inl (by simp [uR, hα_not]), le_rfl⟩,
          ⟨Or.inl (by simp [uL, hβ_not]), le_rfl⟩, by simp⟩
      · exfalso
        have hαr : α τ < r₁ * τ := lt_of_not_ge hrα
        obtain ⟨W_ext, _, _, hSW, _, _, _, _, htau⟩ := hs.has_ext
        obtain ⟨hsub_tau, hW_tau⟩ := htau hlt
        have hW_ext_cont : ContinuousOn (fun x ↦ W_ext x τ) (Icc (α τ) (β τ)) :=
          hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            fun x hx ↦ hsub_tau x hx
        have hL_val : W_ext (r₁ * τ) τ 1 = r₁ := by
          have h1 : ContinuousOn (fun y ↦ W_ext y τ 1) (Icc (α τ) (r₁ * τ)) :=
            ((continuous_apply 1).comp_continuousOn hW_ext_cont).mono (Icc_subset_Icc le_rfl hrβ.le)
          have h2 : ContinuousOn (fun y ↦ rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ y 1)
              (Icc (α τ) (r₁ * τ)) :=
            ((continuous_apply 1).comp_continuousOn hcont_fan).mono (Icc_subset_Icc h0_le le_rfl)
          have hres := eq_of_continuousOn_integral_eq hαr h1 h2 (fun p q hp hpq hqr ↦ ?_)
            (r₁ * τ) (right_mem_Icc.mpr hαr.le)
          · have hr1 : rightFanCont g (V₁ 0) (V₁ 1) l₁ V₁ τ (r₁ * τ) 1 = r₁ := by
              rw [hr_val]; rfl
            exact hres.trans hr1
          have h_ae : ∀ᵐ y ∂volume, y ∈ uIoc p q → W_ext y τ 1 = W y τ 1 := by
            rw [uIoc_of_le hpq]
            filter_upwards [ae_ne_real_rates q] with y hyq hy_mem
            have hy_oo : y ∈ Ioo (α τ) (β τ) :=
              ⟨hp.trans_lt hy_mem.1, (lt_of_le_of_ne hy_mem.2 hyq).trans_le (hqr.trans hrβ.le)⟩
            exact congrArg (fun V ↦ V 1) (hW_tau y hy_oo).symm
          rw [intervalIntegral.integral_congr_ae h_ae]
          exact (hvac_eq_fn p q hp hpq (hqr.trans hrβ.le)).1 hqr 1
        have hR_val : W_ext (r₁ * τ) τ 1 = 0 := by
          have h1 : ContinuousOn (fun y ↦ W_ext y τ 1) (Icc (r₁ * τ) (β τ)) :=
            ((continuous_apply 1).comp_continuousOn hW_ext_cont).mono (Icc_subset_Icc hαr.le le_rfl)
          have hres := eq_of_continuousOn_integral_eq hrβ h1 (continuousOn_const (c := (0 : ℝ)))
            (fun p q hrp hpq hqb ↦ ?_) (r₁ * τ) (left_mem_Icc.mpr hrβ.le)
          · exact hres
          have h_ae : ∀ᵐ y ∂volume, y ∈ uIoc p q → W_ext y τ 1 = W y τ 1 := by
            rw [uIoc_of_le hpq]
            filter_upwards [ae_ne_real_rates q] with y hyq hy_mem
            have hy_oo : y ∈ Ioo (α τ) (β τ) :=
              ⟨(hαr.le.trans hrp).trans_lt hy_mem.1, (lt_of_le_of_ne hy_mem.2 hyq).trans_le hqb⟩
            exact congrArg (fun V ↦ V 1) (hW_tau y hy_oo).symm
          rw [intervalIntegral.integral_congr_ae h_ae]
          exact (hvac_eq_fn p q (hαr.le.trans hrp) hpq hqb).2 hrp 1
        linarith
  | @deg α β α' β' A B segs heq hwave _ =>
    exact ⟨fun _ ↦ isDegenerateStripWave_vacChainValid hwave, fun hlt ↦ absurd heq hlt.ne⟩
  | @join α γ β α' γ' β' A B_L A_R B segs₁ iface segs₂ hc₁ hc₂ hif ih1 ih2 =>
    have hαγ : α τ ≤ γ τ := isSWChain_hle hc₁ τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩
    have hγβ : γ τ ≤ β τ := isSWChain_hle hc₂ τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩
    have ih1' := ih1 h0_le fun p q hp hpq hq ↦ hint p q hp hpq (hq.trans hγβ)
    have ih2' := ih2 (h0_le.trans hαγ) fun p q hp hpq hq ↦ hint p q (hαγ.trans hp) hpq hq
    refine ⟨?_, ?_⟩
    · intro hαβ
      exact vacChainValid_append (ih1'.1 (le_antisymm hαγ (hγβ.trans hαβ.symm.le)))
        (ih2'.1 (le_antisymm hγβ (hαβ.symm.le.trans hαγ))) hif
    · intro hαβ
      rcases eq_or_lt_of_le hαγ with hαγ_eq | hαγ_lt <;>
        rcases eq_or_lt_of_le hγβ with hγβ_eq | hγβ_lt
      · exfalso; linarith
      · obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ := ih2'.2 hγβ_lt
        rw [← hαγ_eq] at hc2L
        refine ⟨segs₁ ++ iface ++ s2L, s2R, hi2L, lo2R,
          vacChainValid_append (ih1'.1 hαγ_eq) hc2L hif, hc2R, ?_⟩
        simp only [List.append_assoc, chainShockProd_append] at hsum2 ⊢; linarith
      · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ := ih1'.2 hαγ_lt
        rw [hγβ_eq] at hc1R
        refine ⟨s1L, s1R ++ iface ++ segs₂, hi1L, lo1R, hc1L,
          vacChainValid_append hc1R (ih2'.1 hγβ_eq) hif, ?_⟩
        simp only [List.append_assoc, chainShockProd_append] at hsum1 ⊢; linarith
      · obtain ⟨s1L, s1R, hi1L, lo1R, hc1L, hc1R, hsum1⟩ := ih1'.2 hαγ_lt
        obtain ⟨s2L, s2R, hi2L, lo2R, hc2L, hc2R, hsum2⟩ := ih2'.2 hγβ_lt
        have hmid_zero := vacChainValid_collapse_same (b := b_bed) hg
          (vacChainValid_append hc1R hc2L hif) (hvac_lr (γ τ))
        refine ⟨s1L, s2R, hi1L, lo2R, hc1L, hc2R, ?_⟩
        simp only [chainShockProd_append] at hsum1 hsum2 hmid_zero ⊢; linarith

end ChainCollapse

/-! ### 3. Forward energy-rate reduction at `τ = 0` -/

section ZeroRateReduction

theorem bedStep_integral_split {g b_lo b_hi L t : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hL : 0 < L)
    (hiL : IntervalIntegrable (fun x ↦ swEnergy g b_lo (W x t)) volume (-L) 0)
    (hiR : IntervalIntegrable (fun x ↦ swEnergy g b_hi (W x t)) volume 0 L) :
    intervalTotalEnergy g (bedStep b_lo b_hi) W L t =
      (∫ x in (-L)..0, swEnergy g b_lo (W x t)) + (∫ x in (0 : ℝ)..L, swEnergy g b_hi (W x t)) := by
  have h1_ae : ∀ᵐ x ∂volume, x ∈ uIoc (-L) 0 →
      swEnergy g (bedStep b_lo b_hi x) (W x t) = swEnergy g b_lo (W x t) := by
    rw [uIoc_of_le (by linarith : -L ≤ 0)]
    filter_upwards [ae_ne_real_rates 0] with x hx0 hx_mem
    have hlt : x < 0 := lt_of_le_of_ne hx_mem.2 hx0
    simp [hlt]
  have h2_ae : ∀ᵐ x ∂volume, x ∈ uIoc 0 L →
      swEnergy g (bedStep b_lo b_hi x) (W x t) = swEnergy g b_hi (W x t) := by
    rw [uIoc_of_le hL.le]
    filter_upwards with x hx_mem
    have hnot : ¬ x < 0 := not_lt_of_gt hx_mem.1
    simp [hnot]
  have hiL' : IntervalIntegrable (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (W x t)) volume (-L) 0 :=
    hiL.congr_ae (((ae_restrict_iff' measurableSet_uIoc).mpr h1_ae).mono fun _ h ↦ h.symm)
  have hiR' : IntervalIntegrable (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (W x t)) volume 0 L :=
    hiR.congr_ae (((ae_restrict_iff' measurableSet_uIoc).mpr h2_ae).mono fun _ h ↦ h.symm)
  rw [intervalTotalEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals hiL' hiR',
    intervalIntegral.integral_congr_ae h1_ae, intervalIntegral.integral_congr_ae h2_ae]

theorem shockProd_any_bed {g b_bed b_lo : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hS1 : IsOneShock g Vₗ V₀) :
    -oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * (swEnergy g b_bed V₀ - swEnergy g b_bed Vₗ) +
        (swLitEnergyFlux g b_bed V₀ - swLitEnergyFlux g b_bed Vₗ) =
      -oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * (swEnergy g b_lo V₀ - swEnergy g b_lo Vₗ) +
        (swLitEnergyFlux g b_lo V₀ - swLitEnergyFlux g b_lo Vₗ) := by
  have hmass : -oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * (V₀ 0 - Vₗ 0) +
      (V₀ 0 * V₀ 1 - Vₗ 0 * Vₗ 1) = 0 := by
    have h1 : V₀ 1 = oneShockVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) := hS1.2.2
    rw [h1, oneShockSpeed_def, oneShockVelocity_def]
    have hhₗ : 0 < Vₗ 0 := hS1.1
    have hh₀ : 0 < V₀ 0 := hS1.1.trans hS1.2.1
    set K := Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vₗ 0))
    set S := Real.sqrt (g * (V₀ 0 + Vₗ 0) * V₀ 0 / (2 * Vₗ 0))
    have hS : S = K * V₀ 0 := by
      have hmul : g * (V₀ 0 + Vₗ 0) * V₀ 0 / (2 * Vₗ 0) =
          g / 2 * (1 / V₀ 0 + 1 / Vₗ 0) * V₀ 0 ^ 2 := by
        field_simp [hhₗ.ne', hh₀.ne']; ring
      have hrad : 0 ≤ g / 2 * (1 / V₀ 0 + 1 / Vₗ 0) := by positivity
      rw [show S = Real.sqrt (g * (V₀ 0 + Vₗ 0) * V₀ 0 / (2 * Vₗ 0)) from rfl, hmul,
        Real.sqrt_mul hrad, Real.sqrt_sq hh₀.le]
    rw [hS]
    ring
  have hdiff : (-oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) *
          (swEnergy g b_bed V₀ - swEnergy g b_bed Vₗ) +
        (swLitEnergyFlux g b_bed V₀ - swLitEnergyFlux g b_bed Vₗ)) -
      (-oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * (swEnergy g b_lo V₀ - swEnergy g b_lo Vₗ) +
        (swLitEnergyFlux g b_lo V₀ - swLitEnergyFlux g b_lo Vₗ)) =
      (b_bed - b_lo) * (-oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * (V₀ 0 - Vₗ 0) +
        (V₀ 0 * V₀ 1 - Vₗ 0 * Vₗ 1)) := by
    simp only [swEnergy_def, swLitEnergyFlux_def, swEnergyFlux_def]; ring
  rw [hmass, mul_zero, sub_eq_zero] at hdiff
  exact hdiff

/-- At `τ = 0`, any piecewise-smooth PDE solution `W` in `IsWeakDamSolutionCadlag g b₀ b₁ T Vₗ`
induces an admissible dam-break connection `(V₀', V₁')` from `Vₗ` whose forward time derivative of
`intervalTotalEnergy` at `t = 0` equals the exact Riemann wave-fan energy rate. -/
theorem damConnection_and_rate_of_weakDamSolutionCadlag_zero
    {g b₀ b₁ b_lo b_hi T L dW : ℝ} {Vₗ : Fin 2 → ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1) (hL : 0 < L)
    (hweak : IsWeakDamSolutionCadlag g b₀ b₁ T Vₗ W)
    (hdW : HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) W L t) dW (Ici 0) 0) :
    ∃ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ Vₗ V₀' V₁' ∧
      ((V₀' = Vₗ ∧ dW = swLitEnergyFlux g b_hi V₁') ∨
       (IsOneShock g Vₗ V₀' ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀' 0) ≤ 0 ∧
         dW = leftShockEnergyProd g b_lo (Vₗ 0) (Vₗ 1) (V₀' 0) +
           swLitEnergyFlux g b_hi V₁') ∨
       (IsOneRarefaction g Vₗ V₀' ∧ PDE.ShallowWater.swEigenvalues g V₀' 0 ≤ 0 ∧
         dW = swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo V₀' +
           swLitEnergyFlux g b_hi V₁')) := by
  obtain ⟨V₀_init, V₁_init, hh₀_pos, hh₁_nn, hSW_init, hadm_init, hinit_chain⟩ := hweak.init_chain
  obtain ⟨δ, hδ, _, segs_L, segs_R, hc_L, hc_R⟩ := hinit_chain L hL
  have hderiv_L := isSWChain_hasDerivWithinAt_any_bed (b' := b_lo) hg hδ hc_L
  have hderiv_R := isSWChain_hasDerivWithinAt_any_bed (b' := b_hi) hg hδ hc_R
  have hderiv_sum := hderiv_L.add hderiv_R
  have hev : (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) W L t) =ᶠ[𝓝[≥] 0]
      fun t ↦ (∫ x in (-L)..0, swEnergy g b_lo (W x t)) +
        (∫ x in (0 : ℝ)..L, swEnergy g b_hi (W x t)) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right 0 hδ)] with t ht_lt ht_ge
    have ht_mem : t ∈ Ico 0 (0 + δ) := ⟨ht_ge, ht_lt⟩
    exact bedStep_integral_split hL
      (isSWChain_intervalIntegrable_any_bed hc_L t ht_mem)
      (isSWChain_intervalIntegrable_any_bed hc_R t ht_mem)
  have hd_eq : dW =
      (swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo V₀_init +
        (segs_L.map (segEnergyProd g b₀)).sum) +
      (swLitEnergyFlux g b_hi V₁_init + (segs_R.map (segEnergyProd g b₁)).sum) := by
    have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdW
      (hderiv_sum.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin le_rfl))
    have h0vac : swLitEnergyFlux g b_hi ![0, 0] = 0 := swLitEnergyFlux_zero_depth g b_hi 0
    simpa [h0vac] using heq
  have hint_L : ∀ p q : ℝ, -L ≤ p → p ≤ q → q ≤ 0 → ∀ i : Fin 2,
      ∫ x in p..q, W x 0 i = ∫ _ in p..q, Vₗ i := by
    intro p q _ hpq hq0 i
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hpq]
    filter_upwards [ae_ne_real_rates 0] with x hx0 hx_mem
    have hlt0 : x < 0 := lt_of_le_of_ne (hx_mem.2.trans hq0) hx0
    simp [hweak.init x 0 le_rfl, hlt0]
  have hint_R : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ L → ∀ i : Fin 2,
      ∫ x in p..q, W x 0 i = ∫ _ in p..q, (![0, 0] : Fin 2 → ℝ) i := by
    intro p q hp hpq _ i
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hpq]
    filter_upwards with x hx_mem
    have hnot : ¬ x < 0 := not_lt_of_gt (hp.trans_lt hx_mem.1)
    simp [hweak.init x 0 le_rfl, hnot]
  obtain ⟨sLL, sLR, _, _, hcLL, hcLR, hsumL⟩ :=
    (isSWChain_const_collapse hg hδ hc_L hint_L).2 (by linarith)
  obtain ⟨sRL, sRR, _, _, hcRL, hcRR, hsumR⟩ :=
    (isSWChain_const_collapse hg hδ hc_R hint_R).2 hL
  have hsumLL_0 : (sLL.map (segEnergyProd g b₀)).sum = 0 :=
    vacChainValid_collapse_same hg hcLL (vacEq_refl Vₗ)
  have hsumRR_0 : (sRR.map (segEnergyProd g b₁)).sum = 0 :=
    vacChainValid_collapse_same hg hcRR (vacEq_refl ![0, 0])
  obtain ⟨cL, hcL_chain, hsum_cL⟩ :=
    vacChainValid_to_chainValid (b := b₀) hg hcLR hhₗ (Or.inl hh₀_pos)
  let V₁' : Fin 2 → ℝ := if V₁_init 0 = 0 then ![0, 0] else V₁_init
  have hvac_R : IsRightVacuumConnection g V₁' ∧ (segs_R.map (segEnergyProd g b₁)).sum = 0 := by
    rcases eq_or_lt_of_le hh₁_nn with hh1_0 | hh1_pos
    · have hV1_eq : V₁' = ![0, 0] := by simp [V₁', hh1_0.symm]
      have hsumRL_0 : (sRL.map (segEnergyProd g b₁)).sum = 0 :=
        (vacChainValid_zero_depth hcRL hh1_0.symm).2
      rw [hsumRL_0, hsumRR_0, add_zero] at hsumR
      exact ⟨Or.inl hV1_eq, hsumR⟩
    · have hV1_eq : V₁' = V₁_init := by simp [V₁', hh1_pos.ne']
      obtain ⟨cR, hcR_chain, hsum_cR⟩ :=
        vacChainValid_to_chainValid (b := b₁) hg hcRL hh1_pos (Or.inr rfl)
      obtain ⟨hvac_c, hsum_cR0⟩ := chainValid_collapse_right_vac (b := b₁) hg hcR_chain
      rw [← hsum_cR, hsum_cR0, hsumRR_0, add_zero] at hsumR
      exact ⟨by rwa [hV1_eq], hsumR⟩
  have hV1'_vacEq : VacEq V₁_init V₁' := by
    by_cases h0 : V₁_init 0 = 0
    · exact Or.inr ⟨h0, by simp [V₁', h0]⟩
    · exact Or.inl (by simp [V₁', h0])
  have hSW' : ∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀_init V₁' χ := by
    obtain ⟨χ, hχ0, hmass, hmom⟩ := hSW_init
    rcases hV1'_vacEq with h_eq | ⟨h0, _⟩
    · exact ⟨χ, hχ0, by rwa [← h_eq], by rwa [← h_eq]⟩
    · have hV1'_0 : V₁' = ![0, 0] := by simp [V₁', h0]
      rw [hV1'_0]
      exact ⟨χ, hχ0, by simpa [h0] using hmass, by simpa [h0] using hmom⟩
  have hadm' : IsJumpEntropyAdmissible b₀ b₁ V₀_init V₁' := by
    rcases hV1'_vacEq with h_eq | ⟨h0, _⟩
    · rwa [← h_eq]
    · simp only [isJumpEntropyAdmissible_iff] at hadm_init ⊢
      have h0' : V₁' 0 = 0 := by simp [V₁', h0]
      linarith
  have hu₀_nn : 0 ≤ V₀_init 1 := by
    by_contra hneg
    have hlt0 : V₀_init 1 < 0 := lt_of_not_ge hneg
    obtain ⟨_, _, hmass, _⟩ := hSW'
    have hprod_neg : V₁' 0 * V₁' 1 < 0 := by
      rw [hmass]
      exact mul_neg_of_pos_of_neg hh₀_pos hlt0
    rcases hvac_R.1 with h0 | ⟨hh1, hu1, _⟩
    · simp [h0] at hprod_neg
    · linarith [mul_pos hh1 hu1]
  obtain ⟨hleft_pat, hleft_cases⟩ :=
    chainValid_collapse_left (b := b₀) hg hu₀_nn hh₀_pos hcL_chain
  have _hb_unused := hb
  have _huₗ_unused := huₗ
  have hconn : IsDamConnection g b₀ b₁ Vₗ V₀_init V₁' :=
    ⟨hleft_pat, hSW', hadm', hvac_R.1⟩
  have hflux_eq : swLitEnergyFlux g b_hi V₁_init = swLitEnergyFlux g b_hi V₁' :=
    swLitEnergyFlux_eq_of_vacEq g b_hi hV1'_vacEq
  rw [hsumLL_0, zero_add, ← hsum_cL] at hsumL
  rw [hsumL, hvac_R.2, add_zero, hflux_eq] at hd_eq
  refine ⟨V₀_init, V₁', hconn, ?_⟩
  rcases hleft_cases with ⟨rfl, hcL_0⟩ | ⟨hS1, hc1_le, hcL_S1⟩ | ⟨hR1, hlam_le, hcL_R1⟩
  · left
    rw [hcL_0, add_zero, sub_self, zero_add] at hd_eq
    exact ⟨rfl, hd_eq⟩
  · right; left
    rw [hcL_S1, shockProd_any_bed hg (b_lo := b_lo) hS1] at hd_eq
    have hrate_eq : swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo V₀_init +
        (-oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀_init 0) *
          (swEnergy g b_lo V₀_init - swEnergy g b_lo Vₗ) +
          (swLitEnergyFlux g b_lo V₀_init - swLitEnergyFlux g b_lo Vₗ)) =
        leftShockEnergyProd g b_lo (Vₗ 0) (Vₗ 1) (V₀_init 0) := by
      rw [leftShockEnergyProd_def, ← hS1.2.2]
      have hvec : ![Vₗ 0, Vₗ 1] = Vₗ := by ext i; fin_cases i <;> rfl
      have hvec0 : ![V₀_init 0, V₀_init 1] = V₀_init := by ext i; fin_cases i <;> rfl
      rw [hvec, hvec0]
      ring
    rw [hrate_eq] at hd_eq
    exact ⟨hS1, hc1_le, hd_eq⟩
  · right; right
    rw [hcL_R1, add_zero] at hd_eq
    exact ⟨hR1, hlam_le, hd_eq⟩

/-- At `τ = 0`, any piecewise-smooth PDE solution `W` in `IsWeakDamSolution g b₀ b₁ T Vₗ` induces
an admissible dam-break connection `(V₀', V₁')` from `Vₗ` whose forward time derivative of
`intervalTotalEnergy` at `t = 0` equals the exact Riemann wave-fan energy rate. -/
theorem damConnection_and_rate_of_weakDamSolution_zero
    {g b₀ b₁ b_lo b_hi T L dW : ℝ} {Vₗ : Fin 2 → ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1) (hL : 0 < L)
    (hweak : IsWeakDamSolution g b₀ b₁ T Vₗ W)
    (hdW : HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) W L t) dW (Ici 0) 0) :
    ∃ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ Vₗ V₀' V₁' ∧
      ((V₀' = Vₗ ∧ dW = swLitEnergyFlux g b_hi V₁') ∨
       (IsOneShock g Vₗ V₀' ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀' 0) ≤ 0 ∧
         dW = leftShockEnergyProd g b_lo (Vₗ 0) (Vₗ 1) (V₀' 0) +
           swLitEnergyFlux g b_hi V₁') ∨
       (IsOneRarefaction g Vₗ V₀' ∧ PDE.ShallowWater.swEigenvalues g V₀' 0 ≤ 0 ∧
         dW = swLitEnergyFlux g b_lo Vₗ - swLitEnergyFlux g b_lo V₀' +
           swLitEnergyFlux g b_hi V₁')) :=
  damConnection_and_rate_of_weakDamSolutionCadlag_zero hg hb hhₗ huₗ hL
    (isWeakDamSolutionCadlag_of_isWeakDamSolution hweak) hdW

end ZeroRateReduction

end Papers.arxiv_2502_08329


