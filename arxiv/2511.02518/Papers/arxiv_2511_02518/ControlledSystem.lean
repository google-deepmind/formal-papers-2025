module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.ControlledMeasurability

/-!
# Non-Oracle Controlled Market System Interface and Derived Regularity

Formalization of the non-oracle controlled market system `IsControlledMarketSystem` connecting
the coupled underlying trajectories (`IsControlledStateTrajectory`, Equations (2.6)–(2.8)), option
counting intensities, repaired Lemma 2.2 post-jump invariants (`IsPostJumpAnchorInvariant`), and
Borel model regularity (`lamB, lamA, g, h, φ`) from Paulin Aubert, Etienne Chevalier, and Vathana
Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §§2.1–2.3 & Appendix A.2).

## Main declarations

- **Option-flow integrability & non-oracle controlled system**:
  `IsOptionFlowIntegrable`, `isOptionFlowIntegrable_def`, `isOptionFlowIntegrable_iff`,
  `IsControlledMarketSystem`.
- **Derived regularity & impulse-cash integrability**:
  `IsControlledMarketSystem.quotes_nonneg`, `IsControlledMarketSystem.ps_left_limit`,
  `IsControlledMarketSystem.preJump_quotes_nonneg`,
  `IsControlledMarketSystem.state_domainValid`,
  `IsControlledMarketSystem.joint_measurable`,
  `IsControlledMarketSystem.optIntensity_prod_measurable`,
  `IsControlledMarketSystem.underlyingImpulseCash_integrable`.

## Source correspondence

- `\label{LEM:market_making_positivity_quotes}` (`main.tex` lines 418–467):
  `IsControlledMarketSystem.quotes_nonneg`, `.preJump_quotes_nonneg`, `.state_domainValid`.
- `\label{PROP:reduction_by_cash_additivity}` (`main.tex` lines 514–532):
  `IsOptionFlowIntegrable`, `.optIntensity_prod_measurable`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section ControlledSystem

/-- Option-market flow integrability (`main.tex` §2.3.3 Prop. 2.1): pathwise `Ioc t T`
integrability and `μ`-integrability of the ask and bid option arrival reward flows
`u ↦ γ.alpha u ω * lamA u ...` and `u ↦ γ.beta u ω * lamB u ...`. -/
@[expose]
def IsOptionFlowIntegrable {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (E : ℝ → Ω → MarketState) (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) : Prop :=
  (∀ᵐ ω ∂μ, IntegrableOn
    (fun u ↦ γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω)) (Ioc t T)) ∧
  (∀ᵐ ω ∂μ, IntegrableOn
    (fun u ↦ γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω)) (Ioc t T)) ∧
  Integrable
    (fun ω ↦ ∫ u in Ioc t T, γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω)) μ ∧
  Integrable
    (fun ω ↦ ∫ u in Ioc t T, γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω)) μ

/-- Definitional unfolding of `IsOptionFlowIntegrable`. -/
theorem isOptionFlowIntegrable_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (E : ℝ → Ω → MarketState) (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) :
    IsOptionFlowIntegrable μ lamB lamA E γ t T =
      ((∀ᵐ ω ∂μ, IntegrableOn
        (fun u ↦ γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω)) (Ioc t T)) ∧
      (∀ᵐ ω ∂μ, IntegrableOn
        (fun u ↦ γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω)) (Ioc t T)) ∧
      Integrable
        (fun ω ↦ ∫ u in Ioc t T, γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω)) μ ∧
      Integrable
        (fun ω ↦ ∫ u in Ioc t T, γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω)) μ) :=
  rfl

/-- Characterization of `IsOptionFlowIntegrable`. -/
@[simp, grind =]
theorem isOptionFlowIntegrable_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
    {E : ℝ → Ω → MarketState} {γ : OptionUnderlyingStrategy Ω} {t T : ℝ} :
    IsOptionFlowIntegrable μ lamB lamA E γ t T ↔
      (∀ᵐ ω ∂μ, IntegrableOn
        (fun u ↦ γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω)) (Ioc t T)) ∧
      (∀ᵐ ω ∂μ, IntegrableOn
        (fun u ↦ γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω)) (Ioc t T)) ∧
      Integrable
        (fun ω ↦ ∫ u in Ioc t T, γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω)) μ ∧
      Integrable
        (fun ω ↦ ∫ u in Ioc t T, γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω)) μ :=
  Iff.rfl

/-- Non-oracle controlled market system connecting a strategy `γ` to its coupled underlying
trajectory `(P γ, D γ, S γ, lamMinus γ, lamPlus γ)` solving Equations (2.6)–(2.8) on `[0, T]`,
repaired Lemma 2.2 post-jump invariant `IsPostJumpAnchorInvariant`, option counting processes
`(Nb γ, Na γ)` with jump sequences `(τb γ, τa γ)`, and standard Borel regularity of `(φ, lamB,
lamA, g, h)` (`main.tex` §§2.1–2.3 & Appendix A.2). -/
structure IsControlledMarketSystem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ mΩ) (μ : Measure Ω)
    (fB fA φ : ℝ → ℝ) (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ)
    (θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q : ℝ) (i : ℤ) (e : MarketState)
    (P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) : Prop where
  /-- Coupled underlying state trajectory solving Equations (2.6)–(2.8) on `[0, T]`. -/
  state_traj : IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
    UB UA r ρ δ η T e (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) (NMinus γ) (NPlus γ)
    (τMinus γ) (τPlus γ) (markMinus γ) (markPlus γ) γ
  /-- Repaired Lemma 2.2 post-jump anchor invariant `0 ≤ B_{t₀}, D_{t₀} ≤ B_{t₀}, δ ≤ S_{t₀}`. -/
  anchor_inv : IsPostJumpAnchorInvariant r ρ δ T (P γ) (D γ) (S γ)
  /-- Bid-side option arrival stochastic intensity. -/
  int_opt_bid : IsStochasticIntensity ℱ μ (Nb γ)
    (fun u ω ↦ lamB u (γ.alpha u ω) (γ.beta u ω)
      (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω))
  /-- Ask-side option arrival stochastic intensity. -/
  int_opt_ask : IsStochasticIntensity ℱ μ (Na γ)
    (fun u ω ↦ lamA u (γ.alpha u ω) (γ.beta u ω)
      (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω))
  /-- Orderly bid-option jump epochs. -/
  orderly_opt_bid : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τb γ n ω)
  /-- Positive first bid-option jump. -/
  pos_opt_bid : ∀ ω, 0 < τb γ 0 ω
  /-- Counting representation of `Nb γ`. -/
  count_opt_bid : ∀ s ≥ 0, ∀ ω, Nb γ s ω = seqCountingProcess (τb γ) s ω
  /-- Orderly ask-option jump epochs. -/
  orderly_opt_ask : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τa γ n ω)
  /-- Positive first ask-option jump. -/
  pos_opt_ask : ∀ ω, 0 < τa γ 0 ω
  /-- Counting representation of `Na γ`. -/
  count_opt_ask : ∀ s ≥ 0, ∀ ω, Na γ s ω = seqCountingProcess (τa γ) s ω
  /-- Borel measurability of option payoff `φ`. -/
  phi_measurable : Measurable φ
  /-- Joint Borel measurability of bid option intensity `(u, α, β, E) ↦ lamB u α β E`. -/
  lamB_measurable : Measurable (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
    lamB z.1 z.2.1 z.2.2.1
      ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩)
  /-- Joint Borel measurability of ask option intensity `(u, α, β, E) ↦ lamA u α β E`. -/
  lamA_measurable : Measurable (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
    lamA z.1 z.2.1 z.2.2.1
      ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩)
  /-- Joint Borel measurability of hedging penalty `(u, q, i, E) ↦ g u q i E`. -/
  g_measurable : Measurable (fun z : ℝ × ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
    g z.1 z.2.1 z.2.2.1
      ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩)
  /-- Joint Borel measurability of incentive penalty `(u, q, i, E) ↦ h u q i E`. -/
  h_measurable : Measurable (fun z : ℝ × ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
    h z.1 z.2.1 z.2.2.1
      ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩)

section DerivedControlledSystem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
  {fB fA φ : ℝ → ℝ} {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
  {g h : ℝ → ℝ → ℤ → MarketState → ℝ}
  {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q : ℝ} {i : ℤ} {e : MarketState}
  {P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ}
  {τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ}
  {γ : OptionUnderlyingStrategy Ω}

/-- Derived pointwise bid and ask quote non-negativity on `[0, T]` (`Lemma 2.2` repaired). -/
theorem IsControlledMarketSystem.quotes_nonneg
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) {u : ℝ} (hu : u ∈ Icc 0 T) (ω : Ω) :
    0 ≤ bestBid (P γ u ω) (S γ u ω) ∧ 0 ≤ bestAsk (P γ u ω) (S γ u ω) :=
  hsys.anchor_inv.quotes_nonneg hr hρ hδ hu ω

/-- Existence of left limits of `(P γ · ω, S γ · ω)` at every positive time `u > 0`
derived from `coupledState_spec`. -/
theorem IsControlledMarketSystem.ps_left_limit
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (ω : Ω) {u : ℝ} (hu : 0 < u) :
    (∃ y, Tendsto (fun v ↦ P γ v ω) (𝓝[<] u) (𝓝 y)) ∧
    (∃ y, Tendsto (fun v ↦ S γ v ω) (𝓝[<] u) (𝓝 y)) := by
  have h_spec := coupledState_spec (r := r) (ρ := ρ) (markMinus := markMinus γ)
    (markPlus := markPlus γ) hsys.state_traj.hbook hsys.state_traj.hη
    hsys.state_traj.spread_init hsys.state_traj.orderly_minus hsys.state_traj.orderly_plus
    hsys.state_traj.h_stM hsys.state_traj.h_stP
  have hlim := h_spec.2.1 ω u hu
  have hP_eq : (fun v ↦ P γ v ω) = fun v ↦
      coupledStateP fB fA r ρ δ η T e (τMinus γ) (τPlus γ) (markMinus γ) (markPlus γ) γ
        (fun ω' ↦ (hsys.state_traj.orderly_minus ω').exists_forall_gt T)
        (fun ω' ↦ (hsys.state_traj.orderly_plus ω').exists_forall_gt T)
        hsys.state_traj.h_stM hsys.state_traj.h_stP v ω :=
    funext fun v ↦ congrFun (congrFun hsys.state_traj.P_eq v) ω
  have hS_eq : (fun v ↦ S γ v ω) = fun v ↦
      coupledStateS fB fA r ρ δ η T e (τMinus γ) (τPlus γ) (markMinus γ) (markPlus γ) γ
        (fun ω' ↦ (hsys.state_traj.orderly_minus ω').exists_forall_gt T)
        (fun ω' ↦ (hsys.state_traj.orderly_plus ω').exists_forall_gt T)
        hsys.state_traj.h_stM hsys.state_traj.h_stP v ω :=
    funext fun v ↦ congrFun (congrFun hsys.state_traj.S_eq v) ω
  exact ⟨hP_eq ▸ hlim.1, hS_eq ▸ hlim.2⟩

/-- Derived pre-jump quote non-negativity `0 ≤ preJumpBestBid (P γ) (S γ) u ω ∧
0 ≤ preJumpBestAsk (P γ) (S γ) u ω` for all `u ∈ (0, T]`. -/
theorem IsControlledMarketSystem.preJump_quotes_nonneg
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ T) (ω : Ω) :
    0 ≤ preJumpBestBid (P γ) (S γ) u ω ∧ 0 ≤ preJumpBestAsk (P γ) (S γ) u ω :=
  let hl := hsys.ps_left_limit ω hu_pos
  hsys.anchor_inv.preJump_quotes_nonneg hr hρ hδ hu_pos hu_le hl.1 hl.2

/-- Derived domain validity `(E_u ω).IsDomainValid` (`0 ≤ P_u, S_u, λ_u^-, λ_u^+`, permitting
signed `D_u ∈ ℝ`) for all `u ∈ [0, T]`. -/
theorem IsControlledMarketSystem.state_domainValid
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ) {u : ℝ} (hu : u ∈ Icc 0 T) (ω : Ω) :
    (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω).IsDomainValid := by
  rw [marketStateProcess_apply, MarketState.isDomainValid_iff]
  have hq := hsys.quotes_nonneg hr.le hρ.le hδ hu ω
  have hb := hsys.state_traj.pathwise_bounds hr hρ hu ω
  have hS_nn : 0 ≤ S γ u ω := hδ.trans hb.1
  have hP_nn : 0 ≤ P γ u ω := by
    have hbb : 0 ≤ P γ u ω - S γ u ω / 2 := by simpa only [bestBid_apply] using hq.1
    linarith only [hbb, hS_nn]
  exact ⟨hP_nn, hS_nn, hb.2.1, hb.2.2.1⟩

/-- Derived joint product `AEStronglyMeasurable` on `(volume.restrict (Ioc t T)).prod μ` of
`(E_u ω).l1Norm`, `(E_u ω).sqNorm`, `P`, `D`, `S`, `lamMinus`, `lamPlus`, and `(I_u ω) ^ 2`. -/
theorem IsControlledMarketSystem.joint_measurable [IsProbabilityMeasure μ]
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus)
    (hHM_int : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ)
    (hHP_int : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ) :
    let E := marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)
    AEStronglyMeasurable (uncurry fun u ω ↦ (E u ω).l1Norm) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry fun u ω ↦ (E u ω).sqNorm) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry (P γ)) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry (D γ)) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry (S γ)) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry (lamMinus γ)) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry (lamPlus γ)) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry fun u ω ↦ (optionInventoryProcess i (Nb γ) (Na γ) t u ω) ^ 2)
      ((volume.restrict (Ioc t T)).prod μ) := by
  rw [isSubcriticalHawkes_iff] at hHawkes
  rcases hHawkes with ⟨hthM, hkapM, _, hthP, hkapP, _⟩
  rcases hsys.state_traj.aestronglyMeasurable_pds_prod ht htT with ⟨hPm, hDm, hSm⟩
  rcases hsys.state_traj.aestronglyMeasurable_lam_prod hthM.le hkapM hμM hthP.le hkapP hμP
    hHM_int hHP_int ht htT with ⟨hlmm, hlpm⟩
  have hEl1 : AEStronglyMeasurable
      (uncurry fun u ω ↦
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω).l1Norm)
      ((volume.restrict (Ioc t T)).prod μ) := by
    have heq : (uncurry fun u ω ↦
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω).l1Norm) =
        fun z ↦ |uncurry (P γ) z| + |uncurry (D γ) z| + |uncurry (S γ) z| +
          |uncurry (lamMinus γ) z| + |uncurry (lamPlus γ) z| := by
      ext ⟨u, ω⟩; simp [marketStateProcess_apply, MarketState.l1Norm_apply]
    rw [heq]
    exact ((((hPm.norm.add hDm.norm).add hSm.norm).add hlmm.norm).add hlpm.norm)
  have hEsq : AEStronglyMeasurable
      (uncurry fun u ω ↦
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω).sqNorm)
      ((volume.restrict (Ioc t T)).prod μ) := by
    have heq : (uncurry fun u ω ↦
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω).sqNorm) =
        fun z ↦ (uncurry (P γ) z) ^ 2 + (uncurry (D γ) z) ^ 2 + (uncurry (S γ) z) ^ 2 +
          (uncurry (lamMinus γ) z) ^ 2 + (uncurry (lamPlus γ) z) ^ 2 := by
      ext ⟨u, ω⟩; simp [marketStateProcess_apply, MarketState.sqNorm_apply]
    rw [heq]
    exact (((((hPm.pow 2).add (hDm.pow 2)).add (hSm.pow 2)).add (hlmm.pow 2)).add (hlpm.pow 2))
  have hNb_m : AEStronglyMeasurable (uncurry (Nb γ)) ((volume.restrict (Ioc t T)).prod μ) := by
    refine aestronglyMeasurable_prod_of_rightContinuous htT (fun u _ ↦ ?_) (fun ω u hu ↦ ?_)
    · exact ((hsys.int_opt_bid.stronglyAdapted_process u).mono (ℱ.le u)).aestronglyMeasurable
    · have hu0 : 0 ≤ u := ht.trans hu.1
      have hev : (fun v ↦ Nb γ v ω) =ᶠ[𝓝[Ici u] u] fun v ↦ seqCountingProcess (τb γ) v ω :=
        eventually_nhdsWithin_of_forall fun v hv ↦ hsys.count_opt_bid v (hu0.trans hv) ω
      exact (continuousWithinAt_seqCountingProcess hsys.orderly_opt_bid u ω).congr_of_eventuallyEq
        hev (hsys.count_opt_bid u hu0 ω)
  have hNa_m : AEStronglyMeasurable (uncurry (Na γ)) ((volume.restrict (Ioc t T)).prod μ) := by
    refine aestronglyMeasurable_prod_of_rightContinuous htT (fun u _ ↦ ?_) (fun ω u hu ↦ ?_)
    · exact ((hsys.int_opt_ask.stronglyAdapted_process u).mono (ℱ.le u)).aestronglyMeasurable
    · have hu0 : 0 ≤ u := ht.trans hu.1
      have hev : (fun v ↦ Na γ v ω) =ᶠ[𝓝[Ici u] u] fun v ↦ seqCountingProcess (τa γ) v ω :=
        eventually_nhdsWithin_of_forall fun v hv ↦ hsys.count_opt_ask v (hu0.trans hv) ω
      exact (continuousWithinAt_seqCountingProcess hsys.orderly_opt_ask u ω).congr_of_eventuallyEq
        hev (hsys.count_opt_ask u hu0 ω)
  have hI2_m : AEStronglyMeasurable
      (uncurry fun u ω ↦ (optionInventoryProcess i (Nb γ) (Na γ) t u ω) ^ 2)
      ((volume.restrict (Ioc t T)).prod μ) := by
    have hNb_t : AEStronglyMeasurable (fun z : ℝ × Ω ↦ Nb γ t z.2)
        ((volume.restrict (Ioc t T)).prod μ) :=
      ((hsys.int_opt_bid.stronglyAdapted_process t).mono (ℱ.le t)).aestronglyMeasurable.comp_snd
    have hNa_t : AEStronglyMeasurable (fun z : ℝ × Ω ↦ Na γ t z.2)
        ((volume.restrict (Ioc t T)).prod μ) :=
      ((hsys.int_opt_ask.stronglyAdapted_process t).mono (ℱ.le t)).aestronglyMeasurable.comp_snd
    have hI_m : AEStronglyMeasurable (uncurry (optionInventoryProcess i (Nb γ) (Na γ) t))
        ((volume.restrict (Ioc t T)).prod μ) := by
      have heq : uncurry (optionInventoryProcess i (Nb γ) (Na γ) t) =
          fun z ↦ (i : ℝ) + (uncurry (Nb γ) z - Nb γ t z.2) - (uncurry (Na γ) z - Na γ t z.2) := by
        ext ⟨u, ω⟩; simp [optionInventoryProcess_apply]
      rw [heq]
      exact (aestronglyMeasurable_const.add (hNb_m.sub hNb_t)).sub (hNa_m.sub hNa_t)
    exact hI_m.pow 2
  exact ⟨hEl1, hEsq, hPm, hDm, hSm, hlmm, hlpm, hI2_m⟩

/-- Derived joint product `AEStronglyMeasurable` of option arrival intensities `lamB` and `lamA`
composed with `(γ.alpha, γ.beta, E)` on `(volume.restrict (Ioc t T)).prod μ`. -/
theorem IsControlledMarketSystem.optIntensity_prod_measurable [IsProbabilityMeasure μ]
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus)
    (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ)
    (hHM_int : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ)
    (hHP_int : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ) :
    let E := marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)
    AEStronglyMeasurable
      (uncurry fun u ω ↦ lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω))
      ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable
      (uncurry fun u ω ↦ lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω))
      ((volume.restrict (Ioc t T)).prod μ) := by
  rcases isAdmissibleStrategy_iff.mp hγ with ⟨hα_pred, hβ_pred, _⟩
  have hα_m := aestronglyMeasurable_predictable_prod (μ := μ) ht hα_pred (T := T)
  have hβ_m := aestronglyMeasurable_predictable_prod (μ := μ) ht hβ_pred (T := T)
  rcases hsys.joint_measurable ht htT hHawkes hμM hμP hHM_int hHP_int with
    ⟨_, _, hPm, hDm, hSm, hlmm, hlpm, _⟩
  let args : ℝ × Ω → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun z ↦
    (z.1, uncurry γ.alpha z, uncurry γ.beta z, uncurry (P γ) z, uncurry (D γ) z,
      uncurry (S γ) z, uncurry (lamMinus γ) z, uncurry (lamPlus γ) z)
  have hargs_m : AEMeasurable args ((volume.restrict (Ioc t T)).prod μ) :=
    measurable_fst.aemeasurable.prodMk
      (hα_m.aemeasurable.prodMk
        (hβ_m.aemeasurable.prodMk
          (hPm.aemeasurable.prodMk
            (hDm.aemeasurable.prodMk
              (hSm.aemeasurable.prodMk
                (hlmm.aemeasurable.prodMk hlpm.aemeasurable))))))
  have hlamB_eq : (fun z : ℝ × Ω ↦ lamB z.1 (uncurry γ.alpha z) (uncurry γ.beta z)
      ⟨uncurry (P γ) z, uncurry (D γ) z, uncurry (S γ) z,
        uncurry (lamMinus γ) z, uncurry (lamPlus γ) z⟩) =
      uncurry fun u ω ↦ lamB u (γ.alpha u ω) (γ.beta u ω)
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω) := by
    ext ⟨u, ω⟩; simp only [uncurry_apply_pair, marketStateProcess_apply]
  have hlamA_eq : (fun z : ℝ × Ω ↦ lamA z.1 (uncurry γ.alpha z) (uncurry γ.beta z)
      ⟨uncurry (P γ) z, uncurry (D γ) z, uncurry (S γ) z,
        uncurry (lamMinus γ) z, uncurry (lamPlus γ) z⟩) =
      uncurry fun u ω ↦ lamA u (γ.alpha u ω) (γ.beta u ω)
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω) := by
    ext ⟨u, ω⟩; simp only [uncurry_apply_pair, marketStateProcess_apply]
  exact ⟨hlamB_eq ▸ (hsys.lamB_measurable.comp_aemeasurable hargs_m).aestronglyMeasurable,
    hlamA_eq ▸ (hsys.lamA_measurable.comp_aemeasurable hargs_m).aestronglyMeasurable⟩

/-- Derived `μ`-integrability of `underlyingImpulseCash` over `[t, T]` whenever `γ` is admissible
(`IsAdmissibleStrategy`) and has uniform second-moment bounds `H1Bar, H2Bar ≥ 0` on `[0, T]`. -/
theorem IsControlledMarketSystem.underlyingImpulseCash_integrable [IsProbabilityMeasure μ]
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (ht : t ∈ Icc 0 T)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus) (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ)
    {H1Bar H2Bar : ℝ} (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar)
    (hHM1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.sellTimes s ω ∂μ ≤ H1Bar)
    (hHP1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.buyTimes s ω ∂μ ≤ H1Bar)
    (hHM2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.sellTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.sellTimes s ω) ^ 2 ∂μ ≤ H2Bar)
    (hHP2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.buyTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.buyTimes s ω) ^ 2 ∂μ ≤ H2Bar) :
    Integrable (underlyingImpulseCash fB fA c (P γ) (S γ) γ t T) μ := by
  rcases isAdmissibleStrategy_iff.mp hγ with ⟨_, _, _, _, _, _, hfinS, _, hfinB, _⟩
  have hbook := hsys.state_traj.hbook
  have hUA_pos : 0 < UA := (isRightTruncatedOrderBook_iff.mp hbook.rightTruncated).2.1
  let Ustar := max UA UB
  have hUstar : 0 < Ustar := lt_of_lt_of_le hUA_pos (le_max_left _ _)
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hPm := fun v ↦ (hsys.state_traj.pds_measurable v).1
  have hSm := fun v ↦ (hsys.state_traj.pds_measurable v).2.2
  have hP_lim : ∀ ω, ∀ u > 0, ∃ y, Tendsto (fun v ↦ P γ v ω) (𝓝[<] u) (𝓝 y) :=
    fun ω _ hu ↦ (hsys.ps_left_limit ω hu).1
  have hS_lim : ∀ ω, ∀ u > 0, ∃ y, Tendsto (fun v ↦ S γ v ω) (𝓝[<] u) (𝓝 y) :=
    fun ω _ hu ↦ (hsys.ps_left_limit ω hu).2
  have hsell_meas : Measurable (stoppingSumFrom γ.sellTimes
      (fun k ω' ↦ execRevenueBid fB (preJumpBestBid (P γ) (S γ) (γ.sellTimes k ω').untopA ω')
        (γ.sellSizes k ω') - c) t T) := by
    refine measurable_stoppingSumFrom_ambient γ.sellTimes _ t T
      (fun k ↦ (hsys.state_traj.hsell_st k).choose.measurable') (fun k ↦ ?_) hfinS
    rcases hsys.state_traj.hsell_st k with ⟨hν, hsz⟩
    have hτ_m : Measurable (γ.sellTimes k) := hν.measurable'
    have hb_m : Measurable (fun ω ↦ if γ.sellTimes k ω ≤ (T : WithTop ℝ) then
        preJumpBestBid (P γ) (S γ) (γ.sellTimes k ω).untopA ω else 0) := by
      simpa using measurable_preJumpQuote_at_stoppingTime (P γ) (S γ) hPm hSm hP_lim hS_lim
        (γ.sellTimes k) hτ_m (fun ω ↦ hsys.state_traj.strat_pos.1 k ω) T false
    have hq_m : Measurable (fun ω ↦ if γ.sellTimes k ω ≤ (T : WithTop ℝ) then
        γ.sellSizes k ω else 0) :=
      (hsz.mono hν.measurableSpace_le le_rfl).ite
        (measurableSet_le hτ_m measurable_const) measurable_const
    have hset : MeasurableSet {ω | γ.sellTimes k ω ≤ (T : WithTop ℝ)} :=
      measurableSet_le hτ_m measurable_const
    have heq : (fun ω ↦ if γ.sellTimes k ω ≤ (T : WithTop ℝ) then
          execRevenueBid fB (if γ.sellTimes k ω ≤ (T : WithTop ℝ) then
            preJumpBestBid (P γ) (S γ) (γ.sellTimes k ω).untopA ω else 0)
            (if γ.sellTimes k ω ≤ (T : WithTop ℝ) then γ.sellSizes k ω else 0) - c
          else 0) =
        fun ω ↦ if γ.sellTimes k ω ≤ (T : WithTop ℝ) then
          execRevenueBid fB (preJumpBestBid (P γ) (S γ) (γ.sellTimes k ω).untopA ω)
            (γ.sellSizes k ω) - c else 0 := by
      ext ω; split_ifs with h <;> simp
    rw [← heq]
    exact ((measurable_execRevenueBid_comp hbook hb_m hq_m).sub_const c).ite hset measurable_const
  have hbuy_meas : Measurable (stoppingSumFrom γ.buyTimes
      (fun j ω' ↦ -execCostAsk fA (preJumpBestAsk (P γ) (S γ) (γ.buyTimes j ω').untopA ω')
        (γ.buySizes j ω') - c) t T) := by
    refine measurable_stoppingSumFrom_ambient γ.buyTimes _ t T
      (fun j ↦ (hsys.state_traj.hbuy_st j).choose.measurable') (fun j ↦ ?_) hfinB
    rcases hsys.state_traj.hbuy_st j with ⟨hτ, hsz⟩
    have hτ_m : Measurable (γ.buyTimes j) := hτ.measurable'
    have ha_m : Measurable (fun ω ↦ if γ.buyTimes j ω ≤ (T : WithTop ℝ) then
        preJumpBestAsk (P γ) (S γ) (γ.buyTimes j ω).untopA ω else 0) := by
      simpa using measurable_preJumpQuote_at_stoppingTime (P γ) (S γ) hPm hSm hP_lim hS_lim
        (γ.buyTimes j) hτ_m (fun ω ↦ hsys.state_traj.strat_pos.2 j ω) T true
    have hq_m : Measurable (fun ω ↦ if γ.buyTimes j ω ≤ (T : WithTop ℝ) then
        γ.buySizes j ω else 0) :=
      (hsz.mono hτ.measurableSpace_le le_rfl).ite
        (measurableSet_le hτ_m measurable_const) measurable_const
    have hset : MeasurableSet {ω | γ.buyTimes j ω ≤ (T : WithTop ℝ)} :=
      measurableSet_le hτ_m measurable_const
    have heq : (fun ω ↦ if γ.buyTimes j ω ≤ (T : WithTop ℝ) then
          -execCostAsk fA (if γ.buyTimes j ω ≤ (T : WithTop ℝ) then
            preJumpBestAsk (P γ) (S γ) (γ.buyTimes j ω).untopA ω else 0)
            (if γ.buyTimes j ω ≤ (T : WithTop ℝ) then γ.buySizes j ω else 0) - c
          else 0) =
        fun ω ↦ if γ.buyTimes j ω ≤ (T : WithTop ℝ) then
          -execCostAsk fA (preJumpBestAsk (P γ) (S γ) (γ.buyTimes j ω).untopA ω)
            (γ.buySizes j ω) - c else 0 := by
      ext ω; split_ifs with h <;> simp
    rw [← heq]
    exact (((measurable_execCostAsk_comp hbook ha_m hq_m).neg).sub_const c).ite
      hset measurable_const
  rw [isSubcriticalHawkes_iff] at hHawkes
  rcases hHawkes with ⟨hthM, hkapM, hsubM, hthP, hkapP, hsubP⟩
  obtain ⟨_, C2_tHM, _, _, hM2⟩ := hawkes_moments_with_intervention_second (ℱ := ℱ) (μ := μ)
    hT hthM hμM hkapM hsubM hH1Bar hH2Bar
  obtain ⟨_, C2_tHP, _, _, hP2⟩ := hawkes_moments_with_intervention_second (ℱ := ℱ) (μ := μ)
    hT hthP hμP hkapP hsubP hH1Bar hH2Bar
  have he_dom := MarketState.isDomainValid_iff.mp hsys.state_traj.init_valid
  have hlam_i : ∀ s ∈ Icc 0 T, Integrable (lamMinus γ s) μ ∧ Integrable (lamPlus γ s) μ :=
    fun s hs ↦ hsys.state_traj.lam_integrable hthM.le hkapM hμM hthP.le hkapP hμP
      (fun v hv ↦ (hHM1 v hv).1) (fun v hv ↦ (hHP1 v hv).1) hs
  have hzmM : ∀ ω, stoppingCountingProcess γ.sellTimes 0 ω = 0 := fun ω ↦
    stoppingCountingProcess_zero_eq_zero_of_pos fun k ↦ hsys.state_traj.strat_pos.1 k ω
  have hzmP : ∀ ω, stoppingCountingProcess γ.buyTimes 0 ω = 0 := fun ω ↦
    stoppingCountingProcess_zero_eq_zero_of_pos fun j ↦ hsys.state_traj.strat_pos.2 j ω
  have hmono_aux (τ : ℕ → Ω → WithTop ℝ) (hfin : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < τ k ω) :
      ∀ ω, MonotoneOn (fun u ↦ stoppingCountingProcess τ u ω) (Icc 0 T) := by
    intro ω u _ v hv huv
    dsimp only
    obtain ⟨M, hM⟩ := hfin ω
    rw [stoppingCountingProcess_eq_sum_range_of_gt fun k hk ↦
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr (huv.trans hv.2)) (hM k hk),
        stoppingCountingProcess_eq_sum_range_of_gt fun k hk ↦
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hv.2) (hM k hk)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans (WithTop.coe_le_coe.mpr huv)) h2
    · norm_num
    · exact le_rfl
  obtain ⟨_, hNM_L2, _, _⟩ := hM2 he_dom.2.2.1 hT_mem hsys.state_traj.int_minus
    hsys.state_traj.orderly_minus hsys.state_traj.pos_minus hsys.state_traj.count_minus
    hzmM (hmono_aux γ.sellTimes hsys.state_traj.h_stM) hHM1 hHM2
    (fun s hs ↦ (hlam_i s hs).1) hsys.state_traj.sde_minus
  obtain ⟨_, hNP_L2, _, _⟩ := hP2 he_dom.2.2.2 hT_mem hsys.state_traj.int_plus
    hsys.state_traj.orderly_plus hsys.state_traj.pos_plus hsys.state_traj.count_plus
    hzmP (hmono_aux γ.buyTimes hsys.state_traj.h_stP) hHP1 hHP2
    (fun s hs ↦ (hlam_i s hs).2) hsys.state_traj.sde_plus
  let KT : Ω → ℝ := fun ω ↦ NPlus γ T ω + NMinus γ T ω +
    stoppingCountingProcess γ.buyTimes T ω + stoppingCountingProcess γ.sellTimes T ω
  let Pbar : Ω → ℝ := fun ω ↦ |e.p| + 2 * |e.d| + (1 / 2) * Ustar * KT ω
  let Sbar : Ω → ℝ := fun ω ↦ e.s + Ustar * KT ω
  have hKT_L2 : MemLp KT 2 μ :=
    (((hNP_L2.add hNM_L2).add (hHP2 T hT_mem).1).add (hHM2 T hT_mem).1)
  have hPbar_L2 : MemLp Pbar 2 μ :=
    (memLp_const (|e.p| + 2 * |e.d|)).add (hKT_L2.const_mul ((1 / 2) * Ustar))
  have hSbar_L2 : MemLp Sbar 2 μ :=
    (memLp_const e.s).add (hKT_L2.const_mul Ustar)
  have hKT_nn : ∀ ω, 0 ≤ KT ω := fun ω ↦ by
    have hnp : 0 ≤ NPlus γ T ω := by
      rw [hsys.state_traj.count_plus T hT ω,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_plus ω) T]
      positivity
    have hnm : 0 ≤ NMinus γ T ω := by
      rw [hsys.state_traj.count_minus T hT ω,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_minus ω) T]
      positivity
    have h1 := stoppingCountingProcess_nonneg γ.buyTimes T ω
    have h2 := stoppingCountingProcess_nonneg γ.sellTimes T ω
    dsimp only [KT]; positivity
  have hKu_le_KT (u : ℝ) (hu : u ∈ Icc 0 T) (ω : Ω) :
      NPlus γ u ω + NMinus γ u ω + stoppingCountingProcess γ.buyTimes u ω +
        stoppingCountingProcess γ.sellTimes u ω ≤ KT ω := by
    have hnp : NPlus γ u ω ≤ NPlus γ T ω := by
      rw [hsys.state_traj.count_plus u hu.1 ω, hsys.state_traj.count_plus T hT ω,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_plus ω) u,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_plus ω) T]
      exact_mod_cast epochCount_mono (hsys.state_traj.orderly_plus ω) hu.2
    have hnm : NMinus γ u ω ≤ NMinus γ T ω := by
      rw [hsys.state_traj.count_minus u hu.1 ω, hsys.state_traj.count_minus T hT ω,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_minus ω) u,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_minus ω) T]
      exact_mod_cast epochCount_mono (hsys.state_traj.orderly_minus ω) hu.2
    have hbp := hmono_aux γ.buyTimes hsys.state_traj.h_stP ω hu hT_mem hu.2
    have hbm := hmono_aux γ.sellTimes hsys.state_traj.h_stM ω hu hT_mem hu.2
    dsimp only [KT]; linarith only [hnp, hnm, hbp, hbm]
  have h_sum_abs_bd {τ : ℕ → Ω → WithTop ℝ} {g_term : ℕ → Ω → ℝ}
      (hfin : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < τ k ω)
      (ω : Ω) {B : ℝ} (hB : 0 ≤ B)
      (hg : ∀ k, (t : WithTop ℝ) ≤ τ k ω → τ k ω ≤ (T : WithTop ℝ) → |g_term k ω| ≤ B) :
      |stoppingSumFrom τ g_term t T ω| ≤ B * stoppingCountingProcess τ T ω := by
    obtain ⟨M, hM⟩ := hfin ω
    rw [stoppingSumFrom_eq_sum_range_of_gt hM, stoppingCountingProcess_eq_sum_range_of_gt hM,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    by_cases hle : τ k ω ≤ (T : WithTop ℝ)
    · simp only [hle, and_true, ↓reduceIte, mul_one]
      split_ifs with hge
      · exact hg k hge hle
      · rw [abs_zero]; exact hB
    · simp [hle]
  let PhiB := cumLiquidityBid fB UB
  have hPhiB_nn : 0 ≤ PhiB := cumLiquidityBid_nonneg hbook.integrable UB
  have hPbar_nn : ∀ ω, 0 ≤ Pbar ω := fun ω ↦ by dsimp only [Pbar]; have := hKT_nn ω; positivity
  have hSbar_nn : ∀ ω, 0 ≤ Sbar ω := fun ω ↦ by
    dsimp only [Sbar]; have := hKT_nn ω; have := he_dom.2.1; positivity
  have hUB_nn : 0 ≤ UB := (isRightTruncatedOrderBook_iff.mp hbook.rightTruncated).1.le
  have hsell_dom_L1 : Integrable (fun ω ↦
      ((Pbar ω + Sbar ω / 2 + UB) * PhiB + |c|) * stoppingCountingProcess γ.sellTimes T ω) μ := by
    have hL2_f : MemLp (fun ω ↦ (Pbar ω + Sbar ω / 2 + UB) * PhiB + |c|) 2 μ := by
      have heq : (fun ω ↦ (Pbar ω + Sbar ω / 2 + UB) * PhiB + |c|) =
          ((Pbar + fun ω ↦ Sbar ω * (2 : ℝ)⁻¹) + fun _ ↦ UB) * (fun _ ↦ PhiB) +
            fun _ ↦ |c| := by
        funext ω; simp [div_eq_mul_inv]
      rw [heq]
      exact (((hPbar_L2.add (hSbar_L2.mul_const (2 : ℝ)⁻¹)).add (memLp_const UB)).mul_const
        PhiB).add (memLp_const |c|)
    exact hL2_f.integrable_mul (hHM2 T hT_mem).1
  have hsell_int : Integrable (stoppingSumFrom γ.sellTimes
      (fun k ω' ↦ execRevenueBid fB (preJumpBestBid (P γ) (S γ) (γ.sellTimes k ω').untopA ω')
        (γ.sellSizes k ω') - c) t T) μ := by
    refine hsell_dom_L1.mono hsell_meas.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
    have hB_nn : 0 ≤ (Pbar ω + Sbar ω / 2 + UB) * PhiB + |c| := by
      have := hPbar_nn ω; have := hSbar_nn ω; positivity
    have h_abs_term : ∀ k, (t : WithTop ℝ) ≤ γ.sellTimes k ω → γ.sellTimes k ω ≤ (T : WithTop ℝ) →
        |execRevenueBid fB (preJumpBestBid (P γ) (S γ) (γ.sellTimes k ω).untopA ω)
          (γ.sellSizes k ω) - c| ≤ (Pbar ω + Sbar ω / 2 + UB) * PhiB + |c| := by
      intro k hge hle
      have hne : γ.sellTimes k ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      set u := (γ.sellTimes k ω).untopA
      have hu_pos : 0 < u := by
        have hpos_wt := hsys.state_traj.strat_pos.1 k ω
        cases hν : γ.sellTimes k ω with
        | top => exact absurd hν hne
        | coe r =>
          have huntop : u = r := by
            dsimp only [u]; rw [hν, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
          rw [huntop]; exact WithTop.coe_lt_coe.mp (hν ▸ hpos_wt)
      have hu_le : u ≤ T := by
        cases hν : γ.sellTimes k ω with
        | top => exact absurd hν hne
        | coe r =>
          have huntop : u = r := by
            dsimp only [u]; rw [hν, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
          rw [huntop]; exact WithTop.coe_le_coe.mp (hν ▸ hle)
      have hP_bd : ∀ v ∈ Icc 0 u, |P γ v ω| ≤ Pbar ω := fun v hv ↦ by
        have hv_T : v ∈ Icc 0 T := ⟨hv.1, hv.2.trans hu_le⟩
        have hb := (hsys.state_traj.pathwise_bounds hr hρ hv_T ω).2.2.2.2.2
        have hK := hKu_le_KT v hv_T ω
        have hmul := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ (1 / 2) * Ustar)
        dsimp only [Pbar]; linarith only [hb, hmul]
      have hS_bd : ∀ v ∈ Icc 0 u, |S γ v ω| ≤ Sbar ω := fun v hv ↦ by
        have hv_T : v ∈ Icc 0 T := ⟨hv.1, hv.2.trans hu_le⟩
        have hb := hsys.state_traj.pathwise_bounds hr hρ hv_T ω
        have hS_nn : 0 ≤ S γ v ω := hδ.trans hb.1
        have hK := hKu_le_KT v hv_T ω
        have hmul := mul_le_mul_of_nonneg_left hK hUstar.le
        rw [abs_of_nonneg hS_nn]
        dsimp only [Sbar]; linarith only [hb.2.2.2.2.1, hmul]
      have hPl_bd : |Function.leftLim (fun v ↦ P γ v ω) u| ≤ Pbar ω :=
        abs_leftLim_le_of_le_on_Ico hu_pos (fun v hv ↦ hP_bd v ⟨hv.1, hv.2.le⟩)
          (hP_bd u ⟨hu_pos.le, le_rfl⟩)
      have hSl_bd : |Function.leftLim (fun v ↦ S γ v ω) u| ≤ Sbar ω :=
        abs_leftLim_le_of_le_on_Ico hu_pos (fun v hv ↦ hS_bd v ⟨hv.1, hv.2.le⟩)
          (hS_bd u ⟨hu_pos.le, le_rfl⟩)
      have hbid_bd : |preJumpBestBid (P γ) (S γ) u ω| ≤ Pbar ω + Sbar ω / 2 := by
        rw [preJumpBestBid_apply, bestBid_apply]
        exact (abs_sub _ _).trans (by rw [abs_div, abs_two]; linarith only [hPl_bd, hSl_bd])
      have hrev := abs_execRevenueBid_le hbook (preJumpBestBid (P γ) (S γ) u ω) (γ.sellSizes k ω)
      have hmul := mul_le_mul_of_nonneg_right (add_le_add_right hbid_bd UB) hPhiB_nn
      exact (abs_sub _ _).trans (by linarith only [hrev, hmul])
    have hbd := h_sum_abs_bd
      (g_term := fun k ω' ↦ execRevenueBid fB
        (preJumpBestBid (P γ) (S γ) (γ.sellTimes k ω').untopA ω') (γ.sellSizes k ω') - c)
      hsys.state_traj.h_stM ω hB_nn h_abs_term
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hB_nn (stoppingCountingProcess_nonneg _ _ _))]
    exact hbd
  let TotA := totalLiquidityAsk fA
  have hTotA_nn : 0 ≤ TotA := totalLiquidityAsk_nonneg hbook.integrable
  have hbuy_dom_L1 : Integrable (fun ω ↦
      ((Pbar ω + Sbar ω / 2 + UA) * TotA + |c|) * stoppingCountingProcess γ.buyTimes T ω) μ := by
    have hL2_f : MemLp (fun ω ↦ (Pbar ω + Sbar ω / 2 + UA) * TotA + |c|) 2 μ := by
      have heq : (fun ω ↦ (Pbar ω + Sbar ω / 2 + UA) * TotA + |c|) =
          ((Pbar + fun ω ↦ Sbar ω * (2 : ℝ)⁻¹) + fun _ ↦ UA) * (fun _ ↦ TotA) +
            fun _ ↦ |c| := by
        funext ω; simp [div_eq_mul_inv]
      rw [heq]
      exact (((hPbar_L2.add (hSbar_L2.mul_const (2 : ℝ)⁻¹)).add (memLp_const UA)).mul_const
        TotA).add (memLp_const |c|)
    exact hL2_f.integrable_mul (hHP2 T hT_mem).1
  have hbuy_int : Integrable (stoppingSumFrom γ.buyTimes
      (fun j ω' ↦ -execCostAsk fA (preJumpBestAsk (P γ) (S γ) (γ.buyTimes j ω').untopA ω')
        (γ.buySizes j ω') - c) t T) μ := by
    refine hbuy_dom_L1.mono hbuy_meas.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
    have hB_nn : 0 ≤ (Pbar ω + Sbar ω / 2 + UA) * TotA + |c| := by
      have := hPbar_nn ω; have := hSbar_nn ω; positivity
    have h_abs_term : ∀ j, (t : WithTop ℝ) ≤ γ.buyTimes j ω → γ.buyTimes j ω ≤ (T : WithTop ℝ) →
        |-execCostAsk fA (preJumpBestAsk (P γ) (S γ) (γ.buyTimes j ω).untopA ω)
          (γ.buySizes j ω) - c| ≤ (Pbar ω + Sbar ω / 2 + UA) * TotA + |c| := by
      intro j hge hle
      have hne : γ.buyTimes j ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      set u := (γ.buyTimes j ω).untopA
      have hu_pos : 0 < u := by
        have hpos_wt := hsys.state_traj.strat_pos.2 j ω
        cases hτ : γ.buyTimes j ω with
        | top => exact absurd hτ hne
        | coe r =>
          have huntop : u = r := by
            dsimp only [u]; rw [hτ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
          rw [huntop]; exact WithTop.coe_lt_coe.mp (hτ ▸ hpos_wt)
      have hu_le : u ≤ T := by
        cases hτ : γ.buyTimes j ω with
        | top => exact absurd hτ hne
        | coe r =>
          have huntop : u = r := by
            dsimp only [u]; rw [hτ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
          rw [huntop]; exact WithTop.coe_le_coe.mp (hτ ▸ hle)
      have hP_bd : ∀ v ∈ Icc 0 u, |P γ v ω| ≤ Pbar ω := fun v hv ↦ by
        have hv_T : v ∈ Icc 0 T := ⟨hv.1, hv.2.trans hu_le⟩
        have hb := (hsys.state_traj.pathwise_bounds hr hρ hv_T ω).2.2.2.2.2
        have hK := hKu_le_KT v hv_T ω
        have hmul := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ (1 / 2) * Ustar)
        dsimp only [Pbar]; linarith only [hb, hmul]
      have hS_bd : ∀ v ∈ Icc 0 u, |S γ v ω| ≤ Sbar ω := fun v hv ↦ by
        have hv_T : v ∈ Icc 0 T := ⟨hv.1, hv.2.trans hu_le⟩
        have hb := hsys.state_traj.pathwise_bounds hr hρ hv_T ω
        have hS_nn : 0 ≤ S γ v ω := hδ.trans hb.1
        have hK := hKu_le_KT v hv_T ω
        have hmul := mul_le_mul_of_nonneg_left hK hUstar.le
        rw [abs_of_nonneg hS_nn]
        dsimp only [Sbar]; linarith only [hb.2.2.2.2.1, hmul]
      have hPl_bd : |Function.leftLim (fun v ↦ P γ v ω) u| ≤ Pbar ω :=
        abs_leftLim_le_of_le_on_Ico hu_pos (fun v hv ↦ hP_bd v ⟨hv.1, hv.2.le⟩)
          (hP_bd u ⟨hu_pos.le, le_rfl⟩)
      have hSl_bd : |Function.leftLim (fun v ↦ S γ v ω) u| ≤ Sbar ω :=
        abs_leftLim_le_of_le_on_Ico hu_pos (fun v hv ↦ hS_bd v ⟨hv.1, hv.2.le⟩)
          (hS_bd u ⟨hu_pos.le, le_rfl⟩)
      have ha_nn : 0 ≤ preJumpBestAsk (P γ) (S γ) u ω :=
        (hsys.preJump_quotes_nonneg hr.le hρ.le hδ hu_pos hu_le ω).2
      have ha_bd : preJumpBestAsk (P γ) (S γ) u ω ≤ Pbar ω + Sbar ω / 2 := by
        rw [preJumpBestAsk_apply, bestAsk_apply]
        have h1 : Function.leftLim (fun v ↦ P γ v ω) u ≤ Pbar ω := (le_abs_self _).trans hPl_bd
        have h2 : Function.leftLim (fun v ↦ S γ v ω) u ≤ Sbar ω := (le_abs_self _).trans hSl_bd
        linarith only [h1, h2]
      have hcost_abs : |execCostAsk fA (preJumpBestAsk (P γ) (S γ) u ω) (γ.buySizes j ω)| ≤
          (Pbar ω + Sbar ω / 2 + UA) * TotA := by
        rw [execCostAsk_apply]
        set x := invLiquidityAsk fA (γ.buySizes j ω)
        have hinv_mem : x ∈ Icc 0 UA := by
          rcases le_or_gt (γ.buySizes j ω) 0 with hq0 | hq0
          · rw [show x = 0 from invLiquidityAsk_of_nonpos fA hq0]; exact ⟨le_rfl, hUA_pos.le⟩
          · rcases le_or_gt (γ.buySizes j ω) TotA with hqU | hqU
            · exact invLiquidityAsk_mem_Icc hbook ⟨hq0.le, hqU⟩
            · rw [show x = 0 from invLiquidityAsk_eq_zero_of_gt hbook hqU]
              exact ⟨le_rfl, hUA_pos.le⟩
        have hnn_int : 0 ≤ ∫ v in Ioc 0 x, (preJumpBestAsk (P γ) (S γ) u ω + v) * fA v :=
          setIntegral_nonneg measurableSet_Ioc fun v hv ↦
            mul_nonneg (add_nonneg ha_nn hv.1.le) (hbook.integrable.nonneg_ask hv.1.le)
        rw [abs_of_nonneg hnn_int]
        have hle1 : ∫ v in Ioc 0 x, (preJumpBestAsk (P γ) (S γ) u ω + v) * fA v ≤
            ∫ v in Ioc 0 x, (Pbar ω + Sbar ω / 2 + UA) * fA v := by
          refine setIntegral_mono_on (hbook.integrable.integrableOn_add_mul_ask_Ioc _ x)
            ((hbook.integrable.integrableOn_ask_Ioc x).const_mul _) measurableSet_Ioc fun v hv ↦ ?_
          exact mul_le_mul_of_nonneg_right (by linarith [hv.2, hinv_mem.2, ha_bd])
            (hbook.integrable.nonneg_ask hv.1.le)
        have hle2 : ∫ v in Ioc 0 x, (Pbar ω + Sbar ω / 2 + UA) * fA v ≤
            (Pbar ω + Sbar ω / 2 + UA) * TotA := by
          rw [integral_const_mul, ← cumLiquidityAsk_apply]
          exact mul_le_mul_of_nonneg_left (cumLiquidityAsk_le_totalLiquidityAsk hbook.integrable x)
            (by have := hPbar_nn ω; have := hSbar_nn ω; positivity)
        exact hle1.trans hle2
      have hsub := abs_sub (-execCostAsk fA (preJumpBestAsk (P γ) (S γ) u ω) (γ.buySizes j ω)) c
      rw [abs_neg] at hsub
      exact hsub.trans (by linarith only [hcost_abs])
    have hbd := h_sum_abs_bd
      (g_term := fun j ω' ↦ -execCostAsk fA
        (preJumpBestAsk (P γ) (S γ) (γ.buyTimes j ω').untopA ω') (γ.buySizes j ω') - c)
      hsys.state_traj.h_stP ω hB_nn h_abs_term
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hB_nn (stoppingCountingProcess_nonneg _ _ _))]
    exact hbd
  have heq : underlyingImpulseCash fB fA c (P γ) (S γ) γ t T =
      stoppingSumFrom γ.sellTimes
        (fun k ω' ↦ execRevenueBid fB (preJumpBestBid (P γ) (S γ) (γ.sellTimes k ω').untopA ω')
          (γ.sellSizes k ω') - c) t T +
      stoppingSumFrom γ.buyTimes
        (fun j ω' ↦ -execCostAsk fA (preJumpBestAsk (P γ) (S γ) (γ.buyTimes j ω').untopA ω')
          (γ.buySizes j ω') - c) t T := by
    ext ω; rw [underlyingImpulseCash_apply, Pi.add_apply]
  rw [heq]
  exact hsell_int.add hbuy_int

end DerivedControlledSystem

end ControlledSystem

end Papers.arxiv_2511_02518
