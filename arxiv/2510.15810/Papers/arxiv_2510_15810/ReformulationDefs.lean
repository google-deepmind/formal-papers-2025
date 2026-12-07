module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis F. Abanto-Leon, Setareh Maghsudi,
   "Resilient Full-Duplex ISAC in the Face of Imperfect SI Cancellation: Globally Optimal
   Timeslot Allocation and Beam Selection", arXiv:2510.15810 (v2),
   https://arxiv.org/abs/2510.15810v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15810.SystemModel

/-!
# Reformulated MILP Variables and Constraints for Resilient Full-Duplex ISAC

Defines the reformulated MILP variable container $\boldsymbol{\Omega}'$, constraints
$\mathrm{D}_1$--$\mathrm{D}_4$, $\mathrm{E}_1$--$\mathrm{E}_3$,
$\mathrm{F}_1$--$\mathrm{F}_4$, $\mathrm{G}_1$--$\mathrm{G}_6$, objective
$f'(\boldsymbol{\Omega}')$, feasible set $\mathcal{X}'$, and projection
`ReformulatedVars.toOrigSkeleton` from Section III (`sec:proposed-approach`) of
`arXiv:2510.15810v2` (Abanto-Leon and Maghsudi, 2025).

## Main declarations

- `Papers.arxiv_2510_15810.ReformulatedVars`: Decision variables $\boldsymbol{\Omega}'$
  consisting of binary indicators $(\kappa_s, \zeta_s, \gamma_s, \chi_{b,s}, \rho_{c,s})$,
  McCormick products $(\delta_{b,s}, \pi_{b,c,s})$, and epigraph variables $z_s$.
- `Papers.arxiv_2510_15810.IsReformFeasible`: Feasible domain $\mathcal{X}'$ of
  $\mathcal{P}'(\boldsymbol{\Omega}')$.
- `Papers.arxiv_2510_15810.reformThroughputObj`: Linearized MILP throughput objective
  $f'(\boldsymbol{\Omega}')$.
- `Papers.arxiv_2510_15810.origToReform` and `Papers.arxiv_2510_15810.reformToOrig`:
  Constructive maps between $\mathcal{X}$ and $\mathcal{X}'$.
- `Papers.arxiv_2510_15810.SlotBeamSchedule`: Combinatorial schedule parameterization for the
  Remark search-space cardinality analysis.

## Source correspondence

- `sections/proposed-approach.tex` (`sec:proposed-approach`):
  - `D1`--`D4`: `d1_deltaLeChi`--`d4_deltaNonneg`
  - `E1`--`E3`: `e1_zNonneg`, `e2_signalLower`, `e3_worstCaseInterference`
  - `F1`--`F4`: `f1_gammaLeSum`--`f4_gammaLeOne`
  - `G1`--`G6`: `g1_signalMatrix`--`g6_worstCaseMatrix`
  - Reformulated objective $f'$ and domain $\mathcal{X}'$: `scaledCommChannel`,
    `reformThroughputObj`, `IsReformFeasible`
  - Combinatorial remark schedule: `SlotBeamSchedule`

## Formalization Notes

None (discrepancies in Section III statements are documented in
`README.md#formalization-notes` and witnessed in `Papers/arxiv_2510_15810/Errata.lean`).
-/

public section

namespace Papers.arxiv_2510_15810

open scoped BigOperators

/-- Decision variables $\boldsymbol{\Omega}'$ of the reformulated MILP
$\mathcal{P}'(\boldsymbol{\Omega}')$. -/
@[ext]
structure ReformulatedVars (P : SystemParams) where
  /-- Communication slot activation indicators $\kappa_s$. -/
  κ : Fin P.S → ℝ
  /-- Sensing slot activation indicators $\zeta_s$. -/
  ζ : Fin P.S → ℝ
  /-- Overall slot activity indicators $\gamma_s$. -/
  γ : Fin P.S → ℝ
  /-- Transmit codeword selection indicators $\chi_{b,s}$. -/
  χ : Fin P.Ltx → Fin P.S → ℝ
  /-- Receive codeword selection indicators $\rho_{c,s}$. -/
  ρ : Fin P.Lrx → Fin P.S → ℝ
  /-- Linearized product variables $\delta_{b,s} = \chi_{b,s}\kappa_s$. -/
  δ : Fin P.Ltx → Fin P.S → ℝ
  /-- Linearized product variables $\pi_{b,c,s} = \rho_{c,s}\chi_{b,s}$. -/
  π : Fin P.Ltx → Fin P.Lrx → Fin P.S → ℝ
  /-- Auxiliary sensing signal-power epigraph variables $z_s$. -/
  z : Fin P.S → ℝ

/-- Constraint $\mathrm{D}_1$: $\delta_{b,s} \leq \chi_{b,s}$. -/
@[expose] def d1_deltaLeChi (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ (b : Fin P.Ltx) (s : Fin P.S), Ω'.δ b s ≤ Ω'.χ b s

/-- Constraint $\mathrm{D}_2$: $\delta_{b,s} \leq \kappa_s$. -/
@[expose] def d2_deltaLeKappa (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ (b : Fin P.Ltx) (s : Fin P.S), Ω'.δ b s ≤ Ω'.κ s

/-- Constraint $\mathrm{D}_3$: $\delta_{b,s} \geq \chi_{b,s} + \kappa_s - 1$. -/
@[expose] def d3_deltaGeSum (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ (b : Fin P.Ltx) (s : Fin P.S), Ω'.δ b s ≥ Ω'.χ b s + Ω'.κ s - 1

/-- Constraint $\mathrm{D}_4$: $\delta_{b,s} \geq 0$. -/
@[expose] def d4_deltaNonneg (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ (b : Fin P.Ltx) (s : Fin P.S), Ω'.δ b s ≥ 0

/-- Constraint $\mathrm{E}_1$: $z_s \geq 0$. -/
@[expose] def e1_zNonneg (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ s : Fin P.S, Ω'.z s ≥ 0

/-- Constraint $\mathrm{E}_2$ on $(\mathbf{t}_s, \mathbf{r}_s, z_s)$:
$|\mathbf{r}_s^{\mathrm{H}} \mathbf{A}(\theta) \mathbf{t}_s|^2 \geq z_s$. -/
@[expose] def e2_signalLower (P : SystemParams) (Ω : OriginalVars P)
    (z : Fin P.S → ℝ) : Prop :=
  ∀ s : Fin P.S,
    ‖inner ℂ (Ω.r s) (P.sensingSteeringMatrix.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 ≥ z s

/-- Constraint $\mathrm{E}_3$ on $(\mathbf{t}_s, \mathbf{r}_s, z_s)$:
$z_s \geq \frac{\Lambda_{\mathrm{sinr}}}{|\psi|^2}
((\bar{\upsilon}_{\mathrm{si}} + \epsilon)^2 |\mathbf{r}_s^{\mathrm{H}}\mathbf{Q}\mathbf{t}_s|^2
+ \sigma_{\mathrm{sen}}^2 \|\mathbf{r}_s\|_2^2)$. -/
@[expose] def e3_worstCaseInterference (P : SystemParams) (Ω : OriginalVars P)
    (z : Fin P.S → ℝ) : Prop :=
  ∀ s : Fin P.S,
    z s ≥ (P.sinrThreshold / ‖P.reflectionCoeff‖ ^ 2) *
      ((P.estSiFactor + P.siErrorBound) ^ 2 *
          ‖inner ℂ (Ω.r s) (P.siChannel.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2 +
        P.noiseSen * ‖Ω.r s‖ ^ 2)

/-- Constraint $\mathrm{F}_1$: $\gamma_s \leq \kappa_s + \zeta_s$. -/
@[expose] def f1_gammaLeSum (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ s : Fin P.S, Ω'.γ s ≤ Ω'.κ s + Ω'.ζ s

/-- Constraint $\mathrm{F}_2$: $\gamma_s \geq \kappa_s$. -/
@[expose] def f2_gammaGeKappa (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ s : Fin P.S, Ω'.γ s ≥ Ω'.κ s

/-- Constraint $\mathrm{F}_3$: $\gamma_s \geq \zeta_s$. -/
@[expose] def f3_gammaGeZeta (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ s : Fin P.S, Ω'.γ s ≥ Ω'.ζ s

/-- Constraint $\mathrm{F}_4$: $\gamma_s \leq 1$. -/
@[expose] def f4_gammaLeOne (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ s : Fin P.S, Ω'.γ s ≤ 1

/-- Constraint $\mathrm{G}_1$:
$\sum_{b \in \mathcal{L}_{\mathrm{tx}}} \sum_{c \in \mathcal{L}_{\mathrm{rx}}}
|\mathbf{c}_c^{\mathrm{H}} \mathbf{A}(\theta) \mathbf{b}_b \pi_{b,c,s}|^2 \geq z_s$. -/
@[expose] def g1_signalMatrix (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ s : Fin P.S,
    ∑ b : Fin P.Ltx, ∑ c : Fin P.Lrx,
      ‖inner ℂ (P.rxCodebook c)
        (P.sensingSteeringMatrix.mulVec (P.txCodebook b).ofLp |> WithLp.toLp 2) *
        (Ω'.π b c s : ℂ)‖ ^ 2 ≥ Ω'.z s

/-- Constraint $\mathrm{G}_2$: $\pi_{b,c,s} \leq \chi_{b,s}$. -/
@[expose] def g2_piLeChi (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ (b : Fin P.Ltx) (c : Fin P.Lrx) (s : Fin P.S), Ω'.π b c s ≤ Ω'.χ b s

/-- Constraint $\mathrm{G}_3$: $\pi_{b,c,s} \leq \rho_{c,s}$. -/
@[expose] def g3_piLeRho (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ (b : Fin P.Ltx) (c : Fin P.Lrx) (s : Fin P.S), Ω'.π b c s ≤ Ω'.ρ c s

/-- Constraint $\mathrm{G}_4$: $\pi_{b,c,s} \geq \chi_{b,s} + \rho_{c,s} - 1$. -/
@[expose] def g4_piGeSum (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ (b : Fin P.Ltx) (c : Fin P.Lrx) (s : Fin P.S), Ω'.π b c s ≥ Ω'.χ b s + Ω'.ρ c s - 1

/-- Constraint $\mathrm{G}_5$: $\pi_{b,c,s} \geq 0$. -/
@[expose] def g5_piNonneg (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ (b : Fin P.Ltx) (c : Fin P.Lrx) (s : Fin P.S), Ω'.π b c s ≥ 0

/-- Constraint $\mathrm{G}_6$:
$z_s \geq \frac{\Lambda_{\mathrm{sinr}}}{|\psi|^2}
((\bar{\upsilon}_{\mathrm{si}} + \epsilon)^2
\sum_{b,c} |\mathbf{c}_c^{\mathrm{H}} \mathbf{Q} \mathbf{b}_b \pi_{b,c,s}|^2 +
\sigma_{\mathrm{sen}}^2 \sum_c \|\mathbf{c}_c\|_2^2 \rho_{c,s})$. -/
@[expose] def g6_worstCaseMatrix (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  ∀ s : Fin P.S,
    Ω'.z s ≥ (P.sinrThreshold / ‖P.reflectionCoeff‖ ^ 2) *
      ((P.estSiFactor + P.siErrorBound) ^ 2 *
          (∑ b : Fin P.Ltx, ∑ c : Fin P.Lrx,
            ‖inner ℂ (P.rxCodebook c)
              (P.siChannel.mulVec (P.txCodebook b).ofLp |> WithLp.toLp 2) *
              (Ω'.π b c s : ℂ)‖ ^ 2) +
        P.noiseSen * ∑ c : Fin P.Lrx, ‖P.rxCodebook c‖ ^ 2 * Ω'.ρ c s)

/-- Scaled user channel $\bar{\mathbf{h}} = \mathbf{h} / \sigma_{\mathrm{com}}$
(with `1 / √(noiseCom)` so that `‖inner ℂ barH t‖^2 = ‖inner ℂ h t‖^2 / noiseCom`). -/
@[expose] noncomputable def scaledCommChannel (P : SystemParams) :
    EuclideanSpace ℂ (Fin P.Ntx) :=
  ((1 / Real.sqrt P.noiseCom : ℝ) : ℂ) • P.commChannel

lemma scaledCommChannel_def (P : SystemParams) :
    scaledCommChannel P = ((1 / Real.sqrt P.noiseCom : ℝ) : ℂ) • P.commChannel :=
  rfl

/-- Reformulated MILP throughput objective:
$f'(\boldsymbol{\Omega}') = \sum_{s \in \mathcal{S}} \sum_{b \in \mathcal{L}_{\mathrm{tx}}}
W T \log_2(1 + |\bar{\mathbf{h}}^{\mathrm{H}} \mathbf{b}_b|^2 \delta_{b,s})$. -/
@[expose] noncomputable def reformThroughputObj (P : SystemParams)
    (Ω' : ReformulatedVars P) : ℝ :=
  ∑ s : Fin P.S, ∑ b : Fin P.Ltx,
    P.bandwidth * P.slotDuration *
      Real.logb 2 (1 + ‖inner ℂ (scaledCommChannel P) (P.txCodebook b)‖ ^ 2 * Ω'.δ b s)

lemma reformThroughputObj_def (P : SystemParams) (Ω' : ReformulatedVars P) :
    reformThroughputObj P Ω' =
      ∑ s : Fin P.S, ∑ b : Fin P.Ltx,
        P.bandwidth * P.slotDuration *
          Real.logb 2 (1 + ‖inner ℂ (scaledCommChannel P) (P.txCodebook b)‖ ^ 2 * Ω'.δ b s) :=
  rfl

/-- Auxiliary view of `ReformulatedVars` projected onto the original constraint variables
$(\kappa, \zeta, \gamma, \chi, \rho)$ so shared constraints $\mathrm{C}_1, \mathrm{C}_2,
\mathrm{C}_4, \mathrm{C}_5, \mathrm{C}_6, \mathrm{C}_8, \mathrm{C}_9, \mathrm{C}_{13}$
apply verbatim. -/
@[expose] noncomputable def ReformulatedVars.toOrigSkeleton (P : SystemParams)
    (Ω' : ReformulatedVars P) : OriginalVars P where
  κ := Ω'.κ
  ζ := Ω'.ζ
  γ := Ω'.γ
  χ := Ω'.χ
  ρ := Ω'.ρ
  t := fun s ↦ ∑ b : Fin P.Ltx, (Ω'.χ b s : ℂ) • P.txCodebook b
  r := fun s ↦ ∑ c : Fin P.Lrx, (Ω'.ρ c s : ℂ) • P.rxCodebook c

/-- Feasible set $\mathcal{X}'$ of the reformulated MILP $\mathcal{P}'(\boldsymbol{\Omega}')$. -/
@[expose] def IsReformFeasible (P : SystemParams) (Ω' : ReformulatedVars P) : Prop :=
  c1_binaryCom P (Ω'.toOrigSkeleton P) ∧
  c2_binarySen P (Ω'.toOrigSkeleton P) ∧
  c4_slotHorizon P (Ω'.toOrigSkeleton P) ∧
  c5_binaryTx P (Ω'.toOrigSkeleton P) ∧
  c6_oneHotTx P (Ω'.toOrigSkeleton P) ∧
  c8_binaryRx P (Ω'.toOrigSkeleton P) ∧
  c9_oneHotRx P (Ω'.toOrigSkeleton P) ∧
  c13_minSenSlots P (Ω'.toOrigSkeleton P) ∧
  d1_deltaLeChi P Ω' ∧
  d2_deltaLeKappa P Ω' ∧
  d3_deltaGeSum P Ω' ∧
  d4_deltaNonneg P Ω' ∧
  e1_zNonneg P Ω' ∧
  f1_gammaLeSum P Ω' ∧
  f2_gammaGeKappa P Ω' ∧
  f3_gammaGeZeta P Ω' ∧
  f4_gammaLeOne P Ω' ∧
  g1_signalMatrix P Ω' ∧
  g2_piLeChi P Ω' ∧
  g3_piLeRho P Ω' ∧
  g4_piGeSum P Ω' ∧
  g5_piNonneg P Ω' ∧
  g6_worstCaseMatrix P Ω'

/-- Constructive map lifting an original feasible solution $\boldsymbol{\Omega} \in \mathcal{X}$
to a reformulated feasible solution $\boldsymbol{\Omega}' \in \mathcal{X}'$ with identical
objective value $f'(\boldsymbol{\Omega}') = f(\boldsymbol{\Omega})$. -/
@[expose] noncomputable def origToReform (P : SystemParams) (Ω : OriginalVars P) :
    ReformulatedVars P where
  κ := Ω.κ
  ζ := Ω.ζ
  γ := Ω.γ
  χ := Ω.χ
  ρ := Ω.ρ
  δ := fun b s ↦ Ω.χ b s * Ω.κ s
  π := fun b c s ↦ Ω.χ b s * Ω.ρ c s
  z := fun s ↦
    ‖inner ℂ (Ω.r s) (P.sensingSteeringMatrix.mulVec (Ω.t s).ofLp |> WithLp.toLp 2)‖ ^ 2

@[simp]
lemma origToReform_chi_apply (P : SystemParams) (Ω : OriginalVars P) (b : Fin P.Ltx)
    (s : Fin P.S) : (origToReform P Ω).χ b s = Ω.χ b s := rfl

/-- Constructive map projecting a reformulated feasible solution
$\boldsymbol{\Omega}' \in \mathcal{X}'$ back to an original solution
$\boldsymbol{\Omega} \in \mathcal{X}$ with identical objective value
$f(\boldsymbol{\Omega}) = f'(\boldsymbol{\Omega}')$. -/
@[expose] noncomputable def reformToOrig (P : SystemParams) (Ω' : ReformulatedVars P) :
    OriginalVars P :=
  Ω'.toOrigSkeleton P

/-- Combinatorial schedule structure for the complexity Remark (`sec:proposed-approach`):
a subset $T_{\mathrm{sen}} \subseteq \mathcal{S}$ of sensing slots of size $M_{\mathrm{sen}}$,
a receive codeword assignment $T_{\mathrm{sen}} \to \mathcal{L}_{\mathrm{rx}}$, and a transmit
codeword assignment $\mathcal{S} \setminus T_{\mathrm{sen}} \to \mathcal{L}_{\mathrm{tx}}$. -/
structure SlotBeamSchedule (S Msen Ltx Lrx : ℕ) where
  /-- Subset of timeslots assigned to sensing. -/
  senSlots : {T : Finset (Fin S) // T.card = Msen}
  /-- Receive codeword index chosen on each sensing slot. -/
  rxChoice : senSlots.1 → Fin Lrx
  /-- Transmit codeword index chosen on each non-sensing slot. -/
  txChoice : (Finset.univ \ senSlots.1 : Finset (Fin S)) → Fin Ltx

end Papers.arxiv_2510_15810
