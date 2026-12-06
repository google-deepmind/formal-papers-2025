module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Vargas-Montoya, "On the Algebraic
   Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion", arXiv:2502.00768,
   https://arxiv.org/abs/2502.00768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.ChristolTransfer
public import Papers.arxiv_2502_00768.CompanionBound
public import Papers.arxiv_2502_00768.Defs
public import Papers.arxiv_2502_00768.FrobeniusTransfer

/-!
# Frobenius Antecedents over $E_{0, K}$ and Lemma 4.3 Gauge Repair

Analytic-element Frobenius antecedents over $E_{0, K}$ (`arXiv:2502.00768v3`, Section 5),
formal refutation and sharp repair of the transposed differential gauge equation in Lemma 2
(`lemm_paso_0`), and Proposition 1 (`lemm_paso_base`).

## Main declarations

- `memMK_iff_onOpenDisc_uniformPart`: disc-convergence criterion for $\mathcal{M}_K$.
- `not_exists_frobBase_literal_lemm_paso_0`, `exists_lemm_paso_0_hypotheses_and_literal_false`:
  counterexample and non-vacuity witness refuting $\delta H_0 = p F(z^p) H_0 - H_0 A$ for
  $H_0 = Y_A (\Lambda_p(Y_A)(z^p))^{-1}$ under standard Lean axioms.
- `exists_frobBase_and_gauges_of_memMK` (`lemm_paso_0`): sharp repaired Lemma 2 over $E_{0, K}$.
- `frobAntecedentE0K`, `frobPassageE0K`, `frobAntecedent_step` (`lemm_paso_base`): single-step
  Frobenius antecedent and passage matrix over $E_{0, K}$.

## Formalization notes

In `V4._A_criterion_of_Algebraic_Independence_I.tex` lines 707–711 (`\label{lemm_paso_0}`),
the statement writes $H_0 = Y_A (\Lambda_p(Y_A)(z^p))^{-1}$ with
$\delta H_0 = p F(z^p) H_0 - H_0 A$, whereas the proof (line 749) defines
$G_0 = \Lambda_p(Y_A)(z^p) Y_A^{-1}$ satisfying that equation while
$H_0 = G_0^{-1}$ satisfies $\delta H_0 = A H_0 - p H_0 F(z^p)$ (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2502_00768

open Filter LaurentSeries
open scoped Topology IntermediateField Polynomial PowerSeries Matrix

private lemma norm_p_lt_one_padicComplex (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap' ℂ_[p], Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private lemma ekToEp_eq_analyticToPadicComplex (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : EK p K) :
    ekToEp p K f = analyticToPadicComplex K f :=
  AnalyticElement.ext <| AmiceRing.ext fun m ↦ by
    rw [← AnalyticElement.toAmice_apply (analyticToPadicComplex K f),
      coeff_toAmice_analyticToPadicComplex, coeff_val_ekToEp, AnalyticElement.toAmice_apply]; rfl

/-! ### 1. Bridging generic-disc carriers and Christol's transfer theorem for $\mathcal{M}_K$ -/

section ChristolTransferBridge

private lemma analyticScaledHasse_eq_scaledHasse {L : Type*} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [CharZero L] (k : ℕ) (f : AnalyticElement L) :
    analyticScaledHasse k f = AnalyticElement.scaledHasse k f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hcz : CharZero (AnalyticElement L) :=
      charZero_of_injective_algebraMap (algebraMap L (AnalyticElement L)).injective
    have hne : ((k + 1 : ℕ) : AnalyticElement L) ≠ 0 :=
      (@Nat.cast_ne_zero (AnalyticElement L) _ hcz (k + 1)).mpr (Nat.succ_ne_zero k)
    apply mul_left_cancel₀ hne
    have h1 := add_nsmul_analyticScaledHasse k f
    have h2 := AnalyticElement.add_nsmul_scaledHasse k f
    rw [ih f, ih (AnalyticElement.eulerDeriv f)] at h1; linear_combination h1 - h2

private lemma genericDiscHom_eq {L : Type*} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [CharZero L] (f : AnalyticElement L) :
    genericDiscHom f = AnalyticElement.genericDiscHom f :=
  Subtype.ext <| PowerSeries.ext fun k ↦ by
    rw [coeff_genericDiscHom, AnalyticElement.coeff_genericDiscHom,
      analyticScaledHasse_eq_scaledHasse]

/-- Identification of `HasGenericDiscSolution` with
`LaurentSeries.AnalyticElement.HasGenericDiscSolution` over $\mathbb{C}_p$. -/
theorem hasGenericDiscSolution_iff_horizon (p : ℕ) [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AnalyticElement ℂ_[p])) :
    HasGenericDiscSolution p A ↔ AnalyticElement.HasGenericDiscSolution A := by
  rw [hasGenericDiscSolution_iff, AnalyticElement.hasGenericDiscSolution_iff]
  refine exists_congr fun U ↦ ?_
  let UM : Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement ℂ_[p]) 1) := U
  have h1 : matOnOpenDiscEulerDeriv UM = UM.map AnalyticElement.genericDiscEulerDeriv :=
    Matrix.ext fun i j ↦ Subtype.ext <| by
      have hc := congr_fun (congr_fun (coe_matOnOpenDiscEulerDeriv UM) i) j
      rw [Matrix.map_apply] at hc
      rw [hc, matShiftedEulerDeriv_apply, Matrix.map_apply, Matrix.map_apply,
        AnalyticElement.coe_genericDiscEulerDeriv, psShiftedEulerDeriv_eq]
  have h2 : A.map genericDiscHom = A.map AnalyticElement.genericDiscHom :=
    Matrix.ext fun i j ↦ genericDiscHom_eq (A i j)
  change matOnOpenDiscEulerDeriv UM = A.map genericDiscHom * UM ↔
    UM.map AnalyticElement.genericDiscEulerDeriv = A.map AnalyticElement.genericDiscHom * UM
  rw [h1, h2]

private lemma uniformPart_map_algebraMap (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) {n : ℕ} {A : Matrix (Fin n) (Fin n) K⟦X⟧}
    (hA : (matEvalZero A) ^ n = 0) :
    (uniformPart A).map (PowerSeries.map (algebraMap K ℂ_[p])) =
      uniformPart (A.map (PowerSeries.map (algebraMap K ℂ_[p]))) := by
  let φ : K⟦X⟧ →+* ℂ_[p]⟦X⟧ := PowerSeries.map (algebraMap K ℂ_[p])
  have hconst : ∀ g : K⟦X⟧, PowerSeries.constantCoeff (φ g) =
      algebraMap K ℂ_[p] (PowerSeries.constantCoeff g) := fun g ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  have hA_Cp : (matEvalZero (A.map φ)) ^ n = 0 := by
    have hev : matEvalZero (A.map φ) = (matEvalZero A).map (algebraMap K ℂ_[p]) :=
      Matrix.ext fun i j ↦ by
        rw [matEvalZero_apply, Matrix.map_apply, Matrix.map_apply, matEvalZero_apply, hconst]
    rw [hev, ← RingHom.mapMatrix_apply, ← map_pow, hA, map_zero]
  refine eq_uniformPart_of_matEulerDeriv hA_Cp (Matrix.ext fun i j ↦ ?_) ?_
  · have h0 := congr_fun (congr_fun (matEvalZero_uniformPart A) i) j
    rw [matEvalZero_apply] at h0; rw [matEvalZero_apply, Matrix.map_apply, hconst, h0]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hY := matEulerDeriv_uniformPart hA
    have hcomm : ∀ M : Matrix (Fin n) (Fin n) K⟦X⟧,
        matEulerDeriv (M.map φ) = (matEulerDeriv M).map φ := fun M ↦
      Matrix.ext fun i j ↦ PowerSeries.ext fun m ↦ by simp [φ, coeff_psEulerDeriv]
    rw [hcomm, hY, ← φ.mapMatrix_apply, map_sub, map_mul, map_mul]; congr 2
    exact Matrix.ext fun i j ↦ PowerSeries.ext fun m ↦ by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_C, Matrix.map_apply, PowerSeries.coeff_C, matEvalZero_apply,
        matEvalZero_apply, Matrix.map_apply, hconst]; split_ifs <;> simp

private lemma onOpenDisc_map_padicComplex_iff (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (g : K⟦X⟧) (R : ℝ) :
    (PowerSeries.map (algebraMap K ℂ_[p]) g).OnOpenDisc R ↔ g.OnOpenDisc R := by
  have hn : ∀ x : K, ‖algebraMap K ℂ_[p] x‖ = ‖x‖ := fun _ ↦ rfl
  simp only [PowerSeries.onOpenDisc_iff, PowerSeries.isRestricted_iff', PowerSeries.coeff_map, hn]

/-- **Christol's disc transfer criterion for $\mathcal{M}_K$**: for any $A_0 \in M_n(E_{0, K})$
with nilpotent constant term $A_0(0)^n = 0$, $A_0 \in \mathcal{M}_K$ if and only if every entry
of `uniformPart (A₀.map (e0kToPS p K))` converges on the open unit disc (`OnOpenDisc 1`). -/
theorem memMK_iff_onOpenDisc_uniformPart (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) (E0K p K))
    (hnil : (matEvalZero (A₀.map (e0kToPS p K))) ^ n = 0) :
    MemMK p K (A₀.map Subtype.val) ↔
      ∀ i j : Fin n, (uniformPart (A₀.map (e0kToPS p K)) i j).OnOpenDisc 1 := by
  have heval_eq : (A₀.map Subtype.val).map analyticEvalZero =
      matEvalZero (A₀.map (e0kToPS p K)) := Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, Matrix.map_apply, matEvalZero_apply, Matrix.map_apply,
      constantCoeff_e0kToPS, analyticEvalZero_apply, AnalyticElement.toAmice_apply]
  let A_E0p : Matrix (Fin n) (Fin n) (E0p p) := Matrix.of fun i j ↦
    ⟨ekToEp p K (A₀ i j).1, (ekToEp_mem_E0p_iff p K (A₀ i j).1).mpr (A₀ i j).2⟩
  have hnil_Cp : (A_E0p.map (fun g ↦ (g : Ep p).val.coeff 0)) ^ n = 0 := by
    have hmap : A_E0p.map (fun g ↦ (g : Ep p).val.coeff 0) =
        (matEvalZero (A₀.map (e0kToPS p K))).map (algebraMap K ℂ_[p]) :=
      Matrix.ext fun i j ↦ by simp [A_E0p, matEvalZero_apply, constantCoeff_e0kToPS]
    rw [hmap, ← RingHom.mapMatrix_apply, ← map_pow, hnil, map_zero]
  have hA_Cp_eq : (A₀.map Subtype.val).map (analyticToPadicComplex K) = A_E0p.map Subtype.val :=
    Matrix.ext fun i j ↦ (ekToEp_eq_analyticToPadicComplex p K (A₀ i j).1).symm
  have hps_Cp : A_E0p.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) =
      (A₀.map (e0kToPS p K)).map (PowerSeries.map (algebraMap K ℂ_[p])) :=
    Matrix.ext fun i j ↦ PowerSeries.ext fun m ↦ by
      rw [Matrix.map_apply, DiscAnalyticElement.coeff_toPowerSeries, AnalyticElement.toAmice_apply,
        Matrix.map_apply, PowerSeries.coeff_map, Matrix.map_apply, coeff_e0kToPS]
      simp only [A_E0p, Matrix.of_apply, coeff_val_ekToEp]; rfl
  have hC0_Cp : A_E0p.map (fun g ↦ PowerSeries.C ((g : Ep p).val.coeff 0)) =
      (matEvalZero (A_E0p.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl))).map
        PowerSeries.C := Matrix.ext fun i j ↦ PowerSeries.ext fun m ↦ by
    simp only [Matrix.map_apply, matEvalZero_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      DiscAnalyticElement.coeff_toPowerSeries, Nat.cast_zero, AnalyticElement.toAmice_apply]
  have hnil_ps_Cp :
      (matEvalZero (A_E0p.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl))) ^ n = 0 := by
    convert hnil_Cp using 2; refine Matrix.ext fun i j ↦ ?_
    rw [matEvalZero_apply, Matrix.map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      DiscAnalyticElement.coeff_toPowerSeries, Nat.cast_zero, Matrix.map_apply,
      AnalyticElement.toAmice_apply]
  rw [memMK_iff, heval_eq]
  refine ⟨fun ⟨_, _, hsol⟩ i j ↦ ?_, fun hdisc ↦ ⟨fun i j ↦ (A₀ i j).2, hnil, ?_⟩⟩
  · rw [hA_Cp_eq, hasGenericDiscSolution_iff_horizon,
      DiscAnalyticElement.hasGenericDiscSolution_padicComplex_iff_exists_onOpenDisc_uniformPart
        p A_E0p hnil_Cp] at hsol
    obtain ⟨Y, hY_disc, hY0, hY_ode⟩ := hsol
    have hY0' : matEvalZero Y = 1 := by
      rw [← hY0]; exact Matrix.ext fun r c ↦ matEvalZero_apply Y r c
    have hY_eq : Y = uniformPart (A_E0p.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl)) :=
      eq_uniformPart_of_matEulerDeriv hnil_ps_Cp hY0' (by
        rw [← hC0_Cp, ← hY_ode]; exact Matrix.ext fun r c ↦ by
          rw [matEulerDeriv_apply, Matrix.map_apply, psEulerDeriv_eq_X_mul_derivative])
    rw [← onOpenDisc_map_padicComplex_iff p K (uniformPart (A₀.map (e0kToPS p K)) i j) 1]
    have hm := congr_fun (congr_fun (uniformPart_map_algebraMap p K hnil) i) j
    rw [Matrix.map_apply] at hm; rw [hm, ← hps_Cp, ← hY_eq]; exact hY_disc i j
  · rw [hA_Cp_eq, hasGenericDiscSolution_iff_horizon,
      DiscAnalyticElement.hasGenericDiscSolution_padicComplex_iff_exists_onOpenDisc_uniformPart
        p A_E0p hnil_Cp]
    let Y_Cp := uniformPart (A_E0p.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl))
    have hY_Cp0 : Y_Cp.map PowerSeries.constantCoeff = 1 :=
      (Matrix.ext fun r c ↦ (matEvalZero_apply Y_Cp r c).symm).trans (matEvalZero_uniformPart _)
    refine ⟨Y_Cp, fun i j ↦ ?_, hY_Cp0, ?_⟩
    · have hm := congr_fun (congr_fun (uniformPart_map_algebraMap p K hnil) i) j
      rw [Matrix.map_apply] at hm; dsimp only [Y_Cp]
      rw [hps_Cp, ← hm, onOpenDisc_map_padicComplex_iff]; exact hdisc i j
    · rw [hC0_Cp, ← matEulerDeriv_uniformPart hnil_ps_Cp]; exact Matrix.ext fun r c ↦ by
        rw [Matrix.map_apply, matEulerDeriv_apply, ← psEulerDeriv_eq_X_mul_derivative]

end ChristolTransferBridge

/-! ### 2. Refutation of the literal gauge equation in Lemma 4.3 (standard Lean axioms) -/

section LiteralGaugeDisproof

private noncomputable def counterexampleEntryE0K (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] : E0K p K :=
  let hp_lt_C : ‖(p : ℂ_[p])‖ < 1 := norm_p_lt_one_padicComplex p
  let P_num : K[X] := Polynomial.C (p : K) * Polynomial.X
  let Q_den : K[X] := 1 + Polynomial.C (p : K) * Polynomial.X
  have hQ_disc : ∀ x : ℂ_[p], ‖x‖ < 1 → Polynomial.aeval x Q_den ≠ 0 := fun x hx h0 ↦ by
    have heq : (1 : ℂ_[p]) + (p : ℂ_[p]) * x = 0 := by simpa [Q_den] using h0
    have hlt : ‖(p : ℂ_[p]) * x‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hx.le).trans_lt hp_lt_C
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left heq)
    rw [norm_one, norm_neg] at h1; exact hlt.ne h1.symm
  ⟨AnalyticElement.ofRatFunc (algebraMap K[X] (RatFunc K) P_num /
      algebraMap K[X] (RatFunc K) Q_den),
    ofRatFunc_mem_E0K p ⟨P_num, Q_den, hQ_disc, rfl⟩⟩

/-- Concrete $1 \times 1$ system $A = (\frac{p z}{1 + p z}) \in M_1(E_{0, K})$ witnessing the
transposed-gauge discrepancy in the literal statement of Lemma 4.3 (`lemm_paso_0`). -/
noncomputable def lemmPaso0CounterexampleMat (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] : Matrix (Fin 1) (Fin 1) (E0K p K) :=
  Matrix.of fun _ _ ↦ counterexampleEntryE0K p K
private lemma lemmPaso0CounterexampleMat_apply (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (i j : Fin 1) :
    lemmPaso0CounterexampleMat p K i j = counterexampleEntryE0K p K := rfl
private lemma counterexample_hasGenericDiscSolution (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (cE uP numP : E0K p K) (A₀ : Matrix (Fin 1) (Fin 1) (E0K p K)) (hA00 : A₀ 0 0 = cE)
    (huP_norm : ‖(uP : EK p K)‖ = 1) (hdu : AnalyticElement.eulerDeriv uP.1 = numP.1)
    (ha_u : uP.1 * cE.1 = numP.1) :
    HasGenericDiscSolution p ((A₀.map Subtype.val).map (analyticToPadicComplex K)) := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hu_ne : (uP : EK p K) ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [← huP_norm, h0, norm_zero])
  obtain ⟨vK, hvK_def⟩ : ∃ vK : EK p K, vK = AnalyticElement.expand p hp_ne uP.1 := ⟨_, rfl⟩
  have hv_ne : vK ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 : ‖vK‖ = 1 := by rw [hvK_def, AnalyticElement.norm_expand]; exact huP_norm
    rwa [h0, norm_zero] at h1
  obtain ⟨qK, hqK_def⟩ : ∃ qK : EK p K, qK = uP.1 / vK := ⟨_, rfl⟩
  have hqK_ne : qK ≠ 0 := hqK_def ▸ div_ne_zero hu_ne hv_ne
  obtain ⟨qCp, hqCp_def⟩ : ∃ qCp : Ep p, qCp = ekToEp p K qK := ⟨_, rfl⟩
  obtain ⟨qCpInv, hqCpInv_def⟩ : ∃ qCpInv : Ep p, qCpInv = ekToEp p K qK⁻¹ := ⟨_, rfl⟩
  have hqCp_mul : qCp * qCpInv = 1 := by
    rw [hqCp_def, hqCpInv_def, ← map_mul, mul_inv_cancel₀ hqK_ne, map_one]
  obtain ⟨HCp, hHCp_val⟩ : ∃ HCp : (Matrix (Fin 1) (Fin 1) (Ep p))ˣ,
      (HCp : Matrix (Fin 1) (Fin 1) (Ep p)) = Matrix.of fun _ _ ↦ qCp :=
    ⟨⟨Matrix.of fun _ _ ↦ qCp, Matrix.of fun _ _ ↦ qCpInv,
      Matrix.ext fun i j ↦ by
        fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, hqCp_mul]; rfl,
      Matrix.ext fun i j ↦ by
        fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one,
          mul_comm qCpInv qCp, hqCp_mul]; rfl⟩, rfl⟩
  refine hasGenericDiscSolution_of_frobeniusEquiv (h := 1) zero_lt_one (RingHom.id K)
    (fun _ ↦ rfl) (H := HCp) ?_
  have hdv : AnalyticElement.eulerDeriv vK =
      (p : EK p K) * AnalyticElement.expand p hp_ne numP.1 := by
    rw [hvK_def, eulerDeriv_expand, hdu]
  have ha_v : vK * AnalyticElement.expand p hp_ne cE.1 =
      AnalyticElement.expand p hp_ne numP.1 := by rw [hvK_def, ← map_mul, ha_u]
  have hqK_ode : AnalyticElement.eulerDeriv qK =
      cE.1 * qK - (p : EK p K) * (qK * AnalyticElement.expand p hp_ne cE.1) := by
    have hdiv : vK * qK = uP.1 := by rw [hqK_def]; exact mul_div_cancel₀ uP.1 hv_ne
    have hquot : vK ^ 2 * AnalyticElement.eulerDeriv qK =
        vK * AnalyticElement.eulerDeriv uP.1 - uP.1 * AnalyticElement.eulerDeriv vK := by
      have h1 := congrArg AnalyticElement.eulerDeriv hdiv
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
      rw [sq, mul_assoc, eq_sub_of_add_eq h1, mul_sub, ← mul_assoc, hdiv]
    apply mul_left_cancel₀ (pow_ne_zero 2 hv_ne)
    rw [hquot, hdu, hdv, ← ha_v, ← ha_u, ← hdiv, sq]
    simp only [mul_sub, mul_assoc, mul_left_comm]
    rw [mul_comm qK cE.1]
  refine Matrix.ext fun r c ↦ ?_; fin_cases r; fin_cases c
  have hfrob : ∀ g : EK p K,
      AnalyticElement.frobeniusLift p hp_ne (RingHom.id K) (fun _ ↦ rfl) g =
        AnalyticElement.expand p hp_ne g := fun _ ↦ rfl
  rw [hHCp_val]
  simp only [Fin.zero_eta, Function.iterate_one, pow_one, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply,
    hA00, hfrob]
  rw [hqCp_def, ← ekToEp_eulerDeriv p K qK, hqK_ode, map_sub, map_mul, map_mul, map_mul,
    map_natCast, ekToEp_eq_analyticToPadicComplex p K cE.1,
    ekToEp_eq_analyticToPadicComplex p K (AnalyticElement.expand p hp_ne cE.1)]

private lemma counterexample_memMK_and_norm (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    MemMK p K ((lemmPaso0CounterexampleMat p K).map Subtype.val) ∧
      matNorm ((lemmPaso0CounterexampleMat p K).map Subtype.val) ≤ 1 ∧
      (1 + PowerSeries.C (p : K) * PowerSeries.X) *
          e0kToPS p K (counterexampleEntryE0K p K) =
        PowerSeries.C (p : K) * PowerSeries.X := by
  obtain ⟨cE, hcE_def⟩ : ∃ cE : E0K p K, cE = counterexampleEntryE0K p K := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀_def⟩ : ∃ A₀, A₀ = lemmPaso0CounterexampleMat p K := ⟨_, rfl⟩
  rw [← hA₀_def, ← hcE_def]
  let P_num : K[X] := Polynomial.C (p : K) * Polynomial.X
  let Q_den : K[X] := 1 + Polynomial.C (p : K) * Polynomial.X
  have hp_lt_C : ‖(p : ℂ_[p])‖ < 1 := norm_p_lt_one_padicComplex p
  have hp_le_K : ‖(p : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K p
  have hQ_disc : ∀ x : ℂ_[p], ‖x‖ < 1 → Polynomial.aeval x Q_den ≠ 0 := fun x hx h0 ↦ by
    have heq : (1 : ℂ_[p]) + (p : ℂ_[p]) * x = 0 := by simpa [Q_den] using h0
    have hlt : ‖(p : ℂ_[p]) * x‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hx.le).trans_lt hp_lt_C
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left heq)
    rw [norm_one, norm_neg] at h1; exact hlt.ne h1.symm
  have hQ_ne : Q_den ≠ 0 := fun h0 ↦ hQ_disc 0 (by simp) (by simp [h0])
  obtain ⟨uP, huP_def⟩ : ∃ uP : E0K p K, uP = ⟨AnalyticElement.ofRatFunc
      (algebraMap K[X] (RatFunc K) Q_den), ofRatFunc_mem_E0K p ⟨Q_den, 1, fun _ _ ↦ by simp,
        by simp⟩⟩ := ⟨_, rfl⟩
  obtain ⟨numP, hnumP_def⟩ : ∃ numP : E0K p K, numP = ⟨AnalyticElement.ofRatFunc
      (algebraMap K[X] (RatFunc K) P_num), ofRatFunc_mem_E0K p ⟨P_num, 1, fun _ _ ↦ by simp,
        by simp⟩⟩ := ⟨_, rfl⟩
  have huP_mul : uP * cE = numP := Subtype.ext <| AnalyticElement.ext <| by
    rw [huP_def, hcE_def, hnumP_def]
    change AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) Q_den) *
      AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) P_num /
        algebraMap K[X] (RatFunc K) Q_den) =
      AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) P_num)
    rw [AmiceRing.ofRatFunc_algebraMap, AmiceRing.ofRatFunc_algebraMap]
    exact AmiceRing.ofRatFunc_div_mul_ofPolynomial P_num hQ_ne
  obtain ⟨f, hf_def⟩ : ∃ f : K⟦X⟧, f = 1 + PowerSeries.C (p : K) * PowerSeries.X := ⟨_, rfl⟩
  rw [← hf_def]
  have huP_ps : e0kToPS p K uP = f := PowerSeries.ext fun k ↦ by
    rw [coeff_e0kToPS, huP_def, hf_def]
    change (AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) Q_den)).coeff k = _
    rw [AmiceRing.ofRatFunc_algebraMap, AmiceRing.coeff_ofPolynomial]
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Q_den,
      Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hnumP_ps : e0kToPS p K numP = PowerSeries.C (p : K) * PowerSeries.X :=
    PowerSeries.ext fun k ↦ by
      rw [coeff_e0kToPS, hnumP_def]
      change (AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) P_num)).coeff k = _
      rw [AmiceRing.ofRatFunc_algebraMap, AmiceRing.coeff_ofPolynomial]
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, P_num,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs <;> first | rfl | (exfalso; omega)
  have hf_mul_a : f * e0kToPS p K cE = PowerSeries.C (p : K) * PowerSeries.X := by
    rw [← huP_ps, ← map_mul, huP_mul, hnumP_ps]
  have ha0_const : PowerSeries.constantCoeff (e0kToPS p K cE) = 0 := by
    simpa [hf_def] using congrArg PowerSeries.constantCoeff hf_mul_a
  have hA00 : A₀ 0 0 = cE := by rw [hA₀_def, lemmPaso0CounterexampleMat_apply, hcE_def]
  have hnil : ((A₀.map Subtype.val).map analyticEvalZero) ^ 1 = 0 := by
    rw [pow_one]; refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
    rw [Fin.zero_eta, Matrix.map_apply, Matrix.map_apply, hA00, analyticEvalZero_apply,
      AnalyticElement.toAmice_apply, Matrix.zero_apply, ← constantCoeff_e0kToPS, ha0_const]
  have hdf : psEulerDeriv K f = PowerSeries.C (p : K) * PowerSeries.X := PowerSeries.ext fun m ↦ by
    rw [hf_def, map_add, map_add, coeff_psEulerDeriv, coeff_psEulerDeriv, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases m with _ | _ | m
    · simp
    · simp [mul_comm]
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero,
        mul_zero, add_zero]
  have huP_norm : ‖(uP : EK p K)‖ = 1 := by
    refine le_antisymm ((norm_e0k_le_one_iff p K uP).mpr fun m ↦ ?_) ?_
    · rw [huP_ps, hf_def, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X]
      rcases m with _ | _ | m
      · simp
      · simpa using hp_le_K
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero, add_zero,
          norm_zero]; exact zero_le_one
    · have hc0 : uP.1.val.coeff 0 = 1 := by
        rw [← constantCoeff_e0kToPS, huP_ps, hf_def, map_add, map_one, map_mul,
          PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, add_zero]
      have hle0 := AmiceRing.norm_coeff_le_norm uP.1.val 0; rwa [hc0, norm_one] at hle0
  have hnumP_norm : ‖(numP : EK p K)‖ ≤ 1 := (norm_e0k_le_one_iff p K numP).mpr fun m ↦ by
    rw [hnumP_ps, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs <;> [simpa using hp_le_K; simp]
  have ha_norm : ‖(cE : EK p K)‖ ≤ 1 := by
    have hm := congrArg (fun x : E0K p K ↦ ‖(x : EK p K)‖) huP_mul
    rw [Subalgebra.coe_mul, norm_mul, huP_norm, one_mul] at hm; exact hm ▸ hnumP_norm
  have hdu : AnalyticElement.eulerDeriv uP.1 = numP.1 := by
    change (⟨AnalyticElement.eulerDeriv uP.1, eulerDeriv_mem_E0K p uP.2⟩ : E0K p K).1 = numP.1
    refine congrArg Subtype.val (e0kToPS_injective p K ?_)
    rw [e0kToPS_eulerDeriv, huP_ps, hdf, hnumP_ps]
  have hsol := counterexample_hasGenericDiscSolution p K cE uP numP A₀ hA00 huP_norm hdu
    (congrArg Subtype.val huP_mul)
  refine ⟨(memMK_iff p K _).mpr ⟨fun i j ↦ (A₀ i j).2, hnil, hsol⟩, ?_, hf_mul_a⟩
  refine (matNorm_le_iff zero_le_one).mpr fun i j ↦ ?_; fin_cases i; fin_cases j
  rw [Fin.zero_eta, Matrix.map_apply, hA00]; exact ha_norm

/-- **Refutation of the literal gauge equation in Lemma 2** (`lemm_paso_0`,
`V4._A_criterion_of_Algebraic_Independence_I.tex:707-711`), proved under **standard Lean axioms**:
over any complete intermediate field $K \subseteq \mathbb{C}_p$, $A = (\frac{p z}{1 + p z})$
satisfies $A \in \mathcal{M}_K$ and $\lVert A \rVert \le 1$, yet for the literal matrix
$H_0 = Y_A (\Lambda_p(Y_A)(z^p))^{-1}$, **no** matrix $F \in M_1(K⟦X⟧)$ (and hence no
$F \in M_1(E_{0, K})$) satisfies $\delta H_0 = p F(z^p) H_0 - H_0 A$. -/
theorem not_exists_frobBase_literal_lemm_paso_0 (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    let A₀ := lemmPaso0CounterexampleMat p K
    let A_ps := A₀.map (e0kToPS p K)
    let H₀_lit := uniformPart A_ps *
      ((matCartier p (uniformPart A_ps)).map (PowerSeries.expand p hp_ne))⁻¹
    MemMK p K (A₀.map Subtype.val) ∧
      matNorm (A₀.map Subtype.val) ≤ 1 ∧
      ¬ ∃ F : Matrix (Fin 1) (Fin 1) K⟦X⟧,
          matEulerDeriv H₀_lit =
            (p : K) • (F.map (PowerSeries.expand p hp_ne) * H₀_lit) - H₀_lit * A_ps := by
  dsimp only; have hp : p.Prime := Fact.out; have hp_ne : p ≠ 0 := hp.ne_zero
  obtain ⟨hmem, hnorm, hf_mul_a⟩ := counterexample_memMK_and_norm p K; refine ⟨hmem, hnorm, ?_⟩
  obtain ⟨cE, hcE_def⟩ : ∃ cE : E0K p K, cE = counterexampleEntryE0K p K := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀_def⟩ : ∃ A₀, A₀ = lemmPaso0CounterexampleMat p K := ⟨_, rfl⟩
  obtain ⟨A_ps, hA_ps_def⟩ : ∃ A_ps, A_ps = A₀.map (e0kToPS p K) := ⟨_, rfl⟩
  obtain ⟨H₀_lit, hH₀_lit_def⟩ : ∃ H₀_lit, H₀_lit = uniformPart A_ps *
    ((matCartier p (uniformPart A_ps)).map (PowerSeries.expand p hp_ne))⁻¹ := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ f : K⟦X⟧, f = 1 + PowerSeries.C (p : K) * PowerSeries.X := ⟨_, rfl⟩
  rw [← hA₀_def, ← hA_ps_def, ← hH₀_lit_def]; rw [← hf_def, ← hcE_def] at hf_mul_a
  have ha0_const : PowerSeries.constantCoeff (e0kToPS p K cE) = 0 := by
    simpa [hf_def] using congrArg PowerSeries.constantCoeff hf_mul_a
  have hdf : psEulerDeriv K f = PowerSeries.C (p : K) * PowerSeries.X := PowerSeries.ext fun m ↦ by
    rw [hf_def, map_add, map_add, coeff_psEulerDeriv, coeff_psEulerDeriv, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases m with _ | _ | m
    · simp
    · simp [mul_comm]
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero, mul_zero,
        mul_zero, add_zero]
  rintro ⟨F, hF⟩
  have hA_ps_nil : (matEvalZero A_ps) ^ 1 = 0 := by
    rw [pow_one]; refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
    rw [Fin.zero_eta, matEvalZero_apply, hA_ps_def, Matrix.map_apply, hA₀_def,
      lemmPaso0CounterexampleMat_apply, ← hcE_def, ha0_const, Matrix.zero_apply]
  have hY_eq : uniformPart A_ps = Matrix.of fun _ _ ↦ f := by
    symm; refine eq_uniformPart_of_matEulerDeriv hA_ps_nil
      (Matrix.ext fun i j ↦ by
        fin_cases i; fin_cases j
        simp only [Fin.zero_eta, matEvalZero_apply, Matrix.of_apply, Matrix.one_apply_eq, hf_def,
          map_add, map_one, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          mul_zero, add_zero]) ?_
    refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
    simp only [Fin.zero_eta, matEulerDeriv_apply, Matrix.of_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply]
    have hA0 : matEvalZero A_ps 0 0 = 0 := by
      rw [matEvalZero_apply, hA_ps_def, Matrix.map_apply, hA₀_def,
        lemmPaso0CounterexampleMat_apply, ← hcE_def, ha0_const]
    rw [hA0, map_zero, mul_zero, sub_zero, mul_comm _ f, hA_ps_def, Matrix.map_apply, hA₀_def,
      lemmPaso0CounterexampleMat_apply, ← hcE_def, hdf, hf_mul_a]
  have hcart_f : PowerSeries.cartier K p 0 f = 1 := PowerSeries.ext fun m ↦ by
    rw [PowerSeries.coeff_cartier, add_zero]; rcases m with _ | m
    · rw [mul_zero, PowerSeries.coeff_one, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hf_def,
        map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        ite_eq_right_iff.mpr fun h ↦ (zero_ne_one h).elim, mul_zero, add_zero]
    · have hpm0 : p * (m + 1) ≠ 0 := mul_ne_zero hp_ne (Nat.succ_ne_zero m)
      have hpm1 : p * (m + 1) ≠ 1 := by have := hp.two_le; nlinarith
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero m h).elim, hf_def,
        map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        ite_eq_right_iff.mpr fun h ↦ (hpm0 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hpm1 h).elim, mul_zero, add_zero]
  have hCart_eq : (matCartier p (uniformPart A_ps)).map (PowerSeries.expand p hp_ne) = 1 := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
    simp only [Fin.zero_eta, hY_eq, Matrix.map_apply, matCartier_apply, Matrix.of_apply,
      hcart_f, map_one]; rfl
  have hCart_inv : (((matCartier p (uniformPart A_ps)).map (PowerSeries.expand p hp_ne))⁻¹) = 1 :=
    by rw [hCart_eq]; simp
  have hH0_eq : H₀_lit = Matrix.of fun _ _ ↦ f := by rw [hH₀_lit_def, hCart_inv, mul_one, hY_eq]
  have h00 := congr_fun (congr_fun hF 0) 0; rw [hH0_eq] at h00
  simp only [matEulerDeriv_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, hA_ps_def, hA₀_def,
    lemmPaso0CounterexampleMat_apply] at h00
  rw [← hcE_def, hdf, hf_mul_a] at h00
  have heq_ps : (p : K) • (PowerSeries.expand p hp_ne (F 0 0) * f) =
      ((2 * p : ℕ) : K) • PowerSeries.X := by
    rw [eq_add_of_sub_eq h00.symm, PowerSeries.smul_eq_C_mul PowerSeries.X ((2 * p : ℕ) : K),
      Nat.cast_mul, Nat.cast_two, map_mul, map_ofNat, mul_assoc, ← two_mul]
  have hc0 := congrArg PowerSeries.constantCoeff heq_ps
  simp only [PowerSeries.constantCoeff_smul, map_mul, PowerSeries.constantCoeff_expand,
    PowerSeries.constantCoeff_X, smul_zero, hf_def, map_add, map_one, PowerSeries.constantCoeff_C,
    mul_zero, add_zero, mul_one] at hc0
  have hF0 : PowerSeries.constantCoeff (F 0 0) = 0 :=
    (mul_eq_zero.mp hc0).resolve_left (Nat.cast_ne_zero.mpr hp_ne)
  have hc1 := congrArg (PowerSeries.coeff 1) heq_ps
  have hexp1 : (PowerSeries.expand p hp_ne (F 0 0)).coeff 1 = 0 := by
    rw [PowerSeries.coeff_expand, ite_eq_right_iff.mpr fun h ↦ (hp.not_dvd_one h).elim]
  have hexp0 : (PowerSeries.expand p hp_ne (F 0 0)).coeff 0 = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand, hF0]
  have hprod1 : (PowerSeries.expand p hp_ne (F 0 0) * f).coeff 1 = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]; simp [hexp0, hexp1]
  rw [PowerSeries.coeff_smul, hprod1, smul_zero, PowerSeries.coeff_smul,
    PowerSeries.coeff_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_eq_mul, mul_one] at hc1
  exact Nat.cast_ne_zero.mpr (mul_ne_zero two_ne_zero hp_ne) hc1.symm

local instance instCompleteSpaceOfFiniteDimensionalAntecedent {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] : CompleteSpace K :=
  completeSpace_of_finiteDimensional p K

/-- Non-vacuity witness over $K = \mathbb{Q}_p$ (`⊥`): all standing and local hypotheses of
Lemma 4.3 (`IsFrobeniusField`, `MemMK`, and `matNorm ≤ 1`) are jointly satisfied, while the
literal gauge equation fails. -/
theorem exists_lemm_paso_0_hypotheses_and_literal_false (p : ℕ) [Fact p.Prime] :
    ∃ A₀ : Matrix (Fin 1) (Fin 1) (E0K p (⊥ : IntermediateField ℚ_[p] ℂ_[p])),
      IsFrobeniusField p (⊥ : IntermediateField ℚ_[p] ℂ_[p]) ∧
      MemMK p (⊥ : IntermediateField ℚ_[p] ℂ_[p]) (A₀.map Subtype.val) ∧
      matNorm (A₀.map Subtype.val) ≤ 1 ∧
      let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      let A_ps := A₀.map (e0kToPS p (⊥ : IntermediateField ℚ_[p] ℂ_[p]))
      let H₀_lit := uniformPart A_ps *
        ((matCartier p (uniformPart A_ps)).map (PowerSeries.expand p hp_ne))⁻¹
      ¬ ∃ F : Matrix (Fin 1) (Fin 1) (E0K p (⊥ : IntermediateField ℚ_[p] ℂ_[p])),
          matEulerDeriv H₀_lit =
            (p : (⊥ : IntermediateField ℚ_[p] ℂ_[p])) •
              ((F.map (e0kToPS p ⊥)).map (PowerSeries.expand p hp_ne) * H₀_lit) -
                H₀_lit * A_ps := by
  obtain ⟨hmem, hnorm, hnot⟩ :=
    not_exists_frobBase_literal_lemm_paso_0 p (⊥ : IntermediateField ℚ_[p] ℂ_[p])
  exact ⟨lemmPaso0CounterexampleMat p ⊥, isFrobeniusField_bot p, hmem, hnorm,
    fun ⟨F, hF⟩ ↦ hnot ⟨F.map (e0kToPS p ⊥), hF⟩⟩

end LiteralGaugeDisproof

/-! ### 3. Sharp repaired Lemma 4.3 (`lemm_paso_0`) under standard Lean axioms -/

section RepairedLemma43

/-- Euler derivation $\delta = z \frac{d}{dz}$ restricted to `E0K p K`. -/
noncomputable def e0kEulerDeriv (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (g : E0K p K) : E0K p K :=
  ⟨AnalyticElement.eulerDeriv g.1, eulerDeriv_mem_E0K p g.2⟩

@[simp] theorem coe_e0kEulerDeriv (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (g : E0K p K) :
    (e0kEulerDeriv p K g : EK p K) = AnalyticElement.eulerDeriv g.1 := by rfl

@[simp] theorem e0kToPS_e0kEulerDeriv (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (g : E0K p K) :
    e0kToPS p K (e0kEulerDeriv p K g) = psEulerDeriv K (e0kToPS p K g) :=
  e0kToPS_eulerDeriv p K g

/-- Monomial expansion $z \mapsto z^m$ ($m \ne 0$) as a ring endomorphism of `E0K p K`. -/
noncomputable def e0kExpand (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (m : ℕ) (hm : m ≠ 0) : E0K p K →+* E0K p K where
  toFun g := ⟨AnalyticElement.expand m hm g.1, expand_mem_E0K p m hm g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ f.1 g.1)
  map_mul' f g := Subtype.ext (map_mul _ f.1 g.1)

@[simp] theorem coe_e0kExpand (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (m : ℕ) (hm : m ≠ 0) (g : E0K p K) :
    (e0kExpand p K m hm g : EK p K) = AnalyticElement.expand m hm g.1 := by rfl

@[simp] theorem e0kToPS_e0kExpand (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (m : ℕ) (hm : m ≠ 0) (g : E0K p K) :
    e0kToPS p K (e0kExpand p K m hm g) = PowerSeries.expand m hm (e0kToPS p K g) :=
  e0kToPS_expand p K m hm g

private lemma coe_sum_e0k {α : Type*} (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (s : Finset α) (g : α → E0K p K) :
    ((∑ a ∈ s, g a : E0K p K) : EK p K) = ∑ a ∈ s, (g a : EK p K) := by
  classical
  induction s using Finset.induction_on <;> simp_all
private lemma coe_prod_e0k {α : Type*} (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (s : Finset α) (g : α → E0K p K) :
    ((∏ a ∈ s, g a : E0K p K) : EK p K) = ∏ a ∈ s, (g a : EK p K) := by
  classical
  induction s using Finset.induction_on <;> simp_all

private lemma christolIterMat_map_analyticToPadicComplex (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (EK p K)) (j : ℕ) :
    (christolIterMat A j).map (analyticToPadicComplex K) =
      christolIterMat (A.map (analyticToPadicComplex K)) j := by
  induction j with
  | zero => refine Matrix.ext fun i k ↦ ?_; by_cases hik : i = k <;> simp [hik]
  | succ j ih =>
    rw [christolIterMat_succ, christolIterMat_succ, ← ih]; refine Matrix.ext fun i k ↦ ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, map_sub, map_natCast]
    congr 1
    · rw [← ekToEp_eq_analyticToPadicComplex p K, ← ekToEp_eq_analyticToPadicComplex p K]
      exact ekToEp_eulerDeriv p K (christolIterMat A j i k)
    · refine Finset.sum_congr rfl fun r _ ↦ congrArg (_ * ·) ?_
      by_cases hrk : r = k <;> simp [Matrix.one_apply, hrk]

private lemma christolIterMat_mem_E0K (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} {A : Matrix (Fin n) (Fin n) (EK p K)}
    (hA : ∀ i k, A i k ∈ E0K p K) (j : ℕ) (i k : Fin n) : christolIterMat A j i k ∈ E0K p K := by
  induction j generalizing i k with
  | zero => by_cases hik : i = k <;> simp [hik, (E0K p K).one_mem, (E0K p K).zero_mem]
  | succ j ih =>
    rw [christolIterMat_succ]; simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
    refine (E0K p K).add_mem (eulerDeriv_mem_E0K p (ih i k)) ((E0K p K).sum_mem fun r _ ↦ ?_)
    refine (E0K p K).mul_mem (ih i r) ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (E0K p K).sub_mem (hA r k) ((E0K p K).mul_mem ((E0K p K).natCast_mem j) ?_)
    by_cases hrk : r = k <;> simp [Matrix.one_apply, hrk, (E0K p K).one_mem, (E0K p K).zero_mem]

private lemma norm_christolIterMat_le_one (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (EK p K)} (hAnorm : matNorm A ≤ 1) (j : ℕ) (i k : Fin n) :
    ‖christolIterMat A j i k‖ ≤ 1 := by
  induction j generalizing i k with
  | zero =>
    by_cases hik : i = k <;> simp [hik]
  | succ j ih =>
    rw [christolIterMat_succ, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (AnalyticElement.norm_eulerDeriv_le _).trans (ih i k)
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun r _ ↦ ?_
      rw [norm_mul, ← mul_one (1 : ℝ)]
      refine mul_le_mul (ih i r) ?_ (norm_nonneg _) zero_le_one
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (norm_entry_le_matNorm A r k).trans hAnorm
      · rw [norm_neg, norm_mul, ← mul_one (1 : ℝ)]
        refine mul_le_mul (IsUltrametricDist.norm_natCast_le_one _ j) ?_
          (norm_nonneg _) zero_le_one
        by_cases hrk : r = k <;> simp [Matrix.one_apply, hrk]

private lemma christolIterMat_ps_mul_uniformPart_coeff (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) (E0K p K))
    (hnil : (matEvalZero (A₀.map (e0kToPS p K))) ^ n = 0) (j m : ℕ) :
    let A := A₀.map Subtype.val
    let A_ps := A₀.map (e0kToPS p K)
    let Y := uniformPart A_ps
    let Aj_ps : Matrix (Fin n) (Fin n) K⟦X⟧ :=
      Matrix.of fun i k ↦ e0kToPS p K ⟨christolIterMat A j i k,
        christolIterMat_mem_E0K p K (fun r c ↦ (A₀ r c).2) j i k⟩
    (Aj_ps * Y).map (PowerSeries.coeff m) =
      Y.map (PowerSeries.coeff m) * nilpotentFallingFactorial (matEvalZero A_ps) m j := by
  intro A A_ps Y; dsimp only
  induction j generalizing m with
  | zero =>
    have hA0 : (Matrix.of fun i k : Fin n ↦ e0kToPS p K
        ⟨christolIterMat A 0 i k,
          christolIterMat_mem_E0K p K (fun r c ↦ (A₀ r c).2) 0 i k⟩) = 1 :=
      Matrix.ext fun i k ↦ by
        by_cases hik : i = k
        · subst hik; simp [Matrix.one_apply, show (⟨1, (E0K p K).one_mem⟩ : E0K p K) = 1 from rfl]
        · simp [hik, show (⟨0, (E0K p K).zero_mem⟩ : E0K p K) = 0 from rfl]
    rw [hA0, one_mul, nilpotentFallingFactorial_zero, mul_one]
  | succ j ih =>
    let Aj_ps : Matrix (Fin n) (Fin n) K⟦X⟧ :=
      Matrix.of fun i k ↦ e0kToPS p K ⟨christolIterMat A j i k,
        christolIterMat_mem_E0K p K (fun r c ↦ (A₀ r c).2) j i k⟩
    let Aj1_ps : Matrix (Fin n) (Fin n) K⟦X⟧ :=
      Matrix.of fun i k ↦ e0kToPS p K ⟨christolIterMat A (j + 1) i k,
        christolIterMat_mem_E0K p K (fun r c ↦ (A₀ r c).2) (j + 1) i k⟩
    have hAj1 : Aj1_ps = matEulerDeriv Aj_ps + Aj_ps * (A_ps - (j : K) • 1) := by
      refine Matrix.ext fun i k ↦ ?_
      have h1 : (⟨christolIterMat A (j + 1) i k,
          christolIterMat_mem_E0K p K (fun r c ↦ (A₀ r c).2) (j + 1) i k⟩ : E0K p K) =
          e0kEulerDeriv p K ⟨christolIterMat A j i k,
            christolIterMat_mem_E0K p K (fun r c ↦ (A₀ r c).2) j i k⟩ +
          ∑ r : Fin n, ⟨christolIterMat A j i r,
            christolIterMat_mem_E0K p K (fun r' c ↦ (A₀ r' c).2) j i r⟩ *
              (A₀ r k - (j : E0K p K) * (if r = k then 1 else 0)) := by
        apply Subtype.ext; change christolIterMat A (j + 1) i k = _
        rw [Subalgebra.coe_add, coe_sum_e0k p K, christolIterMat_succ]
        simp only [e0kEulerDeriv, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_sub]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1; dsimp only [A]
        by_cases hrk : r = k <;> simp [Matrix.one_apply, hrk]
      change e0kToPS p K _ = _; rw [h1, map_add, e0kToPS_e0kEulerDeriv, map_sum]
      simp only [Aj_ps, A_ps, matEulerDeriv_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [map_mul, map_sub, map_mul, map_natCast]; congr 2
      by_cases hrk : r = k <;> simp [Matrix.one_apply, hrk, PowerSeries.smul_eq_C_mul]
    have hY_ode : matEulerDeriv Y = A_ps * Y - Y * (matEvalZero A_ps).map PowerSeries.C :=
      matEulerDeriv_uniformPart hnil
    have hB_step : Aj1_ps * Y = matEulerDeriv (Aj_ps * Y) +
        (Aj_ps * Y) * ((matEvalZero A_ps).map PowerSeries.C - (j : K) • 1) := by
      rw [hAj1, add_mul, matEulerDeriv_mul, hY_ode]
      simp only [mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one, mul_assoc]; abel
    change (Aj1_ps * Y).map (PowerSeries.coeff m) = _
    rw [hB_step, nilpotentFallingFactorial_succ]; refine Matrix.ext fun i l ↦ ?_
    rw [Matrix.map_apply, Matrix.add_apply, map_add, matEulerDeriv_apply, coeff_psEulerDeriv]
    have hC_mul : (∑ x : Fin n, ((Aj_ps * Y) i x *
          ((matEvalZero A_ps).map PowerSeries.C -
            (j : K) • (1 : Matrix (Fin n) (Fin n) K⟦X⟧)) x l).coeff m) =
        ∑ x : Fin n, ((Aj_ps * Y) i x).coeff m *
          (matEvalZero A_ps x l - if x = l then (j : K) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hc : ((matEvalZero A_ps).map PowerSeries.C -
          (j : K) • (1 : Matrix (Fin n) (Fin n) K⟦X⟧)) x l =
          PowerSeries.C (matEvalZero A_ps x l - if x = l then (j : K) else 0) := by
        by_cases hxl : x = l <;> simp [hxl, PowerSeries.smul_eq_C_mul, map_sub]
      rw [hc, mul_comm ((Aj_ps * Y) i x), PowerSeries.coeff_C_mul, mul_comm]
    rw [Matrix.mul_apply (M := Aj_ps * Y), map_sum, hC_mul]
    have hdiag : (m : K) * ((Aj_ps * Y) i l).coeff m =
        ∑ x : Fin n, ((Aj_ps * Y) i x).coeff m * (if x = l then (m : K) else 0) := by
      rw [Finset.sum_eq_single l (fun x _ hxl ↦ by simp [hxl]) (by simp)]; simp [mul_comm]
    rw [hdiag, ← Finset.sum_add_distrib]; simp_rw [← mul_add]
    have hih_x : ∀ x : Fin n, ((Aj_ps * Y) i x).coeff m =
        (Y.map (PowerSeries.coeff m) * nilpotentFallingFactorial (matEvalZero A_ps) m j) i x :=
      fun x ↦ by simpa [Matrix.map_apply] using congr_fun (congr_fun (ih m) i) x
    simp_rw [hih_x]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; simp_rw [mul_assoc]; rw [← Finset.mul_sum]
    refine congrArg ((Y i r).coeff m * ·) (Finset.sum_congr rfl fun x _ ↦
      congrArg (nilpotentFallingFactorial (matEvalZero A_ps) m j r x * ·) ?_)
    by_cases hxl : x = l
    · subst hxl
      simp only [↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]; ring
    · simp only [hxl, ↓reduceIte, zero_add, sub_zero, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hxl, smul_eq_mul, mul_zero]

private lemma norm_det_e0k_le_one (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (E0K p K)} (hM : matNorm (M.map Subtype.val) ≤ 1) :
    ‖(M.det : EK p K)‖ ≤ 1 := by
  rw [Matrix.det_apply, coe_sum_e0k p K]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ ↦ ?_
  have hunit : ‖((Equiv.Perm.sign σ : ℤ) • (∏ i : Fin n, M (σ i) i) : E0K p K).1‖ =
      ‖(∏ i : Fin n, (M (σ i) i : EK p K))‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1, coe_prod_e0k p K]
  rw [Units.smul_def, hunit]
  have hprod : ∀ s : Finset (Fin n), ‖∏ i ∈ s, (M (σ i) i : EK p K)‖ ≤ 1 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.prod_cons, norm_mul, ← mul_one (1 : ℝ)]
      exact mul_le_mul ((matNorm_le_iff zero_le_one).mp hM (σ a) a) ih (norm_nonneg _) zero_le_one
  exact hprod Finset.univ
private lemma tendsto_sum_finset {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter ℕ} (s : Finset α) {f : α → ℕ → β} {g : α → β}
    (h : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun N ↦ ∑ a ∈ s, f a N) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
private lemma exists_frobLimG0_of_memMK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) (E0K p K))
    (hA : MemMK p K (A₀.map Subtype.val)) (hAnorm : matNorm (A₀.map Subtype.val) ≤ 1) :
    ∃ G₀ : Matrix (Fin n) (Fin n) (E0K p K),
      matNorm (G₀.map Subtype.val) ≤ 1 ∧
      G₀.map (e0kToPS p K) * uniformPart (A₀.map (e0kToPS p K)) =
        (matCartier p (uniformPart (A₀.map (e0kToPS p K)))).map
          (PowerSeries.expand p (Fact.out : p.Prime).ne_zero) := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set A_ps := A₀.map (e0kToPS p K) with hA_ps_def; let A := A₀.map Subtype.val
  obtain ⟨_, hA_nil, hsol⟩ := (memMK_iff p K A).mp hA
  have hnil : (matEvalZero A_ps) ^ n = 0 := by
    have heq : matEvalZero A_ps = A.map analyticEvalZero := Matrix.ext fun i k ↦ by
      simp only [hA_ps_def, A, matEvalZero_apply, Matrix.map_apply, constantCoeff_e0kToPS,
        analyticEvalZero_apply, AnalyticElement.toAmice_apply]
    rw [heq]; exact hA_nil
  set Y := uniformPart A_ps with hY_def
  set Mexp := (matCartier p Y).map (PowerSeries.expand p hp_ne) with hMexp_def
  have htend : ∀ i k : Fin n, Tendsto (fun j : ℕ ↦ ‖christolIterMat A j i k‖) atTop (𝓝 0) :=
    fun i k ↦ (tendsto_norm_christolIterMat_apply_zero p hsol i k).congr fun j ↦ by
      rw [← christolIterMat_map_analyticToPadicComplex, Matrix.map_apply,
        norm_analyticToPadicComplex]
  let term (j : ℕ) (i k : Fin n) : EK p K := christolCoeffK p K j • christolIterMat A j i k
  have hterm_norm : ∀ j i k, ‖term j i k‖ ≤ ‖christolIterMat A j i k‖ := fun j i k ↦ by
    dsimp [term]; rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_christolCoeffK_le_one p K j)
  have hterm_le1 : ∀ j i k, ‖term j i k‖ ≤ 1 := fun j i k ↦
    (hterm_norm j i k).trans (norm_christolIterMat_le_one p K hAnorm j i k)
  let partSum (N : ℕ) (i k : Fin n) : EK p K := ∑ j ∈ Finset.range N, term j i k
  have hcauchy : ∀ i k : Fin n, CauchySeq (fun N ↦ partSum N i k) := fun i k ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (htend i k) (ε / 2) (half_pos hε)
    refine ⟨M, fun a ha b hb ↦ ?_⟩
    have hdiff : ∀ u v : ℕ, M ≤ u → u ≤ v → ‖partSum v i k - partSum u i k‖ < ε :=
      fun u v hMu huv ↦ by
        dsimp [partSum]; rw [← Finset.sum_Ico_eq_sub _ huv]
        refine lt_of_le_of_lt
          (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun j hj ↦ ?_)
          (half_lt_self hε)
        have hlt := hM j (hMu.trans (Finset.mem_Ico.mp hj).1)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        exact (hterm_norm j i k).trans hlt.le
    rcases le_total a b with hab | hba
    · rw [dist_comm, dist_eq_norm]; exact hdiff a b ha hab
    · rw [dist_eq_norm]; exact hdiff b a hb hba
  choose gEntry hgEntry using fun i k : Fin n ↦ cauchySeq_tendsto_of_complete (hcauchy i k)
  have hg_mem : ∀ i k : Fin n, gEntry i k ∈ E0K p K := fun i k ↦
    (Subalgebra.isClosed_topologicalClosure _).mem_of_tendsto (hgEntry i k)
      (Eventually.of_forall fun _ ↦ (E0K p K).sum_mem fun j _ ↦
        Subalgebra.smul_mem (E0K p K)
          (christolIterMat_mem_E0K p K (fun r c ↦ (A₀ r c).2) j i k) _)
  have hg_norm : ∀ i k : Fin n, ‖gEntry i k‖ ≤ 1 := fun i k ↦
    le_of_tendsto ((continuous_norm.tendsto _).comp (hgEntry i k))
      (Eventually.of_forall fun _ ↦
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ hterm_le1 j i k)
  let G_lim : Matrix (Fin n) (Fin n) (E0K p K) := Matrix.of fun i k ↦ ⟨gEntry i k, hg_mem i k⟩
  refine ⟨G_lim, (matNorm_le_iff zero_le_one).mpr fun i k ↦ hg_norm i k, ?_⟩
  refine Matrix.ext fun i l ↦ PowerSeries.ext fun m ↦ ?_
  have hcoeff_cont : ∀ d : ℕ, Continuous (fun f : EK p K ↦ f.val.coeff (d : ℤ)) := fun d ↦
    Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ by
      rw [dist_eq_norm] at hg ⊢; rw [← AmiceRing.coeff_sub]
      exact (AmiceRing.norm_coeff_le_norm (g - f).val d).trans_lt hg⟩
  let G_N (N : ℕ) : Matrix (Fin n) (Fin n) K⟦X⟧ :=
    ∑ j ∈ Finset.range N, christolCoeffK p K j •
      Matrix.of fun r c ↦ e0kToPS p K ⟨christolIterMat A j r c,
        christolIterMat_mem_E0K p K (fun u v ↦ (A₀ u v).2) j r c⟩
  have hlim_lhs : Tendsto (fun N : ℕ ↦ ((G_N N * Y) i l).coeff m) atTop
      (𝓝 (((G_lim.map (e0kToPS p K) * Y) i l).coeff m)) := by
    simp only [Matrix.mul_apply, map_sum, PowerSeries.coeff_mul]
    refine tendsto_sum_finset _ fun r _ ↦ tendsto_sum_finset _ fun uv _ ↦
      Tendsto.mul ?_ tendsto_const_nhds
    rw [Matrix.map_apply, coeff_e0kToPS]; dsimp only [G_lim]; rw [Matrix.of_apply]
    refine (((hcoeff_cont uv.1).tendsto (gEntry i r)).comp (hgEntry i r)).congr fun N ↦ ?_
    simp only [Function.comp_apply, G_N, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      map_sum, PowerSeries.coeff_smul, coeff_e0kToPS, partSum, term]
    let clm : EK p K →ₗ[K] K :=
      { toFun := fun f ↦ f.val.coeff (uv.1 : ℤ), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    exact map_sum clm (fun j ↦ term j i r) (Finset.range N)
  have hGN_eq : ∀ N : ℕ, ((G_N N * Y) i l).coeff m = (Y.map (PowerSeries.coeff m) *
      ∑ j ∈ Finset.range N,
        christolCoeffK p K j • nilpotentFallingFactorial (matEvalZero A_ps) m j) i l :=
    fun N ↦ congr_fun (congr_fun (show (G_N N * Y).map (PowerSeries.coeff m) = _ by
      dsimp only [G_N]; rw [Finset.sum_mul, Finset.mul_sum]; refine Matrix.ext fun u v ↦ ?_
      simp only [Matrix.map_apply, Matrix.sum_apply, map_sum, smul_mul_assoc,
        Matrix.smul_apply, PowerSeries.coeff_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hY_def, hA_ps_def]
      have hstep := congr_fun (congr_fun
        (christolIterMat_ps_mul_uniformPart_coeff p K A₀ (hA_ps_def ▸ hnil) j m) u) v
      simpa [Matrix.mul_smul, Matrix.smul_apply] using
        congrArg (christolCoeffK p K j • ·) hstep) i) l
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ((G_N N * Y) i l).coeff m) atTop
      (𝓝 ((Y.map (PowerSeries.coeff m) *
        (if p ∣ m then (1 : Matrix (Fin n) (Fin n) K) else 0)) i l)) := by
    simp_rw [hGN_eq]
    have hsum_mat := (summable_christolCoeffK_smul_nilpotentFallingFactorial p hnil m).hasSum
    rw [← tsum_christolCoeffK_smul_nilpotentFallingFactorial p hnil m]
    have hcont_mul : Continuous (fun X : Matrix (Fin n) (Fin n) K ↦
        (Y.map (PowerSeries.coeff m) * X) i l) := by fun_prop
    exact (hcont_mul.tendsto _).comp hsum_mat.tendsto_sum_nat
  rw [tendsto_nhds_unique hlim_lhs hlim_rhs, hMexp_def]
  simp only [Matrix.map_apply, matCartier_apply]
  by_cases hpm : p ∣ m
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hpm).elim, mul_one, Matrix.map_apply,
      PowerSeries.coeff_expand, ite_eq_left_iff.mpr fun h ↦ (h hpm).elim,
      PowerSeries.coeff_cartier, add_zero, Nat.mul_div_cancel' hpm]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hpm h).elim, mul_zero, Matrix.zero_apply,
      PowerSeries.coeff_expand, ite_eq_right_iff.mpr fun h ↦ (hpm h).elim]
private lemma adjugate_inv_mul_eq_one {R : Type*} [CommRing R] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) R) {d : R} (hd : d * G.det = 1) :
    G * G.adjugate.map (d * ·) = 1 ∧ G.adjugate.map (d * ·) * G = 1 := by
  refine ⟨Matrix.ext fun i k ↦ ?_, Matrix.ext fun i k ↦ ?_⟩
  · have hadj := congr_fun (congr_fun (Matrix.mul_adjugate G) i) k
    rw [Matrix.mul_apply]; simp only [Matrix.map_apply]
    have hpull : ∑ r : Fin n, G i r * (d * G.adjugate r k) = d * (G * G.adjugate) i k := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ mul_left_comm (G i r) d (G.adjugate r k)
    rw [hpull, hadj, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hd, one_mul]
  · have hadj := congr_fun (congr_fun (Matrix.adjugate_mul G) i) k
    rw [Matrix.mul_apply]; simp only [Matrix.map_apply]
    have hpull : ∑ r : Fin n, (d * G.adjugate i r) * G r k = d * (G.adjugate * G) i k := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ mul_assoc d (G.adjugate i r) (G r k)
    rw [hpull, hadj, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hd, one_mul]
private lemma adjugate_exists_det_entries {R : Type*} [CommRing R] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) R) (i k : Fin n) :
    ∃ B : Matrix (Fin n) (Fin n) R, G.adjugate i k = B.det ∧
      ∀ r c : Fin n, B r c = 0 ∨ B r c = 1 ∨ B r c = G r c := by
  classical
  refine ⟨G.updateRow k (Pi.single i 1), Matrix.adjugate_apply G i k, fun r c ↦ ?_⟩
  rw [Matrix.updateRow_apply]; split_ifs
  · rw [Pi.single_apply]; split_ifs <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl]
  · exact Or.inr (Or.inr rfl)
private lemma e0kToPS_map_mul (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) (E0K p K)) :
    (X * Y).map (e0kToPS p K) = X.map (e0kToPS p K) * Y.map (e0kToPS p K) :=
  Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
private lemma e0kToPS_map_one (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} : (1 : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) = 1 :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> [exact map_one _; exact map_zero _]
private lemma e0kToPS_map_add (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) (E0K p K)) :
    (X + Y).map (e0kToPS p K) = X.map (e0kToPS p K) + Y.map (e0kToPS p K) :=
  Matrix.ext fun i j ↦ map_add (e0kToPS p K) (X i j) (Y i j)
private lemma e0kToPS_map_sub (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) (E0K p K)) :
    (X - Y).map (e0kToPS p K) = X.map (e0kToPS p K) - Y.map (e0kToPS p K) :=
  Matrix.ext fun i j ↦ map_sub (e0kToPS p K) (X i j) (Y i j)
private lemma e0kToPS_map_smul (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} (c : K) (X : Matrix (Fin n) (Fin n) (E0K p K)) :
    (c • X).map (e0kToPS p K) = c • X.map (e0kToPS p K) :=
  Matrix.ext fun i j ↦ map_smul (e0kToPS p K) c (X i j)
private lemma e0kToPS_map_e0kEulerDeriv (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} (X : Matrix (Fin n) (Fin n) (E0K p K)) :
    (X.map (e0kEulerDeriv p K)).map (e0kToPS p K) = matEulerDeriv (X.map (e0kToPS p K)) :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, Matrix.map_apply, matEulerDeriv_apply, Matrix.map_apply,
      e0kToPS_e0kEulerDeriv]
private lemma e0kToPS_map_e0kExpand (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} (q : ℕ) (hq : q ≠ 0) (X : Matrix (Fin n) (Fin n) (E0K p K)) :
    (X.map (e0kExpand p K q hq)).map (e0kToPS p K) =
      (X.map (e0kToPS p K)).map (PowerSeries.expand q hq) :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, e0kToPS_e0kExpand]
private lemma eq_of_e0kToPS_map_eq (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {n : ℕ} {X Y : Matrix (Fin n) (Fin n) (E0K p K)}
    (h : X.map (e0kToPS p K) = Y.map (e0kToPS p K)) : X = Y :=
  Matrix.ext fun i j ↦ e0kToPS_injective p K (by
    have hij := congr_fun (congr_fun h i) j; rwa [Matrix.map_apply, Matrix.map_apply] at hij)
private lemma mat_right_inv_ode_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (H G A B dH dG : Matrix (Fin n) (Fin n) S) (c : R) (hHG : H * G = 1) (hGH : G * H = 1)
    (hd1 : dH * G + H * dG = 0) (hdG : dG = c • (B * G) - G * A) :
    dH = A * H - c • (H * B) := by
  have h1 := congrArg (· * H) (eq_neg_of_add_eq_zero_left hd1)
  rw [mul_assoc dH G H, hGH, mul_one, hdG, neg_mul, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc, mul_assoc H (B * G) H, mul_assoc B G H, hGH, mul_one, ← mul_assoc H G A, hHG,
    one_mul, neg_sub] at h1; exact h1
private lemma norm_adjugate_scale_e0k_le_one (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    {G₀ : Matrix (Fin n) (Fin n) (E0K p K)} (hG₀_norm : matNorm (G₀.map Subtype.val) ≤ 1)
    {d : E0K p K} (hd : ‖(d : EK p K)‖ = 1) :
    matNorm ((G₀.adjugate.map (d * ·)).map Subtype.val) ≤ 1 := by
  have hmul_le : ∀ x y : E0K p K, ‖(x : EK p K)‖ = 1 → ‖(y : EK p K)‖ ≤ 1 → ‖(x * y).1‖ ≤ 1 :=
    fun x y hx hy ↦ by
      have hx' : ‖x.1‖ = 1 := hx; have hy' : ‖y.1‖ ≤ 1 := hy
      change ‖x.1 * y.1‖ ≤ 1; rw [norm_mul, hx', one_mul]; exact hy'
  refine (matNorm_le_iff zero_le_one).mpr fun i k ↦ ?_
  obtain ⟨B, hB_det, hB_ent⟩ := adjugate_exists_det_entries G₀ i k
  rw [Matrix.map_apply, Matrix.map_apply, hB_det]
  refine hmul_le d B.det hd (norm_det_e0k_le_one p K (M := B) ((matNorm_le_iff zero_le_one).mpr
    fun r c ↦ ?_))
  rw [Matrix.map_apply]; rcases hB_ent r c with h0 | h1 | hG
  · rw [h0]; change ‖(0 : EK p K)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
  · rw [h1]; change ‖(1 : EK p K)‖ ≤ 1; rw [norm_one]
  · rw [hG]; exact (matNorm_le_iff zero_le_one).mp hG₀_norm r c
private lemma exists_frobGauges_of_memMK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) (E0K p K))
    (hA : MemMK p K (A₀.map Subtype.val)) (hAnorm : matNorm (A₀.map Subtype.val) ≤ 1) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero; let A_ps := A₀.map (e0kToPS p K)
    ∃ (G₀ H₀ : Matrix (Fin n) (Fin n) (E0K p K)),
      (matEvalZero A_ps) ^ n = 0 ∧ G₀ * H₀ = 1 ∧ H₀ * G₀ = 1 ∧
      matNorm (G₀.map Subtype.val) ≤ 1 ∧ matNorm (H₀.map Subtype.val) ≤ 1 ∧
      G₀.map (e0kToPS p K) =
        (matCartier p (uniformPart A_ps)).map (PowerSeries.expand p hp_ne) *
          (uniformPart A_ps)⁻¹ := by
  dsimp only; have hp : p.Prime := Fact.out; have hp_ne : p ≠ 0 := hp.ne_zero
  obtain ⟨A_ps, hA_ps_def⟩ : ∃ A_ps, A_ps = A₀.map (e0kToPS p K) := ⟨_, rfl⟩
  obtain ⟨_, hA_nil, _⟩ := (memMK_iff p K (A₀.map Subtype.val)).mp hA
  have hnil : (matEvalZero A_ps) ^ n = 0 := by
    have heq : matEvalZero A_ps = (A₀.map Subtype.val).map analyticEvalZero :=
      Matrix.ext fun i k ↦ by
        simp only [hA_ps_def, matEvalZero_apply, Matrix.map_apply, constantCoeff_e0kToPS,
          analyticEvalZero_apply, AnalyticElement.toAmice_apply]
    rw [heq]; exact hA_nil
  obtain ⟨Y, hY_def⟩ : ∃ Y, Y = uniformPart A_ps := ⟨_, rfl⟩
  obtain ⟨Mexp, hMexp_def⟩ :
      ∃ Mexp, Mexp = (matCartier p Y).map (PowerSeries.expand p hp_ne) := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀_norm, hG₀_mul_Y⟩ := exists_frobLimG0_of_memMK p K A₀ hA hAnorm
  rw [← hA_ps_def, ← hY_def, ← hMexp_def] at hG₀_mul_Y
  have hG₀_ps : G₀.map (e0kToPS p K) = Mexp * Y⁻¹ := by
    have h1 := congrArg (· * Y⁻¹) hG₀_mul_Y
    rwa [mul_assoc, hY_def, Matrix.mul_nonsing_inv _ (isUnit_det_uniformPart A_ps), mul_one,
      ← hY_def] at h1
  have hG₀_eval0 : matEvalZero (G₀.map (e0kToPS p K)) = 1 := by
    have hm := congrArg matEvalZero (Matrix.mul_nonsing_inv _ (isUnit_det_uniformPart A_ps))
    rw [matEvalZero_mul, matEvalZero_uniformPart, one_mul, ← hY_def, matEvalZero_one] at hm
    rw [hG₀_ps, matEvalZero_mul, hMexp_def, hY_def, matEvalZero_map_expand, matEvalZero_matCartier,
      matEvalZero_uniformPart, ← hY_def, hm, mul_one]
  have hdet_const : PowerSeries.constantCoeff (e0kToPS p K G₀.det) = 1 := by
    have h1 : (e0kToPS p K).toRingHom G₀.det = ((e0kToPS p K).toRingHom.mapMatrix G₀).det :=
      (e0kToPS p K).toRingHom.map_det G₀
    have h2 : (PowerSeries.constantCoeff (R := K)).mapMatrix
        ((e0kToPS p K).toRingHom.mapMatrix G₀) = matEvalZero (G₀.map (e0kToPS p K)) :=
      Matrix.ext fun i k ↦ by
        rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, matEvalZero_apply, Matrix.map_apply]
        rfl
    change PowerSeries.constantCoeff ((e0kToPS p K).toRingHom G₀.det) = 1
    rw [h1, (PowerSeries.constantCoeff (R := K)).map_det, h2, hG₀_eval0, Matrix.det_one]
  have hdet_inv := inv_mem_E0K_of_norm_constantCoeff_eq_one p (norm_det_e0k_le_one p K hG₀_norm)
    (by rw [hdet_const, norm_one])
  obtain ⟨detInv, hdetInv_def⟩ :
      ∃ detInv : E0K p K, detInv = ⟨(G₀.det : EK p K)⁻¹, hdet_inv.2.2⟩ := ⟨_, rfl⟩
  have hinv_e0k : ∀ (g : E0K p K) (h0 : (g : EK p K) ≠ 0) (hm : (g : EK p K)⁻¹ ∈ E0K p K),
      (⟨(g : EK p K)⁻¹, hm⟩ : E0K p K) * g = 1 := fun _ h0 _ ↦ Subtype.ext (inv_mul_cancel₀ h0)
  have hinv_mul_det : detInv * G₀.det = 1 :=
    hdetInv_def ▸ hinv_e0k G₀.det hdet_inv.1 hdet_inv.2.2
  obtain ⟨H₀, hH₀_def⟩ :
      ∃ H₀ : Matrix (Fin n) (Fin n) (E0K p K), H₀ = G₀.adjugate.map (detInv * ·) := ⟨_, rfl⟩
  obtain ⟨hGH, hHG⟩ : G₀ * H₀ = 1 ∧ H₀ * G₀ = 1 := by
    rw [hH₀_def]; exact adjugate_inv_mul_eq_one G₀ hinv_mul_det
  have hH₀_norm : matNorm (H₀.map Subtype.val) ≤ 1 := by
    rw [hH₀_def]; refine norm_adjugate_scale_e0k_le_one p K hG₀_norm ?_
    rw [hdetInv_def]; change ‖((G₀.det : EK p K))⁻¹‖ = 1; rw [norm_inv, hdet_inv.2.1, inv_one]
  refine ⟨G₀, H₀, hA_ps_def ▸ hnil, hGH, hHG, hG₀_norm, hH₀_norm, ?_⟩
  rw [← hA_ps_def, ← hY_def, ← hMexp_def]; exact hG₀_ps
private lemma left_inv_eq_of_mul_inv {R : Type*} [Ring R] {M Y Minv Yinv G H : R}
    (hG : G = M * Yinv) (hY : Yinv * Y = 1) (hM : M * Minv = 1) (hHG : H * G = 1) :
    H = Y * Minv := by
  have h1 : G * (Y * Minv) = 1 := by
    rw [hG, mul_assoc M Yinv (Y * Minv), ← mul_assoc Yinv Y Minv, hY, one_mul, hM]
  rw [← mul_one H, ← h1, ← mul_assoc, hHG, one_mul]
private lemma mat_frobW_eq {K S : Type*} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    {c : K} (hc : c ≠ 0) {dG G H A B : Matrix (Fin n) (Fin n) S}
    (hdG : dG = c • (B * G) - G * A) (hGH : G * H = 1) :
    c⁻¹ • (dG * H + G * A * H) = B := by
  rw [hdG, sub_mul, sub_add_cancel, smul_mul_assoc, mul_assoc B G H, hGH, mul_one,
    inv_smul_smul₀ hc]
private lemma exists_frobBaseMat_of_gauges (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    {A₀ G₀ H₀ : Matrix (Fin n) (Fin n) (E0K p K)}
    (hnil : (matEvalZero (A₀.map (e0kToPS p K))) ^ n = 0)
    (hGH : G₀ * H₀ = 1) (hHG : H₀ * G₀ = 1)
    (hG₀_ps : G₀.map (e0kToPS p K) =
      (matCartier p (uniformPart (A₀.map (e0kToPS p K)))).map
        (PowerSeries.expand p (Fact.out : p.Prime).ne_zero) *
        (uniformPart (A₀.map (e0kToPS p K)))⁻¹) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero; let A_ps := A₀.map (e0kToPS p K)
    H₀.map (e0kToPS p K) =
      uniformPart A_ps * ((matCartier p (uniformPart A_ps)).map (PowerSeries.expand p hp_ne))⁻¹ ∧
      ∃ F : Matrix (Fin n) (Fin n) (E0K p K), F.map (e0kToPS p K) = frobBaseMat p A_ps ∧
        G₀.map (e0kEulerDeriv p K) = (p : K) • (F.map (e0kExpand p K p hp_ne) * G₀) - G₀ * A₀ ∧
        H₀.map (e0kEulerDeriv p K) = A₀ * H₀ - (p : K) • (H₀ * F.map (e0kExpand p K p hp_ne)) := by
  dsimp only; have hp : p.Prime := Fact.out; have hp_ne : p ≠ 0 := hp.ne_zero
  have hGH_ps : G₀.map (e0kToPS p K) * H₀.map (e0kToPS p K) = 1 := by
    rw [← e0kToPS_map_mul, hGH, e0kToPS_map_one]
  have hHG_ps : H₀.map (e0kToPS p K) * G₀.map (e0kToPS p K) = 1 := by
    rw [← e0kToPS_map_mul, hHG, e0kToPS_map_one]
  have hH₀_ps : H₀.map (e0kToPS p K) = uniformPart (A₀.map (e0kToPS p K)) *
      ((matCartier p (uniformPart (A₀.map (e0kToPS p K)))).map (PowerSeries.expand p hp_ne))⁻¹ :=
    left_inv_eq_of_mul_inv hG₀_ps (Matrix.nonsing_inv_mul _ (isUnit_det_uniformPart _))
      (Matrix.mul_nonsing_inv _ (isUnit_det_map_expand_matCartier_uniformPart p hp_ne _)) hHG_ps
  have hsubst : ∀ (X : Matrix (Fin n) (Fin n) K⟦X⟧),
      matEulerDeriv X = (p : K) •
        ((frobBaseMat p (A₀.map (e0kToPS p K))).map (PowerSeries.expand p hp_ne) * X) -
          X * A₀.map (e0kToPS p K) → X = G₀.map (e0kToPS p K) →
      matEulerDeriv (G₀.map (e0kToPS p K)) = (p : K) •
        ((frobBaseMat p (A₀.map (e0kToPS p K))).map (PowerSeries.expand p hp_ne) *
          G₀.map (e0kToPS p K)) - G₀.map (e0kToPS p K) * A₀.map (e0kToPS p K) := by
    rintro _ h rfl; exact h
  have hG_ode := hsubst _ (matEulerDeriv_map_expand_matCartier_mul_inv p hp_ne hnil) hG₀_ps.symm
  obtain ⟨W, hW_def⟩ : ∃ W : Matrix (Fin n) (Fin n) (E0K p K),
      W = (p : K)⁻¹ • (G₀.map (e0kEulerDeriv p K) * H₀ + G₀ * A₀ * H₀) := ⟨_, rfl⟩
  obtain ⟨F, hF_def⟩ : ∃ F : Matrix (Fin n) (Fin n) (E0K p K), F = W.map (e0kCartier p) := ⟨_, rfl⟩
  have hW_ps : W.map (e0kToPS p K) =
      (frobBaseMat p (A₀.map (e0kToPS p K))).map (PowerSeries.expand p hp_ne) := by
    rw [hW_def, e0kToPS_map_smul, e0kToPS_map_add, e0kToPS_map_mul, e0kToPS_map_mul,
      e0kToPS_map_mul, e0kToPS_map_e0kEulerDeriv]
    exact mat_frobW_eq (Nat.cast_ne_zero.mpr hp_ne) hG_ode hGH_ps
  have hF_ps : F.map (e0kToPS p K) = frobBaseMat p (A₀.map (e0kToPS p K)) := by
    refine Matrix.ext fun i k ↦ PowerSeries.ext fun m ↦ ?_
    rw [Matrix.map_apply, hF_def, Matrix.map_apply, e0kToPS_e0kCartier, PowerSeries.coeff_cartier,
      add_zero]
    have hw := congr_fun (congr_fun hW_ps i) k; rw [Matrix.map_apply, Matrix.map_apply] at hw
    rw [hw, PowerSeries.coeff_expand, ite_eq_left_iff.mpr fun h ↦ (h ⟨m, rfl⟩).elim,
      Nat.mul_div_cancel_left m hp.pos]
  have hF_exp : (F.map (e0kExpand p K p hp_ne)).map (e0kToPS p K) =
      (frobBaseMat p (A₀.map (e0kToPS p K))).map (PowerSeries.expand p hp_ne) :=
    (e0kToPS_map_e0kExpand p K p hp_ne F).trans
      (congrArg (fun M ↦ M.map (PowerSeries.expand p hp_ne)) hF_ps)
  refine ⟨hH₀_ps, F, hF_ps, eq_of_e0kToPS_map_eq p K ?_, eq_of_e0kToPS_map_eq p K ?_⟩
  · rw [e0kToPS_map_e0kEulerDeriv, e0kToPS_map_sub, e0kToPS_map_smul, e0kToPS_map_mul,
      e0kToPS_map_mul, hF_exp]
    exact hG_ode
  · rw [e0kToPS_map_e0kEulerDeriv, e0kToPS_map_sub, e0kToPS_map_mul, e0kToPS_map_smul,
      e0kToPS_map_mul, hF_exp]
    have hd1 : matEulerDeriv (H₀.map (e0kToPS p K)) * G₀.map (e0kToPS p K) +
        H₀.map (e0kToPS p K) * matEulerDeriv (G₀.map (e0kToPS p K)) = 0 := by
      rw [← matEulerDeriv_mul, hHG_ps, matEulerDeriv_one]
    exact mat_right_inv_ode_eq _ _ _ _ _ _ (p : K) hHG_ps hGH_ps hd1 hG_ode

/-- **Sharp repaired Lemma 2** (`lemm_paso_0`, `arXiv:2502.00768v3`, lines 707–782), proved
strictly under **standard Lean axioms**:
for any $A_0 \in M_n(E_{0, K})$ satisfying $A_0 \in \mathcal{M}_K$ and $\lVert A_0 \rVert \le 1$,
both $G_0 = \Lambda_p(Y_A)(z^p) Y_A^{-1}$ and its inverse $H_0 = Y_A (\Lambda_p(Y_A)(z^p))^{-1}$
belong to $\mathrm{GL}_n(E_{0, K})$ with entrywise Gauss norm at most $1$, and
$F = \mathrm{frobBaseMat}(p, A)$ belongs to $M_n(E_{0, K})$ and satisfies both
$\delta G_0 = p F(z^p) G_0 - G_0 A_0$ and $\delta H_0 = A_0 H_0 - p H_0 F(z^p)$. -/
theorem exists_frobBase_and_gauges_of_memMK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) (E0K p K))
    (hA : MemMK p K (A₀.map Subtype.val)) (hAnorm : matNorm (A₀.map Subtype.val) ≤ 1) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero; let A_ps := A₀.map (e0kToPS p K)
    ∃ (G₀ H₀ : Matrix (Fin n) (Fin n) (E0K p K)) (F : Matrix (Fin n) (Fin n) (E0K p K)),
      G₀ * H₀ = 1 ∧ H₀ * G₀ = 1 ∧
      matNorm (G₀.map Subtype.val) ≤ 1 ∧ matNorm (H₀.map Subtype.val) ≤ 1 ∧
      G₀.map (e0kToPS p K) =
        (matCartier p (uniformPart A_ps)).map (PowerSeries.expand p hp_ne) *
          (uniformPart A_ps)⁻¹ ∧
      H₀.map (e0kToPS p K) =
        uniformPart A_ps *
          ((matCartier p (uniformPart A_ps)).map (PowerSeries.expand p hp_ne))⁻¹ ∧
      F.map (e0kToPS p K) = frobBaseMat p A_ps ∧
      G₀.map (e0kEulerDeriv p K) =
        (p : K) • (F.map (e0kExpand p K p hp_ne) * G₀) - G₀ * A₀ ∧
      H₀.map (e0kEulerDeriv p K) =
        A₀ * H₀ - (p : K) • (H₀ * F.map (e0kExpand p K p hp_ne)) := by
  dsimp only
  obtain ⟨G₀, H₀, hnil, hGH, hHG, hG₀_norm, hH₀_norm, hG₀_ps⟩ :=
    exists_frobGauges_of_memMK p K A₀ hA hAnorm
  obtain ⟨hH₀_ps, F, hF_ps, hG₀_ode, hH₀_ode⟩ :=
    exists_frobBaseMat_of_gauges p K hnil hGH hHG hG₀_ps
  exact ⟨G₀, H₀, F, hGH, hHG, hG₀_norm, hH₀_norm, hG₀_ps, hH₀_ps, hF_ps, hG₀_ode, hH₀_ode⟩

end RepairedLemma43

/-! ### 4. Proposition 4.4 (`lemm_paso_base`), Corollary 4.5 (`prop_ant`), and Theorem 3.1(i) -/

section AntecedentTowerAndIntegrality

private lemma norm_eulerCompanion_le_one_of_memMK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} (a : Fin n → E0K p K)
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) :
    matNorm ((eulerCompanion a).map Subtype.val) ≤ 1 := by
  have hcomp : (eulerCompanion a).map Subtype.val = eulerCompanion (fun j ↦ (a j : EK p K)) :=
    Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, eulerCompanion_apply]; split_ifs <;> simp
  rw [hcomp, matNorm_eulerCompanion_le_one_iff]; intro j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 j
  · have heq : ((eulerCompanion a).map Subtype.val).map (analyticToPadicComplex K) =
        eulerCompanion (fun j ↦ analyticToPadicComplex K (a j).1) :=
      Matrix.ext fun i k ↦ by simp only [Matrix.map_apply, eulerCompanion_apply]; split_ifs <;> simp
    have hsol := heq ▸ ((memMK_iff p K _).mp hA).2.2
    rw [← norm_analyticToPadicComplex K (a j).1]
    exact norm_eulerCompanion_le_one_of_hasGenericDiscSolution hn hsol j

/-- Frobenius antecedent coefficient tuple $a_1 \in (E_{0, K})^n$ of a MOM tuple $a \in
(E_{0, K})^n$ whose companion matrix lies in $\mathcal{M}_K$ (defaulting to `a` outside). -/
noncomputable def frobAntecedentE0K (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} [NeZero n] (a : Fin n → E0K p K) : Fin n → E0K p K := by
  classical
  exact if h : IsMomAtZero (fun j ↦ e0kToPS p K (a j)) ∧
      MemMK p K ((eulerCompanion a).map Subtype.val) then
    let F := (exists_frobBase_and_gauges_of_memMK p K (eulerCompanion a) h.2
      (norm_eulerCompanion_le_one_of_memMK p K a h.2)).choose_spec.choose_spec.choose
    fun j ↦ -(((p : K)⁻¹ ^ (n - 1 - (j : ℕ))) •
      F ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ j)
  else a

/-- Analytic-element passage matrix $\widetilde{H}_1 = Y_A (\Lambda_p(Y_A)(z^p))^{-1} D_p \in
\mathrm{GL}_n(E_{0, K})$ attached to $a \in (E_{0, K})^n$ (defaulting to `1` outside). -/
noncomputable def frobPassageE0K (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ}
    (a : Fin n → E0K p K) : (Matrix (Fin n) (Fin n) (E0K p K))ˣ := by
  classical
  exact if h : IsMomAtZero (fun j ↦ e0kToPS p K (a j)) ∧
      MemMK p K ((eulerCompanion a).map Subtype.val) then
    let spec := exists_frobBase_and_gauges_of_memMK p K (eulerCompanion a) h.2
      (norm_eulerCompanion_le_one_of_memMK p K a h.2)
    let hGH := spec.choose_spec.choose_spec.choose_spec.1
    let hHG := spec.choose_spec.choose_spec.choose_spec.2.1
    let uH₀ : (Matrix (Fin n) (Fin n) (E0K p K))ˣ :=
      ⟨spec.choose_spec.choose, spec.choose, hHG, hGH⟩
    let hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    let uDp : (Matrix (Fin n) (Fin n) (E0K p K))ˣ :=
      ⟨(powDiag (p : K) n).map (algebraMap K (E0K p K)),
        (powDiag (p : K)⁻¹ n).map (algebraMap K (E0K p K)),
        by rw [← (algebraMap K (E0K p K)).mapMatrix_apply,
            ← (algebraMap K (E0K p K)).mapMatrix_apply, ← map_mul, mul_powDiag_inv hp_ne, map_one],
        by rw [← (algebraMap K (E0K p K)).mapMatrix_apply,
            ← (algebraMap K (E0K p K)).mapMatrix_apply, ← map_mul, powDiag_inv_mul hp_ne, map_one]⟩
    uH₀ * uDp
  else 1

/-- Left multiplication by a mapped `powDiag` scales the `i`-th row by `φ (c ^ i)`. -/
theorem powDiag_map_mul {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (c : R) {n : ℕ}
    (X : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    ((powDiag c n).map φ * X) i j = φ (c ^ (i : ℕ)) * X i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun x _ hxi ↦ by
    simp only [Matrix.map_apply, powDiag_apply, ite_eq_right_iff.mpr fun h ↦ (hxi.symm h).elim,
      map_zero, zero_mul]) (by simp)]
  simp only [Matrix.map_apply, powDiag_apply, ↓reduceIte]

/-- Right multiplication by a mapped `powDiag` scales the `j`-th column by `φ (c ^ j)`. -/
theorem mul_powDiag_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (c : R) {n : ℕ}
    (X : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    (X * (powDiag c n).map φ) i j = X i j * φ (c ^ (j : ℕ)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j (fun x _ hxj ↦ by
    simp only [Matrix.map_apply, powDiag_apply, ite_eq_right_iff.mpr fun h ↦ (hxj h).elim,
      map_zero, mul_zero]) (by simp)]
  simp only [Matrix.map_apply, powDiag_apply, ↓reduceIte]

private lemma frobAntecedent_unpack_and_memMK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero; let a_ps := fun j ↦ e0kToPS p K (a j)
    let a₁ := frobAntecedentE0K p a; let a₁_ps := fun j ↦ e0kToPS p K (a₁ j)
    a₁_ps = frobAntecedentCoeff p a_ps ∧ IsMomAtZero a₁_ps ∧
      uniformPart (eulerCompanion a₁_ps) =
        (powDiag (p : K)⁻¹ n).map PowerSeries.C *
          matCartier p (uniformPart (eulerCompanion a_ps)) *
          (powDiag (p : K) n).map PowerSeries.C ∧
      MemMK p K ((eulerCompanion a₁).map Subtype.val) ∧
      ∃ (H₀ F : Matrix (Fin n) (Fin n) (E0K p K)), matNorm (H₀.map Subtype.val) ≤ 1 ∧
        H₀.map (e0kToPS p K) =
          uniformPart ((eulerCompanion a).map (e0kToPS p K)) *
            ((matCartier p (uniformPart ((eulerCompanion a).map (e0kToPS p K)))).map
              (PowerSeries.expand p hp_ne))⁻¹ ∧
        F.map (e0kToPS p K) = frobBaseMat p ((eulerCompanion a).map (e0kToPS p K)) ∧
        H₀.map (e0kEulerDeriv p K) =
          eulerCompanion a * H₀ - (p : K) • (H₀ * F.map (e0kExpand p K p hp_ne)) ∧
        (frobPassageE0K p a : Matrix (Fin n) (Fin n) (E0K p K)) =
          H₀ * (powDiag (p : K) n).map (algebraMap K (E0K p K)) := by
  dsimp only; have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  set a_ps := fun j ↦ e0kToPS p K (a j) with ha_ps_def
  set a₁ := frobAntecedentE0K p a with ha₁_eq
  set a₁_ps := fun j ↦ e0kToPS p K (a₁ j) with ha₁_ps_def
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  obtain ⟨H₀, F, hH₀_norm, hH₀_ps, hF_ps, hH₀_ode, ha₁_def, hH₁_val⟩ :
      ∃ (H₀ F : Matrix (Fin n) (Fin n) (E0K p K)),
        matNorm (H₀.map Subtype.val) ≤ 1 ∧
        H₀.map (e0kToPS p K) =
          uniformPart ((eulerCompanion a).map (e0kToPS p K)) *
            ((matCartier p (uniformPart ((eulerCompanion a).map (e0kToPS p K)))).map
              (PowerSeries.expand p hp_ne))⁻¹ ∧
        F.map (e0kToPS p K) = frobBaseMat p ((eulerCompanion a).map (e0kToPS p K)) ∧
        H₀.map (e0kEulerDeriv p K) =
          eulerCompanion a * H₀ - (p : K) • (H₀ * F.map (e0kExpand p K p hp_ne)) ∧
        (∀ j : Fin n, a₁ j = -(((p : K)⁻¹ ^ (n - 1 - (j : ℕ))) • F last j)) ∧
        (frobPassageE0K p a : Matrix (Fin n) (Fin n) (E0K p K)) =
          H₀ * (powDiag (p : K) n).map (algebraMap K (E0K p K)) := by
    have hcond : IsMomAtZero (fun j ↦ e0kToPS p K (a j)) ∧
        MemMK p K ((eulerCompanion a).map Subtype.val) := ⟨ha_mom, hA⟩
    let spec := exists_frobBase_and_gauges_of_memMK p K (eulerCompanion a) hA
      (norm_eulerCompanion_le_one_of_memMK p K a hA)
    have hp_spec := spec.choose_spec.choose_spec.choose_spec
    refine ⟨spec.choose_spec.choose, spec.choose_spec.choose_spec.choose,
      hp_spec.2.2.2.1, hp_spec.2.2.2.2.2.1, hp_spec.2.2.2.2.2.2.1, hp_spec.2.2.2.2.2.2.2.2,
      fun j ↦ ?_, ?_⟩
    · rw [ha₁_eq]; unfold frobAntecedentE0K
      split_ifs with h' <;> [rfl; exact (h' hcond).elim]
    · unfold frobPassageE0K
      split_ifs with h' <;> [rfl; exact (h' hcond).elim]
  have hcomp_ps : (eulerCompanion a).map (e0kToPS p K) = eulerCompanion a_ps :=
    Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, eulerCompanion_apply]; split_ifs <;> simp [ha_ps_def]
  have ha₁_ps : a₁_ps = frobAntecedentCoeff p a_ps := by
    funext j
    have hFj := congr_fun (congr_fun hF_ps last) j; rw [Matrix.map_apply] at hFj
    rw [ha₁_ps_def]; dsimp only; rw [ha₁_def j, map_neg, map_smul, hFj, hcomp_ps]
    have hcomp_eq := congr_fun (congr_fun (eulerCompanion_frobAntecedentCoeff_eq p ha_mom) last) j
    have hlast_not : ¬ ((last : ℕ) + 1 < n) := by dsimp [last]; have := NeZero.pos n; omega
    rw [eulerCompanion_apply, ite_eq_right_iff.mpr fun h ↦ (hlast_not h).elim] at hcomp_eq
    have hrhs_diag : (((powDiag (p : K)⁻¹ n).map PowerSeries.C *
        frobBaseMat p (eulerCompanion a_ps) * (powDiag (p : K) n).map PowerSeries.C) last j) =
        ((p : K)⁻¹ ^ (n - 1 - (j : ℕ))) • frobBaseMat p (eulerCompanion a_ps) last j := by
      rw [mul_powDiag_map (PowerSeries.C (R := K)), powDiag_map_mul (PowerSeries.C (R := K)),
        PowerSeries.smul_eq_C_mul]
      dsimp only [last]
      have hpow : (p : K)⁻¹ ^ (n - 1) * (p : K) ^ (j : ℕ) = (p : K)⁻¹ ^ (n - 1 - (j : ℕ)) := by
        conv_lhs => rw [(Nat.sub_add_cancel (Nat.le_sub_one_of_lt j.isLt)).symm, pow_add]
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hpK_ne, one_pow, mul_one]
      rw [mul_comm (_ * _), ← mul_assoc, ← map_mul, mul_comm ((p : K) ^ (j : ℕ)), hpow]
    rw [hrhs_diag] at hcomp_eq; exact (neg_eq_iff_eq_neg.mp hcomp_eq).symm
  have ha₁_mom : IsMomAtZero a₁_ps := ha₁_ps ▸ isMomAtZero_frobAntecedentCoeff p ha_mom
  have hcomp1_ps : (eulerCompanion a₁).map (e0kToPS p K) = eulerCompanion a₁_ps :=
    Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, eulerCompanion_apply]; split_ifs <;> simp [ha₁_ps_def]
  have hunif1 : uniformPart (eulerCompanion a₁_ps) = (powDiag (p : K)⁻¹ n).map PowerSeries.C *
      matCartier p (uniformPart (eulerCompanion a_ps)) * (powDiag (p : K) n).map PowerSeries.C := by
    rw [ha₁_ps]; exact uniformPart_eulerCompanion_frobAntecedentCoeff p ha_mom
  have hA₁_mem : MemMK p K ((eulerCompanion a₁).map Subtype.val) := by
    have hnil₀ : (matEvalZero ((eulerCompanion a).map (e0kToPS p K))) ^ n = 0 :=
      hcomp_ps ▸ matEvalZero_eulerCompanion_pow_eq_zero ha_mom
    have hnil₁ : (matEvalZero ((eulerCompanion a₁).map (e0kToPS p K))) ^ n = 0 :=
      hcomp1_ps ▸ matEvalZero_eulerCompanion_pow_eq_zero ha₁_mom
    have hdisc₀ := hcomp_ps ▸ (memMK_iff_onOpenDisc_uniformPart p K (eulerCompanion a) hnil₀).mp hA
    refine (memMK_iff_onOpenDisc_uniformPart p K (eulerCompanion a₁) hnil₁).mpr fun i j ↦ ?_
    rw [hcomp1_ps, hunif1]
    let U₀ := uniformPart (eulerCompanion a_ps)
    have hcart_disc : ∀ r c : Fin n, (matCartier p U₀ r c).OnOpenDisc 1 := fun r c ↦ by
      rw [matCartier_apply]; exact DiscAnalyticElement.onOpenDisc_one_cartier hp_ne (hdisc₀ r c)
    have hmul_disc : ∀ (M N : Matrix (Fin n) (Fin n) K⟦X⟧),
        (∀ r c, (M r c).OnOpenDisc 1) → (∀ r c, (N r c).OnOpenDisc 1) →
        ∀ r c, ((M * N) r c).OnOpenDisc 1 := fun M N hM hN r c ↦ by
      rw [Matrix.mul_apply]; exact PowerSeries.OnOpenDisc.sum fun m _ ↦ (hM r m).mul (hN m c)
    have hleft_disc := hmul_disc ((powDiag (p : K)⁻¹ n).map PowerSeries.C) (matCartier p U₀)
      (fun r c ↦ by rw [Matrix.map_apply]; exact PowerSeries.onOpenDisc_C _) hcart_disc
    exact hmul_disc _ ((powDiag (p : K) n).map PowerSeries.C) hleft_disc
      (fun r c ↦ by rw [Matrix.map_apply]; exact PowerSeries.onOpenDisc_C _) i j
  exact ⟨ha₁_ps, ha₁_mom, hunif1, hA₁_mem, H₀, F, hH₀_norm, hH₀_ps, hF_ps, hH₀_ode, hH₁_val⟩

private lemma mat_passage_ode_alg {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (A H F D Dinv : Matrix (Fin n) (Fin n) S) (c : R) (hD : D * Dinv = 1) :
    (A * H - c • (H * F)) * D = A * (H * D) - c • ((H * D) * (Dinv * F * D)) := by
  rw [sub_mul, smul_mul_assoc, mul_assoc A H D]
  congr 1; congr 1
  calc H * F * D
      = H * ((D * Dinv) * F) * D := by rw [hD, one_mul]
    _ = (H * D) * (Dinv * F * D) := by simp only [mul_assoc]

private lemma frobPassage_ode_of_unpack (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a a₁ : Fin n → E0K p K} {a_ps a₁_ps : Fin n → K⟦X⟧}
    {H₀ F Dp H₁_mat : Matrix (Fin n) (Fin n) (E0K p K)}
    (ha_mom : IsMomAtZero a_ps) (ha₁_ps : a₁_ps = frobAntecedentCoeff p a_ps)
    (hcomp_ps : (eulerCompanion a).map (e0kToPS p K) = eulerCompanion a_ps)
    (hcomp1_ps : (eulerCompanion a₁).map (e0kToPS p K) = eulerCompanion a₁_ps)
    (hDp_ps : Dp.map (e0kToPS p K) = (powDiag (p : K) n).map PowerSeries.C)
    (hF_ps : F.map (e0kToPS p K) = frobBaseMat p ((eulerCompanion a).map (e0kToPS p K)))
    (hH₀_ode : H₀.map (e0kEulerDeriv p K) =
      eulerCompanion a * H₀ -
        (p : K) • (H₀ * F.map (e0kExpand p K p (Fact.out : p.Prime).ne_zero)))
    (hH₁_val : H₁_mat = H₀ * Dp) :
    H₁_mat.map (e0kEulerDeriv p K) =
      eulerCompanion a * H₁_mat -
        (p : K) •
          (H₁_mat * (eulerCompanion a₁).map (e0kExpand p K p (Fact.out : p.Prime).ne_zero)) := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  refine eq_of_e0kToPS_map_eq p K ?_
  have hF_ps' : F.map (e0kToPS p K) = frobBaseMat p (eulerCompanion a_ps) :=
    hF_ps.trans (congrArg (frobBaseMat p) hcomp_ps)
  have hH₀_ode_ps : matEulerDeriv (H₀.map (e0kToPS p K)) =
      eulerCompanion a_ps * H₀.map (e0kToPS p K) -
        (p : K) • (H₀.map (e0kToPS p K) *
          (frobBaseMat p (eulerCompanion a_ps)).map (PowerSeries.expand p hp_ne)) := by
    rw [← e0kToPS_map_e0kEulerDeriv, hH₀_ode, e0kToPS_map_sub, e0kToPS_map_mul, e0kToPS_map_smul,
      e0kToPS_map_mul, e0kToPS_map_e0kExpand, hcomp_ps, hF_ps']
  have hD_exp : ∀ c : K, ((powDiag c n).map PowerSeries.C).map (PowerSeries.expand p hp_ne) =
      (powDiag c n).map PowerSeries.C :=
    fun c ↦ Matrix.ext fun i j ↦ by rw [Matrix.map_apply, Matrix.map_apply, PowerSeries.expand_C]
  have hexp_mul : ∀ X Y : Matrix (Fin n) (Fin n) K⟦X⟧, (X * Y).map (PowerSeries.expand p hp_ne) =
      X.map (PowerSeries.expand p hp_ne) * Y.map (PowerSeries.expand p hp_ne) := fun X Y ↦
    Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hD_cancel : (powDiag (p : K) n).map PowerSeries.C *
      (powDiag (p : K)⁻¹ n).map PowerSeries.C = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [mul_powDiag_map (PowerSeries.C (R := K)), Matrix.map_apply, powDiag_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; rw [← map_mul, ← mul_pow, mul_inv_cancel₀ hpK_ne, one_pow, map_one]
    · rw [map_zero, zero_mul]
  rw [e0kToPS_map_e0kEulerDeriv, e0kToPS_map_sub, e0kToPS_map_mul, e0kToPS_map_smul,
    e0kToPS_map_mul, e0kToPS_map_e0kExpand, hH₁_val, e0kToPS_map_mul, hcomp_ps, hcomp1_ps, hDp_ps,
    matEulerDeriv_mul, matEulerDeriv_map_C, mul_zero, add_zero, hH₀_ode_ps, ha₁_ps,
    eulerCompanion_frobAntecedentCoeff_eq p ha_mom, hexp_mul, hexp_mul, hD_exp, hD_exp]
  exact mat_passage_ode_alg _ _ _ _ _ (p : K) hD_cancel

private lemma val_sum_e0k (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {ι : Type*} (s : Finset ι) (f : ι → E0K p K) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons x t _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

private lemma frobPassage_props_of_unpack (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a a₁ : Fin n → E0K p K} {H₁ : (Matrix (Fin n) (Fin n) (E0K p K))ˣ}
    {H₀ F : Matrix (Fin n) (Fin n) (E0K p K)}
    (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (ha₁_ps : (fun j ↦ e0kToPS p K (a₁ j)) = frobAntecedentCoeff p (fun j ↦ e0kToPS p K (a j)))
    (hH₀_norm : matNorm (H₀.map Subtype.val) ≤ 1)
    (hH₀_ps : H₀.map (e0kToPS p K) =
      uniformPart ((eulerCompanion a).map (e0kToPS p K)) *
        ((matCartier p (uniformPart ((eulerCompanion a).map (e0kToPS p K)))).map
          (PowerSeries.expand p (Fact.out : p.Prime).ne_zero))⁻¹)
    (hF_ps : F.map (e0kToPS p K) = frobBaseMat p ((eulerCompanion a).map (e0kToPS p K)))
    (hH₀_ode : H₀.map (e0kEulerDeriv p K) =
      eulerCompanion a * H₀ -
        (p : K) • (H₀ * F.map (e0kExpand p K p (Fact.out : p.Prime).ne_zero)))
    (hH₁_val : (H₁ : Matrix (Fin n) (Fin n) (E0K p K)) =
      H₀ * (powDiag (p : K) n).map (algebraMap K (E0K p K))) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero; let a_ps := fun j ↦ e0kToPS p K (a j)
    (H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) =
      uniformPart (eulerCompanion a_ps) *
        ((matCartier p (uniformPart (eulerCompanion a_ps))).map (PowerSeries.expand p hp_ne))⁻¹ *
        (powDiag (p : K) n).map PowerSeries.C ∧
      matEvalZero ((H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K)) = powDiag (p : K) n ∧
      matNorm ((H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val) = 1 ∧
      (H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kEulerDeriv p K) =
        eulerCompanion a * (H₁ : Matrix (Fin n) (Fin n) (E0K p K)) -
          (p : K) • ((H₁ : Matrix (Fin n) (Fin n) (E0K p K)) *
            (eulerCompanion a₁).map (e0kExpand p K p hp_ne)) := by
  dsimp only; have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨Dp, hDp_def⟩ : ∃ Dp : Matrix (Fin n) (Fin n) (E0K p K),
      Dp = (powDiag (p : K) n).map (algebraMap K (E0K p K)) := ⟨_, rfl⟩
  rw [← hDp_def] at hH₁_val
  have hcomp_ps : (eulerCompanion a).map (e0kToPS p K) =
      eulerCompanion (fun j ↦ e0kToPS p K (a j)) :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, eulerCompanion_apply, eulerCompanion_apply]
      split_ifs <;> [exact map_one _; exact map_zero _; exact map_neg (e0kToPS p K) (a j)]
  have hcomp1_ps : (eulerCompanion a₁).map (e0kToPS p K) =
      eulerCompanion (fun j ↦ e0kToPS p K (a₁ j)) :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, eulerCompanion_apply, eulerCompanion_apply]
      split_ifs <;> [exact map_one _; exact map_zero _; exact map_neg (e0kToPS p K) (a₁ j)]
  have hDp_ps : Dp.map (e0kToPS p K) = (powDiag (p : K) n).map PowerSeries.C :=
    Matrix.ext fun i j ↦ by
      rw [hDp_def, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, AlgHom.commutes,
        PowerSeries.algebraMap_apply]; rfl
  have hH₁_ps : (H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) =
      uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j))) *
        ((matCartier p (uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j))))).map
          (PowerSeries.expand p hp_ne))⁻¹ * (powDiag (p : K) n).map PowerSeries.C := by
    rw [hH₁_val, e0kToPS_map_mul, hH₀_ps, hcomp_ps, hDp_ps]
  have hH₁_eval0 : matEvalZero ((H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K)) =
      powDiag (p : K) n := by
    let A_ps := eulerCompanion (fun j ↦ e0kToPS p K (a j))
    have hm := congrArg matEvalZero
      (Matrix.mul_nonsing_inv _ (isUnit_det_map_expand_matCartier_uniformPart p hp_ne A_ps))
    rw [matEvalZero_mul, matEvalZero_map_expand, matEvalZero_matCartier, matEvalZero_uniformPart,
      one_mul, matEvalZero_one] at hm
    rw [hH₁_ps]; change matEvalZero (uniformPart A_ps * _ * _) = _
    rw [matEvalZero_mul, matEvalZero_mul, matEvalZero_uniformPart, hm, mul_one, matEvalZero_map_C,
      one_mul]
  have hH₁_norm : matNorm ((H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val) = 1 := by
    refine le_antisymm ?_ ?_
    · have hsub_mul : (H₀ * Dp).map Subtype.val = H₀.map Subtype.val * Dp.map Subtype.val :=
        Matrix.ext fun i j ↦ by
          rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, val_sum_e0k]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.map_apply, Matrix.map_apply]; rfl
      rw [hH₁_val, hsub_mul]
      have hDp_norm : matNorm (Dp.map Subtype.val) ≤ 1 :=
        (matNorm_le_iff zero_le_one).mpr fun i j ↦ by
          rw [Matrix.map_apply, hDp_def, Matrix.map_apply, powDiag_apply]; split_ifs
          · change ‖algebraMap K (EK p K) ((p : K) ^ (i : ℕ))‖ ≤ 1
            rw [norm_algebraMap', norm_pow]
            exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K p)
          · rw [map_zero]; change ‖(0 : EK p K)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
      exact (matNorm_mul_le _ _).trans
        ((mul_le_mul hH₀_norm hDp_norm (matNorm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    · have hc00 := congr_fun (congr_fun hH₁_eval0 0) 0
      rw [matEvalZero_apply, Matrix.map_apply, constantCoeff_e0kToPS, powDiag_apply,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Fin.val_zero, pow_zero] at hc00
      have hle0 := AmiceRing.norm_coeff_le_norm
        ((H₁ : Matrix (Fin n) (Fin n) (E0K p K)) 0 0).1.val 0
      rw [hc00, norm_one] at hle0; exact hle0.trans (norm_entry_le_matNorm
        ((H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val) 0 0)
  exact ⟨hH₁_ps, hH₁_eval0, hH₁_norm,
    frobPassage_ode_of_unpack p K ha_mom ha₁_ps hcomp_ps hcomp1_ps hDp_ps hF_ps hH₀_ode hH₁_val⟩

/-- **Proposition 1** (`lemm_paso_base`, `arXiv:2502.00768v3`, lines 786–992):
for a MOM tuple $a \in (E_{0, K})^n$ ($n > 0$) with $A = \mathrm{eulerCompanion}(a) \in
\mathcal{M}_K$, the Frobenius antecedent $a_1 = \mathrm{frobAntecedentE0K}(p, a) \in (E_{0, K})^n$
and passage matrix $\widetilde{H}_1 = \mathrm{frobPassageE0K}(p, a) \in \mathrm{GL}_n(E_{0, K})$
satisfy:
(a) $a_1$ is MOM at zero and annihilates $\Lambda_p(f)$ whenever $f \in 1 + z K⟦z⟧$ solves $a$;
(b) $Y_{A_1} = D_{p^{-1}} \Lambda_p(Y_A) D_p$;
(c) $A_1 = \mathrm{eulerCompanion}(a_1) \in \mathcal{M}_K$ and $\lVert A_1 \rVert \le 1$;
(d) $\lVert \widetilde{H}_1 \rVert = 1$, $\widetilde{H}_1(0) = D_p$, and
    $\delta \widetilde{H}_1 = A \widetilde{H}_1 - p \widetilde{H}_1 A_1(z^p)$. -/
theorem frobAntecedent_step (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero; let a_ps := fun j ↦ e0kToPS p K (a j)
    let a₁ := frobAntecedentE0K p a; let a₁_ps := fun j ↦ e0kToPS p K (a₁ j)
    let H₁ := frobPassageE0K p a
    a₁_ps = frobAntecedentCoeff p a_ps ∧ IsMomAtZero a₁_ps ∧
      (∀ f : K⟦X⟧, InOneAddZ K f → eulerDiffEval (psEulerDeriv K) a_ps f = 0 →
        eulerDiffEval (psEulerDeriv K) a₁_ps (PowerSeries.cartier K p 0 f) = 0) ∧
      uniformPart (eulerCompanion a₁_ps) =
        (powDiag (p : K)⁻¹ n).map PowerSeries.C *
          matCartier p (uniformPart (eulerCompanion a_ps)) *
          (powDiag (p : K) n).map PowerSeries.C ∧
      MemMK p K ((eulerCompanion a₁).map Subtype.val) ∧
      matNorm ((eulerCompanion a₁).map Subtype.val) ≤ 1 ∧
      (H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) =
        uniformPart (eulerCompanion a_ps) *
          ((matCartier p (uniformPart (eulerCompanion a_ps))).map (PowerSeries.expand p hp_ne))⁻¹ *
          (powDiag (p : K) n).map PowerSeries.C ∧
      matEvalZero ((H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K)) = powDiag (p : K) n ∧
      matNorm ((H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val) = 1 ∧
      (H₁ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kEulerDeriv p K) =
        eulerCompanion a * (H₁ : Matrix (Fin n) (Fin n) (E0K p K)) -
          (p : K) • ((H₁ : Matrix (Fin n) (Fin n) (E0K p K)) *
            (eulerCompanion a₁).map (e0kExpand p K p hp_ne)) := by
  dsimp only
  obtain ⟨ha₁_ps, ha₁_mom, hunif1, hA₁_mem, H₀, F, hH₀_norm, hH₀_ps, hF_ps, hH₀_ode, hH₁_val⟩ :=
    frobAntecedent_unpack_and_memMK p K ha_mom hA
  exact ⟨ha₁_ps, ha₁_mom,
    fun f hf0 hf ↦ ha₁_ps ▸ eulerDiffEval_frobAntecedentCoeff_cartier p ha_mom hf
      ((inOneAddZ_def K f).mp hf0),
    hunif1, hA₁_mem, norm_eulerCompanion_le_one_of_memMK p K _ hA₁_mem,
    frobPassage_props_of_unpack p K ha_mom ha₁_ps hH₀_norm hH₀_ps hF_ps hH₀_ode hH₁_val⟩

end AntecedentTowerAndIntegrality

end Papers.arxiv_2502_00768
