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

public import Papers.arxiv_2509_26327.SufficientStatistics

/-!
# Concrete Synergistic Models and Joint Non-Vacuity Witnesses

This module formalizes the canonical binary XOR synergy benchmark (Section 2, lines 143–146;
Appendix E.1, lines 485–494) and provides concrete non-degenerate joint witnesses verifying all
hypotheses of Theorems 1 and 2 from:
Charles Westphal, Stephen Hailes, and Mirco Musolesi,
*A Generalized Information Bottleneck Theory of Deep Learning*, `arXiv:2509.26327v3` (2026).

## Main declarations

- `xor_featureSynergyReal_eq_log_two`, `xor_svwSynergyReal_eq_log_two`: on independent uniform
  bits $(X^0, X^1)$ with target $Y = X^0 \oplus X^1$, each individual coordinate has zero mutual
  information with $Y$ ($I(X^0; Y) = I(X^1; Y) = 0$) while the joint mutual information equals
  $\log 2$, yielding $\mathrm{Syn}((X^0, X^1) \to Y) = \log 2 > 0$.
- `proj_featureSynergyReal_eq_zero`: on the same input distribution, the non-synergistic
  single-coordinate function $Y_{\mathrm{proj}} = X^0$ has zero synergy.
- `exists_theorem1_joint_witness`: non-degenerate $2$-feature XOR witness satisfying all
  hypotheses of Theorem 1 (`gibObjectiveReal_ge_ibObjectiveReal`) with $H(Y) = \log 2 > 0$.
- `exists_theorem2_joint_witness`: non-degenerate $2$-feature XOR witness satisfying all
  hypotheses of Theorem 2 (`iSup_encoder_toReal_mutualInfoRV_eq_iff` and
  `sufficient_statistic_of_condEntropy_eq_zero`) with $H(Y) = \log 2 > 0$.

## Source correspondence

- `main_paper2.tex` lines 143–146 (Section 2, XOR synergy example) and lines 485–494
  (Appendix E.1, Synthetic Synergy Experiment): `xor_featureSynergyReal_eq_log_two`,
  `xor_svwSynergyReal_eq_log_two`, `proj_featureSynergyReal_eq_zero`.
- `main_paper2.tex` lines 200–205 (Theorem 1) and lines 364–381 (Theorem 2):
  `exists_theorem1_joint_witness`, `exists_theorem2_joint_witness`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2509_26327

open MeasureTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

section XORSynergy

/-- Uniform product measure on `Bool × Bool`. -/
private noncomputable def uniformBoolProd : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

private instance : IsProbabilityMeasure uniformBoolProd := by
  unfold uniformBoolProd
  infer_instance

private lemma uniformBoolProd_singleton (p : Bool × Bool) :
    uniformBoolProd {p} = (4 : ℝ≥0∞)⁻¹ := by
  unfold uniformBoolProd
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma map_xor_uniformBoolProd :
    uniformBoolProd.map (fun p : Bool × Bool ↦ xor p.1 p.2) = uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  have hpre : (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {b} =
      {(false, b)} ∪ {(true, !b)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> cases b <;> simp
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b), hpre,
    measure_union (by simp) (measurableSet_singleton _), uniformBoolProd_singleton,
    uniformBoolProd_singleton, uniformBoolMeasure_singleton]
  refine (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp ?_
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num

private lemma xor_indep_fst :
    (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[uniformBoolProd] (fun p : Bool × Bool ↦ xor p.1 p.2) := by
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    measurable_fst.aemeasurable (measurable_of_finite _).aemeasurable]
  have hfst : uniformBoolProd.map (Prod.fst : Bool × Bool → Bool) = uniformBoolMeasure := by
    change uniformBoolProd.fst = uniformBoolMeasure
    unfold uniformBoolProd
    rw [Measure.fst_prod]
  rw [hfst, map_xor_uniformBoolProd]
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  have hpre : (fun p : Bool × Bool ↦ (p.1, xor p.1 p.2)) ⁻¹' {(a, b)} = {(a, xor a b)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> cases a <;> cases b <;> simp
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton (a, b)), hpre,
    uniformBoolProd_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  exact (ENNReal.toReal_eq_toReal_iff' (by simp)
    (ENNReal.mul_ne_top (by simp) (by simp))).mp (by norm_num)

private lemma xor_indep_snd :
    (Prod.snd : Bool × Bool → Bool) ⟂ᵢ[uniformBoolProd] (fun p : Bool × Bool ↦ xor p.1 p.2) := by
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    measurable_snd.aemeasurable (measurable_of_finite _).aemeasurable]
  have hsnd : uniformBoolProd.map (Prod.snd : Bool × Bool → Bool) = uniformBoolMeasure := by
    change uniformBoolProd.snd = uniformBoolMeasure
    unfold uniformBoolProd
    rw [Measure.snd_prod]
  rw [hsnd, map_xor_uniformBoolProd]
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  have hpre : (fun p : Bool × Bool ↦ (p.2, xor p.1 p.2)) ⁻¹' {(a, b)} = {(xor a b, a)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> cases a <;> cases b <;> simp
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton (a, b)), hpre,
    uniformBoolProd_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  exact (ENNReal.toReal_eq_toReal_iff' (by simp)
    (ENNReal.mul_ne_top (by simp) (by simp))).mp (by norm_num)

private lemma mutualInfoRV_id_xor_eq_log_two :
    (mutualInfoRV (id : Bool × Bool → Bool × Bool)
      (fun p : Bool × Bool ↦ xor p.1 p.2) uniformBoolProd).toReal = Real.log 2 := by
  rw [mutualInfoRV_comm measurable_id.aemeasurable (measurable_of_finite _).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (measurable_of_finite _).aemeasurable measurable_id.aemeasurable]
  have hcond :
      condEntropyRVReal ((fun p : Bool × Bool ↦ xor p.1 p.2) ∘ id) id uniformBoolProd = 0 :=
    condEntropyRVReal_comp_self (measurable_of_finite _) measurable_id.aemeasurable
  rw [Function.comp_id] at hcond
  rw [hcond, sub_zero, shannonEntropyRVReal_def, map_xor_uniformBoolProd,
    shannonEntropyReal_def]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, Measure.real, uniformBoolMeasure_singleton,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.negMulLog, Real.log_inv]
  ring

/-- **XOR Synergy Theorem (Section 2 & Appendix E.1)**:
for two independent fair bits $X = (X^0, X^1)$ and target $Y = X^0 \oplus X^1$,
both individual mutual informations vanish ($I(X^0; Y) = I(X^1; Y) = 0$) while the joint mutual
information equals $\log 2$, so feature-wise synergy is strictly positive:
$\mathrm{Syn}((X^0, X^1) \to Y) = \log 2 > 0$. -/
theorem xor_featureSynergyReal_eq_log_two :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let X : Fin 2 → Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.2
    let Y : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
    mutualInfoRV (X 0) Y P = 0 ∧
      mutualInfoRV (X 1) Y P = 0 ∧
      featureSynergyReal X Y P = Real.log 2 ∧
      0 < featureSynergyReal X Y P := by
  intro P X Y
  have hI0 : mutualInfoRV (X 0) Y P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
      (measurable_of_finite Y).aemeasurable).mpr xor_indep_fst
  have hI1 : mutualInfoRV (X 1) Y P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
      (measurable_of_finite Y).aemeasurable).mpr xor_indep_snd
  have htwo := featureSynergyReal_two X Y P
    (fun i ↦ (measurable_of_finite (X i)).aemeasurable)
    (measurable_of_finite Y).aemeasurable
  have hpair_id : (fun p : Bool × Bool ↦ (X 0 p, X 1 p)) = id := by
    ext p <;> rfl
  rw [hpair_id, hI0, hI1] at htwo
  simp only [ENNReal.toReal_zero, sub_zero] at htwo
  have hjoint : (mutualInfoRV (id : Bool × Bool → Bool × Bool) Y P).toReal = Real.log 2 :=
    mutualInfoRV_id_xor_eq_log_two
  have hsyn : featureSynergyReal X Y P = Real.log 2 := htwo.trans hjoint
  exact ⟨hI0, hI1, hsyn, hsyn ▸ Real.log_pos (by norm_num)⟩

/-- **Sum-versus-whole XOR synergy (Appendix H)**:
for two independent fair bits $(X^0, X^1)$ and $Y = X^0 \oplus X^1$,
$\mathrm{Syn}_{\mathrm{SVW}}((X^0, X^1) \to Y) = \log 2 > 0$. -/
theorem xor_svwSynergyReal_eq_log_two :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let X : Fin 2 → Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.2
    let Y : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
    svwSynergyReal X Y P = Real.log 2 := by
  intro P X Y
  have hI0 : mutualInfoRV (X 0) Y P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
      (measurable_of_finite Y).aemeasurable).mpr xor_indep_fst
  have hI1 : mutualInfoRV (X 1) Y P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
      (measurable_of_finite Y).aemeasurable).mpr xor_indep_snd
  rw [svwSynergyReal_def, Fin.sum_univ_two, hI0, hI1]
  let e : (Bool × Bool) ≃ᵐ (Fin 2 → Bool) :=
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Bool)).symm
  have hpi_eq : mutualInfoRV (fun p i ↦ X i p) Y P =
      mutualInfoRV (id : Bool × Bool → Bool × Bool) Y P := by
    have hc1 : (e : Bool × Bool → Fin 2 → Bool) ∘ (id : Bool × Bool → Bool × Bool) =
        fun p i ↦ X i p := by
      ext p i
      fin_cases i <;> rfl
    have hc2 : (e.symm : (Fin 2 → Bool) → Bool × Bool) ∘ (fun p i ↦ X i p) = id := by
      ext p <;> rfl
    refine le_antisymm ?_ ?_
    · have hle := mutualInfoRV_comp_le (P := P) measurable_id.aemeasurable
        (measurable_of_finite Y).aemeasurable e.measurable measurable_id
      rwa [hc1, Function.id_comp] at hle
    · have hle := mutualInfoRV_comp_le (P := P)
        (aemeasurable_pi_iff.mpr fun i ↦ (measurable_of_finite (X i)).aemeasurable)
        (measurable_of_finite Y).aemeasurable e.symm.measurable measurable_id
      rwa [hc2, Function.id_comp] at hle
  rw [hpi_eq]
  simp only [ENNReal.toReal_zero, add_zero, sub_zero]
  exact mutualInfoRV_id_xor_eq_log_two

/-- **Non-synergistic baseline (Appendix E.1, $f_1(X) = X^0$)**:
when the target depends only on a single feature $Y_{\mathrm{proj}}(X^0, X^1) = X^0$, both
feature-wise synergy and sum-versus-whole synergy vanish identically. -/
theorem proj_featureSynergyReal_eq_zero :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let X : Fin 2 → Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.2
    let Y_proj : Bool × Bool → Bool := Prod.fst
    featureSynergyReal X Y_proj P = 0 ∧ svwSynergyReal X Y_proj P = 0 := by
  intro P X Y_proj
  have hindep : (Prod.snd : Bool × Bool → Bool) ⟂ᵢ[P] Y_proj := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_snd.aemeasurable measurable_fst.aemeasurable]
    have hmap : P.map (fun p : Bool × Bool ↦ (p.2, p.1)) =
        uniformBoolMeasure.prod uniformBoolMeasure := by
      refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
      have hpre : (fun p : Bool × Bool ↦ (p.2, p.1)) ⁻¹' {(a, b)} = {(b, a)} := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
        tauto
      rw [Measure.map_apply (measurable_snd.prodMk measurable_fst) (measurableSet_singleton (a, b)),
        hpre]
      change uniformBoolProd {(b, a)} = (uniformBoolMeasure.prod uniformBoolMeasure) {(a, b)}
      rw [uniformBoolProd_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
        uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
      exact (ENNReal.toReal_eq_toReal_iff' (by simp)
        (ENNReal.mul_ne_top (by simp) (by simp))).mp (by norm_num)
    have hfst : P.map (Prod.fst : Bool × Bool → Bool) = uniformBoolMeasure := by
      change P.fst = uniformBoolMeasure
      dsimp only [P]
      rw [Measure.fst_prod]
    have hsnd : P.map (Prod.snd : Bool × Bool → Bool) = uniformBoolMeasure := by
      change P.snd = uniformBoolMeasure
      dsimp only [P]
      rw [Measure.snd_prod]
    rw [hmap, hfst, hsnd]
  have hI1 : mutualInfoRV (X 1) Y_proj P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
      measurable_fst.aemeasurable).mpr hindep
  have hI0_eq : mutualInfoRV (fun p : Bool × Bool ↦ (X 0 p, X 1 p)) Y_proj P =
      mutualInfoRV (X 0) Y_proj P := by
    simp only [X, Y_proj, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
    refine le_antisymm ?_ ?_
    · have hcomm : mutualInfoRV (fun p : Bool × Bool ↦ (p.1, p.2)) Prod.fst P =
          mutualInfoRV Prod.fst (fun p : Bool × Bool ↦ (p.1, p.2)) P :=
        mutualInfoRV_comm (measurable_fst.prodMk measurable_snd).aemeasurable
          measurable_fst.aemeasurable
      have hswap : mutualInfoRV Prod.fst (fun p : Bool × Bool ↦ (p.1, p.2)) P =
          mutualInfoRV Prod.fst (fun p : Bool × Bool ↦ (p.2, p.1)) P :=
        le_antisymm
          (mutualInfoRV_comp_le (P := P) measurable_fst.aemeasurable
            (measurable_snd.prodMk measurable_fst).aemeasurable measurable_id measurable_swap)
          (mutualInfoRV_comp_le (P := P) measurable_fst.aemeasurable
            (measurable_fst.prodMk measurable_snd).aemeasurable measurable_id measurable_swap)
      have hchain : mutualInfoRV Prod.fst (fun p : Bool × Bool ↦ (p.2, p.1)) P =
          mutualInfoRV Prod.fst Prod.fst P + condMutualInfoRV Prod.fst Prod.snd Prod.fst P :=
        mutualInfoRV_prod_right_eq_add measurable_fst.aemeasurable
          measurable_snd.aemeasurable measurable_fst.aemeasurable
      have hcmi : condMutualInfoRV Prod.fst Prod.snd Prod.fst P = 0 := by
        rw [condMutualInfoRV_comm measurable_fst.aemeasurable measurable_snd.aemeasurable
          measurable_fst.aemeasurable]
        exact condMutualInfoRV_eq_zero_of_indepFun measurable_snd.aemeasurable
          measurable_fst.aemeasurable measurable_fst.aemeasurable
          (hindep.comp measurable_id (measurable_id.prodMk measurable_id))
      rw [hcomm, hswap, hchain, hcmi, add_zero]
    · exact mutualInfoRV_comp_le (P := P)
        (measurable_fst.prodMk measurable_snd).aemeasurable
        measurable_fst.aemeasurable measurable_fst measurable_id
  have htwo := featureSynergyReal_two X Y_proj P
    (fun i ↦ (measurable_of_finite (X i)).aemeasurable)
    measurable_fst.aemeasurable
  rw [hI0_eq, hI1] at htwo
  simp only [ENNReal.toReal_zero, sub_self] at htwo
  refine ⟨htwo, ?_⟩
  rw [svwSynergyReal_def, Fin.sum_univ_two, hI1]
  let e : (Bool × Bool) ≃ᵐ (Fin 2 → Bool) :=
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Bool)).symm
  have hpi_eq : mutualInfoRV (fun p i ↦ X i p) Y_proj P =
      mutualInfoRV (fun p : Bool × Bool ↦ (X 0 p, X 1 p)) Y_proj P := by
    have hc1 : (e : Bool × Bool → Fin 2 → Bool) ∘ (fun p : Bool × Bool ↦ (X 0 p, X 1 p)) =
        fun p i ↦ X i p := by
      ext p i
      fin_cases i <;> rfl
    have hc2 : (e.symm : (Fin 2 → Bool) → Bool × Bool) ∘ (fun p i ↦ X i p) =
        fun p : Bool × Bool ↦ (X 0 p, X 1 p) := by
      ext p <;> rfl
    refine le_antisymm ?_ ?_
    · have hle := mutualInfoRV_comp_le (P := P)
        (measurable_fst.prodMk measurable_snd).aemeasurable
        measurable_fst.aemeasurable e.measurable measurable_id
      change mutualInfoRV (⇑e ∘ fun p ↦ (X 0 p, X 1 p)) (id ∘ Y_proj) P ≤ _ at hle
      rwa [hc1, Function.id_comp] at hle
    · have hle := mutualInfoRV_comp_le (P := P)
        (aemeasurable_pi_iff.mpr fun i ↦ (measurable_of_finite (X i)).aemeasurable)
        measurable_fst.aemeasurable e.symm.measurable measurable_id
      rwa [hc2, Function.id_comp] at hle
  rw [hpi_eq, hI0_eq]
  simp

private lemma xor_markov_xtz :
    condMutualInfoRV (fun p (i : Fin 2) ↦ if i = 0 then p.1 else p.2)
      (fun p : Bool × Bool ↦ xor p.1 p.2) (id : Bool × Bool → Bool × Bool) uniformBoolProd = 0 := by
  let P := uniformBoolProd
  let X : Fin 2 → Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.2
  let Y : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  have hXall : AEMeasurable (fun p i ↦ X i p) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (measurable_of_finite (X i)).aemeasurable
  have hchain : mutualInfoRV (fun p i ↦ X i p) (fun p ↦ (Y p, p)) P =
      mutualInfoRV (fun p i ↦ X i p) (id : Bool × Bool → Bool × Bool) P +
        condMutualInfoRV (fun p i ↦ X i p) Y (id : Bool × Bool → Bool × Bool) P :=
    mutualInfoRV_prod_right_eq_add hXall (measurable_of_finite Y).aemeasurable
      measurable_id.aemeasurable
  have hpair : mutualInfoRV (fun p i ↦ X i p) (fun p ↦ (Y p, p)) P =
      mutualInfoRV (fun p i ↦ X i p) (id : Bool × Bool → Bool × Bool) P := by
    refine le_antisymm ?_ ?_
    · have hle := mutualInfoRV_comp_le (P := P) hXall measurable_id.aemeasurable
        measurable_id (measurable_of_finite fun p : Bool × Bool ↦ (Y p, p))
      rwa [Function.id_comp] at hle
    · have hle := mutualInfoRV_comp_le (P := P) hXall
        ((measurable_of_finite Y).prodMk measurable_id).aemeasurable
        measurable_id measurable_snd
      rwa [Function.id_comp] at hle
  have hfin : mutualInfoRV (fun p i ↦ X i p) (id : Bool × Bool → Bool × Bool) P ≠ ⊤ :=
    mutualInfoRV_ne_top_of_fintype _ _ P
  rw [hpair] at hchain
  exact (ENNReal.add_right_inj hfin).mp (by simpa using hchain.symm)

/-- **Joint non-vacuity witness for Theorem 1 (`gibObjectiveReal_ge_ibObjectiveReal`)**:
on the $2$-feature uniform XOR model ($N = 2$, $X = (X^0, X^1)$, $T = \mathrm{id}$,
$Z = Y = Q = X^0 \oplus X^1$, $\beta = 1$), all hypotheses of Theorem 1 hold
simultaneously, $H(Y) = \log 2 > 0$, $\mathcal{L}_{\mathrm{IB}} = -\log 2$, and
$\mathcal{L}_{\mathrm{GIB}} = \log 2$, realizing $-\log 2 \le \log 2$. -/
theorem exists_theorem1_joint_witness :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let X : Fin 2 → Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.2
    let Y : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
    0 < shannonEntropyRVReal Y P ∧
      condEntropyRVReal Y (fun p i ↦ X i p) P = 0 ∧
      condMutualInfoRV (fun p i ↦ X i p) Y (id : Bool × Bool → Bool × Bool) P = 0 ∧
      ibObjectiveReal (fun p i ↦ X i p) (id : Bool × Bool → Bool × Bool) Y P 1 ≤
        gibObjectiveReal X Y Y Y P 1 := by
  intro P X Y
  have hHY : shannonEntropyRVReal Y P = Real.log 2 := by
    rw [shannonEntropyRVReal_def]
    change shannonEntropyReal (uniformBoolProd.map (fun p : Bool × Bool ↦ xor p.1 p.2)) =
      Real.log 2
    rw [map_xor_uniformBoolProd, shannonEntropyReal_def]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, Measure.real, uniformBoolMeasure_singleton,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.negMulLog, Real.log_inv]
    ring
  have hHYpos : 0 < shannonEntropyRVReal Y P := hHY ▸ Real.log_pos (by norm_num)
  let e : (Fin 2 → Bool) ≃ᵐ (Bool × Bool) := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Bool)
  have hcomp_Y : (Y ∘ e) ∘ (fun p i ↦ X i p) = Y := by
    ext p
    rfl
  have hDet : condEntropyRVReal Y (fun p i ↦ X i p) P = 0 := by
    rw [← hcomp_Y]
    exact condEntropyRVReal_comp_self ((measurable_of_finite Y).comp e.measurable)
      (aemeasurable_pi_iff.mpr fun i ↦ (measurable_of_finite (X i)).aemeasurable)
  have hMarkovXTZ :
      condMutualInfoRV (fun p i ↦ X i p) Y (id : Bool × Bool → Bool × Bool) P = 0 :=
    xor_markov_xtz
  exact ⟨hHYpos, hDet, hMarkovXTZ,
    gibObjectiveReal_ge_ibObjectiveReal X (id : Bool × Bool → Bool × Bool) Y Y Y P
      (fun i ↦ (measurable_of_finite (X i)).aemeasurable) measurable_id.aemeasurable
      (measurable_of_finite Y).aemeasurable rfl rfl hDet hMarkovXTZ zero_lt_one⟩

/-- **Joint non-vacuity witness for Theorem 2**
(`iSup_encoder_toReal_mutualInfoRV_eq_iff_exists_sufficient`):
on the $2$-feature uniform XOR joint distribution $\rho$, the identity encoder achieves
$H(Y) = \log 2 > 0$, $H(Y \mid Z) = 0$, $X - Z - Y$ Markov, and attains the supremum
$\sup_{\kappa} (I(Z; Y))_{\mathrm{real}} = H(Y)$. -/
theorem exists_theorem2_joint_witness :
    let P_base : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let X_base : Fin 2 → Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.2
    let Y_base : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
    let ρ : Measure ((Fin 2 → Bool) × Bool) :=
      P_base.map fun p ↦ (fun i ↦ X_base i p, Y_base p)
    let κ : ProbabilityTheory.Kernel (Fin 2 → Bool) (Fin 2 → Bool) :=
      ProbabilityTheory.Kernel.id
    0 < shannonEntropyReal ρ.snd ∧
      condEntropyRVReal
        (fun ω : ((Fin 2 → Bool) × Bool) × (Fin 2 → Bool) ↦ ω.1.2)
        (fun ω ↦ ω.2)
        (encoderJointMeasure ρ κ) = 0 ∧
      condMutualInfoRV
        (fun ω : ((Fin 2 → Bool) × Bool) × (Fin 2 → Bool) ↦ ω.1.1)
        (fun ω ↦ ω.1.2)
        (fun ω ↦ ω.2)
        (encoderJointMeasure ρ κ) = 0 ∧
      (⨆ (κ' : ProbabilityTheory.Kernel (Fin 2 → Bool) (Fin 2 → Bool))
          (_ : ProbabilityTheory.IsMarkovKernel κ'),
        (mutualInfoRV
          (fun ω : ((Fin 2 → Bool) × Bool) × (Fin 2 → Bool) ↦ ω.2)
          (fun ω ↦ ω.1.2)
          (encoderJointMeasure ρ κ')).toReal) = shannonEntropyReal ρ.snd := by
  intro P_base X_base Y_base ρ κ
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hρ_snd : ρ.snd = uniformBoolMeasure := by
    rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_finite _)]
    exact map_xor_uniformBoolProd
  have hHY : shannonEntropyReal ρ.snd = Real.log 2 := by
    rw [hρ_snd, shannonEntropyReal_def]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, Measure.real, uniformBoolMeasure_singleton,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.negMulLog, Real.log_inv]
    ring
  have hHYpos : 0 < shannonEntropyReal ρ.snd := hHY ▸ Real.log_pos (by norm_num)
  let P := encoderJointMeasure ρ κ
  let g : (Fin 2 → Bool) → Bool := fun v ↦ xor (v 0) (v 1)
  have hae : (fun ω : ((Fin 2 → Bool) × Bool) × (Fin 2 → Bool) ↦ ω.1.2) =ᵐ[P]
      g ∘ (fun ω ↦ ω.2) := by
    dsimp only [P]
    rw [Filter.EventuallyEq, ae_iff, encoderJointMeasure_def]
    have hset : MeasurableSet
        {ω : ((Fin 2 → Bool) × Bool) × (Fin 2 → Bool) | ¬ ω.1.2 = (g ∘ fun ω ↦ ω.2) ω} :=
      (measurableSet_eq_fun measurable_fst.snd ((measurable_of_finite g).comp measurable_snd)).compl
    rw [Measure.compProd_apply hset]
    have hρ_supp : ∀ᵐ q ∂ρ, q.2 = g q.1 := by
      rw [ae_iff]
      change ρ ({q : (Fin 2 → Bool) × Bool | q.2 = (g ∘ Prod.fst) q}ᶜ) = 0
      rw [Measure.map_apply (measurable_of_finite _)
        (measurableSet_eq_fun measurable_snd ((measurable_of_finite g).comp measurable_fst)).compl]
      have hpre : (fun p : Bool × Bool ↦ (fun i : Fin 2 ↦ X_base i p, Y_base p)) ⁻¹'
          ({q : (Fin 2 → Bool) × Bool | q.2 = (g ∘ Prod.fst) q}ᶜ) = ∅ := by
        ext p
        simp [g, X_base, Y_base]
      rw [hpre, measure_empty]
    refine (lintegral_congr_ae (hρ_supp.mono fun q hq ↦ ?_)).trans lintegral_zero
    rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.id_apply,
      Measure.dirac_apply' _ (measurable_prodMk_left hset)]
    simp [hq]
  have hH0 : condEntropyRVReal
      (fun ω : ((Fin 2 → Bool) × Bool) × (Fin 2 → Bool) ↦ ω.1.2)
      (fun ω ↦ ω.2) P = 0 :=
    (condEntropyRVReal_eq_zero_iff_ae_deterministic _ _ P
      measurable_snd.aemeasurable measurable_fst.snd.aemeasurable).mpr ⟨g, hae⟩
  have hmarkov : condMutualInfoRV
      (fun ω : ((Fin 2 → Bool) × Bool) × (Fin 2 → Bool) ↦ ω.1.2)
      (fun ω ↦ ω.2)
      (fun ω ↦ ω.1.1) P = 0 :=
    condMutualInfoRV_encoder_markov ρ κ
  obtain ⟨hsuff, hMI⟩ := sufficient_statistic_of_condEntropy_eq_zero
    (fun ω : ((Fin 2 → Bool) × Bool) × (Fin 2 → Bool) ↦ ω.1.1)
    (fun ω ↦ ω.2)
    (fun ω ↦ ω.1.2)
    P
    measurable_fst.fst.aemeasurable
    measurable_snd.aemeasurable
    measurable_fst.snd.aemeasurable
    hH0
  have hsup :
      (⨆ (κ' : ProbabilityTheory.Kernel (Fin 2 → Bool) (Fin 2 → Bool))
          (_ : ProbabilityTheory.IsMarkovKernel κ'),
        (mutualInfoRV
          (fun ω : ((Fin 2 → Bool) × Bool) × (Fin 2 → Bool) ↦ ω.2)
          (fun ω ↦ ω.1.2)
          (encoderJointMeasure ρ κ')).toReal) = shannonEntropyReal ρ.snd :=
    (iSup_encoder_toReal_mutualInfoRV_eq_iff_exists_sufficient ρ).2
      ⟨κ, inferInstance, hH0, ⟨g, hae⟩, hsuff, hMI hmarkov⟩
  exact ⟨hHYpos, hH0, hsuff, hsup⟩

end XORSynergy

end Papers.arxiv_2509_26327
