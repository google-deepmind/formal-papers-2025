module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PinkusUniversal
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2512_09355.PolyMultiset

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MPNN Universal Approximation Theorems and Symmetric Selector Counterexample

Formalizes Theorem 2 and Theorem 3 (`main.tex:357-374`), the canonical Polish/Borel structure on
`StandardMILP`, heterogeneous-dimension measurable-dataset approximation (`thm_sol_measurable`,
`thm_sol_measurable_general`, `thm_sol_measurable_fixed`), and the asymmetric-selector necessity
counterexample (`not_thm_sol_asymmetric_selector`).
-/

public section

namespace Papers.arxiv_2512_09355

open scoped Matrix Topology ENNReal
open NeuralNetwork MeasureTheory
open StandardMILP (isLPFeasible_iff isLPOptimal_def lpOptVal_def lpOptVal_eq_coe_of_isLPOptimal
  lpFeasibleSet_def mem_lpFeasibleSet_iff isLPOptimal_iff_dotProduct_eq_lpOptVal
  mem_varNeighbors_iff mem_consNeighbors_iff)
open BipartiteMPNN (layerStates_zero layerStates_succ eval_def isMLP_def)
open Finset (mem_univ single_le_sum sum_congr sum_eq_zero sum_sub_distrib sum_le_card_nsmul
  sum_lt_sum card_le_univ sum_le_sum sum_const card_univ sum_nonneg)
open Set (mem_preimage mem_image mem_image_of_mem mem_iUnion mem_iInter mem_inter_iff mem_ofPred_eq
  mem_Iio mem_Iic mem_union mem_compl_iff mem_range mem_prod mem_singleton_iff)
open WithLp (toLp toLp_add toLp_sub toLp_sum ofLp_toLp)
open PiLp (continuous_toLp continuous_ofLp)

/-! ### Finite-Dataset Objective and Solution Theorems -/

/-- Generalized finite-dataset LP objective approximation without requiring `r = 0`. -/
theorem thm_obj_general (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (hD : ∀ x ∈ D, x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
      net.IsMLP ∧ ∀ x ∈ D, |(∑ j : Fin x.1.2, net.eval x.2 j 0) - x.2.lpOptVal.toReal| < δ := by
  let supF (y : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) := 2 * (y.1.1 + y.1.2); let L := D.sup supF
  let target : {m n : ℕ} → StandardMILP m n → Fin n → (Fin 1 → ℝ) :=
    fun {_ n} P _ ↦ ![P.lpOptVal.toReal / (n : ℝ)]
  obtain ⟨net, hmlp, heval⟩ := exists_relu_mpnn_realizing_bipartiteWL D L 1 target
    (fun x₁ hx₁ x₂ hx₂ _ _ hc hv _ ↦ by
      have h1 : supF x₁ ≤ L := Finset.le_sup (f := supF) hx₁
      have h2 : supF x₂ ≤ L := Finset.le_sup (f := supF) hx₂; dsimp only [supF] at h1 h2
      have hn : x₁.1.2 = x₂.1.2 := by
        simpa [bipartiteVarMultiset_def] using congrArg Multiset.card hv
      simp only [target, lpOptVal_eq_of_bipartiteWL_eq (by omega) hc hv, hn])
  refine ⟨L, net, hmlp, fun x hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos x.1.2 with hn0 | hn
  · rcases x with ⟨⟨m, n⟩, P⟩; dsimp only at hn0; subst hn0
    obtain ⟨y, hy⟩ := P.exists_isLPOptimal_of_finite_lpOptVal (hD ⟨(m, 0), P⟩ hx)
    simpa [lpOptVal_eq_coe_of_isLPOptimal hy, dotProduct] using hδ
  · have hsum : ∑ j : Fin x.1.2, net.eval x.2 j 0 = x.2.lpOptVal.toReal := by
      rw [sum_congr rfl fun j _ ↦ congrFun (heval x hx j) 0]
      simp [target, mul_div_cancel₀ x.2.lpOptVal.toReal (Nat.cast_ne_zero.mpr hn.ne')]
    simpa [hsum] using hδ

/-- Finite LP-relaxation datasets are approximated in objective value by 1D ReLU MPNNs. -/
theorem thm_obj (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (hD : ∀ x ∈ D, x.2.r = 0 ∧ x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
      net.IsMLP ∧ ∀ x ∈ D, |(∑ j : Fin x.1.2, net.eval x.2 j 0) - x.2.lpOptVal.toReal| < δ :=
  thm_obj_general D (fun x hx ↦ (hD x hx).2) hδ

/-- Generalized finite-dataset minimum-`ℓ₂`-norm LP solution approximation without `r = 0`. -/
theorem thm_sol_finite_general (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (hD : ∀ x ∈ D, x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
      net.IsMLP ∧ ∀ x ∈ D,
        Real.sqrt (∑ j : Fin x.1.2, (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2) < δ := by
  let supF (y : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) := 2 * (y.1.1 + y.1.2); let L := D.sup supF
  let target : {m n : ℕ} → StandardMILP m n → Fin n → (Fin 1 → ℝ) :=
    fun P j ↦ ![minNormOptSol P j]
  obtain ⟨net, hmlp, heval⟩ := exists_relu_mpnn_realizing_bipartiteWL D L 1 target
    (fun x₁ hx₁ x₂ hx₂ _ _ hc hv hcol ↦ by
      have h1 : supF x₁ ≤ L := Finset.le_sup (f := supF) hx₁
      have h2 : supF x₂ ≤ L := Finset.le_sup (f := supF) hx₂; dsimp only [supF] at h1 h2
      simp [target, minNormOptSol_eq_of_bipartiteWL_eq (by omega) hc hv (hD x₁ hx₁) hcol])
  refine ⟨L, net, hmlp, fun x hx ↦ ?_⟩
  have h0 : ∑ j : Fin x.1.2, (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2 = 0 :=
    sum_eq_zero fun j _ ↦ by rw [congrFun (heval x hx j) 0]; simp [target]
  simpa [h0] using hδ

/-- Finite LP datasets are approximated in `ℓ₂` norm around `minNormOptSol` by 1D ReLU MPNNs. -/
theorem thm_sol_finite (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (hD : ∀ x ∈ D, x.2.r = 0 ∧ x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
      net.IsMLP ∧ ∀ x ∈ D,
        Real.sqrt (∑ j : Fin x.1.2, (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2) < δ :=
  thm_sol_finite_general D (fun x hx ↦ (hD x hx).2) hδ

/-! ### Asymmetric LP Selector Counterexample -/

/-- Symmetric 1-constraint, 2-variable LP `min x₀ + x₁` subject to `-x₀ - x₁ ≤ -1`, `x ≥ 0`. -/
def asymmetricMPNNMILP : StandardMILP 1 2 where
  c := ![1, 1]; A := Matrix.of ![![-1, -1]]; b := ![-1]
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ); u := fun _ ↦ (⊤ : WithTop ℝ)
  r := 0; hr := Nat.zero_le 2

lemma asymmetricMPNNMILP_def :
    asymmetricMPNNMILP =
      { c := ![1, 1], A := Matrix.of ![![-1, -1]], b := ![-1],
        l := fun _ ↦ ((0 : ℝ) : WithBot ℝ), u := fun _ ↦ (⊤ : WithTop ℝ),
        r := 0, hr := Nat.zero_le 2 } := by
  unfold asymmetricMPNNMILP; rfl
/-- Asymmetric optimal LP solution `(0, 1)` for `asymmetricMPNNMILP`. -/
def asymmetricSelector : Fin 2 → ℝ := ![0, 1]
lemma asymmetricSelector_def : asymmetricSelector = ![0, 1] := by unfold asymmetricSelector; rfl

lemma asymmetricMPNNMILP_isLPOptimal : asymmetricMPNNMILP.IsLPOptimal asymmetricSelector := by
  rw [isLPOptimal_def, isLPFeasible_iff]
  refine ⟨⟨fun i ↦ by fin_cases i; simp [asymmetricMPNNMILP_def, asymmetricSelector_def,
    Matrix.mulVec, dotProduct], fun j ↦ by fin_cases j <;> simp [asymmetricMPNNMILP_def,
    asymmetricSelector_def]⟩, fun x hx ↦ ?_⟩
  rw [isLPFeasible_iff] at hx; have hi := hx.1 0; have hl0 := (hx.2 0).1; have hl1 := (hx.2 1).1
  simp only [asymmetricMPNNMILP_def, asymmetricSelector_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_mul, one_mul, zero_add] at hi hl0 hl1 ⊢; linarith

lemma eval_asymmetricMPNNMILP_eq {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut) :
    net.eval asymmetricMPNNMILP 0 = net.eval asymmetricMPNNMILP 1 := by
  have hvar : varFeatureVec asymmetricMPNNMILP 0 = varFeatureVec asymmetricMPNNMILP 1 := by
    rw [varFeatureVec_eq_iff]; simp [asymmetricMPNNMILP_def]
  have hnbr : asymmetricMPNNMILP.consNeighbors 0 = asymmetricMPNNMILP.consNeighbors 1 := by
    ext i; fin_cases i; simp [asymmetricMPNNMILP_def]
  have hst : ∀ l, (net.layerStates asymmetricMPNNMILP l).2 0 =
      (net.layerStates asymmetricMPNNMILP l).2 1 := fun l ↦ by
    induction l with | zero => simp [layerStates_zero, hvar] | succ l ih =>
      simp only [layerStates_succ, ih]; congr 1; rw [hnbr]
      exact sum_congr rfl fun i _ ↦ by fin_cases i; rfl
  simp only [eval_def, hst L]

/-- No bipartite MPNN can approximate `asymmetricSelector` on `asymmetricMPNNMILP` within ½. -/
theorem not_thm_sol_asymmetric_selector {L : ℕ} {dV dW mV mW : ℕ → ℕ}
    (net : BipartiteMPNN L dV dW mV mW 1) :
    1 / 2 < Real.sqrt (∑ j : Fin 2,
      (net.eval asymmetricMPNNMILP j 0 - asymmetricSelector j) ^ 2) := by
  set y := net.eval asymmetricMPNNMILP 0 0
  have hsum : ∑ j : Fin 2, (net.eval asymmetricMPNNMILP j 0 - asymmetricSelector j) ^ 2 =
      2 * (y - 1 / 2) ^ 2 + 1 / 2 := by
    rw [Fin.sum_univ_two, congrFun (eval_asymmetricMPNNMILP_eq net).symm 0]
    simp only [asymmetricSelector_def, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hsum, Real.lt_sqrt (by norm_num)]; nlinarith [sq_nonneg (y - 1 / 2)]

/-! ### Canonical Polish & Borel Space on `StandardMILP m n` -/

/-- Canonical Euclidean/discrete flat ambient space encoding `StandardMILP m n`. -/
abbrev FlatCode (m n : ℕ) : Type := (Fin n → ℝ) × (Fin m → Fin n → ℝ) ×
  (Fin m → ℝ) × (Fin n → Bool × ℝ) × (Fin n → Bool × ℝ) × Fin (n + 1)
private def botEnc (a : WithBot ℝ) : Bool × ℝ :=
  WithBot.recBotCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) a
private def topEnc (a : WithTop ℝ) : Bool × ℝ :=
  WithTop.recTopCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) a

/-- Closed embedding of `StandardMILP m n` into `FlatCode m n`. -/
def flatEmbed {m n : ℕ} (P : StandardMILP m n) : FlatCode m n :=
  (P.c, (fun i j ↦ P.A i j), P.b,
    fun j ↦ WithBot.recBotCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) (P.l j),
    fun j ↦ WithTop.recTopCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) (P.u j),
    ⟨P.r, Nat.lt_succ_of_le P.hr⟩)
lemma flatEmbed_def {m n : ℕ} (P : StandardMILP m n) : flatEmbed P = (P.c, (fun i j ↦ P.A i j),
    P.b, fun j ↦ WithBot.recBotCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) (P.l j),
    fun j ↦ WithTop.recTopCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) (P.u j),
    ⟨P.r, Nat.lt_succ_of_le P.hr⟩) := by unfold flatEmbed; rfl

private lemma botEnc_inj {a b : WithBot ℝ} (h : botEnc a = botEnc b) : a = b := by
  cases a <;> cases b <;> simp_all [botEnc]
private lemma topEnc_inj {a b : WithTop ℝ} (h : topEnc a = topEnc b) : a = b := by
  cases a <;> cases b <;> simp_all [topEnc]
private lemma flatEmbed_injective {m n : ℕ} :
    Function.Injective (flatEmbed (m := m) (n := n)) := fun P₁ P₂ h ↦ by
  simp only [flatEmbed_def, Prod.mk.injEq, Fin.mk.injEq] at h
  rcases h with ⟨hc, hA, hb, hl, hu, hr⟩
  exact StandardMILP.ext hc (Matrix.ext fun i j ↦ congrFun (congrFun hA i) j) hb
    (funext fun j ↦ botEnc_inj (congrFun hl j)) (funext fun j ↦ topEnc_inj (congrFun hu j)) hr

private lemma isClosed_range_flatEmbed {m n : ℕ} :
    IsClosed (Set.range (flatEmbed (m := m) (n := n))) := by
  let P (p : Bool × ℝ) := p = (false, 0) ∨ p.1 = true
  have hP (π : FlatCode m n → Fin n → Bool × ℝ) (hπ : Continuous π) :
      IsClosed (⋂ j : Fin n, {z | P (π z j)}) := isClosed_iInter fun j ↦
    (isClosed_eq ((continuous_apply j).comp hπ) continuous_const).union
      (isClosed_eq (continuous_fst.comp ((continuous_apply j).comp hπ)) continuous_const)
  rw [show Set.range (flatEmbed (m := m) (n := n)) =
      (⋂ j, {z | P (z.2.2.2.1 j)}) ∩ (⋂ j, {z | P (z.2.2.2.2.1 j)}) from by
    ext z; simp only [mem_range, mem_inter_iff, mem_iInter, mem_ofPred_eq, P]
    refine ⟨fun ⟨Q, hQ⟩ ↦ by subst hQ; simp only [flatEmbed_def]; exact ⟨fun j ↦ by
      cases Q.l j <;> simp, fun j ↦ by cases Q.u j <;> simp⟩, fun ⟨hl, hu⟩ ↦ ⟨⟨z.1,
      Matrix.of z.2.1, z.2.2.1, fun j ↦ if (z.2.2.2.1 j).1 then ((z.2.2.2.1 j).2 : WithBot ℝ)
      else ⊥, fun j ↦ if (z.2.2.2.2.1 j).1 then ((z.2.2.2.2.1 j).2 : WithTop ℝ) else ⊤,
      z.2.2.2.2.2.1, Nat.lt_succ_iff.mp z.2.2.2.2.2.2⟩, by
      rw [flatEmbed_def]; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext
        (funext fun j ↦ by rcases hl j with h | h <;> simp [Prod.ext_iff, h])
        (Prod.ext (funext fun j ↦ by rcases hu j with h | h <;> simp [Prod.ext_iff, h]) rfl))))⟩⟩]
  exact (hP _ (by fun_prop)).inter (hP _ (by fun_prop))

/-- Canonical Polish topology on `StandardMILP m n` induced by `flatEmbed`. -/
scoped instance instTopologicalSpaceStandardMILP (m n : ℕ) :
    TopologicalSpace (StandardMILP m n) :=
  TopologicalSpace.induced (flatEmbed (m := m) (n := n)) inferInstance
private lemma isClosedEmbedding_flatEmbed (m n : ℕ) :
    Topology.IsClosedEmbedding (flatEmbed (m := m) (n := n)) :=
  ⟨⟨⟨rfl⟩, flatEmbed_injective⟩, isClosed_range_flatEmbed⟩
scoped instance instT2SpaceStandardMILP (m n : ℕ) : T2Space (StandardMILP m n) :=
  (isClosedEmbedding_flatEmbed m n).isEmbedding.t2Space
scoped instance instSecondCountableTopologyStandardMILP (m n : ℕ) :
    SecondCountableTopology (StandardMILP m n) :=
  (isClosedEmbedding_flatEmbed m n).isEmbedding.secondCountableTopology
scoped instance instPolishSpaceStandardMILP (m n : ℕ) : PolishSpace (StandardMILP m n) := by
  have : PolishSpace ((Fin n → Bool × ℝ) × (Fin n → Bool × ℝ) × Fin (n + 1)) := inferInstance
  exact (isClosedEmbedding_flatEmbed m n).polishSpace
/-- Canonical Borel measurable space on `StandardMILP m n`. -/
scoped instance instMeasurableSpaceStandardMILP (m n : ℕ) : MeasurableSpace (StandardMILP m n) :=
  borel (StandardMILP m n)
scoped instance instBorelSpaceStandardMILP (m n : ℕ) : BorelSpace (StandardMILP m n) := ⟨rfl⟩

private lemma continuous_flatEmbed {m n : ℕ} : Continuous (flatEmbed (m := m) (n := n)) :=
  (isClosedEmbedding_flatEmbed m n).continuous
lemma continuous_c {m n : ℕ} : Continuous (fun P : StandardMILP m n ↦ P.c) :=
  continuous_fst.comp continuous_flatEmbed
lemma continuous_A {m n : ℕ} : Continuous (fun P : StandardMILP m n ↦ P.A) :=
  (by fun_prop : Continuous fun z : FlatCode m n ↦ z.2.1).comp continuous_flatEmbed
lemma continuous_b {m n : ℕ} : Continuous (fun P : StandardMILP m n ↦ P.b) :=
  (by fun_prop : Continuous fun z : FlatCode m n ↦ z.2.2.1).comp continuous_flatEmbed
private lemma continuous_botEnc {m n : ℕ} (j : Fin n) :
    Continuous (fun P : StandardMILP m n ↦ botEnc (P.l j)) :=
  (by fun_prop : Continuous fun z : FlatCode m n ↦ z.2.2.2.1 j).comp continuous_flatEmbed
private lemma continuous_topEnc {m n : ℕ} (j : Fin n) :
    Continuous (fun P : StandardMILP m n ↦ topEnc (P.u j)) :=
  (by fun_prop : Continuous fun z : FlatCode m n ↦ z.2.2.2.2.1 j).comp continuous_flatEmbed
lemma continuous_consFeatureVec {m n : ℕ} (i : Fin m) :
    Continuous (fun P : StandardMILP m n ↦ consFeatureVec P i) := by
  simp_rw [consFeatureVec_def]; exact continuous_pi fun _ ↦ (continuous_apply i).comp continuous_b

lemma continuous_varFeatureVec {m n : ℕ} (j : Fin n) :
    Continuous (fun P : StandardMILP m n ↦ varFeatureVec P j) := by
  have hI : Continuous fun b : Bool ↦ if b then (1 : ℝ) else 0 := continuous_of_discreteTopology
  refine continuous_pi fun k ↦ ?_; simp_rw [varFeatureVec_def]; fin_cases k
  · exact ((continuous_apply j).comp continuous_c).congr fun _ ↦
      (varFeatureEncode_apply_zero _ _ _ _).symm
  · exact (hI.comp (continuous_fst.comp (continuous_botEnc j))).congr fun P ↦ by
      cases h : P.l j <;> simp [h, botEnc, varFeatureEncode_apply_one]
  · exact (continuous_snd.comp (continuous_botEnc j)).congr fun P ↦ by
      cases h : P.l j <;> simp [h, botEnc, varFeatureEncode_apply_two]
  · exact (hI.comp (continuous_fst.comp (continuous_topEnc j))).congr fun P ↦ by
      cases h : P.u j <;> simp [h, topEnc, varFeatureEncode_apply_three]
  · exact (continuous_snd.comp (continuous_topEnc j)).congr fun P ↦ by
      cases h : P.u j <;> simp [h, topEnc, varFeatureEncode_apply_four]
  · exact ((continuous_of_discreteTopology (f := fun r : Fin (n + 1) ↦ if decide (j.val < r.val)
      then (1 : ℝ) else 0)).comp ((by fun_prop : Continuous fun z : FlatCode m n ↦
        z.2.2.2.2.2).comp continuous_flatEmbed)).congr fun _ ↦
          (varFeatureEncode_apply_five _ _ _ _).symm

private lemma continuous_bipartite_agg {α : Type*} [TopologicalSpace α] {a b dS dT dM dOut : ℕ}
    (nbr : α → Fin a → Finset (Fin b)) (A : α → Fin a → Fin b → ℝ)
    (s : α → Fin a → Fin dS → ℝ) (t : α → Fin b → Fin dT → ℝ)
    (p : (Fin dS → ℝ) → (Fin dM → ℝ) → Fin dOut → ℝ) (f : (Fin dT → ℝ) → ℝ → Fin dM → ℝ)
    (hp : Continuous fun q : (Fin dS → ℝ) × (Fin dM → ℝ) ↦ p q.1 q.2)
    (hf : Continuous fun q : (Fin dT → ℝ) × ℝ ↦ f q.1 q.2)
    (h0 : ∀ x i j, j ∉ nbr x i → f (t x j) (A x i j) = 0)
    (hs : Continuous s) (ht : Continuous t) (hA : Continuous A) :
    Continuous fun x i ↦ p (s x i) (∑ j ∈ nbr x i, f (t x j) (A x i j)) :=
  continuous_pi fun i ↦ hp.comp (((continuous_apply i).comp hs).prodMk
    ((continuous_finsetSum Finset.univ fun j _ ↦ hf.comp (((continuous_apply j).comp ht).prodMk
      ((continuous_apply j).comp ((continuous_apply i).comp hA)))).congr fun x ↦
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ h0 x i j hj).symm))

/-- Every layer state of `polyBipartiteMPNN M N L` is continuous on `StandardMILP m n`. -/
theorem continuous_polyBipartiteMPNN_layerStates_of_dim (M N m n L l : ℕ) :
    Continuous (fun P : StandardMILP m n ↦ (polyBipartiteMPNN M N L).layerStates P l) := by
  let net := polyBipartiteMPNN M N L; induction l with
  | zero =>
    simp_rw [layerStates_zero]
    exact (continuous_pi fun i ↦ (continuous_polyBipartiteMPNN_p0 M N L).comp
      (continuous_consFeatureVec i)).prodMk (continuous_pi fun j ↦
        (continuous_polyBipartiteMPNN_q0 M N L).comp (continuous_varFeatureVec j))
  | succ l ih =>
    simp_rw [layerStates_succ]
    refine (continuous_bipartite_agg StandardMILP.varNeighbors StandardMILP.A _ _ (net.p l)
      (net.f l) (continuous_polyBipartiteMPNN_p M N L l) (continuous_polyBipartiteMPNN_f M N L l)
      (fun P i j hj ↦ by simp [net, not_not.mp fun h ↦ hj ((mem_varNeighbors_iff P i j).mpr h)])
      (continuous_fst.comp ih) (continuous_snd.comp ih) continuous_A).prodMk
      (continuous_bipartite_agg StandardMILP.consNeighbors (fun P j i ↦ P.A i j) _ _ (net.q l)
      (net.g l) (continuous_polyBipartiteMPNN_q M N L l) (continuous_polyBipartiteMPNN_g M N L l)
      (fun P j i hi ↦ by simp [net, not_not.mp fun h ↦ hi ((mem_consNeighbors_iff P j i).mpr h)])
      (continuous_snd.comp ih) (continuous_fst.comp ih) (continuous_pi fun j ↦ continuous_pi
        fun i ↦ (continuous_apply j).comp ((continuous_apply i).comp continuous_A)))

/-- Every layer state of `polyBipartiteMPNN m n L` is continuous on `StandardMILP m n`. -/
theorem continuous_polyBipartiteMPNN_layerStates (m n L l : ℕ) :
    Continuous (fun P : StandardMILP m n ↦ (polyBipartiteMPNN m n L).layerStates P l) :=
  continuous_polyBipartiteMPNN_layerStates_of_dim m n m n L l

/-! ### Measurability of `lpOptVal` and `finiteMinNormOptSol` -/

private lemma continuous_dot_prod {m n : ℕ} {α : Type*} [TopologicalSpace α]
    (π : α → StandardMILP m n) (hπ : Continuous π) :
    Continuous (fun p : α × (Fin n → ℝ) ↦ (π p.1).c ⬝ᵥ p.2) :=
  continuous_finsetSum Finset.univ fun j _ ↦ ((continuous_apply j).comp
    (continuous_c.comp (hπ.comp continuous_fst))).mul ((continuous_apply j).comp continuous_snd)

private lemma isClosed_isLPFeasible {m n : ℕ} :
    IsClosed {p : StandardMILP m n × (Fin n → ℝ) | p.1.IsLPFeasible p.2} := by
  let hb (j : Fin n) := (continuous_botEnc (m := m) j).comp (continuous_fst (Y := Fin n → ℝ))
  let ht (j : Fin n) := (continuous_topEnc (m := m) j).comp (continuous_fst (Y := Fin n → ℝ))
  have hbot (a : WithBot ℝ) (y : ℝ) : ((botEnc a).1 = false ∨ (botEnc a).2 ≤ y) ↔ a ≤ y := by
    cases a <;> simp [botEnc]
  have htop (a : WithTop ℝ) (y : ℝ) : ((topEnc a).1 = false ∨ y ≤ (topEnc a).2) ↔ y ≤ a := by
    cases a <;> simp [topEnc]
  rw [show {p : StandardMILP m n × (Fin n → ℝ) | p.1.IsLPFeasible p.2} =
      (⋂ i : Fin m, {p | (∑ j : Fin n, p.1.A i j * p.2 j) ≤ p.1.b i}) ∩
      (⋂ j : Fin n, {p | (botEnc (p.1.l j)).1 = false ∨ (botEnc (p.1.l j)).2 ≤ p.2 j}) ∩
      (⋂ j : Fin n, {p | (topEnc (p.1.u j)).1 = false ∨ p.2 j ≤ (topEnc (p.1.u j)).2}) from by
    ext ⟨P, x⟩
    simp only [isLPFeasible_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, hbot, htop,
      forall_and]; tauto]
  exact ((isClosed_iInter fun i ↦ isClosed_le (continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp (continuous_A.comp
      continuous_fst))).mul ((continuous_apply j).comp continuous_snd))
    ((continuous_apply i).comp (continuous_b.comp continuous_fst))).inter (isClosed_iInter fun j ↦
      (isClosed_eq (continuous_fst.comp (hb j)) continuous_const).union (isClosed_le
        (continuous_snd.comp (hb j)) ((continuous_apply j).comp continuous_snd)))).inter
    (isClosed_iInter fun j ↦ (isClosed_eq (continuous_fst.comp (ht j)) continuous_const).union
      (isClosed_le ((continuous_apply j).comp continuous_snd) (continuous_snd.comp (ht j))))

private def Box (n N : ℕ) : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ j, |x j| ≤ (N : ℝ)}
private lemma exists_mem_box {n : ℕ} (x : Fin n → ℝ) : ∃ N : ℕ, x ∈ Box n N :=
  let ⟨N, hN⟩ := exists_nat_gt (∑ j : Fin n, |x j|)
  ⟨N, fun j ↦ (single_le_sum (f := fun j' ↦ |x j'|) (fun _ _ ↦ abs_nonneg _)
    (mem_univ j)).trans hN.le⟩
private lemma isClosed_exists_box {n : ℕ} {α : Type*} [TopologicalSpace α] (N : ℕ)
    {S : Set (α × (Fin n → ℝ))} (hS : IsClosed S) :
    IsClosed {a : α | ∃ x ∈ Box n N, (a, x) ∈ S} := by
  have hcomp : CompactSpace (Box n N) := isCompact_iff_compactSpace.mp ((show Box n N =
      Set.univ.pi fun _ : Fin n ↦ Set.Icc (-(N : ℝ)) (N : ℝ) from by ext x; simp [Box, abs_le,
        Pi.le_def, forall_and]) ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rw [show {a : α | ∃ x ∈ Box n N, (a, x) ∈ S} =
      Prod.fst '' ((fun p : α × Box n N ↦ (p.1, p.2.1)) ⁻¹' S) from by
    ext a; simp only [mem_ofPred_eq, mem_image, mem_preimage, Prod.exists, Subtype.exists]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨a, x, hx, h, rfl⟩, fun ⟨_, x, hx, h, rfl⟩ ↦ ⟨x, hx, h⟩⟩]
  exact @isClosedMap_fst_of_compactSpace α (Box n N) _ _ hcomp _
    (hS.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

/-- The LP optimal value `P ↦ P.lpOptVal` is Borel measurable on `StandardMILP m n`. -/
theorem measurable_lpOptVal {m n : ℕ} : Measurable (fun P : StandardMILP m n ↦ P.lpOptVal) := by
  refine measurable_of_Iio fun a ↦ ?_; induction a using EReal.rec with
  | bot => simp [Set.preimage]
  | top =>
    rw [show (fun P : StandardMILP m n ↦ P.lpOptVal) ⁻¹' Set.Iio ⊤ =
        ⋃ N : ℕ, {P : StandardMILP m n | ∃ x ∈ Box n N, P.IsLPFeasible x} from by
      ext P; simp only [mem_preimage, mem_Iio, lt_top_iff_ne_top, lpOptVal_def, ne_eq,
        subsetOptVal_eq_top_iff, ← Set.nonempty_iff_ne_empty, lpFeasibleSet_def, Set.Nonempty,
        mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨x, hx⟩ ↦ let ⟨N, hN⟩ := exists_mem_box x; ⟨N, x, hN, hx⟩,
        fun ⟨_, x, _, h⟩ ↦ ⟨x, h⟩⟩]
    exact MeasurableSet.iUnion fun N ↦ (isClosed_exists_box N isClosed_isLPFeasible).measurableSet
  | coe t =>
    rw [show (fun P : StandardMILP m n ↦ P.lpOptVal) ⁻¹' Set.Iio (t : EReal) = ⋃ N : ℕ, ⋃ k : ℕ,
        {P : StandardMILP m n | ∃ x ∈ Box n N, P.IsLPFeasible x ∧ P.c ⬝ᵥ x ≤ t - 1 / ((k : ℝ) + 1)}
      from by
      ext P; simp only [mem_preimage, mem_Iio, lpOptVal_def, subsetOptVal_def, sInf_lt_iff,
        mem_image, mem_lpFeasibleSet_iff, mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, hlt⟩ ↦ ?_, fun ⟨_, k, x, _, hx, hle⟩ ↦ ?_⟩
      · rw [EReal.coe_lt_coe_iff] at hlt; obtain ⟨N, hN⟩ := exists_mem_box x
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (t - P.c ⬝ᵥ x))
        have hk' : (1 : ℝ) / ((k : ℝ) + 1) ≤ t - P.c ⬝ᵥ x :=
          (div_le_comm₀ (by positivity) (sub_pos.mpr hlt)).mpr (by linarith)
        exact ⟨N, k, x, hN, hx, by linarith⟩
      · exact ⟨(P.c ⬝ᵥ x : ℝ), ⟨x, hx, rfl⟩, EReal.coe_lt_coe_iff.mpr
          (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun k ↦ (isClosed_exists_box N
      (isClosed_isLPFeasible.inter (isClosed_le (continuous_dot_prod id continuous_id)
        continuous_const))).measurableSet

/-- Canonical minimum-`ℓ₂`-norm LP optimal solution, zero-extended outside finite-LP instances. -/
noncomputable def finiteMinNormOptSol {m n : ℕ} (P : StandardMILP m n) : Fin n → ℝ :=
  if _ : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥ then minNormOptSol P else 0
lemma finiteMinNormOptSol_def {m n : ℕ} (P : StandardMILP m n) : finiteMinNormOptSol P =
    if _ : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥ then minNormOptSol P else 0 := by
  unfold finiteMinNormOptSol; rfl
lemma finiteMinNormOptSol_of_finite {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) : finiteMinNormOptSol P = minNormOptSol P := by
  rw [finiteMinNormOptSol_def]; exact dite_eq_left hfin
lemma finiteMinNormOptSol_of_not_finite {m n : ℕ} {P : StandardMILP m n}
    (hfin : ¬(P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥)) : finiteMinNormOptSol P = 0 := by
  rw [finiteMinNormOptSol_def]; exact dite_eq_right hfin

private lemma isLPOptimal_of_dot_le {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) {x : Fin n → ℝ} (hfeas : P.IsLPFeasible x)
    (hle : P.c ⬝ᵥ x ≤ P.lpOptVal.toReal) : P.IsLPOptimal x := by
  have hc_ge : P.lpOptVal.toReal ≤ P.c ⬝ᵥ x := by
    rw [lpOptVal_eq_coe_of_isLPOptimal (minNormOptSol_isLPOptimal hfin), EReal.toReal_coe]
    exact ((isLPOptimal_def _ _).mp (minNormOptSol_isLPOptimal hfin)).2 x hfeas
  rw [isLPOptimal_iff_dotProduct_eq_lpOptVal]
  exact ⟨hfeas, by rw [le_antisymm hle hc_ge, EReal.coe_toReal hfin.1 hfin.2]⟩
private lemma minNormOptSol_dot_le {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) : P.c ⬝ᵥ minNormOptSol P ≤ P.lpOptVal.toReal := by
  rw [lpOptVal_eq_coe_of_isLPOptimal (minNormOptSol_isLPOptimal hfin), EReal.toReal_coe]

private lemma measurable_of_finLP_box {m n : ℕ} {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {f : StandardMILP m n → ℝ} {G : StandardMILP m n → α}
    (hG : Measurable G) (hf0 : ∀ P, ¬(P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) → f P = 0)
    (hS : ∀ t : ℝ, ∃ S : Set (α × (Fin n → ℝ)), IsClosed S ∧
      ∀ P, (P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) → (f P ≤ t ↔ ∃ x : Fin n → ℝ, (G P, x) ∈ S)) :
    Measurable f := measurable_of_Iic fun t ↦ by
  obtain ⟨S, hS_cl, hiff⟩ := hS t
  let F := {P : StandardMILP m n | P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥}
  have hFm : MeasurableSet F := (measurable_lpOptVal (measurableSet_singleton ⊤).compl).inter
    (measurable_lpOptVal (measurableSet_singleton ⊥).compl)
  rw [show f ⁻¹' Set.Iic t = (F ∩ G ⁻¹' ⋃ N : ℕ, {q | ∃ x ∈ Box n N, (q, x) ∈ S}) ∪
      (if 0 ≤ t then Fᶜ else ∅) from by
    ext P; simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iUnion, F]
    by_cases hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥
    · rw [hiff P hfin]
      exact ⟨fun ⟨x, hx⟩ ↦ Or.inl ⟨hfin, let ⟨N, hN⟩ := exists_mem_box x; ⟨N, x, hN, hx⟩⟩,
        fun h ↦ h.elim (fun ⟨_, _, x, _, hx⟩ ↦ ⟨x, hx⟩) (fun h ↦ by split_ifs at h <;> simp_all)⟩
    · rw [hf0 P hfin]; split_ifs <;> simp [*]]
  exact (hFm.inter (hG (MeasurableSet.iUnion fun N ↦
    (isClosed_exists_box N hS_cl).measurableSet))).union (by
      split_ifs; exacts [hFm.compl, MeasurableSet.empty])

private lemma isClosed_lp_bounds {m n : ℕ} {α : Type*} [TopologicalSpace α]
    (g₁ g₂ : StandardMILP m n × α → ℝ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    IsClosed {p : (StandardMILP m n × α) × (Fin n → ℝ) |
      p.1.1.IsLPFeasible p.2 ∧ p.1.1.c ⬝ᵥ p.2 ≤ g₁ p.1 ∧ ∑ j : Fin n, (p.2 j) ^ 2 ≤ g₂ p.1} :=
  (isClosed_isLPFeasible.preimage ((continuous_fst.comp continuous_fst).prodMk
    continuous_snd)).inter ((isClosed_le (continuous_dot_prod Prod.fst continuous_fst)
      (hg₁.comp continuous_fst)).inter (isClosed_le (continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp continuous_snd).pow 2) (hg₂.comp continuous_fst)))

private lemma measurable_minSqNorm {m n : ℕ} :
    Measurable (fun P : StandardMILP m n ↦ ∑ j : Fin n, (finiteMinNormOptSol P j) ^ 2) := by
  refine measurable_of_finLP_box (measurable_id.prodMk measurable_lpOptVal.ereal_toReal)
    (fun P hnf ↦ by simp [finiteMinNormOptSol_of_not_finite hnf]) fun t ↦ ⟨_, isClosed_lp_bounds
      Prod.snd (fun _ ↦ t) continuous_snd continuous_const, fun P hfin ↦ ?_⟩
  rw [finiteMinNormOptSol_of_finite hfin]
  exact ⟨fun hle ↦ ⟨minNormOptSol P, ((isLPOptimal_def _ _).mp
      (minNormOptSol_isLPOptimal hfin)).1, minNormOptSol_dot_le hfin, hle⟩,
    fun ⟨x, hfeas, hle_c, hle_sq⟩ ↦
      (minNormOptSol_sum_sq_le hfin (isLPOptimal_of_dot_le hfin hfeas hle_c)).trans hle_sq⟩

/-- Each coordinate `P ↦ finiteMinNormOptSol P k` is Borel measurable on `StandardMILP m n`. -/
theorem measurable_finiteMinNormOptSol {m n : ℕ} (k : Fin n) :
    Measurable (fun P : StandardMILP m n ↦ finiteMinNormOptSol P k) := by
  refine measurable_of_finLP_box (measurable_id.prodMk
    (measurable_lpOptVal.ereal_toReal.prodMk measurable_minSqNorm))
    (fun P hnf ↦ by simp [finiteMinNormOptSol_of_not_finite hnf]) fun a ↦ ⟨_,
      (isClosed_lp_bounds (fun p ↦ p.2.1) (fun p ↦ p.2.2) (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).inter
        (isClosed_le ((continuous_apply k).comp continuous_snd) (continuous_const (y := a))),
      fun P hfin ↦ ?_⟩
  rw [finiteMinNormOptSol_of_finite hfin]
  exact ⟨fun hka ↦ ⟨minNormOptSol P, ⟨((isLPOptimal_def _ _).mp
      (minNormOptSol_isLPOptimal hfin)).1, minNormOptSol_dot_le hfin, le_rfl⟩, hka⟩,
    fun ⟨x, ⟨hfeas, hle_c, hle_sq⟩, hxka⟩ ↦ by
      rwa [← eq_minNormOptSol_of_sum_sq_le hfin (isLPOptimal_of_dot_le hfin hfeas hle_c) hle_sq]⟩

/-- Coordinate `P ↦ minNormOptSol P.1 k` is Borel measurable on the finite-LP locus. -/
theorem measurable_minNormOptSol_subtype {m n : ℕ} (k : Fin n) :
    Measurable (fun P : {P : StandardMILP m n | P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥} ↦
      minNormOptSol P.1 k) := by
  rw [show (fun P : {P : StandardMILP m n | P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥} ↦
      minNormOptSol P.1 k) = fun P ↦ finiteMinNormOptSol P.1 k from
    funext fun P ↦ (congrFun (finiteMinNormOptSol_of_finite P.2) k).symm]
  exact (measurable_finiteMinNormOptSol k).comp measurable_subtype_coe

/-! ### Layerwise ReLU Approximation and Measurable-Dataset Theorem (`thm:sol`) -/

private lemma continuous_fin_append {a b : ℕ} :
    Continuous (fun p : (Fin a → ℝ) × (Fin b → ℝ) ↦ Fin.append p.1 p.2) :=
  continuous_pi fun k ↦ Fin.addCases (fun i ↦ ((continuous_apply i).comp continuous_fst).congr
    fun _ ↦ by simp) (fun j ↦ ((continuous_apply j).comp continuous_snd).congr fun _ ↦ by simp) k
private lemma fin_append_sub {a b : ℕ} (u₁ u₂ : Fin a → ℝ) (v₁ v₂ : Fin b → ℝ) :
    Fin.append u₁ v₁ - Fin.append u₂ v₂ = Fin.append (u₁ - u₂) (v₁ - v₂) :=
  funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
private lemma norm_toLp_append_le {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) :
    ‖toLp 2 (Fin.append u v)‖ ≤ ‖toLp 2 u‖ + ‖toLp 2 v‖ := by
  have hsq : ‖toLp 2 (Fin.append u v)‖ ^ 2 = ‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  exact le_of_sq_le_sq (by rw [hsq]; nlinarith [norm_nonneg (toLp 2 u), norm_nonneg (toLp 2 v)])
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
private lemma norm_toLp_finOne (x : Fin 1 → ℝ) : ‖toLp 2 x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
private lemma exists_bound_on_compact {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {φ : α → ℝ} (hφ : Continuous φ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ K, φ a ≤ R :=
  let ⟨B, hB⟩ := hK.bddAbove_image hφ.continuousOn
  ⟨max B 0, le_max_right _ _, fun _ ha ↦ (hB (mem_image_of_mem φ ha)).trans (le_max_left _ _)⟩
private lemma exists_sum_norm_bound {α : Type*} [TopologicalSpace α] {ι d : ℕ} {K : Set α}
    (hK : IsCompact K) (f : α → Fin ι → Fin d → ℝ) (hf : ∀ i, Continuous (fun a ↦ f a i)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ K, ∑ i : Fin ι, ‖toLp 2 (f a i)‖ ≤ R :=
  exists_bound_on_compact hK (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_norm.comp ((continuous_toLp 2 _).comp (hf i)))
private lemma norm_toLp_le_sum {ι d : ℕ} {f : Fin ι → Fin d → ℝ} {R : ℝ}
    (hR : ∑ i : Fin ι, ‖toLp 2 (f i)‖ ≤ R) (i : Fin ι) : ‖toLp 2 (f i)‖ ≤ R :=
  (single_le_sum (f := fun j ↦ ‖toLp 2 (f j)‖) (fun _ _ ↦ norm_nonneg _) (mem_univ i)).trans hR
private lemma norm_sum_toLp_le {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → Fin d → ℝ} {B : ℝ}
    (h : ∑ i ∈ s, ‖toLp 2 (f i)‖ ≤ B) : ‖toLp 2 (∑ i ∈ s, f i)‖ ≤ B := by
  rw [toLp_sum]; exact (norm_sum_le _ _).trans h

private lemma exists_relu_mlp_approx_near_closedBall {dIn dOut : ℕ}
    (g : (Fin dIn → ℝ) → (Fin dOut → ℝ)) (hg : Continuous g) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (Φ : ANN) (_hin : Φ.inDim = dIn) (_hout : Φ.outDim = dOut), 0 < δ ∧ δ ≤ 1 ∧
      ∀ x x₀ : Fin dIn → ℝ, ‖toLp 2 x₀‖ ≤ R → ‖toLp 2 (x - x₀)‖ < δ →
        ‖toLp 2 (Φ.realizeAt relu _hin _hout x - g x₀)‖ < ε := by
  let R' := max R 0 + 1; let gE := fun z : EuclideanSpace ℝ (Fin dIn) ↦ toLp 2 (g z.ofLp)
  have hgE : Continuous gE := (continuous_toLp 2 _).comp (hg.comp (continuous_ofLp 2 _))
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall (0 :
    EuclideanSpace ℝ (Fin dIn)) R').uniformContinuousOn_of_continuous hgE.continuousOn)
    (ε / 2) (half_pos hε)
  have hnp : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, relu x = p.eval x := fun ⟨p, hp⟩ ↦ by
    have hp0 := Polynomial.eq_zero_of_infinite_isRoot p ((Set.Iio_infinite 0).mono fun x hx ↦
      (hp x).symm.trans (relu_eq_zero_of_nonpos (mem_Iio.mp hx).le))
    simpa [hp0, relu_eq_self_of_nonneg zero_le_one] using hp 1
  obtain ⟨_, W₁, b₁, W₂, b₂, hap⟩ := exists_singleHiddenLayerVec_approx_compact continuous_relu
    hnp (isCompact_closedBall 0 R') hgE.continuousOn (half_pos hε)
  refine ⟨min δ₀ 1, ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂, ANN.inDim_singleHiddenLayerVec _ _ _ _,
    ANN.outDim_singleHiddenLayerVec _ _ _ _, lt_min hδ₀ zero_lt_one, min_le_right _ _,
    fun x x₀ hx₀ hdx ↦ ?_⟩
  have hmem₀ : toLp 2 x₀ ∈ Metric.closedBall 0 R' := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0]
  have hmem : toLp 2 x ∈ Metric.closedBall 0 R' := by
    have ht := norm_add_le (toLp 2 x₀) (toLp 2 (x - x₀))
    rw [← toLp_add, add_sub_cancel] at ht; rw [Metric.mem_closedBall, dist_zero_right]
    linarith [le_max_left R 0, hdx.trans_le (min_le_right δ₀ 1)]
  have hap_x : ‖toLp 2 ((ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂).realizeAt relu
      (ANN.inDim_singleHiddenLayerVec _ _ _ _) (ANN.outDim_singleHiddenLayerVec _ _ _ _) x) -
      gE (toLp 2 x)‖ < ε / 2 := hap (toLp 2 x) hmem
  rw [toLp_sub]
  exact (sub_add_sub_cancel _ (gE (toLp 2 x)) _ ▸ norm_add_le _ _).trans_lt ((add_lt_add hap_x
    (huc _ hmem _ hmem₀ (by
      simpa [dist_eq_norm, ← toLp_sub] using hdx.trans_le (min_le_left δ₀ 1)))).trans_eq
    (add_halves ε))

private lemma exists_relu_pair_approx {d₁ d₂ dOut : ℕ}
    (fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ))
    (hfn : Continuous fun p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ fn p.1 p.2) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∃ fnHat : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ),
      IsReluMLPTwo fnHat ∧ ∀ x x₀ y y₀, ‖toLp 2 x₀‖ + ‖toLp 2 y₀‖ ≤ R →
        ‖toLp 2 (x - x₀)‖ + ‖toLp 2 (y - y₀)‖ < δ → ‖toLp 2 (fnHat x y - fn x₀ y₀)‖ < ε := by
  have hcL : Continuous (finLeft (m := d₁) (n := d₂)) := continuous_pi fun i ↦
    (continuous_apply (Fin.castAdd d₂ i)).congr fun z ↦ by
      rw [← Fin.append_left (finLeft z) (finRight z) i, append_finLeft_finRight]
  have hcR : Continuous (finRight (m := d₁) (n := d₂)) := continuous_pi fun j ↦
    (continuous_apply (Fin.natAdd d₁ j)).congr fun z ↦ by
      rw [← Fin.append_right (finLeft z) (finRight z) j, append_finLeft_finRight]
  obtain ⟨δ, Φ, hin, hout, hδ, _, hap⟩ := exists_relu_mlp_approx_near_closedBall
    (fun z : Fin (d₁ + d₂) → ℝ ↦ fn (finLeft z) (finRight z)) (hfn.comp (hcL.prodMk hcR)) R hε
  exact ⟨δ, hδ, fun a b ↦ Φ.realizeAt relu hin hout (Fin.append a b),
    (isReluMLPTwo_iff _).mpr ⟨Φ, hin, hout, fun _ _ ↦ rfl⟩, fun x x₀ y y₀ hR hd ↦ by
      simpa [finLeft_append, finRight_append] using hap (Fin.append x y) (Fin.append x₀ y₀)
        ((norm_toLp_append_le x₀ y₀).trans hR)
        (by rw [fin_append_sub]; exact (norm_toLp_append_le _ _).trans_lt hd)⟩

private lemma exists_bound_on_finset_compact (S : Finset (ℕ × ℕ))
    {K : ∀ mn : ℕ × ℕ, Set (StandardMILP mn.1 mn.2)} (hK : ∀ mn ∈ S, IsCompact (K mn))
    (φ : ∀ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 → ℝ) (hφ : ∀ mn ∈ S, Continuous (φ mn)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ mn ∈ S, ∀ P ∈ K mn, φ mn P ≤ R := by
  have hex : ∀ mn : ℕ × ℕ, ∃ R : ℝ, 0 ≤ R ∧ (mn ∈ S → ∀ P ∈ K mn, φ mn P ≤ R) := fun mn ↦ by
    by_cases h : mn ∈ S
    · obtain ⟨R, hR0, hR⟩ := exists_bound_on_compact (hK mn h) (hφ mn h)
      exact ⟨R, hR0, fun _ ↦ hR⟩
    · exact ⟨0, le_rfl, fun hm ↦ absurd hm h⟩
  choose R hR0 hR using hex
  refine ⟨∑ mn ∈ S, R mn, sum_nonneg fun mn _ ↦ hR0 mn, fun mn hmn P hP ↦
    (hR mn hmn P hP).trans (single_le_sum (fun mn' _ ↦ hR0 mn') hmn)⟩

private lemma exists_sum_norm_bound_finset (S : Finset (ℕ × ℕ))
    {K : ∀ mn : ℕ × ℕ, Set (StandardMILP mn.1 mn.2)} (hK : ∀ mn ∈ S, IsCompact (K mn))
    {a : ℕ × ℕ → ℕ} {d : ℕ}
    (f : ∀ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 → Fin (a mn) → Fin d → ℝ)
    (hf : ∀ mn ∈ S, ∀ i, Continuous (fun P ↦ f mn P i)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ mn ∈ S, ∀ P ∈ K mn, ∑ i : Fin (a mn), ‖toLp 2 (f mn P i)‖ ≤ R :=
  exists_bound_on_finset_compact S hK (fun mn P ↦ ∑ i : Fin (a mn), ‖toLp 2 (f mn P i)‖)
    fun mn hmn ↦ continuous_finsetSum Finset.univ fun i _ ↦
      continuous_norm.comp ((continuous_toLp 2 _).comp (hf mn hmn i))

private lemma exists_agg_mlp_approx_finset {S : Finset (ℕ × ℕ)}
    {K : ∀ mn : ℕ × ℕ, Set (StandardMILP mn.1 mn.2)} (hK : ∀ mn ∈ S, IsCompact (K mn))
    {a b : ℕ × ℕ → ℕ} {B : ℕ} (hb : ∀ mn ∈ S, b mn ≤ B)
    (nbr : ∀ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 → Fin (a mn) → Finset (Fin (b mn)))
    (A : ∀ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 → Fin (a mn) → Fin (b mn) → ℝ)
    (RA : ℝ) (hRA : ∀ mn ∈ S, ∀ P ∈ K mn, ∀ i j, |A mn P i j| ≤ RA)
    {dS dT dM dOut : ℕ}
    (s₀ : ∀ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 → Fin (a mn) → Fin dS → ℝ)
    (hs : ∀ mn ∈ S, Continuous (s₀ mn))
    (t₀ : ∀ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 → Fin (b mn) → Fin dT → ℝ)
    (ht : ∀ mn ∈ S, Continuous (t₀ mn))
    (f₀ : (Fin dT → ℝ) → ℝ → Fin dM → ℝ) (hf : Continuous fun q : (Fin dT → ℝ) × ℝ ↦ f₀ q.1 q.2)
    (p₀ : (Fin dS → ℝ) → (Fin dM → ℝ) → Fin dOut → ℝ)
    (hp : Continuous fun q : (Fin dS → ℝ) × (Fin dM → ℝ) ↦ p₀ q.1 q.2) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ (fHat : (Fin dT → ℝ) → ℝ → Fin dM → ℝ)
        (pHat : (Fin dS → ℝ) → (Fin dM → ℝ) → Fin dOut → ℝ),
      IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ fHat t (e 0)) ∧ IsReluMLPTwo pHat ∧
      ∀ mn ∈ S, ∀ P ∈ K mn, ∀ (sP : Fin (a mn) → Fin dS → ℝ) (tP : Fin (b mn) → Fin dT → ℝ),
        (∀ i, ‖toLp 2 (sP i - s₀ mn P i)‖ < δ) → (∀ j, ‖toLp 2 (tP j - t₀ mn P j)‖ < δ) →
        ∀ i, ‖toLp 2 (pHat (sP i) (∑ j ∈ nbr mn P i, fHat (tP j) (A mn P i j)) -
          p₀ (s₀ mn P i) (∑ j ∈ nbr mn P i, f₀ (t₀ mn P j) (A mn P i j)))‖ < η := by
  obtain ⟨RS, _, hRS⟩ := exists_sum_norm_bound_finset S hK s₀ fun mn hmn i ↦
    (continuous_apply i).comp (hs mn hmn)
  obtain ⟨RT, _, hRT⟩ := exists_sum_norm_bound_finset S hK t₀ fun mn hmn j ↦
    (continuous_apply j).comp (ht mn hmn)
  obtain ⟨Rf, hRf_nn, hRf⟩ := exists_bound_on_compact ((isCompact_closedBall (0 : EuclideanSpace
    ℝ (Fin dT)) RT).prod isCompact_Icc) ((continuous_norm.comp ((continuous_toLp 2 _).comp
      hf)).comp ((continuous_ofLp 2 _).prodMap continuous_id))
  obtain ⟨δp, hδp, pHat, hp_mlp, hp_ap⟩ := exists_relu_pair_approx p₀ hp (RS + B * Rf) hη
  obtain ⟨δf, hδf, f₂, hf₂, hf_ap⟩ := exists_relu_pair_approx (d₁ := dT) (d₂ := 1)
    (fun t e ↦ f₀ t (e 0)) (hf.comp (continuous_fst.prodMk ((continuous_apply 0).comp
      continuous_snd))) (RT + RA) (ε := (δp / 2) / ((B : ℝ) + 1)) (by positivity)
  have hf_eq : (fun t (e : Fin 1 → ℝ) ↦ f₂ t (fun _ ↦ e 0)) = f₂ := funext fun t ↦ funext fun e ↦
    congrArg (f₂ t) (funext fun u ↦ congrArg e (Subsingleton.elim 0 u))
  refine ⟨min (δp / 2) δf, by positivity, fun t a ↦ f₂ t (fun _ ↦ a), pHat, hf_eq ▸ hf₂,
    hp_mlp, fun mn hmn P hP sP tP hs_err ht_err i ↦ ?_⟩
  let msg := ∑ j ∈ nbr mn P i, f₂ (tP j) (fun _ ↦ A mn P i j)
  let msg₀ := ∑ j ∈ nbr mn P i, f₀ (t₀ mn P j) (A mn P i j)
  have hcard : ((nbr mn P i).card : ℝ) ≤ B :=
    Nat.cast_le.mpr (((card_le_univ _).trans_eq (Fintype.card_fin (b mn))).trans (hb mn hmn))
  have hmsg₀ : ‖toLp 2 msg₀‖ ≤ (B : ℝ) * Rf := norm_sum_toLp_le (nbr mn P i)
    ((sum_le_card_nsmul (nbr mn P i) _ Rf fun j _ ↦ hRf (toLp 2 (t₀ mn P j), A mn P i j)
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using
          norm_toLp_le_sum (hRT mn hmn P hP) j,
        abs_le.mp (hRA mn hmn P hP i j)⟩).trans (by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hRf_nn))
  have hmsg_err : ‖toLp 2 (msg - msg₀)‖ < δp / 2 := by
    have hf_b : ∀ j ∈ nbr mn P i, ‖toLp 2 (f₂ (tP j) (fun _ ↦ A mn P i j) -
        f₀ (t₀ mn P j) (A mn P i j))‖ ≤ (δp / 2) / ((B : ℝ) + 1) := fun j _ ↦
      (hf_ap (tP j) (t₀ mn P j) (fun _ ↦ A mn P i j) (fun _ ↦ A mn P i j) (by
          simpa [norm_toLp_finOne] using
            add_le_add (norm_toLp_le_sum (hRT mn hmn P hP) j) (hRA mn hmn P hP i j))
        (by simpa [sub_self] using (ht_err j).trans_le (min_le_right _ _))).le
    rw [← sum_sub_distrib]
    have hlt : (B : ℝ) * ((δp / 2) / ((B : ℝ) + 1)) < δp / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [half_pos hδp]
    exact ((norm_sum_toLp_le (nbr mn P i) (sum_le_card_nsmul (nbr mn P i) _ _ hf_b)).trans_eq
      (nsmul_eq_mul _ _)).trans_lt
        ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_lt hlt)
  exact hp_ap (sP i) (s₀ mn P i) msg msg₀
    (add_le_add (norm_toLp_le_sum (hRS mn hmn P hP) i) hmsg₀)
    ((add_lt_add ((hs_err i).trans_le (min_le_left _ _)) hmsg_err).trans_eq (add_halves δp))

private lemma layerStates_congr_lt {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net₁ net₂ : BipartiteMPNN L dV dW mV mW dOut) {m n : ℕ} (P : StandardMILP m n) :
    ∀ k : ℕ, net₁.p0 = net₂.p0 → net₁.q0 = net₂.q0 → (∀ l < k, net₁.p l = net₂.p l ∧
      net₁.q l = net₂.q l ∧ net₁.f l = net₂.f l ∧ net₁.g l = net₂.g l) →
      net₁.layerStates P k = net₂.layerStates P k := fun k hp0 hq0 hlt ↦ by
  induction k with | zero => simp [layerStates_zero, hp0, hq0] | succ k ih =>
    obtain ⟨hp, hq, hf, hg⟩ := hlt k (Nat.lt_succ_self k)
    simp [layerStates_succ, ih fun l hl ↦ hlt l (Nat.lt_succ_of_lt hl), hp, hq, hf, hg]

private def IsMLPPrefix {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut) (k : ℕ) : Prop :=
  IsReluMLP net.p0 ∧ IsReluMLP net.q0 ∧ ∀ l < k, IsReluMLPTwo (net.p l) ∧
    IsReluMLPTwo (net.q l) ∧ IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ net.f l t (e 0)) ∧
    IsReluMLPTwo (fun s (e : Fin 1 → ℝ) ↦ net.g l s (e 0))

private lemma exists_relu_mpnn_prefix_approx_finset (S : Finset (ℕ × ℕ)) (M N L₀ : ℕ)
    {K : ∀ mn : ℕ × ℕ, Set (StandardMILP mn.1 mn.2)} (hK : ∀ mn ∈ S, IsCompact (K mn))
    (hm : ∀ mn ∈ S, mn.1 ≤ M) (hn : ∀ mn ∈ S, mn.2 ≤ N) :
    ∀ k : ℕ, ∀ {η : ℝ}, 0 < η →
      ∃ net : BipartiteMPNN (L₀ + 1) (polyDV M N L₀) (polyDW M N L₀)
        (polyMV M N L₀) (polyMW M N L₀) 1, IsMLPPrefix net k ∧
          ∀ mn ∈ S, ∀ P ∈ K mn,
            (∀ i : Fin mn.1, ‖toLp 2 ((net.layerStates P k).1 i -
              ((polyBipartiteMPNN M N L₀).layerStates P k).1 i)‖ < η) ∧
            (∀ j : Fin mn.2, ‖toLp 2 ((net.layerStates P k).2 j -
              ((polyBipartiteMPNN M N L₀).layerStates P k).2 j)‖ < η)
  | 0, η, hη => by
    obtain ⟨RV0, _, hRV0⟩ := exists_sum_norm_bound_finset S hK
      (fun mn ↦ consFeatureVec (m := mn.1) (n := mn.2))
      fun mn _ i ↦ continuous_consFeatureVec i
    obtain ⟨RW0, _, hRW0⟩ := exists_sum_norm_bound_finset S hK
      (fun mn ↦ varFeatureVec (m := mn.1) (n := mn.2))
      fun mn _ j ↦ continuous_varFeatureVec j
    obtain ⟨_, Φp0, hinp, houtp, hδp0, _, hp0_ap⟩ := exists_relu_mlp_approx_near_closedBall
      (polyBipartiteMPNN M N L₀).p0 (continuous_polyBipartiteMPNN_p0 M N L₀) RV0 hη
    obtain ⟨_, Φq0, hinq, houtq, hδq0, _, hq0_ap⟩ := exists_relu_mlp_approx_near_closedBall
      (polyBipartiteMPNN M N L₀).q0 (continuous_polyBipartiteMPNN_q0 M N L₀) RW0 hη
    exact ⟨⟨Φp0.realizeAt relu hinp houtp, Φq0.realizeAt relu hinq houtq, 0, 0, 0, 0, 0⟩,
      ⟨(isReluMLP_def _).mpr ⟨Φp0, hinp, houtp, fun _ ↦ rfl⟩, (isReluMLP_def _).mpr
        ⟨Φq0, hinq, houtq, fun _ ↦ rfl⟩, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩,
      fun mn hmn P hP ↦ by
      rw [layerStates_zero, layerStates_zero]
      exact ⟨fun i ↦ hp0_ap _ _ (norm_toLp_le_sum (hRV0 mn hmn P hP) i) (by simpa using hδp0),
        fun j ↦ hq0_ap _ _ (norm_toLp_le_sum (hRW0 mn hmn P hP) j) (by simpa using hδq0)⟩⟩
  | k + 1, η, hη => by
    let net₀ := polyBipartiteMPNN M N L₀
    have hck (mn : ℕ × ℕ) := continuous_polyBipartiteMPNN_layerStates_of_dim M N mn.1 mn.2 L₀ k
    obtain ⟨RA, _, hRA⟩ := exists_bound_on_finset_compact S hK
      (fun mn P ↦ ∑ i : Fin mn.1, ∑ j : Fin mn.2, |P.A i j|) fun mn _ ↦
        continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_A)).abs
    have hRA_P (mn : ℕ × ℕ) (hmn : mn ∈ S) (P : StandardMILP mn.1 mn.2) (hP : P ∈ K mn)
        (i : Fin mn.1) (j : Fin mn.2) : |P.A i j| ≤ RA :=
      (single_le_sum (f := fun j' ↦ |P.A i j'|) (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans
        ((single_le_sum (f := fun i' ↦ ∑ j', |P.A i' j'|)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans (hRA mn hmn P hP))
    obtain ⟨δV, hδV, f_k, p_k, hf_mlp, hp_mlp, hp_upd⟩ := exists_agg_mlp_approx_finset hK hn
      (fun mn ↦ StandardMILP.varNeighbors) (fun mn ↦ StandardMILP.A) RA hRA_P
      (fun mn P ↦ (net₀.layerStates P k).1) (fun mn _ ↦ continuous_fst.comp (hck mn))
      (fun mn P ↦ (net₀.layerStates P k).2) (fun mn _ ↦ continuous_snd.comp (hck mn))
      (net₀.f k) (continuous_polyBipartiteMPNN_f M N L₀ k) (net₀.p k)
      (continuous_polyBipartiteMPNN_p M N L₀ k) hη
    obtain ⟨δW, hδW, g_k, q_k, hg_mlp, hq_mlp, hq_upd⟩ := exists_agg_mlp_approx_finset hK hm
      (fun mn ↦ StandardMILP.consNeighbors) (fun mn P j i ↦ P.A i j) RA
      (fun mn hmn P hP j i ↦ hRA_P mn hmn P hP i j)
      (fun mn P ↦ (net₀.layerStates P k).2) (fun mn _ ↦ continuous_snd.comp (hck mn))
      (fun mn P ↦ (net₀.layerStates P k).1) (fun mn _ ↦ continuous_fst.comp (hck mn))
      (net₀.g k) (continuous_polyBipartiteMPNN_g M N L₀ k) (net₀.q k)
      (continuous_polyBipartiteMPNN_q M N L₀ k) hη
    obtain ⟨netP, ⟨hp0P, hq0P, hprevMLP⟩, hprevErr⟩ :=
      exists_relu_mpnn_prefix_approx_finset S M N L₀ hK hm hn k (η := min δV δW) (lt_min hδV hδW)
    let net : BipartiteMPNN (L₀ + 1) (polyDV M N L₀) (polyDW M N L₀)
        (polyMV M N L₀) (polyMW M N L₀) 1 := ⟨netP.p0, netP.q0,
      fun l ↦ if h : l = k then h ▸ p_k else netP.p l,
      fun l ↦ if h : l = k then h ▸ q_k else netP.q l,
      fun l ↦ if h : l = k then h ▸ f_k else netP.f l,
      fun l ↦ if h : l = k then h ▸ g_k else netP.g l, netP.r⟩
    refine ⟨net, ⟨hp0P, hq0P, fun l hl ↦ ?_⟩, fun mn hmn P hP ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
      · simp only [net, dite_eq_right hlt.ne]; exact hprevMLP l hlt
      · simpa [net] using ⟨hp_mlp, hq_mlp, hf_mlp, hg_mlp⟩
    · obtain ⟨hV_err, hW_err⟩ := hprevErr mn hmn P hP
      rw [layerStates_succ, layerStates_succ,
        layerStates_congr_lt net netP P k rfl rfl fun l hl ↦ by simp [net, dite_eq_right hl.ne]]
      simp only [net]
      exact ⟨hp_upd mn hmn P hP _ _ (fun i ↦ (hV_err i).trans_le (min_le_left _ _))
          (fun j ↦ (hW_err j).trans_le (min_le_left _ _)),
        hq_upd mn hmn P hP _ _ (fun j ↦ (hW_err j).trans_le (min_le_right _ _))
          (fun i ↦ (hV_err i).trans_le (min_le_right _ _))⟩

private noncomputable def quantPt (rInt : ℝ) (x : ℝ) : ℝ :=
  ((⌊x / rInt⌋ : ℤ) : ℝ) * rInt + rInt / 2

private lemma abs_sub_quantPt_le {rInt : ℝ} (hr : 0 < rInt) (x : ℝ) :
    |x - quantPt rInt x| ≤ rInt / 2 := by
  have h1 := (le_div_iff₀ hr).mp (Int.floor_le (x / rInt))
  have h2 := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (x / rInt))
  rw [abs_le]; constructor <;> dsimp [quantPt] <;> linarith

private lemma exists_compact_step_approx_fiber {m n : ℕ}
    (μ : MeasureTheory.Measure (StandardMILP m n)) (D : Set (StandardMILP m n))
    (hDm : MeasurableSet D) (hDfin : μ D < ⊤) {rInt η : ℝ} (hrInt : 0 < rInt) (hη : 0 < η) :
    ∃ K : Set (StandardMILP m n), K ⊆ D ∧ IsCompact K ∧ μ (D \ K) < ENNReal.ofReal η ∧
      Continuous (fun x : K × Fin n ↦ quantPt rInt (finiteMinNormOptSol x.1.1 x.2)) := by
  classical
  let B (R : ℕ) := D ∩ {P | ∀ j : Fin n, |finiteMinNormOptSol P j| ≤ (R : ℝ)}
  have hBm (R : ℕ) : MeasurableSet (B R) := hDm.inter (by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun j ↦
      (continuous_abs.measurable.comp (measurable_finiteMinNormOptSol j)) measurableSet_Iic)
  have hUnion : (⋃ R : ℕ, B R) = D := Set.Subset.antisymm
    (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) fun P hP ↦
    let ⟨R, hR⟩ := exists_mem_box (finiteMinNormOptSol P); mem_iUnion.mpr ⟨R, hP, hR⟩
  have htend := tendsto_measure_iInter_atTop (μ := μ)
    (fun R ↦ (hDm.diff (hBm R)).nullMeasurableSet) (fun _ _ hle P ⟨h1, h2⟩ ↦ ⟨h1,
      fun hB ↦ h2 ⟨hB.1, fun j ↦ (hB.2 j).trans (by exact_mod_cast hle)⟩⟩)
    ⟨0, ne_top_of_le_ne_top hDfin.ne (measure_mono Set.sdiff_subset)⟩
  rw [show (⋂ R : ℕ, D \ B R) = ∅ by rw [← Set.sdiff_iUnion, hUnion, Set.sdiff_self],
    measure_empty] at htend
  obtain ⟨R, hR_lt⟩ := (htend.eventually
    (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  obtain ⟨N, hN⟩ := exists_nat_gt ((R : ℝ) / rInt)
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ by simp⟩
  let κ (P : StandardMILP m n) (j : Fin n) := ⌊finiteMinNormOptSol P j / rInt⌋
  have hκ_mem : ∀ P ∈ B R, κ P ∈ S := fun P hP ↦ Fintype.mem_piFinset.mpr fun j ↦ by
    obtain ⟨hL, hU⟩ := abs_le.mp (hP.2 j)
    refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, (Int.floor_lt.mpr ?_).le⟩
    · rw [Int.cast_neg, Int.cast_natCast, neg_le, ← neg_div]
      exact (div_le_div_of_nonneg_right (by linarith) hrInt.le).trans hN.le
    · rw [Int.cast_natCast]; exact (div_le_div_of_nonneg_right hU hrInt.le).trans_lt hN
  let A (τ : Fin n → ℤ) := B R ∩ {P | ∀ j, κ P j = τ j}
  let ηCell := ENNReal.ofReal (η / 2) / (S.card : ℝ≥0∞)
  have hK_each (τ : Fin n → ℤ) : ∃ Kτ ⊆ A τ, IsCompact Kτ ∧ μ (A τ \ Kτ) < ηCell :=
    ((hBm R).inter (by
      rw [show {P | ∀ j, κ P j = τ j} = ⋂ j, (fun P ↦ finiteMinNormOptSol P j / rInt) ⁻¹'
        Set.Ico (τ j : ℝ) (τ j + 1) from by ext P; simp [κ, Int.floor_eq_iff]]
      exact MeasurableSet.iInter fun j ↦ ((measurable_finiteMinNormOptSol j).div_const rInt)
        measurableSet_Ico)).exists_isCompact_sdiff_lt (ne_top_of_le_ne_top hDfin.ne
      (measure_mono (Set.inter_subset_left.trans Set.inter_subset_left)))
      (ne_of_gt (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (half_pos hη)).ne'
        (ENNReal.natCast_ne_top _)))
  choose Ksub hKsub_A hKsub_comp hKsub_lt using hK_each
  let K := ⋃ τ : S, Ksub τ.1
  have hK_comp : IsCompact K := isCompact_iUnion fun τ ↦ hKsub_comp τ.1
  have hK_sub_D : K ⊆ D := Set.iUnion_subset fun τ ↦
    (hKsub_A τ.1).trans (Set.inter_subset_left.trans Set.inter_subset_left)
  have hDK_meas : μ (D \ K) < ENNReal.ofReal η := by
    have hDK_sub : D \ K ⊆ (D \ B R) ∪ ⋃ τ : S, (A τ.1 \ Ksub τ.1) := fun P ⟨hPD, hPK⟩ ↦ by
      by_cases hPB : P ∈ B R
      · exact Or.inr (mem_iUnion.mpr ⟨⟨κ P, hκ_mem P hPB⟩, ⟨hPB, fun _ ↦ rfl⟩,
          fun hKτ ↦ hPK (mem_iUnion.mpr ⟨⟨κ P, _⟩, hKτ⟩)⟩)
      · exact Or.inl ⟨hPD, hPB⟩
    have h2 := (measure_iUnion_fintype_le (μ := μ) fun τ : S ↦ A τ.1 \ Ksub τ.1).trans
      ((sum_le_card_nsmul Finset.univ _ ηCell fun τ _ ↦ (hKsub_lt τ.1).le).trans_eq (by
        simp only [card_univ, Fintype.card_coe, nsmul_eq_mul, ηCell]
        exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hS_pos.ne')
          (ENNReal.natCast_ne_top _)))
    simpa [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves] using
      ((measure_mono hDK_sub).trans (measure_union_le _ _)).trans_lt
        (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2) hR_lt h2)
  refine ⟨K, hK_sub_D, hK_comp, hDK_meas, continuous_iff_isClosed.mpr fun F hF ↦ ?_⟩
  rw [show (fun x : K × Fin n ↦ quantPt rInt (finiteMinNormOptSol x.1.1 x.2)) ⁻¹' F =
      ⋃ p ∈ {p : S × Fin n | ((p.1.1 p.2 : ℝ) * rInt + rInt / 2) ∈ F},
        (Subtype.val ⁻¹' Ksub p.1.1) ×ˢ {p.2} from by
    ext ⟨⟨P, hPK⟩, j⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff,
      mem_ofPred_eq, exists_prop]
    exact ⟨fun hm ↦ let ⟨τ, hPτ⟩ := mem_iUnion.mp hPK
      ⟨(τ, j), by simpa [quantPt, ← (hKsub_A τ.1 hPτ).2 j] using hm, hPτ, rfl⟩,
      fun ⟨⟨τ, _⟩, hm, hPτ, rfl⟩ ↦ by
        dsimp only at hm hPτ; dsimp only [quantPt]
        have hκ : ⌊finiteMinNormOptSol P j / rInt⌋ = τ.1 j := (hKsub_A τ.1 hPτ).2 j
        rw [hκ]; exact hm⟩]
  exact (Set.toFinite _).isClosed_biUnion fun p _ ↦
    ((hKsub_comp p.1.1).isClosed.preimage continuous_subtype_val).prod isClosed_singleton

private lemma measurable_sigmaMk_of {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (i : ι) : Measurable (@Sigma.mk ι β i) :=
  Measurable.of_le_map (iInf_le _ i)

private lemma measurableSet_sigma_iff_of {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {s : Set (Sigma β)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

private lemma measurableEmbedding_sigmaMk_of {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (i : ι) : MeasurableEmbedding (@Sigma.mk ι β i) :=
  ⟨sigma_mk_injective, measurable_sigmaMk_of i, fun s hs ↦ measurableSet_sigma_iff_of.mpr fun j ↦ by
    by_cases h : j = i
    · subst h; simpa [Set.preimage_image_eq _ sigma_mk_injective] using hs
    · have hem : (@Sigma.mk ι β j) ⁻¹' ((@Sigma.mk ι β i) '' s) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, hy⟩ ↦ h (congrArg Sigma.fst hy).symm
      rw [hem]; exact MeasurableSet.empty⟩

/-- Generalized heterogeneous-dimension measurable-dataset `minNormOptSol` approximation by ReLU
bipartite MPNNs without requiring `r = 0` (`main.tex:365-374`). -/
theorem thm_sol_measurable_general
    (μ : MeasureTheory.Measure (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (D : Set (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (hDm : MeasurableSet D) (hDfin : μ D < ⊤)
    (hDlp : ∀ x ∈ D, x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (L : ℕ) (dV dW mV mW : ℕ → ℕ) (net : BipartiteMPNN L dV dW mV mW 1),
      net.IsMLP ∧
        μ {x ∈ D | δ < Real.sqrt (∑ j : Fin x.1.2, (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2)} <
          ENNReal.ofReal ε := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ)
  let D_up (k : ℕ) : Set (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) :=
    D ∩ ⋃ i ∈ Finset.range k, {x | x.1 = e i}
  have hD_up_m (k : ℕ) : MeasurableSet (D_up k) :=
    hDm.inter (Finset.measurableSet_biUnion _ fun i _ ↦ measurableSet_sigma_iff_of.mpr fun mn ↦ by
      by_cases h : mn = e i <;> simp [Set.preimage, h])
  have hUnion : (⋃ k : ℕ, D_up k) = D := Set.Subset.antisymm
    (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) fun x hx ↦
    let ⟨i, hi⟩ := he x.1
    mem_iUnion.mpr
      ⟨i + 1, hx, Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hi.symm⟩⟩
  have htend := tendsto_measure_iInter_atTop (μ := μ)
    (fun k ↦ (hDm.diff (hD_up_m k)).nullMeasurableSet)
    (fun k₁ k₂ hle x ⟨h1, h2⟩ ↦ ⟨h1, fun hx ↦ h2 ⟨hx.1, by
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx.2
      exact Set.mem_iUnion₂.mpr
        ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hle), hxi⟩⟩⟩)
    ⟨0, ne_top_of_le_ne_top hDfin.ne (measure_mono Set.sdiff_subset)⟩
  rw [show (⋂ k : ℕ, D \ D_up k) = ∅ by rw [← Set.sdiff_iUnion, hUnion, Set.sdiff_self],
    measure_empty] at htend
  obtain ⟨K₀, hK₀_lt⟩ := (htend.eventually
    (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
  let S₀ : Finset (ℕ × ℕ) := (Finset.range K₀).image e
  let S : Finset (ℕ × ℕ) := S₀.filter (fun mn ↦ 0 < mn.2)
  by_cases hS_empty : S = ∅
  · obtain ⟨L, net, hmlp, _⟩ := thm_sol_finite ∅ (by simp) hδ
    refine ⟨L, _, _, _, _, net, hmlp, (measure_mono ?_).trans_lt
      (hK₀_lt.trans (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε)))⟩
    intro x ⟨hxD, hxgt⟩
    refine ⟨hxD, fun hx_up ↦ ?_⟩
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx_up.2
    rcases Nat.eq_zero_or_pos x.1.2 with hn0 | hn_pos
    · rcases x with ⟨⟨m, n⟩, P⟩; dsimp only at hn0; subst hn0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero] at hxgt
      linarith
    · have hxS : x.1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, hi, hxi.symm⟩, hn_pos⟩
      rw [hS_empty] at hxS; simp at hxS
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    let M : ℕ := S.sup Prod.fst
    let N : ℕ := S.sup Prod.snd
    have hm_le : ∀ mn ∈ S, mn.1 ≤ M := fun mn hmn ↦ Finset.le_sup (f := Prod.fst) hmn
    have hn_le : ∀ mn ∈ S, mn.2 ≤ N := fun mn hmn ↦ Finset.le_sup (f := Prod.snd) hmn
    have hN_pos : 0 < N := let ⟨mn, hmn⟩ := hS_ne
      lt_of_lt_of_le (Finset.mem_filter.mp hmn).2 (hn_le mn hmn)
    have hRN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
    let rInt := δ / (4 * Real.sqrt (N : ℝ))
    have hrInt : 0 < rInt := by positivity
    let η_fib := (ε / 2) / (S.card : ℝ)
    have hη_fib : 0 < η_fib := div_pos (half_pos hε) (Nat.cast_pos.mpr hS_ne.card_pos)
    let embFn (mn : ℕ × ℕ) : StandardMILP mn.1 mn.2 → Σ p : ℕ × ℕ, StandardMILP p.1 p.2 :=
      Sigma.mk (β := fun p : ℕ × ℕ ↦ StandardMILP p.1 p.2) mn
    have h_fib : ∀ mn : ℕ × ℕ, ∃ K : Set (StandardMILP mn.1 mn.2),
        (mn ∈ S → K ⊆ embFn mn ⁻¹' D ∧ IsCompact K ∧
          μ.comap (embFn mn) ((embFn mn ⁻¹' D) \ K) < ENNReal.ofReal η_fib ∧
          Continuous (fun x : K × Fin mn.2 ↦ quantPt rInt (finiteMinNormOptSol x.1.1 x.2))) := by
      intro mn
      by_cases hmn : mn ∈ S
      · let Dmn : Set (StandardMILP mn.1 mn.2) := embFn mn ⁻¹' D
        let μmn := μ.comap (embFn mn)
        have hDmn_m : MeasurableSet Dmn := measurable_sigmaMk_of mn hDm
        have hDmn_fin : μmn Dmn < ⊤ := by
          rw [Measure.comap_apply _ sigma_mk_injective
            (fun _ hs ↦ (measurableEmbedding_sigmaMk_of mn).measurableSet_image.mpr hs) _ hDmn_m]
          exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _)) hDfin
        obtain ⟨Kmn, hKsub, hKcomp, hKlt, hKcont⟩ :=
          exists_compact_step_approx_fiber μmn Dmn hDmn_m hDmn_fin hrInt hη_fib
        exact ⟨Kmn, fun _ ↦ ⟨hKsub, hKcomp, hKlt, hKcont⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hmn⟩
    choose K hK_spec using h_fib
    have hK_comp : ∀ mn ∈ S, IsCompact (K mn) := fun mn hmn ↦ (hK_spec mn hmn).2.1
    have hK_sub : ∀ mn ∈ S, K mn ⊆ embFn mn ⁻¹' D := fun mn hmn ↦ (hK_spec mn hmn).1
    let L₀ := 2 * (M + N); let net₀ := polyBipartiteMPNN M N L₀
    let readVec {m n : ℕ} (P : StandardMILP m n) (j : Fin n) := toLp 2
      (Fin.append (∑ i : Fin m, (net₀.layerStates P (L₀ + 1)).1 i) (Fin.append
        (∑ j' : Fin n, (net₀.layerStates P (L₀ + 1)).2 j') ((net₀.layerStates P (L₀ + 1)).2 j)))
    have hcont_L (mn : ℕ × ℕ) :=
      continuous_polyBipartiteMPNN_layerStates_of_dim M N mn.1 mn.2 L₀ (L₀ + 1)
    let T := Σ (mn : S), K mn.1 × Fin mn.1.2
    have hT_comp : ∀ mn : S, CompactSpace (K mn.1 × Fin mn.1.2) := fun mn ↦ by
      have : CompactSpace (K mn.1) := isCompact_iff_compactSpace.mp (hK_comp mn.1 mn.2)
      infer_instance
    have : CompactSpace T := by
      rw [← isCompact_univ_iff]
      have hu : (Set.univ : Set T) = ⋃ mn : S, Sigma.mk mn '' Set.univ := by ext ⟨i, x⟩; simp
      rw [hu]
      exact isCompact_iUnion fun mn ↦ isCompact_univ.image (continuous_sigmaMk (i := mn))
    let qMap : T → EuclideanSpace ℝ (Fin (polyDV M N L₀ (L₀ + 1) +
        (polyDW M N L₀ (L₀ + 1) + polyDW M N L₀ (L₀ + 1)))) :=
      fun x ↦ readVec x.2.1.1 x.2.2
    have hqMap_cont : Continuous qMap := continuous_sigma_iff.mpr fun mn ↦ by
      have hst : Continuous fun p : K mn.1 ↦ net₀.layerStates p.1 (L₀ + 1) :=
        (hcont_L mn.1).comp continuous_subtype_val
      exact continuous_prod_of_discrete_right.mpr fun j ↦ (continuous_toLp 2 _).comp
        (continuous_fin_append.comp ((continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).comp (continuous_fst.comp hst)).prodMk (continuous_fin_append.comp
          ((continuous_finsetSum Finset.univ fun j' _ ↦ (continuous_apply j').comp
            (continuous_snd.comp hst)).prodMk ((continuous_apply j).comp
              (continuous_snd.comp hst))))))
    let sT : T → ℝ := fun x ↦ quantPt rInt (finiteMinNormOptSol x.2.1.1 x.2.2)
    have hsT_cont : Continuous sT := continuous_sigma_iff.mpr fun mn ↦ (hK_spec mn.1 mn.2).2.2.2
    let Z := Set.range qMap
    let q : T → Z := fun x ↦ ⟨qMap x, x, rfl⟩
    let r₀ : Z → ℝ := fun z ↦ sT (Classical.choose z.2)
    have hr₀_eq (x : T) : r₀ (q x) = sT x := by
      let x₂ := Classical.choose (q x).2
      have hof := congrArg WithLp.ofLp (Classical.choose_spec (q x).2)
      have h23 := congrArg finRight hof
      simp only [qMap, readVec, q, finRight_append] at h23
      obtain ⟨hc, hv, hcol⟩ := polyBipartiteMPNN_injective_of_le
        (hm_le x₂.1.1 x₂.1.2) (hn_le x₂.1.1 x₂.1.2) (hm_le x.1.1 x.1.2) (hn_le x.1.1 x.1.2)
        (by simpa only [qMap, readVec, q, ofLp_toLp, finLeft_append] using congrArg finLeft hof)
        (by simpa only [finLeft_append] using congrArg finLeft h23)
        (by simpa only [finRight_append] using congrArg finRight h23)
      have hL_le : x₂.1.1.1 + x₂.1.1.2 + x.1.1.1 + x.1.1.2 ≤ L₀ := by
        have h1 := hm_le x₂.1.1 x₂.1.2; have h2 := hn_le x₂.1.1 x₂.1.2
        have h3 := hm_le x.1.1 x.1.2; have h4 := hn_le x.1.1 x.1.2; omega
      have hx2_fin : x₂.2.1.1.lpOptVal ≠ ⊤ ∧ x₂.2.1.1.lpOptVal ≠ ⊥ :=
        hDlp ⟨x₂.1.1, x₂.2.1.1⟩ (hK_sub x₂.1.1 x₂.1.2 x₂.2.1.2)
      have hx1_fin : x.2.1.1.lpOptVal ≠ ⊤ ∧ x.2.1.1.lpOptVal ≠ ⊥ :=
        hDlp ⟨x.1.1, x.2.1.1⟩ (hK_sub x.1.1 x.1.2 x.2.1.2)
      have hsol := minNormOptSol_eq_of_bipartiteWL_eq hL_le hc hv hx2_fin hcol
      change quantPt rInt (finiteMinNormOptSol x₂.2.1.1 x₂.2.2) =
        quantPt rInt (finiteMinNormOptSol x.2.1.1 x.2.2)
      rw [finiteMinNormOptSol_of_finite hx2_fin, finiteMinNormOptSol_of_finite hx1_fin, hsol]
    have hr₀_cont : Continuous r₀ := continuous_iff_isClosed.mpr fun F hF ↦ by
      rw [show r₀ ⁻¹' F = q '' (sT ⁻¹' F) from by
        ext ⟨_, x, rfl⟩; simp only [mem_preimage, mem_image]
        exact ⟨fun h ↦ ⟨x, by rwa [← hr₀_eq x], rfl⟩, fun ⟨x', hx', hqx⟩ ↦ by
          rwa [show r₀ (q x) = r₀ (q x') from congrArg r₀ hqx.symm, hr₀_eq x']⟩]
      exact ((hF.preimage hsT_cont).isCompact.image (hqMap_cont.subtype_mk _)).isClosed
    obtain ⟨rExt, hrExt⟩ := ContinuousMap.exists_restrict_eq (isCompact_range hqMap_cont).isClosed
      ⟨r₀, hr₀_cont⟩
    obtain ⟨RV, _, hRV⟩ := exists_sum_norm_bound_finset S hK_comp
      (fun mn P i ↦ (net₀.layerStates P (L₀ + 1)).1 i) fun mn _ i ↦
        (continuous_apply i).comp (continuous_fst.comp (hcont_L mn))
    obtain ⟨RW, _, hRW⟩ := exists_sum_norm_bound_finset S hK_comp
      (fun mn P j ↦ (net₀.layerStates P (L₀ + 1)).2 j) fun mn _ j ↦
        (continuous_apply j).comp (continuous_snd.comp (hcont_L mn))
    let rFlat (z : Fin (polyDV M N L₀ (L₀ + 1) + (polyDW M N L₀ (L₀ + 1) +
        polyDW M N L₀ (L₀ + 1))) → ℝ) (_ : Fin 1) := rExt (toLp 2 z)
    obtain ⟨δr, Φr, hinr, houtr, hδr, _, hr_ap⟩ := exists_relu_mlp_approx_near_closedBall rFlat
      (continuous_pi fun _ ↦ rExt.continuous.comp (continuous_toLp 2 _)) (RV + RW + RW) hrInt
    let η := δr / ((M : ℝ) + 2 * (N : ℝ) + 2)
    obtain ⟨netP, ⟨hp0P, hq0P, hprevMLP⟩, hprevErr⟩ :=
      exists_relu_mpnn_prefix_approx_finset S M N L₀ hK_comp hm_le hn_le (L₀ + 1) (η := η)
        (by positivity)
    let net : BipartiteMPNN (L₀ + 1) (polyDV M N L₀) (polyDW M N L₀)
        (polyMV M N L₀) (polyMW M N L₀) 1 := ⟨netP.p0, netP.q0, netP.p, netP.q, netP.f, netP.g,
      fun a b c ↦ Φr.realizeAt relu hinr houtr (Fin.append a (Fin.append b c))⟩
    have hmlp : net.IsMLP := (isMLP_def net).mpr ⟨hp0P, hq0P, fun l hl ↦ (hprevMLP l hl).1,
      fun l hl ↦ (hprevMLP l hl).2.1, fun l hl ↦ (hprevMLP l hl).2.2.1,
      fun l hl ↦ (hprevMLP l hl).2.2.2,
      (isReluMLPThree_iff _).mpr ⟨Φr, hinr, houtr, fun _ _ _ ↦ rfl⟩⟩
    have happrox : ∀ mn ∈ S, ∀ P ∈ K mn, ∀ j : Fin mn.2,
        |net.eval P j 0 - rExt (readVec P j)| < rInt := fun mn hmn P hP j ↦ by
      obtain ⟨hV_err, hW_err⟩ := hprevErr mn hmn P hP
      let sP := (netP.layerStates P (L₀ + 1)).1; let tP := (netP.layerStates P (L₀ + 1)).2
      let s₀ := (net₀.layerStates P (L₀ + 1)).1; let t₀ := (net₀.layerStates P (L₀ + 1)).2
      have hsum_err {ι d : ℕ} {a b : Fin ι → Fin d → ℝ} (h : ∀ i, ‖toLp 2 (a i - b i)‖ < η) :
          ‖toLp 2 ((∑ i, a i) - ∑ i, b i)‖ ≤ (ι : ℝ) * η := by
        rw [← sum_sub_distrib]
        exact norm_sum_toLp_le Finset.univ ((sum_le_sum fun i _ ↦ (h i).le).trans_eq (by simp))
      have hVs := hsum_err hV_err; have hWs := hsum_err hW_err
      have hm_r : (mn.1 : ℝ) ≤ M := Nat.cast_le.mpr (hm_le mn hmn)
      have hn_r : (mn.2 : ℝ) ≤ N := Nat.cast_le.mpr (hn_le mn hmn)
      have hlt_sum : (mn.1 : ℝ) * η + (mn.2 : ℝ) * η + η < δr := by
        have h1 : (mn.1 : ℝ) * η + (mn.2 : ℝ) * η + η ≤ ((M : ℝ) + N + 1) * η := by
          nlinarith [show (0 : ℝ) < η by positivity]
        have h2 : ((M : ℝ) + N + 1) * η < δr := by
          rw [show ((M : ℝ) + N + 1) * η = ((M : ℝ) + N + 1) * (δr / (M + 2 * N + 2)) from rfl,
            mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
        exact h1.trans_lt h2
      let vP := Fin.append (∑ i, sP i) (Fin.append (∑ j', tP j') (tP j))
      let v₀ := Fin.append (∑ i, s₀ i) (Fin.append (∑ j', t₀ j') (t₀ j))
      have hR : ‖toLp 2 v₀‖ ≤ RV + RW + RW := by
        linarith [norm_toLp_append_le (∑ i, s₀ i) (Fin.append (∑ j', t₀ j') (t₀ j)),
          norm_toLp_append_le (∑ j', t₀ j') (t₀ j),
          norm_sum_toLp_le Finset.univ (hRV mn hmn P hP),
          norm_sum_toLp_le Finset.univ (hRW mn hmn P hP),
          norm_toLp_le_sum (hRW mn hmn P hP) j]
      have hD : ‖toLp 2 (vP - v₀)‖ < δr := by
        dsimp only [vP, v₀]; rw [fin_append_sub, fin_append_sub]
        linarith [norm_toLp_append_le ((∑ i, sP i) - ∑ i, s₀ i)
            (Fin.append ((∑ j', tP j') - ∑ j', t₀ j') (tP j - t₀ j)),
          norm_toLp_append_le ((∑ j', tP j') - ∑ j', t₀ j') (tP j - t₀ j), hW_err j]
      have hdiff := hr_ap vP v₀ hR hD; rw [norm_toLp_finOne] at hdiff
      simpa only [eval_def, layerStates_congr_lt net netP P (L₀ + 1) rfl rfl
        fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, net, rFlat, readVec, vP, v₀, Pi.sub_apply] using hdiff
    have hBad_meas : μ ((D \ D_up K₀) ∪ ⋃ mn ∈ S, embFn mn '' ((embFn mn ⁻¹' D) \ K mn)) <
        ENNReal.ofReal ε := by
      have h_each : ∀ mn ∈ S, μ (embFn mn '' ((embFn mn ⁻¹' D) \ K mn)) <
          ENNReal.ofReal η_fib := fun mn hmn ↦ by
        have hdiff_m : MeasurableSet ((embFn mn ⁻¹' D) \ K mn) :=
          (measurable_sigmaMk_of mn hDm).diff (hK_comp mn hmn).measurableSet
        rw [← Measure.comap_apply _ sigma_mk_injective
          (fun _ hs ↦ (measurableEmbedding_sigmaMk_of mn).measurableSet_image.mpr hs) _ hdiff_m]
        exact (hK_spec mn hmn).2.2.1
      have hsum_fib : μ (⋃ mn ∈ S, embFn mn '' ((embFn mn ⁻¹' D) \ K mn)) ≤
          ENNReal.ofReal (ε / 2) := by
        have h_le := measure_biUnion_finset_le (μ := μ) S
          (fun mn ↦ embFn mn '' ((embFn mn ⁻¹' D) \ K mn))
        have h_sum := Finset.sum_le_sum fun mn hmn ↦ (h_each mn hmn).le
        refine (h_le.trans h_sum).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hS_ne.card_pos.ne')]
      simpa [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves] using
        (measure_union_le _ _).trans_lt
          (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_fib)
            hK₀_lt hsum_fib)
    refine ⟨L₀ + 1, _, _, _, _, net, hmlp, (measure_mono ?_).trans_lt hBad_meas⟩
    intro x ⟨hxD, hxgt⟩
    by_cases hx_up : x ∈ D_up K₀
    · rcases Nat.eq_zero_or_pos x.1.2 with hn0 | hn_pos
      · rcases x with ⟨⟨m, n⟩, P⟩; dsimp only at hn0; subst hn0
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero] at hxgt
        linarith
      · refine Or.inr ?_
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx_up.2
        have hxS : x.1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨i, hi, hxi.symm⟩, hn_pos⟩
        refine Set.mem_iUnion₂.mpr ⟨x.1, hxS, x.2, ⟨hxD, fun hxK ↦ ?_⟩, rfl⟩
        have hx_fin := hDlp x hxD
        have hcoord (j : Fin x.1.2) : |net.eval x.2 j 0 - minNormOptSol x.2 j| < 2 * rInt := by
          have h1 := happrox x.1 hxS x.2 hxK j
          have hr_eq : rExt (readVec x.2 j) = quantPt rInt (minNormOptSol x.2 j) := by
            have := (congrArg (fun f : C(Z, ℝ) ↦ f (q ⟨⟨x.1, hxS⟩, ⟨x.2, hxK⟩, j⟩)) hrExt).trans
              (hr₀_eq ⟨⟨x.1, hxS⟩, ⟨x.2, hxK⟩, j⟩)
            simpa [q, qMap, sT, finiteMinNormOptSol_of_finite hx_fin] using this
          rw [hr_eq] at h1
          have h2 : |quantPt rInt (minNormOptSol x.2 j) - minNormOptSol x.2 j| ≤ rInt / 2 := by
            rw [abs_sub_comm]; exact abs_sub_quantPt_le hrInt _
          linarith [abs_sub_le (net.eval x.2 j 0) (quantPt rInt (minNormOptSol x.2 j))
            (minNormOptSol x.2 j)]
        have hsq (j : Fin x.1.2) : (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2 < (2 * rInt) ^ 2 :=
          sq_lt_sq' (by linarith [abs_lt.mp (hcoord j)]) (abs_lt.mp (hcoord j)).2
        have hn_le' : (x.1.2 : ℝ) ≤ N := Nat.cast_le.mpr (hn_le x.1 hxS)
        refine lt_asymm hxgt ((Real.sqrt_lt' hδ).mpr (lt_trans (sum_lt_sum (fun j _ ↦ (hsq j).le)
          ⟨⟨0, hn_pos⟩, mem_univ _, hsq ⟨0, hn_pos⟩⟩) ?_))
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hN_eq : (N : ℝ) * (2 * rInt) ^ 2 = δ ^ 2 / 4 := by
          dsimp [rInt]; field_simp [hRN.ne', Nat.cast_ne_zero.mpr hN_pos.ne']
          rw [Real.sq_sqrt (Nat.cast_nonneg N)]; ring
        nlinarith [mul_le_mul_of_nonneg_right hn_le' (sq_nonneg (2 * rInt)), sq_pos_of_pos hδ]
    · exact Or.inl ⟨hxD, hx_up⟩

/-- **Theorem 3** (measurable-dataset part, `main.tex:365-374`): heterogeneous-dimension finite
Borel measure approximation of `minNormOptSol` by ReLU bipartite MPNNs. -/
theorem thm_sol_measurable
    (μ : MeasureTheory.Measure (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (D : Set (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (hDm : MeasurableSet D) (hDfin : μ D < ⊤)
    (hDlp : ∀ x ∈ D, x.2.r = 0 ∧ x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (L : ℕ) (dV dW mV mW : ℕ → ℕ) (net : BipartiteMPNN L dV dW mV mW 1),
      net.IsMLP ∧
        μ {x ∈ D | δ < Real.sqrt (∑ j : Fin x.1.2, (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2)} <
          ENNReal.ofReal ε :=
  thm_sol_measurable_general μ D hDm hDfin (fun x hx ↦ (hDlp x hx).2) hε hδ

private lemma continuous_affineLayer_eval {dIn dOut : ℕ} (L : AffineLayer dIn dOut) :
    Continuous L.eval := by
  have heq : L.eval = fun x i ↦ (∑ j : Fin dIn, L.weight i j * x j) + L.bias i :=
    funext fun x ↦ funext fun i ↦ by rw [AffineLayer.eval_def]; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact continuous_pi fun i ↦ (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).add continuous_const

private lemma continuous_annChain_realize :
    ∀ {dIn dOut : ℕ} (c : ANNChain dIn dOut), Continuous (c.realize relu)
  | _, _, ANNChain.single L => by
    have heq : (ANNChain.single L).realize relu = L.eval := funext (ANNChain.realize_single L relu)
    rw [heq]
    exact continuous_affineLayer_eval L
  | _, _, ANNChain.cons head tail => by
    have heq : (ANNChain.cons head tail).realize relu =
        fun x ↦ tail.realize relu (fun i ↦ relu (head.eval x i)) :=
      funext fun x ↦ by rw [ANNChain.realize_cons]; rfl
    rw [heq]
    exact (continuous_annChain_realize tail).comp (continuous_pi fun i ↦
      continuous_relu.comp ((continuous_apply i).comp (continuous_affineLayer_eval head)))

private lemma continuous_of_isReluMLP {dIn dOut : ℕ}
    {fn : (Fin dIn → ℝ) → (Fin dOut → ℝ)} (hfn : IsReluMLP fn) : Continuous fn := by
  obtain ⟨⟨m, n, c⟩, hin, hout, hΦ⟩ := (isReluMLP_def _).mp hfn
  dsimp only at hin hout; subst hin; subst hout
  have heq : fn = c.realize relu := funext fun x ↦ by
    rw [hΦ x, ANN.realizeAt_def, ANN.realize_mk]; rfl
  rw [heq]
  exact continuous_annChain_realize c

private lemma continuous_of_isReluMLPTwo {d₁ d₂ dOut : ℕ}
    {fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ)} (hfn : IsReluMLPTwo fn) :
    Continuous (fun q : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ fn q.1 q.2) := by
  obtain ⟨⟨m, n, c⟩, hin, hout, hΦ⟩ := (isReluMLPTwo_iff _).mp hfn
  dsimp only at hin hout; subst hin; subst hout
  have heq : (fun q : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ fn q.1 q.2) =
      fun q ↦ c.realize relu (Fin.append q.1 q.2) := funext fun q ↦ by
    rw [hΦ q.1 q.2, ANN.realizeAt_def, ANN.realize_mk]; rfl
  rw [heq]
  exact (continuous_annChain_realize c).comp continuous_fin_append

private lemma continuous_of_isReluMLPThree {d₁ d₂ d₃ dOut : ℕ}
    {fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin d₃ → ℝ) → (Fin dOut → ℝ)}
    (hfn : IsReluMLPThree fn) :
    Continuous (fun q : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) × (Fin d₃ → ℝ) ↦ fn q.1 q.2.1 q.2.2) := by
  obtain ⟨⟨m, n, c⟩, hin, hout, hΦ⟩ := (isReluMLPThree_iff _).mp hfn
  dsimp only at hin hout; subst hin; subst hout
  have heq : (fun q : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) × (Fin d₃ → ℝ) ↦ fn q.1 q.2.1 q.2.2) =
      fun q ↦ c.realize relu (Fin.append q.1 (Fin.append q.2.1 q.2.2)) := funext fun q ↦ by
    rw [hΦ q.1 q.2.1 q.2.2, ANN.realizeAt_def, ANN.realize_mk]; rfl
  rw [heq]
  exact (continuous_annChain_realize c).comp
    (continuous_fin_append.comp (continuous_fst.prodMk (continuous_fin_append.comp continuous_snd)))

private lemma measurable_bipartiteMPNN_eval_of_isMLP {m n L : ℕ} {dV dW mV mW : ℕ → ℕ}
    {dOut : ℕ} (net : BipartiteMPNN L dV dW mV mW dOut) (hmlp : net.IsMLP) (j : Fin n) :
    Measurable (fun P : StandardMILP m n ↦ net.eval P j) := by
  rw [isMLP_def] at hmlp
  obtain ⟨hp0, hq0, hp, hq, hf, hg, hr⟩ := hmlp
  have hstates : ∀ l ≤ L,
      Measurable (fun P : StandardMILP m n ↦ (net.layerStates P l).1) ∧
      Measurable (fun P : StandardMILP m n ↦ (net.layerStates P l).2) := by
    intro l
    induction l with
    | zero =>
      intro _
      simp_rw [layerStates_zero]
      exact ⟨(continuous_pi fun i ↦ (continuous_of_isReluMLP hp0).comp
          (continuous_consFeatureVec i)).measurable,
        (continuous_pi fun j' ↦ (continuous_of_isReluMLP hq0).comp
          (continuous_varFeatureVec j')).measurable⟩
    | succ l ih =>
      intro hl
      have hlt : l < L := hl
      obtain ⟨ihV, ihW⟩ := ih hlt.le
      have hp_m := (continuous_of_isReluMLPTwo (hp l hlt)).measurable
      have hq_m := (continuous_of_isReluMLPTwo (hq l hlt)).measurable
      have hf_m := (continuous_of_isReluMLPTwo (hf l hlt)).measurable
      have hg_m := (continuous_of_isReluMLPTwo (hg l hlt)).measurable
      have hA_m (i : Fin m) (j' : Fin n) : Measurable (fun P : StandardMILP m n ↦ P.A i j') :=
        ((continuous_apply j').comp ((continuous_apply i).comp continuous_A)).measurable
      simp_rw [layerStates_succ]
      constructor
      · refine Measurable.of_eval fun i ↦ ?_
        have hmsg : Measurable (fun P : StandardMILP m n ↦
            ∑ j' ∈ P.varNeighbors i, net.f l ((net.layerStates P l).2 j') (P.A i j')) := by
          have heq : (fun P : StandardMILP m n ↦
              ∑ j' ∈ P.varNeighbors i, net.f l ((net.layerStates P l).2 j') (P.A i j')) =
              fun P ↦ ∑ j' : Fin n, if P.A i j' ≠ 0 then
                net.f l ((net.layerStates P l).2 j') (P.A i j') else 0 := by
            ext P k
            simp only [Finset.sum_apply, apply_ite (fun v : Fin (mV l) → ℝ ↦ v k), Pi.zero_apply]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j'; simp [mem_varNeighbors_iff]
          rw [heq]
          refine Finset.measurable_sum Finset.univ fun j' _ ↦ Measurable.ite ?_ ?_ measurable_const
          · exact (hA_m i j') (measurableSet_singleton 0).compl
          · exact hf_m.comp (((measurable_pi_apply j').comp ihW).prodMk
              (Measurable.of_eval fun _ ↦ hA_m i j'))
        exact hp_m.comp (((measurable_pi_apply i).comp ihV).prodMk hmsg)
      · refine Measurable.of_eval fun j' ↦ ?_
        have hmsg : Measurable (fun P : StandardMILP m n ↦
            ∑ i ∈ P.consNeighbors j', net.g l ((net.layerStates P l).1 i) (P.A i j')) := by
          have heq : (fun P : StandardMILP m n ↦
              ∑ i ∈ P.consNeighbors j', net.g l ((net.layerStates P l).1 i) (P.A i j')) =
              fun P ↦ ∑ i : Fin m, if P.A i j' ≠ 0 then
                net.g l ((net.layerStates P l).1 i) (P.A i j') else 0 := by
            ext P k
            simp only [Finset.sum_apply, apply_ite (fun v : Fin (mW l) → ℝ ↦ v k), Pi.zero_apply]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext i; simp [mem_consNeighbors_iff]
          rw [heq]
          refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_ ?_ measurable_const
          · exact (hA_m i j') (measurableSet_singleton 0).compl
          · exact hg_m.comp (((measurable_pi_apply i).comp ihV).prodMk
              (Measurable.of_eval fun _ ↦ hA_m i j'))
        exact hq_m.comp (((measurable_pi_apply j').comp ihW).prodMk hmsg)
  obtain ⟨hVL, hWL⟩ := hstates L le_rfl
  simp_rw [eval_def]
  exact (continuous_of_isReluMLPThree hr).measurable.comp
    ((Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp hVL).prodMk
      ((Finset.measurable_sum Finset.univ fun j' _ ↦
        (measurable_pi_apply j').comp hWL).prodMk ((measurable_pi_apply j).comp hWL)))

/-- Fixed-dimension corollary of `thm_sol_measurable` on `StandardMILP m n`. -/
theorem thm_sol_measurable_fixed {m n : ℕ} (μ : MeasureTheory.Measure (StandardMILP m n))
    (D : Set (StandardMILP m n)) (hDm : MeasurableSet D) (hDfin : μ D < ⊤)
    (hDlp : ∀ P ∈ D, P.r = 0 ∧ P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (L : ℕ) (dV dW mV mW : ℕ → ℕ) (net : BipartiteMPNN L dV dW mV mW 1),
      net.IsMLP ∧
        μ {P ∈ D | δ < Real.sqrt (∑ j : Fin n, (net.eval P j 0 - minNormOptSol P j) ^ 2)} <
          ENNReal.ofReal ε := by
  let emb : StandardMILP m n → Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 :=
    Sigma.mk (β := fun mn : ℕ × ℕ ↦ StandardMILP mn.1 mn.2) (m, n)
  let μ' := Measure.map emb μ
  let D' : Set (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) := emb '' D
  have hDm' : MeasurableSet D' :=
    (measurableEmbedding_sigmaMk_of (m, n)).measurableSet_image.mpr hDm
  have hDfin' : μ' D' < ⊤ := by
    rw [Measure.map_apply (measurable_sigmaMk_of (m, n)) hDm']
    simpa [D', emb, Set.preimage_image_eq _ sigma_mk_injective] using hDfin
  have hDlp' : ∀ x ∈ D', x.2.r = 0 ∧ x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥ := by
    rintro _ ⟨P, hP, rfl⟩; exact hDlp P hP
  obtain ⟨L, dV, dW, mV, mW, net, hmlp, hmeas⟩ :=
    thm_sol_measurable μ' D' hDm' hDfin' hDlp' hε hδ
  refine ⟨L, dV, dW, mV, mW, net, hmlp, ?_⟩
  let B : Set (StandardMILP m n) :=
    {P ∈ D | δ < Real.sqrt (∑ j : Fin n, (net.eval P j 0 - minNormOptSol P j) ^ 2)}
  let B' : Set (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) :=
    {x ∈ D' | δ < Real.sqrt (∑ j : Fin x.1.2, (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2)}
  have hBsub : B ⊆ emb ⁻¹' B' := fun P ⟨hPD, hPgt⟩ ↦ ⟨⟨P, hPD, rfl⟩, hPgt⟩
  have hB_eq : B = D ∩ {P : StandardMILP m n |
      δ < Real.sqrt (∑ j : Fin n, (net.eval P j 0 - finiteMinNormOptSol P j) ^ 2)} := by
    ext P
    refine ⟨fun ⟨hPD, hgt⟩ ↦ ⟨hPD, ?_⟩, fun ⟨hPD, hgt⟩ ↦ ⟨hPD, ?_⟩⟩
    · simpa [finiteMinNormOptSol_of_finite (hDlp P hPD).2] using hgt
    · simpa [finiteMinNormOptSol_of_finite (hDlp P hPD).2] using hgt
  have hBm : MeasurableSet B := by
    rw [hB_eq]
    refine hDm.inter (measurableSet_lt measurable_const (Measurable.sqrt
      (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)))
    exact (((measurable_pi_apply 0).comp (measurable_bipartiteMPNN_eval_of_isMLP net hmlp j)).sub
      (measurable_finiteMinNormOptSol j)).pow_const 2
  have hBm' : MeasurableSet B' := by
    have : B' = emb '' B := by
      ext x; constructor
      · rintro ⟨⟨P, hPD, rfl⟩, hgt⟩; exact ⟨P, ⟨hPD, hgt⟩, rfl⟩
      · rintro ⟨P, ⟨hPD, hgt⟩, rfl⟩; exact ⟨⟨P, hPD, rfl⟩, hgt⟩
    rw [this]
    exact (measurableEmbedding_sigmaMk_of (m, n)).measurableSet_image.mpr hBm
  exact (measure_mono hBsub).trans_lt
    (by rwa [← Measure.map_apply (measurable_sigmaMk_of (m, n)) hBm'])

end Papers.arxiv_2512_09355
