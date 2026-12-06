module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2508_05877.Defs
public import Papers.arxiv_2508_05877.ORRecourse
public import Papers.arxiv_2508_05877.DTDRecourse
public import Papers.arxiv_2508_05877.LowerBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Concrete Counterexamples, E-Cut Separation, and Non-Vacuity Witnesses

Concrete instances from Legault et al. (`arXiv:2508.05877` (v2)) plus a joint intended-domain
non-vacuity witness for the general and Poisson DP lower bounds:
1. **OR subsequence non-monotonicity** (Proposition 2):
   3-customer Poisson instance with `IsParadaMonotone` and
   $\mathcal{Q}^{\mathrm{OR}}_{(1,2,3)} < \mathcal{Q}^{\mathrm{OR}}_{(1,3)}$.
2. **DTD monotonicity vs. superadditivity**
   (Proposition 3): 8-customer $\mathrm{Bern}(0.9)$
   instance ($Q = 3$) dominating all subsequences yet violating superadditivity.
3. **Vanishing S-cuts vs. nontrivial E-cuts** (Figure 2, $n = 4, \mu = 1/2$ in
   §5.3): 4-customer $\mathrm{Bern}(0.5)$ instance ($Q = 3$) with trivial S-cuts and
   $\bar{\mathcal{L}}(E_{\mathrm{cycle}}, 1) = 1/8$.
4. **Joint witness for $\mathcal{L}^1_S$ and $\mathcal{L}^2_S$** (Proposition 5, §5.5):
3-customer Poisson instance ($b^F, b^P > 0$) with positive finite DP
   bounds.

## Main declarations

- **OR subsequence non-monotonicity (Proposition 2)**:
  `orNonMonoCost`, `orNonMonoRate`, `orNonMonoLaw`, `orNonMono_isParadaMonotone`,
  `orNonMono_isFeasiblePath`, `or_non_monotonic_subseq`, `exists_or_non_monotonic_subseq`.
- **DTD monotonicity vs. superadditivity (Proposition 3)**:
  `dtdNonSuperCost`, `dtdNonSuperLaw`, `dtd_counterex_isFeasiblePath`,
  `dtd_counterex_subseq_le`, `dtd_counterex_not_superadditive`,
  `dtd_monotonicity_subseq_not_superadditive`.
- **Section 5.3 wheel-graph E-cut separation ($n = 4, \mu = 1/2$, Figure 2)**:
  `ecutExampleCost`, `ecutExampleLaw`, `ecutExampleCycleEdges`, `ecutExample_orRecourse_cycle`,
  `ecutExample_dtdRecourse_cycle`, `ecutExample_orRecourse_diag`, `ecutExample_sCut_trivial`,
  `ecutExample_eCut_nontrivial`.
- **Joint LB1/LB2 witness (Propositions 5--6, §5.5)**: `lbWitnessCost`, `lbWitnessMuNat`,
  `lbWitnessLaw`, `lbWitness_lb1_le`, `lbWitness_lb2_le`, `lbWitness_lb2_pos`,
  `lbWitness_lb1_and_lb2`.

## Source correspondence

- `main_v2.tex`: §4.1,
  §5.3 ($n = 4, \mu = 1/2$ specialization of Figure 2), and §5.5.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat unitInterval

/-! ### Shared probability and arithmetic helpers -/

section Helpers

private lemma tsum_poissonMeasure_real_singleton (r : ℝ≥0) :
    ∑' s : ℕ, (poissonMeasure r).real {s} = 1 := by
  simpa [integral_const, probReal_univ] using
    (integral_countable (integrable_const (1 : ℝ) : Integrable _ (poissonMeasure r))).symm
private lemma summable_poissonMeasure_real_singleton (r : ℝ≥0) :
    Summable fun s : ℕ ↦ (poissonMeasure r).real {s} :=
  summable_measure_toReal (μ := poissonMeasure r) (fun s ↦ measurableSet_singleton s)
    fun _ _ h ↦ Set.disjoint_singleton.mpr h
private lemma integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun s : ℕ ↦ (s : ℝ)) (poissonMeasure r) := by
  simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1) (by norm_num)
private lemma summable_natCast_mul_poissonMeasure (r : ℝ≥0) :
    Summable fun s : ℕ ↦ (s : ℝ) * (poissonMeasure r).real {s} := by
  have hint := integrable_natCast_poissonMeasure r
  rw [← Measure.sum_smul_dirac (poissonMeasure r)] at hint
  simpa [Measure.real, mul_comm] using hint.summable_of_dirac
private lemma tsum_natCast_mul_poissonMeasure (r : ℝ≥0) :
    ∑' s : ℕ, (s : ℝ) * (poissonMeasure r).real {s} = (r : ℝ) := by
  have hcount := integral_countable (integrable_natCast_poissonMeasure r)
  simp only [smul_eq_mul] at hcount
  rw [← TauCeti.Probability.integral_natCast_poissonMeasure r, hcount]
  exact tsum_congr fun s ↦ mul_comm _ _
private lemma summable_ite_lt (f : ℕ → ℝ) (K : ℕ) :
    Summable fun s : ℕ ↦ if s < K then f s else 0 :=
  summable_of_ne_finset_zero (s := Finset.range K) fun s hs ↦ by
    simp [Finset.mem_range.not.mp hs]
private lemma summable_ite_ge {f : ℕ → ℝ} (hf : Summable f) (K : ℕ) :
    Summable fun s : ℕ ↦ if K ≤ s then f s else 0 := by
  rw [show (fun s : ℕ ↦ if K ≤ s then f s else 0) = fun s ↦ f s - (if s < K then f s else 0) by
    ext s; by_cases hs : s < K <;> simp [hs, show ¬ K ≤ s ↔ s < K from not_le]]
  exact hf.sub (summable_ite_lt f K)
private lemma tsum_ite_ge_eq_sub {f : ℕ → ℝ} (hf : Summable f) (K : ℕ) :
    (∑' s : ℕ, if K ≤ s then f s else 0) = (∑' s : ℕ, f s) - ∑ s ∈ Finset.range K, f s := by
  have hsum_lt : (∑' s : ℕ, if s < K then f s else 0) = ∑ s ∈ Finset.range K, f s :=
    (tsum_eq_sum fun s hs ↦ by simp [Finset.mem_range.not.mp hs]).trans
      (Finset.sum_congr rfl fun s hs ↦ by simp [Finset.mem_range.mp hs])
  have hadd := ((summable_ite_ge hf K).tsum_add (summable_ite_lt f K)).symm
  rw [show (fun s : ℕ ↦ (if K ≤ s then f s else 0) + (if s < K then f s else 0)) = f by
    ext s; by_cases hs : s < K <;> simp [hs, show ¬ K ≤ s ↔ s < K from not_le]] at hadd
  linarith
private lemma orCostToGo_map_equiv {ι : Type*} (e : ι ≃ ι) (c : MetricCost ι) (bF bP : ℝ)
    (Q : ℕ) (ν : ι → Measure ℕ) (hc : ∀ u v : Option ι, c.cost s(u.map e, v.map e) = c.cost s(u, v))
    (hν : ∀ i : ι, ν (e i) = ν i) (prev : Option ι) (p : List ι) (q : ℕ) :
    orCostToGo c bF bP Q ν (prev.map e) (p.map e) q = orCostToGo c bF bP Q ν prev p q := by
  have hc0 (x : ι) : c.cost s(none, some (e x)) = c.cost s(none, some x) := hc none (some x)
  have hc1 (u : Option ι) (x : ι) :
      c.cost s(u.map e, some (e x)) = c.cost s(u, some x) := hc u (some x)
  have hc2 (u : Option ι) : c.cost s(none, u.map e) = c.cost s(none, u) := hc none u
  induction p generalizing prev q with
  | nil => simp [orCostToGo_nil]
  | cons v rest ih =>
    have hproc (q' : ℕ) :
        orProceed c bF bP Q ν (e v) (rest.map e) q' = orProceed c bF bP Q ν v rest q' := by
      rw [orProceed_def, orProceed_def]; refine tsum_congr fun s ↦ ?_
      rw [failureCost_def, failureCost_def, hc0 v, hν v]
      simpa [Option.map] using congrArg (fun x ↦
        ((bF + 2 * c.cost s(none, some v)) * (failureTrips Q s q' : ℝ) + x) * (ν v).real {s})
        (ih (some v) (residualAfter Q s q'))
    rw [List.map_cons, orCostToGo_cons, orCostToGo_cons, hproc q, hproc Q, preventiveCost_def,
      preventiveCost_def, hc2 prev, hc0 v, hc1 prev v]

private lemma bernoulli_prod_dtdFailureEvent_real {n : ℕ} (prob : unitInterval)
    {p : List (Fin n)} (hp : p.Nodup) (j : Fin p.length) (l : ℕ) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℕ) 0 prob).real
        (dtdFailureEvent (3 : ℝ) (fun i ω ↦ (ω i : ℝ)) p j l) =
      (Bin(j.1, prob)).real {(l + 1) * 3} * (bernoulliMeasure (1 : ℕ) 0 prob).real {1} := by
  classical
  let ν : Fin n → Measure ℕ := fun _ ↦ bernoulliMeasure (1 : ℕ) 0 prob
  let P : Measure (Fin n → ℕ) := Measure.pi ν
  let U : Finset (Fin n) :=
    (Finset.univ : Finset (Fin j.1)).image fun k : Fin j.1 ↦ p[k.1]'(lt_trans k.isLt j.isLt)
  have hinj : Function.Injective (fun k : Fin j.1 ↦ p[k.1]'(lt_trans k.isLt j.isLt)) :=
    fun _ _ hEq ↦ Fin.ext ((hp.getElem_inj_iff).mp hEq)
  let S_j : (Fin n → ℕ) → ℕ := fun ω ↦ ∑ k : Fin j.1, ω (p[k.1]'(lt_trans k.isLt j.isLt))
  have hS_eq : ∀ ω, S_j ω = ∑ i ∈ U, ω i := fun ω ↦ by
    simp only [S_j, U]; rw [Finset.sum_image fun _ _ _ _ hEq ↦ hinj hEq]
  have hpj_not : p[j] ∉ U := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    have hval : k.1 = j.1 := (hp.getElem_inj_iff).mp hk; omega
  have hindep_coord : iIndepFun (fun i (ω : Fin n → ℕ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hlaw_coord : ∀ i : Fin n, HasLaw (fun ω : Fin n → ℕ ↦ ω i) (ν i) P :=
    fun i ↦ (measurePreserving_eval ν i).hasLaw
  have hS_law : HasLaw S_j Bin(j.1, prob) P := by
    have hS_coe : S_j = fun ω ↦ ∑ i : U, ω i.1 := by
      ext ω; rw [hS_eq ω]; exact (Finset.sum_coe_sort U (fun i ↦ ω i)).symm
    have hbin := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      (hindep_coord.precomp Subtype.coe_injective) (fun i : U ↦ hlaw_coord i.1)
    rw [Fintype.card_coe, Finset.card_image_of_injective _ hinj, Finset.card_fin] at hbin
    rwa [hS_coe]
  have hindep_SX : IndepFun S_j (fun ω ↦ ω (p[j])) P := by
    rw [show S_j = ∑ i ∈ U, (fun ω : Fin n → ℕ ↦ ω i) by ext ω; rw [hS_eq ω, Finset.sum_apply]]
    exact hindep_coord.indepFun_finsetSum_of_notMem₀
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hpj_not
  have hpair_law := hindep_SX.hasLaw_prod hS_law (hlaw_coord (p[j]))
  let K : ℕ := (l + 1) * 3
  have hset : dtdFailureEvent (3 : ℝ) (fun i ω ↦ (ω i : ℝ)) p j l =
      {ω | S_j ω ≤ K ∧ K < S_j ω + ω (p[j])} := by
    ext ω; rw [mem_dtdFailureEvent_iff,
      show (∑ k : Fin j.1, (ω (p[k.1]) : ℝ)) = (S_j ω : ℝ) by simp [S_j, Nat.cast_sum],
      show (∑ k : Fin (j.1 + 1), (ω (p[k.1]) : ℝ)) = ((S_j ω + ω (p[j]) : ℕ) : ℝ) by
        rw [Fin.sum_univ_castSucc]; simp [S_j, Fin.val_castSucc, Nat.cast_sum],
      show (((l + 1 : ℕ) : ℝ) * 3) = (K : ℝ) by simp only [K]; push_cast; ring]
    exact_mod_cast Iff.rfl
  change P.real (dtdFailureEvent (3 : ℝ) (fun i ω ↦ (ω i : ℝ)) p j l) = _
  rw [hset, hpair_law.measureReal_eq (p := fun xy : ℕ × ℕ ↦ xy.1 ≤ K ∧ K < xy.1 + xy.2)
    .of_discrete]
  let μprod : Measure (ℕ × ℕ) := (Bin(j.1, prob)).prod (bernoulliMeasure (1 : ℕ) 0 prob)
  let A : Set (ℕ × ℕ) := {(K, 1)}
  let B : Set (ℕ × ℕ) := {xy : ℕ × ℕ | xy.1 ≤ K ∧ K < xy.1 + xy.2 ∧ xy.2 ≠ 1}
  have hunion : {xy : ℕ × ℕ | xy.1 ≤ K ∧ K < xy.1 + xy.2} = A ∪ B := by
    ext ⟨a, b⟩; simp only [A, B, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hab⟩; by_cases hb : b = 1
      · exact Or.inl ⟨by omega, hb⟩
      · exact Or.inr ⟨ha, hab, hb⟩
    · rintro (⟨rfl, rfl⟩ | ⟨ha, hab, _⟩) <;> [exact ⟨le_rfl, Nat.lt_succ_self K⟩; exact ⟨ha, hab⟩]
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ⟨a, b⟩ ha hb ↦ by
    simp only [A, Set.mem_singleton_iff, Prod.mk.injEq] at ha
    simp only [B, Set.mem_ofPred_eq] at hb; exact hb.2.2 ha.2
  have hB_real : μprod.real B = 0 := by
    have hB_sub : B ⊆ Set.univ ×ˢ {b : ℕ | 1 < b} := fun ⟨a, b⟩ h ↦
      ⟨Set.mem_univ a, by change 1 < b; have := h.1; have := h.2.1; have := h.2.2; omega⟩
    have hber0 : bernoulliMeasure (1 : ℕ) 0 prob {b : ℕ | 1 < b} = 0 := by
      refine bernoulliMeasure_apply_of_notMem_of_notMem prob .of_discrete ?_ ?_ <;> simp
    rw [measureReal_def, measure_mono_null hB_sub (by simp [μprod, Measure.prod_prod, hber0]),
      ENNReal.toReal_zero]
  rw [hunion, measureReal_union hdisj .of_discrete, hB_real, add_zero]
  change μprod.real A = _
  rw [show A = ({K} : Set ℕ) ×ˢ ({1} : Set ℕ) by ext ⟨a, b⟩; simp [A],
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl

private lemma bernoulli_prod_dtdFailureSum_eq {n : ℕ} (prob : unitInterval)
    {p : List (Fin n)} (hp : p.Nodup) (j : Fin p.length) {R : ℕ} (hR : j.1 < (R + 1) * 3) :
    (∑' l : ℕ, (Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℕ) 0 prob).real
        (dtdFailureEvent (3 : ℝ) (fun i ω ↦ (ω i : ℝ)) p j l)) =
      ∑ l ∈ Finset.range R,
        (Bin(j.1, prob)).real {(l + 1) * 3} * (bernoulliMeasure (1 : ℕ) 0 prob).real {1} := by
  simp_rw [bernoulli_prod_dtdFailureEvent_real prob hp j]
  refine tsum_eq_sum fun l hl ↦ ?_
  have hlR : R ≤ l := by have := Finset.mem_range.not.mp hl; omega
  have hlt : j.1 < (l + 1) * 3 := lt_of_lt_of_le hR (Nat.mul_le_mul_right 3 (by omega))
  rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hlt]; simp

end Helpers

/-! ### 1. Non-monotonicity of OR recourse under subsequences (`prop:OR_non_monotonic_subseq`,
Proposition 2) -/

section ORNonMonotoneSubsequence

/-- Integer edge travel distances for the 3-customer OR non-monotonicity instance,
with `none` as depot `0` and `0, 1, 2 : Fin 3` as customers `1, 2, 3`. -/
@[expose]
def orNonMonoDistNat : Option (Fin 3) → Option (Fin 3) → ℕ
  | none, none => 0
  | none, some 0 | some 0, none => 12
  | none, some 1 | some 1, none => 2
  | none, some 2 | some 2, none => 12
  | some 0, some 0 | some 1, some 1 | some 2, some 2 => 0
  | some 0, some 1 | some 1, some 0 => 10
  | some 1, some 2 | some 2, some 1 => 10
  | some 0, some 2 | some 2, some 0 => 8

/-- Metric cost structure for the 3-customer OR non-monotonicity counterexample. -/
@[expose]
def orNonMonoCost : MetricCost (Fin 3) where
  cost := Sym2.lift ⟨fun u v ↦ (orNonMonoDistNat u v : ℝ), fun u v ↦ congrArg Nat.cast
    ((by decide : ∀ a b : Option (Fin 3), orNonMonoDistNat a b = orNonMonoDistNat b a) u v)⟩
  nonneg e := by induction e using Sym2.ind with | _ u v => exact Nat.cast_nonneg _
  diag_zero u := by
    change (orNonMonoDistNat u u : ℝ) = 0
    rw [(by decide : ∀ a : Option (Fin 3), orNonMonoDistNat a a = 0) u, Nat.cast_zero]
  triangle u v w := by
    change (orNonMonoDistNat u w : ℝ) ≤ (orNonMonoDistNat u v : ℝ) + (orNonMonoDistNat v w : ℝ)
    exact_mod_cast (by decide : ∀ a b c : Option (Fin 3),
      orNonMonoDistNat a c ≤ orNonMonoDistNat a b + orNonMonoDistNat b c) u v w

@[simp]
private lemma orNonMonoCost_apply (u v : Option (Fin 3)) :
    orNonMonoCost.cost s(u, v) = (orNonMonoDistNat u v : ℝ) := rfl

/-- Poisson demand rates `(9, 1, 9)` for customers `1, 2, 3` (`0, 1, 2 : Fin 3`). -/
@[expose] def orNonMonoRate : Fin 3 → ℝ≥0 := ![9, 1, 9]

lemma orNonMonoRate_def : orNonMonoRate = ![9, 1, 9] := rfl

/-- Independent Poisson demand laws for the 3-customer OR non-monotonicity instance. -/
@[expose] noncomputable def orNonMonoLaw : Fin 3 → Measure ℕ :=
  fun i ↦ poissonMeasure (orNonMonoRate i)

lemma orNonMonoLaw_def (i : Fin 3) : orNonMonoLaw i = poissonMeasure (orNonMonoRate i) := rfl

/-- The 3-customer Poisson instance satisfies Parada monotonicity
(`isParadaMonotone_of_poisson_nat`) for capacity `Q = 20` and load factor `f = 1`. -/
theorem orNonMono_isParadaMonotone :
    IsParadaMonotone (fun i ↦ (orNonMonoRate i : ℝ)) 1 (20 : ℝ)
      (Measure.pi orNonMonoLaw) (fun i ω ↦ (ω i : ℝ)) := by
  let _ : ∀ i : Fin 3, IsProbabilityMeasure (orNonMonoLaw i) := fun i ↦ by
    rw [orNonMonoLaw]; infer_instance
  exact isParadaMonotone_of_poisson_nat
    (iIndepFun_pi (μ := orNonMonoLaw) (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval orNonMonoLaw i).hasLaw) (by norm_num : 0 < 20) le_rfl

/-- Path `[0, 1, 2]` (customers `(1, 2, 3)`) is capacity-feasible (`9 + 1 + 9 = 19 ≤ 20`). -/
theorem orNonMono_isFeasiblePath :
    IsFeasiblePath (fun i ↦ (orNonMonoRate i : ℝ)) 1 20 [0, 1, 2] := by
  rw [isFeasiblePath_iff]; refine ⟨by simp, by decide, ?_⟩
  rw [show pathNodes ([0, 1, 2] : List (Fin 3)) = Finset.univ by
    classical ext x; fin_cases x <;> simp, Fin.sum_univ_three]
  norm_num [orNonMonoRate]

private def natPoisNum (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * (natPoisNum r n + r ^ n)

private lemma natPoisNum_div_factorial (r n : ℕ) :
    (natPoisNum r n : ℝ) / (n ! : ℝ) = ∑ k ∈ Finset.range n, (r : ℝ) ^ k / (k ! : ℝ) := by
  induction n with
  | zero => simp [natPoisNum]
  | succ n ih =>
    rw [natPoisNum, Finset.sum_range_succ, ← ih]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (n ! : ℝ) ≠ 0 := by positivity
    field_simp

private lemma sum_range_natCast_mul_poissonMeasure_eq (kRate n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (s : ℝ) * (poissonMeasure (kRate : ℝ≥0)).real {s} =
      Real.exp (-(kRate : ℝ)) * (kRate : ℝ) * ((natPoisNum kRate n : ℝ) / (n ! : ℝ)) := by
  rw [natPoisNum_div_factorial]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, poissonMeasure_real_singleton]
    simp only [NNReal.coe_natCast, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (n ! : ℝ) ≠ 0 := by positivity
    field_simp

private lemma exp_neg_one_gt : (1000 : ℝ) / 2719 < Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div, show (1000 : ℝ) / 2719 = 1 / (2719 / 1000) by norm_num]
  exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))

private lemma exp_neg_nine_gt : ((1000 : ℝ) / 2719) ^ 9 < Real.exp (-9) := by
  rw [show Real.exp (-9) = (Real.exp (-1)) ^ 9 by rw [← Real.exp_nat_mul]; norm_num]
  exact pow_lt_pow_left₀ exp_neg_one_gt (by norm_num) (by norm_num)

private def orNonMonoTerm17 (s : ℕ) : ℕ := 9 ^ s * (17 ! / s !)

private def orNonMonoLB17 : ℕ :=
  ((List.range 9).map fun k ↦ 123 * orNonMonoTerm17 (k + 7) *
    min (24 * 123 * ((List.range (k + 3)).map fun t ↦
      orNonMonoTerm17 (21 - (k + 7) + t)).sum) (16 * 10 ^ 6 * 17 !)).sum

private lemma list_range_map_sum_cast (n : ℕ) (f : ℕ → ℕ) :
    (((List.map f (List.range n)).sum : ℕ) : ℝ) = ∑ t ∈ Finset.range n, (f t : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Nat.cast_add, ih, Finset.sum_range_succ]

private lemma orNonMono_tail_24_le (q cDiv : ℕ) (hcDiv : 0 < cDiv)
    (hle : ∀ s : ℕ, (failureTrips 20 s q : ℝ) ≤ if q + 1 ≤ s then (s : ℝ) / cDiv else 0) :
    orProceed orNonMonoCost 0 0 20 orNonMonoLaw 2 [] q ≤
      (24 / cDiv : ℝ) *
        (9 - ((1000 / 2719 : ℝ) ^ 9) * 9 * ((natPoisNum 9 q : ℝ) / (q ! : ℝ))) := by
  rw [orProceed_nil]
  have hcf : failureCost orNonMonoCost 0 2 = 24 := by
    rw [failureCost_def, orNonMonoCost_apply]; norm_num [orNonMonoDistNat]
  have hlaw : orNonMonoLaw 2 = poissonMeasure (9 : ℝ≥0) := by simp [orNonMonoLaw, orNonMonoRate]
  let _ : IsProbabilityMeasure (orNonMonoLaw 2) := by rw [hlaw]; infer_instance
  have hsumm_base := summable_orProceed orNonMonoCost le_rfl le_rfl (by norm_num : 0 < 20)
    (ν := orNonMonoLaw) 2 (by rw [hlaw]; exact integrable_natCast_poissonMeasure 9) [] q
  rw [hcf, hlaw] at hsumm_base ⊢
  have hsumm_lhs : Summable fun s : ℕ ↦
      24 * (failureTrips 20 s q : ℝ) * (poissonMeasure (9 : ℝ≥0)).real {s} := by
    simpa [orCostToGo_nil, add_zero] using hsumm_base
  have hterm : ∀ s : ℕ, 24 * (failureTrips 20 s q : ℝ) * (poissonMeasure (9 : ℝ≥0)).real {s} ≤
      (24 / cDiv : ℝ) *
        (if q + 1 ≤ s then (s : ℝ) * (poissonMeasure (9 : ℝ≥0)).real {s} else 0) := fun s ↦ by
    have hs := hle s
    by_cases hq1 : q + 1 ≤ s
    · simp only [hq1, ↓reduceIte] at hs ⊢
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 24))
        (measureReal_nonneg (μ := poissonMeasure 9) (s := {s}))
      linarith [show 24 * ((s : ℝ) / cDiv) * (poissonMeasure (9 : ℝ≥0)).real {s} =
        (24 / cDiv : ℝ) * ((s : ℝ) * (poissonMeasure (9 : ℝ≥0)).real {s}) by ring]
    · simp only [hq1, ↓reduceIte]
      rw [failureTrips_eq_zero_of_le (by omega : s ≤ q), Nat.cast_zero,
        mul_zero, zero_mul, mul_zero]
  refine le_trans (hsumm_lhs.tsum_le_tsum hterm
    ((summable_ite_ge (summable_natCast_mul_poissonMeasure 9) (q + 1)).mul_left _)) ?_
  rw [tsum_mul_left, tsum_ite_ge_eq_sub (summable_natCast_mul_poissonMeasure 9) (q + 1),
    tsum_natCast_mul_poissonMeasure, show (9 : ℝ≥0) = ((9 : ℕ) : ℝ≥0) from rfl,
    sum_range_natCast_mul_poissonMeasure_eq 9 q]
  simp only [NNReal.coe_ofNat, Nat.cast_ofNat]
  have hexp : ((1000 / 2719 : ℝ) ^ 9) * 9 * ((natPoisNum 9 q : ℝ) / (q ! : ℝ)) ≤
      Real.exp (-9) * 9 * ((natPoisNum 9 q : ℝ) / (q ! : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right exp_neg_nine_gt.le (by norm_num))
      (by positivity)
  have hcDiv_pos : (0 : ℝ) < (cDiv : ℝ) := by exact_mod_cast hcDiv
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma orNonMono_tail_clear (q cDiv m a b : ℕ) (hcDiv : 0 < cDiv) (hm : 0 < m)
    (hba : b ≤ a) (hdiv : (24 * 9 * m : ℕ) = cDiv * a)
    (hnat : (cDiv * a - cDiv * b) * 2719 ^ 9 * (q !) ≤ cDiv * a * 1000 ^ 9 * natPoisNum 9 q) :
    (24 / cDiv : ℝ) * (9 - ((1000 / 2719 : ℝ) ^ 9) * 9 * ((natPoisNum 9 q : ℝ) / (q ! : ℝ))) ≤
      (b : ℝ) / (m : ℝ) := by
  have h0 : (((cDiv * a - cDiv * b) * 2719 ^ 9 * (q !) : ℕ) : ℝ) ≤
      ((cDiv * a * 1000 ^ 9 * natPoisNum 9 q : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.mul_le_mul_left cDiv hba)] at h0
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
  have hdiv_r : ((24 : ℝ) * 9 * (m : ℝ)) = (cDiv : ℝ) * (a : ℝ) := by exact_mod_cast hdiv
  have hc0 : (cDiv : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hq0 : ((q ! : ℕ) : ℝ) ≠ 0 := by positivity
  refine le_of_mul_le_mul_right ?_ (by positivity :
    (0 : ℝ) < (cDiv : ℝ) * (m : ℝ) * (2719 : ℝ) ^ 9 * ((q ! : ℕ) : ℝ))
  rw [show ((24 / cDiv : ℝ) * (9 - ((1000 / 2719 : ℝ) ^ 9) * 9 *
        ((natPoisNum 9 q : ℝ) / ((q ! : ℕ) : ℝ)))) *
          ((cDiv : ℝ) * (m : ℝ) * (2719 : ℝ) ^ 9 * ((q ! : ℕ) : ℝ)) =
        (cDiv : ℝ) * (a : ℝ) * (2719 : ℝ) ^ 9 * ((q ! : ℕ) : ℝ) -
          (cDiv : ℝ) * (a : ℝ) * (1000 : ℝ) ^ 9 * (natPoisNum 9 q : ℝ) by
      rw [div_pow]; field_simp
      linear_combination (2719 ^ 9 * ((q ! : ℕ) : ℝ) - 1000 ^ 9 * (natPoisNum 9 q : ℝ)) * hdiv_r,
    show (b : ℝ) / (m : ℝ) * ((cDiv : ℝ) * (m : ℝ) * (2719 : ℝ) ^ 9 * ((q ! : ℕ) : ℝ)) =
        (cDiv : ℝ) * (b : ℝ) * (2719 : ℝ) ^ 9 * ((q ! : ℕ) : ℝ) by field_simp]
  linear_combination h0

private lemma orNonMono_h2_20_le :
    orProceed orNonMonoCost 0 0 20 orNonMonoLaw 2 [] 20 ≤ 1 / 25 := by
  refine le_trans (orNonMono_tail_24_le 20 20 (by norm_num) fun s ↦ ?_) ?_
  · by_cases hs : 21 ≤ s
    · simp only [hs, ↓reduceIte]; rw [failureTrips_of_lt (by omega : 20 < s)]
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mpr (by
        exact_mod_cast le_trans (Nat.div_mul_le_self (s - 20 + 20 - 1) 20) (by omega))
    · simp [hs, failureTrips_eq_zero_of_le (by omega : s ≤ 20)]
  · simpa using orNonMono_tail_clear 20 20 25 270 1 (by norm_num) (by norm_num) (by norm_num) rfl
      (by decide)

private lemma orNonMono_h2_18_le :
    orProceed orNonMonoCost 0 0 20 orNonMonoLaw 2 [] 18 ≤ 1 / 5 := by
  refine le_trans (orNonMono_tail_24_le 18 10 (by norm_num) fun s ↦ ?_) ?_
  · by_cases hs : 19 ≤ s
    · simp only [hs, ↓reduceIte]; rw [failureTrips_of_lt (by omega : 18 < s)]
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr (by
        exact_mod_cast (by have := Nat.div_mul_le_self (s - 18 + 20 - 1) 20; omega :
          (s - 18 + 20 - 1) / 20 * 10 ≤ s))
    · simp [hs, failureTrips_eq_zero_of_le (by omega : s ≤ 18)]
  · simpa using orNonMono_tail_clear 18 10 5 108 1 (by norm_num) (by norm_num) (by norm_num) rfl
      (by decide)

private lemma tsum_poisson_one_linear (a b c : ℝ) :
    ∑' s : ℕ, (a * (s : ℝ) + b + if 3 ≤ s then c else 0) * (poissonMeasure (1 : ℝ≥0)).real {s} =
      a + b + c * (1 - Real.exp (-1) * (5 / 2)) := by
  have hs := (summable_natCast_mul_poissonMeasure 1).mul_left a
  have hc := (summable_poissonMeasure_real_singleton 1).mul_left b
  have ht := summable_ite_ge ((summable_poissonMeasure_real_singleton 1).mul_left c) 3
  rw [show (fun s : ℕ ↦ (a * (s : ℝ) + b + if 3 ≤ s then c else 0) *
        (poissonMeasure (1 : ℝ≥0)).real {s}) =
      fun s : ℕ ↦ (a * ((s : ℝ) * (poissonMeasure (1 : ℝ≥0)).real {s}) +
        b * (poissonMeasure (1 : ℝ≥0)).real {s}) +
        (if 3 ≤ s then c * (poissonMeasure (1 : ℝ≥0)).real {s} else 0) by
      ext s; by_cases hs3 : 3 ≤ s <;> simp [hs3] <;> ring,
    (hs.add hc).tsum_add ht, hs.tsum_add hc, tsum_mul_left, tsum_natCast_mul_poissonMeasure,
    tsum_mul_left, tsum_poissonMeasure_real_singleton,
    tsum_ite_ge_eq_sub ((summable_poissonMeasure_real_singleton 1).mul_left c) 3,
    tsum_mul_left, tsum_poissonMeasure_real_singleton, mul_one, ← Finset.mul_sum,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [poissonMeasure_real_singleton, NNReal.coe_one, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma orNonMono_h1_20_le :
    orProceed orNonMonoCost 0 0 20 orNonMonoLaw 1 [2] 20 ≤ 3 / 4 := by
  rw [orProceed_def]
  have hcf : failureCost orNonMonoCost 0 1 = 4 := by
    rw [failureCost_def, orNonMonoCost_apply]; norm_num [orNonMonoDistNat]
  have hcp : preventiveCost orNonMonoCost 0 (some 1) (some 2) = 4 := by
    rw [preventiveCost_def, orNonMonoCost_apply, orNonMonoCost_apply, orNonMonoCost_apply]
    norm_num [orNonMonoDistNat]
  have hlaw1 : orNonMonoLaw 1 = poissonMeasure (1 : ℝ≥0) := by simp [orNonMonoLaw, orNonMonoRate]
  have hint_all : ∀ i : Fin 3, Integrable (fun s : ℕ ↦ (s : ℝ)) (orNonMonoLaw i) := fun i ↦ by
    simpa [orNonMonoLaw] using integrable_natCast_poissonMeasure (orNonMonoRate i)
  let _ : ∀ i : Fin 3, IsProbabilityMeasure (orNonMonoLaw i) := fun i ↦ by
    rw [orNonMonoLaw]; infer_instance
  have hanti :=
    orProceed_antitoneOn orNonMonoCost le_rfl le_rfl (by norm_num : 0 < 20) hint_all 2 []
  have hterm : ∀ s : ℕ,
      (failureCost orNonMonoCost 0 1 * (failureTrips 20 s 20 : ℝ) +
        orCostToGo orNonMonoCost 0 0 20 orNonMonoLaw (some 1) [2] (residualAfter 20 s 20)) *
          (orNonMonoLaw 1).real {s} ≤
      ((1 / 5 : ℝ) * (s : ℝ) + 1 / 5 + (if 3 ≤ s then (101 / 25 : ℝ) else 0)) *
        (poissonMeasure (1 : ℝ≥0)).real {s} := fun s ↦ by
    rw [hlaw1, hcf]; refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have htrip_le : 4 * (failureTrips 20 s 20 : ℝ) ≤ (1 / 5 : ℝ) * (s : ℝ) := by
      by_cases hs : s ≤ 20
      · rw [failureTrips_eq_zero_of_le hs, Nat.cast_zero, mul_zero]; positivity
      · rw [failureTrips_of_lt (by omega : 20 < s)]
        have hle_s : (((s - 20 + 20 - 1) / 20 : ℕ) : ℝ) * 20 ≤ (s : ℝ) :=
          by exact_mod_cast le_trans (Nat.div_mul_le_self _ _) (by omega)
        linarith
    have hcont_le : orCostToGo orNonMonoCost 0 0 20 orNonMonoLaw (some 1) [2]
        (residualAfter 20 s 20) ≤ 1 / 5 + (if 3 ≤ s then (101 / 25 : ℝ) else 0) := by
      by_cases hs : s ≤ 2
      · rw [show residualAfter 20 s 20 = 20 - s by
            rw [residualAfter_def, failureTrips_eq_zero_of_le (by omega : s ≤ 20)], orCostToGo_cons]
        have h1 := min_le_left (orProceed orNonMonoCost 0 0 20 orNonMonoLaw 2 [] (20 - s))
          (preventiveCost orNonMonoCost 0 (some 1) (some 2) +
            orProceed orNonMonoCost 0 0 20 orNonMonoLaw 2 [] 20)
        have h2 := hanti ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega : 18 ≤ 20 - s)
        simp only [show ¬ 3 ≤ s by omega, ↓reduceIte, add_zero]; linarith [orNonMono_h2_18_le]
      · rw [orCostToGo_cons, hcp]
        have h1 := min_le_right (orProceed orNonMonoCost 0 0 20 orNonMonoLaw 2 []
            (residualAfter 20 s 20)) (4 + orProceed orNonMonoCost 0 0 20 orNonMonoLaw 2 [] 20)
        simp only [show 3 ≤ s by omega, ↓reduceIte]; linarith [orNonMono_h2_20_le]
    linarith
  have hsumm_lhs := summable_orProceed orNonMonoCost le_rfl le_rfl (by norm_num : 0 < 20) 1
    (hint_all 1) [2] 20
  have hsumm_rhs : Summable fun s : ℕ ↦ ((1 / 5 : ℝ) * (s : ℝ) + 1 / 5 +
      (if 3 ≤ s then (101 / 25 : ℝ) else 0)) * (poissonMeasure (1 : ℝ≥0)).real {s} := by
    rw [show (fun s : ℕ ↦ ((1 / 5 : ℝ) * (s : ℝ) + 1 / 5 +
          (if 3 ≤ s then (101 / 25 : ℝ) else 0)) * (poissonMeasure (1 : ℝ≥0)).real {s}) =
        fun s : ℕ ↦ ((1 / 5 : ℝ) * ((s : ℝ) * (poissonMeasure (1 : ℝ≥0)).real {s}) +
          (1 / 5 : ℝ) * (poissonMeasure (1 : ℝ≥0)).real {s}) +
          (if 3 ≤ s then (101 / 25 : ℝ) * (poissonMeasure (1 : ℝ≥0)).real {s} else 0) by
      ext s; by_cases hs : 3 ≤ s <;> simp [hs] <;> ring]
    exact (((summable_natCast_mul_poissonMeasure 1).mul_left _).add
      ((summable_poissonMeasure_real_singleton 1).mul_left _)).add
      (summable_ite_ge ((summable_poissonMeasure_real_singleton 1).mul_left _) 3)
  refine le_trans ((hsumm_lhs.tsum_le_tsum hterm hsumm_rhs).trans
    (le_of_eq (tsum_poisson_one_linear (1 / 5) (1 / 5) (101 / 25)))) ?_
  nlinarith [exp_neg_one_gt]

private lemma orNonMono_oriented_012_lt_five :
    orOrientedRecourse orNonMonoCost 0 0 20 orNonMonoLaw [0, 1, 2] < 5 := by
  rw [orOrientedRecourse_cons orNonMonoCost 0 le_rfl 20 orNonMonoLaw 0 [1, 2], orProceed_def]
  have hcf0 : failureCost orNonMonoCost 0 0 = 24 := by
    rw [failureCost_def, orNonMonoCost_apply]; norm_num [orNonMonoDistNat]
  have hcf2 : failureCost orNonMonoCost 0 2 = 24 := by
    rw [failureCost_def, orNonMonoCost_apply]; norm_num [orNonMonoDistNat]
  have hcp01 : preventiveCost orNonMonoCost 0 (some 0) (some 1) = 4 := by
    rw [preventiveCost_def, orNonMonoCost_apply, orNonMonoCost_apply, orNonMonoCost_apply]
    norm_num [orNonMonoDistNat]
  have hlaw0 : orNonMonoLaw 0 = poissonMeasure (9 : ℝ≥0) := by simp [orNonMonoLaw, orNonMonoRate]
  have hlaw2 : orNonMonoLaw 2 = poissonMeasure (9 : ℝ≥0) := by simp [orNonMonoLaw, orNonMonoRate]
  let _ : IsProbabilityMeasure (orNonMonoLaw 0) := by rw [hlaw0]; infer_instance
  let _ : IsProbabilityMeasure (orNonMonoLaw 2) := by rw [hlaw2]; infer_instance
  have hsumm_lhs := summable_orProceed orNonMonoCost le_rfl le_rfl (by norm_num : 0 < 20)
    (ν := orNonMonoLaw) 0 (by rw [hlaw0]; exact integrable_natCast_poissonMeasure 9) [1, 2] 20
  have hsumm_trip_base := summable_orProceed orNonMonoCost le_rfl le_rfl (by norm_num : 0 < 20)
    (ν := orNonMonoLaw) 2 (by rw [hlaw2]; exact integrable_natCast_poissonMeasure 9) [] 20
  rw [hcf2, hlaw2] at hsumm_trip_base
  have hsumm_trip : Summable fun s : ℕ ↦
      24 * (failureTrips 20 s 20 : ℝ) * (poissonMeasure (9 : ℝ≥0)).real {s} := by
    simpa [orCostToGo_nil, add_zero] using hsumm_trip_base
  have hsumm_c := (summable_poissonMeasure_real_singleton 9).mul_left (19 / 4 : ℝ)
  have hle_sum := hsumm_lhs.tsum_le_tsum (fun s ↦ by
    have h01 : orCostToGo orNonMonoCost 0 0 20 orNonMonoLaw (some 0) [1, 2]
        (residualAfter 20 s 20) ≤ 19 / 4 := by
      rw [orCostToGo_cons, hcp01]
      exact le_trans (min_le_right _ _) (by linarith [orNonMono_h1_20_le])
    rw [hcf0, hlaw0, ← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)
    (hsumm_trip.add hsumm_c)
  have hsplit := hsumm_trip.tsum_add hsumm_c
  rw [show (∑' s : ℕ, 24 * (failureTrips 20 s 20 : ℝ) * (poissonMeasure (9 : ℝ≥0)).real {s}) =
      orProceed orNonMonoCost 0 0 20 orNonMonoLaw 2 [] 20 by rw [orProceed_nil, hcf2, hlaw2],
    tsum_mul_left, tsum_poissonMeasure_real_singleton, mul_one] at hsplit
  linarith [hle_sum.trans hsplit.le, orNonMono_h2_20_le]

private lemma orNonMono_term17_div (s : ℕ) (hs : s ≤ 17) :
    (orNonMonoTerm17 s : ℝ) / ((17 ! : ℕ) : ℝ) = (9 : ℝ) ^ s / (s ! : ℝ) := by
  have hmul_r : (s ! : ℝ) * ((17 ! / s ! : ℕ) : ℝ) = ((17 ! : ℕ) : ℝ) :=
    by exact_mod_cast Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hs)
  rw [orNonMonoTerm17, Nat.cast_mul, Nat.cast_pow, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (9 : ℝ) ^ s * hmul_r

private lemma orNonMono_h2_sub_ge (he9 : (123 / 1000000 : ℝ) < Real.exp (-9))
    {k : ℕ} (hk : k < 9) :
    ((24 * 123 * ((List.range (k + 3)).map fun t ↦
      orNonMonoTerm17 (21 - (k + 7) + t)).sum : ℕ) : ℝ) / ((10 ^ 6 * 17 ! : ℕ) : ℝ) ≤
    orProceed orNonMonoCost 0 0 20 orNonMonoLaw 2 [] (20 - (k + 7)) := by
  have hcf2 : failureCost orNonMonoCost 0 2 = 24 := by
    rw [failureCost_def, orNonMonoCost_apply]; norm_num [orNonMonoDistNat]
  have hlaw2 : orNonMonoLaw 2 = poissonMeasure (9 : ℝ≥0) := by simp [orNonMonoLaw, orNonMonoRate]
  let _ : IsProbabilityMeasure (orNonMonoLaw 2) := by rw [hlaw2]; infer_instance
  rw [orProceed_nil]
  have hsumm2 : Summable fun s₂ : ℕ ↦ failureCost orNonMonoCost 0 2 *
      (failureTrips 20 s₂ (20 - (k + 7)) : ℝ) * (orNonMonoLaw 2).real {s₂} := by
    simpa [orCostToGo_nil, add_zero] using summable_orProceed orNonMonoCost le_rfl le_rfl
      (by norm_num : 0 < 20) 2 (by rw [hlaw2]; exact integrable_natCast_poissonMeasure 9)
      [] (20 - (k + 7))
  have hsub := hsumm2.sum_le_tsum ((Finset.range (k + 3)).image (21 - (k + 7) + ·))
    fun s₂ _ ↦ mul_nonneg (mul_nonneg (failureCost_nonneg orNonMonoCost le_rfl 2)
      (Nat.cast_nonneg _)) measureReal_nonneg
  rw [Finset.sum_image (fun a _ b _ h ↦ by omega)] at hsub
  rw [show ∑ t ∈ Finset.range (k + 3), failureCost orNonMonoCost 0 2 *
        (failureTrips 20 (21 - (k + 7) + t) (20 - (k + 7)) : ℝ) *
        (orNonMonoLaw 2).real {21 - (k + 7) + t} =
      24 * Real.exp (-9) * ((∑ t ∈ Finset.range (k + 3),
        (orNonMonoTerm17 (21 - (k + 7) + t) : ℝ)) / ((17 ! : ℕ) : ℝ)) by
    rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_lt : t < k + 3 := Finset.mem_range.mp ht
    have htrip : failureTrips 20 (21 - (k + 7) + t) (20 - (k + 7)) = 1 := by
      rw [failureTrips_of_lt (by omega : 20 - (k + 7) < 21 - (k + 7) + t)]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hcf2, hlaw2, htrip, poissonMeasure_real_singleton, orNonMono_term17_div _ (by omega)]
    simp only [Nat.cast_one, mul_one, NNReal.coe_ofNat]; ring] at hsub
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he9.le (by norm_num : (0 : ℝ) ≤ 24)) (by positivity)).trans hsub)
  rw [Nat.cast_mul, list_range_map_sum_cast]; push_cast; ring

private lemma orNonMono_oriented_02_gt_five :
    (5 : ℝ) < orOrientedRecourse orNonMonoCost 0 0 20 orNonMonoLaw [0, 2] := by
  rw [orOrientedRecourse_cons orNonMonoCost 0 le_rfl 20 orNonMonoLaw 0 [2], orProceed_def]
  have hcp02 : preventiveCost orNonMonoCost 0 (some 0) (some 2) = 16 := by
    rw [preventiveCost_def, orNonMonoCost_apply, orNonMonoCost_apply, orNonMonoCost_apply]
    norm_num [orNonMonoDistNat]
  have hlaw0 : orNonMonoLaw 0 = poissonMeasure (9 : ℝ≥0) := by simp [orNonMonoLaw, orNonMonoRate]
  let _ : IsProbabilityMeasure (orNonMonoLaw 0) := by rw [hlaw0]; infer_instance
  have hsumm0 := summable_orProceed orNonMonoCost le_rfl le_rfl (by norm_num : 0 < 20)
    (ν := orNonMonoLaw) 0 (by rw [hlaw0]; exact integrable_natCast_poissonMeasure 9) [2] 20
  have he9_gt : (123 / 1000000 : ℝ) < Real.exp (-9) := lt_trans (by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide : 123 * 2719 ^ 9 < 1000 ^ 9 * 1000000)) exp_neg_nine_gt
  have hterm_ge : ∀ k ∈ Finset.range 9,
      ((123 * orNonMonoTerm17 (k + 7) * min (24 * 123 * ((List.range (k + 3)).map fun t ↦
        orNonMonoTerm17 (21 - (k + 7) + t)).sum) (16 * 10 ^ 6 * 17 !) : ℕ) : ℝ) /
        ((10 ^ 12 * (17 !) ^ 2 : ℕ) : ℝ) ≤
      (failureCost orNonMonoCost 0 0 * (failureTrips 20 (k + 7) 20 : ℝ) +
        orCostToGo orNonMonoCost 0 0 20 orNonMonoLaw (some 0) [2]
          (residualAfter 20 (k + 7) 20)) * (orNonMonoLaw 0).real {k + 7} := fun k hk ↦ by
    have hk9 : k < 9 := Finset.mem_range.mp hk
    have hF2_ge : ((min (24 * 123 * ((List.range (k + 3)).map fun t ↦
        orNonMonoTerm17 (21 - (k + 7) + t)).sum) (16 * 10 ^ 6 * 17 !) : ℕ) : ℝ) /
        ((10 ^ 6 * 17 ! : ℕ) : ℝ) ≤
        orCostToGo orNonMonoCost 0 0 20 orNonMonoLaw (some 0) [2]
          (residualAfter 20 (k + 7) 20) := by
      rw [show residualAfter 20 (k + 7) 20 = 20 - (k + 7) by
          rw [residualAfter_def, failureTrips_eq_zero_of_le (by omega : k + 7 ≤ 20)],
        orCostToGo_cons, hcp02, Nat.cast_min, ← min_div_div_right (by positivity)]
      refine le_min (le_trans (min_le_left _ _) (orNonMono_h2_sub_ge he9_gt hk9)) ?_
      rw [show ((16 * 10 ^ 6 * 17 ! : ℕ) : ℝ) / ((10 ^ 6 * 17 ! : ℕ) : ℝ) = 16 by
        push_cast; field_simp; norm_num]
      exact le_trans (min_le_right _ _) (le_add_of_nonneg_right
        (orProceed_nonneg orNonMonoCost le_rfl le_rfl 20 orNonMonoLaw 2 [] 20))
    have hp0_ge : ((123 * orNonMonoTerm17 (k + 7) : ℕ) : ℝ) / ((10 ^ 6 * 17 ! : ℕ) : ℝ) ≤
        (orNonMonoLaw 0).real {k + 7} := by
      rw [hlaw0, poissonMeasure_real_singleton, show ((123 * orNonMonoTerm17 (k + 7) : ℕ) : ℝ) /
          ((10 ^ 6 * 17 ! : ℕ) : ℝ) = (123 / 1000000 : ℝ) * ((orNonMonoTerm17 (k + 7) : ℝ) /
          ((17 ! : ℕ) : ℝ)) by push_cast; norm_num; ring,
        orNonMono_term17_div (k + 7) (by omega), ← mul_div_assoc]
      simp only [NNReal.coe_ofNat]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he9_gt.le (by positivity))
        (by positivity)
    have hmul := mul_le_mul hp0_ge (le_trans hF2_ge (le_add_of_nonneg_left (mul_nonneg
      (failureCost_nonneg orNonMonoCost le_rfl 0) (Nat.cast_nonneg (failureTrips 20 (k + 7) 20)))))
      (by positivity) (measureReal_nonneg (μ := orNonMonoLaw 0) (s := {k + 7}))
    refine le_trans ?_ (by simpa only [mul_comm ((orNonMonoLaw 0).real {k + 7})] using hmul)
    rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul,
      show (10 ^ 6 * 17 ! : ℕ) * (10 ^ 6 * 17 !) = 10 ^ 12 * (17 !) ^ 2 by ring]
  have h5_lt : (5 : ℝ) < (orNonMonoLB17 : ℝ) / ((10 ^ 12 * (17 !) ^ 2 : ℕ) : ℝ) := by
    rw [lt_div_iff₀ (by positivity)]
    exact_mod_cast (by decide : 5 * (10 ^ 12 * (17 !) ^ 2) < orNonMonoLB17)
  rw [orNonMonoLB17, list_range_map_sum_cast 9 _, Finset.sum_div] at h5_lt
  refine lt_of_lt_of_le h5_lt ((Finset.sum_le_sum hterm_ge).trans ?_)
  have hs := hsumm0.sum_le_tsum ((Finset.range 9).image (· + 7)) fun s _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg (failureCost_nonneg orNonMonoCost le_rfl 0) (Nat.cast_nonneg _))
      (orCostToGo_nonneg orNonMonoCost le_rfl le_rfl 20 orNonMonoLaw (some 0) [2] _))
    measureReal_nonneg
  rwa [Finset.sum_image (fun a _ b _ h ↦ by omega)] at hs

/-- Even under Parada monotonicity, the Optimal Restocking recourse cost can strictly increase
when passing from a feasible path `[0, 1, 2]` to its subsequence `[0, 2]` (Proposition 2). -/
theorem or_non_monotonic_subseq :
    IsParadaMonotone (fun i ↦ (orNonMonoRate i : ℝ)) 1 (20 : ℝ)
        (Measure.pi orNonMonoLaw) (fun i ω ↦ (ω i : ℝ)) ∧
      IsFeasiblePath (fun i ↦ (orNonMonoRate i : ℝ)) 1 (20 : ℝ) [0, 1, 2] ∧
      List.Sublist ([0, 2] : List (Fin 3)) [0, 1, 2] ∧
      IsFeasiblePath (fun i ↦ (orNonMonoRate i : ℝ)) 1 (20 : ℝ) [0, 2] ∧
      orRecourse orNonMonoCost 0 0 20 orNonMonoLaw [0, 1, 2] <
        orRecourse orNonMonoCost 0 0 20 orNonMonoLaw [0, 2] := by
  let swap02 : Fin 3 ≃ Fin 3 :=
    { toFun := ![2, 1, 0], invFun := ![2, 1, 0]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hc : ∀ u v : Option (Fin 3),
      orNonMonoCost.cost s(u.map swap02, v.map swap02) = orNonMonoCost.cost s(u, v) := by
    intro u v; simp only [orNonMonoCost_apply, Nat.cast_inj]; revert u v; decide
  have hν : ∀ i : Fin 3, orNonMonoLaw (swap02 i) = orNonMonoLaw i := fun i ↦ by
    fin_cases i <;> simp [orNonMonoLaw, orNonMonoRate, swap02]
  have hrev_eq : orOrientedRecourse orNonMonoCost 0 0 20 orNonMonoLaw [0, 2].reverse =
      orOrientedRecourse orNonMonoCost 0 0 20 orNonMonoLaw [0, 2] := by
    rw [show ([0, 2] : List (Fin 3)).reverse = ([0, 2] : List (Fin 3)).map swap02 by decide,
      orOrientedRecourse_def, orOrientedRecourse_def]
    simpa [Option.map] using orCostToGo_map_equiv swap02 orNonMonoCost 0 0 20 orNonMonoLaw hc hν
      none [0, 2] 20
  have hlt : orRecourse orNonMonoCost 0 0 20 orNonMonoLaw [0, 1, 2] <
      orRecourse orNonMonoCost 0 0 20 orNonMonoLaw [0, 2] := by
    rw [orRecourse_def, orRecourse_def, hrev_eq, min_self]
    exact lt_trans (lt_of_le_of_lt (min_le_left _ _) orNonMono_oriented_012_lt_five)
      orNonMono_oriented_02_gt_five
  refine ⟨orNonMono_isParadaMonotone, orNonMono_isFeasiblePath, by decide,
    isFeasiblePath_of_sublist (fun i ↦ NNReal.coe_nonneg _) (by simp) (by decide)
      orNonMono_isFeasiblePath, hlt⟩

/-- Existential statement of Proposition 2: even when a
VRPSD instance satisfies all standing modeling assumptions and `IsParadaMonotone`, there can exist
a feasible path `p` and a feasible subsequence `p'` of `p` with strictly larger OR recourse. -/
theorem exists_or_non_monotonic_subseq :
    ∃ (ι Ω : Type) (_ : Fintype ι) (_ : MeasurableSpace Ω)
      (c : MetricCost ι) (bF bP f : ℝ) (Q : ℕ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ν : ι → Measure ℕ) (ξ : ι → Ω → ℕ) (μ : ι → ℝ),
      0 ≤ bP ∧ bP ≤ bF ∧ 0 < Q ∧ 0 < f ∧ iIndepFun ξ P ∧
        (∀ i, HasLaw (ξ i) (ν i) P) ∧ (∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P) ∧
        (∀ i, ∫ ω, (ξ i ω : ℝ) ∂P = μ i) ∧ (∀ i, μ i ≤ f * (Q : ℝ)) ∧
        IsParadaMonotone μ f (Q : ℝ) P (fun i ω ↦ (ξ i ω : ℝ)) ∧
        ∃ p p' : List ι, IsFeasiblePath μ f (Q : ℝ) p ∧ List.Sublist p' p ∧
          IsFeasiblePath μ f (Q : ℝ) p' ∧
          orRecourse c bF bP Q ν p < orRecourse c bF bP Q ν p' := by
  let _ : ∀ i : Fin 3, IsProbabilityMeasure (orNonMonoLaw i) := fun i ↦ by
    rw [orNonMonoLaw]; infer_instance
  have hlaw : ∀ i : Fin 3,
      HasLaw (fun ω : Fin 3 → ℕ ↦ ω i) (orNonMonoLaw i) (Measure.pi orNonMonoLaw) :=
    fun i ↦ (measurePreserving_eval orNonMonoLaw i).hasLaw
  obtain ⟨hmono, hp, hsub, hp', hlt⟩ := or_non_monotonic_subseq
  exact ⟨Fin 3, Fin 3 → ℕ, inferInstance, inferInstance, orNonMonoCost, 0, 0, 1, 20,
    Measure.pi orNonMonoLaw, inferInstance, orNonMonoLaw, fun i ω ↦ ω i,
    fun i ↦ (orNonMonoRate i : ℝ), le_rfl, le_rfl, by norm_num, by norm_num,
    iIndepFun_pi (μ := orNonMonoLaw) (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id,
    hlaw, fun i ↦ (integrable_map_measure (g := fun s : ℕ ↦ (s : ℝ))
      Measurable.of_discrete.aestronglyMeasurable (hlaw i).aemeasurable).mp (by
        rw [(hlaw i).map_eq, orNonMonoLaw]; exact integrable_natCast_poissonMeasure _),
    fun i ↦ by dsimp only; rw [← TauCeti.Probability.integral_natCast_poissonMeasure
      (orNonMonoRate i), ← orNonMonoLaw, ← (hlaw i).map_eq,
      integral_map (hlaw i).aemeasurable Measurable.of_discrete.aestronglyMeasurable],
    fun i ↦ by fin_cases i <;> norm_num [orNonMonoRate], hmono,
    ([0, 1, 2] : List (Fin 3)), ([0, 2] : List (Fin 3)), hp, hsub, hp', hlt⟩

end ORNonMonotoneSubsequence

/-! ### 2. Subsequence monotonicity does not imply DTD superadditivity
(`prop:monotonicity_subsequence_not_sufficient`, Proposition 3) -/

section DTDMonotonicityNotSuperadditive

/-- 1D node coordinates for the 8-customer DTD counterexample: `1 / 2` for customers
`{0, 3, 4, 7}` and `0` for depot and `{1, 2, 5, 6}`. -/
noncomputable def dtdNonSuperPos : Option (Fin 8) → ℝ
  | some 0 | some 3 | some 4 | some 7 => 1 / 2
  | _ => 0

/-- 1D metric cost for the 8-customer DTD counterexample (`c_{0,i} = 1 / 2` for `{0, 3, 4, 7}`,
`0` otherwise, giving `c^F_i = 1` for `{0, 3, 4, 7}`). -/
noncomputable def dtdNonSuperCost : MetricCost (Fin 8) where
  cost := Sym2.lift ⟨fun u v ↦ |dtdNonSuperPos u - dtdNonSuperPos v|, fun _ _ ↦ abs_sub_comm _ _⟩
  nonneg e := by induction e using Sym2.ind with | _ u v => exact abs_nonneg _
  diag_zero u := by change |dtdNonSuperPos u - dtdNonSuperPos u| = 0; simp
  triangle u v w := by
    change |dtdNonSuperPos u - dtdNonSuperPos w| ≤
      |dtdNonSuperPos u - dtdNonSuperPos v| + |dtdNonSuperPos v - dtdNonSuperPos w|
    exact abs_sub_le _ _ _

/-- Success probability `9 / 10` for the i.i.d. Bernoulli demands of the 8-customer DTD
counterexample. -/
noncomputable def dtdNonSuperProb : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩

/-- Independent `Bern(9 / 10)` demand distributions for the 8-customer DTD counterexample. -/
noncomputable def dtdNonSuperLaw : Fin 8 → Measure ℕ :=
  fun _ ↦ bernoulliMeasure (1 : ℕ) 0 dtdNonSuperProb

/-- Expected demands `μ_i = 9 / 10` for the 8-customer DTD counterexample. -/
noncomputable def dtdNonSuperMean : Fin 8 → ℝ := fun _ ↦ (9 : ℝ) / 10

/-- Path `[0, 1, 2, 3, 4, 5, 6, 7]` is capacity-feasible under `f = 8 / 3`, `Q = 3`, since
`8 * (9 / 10) = 36 / 5 ≤ 8`. -/
theorem dtd_counterex_isFeasiblePath :
    IsFeasiblePath dtdNonSuperMean (8 / 3) 3 [0, 1, 2, 3, 4, 5, 6, 7] := by
  rw [isFeasiblePath_iff]; refine ⟨by simp, by decide, ?_⟩
  rw [show pathNodes ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) = Finset.univ by
    classical ext x; fin_cases x <;> simp]
  norm_num [dtdNonSuperMean]

private def dtdNonSuperStepWeightNat (j : ℕ) : ℕ :=
  j.choose 3 * 9 ^ 4 * 10 ^ (7 - j) + j.choose 6 * 9 ^ 7 * 10 ^ (7 - j)

private def dtdNonSuperIsExpensive (i : Fin 8) : Bool :=
  i == 0 || i == 3 || i == 4 || i == 7

private def dtdEvalBoolsNat (bs : List Bool) : ℕ :=
  ∑ j : Fin bs.length, if bs[j] then dtdNonSuperStepWeightNat j.1 else 0

private lemma dtdNonSuper_failureCost_eq (i : Fin 8) :
    failureCost dtdNonSuperCost 0 i = if dtdNonSuperIsExpensive i then 1 else 0 := by
  rw [failureCost_def]; change 0 + 2 * |dtdNonSuperPos none - dtdNonSuperPos (some i)| = _
  fin_cases i <;> norm_num [dtdNonSuperPos, dtdNonSuperIsExpensive]

private lemma dtdNonSuper_step_formula (j : ℕ) (hj : j ≤ 7) :
    (j.choose 3 : ℝ) * (9 / 10) ^ 3 * (1 / 10) ^ (j - 3) * (9 / 10) +
      (j.choose 6 : ℝ) * (9 / 10) ^ 6 * (1 / 10) ^ (j - 6) * (9 / 10) =
      (dtdNonSuperStepWeightNat j : ℝ) / (10 ^ 8 : ℝ) := by
  have hw : ∀ k : Fin 8, dtdNonSuperStepWeightNat k.1 =
      ![0, 0, 0, 65610000, 26244000, 6561000, 49141890, 33710418] k := by decide
  have hc3 : ∀ k : Fin 8, k.1.choose 3 = ![0, 0, 0, 1, 4, 10, 20, 35] k := by decide
  have hc6 : ∀ k : Fin 8, k.1.choose 6 = ![0, 0, 0, 0, 0, 0, 1, 7] k := by decide
  have h1 := hw ⟨j, by omega⟩; have h2 := hc3 ⟨j, by omega⟩; have h3 := hc6 ⟨j, by omega⟩
  interval_cases j <;> rw [h1, h2, h3] <;> norm_num

private lemma dtdNonSuper_oriented_eq (p : List (Fin 8)) (hp : p.Nodup) :
    dtdOrientedRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw)
        (fun i ω ↦ (ω i : ℝ)) p =
      (dtdEvalBoolsNat (p.map dtdNonSuperIsExpensive) : ℝ) / (10 ^ 8 : ℝ) := by
  have hlen : p.length ≤ 8 := by
    rw [← pathNodes_card_eq_length hp]; simpa using Finset.card_le_univ (pathNodes p)
  rw [dtdOrientedRecourse_def]
  have hstep : ∀ j : Fin p.length,
      (∑' l : ℕ, (Measure.pi dtdNonSuperLaw).real
        (dtdFailureEvent (3 : ℝ) (fun i ω ↦ (ω i : ℝ)) p j l)) *
          failureCost dtdNonSuperCost 0 (p[j]) =
      ((if dtdNonSuperIsExpensive (p[j]) then dtdNonSuperStepWeightNat j.1 else 0 : ℕ) : ℝ) /
        (10 ^ 8 : ℝ) := fun j ↦ by
    rw [show dtdNonSuperLaw = fun _ ↦ bernoulliMeasure (1 : ℕ) 0 dtdNonSuperProb from rfl,
      bernoulli_prod_dtdFailureSum_eq dtdNonSuperProb hp j (R := 2) (by omega),
      Finset.sum_range_succ, Finset.sum_range_one,
      bernoulliMeasure_real_apply_of_mem_of_notMem dtdNonSuperProb .of_discrete rfl (by simp),
      binomial_real_singleton, binomial_real_singleton, dtdNonSuper_failureCost_eq]
    simp only [Fin.getElem_fin, zero_add, one_mul, dtdNonSuperProb]
    by_cases hexp : dtdNonSuperIsExpensive (p[j.1])
    · simp only [hexp, ↓reduceIte]
      rw [← dtdNonSuper_step_formula j.1 (by omega)]; norm_num
    · simp [Bool.eq_false_iff.mpr hexp]
  simp_rw [hstep, ← Finset.sum_div]
  rw [show ∑ j : Fin p.length,
      ((if dtdNonSuperIsExpensive (p[j]) then dtdNonSuperStepWeightNat j.1 else 0 : ℕ) : ℝ) =
      (dtdEvalBoolsNat (p.map dtdNonSuperIsExpensive) : ℝ) by
    rw [dtdEvalBoolsNat, Nat.cast_sum, ← (finCongr (List.length_map _)).sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by simp]

private lemma dtdNonSuper_recourse_eq (p : List (Fin 8)) (hp : p.Nodup) :
    dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ)) p =
      ((min (dtdEvalBoolsNat (p.map dtdNonSuperIsExpensive))
        (dtdEvalBoolsNat (p.map dtdNonSuperIsExpensive).reverse) : ℕ) : ℝ) / (10 ^ 8 : ℝ) := by
  rw [dtdRecourse_def, dtdNonSuper_oriented_eq p hp,
    dtdNonSuper_oriented_eq p.reverse (List.nodup_reverse.mpr hp), List.map_reverse,
    min_div_div_right (by norm_num : (0 : ℝ) ≤ 10 ^ 8), Nat.cast_min]

private def dtdCanonBools (b0 b3 b4 b7 : Bool) (a b : Fin 3) : List Bool :=
  (if b0 then [true] else []) ++ List.replicate a.1 false ++ (if b3 then [true] else []) ++
    (if b4 then [true] else []) ++ List.replicate b.1 false ++ (if b7 then [true] else [])

private lemma sublist_replicate_false {n : ℕ} {l : List Bool}
    (h : List.Sublist l (List.replicate n false)) : ∃ m ≤ n, l = List.replicate m false := by
  induction n generalizing l with
  | zero => simp only [List.replicate_zero, List.sublist_nil] at h; exact ⟨0, le_rfl, h⟩
  | succ n ih =>
    rw [List.replicate_succ] at h; cases h with
    | cons _ h' => exact let ⟨m, hm, hm_eq⟩ := ih h'; ⟨m, Nat.le_succ_of_le hm, hm_eq⟩
    | cons_cons _ h' =>
      obtain ⟨m, hm, hm_eq⟩ := ih h'
      exact ⟨m + 1, Nat.succ_le_succ hm, by rw [List.replicate_succ, hm_eq]⟩

private lemma sublist_bool_eight {bs : List Bool}
    (h : List.Sublist bs [true, false, false, true, true, false, false, true]) :
    ∃ (b0 b3 b4 b7 : Bool) (a b : Fin 3), bs = dtdCanonBools b0 b3 b4 b7 a b := by
  rw [show [true, false, false, true, true, false, false, true] =
      [true] ++ ([false, false] ++ ([true] ++ ([true] ++ ([false,
        false] ++ [true])))) from rfl] at h
  rcases List.sublist_append_iff.mp h with ⟨l0, r1, rfl, hl0, hr1⟩
  rcases List.sublist_append_iff.mp hr1 with ⟨l12, r2, rfl, hl12, hr2⟩
  rcases List.sublist_append_iff.mp hr2 with ⟨l3, r3, rfl, hl3, hr3⟩
  rcases List.sublist_append_iff.mp hr3 with ⟨l4, r4, rfl, hl4, hr4⟩
  rcases List.sublist_append_iff.mp hr4 with ⟨l56, l7, rfl, hl56, hl7⟩
  have hsingle : ∀ {x : Bool} {l : List Bool}, List.Sublist l [x] →
      ∃ b : Bool, l = if b then [x] else [] := fun hl ↦ by
    cases hl with
    | cons _ hnil => rw [List.sublist_nil.mp hnil]; exact ⟨false, rfl⟩
    | cons_cons _ hnil => rw [List.sublist_nil.mp hnil]; exact ⟨true, rfl⟩
  obtain ⟨b0, rfl⟩ := hsingle hl0; obtain ⟨a, ha, rfl⟩ := sublist_replicate_false (n := 2) hl12
  obtain ⟨b3, rfl⟩ := hsingle hl3; obtain ⟨b4, rfl⟩ := hsingle hl4
  obtain ⟨b, hb, rfl⟩ := sublist_replicate_false (n := 2) hl56; obtain ⟨b7, rfl⟩ := hsingle hl7
  exact ⟨b0, b3, b4, b7, ⟨a, by omega⟩, ⟨b, by omega⟩, by simp [dtdCanonBools, List.append_assoc]⟩

private lemma dtd_canon_false_le : ∀ (x : Bool × Bool × Bool × Fin 3 × Fin 3),
    min (dtdEvalBoolsNat (dtdCanonBools false x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      (dtdEvalBoolsNat (dtdCanonBools false x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).reverse) ≤
      125564418 := by decide

private lemma dtd_canon_true_le : ∀ (x : Bool × Bool × Bool × Fin 3 × Fin 3),
    min (dtdEvalBoolsNat (dtdCanonBools true x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      (dtdEvalBoolsNat (dtdCanonBools true x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).reverse) ≤
      125564418 := by decide

private lemma dtd_full_eval_eq :
    min (dtdEvalBoolsNat ([0, 1, 2, 3, 4, 5, 6, 7].map dtdNonSuperIsExpensive))
      (dtdEvalBoolsNat ([0, 1, 2, 3, 4, 5, 6, 7].map dtdNonSuperIsExpensive).reverse) =
      125564418 := by decide

/-- The feasible path `[0, 1, 2, 3, 4, 5, 6, 7]` dominates every subsequence `p'` under
`dtdRecourse`. -/
theorem dtd_counterex_subseq_le :
    ∀ p' : List (Fin 8), List.Sublist p' [0, 1, 2, 3, 4, 5, 6, 7] →
      dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ)) p' ≤
        dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ))
          [0, 1, 2, 3, 4, 5, 6, 7] := by
  intro p' hsub
  have hnodup_full : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Nodup := by decide
  have hmap_sub : List.Sublist (p'.map dtdNonSuperIsExpensive)
      [true, false, false, true, true, false, false, true] := by
    rw [← show ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map dtdNonSuperIsExpensive =
        [true, false, false, true, true, false, false, true] by decide]
    exact hsub.map dtdNonSuperIsExpensive
  rw [dtdNonSuper_recourse_eq p' (hnodup_full.sublist hsub),
    dtdNonSuper_recourse_eq [0, 1, 2, 3, 4, 5, 6, 7] hnodup_full, dtd_full_eval_eq]
  obtain ⟨b0, b3, b4, b7, a, b, hbs⟩ := sublist_bool_eight hmap_sub
  rw [hbs]; refine div_le_div_of_nonneg_right ?_ (by positivity)
  cases b0 <;> [exact_mod_cast dtd_canon_false_le (b3, b4, b7, a, b);
    exact_mod_cast dtd_canon_true_le (b3, b4, b7, a, b)]

/-- Despite subsequence monotonicity, `[0, 1, 2, 3, 4, 5, 6, 7]` strictly violates superadditivity
with respect to `[0, 1, 2, 3]` and `[4, 5, 6, 7]`. -/
theorem dtd_counterex_not_superadditive :
    dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ))
        [0, 1, 2, 3, 4, 5, 6, 7] <
      dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ))
          [0, 1, 2, 3] +
        dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ))
          [4, 5, 6, 7] := by
  rw [dtdNonSuper_recourse_eq _ (by decide), dtdNonSuper_recourse_eq _ (by decide),
    dtdNonSuper_recourse_eq _ (by decide), dtd_full_eval_eq,
    show min (dtdEvalBoolsNat ([0, 1, 2, 3].map dtdNonSuperIsExpensive))
      (dtdEvalBoolsNat ([0, 1, 2, 3].map dtdNonSuperIsExpensive).reverse) = 65610000 by decide,
    show min (dtdEvalBoolsNat ([4, 5, 6, 7].map dtdNonSuperIsExpensive))
      (dtdEvalBoolsNat ([4, 5, 6, 7].map dtdNonSuperIsExpensive).reverse) = 65610000 by decide]
  norm_num

/-- Unified statement of Proposition 3:
path `[0, 1, 2, 3] ++ [4, 5, 6, 7]` and its subpaths `[0, 1, 2, 3]`, `[4, 5, 6, 7]` are feasible,
the full path dominates all its subsequences under `dtdRecourse`, yet superadditivity fails. -/
theorem dtd_monotonicity_subseq_not_superadditive :
    IsFeasiblePath dtdNonSuperMean (8 / 3) 3 ([0, 1, 2, 3] ++ [4, 5, 6, 7]) ∧
      IsFeasiblePath dtdNonSuperMean (8 / 3) 3 [0, 1, 2, 3] ∧
      IsFeasiblePath dtdNonSuperMean (8 / 3) 3 [4, 5, 6, 7] ∧
      (∀ p' : List (Fin 8), List.Sublist p' ([0, 1, 2, 3] ++ [4, 5, 6, 7]) →
        dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ)) p' ≤
          dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ))
            ([0, 1, 2, 3] ++ [4, 5, 6, 7])) ∧
      dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ))
          ([0, 1, 2, 3] ++ [4, 5, 6, 7]) <
        dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ))
            [0, 1, 2, 3] +
          dtdRecourse dtdNonSuperCost 0 3 (Measure.pi dtdNonSuperLaw) (fun i ω ↦ (ω i : ℝ))
            [4, 5, 6, 7] :=
  ⟨dtd_counterex_isFeasiblePath,
    isFeasiblePath_of_sublist (fun _ ↦ by norm_num [dtdNonSuperMean]) (by simp) (by decide)
      dtd_counterex_isFeasiblePath,
    isFeasiblePath_of_sublist (fun _ ↦ by norm_num [dtdNonSuperMean]) (by simp) (by decide)
      dtd_counterex_isFeasiblePath,
    dtd_counterex_subseq_le, dtd_counterex_not_superadditive⟩

end DTDMonotonicityNotSuperadditive

/-! ### 3. Section 5.3 wheel-graph E-cut separation ($n = 4, \mu = 1/2$, `fig:wheel_graphs`) -/

section ECutVanishingExample

/-- Integer edge distances for the 4-customer E-cut vs. S-cut separation instance,
where `none` is depot `0` and `0, 1, 2, 3 : Fin 4` are customers `1, 2, 3, 4`. -/
@[expose]
def ecutExampleDistNat : Option (Fin 4) → Option (Fin 4) → ℕ
  | none, none => 0
  | none, some _ | some _, none => 1
  | some i, some j => if i = j then 0 else if (j.1 + 4 - i.1) % 4 = 2 then 2 else 1

/-- Metric cost structure for the 4-customer E-cut vs. S-cut separation instance. -/
@[expose]
def ecutExampleCost : MetricCost (Fin 4) where
  cost := Sym2.lift ⟨fun u v ↦ (ecutExampleDistNat u v : ℝ), fun u v ↦ congrArg Nat.cast
    ((by decide : ∀ a b : Option (Fin 4), ecutExampleDistNat a b = ecutExampleDistNat b a) u v)⟩
  nonneg e := by induction e using Sym2.ind with | _ u v => exact Nat.cast_nonneg _
  diag_zero u := by change (ecutExampleDistNat u u : ℝ) = 0; cases u <;> simp [ecutExampleDistNat]
  triangle u v w := by
    change (ecutExampleDistNat u w : ℝ) ≤
      (ecutExampleDistNat u v : ℝ) + (ecutExampleDistNat v w : ℝ)
    exact_mod_cast (by decide : ∀ a b c : Option (Fin 4),
      ecutExampleDistNat a c ≤ ecutExampleDistNat a b + ecutExampleDistNat b c) u v w

@[simp]
private lemma ecutExampleCost_apply (u v : Option (Fin 4)) :
    ecutExampleCost.cost s(u, v) = (ecutExampleDistNat u v : ℝ) := rfl

/-- Success probability `1 / 2` for the i.i.d. Bernoulli demands of the 4-customer E-cut vs. S-cut
separation instance. -/
noncomputable def ecutExampleProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Independent `Bern(1 / 2)` demand laws for the 4-customer E-cut vs. S-cut example. -/
noncomputable def ecutExampleLaw : Fin 4 → Measure ℕ :=
  fun _ ↦ bernoulliMeasure (1 : ℕ) 0 ecutExampleProb

/-- Expected demands `μ_i = 1 / 2` for the 4-customer E-cut vs. S-cut example. -/
noncomputable def ecutExampleMean : Fin 4 → ℝ := fun _ ↦ (1 : ℝ) / 2

/-- Cycle edge set $E_{\mathrm{cycle}} = \{\{1,2\}, \{2,3\}, \{3,4\}, \{4,1\}\}$ excluding the
zero-preventive-cost diagonals `{1,3}` and `{2,4}`. -/
@[expose]
def ecutExampleCycleEdges : Finset (Sym2 (Option (Fin 4))) :=
  {s(some 0, some 1), s(some 1, some 2), s(some 2, some 3), s(some 3, some 0)}

private lemma ecutExample_failureCost (i : Fin 4) : failureCost ecutExampleCost 0 i = 2 := by
  rw [failureCost_def, ecutExampleCost_apply]; norm_num [ecutExampleDistNat]

private lemma ecutExample_orProceed_eq (v : Fin 4) (rest : List (Fin 4)) (q : ℕ) :
    orProceed ecutExampleCost 0 0 3 ecutExampleLaw v rest q =
      (1 / 2 : ℝ) * (2 * (failureTrips 3 0 q : ℝ) +
        orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some v) rest (residualAfter 3 0 q)) +
      (1 / 2 : ℝ) * (2 * (failureTrips 3 1 q : ℝ) +
        orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some v) rest (residualAfter 3 1 q)) := by
  rw [orProceed_def]
  have hzero : ∀ s : ℕ, s ∉ Finset.range 2 →
      (failureCost ecutExampleCost 0 v * (failureTrips 3 s q : ℝ) +
        orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some v) rest (residualAfter 3 s q)) *
          (ecutExampleLaw v).real {s} = 0 := fun s hs ↦ by
    have hs2 : 2 ≤ s := by have := Finset.mem_range.not.mp hs; omega
    rw [ecutExampleLaw, bernoulliMeasure_real_apply_of_notMem_of_notMem ecutExampleProb
      .of_discrete (by simp [show 1 ≠ s by omega]) (by simp [show 0 ≠ s by omega]), mul_zero]
  rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_one, ecutExampleLaw,
    bernoulliMeasure_real_apply_of_notMem_of_mem ecutExampleProb .of_discrete (by simp) rfl,
    bernoulliMeasure_real_apply_of_mem_of_notMem ecutExampleProb .of_discrete rfl (by simp),
    ecutExample_failureCost]
  norm_num [ecutExampleProb]; ring

private lemma ecutExample_orProceed_eq_zero (v : Fin 4) (rest : List (Fin 4)) :
    orProceed ecutExampleCost 0 0 3 ecutExampleLaw v rest 0 =
      1 + (orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some v) rest 0 +
        orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some v) rest 2) / 2 := by
  rw [ecutExample_orProceed_eq, residualAfter_def, residualAfter_def,
    failureTrips_eq_zero_of_le le_rfl, show failureTrips 3 1 0 = 1 by
      rw [failureTrips_of_lt (by omega : 0 < 1)]]
  ring

private lemma ecutExample_orProceed_eq_pos (v : Fin 4) (rest : List (Fin 4)) {q : ℕ} (hq1 : 1 ≤ q) :
    orProceed ecutExampleCost 0 0 3 ecutExampleLaw v rest q =
      (orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some v) rest q +
        orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some v) rest (q - 1)) / 2 := by
  rw [ecutExample_orProceed_eq, residualAfter_def, residualAfter_def,
    failureTrips_eq_zero_of_le (Nat.zero_le q), failureTrips_eq_zero_of_le hq1]; simp; ring

private lemma ecutExample_orCostToGo_zero_of_len_le :
    ∀ (p : List (Fin 4)) (prev : Option (Fin 4)) (q : ℕ), p.length ≤ q → q ≤ 3 →
      orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw prev p q = 0 := by
  intro p; induction p with
  | nil => intro _ _ _ _; simp
  | cons v rest ih =>
    intro prev q hlen hq
    have hproc : orProceed ecutExampleCost 0 0 3 ecutExampleLaw v rest q = 0 := by
      rw [ecutExample_orProceed_eq_pos v rest (by simp only [List.length_cons] at hlen; omega),
        ih (some v) q (by simp only [List.length_cons] at hlen; omega) hq,
        ih (some v) (q - 1) (by simp only [List.length_cons] at hlen; omega) (by omega)]
      norm_num
    exact le_antisymm (by rw [orCostToGo_cons, hproc]; exact min_le_left _ _)
      (orCostToGo_nonneg ecutExampleCost le_rfl le_rfl 3 ecutExampleLaw prev _ q)

private lemma ecutExample_preventiveCost_of_mem_cycle {u v : Fin 4}
    (hmem : s(some u, some v) ∈ ecutExampleCycleEdges) :
    preventiveCost ecutExampleCost 0 (some u) (some v) = 1 := by
  rw [preventiveCost_def, ecutExampleCost_apply, ecutExampleCost_apply, ecutExampleCost_apply]
  simp only [ecutExampleCycleEdges, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
    Option.some.injEq] at hmem
  rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [ecutExampleDistNat]

private lemma ecutExample_orOriented_cycle_abcd {a b c d : Fin 4}
    (hab : preventiveCost ecutExampleCost 0 (some a) (some b) = 1)
    (hbc : preventiveCost ecutExampleCost 0 (some b) (some c) = 1)
    (hcd : preventiveCost ecutExampleCost 0 (some c) (some d) = 1) :
    orOrientedRecourse ecutExampleCost 0 0 3 ecutExampleLaw [a, b, c, d] = 1 / 8 := by
  have hz := ecutExample_orCostToGo_zero_of_len_le
  have hd0 : orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some c) [d] 0 = 1 := by
    rw [orCostToGo_cons, hcd, ecutExample_orProceed_eq_zero d [],
      ecutExample_orProceed_eq_pos d [] (by omega : 1 ≤ 3)]; simp
  have hc1 : orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some b) [c, d] 1 = 1 / 2 := by
    rw [orCostToGo_cons, hbc, ecutExample_orProceed_eq_pos c [d] (by omega : 1 ≤ 1),
      ecutExample_orProceed_eq_pos c [d] (by omega : 1 ≤ 3),
      hz [d] (some c) 1 (by simp) (by omega), hd0, hz [d] (some c) 3 (by simp) le_rfl,
      hz [d] (some c) 2 (by simp) (by omega)]; norm_num
  have hb2 : orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some a) [b, c, d] 2 = 1 / 4 := by
    rw [orCostToGo_cons, hab, ecutExample_orProceed_eq_pos b [c, d] (by omega : 1 ≤ 2),
      ecutExample_orProceed_eq_pos b [c, d] (by omega : 1 ≤ 3),
      hz [c, d] (some b) 2 (by simp) (by omega), hc1, hz [c, d] (some b) 3 (by simp) le_rfl]
    norm_num
  rw [orOrientedRecourse_cons ecutExampleCost 0 le_rfl 3 ecutExampleLaw a [b, c, d],
    ecutExample_orProceed_eq_pos a [b, c, d] (by omega : 1 ≤ 3),
    hz [b, c, d] (some a) 3 (by simp) le_rfl, hb2]; norm_num

/-- Along the 4-cycle `[0, 1, 2, 3]`, the OR recourse cost is `1 / 8`. -/
theorem ecutExample_orRecourse_cycle :
    orRecourse ecutExampleCost 0 0 3 ecutExampleLaw [0, 1, 2, 3] = 1 / 8 := by
  have hmem (u v : Fin 4) := @ecutExample_preventiveCost_of_mem_cycle u v
  rw [orRecourse_def,
    ecutExample_orOriented_cycle_abcd (hmem 0 1 (by simp [ecutExampleCycleEdges]))
      (hmem 1 2 (by simp [ecutExampleCycleEdges]))
      (hmem 2 3 (by simp [ecutExampleCycleEdges])),
    show ([0, 1, 2, 3] : List (Fin 4)).reverse = [3, 2, 1, 0] from rfl,
    ecutExample_orOriented_cycle_abcd (hmem 3 2 (by simp [ecutExampleCycleEdges, Sym2.eq_swap]))
      (hmem 2 1 (by simp [ecutExampleCycleEdges, Sym2.eq_swap]))
      (hmem 1 0 (by simp [ecutExampleCycleEdges, Sym2.eq_swap])), min_self]

private lemma ecutExample_dtdRecourse_cycle_aux :
    ∀ p : List (Fin 4), p.Nodup → p.length = 4 →
      dtdOrientedRecourse ecutExampleCost 0 3 (Measure.pi ecutExampleLaw)
        (fun i ω ↦ (ω i : ℝ)) p = 1 / 8 := fun p hp hlen ↦ by
  rw [dtdOrientedRecourse_def]
  have hstep : ∀ j : Fin p.length,
      (∑' l : ℕ, (Measure.pi ecutExampleLaw).real
        (dtdFailureEvent (3 : ℝ) (fun i ω ↦ (ω i : ℝ)) p j l)) *
          failureCost ecutExampleCost 0 (p[j]) = if j.1 = 3 then (1 / 8 : ℝ) else 0 := fun j ↦ by
    have hj4 : j.1 < 4 := by have := j.isLt; omega
    rw [show ecutExampleLaw = fun _ ↦ bernoulliMeasure (1 : ℕ) 0 ecutExampleProb from rfl,
      bernoulli_prod_dtdFailureSum_eq ecutExampleProb hp j (R := 1) (by omega),
      Finset.sum_range_one, ecutExample_failureCost, binomial_real_singleton,
      bernoulliMeasure_real_apply_of_mem_of_notMem ecutExampleProb .of_discrete rfl (by simp)]
    by_cases hj3 : j.1 = 3
    · simp [hj3, ecutExampleProb]; norm_num
    · rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < (0 + 1) * 3)]; simp [hj3]
  simp_rw [hstep]
  rw [show (∑ j : Fin p.length, if j.1 = 3 then (1 / 8 : ℝ) else 0) =
      ∑ k : Fin 4, if k.1 = 3 then (1 / 8 : ℝ) else 0 by
    rw [← (finCongr hlen).sum_comp]; rfl, Fin.sum_univ_four]
  norm_num

/-- Along the 4-cycle `[0, 1, 2, 3]`, the DTD recourse cost is also `1 / 8`. -/
theorem ecutExample_dtdRecourse_cycle :
    dtdRecourse ecutExampleCost 0 3 (Measure.pi ecutExampleLaw) (fun i ω ↦ (ω i : ℝ))
      [0, 1, 2, 3] = 1 / 8 := by
  rw [dtdRecourse_def, ecutExample_dtdRecourse_cycle_aux [0, 1, 2, 3] (by decide) rfl,
    ecutExample_dtdRecourse_cycle_aux [0, 1, 2, 3].reverse (by decide) rfl, min_self]

/-- Along the diagonal-using tour `[0, 2, 1, 3]`, the OR recourse cost vanishes (`0`). -/
theorem ecutExample_orRecourse_diag :
    orRecourse ecutExampleCost 0 0 3 ecutExampleLaw [0, 2, 1, 3] = 0 := by
  have hz (a b c d : Fin 4) (hab : preventiveCost ecutExampleCost 0 (some a) (some b) = 0) :
      orOrientedRecourse ecutExampleCost 0 0 3 ecutExampleLaw [a, b, c, d] = 0 :=
    le_antisymm (by
      have hb3 := ecutExample_orCostToGo_zero_of_len_le [b, c, d] (some a) 3 (by simp) le_rfl
      have hb2 : orCostToGo ecutExampleCost 0 0 3 ecutExampleLaw (some a) [b, c, d] 2 ≤ 0 := by
        rw [orCostToGo_cons, hab, zero_add]
        exact (min_le_right _ _).trans (by
          rw [← orCostToGo_full ecutExampleCost 0 le_rfl 3 ecutExampleLaw (some a) b [c, d], hb3])
      rw [orOrientedRecourse_cons ecutExampleCost 0 le_rfl 3 ecutExampleLaw a [b, c, d],
        ecutExample_orProceed_eq_pos a [b, c, d] (by omega : 1 ≤ 3)]
      linarith) (orOrientedRecourse_nonneg _ le_rfl le_rfl 3 _ _)
  rw [orRecourse_def, hz 0 2 1 3 (by rw [preventiveCost_def]; norm_num [ecutExampleDistNat]),
    show ([0, 2, 1, 3] : List (Fin 4)).reverse = [3, 1, 2, 0] from rfl,
    hz 3 1 2 0 (by rw [preventiveCost_def]; norm_num [ecutExampleDistNat]), min_self]

private lemma ecutExample_isFeasiblePath_any {p : List (Fin 4)} (hne : p ≠ []) (hnd : p.Nodup) :
    IsFeasiblePath ecutExampleMean (4 / 3) 3 p :=
  ⟨hne, hnd, by
    have hsub : ∑ i ∈ pathNodes p, ecutExampleMean i ≤ ∑ _i : Fin 4, (1 / 2 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
        norm_num [ecutExampleMean]
    norm_num at hsub; linarith⟩

private lemma ecutExample_isPathPartition_singleton {S : Finset (Fin 4)} {p : List (Fin 4)}
    (hp : IsFeasiblePath ecutExampleMean (4 / 3) 3 p) (hnodes : pathNodes p = S) :
    IsPathPartition ecutExampleMean (4 / 3) 3 S 1 {p} :=
  ⟨Finset.card_singleton _, fun q hq ↦ by rwa [Finset.mem_singleton.mp hq],
    fun p₁ hp₁ p₂ hp₂ hne ↦ by
      rw [Finset.mem_coe, Finset.mem_singleton] at hp₁ hp₂; exact absurd (hp₁.trans hp₂.symm) hne,
    fun i ↦ by simp [← hnodes]⟩

/-- All single-vehicle S-cuts vanish under OR recourse for both `Finset.univ` and every nonempty
strict subset `S ⊂ Finset.univ`. -/
theorem ecutExample_sCut_trivial :
    minRecoursePartition (orRecourse ecutExampleCost 0 0 3 ecutExampleLaw)
        ecutExampleMean (4 / 3) 3 Finset.univ 1 = ((0 : ℝ) : WithTop ℝ) ∧
      ∀ S : Finset (Fin 4), S.Nonempty → S ⊂ Finset.univ →
        minRecoursePartition (orRecourse ecutExampleCost 0 0 3 ecutExampleLaw)
          ecutExampleMean (4 / 3) 3 S 1 = ((0 : ℝ) : WithTop ℝ) := by
  have hge_zero : ∀ S : Finset (Fin 4), (∃ π, IsPathPartition ecutExampleMean (4 / 3) 3 S 1 π) →
      ((0 : ℝ) : WithTop ℝ) ≤ minRecoursePartition (orRecourse ecutExampleCost 0 0 3 ecutExampleLaw)
        ecutExampleMean (4 / 3) 3 S 1 := fun S hne ↦ by
    rw [le_minRecoursePartition_iff hne]; exact fun π _ ↦ WithTop.coe_le_coe.mpr
      (Finset.sum_nonneg fun p _ ↦ orRecourse_nonneg ecutExampleCost le_rfl le_rfl 3 _ p)
  constructor
  · have hπ := ecutExample_isPathPartition_singleton (ecutExample_isFeasiblePath_any (by simp)
      (by decide)) (show pathNodes ([0, 2, 1, 3] : List (Fin 4)) = Finset.univ by
        classical ext x; fin_cases x <;> simp)
    exact le_antisymm ((minRecoursePartition_le_of_isPathPartition hπ).trans
      (by simp [ecutExample_orRecourse_diag])) (hge_zero Finset.univ ⟨_, hπ⟩)
  · intro S hS_ne hS_strict
    let p : List (Fin 4) := S.toList
    have hp_ne : p ≠ [] := by simpa [p, Finset.toList_eq_nil] using hS_ne.ne_empty
    have hp_len : p.length ≤ 3 := by
      have hcard : S.card < 4 := by simpa using Finset.card_lt_card hS_strict
      rw [Finset.length_toList]; omega
    have hp_or : orRecourse ecutExampleCost 0 0 3 ecutExampleLaw p = 0 := by
      rw [orRecourse_def, orOrientedRecourse_def, orOrientedRecourse_def,
        ecutExample_orCostToGo_zero_of_len_le p none 3 hp_len le_rfl,
        ecutExample_orCostToGo_zero_of_len_le p.reverse none 3 (by simpa using hp_len) le_rfl,
        min_self]
    have hπ := ecutExample_isPathPartition_singleton
      (ecutExample_isFeasiblePath_any hp_ne (Finset.nodup_toList S))
      (by classical ext i; simp [p] : pathNodes p = S)
    exact le_antisymm ((minRecoursePartition_le_of_isPathPartition hπ).trans (by simp [hp_or]))
      (hge_zero S ⟨_, hπ⟩)

/-- Restricting to the cycle edges `ecutExampleCycleEdges` yields a strictly positive E-cut lower
bound $\bar{\mathcal{L}}(E_{\mathrm{cycle}}, 1) = 1 / 8$. -/
theorem ecutExample_eCut_nontrivial :
    minRecoursePartitionEdges (orRecourse ecutExampleCost 0 0 3 ecutExampleLaw)
        ecutExampleMean (4 / 3) 3 Finset.univ ecutExampleCycleEdges 1 =
      ((1 / 8 : ℝ) : WithTop ℝ) := by
  have hedges_cyc : pathEdges ([0, 1, 2, 3] : List (Fin 4)) ⊆ ecutExampleCycleEdges := by
    classical intro e he
    rw [pathEdges_cons_cons, pathEdges_cons_cons, pathEdges_cons_cons, pathEdges_singleton] at he
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [ecutExampleCycleEdges]
  have hπ_cyc : IsPathPartition ecutExampleMean (4 / 3) 3 Finset.univ 1 {[0, 1, 2, 3]} ∧
      ∀ p ∈ ({[0, 1, 2, 3]} : Finset (List (Fin 4))), pathEdges p ⊆ ecutExampleCycleEdges :=
    ⟨ecutExample_isPathPartition_singleton (ecutExample_isFeasiblePath_any (by simp) (by decide))
      (show pathNodes ([0, 1, 2, 3] : List (Fin 4)) = Finset.univ by
        classical ext x; fin_cases x <;> simp), fun q hq ↦ by rwa [Finset.mem_singleton.mp hq]⟩
  have h_all : ∀ π : Finset (List (Fin 4)),
      IsPathPartition ecutExampleMean (4 / 3) 3 Finset.univ 1 π →
      (∀ p ∈ π, pathEdges p ⊆ ecutExampleCycleEdges) →
      ∑ p ∈ π, orRecourse ecutExampleCost 0 0 3 ecutExampleLaw p = 1 / 8 := by
    intro π hπ hE; obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hπ.1
    have hp_feas := hπ.2.1 p (Finset.mem_singleton_self p)
    have hp_E := hE p (Finset.mem_singleton_self p)
    have hp_nodes : pathNodes p = Finset.univ := by
      classical ext i; simpa [mem_pathNodes_iff] using hπ.2.2.2 i
    have hp_len : p.length = 4 := by rw [← pathNodes_card_eq_length hp_feas.2.1, hp_nodes]; simp
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hp_len
    rcases rest with _ | ⟨_, _⟩
    · have h1 : s(some a, some b) ∈ ecutExampleCycleEdges :=
        hp_E (by rw [pathEdges_cons_cons]; simp)
      have h2 : s(some b, some c) ∈ ecutExampleCycleEdges :=
        hp_E (by rw [pathEdges_cons_cons, pathEdges_cons_cons]; simp)
      have h3 : s(some c, some d) ∈ ecutExampleCycleEdges :=
        hp_E (by rw [pathEdges_cons_cons, pathEdges_cons_cons, pathEdges_cons_cons]; simp)
      have hpc := @ecutExample_preventiveCost_of_mem_cycle
      rw [Finset.sum_singleton, orRecourse_def,
        ecutExample_orOriented_cycle_abcd (hpc h1) (hpc h2) (hpc h3),
        show ([a, b, c, d] : List (Fin 4)).reverse = [d, c, b, a] from rfl,
        ecutExample_orOriented_cycle_abcd (hpc (Sym2.eq_swap ▸ h3))
          (hpc (Sym2.eq_swap ▸ h2)) (hpc (Sym2.eq_swap ▸ h1)), min_self]
    · simp at hp_len
  rw [minRecoursePartitionEdges_def]
  have hmem_lb : ∀ x ∈ (fun π ↦ ((∑ p ∈ π, orRecourse ecutExampleCost 0 0 3
        ecutExampleLaw p : ℝ) : WithTop ℝ)) ''
      {π | IsPathPartition ecutExampleMean (4 / 3) 3 Finset.univ 1 π ∧
        ∀ p ∈ π, pathEdges p ⊆ ecutExampleCycleEdges}, ((1 / 8 : ℝ) : WithTop ℝ) ≤ x := by
    rintro _ ⟨π, ⟨hπ, hE⟩, rfl⟩; dsimp only; rw [h_all π hπ hE]
  exact le_antisymm (csInf_le ⟨((1 / 8 : ℝ) : WithTop ℝ), hmem_lb⟩
      ⟨{[0, 1, 2, 3]}, hπ_cyc, by dsimp only; rw [h_all _ hπ_cyc.1 hπ_cyc.2]⟩)
    (le_csInf ⟨_, {[0, 1, 2, 3]}, hπ_cyc, rfl⟩ hmem_lb)

end ECutVanishingExample

/-! ### 4. Joint intended-domain non-vacuity witness for `prop:LB1` and `prop:LB2` (§5.5) -/

section LB1LB2Witness

/-- 1D node coordinates `pos = ![0, 3, 5, -4]` for the 3-customer joint `LB1`/`LB2` witness. -/
@[expose]
def lbWitnessPos : Option (Fin 3) → ℝ
  | none => 0
  | some 0 => 3
  | some 1 => 5
  | some 2 => -4

lemma lbWitnessPos_none : lbWitnessPos none = 0 := rfl

lemma lbWitnessPos_some_one : lbWitnessPos (some 1) = 5 := rfl

/-- 1D metric cost structure for the 3-customer joint `LB1`/`LB2` witness. -/
@[expose]
def lbWitnessCost : MetricCost (Fin 3) where
  cost := Sym2.lift ⟨fun u v ↦ |lbWitnessPos u - lbWitnessPos v|, fun _ _ ↦ abs_sub_comm _ _⟩
  nonneg e := by induction e using Sym2.ind with | _ u v => exact abs_nonneg _
  diag_zero u := by change |lbWitnessPos u - lbWitnessPos u| = 0; simp
  triangle u v w := by
    change |lbWitnessPos u - lbWitnessPos w| ≤
      |lbWitnessPos u - lbWitnessPos v| + |lbWitnessPos v - lbWitnessPos w|
    exact abs_sub_le _ _ _

/-- Integer Poisson demand means `μ = ![2, 4, 2]` with `gcd = 2`. -/
@[expose] def lbWitnessMuNat : Fin 3 → ℕ := ![2, 4, 2]

lemma lbWitnessMuNat_def : lbWitnessMuNat = ![2, 4, 2] := rfl

/-- Independent Poisson demand laws for the joint `LB1`/`LB2` witness. -/
@[expose] noncomputable def lbWitnessLaw : Fin 3 → Measure ℕ :=
  fun i ↦ poissonMeasure (lbWitnessMuNat i : ℝ≥0)

lemma lbWitnessLaw_def (i : Fin 3) :
    lbWitnessLaw i = poissonMeasure (lbWitnessMuNat i : ℝ≥0) := rfl

/-- Canonical ordering of `Finset.univ : Finset (Fin 3)`. -/
@[expose]
def lbWitnessOrd :
    Fin (Finset.univ : Finset (Fin 3)).card ≃ (Finset.univ : Finset (Fin 3)) where
  toFun i := ⟨i.cast (Fintype.card_fin 3), Finset.mem_univ _⟩
  invFun x := x.1.cast (Fintype.card_fin 3).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exceedance probability lower bound `ρ(d) := P(Po(d) > 3)` for the joint `LB1`/`LB2` witness. -/
noncomputable def lbWitnessProbBound (d : ℕ) : ℝ :=
  (poissonMeasure (d : ℝ≥0)).real {s : ℕ | 3 < s}

private lemma lbWitness_gcd_eq : (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat = 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by
    ext x; fin_cases x <;> simp
  rw [huniv, Finset.gcd_insert, Finset.gcd_insert, Finset.gcd_singleton]
  simp only [lbWitnessMuNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; decide
private lemma lbWitness_hnBar :
    Nat.floor ((2 : ℝ) * (3 : ℝ) /
      (((Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ)) = 3 := by
  rw [lbWitness_gcd_eq]; norm_num
private lemma lbWitness_hDbar :
    (∑ i ∈ (Finset.univ : Finset (Fin 3)), lbWitnessMuNat i) /
      (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat = 4 := by
  rw [Fin.sum_univ_three, lbWitness_gcd_eq]; norm_num [lbWitnessMuNat]
private lemma lbWitness_cF_ge {k : ℕ} (hk : k < 2) :
    7 ≤ minFailureCostFrom lbWitnessCost 1 Finset.univ lbWitnessOrd k := by
  have hne : (tailSet Finset.univ lbWitnessOrd k).Nonempty :=
    tailSet_nonempty lbWitnessOrd (by simp; omega)
  rw [minFailureCostFrom_def]; split_ifs
  refine (Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_
  rw [failureCost_def]; change 1 + 2 * |lbWitnessPos none - lbWitnessPos (some i)| ≥ 7
  fin_cases i <;> simp [lbWitnessPos] <;> norm_num
private lemma lbWitness_cP_ge (k : ℕ) :
    ((1 / 2 : ℝ) : WithTop ℝ) ≤
      minPreventiveCostFrom lbWitnessCost (1 / 2) Finset.univ lbWitnessOrd k := by
  rw [minPreventiveCostFrom_def, minPreventiveCostFromEdges_def]; split_ifs with h
  · refine WithTop.coe_le_coe.mpr ((Finset.le_inf'_iff _ _).mpr fun e _ ↦ ?_)
    induction e using Sym2.ind with | _ u v =>
    rw [edgePreventiveCost_mk, preventiveCost_def]
    have htri := lbWitnessCost.triangle u none v
    rw [lbWitnessCost.cost_symm u none] at htri; linarith
  · exact le_top
local instance instLBWitnessProb (i : Fin 3) : IsProbabilityMeasure (lbWitnessLaw i) := by
  rw [lbWitnessLaw]; infer_instance
private lemma lbWitness_hindep :
    iIndepFun (fun i (ω : Fin 3 → ℕ) ↦ ω i) (Measure.pi lbWitnessLaw) :=
  iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
private lemma lbWitness_hlaw (i : Fin 3) :
    HasLaw (fun ω : Fin 3 → ℕ ↦ ω i) (lbWitnessLaw i) (Measure.pi lbWitnessLaw) :=
  (measurePreserving_eval lbWitnessLaw i).hasLaw
private lemma lbWitness_hInt (i : Fin 3) :
    Integrable (fun ω : Fin 3 → ℕ ↦ (ω i : ℝ)) (Measure.pi lbWitnessLaw) :=
  (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (lbWitness_hlaw i).aemeasurable).mp (by
    rw [(lbWitness_hlaw i).map_eq, lbWitnessLaw]
    exact integrable_natCast_poissonMeasure (lbWitnessMuNat i : ℝ≥0))
private lemma dpAlloc_two_four_pos_lt_top {g : ℕ → ℕ → ℝ}
    (hg : ∀ k < 2, ∀ y : ℕ, 1 ≤ y → 0 < g k y) :
    ((0 : ℝ) : WithTop ℝ) < dpAlloc g 3 2 4 ∧ dpAlloc g 3 2 4 < ⊤ := by
  refine ⟨?_, ?_⟩ <;> rw [dpAlloc_succ]
  · refine (Finset.lt_inf'_iff _).mpr fun y hy ↦ ?_
    have hy3 : y ≤ 3 := Nat.lt_succ_iff.mp (by simpa using hy)
    rw [dpAlloc_one]; by_cases hy0 : y = 0
    · subst hy0; simp
    · simp only [show 4 - y ≤ 3 by omega, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_pos (hg 1 (by omega) y (by omega)) (hg 0 (by omega) (4 - y) (by omega))
  · refine lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_range.mpr (by omega : 1 < min 4 3 + 1))) ?_
    rw [dpAlloc_one]; simp [← WithTop.coe_add, WithTop.coe_lt_top]

/-- Valid `LB1` lower bound on the joint witness via `lb1_general_lower_bound_nat`. -/
theorem lbWitness_lb1_le :
    dpAlloc (fun k y ↦
        lbWitnessProbBound (y * (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat) *
          minRecourseActionCostFrom lbWitnessCost 1 (1 / 2) Finset.univ lbWitnessOrd k)
      (Nat.floor ((2 : ℝ) * (3 : ℝ) /
        (((Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ)))
      2 ((∑ i ∈ (Finset.univ : Finset (Fin 3)), lbWitnessMuNat i) /
        (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat) ≤
      minRecoursePartition (orRecourse lbWitnessCost 1 (1 / 2) 3 lbWitnessLaw)
        (fun i ↦ (lbWitnessMuNat i : ℝ)) 2 (3 : ℝ) Finset.univ 2 := by
  refine lb1_general_lower_bound_nat (by norm_num) (by norm_num) (by norm_num : 0 < 3)
    lbWitness_hindep lbWitness_hlaw lbWitness_hInt Finset.univ lbWitnessOrd 2 lbWitnessMuNat
    (by rw [lbWitness_gcd_eq]; norm_num) 2 lbWitnessProbBound fun S' _ _ ↦ ?_
  have hsum_law : HasLaw (fun ω : Fin 3 → ℕ ↦ ∑ i ∈ S', ω i)
      (poissonMeasure ((∑ i ∈ S', lbWitnessMuNat i : ℕ) : ℝ≥0)) (Measure.pi lbWitnessLaw) := by
    simpa [Nat.cast_sum] using lbWitness_hindep.hasLaw_sum_poissonMeasure fun i _ ↦ lbWitness_hlaw i
  rw [lbWitnessProbBound, hsum_law.measureReal_eq (p := fun s : ℕ ↦ 3 < s) .of_discrete]

/-- Valid `LB2` lower bound on the joint witness via `lb2_poisson_lower_bound_nat`. -/
theorem lbWitness_lb2_le :
    dpAlloc (fun k y ↦
        subcustomerCostToGo (minFailureCostFrom lbWitnessCost 1 Finset.univ lbWitnessOrd k)
          (minPreventiveCostFrom lbWitnessCost (1 / 2) Finset.univ lbWitnessOrd k) 3
          (((Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ≥0) y 3)
      (Nat.floor ((2 : ℝ) * (3 : ℝ) /
        (((Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ)))
      2 ((∑ i ∈ (Finset.univ : Finset (Fin 3)), lbWitnessMuNat i) /
        (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat) ≤
      minRecoursePartition (orRecourse lbWitnessCost 1 (1 / 2) 3 lbWitnessLaw)
        (fun i ↦ (lbWitnessMuNat i : ℝ)) 2 (3 : ℝ) Finset.univ 2 :=
  lb2_poisson_lower_bound_nat (by norm_num) (by norm_num) (by norm_num : 0 < 3)
    Finset.univ lbWitnessOrd 2 lbWitnessMuNat (by rw [lbWitness_gcd_eq]; norm_num)
    (fun _ _ ↦ rfl) 2

/-- Strict positivity and finiteness of the `LB2` DP lower bound on the joint witness. -/
theorem lbWitness_lb2_pos :
    let lb2 := dpAlloc (fun k y ↦
        subcustomerCostToGo (minFailureCostFrom lbWitnessCost 1 Finset.univ lbWitnessOrd k)
          (minPreventiveCostFrom lbWitnessCost (1 / 2) Finset.univ lbWitnessOrd k) 3
          (((Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ≥0) y 3)
      (Nat.floor ((2 : ℝ) * (3 : ℝ) /
        (((Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ)))
      2 ((∑ i ∈ (Finset.univ : Finset (Fin 3)), lbWitnessMuNat i) /
        (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat)
    ((0 : ℝ) : WithTop ℝ) < lb2 ∧ lb2 < ⊤ := by
  intro lb2; dsimp only [lb2]
  rw [lbWitness_hnBar, lbWitness_hDbar, lbWitness_gcd_eq, Nat.cast_ofNat]
  refine dpAlloc_two_four_pos_lt_top fun k hk y hy ↦ ?_
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0) with ⟨y', rfl⟩
  have hcF_nn := minFailureCostFrom_nonneg lbWitnessCost zero_le_one Finset.univ lbWitnessOrd k
  have hcP_coe := minPreventiveCostFrom_nonneg lbWitnessCost (by norm_num : (0 : ℝ) ≤ 1 / 2)
    Finset.univ lbWitnessOrd k
  rw [subcustomerCostToGo_full _ hcP_coe 3 (2 : ℝ≥0) y', subcustomerProceed_def]
  refine lt_of_lt_of_le (mul_pos ?_ (poissonMeasure_real_singleton_pos 4 (by norm_num)))
    ((summable_subcustomerProceed _ (by norm_num : 0 < 3) (2 : ℝ≥0) _ le_rfl).le_tsum 4
      fun s _ ↦ mul_nonneg (add_nonneg (mul_nonneg hcF_nn (Nat.cast_nonneg _))
        (subcustomerCostToGo_nonneg hcF_nn hcP_coe 3 (2 : ℝ≥0) y' _)) measureReal_nonneg)
  rw [failureTrips_of_lt (by omega : 3 < 4)]; norm_num
  linarith [lbWitness_cF_ge hk,
    subcustomerCostToGo_nonneg hcF_nn hcP_coe 3 (2 : ℝ≥0) y' (residualAfter 3 4 3)]

/-- Joint intended-domain non-vacuity witness verifying `lb1_general_lower_bound_nat` and
`lb2_poisson_lower_bound_nat` simultaneously with strictly positive finite DP bounds and finite
optimal partition recourse. -/
theorem lbWitness_lb1_and_lb2 :
    let lb1 := dpAlloc (fun k y ↦
        lbWitnessProbBound (y * (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat) *
          minRecourseActionCostFrom lbWitnessCost 1 (1 / 2) Finset.univ lbWitnessOrd k)
      (Nat.floor ((2 : ℝ) * (3 : ℝ) /
        (((Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ)))
      2 ((∑ i ∈ (Finset.univ : Finset (Fin 3)), lbWitnessMuNat i) /
        (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat)
    let lb2 := dpAlloc (fun k y ↦
        subcustomerCostToGo (minFailureCostFrom lbWitnessCost 1 Finset.univ lbWitnessOrd k)
          (minPreventiveCostFrom lbWitnessCost (1 / 2) Finset.univ lbWitnessOrd k) 3
          (((Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ≥0) y 3)
      (Nat.floor ((2 : ℝ) * (3 : ℝ) /
        (((Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat : ℕ) : ℝ)))
      2 ((∑ i ∈ (Finset.univ : Finset (Fin 3)), lbWitnessMuNat i) /
        (Finset.univ : Finset (Fin 3)).gcd lbWitnessMuNat)
    let part := minRecoursePartition (orRecourse lbWitnessCost 1 (1 / 2) 3 lbWitnessLaw)
      (fun i ↦ (lbWitnessMuNat i : ℝ)) 2 (3 : ℝ) Finset.univ 2
    lb1 ≤ part ∧ lb2 ≤ part ∧ ((0 : ℝ) : WithTop ℝ) < lb1 ∧ lb1 < ⊤ ∧
      ((0 : ℝ) : WithTop ℝ) < lb2 ∧ lb2 < ⊤ ∧ part < ⊤ := by
  intro lb1 lb2 part
  have hlb1 : ((0 : ℝ) : WithTop ℝ) < lb1 ∧ lb1 < ⊤ := by
    dsimp only [lb1]; rw [lbWitness_hnBar, lbWitness_hDbar, lbWitness_gcd_eq]
    refine dpAlloc_two_four_pos_lt_top fun k hk y hy ↦ ?_
    have hcR_ge : (1 / 2 : ℝ) ≤
        minRecourseActionCostFrom lbWitnessCost 1 (1 / 2) Finset.univ lbWitnessOrd k := by
      rw [minRecourseActionCostFrom_def, minRecourseActionCostFromEdges_def,
        ← minPreventiveCostFrom_def]
      cases hcp : minPreventiveCostFrom lbWitnessCost (1 / 2) Finset.univ lbWitnessOrd k
      · linarith [lbWitness_cF_ge hk]
      · exact le_min (by linarith [lbWitness_cF_ge hk])
          (WithTop.coe_le_coe.mp (hcp ▸ lbWitness_cP_ge k))
    have hreal_le : (poissonMeasure ((y * 2 : ℕ) : ℝ≥0)).real {4} ≤
        (poissonMeasure ((y * 2 : ℕ) : ℝ≥0)).real {s : ℕ | 3 < s} :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Set.singleton_subset_iff.mpr (by norm_num : (4 : ℕ) ∈ {s : ℕ | 3 < s})))
    exact mul_pos (lt_of_lt_of_le (poissonMeasure_real_singleton_pos 4
      (by exact_mod_cast (by omega : 0 < y * 2))) hreal_le) (by linarith)
  have hπ : IsPathPartition (fun i ↦ (lbWitnessMuNat i : ℝ)) 2 (3 : ℝ) Finset.univ 2
      {[0, 2], [1]} := by
    refine ⟨by simp, fun q hq ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_, fun i ↦ by fin_cases i <;> simp⟩
    · rcases Finset.mem_insert.mp hq with rfl | hq1
      · refine ⟨by simp, by decide, ?_⟩
        rw [show pathNodes ([0, 2] : List (Fin 3)) = {0, 2} by
            classical ext x; fin_cases x <;> simp,
          Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [lbWitnessMuNat]
      · rw [Finset.mem_singleton.mp hq1]
        exact ⟨by simp, by decide, by
          rw [pathNodes_singleton, Finset.sum_singleton]; norm_num [lbWitnessMuNat]⟩
    · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
        first | exact absurd rfl hne | (classical simp [pathNodes_cons])
  exact ⟨lbWitness_lb1_le, lbWitness_lb2_le, hlb1.1, hlb1.2, lbWitness_lb2_pos.1,
    lbWitness_lb2_pos.2,
    lt_of_le_of_lt (minRecoursePartition_le_of_isPathPartition hπ) (WithTop.coe_lt_top _)⟩

end LB1LB2Witness

attribute [nolint defsWithUnderscore] orNonMonoDistNat orNonMonoCost orNonMonoRate
  orNonMonoLaw dtdNonSuperPos dtdNonSuperCost dtdNonSuperProb dtdNonSuperLaw dtdNonSuperMean
  ecutExampleDistNat ecutExampleCost ecutExampleProb ecutExampleLaw ecutExampleMean
  ecutExampleCycleEdges lbWitnessPos lbWitnessCost lbWitnessMuNat lbWitnessLaw lbWitnessOrd
  lbWitnessProbBound

end Papers.arxiv_2508_05877
