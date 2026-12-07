module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2503_02627.PoissonSummation

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Moments and Non-Zero Lattice Tail Bounds for Perturbed Lattices

Formalization of the second half of Section 6 of Gabriel Mastrilli,
*Asymptotic fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`: finiteness of moments of all orders for unscaled and scaled linear
statistics (Lemma 6.3) and rapid decay of the dilated non-zero lattice
Fourier-convolution tail (Lemma 6.4).
-/

public section

namespace Papers.arxiv_2503_02627

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 5. Moments of All Orders (Lemma 6.3) -/

private theorem integrable_and_integral_finset_sum {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Finset ι) (φ : ι → Ω → ℝ) (hφ : ∀ i ∈ S, Integrable (φ i) P) :
    Integrable (fun ω ↦ ∑ i ∈ S, φ i ω) P ∧
      ∫ ω, (∑ i ∈ S, φ i ω) ∂P = ∑ i ∈ S, ∫ ω, φ i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h1 := ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have h0 := hφ i (Finset.mem_insert_self i S)
    simp_rw [Finset.sum_insert hi]
    exact ⟨h0.add h1.1, (integral_add h0 h1.1).trans (by rw [h1.2])⟩

private theorem finite_sum_pow_moment_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (k : ℕ) :
    ∃ M ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin d)) (F : Finset (Fin d → ℤ)),
      ∫ ω, (∑ x ∈ F, |f (intLatticeVec x + ξ x ω + u)|) ^ k ∂P ≤ M := by
  classical
  rcases (isSmoothLocalized_iff.mp (isSmoothLocalized_schwartz f)).2.2 with ⟨C, hC0, hdecay⟩
  rcases uniform_tsum_inv_one_add_norm_pow_two_mul (d := d) with ⟨B, _, hB⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ (1 + ‖v‖ ^ (2 * d))⁻¹
  have hg0 : ∀ v, 0 ≤ g v := fun _ ↦ inv_nonneg.mpr (by positivity)
  have hg1 : ∀ v, g v ≤ 1 := fun _ ↦ inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hg_cont : Continuous g := Continuous.inv₀ (by fun_prop) fun v ↦ by positivity
  have hξ_meas : ∀ x, AEMeasurable (ξ x) P := fun x ↦ (hξ_id x).aemeasurable_fst
  refine ⟨C ^ k * ((k ^ k : ℝ) * Real.exp B), by positivity, fun u F ↦ ?_⟩
  let a : (Fin d → ℤ) → ℝ := fun x ↦ ∫ ω, g (intLatticeVec x + ξ 0 ω + u) ∂P
  have ha0 : ∀ x, 0 ≤ a x := fun _ ↦ integral_nonneg fun _ ↦ hg0 _
  have hsum_a : ∑ x ∈ F, a x ≤ B := by
    have hint_g : ∀ x, Integrable (fun ω ↦ g (intLatticeVec x + ξ 0 ω + u)) P := fun x ↦
      Integrable.of_bound (hg_cont.aestronglyMeasurable.comp_aemeasurable
        (((hξ_meas 0).const_add (intLatticeVec x)).add_const u)) 1
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hg0 _)]; exact hg1 _)
    obtain ⟨hint_sum, heq_sum⟩ := integrable_and_integral_finset_sum F
      (fun x ω ↦ g (intLatticeVec x + ξ 0 ω + u)) fun x _ ↦ hint_g x
    rw [← heq_sum]
    calc ∫ ω, ∑ x ∈ F, g (intLatticeVec x + ξ 0 ω + u) ∂P
        ≤ ∫ _ω, B ∂P := integral_mono hint_sum (integrable_const _) fun ω ↦ by
            have heq : ∀ x, g (intLatticeVec x + ξ 0 ω + u) =
                (1 + ‖intLatticeVec x + (ξ 0 ω + u)‖ ^ (2 * d))⁻¹ := fun x ↦ by
              dsimp only [g]; rw [add_assoc]
            simp_rw [heq]
            exact ((hB (ξ 0 ω + u)).1.sum_le_tsum F
              (fun _ _ ↦ inv_nonneg.mpr (by positivity))).trans (hB (ξ 0 ω + u)).2
      _ = B := by simp
  have hpt_C : ∀ ω, (∑ x ∈ F, |f (intLatticeVec x + ξ x ω + u)|) ^ k ≤
      C ^ k * (∑ x ∈ F, g (intLatticeVec x + ξ x ω + u)) ^ k := fun ω ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      ((Finset.sum_le_sum fun x _ ↦ hdecay _).trans_eq (Finset.mul_sum _ _ _).symm) k
  have hasm_rhs : AEStronglyMeasurable
      (fun ω ↦ ∑ x ∈ F, g (intLatticeVec x + ξ x ω + u)) P := by
    convert Finset.aestronglyMeasurable_sum F fun x _ ↦
      hg_cont.aestronglyMeasurable.comp_aemeasurable
        (((hξ_meas x).const_add (intLatticeVec x)).add_const u) using 1
    ext ω; simp
  have hint_rhs : Integrable (fun ω ↦ (∑ x ∈ F, g (intLatticeVec x + ξ x ω + u)) ^ k) P :=
    Integrable.of_bound (hasm_rhs.pow k) ((F.card : ℝ) ^ k)
      (Eventually.of_forall fun ω ↦ by
        change ‖(∑ x ∈ F, g (intLatticeVec x + ξ x ω + u)) ^ k‖ ≤ (F.card : ℝ) ^ k
        rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ hg0 _) _)]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hg0 _)
          ((Finset.sum_le_sum fun x _ ↦ hg1 _).trans_eq (by simp)) k)
  have hasm_lhs : AEStronglyMeasurable
      (fun ω ↦ ∑ x ∈ F, |f (intLatticeVec x + ξ x ω + u)|) P := by
    convert Finset.aestronglyMeasurable_sum F fun x _ ↦
      (f.continuous.norm).aestronglyMeasurable.comp_aemeasurable
        (((hξ_meas x).const_add (intLatticeVec x)).add_const u) using 1
    ext ω; simp
  have h1 : ∫ ω, (∑ x ∈ F, |f (intLatticeVec x + ξ x ω + u)|) ^ k ∂P ≤
      C ^ k * ∫ ω, (∑ x ∈ F, g (intLatticeVec x + ξ x ω + u)) ^ k ∂P :=
    (integral_mono ((hint_rhs.const_mul (C ^ k)).mono' (hasm_lhs.pow k)
      (Eventually.of_forall fun ω ↦ by
        change ‖(∑ x ∈ F, |f (intLatticeVec x + ξ x ω + u)|) ^ k‖ ≤
          C ^ k * (∑ x ∈ F, g (intLatticeVec x + ξ x ω + u)) ^ k
        rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)]
        exact hpt_C ω)) (hint_rhs.const_mul (C ^ k)) hpt_C).trans_eq (integral_const_mul _ _)
  let K : Finset (Finset (Fin d → ℤ)) := F.powerset.filter fun S ↦ S.card ≤ k
  have hexp : ∀ ω, (∑ x ∈ F, g (intLatticeVec x + ξ x ω + u)) ^ k ≤
      ∑ p : Fin k → F, ∏ x ∈ Finset.univ.image (fun i ↦ (p i).1),
        g (intLatticeVec x + ξ x ω + u) := by
    intro ω
    rw [← Finset.sum_coe_sort F (fun x ↦ g (intLatticeVec x + ξ x ω + u)), Fintype.sum_pow]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun i : Fin k ↦ (p i).1)
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦
        Finset.mem_image_of_mem (fun j : Fin k ↦ (p j).1) (Finset.mem_univ i))
      (fun i ↦ g (intLatticeVec (p i).1 + ξ (p i).1 ω + u))]
    refine Finset.prod_le_prod₀
      (s := Finset.univ.image fun i : Fin k ↦ (p i).1)
      (f := fun x ↦ ∏ i ∈ Finset.univ with (p i).1 = x, g (intLatticeVec (p i).1 + ξ (p i).1 ω + u))
      (g := fun x ↦ g (intLatticeVec x + ξ x ω + u))
      (fun x _ ↦ Finset.prod_nonneg fun i _ ↦ hg0 _)
      fun x hx ↦ ?_
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx
    calc ∏ i ∈ Finset.univ with (p i).1 = (p i₀).1, g (intLatticeVec (p i).1 + ξ (p i).1 ω + u)
        = g (intLatticeVec (p i₀).1 + ξ (p i₀).1 ω + u) ^
            (Finset.univ.filter fun i : Fin k ↦ (p i).1 = (p i₀).1).card := by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ ≤ g (intLatticeVec (p i₀).1 + ξ (p i₀).1 ω + u) ^ 1 :=
          pow_le_pow_of_le_one (hg0 _) (hg1 _) (Finset.one_le_card.mpr
            ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩)
      _ = g (intLatticeVec (p i₀).1 + ξ (p i₀).1 ω + u) := pow_one _
  have hint_prod : ∀ S : Finset (Fin d → ℤ),
      Integrable (fun ω ↦ ∏ x ∈ S, g (intLatticeVec x + ξ x ω + u)) P := fun S ↦ by
    have hasm_prod : AEStronglyMeasurable
        (fun ω ↦ ∏ x ∈ S, g (intLatticeVec x + ξ x ω + u)) P := by
      convert Finset.aestronglyMeasurable_prod S fun x _ ↦
        hg_cont.aestronglyMeasurable.comp_aemeasurable
          (((hξ_meas x).const_add (intLatticeVec x)).add_const u) using 1
      ext ω; simp
    exact Integrable.of_bound hasm_prod 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun x _ ↦ hg0 (intLatticeVec x + ξ x ω + u))]
      exact Finset.prod_le_one₀ (s := S) (f := fun x ↦ g (intLatticeVec x + ξ x ω + u))
        (fun x _ ↦ hg0 _) (fun x _ ↦ hg1 _))
  have hprod_eq : ∀ S : Finset (Fin d → ℤ),
      ∫ ω, ∏ x ∈ S, g (intLatticeVec x + ξ x ω + u) ∂P = ∏ x ∈ S, a x := fun S ↦ by
    have hind : iIndepFun (fun (x : S) ω ↦ g (intLatticeVec x.1 + ξ x.1 ω + u)) P :=
      (hξ_indep.precomp Subtype.val_injective).comp
        (fun x : S ↦ fun v ↦ g (intLatticeVec x.1 + v + u)) fun x ↦
          (hg_cont.comp ((continuous_add_const u).comp
            (continuous_const_add (intLatticeVec x.1)))).measurable
    have heq_coe : (fun ω ↦ ∏ x ∈ S, g (intLatticeVec x + ξ x ω + u)) =
        fun ω ↦ ∏ x : S, g (intLatticeVec x.1 + ξ x.1 ω + u) :=
      funext fun ω ↦ (Finset.prod_coe_sort S fun x ↦ g (intLatticeVec x + ξ x ω + u)).symm
    rw [heq_coe, hind.integral_fun_prod_eq_prod_integral (fun x ↦
      hg_cont.aestronglyMeasurable.comp_aemeasurable
        (((hξ_meas x.1).const_add (intLatticeVec x.1)).add_const u)),
      ← Finset.prod_coe_sort S a]
    exact Finset.prod_congr rfl fun x _ ↦
      ((hξ_id x.1).comp (hg_cont.comp ((continuous_add_const u).comp
        (continuous_const_add (intLatticeVec x.1)))).measurable).integral_eq
  obtain ⟨hint_univ, heq_univ⟩ := integrable_and_integral_finset_sum
    (Finset.univ : Finset (Fin k → F))
    (fun p ω ↦ ∏ x ∈ Finset.univ.image (fun i ↦ (p i).1), g (intLatticeVec x + ξ x ω + u))
    fun p _ ↦ hint_prod _
  have h2 : ∫ ω, (∑ x ∈ F, g (intLatticeVec x + ξ x ω + u)) ^ k ∂P ≤ (k ^ k : ℝ) * Real.exp B := by
    calc ∫ ω, (∑ x ∈ F, g (intLatticeVec x + ξ x ω + u)) ^ k ∂P
        ≤ ∫ ω, ∑ p : Fin k → F, ∏ x ∈ Finset.univ.image (fun i ↦ (p i).1),
            g (intLatticeVec x + ξ x ω + u) ∂P := integral_mono hint_rhs hint_univ hexp
      _ = ∑ p : Fin k → F, ∏ x ∈ Finset.univ.image (fun i ↦ (p i).1), a x := by
          rw [heq_univ]; exact Finset.sum_congr rfl fun p _ ↦ hprod_eq _
      _ ≤ (k ^ k : ℝ) * ∑ S ∈ K, ∏ x ∈ S, a x := by
          have hmemK : ∀ p : Fin k → F, Finset.univ.image (fun i ↦ (p i).1) ∈ K := fun p ↦
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun _ hx ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (p i).2,
              Finset.card_image_le.trans_eq (Fintype.card_fin k)⟩
          have hfib : (∑ p : Fin k → F, ∏ x ∈ Finset.univ.image (fun i ↦ (p i).1), a x) =
              ∑ S ∈ K, ((Finset.univ.filter fun p : Fin k → F ↦
                Finset.univ.image (fun i ↦ (p i).1) = S).card : ℝ) * ∏ x ∈ S, a x := by
            have heq_ite : ∀ p : Fin k → F, (∏ x ∈ Finset.univ.image (fun i ↦ (p i).1), a x) =
                ∑ S ∈ K, if Finset.univ.image (fun i ↦ (p i).1) = S then ∏ x ∈ S, a x else 0 :=
              fun p ↦ by simp [hmemK p]
            simp_rw [heq_ite]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hfib, Finset.mul_sum]
          refine Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right ?_
            (Finset.prod_nonneg fun _ _ ↦ ha0 _)
          let P_set := Finset.univ.filter fun p : Fin k → F ↦
            Finset.univ.image (fun i ↦ (p i).1) = S
          let emb : P_set → (Fin k → S) := fun p i ↦ ⟨(p.1 i).1, by
            let p0 : Fin k → F := p.1
            have hpS : Finset.univ.image (fun j : Fin k ↦ (p0 j).1) = S :=
              (Finset.mem_filter.mp p.2).2
            exact hpS ▸ Finset.mem_image_of_mem (fun j : Fin k ↦ (p0 j).1) (Finset.mem_univ i)⟩
          have hinj_emb : Function.Injective emb := by
            intro p q h
            apply Subtype.ext
            apply funext; intro i
            have hi := Subtype.ext_iff.mp (congrFun h i)
            exact Subtype.ext hi
          have hinj : P_set.card ≤ S.card ^ k := by
            have hcard := Fintype.card_le_of_injective emb hinj_emb
            rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
          exact_mod_cast hinj.trans (Nat.pow_le_pow_left (Finset.mem_filter.mp hS).2 k)
      _ ≤ (k ^ k : ℝ) * ∑ S ∈ F.powerset, ∏ x ∈ S, a x :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ha0 _) (pow_nonneg (Nat.cast_nonneg k) k)
      _ = (k ^ k : ℝ) * ∏ x ∈ F, (1 + a x) := by rw [Finset.prod_one_add]
      _ ≤ (k ^ k : ℝ) * Real.exp (∑ x ∈ F, a x) := by
          gcongr; exact Real.prod_one_add_le_exp_sum F ha0
      _ ≤ (k ^ k : ℝ) * Real.exp B := by gcongr
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hC0 k))

private theorem integrable_finset_sum_abs_shifted {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)} (hξ_meas : ∀ x, AEMeasurable (ξ x) P)
    (F : Finset (Fin d → ℤ)) (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ (∑ x ∈ F, |f (intLatticeVec x + ξ x ω + u)|) ^ m) P := by
  rcases (isSmoothLocalized_iff.mp (isSmoothLocalized_schwartz f)).2.2 with ⟨C, _, hdecay⟩
  have hasm_det : AEStronglyMeasurable
      (fun ω ↦ ∑ x ∈ F, |f (intLatticeVec x + ξ x ω + u)|) P := by
    convert Finset.aestronglyMeasurable_sum F fun x _ ↦
      (f.continuous.norm).aestronglyMeasurable.comp_aemeasurable
        (((hξ_meas x).const_add (intLatticeVec x)).add_const u) using 1
    ext ω; simp
  refine Integrable.of_bound (hasm_det.pow m) ((F.card : ℝ) ^ m * C ^ m)
    (Eventually.of_forall fun ω ↦ ?_)
  change ‖(∑ x ∈ F, |f (intLatticeVec x + ξ x ω + u)|) ^ m‖ ≤ (F.card : ℝ) ^ m * C ^ m
  rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)]
  calc (∑ x ∈ F, |f (intLatticeVec x + ξ x ω + u)|) ^ m
      ≤ (∑ _x ∈ F, C) ^ m := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_le_sum fun x _ ↦ (hdecay _).trans
          (mul_le_of_le_one_right (by positivity)
            (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))))) m
    _ = (F.card : ℝ) ^ m * C ^ m := by simp [mul_pow]

private theorem summable_ae_and_integrable_pow_of_finset_bound {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (k : ℕ)
    (Z : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (hZ_meas : ∀ x, AEMeasurable (Z x) P)
    (hZ_bound : ∀ m : ℕ, ∃ M ≥ 0, ∀ F : Finset (Fin d → ℤ),
      (∫⁻ ω, ENNReal.ofReal ((∑ x ∈ F, |f (Z x ω)|) ^ m) ∂P) ≤ ENNReal.ofReal M) :
    (∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ |f (Z x ω)|) ∧
      Integrable (fun ω ↦ (∑' x : Fin d → ℤ, |f (Z x ω)|) ^ k) P := by
  have htsum_toReal : ∀ g : (Fin d → ℤ) → ℝ, (∀ x, 0 ≤ g x) →
      (∑' x, ENNReal.ofReal (g x)).toReal = ∑' x, g x := fun g hg ↦ by
    by_cases hsum : Summable g
    · rw [← ENNReal.ofReal_tsum_of_nonneg hg hsum, ENNReal.toReal_ofReal (tsum_nonneg hg)]
    · rw [tsum_eq_zero_of_not_summable hsum]
      have htop : ∑' x, ENNReal.ofReal (g x) = ⊤ := by
        by_contra hne
        exact hsum ((ENNReal.summable_toReal hne).congr fun x ↦ ENNReal.toReal_ofReal (hg x))
      rw [htop]; simp
  let S_enn : Ω → ℝ≥0∞ := fun ω ↦ ∑' x : Fin d → ℤ, ENNReal.ofReal |f (Z x ω)|
  have hS_meas : AEMeasurable S_enn P := AEMeasurable.tsum fun x ↦
    (f.continuous.norm.measurable.ennreal_ofReal).comp_aemeasurable (hZ_meas x)
  rcases hZ_bound 1 with ⟨M₁, _, hM₁⟩
  have hS_fin : ∫⁻ ω, S_enn ω ∂P < ⊤ := by
    have hsup : S_enn = fun ω ↦ ⨆ F : Finset (Fin d → ℤ), ∑ x ∈ F, ENNReal.ofReal |f (Z x ω)| :=
      funext fun _ ↦ tsum_eq_iSup_sum
    rw [hsup, lintegral_iSup_directed
      (f := fun (F : Finset (Fin d → ℤ)) (ω : Ω) ↦ ∑ x ∈ F, ENNReal.ofReal |f (Z x ω)|)
      (fun F ↦ by
        convert Finset.aemeasurable_sum F fun x _ ↦
          (f.continuous.norm.measurable.ennreal_ofReal).comp_aemeasurable (hZ_meas x) using 1
        ext ω; simp)
      (fun F₁ F₂ ↦ ⟨F₁ ∪ F₂, fun _ ↦ Finset.sum_le_sum_of_subset Finset.subset_union_left,
        fun _ ↦ Finset.sum_le_sum_of_subset Finset.subset_union_right⟩)]
    refine lt_of_le_of_lt (iSup_le fun F ↦ ?_) (ENNReal.ofReal_lt_top (r := M₁))
    have hcongr : (fun ω ↦ ∑ x ∈ F, ENNReal.ofReal |f (Z x ω)|) =
        fun ω ↦ ENNReal.ofReal ((∑ x ∈ F, |f (Z x ω)|) ^ 1) := by
      ext ω; rw [pow_one, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    rw [hcongr]; exact hM₁ F
  refine ⟨(ae_lt_top' hS_meas hS_fin.ne).mono fun _ hω ↦
    (ENNReal.summable_toReal hω.ne).congr fun x ↦ ENNReal.toReal_ofReal (abs_nonneg _), ?_⟩
  have heq_toReal : (fun ω ↦ (∑' x : Fin d → ℤ, |f (Z x ω)|) ^ k) =
      fun ω ↦ (S_enn ω).toReal ^ k := by
    ext ω; dsimp only [S_enn]; rw [htsum_toReal _ fun _ ↦ abs_nonneg _]
  rw [heq_toReal]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine ⟨(hS_meas.ennreal_toReal.pow_const k).aestronglyMeasurable, ?_⟩
    rcases hZ_bound k with ⟨Mk, _, hMk⟩
    have hsup_k : (fun ω ↦ S_enn ω ^ k) =
        fun ω ↦ ⨆ F : Finset (Fin d → ℤ), (∑ x ∈ F, ENNReal.ofReal |f (Z x ω)|) ^ k := by
      ext ω; dsimp only [S_enn]; rw [tsum_eq_iSup_sum, ENNReal.iSup_pow_of_ne_zero hk.ne']
    have hlint_k : ∫⁻ ω, S_enn ω ^ k ∂P < ⊤ := by
      rw [hsup_k, lintegral_iSup_directed
        (f := fun (F : Finset (Fin d → ℤ)) (ω : Ω) ↦ (∑ x ∈ F, ENNReal.ofReal |f (Z x ω)|) ^ k)
        (fun F ↦ by
          convert (Finset.aemeasurable_sum F fun x _ ↦
            (f.continuous.norm.measurable.ennreal_ofReal).comp_aemeasurable
              (hZ_meas x)).pow_const k using 1
          ext ω; simp)
        (fun F₁ F₂ ↦ ⟨F₁ ∪ F₂,
          fun _ ↦ pow_le_pow_left' (Finset.sum_le_sum_of_subset Finset.subset_union_left) k,
          fun _ ↦ pow_le_pow_left' (Finset.sum_le_sum_of_subset Finset.subset_union_right) k⟩)]
      refine lt_of_le_of_lt (iSup_le fun F ↦ ?_) (ENNReal.ofReal_lt_top (r := Mk))
      have hcongr : (fun ω ↦ (∑ x ∈ F, ENNReal.ofReal |f (Z x ω)|) ^ k) =
          fun ω ↦ ENNReal.ofReal ((∑ x ∈ F, |f (Z x ω)|) ^ k) := by
        ext ω
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
          ← ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      rw [hcongr]; exact hMk F
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hlint_k
    generalize hy : S_enn ω = y
    rw [Real.eNorm_eq_ofReal (pow_nonneg ENNReal.toReal_nonneg _),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← hy]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le k

/-- Finiteness of moments of all orders for unscaled non-stationary perturbed lattice sums
(non-stationary half of Lemma 6.3). -/
theorem lemma_moment_nonStat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) (k : ℕ) :
    (∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ |f (intLatticeVec x + ξ x ω)|) ∧
      Integrable (fun ω ↦ (∑' x : Fin d → ℤ, |f (intLatticeVec x + ξ x ω)|) ^ k) P := by
  have hξ_meas : ∀ x, AEMeasurable (ξ x) P := fun x ↦ (hξ_id x).aemeasurable_fst
  refine summable_ae_and_integrable_pow_of_finset_bound f k
    (fun x ω ↦ intLatticeVec x + ξ x ω)
    (fun x ↦ (hξ_meas x).const_add (intLatticeVec x)) fun m ↦ ?_
  rcases finite_sum_pow_moment_bound hξ_indep hξ_id f m with ⟨M, hM0, hM⟩
  refine ⟨M, hM0, fun F ↦ ?_⟩
  have heq : (∫⁻ ω, ENNReal.ofReal ((∑ x ∈ F, |f (intLatticeVec x + ξ x ω)|) ^ m) ∂P) =
      ∫⁻ ω, ENNReal.ofReal ((∑ x ∈ F, |f (intLatticeVec x + ξ x ω + 0)|) ^ m) ∂P := by simp
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_finset_sum_abs_shifted f hξ_meas F m 0)
    (Eventually.of_forall fun _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (hM 0 F)

/-- Finiteness of moments of all orders for unscaled perturbed lattice sums (Lemma 6.3). -/
theorem lemma_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : HasLaw U (uniformUnitCubeMeasure d) P)
    (hU_indep : U ⟂ᵢ[P] fun ω x ↦ ξ x ω) (k : ℕ) :
    (∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ |f (intLatticeVec x + ξ x ω)|) ∧
      (∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ |f (intLatticeVec x + ξ x ω + U ω)|) ∧
      Integrable (fun ω ↦ (∑' x : Fin d → ℤ, |f (intLatticeVec x + ξ x ω)|) ^ k) P ∧
      Integrable (fun ω ↦ (∑' x : Fin d → ℤ, |f (intLatticeVec x + ξ x ω + U ω)|) ^ k) P := by
  have h1 := lemma_moment_nonStat f hξ_indep hξ_id k
  have hξ_meas : ∀ x, AEMeasurable (ξ x) P := fun x ↦ (hξ_id x).aemeasurable_fst
  let Ξ : Ω → ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) := fun ω x ↦ ξ x ω
  have hΞ_law : HasLaw Ξ (P.map Ξ) P := ⟨aemeasurable_pi_iff.2 hξ_meas, rfl⟩
  have hpair : HasLaw (fun ω ↦ (U ω, Ξ ω)) ((uniformUnitCubeMeasure d).prod (P.map Ξ)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hU hΞ_law).mp hU_indep
  have h2 := summable_ae_and_integrable_pow_of_finset_bound f k
    (fun x ω ↦ intLatticeVec x + ξ x ω + U ω)
    (fun x ↦ ((hξ_meas x).const_add (intLatticeVec x)).add hU.aemeasurable) fun m ↦ by
      rcases finite_sum_pow_moment_bound hξ_indep hξ_id f m with ⟨M, hM0, hM⟩
      refine ⟨M, hM0, fun F ↦ ?_⟩
      let H : EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
        fun p ↦ ENNReal.ofReal ((∑ x ∈ F, |f (intLatticeVec x + p.2 x + p.1)|) ^ m)
      have hH_meas : Measurable H := by fun_prop
      change (∫⁻ ω, H (U ω, Ξ ω) ∂P) ≤ ENNReal.ofReal M
      rw [hpair.lintegral_comp hH_meas.aemeasurable, lintegral_prod _ hH_meas.aemeasurable]
      calc ∫⁻ u, ∫⁻ η, H (u, η) ∂(P.map Ξ) ∂(uniformUnitCubeMeasure d)
          ≤ ∫⁻ _u, ENNReal.ofReal M ∂(uniformUnitCubeMeasure d) := lintegral_mono
            (g := fun _ ↦ ENNReal.ofReal M) fun u ↦ by
              dsimp only [H]
              have hcomp := hΞ_law.lintegral_comp
                (f := fun η : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) ↦
                  ENNReal.ofReal ((∑ x ∈ F, |f (intLatticeVec x + η x + u)|) ^ m))
                (by fun_prop : Measurable fun η : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) ↦
                  ENNReal.ofReal ((∑ x ∈ F, |f (intLatticeVec x + η x + u)|) ^ m)).aemeasurable
              rw [← hcomp, ← ofReal_integral_eq_lintegral_ofReal
                (integrable_finset_sum_abs_shifted f hξ_meas F m u)
                (Eventually.of_forall fun _ ↦
                  pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)]
              exact ENNReal.ofReal_le_ofReal (hM u F)
        _ = ENNReal.ofReal M := by simp
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

private theorem aestronglyMeasurable_tsum_of_ae_summable {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} {g : ι → Ω → ℝ}
    (hg_meas : ∀ x, AEStronglyMeasurable (g x) P)
    (hg_sum : ∀ᵐ ω ∂P, Summable fun x ↦ g x ω) :
    AEStronglyMeasurable (fun ω ↦ ∑' x, g x ω) P := by
  refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset ι))
    (fun F ↦ Finset.aestronglyMeasurable_sum F fun x _ ↦ hg_meas x) ?_
  simp_rw [Finset.sum_apply]; filter_upwards [hg_sum] with ω hω; exact hω.hasSum

private theorem norm_tsum_pow_le_tsum_abs_pow {ι : Type*} {s : ι → ℝ}
    (hs : Summable fun x ↦ |s x|) (k : ℕ) :
    ‖(∑' x, s x) ^ k‖ ≤ (∑' x, |s x|) ^ k := by
  have hnorm_sum : Summable fun x ↦ ‖s x‖ := hs.congr fun x ↦ (Real.norm_eq_abs (s x)).symm
  have hle : |∑' x, s x| ≤ ∑' x, |s x| := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans_eq
      (tsum_congr fun x ↦ Real.norm_eq_abs (s x))
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hle k

private theorem lemma_moment_dilate_nonStat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ f (r⁻¹ • (intLatticeVec x + ξ x ω))) ∧
      Integrable (fun ω ↦ (∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + ξ x ω))) ^ k) P := by
  rcases lemma_moment_nonStat (dilateSchwartz f hr.ne') hξ_indep hξ_id k with ⟨h0_ae, h0_int⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f (r⁻¹ • z)
  have hg_eq : ∀ z, dilateSchwartz f hr.ne' z = g z := fun z ↦ dilateSchwartz_apply f hr.ne' z
  have h0_abs : ∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ |g (intLatticeVec x + ξ x ω)| :=
    h0_ae.mono fun _ hω ↦ hω.congr fun x ↦ congrArg abs (hg_eq _)
  have h0_sum : ∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ g (intLatticeVec x + ξ x ω) :=
    h0_abs.mono fun _ hω ↦ hω.of_abs
  have h0_int' : Integrable (fun ω ↦ (∑' x : Fin d → ℤ, |g (intLatticeVec x + ξ x ω)|) ^ k) P :=
    h0_int.congr (Eventually.of_forall fun ω ↦
      congrArg (· ^ k) (tsum_congr fun _ ↦ congrArg abs (hg_eq _)))
  have hg_cont : Continuous g := f.continuous.comp (continuous_const_smul r⁻¹)
  have hasm0 : AEStronglyMeasurable (fun ω ↦ ∑' x : Fin d → ℤ, g (intLatticeVec x + ξ x ω)) P :=
    aestronglyMeasurable_tsum_of_ae_summable
      (fun x ↦ hg_cont.aestronglyMeasurable.comp_aemeasurable
        (((hξ_id x).aemeasurable_fst).const_add (intLatticeVec x))) h0_sum
  exact ⟨h0_sum,
    h0_int'.mono' (hasm0.pow k) (h0_abs.mono fun _ hω ↦ norm_tsum_pow_le_tsum_abs_pow hω k)⟩

private theorem lemma_moment_dilate_stat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hU : HasLaw U (uniformUnitCubeMeasure d) P)
    (hU_indep : U ⟂ᵢ[P] fun ω x ↦ ξ x ω) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ f (r⁻¹ • (intLatticeVec x + U ω + ξ x ω))) ∧
      Integrable (fun ω ↦ (∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + U ω + ξ x ω))) ^ k) P := by
  rcases lemma_moment (dilateSchwartz f hr.ne') hξ_indep hξ_id hU hU_indep k with
    ⟨_, h1_ae, _, h1_int⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f (r⁻¹ • z)
  have hg_eq : ∀ z, dilateSchwartz f hr.ne' z = g z := fun z ↦ dilateSchwartz_apply f hr.ne' z
  have h1_abs : ∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ |g (intLatticeVec x + U ω + ξ x ω)| :=
    h1_ae.mono fun _ hω ↦ hω.congr fun x ↦
      congrArg abs ((hg_eq _).trans (congrArg g (add_right_comm _ _ _)))
  have h1_sum : ∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ g (intLatticeVec x + U ω + ξ x ω) :=
    h1_abs.mono fun _ hω ↦ hω.of_abs
  have h1_int' : Integrable
      (fun ω ↦ (∑' x : Fin d → ℤ, |g (intLatticeVec x + U ω + ξ x ω)|) ^ k) P :=
    h1_int.congr (Eventually.of_forall fun ω ↦
      congrArg (· ^ k) (tsum_congr fun _ ↦
        congrArg abs ((hg_eq _).trans (congrArg g (add_right_comm _ _ _)))))
  have hg_cont : Continuous g := f.continuous.comp (continuous_const_smul r⁻¹)
  have hasm1 : AEStronglyMeasurable
      (fun ω ↦ ∑' x : Fin d → ℤ, g (intLatticeVec x + U ω + ξ x ω)) P :=
    aestronglyMeasurable_tsum_of_ae_summable
      (fun x ↦ hg_cont.aestronglyMeasurable.comp_aemeasurable
        ((hU.aemeasurable.const_add (intLatticeVec x)).add (hξ_id x).aemeasurable_fst)) h1_sum
  exact ⟨h1_sum,
    h1_int'.mono' (hasm1.pow k) (h1_abs.mono fun _ hω ↦ norm_tsum_pow_le_tsum_abs_pow hω k)⟩

/-- Almost-sure summability of $T_r^0$ for every scale $r > 0$. -/
theorem summable_ae_nonStatLinearStat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ f (r⁻¹ • (intLatticeVec x + ξ x ω)) :=
  (lemma_moment_dilate_nonStat f hξ_indep hξ_id hr 1).1

/-- Almost-sure summability of $T_r^1$ for every scale $r > 0$. -/
theorem summable_ae_statLinearStat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hU : HasLaw U (uniformUnitCubeMeasure d) P)
    (hU_indep : U ⟂ᵢ[P] fun ω x ↦ ξ x ω) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ f (r⁻¹ • (intLatticeVec x + U ω + ξ x ω)) :=
  (lemma_moment_dilate_stat f hξ_indep hξ_id hU hU_indep hr 1).1

/-- Integrability of $(T_r^0)^k$ for all $k \in \mathbb{N}$ and $r > 0$ (Lemma 6.3). -/
theorem integrable_pow_nonStatLinearStat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable (fun ω ↦ nonStatLinearStat f ξ r ω ^ k) P := by
  simpa only [nonStatLinearStat_def] using
    (lemma_moment_dilate_nonStat f hξ_indep hξ_id hr k).2

/-- Integrability of $(T_r^1)^k$ for all $k \in \mathbb{N}$ and $r > 0$ (Lemma 6.3). -/
theorem integrable_pow_statLinearStat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hU : HasLaw U (uniformUnitCubeMeasure d) P)
    (hU_indep : U ⟂ᵢ[P] fun ω x ↦ ξ x ω) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable (fun ω ↦ statLinearStat f ξ U r ω ^ k) P := by
  simpa only [statLinearStat_def] using
    (lemma_moment_dilate_stat f hξ_indep hξ_id hU hU_indep hr k).2

/-! ### 6. Dilated Non-Zero Lattice Tail Bound (Lemma 6.4) -/

private noncomputable def iteratedConvReal {d : ℕ} :
    (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, _, _ => 0
  | 1, h, x => h 0 x
  | n + 2, h, x =>
      MeasureTheory.convolution (h (Fin.last (n + 1))) (iteratedConvReal (n + 1) (Fin.init h))
        (ContinuousLinearMap.mul ℝ ℝ) volume x

private theorem norm_iteratedConv_le {d : ℕ} :
    ∀ (m : ℕ) (g : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℂ)
      (h : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i y, ‖g i y‖ ≤ h i y) →
      (∀ i, Continuous (h i) ∧ Integrable (h i) volume ∧ ∃ B, ∀ y, h i y ≤ B) →
      ∀ z, ‖iteratedConv (m + 1) g z‖ ≤ iteratedConvReal (m + 1) h z := by
  have hinit_props : ∀ (k : ℕ) (h' : Fin (k + 1) → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i y, 0 ≤ h' i y) →
      (∀ i, Continuous (h' i) ∧ Integrable (h' i) volume ∧ ∃ B, ∀ y, h' i y ≤ B) →
      Continuous (iteratedConvReal (k + 1) h') ∧
        Integrable (iteratedConvReal (k + 1) h') volume := by
    intro k; induction k with
    | zero => intro h' _ hh'; exact ⟨(hh' 0).1, (hh' 0).2.1⟩
    | succ k ihk =>
      intro h' hh0' hh'; obtain ⟨B, hB⟩ := (hh' (Fin.last (k + 1))).2.2
      have hih := ihk (Fin.init h') (fun j y ↦ hh0' j.castSucc y) (fun j ↦ hh' j.castSucc)
      have hbdd : BddAbove (range fun y ↦ ‖h' (Fin.last (k + 1)) y‖) := ⟨max B 0, by
        rintro _ ⟨y, rfl⟩; dsimp only; rw [Real.norm_of_nonneg (hh0' _ y)]
        exact (hB y).trans (le_max_left B 0)⟩
      exact ⟨BddAbove.continuous_convolution_left_of_integrable
          (L := ContinuousLinearMap.mul ℝ ℝ) hbdd (hh' (Fin.last (k + 1))).1 hih.2,
        Integrable.integrable_convolution
          (L := ContinuousLinearMap.mul ℝ ℝ) (hh' (Fin.last (k + 1))).2.1 hih.2⟩
  intro m; induction m with
  | zero => intro g h hle _ z; rw [iteratedConv_one]; exact hle 0 z
  | succ m ih =>
    intro g h hle hh z
    rw [iteratedConv_succ_succ]; dsimp only [iteratedConvReal]
    rw [MeasureTheory.convolution_mul, MeasureTheory.convolution_mul]
    have hh0 : ∀ i y, 0 ≤ h i y := fun i y ↦ (norm_nonneg _).trans (hle i y)
    have hih := hinit_props m (Fin.init h) (fun j ↦ hh0 j.castSucc) (fun j ↦ hh j.castSucc)
    obtain ⟨B, hB⟩ := (hh (Fin.last (m + 1))).2.2
    have hnonneg : ∀ t, 0 ≤ h (Fin.last (m + 1)) t *
        iteratedConvReal (m + 1) (Fin.init h) (z - t) := fun t ↦
      mul_nonneg (hh0 _ t) ((norm_nonneg _).trans
        (ih (Fin.init g) (Fin.init h) (fun j y ↦ hle j.castSucc y) (fun j ↦ hh j.castSucc) (z - t)))
    have hint_r : Integrable (fun t ↦ h (Fin.last (m + 1)) t *
        iteratedConvReal (m + 1) (Fin.init h) (z - t)) volume :=
      ((hih.2.comp_sub_left z).const_mul (max B 0)).mono'
        ((hh (Fin.last (m + 1))).1.aestronglyMeasurable.mul
          (hih.1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hnonneg t)]
          exact mul_le_mul_of_nonneg_right ((hB t).trans (le_max_left B 0))
            ((norm_nonneg _).trans (ih (Fin.init g) (Fin.init h) (fun j y ↦ hle j.castSucc y)
              (fun j ↦ hh j.castSucc) (z - t))))
    by_cases hint_l : Integrable (fun t ↦ g (Fin.last (m + 1)) t *
        iteratedConv (m + 1) (Fin.init g) (z - t)) volume
    · refine (norm_integral_le_integral_norm _).trans (integral_mono hint_l.norm hint_r fun t ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hle _ t) (ih (Fin.init g) (Fin.init h) (fun j y ↦ hle j.castSucc y)
        (fun j ↦ hh j.castSucc) (z - t)) (norm_nonneg _) (hh0 _ t)
    · rw [integral_undef hint_l, norm_zero]; exact integral_nonneg hnonneg

private theorem iteratedConvReal_dilate {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ∀ (m : ℕ) (h : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)),
      iteratedConvReal (m + 1) (fun i y ↦ r ^ d * h i (r • y)) z =
        r ^ d * iteratedConvReal (m + 1) h (r • z) := by
  intro m; induction m with
  | zero => intro h z; rfl
  | succ m ih =>
    intro h z; dsimp only [iteratedConvReal]
    rw [MeasureTheory.convolution_mul, MeasureTheory.convolution_mul]
    simp only [Fin.init_def]
    have hsub : ∀ t, iteratedConvReal (m + 1) (fun j y ↦ r ^ d * h j.castSucc (r • y)) (z - t) =
        r ^ d * iteratedConvReal (m + 1) (fun j ↦ h j.castSucc) (r • z - r • t) := fun t ↦ by
      rw [← smul_sub]; exact ih (fun j ↦ h j.castSucc) (z - t)
    simp_rw [hsub]
    have hcov := Measure.integral_comp_smul_of_nonneg
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        h (Fin.last (m + 1)) u * iteratedConvReal (m + 1) (fun j ↦ h j.castSucc) (r • z - u))
      r (μ := volume) (hR := hr.le)
    rw [finrank_euclideanSpace, Fintype.card_fin] at hcov
    have hlin : (∫ t, (r ^ d * h (Fin.last (m + 1)) (r • t)) *
        (r ^ d * iteratedConvReal (m + 1) (fun j ↦ h j.castSucc) (r • z - r • t))) =
        r ^ d * (r ^ d * ∫ t, h (Fin.last (m + 1)) (r • t) *
          iteratedConvReal (m + 1) (fun j ↦ h j.castSucc) (r • z - r • t)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hlin, hcov, smul_eq_mul]
    have hcancel : r ^ d * (r ^ d * ((r ^ d)⁻¹ *
        ∫ x, h (Fin.last (m + 1)) x *
          iteratedConvReal (m + 1) (fun j ↦ h j.castSucc) (r • z - x))) =
        r ^ d * ∫ t, h (Fin.last (m + 1)) t *
          iteratedConvReal (m + 1) (fun j ↦ h j.castSucc) (r • z - t) := by
      rw [← mul_assoc (r ^ d) (r ^ d)⁻¹, mul_inv_cancel₀ (pow_ne_zero d hr.ne'), one_mul]
    exact hcancel

private theorem iteratedConvReal_decay {d : ℕ} (K : ℕ) :
    ∀ (m : ℕ) (h : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i, Continuous (h i) ∧ (∀ w, 0 ≤ h i w) ∧ Integrable (h i) volume ∧
        ∃ C ≥ 0, ∀ w, (1 + ‖w‖) ^ K * h i w ≤ C) →
      Continuous (iteratedConvReal (m + 1) h) ∧
        (∀ w, 0 ≤ iteratedConvReal (m + 1) h w) ∧
        Integrable (iteratedConvReal (m + 1) h) volume ∧
        ∃ C ≥ 0, ∀ w, (1 + ‖w‖) ^ K * iteratedConvReal (m + 1) h w ≤ C := by
  intro m; induction m with
  | zero => intro h hh; exact hh 0
  | succ m ih =>
    intro h hh
    have hlast := hh (Fin.last (m + 1))
    have hinit := ih (Fin.init h) (fun j ↦ hh j.castSucc)
    rcases hlast.2.2.2 with ⟨C_l, hCl0, hCl⟩
    rcases hinit.2.2.2 with ⟨C_i, hCi0, hCi⟩
    have hbdd_l : BddAbove (range fun w ↦ ‖h (Fin.last (m + 1)) w‖) := by
      refine ⟨C_l, ?_⟩; rintro _ ⟨w, rfl⟩; dsimp only
      rw [Real.norm_of_nonneg (hlast.2.1 w)]
      exact (le_mul_of_one_le_left (hlast.2.1 w) (one_le_pow₀ (by linarith [norm_nonneg w]))).trans
        (hCl w)
    have hnonneg : ∀ w, 0 ≤ iteratedConvReal (m + 2) h w := fun w ↦ by
      dsimp only [iteratedConvReal]; rw [MeasureTheory.convolution_mul]
      exact integral_nonneg fun t ↦ mul_nonneg (hlast.2.1 t) (hinit.2.1 (w - t))
    refine ⟨BddAbove.continuous_convolution_left_of_integrable
        (L := ContinuousLinearMap.mul ℝ ℝ) hbdd_l hlast.1 hinit.2.2.1,
      hnonneg, Integrable.integrable_convolution
        (L := ContinuousLinearMap.mul ℝ ℝ) hlast.2.2.1 hinit.2.2.1,
      2 ^ K * (C_l * (∫ u, iteratedConvReal (m + 1) (Fin.init h) u) +
        C_i * (∫ t, h (Fin.last (m + 1)) t)),
      mul_nonneg (pow_nonneg zero_le_two K)
        (add_nonneg (mul_nonneg hCl0 (integral_nonneg (μ := volume) hinit.2.1))
          (mul_nonneg hCi0 (integral_nonneg (μ := volume) hlast.2.1))), fun w ↦ ?_⟩
    dsimp only [iteratedConvReal]; rw [MeasureTheory.convolution_mul, ← integral_const_mul]
    have hdom : Integrable (fun t ↦ 2 ^ K * (C_l * iteratedConvReal (m + 1) (Fin.init h) (w - t) +
        C_i * h (Fin.last (m + 1)) t)) volume :=
      ((hinit.2.2.1.comp_sub_left w).const_mul C_l |>.add (hlast.2.2.1.const_mul C_i)).const_mul _
    have hint_prod : Integrable (fun t ↦ h (Fin.last (m + 1)) t *
        iteratedConvReal (m + 1) (Fin.init h) (w - t)) volume :=
      ((hinit.2.2.1.comp_sub_left w).const_mul C_l).mono'
        (hlast.1.aestronglyMeasurable.mul
          (hinit.1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hlast.2.1 t) (hinit.2.1 (w - t)))]
          exact mul_le_mul_of_nonneg_right
            ((le_mul_of_one_le_left (hlast.2.1 t) (one_le_pow₀ (by linarith [norm_nonneg t]))).trans
              (hCl t)) (hinit.2.1 (w - t)))
    have hpt : ∀ t, (1 + ‖w‖) ^ K * (h (Fin.last (m + 1)) t *
        iteratedConvReal (m + 1) (Fin.init h) (w - t)) ≤
        2 ^ K * (C_l * iteratedConvReal (m + 1) (Fin.init h) (w - t) +
          C_i * h (Fin.last (m + 1)) t) := by
      intro t
      have htri : 1 + ‖w‖ ≤ 2 * max (1 + ‖t‖) (1 + ‖w - t‖) := by
        have hw : ‖w‖ ≤ ‖t‖ + ‖w - t‖ := by simpa using norm_add_le t (w - t)
        rcases le_total (1 + ‖t‖) (1 + ‖w - t‖) with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
      have hpow : (1 + ‖w‖) ^ K ≤ 2 ^ K * ((1 + ‖t‖) ^ K + (1 + ‖w - t‖) ^ K) := by
        calc (1 + ‖w‖) ^ K ≤ (2 * max (1 + ‖t‖) (1 + ‖w - t‖)) ^ K :=
              pow_le_pow_left₀ (by positivity) htri K
          _ = 2 ^ K * max (1 + ‖t‖) (1 + ‖w - t‖) ^ K := mul_pow _ _ K
          _ ≤ 2 ^ K * ((1 + ‖t‖) ^ K + (1 + ‖w - t‖) ^ K) := by
              gcongr; rcases le_total (1 + ‖t‖) (1 + ‖w - t‖) with hle | hle
              · rw [max_eq_right hle]; linarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖t‖) K]
              · rw [max_eq_left hle]; linarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖w - t‖) K]
      calc (1 + ‖w‖) ^ K * (h (Fin.last (m + 1)) t * iteratedConvReal (m + 1) (Fin.init h) (w - t))
          ≤ 2 ^ K * ((1 + ‖t‖) ^ K + (1 + ‖w - t‖) ^ K) *
              (h (Fin.last (m + 1)) t * iteratedConvReal (m + 1) (Fin.init h) (w - t)) := by
            gcongr; exact mul_nonneg (hlast.2.1 t) (hinit.2.1 (w - t))
        _ = 2 ^ K * (((1 + ‖t‖) ^ K * h (Fin.last (m + 1)) t) *
              iteratedConvReal (m + 1) (Fin.init h) (w - t) +
              ((1 + ‖w - t‖) ^ K * iteratedConvReal (m + 1) (Fin.init h) (w - t)) *
              h (Fin.last (m + 1)) t) := by ring
        _ ≤ 2 ^ K * (C_l * iteratedConvReal (m + 1) (Fin.init h) (w - t) +
              C_i * h (Fin.last (m + 1)) t) := by
            gcongr
            · exact hinit.2.1 (w - t)
            · exact hCl t
            · exact hlast.2.1 t
            · exact hCi (w - t)
    calc ∫ t, (1 + ‖w‖) ^ K * (h (Fin.last (m + 1)) t *
          iteratedConvReal (m + 1) (Fin.init h) (w - t))
        ≤ ∫ t, 2 ^ K * (C_l * iteratedConvReal (m + 1) (Fin.init h) (w - t) +
            C_i * h (Fin.last (m + 1)) t) := integral_mono (hint_prod.const_mul _) hdom hpt
      _ = 2 ^ K * (C_l * (∫ u, iteratedConvReal (m + 1) (Fin.init h) u) +
            C_i * (∫ t, h (Fin.last (m + 1)) t)) := by
          rw [integral_const_mul, integral_add ((hinit.2.2.1.comp_sub_left w).const_mul C_l)
            (hlast.2.2.1.const_mul C_i), integral_const_mul, integral_const_mul,
            integral_sub_left_eq_self (iteratedConvReal (m + 1) (Fin.init h)) volume w]

/-- General dilated non-zero lattice tail bound (Lemma 6.4). -/
theorem lemma_tail_of_norm_le_one {d n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ {r : ℝ} (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin d) → ℂ}
      (_hφ : ∀ y, ‖φ y‖ ≤ 1),
      Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦
        ‖iteratedConv n (fun i y ↦
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) * φ y)
          (intLatticeVec x.1)‖) ∧
      (∑' x : {x : Fin d → ℤ // x ≠ 0},
        ‖iteratedConv n (fun i y ↦
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) * φ y)
          (intLatticeVec x.1)‖) ≤ C * r ^ (-β) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let K : ℕ := ⌈(d : ℝ) + β⌉₊
  have hK : (d : ℝ) + β ≤ K := Nat.le_ceil _
  let F_sch : Fin (m + 1) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun i ↦ SchwartzMap.fourierTransformCLM ℂ (toComplexSchwartz (f i))
  let h : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℝ := fun i w ↦ ‖F_sch i w‖
  have hh_eq : ∀ i w, h i w = ‖fourierPaperReal (f i) w‖ := fun i w ↦ by
    dsimp only [h, F_sch]
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, norm_fourierPaperReal]
    have hcoe : (toComplexSchwartz (f i) : EuclideanSpace ℝ (Fin d) → ℂ) = fun x ↦ (f i x : ℂ) :=
      funext fun x ↦ toComplexSchwartz_apply (f i) x
    rw [hcoe]
  have hh_props : ∀ i, Continuous (h i) ∧ (∀ w, 0 ≤ h i w) ∧ Integrable (h i) volume ∧
      ∃ C ≥ 0, ∀ w, (1 + ‖w‖) ^ K * h i w ≤ C := by
    intro i
    let S0K := SchwartzMap.seminorm ℝ 0 0 (F_sch i) + SchwartzMap.seminorm ℝ K 0 (F_sch i)
    refine ⟨(F_sch i).continuous.norm, fun _ ↦ norm_nonneg _, (F_sch i).integrable.norm,
      2 ^ K * S0K, by positivity, fun w ↦ ?_⟩
    have h0 : h i w ≤ SchwartzMap.seminorm ℝ 0 0 (F_sch i) := by
      simpa [h] using SchwartzMap.le_seminorm ℝ 0 0 (F_sch i) w
    have hKw : ‖w‖ ^ K * h i w ≤ SchwartzMap.seminorm ℝ K 0 (F_sch i) := by
      simpa [h] using SchwartzMap.le_seminorm ℝ K 0 (F_sch i) w
    rcases le_total ‖w‖ 1 with hw | hw
    · calc (1 + ‖w‖) ^ K * h i w ≤ 2 ^ K * SchwartzMap.seminorm ℝ 0 0 (F_sch i) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) K) h0 (norm_nonneg _)
              (by positivity)
        _ ≤ 2 ^ K * S0K := by
            dsimp only [S0K]; gcongr
            linarith [apply_nonneg (SchwartzMap.seminorm ℝ K 0) (F_sch i)]
    · have h1 : (1 + ‖w‖) ^ K ≤ 2 ^ K * ‖w‖ ^ K := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) K
      calc (1 + ‖w‖) ^ K * h i w ≤ (2 ^ K * ‖w‖ ^ K) * h i w :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = 2 ^ K * (‖w‖ ^ K * h i w) := by ring
        _ ≤ 2 ^ K * SchwartzMap.seminorm ℝ K 0 (F_sch i) := by gcongr
        _ ≤ 2 ^ K * S0K := by
            dsimp only [S0K]; gcongr
            linarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 0) (F_sch i)]
  rcases iteratedConvReal_decay K m h hh_props with ⟨_, _, _, C_conv, hC_conv0, hconv_decay⟩
  have hsum_nz : Summable fun x : {x : Fin d → ℤ // x ≠ 0} ↦
      ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) :=
    (summable_norm_intLatticeVec_rpow (by linarith : -((d : ℝ) + β) < -(d : ℝ))).subtype _
  refine ⟨C_conv * ∑' x : {x : Fin d → ℤ // x ≠ 0}, ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)),
    mul_nonneg hC_conv0 (tsum_nonneg fun _ ↦ by positivity), fun {r} hr {φ} hφ ↦ ?_⟩
  have hdil_bound : ∀ i y,
      ‖starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) * φ y‖ ≤
        r ^ d * h i (r • y) := by
    intro i y
    rw [norm_mul, RCLike.norm_conj, norm_fourierPaperReal]
    have hcov := TauCeti.fourier_comp_smul (fun z ↦ (f i z : ℂ)) r⁻¹ y
    rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, abs_inv,
      abs_of_pos (pow_pos hr d), inv_inv, inv_inv] at hcov
    have heq_dil : (fun x : EuclideanSpace ℝ (Fin d) ↦ (dilateSchwartz (f i) hr.ne' x : ℂ)) =
        fun x ↦ (f i (r⁻¹ • x) : ℂ) :=
      funext fun x ↦ congrArg Complex.ofReal (dilateSchwartz_apply (f i) hr.ne' x)
    rw [heq_dil, hcov, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le d), ← norm_fourierPaperReal,
      ← hh_eq i (r • y)]
    exact mul_le_of_le_one_right (by positivity) (hφ y)
  have hterm_le : ∀ x : {x : Fin d → ℤ // x ≠ 0},
      ‖iteratedConv (m + 1) (fun i y ↦
        starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) * φ y)
        (intLatticeVec x.1)‖ ≤
      C_conv * r ^ (-β) * ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) := by
    intro x
    have hx_pos : 0 < ‖intLatticeVec x.1‖ :=
      lt_of_lt_of_le (norm_pos_iff.2 x.2) (norm_pi_int_le_intLatticeVec x.1)
    have hr_pos : 0 < r * ‖intLatticeVec x.1‖ := mul_pos hr hx_pos
    calc ‖iteratedConv (m + 1) (fun i y ↦
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) * φ y)
          (intLatticeVec x.1)‖
        ≤ iteratedConvReal (m + 1) (fun i y ↦ r ^ d * h i (r • y)) (intLatticeVec x.1) :=
          norm_iteratedConv_le m _ _ hdil_bound (fun i ↦ by
            obtain ⟨Ci, hCi0, hCi⟩ := (hh_props i).2.2.2
            exact ⟨continuous_const.mul ((hh_props i).1.comp (continuous_const_smul r)),
              ((hh_props i).2.2.1.comp_smul hr.ne').const_mul _,
              ⟨r ^ d * Ci, fun y ↦ mul_le_mul_of_nonneg_left
                ((le_mul_of_one_le_left ((hh_props i).2.1 (r • y))
                  (one_le_pow₀ (by linarith [norm_nonneg (r • y)]))).trans (hCi _))
                (by positivity)⟩⟩) _
      _ = r ^ d * iteratedConvReal (m + 1) h (r • intLatticeVec x.1) :=
          iteratedConvReal_dilate hr m h (intLatticeVec x.1)
      _ ≤ r ^ d * (C_conv * ((1 + ‖r • intLatticeVec x.1‖) ^ K)⁻¹) := by
          gcongr
          rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
          exact hconv_decay (r • intLatticeVec x.1)
      _ ≤ r ^ d * (C_conv * ((r * ‖intLatticeVec x.1‖) ^ (-((d : ℝ) + β)))) := by
          gcongr
          have hnorm_smul : ‖r • intLatticeVec x.1‖ = r * ‖intLatticeVec x.1‖ := by
            rw [norm_smul, Real.norm_of_nonneg hr.le]
          rw [hnorm_smul, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
          calc (1 + r * ‖intLatticeVec x.1‖) ^ (-(K : ℝ))
              ≤ (1 + r * ‖intLatticeVec x.1‖) ^ (-((d : ℝ) + β)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ ≤ (r * ‖intLatticeVec x.1‖) ^ (-((d : ℝ) + β)) :=
                Real.rpow_le_rpow_of_nonpos hr_pos (by linarith) (by linarith)
      _ = C_conv * r ^ (-β) * ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) := by
          rw [Real.mul_rpow hr.le hx_pos.le, ← Real.rpow_natCast r d]
          have hpow_r : r ^ (d : ℝ) * r ^ (-((d : ℝ) + β)) = r ^ (-β) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          calc r ^ (d : ℝ) *
                (C_conv * (r ^ (-((d : ℝ) + β)) * ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β))))
              = C_conv * (r ^ (d : ℝ) * r ^ (-((d : ℝ) + β))) *
                  ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) := by ring
            _ = C_conv * r ^ (-β) * ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) := by rw [hpow_r]
  have hsum_lhs : Summable fun x : {x : Fin d → ℤ // x ≠ 0} ↦
      ‖iteratedConv (m + 1) (fun i y ↦
        starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) * φ y)
        (intLatticeVec x.1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hsum_nz.mul_left (C_conv * r ^ (-β)))
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' x : {x : Fin d → ℤ // x ≠ 0},
        ‖iteratedConv (m + 1) (fun i y ↦
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) * φ y)
          (intLatticeVec x.1)‖
      ≤ ∑' x : {x : Fin d → ℤ // x ≠ 0},
          (C_conv * r ^ (-β)) * ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) :=
        hsum_lhs.tsum_le_tsum hterm_le (hsum_nz.mul_left (C_conv * r ^ (-β)))
    _ = (C_conv * ∑' x : {x : Fin d → ℤ // x ≠ 0},
          ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β))) * r ^ (-β) := by
        rw [tsum_mul_left]; ring

/-- Dilated non-zero lattice tail bound for any perturbation characteristic function
(Lemma 6.4). -/
theorem lemma_tail {d n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (X : Ω → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r),
      Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦
        ‖iteratedConv n (fun i y ↦
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) *
            perturbationCharFun X P y) (intLatticeVec x.1)‖) ∧
      (∑' x : {x : Fin d → ℤ // x ≠ 0},
        ‖iteratedConv n (fun i y ↦
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) *
            perturbationCharFun X P y) (intLatticeVec x.1)‖) ≤ C * r ^ (-β) := by
  rcases lemma_tail_of_norm_le_one hn f hβ with ⟨C, hC0, hC⟩
  exact ⟨C, hC0, fun {Ω} _ {P} _ X {r} hr ↦ hC hr fun y ↦ norm_perturbationCharFun_le X P y⟩

end Papers.arxiv_2503_02627
