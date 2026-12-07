module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Hicham Zoubeir,
   "Almost sure linear independence of absolutely continuous Hilbert space-valued random vectors
   with respect to a special class of Hilbert space probability measures", arXiv:2502.18908
   (dated 2025-10-05), https://arxiv.org/abs/2502.18908.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2502_18908.AffineNegligibility
import Papers.arxiv_2502_18908.GramDeterminant
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Almost Sure Linear Independence of Hilbert Space-Valued Random Vectors

Formalizes Theorem 1.1, Section 2, and Remark 2.1 of El Idrissi and Zoubeir (`arXiv:2502.18908`):

1. **Equation (1) (`measure_pi_det_gram_eq_zero`)**: if `Q` is a `σ`-finite Borel measure on a real
   inner product space `H` with separable conull support (`SeparableSpace Q.support`,
   `Q Q.supportᶜ = 0`) assigning measure zero to every finite-dimensional vector subspace of `H`,
   then by induction on `k` and the successive Gram determinant formula
   (`det_gram_eq_mul_infDist_sq`),
   $$Q^{\otimes (k+1)}\bigl(\{(v_0,\dots,v_k) \in H^{k+1} :
     \det \mathrm{Gram}(v_0,\dots,v_k) = 0\}\bigr) = 0.$$
2. **Equation (2) (`integral_comp_prefix_eq_integral_rnDeriv`)**: expectation identity
   $$\mathbb{E}[g(e_0,\dots,e_k)] = \int_{H^{k+1}} g(v)\, p^{(k)}(v)\, dQ^{\otimes (k+1)}(v)$$
   via the Radon–Nikodym derivative `p^{(k)} = ((e_0, ..., e_k)_* P).rnDeriv Q^{\otimes (k+1)}`.
3. **Markov bound & Laplace concentration (`prob_det_gram_gt_ge_one_sub_exp`,
   `tendsto_integral_exp_neg_mul_det_gram`, `prob_det_gram_pos_eq_one`)**: using Markov's
   inequality and Dominated Convergence as `t → +∞` on `E[exp(-t det G_k)]`, proves
   `P(det G_k > 0) = 1` for every `k : ℕ`.
4. **Main Theorem 1.1 (`almost_sure_linearIndependent`, `prob_linearIndependent_eq_one`)**:
   if `H` is an infinite-dimensional real inner product space (in particular, a real Hilbert space),
   `Q` is a Borel probability measure on `H` with separable conull support (which holds
   automatically both when `H` is separable and when `Q` is Radon / `InnerRegularCompactLTTop` on
   any non-separable Hilbert space) vanishing on every finite-dimensional vector subspace, and
   `(e_0, ..., e_k)_* P` is absolutely continuous with respect to `Q^{\otimes (k+1)}` for all
   `k : ℕ`, then `(e_n)` is linearly independent `P`-almost surely. We also provide the direct
   corollaries `almost_sure_linearIndependent_of_secondCountable` and
   `almost_sure_linearIndependent_of_innerRegular`.
5. **Remark 2.1 (`prefix_map_absolutelyContinuous_pi_of_iIndepFun`,
   `rnDeriv_prefix_map_pi_ae_eq_prod`)**: when `(e_n)` is mutually independent and each
   `(e_n)_* P ≪ Q`, every finite prefix `(e_0, ..., e_k)_* P` is absolutely continuous with
   respect to `Q^{\otimes (k+1)}` with Radon–Nikodym derivative equal `Q^{\otimes (k+1)}`-a.e. to
   the product `∏ i, ((e_i)_* P).rnDeriv Q (v i)`.
6. **Non-vacuity (`mainTheorem_joint_satisfiability`, `nonseparable_joint_satisfiability`)**:
   constructs concrete joint-satisfiability witnesses both on the separable Hilbert space
   `lp (fun _ : ℕ ↦ ℝ) 2` and on the non-separable Hilbert space `lp (fun _ : ℝ ↦ ℝ) 2`.

## Main declarations

- `Papers.arxiv_2502_18908.measure_pi_det_gram_eq_zero`: Equation (1) of Section 2.
- `Papers.arxiv_2502_18908.integral_comp_prefix_eq_integral_rnDeriv`: Equation (2) of Section 2.
- `Papers.arxiv_2502_18908.prob_det_gram_gt_ge_one_sub_exp`: Markov lower bound for
  `P {ω | ε < det G_k}`.
- `Papers.arxiv_2502_18908.tendsto_integral_exp_neg_mul_det_gram`: Laplace limit
  `E[exp(-t det G_k)] → 0` as `t → +∞`.
- `Papers.arxiv_2502_18908.prob_det_gram_pos_eq_one`: `P {ω | 0 < det G_k} = 1`.
- `Papers.arxiv_2502_18908.almost_sure_linearIndependent`: Main Theorem 1.1.
- `Papers.arxiv_2502_18908.prob_linearIndependent_eq_one`: probability-`1` form of Theorem 1.1.
- `Papers.arxiv_2502_18908.almost_sure_linearIndependent_of_secondCountable` and
  `Papers.arxiv_2502_18908.almost_sure_linearIndependent_of_innerRegular`: specializations to
  separable spaces and Radon measures.
- `Papers.arxiv_2502_18908.prefix_map_absolutelyContinuous_pi_of_iIndepFun`: Remark 2.1(a).
- `Papers.arxiv_2502_18908.rnDeriv_prefix_map_pi_ae_eq_prod`: Remark 2.1(b).
- `Papers.arxiv_2502_18908.mainTheorem_joint_satisfiability` and
  `Papers.arxiv_2502_18908.nonseparable_joint_satisfiability`: joint satisfiability witnesses on
  `lp (fun _ : ℕ ↦ ℝ) 2` and `lp (fun _ : ℝ ↦ ℝ) 2`.
-/

namespace Papers.arxiv_2502_18908

open scoped ENNReal

public section

section GramVanishingNull

open MeasureTheory Matrix

section SecondCountableMeasurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Continuity implies Borel measurability of `v ↦ (gram ℝ v).det` with respect to the product
`σ`-algebra on `n → H`. -/
theorem measurable_det_gram {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable fun v : n → H ↦ (gram ℝ v).det :=
  continuous_det_gram.measurable

/-- The zero locus `{v : n → H | (gram ℝ v).det = 0}` is measurable in `n → H`. -/
theorem measurableSet_det_gram_eq_zero {n : Type*} [Fintype n] [DecidableEq n] :
    MeasurableSet {v : n → H | (gram ℝ v).det = 0} :=
  measurable_det_gram (measurableSet_singleton 0)

end SecondCountableMeasurability

private noncomputable def snocMeasurableEquiv (X : Type*) [MeasurableSpace X] (n : ℕ) :
    ((Fin n → X) × X) ≃ᵐ (Fin (n + 1) → X) where
  toFun p := Fin.snoc p.1 p.2
  invFun v := (Fin.init v, v (Fin.last n))
  left_inv p := Prod.ext (funext fun j ↦ by simp) (by simp)
  right_inv v := Fin.snoc_init_self v
  measurable_toFun := measurable_snocProd
  measurable_invFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last n))

private lemma measurableEmbedding_pi_subtype {H : Type*} [MeasurableSpace H]
    {S : Set H} (hS : MeasurableSet S) :
    ∀ n : ℕ, MeasurableEmbedding (fun (v : Fin n → S) (i : Fin n) ↦ (v i : H))
  | 0 =>
    { injective := fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i
      measurable := measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
      measurableSet_image' := by
        intro B _
        by_cases hne : B.Nonempty
        · obtain ⟨v₀, hv₀⟩ := hne
          have himg : ((fun (v : Fin 0 → S) (i : Fin 0) ↦ (v i : H)) '' B) = Set.univ := by
            refine Set.eq_univ_of_forall fun _ ↦ ⟨v₀, hv₀, funext fun i ↦ Fin.elim0 i⟩
          rw [himg]
          exact MeasurableSet.univ
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          simp [hne] }
  | n + 1 => by
    have ih := measurableEmbedding_pi_subtype hS n
    have hprod : MeasurableEmbedding
        (Prod.map (fun (v : Fin n → S) (i : Fin n) ↦ (v i : H)) (Subtype.val : S → H)) :=
      ih.prodMap (MeasurableEmbedding.subtype_coe hS)
    have hcomp :
        (fun (v : Fin (n + 1) → S) (i : Fin (n + 1)) ↦ (v i : H)) =
          (snocMeasurableEquiv H n) ∘
            (Prod.map (fun (v : Fin n → S) (i : Fin n) ↦ (v i : H)) (Subtype.val : S → H)) ∘
            (snocMeasurableEquiv S n).symm := by
      ext v i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change (v (Fin.last n) : H) =
          Fin.snoc (α := fun _ ↦ H)
            (fun j : Fin n ↦ (v j.castSucc : H)) (v (Fin.last n) : H) (Fin.last n)
        simp
      · change (v j.castSucc : H) =
          Fin.snoc (α := fun _ ↦ H)
            (fun j : Fin n ↦ (v j.castSucc : H)) (v (Fin.last n) : H) j.castSucc
        simp
    rw [hcomp]
    exact (snocMeasurableEquiv H n).measurableEmbedding.comp
      (hprod.comp (snocMeasurableEquiv S n).symm.measurableEmbedding)

private noncomputable def detGramOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (k : ℕ) (v : Fin (k + 1) → H) : ℝ :=
  let := Classical.decPred (fun x ↦ x ∈ S)
  if ∀ i : Fin (k + 1), v i ∈ S then (gram ℝ v).det else 0

private lemma detGramOn_eq_of_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} {k : ℕ} {v : Fin (k + 1) → H} (hv : ∀ i : Fin (k + 1), v i ∈ S) :
    detGramOn S k v = (gram ℝ v).det := by
  classical
  simp [detGramOn, hv]

private lemma measurable_detGramOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {S : Set H} (hS_meas : MeasurableSet S) (hS_sep : TopologicalSpace.SeparableSpace S)
    (k : ℕ) :
    Measurable (detGramOn S k) := by
  classical
  have : TopologicalSpace.SeparableSpace S := hS_sep
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  let fS : (Fin (k + 1) → S) → ℝ := fun v ↦ (gram ℝ (fun i ↦ (v i : H))).det
  have hfS_cont : Continuous fS := by
    have hι_cont : Continuous (fun (v : Fin (k + 1) → S) (i : Fin (k + 1)) ↦ (v i : H)) :=
      continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
    exact continuous_det_gram.comp hι_cont
  have hfS_meas : Measurable fS := hfS_cont.measurable
  let ι : (Fin (k + 1) → S) → (Fin (k + 1) → H) := fun v i ↦ (v i : H)
  have hι : MeasurableEmbedding ι := measurableEmbedding_pi_subtype hS_meas (k + 1)
  let piS : Set (Fin (k + 1) → H) := Set.univ.pi (fun _ ↦ S)
  have hpiS_meas : MeasurableSet piS := MeasurableSet.univ_pi fun _ ↦ hS_meas
  intro U hU
  have hpre : detGramOn S k ⁻¹' U =
      (if (0 : ℝ) ∈ U then piSᶜ else ∅) ∪ (ι '' (fS ⁻¹' U)) := by
    ext v
    by_cases hv : v ∈ piS
    · have hv' : ∀ i : Fin (k + 1), v i ∈ S := fun i ↦ hv i trivial
      have hnot : v ∉ piSᶜ := fun h ↦ h hv
      have hdet_eq : detGramOn S k v = (gram ℝ v).det := detGramOn_eq_of_mem hv'
      simp only [Set.mem_preimage, hdet_eq, Set.mem_union,
        Set.mem_ite_empty_right, hnot, and_false, false_or, Set.mem_image]
      constructor
      · intro hvU
        exact ⟨fun i ↦ ⟨v i, hv' i⟩, hvU, rfl⟩
      · rintro ⟨w, hwU, rfl⟩
        exact hwU
    · have hv' : ¬ ∀ i : Fin (k + 1), v i ∈ S := fun h ↦ hv fun i _ ↦ h i
      have hdet0 : detGramOn S k v = 0 := by classical simp [detGramOn, hv']
      have hnot_img : v ∉ ι '' (fS ⁻¹' U) := by
        rintro ⟨w, _, rfl⟩
        exact hv fun i _ ↦ (w i).2
      simp only [Set.mem_preimage, hdet0, Set.mem_union,
        Set.mem_ite_empty_right, Set.mem_compl_iff, hv, not_false_eq_true, and_true,
        hnot_img, or_false]
  rw [hpre]
  refine MeasurableSet.union ?_ (hι.measurableSet_image.mpr (hfS_meas hU))
  split_ifs
  · exact hpiS_meas.compl
  · exact MeasurableSet.empty

private lemma measure_pi_compl_univ_pi_eq_zero {H : Type*} [MeasurableSpace H]
    (Q : Measure H) [SigmaFinite Q] {S : Set H} (hS : MeasurableSet S) (hQc : Q Sᶜ = 0) :
    ∀ k : ℕ, Measure.pi (fun _ : Fin (k + 1) ↦ Q) (Set.univ.pi fun _ : Fin (k + 1) ↦ S)ᶜ = 0
  | 0 => by
    rw [measure_pi_fin_one_eq_map]
    have hmeas : Measurable (fun (x : H) (_ : Fin 1) ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi fun _ ↦ hS).compl]
    have hpre : (fun (x : H) (_ : Fin 1) ↦ x) ⁻¹' (Set.univ.pi fun _ : Fin 1 ↦ S)ᶜ = Sᶜ := by
      ext x
      simp [Set.mem_pi]
    rw [hpre, hQc]
  | k + 1 => by
    classical
    have ih := measure_pi_compl_univ_pi_eq_zero Q hS hQc k
    let piK : Set (Fin (k + 1) → H) := Set.univ.pi fun _ ↦ S
    have hmeas_succ : MeasurableSet (Set.univ.pi fun _ : Fin (k + 2) ↦ S)ᶜ :=
      (MeasurableSet.univ_pi fun _ ↦ hS).compl
    rw [measure_pi_finSucc_apply Q hmeas_succ]
    have hslice : ∀ y : H,
        Measure.pi (fun _ : Fin (k + 1) ↦ Q)
          {x : Fin (k + 1) → H | Fin.snoc x y ∈ (Set.univ.pi fun _ : Fin (k + 2) ↦ S)ᶜ} =
          if y ∈ S then 0 else Measure.pi (fun _ : Fin (k + 1) ↦ Q) Set.univ := by
      intro y
      by_cases hy : y ∈ S
      · simp only [hy, ↓reduceIte]
        have heq : {x : Fin (k + 1) → H |
            Fin.snoc x y ∈ (Set.univ.pi fun _ : Fin (k + 2) ↦ S)ᶜ} = piKᶜ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
            forall_true_left, piK]
          refine not_congr ⟨fun h j ↦ by simpa [Fin.snoc_castSucc] using h j.castSucc,
            fun hx i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hy)
              (fun j ↦ by simpa [Fin.snoc_castSucc] using hx j) i⟩
        rw [heq, ih]
      · simp only [hy, ↓reduceIte]
        have heq : {x : Fin (k + 1) → H |
            Fin.snoc x y ∈ (Set.univ.pi fun _ : Fin (k + 2) ↦ S)ᶜ} = Set.univ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
            forall_true_left, iff_true]
          intro h
          exact hy (by simpa [Fin.snoc_last] using h (Fin.last (k + 1)))
        rw [heq]
    simp_rw [hslice]
    have hcongr : (fun y : H ↦ if y ∈ S then (0 : ℝ≥0∞) else
          Measure.pi (fun _ : Fin (k + 1) ↦ Q) Set.univ) =ᵐ[Q] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hQc] with y hy
      have hyS : y ∈ S := by simpa using hy
      simp [hyS]
    exact lintegral_eq_zero_of_ae_eq_zero hcongr

/-- For any `σ`-finite Borel measure `Q` on a real inner product space `H` with separable conull
support, the Gram determinant is `Q^{\otimes (k+1)}`-almost everywhere measurable without assuming
second-countability of `H`. -/
theorem aemeasurable_det_gram_of_separableSupport
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (Q : Measure H) [SigmaFinite Q]
    (hQ_sep : TopologicalSpace.SeparableSpace Q.support)
    (hQ_supp : Q Q.supportᶜ = 0)
    (k : ℕ) :
    AEMeasurable (fun v : Fin (k + 1) → H ↦ (gram ℝ v).det)
      (Measure.pi (fun _ : Fin (k + 1) ↦ Q)) := by
  have hS_meas : MeasurableSet Q.support := Measure.isClosed_support.measurableSet
  refine ⟨detGramOn Q.support k, measurable_detGramOn hS_meas hQ_sep k, ?_⟩
  have hnull := measure_pi_compl_univ_pi_eq_zero Q hS_meas hQ_supp k
  filter_upwards [compl_mem_ae_iff.mpr hnull] with v hv
  have hv' : ∀ i : Fin (k + 1), v i ∈ Q.support := by
    have hv_pi : v ∈ Set.univ.pi (fun _ : Fin (k + 1) ↦ Q.support) := by simpa using hv
    exact fun i ↦ hv_pi i trivial
  exact (detGramOn_eq_of_mem hv').symm

/-- Every `σ`-finite inner-regular (`InnerRegularCompactLTTop`) Borel measure on a real normed
space has conull support (`Q Q.supportᶜ = 0`) and separable support (`SeparableSpace Q.support`),
even when the ambient space `H` is non-separable. -/
theorem separableSupport_of_innerRegularCompactLTTop
    {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (Q : Measure H) [SigmaFinite Q] [Q.InnerRegularCompactLTTop] :
    TopologicalSpace.SeparableSpace Q.support ∧ Q Q.supportᶜ = 0 := by
  let A : ℕ → Set H := spanningSets Q
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := measurableSet_spanningSets Q
  have hA_lt : ∀ m : ℕ, Q (A m) < ⊤ := measure_spanningSets_lt_top Q
  have hA_union : (⋃ m : ℕ, A m) = Set.univ := iUnion_spanningSets Q
  have hsupp_compl : Q Q.supportᶜ = 0 := by
    have hcov : Q.supportᶜ = ⋃ m : ℕ, A m ∩ Q.supportᶜ := by
      rw [← Set.iUnion_inter, hA_union, Set.univ_inter]
    rw [hcov]
    refine measure_iUnion_null fun m ↦ ?_
    by_contra hpos
    have h0 : 0 < Q (A m ∩ Q.supportᶜ) := pos_iff_ne_zero.mpr hpos
    have hm_meas : MeasurableSet (A m ∩ Q.supportᶜ) :=
      (hA_meas m).inter Measure.isOpen_compl_support.measurableSet
    have hm_ne_top : Q (A m ∩ Q.supportᶜ) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (hA_lt m)).ne
    obtain ⟨K, hK_sub, hK_comp, hK_pos⟩ :=
      Measure.InnerRegularCompactLTTop.innerRegular ⟨hm_meas, hm_ne_top⟩ 0 h0
    have hK_zero : Q K = 0 :=
      Measure.measure_eq_zero_of_isCompact_subset_compl_support hK_comp
        (hK_sub.trans Set.inter_subset_right)
    exact (hK_pos.ne' hK_zero).elim
  have hex : ∀ m n : ℕ, ∃ K : Set H, K ⊆ A m ∧ IsCompact K ∧
      Q (A m \ K) ≤ (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) := by
    intro m n
    have hpos_div : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≠ 0 :=
      (ENNReal.div_pos one_ne_zero (by simp)).ne'
    obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ :=
      (hA_meas m).exists_isCompact_lt_add (hA_lt m).ne hpos_div
    refine ⟨K, hK_sub, hK_comp, ?_⟩
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have hK_ne_top : Q K ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hK_sub) (hA_lt m)).ne
    rw [measure_sdiff hK_sub hK_meas.nullMeasurableSet hK_ne_top]
    exact tsub_le_iff_left.mpr (le_of_lt hK_lt)
  choose K hK_sub hK_comp hK_diff using hex
  let S₀ : Set H := ⋃ m : ℕ, ⋃ n : ℕ, K m n
  let S : Set H := closure S₀
  have hS₀_compl : Q S₀ᶜ = 0 := by
    have hcov : S₀ᶜ = ⋃ m : ℕ, A m \ S₀ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff]
      constructor
      · intro hx
        have hx_univ : x ∈ ⋃ m : ℕ, A m := by rw [hA_union]; trivial
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx_univ
        exact ⟨m, hm, hx⟩
      · rintro ⟨m, _, hx⟩
        exact hx
    rw [hcov]
    refine measure_iUnion_null fun m ↦ ?_
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
    have hsub : A m \ S₀ ⊆ A m \ K m n := by
      intro x ⟨hxA, hxS⟩
      refine ⟨hxA, fun hxK ↦ hxS ?_⟩
      exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨n, hxK⟩⟩
    calc Q (A m \ S₀) ≤ Q (A m \ K m n) := measure_mono hsub
      _ ≤ (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) := hK_diff m n
      _ ≤ (n : ℝ≥0∞)⁻¹ := by
          rw [one_div]
          exact ENNReal.inv_le_inv.mpr (by simp)
      _ ≤ 0 + (ε : ℝ≥0∞) := by simpa using le_of_lt hn
  have hS_ae : S ∈ ae Q := by
    change Q Sᶜ = 0
    exact measure_mono_null (Set.compl_subset_compl.mpr subset_closure) hS₀_compl
  have hsupp_sub : Q.support ⊆ S := Measure.support_subset_of_isClosed isClosed_closure hS_ae
  have hS₀_sep : TopologicalSpace.IsSeparable S₀ :=
    TopologicalSpace.IsSeparable.iUnion fun m ↦
      TopologicalSpace.IsSeparable.iUnion fun n ↦ (hK_comp m n).isSeparable
  have hS_sep : TopologicalSpace.SeparableSpace S := hS₀_sep.closure.separableSpace
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  let f : Q.support → S := Set.inclusion hsupp_sub
  have hf_ind : Topology.IsInducing f :=
    Topology.IsInducing.of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val Topology.IsInducing.subtypeVal
  have : SecondCountableTopology Q.support := hf_ind.secondCountableTopology
  exact ⟨inferInstance, hsupp_compl⟩

/-- **Equation (1)** of `arXiv:2502.18908`:
if `Q` is a `σ`-finite Borel measure on `H` with separable conull support assigning measure zero
to every finite-dimensional vector subspace of `H`, then for every `k : ℕ`,
`Q^{\otimes (k+1)}({v : Fin (k + 1) → H | (gram ℝ v).det = 0}) = 0`. -/
theorem measure_pi_det_gram_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (Q : Measure H) [SigmaFinite Q]
    (hQ_sep : TopologicalSpace.SeparableSpace Q.support)
    (hQ_supp : Q Q.supportᶜ = 0)
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0) :
    ∀ k : ℕ,
      Measure.pi (fun _ : Fin (k + 1) ↦ Q) {v : Fin (k + 1) → H | (gram ℝ v).det = 0} = 0
  | 0 => by
    rw [measure_pi_fin_one_eq_map]
    have hmeas : Measurable (fun (x : H) (_ : Fin 1) ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    have hset_eq : {v : Fin 1 → H | (gram ℝ v).det = 0} = {v : Fin 1 → H | v 0 = 0} := by
      ext v
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, det_gram_fin_one]
      simp
    have hZ_meas : MeasurableSet {v : Fin 1 → H | (gram ℝ v).det = 0} := by
      rw [hset_eq]
      exact (measurable_pi_apply 0) (measurableSet_singleton 0)
    rw [Measure.map_apply hmeas hZ_meas]
    have hpre : ((fun (x : H) (_ : Fin 1) ↦ x) ⁻¹'
        {v : Fin 1 → H | (gram ℝ v).det = 0}) = ((⊥ : Submodule ℝ H) : Set H) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, det_gram_fin_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero,
        Submodule.bot_coe, Set.mem_singleton_iff]
    rw [hpre]
    exact hQ ⊥ inferInstance
  | k + 1 => by
    have hS_meas : MeasurableSet Q.support := Measure.isClosed_support.measurableSet
    let piS : Set (Fin (k + 2) → H) := Set.univ.pi fun _ ↦ Q.support
    let Z : Set (Fin (k + 2) → H) := {v : Fin (k + 2) → H | (gram ℝ v).det = 0}
    let ZS : Set (Fin (k + 2) → H) :=
      piS ∩ {v : Fin (k + 2) → H | detGramOn Q.support (k + 1) v = 0}
    let Z₁ : Set (Fin (k + 2) → H) :=
      piS ∩ {v : Fin (k + 2) → H | detGramOn Q.support k (Fin.init v) = 0}
    let Z₂ : Set (Fin (k + 2) → H) := ZS \ Z₁
    have hpiS_meas : MeasurableSet piS := MeasurableSet.univ_pi fun _ ↦ hS_meas
    have hZS_meas : MeasurableSet ZS :=
      hpiS_meas.inter ((measurable_detGramOn hS_meas hQ_sep (k + 1)) (measurableSet_singleton 0))
    have hinit_meas : Measurable (fun v : Fin (k + 2) → H ↦ Fin.init v) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    have hZ₁_meas : MeasurableSet Z₁ :=
      hpiS_meas.inter (((measurable_detGramOn hS_meas hQ_sep k).comp hinit_meas)
        (measurableSet_singleton 0))
    have hZ₂_meas : MeasurableSet Z₂ := hZS_meas.diff hZ₁_meas
    have hsub_Z : Z ⊆ piSᶜ ∪ ZS := by
      intro v hv
      by_cases hvS : v ∈ piS
      · refine Or.inr ⟨hvS, ?_⟩
        simp only [Set.mem_ofPred_eq]
        rw [detGramOn_eq_of_mem fun i ↦ hvS i trivial]
        exact hv
      · exact Or.inl hvS
    have hsub_ZS : ZS ⊆ Z₁ ∪ Z₂ := fun v hv ↦ by
      by_cases hv₁ : v ∈ Z₁
      · exact Or.inl hv₁
      · exact Or.inr ⟨hv, hv₁⟩
    have hμpiS_compl : Measure.pi (fun _ : Fin (k + 2) ↦ Q) piSᶜ = 0 :=
      measure_pi_compl_univ_pi_eq_zero Q hS_meas hQ_supp (k + 1)
    have hμZ₁ : Measure.pi (fun _ : Fin (k + 2) ↦ Q) Z₁ = 0 := by
      rw [measure_pi_finSucc_apply Q hZ₁_meas]
      have hslice : ∀ y : H,
          Measure.pi (fun _ : Fin (k + 1) ↦ Q) {x : Fin (k + 1) → H | Fin.snoc x y ∈ Z₁} = 0 := by
        intro y
        have hsub_x : {x : Fin (k + 1) → H | Fin.snoc x y ∈ Z₁} ⊆
            {x : Fin (k + 1) → H | (gram ℝ x).det = 0} := by
          intro x hx
          rcases hx with ⟨hxPi, hxdet⟩
          have hxS : ∀ j : Fin (k + 1), x j ∈ Q.support := fun j ↦ by
            simpa [Fin.snoc_castSucc] using hxPi j.castSucc trivial
          simp only [Set.mem_ofPred_eq, Fin.init_snoc] at hxdet
          rwa [detGramOn_eq_of_mem hxS] at hxdet
        exact measure_mono_null hsub_x (measure_pi_det_gram_eq_zero Q hQ_sep hQ_supp hQ k)
      rw [lintegral_congr fun y ↦ hslice y]
      exact lintegral_zero
    have hμZ₂ : Measure.pi (fun _ : Fin (k + 2) ↦ Q) Z₂ = 0 := by
      rw [measure_pi_finSucc_eq_map_snoc Q (k + 1),
        Measure.map_apply measurable_snocProd hZ₂_meas,
        Measure.prod_apply (measurable_snocProd hZ₂_meas)]
      have hfiber : ∀ x : Fin (k + 1) → H,
          Q (Prod.mk x ⁻¹' (snocProd ⁻¹' Z₂)) = 0 := by
        intro x
        have hsub_span : Prod.mk x ⁻¹' (snocProd ⁻¹' Z₂) ⊆
            (Submodule.span ℝ (Set.range x) : Set H) := by
          intro y hy
          rcases hy with ⟨⟨hPi, hdet0⟩, hnot1⟩
          have hS_all : ∀ i : Fin (k + 2), (Fin.snoc x y : Fin (k + 2) → H) i ∈ Q.support :=
            fun i ↦ hPi i trivial
          have hdet_real : (gram ℝ (Fin.snoc x y)).det = 0 := by
            simpa [detGramOn_eq_of_mem hS_all] using hdet0
          have hx_all : ∀ j : Fin (k + 1), x j ∈ Q.support := fun j ↦ by
            simpa [Fin.snoc_castSucc] using hPi j.castSucc trivial
          have hnot_x : ¬ (gram ℝ x).det = 0 := by
            intro hx0
            apply hnot1
            refine ⟨hPi, ?_⟩
            have hinit : Fin.init (snocProd (x, y)) = x :=
              funext fun j ↦ by simp [snocProd_apply]
            simp only [Set.mem_ofPred_eq, hinit]
            rwa [detGramOn_eq_of_mem hx_all]
          have hor := (det_gram_eq_zero_iff_exists_infDist_zero (Fin.snoc x y)).mp hdet_real
          simp only [Fin.init_snoc, Fin.snoc_last] at hor
          rcases hor with hleft | hright
          · exact absurd hleft hnot_x
          · exact (infDist_span_eq_zero_iff_mem x y).mp hright
        have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range x)) :=
          FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
        exact measure_mono_null hsub_span (hQ (Submodule.span ℝ (Set.range x)) hfin)
      rw [lintegral_congr fun x ↦ hfiber x]
      exact lintegral_zero
    have hμZS : Measure.pi (fun _ : Fin (k + 2) ↦ Q) ZS = 0 :=
      le_antisymm
        ((measure_mono hsub_ZS).trans ((measure_union_le Z₁ Z₂).trans (by simp [hμZ₁, hμZ₂])))
        bot_le
    exact le_antisymm
      ((measure_mono hsub_Z).trans ((measure_union_le piSᶜ ZS).trans (by simp [hμpiS_compl, hμZS])))
      bot_le

end GramVanishingNull

section MainTheorem

open MeasureTheory Matrix

/-- Finite prefix tuple `(e_0 ω, ..., e_k ω) : Fin (k + 1) → H` of a sequence `e : ℕ → Ω → H`. -/
@[expose] def prefixVec {Ω H : Type*} (e : ℕ → Ω → H) (k : ℕ) (ω : Ω) : Fin (k + 1) → H :=
  fun i ↦ e i.val ω

@[simp]
theorem prefixVec_apply {Ω H : Type*} (e : ℕ → Ω → H) (k : ℕ) (ω : Ω) (i : Fin (k + 1)) :
    prefixVec e k ω i = e i.val ω := rfl

@[fun_prop]
theorem measurable_prefixVec {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ) :
    Measurable (prefixVec e k) :=
  measurable_pi_iff.mpr fun i ↦ he i.val

/-- **Equation (2)** of `arXiv:2502.18908`:
for any measurable test function `g : (Fin (k + 1) → H) → ℝ`,
`∫ ω, g (prefixVec e k ω) ∂P` equals
`∫ v, g v * ((P.map (prefixVec e k)).rnDeriv Q^{\otimes (k+1)} v).toReal ∂Q^{\otimes (k+1)}`. -/
theorem integral_comp_prefix_eq_integral_rnDeriv
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace H] {Q : Measure H} [IsProbabilityMeasure Q]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ)
    (hac : P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q))
    {g : (Fin (k + 1) → H) → ℝ} (hg_meas : Measurable g) :
    ∫ ω, g (prefixVec e k ω) ∂P =
      ∫ v, g v *
        ((P.map (prefixVec e k)).rnDeriv (Measure.pi (fun _ : Fin (k + 1) ↦ Q)) v).toReal
        ∂(Measure.pi (fun _ : Fin (k + 1) ↦ Q)) := by
  have hmap : ∫ ω, g (prefixVec e k ω) ∂P = ∫ v, g v ∂(P.map (prefixVec e k)) :=
    (integral_map (measurable_prefixVec he k).aemeasurable hg_meas.aestronglyMeasurable).symm
  rw [hmap, ← integral_toReal_rnDeriv_mul hac]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  ring

private theorem integrable_exp_neg_mul_det_gram
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → Ω → H} {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hdet : AEMeasurable (fun ω ↦ (gram ℝ (prefixVec e k ω)).det) P) :
    Integrable (fun ω ↦ Real.exp (-t * (gram ℝ (prefixVec e k ω)).det)) P := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
  · exact (Real.measurable_exp.comp
        (measurable_const (a := -t) |>.mul hdet.measurable_mk)).aestronglyMeasurable.congr
      (hdet.ae_eq_mk.symm.mono fun ω hω ↦ by simp [hω])
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := mul_nonneg ht (det_gram_nonneg (prefixVec e k ω))
    linarith

/-- **Markov lower bound** in Section 2 of `arXiv:2502.18908`:
for all `ε > 0` and `t > 0`,
`P(det G_k > ε) ≥ 1 - E[exp(-t det G_k)] * exp(t * ε)`. -/
theorem prob_det_gram_gt_ge_one_sub_exp
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → Ω → H} (k : ℕ) {ε t : ℝ} (ht : 0 < t)
    (hdet : AEMeasurable (fun ω ↦ (gram ℝ (prefixVec e k ω)).det) P) :
    1 - (∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P) * Real.exp (t * ε) ≤
      (P {ω : Ω | ε < (gram ℝ (prefixVec e k ω)).det}).toReal := by
  let f : Ω → ℝ := hdet.mk (fun ω ↦ (gram ℝ (prefixVec e k ω)).det)
  have hf_ae : (fun ω ↦ (gram ℝ (prefixVec e k ω)).det) =ᵐ[P] f := hdet.ae_eq_mk
  let S : Set Ω := {ω : Ω | f ω ≤ ε}
  have hS_meas : MeasurableSet S := hdet.measurable_mk measurableSet_Iic
  have hcompl : Sᶜ = {ω : Ω | ε < f ω} := by
    ext ω
    simp [S]
  have hP_eq : P {ω : Ω | ε < (gram ℝ (prefixVec e k ω)).det} = P {ω : Ω | ε < f ω} := by
    refine measure_congr (hf_ae.mono fun ω hω ↦ ?_)
    simp [hω]
  have hS_le : (P S).toReal ≤
      (∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P) * Real.exp (t * ε) := by
    have hint_ind : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = (P S).toReal := by
      simp [integral_indicator hS_meas, Measure.real_def]
    rw [← hint_ind, mul_comm, ← integral_const_mul]
    refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hS_meas)
      ((integrable_exp_neg_mul_det_gram (le_of_lt ht) hdet).const_mul _) ?_
    filter_upwards [hf_ae] with ω hω
    by_cases hωS : ω ∈ S
    · have hle : (gram ℝ (prefixVec e k ω)).det ≤ ε := by
        change f ω ≤ ε at hωS
        rwa [hω]
      simp only [Set.indicator_of_mem hωS]
      have h1 : Real.exp (t * ε + -t * (gram ℝ (prefixVec e k ω)).det) ≥ 1 := by
        rw [ge_iff_le, Real.one_le_exp_iff]
        have hmul : t * (gram ℝ (prefixVec e k ω)).det ≤ t * ε :=
          mul_le_mul_of_nonneg_left hle (le_of_lt ht)
        linarith
      rw [← Real.exp_add]
      exact h1
    · simp only [Set.indicator_of_notMem hωS]
      exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  rw [hP_eq, ← hcompl, prob_compl_eq_one_sub hS_meas,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]
  linarith

/-- **Laplace-transform limit** in Section 2 of `arXiv:2502.18908`:
`∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P → 0` as `t → +∞`, proved via Equation (2)
and Dominated Convergence. -/
theorem tendsto_integral_exp_neg_mul_det_gram
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {Q : Measure H} [IsProbabilityMeasure Q]
    (hQ_sep : TopologicalSpace.SeparableSpace Q.support)
    (hQ_supp : Q Q.supportᶜ = 0)
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ)
    (hac : P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P)
      Filter.atTop (nhds 0) := by
  let ν : Measure (Fin (k + 1) → H) := Measure.pi (fun _ : Fin (k + 1) ↦ Q)
  let p : (Fin (k + 1) → H) → ℝ := fun v ↦
    ((P.map (prefixVec e k)).rnDeriv ν v).toReal
  have hS_meas : MeasurableSet Q.support := Measure.isClosed_support.measurableSet
  let piS : Set (Fin (k + 1) → H) := Set.univ.pi fun _ ↦ Q.support
  have hpiS_null : ν piSᶜ = 0 := measure_pi_compl_univ_pi_eq_zero Q hS_meas hQ_supp k
  have hP_null : P (prefixVec e k ⁻¹' piSᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_prefixVec he k)
      (MeasurableSet.univ_pi fun _ ↦ hS_meas).compl]
    exact hac hpiS_null
  have heq : ∀ t : ℝ,
      (∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P) =
        ∫ v, Real.exp (-t * detGramOn Q.support k v) * p v ∂ν := by
    intro t
    have hg : Measurable fun v : Fin (k + 1) → H ↦ Real.exp (-t * detGramOn Q.support k v) :=
      Real.measurable_exp.comp (measurable_const.mul (measurable_detGramOn hS_meas hQ_sep k))
    have hcongr : (fun ω ↦ Real.exp (-t * (gram ℝ (prefixVec e k ω)).det)) =ᵐ[P]
        fun ω ↦ Real.exp (-t * detGramOn Q.support k (prefixVec e k ω)) := by
      filter_upwards [compl_mem_ae_iff.mpr hP_null] with ω hω
      have hω' : ∀ i : Fin (k + 1), prefixVec e k ω i ∈ Q.support := by
        have hmem : prefixVec e k ω ∈ piS := by simpa using hω
        exact fun i ↦ hmem i trivial
      rw [detGramOn_eq_of_mem hω']
    rw [integral_congr_ae hcongr]
    exact integral_comp_prefix_eq_integral_rnDeriv he k hac hg
  simp_rw [heq]
  have hp_int : Integrable p ν :=
    integrable_toReal_of_lintegral_ne_top
      (Measure.measurable_rnDeriv (P.map (prefixVec e k)) ν).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top (P.map (prefixVec e k)) ν).ne
  have hae_det_pos : ∀ᵐ v ∂ν, 0 < detGramOn Q.support k v := by
    have hnull : ν {v : Fin (k + 1) → H | (gram ℝ v).det = 0} = 0 :=
      measure_pi_det_gram_eq_zero Q hQ_sep hQ_supp hQ k
    filter_upwards [compl_mem_ae_iff.mpr hnull, compl_mem_ae_iff.mpr hpiS_null] with v hv hvS
    have hv' : ∀ i : Fin (k + 1), v i ∈ Q.support := by
      have hmem : v ∈ piS := by simpa using hvS
      exact fun i ↦ hmem i trivial
    rw [detGramOn_eq_of_mem hv']
    exact lt_of_le_of_ne (det_gram_nonneg v) (Ne.symm hv)
  have h_lim : ∀ᵐ v ∂ν,
      Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t * detGramOn Q.support k v) * p v)
        Filter.atTop (nhds 0) := by
    filter_upwards [hae_det_pos] with v hv
    have hmul : Filter.Tendsto (fun t : ℝ ↦ -t * detGramOn Q.support k v)
        Filter.atTop Filter.atBot := by
      have hneg : Filter.Tendsto (fun t : ℝ ↦ -t) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot
      exact Filter.Tendsto.atBot_mul_const hv hneg
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t * detGramOn Q.support k v))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using hexp.mul_const (p v)
  have h_meas : ∀ᶠ t : ℝ in Filter.atTop,
      AEStronglyMeasurable (fun v ↦ Real.exp (-t * detGramOn Q.support k v) * p v) ν := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hg : Measurable fun v : Fin (k + 1) → H ↦ Real.exp (-t * detGramOn Q.support k v) :=
      Real.measurable_exp.comp (measurable_const.mul (measurable_detGramOn hS_meas hQ_sep k))
    exact (hg.aestronglyMeasurable).mul hp_int.aestronglyMeasurable
  have h_bound : ∀ᶠ t : ℝ in Filter.atTop, ∀ᵐ v ∂ν,
      ‖Real.exp (-t * detGramOn Q.support k v) * p v‖ ≤ p v := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    refine Filter.Eventually.of_forall fun v ↦ ?_
    have hdet_nonneg : 0 ≤ detGramOn Q.support k v := by
      classical
      dsimp [detGramOn]
      split_ifs
      · exact det_gram_nonneg v
      · exact le_rfl
    have hexp_le : Real.exp (-t * detGramOn Q.support k v) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hprod : 0 ≤ t * detGramOn Q.support k v := mul_nonneg ht hdet_nonneg
      linarith
    have hp_nonneg : 0 ≤ p v := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hp_nonneg]
    exact mul_le_of_le_one_left hp_nonneg hexp_le
  simpa using tendsto_integral_filter_of_dominated_convergence p h_meas h_bound hp_int h_lim

private theorem prob_det_gram_eq_zero
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {Q : Measure H} [IsProbabilityMeasure Q]
    (hQ_sep : TopologicalSpace.SeparableSpace Q.support)
    (hQ_supp : Q Q.supportᶜ = 0)
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ)
    (hac : P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    P {ω : Ω | (gram ℝ (prefixVec e k ω)).det = 0} = 0 := by
  have hS_meas : MeasurableSet Q.support := Measure.isClosed_support.measurableSet
  let piS : Set (Fin (k + 1) → H) := Set.univ.pi fun _ ↦ Q.support
  have hpiS_null : Measure.pi (fun _ : Fin (k + 1) ↦ Q) piSᶜ = 0 :=
    measure_pi_compl_univ_pi_eq_zero Q hS_meas hQ_supp k
  have hP_null : P (prefixVec e k ⁻¹' piSᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_prefixVec he k)
      (MeasurableSet.univ_pi fun _ ↦ hS_meas).compl]
    exact hac hpiS_null
  let Z' : Set Ω := (prefixVec e k ⁻¹' piS) ∩
    {ω : Ω | detGramOn Q.support k (prefixVec e k ω) = 0}
  have hZ'_meas : MeasurableSet Z' :=
    ((measurable_prefixVec he k) (MeasurableSet.univ_pi fun _ ↦ hS_meas)).inter
      (((measurable_detGramOn hS_meas hQ_sep k).comp (measurable_prefixVec he k))
        (measurableSet_singleton 0))
  have hdet_aemeas : AEMeasurable (fun ω ↦ (gram ℝ (prefixVec e k ω)).det) P :=
    ((aemeasurable_det_gram_of_separableSupport Q hQ_sep hQ_supp k).mono_ac hac).comp_measurable
      (measurable_prefixVec he k)
  have hZ'_null : P Z' = 0 := by
    have hlim := tendsto_integral_exp_neg_mul_det_gram hQ_sep hQ_supp hQ he k hac
    have hle_ev : ∀ᶠ t : ℝ in Filter.atTop, (P Z').toReal ≤
        ∫ ω, Real.exp (-t * (gram ℝ (prefixVec e k ω)).det) ∂P := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have hint_ind : ∫ ω, Z'.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = (P Z').toReal := by
        simp [integral_indicator hZ'_meas, Measure.real_def]
      rw [← hint_ind]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hZ'_meas)
        (integrable_exp_neg_mul_det_gram ht hdet_aemeas) fun ω ↦ ?_
      by_cases hω : ω ∈ Z'
      · rcases hω with ⟨hωPi, hωdet⟩
        have hω' : ∀ i : Fin (k + 1), prefixVec e k ω i ∈ Q.support := fun i ↦ hωPi i trivial
        have hdet : (gram ℝ (prefixVec e k ω)).det = 0 := by
          simpa [detGramOn_eq_of_mem hω'] using hωdet
        simp [Z', hωPi, hωdet, hdet]
      · rw [Set.indicator_of_notMem hω]
        exact Real.exp_nonneg _
    have htoReal_le : (P Z').toReal ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle_ev
    have htoReal_eq : (P Z').toReal = 0 := le_antisymm htoReal_le ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (P Z')).mp htoReal_eq |>.resolve_right (measure_ne_top P Z')
  let Z : Set Ω := {ω : Ω | (gram ℝ (prefixVec e k ω)).det = 0}
  have hZ_sub : Z ⊆ (prefixVec e k ⁻¹' piSᶜ) ∪ Z' := by
    intro ω hω
    by_cases hωPi : prefixVec e k ω ∈ piS
    · refine Or.inr ⟨hωPi, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rw [detGramOn_eq_of_mem fun i ↦ hωPi i trivial]
      exact hω
    · exact Or.inl hωPi
  exact le_antisymm
    ((measure_mono hZ_sub).trans
      ((measure_union_le _ _).trans (by rw [hP_null, hZ'_null, add_zero])))
    bot_le

/-- For each `k : ℕ`, the Gram determinant of `(e_0, ..., e_k)` is strictly positive `P`-almost
surely: `P {ω | 0 < (gram ℝ (prefixVec e k ω)).det} = 1`. -/
theorem prob_det_gram_pos_eq_one
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {Q : Measure H} [IsProbabilityMeasure Q]
    (hQ_sep : TopologicalSpace.SeparableSpace Q.support)
    (hQ_supp : Q Q.supportᶜ = 0)
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n)) (k : ℕ)
    (hac : P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    P {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} = 1 := by
  have hZ_null : P {ω : Ω | (gram ℝ (prefixVec e k ω)).det = 0} = 0 :=
    prob_det_gram_eq_zero hQ_sep hQ_supp hQ he k hac
  have hcompl : {ω : Ω | (gram ℝ (prefixVec e k ω)).det = 0}ᶜ =
      {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨fun hne ↦ lt_of_le_of_ne (det_gram_nonneg (prefixVec e k ω)) (Ne.symm hne),
      fun hpos ↦ ne_of_gt hpos⟩
  have hle1 : P {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hge1 : 1 ≤ P {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P ({ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} ∪
            {ω : Ω | (gram ℝ (prefixVec e k ω)).det = 0}) := by
          rw [← hcompl, Set.compl_union_self]
      _ ≤ P {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} +
            P {ω : Ω | (gram ℝ (prefixVec e k ω)).det = 0} := measure_union_le _ _
      _ = P {ω : Ω | 0 < (gram ℝ (prefixVec e k ω)).det} := by rw [hZ_null, add_zero]
  exact le_antisymm hle1 hge1

/-- **Main Theorem 1.1** of `arXiv:2502.18908`:
let `(Ω, ℱ, P)` be a probability space, `H` an infinite-dimensional real inner product space (in
particular, a real Hilbert space), `Q` a Borel probability measure on `H` with separable conull
support (`SeparableSpace Q.support`, `Q Q.supportᶜ = 0`) assigning measure zero to every
finite-dimensional vector subspace of `H`, and `(e_n)_{n ∈ ℕ}` a sequence of `H`-valued random
variables on `Ω` such that `(e_0, ..., e_k)_* P` is absolutely continuous with respect to
`Q^{\otimes (k+1)}` for every `k : ℕ`. Then `(e_n)_{n ∈ ℕ}` is linearly independent `P`-almost
surely.

Note on hypotheses: in `arXiv:2502.18908` (Theorem 1.1), the authors assume `H` is a complete
infinite-dimensional real Hilbert space (`_hH : ¬ FiniteDimensional ℝ H`) and `Q` is complete
`σ`-finite; here completeness of `H` is not needed (since every finite-dimensional subspace of an
inner product space is automatically closed and admits orthogonal projections),
`IsProbabilityMeasure Q` already supplies `SigmaFinite Q`, separable conull support of `Q`
suffices to identify the Gram determinant as `Q^{\otimes (k+1)}`-a.e. measurable (holding
automatically both when `H` is second-countable and when `Q` is Radon / `InnerRegularCompactLTTop`
on any non-separable Hilbert space), and `_hH` ensures that probability measures `Q` vanishing on
all finite-dimensional subspaces exist. -/
theorem almost_sure_linearIndependent
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (_hH : ¬ FiniteDimensional ℝ H)
    (Q : Measure H) [IsProbabilityMeasure Q]
    (hQ_sep : TopologicalSpace.SeparableSpace Q.support)
    (hQ_supp : Q Q.supportᶜ = 0)
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hac : ∀ k : ℕ,
      P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω) := by
  have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < (gram ℝ (prefixVec e k ω)).det := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hZ_null := prob_det_gram_eq_zero hQ_sep hQ_supp hQ he k (hac k)
    rw [ae_iff]
    have heq : {ω : Ω | ¬ 0 < (gram ℝ (prefixVec e k ω)).det} =
        {ω : Ω | (gram ℝ (prefixVec e k ω)).det = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, not_lt]
      exact ⟨fun hle ↦ le_antisymm hle (det_gram_nonneg _), fun heq0 ↦ heq0.le⟩
    rwa [heq]
  filter_upwards [hae_all] with ω hω
  rw [linearIndependent_iff']
  intro s g hg i hi
  let N : ℕ := s.sup id
  have hliN : LinearIndependent ℝ (prefixVec e N ω) :=
    (det_gram_pos_iff_linearIndependent (prefixVec e N ω)).mp (hω N)
  rw [Fintype.linearIndependent_iff] at hliN
  let g' : Fin (N + 1) → ℝ := fun j ↦ if j.val ∈ s then g j.val else 0
  have hsum_eq : ∑ j : Fin (N + 1), g' j • prefixVec e N ω j = ∑ n ∈ s, g n • e n ω := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.val ∈ s)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val ∉ s),
        g' j • prefixVec e N ω j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hns : j.val ∉ s := (Finset.mem_filter.mp hj).2
      simp [g', hns]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun (n : ℕ) (hn : n ∈ s) ↦
        (⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩ : Fin (N + 1)))
      (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      (fun a₁ _ a₂ _ h ↦ Fin.mk.inj h)
      (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
      (fun n hn ↦ by simp [g', hn, prefixVec])
  have hi_lt : i < N + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hgi0 : g' ⟨i, hi_lt⟩ = 0 := hliN g' (hsum_eq.trans hg) ⟨i, hi_lt⟩
  simpa [g', hi] using hgi0

/-- Probability-`1` formulation of **Main Theorem 1.1**:
`P {ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} = 1`. -/
theorem prob_linearIndependent_eq_one
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    (Q : Measure H) [IsProbabilityMeasure Q]
    (hQ_sep : TopologicalSpace.SeparableSpace Q.support)
    (hQ_supp : Q Q.supportᶜ = 0)
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hac : ∀ k : ℕ,
      P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    P {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} = 1 := by
  have hnull : P {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)}ᶜ = 0 :=
    ae_iff.mp (almost_sure_linearIndependent hH Q hQ_sep hQ_supp hQ he hac)
  have hle1 : P {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hge1 : 1 ≤ P {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P ({ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} ∪
            {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)}ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ P {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} +
            P {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)}ᶜ := measure_union_le _ _
      _ = P {ω : Ω | LinearIndependent ℝ (fun n : ℕ ↦ e n ω)} := by rw [hnull, add_zero]
  exact le_antisymm hle1 hge1

/-- Specialization of **Main Theorem 1.1** to second-countable real inner product spaces. -/
theorem almost_sure_linearIndependent_of_secondCountable
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    (Q : Measure H) [IsProbabilityMeasure Q]
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hac : ∀ k : ℕ,
      P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω) :=
  almost_sure_linearIndependent hH Q inferInstance (Measure.measure_compl_support) hQ he hac

/-- Specialization of **Main Theorem 1.1** to Radon (`InnerRegularCompactLTTop`) Borel
probability measures on arbitrary (possibly non-separable) real inner product spaces. -/
theorem almost_sure_linearIndependent_of_innerRegular
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    (Q : Measure H) [IsProbabilityMeasure Q] [Q.InnerRegularCompactLTTop]
    (hQ : ∀ W : Submodule ℝ H, FiniteDimensional ℝ W → Q (W : Set H) = 0)
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hac : ∀ k : ℕ,
      P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q)) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω) :=
  let hsupp := separableSupport_of_innerRegularCompactLTTop Q
  almost_sure_linearIndependent hH Q hsupp.1 hsupp.2 hQ he hac

end MainTheorem

section Remark2_1

open MeasureTheory

/-- Helper for Remark 2.1: a finite product of `withDensity` measures on `Fin (k + 1) → H`
equals `withDensity` of the product measure with respect to the product of densities. -/
private theorem pi_withDensity_fin {H : Type*} [MeasurableSpace H]
    (Q : Measure H) [IsProbabilityMeasure Q]
    (f : ℕ → H → ℝ≥0∞) (hf_meas : ∀ n : ℕ, Measurable (f n))
    (hf_prob : ∀ n : ℕ, IsProbabilityMeasure (Q.withDensity (f n))) :
    ∀ k : ℕ,
      Measure.pi (fun i : Fin (k + 1) ↦ Q.withDensity (f i.val)) =
        (Measure.pi (fun _ : Fin (k + 1) ↦ Q)).withDensity
          (fun v : Fin (k + 1) → H ↦ ∏ i : Fin (k + 1), f i.val (v i))
  | 0 => by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hprod_meas : Measurable (fun v : Fin 1 → H ↦ ∏ i : Fin 1, f i.val (v i)) :=
      Finset.measurable_fun_prod Finset.univ fun i _ ↦
        (hf_meas i.val).comp (measurable_pi_apply i)
    have hmap_meas : Measurable (fun (x : H) (_ : Fin 1) ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Fin.prod_univ_one,
      withDensity_apply _ (hs 0), measure_pi_fin_one_eq_map,
      setLIntegral_map (MeasurableSet.univ_pi hs) hprod_meas hmap_meas]
    have hpre : (fun (x : H) (_ : Fin 1) ↦ x) ⁻¹' (Set.univ.pi s) = s 0 := by
      ext x
      simp [Set.mem_pi, Fin.forall_fin_one]
    rw [hpre]
    simp
  | k + 1 => by
    have ih := pi_withDensity_fin Q f hf_meas hf_prob k
    have hprod_meas_succ :
        Measurable (fun v : Fin (k + 2) → H ↦ ∏ i : Fin (k + 2), f i.val (v i)) :=
      Finset.measurable_fun_prod Finset.univ fun i _ ↦
        (hf_meas i.val).comp (measurable_pi_apply i)
    have hprod_meas :
        Measurable (fun x : Fin (k + 1) → H ↦ ∏ j : Fin (k + 1), f j.val (x j)) :=
      Finset.measurable_fun_prod Finset.univ fun j _ ↦
        (hf_meas j.val).comp (measurable_pi_apply j)
    refine Measure.pi_eq fun s hs ↦ ?_
    have hpi_init :
        (∏ j : Fin (k + 1), (Q.withDensity (f j.castSucc.val)) (s j.castSucc)) =
          (Measure.pi (fun j : Fin (k + 1) ↦ Q.withDensity (f j.val)))
            (Set.univ.pi fun j : Fin (k + 1) ↦ s j.castSucc) :=
      (Measure.pi_pi (fun j : Fin (k + 1) ↦ Q.withDensity (f j.val)) _).symm
    rw [Fin.prod_univ_castSucc, hpi_init, ih,
      withDensity_apply _ (MeasurableSet.univ_pi hs),
      withDensity_apply (s := Set.univ.pi fun j : Fin (k + 1) ↦ s j.castSucc)
        _ (MeasurableSet.univ_pi fun j ↦ hs j.castSucc),
      withDensity_apply _ (hs (Fin.last (k + 1))),
      measure_pi_finSucc_eq_map_snoc Q (k + 1),
      setLIntegral_map (MeasurableSet.univ_pi hs) hprod_meas_succ measurable_snocProd]
    have hpre : snocProd ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (Fin.init s)) ×ˢ (s (Fin.last (k + 1))) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, snocProd_apply, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_prod, Fin.init_def]
      refine ⟨fun h ↦ ⟨fun j ↦ by simpa [Fin.snoc_castSucc] using h j.castSucc,
          by simpa [Fin.snoc_last] using h (Fin.last (k + 1))⟩,
        fun ⟨hx, hy⟩ i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hy)
          (fun j ↦ by simpa [Fin.snoc_castSucc] using hx j) i⟩
    have hfun : (fun p : (Fin (k + 1) → H) × H ↦
          ∏ i : Fin (k + 2), f i.val (snocProd p i)) =
        fun p : (Fin (k + 1) → H) × H ↦
          (∏ j : Fin (k + 1), f j.val (p.1 j)) * f (k + 1) p.2 := by
      ext ⟨x, y⟩
      simp [snocProd_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hA_meas : MeasurableSet (Set.univ.pi (Fin.init s)) :=
      MeasurableSet.univ_pi fun j ↦ hs j.castSucc
    have hB_meas : MeasurableSet (s (Fin.last (k + 1))) := hs (Fin.last (k + 1))
    rw [hpre, hfun, ← lintegral_indicator (hA_meas.prod hB_meas)]
    have hind_eq :
        ((Set.univ.pi (Fin.init s)) ×ˢ (s (Fin.last (k + 1)))).indicator
          (fun p : (Fin (k + 1) → H) × H ↦
            (∏ j : Fin (k + 1), f j.val (p.1 j)) * f (k + 1) p.2) =
        fun p : (Fin (k + 1) → H) × H ↦
          ((Set.univ.pi (Fin.init s)).indicator
            (fun x : Fin (k + 1) → H ↦ ∏ j : Fin (k + 1), f j.val (x j)) p.1) *
          ((s (Fin.last (k + 1))).indicator (f (k + 1)) p.2) := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ Set.univ.pi (Fin.init s) <;> by_cases hy : y ∈ s (Fin.last (k + 1)) <;>
        simp [hx, hy]
    rw [hind_eq,
      lintegral_prod_mul (hprod_meas.indicator hA_meas).aemeasurable
        ((hf_meas (k + 1)).indicator hB_meas).aemeasurable,
      lintegral_indicator hA_meas, lintegral_indicator hB_meas]
    rfl

private theorem prefix_map_eq_withDensity_prod
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace H] {Q : Measure H} [IsProbabilityMeasure Q]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hindep : ProbabilityTheory.iIndepFun e P)
    (hac : ∀ n : ℕ, P.map (e n) ≪ Q) (k : ℕ) :
    P.map (prefixVec e k) =
      (Measure.pi (fun _ : Fin (k + 1) ↦ Q)).withDensity
        (fun v : Fin (k + 1) → H ↦
          ∏ i : Fin (k + 1), ((P.map (e i.val)).rnDeriv Q) (v i)) := by
  have hindep_fin : ProbabilityTheory.iIndepFun (fun i : Fin (k + 1) ↦ e i.val) P :=
    hindep.precomp Fin.val_injective
  have hpi : P.map (prefixVec e k) = Measure.pi (fun i : Fin (k + 1) ↦ P.map (e i.val)) :=
    hindep_fin.map_fun_eq_pi_map fun i ↦ (he i.val).aemeasurable
  let f : ℕ → H → ℝ≥0∞ := fun n x ↦ (P.map (e n)).rnDeriv Q x
  have hwd : ∀ n : ℕ, Q.withDensity (f n) = P.map (e n) := fun n ↦
    Measure.withDensity_rnDeriv_eq (P.map (e n)) Q (hac n)
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (Q.withDensity (f n)) := fun n ↦
    ⟨by rw [hwd n, Measure.map_apply (he n) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [hpi]
  have hcongr : (fun i : Fin (k + 1) ↦ P.map (e i.val)) =
      fun i : Fin (k + 1) ↦ Q.withDensity (f i.val) :=
    funext fun i ↦ (hwd i.val).symm
  rw [hcongr]
  exact pi_withDensity_fin Q f
    (fun n ↦ Measure.measurable_rnDeriv _ _) hprob k

/-- **Remark 2.1 (part 1)** of `arXiv:2502.18908`:
if `(e_n)_{n ∈ ℕ}` is a mutually independent sequence of `H`-valued random variables
(`iIndepFun e P`) and each marginal law `(e_n)_* P` is absolutely continuous with respect to `Q`,
then for every `k : ℕ`, the joint law `(e_0, ..., e_k)_* P` is absolutely continuous with respect
to `Q^{\otimes (k+1)}`. -/
theorem prefix_map_absolutelyContinuous_pi_of_iIndepFun
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace H] {Q : Measure H} [IsProbabilityMeasure Q]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hindep : ProbabilityTheory.iIndepFun e P)
    (hac : ∀ n : ℕ, P.map (e n) ≪ Q) (k : ℕ) :
    P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q) := by
  rw [prefix_map_eq_withDensity_prod he hindep hac k]
  exact withDensity_absolutelyContinuous _ _

/-- **Remark 2.1 (part 2)** of `arXiv:2502.18908`:
under mutual independence and marginal absolute continuity `(e_n)_* P ≪ Q`, the Radon–Nikodym
derivative of `(e_0, ..., e_u)_* P` with respect to `Q^{\otimes (u+1)}` equals
`Q^{\otimes (u+1)}`-almost everywhere the product of the marginal Radon–Nikodym derivatives
`∏ i, ((e_i)_* P).rnDeriv Q (v i)`. -/
theorem rnDeriv_prefix_map_pi_ae_eq_prod
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace H] {Q : Measure H} [IsProbabilityMeasure Q]
    {e : ℕ → Ω → H} (he : ∀ n : ℕ, Measurable (e n))
    (hindep : ProbabilityTheory.iIndepFun e P)
    (hac : ∀ n : ℕ, P.map (e n) ≪ Q) (u : ℕ) :
    (P.map (prefixVec e u)).rnDeriv (Measure.pi (fun _ : Fin (u + 1) ↦ Q)) =ᵐ[
      Measure.pi (fun _ : Fin (u + 1) ↦ Q)]
        fun v : Fin (u + 1) → H ↦ ∏ i : Fin (u + 1), ((P.map (e i.val)).rnDeriv Q) (v i) := by
  rw [prefix_map_eq_withDensity_prod he hindep hac u]
  refine Measure.rnDeriv_withDensity _ ?_
  exact Finset.measurable_fun_prod Finset.univ fun i _ ↦
    (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i)

end Remark2_1

section JointSatisfiability

open MeasureTheory

private noncomputable def finRatToL2 (p : (k : ℕ) × (Fin k → ℚ)) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ∑ j : Fin p.1, lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (p.2 j : ℝ)

private theorem separableSpace_l2 :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine TopologicalSpace.SeparableSpace.of_denseRange finRatToL2 ?_
  rw [Metric.denseRange_iff]
  intro x ε hε
  have hsum : HasSum (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) x :=
    lp.hasSum_single ENNReal.ofNat_ne_top x
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := Filter.Eventually.exists (hsum (ε / 2) (half_pos hε))
  let N : ℕ := s.sup id
  let K : ℕ := N + 1
  let δ : ℝ := (ε / 2) / ((K : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  choose r hr using fun i : ℕ ↦ exists_rat_near (x i) hδ
  let q : Fin K → ℚ := fun j ↦ if j.val ∈ s then r j.val else 0
  let p : (k : ℕ) × (Fin k → ℚ) := ⟨K, q⟩
  have hsum_s :
      (∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) =
        ∑ j : Fin K, lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val
          (if j.val ∈ s then x j.val else 0) := by
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin K ↦ j.val ∈ s)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val ∉ s),
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (if j.val ∈ s then x j.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hns : j.val ∉ s := (Finset.mem_filter.mp hj).2
      simp [hns]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun (n : ℕ) (hn : n ∈ s) ↦
        (⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩ : Fin K))
      (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      (fun a₁ _ a₂ _ h ↦ Fin.mk.inj h)
      (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
      (fun n hn ↦ by simp [hn])
  have hdiff_le :
      dist (finRatToL2 p) (∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) < ε / 2 := by
    rw [hsum_s, finRatToL2, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin K, (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (q j : ℝ) -
            lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (if j.val ∈ s then x j.val else 0))‖
        ≤ ∑ j : Fin K, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (q j : ℝ) -
            lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (if j.val ∈ s then x j.val else 0)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin K, δ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsub_single :
              lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (q j : ℝ) -
                lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (if j.val ∈ s then x j.val else 0) =
              lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val
                ((q j : ℝ) - (if j.val ∈ s then x j.val else 0)) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, ← lp.single_neg, ← lp.single_add]
          rw [hsub_single, lp.norm_single, Real.norm_eq_abs]
          · by_cases hj : j.val ∈ s
            · simp only [q, hj, ↓reduceIte]
              rw [abs_sub_comm]
              exact le_of_lt (hr j.val)
            · simp [q, hj, le_of_lt hδ]
          · norm_num
      _ = (K : ℝ) * δ := by simp
      _ < ε / 2 := by
          dsimp [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < (K : ℝ) + 1)]
          nlinarith
  refine ⟨p, ?_⟩
  calc dist x (finRatToL2 p)
      ≤ dist x (∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) +
          dist (∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) (finRatToL2 p) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_comm x _, dist_comm _ (finRatToL2 p)]
        exact add_lt_add hs hdiff_le
    _ = ε := add_halves ε

private theorem infinitePi_nat_map_prefixVec
    {H : Type*} [MeasurableSpace H] (Q : Measure H) [IsProbabilityMeasure Q] (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ Q)).map (prefixVec (fun (n : ℕ) (ω : ℕ → H) ↦ ω n) k) =
      Measure.pi (fun _ : Fin (k + 1) ↦ Q) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_prefixVec (fun n ↦ measurable_pi_apply n) k)
    (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set H := fun n ↦ if h : n < k + 1 then s ⟨n, h⟩ else Set.univ
  have hpre : (prefixVec (fun (n : ℕ) (ω : ℕ → H) ↦ ω n) k) ⁻¹' (Set.univ.pi s) =
      (Finset.range (k + 1) : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range, prefixVec_apply, t]
    refine ⟨fun h n hn ↦ by simp [hn, h ⟨n, hn⟩], fun h j ↦ ?_⟩
    simpa [j.isLt] using h j.val j.isLt
  have ht_meas : ∀ n ∈ Finset.range (k + 1), MeasurableSet (t n) := by
    intro n hn
    have hn' : n < k + 1 := Finset.mem_range.mp hn
    dsimp [t]
    rw [dite_eq_left hn']
    exact hs ⟨n, hn'⟩
  rw [hpre, Measure.infinitePi_pi _ ht_meas]
  symm
  refine Finset.prod_bij (fun (j : Fin (k + 1)) _ ↦ j.val)
    (fun j _ ↦ Finset.mem_range.mpr j.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun n hn ↦ ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ ?_)
  simp [t, Nat.lt_succ_iff.mp j.isLt]

/-- **Joint satisfiability witness for Main Theorem 1.1**:
on the infinite-dimensional separable real Hilbert space `H = lp (fun _ : ℕ ↦ ℝ) 2` equipped with
its Borel `σ`-algebra, the Borel probability measure `Q = l2MomentMeasure 0` vanishes on every
finite-dimensional vector subspace of `H`, and the i.i.d. coordinate process `e n ω = ω n` on
`(ℕ → H, Measure.infinitePi (fun _ : ℕ ↦ Q))` satisfies all hypotheses and conclusions of
`almost_sure_linearIndependent`. -/
theorem mainTheorem_joint_satisfiability :
    let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (Q : Measure (lp (fun _ : ℕ ↦ ℝ) 2))
      (e : ℕ → Ω → lp (fun _ : ℕ ↦ ℝ) 2),
      @IsProbabilityMeasure Ω mΩ P ∧
      IsProbabilityMeasure Q ∧
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        FiniteDimensional ℝ W → Q (W : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 0) ∧
      (∀ n : ℕ, @Measurable Ω (lp (fun _ : ℕ ↦ ℝ) 2) mΩ (borel _) (e n)) ∧
      (∀ k : ℕ,
        (@Measure.map Ω (Fin (k + 1) → lp (fun _ : ℕ ↦ ℝ) 2) mΩ _ (prefixVec e k) P) ≪
          Measure.pi (fun _ : Fin (k + 1) ↦ Q)) ∧
      (∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω)) := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
  have _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := separableSpace_l2
  have _ : SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) :=
    UniformSpace.secondCountable_of_separable _
  let Q : Measure (lp (fun _ : ℕ ↦ ℝ) 2) := l2MomentMeasure 0
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_l2MomentMeasure 0
  let Ω := ℕ → lp (fun _ : ℕ ↦ ℝ) 2
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ Q)
  let e : ℕ → Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ω ↦ ω n
  have he : ∀ n : ℕ, Measurable (e n) := fun n ↦ measurable_pi_apply n
  have hac : ∀ k : ℕ, P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q) := fun k ↦ by
    rw [infinitePi_nat_map_prefixVec Q k]
  have hQ : ∀ W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      FiniteDimensional ℝ W → Q (W : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 0 := by
    intro W hW
    have hle : W.toAffineSubspace.direction ≤ W := by
      intro v hv
      have h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ W.toAffineSubspace := W.zero_mem
      simpa using AffineSubspace.vadd_mem_of_mem_direction hv h0
    have hdir : FiniteDimensional ℝ W.toAffineSubspace.direction :=
      FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact l2MomentMeasure_affineSubspace_eq_zero 0 W.toAffineSubspace hdir
  exact ⟨Ω, inferInstance, P, Q, e, inferInstance, inferInstance, infiniteDimensional_l2,
    hQ, he, hac,
    almost_sure_linearIndependent_of_secondCountable infiniteDimensional_l2 Q hQ he hac⟩

private noncomputable def embedNatToRealRaw (x : lp (fun _ : ℕ ↦ ℝ) 2) (r : ℝ) : ℝ :=
  Function.extend (Nat.cast : ℕ → ℝ) (fun n ↦ x n) (fun _ ↦ 0) r

private lemma embedNatToRealRaw_cast (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    embedNatToRealRaw x (n : ℝ) = x n :=
  Nat.cast_injective.extend_apply _ _ n

private lemma embedNatToRealRaw_notMem {x : lp (fun _ : ℕ ↦ ℝ) 2} {r : ℝ}
    (hr : r ∉ Set.range (Nat.cast : ℕ → ℝ)) :
    embedNatToRealRaw x r = 0 :=
  Function.extend_apply' _ _ _ hr

private lemma embedNatToRealRaw_memℓp (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (embedNatToRealRaw x) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  simp only [ENNReal.toReal_ofNat]
  have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := x.2.summable hp
  have hsub : Summable (fun s : Set.range (Nat.cast : ℕ → ℝ) ↦
      ‖embedNatToRealRaw x s.1‖ ^ (2 : ℝ)) := by
    let e : ℕ ≃ Set.range (Nat.cast : ℕ → ℝ) := Equiv.ofInjective Nat.cast Nat.cast_injective
    refine (e.summable_iff).mp ?_
    refine hx.congr fun n ↦ ?_
    change ‖x n‖ ^ (2 : ℝ) = ‖embedNatToRealRaw x (n : ℝ)‖ ^ (2 : ℝ)
    rw [embedNatToRealRaw_cast]
  refine (summable_subtype_iff_indicator
    (f := fun r ↦ ‖embedNatToRealRaw x r‖ ^ (2 : ℝ))).mp hsub |>.congr fun r ↦ ?_
  by_cases hr : r ∈ Set.range (Nat.cast : ℕ → ℝ)
  · simp [hr]
  · simp [hr, embedNatToRealRaw_notMem hr]

private noncomputable def embedNatToReal :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℝ ↦ ℝ) 2 where
  toFun x := ⟨embedNatToRealRaw x, embedNatToRealRaw_memℓp x⟩
  map_add' x y := by
    ext r
    rw [lp.coeFn_add, Pi.add_apply]
    change embedNatToRealRaw (x + y) r = embedNatToRealRaw x r + embedNatToRealRaw y r
    by_cases hr : r ∈ Set.range (Nat.cast : ℕ → ℝ)
    · obtain ⟨n, rfl⟩ := hr
      simp [embedNatToRealRaw_cast]
    · simp [embedNatToRealRaw_notMem hr]
  map_smul' c x := by
    ext r
    rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change embedNatToRealRaw (c • x) r = c * embedNatToRealRaw x r
    by_cases hr : r ∈ Set.range (Nat.cast : ℕ → ℝ)
    · obtain ⟨n, rfl⟩ := hr
      simp [embedNatToRealRaw_cast]
    · simp [embedNatToRealRaw_notMem hr]
  norm_map' x := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hnorm_pow : ∀ {α : Type} (y : lp (fun _ : α ↦ ℝ) 2),
        ‖y‖ ^ (2 : ℝ) = ∑' a : α, ‖y a‖ ^ (2 : ℝ) := by
      intro α y
      simpa using lp.norm_rpow_eq_tsum hp y
    have htsum : (∑' r : ℝ, ‖embedNatToRealRaw x r‖ ^ (2 : ℝ)) =
        ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
      have hsupp : Function.support (fun r : ℝ ↦ ‖embedNatToRealRaw x r‖ ^ (2 : ℝ)) ⊆
          Set.range (Nat.cast : ℕ → ℝ) := by
        intro r hr
        by_contra hnr
        apply hr
        simp [embedNatToRealRaw_notMem hnr]
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let e : ℕ ≃ Set.range (Nat.cast : ℕ → ℝ) := Equiv.ofInjective Nat.cast Nat.cast_injective
      rw [← e.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      change ‖embedNatToRealRaw x (n : ℝ)‖ ^ (2 : ℝ) = ‖x n‖ ^ (2 : ℝ)
      rw [embedNatToRealRaw_cast]
    have hsq : ‖(⟨embedNatToRealRaw x, embedNatToRealRaw_memℓp x⟩ :
        lp (fun _ : ℝ ↦ ℝ) 2)‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
      rw [hnorm_pow _, hnorm_pow x]
      exact htsum
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp hsq

private theorem not_secondCountable_l2_real :
    ¬ SecondCountableTopology (lp (fun _ : ℝ ↦ ℝ) 2) := by
  intro hsc
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℝ ↦ ℝ) 2) := inferInstance
  obtain ⟨D, hD_count, hD_dense⟩ := hsep.exists_countable_dense
  have hball : ∀ r : ℝ, ∃ d ∈ D,
      dist (lp.single (E := fun _ : ℝ ↦ ℝ) 2 r (1 : ℝ)) d < (1 / 2 : ℝ) := by
    intro r
    have hne : (Metric.ball (lp.single (E := fun _ : ℝ ↦ ℝ) 2 r (1 : ℝ)) (1 / 2) ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty _ Metric.isOpen_ball
        ⟨_, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
    rcases hne with ⟨d, hdB, hdD⟩
    exact ⟨d, hdD, by simpa [Metric.mem_ball, dist_comm] using hdB⟩
  choose d hdD hdball using hball
  have hinj : Function.Injective d := by
    intro r s hrs
    by_contra hne
    have hdist_single :
        dist (lp.single (E := fun _ : ℝ ↦ ℝ) 2 r (1 : ℝ))
          (lp.single (E := fun _ : ℝ ↦ ℝ) 2 s (1 : ℝ)) ≥ 1 := by
      rw [dist_eq_norm]
      have hcoord : (lp.single (E := fun _ : ℝ ↦ ℝ) 2 r (1 : ℝ) -
          lp.single (E := fun _ : ℝ ↦ ℝ) 2 s (1 : ℝ)) r = 1 := by
        simp [lp.single_apply, hne]
      have hle : ‖(lp.single (E := fun _ : ℝ ↦ ℝ) 2 r (1 : ℝ) -
          lp.single (E := fun _ : ℝ ↦ ℝ) 2 s (1 : ℝ)) r‖ ≤
          ‖lp.single (E := fun _ : ℝ ↦ ℝ) 2 r (1 : ℝ) -
          lp.single (E := fun _ : ℝ ↦ ℝ) 2 s (1 : ℝ)‖ :=
        lp.norm_apply_le_norm (by norm_num) _ r
      simpa [hcoord] using hle
    have htri : dist (lp.single (E := fun _ : ℝ ↦ ℝ) 2 r (1 : ℝ))
        (lp.single (E := fun _ : ℝ ↦ ℝ) 2 s (1 : ℝ)) < 1 := by
      calc dist (lp.single (E := fun _ : ℝ ↦ ℝ) 2 r (1 : ℝ))
            (lp.single (E := fun _ : ℝ ↦ ℝ) 2 s (1 : ℝ))
          ≤ dist (lp.single (E := fun _ : ℝ ↦ ℝ) 2 r (1 : ℝ)) (d r) +
              dist (d r) (lp.single (E := fun _ : ℝ ↦ ℝ) 2 s (1 : ℝ)) :=
            dist_triangle _ _ _
        _ = dist (lp.single (E := fun _ : ℝ ↦ ℝ) 2 r (1 : ℝ)) (d r) +
              dist (lp.single (E := fun _ : ℝ ↦ ℝ) 2 s (1 : ℝ)) (d s) := by
            rw [hrs, dist_comm (d s) _]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hdball r) (hdball s)
        _ = 1 := by norm_num
    linarith
  have hcount : Countable ℝ := by
    let f : ℝ → D := fun r ↦ ⟨d r, hdD r⟩
    have hf : Function.Injective f := fun r s h ↦ hinj (congr_arg Subtype.val h)
    have : Countable D := hD_count.to_subtype
    exact hf.countable
  exact not_countable hcount

/-- **Non-separable joint satisfiability witness for Main Theorem 1.1**:
on the non-separable infinite-dimensional real Hilbert space `H = lp (fun _ : ℝ ↦ ℝ) 2`,
pushing forward `l2MomentMeasure 0` along the isometric embedding `lp (ℕ → ℝ) 2 →ₗᵢ[ℝ] lp (ℝ → ℝ) 2`
yields a Borel probability measure `Q` with separable conull support satisfying all hypotheses and
conclusions of `almost_sure_linearIndependent`. -/
theorem nonseparable_joint_satisfiability :
    let : MeasurableSpace (lp (fun _ : ℝ ↦ ℝ) 2) := borel _
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (Q : Measure (lp (fun _ : ℝ ↦ ℝ) 2))
      (e : ℕ → Ω → lp (fun _ : ℝ ↦ ℝ) 2),
      @IsProbabilityMeasure Ω mΩ P ∧
      IsProbabilityMeasure Q ∧
      ¬ FiniteDimensional ℝ (lp (fun _ : ℝ ↦ ℝ) 2) ∧
      ¬ SecondCountableTopology (lp (fun _ : ℝ ↦ ℝ) 2) ∧
      TopologicalSpace.SeparableSpace Q.support ∧
      Q Q.supportᶜ = 0 ∧
      (∀ W : Submodule ℝ (lp (fun _ : ℝ ↦ ℝ) 2),
        FiniteDimensional ℝ W → Q (W : Set (lp (fun _ : ℝ ↦ ℝ) 2)) = 0) ∧
      (∀ n : ℕ, @Measurable Ω (lp (fun _ : ℝ ↦ ℝ) 2) mΩ (borel _) (e n)) ∧
      (∀ k : ℕ,
        (@Measure.map Ω (Fin (k + 1) → lp (fun _ : ℝ ↦ ℝ) 2) mΩ _ (prefixVec e k) P) ≪
          Measure.pi (fun _ : Fin (k + 1) ↦ Q)) ∧
      (∀ᵐ ω ∂P, LinearIndependent ℝ (fun n : ℕ ↦ e n ω)) := by
  let _ : MeasurableSpace (lp (fun _ : ℝ ↦ ℝ) 2) := borel _
  have _ : BorelSpace (lp (fun _ : ℝ ↦ ℝ) 2) := ⟨rfl⟩
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
  have _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have _ : IsProbabilityMeasure (l2MomentMeasure 0) := isProbabilityMeasure_l2MomentMeasure 0
  let Q : Measure (lp (fun _ : ℝ ↦ ℝ) 2) := (l2MomentMeasure 0).map embedNatToReal
  have _ : IsProbabilityMeasure Q := inferInstance
  let K : Set (lp (fun _ : ℝ ↦ ℝ) 2) :=
    (embedNatToReal ∘ l2MomentVec 0) '' Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K :=
    isCompact_Icc.image (embedNatToReal.continuous.comp (continuous_l2MomentVec 0))
  have hQK_compl : Q Kᶜ = 0 := by
    rw [Measure.map_apply embedNatToReal.continuous.measurable hK_comp.isClosed.measurableSet.compl,
      l2MomentMeasure_eq_map 0, Measure.map_apply (continuous_l2MomentVec 0).measurable
      (hK_comp.isClosed.measurableSet.compl.preimage embedNatToReal.continuous.measurable)]
    have hpre : l2MomentVec 0 ⁻¹' (embedNatToReal ⁻¹' Kᶜ) ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro ht hmem
      exact ht ⟨t, hmem, rfl⟩
    rw [Measure.restrict_apply
      ((continuous_l2MomentVec 0).measurable
        (hK_comp.isClosed.measurableSet.compl.preimage embedNatToReal.continuous.measurable)),
      hpre, measure_empty]
  have hsupp_sub : Q.support ⊆ K := Measure.support_subset_of_isClosed hK_comp.isClosed hQK_compl
  have hK_sep : TopologicalSpace.SeparableSpace K := hK_comp.isSeparable.separableSpace
  have : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  have hQ_sep : TopologicalSpace.SeparableSpace Q.support := by
    let f : Q.support → K := Set.inclusion hsupp_sub
    have hf_ind : Topology.IsInducing f :=
      Topology.IsInducing.of_comp (continuous_subtype_val.subtype_mk _)
        continuous_subtype_val Topology.IsInducing.subtypeVal
    have : SecondCountableTopology Q.support := hf_ind.secondCountableTopology
    exact inferInstance
  have hQ_supp : Q Q.supportᶜ = 0 := by
    let B : Set (lp (fun _ : ℝ ↦ ℝ) 2) := K ∩ Q.supportᶜ
    have hB_img : (Subtype.val : K → lp (fun _ : ℝ ↦ ℝ) 2) ''
        ((Subtype.val : K → lp (fun _ : ℝ ↦ ℝ) 2) ⁻¹' Q.supportᶜ) = B :=
      Subtype.image_preimage_coe K Q.supportᶜ
    have hB_lind : IsLindelof B := by
      rw [← hB_img]
      exact (HereditarilyLindelofSpace.isLindelof _).image continuous_subtype_val
    have hB_ae : Bᶜ ∈ ae Q := by
      refine hB_lind.compl_mem_sets_of_nhdsWithin fun x hx ↦ ?_
      obtain ⟨U, hU_nhds, hU_zero⟩ := Measure.notMem_support_iff_exists.mp hx.2
      exact ⟨U, nhdsWithin_le_nhds hU_nhds, compl_mem_ae_iff.mpr hU_zero⟩
    have hB_null : Q B = 0 := by simpa [compl_mem_ae_iff] using hB_ae
    have hsub : Q.supportᶜ ⊆ B ∪ Kᶜ := fun x hx ↦ by
      by_cases hxK : x ∈ K
      · exact Or.inl ⟨hxK, hx⟩
      · exact Or.inr hxK
    exact le_antisymm
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hB_null, hQK_compl])))
      bot_le
  have hH_inf : ¬ FiniteDimensional ℝ (lp (fun _ : ℝ ↦ ℝ) 2) := by
    intro hfin
    exact not_secondCountable_l2_real inferInstance
  have hQ : ∀ W : Submodule ℝ (lp (fun _ : ℝ ↦ ℝ) 2),
      FiniteDimensional ℝ W → Q (W : Set (lp (fun _ : ℝ ↦ ℝ) 2)) = 0 := by
    intro W hW
    have hW_closed : IsClosed (W : Set (lp (fun _ : ℝ ↦ ℝ) 2)) :=
      Submodule.isClosed_of_finiteDimensional W
    rw [Measure.map_apply embedNatToReal.continuous.measurable hW_closed.measurableSet]
    let W₀ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := W.comap embedNatToReal.toLinearMap
    have hW₀_fin : FiniteDimensional ℝ W₀ :=
      FiniteDimensional.of_injective
        ((embedNatToReal.toLinearMap.comp (Submodule.subtype W₀)).codRestrict W fun x ↦ x.2)
        (fun a b hab ↦ Subtype.ext (embedNatToReal.injective (congr_arg Subtype.val hab)))
    have hpre : embedNatToReal ⁻¹' (W : Set (lp (fun _ : ℝ ↦ ℝ) 2)) =
        (W₀.toAffineSubspace : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := rfl
    have hdir : FiniteDimensional ℝ W₀.toAffineSubspace.direction := by
      have hle : W₀.toAffineSubspace.direction ≤ W₀ := by
        intro v hv
        have h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ W₀.toAffineSubspace := W₀.zero_mem
        simpa using AffineSubspace.vadd_mem_of_mem_direction hv h0
      exact FiniteDimensional.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle)
    rw [hpre]
    exact l2MomentMeasure_affineSubspace_eq_zero 0 W₀.toAffineSubspace hdir
  let Ω := ℕ → lp (fun _ : ℝ ↦ ℝ) 2
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ Q)
  let e : ℕ → Ω → lp (fun _ : ℝ ↦ ℝ) 2 := fun n ω ↦ ω n
  have he : ∀ n : ℕ, Measurable (e n) := fun n ↦ measurable_pi_apply n
  have hac : ∀ k : ℕ, P.map (prefixVec e k) ≪ Measure.pi (fun _ : Fin (k + 1) ↦ Q) := fun k ↦ by
    rw [infinitePi_nat_map_prefixVec Q k]
  exact ⟨Ω, inferInstance, P, Q, e, inferInstance, inferInstance, hH_inf,
    not_secondCountable_l2_real, hQ_sep, hQ_supp, hQ, he, hac,
    almost_sure_linearIndependent hH_inf Q hQ_sep hQ_supp hQ he hac⟩

end JointSatisfiability

end

end Papers.arxiv_2502_18908
