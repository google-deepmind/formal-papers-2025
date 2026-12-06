module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.GenUStatDefs
public import Papers.arxiv_2509_12356.HoeffdingDecomp

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Measurability, Degeneracy, and $L^2$ Orthogonality of Hoeffding Kernels

Measurability, square-integrability, permutation symmetry, canonical degeneracy, and pairwise $L^2$
orthogonality of generalized Hoeffding kernels $h_s^{(i)}$ and $h_s^{(s)} - \theta_s$.

## Main declarations

- `measurable_hoeffdingCondProj`, `measurable_hoeffdingKernel`, `measurable_hoeffdingTopKernelZero`,
  `memLp_hoeffdingKernel`, `memLp_hoeffdingTopKernelZero`: measurability and $L^2$ integrability.
- `isSymmetricKernel_hoeffdingKernel`: permutation invariance of $h_s^{(i)}$.
- `integral_comp_hasLaw`: change-of-variables integration helper via `HasLaw`.
- `ae_integral_piSplitAt_hoeffdingKernel_eq_zero`, `integral_hoeffdingKernel_eq_zero`,
  `integral_hoeffdingTopKernelZero`: canonical degeneracy and zero expectation.
- `integral_hoeffdingKernel_mul_eq_zero_of_ne`, `integral_hoeffdingKernel_mul_eq_zero_of_lt`,
  `integral_hoeffdingKernel_mul_hoeffdingTopKernelZero_eq_zero`,
  `integral_hoeffdingTopKernelZero_mul_eq_zero_of_ne`: pairwise $L^2$ orthogonality under
  `IsCompleteGenUStatDesign`.

## Source correspondence

From `arXiv:2509.12356` (`Parts/Main_GenUStat.tex`, `def:gen_HDecomp`, `eq:Var_decomp`) under
standard Lean axioms.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2509_12356

/-! ### 4. Measurability, Square-Integrability, Symmetry, Degeneracy, and Orthogonality -/

section OrthogonalityAndVariance

lemma sum_orderEmb_comp_perm {α : Type*} {j i : ℕ} (f : (Fin j → α) → ℝ)
    (hf : IsSymmetricKernel f) (perm : Equiv.Perm (Fin i)) (x : Fin i → α) :
    ∑ e : Fin j ↪o Fin i, f ((x ∘ perm) ∘ e) = ∑ e : Fin j ↪o Fin i, f (x ∘ e) := by
  classical
  have hcard : ∀ e : Fin j ↪o Fin i, (Finset.univ.image (perm ∘ e)).card = j := fun e ↦ by
    rw [Finset.card_image_of_injective _ (perm.injective.comp e.injective),
      Finset.card_univ, Fintype.card_fin]
  let phi : (Fin j ↪o Fin i) → (Fin j ↪o Fin i) :=
    fun e ↦ (Finset.univ.image (perm ∘ e)).orderEmbOfFin (hcard e)
  have hinj : Function.Injective phi := fun e₁ e₂ hEq ↦ by
    have himg : Finset.univ.image (perm ∘ e₁) = Finset.univ.image (perm ∘ e₂) := by
      simpa only [phi, ← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Finset.range_orderEmbOfFin] using
          congrArg (fun g : Fin j ↪o Fin i ↦ Finset.univ.image g) hEq
    exact orderEmb_eq_of_image_eq <| by
      ext a
      simpa only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
        perm.injective.eq_iff] using Finset.ext_iff.mp himg (perm a)
  refine Fintype.sum_bijective phi ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
    _ _ fun e ↦ ?_
  have he'_rng : Set.range (phi e) = Set.range (perm ∘ e) := by
    simpa only [phi, Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      Finset.range_orderEmbOfFin (Finset.univ.image (perm ∘ e)) (hcard e)
  have hbij : ∀ a : Fin j, ∃ b : Fin j, (phi e) b = perm (e a) := fun a ↦ by
    change perm (e a) ∈ Set.range (phi e); rw [he'_rng]; exact ⟨a, rfl⟩
  let τFun : Fin j → Fin j := fun a ↦ Classical.choose (hbij a)
  have hτFun : ∀ a, (phi e) (τFun a) = perm (e a) := fun a ↦ Classical.choose_spec (hbij a)
  let τ : Equiv.Perm (Fin j) := Equiv.ofBijective τFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a₁ a₂ hEq ↦ e.injective
      (perm.injective ((hτFun a₁).symm.trans ((congrArg (phi e) hEq).trans (hτFun a₂)))), rfl⟩)
  rw [show (x ∘ perm) ∘ e = (x ∘ phi e) ∘ τ from funext fun a ↦ congrArg x (hτFun a).symm]
  exact hf τ (x ∘ phi e)

lemma memLp_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    Integrable (fun ω ↦ f ω * g ω) ρ :=
  hf.integrable_mul hg

lemma memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {p : ℝ≥0∞} (t : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ t, MemLp (f i) p ρ) :
    MemLp (fun x ↦ ∑ i ∈ t, f i x) p ρ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    (t : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ t, Integrable (f i) ρ) :
    Integrable (fun x ↦ ∑ i ∈ t, f i x) ρ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    (t : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ t, Integrable (f i) ρ) :
    ∫ x, ∑ i ∈ t, f i x ∂ρ = ∑ i ∈ t, ∫ x, f i x ∂ρ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma integral_comp_hasLaw {Ω δ : Type*} [MeasurableSpace Ω] [MeasurableSpace δ]
    {P : Measure Ω} {ρ : Measure δ} {f : Ω → δ} (hlaw : HasLaw f ρ P)
    {g : δ → ℝ} (hg : AEStronglyMeasurable g ρ) :
    ∫ ω, g (f ω) ∂P = ∫ y, g y ∂ρ := by
  rw [← hlaw.map_eq, MeasureTheory.integral_map hlaw.aemeasurable (hlaw.map_eq ▸ hg)]

lemma integral_sum_mul_sum_eq {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (t : Finset κ) {f : ι → Ω → ℝ} {g : κ → Ω → ℝ}
    (hfg : ∀ i ∈ s, ∀ j ∈ t, Integrable (fun ω ↦ f i ω * g j ω) P) :
    ∫ ω, (∑ i ∈ s, f i ω) * (∑ j ∈ t, g j ω) ∂P =
      ∑ i ∈ s, ∑ j ∈ t, ∫ ω, f i ω * g j ω ∂P := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finset_sum_fun s fun i hi ↦
    integrable_finset_sum_fun t fun j hj ↦ hfg i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ integral_finset_sum_fun t fun j hj ↦ hfg i hi j hj

lemma integral_sum_mul_sum_eq_zero {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (t : Finset κ) {f : ι → Ω → ℝ} {g : κ → Ω → ℝ}
    (hfg : ∀ i ∈ s, ∀ j ∈ t, Integrable (fun ω ↦ f i ω * g j ω) P)
    (horth : ∀ i ∈ s, ∀ j ∈ t, ∫ ω, f i ω * g j ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, f i ω) * (∑ j ∈ t, g j ω) ∂P = 0 := by
  rw [integral_sum_mul_sum_eq s t hfg]
  exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ horth i hi j hj

lemma integral_sum_sq_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf2 : ∀ i ∈ s, MemLp (f i) 2 P)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, f i ω * f j ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, (f i ω) ^ 2 ∂P := by
  simp_rw [sq]
  rw [integral_sum_mul_sum_eq s s fun i hi j hj ↦ memLp_mul_integrable (hf2 i hi) (hf2 j hj)]
  exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_eq_single i
    (fun j hj hne ↦ horth i hi j hj hne.symm) (fun hi' ↦ absurd hi hi')

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma measurePreserving_joinTuple (μ : Measure α) [SigmaFinite μ] {s i : ℕ} (hi : i ≤ s) :
    MeasurePreserving (fun p : (Fin i → α) × (Fin (s - i) → α) ↦ joinTuple hi p.1 p.2)
      ((Measure.pi fun _ : Fin i ↦ μ).prod (Measure.pi fun _ : Fin (s - i) ↦ μ))
      (Measure.pi fun _ : Fin s ↦ μ) := by
  let eSum : Fin i ⊕ Fin (s - i) ≃ Fin s := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hi))
  convert (measurePreserving_piCongrLeft (fun _ : Fin s ↦ μ) eSum).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin i ⊕ Fin (s - i) ↦ μ)).symm using 1
  ext ⟨x, y⟩ k
  by_cases hk : (k : ℕ) < i
  · have h1 : k = Fin.castLE hi ⟨k, hk⟩ := Fin.ext rfl
    have h2 : k = eSum (Sum.inl ⟨k, hk⟩) := Fin.ext (by simp [eSum, finSumFinEquiv_apply_left])
    conv_lhs => rw [h1, joinTuple_castAdd]
    conv_rhs =>
      rw [h2]
      change Equiv.piCongrLeft (fun _ : Fin s ↦ α) eSum
        ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ α).symm (x, y)) _
      rw [Equiv.piCongrLeft_apply_apply]
    rfl
  · have hk' : k - i < s - i := by omega
    have h1 : k = Fin.cast (Nat.add_sub_cancel' hi) (Fin.natAdd i ⟨k - i, hk'⟩) :=
      Fin.ext (by simp [Nat.add_sub_of_le (not_lt.mp hk)])
    have h2 : k = eSum (Sum.inr ⟨k - i, hk'⟩) :=
      Fin.ext (by simp [eSum, finSumFinEquiv_apply_right, Nat.add_sub_of_le (not_lt.mp hk)])
    conv_lhs => rw [h1, joinTuple_natAdd]
    conv_rhs =>
      rw [h2]
      change Equiv.piCongrLeft (fun _ : Fin s ↦ α) eSum
        ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ α).symm (x, y)) _
      rw [Equiv.piCongrLeft_apply_apply]
    rfl

lemma measurePreserving_joinTuple_prod (μ : Measure α) (ν : Measure β)
    [SigmaFinite μ] [SFinite ν] {s i : ℕ} (hi : i ≤ s) :
    MeasurePreserving (fun q : (Fin i → α) × ((Fin (s - i) → α) × β) ↦
        (joinTuple hi q.1 q.2.1, q.2.2))
      ((Measure.pi fun _ : Fin i ↦ μ).prod ((Measure.pi fun _ : Fin (s - i) ↦ μ).prod ν))
      ((Measure.pi fun _ : Fin s ↦ μ).prod ν) :=
  ((measurePreserving_joinTuple μ hi).prod (MeasurePreserving.id ν)).comp
    (measurePreserving_prodAssoc (Measure.pi fun _ : Fin i ↦ μ)
      (Measure.pi fun _ : Fin (s - i) ↦ μ) ν).symm

private def piSplitAtMeasEquiv {ι : Type*} [DecidableEq ι] (γ : Type*)
    [MeasurableSpace γ] (i₀ : ι) : (ι → γ) ≃ᵐ γ × ({j : ι // j ≠ i₀} → γ) where
  toEquiv := Equiv.piSplitAt i₀ (fun _ ↦ γ)
  measurable_toFun :=
    (measurable_pi_apply i₀).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simpa [funext_iff, Equiv.piSplitAt_symm_apply] using measurable_fst (α := γ)
    · have hfun : (fun x : γ × ({k : ι // k ≠ i₀} → γ) ↦
          (Equiv.piSplitAt i₀ (fun _ ↦ γ)).symm x j) = fun x ↦ x.2 ⟨j, hj⟩ :=
        funext fun x ↦ by simp [Equiv.piSplitAt_symm_apply, hj]
      rw [hfun]; exact (measurable_pi_apply (⟨j, hj⟩ : {k : ι // k ≠ i₀})).comp measurable_snd

private lemma measurePreserving_piSplitAt_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure α) [SigmaFinite μ] (i₀ : ι) :
    MeasurePreserving (Equiv.piSplitAt i₀ (fun _ ↦ α)).symm
      (μ.prod (Measure.pi fun _ : {j : ι // j ≠ i₀} ↦ μ)) (Measure.pi fun _ : ι ↦ μ) :=
  (TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ μ) i₀).symm (piSplitAtMeasEquiv α i₀)

private lemma measurePreserving_snoc (μ : Measure α) [SigmaFinite μ] (m : ℕ) :
    MeasurePreserving (fun p : (Fin m → α) × α ↦ Fin.snoc p.1 p.2)
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ) (Measure.pi fun _ : Fin (m + 1) ↦ μ) := by
  have h1 := ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm).comp
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin m ↦ μ) (ν := μ))
  convert h1 using 1
  ext ⟨y, a⟩ k
  change @Fin.snoc m (fun _ : Fin (m + 1) ↦ α) y a k =
    @Fin.insertNth m (fun _ : Fin (m + 1) ↦ α) (Fin.last m) a y k
  refine Fin.lastCases (by simp) (fun i ↦ ?_) k
  rw [Fin.snoc_castSucc, show i.castSucc = (Fin.last m).succAbove i from
    (congrFun Fin.succAbove_last i).symm, Fin.insertNth_apply_succAbove]

private lemma measurePreserving_cons_cast (μ : Measure α) [SigmaFinite μ] {s m : ℕ}
    (hm1 : m + 1 ≤ s) :
    MeasurePreserving (fun p : α × (Fin (s - (m + 1)) → α) ↦
        Fin.cons p.1 p.2 ∘ Fin.cast (show s - m = (s - (m + 1)) + 1 by omega))
      (μ.prod (Measure.pi fun _ : Fin (s - (m + 1)) ↦ μ))
      (Measure.pi fun _ : Fin (s - m) ↦ μ) := by
  have hcons : MeasurePreserving (fun p : α × (Fin (s - (m + 1)) → α) ↦ Fin.cons p.1 p.2)
      (μ.prod (Measure.pi fun _ : Fin (s - (m + 1)) ↦ μ))
      (Measure.pi fun _ : Fin ((s - (m + 1)) + 1) ↦ μ) := by
    convert (measurePreserving_piFinSuccAbove (fun _ : Fin ((s - (m + 1)) + 1) ↦ μ) 0).symm using 1
    ext ⟨a, z⟩ k; exact congrFun (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons a z).symm k
  let eC : Fin ((s - (m + 1)) + 1) ≃ Fin (s - m) :=
    finCongr (show (s - (m + 1)) + 1 = s - m by omega)
  convert (measurePreserving_piCongrLeft (fun _ : Fin (s - m) ↦ μ) eC).comp hcons using 1
  ext ⟨a, z⟩ k
  change @Fin.cons (s - (m + 1)) (fun _ ↦ α) a z (eC.symm k) =
    Equiv.piCongrLeft (fun _ : Fin (s - m) ↦ α) eC (@Fin.cons (s - (m + 1)) (fun _ ↦ α) a z) k
  conv_rhs => rw [← eC.apply_symm_apply k, Equiv.piCongrLeft_apply_apply]

/-! #### 4a. Measurability, $L^2$ Integrability, and Symmetry -/

theorem measurable_hoeffdingCondProj (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SFinite ν]
    {s : ℕ} {h : (Fin s → α) → β → ℝ} (hh : Measurable (Function.uncurry h)) (i : ℕ) :
    Measurable (hoeffdingCondProj μ ν s h i) := by
  by_cases hi : i ≤ s
  · rw [show hoeffdingCondProj μ ν s h i = fun x ↦
      (∫ p : (Fin (s - i) → α) × β, h (joinTuple hi x p.1) p.2
          ∂((Measure.pi fun _ : Fin (s - i) ↦ μ).prod ν)) - genKernelMean μ ν s h
      from funext (hoeffdingCondProj_of_le μ ν hi h)]
    have hm : Measurable (Function.uncurry
        fun (x : Fin i → α) (p : (Fin (s - i) → α) × β) ↦ h (joinTuple hi x p.1) p.2) :=
      hh.comp (((measurable_joinTuple hi).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable.sub measurable_const
  · rw [show hoeffdingCondProj μ ν s h i = fun _ ↦ 0 from
      funext (hoeffdingCondProj_of_gt μ ν (not_le.mp hi) h)]
    exact measurable_const

theorem measurable_hoeffdingKernel (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SFinite ν]
    {s : ℕ} {h : (Fin s → α) → β → ℝ} (hh : Measurable (Function.uncurry h)) (i : ℕ) :
    Measurable (hoeffdingKernel μ ν s h i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | m
    · rw [show hoeffdingKernel μ ν s h 0 = fun _ ↦ 0 from funext (hoeffdingKernel_zero μ ν s h)]
      exact measurable_const
    · rw [show hoeffdingKernel μ ν s h (m + 1) = fun x ↦ hoeffdingCondProj μ ν s h (m + 1) x -
        ∑ j ∈ Finset.Ico 1 (m + 1), ∑ e : Fin j ↪o Fin (m + 1), hoeffdingKernel μ ν s h j (x ∘ e)
        from funext (hoeffdingKernel_succ μ ν s h m)]
      exact (measurable_hoeffdingCondProj μ ν hh (m + 1)).sub
        (Finset.measurable_sum _ fun j hj ↦ Finset.measurable_sum _ fun e _ ↦
          (ih j (Finset.mem_Ico.mp hj).2).comp
            (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (e a)))

theorem measurable_hoeffdingTopKernel (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SFinite ν]
    {s : ℕ} {h : (Fin s → α) → β → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (hoeffdingTopKernel μ ν s h)) := by
  have hfun : Function.uncurry (hoeffdingTopKernel μ ν s h) = fun p : (Fin s → α) × β ↦
      h p.1 p.2 - ∑ j ∈ Finset.Ico 1 s, ∑ e : Fin j ↪o Fin s,
        hoeffdingKernel μ ν s h j (p.1 ∘ e) := by
    ext ⟨x, w⟩; exact hoeffdingTopKernel_def μ ν s h x w
  rw [hfun]
  exact hh.sub (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun e _ ↦
    (measurable_hoeffdingKernel μ ν hh j).comp
      ((measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (e a)).comp measurable_fst))

theorem measurable_hoeffdingTopKernelZero (μ : Measure α) (ν : Measure β) [SigmaFinite μ]
    [SFinite ν] {s : ℕ} {h : (Fin s → α) → β → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (hoeffdingTopKernelZero μ ν s h)) := by
  have hfun : Function.uncurry (hoeffdingTopKernelZero μ ν s h) = fun p : (Fin s → α) × β ↦
      Function.uncurry (hoeffdingTopKernel μ ν s h) p - genKernelMean μ ν s h := by
    ext ⟨x, w⟩; exact hoeffdingTopKernelZero_def μ ν s h x w
  rw [hfun]
  exact (measurable_hoeffdingTopKernel μ ν hh).sub measurable_const

theorem memLp_hoeffdingCondProj (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) (i : ℕ) :
    MemLp (hoeffdingCondProj μ ν s h i) 2 (Measure.pi fun _ : Fin i ↦ μ) := by
  by_cases hi : i ≤ s
  · let π_i := Measure.pi fun _ : Fin i ↦ μ
    let π_si := Measure.pi fun _ : Fin (s - i) ↦ μ
    let F : (Fin i → α) × ((Fin (s - i) → α) × β) → ℝ :=
      fun q ↦ h (joinTuple hi q.1 q.2.1) q.2.2 - genKernelMean μ ν s h
    have hF2 : MemLp F 2 (π_i.prod (π_si.prod ν)) :=
      (hh2.comp_measurePreserving (measurePreserving_joinTuple_prod μ ν hi)).sub
        (memLp_const (genKernelMean μ ν s h))
    have hae : ∀ᵐ x ∂π_i, (hoeffdingCondProj μ ν s h i x) ^ 2 ≤
        ∫ p : (Fin (s - i) → α) × β, (F (x, p)) ^ 2 ∂(π_si.prod ν) := by
      filter_upwards [(hF2.integrable one_le_two).prod_right_ae, hF2.integrable_sq.prod_right_ae]
        with x hx1 hxsq
      rw [hoeffdingCondProj_of_le μ ν hi]
      have hsub : (∫ p, h (joinTuple hi x p.1) p.2 ∂(π_si.prod ν)) - genKernelMean μ ν s h =
          ∫ p, F (x, p) ∂(π_si.prod ν) := by
        have hx0 : Integrable (fun p : (Fin (s - i) → α) × β ↦ h (joinTuple hi x p.1) p.2)
            (π_si.prod ν) :=
          (hx1.add (integrable_const (genKernelMean μ ν s h))).congr
            (Eventually.of_forall fun p ↦ by simp [F])
        rw [integral_sub hx0 (integrable_const _), integral_const, probReal_univ, one_smul]
      rw [hsub]
      have hv := variance_nonneg (fun p ↦ F (x, p)) (π_si.prod ν)
      rw [variance_eq_sub ((memLp_two_iff_integrable_sq hx1.aestronglyMeasurable).mpr hxsq)] at hv
      simpa only [Pi.pow_apply, sub_nonneg] using hv
    have hm : AEStronglyMeasurable (hoeffdingCondProj μ ν s h i) π_i :=
      (measurable_hoeffdingCondProj μ ν hh_meas i).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).mpr
      (hF2.integrable_sq.integral_prod_left.mono' (hm.pow 2) ?_)
    filter_upwards [hae] with x hx; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  · rw [show hoeffdingCondProj μ ν s h i = fun _ ↦ 0 from
      funext (hoeffdingCondProj_of_gt μ ν (not_le.mp hi) h)]
    exact memLp_const 0

theorem memLp_hoeffdingKernel (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) (i : ℕ) :
    MemLp (hoeffdingKernel μ ν s h i) 2 (Measure.pi fun _ : Fin i ↦ μ) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | m
    · rw [show hoeffdingKernel μ ν s h 0 = fun _ ↦ 0 from funext (hoeffdingKernel_zero μ ν s h)]
      exact memLp_const 0
    · rw [show hoeffdingKernel μ ν s h (m + 1) = fun x ↦ hoeffdingCondProj μ ν s h (m + 1) x -
        ∑ j ∈ Finset.Ico 1 (m + 1), ∑ e : Fin j ↪o Fin (m + 1), hoeffdingKernel μ ν s h j (x ∘ e)
        from funext (hoeffdingKernel_succ μ ν s h m)]
      exact (memLp_hoeffdingCondProj μ ν hh_meas hh2 (m + 1)).sub
        (memLp_finset_sum_fun _ fun j hj ↦ memLp_finset_sum_fun _ fun e _ ↦
          (ih j (Finset.mem_Ico.mp hj).2).comp_measurePreserving
            (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) e.toEmbedding))

theorem memLp_hoeffdingTopKernel (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    MemLp (Function.uncurry (hoeffdingTopKernel μ ν s h)) 2
      ((Measure.pi fun _ : Fin s ↦ μ).prod ν) := by
  have hfun : Function.uncurry (hoeffdingTopKernel μ ν s h) = fun p : (Fin s → α) × β ↦
      h p.1 p.2 - ∑ j ∈ Finset.Ico 1 s, ∑ e : Fin j ↪o Fin s,
        hoeffdingKernel μ ν s h j (p.1 ∘ e) := by
    ext ⟨x, w⟩; exact hoeffdingTopKernel_def μ ν s h x w
  rw [hfun]
  refine hh2.sub (memLp_finset_sum_fun _ fun j _ ↦ memLp_finset_sum_fun _ fun e _ ↦ ?_)
  exact ((memLp_hoeffdingKernel μ ν hh_meas hh2 j).comp_measurePreserving
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ)
      e.toEmbedding)).comp_measurePreserving measurePreserving_fst

theorem memLp_hoeffdingTopKernelZero (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    MemLp (Function.uncurry (hoeffdingTopKernelZero μ ν s h)) 2
      ((Measure.pi fun _ : Fin s ↦ μ).prod ν) := by
  have hfun : Function.uncurry (hoeffdingTopKernelZero μ ν s h) = fun p : (Fin s → α) × β ↦
      Function.uncurry (hoeffdingTopKernel μ ν s h) p - genKernelMean μ ν s h := by
    ext ⟨x, w⟩; exact hoeffdingTopKernelZero_def μ ν s h x w
  rw [hfun]
  exact (memLp_hoeffdingTopKernel μ ν hh_meas hh2).sub (memLp_const _)

theorem isSymmetricKernel_hoeffdingCondProj (μ : Measure α) (ν : Measure β)
    {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w)) (i : ℕ) :
    IsSymmetricKernel (hoeffdingCondProj μ ν s h i) := by
  intro perm x
  by_cases hi : i ≤ s
  · rw [hoeffdingCondProj_of_le μ ν hi, hoeffdingCondProj_of_le μ ν hi]
    congr 1
    let e : Fin s ≃ Fin i ⊕ Fin (s - i) :=
      (finCongr (Nat.add_sub_cancel' hi)).symm.trans finSumFinEquiv.symm
    let perm' : Equiv.Perm (Fin s) :=
      (e.trans (Equiv.sumCongr perm (Equiv.refl _))).trans e.symm
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have hcomp : joinTuple hi (x ∘ perm) p.1 = joinTuple hi x p.1 ∘ perm' := by
      ext k
      rcases hcases : e k with a | b
      · have hk : k = Fin.castLE hi a := Fin.ext (by
          simpa [e, finSumFinEquiv_symm_apply_castAdd] using
            congrArg Fin.val (congrArg e.symm hcases))
        have hsk : perm' (Fin.castLE hi a) = Fin.castLE hi (perm a) := by
          have h1 : perm' k = e.symm (Sum.inl (perm a)) := by simp [perm', hcases]
          rw [hk] at h1; rw [h1]; ext; simp [e, finSumFinEquiv_apply_left]
        rw [hk, joinTuple_castAdd]; dsimp only [Function.comp_apply]; rw [hsk, joinTuple_castAdd]
      · have hk : k = Fin.cast (Nat.add_sub_cancel' hi) (Fin.natAdd i b) := Fin.ext (by
          simpa [e] using congrArg Fin.val (congrArg e.symm hcases))
        have hsk : perm' (Fin.cast (Nat.add_sub_cancel' hi) (Fin.natAdd i b)) =
            Fin.cast (Nat.add_sub_cancel' hi) (Fin.natAdd i b) := by
          have h1 : perm' k = e.symm (Sum.inr b) := by simp [perm', hcases]
          rw [hk] at h1; rw [h1]; ext; simp [e, finSumFinEquiv_apply_right]
        rw [hk, joinTuple_natAdd]; dsimp only [Function.comp_apply]; rw [hsk, joinTuple_natAdd]
    dsimp only; rw [hcomp]; exact hh_sym p.2 perm' (joinTuple hi x p.1)
  · rw [hoeffdingCondProj_of_gt μ ν (not_le.mp hi), hoeffdingCondProj_of_gt μ ν (not_le.mp hi)]

theorem isSymmetricKernel_hoeffdingKernel (μ : Measure α) (ν : Measure β)
    {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w)) (i : ℕ) :
    IsSymmetricKernel (hoeffdingKernel μ ν s h i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro perm x
    rcases i with _ | m
    · simp [hoeffdingKernel_zero]
    · simp only [hoeffdingKernel_succ]
      rw [isSymmetricKernel_hoeffdingCondProj μ ν hh_sym (m + 1) perm x]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦
        sum_orderEmb_comp_perm _ (ih j (Finset.mem_Ico.mp hj).2) perm x

theorem isSymmetricKernel_hoeffdingTopKernel (μ : Measure α) (ν : Measure β)
    {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w)) (w : β) :
    IsSymmetricKernel (fun x ↦ hoeffdingTopKernel μ ν s h x w) := by
  intro perm x
  simp only [hoeffdingTopKernel_def, hh_sym w perm x]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    sum_orderEmb_comp_perm _ (isSymmetricKernel_hoeffdingKernel μ ν hh_sym j) perm x

theorem isSymmetricKernel_hoeffdingTopKernelZero (μ : Measure α) (ν : Measure β)
    {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w)) (w : β) :
    IsSymmetricKernel (fun x ↦ hoeffdingTopKernelZero μ ν s h x w) := by
  intro perm x
  simp only [hoeffdingTopKernelZero_def, isSymmetricKernel_hoeffdingTopKernel μ ν hh_sym w perm x]

/-! #### 4b. Mean Zero, Canonical Degeneracy, and Pairwise $L^2$ Orthogonality -/

private lemma integrable_hoeffdingCondProj (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_int : Integrable (Function.uncurry h) ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) (i : ℕ) :
    Integrable (hoeffdingCondProj μ ν s h i) (Measure.pi fun _ : Fin i ↦ μ) := by
  by_cases hi : i ≤ s
  · rw [show hoeffdingCondProj μ ν s h i = fun x ↦
      (∫ p : (Fin (s - i) → α) × β, h (joinTuple hi x p.1) p.2
          ∂((Measure.pi fun _ : Fin (s - i) ↦ μ).prod ν)) - genKernelMean μ ν s h
      from funext (hoeffdingCondProj_of_le μ ν hi h)]
    exact ((measurePreserving_joinTuple_prod μ ν hi).integrable_comp_of_integrable
      hh_int).integral_prod_left.sub (integrable_const _)
  · rw [show hoeffdingCondProj μ ν s h i = fun _ ↦ 0 from
      funext (hoeffdingCondProj_of_gt μ ν (not_le.mp hi) h)]
    exact integrable_zero _ _ _

lemma integrable_hoeffdingKernel (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_int : Integrable (Function.uncurry h) ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) (i : ℕ) :
    Integrable (hoeffdingKernel μ ν s h i) (Measure.pi fun _ : Fin i ↦ μ) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | m
    · rw [show hoeffdingKernel μ ν s h 0 = fun _ ↦ 0 from funext (hoeffdingKernel_zero μ ν s h)]
      exact integrable_zero _ _ _
    · rw [show hoeffdingKernel μ ν s h (m + 1) = fun x ↦ hoeffdingCondProj μ ν s h (m + 1) x -
        ∑ j ∈ Finset.Ico 1 (m + 1), ∑ e : Fin j ↪o Fin (m + 1), hoeffdingKernel μ ν s h j (x ∘ e)
        from funext (hoeffdingKernel_succ μ ν s h m)]
      exact (integrable_hoeffdingCondProj μ ν hh_int (m + 1)).sub
        (integrable_finset_sum_fun _ fun j hj ↦ integrable_finset_sum_fun _ fun e _ ↦
          (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ)
            e.toEmbedding).integrable_comp_of_integrable (ih j (Finset.mem_Ico.mp hj).2))

theorem integral_hoeffdingCondProj_eq_zero (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_int : Integrable (Function.uncurry h) ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) (i : ℕ) :
    ∫ x : Fin i → α, hoeffdingCondProj μ ν s h i x ∂(Measure.pi fun _ : Fin i ↦ μ) = 0 := by
  by_cases hi : i ≤ s
  · simp_rw [hoeffdingCondProj_of_le μ ν hi]
    have hmp := measurePreserving_joinTuple_prod μ ν hi
    have hF : Integrable (fun q : (Fin i → α) × ((Fin (s - i) → α) × β) ↦
        h (joinTuple hi q.1 q.2.1) q.2.2)
        ((Measure.pi fun _ : Fin i ↦ μ).prod ((Measure.pi fun _ : Fin (s - i) ↦ μ).prod ν)) :=
      hmp.integrable_comp_of_integrable hh_int
    have hcomp := integral_comp_hasLaw hmp.hasLaw hh_int.aestronglyMeasurable
    have hcomp' : ∫ z : (Fin i → α) × ((Fin (s - i) → α) × β),
        h (joinTuple hi z.1 z.2.1) z.2.2
          ∂((Measure.pi fun _ : Fin i ↦ μ).prod ((Measure.pi fun _ : Fin (s - i) ↦ μ).prod ν)) =
        ∫ p : (Fin s → α) × β, h p.1 p.2 ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) := by
      simpa only [Function.uncurry_def] using hcomp
    rw [integral_sub hF.integral_prod_left (integrable_const _), integral_const,
      probReal_univ, one_smul, ← integral_prod _ hF, genKernelMean_def]
    exact sub_eq_zero.mpr hcomp'
  · simp [hoeffdingCondProj_of_gt μ ν (not_le.mp hi)]

theorem integral_hoeffdingKernel_eq_zero (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_int : Integrable (Function.uncurry h) ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) (i : ℕ) :
    ∫ x : Fin i → α, hoeffdingKernel μ ν s h i x ∂(Measure.pi fun _ : Fin i ↦ μ) = 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | m
    · simp [hoeffdingKernel_zero]
    · simp_rw [hoeffdingKernel_succ]
      have hterm_int : ∀ j (_ : j ∈ Finset.Ico 1 (m + 1)) (e : Fin j ↪o Fin (m + 1)),
          Integrable (fun x ↦ hoeffdingKernel μ ν s h j (x ∘ e))
            (Measure.pi fun _ : Fin (m + 1) ↦ μ) := fun j _ e ↦
        (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ)
          e.toEmbedding).integrable_comp_of_integrable (integrable_hoeffdingKernel μ ν hh_int j)
      have hint : ∀ j ∈ Finset.Ico 1 (m + 1), Integrable (fun x ↦ ∑ e : Fin j ↪o Fin (m + 1),
          hoeffdingKernel μ ν s h j (x ∘ e)) (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
        fun j hj ↦ integrable_finset_sum_fun _ fun e _ ↦ hterm_int j hj e
      rw [integral_sub (integrable_hoeffdingCondProj μ ν hh_int (m + 1))
          (integrable_finset_sum_fun _ hint),
        integral_hoeffdingCondProj_eq_zero μ ν hh_int (m + 1),
        integral_finset_sum_fun _ hint, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [integral_finset_sum_fun _ fun e _ ↦ hterm_int j hj e]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hcomp := integral_comp_hasLaw
        (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) e.toEmbedding).hasLaw
        (integrable_hoeffdingKernel μ ν hh_int j).aestronglyMeasurable
      exact hcomp.trans (ih j (Finset.mem_Ico.mp hj).2)

theorem integral_hoeffdingTopKernel (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_int : Integrable (Function.uncurry h) ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    ∫ p : (Fin s → α) × β, hoeffdingTopKernel μ ν s h p.1 p.2
      ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) = genKernelMean μ ν s h := by
  simp_rw [hoeffdingTopKernel_def]
  have hh_int' : Integrable (fun p : (Fin s → α) × β ↦ h p.1 p.2)
      ((Measure.pi fun _ : Fin s ↦ μ).prod ν) := hh_int
  have hterm_int : ∀ j (_ : j ∈ Finset.Ico 1 s) (e : Fin j ↪o Fin s),
      Integrable (fun p : (Fin s → α) × β ↦ hoeffdingKernel μ ν s h j (p.1 ∘ e))
        ((Measure.pi fun _ : Fin s ↦ μ).prod ν) := fun j _ e ↦
    ((TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) e.toEmbedding).comp
      measurePreserving_fst).integrable_comp_of_integrable (integrable_hoeffdingKernel μ ν hh_int j)
  have hint : ∀ j ∈ Finset.Ico 1 s, Integrable (fun p : (Fin s → α) × β ↦
      ∑ e : Fin j ↪o Fin s, hoeffdingKernel μ ν s h j (p.1 ∘ e))
      ((Measure.pi fun _ : Fin s ↦ μ).prod ν) :=
    fun j hj ↦ integrable_finset_sum_fun _ fun e _ ↦ hterm_int j hj e
  rw [integral_sub hh_int' (integrable_finset_sum_fun _ hint), integral_finset_sum_fun _ hint]
  have hzero : ∑ j ∈ Finset.Ico 1 s, ∫ p : (Fin s → α) × β,
      ∑ e : Fin j ↪o Fin s, hoeffdingKernel μ ν s h j (p.1 ∘ e)
      ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [integral_finset_sum_fun _ fun e _ ↦ hterm_int j hj e]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hmp := (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) e.toEmbedding).comp
      (measurePreserving_fst (μ := Measure.pi fun _ : Fin s ↦ μ) (ν := ν))
    exact (integral_comp_hasLaw hmp.hasLaw
      (integrable_hoeffdingKernel μ ν hh_int j).aestronglyMeasurable).trans
        (integral_hoeffdingKernel_eq_zero μ ν hh_int j)
  rw [hzero, sub_zero, genKernelMean_def]

theorem integral_hoeffdingTopKernelZero (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_int : Integrable (Function.uncurry h) ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    ∫ p : (Fin s → α) × β, hoeffdingTopKernelZero μ ν s h p.1 p.2
      ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) = 0 := by
  simp_rw [hoeffdingTopKernelZero_def]
  have htop : Integrable (fun p : (Fin s → α) × β ↦ hoeffdingTopKernel μ ν s h p.1 p.2)
      ((Measure.pi fun _ : Fin s ↦ μ).prod ν) := by
    simp_rw [hoeffdingTopKernel_def]
    exact hh_int.sub (integrable_finset_sum_fun _ fun j _ ↦ integrable_finset_sum_fun _ fun e _ ↦
      ((TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) e.toEmbedding).comp
        (measurePreserving_fst (μ := Measure.pi fun _ : Fin s ↦ μ)
          (ν := ν))).integrable_comp_of_integrable (integrable_hoeffdingKernel μ ν hh_int j))
  rw [integral_sub htop (integrable_const _), integral_hoeffdingTopKernel μ ν hh_int,
    integral_const, probReal_univ, one_smul, sub_self]

theorem ae_integral_hoeffdingTopKernelZero_eq_hoeffdingKernel (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℕ} (hs : 1 ≤ s)
    {h : (Fin s → α) → β → ℝ}
    (hh_int : Integrable (Function.uncurry h) ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin s ↦ μ),
      ∫ w, hoeffdingTopKernelZero μ ν s h x w ∂ν = hoeffdingKernel μ ν s h s x := by
  filter_upwards [hh_int.prod_right_ae] with x hx
  simp_rw [hoeffdingTopKernelZero_def, hoeffdingTopKernel_def]
  rw [integral_sub (f := fun w ↦ h x w - ∑ j ∈ Finset.Ico 1 s, ∑ e : Fin j ↪o Fin s,
        hoeffdingKernel μ ν s h j (x ∘ e)) (g := fun _ ↦ genKernelMean μ ν s h)
      (hx.sub (integrable_const _)) (integrable_const _),
    integral_sub (f := fun w ↦ h x w) (g := fun _ ↦ _) hx (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  rw [sub_right_comm, ← hoeffdingCondProj_self μ ν s h x, ← hoeffdingKernel_def μ ν s h hs x]

private lemma ae_integral_snoc_hoeffdingKernel_eq_zero (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℕ} {h : (Fin s → α) → β → ℝ}
    (hh_int : Integrable (Function.uncurry h) ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    ∀ m, m + 1 ≤ s → ∀ᵐ (y : Fin m → α) ∂(Measure.pi fun _ : Fin m ↦ μ),
      ∫ a, hoeffdingKernel μ ν s h (m + 1) (Fin.snoc y a) ∂μ = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hjs
    let f_cons : α × ((Fin (s - (m + 1)) → α) × β) → (Fin (s - m) → α) × β :=
      fun q ↦ (Fin.cons q.1 q.2.1 ∘ Fin.cast (show s - m = (s - (m + 1)) + 1 by omega), q.2.2)
    have hinner : MeasurePreserving f_cons
        (μ.prod ((Measure.pi fun _ : Fin (s - (m + 1)) ↦ μ).prod ν))
        ((Measure.pi fun _ : Fin (s - m) ↦ μ).prod ν) :=
      ((measurePreserving_cons_cast μ hjs).prod (MeasurePreserving.id ν)).comp
        (measurePreserving_prodAssoc μ _ ν).symm
    have hPsi_mp := (measurePreserving_joinTuple_prod μ ν (Nat.le_of_succ_le hjs)).comp
      ((MeasurePreserving.id _).prod hinner)
    have hae_cond : ∀ᵐ (y : Fin m → α) ∂(Measure.pi fun _ : Fin m ↦ μ),
        ∫ a, hoeffdingCondProj μ ν s h (m + 1) (Fin.snoc y a) ∂μ =
          hoeffdingCondProj μ ν s h m y := by
      have hg_all : ∀ᵐ (y : Fin m → α) ∂(Measure.pi fun _ : Fin m ↦ μ),
          Integrable (fun p : (Fin (s - m) → α) × β ↦
            h (joinTuple (Nat.le_of_succ_le hjs) y p.1) p.2)
            ((Measure.pi fun _ : Fin (s - m) ↦ μ).prod ν) :=
        ((measurePreserving_joinTuple_prod μ ν
          (Nat.le_of_succ_le hjs)).integrable_comp_of_integrable hh_int).prod_right_ae
      have hPsi_all : ∀ᵐ (y : Fin m → α) ∂(Measure.pi fun _ : Fin m ↦ μ),
          Integrable (fun p : α × ((Fin (s - (m + 1)) → α) × β) ↦
            h (joinTuple (Nat.le_of_succ_le hjs) y (f_cons p).1) (f_cons p).2)
            (μ.prod ((Measure.pi fun _ : Fin (s - (m + 1)) ↦ μ).prod ν)) :=
        (hPsi_mp.integrable_comp_of_integrable hh_int).prod_right_ae
      filter_upwards [hg_all, hPsi_all] with y hg_y hy
      simp_rw [hoeffdingCondProj_of_le μ ν hjs, joinTuple_snoc hjs]
      change ∫ a, (∫ p, h (joinTuple (Nat.le_of_succ_le hjs) y (f_cons (a, p)).1) (f_cons (a, p)).2
          ∂((Measure.pi fun _ : Fin (s - (m + 1)) ↦ μ).prod ν)) - genKernelMean μ ν s h ∂μ = _
      rw [integral_sub hy.integral_prod_left (integrable_const _), integral_const, probReal_univ,
        one_smul, ← integral_prod _ hy,
        integral_comp_hasLaw hinner.hasLaw hg_y.aestronglyMeasurable,
        ← hoeffdingCondProj_of_le μ ν (Nat.le_of_succ_le hjs)]
    have hae_cond_int : ∀ᵐ (y : Fin m → α) ∂(Measure.pi fun _ : Fin m ↦ μ),
        Integrable (fun a ↦ hoeffdingCondProj μ ν s h (m + 1) (Fin.snoc y a)) μ :=
      ((measurePreserving_snoc μ m).integrable_comp_of_integrable
        (integrable_hoeffdingCondProj μ ν hh_int (m + 1))).prod_right_ae
    have hae_sub : ∀ᵐ (y : Fin m → α) ∂(Measure.pi fun _ : Fin m ↦ μ),
        ∀ r ∈ Finset.Ico 1 (m + 1), ∀ e : Fin r ↪o Fin (m + 1),
          Integrable (fun a ↦ hoeffdingKernel μ ν s h r ((Fin.snoc y a) ∘ e)) μ ∧
          (Fin.last m ∈ Set.range e →
            ∫ a, hoeffdingKernel μ ν s h r ((Fin.snoc y a) ∘ e) ∂μ = 0) := by
      rw [ae_all_iff]; intro r
      by_cases hr : r ∈ Finset.Ico 1 (m + 1)
      · suffices hsuf : ∀ᵐ (y : Fin m → α) ∂(Measure.pi fun _ : Fin m ↦ μ),
            ∀ e : Fin r ↪o Fin (m + 1),
              Integrable (fun a ↦ hoeffdingKernel μ ν s h r ((Fin.snoc y a) ∘ e)) μ ∧
              (Fin.last m ∈ Set.range (e : Fin r → Fin (m + 1)) →
                ∫ a, hoeffdingKernel μ ν s h r ((Fin.snoc y a) ∘ e) ∂μ = 0) by
          filter_upwards [hsuf] with y hy _; exact hy
        rw [ae_all_iff]; intro e
        have hker_int : ∀ᵐ (y : Fin m → α) ∂(Measure.pi fun _ : Fin m ↦ μ),
            Integrable (fun a ↦ hoeffdingKernel μ ν s h r ((Fin.snoc y a) ∘ e)) μ :=
          ((measurePreserving_snoc μ m).integrable_comp_of_integrable
            ((TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ)
              e.toEmbedding).integrable_comp_of_integrable
                (integrable_hoeffdingKernel μ ν hh_int r))).prod_right_ae
        by_cases he : Fin.last m ∈ Set.range (e : Fin r → Fin (m + 1))
        · obtain ⟨t, ht⟩ := he
          rcases r with _ | r'
          · exact absurd (Finset.mem_Ico.mp hr).1 (by omega)
          have hlast : e (Fin.last r') = Fin.last m :=
            le_antisymm (Fin.le_last _) (ht ▸ e.monotone (Fin.le_last t))
          let e' : Fin r' ↪o Fin m :=
            { toFun := fun u ↦ ⟨(e u.castSucc : ℕ), by
                have hlt := e.strictMono (Fin.castSucc_lt_last u); rw [hlast] at hlt; exact hlt⟩
              inj' := fun u₁ u₂ hEq ↦ Fin.castSucc_injective r' (e.injective (Fin.ext (by
                simpa using congrArg Fin.val hEq)))
              map_rel_iff' := fun {u₁ u₂} ↦ e.le_iff_le.trans Fin.castSucc_le_castSucc_iff }
          have hsnoc_eq : ∀ (y : Fin m → α) (a : α),
              (Fin.snoc y a) ∘ e = Fin.snoc (fun i ↦ y (e'.toEmbedding i)) a := fun y a ↦ by
            ext u; refine Fin.lastCases (by simp [hlast]) (fun u₀ ↦ ?_) u
            rw [Function.comp_apply, Fin.snoc_castSucc,
              show e u₀.castSucc = (e' u₀).castSucc from Fin.ext rfl, Fin.snoc_castSucc]; rfl
          have hae_ih := (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ)
            e'.toEmbedding).quasiMeasurePreserving.ae
              (ih r' (by have := (Finset.mem_Ico.mp hr).2; omega)
                ((Finset.mem_Ico.mp hr).2.le.trans hjs))
          filter_upwards [hker_int, hae_ih] with y hy1 hy2
          exact ⟨hy1, fun _ ↦ by simpa only [hsnoc_eq] using hy2⟩
        · filter_upwards [hker_int] with y hy1; exact ⟨hy1, fun hmem ↦ absurd hmem he⟩
      · exact Eventually.of_forall fun y hmem ↦ absurd hmem hr
    filter_upwards [hae_cond, hae_cond_int, hae_sub] with y hy_cond hy_cint hy_sub
    have hsum_int : ∀ r ∈ Finset.Ico 1 (m + 1), Integrable
        (fun a ↦ ∑ e : Fin r ↪o Fin (m + 1), hoeffdingKernel μ ν s h r ((Fin.snoc y a) ∘ e)) μ :=
      fun r hr ↦ integrable_finset_sum_fun _ fun e _ ↦ (hy_sub r hr e).1
    simp_rw [hoeffdingKernel_succ]
    rw [integral_sub hy_cint (integrable_finset_sum_fun _ hsum_int), hy_cond,
      integral_finset_sum_fun _ hsum_int]
    let castEmb : Fin m ↪o Fin (m + 1) :=
      { toFun := Fin.castSucc, inj' := Fin.castSucc_injective m
        map_rel_iff' := Fin.castSucc_le_castSucc_iff }
    have hterm : ∀ r ∈ Finset.Ico 1 (m + 1),
        (∫ a, ∑ e : Fin r ↪o Fin (m + 1), hoeffdingKernel μ ν s h r ((Fin.snoc y a) ∘ e) ∂μ) =
          ∑ e' : Fin r ↪o Fin m, hoeffdingKernel μ ν s h r (y ∘ e') := by
      intro r hr
      rw [integral_finset_sum_fun _ fun e _ ↦ (hy_sub r hr e).1]
      let pLast : (Fin r ↪o Fin (m + 1)) → Prop :=
        fun e ↦ Fin.last m ∉ Set.range (e : Fin r → Fin (m + 1))
      have hsplit : ∑ e : Fin r ↪o Fin (m + 1),
          ∫ a, hoeffdingKernel μ ν s h r ((Fin.snoc y a) ∘ e) ∂μ =
          ∑ e ∈ Finset.univ.filter pLast,
            ∫ a, hoeffdingKernel μ ν s h r ((Fin.snoc y a) ∘ e) ∂μ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ pLast,
          Finset.sum_eq_zero fun e he ↦ (hy_sub r hr e).2 (not_not.mp (Finset.mem_filter.mp he).2),
          add_zero]
      rw [hsplit]
      refine (Finset.sum_bij (s := Finset.univ) (t := Finset.univ.filter pLast)
        (fun e' _ ↦ e'.trans castEmb) (fun e' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun ⟨t, ht⟩ ↦ Fin.castSucc_ne_last (e' t) ht⟩)
        (fun e₁ _ e₂ _ hEq ↦ DFunLike.ext _ _ fun t ↦
          Fin.castSucc_injective m (DFunLike.congr_fun hEq t))
        (fun e he ↦ ?_) (fun e' _ ↦ ?_)).symm
      · have he_lt : ∀ t : Fin r, (e t : ℕ) < m := fun t ↦ by
          have hne : e t ≠ Fin.last m := fun hEq ↦ (Finset.mem_filter.mp he).2 ⟨t, hEq⟩
          have hlt := (e t).isLt; have hne' : (e t : ℕ) ≠ m := fun hEq ↦ hne (Fin.ext hEq); omega
        refine ⟨{ toFun := fun t ↦ ⟨e t, he_lt t⟩
                  inj' := fun t₁ t₂ hEq ↦ e.injective
                    (Fin.ext (by simpa using congrArg Fin.val hEq))
                  map_rel_iff' := fun {t₁ t₂} ↦ e.le_iff_le }, Finset.mem_univ _,
          DFunLike.ext _ _ fun t ↦ Fin.ext rfl⟩
      · have hcomp : ∀ a, (Fin.snoc y a) ∘ ⇑(e'.trans castEmb) = y ∘ e' := fun a ↦ by
          ext t; exact Fin.snoc_castSucc ..
        simp only [hcomp, integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl hterm]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hoeffdingCondProj_zero μ ν]
    · have hsub : Subsingleton (Fin m ↪o Fin m) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [card_orderEmbedding_fin, Nat.choose_self])
      have htop_sum : ∑ e' : Fin m ↪o Fin m, hoeffdingKernel μ ν s h m (y ∘ e') =
          hoeffdingKernel μ ν s h m y := by
        rw [Fintype.sum_eq_single (RelEmbedding.refl (· ≤ ·))
          (fun e' he' ↦ absurd (Subsingleton.elim e' _) he')]; rfl
      rw [Finset.sum_Ico_succ_top hm, htop_sum, sub_add_eq_sub_sub,
        ← hoeffdingKernel_def μ ν s h hm y, sub_self]

theorem ae_integral_piSplitAt_hoeffdingKernel_eq_zero (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s j : ℕ} (hj1 : 1 ≤ j) (hjs : j ≤ s)
    (k : Fin j) {h : (Fin s → α) → β → ℝ}
    (hh_int : Integrable (Function.uncurry h) ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w)) :
    ∀ᵐ (y : {r : Fin j // r ≠ k} → α) ∂(Measure.pi fun _ : {r : Fin j // r ≠ k} ↦ μ),
      ∫ a, hoeffdingKernel μ ν s h j ((Equiv.piSplitAt k (fun _ ↦ α)).symm (a, y)) ∂μ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let perm : Equiv.Perm (Fin (m + 1)) := Equiv.swap k (Fin.last m)
  let eIdx : Fin m ≃ {r : Fin (m + 1) // r ≠ k} :=
    { toFun := fun i ↦ ⟨perm i.castSucc, fun hEq ↦ Fin.castSucc_ne_last i
        (perm.injective (hEq.trans (Equiv.swap_apply_right k (Fin.last m)).symm))⟩
      invFun := fun r ↦ ⟨(perm r.1 : ℕ), by
        have hne : perm r.1 ≠ Fin.last m := fun hEq ↦
          r.2 (perm.injective (hEq.trans (Equiv.swap_apply_left k (Fin.last m)).symm))
        have hlt := (perm r.1).isLt; have hne' : (perm r.1 : ℕ) ≠ m := fun hEq ↦ hne (Fin.ext hEq)
        omega⟩
      left_inv := fun i ↦ Fin.ext (by simp [perm])
      right_inv := fun r ↦ Subtype.ext (by simp [perm]) }
  have hae := (measurePreserving_piCongrLeft (fun _ : Fin m ↦ μ)
    eIdx.symm).quasiMeasurePreserving.ae (ae_integral_snoc_hoeffdingKernel_eq_zero μ ν hh_int m hjs)
  filter_upwards [hae] with y hy
  have hsym : ∀ a, hoeffdingKernel μ ν s h (m + 1)
      ((Equiv.piSplitAt k (fun _ ↦ α)).symm (a, y)) =
      hoeffdingKernel μ ν s h (m + 1)
        (Fin.snoc (MeasurableEquiv.piCongrLeft (fun _ ↦ α) eIdx.symm y) a) := fun a ↦ by
    rw [← isSymmetricKernel_hoeffdingKernel μ ν hh_sym (m + 1) perm
      ((Equiv.piSplitAt k (fun _ ↦ α)).symm (a, y))]
    congr 1; ext t
    refine Fin.lastCases (by simp [perm, Equiv.piSplitAt_symm_apply]) (fun i ↦ ?_) t
    dsimp only [Function.comp_apply]; rw [Fin.snoc_castSucc]
    change (Equiv.piSplitAt k (fun _ ↦ α)).symm (a, y) (perm i.castSucc) =
      Equiv.piCongrLeft (fun _ : Fin m ↦ α) eIdx.symm y i
    have hne : perm i.castSucc ≠ k := (eIdx i).2
    rw [Equiv.piSplitAt_symm_apply]; split_ifs with h
    · exact absurd h hne
    · conv_rhs => rw [← eIdx.symm_apply_apply i]
      exact (Equiv.piCongrLeft_apply_apply (fun _ : Fin m ↦ α) eIdx.symm y (eIdx i)).symm
  simpa only [hsym] using hy

theorem ae_integral_piSplitAt_integral_hoeffdingTopKernelZero_eq_zero (μ : Measure α)
    (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℕ} (hs : 1 ≤ s)
    (k : Fin s) {h : (Fin s → α) → β → ℝ}
    (hh_int : Integrable (Function.uncurry h) ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w)) :
    ∀ᵐ (y : {r : Fin s // r ≠ k} → α) ∂(Measure.pi fun _ : {r : Fin s // r ≠ k} ↦ μ),
      ∫ a, (∫ w, hoeffdingTopKernelZero μ ν s h
        ((Equiv.piSplitAt k (fun _ ↦ α)).symm (a, y)) w ∂ν) ∂μ = 0 := by
  have hae_top : ∀ᵐ (y : {r : Fin s // r ≠ k} → α) ∂(Measure.pi fun _ : {r : Fin s // r ≠ k} ↦ μ),
      ∀ᵐ a ∂μ, ∫ w, hoeffdingTopKernelZero μ ν s h
          ((Equiv.piSplitAt k (fun _ ↦ α)).symm (a, y)) w ∂ν =
        hoeffdingKernel μ ν s h s ((Equiv.piSplitAt k (fun _ ↦ α)).symm (a, y)) :=
    Measure.ae_ae_of_ae_prod (((measurePreserving_piSplitAt_symm μ k).comp
      Measure.measurePreserving_swap).quasiMeasurePreserving.ae
        (ae_integral_hoeffdingTopKernelZero_eq_hoeffdingKernel μ ν hs hh_int))
  filter_upwards [hae_top, ae_integral_piSplitAt_hoeffdingKernel_eq_zero μ ν hs le_rfl k hh_int
    hh_sym] with y hy_eq hy_zero
  rw [integral_congr_ae hy_eq, hy_zero]

private lemma integral_hoeffdingKernel_mul_eq_zero_of_not_subset (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s n j k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    {ι₁ : Fin j ↪o Fin n} {ι₂ : Fin k ↪o Fin n}
    (hnot : ¬ Finset.univ.image ι₂ ⊆ Finset.univ.image ι₁) :
    ∫ x : Fin n → α, hoeffdingKernel μ ν s h j (x ∘ ι₁) * hoeffdingKernel μ ν s h k (x ∘ ι₂)
      ∂(Measure.pi fun _ : Fin n ↦ μ) = 0 := by
  rw [Finset.not_subset] at hnot
  obtain ⟨r₀, hr2, hr1⟩ := hnot; obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hr2
  have hne₁ : ∀ a : Fin j, ι₁ a ≠ ι₂ t₀ := fun a hEq ↦
    hr1 (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
  let e₁ : Fin j ↪ {r : Fin n // r ≠ ι₂ t₀} :=
    { toFun := fun a ↦ ⟨ι₁ a, hne₁ a⟩
      inj' := fun _ _ hEq ↦ ι₁.injective (congrArg Subtype.val hEq) }
  let φ : {t : Fin k // t ≠ t₀} ↪ {r : Fin n // r ≠ ι₂ t₀} :=
    { toFun := fun t ↦ ⟨ι₂ t.1, fun hEq ↦ t.2 (ι₂.injective hEq)⟩
      inj' := fun _ _ hEq ↦ Subtype.ext (ι₂.injective (congrArg Subtype.val hEq)) }
  have hcomp₁ : ∀ (q : α × ({r : Fin n // r ≠ ι₂ t₀} → α)),
      (fun u ↦ (Equiv.piSplitAt (ι₂ t₀) (fun _ ↦ α)).symm q (ι₁ u)) = q.2 ∘ e₁ := fun q ↦ by
    ext u; change (Equiv.piSplitAt (ι₂ t₀) (fun _ ↦ α)).symm q (ι₁ u) = q.2 ⟨ι₁ u, hne₁ u⟩
    rw [Equiv.piSplitAt_symm_apply]; split_ifs with h
    · exact absurd h (hne₁ u)
    · rfl
  have hcomp₂ : ∀ (q : α × ({r : Fin n // r ≠ ι₂ t₀} → α)),
      (fun t ↦ (Equiv.piSplitAt (ι₂ t₀) (fun _ ↦ α)).symm q (ι₂ t)) =
        (Equiv.piSplitAt t₀ (fun _ ↦ α)).symm (q.1, q.2 ∘ φ) := fun q ↦ by
    ext t; change (Equiv.piSplitAt (ι₂ t₀) (fun _ ↦ α)).symm q (ι₂ t) =
      (Equiv.piSplitAt t₀ (fun _ ↦ α)).symm (q.1, q.2 ∘ φ) t
    rw [Equiv.piSplitAt_symm_apply, Equiv.piSplitAt_symm_apply]
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · exact absurd (ι₂.injective h1) h2
    · exact absurd (congrArg ι₂ h2) h1
    · rfl
  have hmul_int : Integrable (fun x : Fin n → α ↦
      hoeffdingKernel μ ν s h j (x ∘ ι₁) * hoeffdingKernel μ ν s h k (x ∘ ι₂))
      (Measure.pi fun _ : Fin n ↦ μ) :=
    memLp_mul_integrable
      ((memLp_hoeffdingKernel μ ν hh_meas hh2 j).comp_measurePreserving
        (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) ι₁.toEmbedding))
      ((memLp_hoeffdingKernel μ ν hh_meas hh2 k).comp_measurePreserving
        (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) ι₂.toEmbedding))
  have hsplit_mp := measurePreserving_piSplitAt_symm μ (ι₂ t₀)
  have hint_prod : Integrable (fun q : α × ({r : Fin n // r ≠ ι₂ t₀} → α) ↦
      hoeffdingKernel μ ν s h j (q.2 ∘ e₁) *
        hoeffdingKernel μ ν s h k ((Equiv.piSplitAt t₀ (fun _ ↦ α)).symm (q.1, q.2 ∘ φ)))
      (μ.prod (Measure.pi fun _ : {r : Fin n // r ≠ ι₂ t₀} ↦ μ)) := by
    have hmul : Integrable (fun q : α × ({r : Fin n // r ≠ ι₂ t₀} → α) ↦
        hoeffdingKernel μ ν s h j (fun u ↦ (Equiv.piSplitAt (ι₂ t₀) (fun _ ↦ α)).symm q (ι₁ u)) *
          hoeffdingKernel μ ν s h k
            (fun t ↦ (Equiv.piSplitAt (ι₂ t₀) (fun _ ↦ α)).symm q (ι₂ t)))
        (μ.prod (Measure.pi fun _ : {r : Fin n // r ≠ ι₂ t₀} ↦ μ)) :=
      hsplit_mp.integrable_comp_of_integrable hmul_int
    simpa only [hcomp₁, hcomp₂] using hmul
  have hcomp_int := integral_comp_hasLaw hsplit_mp.hasLaw hmul_int.aestronglyMeasurable
  refine hcomp_int.symm.trans ?_
  change ∫ ω : α × ({r : Fin n // r ≠ ι₂ t₀} → α),
      hoeffdingKernel μ ν s h j (fun u ↦ (Equiv.piSplitAt (ι₂ t₀) (fun _ ↦ α)).symm ω (ι₁ u)) *
        hoeffdingKernel μ ν s h k
          (fun t ↦ (Equiv.piSplitAt (ι₂ t₀) (fun _ ↦ α)).symm ω (ι₂ t)) ∂_ = 0
  simp_rw [hcomp₁, hcomp₂]
  rw [integral_prod_symm _ hint_prod]
  simp_rw [integral_const_mul]
  have hae_zero := (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ)
    φ).quasiMeasurePreserving.ae (ae_integral_piSplitAt_hoeffdingKernel_eq_zero μ ν hk1 hks t₀
      (hh2.integrable one_le_two) hh_sym)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_zero] with y hy; dsimp only [Function.comp_def]; rw [hy, mul_zero]; rfl

lemma IsCompleteGenUStatDesign.hasLaw_Z_comp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n j : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (ι : Fin j ↪o Fin n) :
    HasLaw (fun ω t ↦ Z (ι t) ω) (Measure.pi fun _ : Fin j ↦ μ) P := by
  have := hD.prob_μ; have := hD.prob_ν
  exact (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) ι.toEmbedding).hasLaw.comp
    (measurePreserving_fst.hasLaw.comp hD.hasLaw_joint)

lemma IsCompleteGenUStatDesign.hasLaw_ZW_comp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (e : Fin s ↪o Fin n) :
    HasLaw (fun ω ↦ (fun t ↦ Z (e t) ω, W e ω)) ((Measure.pi fun _ : Fin s ↦ μ).prod ν) P := by
  have := hD.prob_μ; have := hD.prob_ν
  exact (((TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) e.toEmbedding).prod
    (measurePreserving_eval (fun _ ↦ ν) e))).hasLaw.comp hD.hasLaw_joint

private lemma integral_hoeffdingKernel_mul_design_of_not_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n j k : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (hk1 : 1 ≤ k) (hks : k ≤ s)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    {ι₁ : Fin j ↪o Fin n} {ι₂ : Fin k ↪o Fin n}
    (hnot : ¬ Finset.univ.image ι₂ ⊆ Finset.univ.image ι₁) :
    ∫ ω, hoeffdingKernel μ ν s h j (fun t ↦ Z (ι₁ t) ω) *
        hoeffdingKernel μ ν s h k (fun t ↦ Z (ι₂ t) ω) ∂P = 0 := by
  have := hD.prob_μ; have := hD.prob_ν
  have hg_int : Integrable (fun x : Fin n → α ↦
      hoeffdingKernel μ ν s h j (x ∘ ι₁) * hoeffdingKernel μ ν s h k (x ∘ ι₂))
      (Measure.pi fun _ : Fin n ↦ μ) :=
    memLp_mul_integrable
      ((memLp_hoeffdingKernel μ ν hh_meas hh2 j).comp_measurePreserving
        (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) ι₁.toEmbedding))
      ((memLp_hoeffdingKernel μ ν hh_meas hh2 k).comp_measurePreserving
        (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) ι₂.toEmbedding))
  exact (integral_comp_hasLaw (measurePreserving_fst.hasLaw.comp hD.hasLaw_joint)
    hg_int.aestronglyMeasurable).trans
      (integral_hoeffdingKernel_mul_eq_zero_of_not_subset μ ν hk1 hks hh_meas hh_sym hh2 hnot)

theorem integral_hoeffdingKernel_mul_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n j : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (hj1 : 1 ≤ j) (hjs : j ≤ s)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    {ι₁ ι₂ : Fin j ↪o Fin n} (hne : ι₁ ≠ ι₂) :
    ∫ ω, hoeffdingKernel μ ν s h j (fun k ↦ Z (ι₁ k) ω) *
        hoeffdingKernel μ ν s h j (fun k ↦ Z (ι₂ k) ω) ∂P = 0 :=
  integral_hoeffdingKernel_mul_design_of_not_subset hD hj1 hjs hh_meas hh_sym hh2
    (not_image_subset_of_ne hne)

theorem integral_hoeffdingKernel_mul_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n j k : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (_ : 1 ≤ j) (hjk : j < k) (hks : k ≤ s)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ι₁ : Fin j ↪o Fin n) (ι₂ : Fin k ↪o Fin n) :
    ∫ ω, hoeffdingKernel μ ν s h j (fun t ↦ Z (ι₁ t) ω) *
        hoeffdingKernel μ ν s h k (fun t ↦ Z (ι₂ t) ω) ∂P = 0 :=
  integral_hoeffdingKernel_mul_design_of_not_subset hD (by omega) hks hh_meas hh_sym hh2
    (not_image_subset_of_lt hjk ι₁ ι₂)

theorem integral_hoeffdingKernel_mul_hoeffdingTopKernelZero_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n j : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (_ : 1 ≤ j) (hjs : j < s)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ι₁ : Fin j ↪o Fin n) (e : Fin s ↪o Fin n) :
    ∫ ω, hoeffdingKernel μ ν s h j (fun t ↦ Z (ι₁ t) ω) *
        hoeffdingTopKernelZero μ ν s h (fun t ↦ Z (e t) ω) (W e ω) ∂P = 0 := by
  have := hD.prob_μ; have := hD.prob_ν
  let π_n := Measure.pi fun _ : Fin n ↦ μ
  have hmp : MeasurePreserving (fun p : (Fin n → α) × ((Fin s ↪o Fin n) → β) ↦ (p.1, p.2 e))
      (π_n.prod (Measure.pi fun _ : Fin s ↪o Fin n ↦ ν)) (π_n.prod ν) :=
    (MeasurePreserving.id π_n).prod (measurePreserving_eval (fun _ ↦ ν) e)
  have hf1 : MemLp (fun q : (Fin n → α) × β ↦ hoeffdingKernel μ ν s h j (q.1 ∘ ι₁)) 2
      (π_n.prod ν) :=
    ((memLp_hoeffdingKernel μ ν hh_meas hh2 j).comp_measurePreserving
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ)
        ι₁.toEmbedding)).comp_measurePreserving measurePreserving_fst
  have hf2 : MemLp (fun q : (Fin n → α) × β ↦ hoeffdingTopKernelZero μ ν s h (q.1 ∘ e) q.2) 2
      (π_n.prod ν) :=
    (memLp_hoeffdingTopKernelZero μ ν hh_meas hh2).comp_measurePreserving
      ((TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) e.toEmbedding).prod
        (MeasurePreserving.id ν))
  have hmul_int := memLp_mul_integrable hf1 hf2
  refine (integral_comp_hasLaw (hmp.hasLaw.comp hD.hasLaw_joint)
    hmul_int.aestronglyMeasurable).trans ?_
  rw [integral_prod _ hmul_int]
  simp_rw [integral_const_mul]
  have hae_eq := (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ)
    e.toEmbedding).quasiMeasurePreserving.ae
      (ae_integral_hoeffdingTopKernelZero_eq_hoeffdingKernel μ ν (by omega)
        (hh2.integrable one_le_two))
  have hae_mul : (fun x : Fin n → α ↦ hoeffdingKernel μ ν s h j (x ∘ ι₁) *
      ∫ w, hoeffdingTopKernelZero μ ν s h (x ∘ e) w ∂ν) =ᵐ[π_n]
      fun x ↦ hoeffdingKernel μ ν s h j (x ∘ ι₁) * hoeffdingKernel μ ν s h s (x ∘ e) := by
    filter_upwards [hae_eq] with x hx; exact congrArg (_ * ·) hx
  rw [integral_congr_ae hae_mul]
  exact integral_hoeffdingKernel_mul_eq_zero_of_not_subset μ ν (by omega) le_rfl
    hh_meas hh_sym hh2 (not_image_subset_of_lt hjs ι₁ e)

theorem integral_hoeffdingTopKernelZero_mul_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    {e₁ e₂ : Fin s ↪o Fin n} (hne : e₁ ≠ e₂) :
    ∫ ω, hoeffdingTopKernelZero μ ν s h (fun t ↦ Z (e₁ t) ω) (W e₁ ω) *
        hoeffdingTopKernelZero μ ν s h (fun t ↦ Z (e₂ t) ω) (W e₂ ω) ∂P = 0 := by
  have := hD.prob_μ; have := hD.prob_ν
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hsub : Subsingleton (Fin 0 ↪o Fin n) := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [card_orderEmbedding_fin, Nat.choose_zero_right])
    exact absurd (Subsingleton.elim e₁ e₂) hne
  · let π_n := Measure.pi fun _ : Fin n ↦ μ
    have hmp : MeasurePreserving (fun p : (Fin n → α) × ((Fin s ↪o Fin n) → β) ↦
        (p.1, (p.2 e₁, p.2 e₂)))
        (π_n.prod (Measure.pi fun _ : Fin s ↪o Fin n ↦ ν)) (π_n.prod (ν.prod ν)) :=
      (MeasurePreserving.id π_n).prod (TauCeti.measurePreserving_eval_pair (fun _ ↦ ν) hne)
    have hmp_e : ∀ e : Fin s ↪o Fin n,
        MeasurePreserving (fun q : (Fin n → α) × β ↦ (q.1 ∘ e, q.2)) (π_n.prod ν)
          ((Measure.pi fun _ : Fin s ↦ μ).prod ν) := fun e ↦
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) e.toEmbedding).prod
        (MeasurePreserving.id ν)
    have hf1 : MemLp (fun q : (Fin n → α) × (β × β) ↦
        hoeffdingTopKernelZero μ ν s h (q.1 ∘ e₁) q.2.1) 2 (π_n.prod (ν.prod ν)) :=
      ((memLp_hoeffdingTopKernelZero μ ν hh_meas hh2).comp_measurePreserving
        (hmp_e e₁)).comp_measurePreserving ((MeasurePreserving.id π_n).prod measurePreserving_fst)
    have hf2 : MemLp (fun q : (Fin n → α) × (β × β) ↦
        hoeffdingTopKernelZero μ ν s h (q.1 ∘ e₂) q.2.2) 2 (π_n.prod (ν.prod ν)) :=
      ((memLp_hoeffdingTopKernelZero μ ν hh_meas hh2).comp_measurePreserving
        (hmp_e e₂)).comp_measurePreserving ((MeasurePreserving.id π_n).prod measurePreserving_snd)
    have hmul_int := memLp_mul_integrable hf1 hf2
    refine (integral_comp_hasLaw (hmp.hasLaw.comp hD.hasLaw_joint)
      hmul_int.aestronglyMeasurable).trans ?_
    rw [integral_prod _ hmul_int]
    simp_rw [integral_prod_mul]
    have hae : ∀ e : Fin s ↪o Fin n, ∀ᵐ x ∂π_n,
        ∫ w, hoeffdingTopKernelZero μ ν s h (x ∘ e) w ∂ν = hoeffdingKernel μ ν s h s (x ∘ e) :=
      fun e ↦ (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ)
        e.toEmbedding).quasiMeasurePreserving.ae
          (ae_integral_hoeffdingTopKernelZero_eq_hoeffdingKernel μ ν hs (hh2.integrable one_le_two))
    have hae_eq : (fun x : Fin n → α ↦
        (∫ w₁, hoeffdingTopKernelZero μ ν s h (x ∘ e₁) w₁ ∂ν) *
          (∫ w₂, hoeffdingTopKernelZero μ ν s h (x ∘ e₂) w₂ ∂ν)) =ᵐ[π_n]
        fun x ↦ hoeffdingKernel μ ν s h s (x ∘ e₁) * hoeffdingKernel μ ν s h s (x ∘ e₂) := by
      filter_upwards [hae e₁, hae e₂] with x hx1 hx2; rw [hx1, hx2]
    rw [integral_congr_ae hae_eq]
    exact integral_hoeffdingKernel_mul_eq_zero_of_not_subset μ ν hs le_rfl hh_meas hh_sym hh2
      (not_image_subset_of_ne hne)


end

end OrthogonalityAndVariance

end Papers.arxiv_2509_12356
