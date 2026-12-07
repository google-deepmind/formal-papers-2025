module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Londschien, "The exact distribution
   of the conditional likelihood-ratio test in instrumental variables regression",
   arXiv:2509.04144 (v2), https://arxiv.org/abs/2509.04144. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04144.WeakIVModel

import Mathlib.Basic.Real.ConjExponents
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Concrete Gaussian Linear Instrumental Variables Non-Vacuity Witness

Constructs an explicit non-degenerate Gaussian linear instrumental variables regression sequence
for arbitrary instrument and regressor counts `0 < m ≤ k`, using deterministic orthogonal design
`Z_N ∈ ℝ^{k(N+1) × k}` satisfying `(k(N+1))⁻¹ Z_Nᵀ Z_N = I_k`, full-rank local-to-zero first
stage `Π₀ = [I_m; 0] ∈ ℝ^{k × m}`, and i.i.d. standard Gaussian disturbances
`(ε_i, V_{X, i}) ~ N(0, I_{1+m})`, proving that `WeakIVModel` and `WeakIVAssumption` are jointly
inhabited for every `0 < m ≤ k` (including overidentified regimes `m < k` such as `k = 3, m = 2`
and `k = 2, m = 1`).

## Main declarations & source correspondence (`main.tex`)

- `\label{model:0}`, `\label{ass:0}` (`main.tex:54-77`): `exists_weakIVModel_and_assumption`,
  `exists_weakIVModel_and_assumption_two_one`, `exists_weakIVModel_and_assumption_three_two`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04144

noncomputable section

private def witnessN (k N : ℕ) : ℕ := k * (N + 1)

private abbrev witnessOmega (k m N : ℕ) : Type :=
  (Fin (witnessN k N) × (Unit ⊕ Fin m)) → ℝ

private def witnessP (k m N : ℕ) : Measure (witnessOmega k m N) :=
  Measure.pi fun _ : Fin (witnessN k N) × (Unit ⊕ Fin m) ↦ gaussianReal 0 1

private instance instIsProbabilityMeasureWitnessP (k m N : ℕ) :
    IsProbabilityMeasure (witnessP k m N) := by
  unfold witnessP; infer_instance

private def witnessZ (k N : ℕ) : Matrix (Fin (witnessN k N)) (Fin k) ℝ :=
  Matrix.of fun i r ↦ if (finProdFinEquiv.symm i).1 = r then Real.sqrt k else 0

private def witnessPi0 (k m : ℕ) : Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun r c ↦ if r.val = c.val then 1 else 0

private lemma witnessZ_transpose_mul_self (k N : ℕ) :
    (witnessZ k N)ᵀ * witnessZ k N = (witnessN k N : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hsum : (∑ j : Fin (witnessN k N), witnessZ k N j r * witnessZ k N j s) =
      ∑ p1 : Fin k, ∑ _p2 : Fin (N + 1),
        (if p1 = r then Real.sqrt k else 0) * (if p1 = s then Real.sqrt k else 0) := by
    let e : Fin k × Fin (N + 1) ≃ Fin (witnessN k N) := finProdFinEquiv
    have hinv (p : Fin k × Fin (N + 1)) : finProdFinEquiv.symm (e p) = p :=
      Equiv.symm_apply_apply (finProdFinEquiv (m := k) (n := N + 1)) p
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p1 _ ↦ Finset.sum_congr rfl fun p2 _ ↦ ?_
    dsimp only [witnessZ, Matrix.of_apply]
    rw [hinv]
  rw [hsum]
  by_cases hrs : r = s
  · subst hrs
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, ↓reduceIte,
      Real.mul_self_sqrt (Nat.cast_nonneg k), Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ]
    unfold witnessN; push_cast; ring
  · have h0 : ∀ p1 : Fin k,
        (if p1 = r then Real.sqrt k else 0) * (if p1 = s then Real.sqrt k else 0) = 0 := by
      intro p1
      by_cases h1 : p1 = r
      · subst h1; simp [hrs]
      · simp [h1]
    simp [hrs, h0]

private lemma witnessZ_scaled_sum {k : ℕ} (hk : 0 < k) (N : ℕ) (r1 r2 : Fin k) :
    ∑ x : Fin (witnessN k N),
      ((1 / Real.sqrt (witnessN k N)) * witnessZ k N x r1) *
        ((1 / Real.sqrt (witnessN k N)) * witnessZ k N x r2) =
      if r1 = r2 then 1 else 0 := by
  have hn_pos : 0 < (witnessN k N : ℝ) := by unfold witnessN; positivity
  have hZ := congrFun (congrFun (witnessZ_transpose_mul_self k N) r1) r2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at hZ
  calc _ = ((1 / Real.sqrt (witnessN k N)) * (1 / Real.sqrt (witnessN k N))) *
          ∑ x : Fin (witnessN k N), witnessZ k N x r1 * witnessZ k N x r2 := by
        simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (witnessN k N : ℝ)⁻¹ * (if r1 = r2 then (witnessN k N : ℝ) else 0) := by
        rw [hZ, ← sq, one_div, inv_pow, Real.sq_sqrt hn_pos.le]
    _ = if r1 = r2 then 1 else 0 := by
        split_ifs <;> simp [inv_mul_cancel₀ hn_pos.ne']

private lemma witnessZ_inv_cfc_sqrt {k : ℕ} (hk : 0 < k) (N : ℕ) :
    (CFC.sqrt ((witnessZ k N)ᵀ * witnessZ k N))⁻¹ =
      (1 / Real.sqrt (witnessN k N)) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have hn_pos : 0 < (witnessN k N : ℝ) := by unfold witnessN; positivity
  rw [witnessZ_transpose_mul_self]
  let B : Matrix (Fin k) (Fin k) ℝ := Real.sqrt (witnessN k N) • 1
  have hB_nn : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ B :=
    smul_nonneg (Real.sqrt_nonneg _) Matrix.PosSemidef.one.nonneg
  have hB_sq : B ^ 2 = (witnessN k N : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [sq]; dsimp only [B]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hn_pos.le, Matrix.mul_one]
  rw [← hB_sq, CFC.sqrt_sq B hB_nn]
  refine Matrix.inv_eq_right_inv ?_
  dsimp only [B]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_one_div_cancel (Real.sqrt_pos.mpr hn_pos).ne', one_smul, Matrix.mul_one]

private def witnessWeakIVModel {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    WeakIVModel.{0} k m where
  hm_pos := hm
  hmk := hmk
  n := witnessN k
  hn_tendsto := by
    have hk : 0 < k := lt_of_lt_of_le hm hmk
    exact tendsto_atTop_mono (fun N ↦ Nat.le_trans (Nat.le_succ N)
      (Nat.le_mul_of_pos_left (N + 1) hk)) tendsto_id
  Ω := witnessOmega k m
  instMeas := fun _ ↦ inferInstance
  P := witnessP k m
  instProb := fun N ↦ instIsProbabilityMeasureWitnessP k m N
  Z := fun N _ ↦ witnessZ k N
  eps := fun N ω i ↦ ω (i, Sum.inl ())
  V_X := fun N ω ↦ Matrix.of fun i j ↦ ω (i, Sum.inr j)
  hZ_meas := fun _ ↦ aemeasurable_const
  heps_meas := fun _ ↦
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i, Sum.inl ())).aemeasurable
  hVX_meas := fun _ ↦
    (measurable_pi_iff.2 fun i ↦
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply (i, Sum.inr j)).aemeasurable
  beta0 := 0
  Pi0 := witnessPi0 k m
  hPi0_rank := by
    refine le_antisymm ((Matrix.rank_le_width (witnessPi0 k m)).trans (by simp)) ?_
    have hker : LinearMap.ker (witnessPi0 k m).mulVecLin = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      rw [LinearMap.mem_ker] at hv
      ext j
      have hrow := congrFun hv ⟨j.val, lt_of_lt_of_le j.isLt hmk⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, witnessPi0,
        Matrix.of_apply, Pi.zero_apply] at hrow
      have hsum : (∑ x : Fin m, (if j.val = x.val then (1 : ℝ) else 0) * v x) = v j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hx; simp [Fin.ext_iff.ne.mp hx.symm]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      exact hsum ▸ hrow
    have hdim := (witnessPi0 k m).mulVecLin.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hdim
    change m ≤ (witnessPi0 k m).rank
    exact hdim.symm.le

private def witnessBaseP (m : ℕ) : Measure ((Unit ⊕ Fin m) → ℝ) :=
  Measure.pi fun _ : Unit ⊕ Fin m ↦ gaussianReal 0 1

private instance instIsProbabilityMeasureWitnessBaseP (m : ℕ) :
    IsProbabilityMeasure (witnessBaseP m) := by
  unfold witnessBaseP; infer_instance

private lemma measurePreserving_witnessRow {k m : ℕ} (N : ℕ) (i : Fin (witnessN k N)) :
    MeasurePreserving (fun ω : witnessOmega k m N ↦ fun c : Unit ⊕ Fin m ↦ ω (i, c))
      (witnessP k m N) (witnessBaseP m) := by
  have hind : iIndepFun
      (fun (p : Fin (witnessN k N) × (Unit ⊕ Fin m)) (ω : witnessOmega k m N) ↦ ω p)
      (witnessP k m N) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hind_row : iIndepFun
      (fun (c : Unit ⊕ Fin m) (ω : witnessOmega k m N) ↦ ω (i, c)) (witnessP k m N) :=
    hind.precomp fun _ _ h ↦ (Prod.ext_iff.mp h).2
  have hlaw (c : Unit ⊕ Fin m) :
      HasLaw (fun ω : witnessOmega k m N ↦ ω (i, c)) (gaussianReal 0 1) (witnessP k m N) :=
    ⟨(measurable_pi_apply (i, c)).aemeasurable,
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin (witnessN k N) × (Unit ⊕ Fin m) ↦ gaussianReal 0 1) (i, c)).map_eq⟩
  exact ⟨measurable_pi_iff.2 fun c ↦ measurable_pi_apply (i, c),
    (hind_row.hasLaw_pi hlaw).map_eq⟩

private lemma tendstoInMeasure_witness_rowAvg {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k)
    (f : ((Unit ⊕ Fin m) → ℝ) → ℝ) (hf : MemLp f 2 (witnessBaseP m)) :
    TendstoInMeasure (Measure.infinitePi (witnessP k m))
      (fun N (ω : ∀ N, witnessOmega k m N) ↦
        (1 / (witnessN k N : ℝ)) *
          ∑ i : Fin (witnessN k N), f (fun c : Unit ⊕ Fin m ↦ ω N (i, c)))
      atTop (fun _ ↦ ∫ z, f z ∂witnessBaseP m) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  let μ₀ := ∫ z, f z ∂witnessBaseP m
  let v₀ := Var[f; witnessBaseP m]
  have hk : 0 < k := lt_of_lt_of_le hm hmk
  have hn_pos (N : ℕ) : 0 < (witnessN k N : ℝ) := by unfold witnessN; positivity
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun N ↦ ?_)
    (by simpa only [zero_div] using ((tendsto_const_nhds (x := v₀)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (witnessWeakIVModel hm hmk).hn_tendsto)).div_const (ε ^ 2))
  have hpre : (Measure.infinitePi (witnessP k m)).real
      {ω : ∀ N, witnessOmega k m N |
        ε ≤ ‖(1 / (witnessN k N : ℝ)) *
          ∑ i : Fin (witnessN k N), f (fun c : Unit ⊕ Fin m ↦ ω N (i, c)) - μ₀‖} =
      (witnessP k m N).real
        {ω : witnessOmega k m N |
          ε ≤ |(1 / (witnessN k N : ℝ)) *
            ∑ i : Fin (witnessN k N), f (fun c : Unit ⊕ Fin m ↦ ω (i, c)) - μ₀|} := by
    simp only [Measure.real, Real.norm_eq_abs]; congr 1
    have hmeas : AEMeasurable (fun ω : witnessOmega k m N ↦
        |(1 / (witnessN k N : ℝ)) *
          ∑ i : Fin (witnessN k N), f (fun c : Unit ⊕ Fin m ↦ ω (i, c)) - μ₀|)
        (witnessP k m N) :=
      (((Finset.aemeasurable_fun_sum _ fun i _ ↦
        hf.aemeasurable.comp_quasiMeasurePreserving
          (measurePreserving_witnessRow (m := m) N i).quasiMeasurePreserving).const_mul
          (1 / (witnessN k N : ℝ))).sub
        aemeasurable_const).norm
    exact (measurePreserving_eval_infinitePi (witnessP k m) N).measure_preimage
      (hmeas.nullMeasurable measurableSet_Ici)
  rw [hpre]
  let X_i (i : Fin (witnessN k N)) (ω : witnessOmega k m N) : ℝ :=
    f (fun c : Unit ⊕ Fin m ↦ ω (i, c))
  let S (ω : witnessOmega k m N) : ℝ :=
    (1 / (witnessN k N : ℝ)) * ∑ i : Fin (witnessN k N), X_i i ω
  have hmem_i (i : Fin (witnessN k N)) : MemLp (X_i i) 2 (witnessP k m N) :=
    hf.comp_measurePreserving (measurePreserving_witnessRow (m := m) N i)
  have hsum_mem_aux : ∀ s : Finset (Fin (witnessN k N)),
      MemLp (fun ω : witnessOmega k m N ↦ ∑ i ∈ s, X_i i ω) 2 (witnessP k m N) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hmem_i a).add ih
  have hsum_mem :
      MemLp (fun ω : witnessOmega k m N ↦ ∑ i : Fin (witnessN k N), X_i i ω)
        2 (witnessP k m N) :=
    hsum_mem_aux Finset.univ
  have hmem_S : MemLp S 2 (witnessP k m N) := hsum_mem.const_mul _
  have hint_i (i : Fin (witnessN k N)) : ∫ ω, X_i i ω ∂witnessP k m N = μ₀ := by
    have hmp := measurePreserving_witnessRow (m := m) N i
    change ∫ ω, f (fun c : Unit ⊕ Fin m ↦ ω (i, c)) ∂witnessP k m N = ∫ z, f z ∂witnessBaseP m
    conv_rhs => rw [← hmp.map_eq]
    rw [MeasureTheory.integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)]
  have hint_sum_aux : ∀ s : Finset (Fin (witnessN k N)),
      ∫ ω, (∑ i ∈ s, X_i i ω) ∂witnessP k m N = ∑ i ∈ s, μ₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1_int : Integrable (X_i a) (witnessP k m N) :=
        (hmem_i a).integrable (by norm_num)
      have hs_int : Integrable (fun ω : witnessOmega k m N ↦ ∑ i ∈ s, X_i i ω) (witnessP k m N) :=
        (hsum_mem_aux s).integrable (by norm_num)
      rw [MeasureTheory.integral_add h1_int hs_int, hint_i a, ih]
  have hint_S : ∫ ω, S ω ∂witnessP k m N = μ₀ := by
    simp only [S, integral_const_mul, hint_sum_aux Finset.univ, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    field_simp [(hn_pos N).ne']
  have hind_all : iIndepFun
      (fun (p : Fin (witnessN k N) × (Unit ⊕ Fin m)) (ω : witnessOmega k m N) ↦ ω p)
      (witnessP k m N) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hpair : Pairwise fun i j : Fin (witnessN k N) ↦
      IndepFun (X_i i) (X_i j) (witnessP k m N) := by
    intro i j hij
    let Si : Finset (Fin (witnessN k N) × (Unit ⊕ Fin m)) := Finset.univ.image fun c ↦ (i, c)
    let Sj : Finset (Fin (witnessN k N) × (Unit ⊕ Fin m)) := Finset.univ.image fun c ↦ (j, c)
    have hdisj : Disjoint Si Sj := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨c1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨c2, _, h2⟩
      exact hij (congrArg Prod.fst h2).symm
    have hsub := hind_all.indepFun_finset Si Sj hdisj fun p ↦ measurable_pi_apply p
    have hfi : Measurable fun g : Si → ℝ ↦
        (hf.aemeasurable.mk f) fun c : Unit ⊕ Fin m ↦
          g ⟨(i, c), Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩ :=
      hf.aemeasurable.measurable_mk.comp (measurable_pi_iff.2 fun c ↦ measurable_pi_apply _)
    have hfj : Measurable fun g : Sj → ℝ ↦
        (hf.aemeasurable.mk f) fun c : Unit ⊕ Fin m ↦
          g ⟨(j, c), Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩ :=
      hf.aemeasurable.measurable_mk.comp (measurable_pi_iff.2 fun c ↦ measurable_pi_apply _)
    refine (hsub.comp hfi hfj).congr ?_ ?_
    · filter_upwards [(measurePreserving_witnessRow (m := m) N i).quasiMeasurePreserving.ae
        hf.aemeasurable.ae_eq_mk] with ω hω
      exact hω.symm
    · filter_upwards [(measurePreserving_witnessRow (m := m) N j).quasiMeasurePreserving.ae
        hf.aemeasurable.ae_eq_mk] with ω hω
      exact hω.symm
  have hvar_i (i : Fin (witnessN k N)) : Var[X_i i; witnessP k m N] = v₀ := by
    have hmp := measurePreserving_witnessRow (m := m) N i
    have hid : IdentDistrib (X_i i) f (witnessP k m N) (witnessBaseP m) :=
      { aemeasurable_fst := (hmem_i i).aemeasurable
        aemeasurable_snd := hf.aemeasurable
        map_eq := by
          change (witnessP k m N).map
              (f ∘ fun ω : witnessOmega k m N ↦ fun c : Unit ⊕ Fin m ↦ ω (i, c)) =
            (witnessBaseP m).map f
          rw [← AEMeasurable.map_map_of_aemeasurable
            (by rw [hmp.map_eq]; exact hf.aemeasurable) hmp.measurable.aemeasurable, hmp.map_eq] }
    exact hid.variance_eq
  have hvar_S : Var[S; witnessP k m N] = v₀ / (witnessN k N : ℝ) := by
    have hS_eq : S = fun ω ↦ (1 / (witnessN k N : ℝ)) * (∑ i : Fin (witnessN k N), X_i i) ω := by
      ext ω; simp [S]
    have h1 : Var[S; witnessP k m N] =
        (1 / (witnessN k N : ℝ)) ^ 2 *
          Var[∑ i : Fin (witnessN k N), X_i i; witnessP k m N] := by
      rw [hS_eq]
      exact variance_const_mul (1 / (witnessN k N : ℝ))
        (∑ i : Fin (witnessN k N), X_i i) (witnessP k m N)
    rw [h1, IndepFun.variance_sum (fun i _ ↦ hmem_i i) (hpair.set_pairwise _)]
    simp only [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [(hn_pos N).ne']
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem_S hε
  rw [hint_S, hvar_S] at hcheb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  have hnn : 0 ≤ v₀ / (witnessN k N : ℝ) / ε ^ 2 :=
    div_nonneg (div_nonneg (variance_nonneg _ _) (hn_pos N).le) (sq_nonneg ε)
  rwa [ENNReal.toReal_ofReal hnn] at hreal

private lemma witnessBaseP_coord_memLp4 (m : ℕ) (c : Unit ⊕ Fin m) :
    MemLp (fun z : (Unit ⊕ Fin m) → ℝ ↦ z c) 4 (witnessBaseP m) := by
  have hlaw : HasLaw (fun z : (Unit ⊕ Fin m) → ℝ ↦ z c) (gaussianReal 0 1) (witnessBaseP m) :=
    ⟨(measurable_pi_apply c).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Unit ⊕ Fin m ↦ gaussianReal 0 1) c).map_eq⟩
  exact hlaw.memLp (ProbabilityTheory.memLp_id_gaussianReal (4 : ℝ≥0))

private lemma witnessBaseP_coord_integral_sq (m : ℕ) (c : Unit ⊕ Fin m) :
    ∫ z : (Unit ⊕ Fin m) → ℝ, (z c) ^ 2 ∂witnessBaseP m = 1 := by
  have hmp : MeasurePreserving (fun z : (Unit ⊕ Fin m) → ℝ ↦ z c)
      (witnessBaseP m) (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval (fun _ : Unit ⊕ Fin m ↦ gaussianReal 0 1) c
  have hid : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simp [TauCeti.Probability.integral_sq_gaussianReal]
  rw [← hid, ← hmp.map_eq, MeasureTheory.integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact (measurable_id.pow_const 2).aestronglyMeasurable)]

private lemma witnessBaseP_coord_integral_mul (m : ℕ) {a b : Unit ⊕ Fin m} (hab : a ≠ b) :
    ∫ z : (Unit ⊕ Fin m) → ℝ, z a * z b ∂witnessBaseP m = 0 := by
  have hind : IndepFun (fun z : (Unit ⊕ Fin m) → ℝ ↦ z a) (fun z ↦ z b) (witnessBaseP m) :=
    (iIndepFun_pi (μ := fun _ : Unit ⊕ Fin m ↦ gaussianReal 0 1) fun _ ↦
      measurable_id.aemeasurable).indepFun hab
  rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
    (witnessBaseP_coord_memLp4 m a).aestronglyMeasurable
    (witnessBaseP_coord_memLp4 m b).aestronglyMeasurable]
  have hmp : MeasurePreserving (fun z : (Unit ⊕ Fin m) → ℝ ↦ z a)
      (witnessBaseP m) (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval (fun _ : Unit ⊕ Fin m ↦ gaussianReal 0 1) a
  have h0 : ∫ z : (Unit ⊕ Fin m) → ℝ, z a ∂witnessBaseP m = 0 := by
    have hg : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by simp [integral_id_gaussianReal]
    rw [← hg, ← hmp.map_eq, MeasureTheory.integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact measurable_id.aestronglyMeasurable)]
  rw [h0, zero_mul]

private lemma tendstoInMeasure_witness_coordwise {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : ℕ → α → (ι → ℝ)} {c : ι → ℝ}
    (hf : ∀ n, AEMeasurable (f n) μ)
    (hcoord : ∀ j : ι, TendstoInMeasure μ (fun n x ↦ f n x j) atTop (fun _ ↦ c j)) :
    TendstoInMeasure μ f atTop (fun _ ↦ c) := by
  classical
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n ↦ (hf n).aestronglyMeasurable]
  intro ns hns
  have hsub : ∀ s : Finset ι, ∃ ns' : ℕ → ℕ, StrictMono ns' ∧
      ∀ j ∈ s, ∀ᵐ x ∂μ, Tendsto (fun r ↦ f (ns (ns' r)) x j) atTop (𝓝 (c j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun j hj ↦ absurd hj (Finset.notMem_empty j)⟩
    | @insert a s ha ih =>
      obtain ⟨ns₁, hns₁, hae₁⟩ := ih
      have ha_lim := (exists_seq_tendstoInMeasure_atTop_iff fun n ↦
        ((measurable_pi_apply a).comp_aemeasurable (hf n)).aestronglyMeasurable).mp
        (hcoord a) (ns ∘ ns₁) (hns.comp hns₁)
      obtain ⟨ns₂, hns₂, hae₂⟩ := ha_lim
      refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj_s
      · exact hae₂
      · exact (hae₁ j hj_s).mono fun x hx ↦ hx.comp hns₂.tendsto_atTop
  obtain ⟨ns', hns', hae⟩ := hsub Finset.univ
  refine ⟨ns', hns', ?_⟩
  have hall : ∀ᵐ x ∂μ, ∀ j : ι, Tendsto (fun r ↦ f (ns (ns' r)) x j) atTop (𝓝 (c j)) :=
    ae_all_iff.2 fun j ↦ hae j (Finset.mem_univ j)
  exact hall.mono fun x hx ↦ tendsto_pi_nhds.2 hx

private def witnessWeakIVAssumption {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    WeakIVAssumption (witnessWeakIVModel hm hmk) where
  sigmaSqEps := 1
  hsigmaSqEps_pos := zero_lt_one
  omegaEpsVX := 0
  omegaVX := 1
  Q := 1
  hQ_posDef := Matrix.PosDef.one
  Omega := 1
  hOmega_eq := by ext i j; rcases i with ⟨⟩ | r <;> rcases j with ⟨⟩ | c <;> simp [Matrix.one_apply]
  hOmega_posDef := Matrix.PosDef.one
  htendsto_eps_sq := by
    have : ENNReal.HolderTriple 4 4 2 :=
      (ENNReal.holderTriple_coe_iff (by norm_num)).2 ⟨by norm_num, by norm_num, by norm_num⟩
    have hmem : MemLp (fun z : (Unit ⊕ Fin m) → ℝ ↦ (z (Sum.inl ())) ^ 2) 2 (witnessBaseP m) := by
      simp only [sq]
      exact (witnessBaseP_coord_memLp4 m (Sum.inl ())).mul
        (witnessBaseP_coord_memLp4 m (Sum.inl ()))
    have hlim := tendstoInMeasure_witness_rowAvg hm hmk
      (fun z : (Unit ⊕ Fin m) → ℝ ↦ (z (Sum.inl ())) ^ 2) hmem
    rw [witnessBaseP_coord_integral_sq m (Sum.inl ())] at hlim
    refine hlim.congr' (Eventually.of_forall fun N ↦ ae_of_all _ fun ω ↦ ?_)
      (ae_of_all _ fun _ ↦ rfl)
    simp only [witnessWeakIVModel, dotProduct, sq]; rfl
  htendsto_eps_VX := fun j ↦ by
    have : ENNReal.HolderTriple 4 4 2 :=
      (ENNReal.holderTriple_coe_iff (by norm_num)).2 ⟨by norm_num, by norm_num, by norm_num⟩
    have hmem : MemLp (fun z : (Unit ⊕ Fin m) → ℝ ↦ z (Sum.inl ()) * z (Sum.inr j))
        2 (witnessBaseP m) :=
      (witnessBaseP_coord_memLp4 m (Sum.inl ())).mul (witnessBaseP_coord_memLp4 m (Sum.inr j))
    have hlim := tendstoInMeasure_witness_rowAvg hm hmk
      (fun z : (Unit ⊕ Fin m) → ℝ ↦ z (Sum.inl ()) * z (Sum.inr j)) hmem
    rw [witnessBaseP_coord_integral_mul m Sum.inl_ne_inr] at hlim
    refine hlim.congr' (Eventually.of_forall fun N ↦ ae_of_all _ fun ω ↦ ?_)
      (ae_of_all _ fun _ ↦ rfl)
    simp only [witnessWeakIVModel, dotProduct]; rfl
  htendsto_VX_sq := by
    have : ENNReal.HolderTriple 4 4 2 :=
      (ENNReal.holderTriple_coe_iff (by norm_num)).2 ⟨by norm_num, by norm_num, by norm_num⟩
    have hcoord (p : Fin m × Fin m) : TendstoInMeasure (Measure.infinitePi (witnessP k m))
        (fun N (ω : ∀ K, witnessOmega k m K) ↦
          ((1 / (witnessN k N : ℝ)) •
            (((witnessWeakIVModel hm hmk).V_X N (ω N))ᵀ *
              (witnessWeakIVModel hm hmk).V_X N (ω N))) p.1 p.2)
        atTop (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) p.1 p.2) := by
      have hmem : MemLp (fun z : (Unit ⊕ Fin m) → ℝ ↦ z (Sum.inr p.1) * z (Sum.inr p.2))
          2 (witnessBaseP m) :=
        (witnessBaseP_coord_memLp4 m (Sum.inr p.1)).mul
          (witnessBaseP_coord_memLp4 m (Sum.inr p.2))
      have hlim := tendstoInMeasure_witness_rowAvg hm hmk
        (fun z : (Unit ⊕ Fin m) → ℝ ↦ z (Sum.inr p.1) * z (Sum.inr p.2)) hmem
      have hint : ∫ z : (Unit ⊕ Fin m) → ℝ, z (Sum.inr p.1) * z (Sum.inr p.2) ∂witnessBaseP m =
          (1 : Matrix (Fin m) (Fin m) ℝ) p.1 p.2 := by
        by_cases hp : p.1 = p.2
        · rw [hp, Matrix.one_apply_eq]
          simpa only [sq] using witnessBaseP_coord_integral_sq m (Sum.inr p.2)
        · rw [Matrix.one_apply_ne hp]
          exact witnessBaseP_coord_integral_mul m (fun h ↦ hp (Sum.inr.inj h))
      rw [hint] at hlim
      refine hlim.congr' (Eventually.of_forall fun N ↦ ae_of_all _ fun ω ↦ ?_)
        (ae_of_all _ fun _ ↦ rfl)
      simp only [witnessWeakIVModel, Matrix.smul_apply, smul_eq_mul]; rfl
    have hf_m (N : ℕ) : AEMeasurable
        (fun (ω : ∀ K, witnessOmega k m K) (p : Fin m × Fin m) ↦
          ((1 / (witnessN k N : ℝ)) •
            (((witnessWeakIVModel hm hmk).V_X N (ω N))ᵀ *
              (witnessWeakIVModel hm hmk).V_X N (ω N))) p.1 p.2)
        (Measure.infinitePi (witnessP k m)) :=
      aemeasurable_pi_iff.2 fun p ↦ aemeasurable_eval_inf (witnessWeakIVModel hm hmk)
        (fun K ↦ (Matrix.measurable_apply (i := p.1) (j := p.2)).comp_aemeasurable
          ((continuous_const_smul (1 / (witnessN k K : ℝ))).measurable.comp_aemeasurable
            (TauCeti.measurable_matrix_mul.comp_aemeasurable
              ((measurable_matrix_transpose.comp_aemeasurable
                ((witnessWeakIVModel hm hmk).hVX_meas K)).prodMk
                ((witnessWeakIVModel hm hmk).hVX_meas K))))) N
    have hcoords := tendstoInMeasure_witness_coordwise hf_m hcoord
    have hvx_m (K : ℕ) : AEMeasurable (fun x : witnessOmega k m K ↦
        (1 / (witnessN k K : ℝ)) •
          (((witnessWeakIVModel hm hmk).V_X K x)ᵀ *
            (witnessWeakIVModel hm hmk).V_X K x)) (witnessP k m K) :=
      (continuous_const_smul (1 / (witnessN k K : ℝ))).measurable.comp_aemeasurable
        (TauCeti.measurable_matrix_mul.comp_aemeasurable
          ((measurable_matrix_transpose.comp_aemeasurable
            ((witnessWeakIVModel hm hmk).hVX_meas K)).prodMk
            ((witnessWeakIVModel hm hmk).hVX_meas K)))
    have hinf_m (N : ℕ) : AEMeasurable
        (fun ω : ∀ K, witnessOmega k m K ↦
          (1 / (witnessN k N : ℝ)) •
            (((witnessWeakIVModel hm hmk).V_X N (ω N))ᵀ *
              (witnessWeakIVModel hm hmk).V_X N (ω N)))
        (Measure.infinitePi (witnessP k m)) :=
      aemeasurable_eval_inf (witnessWeakIVModel hm hmk) hvx_m N
    change TendstoInMeasure (Measure.infinitePi (witnessP k m))
      (fun N (ω : ∀ K, witnessOmega k m K) ↦
        (1 / (witnessN k N : ℝ)) •
          (((witnessWeakIVModel hm hmk).V_X N (ω N))ᵀ *
            (witnessWeakIVModel hm hmk).V_X N (ω N)))
      atTop (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ))
    rw [exists_seq_tendstoInMeasure_atTop_iff (fun N ↦ (hinf_m N).aestronglyMeasurable)]
    intro ns hns
    obtain ⟨ns', hns', hae⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun N ↦
      (hf_m N).aestronglyMeasurable).mp hcoords ns hns
    refine ⟨ns', hns', hae.mono fun ω hω ↦ ?_⟩
    have hcont_mat : Continuous fun B : Fin m × Fin m → ℝ ↦
        (Matrix.of fun i j ↦ B (i, j) : Matrix (Fin m) (Fin m) ℝ) :=
      continuous_matrix fun i j ↦ continuous_apply (i, j)
    exact hcont_mat.continuousAt.tendsto.comp hω
  htendsto_vecPsi := by
    have hk : 0 < k := lt_of_lt_of_le hm hmk
    let L (N : ℕ) :
        Matrix ((Unit ⊕ Fin m) × Fin k) (Fin (witnessN k N) × (Unit ⊕ Fin m)) ℝ :=
      Matrix.of fun row col ↦
        if row.1 = col.2 then (1 / Real.sqrt (witnessN k N)) * witnessZ k N col.1 row.2 else 0
    have hL_cov (N : ℕ) :
        L N * (1 : Matrix (Fin (witnessN k N) × (Unit ⊕ Fin m))
            (Fin (witnessN k N) × (Unit ⊕ Fin m)) ℝ) * (L N)ᵀ = 1 := by
      rw [Matrix.mul_one]
      ext ⟨a1, r1⟩ ⟨a2, r2⟩
      simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      by_cases ha : a1 = a2
      · subst ha
        have hterm (b : Unit ⊕ Fin m) :
            (∑ i : Fin (witnessN k N),
              (if a1 = b then 1 / Real.sqrt (witnessN k N) * witnessZ k N i r1 else 0) *
              (if a1 = b then 1 / Real.sqrt (witnessN k N) * witnessZ k N i r2 else 0)) =
            if b = a1 then
              ∑ i : Fin (witnessN k N),
                (1 / Real.sqrt (witnessN k N) * witnessZ k N i r1) *
                  (1 / Real.sqrt (witnessN k N) * witnessZ k N i r2)
            else 0 := by
          by_cases hb : b = a1
          · subst hb; simp
          · simp [Ne.symm hb, hb]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          witnessZ_scaled_sum hk N r1 r2, Prod.mk.injEq, true_and]
      · have h0 : ∀ (b : Unit ⊕ Fin m) (i : Fin (witnessN k N)),
            (if a1 = b then 1 / Real.sqrt (witnessN k N) * witnessZ k N i r1 else 0) *
            (if a2 = b then 1 / Real.sqrt (witnessN k N) * witnessZ k N i r2 else 0) = 0 := by
          intro b i
          by_cases h1 : a1 = b
          · subst h1; simp [Ne.symm ha]
          · simp [h1]
        simp_rw [h0]
        simp [ha]
    have hvec_eq (N : ℕ) :
        (witnessWeakIVModel hm hmk).vecPsi N =
          (fun x : EuclideanSpace ℝ (Fin (witnessN k N) × (Unit ⊕ Fin m)) ↦
            (L N).toEuclideanLin x + 0) ∘ WithLp.toLp 2 := by
      ext ω row
      let ω' : witnessOmega k m N := ω
      rw [WeakIVModel.vecPsi_def, WeakIVModel.psiMat_def, WithLp.ofLp_toLp]
      rcases row with ⟨⟨⟩ | j, r⟩
      · rw [colConcat_apply_inl, WeakIVModel.psiEps_def]
        have hgram : ((witnessWeakIVModel hm hmk).Z N ω)ᵀ * (witnessWeakIVModel hm hmk).Z N ω =
            (witnessZ k N)ᵀ * witnessZ k N := rfl
        rw [hgram, witnessZ_inv_cfc_sqrt hk N]
        change (((1 / Real.sqrt (witnessN k N)) • (1 : Matrix (Fin k) (Fin k) ℝ) *
            (witnessZ k N)ᵀ).mulVec fun i ↦ ω' (i, Sum.inl ())) r =
          ((L N).toEuclideanLin (WithLp.toLp 2 ω') + 0).ofLp (Sum.inl (), r)
        rw [PiLp.add_apply, PiLp.zero_apply, add_zero]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
          dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul, L, Matrix.of_apply, ↓reduceIte,
          zero_mul, mul_ite, mul_one, mul_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ]
      · rw [colConcat_apply_inr, WeakIVModel.psiVX_def]
        have hgram : ((witnessWeakIVModel hm hmk).Z N ω)ᵀ * (witnessWeakIVModel hm hmk).Z N ω =
            (witnessZ k N)ᵀ * witnessZ k N := rfl
        rw [hgram, witnessZ_inv_cfc_sqrt hk N]
        change ((1 / Real.sqrt (witnessN k N)) • (1 : Matrix (Fin k) (Fin k) ℝ) *
            (witnessZ k N)ᵀ * Matrix.of fun i c ↦ ω' (i, Sum.inr c)) r j =
          ((L N).toEuclideanLin (WithLp.toLp 2 ω') + 0).ofLp (Sum.inr j, r)
        rw [PiLp.add_apply, PiLp.zero_apply, add_zero]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
          dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul, L, Matrix.of_apply, ↓reduceIte,
          zero_mul, mul_ite, mul_one, mul_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ]
    have hmap_eq (N : ℕ) :
        (witnessP k m N).map ((witnessWeakIVModel hm hmk).vecPsi N) =
          ProbabilityTheory.multivariateGaussian
            (0 : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k))
            (1 : Matrix ((Unit ⊕ Fin m) × Fin k) ((Unit ⊕ Fin m) × Fin k) ℝ) := by
      have hmeas_lin :
          Measurable fun x : EuclideanSpace ℝ (Fin (witnessN k N) × (Unit ⊕ Fin m)) ↦
            (L N).toEuclideanLin x + 0 := by fun_prop
      have hpi0 :
          ProbabilityTheory.multivariateGaussian
            (0 : EuclideanSpace ℝ (Fin (witnessN k N) × (Unit ⊕ Fin m))) 1 =
          (Measure.pi fun _ : Fin (witnessN k N) × (Unit ⊕ Fin m) ↦ gaussianReal 0 1).map
            (WithLp.toLp 2) := by
        simpa using TauCeti.Probability.multivariateGaussian_one_eq_map_pi
          (0 : EuclideanSpace ℝ (Fin (witnessN k N) × (Unit ⊕ Fin m)))
      rw [hvec_eq N]
      change ((Measure.pi fun _ : Fin (witnessN k N) × (Unit ⊕ Fin m) ↦ gaussianReal 0 1).map
        ((fun x ↦ (L N).toEuclideanLin x + 0) ∘ WithLp.toLp 2)) = _
      rw [← Measure.map_map hmeas_lin (PiLp.continuous_toLp 2 _).measurable, ← hpi0]
      have haff := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin (witnessN k N) × (Unit ⊕ Fin m)))
        Matrix.PosSemidef.one (L N) 0
      simpa only [add_zero, map_zero, hL_cov N] using haff
    refine ⟨aemeasurable_vecPsi (witnessWeakIVModel hm hmk), aemeasurable_id, ?_⟩
    have hkron : Matrix.kronecker (1 : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ)
        (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
      ext ⟨a, b⟩ ⟨c, d⟩
      by_cases hac : a = c <;> by_cases hbd : b = d <;>
        simp [Matrix.kronecker, Matrix.one_apply, hac, hbd]
    have hpm : (fun N ↦ (⟨((witnessWeakIVModel hm hmk).P N).map
        ((witnessWeakIVModel hm hmk).vecPsi N), inferInstance⟩ : ProbabilityMeasure _)) =
        fun _ ↦ ⟨(ProbabilityTheory.multivariateGaussian 0
          (Matrix.kronecker (1 : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ)
            (1 : Matrix (Fin k) (Fin k) ℝ))).map id,
          inferInstance⟩ := by
      ext N : 1
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.coe_mk, Measure.map_id, hkron]
      exact hmap_eq N
    rw [hpm]; exact tendsto_const_nhds
  htendsto_Z_sq := by
    have hk : 0 < k := lt_of_lt_of_le hm hmk
    have hn_pos (N : ℕ) : 0 < (witnessN k N : ℝ) := by unfold witnessN; positivity
    have heq (N : ℕ) (ω : ∀ K, witnessOmega k m K) :
        (1 / ((witnessWeakIVModel hm hmk).n N : ℝ)) •
          (((witnessWeakIVModel hm hmk).Z N (ω N))ᵀ * (witnessWeakIVModel hm hmk).Z N (ω N)) =
        (1 : Matrix (Fin k) (Fin k) ℝ) := by
      change (1 / (witnessN k N : ℝ)) • ((witnessZ k N)ᵀ * witnessZ k N) = 1
      rw [witnessZ_transpose_mul_self, smul_smul, one_div_mul_cancel (hn_pos N).ne', one_smul]
    exact (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds)).congr'
      (Eventually.of_forall fun N ↦ ae_of_all _ fun ω ↦ (heq N ω).symm)
      (ae_of_all _ fun _ ↦ rfl)

/-- **Joint non-vacuity of `WeakIVModel` and `WeakIVAssumption`**: for every instrument dimension
`k` and endogenous dimension `m` with `0 < m ≤ k`, there exists a concrete weak-IV regression
sequence satisfying every assumption of `WeakIVModel` and `WeakIVAssumption`. -/
theorem exists_weakIVModel_and_assumption {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    ∃ (M : WeakIVModel.{0} k m), Nonempty (WeakIVAssumption M) :=
  ⟨witnessWeakIVModel hm hmk, ⟨witnessWeakIVAssumption hm hmk⟩⟩

/-- Concrete overidentified weak-IV witness for `k = 2, m = 1`. -/
theorem exists_weakIVModel_and_assumption_two_one :
    ∃ (M : WeakIVModel.{0} 2 1), Nonempty (WeakIVAssumption M) :=
  exists_weakIVModel_and_assumption Nat.one_pos (by decide)

/-- Concrete multi-endogenous overidentified weak-IV witness for `k = 3, m = 2`. -/
theorem exists_weakIVModel_and_assumption_three_two :
    ∃ (M : WeakIVModel.{0} 3 2), Nonempty (WeakIVAssumption M) :=
  exists_weakIVModel_and_assumption (by decide) (by decide)

end

end Papers.arxiv_2509_04144
