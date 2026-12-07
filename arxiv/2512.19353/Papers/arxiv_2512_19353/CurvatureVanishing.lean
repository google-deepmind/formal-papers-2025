module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyun Xu, Ming Xu, "Left invariant complex
   Finsler metrics on a complex Lie group", arXiv:2512.19353v2, https://arxiv.org/abs/2512.19353v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.Complex.ChernConnection
public import PaperLib.Geometry.Finsler.Complex.NonHermitianNorm
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Papers.arxiv_2512_19353.ChartFrameTensor
public import Papers.arxiv_2512_19353.Defs
public import Papers.arxiv_2512_19353.FrameMetricTensor
public import Papers.arxiv_2512_19353.InvariantFrames
public import Papers.arxiv_2512_19353.InvariantVectors
public import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Vanishing of Holomorphic Sectional Curvature for `arXiv:2512.19353`

Formalization of Section 4.3 (Equations (4.13)–(4.16) and Theorem 1.4 `\label{main-thm-3}`) of
`arXiv:2512.19353`, showing that every left-invariant complex Finsler metric on a complex Lie
group has identically vanishing holomorphic sectional curvature, together with explicit
non-Hermitian non-abelian (`GL(2, ℂ)`) and abelian (`(ℂ × ℂ)ˣ`) intended-domain witnesses in
`namespace Papers.arxiv_2512_19353`.

All declarations in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_19353

open Bundle Complex ComplexConjugate ComplexFinsler Filter Function Manifold Matrix Set TauCeti
  Topology VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

section WirtingerHelpers

private lemma partialZ_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (be : Module.Basis (Fin n) ℂ E) (k : Fin n) (f₁ f₂ : E → E → ℂ) {z w : E}
    (h : (fun z' ↦ f₁ z' w) =ᶠ[𝓝 z] fun z' ↦ f₂ z' w) :
    partialZ be k f₁ z w = partialZ be k f₂ z w := by
  simp only [partialZ_apply, h.wirtingerDeriv_eq]

private lemma partialZBar_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (be : Module.Basis (Fin n) ℂ E) (l : Fin n) (f₁ f₂ : E → E → ℂ) {z w : E}
    (h : (fun z' ↦ f₁ z' w) =ᶠ[𝓝 z] fun z' ↦ f₂ z' w) :
    partialZBar be l f₁ z w = partialZBar be l f₂ z w := by
  simp only [partialZBar_apply, h.conjWirtingerDeriv_eq]

private lemma partialZ_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (be : Module.Basis (Fin n) ℂ E) (k : Fin n) {ι : Type*} (s : Finset ι)
    (f : ι → E → E → ℂ) {z w : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun z' ↦ f i z' w) z) :
    partialZ be k (fun z' w' ↦ ∑ i ∈ s, f i z' w') z w = ∑ i ∈ s, partialZ be k (f i) z w := by
  simp only [partialZ_apply, TauCeti.wirtingerDeriv_apply, fderiv_fun_sum hf, sum_apply,
    smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]

private lemma partialZBar_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (be : Module.Basis (Fin n) ℂ E) (l : Fin n) {ι : Type*} (s : Finset ι)
    (f : ι → E → E → ℂ) {z w : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun z' ↦ f i z' w) z) :
    partialZBar be l (fun z' w' ↦ ∑ i ∈ s, f i z' w') z w =
      ∑ i ∈ s, partialZBar be l (f i) z w := by
  simp only [partialZBar_apply, TauCeti.conjWirtingerDeriv_apply, fderiv_fun_sum hf, sum_apply,
    smul_add, Finset.smul_sum, Finset.sum_add_distrib]

private lemma partialZ_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (be : Module.Basis (Fin n) ℂ E) (k : Fin n) {f g : E → E → ℂ} {z w : E}
    (hf : DifferentiableAt ℝ (fun z' ↦ f z' w) z)
    (hg : DifferentiableAt ℝ (fun z' ↦ g z' w) z) :
    partialZ be k (fun z' w' ↦ f z' w' + g z' w') z w =
      partialZ be k f z w + partialZ be k g z w := by
  simp only [partialZ_apply, TauCeti.wirtingerDeriv_apply, fderiv_fun_add hf hg, add_apply]; ring

private lemma partialZ_conj_holomorphic_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} (be : Module.Basis (Fin n) ℂ E) (k : Fin n)
    {f : E → ℂ} {z w : E} (hf : DifferentiableAt ℂ f z) :
    partialZ be k (fun z' _ ↦ conj (f z')) z w = 0 := by
  have hc : partialZ be k (fun z' _ ↦ conj (f z')) z w =
      conj (partialZBar be k (fun z' _ ↦ f z') z w) := by
    simpa only [conj_conj] using
      congrArg conj (conj_partialZ be k (fun z' (_ : E) ↦ conj (f z')) z w)
  rw [hc, partialZBar_eq_zero_of_differentiableAt be k hf, map_zero]

private lemma partialZ_partialZBar_conj_holomorphic_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} (be : Module.Basis (Fin n) ℂ E) (k l : Fin n)
    {f : E → ℂ} {z w : E} (hf : ∀ᶠ z' in 𝓝 z, ContDiffAt ℂ ∞ f z') :
    partialZ be k (partialZBar be l (fun z' _ ↦ conj (f z'))) z w = 0 := by
  have hcd1 : ContDiffAt ℝ ∞ (fun z' ↦ conj (f z')) z :=
    (Complex.conjCLE.contDiff (n := ∞)).contDiffAt.comp z (hf.self_of_nhds.restrict_scalars ℝ)
  have hcd : ContDiffAt ℝ ∞ (Function.uncurry fun z' (_ : E) ↦ conj (f z')) (z, w) :=
    ContDiffAt.comp (g := fun z' ↦ conj (f z')) (f := Prod.fst) (z, w) hcd1 contDiffAt_fst
  rw [partialZ_partialZBar_comm be k l (hcd.of_le (by simp))]
  have hev : (fun z' ↦ partialZ be k (fun x _ ↦ conj (f x)) z' w) =ᶠ[𝓝 z] fun _ ↦ 0 :=
    hf.mono fun _ hz' ↦ partialZ_conj_holomorphic_eq_zero be k (hz'.differentiableAt (by simp))
  rw [partialZBar_congr be l _ (fun _ _ ↦ 0) hev, partialZBar_zero]

private lemma partialZ_mul3_mid_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (be : Module.Basis (Fin n) ℂ E) (k : Fin n) {a b c : E → E → ℂ} {z w : E}
    (ha : DifferentiableAt ℝ (fun z' ↦ a z' w) z) (hb : DifferentiableAt ℝ (fun z' ↦ b z' w) z)
    (hc : DifferentiableAt ℝ (fun z' ↦ c z' w) z) (hb0 : partialZ be k b z w = 0) :
    partialZ be k (fun z' w' ↦ a z' w' * b z' w' * c z' w') z w =
      a z w * b z w * partialZ be k c z w + partialZ be k a z w * b z w * c z w := by
  rw [partialZ_mul be k (ha.fun_mul hb) hc, partialZ_mul be k ha hb, hb0, mul_zero, zero_add]

private lemma differentiableAt_fst_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → E → ℂ} {z w : E}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (z, w)) : DifferentiableAt ℝ (fun x ↦ f x w) z :=
  (hf.differentiableAt (by simp)).comp (f := fun x : E ↦ (x, w)) z
    (differentiableAt_id.prodMk (differentiableAt_const w))

end WirtingerHelpers

section CurvatureReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]

private abbrev chartG (F : TangentBundle 𝓘(ℂ, E) G → ℝ) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    (p q : Fin n) (z' w' : E) : ℂ :=
  frameMetricTensor F b (e.symm z')
    (fun r ↦ leftFrameCoord b r ((tangentHolomorphicChart e he).symm (z', w'))) p q

private lemma contDiffAt_leftFrameCoord_chart_tuple
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z : E} (hz : z ∈ e.target) (w : E) :
    ContDiffAt ℝ ∞ (fun q : E × E ↦ fun r : Fin n ↦
      leftFrameCoord b r ((tangentHolomorphicChart e he).symm q)) (z, w) := by
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  have hcd : ContDiffAt ℂ ∞ (fun q : E × E ↦ fun r : Fin n ↦
      ∑ i : Fin n, leftFrameInvMat b e be q.1 r i * be.repr q.2 i) (z, w) := by
    rw [contDiffAt_pi]
    exact fun r ↦ ContDiffAt.sum fun i _ ↦
      ((contDiffAt_leftFrameInvMat b e be he hz r i).comp (z, w) contDiffAt_fst).mul
        ((be.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp (z, w) contDiffAt_snd)
  refine (hcd.restrict_scalars ℝ).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((e.open_target.prod isOpen_univ).mem_nhds ⟨hz, Set.mem_univ w⟩)
      fun q hq ↦ funext fun r ↦ leftFrameCoord_symm_eq b e be he hq.1 q.2 r)

private lemma contDiffAt_frameMetricTensor_chart
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (p q : Fin n) : ContDiffAt ℝ ∞ (Function.uncurry (chartG F b e he p q)) (z, w) := by
  have heq : Function.uncurry (chartG F b e he p q) = fun x : E × E ↦ frameMetricTensor F b 1
      (fun r ↦ leftFrameCoord b r ((tangentHolomorphicChart e he).symm x)) p q := by
    ext ⟨z', w'⟩; exact congrFun (congrFun (frameMetricTensor_eq_one b hF (e.symm z') _) p) q
  rw [heq]
  exact (contDiffAt_frameMetricTensor_entry b hF 1 (leftFrameCoord_symm_ne_zero b e he hz hw) p q
    ).comp (z, w) (contDiffAt_leftFrameCoord_chart_tuple b e be he hz w)

private lemma diff_invMat_R {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z : E} (hz : z ∈ e.target) (p i : Fin n) :
    DifferentiableAt ℝ (fun z' ↦ leftFrameInvMat b e be z' p i) z :=
  ((contDiffAt_leftFrameInvMat b e be he hz p i).differentiableAt (by simp)).restrictScalars ℝ

private lemma diff_conjInvMat_R {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z : E} (hz : z ∈ e.target) (q j : Fin n) :
    DifferentiableAt ℝ (fun z' ↦ conj (leftFrameInvMat b e be z' q j)) z :=
  Complex.conjCLE.differentiableAt.comp z (diff_invMat_R b e be he hz q j)

private lemma partialZ_metricTensor_eq
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i q k : Fin n) :
    partialZ be k (fun z' w' ↦ metricTensor F e he be z' w' i q) z w =
      ∑ s : Fin n, ∑ t : Fin n, conj (leftFrameInvMat b e be z t q) *
        (partialZ be k (fun z' _ ↦ leftFrameInvMat b e be z' s i) z w * chartG F b e he s t z w +
          leftFrameInvMat b e be z s i * partialZ be k (chartG F b e he s t) z w) := by
  let B := leftFrameInvMat b e be; let Gf := chartG F b e he
  have hB_R s := diff_invMat_R b e be he hz s i
  have hBc_R t := diff_conjInvMat_R b e be he hz t q
  have hG_R s t := differentiableAt_fst_of_contDiffAt
    (contDiffAt_frameMetricTensor_chart hF b e be he hz hw s t)
  have hterm s t := ((hB_R s).mul (hBc_R t)).mul (hG_R s t)
  rw [partialZ_congr be k _ (fun z' w' ↦ ∑ s, ∑ t, B z' s i * conj (B z' t q) * Gf s t z' w')
      (Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun z' hz' ↦
        metricTensor_eq_frameMetricTensor b hF e be he hz' hw i q),
    partialZ_finset_sum be k Finset.univ _ fun s _ ↦ DifferentiableAt.fun_sum fun t _ ↦ hterm s t]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [partialZ_finset_sum be k Finset.univ _ fun t _ ↦ hterm s t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [partialZ_mul3_mid_zero be k (b := fun z' _ ↦ conj (B z' t q)) (hB_R s) (hBc_R t)
    (hG_R s t) (partialZ_conj_holomorphic_eq_zero be k
      ((contDiffAt_leftFrameInvMat b e be he hz t q).differentiableAt (by simp)))]; ring

private lemma partialZBar_metricTensor_eq
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (p j l : Fin n) :
    partialZBar be l (fun z' w' ↦ metricTensor F e he be z' w' p j) z w =
      ∑ α : Fin n, ∑ β : Fin n, leftFrameInvMat b e be z α p *
        (partialZBar be l (fun z' _ ↦ conj (leftFrameInvMat b e be z' β j)) z w *
          chartG F b e he α β z w +
        conj (leftFrameInvMat b e be z β j) * partialZBar be l (chartG F b e he α β) z w) := by
  let B := leftFrameInvMat b e be; let Gf := chartG F b e he
  have hB_R α := diff_invMat_R b e be he hz α p
  have hBc_R β := diff_conjInvMat_R b e be he hz β j
  have hG_R α β := differentiableAt_fst_of_contDiffAt
    (contDiffAt_frameMetricTensor_chart hF b e be he hz hw α β)
  have hterm α β := ((hB_R α).mul (hBc_R β)).mul (hG_R α β)
  rw [partialZBar_congr be l _ (fun z' w' ↦ ∑ α, ∑ β, B z' α p * conj (B z' β j) * Gf α β z' w')
      (Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun z' hz' ↦
        metricTensor_eq_frameMetricTensor b hF e be he hz' hw p j),
    partialZBar_finset_sum be l Finset.univ _
      fun α _ ↦ DifferentiableAt.fun_sum fun β _ ↦ hterm α β]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [partialZBar_finset_sum be l Finset.univ _ fun β _ ↦ hterm α β]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show (fun z' w' ↦ B z' α p * conj (B z' β j) * Gf α β z' w') =
        fun z' w' ↦ B z' α p * (conj (B z' β j) * Gf α β z' w') from
      funext₂ fun _ _ ↦ mul_assoc _ _ _,
    partialZBar_mul be l (hB_R α) ((hBc_R β).mul (hG_R α β)),
    partialZBar_eq_zero_of_differentiableAt be l (f := fun z' _ ↦ B z' α p)
      ((contDiffAt_leftFrameInvMat b e be he hz α p).differentiableAt (by simp)),
    zero_mul, add_zero, partialZBar_mul be l (hBc_R β) (hG_R α β)]; ring

private lemma partialZ_partialZBar_metricTensor_eq
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i j k l : Fin n) :
    partialZ be k (partialZBar be l (fun z' w' ↦ metricTensor F e he be z' w' i j)) z w =
      ∑ p : Fin n, ∑ q : Fin n,
        (partialZ be k (fun z' _ ↦ leftFrameInvMat b e be z' p i) z w *
            partialZBar be l (fun z' _ ↦ conj (leftFrameInvMat b e be z' q j)) z w *
            chartG F b e he p q z w +
          leftFrameInvMat b e be z p i * conj (leftFrameInvMat b e be z q j) *
            partialZ be k (partialZBar be l (chartG F b e he p q)) z w +
          partialZ be k (fun z' _ ↦ leftFrameInvMat b e be z' p i) z w *
            conj (leftFrameInvMat b e be z q j) * partialZBar be l (chartG F b e he p q) z w +
          leftFrameInvMat b e be z p i *
            partialZBar be l (fun z' _ ↦ conj (leftFrameInvMat b e be z' q j)) z w *
            partialZ be k (chartG F b e he p q) z w) := by
  let B := leftFrameInvMat b e be; let Gf := chartG F b e he
  have hB_R p := diff_invMat_R b e be he hz p i; have hBc_R q := diff_conjInvMat_R b e be he hz q j
  have hBc_bar_R (q : Fin n) :
      DifferentiableAt ℝ (fun z' ↦ partialZBar be l (fun x _ ↦ conj (B x q j)) z' w) z :=
    differentiableAt_fst_of_contDiffAt (contDiffAt_partialZBar be l (m := ∞)
      ((Complex.conjCLE.contDiff (n := ∞)).contDiffAt.comp _
        (((contDiffAt_leftFrameInvMat b e be he hz q j).restrict_scalars ℝ).comp (z, w)
          contDiffAt_fst)) (by simp))
  have hG_cd p q := contDiffAt_frameMetricTensor_chart hF b e be he hz hw p q
  have hG_R p q := differentiableAt_fst_of_contDiffAt (hG_cd p q)
  have hG_bar_R (p q : Fin n) : DifferentiableAt ℝ (fun z' ↦ partialZBar be l (Gf p q) z' w) z :=
    differentiableAt_fst_of_contDiffAt (contDiffAt_partialZBar be l (m := ∞) (hG_cd p q) (by simp))
  have hterm p q := (((hB_R p).mul (hBc_bar_R q)).mul (hG_R p q)).add
    (((hB_R p).mul (hBc_R q)).mul (hG_bar_R p q))
  rw [partialZ_congr be k _ (fun z' w' ↦ ∑ p, ∑ q,
        (B z' p i * partialZBar be l (fun x _ ↦ conj (B x q j)) z' w' * Gf p q z' w' +
          B z' p i * conj (B z' q j) * partialZBar be l (Gf p q) z' w'))
      (Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun z' hz' ↦ by
        dsimp only; rw [partialZBar_metricTensor_eq hF b e be he hz' hw i j l]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring),
    partialZ_finset_sum be k Finset.univ _ fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦ hterm p q]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [partialZ_finset_sum be k Finset.univ _ fun q _ ↦ hterm p q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [partialZ_add be k (((hB_R p).mul (hBc_bar_R q)).mul (hG_R p q))
      (((hB_R p).mul (hBc_R q)).mul (hG_bar_R p q)),
    partialZ_mul3_mid_zero be k (b := fun x y ↦ partialZBar be l (fun r _ ↦ conj (B r q j)) x y)
      (hB_R p) (hBc_bar_R q) (hG_R p q) (partialZ_partialZBar_conj_holomorphic_eq_zero be k l <|
        Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun z' hz' ↦
          contDiffAt_leftFrameInvMat b e be he hz' q j),
    partialZ_mul3_mid_zero be k (b := fun x _ ↦ conj (B x q j)) (hB_R p) (hBc_R q) (hG_bar_R p q)
      (partialZ_conj_holomorphic_eq_zero be k
        ((contDiffAt_leftFrameInvMat b e be he hz q j).differentiableAt (by simp)))]; ring

private lemma sum_swap_4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  simp_rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x ↦ (x.2.2.1, x.2.2.2, x.1, x.2.1),
    fun y ↦ (y.2.2.1, y.2.2.2, y.1, y.2.1), fun ⟨_, _, _, _⟩ ↦ rfl,
    fun ⟨_, _, _, _⟩ ↦ rfl⟩ _ _ fun ⟨_, _, _, _⟩ ↦ rfl

private lemma sum_frameMetric_contract_left {n : ℕ} (G0 Gi : Fin n → Fin n → ℂ)
    (hG : ∀ s c, ∑ a, G0 s a * Gi a c = if s = c then 1 else 0) (f1 f2 : Fin n → ℂ) :
    ∑ a, ∑ c, Gi a c * (∑ s, f1 s * G0 s a) * f2 c = ∑ s, f1 s * f2 s := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  trans ∑ c, f1 s * (if s = c then 1 else 0) * f2 c
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← hG s c, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp

private lemma sum_frameMetric_contract_right {n : ℕ} (G0 Gi : Fin n → Fin n → ℂ)
    (hG : ∀ a β, ∑ c, Gi a c * G0 c β = if a = β then 1 else 0) (f1 f2 : Fin n → ℂ) :
    ∑ a, ∑ c, Gi a c * f1 a * (∑ β, f2 β * G0 c β) = ∑ β, f1 β * f2 β := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.sum_comm]
  trans ∑ a, f1 a * f2 β * (if a = β then 1 else 0)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hG a β, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp

private lemma sum_bilinear_contract {n : ℕ} (Gi f1 f2 : Fin n → Fin n → ℂ) :
    ∑ a, ∑ c, Gi a c * (∑ s, f1 s a) * (∑ β, f2 c β) =
      ∑ s, ∑ β, ∑ a, ∑ c, Gi a c * f1 s a * f2 c β := by
  have hlhs a c : Gi a c * (∑ s, f1 s a) * (∑ β, f2 c β) =
      ∑ s, ∑ β, Gi a c * f1 s a * f2 c β := by
    rw [Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hlhs]; exact sum_swap_4 _

private lemma sum_quad_factor {n : ℕ} (M Gi A : Fin n → Fin n → ℂ) (Z Zb : Fin n → ℂ)
    (hM : ∀ q p, M q p = ∑ a, ∑ c, conj (A q a) * A p c * Gi a c) :
    ∑ q, ∑ p, M q p * Z q * Zb p =
      ∑ a, ∑ c, Gi a c * (∑ q, conj (A q a) * Z q) * (∑ p, A p c * Zb p) := by
  have hexp q p : M q p * Z q * Zb p =
      ∑ a, ∑ c, Gi a c * (conj (A q a) * Z q) * (A p c * Zb p) := by
    rw [hM q p, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs a c : Gi a c * (∑ q, conj (A q a) * Z q) * (∑ p, A p c * Zb p) =
      ∑ q, ∑ p, Gi a c * (conj (A q a) * Z q) * (A p c * Zb p) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hexp, hrhs]; exact sum_swap_4 _

/-- **Equations (4.13)–(4.16)**: Frame expansion of the Chern–Finsler curvature tensor
`R_{i\overline{j}k\overline{l}}` after cancelling the three frame-transition derivative sums. -/
theorem curvatureCoeff_eq_frameExpr
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) (i j k l : Fin n) :
    curvatureCoeff F e he be z w i j k l =
      - ∑ p : Fin n, ∑ q : Fin n,
          leftFrameInvMat b e be z p i * conj (leftFrameInvMat b e be z q j) *
            partialZ be k (partialZBar be l (fun z' w' ↦ frameMetricTensor F b (e.symm z')
              (fun r ↦ leftFrameCoord b r ((tangentHolomorphicChart e he).symm (z', w')))
              p q)) z w +
        ∑ s : Fin n, ∑ β : Fin n, ∑ a : Fin n, ∑ b_idx : Fin n,
          leftFrameInvMat b e be z s i * conj (leftFrameInvMat b e be z β j) *
            frameInvMetricTensor F b (e.symm z)
              (fun r ↦ leftFrameCoord b r ((tangentHolomorphicChart e he).symm (z, w))) a b_idx *
            partialZ be k (fun z' w' ↦ frameMetricTensor F b (e.symm z')
              (fun r ↦ leftFrameCoord b r ((tangentHolomorphicChart e he).symm (z', w')))
              s a) z w *
            partialZBar be l (fun z' w' ↦ frameMetricTensor F b (e.symm z')
              (fun r ↦ leftFrameCoord b r ((tangentHolomorphicChart e he).symm (z', w')))
              b_idx β) z w := by
  rw [curvatureCoeff_def, partialZ_partialZBar_metricTensor_eq hF b e be he hz hw]
  let A := leftFrameMat b e be z; let B := leftFrameInvMat b e be z
  let dB p r := partialZ be k (fun z' _ ↦ leftFrameInvMat b e be z' p r) z w
  let dBbar q r := partialZBar be l (fun z' _ ↦ conj (leftFrameInvMat b e be z' q r)) z w
  let u r := leftFrameCoord b r ((tangentHolomorphicChart e he).symm (z, w))
  let Gf := chartG F b e he; let G0 s t := Gf s t z w
  let Gi a c := frameInvMetricTensor F b (e.symm z) u a c
  let dG s t := partialZ be k (Gf s t) z w; let dGbar s t := partialZBar be l (Gf s t) z w
  let X1 := ∑ p, ∑ q, dB p i * dBbar q j * G0 p q
  let X2 := ∑ p, ∑ q, B p i * conj (B q j) * partialZ be k (partialZBar be l (Gf p q)) z w
  let X3 := ∑ p, ∑ q, dB p i * conj (B q j) * dGbar p q
  let X4 := ∑ p, ∑ q, B p i * dBbar q j * dG p q
  have hLHS : ∑ p, ∑ q, (dB p i * dBbar q j * G0 p q +
      B p i * conj (B q j) * partialZ be k (partialZBar be l (Gf p q)) z w +
      dB p i * conj (B q j) * dGbar p q + B p i * dBbar q j * dG p q) = X1 + X2 + X3 + X4 := by
    simp only [X1, X2, X3, X4, Finset.sum_add_distrib]
  have hu_ne : u ≠ 0 := leftFrameCoord_symm_ne_zero b e he hz hw
  have hAB_conj t a : ∑ q, conj (A q a) * conj (B t q) = if t = a then 1 else 0 := by
    rw [show ∑ q, conj (A q a) * conj (B t q) = conj (∑ q, B t q * A q a) from (by
        rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← map_mul, mul_comm]),
      leftFrameInvMat_mul_leftFrameMat b e be he hz t a]; split_ifs <;> simp
  have hAB_plain α c : ∑ p, A p c * B α p = if α = c then 1 else 0 := by
    simp_rw [mul_comm (A _ c) (B α _)]; exact leftFrameInvMat_mul_leftFrameMat b e be he hz α c
  have hpartZ a : ∑ q, conj (A q a) * partialZ be k
      (fun z' w' ↦ metricTensor F e he be z' w' i q) z w =
      ∑ s, (dB s i * G0 s a + B s i * dG s a) := by
    simp_rw [partialZ_metricTensor_eq hF b e be he hz hw i _ k, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
    trans ∑ t, (if t = a then (1 : ℂ) else 0) * (dB s i * G0 s t + B s i * dG s t)
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← hAB_conj t a, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp
  have hpartZBar c : ∑ p, A p c * partialZBar be l
      (fun z' w' ↦ metricTensor F e he be z' w' p j) z w =
      ∑ β, (dBbar β j * G0 c β + conj (B β j) * dGbar c β) := by
    simp_rw [partialZBar_metricTensor_eq hF b e be he hz hw _ j l, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    trans ∑ α, (if α = c then (1 : ℂ) else 0) * (dBbar β j * G0 α β + conj (B β j) * dGbar α β)
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← hAB_plain α c, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp
  have hquad : ∑ q, ∑ p, invMetricTensor F e he be z w q p *
      partialZ be k (fun z' w' ↦ metricTensor F e he be z' w' i q) z w *
      partialZBar be l (fun z' w' ↦ metricTensor F e he be z' w' p j) z w =
      ∑ a, ∑ c, Gi a c * (∑ s, (dB s i * G0 s a + B s i * dG s a)) *
        (∑ β, (dBbar β j * G0 c β + conj (B β j) * dGbar c β)) := by
    rw [sum_quad_factor (invMetricTensor F e he be z w) Gi A _ _
      (fun q p ↦ invMetricTensor_eq_frameInvMetricTensor b hF e be he hz hw q p)]
    exact Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun c _ ↦ by rw [hpartZ a, hpartZBar c]
  have hRHS_expand : ∑ a, ∑ c, Gi a c * (∑ s, (dB s i * G0 s a + B s i * dG s a)) *
        (∑ β, (dBbar β j * G0 c β + conj (B β j) * dGbar c β)) =
      X1 + X3 + X4 + ∑ s, ∑ β, ∑ a, ∑ c, B s i * conj (B β j) * Gi a c * dG s a * dGbar c β := by
    simp_rw [Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_add_distrib]
    have hL (f : Fin n → Fin n → ℂ) :
        ∑ a, ∑ c, Gi a c * (∑ s, dB s i * G0 s a) * (∑ β, f c β) = ∑ s, ∑ β, dB s i * f s β := by
      rw [sum_frameMetric_contract_left G0 Gi (fun s c ↦
        sum_frameMetricTensor_mul_frameInvMetricTensor b hF (e.symm z) hu_ne s c) _ _]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    have hT3 : ∑ a, ∑ c, Gi a c * (∑ s, B s i * dG s a) * (∑ β, dBbar β j * G0 c β) = X4 := by
      rw [sum_frameMetric_contract_right G0 Gi (fun a β ↦
        sum_frameInvMetricTensor_mul_frameMetricTensor b hF (e.symm z) hu_ne a β) _
        (fun β ↦ dBbar β j)]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hT4 : ∑ a, ∑ c, Gi a c * (∑ s, B s i * dG s a) * (∑ β, conj (B β j) * dGbar c β) =
        ∑ s, ∑ β, ∑ a, ∑ c, B s i * conj (B β j) * Gi a c * dG s a * dGbar c β := by
      rw [sum_bilinear_contract Gi (fun s a ↦ B s i * dG s a)
        (fun c β ↦ conj (B β j) * dGbar c β)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hL, hL, hT3, hT4]; simp_rw [← mul_assoc]; change X1 + X4 + (X3 + _) = _; ring
  change -(∑ p : Fin n, ∑ q : Fin n, _) + _ = -X2 + _; rw [hLHS, hquad, hRHS_expand]; ring

private lemma complexSprayLeft_eq_complexSprayRight_aux [FiniteDimensional ℂ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (q : TangentBundle 𝓘(ℂ, E) G) :
    ∑ i, leftFrameCoord b i q • Manifold.completeLift (leftFrameVec b i) q =
      ∑ i, rightFrameCoord b i q • Manifold.completeLift (rightFrameVec b i) q := by
  simp_rw [completeLift_leftFrameVec_eq b _ q, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    smul_smul]
  have h1 : ∑ i, ∑ j, (leftFrameCoord b i q * adMat b q.1 j i) •
      Manifold.completeLift (rightFrameVec b j) q =
      ∑ j, rightFrameCoord b j q • Manifold.completeLift (rightFrameVec b j) q := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, rightFrameCoord_eq_sum_leftFrameCoord b j q]
    exact congrArg (· • Manifold.completeLift (rightFrameVec b j) q)
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have h2 : ∑ i, ∑ l, ∑ k, (leftFrameCoord b i q * (bracketCoeff b l i k * leftFrameCoord b l q)) •
      leftFrameVert b k q = 0 := by
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp_rw [← Finset.sum_smul]; convert zero_smul ℂ (leftFrameVert b k q)
    set S : ℂ := ∑ l, ∑ i, leftFrameCoord b i q * (bracketCoeff b l i k * leftFrameCoord b l q)
    have hneg : S = -S := by
      dsimp only [S]; conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [bracketCoeff_antisymm b l i k]; ring
    exact mul_left_cancel₀ two_ne_zero
      (by rw [two_mul, mul_zero]; exact add_eq_zero_iff_eq_neg.mpr hneg)
  rw [h1, h2, add_zero]

private lemma holoDirDeriv_sum_smul_vec {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (V : ι → ∀ x : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent x)
    (f : TangentBundle 𝓘(ℂ, E) G → ℂ) (p : TangentBundle 𝓘(ℂ, E) G) :
    holoDirDeriv (fun x ↦ ∑ i ∈ s, c i • V i x) f p =
      ∑ i ∈ s, c i * holoDirDeriv (V i) f p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, holoDirDeriv_apply, smul_zero, map_zero, mul_zero, sub_zero]
  | insert a s ha ih =>
    have hadd (A B : ∀ x, TangentSpace 𝓘(ℂ, E).tangent x) :
        holoDirDeriv (fun x ↦ A x + B x) f p = holoDirDeriv A f p + holoDirDeriv B f p := by
      simp only [holoDirDeriv_apply, smul_add, map_add]; ring
    simp_rw [Finset.sum_insert ha]; rw [hadd, ih, holoDirDeriv_smul_vec]

/-- **Key contraction identity (Eq. (4.15))**:
$\sum_{p,k} u^p w^k \partial_{z^k} \mathcal{G}_{p\overline{q}} = 0$ on `e.target` away from `0`. -/
theorem sum_leftFrameCoord_mul_chartCoord_partialZ_frameMetricTensor
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z' w' : E} (hz' : z' ∈ e.target) (hw' : w' ≠ 0) (q : Fin n) :
    ∑ p : Fin n, ∑ k : Fin n,
      leftFrameCoord b p ((tangentHolomorphicChart e he).symm (z', w')) * be.repr w' k *
        partialZ be k (fun x y ↦ frameMetricTensor F b (e.symm x)
          (fun r ↦ leftFrameCoord b r ((tangentHolomorphicChart e he).symm (x, y))) p q) z' w' =
      0 := by
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  let pt := (tangentHolomorphicChart e he).symm (z', w')
  have hpt_ne : pt.2 ≠ 0 := tangentHolomorphicChart_symm_snd_ne_zero e he hz' hw'
  let g_fn : Fin n → TangentBundle 𝓘(ℂ, E) G → ℂ := fun p r ↦
    frameMetricTensor F b r.1 (fun s ↦ leftFrameCoord b s r) p q
  have hterm p k : partialZ be k (chartG F b e he p q) z' w' =
      ∑ a, leftFrameInvMat b e be z' a k *
        holoDirDeriv (Manifold.completeLift (leftFrameVec b a)) (g_fn p) pt +
      ∑ t, (∑ a, leftFrameCoord b a pt *
        holoDirDeriv (leftFrameVec b a) (fun x ↦ leftFrameInvMat b e be (e x) t k) (e.symm z')) *
        holoDirDeriv (leftFrameVert b t) (g_fn p) pt :=
    partialZ_eq_completeLift_leftFrame b e be he hz' w' k
      (mdifferentiableAt_frameMetricTensor_comp b hF hpt_ne p q)
  change ∑ p, ∑ k, leftFrameCoord b p pt * be.repr w' k *
    partialZ be k (chartG F b e he p q) z' w' = 0
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hhoriz : ∑ p, ∑ k, leftFrameCoord b p pt * be.repr w' k *
      ∑ a, leftFrameInvMat b e be z' a k *
        holoDirDeriv (Manifold.completeLift (leftFrameVec b a)) (g_fn p) pt = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hswap : ∑ a, leftFrameCoord b a pt *
        holoDirDeriv (Manifold.completeLift (leftFrameVec b a)) (g_fn p) pt =
        ∑ a, rightFrameCoord b a pt *
          holoDirDeriv (Manifold.completeLift (rightFrameVec b a)) (g_fn p) pt := by
      rw [← holoDirDeriv_sum_smul_vec Finset.univ _ _ (g_fn p) pt,
        ← holoDirDeriv_sum_smul_vec Finset.univ _ _ (g_fn p) pt]
      simp only [holoDirDeriv_apply, complexSprayLeft_eq_complexSprayRight_aux b pt]
    trans leftFrameCoord b p pt * ∑ a, leftFrameCoord b a pt *
        holoDirDeriv (Manifold.completeLift (leftFrameVec b a)) (g_fn p) pt
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [leftFrameCoord_symm_eq b e be he hz' w' a]
      simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [hswap]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
      rw [holoDirDeriv_completeLift_rightFrameVec_frameMetricTensor b hF hpt_ne a p q, mul_zero]
  have hvert : ∑ p, ∑ k, leftFrameCoord b p pt * be.repr w' k *
      ∑ t, (∑ a, leftFrameCoord b a pt *
        holoDirDeriv (leftFrameVec b a) (fun x ↦ leftFrameInvMat b e be (e x) t k) (e.symm z')) *
        holoDirDeriv (leftFrameVert b t) (g_fn p) pt = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hcart : ∑ p, leftFrameCoord b p pt * holoDirDeriv (leftFrameVert b t) (g_fn p) pt = 0 := by
      simp_rw [g_fn, holoDirDeriv_leftFrameVert_frameMetricTensor b hF t _ q hpt_ne]
      exact sum_mul_partialW_frameMetricTensor_snd b hF 1 (leftFrameCoord_ne_zero b hpt_ne) t q
    trans be.repr w' k * (∑ a, leftFrameCoord b a pt *
        holoDirDeriv (leftFrameVec b a) (fun x ↦ leftFrameInvMat b e be (e x) t k) (e.symm z')) *
        ∑ p, leftFrameCoord b p pt * holoDirDeriv (leftFrameVert b t) (g_fn p) pt
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [hcart, mul_zero]
  rw [hhoriz, hvert, add_zero]

private lemma sum_four_frame_contract {n : ℕ} (w1 w2 w3 w4 : Fin n → ℂ)
    (B1 B2 : Fin n → Fin n → ℂ) (T : Fin n → Fin n → Fin n → Fin n → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, w1 i * w2 j * w3 k * w4 l * ∑ p, ∑ q, B1 p i * B2 q j * T p q k l =
      ∑ q, ∑ l, (∑ j, w2 j * B2 q j) * w4 l *
        ∑ p, ∑ k, (∑ i, B1 p i * w1 i) * w3 k * T p q k l := by
  have hlhs i j k l : w1 i * w2 j * w3 k * w4 l * ∑ p, ∑ q, B1 p i * B2 q j * T p q k l =
      ∑ p, ∑ q, w1 i * w2 j * w3 k * w4 l * (B1 p i * B2 q j * T p q k l) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hrhs q l : (∑ j, w2 j * B2 q j) * w4 l *
        ∑ p, ∑ k, (∑ i, B1 p i * w1 i) * w3 k * T p q k l =
      ∑ j, ∑ p, ∑ k, ∑ i, (w2 j * B2 q j) * w4 l * ((B1 p i * w1 i) * w3 k * T p q k l) := by
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  simp_rw [hlhs, hrhs, ← Fintype.sum_prod_type']
  let σ : (Fin n × Fin n × Fin n × Fin n × Fin n × Fin n) ≃
      (Fin n × Fin n × Fin n × Fin n × Fin n × Fin n) :=
    ⟨fun x ↦ (x.2.2.2.2.2, x.2.2.2.1, x.2.1, x.2.2.2.2.1, x.2.2.1, x.1),
     fun y ↦ (y.2.2.2.2.2, y.2.2.1, y.2.2.2.2.1, y.2.1, y.2.2.2.1, y.1),
     fun ⟨_, _, _, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _, _, _⟩ ↦ rfl⟩
  exact Fintype.sum_equiv σ _ _ fun ⟨_, _, _, _, _, _⟩ ↦ by dsimp [σ]; ring

/-- Coordinate form of **Theorem 1.4 (`\label{main-thm-3}`)**: vanishing of the holomorphic
sectional curvature in any holomorphic chart `(e, be)` for a left-invariant complex Finsler metric
on a complex Lie group. -/
theorem holomorphicSectionalCurvatureCoord_eq_zero
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    holomorphicSectionalCurvatureCoord F e he be z w = 0 := by
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  rw [holomorphicSectionalCurvatureCoord_def]
  suffices hsum : ∑ i, ∑ j, ∑ k, ∑ l,
      be.repr w i * conj (be.repr w j) * be.repr w k * conj (be.repr w l) *
        curvatureCoeff F e he be z w i j k l = 0 by rw [hsum, mul_zero, Complex.zero_re]
  let Φ := tangentHolomorphicChart e he; let B := leftFrameInvMat b e be; let Gf := chartG F b e he
  let Gi a c :=
    frameInvMetricTensor F b (e.symm z) (fun r ↦ leftFrameCoord b r (Φ.symm (z, w))) a c
  have hcurv i j k l : curvatureCoeff F e he be z w i j k l =
      (- ∑ p, ∑ q, B z p i * conj (B z q j) * partialZ be k (partialZBar be l (Gf p q)) z w) +
        (∑ s, ∑ β, B z s i * conj (B z β j) * ∑ a, ∑ c,
          Gi a c * partialZ be k (Gf s a) z w * partialZBar be l (Gf c β) z w) := by
    rw [curvatureCoeff_eq_frameExpr hF b e be he hz hw i j k l]; congr 1
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hcurv, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hp_eq p : ∑ i, B z p i * be.repr w i = leftFrameCoord b p (Φ.symm (z, w)) :=
    (leftFrameCoord_symm_eq b e be he hz w p).symm
  have hS1 : ∑ i, ∑ j, ∑ k, ∑ l, be.repr w i * conj (be.repr w j) * be.repr w k *
      conj (be.repr w l) * ∑ p, ∑ q, B z p i * conj (B z q j) *
        partialZ be k (partialZBar be l (Gf p q)) z w = 0 := by
    have hcomm p q k l :
        partialZ be k (partialZBar be l (Gf p q)) z w =
          partialZBar be l (partialZ be k (Gf p q)) z w :=
      partialZ_partialZBar_comm be k l
        ((contDiffAt_frameMetricTensor_chart hF b e be he hz hw p q).of_le (by simp))
    simp_rw [hcomm]; rw [sum_four_frame_contract _ _ _ _ (B z) (fun q j ↦ conj (B z q j))]
    refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_; simp_rw [hp_eq]
    suffices hinner : ∑ p, ∑ k, leftFrameCoord b p (Φ.symm (z, w)) *
        be.repr w k * partialZBar be l (partialZ be k (Gf p q)) z w = 0 by rw [hinner, mul_zero]
    have hu_C p : DifferentiableAt ℂ (fun x ↦ leftFrameCoord b p (Φ.symm (x, w))) z :=
      (DifferentiableAt.fun_sum fun r _ ↦
        ((contDiffAt_leftFrameInvMat b e be he hz p r).differentiableAt (by simp)).mul_const
          (be.repr w r)).congr_of_eventuallyEq (Filter.eventually_of_mem
            (e.open_target.mem_nhds hz) fun x hx ↦ leftFrameCoord_symm_eq b e be he hx w p)
    have hu_R p k : DifferentiableAt ℝ
        (fun x ↦ leftFrameCoord b p (Φ.symm (x, w)) * be.repr w k) z :=
      ((hu_C p).mul_const (be.repr w k)).restrictScalars ℝ
    have hdG_R p k : DifferentiableAt ℝ (fun x ↦ partialZ be k (Gf p q) x w) z :=
      differentiableAt_fst_of_contDiffAt (contDiffAt_partialZ be k (m := ∞)
        (contDiffAt_frameMetricTensor_chart hF b e be he hz hw p q) (by simp))
    let fn p k x y : ℂ :=
      leftFrameCoord b p (Φ.symm (x, w)) * be.repr w k * partialZ be k (Gf p q) x y
    have hterm p k : leftFrameCoord b p (Φ.symm (z, w)) * be.repr w k *
        partialZBar be l (partialZ be k (Gf p q)) z w = partialZBar be l (fn p k) z w := by
      rw [partialZBar_mul be l (hu_R p k) (hdG_R p k), partialZBar_eq_zero_of_differentiableAt be l
        (f := fun x _ ↦ leftFrameCoord b p (Φ.symm (x, w)) * be.repr w k)
        ((hu_C p).mul_const _), zero_mul, add_zero]
    have hsum1 (p : Fin n) : ∑ k, partialZBar be l (fn p k) z w =
        partialZBar be l (fun x y ↦ ∑ k, fn p k x y) z w :=
      (partialZBar_finset_sum be l Finset.univ _ fun k _ ↦ (hu_R p k).mul (hdG_R p k)).symm
    simp_rw [hterm, hsum1]
    rw [← partialZBar_finset_sum be l Finset.univ _ fun p _ ↦
      DifferentiableAt.fun_sum fun k _ ↦ (hu_R p k).mul (hdG_R p k)]
    rw [partialZBar_congr be l _ (fun _ _ ↦ 0) (Filter.eventually_of_mem (e.open_target.mem_nhds hz)
      fun x hx ↦ sum_leftFrameCoord_mul_chartCoord_partialZ_frameMetricTensor hF b e be he hx hw q),
      partialZBar_zero]
  have hS2 : ∑ i, ∑ j, ∑ k, ∑ l, be.repr w i * conj (be.repr w j) * be.repr w k *
      conj (be.repr w l) * ∑ s, ∑ β, B z s i * conj (B z β j) * ∑ a, ∑ c,
        Gi a c * partialZ be k (Gf s a) z w * partialZBar be l (Gf c β) z w = 0 := by
    rw [sum_four_frame_contract _ _ _ _ (B z) (fun β j ↦ conj (B z β j))]
    refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_; simp_rw [hp_eq]
    suffices hinner : ∑ s, ∑ k, leftFrameCoord b s (Φ.symm (z, w)) * be.repr w k *
        ∑ a, ∑ c, Gi a c * partialZ be k (Gf s a) z w * partialZBar be l (Gf c β) z w = 0 by
      rw [hinner, mul_zero]
    trans ∑ a, ∑ c, Gi a c * partialZBar be l (Gf c β) z w *
        ∑ s, ∑ k, leftFrameCoord b s (Φ.symm (z, w)) * be.repr w k * partialZ be k (Gf s a) z w
    · simp_rw [Finset.mul_sum]; rw [sum_swap_4]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      rw [sum_leftFrameCoord_mul_chartCoord_partialZ_frameMetricTensor hF b e be he hz hw a,
        mul_zero]
  rw [hS1, neg_zero, zero_add, hS2]

/-- **Theorem 1.4 (`\label{main-thm-3}`)**: Every left-invariant complex Finsler metric on a
complex Lie group has vanishing holomorphic sectional curvature everywhere. -/
theorem holomorphicSectionalCurvature_eq_zero_of_isLeftInvariant
    [FiniteDimensional ℂ E] {F : TangentBundle 𝓘(ℂ, E) G → ℝ}
    (hF : IsLeftInvariantComplexFinsler F) (p : SlitTangentBundle E G) :
    holomorphicSectionalCurvature F p = 0 := by
  rw [holomorphicSectionalCurvature_def]
  let e := chartAt E p.1.1
  let he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) p.1.1
  let be := Module.finBasis ℂ E
  let b := be.map (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toLinearEquiv
  let q := tangentHolomorphicChart e he p.1; have hp1 : p.1.1 ∈ e.source := mem_chart_source E p.1.1
  have hq2 : q.2 ≠ 0 := fun h0 ↦ p.2 <| by
    have hp2 : p.1.2 = ((tangentHolomorphicChart e he).symm q).2 := congrArg TotalSpace.snd
      ((tangentHolomorphicChart e he).left_inv (x := p.1) (by simpa using hp1)).symm
    rw [hp2]; change mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm q.1 q.2 = 0; rw [h0]; exact map_zero _
  exact holomorphicSectionalCurvatureCoord_eq_zero hF b e be he (e.map_source hp1) hq2

end CurvatureReduction

section IntendedDomainWitnesses

/-- Underlying complex Banach algebra of endomorphisms `End_ℂ(ℂ²)` for the `GL(2, ℂ)` witness. -/
abbrev E_GL := (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)

/-- Complex Lie group `GL(2, ℂ)` modeled as the units of `E_GL`. -/
abbrev G_GL := E_GLˣ

/-- Underlying commutative complex Banach algebra `ℂ × ℂ` for the abelian witness. -/
abbrev E_Ab := ℂ × ℂ

/-- Commutative complex Lie group `(ℂ × ℂ)ˣ`. -/
abbrev G_Ab := E_Abˣ

private def basisGLEquiv : E_GL ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun T k := match k with
    | ⟨0, _⟩ => T (Pi.single 0 1) 0 | ⟨1, _⟩ => T (Pi.single 0 1) 1
    | ⟨2, _⟩ => T (Pi.single 1 1) 0 | ⟨3, _⟩ => T (Pi.single 1 1) 1
  map_add' _ _ := by ext k; fin_cases k <;> simp
  map_smul' _ _ := by ext k; fin_cases k <;> simp
  invFun c := LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ if i = 0 then c 0 * v 0 + c 2 * v 1 else c 1 * v 0 + c 3 * v 1
      map_add' := fun _ _ ↦ by ext i; by_cases hi : i = 0 <;> simp [hi] <;> ring
      map_smul' := fun _ _ ↦ by ext i; by_cases hi : i = 0 <;> simp [hi] <;> ring }
  left_inv T := by
    ext v i; have hv : v = v 0 • Pi.single 0 (1 : ℂ) + v 1 • Pi.single 1 (1 : ℂ) := by
      ext j; fin_cases j <;> simp
    conv_rhs => rw [hv]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, map_add,
      map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [Fin.isValue] <;> ring
  right_inv c := by ext k; fin_cases k <;> simp [Fin.isValue]

/-- Explicit 4-element `ℂ`-basis of `E_GL = End_ℂ(ℂ²)`. -/
def basisGL : Module.Basis (Fin 4) ℂ E_GL := Module.Basis.ofEquivFun basisGLEquiv

private def basisAbEquiv : E_Ab ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v k := if k = 0 then v.1 else v.2
  map_add' _ _ := by ext k; fin_cases k <;> simp
  map_smul' _ _ := by ext k; fin_cases k <;> simp
  invFun c := (c 0, c 1)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext k; fin_cases k <;> simp

/-- Explicit 2-element `ℂ`-basis of `E_Ab = ℂ × ℂ`. -/
def basisAb : Module.Basis (Fin 2) ℂ E_Ab := Module.Basis.ofEquivFun basisAbEquiv

/-- Explicit non-Hermitian left-invariant complex Finsler metric `F_GL` on `GL(2, ℂ)`. -/
def metricGL : TangentBundle 𝓘(ℂ, E_GL) G_GL → ℝ :=
  leftInvariantComplexFinsler (G := G_GL) (fun v ↦
    nonHermitianRationalNorm (n := 2) basisGL (tangentSpaceCastModel 𝓘(ℂ, E_GL) (1 : G_GL) v))

/-- Explicit non-Hermitian left-invariant complex Finsler metric `F_Ab` on `(ℂ × ℂ)ˣ`. -/
def metricAb : TangentBundle 𝓘(ℂ, E_Ab) G_Ab → ℝ :=
  leftInvariantComplexFinsler (G := G_Ab) (fun v ↦
    nonHermitianRationalNorm (n := 0) basisAb (tangentSpaceCastModel 𝓘(ℂ, E_Ab) (1 : G_Ab) v))

private lemma groupLieAlgebra_units_bracket_eq {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (v w : GroupLieAlgebra 𝓘(ℂ, R) Rˣ) :
    tangentSpaceCastModel 𝓘(ℂ, R) (1 : Rˣ) ⁅v, w⁆ =
      tangentSpaceCastModel 𝓘(ℂ, R) (1 : Rˣ) v * tangentSpaceCastModel 𝓘(ℂ, R) (1 : Rˣ) w -
        tangentSpaceCastModel 𝓘(ℂ, R) (1 : Rˣ) w * tangentSpaceCastModel 𝓘(ℂ, R) (1 : Rˣ) v := by
  have hMD u : MDiffAt (fun y : Rˣ ↦
      (mulInvariantVectorField (I := 𝓘(ℂ, R)) u y : TangentBundle 𝓘(ℂ, R) Rˣ)) 1 :=
    (contMDiff_mulInvariantVectorField_infty (I := 𝓘(ℂ, R)) u).mdifferentiable (by simp) 1
  have hval_cd : MDifferentiable 𝓘(ℂ, R) 𝓘(ℂ, R) (Units.val : Rˣ → R) :=
    (Units.contMDiff_val (n := ∞)).mdifferentiable (by simp)
  have hval1 u : mfderiv 𝓘(ℂ, R) 𝓘(ℂ, R) (Units.val : Rˣ → R) (1 : Rˣ) u =
      tangentSpaceCastModel 𝓘(ℂ, R) (1 : Rˣ) u := by
    have h1 := congrArg (· u) (Units.mvfderiv_val (𝕜 := ℂ) (1 : Rˣ))
    rw [mvfderiv_apply_eq_mfderiv_apply] at h1; exact h1
  have hval_eval u (g : Rˣ) :
      mvfderiv 𝓘(ℂ, R) Units.val g (mulInvariantVectorField (I := 𝓘(ℂ, R)) u g) =
        (g : R) * tangentSpaceCastModel 𝓘(ℂ, R) (1 : Rˣ) u := by
    have hcomp := mfderiv_comp_apply_of_eq (1 : Rˣ) (hval_cd g)
      ((contMDiff_mul_left (I := 𝓘(ℂ, R)) (n := ∞) (a := g)).mdifferentiable (by simp) 1)
      (mul_one g) u
    change mfderiv 𝓘(ℂ, R) 𝓘(ℂ, R) ((Units.val : Rˣ → R) ∘ (g * ·)) 1 u =
      mfderiv 𝓘(ℂ, R) 𝓘(ℂ, R) Units.val g (mulInvariantVectorField (I := 𝓘(ℂ, R)) u g) at hcomp
    rw [mvfderiv_apply_eq_mfderiv_apply, ← hcomp,
      show (Units.val : Rˣ → R) ∘ (g * ·) =
        (ContinuousLinearMap.mul ℂ R (g : R)) ∘ Units.val from by ext; simp,
      mfderiv_comp_apply 1 (ContinuousLinearMap.mul ℂ R (g : R)).mdifferentiableAt (hval_cd 1) u,
      (ContinuousLinearMap.mul ℂ R (g : R)).hasMFDerivAt.mfderiv, hval1]; rfl
  have hderiv (u₁ u₂ : GroupLieAlgebra 𝓘(ℂ, R) Rˣ) :
      mvfderiv 𝓘(ℂ, R) (fun y : Rˣ ↦ mvfderiv 𝓘(ℂ, R) Units.val y
          (mulInvariantVectorField (I := 𝓘(ℂ, R)) u₁ y)) 1
        (mulInvariantVectorField (I := 𝓘(ℂ, R)) u₂ 1) =
        tangentSpaceCastModel 𝓘(ℂ, R) (1 : Rˣ) u₂ * tangentSpaceCastModel 𝓘(ℂ, R) (1 : Rˣ) u₁ := by
    rw [show (fun y : Rˣ ↦ mvfderiv 𝓘(ℂ, R) Units.val y
          (mulInvariantVectorField (I := 𝓘(ℂ, R)) u₁ y)) =
        ((ContinuousLinearMap.mul ℂ R).flip (tangentSpaceCastModel 𝓘(ℂ, R) (1 : Rˣ) u₁)) ∘
          Units.val from funext fun y ↦ hval_eval u₁ y,
      mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply 1
        ((ContinuousLinearMap.mul ℂ R).flip _).mdifferentiableAt (hval_cd 1)
        (mulInvariantVectorField (I := 𝓘(ℂ, R)) u₂ 1),
      ((ContinuousLinearMap.mul ℂ R).flip _).hasMFDerivAt.mfderiv, mulInvariantVectorField_one,
      hval1]; rfl
  have hbr := mvfderiv_mlieBracket (I := 𝓘(ℂ, R)) (f := (Units.val : Rˣ → R))
    Units.contMDiff_val.contMDiffAt le_rfl (hMD v) (hMD w)
  rw [hderiv w v, hderiv v w, mvfderiv_apply_eq_mfderiv_apply, ← GroupLieAlgebra.bracket_def] at hbr
  rw [← hval1]; exact hbr

theorem metricGL_isLeftInvariant : IsLeftInvariantComplexFinsler metricGL :=
  isLeftInvariantComplexFinsler_leftInvariantComplexFinsler
    (isComplexMinkowskiNorm_nonHermitianRationalNorm (n := 2) basisGL)

theorem metricAb_isLeftInvariant : IsLeftInvariantComplexFinsler metricAb :=
  isLeftInvariantComplexFinsler_leftInvariantComplexFinsler
    (isComplexMinkowskiNorm_nonHermitianRationalNorm (n := 0) basisAb)

theorem not_isLieAbelian_GL : ¬ IsLieAbelian (GroupLieAlgebra 𝓘(ℂ, E_GL) G_GL) := by
  intro hAb; let cast := tangentSpaceCastModel 𝓘(ℂ, E_GL) (1 : G_GL)
  have h0 := congrArg (fun T : E_GL ↦ T (Pi.single 1 1) 0) <|
    congrArg cast (hAb.trivial (cast.symm (basisGL 0)) (cast.symm (basisGL 2)))
  rw [groupLieAlgebra_units_bracket_eq, cast.apply_symm_apply, cast.apply_symm_apply,
    cast.map_zero] at h0
  change basisGL 0 (basisGL 2 (Pi.single 1 1)) 0 -
    basisGL 2 (basisGL 0 (Pi.single 1 1)) 0 = 0 at h0
  simp [basisGL, Module.Basis.coe_ofEquivFun, basisGLEquiv] at h0

theorem isLieAbelian_Ab : IsLieAbelian (GroupLieAlgebra 𝓘(ℂ, E_Ab) G_Ab) := by
  refine ⟨fun v w ↦ (tangentSpaceCastModel 𝓘(ℂ, E_Ab) (1 : G_Ab)).injective ?_⟩
  rw [groupLieAlgebra_units_bracket_eq, map_zero, mul_comm, sub_self]

theorem metricGL_not_hermitian_one {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 E_GL] :
    ¬ ∃ c : InnerProductSpace.Core 𝕜 E_GL, ∀ u : E_GL,
      metricGL ⟨(1 : G_GL), (tangentSpaceCastModel 𝓘(ℂ, E_GL) (1 : G_GL)).symm u⟩ =
        √(RCLike.re (c.inner u u)) := by
  have heq (u : E_GL) : metricGL ⟨1, (tangentSpaceCastModel 𝓘(ℂ, E_GL) 1).symm u⟩ =
      nonHermitianRationalNorm (n := 2) basisGL u := by
    rw [metricGL, leftInvariantComplexFinsler_one, ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [heq]; exact not_exists_innerProductSpaceCore_norm_eq (𝕜 := 𝕜) (n := 2) basisGL

theorem metricAb_not_hermitian_one {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 E_Ab] :
    ¬ ∃ c : InnerProductSpace.Core 𝕜 E_Ab, ∀ u : E_Ab,
      metricAb ⟨(1 : G_Ab), (tangentSpaceCastModel 𝓘(ℂ, E_Ab) (1 : G_Ab)).symm u⟩ =
        √(RCLike.re (c.inner u u)) := by
  have heq (u : E_Ab) : metricAb ⟨1, (tangentSpaceCastModel 𝓘(ℂ, E_Ab) 1).symm u⟩ =
      nonHermitianRationalNorm (n := 0) basisAb u := by
    rw [metricAb, leftInvariantComplexFinsler_one, ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [heq]; exact not_exists_innerProductSpaceCore_norm_eq (𝕜 := 𝕜) (n := 0) basisAb

theorem metricGL_holomorphicSectionalCurvature_eq_zero (p : SlitTangentBundle E_GL G_GL) :
    holomorphicSectionalCurvature metricGL p = 0 :=
  holomorphicSectionalCurvature_eq_zero_of_isLeftInvariant metricGL_isLeftInvariant p

theorem metricAb_holomorphicSectionalCurvature_eq_zero (p : SlitTangentBundle E_Ab G_Ab) :
    holomorphicSectionalCurvature metricAb p = 0 :=
  holomorphicSectionalCurvature_eq_zero_of_isLeftInvariant metricAb_isLeftInvariant p

end IntendedDomainWitnesses

end Papers.arxiv_2512_19353

end
