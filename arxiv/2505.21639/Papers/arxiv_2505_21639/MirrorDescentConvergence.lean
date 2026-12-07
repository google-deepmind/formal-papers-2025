module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Junca, Esteban Leiva,
   "Apprenticeship learning with prior beliefs using inverse optimization", arXiv:2505.21639
   (v2), https://arxiv.org/abs/2505.21639, DOI: https://doi.org/10.1007/s10994-026-07019-9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21639.MirrorDescentRegret
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Stochastic Mirror Descent Rollout Trajectory and Theorem 3 Convergence

Formalizes the finite-horizon stochastic mirror descent (SMD) rollout measure on `SMDHistory`,
the ghost-iterate martingale proof (`main.tex` lines 864–917), Theorem 3
(`theorem:SMDconvergence`) at centered initialization `(0, uniformEuclidSimplex κ)`, the
arbitrary box-initialization bound, and a near-boundary simplex initialization counterexample
showing that Theorem 3's `8 * log |κ|` horizon fails for non-uniform initializations, all under
standard Lean axioms.

## Main declarations

* `SMDHistory`, `smdStep`, `smdIterates`, `smdOutput`, `smdOutput_eq_ergodicAvg`,
  `measurable_smdStep`, `measurable_smdIterates`, `measurable_smdOutput`,
  `smdStep_mem_minmaxDomain`, `smdIterates_mem_minmaxDomain`, `smdOutput_mem_minmaxDomain`,
  `smdRolloutMeasure`, `instIsProbabilityMeasureSmdRolloutMeasure`.
* `integrable_smdOutput`, `integrable_minmaxGap_smdOutput`,
  `expected_minmaxGap_smdOutput_general_le`, `expected_minmaxGap_smdOutput_le`,
  `expected_minmaxGap_smdOutput_arbitrary_x0_le`, `exists_boundary_init_minmaxGap_gt`.

## Source correspondence

* `main.tex` lines 465–473, 864–917: `theorem:SMDconvergence` and ghost-iterate martingale proof.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_21639

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

private abbrev ZSpace (ι κ : Type*) := WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)
private abbrev GX (ι κ Ξ : Type*) := ZSpace ι κ → Ξ → EuclideanSpace ℝ ι
private abbrev GY (ι κ Ξ : Type*) := ZSpace ι κ → Ξ → (κ → ℝ)
private abbrev smdInit {ι κ : Type*} [Fintype κ] (x₀ : EuclideanSpace ℝ ι) : ZSpace ι κ :=
  WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)
private lemma mZFst {α ι κ : Type*} [MeasurableSpace α] {f : α → ZSpace ι κ} (hf : Measurable f) :
    Measurable fun a ↦ (f a).fst := measurable_fst.comp ((WithLp.measurable_ofLp 2 _).comp hf)
private lemma mZSnd {α ι κ : Type*} [MeasurableSpace α] {f : α → ZSpace ι κ} (hf : Measurable f) :
    Measurable fun a ↦ (f a).snd := measurable_snd.comp ((WithLp.measurable_ofLp 2 _).comp hf)
private lemma mCoord {α γ : Type*} [MeasurableSpace α] {f : α → EuclideanSpace ℝ γ}
    (hf : Measurable f) (j : γ) : Measurable fun a ↦ f a j :=
  (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hf)
/-! ### 1. SMD Trajectory, Measurability, Domain Invariance, and Rollout Measure -/
section SMDTrajectory
universe u
variable {ι κ : Type*} {Ξ : Type u}
/-- Inductive sample-history space $\Xi^t$ for $t$ rounds of stochastic mirror descent. -/
abbrev SMDHistory (Ξ : Type u) : ℕ → Type u | 0 => PUnit | t + 1 => SMDHistory Ξ t × Ξ
/-- Product `MeasurableSpace` structure on `SMDHistory Ξ t`. -/
instance instMeasurableSpaceSMDHistory [MeasurableSpace Ξ] : ∀ t, MeasurableSpace (SMDHistory Ξ t)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | t + 1 => @Prod.instMeasurableSpace (SMDHistory Ξ t) Ξ (instMeasurableSpaceSMDHistory t) _
/-- Single stochastic mirror descent step from iterate `z` and oracle sample `ξ`. -/
def smdStep [Fintype κ] (b ηX ηY : ℝ)
    (gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι)
    (gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ))
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) (ξ : Ξ) :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  WithLp.toLp 2 (boxMirrorStep b ηX z.fst (gTilX z ξ), simplexMirrorStep ηY z.snd (gTilY z ξ))
/-- Definitional unfolding of `smdStep`. -/
theorem smdStep_def [Fintype κ] (b ηX ηY : ℝ)
    (gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι)
    (gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ))
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) (ξ : Ξ) :
    smdStep b ηX ηY gTilX gTilY z ξ = WithLp.toLp 2
      (boxMirrorStep b ηX z.fst (gTilX z ξ), simplexMirrorStep ηY z.snd (gTilY z ξ)) := by rfl
/-- Prefix restriction of `SMDHistory Ξ T` to `SMDHistory Ξ t` for `t ≤ T`. -/
def smdHistoryPrefix : ∀ {t T : ℕ}, t ≤ T → SMDHistory Ξ T → SMDHistory Ξ t
  | _, 0, h, h0 => Nat.eq_zero_of_le_zero h ▸ h0
  | t, T + 1, h, hT =>
    if hlt : t ≤ T then smdHistoryPrefix hlt hT.1 else (by omega : t = T + 1) ▸ hT
private lemma smdPrefix_refl : ∀ (t : ℕ) (h : SMDHistory Ξ t), smdHistoryPrefix (le_refl t) h = h
  | 0, _ => rfl | _ + 1, _ => by simp [smdHistoryPrefix]
private lemma smdPrefix_succ {t T : ℕ} (hle : t ≤ T) (h : SMDHistory Ξ (T + 1)) :
    smdHistoryPrefix (hle.trans (Nat.le_succ T)) h = smdHistoryPrefix hle h.1 := by
  simp [smdHistoryPrefix, hle]
private lemma mPrefix [MeasurableSpace Ξ] :
    ∀ {t T : ℕ} (hle : t ≤ T), Measurable (smdHistoryPrefix (Ξ := Ξ) hle)
  | _, 0, hle => by cases Nat.eq_zero_of_le_zero hle; exact measurable_id
  | t, T + 1, hle => if hlt : t ≤ T then (funext fun _ ↦ smdPrefix_succ hlt _ :
      smdHistoryPrefix (Ξ := Ξ) hle = fun hT ↦ smdHistoryPrefix hlt hT.1) ▸
      (mPrefix hlt).comp measurable_fst
    else by cases (by omega : t = T + 1); exact (funext (smdPrefix_refl _)).symm ▸ measurable_id
private lemma smdPrefix_step {t : ℕ} : ∀ {T : ℕ} (hlt : t < T) (h : SMDHistory Ξ T),
    ∃ ξ : Ξ, smdHistoryPrefix (Nat.succ_le_of_lt hlt) h = (smdHistoryPrefix hlt.le h, ξ)
  | 0, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | T + 1, hlt, h => if hlt' : t < T then (smdPrefix_succ (Nat.succ_le_of_lt hlt') h).symm ▸
      (smdPrefix_succ hlt'.le h).symm ▸ smdPrefix_step hlt' h.1
    else by cases (by omega : t = T); exact ⟨h.2, by simp [smdPrefix_refl, smdPrefix_succ le_rfl]⟩
section IteratesAndOutput
variable [Fintype κ] (b ηX ηY : ℝ)
  (gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι)
  (gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ))
  (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
/-- Adapted iterate `z_t(h)` on `SMDHistory Ξ t` produced by `smdStep`. -/
def smdIterates : ∀ t : ℕ, SMDHistory Ξ t → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)
  | 0, _ => z₀ | t + 1, h => smdStep b ηX ηY gTilX gTilY (smdIterates t h.1) h.2
/-- Round-zero specialization of `smdIterates`. -/
@[simp] theorem smdIterates_zero (h : SMDHistory Ξ 0) :
    smdIterates b ηX ηY gTilX gTilY z₀ 0 h = z₀ := by rfl
/-- Recursive step equation for `smdIterates`. -/
@[simp] theorem smdIterates_succ (t : ℕ) (h : SMDHistory Ξ (t + 1)) :
    smdIterates b ηX ηY gTilX gTilY z₀ (t + 1) h =
      smdStep b ηX ηY gTilX gTilY (smdIterates b ηX ηY gTilX gTilY z₀ t h.1) h.2 := by rfl
/-- Ergodic output `(T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, z_t` on `SMDHistory Ξ T`. -/
def smdOutput (T : ℕ) (h : SMDHistory Ξ T) :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
    if hlt : t < T then smdIterates b ηX ηY gTilX gTilY z₀ t (smdHistoryPrefix hlt.le h) else z₀
/-- Definitional unfolding of `smdOutput`. -/
theorem smdOutput_def (T : ℕ) (h : SMDHistory Ξ T) : smdOutput b ηX ηY gTilX gTilY z₀ T h =
    (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, if hlt : t < T then
      smdIterates b ηX ηY gTilX gTilY z₀ t (smdHistoryPrefix hlt.le h) else z₀ := by rfl
/-- Trajectory sequence induced on `ℕ` from a finite-horizon sample `h : SMDHistory Ξ T`. -/
def smdSeqOn (T : ℕ) (h : SMDHistory Ξ T) (t : ℕ) :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  if hlt : t < T then smdIterates b ηX ηY gTilX gTilY z₀ t (smdHistoryPrefix hlt.le h)
  else smdIterates b ηX ηY gTilX gTilY z₀ T h
/-- `smdOutput` equals `Optimization.ergodicAvg` applied to the prefix iterates along `h`. -/
theorem smdOutput_eq_ergodicAvg (T : ℕ) (h : SMDHistory Ξ T) :
    smdOutput b ηX ηY gTilX gTilY z₀ T h =
      Optimization.ergodicAvg (smdSeqOn b ηX ηY gTilX gTilY z₀ T h) T := by
  rw [smdOutput_def, Optimization.ergodicAvg_def]
  exact congrArg _ (Finset.sum_congr rfl fun t ht ↦ by simp [smdSeqOn, Finset.mem_range.mp ht])
end IteratesAndOutput
private lemma smdSeqOn_le [Fintype κ] (b ηX ηY : ℝ) (gX : GX ι κ Ξ) (gY : GY ι κ Ξ)
    (z₀ : ZSpace ι κ) {T t : ℕ} (h : SMDHistory Ξ T) (hle : t ≤ T) :
    smdSeqOn b ηX ηY gX gY z₀ T h t = smdIterates b ηX ηY gX gY z₀ t (smdHistoryPrefix hle h) :=
  hle.lt_or_eq.elim (fun hlt ↦ by simp [smdSeqOn, hlt])
    fun h' ↦ by subst h'; simp [smdSeqOn, smdPrefix_refl]
private lemma mBoxStep {α : Type*} [MeasurableSpace α] (b ηX : ℝ) {fx fg : α → EuclideanSpace ℝ ι}
    (hx : Measurable fx) (hg : Measurable fg) :
    Measurable fun a ↦ boxMirrorStep b ηX (fx a) (fg a) :=
  (funext fun a ↦ by ext i; rw [Function.comp_apply, boxMirrorStep_def, boxProj_apply]; rfl :
    (fun a ↦ boxMirrorStep b ηX (fx a) (fg a)) = WithLp.toLp 2 ∘ fun a i ↦ max (-b) (min b
      (fx a i - ηX * fg a i))) ▸ (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
    measurable_const.max (measurable_const.min ((mCoord hx i).sub
      (measurable_const.mul (mCoord hg i)))))
private lemma mSimplexStep {α : Type*} [Fintype κ] [MeasurableSpace α] (ηY : ℝ)
    {fy : α → EuclideanSpace ℝ κ} {fg : α → κ → ℝ} (hy : Measurable fy) (hg : Measurable fg) :
    Measurable fun a ↦ simplexMirrorStep ηY (fy a) (fg a) :=
  have hc : ∀ j', Measurable (fun a ↦ fy a j' * Real.exp (-ηY * fg a j')) := fun j' ↦
    (mCoord hy j').mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_pi_apply j').comp hg)))
  (funext fun a ↦ by ext j; exact simplexMirrorStep_apply ηY (fy a) (fg a) j :
    (fun a ↦ simplexMirrorStep ηY (fy a) (fg a)) = WithLp.toLp 2 ∘ fun a j ↦ (fy a j *
      Real.exp (-ηY * fg a j)) / ∑ j' : κ, fy a j' * Real.exp (-ηY * fg a j')) ▸
  (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun j ↦ (hc j).div (Finset.measurable_sum _ fun j' _ ↦ hc j'))
section MeasurabilityAndDomain
variable [Fintype κ]
/-- Measurability of `smdStep` when `gTilX` and `gTilY` are jointly measurable. -/
theorem measurable_smdStep [MeasurableSpace Ξ] (b ηX ηY : ℝ)
    {gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι}
    {gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ)}
    (hgX : Measurable (Function.uncurry gTilX)) (hgY : Measurable (Function.uncurry gTilY)) :
    Measurable (Function.uncurry (smdStep b ηX ηY gTilX gTilY)) :=
  (funext fun p ↦ smdStep_def b ηX ηY gTilX gTilY p.1 p.2 :
    Function.uncurry (smdStep b ηX ηY gTilX gTilY) = fun p ↦ WithLp.toLp 2 (boxMirrorStep b ηX
      p.1.fst (gTilX p.1 p.2), simplexMirrorStep ηY p.1.snd (gTilY p.1 p.2))) ▸
  (WithLp.measurable_toLp 2 _).comp ((mBoxStep b ηX (mZFst measurable_fst) hgX).prodMk
    (mSimplexStep ηY (mZSnd measurable_fst) hgY))
/-- Measurability of `smdIterates` for every `t`. -/
theorem measurable_smdIterates [MeasurableSpace Ξ] (b ηX ηY : ℝ)
    {gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι}
    {gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ)}
    (hgX : Measurable (Function.uncurry gTilX)) (hgY : Measurable (Function.uncurry gTilY))
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    ∀ t : ℕ, Measurable (smdIterates b ηX ηY gTilX gTilY z₀ t)
  | 0 => measurable_const
  | t + 1 => (measurable_smdStep b ηX ηY hgX hgY).comp
      (((measurable_smdIterates b ηX ηY hgX hgY z₀ t).comp measurable_fst).prodMk measurable_snd)
/-- Measurability of `smdOutput` on `SMDHistory Ξ T`. -/
theorem measurable_smdOutput [MeasurableSpace Ξ] (b ηX ηY : ℝ)
    {gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι}
    {gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ)}
    (hgX : Measurable (Function.uncurry gTilX)) (hgY : Measurable (Function.uncurry gTilY))
    (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) (T : ℕ) :
    Measurable (smdOutput b ηX ηY gTilX gTilY z₀ T) := by
  let term : ℕ → SMDHistory Ξ T → ZSpace ι κ := fun t h ↦
    if hlt : t < T then smdIterates b ηX ηY gTilX gTilY z₀ t (smdHistoryPrefix hlt.le h) else z₀
  have hm : ∀ t, Measurable (term t) := fun t ↦ by
    dsimp only [term]; split_ifs with hlt
    exacts [(measurable_smdIterates b ηX ηY hgX hgY z₀ t).comp (mPrefix hlt.le), measurable_const]
  rw [show smdOutput b ηX ηY gTilX gTilY z₀ T = fun h ↦ WithLp.toLp 2
      (WithLp.toLp 2 fun i ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (term t h).fst i,
       WithLp.toLp 2 fun j ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (term t h).snd j) from
    funext fun h ↦ by
      simp only [smdOutput_def]; refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
      · ext i
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        congr 1
        change (WithLp.ofLp (∑ t ∈ Finset.range T, term t h)).1.ofLp i = _
        rw [WithLp.ofLp_sum, Prod.fst_sum, WithLp.ofLp_sum, Finset.sum_apply]; rfl
      · ext i
        simp only [WithLp.ofLp_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        congr 1
        change (WithLp.ofLp (∑ t ∈ Finset.range T, term t h)).2.ofLp i = _
        rw [WithLp.ofLp_sum, Prod.snd_sum, WithLp.ofLp_sum, Finset.sum_apply]; rfl]
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.prodMk ?_ ?_) <;> exact
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ measurable_const.mul
      (Finset.measurable_sum _ fun t _ ↦ (measurable_pi_apply j).comp
        ((WithLp.measurable_ofLp 2 _).comp (by first | exact mZFst (hm t) | exact mZSnd (hm t)))))
/-- Domain invariance of `smdStep` and strict simplex positivity. -/
theorem smdStep_mem_minmaxDomain {b : ℝ} (hb : 0 ≤ b) (ηX ηY : ℝ)
    (gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι)
    (gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ))
    {z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hz : z ∈ minmaxDomain ι κ b) (hy_pos : ∀ j, 0 < z.snd j) (ξ : Ξ) :
    smdStep b ηX ηY gTilX gTilY z ξ ∈ minmaxDomain ι κ b ∧
      ∀ j, 0 < (smdStep b ηX ηY gTilX gTilY z ξ).snd j :=
  ⟨mem_minmaxDomain_iff.mpr ⟨boxMirrorStep_mem_linfBox hb ηX z.fst (gTilX z ξ),
      simplexMirrorStep_mem_euclidSimplex ηY (mem_minmaxDomain_iff.mp hz).2 (gTilY z ξ)⟩,
    simplexMirrorStep_pos ηY (mem_minmaxDomain_iff.mp hz).2 hy_pos (gTilY z ξ)⟩
/-- Domain invariance of `smdIterates` starting from `(x₀, uniformEuclidSimplex κ)`. -/
theorem smdIterates_mem_minmaxDomain [Nonempty κ] {b : ℝ} (hb : 0 ≤ b) (ηX ηY : ℝ)
    (gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι)
    (gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ))
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ linfBox ι b) : ∀ (t : ℕ) (h : SMDHistory Ξ t),
      smdIterates b ηX ηY gTilX gTilY (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) t h ∈
        minmaxDomain ι κ b ∧ ∀ j, 0 < (smdIterates b ηX ηY gTilX gTilY
          (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) t h).snd j
  | 0, _ => ⟨mem_minmaxDomain_iff.mpr ⟨hx₀, uniformEuclidSimplex_mem⟩, uniformEuclidSimplex_pos⟩
  | t + 1, h => smdStep_mem_minmaxDomain hb ηX ηY gTilX gTilY
      (smdIterates_mem_minmaxDomain hb ηX ηY gTilX gTilY hx₀ t h.1).1
      (smdIterates_mem_minmaxDomain hb ηX ηY gTilX gTilY hx₀ t h.1).2 h.2
/-- Domain invariance of `smdOutput` for `1 ≤ T`. -/
theorem smdOutput_mem_minmaxDomain [Nonempty κ] {b : ℝ} (hb : 0 ≤ b) (ηX ηY : ℝ)
    (gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι)
    (gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ))
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ linfBox ι b) {T : ℕ} (hT : 1 ≤ T) (h : SMDHistory Ξ T) :
    smdOutput b ηX ηY gTilX gTilY (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) T h ∈
      minmaxDomain ι κ b :=
  (smdOutput_eq_ergodicAvg b ηX ηY gTilX gTilY _ T h).symm ▸ Optimization.ergodicAvg_mem_convex
    (convex_minmaxDomain ι κ b) hT fun t ht ↦ smdSeqOn_le b ηX ηY gTilX gTilY _ h ht.le ▸
      (smdIterates_mem_minmaxDomain hb ηX ηY gTilX gTilY hx₀ t _).1
end MeasurabilityAndDomain
section RolloutMeasure
variable [Fintype κ] [MeasurableSpace Ξ]
  (kern : Kernel (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) Ξ) (b ηX ηY : ℝ)
  (gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι)
  (gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ))
  (z₀ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
/-- Pullback transition kernel on `SMDHistory Ξ t` driving round `t + 1`. -/
def smdStepKernel (t : ℕ) : Kernel (SMDHistory Ξ t) Ξ := by
  classical
  exact if hg : Measurable (Function.uncurry gTilX) ∧ Measurable (Function.uncurry gTilY)
    then Kernel.comap kern (smdIterates b ηX ηY gTilX gTilY z₀ t)
      (measurable_smdIterates b ηX ηY hg.1 hg.2 z₀ t)
    else Kernel.const (SMDHistory Ξ t) (kern z₀)
private instance instIsMarkovKernelSmdStepKernel [IsMarkovKernel kern] (t : ℕ) :
    IsMarkovKernel (smdStepKernel kern b ηX ηY gTilX gTilY z₀ t) := by
  dsimp only [smdStepKernel]; split_ifs <;> infer_instance
private lemma smdStepKernel_apply (kern : Kernel (ZSpace ι κ) Ξ) (b ηX ηY : ℝ)
    {gX : GX ι κ Ξ} {gY : GY ι κ Ξ} (hgX : Measurable (Function.uncurry gX))
    (hgY : Measurable (Function.uncurry gY)) (z₀ : ZSpace ι κ) (t : ℕ) (h : SMDHistory Ξ t) :
    smdStepKernel kern b ηX ηY gX gY z₀ t h = kern (smdIterates b ηX ηY gX gY z₀ t h) := by
  simp [smdStepKernel, hgX, hgY]
/-- Rollout probability measure on `SMDHistory Ξ T` built inductively via `Measure.compProd`. -/
def smdRolloutMeasure : ∀ T : ℕ, Measure (SMDHistory Ξ T)
  | 0 => Measure.dirac PUnit.unit
  | t + 1 => (smdRolloutMeasure t) ⊗ₘ (smdStepKernel kern b ηX ηY gTilX gTilY z₀ t)
/-- Round-zero specialization of `smdRolloutMeasure`. -/
@[simp] theorem smdRolloutMeasure_zero :
    smdRolloutMeasure kern b ηX ηY gTilX gTilY z₀ 0 = Measure.dirac PUnit.unit := by rfl
/-- Inductive step of `smdRolloutMeasure`. -/
theorem smdRolloutMeasure_succ (t : ℕ) :
    smdRolloutMeasure kern b ηX ηY gTilX gTilY z₀ (t + 1) =
      (smdRolloutMeasure kern b ηX ηY gTilX gTilY z₀ t) ⊗ₘ
        (smdStepKernel kern b ηX ηY gTilX gTilY z₀ t) := by rfl
/-- `smdRolloutMeasure` is a probability measure whenever `IsMarkovKernel kern`. -/
instance instIsProbabilityMeasureSmdRolloutMeasure [IsMarkovKernel kern] :
    ∀ T : ℕ, IsProbabilityMeasure (smdRolloutMeasure kern b ηX ηY gTilX gTilY z₀ T)
  | 0 => Measure.dirac.isProbabilityMeasure
  | t + 1 => let _ := instIsProbabilityMeasureSmdRolloutMeasure t
    (smdRolloutMeasure_succ kern b ηX ηY gTilX gTilY z₀ t).symm ▸ inferInstance
end RolloutMeasure
end SMDTrajectory
/-! ### 2. Ghost-Iterate Martingale Analysis and Theorem 3 (`theorem:SMDconvergence`) -/
section GhostMartingaleAndTheorem3
universe u
private lemma mSaddle {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ} (hf : IsLinfL1ConvexConcaveProblem b f) :
    Measurable (minmaxSaddleOp f) :=
  have hc0 : Continuous (fun z : ZSpace ι κ ↦ f z.fst z.snd) :=
    (isLinfL1ConvexConcaveProblem_iff.mp hf).2.1.continuous
  (funext (minmaxSaddleOp_def f)) ▸ (WithLp.measurable_toLp 2 _).comp
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.measurable.comp
      ((measurable_fderiv_with_param ℝ (f := fun y x ↦ f x y) (hc0.comp
        ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_snd.prodMk continuous_fst)))).comp
        ((WithLp.continuous_snd 2 _ _).prodMk (WithLp.continuous_fst 2 _ _)).measurable)).prodMk
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).symm.continuous.measurable.comp
        ((measurable_fderiv_with_param ℝ (f := fun x y ↦ f x y)
          (hc0.comp (WithLp.prod_continuous_toLp 2 _ _))).comp
          (WithLp.prod_continuous_ofLp 2 _ _).measurable)).neg)
private lemma integrable_of_bd {ι κ : Type*} {Ξ : Type u} [Fintype κ] [MeasurableSpace Ξ]
    {kern : Kernel (ZSpace ι κ) Ξ} [IsMarkovKernel kern] {b ηX ηY : ℝ} {gX : GX ι κ Ξ}
    {gY : GY ι κ Ξ} {z₀ : ZSpace ι κ} {T : ℕ} {φ : SMDHistory Ξ T → ℝ} (hφ : Measurable φ)
    (C : ℝ) (hbd : ∀ᵐ h ∂(smdRolloutMeasure kern b ηX ηY gX gY z₀ T), |φ h| ≤ C) :
    Integrable φ (smdRolloutMeasure kern b ηX ηY gX gY z₀ T) :=
  ⟨hφ.aestronglyMeasurable, HasFiniteIntegral.of_bounded hbd⟩
/-- Integrability of `smdOutput` (taking values in compact `minmaxDomain ι κ b`). -/
theorem integrable_smdOutput {ι κ : Type*} {Ξ : Type u} [Fintype ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ξ] (kern : Kernel (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) Ξ)
    [IsMarkovKernel kern] {b : ℝ} (hb : 0 ≤ b) (ηX ηY : ℝ)
    {gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι}
    {gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ)}
    (hgX : Measurable (Function.uncurry gTilX)) (hgY : Measurable (Function.uncurry gTilY))
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ linfBox ι b) {T : ℕ} (hT : 1 ≤ T) :
    Integrable (smdOutput b ηX ηY gTilX gTilY (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) T)
      (smdRolloutMeasure kern b ηX ηY gTilX gTilY
        (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) T) :=
  let ⟨C, hC⟩ := (isCompact_minmaxDomain ι κ b).isBounded.exists_norm_le
  ⟨(measurable_smdOutput b ηX ηY hgX hgY _ T).aestronglyMeasurable, HasFiniteIntegral.of_bounded
    (C := C) (Filter.Eventually.of_forall fun h ↦
      hC _ (smdOutput_mem_minmaxDomain hb ηX ηY gTilX gTilY hx₀ hT h))⟩
/-- Integrability of `minmaxGap b f ∘ smdOutput` when `IsLinfL1ConvexConcaveProblem b f`. -/
theorem integrable_minmaxGap_smdOutput {ι κ : Type*} {Ξ : Type u} [Finite ι] [Fintype κ]
    [Nonempty κ] [MeasurableSpace Ξ]
    (kern : Kernel (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) Ξ) [IsMarkovKernel kern]
    {b : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f) (ηX ηY : ℝ)
    {gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι}
    {gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ)}
    (hgX : Measurable (Function.uncurry gTilX)) (hgY : Measurable (Function.uncurry gTilY))
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ linfBox ι b) {T : ℕ} (hT : 1 ≤ T) :
    Integrable (fun h ↦ minmaxGap b f (smdOutput b ηX ηY gTilX gTilY
        (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) T h))
      (smdRolloutMeasure kern b ηX ηY gTilX gTilY
        (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) T) :=
  let _ : Fintype ι := Fintype.ofFinite ι; let hcont := continuous_minmaxGap hf
  let ⟨C, hC⟩ := ((isCompact_minmaxDomain ι κ b).image hcont).isBounded.exists_norm_le
  integrable_of_bd (hcont.measurable.comp (measurable_smdOutput b ηX ηY hgX hgY _ T)) C
    (Filter.Eventually.of_forall fun h ↦ by
      simpa [Real.norm_eq_abs] using hC _ (Set.mem_image_of_mem _ (smdOutput_mem_minmaxDomain
        (isLinfL1ConvexConcaveProblem_iff.mp hf).1 ηX ηY gTilX gTilY hx₀ hT h)))
private abbrev smdPair {Ξ : Type u} {t T : ℕ} (hlt : t < T) (h : SMDHistory Ξ T) :
    SMDHistory Ξ t × Ξ :=
  (smdHistoryPrefix hlt.le h, (smdHistoryPrefix (Nat.succ_le_of_lt hlt) h).2)
private lemma smdPair_eq {Ξ : Type u} {t T : ℕ} (hlt : t < T) (h : SMDHistory Ξ T) :
    smdPair hlt h = smdHistoryPrefix (Nat.succ_le_of_lt hlt) h := by
  obtain ⟨ξ, hξ⟩ := smdPrefix_step hlt h; simp [smdPair, hξ]
section RolloutHelpers
variable {ι κ : Type*} {Ξ : Type u} [Fintype κ] [MeasurableSpace Ξ]
private lemma int_prefix_roll (kern : Kernel (ZSpace ι κ) Ξ) [IsMarkovKernel kern] (b ηX ηY : ℝ)
    (gX : GX ι κ Ξ) (gY : GY ι κ Ξ) (z₀ : ZSpace ι κ) :
    ∀ {t T : ℕ} (hle : t ≤ T) (φ : SMDHistory Ξ t → ℝ),
      Integrable φ (smdRolloutMeasure kern b ηX ηY gX gY z₀ t) →
      Integrable (fun h ↦ φ (smdHistoryPrefix hle h)) (smdRolloutMeasure kern b ηX ηY gX gY z₀ T) ∧
      ∫ h, φ (smdHistoryPrefix hle h) ∂(smdRolloutMeasure kern b ηX ηY gX gY z₀ T) =
        ∫ h, φ h ∂(smdRolloutMeasure kern b ηX ηY gX gY z₀ t)
  | _, 0, hle, _, hφ => by cases Nat.eq_zero_of_le_zero hle; exact ⟨hφ, rfl⟩
  | t, T + 1, hle, φ, hφ => if hlt : t ≤ T then by
      obtain ⟨hiT, heqT⟩ := int_prefix_roll kern b ηX ηY gX gY z₀ hlt φ hφ
      rw [show (fun h : SMDHistory Ξ (T + 1) ↦ φ (smdHistoryPrefix hle h)) = fun h ↦
          φ (smdHistoryPrefix hlt h.1) from funext fun _ ↦ congrArg φ (smdPrefix_succ hlt _),
        smdRolloutMeasure_succ]
      have his : Integrable (fun p : SMDHistory Ξ T × Ξ ↦ φ (smdHistoryPrefix hlt p.1))
          (smdRolloutMeasure kern b ηX ηY gX gY z₀ T ⊗ₘ smdStepKernel kern b ηX ηY gX gY z₀ T) :=
        (Measure.integrable_compProd_iff (((Measure.fst_compProd (μ := smdRolloutMeasure kern b
          ηX ηY gX gY z₀ T) (κ := smdStepKernel kern b ηX ηY gX gY z₀ T)).symm ▸
          hiT.aestronglyMeasurable).comp_measurable measurable_fst)).mpr
          ⟨Filter.Eventually.of_forall fun hT ↦ integrable_const (φ (smdHistoryPrefix hlt hT)),
            by simpa [probReal_univ] using hiT.norm⟩
      refine ⟨his, ?_⟩; rw [Measure.integral_compProd his]; simpa [probReal_univ] using heqT
    else by cases (by omega : t = T + 1); exact ⟨by simpa [smdPrefix_refl] using hφ,
      by simp [smdPrefix_refl]⟩
private lemma ae_prefix_roll (kern : Kernel (ZSpace ι κ) Ξ) [IsMarkovKernel kern] (b ηX ηY : ℝ)
    (gX : GX ι κ Ξ) (gY : GY ι κ Ξ) (z₀ : ZSpace ι κ) :
    ∀ {t T : ℕ} (hle : t ≤ T) {P : SMDHistory Ξ t → Prop}, MeasurableSet {h | P h} →
      (∀ᵐ h ∂(smdRolloutMeasure kern b ηX ηY gX gY z₀ t), P h) →
      ∀ᵐ h ∂(smdRolloutMeasure kern b ηX ηY gX gY z₀ T), P (smdHistoryPrefix hle h)
  | _, 0, hle, _, _, hP => by cases Nat.eq_zero_of_le_zero hle; exact hP
  | t, T + 1, hle, P, hPm, hP => if hlt : t ≤ T then by
      rw [show (fun h : SMDHistory Ξ (T + 1) ↦ P (smdHistoryPrefix hle h)) = fun h ↦
          P (smdHistoryPrefix hlt h.1) from funext fun _ ↦ congrArg P (smdPrefix_succ hlt _),
        smdRolloutMeasure_succ]
      exact Measure.ae_compProd_of_ae_fst _ (hPm.preimage (mPrefix hlt))
        (ae_prefix_roll kern b ηX ηY gX gY z₀ hlt hPm hP)
    else by cases (by omega : t = T + 1); simpa [smdPrefix_refl] using hP
private lemma int_step_roll (kern : Kernel (ZSpace ι κ) Ξ) [IsMarkovKernel kern] (b ηX ηY : ℝ)
    {gX : GX ι κ Ξ} {gY : GY ι κ Ξ} (hgX : Measurable (Function.uncurry gX))
    (hgY : Measurable (Function.uncurry gY)) (z₀ : ZSpace ι κ) {t T : ℕ} (hlt : t < T)
    (ψ : SMDHistory Ξ t × Ξ → ℝ) (hψ_m : Measurable ψ) (C : ℝ)
    (hi : ∀ h_t, Integrable (fun ξ ↦ ψ (h_t, ξ)) (kern (smdIterates b ηX ηY gX gY z₀ t h_t)))
    (hn : ∀ h_t, ∫ ξ, ‖ψ (h_t, ξ)‖ ∂(kern (smdIterates b ηX ηY gX gY z₀ t h_t)) ≤ C) :
    Integrable (fun h ↦ ψ (smdPair hlt h)) (smdRolloutMeasure kern b ηX ηY gX gY z₀ T) ∧
    ∫ h, ψ (smdPair hlt h) ∂(smdRolloutMeasure kern b ηX ηY gX gY z₀ T) =
      ∫ h_t, ∫ ξ, ψ (h_t, ξ) ∂(kern (smdIterates b ηX ηY gX gY z₀ t h_t))
        ∂(smdRolloutMeasure kern b ηX ηY gX gY z₀ t) := by
  have hψ_i : Integrable ψ (smdRolloutMeasure kern b ηX ηY gX gY z₀ (t + 1)) :=
    (smdRolloutMeasure_succ kern b ηX ηY gX gY z₀ t).symm ▸ (Measure.integrable_compProd_iff
      hψ_m.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall fun h_t ↦
        (smdStepKernel_apply kern b ηX ηY hgX hgY z₀ t h_t).symm ▸ hi h_t,
      integrable_of_bd (hψ_m.norm.stronglyMeasurable.integral_kernel_prod_right).measurable C
        (Filter.Eventually.of_forall fun h_t ↦ by
          change |∫ y, ‖ψ (h_t, y)‖ ∂(smdStepKernel kern b ηX ηY gX gY z₀ t h_t)| ≤ C
          rw [smdStepKernel_apply kern b ηX ηY hgX hgY z₀ t h_t,
            abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hn h_t)⟩
  simp_rw [smdPair_eq hlt]
  obtain ⟨hiT, heqT⟩ := int_prefix_roll kern b ηX ηY gX gY z₀ (Nat.succ_le_of_lt hlt) _ hψ_i
  refine ⟨hiT, heqT.trans ?_⟩; rw [smdRolloutMeasure_succ, Measure.integral_compProd hψ_i]
  exact integral_congr_ae (Filter.Eventually.of_forall fun h_t ↦ by
    change ∫ ξ, ψ (h_t, ξ) ∂(smdStepKernel kern b ηX ηY gX gY z₀ t h_t) = _
    rw [smdStepKernel_apply kern b ηX ηY hgX hgY z₀ t h_t])
end RolloutHelpers
private lemma int_const_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) : ∫ _ : Ω, c ∂μ = c := by simp [probReal_univ]
private lemma proj_int_eq {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {μ : Measure Ω}
    {gTil : Ω → κ → ℝ} {g : κ → ℝ} (hi : Integrable gTil μ) (heq : ∫ ω, gTil ω ∂μ = g) (j : κ) :
    Integrable (fun ω ↦ gTil ω j) μ ∧ ∫ ω, gTil ω j ∂μ = g j :=
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j
  ⟨p.integrable_comp hi, by simpa [p, heq] using p.integral_comp_comm hi⟩
private lemma int_norm_sub_sq_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μP : Measure Ω} {gTil : Ω → E} {g : E} {v : ℝ}
    (hest : IsBoundedEstimator μP gTil g v) :
    Integrable (fun ω ↦ ‖g - gTil ω‖ ^ 2) μP ∧ ∫ ω, ‖g - gTil ω‖ ^ 2 ∂μP ≤ v ∧
      ∫ ω, ‖g - gTil ω‖ ∂μP ≤ 2 * √v := by
  obtain ⟨_, hg_int, hsq_int, hg_eq, hsq_le⟩ := isBoundedEstimator_iff.mp hest
  have hi := (innerSL ℝ g).integrable_comp hg_int
  have hs := (integrable_const (‖g‖ ^ 2)).sub (hi.const_mul 2); set m := ∫ ω, ‖gTil ω‖ ∂μP
  have hnn : 0 ≤ ∫ ω, (‖gTil ω‖ - m) ^ 2 ∂μP := integral_nonneg fun _ ↦ sq_nonneg _
  rw [(integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring : ∀ᵐ ω ∂μP,
      (‖gTil ω‖ - m) ^ 2 = (‖gTil ω‖ ^ 2 - 2 * m * ‖gTil ω‖) + m ^ 2)).trans
      (integral_add (hsq_int.sub (hg_int.norm.const_mul (2 * m))) (integrable_const (m ^ 2))),
    integral_sub hsq_int (hg_int.norm.const_mul (2 * m)), integral_const_mul, int_const_prob] at hnn
  have hm_le : m ≤ √v :=
    Real.le_sqrt_of_sq_le (by change 0 ≤ _ - 2 * m * m + m ^ 2 at hnn; linarith)
  refine ⟨(show (fun ω ↦ ‖g - gTil ω‖ ^ 2) = fun ω ↦ (‖g‖ ^ 2 - 2 * ⟪g, gTil ω⟫_ℝ) +
    ‖gTil ω‖ ^ 2 from funext fun _ ↦ norm_sub_sq_real _ _) ▸ hs.add hsq_int,
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ norm_sub_sq_real _ _)).trans_le
      (by have hsub : ∫ ω, (‖g‖ ^ 2 - 2 * ⟪g, gTil ω⟫_ℝ) ∂μP = ‖g‖ ^ 2 - 2 * ‖g‖ ^ 2 := by
            refine (integral_sub (integrable_const (‖g‖ ^ 2)) (hi.const_mul 2)).trans ?_
            rw [int_const_prob, integral_const_mul, (innerSL ℝ g).integral_comp_comm hg_int,
              hg_eq, innerSL_apply_apply, real_inner_self_eq_norm_sq]
          have h0 := integral_add hs hsq_int
          change ∫ ω, (‖g‖ ^ 2 - 2 * ⟪g, gTil ω⟫_ℝ) + ‖gTil ω‖ ^ 2 ∂μP = _ at h0
          rw [h0]; change ∫ ω, (‖g‖ ^ 2 - 2 * ⟪g, gTil ω⟫_ℝ) ∂μP + _ ≤ _
          rw [hsub]; linarith [sq_nonneg ‖g‖]), ?_⟩
  have hge := integral_add (integrable_const ‖g‖) hg_int.norm
  refine (integral_mono ((integrable_const _).sub hg_int).norm
    ((integrable_const ‖g‖).add hg_int.norm) fun _ ↦ norm_sub_le _ _).trans (hge.trans_le ?_)
  rw [int_const_prob]; change ‖g‖ + m ≤ _; linarith [hg_eq ▸ norm_integral_le_integral_norm gTil]
private lemma int_localNormSq_sub_le {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μP : Measure Ω} {gTil : Ω → (κ → ℝ)} {g : κ → ℝ} {z v : ℝ}
    (hest : IsSimplexBoundedEstimator μP gTil g z v) {w : κ → ℝ} (hw : IsProbDist w) :
    Integrable (fun ω ↦ simplexLocalNormSq w (fun j ↦ g j - gTil ω j)) μP ∧
    ∫ ω, simplexLocalNormSq w (fun j ↦ g j - gTil ω j) ∂μP ≤ v := by
  obtain ⟨_, hg_int, hg_eq, hbd, hw_bd⟩ := isSimplexBoundedEstimator_iff.mp hest
  have hp := fun j ↦ proj_int_eq hg_int hg_eq j
  have hj2 : ∀ j, Integrable (fun ω ↦ (gTil ω j) ^ 2) μP := fun j ↦
    ⟨(hp j).1.aestronglyMeasurable.pow 2, HasFiniteIntegral.of_bounded (C := z ^ 2)
      (hbd.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (gTil ω j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (gTil ω) j).trans hω) 2)⟩
  have htm : ∀ j, Integrable (fun ω ↦ w j * (g j - gTil ω j) ^ 2) μP := fun j ↦
    (show (fun ω ↦ w j * (g j - gTil ω j) ^ 2) = fun ω ↦ w j * (((g j) ^ 2 - 2 * g j * gTil ω j)
      + (gTil ω j) ^ 2) from funext fun _ ↦ by ring) ▸
    (((integrable_const _).sub ((hp j).1.const_mul (2 * g j))).add (hj2 j)).const_mul _
  simp_rw [simplexLocalNormSq_apply]
  refine ⟨integrable_finsetSum _ fun j _ ↦ htm j, (integral_finsetSum _ fun j _ ↦ htm j).trans_le
    ((Finset.sum_le_sum fun j _ ↦ ?_).trans
      (le_of_eq_of_le (integral_finsetSum _ fun j _ ↦ (hj2 j).const_mul (w j)).symm ?_))⟩
  · rw [integral_const_mul, integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg j)
    rw [(integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring : ∀ᵐ ω ∂μP,
        (g j - gTil ω j) ^ 2 = ((g j) ^ 2 - 2 * g j * gTil ω j) + (gTil ω j) ^ 2)).trans
      (integral_add ((integrable_const (g j ^ 2)).sub ((hp j).1.const_mul (2 * g j))) (hj2 j)),
      integral_sub (integrable_const _) (by simpa using (hp j).1.const_mul (2 * g j)),
      int_const_prob, integral_const_mul, (hp j).2]; linarith [sq_nonneg (g j)]
  · simpa only [← simplexLocalNormSq_apply] using (hw_bd w hw).2
section GhostAndMartingaleHelpers
variable {ι κ : Type*} {Ξ : Type u} [Fintype ι] [Fintype κ]
private def smdGhost [Nonempty κ] (b ηX ηY : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (gX : GX ι κ Ξ) (gY : GY ι κ Ξ) (z₀ : ZSpace ι κ) : ∀ t : ℕ, SMDHistory Ξ t → ZSpace ι κ
  | 0, _ => z₀
  | t + 1, h =>
    let zt := smdIterates b ηX ηY gX gY z₀ t h.1; let zh := smdGhost b ηX ηY f gX gY z₀ t h.1
    WithLp.toLp 2 (boxMirrorStep b ηX zh.fst ((minmaxSaddleOp f zt).fst - gX zt h.2),
      simplexMirrorStep ηY zh.snd (fun j ↦ (minmaxSaddleOp f zt).snd j - gY zt h.2 j))
private lemma mHatG [MeasurableSpace Ξ] (b ηX ηY : ℝ)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ} (hf : IsLinfL1ConvexConcaveProblem b f)
    {gX : GX ι κ Ξ} {gY : GY ι κ Ξ} (hgX : Measurable (Function.uncurry gX))
    (hgY : Measurable (Function.uncurry gY)) (z₀ : ZSpace ι κ) (t : ℕ) :
    Measurable (fun p : SMDHistory Ξ t × Ξ ↦ (minmaxSaddleOp f
      (smdIterates b ηX ηY gX gY z₀ t p.1)).fst - gX (smdIterates b ηX ηY gX gY z₀ t p.1) p.2) ∧
    Measurable (fun (p : SMDHistory Ξ t × Ξ) (j : κ) ↦ (minmaxSaddleOp f (smdIterates b ηX ηY
      gX gY z₀ t p.1)).snd j - gY (smdIterates b ηX ηY gX gY z₀ t p.1) p.2 j) :=
  have hzt := (measurable_smdIterates b ηX ηY hgX hgY z₀ t).comp (measurable_fst (β := Ξ))
  have hsnd : Measurable (Prod.snd : SMDHistory Ξ t × Ξ → Ξ) := measurable_snd
  ⟨(mZFst ((mSaddle hf).comp hzt)).sub (hgX.comp (hzt.prodMk hsnd)),
   measurable_pi_iff.mpr fun j ↦ (mCoord (mZSnd ((mSaddle hf).comp hzt)) j).sub
     ((measurable_pi_apply j).comp (hgY.comp (hzt.prodMk hsnd)))⟩
private lemma mGhost [Nonempty κ] [MeasurableSpace Ξ] (b ηX ηY : ℝ)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ} (hf : IsLinfL1ConvexConcaveProblem b f)
    {gX : GX ι κ Ξ} {gY : GY ι κ Ξ} (hgX : Measurable (Function.uncurry gX))
    (hgY : Measurable (Function.uncurry gY)) (z₀ : ZSpace ι κ) :
    ∀ t : ℕ, Measurable (smdGhost b ηX ηY f gX gY z₀ t)
  | 0 => measurable_const
  | t + 1 => (WithLp.measurable_toLp 2 _).comp ((mBoxStep b ηX (mZFst ((mGhost b ηX ηY hf hgX hgY
      z₀ t).comp (measurable_fst (β := Ξ)))) (mHatG b ηX ηY hf hgX hgY z₀ t).1).prodMk
      (mSimplexStep ηY (mZSnd ((mGhost b ηX ηY hf hgX hgY z₀ t).comp (measurable_fst (β := Ξ))))
      (mHatG b ηX ηY hf hgX hgY z₀ t).2))
private lemma ghost_mem [Nonempty κ] {b : ℝ} (hb : 0 ≤ b) (ηX ηY : ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) (gX : GX ι κ Ξ) (gY : GY ι κ Ξ)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ linfBox ι b) : ∀ (t : ℕ) (h : SMDHistory Ξ t),
      smdGhost b ηX ηY f gX gY (smdInit x₀) t h ∈ minmaxDomain ι κ b ∧
      ∀ j, 0 < (smdGhost b ηX ηY f gX gY (smdInit x₀) t h).snd j
  | 0, _ => ⟨mem_minmaxDomain_iff.mpr ⟨hx₀, uniformEuclidSimplex_mem⟩, uniformEuclidSimplex_pos⟩
  | t + 1, h => have ⟨hm, hp⟩ := ghost_mem hb ηX ηY f gX gY hx₀ t h.1
    ⟨mem_minmaxDomain_iff.mpr ⟨boxMirrorStep_mem_linfBox hb ηX _ _,
      simplexMirrorStep_mem_euclidSimplex ηY (mem_minmaxDomain_iff.mp hm).2 _⟩,
      simplexMirrorStep_pos ηY (mem_minmaxDomain_iff.mp hm).2 hp _⟩
private lemma saddle_snd_abs_le [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ} {kern : Kernel (ZSpace ι κ) Ξ}
    {gY : GY ι κ Ξ} {M vY : ℝ} {z : ZSpace ι κ} (hestY : IsSimplexBoundedEstimator (kern z)
      (gY z) (WithLp.ofLp (minmaxSaddleOp f z).snd) M vY) (j : κ) :
    |(minmaxSaddleOp f z).snd j| ≤ M :=
  have ⟨_, hg_int, hg_eq, hbd, _⟩ := isSimplexBoundedEstimator_iff.mp hestY
  have hp := proj_int_eq hg_int hg_eq j
  hp.2 ▸ abs_integral_le_integral_abs.trans ((integral_mono_ae hp.1.abs (integrable_const _)
    (hbd.mono fun ω hω ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (gY z ω) j).trans hω)).trans_eq
    (int_const_prob _ _))
private abbrev zAt (b ηX ηY : ℝ) (gX : GX ι κ Ξ) (gY : GY ι κ Ξ) (z₀ : ZSpace ι κ) {T : ℕ}
    (h : SMDHistory Ξ T) (t : ℕ) :=
  if hle : t ≤ T then smdIterates b ηX ηY gX gY z₀ t (smdHistoryPrefix hle h) else z₀
private abbrev zhAt [Nonempty κ] (b ηX ηY : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ)
    (gX : GX ι κ Ξ) (gY : GY ι κ Ξ) (z₀ : ZSpace ι κ) {T : ℕ} (h : SMDHistory Ξ T) (t : ℕ) :=
  if hle : t ≤ T then smdGhost b ηX ηY f gX gY z₀ t (smdHistoryPrefix hle h) else z₀
private abbrev gXP (b ηX ηY : ℝ) (gX : GX ι κ Ξ) (gY : GY ι κ Ξ) (z₀ : ZSpace ι κ) {T : ℕ}
    (h : SMDHistory Ξ T) (t : ℕ) : EuclideanSpace ℝ ι :=
  if hlt : t < T then gX (zAt b ηX ηY gX gY z₀ h t) (smdHistoryPrefix (Nat.succ_le_of_lt hlt) h).2
  else 0
private abbrev hXP (b ηX ηY : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) (gX : GX ι κ Ξ)
    (gY : GY ι κ Ξ) (z₀ : ZSpace ι κ) {T : ℕ} (h : SMDHistory Ξ T) (t : ℕ) :=
  if _ : t < T then (minmaxSaddleOp f (zAt b ηX ηY gX gY z₀ h t)).fst - gXP b ηX ηY gX gY z₀ h t
  else 0
private abbrev gYP (b ηX ηY : ℝ) (gX : GX ι κ Ξ) (gY : GY ι κ Ξ) (z₀ : ZSpace ι κ) {T : ℕ}
    (h : SMDHistory Ξ T) (t : ℕ) : κ → ℝ :=
  if hlt : t < T then gY (zAt b ηX ηY gX gY z₀ h t) (smdHistoryPrefix (Nat.succ_le_of_lt hlt) h).2
  else 0
private abbrev hYP (b ηX ηY : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) (gX : GX ι κ Ξ)
    (gY : GY ι κ Ξ) (z₀ : ZSpace ι κ) {T : ℕ} (h : SMDHistory Ξ T) (t : ℕ) : κ → ℝ :=
  if _ : t < T then fun j ↦
    (minmaxSaddleOp f (zAt b ηX ηY gX gY z₀ h t)).snd j - gYP b ηX ηY gX gY z₀ h t j else 0
private lemma smd_pathwise_bound [Nonempty κ] {b : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ} (hf : IsLinfL1ConvexConcaveProblem b f)
    (ηX ηY : ℝ) (hηX_pos : 0 < ηX) (hηY_pos : 0 < ηY) (gX : GX ι κ Ξ) (gY : GY ι κ Ξ)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ linfBox ι b) {T : ℕ} (hT : 1 ≤ T) (h : SMDHistory Ξ T)
    (hae_h : ∀ t ∈ Finset.range T, ‖ηY • gYP b ηX ηY gX gY (smdInit x₀) h t‖ ≤ 1 / 2 ∧
      ‖ηY • hYP b ηX ηY f gX gY (smdInit x₀) h t‖ ≤ 1) :
    let z₀ := smdInit (κ := κ) x₀; let zP := zAt b ηX ηY gX gY z₀ h
    let zhP := zhAt b ηX ηY f gX gY z₀ h; let gx := gXP b ηX ηY gX gY z₀ h
    let hx := hXP b ηX ηY f gX gY z₀ h; let gy := gYP b ηX ηY gX gY z₀ h
    let hy := hYP b ηX ηY f gX gY z₀ h
    minmaxGap b f (smdOutput b ηX ηY gX gY z₀ T h) ≤ (T : ℝ)⁻¹ *
      ((2 / ηX) * sSup (euclidBregmanDiv x₀ '' linfBox ι b) +
        (ηX / 2) * ∑ t ∈ Finset.range T, (‖gx t‖ ^ 2 + ‖hx t‖ ^ 2) +
        ∑ t ∈ Finset.range T, ⟪hx t, (zP t).fst - (zhP t).fst⟫_ℝ +
        (2 / ηY) * Real.log (Fintype.card κ) + ∑ t ∈ Finset.range T,
          ((3 / 5 : ℝ) * ηY * simplexLocalNormSq (WithLp.ofLp (zP t).snd) (gy t) +
           (3 / 4 : ℝ) * ηY * simplexLocalNormSq (WithLp.ofLp (zhP t).snd) (hy t)) +
        ∑ t ∈ Finset.range T, ∑ j : κ, hy t j * ((zP t).snd j - (zhP t).snd j)) := by
  dsimp only; have hb := (isLinfL1ConvexConcaveProblem_iff.mp hf).1
  set z₀ := smdInit (κ := κ) x₀; set zP := zAt b ηX ηY gX gY z₀ h
  set zhP := zhAt b ηX ηY f gX gY z₀ h; set gx := gXP b ηX ηY gX gY z₀ h
  set hx := hXP b ηX ηY f gX gY z₀ h; set gy := gYP b ηX ηY gX gY z₀ h
  set hy := hYP b ηX ηY f gX gY z₀ h; set supX := sSup (euclidBregmanDiv x₀ '' linfBox ι b)
  let R := Finset.range T; let x1 := fun t ↦ (zP t).fst; let x2 := fun t ↦ (zhP t).fst
  let y1 := fun t ↦ (zP t).snd; let y2 := fun t ↦ (zhP t).snd
  have hzP : ∀ t (hle : t ≤ T), zP t = smdIterates b ηX ηY gX gY z₀ t (smdHistoryPrefix hle h) :=
    fun t hle ↦ by simp [zP, zAt, hle]
  have hzhP : ∀ t (hle : t ≤ T),
      zhP t = smdGhost b ηX ηY f gX gY z₀ t (smdHistoryPrefix hle h) :=
    fun t hle ↦ by simp [zhP, zhAt, hle]
  rw [smdOutput_eq_ergodicAvg, show Optimization.ergodicAvg (smdSeqOn b ηX ηY gX gY z₀ T h) T =
      Optimization.ergodicAvg zP T from congrArg ((T : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun t ht ↦
        by rw [smdSeqOn_le _ _ _ _ _ _ h (Finset.mem_range.mp ht).le,
          hzP t (Finset.mem_range.mp ht).le])]
  refine (minmaxGap_ergodicAvg_le hf hT zP fun k hk ↦ hzP k hk.le ▸
      (smdIterates_mem_minmaxDomain hb ηX ηY gX gY hx₀ k _).1).trans
    (csSup_le ((nonempty_minmaxDomain hb).image _) ?_)
  rintro _ ⟨u, hu, rfl⟩; rw [mem_minmaxDomain_iff] at hu
  have hstep : ∀ t (ht : t < T), zP (t + 1) = smdStep b ηX ηY gX gY (zP t)
        (smdHistoryPrefix (Nat.succ_le_of_lt ht) h).2 ∧ zhP (t + 1) = WithLp.toLp 2
        (boxMirrorStep b ηX (x2 t) (hx t), simplexMirrorStep ηY (y2 t) (hy t)) := fun t ht ↦ by
    obtain ⟨ξ, hξ⟩ := smdPrefix_step ht h
    have hξ2 : ξ = (smdHistoryPrefix (Nat.succ_le_of_lt ht) h).2 := by rw [hξ]
    exact ⟨by rw [hzP (t + 1) (Nat.succ_le_of_lt ht), hξ, smdIterates_succ, ← hzP t ht.le, hξ2],
      by rw [hzhP (t + 1) (Nat.succ_le_of_lt ht), hξ]; dsimp only [smdGhost]
         rw [← hzP t ht.le, ← hzhP t ht.le, hξ2]
         simp only [hx, hy, hXP, hYP, gXP, gYP, ht, ↓reduceDIte, zP, zAt, ht.le, x2, y2]⟩
  have hdiv : ∀ {η A B C D : ℝ}, 0 < η → η * A ≤ B + C * η ^ 2 * D → A ≤ B / η + C * η * D :=
    fun hη hle ↦ ((mul_le_mul_of_nonneg_left hle (inv_pos.mpr hη).le).trans_eq'
      (inv_mul_cancel_left₀ hη.ne' _)).trans_eq (by field_simp [hη.ne'])
  have hbd : BddAbove (euclidBregmanDiv x₀ '' linfBox ι b) :=
    (isCompact_linfBox ι b).bddAbove_image ((show euclidBregmanDiv x₀ = fun x ↦
      (1 / 2 : ℝ) * ‖x₀ - x‖ ^ 2 from funext (euclidBregmanDiv_def x₀)) ▸
      Continuous.continuousOn (by fun_prop))
  have hx_step : ∀ (gs xs : ℕ → EuclideanSpace ℝ ι), xs 0 = x₀ →
      (∀ t < T, xs (t + 1) = boxMirrorStep b ηX (xs t) (gs t)) →
      ∑ t ∈ R, ⟪gs t, xs t - u.fst⟫_ℝ ≤ supX / ηX + (1 / 2 : ℝ) * ηX * ∑ t ∈ R, ‖gs t‖ ^ 2 :=
    fun gs xs x0 hxs ↦ hdiv hηX_pos (by
      rw [Finset.mul_sum]; simp_rw [← real_inner_smul_left]
      exact (sum_boxMirrorStep_inner_le hb ηX xs gs T hxs hu.1).trans (x0 ▸
        (add_le_add (le_csSup hbd ⟨u.fst, hu.1, rfl⟩) le_rfl).trans_eq (by ring)))
  have hx1 := hx_step gx x1 (by simp [x1, hzP 0 (Nat.zero_le T), z₀]) fun t ht ↦ by
    dsimp only [gx, gXP, x1]; simp [ht, (hstep t ht).1, smdStep_def]; rfl
  have hx2 := hx_step hx x2 (by simp [x2, hzhP 0 (Nat.zero_le T), smdGhost, z₀]) fun t ht ↦ by
    rw [show x2 (t + 1) = (zhP (t + 1)).fst from rfl, (hstep t ht).2, WithLp.toLp_fst]
  have hy_step : ∀ (gs : ℕ → κ → ℝ) (ys : ℕ → EuclideanSpace ℝ κ) (c : ℝ),
      ys 0 = uniformEuclidSimplex κ → (ys 0 ∈ euclidSimplex κ → (∀ j, 0 < ys 0 j) →
        ∑ t ∈ R, ∑ j : κ, (ηY * gs t j) * (ys t j - u.snd j) ≤ simplexKLDiv (ys 0) u.snd +
          c * ηY ^ 2 * ∑ t ∈ R, simplexLocalNormSq (WithLp.ofLp (ys t)) (gs t)) →
      ∑ t ∈ R, ∑ j : κ, gs t j * (ys t j - u.snd j) ≤ Real.log (Fintype.card κ) / ηY +
        c * ηY * ∑ t ∈ R, simplexLocalNormSq (WithLp.ofLp (ys t)) (gs t) :=
    fun gs ys c y0 hreg ↦ hdiv hηY_pos ((show ηY * ∑ t ∈ R, ∑ j : κ, gs t j * (ys t j - u.snd j)
      = ∑ t ∈ R, ∑ j : κ, (ηY * gs t j) * (ys t j - u.snd j) by
        simp_rw [Finset.mul_sum, ← mul_assoc]).trans_le
      ((hreg (y0 ▸ uniformEuclidSimplex_mem) (fun j ↦ y0 ▸ uniformEuclidSimplex_pos j)).trans
        (y0 ▸ add_le_add (simplexKLDiv_uniform_le_log_card hu.2) le_rfl)))
  have hy1 := hy_step gy y1 (3 / 5) (by simp [y1, hzP 0 (Nat.zero_le T), z₀]) fun h0 hp ↦
    sum_simplexMirrorStep_inner_le_half ηY y1 gy T h0 hp (fun t ht ↦ by
      dsimp only [gy, gYP, y1]; simp [ht, (hstep t ht).1, smdStep_def]; rfl)
      (fun t ht ↦ (hae_h t (Finset.mem_range.mpr ht)).1) hu.2
  have hy2 := hy_step hy y2 (3 / 4) (by simp [y2, hzhP 0 (Nat.zero_le T), smdGhost, z₀])
    fun h0 hp ↦ sum_simplexMirrorStep_inner_le_one ηY y2 hy T h0 hp (fun t ht ↦ by
      rw [show y2 (t + 1) = (zhP (t + 1)).snd from rfl, (hstep t ht).2, WithLp.toLp_snd])
      (fun t ht ↦ (hae_h t (Finset.mem_range.mpr ht)).2) hu.2
  have hre : ∑ t ∈ R, ⟪minmaxSaddleOp f (zP t), zP t - u⟫_ℝ = (∑ t ∈ R, ⟪gx t, x1 t - u.fst⟫_ℝ) +
      (∑ t ∈ R, ⟪hx t, x2 t - u.fst⟫_ℝ) + (∑ t ∈ R, ⟪hx t, x1 t - x2 t⟫_ℝ) +
      (∑ t ∈ R, ∑ j : κ, gy t j * (y1 t j - u.snd j)) + (∑ t ∈ R, ∑ j : κ, hy t j *
      (y2 t j - u.snd j)) + (∑ t ∈ R, ∑ j : κ, hy t j * (y1 t j - y2 t j)) := by
    rw [Finset.sum_congr rfl fun t ht ↦ by
      have hlt := Finset.mem_range.mp ht
      have hgx : (minmaxSaddleOp f (zP t)).fst = gx t + hx t := by simp [gx, hx, hlt]; abel
      have hy_in : ⟪(minmaxSaddleOp f (zP t)).snd, y1 t - u.snd⟫_ℝ = ∑ j : κ, (gy t j *
          (y1 t j - u.snd j) + (hy t j * (y2 t j - u.snd j) + hy t j * (y1 t j - y2 t j))) := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [PiLp.sub_apply, Real.inner_apply, show (minmaxSaddleOp f (zP t)).snd j =
            gy t j + hy t j by simp [gy, hy, hlt]; ring]; ring
      change ⟪(minmaxSaddleOp f (zP t)).fst, x1 t - u.fst⟫_ℝ +
        ⟪(minmaxSaddleOp f (zP t)).snd, y1 t - u.snd⟫_ℝ = _
      rw [hgx, inner_add_left, show ⟪hx t, x1 t - u.fst⟫_ℝ = ⟪hx t, x2 t - u.fst⟫_ℝ +
        ⟪hx t, x1 t - x2 t⟫_ℝ by rw [← inner_add_right]; congr 1; abel, hy_in]]
    simp_rw [Finset.sum_add_distrib]; ring
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg T))
  rw [hre]; linarith [show (1 / 2 : ℝ) * ηX * ∑ t ∈ R, ‖gx t‖ ^ 2 + (1 / 2 : ℝ) * ηX *
      ∑ t ∈ R, ‖hx t‖ ^ 2 = (ηX / 2) * ∑ t ∈ R, (‖gx t‖ ^ 2 + ‖hx t‖ ^ 2) by
      rw [Finset.sum_add_distrib]; ring,
    show (3 / 5 : ℝ) * ηY * ∑ t ∈ R, simplexLocalNormSq (WithLp.ofLp (y1 t)) (gy t) +
      (3 / 4 : ℝ) * ηY * ∑ t ∈ R, simplexLocalNormSq (WithLp.ofLp (y2 t)) (hy t) = ∑ t ∈ R,
      ((3 / 5 : ℝ) * ηY * simplexLocalNormSq (WithLp.ofLp (y1 t)) (gy t) + (3 / 4 : ℝ) * ηY *
        simplexLocalNormSq (WithLp.ofLp (y2 t)) (hy t)) by simp_rw [Finset.sum_add_distrib,
      ← Finset.mul_sum], show supX / ηX + supX / ηX = (2 / ηX) * supX by ring,
    show Real.log (Fintype.card κ) / ηY + Real.log (Fintype.card κ) / ηY =
      (2 / ηY) * Real.log (Fintype.card κ) by ring]
end GhostAndMartingaleHelpers
section StepVarianceHelpers
variable {ι κ : Type*} {Ξ : Type u} [Fintype ι] [Fintype κ] [Nonempty κ] [MeasurableSpace Ξ]
private lemma norm_linfBox_le {b : ℝ} {v : EuclideanSpace ℝ ι} (hv : v ∈ linfBox ι b) :
    ‖v‖ ≤ √((Fintype.card ι : ℝ) * b ^ 2) := by
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  rw [Real.norm_eq_abs]; exact sq_le_sq'
    (by linarith [abs_nonneg (v.ofLp i), mem_linfBox_iff.mp hv i]) (mem_linfBox_iff.mp hv i)
omit [Fintype ι] [Nonempty κ] in
private lemma smd_step_nn_le (kern : Kernel (ZSpace ι κ) Ξ) [IsMarkovKernel kern] (b ηX ηY : ℝ)
    {gX : GX ι κ Ξ} {gY : GY ι κ Ξ} (hgX : Measurable (Function.uncurry gX))
    (hgY : Measurable (Function.uncurry gY)) (z₀ : ZSpace ι κ) {T t : ℕ} (hlt : t < T)
    (v : ℝ) {ψ : SMDHistory Ξ t × Ξ → ℝ} (hm : Measurable ψ)
    (hi : ∀ h_t, Integrable (fun ξ ↦ ψ (h_t, ξ)) (kern (smdIterates b ηX ηY gX gY z₀ t h_t)))
    (hle : ∀ h_t, ∫ ξ, ψ (h_t, ξ) ∂(kern (smdIterates b ηX ηY gX gY z₀ t h_t)) ≤ v)
    (hnn : ∀ p, 0 ≤ ψ p) :
    Integrable (fun h ↦ ψ (smdPair hlt h)) (smdRolloutMeasure kern b ηX ηY gX gY z₀ T) ∧
      ∫ h, ψ (smdPair hlt h) ∂(smdRolloutMeasure kern b ηX ηY gX gY z₀ T) ≤ v :=
  let ⟨hiT, heq⟩ := int_step_roll kern b ηX ηY hgX hgY z₀ hlt ψ hm v hi fun h_t ↦
    (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦
      Real.norm_of_nonneg (hnn (h_t, ξ)))).trans_le (hle h_t)
  ⟨hiT, heq.trans_le ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun h_t ↦
    integral_nonneg fun ξ ↦ hnn (h_t, ξ)) (integrable_const v)
    (Filter.Eventually.of_forall hle)).trans_eq (int_const_prob _ _))⟩
omit [Fintype ι] [Nonempty κ] in
private lemma smd_step_zero (kern : Kernel (ZSpace ι κ) Ξ) [IsMarkovKernel kern] (b ηX ηY : ℝ)
    {gX : GX ι κ Ξ} {gY : GY ι κ Ξ} (hgX : Measurable (Function.uncurry gX))
    (hgY : Measurable (Function.uncurry gY)) (z₀ : ZSpace ι κ) {T t : ℕ} (hlt : t < T)
    (C : ℝ) {ψ : SMDHistory Ξ t × Ξ → ℝ} (hm : Measurable ψ)
    (hc : ∀ h_t, Integrable (fun ξ ↦ ψ (h_t, ξ)) (kern (smdIterates b ηX ηY gX gY z₀ t h_t)) ∧
      ∫ ξ, ψ (h_t, ξ) ∂(kern (smdIterates b ηX ηY gX gY z₀ t h_t)) = 0 ∧
      ∫ ξ, ‖ψ (h_t, ξ)‖ ∂(kern (smdIterates b ηX ηY gX gY z₀ t h_t)) ≤ C) :
    Integrable (fun h ↦ ψ (smdPair hlt h)) (smdRolloutMeasure kern b ηX ηY gX gY z₀ T) ∧
      ∫ h, ψ (smdPair hlt h) ∂(smdRolloutMeasure kern b ηX ηY gX gY z₀ T) = 0 :=
  let ⟨hi, he⟩ := int_step_roll kern b ηX ηY hgX hgY z₀ hlt ψ hm C (fun h_t ↦ (hc h_t).1)
    (fun h_t ↦ (hc h_t).2.2)
  ⟨hi, he.trans (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun h_t ↦ (hc h_t).2.1))⟩
private lemma smd_primal_step_props {b : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f) (kern : Kernel (ZSpace ι κ) Ξ) [IsMarkovKernel kern]
    {gX : GX ι κ Ξ} {gY : GY ι κ Ξ} (hgX : Measurable (Function.uncurry gX))
    (hgY : Measurable (Function.uncurry gY)) (ηX ηY : ℝ) {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ∈ linfBox ι b) (vX : ℝ) {T t : ℕ} (hlt : t < T) (hestX : ∀ z ∈ minmaxDomain ι κ b,
      IsBoundedEstimator (kern z) (gX z) (minmaxSaddleOp f z).fst vX) :
    let z₀ := smdInit (κ := κ) x₀; let μT := smdRolloutMeasure kern b ηX ηY gX gY z₀ T
    let gx := fun h ↦ gXP b ηX ηY gX gY z₀ h t; let hx := fun h ↦ hXP b ηX ηY f gX gY z₀ h t
    (Integrable (fun h ↦ ‖gx h‖ ^ 2) μT ∧ Integrable (fun h ↦ ‖hx h‖ ^ 2) μT ∧
      ∫ h, ‖gx h‖ ^ 2 ∂μT ≤ vX ∧ ∫ h, ‖hx h‖ ^ 2 ∂μT ≤ vX) ∧
    (Integrable (fun h ↦ ⟪hx h, (zAt b ηX ηY gX gY z₀ h t).fst -
        (zhAt b ηX ηY f gX gY z₀ h t).fst⟫_ℝ) μT ∧ ∫ h, ⟪hx h, (zAt b ηX ηY gX gY z₀ h t).fst -
        (zhAt b ηX ηY f gX gY z₀ h t).fst⟫_ℝ ∂μT = 0) := by
  have hb := (isLinfL1ConvexConcaveProblem_iff.mp hf).1; let z₀ := smdInit (κ := κ) x₀
  let zt := smdIterates b ηX ηY gX gY z₀ t
  have hz_mem := fun h_t ↦ (smdIterates_mem_minmaxDomain hb ηX ηY gX gY hx₀ t h_t).1
  have hzt : Measurable (fun p : SMDHistory Ξ t × Ξ ↦ zt p.1) :=
    (measurable_smdIterates b ηX ηY hgX hgY z₀ t).comp measurable_fst
  have hbnd := fun h_t ↦ isBoundedEstimator_iff.mp (hestX _ (hz_mem h_t))
  have h1 := smd_step_nn_le kern b ηX ηY hgX hgY z₀ hlt vX
    ((continuous_norm.pow 2).measurable.comp (hgX.comp (hzt.prodMk measurable_snd)))
    (fun h_t ↦ (hbnd h_t).2.2.1) (fun h_t ↦ (hbnd h_t).2.2.2.2) fun _ ↦ sq_nonneg _
  have h2 := smd_step_nn_le kern b ηX ηY hgX hgY z₀ hlt vX
    ((continuous_norm.pow 2).measurable.comp (mHatG b ηX ηY hf hgX hgY z₀ t).1)
    (fun h_t ↦ (int_norm_sub_sq_le (hestX _ (hz_mem h_t))).1)
    (fun h_t ↦ (int_norm_sub_sq_le (hestX _ (hz_mem h_t))).2.1) fun _ ↦ sq_nonneg _
  let Δx := fun h_t ↦ (zt h_t).fst - (smdGhost b ηX ηY f gX gY z₀ t h_t).fst
  have h3 := smd_step_zero kern b ηX ηY hgX hgY z₀ hlt
    (2 * √((Fintype.card ι : ℝ) * b ^ 2) * (2 * √vX)) (ψ := fun p : SMDHistory Ξ t × Ξ ↦
      ⟪(minmaxSaddleOp f (zt p.1)).fst - gX (zt p.1) p.2, Δx p.1⟫_ℝ)
    (continuous_inner.measurable.comp ((mHatG b ηX ηY hf hgX hgY z₀ t).1.prodMk ((mZFst hzt).sub
      (mZFst ((mGhost b ηX ηY hf hgX hgY z₀ t).comp (measurable_fst (β := Ξ))))))) fun h_t ↦ by
    obtain ⟨_, hg_int, _, hg_eq, _⟩ := hbnd h_t
    have hd_int := (integrable_const (minmaxSaddleOp f (zt h_t)).fst).sub hg_int
    have hψ_i : Integrable (fun ξ ↦ ⟪(minmaxSaddleOp f (zt h_t)).fst - gX (zt h_t) ξ, Δx h_t⟫_ℝ)
        (kern (zt h_t)) := by
      simpa only [innerSL_apply_apply, real_inner_comm _ (Δx h_t), Pi.sub_apply] using
        (innerSL ℝ (Δx h_t)).integrable_comp hd_int
    have hΔx_bd : ‖Δx h_t‖ ≤ 2 * √((Fintype.card ι : ℝ) * b ^ 2) := by
      linarith [norm_sub_le (zt h_t).fst (smdGhost b ηX ηY f gX gY z₀ t h_t).fst,
        norm_linfBox_le (mem_minmaxDomain_iff.mp (hz_mem h_t)).1,
        norm_linfBox_le (mem_minmaxDomain_iff.mp (ghost_mem hb ηX ηY f gX gY hx₀ t h_t).1).1]
    have hzero : ∫ ξ, ⟪(minmaxSaddleOp f (zt h_t)).fst - gX (zt h_t) ξ, Δx h_t⟫_ℝ
        ∂(kern (zt h_t)) = 0 := by
      have hs := integral_sub (integrable_const (minmaxSaddleOp f (zt h_t)).fst) hg_int
      dsimp only [zt] at hs ⊢; rw [integral_const, probReal_univ, one_smul, hg_eq, sub_self] at hs
      exact (congrArg _ (funext fun _ ↦ real_inner_comm _ _)).trans (((innerSL ℝ (Δx h_t))
        |>.integral_comp_comm hd_int).trans (by rw [show ∫ x, ((fun _ : Ξ ↦ (minmaxSaddleOp f
          (smdIterates b ηX ηY gX gY z₀ t h_t)).fst) - gX (smdIterates b ηX ηY gX gY z₀ t h_t)) x
          ∂(kern _) = 0 from hs, map_zero]))
    exact ⟨hψ_i, hzero, (integral_mono hψ_i.norm (hd_int.norm.mul_const _) fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        hΔx_bd (norm_nonneg _))).trans (by
      rw [integral_mul_const]; exact (mul_le_mul_of_nonneg_right (int_norm_sub_sq_le
        (hestX _ (hz_mem h_t))).2.2 (by positivity)).trans_eq (by ring))⟩
  dsimp only [smdPair, zAt, zhAt, gXP, hXP, zt, hlt, hlt.le, ↓reduceDIte] at h1 h2 h3 ⊢
  simp only [hlt, hlt.le, ↓reduceDIte]; exact ⟨⟨h1.1, h2.1, h1.2, h2.2⟩, h3⟩
private lemma smd_dual_step_props {b : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f) (kern : Kernel (ZSpace ι κ) Ξ) [IsMarkovKernel kern]
    {gX : GX ι κ Ξ} {gY : GY ι κ Ξ} (hgX : Measurable (Function.uncurry gX))
    (hgY : Measurable (Function.uncurry gY)) (ηX ηY : ℝ) {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ∈ linfBox ι b) (M vY : ℝ) {T t : ℕ} (hlt : t < T) (hestY : ∀ z ∈ minmaxDomain ι κ b,
      IsSimplexBoundedEstimator (kern z) (gY z) (WithLp.ofLp (minmaxSaddleOp f z).snd) M vY) :
    let z₀ := smdInit (κ := κ) x₀; let μT := smdRolloutMeasure kern b ηX ηY gX gY z₀ T
    let zP := fun h ↦ zAt b ηX ηY gX gY z₀ h t; let zhP := fun h ↦ zhAt b ηX ηY f gX gY z₀ h t
    let gy := fun h ↦ gYP b ηX ηY gX gY z₀ h t; let hy := fun h ↦ hYP b ηX ηY f gX gY z₀ h t
    (Integrable (fun h ↦ simplexLocalNormSq (WithLp.ofLp (zP h).snd) (gy h)) μT ∧
      Integrable (fun h ↦ simplexLocalNormSq (WithLp.ofLp (zhP h).snd) (hy h)) μT ∧
      ∫ h, simplexLocalNormSq (WithLp.ofLp (zP h).snd) (gy h) ∂μT ≤ vY ∧
      ∫ h, simplexLocalNormSq (WithLp.ofLp (zhP h).snd) (hy h) ∂μT ≤ vY) ∧
    (Integrable (fun h ↦ ∑ j : κ, hy h j * ((zP h).snd j - (zhP h).snd j)) μT ∧
      ∫ h, ∑ j : κ, hy h j * ((zP h).snd j - (zhP h).snd j) ∂μT = 0) := by
  have hb := (isLinfL1ConvexConcaveProblem_iff.mp hf).1; let z₀ := smdInit (κ := κ) x₀
  let zt := smdIterates b ηX ηY gX gY z₀ t; let zhat := smdGhost b ηX ηY f gX gY z₀ t
  have hz_mem := fun h_t ↦ (smdIterates_mem_minmaxDomain hb ηX ηY gX gY hx₀ t h_t).1
  have hw_z := fun h_t ↦ mem_euclidSimplex_iff.mp (mem_minmaxDomain_iff.mp (hz_mem h_t)).2
  have hw_hat := fun h_t ↦
    mem_euclidSimplex_iff.mp (mem_minmaxDomain_iff.mp (ghost_mem hb ηX ηY f gX gY hx₀ t h_t).1).2
  have hzt : Measurable (fun p : SMDHistory Ξ t × Ξ ↦ zt p.1) :=
    (measurable_smdIterates b ηX ηY hgX hgY z₀ t).comp measurable_fst
  have hzhat : Measurable (fun p : SMDHistory Ξ t × Ξ ↦ zhat p.1) :=
    (mGhost b ηX ηY hf hgX hgY z₀ t).comp measurable_fst
  have mLoc : ∀ {s : SMDHistory Ξ t → ZSpace ι κ} {g : SMDHistory Ξ t × Ξ → κ → ℝ},
      (Measurable fun p : SMDHistory Ξ t × Ξ ↦ s p.1) → Measurable g → Measurable (fun p ↦
        simplexLocalNormSq (WithLp.ofLp (s p.1).snd) (g p)) := fun hms hg ↦ by
    simp_rw [simplexLocalNormSq_apply]; exact Finset.measurable_sum _ fun j _ ↦
      (mCoord (mZSnd hms) j).mul (((measurable_pi_apply j).comp hg).pow_const 2)
  have hloc_nn : ∀ {s : SMDHistory Ξ t → ZSpace ι κ} (_ : ∀ h_t, IsProbDist (s h_t).snd.ofLp)
      (g : SMDHistory Ξ t × Ξ → κ → ℝ) (p : SMDHistory Ξ t × Ξ),
      0 ≤ simplexLocalNormSq (WithLp.ofLp (s p.1).snd) (g p) := fun hs _ p ↦ by
    rw [simplexLocalNormSq_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hs p.1).nonneg j) (sq_nonneg _)
  have hbnd := fun h_t ↦ isSimplexBoundedEstimator_iff.mp (hestY _ (hz_mem h_t))
  have h1 := smd_step_nn_le kern b ηX ηY hgX hgY z₀ hlt vY (mLoc hzt (hgY.comp (hzt.prodMk
    measurable_snd))) (fun h_t ↦ ((hbnd h_t).2.2.2.2 _ (hw_z h_t)).1)
    (fun h_t ↦ ((hbnd h_t).2.2.2.2 _ (hw_z h_t)).2) (hloc_nn hw_z _)
  have h2 := smd_step_nn_le kern b ηX ηY hgX hgY z₀ hlt vY (ψ := fun p : SMDHistory Ξ t × Ξ ↦
      simplexLocalNormSq (WithLp.ofLp (zhat p.1).snd) fun j ↦
        (minmaxSaddleOp f (zt p.1)).snd j - gY (zt p.1) p.2 j)
    (mLoc hzhat (mHatG b ηX ηY hf hgX hgY z₀ t).2)
    (fun h_t ↦ (int_localNormSq_sub_le (hestY _ (hz_mem h_t)) (hw_hat h_t)).1)
    (fun h_t ↦ (int_localNormSq_sub_le (hestY _ (hz_mem h_t)) (hw_hat h_t)).2) (hloc_nn hw_hat _)
  let Δy : SMDHistory Ξ t → κ → ℝ := fun h_t j ↦ (zt h_t).snd j - (zhat h_t).snd j
  have h3 := smd_step_zero kern b ηX ηY hgX hgY z₀ hlt (4 * (Fintype.card κ : ℝ) * M)
    (ψ := fun p : SMDHistory Ξ t × Ξ ↦ ∑ j : κ,
      ((minmaxSaddleOp f (zt p.1)).snd j - gY (zt p.1) p.2 j) * Δy p.1 j)
    (Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply j).comp (mHatG b ηX ηY hf hgX hgY
      z₀ t).2).mul ((mCoord (mZSnd hzt) j).sub (mCoord (mZSnd hzhat) j)))
    fun h_t ↦ by
      obtain ⟨_, hg_int, hg_eq, hbd, _⟩ := hbnd h_t; have hp := fun j ↦ proj_int_eq hg_int hg_eq j
      have hj_int := fun j : κ ↦ (integrable_const ((minmaxSaddleOp f (zt h_t)).snd j)).sub
        (hp j).1
      have hψ_i : Integrable (fun ξ ↦ ∑ j : κ, ((minmaxSaddleOp f (zt h_t)).snd j -
          gY (zt h_t) ξ j) * Δy h_t j) (kern (zt h_t)) :=
        integrable_finsetSum _ fun j _ ↦ (hj_int j).mul_const (Δy h_t j)
      refine ⟨hψ_i, (integral_finsetSum Finset.univ fun j _ ↦ (hj_int j).mul_const
        (Δy h_t j)).trans (Finset.sum_eq_zero fun j _ ↦ ?_), (integral_mono_ae hψ_i.norm
          (integrable_const (4 * (Fintype.card κ : ℝ) * M)) ?_).trans_eq (int_const_prob _ _)⟩
      · have hs : ∫ ξ, ((minmaxSaddleOp f (zt h_t)).snd j - gY (zt h_t) ξ j) ∂(kern (zt h_t)) =
            0 := (integral_sub (integrable_const _) (hp j).1).trans
          (by dsimp only [zt]; rw [int_const_prob, (hp j).2, sub_self])
        exact (integral_mul_const (Δy h_t j) fun ξ ↦
          (minmaxSaddleOp f (zt h_t)).snd j - gY (zt h_t) ξ j).trans (by rw [hs, zero_mul])
      · have hgy := saddle_snd_abs_le (hestY _ (hz_mem h_t))
        filter_upwards [hbd] with ξ hξ; rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (f := fun j ↦
          |((minmaxSaddleOp f (zt h_t)).snd j - gY (zt h_t) ξ j) * Δy h_t j|)
          (g := fun _ ↦ 4 * M) fun j _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring))
        have hΔy : |Δy h_t j| ≤ 2 := abs_le.mpr
          ⟨by linarith [(hw_z h_t).nonneg j, (hw_hat h_t).le_one j],
           by linarith [(hw_hat h_t).nonneg j, (hw_z h_t).le_one j]⟩
        have hgj : |gY (zt h_t) ξ j| ≤ M := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (gY (zt h_t) ξ) j).trans hξ
        have hM : 0 ≤ M := (abs_nonneg _).trans hgj
        rw [abs_mul]
        exact (mul_le_mul ((abs_sub _ _).trans (add_le_add (hgy j) hgj)) hΔy
          (abs_nonneg _) (by linarith)).trans_eq (by ring)
  dsimp only [smdPair, zAt, zhAt, gYP, hYP, zt, zhat, hlt, hlt.le, ↓reduceDIte] at h1 h2 h3 ⊢
  simp only [hlt, hlt.le, ↓reduceDIte]; exact ⟨⟨h1.1, h2.1, h1.2, h2.2⟩, h3⟩
private lemma smd_ae_dual_step_norm_le {b : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f) (kern : Kernel (ZSpace ι κ) Ξ) [IsMarkovKernel kern]
    {gX : GX ι κ Ξ} {gY : GY ι κ Ξ} (hgX : Measurable (Function.uncurry gX))
    (hgY : Measurable (Function.uncurry gY)) (ηX ηY : ℝ) {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ∈ linfBox ι b) {ε vY : ℝ} (hε : 0 < ε) (hvY : 0 < vY) (hηY_pos : 0 < ηY)
    (hηY_le : ηY ≤ ε / (4 * vY)) {T : ℕ} (hestY : ∀ z ∈ minmaxDomain ι κ b,
      IsSimplexBoundedEstimator (kern z) (gY z) (WithLp.ofLp (minmaxSaddleOp f z).snd)
        (2 * vY / ε) vY) :
    let z₀ := smdInit (κ := κ) x₀
    ∀ᵐ h ∂(smdRolloutMeasure kern b ηX ηY gX gY z₀ T), ∀ t ∈ Finset.range T,
      ‖ηY • gYP b ηX ηY gX gY z₀ h t‖ ≤ 1 / 2 ∧ ‖ηY • hYP b ηX ηY f gX gY z₀ h t‖ ≤ 1 := by
  have hb := (isLinfL1ConvexConcaveProblem_iff.mp hf).1; let z₀ := smdInit (κ := κ) x₀
  refine (eventually_all_finset (Finset.range T)).mpr fun t ht ↦ ?_
  have hlt := Finset.mem_range.mp ht; let zt := smdIterates b ηX ηY gX gY z₀ t
  have hzt : Measurable (fun p : SMDHistory Ξ t × Ξ ↦ zt p.1) :=
    (measurable_smdIterates b ηX ηY hgX hgY z₀ t).comp measurable_fst
  have hPm : MeasurableSet {p : SMDHistory Ξ t × Ξ | ‖ηY • gY (zt p.1) p.2‖ ≤ 1 / 2 ∧
      ‖ηY • fun j ↦ (minmaxSaddleOp f (zt p.1)).snd j - gY (zt p.1) p.2 j‖ ≤ 1} :=
    (isClosed_Iic.measurableSet.preimage (continuous_norm.measurable.comp
      ((continuous_const_smul ηY).measurable.comp (hgY.comp (hzt.prodMk measurable_snd))))).inter
    (isClosed_Iic.measurableSet.preimage (continuous_norm.measurable.comp
      ((continuous_const_smul ηY).measurable.comp (mHatG b ηX ηY hf hgX hgY z₀ t).2)))
  have hpair := ae_prefix_roll kern b ηX ηY gX gY z₀ (Nat.succ_le_of_lt hlt) hPm
    (by rw [smdRolloutMeasure_succ]; refine Measure.ae_compProd_of_ae_ae hPm
          (Filter.Eventually.of_forall fun h_t ↦ by
            rw [smdStepKernel_apply kern b ηX ηY hgX hgY z₀ t h_t]
            have hz := (smdIterates_mem_minmaxDomain hb ηX ηY gX gY hx₀ t h_t).1
            have hgy := saddle_snd_abs_le (hestY _ hz)
            filter_upwards [(isSimplexBoundedEstimator_iff.mp (hestY _ hz)).2.2.2.1] with ξ hξ
            have h1 : ηY * (2 * vY / ε) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hηY_le
              (by positivity)).trans_eq (by field_simp [hε.ne', hvY.ne']; ring)
            refine ⟨(norm_smul ηY _).trans_le (by
                rw [Real.norm_eq_abs, abs_of_pos hηY_pos]
                exact (mul_le_mul_of_nonneg_left hξ hηY_pos.le).trans h1),
              (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
                rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hηY_pos]
                have hj2 : |gY (zt h_t) ξ j| ≤ 2 * vY / ε := by
                  simpa [Real.norm_eq_abs] using (norm_le_pi_norm (gY _ ξ) j).trans hξ
                exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hgy j) hj2))
                  hηY_pos.le).trans (by linarith)⟩))
  filter_upwards [hpair] with h hh; rw [← smdPair_eq hlt h] at hh
  simpa only [smdPair, zAt, gYP, hYP, hlt, hlt.le, ↓reduceDIte] using hh
end StepVarianceHelpers
/-- General quantitative expected duality-gap bound for stochastic mirror descent (`main.tex`
lines 868–916), parameterized by an arbitrary starting point `x₀ ∈ linfBox ι b` and uniform
simplex initialization `y₀ = uniformEuclidSimplex κ`. -/
theorem expected_minmaxGap_smdOutput_general_le
    {ι κ : Type*} {Ξ : Type u} [Fintype ι] [Fintype κ] [Nonempty κ] [MeasurableSpace Ξ]
    {b : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f)
    (kern : Kernel (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) Ξ) [IsMarkovKernel kern]
    {gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι}
    {gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ)}
    (hgX : Measurable (Function.uncurry gTilX)) (hgY : Measurable (Function.uncurry gTilY))
    {ε vX vY ηX ηY : ℝ} (hε : 0 < ε) (hvY : 0 < vY) (hηX_pos : 0 < ηX)
    (hηY_pos : 0 < ηY) (hηY_le : ηY ≤ ε / (4 * vY))
    (hestX : ∀ z ∈ minmaxDomain ι κ b,
      IsBoundedEstimator (kern z) (gTilX z) (minmaxSaddleOp f z).fst vX)
    (hestY : ∀ z ∈ minmaxDomain ι κ b, IsSimplexBoundedEstimator (kern z) (gTilY z)
      (WithLp.ofLp (minmaxSaddleOp f z).snd) (2 * vY / ε) vY)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ linfBox ι b) {T : ℕ} (hT : 1 ≤ T) :
    Integrable (fun h ↦ minmaxGap b f (smdOutput b ηX ηY gTilX gTilY (WithLp.toLp 2
        (x₀, uniformEuclidSimplex κ)) T h)) (smdRolloutMeasure kern b ηX ηY gTilX gTilY
        (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) T) ∧
    ∫ h, minmaxGap b f (smdOutput b ηX ηY gTilX gTilY (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ))
        T h) ∂(smdRolloutMeasure kern b ηX ηY gTilX gTilY
          (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) T) ≤
      (2 / (ηX * (T : ℝ))) * sSup (euclidBregmanDiv x₀ '' linfBox ι b) + ηX * vX +
        (2 * Real.log (Fintype.card κ)) / (ηY * (T : ℝ)) + (27 / 20 : ℝ) * ηY * vY := by
  set z₀ := smdInit (κ := κ) x₀; set μT := smdRolloutMeasure kern b ηX ηY gTilX gTilY z₀ T
  refine ⟨integrable_minmaxGap_smdOutput kern hf ηX ηY hgX hgY hx₀ hT, ?_⟩
  let zP := zAt (T := T) b ηX ηY gTilX gTilY z₀; let zhP := zhAt (T := T) b ηX ηY f gTilX gTilY z₀
  let gx := gXP (T := T) b ηX ηY gTilX gTilY z₀; let hx := hXP (T := T) b ηX ηY f gTilX gTilY z₀
  let gy := gYP (T := T) b ηX ηY gTilX gTilY z₀; let hy := hYP (T := T) b ηX ηY f gTilX gTilY z₀
  have hXp := fun t (ht : t ∈ Finset.range T) ↦
    smd_primal_step_props hf kern hgX hgY ηX ηY hx₀ vX (Finset.mem_range.mp ht) hestX
  have hYp := fun t (ht : t ∈ Finset.range T) ↦
    smd_dual_step_props hf kern hgX hgY ηX ηY hx₀ (2 * vY / ε) vY (Finset.mem_range.mp ht) hestY
  let c₀ := (2 / ηX) * sSup (euclidBregmanDiv x₀ '' linfBox ι b) +
    (2 / ηY) * Real.log (Fintype.card κ)
  let term : ℕ → SMDHistory Ξ T → ℝ := fun t h ↦ (ηX / 2) * (‖gx h t‖ ^ 2 + ‖hx h t‖ ^ 2) +
    ⟪hx h t, (zP h t).fst - (zhP h t).fst⟫_ℝ + ((3 / 5 : ℝ) * ηY * simplexLocalNormSq
      (WithLp.ofLp (zP h t).snd) (gy h t) + (3 / 4 : ℝ) * ηY * simplexLocalNormSq
      (WithLp.ofLp (zhP h t).snd) (hy h t)) + ∑ j : κ, hy h t j * ((zP h t).snd j -
      (zhP h t).snd j)
  have hterm_i : ∀ t ∈ Finset.range T, Integrable (term t) μT := fun t ht ↦
    ((((hXp t ht).1.1.add (hXp t ht).1.2.1).const_mul (ηX / 2)).add (hXp t ht).2.1).add
      (((hYp t ht).1.1.const_mul ((3 / 5 : ℝ) * ηY)).add
        ((hYp t ht).1.2.1.const_mul ((3 / 4 : ℝ) * ηY))) |>.add (hYp t ht).2.1
  have hterm_bd : ∀ t ∈ Finset.range T, ∫ h, term t h ∂μT ≤ ηX * vX + (27 / 20 : ℝ) * ηY * vY :=
    fun t ht ↦ by
      obtain ⟨⟨hgxi, hhxi, hgx_le, hhx_le⟩, hxi, hxe⟩ := hXp t ht
      obtain ⟨⟨hgyi, hhyi, hgy_le, hhy_le⟩, hyi, hye⟩ := hYp t ht
      have hterm_eq : ∫ h, term t h ∂μT =
        (ηX / 2) * (∫ h, ‖gx h t‖ ^ 2 ∂μT + ∫ h, ‖hx h t‖ ^ 2 ∂μT) +
          (3 / 5 : ℝ) * ηY * ∫ h, simplexLocalNormSq (WithLp.ofLp (zP h t).snd) (gy h t) ∂μT +
          (3 / 4 : ℝ) * ηY *
            ∫ h, simplexLocalNormSq (WithLp.ofLp (zhP h t).snd) (hy h t) ∂μT := by
        dsimp only [term]
        have h1 := integral_add ((hgxi.add hhxi).const_mul (ηX / 2)) hxi
        have h2 := integral_add
          (hgyi.const_mul ((3 / 5 : ℝ) * ηY)) (hhyi.const_mul ((3 / 4 : ℝ) * ηY))
        have h3 := integral_add (((hgxi.add hhxi).const_mul (ηX / 2)).add hxi)
          ((hgyi.const_mul ((3 / 5 : ℝ) * ηY)).add (hhyi.const_mul ((3 / 4 : ℝ) * ηY)))
        have h4 := integral_add ((((hgxi.add hhxi).const_mul (ηX / 2)).add hxi).add
          ((hgyi.const_mul ((3 / 5 : ℝ) * ηY)).add (hhyi.const_mul ((3 / 4 : ℝ) * ηY)))) hyi
        erw [h4, h3, h1, h2, integral_const_mul, integral_add hgxi hhxi,
          integral_const_mul, integral_const_mul, hxe, hye]; ring
      rw [hterm_eq]
      linarith [mul_le_mul_of_nonneg_left (add_le_add hgx_le hhx_le) (by positivity : 0 ≤ ηX / 2),
        mul_le_mul_of_nonneg_left hgy_le (by positivity : 0 ≤ (3 / 5 : ℝ) * ηY),
        mul_le_mul_of_nonneg_left hhy_le (by positivity : 0 ≤ (3 / 4 : ℝ) * ηY)]
  have hi_sum := integrable_finsetSum _ hterm_i
  exact ((integral_mono_ae (integrable_minmaxGap_smdOutput kern hf ηX ηY hgX hgY hx₀ hT)
      (((integrable_const c₀).add hi_sum).const_mul (T : ℝ)⁻¹)
      ((smd_ae_dual_step_norm_le hf kern hgX hgY ηX ηY hx₀ hε hvY hηY_pos hηY_le hestY).mono
        fun h hh ↦ (smd_pathwise_bound hf ηX ηY hηX_pos hηY_pos gTilX gTilY hx₀ hT h hh).trans_eq
          (by dsimp only [term, c₀, zP, zhP, gx, hx, gy, hy]
              simp only [Pi.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum, mul_sub,
                Finset.sum_sub_distrib]; dsimp only [z₀]; ring))).trans
      ((by rw [integral_const_mul, integral_add (integrable_const c₀) hi_sum, int_const_prob,
          integral_finsetSum _ hterm_i] :
        ∫ h, (T : ℝ)⁻¹ * (c₀ + ∑ i ∈ Finset.range T, term i h) ∂μT =
          (T : ℝ)⁻¹ * (c₀ + ∑ i ∈ Finset.range T, ∫ a, term i a ∂μT)).le.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((Finset.sum_le_sum hterm_bd).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])))
          (inv_nonneg.mpr (Nat.cast_nonneg T))))).trans_eq
    (by dsimp only [c₀]; field_simp [(Nat.cast_pos.mpr hT).ne', hηX_pos.ne', hηY_pos.ne']; ring)
private lemma expected_minmaxGap_smdOutput_budget_le {ι κ : Type*} {Ξ : Type u} [Fintype ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace Ξ] {b : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ} (hf : IsLinfL1ConvexConcaveProblem b f)
    (kern : Kernel (ZSpace ι κ) Ξ) [IsMarkovKernel kern] {gTilX : GX ι κ Ξ} {gTilY : GY ι κ Ξ}
    (hgX : Measurable (Function.uncurry gTilX)) (hgY : Measurable (Function.uncurry gTilY))
    {ε vX vY ηX ηY cBreg : ℝ} (hε : 0 < ε) (hvX : 0 < vX) (hvY : 0 < vY) (hηX_pos : 0 < ηX)
    (hηX_le : ηX ≤ ε / (4 * vX)) (hηY_pos : 0 < ηY) (hηY_le : ηY ≤ ε / (4 * vY))
    (hcBreg : 0 ≤ cBreg) (hestX : ∀ z ∈ minmaxDomain ι κ b,
      IsBoundedEstimator (kern z) (gTilX z) (minmaxSaddleOp f z).fst vX)
    (hestY : ∀ z ∈ minmaxDomain ι κ b, IsSimplexBoundedEstimator (kern z) (gTilY z)
      (WithLp.ofLp (minmaxSaddleOp f z).snd) (2 * vY / ε) vY)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ linfBox ι b)
    (hBreg : ∀ x ∈ linfBox ι b, euclidBregmanDiv x₀ x ≤ cBreg * (Fintype.card ι : ℝ) * b ^ 2)
    {T : ℕ} (hT1 : 1 ≤ T) (hT : max (16 * (Fintype.card ι : ℝ) * b ^ 2 / (ε * ηX))
      (8 * Real.log (Fintype.card κ) / (ε * ηY)) ≤ (T : ℝ)) :
    Integrable (fun h ↦ minmaxGap b f (smdOutput b ηX ηY gTilX gTilY (smdInit x₀) T h))
      (smdRolloutMeasure kern b ηX ηY gTilX gTilY (smdInit x₀) T) ∧
    ∫ h, minmaxGap b f (smdOutput b ηX ηY gTilX gTilY (smdInit x₀) T h)
        ∂(smdRolloutMeasure kern b ηX ηY gTilX gTilY (smdInit x₀) T) ≤
      (cBreg / 8 + 1 / 4 + 1 / 4 + 27 / 80 : ℝ) * ε := by
  have ⟨hint, hgen⟩ := expected_minmaxGap_smdOutput_general_le hf kern hgX hgY hε hvY
    hηX_pos hηY_pos hηY_le hestX hestY hx₀ hT1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hTx := (div_le_iff₀ (mul_pos hε hηX_pos)).mp ((le_max_left _ _).trans hT)
  have hTy := (div_le_iff₀ (mul_pos hε hηY_pos)).mp ((le_max_right _ _).trans hT)
  have hsup : sSup (euclidBregmanDiv x₀ '' linfBox ι b) ≤
      cBreg * (Fintype.card ι : ℝ) * b ^ 2 :=
    csSup_le ((nonempty_linfBox (isLinfL1ConvexConcaveProblem_iff.mp hf).1).image
      (euclidBregmanDiv x₀)) fun y hy ↦ by rcases hy with ⟨x, hx, rfl⟩; exact hBreg x hx
  have ht1 : (2 / (ηX * (T : ℝ))) * sSup (euclidBregmanDiv x₀ '' linfBox ι b) ≤
      (cBreg / 8 : ℝ) * ε := (mul_le_mul_of_nonneg_left hsup (by positivity)).trans (by
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hηX_pos hT_pos)]
    nlinarith [mul_assoc ε ηX (T : ℝ)])
  have ht3 : (2 * Real.log (Fintype.card κ)) / (ηY * (T : ℝ)) ≤ ε / 4 := by
    rw [div_le_iff₀ (mul_pos hηY_pos hT_pos)]; nlinarith [mul_assoc ε ηY (T : ℝ)]
  exact ⟨hint, by dsimp only [smdInit] at *; linarith [mul_le_mul_of_nonneg_right hηX_le hvX.le,
    mul_le_mul_of_nonneg_right hηY_le hvY.le,
    show ε / (4 * vX) * vX = ε / 4 by field_simp [hvX.ne'],
    show ε / (4 * vY) * vY = ε / 4 by field_simp [hvY.ne']]⟩
/-- **Theorem 3 (`theorem:SMDconvergence`, `main.tex` lines 864–917)**:
At centered initialization `z₀ = (0, uniformEuclidSimplex κ)`, stochastic mirror descent with
step sizes `0 < ηX ≤ ε / (4 * vX)` and `0 < ηY ≤ ε / (4 * vY)` achieves expected duality gap
`≤ ε` for every horizon `T ≥ max (16 * |ι| * b ^ 2 / (ε * ηX)) (8 * log |κ| / (ε * ηY))`. -/
theorem expected_minmaxGap_smdOutput_le
    {ι κ : Type*} {Ξ : Type u} [Fintype ι] [Fintype κ] [Nonempty κ] [MeasurableSpace Ξ]
    {b : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f)
    (kern : Kernel (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) Ξ) [IsMarkovKernel kern]
    {gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι}
    {gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ)}
    (hgX : Measurable (Function.uncurry gTilX)) (hgY : Measurable (Function.uncurry gTilY))
    {ε vX vY ηX ηY : ℝ} (hε : 0 < ε) (hvX : 0 < vX) (hvY : 0 < vY) (hηX_pos : 0 < ηX)
    (hηX_le : ηX ≤ ε / (4 * vX)) (hηY_pos : 0 < ηY) (hηY_le : ηY ≤ ε / (4 * vY))
    (hestX : ∀ z ∈ minmaxDomain ι κ b,
      IsBoundedEstimator (kern z) (gTilX z) (minmaxSaddleOp f z).fst vX)
    (hestY : ∀ z ∈ minmaxDomain ι κ b, IsSimplexBoundedEstimator (kern z) (gTilY z)
      (WithLp.ofLp (minmaxSaddleOp f z).snd) (2 * vY / ε) vY)
    {T : ℕ} (hT1 : 1 ≤ T) (hT : max (16 * (Fintype.card ι : ℝ) * b ^ 2 / (ε * ηX))
      (8 * Real.log (Fintype.card κ) / (ε * ηY)) ≤ (T : ℝ)) :
    Integrable (fun h ↦ minmaxGap b f (smdOutput b ηX ηY gTilX gTilY (WithLp.toLp 2
        (0, uniformEuclidSimplex κ)) T h)) (smdRolloutMeasure kern b ηX ηY gTilX gTilY
        (WithLp.toLp 2 (0, uniformEuclidSimplex κ)) T) ∧
    ∫ h, minmaxGap b f (smdOutput b ηX ηY gTilX gTilY (WithLp.toLp 2 (0, uniformEuclidSimplex κ))
        T h) ∂(smdRolloutMeasure kern b ηX ηY gTilX gTilY
          (WithLp.toLp 2 (0, uniformEuclidSimplex κ)) T) ≤ ε :=
  have ⟨hint, hbd⟩ := expected_minmaxGap_smdOutput_budget_le hf kern hgX hgY hε hvX hvY hηX_pos
    hηX_le hηY_pos hηY_le (by norm_num) hestX hestY
    (zero_mem_linfBox (isLinfL1ConvexConcaveProblem_iff.mp hf).1)
    (fun _ hx ↦ euclidBregmanDiv_zero_left_le hx) hT1 hT
  ⟨hint, hbd.trans (mul_le_of_le_one_left hε.le (by norm_num))⟩
/-- Arbitrary box-initialization expected duality-gap bound (`x₀ ∈ linfBox ι b`,
`y₀ = uniformEuclidSimplex κ`), giving `(87 / 80) * ε` under the `16` and `8` horizon
threshold and `≤ ε` when `x₀` is centered or `T` scales with `20`. -/
theorem expected_minmaxGap_smdOutput_arbitrary_x0_le
    {ι κ : Type*} {Ξ : Type u} [Fintype ι] [Fintype κ] [Nonempty κ] [MeasurableSpace Ξ]
    {b : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : IsLinfL1ConvexConcaveProblem b f)
    (kern : Kernel (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) Ξ) [IsMarkovKernel kern]
    {gTilX : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → EuclideanSpace ℝ ι}
    {gTilY : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) → Ξ → (κ → ℝ)}
    (hgX : Measurable (Function.uncurry gTilX)) (hgY : Measurable (Function.uncurry gTilY))
    {ε vX vY ηX ηY : ℝ} (hε : 0 < ε) (hvX : 0 < vX) (hvY : 0 < vY) (hηX_pos : 0 < ηX)
    (hηX_le : ηX ≤ ε / (4 * vX)) (hηY_pos : 0 < ηY) (hηY_le : ηY ≤ ε / (4 * vY))
    (hestX : ∀ z ∈ minmaxDomain ι κ b,
      IsBoundedEstimator (kern z) (gTilX z) (minmaxSaddleOp f z).fst vX)
    (hestY : ∀ z ∈ minmaxDomain ι κ b, IsSimplexBoundedEstimator (kern z) (gTilY z)
      (WithLp.ofLp (minmaxSaddleOp f z).snd) (2 * vY / ε) vY)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ linfBox ι b) {T : ℕ} (hT1 : 1 ≤ T)
    (hT : max (16 * (Fintype.card ι : ℝ) * b ^ 2 / (ε * ηX))
      (8 * Real.log (Fintype.card κ) / (ε * ηY)) ≤ (T : ℝ)) :
    Integrable (fun h ↦ minmaxGap b f (smdOutput b ηX ηY gTilX gTilY (WithLp.toLp 2
        (x₀, uniformEuclidSimplex κ)) T h)) (smdRolloutMeasure kern b ηX ηY gTilX gTilY
        (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) T) ∧
    ∫ h, minmaxGap b f (smdOutput b ηX ηY gTilX gTilY (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ))
        T h) ∂(smdRolloutMeasure kern b ηX ηY gTilX gTilY
          (WithLp.toLp 2 (x₀, uniformEuclidSimplex κ)) T) ≤ (87 / 80 : ℝ) * ε :=
  have ⟨hint, hbd⟩ := expected_minmaxGap_smdOutput_budget_le hf kern hgX hgY hε hvX hvY hηX_pos
    hηX_le hηY_pos hηY_le (by norm_num) hestX hestY hx₀
    (fun _ hx ↦ euclidBregmanDiv_le_two_mul_card_sq hx₀ hx) hT1 hT
  ⟨hint, hbd.trans_eq (by norm_num)⟩
end GhostMartingaleAndTheorem3

/-! ### 3. Counterexample: Near-Boundary Simplex Initialization Fails `8 * log |κ|` -/
section BoundaryInitializationCounterexample
private abbrev ceF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦
  y 0 - y 1
private abbrev ceGX : GX (Fin 1) (Fin 2) Unit := fun _ _ ↦ 0
private abbrev ceGY : GY (Fin 1) (Fin 2) Unit := fun _ _ ↦ ![-1, 1]
private abbrev ceKern : Kernel (ZSpace (Fin 1) (Fin 2)) Unit := Kernel.const _ (Measure.dirac ())
private abbrev ceY0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.exp (-66), 1 - Real.exp (-66)]
private abbrev ceZ0 : ZSpace (Fin 1) (Fin 2) := WithLp.toLp 2 (0, ceY0)
private abbrev ceIter (k : ℕ) := smdIterates 1 (1 / 8) (1 / 8) ceGX ceGY ceZ0 k
private abbrev ceOut (T : ℕ) := smdOutput 1 (1 / 8) (1 / 8) ceGX ceGY ceZ0 T
private lemma ceY0_mem : ceY0 ∈ euclidSimplex (Fin 2) ∧ ∀ j, 0 < ceY0 j :=
  have hδ : 0 < Real.exp (-66 : ℝ) := Real.exp_pos _
  have h1 : 0 < ceY0 1 := by simp [Fin.isValue]
  ⟨mem_euclidSimplex_iff.mpr (isProbDist_iff.mpr ⟨fun j ↦ by fin_cases j; exacts [hδ.le, h1.le],
      by simp [Fin.sum_univ_two]⟩), fun j ↦ by fin_cases j; exacts [by simpa using hδ, h1]⟩
private lemma ceIterates_mem : ∀ k (hk : SMDHistory Unit k),
    ceIter k hk ∈ minmaxDomain (Fin 1) (Fin 2) 1 ∧ ∀ j, 0 < (ceIter k hk).snd j
  | 0, _ => ⟨mem_minmaxDomain_iff.mpr ⟨zero_mem_linfBox zero_le_one, ceY0_mem.1⟩, ceY0_mem.2⟩
  | k + 1, hk => smdStep_mem_minmaxDomain zero_le_one (1 / 8) (1 / 8) ceGX ceGY
      (ceIterates_mem k hk.1).1 (ceIterates_mem k hk.1).2 hk.2
private lemma ceOut_mem {T : ℕ} (hT1 : 1 ≤ T) (h : SMDHistory Unit T) :
    ceOut T h ∈ minmaxDomain (Fin 1) (Fin 2) 1 := by
  rw [ceOut, smdOutput_eq_ergodicAvg]
  exact Optimization.ergodicAvg_mem_convex (convex_minmaxDomain (Fin 1) (Fin 2) 1) hT1 fun t ht ↦
    smdSeqOn_le (ι := Fin 1) (κ := Fin 2) _ _ _ _ _ _ h ht.le ▸ (ceIterates_mem t _).1
private lemma ceGap_gt {T : ℕ} (hT1 : 1 ≤ T) (hT256 : T ≤ 256) (h : SMDHistory Unit T) :
    (3 / 2 : ℝ) < minmaxGap 1 ceF (ceOut T h) := by
  have hy_step : ∀ t (h_t : SMDHistory Unit t),
      (ceIter t h_t).snd 0 ≤ Real.exp (-66 : ℝ) * Real.exp ((t : ℝ) / 4) := fun t ↦ by
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro h_t; let yt := (ceIter t h_t.1).snd
      have hm := mem_euclidSimplex_iff.mp (mem_minmaxDomain_iff.mp (ceIterates_mem t h_t.1).1).2
      have hden : Real.exp (-1 / 8 : ℝ) ≤ yt 0 * Real.exp (1 / 8) + yt 1 * Real.exp (-1 / 8) :=
        (by rw [← add_mul, show yt 0 + yt 1 = 1 by
            simpa [yt, Fin.sum_univ_two] using hm.sum_eq_one, one_mul] :
            Real.exp (-1 / 8 : ℝ) = yt 0 * Real.exp (-1 / 8) + yt 1 * Real.exp (-1 / 8)).trans_le
          (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num))
            (hm.nonneg 0)) le_rfl)
      dsimp only [ceIter]; rw [smdIterates_succ, smdStep_def, WithLp.toLp_snd,
        simplexMirrorStep_apply, show ∑ j' : Fin 2, yt j' * Real.exp (-(1 / 8 : ℝ) * ceGY _
          h_t.2 j') = yt 0 * Real.exp (1 / 8) + yt 1 * Real.exp (-1 / 8) by
          simp [Fin.sum_univ_two]; norm_num,
        show yt 0 * Real.exp (-(1 / 8 : ℝ) * ceGY _ h_t.2 0) = yt 0 * Real.exp (1 / 8) by simp]
      exact (div_le_div_of_nonneg_left (mul_nonneg (hm.nonneg 0) (Real.exp_pos _).le)
        (Real.exp_pos _) hden).trans ((by rw [mul_div_assoc, ← Real.exp_sub]; norm_num :
          yt 0 * Real.exp (1 / 8 : ℝ) / Real.exp (-1 / 8) = yt 0 * Real.exp (1 / 4)).trans_le
        ((mul_le_mul_of_nonneg_right (ih h_t.1) (Real.exp_pos _).le).trans_eq
          (by rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf)))
  have hy_all : ∀ t ∈ Finset.range T, (if hlt : t < T then
      ceIter t (smdHistoryPrefix hlt.le h) else ceZ0).snd 0 < 1 / 4 := fun t ht ↦ by
    have hlt := Finset.mem_range.mp ht; simp only [hlt, ↓reduceDIte]
    have ht256 : (t : ℝ) ≤ 256 := by exact_mod_cast hlt.le.trans hT256
    have h3 : Real.exp (-66 : ℝ) * Real.exp (64 : ℝ) < 1 / 4 := by
      rw [← Real.exp_add, show (-66 + 64 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (-1 : ℝ), Real.exp_neg_one_lt_half]
    exact (hy_step t _).trans_lt ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le).trans_lt h3)
  set zOut := ceOut T h; have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hout_y0 : zOut.snd 0 < 1 / 4 := by
    rw [show zOut.snd 0 = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (if hlt : t < T then
          ceIter t (smdHistoryPrefix hlt.le h) else ceZ0).snd 0 by
      dsimp only [zOut, ceOut]; rw [smdOutput_def]
      change ((T : ℝ)⁻¹ • (WithLp.sndL 2 ℝ _ _) (∑ t ∈ Finset.range T, if hlt : t < T then
        ceIter t (smdHistoryPrefix hlt.le h) else ceZ0)) 0 = _
      rw [map_sum]; simp [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]]
    exact (mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun t ht ↦ (hy_all t ht).le)
      ⟨0, Finset.mem_range.mpr hT1, hy_all 0 (Finset.mem_range.mpr hT1)⟩)
      (inv_pos.mpr hTpos)).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hTpos.ne'])
  have hp := (mem_euclidSimplex_iff.mp (mem_minmaxDomain_iff.mp (ceOut_mem hT1 h)).2).sum_eq_one
  simp only [Fin.sum_univ_two] at hp
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let P01 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hsup_ge : (1 : ℝ) ≤ sSup ((fun y' ↦ ceF zOut.fst y') '' euclidSimplex (Fin 2)) :=
    (show ceF zOut.fst e0 = 1 by simp [ceF, e0]) ▸ le_csSup
      ((isCompact_euclidSimplex (Fin 2)).bddAbove_image P01.continuous.continuousOn)
      ⟨e0, mem_euclidSimplex_iff.mpr (isProbDist_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp [e0],
        by simp [e0, Fin.sum_univ_two]⟩), rfl⟩
  have hinf_le :
      sInf ((fun x' ↦ ceF x' zOut.snd) '' linfBox (Fin 1) 1) ≤ zOut.snd 0 - zOut.snd 1 :=
    (show ceF 0 zOut.snd = zOut.snd 0 - zOut.snd 1 from rfl) ▸ csInf_le
      ((isCompact_linfBox (Fin 1) 1).bddBelow_image continuous_const.continuousOn)
      ⟨0, zero_mem_linfBox zero_le_one, rfl⟩
  rw [minmaxGap_def]; linarith
private lemma ceF_problem : IsLinfL1ConvexConcaveProblem 1 ceF :=
  let P01 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  isLinfL1ConvexConcaveProblem_iff.mpr ⟨zero_le_one,
    (P01.comp (WithLp.sndL 2 ℝ _ _)).differentiable, fun _ ↦ convexOn_const _ convex_univ,
    fun _ ↦ P01.toLinearMap.concaveOn convex_univ⟩
private lemma ce_integral_gt {T : ℕ} (hT1 : 1 ≤ T) (hT256 : T ≤ 256) :
    (1 / 2 : ℝ) < ∫ h, minmaxGap 1 ceF (ceOut T h)
      ∂(smdRolloutMeasure ceKern 1 (1 / 8) (1 / 8) ceGX ceGY ceZ0 T) :=
  let hc := continuous_minmaxGap ceF_problem
  let ⟨C, hC⟩ := ((isCompact_minmaxDomain (Fin 1) (Fin 2) 1).image hc).isBounded.exists_norm_le
  have hint : Integrable (fun h ↦ minmaxGap 1 ceF (ceOut T h))
      (smdRolloutMeasure ceKern 1 (1 / 8) (1 / 8) ceGX ceGY ceZ0 T) :=
    integrable_of_bd (hc.measurable.comp (measurable_smdOutput 1 (1 / 8) (1 / 8)
      measurable_const measurable_const ceZ0 T)) C (Filter.Eventually.of_forall fun h ↦ by
        simpa [Real.norm_eq_abs] using hC _ ⟨_, ceOut_mem hT1 h, rfl⟩)
  lt_of_lt_of_le (by norm_num) ((int_const_prob _ 1).symm.trans_le (integral_mono
    (integrable_const 1) hint fun h ↦ (ceGap_gt hT1 hT256 h).le.trans' (by norm_num)))
/-- Concrete linear convex-concave min-max game `f x y = y 0 - y 1` on `Fin 1 × Fin 2` with
`b = 1` and deterministic exact-gradient oracle showing that even for a strictly positive
interior initialization `y₀ ∈ euclidSimplex (Fin 2)` (`∀ j, 0 < y₀ j`), Theorem 3's step sizes
`ηX = ηY = ε / 4` (`ε = 1 / 2`, `vX = vY = 1`) and horizon `T = 256` (which exceeds
`max (16 * 1 * 1^2 / (ε * ηX)) (8 * log 2 / (ε * ηY)) = 256`) yield expected duality gap
strictly greater than `ε` when `y₀` starts sufficiently close to the boundary vertex `(0, 1)`. -/
theorem exists_boundary_init_minmaxGap_gt :
    ∃ (b : ℝ) (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (kern : Kernel (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))) Unit)
      (gTilX : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) → Unit →
        EuclideanSpace ℝ (Fin 1)) (gTilY : WithLp 2 (EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 2)) → Unit → (Fin 2 → ℝ)) (ε vX vY ηX ηY : ℝ) (T : ℕ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (y₀ : EuclideanSpace ℝ (Fin 2)),
      IsLinfL1ConvexConcaveProblem b f ∧ IsMarkovKernel kern ∧
      Measurable (Function.uncurry gTilX) ∧ Measurable (Function.uncurry gTilY) ∧ 0 < ε ∧
      0 < vX ∧ 0 < vY ∧ 0 < ηX ∧ ηX ≤ ε / (4 * vX) ∧ 0 < ηY ∧ ηY ≤ ε / (4 * vY) ∧
      (∀ z ∈ minmaxDomain (Fin 1) (Fin 2) b,
        IsBoundedEstimator (kern z) (gTilX z) (minmaxSaddleOp f z).fst vX) ∧
      (∀ z ∈ minmaxDomain (Fin 1) (Fin 2) b, IsSimplexBoundedEstimator (kern z) (gTilY z)
        (WithLp.ofLp (minmaxSaddleOp f z).snd) (2 * vY / ε) vY) ∧
      1 ≤ T ∧ max (16 * (Fintype.card (Fin 1) : ℝ) * b ^ 2 / (ε * ηX))
        (8 * Real.log (Fintype.card (Fin 2)) / (ε * ηY)) ≤ (T : ℝ) ∧
      x₀ ∈ linfBox (Fin 1) b ∧ y₀ ∈ euclidSimplex (Fin 2) ∧ (∀ j, 0 < y₀ j) ∧
      ε < ∫ h, minmaxGap b f (smdOutput b ηX ηY gTilX gTilY (WithLp.toLp 2 (x₀, y₀)) T h)
        ∂(smdRolloutMeasure kern b ηX ηY gTilX gTilY (WithLp.toLp 2 (x₀, y₀)) T) := by
  refine ⟨1, ceF, ceKern, ceGX, ceGY, 1 / 2, 1, 1, 1 / 8, 1 / 8, 256, 0, ceY0,
    ceF_problem, inferInstance, measurable_const, measurable_const, by norm_num, zero_lt_one,
    zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, fun z _ ↦
      isBoundedEstimator_iff.mpr ⟨inferInstance, integrable_const _, by simp, by
        rw [minmaxSaddleOp_fst, show (fun x' ↦ ceF x' z.snd) =
          Function.const _ (z.snd 0 - z.snd 1) from rfl, gradient_const]; simp, by simp⟩,
    fun z _ ↦ isSimplexBoundedEstimator_iff.mpr ⟨inferInstance, integrable_const _, by
      have hasG : HasGradientAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ ceF z.fst y')
          (WithLp.toLp 2 ![1, -1]) z.snd := (hasGradientAt_iff_hasFDerivAt).mpr
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.congr_fderiv (by
            ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
            ring))
      rw [minmaxSaddleOp_snd, hasG.gradient]; ext j; fin_cases j <;> simp,
      Filter.Eventually.of_forall fun _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun j ↦ by
        fin_cases j <;> norm_num).trans (by norm_num), fun w hw ↦ ⟨Integrable.of_finite, by
        simp only [Kernel.const_apply, integral_dirac, simplexLocalNormSq_apply, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hs := hw.sum_eq_one; simp only [Fin.sum_univ_two] at hs; linarith⟩⟩,
    by norm_num,
    by rw [max_le_iff]; simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
       exact ⟨by norm_num, (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
         (Real.log_two_lt_d9.trans (by norm_num : (0.6931471808 : ℝ) < 1)).le (by norm_num))
         (by norm_num)).trans (by norm_num)⟩,
    zero_mem_linfBox zero_le_one, ceY0_mem.1, ceY0_mem.2, ce_integral_gt (by norm_num) le_rfl⟩
end BoundaryInitializationCounterexample
end Papers.arxiv_2505_21639
end
