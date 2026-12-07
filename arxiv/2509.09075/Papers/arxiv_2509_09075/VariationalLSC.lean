module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_09075.WeakL2Convergence
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Weak Lower Semicontinuity and Boundedness of the Reduced Cost

Gale–Klee–Rockafellar hyperrectangle corner bounds, weak $L^2$ lower semicontinuity of convex
integral functionals (`integral_le_liminf_of_isWeakL2Tendsto`), `reducedCost`
(`\eqref{eq:reduced}`), and uniform boundedness from below across measurable and BV admissible
controls (Step 3 of Theorem 3.1) in Section 3.1 (`\label{sec:OptControl}`) of Ngo, Parkinson, and
Wang (`arXiv:2509.09075v3`), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.09075».integral_le_liminf_of_isWeakL2Tendsto`: Step 3 — weak-$L^2$ lower
  semicontinuity and uniform upper/lower integral bounds on compact hyperrectangles.
* `Papers.«arxiv-2509.09075».reducedCost`, `Papers.«arxiv-2509.09075».reducedCost_def`,
  `Papers.«arxiv-2509.09075».reducedCost_apply`: reduced cost functional (`\eqref{eq:reduced}`).
* `Papers.«arxiv-2509.09075».integrable_and_bdd_reducedCost_measurableAdmissible`,
  `Papers.«arxiv-2509.09075».bddBelow_reducedCost_admissibleControls`: uniform integrability and
  lower boundedness of `reducedCost`.

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 3
  (`\label{sec:OptControl}`), Step 3 and `\eqref{eq:reduced}` (lines 353–358).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric NormedSpace Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_09075

/-! ### 1. Step 3: Hyperrectangle Convex LSC Bounds and Weak $L^2$ Lower Semicontinuity -/

private theorem finset_sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Coordinatewise hyperrectangle `{z | ∀ i, z i ∈ Icc 0 (b i)}` in `EuclideanSpace ℝ (Fin d)`. -/
private def hyperBox {d : ℕ} (b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ i : Fin d, z i ∈ Icc 0 (b i)}

private theorem isClosed_hyperBox {d : ℕ} (b : Fin d → ℝ) : IsClosed (hyperBox b) := by
  have heq : hyperBox b = ⋂ i : Fin d, {z : EuclideanSpace ℝ (Fin d) | z i ∈ Icc 0 (b i)} := by
    ext z; simp [hyperBox]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

private theorem isCompact_hyperBox {d : ℕ} {b : Fin d → ℝ} (hb : ∀ i, 0 ≤ b i) :
    IsCompact (hyperBox b) := by
  refine isCompact_of_isClosed_isBounded (isClosed_hyperBox b) ?_
  let S : ℝ := ∑ i : Fin d, b i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hb i
  refine isBounded_iff_forall_norm_le.mpr ⟨S, fun z hz ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg z) hS, EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin d, (z i) ^ 2
      ≤ ∑ i : Fin d, (b i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [(hz i).1, (hz i).2]
    _ ≤ (∑ i : Fin d, b i) ^ 2 := finset_sum_sq_le_sq_sum Finset.univ fun i _ ↦ hb i

private theorem convex_hyperBox {d : ℕ} (b : Fin d → ℝ) : Convex ℝ (hyperBox b) :=
  fun _ hz₁ _ hz₂ _ _ ha hc hac i ↦ convex_Icc 0 (b i) (hz₁ i) (hz₂ i) ha hc hac

private noncomputable def clampHyperBox {d : ℕ} {b : Fin d → ℝ} (hb : ∀ i, 0 ≤ b i)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (Set.projIcc 0 (b i) (hb i) (z i) : ℝ)

private theorem continuous_clampHyperBox {d : ℕ} {b : Fin d → ℝ} (hb : ∀ i, 0 ≤ b i) :
    Continuous (clampHyperBox hb) := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have heq : clampHyperBox hb = fun z ↦ e (fun i ↦ (Set.projIcc 0 (b i) (hb i) (z i) : ℝ)) := by
    ext z i; rfl
  rw [heq]
  exact e.continuous.comp (continuous_pi fun i ↦
    continuous_subtype_val.comp (continuous_projIcc.comp (EuclideanSpace.proj i).continuous))

private theorem clampHyperBox_mem {d : ℕ} {b : Fin d → ℝ} (hb : ∀ i, 0 ≤ b i)
    (z : EuclideanSpace ℝ (Fin d)) : clampHyperBox hb z ∈ hyperBox b :=
  fun i ↦ (Set.projIcc 0 (b i) (hb i) (z i)).2

private theorem clampHyperBox_eq_self {d : ℕ} {b : Fin d → ℝ} (hb : ∀ i, 0 ≤ b i)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ hyperBox b) : clampHyperBox hb z = z := by
  ext i
  exact congrArg Subtype.val (Set.projIcc_of_mem (hb i) (hz i))

/-- Gale–Klee–Rockafellar corner bound + Weierstrass LSC minimum on a compact hyperrectangle: any
real-valued `f` that is `ConvexOn` and `LowerSemicontinuousOn` a convex superset `K ⊇ hyperBox b`
is bounded both below and above on `hyperBox b`, and `f ∘ clampHyperBox hb` is lower semicontinuous
(hence Borel measurable) on `EuclideanSpace ℝ (Fin d)`. -/
private theorem exists_bounds_and_lsc_hyperBox {d : ℕ} {b : Fin d → ℝ} (hb : ∀ i, 0 ≤ b i)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hsub : hyperBox b ⊆ K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ K f) (hf_lsc : LowerSemicontinuousOn f K) :
    ∃ m₀ M₀ : ℝ,
      (∀ z ∈ hyperBox b, m₀ ≤ f z ∧ f z ≤ M₀) ∧
      LowerSemicontinuous (fun z ↦ f (clampHyperBox hb z)) ∧
      Measurable (fun z ↦ f (clampHyperBox hb z)) := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ hyperBox b := fun i ↦ ⟨le_rfl, hb i⟩
  obtain ⟨z_min, -, hz_min⟩ :=
    (hf_lsc.mono hsub).exists_isMinOn ⟨0, h0_mem⟩ (isCompact_hyperBox hb)
  -- Upper bound via the `2^d` hyperrectangle corners
  let corners : Finset (EuclideanSpace ℝ (Fin d)) :=
    Finset.univ.image fun S : Finset (Fin d) ↦
      WithLp.toLp 2 (fun i ↦ if i ∈ S then b i else 0)
  have hcorners_ne : (corners.image f).Nonempty := by
    refine Finset.Nonempty.image ⟨0, ?_⟩ f
    refine Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, ?_⟩
    ext i; simp
  let M₀ : ℝ := (corners.image f).max' hcorners_ne
  have hind : ∀ k : ℕ, k ≤ d → ∀ z ∈ hyperBox b,
      (∀ i : Fin d, k ≤ i.val → (z i = 0 ∨ z i = b i)) → f z ≤ M₀ := by
    intro k
    induction k with
    | zero =>
        intro _ z _ hcor
        let S : Finset (Fin d) := Finset.univ.filter fun i ↦ z i = b i
        have hz_eq : z = WithLp.toLp 2 (fun i ↦ if i ∈ S then b i else 0) := by
          ext i
          rcases hcor i (Nat.zero_le _) with h0 | hbi
          · by_cases heq : b i = 0
            · simp [h0, heq]
            · have hnmem : i ∉ S := by simp [S, h0, Ne.symm heq]
              simp [hnmem, h0]
          · have hmem : i ∈ S := by simp [S, hbi]
            simp [hmem, hbi]
        have hmem_c : z ∈ corners := by
          rw [hz_eq]
          exact Finset.mem_image.mpr ⟨S, Finset.mem_univ _, rfl⟩
        exact Finset.le_max' (corners.image f) (f z) (Finset.mem_image_of_mem f hmem_c)
    | succ k ih =>
        intro hkd z hz hcor
        let i₀ : Fin d := ⟨k, hkd⟩
        rcases eq_or_lt_of_le (hb i₀) with hbi0 | hbi_pos
        · refine ih (Nat.le_of_succ_le hkd) z hz fun i hi ↦ ?_
          rcases eq_or_lt_of_le hi with hik | hlt
          · left
            have hii₀ : i = i₀ := Fin.ext hik.symm
            rw [hii₀]
            exact le_antisymm ((hz i₀).2.trans hbi0.symm.le) (hz i₀).1
          · exact hcor i hlt
        · let z₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update z.ofLp i₀ 0)
          let z₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update z.ofLp i₀ (b i₀))
          have hz₀_box : z₀ ∈ hyperBox b := fun j ↦ by
            by_cases hj : j = i₀
            · subst hj; simp [z₀, hb i₀]
            · simpa [z₀, hj] using hz j
          have hz₁_box : z₁ ∈ hyperBox b := fun j ↦ by
            by_cases hj : j = i₀
            · subst hj; simp [z₁, hb i₀]
            · simpa [z₁, hj] using hz j
          have hz₀_le : f z₀ ≤ M₀ := ih (Nat.le_of_succ_le hkd) z₀ hz₀_box fun i hi ↦ by
            rcases eq_or_lt_of_le hi with hik | hlt
            · left; have hii₀ : i = i₀ := Fin.ext hik.symm; simp [z₀, hii₀]
            · have hne : i ≠ i₀ := fun h ↦ by subst h; exact lt_irrefl k hlt
              simpa [z₀, hne] using hcor i hlt
          have hz₁_le : f z₁ ≤ M₀ := ih (Nat.le_of_succ_le hkd) z₁ hz₁_box fun i hi ↦ by
            rcases eq_or_lt_of_le hi with hik | hlt
            · right; have hii₀ : i = i₀ := Fin.ext hik.symm; simp [z₁, hii₀]
            · have hne : i ≠ i₀ := fun h ↦ by subst h; exact lt_irrefl k hlt
              simpa [z₁, hne] using hcor i hlt
          let θ : ℝ := z i₀ / b i₀
          have hθ0 : 0 ≤ θ := div_nonneg (hz i₀).1 hbi_pos.le
          have hθ1 : θ ≤ 1 := (div_le_one hbi_pos).mpr (hz i₀).2
          have hcomb : (1 - θ) • z₀ + θ • z₁ = z := by
            ext j
            by_cases hj : j = i₀
            · subst hj
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z₀, z₁,
                Function.update_self, mul_zero, zero_add]
              exact div_mul_cancel₀ (z i₀) hbi_pos.ne'
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z₀, z₁,
                Function.update_of_ne hj]
              ring
          rw [← hcomb]
          calc f ((1 - θ) • z₀ + θ • z₁)
              ≤ (1 - θ) * f z₀ + θ * f z₁ :=
                hf_conv.2 (hsub hz₀_box) (hsub hz₁_box) (sub_nonneg.mpr hθ1) hθ0
                  (sub_add_cancel 1 θ)
            _ ≤ (1 - θ) * M₀ + θ * M₀ := by nlinarith
            _ = M₀ := by ring
  have hlsc_cl : LowerSemicontinuous (fun z ↦ f (clampHyperBox hb z)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    obtain ⟨V, hV_closed, hV_eq⟩ :=
      lowerSemicontinuousOn_iff_preimage_Iic.mp (hf_lsc.mono hsub) c
    have hpre : (fun z ↦ f (clampHyperBox hb z)) ⁻¹' Iic c =
        clampHyperBox hb ⁻¹' (hyperBox b ∩ V) := by
      ext z
      have hmem := clampHyperBox_mem hb z
      have hiff : clampHyperBox hb z ∈ hyperBox b ∩ f ⁻¹' Iic c ↔
          clampHyperBox hb z ∈ hyperBox b ∩ V := by rw [hV_eq]
      simpa [hmem] using hiff
    rw [hpre]
    exact ((isClosed_hyperBox b).inter hV_closed).preimage (continuous_clampHyperBox hb)
  have hmeas_cl : Measurable (fun z ↦ f (clampHyperBox hb z)) :=
    measurable_of_Iic fun c ↦ (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc_cl c).measurableSet
  refine ⟨f z_min, M₀,
    fun z hz ↦ ⟨hz_min hz, hind d le_rfl z hz fun i hi ↦ (hi.not_gt i.2).elim⟩,
    hlsc_cl, hmeas_cl⟩

/-- **Step 3 key variational lemma (`Revised_Manuscript1_clean.tex`, line 357)**: if `K` is convex,
`f : EuclideanSpace ℝ (Fin d) → ℝ` is `ConvexOn ℝ K f` and `LowerSemicontinuousOn f K`, and
`w_seq` is a sequence in $L^2([0, T])$ taking values a.e. in `{z | ∀ i, z i ∈ Icc 0 (b i)} ⊆ K`
(`b ≥ 0`) that converges weakly in $L^2$ to `w`, then `f ∘ w_seq k` and `f ∘ w` are integrable on
`[0, T]`, `∫ t in 0..T, f (w t) ≤ liminf (fun k ↦ ∫ t in 0..T, f (w_seq k t)) atTop`, and the
sequence of integrals is bounded both below and above. -/
theorem integral_le_liminf_of_isWeakL2Tendsto {d : ℕ} {b : Fin d → ℝ} (hb : ∀ i, 0 ≤ b i)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : {z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, z i ∈ Icc 0 (b i)} ⊆ K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ K f) (hf_lsc : LowerSemicontinuousOn f K)
    {T : ℝ} (hT : 0 ≤ T)
    {w_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin d)} {w : ℝ → EuclideanSpace ℝ (Fin d)}
    (hw_box : ∀ k, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ i : Fin d, w_seq k t i ∈ Icc 0 (b i))
    (hweak : IsWeakL2Tendsto T w_seq w) :
    (∀ k, IntegrableOn (fun t ↦ f (w_seq k t)) (Icc 0 T)) ∧
      IntegrableOn (fun t ↦ f (w t)) (Icc 0 T) ∧
      (∫ t in 0..T, f (w t)) ≤
        Filter.liminf (fun k ↦ ∫ t in 0..T, f (w_seq k t)) atTop ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ∫ t in 0..T, f (w_seq k t)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ∫ t in 0..T, f (w_seq k t)) := by
  have hsub' : hyperBox b ⊆ K := hsub
  have hw_box' : ∀ k, ∀ᵐ t ∂volume.restrict (Icc 0 T), w_seq k t ∈ hyperBox b := hw_box
  obtain ⟨hw_seq, hw_mem, _⟩ := isWeakL2Tendsto_iff.mp hweak
  obtain ⟨m₀, M₀, hbounds, hlsc_cl, hmeas_cl⟩ :=
    exists_bounds_and_lsc_hyperBox hb hsub' hf_conv hf_lsc
  let μ := volume.restrict (Icc 0 T)
  let H := Lp (EuclideanSpace ℝ (Fin d)) 2 μ
  let fCl : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f (clampHyperBox hb z)
  let C_bound : ℝ := max |m₀| |M₀|
  have hfCl_le : ∀ z, |fCl z| ≤ C_bound := fun z ↦ by
    obtain ⟨hl, hr⟩ := hbounds (clampHyperBox hb z) (clampHyperBox_mem hb z)
    exact abs_le_max_abs_abs hl hr
  have hint_of_box : ∀ g : ℝ → EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable g μ → (∀ᵐ t ∂μ, g t ∈ hyperBox b) →
      IntegrableOn (fun t ↦ f (g t)) (Icc 0 T) := fun g hg_meas hg_box ↦ by
    have hcl_int : IntegrableOn (fun t ↦ fCl (g t)) (Icc 0 T) := by
      have hconst : IntegrableOn (fun _ : ℝ ↦ C_bound) (Icc 0 T) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      refine hconst.mono' (hmeas_cl.comp_aemeasurable hg_meas.aemeasurable).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs]
      exact hfCl_le (g t)
    refine hcl_int.congr_fun_ae ?_
    filter_upwards [hg_box] with t ht
    dsimp [fCl]
    rw [clampHyperBox_eq_self hb ht]
  let C_H : Set H := {W : H | ∀ᵐ t ∂μ, W t ∈ hyperBox b}
  have hCH_conv : Convex ℝ C_H := by
    intro W₁ hW₁ W₂ hW₂ a c ha hc hac
    change ∀ᵐ t ∂μ, (a • W₁ + c • W₂ : H) t ∈ hyperBox b
    filter_upwards [Lp.coeFn_add (a • W₁) (c • W₂), Lp.coeFn_smul a W₁, Lp.coeFn_smul c W₂,
      hW₁, hW₂] with t hadd ha_t hc_t h₁ h₂
    rw [hadd, Pi.add_apply, ha_t, hc_t]
    exact convex_hyperBox b h₁ h₂ ha hc hac
  have hCH_closed : IsClosed C_H := by
    refine IsSeqClosed.isClosed fun W_seq W hW_mem hW_tend ↦ ?_
    obtain ⟨ns, -, hae_sub⟩ := (tendstoInMeasure_of_tendsto_Lp hW_tend).exists_seq_tendsto_ae
    have hall : ∀ᵐ t ∂μ, ∀ m, W_seq (ns m) t ∈ hyperBox b :=
      ae_all_iff.mpr fun m ↦ hW_mem (ns m)
    filter_upwards [hae_sub, hall] with t ht hmem
    exact (isClosed_hyperBox b).mem_of_tendsto ht (Eventually.of_forall hmem)
  have htw := (isWeakL2Tendsto_iff_tendsto_toWeakSpace hT hw_seq hw_mem).mp hweak
  have hseq_CH : ∀ k, (hw_seq k).toLp (w_seq k) ∈ C_H := fun k ↦ by
    filter_upwards [(hw_seq k).coeFn_toLp, hw_box' k] with t ht htb
    rwa [ht]
  have hW_CH : hw_mem.toLp w ∈ C_H :=
    TauCeti.isWeakSeqClosed_iff.mp (hCH_closed.isWeakSeqClosed_of_convex hCH_conv) hseq_CH htw
  have hw_box_lim : ∀ᵐ t ∂μ, w t ∈ hyperBox b := by
    filter_upwards [hw_mem.coeFn_toLp, hW_CH] with t ht htb
    rwa [← ht]
  refine ⟨fun k ↦ hint_of_box (w_seq k) (hw_seq k).aestronglyMeasurable (hw_box' k),
    hint_of_box w hw_mem.aestronglyMeasurable hw_box_lim, ?_⟩
  -- Define the Nemytskii integral functional `Φ : H → ℝ` via `fCl`
  let Φ : H → ℝ := fun W ↦ ∫ t, fCl (W t) ∂μ
  have hconst_Cb : Integrable (fun _ : ℝ ↦ C_bound) μ :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hi_fCl : ∀ Y : H, Integrable (fun t ↦ fCl (Y t)) μ := fun Y ↦
    hconst_Cb.mono'
      (hmeas_cl.comp_aemeasurable (Lp.memLp Y).aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le (hfCl_le (Y t)))
  have hΦ_conv : ConvexOn ℝ C_H Φ := by
    refine ⟨hCH_conv, fun W₁ hW₁ W₂ hW₂ a c ha hc hac ↦ ?_⟩
    let W_comb : H := a • W₁ + c • W₂
    have hcomb_CH : W_comb ∈ C_H := hCH_conv hW₁ hW₂ ha hc hac
    change Φ W_comb ≤ a * Φ W₁ + c * Φ W₂
    dsimp only [Φ]
    rw [← MeasureTheory.integral_const_mul a, ← MeasureTheory.integral_const_mul c,
      ← MeasureTheory.integral_add ((hi_fCl W₁).const_mul a) ((hi_fCl W₂).const_mul c)]
    refine integral_mono_ae (hi_fCl W_comb)
      (((hi_fCl W₁).const_mul a).add ((hi_fCl W₂).const_mul c)) ?_
    filter_upwards [Lp.coeFn_add (a • W₁) (c • W₂), Lp.coeFn_smul a W₁, Lp.coeFn_smul c W₂,
      hW₁, hW₂, hcomb_CH] with t hadd ha_t hc_t h₁ h₂ hcomb_t
    dsimp only [fCl]
    rw [clampHyperBox_eq_self hb hcomb_t, clampHyperBox_eq_self hb h₁,
      clampHyperBox_eq_self hb h₂]
    have hpt : W_comb t = a • W₁ t + c • W₂ t := by
      change (a • W₁ + c • W₂ : H) t = _
      rw [hadd, Pi.add_apply, ha_t, hc_t]; rfl
    rw [hpt]
    exact hf_conv.2 (hsub' h₁) (hsub' h₂) ha hc hac
  -- Strong `L^2` lower semicontinuity of `Φ` via Fatou's lemma along a.e.-convergent subsequences
  have hΦ_lsc : LowerSemicontinuousOn Φ C_H := by
    intro W hW y hy
    rw [eventually_nhdsWithin_iff]
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hex : ∀ n : ℕ, ∃ Z ∈ C_H, dist Z W < 1 / ((n : ℝ) + 1) ∧ Φ Z ≤ y := fun n ↦ by
      have hball : Metric.ball W (1 / ((n : ℝ) + 1)) ∈ 𝓝 W :=
        Metric.ball_mem_nhds W (by positivity)
      obtain ⟨Z, hZ_not, hZ_ball⟩ := (hnot.and_eventually hball).exists
      push Not at hZ_not
      exact ⟨Z, hZ_not.1, hZ_ball, hZ_not.2⟩
    choose Z hZ_CH hZ_dist hZ_le using hex
    have hZ_tend : Tendsto Z atTop (𝓝 W) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn ↦ (hZ_dist n).trans_le
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          |>.trans hN.le)⟩
    obtain ⟨ns, -, hae_Z⟩ := (tendstoInMeasure_of_tendsto_Lp hZ_tend).exists_seq_tendsto_ae
    let g_shift : ℕ → ℝ → ℝ≥0∞ := fun m t ↦ ENNReal.ofReal (fCl (Z (ns m) t) - m₀)
    have hg_meas : ∀ m, AEMeasurable (g_shift m) μ := fun m ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hmeas_cl.comp_aemeasurable (Lp.memLp _).aemeasurable).sub aemeasurable_const)
    have hfatou := lintegral_liminf_le' (u := atTop) hg_meas
    have hconst_m₀ : Integrable (fun _ : ℝ ↦ m₀) μ :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    let C_m : ℝ := ∫ _, m₀ ∂μ
    have hlint_eq : ∀ Y : H,
        ∫⁻ t, ENNReal.ofReal (fCl (Y t) - m₀) ∂μ = ENNReal.ofReal (Φ Y - C_m) := fun Y ↦ by
      have hint := ofReal_integral_eq_lintegral_ofReal ((hi_fCl Y).sub hconst_m₀)
        (Eventually.of_forall fun t ↦ sub_nonneg.mpr (hbounds _ (clampHyperBox_mem hb _)).1)
      simpa only [Pi.sub_apply, integral_sub (hi_fCl Y) hconst_m₀] using hint.symm
    have hpt_lsc : ∀ᵐ t ∂μ, ENNReal.ofReal (fCl (W t) - m₀) ≤
        Filter.liminf (fun m ↦ g_shift m t) atTop := by
      filter_upwards [hae_Z] with t ht
      rw [le_liminf_iff]
      intro r hr
      have hr_top : r ≠ ⊤ := ne_top_of_lt hr
      have hlt_real : r.toReal + m₀ < fCl (W t) := by
        have htr := (ENNReal.lt_ofReal_iff_toReal_lt hr_top).mp hr
        linarith
      filter_upwards [ht.eventually (hlsc_cl (W t) (r.toReal + m₀) hlt_real)] with m hm
      dsimp only [g_shift]
      rw [← ENNReal.ofReal_toReal hr_top]
      have hm' : r.toReal + m₀ < fCl (Z (ns m) t) := hm
      have hpos : 0 < fCl (Z (ns m) t) - m₀ := by
        linarith [ENNReal.toReal_nonneg (a := r)]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
    have hfreq_y : ∀ᶠ m in atTop, ∫⁻ t, g_shift m t ∂μ ≤ ENNReal.ofReal (y - C_m) :=
      Eventually.of_forall fun m ↦ by
        dsimp only [g_shift]
        rw [hlint_eq (Z (ns m))]
        exact ENNReal.ofReal_le_ofReal (by linarith [hZ_le (ns m)])
    have hle_lint : ENNReal.ofReal (Φ W - C_m) ≤ ENNReal.ofReal (y - C_m) := by
      calc ENNReal.ofReal (Φ W - C_m)
          = ∫⁻ t, ENNReal.ofReal (fCl (W t) - m₀) ∂μ := (hlint_eq W).symm
        _ ≤ ∫⁻ t, Filter.liminf (fun m ↦ g_shift m t) atTop ∂μ := lintegral_mono_ae hpt_lsc
        _ ≤ Filter.liminf (fun m ↦ ∫⁻ t, g_shift m t ∂μ) atTop := hfatou
        _ ≤ ENNReal.ofReal (y - C_m) := liminf_le_of_frequently_le' hfreq_y.frequently
    have hΦW_nn : 0 ≤ Φ W - C_m :=
      sub_nonneg.mpr (integral_mono hconst_m₀ (hi_fCl W) fun t ↦
        (hbounds _ (clampHyperBox_mem hb _)).1)
    have hy' : y < Φ W := hy
    have hΦZ0_nn : 0 ≤ Φ (Z 0) - C_m :=
      sub_nonneg.mpr (integral_mono hconst_m₀ (hi_fCl (Z 0)) fun t ↦
        (hbounds _ (clampHyperBox_mem hb _)).1)
    have hy_nn : 0 ≤ y - C_m := by linarith [hZ_le 0]
    have hle_real : Φ W - C_m ≤ y - C_m := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint
      rwa [ENNReal.toReal_ofReal hΦW_nn, ENNReal.toReal_ofReal hy_nn] at htr
    linarith
  have hΦ_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ Φ ((hw_seq k).toLp (w_seq k))) := by
    refine ⟨∫ _, C_bound ∂μ, eventually_map.mpr (Eventually.of_forall fun k ↦ ?_)⟩
    exact integral_mono (hi_fCl _) hconst_Cb fun t ↦ (le_abs_self _).trans (hfCl_le _)
  have hweak_lsc := hΦ_conv.le_liminf_of_tendsto_toWeakSpace hCH_closed hΦ_lsc hW_CH hseq_CH htw
    hΦ_bdd.isCobounded_ge
  have hΦ_eq_int : ∀ (g : ℝ → EuclideanSpace ℝ (Fin d)) (hg : MemLp g 2 μ),
      (∀ᵐ t ∂μ, g t ∈ hyperBox b) → Φ (hg.toLp g) = ∫ t in 0..T, f (g t) := fun g hg hg_box ↦ by
    dsimp only [Φ, μ]
    rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hg_box] with t hgt htb
    dsimp only [fCl]
    rw [hgt, clampHyperBox_eq_self hb htb]
  rw [hΦ_eq_int w hw_mem hw_box_lim] at hweak_lsc
  have hseq_eq : (fun k ↦ Φ ((hw_seq k).toLp (w_seq k))) =
      fun k ↦ ∫ t in 0..T, f (w_seq k t) :=
    funext fun k ↦ hΦ_eq_int (w_seq k) (hw_seq k) (hw_box' k)
  have h_lsc : (∫ t in 0..T, f (w t)) ≤
      Filter.liminf (fun k ↦ ∫ t in 0..T, f (w_seq k t)) atTop := by
    rwa [hseq_eq] at hweak_lsc
  have hbdd_low : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ∫ t in 0..T, f (w_seq k t)) := by
    refine ⟨m₀ * T, eventually_map.mpr (Eventually.of_forall fun k ↦ ?_)⟩
    have hiv := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hint_of_box (w_seq k) (hw_seq k).aestronglyMeasurable (hw_box' k))
    have hae : (fun _ : ℝ ↦ m₀) ≤ᵐ[volume.restrict (Icc 0 T)] fun t ↦ f (w_seq k t) :=
      (hw_box' k).mono fun _ ht ↦ (hbounds _ ht).1
    calc m₀ * T = ∫ _t in 0..T, m₀ := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in 0..T, f (w_seq k t) :=
            intervalIntegral.integral_mono_ae_restrict hT intervalIntegrable_const hiv hae
  have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ∫ t in 0..T, f (w_seq k t)) := by
    refine ⟨M₀ * T, eventually_map.mpr (Eventually.of_forall fun k ↦ ?_)⟩
    have hiv := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hint_of_box (w_seq k) (hw_seq k).aestronglyMeasurable (hw_box' k))
    have hae : (fun t ↦ f (w_seq k t)) ≤ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ M₀ :=
      (hw_box' k).mono fun _ ht ↦ (hbounds _ ht).2
    calc ∫ t in 0..T, f (w_seq k t)
        ≤ ∫ _t in 0..T, M₀ :=
            intervalIntegral.integral_mono_ae_restrict hT hiv intervalIntegrable_const hae
      _ = M₀ * T := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  exact ⟨h_lsc, hbdd_low, hbdd_up⟩

/-! ### 2. Reduced Cost Functional and Boundedness from Below -/
/-- Reduced policy-maker cost functional $\mathcal{J}(u) = J(\mathcal{S}(u), u)$
(`\eqref{eq:reduced}`, `Revised_Manuscript1_clean.tex`, line 356). -/
noncomputable def reducedCost (b δ β γ ξ μStar : ℝ)
    (r : EuclideanSpace ℝ (Fin 6) → ℝ) (ℓ : EuclideanSpace ℝ (Fin 4) → ℝ) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  costFunctional r ℓ T (controlToState b δ β γ ξ μStar T x₀ u) u

theorem reducedCost_def (b δ β γ ξ μStar : ℝ)
    (r : EuclideanSpace ℝ (Fin 6) → ℝ) (ℓ : EuclideanSpace ℝ (Fin 4) → ℝ) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    reducedCost b δ β γ ξ μStar r ℓ T x₀ u =
      costFunctional r ℓ T (controlToState b δ β γ ξ μStar T x₀ u) u := by rfl

@[simp] theorem reducedCost_apply (b δ β γ ξ μStar : ℝ)
    (r : EuclideanSpace ℝ (Fin 6) → ℝ) (ℓ : EuclideanSpace ℝ (Fin 4) → ℝ) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    reducedCost b δ β γ ξ μStar r ℓ T x₀ u =
      ∫ t in 0..T, (r (controlToState b δ β γ ξ μStar T x₀ u t) + ℓ (u t)) := by
  rw [reducedCost_def, costFunctional_def]

private theorem hyperBox_ctrl_eq (αMax ηMax μMax νMax : ℝ) :
    hyperBox (![αMax, ηMax, μMax, νMax] : Fin 4 → ℝ) =
      admissibleControlBox αMax ηMax μMax νMax := by
  ext z; rw [mem_admissibleControlBox_iff]
  exact ⟨fun hz ↦ ⟨hz 0, hz 1, hz 2, hz 3⟩,
    fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Uniform integrability and lower/upper bounds on `reducedCost` across all measurable admissible
controls $u \in L^\infty([0, T]; U_{\mathrm{ad}})$ when `r` and `ℓ` are convex and lower
semicontinuous (`Revised_Manuscript1_clean.tex`, Step 3, line 357). -/
theorem integrable_and_bdd_reducedCost_measurableAdmissible
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {r : EuclideanSpace ℝ (Fin 6) → ℝ} {ℓ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hr_conv : ConvexOn ℝ (ODE.nonnegOrthant (Fin 6)) r)
    (hr_lsc : LowerSemicontinuousOn r (ODE.nonnegOrthant (Fin 6)))
    (hℓ_conv : ConvexOn ℝ (admissibleControlBox αMax ηMax μMax νMax) ℓ)
    (hℓ_lsc : LowerSemicontinuousOn ℓ (admissibleControlBox αMax ηMax μMax νMax)) :
    (∀ u : ℝ → EuclideanSpace ℝ (Fin 4),
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      IntegrableOn (fun t ↦ r (controlToState b δ β γ ξ μStar T x₀ u t)) (Icc 0 T) ∧
      IntegrableOn (fun t ↦ ℓ (u t)) (Icc 0 T)) ∧
    BddBelow (reducedCost b δ β γ ξ μStar r ℓ T x₀ ''
      {u | IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u}) := by
  let B : ℝ := max (totalPop x₀) (b / δ)
  let bState : Fin 6 → ℝ := fun _ ↦ B
  have hbState : ∀ i : Fin 6, 0 ≤ bState i :=
    fun _ ↦ (totalPop_nonneg hx₀).trans (le_max_left _ _)
  have hState_sub : hyperBox bState ⊆ ODE.nonnegOrthant (Fin 6) := fun z hz i ↦ (hz i).1
  let bCtrl : Fin 4 → ℝ := ![αMax, ηMax, μMax, νMax]
  have hbCtrl : ∀ i : Fin 4, 0 ≤ bCtrl i :=
    fun i ↦ by fin_cases i <;> simp [bCtrl, hα0, hη0, hμ0, hν0]
  have hCtrl_sub : hyperBox bCtrl ⊆ admissibleControlBox αMax ηMax μMax νMax :=
    (hyperBox_ctrl_eq αMax ηMax μMax νMax).le
  obtain ⟨mr, Mr, hbr, _, hmeas_r⟩ :=
    exists_bounds_and_lsc_hyperBox hbState hState_sub hr_conv hr_lsc
  obtain ⟨mℓ, Mℓ, hbℓ, _, hmeas_ℓ⟩ :=
    exists_bounds_and_lsc_hyperBox hbCtrl hCtrl_sub hℓ_conv hℓ_lsc
  have hint : ∀ u : ℝ → EuclideanSpace ℝ (Fin 4),
      IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      IntegrableOn (fun t ↦ r (controlToState b δ β γ ξ μStar T x₀ u t)) (Icc 0 T) ∧
      IntegrableOn (fun t ↦ ℓ (u t)) (Icc 0 T) ∧
      (mr + mℓ) * T ≤ reducedCost b δ β γ ξ μStar r ℓ T x₀ u := fun u hu ↦ by
    obtain ⟨hx_sol, hx_nn, _, hx_tot⟩ :=
      isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu
    let x := controlToState b δ β γ ξ μStar T x₀ u
    have hx_box : ∀ t ∈ Icc 0 T, x t ∈ hyperBox bState := fun t ht i ↦
      ⟨hx_nn t ht i, (coord_le_totalPop (hx_nn t ht) i).trans (hx_tot t ht)⟩
    have hu_box : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ hyperBox bCtrl := by
      rw [hyperBox_ctrl_eq]; exact hu.ae_mem
    have hrx_int : IntegrableOn (fun t ↦ r (x t)) (Icc 0 T) := by
      have hconst : IntegrableOn (fun _ : ℝ ↦ max |mr| |Mr|) (Icc 0 T) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hcl : IntegrableOn (fun t ↦ r (clampHyperBox hbState (x t))) (Icc 0 T) :=
        hconst.mono' (hmeas_r.comp_aemeasurable
          (hx_sol.continuousOn.aestronglyMeasurable measurableSet_Icc).aemeasurable
            |>.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le
            (abs_le_max_abs_abs (hbr _ (clampHyperBox_mem hbState _)).1
              (hbr _ (clampHyperBox_mem hbState _)).2))
      refine hcl.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
      exact congrArg r (clampHyperBox_eq_self hbState (hx_box t ht))
    have hℓu_int : IntegrableOn (fun t ↦ ℓ (u t)) (Icc 0 T) := by
      have hconst : IntegrableOn (fun _ : ℝ ↦ max |mℓ| |Mℓ|) (Icc 0 T) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hcl : IntegrableOn (fun t ↦ ℓ (clampHyperBox hbCtrl (u t))) (Icc 0 T) :=
        hconst.mono' (hmeas_ℓ.comp_aemeasurable hu.aestronglyMeasurable.aemeasurable
          |>.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le
            (abs_le_max_abs_abs (hbℓ _ (clampHyperBox_mem hbCtrl _)).1
              (hbℓ _ (clampHyperBox_mem hbCtrl _)).2))
      refine hcl.congr_fun_ae ?_
      filter_upwards [hu_box] with t ht
      exact congrArg ℓ (clampHyperBox_eq_self hbCtrl ht)
    have hlow : (mr + mℓ) * T ≤ reducedCost b δ β γ ξ μStar r ℓ T x₀ u := by
      rw [reducedCost_apply]
      have hsum_iv : IntervalIntegrable (fun t ↦ r (x t) + ℓ (u t)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hrx_int.add hℓu_int)
      have hae_low : (fun _ : ℝ ↦ mr + mℓ) ≤ᵐ[volume.restrict (Icc 0 T)]
          fun t ↦ r (x t) + ℓ (u t) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hu_box] with t ht hut
        exact add_le_add (hbr (x t) (hx_box t ht)).1 (hbℓ (u t) hut).1
      calc (mr + mℓ) * T
          = ∫ _t in 0..T, (mr + mℓ) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        _ ≤ ∫ t in 0..T, (r (x t) + ℓ (u t)) :=
              intervalIntegral.integral_mono_ae_restrict hT intervalIntegrable_const hsum_iv
                hae_low
    exact ⟨hrx_int, hℓu_int, hlow⟩
  refine ⟨fun u hu ↦ ⟨(hint u hu).1, (hint u hu).2.1⟩, (mr + mℓ) * T, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (hint u hu).2.2

/-- Boundedness from below of `reducedCost` on $\mathscr{U}_{\mathrm{ad}}$ (`Step 3`, line 357). -/
theorem bddBelow_reducedCost_admissibleControls
    {b δ β γ ξ μStar αMax ηMax μMax νMax M T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {r : EuclideanSpace ℝ (Fin 6) → ℝ} {ℓ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hr_conv : ConvexOn ℝ (ODE.nonnegOrthant (Fin 6)) r)
    (hr_lsc : LowerSemicontinuousOn r (ODE.nonnegOrthant (Fin 6)))
    (hℓ_conv : ConvexOn ℝ (admissibleControlBox αMax ηMax μMax νMax) ℓ)
    (hℓ_lsc : LowerSemicontinuousOn ℓ (admissibleControlBox αMax ηMax μMax νMax)) :
    BddBelow (reducedCost b δ β γ ξ μStar r ℓ T x₀ ''
      admissibleControls αMax ηMax μMax νMax M T) :=
  (integrable_and_bdd_reducedCost_measurableAdmissible
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hr_conv hr_lsc hℓ_conv hℓ_lsc).2.mono
    (Set.image_mono fun _ hu ↦ (mem_admissibleControls_iff.mp hu).2.1)

end Papers.arxiv_2509_09075
