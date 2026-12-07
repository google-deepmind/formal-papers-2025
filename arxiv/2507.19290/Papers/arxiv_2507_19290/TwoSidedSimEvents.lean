module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.TwoSidedSimTrace

import all Papers.arxiv_2507_19290.HutchinsonSketching
import all Papers.arxiv_2507_19290.QueryModel
import all Papers.arxiv_2507_19290.TwoSidedSimAlg
import all Papers.arxiv_2507_19290.TwoSidedSimParams
import all Papers.arxiv_2507_19290.TwoSidedSimTrace
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Two-Sided Simulation Left-Sketch and Sampling Bad-Event Bounds

Proves measurability of `branchMask` and `idealState`, defines the left-sketch failure event
`CoreBadLeft` and representative-sampling failure event `CoreBadSamp`, and establishes their
high-probability upper bounds (`coreBadLeft_real_le` and `coreBadSamp_real_le`) supporting
`\label{thm:main_opt_known}` (`main.tex` L497–633).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Measurability of Branch Masks and Idealized Trajectories -/

section EventsMeasurable

private lemma measurable_mat_mul_ev {α : Type*} [MeasurableSpace α] {a b c : Type*}
    [Fintype b] (M₁ : α → Matrix a b ℝ) (M₂ : α → Matrix b c ℝ)
    (h1 : ∀ i j, Measurable fun x ↦ M₁ x i j) (h2 : ∀ i j, Measurable fun x ↦ M₂ x i j)
    (i : a) (j : c) : Measurable fun x ↦ (M₁ x * M₂ x) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (h1 i k).mul (h2 k j)

private lemma measurable_coreLeftSketch_ev {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) (a b) :
    Measurable fun ωL : TwoSidedCoreLeftSpace F ε δ ↦ coreLeftSketch F ε δ ωL a b := by
  simp only [coreLeftSketch_apply]
  exact (measurable_pi_apply (b, a)).div_const _

private lemma measurable_coreRightSketch_ev {n : ℕ}
    (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) (t j a b) :
    Measurable fun ωR : TwoSidedCoreRightSpace F ε δ ↦ coreRightSketch F ε δ ωR t j a b := by
  simp only [coreRightSketch_apply]
  exact ((measurable_pi_apply (b, a)).comp (measurable_pi_apply (t, j))).div_const _

/-- `branchMask` is measurable with respect to any measurably parameterized right sketches. -/
lemma measurable_branchMask {n K s r ℓ : ℕ} (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {α : Type*} [MeasurableSpace α]
    (Rsk : Fin (s + 1) → Fin r → α → Matrix (Fin n) (Fin ℓ) ℝ)
    (hRsk : ∀ a b c d, Measurable fun x ↦ Rsk a b x c d) :
    ∀ (t : ℕ) (ht : t ≤ s + 1) (jSeq : Fin t → Fin r),
      Measurable fun x ↦ branchMask hK mat ε M A (fun a b ↦ Rsk a b x) t ht jSeq
  | 0, _, _ => measurable_const
  | t + 1, ht, jSeq => by
    classical
    have ih := measurable_branchMask hK mat ε M A Rsk hRsk t (Nat.le_of_succ_le ht)
      (fun a ↦ jSeq a.castSucc)
    refine measurable_pi_iff.mpr fun idx ↦ ?_
    have hmask : Measurable fun x ↦
        decide ((open scoped Matrix.Norms.Frobenius in
          ‖A * Rsk ⟨t, ht⟩ (jSeq (Fin.last t)) x -
            mat idx * Rsk ⟨t, ht⟩ (jSeq (Fin.last t)) x‖) ≤ (1 + ε / 12) * M) := by
      refine measurable_decide_set (measurableSet_le (measurable_frobeniusNorm _ fun row col ↦ ?_)
        measurable_const)
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      exact (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
        (hRsk ⟨t, ht⟩ (jSeq (Fin.last t)) l col)).sub
        (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
          (hRsk ⟨t, ht⟩ (jSeq (Fin.last t)) l col))
    exact measurable_apply_of_countable (β := Bool × Bool) (γ := Bool)
      (((measurable_pi_apply idx).comp ih).prodMk hmask)
      (g := fun b _ ↦ b.1 && b.2) fun _ ↦ measurable_const

private lemma measurable_coreRepPair_ev {α : Type*} [MeasurableSpace α] {n K q m ℓ : ℕ}
    (hq : 0 < q) (hK : 0 < K) (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (mask : Fin K → Bool)
    (W : α → Matrix (Fin m) (Fin n) ℝ) (hW : ∀ a b, Measurable fun x ↦ W x a b)
    (Ψ : α → Matrix (Fin n) (Fin m) ℝ) (hΨ : ∀ a b, Measurable fun x ↦ Ψ x a b)
    (Rj : α → Matrix (Fin n) (Fin ℓ) ℝ) (hRj : ∀ a b, Measurable fun x ↦ Rj x a b)
    (u : Fin q → Fin K.factorial) :
    Measurable fun x ↦ coreRepPair hq hK mat mask (W x) (Ψ x) (Rj x) u :=
  measurable_finArgminPair q hq _ _ (fun t ↦ measurable_frobeniusNorm _ fun row col ↦
    (measurable_mat_mul_ev W Rj hW hRj row col).sub (measurable_mat_mul_ev
      (fun x ↦ (Ψ x)ᵀ * mat (maskSampleIdx hK mask (u t))) Rj
      (fun a b ↦ measurable_mat_mul_ev (fun x ↦ (Ψ x)ᵀ) (fun _ ↦ mat _)
        (fun p q ↦ hΨ q p) (fun _ _ ↦ measurable_const) a b) hRj row col))
    fun _ ↦ measurable_const

private lemma measurable_corePickJStar_ev {α : Type*} [MeasurableSpace α] {n K r ℓ q m : ℕ}
    (hr : 0 < r) (hq : 0 < q) (hK : 0 < K) (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (mask : α → Fin K → Bool) (hmask : Measurable mask)
    (W : α → Matrix (Fin m) (Fin n) ℝ) (hW : ∀ a b, Measurable fun x ↦ W x a b)
    (Ψ : α → Matrix (Fin n) (Fin m) ℝ) (hΨ : ∀ a b, Measurable fun x ↦ Ψ x a b)
    (Rmat : Fin r → α → Matrix (Fin n) (Fin ℓ) ℝ)
    (hRmat : ∀ j a b, Measurable fun x ↦ Rmat j x a b)
    (u : α → Fin q → Fin K.factorial) (hu : Measurable u) :
    Measurable fun x ↦
      corePickJStar hr hq hK mat ε M (mask x) (W x) (Ψ x) (fun j ↦ Rmat j x) (u x) := by
  classical
  refine measurable_apply_of_countable (β := (Fin K → Bool) × (Fin q → Fin K.factorial))
    (γ := Bool × Fin r) (hmask.prodMk hu)
    (g := fun p x ↦ corePickJStar hr hq hK mat ε M p.1 (W x) (Ψ x) (fun j ↦ Rmat j x) p.2)
    fun ⟨mask₀, uv⟩ ↦ measurable_apply_of_countable (β := Fin r → Bool) (γ := Bool × Fin r)
      (measurable_pi_iff.mpr fun j ↦ measurable_decide_set (measurableSet_lt measurable_const
        (measurable_fst.comp (measurable_coreRepPair_ev hq hK mat mask₀ W hW Ψ hΨ
          (Rmat j) (hRmat j) uv))))
      (g := fun bm _ ↦ if ∃ j : Fin r, bm j = true then (true, finPickFirstTrue r hr bm)
        else (false, ⟨0, hr⟩)) fun _ ↦ measurable_const

private lemma measurable_coreNextState_ev {α : Type*} [MeasurableSpace α] {n K r ℓ q m : ℕ}
    (hr : 0 < r) (hq : 0 < q) (hK : 0 < K) (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ)
    (st : α → Bool × Fin K × (Fin K → Bool)) (hst : Measurable st)
    (W : α → Matrix (Fin m) (Fin n) ℝ) (hW : ∀ a b, Measurable fun x ↦ W x a b)
    (Ψ : α → Matrix (Fin n) (Fin m) ℝ) (hΨ : ∀ a b, Measurable fun x ↦ Ψ x a b)
    (Rmat : Fin r → α → Matrix (Fin n) (Fin ℓ) ℝ)
    (hRmat : ∀ j a b, Measurable fun x ↦ Rmat j x a b)
    (u : α → Fin q → Fin K.factorial) (hu : Measurable u)
    (Z_fn : Fin r → α → Matrix (Fin n) (Fin ℓ) ℝ) (hZ : ∀ j a b, Measurable fun x ↦ Z_fn j x a b) :
    Measurable fun x ↦ coreNextState hr hq hK mat ε M (st x) (W x) (Ψ x) (fun j ↦ Rmat j x)
      (u x) (fun j ↦ Z_fn j x) := by
  classical
  have hmask : Measurable fun x ↦ (st x).2.2 := measurable_snd.comp (measurable_snd.comp hst)
  have hpick := measurable_corePickJStar_ev hr hq hK mat ε M _ hmask W hW Ψ hΨ Rmat hRmat u hu
  have hbest : Measurable fun x ↦ coreBestIdx hr hq hK mat (st x).2.2 (W x) (Ψ x)
      (fun j ↦ Rmat j x) (u x) := by
    refine measurable_apply_of_countable (β := (Fin K → Bool) × (Fin q → Fin K.factorial))
      (γ := Fin K) (hmask.prodMk hu)
      (g := fun p x ↦ coreBestIdx hr hq hK mat p.1 (W x) (Ψ x) (fun j ↦ Rmat j x) p.2)
      fun ⟨mask₀, uv⟩ ↦ measurable_apply_of_countable (β := Fin r → Fin K) (γ := Fin K)
        (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp
          (measurable_coreRepPair_ev hq hK mat mask₀ W hW Ψ hΨ (Rmat j) (hRmat j) uv))
        (g := fun ridx x ↦ maskBestIdx hK mask₀ fun idx ↦ finMax r hr fun j ↦
          open scoped Matrix.Norms.Frobenius in ‖mat (ridx j) * Rmat j x - mat idx * Rmat j x‖)
        fun _ ↦ by
          simp_rw [maskBestIdx_def]; split_ifs
          · exact measurable_snd.comp (measurable_finArgminPair _ _ _ _ (fun _ ↦
              measurable_finMax r hr _ fun j ↦ measurable_frobeniusNorm _ fun row col ↦
                ((measurable_mat_mul_ev (fun _ ↦ mat _) (Rmat j) (fun _ _ ↦ measurable_const)
                  (hRmat j) row col).sub (measurable_mat_mul_ev (fun _ ↦ mat _) (Rmat j)
                  (fun _ _ ↦ measurable_const) (hRmat j) row col))) (fun _ ↦ measurable_const))
          · exact measurable_const
  refine measurable_apply_of_countable
    (β := (Bool × Fin K × (Fin K → Bool)) × (Bool × Fin r) × Fin K)
    (γ := Bool × Fin K × (Fin K → Bool)) (hst.prodMk (hpick.prodMk hbest))
    (g := fun q0 x ↦ if q0.1.1 then q0.1 else if q0.2.1.1 then
      (false, q0.1.2.1, fun idx ↦ q0.1.2.2 idx && decide ((open scoped Matrix.Norms.Frobenius in
        ‖Z_fn q0.2.1.2 x - mat idx * Rmat q0.2.1.2 x‖) ≤ (1 + ε / 12) * M))
      else (true, q0.2.2, q0.1.2.2)) fun ⟨s0, p0, _⟩ ↦ ?_
  cases s0.1 <;> [cases p0.1; exact measurable_const]
  · exact measurable_const
  · refine measurable_const.prodMk (measurable_const.prodMk (measurable_pi_iff.mpr fun idx ↦ ?_))
    cases s0.2.2 idx
    · exact measurable_const
    · simp only [Bool.true_and]
      exact measurable_decide_set (measurableSet_le (measurable_frobeniusNorm _ fun row col ↦
        (hZ p0.2 row col).sub (measurable_mat_mul_ev (fun _ ↦ mat idx) (Rmat p0.2)
          (fun _ _ ↦ measurable_const) (hRmat p0.2) row col)) measurable_const)

/-- `idealState` is measurable with respect to any measurably parameterized sketches and samples. -/
lemma measurable_idealState {n K s r ℓ q m : ℕ} (hr : 0 < r) (hq : 0 < q) (hK : 0 < K)
    (mat : Fin K → Matrix (Fin n) (Fin n) ℝ) (ε M : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {α : Type*} [MeasurableSpace α]
    (Ψ : α → Matrix (Fin n) (Fin m) ℝ) (hΨ : ∀ a b, Measurable fun x ↦ Ψ x a b)
    (Rsk : Fin (s + 1) → Fin r → α → Matrix (Fin n) (Fin ℓ) ℝ)
    (hRsk : ∀ a b c d, Measurable fun x ↦ Rsk a b x c d)
    (u : Fin (s + 1) → α → Fin q → Fin K.factorial) (hu : ∀ a, Measurable (u a)) :
    ∀ (t : ℕ) (ht : t ≤ s + 1),
      Measurable fun x ↦ idealState hr hq hK mat ε M A (Ψ x) (fun a b ↦ Rsk a b x)
        (fun a ↦ u a x) t ht
  | 0, _ => measurable_const
  | t + 1, ht => by
    have ih := measurable_idealState hr hq hK mat ε M A Ψ hΨ Rsk hRsk u hu t
      (Nat.le_of_succ_le ht)
    exact measurable_coreNextState_ev hr hq hK mat ε M _ ih
      (fun x ↦ (Ψ x)ᵀ * A) (fun a b ↦ measurable_mat_mul_ev (fun x ↦ (Ψ x)ᵀ) (fun _ ↦ A)
        (fun p q ↦ hΨ q p) (fun _ _ ↦ measurable_const) a b)
      Ψ hΨ (Rsk ⟨t, ht⟩) (hRsk ⟨t, ht⟩) (u ⟨t, ht⟩) (hu ⟨t, ht⟩)
      (fun j x ↦ A * Rsk ⟨t, ht⟩ j x) (fun j a b ↦ measurable_mat_mul_ev (fun _ ↦ A)
        (Rsk ⟨t, ht⟩ j) (fun _ _ ↦ measurable_const) (hRsk ⟨t, ht⟩ j) a b)

end EventsMeasurable

/-! ### 2. Left-Sketch and Sampling Failure Events and Bounds -/

section LeftAndSampEvents

/-- Bad event 3: the left sketch `Ψ` fails `1 ± ε / 16` accuracy on `(A - B) * Π^{i, j}` for
some round `i`, branch path `jSeq : Fin i → Fin r`, sketch `j`, and sample `B ∈ R[jSeq]`. -/
def CoreBadLeft {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ M : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Set (TwoSidedCoreSpace F ε δ) :=
  {ω | ∃ (i : Fin (twoSidedCoreRounds F + 1))
      (jSeq : Fin i.1 → Fin (twoSidedCoreRightSketches F))
      (j : Fin (twoSidedCoreRightSketches F)) (t : Fin (twoSidedCoreSampleSize F δ)),
    let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
    let Rsk := fun a b ↦ coreRightSketch F ε δ ω.1.1 a b
    let mask := branchMask hF.card_pos mat ε M A Rsk i.1 i.isLt.le jSeq
    let B := mat (maskSampleIdx hF.card_pos mask (ω.1.2 i t))
    let C := (A - B) * Rsk i j
    let Ψ := coreLeftSketch F ε δ ω.2
    ¬((1 - ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖Ψᵀ * C‖) ∧
      (open scoped Matrix.Norms.Frobenius in ‖Ψᵀ * C‖) ≤
        (1 + ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖))}

/-- Probability bound `≤ δ / 4` on `CoreBadLeft`. -/
lemma coreBadLeft_real_le {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF16 : 16 ≤ F.card) {ε δ M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (twoSidedCoreMeasure F ε δ).real (CoreBadLeft F (Finset.card_pos.mp (by omega)) ε δ M A) ≤
      δ / 4 := by
  classical
  let hF : F.Nonempty := Finset.card_pos.mp (by omega)
  let s := twoSidedCoreRounds F; let r := twoSidedCoreRightSketches F
  let q := twoSidedCoreSampleSize F δ; let m := twoSidedCoreLeftCols F ε δ
  let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
  obtain ⟨⟨hs_ge2, _, _, _⟩, ⟨hr_ge2, _, _⟩, _, _, hm_lo⟩ :=
    core_param_bounds hF16 hε0 hε1 hδ0 hδ1
  let δL := δ / (4 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ))
  have hs1_pos : (0 : ℝ) < s + 1 := by positivity
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast twoSidedCoreSampleSize_pos F δ
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr_ge2
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs_ge2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast twoSidedCoreSampleSize_pos F δ
  have hpow2 : (2 : ℝ) ≤ (r : ℝ) ^ (s + 1) :=
    hr2.trans (le_self_pow₀ (by linarith) (by omega))
  have hδL0 : 0 < δL := by positivity
  have h4 : (4 : ℝ) ≤ 4 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) := by
    calc (4 : ℝ) = 4 * 1 * 1 * 1 := by norm_num
      _ ≤ 4 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) := by
          gcongr <;> linarith
  have hδL1 : δL < 1 := (div_lt_one (by positivity)).mpr (hδ1.trans_le (by linarith))
  have hε'0 : 0 < ε / 16 := by positivity
  have hε'1 : ε / 16 < 1 := by linarith
  let Idx := Σ i : Fin (s + 1), (Fin i.1 → Fin r) × Fin r × Fin q
  let badL (p : Idx) : Set (TwoSidedCoreSpace F ε δ) :=
    {ω |
      let Rsk := fun a b ↦ coreRightSketch F ε δ ω.1.1 a b
      let mask := branchMask hF.card_pos mat ε M A Rsk p.1.1 p.1.isLt.le p.2.1
      let B := mat (maskSampleIdx hF.card_pos mask (ω.1.2 p.1 p.2.2.2))
      let C := (A - B) * Rsk p.1 p.2.2.1
      let Ψ := coreLeftSketch F ε δ ω.2
      ¬((1 - ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
          (open scoped Matrix.Norms.Frobenius in ‖Ψᵀ * C‖) ∧
        (open scoped Matrix.Norms.Frobenius in ‖Ψᵀ * C‖) ≤
          (1 + ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖))}
  have hbad_eq : CoreBadLeft F hF ε δ M A = ⋃ p : Idx, badL p := by
    ext ω
    simp only [CoreBadLeft, Set.mem_ofPred_eq, Set.mem_iUnion, badL]
    exact ⟨fun ⟨i, jSeq, j, t, h⟩ ↦ ⟨⟨i, jSeq, j, t⟩, h⟩,
      fun ⟨⟨i, jSeq, j, t⟩, h⟩ ↦ ⟨i, jSeq, j, t, h⟩⟩
  have hbad_le (p : Idx) : (twoSidedCoreMeasure F ε δ).real (badL p) ≤ δL := by
    have hmask_m : Measurable fun ω : TwoSidedCoreSpace F ε δ ↦
        branchMask hF.card_pos mat ε M A (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b)
          p.1.1 p.1.isLt.le p.2.1 :=
      measurable_branchMask hF.card_pos mat ε M A
        (fun a b (ω : TwoSidedCoreSpace F ε δ) ↦ coreRightSketch F ε δ ω.1.1 a b)
        (fun a b c d ↦ (measurable_coreRightSketch_ev F ε δ a b c d).comp
          (measurable_fst.comp measurable_fst)) p.1.1 p.1.isLt.le p.2.1
    have hu_m : Measurable fun ω : TwoSidedCoreSpace F ε δ ↦ ω.1.2 p.1 p.2.2.2 :=
      (measurable_pi_apply p.2.2.2).comp ((measurable_pi_apply p.1).comp
        (measurable_snd.comp measurable_fst))
    let mu (ω : TwoSidedCoreSpace F ε δ) : (Fin F.card → Bool) × Fin F.card.factorial :=
      (branchMask hF.card_pos mat ε M A (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b)
        p.1.1 p.1.isLt.le p.2.1, ω.1.2 p.1 p.2.2.2)
    have hmu_m : Measurable mu := hmask_m.prodMk hu_m
    let badAt (q₀ : (Fin F.card → Bool) × Fin F.card.factorial) :
        Set (TwoSidedCoreSpace F ε δ) :=
      {ω |
        let B := mat (maskSampleIdx hF.card_pos q₀.1 q₀.2)
        let C := (A - B) * coreRightSketch F ε δ ω.1.1 p.1 p.2.2.1
        let Ψ := coreLeftSketch F ε δ ω.2
        ¬((1 - ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
            (open scoped Matrix.Norms.Frobenius in ‖Ψᵀ * C‖) ∧
          (open scoped Matrix.Norms.Frobenius in ‖Ψᵀ * C‖) ≤
            (1 + ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖))}
    have hbadAt_meas (q₀ : (Fin F.card → Bool) × Fin F.card.factorial) :
        MeasurableSet (badAt q₀) := by
      let B := mat (maskSampleIdx hF.card_pos q₀.1 q₀.2)
      let Rfun : TwoSidedCoreSpace F ε δ →
          Matrix (Fin n) (Fin (twoSidedCoreRightCols F ε δ)) ℝ :=
        fun ω ↦ coreRightSketch F ε δ ω.1.1 p.1 p.2.2.1
      let Lfun : TwoSidedCoreSpace F ε δ →
          Matrix (Fin (twoSidedCoreLeftCols F ε δ)) (Fin n) ℝ :=
        fun ω ↦ (coreLeftSketch F ε δ ω.2)ᵀ
      have hR_m : ∀ a b, Measurable fun ω ↦ Rfun ω a b := fun a b ↦
        (measurable_coreRightSketch_ev F ε δ p.1 p.2.2.1 a b).comp
          (measurable_fst.comp measurable_fst)
      have hL_m : ∀ a b, Measurable fun ω ↦ Lfun ω a b := fun a b ↦
        (measurable_coreLeftSketch_ev F ε δ b a).comp measurable_snd
      have hC_m : ∀ a b, Measurable fun ω ↦ ((A - B) * Rfun ω) a b := fun a b ↦
        measurable_mat_mul_ev (fun _ ↦ A - B) Rfun (fun _ _ ↦ measurable_const) hR_m a b
      have hLC_m : ∀ a b, Measurable fun ω ↦ (Lfun ω * ((A - B) * Rfun ω)) a b := fun a b ↦
        measurable_mat_mul_ev Lfun (fun ω ↦ (A - B) * Rfun ω) hL_m hC_m a b
      have hn1 := measurable_frobeniusNorm _ hC_m
      have hn2 := measurable_frobeniusNorm _ hLC_m
      exact ((measurableSet_le (measurable_const.mul hn1) hn2).inter
        (measurableSet_le hn2 (measurable_const.mul hn1))).compl
    have hbad_union : badL p =
        ⋃ q₀ : (Fin F.card → Bool) × Fin F.card.factorial, (mu ⁻¹' {q₀}) ∩ badAt q₀ := by
      ext ω
      simp only [badL, badAt, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff, mu]
      refine ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨q₀, hq, h⟩ ↦ ?_⟩
      rcases Prod.ext_iff.mp hq with ⟨h1, h2⟩
      dsimp only at h1 h2
      rw [h1, h2]
      exact h
    have hbad_meas : MeasurableSet (badL p) := by
      rw [hbad_union]
      exact MeasurableSet.iUnion fun q₀ ↦
        (hmu_m (measurableSet_singleton q₀)).inter (hbadAt_meas q₀)
    let μRU := (twoSidedCoreRightMeasure F ε δ).prod (twoSidedCoreSampleMeasure F δ)
    let μL := rademacherSketchMeasure n m
    have hprod : (twoSidedCoreMeasure F ε δ) (badL p) =
        ∫⁻ ωRU : TwoSidedCoreRightSpace F ε δ × TwoSidedCoreSampleSpace F δ,
          μL (Prod.mk ωRU ⁻¹' badL p) ∂μRU := by
      rw [twoSidedCoreMeasure_def]; exact Measure.prod_apply hbad_meas
    have hfiber (ωRU : TwoSidedCoreRightSpace F ε δ × TwoSidedCoreSampleSpace F δ) :
        μL (Prod.mk ωRU ⁻¹' badL p) ≤ ENNReal.ofReal δL := by
      let Rsk := fun a b ↦ coreRightSketch F ε δ ωRU.1 a b
      let mask := branchMask hF.card_pos mat ε M A Rsk p.1.1 p.1.isLt.le p.2.1
      let B := mat (maskSampleIdx hF.card_pos mask (ωRU.2 p.1 p.2.2.2))
      let C := (A - B) * Rsk p.1 p.2.2.1
      have hlt := fact_hutch_standard_pi_transpose_fail_lt C hε'0 hε'1 hδL0 hδL1 hm_lo
      have hpre : Prod.mk ωRU ⁻¹' badL p = {ωL : TwoSidedCoreLeftSpace F ε δ |
          ¬((1 - ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖) ≤
            (open scoped Matrix.Norms.Frobenius in
              ‖(scaledRademacherSketch n m (fun col row ↦ ωL (col, row)))ᵀ * C‖) ∧
            (open scoped Matrix.Norms.Frobenius in
              ‖(scaledRademacherSketch n m (fun col row ↦ ωL (col, row)))ᵀ * C‖) ≤
            (1 + ε / 16) * (open scoped Matrix.Norms.Frobenius in ‖C‖))} := by
        ext ωL; rfl
      rw [hpre]
      have hrle := hlt.le
      rw [measureReal_def] at hrle
      exact (ENNReal.ofReal_toReal (measure_ne_top μL _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hrle)
    have hmeas_le : (twoSidedCoreMeasure F ε δ) (badL p) ≤ ENNReal.ofReal δL := by
      rw [hprod]
      calc ∫⁻ ωRU, μL (Prod.mk ωRU ⁻¹' badL p) ∂μRU
          ≤ ∫⁻ _ωRU, ENNReal.ofReal δL ∂μRU := lintegral_mono hfiber
        _ = ENNReal.ofReal δL * μRU Set.univ := lintegral_const _
        _ = ENNReal.ofReal δL := by simp [measure_univ]
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
      (ENNReal.toReal_ofReal hδL0.le)
  have hcard_le : (Fintype.card Idx : ℝ) ≤ (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) := by
    have hc : Fintype.card Idx = ∑ i : Fin (s + 1), r ^ i.1 * (r * q) := by
      simp [Idx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi, Finset.prod_const]
    have hterm (i : Fin (s + 1)) : r ^ i.1 * (r * q) ≤ r ^ (s + 1) * q := by
      have hi : i.1 ≤ s := Nat.lt_succ_iff.mp i.isLt
      have hpow : r ^ i.1 ≤ r ^ s := Nat.pow_le_pow_right (by omega) hi
      calc r ^ i.1 * (r * q) = (r ^ i.1 * r) * q := by ring
        _ ≤ (r ^ s * r) * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_right r hpow)
        _ = r ^ (s + 1) * q := by rw [← pow_succ]
    have hsum : Fintype.card Idx ≤ (s + 1) * (r ^ (s + 1) * q) := by
      rw [hc]
      calc ∑ i : Fin (s + 1), r ^ i.1 * (r * q)
          ≤ ∑ _i : Fin (s + 1), r ^ (s + 1) * q := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (s + 1) * (r ^ (s + 1) * q) := by simp [Finset.sum_const]
    exact_mod_cast hsum.trans_eq (by ring)
  rw [hbad_eq]
  calc (twoSidedCoreMeasure F ε δ).real (⋃ p : Idx, badL p)
      ≤ ∑ p : Idx, (twoSidedCoreMeasure F ε δ).real (badL p) := measureReal_iUnion_fintype_le badL
    _ ≤ ∑ _p : Idx, δL := Finset.sum_le_sum fun p _ ↦ hbad_le p
    _ = (Fintype.card Idx : ℝ) * δL := by simp [Finset.sum_const]
    _ ≤ ((s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ)) * δL :=
        mul_le_mul_of_nonneg_right hcard_le hδL0.le
    _ = δ / 4 := by
        dsimp only [δL]
        have hpow_ne : (r : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ hr_pos.ne'
        field_simp [hs1_pos.ne', hpow_ne, hq_pos.ne']

/-- Round-`i` representative sampling failure event: `idealState i` is active with nonempty mask,
and some heavy sketch `Π^{i, j}` (`|S'| ≥ |maskSet| / 2^s`) is missed by all `q` uniform samples.
-/
def CoreBadSampRound {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ M : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin (twoSidedCoreRounds F + 1)) :
    Set (TwoSidedCoreSpace F ε δ) :=
  {ω | let s := twoSidedCoreRounds F; let r := twoSidedCoreRightSketches F
    let ℓ := twoSidedCoreRightCols F ε δ; let q := twoSidedCoreSampleSize F δ
    let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
    let Ψ := coreLeftSketch F ε δ ω.2
    let Rsk : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin ℓ) ℝ :=
      fun a b ↦ coreRightSketch F ε δ ω.1.1 a b
    let st := idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
      hF.card_pos mat ε M A Ψ Rsk ω.1.2 i.1 i.isLt.le
    st.1 = false ∧ (maskSet st.2.2).Nonempty ∧
      ∃ j : Fin r,
        let S' := (maskSet st.2.2).filter fun idx ↦
          (open scoped Matrix.Norms.Frobenius in ‖(A - mat idx) * Rsk i j‖) ≤ (1 + ε / 12) * M
        (maskSet st.2.2).card ≤ 2 ^ s * S'.card ∧
        ∀ t : Fin q, maskSampleIdx hF.card_pos st.2.2 (ω.1.2 i t) ∉ S'}

/-- Union of `CoreBadSampRound` across all `s + 1` rounds. -/
def CoreBadSamp {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (hF : F.Nonempty)
    (ε δ M : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Set (TwoSidedCoreSpace F ε δ) :=
  ⋃ i : Fin (twoSidedCoreRounds F + 1), CoreBadSampRound F hF ε δ M A i

/-- Probability bound `≤ δ / 8` on `CoreBadSamp`. -/
lemma coreBadSamp_real_le {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF16 : 16 ≤ F.card) {ε δ M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (twoSidedCoreMeasure F ε δ).real (CoreBadSamp F (Finset.card_pos.mp (by omega)) ε δ M A) ≤
      δ / 8 := by
  classical
  let hF : F.Nonempty := Finset.card_pos.mp (by omega)
  let s := twoSidedCoreRounds F; let r := twoSidedCoreRightSketches F
  let q := twoSidedCoreSampleSize F δ
  let mat : Fin F.card → Matrix (Fin n) (Fin n) ℝ := fun idx ↦ (finsetIdx F idx).1
  obtain ⟨_, _, _, hq_lo, _⟩ := core_param_bounds hF16 hε0 hε1 hδ0 hδ1
  have hs1_pos : (0 : ℝ) < s + 1 := by positivity
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast twoSidedCoreRightSketches_pos F
  have hround (i : Fin (s + 1)) :
      (twoSidedCoreMeasure F ε δ).real (CoreBadSampRound F hF ε δ M A i) ≤
        δ / (8 * (s + 1 : ℝ)) := by
    let E_i := CoreBadSampRound F hF ε δ M A i
    have hst_m : Measurable fun ω : TwoSidedCoreSpace F ε δ ↦
        idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
          hF.card_pos mat ε M A (coreLeftSketch F ε δ ω.2)
          (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b) ω.1.2 i.1 i.isLt.le :=
      measurable_idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
        hF.card_pos mat ε M A
        (fun ω : TwoSidedCoreSpace F ε δ ↦ coreLeftSketch F ε δ ω.2)
        (fun a b ↦ (measurable_coreLeftSketch_ev F ε δ a b).comp measurable_snd)
        (fun a b (ω : TwoSidedCoreSpace F ε δ) ↦ coreRightSketch F ε δ ω.1.1 a b)
        (fun a b c d ↦ (measurable_coreRightSketch_ev F ε δ a b c d).comp
          (measurable_fst.comp measurable_fst))
        (fun a (ω : TwoSidedCoreSpace F ε δ) ↦ ω.1.2 a)
        (fun a ↦ (measurable_pi_apply a).comp (measurable_snd.comp measurable_fst))
        i.1 i.isLt.le
    have hui_m : Measurable fun ω : TwoSidedCoreSpace F ε δ ↦ ω.1.2 i :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have hsm_m : Measurable fun ω : TwoSidedCoreSpace F ε δ ↦ fun (j : Fin r) (idx : Fin F.card) ↦
        decide ((open scoped Matrix.Norms.Frobenius in
          ‖(A - mat idx) * coreRightSketch F ε δ ω.1.1 i j‖) ≤ (1 + ε / 12) * M) := by
      refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun idx ↦ ?_
      refine measurable_decide_set (measurableSet_le (measurable_frobeniusNorm _ fun row col ↦ ?_)
        measurable_const)
      exact measurable_mat_mul_ev (fun _ ↦ A - mat idx)
        (fun ω : TwoSidedCoreSpace F ε δ ↦ coreRightSketch F ε δ ω.1.1 i j)
        (fun _ _ ↦ measurable_const)
        (fun a b ↦ (measurable_coreRightSketch_ev F ε δ i j a b).comp
          (measurable_fst.comp measurable_fst)) row col
    let phi (ω : TwoSidedCoreSpace F ε δ) :
        ((Bool × Fin F.card × (Fin F.card → Bool)) × (Fin q → Fin F.card.factorial)) ×
          (Fin r → Fin F.card → Bool) :=
      ((idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
          hF.card_pos mat ε M A (coreLeftSketch F ε δ ω.2)
          (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b) ω.1.2 i.1 i.isLt.le,
        ω.1.2 i),
       fun j idx ↦ decide ((open scoped Matrix.Norms.Frobenius in
         ‖(A - mat idx) * coreRightSketch F ε δ ω.1.1 i j‖) ≤ (1 + ε / 12) * M))
    let P₀ : Set
        (((Bool × Fin F.card × (Fin F.card → Bool)) × (Fin q → Fin F.card.factorial)) ×
          (Fin r → Fin F.card → Bool)) :=
      {p | p.1.1.1 = false ∧ (maskSet p.1.1.2.2).Nonempty ∧
        ∃ j : Fin r,
          let S' := (maskSet p.1.1.2.2).filter fun idx ↦ p.2 j idx = true
          (maskSet p.1.1.2.2).card ≤ 2 ^ s * S'.card ∧
          ∀ t : Fin q, maskSampleIdx hF.card_pos p.1.1.2.2 (p.1.2 t) ∉ S'}
    have hEi_eq : E_i = phi ⁻¹' P₀ := by
      ext ω
      simp only [E_i, CoreBadSampRound, Set.mem_ofPred_eq, Set.mem_preimage, P₀, phi]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun j ↦ ?_
      let mask₀ := (idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
        hF.card_pos mat ε M A (coreLeftSketch F ε δ ω.2)
        (fun a b ↦ coreRightSketch F ε δ ω.1.1 a b) ω.1.2 i.1 i.isLt.le).2.2
      have hS_eq : ((maskSet mask₀).filter fun idx ↦
          decide ((open scoped Matrix.Norms.Frobenius in
            ‖(A - mat idx) * coreRightSketch F ε δ ω.1.1 i j‖) ≤ (1 + ε / 12) * M) = true) =
          (maskSet mask₀).filter fun idx ↦
            (open scoped Matrix.Norms.Frobenius in
              ‖(A - mat idx) * coreRightSketch F ε δ ω.1.1 i j‖) ≤ (1 + ε / 12) * M := by
        ext idx; simp
      dsimp only [mask₀] at hS_eq
      rw [hS_eq]
    have hEi_meas : MeasurableSet E_i := by
      rw [hEi_eq]
      exact (Set.to_countable P₀).measurableSet.preimage ((hst_m.prodMk hui_m).prodMk hsm_m)
    let μ₀ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin F.card.factorial))
    let _ : Nonempty (Fin F.card.factorial) := ⟨⟨0, Nat.factorial_pos F.card⟩⟩
    have : IsProbabilityMeasure μ₀ := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
    let μ_u : Measure (Fin q → Fin F.card.factorial) := Measure.pi fun _ ↦ μ₀
    let μ_rest : Measure (Fin s → Fin q → Fin F.card.factorial) := Measure.pi fun _ ↦ μ_u
    let P_R := twoSidedCoreRightMeasure F ε δ
    let P_U := twoSidedCoreSampleMeasure F δ
    let P_L := rademacherSketchMeasure n (twoSidedCoreLeftCols F ε δ)
    have hprodL : (twoSidedCoreMeasure F ε δ) E_i =
        ∫⁻ ωL : TwoSidedCoreLeftSpace F ε δ, (P_R.prod P_U) {x | (x, ωL) ∈ E_i} ∂P_L := by
      rw [twoSidedCoreMeasure_def]
      exact Measure.prod_apply_symm hEi_meas
    have hprodR (ωL : TwoSidedCoreLeftSpace F ε δ) :
        (P_R.prod P_U) {x | (x, ωL) ∈ E_i} =
          ∫⁻ ωR : TwoSidedCoreRightSpace F ε δ, P_U {ωU | ((ωR, ωU), ωL) ∈ E_i} ∂P_R :=
      Measure.prod_apply (hEi_meas.preimage (measurable_id.prodMk measurable_const))
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (s + 1) ↦ μ_u) i).symm
    have hprodU (ωL : TwoSidedCoreLeftSpace F ε δ) (ωR : TwoSidedCoreRightSpace F ε δ) :
        P_U {ωU | ((ωR, ωU), ωL) ∈ E_i} =
          ∫⁻ rest : Fin s → Fin q → Fin F.card.factorial,
            μ_u {u_i | ((ωR, Fin.insertNth i u_i rest), ωL) ∈ E_i} ∂μ_rest := by
      let S_U : Set (TwoSidedCoreSampleSpace F δ) := {ωU | ((ωR, ωU), ωL) ∈ E_i}
      have hSU_meas : MeasurableSet S_U :=
        hEi_meas.preimage ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      have hpre_eq : P_U S_U = (μ_u.prod μ_rest)
          ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (s + 1) ↦ Fin q → Fin F.card.factorial) i).symm ⁻¹' S_U) := by
        dsimp only [P_U]; rw [twoSidedCoreSampleMeasure_def]
        simpa using (hmp.measure_preimage hSU_meas.nullMeasurableSet).symm
      rw [hpre_eq]
      have hpre_meas : MeasurableSet
          ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (s + 1) ↦ Fin q → Fin F.card.factorial) i).symm ⁻¹' S_U) :=
        hSU_meas.preimage hmp.measurable
      rw [Measure.prod_apply_symm hpre_meas]
      refine lintegral_congr fun rest ↦ congrArg μ_u ?_
      ext u_i
      change ((ωR, (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (s + 1) ↦ Fin q → Fin F.card.factorial) i).symm (u_i, rest)), ωL) ∈ E_i ↔
        ((ωR, Fin.insertNth i u_i rest), ωL) ∈ E_i
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
    have hfiber (ωL : TwoSidedCoreLeftSpace F ε δ) (ωR : TwoSidedCoreRightSpace F ε δ)
        (rest : Fin s → Fin q → Fin F.card.factorial) :
        μ_u {u_i | ((ωR, Fin.insertNth i u_i rest), ωL) ∈ E_i} ≤
          ENNReal.ofReal (δ / (8 * (s + 1 : ℝ))) := by
      let u₀ : Fin q → Fin F.card.factorial := fun _ ↦ ⟨0, Nat.factorial_pos F.card⟩
      let Ψ := coreLeftSketch F ε δ ωL
      let Rsk : Fin (s + 1) → Fin r → Matrix (Fin n) (Fin (twoSidedCoreRightCols F ε δ)) ℝ :=
        fun a b ↦ coreRightSketch F ε δ ωR a b
      let st₀ := idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
        hF.card_pos mat ε M A Ψ Rsk (Fin.insertNth i u₀ rest) i.1 i.isLt.le
      have hst_indep (u_i : Fin q → Fin F.card.factorial) :
          idealState (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
            hF.card_pos mat ε M A Ψ Rsk (Fin.insertNth i u_i rest) i.1 i.isLt.le = st₀ :=
        idealState_eq_of_lt (twoSidedCoreRightSketches_pos F) (twoSidedCoreSampleSize_pos F δ)
          hF.card_pos mat ε M A Ψ Rsk i.1 i.isLt.le fun a ha ↦
            insertNth_eq_of_ne i u_i u₀ rest (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt ha))
      by_cases hact : st₀.1 = false ∧ (maskSet st₀.2.2).Nonempty
      · let S_j (j : Fin r) : Finset (Fin F.card) := by
          open scoped Matrix.Norms.Frobenius in
          exact (maskSet st₀.2.2).filter fun idx ↦ ‖(A - mat idx) * Rsk i j‖ ≤ (1 + ε / 12) * M
        let activeJ : Finset (Fin r) :=
          Finset.univ.filter fun j ↦ (maskSet st₀.2.2).card ≤ 2 ^ s * (S_j j).card
        let badJ (j : Fin r) : Set (Fin q → Fin F.card.factorial) :=
          {u_i | ∀ t : Fin q, maskSampleIdx hF.card_pos st₀.2.2 (u_i t) ∉ S_j j}
        have hsub : {u_i | ((ωR, Fin.insertNth i u_i rest), ωL) ∈ E_i} ⊆
            ⋃ j ∈ activeJ, badJ j := by
          intro u_i hu_i
          have hst_u : idealState (twoSidedCoreRightSketches_pos F)
              (twoSidedCoreSampleSize_pos F δ) hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M A
              (coreLeftSketch F ε δ ωL) (fun a b ↦ coreRightSketch F ε δ ωR a b)
              (Fin.insertNth i u_i rest) i.1 i.isLt.le = st₀ := hst_indep u_i
          obtain ⟨_, _, j, hj_card, hj_miss⟩ := hu_i
          dsimp only at hj_miss
          rw [hst_u] at hj_card
          rw [hst_u, Fin.insertNth_apply_same] at hj_miss
          exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_card⟩) hj_miss
        have hbadJ_le (j : Fin r) (hj : j ∈ activeJ) :
            μ_u.real (badJ j) ≤ δ / (8 * (s + 1 : ℝ) * (r : ℝ)) := by
          have hj_card : (maskSet st₀.2.2).card ≤ 2 ^ s * (S_j j).card :=
            (Finset.mem_filter.mp hj).2
          have hSj_sub : S_j j ⊆ maskSet st₀.2.2 := by
            dsimp only [S_j]; exact Finset.filter_subset _ _
          have hprob := uniformOn_pi_maskSample_all_notMem_le hF.card_pos st₀.2.2 hact.2
            hSj_sub (q := q)
          have hmask_pos : (0 : ℝ) < (maskSet st₀.2.2).card := Nat.cast_pos.mpr hact.2.card_pos
          have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
          have hratio :
              (1 : ℝ) / (2 : ℝ) ^ s ≤ ((S_j j).card : ℝ) / ((maskSet st₀.2.2).card : ℝ) := by
            rw [div_le_div_iff₀ h2s_pos hmask_pos, one_mul]
            exact_mod_cast hj_card.trans_eq (Nat.mul_comm _ _)
          have hexp_arg : -(q : ℝ) * (((S_j j).card : ℝ) / ((maskSet st₀.2.2).card : ℝ)) ≤
              -Real.log (8 * (s + 1 : ℝ) * (r : ℝ) / δ) := by
            have hq_div : Real.log (8 * (s + 1 : ℝ) * (r : ℝ) / δ) ≤ (q : ℝ) / (2 : ℝ) ^ s :=
              (le_div_iff₀ h2s_pos).mpr (by rw [mul_comm]; exact hq_lo)
            calc -(q : ℝ) * (((S_j j).card : ℝ) / ((maskSet st₀.2.2).card : ℝ))
                ≤ -(q : ℝ) * (1 / (2 : ℝ) ^ s) := by nlinarith
              _ = -((q : ℝ) / (2 : ℝ) ^ s) := by ring
              _ ≤ -Real.log (8 * (s + 1 : ℝ) * (r : ℝ) / δ) := neg_le_neg hq_div
          have hexp_bound : Real.exp (-(q : ℝ) * (((S_j j).card : ℝ) /
              ((maskSet st₀.2.2).card : ℝ))) ≤ δ / (8 * (s + 1 : ℝ) * (r : ℝ)) :=
            (Real.exp_le_exp.mpr hexp_arg).trans_eq (by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
          exact hprob.trans hexp_bound
        have hreal_le : μ_u.real {u_i | ((ωR, Fin.insertNth i u_i rest), ωL) ∈ E_i} ≤
            δ / (8 * (s + 1 : ℝ)) := by
          calc μ_u.real {u_i | ((ωR, Fin.insertNth i u_i rest), ωL) ∈ E_i}
              ≤ μ_u.real (⋃ j ∈ activeJ, badJ j) := measureReal_mono hsub (measure_ne_top _ _)
            _ ≤ ∑ j ∈ activeJ, μ_u.real (badJ j) := measureReal_biUnion_finset_le activeJ badJ
            _ ≤ ∑ _j ∈ activeJ, δ / (8 * (s + 1 : ℝ) * (r : ℝ)) :=
                Finset.sum_le_sum fun j hj ↦ hbadJ_le j hj
            _ = (activeJ.card : ℝ) * (δ / (8 * (s + 1 : ℝ) * (r : ℝ))) := by
                simp [Finset.sum_const]
            _ ≤ (r : ℝ) * (δ / (8 * (s + 1 : ℝ) * (r : ℝ))) := by
                have hle : (activeJ.card : ℝ) ≤ (r : ℝ) := by
                  exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin r)
                exact mul_le_mul_of_nonneg_right hle (by positivity)
            _ = δ / (8 * (s + 1 : ℝ)) := by field_simp [hs1_pos.ne', hr_pos.ne']
        rw [measureReal_def] at hreal_le
        exact (ENNReal.ofReal_toReal (measure_ne_top μ_u _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal hreal_le)
      · have hempty : {u_i | ((ωR, Fin.insertNth i u_i rest), ωL) ∈ E_i} = ∅ := by
          ext u_i
          have hst_u : idealState (twoSidedCoreRightSketches_pos F)
              (twoSidedCoreSampleSize_pos F δ) hF.card_pos (fun idx ↦ (finsetIdx F idx).1) ε M A
              (coreLeftSketch F ε δ ωL) (fun a b ↦ coreRightSketch F ε δ ωR a b)
              (Fin.insertNth i u_i rest) i.1 i.isLt.le = st₀ := hst_indep u_i
          simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, -⟩
          rw [hst_u] at h1 h2
          exact hact ⟨h1, h2⟩
        rw [hempty, measure_empty]
        exact zero_le
    have hEi_enn : (twoSidedCoreMeasure F ε δ) E_i ≤ ENNReal.ofReal (δ / (8 * (s + 1 : ℝ))) := by
      rw [hprodL]
      calc ∫⁻ ωL, (P_R.prod P_U) {x | (x, ωL) ∈ E_i} ∂P_L
          ≤ ∫⁻ _ωL, ENNReal.ofReal (δ / (8 * (s + 1 : ℝ))) ∂P_L := by
            refine lintegral_mono fun ωL ↦ ?_
            rw [hprodR ωL]
            calc ∫⁻ ωR, P_U {ωU | ((ωR, ωU), ωL) ∈ E_i} ∂P_R
                ≤ ∫⁻ _ωR, ENNReal.ofReal (δ / (8 * (s + 1 : ℝ))) ∂P_R := by
                  refine lintegral_mono fun ωR ↦ ?_
                  rw [hprodU ωL ωR]
                  calc ∫⁻ rest, μ_u {u_i | ((ωR, Fin.insertNth i u_i rest), ωL) ∈ E_i} ∂μ_rest
                      ≤ ∫⁻ _rest, ENNReal.ofReal (δ / (8 * (s + 1 : ℝ))) ∂μ_rest :=
                        lintegral_mono (hfiber ωL ωR)
                    _ = ENNReal.ofReal (δ / (8 * (s + 1 : ℝ))) := by simp [measure_univ]
              _ = ENNReal.ofReal (δ / (8 * (s + 1 : ℝ))) := by simp [measure_univ]
        _ = ENNReal.ofReal (δ / (8 * (s + 1 : ℝ))) := by simp [measure_univ]
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hEi_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  dsimp only [CoreBadSamp]
  calc (twoSidedCoreMeasure F ε δ).real (⋃ i : Fin (s + 1), CoreBadSampRound F hF ε δ M A i)
      ≤ ∑ i : Fin (s + 1), (twoSidedCoreMeasure F ε δ).real (CoreBadSampRound F hF ε δ M A i) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin (s + 1), δ / (8 * (s + 1 : ℝ)) := Finset.sum_le_sum fun i _ ↦ hround i
    _ = ((s + 1 : ℝ)) * (δ / (8 * (s + 1 : ℝ))) := by simp [Finset.sum_const]
    _ = δ / 8 := by field_simp [hs1_pos.ne']

end LeftAndSampEvents

end Papers.arxiv_2507_19290
