module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Yassir Jedra, Maryam Fazel,
   Sarah Dean, "Finite Sample Identification of Partially Observed Bilinear Dynamical Systems",
   arXiv:2501.07652 (v2), https://arxiv.org/abs/2501.07652. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07652.InputHypercontractivity
public import Papers.arxiv_2501_07652.CovariateMoments
public import Papers.arxiv_2501_07652.CovariateFeatures
public import Papers.arxiv_2501_07652.ConcentrationTools
public import PaperLib.Probability.Concentration.MatrixChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Persistence of Excitation for Kronecker Covariate Gram Matrices

Formalizes Section 4.1 (Theorem 2, `thm:persistence`, `main.tex:1506-1515`), Appendix B.3
(`main.tex:1985-2088`), Remark B.1 (`main.tex:2090-2103`), and spherical Matrix Chernoff
persistence for Theorem 1 (`thm:main`, `main.tex:1455`) of `arXiv:2501.07652v2` under
standard Lean axioms: mod-`(L + 1)` residue blocking (`residueBlock`), fixed-vector Bernstein
tail (`measure_sum_inner_covariateVec_sq_le`), expected trace/Markov and `ε`-net persistence
(`measure_lambdaMin_covariateGramMatrix_ge_exact` with `32` and
`measure_lambdaMin_covariateGramMatrix_ge` with `128`), Remark B.1 `1 / (4 d_u)`-net
(`measure_lambdaMin_covariateGramMatrix_ge_spherical_net`), and Matrix Chernoff persistence
(`measure_lambdaMin_covariateGramMatrix_ge_of_uniformScaledSphere` with `16`).
-/

public section
noncomputable section

namespace Papers.arxiv_2501_07652

open MeasureTheory ProbabilityTheory Metric
open scoped InnerProductSpace RealInnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder ENNReal NNReal BigOperators

/-! ### 1. Residue Blocking and Disjoint-Block `iIndepFun` -/

section ResidueBlocking

/-- The mod-`(L + 1)` residue block of time indices in `[L, T]`. -/
def residueBlock (L T : ℕ) (k : Fin (L + 1)) : Finset ℕ :=
  (Finset.Icc L T).filter (fun t ↦ t % (L + 1) = k.1)

/-- Definitional unfolding of `residueBlock`. -/
theorem residueBlock_def (L T : ℕ) (k : Fin (L + 1)) :
    residueBlock L T k = (Finset.Icc L T).filter (fun t ↦ t % (L + 1) = k.1) := by rfl

/-- Membership characterization for `residueBlock`. -/
@[simp] theorem mem_residueBlock {L T t : ℕ} {k : Fin (L + 1)} :
    t ∈ residueBlock L T k ↔ t ∈ Finset.Icc L T ∧ t % (L + 1) = k.1 := Finset.mem_filter

/-- Partitioning a sum over `Finset.Icc L T` across the `L + 1` mod-`(L + 1)` residue blocks. -/
theorem sum_Icc_eq_sum_residueBlock {α : Type*} [AddCommMonoid α] (L T : ℕ) (f : ℕ → α) :
    ∑ t ∈ Finset.Icc L T, f t = ∑ k : Fin (L + 1), ∑ t ∈ residueBlock L T k, f t := by
  let g : ℕ → Fin (L + 1) := fun t ↦ ⟨t % (L + 1), Nat.mod_lt t (Nat.succ_pos L)⟩
  rw [← Finset.sum_fiberwise (Finset.Icc L T) g f]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t; simp [residueBlock, g, Fin.ext_iff]

/-- Total cardinality of the mod-`(L + 1)` residue blocks for `L ≤ T`. -/
theorem sum_card_residueBlock {L T : ℕ} (hLT : L ≤ T) :
    ∑ k : Fin (L + 1), (residueBlock L T k).card = T - L + 1 := by
  have hpart := sum_Icc_eq_sum_residueBlock L T (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at hpart
  omega

/-- Lower bound `(T - L + 1) / (L + 1) ≤ (residueBlock L T k).card` for `L ≤ T`. -/
theorem div_le_card_residueBlock {L T : ℕ} (hLT : L ≤ T) (k : Fin (L + 1)) :
    (T - L + 1) / (L + 1) ≤ (residueBlock L T k).card := by
  set q : ℕ := (T - L + 1) / (L + 1)
  let r : ℕ := if L ≤ k.1 then k.1 - L else k.1 + 1
  let φ : Fin q → ℕ := fun i ↦ L + r + i.1 * (L + 1)
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin q)), φ i ∈ residueBlock L T k := fun i _ ↦ by
    have hq_mul : (i.1 + 1) * (L + 1) ≤ T - L + 1 :=
      (Nat.mul_le_mul_right (L + 1) i.isLt).trans (Nat.div_mul_le_self (T - L + 1) (L + 1))
    have hr_le : r ≤ L := by dsimp only [r]; split_ifs <;> omega
    have hT_le : φ i ≤ T := by
      have : φ i < L + (i.1 + 1) * (L + 1) := by dsimp only [φ]; linarith
      omega
    have hmod : φ i % (L + 1) = k.1 := by
      dsimp only [φ]; rw [Nat.add_mul_mod_self_right]; dsimp only [r]
      split_ifs with hLk
      · rw [show L + (k.1 - L) = k.1 by omega, Nat.mod_eq_of_lt k.isLt]
      · rw [show L + (k.1 + 1) = k.1 + 1 * (L + 1) by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    exact mem_residueBlock.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [φ]; omega, hT_le⟩, hmod⟩
  have hinj : Set.InjOn φ (Finset.univ : Finset (Fin q)) := fun i₁ _ i₂ _ h ↦ Fin.ext
    (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos L)
      (show i₁.1 * (L + 1) = i₂.1 * (L + 1) by dsimp only [φ] at h; omega))
  simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn φ hmaps hinj

/-- When `L ≤ T` and `2 * (L + 1) ≤ T - L + 1`, every block is nonempty and has size at least
`(T - L + 1) / (2 * (L + 1))`. -/
theorem card_residueBlock_ge_half {L T : ℕ} (hLT : L ≤ T) (h2 : 2 * (L + 1) ≤ T - L + 1)
    (k : Fin (L + 1)) :
    1 ≤ (residueBlock L T k).card ∧
      (T - L + 1 : ℝ) / (2 * (L + 1 : ℝ)) ≤ ((residueBlock L T k).card : ℝ) := by
  set q : ℕ := (T - L + 1) / (L + 1)
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (Nat.succ_pos L)).mpr (by linarith)
  have hq_le : q ≤ (residueBlock L T k).card := div_le_card_residueBlock hLT k
  have hnat : T - L + 1 ≤ 2 * q * (L + 1) := by
    calc T - L + 1 ≤ (L + 1) * (q + 1) := (Nat.lt_mul_div_succ _ (Nat.succ_pos L)).le
      _ ≤ (L + 1) * (2 * q) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * q * (L + 1) := by ring
  have hcast : (T - L + 1 : ℝ) ≤ 2 * ((residueBlock L T k).card : ℝ) * (L + 1 : ℝ) := by
    have hreal : ((T - L + 1 : ℕ) : ℝ) ≤ ((2 * q * (L + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_sub hLT, Nat.cast_one] at hreal; push_cast at hreal
    have hq_real : (q : ℝ) ≤ ((residueBlock L T k).card : ℝ) := by exact_mod_cast hq_le
    nlinarith [show (0 : ℝ) ≤ (L + 1 : ℝ) by positivity]
  exact ⟨by omega, (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (L + 1 : ℝ))).mpr (by linarith)⟩

private theorem measurable_blockSigma_covariateVec {Ω : Type*} {p : ℕ}
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin p)) {L t : ℕ} (hLt : L ≤ t) :
    Measurable[TauCeti.Probability.blockSigma u {s | t - L ≤ s ∧ s ≤ t}]
      (fun ω ↦ covariateVec (fun s ↦ u s ω) L t) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma u {s | t - L ≤ s ∧ s ≤ t}
  rw [show (fun ω ↦ covariateVec (fun s ↦ u s ω) L t) =
      fun ω ↦ covariateWindowMap p L (fun r ↦ u (t - r.1) ω) from
    funext fun ω ↦ (covariateWindowMap_eq (fun s ↦ u s ω) L t).symm]
  refine (measurable_covariateWindowMap p L).comp (measurable_pi_iff.mpr fun r ↦ ?_)
  exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := u)
    (show t - r.1 ∈ {s | t - L ≤ s ∧ s ≤ t} from ⟨by have := r.isLt; omega, Nat.sub_le t r.1⟩)

private theorem iIndepFun_of_measurable_blockSigma_local
    {Ω ι ι' : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β : Type*} [MeasurableSpace β] {Z : ι → Ω → β} (hZ : iIndepFun Z μ)
    (hZ_meas : ∀ i, Measurable (Z i))
    {γ : Type*} [MeasurableSpace γ]
    {B : ι' → Set ι} (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (B t₁) (B t₂))
    {f : ι' → Ω → γ}
    (hf : ∀ t, Measurable[TauCeti.Probability.blockSigma Z (B t)] (f t)) :
    iIndepFun f μ := by
  have _ := hZ.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj_union : Disjoint (B a) (⋃ t ∈ s, B t) := by
      refine Set.disjoint_left.mpr fun x hxa hxs ↦ ?_
      rcases Set.mem_iUnion.mp hxs with ⟨t, hxt'⟩
      rcases Set.mem_iUnion.mp hxt' with ⟨hts, hxt⟩
      exact Set.disjoint_left.mp (hdisj (fun h ↦ ha (by subst h; exact hts))) hxa hxt
    let X : Ω → γ := f a
    let Y : Ω → (s → γ) := fun ω t ↦ f t.1 ω
    have hX_bm : Measurable[TauCeti.Probability.blockSigma Z (B a)] X := hf a
    have hY_bm : Measurable[TauCeti.Probability.blockSigma Z (⋃ t ∈ s, B t)] Y :=
      (@measurable_pi_iff Ω s (fun _ ↦ γ)
        (TauCeti.Probability.blockSigma Z (⋃ t ∈ s, B t)) _ Y).mpr fun t ↦
        (hf t.1).mono (TauCeti.Probability.blockSigma_mono (Z := Z) (S := B t.1)
          (T := ⋃ t' ∈ s, B t') fun x hx ↦
            Set.mem_iUnion.mpr ⟨t.1, Set.mem_iUnion.mpr ⟨t.2, hx⟩⟩) le_rfl
    have hind_XY : IndepFun X Y μ :=
      TauCeti.Probability.indepFun_of_measurable_blockSigma
        (hZ.precomp Subtype.val_injective) (fun i _ ↦ hZ_meas i) hdisj_union hX_bm hY_bm
    let A : Set γ := sets a
    let C : Set (s → γ) :=
      ⋂ t ∈ (Finset.univ : Finset s), (fun g : s → γ ↦ g t) ⁻¹' sets t.1
    have hA_m : MeasurableSet A := hsets a (Finset.mem_insert_self a s)
    have hC_m : MeasurableSet C := Finset.measurableSet_biInter Finset.univ fun t _ ↦
      (hsets t.1 (Finset.mem_insert_of_mem t.2)).preimage (measurable_pi_apply t)
    have hY_pre : Y ⁻¹' C = ⋂ t ∈ s, f t ⁻¹' sets t := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iInter, Y, C]
      exact ⟨fun h t ht ↦ h ⟨t, ht⟩ (Finset.mem_univ _), fun h ⟨t, ht⟩ _ ↦ h t ht⟩
    have hinter : (⋂ t ∈ insert a s, f t ⁻¹' sets t) = (X ⁻¹' A) ∩ (Y ⁻¹' C) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff, Set.mem_preimage,
        X, Y, A, C]
      exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun ⟨t, ht⟩ _ ↦ h t (Or.inr ht)⟩,
        fun ⟨ha', hs'⟩ t ht ↦ ht.elim (fun heq ↦ by subst heq; exact ha')
          (fun hts ↦ hs' ⟨t, hts⟩ (Finset.mem_univ _))⟩
    rw [hinter, hind_XY.measure_inter_preimage_eq_mul A C hA_m hC_m, hY_pre,
      ih (fun t ht ↦ hsets t (Finset.mem_insert_of_mem ht)), Finset.prod_insert ha]

/-- Mutual independence of the covariate vectors along each mod-`(L + 1)` residue block, proved
via disjoint-block independence (`TauCeti.Probability.indepFun_of_measurable_blockSigma`). -/
theorem iIndepFun_covariateVec_residueBlock {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hu_ind : iIndepFun u μ)
    (hu_meas : ∀ s, Measurable (u s)) (L T : ℕ) (k : Fin (L + 1)) :
    iIndepFun (fun (t : residueBlock L T k) ω ↦ covariateVec (fun s ↦ u s ω) L t.1) μ := by
  let B : residueBlock L T k → Set ℕ := fun t ↦ {s | t.1 - L ≤ s ∧ s ≤ t.1}
  have hdisj : Pairwise fun t₁ t₂ : residueBlock L T k ↦ Disjoint (B t₁) (B t₂) := by
    intro t₁ t₂ hne
    have hm₁ := mem_residueBlock.mp t₁.2; have hm₂ := mem_residueBlock.mp t₂.2
    have hL₁ : L ≤ t₁.1 := (Finset.mem_Icc.mp hm₁.1).1
    have hL₂ : L ≤ t₂.1 := (Finset.mem_Icc.mp hm₂.1).1
    have hdiv_step {a b : ℕ} (hab : a < b) (ha : a % (L + 1) = k.1)
        (hb : b % (L + 1) = k.1) : a + (L + 1) ≤ b := by
      have hda := Nat.div_add_mod a (L + 1); have hdb := Nat.div_add_mod b (L + 1)
      have hlt : a / (L + 1) < b / (L + 1) := by
        by_contra h; nlinarith [Nat.mul_le_mul_left (L + 1) (Nat.le_of_not_lt h)]
      nlinarith [Nat.mul_le_mul_left (L + 1) (hlt : a / (L + 1) + 1 ≤ b / (L + 1))]
    refine Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    simp only [B, Set.mem_ofPred_eq] at hs₁ hs₂
    rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with h | h
    · have := hdiv_step h hm₁.2 hm₂.2; omega
    · have := hdiv_step h hm₂.2 hm₁.2; omega
  exact iIndepFun_of_measurable_blockSigma_local hu_ind hu_meas hdisj fun t ↦
    measurable_blockSigma_covariateVec u (Finset.mem_Icc.mp (mem_residueBlock.mp t.2).1).1

end ResidueBlocking

/-! ### 2. Fixed-Vector Lower Tail (`main.tex:1995-2027`) -/

section FixedVectorTail

private theorem measureReal_biUnion_finset_le_poe {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset α) (f : α → Set Ω) :
    μ.real (⋃ a ∈ s, f a) ≤ ∑ a ∈ s, μ.real (f a) :=
  (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
    (measure_biUnion_finset_le s f)).trans_eq (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _)

private theorem sum_card_residueBlock_real {L T : ℕ} (hLT : L ≤ T) :
    ∑ k : Fin (L + 1), ((residueBlock L T k).card : ℝ) = (T - L + 1 : ℝ) := by
  have hnat : ((∑ k : Fin (L + 1), (residueBlock L T k).card : ℕ) : ℝ) =
      ((T - L + 1 : ℕ) : ℝ) := by exact_mod_cast sum_card_residueBlock hLT
  push_cast at hnat; rwa [Nat.cast_sub hLT] at hnat

private theorem cauchy_schwarz_sum_sqrt_card_residueBlock {L T : ℕ} (hLT : L ≤ T) :
    ∑ k : Fin (L + 1), Real.sqrt ((residueBlock L T k).card : ℝ) ≤
      Real.sqrt ((L + 1 : ℝ) * (T - L + 1 : ℝ)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin (L + 1) ↦ (1 : ℝ)) (fun k ↦ Real.sqrt ((residueBlock L T k).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ k : Fin (L + 1), (Real.sqrt ((residueBlock L T k).card : ℝ)) ^ 2 =
      (T - L + 1 : ℝ) := by
    simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]; exact sum_card_residueBlock_real hLT
  rw [hsq] at hcs; push_cast at hcs; exact Real.le_sqrt_of_sq_le hcs

/-- Fixed-vector one-sided lower tail bound (Steps 1–2 of `\label{thm:persistence}`,
`main.tex:1995-2017`) using weighted block thresholds and Cauchy–Schwarz, without any
`(L + 1) ∣ (T - L + 1)` divisibility assumption. -/
theorem measure_sum_inner_covariateVec_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p L T : ℕ}
    (hL : 1 ≤ L) (hLT : L ≤ T) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    (hu : HasInputDistPropsNonneg u γ μ)
    {v : EuclideanSpace ℝ (CovariateIdx p L)} (hv : ‖v‖ = 1) {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | ∑ t ∈ Finset.Icc L T, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ≤
        (T - L + 1 : ℝ) * (1 - η)} ≤
      (L + 1 : ℝ) * Real.exp (-((T - L + 1 : ℝ) * η ^ 2 /
        (2 * (L + 1 : ℝ) * ((L : ℝ) * max 3 γ ^ (L + 1))))) := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  let Ξ : ℝ := (L : ℝ) * max 3 γ ^ (L + 1)
  have hM3 : (3 : ℝ) ≤ max 3 γ := le_max_left 3 γ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hΞ : 0 < Ξ := by positivity
  have hTL_pos : (0 : ℝ) < (T - L + 1 : ℝ) := by linarith [show (L : ℝ) ≤ T by exact_mod_cast hLT]
  let ηk : Fin (L + 1) → ℝ := fun k ↦
    η * Real.sqrt ((T - L + 1 : ℝ) / ((L + 1 : ℝ) * ((residueBlock L T k).card : ℝ)))
  let K_ne : Finset (Fin (L + 1)) := Finset.univ.filter fun k ↦ (residueBlock L T k).Nonempty
  have hK_ne : K_ne.Nonempty :=
    ⟨⟨L % (L + 1), Nat.mod_lt L (Nat.succ_pos L)⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨L, mem_residueBlock.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hLT⟩, rfl⟩⟩⟩⟩
  have hkne_empty (k : Fin (L + 1)) (hk : k ∉ K_ne) : residueBlock L T k = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp fun h ↦
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hsum_thresh : (T - L + 1 : ℝ) * (1 - η) ≤
      ∑ k ∈ K_ne, ((residueBlock L T k).card : ℝ) * (1 - ηk k) := by
    have hterm_η (k : Fin (L + 1)) : ((residueBlock L T k).card : ℝ) * ηk k =
        η * Real.sqrt ((T - L + 1 : ℝ) / (L + 1 : ℝ)) *
          Real.sqrt ((residueBlock L T k).card : ℝ) := by
      dsimp only [ηk]
      by_cases hcard : (residueBlock L T k).card = 0
      · simp [hcard]
      · have hcp : (0 : ℝ) < ((residueBlock L T k).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
        have hsqrt_div : Real.sqrt ((T - L + 1 : ℝ) / ((L + 1 : ℝ) *
              ((residueBlock L T k).card : ℝ))) =
            Real.sqrt ((T - L + 1 : ℝ) / (L + 1 : ℝ)) /
              Real.sqrt ((residueBlock L T k).card : ℝ) := by
          rw [← Real.sqrt_div (div_nonneg hTL_pos.le (by positivity))]
          congr 1; field_simp
        rw [hsqrt_div]; field_simp [(Real.sqrt_pos.mpr hcp).ne']
        rw [Real.sq_sqrt hcp.le]; ring
    have hcs_η : ∑ k : Fin (L + 1), ((residueBlock L T k).card : ℝ) * ηk k ≤
        η * (T - L + 1 : ℝ) := by
      simp_rw [hterm_η, ← Finset.mul_sum]
      calc _ ≤ η * Real.sqrt ((T - L + 1 : ℝ) / (L + 1 : ℝ)) *
              Real.sqrt ((L + 1 : ℝ) * (T - L + 1 : ℝ)) := by
            gcongr; exact cauchy_schwarz_sum_sqrt_card_residueBlock hLT
        _ = η * (T - L + 1 : ℝ) := by
            rw [mul_assoc, ← Real.sqrt_mul (div_nonneg hTL_pos.le (by positivity)),
              show (T - L + 1 : ℝ) / (L + 1 : ℝ) * ((L + 1 : ℝ) * (T - L + 1 : ℝ)) =
                (T - L + 1 : ℝ) ^ 2 by field_simp, Real.sqrt_sq hTL_pos.le]
    have hkne_eq : ∑ k ∈ K_ne, ((residueBlock L T k).card : ℝ) * (1 - ηk k) =
        ∑ k : Fin (L + 1), ((residueBlock L T k).card : ℝ) * (1 - ηk k) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by simp [hkne_empty k hk]
    rw [hkne_eq]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_card_residueBlock_real hLT]
    linarith
  have hsub : {ω | ∑ t ∈ Finset.Icc L T, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ≤
        (T - L + 1 : ℝ) * (1 - η)} ⊆
      ⋃ k ∈ K_ne, {ω | ∑ t ∈ residueBlock L T k,
          ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ≤
        ((residueBlock L T k).card : ℝ) * (1 - ηk k)} := by
    intro ω hω
    change ∑ t ∈ Finset.Icc L T, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ≤
      (T - L + 1 : ℝ) * (1 - η) at hω
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have hstrict := Finset.sum_lt_sum_of_nonempty hK_ne hnot
    have hsum_eq : ∑ k ∈ K_ne, ∑ t ∈ residueBlock L T k,
          ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 =
        ∑ t ∈ Finset.Icc L T, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 := by
      rw [sum_Icc_eq_sum_residueBlock]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by simp [hkne_empty k hk]
    linarith
  have hblock (k : Fin (L + 1)) (hk : k ∈ K_ne) :
      μ.real {ω | ∑ t ∈ residueBlock L T k, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ≤
          ((residueBlock L T k).card : ℝ) * (1 - ηk k)} ≤
        Real.exp (-((T - L + 1 : ℝ) * η ^ 2 / (2 * (L + 1 : ℝ) * Ξ))) := by
    let Z : residueBlock L T k → Ω → ℝ := fun t ω ↦
      ⟪v, covariateVec (fun s ↦ u s ω) L t.1⟫_ℝ ^ 2
    have hbern := measure_sum_le_of_nonneg_iIndepFun (Z := Z) (η := ηk k)
      (Finset.univ : Finset (residueBlock L T k))
      ((iIndepFun_covariateVec_residueBlock hu.iIndepFun hu.measurable L T k).comp
        (fun _ x ↦ ⟪v, x⟫_ℝ ^ 2) (fun _ ↦ by fun_prop))
      (fun t _ ↦ memLp_inner_covariateVec_sq_two hu
        (Finset.mem_Icc.mp (mem_residueBlock.mp t.2).1).1 v)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (fun t _ ↦ by
        rw [show ∫ ω, Z t ω ∂μ = ‖v‖ ^ 2 from integral_inner_covariateVec_sq hu
          (Finset.mem_Icc.mp (mem_residueBlock.mp t.2).1).1 v, hv, one_pow])
      hΞ
      (fun t _ ↦ by
        have h4 := integral_inner_covariateVec_pow_four_le hu hL
          (Finset.mem_Icc.mp (mem_residueBlock.mp t.2).1).1 v
        rw [hv, one_pow, mul_one] at h4
        simpa only [Z, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro _; ring] using h4)
      (mul_nonneg hη (Real.sqrt_nonneg _))
    rw [show {ω | ∑ t ∈ residueBlock L T k, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ≤
          ((residueBlock L T k).card : ℝ) * (1 - ηk k)} =
        {ω | ∑ t ∈ (Finset.univ : Finset (residueBlock L T k)), Z t ω ≤
          (((Finset.univ : Finset (residueBlock L T k)).card : ℝ) * (1 - ηk k))} by
      ext ω; simp only [Set.mem_ofPred_eq, Z, Finset.card_univ, Fintype.card_coe]
      rw [← Finset.sum_coe_sort]]
    refine hbern.trans_eq ?_
    have hc_pos : (0 : ℝ) < ((residueBlock L T k).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.mem_filter.mp hk).2.card_pos
    have hsq_ηk : (ηk k) ^ 2 =
        η ^ 2 * ((T - L + 1 : ℝ) / ((L + 1 : ℝ) * ((residueBlock L T k).card : ℝ))) := by
      dsimp only [ηk]; rw [mul_pow, Real.sq_sqrt (div_nonneg hTL_pos.le (by positivity))]
    rw [show ((Finset.univ : Finset (residueBlock L T k)).card : ℝ) =
      ((residueBlock L T k).card : ℝ) by simp, hsq_ηk]
    congr 1; field_simp [hc_pos.ne', hΞ.ne']
  calc μ.real {ω | ∑ t ∈ Finset.Icc L T, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ≤
          (T - L + 1 : ℝ) * (1 - η)}
      ≤ μ.real (⋃ k ∈ K_ne, {ω | ∑ t ∈ residueBlock L T k,
            ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ≤
          ((residueBlock L T k).card : ℝ) * (1 - ηk k)}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ k ∈ K_ne, μ.real {ω | ∑ t ∈ residueBlock L T k,
            ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ≤
          ((residueBlock L T k).card : ℝ) * (1 - ηk k)} :=
        measureReal_biUnion_finset_le_poe K_ne _
    _ ≤ ∑ _k ∈ K_ne, Real.exp (-((T - L + 1 : ℝ) * η ^ 2 / (2 * (L + 1 : ℝ) * Ξ))) :=
        Finset.sum_le_sum hblock
    _ = (K_ne.card : ℝ) * Real.exp (-((T - L + 1 : ℝ) * η ^ 2 / (2 * (L + 1 : ℝ) * Ξ))) := by
        simp
    _ ≤ (L + 1 : ℝ) * Real.exp (-((T - L + 1 : ℝ) * η ^ 2 / (2 * (L + 1 : ℝ) * Ξ))) := by
        gcongr; exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin (L + 1))

end FixedVectorTail

/-! ### 3. Expected Trace Markov, `ε`-Net Covering, and Theorem 4.1 (`\label{thm:persistence}`) -/

section PersistenceNet

private theorem measurable_covariateGramMatrix {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hu_meas : ∀ s, Measurable (u s)) (L T : ℕ) :
    Measurable (fun ω ↦ covariateGramMatrix (fun s ↦ u s ω) L T) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp_rw [covariateGramMatrix_apply]
  refine Finset.measurable_sum _ fun t _ ↦ ?_
  have hcov := measurable_covariateVec u hu_meas L t
  exact ((PiLp.continuous_apply 2 _ i).measurable.comp hcov).mul
    ((PiLp.continuous_apply 2 _ j).measurable.comp hcov)

/-- Expected trace of the empirical covariate Gram matrix (`main.tex:2041-2042`):
`𝔼[\mathrm{tr}(\tilde{U}^\top \tilde{U})] = (T - L + 1) d_{\tilde{u}}`. -/
theorem expected_trace_covariateGramMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L T : ℕ} (hLT : L ≤ T) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    (hu : HasInputDistPropsNonneg u γ μ) :
    ∫ ω, (covariateGramMatrix (fun s ↦ u s ω) L T).trace ∂μ =
      (T - L + 1 : ℝ) * (covariateDim p L : ℝ) := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  have hterm_int (t : ℕ) (ht : t ∈ Finset.Icc L T) (i : CovariateIdx p L) :
      Integrable (fun ω ↦ ⟪EuclideanSpace.single i (1 : ℝ),
        covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2) μ :=
    (memLp_inner_covariateVec_sq_two hu (Finset.mem_Icc.mp ht).1 _).integrable one_le_two
  have hnorm_sq (t : ℕ) (ω : Ω) : ‖covariateVec (fun s ↦ u s ω) L t‖ ^ 2 =
      ∑ i : CovariateIdx p L,
        ⟪EuclideanSpace.single i (1 : ℝ), covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.inner_single_left]
  have hnorm_exp (t : ℕ) (ht : t ∈ Finset.Icc L T) :
      ∫ ω, ‖covariateVec (fun s ↦ u s ω) L t‖ ^ 2 ∂μ = (covariateDim p L : ℝ) := by
    simp_rw [hnorm_sq t]; rw [integral_finsetSum _ fun i _ ↦ hterm_int t ht i]
    have hidx (i : CovariateIdx p L) :
        ∫ ω, ⟪EuclideanSpace.single i (1 : ℝ),
          covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ∂μ = 1 := by
      rw [integral_inner_covariateVec_sq hu (Finset.mem_Icc.mp ht).1 _, PiLp.norm_single]
      norm_num
    simp_rw [hidx, Finset.sum_const, Finset.card_univ, card_covariateIdx, nsmul_eq_mul, mul_one]
  simp_rw [trace_covariateGramMatrix]
  rw [integral_finsetSum _ fun t ht ↦ by
    simp_rw [hnorm_sq t]; exact integrable_finsetSum _ fun i _ ↦ hterm_int t ht i]
  calc ∑ t ∈ Finset.Icc L T, ∫ ω, ‖covariateVec (fun s ↦ u s ω) L t‖ ^ 2 ∂μ
      = ∑ _t ∈ Finset.Icc L T, (covariateDim p L : ℝ) := Finset.sum_congr rfl hnorm_exp
    _ = (T - L + 1 : ℝ) * (covariateDim p L : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.cast_sub (by omega : L ≤ T + 1),
          Nat.cast_add, Nat.cast_one]
        ring

/-- Markov operator-norm upper tail bound for `covariateGramMatrix` (`main.tex:2045-2048`). -/
theorem measure_norm_covariateGramMatrix_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L T : ℕ} (hp : 1 ≤ p) (hLT : L ≤ T) {γ δ : ℝ} (hδ : 0 < δ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hu : HasInputDistPropsNonneg u γ μ) :
    μ.real {ω | 2 * (covariateDim p L : ℝ) * (T - L + 1 : ℝ) / δ <
        ‖covariateGramMatrix (fun s ↦ u s ω) L T‖} ≤ δ / 2 := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  let G : Ω → Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ := fun ω ↦
    covariateGramMatrix (fun s ↦ u s ω) L T
  have htr_int : Integrable (fun ω ↦ (G ω).trace) μ := by
    simp_rw [G, trace_covariateGramMatrix]
    exact integrable_finsetSum _ fun t ht ↦ (((memLp_covariateVec_four hu.iIndepFun hu.measurable
      hu.memLp_four (Finset.mem_Icc.mp ht).1).mono_exponent
        (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm).integrable_sq
  have hnorm_int : Integrable (fun ω ↦ ‖G ω‖) μ :=
    htr_int.mono' (continuous_norm.measurable.comp
        (measurable_covariateGramMatrix hu.measurable L T)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_covariateGramMatrix_le_trace _ L T)
  let a : ℝ := 2 * (covariateDim p L : ℝ) * (T - L + 1 : ℝ) / δ
  have hd_pos : (0 : ℝ) < covariateDim p L := Nat.cast_pos.mpr (covariateDim_pos hp)
  have hTL_pos : (0 : ℝ) < (T - L + 1 : ℝ) := by linarith [show (L : ℝ) ≤ T by exact_mod_cast hLT]
  have ha_pos : 0 < a := by positivity
  have hmarkov : a * μ.real {ω | a < ‖G ω‖} ≤ (T - L + 1 : ℝ) * (covariateDim p L : ℝ) :=
    calc a * μ.real {ω | a < ‖G ω‖} ≤ a * μ.real {ω | a ≤ ‖G ω‖} :=
          mul_le_mul_of_nonneg_left (measureReal_mono (fun _ (h : a < ‖G _‖) ↦ le_of_lt h)
            (measure_ne_top μ _)) ha_pos.le
      _ ≤ ∫ ω, ‖G ω‖ ∂μ := mul_meas_ge_le_integral_of_nonneg (f := fun ω ↦ ‖G ω‖)
          (Filter.Eventually.of_forall fun ω ↦ norm_nonneg (G ω)) hnorm_int a
      _ ≤ ∫ ω, (G ω).trace ∂μ :=
          integral_mono hnorm_int htr_int fun ω ↦ norm_covariateGramMatrix_le_trace _ L T
      _ = (T - L + 1 : ℝ) * (covariateDim p L : ℝ) := expected_trace_covariateGramMatrix hLT hu
  refine (le_div_iff₀' ha_pos).mpr hmarkov |>.trans_eq ?_
  dsimp only [a]; field_simp [hd_pos.ne', hTL_pos.ne', hδ.ne']

private theorem norm_toEuclideanLin_le_l2 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans
    LinearMap.toContinuousLinearMap M).le_opNorm v

private theorem le_lambdaMin_of_isCover_sphere {p L : ℕ} (hp : 1 ≤ p)
    {G : Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ} (hG : G.IsSymm)
    {ε : ℝ≥0} {N : Finset (EuclideanSpace ℝ (CovariateIdx p L))}
    (hN_sub : (N : Set (EuclideanSpace ℝ (CovariateIdx p L))) ⊆ sphere 0 1)
    (hN_cover : IsCover ε (sphere (0 : EuclideanSpace ℝ (CovariateIdx p L)) 1) N)
    {t : ℝ} (ht : ∀ v ∈ N, t + 2 * (ε : ℝ) * ‖G‖ ≤ ⟪v, G.toEuclideanLin v⟫_ℝ) :
    t ≤ G.lambdaMin := by
  have _ : Nonempty (CovariateIdx p L) := nonempty_covariateIdx hp
  rw [hG.le_lambdaMin_iff_smul_one_le t, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_iff_isSymm.mpr hG).sub
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul t)), fun x ↦ ?_⟩
  let w : EuclideanSpace ℝ (CovariateIdx p L) := WithLp.toLp 2 x
  by_cases hw : w = 0
  · have hx0 : x = 0 :=
      funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (CovariateIdx p L) ↦ z i) hw
    simp [hx0]
  · let v : EuclideanSpace ℝ (CovariateIdx p L) := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using norm_smul_inv_norm (𝕜 := ℝ) hw
    obtain ⟨v₀, hv₀N, hv₀⟩ := hN_cover.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hv_norm)
    have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub hv₀N)
    have hdiff : |⟪v, G.toEuclideanLin v⟫_ℝ - ⟪v₀, G.toEuclideanLin v₀⟫_ℝ| ≤ 2 * (ε : ℝ) * ‖G‖ := by
      have h1 : |⟪v, G.toEuclideanLin (v - v₀)⟫_ℝ| ≤ ‖G‖ * (ε : ℝ) :=
        (abs_real_inner_le_norm v _).trans (by
          rw [hv_norm, one_mul]
          exact (norm_toEuclideanLin_le_l2 G _).trans
            (mul_le_mul_of_nonneg_left hv₀ (norm_nonneg G)))
      have h2 : |⟪v - v₀, G.toEuclideanLin v₀⟫_ℝ| ≤ ‖G‖ * (ε : ℝ) :=
        (abs_real_inner_le_norm (v - v₀) _).trans <|
          (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le_l2 G v₀).trans_eq
            (by rw [hv₀_norm, mul_one])) (norm_nonneg _)).trans
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hv₀ (norm_nonneg G))
      rw [show ⟪v, G.toEuclideanLin v⟫_ℝ - ⟪v₀, G.toEuclideanLin v₀⟫_ℝ =
        ⟪v, G.toEuclideanLin (v - v₀)⟫_ℝ + ⟪v - v₀, G.toEuclideanLin v₀⟫_ℝ by
          rw [map_sub, inner_sub_right, inner_sub_left]; ring]
      linarith [abs_add_le ⟪v, G.toEuclideanLin (v - v₀)⟫_ℝ ⟪v - v₀, G.toEuclideanLin v₀⟫_ℝ]
    have hv_ge : t ≤ ⟪v, G.toEuclideanLin v⟫_ℝ := by
      have := (abs_le.mp hdiff).1; linarith [ht v₀ (Finset.mem_coe.mp hv₀N)]
    have hmul := mul_le_mul_of_nonneg_left hv_ge (sq_nonneg ‖w‖)
    have hinner_w : ‖w‖ ^ 2 * ⟪v, G.toEuclideanLin v⟫_ℝ = ⟪w, G.toEuclideanLin w⟫_ℝ := by
      dsimp only [v]; rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      field_simp [norm_ne_zero_iff.mpr hw]
    have hdot : star x ⬝ᵥ ((G - t • (1 : Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ)) *ᵥ x) =
        ⟪w, G.toEuclideanLin w⟫_ℝ - t * ‖w‖ ^ 2 := by
      have hw_lin : (G.toEuclideanLin w).ofLp = G *ᵥ x := rfl
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
      congr 1
      · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_lin, mul_comm]
      · simp only [dotProduct, w, sq]
    linarith [hmul, hinner_w, hdot]

private theorem le_of_thirtyTwo_mul_log_le {p L T : ℕ} {γ δ c_log ε : ℝ} (hL : 1 ≤ L)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc_log : 1 ≤ c_log) (hε : 0 < ε)
    (hT : 32 * (L + 1 : ℝ) * ((L : ℝ) * max 3 γ ^ (L + 1)) *
        (Real.log (c_log * (L + 1 : ℝ) / δ) +
          (covariateDim p L : ℝ) * Real.log (1 + 2 / ε)) ≤ (T - L + 1 : ℝ)) :
    L ≤ T := by
  have hM3 : (3 : ℝ) ≤ max 3 γ := le_max_left 3 γ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog1 : 0 < Real.log (c_log * (L + 1 : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; nlinarith)
  have hlog2 : 0 ≤ Real.log (1 + 2 / ε) := Real.log_nonneg (by linarith [div_pos zero_lt_two hε])
  have hTL_pos : (0 : ℝ) < (T - L + 1 : ℝ) := lt_of_lt_of_le (by positivity) hT
  by_contra h
  have h1 : (T : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast Nat.lt_of_not_le h
  linarith

private theorem measure_lambdaMin_covariateGramMatrix_ge_of_log_budget
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p L T : ℕ}
    (hp : 1 ≤ p) (hL : 1 ≤ L) {γ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hu : HasInputDistPropsNonneg u γ μ)
    {ε : ℝ≥0} (hε0 : ε ≠ 0) {c_log B_norm p_norm : ℝ} (hc_log : 1 ≤ c_log)
    (h_rem : δ / c_log + p_norm ≤ δ)
    (hB_norm : 2 * (ε : ℝ) * B_norm ≤ (T - L + 1 : ℝ) / 2)
    (hnorm_tail : μ.real {ω | B_norm < ‖covariateGramMatrix (fun s ↦ u s ω) L T‖} ≤ p_norm)
    (hT : 32 * (L + 1 : ℝ) * ((L : ℝ) * max 3 γ ^ (L + 1)) *
        (Real.log (c_log * (L + 1 : ℝ) / δ) +
          (covariateDim p L : ℝ) * Real.log (1 + 2 / (ε : ℝ))) ≤ (T - L + 1 : ℝ)) :
    1 - δ ≤ μ.real {ω | (T - L + 1 : ℝ) / 4 ≤
      (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin} := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  let d_u : ℕ := covariateDim p L
  let Ξ : ℝ := (L : ℝ) * max 3 γ ^ (L + 1)
  have hM3 : (3 : ℝ) ≤ max 3 γ := le_max_left 3 γ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hΞ : 0 < Ξ := by positivity
  have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hε0
  have hlog1 : 0 < Real.log (c_log * (L + 1 : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; nlinarith)
  have hlog2 : 0 < Real.log (1 + 2 / (ε : ℝ)) :=
    Real.log_pos (by linarith [div_pos zero_lt_two hε_pos])
  let M_log : ℝ := Real.log (c_log * (L + 1 : ℝ) / δ) + (d_u : ℝ) * Real.log (1 + 2 / (ε : ℝ))
  have hM_pos : 0 < M_log := by positivity
  have hTL_pos : (0 : ℝ) < (T - L + 1 : ℝ) := lt_of_lt_of_le (by positivity) hT
  have hLT : L ≤ T := le_of_thirtyTwo_mul_log_le hL hδ0 hδ1 hc_log hε_pos hT
  let η : ℝ := Real.sqrt (2 * (L + 1 : ℝ) * Ξ / (T - L + 1 : ℝ) * M_log)
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hη_sq : η ^ 2 = 2 * (L + 1 : ℝ) * Ξ / (T - L + 1 : ℝ) * M_log := Real.sq_sqrt (by positivity)
  have hη1 : η ≤ 1 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [div_mul_eq_mul_div, div_le_iff₀ hTL_pos]; linarith⟩
  obtain ⟨N, hN_sub, hN_cover, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (CovariateIdx p L)) hε0
  rw [finrank_euclideanSpace, card_covariateIdx] at hN_card
  let E_norm : Set Ω := {ω | B_norm < ‖covariateGramMatrix (fun s ↦ u s ω) L T‖}
  let E_vec : EuclideanSpace ℝ (CovariateIdx p L) → Set Ω := fun v ↦
    {ω | ∑ t ∈ Finset.Icc L T, ⟪v, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 ≤
      (T - L + 1 : ℝ) * (1 - η)}
  let E_good : Set Ω := {ω | (T - L + 1 : ℝ) / 4 ≤
    (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin}
  have huniv : (Set.univ : Set Ω) ⊆ E_good ∪ (E_norm ∪ ⋃ v ∈ N, E_vec v) := by
    intro ω _
    by_cases hnorm : B_norm < ‖covariateGramMatrix (fun s ↦ u s ω) L T‖
    · exact Or.inr (Or.inl hnorm)
    · by_cases hvec : ∃ v ∈ N, ω ∈ E_vec v
      · obtain ⟨v, hvN, hvω⟩ := hvec; exact Or.inr (Or.inr (Set.mem_biUnion hvN hvω))
      · left; push Not at hnorm hvec
        have hlam_ge : (T - L + 1 : ℝ) * (1 / 2 - η) ≤
            (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin := by
          refine le_lambdaMin_of_isCover_sphere hp (isSymm_covariateGramMatrix _ L T)
            hN_sub hN_cover fun v hvN ↦ ?_
          have h1 : (T - L + 1 : ℝ) * (1 - η) <
              ⟪v, (covariateGramMatrix (fun s ↦ u s ω) L T).toEuclideanLin v⟫_ℝ := by
            rw [inner_covariateGramMatrix_toEuclideanLin]; exact not_le.mp (hvec v hvN)
          have h2 : 2 * (ε : ℝ) * ‖covariateGramMatrix (fun s ↦ u s ω) L T‖ ≤
              (T - L + 1 : ℝ) / 2 :=
            (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans hB_norm
          linarith
        exact le_trans (by nlinarith [hTL_pos.le, hη1]) hlam_ge
  have hvec_bound : ∀ v ∈ N, μ.real (E_vec v) ≤ (L + 1 : ℝ) * Real.exp (-M_log) := fun v hvN ↦ by
    rw [show -M_log = -((T - L + 1 : ℝ) * η ^ 2 / (2 * (L + 1 : ℝ) * Ξ)) by
      rw [hη_sq]; field_simp [hTL_pos.ne', hΞ.ne']]
    exact measure_sum_inner_covariateVec_sq_le hL hLT hu
      (mem_sphere_zero_iff_norm.mp (hN_sub hvN)) hη0
  have h1 : (1 : ℝ) ≤ μ.real E_good + (μ.real E_norm + ∑ v ∈ N, μ.real (E_vec v)) :=
    (probReal_univ.symm.trans_le (measureReal_mono huniv (measure_ne_top μ _))).trans <|
      (measureReal_union_le _ _).trans <| add_le_add le_rfl <|
        (measureReal_union_le _ _).trans <|
          add_le_add le_rfl (measureReal_biUnion_finset_le_poe N _)
  have hsum_le : ∑ v ∈ N, μ.real (E_vec v) ≤ δ / c_log := by
    have hexp_val : Real.exp (-M_log) =
        (δ / c_log) / ((L + 1 : ℝ) * (1 + 2 / (ε : ℝ)) ^ d_u) := by
      rw [Real.exp_neg, show M_log = Real.log (c_log * (L + 1 : ℝ) / δ) +
          Real.log ((1 + 2 / (ε : ℝ)) ^ d_u) by rw [Real.log_pow],
        Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
      field_simp [hδ0.ne', show c_log ≠ 0 by linarith]
    exact (Finset.sum_le_sum hvec_bound).trans <| by
      simp only [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hN_card (by positivity)).trans_eq ?_
      rw [hexp_val]; dsimp only [d_u]
      field_simp [show (1 + 2 / (ε : ℝ)) ^ covariateDim p L ≠ 0 by positivity]
  linarith

/-- Finite-sample persistence of excitation (`\label{thm:persistence}`, exact tail-budget form
`main.tex:2081`) under `HasInputDistPropsNonneg`. -/
theorem measure_lambdaMin_covariateGramMatrix_ge_exact
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L T : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {γ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hu : HasInputDistPropsNonneg u γ μ)
    (hT : 32 * (L + 1 : ℝ) * ((L : ℝ) * max 3 γ ^ (L + 1)) *
        (Real.log (2 * (L + 1 : ℝ) / δ) +
          (covariateDim p L : ℝ) * Real.log (1 + 16 * (covariateDim p L : ℝ) / δ)) ≤
      (T - L + 1 : ℝ)) :
    1 - δ ≤ μ.real {ω | (T - L + 1 : ℝ) / 4 ≤
      (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin} := by
  let d_u : ℕ := covariateDim p L
  have hd_pos : 0 < (d_u : ℝ) := Nat.cast_pos.mpr (covariateDim_pos hp)
  let ε : ℝ≥0 := ⟨δ / (8 * (d_u : ℝ)), by positivity⟩
  have hε_pos : (0 : ℝ) < (ε : ℝ) := by change 0 < δ / (8 * (d_u : ℝ)); positivity
  have hε_eq : 1 + 2 / (ε : ℝ) = 1 + 16 * (d_u : ℝ) / δ := by
    change 1 + 2 / (δ / (8 * (d_u : ℝ))) = 1 + 16 * (d_u : ℝ) / δ; field_simp; ring
  have hLT : L ≤ T := le_of_thirtyTwo_mul_log_le hL hδ0 hδ1 (by norm_num) hε_pos (hε_eq ▸ hT)
  have hB_norm : 2 * (ε : ℝ) * (2 * (d_u : ℝ) * (T - L + 1 : ℝ) / δ) ≤ (T - L + 1 : ℝ) / 2 :=
    le_of_eq (by
      rw [show (ε : ℝ) = δ / (8 * (d_u : ℝ)) from rfl]; field_simp [hd_pos.ne', hδ0.ne']; ring)
  exact measure_lambdaMin_covariateGramMatrix_ge_of_log_budget hp hL hδ0 hδ1 hu
    (NNReal.coe_ne_zero.mp hε_pos.ne') (c_log := 2) (by norm_num) (by linarith) hB_norm
    (measure_norm_covariateGramMatrix_gt_le hp hLT hδ0 hu) (hε_eq ▸ hT)

private theorem log_exact_le_four_mul_log_main {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (2 * (L + 1 : ℝ) / δ) +
        (covariateDim p L : ℝ) * Real.log (1 + 16 * (covariateDim p L : ℝ) / δ) ≤
      4 * (Real.log ((L + 1 : ℝ) / δ) +
        (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ)) := by
  let d_u : ℕ := covariateDim p L
  let A : ℝ := (p + 1 : ℝ) ^ (L + 1)
  have hp1 : (2 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ hp
  have hL1 : (2 : ℝ) ≤ L + 1 := by exact_mod_cast Nat.succ_le_succ hL
  have hA4 : 4 ≤ A :=
    ((by norm_num : (4 : ℝ) = 2 ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))).trans
      (pow_le_pow_left₀ (by norm_num) hp1 _)
  have hdu_le : (d_u : ℝ) ≤ A := by
    dsimp only [d_u, A]; exact_mod_cast covariateDim_le_pow (p := p) (L := L)
  have hAδ_ge : 4 ≤ A / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hLδ_ge : 2 ≤ (L + 1 : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have h1 : Real.log (2 * (L + 1 : ℝ) / δ) ≤ 4 * Real.log ((L + 1 : ℝ) / δ) := by
    have hsq : 2 * (L + 1 : ℝ) / δ ≤ ((L + 1 : ℝ) / δ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hLδ_ge (by positivity : 0 ≤ (L + 1 : ℝ) / δ)
      linarith [show 2 * (L + 1 : ℝ) / δ = 2 * ((L + 1 : ℝ) / δ) by ring, sq ((L + 1 : ℝ) / δ)]
    have hlog_nn : 0 ≤ Real.log ((L + 1 : ℝ) / δ) := Real.log_nonneg (by linarith)
    calc Real.log (2 * (L + 1 : ℝ) / δ) ≤ Real.log (((L + 1 : ℝ) / δ) ^ 2) :=
          Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log ((L + 1 : ℝ) / δ) := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * Real.log ((L + 1 : ℝ) / δ) := by linarith
  have h2 : (d_u : ℝ) * Real.log (1 + 16 * (d_u : ℝ) / δ) ≤ 4 * (A * Real.log (A / δ)) := by
    have hpow4 : 1 + 16 * (d_u : ℝ) / δ ≤ (A / δ) ^ 4 := by
      have h17 : 1 + 16 * (d_u : ℝ) / δ ≤ 17 * (A / δ) := by
        have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdu_le hδ0.le)
          (by norm_num : (0 : ℝ) ≤ 16)
        nlinarith [show 16 * ((d_u : ℝ) / δ) = 16 * (d_u : ℝ) / δ by ring]
      have h64 : 17 ≤ (A / δ) ^ 3 := by linarith [pow_le_pow_left₀ (by norm_num) hAδ_ge 3]
      exact h17.trans ((mul_le_mul_of_nonneg_right h64 (by positivity)).trans_eq (by ring))
    have hlog_bd : Real.log (1 + 16 * (d_u : ℝ) / δ) ≤ 4 * Real.log (A / δ) :=
      (Real.log_le_log (by positivity) hpow4).trans_eq (by rw [Real.log_pow]; norm_num)
    exact (mul_le_mul hdu_le hlog_bd
      (Real.log_nonneg (by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 16 * d_u) hδ0.le]))
      (by positivity)).trans_eq (by ring)
  linarith

/-- Finite-sample persistence of excitation (`\label{thm:persistence}`,
`\label{eqn:trajectory_size_main}`, `main.tex:1513`) under `HasInputDistPropsNonneg`, with
explicit constant `128`. -/
theorem measure_lambdaMin_covariateGramMatrix_ge_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L T : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {γ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hu : HasInputDistPropsNonneg u γ μ)
    (hT : (L : ℝ) + 128 * (L : ℝ) * (L + 1 : ℝ) * max 3 γ ^ (L + 1) *
        (Real.log ((L + 1 : ℝ) / δ) +
          (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ)) ≤
      (T : ℝ)) :
    1 - δ ≤ μ.real {ω | (T - L + 1 : ℝ) / 4 ≤
      (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin} := by
  have hM3 : (3 : ℝ) ≤ max 3 γ := le_max_left 3 γ
  have hcoef : 0 ≤ 32 * (L + 1 : ℝ) * ((L : ℝ) * max 3 γ ^ (L + 1)) := by positivity
  refine measure_lambdaMin_covariateGramMatrix_ge_exact hp hL hδ0 hδ1 hu ?_
  calc _ ≤ 32 * (L + 1 : ℝ) * ((L : ℝ) * max 3 γ ^ (L + 1)) *
          (4 * (Real.log ((L + 1 : ℝ) / δ) +
            (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ))) :=
        mul_le_mul_of_nonneg_left (log_exact_le_four_mul_log_main hp hL hδ0 hδ1) hcoef
    _ = 128 * (L : ℝ) * (L + 1 : ℝ) * max 3 γ ^ (L + 1) * (Real.log ((L + 1 : ℝ) / δ) +
          (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ)) := by ring
    _ ≤ (T - L + 1 : ℝ) := by linarith

/-- Finite-sample persistence of excitation (`\label{thm:persistence}`,
`\label{eqn:trajectory_size_main}`, `main.tex:1506-1515`) under `HasInputDistProps`
(`\label{ass:input distribution}`), with explicit constant `128`. -/
theorem measure_lambdaMin_covariateGramMatrix_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L T : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {γ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hu : HasInputDistProps u γ μ)
    (hT : (L : ℝ) + 128 * (L : ℝ) * (L + 1 : ℝ) * max 3 γ ^ (L + 1) *
        (Real.log ((L + 1 : ℝ) / δ) +
          (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ)) ≤
      (T : ℝ)) :
    1 - δ ≤ μ.real {ω | (T - L + 1 : ℝ) / 4 ≤
      (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin} :=
  measure_lambdaMin_covariateGramMatrix_ge_of_nonneg hp hL hδ0 hδ1 hu.toNonneg hT

end PersistenceNet

/-! ### 4. Remark B.1 (`1 / (4 d_u)`-net for Uniform Scaled Sphere, `main.tex:2090-2103`) -/

section RemarkB1

private theorem ae_forall_le_of_forall {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ → Ω → Prop} : ∀ N : ℕ, (∀ t ≤ N, ∀ᵐ ω ∂μ, P t ω) → ∀ᵐ ω ∂μ, ∀ t ≤ N, P t ω
  | 0, h => (h 0 le_rfl).mono fun _ hω t ht ↦ Nat.eq_zero_of_le_zero ht ▸ hω
  | N + 1, h => by
    filter_upwards
      [ae_forall_le_of_forall N fun t ht ↦ h t (Nat.le_succ_of_le ht), h (N + 1) le_rfl]
      with ω h1 h2 t ht
    rcases Nat.of_le_succ ht with hle | rfl <;> [exact h1 t hle; exact h2]

/-- Almost-sure deterministic operator-norm bound `‖\tilde{U}^\top \tilde{U}‖_{op} ≤
(T - L + 1) d_{\tilde{u}}` for inputs distributed on `√p · 𝒮^{p-1}` (`main.tex:2093-2095`). -/
theorem ae_norm_covariateGramMatrix_le_covariateDim
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p L T : ℕ} (hLT : L ≤ T)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ) :
    ∀ᵐ ω ∂μ, ‖covariateGramMatrix (fun s ↦ u s ω) L T‖ ≤
      (T - L + 1 : ℝ) * (covariateDim p L : ℝ) := by
  have hae : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖u s ω‖ = Real.sqrt p :=
    ae_forall_le_of_forall T fun s _ ↦ ae_norm_eq_sqrt_of_hasLaw_uniformScaledSphere (hu_law s)
  filter_upwards [hae] with ω hω
  exact norm_covariateGramMatrix_le_covariateDim (fun s ↦ u s ω) hLT
    fun t ht s _ hs2 ↦ hω s (hs2.trans (Finset.mem_Icc.mp ht).2)

/-- Improved spherical persistence of excitation (`main.tex:2090-2103`) via a
`1 / (4 d_{\tilde{u}})`-net covering when inputs lie on `√p · 𝒮^{p-1}`, removing the `2` inside
the first logarithm and the `1 / δ` inside the dimension logarithm. -/
theorem measure_lambdaMin_covariateGramMatrix_ge_spherical_net
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L T : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {γ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hu : HasInputDistPropsNonneg u γ μ)
    (hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ)
    (hT : 32 * (L + 1 : ℝ) * ((L : ℝ) * max 3 γ ^ (L + 1)) *
        (Real.log ((L + 1 : ℝ) / δ) +
          (covariateDim p L : ℝ) * Real.log (1 + 8 * (covariateDim p L : ℝ))) ≤
      (T - L + 1 : ℝ)) :
    1 - δ ≤ μ.real {ω | (T - L + 1 : ℝ) / 4 ≤
      (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin} := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  let d_u : ℕ := covariateDim p L
  have hd_pos : 0 < (d_u : ℝ) := Nat.cast_pos.mpr (covariateDim_pos hp)
  let ε : ℝ≥0 := ⟨1 / (4 * (d_u : ℝ)), by positivity⟩
  have hε_pos : (0 : ℝ) < (ε : ℝ) := by change 0 < 1 / (4 * (d_u : ℝ)); positivity
  have hε_eq : 1 + 2 / (ε : ℝ) = 1 + 8 * (d_u : ℝ) := by
    change 1 + 2 / (1 / (4 * (d_u : ℝ))) = 1 + 8 * (d_u : ℝ); field_simp; ring
  have hT' : 32 * (L + 1 : ℝ) * ((L : ℝ) * max 3 γ ^ (L + 1)) *
      (Real.log (1 * (L + 1 : ℝ) / δ) + (d_u : ℝ) * Real.log (1 + 2 / (ε : ℝ))) ≤
      (T - L + 1 : ℝ) := by simpa only [one_mul, hε_eq] using hT
  have hLT : L ≤ T := le_of_thirtyTwo_mul_log_le hL hδ0 hδ1 le_rfl hε_pos hT'
  have hB_norm : 2 * (ε : ℝ) * ((T - L + 1 : ℝ) * (d_u : ℝ)) ≤ (T - L + 1 : ℝ) / 2 :=
    le_of_eq (by
      rw [show (ε : ℝ) = 1 / (4 * (d_u : ℝ)) from rfl]; field_simp [hd_pos.ne']; ring)
  have hnorm_tail :
      μ.real {ω | (T - L + 1 : ℝ) * (d_u : ℝ) < ‖covariateGramMatrix (fun s ↦ u s ω) L T‖} ≤
        0 := by
    rw [Measure.real, measure_eq_zero_iff_ae_notMem.mpr
      ((ae_norm_covariateGramMatrix_le_covariateDim hLT hu_law).mono fun _ ↦ not_lt.mpr)]
    simp
  exact measure_lambdaMin_covariateGramMatrix_ge_of_log_budget hp hL hδ0 hδ1 hu
    (NNReal.coe_ne_zero.mp hε_pos.ne') (c_log := 1) le_rfl (by linarith) hB_norm hnorm_tail hT'

end RemarkB1

/-! ### 5. Spherical Matrix Chernoff Persistence for Theorem 1 (`main.tex:1455`) -/

section MatrixChernoffPersistence

private theorem three_eighths_lt_chernoffLowerRate_three_quarters :
    (3 / 8 : ℝ) < Matrix.chernoffLowerRate (3 / 4) := by
  rw [Matrix.chernoffLowerRate_def]
  have h1 : (1 - (3 / 4 : ℝ)) = 4⁻¹ := by norm_num
  have h2 : Real.log 4 < 3 / 2 := by
    have he3 : (16 : ℝ) < Real.exp 3 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (16 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog16 : Real.log 16 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr he3
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow] at hlog16
    norm_num at hlog16; linarith
  rw [h1, Real.log_inv]; linarith

private theorem posSemidef_vecMulVec_self_poe {ι : Type*} [Finite ι] (w : ι → ℝ) :
    (Matrix.vecMulVec w w).PosSemidef := by
  let row : Matrix Unit ι ℝ := Matrix.of fun _ j ↦ w j
  have hrow : rowᴴ * row = Matrix.vecMulVec w w := by
    ext i j; simp [row, Matrix.mul_apply, Matrix.vecMulVec_apply]
  exact hrow ▸ Matrix.posSemidef_conjTranspose_mul_self row

private theorem integral_vecMulVec_covariateVec_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p L t : ℕ} (hLt : L ≤ t)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {γ : ℝ} (hu : HasInputDistPropsNonneg u γ μ)
    (hX_int : Integrable (fun ω ↦ Matrix.vecMulVec
      (covariateVec (fun s ↦ u s ω) L t).ofLp (covariateVec (fun s ↦ u s ω) L t).ofLp) μ) :
    ∫ ω, Matrix.vecMulVec (covariateVec (fun s ↦ u s ω) L t).ofLp
      (covariateVec (fun s ↦ u s ω) L t).ofLp ∂μ = 1 := by
  have _ := hu.iIndepFun.isProbabilityMeasure
  let X : Ω → Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ := fun ω ↦
    Matrix.vecMulVec (covariateVec (fun s ↦ u s ω) L t).ofLp
      (covariateVec (fun s ↦ u s ω) L t).ofLp
  have hpol (x y : EuclideanSpace ℝ (CovariateIdx p L)) :
      ∫ ω, ⟪x, covariateVec (fun s ↦ u s ω) L t⟫_ℝ *
        ⟪y, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ∂μ = ⟪x, y⟫_ℝ := by
    have hi (z : EuclideanSpace ℝ (CovariateIdx p L)) :
        Integrable (fun ω ↦ ⟪z, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2) μ :=
      (memLp_inner_covariateVec_sq_two hu hLt z).integrable one_le_two
    have hisub : Integrable (fun ω ↦ ⟪x + y, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 -
        ⟪x, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2) μ := (hi (x + y)).sub (hi x)
    have h2 : 2 * ∫ ω, ⟪x, covariateVec (fun s ↦ u s ω) L t⟫_ℝ *
        ⟪y, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ∂μ = ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
      rw [← integral_const_mul, show (fun ω ↦ 2 * (⟪x, covariateVec (fun s ↦ u s ω) L t⟫_ℝ *
            ⟪y, covariateVec (fun s ↦ u s ω) L t⟫_ℝ)) =
          fun ω ↦ (⟪x + y, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 -
            ⟪x, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2) -
            ⟪y, covariateVec (fun s ↦ u s ω) L t⟫_ℝ ^ 2 from
        funext fun ω ↦ by rw [inner_add_left]; ring,
        integral_sub hisub (hi y), integral_sub (hi (x + y)) (hi x),
        integral_inner_covariateVec_sq hu hLt (x + y),
        integral_inner_covariateVec_sq hu hLt x, integral_inner_covariateVec_sq hu hLt y]
    linarith [show ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 = 2 * ⟪x, y⟫_ℝ by rw [norm_add_sq_real]; ring]
  ext i j
  let entryLM : Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let entryCLM : Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ →L[ℝ] ℝ :=
    ⟨entryLM, LinearMap.continuous_of_finiteDimensional entryLM⟩
  have hcomp : (∫ ω, X ω ∂μ) i j = ∫ ω, X ω i j ∂μ := (entryCLM.integral_comp_comm hX_int).symm
  have hinner : (fun ω ↦ X ω i j) = fun ω ↦
      ⟪EuclideanSpace.single i (1 : ℝ), covariateVec (fun s ↦ u s ω) L t⟫_ℝ *
        ⟪EuclideanSpace.single j (1 : ℝ), covariateVec (fun s ↦ u s ω) L t⟫_ℝ := by
    ext ω; simp [X, Matrix.vecMulVec_apply, EuclideanSpace.inner_single_left]
  rw [hcomp, hinner, hpol, EuclideanSpace.inner_single_left, PiLp.single_apply]
  simp [Matrix.one_apply]

private theorem add_succ_le_two_pow (L : ℕ) : L + 1 ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => norm_num
  | succ L ih => have hpow : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow; rw [pow_succ]; omega

/-- Spherical Matrix Chernoff persistence of excitation (`\label{thm:main}`, `main.tex:1455`,
`\label{eqn:trajectory_size_main_thm}`), giving
`1 - δ ≤ μ.real {ω | (T - L + 1) / 4 ≤ λ_{\min}(\tilde{U}^\top \tilde{U})}` with explicit
constant `16` and RHS `(T : ℝ) - L`. -/
theorem measure_lambdaMin_covariateGramMatrix_ge_of_uniformScaledSphere
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p L T : ℕ}
    (hp : 1 ≤ p) (hL : 1 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hu_meas : ∀ t, Measurable (u t)) (hu_ind : iIndepFun u μ)
    (hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ)
    (hT : 16 * (L : ℝ) * (L + 1 : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) *
        (Real.log ((L + 1 : ℝ) / δ) +
          (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ)) ≤
      (T : ℝ) - L) :
    1 - δ ≤ μ.real {ω | (T - L + 1 : ℝ) / 4 ≤
      (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin} := by
  have _ := hu_ind.isProbabilityMeasure
  have _ : Nonempty (CovariateIdx p L) := nonempty_covariateIdx hp
  let d_u : ℕ := covariateDim p L
  let R : ℝ := (d_u : ℝ)
  let A : ℝ := (p + 1 : ℝ) ^ (L + 1)
  have hR_pos : 0 < R := Nat.cast_pos.mpr (covariateDim_pos hp)
  have hR_le_A : R ≤ A := by
    dsimp only [R, d_u, A]; exact_mod_cast covariateDim_le_pow (p := p) (L := L)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1_le_A : (L + 1 : ℝ) ≤ A := by
    have hnat : ((L + 1 : ℕ) : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by
      exact_mod_cast add_succ_le_two_pow L
    push_cast at hnat; exact hnat.trans (pow_le_pow_left₀ (by norm_num) (by linarith) (L + 1))
  have hA4 : 4 ≤ A :=
    ((by norm_num : (4 : ℝ) = 2 ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have hsph_ge1 : 1 ≤ ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) :=
    one_le_pow₀ ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hlogL_nn : 0 ≤ Real.log ((L + 1 : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hlogA_gt1 : 1 < Real.log (A / δ) := (Real.lt_log_iff_exp_lt (by positivity)).mpr <| by
    have := Real.exp_one_lt_d9; have : 4 < A / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
    linarith
  have h64 : 64 * (L + 1 : ℝ) ≤ (T : ℝ) - L := by
    have h1 : 4 ≤ Real.log ((L + 1 : ℝ) / δ) + A * Real.log (A / δ) := by nlinarith
    have h12 : 1 ≤ (L : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) := by nlinarith
    exact (by nlinarith [(one_mul 4).symm.trans_le (mul_le_mul h12 h1 (by norm_num)
        (by positivity))] : 64 * (L + 1 : ℝ) ≤ 16 * (L : ℝ) * (L + 1 : ℝ) *
      ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) * (Real.log ((L + 1 : ℝ) / δ) +
        A * Real.log (A / δ))).trans hT
  have hLT : L ≤ T := by
    by_contra h; have : (T : ℝ) ≤ L := by exact_mod_cast Nat.le_of_not_le h
    linarith [show (0 : ℝ) < 64 * (L + 1 : ℝ) by positivity]
  have h2_le : 2 * (L + 1) ≤ T - L + 1 := by
    have hnat : ((2 * (L + 1) : ℕ) : ℝ) ≤ ((T - L + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hLT, Nat.cast_one]; push_cast; linarith
    exact_mod_cast hnat
  have hu_props :=
    (hasInputDistProps_three_of_hasLaw_uniformScaledSphere hp hu_ind hu_meas hu_law).toNonneg
  have hae_u : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖u s ω‖ = Real.sqrt p :=
    ae_forall_le_of_forall T fun s _ ↦ ae_norm_eq_sqrt_of_hasLaw_uniformScaledSphere (hu_law s)
  let G_blk : Fin (L + 1) → Ω → Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ := fun k ω ↦
    ∑ t ∈ residueBlock L T k, Matrix.vecMulVec
      (covariateVec (fun s ↦ u s ω) L t).ofLp (covariateVec (fun s ↦ u s ω) L t).ofLp
  let E_bad : Fin (L + 1) → Set Ω := fun k ↦
    {ω | (G_blk k ω).lambdaMin ≤ (1 - (3 / 4 : ℝ)) * ((residueBlock L T k).card : ℝ)}
  let E_good : Set Ω := {ω | (T - L + 1 : ℝ) / 4 ≤
    (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin}
  have huniv : (Set.univ : Set Ω) ⊆ E_good ∪ ⋃ k : Fin (L + 1), E_bad k := by
    intro ω _
    by_cases hbad : ∃ k : Fin (L + 1), ω ∈ E_bad k
    · exact Or.inr (Set.mem_iUnion.mpr hbad)
    · left; push Not at hbad
      have hloew (k : Fin (L + 1)) : (((residueBlock L T k).card : ℝ) / 4) •
            (1 : Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ) ≤ G_blk k ω := by
        have hsymm : (G_blk k ω).IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
        rw [← hsymm.le_lambdaMin_iff_smul_one_le]
        have hgt : (1 - (3 / 4 : ℝ)) * ((residueBlock L T k).card : ℝ) < (G_blk k ω).lambdaMin :=
          by simpa only [E_bad, Set.mem_ofPred_eq, not_le] using hbad k
        linarith
      have hsum_le : ∑ k : Fin (L + 1), (((residueBlock L T k).card : ℝ) / 4) •
            (1 : Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ) ≤
          ∑ k : Fin (L + 1), G_blk k ω := by
        rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
        exact Matrix.posSemidef_sum _ fun k _ ↦ Matrix.le_iff.mp (hloew k)
      rw [← Finset.sum_smul, ← Finset.sum_div, sum_card_residueBlock_real hLT,
        show ∑ k : Fin (L + 1), G_blk k ω = covariateGramMatrix (fun s ↦ u s ω) L T from by
          rw [covariateGramMatrix_def]; exact (sum_Icc_eq_sum_residueBlock L T _).symm] at hsum_le
      exact ((isSymm_covariateGramMatrix _ L T).le_lambdaMin_iff_smul_one_le _).mpr hsum_le
  have hbad_bound (k : Fin (L + 1)) : μ.real (E_bad k) ≤ δ / (L + 1 : ℝ) := by
    let X : residueBlock L T k → Ω → Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ := fun t ω ↦
      Matrix.vecMulVec (covariateVec (fun s ↦ u s ω) L t.1).ofLp
        (covariateVec (fun s ↦ u s ω) L t.1).ofLp
    have hX_cont : Continuous (fun v : EuclideanSpace ℝ (CovariateIdx p L) ↦
        Matrix.vecMulVec v.ofLp v.ofLp) := continuous_pi fun i ↦ continuous_pi fun j ↦
      (PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)
    have hX_meas : ∀ t : residueBlock L T k, AEMeasurable (X t) μ := fun t ↦
      (hX_cont.measurable.comp (measurable_covariateVec u hu_meas L t.1)).aemeasurable
    have hX_bdd : ∀ t ∈ (Finset.univ : Finset (residueBlock L T k)),
        ∀ᵐ ω ∂μ, ‖X t ω‖ ≤ R := fun t _ ↦ by
      filter_upwards [hae_u] with ω hω
      exact (norm_vecMulVec_self_le _).trans_eq (norm_covariateVec_sq_of_norm_eq
        fun s _ hs2 ↦ hω s (hs2.trans (Finset.mem_Icc.mp (mem_residueBlock.mp t.2).1).2))
    have hX_mean (t : residueBlock L T k) : ∫ ω, X t ω ∂μ = 1 :=
      integral_vecMulVec_covariateVec_eq_one (Finset.mem_Icc.mp (mem_residueBlock.mp t.2).1).1
        hu_props
        (Integrable.of_bound (hX_meas t).aestronglyMeasurable R (hX_bdd t (Finset.mem_univ t)))
    have hsum_mean : ((residueBlock L T k).card : ℝ) ≤
        (∑ t ∈ (Finset.univ : Finset (residueBlock L T k)), ∫ ω, X t ω ∂μ).lambdaMin := by
      simp_rw [hX_mean, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        ← Nat.cast_smul_eq_nsmul ℝ]
      rw [Matrix.isSymm_one.lambdaMin_smul (Nat.cast_nonneg _), Matrix.lambdaMin_one, mul_one]
    have hmc := Matrix.matrix_chernoff_lambdaMin_le
      ((iIndepFun_covariateVec_residueBlock hu_ind hu_meas L T k).comp
        (fun _ v ↦ Matrix.vecMulVec v.ofLp v.ofLp) (fun _ ↦ hX_cont.measurable))
      hX_meas (s := Finset.univ)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ posSemidef_vecMulVec_self_poe _)
      hR_pos hX_bdd hsum_mean (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    rw [show E_bad k = {ω | (∑ t ∈ (Finset.univ : Finset (residueBlock L T k)), X t ω).lambdaMin ≤
        (1 - (3 / 4 : ℝ)) * ((residueBlock L T k).card : ℝ)} by
      ext ω; simp only [Set.mem_ofPred_eq, E_bad, G_blk, X]; rw [← Finset.sum_coe_sort]]
    refine hmc.trans ?_; rw [card_covariateIdx]
    have harg_le : R * (L + 1 : ℝ) / δ ≤ (A / δ) ^ 2 :=
      calc R * (L + 1 : ℝ) / δ ≤ A * A / δ :=
            div_le_div_of_nonneg_right (mul_le_mul hR_le_A hL1_le_A (by positivity) (by positivity))
              hδ0.le
        _ ≤ A * A / δ ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hδ0, hδ1])
        _ = (A / δ) ^ 2 := by ring
    have hlog_bound : Real.log (R * (L + 1 : ℝ) / δ) ≤ 2 * Real.log (A / δ) :=
      (Real.log_le_log (by positivity) harg_le).trans_eq (by rw [Real.log_pow]; norm_num)
    have hcard_bd : 8 * (L : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) *
          (Real.log ((L + 1 : ℝ) / δ) + A * Real.log (A / δ)) ≤ ((residueBlock L T k).card : ℝ) :=
      calc _ = (16 * (L : ℝ) * (L + 1 : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) *
              (Real.log ((L + 1 : ℝ) / δ) + A * Real.log (A / δ))) / (2 * (L + 1 : ℝ)) := by
            field_simp [show (L + 1 : ℝ) ≠ 0 by positivity]; ring
        _ ≤ ((T : ℝ) - L) / (2 * (L + 1 : ℝ)) := div_le_div_of_nonneg_right hT (by positivity)
        _ ≤ (T - L + 1 : ℝ) / (2 * (L + 1 : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ ((residueBlock L T k).card : ℝ) := (card_residueBlock_ge_half hLT h2_le k).2
    have hlog_le : R * Real.log (R * (L + 1 : ℝ) / δ) ≤
        ((residueBlock L T k).card : ℝ) * Matrix.chernoffLowerRate (3 / 4) :=
      calc R * Real.log (R * (L + 1 : ℝ) / δ) ≤ A * (2 * Real.log (A / δ)) :=
            mul_le_mul hR_le_A hlog_bound (Real.log_nonneg (by
              rw [one_le_div hδ0]
              have hR1 : 1 ≤ R := by
                dsimp only [R, d_u]; exact_mod_cast Nat.succ_le_of_lt (covariateDim_pos hp)
              nlinarith)) (by positivity)
        _ = 2 * (A * Real.log (A / δ)) := by ring
        _ ≤ 3 * (1 * (Real.log ((L + 1 : ℝ) / δ) + A * Real.log (A / δ))) := by nlinarith
        _ ≤ 3 * ((L : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1)) *
              (Real.log ((L + 1 : ℝ) / δ) + A * Real.log (A / δ)) := by
            have h2 : 1 ≤ (L : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) := by nlinarith
            rw [mul_assoc 3 ((L : ℝ) * _)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity))
              (by norm_num)
        _ = (8 * (L : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) *
              (Real.log ((L + 1 : ℝ) / δ) + A * Real.log (A / δ))) * (3 / 8 : ℝ) := by ring
        _ ≤ ((residueBlock L T k).card : ℝ) * Matrix.chernoffLowerRate (3 / 4) :=
            mul_le_mul hcard_bd three_eighths_lt_chernoffLowerRate_three_quarters.le
              (by norm_num) (Nat.cast_nonneg _)
    have hexp_le : Real.exp (-(((residueBlock L T k).card : ℝ) / R) *
          Matrix.chernoffLowerRate (3 / 4)) ≤ δ / (R * (L + 1 : ℝ)) := by
      have hneg : Real.log (R * (L + 1 : ℝ) / δ) ≤
          (((residueBlock L T k).card : ℝ) / R) * Matrix.chernoffLowerRate (3 / 4) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR_pos]; linarith
      exact (show _ = _ by simp only [neg_mul]).trans_le
        ((Real.exp_le_exp.mpr (neg_le_neg hneg)).trans_eq
          (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]))
    exact (mul_le_mul_of_nonneg_left hexp_le hR_pos.le).trans_eq (by field_simp [hR_pos.ne'])
  have hbad_sum : ∑ k : Fin (L + 1), μ.real (E_bad k) ≤ δ :=
    (Finset.sum_le_sum fun k _ ↦ hbad_bound k).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [show (L + 1 : ℝ) ≠ 0 by positivity]
  have h1 : (1 : ℝ) ≤ μ.real E_good + ∑ k : Fin (L + 1), μ.real (E_bad k) :=
    (probReal_univ.symm.trans_le (measureReal_mono huniv (measure_ne_top μ _))).trans <|
      (measureReal_union_le _ _).trans <| add_le_add le_rfl
        (by simpa using measureReal_biUnion_finset_le_poe (μ := μ) Finset.univ E_bad)
  linarith

end MatrixChernoffPersistence

end Papers.arxiv_2501_07652
