module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Tanja Neder, "An adaptive
   proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex
   constraints", arXiv:2505.15369 (arXiv:2505.15369v4), https://arxiv.org/abs/2505.15369v4, DOI:
   https://doi.org/10.46298/jnsao-2026-15731. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15369.Defs

import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
import PaperLib.Optimization.VariationalAnalysis.MoreauRockafellar
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Constraint Qualifications for Nonsmooth DC Optimization with Convex Constraints

Equivalence, hierarchy, and counterexamples for `StCQ`, `mSCQ`, `mEMFCQ`, and `NNAMCQ` of Kanzow
and Neder (`arXiv:2505.15369v4`, JNSAO Vol. 6, 2026, DOI: `10.46298/jnsao-2026-15731`), formalized
under standard Lean axioms inside `namespace Papers.arxiv_2505_15369`.

## Main declarations and source correspondence (`psALMDC_jnsao.tex`, `arXiv:2505.15369v4`)

* Full row rank (line 743) and `mSCQ → StCQ` (line 737; see `README.md#formalization-notes`) —
  `DCProblem.surjective_eqMatVec_of_zero_mem_interior_image`,
  `DCProblem.numEq_le_dim_of_zero_mem_interior_image`, `DCProblem.MSCQ.stCQ`.
* Planar counterexample (`\label{ex: CQs}`, lines 747–758) — `exCQsProblem`, companion lemmas,
  and `exists_stCQ_not_mscq_and_not_nnamcq`.
* Pointwise `mEMFCQ ↔ NNAMCQ` (`\label{lem: CQs_stepOne}`, lines 763–770, 1247–1294) —
  `DCProblem.memfcq_iff_nnamcq`.
* Global `mSCQ` equivalence (`\label{lem: CQs}`, lines 772–778, 1296–1322; see
  `README.md#formalization-notes`) —
  `DCProblem.MSCQ.memfcq`, `DCProblem.MSCQ.nnamcq`, `DCProblem.mscq_of_memfcq`,
  `DCProblem.mscq_iff_exists_memfcq`, `DCProblem.mscq_iff_forall_memfcq`,
  `DCProblem.mscq_iff_forall_nnamcq`, `DCProblem.mscq_iff_nonempty_and_forall_nnamcq`, and
  `lemma_cqs_counterexample_empty_feasibleSet`.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2505_15369

/-! ### Private Convex-Analytic and Separation Helpers -/

private lemma combo_mem_intrinsicInterior {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) {z₀ w : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ intrinsicInterior ℝ C)
    (hw : w ∈ C) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • z₀ + b • w ∈ intrinsicInterior ℝ C := by
  have hz₀_C : z₀ ∈ C := intrinsicInterior_subset hz₀
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hz₀ ⊢
  refine ⟨subset_affineSpan ℝ C (hC hz₀_C hw ha.le hb hab), ?_⟩
  let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ a⁻¹ • (y - b • w)
  have hu_at : u (a • z₀ + b • w) = z₀ := by
    dsimp only [u]; rw [add_sub_cancel_right, inv_smul_smul₀ ha.ne']
  filter_upwards [(by fun_prop : Continuous u).continuousAt.preimage_mem_nhds
    (hu_at.symm ▸ hz₀.2)] with y hy hy_aff
  have hu_line : u y = AffineMap.lineMap w y a⁻¹ := by
    rw [AffineMap.lineMap_apply_module]; dsimp only [u]
    rw [smul_sub, sub_eq_add_neg, add_comm, smul_smul, ← neg_smul]
    congr 2; field_simp [ha.ne']; linarith
  have hu_C : u y ∈ C :=
    hy (hu_line ▸ AffineMap.lineMap_mem a⁻¹ (subset_affineSpan ℝ C hw) hy_aff)
  have hy_eq : a • u y + b • w = y := by
    dsimp only [u]; rw [smul_inv_smul₀ ha.ne', sub_add_cancel]
  exact hy_eq ▸ hC hu_C hw ha.le hb hab

private lemma subdifferential_inner_left {n : ℕ} (g x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (⟪g, z⟫_ℝ : EReal)) x = {g} := by
  ext s; rw [TauCeti.mem_subdifferential_coe_iff, mem_singleton_iff]
  simp only [innerₗ_apply_apply]; refine ⟨fun h ↦ ?_, fun hs y ↦ ?_⟩
  · have hspec := h (x + (s - g))
    rw [add_sub_cancel_left, inner_add_right, real_inner_comm (s - g) g] at hspec
    have hle : ⟪s - g, s - g⟫_ℝ ≤ 0 := by rw [inner_sub_right]; linarith
    rw [real_inner_self_eq_norm_sq] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (s - g)]))
  · subst hs; rw [real_inner_comm s (y - x), ← inner_add_right, add_sub_cancel]

private lemma zero_mem_subdiff_sum_add_normalCone {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X)
    {x₀ g₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∀ i, ConvexOn ℝ Set.univ (φ i))
    (hmin : ∀ x ∈ X, ⟪g₀, x₀⟫_ℝ + ∑ i, lam i * φ i x₀ ≤ ⟪g₀, x⟫_ℝ + ∑ i, lam i * φ i x) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ {g₀} + (∑ i : Fin m, lam i •
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (φ i z : EReal)) x₀) +
      Optimization.normalCone X x₀ := by
  have hg₀_conv : ConvexOn ℝ Set.univ (fun z ↦ ⟪g₀, z⟫_ℝ) := ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦
    by dsimp only; rw [inner_add_right, inner_smul_right, inner_smul_right, smul_eq_mul,
      smul_eq_mul]⟩
  have hsum_conv := Optimization.convexOn_finset_sum_mul convex_univ Finset.univ
    (fun i _ ↦ hlam i) (fun i _ ↦ hφ i)
  have h0 :=
    (Optimization.isMinOn_add_iff_zero_mem_subdifferential_add_normalCone_of_finiteDimensional
      hX hg₀_conv hsum_conv hx₀).mp hmin
  rwa [subdifferential_inner_left g₀ x₀, VariationalAnalysis.subdifferential_finset_sum_nonneg_mul
    Finset.univ (fun i _ ↦ hφ i) (fun i _ ↦ hlam i) x₀] at h0

private lemma mem_finset_sum_smul_set {ι : Type*} {n : ℕ} (I : Finset ι) (lam : ι → ℝ)
    (F : ι → Set (EuclideanSpace ℝ (Fin n))) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ ∑ i ∈ I, lam i • F i) :
    ∃ ω : ι → EuclideanSpace ℝ (Fin n), (∀ i ∈ I, ω i ∈ F i) ∧ w = ∑ i ∈ I, lam i • ω i := by
  classical
  induction I using Finset.induction_on generalizing w with
  | empty =>
    rw [Finset.sum_empty] at hw
    exact ⟨fun _ ↦ 0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, by simpa using hw⟩
  | @insert a K ha ih =>
    rw [Finset.sum_insert ha] at hw
    rcases Set.mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
    rcases Set.mem_smul_set.mp hu with ⟨ωa, hωa, rfl⟩
    rcases ih hv with ⟨ωK, hωK, rfl⟩
    refine ⟨fun i ↦ if i = a then ωa else ωK i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hiK
      · simp [hωa]
      · simp [ne_of_mem_of_not_mem hiK ha, hωK i hiK]
    · rw [Finset.sum_insert ha]; simp only [↓reduceIte, add_right_inj]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [ne_of_mem_of_not_mem hi ha]

private lemma zero_mem_singleton_add_zero_subdiff_add_normalCone {n m p : ℕ}
    (P : DCProblem n m p) (x v ν : EuclideanSpace ℝ (Fin n))
    (hν : ν ∈ Optimization.normalCone P.C x) (hsum : v + ν = 0) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ {v} + (∑ i : Fin m, (0 : EuclideanSpace ℝ (Fin m)) i •
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.c i z : EReal)) x) + Optimization.normalCone P.C x := by
  have h0 : ∀ I : Finset (Fin m), (0 : EuclideanSpace ℝ (Fin n)) ∈ ∑ i ∈ I, (0 : ℝ) •
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.c i z : EReal)) x := by
    intro I; classical
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a K ha ih =>
      have hne := (VariationalAnalysis.subdifferential_nonempty_convex_isCompact
        (VariationalAnalysis.isProperConvex_coe_of_convexOn (P.hc a)) (x := x) (by simp)).1
      rw [Finset.sum_insert ha, Set.zero_smul_set hne, zero_add]; exact ih
  exact Set.mem_add.2 ⟨v, Set.mem_add.2 ⟨v, mem_singleton _, 0,
    by simpa using h0 Finset.univ, add_zero _⟩, ν, hν, hsum⟩

private lemma exists_disjoint_openRay_of_zero_notMem_interior {p : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin p))} (h0K : (0 : EuclideanSpace ℝ (Fin p)) ∈ K)
    (hK_conv : Convex ℝ K) (hnot_int : (0 : EuclideanSpace ℝ (Fin p)) ∉ interior K) :
    ∃ v : EuclideanSpace ℝ (Fin p), v ≠ 0 ∧ Disjoint K {w | ∃ β : ℝ, 0 < β ∧ w = β • v} := by
  by_contra h_all; push Not at h_all
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · exact hnot_int (by simp [eq_univ_of_forall fun y ↦
      Subsingleton.elim y (0 : EuclideanSpace ℝ (Fin 0)) ▸ h0K])
  · have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
    have hray : ∀ v : EuclideanSpace ℝ (Fin p), v ≠ 0 → ∃ β : ℝ, 0 < β ∧ β • v ∈ K := fun v hv ↦ by
      obtain ⟨_, hwK, β, hβ, rfl⟩ := Set.not_disjoint_iff.mp (h_all v hv); exact ⟨β, hβ, hwK⟩
    have he_ne : ∀ j : Fin p, EuclideanSpace.single j (1 : ℝ) ≠ 0 := fun j h0 ↦ by
      have := congr_arg (fun z : EuclideanSpace ℝ (Fin p) ↦ z j) h0; simp at this
    choose βp hβp_pos hβp_mem using fun j : Fin p ↦ hray _ (he_ne j)
    choose βn hβn_pos hβn_mem using fun j : Fin p ↦ hray _ (neg_ne_zero.2 (he_ne j))
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ min (βp j) (βn j))
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ lt_min (hβp_pos j) (hβn_pos j)
    have hseg : ∀ (j : Fin p) {t : ℝ}, |t| ≤ δ → t • EuclideanSpace.single j (1 : ℝ) ∈ K := by
      intro j t ht; rcases le_or_gt 0 t with ht0 | ht0
      · have hle : t ≤ βp j := (abs_of_nonneg ht0 ▸ ht).trans
          ((Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_left _ _))
        simpa [smul_smul, div_mul_cancel₀ _ (hβp_pos j).ne'] using hK_conv (hβp_mem j) h0K
          (div_nonneg ht0 (hβp_pos j).le) (sub_nonneg.2 ((div_le_one (hβp_pos j)).2 hle))
          (add_sub_cancel _ _)
      · have hle : -t ≤ βn j := (abs_of_neg ht0 ▸ ht).trans
          ((Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_right _ _))
        simpa [smul_neg, smul_smul, div_mul_cancel₀ _ (hβn_pos j).ne'] using hK_conv (hβn_mem j) h0K
          (div_nonneg (neg_pos.2 ht0).le (hβn_pos j).le)
          (sub_nonneg.2 ((div_le_one (hβn_pos j)).2 hle)) (add_sub_cancel _ _)
    have hp_real : (0 : ℝ) < p := Nat.cast_pos.2 hp_pos
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin p)) (δ / p) ⊆ K := fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hz_mem : ∀ j ∈ (Finset.univ : Finset (Fin p)),
          ((p : ℝ) * y j) • EuclideanSpace.single j (1 : ℝ) ∈ K := fun j _ ↦ by
        apply hseg j; rw [abs_mul, abs_of_pos hp_real]
        have hsq : (y j) ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (y k)) (Finset.mem_univ j)
        have hcj : |y j| ≤ ‖y‖ := by nlinarith [norm_nonneg y, abs_nonneg (y j), sq_abs (y j)]
        exact (mul_le_mul_of_nonneg_left (hcj.trans hy.le) hp_real.le).trans_eq
          (mul_div_cancel₀ δ hp_real.ne')
      have hcomb := hK_conv.sum_mem (fun _ _ ↦ by positivity)
        (by simp [hp_real.ne'] : ∑ _j ∈ (Finset.univ : Finset (Fin p)), (1 / (p : ℝ)) = 1) hz_mem
      have hcomb_eq : ∑ j : Fin p, (1 / (p : ℝ)) •
          (((p : ℝ) * y j) • EuclideanSpace.single j (1 : ℝ)) = y := by
        ext k; simp [smul_smul, hp_real.ne', Pi.single_apply]
      exact hcomb_eq ▸ hcomb
    exact hnot_int (mem_interior_iff_mem_nhds.2
      (Metric.mem_nhds_iff.2 ⟨δ / p, div_pos hδ_pos hp_real, hball⟩))

private lemma exists_multiplier_of_no_strict_sol {n m p : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_conv : Convex ℝ X)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X)
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hL0 : L x₀ = 0)
    (hL_combo : ∀ {x y : EuclideanSpace ℝ (Fin n)} {a b : ℝ},
      a + b = 1 → L (a • x + b • y) = a • L x + b • L y)
    {φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hφ_conv : ∀ i, ConvexOn ℝ Set.univ (φ i))
    {I : Set (Fin m)} (hno : ¬ ∃ x ∈ X, L x = 0 ∧ ∀ i ∈ I, φ i x < 0) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
      (lam ≠ 0 ∨ mu ≠ 0) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ I → lam i = 0) ∧
      ∀ x ∈ X, 0 ≤ ⟪mu, L x⟫_ℝ + ∑ i : Fin m, lam i * φ i x := by
  let S : Set (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) :=
    {w | ∃ x ∈ X, w.ofLp.1 = L x ∧ ∀ i ∈ I, φ i x < w.ofLp.2 i}
  have h0_notMem : (0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) ∉ S :=
    fun ⟨x, hx, hLx, hlt⟩ ↦ hno ⟨x, hx, hLx.symm, hlt⟩
  have hS_ne : S.Nonempty := ⟨WithLp.toLp 2 (L x₀, WithLp.toLp 2 fun i ↦ φ i x₀ + 1),
    x₀, hx₀, rfl, fun i _ ↦ lt_add_one (φ i x₀)⟩
  have hS_conv : Convex ℝ S := by
    rintro w₁ ⟨x₁, hx₁, hz₁, hα₁⟩ w₂ ⟨x₂, hx₂, hz₂, hα₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hX_conv hx₁ hx₂ ha hb hab, ?_, fun i hi ↦ ?_⟩
    · change a • w₁.ofLp.1 + b • w₂.ofLp.1 = L (a • x₁ + b • x₂); rw [hL_combo hab, hz₁, hz₂]
    · have hc := (hφ_conv i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
      have hlt : a * φ i x₁ + b * φ i x₂ < a * w₁.ofLp.2 i + b * w₂.ofLp.2 i := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; simpa only [zero_mul, zero_add, one_mul] using hα₂ i hi
        · linarith [mul_lt_mul_of_pos_left (hα₁ i hi) ha_pos,
            mul_le_mul_of_nonneg_left (hα₂ i hi).le hb]
      exact hc.trans_lt hlt
  obtain ⟨aSep, haSep_ne, haSep_le⟩ := VariationalAnalysis.exists_ne_zero_inner_le_of_disjoint
    (singleton_nonempty _) (convex_singleton 0) hS_ne hS_conv
    (Set.disjoint_singleton_left.2 h0_notMem)
  let mu := aSep.ofLp.1; let lam := aSep.ofLp.2
  have hne : lam ≠ 0 ∨ mu ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact haSep_ne (WithLp.ofLp_injective 2 (Prod.ext hboth.2 hboth.1))
  have hsep : ∀ x ∈ X, ∀ α : Fin m → ℝ, (∀ i ∈ I, φ i x < α i) →
      0 ≤ ⟪mu, L x⟫_ℝ + ∑ i : Fin m, lam i * α i := fun x hx α hα ↦ by
    let w : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :=
      WithLp.toLp 2 (L x, WithLp.toLp 2 α)
    have hle := haSep_le 0 (mem_singleton 0) w ⟨x, hx, rfl, hα⟩
    rw [inner_zero_right, WithLp.prod_inner_apply aSep w, PiLp.inner_apply lam] at hle
    exact hle.trans_eq (by congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  have hprobe : ∀ (i : Fin m) (t : ℝ), (i ∈ I → φ i x₀ < t) →
      0 ≤ lam i * t + ∑ j ∈ Finset.univ.erase i, lam j * (φ j x₀ + 1) := fun i t ht ↦ by
    have hle := hsep x₀ hx₀ (fun j ↦ if j = i then t else φ j x₀ + 1) fun j hj ↦ by
      split_ifs with hji
      · exact hji ▸ ht (hji ▸ hj)
      · exact lt_add_one _
    rw [hL0, inner_zero_right, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hle
    have herase : ∑ j ∈ Finset.univ.erase i, lam j * (if j = i then t else φ j x₀ + 1) =
        ∑ j ∈ Finset.univ.erase i, lam j * (φ j x₀ + 1) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rwa [herase, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hle
  have hlam_inact : ∀ i : Fin m, i ∉ I → lam i = 0 := fun i hi ↦ by
    by_contra hli
    let rest : ℝ := ∑ j ∈ Finset.univ.erase i, lam j * (φ j x₀ + 1)
    have hle := hprobe i (-(rest + 1) / lam i) fun hi' ↦ (hi hi').elim
    have hcalc : lam i * (-(rest + 1) / lam i) + rest = -1 := by field_simp [hli]; ring
    linarith
  have hlam_nn : ∀ i : Fin m, 0 ≤ lam i := fun i ↦ by
    by_cases hi : i ∈ I
    · by_contra hneg; push Not at hneg
      let rest : ℝ := ∑ j ∈ Finset.univ.erase i, lam j * (φ j x₀ + 1)
      let t : ℝ := max (φ i x₀ + 1) ((|rest| + 1) / (-lam i))
      have hle := hprobe i t fun _ ↦ (lt_add_one _).trans_le (le_max_left _ _)
      have hprod : |rest| + 1 ≤ t * (-lam i) :=
        (div_le_iff₀ (neg_pos.2 hneg)).mp (le_max_right _ _)
      linarith [le_abs_self rest]
    · rw [hlam_inact i hi]
  refine ⟨lam, mu, hne, hlam_nn, hlam_inact, fun x hx ↦ ?_⟩
  by_contra hlt; push Not at hlt
  let gap : ℝ := -(⟪mu, L x⟫_ℝ + ∑ i : Fin m, lam i * φ i x)
  let S_lam : ℝ := ∑ i : Fin m, lam i + 1
  have hSlam_pos : 0 < S_lam :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hlam_nn i) zero_lt_one
  let ε : ℝ := gap / (2 * S_lam)
  have hε_pos : 0 < ε := div_pos (neg_pos.2 hlt) (mul_pos zero_lt_two hSlam_pos)
  have hle := hsep x hx (fun i ↦ φ i x + ε) fun i _ ↦ lt_add_of_pos_right _ hε_pos
  have hexpand : ∑ i : Fin m, lam i * (φ i x + ε) =
      (∑ i : Fin m, lam i * φ i x) + ε * ∑ i : Fin m, lam i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hε_bound : ε * ∑ i : Fin m, lam i ≤ gap / 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : ∑ i, lam i ≤ S_lam)
      hε_pos.le).trans_eq (by dsimp only [ε]; field_simp [hSlam_pos.ne']; rfl)
  rw [hexpand] at hle; linarith

namespace DCProblem

variable {n m p : ℕ}

private lemma eqMap_combo (P : DCProblem n m p) {x y : EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} (hab : a + b = 1) : P.eqMap (a • x + b • y) = a • P.eqMap x + b • P.eqMap y := by
  rw [P.eqMap_def, P.eqMap_def, P.eqMap_def, P.eqMatVec_add, P.eqMatVec_smul, P.eqMatVec_smul,
    smul_sub, smul_sub]
  calc a • P.eqMatVec x + b • P.eqMatVec y - P.b
      = a • P.eqMatVec x + b • P.eqMatVec y - (a + b) • P.b := by rw [hab, one_smul]
    _ = (a • P.eqMatVec x - a • P.b) + (b • P.eqMatVec y - b • P.b) := by rw [add_smul]; abel

private lemma convex_image_eqMap (P : DCProblem n m p) : Convex ℝ (P.eqMap '' P.C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a • x + b • y, P.hC_convex hx hy ha hb hab, P.eqMap_combo hab⟩

private lemma exists_pos_smul_mem_image_eqMap (P : DCProblem n m p)
    (hint : (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C))
    (y : EuclideanSpace ℝ (Fin p)) : ∃ t : ℝ, 0 < t ∧ t • y ∈ P.eqMap '' P.C := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let t : ℝ := ε / (2 * (‖y‖ + 1))
  have ht_pos : 0 < t := div_pos hε (mul_pos zero_lt_two (by positivity))
  refine ⟨t, ht_pos, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hle : t * ‖y‖ ≤ ε / 2 := by
    dsimp only [t]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [norm_nonneg y]
  linarith

/-! ### Full Row-Rank and Relation Between `mSCQ` and `StCQ` -/

/-- Whenever `0 ∈ int(ℓ(C))`, the linear equality map `x ↦ A x` is surjective onto `ℝᵖ`. -/
theorem surjective_eqMatVec_of_zero_mem_interior_image (P : DCProblem n m p)
    (hint : (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C)) :
    Function.Surjective P.eqMatVec := fun y ↦ by
  obtain ⟨x₀, _, hx₀⟩ := interior_subset hint
  obtain ⟨t, ht, x₁, _, hx₁⟩ := P.exists_pos_smul_mem_image_eqMap hint y
  exact ⟨t⁻¹ • (x₁ - x₀), by
    rw [P.eqMatVec_smul, ← P.eqMap_sub_eqMap, hx₁, hx₀, sub_zero, inv_smul_smul₀ ht.ne']⟩

/-- Whenever `0 ∈ int(ℓ(C))`, the number of equality constraints satisfies `p ≤ n`. -/
theorem numEq_le_dim_of_zero_mem_interior_image (P : DCProblem n m p)
    (hint : (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C)) : p ≤ n := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) := Matrix.toEuclideanLin P.A
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 fun y ↦ by
    obtain ⟨x, hx⟩ := P.surjective_eqMatVec_of_zero_mem_interior_image hint y
    refine ⟨x, ?_⟩
    ext j; simpa [L, Matrix.toLpLin_apply, P.eqMatVec_apply] using
      congr_arg (fun z : EuclideanSpace ℝ (Fin p) ↦ z j) hx
  have hle := LinearMap.finrank_range_le L
  rwa [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hle

/-- The modified Slater constraint qualification (`mSCQ`) implies `StCQ`. -/
theorem MSCQ.stCQ {P : DCProblem n m p} (hm : P.MSCQ) : P.StCQ := by
  obtain ⟨xTilde, hs⟩ := (P.mscq_iff).mp hm
  rcases (P.isSlaterPoint_iff xTilde).mp hs with ⟨hxTilde_C, hc_lt, hxTilde_eq, hint⟩
  have hxTilde_map : P.eqMap xTilde = 0 := (P.eqMap_eq_zero_iff xTilde).2 hxTilde_eq
  obtain ⟨z₀, hz₀⟩ := Set.Nonempty.intrinsicInterior P.hC_convex P.hC_nonempty
  obtain ⟨t, ht_pos, w, hw_C, hw_eq⟩ := P.exists_pos_smul_mem_image_eqMap hint (-P.eqMap z₀)
  let a : ℝ := t / (1 + t); let b : ℝ := 1 / (1 + t)
  have h1t : 0 < 1 + t := by linarith
  have hab : a + b = 1 := by dsimp only [a, b]; rw [← add_div, add_comm t 1, div_self h1t.ne']
  let z₁ : EuclideanSpace ℝ (Fin n) := a • z₀ + b • w
  have hz₁_ri : z₁ ∈ intrinsicInterior ℝ P.C := combo_mem_intrinsicInterior P.hC_convex hz₀ hw_C
    (div_pos ht_pos h1t) (div_nonneg zero_le_one h1t.le) hab
  have hz₁_map : P.eqMap z₁ = 0 := by
    rw [P.eqMap_combo hab, hw_eq, smul_neg, smul_neg, smul_smul]
    have hcoef : b * t = a := by dsimp only [a, b]; ring
    rw [hcoef, add_neg_cancel]
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ s • z₁ + (1 - s) • xTilde
  have hev_all : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin m, P.c i (y s) < 0 :=
    eventually_all.2 fun i ↦ ((P.continuous_c i).comp (by fun_prop : Continuous y)).continuousAt
      |>.eventually (Iio_mem_nhds (by simpa [y] using hc_lt i))
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp hev_all
  let s : ℝ := min (δ / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs_lt_one : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hs_dist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine (P.stCQ_iff).2 ⟨y s, combo_mem_intrinsicInterior P.hC_convex hz₁_ri hxTilde_C hs_pos
    (sub_nonneg.2 hs_lt_one.le) (add_sub_cancel s 1), hδ_lt hs_dist, ?_⟩
  apply (P.eqMap_eq_zero_iff (y s)).mp
  rw [P.eqMap_combo (add_sub_cancel s 1), hz₁_map, hxTilde_map, smul_zero, smul_zero, add_zero]

/-! ### Pointwise Equivalence Between `mEMFCQ` and `NNAMCQ` -/

/-- At any feasible point `xHat` of `(P)`, `mEMFCQ` is equivalent to `NNAMCQ`. -/
theorem memfcq_iff_nnamcq (P : DCProblem n m p)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ P.feasibleSet) :
    P.MEMFCQ xHat ↔ P.NNAMCQ xHat := by
  rcases (P.mem_feasibleSet_iff xHat).mp hxHat with ⟨hxC, hxc, hxeq⟩
  constructor
  · intro hmem
    rcases (P.memfcq_iff xHat).mp hmem with ⟨hint, d, hd_tan, hd_eq, hd_lt⟩
    rw [P.nnamcq_iff]; rintro ⟨lam, mu, hne, hlam_nn, h0_mem, hcomp⟩
    have hcomp_each : ∀ i : Fin m, lam i * P.c i xHat = 0 := by
      have hsum_neg : ∑ i : Fin m, (-(lam i * P.c i xHat)) = 0 := by
        rw [Finset.sum_neg_distrib, neg_eq_zero]; rw [PiLp.inner_apply] at hcomp
        simpa [P.ineqVec_apply, mul_comm] using hcomp
      have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ -(lam i * P.c i xHat) :=
        fun i _ ↦ neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (hxc i))
      exact fun i ↦ neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_neg i
        (Finset.mem_univ i))
    have hlam_inactive : ∀ i : Fin m, i ∉ P.activeSet xHat → lam i = 0 := fun i hi ↦
      (mul_eq_zero.mp (hcomp_each i)).resolve_right ((P.mem_activeSet_iff xHat i).not.mp hi)
    rcases Set.mem_add.mp h0_mem with ⟨u, hu, ν, hν_norm, huν⟩
    rcases Set.mem_add.mp hu with ⟨_, rfl, w, hw, rfl⟩
    rcases mem_finset_sum_smul_set Finset.univ (fun i ↦ lam i)
      (fun i ↦ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.c i z : EReal)) xHat) hw with ⟨ω, hω, rfl⟩
    have hν_polar : ν ∈ Optimization.polarCone (Optimization.bouligandTangentCone P.C xHat) := by
      rwa [Optimization.polarCone_bouligandTangentCone_eq_normalCone P.hC_convex hxC]
    have hνd_le : ⟪ν, d⟫_ℝ ≤ 0 := (Optimization.mem_polarCone_iff.mp hν_polar) d hd_tan
    have hωd_lt : ∀ i ∈ P.activeSet xHat, ⟪ω i, d⟫_ℝ < 0 := fun i hi ↦
      ((VariationalAnalysis.isGreatest_inner_subdifferential_eq_rightDirDeriv
        (P.hc i) xHat d).2 ⟨ω i, hω i (Finset.mem_univ i), rfl⟩).trans_lt (hd_lt i hi)
    have hterm_nonpos : ∀ i : Fin m, lam i * ⟪ω i, d⟫_ℝ ≤ 0 := fun i ↦ by
      by_cases hi : i ∈ P.activeSet xHat
      · exact mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (hωd_lt i hi).le
      · rw [hlam_inactive i hi, zero_mul]
    have hscalar : (∑ i : Fin m, lam i * ⟪ω i, d⟫_ℝ) + ⟪ν, d⟫_ℝ = 0 := by
      have h0d : ⟪P.eqMatTransposeVec mu + (∑ i : Fin m, lam i • ω i) + ν, d⟫_ℝ = 0 := by
        rw [huν, inner_zero_left]
      rw [inner_add_left, inner_add_left, P.inner_eqMatTransposeVec, hd_eq, inner_zero_right,
        zero_add, sum_inner] at h0d
      simpa only [inner_smul_left, starRingEnd_apply, star_trivial] using h0d
    have hlam_zero : lam = 0 := by
      ext i; by_contra hli_ne
      have hli_pos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hli_ne)
      have hi_act : i ∈ P.activeSet xHat :=
        by_contra fun hi_nact ↦ hli_ne (hlam_inactive i hi_nact)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hscalar
      linarith [mul_neg_of_pos_of_neg hli_pos (hωd_lt i hi_act),
        Finset.sum_nonpos (s := Finset.univ.erase i) fun j _ ↦ hterm_nonpos j]
    have hmu_ne : mu ≠ 0 := hne.resolve_left (not_not.2 hlam_zero)
    have hneg_norm : -P.eqMatTransposeVec mu ∈ Optimization.normalCone P.C xHat := by
      have hsum_zero : (∑ i : Fin m, lam i • ω i) = 0 := by simp [hlam_zero]
      rw [hsum_zero, add_zero] at huν; rwa [← eq_neg_of_add_eq_zero_right huν]
    obtain ⟨t, ht_pos, x, hx, hx_eq⟩ := P.exists_pos_smul_mem_image_eqMap hint (-mu)
    have hle := (Optimization.mem_normalCone_iff.mp hneg_norm).2 x hx
    rw [inner_neg_left, P.inner_eqMatTransposeVec, ← P.eqMap_sub_eqMap, hxeq, sub_zero, hx_eq,
      inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq] at hle
    linarith [mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr hmu_ne))]
  · intro hnn; by_contra hnot_mem; rw [P.memfcq_iff] at hnot_mem
    by_cases hint : (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C)
    · obtain ⟨lam, mu, hne, hlam_nn, hlam_inact, hmin_dir⟩ :=
        exists_multiplier_of_no_strict_sol
          (Optimization.convex_bouligandTangentCone P.hC_convex hxC)
          (Optimization.zero_mem_bouligandTangentCone hxC) P.eqMatVec_zero
          (fun _ ↦ by rw [P.eqMatVec_add, P.eqMatVec_smul, P.eqMatVec_smul])
          (fun i ↦ VariationalAnalysis.convexOn_rightDirDeriv (P.hc i) xHat)
          (fun hd ↦ hnot_mem ⟨hint, hd⟩)
      have hcomp : ⟪lam, P.ineqVec xHat⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i ∈ P.activeSet xHat
        · rw [P.mem_activeSet_iff] at hi; simp [hi]
        · simp [hlam_inact i hi]
      have h0_sub := zero_mem_subdiff_sum_add_normalCone
        (Optimization.convex_bouligandTangentCone P.hC_convex hxC)
        (g₀ := P.eqMatTransposeVec mu) (Optimization.zero_mem_bouligandTangentCone hxC)
        hlam_nn (fun i ↦ VariationalAnalysis.convexOn_rightDirDeriv (P.hc i) xHat) fun d hd ↦ by
          simp only [P.inner_eqMatTransposeVec, P.eqMatVec_zero, inner_zero_right,
            TauCeti.rightDirDeriv_zero_right, mul_zero, Finset.sum_const_zero, add_zero]
          exact hmin_dir d hd
      have hsum_eq : (∑ i : Fin m, lam i • TauCeti.subdifferential
          (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun d ↦ (TauCeti.rightDirDeriv (P.c i) xHat d : EReal)) 0) =
          ∑ i : Fin m, lam i • TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.c i z : EReal)) xHat :=
        Finset.sum_congr rfl fun i _ ↦ congr_arg (lam i • ·)
          (VariationalAnalysis.subdifferential_rightDirDeriv_zero (P.hc i) xHat)
      have hnorm_tan : Optimization.normalCone (Optimization.bouligandTangentCone P.C xHat) 0 =
          Optimization.normalCone P.C xHat := by
        rw [← Optimization.polarCone_bouligandTangentCone_eq_normalCone P.hC_convex hxC]
        ext v; rw [Optimization.mem_normalCone_iff, Optimization.mem_polarCone_iff]
        simp [Optimization.zero_mem_bouligandTangentCone hxC]
      rw [hsum_eq, hnorm_tan] at h0_sub
      exact (P.nnamcq_iff xHat).mp hnn ⟨lam, mu, hne, hlam_nn, h0_sub, hcomp⟩
    · have h0K : (0 : EuclideanSpace ℝ (Fin p)) ∈ P.eqMap '' P.C := ⟨xHat, hxC, hxeq⟩
      obtain ⟨v, _, hdisj_ray⟩ :=
        exists_disjoint_openRay_of_zero_notMem_interior h0K P.convex_image_eqMap hint
      let R : Set (EuclideanSpace ℝ (Fin p)) := {w | ∃ β : ℝ, 0 < β ∧ w = β • v}
      have hR_ne : R.Nonempty := ⟨v, 1, zero_lt_one, (one_smul ℝ v).symm⟩
      have hR_conv : Convex ℝ R := by
        rintro _ ⟨β₁, hβ₁, rfl⟩ _ ⟨β₂, hβ₂, rfl⟩ a b ha hb hab
        refine ⟨a * β₁ + b * β₂, ?_, by rw [add_smul, smul_smul, smul_smul]⟩
        rcases ha.eq_or_lt with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; simp [hβ₂]
        · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hβ₁) (mul_nonneg hb hβ₂.le)
      obtain ⟨mu, hmu_ne, hsep⟩ := VariationalAnalysis.exists_ne_zero_inner_le_of_disjoint
        ⟨0, h0K⟩ P.convex_image_eqMap hR_ne hR_conv hdisj_ray
      have hmu_le : ∀ y ∈ P.eqMap '' P.C, ⟪mu, y⟫_ℝ ≤ 0 := by
        intro y hy; by_contra hy_pos; push Not at hy_pos
        rcases le_or_gt ⟪mu, v⟫_ℝ 0 with hmv | hmv
        · linarith [hsep y hy v ⟨1, zero_lt_one, (one_smul ℝ v).symm⟩]
        · let β : ℝ := ⟪mu, y⟫_ℝ / (2 * ⟪mu, v⟫_ℝ)
          have h1 := hsep y hy (β • v) ⟨β, div_pos hy_pos (mul_pos zero_lt_two hmv), rfl⟩
          rw [inner_smul_right] at h1
          have hcalc : β * ⟪mu, v⟫_ℝ = ⟪mu, y⟫_ℝ / 2 := by dsimp only [β]; field_simp [hmv.ne']
          linarith
      have hnorm_mem : P.eqMatTransposeVec mu ∈ Optimization.normalCone P.C xHat :=
        Optimization.mem_normalCone_iff.2 ⟨hxC, fun x hx ↦ by
          rw [P.inner_eqMatTransposeVec, ← P.eqMap_sub_eqMap, hxeq, sub_zero]
          exact hmu_le (P.eqMap x) ⟨x, hx, rfl⟩⟩
      exact (P.nnamcq_iff xHat).mp hnn ⟨0, -mu, Or.inr (neg_ne_zero.2 hmu_ne), fun _ ↦ le_rfl,
        zero_mem_singleton_add_zero_subdiff_add_normalCone P xHat (P.eqMatTransposeVec (-mu))
          (P.eqMatTransposeVec mu) hnorm_mem (by rw [P.eqMatTransposeVec_neg, neg_add_cancel]),
        by simp⟩

/-! ### Global Equivalence Between `mSCQ` and `mEMFCQ` / `NNAMCQ` -/

/-- If `mSCQ` holds for `(P)`, then `mEMFCQ` holds at every feasible point of `(P)`. -/
theorem MSCQ.memfcq {P : DCProblem n m p} (hm : P.MSCQ)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ P.feasibleSet) : P.MEMFCQ xHat := by
  obtain ⟨xTilde, hs⟩ := (P.mscq_iff).mp hm
  rcases (P.isSlaterPoint_iff xTilde).mp hs with ⟨hxTilde_C, hc_lt, hxTilde_eq, hint⟩
  rcases (P.mem_feasibleSet_iff xHat).mp hxHat with ⟨hxHat_C, _, hxHat_eq⟩
  refine (P.memfcq_iff xHat).2 ⟨hint, xTilde - xHat,
    Optimization.radialCone_subset_bouligandTangentCone P.hC_convex hxHat_C
      (Optimization.sub_mem_radialCone hxHat_C hxTilde_C),
    by rw [P.eqMatVec_sub, hxTilde_eq, (P.eqMap_eq_zero_iff xHat).mp hxHat_eq, sub_self], ?_⟩
  intro i hi; rw [P.mem_activeSet_iff] at hi
  rcases (VariationalAnalysis.isGreatest_inner_subdifferential_eq_rightDirDeriv
    (P.hc i) xHat (xTilde - xHat)).1 with ⟨ω, hω, hω_eq⟩
  rw [← hω_eq]
  have hsub := (TauCeti.mem_subdifferential_coe_iff
    (innerₗ (EuclideanSpace ℝ (Fin n))) (P.c i)).mp hω xTilde
  simp only [innerₗ_apply_apply] at hsub; rw [real_inner_comm] at hsub; linarith [hc_lt i]

/-- If `mSCQ` holds for `(P)`, then `NNAMCQ` holds at every feasible point of `(P)`. -/
theorem MSCQ.nnamcq {P : DCProblem n m p} (hm : P.MSCQ)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ P.feasibleSet) : P.NNAMCQ xHat :=
  (P.memfcq_iff_nnamcq hxHat).mp (hm.memfcq hxHat)

/-- If `mEMFCQ` holds at some feasible point `xHat` of `(P)`, then `mSCQ` holds for `(P)`. -/
theorem mscq_of_memfcq (P : DCProblem n m p)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ P.feasibleSet) (hmem : P.MEMFCQ xHat) :
    P.MSCQ := by
  by_contra hnot_mscq
  have hnn : P.NNAMCQ xHat := (P.memfcq_iff_nnamcq hxHat).mp hmem
  have hint : (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C) :=
    ((P.memfcq_iff xHat).mp hmem).1
  rcases (P.mem_feasibleSet_iff xHat).mp hxHat with ⟨hxC, hxc, hxeq⟩
  obtain ⟨lam, mu, hne, hlam_nn, _, hineq_on_C⟩ :=
    exists_multiplier_of_no_strict_sol P.hC_convex hxC hxeq (fun hab ↦ P.eqMap_combo hab) P.hc
      (I := Set.univ) fun ⟨x, hx, hx_eq, hx_lt⟩ ↦ hnot_mscq <| (P.mscq_iff).2
        ⟨x, (P.isSlaterPoint_iff x).2
          ⟨hx, fun i ↦ hx_lt i (mem_univ i), (P.eqMap_eq_zero_iff x).mp hx_eq, hint⟩⟩
  have hcomp_sum : ∑ i : Fin m, lam i * P.c i xHat = 0 := by
    have hge := hineq_on_C xHat hxC; rw [hxeq, inner_zero_right, zero_add] at hge
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (hxc i)]
  have hcomp : ⟪lam, P.ineqVec xHat⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]; simpa [mul_comm] using hcomp_sum
  have h0_sub := zero_mem_subdiff_sum_add_normalCone P.hC_convex
    (g₀ := P.eqMatTransposeVec mu) hxC hlam_nn P.hc fun x hx ↦ by
      rw [P.inner_eqMatTransposeVec, P.inner_eqMatTransposeVec, (P.eqMap_eq_zero_iff xHat).mp hxeq,
        hcomp_sum, add_zero]
      have h2 : ⟪mu, P.eqMatVec x⟫_ℝ = ⟪mu, P.eqMap x⟫_ℝ + ⟪mu, P.b⟫_ℝ := by
        rw [P.eqMap_def, inner_sub_right, sub_add_cancel]
      linarith [hineq_on_C x hx]
  exact (P.nnamcq_iff xHat).mp hnn ⟨lam, mu, hne, hlam_nn, h0_sub, hcomp⟩

/-- Unconditional existential equivalence: `mSCQ` holds iff `mEMFCQ` holds at a feasible point. -/
theorem mscq_iff_exists_memfcq (P : DCProblem n m p) :
    P.MSCQ ↔ ∃ xHat ∈ P.feasibleSet, P.MEMFCQ xHat :=
  ⟨fun h ↦ let ⟨x, hs⟩ := (P.mscq_iff).mp h; ⟨x, hs.mem_feasibleSet, h.memfcq hs.mem_feasibleSet⟩,
   fun ⟨_, hxHat, hmem⟩ ↦ P.mscq_of_memfcq hxHat hmem⟩

/-- When `X ≠ ∅`, `mSCQ` holds if and only if `mEMFCQ` holds at every feasible point of `(P)`. -/
theorem mscq_iff_forall_memfcq (P : DCProblem n m p) (hfeas : P.feasibleSet.Nonempty) :
    P.MSCQ ↔ ∀ xHat ∈ P.feasibleSet, P.MEMFCQ xHat :=
  ⟨fun hm _ hx ↦ hm.memfcq hx, fun h ↦ let ⟨x, hx⟩ := hfeas; P.mscq_of_memfcq hx (h x hx)⟩

/-- When `X ≠ ∅`, `mSCQ` holds if and only if `NNAMCQ` holds at every feasible point of `(P)`. -/
theorem mscq_iff_forall_nnamcq (P : DCProblem n m p) (hfeas : P.feasibleSet.Nonempty) :
    P.MSCQ ↔ ∀ xHat ∈ P.feasibleSet, P.NNAMCQ xHat :=
  (P.mscq_iff_forall_memfcq hfeas).trans (forall₂_congr fun _ hx ↦ P.memfcq_iff_nnamcq hx)

/-- Unconditional universal equivalence: `mSCQ` holds iff `X ≠ ∅` and `NNAMCQ` holds on `X`. -/
theorem mscq_iff_nonempty_and_forall_nnamcq (P : DCProblem n m p) :
    P.MSCQ ↔ P.feasibleSet.Nonempty ∧ ∀ xHat ∈ P.feasibleSet, P.NNAMCQ xHat :=
  ⟨fun hm ↦ let ⟨x, hs⟩ := (P.mscq_iff).mp hm; ⟨⟨x, hs.mem_feasibleSet⟩, fun _ hx ↦ hm.nnamcq hx⟩,
   fun ⟨hfeas, hall⟩ ↦ (P.mscq_iff_forall_nnamcq hfeas).mpr hall⟩

end DCProblem

/-! ### Planar Counterexample to Classical `SCQ`, `StCQ`, and `EMFCQ` -/

/-- Planar DC problem on `ℝ²` with `c(x₁, x₂) = -x₂`, `ℓ(x₁, x₂) = x₁` (`A = (1, 0)`, `b = 0`),
and `C = {(0, x₂)ᵀ | x₂ ≥ 0}`, parameterized by an arbitrary DC objective `f = g - h`. -/
noncomputable def exCQsProblem (g h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h) : DCProblem 2 1 1 where
  g := g; hg := hg; h := h; hh := hh
  A := Matrix.of ![![1, 0]]; b := 0; c := fun _ x ↦ -x 1
  hc := fun _ ↦ ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  C := {x | x 0 = 0 ∧ 0 ≤ x 1}
  hC_nonempty := ⟨0, by simp⟩
  hC_closed := (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1))
  hC_convex := fun _ hx _ hy _ _ ha hb _ ↦ ⟨by simp [hx.1, hy.1], by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩

section ExCQs

variable (g h : EuclideanSpace ℝ (Fin 2) → ℝ)
  (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h)

@[simp] lemma exCQsProblem_A : (exCQsProblem g h hg hh).A = Matrix.of ![![1, 0]] := by rfl
@[simp] lemma exCQsProblem_b : (exCQsProblem g h hg hh).b = 0 := by rfl
@[simp] lemma exCQsProblem_c_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    (exCQsProblem g h hg hh).c i x = -x 1 := by rfl
@[simp] lemma exCQsProblem_C :
    (exCQsProblem g h hg hh).C = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 ≤ x 1} := by rfl
lemma exCQsProblem_eqMatVec_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    (exCQsProblem g h hg hh).eqMatVec x j = x 0 := by
  fin_cases j; simp [DCProblem.eqMatVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma exCQsProblem_eqMap_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    (exCQsProblem g h hg hh).eqMap x j = x 0 := by
  rw [DCProblem.eqMap_apply, exCQsProblem_eqMatVec_apply, exCQsProblem_b]; simp

/-- The matrix `A = (1, 0)` of `exCQsProblem` has full row rank (`eqMatVec` is surjective). -/
theorem exCQsProblem_surjective_eqMatVec :
    Function.Surjective (exCQsProblem g h hg hh).eqMatVec := fun y ↦
  ⟨WithLp.toLp 2 ![y 0, 0], by ext j; fin_cases j; simp⟩

/-- Exact relative interior `ri(C) = {(0, x₂)ᵀ | x₂ > 0}` for `exCQsProblem`. -/
theorem exCQsProblem_intrinsicInterior_C :
    intrinsicInterior ℝ (exCQsProblem g h hg hh).C = {x | x 0 = 0 ∧ 0 < x 1} := by
  let P := exCQsProblem g h hg hh; let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have haff : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ affineSpan ℝ P.C ↔ y 0 = 0 := fun y ↦ by
    refine ⟨fun hy ↦ ?_, fun hy0 ↦ ?_⟩
    · let L0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
        { toFun := fun z ↦ z 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      refine (affineSpan_le (Q := (LinearMap.ker L0).toAffineSubspace) |>.2 fun z hz ↦ ?_) hy
      exact (by simpa [P] using hz : z 0 = 0 ∧ 0 ≤ z 1).1
    · have hy_eq : AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) e₁ (y 1) = y := by
        ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module, e₁, hy0]
      exact hy_eq ▸ AffineMap.lineMap_mem (y 1)
        (subset_affineSpan ℝ P.C (by simp [P])) (subset_affineSpan ℝ P.C (by simp [P, e₁]))
  ext x; rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  change (x ∈ affineSpan ℝ P.C ∧ ∀ᶠ y in 𝓝 x, y ∈ affineSpan ℝ P.C → y ∈ P.C) ↔ x 0 = 0 ∧ 0 < x 1
  refine ⟨fun ⟨hx_aff, hev⟩ ↦ ⟨(haff x).mp hx_aff, ?_⟩, fun ⟨hx0, hx1_pos⟩ ↦ ⟨(haff x).mpr hx0, ?_⟩⟩
  · have hx0 : x 0 = 0 := (haff x).mp hx_aff
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev; by_contra hx1_le
    let y : EuclideanSpace ℝ (Fin 2) := (x 1 - δ / 2) • e₁
    have hdiff : y - x = (-(δ / 2)) • e₁ := by ext i; fin_cases i <;> simp [y, e₁, hx0]
    have he₁_sq : ‖e₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
    have he₁_norm : ‖e₁‖ = 1 := by nlinarith [norm_nonneg e₁]
    have hdist : dist y x < δ := by
      rw [dist_eq_norm, hdiff, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
    have hyC : y ∈ P.C := hball hdist ((haff y).mpr (by simp [y, e₁]))
    linarith [not_lt.mp hx1_le, (by simpa [P, y, e₁] using hyC.2 : 0 ≤ x 1 - δ / 2)]
  · filter_upwards [(PiLp.continuous_apply 2 _ 1).continuousAt.eventually
      (Ioi_mem_nhds hx1_pos)] with y hy1 hy_aff
    exact ⟨(haff y).mp hy_aff, le_of_lt hy1⟩

/-- The point `x̃ = (0, 1)ᵀ ∈ ri(C)` witnesses `StCQ` (and classical `SCQ`) for `exCQsProblem`. -/
theorem exCQsProblem_stCQ : (exCQsProblem g h hg hh).StCQ := by
  rw [(exCQsProblem g h hg hh).stCQ_iff, exCQsProblem_intrinsicInterior_C]
  exact ⟨WithLp.toLp 2 ![0, 1], ⟨by simp, by simp⟩, fun i ↦ by fin_cases i; simp,
    by ext j; fin_cases j; simp⟩

/-- The origin `x̂ = (0, 0)ᵀ` is feasible for `exCQsProblem` with active inequality constraint. -/
theorem exCQsProblem_zero_mem_feasibleSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ (exCQsProblem g h hg hh).feasibleSet ∧
      (0 : Fin 1) ∈ (exCQsProblem g h hg hh).activeSet 0 := by
  rw [(exCQsProblem g h hg hh).mem_feasibleSet_iff, (exCQsProblem g h hg hh).mem_activeSet_iff]
  exact ⟨⟨by simp, fun _ ↦ by simp, by ext j; fin_cases j; simp⟩, by simp⟩

/-- At `x̂ = 0`, the Bouligand tangent cone `T_C(0)` equals `C`. -/
theorem exCQsProblem_bouligandTangentCone_zero :
    Optimization.bouligandTangentCone (exCQsProblem g h hg hh).C 0 =
      (exCQsProblem g h hg hh).C := by
  have h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (exCQsProblem g h hg hh).C := by simp
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · refine (Optimization.bouligandTangentCone_subset_closure_radialCone h0C).trans
      (closure_minimal ?_ (exCQsProblem g h hg hh).hC_closed)
    intro d hd; rcases Optimization.mem_radialCone_iff.mp hd with ⟨_, t, ht, y, hy, rfl⟩
    rw [exCQsProblem_C] at hy ⊢
    simp only [sub_zero, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, hy.1, mul_zero, true_and]
    exact mul_nonneg ht hy.2
  · exact Optimization.radialCone_subset_bouligandTangentCone (exCQsProblem g h hg hh).hC_convex
      h0C (by simpa using Optimization.sub_mem_radialCone h0C hy)

/-- Classical `EMFCQ` holds at `x̂ = 0` along `d = (0, 1)ᵀ ∈ T_C(0)` (`A d = 0`,
`c'(0; d) = -1 < 0`). -/
theorem exCQsProblem_classical_emfcq_zero :
    let P := exCQsProblem g h hg hh
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    d ∈ Optimization.bouligandTangentCone P.C 0 ∧ P.eqMatVec d = 0 ∧
      ∀ i ∈ P.activeSet 0, TauCeti.rightDirDeriv (P.c i) 0 d = -1 := by
  refine ⟨by rw [exCQsProblem_bouligandTangentCone_zero]; simp,
    by ext j; fin_cases j; simp, fun i _ ↦ ?_⟩
  rw [TauCeti.rightDirDeriv_def]
  have himg : ((fun t : ℝ ↦ ((exCQsProblem g h hg hh).c i (0 + t • WithLp.toLp 2 ![0, 1]) -
      (exCQsProblem g h hg hh).c i 0) / t) '' Ioi (0 : ℝ)) = {-1} := by
    ext r; simp only [mem_image, mem_Ioi, mem_singleton_iff]
    exact ⟨fun ⟨t, ht, hr⟩ ↦ by rw [← hr]; simp [neg_div, div_self ht.ne'],
      fun hr ↦ ⟨1, zero_lt_one, by subst hr; simp⟩⟩
  rw [himg, csInf_singleton]

/-- Image `ℓ(C) = {0}` and failure of `0 ∈ int(ℓ(C))` for `exCQsProblem`. -/
theorem exCQsProblem_image_eqMap :
    (exCQsProblem g h hg hh).eqMap '' (exCQsProblem g h hg hh).C = {0} ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∉
        interior ((exCQsProblem g h hg hh).eqMap '' (exCQsProblem g h hg hh).C) := by
  have himg : (exCQsProblem g h hg hh).eqMap '' (exCQsProblem g h hg hh).C = {0} := by
    ext y; simp only [mem_image, mem_singleton_iff]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ⟨0, by simp, by subst hy; ext j; fin_cases j; simp⟩⟩
    subst hy; ext j; fin_cases j; rw [exCQsProblem_eqMap_apply]; exact hx.1
  refine ⟨himg, fun hint ↦ ?_⟩; rw [himg] at hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![ε / 2]
  have hz_sq : ‖z‖ ^ 2 = (ε / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [z]
  have hz_norm : ‖z‖ = ε / 2 := by nlinarith [norm_nonneg z]
  have hz0 : z = 0 := hball (by rw [Metric.mem_ball, dist_zero_right, hz_norm]; linarith)
  rw [hz0, norm_zero] at hz_norm; linarith

/-- Normal cone `N_C(0) = {x ∈ ℝ² | x₂ ≤ 0}` at `x̂ = 0` for `exCQsProblem`. -/
theorem exCQsProblem_normalCone_zero :
    Optimization.normalCone (exCQsProblem g h hg hh).C 0 = {v | v 1 ≤ 0} := by
  ext v; rw [Optimization.mem_normalCone_iff]; simp only [exCQsProblem_C, mem_ofPred_eq, sub_zero]
  refine ⟨fun hv ↦ ?_, fun hv1 ↦ ⟨⟨rfl, le_rfl⟩, fun y hy ↦ ?_⟩⟩
  · have hspec := hv.2 (WithLp.toLp 2 ![0, 1]) ⟨by simp, by simp⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hspec; simpa using hspec
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hy.1, zero_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hy.2 hv1

/-- `NNAMCQ` fails at `x̂ = 0` for `exCQsProblem`, witnessed by `λ = 0`, `μ = 1`, `ν = (-1, 0)ᵀ`. -/
theorem exCQsProblem_not_nnamcq_zero : ¬ (exCQsProblem g h hg hh).NNAMCQ 0 := by
  let P := exCQsProblem g h hg hh; rw [P.nnamcq_iff, not_not]
  let mu : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let ν : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hmu_ne : mu ≠ 0 := fun h0 ↦ by
    have h10 : (1 : ℝ) = 0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
    norm_num at h10
  have hν_norm : ν ∈ Optimization.normalCone P.C 0 := by
    rw [exCQsProblem_normalCone_zero]; simp [ν]
  have hsum : P.eqMatTransposeVec mu + ν = 0 := by
    ext i; fin_cases i <;>
      simp [P, DCProblem.eqMatTransposeVec_apply, Matrix.mulVec, dotProduct, mu, ν]
  exact ⟨0, mu, Or.inr hmu_ne, fun _ ↦ le_rfl,
    zero_mem_singleton_add_zero_subdiff_add_normalCone P 0 (P.eqMatTransposeVec mu) ν hν_norm hsum,
    by simp⟩

/-- `mEMFCQ` fails at `x̂ = 0` for `exCQsProblem`. -/
theorem exCQsProblem_not_memfcq_zero : ¬ (exCQsProblem g h hg hh).MEMFCQ 0 :=
  fun hmem ↦ (exCQsProblem_image_eqMap g h hg hh).2
    (((exCQsProblem g h hg hh).memfcq_iff 0).mp hmem).1

/-- `mSCQ` fails for `exCQsProblem`. -/
theorem exCQsProblem_not_mscq : ¬ (exCQsProblem g h hg hh).MSCQ :=
  fun hm ↦ exCQsProblem_not_nnamcq_zero g h hg hh
    (hm.nnamcq (exCQsProblem_zero_mem_feasibleSet g h hg hh).1)

end ExCQs

/-- Existence of a planar DC problem satisfying `StCQ` for which `mSCQ` fails and `NNAMCQ` fails
at a feasible point. -/
theorem exists_stCQ_not_mscq_and_not_nnamcq :
    ∃ P : DCProblem 2 1 1, P.StCQ ∧ ¬ P.MSCQ ∧ ∃ xHat ∈ P.feasibleSet, ¬ P.NNAMCQ xHat := by
  have hg : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩
  have hh : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩
  exact ⟨exCQsProblem _ _ hg hh, exCQsProblem_stCQ _ _ hg hh, exCQsProblem_not_mscq _ _ hg hh,
    0, (exCQsProblem_zero_mem_feasibleSet _ _ hg hh).1, exCQsProblem_not_nnamcq_zero _ _ hg hh⟩

/-! ### Non-Degenerate Empty-Feasible-Set Counterexample for Global CQ Equivalence -/

/-- Non-degenerate DC problem on `ℝ²` (`p = 1 ≤ 2 = n`, nontrivial DC components `g, h`, full-rank
`A = (1, 0)`, `C = ℝ²`, `0 ∈ int(ℓ(C))`, and convex `c(x) = ‖x‖² + 1`) with empty feasible set,
where `mEMFCQ` and `NNAMCQ` hold vacuously at all feasible points while `mSCQ` fails. -/
theorem lemma_cqs_counterexample_empty_feasibleSet :
    ∃ P : DCProblem 2 1 1, Function.Surjective P.eqMatVec ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (P.eqMap '' P.C) ∧ P.feasibleSet = ∅ ∧
      (∀ xHat ∈ P.feasibleSet, P.MEMFCQ xHat) ∧ (∀ xHat ∈ P.feasibleSet, P.NNAMCQ xHat) ∧
      ¬ P.MSCQ := by
  have hnorm_sq_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 + 1) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb])
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
  let P : DCProblem 2 1 1 :=
    { g := fun x ↦ ‖x‖ ^ 2 + 1, hg := hnorm_sq_conv, h := fun x ↦ x 0 + x 1
      hh := ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]; linarith⟩
      A := Matrix.of ![![1, 0]], b := 0, c := fun _ x ↦ ‖x‖ ^ 2 + 1, hc := fun _ ↦ hnorm_sq_conv
      C := Set.univ, hC_nonempty := univ_nonempty, hC_closed := isClosed_univ,
      hC_convex := convex_univ }
  have hsurj : Function.Surjective P.eqMatVec := fun y ↦ ⟨WithLp.toLp 2 ![y 0, 0], by
    ext j; fin_cases j
    simp [P, DCProblem.eqMatVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have himg : P.eqMap '' P.C = Set.univ := eq_univ_of_forall fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj y; exact ⟨x, trivial, by rw [P.eqMap_def]; simpa [P] using hx⟩
  have hempty : P.feasibleSet = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ by
    have h0 := ((P.mem_feasibleSet_iff x).mp hx).2.1 0
    change ‖x‖ ^ 2 + 1 ≤ 0 at h0; nlinarith [sq_nonneg ‖x‖]
  exact ⟨P, hsurj, by simp [himg], hempty, by simp [hempty], by simp [hempty],
    fun hm ↦ by obtain ⟨xTilde, hs⟩ := (P.mscq_iff).mp hm; simpa [hempty] using hs.mem_feasibleSet⟩

end Papers.arxiv_2505_15369

end
