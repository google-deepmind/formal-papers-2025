module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Artstein-Avidan, Arnon Chor, Dan
   Florentin, "Isometries of the class of ball-bodies", arXiv:2503.02599v2,
   https://arxiv.org/abs/2503.02599v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Papers.arxiv_2503_02599.CutenessRigidity
public import Papers.arxiv_2503_02599.LensCharacterization

/-!
# Point Rigidity, Distance Representation, and Classification of Ball-Body Isometries

Completes the classification of bijective Hausdorff isometries on the class $\mathcal{S}_n$ of
ball-bodies in $\mathbb{R}^n$ from Artstein-Avidan, Chor, and Florentin, *Isometries of the class
of ball-bodies* (`arXiv:2503.02599`), proved under standard Lean axioms:

- Characterization of $\mathcal{S}_n$-cute pairs at Hausdorff distance $\delta(K_0, K_1) \ge 4$
  for $n \neq 1$ and $n \neq 2$ (`isSnCute_of_dist_ge_four_iff`).
- Unconditional point rigidity across every dimension $n \ge 0$ (`point_rigidity_equiv`,
  `point_rigidity`): under any bijective Hausdorff isometry $T : \mathcal{S}_n \to \mathcal{S}_n$,
  either all singletons map to singletons or all singletons map to Euclidean unit balls.
- Reconstruction of any ball-body $K \in \mathcal{S}_n$ from its Hausdorff distances to all points
  in $\mathbb{R}^n$ (`coe_eq_iInter_closedBall_dist_singleton`).
- Classification of all bijective Hausdorff isometries of $\mathcal{S}_n$ across every dimension
  $n \ge 0$ (`surjective_isometry_ballBody_equiv`, `surjective_isometry_ballBody`): every
  bijective Hausdorff isometry of $\mathcal{S}_n$ is induced by a Euclidean rigid motion composed
  with either the identity or $c$-duality $K \mapsto K^c$.
- Concrete three-dimensional joint non-vacuity witness
  (`nonvacuity_surjective_isometry_ballBody`).

## Main declarations

- `Papers.«arxiv-2503.02599».isSnCute_of_dist_ge_four_iff`: characterization of far
  $\mathcal{S}_n$-cute pairs for $n \neq 1$ and $n \neq 2$.
- `Papers.«arxiv-2503.02599».point_rigidity_equiv`,
  `Papers.«arxiv-2503.02599».point_rigidity`: unconditional point rigidity on $\mathcal{S}_n$.
- `Papers.«arxiv-2503.02599».coe_eq_iInter_closedBall_dist_singleton`: point-distance intersection
  representation $K = \bigcap_{x \in \mathbb{R}^n} (x + \delta(\{x\}, K) B_2^n)$.
- `Papers.«arxiv-2503.02599».surjective_isometry_ballBody_equiv`,
  `Papers.«arxiv-2503.02599».surjective_isometry_ballBody`: classification of bijective Hausdorff
  isometries of $\mathcal{S}_n$.
- `Papers.«arxiv-2503.02599».nonvacuity_surjective_isometry_ballBody`: joint non-vacuity witness
  in $\mathbb{R}^3$.

## Source correspondence

- `main.tex` (`arXiv:2503.02599`):
  - Proposition 7 (`\label{prop:cute-far-are-balls-and-points}`, lines 247–249 & 370–372):
    `isSnCute_of_dist_ge_four_iff`
  - Lemma 12 (`\label{lem:point_rigidity}`, lines 376–383):
    `point_rigidity_equiv`, `point_rigidity`
  - Lemma 13 (`\label{lem:representations}`, lines 387–404):
    `coe_eq_iInter_closedBall_dist_singleton`
  - Theorem 1 (`\label{thm:main}`, lines 175–177 & 408–417):
    `surjective_isometry_ballBody_equiv`, `surjective_isometry_ballBody`
-/

public section

open Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_02599

/-! ### Basic singleton, unit-ball, and translation helpers -/

private lemma dist_singleton {n : ℕ} (x y : Eucl n) :
    dist (BallBody.singleton x) (BallBody.singleton y) = dist x y := by
  change dist (BallBody.singleton x).1 (BallBody.singleton y).1 = dist x y
  rw [BallBody.val_singleton, BallBody.val_singleton]
  exact ConvexBody.isometry_singleton.dist_eq x y

private lemma singleton_injective {n : ℕ} :
    Function.Injective (BallBody.singleton (n := n)) :=
  (Isometry.of_dist_eq dist_singleton).injective

private lemma singleton_ne_translatedUnitBall {n : ℕ} (hn : 1 ≤ n) (x y : Eucl n) :
    BallBody.singleton x ≠ BallBody.translatedUnitBall y := by
  intro hEq
  let e₀ : Eucl n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hy_mem : y ∈ ((BallBody.translatedUnitBall y).1 : Set (Eucl n)) := by
    rw [BallBody.coe_translatedUnitBall]
    simp
  have hye_mem : y + e₀ ∈ ((BallBody.translatedUnitBall y).1 : Set (Eucl n)) := by
    rw [BallBody.coe_translatedUnitBall, Metric.mem_closedBall, dist_eq_norm,
      add_sub_cancel_left, he₀]
  rw [← hEq, BallBody.coe_singleton, mem_singleton_iff] at hy_mem hye_mem
  have he₀_zero : e₀ = 0 := by
    calc e₀ = (y + e₀) - y := by abel
      _ = x - x := by rw [hye_mem, hy_mem]
      _ = 0 := sub_self x
  simp [he₀_zero] at he₀

private lemma rigidMotionImage_singleton {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (x : Eucl n) :
    (BallBody.singleton x).rigidMotionImage g = BallBody.singleton (g x) := by
  ext y
  simp

private lemma isSnCute_translate_iff {n : ℕ} (c : Eucl n) {K₀ K₁ : BallBody n} :
    IsSnCute (K₀.translate c) (K₁.translate c) ↔ IsSnCute K₀ K₁ := by
  rw [BallBody.translate_def, BallBody.translate_def]
  exact isSnCute_rigidMotionImage_iff (AffineIsometryEquiv.vaddConst ℝ c)

/-! ### Characterization of far cute pairs (`prop:cute-far-are-balls-and-points`) -/

/-- For $n \neq 1$ and $n \neq 2$, two ball-bodies $K_0, K_1 \in \mathcal{S}_n$ at Hausdorff
distance $\delta(K_0, K_1) \ge 4$ form an $\mathcal{S}_n$-cute pair if and only if either both are
singletons or both are closed Euclidean unit balls. -/
theorem isSnCute_of_dist_ge_four_iff {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2)
    {K₀ K₁ : BallBody n} (hd : 4 ≤ dist K₀ K₁) :
    IsSnCute K₀ K₁ ↔
      (∃ x y : Eucl n, K₀ = BallBody.singleton x ∧ K₁ = BallBody.singleton y) ∨
      (∃ x y : Eucl n,
        K₀ = BallBody.translatedUnitBall x ∧ K₁ = BallBody.translatedUnitBall y) := by
  refine ⟨fun hcute ↦ ?_, ?_⟩
  · have hM : IsLens (BallBody.avg K₀ K₁).1 := hcute.isLens_avg_of_dist_ge_four hd
    obtain ⟨z, hz₀, hz₁⟩ := exists_translate_eq_of_avg_isLens hn1 hM
    obtain ⟨x, c, hx, havg_eq⟩ := hM.exists_eq_translate_symmLens
    have hK₀ : K₀ = ((symmLens x hx).translate z).translate c := by
      rw [hz₀, havg_eq, BallBody.translate_translate, BallBody.translate_translate, add_comm]
    have hK₁ : K₁ = ((symmLens x hx).translate (-z)).translate c := by
      rw [hz₁, havg_eq, BallBody.translate_translate, BallBody.translate_translate, add_comm]
    have hcute_symm :
        IsSnCute ((symmLens x hx).translate z) ((symmLens x hx).translate (-z)) := by
      have hcute' := hcute
      rw [hK₀, hK₁, isSnCute_translate_iff] at hcute'
      exact hcute'
    have hdist_eq : dist K₀ K₁ = 2 * ‖z‖ := by
      rw [hK₀, hK₁, BallBody.translate_translate, BallBody.translate_translate,
        BallBody.dist_translate_self, dist_eq_norm,
        show (z + c) - (-z + c) = (2 : ℝ) • z by module, norm_smul]
      norm_num
    have hz_gt : 1 < ‖z‖ := by linarith
    rcases (isSnCute_symmLens_translate_iff hn1 hn2 hx hz_gt).mp hcute_symm with rfl | hx1
    · right
      refine ⟨z + c, -z + c, ?_, ?_⟩
      · rw [hK₀, symmLens_zero, BallBody.translatedUnitBall_translate,
          BallBody.translatedUnitBall_translate, zero_add]
      · rw [hK₁, symmLens_zero, BallBody.translatedUnitBall_translate,
          BallBody.translatedUnitBall_translate, zero_add]
    · left
      have hL : symmLens x hx = BallBody.singleton 0 := symmLens_of_norm_eq_one hx1
      refine ⟨z + c, -z + c, ?_, ?_⟩
      · rw [hK₀, hL, BallBody.singleton_translate, BallBody.singleton_translate, zero_add]
      · rw [hK₁, hL, BallBody.singleton_translate, BallBody.singleton_translate, zero_add]
  · rintro (⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩)
    · exact isSnCute_singleton x y
    · exact isSnCute_translatedUnitBall x y

/-! ### One-dimensional metric parameterization and extremality on `BallBody 1` -/

private noncomputable def uPos1 : Eucl 1 := EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def uNeg1 : Eucl 1 := -uPos1

private lemma norm_uPos1 : ‖uPos1‖ = 1 := by
  simp [uPos1]

private lemma norm_uNeg1 : ‖uNeg1‖ = 1 := by
  simp [uNeg1, norm_uPos1]

private lemma eq_smul_uPos1 (v : Eucl 1) : v = (v.ofLp 0) • uPos1 := by
  ext i
  fin_cases i
  simp [uPos1]

private lemma eq_uPos1_or_uNeg1_of_norm_eq_one {v : Eucl 1} (hv : ‖v‖ = 1) :
    v = uPos1 ∨ v = uNeg1 := by
  have hv_norm : |v.ofLp 0| = 1 := by
    have h := congr_arg norm (eq_smul_uPos1 v)
    rwa [hv, norm_smul, Real.norm_eq_abs, norm_uPos1, mul_one, eq_comm] at h
  rcases eq_or_eq_neg_of_abs_eq hv_norm with h1 | h1
  · left
    rw [eq_smul_uPos1 v, h1, one_smul]
  · right
    rw [eq_smul_uPos1 v, h1, neg_one_smul, uNeg1]

private lemma eq_of_innerSupportFun_uPos1_uNeg1 {A B : BallBody 1}
    (hpos : A.1.innerSupportFun uPos1 = B.1.innerSupportFun uPos1)
    (hneg : A.1.innerSupportFun uNeg1 = B.1.innerSupportFun uNeg1) :
    A = B := by
  apply Subtype.ext
  rw [ConvexBody.eq_iff_supportFun_eq]
  ext f
  by_cases hf : f = 0
  · simp [hf]
  · have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
    set u : Eucl 1 := ‖f‖⁻¹ • ((InnerProductSpace.toDual ℝ (Eucl 1)).symm f)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm.le),
        LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hfnorm.ne']
    have hf_eq : f = ‖f‖ • InnerProductSpace.toDual ℝ (Eucl 1) u := by
      rw [← (InnerProductSpace.toDual ℝ (Eucl 1)).apply_symm_apply f]
      change InnerProductSpace.toDual ℝ (Eucl 1)
        ((InnerProductSpace.toDual ℝ (Eucl 1)).symm f) = _
      simp [u, smul_smul, mul_inv_cancel₀ hfnorm.ne']
    rw [hf_eq, A.1.supportFun_smul_of_nonneg _ hfnorm.le,
      B.1.supportFun_smul_of_nonneg _ hfnorm.le,
      ← A.1.innerSupportFun_eq_supportFun_toDual,
      ← B.1.innerSupportFun_eq_supportFun_toDual]
    rcases eq_uPos1_or_uNeg1_of_norm_eq_one hu with hu_eq | hu_eq
    · rw [hu_eq, hpos]
    · rw [hu_eq, hneg]

private noncomputable def center1 (K : BallBody 1) : ℝ :=
  (1 / 2 : ℝ) * (K.1.innerSupportFun uPos1 - K.1.innerSupportFun uNeg1)

private noncomputable def radius1 (K : BallBody 1) : ℝ :=
  (1 / 2 : ℝ) * (K.1.innerSupportFun uPos1 + K.1.innerSupportFun uNeg1)

private lemma innerSupportFun_uPos1_eq (K : BallBody 1) :
    K.1.innerSupportFun uPos1 = center1 K + radius1 K := by
  simp only [center1, radius1]
  ring

private lemma innerSupportFun_uNeg1_eq (K : BallBody 1) :
    K.1.innerSupportFun uNeg1 = -center1 K + radius1 K := by
  simp only [center1, radius1]
  ring

private lemma eq_of_center1_eq_of_radius1_eq {A B : BallBody 1}
    (hc : center1 A = center1 B) (hr : radius1 A = radius1 B) :
    A = B := by
  refine eq_of_innerSupportFun_uPos1_uNeg1 ?_ ?_
  · rw [innerSupportFun_uPos1_eq, innerSupportFun_uPos1_eq, hc, hr]
  · rw [innerSupportFun_uNeg1_eq, innerSupportFun_uNeg1_eq, hc, hr]

private lemma radius1_nonneg (K : BallBody 1) : 0 ≤ radius1 K := by
  obtain ⟨x, hx⟩ := K.1.nonempty
  have h1 := K.1.inner_le_innerSupportFun uPos1 hx
  have h2 := K.1.inner_le_innerSupportFun uNeg1 hx
  have hsum : inner ℝ x uPos1 + inner ℝ x uNeg1 = 0 := by
    simp [uNeg1, inner_neg_right]
  simp only [radius1]
  linarith

private lemma radius1_cDual (K : BallBody 1) : radius1 K.cDual = 1 - radius1 K := by
  have hp : K.cDual.1.innerSupportFun uPos1 = 1 - K.1.innerSupportFun uNeg1 := by
    rw [K.innerSupportFun_cDual norm_uPos1]
    rfl
  have hn : K.cDual.1.innerSupportFun uNeg1 = 1 - K.1.innerSupportFun uPos1 := by
    rw [K.innerSupportFun_cDual norm_uNeg1]
    simp [uNeg1]
  simp only [radius1, hp, hn]
  ring

private lemma radius1_le_one (K : BallBody 1) : radius1 K ≤ 1 := by
  have h := radius1_nonneg K.cDual
  linarith [radius1_cDual K]

private lemma max_abs_add_sub (X Y : ℝ) : max |X + Y| |-X + Y| = |X| + |Y| := by
  refine le_antisymm ?_ ?_
  · refine max_le (abs_add_le X Y) ?_
    calc |-X + Y| ≤ |-X| + |Y| := abs_add_le (-X) Y
      _ = |X| + |Y| := by rw [abs_neg]
  · rcases le_or_gt 0 X with hX | hX <;> rcases le_or_gt 0 Y with hY | hY
    · calc |X| + |Y| = X + Y := by rw [abs_of_nonneg hX, abs_of_nonneg hY]
        _ ≤ |X + Y| := le_abs_self _
        _ ≤ max |X + Y| |-X + Y| := le_max_left _ _
    · calc |X| + |Y| = -(-X + Y) := by rw [abs_of_nonneg hX, abs_of_neg hY]; ring
        _ ≤ |-X + Y| := neg_le_abs _
        _ ≤ max |X + Y| |-X + Y| := le_max_right _ _
    · calc |X| + |Y| = -X + Y := by rw [abs_of_neg hX, abs_of_nonneg hY]
        _ ≤ |-X + Y| := le_abs_self _
        _ ≤ max |X + Y| |-X + Y| := le_max_right _ _
    · calc |X| + |Y| = -(X + Y) := by rw [abs_of_neg hX, abs_of_neg hY]; ring
        _ ≤ |X + Y| := neg_le_abs _
        _ ≤ max |X + Y| |-X + Y| := le_max_left _ _

private lemma dist_ballBody1_eq (A B : BallBody 1) :
    dist A B = |center1 A - center1 B| + |radius1 A - radius1 B| := by
  set dPos : ℝ := |A.1.innerSupportFun uPos1 - B.1.innerSupportFun uPos1|
  set dNeg : ℝ := |A.1.innerSupportFun uNeg1 - B.1.innerSupportFun uNeg1|
  have hsup : dist A B = max dPos dNeg := by
    change dist A.1 B.1 = max dPos dNeg
    rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
    have hbdd : BddAbove ((fun ψ : StrongDual ℝ (Eucl 1) ↦
        |A.1.supportFun ψ - B.1.supportFun ψ|) '' Metric.closedBall 0 1) := by
      refine ⟨sSup ((‖·‖) '' (A.1 : Set (Eucl 1))) +
        sSup ((‖·‖) '' (B.1 : Set (Eucl 1))), ?_⟩
      rintro _ ⟨ψ, hψ, rfl⟩
      have hψ1 : ‖ψ‖ ≤ 1 := by simpa using hψ
      have hbdA := A.1.abs_supportFun_sub_le ψ 0
      have hbdB := B.1.abs_supportFun_sub_le ψ 0
      simp only [ConvexBody.supportFun_zero_right, sub_zero] at hbdA hbdB
      have hA1 : |A.1.supportFun ψ| ≤ sSup ((‖·‖) '' (A.1 : Set (Eucl 1))) :=
        hbdA.trans (mul_le_of_le_one_right A.1.sSup_norm_image_nonneg hψ1)
      have hB1 : |B.1.supportFun ψ| ≤ sSup ((‖·‖) '' (B.1 : Set (Eucl 1))) :=
        hbdB.trans (mul_le_of_le_one_right B.1.sSup_norm_image_nonneg hψ1)
      exact (abs_sub _ _).trans (add_le_add hA1 hB1)
    refine le_antisymm ?_ ?_
    · refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : ‖f‖ ≤ 1 := by simpa using hf
      by_cases hf0 : f = 0
      · simp [hf0, dPos]
      · have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf0
        set u : Eucl 1 := ‖f‖⁻¹ • ((InnerProductSpace.toDual ℝ (Eucl 1)).symm f)
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm.le),
            LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hfnorm.ne']
        have hf_eq : f = ‖f‖ • InnerProductSpace.toDual ℝ (Eucl 1) u := by
          rw [← (InnerProductSpace.toDual ℝ (Eucl 1)).apply_symm_apply f]
          change InnerProductSpace.toDual ℝ (Eucl 1)
            ((InnerProductSpace.toDual ℝ (Eucl 1)).symm f) = _
          simp [u, smul_smul, mul_inv_cancel₀ hfnorm.ne']
        dsimp only
        rw [hf_eq, A.1.supportFun_smul_of_nonneg _ hfnorm.le,
          B.1.supportFun_smul_of_nonneg _ hfnorm.le,
          ← A.1.innerSupportFun_eq_supportFun_toDual,
          ← B.1.innerSupportFun_eq_supportFun_toDual,
          ← mul_sub, abs_mul, abs_of_nonneg hfnorm.le]
        have hu_le : |A.1.innerSupportFun u - B.1.innerSupportFun u| ≤ max dPos dNeg := by
          rcases eq_uPos1_or_uNeg1_of_norm_eq_one hu with hu_eq | hu_eq
          · rw [hu_eq]; exact le_max_left dPos dNeg
          · rw [hu_eq]; exact le_max_right dPos dNeg
        exact (mul_le_of_le_one_left (abs_nonneg _) hf1).trans hu_le
    · refine max_le ?_ ?_
      · let gPos : StrongDual ℝ (Eucl 1) := InnerProductSpace.toDual ℝ (Eucl 1) uPos1
        have hgPos : gPos ∈ Metric.closedBall (0 : StrongDual ℝ (Eucl 1)) 1 := by
          simp [gPos, norm_uPos1]
        have hval : |A.1.supportFun gPos - B.1.supportFun gPos| = dPos := by
          simp [gPos, dPos, ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
        exact hval ▸ le_csSup hbdd ⟨gPos, hgPos, rfl⟩
      · let gNeg : StrongDual ℝ (Eucl 1) := InnerProductSpace.toDual ℝ (Eucl 1) uNeg1
        have hgNeg : gNeg ∈ Metric.closedBall (0 : StrongDual ℝ (Eucl 1)) 1 := by
          simp [gNeg, norm_uNeg1]
        have hval : |A.1.supportFun gNeg - B.1.supportFun gNeg| = dNeg := by
          simp [gNeg, dNeg, ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
        exact hval ▸ le_csSup hbdd ⟨gNeg, hgNeg, rfl⟩
  have hd_pos : dPos = |(center1 A - center1 B) + (radius1 A - radius1 B)| := by
    simp only [dPos, innerSupportFun_uPos1_eq]
    congr 1
    ring
  have hd_neg : dNeg = |-(center1 A - center1 B) + (radius1 A - radius1 B)| := by
    simp only [dNeg, innerSupportFun_uNeg1_eq]
    congr 1
    ring
  rw [hsup, hd_pos, hd_neg, max_abs_add_sub]

private noncomputable def mkBallBody1 (c r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : BallBody 1 :=
  (symmLens ((1 - r) • uPos1) (by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr1), norm_uPos1, mul_one]
    linarith)).translate (c • uPos1)

private lemma innerSupportFun_mkBallBody1_uPos1 (c r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (mkBallBody1 c r hr0 hr1).1.innerSupportFun uPos1 = c + r := by
  have hz : ‖(1 - r) • uPos1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr1), norm_uPos1, mul_one]
    linarith
  set L : BallBody 1 := symmLens ((1 - r) • uPos1) hz
  have hL_pos : L.1.innerSupportFun uPos1 = r := by
    refine le_antisymm ?_ ?_
    · refine L.1.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
      have hy_set : y ∈ ((L.1 : ConvexBody (Eucl 1)) : Set (Eucl 1)) := hy
      rw [coe_symmLens, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall,
        dist_eq_norm, dist_eq_norm, sub_neg_eq_add] at hy_set
      have hcs : inner ℝ (y + (1 - r) • uPos1) uPos1 ≤ 1 := by
        calc inner ℝ (y + (1 - r) • uPos1) uPos1
          _ ≤ ‖y + (1 - r) • uPos1‖ * ‖uPos1‖ := real_inner_le_norm _ _
          _ = ‖y + (1 - r) • uPos1‖ := by rw [norm_uPos1, mul_one]
          _ ≤ 1 := hy_set.2
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_uPos1, one_pow, mul_one] at hcs
      linarith
    · have hr_mem : r • uPos1 ∈ L.1 := by
        change r • uPos1 ∈ ((L.1 : ConvexBody (Eucl 1)) : Set (Eucl 1))
        rw [coe_symmLens, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall,
          dist_eq_norm, dist_eq_norm, sub_neg_eq_add,
          show r • uPos1 - (1 - r) • uPos1 = (2 * r - 1) • uPos1 by module,
          show r • uPos1 + (1 - r) • uPos1 = (1 : ℝ) • uPos1 by module,
          norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_uPos1, mul_one, mul_one]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num⟩
      have heval : inner ℝ (r • uPos1) uPos1 = r := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_uPos1,
          one_pow, mul_one]
      exact heval ▸ L.1.inner_le_innerSupportFun uPos1 hr_mem
  change (L.translate (c • uPos1)).1.innerSupportFun uPos1 = c + r
  rw [BallBody.innerSupportFun_translate, hL_pos, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, norm_uPos1, one_pow, mul_one, add_comm]

private lemma innerSupportFun_mkBallBody1_uNeg1 (c r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (mkBallBody1 c r hr0 hr1).1.innerSupportFun uNeg1 = -c + r := by
  have hz : ‖(1 - r) • uPos1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr1), norm_uPos1, mul_one]
    linarith
  set L : BallBody 1 := symmLens ((1 - r) • uPos1) hz
  have hL_pos : L.1.innerSupportFun uPos1 = r := by
    have h0 := innerSupportFun_mkBallBody1_uPos1 0 r hr0 hr1
    simpa [mkBallBody1, L] using h0
  have hL_neg : L.1.innerSupportFun uNeg1 = r := by
    rw [uNeg1, ← L.innerSupportFun_neg, neg_symmLens, hL_pos]
  change (L.translate (c • uPos1)).1.innerSupportFun uNeg1 = -c + r
  rw [BallBody.innerSupportFun_translate, hL_neg, uNeg1, inner_smul_left, inner_neg_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_uPos1, one_pow]
  ring

private lemma center1_mkBallBody1 (c r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    center1 (mkBallBody1 c r hr0 hr1) = c := by
  simp only [center1, innerSupportFun_mkBallBody1_uPos1, innerSupportFun_mkBallBody1_uNeg1]
  ring

private lemma radius1_mkBallBody1 (c r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    radius1 (mkBallBody1 c r hr0 hr1) = r := by
  simp only [radius1, innerSupportFun_mkBallBody1_uPos1, innerSupportFun_mkBallBody1_uNeg1]
  ring

private lemma innerSupportFun_singleton (x u : Eucl 1) :
    (BallBody.singleton x).1.innerSupportFun u = inner ℝ x u := by
  rw [BallBody.val_singleton, ConvexBody.innerSupportFun_def, ConvexBody.coe_singleton,
    image_singleton, csSup_singleton]

private lemma center1_singleton (x : Eucl 1) :
    center1 (BallBody.singleton x) = inner ℝ x uPos1 := by
  simp only [center1, innerSupportFun_singleton, uNeg1, inner_neg_right]
  ring

private lemma radius1_singleton (x : Eucl 1) :
    radius1 (BallBody.singleton x) = 0 := by
  simp only [radius1, innerSupportFun_singleton, uNeg1, inner_neg_right]
  ring

private lemma eq_singleton_of_radius1_eq_zero {K : BallBody 1} (hr : radius1 K = 0) :
    ∃ y : Eucl 1, K = BallBody.singleton y := by
  refine ⟨center1 K • uPos1, eq_of_center1_eq_of_radius1_eq ?_ ?_⟩
  · rw [center1_singleton, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      norm_uPos1, one_pow, mul_one]
  · rw [hr, radius1_singleton]

private lemma eq_translatedUnitBall_of_radius1_eq_one {K : BallBody 1} (hr : radius1 K = 1) :
    ∃ y : Eucl 1, K = BallBody.translatedUnitBall y := by
  have hr_dual : radius1 K.cDual = 0 := by
    rw [radius1_cDual, hr, sub_self]
  obtain ⟨y, hy⟩ := eq_singleton_of_radius1_eq_zero hr_dual
  refine ⟨y, ?_⟩
  rw [← K.cDual_cDual, hy, BallBody.cDual_singleton]

private lemma exists_four_equidistant_of_interior1 {K : BallBody 1}
    (hr0 : 0 < radius1 K) (hr1 : radius1 K < 1) :
    ∃ (ε : ℝ) (P : Fin 4 → BallBody 1),
      0 < ε ∧ (∀ i, dist K (P i) = ε) ∧ (∀ i j, i ≠ j → dist (P i) (P j) = 2 * ε) := by
  set c : ℝ := center1 K
  set r : ℝ := radius1 K
  set ε : ℝ := min r (1 - r)
  have hε_pos : 0 < ε := lt_min hr0 (sub_pos.mpr hr1)
  have hε_le_r : ε ≤ r := min_le_left _ _
  have hε_le_1r : ε ≤ 1 - r := min_le_right _ _
  have hr0_le : 0 ≤ r := hr0.le
  have hr1_le : r ≤ 1 := hr1.le
  have hadd0 : 0 ≤ r + ε := by linarith
  have hadd1 : r + ε ≤ 1 := by linarith
  have hsub0 : 0 ≤ r - ε := by linarith
  have hsub1 : r - ε ≤ 1 := by linarith
  let P : Fin 4 → BallBody 1
    | ⟨0, _⟩ => mkBallBody1 (c + ε) r hr0_le hr1_le
    | ⟨1, _⟩ => mkBallBody1 (c - ε) r hr0_le hr1_le
    | ⟨2, _⟩ => mkBallBody1 c (r + ε) hadd0 hadd1
    | ⟨3, _⟩ => mkBallBody1 c (r - ε) hsub0 hsub1
  refine ⟨ε, P, hε_pos, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp only [P, dist_ballBody1_eq, center1_mkBallBody1, radius1_mkBallBody1, c, r]
    · rw [show c - (c + ε) = -ε by ring, sub_self, abs_neg, abs_of_pos hε_pos, abs_zero, add_zero]
    · rw [show c - (c - ε) = ε by ring, sub_self, abs_of_pos hε_pos, abs_zero, add_zero]
    · rw [sub_self, show r - (r + ε) = -ε by ring, abs_zero, abs_neg, abs_of_pos hε_pos, zero_add]
    · rw [sub_self, show r - (r - ε) = ε by ring, abs_zero, abs_of_pos hε_pos, zero_add]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try contradiction) <;>
      simp only [P, dist_ballBody1_eq, center1_mkBallBody1, radius1_mkBallBody1]
    · rw [show c + ε - (c - ε) = 2 * ε by ring, sub_self, abs_of_pos (by linarith), abs_zero,
        add_zero]
    · rw [show c + ε - c = ε by ring, show r - (r + ε) = -ε by ring, abs_neg,
        abs_of_pos hε_pos]
      ring
    · rw [show c + ε - c = ε by ring, show r - (r - ε) = ε by ring, abs_of_pos hε_pos]
      ring
    · rw [show c - ε - (c + ε) = -(2 * ε) by ring, sub_self, abs_neg, abs_of_pos (by linarith),
        abs_zero, add_zero]
    · rw [show c - ε - c = -ε by ring, show r - (r + ε) = -ε by ring, abs_neg,
        abs_of_pos hε_pos]
      ring
    · rw [show c - ε - c = -ε by ring, show r - (r - ε) = ε by ring, abs_neg,
        abs_of_pos hε_pos]
      ring
    · rw [show c - (c + ε) = -ε by ring, show r + ε - r = ε by ring, abs_neg,
        abs_of_pos hε_pos]
      ring
    · rw [show c - (c - ε) = ε by ring, show r + ε - r = ε by ring, abs_of_pos hε_pos]
      ring
    · rw [sub_self, show r + ε - (r - ε) = 2 * ε by ring, abs_zero, abs_of_pos (by linarith),
        zero_add]
    · rw [show c - (c + ε) = -ε by ring, show r - ε - r = -ε by ring, abs_neg,
        abs_of_pos hε_pos]
      ring
    · rw [show c - (c - ε) = ε by ring, show r - ε - r = -ε by ring, abs_neg,
        abs_of_pos hε_pos]
      ring
    · rw [sub_self, show r - ε - (r + ε) = -(2 * ε) by ring, abs_zero, abs_neg,
        abs_of_pos (by linarith), zero_add]

private lemma not_exists_four_equidistant_of_radius1_eq_zero {B : BallBody 1}
    (hB : radius1 B = 0) {ε : ℝ} (hε : 0 < ε) (Q : Fin 4 → BallBody 1)
    (hdB : ∀ i, dist B (Q i) = ε) (hdQ : ∀ i j, i ≠ j → dist (Q i) (Q j) = 2 * ε) :
    False := by
  let x : Fin 4 → ℝ := fun i ↦ center1 (Q i) - center1 B
  let s : Fin 4 → ℝ := fun i ↦ radius1 (Q i)
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ radius1_nonneg (Q i)
  have hx_eq : ∀ i, |x i| + s i = ε := by
    intro i
    have hd := hdB i
    rw [dist_ballBody1_eq, hB, zero_sub, abs_neg, abs_of_nonneg (hs_nonneg i),
      abs_sub_comm] at hd
    exact hd
  have hpair_eq : ∀ i j, i ≠ j → |x i - x j| + |s i - s j| = 2 * ε := by
    intro i j hij
    have hd := hdQ i j hij
    rw [dist_ballBody1_eq] at hd
    have hcx : center1 (Q i) - center1 (Q j) = x i - x j := by simp only [x]; ring
    rwa [hcx] at hd
  have htwo_neg : ∀ {i j : Fin 4}, i ≠ j → x i < 0 → x j < 0 → False := by
    intro i j hij hxi hxj
    have hsi : s i = ε + x i := by
      have h := hx_eq i
      rw [abs_of_neg hxi] at h
      linarith
    have hsj : s j = ε + x j := by
      have h := hx_eq j
      rw [abs_of_neg hxj] at h
      linarith
    have hxi_ge : -ε ≤ x i := by linarith [hs_nonneg i]
    have hxj_ge : -ε ≤ x j := by linarith [hs_nonneg j]
    have hdiff_s : |s i - s j| = |x i - x j| := by
      rw [hsi, hsj, show ε + x i - (ε + x j) = x i - x j by ring]
    have hp := hpair_eq i j hij
    rw [hdiff_s] at hp
    have habs_lt : |x i - x j| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hnonneg_pair : ∀ {i j : Fin 4}, i ≠ j → 0 ≤ x i → 0 ≤ x j →
      (x i = 0 ∧ x j = ε) ∨ (x i = ε ∧ x j = 0) := by
    intro i j hij hxi hxj
    have hsi : s i = ε - x i := by
      have h := hx_eq i
      rw [abs_of_nonneg hxi] at h
      linarith
    have hsj : s j = ε - x j := by
      have h := hx_eq j
      rw [abs_of_nonneg hxj] at h
      linarith
    have hxi_le : x i ≤ ε := by linarith [hs_nonneg i]
    have hxj_le : x j ≤ ε := by linarith [hs_nonneg j]
    have hdiff_s : |s i - s j| = |x i - x j| := by
      rw [hsi, hsj, show ε - x i - (ε - x j) = -(x i - x j) by ring, abs_neg]
    have hp := hpair_eq i j hij
    rw [hdiff_s] at hp
    have habs : |x i - x j| = ε := by linarith
    rcases eq_or_eq_neg_of_abs_eq habs with hd | hd
    · right
      exact ⟨by linarith, by linarith⟩
    · left
      exact ⟨by linarith, by linarith⟩
  have hthree_nonneg : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      0 ≤ x i → 0 ≤ x j → 0 ≤ x k → False := by
    intro i j k hij hik hjk hxi hxj hxk
    rcases hnonneg_pair hij hxi hxj with ⟨hi0, hjε⟩ | ⟨hiε, hj0⟩ <;>
      rcases hnonneg_pair hik hxi hxk with ⟨_, hkε⟩ | ⟨_, hk0⟩ <;>
      rcases hnonneg_pair hjk hxj hxk with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith
  rcases lt_or_ge (x 0) 0 with h0 | h0 <;>
    rcases lt_or_ge (x 1) 0 with h1 | h1 <;>
    rcases lt_or_ge (x 2) 0 with h2 | h2 <;>
    rcases lt_or_ge (x 3) 0 with h3 | h3
  · exact htwo_neg (by decide : (0 : Fin 4) ≠ 1) h0 h1
  · exact htwo_neg (by decide : (0 : Fin 4) ≠ 1) h0 h1
  · exact htwo_neg (by decide : (0 : Fin 4) ≠ 1) h0 h1
  · exact htwo_neg (by decide : (0 : Fin 4) ≠ 1) h0 h1
  · exact htwo_neg (by decide : (0 : Fin 4) ≠ 2) h0 h2
  · exact htwo_neg (by decide : (0 : Fin 4) ≠ 2) h0 h2
  · exact htwo_neg (by decide : (0 : Fin 4) ≠ 3) h0 h3
  · exact hthree_nonneg (by decide) (by decide) (by decide) h1 h2 h3
  · exact htwo_neg (by decide : (1 : Fin 4) ≠ 2) h1 h2
  · exact htwo_neg (by decide : (1 : Fin 4) ≠ 2) h1 h2
  · exact htwo_neg (by decide : (1 : Fin 4) ≠ 3) h1 h3
  · exact hthree_nonneg (by decide) (by decide) (by decide) h0 h2 h3
  · exact htwo_neg (by decide : (2 : Fin 4) ≠ 3) h2 h3
  · exact hthree_nonneg (by decide) (by decide) (by decide) h0 h1 h3
  · exact hthree_nonneg (by decide) (by decide) (by decide) h0 h1 h2
  · exact hthree_nonneg (by decide) (by decide) (by decide) h0 h1 h2

private lemma radius1_image_singleton_eq_zero_or_one (T : BallBody 1 ≃ᵢ BallBody 1)
    (x : Eucl 1) :
    radius1 (T (BallBody.singleton x)) = 0 ∨ radius1 (T (BallBody.singleton x)) = 1 := by
  by_contra! hne
  obtain ⟨hne0, hne1⟩ := hne
  have hr0 : 0 < radius1 (T (BallBody.singleton x)) :=
    lt_of_le_of_ne (radius1_nonneg _) hne0.symm
  have hr1 : radius1 (T (BallBody.singleton x)) < 1 :=
    lt_of_le_of_ne (radius1_le_one _) hne1
  obtain ⟨ε, P, hε, hdK, hdP⟩ := exists_four_equidistant_of_interior1 hr0 hr1
  let Q : Fin 4 → BallBody 1 := fun i ↦ T.symm (P i)
  refine not_exists_four_equidistant_of_radius1_eq_zero (radius1_singleton x) hε Q ?_ ?_
  · intro i
    rw [← T.symm_apply_apply (BallBody.singleton x), T.symm.dist_eq]
    exact hdK i
  · intro i j hij
    rw [T.symm.dist_eq]
    exact hdP i j hij

private lemma maps_singletons_of_radius1_zero_eucl1 (T : BallBody 1 ≃ᵢ BallBody 1)
    (h0 : radius1 (T (BallBody.singleton 0)) = 0) :
    ∀ x : Eucl 1, ∃ y : Eucl 1, T (BallBody.singleton x) = BallBody.singleton y := by
  have hstep : ∀ p q : Eucl 1, dist p q ≤ 1 / 2 →
      radius1 (T (BallBody.singleton p)) = 0 →
      radius1 (T (BallBody.singleton q)) = 0 := by
    intro p q hpq hp0
    rcases radius1_image_singleton_eq_zero_or_one T q with hq0 | hq1
    · exact hq0
    · exfalso
      have hd : dist (T (BallBody.singleton p)) (T (BallBody.singleton q)) = dist p q := by
        rw [T.dist_eq, dist_singleton]
      rw [dist_ballBody1_eq, hp0, hq1] at hd
      have hge1 : 1 ≤ |center1 (T (BallBody.singleton p)) -
          center1 (T (BallBody.singleton q))| + |(0 : ℝ) - 1| := by
        have habs0 : 0 ≤ |center1 (T (BallBody.singleton p)) -
            center1 (T (BallBody.singleton q))| := abs_nonneg _
        have habs1 : |(0 : ℝ) - 1| = 1 := by norm_num
        linarith
      linarith
  intro x
  let N : ℕ := Nat.ceil (2 * ‖x‖) + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hstep_norm : ‖((N : ℝ)⁻¹) • x‖ ≤ 1 / 2 := by
    have hle : 2 * ‖x‖ ≤ (N : ℝ) := by
      have hc : 2 * ‖x‖ ≤ (Nat.ceil (2 * ‖x‖) : ℝ) := Nat.le_ceil _
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    exact (inv_mul_le_iff₀ hN_pos).mpr (by linarith)
  let γ : ℕ → Eucl 1 := fun k ↦ ((k : ℝ) * (N : ℝ)⁻¹) • x
  have hγ : ∀ k : ℕ, radius1 (T (BallBody.singleton (γ k))) = 0 := by
    intro k
    induction k with
    | zero =>
      have hγ0 : γ 0 = 0 := by simp [γ]
      rwa [hγ0]
    | succ k ih =>
      refine hstep (γ k) (γ (k + 1)) ?_ ih
      have hdiff : γ k - γ (k + 1) = -(((N : ℝ)⁻¹) • x) := by
        simp only [γ, Nat.cast_add, Nat.cast_one]
        module
      rw [dist_eq_norm, hdiff, norm_neg]
      exact hstep_norm
  have hγN : γ N = x := by
    simp [γ]
  have hx0 : radius1 (T (BallBody.singleton x)) = 0 := hγN ▸ hγ N
  exact eq_singleton_of_radius1_eq_zero hx0

private lemma point_rigidity_equiv_one (T : BallBody 1 ≃ᵢ BallBody 1) :
    (∀ x : Eucl 1, ∃ y : Eucl 1, T (BallBody.singleton x) = BallBody.singleton y) ∨
    (∀ x : Eucl 1, ∃ y : Eucl 1, T (BallBody.singleton x) = BallBody.translatedUnitBall y) := by
  rcases radius1_image_singleton_eq_zero_or_one T 0 with h0 | h1
  · exact Or.inl (maps_singletons_of_radius1_zero_eucl1 T h0)
  · right
    let T' : BallBody 1 ≃ᵢ BallBody 1 := T.trans (BallBody.cDualEquiv 1)
    have h0' : radius1 (T' (BallBody.singleton 0)) = 0 := by
      simp only [T', IsometryEquiv.trans_apply, BallBody.cDualEquiv_apply,
        radius1_cDual, h1, sub_self]
    intro x
    obtain ⟨y, hy⟩ := maps_singletons_of_radius1_zero_eucl1 T' h0' x
    simp only [T', IsometryEquiv.trans_apply, BallBody.cDualEquiv_apply] at hy
    refine ⟨y, ?_⟩
    rw [← (T (BallBody.singleton x)).cDual_cDual, hy, BallBody.cDual_singleton]

/-! ### Planar and high-dimensional point rigidity (`lem:point_rigidity`) -/

private lemma singleton_image_singleton_or_ball_two (T : BallBody 2 ≃ᵢ BallBody 2) (p : Eucl 2) :
    (∃ y : Eucl 2, T (BallBody.singleton p) = BallBody.singleton y) ∨
    (∃ y : Eucl 2, T (BallBody.singleton p) = BallBody.translatedUnitBall y) := by
  classical
  by_contra! hnot
  obtain ⟨hno_sing, hno_ball⟩ := hnot
  have hn1 : (2 : ℕ) ≠ 1 := by decide
  let e₀ : Eucl 2 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let q₀ : Eucl 2 := p + (4 : ℝ) • e₀
  have hd_pq₀ : dist p q₀ = 4 := by
    rw [dist_eq_norm, show p - q₀ = -((4 : ℝ) • e₀) by simp only [q₀]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, he₀, mul_one]
    norm_num
  have hcute_q₀ : IsSnCute (T (BallBody.singleton p)) (T (BallBody.singleton q₀)) :=
    (isSnCute_singleton p q₀).map_isometryEquiv T
  have hdist_T_q₀ : 4 ≤ dist (T (BallBody.singleton p)) (T (BallBody.singleton q₀)) := by
    rw [T.dist_eq, dist_singleton, hd_pq₀]
  have hM₀_lens :
      IsLens (BallBody.avg (T (BallBody.singleton p)) (T (BallBody.singleton q₀))).1 :=
    hcute_q₀.isLens_avg_of_dist_ge_four hdist_T_q₀
  obtain ⟨z₀, hz₀_p, _⟩ := exists_translate_eq_of_avg_isLens hn1 hM₀_lens
  obtain ⟨x, c_avg, hx, havg₀_eq⟩ := hM₀_lens.exists_eq_translate_symmLens
  set c₀ : Eucl 2 := c_avg + z₀
  have hTp_eq : T (BallBody.singleton p) = (symmLens x hx).translate c₀ := by
    rw [hz₀_p, havg₀_eq, BallBody.translate_translate]
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [symmLens_zero, BallBody.translatedUnitBall_translate, zero_add] at hTp_eq
    exact hno_ball c₀ hTp_eq
  have hx_ne1 : ‖x‖ ≠ 1 := by
    intro hx1
    have hL : symmLens x hx = BallBody.singleton 0 := symmLens_of_norm_eq_one hx1
    rw [hL, BallBody.singleton_translate, zero_add] at hTp_eq
    exact hno_sing c₀ hTp_eq
  have hx1 : ‖x‖ < 1 := lt_of_le_of_ne hx hx_ne1
  set L : BallBody 2 := symmLens x hx1.le
  have hTp_L : T (BallBody.singleton p) = L.translate c₀ := hTp_eq
  have hex_tr : ∀ q : Eucl 2, dist p q = 4 →
      ∃ cq : Eucl 2, T (BallBody.singleton q) = L.translate cq := by
    intro q hq
    have hcute_q : IsSnCute (T (BallBody.singleton p)) (T (BallBody.singleton q)) :=
      (isSnCute_singleton p q).map_isometryEquiv T
    have hdist_Tq : 4 ≤ dist (T (BallBody.singleton p)) (T (BallBody.singleton q)) := by
      rw [T.dist_eq, dist_singleton, hq]
    set Mq : BallBody 2 := BallBody.avg (T (BallBody.singleton p)) (T (BallBody.singleton q))
    have hMq_lens : IsLens Mq.1 := hcute_q.isLens_avg_of_dist_ge_four hdist_Tq
    obtain ⟨zq, hzq_p, hzq_q⟩ := exists_translate_eq_of_avg_isLens hn1 hMq_lens
    change T (BallBody.singleton p) = Mq.translate zq at hzq_p
    change T (BallBody.singleton q) = Mq.translate (-zq) at hzq_q
    refine ⟨c₀ - (2 : ℝ) • zq, ?_⟩
    have hMq_eq : Mq = L.translate (c₀ - zq) := by
      have h1 := congr_arg (fun K : BallBody 2 ↦ K.translate (-zq)) (hTp_L.symm.trans hzq_p)
      rw [BallBody.translate_translate, BallBody.translate_translate, add_neg_cancel,
        BallBody.translate_zero, ← sub_eq_add_neg] at h1
      exact h1.symm
    rw [hzq_q, hMq_eq, BallBody.translate_translate]
    congr 1
    module
  let c : Eucl 2 → Eucl 2 := fun q ↦ if hq : dist p q = 4 then (hex_tr q hq).choose else c₀
  have hcp : c p = c₀ := by
    simp [c]
  have hcq_spec : ∀ q : Eucl 2, dist p q = 4 → T (BallBody.singleton q) = L.translate (c q) := by
    intro q hq
    have hc_eq : c q = (hex_tr q hq).choose := by simp [c, hq]
    rw [hc_eq]
    exact (hex_tr q hq).choose_spec
  have hdist_p : ∀ q : Eucl 2, dist p q = 4 → dist (c p) (c q) = 4 := by
    intro q hq
    rw [hcp, ← L.dist_translate_self, ← hTp_L, ← hcq_spec q hq, T.dist_eq, dist_singleton, hq]
  have hdist_pair : ∀ q₁ q₂ : Eucl 2, dist p q₁ = 4 → dist p q₂ = 4 →
      dist (c q₁) (c q₂) = dist q₁ q₂ := by
    intro q₁ q₂ hq₁ hq₂
    rw [← L.dist_translate_self, ← hcq_spec q₁ hq₁, ← hcq_spec q₂ hq₂, T.dist_eq, dist_singleton]
  obtain ⟨q, hq_dist, hcq_sub⟩ :=
    exists_dist_eq_parallel_of_circle_isometry_eucl_two p (by norm_num : (0 : ℝ) < 4) hx0 c
      hdist_p hdist_pair
  rw [hcp] at hcq_sub
  have hcq_eq : c q = c₀ + ((4 : ℝ) * ‖x‖⁻¹) • x :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hcq_sub)
  set w : Eucl 2 := ((-2 : ℝ) * ‖x‖⁻¹) • x
  set m : Eucl 2 := c₀ + ((2 : ℝ) * ‖x‖⁻¹) • x
  have hTp_wm : T (BallBody.singleton p) = (L.translate w).translate m := by
    rw [hTp_L, BallBody.translate_translate]
    congr 1
    simp only [w, m]
    module
  have hTq_wm : T (BallBody.singleton q) = (L.translate (-w)).translate m := by
    rw [hcq_spec q hq_dist, hcq_eq, BallBody.translate_translate]
    congr 1
    simp only [w, m]
    module
  have hcute_wm : IsSnCute (L.translate w) (L.translate (-w)) := by
    have hcute_pq : IsSnCute (T (BallBody.singleton p)) (T (BallBody.singleton q)) :=
      (isSnCute_singleton p q).map_isometryEquiv T
    rwa [hTp_wm, hTq_wm, isSnCute_translate_iff] at hcute_pq
  exact not_isSnCute_symmLens_translate_of_parallel (by decide : 2 ≤ 2) hx0 hx1
    (r := -2) (by norm_num) hcute_wm

private lemma singleton_image_singleton_or_ball_of_ge_three {n : ℕ} (hn : 3 ≤ n)
    (T : BallBody n ≃ᵢ BallBody n) (p : Eucl n) :
    (∃ y : Eucl n, T (BallBody.singleton p) = BallBody.singleton y) ∨
    (∃ y : Eucl n, T (BallBody.singleton p) = BallBody.translatedUnitBall y) := by
  let e₀ : Eucl n := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let q : Eucl n := p + (4 : ℝ) • e₀
  have hd : 4 ≤ dist (T (BallBody.singleton p)) (T (BallBody.singleton q)) := by
    rw [T.dist_eq, dist_singleton, dist_eq_norm,
      show p - q = -((4 : ℝ) • e₀) by simp only [q]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, he₀, mul_one]
    norm_num
  have hcute : IsSnCute (T (BallBody.singleton p)) (T (BallBody.singleton q)) :=
    (isSnCute_singleton p q).map_isometryEquiv T
  rcases (isSnCute_of_dist_ge_four_iff (by omega) (by omega) hd).mp hcute with
    ⟨y, _, hy, _⟩ | ⟨y, _, hy, _⟩
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

private lemma two_jump_point_rigidity {n : ℕ} (hn : 2 ≤ n) (T : BallBody n ≃ᵢ BallBody n)
    (hor : ∀ p : Eucl n,
      (∃ y : Eucl n, T (BallBody.singleton p) = BallBody.singleton y) ∨
      (∃ y : Eucl n, T (BallBody.singleton p) = BallBody.translatedUnitBall y)) :
    (∀ x : Eucl n, ∃ y : Eucl n, T (BallBody.singleton x) = BallBody.singleton y) ∨
    (∀ x : Eucl n, ∃ y : Eucl n, T (BallBody.singleton x) = BallBody.translatedUnitBall y) := by
  have hn1 : n ≠ 1 := by omega
  have hn_pos : 1 ≤ n := by omega
  have hfar : ∀ p q : Eucl n, 4 ≤ dist p q →
      (∃ y : Eucl n, T (BallBody.singleton p) = BallBody.singleton y) →
      (∃ y : Eucl n, T (BallBody.singleton q) = BallBody.singleton y) := by
    intro p q hpq ⟨yp, hyp⟩
    have hcute : IsSnCute (T (BallBody.singleton p)) (T (BallBody.singleton q)) :=
      (isSnCute_singleton p q).map_isometryEquiv T
    have hdT : 4 ≤ dist (T (BallBody.singleton p)) (T (BallBody.singleton q)) := by
      rwa [T.dist_eq, dist_singleton]
    set M : BallBody n := BallBody.avg (T (BallBody.singleton p)) (T (BallBody.singleton q))
    have hM : IsLens M.1 := hcute.isLens_avg_of_dist_ge_four hdT
    obtain ⟨z, hzp, hzq⟩ := exists_translate_eq_of_avg_isLens hn1 hM
    change T (BallBody.singleton p) = M.translate z at hzp
    change T (BallBody.singleton q) = M.translate (-z) at hzq
    have hTq_tr : T (BallBody.singleton q) = (T (BallBody.singleton p)).translate (-z + -z) := by
      rw [hzp, hzq, BallBody.translate_translate]
      congr 1
      abel
    rw [hyp, BallBody.singleton_translate] at hTq_tr
    exact ⟨yp + (-z + -z), hTq_tr⟩
  let e₀ : Eucl n := EuclideanSpace.single ⟨0, hn_pos⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hconn : ∀ p q : Eucl n,
      (∃ y : Eucl n, T (BallBody.singleton p) = BallBody.singleton y) →
      (∃ y : Eucl n, T (BallBody.singleton q) = BallBody.singleton y) := by
    intro p q hp
    let r : Eucl n := p + (dist p q + 4) • e₀
    have hd_nonneg : 0 ≤ dist p q + 4 := by linarith [dist_nonneg (x := p) (y := q)]
    have hpr : dist p r = dist p q + 4 := by
      rw [dist_eq_norm, show p - r = -((dist p q + 4) • e₀) by simp only [r]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hd_nonneg, he₀, mul_one]
    have hpr_ge : 4 ≤ dist p r := by linarith [dist_nonneg (x := p) (y := q)]
    have hqr_ge : 4 ≤ dist r q := by
      have htri := dist_triangle p q r
      rw [dist_comm q r] at htri
      linarith
    exact hfar r q hqr_ge (hfar p r hpr_ge hp)
  rcases hor 0 with h0 | ⟨y₀, hy₀⟩
  · exact Or.inl fun x ↦ hconn 0 x h0
  · right
    intro x
    rcases hor x with hx_sing | hx_ball
    · obtain ⟨y₀', hy₀'⟩ := hconn x 0 hx_sing
      exfalso
      exact singleton_ne_translatedUnitBall hn_pos y₀' y₀ (hy₀'.symm.trans hy₀)
    · exact hx_ball

/-- For every dimension $n \ge 0$ and every bijective Hausdorff isometry
$T : \mathcal{S}_n \simeq_i \mathcal{S}_n$, either $T$ maps every singleton $\{x\}$ to a singleton
or $T$ maps every singleton $\{x\}$ to a closed Euclidean unit ball $y + B_2^n$. -/
theorem point_rigidity_equiv {n : ℕ} (T : BallBody n ≃ᵢ BallBody n) :
    (∀ x : Eucl n, ∃ y : Eucl n, T (BallBody.singleton x) = BallBody.singleton y) ∨
    (∀ x : Eucl n, ∃ y : Eucl n, T (BallBody.singleton x) = BallBody.translatedUnitBall y) := by
  rcases n with _ | n
  · left
    intro x
    refine ⟨0, ?_⟩
    ext z
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    obtain ⟨p, hp⟩ := (T (BallBody.singleton x)).1.nonempty
    rw [Subsingleton.elim p 0] at hp
    simp only [BallBody.coe_singleton, mem_singleton_iff, iff_true]
    exact hp
  · rcases n with _ | n
    · exact point_rigidity_equiv_one T
    · rcases n with _ | n
      · exact two_jump_point_rigidity (by decide) T (singleton_image_singleton_or_ball_two T)
      · exact two_jump_point_rigidity (by omega) T
          (singleton_image_singleton_or_ball_of_ge_three (by omega) T)

/-- Unbundled form of point rigidity: for every dimension $n \ge 0$ and every bijective Hausdorff
isometry $T : \mathcal{S}_n \to \mathcal{S}_n$, either all singletons map to singletons or all
singletons map to closed Euclidean unit balls. -/
theorem point_rigidity {n : ℕ} {T : BallBody n → BallBody n}
    (hbij : Function.Bijective T) (hiso : Isometry T) :
    (∀ x : Eucl n, ∃ y : Eucl n, T (BallBody.singleton x) = BallBody.singleton y) ∨
    (∀ x : Eucl n, ∃ y : Eucl n, T (BallBody.singleton x) = BallBody.translatedUnitBall y) := by
  let e : BallBody n ≃ᵢ BallBody n :=
    { Equiv.ofBijective T hbij with isometry_toFun := hiso }
  exact point_rigidity_equiv e

/-! ### Point-distance intersection representation (`lem:representations`) -/

/-- Every ball-body $K \in \mathcal{S}_n$ equals the intersection over all $x \in \mathbb{R}^n$ of
the closed Euclidean balls $\overline{B}(x, \delta(\{x\}, K))$. -/
theorem coe_eq_iInter_closedBall_dist_singleton {n : ℕ} (K : BallBody n) :
    (K.1 : Set (Eucl n)) =
      ⋂ x : Eucl n, Metric.closedBall x (dist (BallBody.singleton x) K) := by
  refine Subset.antisymm ?_ ?_
  · intro y hy
    rw [mem_iInter]
    intro x
    have hd : dist (ConvexBody.singleton x) K.1 ≤ dist (BallBody.singleton x) K := by
      rw [Subtype.dist_eq, BallBody.val_singleton]
    exact subset_closedBall_of_dist_singleton_le hd hy
  · intro y hy
    rw [((isBallBody_iff_cDualSet K.1).mp K.2).2, mem_cDualSet]
    intro x hx
    have hsub : (K.1 : Set (Eucl n)) ⊆ Metric.closedBall x 1 := by
      intro z hz
      exact Metric.mem_closedBall.mpr (mem_cDualSet.mp hx z hz)
    have hd_le : dist (BallBody.singleton x) K ≤ 1 := by
      rw [Subtype.dist_eq, BallBody.val_singleton]
      exact (dist_singleton_le_iff_subset_closedBall zero_le_one).mpr hsub
    have hy_ball : dist y x ≤ dist (BallBody.singleton x) K :=
      Metric.mem_closedBall.mp (mem_iInter.mp hy x)
    rw [dist_comm]
    exact hy_ball.trans hd_le

/-! ### Classification of bijective Hausdorff isometries (`thm:main`) -/

private lemma eq_rigidMotionImage_of_maps_singletons {n : ℕ} (R : BallBody n ≃ᵢ BallBody n)
    (hpts : ∀ x : Eucl n, ∃ y : Eucl n, R (BallBody.singleton x) = BallBody.singleton y) :
    ∃ g : Eucl n ≃ᵃⁱ[ℝ] Eucl n, ∀ K : BallBody n, R K = K.rigidMotionImage g := by
  choose f hf using hpts
  have hf_iso : Isometry f := Isometry.of_dist_eq fun x y ↦ by
    rw [← dist_singleton (f x) (f y), ← hf x, ← hf y, R.dist_eq, dist_singleton]
  have hf_surj : Function.Surjective f := by
    rcases point_rigidity_equiv R.symm with hsymm_pts | hsymm_balls
    · intro y
      obtain ⟨x, hx⟩ := hsymm_pts y
      refine ⟨x, ?_⟩
      have hRx : BallBody.singleton y = R (BallBody.singleton x) := by
        rw [← R.apply_symm_apply (BallBody.singleton y), hx]
      exact singleton_injective (hf x ▸ hRx.symm)
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · intro y
        exact ⟨0, Subsingleton.elim _ _⟩
      · exfalso
        obtain ⟨z, hz⟩ := hsymm_balls (f 0)
        have h0 : R.symm (BallBody.singleton (f 0)) = BallBody.singleton 0 := by
          rw [← hf 0, R.symm_apply_apply]
        exact singleton_ne_translatedUnitBall hn 0 z (h0.symm.trans hz)
  let fEquiv : Eucl n ≃ᵢ Eucl n :=
    { Equiv.ofBijective f ⟨hf_iso.injective, hf_surj⟩ with isometry_toFun := hf_iso }
  let g : Eucl n ≃ᵃⁱ[ℝ] Eucl n := fEquiv.toRealAffineIsometryEquiv
  have hg_apply : ∀ x : Eucl n, g x = f x := fun _ ↦ rfl
  let Q : BallBody n ≃ᵢ BallBody n := R.trans (BallBody.rigidMotionEquiv g.symm)
  have hQ_sing : ∀ x : Eucl n, Q (BallBody.singleton x) = BallBody.singleton x := by
    intro x
    simp only [Q, IsometryEquiv.trans_apply, BallBody.rigidMotionEquiv_apply, hf x,
      ← hg_apply x, rigidMotionImage_singleton, g.symm_apply_apply]
  have hQ_id : ∀ K : BallBody n, Q K = K := by
    intro K
    apply BallBody.ext
    rw [coe_eq_iInter_closedBall_dist_singleton (Q K), coe_eq_iInter_closedBall_dist_singleton K]
    congr! 2 with x
    rw [← hQ_sing x, Q.dist_eq, hQ_sing x]
  refine ⟨g, fun K ↦ ?_⟩
  have hQK : (BallBody.rigidMotionEquiv g).symm (R K) = K := by
    simpa [Q] using hQ_id K
  have hRK := congr_arg (BallBody.rigidMotionEquiv g) hQK
  rw [(BallBody.rigidMotionEquiv g).apply_symm_apply, BallBody.rigidMotionEquiv_apply] at hRK
  exact hRK

/-- Every bijective Hausdorff isometry $T : \mathcal{S}_n \simeq_i \mathcal{S}_n$ ($n \ge 0$) is
given by a Euclidean rigid motion $g : \mathbb{R}^n \simeq_{\mathrm{ai}} \mathbb{R}^n$ such that
either $T K = g K$ for all $K \in \mathcal{S}_n$ or $T K = g(K^c)$ for all
$K \in \mathcal{S}_n$. -/
theorem surjective_isometry_ballBody_equiv {n : ℕ} (T : BallBody n ≃ᵢ BallBody n) :
    ∃ g : Eucl n ≃ᵃⁱ[ℝ] Eucl n,
      (∀ K : BallBody n, T K = K.rigidMotionImage g) ∨
      (∀ K : BallBody n, T K = K.cDual.rigidMotionImage g) := by
  rcases point_rigidity_equiv T with hpts | hballs
  · obtain ⟨g, hg⟩ := eq_rigidMotionImage_of_maps_singletons T hpts
    exact ⟨g, Or.inl hg⟩
  · let R : BallBody n ≃ᵢ BallBody n := T.trans (BallBody.cDualEquiv n)
    have hR_pts :
        ∀ x : Eucl n, ∃ y : Eucl n, R (BallBody.singleton x) = BallBody.singleton y := by
      intro x
      obtain ⟨y, hy⟩ := hballs x
      refine ⟨y, ?_⟩
      simp [R, hy]
    obtain ⟨g, hg⟩ := eq_rigidMotionImage_of_maps_singletons R hR_pts
    refine ⟨g, Or.inr fun K ↦ ?_⟩
    have hgK : (T K).cDual = K.rigidMotionImage g := by simpa [R] using hg K
    calc T K = (T K).cDual.cDual := (T K).cDual_cDual.symm
      _ = (K.rigidMotionImage g).cDual := by rw [hgK]
      _ = K.cDual.rigidMotionImage g := BallBody.cDual_rigidMotionImage g K

/-- Unbundled classification of bijective Hausdorff isometries: for every dimension $n \ge 0$ and
every bijective Hausdorff isometry $T : \mathcal{S}_n \to \mathcal{S}_n$, there exists a Euclidean
rigid motion $g : \mathbb{R}^n \simeq_{\mathrm{ai}} \mathbb{R}^n$ such that either $T K = g K$ for
all $K \in \mathcal{S}_n$ or $T K = g(K^c)$ for all $K \in \mathcal{S}_n$. -/
theorem surjective_isometry_ballBody {n : ℕ} {T : BallBody n → BallBody n}
    (hbij : Function.Bijective T) (hiso : Isometry T) :
    ∃ g : Eucl n ≃ᵃⁱ[ℝ] Eucl n,
      (∀ K : BallBody n, T K = K.rigidMotionImage g) ∨
      (∀ K : BallBody n, T K = K.cDual.rigidMotionImage g) := by
  let e : BallBody n ≃ᵢ BallBody n :=
    { Equiv.ofBijective T hbij with isometry_toFun := hiso }
  exact surjective_isometry_ballBody_equiv e

/-! ### Joint non-vacuity witness in three-dimensional Euclidean space -/

/-- Joint non-vacuity witness in dimension $n = 3$: constructs a non-identity bijective Hausdorff
isometry $T_0 : \mathcal{S}_3 \simeq_i \mathcal{S}_3$ mapping $\{0\}$ to $v_0 + B_2^3$
($v_0 = (5, 0, 0)$), exhibits an $\mathcal{S}_3$-cute pair at distance $5 \ge 4$ together with a
proper lens in $\mathcal{S}_3$, and verifies that the classification theorem holds and strictly
selects the $c$-duality branch with $g = g_0$. -/
theorem nonvacuity_surjective_isometry_ballBody :
    ∃ (v₀ x₀ : Eucl 3) (hx₀ : ‖x₀‖ ≤ 1) (g₀ : Eucl 3 ≃ᵃⁱ[ℝ] Eucl 3)
      (T₀ : BallBody 3 ≃ᵢ BallBody 3),
      Function.Bijective T₀ ∧ Isometry T₀ ∧
      T₀ (BallBody.singleton 0) = BallBody.translatedUnitBall v₀ ∧
      T₀ (BallBody.singleton 0) ≠ BallBody.singleton 0 ∧
      IsSnCute (BallBody.singleton 0) (BallBody.singleton v₀) ∧
      4 ≤ dist (BallBody.singleton 0) (BallBody.singleton v₀) ∧
      IsProperLens (symmLens x₀ hx₀).1 ∧
      (∀ K : BallBody 3, T₀ K = K.cDual.rigidMotionImage g₀) ∧
      (∀ g : Eucl 3 ≃ᵃⁱ[ℝ] Eucl 3, ¬ ∀ K : BallBody 3, T₀ K = K.rigidMotionImage g) := by
  let e₀ : Eucl 3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let v₀ : Eucl 3 := (5 : ℝ) • e₀
  let x₀ : Eucl 3 := (1 / 2 : ℝ) • e₀
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, he₀, mul_one]
    norm_num
  have hx₀ : ‖x₀‖ ≤ 1 := by linarith
  let g₀ : Eucl 3 ≃ᵃⁱ[ℝ] Eucl 3 := AffineIsometryEquiv.vaddConst ℝ v₀
  let T₀ : BallBody 3 ≃ᵢ BallBody 3 :=
    (BallBody.cDualEquiv 3).trans (BallBody.rigidMotionEquiv g₀)
  have hT₀_zero : T₀ (BallBody.singleton 0) = BallBody.translatedUnitBall v₀ := by
    simp [T₀, g₀, ← BallBody.translate_def]
  have hT₀_ne : T₀ (BallBody.singleton 0) ≠ BallBody.singleton 0 := by
    rw [hT₀_zero]
    exact (singleton_ne_translatedUnitBall (by decide) 0 v₀).symm
  have hdist_v₀ : 4 ≤ dist (BallBody.singleton 0) (BallBody.singleton v₀) := by
    rw [dist_singleton, dist_eq_norm, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      he₀, mul_one]
    norm_num
  have hproper : IsProperLens (symmLens x₀ hx₀).1 := by
    rw [isProperLens_iff]
    refine ⟨isLens_symmLens x₀ hx₀, ?_, ?_⟩
    · intro z hz_eq
      have h0_mem : (0 : Eucl 3) ∈ ((symmLens x₀ hx₀).1 : Set (Eucl 3)) := by
        simp [coe_symmLens, hx₀]
      have hx₀_mem : x₀ ∈ ((symmLens x₀ hx₀).1 : Set (Eucl 3)) := by
        rw [coe_symmLens, mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall,
          dist_eq_norm, dist_eq_norm, sub_self, sub_neg_eq_add, norm_zero,
          show x₀ + x₀ = (2 : ℝ) • x₀ by module, norm_smul, Real.norm_eq_abs, hx₀_norm]
        norm_num
      rw [hz_eq, mem_singleton_iff] at h0_mem hx₀_mem
      have hx₀_zero : x₀ = 0 := hx₀_mem.trans h0_mem.symm
      rw [hx₀_zero, norm_zero] at hx₀_norm
      norm_num at hx₀_norm
    · intro c hc_eq
      have hp_ball : c + e₀ ∈ Metric.closedBall c 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, he₀]
      have hm_ball : c - e₀ ∈ Metric.closedBall c 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, he₀]
      have hp_L : c + e₀ ∈ (symmLens x₀ hx₀).1 := by
        change c + e₀ ∈ ((symmLens x₀ hx₀).1 : Set (Eucl 3))
        rwa [hc_eq]
      have hm_L : c - e₀ ∈ (symmLens x₀ hx₀).1 := by
        change c - e₀ ∈ ((symmLens x₀ hx₀).1 : Set (Eucl 3))
        rwa [hc_eq]
      have hp_sq := norm_sq_le_one_sub_of_mem_symmLens hp_L
      have hm_sq := norm_sq_le_one_sub_of_mem_symmLens hm_L
      rw [hx₀_norm] at hp_sq hm_sq
      have hp_lt : ‖c + e₀‖ < 1 := by nlinarith [norm_nonneg (c + e₀)]
      have hm_lt : ‖c - e₀‖ < 1 := by nlinarith [norm_nonneg (c - e₀)]
      have h2 : (2 : ℝ) = ‖(c + e₀) - (c - e₀)‖ := by
        rw [show (c + e₀) - (c - e₀) = (2 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs, he₀]
        norm_num
      have htri : ‖(c + e₀) - (c - e₀)‖ ≤ ‖c + e₀‖ + ‖c - e₀‖ := norm_sub_le _ _
      linarith
  refine ⟨v₀, x₀, hx₀, g₀, T₀, T₀.bijective, T₀.isometry, hT₀_zero, hT₀_ne,
    isSnCute_singleton 0 v₀, hdist_v₀, hproper, fun K ↦ by simp [T₀], ?_⟩
  intro g hg
  have hg0 := hg (BallBody.singleton 0)
  rw [hT₀_zero, rigidMotionImage_singleton] at hg0
  exact singleton_ne_translatedUnitBall (by decide) (g 0) v₀ hg0.symm

end Papers.arxiv_2503_02599
