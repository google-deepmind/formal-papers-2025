module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai A. Shirokov, Andrei V. Vasin, "On
   harmonic approximation of Lipschitz functions on compacts in $\mathbb{R}^d$",
   arXiv:2508.02798, https://arxiv.org/abs/2508.02798v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02798.MultipoleApprox
public import Papers.arxiv_2508_02798.Reduction

/-!
# Global Dyadic Harmonic Approximants and Proof of Proposition 1

This module formalizes Section 3.4, Section 3.5, and Proposition 1 (`\ref{pr1}`) of Shirokov and
Vasin (`arXiv:2508.02798`):
- **Hole-ball pole selection** (`porosityLinConst`, `holeBallCenter`,
  `holeBallCenter_mem_gridCube`, `holeBallCenter_dist_ge`, `AP_RD.tex:633`, `653`): choice of a
  porosity-adapted hole-ball center $c_{B_Q} \in Q$ inside each level-$j$ grid cube $Q$, separated
  from $K$ by at least $3 c_{\mathrm{lin}} 2^{-j}$ and from $K_{c_{\mathrm{lin}} 2^{-j}}$ by at
  least $2 c_{\mathrm{lin}} 2^{-j}$.
- **Global multipole sum $F_\ell$ and outer Vitushkin tail $O_\ell$** (`globalMultipoleApprox`,
  `innerVitushkinSum`, `outerVitushkinSum`, `dyadicHarmonicApprox`, `AP_RD.tex:651-666`, `814`):
  decomposition $f = I_\ell + O_\ell$ at scale $\ell = 2^{-j}$, harmonicity of $F_\ell$ and
  $O_\ell$ on $K_{c_{\mathrm{lin}} \ell}$, and near-field and far-field dyadic shell bounds for
  $I_\ell - F_\ell = I_1 + I_2$ (`AP_RD.tex:677-814`).
- **Proposition 1** (`proposition_pr1_ball`, `proposition_pr1_cube`, `AP_RD.tex:237-243`):
  quantitative uniform harmonic approximation of $f \in C^\infty_c$ on $K_\delta$ at all small
  scales $\delta > 0$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_2508_02798

private lemma harmonicOnNhd_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (hg : ∀ i ∈ s, InnerProductSpace.HarmonicOnNhd (g i) U) :
    InnerProductSpace.HarmonicOnNhd (fun t ↦ ∑ i ∈ s, g i t) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hadd : (fun t ↦ ∑ k ∈ insert i s, g k t) = g i + fun t ↦ ∑ k ∈ s, g k t := by
      ext t; exact Finset.sum_insert hi
    rw [hadd]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

private lemma isModulusLipschitz_of_contDiff_one_of_hasCompactSupport {d : ℕ}
    {ω : ℝ → ℝ} (hω : IsPositiveContinuityModulus ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f) :
    Metric.IsModulusLipschitz ω f := by
  obtain ⟨B₀, hB₀⟩ := hcf.isCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  set B : ℝ := max B₀ 0
  have hf_bound : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ B := by
    intro x
    by_cases hx : x ∈ tsupport f
    · simpa only [Real.norm_eq_abs] using (hB₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact le_max_right _ _
  have hfd_supp : HasCompactSupport (fderiv ℝ f) := hcf.fderiv ℝ
  obtain ⟨L₀, hL₀⟩ := hfd_supp.isCompact.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  set L : ℝ := max L₀ 0
  have hfd_bound : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ f x‖ ≤ L := by
    intro x
    by_cases hx : x ∈ tsupport (fderiv ℝ f)
    · exact (hL₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  have hlip : LipschitzOnWith ⟨L, le_max_right _ _⟩ f Set.univ :=
    convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (hf.differentiable one_ne_zero).differentiableAt)
      (fun x _ ↦ by exact_mod_cast hfd_bound x)
  have hω1 : 0 < ω 1 := hω.2 1 zero_lt_one
  set C : ℝ := max (L / ω 1) (2 * B / ω 1)
  refine Metric.isModulusLipschitz_iff.mpr ⟨C, by positivity, fun x y ↦ ?_⟩
  rw [Real.dist_eq]
  rcases eq_or_ne x y with rfl | hxy
  · simp [hω.1.map_zero]
  · have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    rcases le_or_gt (dist x y) 1 with hd_le | hd_gt
    · have h1 : |f x - f y| ≤ L * dist x y := by
        have h := hlip.dist_le_mul x (mem_univ x) y (mem_univ y)
        rwa [Real.dist_eq] at h
      have h2 : dist x y * ω 1 ≤ 1 * ω (dist x y) := hω.1.le_div_mul hd_pos hd_le
      have h3 : dist x y ≤ (1 / ω 1) * ω (dist x y) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hω1]
        linarith
      calc
        |f x - f y| ≤ L * dist x y := h1
        _ ≤ L * ((1 / ω 1) * ω (dist x y)) :=
              mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
        _ = (L / ω 1) * ω (dist x y) := by ring
        _ ≤ C * ω (dist x y) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (hω.1.nonneg hd_pos.le)
    · have h1 : |f x - f y| ≤ 2 * B := by
        calc
          |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
          _ ≤ B + B := add_le_add (hf_bound x) (hf_bound y)
          _ = 2 * B := by ring
      have h2 : ω 1 ≤ ω (dist x y) := hω.1.monotoneOn zero_le_one hd_pos.le hd_gt.le
      calc
        |f x - f y| ≤ 2 * B := h1
        _ = (2 * B / ω 1) * ω 1 := by field_simp [hω1.ne']
        _ ≤ (2 * B / ω 1) * ω (dist x y) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ C * ω (dist x y) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (hω.1.nonneg hd_pos.le)

/-! ### Hole-Ball Pole Selection and Separation from $K$ -/

/-- The linear hole-ball radius constant $c_{\mathrm{lin}} \in (0, 1/4)$ associated with a porous
compact set $K \subseteq \mathbb{R}^d$ via `Metric.IsVolumePorous.exists_hole_ball_gridCube`. -/
def porosityLinConst {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsPorousCompact K) : ℝ :=
  if hd : d = 0 then (1 / 8 : ℝ)
  else
    let : NeZero d := ⟨hd⟩
    Classical.choose hK.2.exists_hole_ball_gridCube

/-- The linear porosity constant `porosityLinConst hK` lies strictly in `(0, 1/4)`. -/
theorem porosityLinConst_mem_Ioo {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsPorousCompact K) :
    porosityLinConst hK ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
  by_cases hd : d = 0
  · simp only [porosityLinConst, Set.mem_Ioo]
    split_ifs
    norm_num
  · simp only [porosityLinConst]
    split_ifs
    let : NeZero d := ⟨hd⟩
    exact (Classical.choose_spec hK.2.exists_hole_ball_gridCube).1

/-- Selected hole-ball center $c_{B_Q} \in Q_{j, a}$ (`AP_RD.tex:633`, `653`) inside each level-$j$
grid cube $Q_{j, a}$ whose $3 r$-ball avoids $K$. -/
def holeBallCenter {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsPorousCompact K) (j : ℕ) (a : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  if hd : d = 0 then 0
  else
    let : NeZero d := ⟨hd⟩
    Classical.choose ((Classical.choose_spec hK.2.exists_hole_ball_gridCube).2 j a)

/-- Each selected pole `holeBallCenter hK j a` belongs to the level-$j$ grid cube $Q_{j, a}$. -/
theorem holeBallCenter_mem_gridCube {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsPorousCompact K) (j : ℕ) (a : Fin d → ℤ) :
    holeBallCenter hK j a ∈ Metric.gridCube j a := by
  by_cases hd : d = 0
  · simp only [holeBallCenter]
    split_ifs
    rw [Metric.mem_gridCube]
    intro i
    exact Fin.elim0 (hd ▸ i)
  · simp only [holeBallCenter]
    split_ifs
    let : NeZero d := ⟨hd⟩
    have hspec := Classical.choose_spec
      ((Classical.choose_spec hK.2.exists_hole_ball_gridCube).2 j a)
    obtain ⟨r, hr_le, hball_sub, _⟩ := hspec
    have hc_pos : 0 < Classical.choose hK.2.exists_hole_ball_gridCube :=
      (Classical.choose_spec hK.2.exists_hole_ball_gridCube).1.1
    have hr_pos : 0 < 3 * r := by
      have : 0 < Classical.choose hK.2.exists_hole_ball_gridCube * (2⁻¹ : ℝ) ^ j := by positivity
      linarith
    exact interior_subset (hball_sub (Metric.mem_ball_self hr_pos))

/-- Every point $t \in K_{c_{\mathrm{lin}} 2^{-j}}$ lies at distance at least
$2 c_{\mathrm{lin}} 2^{-j}$ from every hole-ball pole `holeBallCenter hK j a` (`AP_RD.tex:653`). -/
theorem holeBallCenter_dist_ge {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsPorousCompact K) (j : ℕ) (a : Fin d → ℤ)
    {t : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Metric.thickening (porosityLinConst hK * 2⁻¹ ^ j) K) :
    2 * porosityLinConst hK * 2⁻¹ ^ j ≤ ‖t - holeBallCenter hK j a‖ := by
  by_cases hd : d = 0
  · obtain ⟨x, hxK, _⟩ := Metric.mem_thickening_iff.mp ht
    obtain ⟨c, -, hpor⟩ := hK.2
    obtain ⟨y, r', hr', _, hdisj, -⟩ := hpor 0 zero_lt_one
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin d)) := by subst hd; infer_instance
    have hyx : y = x := Subsingleton.elim y x
    exfalso
    exact Set.disjoint_left.mp hdisj (Metric.mem_ball_self hr') (hyx ▸ hxK)
  · simp only [porosityLinConst, holeBallCenter] at ht ⊢
    split_ifs at ht ⊢
    let : NeZero d := ⟨hd⟩
    have hspec := Classical.choose_spec
      ((Classical.choose_spec hK.2.exists_hole_ball_gridCube).2 j a)
    obtain ⟨r, hr_le, _, hdisj⟩ := hspec
    obtain ⟨x, hxK, htx⟩ := Metric.mem_thickening_iff.mp ht
    have hx_not_ball : x ∉ Metric.ball
        (Classical.choose ((Classical.choose_spec hK.2.exists_hole_ball_gridCube).2 j a))
        (3 * r) :=
      Set.disjoint_right.mp hdisj hxK
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx_not_ball
    rw [dist_eq_norm] at htx
    have htri :
        ‖x - Classical.choose ((Classical.choose_spec hK.2.exists_hole_ball_gridCube).2 j a)‖ ≤
          ‖x - t‖ +
            ‖t - Classical.choose
              ((Classical.choose_spec hK.2.exists_hole_ball_gridCube).2 j a)‖ :=
      norm_sub_le_norm_sub_add_norm_sub x t _
    rw [norm_sub_rev x t] at htri
    linarith

/-! ### Global Multipole Sum $F_\ell$ and Vitushkin Decomposition $f = I_\ell + O_\ell$ -/

/-- The global two-term multipole approximant $F_\ell$ at scale $\ell = 2^{-j}$ (`AP_RD.tex:652`),
obtained by summing `localMultipoleApprox` over all neighbor cubes $a \in \mathcal{D}'_{j, K}$. -/
def globalMultipoleApprox {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsPorousCompact K) (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ a ∈ Metric.gridCubeDilatedCoverFinset j K hK.1.isBounded,
    localMultipoleApprox d (PotentialTheory.dyadicBump j a) f (holeBallCenter hK j a) t

/-- The inner Vitushkin sum $I_\ell$ at scale $\ell = 2^{-j}$ (`AP_RD.tex:660`), summing
`PotentialTheory.vitushkinLocalization` over $a \in \mathcal{D}'_{j, K}$. -/
def innerVitushkinSum {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK_bdd : Bornology.IsBounded K) (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ a ∈ Metric.gridCubeDilatedCoverFinset j K hK_bdd,
    PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t

/-- The outer Vitushkin tail $O_\ell$ at scale $\ell = 2^{-j}$ (`AP_RD.tex:660`), summing
`PotentialTheory.vitushkinLocalization` over cubes in $\mathcal{D}'_{j, K \cup \mathrm{supp}(f)}
\setminus \mathcal{D}'_{j, K}$. -/
def outerVitushkinSum {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK_bdd : Bornology.IsBounded K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hcf : HasCompactSupport f) (j : ℕ) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ a ∈ Metric.gridCubeDilatedCoverFinset j (K ∪ tsupport f)
      (hK_bdd.union hcf.isCompact.isBounded) \
    Metric.gridCubeDilatedCoverFinset j K hK_bdd,
    PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t

/-- The combined harmonic approximant $\mathcal{F}_\ell = F_\ell + O_\ell$ at scale $\ell = 2^{-j}$
(`AP_RD.tex:814`). -/
def dyadicHarmonicApprox {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsPorousCompact K) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hcf : HasCompactSupport f) (j : ℕ) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  globalMultipoleApprox hK f j t + outerVitushkinSum K hK.1.isBounded f hcf j t

/-- Exact decomposition $I_\ell + O_\ell = f$ (`AP_RD.tex:658-662`) for $f \in C^4_c(\mathbb{R}^d)$
and $d \ge 3$. -/
theorem innerVitushkinSum_add_outerVitushkinSum_eq {d : ℕ} (hd : 3 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK_bdd : Bornology.IsBounded K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 4 f) (hcf : HasCompactSupport f)
    (j : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    innerVitushkinSum K hK_bdd f j t + outerVitushkinSum K hK_bdd f hcf j t = f t := by
  let S_all := Metric.gridCubeDilatedCoverFinset j (K ∪ tsupport f)
    (hK_bdd.union hcf.isCompact.isBounded)
  let S_in := Metric.gridCubeDilatedCoverFinset j K hK_bdd
  have hsub : S_in ⊆ S_all := by
    intro b hb
    obtain ⟨a, ⟨x, hxa, hxK⟩, hba⟩ := Metric.mem_gridCubeDilatedCoverFinset.mp hb
    exact Metric.mem_gridCubeDilatedCoverFinset.mpr ⟨a, ⟨x, hxa, Or.inl hxK⟩, hba⟩
  have htotal : ∑ a ∈ S_all,
      PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f = f := by
    refine PotentialTheory.sum_vitushkinLocalization_dyadicBump_eq hd hf hcf j fun y hy a hya ↦ ?_
    obtain ⟨b, hyb⟩ := mem_iUnion.mp ((Metric.iUnion_gridCube j).symm ▸ mem_univ y)
    refine Metric.mem_gridCubeDilatedCoverFinset.mpr ⟨b, ⟨y, hyb, Or.inr hy⟩, ?_⟩
    rw [Metric.mem_gridCubeNeighbors_iff]
    intro i
    rw [Metric.dilatedGridCube_def, Metric.dilatedAxisCube_def, Metric.interior_axisCube] at hya
    obtain ⟨ha1, ha2⟩ := hya i
    obtain ⟨hb1, hb2⟩ := Metric.mem_gridCube.mp hyb i
    have hℓ : (0 : ℝ) < 2⁻¹ ^ j := by positivity
    change (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 < y i at ha1
    change y i < (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 + 2 * 2⁻¹ ^ j at ha2
    have hi1 : a i < b i + 2 := by exact_mod_cast (by nlinarith : (a i : ℝ) < (b i : ℝ) + 2)
    have hi2 : b i < a i + 2 := by exact_mod_cast (by nlinarith : (b i : ℝ) < (a i : ℝ) + 2)
    rw [abs_le]
    omega
  rw [innerVitushkinSum, outerVitushkinSum, add_comm,
    Finset.sum_sdiff hsub (f := fun a ↦
      PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t)]
  simpa only [Finset.sum_apply] using congrFun htotal t

/-- For $d \ge 3$, $F_\ell$ is harmonic on $K_{c_{\mathrm{lin}} 2^{-j}}$ (`AP_RD.tex:653`). -/
theorem harmonicOnNhd_globalMultipoleApprox {d : ℕ} (hd : 3 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPorousCompact K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ) :
    InnerProductSpace.HarmonicOnNhd (globalMultipoleApprox hK f j)
      (Metric.thickening (porosityLinConst hK * 2⁻¹ ^ j) K) := by
  have hc_pos : 0 < porosityLinConst hK := (porosityLinConst_mem_Ioo hK).1
  refine harmonicOnNhd_finset_sum _ _ _ fun a _ ↦ ?_
  refine (harmonicOnNhd_localMultipoleApprox hd
    (PotentialTheory.dyadicBump j a) f (holeBallCenter hK j a)).mono ?_
  intro t ht hteq
  rw [mem_singleton_iff] at hteq
  have hdist := holeBallCenter_dist_ge hK j a ht
  rw [hteq, sub_self, norm_zero] at hdist
  have : 0 < 2 * porosityLinConst hK * (2⁻¹ : ℝ) ^ j := by positivity
  linarith

/-- For $d \ge 3$ and $f \in C^4_c(\mathbb{R}^d)$, $O_\ell$ is harmonic on
$K_{2^{-j} / 2}$ (`AP_RD.tex:664-666`). -/
theorem harmonicOnNhd_outerVitushkinSum {d : ℕ} (hd : 3 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK_bdd : Bornology.IsBounded K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 4 f) (hcf : HasCompactSupport f)
    (j : ℕ) :
    InnerProductSpace.HarmonicOnNhd (outerVitushkinSum K hK_bdd f hcf j)
      (Metric.thickening (2⁻¹ ^ j / 2) K) := by
  refine harmonicOnNhd_finset_sum _ _ _ fun b hb ↦ ?_
  have hb_not : b ∉ Metric.gridCubeDilatedCoverFinset j K hK_bdd :=
    (Finset.mem_sdiff.mp hb).2
  have hno_nb : ∀ a : Fin d → ℤ, (Metric.gridCube j a ∩ K).Nonempty →
      b ∉ Metric.gridCubeNeighbors a := fun a ha hba ↦
    hb_not (Metric.mem_gridCubeDilatedCoverFinset.mpr ⟨a, ha, hba⟩)
  have hdisj := Metric.disjoint_closure_dilatedGridCube_thickening j K hno_nb
  refine (PotentialTheory.harmonicOnNhd_vitushkinLocalization hd
    (PotentialTheory.contDiff_dyadicBump (k := 2) j b)
    (PotentialTheory.hasCompactSupport_dyadicBump j b) hf).mono ?_
  intro t ht htsupp
  have hcl : t ∈ closure (Metric.dilatedGridCube j b) :=
    subset_closure (interior_subset
      (PotentialTheory.tsupport_dyadicBump_subset_interior_dilatedGridCube j b htsupp))
  exact Set.disjoint_left.mp hdisj hcl ht

/-- For $d \ge 3$ and $f \in C^4_c(\mathbb{R}^d)$, $\mathcal{F}_\ell = F_\ell + O_\ell$ is
harmonic on $K_{c_{\mathrm{lin}} 2^{-j}}$ (`AP_RD.tex:814`). -/
theorem harmonicOnNhd_dyadicHarmonicApprox {d : ℕ} (hd : 3 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPorousCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 4 f) (hcf : HasCompactSupport f)
    (j : ℕ) :
    InnerProductSpace.HarmonicOnNhd (dyadicHarmonicApprox hK f hcf j)
      (Metric.thickening (porosityLinConst hK * 2⁻¹ ^ j) K) := by
  have hc_lt : porosityLinConst hK < 1 / 4 := (porosityLinConst_mem_Ioo hK).2
  have hle : porosityLinConst hK * (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ j / 2 := by
    have : 0 ≤ (2⁻¹ : ℝ) ^ j := by positivity
    nlinarith
  exact (harmonicOnNhd_globalMultipoleApprox hd hK f j).add
    ((harmonicOnNhd_outerVitushkinSum hd K hK.1.isBounded hf hcf j).mono
      (Metric.thickening_mono hle K))

/-! ### Near-Field ($I_1$) and Far-Field ($I_2$) Dyadic Shell Error Estimates -/

/-- **Dyadic scale error estimate** (`AP_RD.tex:677-814`): for $d \ge 3$ and a porous compact
$K \subseteq \mathbb{R}^d$, there exists a constant $C > 0$ depending only on $(d, K)$ such that
for any positive continuity modulus $\omega$, any $f \in C^4_c(\mathbb{R}^d)$, any
$j \in \mathbb{N}$, and any $t \in K_{c_{\mathrm{lin}} 2^{-j}}$,
$$|f(t) - \mathcal{F}_{2^{-j}}(t)| \le C \|f\|_\omega \, \omega(2^{-j}).$$ -/
theorem exists_dyadic_harmonic_approx_bound {d : ℕ} (hd : 3 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPorousCompact K) :
    ∃ C_dyad : ℝ, 0 < C_dyad ∧
      ∀ (ω : ℝ → ℝ), IsPositiveContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 4 f →
        ∀ (hcf : HasCompactSupport f) (j : ℕ) (t : EuclideanSpace ℝ (Fin d)),
          t ∈ Metric.thickening (porosityLinConst hK * 2⁻¹ ^ j) K →
          |f t - dyadicHarmonicApprox hK f hcf j t| ≤
            C_dyad * Metric.modulusLipSeminorm ω f * ω (2⁻¹ ^ j) := by
  have : NeZero d := ⟨by omega⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have hc_pos : 0 < porosityLinConst hK := (porosityLinConst_mem_Ioo hK).1
  obtain ⟨C_loc, hC_loc, hloc_bound⟩ :=
    PotentialTheory.exists_norm_vitushkinLocalization_dyadicBump_le d hd
  obtain ⟨C_F, hC_F, hF_bound⟩ :=
    exists_norm_localMultipoleApprox_dyadicBump_le d hd hc_pos
  obtain ⟨C_rem, hC_rem, hrem_bound⟩ :=
    exists_norm_vitushkinLocalization_sub_localMultipoleApprox_le d hd
  obtain ⟨lam, C_cov, hlam_pos, hlam_lt, hC_cov, hcov_card⟩ :=
    hK.2.card_gridCube_neighbor_ball_le
  let N_near : ℕ := (2 * ⌈8 * (d : ℝ) * Real.sqrt d⌉₊ + 3) ^ d
  let C_near : ℝ := (C_loc + C_F) * (N_near : ℝ)
  let r_geom : ℝ := (2 : ℝ) ^ (lam - (d : ℝ))
  have hr0 : 0 ≤ r_geom := Real.rpow_nonneg (by norm_num) _
  have hr1 : r_geom < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C_far : ℝ :=
    C_rem * (4 : ℝ) ^ d * C_cov * (2 * (d : ℝ) * Real.sqrt d) ^ lam * (1 - r_geom)⁻¹
  let C_dyad : ℝ := C_near + C_far + 1
  refine ⟨C_dyad, by positivity, fun ω hω f hf hcf j t ht ↦ ?_⟩
  let ℓ : ℝ := 2⁻¹ ^ j
  have hℓ : 0 < ℓ := by positivity
  have hf_lip : Metric.IsModulusLipschitz ω f :=
    isModulusLipschitz_of_contDiff_one_of_hasCompactSupport hω (hf.of_le (by norm_num)) hcf
  let L_val : ℝ := Metric.modulusLipSeminorm ω f
  have hL : 0 ≤ L_val := Metric.modulusLipSeminorm_nonneg ω f
  have hωℓ : 0 ≤ ω ℓ := hω.1.nonneg hℓ.le
  let D' := Metric.gridCubeDilatedCoverFinset j K hK.1.isBounded
  let D_near := D'.filter fun a ↦ ‖t - holeBallCenter hK j a‖ ≤ 8 * (d : ℝ) * Real.sqrt d * ℓ
  let D_far := D'.filter fun a ↦ ¬ ‖t - holeBallCenter hK j a‖ ≤ 8 * (d : ℝ) * Real.sqrt d * ℓ
  have hdecomp_diff :
      f t - dyadicHarmonicApprox hK f hcf j t =
        (∑ a ∈ D_near,
          (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
              (holeBallCenter hK j a) t)) +
        (∑ a ∈ D_far,
          (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
              (holeBallCenter hK j a) t)) := by
    have hf_eq := innerVitushkinSum_add_outerVitushkinSum_eq hd K hK.1.isBounded hf hcf j t
    rw [← hf_eq, dyadicHarmonicApprox, innerVitushkinSum, globalMultipoleApprox]
    have hsub_eq :
        (∑ a ∈ D', PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t) -
          (∑ a ∈ D', localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
            (holeBallCenter hK j a) t) =
        ∑ a ∈ D',
          (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
              (holeBallCenter hK j a) t) := by
      rw [← Finset.sum_sub_distrib]
    calc
      (∑ a ∈ D', PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t) +
          outerVitushkinSum K hK.1.isBounded f hcf j t -
          ((∑ a ∈ D', localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
              (holeBallCenter hK j a) t) +
            outerVitushkinSum K hK.1.isBounded f hcf j t)
          = (∑ a ∈ D',
              PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t) -
            (∑ a ∈ D', localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
              (holeBallCenter hK j a) t) := by ring
      _ = ∑ a ∈ D',
            (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
              localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
                (holeBallCenter hK j a) t) := hsub_eq
      _ = (∑ a ∈ D_near,
            (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
              localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
                (holeBallCenter hK j a) t)) +
          (∑ a ∈ D_far,
            (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
              localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
                (holeBallCenter hK j a) t)) :=
          (Finset.sum_filter_add_sum_filter_not D'
            (fun a ↦ ‖t - holeBallCenter hK j a‖ ≤ 8 * (d : ℝ) * Real.sqrt d * ℓ) _).symm
  have hI1_bound :
      |∑ a ∈ D_near,
        (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
          localMultipoleApprox d (PotentialTheory.dyadicBump j a) f (holeBallCenter hK j a) t)| ≤
        C_near * L_val * ω ℓ := by
    have hcard_near : D_near.card ≤ N_near := by
      have hle := Metric.card_closure_gridCube_inter_closedBall_le j t
        (8 * (d : ℝ) * Real.sqrt d) D_near fun a ha ↦ ?_
      · simpa only [max_eq_left (by positivity : (0 : ℝ) ≤ 8 * (d : ℝ) * Real.sqrt d)] using hle
      · have hnear_a := (Finset.mem_filter.mp ha).2
        refine ⟨holeBallCenter hK j a, subset_closure (holeBallCenter_mem_gridCube hK j a), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hnear_a
    have hterm_near : ∀ a ∈ D_near,
        |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
          localMultipoleApprox d (PotentialTheory.dyadicBump j a) f (holeBallCenter hK j a) t| ≤
          (C_loc + C_F) * L_val * ω ℓ := by
      intro a _
      have h1 :
          |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t| ≤
            C_loc * L_val * ω ℓ :=
        hloc_bound ω hω.1 f hf hcf hf_lip j a t
      have hdist_ge : porosityLinConst hK * ℓ ≤ ‖t - holeBallCenter hK j a‖ := by
        have h2 := holeBallCenter_dist_ge hK j a ht
        have hpos : 0 ≤ porosityLinConst hK * (2⁻¹ : ℝ) ^ j := by positivity
        dsimp [ℓ]
        linarith
      have h2 :
          |localMultipoleApprox d (PotentialTheory.dyadicBump j a) f (holeBallCenter hK j a) t| ≤
            C_F * L_val * ω ℓ :=
        hF_bound ω hω.1 f hf hcf hf_lip j a (holeBallCenter hK j a) t
          (holeBallCenter_mem_gridCube hK j a) hdist_ge
      calc
        |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f (holeBallCenter hK j a) t|
            ≤ |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t| +
              |localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
                (holeBallCenter hK j a) t| := abs_sub _ _
        _ ≤ C_loc * L_val * ω ℓ + C_F * L_val * ω ℓ := add_le_add h1 h2
        _ = (C_loc + C_F) * L_val * ω ℓ := by ring
    calc
      |∑ a ∈ D_near,
          (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
              (holeBallCenter hK j a) t)|
          ≤ ∑ a ∈ D_near,
              |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
                localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
                  (holeBallCenter hK j a) t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ D_near, (C_loc + C_F) * L_val * ω ℓ := Finset.sum_le_sum hterm_near
      _ = (D_near.card : ℝ) * ((C_loc + C_F) * L_val * ω ℓ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N_near : ℝ) * ((C_loc + C_F) * L_val * ω ℓ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_near) (by positivity)
      _ = C_near * L_val * ω ℓ := by dsimp [C_near]; ring
  let shell : ℕ → Finset (Fin d → ℤ) := fun k ↦
    D_far.filter fun a ↦
      (2 : ℝ) ^ k * (d : ℝ) * Real.sqrt d * ℓ < ‖t - holeBallCenter hK j a‖ ∧
      ‖t - holeBallCenter hK j a‖ ≤ (2 : ℝ) ^ (k + 1) * (d : ℝ) * Real.sqrt d * ℓ
  have hshell_bound : ∀ k : ℕ, 3 ≤ k →
      (∑ a ∈ shell k,
        |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
          localMultipoleApprox d (PotentialTheory.dyadicBump j a) f (holeBallCenter hK j a) t|) ≤
        (C_rem * (4 : ℝ) ^ d * C_cov * (2 * (d : ℝ) * Real.sqrt d) ^ lam *
          L_val * ω ℓ) * r_geom ^ k := by
    intro k hk3
    let M_k : ℝ := (2 : ℝ) ^ (k + 1) * (d : ℝ) * Real.sqrt d
    have hMk_ge1 : 1 ≤ M_k := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt d := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (d : ℝ) :=
        one_le_mul_of_one_le_of_one_le hpow (by linarith)
      dsimp [M_k]
      exact one_le_mul_of_one_le_of_one_le h12 hsq1
    have hcard_k : ((shell k).card : ℝ) ≤ C_cov * M_k ^ lam := by
      refine hcov_card j t hMk_ge1 (shell k) fun b hb ↦ ?_
      have hb_far := (Finset.mem_filter.mp hb).1
      have hb_D' := (Finset.mem_filter.mp hb_far).1
      have hb_ann := (Finset.mem_filter.mp hb).2
      refine ⟨Metric.mem_gridCubeDilatedCoverFinset.mp hb_D',
        ⟨holeBallCenter hK j b, subset_closure (holeBallCenter_mem_gridCube hK j b), ?_⟩⟩
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hb_ann.2
    have hterm_k : ∀ a ∈ shell k,
        |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
          localMultipoleApprox d (PotentialTheory.dyadicBump j a) f (holeBallCenter hK j a) t| ≤
          C_rem * L_val * ω ℓ * (4 : ℝ) ^ d * ((2⁻¹ : ℝ) ^ d) ^ k := by
      intro a ha
      have ha_far := (Finset.mem_filter.mp ha).1
      have ha_gt8 : 8 * (d : ℝ) * Real.sqrt d * ℓ < ‖t - holeBallCenter hK j a‖ :=
        lt_of_not_ge (Finset.mem_filter.mp ha_far).2
      have ha_lo : (2 : ℝ) ^ k * (d : ℝ) * Real.sqrt d * ℓ < ‖t - holeBallCenter hK j a‖ :=
        (Finset.mem_filter.mp ha).2.1
      have hrem := hrem_bound ω hω.1 f hf hcf hf_lip j a (holeBallCenter hK j a) t
        (holeBallCenter_mem_gridCube hK j a) ha_gt8
      have hq_le :
          4 * (d : ℝ) * Real.sqrt d * ℓ / ‖t - holeBallCenter hK j a‖ ≤
            4 * (2⁻¹ : ℝ) ^ k := by
        have hpos_den : 0 < (2 : ℝ) ^ k * (d : ℝ) * Real.sqrt d * ℓ := by positivity
        rw [div_le_iff₀ (lt_trans hpos_den ha_lo)]
        calc
          4 * (d : ℝ) * Real.sqrt d * ℓ
              = (4 * (2⁻¹ : ℝ) ^ k) * ((2 : ℝ) ^ k * (d : ℝ) * Real.sqrt d * ℓ) := by
                have hcancel : (2⁻¹ : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
                  rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
                calc
                  4 * (d : ℝ) * Real.sqrt d * ℓ
                      = 4 * ((2⁻¹ : ℝ) ^ k * (2 : ℝ) ^ k) * (d : ℝ) * Real.sqrt d * ℓ := by
                        rw [hcancel]; ring
                  _ = (4 * (2⁻¹ : ℝ) ^ k) * ((2 : ℝ) ^ k * (d : ℝ) * Real.sqrt d * ℓ) := by ring
          _ ≤ (4 * (2⁻¹ : ℝ) ^ k) * ‖t - holeBallCenter hK j a‖ :=
                mul_le_mul_of_nonneg_left ha_lo.le (by positivity)
      have hpow_le :
          (4 * (d : ℝ) * Real.sqrt d * ℓ / ‖t - holeBallCenter hK j a‖) ^ d ≤
            (4 : ℝ) ^ d * ((2⁻¹ : ℝ) ^ d) ^ k := by
        calc
          (4 * (d : ℝ) * Real.sqrt d * ℓ / ‖t - holeBallCenter hK j a‖) ^ d
              ≤ (4 * (2⁻¹ : ℝ) ^ k) ^ d := pow_le_pow_left₀ (by positivity) hq_le d
          _ = (4 : ℝ) ^ d * ((2⁻¹ : ℝ) ^ d) ^ k := by
                rw [mul_pow, ← pow_mul, mul_comm k d, pow_mul]
      calc
        |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f (holeBallCenter hK j a) t|
            ≤ C_rem * L_val * ω ℓ *
                (4 * (d : ℝ) * Real.sqrt d * ℓ / ‖t - holeBallCenter hK j a‖) ^ d := hrem
        _ ≤ C_rem * L_val * ω ℓ * ((4 : ℝ) ^ d * ((2⁻¹ : ℝ) ^ d) ^ k) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C_rem * L_val * ω ℓ * (4 : ℝ) ^ d * ((2⁻¹ : ℝ) ^ d) ^ k := by ring
    have hpow_combine : M_k ^ lam * ((2⁻¹ : ℝ) ^ d) ^ k =
        (2 * (d : ℝ) * Real.sqrt d) ^ lam * r_geom ^ k := by
      have hMk_split : M_k = (2 * (d : ℝ) * Real.sqrt d) * (2 : ℝ) ^ k := by
        dsimp [M_k]; rw [pow_succ']; ring
      rw [hMk_split, Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      congr 1
      have h2k_rpow : ((2 : ℝ) ^ k) ^ lam = ((2 : ℝ) ^ lam) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) lam,
          Real.rpow_mul (by norm_num), Real.rpow_natCast ((2 : ℝ) ^ lam) k]
      rw [h2k_rpow, ← mul_pow]
      congr 1
      dsimp [r_geom]
      rw [← Real.rpow_natCast (2⁻¹ : ℝ) d, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num), sub_eq_add_neg]
    calc
      ∑ a ∈ shell k,
          |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
              (holeBallCenter hK j a) t|
          ≤ ∑ _a ∈ shell k, C_rem * L_val * ω ℓ * (4 : ℝ) ^ d * ((2⁻¹ : ℝ) ^ d) ^ k :=
            Finset.sum_le_sum hterm_k
      _ = ((shell k).card : ℝ) * (C_rem * L_val * ω ℓ * (4 : ℝ) ^ d * ((2⁻¹ : ℝ) ^ d) ^ k) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_cov * M_k ^ lam) * (C_rem * L_val * ω ℓ * (4 : ℝ) ^ d * ((2⁻¹ : ℝ) ^ d) ^ k) :=
            mul_le_mul_of_nonneg_right hcard_k (by positivity)
      _ = C_rem * (4 : ℝ) ^ d * C_cov * L_val * ω ℓ * (M_k ^ lam * ((2⁻¹ : ℝ) ^ d) ^ k) := by
            ring
      _ = (C_rem * (4 : ℝ) ^ d * C_cov * (2 * (d : ℝ) * Real.sqrt d) ^ lam *
            L_val * ω ℓ) * r_geom ^ k := by
            rw [hpow_combine]; ring
  have hex_Kmax : ∃ K_max : ℕ, ∀ a ∈ D_far,
      ∃ k ∈ Finset.Ico 3 K_max, a ∈ shell k := by
    have hbdd : ∃ B : ℝ, 0 < B ∧ ∀ a ∈ D_far, ‖t - holeBallCenter hK j a‖ ≤ B := by
      refine ⟨(∑ a ∈ D_far, ‖t - holeBallCenter hK j a‖) + 1, by positivity, fun a ha ↦ ?_⟩
      have hle : ‖t - holeBallCenter hK j a‖ ≤ ∑ b ∈ D_far, ‖t - holeBallCenter hK j b‖ :=
        Finset.single_le_sum (f := fun b ↦ ‖t - holeBallCenter hK j b‖)
          (fun _ _ ↦ norm_nonneg _) ha
      linarith
    obtain ⟨B, hB_pos, hB_le⟩ := hbdd
    obtain ⟨K_max, hKmax⟩ := pow_unbounded_of_one_lt (B / ((d : ℝ) * Real.sqrt d * ℓ) + 4)
      one_lt_two
    refine ⟨max 4 K_max, fun a ha ↦ ?_⟩
    have ha_gt8 : 8 * (d : ℝ) * Real.sqrt d * ℓ < ‖t - holeBallCenter hK j a‖ :=
      lt_of_not_ge (Finset.mem_filter.mp ha).2
    have ha_leB : ‖t - holeBallCenter hK j a‖ ≤ B := hB_le a ha
    have hunit_pos : 0 < (d : ℝ) * Real.sqrt d * ℓ := by positivity
    have hgt8_unit : (2 : ℝ) ^ 3 < ‖t - holeBallCenter hK j a‖ / ((d : ℝ) * Real.sqrt d * ℓ) := by
      rw [lt_div_iff₀ hunit_pos]
      linarith
    have hle_max : ‖t - holeBallCenter hK j a‖ / ((d : ℝ) * Real.sqrt d * ℓ) ≤
        (2 : ℝ) ^ max 4 K_max := by
      have h1 : ‖t - holeBallCenter hK j a‖ / ((d : ℝ) * Real.sqrt d * ℓ) ≤
          B / ((d : ℝ) * Real.sqrt d * ℓ) :=
        div_le_div_of_nonneg_right ha_leB hunit_pos.le
      have h2 : (2 : ℝ) ^ K_max ≤ (2 : ℝ) ^ max 4 K_max :=
        pow_le_pow_right₀ (by norm_num) (le_max_right 4 K_max)
      linarith
    let P : ℕ → Prop := fun m ↦
      ‖t - holeBallCenter hK j a‖ / ((d : ℝ) * Real.sqrt d * ℓ) ≤ (2 : ℝ) ^ m
    have hex_m : ∃ m : ℕ, P m := ⟨max 4 K_max, hle_max⟩
    classical
    let m := Nat.find hex_m
    have hm_spec : P m := Nat.find_spec hex_m
    have hm_ge4 : 4 ≤ m := by
      by_contra hlt4
      have hm_le3 : m ≤ 3 := by omega
      have hpow_le8 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hm_le3
      linarith [hm_spec, hgt8_unit]
    let k := m - 1
    have hk_eq : k + 1 = m := by omega
    have hk_lt : (2 : ℝ) ^ k < ‖t - holeBallCenter hK j a‖ / ((d : ℝ) * Real.sqrt d * ℓ) := by
      have hmin := Nat.find_min hex_m (by omega : k < m)
      dsimp [P] at hmin
      push Not at hmin
      exact hmin
    have hm_le_max : m ≤ max 4 K_max := Nat.find_min' hex_m hle_max
    refine ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_filter.mpr ⟨ha, ?_, ?_⟩⟩
    · rw [lt_div_iff₀ hunit_pos] at hk_lt
      linarith
    · rw [hk_eq]
      have hmul := (div_le_iff₀ hunit_pos).mp hm_spec
      linarith
  obtain ⟨K_max, hKmax_cov⟩ := hex_Kmax
  have hI2_bound :
      |∑ a ∈ D_far,
        (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
          localMultipoleApprox d (PotentialTheory.dyadicBump j a) f (holeBallCenter hK j a) t)| ≤
        C_far * L_val * ω ℓ := by
    have hdisj_shells : ∀ k₁ ∈ Finset.Ico 3 K_max, ∀ k₂ ∈ Finset.Ico 3 K_max,
        k₁ ≠ k₂ → Disjoint (shell k₁) (shell k₂) := by
      intro k₁ _ k₂ _ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      obtain ⟨hlo₁, hhi₁⟩ := (Finset.mem_filter.mp ha₁).2
      obtain ⟨hlo₂, hhi₂⟩ := (Finset.mem_filter.mp ha₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hunit_pos : 0 < (d : ℝ) * Real.sqrt d * ℓ := by positivity
        nlinarith
      · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hunit_pos : 0 < (d : ℝ) * Real.sqrt d * ℓ := by positivity
        nlinarith
    have hfar_sub : D_far ⊆ (Finset.Ico 3 K_max).biUnion shell := fun a ha ↦ by
      obtain ⟨k, hk, hak⟩ := hKmax_cov a ha
      exact Finset.mem_biUnion.mpr ⟨k, hk, hak⟩
    have hbi_sub : (Finset.Ico 3 K_max).biUnion shell ⊆ D_far := by
      intro a ha
      obtain ⟨k, _, hak⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp hak).1
    have hfar_eq : D_far = (Finset.Ico 3 K_max).biUnion shell :=
      Finset.Subset.antisymm hfar_sub hbi_sub
    let C_sh : ℝ :=
      C_rem * (4 : ℝ) ^ d * C_cov * (2 * (d : ℝ) * Real.sqrt d) ^ lam * L_val * ω ℓ
    have hgeom_sum : (∑ k ∈ Finset.Ico 3 K_max, r_geom ^ k) ≤ (1 - r_geom)⁻¹ := by
      have htsum_eq : (∑' k : ℕ, r_geom ^ k) = (1 - r_geom)⁻¹ :=
        (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq
      rw [← htsum_eq]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.Ico 3 K_max)
        fun _ _ ↦ pow_nonneg hr0 _
    calc
      |∑ a ∈ D_far,
          (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
              (holeBallCenter hK j a) t)|
          ≤ ∑ a ∈ D_far,
              |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
                localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
                  (holeBallCenter hK j a) t| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Ico 3 K_max, ∑ a ∈ shell k,
            |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
              localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
                (holeBallCenter hK j a) t| := by
            rw [hfar_eq, Finset.sum_biUnion hdisj_shells]
      _ ≤ ∑ k ∈ Finset.Ico 3 K_max, C_sh * r_geom ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact hshell_bound k (Finset.mem_Ico.mp hk).1
      _ = C_sh * ∑ k ∈ Finset.Ico 3 K_max, r_geom ^ k := by rw [← Finset.mul_sum]
      _ ≤ C_sh * (1 - r_geom)⁻¹ := mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ = C_far * L_val * ω ℓ := by dsimp [C_sh, C_far]; ring
  rw [hdecomp_diff]
  calc
    |(∑ a ∈ D_near,
          (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
              (holeBallCenter hK j a) t)) +
        (∑ a ∈ D_far,
          (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
              (holeBallCenter hK j a) t))|
        ≤ |∑ a ∈ D_near,
              (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
                localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
                  (holeBallCenter hK j a) t)| +
          |∑ a ∈ D_far,
              (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
                localMultipoleApprox d (PotentialTheory.dyadicBump j a) f
                  (holeBallCenter hK j a) t)| := abs_add_le _ _
    _ ≤ C_near * L_val * ω ℓ + C_far * L_val * ω ℓ := add_le_add hI1_bound hI2_bound
    _ ≤ C_dyad * L_val * ω ℓ := by
          dsimp [C_dyad]
          have : 0 ≤ L_val * ω ℓ := mul_nonneg hL hωℓ
          nlinarith

/-! ### Proposition 1: Small-Scale Harmonic Approximation of Smooth Compact Functions -/

/-- **Proposition 1 (open-ball form)** (`AP_RD.tex:237-243`): for $d \ge 3$ and a porous compact
$K \subseteq \mathbb{R}^d$, there exist $C_{\mathrm{pr1}} > 0$ and $\delta_1 > 0$ such that for
every continuity modulus $\omega$, every $f \in C^\infty_c(\mathbb{R}^d)$, and every
$0 < \delta < \delta_1$, there exists a function $H$ harmonic on $K_\delta$ satisfying
$$\sup_{x \in K_\delta} |f(x) - H(x)| \le C_{\mathrm{pr1}} \|f\|_\omega \, \omega(\delta).$$ -/
theorem proposition_pr1_ball {d : ℕ} (hd : 3 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPorousCompact K) :
    ∃ C_pr1 δ₁ : ℝ, 0 < C_pr1 ∧ 0 < δ₁ ∧
      ∀ (ω : ℝ → ℝ), IsPositiveContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        ∀ δ : ℝ, 0 < δ → δ < δ₁ →
          ∃ H : EuclideanSpace ℝ (Fin d) → ℝ,
            InnerProductSpace.HarmonicOnNhd H (Metric.thickening δ K) ∧
            ∀ x ∈ Metric.thickening δ K,
              |f x - H x| ≤ C_pr1 * Metric.modulusLipSeminorm ω f * ω δ := by
  obtain ⟨C_dyad, hC_dyad, hdyad_bound⟩ := exists_dyadic_harmonic_approx_bound hd hK
  have hc_pos : 0 < porosityLinConst hK := (porosityLinConst_mem_Ioo hK).1
  let δ₀ : ℝ := porosityLinConst hK
  let m_c : ℕ := Nat.clog 2 (Nat.ceil (1 / δ₀) + 1)
  let C_pr1 : ℝ := C_dyad * (2 : ℝ) ^ (m_c + 1)
  refine ⟨C_pr1, δ₀, by positivity, hc_pos, fun ω hω f hf hcf δ hδ hδ_lt ↦ ?_⟩
  have h1_lt : 1 < δ₀ / δ := (one_lt_div hδ).mpr hδ_lt
  have hex : ∃ n : ℕ, δ₀ ≤ (2 : ℝ) ^ n * δ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (δ₀ / δ) one_lt_two
    exact ⟨n, (div_lt_iff₀ hδ).mp hn |>.le⟩
  classical
  let m : ℕ := Nat.find hex
  have hm_spec : δ₀ ≤ (2 : ℝ) ^ m * δ := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, pow_zero, one_mul] at hm_spec
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hj_lt : (2 : ℝ) ^ j * δ < δ₀ := by
    have hmin := Nat.find_min hex (hj ▸ Nat.lt_succ_self j)
    push Not at hmin
    exact hmin
  let δ_j : ℝ := δ₀ * (2⁻¹ : ℝ) ^ j
  have h2inv_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ j := pow_pos (by norm_num) j
  have hδj_pos : 0 < δ_j := mul_pos hc_pos h2inv_pos
  have hδ_le_δj : δ ≤ δ_j := by
    have hmul : ((2 : ℝ) ^ j * δ) * (2⁻¹ : ℝ) ^ j < δ₀ * (2⁻¹ : ℝ) ^ j :=
      mul_lt_mul_of_pos_right hj_lt h2inv_pos
    have hcancel : ((2 : ℝ) ^ j * δ) * (2⁻¹ : ℝ) ^ j = δ := by
      rw [mul_comm ((2 : ℝ) ^ j) δ, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow,
        mul_one]
    exact (hcancel ▸ hmul).le
  have hδj_le_two_δ : δ_j ≤ 2 * δ := by
    rw [hj, pow_succ'] at hm_spec
    have hmul : δ₀ * (2⁻¹ : ℝ) ^ j ≤ (2 * (2 : ℝ) ^ j * δ) * (2⁻¹ : ℝ) ^ j :=
      mul_le_mul_of_nonneg_right hm_spec h2inv_pos.le
    have hcancel : (2 * (2 : ℝ) ^ j * δ) * (2⁻¹ : ℝ) ^ j = 2 * δ := by
      calc
        (2 * (2 : ℝ) ^ j * δ) * (2⁻¹ : ℝ) ^ j
          = (2 * δ) * ((2 : ℝ) ^ j * (2⁻¹ : ℝ) ^ j) := by ring
        _ = 2 * δ := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    exact hmul.trans_eq hcancel
  have h2inv_le_mc : (2⁻¹ : ℝ) ^ j ≤ (2 : ℝ) ^ (m_c + 1) * δ := by
    have hceil : 1 / δ₀ ≤ (Nat.ceil (1 / δ₀) + 1 : ℕ) := by
      push_cast
      linarith [Nat.le_ceil (1 / δ₀)]
    have hpow_mc : (Nat.ceil (1 / δ₀) + 1 : ℕ) ≤ 2 ^ m_c :=
      Nat.le_pow_clog one_lt_two _
    have h1_le : 1 ≤ (2 : ℝ) ^ m_c * δ₀ := by
      have h2 : (1 / δ₀ : ℝ) ≤ (2 : ℝ) ^ m_c := hceil.trans (by exact_mod_cast hpow_mc)
      have := mul_le_mul_of_nonneg_right h2 hc_pos.le
      rwa [one_div_mul_cancel hc_pos.ne'] at this
    calc
      (2⁻¹ : ℝ) ^ j = 1 * (2⁻¹ : ℝ) ^ j := (one_mul _).symm
      _ ≤ ((2 : ℝ) ^ m_c * δ₀) * (2⁻¹ : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right h1_le h2inv_pos.le
      _ = (2 : ℝ) ^ m_c * δ_j := by dsimp [δ_j]; ring
      _ ≤ (2 : ℝ) ^ m_c * (2 * δ) :=
            mul_le_mul_of_nonneg_left hδj_le_two_δ (by positivity)
      _ = (2 : ℝ) ^ (m_c + 1) * δ := by rw [pow_succ']; ring
  have hf4 : ContDiff ℝ 4 f := hf.of_le (by norm_num)
  let H := dyadicHarmonicApprox hK f hcf j
  refine ⟨H, (harmonicOnNhd_dyadicHarmonicApprox hd hK hf4 hcf j).mono
    (Metric.thickening_mono hδ_le_δj K), fun x hx ↦ ?_⟩
  have hx_j : x ∈ Metric.thickening δ_j K := Metric.thickening_mono hδ_le_δj K hx
  have hL : 0 ≤ Metric.modulusLipSeminorm ω f := Metric.modulusLipSeminorm_nonneg ω f
  have hω_le : ω ((2⁻¹ : ℝ) ^ j) ≤ (2 : ℝ) ^ (m_c + 1) * ω δ :=
    (hω.1.monotoneOn h2inv_pos.le (mul_nonneg (pow_nonneg (by norm_num) _) hδ.le) h2inv_le_mc).trans
      (hω.1.two_pow_mul_le (m_c + 1) hδ.le)
  calc
    |f x - H x| ≤ C_dyad * Metric.modulusLipSeminorm ω f * ω ((2⁻¹ : ℝ) ^ j) :=
          hdyad_bound ω hω f hf4 hcf j x hx_j
    _ ≤ C_dyad * Metric.modulusLipSeminorm ω f * ((2 : ℝ) ^ (m_c + 1) * ω δ) :=
          mul_le_mul_of_nonneg_left hω_le (mul_nonneg hC_dyad.le hL)
    _ = C_pr1 * Metric.modulusLipSeminorm ω f * ω δ := by dsimp [C_pr1]; ring

/-- **Proposition 1 (cube statement from `AP_RD.tex:237-243`)**: given a coordinate cube
$R_0$, a porous compact $K \subseteq R_0$, a positive continuity modulus $\omega$, and a smooth
compactly supported function $f \in C^\infty_c(\mathbb{R}^d)$ with
$\mathrm{supp}(f) \subseteq R_0$, for every $0 < \delta < 1/4$ there exists a harmonic function
$\mathcal{F}_\delta$ on $K_\delta$ satisfying
$\sup_{K_\delta} |f - \mathcal{F}_\delta| \le C \|f\|_\omega \, \omega(\delta)$. -/
theorem proposition_pr1_cube {d : ℕ} (hd : 3 ≤ d)
    (a₀ : EuclideanSpace ℝ (Fin d)) (L₀ : ℝ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPorousCompact K)
    (hKR₀ : K ⊆ Metric.axisCube a₀ L₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ω : ℝ → ℝ), IsPositiveContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        tsupport f ⊆ Metric.axisCube a₀ L₀ →
        ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
          ∃ F_δ : EuclideanSpace ℝ (Fin d) → ℝ,
            InnerProductSpace.HarmonicOnNhd F_δ (Metric.thickening δ K) ∧
            ∀ x ∈ Metric.thickening δ K,
              |f x - F_δ x| ≤ C * Metric.modulusLipSeminorm ω f * ω δ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C_pr1, δ₁, hC_pr1, hδ₁, hpr1⟩ := proposition_pr1_ball hd hK
  let N : ℕ := Nat.ceil ((1 / 4 + Real.sqrt d * max L₀ 0) / δ₁) + 1
  let C : ℝ := max C_pr1 (N : ℝ)
  refine ⟨C, by positivity, fun ω hω f hf hcf _hsupp δ hδ hδ_lt ↦ ?_⟩
  have hL : 0 ≤ Metric.modulusLipSeminorm ω f := Metric.modulusLipSeminorm_nonneg ω f
  have hωδ : 0 ≤ ω δ := hω.1.nonneg hδ.le
  rcases lt_or_ge δ δ₁ with hδ_small | hδ_large
  · obtain ⟨H, hH_harm, hH_err⟩ := hpr1 ω hω f hf hcf δ hδ hδ_small
    refine ⟨H, hH_harm, fun x hx ↦ ?_⟩
    exact (hH_err x hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) hωδ)
  · rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · refine ⟨fun _ ↦ 0, InnerProductSpace.harmonicOnNhd_const (0 : ℝ), fun x hx ↦ ?_⟩
      simp at hx
    · have hf_lip : Metric.IsModulusLipschitz ω f :=
        isModulusLipschitz_of_contDiff_one_of_hasCompactSupport hω (hf.of_le (by norm_num)) hcf
      refine ⟨fun _ ↦ f x₀, InnerProductSpace.harmonicOnNhd_const (f x₀), fun x hx ↦ ?_⟩
      obtain ⟨y₀, hy₀K, hxy₀⟩ := Metric.mem_thickening_iff.mp hx
      have hy₀_cube : y₀ ∈ Metric.axisCube a₀ L₀ := hKR₀ hy₀K
      have hx₀_cube : x₀ ∈ Metric.axisCube a₀ L₀ := hKR₀ hx₀
      have hL₀_pos : 0 < L₀ := by
        rcases le_or_gt L₀ 0 with hnp | hp
        · exfalso
          rw [Metric.axisCube_eq_empty_of_nonpos a₀ hnp] at hx₀_cube
          exact hx₀_cube
        · exact hp
      have hdist_cube : dist y₀ x₀ ≤ Real.sqrt d * L₀ :=
        Metric.dist_le_sqrt_mul_of_mem_closure_axisCube hL₀_pos.le
          (subset_closure hy₀_cube) (subset_closure hx₀_cube)
      have hdist_total : dist x x₀ ≤ 1 / 4 + Real.sqrt d * max L₀ 0 := by
        have h1 : dist x x₀ ≤ δ + Real.sqrt d * L₀ :=
          (dist_triangle x y₀ x₀).trans (add_le_add hxy₀.le hdist_cube)
        have h2 : L₀ ≤ max L₀ 0 := le_max_left L₀ 0
        nlinarith [Real.sqrt_nonneg d]
      have hdist_le_N : dist x x₀ ≤ (N : ℝ) * δ := by
        have hceil : (1 / 4 + Real.sqrt d * max L₀ 0) / δ₁ ≤ (N : ℝ) := by
          have := Nat.le_ceil ((1 / 4 + Real.sqrt d * max L₀ 0) / δ₁)
          push_cast [N]
          linarith
        have hmul1 : 1 / 4 + Real.sqrt d * max L₀ 0 ≤ (N : ℝ) * δ₁ :=
          (div_le_iff₀ hδ₁).mp hceil
        have hmul2 : (N : ℝ) * δ₁ ≤ (N : ℝ) * δ :=
          mul_le_mul_of_nonneg_left hδ_large (Nat.cast_nonneg N)
        linarith
      have hω_le : ω (dist x x₀) ≤ (N : ℝ) * ω δ :=
        (hω.1.monotoneOn dist_nonneg (mul_nonneg (Nat.cast_nonneg N) hδ.le) hdist_le_N).trans
          (hω.1.nsmul_le N hδ.le)
      have habs_le : |f x - f x₀| ≤ Metric.modulusLipSeminorm ω f * ω (dist x x₀) := by
        simpa only [Real.dist_eq] using
          Metric.dist_le_modulusLipSeminorm_mul hf_lip x x₀
      calc
        |f x - f x₀| ≤ Metric.modulusLipSeminorm ω f * ω (dist x x₀) := habs_le
        _ ≤ Metric.modulusLipSeminorm ω f * ((N : ℝ) * ω δ) :=
              mul_le_mul_of_nonneg_left hω_le hL
        _ = (N : ℝ) * Metric.modulusLipSeminorm ω f * ω δ := by ring
        _ ≤ C * Metric.modulusLipSeminorm ω f * ω δ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) hωδ

end Papers.arxiv_2508_02798
