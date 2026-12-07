module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Khan, Chao Chen, Vishwas Rao,
   Arvind K. Saibaba, "Parametric Hierarchical Matrix Approximations to Kernel Matrices",
   arXiv:2511.03109v2, https://arxiv.org/abs/2511.03109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03109.Estimates

/-!
# Computational and Storage Complexity Bounds

Formalization of `main_draft.tex` (`arXiv:2511.03109v2`,
*Parametric Hierarchical Matrix Approximations to Kernel Matrices*), Section 5.3 and Sections
8.5.2–8.7.2, under standard Lean axioms:

1. **Near-field offline and online complexity**:
   `nfOfflineFlops`, `nfOfflineStorage`, `nfOfflineKernelEvals`, `nfOnlineFlops`, and
   `nfOnlineKernelEvals`, together with closed-form linear-in-$n$ upper bounds.
2. **Parametric $\mathcal{H}$-matrix far-field and MVM complexity**:
   `phFarFieldOfflineFlops`, `phFarFieldOfflineStorage`, `ffOfflineKernelEvals`,
   `ffOnlineFlops`, `ffOnlineKernelEvals`, and `phMvmFlops`, together with closed-form
   logarithmic and log-linear bounds under translation invariance and leaf-occupancy bounds.
3. **Parametric $\mathcal{H}^2$-matrix offline and MVM complexity**:
   `ph2LeafBasisFlops`, `ph2TransferFlops`, `ph2ClusterTreeStorage`,
   `ph2FarFieldOfflineFlops`, `ph2FarFieldOfflineStorage`, and `ph2MvmFlops`, together with
   closed-form linear-in-$n$ and logarithmic bounds (`ph2MvmFlops_le` and
   `ph2MvmFlops_dim_three_le`).
4. **Translation-invariant $\mathcal{H}^2$-HCA comparison complexity**:
   far-field coupling offline FLOPs `h2HcaOfflineFlops` and storage `h2HcaOfflineStorage`, with
   logarithmic bounds `h2HcaOfflineFlops_le` and `h2HcaOfflineStorage_le`.

## Main declarations

* `Papers.arxiv_2511_03109.nfOfflineFlops_le`, `Papers.arxiv_2511_03109.nfOfflineStorage_le`,
  `Papers.arxiv_2511_03109.nfOfflineKernelEvals_le`,
  `Papers.arxiv_2511_03109.nfOnlineFlops_le`,
  `Papers.arxiv_2511_03109.nfOnlineKernelEvals_eq_zero`.
* `Papers.arxiv_2511_03109.phFarFieldOfflineFlops_le`,
  `Papers.arxiv_2511_03109.phFarFieldOfflineStorage_le`,
  `Papers.arxiv_2511_03109.ffOfflineKernelEvals_le`,
  `Papers.arxiv_2511_03109.ffOnlineFlops_le`,
  `Papers.arxiv_2511_03109.ffOnlineKernelEvals_eq_zero`,
  `Papers.arxiv_2511_03109.phMvmFlops_le_add`, `Papers.arxiv_2511_03109.phMvmFlops_le`.
* `Papers.arxiv_2511_03109.ph2LeafBasisFlops_le`,
  `Papers.arxiv_2511_03109.ph2TransferFlops_le`,
  `Papers.arxiv_2511_03109.ph2ClusterTreeStorage_le`,
  `Papers.arxiv_2511_03109.ph2FarFieldOfflineFlops_le`,
  `Papers.arxiv_2511_03109.ph2FarFieldOfflineStorage_le`,
  `Papers.arxiv_2511_03109.ph2MvmFlops_le`,
  `Papers.arxiv_2511_03109.ph2MvmFlops_dim_three_le`.
* `Papers.arxiv_2511_03109.h2HcaOfflineFlops`, `Papers.arxiv_2511_03109.h2HcaOfflineFlops_le`,
  `Papers.arxiv_2511_03109.h2HcaOfflineStorage`,
  `Papers.arxiv_2511_03109.h2HcaOfflineStorage_le`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`):
* Section 5.3 and Sections
  8.5.2–8.6: `nfOfflineFlops_le`, `nfOfflineStorage_le`,
  `nfOfflineKernelEvals_le`, `nfOnlineFlops_le`, `nfOnlineKernelEvals_eq_zero`,
  `phFarFieldOfflineFlops_le`, `phFarFieldOfflineStorage_le`, `ffOfflineKernelEvals_le`,
  `ffOnlineFlops_le`, `ffOnlineKernelEvals_eq_zero`, `phMvmFlops_le_add`, `phMvmFlops_le`,
  `ph2LeafBasisFlops_le`, `ph2TransferFlops_le`, `ph2ClusterTreeStorage_le`,
  `ph2FarFieldOfflineFlops_le`, `ph2FarFieldOfflineStorage_le`, `ph2MvmFlops_le`,
  `ph2MvmFlops_dim_three_le`.
* Section 8.7.2 (`\label{sssec:H2-ACA}`, lines 2080–2081): `h2HcaOfflineFlops`,
  `h2HcaOfflineFlops_le`, `h2HcaOfflineStorage`, `h2HcaOfflineStorage_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03109

/-! ### 1. Near-Field Offline and Online Complexity Bounds -/

private lemma mul_le_of_le_div_of_le_mul {C x y A B : ℝ} (hC : 0 < C)
    (hx : x ≤ A / C) (hy : y ≤ C * B) (hy0 : 0 ≤ y) (hA0 : 0 ≤ A) : x * y ≤ A * B := by
  calc x * y ≤ (A / C) * (C * B) := mul_le_mul hx hy hy0 (div_nonneg hA0 hC.le)
    _ = A * B := by field_simp [hC.ne']

private lemma sum_nearField_quad_linear_le {d lmax n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hocc : ∀ σ : ClusterTree.DyadicNode d lmax, σ.level = lmax →
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) ≤ leafBound n d lmax)
    {r : ℝ} (hr : r ≤ leafBound n d lmax) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
      ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ) * u + v * r)) ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * n * (leafBound n d lmax * u + v) := by
  have hcl_pos : 0 < leafBound n d lmax := leafBound_pos hn d lmax
  have hterm : ∀ b ∈ nearFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ) * u + v * r ≤
        leafBound n d lmax * (leafBound n d lmax * u + v) := fun b hb ↦ by
    obtain ⟨_, _, h1, h2⟩ := mem_nearFieldBlocks_iff.mp hb
    have hprod := mul_le_mul (hocc b.1 h1) (hocc b.2 h2) (Nat.cast_nonneg _) hcl_pos.le
    linarith [mul_le_mul_of_nonneg_right hprod hu, mul_le_mul_of_nonneg_left hr hv]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_of_le_div_of_le_mul hcl_pos (card_nearFieldBlocks_le hn B η) le_rfl
    (by positivity) (by positivity)

private lemma sum_farField_clusterSize_add_le {d lmax n : ℕ} (hd : 1 ≤ d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) (hleaf : 1 ≤ leafBound n d lmax) :
    (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
      ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) +
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ))) ≤
      2 * (sparsityConstant (lmax := lmax) B η : ℝ) * n * (Real.logb 2 n + 1) := by
  rw [Finset.sum_add_distrib]
  linarith [sum_farField_clusterSize_fst_le hd X B η hX hleaf,
    sum_farField_clusterSize_snd_le hd X B η hX hleaf]

/-- Near-field offline FLOPs sum $\sum_{b \in D} (n_\sigma n_\tau r_{\mathrm{nf}}^2 +
d_\theta p_\theta r_{\mathrm{nf}}^3)$ (`main_draft.tex`, lines 718, 1965–1971). -/
noncomputable def nfOfflineFlops {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rnf : ℕ) : ℝ :=
  ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
    ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ) * (rnf : ℝ) ^ 2 +
      (dθ : ℝ) * pθ * (rnf : ℝ) ^ 3)

/-- Definitional expansion of `nfOfflineFlops`. -/
theorem nfOfflineFlops_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rnf : ℕ) :
    nfOfflineFlops lmax X B η dθ pθ rnf = ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
      ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ) * (rnf : ℝ) ^ 2 +
        (dθ : ℝ) * pθ * (rnf : ℝ) ^ 3) := by rfl

/-- Closed-form near-field offline FLOPs bound (`\label{tab:PH_cost_summary}`, `main_draft.tex`,
lines 977, 1020, 1969–1970). -/
theorem nfOfflineFlops_le {d lmax n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hocc : ∀ σ : ClusterTree.DyadicNode d lmax, σ.level = lmax →
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) ≤ leafBound n d lmax)
    (dθ pθ rnf : ℕ) (hrnf : (rnf : ℝ) ≤ leafBound n d lmax) :
    nfOfflineFlops lmax X B η dθ pθ rnf ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * n *
        ((rnf : ℝ) ^ 2 * leafBound n d lmax + dθ * pθ * (rnf : ℝ) ^ 2) := by
  rw [nfOfflineFlops_def]
  have h := sum_nearField_quad_linear_le hn X B η hocc hrnf
    (u := (rnf : ℝ) ^ 2) (v := (dθ : ℝ) * pθ * (rnf : ℝ) ^ 2) (by positivity) (by positivity)
  exact (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)).trans (h.trans_eq (by ring))

/-- Near-field offline storage sum $\sum_{b \in D} (n_\sigma n_\tau r_{\mathrm{nf}} +
d_\theta p_\theta r_{\mathrm{nf}}^2)$ (`main_draft.tex`, lines 1978–1985). -/
noncomputable def nfOfflineStorage {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rnf : ℕ) : ℝ :=
  ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
    ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ) * rnf +
      (dθ : ℝ) * pθ * (rnf : ℝ) ^ 2)

/-- Definitional expansion of `nfOfflineStorage`. -/
theorem nfOfflineStorage_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rnf : ℕ) :
    nfOfflineStorage lmax X B η dθ pθ rnf = ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
      ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ) * rnf +
        (dθ : ℝ) * pθ * (rnf : ℝ) ^ 2) := by rfl

/-- Closed-form near-field offline storage bound (`\label{tab:PH_cost_summary}`,
`main_draft.tex`, lines 986, 1028, 1984). -/
theorem nfOfflineStorage_le {d lmax n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hocc : ∀ σ : ClusterTree.DyadicNode d lmax, σ.level = lmax →
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) ≤ leafBound n d lmax)
    (dθ pθ rnf : ℕ) (hrnf : (rnf : ℝ) ≤ leafBound n d lmax) :
    nfOfflineStorage lmax X B η dθ pθ rnf ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * n *
        (leafBound n d lmax * rnf + dθ * pθ * rnf) := by
  rw [nfOfflineStorage_def]
  have h := sum_nearField_quad_linear_le hn X B η hocc hrnf
    (u := (rnf : ℝ)) (v := (dθ : ℝ) * pθ * rnf) (by positivity) (by positivity)
  exact (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)).trans h

/-- Near-field offline kernel-evaluation sum $\sum_{b \in D} (n_\sigma n_\tau r_{\mathrm{nf}} +
d_\theta p_\theta r_{\mathrm{nf}}^2)$ (`main_draft.tex`, lines 718, 1974). -/
noncomputable def nfOfflineKernelEvals {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rnf : ℕ) : ℝ :=
  nfOfflineStorage lmax X B η dθ pθ rnf

/-- Definitional expansion of `nfOfflineKernelEvals`. -/
theorem nfOfflineKernelEvals_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rnf : ℕ) :
    nfOfflineKernelEvals lmax X B η dθ pθ rnf = nfOfflineStorage lmax X B η dθ pθ rnf := by rfl

/-- Closed-form near-field offline kernel-evaluation bound (`\label{tab:PH_cost_summary}`,
`main_draft.tex`, lines 992, 1033, 1974). -/
theorem nfOfflineKernelEvals_le {d lmax n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hocc : ∀ σ : ClusterTree.DyadicNode d lmax, σ.level = lmax →
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) ≤ leafBound n d lmax)
    (dθ pθ rnf : ℕ) (hrnf : (rnf : ℝ) ≤ leafBound n d lmax) :
    nfOfflineKernelEvals lmax X B η dθ pθ rnf ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * n *
        (leafBound n d lmax * rnf + dθ * pθ * rnf) := by
  rw [nfOfflineKernelEvals_def]; exact nfOfflineStorage_le hn X B η hocc dθ pθ rnf hrnf

/-- Near-field online FLOPs sum $\sum_{b \in D} (d_\theta p_\theta r_{\mathrm{nf}}^2 +
n_\sigma n_\tau r_{\mathrm{nf}})$ (`main_draft.tex`, lines 726–728, 1999). -/
noncomputable def nfOnlineFlops {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rnf : ℕ) : ℝ :=
  ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
    ((dθ : ℝ) * pθ * (rnf : ℝ) ^ 2 +
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ) * rnf)

/-- Definitional expansion of `nfOnlineFlops`. -/
theorem nfOnlineFlops_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rnf : ℕ) :
    nfOnlineFlops lmax X B η dθ pθ rnf = ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
      ((dθ : ℝ) * pθ * (rnf : ℝ) ^ 2 +
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
          (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ) * rnf) := by rfl

/-- Closed-form near-field online FLOPs bound (`\label{tab:PH_cost_summary}`, `main_draft.tex`,
lines 981, 1023, 1999). -/
theorem nfOnlineFlops_le {d lmax n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hocc : ∀ σ : ClusterTree.DyadicNode d lmax, σ.level = lmax →
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) ≤ leafBound n d lmax)
    (dθ pθ rnf : ℕ) (hrnf : (rnf : ℝ) ≤ leafBound n d lmax) :
    nfOnlineFlops lmax X B η dθ pθ rnf ≤
      (sparsityConstant (lmax := lmax) B η : ℝ) * n *
        (dθ * pθ * rnf + leafBound n d lmax * rnf) := by
  rw [nfOnlineFlops_def]
  have h := sum_nearField_quad_linear_le hn X B η hocc hrnf
    (u := (rnf : ℝ)) (v := (dθ : ℝ) * pθ * rnf) (by positivity) (by positivity)
  exact (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)).trans (h.trans_eq (by ring))

/-- Near-field online kernel evaluations (`main_draft.tex`, lines 729, 2000). -/
noncomputable def nfOnlineKernelEvals {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ) : ℝ :=
  ∑ _b ∈ nearFieldBlocks (lmax := lmax) B η, 0

/-- Definitional expansion of `nfOnlineKernelEvals`. -/
theorem nfOnlineKernelEvals_def {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ) :
    nfOnlineKernelEvals lmax B η = ∑ _b ∈ nearFieldBlocks (lmax := lmax) B η, 0 := by rfl

/-- Online near-field evaluation requires zero kernel evaluations. -/
@[simp, grind =]
theorem nfOnlineKernelEvals_eq_zero {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ) :
    nfOnlineKernelEvals lmax B η = 0 := by
  rw [nfOnlineKernelEvals_def, Finset.sum_const_zero]

/-! ### 2. Parametric H-Matrix Far-Field and MVM Complexity Bounds -/

/-- Parametric $\mathcal{H}$-matrix far-field offline FLOPs sum (`main_draft.tex`,
lines 1942–1947). -/
noncomputable def phFarFieldOfflineFlops {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (dθ pₛ pθ rff : ℕ) : ℝ :=
  ((farFieldBlocks (lmax := lmax) B η).card : ℝ) * (pₛ : ℝ) ^ 2 +
    (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * deltaDim d dθ *
      globalChebCount pₛ pθ * (rff : ℝ) ^ 3 +
    ∑ b ∈ farFieldBlocks (lmax := lmax) B η, (pₛ : ℝ) *
      ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) +
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) * (rff : ℝ) ^ 2

/-- Definitional expansion of `phFarFieldOfflineFlops`. -/
theorem phFarFieldOfflineFlops_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pₛ pθ rff : ℕ) :
    phFarFieldOfflineFlops lmax X B η dθ pₛ pθ rff =
      ((farFieldBlocks (lmax := lmax) B η).card : ℝ) * (pₛ : ℝ) ^ 2 +
        (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * deltaDim d dθ *
          globalChebCount pₛ pθ * (rff : ℝ) ^ 3 +
        ∑ b ∈ farFieldBlocks (lmax := lmax) B η, (pₛ : ℝ) *
          ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) +
            (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) *
            (rff : ℝ) ^ 2 := by rfl

/-- Closed-form parametric $\mathcal{H}$-matrix far-field offline FLOPs bound on a uniform
hypercube (`\label{tab:PH_cost_summary}`, `main_draft.tex`, lines 978–979, 1948–1950). -/
theorem phFarFieldOfflineFlops_le {d lmax n : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hle : α ≤ β)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ i : Fin n, X i ∈ (ClusterTree.Box.cube α β hle d).toSet)
    (hleaf : 1 ≤ leafBound n d lmax) (dθ pₛ pθ rff : ℕ) (hpₛ : (pₛ : ℝ) ≤ leafBound n d lmax) :
    let B := ClusterTree.Box.cube α β hle d
    phFarFieldOfflineFlops lmax X B (Real.sqrt d) dθ pₛ pθ rff ≤
      2 * (sparsityConstant (lmax := lmax) B (Real.sqrt d) : ℝ) * n * pₛ +
        (7 : ℝ) ^ d * (Real.logb 2 n + 1) * deltaDim d dθ * globalChebCount pₛ pθ *
          (rff : ℝ) ^ 3 +
        2 * (sparsityConstant (lmax := lmax) B (Real.sqrt d) : ℝ) * n *
          (Real.logb 2 n + 1) * pₛ * (rff : ℝ) ^ 2 := by
  intro B; rw [phFarFieldOfflineFlops_def]
  have hn : 1 ≤ n := one_le_of_one_le_leafBound hleaf
  have h1 := mul_le_of_le_div_of_le_mul (y := (pₛ : ℝ) ^ 2) (B := pₛ) (leafBound_pos hn d lmax)
    (card_farFieldBlocks_le hd hn B (Real.sqrt d))
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hpₛ (Nat.cast_nonneg pₛ))
    (sq_nonneg _) (by positivity)
  have h2 : (uniqueFarFieldCouplingCount (lmax := lmax) B (Real.sqrt d) : ℝ) * deltaDim d dθ *
      globalChebCount pₛ pθ * (rff : ℝ) ^ 3 ≤
      (7 : ℝ) ^ d * (Real.logb 2 n + 1) * deltaDim d dθ * globalChebCount pₛ pθ *
        (rff : ℝ) ^ 3 := by
    gcongr; exact uniqueFarFieldCouplingCount_le_logb_two hd α β hle hleaf
  have h3 : (∑ b ∈ farFieldBlocks (lmax := lmax) B (Real.sqrt d), (pₛ : ℝ) *
      ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) +
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) * (rff : ℝ) ^ 2) ≤
      2 * (sparsityConstant (lmax := lmax) B (Real.sqrt d) : ℝ) * n * (Real.logb 2 n + 1) *
        pₛ * (rff : ℝ) ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_farField_clusterSize_add_le hd X B (Real.sqrt d) hX hleaf)
        (Nat.cast_nonneg pₛ)) (sq_nonneg _)).trans_eq (by ring)
  linarith

/-- Parametric $\mathcal{H}$-matrix far-field offline storage sum (`main_draft.tex`,
line 1958). -/
noncomputable def phFarFieldOfflineStorage {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rff : ℕ) : ℝ :=
  (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
    ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) +
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) * rff) +
    (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * dθ * pθ * (rff : ℝ) ^ 2

/-- Definitional expansion of `phFarFieldOfflineStorage`. -/
theorem phFarFieldOfflineStorage_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rff : ℕ) :
    phFarFieldOfflineStorage lmax X B η dθ pθ rff =
      (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
        ((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) +
           (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) * rff) +
        (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * dθ * pθ * (rff : ℝ) ^ 2 := by rfl

/-- Closed-form parametric $\mathcal{H}$-matrix far-field offline storage bound on a uniform
hypercube (`\label{tab:PH_cost_summary}`, `main_draft.tex`, lines 987–988, 1958). -/
theorem phFarFieldOfflineStorage_le {d lmax n : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hle : α ≤ β)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ i : Fin n, X i ∈ (ClusterTree.Box.cube α β hle d).toSet)
    (hleaf : 1 ≤ leafBound n d lmax) (dθ pθ rff : ℕ) :
    let B := ClusterTree.Box.cube α β hle d
    phFarFieldOfflineStorage lmax X B (Real.sqrt d) dθ pθ rff ≤
      2 * (sparsityConstant (lmax := lmax) B (Real.sqrt d) : ℝ) * n * (Real.logb 2 n + 1) * rff +
        (7 : ℝ) ^ d * (Real.logb 2 n + 1) * dθ * pθ * (rff : ℝ) ^ 2 := by
  intro B; rw [phFarFieldOfflineStorage_def, ← Finset.sum_mul]
  have h1 := mul_le_mul_of_nonneg_right
    (sum_farField_clusterSize_add_le hd X B (Real.sqrt d) hX hleaf) (Nat.cast_nonneg rff)
  have h2 : (uniqueFarFieldCouplingCount (lmax := lmax) B (Real.sqrt d) : ℝ) * dθ * pθ *
      (rff : ℝ) ^ 2 ≤ (7 : ℝ) ^ d * (Real.logb 2 n + 1) * dθ * pθ * (rff : ℝ) ^ 2 := by
    gcongr; exact uniqueFarFieldCouplingCount_le_logb_two hd α β hle hleaf
  exact add_le_add h1 h2

/-- Far-field offline kernel evaluations exploiting translation invariance (`main_draft.tex`,
lines 1954–1955). -/
noncomputable def ffOfflineKernelEvals {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ)
    (dθ pₛ pθ rff : ℕ) : ℝ :=
  (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * deltaDim d dθ *
    globalChebCount pₛ pθ * (rff : ℝ) ^ 2

/-- Definitional expansion of `ffOfflineKernelEvals`. -/
theorem ffOfflineKernelEvals_def {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ)
    (dθ pₛ pθ rff : ℕ) :
    ffOfflineKernelEvals lmax B η dθ pₛ pθ rff =
      (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * deltaDim d dθ *
        globalChebCount pₛ pθ * (rff : ℝ) ^ 2 := by rfl

/-- Closed-form far-field offline kernel-evaluation bound (`\label{tab:PH_cost_summary}`,
`main_draft.tex`, lines 993, 1034, 1955). -/
theorem ffOfflineKernelEvals_le {d lmax n : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hle : α ≤ β)
    (hleaf : 1 ≤ leafBound n d lmax) (dθ pₛ pθ rff : ℕ) :
    ffOfflineKernelEvals lmax (ClusterTree.Box.cube α β hle d) (Real.sqrt d) dθ pₛ pθ rff ≤
      (7 : ℝ) ^ d * (Real.logb 2 n + 1) * deltaDim d dθ * globalChebCount pₛ pθ *
        (rff : ℝ) ^ 2 := by
  rw [ffOfflineKernelEvals_def]; gcongr
  exact uniqueFarFieldCouplingCount_le_logb_two hd α β hle hleaf

/-- Far-field online FLOPs exploiting translation invariance (`main_draft.tex`,
lines 1993–1995, 2036). -/
noncomputable def ffOnlineFlops {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ)
    (dθ pθ rff : ℕ) : ℝ :=
  (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * dθ * (pθ * (rff : ℝ) ^ 2 + (rff : ℝ) ^ 3)

/-- Definitional expansion of `ffOnlineFlops`. -/
theorem ffOnlineFlops_def {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ) (dθ pθ rff : ℕ) :
    ffOnlineFlops lmax B η dθ pθ rff =
      (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * dθ *
        (pθ * (rff : ℝ) ^ 2 + (rff : ℝ) ^ 3) := by rfl

/-- Closed-form far-field online FLOPs bound (`\label{tab:PH_cost_summary}`, `main_draft.tex`,
lines 982, 1024, 1994). -/
theorem ffOnlineFlops_le {d lmax n : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hle : α ≤ β)
    (hleaf : 1 ≤ leafBound n d lmax) (dθ pθ rff : ℕ) :
    ffOnlineFlops lmax (ClusterTree.Box.cube α β hle d) (Real.sqrt d) dθ pθ rff ≤
      (7 : ℝ) ^ d * (Real.logb 2 n + 1) * dθ * (pθ * (rff : ℝ) ^ 2 + (rff : ℝ) ^ 3) := by
  rw [ffOnlineFlops_def]; gcongr
  exact uniqueFarFieldCouplingCount_le_logb_two hd α β hle hleaf

/-- Far-field online kernel evaluations (`main_draft.tex`, lines 658, 1995). -/
noncomputable def ffOnlineKernelEvals {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ) : ℝ :=
  ∑ _b ∈ farFieldBlocks (lmax := lmax) B η, 0

/-- Definitional expansion of `ffOnlineKernelEvals`. -/
theorem ffOnlineKernelEvals_def {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ) :
    ffOnlineKernelEvals lmax B η = ∑ _b ∈ farFieldBlocks (lmax := lmax) B η, 0 := by rfl

/-- Online far-field evaluation requires zero kernel evaluations. -/
@[simp, grind =]
theorem ffOnlineKernelEvals_eq_zero {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ) :
    ffOnlineKernelEvals lmax B η = 0 := by
  rw [ffOnlineKernelEvals_def, Finset.sum_const_zero]

/-- Parametric $\mathcal{H}$-matrix MVM FLOPs sum (`main_draft.tex`, lines 2003–2009). -/
noncomputable def phMvmFlops {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (rff : ℕ) : ℝ :=
  (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
    (((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) +
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) * rff +
      (rff : ℝ) ^ 2)) +
    ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)

/-- Definitional expansion of `phMvmFlops`. -/
theorem phMvmFlops_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (rff : ℕ) :
    phMvmFlops lmax X B η rff =
      (∑ b ∈ farFieldBlocks (lmax := lmax) B η,
        (((((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) +
          (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) * rff +
          (rff : ℝ) ^ 2)) +
        ∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
          (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
            (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ) := by rfl

/-- Detailed log-linear parametric $\mathcal{H}$-matrix MVM FLOPs bound matching
$\mathcal{O}(n \log(n) r_{\mathrm{ff}} + n (r_{\mathrm{ff}} + C_{\mathrm{leaf}}))$
(`main_draft.tex`, line 2010). -/
theorem phMvmFlops_le_add {d lmax n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hX : ∀ i : Fin n, X i ∈ B.toSet)
    (hocc : ∀ σ : ClusterTree.DyadicNode d lmax, σ.level = lmax →
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) ≤ leafBound n d lmax)
    (rff : ℕ) (hrff : (rff : ℝ) ≤ leafBound n d lmax) :
    phMvmFlops lmax X B η rff ≤
      2 * (sparsityConstant (lmax := lmax) B η : ℝ) * n * (Real.logb 2 n + 1) * rff +
        (sparsityConstant (lmax := lmax) B η : ℝ) * n * (2 * rff + leafBound n d lmax) := by
  rw [phMvmFlops_def, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have hleaf : 1 ≤ leafBound n d lmax := one_le_leafBound_of_leaf_occupancy hn X B hX hocc
  have h1 := mul_le_mul_of_nonneg_right (sum_farField_clusterSize_add_le hd X B η hX hleaf)
    (Nat.cast_nonneg rff)
  have h2 := mul_le_of_le_div_of_le_mul (y := (rff : ℝ) ^ 2) (B := rff) (leafBound_pos hn d lmax)
    (card_farFieldBlocks_le hd hn B η)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hrff (Nat.cast_nonneg rff))
    (sq_nonneg _) (by positivity)
  have h3 := sum_nearField_quad_linear_le hn X B η hocc (r := 0) (leafBound_nonneg n d lmax)
    zero_le_one le_rfl
  simp only [mul_one, mul_zero, add_zero] at h3
  linarith

/-- Closed-form parametric $\mathcal{H}$-matrix MVM FLOPs bound matching
$\mathcal{O}(n \log(n) r_{\mathrm{ff}} + n C_{\mathrm{leaf}})$ (`\label{tab:PH_cost_summary}`,
`main_draft.tex`, line 999). -/
theorem phMvmFlops_le {d lmax n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hX : ∀ i : Fin n, X i ∈ B.toSet)
    (hocc : ∀ σ : ClusterTree.DyadicNode d lmax, σ.level = lmax →
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) ≤ leafBound n d lmax)
    (rff : ℕ) (hrff : (rff : ℝ) ≤ leafBound n d lmax) :
    phMvmFlops lmax X B η rff ≤
      2 * (sparsityConstant (lmax := lmax) B η : ℝ) * n * (Real.logb 2 n + 1) * rff +
        3 * (sparsityConstant (lmax := lmax) B η : ℝ) * n * leafBound n d lmax := by
  refine (phMvmFlops_le_add hd hn X B η hX hocc rff hrff).trans ?_
  have hnn : 0 ≤ (sparsityConstant (lmax := lmax) B η : ℝ) * n := by positivity
  nlinarith

/-! ### 3. Parametric H^2-Matrix Offline and MVM Complexity Bounds -/

/-- Leaf cluster-basis factor formation FLOPs $\sum_{\sigma \in L(\mathcal{T}_I)}
(p_s^2 + n_\sigma p_s)$ (`main_draft.tex`, line 2022). -/
noncomputable def ph2LeafBasisFlops {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (pₛ : ℕ) : ℝ :=
  ∑ σ ∈ (ClusterTree.bisectClusterTree lmax X B).leaves,
    ((pₛ : ℝ) ^ 2 + (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) * pₛ)

/-- Definitional expansion of `ph2LeafBasisFlops`. -/
theorem ph2LeafBasisFlops_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (pₛ : ℕ) :
    ph2LeafBasisFlops lmax X B pₛ = ∑ σ ∈ (ClusterTree.bisectClusterTree lmax X B).leaves,
      ((pₛ : ℝ) ^ 2 + (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) * pₛ) := by
  rfl

/-- Linear bound `ph2LeafBasisFlops lmax X B pₛ ≤ 2 * n * pₛ` when `pₛ ≤ leafBound n d lmax`
(`main_draft.tex`, line 2022). -/
theorem ph2LeafBasisFlops_le {d lmax n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) (pₛ : ℕ) (hpₛ : (pₛ : ℝ) ≤ leafBound n d lmax) :
    ph2LeafBasisFlops lmax X B pₛ ≤ 2 * (n : ℝ) * pₛ := by
  rw [ph2LeafBasisFlops_def, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul, sum_leaves_clusterSize_eq X B hX]
  have hcard : (((ClusterTree.bisectClusterTree lmax X B).leaves).card : ℝ) ≤
      (n : ℝ) / leafBound n d lmax := by
    rw [ClusterTree.card_leaves_bisectClusterTree, div_leafBound_eq hn d lmax]
    exact le_of_eq (by exact_mod_cast (pow_mul 2 d lmax).symm)
  have h1 := mul_le_of_le_div_of_le_mul (y := (pₛ : ℝ) ^ 2) (B := pₛ) (leafBound_pos hn d lmax)
    hcard (by rw [sq]; exact mul_le_mul_of_nonneg_right hpₛ (Nat.cast_nonneg pₛ))
    (sq_nonneg _) (Nat.cast_nonneg n)
  linarith

/-- Transfer factor formation FLOPs $\sum_{\sigma \in \mathcal{T}_I} d p_s^2$ (`main_draft.tex`,
line 2025). -/
noncomputable def ph2TransferFlops (d lmax pₛ : ℕ) : ℝ :=
  ∑ _σ : ClusterTree.DyadicNode d lmax, (d : ℝ) * (pₛ : ℝ) ^ 2

/-- Definitional expansion of `ph2TransferFlops`. -/
theorem ph2TransferFlops_def (d lmax pₛ : ℕ) :
    ph2TransferFlops d lmax pₛ =
      ∑ _σ : ClusterTree.DyadicNode d lmax, (d : ℝ) * (pₛ : ℝ) ^ 2 := by
  rfl

/-- Linear bound `ph2TransferFlops d lmax pₛ ≤ 2 * d * n * pₛ` when `pₛ ≤ leafBound n d lmax`
(`main_draft.tex`, line 2025). -/
theorem ph2TransferFlops_le {n d lmax : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (pₛ : ℕ) (hpₛ : (pₛ : ℝ) ≤ leafBound n d lmax) :
    ph2TransferFlops d lmax pₛ ≤ 2 * (d : ℝ) * n * pₛ := by
  rw [ph2TransferFlops_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_of_le_div_of_le_mul (leafBound_pos hn d lmax) (card_dyadicNode_le hd hn)
    (B := (d : ℝ) * pₛ) ?_ (by positivity) (by positivity)).trans_eq (by ring)
  calc (d : ℝ) * (pₛ : ℝ) ^ 2 = (d : ℝ) * (pₛ * pₛ) := by ring
    _ ≤ (d : ℝ) * (leafBound n d lmax * pₛ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpₛ (Nat.cast_nonneg pₛ))
            (Nat.cast_nonneg d)
    _ = leafBound n d lmax * ((d : ℝ) * pₛ) := by ring

/-- Per-coordinate cluster-basis and transfer-matrix storage $\sum_{\sigma \in L(\mathcal{T}_I)}
n_\sigma p_s + \sum_{\sigma \in \mathcal{T}_I} p_s^2$ (`main_draft.tex`, lines 2023–2026). -/
noncomputable def ph2ClusterTreeStorage {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (pₛ : ℕ) : ℝ :=
  (∑ σ ∈ (ClusterTree.bisectClusterTree lmax X B).leaves,
    (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) * pₛ) +
    ∑ _σ : ClusterTree.DyadicNode d lmax, (pₛ : ℝ) ^ 2

/-- Definitional expansion of `ph2ClusterTreeStorage`. -/
theorem ph2ClusterTreeStorage_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (pₛ : ℕ) :
    ph2ClusterTreeStorage lmax X B pₛ =
      (∑ σ ∈ (ClusterTree.bisectClusterTree lmax X B).leaves,
        (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) * pₛ) +
        ∑ _σ : ClusterTree.DyadicNode d lmax, (pₛ : ℝ) ^ 2 := by rfl

/-- Linear bound `ph2ClusterTreeStorage lmax X B pₛ ≤ 3 * n * pₛ` when `pₛ ≤ leafBound n d lmax`
(`main_draft.tex`, lines 2023–2026). -/
theorem ph2ClusterTreeStorage_le {d lmax n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) (pₛ : ℕ) (hpₛ : (pₛ : ℝ) ≤ leafBound n d lmax) :
    ph2ClusterTreeStorage lmax X B pₛ ≤ 3 * (n : ℝ) * pₛ := by
  rw [ph2ClusterTreeStorage_def, ← Finset.sum_mul, sum_leaves_clusterSize_eq X B hX,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 := mul_le_of_le_div_of_le_mul (y := (pₛ : ℝ) ^ 2) (B := pₛ) (leafBound_pos hn d lmax)
    (card_dyadicNode_le hd hn)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hpₛ (Nat.cast_nonneg pₛ))
    (sq_nonneg _) (by positivity)
  linarith

/-- Parametric $\mathcal{H}^2$-matrix far-field TT-cross offline FLOPs (`main_draft.tex`,
lines 647, 2030–2031). -/
noncomputable def ph2FarFieldOfflineFlops {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ)
    (dθ pₛ pθ rff : ℕ) : ℝ :=
  (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * deltaDim d dθ *
    globalChebCount pₛ pθ * (rff : ℝ) ^ 3

/-- Definitional expansion of `ph2FarFieldOfflineFlops`. -/
theorem ph2FarFieldOfflineFlops_def {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ)
    (dθ pₛ pθ rff : ℕ) :
    ph2FarFieldOfflineFlops lmax B η dθ pₛ pθ rff =
      (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * deltaDim d dθ *
        globalChebCount pₛ pθ * (rff : ℝ) ^ 3 := by rfl

/-- Closed-form parametric $\mathcal{H}^2$-matrix far-field offline FLOPs bound
(`\label{tab:PH2_cost_summary}`, `main_draft.tex`, lines 1021, 2031). -/
theorem ph2FarFieldOfflineFlops_le {d lmax n : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hle : α ≤ β)
    (hleaf : 1 ≤ leafBound n d lmax) (dθ pₛ pθ rff : ℕ) :
    ph2FarFieldOfflineFlops lmax (ClusterTree.Box.cube α β hle d) (Real.sqrt d) dθ pₛ pθ rff ≤
      (7 : ℝ) ^ d * (Real.logb 2 n + 1) * deltaDim d dθ * globalChebCount pₛ pθ *
        (rff : ℝ) ^ 3 := by
  rw [ph2FarFieldOfflineFlops_def]; gcongr
  exact uniqueFarFieldCouplingCount_le_logb_two hd α β hle hleaf

/-- Parametric $\mathcal{H}^2$-matrix total far-field offline storage combining $d$-axis
cluster/transfer factors and unique TT coupling cores (`\label{tab:PH2_cost_summary}`,
`main_draft.tex`, lines 1029, 2023–2032). -/
noncomputable def ph2FarFieldOfflineStorage {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (dθ pₛ pθ rff : ℕ) : ℝ :=
  (d : ℝ) * ph2ClusterTreeStorage lmax X B pₛ +
    (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * deltaDim d dθ *
      globalChebCount pₛ pθ * (rff : ℝ) ^ 2

/-- Definitional expansion of `ph2FarFieldOfflineStorage`. -/
theorem ph2FarFieldOfflineStorage_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (dθ pₛ pθ rff : ℕ) :
    ph2FarFieldOfflineStorage lmax X B η dθ pₛ pθ rff =
      (d : ℝ) * ph2ClusterTreeStorage lmax X B pₛ +
        (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * deltaDim d dθ *
           globalChebCount pₛ pθ * (rff : ℝ) ^ 2 := by rfl

/-- Closed-form parametric $\mathcal{H}^2$-matrix far-field offline storage bound
(`\label{tab:PH2_cost_summary}`, `main_draft.tex`, lines 1029, 2023–2032). -/
theorem ph2FarFieldOfflineStorage_le {d lmax n : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hle : α ≤ β)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ i : Fin n, X i ∈ (ClusterTree.Box.cube α β hle d).toSet)
    (hleaf : 1 ≤ leafBound n d lmax) (dθ pₛ pθ rff : ℕ) (hpₛ : (pₛ : ℝ) ≤ leafBound n d lmax) :
    ph2FarFieldOfflineStorage lmax X (ClusterTree.Box.cube α β hle d) (Real.sqrt d) dθ pₛ pθ rff ≤
      3 * (d : ℝ) * n * pₛ +
        (7 : ℝ) ^ d * (Real.logb 2 n + 1) * deltaDim d dθ * globalChebCount pₛ pθ *
          (rff : ℝ) ^ 2 := by
  rw [ph2FarFieldOfflineStorage_def]
  have h1 := mul_le_mul_of_nonneg_left
    (ph2ClusterTreeStorage_le hd (one_le_of_one_le_leafBound hleaf) X _ hX pₛ hpₛ)
    (Nat.cast_nonneg d)
  have h2 := ffOfflineKernelEvals_le hd hle hleaf dθ pₛ pθ rff
  rw [ffOfflineKernelEvals_def] at h2; linarith

/-- Modified $\mathcal{H}^2$-matrix MVM FLOPs sum (`\label{alg:ttmv}`, `main_draft.tex`,
lines 2041–2052). -/
noncomputable def ph2MvmFlops {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (pₛ rff : ℕ) : ℝ :=
  (∑ _b ∈ farFieldBlocks (lmax := lmax) B η,
    ((pₛ : ℝ) ^ (d - 1) * (rff : ℝ) ^ 2 + (pₛ : ℝ) ^ d * rff)) +
    (∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
        (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) +
    ((∑ σ ∈ (ClusterTree.bisectClusterTree lmax X B).leaves,
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) * (pₛ : ℝ) ^ d) +
      ∑ _σ : ClusterTree.DyadicNode d lmax, (pₛ : ℝ) ^ (d + 1))

/-- Definitional expansion of `ph2MvmFlops`. -/
theorem ph2MvmFlops_def {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ) (pₛ rff : ℕ) :
    ph2MvmFlops lmax X B η pₛ rff =
      (∑ _b ∈ farFieldBlocks (lmax := lmax) B η,
        ((pₛ : ℝ) ^ (d - 1) * (rff : ℝ) ^ 2 + (pₛ : ℝ) ^ d * rff)) +
        (∑ b ∈ nearFieldBlocks (lmax := lmax) B η,
          (((ClusterTree.bisectClusterTree lmax X B).indexSet b.1).card : ℝ) *
            (((ClusterTree.bisectClusterTree lmax X B).indexSet b.2).card : ℝ)) +
        ((∑ σ ∈ (ClusterTree.bisectClusterTree lmax X B).leaves,
          (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) * (pₛ : ℝ) ^ d) +
          ∑ _σ : ClusterTree.DyadicNode d lmax, (pₛ : ℝ) ^ (d + 1)) := by rfl

/-- Linear-in-$n$ modified $\mathcal{H}^2$-matrix MVM FLOPs bound
$\mathcal{O}(n (p_s^{d-1} r_{\mathrm{ff}} + p_s^d + C_{\mathrm{leaf}}))$ for general $d \ge 1$
(`main_draft.tex`, lines 2050–2052). -/
theorem ph2MvmFlops_le {d lmax n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : ClusterTree.Box d) (η : ℝ)
    (hX : ∀ i : Fin n, X i ∈ B.toSet)
    (hocc : ∀ σ : ClusterTree.DyadicNode d lmax, σ.level = lmax →
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) ≤ leafBound n d lmax)
    (pₛ rff : ℕ) (hpₛ : (pₛ : ℝ) ≤ leafBound n d lmax)
    (hrff : (rff : ℝ) ≤ leafBound n d lmax) :
    ph2MvmFlops lmax X B η pₛ rff ≤
      (n : ℝ) * (4 * (sparsityConstant (lmax := lmax) B η : ℝ) * (pₛ : ℝ) ^ (d - 1) * rff +
        3 * (pₛ : ℝ) ^ d + (sparsityConstant (lmax := lmax) B η : ℝ) * leafBound n d lmax) := by
  rw [ph2MvmFlops_def, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
    sum_leaves_clusterSize_eq X B hX, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcl_pos : 0 < leafBound n d lmax := leafBound_pos hn d lmax
  have hpd : (pₛ : ℝ) ^ d = (pₛ : ℝ) ^ (d - 1) * pₛ := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  have hff_term : (pₛ : ℝ) ^ (d - 1) * (rff : ℝ) ^ 2 + (pₛ : ℝ) ^ d * rff ≤
      leafBound n d lmax * (2 * (pₛ : ℝ) ^ (d - 1) * rff) := by
    have ha : (pₛ : ℝ) ^ (d - 1) * (rff : ℝ) ^ 2 ≤
        leafBound n d lmax * ((pₛ : ℝ) ^ (d - 1) * rff) := by
      calc (pₛ : ℝ) ^ (d - 1) * (rff : ℝ) ^ 2 = (pₛ : ℝ) ^ (d - 1) * (rff * rff) := by ring
        _ ≤ (pₛ : ℝ) ^ (d - 1) * (leafBound n d lmax * rff) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrff (Nat.cast_nonneg rff))
                (by positivity)
        _ = leafBound n d lmax * ((pₛ : ℝ) ^ (d - 1) * rff) := by ring
    have hb : (pₛ : ℝ) ^ d * rff ≤ leafBound n d lmax * ((pₛ : ℝ) ^ (d - 1) * rff) := by
      calc (pₛ : ℝ) ^ d * rff = ((pₛ : ℝ) ^ (d - 1) * rff) * pₛ := by rw [hpd]; ring
        _ ≤ ((pₛ : ℝ) ^ (d - 1) * rff) * leafBound n d lmax :=
              mul_le_mul_of_nonneg_left hpₛ (by positivity)
        _ = leafBound n d lmax * ((pₛ : ℝ) ^ (d - 1) * rff) := by ring
    linarith
  have h1 := mul_le_of_le_div_of_le_mul hcl_pos (card_farFieldBlocks_le hd hn B η) hff_term
    (by positivity) (by positivity)
  have h2 := sum_nearField_quad_linear_le hn X B η hocc (r := 0) (leafBound_nonneg n d lmax)
    zero_le_one le_rfl
  simp only [mul_one, mul_zero, add_zero] at h2
  have h3 := mul_le_of_le_div_of_le_mul (y := (pₛ : ℝ) ^ (d + 1)) (B := (pₛ : ℝ) ^ d)
    hcl_pos (card_dyadicNode_le hd hn)
    (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hpₛ (by positivity))
    (by positivity) (by positivity)
  calc _ ≤ (2 * (sparsityConstant (lmax := lmax) B η : ℝ) * n) *
          (2 * (pₛ : ℝ) ^ (d - 1) * rff) +
        (sparsityConstant (lmax := lmax) B η : ℝ) * n * leafBound n d lmax +
        ((n : ℝ) * (pₛ : ℝ) ^ d + 2 * (n : ℝ) * (pₛ : ℝ) ^ d) := by linarith
    _ = _ := by ring

/-- Three-dimensional specialization (`d = 3`) of `ph2MvmFlops_le` matching
$\mathcal{O}(n (p_s^2 r_{\mathrm{ff}} + p_s^3 + C_{\mathrm{leaf}}))$ in
`\label{tab:PH2_cost_summary}` (`main_draft.tex`, lines 1041, 2051). -/
theorem ph2MvmFlops_dim_three_le {lmax n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin 3)) (B : ClusterTree.Box 3) (η : ℝ)
    (hX : ∀ i : Fin n, X i ∈ B.toSet)
    (hocc : ∀ σ : ClusterTree.DyadicNode 3 lmax, σ.level = lmax →
      (((ClusterTree.bisectClusterTree lmax X B).indexSet σ).card : ℝ) ≤ leafBound n 3 lmax)
    (pₛ rff : ℕ) (hpₛ : (pₛ : ℝ) ≤ leafBound n 3 lmax)
    (hrff : (rff : ℝ) ≤ leafBound n 3 lmax) :
    ph2MvmFlops lmax X B η pₛ rff ≤
      (n : ℝ) * (4 * (sparsityConstant (lmax := lmax) B η : ℝ) * (pₛ : ℝ) ^ 2 * rff +
        3 * (pₛ : ℝ) ^ 3 + (sparsityConstant (lmax := lmax) B η : ℝ) * leafBound n 3 lmax) := by
  simpa using ph2MvmFlops_le (by decide : 1 ≤ 3) hn X B η hX hocc pₛ rff hpₛ hrff

/-! ### 4. Translation-Invariant H^2-HCA Comparison Bounds (`sssec:H2-ACA`) -/

/-- Translation-invariant $\mathcal{H}^2$-HCA far-field coupling offline FLOPs
$M_A p_s^d t_{\max}^2$ (`\label{sssec:H2-ACA}`, `main_draft.tex`, lines 2080–2081). -/
noncomputable def h2HcaOfflineFlops {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ)
    (pₛ tMax : ℕ) : ℝ :=
  (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * (pₛ : ℝ) ^ d * (tMax : ℝ) ^ 2

/-- Definitional expansion of `h2HcaOfflineFlops`. -/
theorem h2HcaOfflineFlops_def {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ)
    (pₛ tMax : ℕ) :
    h2HcaOfflineFlops lmax B η pₛ tMax =
      (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * (pₛ : ℝ) ^ d *
        (tMax : ℝ) ^ 2 := by rfl

/-- Closed-form translation-invariant $\mathcal{H}^2$-HCA far-field coupling offline FLOPs bound
`h2HcaOfflineFlops lmax B (Real.sqrt d) pₛ tMax ≤ 7 ^ d * (Real.logb 2 n + 1) * pₛ ^ d * tMax ^ 2`
(`\label{sssec:H2-ACA}`, `main_draft.tex`, lines 2080–2081). -/
theorem h2HcaOfflineFlops_le {d lmax n : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hle : α ≤ β)
    (hleaf : 1 ≤ leafBound n d lmax) (pₛ tMax : ℕ) :
    h2HcaOfflineFlops lmax (ClusterTree.Box.cube α β hle d) (Real.sqrt d) pₛ tMax ≤
      (7 : ℝ) ^ d * (Real.logb 2 n + 1) * (pₛ : ℝ) ^ d * (tMax : ℝ) ^ 2 := by
  rw [h2HcaOfflineFlops_def]; gcongr
  exact uniqueFarFieldCouplingCount_le_logb_two hd α β hle hleaf

/-- Translation-invariant $\mathcal{H}^2$-HCA far-field coupling storage (and kernel evaluations)
$M_A p_s^d t_{\max}$ (`\label{sssec:H2-ACA}`, `main_draft.tex`, lines 2080–2081). -/
noncomputable def h2HcaOfflineStorage {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ)
    (pₛ tMax : ℕ) : ℝ :=
  (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * (pₛ : ℝ) ^ d * tMax

/-- Definitional expansion of `h2HcaOfflineStorage`. -/
theorem h2HcaOfflineStorage_def {d : ℕ} (lmax : ℕ) (B : ClusterTree.Box d) (η : ℝ)
    (pₛ tMax : ℕ) :
    h2HcaOfflineStorage lmax B η pₛ tMax =
      (uniqueFarFieldCouplingCount (lmax := lmax) B η : ℝ) * (pₛ : ℝ) ^ d * tMax := by rfl

/-- Closed-form translation-invariant $\mathcal{H}^2$-HCA far-field coupling storage bound
`h2HcaOfflineStorage lmax B (Real.sqrt d) pₛ tMax ≤ 7 ^ d * (Real.logb 2 n + 1) * pₛ ^ d * tMax`
(`\label{sssec:H2-ACA}`, `main_draft.tex`, lines 2080–2081). -/
theorem h2HcaOfflineStorage_le {d lmax n : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hle : α ≤ β)
    (hleaf : 1 ≤ leafBound n d lmax) (pₛ tMax : ℕ) :
    h2HcaOfflineStorage lmax (ClusterTree.Box.cube α β hle d) (Real.sqrt d) pₛ tMax ≤
      (7 : ℝ) ^ d * (Real.logb 2 n + 1) * (pₛ : ℝ) ^ d * tMax := by
  rw [h2HcaOfflineStorage_def]; gcongr
  exact uniqueFarFieldCouplingCount_le_logb_two hd α β hle hleaf

end Papers.arxiv_2511_03109
