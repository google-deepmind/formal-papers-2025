module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Joscha Henheik, Marius Lemm,
   Tom Wessel, "Uniform-in-temperature locality estimates for weakly interacting quantum
   systems", arXiv:2508.15907 (v2), https://arxiv.org/abs/2508.15907v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15907.ClusterOperators
import Mathlib.Tactic.Ring

/-!
# Cluster Expansion, Superclusters, Swapping Trick, and Slice Resummation

Configuration weights with and without observable insertions, cluster splitting across
non-$R$-connected regions, supercluster decompositions into maximally $R$-connected components,
the swapping cancellation theorem for observables in different superclusters, and supercluster
slice resummation, matching Section 3.3 (`sec:cluster`) of `arXiv:2508.15907v2`.

## Main declarations

* Configuration weights: `obsConfigWeight`, `configWeight`, `obsConfigWeight_congr_v`,
  `configWeight_empty`, `sum_obsConfigWeight_eq_trace_div_Z0`, `sum_configWeight_eq_Z_div_Z0`.
* Cluster splitting: `lem_split_two_clusters`, `obsConfigWeight_split_supercluster`,
  `configWeight_split_supercluster`, `obsConfigWeight_split_two_superclusters`.
* Superclusters: `rConnComponent`, `superclusters`, `InSameSupercluster`,
  `inSameSupercluster_iff_forall_mem_rConnComponent`.
* Swapping trick: `thm_supercluster_swap_cancel`.
* Supercluster slice resummation: `superclusterSlice`, `mem_superclusterSlice_iff`,
  `lem_superclust_two`, `lem_superclust_first`, `lem_superclust_second`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`, Section 3.3 (`sec:cluster`):
* `def:confsuppweight`, `lem:split-two-clusters` (`eq:clustersplit`), `defn:supercluster`,
  `thm:sum-over-superclusters-with-A-B-in-different-clusters-vanish`, and `lem:superclust`
  (`eq:coefficients` and `eq:lem-X-Y-in-same-super-cluster-second-term`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Matrix Finset

/-! ### 1. Configuration Weights and Inclusion-Exclusion Expansion -/

section ConfigurationWeights

variable {D q : ℕ}

private lemma inter_union_sdiff_eq (A B : Finset (Lattice D)) : (A ∩ B) ∪ (A \ B) = A := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

/-- Configuration weight with an observable `O ∈ LocalAlg Ω q` inserted:
`Tr(O * T_I^{\overline{I} ∪ Ω}) / Z^0_{\overline{I} ∪ Ω}`. -/
noncomputable def obsConfigWeight (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ I Ω : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) : ℂ :=
  (TauCeti.QuantumSpin.inclusion Finset.subset_union_right O *
    T_op R h v β I (regionClosure R Λ I ∪ Ω)
      (fun _ hx ↦ (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI hx)).2).trans
        Finset.subset_union_left)).trace /
    Z0 h (regionClosure R Λ I ∪ Ω) β

/-- Definitional expansion of `obsConfigWeight`. -/
theorem obsConfigWeight_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ I Ω : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    obsConfigWeight R h v β Λ I Ω hI O =
      (TauCeti.QuantumSpin.inclusion Finset.subset_union_right O *
        T_op R h v β I (regionClosure R Λ I ∪ Ω)
          (fun _ hx ↦ (latticeBall_subset_regionClosure R hx
            (mem_regionInterior.mp (hI hx)).2).trans Finset.subset_union_left)).trace /
        Z0 h (regionClosure R Λ I ∪ Ω) β :=
  (rfl)

/-- Configuration weight `Tr(T_I^{\overline{I}}) / Z^0_{\overline{I}}` (`def:confsuppweight`). -/
noncomputable def configWeight (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ I : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) : ℂ :=
  obsConfigWeight R h v β Λ I ∅ hI (1 : LocalAlg ∅ q)

/-- Definitional expansion of `configWeight`. -/
theorem configWeight_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ I : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) :
    configWeight R h v β Λ I hI = obsConfigWeight R h v β Λ I ∅ hI (1 : LocalAlg ∅ q) :=
  (rfl)

/-- Explicit formula `Tr(T_I^{\overline{I}}) / Z^0_{\overline{I}}` for `configWeight`. -/
theorem configWeight_eq (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ I : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) :
    configWeight R h v β Λ I hI =
      (T_op R h v β I (regionClosure R Λ I)
        (fun _ hx ↦ latticeBall_subset_regionClosure R hx
          (mem_regionInterior.mp (hI hx)).2)).trace /
        Z0 h (regionClosure R Λ I) β := by
  rw [configWeight, obsConfigWeight, map_one, one_mul]
  have hcast : ∀ (S T : Finset (Lattice D)) (heq : S = T) (hS : ∀ x ∈ I, latticeBall R x ⊆ S),
      (T_op R h v β I S hS).trace / Z0 h S β =
        (T_op R h v β I T (heq ▸ hS)).trace / Z0 h T β := by rintro S _ rfl _; rfl
  exact hcast _ _ (Finset.union_empty _) _

/-- Congruence of `obsConfigWeight` in the configuration `I`. -/
theorem obsConfigWeight_congr_I (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ : Finset (Lattice D)) {I₁ I₂ Ω : Finset (Lattice D)} (heq : I₁ = I₂)
    (hI₁ : I₁ ⊆ regionInterior R Λ) (hI₂ : I₂ ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    obsConfigWeight R h v β Λ I₁ Ω hI₁ O = obsConfigWeight R h v β Λ I₂ Ω hI₂ O := by
  subst heq; rfl

/-- Congruence of `configWeight` in the configuration `I`. -/
theorem configWeight_congr_I (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ : Finset (Lattice D)) {I₁ I₂ : Finset (Lattice D)} (heq : I₁ = I₂)
    (hI₁ : I₁ ⊆ regionInterior R Λ) (hI₂ : I₂ ⊆ regionInterior R Λ) :
    configWeight R h v β Λ I₁ hI₁ = configWeight R h v β Λ I₂ hI₂ := by
  subst heq; rfl

/-- Invariance of `obsConfigWeight` under inclusion along equal observable supports. -/
theorem obsConfigWeight_inclusion_eq (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ I : Finset (Lattice D)) {Ω Ω' : Finset (Lattice D)} (heq : Ω = Ω')
    (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    obsConfigWeight R h v β Λ I Ω' hI (TauCeti.QuantumSpin.inclusion heq.subset O) =
      obsConfigWeight R h v β Λ I Ω hI O := by
  subst heq; simp

/-- Scalar homogeneity of `obsConfigWeight` in the observable `O`. -/
theorem obsConfigWeight_smul (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ I Ω : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) (c : ℂ) (O : LocalAlg Ω q) :
    obsConfigWeight R h v β Λ I Ω hI (c • O) = c * obsConfigWeight R h v β Λ I Ω hI O := by
  rw [obsConfigWeight, obsConfigWeight, map_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    mul_div_assoc]

/-- Congruence of `obsConfigWeight` in the interaction `v` on `I`. -/
theorem obsConfigWeight_congr_v (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {v₁ v₂ : (x : Lattice D) → LocalAlg (latticeBall R x) q} (β : ℝ)
    (Λ I Ω : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q)
    (hv : ∀ x ∈ I, v₁ x = v₂ x) :
    obsConfigWeight R h v₁ β Λ I Ω hI O = obsConfigWeight R h v₂ β Λ I Ω hI O := by
  rw [obsConfigWeight, obsConfigWeight, T_op_congr_v R h β _ hv]

/-- Congruence of `configWeight` in the interaction `v` on `I`. -/
theorem configWeight_congr_v (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {v₁ v₂ : (x : Lattice D) → LocalAlg (latticeBall R x) q} (β : ℝ)
    (Λ I : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) (hv : ∀ x ∈ I, v₁ x = v₂ x) :
    configWeight R h v₁ β Λ I hI = configWeight R h v₂ β Λ I hI :=
  obsConfigWeight_congr_v R h β Λ I ∅ hI 1 hv

/-- `obsConfigWeight` is independent of the ambient region `Λ` once `I ⊆ Λ°`. -/
theorem obsConfigWeight_eq_of_subset_interior (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {Λ₁ Λ₂ I Ω : Finset (Lattice D)}
    (hI₁ : I ⊆ regionInterior R Λ₁) (hI₂ : I ⊆ regionInterior R Λ₂) (O : LocalAlg Ω q) :
    obsConfigWeight R h v β Λ₁ I Ω hI₁ O = obsConfigWeight R h v β Λ₂ I Ω hI₂ O := by
  have hcl : regionClosure R Λ₁ I = regionClosure R Λ₂ I :=
    (regionClosure_eq_biUnion_of_subset_interior R hI₁).trans
      (regionClosure_eq_biUnion_of_subset_interior R hI₂).symm
  rw [obsConfigWeight, obsConfigWeight]
  have hcast : ∀ (S T : Finset (Lattice D)) (heq : S = T)
      (hS : ∀ x ∈ I, latticeBall R x ⊆ S ∪ Ω),
      (TauCeti.QuantumSpin.inclusion Finset.subset_union_right O *
          T_op R h v β I (S ∪ Ω) hS).trace / Z0 h (S ∪ Ω) β =
        (TauCeti.QuantumSpin.inclusion Finset.subset_union_right O *
          T_op R h v β I (T ∪ Ω) (heq ▸ hS)).trace / Z0 h (T ∪ Ω) β := by rintro S _ rfl _; rfl
  exact hcast _ _ hcl _

/-- `configWeight` is independent of the ambient region `Λ` once `I ⊆ Λ°`. -/
theorem configWeight_eq_of_subset_interior (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {Λ₁ Λ₂ I : Finset (Lattice D)}
    (hI₁ : I ⊆ regionInterior R Λ₁) (hI₂ : I ⊆ regionInterior R Λ₂) :
    configWeight R h v β Λ₁ I hI₁ = configWeight R h v β Λ₂ I hI₂ :=
  obsConfigWeight_eq_of_subset_interior R h v β hI₁ hI₂ 1

/-- The empty configuration has unit weight. -/
@[simp]
theorem configWeight_empty (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ) (Λ : Finset (Lattice D))
    (hI : (∅ : Finset (Lattice D)) ⊆ regionInterior R Λ) :
    configWeight R h v β Λ ∅ hI = 1 := by
  rw [configWeight_eq]
  have hcast : ∀ (S : Finset (Lattice D)) (heq : S = ∅)
      (hS : ∀ x ∈ (∅ : Finset (Lattice D)), latticeBall R x ⊆ S),
      (T_op R h v β ∅ S hS).trace / Z0 h S β = 1 := by
    rintro _ rfl _; simp [T_op_empty, H0_empty, Z0_empty, Matrix.trace_one]
  exact hcast _ (regionClosure_empty R Λ) _

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ K ∈ s.powerset, (-1 : ℂ) ^ #K = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image,
      ite_eq_right (Finset.insert_ne_empty a s)]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun K hK ↦ ?_
      rw [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp hK h), pow_succ]; ring
    · intro A hA B hB hAB
      have := congrArg (fun t ↦ t.erase a) hAB
      simpa [Finset.erase_insert fun h ↦ ha (Finset.mem_powerset.mp hA h),
        Finset.erase_insert fun h ↦ ha (Finset.mem_powerset.mp hB h)] using this
    · rw [Finset.disjoint_left]
      intro K hK hK'
      obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hK'
      exact ha (Finset.mem_powerset.mp hK (Finset.mem_insert_self a L))

private lemma inclusion_exclusion_finset {α E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : Finset α → E) (Γ : Finset α) :
    ∑ I ∈ Γ.powerset, ∑ M ∈ I.powerset, ((-1 : ℂ) ^ (#I - #M)) • f M = f Γ := by
  classical
  have hbij :
      ∑ p ∈ Γ.powerset.sigma (fun I ↦ I.powerset), ((-1 : ℂ) ^ (#p.1 - #p.2)) • f p.2 =
        ∑ q ∈ Γ.powerset.sigma (fun M ↦ (Γ \ M).powerset), ((-1 : ℂ) ^ #q.2) • f q.1 := by
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩) (fun q _ ↦ ⟨q.1 ∪ q.2, q.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨I, M⟩ hp
      obtain ⟨hI, hM⟩ := Finset.mem_sigma.mp hp
      rw [Finset.mem_powerset] at hI hM
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (hM.trans hI),
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hI Subset.rfl)⟩
    · rintro ⟨M, K⟩ hq
      obtain ⟨hM, hK⟩ := Finset.mem_sigma.mp hq
      rw [Finset.mem_powerset] at hM hK
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hM (hK.trans Finset.sdiff_subset)),
        Finset.mem_powerset.mpr Finset.subset_union_left⟩
    · rintro ⟨I, M⟩ hp
      ext : 1 <;> simp [Finset.union_sdiff_of_subset
        (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2)]
    · rintro ⟨M, K⟩ hq
      have hd : Disjoint M K :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).2)
      ext : 1 <;> simp [Finset.union_sdiff_cancel_left hd]
    · rintro ⟨I, M⟩ hp
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2)]
  rw [Finset.sum_sigma', hbij,
    ← Finset.sum_sigma' (s := Γ.powerset) (t := fun M ↦ (Γ \ M).powerset)
      (f := fun M K ↦ ((-1 : ℂ) ^ #K) • f M),
    Finset.sum_eq_single Γ]
  · simp
  · intro M hM hne
    rw [← Finset.sum_smul, sum_powerset_neg_one_pow,
      ite_eq_right fun h ↦ hne (Subset.antisymm (Finset.mem_powerset.mp hM)
        (Finset.sdiff_eq_empty_iff_subset.mp h)), zero_smul]
  · intro h; exact absurd (Finset.mem_powerset.mpr Subset.rfl) h

private lemma exp_neg_beta_H_eq_sum_T_op (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ) (Λ : Finset (Lattice D)) :
    NormedSpace.exp (-(β • H R h v Λ)) =
      ∑ I ∈ (regionInterior R Λ).powerset.attach,
        T_op R h v β I.1 Λ (fun _ hx ↦ (mem_regionInterior.mp
          (Finset.mem_powerset.mp I.2 hx)).2) := by
  let f : Finset (Lattice D) → LocalAlg Λ q := fun M ↦
    if hM : M ⊆ regionInterior R Λ then
      NormedSpace.exp (-(β • (H0 h Λ +
        ∑ x ∈ M.attach,
          TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp (hM x.2)).2 (v x.1))))
    else 0
  have hfΓ : f (regionInterior R Λ) = NormedSpace.exp (-(β • H R h v Λ)) := by
    simp only [f, Subset.rfl, ↓reduceDIte, H_def, V_def]
  rw [← hfΓ, ← inclusion_exclusion_finset f (regionInterior R Λ),
    ← Finset.sum_attach (regionInterior R Λ).powerset]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [T_op_def, ← Finset.sum_attach I.1.powerset]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hMsub : M.1 ⊆ regionInterior R Λ :=
    (Finset.mem_powerset.mp M.2).trans (Finset.mem_powerset.mp I.2)
  simp only [f, hMsub, ↓reduceDIte]

/-- Cluster expansion of `Tr(O exp(-β H_Λ)) / Z^0_Λ` as a sum of observable configuration
weights (`sec:cluster`). -/
theorem sum_obsConfigWeight_eq_trace_div_Z0 [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ Ω : Finset (Lattice D)) (hΩ : Ω ⊆ Λ) (O : LocalAlg Ω q) :
    ∑ I ∈ (regionInterior R Λ).powerset.attach,
        obsConfigWeight R h v β Λ I.1 Ω (Finset.mem_powerset.mp I.2) O =
      (TauCeti.QuantumSpin.inclusion hΩ O * NormedSpace.exp (-(β • H R h v Λ))).trace /
        Z0 h Λ β := by
  rw [exp_neg_beta_H_eq_sum_T_op, Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hI : I.1 ⊆ regionInterior R Λ := Finset.mem_powerset.mp I.2
  set Γ := regionClosure R Λ I.1 ∪ Ω
  have hΓ : Γ ⊆ Λ := Finset.union_subset (regionClosure_subset_left R Λ I.1) hΩ
  have hsubΓ : ∀ x ∈ I.1, latticeBall R x ⊆ Γ := fun _ hx ↦
    (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI hx)).2).trans
      Finset.subset_union_left
  have hO : TauCeti.QuantumSpin.inclusion hΩ O =
      TauCeti.QuantumSpin.inclusion hΓ
        (TauCeti.QuantumSpin.inclusion Finset.subset_union_right O) := by
    rw [TauCeti.QuantumSpin.inclusion_inclusion]
  have hZ0 : Z0 h Λ β = Z0 h Γ β * Z0 h (Λ \ Γ) β := by
    rw [← Z0_union_of_disjoint h Finset.disjoint_sdiff β, Finset.union_sdiff_of_subset hΓ]
  rw [obsConfigWeight_def, T_op_factor_H0 R h v β hsubΓ hΓ, hO, ← mul_assoc, ← map_mul,
    trace_inclusion_mul_inclusion_of_disjoint hΓ Finset.sdiff_subset Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hΓ),
    ← Z0_def, hZ0, mul_div_mul_right _ _ (Z0_ne_zero hh (Λ \ Γ) β)]

/-- Cluster expansion of the partition function ratio `Z_Λ / Z^0_Λ` (`def:confsuppweight`). -/
theorem sum_configWeight_eq_Z_div_Z0 [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ) (Λ : Finset (Lattice D)) :
    ∑ I ∈ (regionInterior R Λ).powerset.attach,
        configWeight R h v β Λ I.1 (Finset.mem_powerset.mp I.2) =
      Z R h v Λ β / Z0 h Λ β := by
  simpa only [configWeight_def, map_one, one_mul, Z_def] using
    sum_obsConfigWeight_eq_trace_div_Z0 R h hh v β Λ ∅ (Finset.empty_subset Λ) (1 : LocalAlg ∅ q)

end ConfigurationWeights

/-! ### 2. Cluster Splitting (`lem:split-two-clusters`) -/

section ClusterSplitting

variable {D q : ℕ}

private lemma not_isRConnectedSets_mono {R : ℕ} {A₁ A₂ B₁ B₂ : Finset (Lattice D)}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h : ¬ IsRConnectedSets R A₂ B₂) :
    ¬ IsRConnectedSets R A₁ B₁ := by
  rw [isRConnectedSets_def] at h ⊢
  rintro ⟨x, hx, y, hy, hxy⟩
  exact h ⟨x, hA hx, y, hB hy, hxy⟩

/-- Factorization of observable configuration weights across two non-`R`-connected regions
(`lem:split-two-clusters`, `eq:clustersplit`). -/
theorem lem_split_two_clusters (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ : Finset (Lattice D)) {I₁ I₂ Ω₁ Ω₂ : Finset (Lattice D)}
    (hI₁ : I₁ ⊆ regionInterior R Λ) (hI₂ : I₂ ⊆ regionInterior R Λ)
    (hsep : ¬ IsRConnectedSets R (I₁ ∪ Ω₁) (I₂ ∪ Ω₂))
    (O₁ : LocalAlg Ω₁ q) (O₂ : LocalAlg Ω₂ q) :
    obsConfigWeight R h v β Λ (I₁ ∪ I₂) (Ω₁ ∪ Ω₂) (Finset.union_subset hI₁ hI₂)
        (TauCeti.QuantumSpin.inclusion Finset.subset_union_left O₁ *
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₂) =
      obsConfigWeight R h v β Λ I₁ Ω₁ hI₁ O₁ * obsConfigWeight R h v β Λ I₂ Ω₂ hI₂ O₂ := by
  set Γ₁ := regionClosure R Λ I₁ ∪ Ω₁
  set Γ₂ := regionClosure R Λ I₂ ∪ Ω₂
  have hΓ : Disjoint Γ₁ Γ₂ := not_isRConnectedSets_disjoint_closure_union hsep
  have hΓeq : regionClosure R Λ (I₁ ∪ I₂) ∪ (Ω₁ ∪ Ω₂) = Γ₁ ∪ Γ₂ := by
    rw [regionClosure_union]; ext x; simp only [Γ₁, Γ₂, Finset.mem_union]; tauto
  have hsub₁ : ∀ x ∈ I₁, latticeBall R x ⊆ Γ₁ := fun _ hx ↦
    (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI₁ hx)).2).trans
      Finset.subset_union_left
  have hsub₂ : ∀ x ∈ I₂, latticeBall R x ⊆ Γ₂ := fun _ hx ↦
    (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI₂ hx)).2).trans
      Finset.subset_union_left
  rw [obsConfigWeight_def, obsConfigWeight_def, obsConfigWeight_def]
  have hcast : ∀ (S T : Finset (Lattice D)) (heq : S = T) (hΩ : Ω₁ ∪ Ω₂ ⊆ S)
      (hS : ∀ x ∈ I₁ ∪ I₂, latticeBall R x ⊆ S),
      (TauCeti.QuantumSpin.inclusion hΩ
          (TauCeti.QuantumSpin.inclusion Finset.subset_union_left O₁ *
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₂) *
        T_op R h v β (I₁ ∪ I₂) S hS).trace / Z0 h S β =
      (TauCeti.QuantumSpin.inclusion (heq ▸ hΩ)
          (TauCeti.QuantumSpin.inclusion Finset.subset_union_left O₁ *
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₂) *
        T_op R h v β (I₁ ∪ I₂) T (heq ▸ hS)).trace / Z0 h T β := by rintro S _ rfl _ _; rfl
  rw [hcast _ _ hΓeq]
  set A₁ : LocalAlg Γ₁ q := TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₁
  set A₂ : LocalAlg Γ₂ q := TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₂
  set T₁ : LocalAlg Γ₁ q := T_op R h v β I₁ Γ₁ hsub₁
  set T₂ : LocalAlg Γ₂ q := T_op R h v β I₂ Γ₂ hsub₂
  have hO : TauCeti.QuantumSpin.inclusion (hΓeq ▸ Finset.subset_union_right)
        (TauCeti.QuantumSpin.inclusion Finset.subset_union_left O₁ *
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₂) =
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left A₁ *
        TauCeti.QuantumSpin.inclusion Finset.subset_union_right A₂ := by
    simp only [A₁, A₂, map_mul, TauCeti.QuantumSpin.inclusion_inclusion]
  have hcomm : Commute (TauCeti.QuantumSpin.inclusion Finset.subset_union_right A₂)
      (TauCeti.QuantumSpin.inclusion Finset.subset_union_left T₁) :=
    TauCeti.QuantumSpin.commute_inclusion_inclusion Finset.subset_union_right
      Finset.subset_union_left hΓ.symm A₂ T₁
  have hmul :
      (TauCeti.QuantumSpin.inclusion Finset.subset_union_left A₁ *
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right A₂) *
        (TauCeti.QuantumSpin.inclusion Finset.subset_union_left T₁ *
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right T₂) =
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left (A₁ * T₁) *
        TauCeti.QuantumSpin.inclusion Finset.subset_union_right (A₂ * T₂) := by
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (TauCeti.QuantumSpin.inclusion _ A₂),
      hcomm.eq, mul_assoc, ← mul_assoc]
  rw [hO, T_op_union_of_disjoint R h v β hsub₁ hsub₂ hΓ, hmul,
    trace_inclusion_mul_inclusion_of_disjoint Finset.subset_union_left Finset.subset_union_right
      hΓ rfl,
    Z0_union_of_disjoint h hΓ β, mul_div_mul_comm]

/-- Splitting off a non-`R`-connected configuration `I₂` with no observable insertion. -/
theorem obsConfigWeight_union_right (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ : Finset (Lattice D)) {I₁ I₂ Ω : Finset (Lattice D)}
    (hI₁ : I₁ ⊆ regionInterior R Λ) (hI₂ : I₂ ⊆ regionInterior R Λ)
    (hsep : ¬ IsRConnectedSets R (I₁ ∪ Ω) I₂) (O : LocalAlg Ω q) :
    obsConfigWeight R h v β Λ (I₁ ∪ I₂) Ω (Finset.union_subset hI₁ hI₂) O =
      obsConfigWeight R h v β Λ I₁ Ω hI₁ O * configWeight R h v β Λ I₂ hI₂ := by
  have hsplit := lem_split_two_clusters R h v β Λ hI₁ hI₂ (by simpa using hsep) O (1 : LocalAlg ∅ q)
  rw [map_one, mul_one, ← configWeight_def,
    obsConfigWeight_inclusion_eq R h v β Λ (I₁ ∪ I₂) (Finset.union_empty Ω).symm] at hsplit
  exact hsplit

/-- Splitting an observable configuration weight along a supercluster `S₁` containing `Ω`. -/
theorem obsConfigWeight_split_supercluster (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ : Finset (Lattice D)) {I Ω S S₁ : Finset (Lattice D)}
    (hI : I ⊆ regionInterior R Λ) (hIS : I ⊆ S) (hΩS₁ : Ω ⊆ S₁)
    (hsep : ¬ IsRConnectedSets R S₁ (S \ S₁)) (O : LocalAlg Ω q) :
    obsConfigWeight R h v β Λ I Ω hI O =
      obsConfigWeight R h v β Λ (I ∩ S₁) Ω (Finset.inter_subset_left.trans hI) O *
        configWeight R h v β Λ (I \ S₁) (Finset.sdiff_subset.trans hI) := by
  rw [obsConfigWeight_congr_I R h v β Λ (inter_union_sdiff_eq I S₁).symm hI
    (Finset.union_subset (Finset.inter_subset_left.trans hI) (Finset.sdiff_subset.trans hI)) O]
  exact obsConfigWeight_union_right R h v β Λ (Finset.inter_subset_left.trans hI)
    (Finset.sdiff_subset.trans hI)
    (not_isRConnectedSets_mono (Finset.union_subset Finset.inter_subset_right hΩS₁)
      (Finset.sdiff_subset_sdiff hIS Subset.rfl) hsep) O

/-- Splitting a configuration weight along a supercluster `S₁`. -/
theorem configWeight_split_supercluster (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ : Finset (Lattice D)) {I S S₁ : Finset (Lattice D)}
    (hI : I ⊆ regionInterior R Λ) (hIS : I ⊆ S)
    (hsep : ¬ IsRConnectedSets R S₁ (S \ S₁)) :
    configWeight R h v β Λ I hI =
      configWeight R h v β Λ (I ∩ S₁) (Finset.inter_subset_left.trans hI) *
        configWeight R h v β Λ (I \ S₁) (Finset.sdiff_subset.trans hI) :=
  obsConfigWeight_split_supercluster R h v β Λ hI hIS (Finset.empty_subset _) hsep 1

/-- Splitting a product observable `A * B` when `X ⊆ S₁` and `Y ⊆ S \ S₁` lie in
non-`R`-connected parts of `S`. -/
theorem obsConfigWeight_split_two_superclusters (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ : Finset (Lattice D)) {I X Y S S₁ : Finset (Lattice D)}
    (hI : I ⊆ regionInterior R Λ) (hIS : I ⊆ S) (hXS₁ : X ⊆ S₁) (hYS : Y ⊆ S \ S₁)
    (hsep : ¬ IsRConnectedSets R S₁ (S \ S₁)) (A : LocalAlg X q) (B : LocalAlg Y q) :
    obsConfigWeight R h v β Λ I (X ∪ Y) hI
        (TauCeti.QuantumSpin.inclusion Finset.subset_union_left A *
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right B) =
      obsConfigWeight R h v β Λ (I ∩ S₁) X (Finset.inter_subset_left.trans hI) A *
        obsConfigWeight R h v β Λ (I \ S₁) Y (Finset.sdiff_subset.trans hI) B := by
  rw [obsConfigWeight_congr_I R h v β Λ (inter_union_sdiff_eq I S₁).symm hI
    (Finset.union_subset (Finset.inter_subset_left.trans hI) (Finset.sdiff_subset.trans hI))]
  exact lem_split_two_clusters R h v β Λ (Finset.inter_subset_left.trans hI)
    (Finset.sdiff_subset.trans hI)
    (not_isRConnectedSets_mono (Finset.union_subset Finset.inter_subset_right hXS₁)
      (Finset.union_subset (Finset.sdiff_subset_sdiff hIS Subset.rfl) hYS) hsep) A B

end ClusterSplitting

/-! ### 3. Superclusters (`defn:supercluster`) -/

section Superclusters

variable {D : ℕ}

/-- The `R`-connected component of `x` in `S`. -/
noncomputable def rConnComponent (R : ℕ) (S : Finset (Lattice D)) (x : Lattice D) :
    Finset (Lattice D) := by
  classical
  exact S.filter fun y ↦ ∃ (hx : x ∈ S) (hy : y ∈ S),
    ((rConnGraph R).induce (S : Set (Lattice D))).Reachable ⟨x, hx⟩ ⟨y, hy⟩

/-- Membership characterization of `rConnComponent`. -/
@[simp]
theorem mem_rConnComponent {R : ℕ} {S : Finset (Lattice D)} {x y : Lattice D} :
    y ∈ rConnComponent R S x ↔
      ∃ (hx : x ∈ S) (hy : y ∈ S),
        ((rConnGraph R).induce (S : Set (Lattice D))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  simp only [rConnComponent, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨_, hy, _⟩; exact hy

/-- Every `R`-connected component of `S` is a subset of `S`. -/
theorem rConnComponent_subset (R : ℕ) (S : Finset (Lattice D)) (x : Lattice D) :
    rConnComponent R S x ⊆ S := fun _ hy ↦ (mem_rConnComponent.mp hy).2.1

/-- Any element `x ∈ S` belongs to its own `R`-connected component. -/
theorem mem_rConnComponent_self {R : ℕ} {S : Finset (Lattice D)} {x : Lattice D} (hx : x ∈ S) :
    x ∈ rConnComponent R S x :=
  mem_rConnComponent.mpr ⟨hx, hx, SimpleGraph.Reachable.refl _⟩

/-- Elements in the same `R`-connected component determine the same component. -/
theorem rConnComponent_eq_of_mem {R : ℕ} {S : Finset (Lattice D)} {x y : Lattice D}
    (hxy : y ∈ rConnComponent R S x) : rConnComponent R S y = rConnComponent R S x := by
  obtain ⟨hx, hy, hr⟩ := mem_rConnComponent.mp hxy
  ext z; simp only [mem_rConnComponent]
  exact ⟨fun ⟨_, hz, hrz⟩ ↦ ⟨hx, hz, hr.trans hrz⟩,
    fun ⟨_, hz, hrz⟩ ↦ ⟨hy, hz, hr.symm.trans hrz⟩⟩

private lemma reachable_induce_of_subset {R : ℕ} {X S : Finset (Lattice D)} (hXS : X ⊆ S)
    {a b : (X : Set (Lattice D))}
    (hr : ((rConnGraph R).induce (X : Set (Lattice D))).Reachable a b) :
    ((rConnGraph R).induce (S : Set (Lattice D))).Reachable ⟨a.1, hXS a.2⟩ ⟨b.1, hXS b.2⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj _ ih =>
    have hadj' : ((rConnGraph R).induce (S : Set (Lattice D))).Adj ⟨u.1, hXS u.2⟩ ⟨v.1, hXS v.2⟩ :=
      hadj
    exact hadj'.reachable.trans ih

private lemma reachable_rConnComponent_of_walk {R : ℕ} {S : Finset (Lattice D)} {x : Lattice D}
    {a b : (S : Set (Lattice D))}
    (p : ((rConnGraph R).induce (S : Set (Lattice D))).Walk a b)
    (ha : a.1 ∈ rConnComponent R S x) :
    ∃ hb : b.1 ∈ rConnComponent R S x,
      ((rConnGraph R).induce (rConnComponent R S x : Set (Lattice D))).Reachable
        ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  induction p with
  | nil => exact ⟨ha, SimpleGraph.Reachable.refl _⟩
  | @cons u v w hadj _ ih =>
    obtain ⟨hx, _, hxu⟩ := mem_rConnComponent.mp ha
    have hv : v.1 ∈ rConnComponent R S x :=
      mem_rConnComponent.mpr ⟨hx, v.2, hxu.trans (SimpleGraph.Adj.reachable hadj)⟩
    obtain ⟨hw, hvw⟩ := ih hv
    have hadj' : ((rConnGraph R).induce (rConnComponent R S x : Set (Lattice D))).Adj
        ⟨u.1, ha⟩ ⟨v.1, hv⟩ := hadj
    exact ⟨hw, hadj'.reachable.trans hvw⟩

/-- Every `R`-connected component is `R`-connected. -/
theorem isRConnected_rConnComponent (R : ℕ) (S : Finset (Lattice D)) (x : Lattice D) :
    IsRConnected R (rConnComponent R S x) := by
  by_cases hne : (rConnComponent R S x).Nonempty
  · rw [isRConnected_iff_simpleGraph_connected hne]
    have : Nonempty (rConnComponent R S x : Set (Lattice D)) := hne.to_subtype
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨hx, haS, hxa⟩ := mem_rConnComponent.mp a.2
    obtain ⟨_, hbS, hxb⟩ := mem_rConnComponent.mp b.2
    obtain ⟨p⟩ := hxa.symm.trans hxb
    exact (reachable_rConnComponent_of_walk p a.2).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact isRConnected_empty R

/-- An `R`-connected component is not `R`-connected to its complement in `S`. -/
theorem not_isRConnectedSets_rConnComponent_sdiff (R : ℕ) (S : Finset (Lattice D)) (x : Lattice D) :
    ¬ IsRConnectedSets R (rConnComponent R S x) (S \ rConnComponent R S x) := by
  rw [isRConnectedSets_def]
  rintro ⟨y, hy, z, hz, hyz⟩
  obtain ⟨hxS, hyS, hxy⟩ := mem_rConnComponent.mp hy
  obtain ⟨hzS, hznot⟩ := Finset.mem_sdiff.mp hz
  have hne : y ≠ z := fun heq ↦ hznot (heq ▸ hy)
  have hadj : ((rConnGraph R).induce (S : Set (Lattice D))).Adj ⟨y, hyS⟩ ⟨z, hzS⟩ :=
    rConnGraph_adj.mpr ⟨hne, isRConnectedPair_iff_l1Dist_le.mp hyz⟩
  exact hznot (mem_rConnComponent.mpr ⟨hxS, hzS, hxy.trans hadj.reachable⟩)

/-- Any `R`-connected subset `X ⊆ S` containing `x` lies inside `rConnComponent R S x`. -/
theorem rConnComponent_subset_of_isRConnected {R : ℕ} {X S : Finset (Lattice D)}
    (hXS : X ⊆ S) (hX : IsRConnected R X) {x : Lattice D} (hx : x ∈ X) :
    X ⊆ rConnComponent R S x := fun y hy ↦
  mem_rConnComponent.mpr ⟨hXS hx, hXS hy,
    reachable_induce_of_subset hXS
      (((isRConnected_iff_simpleGraph_connected ⟨x, hx⟩).mp hX).preconnected ⟨x, hx⟩ ⟨y, hy⟩)⟩

/-- The supercluster decomposition of `S` into maximally `R`-connected components
(`defn:supercluster`). -/
noncomputable def superclusters (R : ℕ) (S : Finset (Lattice D)) : Finset (Finset (Lattice D)) :=
  S.image (rConnComponent R S)

/-- Definitional expansion of `superclusters`. -/
theorem superclusters_def (R : ℕ) (S : Finset (Lattice D)) :
    superclusters R S = S.image (rConnComponent R S) := (rfl)

/-- Membership characterization of `superclusters`. -/
theorem mem_superclusters_iff {R : ℕ} {S C : Finset (Lattice D)} :
    C ∈ superclusters R S ↔ ∃ x ∈ S, rConnComponent R S x = C := Finset.mem_image

/-- Every supercluster of `S` is a subset of `S`. -/
theorem subset_of_mem_superclusters {R : ℕ} {S C : Finset (Lattice D)}
    (hC : C ∈ superclusters R S) : C ⊆ S := by
  obtain ⟨x, _, rfl⟩ := mem_superclusters_iff.mp hC; exact rConnComponent_subset R S x

/-- Every supercluster of `S` is nonempty. -/
theorem nonempty_of_mem_superclusters {R : ℕ} {S C : Finset (Lattice D)}
    (hC : C ∈ superclusters R S) : C.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := mem_superclusters_iff.mp hC; exact ⟨x, mem_rConnComponent_self hx⟩

/-- Every supercluster is `R`-connected. -/
theorem isRConnected_of_mem_superclusters {R : ℕ} {S C : Finset (Lattice D)}
    (hC : C ∈ superclusters R S) : IsRConnected R C := by
  obtain ⟨x, _, rfl⟩ := mem_superclusters_iff.mp hC; exact isRConnected_rConnComponent R S x

/-- A supercluster is not `R`-connected to its complement in `S`. -/
theorem not_isRConnectedSets_of_mem_superclusters_sdiff {R : ℕ} {S C : Finset (Lattice D)}
    (hC : C ∈ superclusters R S) : ¬ IsRConnectedSets R C (S \ C) := by
  obtain ⟨x, _, rfl⟩ := mem_superclusters_iff.mp hC
  exact not_isRConnectedSets_rConnComponent_sdiff R S x

/-- Distinct superclusters are not `R`-connected to each other. -/
theorem not_isRConnectedSets_of_mem_superclusters_ne {R : ℕ} {S C₁ C₂ : Finset (Lattice D)}
    (hC₁ : C₁ ∈ superclusters R S) (hC₂ : C₂ ∈ superclusters R S) (hne : C₁ ≠ C₂) :
    ¬ IsRConnectedSets R C₁ C₂ := by
  obtain ⟨x, _, rfl⟩ := mem_superclusters_iff.mp hC₁
  obtain ⟨y, _, rfl⟩ := mem_superclusters_iff.mp hC₂
  rw [isRConnectedSets_def]
  rintro ⟨u, hu, v, hv, huv⟩
  have hvx : v ∈ rConnComponent R S x := by
    by_cases heq : u = v
    · exact heq ▸ hu
    · obtain ⟨hxS, huS, hxu⟩ := mem_rConnComponent.mp hu
      have hvS : v ∈ S := rConnComponent_subset R S y hv
      have hadj : ((rConnGraph R).induce (S : Set (Lattice D))).Adj ⟨u, huS⟩ ⟨v, hvS⟩ :=
        rConnGraph_adj.mpr ⟨heq, isRConnectedPair_iff_l1Dist_le.mp huv⟩
      exact mem_rConnComponent.mpr ⟨hxS, hvS, hxu.trans hadj.reachable⟩
  exact hne ((rConnComponent_eq_of_mem hvx).symm.trans (rConnComponent_eq_of_mem hv))

/-- The union of all superclusters of `S` recovers `S`. -/
theorem biUnion_superclusters_eq (R : ℕ) (S : Finset (Lattice D)) :
    (superclusters R S).biUnion id = S := by
  ext x; simp only [Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨_, hC, hxC⟩ ↦ subset_of_mem_superclusters hC hxC,
    fun hx ↦ ⟨rConnComponent R S x, mem_superclusters_iff.mpr ⟨x, hx, rfl⟩,
      mem_rConnComponent_self hx⟩⟩

private lemma walk_mem_of_not_isRConnectedSets {R : ℕ} {S C : Finset (Lattice D)}
    (hsep : ¬ IsRConnectedSets R C (S \ C)) {a b : (S : Set (Lattice D))}
    (p : ((rConnGraph R).induce (S : Set (Lattice D))).Walk a b) (ha : a.1 ∈ C) :
    b.1 ∈ C := by
  induction p with
  | nil => exact ha
  | @cons u v w hadj _ ih =>
    have hvC : v.1 ∈ C := by
      by_contra hvnot
      exact hsep ((isRConnectedSets_def _ _ _).mpr ⟨u.1, ha, v.1,
        Finset.mem_sdiff.mpr ⟨v.2, hvnot⟩,
        isRConnectedPair_iff_l1Dist_le.mpr (rConnGraph_adj.mp hadj).2⟩)
    exact ih hvC

/-- A nonempty subset `C ⊆ S` is a supercluster of `S` if and only if it is `R`-connected and
not `R`-connected to `S \ C`. -/
theorem mem_superclusters_iff_of_subset {R : ℕ} {S C : Finset (Lattice D)}
    (hCne : C.Nonempty) (hCS : C ⊆ S) :
    C ∈ superclusters R S ↔ IsRConnected R C ∧ ¬ IsRConnectedSets R C (S \ C) := by
  refine ⟨fun hC ↦ ⟨isRConnected_of_mem_superclusters hC,
      not_isRConnectedSets_of_mem_superclusters_sdiff hC⟩, fun ⟨hCconn, hsep⟩ ↦ ?_⟩
  obtain ⟨x, hxC⟩ := hCne
  refine mem_superclusters_iff.mpr ⟨x, hCS hxC, Subset.antisymm (fun y hy ↦ ?_)
    (rConnComponent_subset_of_isRConnected hCS hCconn hxC)⟩
  obtain ⟨_, _, ⟨p⟩⟩ := mem_rConnComponent.mp hy
  exact walk_mem_of_not_isRConnectedSets hsep p hxC

/-- The event that `X` and `Y` lie in the same supercluster of `S`. -/
def InSameSupercluster (R : ℕ) (S X Y : Finset (Lattice D)) : Prop :=
  ∃ S₀ ∈ superclusters R S, X ⊆ S₀ ∧ Y ⊆ S₀

/-- Definitional expansion of `InSameSupercluster`. -/
theorem inSameSupercluster_def (R : ℕ) (S X Y : Finset (Lattice D)) :
    InSameSupercluster R S X Y ↔ ∃ S₀ ∈ superclusters R S, X ⊆ S₀ ∧ Y ⊆ S₀ := Iff.rfl

/-- Canonical decidability of `InSameSupercluster` via finite quantification over
`superclusters R S`. -/
noncomputable instance instDecidableInSameSupercluster (R : ℕ) (S X Y : Finset (Lattice D)) :
    Decidable (InSameSupercluster R S X Y) :=
  decidable_of_iff (∃ S₀ ∈ superclusters R S, X ⊆ S₀ ∧ Y ⊆ S₀) (inSameSupercluster_def R S X Y).symm

/-- For nonempty `R`-connected `X ⊆ S`, `X` and `Y` share a supercluster of `S` if and only if
every point of `Y` lies in the `R`-connected component of every point of `X`. -/
theorem inSameSupercluster_iff_forall_mem_rConnComponent {R : ℕ} {S X Y : Finset (Lattice D)}
    (hX : X.Nonempty) (hXS : X ⊆ S) (hXconn : IsRConnected R X) :
    InSameSupercluster R S X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, y ∈ rConnComponent R S x := by
  rw [inSameSupercluster_def]
  constructor
  · rintro ⟨S₀, hS₀, hXS₀, hYS₀⟩ x hx y hy
    obtain ⟨z, _, rfl⟩ := mem_superclusters_iff.mp hS₀
    rw [rConnComponent_eq_of_mem (hXS₀ hx)]; exact hYS₀ hy
  · intro hall
    obtain ⟨x₀, hx₀⟩ := hX
    exact ⟨rConnComponent R S x₀, mem_superclusters_iff.mpr ⟨x₀, hXS hx₀, rfl⟩,
      rConnComponent_subset_of_isRConnected hXS hXconn hx₀, hall x₀ hx₀⟩

/-- When `X` and `Y` are `R`-connected subsets of `S` not in the same supercluster, `Y` lies
outside the supercluster `rConnComponent R S x₀` containing `X`. -/
theorem subset_sdiff_rConnComponent_of_not_inSameSupercluster {R : ℕ} {S X Y : Finset (Lattice D)}
    (hXS : X ⊆ S) (hYS : Y ⊆ S) (hXconn : IsRConnected R X) (hYconn : IsRConnected R Y)
    {x₀ : Lattice D} (hx₀ : x₀ ∈ X) (hnot : ¬ InSameSupercluster R S X Y) :
    Y ⊆ S \ rConnComponent R S x₀ := fun _ hy ↦
  Finset.mem_sdiff.mpr ⟨hYS hy, fun hyC ↦ hnot <| (inSameSupercluster_def R S X Y).mpr
    ⟨rConnComponent R S x₀, mem_superclusters_iff.mpr ⟨x₀, hXS hx₀, rfl⟩,
      rConnComponent_subset_of_isRConnected hXS hXconn hx₀,
      rConnComponent_eq_of_mem hyC ▸ rConnComponent_subset_of_isRConnected hYS hYconn hy⟩⟩

/-- When `X` and `Y` are `R`-connected subsets of `S` not in the same supercluster, the
supercluster `rConnComponent R S x₀` containing `X` is not `R`-connected to `Y`. -/
theorem not_isRConnectedSets_rConnComponent_of_not_inSameSupercluster {R : ℕ}
    {S X Y : Finset (Lattice D)} (hXS : X ⊆ S) (hYS : Y ⊆ S)
    (hXconn : IsRConnected R X) (hYconn : IsRConnected R Y)
    {x₀ : Lattice D} (hx₀ : x₀ ∈ X) (hnot : ¬ InSameSupercluster R S X Y) :
    ¬ IsRConnectedSets R (rConnComponent R S x₀) Y :=
  not_isRConnectedSets_mono Subset.rfl
    (subset_sdiff_rConnComponent_of_not_inSameSupercluster hXS hYS hXconn hYconn hx₀ hnot)
    (not_isRConnectedSets_rConnComponent_sdiff R S x₀)

end Superclusters

/-! ### 4. Swapping Cancellation Theorem
(`thm:sum-over-superclusters-with-A-B-in-different-clusters-vanish`) -/

section SwappingTrick

variable {D q : ℕ}

private lemma localAlg_empty_eq_smul_one (A : LocalAlg (D := D) ∅ q) :
    ∃ c : ℂ, A = c • (1 : LocalAlg (D := D) ∅ q) := by
  let σ₀ : (∅ : Finset (Lattice D)) → Fin q := fun x ↦ absurd x.2 (Finset.notMem_empty _)
  refine ⟨A σ₀ σ₀, ?_⟩
  ext σ τ
  have hσ : σ = σ₀ := funext fun x ↦ absurd x.2 (Finset.notMem_empty _)
  have hτ : τ = σ₀ := funext fun x ↦ absurd x.2 (Finset.notMem_empty _)
  subst hσ; subst hτ; simp

/-- Swapping cancellation theorem: the sum over configuration pairs `(I, J)` for which `X` and `Y`
lie in different superclusters of `I ∪ J ∪ X ∪ Y` agrees for `(1, A * B)` and `(A, B)`
(`thm:sum-over-superclusters-with-A-B-in-different-clusters-vanish`). -/
theorem thm_supercluster_swap_cancel (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ X Y : Finset (Lattice D)) (hXconn : IsRConnected R X) (hYconn : IsRConnected R Y)
    (A : LocalAlg X q) (B : LocalAlg Y q) :
    ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
        (fun p ↦ ¬ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) X Y),
        configWeight R h v β Λ p.1.1 (Finset.mem_powerset.mp p.1.2) *
          obsConfigWeight R h v β Λ p.2.1 (X ∪ Y) (Finset.mem_powerset.mp p.2.2)
            (TauCeti.QuantumSpin.inclusion Finset.subset_union_left A *
              TauCeti.QuantumSpin.inclusion Finset.subset_union_right B) =
      ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
          (fun p ↦ ¬ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) X Y),
          obsConfigWeight R h v β Λ p.1.1 X (Finset.mem_powerset.mp p.1.2) A *
            obsConfigWeight R h v β Λ p.2.1 Y (Finset.mem_powerset.mp p.2.2) B := by
  by_cases hX : X.Nonempty
  · by_cases hY : Y.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hX
      set P := (regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach
      set F := P.filter (fun p ↦ ¬ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) X Y)
      let swapFun :
          {I // I ∈ (regionInterior R Λ).powerset} × {J // J ∈ (regionInterior R Λ).powerset} →
          {I // I ∈ (regionInterior R Λ).powerset} × {J // J ∈ (regionInterior R Λ).powerset} :=
        fun p ↦
          let S₁ := rConnComponent R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) x₀
          (⟨(p.2.1 ∩ S₁) ∪ (p.1.1 \ S₁), Finset.mem_powerset.mpr
              (Finset.union_subset (Finset.inter_subset_left.trans (Finset.mem_powerset.mp p.2.2))
                (Finset.sdiff_subset.trans (Finset.mem_powerset.mp p.1.2)))⟩,
           ⟨(p.1.1 ∩ S₁) ∪ (p.2.1 \ S₁), Finset.mem_powerset.mpr
              (Finset.union_subset (Finset.inter_subset_left.trans (Finset.mem_powerset.mp p.1.2))
                (Finset.sdiff_subset.trans (Finset.mem_powerset.mp p.2.2)))⟩)
      have hunion : ∀ p, (swapFun p).1.1 ∪ (swapFun p).2.1 = p.1.1 ∪ p.2.1 := fun p ↦ by
        ext z; simp only [swapFun, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hmem : ∀ p ∈ F, swapFun p ∈ F := fun p hp ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
          Finset.mem_attach _ _⟩, ?_⟩
        rw [hunion p]; exact (Finset.mem_filter.mp hp).2
      have hinv : ∀ p ∈ F, swapFun (swapFun p) = p := fun p _ ↦ by
        have hS₁ : rConnComponent R ((swapFun p).1.1 ∪ (swapFun p).2.1 ∪ X ∪ Y) x₀ =
            rConnComponent R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) x₀ := by rw [hunion p]
        apply Prod.ext <;> apply Subtype.ext <;> ext z <;>
          simp only [swapFun, hS₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] <;> tauto
      refine Finset.sum_bij' (fun p _ ↦ swapFun p) (fun p _ ↦ swapFun p) hmem hmem hinv hinv ?_
      intro p hp
      set I := p.1.1; set J := p.2.1
      have hI : I ⊆ regionInterior R Λ := Finset.mem_powerset.mp p.1.2
      have hJ : J ⊆ regionInterior R Λ := Finset.mem_powerset.mp p.2.2
      set S := I ∪ J ∪ X ∪ Y; set S₁ := rConnComponent R S x₀
      have hIS : I ⊆ S :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hJS : J ⊆ S :=
        Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hXS : X ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
      have hXS₁ : X ⊆ S₁ := rConnComponent_subset_of_isRConnected hXS hXconn hx₀
      have hYS₁ : Y ⊆ S \ S₁ := subset_sdiff_rConnComponent_of_not_inSameSupercluster hXS
        Finset.subset_union_right hXconn hYconn hx₀ (Finset.mem_filter.mp hp).2
      have hsep : ¬ IsRConnectedSets R S₁ (S \ S₁) :=
        not_isRConnectedSets_rConnComponent_sdiff R S x₀
      have hI'_split :
          obsConfigWeight R h v β Λ ((J ∩ S₁) ∪ (I \ S₁)) X
              (Finset.union_subset (Finset.inter_subset_left.trans hJ)
                (Finset.sdiff_subset.trans hI)) A =
            obsConfigWeight R h v β Λ (J ∩ S₁) X (Finset.inter_subset_left.trans hJ) A *
              configWeight R h v β Λ (I \ S₁) (Finset.sdiff_subset.trans hI) :=
        obsConfigWeight_union_right R h v β Λ (Finset.inter_subset_left.trans hJ)
          (Finset.sdiff_subset.trans hI)
          (not_isRConnectedSets_mono (Finset.union_subset Finset.inter_subset_right hXS₁)
            (Finset.sdiff_subset_sdiff hIS Subset.rfl) hsep) A
      have hJ'_split :
          obsConfigWeight R h v β Λ ((I ∩ S₁) ∪ (J \ S₁)) Y
              (Finset.union_subset (Finset.inter_subset_left.trans hI)
                (Finset.sdiff_subset.trans hJ)) B =
            obsConfigWeight R h v β Λ (J \ S₁) Y (Finset.sdiff_subset.trans hJ) B *
              configWeight R h v β Λ (I ∩ S₁) (Finset.inter_subset_left.trans hI) := by
        rw [obsConfigWeight_congr_I R h v β Λ (Finset.union_comm _ _) _
          (Finset.union_subset (Finset.sdiff_subset.trans hJ) (Finset.inter_subset_left.trans hI))]
        exact obsConfigWeight_union_right R h v β Λ (Finset.sdiff_subset.trans hJ)
          (Finset.inter_subset_left.trans hI)
          (not_isRConnectedSets_mono
            (Finset.union_subset (Finset.sdiff_subset_sdiff hJS Subset.rfl) hYS₁)
            Finset.inter_subset_right (isRConnectedSets_comm.not.mp hsep)) B
      dsimp only [swapFun]
      rw [configWeight_split_supercluster R h v β Λ hI hIS hsep,
        obsConfigWeight_split_two_superclusters R h v β Λ hJ hJS hXS₁ hYS₁ hsep A B,
        hI'_split, hJ'_split]
      ring
    · obtain rfl : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
      obtain ⟨c, rfl⟩ := localAlg_empty_eq_smul_one B
      have hswap : ∀ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ
            (regionInterior R Λ).powerset.attach).filter
            (fun p ↦ ¬ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ X ∪ ∅) X ∅),
          (p.2, p.1) ∈ ((regionInterior R Λ).powerset.attach ×ˢ
            (regionInterior R Λ).powerset.attach).filter
            (fun p ↦ ¬ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ X ∪ ∅) X ∅) := fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
          Finset.mem_attach _ _⟩, by
            simpa only [Finset.union_comm p.2.1 p.1.1] using (Finset.mem_filter.mp hp).2⟩
      refine Finset.sum_bij' (fun p _ ↦ (p.2, p.1)) (fun p _ ↦ (p.2, p.1)) hswap hswap
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun p _ ↦ ?_
      dsimp only
      rw [map_smul, map_one, mul_smul_comm, mul_one, obsConfigWeight_smul, obsConfigWeight_smul,
        ← configWeight_def, obsConfigWeight_inclusion_eq R h v β Λ p.2.1
          (Finset.union_empty X).symm (Finset.mem_powerset.mp p.2.2) A]
      ring
  · obtain rfl : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
    obtain ⟨c, rfl⟩ := localAlg_empty_eq_smul_one A
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_one, smul_mul_assoc, one_mul, obsConfigWeight_smul, obsConfigWeight_smul,
      ← configWeight_def, obsConfigWeight_inclusion_eq R h v β Λ p.2.1
        (Finset.empty_union Y).symm (Finset.mem_powerset.mp p.2.2) B]
    ring

end SwappingTrick

/-! ### 5. Supercluster Slice Resummation (`lem:superclust`) -/

section SuperclusterResummation

variable {D q : ℕ}

/-- The slice `𝒞_{I₀, J₀}` of configuration pairs `(I, J)` in `Λ° × Λ°` such that
`S₀ := I₀ ∪ J₀ ∪ U` is a supercluster of `I ∪ J ∪ U` with `I ∩ S₀ = I₀` and `J ∩ S₀ = J₀`. -/
noncomputable def superclusterSlice (R : ℕ) (Λ U I₀ J₀ : Finset (Lattice D)) :
    Finset (Finset (Lattice D) × Finset (Lattice D)) :=
  let S₀ := I₀ ∪ J₀ ∪ U
  ((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter fun p ↦
    S₀ ∈ superclusters R (p.1 ∪ p.2 ∪ U) ∧ p.1 ∩ S₀ = I₀ ∧ p.2 ∩ S₀ = J₀

/-- Definitional expansion of `superclusterSlice`. -/
theorem superclusterSlice_def (R : ℕ) (Λ U I₀ J₀ : Finset (Lattice D)) :
    superclusterSlice R Λ U I₀ J₀ =
      ((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter fun p ↦
        (I₀ ∪ J₀ ∪ U) ∈ superclusters R (p.1 ∪ p.2 ∪ U) ∧
          p.1 ∩ (I₀ ∪ J₀ ∪ U) = I₀ ∧ p.2 ∩ (I₀ ∪ J₀ ∪ U) = J₀ := (rfl)

/-- Every first configuration in `superclusterSlice R Λ U I₀ J₀` lies in `regionInterior R Λ`. -/
theorem mem_superclusterSlice_fst_subset {R : ℕ} {Λ U I₀ J₀ : Finset (Lattice D)}
    {p : Finset (Lattice D) × Finset (Lattice D)} (hp : p ∈ superclusterSlice R Λ U I₀ J₀) :
    p.1 ⊆ regionInterior R Λ :=
  Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1

/-- Every second configuration in `superclusterSlice R Λ U I₀ J₀` lies in `regionInterior R Λ`. -/
theorem mem_superclusterSlice_snd_subset {R : ℕ} {Λ U I₀ J₀ : Finset (Lattice D)}
    {p : Finset (Lattice D) × Finset (Lattice D)} (hp : p ∈ superclusterSlice R Λ U I₀ J₀) :
    p.2 ⊆ regionInterior R Λ :=
  Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2

private lemma mem_superclusterSlice_inter_fst {R : ℕ} {Λ U I₀ J₀ : Finset (Lattice D)}
    {p : Finset (Lattice D) × Finset (Lattice D)} (hp : p ∈ superclusterSlice R Λ U I₀ J₀) :
    p.1 ∩ (I₀ ∪ J₀ ∪ U) = I₀ := by
  rw [superclusterSlice_def, Finset.mem_filter] at hp; exact hp.2.2.1

private lemma mem_superclusterSlice_inter_snd {R : ℕ} {Λ U I₀ J₀ : Finset (Lattice D)}
    {p : Finset (Lattice D) × Finset (Lattice D)} (hp : p ∈ superclusterSlice R Λ U I₀ J₀) :
    p.2 ∩ (I₀ ∪ J₀ ∪ U) = J₀ := by
  rw [superclusterSlice_def, Finset.mem_filter] at hp; exact hp.2.2.2

private lemma not_isRConnectedSets_of_subset_interior_sdiff_closure {R : ℕ}
    {Λ S₀ K : Finset (Lattice D)} (hK : K ⊆ regionInterior R (Λ \ regionClosure R Λ S₀)) :
    ¬ IsRConnectedSets R S₀ K := by
  rw [isRConnectedSets_def]
  rintro ⟨y, hy, x, hx, hyx⟩
  exact (mem_regionInterior_sdiff_closure_iff.mp (hK hx)).2
    ((isRConnectedSets_def _ _ _).mpr
      ⟨x, Finset.mem_singleton_self x, y, hy, isRConnectedPair_symm hyx⟩)

/-- Characterization of `superclusterSlice R Λ U I₀ J₀` as pairs `(I₀ ∪ I', J₀ ∪ J')` with
`I', J' ⊆ (Λ \ \overline{S₀})°`. -/
theorem mem_superclusterSlice_iff {R : ℕ} {Λ U I₀ J₀ I J : Finset (Lattice D)}
    (hI₀ : I₀ ⊆ regionInterior R Λ) (hJ₀ : J₀ ⊆ regionInterior R Λ)
    (hS₀ne : (I₀ ∪ J₀ ∪ U).Nonempty) (hS₀conn : IsRConnected R (I₀ ∪ J₀ ∪ U)) :
    (I, J) ∈ superclusterSlice R Λ U I₀ J₀ ↔
      ∃ I' J', I' ⊆ regionInterior R (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U)) ∧
        J' ⊆ regionInterior R (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U)) ∧
        I = I₀ ∪ I' ∧ J = J₀ ∪ J' := by
  set S₀ := I₀ ∪ J₀ ∪ U
  rw [superclusterSlice_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powerset, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hI, hJ⟩, hS₀mem, hIint, hJint⟩
    have hsep := not_isRConnectedSets_of_mem_superclusters_sdiff hS₀mem
    refine ⟨I \ S₀, J \ S₀, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hxI, hxnot⟩ := Finset.mem_sdiff.mp hx
      refine mem_regionInterior_sdiff_closure_iff.mpr ⟨hI hxI, fun hconn ↦ ?_⟩
      exact not_isRConnectedSets_mono Subset.rfl
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hxI), hxnot⟩))
        hsep (isRConnectedSets_comm.mp hconn)
    · intro x hx
      obtain ⟨hxJ, hxnot⟩ := Finset.mem_sdiff.mp hx
      refine mem_regionInterior_sdiff_closure_iff.mpr ⟨hJ hxJ, fun hconn ↦ ?_⟩
      exact not_isRConnectedSets_mono Subset.rfl
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hxJ), hxnot⟩))
        hsep (isRConnectedSets_comm.mp hconn)
    · rw [← hIint, inter_union_sdiff_eq]
    · rw [← hJint, inter_union_sdiff_eq]
  · rintro ⟨I', J', hI', hJ', rfl, rfl⟩
    have hsubΛ : regionInterior R (Λ \ regionClosure R Λ S₀) ⊆ regionInterior R Λ :=
      regionInterior_mono R Finset.sdiff_subset
    have hsepIJ : ¬ IsRConnectedSets R S₀ (I' ∪ J') :=
      not_isRConnectedSets_of_subset_interior_sdiff_closure (Finset.union_subset hI' hJ')
    have hdisj : Disjoint S₀ (I' ∪ J') := not_isRConnectedSets_disjoint hsepIJ
    have hI₀S₀ : I₀ ⊆ S₀ := Finset.subset_union_left.trans Finset.subset_union_left
    have hJ₀S₀ : J₀ ⊆ S₀ := Finset.subset_union_right.trans Finset.subset_union_left
    have hunion : (I₀ ∪ I') ∪ (J₀ ∪ J') ∪ U = S₀ ∪ (I' ∪ J') := by
      ext z; simp only [S₀, Finset.mem_union]; tauto
    refine ⟨⟨Finset.union_subset hI₀ (hI'.trans hsubΛ),
        Finset.union_subset hJ₀ (hJ'.trans hsubΛ)⟩, ?_, ?_, ?_⟩
    · refine (mem_superclusters_iff_of_subset hS₀ne
        (hunion.symm ▸ Finset.subset_union_left)).mpr ⟨hS₀conn, ?_⟩
      rwa [hunion, Finset.union_sdiff_cancel_left hdisj]
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hI₀S₀,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right Finset.subset_union_left).symm,
        Finset.union_empty]
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hJ₀S₀,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right Finset.subset_union_right).symm,
        Finset.union_empty]

private lemma union_sdiff_eq_right_of_interior_sdiff {R : ℕ} {Λ S₀ A K : Finset (Lattice D)}
    (hA : A ⊆ S₀) (hK : K ⊆ regionInterior R (Λ \ regionClosure R Λ S₀)) :
    (A ∪ K) \ S₀ = K := by
  have hKd : Disjoint K S₀ :=
    (not_isRConnectedSets_disjoint (not_isRConnectedSets_of_subset_interior_sdiff_closure hK)).symm
  rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hA, Finset.empty_union,
    Finset.sdiff_eq_self_of_disjoint hKd]

private lemma obsConfigWeight_factor_sdiff (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {Λ S₀ Ω A I : Finset (Lattice D)} (hA : A ⊆ regionInterior R Λ) (hAS₀ : A ⊆ S₀)
    (hΩS₀ : Ω ⊆ S₀) (hI : I ⊆ regionInterior R Λ) (hIint : I ∩ S₀ = A)
    (hI' : I \ S₀ ⊆ regionInterior R (Λ \ regionClosure R Λ S₀)) (O : LocalAlg Ω q) :
    obsConfigWeight R h v β Λ I Ω hI O =
      obsConfigWeight R h v β Λ A Ω hA O *
        configWeight R h v β (Λ \ regionClosure R Λ S₀) (I \ S₀) hI' := by
  have hsubΛ : regionInterior R (Λ \ regionClosure R Λ S₀) ⊆ regionInterior R Λ :=
    regionInterior_mono R Finset.sdiff_subset
  have hIeq : I = A ∪ (I \ S₀) :=
    (inter_union_sdiff_eq I S₀).symm.trans (congrArg (· ∪ (I \ S₀)) hIint)
  have hsep : ¬ IsRConnectedSets R (A ∪ Ω) (I \ S₀) :=
    not_isRConnectedSets_mono (Finset.union_subset hAS₀ hΩS₀) Subset.rfl
      (not_isRConnectedSets_of_subset_interior_sdiff_closure hI')
  rw [obsConfigWeight_congr_I R h v β Λ hIeq hI (Finset.union_subset hA (hI'.trans hsubΛ)),
    obsConfigWeight_union_right R h v β Λ hA (hI'.trans hsubΛ) hsep O,
    configWeight_eq_of_subset_interior R h v β (hI'.trans hsubΛ) hI']

/-- Generalized supercluster slice resummation (`lem:superclust`) for two possibly distinct
interactions `v₁, v₂` and observables `O₁ ∈ LocalAlg Ω₁ q`, `O₂ ∈ LocalAlg Ω₂ q` supported
inside `U`. -/
theorem lem_superclust_two [NeZero q] (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (hh : ∀ x, (h x).IsHermitian)
    (v₁ v₂ : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ U Ω₁ Ω₂ I₀ J₀ : Finset (Lattice D))
    (hΩ₁ : Ω₁ ⊆ U) (hΩ₂ : Ω₂ ⊆ U)
    (hI₀ : I₀ ⊆ regionInterior R Λ) (hJ₀ : J₀ ⊆ regionInterior R Λ)
    (hS₀ne : (I₀ ∪ J₀ ∪ U).Nonempty) (hS₀conn : IsRConnected R (I₀ ∪ J₀ ∪ U))
    (O₁ : LocalAlg Ω₁ q) (O₂ : LocalAlg Ω₂ q) :
    ∑ p ∈ (superclusterSlice R Λ U I₀ J₀).attach,
        obsConfigWeight R h v₁ β Λ p.1.1 Ω₁ (mem_superclusterSlice_fst_subset p.2) O₁ *
          obsConfigWeight R h v₂ β Λ p.1.2 Ω₂ (mem_superclusterSlice_snd_subset p.2) O₂ =
      obsConfigWeight R h v₁ β Λ I₀ Ω₁ hI₀ O₁ * obsConfigWeight R h v₂ β Λ J₀ Ω₂ hJ₀ O₂ *
        (Z R h v₁ (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U)) β /
          Z0 h (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U)) β) *
        (Z R h v₂ (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U)) β /
          Z0 h (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U)) β) := by
  set S₀ := I₀ ∪ J₀ ∪ U
  set Λ' := Λ \ regionClosure R Λ S₀
  have hI₀S₀ : I₀ ⊆ S₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have hJ₀S₀ : J₀ ⊆ S₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have hmem_sdiff : ∀ p : {p // p ∈ superclusterSlice R Λ U I₀ J₀},
      p.1.1 \ S₀ ⊆ regionInterior R Λ' ∧ p.1.2 \ S₀ ⊆ regionInterior R Λ' := fun p ↦ by
    obtain ⟨I', J', hI', hJ', hIeq, hJeq⟩ :=
      (mem_superclusterSlice_iff hI₀ hJ₀ hS₀ne hS₀conn).mp p.2
    exact ⟨(hIeq.symm ▸ union_sdiff_eq_right_of_interior_sdiff hI₀S₀ hI').symm ▸ hI',
      (hJeq.symm ▸ union_sdiff_eq_right_of_interior_sdiff hJ₀S₀ hJ').symm ▸ hJ'⟩
  have hbij :
      ∑ p ∈ (superclusterSlice R Λ U I₀ J₀).attach,
          obsConfigWeight R h v₁ β Λ p.1.1 Ω₁ (mem_superclusterSlice_fst_subset p.2) O₁ *
            obsConfigWeight R h v₂ β Λ p.1.2 Ω₂ (mem_superclusterSlice_snd_subset p.2) O₂ =
        ∑ q ∈ (regionInterior R Λ').powerset.attach ×ˢ (regionInterior R Λ').powerset.attach,
          (obsConfigWeight R h v₁ β Λ I₀ Ω₁ hI₀ O₁ *
              obsConfigWeight R h v₂ β Λ J₀ Ω₂ hJ₀ O₂) *
            (configWeight R h v₁ β Λ' q.1.1 (Finset.mem_powerset.mp q.1.2) *
              configWeight R h v₂ β Λ' q.2.1 (Finset.mem_powerset.mp q.2.2)) := by
    refine Finset.sum_bij'
      (fun p _ ↦ (⟨p.1.1 \ S₀, Finset.mem_powerset.mpr (hmem_sdiff p).1⟩,
        ⟨p.1.2 \ S₀, Finset.mem_powerset.mpr (hmem_sdiff p).2⟩))
      (fun q _ ↦ ⟨(I₀ ∪ q.1.1, J₀ ∪ q.2.1),
        (mem_superclusterSlice_iff hI₀ hJ₀ hS₀ne hS₀conn).mpr
          ⟨q.1.1, q.2.1, Finset.mem_powerset.mp q.1.2, Finset.mem_powerset.mp q.2.2, rfl, rfl⟩⟩)
      (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩)
      (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
    · intro p _
      apply Subtype.ext; apply Prod.ext <;> dsimp only
      · exact (congrArg (· ∪ (p.1.1 \ S₀)) (mem_superclusterSlice_inter_fst p.2).symm).trans
          (inter_union_sdiff_eq p.1.1 S₀)
      · exact (congrArg (· ∪ (p.1.2 \ S₀)) (mem_superclusterSlice_inter_snd p.2).symm).trans
          (inter_union_sdiff_eq p.1.2 S₀)
    · intro q _
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · exact union_sdiff_eq_right_of_interior_sdiff hI₀S₀ (Finset.mem_powerset.mp q.1.2)
      · exact union_sdiff_eq_right_of_interior_sdiff hJ₀S₀ (Finset.mem_powerset.mp q.2.2)
    · intro p _
      have h1 := obsConfigWeight_factor_sdiff R h v₁ β hI₀ hI₀S₀
        (hΩ₁.trans Finset.subset_union_right) (mem_superclusterSlice_fst_subset p.2)
        (mem_superclusterSlice_inter_fst p.2) (hmem_sdiff p).1 O₁
      have h2 := obsConfigWeight_factor_sdiff R h v₂ β hJ₀ hJ₀S₀
        (hΩ₂.trans Finset.subset_union_right) (mem_superclusterSlice_snd_subset p.2)
        (mem_superclusterSlice_inter_snd p.2) (hmem_sdiff p).2 O₂
      dsimp only; rw [h1, h2]; ring
  have hprod :
      (∑ x ∈ (regionInterior R Λ').powerset.attach,
          configWeight R h v₁ β Λ' x.1 (Finset.mem_powerset.mp x.2)) *
        (∑ y ∈ (regionInterior R Λ').powerset.attach,
          configWeight R h v₂ β Λ' y.1 (Finset.mem_powerset.mp y.2)) =
      ∑ q ∈ (regionInterior R Λ').powerset.attach ×ˢ (regionInterior R Λ').powerset.attach,
        configWeight R h v₁ β Λ' q.1.1 (Finset.mem_powerset.mp q.1.2) *
          configWeight R h v₂ β Λ' q.2.1 (Finset.mem_powerset.mp q.2.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hbij, ← Finset.mul_sum, ← hprod,
    sum_configWeight_eq_Z_div_Z0 R h hh v₁ β Λ',
    sum_configWeight_eq_Z_div_Z0 R h hh v₂ β Λ', ← mul_assoc]

/-- First supercluster slice resummation identity (`lem:superclust`, `eq:coefficients`). -/
theorem lem_superclust_first [NeZero q] (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ X Y I₀ J₀ : Finset (Lattice D))
    (hI₀ : I₀ ⊆ regionInterior R Λ) (hJ₀ : J₀ ⊆ regionInterior R Λ)
    (hS₀ne : (I₀ ∪ J₀ ∪ (X ∪ Y)).Nonempty) (hS₀conn : IsRConnected R (I₀ ∪ J₀ ∪ (X ∪ Y)))
    (A : LocalAlg X q) (B : LocalAlg Y q) :
    ∑ p ∈ (superclusterSlice R Λ (X ∪ Y) I₀ J₀).attach,
        configWeight R h v β Λ p.1.1 (mem_superclusterSlice_fst_subset p.2) *
          obsConfigWeight R h v β Λ p.1.2 (X ∪ Y) (mem_superclusterSlice_snd_subset p.2)
            (TauCeti.QuantumSpin.inclusion Finset.subset_union_left A *
              TauCeti.QuantumSpin.inclusion Finset.subset_union_right B) =
      configWeight R h v β Λ I₀ hI₀ *
        obsConfigWeight R h v β Λ J₀ (X ∪ Y) hJ₀
          (TauCeti.QuantumSpin.inclusion Finset.subset_union_left A *
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right B) *
        (Z R h v (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ (X ∪ Y))) β /
          Z0 h (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ (X ∪ Y))) β) ^ 2 := by
  have htwo := lem_superclust_two R h hh v v β Λ (X ∪ Y) ∅ (X ∪ Y) I₀ J₀
    (Finset.empty_subset _) Subset.rfl hI₀ hJ₀ hS₀ne hS₀conn (1 : LocalAlg ∅ q)
    (TauCeti.QuantumSpin.inclusion Finset.subset_union_left A *
      TauCeti.QuantumSpin.inclusion Finset.subset_union_right B)
  simpa only [configWeight_def, mul_assoc, sq] using htwo

/-- Second supercluster slice resummation identity (`lem:superclust`,
`eq:lem-X-Y-in-same-super-cluster-second-term`). -/
theorem lem_superclust_second [NeZero q] (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ X Y I₀ J₀ : Finset (Lattice D))
    (hI₀ : I₀ ⊆ regionInterior R Λ) (hJ₀ : J₀ ⊆ regionInterior R Λ)
    (hS₀ne : (I₀ ∪ J₀ ∪ (X ∪ Y)).Nonempty) (hS₀conn : IsRConnected R (I₀ ∪ J₀ ∪ (X ∪ Y)))
    (A : LocalAlg X q) (B : LocalAlg Y q) :
    ∑ p ∈ (superclusterSlice R Λ (X ∪ Y) I₀ J₀).attach,
        obsConfigWeight R h v β Λ p.1.1 X (mem_superclusterSlice_fst_subset p.2) A *
          obsConfigWeight R h v β Λ p.1.2 Y (mem_superclusterSlice_snd_subset p.2) B =
      obsConfigWeight R h v β Λ I₀ X hI₀ A * obsConfigWeight R h v β Λ J₀ Y hJ₀ B *
        (Z R h v (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ (X ∪ Y))) β /
          Z0 h (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ (X ∪ Y))) β) ^ 2 := by
  have htwo := lem_superclust_two R h hh v v β Λ (X ∪ Y) X Y I₀ J₀
    Finset.subset_union_left Finset.subset_union_right hI₀ hJ₀ hS₀ne hS₀conn A B
  simpa only [mul_assoc, sq] using htwo

end SuperclusterResummation

end Papers.arxiv_2508_15907

end
