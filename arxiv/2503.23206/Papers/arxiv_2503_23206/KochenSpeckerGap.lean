module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.KochenSpeckerGenPow

/-!
# Hilbert-Space PVM Realization and the Quantum vs. Classical Chromatic Gap

This module completes Section 4.3 of Banakh,
Ciardo, Kozik, and Tułowiecki, *Classical Simulation of Quantum CSP Strategies*
(`arXiv:2503.23206v1`):

1. **Orthonormal-basis PVM coarsenings (`pvmOfOrthonormalBasis`)**:
   - Constructs rank-one projector PVMs from any `OrthonormalBasis ι ℂ H` and outcome assignment
     `f : ι → U`, proving `pvmOfOrthonormalBasis_mem_quantumCompleteGraph` and
     `pvmOfOrthonormalBasis_const`.
2. **Base $n = 3$ quantum vs. classical chromatic gap (`thm_quantum_chromatic_gap_three`,
   `thm_quantum_chromatic_gap_three_simpleGraph`)**:
   - For every Hilbert-space dimension $d \ge 3$, padding the 36 orthogonal triads `ksTriads`
     along embeddings $\iota : \mathrm{Fin}\,3 \hookrightarrow \mathrm{Fin}\,d$ with the remaining
     $d - 3$ standard basis vectors produces a finite simple graph $G_d$ on a finite set of PVMs
     in $\mathbb{C}^d$ satisfying $\chi_d(G_d) = 3$ and $\chi(G_d) \ge 5 = 2 \cdot 3 - 1$.
3. **General $n \ge 3$ quantum vs. classical chromatic gap (`thm_quantum_chromatic_gap`,
   `thm_quantum_chromatic_gap_simpleGraph`)**:
   - Proves Theorem 28 (`arXiv:2503.23206v1`, p. 22, citing Ciardo, LICS 2024, Cor. 35–Ex. 36)
     unconditionally under standard Lean axioms for all $d \ge 3$ and all $n \ge 3$ via the finite
     quantum subgraph `ksGenSubgraph d n` and `exact_one_priv_ray_of_kn_pow_coloring`.

## Main declarations

- `Papers.arxiv_2503_23206.pvmOfOrthonormalBasis`
- `Papers.arxiv_2503_23206.pvmOfOrthonormalBasis_mem_quantumCompleteGraph`
- `Papers.arxiv_2503_23206.thm_quantum_chromatic_gap_three_simpleGraph`
- `Papers.arxiv_2503_23206.thm_quantum_chromatic_gap_three`
- `Papers.arxiv_2503_23206.thm_quantum_chromatic_gap_simpleGraph`
- `Papers.arxiv_2503_23206.thm_quantum_chromatic_gap`
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Orthonormal-Basis PVM Coarsenings and Quantum Complete-Graph Edges -/

private noncomputable def basisRankOnePVM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) : PVM H ι where
  E i := (InnerProductSpace.rankOne ℂ (b i) (b i)).toLinearMap
  isStarProjection i := by
    rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
    have hi : ⟪b i, b i⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      norm_num
    refine ⟨?_, fun x y => ?_⟩
    · ext x
      change (InnerProductSpace.rankOne ℂ (b i) (b i))
        ((InnerProductSpace.rankOne ℂ (b i) (b i)) x) =
        (InnerProductSpace.rankOne ℂ (b i) (b i)) x
      simp only [InnerProductSpace.rankOne_apply, map_smul, hi, one_smul]
    · simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        inner_smul_left, inner_smul_right]
      rw [← inner_conj_symm (b i) x, ← inner_conj_symm (b i) y,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
  mul_eq_zero i j hij := by
    ext x
    have h0 : ⟪b i, b j⟫_ℂ = 0 := b.orthonormal.2 hij
    change (InnerProductSpace.rankOne ℂ (b i) (b i))
      ((InnerProductSpace.rankOne ℂ (b j) (b j)) x) = 0
    simp only [InnerProductSpace.rankOne_apply, map_smul, h0, zero_smul, smul_zero]
  sum_eq_one := by
    ext x
    rw [LinearMap.sum_apply, one_apply_eq_self]
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    exact b.sum_repr' x

/-- Construct a PVM `PVM H U` from an orthonormal basis `b : OrthonormalBasis ι ℂ H` and an
outcome assignment `f : ι → U` via sums of rank-one projectors `|b_i⟩⟨b_i|`. -/
noncomputable def pvmOfOrthonormalBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ι U : Type*} [Fintype ι] [Fintype U] [DecidableEq U]
    (b : OrthonormalBasis ι ℂ H) (f : ι → U) : PVM H U :=
  (basisRankOnePVM b).map f

@[simp]
lemma pvmOfOrthonormalBasis_E {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ι U : Type*} [Fintype ι] [Fintype U] [DecidableEq U]
    (b : OrthonormalBasis ι ℂ H) (f : ι → U) (u : U) (x : H) :
    (pvmOfOrthonormalBasis b f).E u x =
      ∑ i : ι with f i = u, ⟪b i, x⟫_ℂ • b i := by
  simp [pvmOfOrthonormalBasis, basisRankOnePVM, InnerProductSpace.rankOne_apply]

private lemma mem_quantumCompleteGraph_rel_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {n : ℕ}
    (P Q : PVM H (Fin n)) :
    ![P, Q] ∈ (quantumStructure H (completeGraph n)).rel () ↔
      ∃ F : PVM H (Fin 2 → Fin n),
        (∀ y : Fin 2 → Fin n, ¬ (y 0 ≠ y 1) → F.E y = 0) ∧
        P = F.map (fun z => z 0) ∧
        Q = F.map (fun z => z 1) := by
  refine ⟨fun h => ?_, fun ⟨F, hsupp, h0, h1⟩ => ?_⟩
  · rcases (mem_quantumStructure_rel_iff_map (completeGraph n) () _).mp h with ⟨F, hsupp, hmarg⟩
    let F' : PVM H (Fin 2 → Fin n) := F
    have hm0 : P = F'.map (fun z => z 0) := hmarg (0 : Fin 2)
    have hm1 : Q = F'.map (fun z => z 1) := hmarg (1 : Fin 2)
    exact ⟨F', hsupp, hm0, hm1⟩
  · refine (mem_quantumStructure_rel_iff_map (completeGraph n) () _).mpr ⟨F, hsupp, ?_⟩
    change ∀ i : Fin 2, ![P, Q] i = F.map (fun z => z i)
    intro i
    fin_cases i
    · exact h0
    · exact h1

/-- Two coarsened PVMs of the same orthonormal basis `b` form an edge in
$\mathbf{K}_n^{\mathbb{H}}$ whenever their outcome assignments differ on every basis index. -/
lemma pvmOfOrthonormalBasis_mem_quantumCompleteGraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) {n : ℕ} {f g : ι → Fin n}
    (hdiff : ∀ i : ι, f i ≠ g i) :
    ![pvmOfOrthonormalBasis b f, pvmOfOrthonormalBasis b g] ∈
      (quantumStructure H (completeGraph n)).rel () := by
  rw [mem_quantumCompleteGraph_rel_iff]
  let pairFn : ι → (Fin 2 → Fin n) := fun i => ![f i, g i]
  refine ⟨(basisRankOnePVM b).map pairFn, fun y hy => ?_, ?_, ?_⟩
  · rw [PVM.map_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hEq : pairFn i = y := (Finset.mem_filter.mp hi).2
    have h01 : y 0 ≠ y 1 := by
      rw [← hEq]
      exact hdiff i
    exact (hy h01).elim
  · rw [PVM.map_map]; rfl
  · rw [PVM.map_map]; rfl

/-- `pvmOfOrthonormalBasis` on a constant outcome assignment equals `PVM.single`. -/
lemma pvmOfOrthonormalBasis_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ι U : Type*} [Fintype ι] [Fintype U] [DecidableEq U]
    (b : OrthonormalBasis ι ℂ H) (u₀ : U) :
    pvmOfOrthonormalBasis b (fun _ => u₀) = PVM.single H u₀ := by
  ext u x
  simp only [pvmOfOrthonormalBasis_E, PVM.single_apply]
  split_ifs with hu
  · subst hu
    have hfilt : (Finset.univ.filter fun _ : ι => True) = Finset.univ := by ext; simp
    simpa [hfilt] using b.sum_repr' x
  · have hfilt' : (Finset.univ.filter fun _ : ι => u₀ = u) = ∅ := by
      ext
      simp [Ne.symm hu]
    simp [hfilt']

/-! ## Section 2: Finite Induced Subgraph $G_d \subseteq \mathbf{K}_3^{\mathbb{C}^d}$ -/

section QuantumGapConstruction

private noncomputable def ksPaddedBasisVec {d : ℕ} (ι : Fin 3 ↪ Fin d) (t : Fin 36)
    (k : Fin d) : EuclideanSpace ℂ (Fin d) := by
  classical
  exact if hk : k ∈ Set.range ι then
    let r := Classical.choose hk
    let ray := ksRays3D (ksTriads t r)
    let normSq : ℝ := ∑ m : Fin 3, ((ray m : ℤ) : ℝ) ^ 2
    ((Real.sqrt normSq)⁻¹ : ℂ) •
      (∑ m : Fin 3, ((ray m : ℤ) : ℂ) • EuclideanSpace.single (ι m) (1 : ℂ))
  else
    EuclideanSpace.single k (1 : ℂ)

private lemma inner_single_single_complex {d : ℕ} (i j : Fin d) :
    ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
      if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp

private lemma ksPaddedBasisVec_orthonormal {d : ℕ} (ι : Fin 3 ↪ Fin d) (t : Fin 36) :
    Orthonormal ℂ (ksPaddedBasisVec ι t) := by
  classical
  rw [orthonormal_iff_ite]
  intro k₁ k₂
  have hnormSq_pos : ∀ i : Fin 49,
      0 < ∑ m : Fin 3, ((ksRays3D i m : ℤ) : ℝ) ^ 2 := by
    intro i
    have hpos := ksRays3D_sq_pos i
    have hcast : (0 : ℝ) < (∑ m : Fin 3, ksRays3D i m * ksRays3D i m : ℤ) := by
      exact_mod_cast hpos
    convert hcast using 1
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  by_cases h1 : k₁ ∈ Set.range ι <;> by_cases h2 : k₂ ∈ Set.range ι
  · rcases h1 with ⟨r₁, hr₁⟩
    rcases h2 with ⟨r₂, hr₂⟩
    have h1' : k₁ ∈ Set.range ι := ⟨r₁, hr₁⟩
    have h2' : k₂ ∈ Set.range ι := ⟨r₂, hr₂⟩
    have hr1_eq : Classical.choose h1' = r₁ :=
      ι.injective ((Classical.choose_spec h1').trans hr₁.symm)
    have hr2_eq : Classical.choose h2' = r₂ :=
      ι.injective ((Classical.choose_spec h2').trans hr₂.symm)
    simp only [ksPaddedBasisVec, h1', h2', ↓reduceDIte, hr1_eq, hr2_eq]
    have hs1 : 0 < ∑ m : Fin 3, ((ksRays3D (ksTriads t r₁) m : ℤ) : ℝ) ^ 2 :=
      hnormSq_pos (ksTriads t r₁)
    rw [inner_smul_left, inner_smul_right, sum_inner]
    have hsum_eval :
        (∑ m₁ : Fin 3,
          ⟪((ksRays3D (ksTriads t r₁) m₁ : ℤ) : ℂ) • EuclideanSpace.single (ι m₁) (1 : ℂ),
            ∑ m₂ : Fin 3,
              ((ksRays3D (ksTriads t r₂) m₂ : ℤ) : ℂ) • EuclideanSpace.single (ι m₂) (1 : ℂ)⟫_ℂ) =
          ∑ m : Fin 3, ((ksRays3D (ksTriads t r₁) m * ksRays3D (ksTriads t r₂) m : ℤ) : ℂ) := by
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [inner_sum, Finset.sum_eq_single m₁]
      · rw [inner_smul_left, inner_smul_right, inner_single_single_complex]
        simp [mul_comm]
      · intro m₂ _ hm21
        have hne : ι m₁ ≠ ι m₂ := fun h => hm21 (ι.injective h).symm
        rw [inner_smul_left, inner_smul_right, inner_single_single_complex]
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ m₁)).elim
    rw [hsum_eval]
    by_cases hk : k₁ = k₂
    · have hr : r₁ = r₂ := ι.injective (hr₁.trans (hk.trans hr₂.symm))
      subst hk; subst hr
      simp only [↓reduceIte]
      set S : ℝ := ∑ m : Fin 3, ((ksRays3D (ksTriads t r₁) m : ℤ) : ℝ) ^ 2
      have hcast :
          (∑ m : Fin 3, ((ksRays3D (ksTriads t r₁) m * ksRays3D (ksTriads t r₁) m : ℤ) : ℂ)) =
            (S : ℂ) := by
        dsimp [S]
        push_cast
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [hcast, map_inv₀, Complex.conj_ofReal]
      norm_cast
      rw [← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt hs1.le]
      exact inv_mul_cancel₀ hs1.ne'
    · have hr : r₁ ≠ r₂ := fun h => hk (hr₁.symm.trans (congrArg ι h |>.trans hr₂))
      simp only [hk, ↓reduceIte]
      have horth : (∑ m : Fin 3, ksRays3D (ksTriads t r₁) m * ksRays3D (ksTriads t r₂) m) = 0 :=
        ksTriads_orth t r₁ r₂ hr
      have hcz :
          (∑ m : Fin 3, ((ksRays3D (ksTriads t r₁) m * ksRays3D (ksTriads t r₂) m : ℤ) : ℂ)) =
            0 := by
        norm_cast
      rw [hcz]
      simp
  · rcases h1 with ⟨r₁, hr₁⟩
    have h1' : k₁ ∈ Set.range ι := ⟨r₁, hr₁⟩
    have hne : k₁ ≠ k₂ := fun h => h2 ⟨r₁, hr₁.trans h⟩
    simp only [ksPaddedBasisVec, h1', h2, ↓reduceDIte, hne, ↓reduceIte]
    rw [inner_smul_left, sum_inner]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => ?_)
    rw [inner_smul_left, inner_single_single_complex]
    have hne_ik : ι m ≠ k₂ := fun h => h2 ⟨m, h⟩
    simp [hne_ik]
  · rcases h2 with ⟨r₂, hr₂⟩
    have h2' : k₂ ∈ Set.range ι := ⟨r₂, hr₂⟩
    have hne : k₁ ≠ k₂ := fun h => h1 ⟨r₂, hr₂.trans h.symm⟩
    simp only [ksPaddedBasisVec, h1, h2', ↓reduceDIte, hne, ↓reduceIte]
    rw [inner_smul_right, inner_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => ?_)
    rw [inner_smul_right, inner_single_single_complex]
    have hne_ki : k₁ ≠ ι m := fun h => h1 ⟨m, h.symm⟩
    simp [hne_ki]
  · simp only [ksPaddedBasisVec, h1, h2, ↓reduceDIte, inner_single_single_complex]

private noncomputable def ksPaddedBasis {d : ℕ} (ι : Fin 3 ↪ Fin d) (t : Fin 36) :
    OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (ksPaddedBasisVec_orthonormal ι t) (by
    have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range (ksPaddedBasisVec ι t))) = d := by
      rw [finrank_span_eq_card (ksPaddedBasisVec_orthonormal ι t).linearIndependent,
        Fintype.card_fin]
    have h2 :=
      (Submodule.span ℂ (Set.range (ksPaddedBasisVec ι t))).finrank_add_finrank_orthogonal
    rw [h1, finrank_euclideanSpace_fin] at h2
    exact Submodule.finrank_eq_zero.mp (by omega))

private lemma ksPaddedBasis_apply {d : ℕ} (ι : Fin 3 ↪ Fin d) (t : Fin 36) (k : Fin d) :
    ksPaddedBasis ι t k = ksPaddedBasisVec ι t k :=
  congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk (ksPaddedBasisVec_orthonormal ι t) _) k

private noncomputable def ksVertexPVM {d : ℕ} (ι : Fin 3 ↪ Fin d) (t : Fin 36)
    (u : Fin d → Fin 3) : PVM (EuclideanSpace ℂ (Fin d)) (Fin 3) :=
  pvmOfOrthonormalBasis (ksPaddedBasis ι t) u

private lemma ksPaddedBasisVec_eq_single_of_not_mem_range {d : ℕ} (ι : Fin 3 ↪ Fin d)
    (t : Fin 36) {k : Fin d} (hk : k ∉ Set.range ι) :
    ksPaddedBasisVec ι t k = EuclideanSpace.single k (1 : ℂ) := by
  simp [ksPaddedBasisVec, hk]

private lemma ksPaddedBasisVec_ray_eq {d : ℕ} (ι : Fin 3 ↪ Fin d) (t : Fin 36) (r : Fin 3) :
    ksPaddedBasisVec ι t (ι r) =
      ((Real.sqrt (∑ m : Fin 3, ((ksRays3D (ksTriads t r) m : ℤ) : ℝ) ^ 2))⁻¹ : ℂ) •
        (∑ m : Fin 3,
          ((ksRays3D (ksTriads t r) m : ℤ) : ℂ) • EuclideanSpace.single (ι m) (1 : ℂ)) := by
  classical
  have hmem : ι r ∈ Set.range ι := ⟨r, rfl⟩
  have hch : Classical.choose hmem = r := ι.injective (Classical.choose_spec hmem)
  simp only [ksPaddedBasisVec, hmem, ↓reduceDIte, hch]

private lemma ksRay_binaryPVM_eq {d : ℕ}
    {b₁ b₂ : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))}
    {k₁ k₂ : Fin d} {v : EuclideanSpace ℂ (Fin d)}
    (hv₁ : b₁ k₁ = v) (p : Fin 6) (hv₂ : b₂ k₂ = v) :
    pvmOfOrthonormalBasis b₁ (ksRayTupleGen k₁ p) =
      pvmOfOrthonormalBasis b₂ (ksRayTupleGen k₂ p) := by
  have hp_ne : (ksPairs p).1 ≠ (ksPairs p).2 := ksPairs_fst_ne_snd p
  ext a x
  rw [pvmOfOrthonormalBasis_E, pvmOfOrthonormalBasis_E]
  by_cases ha1 : a = (ksPairs p).1 <;> by_cases ha2 : a = (ksPairs p).2
  · exact absurd (ha1.symm.trans ha2) hp_ne
  · have hf_eq : ∀ (k : Fin d),
        (Finset.univ.filter fun j => ksRayTupleGen k p j = a) = {k} := by
      intro k
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, ksRayTupleGen_apply]
      by_cases hj : j = k
      · simp [hj, ha1]
      · simp [hj, Ne.symm ha2]
    rw [hf_eq k₁, hf_eq k₂, Finset.sum_singleton, Finset.sum_singleton, hv₁, hv₂]
  · have hf_eq : ∀ (k : Fin d),
        (Finset.univ.filter fun j => ksRayTupleGen k p j = a) = Finset.univ.erase k := by
      intro k
      ext j
      rw [Finset.mem_filter, Finset.mem_erase]
      simp only [Finset.mem_univ, true_and, and_true, ksRayTupleGen_apply]
      by_cases hj : j = k
      · simp [hj, Ne.symm ha1]
      · simp [hj, ha2]
    have hs₁ : (∑ j ∈ Finset.univ.erase k₁, ⟪b₁ j, x⟫_ℂ • b₁ j) =
        x - ⟪b₁ k₁, x⟫_ℂ • b₁ k₁ := by
      rw [eq_sub_iff_add_eq, add_comm]
      have hall := b₁.sum_repr' x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)] at hall
      exact hall
    have hs₂ : (∑ j ∈ Finset.univ.erase k₂, ⟪b₂ j, x⟫_ℂ • b₂ j) =
        x - ⟪b₂ k₂, x⟫_ℂ • b₂ k₂ := by
      rw [eq_sub_iff_add_eq, add_comm]
      have hall := b₂.sum_repr' x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₂)] at hall
      exact hall
    rw [hf_eq k₁, hf_eq k₂, hs₁, hs₂, hv₁, hv₂]
  · have hf_eq : ∀ (k : Fin d),
        (Finset.univ.filter fun j => ksRayTupleGen k p j = a) = ∅ := by
      intro k
      ext j
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, ksRayTupleGen_apply]
      by_cases hj : j = k
      · simp [hj, Ne.symm ha1]
      · simp [hj, Ne.symm ha2]
    rw [hf_eq k₁, hf_eq k₂]
    simp

private abbrev KSParam (d : ℕ) : Type :=
  Option ((Fin 3 ↪ Fin d) × Fin 36) × (Fin d → Fin 3)

private noncomputable def ksParamPVM {d : ℕ} (q : KSParam d) :
    PVM (EuclideanSpace ℂ (Fin d)) (Fin 3) :=
  match q.1 with
  | none => pvmOfOrthonormalBasis (EuclideanSpace.basisFun (Fin d) ℂ) q.2
  | some (ι, t) => ksVertexPVM ι t q.2

private noncomputable def KSPVMSet (d : ℕ) : Set (PVM (EuclideanSpace ℂ (Fin d)) (Fin 3)) :=
  Set.range (ksParamPVM (d := d))

private noncomputable instance instFintypeKSPVMSet (d : ℕ) : Fintype (KSPVMSet d) := by
  have _ : Finite (KSParam d) := inferInstance
  have _ : Finite (KSPVMSet d) := Set.finite_range _
  exact Fintype.ofFinite (KSPVMSet d)

private lemma quantumCompleteGraph_rel_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {n : ℕ}
    {P Q : PVM H (Fin n)} (h : ![P, Q] ∈ (quantumStructure H (completeGraph n)).rel ()) :
    ![Q, P] ∈ (quantumStructure H (completeGraph n)).rel () := by
  rw [mem_quantumCompleteGraph_rel_iff] at h ⊢
  rcases h with ⟨F, hsupp, hm0, hm1⟩
  let swap2 : (Fin 2 → Fin n) → (Fin 2 → Fin n) := fun z => ![z 1, z 0]
  refine ⟨F.map swap2, fun y hy => ?_, ?_, ?_⟩
  · rw [PVM.map_apply]
    refine Finset.sum_eq_zero fun z hz => hsupp z fun hz_in => ?_
    have hEq : swap2 z = y := (Finset.mem_filter.mp hz).2
    apply hy
    rw [← hEq]
    exact hz_in.symm
  · rw [PVM.map_map]; exact hm1
  · rw [PVM.map_map]; exact hm0

private lemma quantumCompleteGraph_rel_irrefl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H] {n : ℕ}
    (P : PVM H (Fin n)) :
    ![P, P] ∉ (quantumStructure H (completeGraph n)).rel () := by
  rw [mem_quantumCompleteGraph_rel_iff]
  rintro ⟨F, hsupp, hm0, hm1⟩
  obtain ⟨u, hu⟩ := P.exists_ne_zero
  have h1 : P.E u = P.E u * P.E u := (P.mul_self u).symm
  have h0' : P.E u = ∑ z : Fin 2 → Fin n with z 0 = u, F.E z :=
    congrFun (congrArg PVM.E hm0) u
  have h1' : P.E u = ∑ z : Fin 2 → Fin n with z 1 = u, F.E z :=
    congrFun (congrArg PVM.E hm1) u
  have hprod : P.E u * P.E u = 0 := by
    have hmul_eq : P.E u * P.E u =
        (∑ z : Fin 2 → Fin n with z 0 = u, F.E z) *
          (∑ z : Fin 2 → Fin n with z 1 = u, F.E z) := by
      exact congrArg₂ (· * ·) h0' h1'
    rw [hmul_eq, F.sum_filter_mul_sum_filter]
    refine Finset.sum_eq_zero fun z hz => hsupp z ?_
    have hz1 := (Finset.mem_filter.mp hz).2
    intro hne
    exact hne (hz1.1.trans hz1.2.symm)
  exact hu (h1.trans hprod)

private noncomputable def ksSubgraph (d : ℕ) [NeZero d] : SimpleGraph (KSPVMSet d) where
  Adj P Q :=
    ![P.1, Q.1] ∈ (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph 3)).rel ()
  symm := ⟨fun _ _ h => quantumCompleteGraph_rel_symm h⟩
  loopless := ⟨fun P h => quantumCompleteGraph_rel_irrefl P.1 h⟩

private def homKSSubgraphToQuantumK3 (d : ℕ) [NeZero d] :
    Hom (simpleGraphToRelStructure (ksSubgraph d))
      (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph 3)) where
  toFun := Subtype.val
  map_rel' u x hx := by
    cases u
    have hx' : (ksSubgraph d).Adj (x (0 : Fin 2)) (x (1 : Fin 2)) :=
      (mem_simpleGraphToRelStructure_rel_iff (ksSubgraph d) () x).mp hx
    have hvec : (Subtype.val ∘ x : Fin 2 → PVM (EuclideanSpace ℂ (Fin d)) (Fin 3)) =
        ![(x (0 : Fin 2)).1, (x (1 : Fin 2)).1] := by
      funext i
      fin_cases i <;> rfl
    change (Subtype.val ∘ x : Fin 2 → PVM (EuclideanSpace ℂ (Fin d)) (Fin 3)) ∈
      (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph 3)).rel ()
    rw [hvec]
    exact hx'

private lemma ksSubgraph_quantumChromaticNumber_le (d : ℕ) [NeZero d] :
    quantumChromaticNumber d (simpleGraphToRelStructure (ksSubgraph d)) ≤ 3 :=
  Nat.sInf_le ⟨homKSSubgraphToQuantumK3 d⟩

private lemma not_four_colorable_ksSubgraph {d : ℕ} (hd : 3 ≤ d) [NeZero d] :
    ¬ (ksSubgraph d).Colorable 4 := by
  rintro ⟨C⟩
  let liftStd (u : Fin d → Fin 3) : KSPVMSet d :=
    ⟨ksParamPVM (none, u), ⟨(none, u), rfl⟩⟩
  let liftKS (ι : Fin 3 ↪ Fin d) (t : Fin 36) (u : Fin d → Fin 3) : KSPVMSet d :=
    ⟨ksParamPVM (some (ι, t), u), ⟨(some (ι, t), u), rfl⟩⟩
  have hconst_eq : ∀ (ι : Fin 3 ↪ Fin d) (t : Fin 36) (a : Fin 3),
      liftKS ι t (fun _ => a) = liftStd (fun _ => a) := by
    intro ι t a
    apply Subtype.ext
    change ksVertexPVM ι t (fun _ => a) =
      pvmOfOrthonormalBasis (EuclideanSpace.basisFun (Fin d) ℂ) (fun _ => a)
    rw [ksVertexPVM, pvmOfOrthonormalBasis_const, pvmOfOrthonormalBasis_const]
  have hconst_clique : ∀ a b : Fin 3, a ≠ b →
      (ksSubgraph d).Adj (liftStd (fun _ => a)) (liftStd (fun _ => b)) := by
    intro a b hab
    exact pvmOfOrthonormalBasis_mem_quantumCompleteGraph
      (EuclideanSpace.basisFun (Fin d) ℂ) fun _ => hab
  have hcol_distinct : ∀ a b : Fin 3, a ≠ b →
      C (liftStd (fun _ => a)) ≠ C (liftStd (fun _ => b)) :=
    fun a b hab => C.valid (hconst_clique a b hab)
  have hex_c3 : ∃ x : Fin 4,
      x ≠ C (liftStd (fun _ => 0)) ∧
      x ≠ C (liftStd (fun _ => 1)) ∧
      x ≠ C (liftStd (fun _ => 2)) := by
    let c0 := C (liftStd (fun _ => 0))
    let c1 := C (liftStd (fun _ => 1))
    let c2 := C (liftStd (fun _ => 2))
    by_contra hno
    push Not at hno
    have hsub : Finset.univ ⊆ ({c0, c1, c2} : Finset (Fin 4)) := fun x _ => by
      by_cases hx0 : x = c0
      · simp [hx0]
      · by_cases hx1 : x = c1
        · simp [hx1]
        · have hx2 : x = c2 := hno x hx0 hx1
          simp [hx2]
    have hcard := Finset.card_le_card hsub
    have h3 : ({c0, c1, c2} : Finset (Fin 4)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨c3, hc3_0, hc3_1, hc3_2⟩ := hex_c3
  let gFun : Fin 4 → Fin 4 :=
    ![C (liftStd (fun _ => 0)), C (liftStd (fun _ => 1)), C (liftStd (fun _ => 2)), c3]
  have hgInj : Function.Injective gFun := by
    have h01 := hcol_distinct 0 1 (by decide)
    have h02 := hcol_distinct 0 2 (by decide)
    have h12 := hcol_distinct 1 2 (by decide)
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp only [gFun] at hxy ⊢
    · exact absurd hxy h01
    · exact absurd hxy h02
    · exact absurd hxy.symm hc3_0
    · exact absurd hxy.symm h01
    · exact absurd hxy h12
    · exact absurd hxy.symm hc3_1
    · exact absurd hxy.symm h02
    · exact absurd hxy.symm h12
    · exact absurd hxy.symm hc3_2
    · exact absurd hxy hc3_0
    · exact absurd hxy hc3_1
    · exact absurd hxy hc3_2
  have hgBij : Function.Bijective gFun :=
    (Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hgInj, rfl⟩
  let σ_perm : Equiv.Perm (Fin 4) := (Equiv.ofBijective gFun hgBij).symm
  let C_norm : KSPVMSet d → Fin 4 := fun P => σ_perm (C P)
  have hC_norm_const : ∀ a : Fin 3, C_norm (liftStd (fun _ => a)) = Fin.castLE (by decide) a := by
    intro a
    apply σ_perm.symm.injective
    have hs : σ_perm.symm (C_norm (liftStd (fun _ => a))) = C (liftStd (fun _ => a)) :=
      σ_perm.symm_apply_apply _
    rw [hs]
    fin_cases a <;> rfl
  let c_std : (Fin d → Fin 3) → Fin 4 := fun u => C_norm (liftStd u)
  have hc_std_adj : ∀ u v : Fin d → Fin 3, (∀ k : Fin d, u k ≠ v k) → c_std u ≠ c_std v := by
    intro u v huv
    exact σ_perm.injective.ne (C.valid
      (pvmOfOrthonormalBasis_mem_quantumCompleteGraph (EuclideanSpace.basisFun (Fin d) ℂ) huv))
  have hex_emb : ∃ ι : Fin 3 ↪ Fin d,
      ∀ k : Fin d, k ∉ Set.range ι →
        isTrueRayColoring (fun p => c_std (ksRayTupleGen k p)) = false := by
    by_cases hex_true : ∃ k₀ : Fin d,
        isTrueRayColoring (fun p => c_std (ksRayTupleGen k₀ p)) = true
    · obtain ⟨k₀, hk₀⟩ := hex_true
      have hex_pair : ∃ k₁ k₂ : Fin d, k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ := by
        let s1 : Finset (Fin d) := Finset.univ.erase k₀
        have hs1 : 2 ≤ s1.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨k₁, hk₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
        let s2 : Finset (Fin d) := s1.erase k₁
        have hs2 : 1 ≤ s2.card := by
          rw [Finset.card_erase_of_mem hk₁_mem]
          omega
        obtain ⟨k₂, hk₂_mem⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
        have hk₁_ne₀ : k₁ ≠ k₀ := (Finset.mem_erase.mp hk₁_mem).1
        have hk₂_ne₁ : k₂ ≠ k₁ := (Finset.mem_erase.mp hk₂_mem).1
        have hk₂_ne₀ : k₂ ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk₂_mem)).1
        exact ⟨k₁, k₂, hk₁_ne₀.symm, hk₂_ne₀.symm, hk₂_ne₁.symm⟩
      obtain ⟨k₁, k₂, h01, h02, h12⟩ := hex_pair
      let embFun : Fin 3 → Fin d := ![k₀, k₁, k₂]
      have hembInj : Function.Injective embFun := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp only [embFun] at hab ⊢
        · exact absurd hab h01
        · exact absurd hab h02
        · exact absurd hab.symm h01
        · exact absurd hab h12
        · exact absurd hab.symm h02
        · exact absurd hab.symm h12
      refine ⟨⟨embFun, hembInj⟩, fun k hk_not => ?_⟩
      have hk_ne : k ≠ k₀ := fun h => hk_not ⟨0, h.symm⟩
      by_contra htrue
      have hbt : isTrueRayColoring (fun p => c_std (ksRayTupleGen k p)) = true :=
        Bool.eq_true_of_not_eq_false htrue
      exact ray_at_most_one_of_pow c_std hc_std_adj hC_norm_const hk_ne ⟨hbt, hk₀⟩
    · push Not at hex_true
      refine ⟨Fin.castLEEmb hd, fun k _ => Bool.eq_false_iff.mpr (hex_true k)⟩
  obtain ⟨ι, hι_out⟩ := hex_emb
  have hray_indep : ∀ (t₁ t₂ : Fin 36) (r₁ r₂ : Fin 3),
      ksTriads t₁ r₁ = ksTriads t₂ r₂ →
      ∀ p : Fin 6,
        liftKS ι t₁ (ksRayTupleGen (ι r₁) p) = liftKS ι t₂ (ksRayTupleGen (ι r₂) p) := by
    intro t₁ t₂ r₁ r₂ hray p
    apply Subtype.ext
    change pvmOfOrthonormalBasis (ksPaddedBasis ι t₁) (ksRayTupleGen (ι r₁) p) =
      pvmOfOrthonormalBasis (ksPaddedBasis ι t₂) (ksRayTupleGen (ι r₂) p)
    refine ksRay_binaryPVM_eq rfl p ?_
    rw [ksPaddedBasis_apply, ksPaddedBasis_apply,
      ksPaddedBasisVec_ray_eq, ksPaddedBasisVec_ray_eq, hray]
  let val : Fin 49 → Bool := fun i =>
    if hex : ∃ p : Fin 36 × Fin 3, ksTriads p.1 p.2 = i then
      let tr := Classical.choose hex
      isTrueRayColoring (fun p => C_norm (liftKS ι tr.1 (ksRayTupleGen (ι tr.2) p)))
    else false
  have hval_triad : ∀ (t : Fin 36) (r : Fin 3),
      val (ksTriads t r) =
        isTrueRayColoring (fun p => C_norm (liftKS ι t (ksRayTupleGen (ι r) p))) := by
    intro t r
    have hex : ∃ p : Fin 36 × Fin 3, ksTriads p.1 p.2 = ksTriads t r := ⟨(t, r), rfl⟩
    have hspec := Classical.choose_spec hex
    simp only [val, hex, ↓reduceDIte]
    congr 1
    funext p
    exact congrArg C_norm (hray_indep _ t _ r hspec p)
  have hall_triads : ∀ t : Fin 36,
      (∑ r : Fin 3, if val (ksTriads t r) then (1 : ℕ) else 0) = 1 := by
    intro t
    let c_t : (Fin d → Fin 3) → Fin 4 := fun u => C_norm (liftKS ι t u)
    have hc_t_adj : ∀ u v : Fin d → Fin 3, (∀ k : Fin d, u k ≠ v k) → c_t u ≠ c_t v := by
      intro u v huv
      exact σ_perm.injective.ne (C.valid
        (pvmOfOrthonormalBasis_mem_quantumCompleteGraph (ksPaddedBasis ι t) huv))
    have hc_t_const : ∀ a : Fin 3, c_t (fun _ => a) = Fin.castLE (by decide) a := by
      intro a
      change C_norm (liftKS ι t (fun _ => a)) = Fin.castLE (by decide) a
      rw [hconst_eq ι t a]
      exact hC_norm_const a
    have hsum_d := exact_one_true_ray_of_k3_pow_coloring hd c_t hc_t_adj hc_t_const
    have hout_false : ∀ k : Fin d, k ∉ Set.range ι →
        isTrueRayColoring (fun p => c_t (ksRayTupleGen k p)) = false := by
      intro k hk_not
      have heq_p : (fun p => c_t (ksRayTupleGen k p)) = fun p => c_std (ksRayTupleGen k p) := by
        funext p
        dsimp [c_t, c_std]
        congr 1
        apply Subtype.ext
        change pvmOfOrthonormalBasis (ksPaddedBasis ι t) (ksRayTupleGen k p) =
          pvmOfOrthonormalBasis (EuclideanSpace.basisFun (Fin d) ℂ) (ksRayTupleGen k p)
        refine ksRay_binaryPVM_eq (v := EuclideanSpace.single k (1 : ℂ)) ?_ p ?_
        · rw [ksPaddedBasis_apply, ksPaddedBasisVec_eq_single_of_not_mem_range ι t hk_not]
        · simp [EuclideanSpace.basisFun_apply]
      rw [heq_p]
      exact hι_out k hk_not
    have hsum_split :
        (∑ k : Fin d, if isTrueRayColoring (fun p => c_t (ksRayTupleGen k p)) then (1 : ℕ) else 0) =
          ∑ r : Fin 3, if val (ksTriads t r) then (1 : ℕ) else 0 := by
      classical
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hval_triad t r]
      · intro k _ hk_not_map
        have hk_not_range : k ∉ Set.range ι := by
          rintro ⟨r, rfl⟩
          exact hk_not_map (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)
        simp [hout_false k hk_not_range]
    exact hsum_split.symm.trans hsum_d
  exact not_exists_ksTriads_valuation val hall_triads

end QuantumGapConstruction

/-! ## Section 3: Main Theorems — Quantum vs. Classical Chromatic Gap ($n = 3$) -/

private lemma quantumCompleteGraph_two_swap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P Q : PVM H (Fin 2)}
    (h : ![P, Q] ∈ (quantumStructure H (completeGraph 2)).rel ()) :
    Q.E 0 = P.E 1 := by
  rw [mem_quantumCompleteGraph_rel_iff] at h
  rcases h with ⟨F, hsupp, hm0, hm1⟩
  let z00 : Fin 2 → Fin 2 := ![0, 0]
  let z10 : Fin 2 → Fin 2 := ![1, 0]
  let z11 : Fin 2 → Fin 2 := ![1, 1]
  have hF00 : F.E z00 = 0 := hsupp z00 (fun hne => hne rfl)
  have hF11 : F.E z11 = 0 := hsupp z11 (fun hne => hne rfl)
  have hP1 : P.E 1 = F.E z10 := by
    have hm := congrFun (congrArg PVM.E hm0) 1
    rw [hm, PVM.map_apply]
    have hset : (Finset.univ.filter fun z : Fin 2 → Fin 2 => z 0 = 1) = {z10, z11} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro hz0
        rcases (show z 1 = 0 ∨ z 1 = 1 by have := (z 1).2; omega) with hz1 | hz1
        · left; funext i; fin_cases i <;> assumption
        · right; funext i; fin_cases i <;> assumption
      · rintro (rfl | rfl) <;> rfl
    rw [hset, Finset.sum_pair (by decide), hF11, add_zero]
  have hQ0 : Q.E 0 = F.E z10 := by
    have hm := congrFun (congrArg PVM.E hm1) 0
    rw [hm, PVM.map_apply]
    have hset : (Finset.univ.filter fun z : Fin 2 → Fin 2 => z 1 = 0) = {z00, z10} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro hz1
        rcases (show z 0 = 0 ∨ z 0 = 1 by have := (z 0).2; omega) with hz0 | hz0
        · left; funext i; fin_cases i <;> assumption
        · right; funext i; fin_cases i <;> assumption
      · rintro (rfl | rfl) <;> rfl
    rw [hset, Finset.sum_pair (by decide), hF00, zero_add]
  exact hQ0.trans hP1.symm

/-- **`SimpleGraph` Form of the $n = 3$ Quantum Chromatic Gap (`Section 4.3`, `arXiv:2503.23206v1`,
p. 22)**: for every Hilbert-space dimension $d \ge 3$, there exists a finite simple graph $G$
(on a `Fintype` vertex set) whose $d$-dimensional quantum chromatic number satisfies
$\chi_d(G) = 3$ while its classical chromatic number satisfies $5 \le G.\mathrm{chromaticNumber}$.
-/
theorem thm_quantum_chromatic_gap_three_simpleGraph {d : ℕ} (hd : 3 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      quantumChromaticNumber d (simpleGraphToRelStructure G) = 3 ∧
      (5 : ℕ∞) ≤ G.chromaticNumber := by
  let _ : NeZero d := ⟨by omega⟩
  refine ⟨KSPVMSet d, inferInstance, ksSubgraph d, ?_, ?_⟩
  · refine le_antisymm (ksSubgraph_quantumChromaticNumber_le d) ?_
    by_contra hlt
    have hle2 : quantumChromaticNumber d (simpleGraphToRelStructure (ksSubgraph d)) ≤ 2 := by omega
    have hne_set :
        {n : ℕ | Homomorphic (simpleGraphToRelStructure (ksSubgraph d))
          (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph n))}.Nonempty :=
      ⟨3, ⟨homKSSubgraphToQuantumK3 d⟩⟩
    have hmem := Nat.sInf_mem hne_set
    set q := quantumChromaticNumber d (simpleGraphToRelStructure (ksSubgraph d))
    have hq_to_2 : Homomorphic (completeGraph q) (completeGraph 2) :=
      ⟨{ toFun := Fin.castLE hle2
         map_rel' := fun _ x hx => fun hEq => hx (Fin.castLE_injective hle2 hEq) }⟩
    have hto_K2H : Homomorphic (simpleGraphToRelStructure (ksSubgraph d))
        (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph 2)) :=
      hmem.trans (prop_YH_monadic _ hq_to_2)
    rcases hto_K2H with ⟨f⟩
    let fPVM : KSPVMSet d → PVM (EuclideanSpace ℂ (Fin d)) (Fin 2) := f.toFun
    let v0 : KSPVMSet d := ⟨ksParamPVM (none, fun _ => 0), ⟨(none, fun _ => 0), rfl⟩⟩
    let v1 : KSPVMSet d := ⟨ksParamPVM (none, fun _ => 1), ⟨(none, fun _ => 1), rfl⟩⟩
    let v2 : KSPVMSet d := ⟨ksParamPVM (none, fun _ => 2), ⟨(none, fun _ => 2), rfl⟩⟩
    have hadj01 : (ksSubgraph d).Adj v0 v1 :=
      pvmOfOrthonormalBasis_mem_quantumCompleteGraph (EuclideanSpace.basisFun (Fin d) ℂ)
        fun _ => (by decide : (0 : Fin 3) ≠ 1)
    have hadj02 : (ksSubgraph d).Adj v0 v2 :=
      pvmOfOrthonormalBasis_mem_quantumCompleteGraph (EuclideanSpace.basisFun (Fin d) ℂ)
        fun _ => (by decide : (0 : Fin 3) ≠ 2)
    have hadj12 : (ksSubgraph d).Adj v1 v2 :=
      pvmOfOrthonormalBasis_mem_quantumCompleteGraph (EuclideanSpace.basisFun (Fin d) ℂ)
        fun _ => (by decide : (1 : Fin 3) ≠ 2)
    have hmap_adj : ∀ {x y : KSPVMSet d}, (ksSubgraph d).Adj x y →
        ![fPVM x, fPVM y] ∈
          (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph 2)).rel () := by
      intro x y hxy
      have hm := f.map_rel () (x := ![x, y]) hxy
      have hvec : (f.toFun ∘ ![x, y] : Fin 2 → PVM (EuclideanSpace ℂ (Fin d)) (Fin 2)) =
          ![fPVM x, fPVM y] := by
        funext i
        fin_cases i <;> rfl
      exact hvec ▸ hm
    have hf01 : (fPVM v1).E 0 = (fPVM v0).E 1 := quantumCompleteGraph_two_swap (hmap_adj hadj01)
    have hf02 : (fPVM v2).E 0 = (fPVM v0).E 1 := quantumCompleteGraph_two_swap (hmap_adj hadj02)
    have hf12 : (fPVM v2).E 0 = (fPVM v1).E 1 := quantumCompleteGraph_two_swap (hmap_adj hadj12)
    have heq01 : (fPVM v1).E 0 = (fPVM v1).E 1 := hf01.trans (hf02.symm.trans hf12)
    have hmul : (fPVM v1).E 0 * (fPVM v1).E 1 = 0 := (fPVM v1).mul_eq_zero (by decide)
    have hidemp : (fPVM v1).E 0 = 0 :=
      ((fPVM v1).mul_self 0).symm.trans ((congrArg ((fPVM v1).E 0 * ·) heq01).trans hmul)
    have hsum1 : ∑ u : Fin 2, (fPVM v1).E u = 1 := (fPVM v1).sum_eq_one
    rw [Fin.sum_univ_two, ← heq01, hidemp, add_zero] at hsum1
    exact zero_ne_one hsum1
  · have hcol_fin : ∃ n : ℕ, (ksSubgraph d).Colorable n :=
      ⟨Fintype.card (KSPVMSet d), (ksSubgraph d).colorable_of_fintype⟩
    rw [simpleGraph_chromaticNumber_eq (ksSubgraph d) hcol_fin]
    norm_cast
    by_contra hlt5
    have hle4 : graphChromaticNumber (simpleGraphToRelStructure (ksSubgraph d)) ≤ 4 := by omega
    have hne_col : {n : ℕ |
        Homomorphic (simpleGraphToRelStructure (ksSubgraph d)) (completeGraph n)}.Nonempty := by
      rcases hcol_fin with ⟨n, hn⟩
      exact ⟨n, (simpleGraph_colorable_iff_homomorphic (ksSubgraph d) n).mp hn⟩
    have hmem := Nat.sInf_mem hne_col
    have hto4 : Homomorphic (simpleGraphToRelStructure (ksSubgraph d)) (completeGraph 4) :=
      hmem.trans ⟨{
        toFun := Fin.castLE hle4
        map_rel' := fun _ x hx => fun hEq => hx (Fin.castLE_injective hle4 hEq) }⟩
    exact not_four_colorable_ksSubgraph hd
      ((simpleGraph_colorable_iff_homomorphic (ksSubgraph d) 4).mpr hto4)

/-- **Relational-Structure Form of the $n = 3$ Quantum Chromatic Gap (`Section 4.3`,
`arXiv:2503.23206v1`, p. 22)**: for every Hilbert-space dimension $d \ge 3$, there exists a finite
loopless symmetric graph $\mathbf{X}$ (`RelStructure.{0, 0} binarySig`) such that
$\chi_d(\mathbf{X}) = 3$ and $\chi(\mathbf{X}) \ge 5 = 2 \cdot 3 - 1$. -/
theorem thm_quantum_chromatic_gap_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ (X : RelStructure.{0, 0} binarySig) (_ : Fintype X.Carrier),
      IsLooplessDigraph X ∧
      (∀ u v : X.Carrier, ![u, v] ∈ X.rel () → ![v, u] ∈ X.rel ()) ∧
      quantumChromaticNumber d X = 3 ∧
      5 ≤ graphChromaticNumber X := by
  obtain ⟨V, hfin, G, hq, hchi⟩ := thm_quantum_chromatic_gap_three_simpleGraph hd
  let _ : Fintype V := hfin
  have hcol_fin : ∃ n : ℕ, G.Colorable n := ⟨Fintype.card V, G.colorable_of_fintype⟩
  rw [simpleGraph_chromaticNumber_eq G hcol_fin] at hchi
  refine ⟨simpleGraphToRelStructure G, hfin, isLooplessDigraph_simpleGraphToRelStructure G,
    fun u v huv => G.symm.symm u v huv, hq, ?_⟩
  exact Nat.cast_le.mp hchi

/-! ## Section 4: General $n \ge 3$ Quantum Chromatic Gap (Theorem 28, Ciardo, LICS 2024) -/

section GeneralQuantumGap

private lemma ksRayGen_binaryPVM_eq {d n : ℕ}
    {b₁ b₂ : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))}
    {k₁ k₂ : Fin d} {v : EuclideanSpace ℂ (Fin d)}
    (hv₁ : b₁ k₁ = v) {a b : Fin n} (hab : a ≠ b) (hv₂ : b₂ k₂ = v) :
    pvmOfOrthonormalBasis b₁ (knRayTupleGen k₁ a b) =
      pvmOfOrthonormalBasis b₂ (knRayTupleGen k₂ a b) := by
  ext y x
  rw [pvmOfOrthonormalBasis_E, pvmOfOrthonormalBasis_E]
  by_cases ha : y = a <;> by_cases hb : y = b
  · exact absurd (ha.symm.trans hb) hab
  · have hf_eq : ∀ (k : Fin d),
        (Finset.univ.filter fun j => knRayTupleGen k a b j = y) = {k} := by
      intro k
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, knRayTupleGen_apply]
      by_cases hj : j = k
      · simp [hj, ha]
      · simp [hj, Ne.symm hb]
    rw [hf_eq k₁, hf_eq k₂, Finset.sum_singleton, Finset.sum_singleton, hv₁, hv₂]
  · have hf_eq : ∀ (k : Fin d),
        (Finset.univ.filter fun j => knRayTupleGen k a b j = y) = Finset.univ.erase k := by
      intro k
      ext j
      rw [Finset.mem_filter, Finset.mem_erase]
      simp only [Finset.mem_univ, true_and, and_true, knRayTupleGen_apply]
      by_cases hj : j = k
      · simp [hj, Ne.symm ha]
      · simp [hj, hb]
    have hs₁ : (∑ j ∈ Finset.univ.erase k₁, ⟪b₁ j, x⟫_ℂ • b₁ j) =
        x - ⟪b₁ k₁, x⟫_ℂ • b₁ k₁ := by
      rw [eq_sub_iff_add_eq, add_comm]
      have hall := b₁.sum_repr' x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)] at hall
      exact hall
    have hs₂ : (∑ j ∈ Finset.univ.erase k₂, ⟪b₂ j, x⟫_ℂ • b₂ j) =
        x - ⟪b₂ k₂, x⟫_ℂ • b₂ k₂ := by
      rw [eq_sub_iff_add_eq, add_comm]
      have hall := b₂.sum_repr' x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₂)] at hall
      exact hall
    rw [hf_eq k₁, hf_eq k₂, hs₁, hs₂, hv₁, hv₂]
  · have hf_eq : ∀ (k : Fin d),
        (Finset.univ.filter fun j => knRayTupleGen k a b j = y) = ∅ := by
      intro k
      ext j
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, knRayTupleGen_apply]
      by_cases hj : j = k
      · simp [hj, Ne.symm ha]
      · simp [hj, Ne.symm hb]
    rw [hf_eq k₁, hf_eq k₂]
    simp

private abbrev KSGenParam (d n : ℕ) : Type :=
  Option ((Fin 3 ↪ Fin d) × Fin 36) × (Fin d → Fin n)

private noncomputable def ksGenParamPVM {d n : ℕ} (q : KSGenParam d n) :
    PVM (EuclideanSpace ℂ (Fin d)) (Fin n) :=
  match q.1 with
  | none => pvmOfOrthonormalBasis (EuclideanSpace.basisFun (Fin d) ℂ) q.2
  | some (ι, t) => pvmOfOrthonormalBasis (ksPaddedBasis ι t) q.2

private noncomputable def KSGenPVMSet (d n : ℕ) :
    Set (PVM (EuclideanSpace ℂ (Fin d)) (Fin n)) :=
  Set.range (ksGenParamPVM (d := d) (n := n))

private noncomputable instance instFintypeKSGenPVMSet (d n : ℕ) :
    Fintype (KSGenPVMSet d n) := by
  have _ : Finite (KSGenParam d n) := inferInstance
  have _ : Finite (KSGenPVMSet d n) := Set.finite_range _
  exact Fintype.ofFinite (KSGenPVMSet d n)

private noncomputable def ksGenSubgraph (d n : ℕ) [NeZero d] :
    SimpleGraph (KSGenPVMSet d n) where
  Adj P Q :=
    ![P.1, Q.1] ∈ (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph n)).rel ()
  symm := ⟨fun _ _ h => quantumCompleteGraph_rel_symm h⟩
  loopless := ⟨fun P h => quantumCompleteGraph_rel_irrefl P.1 h⟩

private def homKSGenSubgraphToQuantumKn (d n : ℕ) [NeZero d] :
    Hom (simpleGraphToRelStructure (ksGenSubgraph d n))
      (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph n)) where
  toFun := Subtype.val
  map_rel' u x hx := by
    cases u
    have hx' : (ksGenSubgraph d n).Adj (x (0 : Fin 2)) (x (1 : Fin 2)) :=
      (mem_simpleGraphToRelStructure_rel_iff (ksGenSubgraph d n) () x).mp hx
    have hvec : (Subtype.val ∘ x : Fin 2 → PVM (EuclideanSpace ℂ (Fin d)) (Fin n)) =
        ![(x (0 : Fin 2)).1, (x (1 : Fin 2)).1] := by
      funext i
      fin_cases i <;> rfl
    change (Subtype.val ∘ x : Fin 2 → PVM (EuclideanSpace ℂ (Fin d)) (Fin n)) ∈
      (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph n)).rel ()
    rw [hvec]
    exact hx'

private lemma ksGenSubgraph_quantumChromaticNumber_le (d n : ℕ) [NeZero d] :
    quantumChromaticNumber d (simpleGraphToRelStructure (ksGenSubgraph d n)) ≤ n :=
  Nat.sInf_le ⟨homKSGenSubgraphToQuantumKn d n⟩

private lemma pvmOfOrthonormalBasis_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ι U W : Type*} [Fintype ι] [Fintype U]
    [DecidableEq U] [Fintype W] [DecidableEq W]
    (b : OrthonormalBasis ι ℂ H) (g : U → W) (f : ι → U) :
    pvmOfOrthonormalBasis b (g ∘ f) = (pvmOfOrthonormalBasis b f).map g := by
  rw [pvmOfOrthonormalBasis, pvmOfOrthonormalBasis, PVM.map_map]

private lemma quantumChromaticNumber_ksGenSubgraph_ge {d n : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n)
    [NeZero d] :
    n ≤ quantumChromaticNumber d (simpleGraphToRelStructure (ksGenSubgraph d n)) := by
  by_contra hlt
  have hne_set :
      {m : ℕ | Homomorphic (simpleGraphToRelStructure (ksGenSubgraph d n))
        (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph m))}.Nonempty :=
    ⟨n, ⟨homKSGenSubgraphToQuantumKn d n⟩⟩
  have hmem := Nat.sInf_mem hne_set
  change Homomorphic (simpleGraphToRelStructure (ksGenSubgraph d n))
    (quantumStructure (EuclideanSpace ℂ (Fin d))
      (completeGraph (quantumChromaticNumber d
        (simpleGraphToRelStructure (ksGenSubgraph d n))))) at hmem
  set q := quantumChromaticNumber d (simpleGraphToRelStructure (ksGenSubgraph d n))
  obtain ⟨f⟩ := hmem
  let liftConst (a : Fin n) : KSGenPVMSet d n :=
    ⟨ksGenParamPVM (none, fun _ => a), ⟨(none, fun _ => a), rfl⟩⟩
  let H := EuclideanSpace ℂ (Fin d)
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let v0 : Fin n := ⟨0, by omega⟩
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    obtain ⟨u, _⟩ := (f (liftConst v0)).exists_ne_zero
    exact Fin.elim0 (hq0 ▸ u)
  have hq_lt : q < n := by omega
  have hclique : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ →
      ![(f (liftConst a₁)), (f (liftConst a₂))] ∈
        (quantumStructure H (completeGraph q)).rel () := by
    intro a₁ a₂ ha
    have hadj : (ksGenSubgraph d n).Adj (liftConst a₁) (liftConst a₂) :=
      pvmOfOrthonormalBasis_mem_quantumCompleteGraph b fun _ => ha
    have hm := f.map_rel () (x := ![liftConst a₁, liftConst a₂]) hadj
    have hvec : (f.toFun ∘ ![liftConst a₁, liftConst a₂] : Fin 2 → PVM H (Fin q)) =
        ![f (liftConst a₁), f (liftConst a₂)] := by
      funext i; fin_cases i <;> rfl
    exact hvec ▸ hm
  have hprod_diag : ∀ (a₁ a₂ : Fin n) (u : Fin q), a₁ ≠ a₂ →
      (f (liftConst a₁)).E u * (f (liftConst a₂)).E u = 0 := by
    intro a₁ a₂ u ha
    rcases (mem_quantumCompleteGraph_rel_iff (f (liftConst a₁)) (f (liftConst a₂))).mp
        (hclique a₁ a₂ ha) with ⟨F, hsupp, hm0, hm1⟩
    have h0' : (f (liftConst a₁)).E u = ∑ z : Fin 2 → Fin q with z 0 = u, F.E z :=
      congrFun (congrArg PVM.E hm0) u
    have h1' : (f (liftConst a₂)).E u = ∑ z : Fin 2 → Fin q with z 1 = u, F.E z :=
      congrFun (congrArg PVM.E hm1) u
    rw [h0', h1', F.sum_filter_mul_sum_filter]
    refine Finset.sum_eq_zero fun z hz => hsupp z fun hne => ?_
    have hz' := (Finset.mem_filter.mp hz).2
    exact hne (hz'.1.trans hz'.2.symm)
  have hP_proj : ∀ a : Fin n, ∀ u : Fin q,
      IsStarProjection ((f (liftConst a)).E u) :=
    fun a u => (f (liftConst a)).isStarProjection u
  have hsum_id : ∑ u : Fin q, ∑ a : Fin n, (f (liftConst a)).E u =
      (n : ℂ) • (1 : H →ₗ[ℂ] H) := by
    rw [Finset.sum_comm]
    calc
      ∑ a : Fin n, ∑ u : Fin q, (f (liftConst a)).E u
        = ∑ _a : Fin n, (1 : H →ₗ[ℂ] H) :=
          Finset.sum_congr rfl fun a _ => (f (liftConst a)).sum_eq_one
      _ = (n : ℂ) • (1 : H →ₗ[ℂ] H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  have hnorm_v : ‖(b ⟨0, by omega⟩ : H)‖ = 1 :=
    b.orthonormal.1 ⟨0, by omega⟩
  let v : H := b ⟨0, by omega⟩
  have hnorm_v' : ‖v‖ = 1 := hnorm_v
  have hinner_sum_eq :
      ∑ u : Fin q, ∑ a : Fin n, ‖(f (liftConst a)).E u v‖ ^ 2 = (n : ℝ) := by
    have h1 :
        ⟪v, (∑ u : Fin q, ∑ a : Fin n, (f (liftConst a)).E u) v⟫_ℂ = (n : ℂ) := by
      rw [hsum_id]
      simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm_v']
    rw [LinearMap.sum_apply] at h1
    have h2 : ∑ u : Fin q, ⟪v, ∑ a : Fin n, (f (liftConst a)).E u v⟫_ℂ = (n : ℂ) := by
      simpa only [LinearMap.sum_apply, inner_sum] using h1
    have hterms : ∀ u : Fin q, ∀ a : Fin n,
        ⟪v, (f (liftConst a)).E u v⟫_ℂ = ((‖(f (liftConst a)).E u v‖ ^ 2 : ℝ) : ℂ) :=
      fun u a => by exact_mod_cast isStarProjection_inner_apply_eq_norm_sq (hP_proj a u) v
    simp_rw [inner_sum, hterms] at h2
    exact_mod_cast h2
  have hu_le1 : ∀ u : Fin q, ∑ a : Fin n, ‖(f (liftConst a)).E u v‖ ^ 2 ≤ 1 := by
    intro u
    let S_u : H →ₗ[ℂ] H := ∑ a : Fin n, (f (liftConst a)).E u
    have hS_idem : IsIdempotentElem S_u := by
      change S_u * S_u = S_u
      dsimp only [S_u]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single a₁]
      · exact (hP_proj a₁ u).isIdempotentElem.eq
      · intro a₂ _ ha21
        exact hprod_diag a₁ a₂ u ha21.symm
      · intro hnot; exact (hnot (Finset.mem_univ a₁)).elim
    have hS_sa : IsSelfAdjoint S_u := by
      rw [isSelfAdjoint_iff]
      exact (star_sum (s := Finset.univ) (f := fun a => (f (liftConst a)).E u)).trans
        (Finset.sum_congr rfl fun a _ => (hP_proj a u).isSelfAdjoint.star_eq)
    have hS_proj : IsStarProjection S_u := (isStarProjection_iff S_u).mpr ⟨hS_idem, hS_sa⟩
    have hS_symm : S_u.IsSymmetricProjection :=
      LinearMap.isStarProjection_iff_isSymmetricProjection.mp hS_proj
    have hnorm_sq_le : ‖S_u v‖ ^ 2 ≤ 1 := by
      have horth : ⟪v - S_u v, S_u v⟫_ℂ = 0 := by
        rw [inner_sub_left, sub_eq_zero]
        calc
          ⟪v, S_u v⟫_ℂ = ⟪v, (S_u * S_u) v⟫_ℂ := by rw [hS_idem.eq]
          _ = ⟪S_u v, S_u v⟫_ℂ := (hS_symm.isPositive.isSymmetric v (S_u v)).symm
      have hpyth : ‖v‖ ^ 2 = ‖v - S_u v‖ ^ 2 + ‖S_u v‖ ^ 2 := by
        have horth' : ⟪S_u v, v - S_u v⟫_ℂ = 0 := by
          rw [← inner_conj_symm, horth, map_zero]
        have hvv : ⟪v, v⟫_ℂ = ⟪v - S_u v, v - S_u v⟫_ℂ + ⟪S_u v, S_u v⟫_ℂ := by
          conv_lhs => rw [show v = (v - S_u v) + S_u v by abel]
          rw [inner_add_left, inner_add_right, inner_add_right, horth, horth']
          ring
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
          inner_self_eq_norm_sq_to_K] at hvv
        exact_mod_cast hvv
      have hle1 : ‖v‖ ^ 2 = 1 := by rw [hnorm_v', one_pow]
      nlinarith [sq_nonneg ‖v - S_u v‖]
    have hinner_Sv :
        ((‖S_u v‖ ^ 2 : ℝ) : ℂ) = ⟪v, S_u v⟫_ℂ := by
      exact_mod_cast (isStarProjection_inner_apply_eq_norm_sq hS_proj v).symm
    have hsum_orth :
        ⟪v, S_u v⟫_ℂ = ∑ a : Fin n, ((‖(f (liftConst a)).E u v‖ ^ 2 : ℝ) : ℂ) := by
      simp only [S_u, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact_mod_cast isStarProjection_inner_apply_eq_norm_sq (hP_proj a u) v
    have hreal_eq : ‖S_u v‖ ^ 2 = ∑ a : Fin n, ‖(f (liftConst a)).E u v‖ ^ 2 := by
      exact_mod_cast (hinner_Sv.trans hsum_orth)
    linarith
  have hsum_le_q : ∑ u : Fin q, ∑ a : Fin n, ‖(f (liftConst a)).E u v‖ ^ 2 ≤ (q : ℝ) := by
    calc
      ∑ u : Fin q, ∑ a : Fin n, ‖(f (liftConst a)).E u v‖ ^ 2
        ≤ ∑ _u : Fin q, (1 : ℝ) := Finset.sum_le_sum fun u _ => hu_le1 u
      _ = (q : ℝ) := by simp
  rw [hinner_sum_eq] at hsum_le_q
  have hnq : n ≤ q := Nat.cast_le.mp hsum_le_q
  omega

private noncomputable def normalizeColoringPerm {V : Type*} {n K : ℕ} (hnK : n ≤ K)
    {v : Fin n → V} {c : V → Fin K} (hcd : ∀ a b : Fin n, a ≠ b → c (v a) ≠ c (v b)) :
    Equiv.Perm (Fin K) := by
  classical
  let S : Finset (Fin K) := Finset.univ.image (fun a : Fin n => c (v a))
  have hinj_v : Function.Injective (fun a : Fin n => c (v a)) := by
    intro a b hEq
    by_contra hab
    exact hcd a b hab hEq
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h => hinj_v h),
      Finset.card_univ, Fintype.card_fin]
  let remFinset : Finset (Fin K) := Finset.univ \ S
  have hrem_card : remFinset.card = K - n := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hS_card]
  let remEquiv : Fin (K - n) ≃ remFinset :=
    (Fin.castOrderIso hrem_card.symm).toEquiv.trans (Finset.equivFin remFinset).symm
  let gFun : Fin K → Fin K := fun idx =>
    if h : idx.1 < n then c (v ⟨idx.1, h⟩)
    else (remEquiv ⟨idx.1 - n, by omega⟩).1
  have hgInj : Function.Injective gFun := by
    intro x y hxy
    by_cases hx : x.1 < n <;> by_cases hy : y.1 < n
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      have hin := hinj_v hxy
      have hval : (⟨x.1, hx⟩ : Fin n).1 = (⟨y.1, hy⟩ : Fin n).1 := congrArg Fin.val hin
      exact Fin.ext hval
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      have hmemS : c (v ⟨x.1, hx⟩) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hmemR : (remEquiv ⟨y.1 - n, by omega⟩).1 ∈ remFinset := (remEquiv _).2
      rw [hxy] at hmemS
      exact absurd hmemS (Finset.mem_sdiff.mp hmemR).2
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      have hmemS : c (v ⟨y.1, hy⟩) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hmemR : (remEquiv ⟨x.1 - n, by omega⟩).1 ∈ remFinset := (remEquiv _).2
      rw [← hxy] at hmemS
      exact absurd hmemS (Finset.mem_sdiff.mp hmemR).2
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      have heq1 := remEquiv.injective (Subtype.ext hxy)
      have heq2 := congrArg Fin.val heq1
      change x.1 - n = y.1 - n at heq2
      exact Fin.ext (by omega)
  have hgBij : Function.Bijective gFun :=
    (Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hgInj, rfl⟩
  exact (Equiv.ofBijective gFun hgBij).symm

private lemma normalizeColoringPerm_apply {V : Type*} {n K : ℕ} (hnK : n ≤ K)
    {v : Fin n → V} {c : V → Fin K} (hcd : ∀ a b : Fin n, a ≠ b → c (v a) ≠ c (v b))
    (a : Fin n) :
    normalizeColoringPerm hnK hcd (c (v a)) = Fin.castLE hnK a := by
  classical
  let σ := normalizeColoringPerm hnK hcd
  apply σ.symm.injective
  rw [σ.symm_apply_apply]
  have ha : (Fin.castLE hnK a).1 < n := a.2
  have hsymm : σ.symm (Fin.castLE hnK a) = c (v ⟨(Fin.castLE hnK a).1, ha⟩) := by
    simp only [σ, normalizeColoringPerm, Equiv.symm_symm, Equiv.ofBijective_apply]
    simp
  rw [hsymm]
  rfl

private lemma hasPrivateColumnExtra_congr_offDiag {n : ℕ}
    {g₁ g₂ : Fin n → Fin n → Fin (2 * n - 2)}
    (heq : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ → g₁ a₁ a₂ = g₂ a₁ a₂)
    (hp : HasPrivateColumnExtra n g₁) : HasPrivateColumnExtra n g₂ := by
  rw [hasPrivateColumnExtra_def] at hp ⊢
  rintro c ⟨a, hac, hga⟩
  obtain ⟨e, he_n, ⟨b, hbc, hgb⟩, hout⟩ := hp c ⟨a, hac, by
    rw [heq a c hac]
    exact hga⟩
  refine ⟨e, he_n, ⟨b, hbc, ?_⟩, fun x hxc y hyx => ?_⟩
  · rw [← heq c b hbc.symm]
    exact hgb
  · rw [← heq x y hyx.symm]
    exact hout x hxc y hyx

private lemma not_colorable_two_mul_sub_two_ksGenSubgraph {d n : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n)
    [NeZero d] :
    ¬ (ksGenSubgraph d n).Colorable (2 * n - 2) := by
  classical
  rintro ⟨C⟩
  let H := EuclideanSpace ℂ (Fin d)
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let liftStd (u : Fin d → Fin n) : KSGenPVMSet d n :=
    ⟨ksGenParamPVM (none, u), ⟨(none, u), rfl⟩⟩
  let liftKS (ι : Fin 3 ↪ Fin d) (t : Fin 36) (u : Fin d → Fin n) : KSGenPVMSet d n :=
    ⟨ksGenParamPVM (some (ι, t), u), ⟨(some (ι, t), u), rfl⟩⟩
  have hconst_eq : ∀ (ι : Fin 3 ↪ Fin d) (t : Fin 36) (a : Fin n),
      liftKS ι t (fun _ => a) = liftStd (fun _ => a) := by
    intro ι t a
    apply Subtype.ext
    change pvmOfOrthonormalBasis (ksPaddedBasis ι t) (fun _ => a) =
      pvmOfOrthonormalBasis b (fun _ => a)
    rw [pvmOfOrthonormalBasis_const, pvmOfOrthonormalBasis_const]
  have hconst_clique : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ →
      (ksGenSubgraph d n).Adj (liftStd (fun _ => a₁)) (liftStd (fun _ => a₂)) := by
    intro a₁ a₂ ha
    exact pvmOfOrthonormalBasis_mem_quantumCompleteGraph b fun _ => ha
  have hcol_distinct : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ →
      C (liftStd (fun _ => a₁)) ≠ C (liftStd (fun _ => a₂)) :=
    fun a₁ a₂ ha => C.valid (hconst_clique a₁ a₂ ha)
  have hnK : n ≤ 2 * n - 2 := by omega
  let σ_perm := normalizeColoringPerm hnK (v := fun a => liftStd (fun _ => a)) hcol_distinct
  let C_norm : KSGenPVMSet d n → Fin (2 * n - 2) := fun P => σ_perm (C P)
  have hC_norm_const : ∀ a : Fin n,
      C_norm (liftStd (fun _ => a)) = Fin.castLE hnK a :=
    fun a => normalizeColoringPerm_apply hnK hcol_distinct a
  let c_std : (Fin d → Fin n) → Fin (2 * n - 2) := fun u => C_norm (liftStd u)
  have hc_std_adj : ∀ u v : Fin d → Fin n, (∀ k : Fin d, u k ≠ v k) → c_std u ≠ c_std v := by
    intro u v huv
    exact σ_perm.injective.ne (C.valid (pvmOfOrthonormalBasis_mem_quantumCompleteGraph b huv))
  obtain ⟨k₀, hk₀_priv, hk₀_uniq⟩ :=
    exact_one_priv_ray_of_kn_pow_coloring hd hn c_std hc_std_adj hC_norm_const
  have hex_pair : ∃ k₁ k₂ : Fin d, k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ := by
    let s1 : Finset (Fin d) := Finset.univ.erase k₀
    have hs1 : 2 ≤ s1.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k₁, hk₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
    let s2 : Finset (Fin d) := s1.erase k₁
    have hs2 : 1 ≤ s2.card := by
      rw [Finset.card_erase_of_mem hk₁_mem]
      omega
    obtain ⟨k₂, hk₂_mem⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
    have hk₁_ne₀ : k₁ ≠ k₀ := (Finset.mem_erase.mp hk₁_mem).1
    have hk₂_ne₁ : k₂ ≠ k₁ := (Finset.mem_erase.mp hk₂_mem).1
    have hk₂_ne₀ : k₂ ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk₂_mem)).1
    exact ⟨k₁, k₂, hk₁_ne₀.symm, hk₂_ne₀.symm, hk₂_ne₁.symm⟩
  obtain ⟨k₁, k₂, h01, h02, h12⟩ := hex_pair
  let embFun : Fin 3 → Fin d := ![k₀, k₁, k₂]
  have hembInj : Function.Injective embFun := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp only [embFun] at hxy ⊢
    · exact absurd hxy h01
    · exact absurd hxy h02
    · exact absurd hxy.symm h01
    · exact absurd hxy h12
    · exact absurd hxy.symm h02
    · exact absurd hxy.symm h12
  let ι : Fin 3 ↪ Fin d := ⟨embFun, hembInj⟩
  have hι_out : ∀ k : Fin d, k ∉ Set.range ι →
      ¬ HasPrivateColumnExtra n (knRayTable c_std k) := by
    intro k hk_not hk_priv
    apply hk_not
    refine ⟨0, ?_⟩
    exact (hk₀_uniq k hk_priv).symm
  have hray_indep : ∀ (t₁ t₂ : Fin 36) (r₁ r₂ : Fin 3),
      ksTriads t₁ r₁ = ksTriads t₂ r₂ →
      ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ →
        liftKS ι t₁ (knRayTupleGen (ι r₁) a₁ a₂) =
          liftKS ι t₂ (knRayTupleGen (ι r₂) a₁ a₂) := by
    intro t₁ t₂ r₁ r₂ hray a₁ a₂ ha
    apply Subtype.ext
    change pvmOfOrthonormalBasis (ksPaddedBasis ι t₁) (knRayTupleGen (ι r₁) a₁ a₂) =
      pvmOfOrthonormalBasis (ksPaddedBasis ι t₂) (knRayTupleGen (ι r₂) a₁ a₂)
    refine ksRayGen_binaryPVM_eq rfl ha ?_
    rw [ksPaddedBasis_apply, ksPaddedBasis_apply,
      ksPaddedBasisVec_ray_eq, ksPaddedBasisVec_ray_eq, hray]
  let val : Fin 49 → Bool := fun i =>
    if hex : ∃ p : Fin 36 × Fin 3, ksTriads p.1 p.2 = i then
      let tr := Classical.choose hex
      decide (HasPrivateColumnExtra n
        (knRayTable (fun u => C_norm (liftKS ι tr.1 u)) (ι tr.2)))
    else false
  have hval_triad : ∀ (t : Fin 36) (r : Fin 3),
      val (ksTriads t r) =
        decide (HasPrivateColumnExtra n
          (knRayTable (fun u => C_norm (liftKS ι t u)) (ι r))) := by
    intro t r
    have hex : ∃ p : Fin 36 × Fin 3, ksTriads p.1 p.2 = ksTriads t r := ⟨(t, r), rfl⟩
    have hspec := Classical.choose_spec hex
    simp only [val, hex, ↓reduceDIte]
    have hdiff_eq : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ →
        knRayTable (fun u => C_norm (liftKS ι (Classical.choose hex).1 u))
          (ι (Classical.choose hex).2) a₁ a₂ =
        knRayTable (fun u => C_norm (liftKS ι t u)) (ι r) a₁ a₂ := by
      intro a₁ a₂ ha
      rw [knRayTable_apply, knRayTable_apply]
      exact congrArg C_norm (hray_indep _ t _ r hspec a₁ a₂ ha)
    have htable :
        HasPrivateColumnExtra n
          (knRayTable (fun u => C_norm (liftKS ι (Classical.choose hex).1 u))
            (ι (Classical.choose hex).2)) ↔
        HasPrivateColumnExtra n (knRayTable (fun u => C_norm (liftKS ι t u)) (ι r)) :=
      ⟨hasPrivateColumnExtra_congr_offDiag hdiff_eq,
       hasPrivateColumnExtra_congr_offDiag fun a₁ a₂ ha => (hdiff_eq a₁ a₂ ha).symm⟩
    exact decide_eq_decide.mpr htable
  have hall_triads : ∀ t : Fin 36,
      (∑ r : Fin 3, if val (ksTriads t r) then (1 : ℕ) else 0) = 1 := by
    intro t
    let c_t : (Fin d → Fin n) → Fin (2 * n - 2) := fun u => C_norm (liftKS ι t u)
    have hc_t_adj : ∀ u v : Fin d → Fin n, (∀ k : Fin d, u k ≠ v k) → c_t u ≠ c_t v := by
      intro u v huv
      exact σ_perm.injective.ne (C.valid
        (pvmOfOrthonormalBasis_mem_quantumCompleteGraph (ksPaddedBasis ι t) huv))
    have hc_t_const : ∀ a : Fin n, c_t (fun _ => a) = Fin.castLE hnK a := by
      intro a
      change C_norm (liftKS ι t (fun _ => a)) = Fin.castLE hnK a
      rw [hconst_eq ι t a]
      exact hC_norm_const a
    obtain ⟨r_t, hr_t, hr_t_uniq⟩ :=
      exact_one_priv_ray_of_kn_pow_coloring hd hn c_t hc_t_adj hc_t_const
    have hout_false : ∀ k : Fin d, k ∉ Set.range ι →
        ¬ HasPrivateColumnExtra n (knRayTable c_t k) := by
      intro k hk_not hk_priv
      have hdiff_eq : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ →
          knRayTable c_t k a₁ a₂ = knRayTable c_std k a₁ a₂ := by
        intro a₁ a₂ ha
        rw [knRayTable_apply, knRayTable_apply]
        dsimp [c_t, c_std]
        congr 1
        apply Subtype.ext
        change pvmOfOrthonormalBasis (ksPaddedBasis ι t) (knRayTupleGen k a₁ a₂) =
          pvmOfOrthonormalBasis b (knRayTupleGen k a₁ a₂)
        refine ksRayGen_binaryPVM_eq (v := EuclideanSpace.single k (1 : ℂ)) ?_ ha ?_
        · rw [ksPaddedBasis_apply, ksPaddedBasisVec_eq_single_of_not_mem_range ι t hk_not]
        · simp [b, EuclideanSpace.basisFun_apply]
      have hk_std : HasPrivateColumnExtra n (knRayTable c_std k) :=
        hasPrivateColumnExtra_congr_offDiag hdiff_eq hk_priv
      exact hι_out k hk_not hk_std
    have hr_in_range : r_t ∈ Set.range ι := by
      by_contra hnot
      exact hout_false r_t hnot hr_t
    rcases hr_in_range with ⟨r₀, hr₀⟩
    rw [Finset.sum_eq_single r₀]
    · have hpriv_r0 : HasPrivateColumnExtra n (knRayTable c_t (ι r₀)) := hr₀ ▸ hr_t
      have hval_true : val (ksTriads t r₀) = true := by
        rw [hval_triad t r₀]
        exact decide_eq_true hpriv_r0
      simp [hval_true]
    · intro r _ hne
      have hir_ne : ι r ≠ r_t := by
        intro hEq
        exact hne (ι.injective (hEq.trans hr₀.symm))
      have hnot_r : ¬ HasPrivateColumnExtra n (knRayTable c_t (ι r)) :=
        fun hr' => hir_ne (hr_t_uniq (ι r) hr')
      have hval_false : val (ksTriads t r) = false := by
        rw [hval_triad t r]
        exact decide_eq_false hnot_r
      simp [hval_false]
    · intro hr₀_not; exact (hr₀_not (Finset.mem_univ r₀)).elim
  exact not_exists_ksTriads_valuation val hall_triads

/-- **`SimpleGraph` Form of Theorem 28 (`Section 4.3`, `arXiv:2503.23206v1`, p. 22, citing
Ciardo, LICS 2024, Cor. 35–Ex. 36)**: for every Hilbert-space dimension $d \ge 3$ and every
$n \ge 3$, there exists a finite simple graph $G$ whose $d$-dimensional quantum chromatic number
satisfies $\chi_d(G) = n$ (in particular $\chi_d(G) \le n$) while its classical chromatic number
satisfies $2n - 1 \le G.\mathrm{chromaticNumber}$. -/
theorem thm_quantum_chromatic_gap_simpleGraph {d n : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      quantumChromaticNumber d (simpleGraphToRelStructure G) = n ∧
      ((2 * n - 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  let _ : NeZero d := ⟨by omega⟩
  refine ⟨KSGenPVMSet d n, inferInstance, ksGenSubgraph d n, ?_, ?_⟩
  · exact le_antisymm
      (ksGenSubgraph_quantumChromaticNumber_le d n)
      (quantumChromaticNumber_ksGenSubgraph_ge hd hn)
  · have hcol_fin : ∃ m : ℕ, (ksGenSubgraph d n).Colorable m :=
      ⟨Fintype.card (KSGenPVMSet d n), (ksGenSubgraph d n).colorable_of_fintype⟩
    rw [simpleGraph_chromaticNumber_eq (ksGenSubgraph d n) hcol_fin]
    norm_cast
    by_contra hlt
    have hle :
        graphChromaticNumber (simpleGraphToRelStructure (ksGenSubgraph d n)) ≤ 2 * n - 2 := by
      omega
    have hne_col : {m : ℕ |
        Homomorphic (simpleGraphToRelStructure (ksGenSubgraph d n))
          (completeGraph m)}.Nonempty := by
      rcases hcol_fin with ⟨m, hm⟩
      exact ⟨m, (simpleGraph_colorable_iff_homomorphic (ksGenSubgraph d n) m).mp hm⟩
    have hmem := Nat.sInf_mem hne_col
    have hto : Homomorphic (simpleGraphToRelStructure (ksGenSubgraph d n))
        (completeGraph (2 * n - 2)) :=
      hmem.trans ⟨{
        toFun := Fin.castLE hle
        map_rel' := fun _ x hx => fun hEq => hx (Fin.castLE_injective hle hEq) }⟩
    exact not_colorable_two_mul_sub_two_ksGenSubgraph hd hn
      ((simpleGraph_colorable_iff_homomorphic (ksGenSubgraph d n) (2 * n - 2)).mpr hto)

/-- **Theorem 28 (`Section 4.3`, `arXiv:2503.23206v1`, p. 22, citing Ciardo, LICS 2024)**: for
every Hilbert-space dimension $d \ge 3$ and every $n \ge 3$, there exists a finite loopless
symmetric graph $\mathbf{X}$ (`RelStructure.{0, 0} binarySig`) such that $\chi_d(\mathbf{X}) = n$
and $\chi(\mathbf{X}) \ge 2n - 1$. -/
theorem thm_quantum_chromatic_gap {d n : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n) :
    ∃ (X : RelStructure.{0, 0} binarySig) (_ : Fintype X.Carrier),
      IsLooplessDigraph X ∧
      (∀ u v : X.Carrier, ![u, v] ∈ X.rel () → ![v, u] ∈ X.rel ()) ∧
      quantumChromaticNumber d X = n ∧
      2 * n - 1 ≤ graphChromaticNumber X := by
  obtain ⟨V, hfin, G, hq, hchi⟩ := thm_quantum_chromatic_gap_simpleGraph hd hn
  let _ : Fintype V := hfin
  have hcol_fin : ∃ m : ℕ, G.Colorable m := ⟨Fintype.card V, G.colorable_of_fintype⟩
  rw [simpleGraph_chromaticNumber_eq G hcol_fin] at hchi
  refine ⟨simpleGraphToRelStructure G, hfin, isLooplessDigraph_simpleGraphToRelStructure G,
    fun u v huv => G.symm.symm u v huv, hq, ?_⟩
  exact Nat.cast_le.mp hchi

end GeneralQuantumGap

end Papers.arxiv_2503_23206
