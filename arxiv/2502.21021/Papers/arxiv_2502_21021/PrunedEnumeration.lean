module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungki Kim, Phong Q. Nguyen, "On
   counterexamples to the Mertens conjecture", arXiv:2502.21021v1,
   https://arxiv.org/abs/2502.21021, DOI: https://doi.org/10.1007/s40993-024-00603-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeEnumeration

/-!
# Pruned Lattice Enumeration, Synchronization Invariants, and Beta Pruning

Formalization under standard Lean axioms of Subsection 3.1 (*Lattice point enumeration*, lines
421–560) of `main.tex` (`arXiv:2502.21021v1`), inside
`namespace Papers.arxiv_2502_21021`:

1. **Cylinder pruning regions $P_f(B, R)$** (`eqn:defPf`, lines 452–467): definition in real inner
   product spaces via Gram–Schmidt prefix-complement projections, monotonicity in $f$ and $R$,
   inclusion in $\mathrm{Ball}(0, R)$ and specialization $P_1(B, R) = \mathrm{Ball}(0, R)$, exact
   index bridge to `ZLattice.cylinderPruningSet`, and finiteness of pruned coefficient sets and
   translated lattice intersections $L \cap (\vec{t} + P_f(B, R))$.
2. **Pruned BDD enumeration for unbalanced lattices** (`alg:prunedEnum`, lines 468–541): lazy
   partial-sum synchronization table $\sigma_{i,k}$ (`line:optimization1`–`line:optimization5`),
   downward recurrence, suffix invariance, resynchronization correctness, and exact Gram–Schmidt
   center identity; Schnorr–Euchner zig-zag prefix-stopping characterization (`line:boundingfunc`);
   explicit downward `Finset` tree enumeration; coset-minimizing specification set vs. leaf half-up
   rounding set, soundness, $\mathbb{Z}\vec{b}_1$-coset completeness with exact distance
   preservation, and characterization of half-integer ties.
3. **Kim–Nguyen Beta pruning profile** (lines 550–556): mean $\mu_i = i / n$, standard deviation
   $\sigma_i = \sqrt{2 i (n - i) / (n^2 (n + 2))}$, squared pruning profile
   $f^2(i) = \mu_i + 2\sigma_i$, closed-ball containment of the resulting cylinder pruning region,
   and exact identification with the spherical Beta law, expectation, and standard deviation of
   squared orthogonal subspace projections on $\mathbb{R}^n$ (specialized to Gram–Schmidt
   prefix-complement subspaces).

## Main declarations (`namespace Papers.arxiv_2502_21021`)

- **Cylinder pruning regions**: `cylinderPruningRegion`, `cylinderPruningRegion_def`,
  `mem_cylinderPruningRegion_iff`, `zero_mem_cylinderPruningRegion`,
  `neg_mem_cylinderPruningRegion`, `cylinderPruningRegion_mono_left`,
  `cylinderPruningRegion_mono_right`, `cylinderPruningRegion_subset_closedBall`,
  `cylinderPruningRegion_subset_closedBall_of_mem_Icc`, `cylinderPruningRegion_const_one`,
  `sub_mem_cylinderPruningRegion_iff_mem_cylinderPruningSet`,
  `finite_setOf_sub_mem_cylinderPruningRegion`,
  `finite_span_inter_translate_cylinderPruningRegion`.
- **Synchronization table and center recurrence**: `enumSigma`, `enumSigma_def`, `enumSigma_of_le`,
  `enumSigma_eq_add`, `enumSigma_congr_of_le`, `enumSigma_resync_eq`,
  `add_enumSigma_succ_eq_enumCenter`.
- **Pruned BDD specification, tree enumeration, soundness, coset completeness, and tie repair**:
  `prunedBddEnsureSet`, `prunedEnumAlgSet`, `enumResidualSq_schnorrEuchnerZigZag_mono`,
  `le_iff_forall_le_schnorrEuchnerZigZag`, `prunedEnumTreeFinset`, `prunedEnumTreeFinset_def`,
  `coe_prunedEnumTreeFinset`, `mem_prunedEnumTreeFinset_iff`,
  `prunedEnumAlgSet_subset_prunedBddEnsureSet`, `finite_prunedBddEnsureSet`,
  `finite_prunedEnumAlgSet`, `update_roundHalfUp_mem_prunedEnumAlgSet`,
  `exists_mem_prunedEnumAlgSet_coset_of_mem_prunedBddEnsureSet`,
  `exists_prunedEnumAlgSet_ne_prunedBddEnsureSet`, `prunedEnumAlgSet_eq_prunedBddEnsureSet_iff`,
  `prunedEnumAlgSet_eq_prunedBddEnsureSet_of_no_tie`,
  `prunedEnumAlgSet_eq_prunedBddEnsureSet_of_eq_zero`.
- **Kim–Nguyen Beta pruning profile and spherical projection moments**:
  `kimNguyenBetaMean`, `kimNguyenBetaStdDev`, `kimNguyenPruningSq`,
  `cylinderPruningRegion_kimNguyen_subset_closedBall`,
  `kimNguyenPruningSq_eq_spherical_mean_add_two_stdDev`,
  `finrank_orthogonal_prefixSubmodule`,
  `kimNguyenPruningSq_projOrthoCompl_eq_spherical_mean_add_two_stdDev`.

## Source correspondence

Corresponds to Subsection 3.1 (`lines 421–560`) of `main.tex`:
- Ball projection bound (`lines 441–442`) and cylinder pruning region (`eqn:defPf`,
  `lines 452–467`): `cylinderPruningRegion`, `cylinderPruningRegion_subset_closedBall`,
  `cylinderPruningRegion_const_one`, `sub_mem_cylinderPruningRegion_iff_mem_cylinderPruningSet`,
  `finite_setOf_sub_mem_cylinderPruningRegion`,
  `finite_span_inter_translate_cylinderPruningRegion`.
- Pruned enumeration pseudocode (`alg:prunedEnum`, `lines 468–541`):
  - Synchronization table $\sigma_{i,k}$ (`line:optimization1`–`line:optimization5`,
    `lines 483–491, 508, 517–521`): `enumSigma`, `enumSigma_of_le`, `enumSigma_eq_add`,
    `enumSigma_congr_of_le`, `enumSigma_resync_eq`, `add_enumSigma_succ_eq_enumCenter`.
  - Bounding test and Schnorr–Euchner zig-zag traversal (`line:boundingfunc`, `lines 498–538`):
    `enumResidualSq_schnorrEuchnerZigZag_mono`, `le_iff_forall_le_schnorrEuchnerZigZag`,
    `prunedEnumTreeFinset`, `coe_prunedEnumTreeFinset`.
  - `\ENSURE` specification vs. leaf rule (`lines 477–481, 492, 502–504, 522`):
    `prunedBddEnsureSet`, `prunedEnumAlgSet`, `prunedEnumAlgSet_subset_prunedBddEnsureSet`,
    `exists_mem_prunedEnumAlgSet_coset_of_mem_prunedBddEnsureSet`,
    `exists_prunedEnumAlgSet_ne_prunedBddEnsureSet`, `prunedEnumAlgSet_eq_prunedBddEnsureSet_iff`,
    `prunedEnumAlgSet_eq_prunedBddEnsureSet_of_no_tie`.
- Beta pruning profile (`lines 550–556`): `kimNguyenBetaMean`, `kimNguyenBetaStdDev`,
  `kimNguyenPruningSq`, `cylinderPruningRegion_kimNguyen_subset_closedBall`,
  `kimNguyenPruningSq_eq_spherical_mean_add_two_stdDev`,
  `kimNguyenPruningSq_projOrthoCompl_eq_spherical_mean_add_two_stdDev`.

## Formalization notes

See `README.md#formalization-notes` (Note 1) regarding the leaf rounding step at $k = 1$
(`lines 477–481` vs. `lines 492, 502–504, 522`): when the leaf center $c_1$ lies on the
half-integer lattice $\mathbb{Z} + \tfrac{1}{2}$ (e.g. $\vec{t} = \tfrac{1}{2}\vec{b}_1$), both
$v_1 = \lfloor c_1 \rfloor$ and $v_1 = \lfloor c_1 + \tfrac{1}{2} \rfloor = \lfloor c_1 \rfloor + 1$
minimize $\|\vec{v} - \vec{t}\|$ along $\vec{v} + \mathbb{Z}\vec{b}_1$, whereas the pseudocode
ascends from $k = 1$ after visiting $\lfloor c_1 + \tfrac{1}{2} \rfloor$. Formalized via
`exists_prunedEnumAlgSet_ne_prunedBddEnsureSet`,
`exists_mem_prunedEnumAlgSet_coset_of_mem_prunedBddEnsureSet`,
`prunedEnumAlgSet_eq_prunedBddEnsureSet_iff`, and
`prunedEnumAlgSet_eq_prunedBddEnsureSet_of_no_tie`.
-/

public section

namespace Papers.arxiv_2502_21021

open ZLattice

/-! ## Cylinder Pruning Regions -/

section CylinderPruningRegion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cylinder pruning region `P_f(B, R)` associated with an indexed family `b : Fin n → E`,
a pruning profile `f : Fin n → ℝ`, and a radius `R : ℝ`, consisting of all `x : E` whose
orthogonal projections onto `(prefixSubmodule b (n - 1 - i))ᗮ` have norm at most `f i * R` for
every `i : Fin n`. -/
@[expose]
def cylinderPruningRegion {n : ℕ} (b : Fin n → E) (f : Fin n → ℝ) (R : ℝ) : Set E :=
  {x : E | ∀ i : Fin n, ‖projOrthoCompl b (n - 1 - i.1) x‖ ≤ f i * R}

/-- Definitional equality unfolding `cylinderPruningRegion`. -/
theorem cylinderPruningRegion_def {n : ℕ} (b : Fin n → E) (f : Fin n → ℝ) (R : ℝ) :
    cylinderPruningRegion b f R =
      {x : E | ∀ i : Fin n, ‖projOrthoCompl b (n - 1 - i.1) x‖ ≤ f i * R} := rfl

@[simp, grind =]
theorem mem_cylinderPruningRegion_iff {n : ℕ} (b : Fin n → E) (f : Fin n → ℝ) (R : ℝ) (x : E) :
    x ∈ cylinderPruningRegion b f R ↔
      ∀ i : Fin n, ‖projOrthoCompl b (n - 1 - i.1) x‖ ≤ f i * R := Iff.rfl

/-- Zero belongs to `cylinderPruningRegion b f R` whenever `0 ≤ f i * R` for all `i : Fin n`. -/
theorem zero_mem_cylinderPruningRegion {n : ℕ} (b : Fin n → E) {f : Fin n → ℝ} {R : ℝ}
    (hfR : ∀ i : Fin n, 0 ≤ f i * R) : (0 : E) ∈ cylinderPruningRegion b f R := by
  rw [mem_cylinderPruningRegion_iff]; intro i; rw [map_zero, norm_zero]; exact hfR i

/-- Central symmetry of `cylinderPruningRegion`: if `x` lies in `cylinderPruningRegion b f R`,
then so does `-x`. -/
theorem neg_mem_cylinderPruningRegion {n : ℕ} {b : Fin n → E} {f : Fin n → ℝ} {R : ℝ} {x : E}
    (hx : x ∈ cylinderPruningRegion b f R) : -x ∈ cylinderPruningRegion b f R := by
  rw [mem_cylinderPruningRegion_iff] at hx ⊢; intro i; rw [map_neg, norm_neg]; exact hx i

/-- Monotonicity of `cylinderPruningRegion b f R` in the pruning profile `f` for `0 ≤ R`. -/
theorem cylinderPruningRegion_mono_left {n : ℕ} (b : Fin n → E) {f₁ f₂ : Fin n → ℝ} {R : ℝ}
    (hf : f₁ ≤ f₂) (hR : 0 ≤ R) :
    cylinderPruningRegion b f₁ R ⊆ cylinderPruningRegion b f₂ R := fun x hx ↦ by
  rw [mem_cylinderPruningRegion_iff] at hx ⊢
  exact fun i ↦ (hx i).trans (mul_le_mul_of_nonneg_right (hf i) hR)

/-- Monotonicity of `cylinderPruningRegion b f R` in the radius `R` for nonnegative profiles `f`. -/
theorem cylinderPruningRegion_mono_right {n : ℕ} (b : Fin n → E) {f : Fin n → ℝ} {R₁ R₂ : ℝ}
    (hf : ∀ i : Fin n, 0 ≤ f i) (hR : R₁ ≤ R₂) :
    cylinderPruningRegion b f R₁ ⊆ cylinderPruningRegion b f R₂ := fun x hx ↦ by
  rw [mem_cylinderPruningRegion_iff] at hx ⊢
  exact fun i ↦ (hx i).trans (mul_le_mul_of_nonneg_left hR (hf i))

/-- Inclusion of `cylinderPruningRegion b f R` in the closed ball of radius `R` around `0` whenever
`0 < n`, `f (n - 1) ≤ 1`, and `0 ≤ R`. -/
theorem cylinderPruningRegion_subset_closedBall {n : ℕ} (b : Fin n → E) {f : Fin n → ℝ} {R : ℝ}
    (hn : 0 < n) (hf : f ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ 1) (hR : 0 ≤ R) :
    cylinderPruningRegion b f R ⊆ Metric.closedBall 0 R := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hi := (mem_cylinderPruningRegion_iff b f R x).mp hx ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  simp only [Nat.sub_self, projOrthoCompl_zero, ContinuousLinearMap.id_apply] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_right hf hR).trans_eq (one_mul R))

/-- Any pruning profile `f : Fin n → ℝ` valued in `[0, 1]` yields a cylinder pruning region
contained in `Metric.closedBall 0 R` for `0 < n` and `0 ≤ R`. -/
theorem cylinderPruningRegion_subset_closedBall_of_mem_Icc {n : ℕ} (b : Fin n → E)
    {f : Fin n → ℝ} {R : ℝ} (hn : 0 < n) (hf : ∀ i : Fin n, f i ∈ Set.Icc (0 : ℝ) 1)
    (hR : 0 ≤ R) :
    cylinderPruningRegion b f R ⊆ Metric.closedBall 0 R :=
  cylinderPruningRegion_subset_closedBall b hn (hf ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).2 hR

/-- Unpruned specialization: for `0 < n`, the constant-`1` cylinder pruning region coincides
with the closed Euclidean ball `Metric.closedBall 0 R`. -/
theorem cylinderPruningRegion_const_one {n : ℕ} (b : Fin n → E) (R : ℝ) (hn : 0 < n) :
    cylinderPruningRegion b (fun _ ↦ 1) R = Metric.closedBall 0 R := by
  ext x
  rw [mem_cylinderPruningRegion_iff, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun hx ↦ ?_, fun hx i ↦ (one_mul R).symm ▸ (norm_projOrthoCompl_le b _ x).trans hx⟩
  simpa only [Nat.sub_self, projOrthoCompl_zero, ContinuousLinearMap.id_apply, one_mul] using
    hx ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Exact index bridge between the ambient cylinder pruning region `cylinderPruningRegion b f R`
and the coefficient-space set `cylinderPruningSet b t (fun i ↦ f i * R)`. -/
theorem sub_mem_cylinderPruningRegion_iff_mem_cylinderPruningSet {n : ℕ} (b : Fin n → E)
    (f : Fin n → ℝ) (R : ℝ) (t : E) (v : Fin n → ℤ) :
    (∑ j : Fin n, (v j : ℝ) • b j) - t ∈ cylinderPruningRegion b f R ↔
      v ∈ cylinderPruningSet b t (fun i ↦ f i * R) := by
  rw [mem_cylinderPruningRegion_iff, mem_cylinderPruningSet_iff]
  refine ⟨fun h k ↦ ?_, fun h i ↦ ?_⟩
  · have hk := h ⟨n - 1 - k.1, by omega⟩
    rwa [show n - 1 - (n - 1 - k.1) = k.1 by omega] at hk
  · have hi := h ⟨n - 1 - i.1, by omega⟩
    rwa [show (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hi

/-- Unconditional finiteness of the set of integer coefficient vectors `v : Fin n → ℤ` whose
residual `(∑ j, v_j • b_j) - t` lies in `cylinderPruningRegion b f R` for a linearly independent
basis `b`. -/
theorem finite_setOf_sub_mem_cylinderPruningRegion {n : ℕ} {b : Fin n → E}
    (hb : LinearIndependent ℝ b) (t : E) (f : Fin n → ℝ) (R : ℝ) :
    {v : Fin n → ℤ | (∑ j : Fin n, (v j : ℝ) • b j) - t ∈ cylinderPruningRegion b f R}.Finite := by
  rw [show {v : Fin n → ℤ | (∑ j : Fin n, (v j : ℝ) • b j) - t ∈ cylinderPruningRegion b f R} =
    cylinderPruningSet b t (fun i ↦ f i * R) from
      Set.ext (sub_mem_cylinderPruningRegion_iff_mem_cylinderPruningSet b f R t)]
  exact finite_cylinderPruningSet hb t (fun i ↦ f i * R)

private lemma zsmul_eq_intCast_smul (z : ℤ) (u : E) : z • u = (z : ℝ) • u := by
  have hnat : ∀ k : ℕ, (k : ℤ) • u = (k : ℝ) • u := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_zsmul, one_zsmul, ih, Nat.cast_succ, add_smul, one_smul]
  cases z with
  | ofNat k => exact hnat k
  | negSucc k =>
    rw [Int.negSucc_eq, neg_zsmul, add_zsmul, one_zsmul, hnat k, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, neg_smul, add_smul, one_smul]

private lemma exists_coeff_of_mem_span_range {n : ℕ} (b : Fin n → E) {y : E}
    (hy : y ∈ Submodule.span ℤ (Set.range b)) :
    ∃ v : Fin n → ℤ, ∑ j : Fin n, (v j : ℝ) • b j = y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx₁ hx₂ =>
    rcases hx₁ with ⟨v₁, rfl⟩; rcases hx₂ with ⟨v₂, rfl⟩
    exact ⟨v₁ + v₂, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul a _ _ hx =>
    rcases hx with ⟨v, rfl⟩
    refine ⟨fun j ↦ a * v j, ?_⟩
    rw [zsmul_eq_intCast_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.cast_mul, mul_smul]

/-- Unconditional finiteness of the translated cylinder-pruned lattice intersection
`span ℤ (range b) ∩ (t + cylinderPruningRegion b f R)` for any linearly independent family `b`. -/
theorem finite_span_inter_translate_cylinderPruningRegion {n : ℕ} {b : Fin n → E}
    (hb : LinearIndependent ℝ b) (t : E) (f : Fin n → ℝ) (R : ℝ) :
    ((Submodule.span ℤ (Set.range b) : Set E) ∩
      ((t + ·) '' cylinderPruningRegion b f R)).Finite := by
  refine ((finite_cylinderPruningSet hb t (fun i ↦ f i * R)).image
    (fun v : Fin n → ℤ ↦ ∑ j : Fin n, (v j : ℝ) • b j)).subset ?_
  rintro y ⟨hy_span, x, hx_reg, rfl⟩
  obtain ⟨v, hv⟩ := exists_coeff_of_mem_span_range b hy_span
  exact ⟨v, (sub_mem_cylinderPruningRegion_iff_mem_cylinderPruningSet b f R t v).mp
    (by rwa [hv, add_sub_cancel_left]), hv⟩

end CylinderPruningRegion

/-! ## Synchronization Partial-Sum Table and Center Identity -/

section EnumSigma
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lazy partial-sum synchronization table entry
`σ_{i,k} = ∑_{j : Fin m | i ≤ j} (tCoeff j - v j) * gsoMu b j k` maintaining suffix contributions
to the `k`-th Gram–Schmidt center during depth-first tree enumeration. -/
@[expose]
noncomputable def enumSigma {m : ℕ} (b : Fin m → E) (tCoeff : Fin m → ℝ) (v : Fin m → ℤ)
    (i : ℕ) (k : Fin m) : ℝ :=
  ∑ j : Fin m with i ≤ j.1, (tCoeff j - (v j : ℝ)) * gsoMu b j k

/-- Definitional equality unfolding `enumSigma`. -/
theorem enumSigma_def {m : ℕ} (b : Fin m → E) (tCoeff : Fin m → ℝ) (v : Fin m → ℤ)
    (i : ℕ) (k : Fin m) :
    enumSigma b tCoeff v i k =
      ∑ j : Fin m with i ≤ j.1, (tCoeff j - (v j : ℝ)) * gsoMu b j k := rfl

/-- Boundary condition: `enumSigma b tCoeff v i k = 0` whenever `m ≤ i`. -/
@[simp]
theorem enumSigma_of_le {m : ℕ} (b : Fin m → E) (tCoeff : Fin m → ℝ) (v : Fin m → ℤ)
    {i : ℕ} (hi : m ≤ i) (k : Fin m) :
    enumSigma b tCoeff v i k = 0 := by
  rw [enumSigma_def]
  exact Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_filter.mp hj).2 (by omega)

/-- Downward recurrence for `enumSigma`:
`σ_{i,k} = σ_{i+1,k} + (t_i - v_i) μ_{i,k}` for every `i, k : Fin m`. -/
theorem enumSigma_eq_add {m : ℕ} (b : Fin m → E) (tCoeff : Fin m → ℝ) (v : Fin m → ℤ)
    (i k : Fin m) :
    enumSigma b tCoeff v i.1 k =
      enumSigma b tCoeff v (i.1 + 1) k + (tCoeff i - (v i : ℝ)) * gsoMu b i k := by
  rw [enumSigma_def, enumSigma_def]
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1) =
      insert i (Finset.univ.filter (fun j : Fin m ↦ i.1 + 1 ≤ j.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

/-- Suffix synchronization invariance: `enumSigma b tCoeff v r k` depends on `v` only through
coordinates `j` satisfying `r ≤ j.1`. -/
theorem enumSigma_congr_of_le {m : ℕ} (b : Fin m → E) (tCoeff : Fin m → ℝ)
    {v₁ v₂ : Fin m → ℤ} {r : ℕ} (hv : ∀ j : Fin m, r ≤ j.1 → v₁ j = v₂ j) (k : Fin m) :
    enumSigma b tCoeff v₁ r k = enumSigma b tCoeff v₂ r k := by
  rw [enumSigma_def, enumSigma_def]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hv j (Finset.mem_filter.mp hj).2]

/-- Lazy resynchronization identity: if `r₁ ≤ r₂` and `v₁` agrees with `v₂` on all indices `j ≥ r₂`
above the highest unsynchronized coordinate, accumulating `(t_j - v₂_j) μ_{j,k}` over `r₁ ≤ j < r₂`
onto the cached sum `enumSigma b tCoeff v₁ r₂ k` recovers `enumSigma b tCoeff v₂ r₁ k`. -/
theorem enumSigma_resync_eq {m : ℕ} (b : Fin m → E) (tCoeff : Fin m → ℝ)
    {v₁ v₂ : Fin m → ℤ} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hv : ∀ j : Fin m, r₂ ≤ j.1 → v₁ j = v₂ j) (k : Fin m) :
    enumSigma b tCoeff v₁ r₂ k +
        (∑ j : Fin m with r₁ ≤ j.1 ∧ j.1 < r₂, (tCoeff j - (v₂ j : ℝ)) * gsoMu b j k) =
      enumSigma b tCoeff v₂ r₁ k := by
  rw [enumSigma_congr_of_le b tCoeff hv k, enumSigma_def, enumSigma_def, add_comm]
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin m ↦ r₁ ≤ j.1 ∧ j.1 < r₂)
      (Finset.univ.filter fun j : Fin m ↦ r₂ ≤ j.1) :=
    Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  rw [← Finset.sum_union hdisj]
  congr 1; ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Exact Gram–Schmidt center identity: when `b` is linearly independent over `ℝ` and
`t = ∑ j, tCoeff j • b j`, `tCoeff k + enumSigma b tCoeff v (k + 1) k` equals `enumCenter b t v k`
for every `k : Fin m`. -/
theorem add_enumSigma_succ_eq_enumCenter {m : ℕ} {b : Fin m → E} (hb : LinearIndependent ℝ b)
    (tCoeff : Fin m → ℝ) {t : E} (ht : t = ∑ j : Fin m, tCoeff j • b j)
    (v : Fin m → ℤ) (k : Fin m) :
    tCoeff k + enumSigma b tCoeff v (k.1 + 1) k = enumCenter b t v k := by
  rw [enumCenter_def, ht, sum_inner, Finset.sum_div]
  have hterm : ∀ j : Fin m,
      inner ℝ (tCoeff j • b j) (gsoVec b k) / ‖gsoVec b k‖ ^ 2 = tCoeff j * gsoMu b j k :=
    fun j ↦ by rw [inner_smul_left, RCLike.conj_to_real, mul_div_assoc, ← gsoMu_def]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), gsoMu_self hb k, mul_one]
  have herase : ∑ j ∈ Finset.univ.erase k, tCoeff j * gsoMu b j k =
      ∑ j ∈ Finset.Ioi k, tCoeff j * gsoMu b j k := by
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_Ioi.mp hj).ne', Finset.mem_univ j⟩) fun j hj hnot ↦ ?_).symm
    have hjk : j < k := lt_of_le_of_ne (le_of_not_gt (Finset.mem_Ioi.not.mp hnot))
      (Finset.mem_erase.mp hj).1
    rw [gsoMu_eq_zero_of_lt b hjk, mul_zero]
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ k.1 + 1 ≤ j.1) = Finset.Ioi k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
    omega
  rw [herase, enumSigma_def, hfilt, add_sub_assoc, ← Finset.sum_sub_distrib]
  exact congrArg (tCoeff k + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

end EnumSigma

/-! ## Pruned BDD Specification, Tree Enumeration, Soundness, Coset Completeness, and Tie Repair -/

section PrunedEnumeration
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coset-minimizing pruned BDD specification set: integer coefficient vectors `v : Fin m → ℤ` in
`cylinderPruningSet b t R` such that no integer multiple of the first basis vector `b 0` strictly
reduces the distance from `(∑ j, v_j • b_j)` to `t`. -/
@[expose]
def prunedBddEnsureSet {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ) : Set (Fin m → ℤ) :=
  {v | v ∈ cylinderPruningSet b t R ∧
    ∀ h : 0 < m, ∀ x : ℤ,
      ¬ (‖(∑ j : Fin m, (v j : ℝ) • b j) + (x : ℝ) • b ⟨0, h⟩ - t‖ <
        ‖(∑ j : Fin m, (v j : ℝ) • b j) - t‖)}

/-- Definitional equality unfolding `prunedBddEnsureSet`. -/
theorem prunedBddEnsureSet_def {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ) :
    prunedBddEnsureSet b t R =
      {v | v ∈ cylinderPruningSet b t R ∧
        ∀ h : 0 < m, ∀ x : ℤ,
          ¬ (‖(∑ j : Fin m, (v j : ℝ) • b j) + (x : ℝ) • b ⟨0, h⟩ - t‖ <
            ‖(∑ j : Fin m, (v j : ℝ) • b j) - t‖)} := rfl

@[simp, grind =]
theorem mem_prunedBddEnsureSet_iff {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ)
    (v : Fin m → ℤ) :
    v ∈ prunedBddEnsureSet b t R ↔
      v ∈ cylinderPruningSet b t R ∧
        ∀ h : 0 < m, ∀ x : ℤ,
          ¬ (‖(∑ j : Fin m, (v j : ℝ) • b j) + (x : ℝ) • b ⟨0, h⟩ - t‖ <
            ‖(∑ j : Fin m, (v j : ℝ) • b j) - t‖) := Iff.rfl

/-- Leaf-rounded pruned enumeration set: integer coefficient vectors `v : Fin m → ℤ` in
`cylinderPruningSet b t R` whose first coordinate equals `roundHalfUp (enumCenter b t v 0)`. -/
@[expose]
def prunedEnumAlgSet {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ) : Set (Fin m → ℤ) :=
  {v | v ∈ cylinderPruningSet b t R ∧
    ∀ h : 0 < m, v ⟨0, h⟩ = roundHalfUp (enumCenter b t v ⟨0, h⟩)}

/-- Definitional equality unfolding `prunedEnumAlgSet`. -/
theorem prunedEnumAlgSet_def {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ) :
    prunedEnumAlgSet b t R =
      {v | v ∈ cylinderPruningSet b t R ∧
        ∀ h : 0 < m, v ⟨0, h⟩ = roundHalfUp (enumCenter b t v ⟨0, h⟩)} := rfl

@[simp, grind =]
theorem mem_prunedEnumAlgSet_iff {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ)
    (v : Fin m → ℤ) :
    v ∈ prunedEnumAlgSet b t R ↔
      v ∈ cylinderPruningSet b t R ∧
        ∀ h : 0 < m, v ⟨0, h⟩ = roundHalfUp (enumCenter b t v ⟨0, h⟩) := Iff.rfl

private lemma projOrthoCompl_sub_congr_of_le {m : ℕ} (b : Fin m → E) (t : E)
    {v₁ v₂ : Fin m → ℤ} {r : ℕ} (hv : ∀ j : Fin m, r ≤ j.1 → v₁ j = v₂ j) :
    projOrthoCompl b r ((∑ j : Fin m, (v₁ j : ℝ) • b j) - t) =
      projOrthoCompl b r ((∑ j : Fin m, (v₂ j : ℝ) • b j) - t) := by
  have hsub : ((∑ j : Fin m, (v₁ j : ℝ) • b j) - t) - ((∑ j : Fin m, (v₂ j : ℝ) • b j) - t) =
      ∑ j : Fin m, ((v₁ j : ℝ) - (v₂ j : ℝ)) • b j := by
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
  rw [← sub_eq_zero, ← map_sub, hsub, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : r ≤ j.1
  · rw [hv j hj, sub_self, zero_smul, map_zero]
  · rw [map_smul, projOrthoCompl_apply_of_lt b (Nat.lt_of_not_ge hj), smul_zero]

private lemma enumResidualSq_congr_of_le {m : ℕ} (b : Fin m → E) (t : E)
    {v₁ v₂ : Fin m → ℤ} {r : ℕ} (hv : ∀ j : Fin m, r ≤ j.1 → v₁ j = v₂ j) :
    enumResidualSq b t v₁ r = enumResidualSq b t v₂ r := by
  rw [enumResidualSq_def, enumResidualSq_def, projOrthoCompl_sub_congr_of_le b t hv]

/-- Monotonicity of the `k`-th squared residual along the Schnorr–Euchner zig-zag sequence at
coordinate `k`: updating `v k` to `schnorrEuchnerZigZag (enumCenter b t v k) s` produces
non-decreasing squared residuals `enumResidualSq` in `s : ℕ`. -/
theorem enumResidualSq_schnorrEuchnerZigZag_mono {m : ℕ} {b : Fin m → E}
    (hb : LinearIndependent ℝ b) (t : E) (v : Fin m → ℤ) (k : Fin m) {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) :
    enumResidualSq b t
        (Function.update v k (schnorrEuchnerZigZag (enumCenter b t v k) s₁)) k.1 ≤
      enumResidualSq b t
        (Function.update v k (schnorrEuchnerZigZag (enumCenter b t v k) s₂)) k.1 := by
  set c := enumCenter b t v k
  set u₁ := Function.update v k (schnorrEuchnerZigZag c s₁)
  set u₂ := Function.update v k (schnorrEuchnerZigZag c s₂)
  have hc₁ : enumCenter b t u₁ k = c :=
    enumCenter_congr_of_Ioi b t fun j hj ↦ Function.update_of_ne hj.ne' _ v
  have hc₂ : enumCenter b t u₂ k = c :=
    enumCenter_congr_of_Ioi b t fun j hj ↦ Function.update_of_ne hj.ne' _ v
  have hres : enumResidualSq b t u₁ (k.1 + 1) = enumResidualSq b t u₂ (k.1 + 1) :=
    enumResidualSq_congr_of_le b t fun j hj ↦ by
      have hne : j ≠ k := Fin.ne_of_val_ne (by omega)
      simp [u₁, u₂, hne]
  rw [enumResidualSq_eq_add_sq_mul hb t u₁ k, enumResidualSq_eq_add_sq_mul hb t u₂ k,
    hres, hc₁, hc₂]
  simp only [u₁, u₂, Function.update_self]
  have hsq : ((schnorrEuchnerZigZag c s₁ : ℝ) - c) ^ 2 ≤
      ((schnorrEuchnerZigZag c s₂ : ℝ) - c) ^ 2 := by
    rw [← sq_abs, ← sq_abs ((schnorrEuchnerZigZag c s₂ : ℝ) - c)]
    exact pow_le_pow_left₀ (abs_nonneg _) (schnorrEuchnerZigZag_dist_mono hs) 2
  exact add_le_add_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖gsoVec b k‖)) _

/-- Exact prefix-stopping property of the Schnorr–Euchner zig-zag enumeration at coordinate `k`:
an integer `z : ℤ` satisfies `enumResidualSq b t (Function.update v k z) k ≤ B` if and only if
every earlier step `s ≤ (schnorrEuchnerZigZag (enumCenter b t v k)).symm z` also satisfies the
bound, justifying termination of coordinate-`k` zig-zag search on the first bound violation. -/
theorem le_iff_forall_le_schnorrEuchnerZigZag {m : ℕ} {b : Fin m → E}
    (hb : LinearIndependent ℝ b) (t : E) (v : Fin m → ℤ) (k : Fin m) (B : ℝ) (z : ℤ) :
    enumResidualSq b t (Function.update v k z) k.1 ≤ B ↔
      ∀ s ≤ (schnorrEuchnerZigZag (enumCenter b t v k)).symm z,
        enumResidualSq b t
          (Function.update v k (schnorrEuchnerZigZag (enumCenter b t v k) s)) k.1 ≤ B := by
  refine ⟨fun hz s hs ↦ ?_, fun hall ↦ ?_⟩
  · have hmono := enumResidualSq_schnorrEuchnerZigZag_mono hb t v k hs
    rw [(schnorrEuchnerZigZag (enumCenter b t v k)).apply_symm_apply z] at hmono
    exact hmono.trans hz
  · have hself := hall ((schnorrEuchnerZigZag (enumCenter b t v k)).symm z) le_rfl
    rwa [(schnorrEuchnerZigZag (enumCenter b t v k)).apply_symm_apply z] at hself

private lemma abs_sub_enumCenter_le_of_residualSq_le {m : ℕ} {b : Fin m → E}
    (hb : LinearIndependent ℝ b) {t : E} {v : Fin m → ℤ} {k : Fin m} {r : ℝ} (hr : 0 ≤ r)
    (hk : enumResidualSq b t v k.1 ≤ r ^ 2) :
    |(v k : ℝ) - enumCenter b t v k| ≤ r / ‖gsoVec b k‖ := by
  have hnorm_pos : 0 < ‖gsoVec b k‖ := norm_pos_iff.mpr (gsoVec_ne_zero hb k)
  rw [le_div_iff₀ hnorm_pos]
  have hsq : (|(v k : ℝ) - enumCenter b t v k| * ‖gsoVec b k‖) ^ 2 ≤ r ^ 2 := by
    rw [mul_pow, sq_abs]
    calc ((v k : ℝ) - enumCenter b t v k) ^ 2 * ‖gsoVec b k‖ ^ 2
        ≤ enumResidualSq b t v (k.1 + 1) +
            ((v k : ℝ) - enumCenter b t v k) ^ 2 * ‖gsoVec b k‖ ^ 2 :=
          le_add_of_nonneg_left (enumResidualSq_nonneg b t v (k.1 + 1))
      _ = enumResidualSq b t v k.1 := (enumResidualSq_eq_add_sq_mul hb t v k).symm
      _ ≤ r ^ 2 := hk
  exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hnorm_pos.le) hr).mp hsq

private noncomputable def prunedEnumStep {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ)
    (kr : Fin m) (prev : Finset (Fin m → ℤ)) : Finset (Fin m → ℤ) :=
  let jR : Fin m := ⟨m - 1 - kr.1, by omega⟩
  @Finset.filter (Fin m → ℤ) (fun v ↦ enumResidualSq b t v kr.1 ≤ R jR ^ 2)
    (Classical.decPred _)
    (prev.biUnion fun u ↦
      let c := enumCenter b t u kr
      let B := R jR / ‖gsoVec b kr‖
      let cands : Finset ℤ := if kr.1 = 0 then {roundHalfUp c} else Finset.Icc ⌊c - B⌋ ⌈c + B⌉
      cands.image fun z ↦ Function.update u kr z)

private lemma mem_prunedEnumStep_iff {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ)
    (kr : Fin m) (prev : Finset (Fin m → ℤ)) (v : Fin m → ℤ) :
    v ∈ prunedEnumStep b t R kr prev ↔
      (∃ u ∈ prev, ∃ z ∈
        (if kr.1 = 0 then ({roundHalfUp (enumCenter b t u kr)} : Finset ℤ)
          else Finset.Icc
            ⌊enumCenter b t u kr - R ⟨m - 1 - kr.1, by omega⟩ / ‖gsoVec b kr‖⌋
            ⌈enumCenter b t u kr + R ⟨m - 1 - kr.1, by omega⟩ / ‖gsoVec b kr‖⌉),
        Function.update u kr z = v) ∧
      enumResidualSq b t v kr.1 ≤ R ⟨m - 1 - kr.1, by omega⟩ ^ 2 := by
  simp only [prunedEnumStep, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]

private noncomputable def prunedEnumSuffixFinset {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ) :
    ℕ → Finset (Fin m → ℤ)
  | 0 => {0}
  | n + 1 =>
    if hn : n + 1 ≤ m then
      prunedEnumStep b t R ⟨m - (n + 1), by omega⟩ (prunedEnumSuffixFinset b t R n)
    else
      prunedEnumSuffixFinset b t R n

/-- Explicit downward `Finset` enumeration of the cylinder-pruned search tree for an indexed
family `b : Fin m → E`, branching over
`[⌊c_k - R_{m-1-k}/‖b_k*‖⌋, ⌈c_k + R_{m-1-k}/‖b_k*‖⌉]` at internal levels `k ≥ 1`, rounding
`v_0 = roundHalfUp c_0` at the leaf `k = 0`, and filtering by the squared projected residual
bound `enumResidualSq b t v k ≤ R_{m-1-k}^2`. -/
noncomputable def prunedEnumTreeFinset {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ) :
    Finset (Fin m → ℤ) :=
  prunedEnumSuffixFinset b t R m

/-- Definitional equality unfolding `prunedEnumTreeFinset` via `Nat.rec`. -/
theorem prunedEnumTreeFinset_def {m : ℕ} (b : Fin m → E) (t : E) (R : Fin m → ℝ) :
    prunedEnumTreeFinset b t R =
      Nat.rec (motive := fun _ ↦ Finset (Fin m → ℤ)) {0}
        (fun n prev ↦
          if hn : n + 1 ≤ m then
            let kr : Fin m := ⟨m - (n + 1), by omega⟩
            let jR : Fin m := ⟨m - 1 - kr.1, by omega⟩
            @Finset.filter (Fin m → ℤ) (fun v ↦ enumResidualSq b t v kr.1 ≤ R jR ^ 2)
              (Classical.decPred _)
              (prev.biUnion fun u ↦
                let c := enumCenter b t u kr
                let B := R jR / ‖gsoVec b kr‖
                let cands : Finset ℤ :=
                  if kr.1 = 0 then {roundHalfUp c} else Finset.Icc ⌊c - B⌋ ⌈c + B⌉
                cands.image fun z ↦ Function.update u kr z)
          else prev)
        m := by
  have hsuf : ∀ n : ℕ, prunedEnumSuffixFinset b t R n =
      Nat.rec (motive := fun _ ↦ Finset (Fin m → ℤ)) {0}
        (fun n prev ↦
          if hn : n + 1 ≤ m then
            prunedEnumStep b t R ⟨m - (n + 1), by omega⟩ prev
          else prev) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [prunedEnumSuffixFinset]
      change (if hn : n + 1 ≤ m then prunedEnumStep b t R ⟨m - (n + 1), by omega⟩
          (prunedEnumSuffixFinset b t R n) else prunedEnumSuffixFinset b t R n) =
        if hn : n + 1 ≤ m then prunedEnumStep b t R ⟨m - (n + 1), by omega⟩ _ else _
      rw [ih]
  exact hsuf m

private lemma mem_prunedEnumSuffixFinset_iff {m : ℕ} {b : Fin m → E}
    (hb : LinearIndependent ℝ b) (t : E) {R : Fin m → ℝ} (hR : ∀ j : Fin m, 0 ≤ R j)
    (n : ℕ) (hn : n ≤ m) (v : Fin m → ℤ) :
    v ∈ prunedEnumSuffixFinset b t R n ↔
      (∀ j : Fin m, j.1 < m - n → v j = 0) ∧
      (∀ k : Fin m, m - n ≤ k.1 →
        enumResidualSq b t v k.1 ≤ R ⟨m - 1 - k.1, by omega⟩ ^ 2) ∧
      (∀ h0 : 0 < m, m - n = 0 → v ⟨0, h0⟩ = roundHalfUp (enumCenter b t v ⟨0, h0⟩)) := by
  induction n generalizing v with
  | zero =>
    rw [prunedEnumSuffixFinset, Nat.sub_zero, Finset.mem_singleton]
    refine ⟨fun hv ↦ ?_, fun ⟨hz, _, _⟩ ↦ funext fun j ↦ hz j j.2⟩
    subst hv
    exact ⟨fun _ _ ↦ rfl, fun k hk ↦ absurd hk (Nat.not_le.mpr k.2),
      fun h0 hm0 ↦ absurd hm0 h0.ne'⟩
  | succ n ih =>
    let kr : Fin m := ⟨m - (n + 1), by omega⟩
    rw [prunedEnumSuffixFinset, dite_eq_left hn, mem_prunedEnumStep_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, hu, z, hz_cand, rfl⟩, hres_kr⟩
      obtain ⟨hu_zero, hu_res, _⟩ := (ih (Nat.le_of_succ_le hn) u).mp hu
      have hcenter_eq : enumCenter b t (Function.update u kr z) kr = enumCenter b t u kr :=
        enumCenter_congr_of_Ioi b t fun j hj ↦ Function.update_of_ne hj.ne' z u
      refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_, fun h0 hr0 ↦ ?_⟩
      · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [kr]; omega))]
        exact hu_zero j (by omega)
      · rcases eq_or_lt_of_le hk with heq | hlt
        · have hk_eq : k = kr := Fin.ext heq.symm; subst hk_eq; exact hres_kr
        · rw [enumResidualSq_congr_of_le b t fun j hj ↦
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [kr]; omega)) z u]
          exact hu_res k (by omega)
      · have hkr_val : kr.1 = 0 := hr0
        rw [ite_eq_left hkr_val, Finset.mem_singleton] at hz_cand
        have hkr0 : kr = ⟨0, h0⟩ := Fin.ext hr0
        rw [← hkr0, Function.update_self, hcenter_eq, hz_cand]
    · rintro ⟨hv_zero, hv_res, hv_leaf⟩
      let u : Fin m → ℤ := Function.update v kr 0
      have huv : Function.update u kr (v kr) = v := by ext j; by_cases hj : j = kr <;> simp [u, hj]
      have hu_mem : u ∈ prunedEnumSuffixFinset b t R n := by
        rw [ih (Nat.le_of_succ_le hn)]
        refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_, fun _ hm0 ↦ absurd hm0 (by omega)⟩
        · by_cases hjk : j = kr
          · subst hjk; simp [u]
          · dsimp only [u]; rw [Function.update_of_ne hjk]
            exact hv_zero j (by have : j.1 ≠ m - (n + 1) := fun h ↦ hjk (Fin.ext h); omega)
        · rw [enumResidualSq_congr_of_le b t fun j hj ↦
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [kr]; omega)) 0 v]
          exact hv_res k (by omega)
      have hcenter_uv : enumCenter b t u kr = enumCenter b t v kr :=
        enumCenter_congr_of_Ioi b t fun j hj ↦ Function.update_of_ne hj.ne' 0 v
      refine ⟨⟨u, hu_mem, v kr, ?_, huv⟩, hv_res kr le_rfl⟩
      by_cases hr0 : kr.1 = 0
      · rw [ite_eq_left hr0, Finset.mem_singleton, hcenter_uv]
        have hm_pos : 0 < m := by omega
        rw [show kr = ⟨0, hm_pos⟩ from Fin.ext hr0]
        exact hv_leaf hm_pos hr0
      · rw [ite_eq_right hr0, Finset.mem_Icc, hcenter_uv]
        have habs := abs_sub_enumCenter_le_of_residualSq_le hb (hR ⟨m - 1 - kr.1, by omega⟩)
          (hv_res kr le_rfl)
        rw [abs_sub_le_iff] at habs
        exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩

/-- For a linearly independent family `b : Fin m → E` and nonnegative pruning radii `R ≥ 0`, the
constructive `Finset` `prunedEnumTreeFinset b t R` coincides as a set with
`prunedEnumAlgSet b t R`. -/
theorem coe_prunedEnumTreeFinset {m : ℕ} {b : Fin m → E} (hb : LinearIndependent ℝ b)
    (t : E) {R : Fin m → ℝ} (hR : ∀ j : Fin m, 0 ≤ R j) :
    (prunedEnumTreeFinset b t R : Set (Fin m → ℤ)) = prunedEnumAlgSet b t R := by
  ext v
  rw [Finset.mem_coe, prunedEnumTreeFinset, mem_prunedEnumSuffixFinset_iff hb t hR m le_rfl v,
    mem_prunedEnumAlgSet_iff, mem_cylinderPruningSet_iff_enumResidualSq_le b t hR v]
  simp only [Nat.sub_self, Nat.zero_le, forall_const]
  exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩,
    fun ⟨h2, h3⟩ ↦ ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), h2, h3⟩⟩

/-- Membership equivalence for `prunedEnumTreeFinset b t R` when `b` is linearly independent over
`ℝ` and `R ≥ 0`. -/
theorem mem_prunedEnumTreeFinset_iff {m : ℕ} {b : Fin m → E} (hb : LinearIndependent ℝ b)
    (t : E) {R : Fin m → ℝ} (hR : ∀ j : Fin m, 0 ≤ R j) (v : Fin m → ℤ) :
    v ∈ prunedEnumTreeFinset b t R ↔ v ∈ prunedEnumAlgSet b t R := by
  rw [← Finset.mem_coe, coe_prunedEnumTreeFinset hb t hR]

/-- Unconditional soundness of leaf-rounded pruned enumeration: for every linearly independent
basis `b : Fin m → E`, target `t : E`, and radius profile `R : Fin m → ℝ`,
`prunedEnumAlgSet b t R ⊆ prunedBddEnsureSet b t R`. -/
theorem prunedEnumAlgSet_subset_prunedBddEnsureSet {m : ℕ} {b : Fin m → E}
    (hb : LinearIndependent ℝ b) (t : E) (R : Fin m → ℝ) :
    prunedEnumAlgSet b t R ⊆ prunedBddEnsureSet b t R := by
  rintro v ⟨hv_cyl, hv_round⟩
  refine ⟨hv_cyl, fun hm x ↦ not_lt.mpr ?_⟩
  refine (forall_norm_sub_le_add_smul_first_iff hm hb t v).mpr ?_ x
  rw [hv_round hm, abs_sub_comm]
  exact abs_sub_roundHalfUp_le_half (enumCenter b t v ⟨0, hm⟩)

/-- Unconditional finiteness of `prunedBddEnsureSet b t R` for a linearly independent basis `b`. -/
theorem finite_prunedBddEnsureSet {m : ℕ} {b : Fin m → E} (hb : LinearIndependent ℝ b)
    (t : E) (R : Fin m → ℝ) : (prunedBddEnsureSet b t R).Finite :=
  (finite_cylinderPruningSet hb t R).subset fun _ hv ↦ hv.1

/-- Unconditional finiteness of `prunedEnumAlgSet b t R` for a linearly independent basis `b`. -/
theorem finite_prunedEnumAlgSet {m : ℕ} {b : Fin m → E} (hb : LinearIndependent ℝ b)
    (t : E) (R : Fin m → ℝ) : (prunedEnumAlgSet b t R).Finite :=
  (finite_cylinderPruningSet hb t R).subset fun _ hv ↦ hv.1

/-- Explicit `b 0`-coset update formula: for `hm : 0 < m`, `hb : LinearIndependent ℝ b`, and any
`v ∈ prunedBddEnsureSet b t R`, replacing `v 0` by `roundHalfUp (enumCenter b t v 0)` yields a
vector `v' ∈ prunedEnumAlgSet b t R` differing from `v` at `0` by `0` or `1`, lying in the same
`ℤ • b 0` lattice coset, and having the exact same Euclidean distance to `t`. -/
theorem update_roundHalfUp_mem_prunedEnumAlgSet {m : ℕ} {b : Fin m → E}
    (hm : 0 < m) (hb : LinearIndependent ℝ b) {t : E} {R : Fin m → ℝ} {v : Fin m → ℤ}
    (hv : v ∈ prunedBddEnsureSet b t R) :
    let v' := Function.update v ⟨0, hm⟩ (roundHalfUp (enumCenter b t v ⟨0, hm⟩))
    v' ∈ prunedEnumAlgSet b t R ∧
      v' ⟨0, hm⟩ - v ⟨0, hm⟩ ∈ ({0, 1} : Set ℤ) ∧
      (∑ j : Fin m, (v' j : ℝ) • b j) - (∑ j : Fin m, (v j : ℝ) • b j) ∈
        Submodule.span ℤ {b ⟨0, hm⟩} ∧
      ‖(∑ j : Fin m, (v' j : ℝ) • b j) - t‖ = ‖(∑ j : Fin m, (v j : ℝ) • b j) - t‖ := by
  let i₀ : Fin m := ⟨0, hm⟩
  set c₀ : ℝ := enumCenter b t v i₀
  set z₀ : ℤ := v i₀
  set z₀' : ℤ := roundHalfUp c₀
  set v' : Fin m → ℤ := Function.update v i₀ z₀'
  obtain ⟨hv_cyl, hv_min⟩ := (mem_prunedBddEnsureSet_iff b t R v).mp hv
  have habs : |(z₀ : ℝ) - c₀| ≤ 1 / 2 :=
    (forall_norm_sub_le_add_smul_first_iff hm hb t v).mp fun x ↦ not_lt.mp (hv_min hm x)
  obtain ⟨hlow, hhigh⟩ := abs_sub_le_iff.mp habs
  have hc_v' : enumCenter b t v' i₀ = c₀ :=
    enumCenter_congr_of_Ioi b t fun j hj ↦ Function.update_of_ne hj.ne' z₀' v
  have hdiff_sum : (∑ j : Fin m, (v' j : ℝ) • b j) - (∑ j : Fin m, (v j : ℝ) • b j) =
      (z₀' - z₀) • b i₀ := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have herase : ∑ j ∈ Finset.univ.erase i₀, ((v' j : ℝ) • b j - (v j : ℝ) • b j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [show v' j = v j from Function.update_of_ne (Finset.mem_erase.mp hj).1 z₀' v, sub_self]
    rw [herase, add_zero, show v' i₀ = z₀' from Function.update_self i₀ z₀' v,
      ← sub_smul, ← Int.cast_sub, ← zsmul_eq_intCast_smul]
  have hspan : (∑ j : Fin m, (v' j : ℝ) • b j) - (∑ j : Fin m, (v j : ℝ) • b j) ∈
      Submodule.span ℤ {b i₀} :=
    hdiff_sum ▸ Submodule.mem_span_singleton.mpr ⟨z₀' - z₀, rfl⟩
  have hstep_and_dist : z₀' - z₀ ∈ ({0, 1} : Set ℤ) ∧
      ‖(∑ j : Fin m, (v' j : ℝ) • b j) - t‖ = ‖(∑ j : Fin m, (v j : ℝ) • b j) - t‖ := by
    rcases lt_or_eq_of_le (by linarith : c₀ - 1 / 2 ≤ (z₀ : ℝ)) with hlt | heq
    · have hz_eq : z₀ = z₀' := eq_roundHalfUp_iff.mpr ⟨hlt, by linarith⟩
      have hv'_eq : v' = v := by ext j; by_cases hj : j = i₀ <;> simp [v', z₀, hj, hz_eq]
      exact ⟨by simp [← hz_eq], by rw [hv'_eq]⟩
    · have hc_half : c₀ = (z₀ : ℝ) + 1 / 2 := by linarith
      have hz'_eq : z₀' = z₀ + 1 := by
        rw [show z₀' = roundHalfUp c₀ from rfl, roundHalfUp_def, hc_half,
          show (z₀ : ℝ) + 1 / 2 + 1 / 2 = ((z₀ + 1 : ℤ) : ℝ) by push_cast; ring,
          Int.floor_intCast]
      refine ⟨by simp [hz'_eq], ?_⟩
      have hres1 : enumResidualSq b t v' 1 = enumResidualSq b t v 1 :=
        enumResidualSq_congr_of_le b t fun j hj ↦
          Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [i₀]; omega)) z₀' v
      have hsq : ‖(∑ j : Fin m, (v' j : ℝ) • b j) - t‖ ^ 2 =
          ‖(∑ j : Fin m, (v j : ℝ) • b j) - t‖ ^ 2 := by
        rw [← enumResidualSq_zero b t v', ← enumResidualSq_zero b t v,
          enumResidualSq_eq_add_sq_mul hb t v' i₀, enumResidualSq_eq_add_sq_mul hb t v i₀]
        have hi0_succ : i₀.1 + 1 = 1 := rfl
        rw [hi0_succ, hres1, hc_v', show v' i₀ = z₀' from Function.update_self i₀ z₀' v,
          show v i₀ = z₀ from rfl, show enumCenter b t v i₀ = c₀ from rfl, hz'_eq, hc_half]
        push_cast; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hv'_cyl : v' ∈ cylinderPruningSet b t R := by
    rw [mem_cylinderPruningSet_iff] at hv_cyl ⊢
    intro k
    by_cases hk0 : k = i₀
    · subst hk0
      simpa only [i₀, projOrthoCompl_zero, ContinuousLinearMap.id_apply, hstep_and_dist.2] using
        hv_cyl i₀
    · have hk_ge : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr fun h ↦ hk0 (Fin.ext h)
      rw [projOrthoCompl_sub_congr_of_le b t (r := k.1) fun j hj ↦
        Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [i₀]; omega)) z₀' v]
      exact hv_cyl k
  refine ⟨⟨hv'_cyl, fun h ↦ ?_⟩, hstep_and_dist.1, hspan, hstep_and_dist.2⟩
  rw [show (⟨0, h⟩ : Fin m) = i₀ from rfl,
    show v' i₀ = z₀' from Function.update_self i₀ z₀' v, hc_v']

/-- Unconditional `b 0`-coset completeness: for `hm : 0 < m`, `hb : LinearIndependent ℝ b`, and
every `v ∈ prunedBddEnsureSet b t R`, setting
`v' := Function.update v ⟨0, hm⟩ (roundHalfUp (enumCenter b t v ⟨0, hm⟩))` produces a member of
`prunedEnumAlgSet b t R` in the same `ℤ • b 0` coset with `v' 0 - v 0 ∈ {0, 1}` and identical
Euclidean distance to `t`. -/
theorem exists_mem_prunedEnumAlgSet_coset_of_mem_prunedBddEnsureSet {m : ℕ} {b : Fin m → E}
    (hm : 0 < m) (hb : LinearIndependent ℝ b) {t : E} {R : Fin m → ℝ} {v : Fin m → ℤ}
    (hv : v ∈ prunedBddEnsureSet b t R) :
    ∃ v' ∈ prunedEnumAlgSet b t R,
      v' = Function.update v ⟨0, hm⟩ (roundHalfUp (enumCenter b t v ⟨0, hm⟩)) ∧
      v' ⟨0, hm⟩ - v ⟨0, hm⟩ ∈ ({0, 1} : Set ℤ) ∧
      (∑ j : Fin m, (v' j : ℝ) • b j) - (∑ j : Fin m, (v j : ℝ) • b j) ∈
        Submodule.span ℤ {b ⟨0, hm⟩} ∧
      ‖(∑ j : Fin m, (v' j : ℝ) • b j) - t‖ = ‖(∑ j : Fin m, (v j : ℝ) • b j) - t‖ := by
  obtain ⟨hmem, h01, hspan, hdist⟩ := update_roundHalfUp_mem_prunedEnumAlgSet hm hb hv
  exact ⟨Function.update v ⟨0, hm⟩ (roundHalfUp (enumCenter b t v ⟨0, hm⟩)),
    hmem, rfl, h01, hspan, hdist⟩

/-- Compiling disproof of strict equality between `prunedEnumAlgSet` and `prunedBddEnsureSet` at a
rational half-integer leaf tie (`m = 1`, standard unit basis of `EuclideanSpace ℝ (Fin 1)`,
target `t = (1/2) • b 0`, radius `R = 1`): all basis-reduction and monotonicity hypotheses hold,
yet `(fun _ ↦ 0)` belongs to `prunedBddEnsureSet b t R` and not to `prunedEnumAlgSet b t R`. -/
theorem exists_prunedEnumAlgSet_ne_prunedBddEnsureSet :
    let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let t : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • b 0
    let R : Fin 1 → ℝ := fun _ ↦ 1
    LinearIndependent ℝ b ∧
      IsLovaszReduced (3 / 4) b ∧
      Monotone (fun i ↦ R i ^ 2) ∧
      (∀ i, 0 < R i) ∧
      (fun _ ↦ (0 : ℤ)) ∈ prunedBddEnsureSet b t R ∧
      (fun _ ↦ (0 : ℤ)) ∉ prunedEnumAlgSet b t R ∧
      prunedEnumAlgSet b t R ≠ prunedBddEnsureSet b t R := by
  let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  let t : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • b 0
  let R : Fin 1 → ℝ := fun _ ↦ 1
  let v₀ : Fin 1 → ℤ := fun _ ↦ 0
  have hb : LinearIndependent ℝ b := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    rcases Subsingleton.elim i 0 with rfl
    simpa [b] using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hg
  have hlov : IsLovaszReduced (3 / 4) b := by
    rw [isLovaszReduced_iff, isSizeReduced_iff]
    exact ⟨fun _ _ hij ↦ absurd hij (by omega), fun _ hi ↦ absurd hi (by omega)⟩
  have hb0_norm : ‖b 0‖ = 1 := by simp [b]
  have hv₀_cyl : v₀ ∈ cylinderPruningSet b t R := by
    rw [mem_cylinderPruningSet_iff]; intro k; rcases Subsingleton.elim k 0 with rfl
    simp only [Fin.val_zero, Nat.sub_zero, projOrthoCompl_zero, ContinuousLinearMap.id_apply,
      Fintype.sum_unique, v₀, Int.cast_zero, zero_smul, zero_sub, norm_neg, t, norm_smul,
      Real.norm_eq_abs, hb0_norm, mul_one, R]
    norm_num
  have hc₀ : enumCenter b t v₀ 0 = 1 / 2 := by
    have ht_sum : t = ∑ j : Fin 1, (1 / 2 : ℝ) • b j := by simp [t]
    simpa using (add_enumSigma_succ_eq_enumCenter hb (fun _ ↦ (1 / 2 : ℝ)) ht_sum v₀ 0).symm
  have hv₀_ens : v₀ ∈ prunedBddEnsureSet b t R := by
    rw [mem_prunedBddEnsureSet_iff]
    refine ⟨hv₀_cyl, fun h x ↦ not_lt.mpr ?_⟩
    have hc_tie : enumCenter b t v₀ ⟨0, h⟩ = ((0 : ℤ) : ℝ) + 1 / 2 := by
      rw [show (⟨0, h⟩ : Fin 1) = 0 from rfl, hc₀]; norm_num
    exact (forall_norm_sub_le_add_smul_first_iff_eq_or_eq_add_one h hb t v₀ hc_tie).mpr
      (Or.inl rfl) x
  have hv₀_not_alg : v₀ ∉ prunedEnumAlgSet b t R := by
    rw [mem_prunedEnumAlgSet_iff]
    rintro ⟨_, hround⟩
    have h1 := hround zero_lt_one
    rw [show (⟨0, zero_lt_one⟩ : Fin 1) = 0 from rfl, hc₀, roundHalfUp_def,
      show (1 / 2 : ℝ) + 1 / 2 = ((1 : ℤ) : ℝ) by norm_num, Int.floor_intCast] at h1
    exact zero_ne_one h1
  exact ⟨hb, hlov, fun _ _ _ ↦ le_rfl, fun _ ↦ one_pos, hv₀_ens, hv₀_not_alg,
    fun heq ↦ hv₀_not_alg (heq ▸ hv₀_ens)⟩

/-- At dimension `m = 0`, `prunedEnumAlgSet b t R` and `prunedBddEnsureSet b t R` coincide
unconditionally. -/
theorem prunedEnumAlgSet_eq_prunedBddEnsureSet_of_eq_zero {m : ℕ} (hm : m = 0)
    (b : Fin m → E) (t : E) (R : Fin m → ℝ) :
    prunedEnumAlgSet b t R = prunedBddEnsureSet b t R := by
  subst hm; ext v; simp [mem_prunedEnumAlgSet_iff, mem_prunedBddEnsureSet_iff]

/-- Exact necessary and sufficient condition for `prunedEnumAlgSet b t R = prunedBddEnsureSet b t R`
when `0 < m` and `LinearIndependent ℝ b`: equality holds if and only if whenever a pruned vector
`v ∈ cylinderPruningSet b t R` hits a half-integer leaf center `enumCenter b t v 0 = n + 1/2`, the
lower tie partner `Function.update v 0 n` lies outside `cylinderPruningSet b t R`. -/
theorem prunedEnumAlgSet_eq_prunedBddEnsureSet_iff {m : ℕ} {b : Fin m → E}
    (hm : 0 < m) (hb : LinearIndependent ℝ b) (t : E) (R : Fin m → ℝ) :
    prunedEnumAlgSet b t R = prunedBddEnsureSet b t R ↔
      ∀ v ∈ cylinderPruningSet b t R, ∀ n : ℤ,
        enumCenter b t v ⟨0, hm⟩ = (n : ℝ) + 1 / 2 →
          Function.update v ⟨0, hm⟩ n ∉ cylinderPruningSet b t R := by
  let i₀ : Fin m := ⟨0, hm⟩
  refine ⟨fun heq v _ n hc hu_cyl ↦ ?_, fun hno ↦ ?_⟩
  · set u := Function.update v i₀ n
    have hcu : enumCenter b t u i₀ = (n : ℝ) + 1 / 2 :=
      (enumCenter_congr_of_Ioi b t fun j hj ↦ Function.update_of_ne hj.ne' n v).trans hc
    have hu_ens : u ∈ prunedBddEnsureSet b t R := by
      rw [mem_prunedBddEnsureSet_iff]
      refine ⟨hu_cyl, fun h x ↦ not_lt.mpr ?_⟩
      exact (forall_norm_sub_le_add_smul_first_iff_eq_or_eq_add_one h hb t u hcu).mpr
        (Or.inl (Function.update_self i₀ n v)) x
    have hround := (mem_prunedEnumAlgSet_iff b t R u).mp (heq ▸ hu_ens) |>.2 hm
    change Function.update v i₀ n i₀ = roundHalfUp (enumCenter b t u i₀) at hround
    rw [Function.update_self i₀ n v, hcu, roundHalfUp_def,
      show (n : ℝ) + 1 / 2 + 1 / 2 = ((n + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast] at hround
    omega
  · refine Set.Subset.antisymm (prunedEnumAlgSet_subset_prunedBddEnsureSet hb t R) ?_
    rintro v ⟨hv_cyl, hv_min⟩
    rw [mem_prunedEnumAlgSet_iff]
    refine ⟨hv_cyl, fun h ↦ ?_⟩
    rw [show (⟨0, h⟩ : Fin m) = i₀ from rfl]
    obtain ⟨hlow, hhigh⟩ := abs_sub_le_iff.mp <|
      (forall_norm_sub_le_add_smul_first_iff hm hb t v).mp fun x ↦ not_lt.mp (hv_min hm x)
    refine eq_roundHalfUp_iff.mpr ⟨lt_of_le_of_ne (by linarith) fun heq ↦ ?_, by linarith⟩
    exact hno v hv_cyl (v i₀) (by linarith) ((Function.update_eq_self i₀ v).symm ▸ hv_cyl)

/-- Repaired exactness theorem away from half-integer leaf ties: if no vector in
`cylinderPruningSet b t R` has `enumCenter b t v 0 ∈ ℤ + 1/2`, then `prunedEnumAlgSet b t R`
equals `prunedBddEnsureSet b t R`. -/
theorem prunedEnumAlgSet_eq_prunedBddEnsureSet_of_no_tie {m : ℕ} {b : Fin m → E}
    (hm : 0 < m) (hb : LinearIndependent ℝ b) {t : E} {R : Fin m → ℝ}
    (hnotie : ∀ v ∈ cylinderPruningSet b t R, ∀ n : ℤ,
      enumCenter b t v ⟨0, hm⟩ ≠ (n : ℝ) + 1 / 2) :
    prunedEnumAlgSet b t R = prunedBddEnsureSet b t R :=
  (prunedEnumAlgSet_eq_prunedBddEnsureSet_iff hm hb t R).mpr fun v hv n hc ↦
    absurd hc (hnotie v hv n)

end PrunedEnumeration

/-! ## Kim–Nguyen Beta Distribution Pruning Function -/

section BetaPruning
open MeasureTheory ProbabilityTheory Metric TauCeti.Probability

/-- Mean `μ_i = i / n` of the `Beta(i / 2, (n - i) / 2)` squared-projection distribution in
dimension `n`. -/
@[expose]
noncomputable def kimNguyenBetaMean (n i : ℕ) : ℝ := (i : ℝ) / (n : ℝ)

/-- Definitional equality unfolding `kimNguyenBetaMean`. -/
theorem kimNguyenBetaMean_def (n i : ℕ) : kimNguyenBetaMean n i = (i : ℝ) / (n : ℝ) := rfl

/-- Standard deviation `σ_i = √(2 i (n - i) / (n² (n + 2)))` of the `Beta(i / 2, (n - i) / 2)`
squared-projection distribution in dimension `n`. -/
@[expose]
noncomputable def kimNguyenBetaStdDev (n i : ℕ) : ℝ :=
  Real.sqrt (2 * (i : ℝ) * ((n - i : ℕ) : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)))

/-- Definitional equality unfolding `kimNguyenBetaStdDev`. -/
theorem kimNguyenBetaStdDev_def (n i : ℕ) :
    kimNguyenBetaStdDev n i =
      Real.sqrt (2 * (i : ℝ) * ((n - i : ℕ) : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) := rfl

/-- Kim–Nguyen squared pruning profile `f²(i) = μ_i + 2 σ_i` combining the mean and twice the
standard deviation of `Beta(i / 2, (n - i) / 2)`. -/
@[expose]
noncomputable def kimNguyenPruningSq (n i : ℕ) : ℝ :=
  kimNguyenBetaMean n i + 2 * kimNguyenBetaStdDev n i

/-- Definitional equality unfolding `kimNguyenPruningSq`. -/
theorem kimNguyenPruningSq_def (n i : ℕ) :
    kimNguyenPruningSq n i = kimNguyenBetaMean n i + 2 * kimNguyenBetaStdDev n i := rfl

@[simp]
theorem kimNguyenBetaMean_zero (n : ℕ) : kimNguyenBetaMean n 0 = 0 := by
  simp [kimNguyenBetaMean_def]

@[simp]
theorem kimNguyenBetaStdDev_zero (n : ℕ) : kimNguyenBetaStdDev n 0 = 0 := by
  simp [kimNguyenBetaStdDev_def]

@[simp]
theorem kimNguyenPruningSq_zero (n : ℕ) : kimNguyenPruningSq n 0 = 0 := by
  simp [kimNguyenPruningSq_def]

/-- At `i = n > 0`, `kimNguyenBetaMean n n = 1`. -/
@[simp]
theorem kimNguyenBetaMean_self {n : ℕ} (hn : 0 < n) : kimNguyenBetaMean n n = 1 := by
  rw [kimNguyenBetaMean_def]; exact div_self (Nat.cast_ne_zero.mpr hn.ne')

/-- At `i = n`, `kimNguyenBetaStdDev n n = 0`. -/
@[simp]
theorem kimNguyenBetaStdDev_self (n : ℕ) : kimNguyenBetaStdDev n n = 0 := by
  simp [kimNguyenBetaStdDev_def]

/-- At `i = n > 0`, `kimNguyenPruningSq n n = 1`. -/
@[simp]
theorem kimNguyenPruningSq_self {n : ℕ} (hn : 0 < n) : kimNguyenPruningSq n n = 1 := by
  simp [kimNguyenPruningSq_def, hn]

/-- Nonnegativity of `kimNguyenPruningSq` for all `n, i : ℕ`. -/
theorem kimNguyenPruningSq_nonneg (n i : ℕ) : 0 ≤ kimNguyenPruningSq n i := by
  rw [kimNguyenPruningSq_def, kimNguyenBetaMean_def, kimNguyenBetaStdDev_def]; positivity

/-- Because `kimNguyenPruningSq n n = 1` at the full-dimension index `i = n - 1`, the cylinder
pruning region with profile `i ↦ √(kimNguyenPruningSq n (i + 1))` is contained in
`Metric.closedBall 0 R` for every `0 < n` and `0 ≤ R`. -/
theorem cylinderPruningRegion_kimNguyen_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (b : Fin n → E) {R : ℝ} (hn : 0 < n) (hR : 0 ≤ R) :
    cylinderPruningRegion b (fun i : Fin n ↦ Real.sqrt (kimNguyenPruningSq n (i.1 + 1))) R ⊆
      Metric.closedBall 0 R := by
  refine cylinderPruningRegion_subset_closedBall b hn ?_ hR
  dsimp only
  rw [Nat.sub_add_cancel (Nat.one_le_of_lt hn), kimNguyenPruningSq_self hn, Real.sqrt_one]

/-- **Spherical Beta law and moment formula for the Kim–Nguyen pruning profile.** For every
subspace `W` of `EuclideanSpace ℝ (Fin n)` with `0 < finrank ℝ W < n`, the squared projected norm
`‖W.starProjection u‖²` of a uniform unit vector `u` on the sphere in `ℝⁿ` has law
`Beta(finrank ℝ W / 2, (n - finrank ℝ W) / 2)`, expectation `kimNguyenBetaMean n (finrank ℝ W)`,
standard deviation `kimNguyenBetaStdDev n (finrank ℝ W)`, and satisfies
`kimNguyenPruningSq n (finrank ℝ W) = E[‖W.starProjection u‖²] + 2 √(Var[‖W.starProjection u‖²])`.
-/
theorem kimNguyenPruningSq_eq_spherical_mean_add_two_stdDev {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW_pos : 0 < Module.finrank ℝ W) (hW_lt : Module.finrank ℝ W < n) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u ↦ ‖W.starProjection u.1‖ ^ 2) =
      betaMeasure ((Module.finrank ℝ W : ℝ) / 2)
        (((n - Module.finrank ℝ W : ℕ) : ℝ) / 2) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖W.starProjection u.1‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      kimNguyenBetaMean n (Module.finrank ℝ W)) ∧
    (Real.sqrt (Var[fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖W.starProjection u.1‖ ^ 2; uniformSphereMeasure (EuclideanSpace ℝ (Fin n))]) =
      kimNguyenBetaStdDev n (Module.finrank ℝ W)) ∧
    kimNguyenPruningSq n (Module.finrank ℝ W) =
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖W.starProjection u.1‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) +
      2 * Real.sqrt (Var[fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖W.starProjection u.1‖ ^ 2; uniformSphereMeasure (EuclideanSpace ℝ (Fin n))]) := by
  have hlaw := map_norm_starProjection_sq_uniformSphereMeasure_euclidean W hW_pos hW_lt
  have hmean : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖W.starProjection u.1‖ ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      kimNguyenBetaMean n (Module.finrank ℝ W) := by
    rw [integral_norm_starProjection_sq_uniformSphereMeasure_euclidean W hW_pos hW_lt,
      kimNguyenBetaMean_def]
  have hstd : Real.sqrt (Var[fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖W.starProjection u.1‖ ^ 2; uniformSphereMeasure (EuclideanSpace ℝ (Fin n))]) =
      kimNguyenBetaStdDev n (Module.finrank ℝ W) := by
    rw [variance_norm_starProjection_sq_uniformSphereMeasure_euclidean W hW_pos hW_lt,
      kimNguyenBetaStdDev_def]
  refine ⟨hlaw, hmean, hstd, ?_⟩
  rw [hmean, hstd, kimNguyenPruningSq_def]

/-- Dimension of the `k`-th Gram–Schmidt orthogonal-complement subspace `(prefixSubmodule b k)ᗮ` in
`EuclideanSpace ℝ (Fin n)` for a linearly independent basis `b`: `finrank ℝ (prefixSubmodule b k)ᗮ`
equals `n - k` whenever `k ≤ n`. -/
theorem finrank_orthogonal_prefixSubmodule {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (prefixSubmodule b k)ᗮ = n - k := by
  let f : Fin k → EuclideanSpace ℝ (Fin n) := fun j ↦ b ⟨j.1, j.2.trans_le hk⟩
  have hf : LinearIndependent ℝ f := hb.comp _ fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)
  have hrange : Set.range f = {x | ∃ j : Fin n, j.1 < k ∧ b j = x} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, j.2.trans_le hk⟩, j.2, hj⟩,
      fun ⟨j, hj, hbj⟩ ↦ ⟨⟨j.1, hj⟩, hbj⟩⟩
  have hfin_pre : Module.finrank ℝ (prefixSubmodule b k) = k := by
    rw [prefixSubmodule_def, ← hrange, finrank_span_eq_card hf, Fintype.card_fin]
  have hsum := Submodule.finrank_add_finrank_orthogonal (prefixSubmodule b k)
  rw [hfin_pre, finrank_euclideanSpace_fin] at hsum; omega

/-- Direct specialization of `kimNguyenPruningSq_eq_spherical_mean_add_two_stdDev` to the actual
cylinder-pruning projections `projOrthoCompl b (n - 1 - i)` of any linearly independent basis
`b : Fin n → EuclideanSpace ℝ (Fin n)` at every proper projection dimension `i + 1 < n`. -/
theorem kimNguyenPruningSq_projOrthoCompl_eq_spherical_mean_add_two_stdDev {n : ℕ}
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (i : Fin n) (hi : i.1 + 1 < n) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u ↦ ‖projOrthoCompl b (n - 1 - i.1) u.1‖ ^ 2) =
      betaMeasure ((i.1 + 1 : ℕ) / 2 : ℝ) (((n - (i.1 + 1) : ℕ) : ℝ) / 2) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖projOrthoCompl b (n - 1 - i.1) u.1‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      kimNguyenBetaMean n (i.1 + 1)) ∧
    (Real.sqrt (Var[fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖projOrthoCompl b (n - 1 - i.1) u.1‖ ^ 2;
        uniformSphereMeasure (EuclideanSpace ℝ (Fin n))]) =
      kimNguyenBetaStdDev n (i.1 + 1)) ∧
    kimNguyenPruningSq n (i.1 + 1) =
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖projOrthoCompl b (n - 1 - i.1) u.1‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) +
      2 * Real.sqrt (Var[fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖projOrthoCompl b (n - 1 - i.1) u.1‖ ^ 2;
        uniformSphereMeasure (EuclideanSpace ℝ (Fin n))]) := by
  let W := (prefixSubmodule b (n - 1 - i.1))ᗮ
  have hdim : Module.finrank ℝ W = i.1 + 1 := by
    rw [show W = (prefixSubmodule b (n - 1 - i.1))ᗮ from rfl,
      finrank_orthogonal_prefixSubmodule hb (by omega)]
    omega
  have hproj : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖projOrthoCompl b (n - 1 - i.1) u.1‖ ^ 2) =
      (fun u ↦ ‖W.starProjection u.1‖ ^ 2) := funext fun _ ↦ by rw [projOrthoCompl_def]
  simpa only [hproj, hdim, Nat.cast_add, Nat.cast_one] using
    kimNguyenPruningSq_eq_spherical_mean_add_two_stdDev W (by omega) (by omega)

end BetaPruning

end Papers.arxiv_2502_21021
