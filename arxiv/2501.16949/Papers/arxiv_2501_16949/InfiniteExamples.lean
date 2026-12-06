module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruchi and Lalit Kumar Vashisht, "Frames for source recovery from non-uniform dynamical samples",
arXiv:2501.16949v1 (2025), https://arxiv.org/abs/2501.16949, DOI 10.1142/S0219691325500456.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_16949.InfiniteRecovery

/-!
# Infinite-Time Recovery Examples and Errata Witnesses

Formalization of the concrete infinite-time examples and compiling errata counterexamples in
Subsection 3.4 of Ruchi and Lalit Kumar Vashisht,
*Frames for source recovery from non-uniform dynamical samples* (`arXiv:2501.16949v1`):

1. **Example 3.20 (`main.tex:1375–1407`) & `README.md#formalization-notes` witnesses**:
   Closed-subspace formulation
   `W = (span {e₀, e_{-2}})ᗮ`, diagonal operator `A` with `A e_j = e_j` on `{0, -2}` and `2 e_j`
   elsewhere (`ρ(A) = 2`), convergent generalized evolution `ex318Evolution` with
   stationary operator `S = -W.subtypeL`, together with compiling disproofs showing the literal
   source discrepancies: `span {e_j : j ≠ 0, -2}` is unclosed, linear dynamics `x_{n+1} = A x_n + w`
   diverges on `e_{r/N}`, and `S^* e_j` vanishes on `{0, -2}` and equals `-e_j` on `Λ \ {0, -2}`.
2. **Theorem 3.21 proof-step counterexample (`README.md#formalization-notes`)**:
   `errata_th319_norm_lower_bound`, disproving `‖(I - A) w‖ ≥ ‖w‖` at `A = (1/4) • id` and
   `w = e₀` (`‖(I - A) w‖ = 3/4 < 1`).
3. **Example 3.22 (`main.tex:1474–1504`)**: Concrete two-dimensional subspace
   `W = span {e₀, e_{r/N}}` in `ℓ²(Λ)` with `A = (1/4) • id`, `g_j = e_j`, projected
   `(16/9)`-tight frame `(4/3) e_j` on `{0, r/N}`, explicit canonical dual `(3/4) e_j`
   (`ex320_dualFamily_eq`), and stable infinite-time recovery.

## Main declarations

- Example 3.20 (`README.md#formalization-notes` witnesses + repaired evolution): `ex318RawSpan`,
  `errata_ex318_rawSpan_not_closed`, `ex318Submodule`, `instCompleteSpaceEx318Submodule`,
  `ex318Eig`, `ex318Op`, `ex318Op_apply`, `spectralRadius_ex318Op`, `ex318Evolution`,
  `ex318Evolution_isLinearEvolution`, `ex318Evolution_stationaryOp_apply`,
  `ex318Evolution_stationaryOp_adjoint`, `errata_ex318_adjoint_and_linear_diverge`,
  `ex318_projected_isHilbertFrame`, `ex318_isStablyRecoverableInfinite`.
- Theorem 3.21 proof-step counterexample (`README.md#formalization-notes`):
  `errata_th319_norm_lower_bound`.
- Two-dimensional contractive example (Example 3.22): `ex320Submodule`,
  `instCompleteSpaceEx320Submodule`, `ex320Op`, `spectralRadius_ex320Op_lt_one`,
  `ex320_projected_eq`, `ex320_projected_isHilbertFrame`, `ex320_dualFamily_eq`,
  `ex320_isStablyRecoverableInfinite`, `ex320_isStablyRecoverableLinearInfinite`.

## Source correspondence

From `main.tex` (`arXiv:2501.16949v1`, Subsection 3.4):

- Example 3.20 (unlabelled, ll. 1375–1407, repaired): `ex318Submodule`, `ex318Op`,
  `spectralRadius_ex318Op`, `ex318Evolution`, `ex318Evolution_isLinearEvolution`,
  `ex318_projected_isHilbertFrame`, `ex318_isStablyRecoverableInfinite`,
  `errata_ex318_rawSpan_not_closed`, `errata_ex318_adjoint_and_linear_diverge`.
- Theorem 3.21 (proof inequality at ll. 1464–1467):
  `errata_th319_norm_lower_bound`.
- Example 3.22 (unlabelled, ll. 1474–1504): `ex320Submodule`, `ex320Op`,
  `spectralRadius_ex320Op_lt_one`, `ex320_projected_eq`, `ex320_projected_isHilbertFrame`,
  `ex320_dualFamily_eq`, `ex320_isStablyRecoverableInfinite`,
  `ex320_isStablyRecoverableLinearInfinite`.

## Formalization Notes

See `README.md#formalization-notes` for Example 3.20 and the intermediate inequality in
Theorem 3.21.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2501_16949

/-! ### 1. Co-dimension-two subspace evolution and divergence witnesses -/

section Example318

/-- Algebraic `ℂ`-linear span `span {e_j : j ≠ 0, -2}` in `ℓ²(Λ)` omitting the basis vectors at
`0` and `-2`. -/
@[nolint defsWithUnderscore]
def ex318RawSpan (N r : ℕ) : Submodule ℂ (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) :=
  let _ := Classical.decEq (NonuniformIdx N r)
  Submodule.span ℂ
    {v : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 |
      ∃ j : NonuniformIdx N r, j ≠ evenPt N r 0 ∧ j ≠ evenPt N r (-1) ∧
        v = lp.single 2 j (1 : ℂ)}

/-- Closed subspace `W = (ℂ ∙ e₀ ⊔ ℂ ∙ e_{-2})ᗮ` of `ℓ²(Λ)` repairing `ex318RawSpan`. -/
@[nolint defsWithUnderscore]
def ex318Submodule (N r : ℕ) : Submodule ℂ (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) :=
  (Submodule.span ℂ
    ({lp.single 2 (evenPt N r 0) (1 : ℂ), lp.single 2 (evenPt N r (-1)) (1 : ℂ)} :
      Set (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)))ᗮ

/-- Completeness of the orthogonal complement subspace `ex318Submodule N r`. -/
scoped instance instCompleteSpaceEx318Submodule (N r : ℕ) : CompleteSpace ↥(ex318Submodule N r) :=
  Submodule.instOrthogonalCompleteSpace _

private lemma mem_ex318Submodule_iff (N r : ℕ)
    (x : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) :
    x ∈ ex318Submodule N r ↔ x (evenPt N r 0) = 0 ∧ x (evenPt N r (-1)) = 0 := by
  classical
  rw [ex318Submodule, Submodule.mem_orthogonal]
  constructor
  · intro hx
    have h0 : ⟪lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 (evenPt N r 0) (1 : ℂ), x⟫_ℂ =
        0 := hx _ (Submodule.subset_span (by simp))
    have hm2 : ⟪lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 (evenPt N r (-1)) (1 : ℂ), x⟫_ℂ =
        0 := hx _ (Submodule.subset_span (by simp))
    rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] at h0 hm2
    exact ⟨h0, hm2⟩
  · rintro ⟨h0, hm2⟩ u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro y hy
      rcases hy with rfl | rfl
      · simpa [lp.inner_single_left, RCLike.inner_apply] using h0
      · simpa [lp.inner_single_left, RCLike.inner_apply] using hm2
    · exact inner_zero_left x
    · intro u v _ _ hu' hv'
      rw [inner_add_left, hu', hv', add_zero]
    · intro c u _ hu'
      rw [inner_smul_left, hu', mul_zero]

private def ex318LimitCoord (N r : ℕ) (l : NonuniformIdx N r) : ℂ := by
  classical
  exact if hk : ∃ n : ℕ, shiftedPt N r (n : ℤ) = l then
    (1 / 2 : ℂ) ^ (Classical.choose hk)
  else 0

private lemma ex318LimitCoord_memℓp (N r : ℕ) : Memℓp (ex318LimitCoord N r) 2 := by
  classical
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  rw [h2]
  simp_rw [Real.rpow_two]
  let f : ℕ → NonuniformIdx N r := fun n ↦ shiftedPt N r (n : ℤ)
  have hf : Function.Injective f := fun m n hmn ↦
    Int.natCast_inj.mp (shiftedPt_injective N r hmn)
  have hsupp : ∀ l : NonuniformIdx N r, l ∉ Set.range f →
      ‖ex318LimitCoord N r l‖ ^ 2 = 0 := fun l hl ↦ by
    have hnot : ¬ ∃ n : ℕ, shiftedPt N r (n : ℤ) = l := by simpa [f] using hl
    simp [ex318LimitCoord, hnot]
  rw [← hf.summable_iff hsupp]
  have hterm : (fun n : ℕ ↦ ‖ex318LimitCoord N r (f n)‖ ^ 2) = fun n : ℕ ↦ (1 / 4 : ℝ) ^ n := by
    funext n
    have hex : ∃ m : ℕ, shiftedPt N r (m : ℤ) = f n := ⟨n, rfl⟩
    rw [ex318LimitCoord, dite_eq_left hex, hf (Classical.choose_spec hex), norm_pow,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ← pow_mul, mul_comm n 2, pow_mul,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  change Summable (fun n : ℕ ↦ ‖ex318LimitCoord N r (f n)‖ ^ 2)
  rw [hterm]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- The algebraic linear span `ex318RawSpan N r` of standard basis vectors outside `{0, -2}` is not
closed in `ℓ²(Λ)` under any `IsNonuniformParam N r`. -/
theorem errata_ex318_rawSpan_not_closed {N r : ℕ} (h : IsNonuniformParam N r) :
    ¬ IsClosed (ex318RawSpan N r : Set (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)) := by
  classical
  intro hclosed
  let w : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 := ⟨ex318LimitCoord N r, ex318LimitCoord_memℓp N r⟩
  let f : ℕ → NonuniformIdx N r := fun n ↦ shiftedPt N r (n : ℤ)
  have hf : Function.Injective f := fun m n hmn ↦
    Int.natCast_inj.mp (shiftedPt_injective N r hmn)
  have hfinite : ∀ x : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2,
      x ∈ ex318RawSpan N r → (Function.support (x : NonuniformIdx N r → ℂ)).Finite := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨j, _, _, rfl⟩
      refine (Set.finite_singleton j).subset fun k hk ↦ ?_
      rw [Set.mem_singleton_iff]
      by_contra hkj
      exact Function.mem_support.mp hk (by simp [lp.single_apply, hkj])
    · rw [lp.coeFn_zero, Function.support_zero]
      exact Set.finite_empty
    · intro a b _ _ ha hb
      refine (ha.union hb).subset fun k hk ↦ ?_
      by_contra hnot
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
      exact Function.mem_support.mp hk (by simp [hnot.1, hnot.2])
    · intro c a _ ha
      refine ha.subset fun k hk ↦ ?_
      by_contra hnot
      simp only [Function.mem_support, not_not] at hnot
      exact Function.mem_support.mp hk (by simp [hnot])
  have hw_not : w ∉ ex318RawSpan N r := by
    intro hmem
    have hfin := hfinite w hmem
    have hsub : Set.range f ⊆ Function.support (w : NonuniformIdx N r → ℂ) := by
      rintro _ ⟨n, rfl⟩
      have hex : ∃ m : ℕ, shiftedPt N r (m : ℤ) = f n := ⟨n, rfl⟩
      change ex318LimitCoord N r (f n) ≠ 0
      rw [ex318LimitCoord, dite_eq_left hex]
      exact pow_ne_zero _ (by norm_num)
    exact (Set.infinite_range_of_injective hf) (hfin.subset hsub)
  have hsum : HasSum (fun l : NonuniformIdx N r ↦
      lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 l (w l)) w :=
    lp.hasSum_single (E := fun _ : NonuniformIdx N r ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top w
  have hzero : ∀ l : NonuniformIdx N r, l ∉ Set.range f →
      lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 l (w l) = 0 := fun l hl ↦ by
    have hnot : ¬ ∃ m : ℕ, shiftedPt N r (m : ℤ) = l := by simpa [f] using hl
    have hwl : w l = 0 := by change ex318LimitCoord N r l = 0; simp [ex318LimitCoord, hnot]
    simp [hwl]
  have hsum_nat : HasSum (fun n : ℕ ↦
      lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 (f n) (w (f n))) w :=
    (hf.hasSum_iff hzero).mpr hsum
  let seq : ℕ → lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 := fun M ↦
    ∑ n ∈ Finset.range M, lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 (f n) (w (f n))
  have hseq_mem : ∀ M : ℕ, seq M ∈ ex318RawSpan N r := fun M ↦ by
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    have hs1 : lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 (f n) (w (f n)) =
        w (f n) • lp.single 2 (f n) (1 : ℂ) := by
      simpa [smul_eq_mul, mul_one] using
        lp.single_smul (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 (f n) (w (f n)) (1 : ℂ)
    rw [hs1]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨f n, shiftedPt_ne_evenPt h n 0, shiftedPt_ne_evenPt h n (-1),
      by ext k; simp [lp.single_apply, Pi.single_apply]⟩
  exact hw_not (hclosed.mem_of_tendsto hsum_nat.tendsto_sum_nat (Eventually.of_forall hseq_mem))

/-- Eigenvalues of `ex318Op`: `1` on `{0, -2}` and `2` elsewhere (`spectralRadius = 2`). -/
@[nolint defsWithUnderscore]
def ex318Eig (N r : ℕ) (j : NonuniformIdx N r) : ℂ :=
  let _ := Classical.decEq (NonuniformIdx N r)
  if j = evenPt N r 0 ∨ j = evenPt N r (-1) then 1 else 2

private lemma norm_ex318Eig_le_two (N r : ℕ) (j : NonuniformIdx N r) : ‖ex318Eig N r j‖ ≤ 2 := by
  classical rw [ex318Eig]; split_ifs <;> norm_num

/-- Bounded diagonal operator on `ℓ²(Λ)` with eigenvalues `1` on `{0, -2}` and `2` elsewhere. -/
@[nolint defsWithUnderscore]
def ex318Op (N r : ℕ) :
    lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
  diagL2Op (ex318Eig N r) (by norm_num) (norm_ex318Eig_le_two N r)

/-- Coordinatewise evaluation of `ex318Op N r`. -/
@[simp, grind =] theorem ex318Op_apply (N r : ℕ) (x : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)
    (j : NonuniformIdx N r) : ex318Op N r x j = ex318Eig N r j * x j :=
  diagL2Op_apply _ _ _ x j

/-- Exact spectral radius `spectralRadius ℂ (ex318Op N r) = 2`. -/
theorem spectralRadius_ex318Op {N r : ℕ} (h : IsNonuniformParam N r) :
    spectralRadius ℂ (ex318Op N r) = 2 := by
  classical
  have hle : spectralRadius ℂ (ex318Op N r) ≤ 2 := by
    refine (spectralRadius_le_nnNorm (ex318Op N r)).trans ?_
    exact_mod_cast norm_diagL2Op_le (ex318Eig N r) (by norm_num) (norm_ex318Eig_le_two N r)
  have hmem : (2 : ℂ) ∈ spectrum ℂ (ex318Op N r) := by
    intro hres
    have hu : IsUnit (algebraMap ℂ (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) 2 - ex318Op N r) :=
      (spectrum.mem_resolventSet_iff (r := (2 : ℂ)) (a := ex318Op N r)).mp hres
    let eShift : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
      lp.single 2 (shiftedPt N r 0) (1 : ℂ)
    have hshift_zero : (algebraMap ℂ (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) 2 - ex318Op N r) eShift = 0 := by
      ext j
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ex318Op_apply,
        lp.coeFn_zero, Pi.zero_apply]
      by_cases hj : j = shiftedPt N r 0
      · subst hj
        have hne0 : shiftedPt N r 0 ≠ evenPt N r 0 := shiftedPt_ne_evenPt h 0 0
        have hne1 : shiftedPt N r 0 ≠ evenPt N r (-1) := shiftedPt_ne_evenPt h 0 (-1)
        have heig : ex318Eig N r (shiftedPt N r 0) = 2 := by simp [ex318Eig, hne0, hne1]
        rw [heig]
        ring
      · simp [eShift, lp.single_apply, Pi.single_eq_of_ne hj]
    have hunit_inj : Function.Injective (algebraMap ℂ (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) 2 - ex318Op N r) := by
      intro x y hxy
      have hmul := congrArg ((hu.unit⁻¹ : (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1) hxy
      have hL : ∀ z : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2,
          (hu.unit⁻¹ : (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
            lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1
            ((algebraMap ℂ (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
              lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) 2 - ex318Op N r) z) = z := fun z ↦ by
        have h1 := congrArg (fun T : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
            lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 ↦
          (hu.unit⁻¹ : (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
            lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1 (T z)) hu.unit_spec
        have h2 : (hu.unit⁻¹ : (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
            lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1 (hu.unit.1 z) = z := by
          change ((hu.unit⁻¹ : _).1 * hu.unit.1) z = z
          simp
        exact h1.symm.trans h2
      rwa [hL x, hL y] at hmul
    have he0 : eShift = 0 := hunit_inj (hshift_zero.trans (map_zero _).symm)
    have h1 := congrArg (fun v : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 ↦ v (shiftedPt N r 0)) he0
    simp [eShift, lp.single_apply] at h1
  have hge : (2 : ENNReal) ≤ spectralRadius ℂ (ex318Op N r) := by
    by_contra hlt
    exact hmem (spectrum.mem_resolventSet_of_spectralRadius_lt (by simpa using hlt))
  exact le_antisymm hle hge

/-- Convergent generalized evolution on `ex318Submodule N r` with step map
`F(hist, w) = (1/2) • hist_last + (1/2) • (1 - ex318Op N r) w`, converging exponentially along
both rays to stationary state `S w = -w` for every initial pair `(x0, xNeg2)` and `w ∈ W`. -/
@[nolint defsWithUnderscore]
def ex318Evolution {N r : ℕ} (h : IsNonuniformParam N r) :
    GeneralizedEvolution N r (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) (ex318Submodule N r) where
  posStep k hist w := (1 / 2 : ℂ) • hist (Fin.last k) +
    (1 / 2 : ℂ) • (1 - ex318Op N r) w.1
  negStep k hist w := (1 / 2 : ℂ) • hist (Fin.last k) +
    (1 / 2 : ℂ) • (1 - ex318Op N r) w.1
  stationaryOp := -(ex318Submodule N r).subtypeL
  stationary_unique w := by
    have h1A : (1 - ex318Op N r) w.1 = -w.1 := by
      ext j
      rw [sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, ex318Op_apply,
        lp.coeFn_neg, Pi.neg_apply]
      obtain ⟨hw0, hwm2⟩ := (mem_ex318Submodule_iff N r w.1).mp w.2
      by_cases hj : j = evenPt N r 0 ∨ j = evenPt N r (-1)
      · rcases hj with rfl | rfl <;> simp [hw0, hwm2]
      · have heig : ex318Eig N r j = 2 := by simp [ex318Eig, hj]
        rw [heig]
        ring
    have hlin_traj : ∀ (x0 xNeg2 : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) (l : NonuniformIdx N r),
        evolutionTraj N r
          (fun k (hist : Fin (k + 1) → lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)
            (w : ex318Submodule N r) ↦
            (1 / 2 : ℂ) • hist (Fin.last k) + (1 / 2 : ℂ) • (1 - ex318Op N r) w.1)
          (fun k (hist : Fin (k + 1) → lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)
            (w : ex318Submodule N r) ↦
            (1 / 2 : ℂ) • hist (Fin.last k) + (1 / 2 : ℂ) • (1 - ex318Op N r) w.1)
          x0 xNeg2 w l =
          nonuniformState ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _) x0 xNeg2
            ((1 / 2 : ℂ) • (-w.1)) l := fun x0 xNeg2 l ↦ by
      have hray : ∀ u : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2, ∀ n : ℕ,
          rayTraj (fun k (hist : Fin (k + 1) → lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)
            (w : ex318Submodule N r) ↦
            (1 / 2 : ℂ) • hist (Fin.last k) + (1 / 2 : ℂ) • (1 - ex318Op N r) w.1) u w n =
            affineOrbit ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _) u ((1 / 2 : ℂ) • (-w.1)) n :=
        fun u n ↦ by
          induction n with
          | zero => rw [rayTraj_zero, affineOrbit_zero]
          | succ n ih =>
            rw [rayTraj_succ, affineOrbit_succ]
            change (1 / 2 : ℂ) • rayTraj _ u w n + (1 / 2 : ℂ) • (1 - ex318Op N r) w.1 =
              (1 / 2 : ℂ) • affineOrbit _ u _ n + (1 / 2 : ℂ) • (-w.1)
            rw [ih, h1A]
      rcases exists_posRay_or_negRay l with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · rw [evolutionTraj_posRay h, nonuniformState_posRay h, hray x0 n]
      · rw [evolutionTraj_negRay h, nonuniformState_negRay h, hray xNeg2 n]
    refine ⟨(-w.1, -w.1), ⟨fun l ↦ ?_, ?_⟩, ?_⟩
    · have hhalf : (1 / 2 : ℂ) • (-w.1 + -w.1) = -w.1 := by
        rw [← two_smul ℂ (-w.1), smul_smul]; norm_num
      have hc : (1 - ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ
          (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2))) (-w.1) = (1 / 2 : ℂ) • (-w.1) := by
        rw [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.id_apply]
        module
      have hfix := nonuniformState_fixed h ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _) (-w.1) l
      rw [hc] at hfix
      rw [hlin_traj, hhalf, hfix]
    · change -w.1 = (1 / 2 : ℂ) • (-w.1 + -w.1)
      rw [← two_smul ℂ (-w.1), smul_smul]; norm_num
    · rintro ⟨p₁, p₂⟩ ⟨hconst, hstat⟩
      have hS_val : (1 / 2 : ℂ) • (p₁ + p₂) = -w.1 := hstat.symm
      have hp1 : p₁ = -w.1 := by
        have he0 := hconst (evenPt N r 0)
        rw [hlin_traj, nonuniformState_evenPt_zero h] at he0
        exact he0.trans hS_val
      have hp2 : p₂ = -w.1 := by
        have he1 := hconst (evenPt N r (-1))
        rw [hlin_traj, nonuniformState_evenPt_neg_one h] at he1
        exact he1.trans hS_val
      exact Prod.ext hp1 hp2
  tendsto_stationary x0 xNeg2 w := by
    have h1A : (1 - ex318Op N r) w.1 = -w.1 := by
      ext j
      rw [sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, ex318Op_apply,
        lp.coeFn_neg, Pi.neg_apply]
      obtain ⟨hw0, hwm2⟩ := (mem_ex318Submodule_iff N r w.1).mp w.2
      by_cases hj : j = evenPt N r 0 ∨ j = evenPt N r (-1)
      · rcases hj with rfl | rfl <;> simp [hw0, hwm2]
      · have heig : ex318Eig N r j = 2 := by simp [ex318Eig, hj]
        rw [heig]; ring
    let stepFn : (k : ℕ) → (Fin (k + 1) → lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) →
        ex318Submodule N r → lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
      fun k hist w ↦ (1 / 2 : ℂ) • hist (Fin.last k) + (1 / 2 : ℂ) • (1 - ex318Op N r) w.1
    have hhalf_step : ∀ u : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2, ∀ n : ℕ,
        rayTraj stepFn u w n - (-w.1) = ((1 / 2 : ℂ) ^ n) • (u - (-w.1)) := fun u n ↦ by
      induction n with
      | zero => simp [rayTraj_zero]
      | succ n ih =>
        rw [rayTraj_succ]
        change (1 / 2 : ℂ) • rayTraj stepFn u w n +
            (1 / 2 : ℂ) • (1 - ex318Op N r) w.1 - (-w.1) =
          ((1 / 2 : ℂ) ^ (n + 1)) • (u - (-w.1))
        rw [h1A]
        have hcalc : (1 / 2 : ℂ) • rayTraj stepFn u w n + (1 / 2 : ℂ) • (-w.1) - (-w.1) =
            (1 / 2 : ℂ) • (rayTraj stepFn u w n - (-w.1)) := by module
        rw [hcalc, ih, smul_smul, pow_succ']
    have hlim_pos : Tendsto (fun n : ℕ ↦ rayTraj stepFn x0 w n) atTop (𝓝 (-w.1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [hhalf_step x0, norm_smul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      simpa [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖x0 - (-w.1)‖
    have hlim_neg : Tendsto (fun n : ℕ ↦ rayTraj stepFn xNeg2 w n) atTop (𝓝 (-w.1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [hhalf_step xNeg2, norm_smul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      simpa [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖xNeg2 - (-w.1)‖
    rw [tendsto_iff_eventually]
    intro s hs
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hlim_pos hs)
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hlim_neg hs)
    classical
    let F : Finset (NonuniformIdx N r) :=
      (Finset.range M₁).image (posRay N r) ∪ (Finset.range M₂).image (negRay N r)
    refine Filter.mem_cofinite.mpr (F.finite_toSet.subset fun l hl ↦ ?_)
    rcases exists_posRay_or_negRay l with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · by_contra hnF
      have hn : M₁ ≤ n := by
        by_contra hlt
        exact hnF (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
      exact hl (by
        change s (evolutionTraj N r _ _ x0 xNeg2 w (posRay N r n))
        rw [evolutionTraj_posRay h]
        exact hM₁ n hn)
    · by_contra hnF
      have hn : M₂ ≤ n := by
        by_contra hlt
        exact hnF (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
      exact hl (by
        change s (evolutionTraj N r _ _ x0 xNeg2 w (negRay N r n))
        rw [evolutionTraj_negRay h]
        exact hM₂ n hn)

/-- Both positive-ray and negative-ray step maps of `ex318Evolution h` are `ℂ`-linear in the
pair `(hist, w)`. -/
theorem ex318Evolution_isLinearEvolution {N r : ℕ} (h : IsNonuniformParam N r) :
    IsLinearEvolution (ex318Evolution h) := by
  refine ⟨fun n h₁ h₂ w₁ w₂ ↦ ?_, fun n c h₁ w ↦ ?_, fun n h₁ h₂ w₁ w₂ ↦ ?_,
    fun n c h₁ w ↦ ?_⟩ <;>
  · dsimp only [ex318Evolution]
    simp only [Pi.add_apply, Submodule.coe_add, Pi.smul_apply, SetLike.val_smul, map_add,
      map_smul, smul_add]
    module

/-- Stationary mapping evaluation `(ex318Evolution h).stationaryOp w = -w.1`. -/
@[simp, grind =] theorem ex318Evolution_stationaryOp_apply {N r : ℕ} (h : IsNonuniformParam N r)
    (w : ex318Submodule N r) : ((ex318Evolution h).stationaryOp w :
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) = -w.1 := by
  simp [ex318Evolution]

/-- Adjoint evaluation `S^* e_j = 0` on `{0, -2}` and `-e_j` elsewhere in `W`. -/
theorem ex318Evolution_stationaryOp_adjoint {N r : ℕ} (h : IsNonuniformParam N r)
    (j : NonuniformIdx N r) :
    ((ex318Evolution h).stationaryOp.adjoint (lp.single 2 j (1 : ℂ)) :
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) =
      if j = evenPt N r 0 ∨ j = evenPt N r (-1) then 0 else -lp.single 2 j (1 : ℂ) := by
  have hS : (ex318Evolution h).stationaryOp = -(ex318Submodule N r).subtypeL := rfl
  rw [hS, map_neg, neg_apply, Submodule.coe_neg, coe_subtypeL_adjoint_apply]
  split_ifs with hj
  · have hmem : lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 j (1 : ℂ) ∈
        (ex318Submodule N r)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨hu0, hum2⟩ := (mem_ex318Submodule_iff N r u).mp hu
      rw [lp.inner_single_right, RCLike.inner_apply]
      rcases hj with rfl | rfl
      · simp [hu0]
      · simp [hum2]
    rw [(ex318Submodule N r).starProjection_apply_eq_zero_iff.mpr hmem, neg_zero]
  · have hmem : lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 j (1 : ℂ) ∈
        ex318Submodule N r := by
      rw [mem_ex318Submodule_iff]
      push Not at hj
      rw [lp.single_apply, lp.single_apply, Pi.single_eq_of_ne hj.1.symm,
        Pi.single_eq_of_ne hj.2.symm]
      exact ⟨rfl, rfl⟩
    rw [Submodule.starProjection_eq_self_iff.mpr hmem]

/-- **Adjoint branch evaluation for `ex318Evolution` and divergence of `ex318Op` linear orbits**:
1. For `S = -(ex318Submodule N r).subtypeL`, `S^* e₀ = 0` while `S^* e_{r/N} = -e_{r/N}`.
2. The linear orbit `nonuniformState (ex318Op N r) 0 0 e_{r/N}` satisfies
   `‖x_{posRay n}‖ = 2 ^ n - 1` and fails to converge along `cofinite` to `-e_{r/N}`. -/
theorem errata_ex318_adjoint_and_linear_diverge {N r : ℕ} (h : IsNonuniformParam N r) :
    (((ex318Evolution h).stationaryOp.adjoint (lp.single 2 (evenPt N r 0) (1 : ℂ)) :
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) = 0 ∧
      ((ex318Evolution h).stationaryOp.adjoint (lp.single 2 (shiftedPt N r 0) (1 : ℂ)) :
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) = -lp.single 2 (shiftedPt N r 0) (1 : ℂ)) ∧
      (∀ n : ℕ, ‖nonuniformState (ex318Op N r) 0 0 (lp.single 2 (shiftedPt N r 0) (1 : ℂ))
          (posRay N r n)‖ = (2 : ℝ) ^ n - 1) ∧
      ¬ Tendsto (nonuniformState (N := N) (r := r) (ex318Op N r) 0 0
            (lp.single 2 (shiftedPt N r 0) (1 : ℂ)))
          cofinite (𝓝 (-lp.single 2 (shiftedPt N r 0) (1 : ℂ))) := by
  let w : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 := lp.single 2 (shiftedPt N r 0) (1 : ℂ)
  have hS0 : ((ex318Evolution h).stationaryOp.adjoint (lp.single 2 (evenPt N r 0) (1 : ℂ)) :
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) = 0 := by
    simp [ex318Evolution_stationaryOp_adjoint h]
  have hSshift : ((ex318Evolution h).stationaryOp.adjoint w :
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) = -w := by
    rw [ex318Evolution_stationaryOp_adjoint h,
      ite_eq_right (not_or.mpr ⟨shiftedPt_ne_evenPt h 0 0, shiftedPt_ne_evenPt h 0 (-1)⟩)]
  have hAw : ex318Op N r w = (2 : ℂ) • w := by
    ext j
    rw [ex318Op_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = shiftedPt N r 0
    · subst hj
      have heig : ex318Eig N r (shiftedPt N r 0) = 2 := by
        simp [ex318Eig, shiftedPt_ne_evenPt h 0 0, shiftedPt_ne_evenPt h 0 (-1)]
      rw [heig]
    · simp [w, lp.single_apply, Pi.single_eq_of_ne hj]
  have horb : ∀ n : ℕ, affineOrbit (ex318Op N r) 0 w n = (((2 : ℝ) ^ n - 1 : ℝ) : ℂ) • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [affineOrbit_succ, ih, map_smul, hAw, smul_smul]
      conv_lhs => rhs; rw [← one_smul ℂ w]
      rw [← add_smul]
      congr 1
      push_cast
      ring
  have hnorm_ray : ∀ n : ℕ, ‖nonuniformState (ex318Op N r) 0 0 w (posRay N r n)‖ =
      (2 : ℝ) ^ n - 1 := fun n ↦ by
    rw [nonuniformState_posRay h, horb n, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith),
      show ‖w‖ = 1 by simp [w, lp.norm_single], mul_one]
  refine ⟨⟨hS0, hSshift⟩, hnorm_ray, ?_⟩
  intro htend
  have hpos_tend : Tendsto (fun n : ℕ ↦
      ‖nonuniformState (ex318Op N r) 0 0 w (posRay N r n)‖) atTop (𝓝 ‖-w‖) :=
    (htend.comp (Nat.cofinite_eq_atTop ▸ (posRay_injective h).tendsto_cofinite)).norm
  simp_rw [hnorm_ray] at hpos_tend
  have hw_norm : ‖-w‖ = 1 := by simp [w, lp.norm_single]
  rw [hw_norm] at hpos_tend
  have hge3 : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_right_mono₀ (by norm_num) hn
    linarith
  have hlim_ge : (3 : ℝ) ≤ 1 := ge_of_tendsto hpos_tend hge3
  norm_num at hlim_ge

/-- The adjoint-image family `{(ex318Evolution h).stationaryOp.adjoint e_j}` is a Parseval frame
for `ex318Submodule N r`. -/
theorem ex318_projected_isHilbertFrame {N r : ℕ} (h : IsNonuniformParam N r) :
    IsParsevalFrame ℂ (fun j : NonuniformIdx N r ↦
      (ex318Evolution h).stationaryOp.adjoint (lp.single 2 j (1 : ℂ))) := by
  refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun w ↦ ?_⟩)
  have hinner : ∀ j : NonuniformIdx N r,
      ‖⟪(ex318Evolution h).stationaryOp.adjoint (lp.single 2 j (1 : ℂ)), w⟫_ℂ‖ ^ 2 =
        ‖w.1 j‖ ^ 2 := fun j ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ex318Evolution_stationaryOp_apply,
      inner_neg_right, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
      norm_neg]
  simp_rw [hinner]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun j : NonuniformIdx N r ↦ ‖w.1 j‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp w.1).summable (by rw [h2]; positivity)
  have htsum : (∑' j : NonuniformIdx N r, ‖w.1 j‖ ^ 2) = ‖w‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) w.1
    rw [h2] at hn
    simpa [Real.rpow_two, Submodule.norm_coe] using hn.symm
  exact ⟨hsum, by simp [htsum], by simp [htsum]⟩

/-- Every source `w ∈ ex318Submodule N r` under `ex318Evolution h` is stably recoverable in
infinitely many iterations from standard orthonormal basis measurements. -/
theorem ex318_isStablyRecoverableInfinite {N r : ℕ} (h : IsNonuniformParam N r) :
    IsStablyRecoverableInfinite (ex318Evolution h) stdBasis_isBesselFamily :=
  (isStablyRecoverableInfinite_iff_exists_isHilbertFrame_adjoint (ex318Evolution h)
    stdBasis_isBesselFamily).mpr ⟨1, 1, isParsevalFrame_iff.mp (ex318_projected_isHilbertFrame h)⟩

end Example318

/-! ### 2. Norm lower-bound counterexample under spectral contraction -/

section Theorem319Erratum

/-- **Counterexample to `‖(1 - A) w‖ ≥ ‖w‖` under `spectralRadius ℂ A < 1`**:
for `A = (1 / 4 : ℂ) • id` and `w = e₀`, `spectralRadius ℂ A < 1` holds while
`‖(1 - A) w‖ = 3 / 4 < 1 = ‖w‖`. -/
theorem errata_th319_norm_lower_bound (N r : ℕ) :
    let A : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 := (1 / 4 : ℂ) • ContinuousLinearMap.id ℂ _
    let w : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 := lp.single 2 (evenPt N r 0) (1 : ℂ)
    spectralRadius ℂ A < 1 ∧ ‖(1 - A) w‖ < ‖w‖ := by
  let A : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 := (1 / 4 : ℂ) • ContinuousLinearMap.id ℂ _
  let w : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 := lp.single 2 (evenPt N r 0) (1 : ℂ)
  have hnorm : ‖A‖ ≤ 1 / 4 := by
    dsimp only [A]
    rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hρ : spectralRadius ℂ A < 1 := by
    refine (spectralRadius_le_nnNorm A).trans_lt ?_
    have hlt : (‖A‖₊ : ℝ) < 1 := hnorm.trans_lt (by norm_num)
    exact_mod_cast hlt
  have hw_norm : ‖w‖ = 1 := by simp [w, lp.norm_single]
  have h1A_w : (1 - A) w = (3 / 4 : ℂ) • w := by
    ext j
    simp only [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.id_apply,
      lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, A]
    ring
  have hnorm_1Aw : ‖(1 - A) w‖ = 3 / 4 := by
    rw [h1A_w, norm_smul, hw_norm, mul_one]
    norm_num
  exact ⟨hρ, by rw [hnorm_1Aw, hw_norm]; norm_num⟩

end Theorem319Erratum

/-! ### 3. Two-dimensional contractive subspace recovery and canonical dual frame -/

section Example320

/-- Closed two-dimensional subspace `span {e₀, e_{r/N}}` in `ℓ²(Λ)`. -/
@[nolint defsWithUnderscore]
def ex320Submodule (N r : ℕ) : Submodule ℂ (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) :=
  let _ := Classical.decEq (NonuniformIdx N r)
  Submodule.span ℂ
    ({lp.single 2 (evenPt N r 0) (1 : ℂ), lp.single 2 (shiftedPt N r 0) (1 : ℂ)} :
      Set (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2))

/-- Completeness of the two-dimensional subspace `ex320Submodule N r`. -/
scoped instance instCompleteSpaceEx320Submodule (N r : ℕ) : CompleteSpace ↥(ex320Submodule N r) :=
  have : FiniteDimensional ℂ ↥(ex320Submodule N r) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  FiniteDimensional.completeSpace ℂ _

/-- Scalar contraction operator `(1 / 4 : ℂ) • id` on `ℓ²(Λ)`. -/
@[nolint defsWithUnderscore]
def ex320Op (N r : ℕ) :
    lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 :=
  (1 / 4 : ℂ) • ContinuousLinearMap.id ℂ _

/-- Strict spectral radius bound `spectralRadius ℂ (ex320Op N r) < 1`. -/
theorem spectralRadius_ex320Op_lt_one (N r : ℕ) : spectralRadius ℂ (ex320Op N r) < 1 := by
  have hnorm : ‖ex320Op N r‖ ≤ 1 / 4 := by
    rw [ex320Op, norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  refine (spectralRadius_le_nnNorm (ex320Op N r)).trans_lt ?_
  have hlt : (‖ex320Op N r‖₊ : ℝ) < 1 := hnorm.trans_lt (by norm_num)
  exact_mod_cast hlt

/-- Projected resolvent vectors `P_W (I - A^*)⁻¹ e_j` on `ex320Submodule N r` under `ex320Op N r`
equal `(4 / 3) e_j` for `j ∈ {0, r/N}` and `0` elsewhere. -/
theorem ex320_projected_eq {N r : ℕ} (j : NonuniformIdx N r) :
    (((ex320Submodule N r).orthogonalProjectionOnto
      (((isUnit_one_sub_adjoint_of_spectralRadius_lt_one
        (spectralRadius_ex320Op_lt_one N r)).unit⁻¹ :
          (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
            lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1
        (lp.single 2 j (1 : ℂ))) : ↥(ex320Submodule N r)) :
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) =
      if j = evenPt N r 0 ∨ j = shiftedPt N r 0 then
        (4 / 3 : ℂ) • lp.single 2 j (1 : ℂ)
      else 0 := by
  let hu := isUnit_one_sub_adjoint_of_spectralRadius_lt_one (spectralRadius_ex320Op_lt_one N r)
  have hadj : (1 - (ex320Op N r).adjoint) = (3 / 4 : ℂ) • ContinuousLinearMap.id ℂ _ := by
    ext x l
    have hA : (ex320Op N r).adjoint = (1 / 4 : ℂ) • ContinuousLinearMap.id ℂ _ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ex320Op, star_smul,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id,
        show star (1 / 4 : ℂ) = 1 / 4 by norm_num]
    rw [sub_apply, one_apply_eq_self, hA]
    simp only [lp.coeFn_sub, Pi.sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hunit_inv_apply : ∀ z : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2,
      (hu.unit⁻¹ : (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1 ((1 - (ex320Op N r).adjoint) z) = z :=
    fun z ↦ by
      have h1 := congrArg (fun T : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
          lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 ↦
        (hu.unit⁻¹ : (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
           lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1 (T z)) hu.unit_spec
      have h2 : (hu.unit⁻¹ : (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
          lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1 (hu.unit.1 z) = z := by
        change ((hu.unit⁻¹ : _).1 * hu.unit.1) z = z
        simp
      exact h1.symm.trans h2
  have hinv_apply : (hu.unit⁻¹ : (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1 (lp.single 2 j (1 : ℂ)) =
      (4 / 3 : ℂ) • lp.single 2 j (1 : ℂ) := by
    have hmul : (1 - (ex320Op N r).adjoint) ((4 / 3 : ℂ) • lp.single 2 j (1 : ℂ)) =
        lp.single 2 j (1 : ℂ) := by
      rw [hadj]
      simp [smul_smul]
    nth_rw 1 [← hmul]
    exact hunit_inv_apply _
  rw [Submodule.coe_orthogonalProjectionOnto_apply, hinv_apply]
  split_ifs with hj
  · have hmem : (4 / 3 : ℂ) • lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 j (1 : ℂ) ∈
        ex320Submodule N r := by
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rcases hj with rfl | rfl
      · exact Or.inl (by ext k; by_cases hk : k = evenPt N r 0 <;> simp [lp.single_apply, hk])
      · exact Or.inr (by ext k; by_cases hk : k = shiftedPt N r 0 <;> simp [lp.single_apply, hk])
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  · have horth : (4 / 3 : ℂ) • lp.single (E := fun _ : NonuniformIdx N r ↦ ℂ) 2 j (1 : ℂ) ∈
        (ex320Submodule N r)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu'
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu'
      · rintro y hy
        push Not at hj
        rcases hy with rfl | rfl
        · simp [inner_smul_right, lp.inner_single_left, lp.single_apply,
            Pi.single_eq_of_ne hj.1.symm]
        · simp [inner_smul_right, lp.inner_single_left, lp.single_apply,
            Pi.single_eq_of_ne hj.2.symm]
      · exact inner_zero_left _
      · intro a b _ _ ha hb
        rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha
        rw [inner_smul_left, ha, mul_zero]
    rw [(ex320Submodule N r).starProjection_apply_eq_zero_iff.mpr horth]

/-- The projected resolvent family `{P_W (I - A^*)⁻¹ e_j}` forms a `(16 / 9)`-tight frame for
`ex320Submodule N r`. -/
theorem ex320_projected_isHilbertFrame {N r : ℕ} (h : IsNonuniformParam N r) :
    IsTightFrame ℂ
      (fun j : NonuniformIdx N r ↦
        (ex320Submodule N r).orthogonalProjectionOnto
          (((isUnit_one_sub_adjoint_of_spectralRadius_lt_one
            (spectralRadius_ex320Op_lt_one N r)).unit⁻¹ :
              (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
                lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1
            (lp.single 2 j (1 : ℂ))))
      (16 / 9) := by
  refine isTightFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨by norm_num, le_rfl, fun w ↦ ?_⟩)
  have hcoord : ∀ j : NonuniformIdx N r,
      j ≠ evenPt N r 0 → j ≠ shiftedPt N r 0 → w.1 j = 0 := by
    have hw_span : w.1 ∈ ex320Submodule N r := w.2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_span
    · rintro y hy j hj0 hj1
      rcases hy with rfl | rfl
      · simp [lp.single_apply, hj0]
      · simp [lp.single_apply, hj1]
    · intro j _ _; simp
    · intro a b _ _ ha hb j hj0 hj1
      simp [ha j hj0 hj1, hb j hj0 hj1]
    · intro c a _ ha j hj0 hj1
      simp [ha j hj0 hj1]
  have hnorm_w : ‖w‖ ^ 2 = ‖w.1 (evenPt N r 0)‖ ^ 2 + ‖w.1 (shiftedPt N r 0)‖ ^ 2 := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have htsum := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) w.1
    rw [h2] at htsum
    simp_rw [Real.rpow_two] at htsum
    have hsupp : ∀ j : NonuniformIdx N r,
        j ∉ ({evenPt N r 0, shiftedPt N r 0} : Finset (NonuniformIdx N r)) →
          ‖w.1 j‖ ^ 2 = 0 := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hcoord j hj.1 hj.2, norm_zero, zero_pow two_ne_zero]
    rw [← Submodule.norm_coe w, htsum, tsum_eq_sum hsupp,
      Finset.sum_pair (evenPt_ne_shiftedPt h 0 0)]
  have hterm : ∀ j : NonuniformIdx N r,
      ‖⟪(ex320Submodule N r).orthogonalProjectionOnto
        (((isUnit_one_sub_adjoint_of_spectralRadius_lt_one
          (spectralRadius_ex320Op_lt_one N r)).unit⁻¹ :
            (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
               lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1
          (lp.single 2 j (1 : ℂ))), w⟫_ℂ‖ ^ 2 =
        if j = evenPt N r 0 ∨ j = shiftedPt N r 0 then (16 / 9) * ‖w.1 j‖ ^ 2 else 0 := fun j ↦ by
    rw [(ex320Submodule N r).coe_inner]
    change ‖⟪(((ex320Submodule N r).orthogonalProjectionOnto _ : ↥(ex320Submodule N r)) :
        lp (fun _ : NonuniformIdx N r ↦ ℂ) 2), w.1⟫_ℂ‖ ^ 2 = _
    rw [ex320_projected_eq j]
    split_ifs with hj
    · rw [inner_smul_left, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
        norm_mul, Complex.norm_conj, show ‖(4 / 3 : ℂ)‖ = 4 / 3 by norm_num, mul_pow]
      norm_num
    · simp
  simp_rw [hterm]
  have hsupp2 : ∀ j : NonuniformIdx N r,
      j ∉ ({evenPt N r 0, shiftedPt N r 0} : Finset (NonuniformIdx N r)) →
        (if j = evenPt N r 0 ∨ j = shiftedPt N r 0 then (16 / 9 : ℝ) * ‖w.1 j‖ ^ 2 else 0) = 0 :=
    fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2]
  have hsum_eq : (∑' j : NonuniformIdx N r,
      if j = evenPt N r 0 ∨ j = shiftedPt N r 0 then (16 / 9 : ℝ) * ‖w.1 j‖ ^ 2 else 0) =
      (16 / 9) * ‖w‖ ^ 2 := by
    rw [tsum_eq_sum hsupp2, Finset.sum_pair (evenPt_ne_shiftedPt h 0 0)]
    simp only [true_or, or_true, ↓reduceIte, hnorm_w]
    ring
  exact ⟨summable_of_ne_finset_zero hsupp2, hsum_eq.ge, hsum_eq.le⟩

/-- Canonical dual frame of the `(16 / 9)`-tight projected resolvent frame on `ex320Submodule N r`:
`\tilde{g}_j = (3 / 4) e_j` for `j ∈ {0, r/N}` and `0` elsewhere. -/
theorem ex320_dualFamily_eq {N r : ℕ} (h : IsNonuniformParam N r) (j : NonuniformIdx N r) :
    (((isTightFrame_iff.mp (ex320_projected_isHilbertFrame h)).dualFamily j :
        ↥(ex320Submodule N r)) : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) =
      if j = evenPt N r 0 ∨ j = shiftedPt N r 0 then
        (3 / 4 : ℂ) • lp.single 2 j (1 : ℂ)
      else 0 := by
  let hf := isTightFrame_iff.mp (ex320_projected_isHilbertFrame h)
  let f : NonuniformIdx N r → ↥(ex320Submodule N r) := fun k ↦
    (ex320Submodule N r).orthogonalProjectionOnto
      (((isUnit_one_sub_adjoint_of_spectralRadius_lt_one
        (spectralRadius_ex320Op_lt_one N r)).unit⁻¹ :
          (lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
            lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)ˣ).1
        (lp.single 2 k (1 : ℂ)))
  have hframeCLM : ∀ u : ↥(ex320Submodule N r),
      hf.isBesselFamily.frameCLM u = (16 / 9 : ℂ) • u := by
    intro u
    refine ext_inner_right ℂ fun x ↦ ?_
    rw [hf.isBesselFamily.inner_frameCLM_left, lp.inner_eq_tsum]
    have hterm : ∀ k : NonuniformIdx N r,
        ⟪hf.isBesselFamily.analysisCLM u k, hf.isBesselFamily.analysisCLM x k⟫_ℂ =
          if k = evenPt N r 0 ∨ k = shiftedPt N r 0 then
            (16 / 9 : ℂ) * (star (u.1 k) * x.1 k)
          else 0 := fun k ↦ by
      rw [RCLike.inner_apply, IsBesselFamily.analysisCLM_apply, IsBesselFamily.analysisCLM_apply,
        (ex320Submodule N r).coe_inner, (ex320Submodule N r).coe_inner]
      change ⟪((f k : ↥(ex320Submodule N r)) :
          lp (fun _ : NonuniformIdx N r ↦ ℂ) 2), x.1⟫_ℂ *
        starRingEnd ℂ ⟪((f k : ↥(ex320Submodule N r)) :
          lp (fun _ : NonuniformIdx N r ↦ ℂ) 2), u.1⟫_ℂ = _
      rw [ex320_projected_eq k]
      split_ifs
      · rw [inner_smul_left, inner_smul_left, lp.inner_single_left, lp.inner_single_left,
          RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one]
        simp only [starRingEnd_apply, star_mul, star_div₀, star_ofNat, star_one]
        ring
      · simp
    simp_rw [hterm]
    have hsupp : ∀ k : NonuniformIdx N r,
        k ∉ ({evenPt N r 0, shiftedPt N r 0} : Finset (NonuniformIdx N r)) →
          (if k = evenPt N r 0 ∨ k = shiftedPt N r 0 then
            (16 / 9 : ℂ) * (star (u.1 k) * x.1 k)
          else 0) = 0 := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
    rw [tsum_eq_sum hsupp, Finset.sum_pair (evenPt_ne_shiftedPt h 0 0)]
    simp only [true_or, or_true, ↓reduceIte, inner_smul_left]
    rw [show starRingEnd ℂ (16 / 9 : ℂ) = (16 / 9 : ℂ) by rw [starRingEnd_apply]; simp]
    have hcoord : ∀ v : ↥(ex320Submodule N r), ∀ k : NonuniformIdx N r,
        k ≠ evenPt N r 0 → k ≠ shiftedPt N r 0 → v.1 k = 0 := fun v ↦ by
      have hv_span : v.1 ∈ ex320Submodule N r := v.2
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_span
      · rintro y hy k hk0 hk1
        rcases hy with rfl | rfl
        · simp [lp.single_apply, hk0]
        · simp [lp.single_apply, hk1]
      · intro k _ _; simp
      · intro a b _ _ ha hb k hk0 hk1; simp [ha k hk0 hk1, hb k hk0 hk1]
      · intro c a _ ha k hk0 hk1; simp [ha k hk0 hk1]
    have hsupp_ux : ∀ k : NonuniformIdx N r,
        k ∉ ({evenPt N r 0, shiftedPt N r 0} : Finset (NonuniformIdx N r)) →
          ⟪u.1 k, x.1 k⟫_ℂ = 0 := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hcoord u k hk.1 hk.2, inner_zero_left]
    have hinner_ux : ⟪u, x⟫_ℂ = star (u.1 (evenPt N r 0)) * x.1 (evenPt N r 0) +
        star (u.1 (shiftedPt N r 0)) * x.1 (shiftedPt N r 0) := by
      change ⟪u.1, x.1⟫_ℂ = _
      rw [lp.inner_eq_tsum, tsum_eq_sum hsupp_ux, Finset.sum_pair (evenPt_ne_shiftedPt h 0 0)]
      simp only [RCLike.inner_apply, starRingEnd_apply]
      ring
    rw [hinner_ux]
    ring
  have hsymm : hf.frameEquiv.symm (f j) = (9 / 16 : ℂ) • f j := by
    apply hf.frameEquiv.injective
    rw [hf.frameEquiv.apply_symm_apply, hf.frameEquiv_apply, map_smul, hframeCLM, smul_smul]
    norm_num
  have hdual : hf.dualFamily j = (9 / 16 : ℂ) • f j := by
    rw [hf.dualFamily_apply]
    exact hsymm
  rw [hdual, SetLike.val_smul, ex320_projected_eq j]
  split_ifs
  · rw [smul_smul]; norm_num
  · simp

/-- Under standard orthonormal basis measurements, `linearEvolution` for `ex320Op N r` on
`ex320Submodule N r` satisfies `IsStablyRecoverableInfinite`. -/
theorem ex320_isStablyRecoverableInfinite {N r : ℕ} (h : IsNonuniformParam N r) :
    IsStablyRecoverableInfinite
      (linearEvolution h (spectralRadius_ex320Op_lt_one N r) (ex320Submodule N r))
      stdBasis_isBesselFamily :=
  (isStablyRecoverableInfinite_linearEvolution_iff h (spectralRadius_ex320Op_lt_one N r)
    (ex320Submodule N r) stdBasis_isBesselFamily).mpr
    ⟨16 / 9, 16 / 9, isTightFrame_iff.mp (ex320_projected_isHilbertFrame h)⟩

/-- Sources `w ∈ ex320Submodule N r` evolved by `ex320Op N r` satisfy
`IsStablyRecoverableLinearInfinite` under standard orthonormal basis measurements. -/
theorem ex320_isStablyRecoverableLinearInfinite {N r : ℕ} (h : IsNonuniformParam N r) :
    IsStablyRecoverableLinearInfinite h (spectralRadius_ex320Op_lt_one N r)
      (ex320Submodule N r) stdBasis_isBesselFamily :=
  (isStablyRecoverableLinearInfinite_iff_isStablyRecoverableInfinite h
    (spectralRadius_ex320Op_lt_one N r) (ex320Submodule N r) stdBasis_isBesselFamily).mpr
    (ex320_isStablyRecoverableInfinite h)

end Example320

end Papers.arxiv_2501_16949
