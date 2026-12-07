module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Order
   Structures around Evolution Algebras", arXiv:2505.01444v1, https://arxiv.org/abs/2505.01444.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_01444.NaturalElementsAndOrthogonality

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Orthogonal Bipartite Bases, `n`-Natural Elements, and the `2`-FSEANI Disproof

This module formalizes the universal refutation of Conjecture 60 (`main.tex` lines 920–922) at
dimension `n = 2` over every field, together with the concluding definitions and theorems of
Section 4.2 (`main.tex` lines 1106–1129) of Alejandro González Nevado's *Order Structures around
Evolution Algebras* (`arXiv:2505.01444v1`) under standard Lean axioms.

## Main declarations

- **Universal resolution of `IsFSEANI` for `n = 0, 1, 2`**: `isFSEANI_zero`, `isFSEANI_one`,
  `fseaniTwoMatrix`, `not_isNnidempMatrix_fseaniTwoMatrix`, `not_isCFET_fseaniTwoMatrix`,
  `not_isFSEANI_two`, `not_isFSEANI_two_real`, `not_isFSEANI_two_complex`,
  `not_isFSEANI_two_of_isAlgClosed`, `not_fseani_conjecture_real_and_complex`.
- **Element dimension, orthogonal bipartite bases, and orthogonal complements**: `elemDim`,
  `IsOrthogonalBipartiteBasis`, `IsNNatural`, `not_isNNatural_zero`.
- **Theorem 88 counterexamples and two-sided repairs**: `thm88Part1Alg`,
  `isMinimalIdempotent_thm88Part1E`, `not_isNNatural_and_not_isNaturalIdempotent_thm88Part1E`,
  `not_isSimpleIdeal_thm88Part1_p1Ideal`, `thm88Part2Alg`, `thm88Part2_witness`,
  `isNNatural_of_orth`, `isNaturalIdempotent_of_twoSidedOrth_naturalBasis`,
  `isNNatural_and_isNaturalIdempotent_of_twoSidedOrth`,
  `exists_isMinimalIdempotent_of_twoSidedOrth_of_simpleEvolHasIdemp`,
  `exists_isMinimalIdempotent_of_twoSidedOrth_of_isRealClosed`,
  `exists_isMinimalIdempotent_of_twoSidedOrth_of_isAlgClosed`,
  `exists_isMinimalIdempotent_of_twoSidedOrth_of_isFSEANI`,
  `thm88_diag_fin2_rat_witness`.

## Source correspondence

- `main.tex`:
  - Section 4.1 Conjecture 60 (lines 920–922): universal disproof `not_isFSEANI_two`.
  - Section 4.2 element dimension, Definitions 86–87 (lines 1108–1116), Theorem 88 (line 1118),
    and scalar-idempotent remark (line 1122).

## Formalization notes

- **Conjecture 60 (`main.tex:920`)**: `IsFSEANI 2 K` fails over every field `K` (including `ℝ`,
  `ℂ`, and every algebraically closed field). Over fields with `∃ c : K, c ≠ 0 ∧ c ≠ 1`,
  `fseaniTwoMatrix c` (`[[c^2, c^3], [-1, -c]]`) has a non-CFET quadratic idempotent system
  with only the zero solution; over binary fields (`K ≅ 𝔽₂`), `[[1, 1], [1, 0]]` has only
  `(0, 0)` in `K` yet `(t, t^2)` with `t^3 + t + 1 = 0` in `AlgebraicClosure K`. Meanwhile,
  `SimpleEvolHasIdemp m K` holds for every `m` over real closed and algebraically closed fields.
- **Definition 86 (`main.tex:1109`)**: the bipartite decomposition `B = C₁ ∪ C₂`
  implicitly requires `Disjoint C₁ C₂` (as for Definition 83), which is included explicitly
  in `IsOrthogonalBipartiteBasis` and `IsNNatural`.
- **Remark 78 (`main.tex:1050–1052`, Part 2) & Theorem 88 (`main.tex:1118`)**:
  1. Part 1 omits two-sided orthogonality (`id({e}) ⊥ E`) and nonemptiness of `E` (`E ≠ ⊥`):
     `thm88Part1Alg` (3D non-commutative algebra `e₀² = e₀ + e₁, e₁ e₂ = e₀, e₂² = e₂`)
     satisfies every literal hypothesis of Part 1 with `E = span {e₂} ⊥ id({e₀ + e₁})`, yet
     `e₀ + e₁` is neither `2`-natural nor a natural idempotent; moreover `p1Ideal` is a minimal
     nonzero-product ideal with one-sided orthogonal complement `p1Comp` that is not simple
     (`not_isSimpleIdeal_thm88Part1_p1Ideal`, refuting literal Remark 78 Part 2). Adding
     `id({e}) ⊥ E` and `E ≠ ⊥` makes Part 1 (and its scalar generalization at line 1122) hold.
  2. Part 2 omits two-sided orthogonality (`E ⊥ id({a})` and `id({a}) ⊥ E`) and inherits the
     vacuous `IsFSEANI` hypothesis: `thm88Part2Alg ℂ` (`e₀² = e₁, e₂ e₁ = e₀`) satisfies every
     literal hypothesis of Part 2 (apart from the universally false `2`-FSEANI) with `a = e₀`,
     yet `id({e₀})` contains no nonzero idempotent; assuming two-sided orthogonality with
     `SimpleEvolHasIdemp` (automatically satisfied over `ℝ` and `ℂ`) gives the repaired theorem.
-/

public section

namespace Papers.arxiv_2505_01444

/-! ### 1. Universal resolution of `n`-FSEANI for `n = 0, 1, 2` and Conjecture 60 -/

section ConjectureDisproof

/-- Every field `K` is vacuously `0`-FSEANI because `Fin 0` has no indices. -/
theorem isFSEANI_zero (K : Type*) [Field K] : IsFSEANI 0 K := by
  rw [isFSEANI_iff]
  exact fun _ hnt ↦
    (((isNonTrivialZeroAxis_iff _).mp hnt).2 ((isCFET_iff _ _).mpr fun i ↦ Fin.elim0 i)).elim

/-- Every field `K` is `1`-FSEANI: a non-CFET `1 × 1` matrix has nonzero entry `ω 0 0`, giving
the nonzero idempotent `(ω 0 0)⁻¹`. -/
theorem isFSEANI_one (K : Type*) [Field K] : IsFSEANI 1 K := by
  rw [isFSEANI_iff]; intro ω hnt
  have hω0 : ω 0 0 ≠ 0 := by
    intro h0; apply ((isNonTrivialZeroAxis_iff _).mp hnt).2; rw [isCFET_iff]; intro i; fin_cases i
    have hp0 : idempPolyOfMatrix ω 0 = 0 := by simp [idempPolyOfMatrix_def, h0]
    simpa [hp0] using CFETDerives.eq_sys (p := idempPolyOfMatrix ω) 0
  rw [isNnidempMatrix_iff]
  refine ⟨fun _ ↦ (ω 0 0)⁻¹, fun h0 ↦ inv_ne_zero hω0 (congrFun h0 0), fun j ↦ ?_⟩
  fin_cases j
  change (ω 0 0)⁻¹ = MvPolynomial.aeval (fun _ : Fin 1 ↦ (ω 0 0)⁻¹) (idempPolyOfMatrix ω 0)
  simp only [aeval_idempPolyOfMatrix, Fin.sum_univ_one, Fin.isValue, Algebra.algebraMap_self,
    RingHom.id_apply]
  field_simp [hω0]

/-- Explicit `2 × 2` structure matrix `[[c^2, c^3], [-1, -c]]` giving a non-CFET zero-axis system
with only the zero solution over any field containing `c ∉ {0, 1}`. -/
@[expose] def fseaniTwoMatrix {K : Type*} [Ring K] (c : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then c ^ 2
    else if i = 1 ∧ j = 0 then -1
    else if i = 0 ∧ j = 1 then c ^ 3
    else -c

@[simp] theorem fseaniTwoMatrix_apply {K : Type*} [Ring K] (c : K) (i j : Fin 2) :
    fseaniTwoMatrix c i j =
      if i = 0 ∧ j = 0 then c ^ 2
      else if i = 1 ∧ j = 0 then -1
      else if i = 0 ∧ j = 1 then c ^ 3
      else -c := rfl

theorem not_isNnidempMatrix_fseaniTwoMatrix {K : Type*} [Field K] (c : K) :
    ¬ IsNnidempMatrix (fseaniTwoMatrix c) := by
  rw [isNnidempMatrix_iff]
  rintro ⟨x, hxne, hx⟩
  have hx0 : x 0 = c ^ 2 * x 0 ^ 2 - x 1 ^ 2 := by
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using hx 0
  have hx1 : x 1 = c ^ 3 * x 0 ^ 2 - c * x 1 ^ 2 := by
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using hx 1
  have hrel : x 1 = c * x 0 := by linear_combination hx1 - c * hx0
  have hz0 : x 0 = 0 := by rw [hrel] at hx0; linear_combination hx0
  have hz1 : x 1 = 0 := by rw [hz0, mul_zero] at hrel; exact hrel
  apply hxne
  ext j
  fin_cases j <;> assumption

private lemma coeff_single_X {K : Type*} [CommRing K] (k l : Fin 2) (d : ℕ) (hd : d ≠ 0) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) K).coeff (Finsupp.single l d) =
      if l = k ∧ d = 1 then 1 else 0 := by
  rw [← pow_one (MvPolynomial.X k), MvPolynomial.X_pow_eq_monomial]
  change (AddMonoidAlgebra.single (Finsupp.single k 1) (1 : K)).coeff (Finsupp.single l d) = _
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_eq_single_iff,
    eq_comm, hd]

private lemma coeff_single_X_sq {K : Type*} [CommRing K] (k l : Fin 2) (d : ℕ) (hd : d ≠ 0) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2).coeff (Finsupp.single l d) =
      if l = k ∧ d = 2 then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial]
  change (AddMonoidAlgebra.single (Finsupp.single k 2) (1 : K)).coeff (Finsupp.single l d) = _
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_eq_single_iff,
    eq_comm, hd]

theorem not_isCFET_fseaniTwoMatrix {K : Type*} [Field K] {c : K} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ¬ IsCFET K (idempPolyOfMatrix (fseaniTwoMatrix c)) := by
  intro hcfet
  let p := idempPolyOfMatrix (fseaniTwoMatrix c)
  let φ : MvPolynomial (Fin 2) K →ₗ[K] K :=
    { toFun := fun f ↦
        c ^ 2 * f.coeff (Finsupp.single 0 1) +
        c ^ 3 * f.coeff (Finsupp.single 1 1) +
        f.coeff (Finsupp.single 0 2)
      map_add' := fun f g ↦ by simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring
      map_smul' := fun r f ↦ by
        simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hφ0 : φ 0 = 0 := map_zero φ
  have hφX0 : φ (MvPolynomial.X 0) = c ^ 2 := by
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [coeff_single_X 0 0 1 one_ne_zero, coeff_single_X 0 1 1 one_ne_zero,
      coeff_single_X 0 0 2 (by decide)]
    simp
  have hφX1 : φ (MvPolynomial.X 1) = c ^ 3 := by
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [coeff_single_X 1 0 1 one_ne_zero, coeff_single_X 1 1 1 one_ne_zero,
      coeff_single_X 1 0 2 (by decide)]
    simp
  have hp_eval : ∀ i : Fin 2, φ (MvPolynomial.X i) = φ (p i) := fun i ↦ by
    have hpdef : p i = fseaniTwoMatrix c 0 i • MvPolynomial.X 0 ^ 2 +
        fseaniTwoMatrix c 1 i • MvPolynomial.X 1 ^ 2 := by
      simp [p, idempPolyOfMatrix_def, Fin.sum_univ_two, MvPolynomial.C_mul']
    rw [hpdef]
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, Finsupp.add_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [coeff_single_X_sq 0 0 1 one_ne_zero, coeff_single_X_sq 1 0 1 one_ne_zero,
      coeff_single_X_sq 0 1 1 one_ne_zero, coeff_single_X_sq 1 1 1 one_ne_zero,
      coeff_single_X_sq 0 0 2 (by decide), coeff_single_X_sq 1 0 2 (by decide)]
    fin_cases i <;> simp
  have hinv : ∀ {f g : MvPolynomial (Fin 2) K}, CFETDerives p f g → φ f = φ g := by
    intro f g hder
    induction hder with
    | eq_sys i => exact hp_eval i
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | neg _ ih => rw [map_neg, map_neg, ih]
    | eval_p i u v hu hv _ ih =>
      have huv : u = v := funext fun j ↦ by
        have hij := ih j
        rcases hu j with hu0 | ⟨k, huk⟩ <;> rcases hv j with hv0 | ⟨l, hvl⟩
        · rw [hu0, hv0]
        · exfalso
          rw [hu0, hvl, hφ0] at hij
          fin_cases l
          · change 0 = φ (MvPolynomial.X 0) at hij
            rw [hφX0] at hij; exact pow_ne_zero 2 hc0 hij.symm
          · change 0 = φ (MvPolynomial.X 1) at hij
            rw [hφX1] at hij; exact pow_ne_zero 3 hc0 hij.symm
        · exfalso
          rw [huk, hv0, hφ0] at hij
          fin_cases k
          · change φ (MvPolynomial.X 0) = 0 at hij
            rw [hφX0] at hij; exact pow_ne_zero 2 hc0 hij
          · change φ (MvPolynomial.X 1) = 0 at hij
            rw [hφX1] at hij; exact pow_ne_zero 3 hc0 hij
        · rw [huk, hvl]
          fin_cases k <;> fin_cases l
          · rfl
          · exfalso
            rw [huk, hvl] at hij
            change φ (MvPolynomial.X 0) = φ (MvPolynomial.X 1) at hij
            rw [hφX0, hφX1] at hij
            have hfac : c ^ 2 * (1 - c) = 0 := by linear_combination hij
            exact (mul_eq_zero.mp hfac).elim (pow_ne_zero 2 hc0) (sub_ne_zero.mpr hc1.symm)
          · exfalso
            rw [huk, hvl] at hij
            change φ (MvPolynomial.X 1) = φ (MvPolynomial.X 0) at hij
            rw [hφX1, hφX0] at hij
            have hfac : c ^ 2 * (1 - c) = 0 := by linear_combination -hij
            exact (mul_eq_zero.mp hfac).elim (pow_ne_zero 2 hc0) (sub_ne_zero.mpr hc1.symm)
          · rfl
      rw [huv]
    | smul_eq_zero_cancel a ha f _ ih =>
      rw [MvPolynomial.C_mul', map_smul, smul_eq_mul, hφ0] at ih
      rw [hφ0]
      exact (mul_eq_zero.mp ih).resolve_left ha
  have hzero : φ (MvPolynomial.X 0) = φ 0 := hinv ((isCFET_iff _ _).mp hcfet 0)
  rw [hφX0, hφ0] at hzero
  exact pow_ne_zero 2 hc0 hzero

private lemma not_isFSEANI_two_of_binary (K : Type*) [Field K] (hbin : ∀ x : K, x = 0 ∨ x = 1) :
    ¬ IsFSEANI 2 K := by
  intro hfseani
  have h2 : (1 + 1 : K) = 0 := by
    rcases hbin (1 + 1 : K) with h0 | h1
    · exact h0
    · exfalso; exact one_ne_zero (by linear_combination h1)
  let ω : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
  have hncfet : ¬ IsCFET K (idempPolyOfMatrix ω) := by
    intro hcfet
    let L := AlgebraicClosure K
    let f : Polynomial L := Polynomial.X ^ 3 + Polynomial.X + 1
    have hnat : f.natDegree = 3 := by
      dsimp only [f]
      compute_degree!
    have hdeg : f.degree ≠ 0 := by
      intro hdeg0
      have h0 : f.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg0)
      omega
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root f hdeg
    have ht_eq : t ^ 3 + t + 1 = 0 := by
      simpa only [f, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] using ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add,
        one_ne_zero] at ht_eq
    have h2L : (2 : L) = 0 := by
      have h11 : (1 + 1 : L) = 0 := by
        simpa [map_add, map_one, map_zero] using congrArg (algebraMap K L) h2
      rwa [← two_mul, mul_one] at h11
    let v : Fin 2 → L := ![t, t ^ 2]
    have hvsol : ∀ j : Fin 2, v j = MvPolynomial.aeval v (idempPolyOfMatrix ω j) := fun j ↦ by
      rw [aeval_idempPolyOfMatrix, Fin.sum_univ_two]
      fin_cases j
      · have hmul : (t ^ 2 + (t ^ 2) ^ 2) - t = t * (t ^ 3 + t + 1) - (2 : L) * t := by ring
        rw [h2L, zero_mul, sub_zero, ht_eq, mul_zero, sub_eq_zero] at hmul
        simpa [v, ω] using hmul.symm
      · simp [v, ω]
    have hv0 := congrFun (hcfet.eq_zero_of_aeval (L := L) hvsol) 0
    exact ht0 (by simpa [v] using hv0)
  obtain ⟨x, hxne, hx⟩ := (isNnidempMatrix_iff _).mp
    ((isFSEANI_iff _ _).mp hfseani ω
      ((isNonTrivialZeroAxis_iff _).mpr ⟨zeroAxisForm_idempPolyOfMatrix ω, hncfet⟩))
  have hx0 : x 0 = x 0 ^ 2 + x 1 ^ 2 := by
    simpa [ω, Fin.sum_univ_two] using hx 0
  have hx1 : x 1 = x 0 ^ 2 := by
    simpa [ω, Fin.sum_univ_two] using hx 1
  rcases hbin (x 0) with h0 | h0 <;> rcases hbin (x 1) with h1 | h1
  · apply hxne; ext j; fin_cases j <;> assumption
  · rw [h0, h1] at hx1; simp at hx1
  · rw [h0, h1] at hx1; simp at hx1
  · rw [h0, h1, one_pow, h2] at hx0; exact one_ne_zero hx0

/-- Universal refutation of Conjecture 60 at dimension `n = 2`: **no** field `K` is
`2`-FSEANI. -/
theorem not_isFSEANI_two (K : Type*) [Field K] : ¬ IsFSEANI 2 K := by
  by_cases hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1
  · obtain ⟨c, hc0, hc1⟩ := hc
    intro hfseani
    have hnt : IsNonTrivialZeroAxis (idempPolyOfMatrix (fseaniTwoMatrix c)) :=
      (isNonTrivialZeroAxis_iff _).mpr
        ⟨zeroAxisForm_idempPolyOfMatrix _, not_isCFET_fseaniTwoMatrix hc0 hc1⟩
    exact not_isNnidempMatrix_fseaniTwoMatrix c ((isFSEANI_iff _ _).mp hfseani _ hnt)
  · push Not at hc
    exact not_isFSEANI_two_of_binary K fun x ↦ by
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr (hc x hx0)

theorem not_isFSEANI_two_real : ¬ IsFSEANI 2 ℝ := not_isFSEANI_two ℝ

theorem not_isFSEANI_two_complex : ¬ IsFSEANI 2 ℂ := not_isFSEANI_two ℂ

theorem not_isFSEANI_two_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    ¬ IsFSEANI 2 K := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  intro hfseani
  have hnt : IsNonTrivialZeroAxis (idempPolyOfMatrix (fseaniTwoMatrix c)) :=
    (isNonTrivialZeroAxis_iff _).mpr
      ⟨zeroAxisForm_idempPolyOfMatrix _, not_isCFET_fseaniTwoMatrix hc.1 hc.2⟩
  exact not_isNnidempMatrix_fseaniTwoMatrix c ((isFSEANI_iff _ _).mp hfseani _ hnt)

theorem not_fseani_conjecture_real_and_complex :
    (¬ ∀ n : ℕ, 1 ≤ n → IsFSEANI n ℝ) ∧ (¬ ∀ n : ℕ, 1 ≤ n → IsFSEANI n ℂ) :=
  ⟨fun h ↦ not_isFSEANI_two_real (h 2 (by decide)),
   fun h ↦ not_isFSEANI_two_complex (h 2 (by decide))⟩

end ConjectureDisproof

/-! ### 2. Element dimension, orthogonal bipartite bases, and orthogonal complements -/

section BipartiteAndComplements

section Defs86_87

/-- The dimension of `a : A` in a finite-dimensional algebra, defined as
`Module.finrank K (tidSpan K {a})`. -/
noncomputable def elemDim (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [FiniteDimensional K A] (a : A) : ℕ :=
  @Fintype.card (Module.Basis.ofVectorSpaceIndex K (tidSpan K {a}))
    (@Fintype.ofFinite _
      (Module.Finite.finite_basis (Module.Basis.ofVectorSpace K (tidSpan K {a}))))

theorem elemDim_def (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [FiniteDimensional K A] (a : A) :
    elemDim K a = Module.finrank K (tidSpan K {a}) := by
  let b := Module.Basis.ofVectorSpace K (tidSpan K {a})
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex K (tidSpan K {a})) :=
    @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  exact (Module.finrank_eq_card_basis b).symm

variable {K : Type*} {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- A basis `b` of `A` is an orthogonal bipartite basis if its index set partitions into two
nonempty disjoint parts `C₁` and `C₂` satisfying `b i * b j = 0` for all `i ∈ C₁, j ∈ C₂`. -/
def IsOrthogonalBipartiteBasis {ι : Type*} (b : Module.Basis ι K A) : Prop :=
  ∃ C₁ C₂ : Set ι, C₁.Nonempty ∧ C₂.Nonempty ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = Set.univ ∧
    ∀ i ∈ C₁, ∀ j ∈ C₂, b i * b j = 0

theorem isOrthogonalBipartiteBasis_def {ι : Type*} (b : Module.Basis ι K A) :
    IsOrthogonalBipartiteBasis b =
      (∃ C₁ C₂ : Set ι, C₁.Nonempty ∧ C₂.Nonempty ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = Set.univ ∧
        ∀ i ∈ C₁, ∀ j ∈ C₂, b i * b j = 0) := by rfl

@[grind =] theorem isOrthogonalBipartiteBasis_iff {ι : Type*} (b : Module.Basis ι K A) :
    IsOrthogonalBipartiteBasis b ↔
      ∃ C₁ C₂ : Set ι, C₁.Nonempty ∧ C₂.Nonempty ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = Set.univ ∧
        ∀ i ∈ C₁, ∀ j ∈ C₂, b i * b j = 0 := Iff.rfl

variable (K)

/-- An element `c : A` is `n`-natural if there is an orthogonal bipartite basis `b = C ∪ C'`
with `C` finite of cardinality `n`, `c ∈ b '' C`, and `tidSpan K {c} = Submodule.span K (b '' C)`.
-/
def IsNNatural (n : ℕ) (c : A) : Prop :=
  ∃ (s : Set A) (b : Module.Basis s K A) (C C' : Set s),
    C.Nonempty ∧ C'.Nonempty ∧ Disjoint C C' ∧ C ∪ C' = Set.univ ∧
    (∀ i ∈ C, ∀ j ∈ C', b i * b j = 0) ∧
    C.Finite ∧ C.ncard = n ∧ (∃ i₀ ∈ C, b i₀ = c) ∧ tidSpan K {c} = Submodule.span K (b '' C)

theorem isNNatural_def (n : ℕ) (c : A) :
    IsNNatural K n c =
      (∃ (s : Set A) (b : Module.Basis s K A) (C C' : Set s),
        C.Nonempty ∧ C'.Nonempty ∧ Disjoint C C' ∧ C ∪ C' = Set.univ ∧
        (∀ i ∈ C, ∀ j ∈ C', b i * b j = 0) ∧
        C.Finite ∧ C.ncard = n ∧ (∃ i₀ ∈ C, b i₀ = c) ∧
        tidSpan K {c} = Submodule.span K (b '' C)) := by rfl

@[grind =] theorem isNNatural_iff (n : ℕ) (c : A) :
    IsNNatural K n c ↔
      ∃ (s : Set A) (b : Module.Basis s K A) (C C' : Set s),
        C.Nonempty ∧ C'.Nonempty ∧ Disjoint C C' ∧ C ∪ C' = Set.univ ∧
        (∀ i ∈ C, ∀ j ∈ C', b i * b j = 0) ∧
        C.Finite ∧ C.ncard = n ∧ (∃ i₀ ∈ C, b i₀ = c) ∧
        tidSpan K {c} = Submodule.span K (b '' C) := Iff.rfl

theorem not_isNNatural_zero [Nontrivial K] (n : ℕ) : ¬ IsNNatural K n (0 : A) := by
  rintro ⟨_, b, _, _, _, _, _, _, _, _, _, ⟨i₀, _, hi₀⟩, _⟩
  exact b.ne_zero i₀ hi₀

end Defs86_87

/-! ### 3. Theorem 88 literal counterexamples and two-sided repairs (`main.tex` L1118–1129)
-/

section Thm88Counterexamples

/-- 3D non-commutative `ℚ`-algebra (`e₀² = e₀ + e₁`, `e₁ e₂ = e₀`, `e₂² = e₂`, others `0`)
refuting the literal Part 1 of Theorem 88 (`E ⊥ id({e})` without `id({e}) ⊥ E`). -/
@[ext] structure thm88Part1Alg : Type where
  /-- Coordinate function on `Fin 3`. -/
  toFun : Fin 3 → ℚ

instance : Zero thm88Part1Alg where zero := ⟨0⟩
instance : Add thm88Part1Alg where add x y := ⟨x.toFun + y.toFun⟩
instance : Neg thm88Part1Alg where neg x := ⟨-x.toFun⟩
instance : Sub thm88Part1Alg where sub x y := ⟨x.toFun - y.toFun⟩
instance : SMul ℚ thm88Part1Alg where smul r x := ⟨r • x.toFun⟩

instance : Mul thm88Part1Alg where
  mul x y := ⟨![x.toFun 0 * y.toFun 0 + x.toFun 1 * y.toFun 2,
    x.toFun 0 * y.toFun 0, x.toFun 2 * y.toFun 2]⟩

@[simp] private lemma thm88Part1Alg_zero (i : Fin 3) : (0 : thm88Part1Alg).toFun i = 0 := rfl
@[simp] private lemma thm88Part1Alg_add (x y : thm88Part1Alg) (i : Fin 3) :
    (x + y).toFun i = x.toFun i + y.toFun i := rfl
@[simp] private lemma thm88Part1Alg_neg (x : thm88Part1Alg) (i : Fin 3) :
    (-x).toFun i = -x.toFun i := rfl
@[simp] private lemma thm88Part1Alg_sub (x y : thm88Part1Alg) (i : Fin 3) :
    (x - y).toFun i = x.toFun i - y.toFun i := rfl
@[simp] private lemma thm88Part1Alg_smul (r : ℚ) (x : thm88Part1Alg) (i : Fin 3) :
    (r • x).toFun i = r * x.toFun i := rfl
@[simp] private lemma thm88Part1Alg_mul_zero (x y : thm88Part1Alg) :
    (x * y).toFun 0 = x.toFun 0 * y.toFun 0 + x.toFun 1 * y.toFun 2 := rfl
@[simp] private lemma thm88Part1Alg_mul_one (x y : thm88Part1Alg) :
    (x * y).toFun 1 = x.toFun 0 * y.toFun 0 := rfl
@[simp] private lemma thm88Part1Alg_mul_two (x y : thm88Part1Alg) :
    (x * y).toFun 2 = x.toFun 2 * y.toFun 2 := rfl

instance : AddCommGroup thm88Part1Alg where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul := nsmulRec
  neg_add_cancel a := by ext i; simp
  zsmul := zsmulRec
  add_comm a b := by ext i; simp [add_comm]
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]

instance : NonUnitalNonAssocRing thm88Part1Alg where
  left_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  right_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  zero_mul x := by ext i; fin_cases i <;> simp
  mul_zero x := by ext i; fin_cases i <;> simp

instance : Module ℚ thm88Part1Alg where
  one_smul x := by ext i; simp
  mul_smul r s x := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r x y := by ext i; simp [mul_add]
  add_smul r s x := by ext i; simp [add_mul]
  zero_smul x := by ext i; simp

instance : IsScalarTower ℚ thm88Part1Alg thm88Part1Alg where
  smul_assoc r x y := by ext i; fin_cases i <;> simp <;> ring

instance : SMulCommClass ℚ thm88Part1Alg thm88Part1Alg where
  smul_comm r x y := by ext i; fin_cases i <;> simp <;> ring

instance : FiniteDimensional ℚ thm88Part1Alg :=
  let e : thm88Part1Alg ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := thm88Part1Alg.toFun
      invFun := thm88Part1Alg.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  e.symm.finiteDimensional

/-- Basis element `e_k` (`k : Fin 3`) of `thm88Part1Alg`. -/
def p1E (k : Fin 3) : thm88Part1Alg := ⟨Pi.single k 1⟩

@[simp] lemma p1E_apply (k i : Fin 3) :
    (p1E k).toFun i = if i = k then 1 else 0 := by
  simp only [p1E, Pi.single_apply, eq_comm]

/-- Minimal 2D evolution ideal `span {e₀, e₁}` inside `thm88Part1Alg`. -/
def p1Ideal : Submodule ℚ thm88Part1Alg where
  carrier := {x | x.toFun 2 = 0}
  add_mem' {a b} ha hb := by
    change (a + b).toFun 2 = 0
    simp [show a.toFun 2 = 0 from ha, show b.toFun 2 = 0 from hb]
  zero_mem' := rfl
  smul_mem' r {a} ha := by
    change (r • a).toFun 2 = 0
    simp [show a.toFun 2 = 0 from ha]

/-- One-sided orthogonal complement `span {e₂}` (`p1Comp ⊥ p1Ideal`) in `thm88Part1Alg`. -/
def p1Comp : Submodule ℚ thm88Part1Alg where
  carrier := {x | x.toFun 0 = 0 ∧ x.toFun 1 = 0}
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r {a} ha := ⟨by simp [ha.1], by simp [ha.2]⟩

lemma p1Ideal_isTwoSided : NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ p1Ideal :=
  ⟨fun a x hx ↦ by change (a * x).toFun 2 = 0; simp [show x.toFun 2 = 0 from hx],
   fun x hx a ↦ by change (x * a).toFun 2 = 0; simp [show x.toFun 2 = 0 from hx]⟩

private lemma p1Ideal_isEvolutionIdeal : IsEvolutionIdeal ℚ p1Ideal := by
  rw [isEvolutionIdeal_def]; refine ⟨p1Ideal_isTwoSided, ?_⟩
  let be : Fin 2 → idealToSubalgebra p1Ideal_isTwoSided :=
    ![⟨p1E 0, by simp [p1Ideal]⟩, ⟨p1E 1, by simp [p1Ideal]⟩]
  have hli : LinearIndependent ℚ be := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hc' := congrArg (fun x : idealToSubalgebra p1Ideal_isTwoSided ↦ x.1.toFun i.castSucc) hc
    fin_cases i
    · simpa [be] using hc'
    · simpa [be] using hc'
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range be) := by
    rintro ⟨x, hx⟩ _
    have hx2 : x.toFun 2 = 0 := hx
    have hx_eq : (⟨x, hx⟩ : idealToSubalgebra p1Ideal_isTwoSided) =
        x.toFun 0 • be 0 + x.toFun 1 • be 1 := by
      apply Subtype.ext; ext i; fin_cases i <;> simp [be, hx2]
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [isEvolutionSubalgebra_iff]
  refine EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hsp) fun i j hij ↦ ?_
  apply Subtype.ext; rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · ext k; fin_cases k <;> simp [be]
  · ext k; fin_cases k <;> simp [be]
  · exact (hij rfl).elim

theorem isMinimalIdempotent_thm88Part1E :
    let e : thm88Part1Alg := p1E 0 + p1E 1
    IsMinimalIdempotent ℚ e ∧ tidSpan ℚ {e} = p1Ideal ∧
      IsEvolutionIdeal ℚ (tidSpan ℚ {e}) ∧ elemDim ℚ e = 2 ∧
      IsOrthogonalComplement p1Comp (tidSpan ℚ {e}) ∧
      (∀ y ∈ p1Comp, ∀ x ∈ p1Ideal, y * x = 0) := by
  intro e
  have he_toFun : e.toFun 0 = 1 ∧ e.toFun 1 = 1 ∧ e.toFun 2 = 0 := by simp [e]
  have he_sq : e * e = e := by
    ext i; fin_cases i <;> simp [he_toFun.1, he_toFun.2.1, he_toFun.2.2]
  have hp1_min : IsMinimalIdeal ℚ p1Ideal := by
    refine (isMinimalIdeal_iff _ _).mpr
      ⟨fun hbot ↦ ?_, p1Ideal_isTwoSided, fun J hJ hJne hJI ↦ le_antisymm hJI ?_⟩
    · have h0 : (p1E 0).toFun 0 = 0 := congrArg (fun x : thm88Part1Alg ↦ x.toFun 0)
        ((Submodule.mem_bot ℚ).mp (hbot ▸ (by simp [p1Ideal] : p1E 0 ∈ p1Ideal)))
      simp at h0
    · have hex : ∃ w ∈ J, w ≠ 0 := by
        by_contra h; push Not at h
        exact hJne (le_bot_iff.mp fun y hy ↦ (Submodule.mem_bot ℚ).mpr (h y hy))
      obtain ⟨w, hwJ, hw0⟩ := hex
      have hw2 : w.toFun 2 = 0 := hJI hwJ
      have he0_J : p1E 0 ∈ J := by
        by_cases h1 : w.toFun 1 = 0
        · have hw_0 : w.toFun 0 ≠ 0 := fun h0 ↦ hw0 <| by
            ext i; fin_cases i <;> assumption
          have hmul : (p1E 0 * w) * p1E 2 = w.toFun 0 • p1E 0 := by
            ext i; fin_cases i <;> simp [hw2]
          have hm := hJ.2 _ (hJ.1 (p1E 0) w hwJ) (p1E 2)
          rw [hmul] at hm
          simpa [smul_smul, inv_mul_cancel₀ hw_0] using J.smul_mem (w.toFun 0)⁻¹ hm
        · have hmul : w * p1E 2 = w.toFun 1 • p1E 0 := by
            ext i; fin_cases i <;> simp [hw2]
          have hm := hJ.2 w hwJ (p1E 2)
          rw [hmul] at hm
          simpa [smul_smul, inv_mul_cancel₀ h1] using J.smul_mem (w.toFun 1)⁻¹ hm
      have he1_J : p1E 1 ∈ J := by
        have hsub : p1E 0 * p1E 0 - p1E 0 = p1E 1 := by ext i; fin_cases i <;> simp
        rw [← hsub]
        exact J.sub_mem (hJ.1 (p1E 0) (p1E 0) he0_J) he0_J
      intro x hx
      have hx2 : x.toFun 2 = 0 := hx
      have hx_eq : x = x.toFun 0 • p1E 0 + x.toFun 1 • p1E 1 := by
        ext i; fin_cases i <;> simp [hx2]
      rw [hx_eq]
      exact J.add_mem (J.smul_mem _ he0_J) (J.smul_mem _ he1_J)
  have he_mem : e ∈ p1Ideal := by change e.toFun 2 = 0; exact he_toFun.2.2
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun x : thm88Part1Alg ↦ x.toFun 0) h0
    simp [he_toFun.1] at h
  have htid : tidSpan ℚ {e} = p1Ideal := tidSpan_singleton_eq_of_isMinimalIdeal hp1_min he_mem he_ne
  have hev : IsEvolutionIdeal ℚ (tidSpan ℚ {e}) := htid ▸ p1Ideal_isEvolutionIdeal
  have hdim : elemDim ℚ e = 2 := by
    rw [elemDim_def, htid]
    let eqv : ↥p1Ideal ≃ₗ[ℚ] (ℚ × ℚ) :=
      { toFun := fun x ↦ (x.1.toFun 0, x.1.toFun 1)
        invFun := fun p ↦ ⟨⟨![p.1, p.2, 0]⟩, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          ext i; fin_cases i <;> simp [show x.toFun 2 = 0 from hx]
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    simp [eqv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have horth : ∀ y ∈ p1Comp, ∀ x ∈ p1Ideal, y * x = 0 := fun y hy x hx ↦ by
    ext i; fin_cases i <;> simp [hy.1, hy.2, show x.toFun 2 = 0 from hx]
  have hcompl : IsCompl p1Comp (tidSpan ℚ {e}) := by
    rw [htid, isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · intro x hxC hxI
      ext i; fin_cases i
      · exact hxC.1
      · exact hxC.2
      · exact hxI
    · intro x _
      exact Submodule.mem_sup.mpr
        ⟨x.toFun 2 • p1E 2, p1Comp.smul_mem _ ⟨by simp, by simp⟩,
         ⟨![x.toFun 0, x.toFun 1, 0]⟩, rfl, by ext i; fin_cases i <;> simp⟩
  exact ⟨(isMinimalIdempotent_iff _ _).mpr ⟨he_sq, htid.symm ▸ hp1_min⟩, htid, hev, hdim,
    (isOrthogonalComplement_iff _ _).mpr
      ⟨(submoduleOrth_iff _ _).mpr fun y hy x hx ↦ horth y hy x (htid ▸ hx), hcompl⟩, horth⟩

/-- Refutation of the literal Part 1 of Theorem 88: `e = p1E 0 + p1E 1` satisfies all
explicit hypotheses of Part 1 (including a 1-element natural basis `{p1E 2}` of `p1Comp`), yet `e`
is neither `2`-natural nor a natural idempotent. -/
theorem not_isNNatural_and_not_isNaturalIdempotent_thm88Part1E :
    let e : thm88Part1Alg := p1E 0 + p1E 1
    let B₀ : Fin 2 → p1Ideal := ![⟨p1E 0, by simp [p1Ideal]⟩, ⟨p1E 1, by simp [p1Ideal]⟩]
    IsMinimalIdempotent ℚ e ∧ IsOrthogonalComplement p1Comp (tidSpan ℚ {e}) ∧
      (∀ i j : Fin 2, i ≠ j → (B₀ i : thm88Part1Alg) * (B₀ j : thm88Part1Alg) = 0) ∧
      ((B₀ 1 : thm88Part1Alg) * e = 0 ∧ (B₀ 0 : thm88Part1Alg) * e ≠ 0) ∧
      ¬ IsNNatural ℚ (elemDim ℚ e) e ∧ ¬ IsNaturalIdempotent ℚ e := by
  intro e B₀
  have hinfo := isMinimalIdempotent_thm88Part1E
  have htid : tidSpan ℚ {e} = p1Ideal := hinfo.2.1
  have h1e : (B₀ 1 : thm88Part1Alg) * e = 0 := by
    ext i; fin_cases i <;> simp [B₀, e]
  have h0e : (B₀ 0 : thm88Part1Alg) * e ≠ 0 := fun h0 ↦ by
    have hz := congrArg (fun x : thm88Part1Alg ↦ x.toFun 0) h0
    simp [B₀, e] at hz
  have hnot_nnat : ¬ IsNNatural ℚ (elemDim ℚ e) e := by
    rintro ⟨s, b, C, C', _, hC'ne, _, hCC', horth, _, _, ⟨i₀, hi₀, hbi₀⟩, hspan⟩
    obtain ⟨j, hj⟩ := hC'ne
    have hex_out : ∃ j' ∈ C', b j' ∉ p1Ideal := by
      by_contra hall; push Not at hall
      have hsub : Set.range b ⊆ (p1Ideal : Set thm88Part1Alg) := by
        rintro _ ⟨k, rfl⟩
        have hk : k ∈ C ∪ C' := hCC'.symm ▸ Set.mem_univ k
        rcases hk with hkC | hkC'
        · exact htid ▸ hspan ▸ Submodule.subset_span ⟨k, hkC, rfl⟩
        · exact hall k hkC'
      have htop : (⊤ : Submodule ℚ thm88Part1Alg) ≤ p1Ideal :=
        b.span_eq ▸ Submodule.span_le.mpr hsub
      have he2 : (p1E 2).toFun 2 = 0 := htop (Submodule.mem_top)
      simp at he2
    obtain ⟨j', hj', hj'out⟩ := hex_out
    have hmul0 : e * b j' = 0 := hbi₀ ▸ horth i₀ hi₀ j' hj'
    have h0 := congrArg (fun x : thm88Part1Alg ↦ x.toFun 0) hmul0
    have h1 := congrArg (fun x : thm88Part1Alg ↦ x.toFun 1) hmul0
    simp [e] at h0 h1
    apply hj'out
    change (b j').toFun 2 = 0
    linarith
  have hnot_nat : ¬ IsNaturalIdempotent ℚ e := by
    rw [isNaturalIdempotent_iff, isNaturalElement_iff]
    rintro ⟨_, s, b, hb, i₀, hi₀⟩
    have hex_out : ∃ j : s, j ≠ i₀ ∧ b j ∉ p1Ideal := by
      by_contra hall; push Not at hall
      have hsub : Set.range b ⊆ (p1Ideal : Set thm88Part1Alg) := by
        rintro _ ⟨k, rfl⟩
        by_cases hk : k = i₀
        · subst hk; rw [hi₀]; simp [p1Ideal, e]
        · exact hall k hk
      have htop : (⊤ : Submodule ℚ thm88Part1Alg) ≤ p1Ideal :=
        b.span_eq ▸ Submodule.span_le.mpr hsub
      have he2 : (p1E 2).toFun 2 = 0 := htop Submodule.mem_top
      simp at he2
    obtain ⟨j, hj, hjout⟩ := hex_out
    have hmul0 : e * b j = 0 := hi₀ ▸ hb i₀ j hj.symm
    have h0 := congrArg (fun x : thm88Part1Alg ↦ x.toFun 0) hmul0
    have h1 := congrArg (fun x : thm88Part1Alg ↦ x.toFun 1) hmul0
    simp [e] at h0 h1
    apply hjout
    change (b j).toFun 2 = 0
    linarith
  refine ⟨hinfo.1, hinfo.2.2.2.2.1, fun i j hij ↦ ?_, ⟨h1e, h0e⟩, hnot_nnat, hnot_nat⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · ext k; fin_cases k <;> simp [B₀]
  · ext k; fin_cases k <;> simp [B₀]
  · exact (hij rfl).elim

/-- Refutation of literal Remark L1050 (Part 2): `p1Ideal` is a minimal nonzero-product ideal of
`thm88Part1Alg` having a one-sided orthogonal complement `p1Comp ⊥ p1Ideal`, yet `span {p1E 1}`
is a proper nonzero ideal inside `p1Ideal`, so `p1Ideal` is not a simple ideal. -/
theorem not_isSimpleIdeal_thm88Part1_p1Ideal :
    IsMinimalIdeal ℚ p1Ideal ∧
      NonAssocAlgebra.IsNonZeroMul (idealToSubalgebra p1Ideal_isTwoSided) ∧
      IsOrthogonalComplement p1Comp p1Ideal ∧
      ¬ IsSimpleIdeal ℚ thm88Part1Alg p1Ideal := by
  have hinfo := isMinimalIdempotent_thm88Part1E
  have htid : tidSpan ℚ {p1E 0 + p1E 1} = p1Ideal := hinfo.2.1
  have hmin : IsMinimalIdeal ℚ p1Ideal :=
    htid ▸ ((isMinimalIdempotent_iff _ _).mp hinfo.1).2
  have horth : IsOrthogonalComplement p1Comp p1Ideal := htid ▸ hinfo.2.2.2.2.1
  have hmul : NonAssocAlgebra.IsNonZeroMul (idealToSubalgebra p1Ideal_isTwoSided) := by
    refine ⟨⟨p1E 0, by simp [p1Ideal]⟩, ⟨p1E 0, by simp [p1Ideal]⟩, fun h0 ↦ ?_⟩
    have hz := congrArg (fun x : idealToSubalgebra p1Ideal_isTwoSided ↦ x.1.toFun 0) h0
    simp at hz
  have hnot_simple : ¬ IsSimpleIdeal ℚ thm88Part1Alg p1Ideal := by
    rw [isSimpleIdeal_iff]
    rintro ⟨hid, hS⟩
    let w : idealToSubalgebra hid := ⟨p1E 1, by simp [p1Ideal]⟩
    let J : Submodule ℚ (idealToSubalgebra hid) := Submodule.span ℚ {w}
    have hJ_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ J := by
      refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
      · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        have ha2 : a.1.toFun 2 = 0 := a.2
        have hzero : a * (r • w) = 0 := Subtype.ext <| by
          ext i; fin_cases i <;> simp [w, ha2]
        rw [hzero]; exact J.zero_mem
      · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        have ha2 : a.1.toFun 2 = 0 := a.2
        have hzero : (r • w) * a = 0 := Subtype.ext <| by
          ext i; fin_cases i <;> simp [w, ha2]
        rw [hzero]; exact J.zero_mem
    rcases hS.2 J hJ_id with hbot | htop
    · have hw0 : w = 0 :=
        (Submodule.mem_bot ℚ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton w))
      have hz := congrArg (fun x : idealToSubalgebra hid ↦ x.1.toFun 1) hw0
      simp [w] at hz
    · let u : idealToSubalgebra hid := ⟨p1E 0, by simp [p1Ideal]⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : u ∈ J)
      have hz := congrArg (fun x : idealToSubalgebra hid ↦ x.1.toFun 0) hr
      simp [u, w] at hz
  exact ⟨hmin, hmul, horth, hnot_simple⟩

/-- 3D non-commutative algebra (`e₀² = e₁`, `e₂ e₁ = e₀`, all other products `0`) over any
field `K`, refuting the literal Part 2 of Theorem 88 (when combined with
`SimpleEvolHasIdemp`, which holds for `ℝ` and `ℂ`). -/
@[ext] structure thm88Part2Alg (K : Type*) : Type _ where
  /-- Coordinate function on `Fin 3`. -/
  toFun : Fin 3 → K

instance {K : Type*} [Zero K] : Zero (thm88Part2Alg K) where zero := ⟨0⟩
instance {K : Type*} [Add K] : Add (thm88Part2Alg K) where add x y := ⟨x.toFun + y.toFun⟩
instance {K : Type*} [Neg K] : Neg (thm88Part2Alg K) where neg x := ⟨-x.toFun⟩
instance {K : Type*} [Sub K] : Sub (thm88Part2Alg K) where sub x y := ⟨x.toFun - y.toFun⟩
instance {K : Type*} [Mul K] : SMul K (thm88Part2Alg K) where smul r x := ⟨r • x.toFun⟩

instance {K : Type*} [Ring K] : Mul (thm88Part2Alg K) where
  mul x y := ⟨![x.toFun 2 * y.toFun 1, x.toFun 0 * y.toFun 0, 0]⟩

@[simp] private lemma thm88Part2Alg_zero {K : Type*} [Zero K] (i : Fin 3) :
    (0 : thm88Part2Alg K).toFun i = 0 := rfl
@[simp] private lemma thm88Part2Alg_add {K : Type*} [Add K] (x y : thm88Part2Alg K) (i : Fin 3) :
    (x + y).toFun i = x.toFun i + y.toFun i := rfl
@[simp] private lemma thm88Part2Alg_neg {K : Type*} [Neg K] (x : thm88Part2Alg K) (i : Fin 3) :
    (-x).toFun i = -x.toFun i := rfl
@[simp] private lemma thm88Part2Alg_sub {K : Type*} [Sub K] (x y : thm88Part2Alg K) (i : Fin 3) :
    (x - y).toFun i = x.toFun i - y.toFun i := rfl
@[simp] private lemma thm88Part2Alg_smul {K : Type*} [Mul K] (r : K) (x : thm88Part2Alg K)
    (i : Fin 3) : (r • x).toFun i = r * x.toFun i := rfl
@[simp] private lemma thm88Part2Alg_mul_zero {K : Type*} [Ring K] (x y : thm88Part2Alg K) :
    (x * y).toFun 0 = x.toFun 2 * y.toFun 1 := rfl
@[simp] private lemma thm88Part2Alg_mul_one {K : Type*} [Ring K] (x y : thm88Part2Alg K) :
    (x * y).toFun 1 = x.toFun 0 * y.toFun 0 := rfl
@[simp] private lemma thm88Part2Alg_mul_two {K : Type*} [Ring K] (x y : thm88Part2Alg K) :
    (x * y).toFun 2 = 0 := rfl

instance {K : Type*} [AddCommGroup K] : AddCommGroup (thm88Part2Alg K) where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul := nsmulRec
  neg_add_cancel a := by ext i; simp
  zsmul := zsmulRec
  add_comm a b := by ext i; simp [add_comm]
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]

instance {K : Type*} [Ring K] : NonUnitalNonAssocRing (thm88Part2Alg K) where
  left_distrib x y z := by ext i; fin_cases i <;> simp [mul_add]
  right_distrib x y z := by ext i; fin_cases i <;> simp [add_mul]
  zero_mul x := by ext i; fin_cases i <;> simp
  mul_zero x := by ext i; fin_cases i <;> simp

instance {K : Type*} [CommRing K] : Module K (thm88Part2Alg K) where
  one_smul x := by ext i; simp
  mul_smul r s x := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r x y := by ext i; simp [mul_add]
  add_smul r s x := by ext i; simp [add_mul]
  zero_smul x := by ext i; simp

instance {K : Type*} [CommRing K] : IsScalarTower K (thm88Part2Alg K) (thm88Part2Alg K) where
  smul_assoc r x y := by ext i; fin_cases i <;> simp <;> ring

instance {K : Type*} [CommRing K] : SMulCommClass K (thm88Part2Alg K) (thm88Part2Alg K) where
  smul_comm r x y := by ext i; fin_cases i <;> simp <;> ring

instance {K : Type*} [Field K] : FiniteDimensional K (thm88Part2Alg K) :=
  let e : thm88Part2Alg K ≃ₗ[K] (Fin 3 → K) :=
    { toFun := thm88Part2Alg.toFun
      invFun := thm88Part2Alg.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  e.symm.finiteDimensional

/-- Basis element `e_k` (`k : Fin 3`) of `thm88Part2Alg K`. -/
def p2E {K : Type*} [Zero K] [One K] (k : Fin 3) : thm88Part2Alg K := ⟨Pi.single k 1⟩

@[simp] lemma p2E_apply {K : Type*} [Zero K] [One K] (k i : Fin 3) :
    (p2E (K := K) k).toFun i = if i = k then 1 else 0 := by
  simp only [p2E, Pi.single_apply, eq_comm]

private def p2Ideal (K : Type*) [CommRing K] : Submodule K (thm88Part2Alg K) where
  carrier := {x | x.toFun 2 = 0}
  add_mem' {a b} ha hb := by
    change (a + b).toFun 2 = 0
    simp [show a.toFun 2 = 0 from ha, show b.toFun 2 = 0 from hb]
  zero_mem' := rfl
  smul_mem' r {a} ha := by
    change (r • a).toFun 2 = 0
    simp [show a.toFun 2 = 0 from ha]

private lemma p2Ideal_isTwoSided (K : Type*) [CommRing K] :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K (p2Ideal K) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem thm88Part2_witness (K : Type*) [Field K] :
    let a : thm88Part2Alg K := p2E 0
    a ≠ 0 ∧ IsMinimalIdeal K (tidSpan K {a}) ∧ IsEvolutionIdeal K (tidSpan K {a}) ∧
      elemDim K a = 2 ∧ IsNNatural K (elemDim K a) a ∧
      (∃ f ∈ tidSpan K {a}, a * f ≠ 0) ∧
      ¬ ∃ e : thm88Part2Alg K,
        NonAssocAlgebra.IsNonzeroIdempotent e ∧ tidSpan K {e} = tidSpan K {a} := by
  intro a
  have ha0 : a ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by
    simpa [a] using congrArg (fun x : thm88Part2Alg K ↦ x.toFun 0) h0)
  have hp2_min : IsMinimalIdeal K (p2Ideal K) := by
    refine (isMinimalIdeal_iff _ _).mpr
      ⟨fun hbot ↦ ?_, p2Ideal_isTwoSided K, fun J hJ hJne hJI ↦ le_antisymm hJI ?_⟩
    · have h0 : (p2E (K := K) 0).toFun 0 = 0 := congrArg (fun x : thm88Part2Alg K ↦ x.toFun 0)
        ((Submodule.mem_bot K).mp (hbot ▸ (by simp [p2Ideal] : p2E (K := K) 0 ∈ p2Ideal K)))
      simp at h0
    · have hex : ∃ w ∈ J, w ≠ 0 := by
        by_contra h; push Not at h
        exact hJne (le_bot_iff.mp fun y hy ↦ (Submodule.mem_bot K).mpr (h y hy))
      obtain ⟨w, hwJ, hw0⟩ := hex
      have hw2 : w.toFun 2 = 0 := hJI hwJ
      have he0_J : p2E (K := K) 0 ∈ J := by
        by_cases h1 : w.toFun 1 = 0
        · have hw_0 : w.toFun 0 ≠ 0 := fun h0 ↦ hw0 <| by
            ext i; fin_cases i <;> assumption
          have h1_J : p2E (K := K) 1 ∈ J := by
            have hmul : p2E (K := K) 0 * w = (w.toFun 0 * 1) • p2E (K := K) 1 := by
              ext i; fin_cases i <;> simp
            have hm := hJ.1 (p2E 0) w hwJ
            rw [hmul, mul_one] at hm
            simpa [smul_smul, inv_mul_cancel₀ hw_0] using J.smul_mem (w.toFun 0)⁻¹ hm
          have hmul : p2E (K := K) 2 * p2E (K := K) 1 = p2E (K := K) 0 := by
            ext i; fin_cases i <;> simp
          rw [← hmul]; exact hJ.1 (p2E 2) (p2E 1) h1_J
        · have hmul : p2E (K := K) 2 * w = w.toFun 1 • p2E (K := K) 0 := by
            ext i; fin_cases i <;> simp
          have hm := hJ.1 (p2E 2) w hwJ
          rw [hmul] at hm
          simpa [smul_smul, inv_mul_cancel₀ h1] using J.smul_mem (w.toFun 1)⁻¹ hm
      have he1_J : p2E (K := K) 1 ∈ J := by
        have hmul : p2E (K := K) 0 * p2E (K := K) 0 = p2E (K := K) 1 := by
          ext i; fin_cases i <;> simp
        rw [← hmul]; exact hJ.1 (p2E 0) (p2E 0) he0_J
      intro x hx
      have hx2 : x.toFun 2 = 0 := hx
      have hx_eq : x = x.toFun 0 • p2E 0 + x.toFun 1 • p2E 1 := by
        ext i; fin_cases i <;> simp [hx2]
      rw [hx_eq]
      exact J.add_mem (J.smul_mem _ he0_J) (J.smul_mem _ he1_J)
  have htid : tidSpan K {a} = p2Ideal K :=
    tidSpan_singleton_eq_of_isMinimalIdeal hp2_min (by simp [p2Ideal, a]) ha0
  have hev : IsEvolutionIdeal K (tidSpan K {a}) := by
    rw [htid, isEvolutionIdeal_def]; refine ⟨p2Ideal_isTwoSided K, ?_⟩
    let b : Fin 2 → idealToSubalgebra (p2Ideal_isTwoSided K) :=
      ![⟨p2E 0, by simp [p2Ideal]⟩, ⟨p2E 1, by simp [p2Ideal]⟩]
    have hli : LinearIndependent K b := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hc' := congrArg (fun x : idealToSubalgebra (p2Ideal_isTwoSided K) ↦
        x.1.toFun i.castSucc) hc
      fin_cases i <;> simpa [b] using hc'
    have hsp : ⊤ ≤ Submodule.span K (Set.range b) := by
      rintro ⟨x, hx⟩ _
      have hx2 : x.toFun 2 = 0 := hx
      have hx_eq : (⟨x, hx⟩ : idealToSubalgebra (p2Ideal_isTwoSided K)) =
          x.toFun 0 • b 0 + x.toFun 1 • b 1 := by
        apply Subtype.ext; ext i; fin_cases i <;> simp [b, hx2]
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    rw [isEvolutionSubalgebra_iff]
    refine EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hsp) fun i j hij ↦ ?_
    apply Subtype.ext; rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · ext k; fin_cases k <;> simp [b]
    · ext k; fin_cases k <;> simp [b]
    · exact (hij rfl).elim
  have hdim : elemDim K a = 2 := by
    rw [elemDim_def, htid]
    let eqv : ↥(p2Ideal K) ≃ₗ[K] (K × K) :=
      { toFun := fun x ↦ (x.1.toFun 0, x.1.toFun 1)
        invFun := fun p ↦ ⟨⟨![p.1, p.2, 0]⟩, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          ext i; fin_cases i <;> simp [show x.toFun 2 = 0 from hx]
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    simp [eqv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hnnat : IsNNatural K (elemDim K a) a := by
    let b₀ : Fin 3 → thm88Part2Alg K := fun i ↦ p2E i
    have hli0 : LinearIndependent K b₀ := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hc' := congrArg (fun x : thm88Part2Alg K ↦ x.toFun i) hc
      simp only [Fin.sum_univ_three, thm88Part2Alg_add, thm88Part2Alg_smul, thm88Part2Alg_zero,
        b₀, p2E_apply] at hc'
      fin_cases i <;> simpa using hc'
    have hsp0 : ⊤ ≤ Submodule.span K (Set.range b₀) := by
      intro x _
      have hx_eq : x = x.toFun 0 • b₀ 0 + x.toFun 1 • b₀ 1 + x.toFun 2 • b₀ 2 := by
        ext i; fin_cases i <;> simp [b₀]
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    let bstd : Module.Basis (Fin 3) K (thm88Part2Alg K) := Module.Basis.mk hli0 hsp0
    let eidx : Fin 3 ≃ Set.range bstd := Equiv.ofInjective bstd bstd.injective
    let b : Module.Basis (Set.range bstd) K (thm88Part2Alg K) := bstd.reindex eidx
    let C : Set (Set.range bstd) := eidx '' ({0, 1} : Set (Fin 3))
    let C' : Set (Set.range bstd) := eidx '' ({2} : Set (Fin 3))
    refine ⟨Set.range bstd, b, C, C', ⟨eidx 0, 0, by simp, rfl⟩, ⟨eidx 2, 2, rfl, rfl⟩,
      ?_, ?_, ?_, ?_, ?_, ⟨eidx 0, ⟨0, by simp, rfl⟩, ?_⟩, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
      rcases eidx.injective hij with rfl
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> simp at hj
    · ext x; constructor
      · intro _; exact Set.mem_univ _
      · intro _
        obtain ⟨i, rfl⟩ := eidx.surjective x
        fin_cases i
        · exact Or.inl ⟨0, by simp, rfl⟩
        · exact Or.inl ⟨1, by simp, rfl⟩
        · exact Or.inr ⟨2, by simp, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, bstd, Module.Basis.mk_apply,
        b₀]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> ext k <;> fin_cases k <;> simp
    · exact (Set.toFinite _).image _
    · rw [hdim, Set.ncard_image_of_injective _ eidx.injective]
      have hpair : ({(0 : Fin 3), 1} : Set (Fin 3)).ncard = 2 := by
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
      exact hpair
    · simp [b, bstd, b₀, a]
    · rw [htid]; refine le_antisymm ?_ ?_
      · intro x hx
        have hx2 : x.toFun 2 = 0 := hx
        have hx_eq : x = x.toFun 0 • b (eidx 0) + x.toFun 1 • b (eidx 1) := by
          ext i; fin_cases i <;> simp [b, bstd, b₀, hx2]
        rw [hx_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨eidx 0, ⟨0, by simp, rfl⟩, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨eidx 1, ⟨1, by simp, rfl⟩, rfl⟩))
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, bstd,
          Module.Basis.mk_apply, b₀]
        rcases hi with rfl | rfl <;> simp [p2Ideal]
  have hprod : a * a ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by
    simpa [a] using congrArg (fun x : thm88Part2Alg K ↦ x.toFun 1) h0)
  have hnoid : ¬ ∃ e : thm88Part2Alg K,
      NonAssocAlgebra.IsNonzeroIdempotent e ∧ tidSpan K {e} = tidSpan K {a} := by
    rintro ⟨e, ⟨hene, hesq⟩, he_tid⟩
    have he_mem : e ∈ p2Ideal K :=
      htid ▸ he_tid ▸ mem_tidSpan_of_mem (Set.mem_singleton e)
    have he2 : e.toFun 2 = 0 := he_mem
    have he0 : e.toFun 0 = 0 := by
      have h := congrArg (fun x : thm88Part2Alg K ↦ x.toFun 0) hesq
      simpa [he2] using h.symm
    have he1 : e.toFun 1 = 0 := by
      have h := congrArg (fun x : thm88Part2Alg K ↦ x.toFun 1) hesq
      simpa [he0] using h.symm
    exact hene (by ext i; fin_cases i <;> assumption)
  exact ⟨ha0, htid ▸ hp2_min, hev, hdim, hnnat,
    ⟨a, mem_tidSpan_of_mem (Set.mem_singleton a), hprod⟩, hnoid⟩

end Thm88Counterexamples

section Thm88Repaired

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma finsupp_finset_sum_apply {ι : Type*}
    (s : Finset ι) (u : ι → (ι →₀ K)) (c : ι) :
    (∑ x ∈ s, u x) c = ∑ x ∈ s, u x c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private lemma basis_replace_single {ι : Type*} [DecidableEq ι] (b : Module.Basis ι K A)
    {c : ι} {e : A} (he : b.repr e c ≠ 0) :
    LinearIndependent K (fun i : ι ↦ if i = c then e else b i) ∧
      ⊤ ≤ Submodule.span K (Set.range fun i : ι ↦ if i = c then e else b i) := by
  let f : ι → A := fun i ↦ if i = c then e else b i
  have hli : LinearIndependent K f := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    by_cases hc : c ∈ s
    · have hcoeff_c : g c = 0 := by
        have hrep := congrArg (fun x ↦ b.repr x c) hg
        rw [map_sum, finsupp_finset_sum_apply] at hrep
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_zero,
          Finsupp.zero_apply] at hrep
        rw [Finset.sum_eq_single c] at hrep
        · simp only [f, ↓reduceIte] at hrep
          exact (mul_eq_zero.mp hrep).resolve_right he
        · intro j _ hjc
          simp only [f, ite_eq_right hjc, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hjc), mul_zero]
        · intro hnc; exact (hnc hc).elim
      have hg_b : ∑ j ∈ s, g j • b j = 0 := by
        rw [← hg]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjc : j = c
        · subst hjc; simp [hcoeff_c]
        · simp [f, ite_eq_right hjc]
      exact linearIndependent_iff'.mp b.linearIndependent s g hg_b i hi
    · have hg_b : ∑ j ∈ s, g j • b j = 0 := by
        rw [← hg]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjc : j ≠ c := fun h ↦ hc (h ▸ hj)
        simp only [f, ite_eq_right hjc]
      exact linearIndependent_iff'.mp b.linearIndependent s g hg_b i hi
  have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hic : i = c
    · subst hic
      have hdecomp : e = b.repr e i • b i +
          ∑ j ∈ (b.repr e).support.erase i, b.repr e j • b j := by
        have hsum := b.linearCombination_repr e
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
        have hisupp : i ∈ (b.repr e).support := Finsupp.mem_support_iff.mpr he
        rw [← Finset.add_sum_erase _ _ hisupp] at hsum
        exact hsum.symm
      have he_mem : e ∈ Submodule.span K (Set.range f) :=
        Submodule.subset_span ⟨i, by simp [f]⟩
      have htail_mem : ∑ j ∈ (b.repr e).support.erase i, b.repr e j • b j ∈
          Submodule.span K (Set.range f) := by
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        exact Submodule.subset_span ⟨j, by simp [f, ite_eq_right hji]⟩
      have hlead : b.repr e i • b i ∈ Submodule.span K (Set.range f) := by
        have hsub : e - ∑ j ∈ (b.repr e).support.erase i, b.repr e j • b j =
            b.repr e i • b i := sub_eq_iff_eq_add.mpr hdecomp
        rw [← hsub]
        exact Submodule.sub_mem _ he_mem htail_mem
      have hinv := (Submodule.span K (Set.range f)).smul_mem (b.repr e i)⁻¹ hlead
      rwa [smul_smul, inv_mul_cancel₀ he, one_smul] at hinv
    · exact Submodule.subset_span ⟨i, by simp [f, ite_eq_right hic]⟩
  exact ⟨hli, hsp⟩

private noncomputable def basisSumCompl {I E : Submodule K A} (hcompl : IsCompl I E)
    {ι κ : Type*} (bI : Module.Basis ι K I) (bE : Module.Basis κ K E) :
    Module.Basis (ι ⊕ κ) K A :=
  let eqv : (↥I × ↥E) ≃ₗ[K] A :=
    LinearEquiv.ofBijective (I.subtype.coprod E.subtype)
      ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun ⟨x, y⟩ hxy ↦ by
          rw [LinearMap.mem_ker, LinearMap.coprod_apply, Submodule.coe_subtype,
            Submodule.coe_subtype] at hxy
          have hx0 : (x : A) = 0 := (Submodule.mem_bot K).mp (hcompl.disjoint.eq_bot ▸
            ⟨x.2, show (x : A) ∈ E by
              rw [show (x : A) = -(y : A) from eq_neg_of_add_eq_zero_left hxy]
              exact E.neg_mem y.2⟩)
          have hy0 : (y : A) = 0 := by
            rw [hx0, zero_add] at hxy; exact hxy
          exact Prod.ext (Subtype.ext hx0) (Subtype.ext hy0)),
       LinearMap.range_eq_top.mp (by
          rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
          exact hcompl.codisjoint.eq_top)⟩
  (bI.prod bE).map eqv

omit [IsScalarTower K A A] [SMulCommClass K A A] in
@[simp] private lemma basisSumCompl_inl {I E : Submodule K A} (hcompl : IsCompl I E)
    {ι κ : Type*} (bI : Module.Basis ι K I) (bE : Module.Basis κ K E) (i : ι) :
    basisSumCompl hcompl bI bE (Sum.inl i) = (bI i : A) := by
  rw [basisSumCompl, Module.Basis.map_apply, Module.Basis.prod_apply]
  exact add_zero (bI i : A)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
@[simp] private lemma basisSumCompl_inr {I E : Submodule K A} (hcompl : IsCompl I E)
    {ι κ : Type*} (bI : Module.Basis ι K I) (bE : Module.Basis κ K E) (j : κ) :
    basisSumCompl hcompl bI bE (Sum.inr j) = (bE j : A) := by
  rw [basisSumCompl, Module.Basis.map_apply, Module.Basis.prod_apply]
  exact zero_add (bE j : A)

omit [IsScalarTower K A A] in
/-- Repaired Theorem 88 (Part 1, generalized beyond scalar idempotents at line 1122): if
`e : A` generates a finite-dimensional evolution ideal `I = tidSpan K {e}` with natural basis
`b`, `c` is the unique basis index with `(b c : A) * e ≠ 0`, and `E` is a nonzero complement of
`I` satisfying `I ⊥ E`, then `e` is `elemDim K e`-natural. -/
theorem isNNatural_of_orth [FiniteDimensional K A] {e : A}
    (hev : IsEvolutionIdeal K (tidSpan K {e}))
    {ι : Type*} [Finite ι]
    (b : Module.Basis ι K (idealToSubalgebra hev.toIsTwoSidedIdealSubmodule))
    (hb : EvolutionAlgebra.IsNaturalBasis b) {c : ι}
    (hbe0 : ∀ j : ι, j ≠ c → (b j : A) * e = 0) (hce : (b c : A) * e ≠ 0)
    {E : Submodule K A} (hEne : E ≠ ⊥) (horthI : SubmoduleOrth (tidSpan K {e}) E)
    (hcompl : IsCompl (tidSpan K {e}) E) :
    IsNNatural K (elemDim K e) e := by
  classical
  have := Fintype.ofFinite ι
  let I : NonUnitalSubalgebra K A := idealToSubalgebra hev.toIsTwoSidedIdealSubmodule
  have he_mem : e ∈ I := mem_tidSpan_of_mem (Set.mem_singleton e)
  let eI : I := ⟨e, he_mem⟩
  have hrep_ne : b.repr eI c ≠ 0 := by
    intro hrep0
    apply hce
    have he_decomp : eI = ∑ j : ι, b.repr eI j • b j := (b.sum_repr eI).symm
    have hval : (eI : A) = ∑ j : ι, b.repr eI j • (b j : A) := by
      have hmap := congrArg I.toSubmodule.subtype he_decomp
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using hmap
    have hmul : (b c : A) * e = ∑ j : ι, b.repr eI j • ((b c : A) * (b j : A)) := by
      conv_lhs => arg 2; change (eI : A); rw [hval]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_smul_comm _ _ _
    rw [hmul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjc : j = c
    · subst hjc; rw [hrep0, zero_smul]
    · have h0 : b c * b j = 0 := hb c j (Ne.symm hjc)
      rw [show (b c : A) * (b j : A) = ((b c * b j : I) : A) from rfl, h0,
        ZeroMemClass.coe_zero, smul_zero]
  obtain ⟨hli_rep, hsp_rep⟩ := basis_replace_single b hrep_ne
  let b' : Module.Basis ι K I := Module.Basis.mk hli_rep hsp_rep
  have hb'_c : (b' c : A) = e := by simp [b', eI]
  let eqvI : ↥I ≃ₗ[K] ↥(tidSpan K {e}) := I.toSubmoduleEquiv
  let bI : Module.Basis ι K (tidSpan K {e}) := b'.map eqvI
  have hbI_val : ∀ i : ι, (bI i : A) = (b' i : A) := fun _ ↦ rfl
  let bE := Module.Basis.ofVectorSpace K E
  obtain ⟨bSum, hbSum_inl, hbSum_inr⟩ :
      ∃ bSum : Module.Basis (ι ⊕ Module.Basis.ofVectorSpaceIndex K E) K A,
        (∀ i : ι, bSum (Sum.inl i) = (bI i : A)) ∧
        (∀ j : Module.Basis.ofVectorSpaceIndex K E, bSum (Sum.inr j) = (bE j : A)) :=
    ⟨basisSumCompl hcompl bI bE, basisSumCompl_inl hcompl bI bE, basisSumCompl_inr hcompl bI bE⟩
  let s : Set A := Set.range bSum
  let eqvS : (ι ⊕ Module.Basis.ofVectorSpaceIndex K E) ≃ s := Equiv.ofInjective bSum bSum.injective
  let bNat : Module.Basis s K A := bSum.reindex eqvS
  let C : Set s := eqvS '' Set.range Sum.inl
  let C' : Set s := eqvS '' Set.range Sum.inr
  have hC_ne : C.Nonempty := ⟨eqvS (Sum.inl c), ⟨Sum.inl c, ⟨c, rfl⟩, rfl⟩⟩
  have hC'_ne : C'.Nonempty := by
    obtain ⟨v, hvE, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEne
    have hnonempty : Nonempty (Module.Basis.ofVectorSpaceIndex K E) := by
      by_contra hempty
      have : IsEmpty (Module.Basis.ofVectorSpaceIndex K E) := not_nonempty_iff.mp hempty
      have hv_eq : (⟨v, hvE⟩ : E) = 0 :=
        bE.repr.injective (Finsupp.ext fun m ↦ isEmptyElim m)
      exact hv0 (congrArg Subtype.val hv_eq)
    obtain ⟨m⟩ := hnonempty
    exact ⟨eqvS (Sum.inr m), ⟨Sum.inr m, ⟨m, rfl⟩, rfl⟩⟩
  have hdisj : Disjoint C C' := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ ⟨_, ⟨j, rfl⟩, hij⟩
    have hij' : bSum (Sum.inl i) = bSum (Sum.inr j) := congrArg Subtype.val hij.symm
    exact Sum.inl_ne_inr (bSum.injective hij')
  have hunion : C ∪ C' = Set.univ := by
    ext x; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := eqvS.surjective x
    rcases u with i | j
    · exact Or.inl ⟨Sum.inl i, ⟨i, rfl⟩, rfl⟩
    · exact Or.inr ⟨Sum.inr j, ⟨j, rfl⟩, rfl⟩
  have horth_CC' : ∀ x ∈ C, ∀ y ∈ C', bNat x * bNat y = 0 := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩
    simp only [bNat, Module.Basis.reindex_apply, Equiv.symm_apply_apply, hbSum_inl, hbSum_inr]
    exact (submoduleOrth_iff _ _).mp horthI (bI i) (bI i).2 (bE j) (bE j).2
  have hC_fin : C.Finite := (Set.finite_range Sum.inl).image eqvS
  have hncard : C.ncard = elemDim K e := by
    rw [Set.ncard_image_of_injective _ eqvS.injective,
      Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
      elemDim_def, Module.finrank_eq_card_basis bI]
  have he_in_C : ∃ i₀ ∈ C, bNat i₀ = e :=
    ⟨eqvS (Sum.inl c), ⟨Sum.inl c, ⟨c, rfl⟩, rfl⟩, by
      simp only [bNat, Module.Basis.reindex_apply, Equiv.symm_apply_apply, hbSum_inl, hbI_val,
        hb'_c]⟩
  have hspan_C : tidSpan K {e} = Submodule.span K (bNat '' C) := by
    have hrange : bNat '' C = Set.range (fun i : ι ↦ (bI i : A)) := by
      ext y; constructor
      · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
        exact ⟨i, by simp only [bNat, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          hbSum_inl]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨eqvS (Sum.inl i), ⟨Sum.inl i, ⟨i, rfl⟩, rfl⟩,
          by simp only [bNat, Module.Basis.reindex_apply, Equiv.symm_apply_apply, hbSum_inl]⟩
    rw [hrange]
    refine le_antisymm ?_ (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bI i).2))
    intro x hx
    have hdecomp : (⟨x, hx⟩ : tidSpan K {e}) = ∑ i : ι, bI.repr ⟨x, hx⟩ i • bI i :=
      (bI.sum_repr ⟨x, hx⟩).symm
    have hval : x = ∑ i : ι, bI.repr ⟨x, hx⟩ i • (bI i : A) := by
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using
        congrArg (tidSpan K {e}).subtype hdecomp
    rw [hval]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨s, bNat, C, C', hC_ne, hC'_ne, hdisj, hunion, horth_CC', hC_fin, hncard, he_in_C, hspan_C⟩

/-- Repaired Theorem 88 (Part 1, natural idempotent conclusion): under two-sided
orthogonality `tidSpan K {e} ⊥ E` and `E ⊥ tidSpan K {e}`, if `e * e = e` and `E` has a natural
basis `bE`, then `e` is a natural idempotent (without needing `E ≠ ⊥`). -/
theorem isNaturalIdempotent_of_twoSidedOrth_naturalBasis {e : A} (hesq : e * e = e)
    (hev : IsEvolutionIdeal K (tidSpan K {e}))
    {ι : Type*} [Finite ι]
    (b : Module.Basis ι K (idealToSubalgebra hev.toIsTwoSidedIdealSubmodule))
    (hb : EvolutionAlgebra.IsNaturalBasis b) {c : ι}
    (hbe0 : ∀ j : ι, j ≠ c → (b j : A) * e = 0) (hce : (b c : A) * e ≠ 0)
    {E : Submodule K A} (horthI : SubmoduleOrth (tidSpan K {e}) E)
    (horthE : SubmoduleOrth E (tidSpan K {e})) (hcompl : IsCompl (tidSpan K {e}) E)
    {κ : Type*} (bE : Module.Basis κ K E)
    (hbE : ∀ m n : κ, m ≠ n → (bE m : A) * (bE n : A) = 0) :
    IsNaturalIdempotent K e := by
  classical
  have := Fintype.ofFinite ι
  let I : NonUnitalSubalgebra K A := idealToSubalgebra hev.toIsTwoSidedIdealSubmodule
  have he_mem : e ∈ I := mem_tidSpan_of_mem (Set.mem_singleton e)
  let eI : I := ⟨e, he_mem⟩
  have hrep_ne : b.repr eI c ≠ 0 := by
    intro hrep0
    apply hce
    have he_decomp : eI = ∑ j : ι, b.repr eI j • b j := (b.sum_repr eI).symm
    have hval : (eI : A) = ∑ j : ι, b.repr eI j • (b j : A) := by
      have hmap := congrArg I.toSubmodule.subtype he_decomp
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using hmap
    have hmul : (b c : A) * e = ∑ j : ι, b.repr eI j • ((b c : A) * (b j : A)) := by
      conv_lhs => arg 2; change (eI : A); rw [hval]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_smul_comm _ _ _
    rw [hmul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjc : j = c
    · subst hjc; rw [hrep0, zero_smul]
    · have h0 : b c * b j = 0 := hb c j (Ne.symm hjc)
      rw [show (b c : A) * (b j : A) = ((b c * b j : I) : A) from rfl, h0,
        ZeroMemClass.coe_zero, smul_zero]
  obtain ⟨hli_rep, hsp_rep⟩ := basis_replace_single b hrep_ne
  let b' : Module.Basis ι K I := Module.Basis.mk hli_rep hsp_rep
  have hb'_c : (b' c : A) = e := by simp [b', eI]
  let bI : Module.Basis ι K (tidSpan K {e}) := b'.map I.toSubmoduleEquiv
  let bSum : Module.Basis (ι ⊕ κ) K A := basisSumCompl hcompl bI bE
  have hbSum_nat : EvolutionAlgebra.IsNaturalBasis bSum := by
    intro u v huv
    rcases u with i | m <;> rcases v with j | n
    · rw [basisSumCompl_inl, basisSumCompl_inl]
      have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inl h)
      by_cases hic : i = c
      · subst hic
        have hjc : j ≠ i := Ne.symm hij
        have hje : (b j : A) * e = 0 := hbe0 j hjc
        have hb'_j : (b' j : A) = (b j : A) := by simp [b', ite_eq_right hjc]
        change (b' i : A) * (b' j : A) = 0
        rw [hb'_c, hb'_j]
        have hcomm_I : (b j : I) * eI = eI * (b j : I) := hb.comm (b j) eI
        have hcomm_A : (b j : A) * e = e * (b j : A) := congrArg Subtype.val hcomm_I
        rw [← hcomm_A, hje]
      · by_cases hjc : j = c
        · subst hjc
          have hb'_i : (b' i : A) = (b i : A) := by simp [b', ite_eq_right hic]
          change (b' i : A) * (b' j : A) = 0
          rw [hb'_i, hb'_c]
          exact hbe0 i hic
        · have hb'_i : (b' i : A) = (b i : A) := by simp [b', ite_eq_right hic]
          have hb'_j : (b' j : A) = (b j : A) := by simp [b', ite_eq_right hjc]
          change (b' i : A) * (b' j : A) = 0
          rw [hb'_i, hb'_j]
          exact congrArg Subtype.val (hb i j hij)
    · rw [basisSumCompl_inl, basisSumCompl_inr]
      exact (submoduleOrth_iff _ _).mp horthI (bI i) (bI i).2 (bE n) (bE n).2
    · rw [basisSumCompl_inr, basisSumCompl_inl]
      exact (submoduleOrth_iff _ _).mp horthE (bE m) (bE m).2 (bI j) (bI j).2
    · rw [basisSumCompl_inr, basisSumCompl_inr]
      exact hbE m n (fun h ↦ huv (congrArg Sum.inr h))
  refine (isNaturalIdempotent_iff _ _).mpr ⟨hesq, ?_⟩
  have hnat := isNaturalElement_of_basis bSum hbSum_nat (Sum.inl c)
  have hval_c : bSum (Sum.inl c) = e := by rw [basisSumCompl_inl]; exact hb'_c
  rwa [hval_c] at hnat

/-- Repaired Theorem 88 (Part 1 combined): under two-sided orthogonality and `E ≠ ⊥`,
an idempotent `e` satisfying the hypothesis of Part 1 is both `elemDim K e`-natural and a
natural idempotent. -/
theorem isNNatural_and_isNaturalIdempotent_of_twoSidedOrth [FiniteDimensional K A]
    {e : A} (hesq : e * e = e) (hev : IsEvolutionIdeal K (tidSpan K {e}))
    {ι : Type*} [Finite ι]
    (b : Module.Basis ι K (idealToSubalgebra hev.toIsTwoSidedIdealSubmodule))
    (hb : EvolutionAlgebra.IsNaturalBasis b) {c : ι}
    (hbe0 : ∀ j : ι, j ≠ c → (b j : A) * e = 0) (hce : (b c : A) * e ≠ 0)
    {E : Submodule K A} (hEne : E ≠ ⊥) (horthI : SubmoduleOrth (tidSpan K {e}) E)
    (horthE : SubmoduleOrth E (tidSpan K {e})) (hcompl : IsCompl (tidSpan K {e}) E)
    {κ : Type*} (bE : Module.Basis κ K E)
    (hbE : ∀ m n : κ, m ≠ n → (bE m : A) * (bE n : A) = 0) :
    IsNNatural K (elemDim K e) e ∧ IsNaturalIdempotent K e :=
  ⟨isNNatural_of_orth hev b hb hbe0 hce hEne horthI hcompl,
   isNaturalIdempotent_of_twoSidedOrth_naturalBasis hesq hev b hb hbe0 hce horthI horthE hcompl
     bE hbE⟩

/-- Repaired Theorem 88 (Part 2): if `a ≠ 0` generates a finite-dimensional minimal
evolution ideal `I = tidSpan K {a}` with nonzero internal multiplication and a two-sided
orthogonal complement `E`, then `I` is a simple evolution algebra; hence whenever
`SimpleEvolHasIdemp (elemDim K a) K` holds, `I` is generated by a minimal idempotent `e`. -/
theorem exists_isMinimalIdempotent_of_twoSidedOrth_of_simpleEvolHasIdemp [FiniteDimensional K A]
    {a : A} (hmin : IsMinimalIdeal K (tidSpan K {a})) (hev : IsEvolutionIdeal K (tidSpan K {a}))
    (hprod : ∃ f ∈ tidSpan K {a}, a * f ≠ 0 ∨ f * a ≠ 0)
    {E : Submodule K A} (horthE : SubmoduleOrth E (tidSpan K {a}))
    (horthI : SubmoduleOrth (tidSpan K {a}) E) (hcompl : IsCompl (tidSpan K {a}) E)
    (hhas : SimpleEvolHasIdemp (elemDim K a) K) :
    ∃ e : A, IsMinimalIdempotent K e ∧ tidSpan K {e} = tidSpan K {a} := by
  let I := idealToSubalgebra hev.toIsTwoSidedIdealSubmodule
  have hmul : NonAssocAlgebra.IsNonZeroMul I := by
    obtain ⟨f, hf, hne⟩ := hprod
    rcases hne with haf | hfa
    · exact ⟨⟨a, mem_tidSpan_of_mem (Set.mem_singleton a)⟩, ⟨f, hf⟩,
        fun h0 ↦ haf (congrArg Subtype.val h0)⟩
    · exact ⟨⟨f, hf⟩, ⟨a, mem_tidSpan_of_mem (Set.mem_singleton a)⟩,
        fun h0 ↦ hfa (congrArg Subtype.val h0)⟩
  have hsimp : NonAssocAlgebra.IsSimple K I :=
    isSimple_idealToSubalgebra_of_isMinimalIdeal_of_twoSidedOrth
      hmin hev.toIsTwoSidedIdealSubmodule hmul horthE horthI hcompl
  let eqvI : ↥I ≃ₗ[K] ↥(tidSpan K {a}) := I.toSubmoduleEquiv
  have : FiniteDimensional K I := eqvI.symm.finiteDimensional
  obtain ⟨ω, ⟨eAlg⟩⟩ := exists_equiv_ofMatrix_of_isEvolutionAlgebra
    ((isEvolutionSubalgebra_iff _ _).mp hev.isEvolutionSubalgebra)
  have hSω : NonAssocAlgebra.IsSimple K (EvolutionAlgebra.OfMatrix ω) :=
    (NonAssocAlgebra.isSimple_congr eAlg).mp hsimp
  have hfin_eq : Module.finrank K I = elemDim K a := by rw [elemDim_def]; exact eqvI.finrank_eq
  have hhas' : SimpleEvolHasIdemp (Module.finrank K I) K := hfin_eq.symm ▸ hhas
  obtain ⟨u, hu_ne, hu_sq⟩ := (simpleEvolHasIdemp_iff _ _).mp hhas' ω hSω
  let e : A := (eAlg.symm u).1
  have he_mem : e ∈ tidSpan K {a} := (eAlg.symm u).2
  have he_ne : e ≠ 0 := fun h0 ↦ hu_ne <| by
    have : eAlg.symm u = 0 := Subtype.ext h0
    simpa using congrArg eAlg this
  have he_sq : e * e = e := congrArg Subtype.val (map_mul eAlg.symm u u ▸ congrArg eAlg.symm hu_sq)
  have htid_eq : tidSpan K {e} = tidSpan K {a} :=
    tidSpan_singleton_eq_of_isMinimalIdeal hmin he_mem he_ne
  exact ⟨e, (isMinimalIdempotent_iff _ _).mpr ⟨he_sq, htid_eq.symm ▸ hmin⟩, htid_eq⟩

theorem exists_isMinimalIdempotent_of_twoSidedOrth_of_isRealClosed {R B : Type*} [Field R]
    [IsRealClosed R] [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B]
    [SMulCommClass R B B] [FiniteDimensional R B] {a : B}
    (hmin : IsMinimalIdeal R (tidSpan R {a})) (hev : IsEvolutionIdeal R (tidSpan R {a}))
    (hprod : ∃ f ∈ tidSpan R {a}, a * f ≠ 0 ∨ f * a ≠ 0)
    {E : Submodule R B} (horthE : SubmoduleOrth E (tidSpan R {a}))
    (horthI : SubmoduleOrth (tidSpan R {a}) E) (hcompl : IsCompl (tidSpan R {a}) E) :
    ∃ e : B, IsMinimalIdempotent R e ∧ tidSpan R {e} = tidSpan R {a} :=
  exists_isMinimalIdempotent_of_twoSidedOrth_of_simpleEvolHasIdemp hmin hev hprod horthE horthI
    hcompl (simpleEvolHasIdemp_of_isRealClosed _ R)

theorem exists_isMinimalIdempotent_of_twoSidedOrth_of_isAlgClosed {F B : Type*} [Field F]
    [IsAlgClosed F] [NonUnitalNonAssocRing B] [Module F B] [IsScalarTower F B B]
    [SMulCommClass F B B] [FiniteDimensional F B] {a : B}
    (hmin : IsMinimalIdeal F (tidSpan F {a})) (hev : IsEvolutionIdeal F (tidSpan F {a}))
    (hprod : ∃ f ∈ tidSpan F {a}, a * f ≠ 0 ∨ f * a ≠ 0)
    {E : Submodule F B} (horthE : SubmoduleOrth E (tidSpan F {a}))
    (horthI : SubmoduleOrth (tidSpan F {a}) E) (hcompl : IsCompl (tidSpan F {a}) E) :
    ∃ e : B, IsMinimalIdempotent F e ∧ tidSpan F {e} = tidSpan F {a} :=
  exists_isMinimalIdempotent_of_twoSidedOrth_of_simpleEvolHasIdemp hmin hev hprod horthE horthI
    hcompl (simpleEvolHasIdemp_of_isAlgClosed _ F)

theorem exists_isMinimalIdempotent_of_twoSidedOrth_of_isFSEANI [FiniteDimensional K A] {a : A}
    (hmin : IsMinimalIdeal K (tidSpan K {a})) (hev : IsEvolutionIdeal K (tidSpan K {a}))
    (hprod : ∃ f ∈ tidSpan K {a}, a * f ≠ 0 ∨ f * a ≠ 0)
    {E : Submodule K A} (horthE : SubmoduleOrth E (tidSpan K {a}))
    (horthI : SubmoduleOrth (tidSpan K {a}) E) (hcompl : IsCompl (tidSpan K {a}) E)
    (hfseani : IsFSEANI (elemDim K a) K) :
    ∃ e : A, IsMinimalIdempotent K e ∧ tidSpan K {e} = tidSpan K {a} :=
  exists_isMinimalIdempotent_of_twoSidedOrth_of_simpleEvolHasIdemp hmin hev hprod horthE horthI
    hcompl ((simpleEvolHasIdemp_iff _ _).mpr fun ω hS ↦ by
      have hnt : IsNonTrivialZeroAxis (idempPolyOfMatrix ω) := by
        have h := isNonTrivialZeroAxis_of_isSimple hS
          (EvolutionAlgebra.stdBasis ω) (EvolutionAlgebra.isNaturalBasis_stdBasis ω)
        rwa [EvolutionAlgebra.structureMatrix_stdBasis] at h
      exact (isNnidempMatrix_iff_exists_isNonzeroIdempotent ω).mp
        ((isFSEANI_iff _ _).mp hfseani ω hnt))

/-- Joint non-vacuity witness for the repaired Theorem 88 results on
`OfMatrix (diagMatrix (Fin 2) ℚ)` with `e = e₀` and two-sided orthogonal complement
`E = span_ℚ {e₁}`. -/
theorem thm88_diag_fin2_rat_witness :
    let ω := EvolutionAlgebra.diagMatrix (Fin 2) ℚ
    let A := EvolutionAlgebra.OfMatrix ω
    let e₀ : A := EvolutionAlgebra.stdBasis ω 0
    let e₁ : A := EvolutionAlgebra.stdBasis ω 1
    let E : Submodule ℚ A := Submodule.span ℚ {e₁}
    IsMinimalIdempotent ℚ e₀ ∧ IsEvolutionIdeal ℚ (tidSpan ℚ {e₀}) ∧
      (∃ f ∈ tidSpan ℚ {e₀}, e₀ * f ≠ 0 ∨ f * e₀ ≠ 0) ∧
      E ≠ ⊥ ∧ SubmoduleOrth (tidSpan ℚ {e₀}) E ∧ SubmoduleOrth E (tidSpan ℚ {e₀}) ∧
      IsCompl (tidSpan ℚ {e₀}) E ∧ Module.finrank ℚ (tidSpan ℚ {e₀}) = 1 ∧
      SimpleEvolHasIdemp 1 ℚ ∧ IsNNatural ℚ 1 e₀ ∧ IsNaturalIdempotent ℚ e₀ := by
  intro ω A e₀ e₁ E
  have he₀_sq : e₀ * e₀ = e₀ := funext fun j ↦ by
    rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [e₀, ω, EvolutionAlgebra.stdBasis_apply]
  have he₀₁ : e₀ * e₁ = 0 :=
    EvolutionAlgebra.isNaturalBasis_stdBasis ω 0 1 (by decide)
  have he₁₀ : e₁ * e₀ = 0 :=
    EvolutionAlgebra.isNaturalBasis_stdBasis ω 1 0 (by decide)
  have he₀_nat : IsNaturalIdempotent ℚ e₀ :=
    (isNaturalIdempotent_iff ℚ _).mpr
      ⟨he₀_sq, isNaturalElement_of_basis (EvolutionAlgebra.stdBasis ω)
        (EvolutionAlgebra.isNaturalBasis_stdBasis ω) 0⟩
  have hmin_data := isMinimalIdempotent_of_isNaturalIdempotent he₀_nat
  have htid_eq : tidSpan ℚ {e₀} = Submodule.span ℚ {e₀} := hmin_data.2.2.2.1
  have hev : IsEvolutionIdeal ℚ (tidSpan ℚ {e₀}) := by
    have h := (algSpan_eq_span_and_isEvolutionIdeal_of_naturalIdempotents
      (fun _ : Fin 1 ↦ e₀) (fun _ ↦ he₀_nat) (fun i j _ ↦ Subsingleton.elim i j)).2.2.2.1
    simpa [Set.range_const] using h
  have hEne : E ≠ ⊥ := by
    intro hbot
    have hmem : e₁ ∈ (⊥ : Submodule ℚ A) := hbot ▸ Submodule.subset_span (Set.mem_singleton e₁)
    rw [Submodule.mem_bot] at hmem
    have h1 := congrFun hmem 1
    simp [A, e₁, EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.ofMatrix_zero_apply] at h1
  have horthI : SubmoduleOrth (tidSpan ℚ {e₀}) E := by
    rw [submoduleOrth_iff]; intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (htid_eq ▸ hx)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_mul_assoc, mul_smul_comm, he₀₁, smul_zero, smul_zero]
  have horthE : SubmoduleOrth E (tidSpan ℚ {e₀}) := by
    rw [submoduleOrth_iff]; intro y hy x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (htid_eq ▸ hx)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_mul_assoc, mul_smul_comm, he₁₀, smul_zero, smul_zero]
  have hcompl : IsCompl (tidSpan ℚ {e₀}) E := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxI, hxE⟩ := Submodule.mem_inf.mp hx
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (htid_eq ▸ hxI)
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxE
      have ha0 : a = 0 := by
        simpa [A, e₀, e₁, EvolutionAlgebra.stdBasis_apply,
          EvolutionAlgebra.ofMatrix_smul_apply] using congrFun (ha.trans hb.symm) 0
      rw [← ha, ha0, zero_smul]; exact Submodule.zero_mem _
    · rw [eq_top_iff]
      intro x _
      have hx : x = x 0 • e₀ + x 1 • e₁ := funext fun i ↦ by
        fin_cases i <;> simp [A, e₀, e₁, EvolutionAlgebra.stdBasis_apply,
          EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.ofMatrix_smul_apply]
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (htid_eq ▸ Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_singleton _))))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_singleton _))))
  have hnnat : IsNNatural ℚ 1 e₀ := by
    let b := EvolutionAlgebra.stdBasis ω
    refine ⟨Set.range b, b.reindex (Equiv.ofInjective b b.injective),
      {⟨b 0, ⟨0, rfl⟩⟩}, {⟨b 1, ⟨1, rfl⟩⟩}, ⟨⟨b 0, ⟨0, rfl⟩⟩, rfl⟩, ⟨⟨b 1, ⟨1, rfl⟩⟩, rfl⟩, ?_,
      ?_, ?_, Set.finite_singleton _, Set.ncard_singleton _, ⟨⟨b 0, ⟨0, rfl⟩⟩, rfl, ?_⟩, ?_⟩
    · rw [Set.disjoint_singleton]
      intro h; have h1 := congrFun (congrArg Subtype.val h) 0
      simp [b, EvolutionAlgebra.stdBasis_apply] at h1
    · ext ⟨x, i, rfl⟩
      fin_cases i <;> simp [b]
    · intro i hi j hj; rw [Set.mem_singleton_iff] at hi hj; subst hi; subst hj
      simpa [Module.Basis.reindex_apply, b] using he₀₁
    · simp [Module.Basis.reindex_apply, b, e₀]
    · rw [htid_eq]; congr 1; ext x; simp [Module.Basis.reindex_apply, b, e₀]
  refine ⟨hmin_data.1, hev, ⟨e₀, mem_tidSpan_of_mem (Set.mem_singleton _), Or.inl ?_⟩,
    hEne, horthI, horthE, hcompl, hmin_data.2.2.1, simpleEvolHasIdemp_one ℚ, hnnat, he₀_nat⟩
  rw [he₀_sq]; intro hzero; have h1 := congrFun hzero 0
  simp [A, e₀, EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.ofMatrix_zero_apply] at h1

end Thm88Repaired

end BipartiteAndComplements

end Papers.arxiv_2505_01444
