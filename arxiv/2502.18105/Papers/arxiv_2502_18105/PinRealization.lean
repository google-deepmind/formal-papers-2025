module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.SkolemNoetherAndWick
public import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# `Pin(V_f, g)` Realization of `ρ, χ, κ` and Explicit Grading Matrix `Γ`

Formalization of the `Pin(V_f, g)` realization results in Section 3.3 of Gaston Nieuviarts,
*Emergence of Lorentz symmetry from an almost-commutative twisted spectral triple*
(`arXiv:2502.18105v3`), under standard Lean axioms:

1. Ordered Clifford products `orderedBasisProd` and matrix basis products `matrixBasisProd`.
2. General `Pin(V_f, g)` conjugation lemma (`orderedBasisProd_conj_basis`) and explicit
   `Pin(V_f, g)` realization of `ρ`, `χ`, and `κ` (`clifford_pin_realization`, `Prop L1316`).
3. Explicit square and conjugate-transpose formulas (`matrixBasisProd_sq_and_conjTranspose`) and the
   explicit grading matrix `explicitGradingMatrix` (`\label{EqNewG}` / `\label{DefOpGrad}`),
   proving `Γ² = 1`, `Γ† = Γ`, `Γ γ^a = -γ^a Γ`, and `Ψ(χ(x)) = Γ Ψ(x) Γ†`.

## Main declarations

* `Papers.arxiv_2502_18105.orderedBasisProd`
* `Papers.arxiv_2502_18105.matrixBasisProd`
* `Papers.arxiv_2502_18105.orderedBasisProd_eq_basis`
* `Papers.arxiv_2502_18105.orderedBasisProd_conj_basis`
* `Papers.arxiv_2502_18105.clifford_pin_realization`
* `Papers.arxiv_2502_18105.matrixBasisProd_sq_and_conjTranspose`
* `Papers.arxiv_2502_18105.explicitGradingMatrix`
* `Papers.arxiv_2502_18105.explicitGradingMatrix_sq_and_hermitian`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §3.3 (`L1309–1370`, `Prop L1316`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open Complex Matrix
open scoped InnerProductSpace ComplexStarModule Matrix TensorProduct

namespace Papers.arxiv_2502_18105

/-! ### `Pin(V_f, g)` Realization of `ρ, χ, κ` and Explicit `Γ` (`L1309–1370`) -/

section PinRealization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Ordered Clifford product `∏_{a ∈ s} e_a` for a finite subset `s` of basis indices. -/
@[expose] def orderedBasisProd {d : ℕ} {g : LinearMap.BilinForm ℝ V}
    (e : Module.Basis (Fin d) ℝ V) (s : Finset (Fin d)) :
    CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) :=
  ((s.sort (· ≤ ·)).map fun a ↦ realVec (bilinQuadForm g) (e a)).prod

/-- Definitional unfolding of `orderedBasisProd`. -/
theorem orderedBasisProd_def {d : ℕ} {g : LinearMap.BilinForm ℝ V}
    (e : Module.Basis (Fin d) ℝ V) (s : Finset (Fin d)) :
    orderedBasisProd (g := g) e s =
      ((s.sort (· ≤ ·)).map fun a ↦ realVec (bilinQuadForm g) (e a)).prod := rfl

/-- Ordered matrix product `∏_{a ∈ s} γ^a` for a finite subset `s` of generators. -/
@[expose] def matrixBasisProd {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin d → Matrix N N ℂ) (s : Finset (Fin d)) : Matrix N N ℂ :=
  ((s.sort (· ≤ ·)).map γ).prod

/-- Definitional unfolding of `matrixBasisProd`. -/
theorem matrixBasisProd_def {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin d → Matrix N N ℂ) (s : Finset (Fin d)) :
    matrixBasisProd γ s = ((s.sort (· ≤ ·)).map γ).prod := rfl

@[simp] theorem matrixBasisProd_empty {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin d → Matrix N N ℂ) : matrixBasisProd γ ∅ = 1 := by
  simp [matrixBasisProd_def]

@[simp] theorem matrixBasisProd_singleton {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin d → Matrix N N ℂ) (a : Fin d) : matrixBasisProd γ {a} = γ a := by
  simp [matrixBasisProd_def]

private lemma isOrtho_complexVectorBasis {d : ℕ} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) :
    (QuadraticMap.associated ((bilinQuadForm g).baseChange ℂ)).IsOrthoᵢ
      (complexVectorBasis e) := fun i j hij ↦ by
  dsimp [Function.onFun]
  rw [associated_baseChange_complexVectorBasis hg e he,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

theorem orderedBasisProd_eq_basis {d : ℕ} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) (s : Finset (Fin d)) :
    orderedBasisProd (g := g) e s =
      CliffordAlgebra.basis ((bilinQuadForm g).baseChange ℂ) (complexVectorBasis e) s := by
  have hb := isOrtho_complexVectorBasis hg e he
  rw [CliffordAlgebra.basis_eq_prod_map_sort hb, List.map_map, orderedBasisProd_def]
  congr 1
  ext a
  simp [complexVectorBasis_apply, realVec_apply]

theorem isUnit_orderedBasisProd {d : ℕ} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) (s : Finset (Fin d)) :
    IsUnit (orderedBasisProd (g := g) e s) := by
  have hb := isOrtho_complexVectorBasis hg e he
  rw [orderedBasisProd_eq_basis hg e he s]
  refine CliffordAlgebra.isUnit_basis hb s fun i _ ↦ ?_
  rw [complexVectorBasis_apply, QuadraticForm.baseChange_one_tmul, bilinQuadForm_apply, he i i,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hsig.ne_zero i))

/-- General `Pin(V_f, g)` conjugation lemma: for any index subset `s` of an even-dimensional
orthonormal basis, taking `S_set := if Odd s.card then s else sᶜ` gives an invertible product
`w = orderedBasisProd e S_set` whose adjoint action sends `e a` to `+e a` for `a ∈ s` and `-e a`
for `a ∉ s`. -/
theorem orderedBasisProd_conj_basis {m : ℕ} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin (2 * m)) ℝ V) {sig : Fin (2 * m) → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin (2 * m), g (e a) (e b) = if a = b then sig a else 0)
    (s : Finset (Fin (2 * m))) :
    let Sset := if Odd s.card then s else sᶜ
    let w := (isUnit_orderedBasisProd hg e hsig he Sset).unit
    ∀ a : Fin (2 * m),
      (w : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) *
          realVec (bilinQuadForm g) (e a) * (↑(w⁻¹) : _) =
        if a ∈ s then realVec (bilinQuadForm g) (e a) else -realVec (bilinQuadForm g) (e a) := by
  intro Sset w a
  have hb := isOrtho_complexVectorBasis hg e he
  have hw : (w : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
      CliffordAlgebra.basis ((bilinQuadForm g).baseChange ℂ) (complexVectorBasis e) Sset := by
    change orderedBasisProd (g := g) e Sset = _
    exact orderedBasisProd_eq_basis hg e he Sset
  have hea : realVec (bilinQuadForm g) (e a) =
      CliffordAlgebra.ι ((bilinQuadForm g).baseChange ℂ) (complexVectorBasis e a) := by
    rw [complexVectorBasis_apply, realVec_apply]
  have hmul : (w : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) *
      realVec (bilinQuadForm g) (e a) =
      (if a ∈ s then (1 : ℂ) else -1) •
        (realVec (bilinQuadForm g) (e a) * (w : _)) := by
    rw [hw, hea]
    by_cases hsodd : Odd s.card
    · simp only [Sset, hsodd, ↓reduceIte]
      by_cases ha : a ∈ s
      · rw [CliffordAlgebra.basis_mul_ι_of_mem hb ha]
        have heven : Even (s.card - 1) := by
          obtain ⟨k, hk⟩ := hsodd
          have hpos : 1 ≤ s.card := by omega
          exact ⟨k, by omega⟩
        simp [ha, heven.neg_one_pow]
      · rw [CliffordAlgebra.basis_mul_ι_of_notMem hb ha]
        simp [ha, hsodd.neg_one_pow]
    · have hseven : Even s.card := Nat.not_odd_iff_even.mp hsodd
      have hceven : Even (sᶜ).card := by
        rw [Finset.card_compl, Fintype.card_fin]
        obtain ⟨k, hk⟩ := hseven
        exact ⟨m - k, by omega⟩
      simp only [Sset, hsodd, ↓reduceIte]
      by_cases ha : a ∈ s
      · have hanc : a ∉ sᶜ := Finset.notMem_compl.mpr ha
        rw [CliffordAlgebra.basis_mul_ι_of_notMem hb hanc]
        simp [ha, hceven.neg_one_pow]
      · have hac : a ∈ sᶜ := Finset.mem_compl.mpr ha
        rw [CliffordAlgebra.basis_mul_ι_of_mem hb hac]
        have hcodd : Odd ((sᶜ).card - 1) := by
          obtain ⟨k, hk⟩ := hceven
          have hpos : 1 ≤ (sᶜ).card := Finset.card_pos.mpr ⟨a, hac⟩
          exact ⟨k - 1, by omega⟩
        simp [ha, hcodd.neg_one_pow]
  rw [hmul, Algebra.smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  split_ifs <;> simp

/-- Proposition (`L1316`) & `\label{EqNewK}`, `\label{Cexplicite}`: structural automorphisms
`ρ`, `χ`, and `κ` are implemented by conjugation by elements of `Pin(V_f, g)` built from the fixed
orthonormal basis `{e_a}`. -/
theorem clifford_pin_realization {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin (2 * m)) ℝ V)
    {sig : Fin (2 * m) → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin (2 * m), g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) :
    let sRho := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a = 1
    let Srho := if Odd sRho.card then sRho else sRhoᶜ
    let uRho := (isUnit_orderedBasisProd hg e hsig he Srho).unit
    let uChi := (isUnit_orderedBasisProd hg e hsig he Finset.univ).unit
    (∀ x, (uRho : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) * x * (↑(uRho⁻¹) : _) =
        cliffordTwistAlg e hsig he x) ∧
      (∀ x, (uChi : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) * x * (↑(uChi⁻¹) : _) =
        cliffordGradingAlg (bilinQuadForm g) x) ∧
      ((∀ a : Fin (2 * m), ∃ sc : ℝ, (sc = 1 ∨ sc = -1) ∧
          matConj (Ψ (realVec (bilinQuadForm g) (e a))) =
            (sc : ℂ) • Ψ (realVec (bilinQuadForm g) (e a))) →
        let sKappa := Finset.univ.filter fun a : Fin (2 * m) ↦
          matConj (Ψ (realVec (bilinQuadForm g) (e a))) = -Ψ (realVec (bilinQuadForm g) (e a))
        let Skappa := if Odd sKappa.card then sKappa else sKappaᶜ
        let uKappa := (isUnit_orderedBasisProd hg e hsig he Skappa).unit
        ∀ x, (uKappa : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) * x * (↑(uKappa⁻¹) : _) =
          cliffordChargeAlg hg Ψ hconj x) := by
  intro sRho Srho uRho uChi
  have hconjAlg : ∀ (u : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ)
      (Φ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ]
        CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)),
      (∀ a : Fin (2 * m), (u : _) * realVec (bilinQuadForm g) (e a) * (↑(u⁻¹) : _) =
        Φ (realVec (bilinQuadForm g) (e a))) →
      ∀ x, (u : _) * x * (↑(u⁻¹) : _) = Φ x := fun u Φ hbasis x ↦ by
    let conjU : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ]
        CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) :=
      { toFun := fun y ↦ (u : _) * y * (↑(u⁻¹) : _)
        invFun := fun y ↦ (↑(u⁻¹) : _) * y * (u : _)
        left_inv := fun y ↦ by
          calc (↑(u⁻¹) : _) * ((u : _) * y * (↑(u⁻¹) : _)) * (u : _)
              = ((↑(u⁻¹) : _) * (u : _)) * y * ((↑(u⁻¹) : _) * (u : _)) := by
                simp only [mul_assoc]
            _ = y := by rw [Units.inv_mul, one_mul, mul_one]
        right_inv := fun y ↦ by
          calc (u : _) * ((↑(u⁻¹) : _) * y * (u : _)) * (↑(u⁻¹) : _)
              = ((u : _) * (↑(u⁻¹) : _)) * y * ((u : _) * (↑(u⁻¹) : _)) := by
                simp only [mul_assoc]
            _ = y := by rw [Units.mul_inv, one_mul, mul_one]
        map_mul' := fun x y ↦ by
          calc (u : _) * (x * y) * (↑(u⁻¹) : _)
              = (u : _) * (x * 1 * y) * (↑(u⁻¹) : _) := by rw [mul_one]
            _ = (u : _) * (x * ((↑(u⁻¹) : _) * (u : _)) * y) * (↑(u⁻¹) : _) := by
                rw [Units.inv_mul]
            _ = ((u : _) * x * (↑(u⁻¹) : _)) * ((u : _) * y * (↑(u⁻¹) : _)) := by
                simp only [mul_assoc]
        map_add' := fun x y ↦ by rw [mul_add, add_mul]
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            mul_one, Units.mul_inv] }
    exact AlgEquiv.congr_fun (cliffordAlgEquiv_ext_of_basis e hbasis : conjU = Φ) x
  refine ⟨hconjAlg uRho _ fun a ↦ ?_, hconjAlg uChi _ fun a ↦ ?_, ?_⟩
  · have h := orderedBasisProd_conj_basis hg e hsig he sRho a
    dsimp only [Srho, uRho] at h ⊢
    rw [h, cliffordTwistAlg_realVec_basis]
    by_cases ha : sig a = 1
    · simp [sRho, ha]
    · have ha_neg :=
        (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a).resolve_left ha
      simp only [sRho, Finset.mem_filter, Finset.mem_univ, true_and, ha, ↓reduceIte]
      rw [ha_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  · have h := orderedBasisProd_conj_basis hg e hsig he ∅ a
    have h0 : (∅ : Finset (Fin (2 * m))).card = 0 := Finset.card_empty
    have hnot : ¬ Odd (∅ : Finset (Fin (2 * m))).card := by rw [h0]; decide
    have hc : (∅ : Finset (Fin (2 * m)))ᶜ = Finset.univ := Finset.compl_empty
    dsimp only [uChi]
    rw [← hc]
    simpa [hnot] using h
  · intro hbasis sKappa Skappa uKappa
    refine hconjAlg uKappa _ fun a ↦ ?_
    have h := orderedBasisProd_conj_basis hg e hsig he sKappa a
    dsimp only [Skappa, uKappa] at h ⊢
    rw [h, cliffordChargeAlg_realVec]
    obtain ⟨sc, hsc, heq⟩ := hbasis a
    have hvec : vecConjOfRep Ψ hconj (e a) = sc • e a := by
      refine realVec_injective (bilinQuadForm g) (Ψ.injective ?_)
      rw [vecConjOfRep_apply, heq, realVec_smul_eq_complex_smul, map_smul]
    rw [hvec, realVec_smul_eq_complex_smul]
    rcases hsc with rfl | rfl
    · have hne : matConj (Ψ (realVec (bilinQuadForm g) (e a))) ≠
          -Ψ (realVec (bilinQuadForm g) (e a)) := fun hneg ↦ by
        rw [heq, Complex.ofReal_one, one_smul] at hneg
        have h2 : (2 : ℂ) • Ψ (realVec (bilinQuadForm g) (e a)) = 0 := by
          rw [two_smul]; nth_rewrite 2 [hneg]; simp
        have hzero : Ψ (realVec (bilinQuadForm g) (e a)) = 0 :=
          (smul_eq_zero.mp h2).resolve_left (by norm_num)
        have hsq := congrArg (fun M ↦ M * M) hzero
        rw [Matrix.zero_mul, ← map_mul, realVec_sq, he a a,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_smul, map_one] at hsq
        have hne0 := hsig.ne_zero a
        have h00 := congrArg
          (fun M : Matrix N N ℂ ↦ M (Classical.arbitrary N) (Classical.arbitrary N)) hsq
        simp [hne0] at h00
      simp [sKappa, hne]
    · simp [sKappa, heq]

private lemma list_prod_mul_reverse {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin d → Matrix N N ℂ) (sig : Fin d → ℝ)
    (hanticomm : ∀ a b : Fin d, γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) :
    ∀ l : List (Fin d), l.Nodup →
      (l.map γ).prod * (l.reverse.map γ).prod = ((l.map sig).prod : ℂ) • 1 := by
  intro l hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hsq : γ a * γ a = (sig a : ℂ) • 1 := by
      have h := hanticomm a a
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), ← two_smul ℂ, ← smul_smul] at h
      exact smul_right_injective (Matrix N N ℂ) (by norm_num : (2 : ℂ) ≠ 0) h
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc (l.map γ).prod, ih hl.2, Algebra.smul_mul_assoc,
      Matrix.one_mul, Algebra.mul_smul_comm, hsq, smul_smul, List.map_cons, List.prod_cons,
      Complex.ofReal_mul, mul_comm (sig a : ℂ)]

private lemma list_prod_mul_single_notMem {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin d → Matrix N N ℂ) (sig : Fin d → ℝ)
    (hanticomm : ∀ a b : Fin d, γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1)
    {a : Fin d} : ∀ l : List (Fin d), a ∉ l →
      (l.map γ).prod * γ a = ((-1 : ℂ) ^ l.length) • (γ a * (l.map γ).prod) := by
  intro l ha
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.mem_cons, not_or] at ha
    have hba : γ b * γ a = -(γ a * γ b) := by
      have h := hanticomm b a
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm ha.1), zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih ha.2, Algebra.mul_smul_comm,
      ← Matrix.mul_assoc, hba, Matrix.neg_mul, smul_neg, ← neg_one_smul ℂ, smul_smul,
      List.length_cons, pow_succ, mul_comm (-1 : ℂ), Matrix.mul_assoc]

private lemma list_reverse_prod_eq {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin d → Matrix N N ℂ) (sig : Fin d → ℝ)
    (hanticomm : ∀ a b : Fin d, γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) :
    ∀ l : List (Fin d), l.Nodup →
      (l.reverse.map γ).prod =
        ((-1 : ℂ) ^ (l.length * (l.length - 1) / 2)) • (l.map γ).prod := by
  have htri : ∀ m : ℕ, m + m * (m - 1) / 2 = (m + 1) * m / 2 := fun m ↦ by
    cases m with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
        Nat.add_mul_div_left _ _ (by norm_num), Nat.add_comm]
  intro l hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have harev : a ∉ l.reverse := by rw [List.mem_reverse]; exact hl.1
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one,
      list_prod_mul_single_notMem γ sig hanticomm l.reverse harev, ih hl.2,
      Algebra.mul_smul_comm, smul_smul, List.length_reverse, ← pow_add, List.map_cons,
      List.prod_cons, List.length_cons, Nat.add_sub_cancel, htri]

private lemma list_conjTranspose_prod {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin d → Matrix N N ℂ) (sig : Fin d → ℝ)
    (hadj : ∀ a : Fin d, Matrix.conjTranspose (γ a) = (sig a : ℂ) • γ a)
    (l : List (Fin d)) :
    Matrix.conjTranspose ((l.map γ).prod) = ((l.map sig).prod : ℂ) • (l.reverse.map γ).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, ih, hadj a,
      List.reverse_cons, List.map_append, List.map_nil, List.prod_append, List.prod_nil, mul_one]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.ofReal_mul,
      mul_comm (sig a : ℂ)]

/-- Explicit square and conjugate-transpose identities for any ordered basis product
`matrixBasisProd γ s` when `γ a * γ b + γ b * γ a = 2 δ_{ab} sig a • 1` and
`(γ a)† = sig a • γ a`. -/
theorem matrixBasisProd_sq_and_conjTranspose {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin d → Matrix N N ℂ) (sig : Fin d → ℝ)
    (hanticomm : ∀ a b : Fin d, γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1)
    (hadj : ∀ a : Fin d, Matrix.conjTranspose (γ a) = (sig a : ℂ) • γ a)
    (s : Finset (Fin d)) :
    let signFactor : ℂ := (-1 : ℂ) ^ (s.card * (s.card - 1) / 2) * ((∏ a ∈ s, sig a : ℝ) : ℂ)
    matrixBasisProd γ s * matrixBasisProd γ s = signFactor • 1 ∧
      Matrix.conjTranspose (matrixBasisProd γ s) = signFactor • matrixBasisProd γ s := by
  intro signFactor
  let l := s.sort (· ≤ ·)
  have hnodup : l.Nodup := s.sort_nodup (· ≤ ·)
  have hlen : l.length = s.card := s.length_sort (· ≤ ·)
  have hprod : (l.map sig).prod = ∏ a ∈ s, sig a := by
    rw [← List.prod_toFinset sig hnodup, Finset.sort_toFinset]
  have h1 := list_prod_mul_reverse γ sig hanticomm l hnodup
  have h2 := list_reverse_prod_eq γ sig hanticomm l hnodup
  have h3 := list_conjTranspose_prod γ sig hadj l
  rw [h2, Algebra.mul_smul_comm, hlen, hprod] at h1
  rw [h2, smul_smul, hlen, hprod] at h3
  have hsgn_sq : ((-1 : ℂ) ^ (s.card * (s.card - 1) / 2)) *
      ((-1 : ℂ) ^ (s.card * (s.card - 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsq : matrixBasisProd γ s * matrixBasisProd γ s = signFactor • 1 := by
    dsimp only [matrixBasisProd, l] at h1 ⊢
    have hmul := congrArg (fun M : Matrix N N ℂ ↦ ((-1 : ℂ) ^ (s.card * (s.card - 1) / 2)) • M) h1
    rw [smul_smul, hsgn_sq, one_smul, smul_smul] at hmul
    simpa only [signFactor] using hmul
  have hadj_eq : Matrix.conjTranspose (matrixBasisProd γ s) = signFactor • matrixBasisProd γ s := by
    dsimp only [matrixBasisProd, l, signFactor]
    rw [h3, mul_comm ((∏ a ∈ s, sig a : ℝ) : ℂ)]
  exact ⟨hsq, hadj_eq⟩

theorem matrixBasisProd_mem_unitaryGroup {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin d → Matrix N N ℂ) (hunit : ∀ a : Fin d, γ a ∈ Matrix.unitaryGroup N ℂ)
    (s : Finset (Fin d)) : matrixBasisProd γ s ∈ Matrix.unitaryGroup N ℂ := by
  dsimp only [matrixBasisProd]
  refine Submonoid.list_prod_mem (Matrix.unitaryGroup N ℂ) fun M hM ↦ ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hM
  exact hunit a

/-- Explicit grading matrix `\label{EqNewG}` (`L1354`):
`Γ = i^{-m(2m - 1) - n} ∏_{a=1}^{2m} γ_a`. -/
@[expose] def explicitGradingMatrix {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (n : ℕ) (γ : Fin (2 * m) → Matrix N N ℂ) : Matrix N N ℂ :=
  Complex.I ^ (-(m * (2 * m - 1) + n : ℤ)) • matrixBasisProd γ Finset.univ

/-- Definitional unfolding of `explicitGradingMatrix`. -/
theorem explicitGradingMatrix_def {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (n : ℕ) (γ : Fin (2 * m) → Matrix N N ℂ) :
    explicitGradingMatrix n γ =
      Complex.I ^ (-(m * (2 * m - 1) + n : ℤ)) • matrixBasisProd γ Finset.univ := rfl

private lemma zpow_I_sq (k : ℤ) : (Complex.I ^ k) * (Complex.I ^ k) = (-1 : ℂ) ^ k := by
  rw [← zpow_add₀ Complex.I_ne_zero, ← two_mul, _root_.zpow_mul, zpow_two, Complex.I_mul_I]

private lemma star_zpow_I (k : ℤ) : star (Complex.I ^ k) = (-1 : ℂ) ^ k * Complex.I ^ k := by
  rw [Complex.star_def, map_zpow₀, Complex.conj_I, neg_eq_neg_one_mul,
    mul_zpow, mul_comm]

private lemma neg_one_zpow_nat (k : ℕ) : (-1 : ℂ) ^ (k : ℤ) = (-1 : ℂ) ^ k := by
  simp

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul, zpow_two]
    norm_num
  rw [_root_.zpow_neg]
  exact inv_eq_of_mul_eq_one_right hsq

/-- For every signature `(n, 2m - n)` (`n = #{a | sig a = 1}`), the explicit grading operator
`\label{EqNewG}` satisfies BOTH `Γ² = 1` and `Γ† = Γ` (`L1354`),
anticommutes with every `γ a`, and implements `χ` on `Cl(V, g)`. -/
theorem explicitGradingMatrix_sq_and_hermitian {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin (2 * m)) ℝ V) {sig : Fin (2 * m) → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin (2 * m), g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) :
    let γ := fun a : Fin (2 * m) ↦ Ψ (realVec (bilinQuadForm g) (e a))
    let n := (Finset.univ.filter fun a : Fin (2 * m) ↦ sig a = 1).card
    let Γ := explicitGradingMatrix n γ
    Γ * Γ = 1 ∧ Matrix.conjTranspose Γ = Γ ∧ Γ ∈ Matrix.unitaryGroup N ℂ ∧
      (∀ a : Fin (2 * m), Γ * γ a = -(γ a * Γ)) ∧
      (∀ x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ),
        Ψ (cliffordGradingAlg (bilinQuadForm g) x) = Γ * Ψ x * Matrix.conjTranspose Γ) := by
  intro γ n Γ
  have hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1 := fun a b ↦ by
    have h := congrArg Ψ (realVec_mul_add_mul_realVec hg (e a) (e b))
    rw [map_add, map_mul, map_mul, map_smul, map_one, he a b] at h
    by_cases hab : a = b
    · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hab hne)] at h ⊢
      simpa [γ, hab] using h
    · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne hab)] at h ⊢
      simpa [γ] using h
  obtain ⟨hsq0, hadj0⟩ := matrixBasisProd_sq_and_conjTranspose γ sig hanti hadj Finset.univ
  have hprod_sig : (∏ a : Fin (2 * m), sig a) = (-1 : ℝ) ^ (2 * m - n) := by
    let negS := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a ≠ 1
    let posS := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a = 1
    have hdisj : Disjoint posS negS := Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ h2 h1
    have hunion : posS ∪ negS = Finset.univ := by
      ext a; simp only [Finset.mem_union, posS, negS, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hcard_neg : negS.card = 2 * m - n := by
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin] at hsum
      dsimp only [n, posS] at hsum ⊢
      omega
    rw [← hunion, Finset.prod_union hdisj,
      Finset.prod_eq_one (fun a ha ↦ (Finset.mem_filter.mp ha).2), one_mul,
      Finset.prod_eq_pow_card fun a ha ↦
        (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a).resolve_left
          (Finset.mem_filter.mp ha).2, hcard_neg]
  have hneg_pow : (-1 : ℝ) ^ (2 * m - n) = (-1 : ℝ) ^ n := by
    have hn_le : n ≤ 2 * m :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_fin])
    have hsum : (2 * m - n) + n = 2 * m := Nat.sub_add_cancel hn_le
    have h1 : (-1 : ℝ) ^ (2 * m - n) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (2 * m) := by
      rw [← pow_add, hsum]
    have h2 : (-1 : ℝ) ^ (2 * m) = (1 : ℝ) := by rw [pow_mul]; norm_num
    rw [h2] at h1
    calc (-1 : ℝ) ^ (2 * m - n) = (-1 : ℝ) ^ (2 * m - n) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
      _ = ((-1 : ℝ) ^ (2 * m - n) * (-1 : ℝ) ^ n) * (-1 : ℝ) ^ n := by ring
      _ = (-1 : ℝ) ^ n := by rw [h1, one_mul]
  have hcard_univ : (Finset.univ : Finset (Fin (2 * m))).card *
      ((Finset.univ : Finset (Fin (2 * m))).card - 1) / 2 = m * (2 * m - 1) := by
    rw [Finset.card_fin]
    cases m with
    | zero => simp
    | succ k =>
      have h : (2 * (k + 1)) * (2 * (k + 1) - 1) = 2 * ((k + 1) * (2 * (k + 1) - 1)) := by ring
      rw [h, Nat.mul_div_cancel_left _ (by norm_num)]
  have hsgn_eq : (-1 : ℂ) ^ ((Finset.univ : Finset (Fin (2 * m))).card *
      ((Finset.univ : Finset (Fin (2 * m))).card - 1) / 2) *
      ((∏ a : Fin (2 * m), sig a : ℝ) : ℂ) = (-1 : ℂ) ^ (m * (2 * m - 1) + n) := by
    rw [hcard_univ, hprod_sig, hneg_pow, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      pow_add]
  rw [hsgn_eq] at hsq0 hadj0
  let k : ℤ := ((m * (2 * m - 1) + n : ℕ) : ℤ)
  have hk_exp : -(m * (2 * m - 1) + n : ℤ) = -k := by
    dsimp only [k]
    cases m with
    | zero => simp
    | succ k' =>
      have h1 : 1 ≤ 2 * (k' + 1) := by omega
      push_cast [h1]
      ring
  have hΓ_sq : Γ * Γ = 1 := by
    dsimp only [Γ, explicitGradingMatrix]
    rw [hk_exp, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq0, smul_smul,
      zpow_I_sq (-k), neg_one_zpow_neg k, ← neg_one_zpow_nat (m * (2 * m - 1) + n),
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show k + ((m * (2 * m - 1) + n : ℕ) : ℤ) = 2 * k by ring,
      _root_.zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, _root_.one_zpow, one_smul]
  have hΓ_adj : Matrix.conjTranspose Γ = Γ := by
    dsimp only [Γ, explicitGradingMatrix]
    rw [hk_exp, Matrix.conjTranspose_smul, hadj0, smul_smul, star_zpow_I (-k), neg_one_zpow_neg k,
      ← neg_one_zpow_nat (m * (2 * m - 1) + n)]
    have hcancel : ((-1 : ℂ) ^ k * Complex.I ^ (-k)) *
        (-1 : ℂ) ^ ((m * (2 * m - 1) + n : ℕ) : ℤ) = Complex.I ^ (-k) := by
      have hk : ((m * (2 * m - 1) + n : ℕ) : ℤ) = k := rfl
      rw [hk]
      calc ((-1 : ℂ) ^ k * Complex.I ^ (-k)) * (-1 : ℂ) ^ k
          = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * Complex.I ^ (-k) := by ring
        _ = (-1 : ℂ) ^ (2 * k) * Complex.I ^ (-k) := by
            rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), two_mul]
        _ = Complex.I ^ (-k) := by
            rw [_root_.zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, _root_.one_zpow,
              one_mul]
    rw [hcancel]
  have hΓ_unit : Γ ∈ Matrix.unitaryGroup N ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by rw [Matrix.star_eq_conjTranspose, hΓ_adj, hΓ_sq])
  have hcomm_a : ∀ a : Fin (2 * m), Γ * γ a = -(γ a * Γ) := fun a ↦ by
    dsimp only [Γ, explicitGradingMatrix]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_neg]
    congr 1
    have hb := isOrtho_complexVectorBasis hg e he
    have hcl := CliffordAlgebra.basis_mul_ι_of_mem hb (Finset.mem_univ a)
    have hcl' := congrArg Ψ hcl
    rw [map_mul Ψ, map_smul Ψ, map_mul Ψ, ← orderedBasisProd_eq_basis hg e he] at hcl'
    have hprod_Ψ : Ψ (orderedBasisProd (g := g) e Finset.univ) = matrixBasisProd γ Finset.univ := by
      rw [orderedBasisProd_def, matrixBasisProd_def, map_list_prod, List.map_map]
      rfl
    have hι_Ψ : Ψ (CliffordAlgebra.ι ((bilinQuadForm g).baseChange ℂ) (complexVectorBasis e a)) =
        γ a := by
      rw [complexVectorBasis_apply, ← realVec_apply]
    rw [hprod_Ψ, hι_Ψ, Finset.card_fin] at hcl'
    have hodd : Odd (2 * m - 1) := by
      cases m with
      | zero => exact Fin.elim0 a
      | succ m' => exact ⟨m', by omega⟩
    rw [hcl', hodd.neg_one_pow, neg_one_smul]
  have himpl : ∀ x, Ψ (cliffordGradingAlg (bilinQuadForm g) x) =
      Γ * Ψ x * Matrix.conjTranspose Γ := fun x ↦ by
    let conjΓ : Matrix N N ℂ →ₐ[ℂ] Matrix N N ℂ :=
      { toFun := fun M ↦ Γ * M * Matrix.conjTranspose Γ
        map_one' := by rw [Matrix.mul_one, hΓ_adj, hΓ_sq]
        map_mul' := fun A B ↦ by
          simp only [Matrix.mul_assoc]
          congr 2
          rw [← Matrix.mul_assoc (Matrix.conjTranspose Γ) Γ (B * Matrix.conjTranspose Γ),
            hΓ_adj, hΓ_sq, Matrix.one_mul]
        map_zero' := by simp
        map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            Matrix.mul_one, hΓ_adj, hΓ_sq] }
    have hbasis_eq : ∀ a : Fin (2 * m),
        Ψ (cliffordGradingAlg (bilinQuadForm g) (realVec (bilinQuadForm g) (e a))) =
          conjΓ (γ a) := fun a ↦ by
      change _ = Γ * γ a * Matrix.conjTranspose Γ
      rw [cliffordGradingAlg_realVec, map_neg, hΓ_adj, hcomm_a a, Matrix.neg_mul,
        Matrix.mul_assoc, hΓ_sq, Matrix.mul_one]
    have hΨhom : Ψ.toAlgHom.comp (cliffordGradingAlg (bilinQuadForm g)).toAlgHom =
        conjΓ.comp Ψ.toAlgHom := by
      apply cliffordAlgHom_ext
      intro v
      have hv : v = ∑ a : Fin (2 * m), e.repr v a • e a := (e.sum_repr v).symm
      rw [hv]
      simp only [AlgHom.coe_comp, Function.comp_apply, map_sum, realVec_smul_eq_complex_smul,
        map_smul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact congrArg ((e.repr v a : ℂ) • ·) (hbasis_eq a)
    exact AlgHom.congr_fun hΨhom x
  exact ⟨hΓ_sq, hΓ_adj, hΓ_unit, hcomm_a, himpl⟩

end PinRealization

end Papers.arxiv_2502_18105
