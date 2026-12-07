module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2506_16420.CriticalPointUHF
public import Papers.arxiv_2506_16420.FockSpinSector
public import Papers.arxiv_2506_16420.GrassmannBranchHelpers
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.Inverse

/-!
# CP-UHF Critical-Point Classification, Real-Analytic Branches, Completeness, and Lift

Formalizes Section 4.2 (`CP-UHF`) of Laura Grazioli, Yukuan Hu, and Eric Cancès
(`arXiv:2506.16420v2`, `LR_Kahler_v2.tex` lines 749–769) under
standard Lean axioms: non-interacting (`\eta = 0`) classification into `(Nb.choose Np)^2`
configuration pairs `uhfConfigProjector c`, `O(N_b)` equivariance, coupled Grassmann analytic
implicit-function branches with local uniqueness, reality, RHF symmetry, and Hessian
nondegeneracy, global completeness via compactness, and lift to general real Hermitian `h`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.2
  (`\textbf{CP-UHF}`, lines 749–769).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

/-! ### 1. UHF Configuration Projectors and Non-Interacting (`η = 0`) Classification -/

section NonInteractingClassification

/-- Pair of rank-`Np` diagonal Grassmann projectors `(P_{S_\alpha}, P_{S_\beta})` attached to
an `S_z = 0` configuration `c : SzZeroConfig Np Nb`. -/
def uhfConfigProjector {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    GrassmannProjector Np Nb × GrassmannProjector Np Nb :=
  (subsetProjector c.1, subsetProjector c.2)

theorem uhfConfigProjector_def {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    uhfConfigProjector c = (subsetProjector c.1, subsetProjector c.2) := by rfl

@[simp, grind =] theorem uhfConfigProjector_fst {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    (uhfConfigProjector c).1 = subsetProjector c.1 := by rfl

@[simp, grind =] theorem uhfConfigProjector_snd {Np Nb : ℕ} (c : SzZeroConfig Np Nb) :
    (uhfConfigProjector c).2 = subsetProjector c.2 := by rfl

private theorem subsetProjector_injective {r Nb : ℕ} :
    Function.Injective (@subsetProjector r Nb) := fun S₁ S₂ h ↦ by
  ext p; have hpp := congrFun (congrFun (congrArg Subtype.val h) p) p
  simp only [coe_subsetProjector, Matrix.diagonal_apply, ↓reduceIte] at hpp
  by_cases h₁ : p ∈ S₁.1 <;> by_cases h₂ : p ∈ S₂.1 <;> simp_all

theorem uhfConfigProjector_injective {Np Nb : ℕ} :
    Function.Injective (@uhfConfigProjector Np Nb) := fun _ _ h ↦
  Prod.ext (subsetProjector_injective (congrArg Prod.fst h))
    (subsetProjector_injective (congrArg Prod.snd h))

theorem diagonal_ofReal_isHermitian {Nb : ℕ} (ε₀ : Fin Nb → ℝ) :
    (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)).IsHermitian := by
  ext p q; by_cases hpq : p = q <;> simp [Matrix.conjTranspose_apply, hpq, eq_comm]

/-- A rank-`r` Grassmann projector commutes with a nondegenerate real diagonal matrix iff it is
one of the diagonal orbital-subset projectors `subsetProjector S`. -/
theorem commutator_diagonal_inj_iff {r Nb : ℕ} {ε₀ : Fin Nb → ℝ}
    (hε : Function.Injective ε₀) (γ : GrassmannProjector r Nb) :
    commutator (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) γ.1 = 0 ↔
      ∃ S : { s : Finset (Fin Nb) // s.card = r }, γ = subsetProjector S := by
  constructor
  · intro hcomm; classical
    have hoff : ∀ p q : Fin Nb, p ≠ q → γ.1 p q = 0 := fun p q hpq ↦ by
      have hc := congrFun (congrFun hcomm p) q
      simp only [commutator_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.zero_apply] at hc
      exact (mul_eq_zero.mp (show ((ε₀ p : ℂ) - (ε₀ q : ℂ)) * γ.1 p q = 0 by
        linear_combination hc)).resolve_left
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne (hε.ne hpq)))
    have hdiag : ∀ p : Fin Nb, γ.1 p p = 0 ∨ γ.1 p p = 1 := fun p ↦ by
      have hm := congrFun (congrFun γ.mul_self p) p
      rw [Matrix.mul_apply, Finset.sum_eq_single p] at hm
      · exact (mul_eq_zero.mp (show γ.1 p p * (γ.1 p p - 1) = 0 by
          rw [mul_sub, mul_one, hm, sub_self])).imp_right sub_eq_zero.mp
      · intro k _ hk; simp [hoff p k hk.symm]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    let s : Finset (Fin Nb) := Finset.univ.filter fun p ↦ γ.1 p p = 1
    have hs : s.card = r := Nat.cast_injective (by
      calc (s.card : ℂ) = ∑ p : Fin Nb, if p ∈ s then (1 : ℂ) else 0 := by simp
        _ = γ.1.trace := Finset.sum_congr rfl fun p _ ↦ by
            rcases hdiag p with hp | hp <;> simp [s, hp]
        _ = (r : ℂ) := γ.trace)
    refine ⟨⟨s, hs⟩, ?_⟩; ext1; rw [coe_subsetProjector]; ext p q
    by_cases hpq : p = q
    · subst hpq; rcases hdiag p with hp | hp <;> simp [s, hp]
    · simp [hpq, hoff p q hpq]
  · rintro ⟨S, rfl⟩
    rw [commutator_def, coe_subsetProjector, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, sub_eq_zero]; congr 1; ext p; exact mul_comm _ _

/-- Non-interacting (`\eta = 0`) UHF critical-point classification into `(Nb.choose Np)^2`
configuration pairs `uhfConfigProjector c`. -/
theorem uhf_critical_zero_iff {Np Nb : ℕ} (V : TwoElectronIntegrals Nb) {ε₀ : Fin Nb → ℝ}
    (hε : Function.Injective ε₀) (p : GrassmannProjector Np Nb × GrassmannProjector Np Nb) :
    (commutator (uhfFockAlpha (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V 0 p.1.1 p.2.1) p.1.1 = 0 ∧
     commutator (uhfFockBeta (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V 0 p.1.1 p.2.1) p.2.1 = 0) ↔
      ∃ c : SzZeroConfig Np Nb, p = uhfConfigProjector c := by
  simp only [uhfFockAlpha_zero, uhfFockBeta_zero, commutator_diagonal_inj_iff hε]
  exact ⟨fun ⟨⟨Sα, h1⟩, ⟨Sβ, h2⟩⟩ ↦ ⟨(Sα, Sβ), Prod.ext h1 h2⟩,
    fun ⟨c, hc⟩ ↦ ⟨⟨c.1, congrArg Prod.fst hc⟩, ⟨c.2, congrArg Prod.snd hc⟩⟩⟩

theorem card_uhf_critical_zero {Np Nb : ℕ} (V : TwoElectronIntegrals Nb) {ε₀ : Fin Nb → ℝ}
    (hε : Function.Injective ε₀) :
    Nat.card { p : GrassmannProjector Np Nb × GrassmannProjector Np Nb //
      commutator (uhfFockAlpha (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V 0 p.1.1 p.2.1) p.1.1 = 0 ∧
      commutator (uhfFockBeta (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V 0 p.1.1 p.2.1) p.2.1 = 0 } =
      (Nb.choose Np) ^ 2 := by
  let f : SzZeroConfig Np Nb → { p : GrassmannProjector Np Nb × GrassmannProjector Np Nb //
      commutator (uhfFockAlpha (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V 0 p.1.1 p.2.1) p.1.1 = 0 ∧
      commutator (uhfFockBeta (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V 0 p.1.1 p.2.1) p.2.1 = 0 } :=
    fun c ↦ ⟨uhfConfigProjector c, (uhf_critical_zero_iff V hε _).mpr ⟨c, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun _ _ h ↦ uhfConfigProjector_injective (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦
      let ⟨c, hc⟩ := (uhf_critical_zero_iff V hε p).mp hp; ⟨c, Subtype.ext hc.symm⟩⟩),
    Nat.card_eq_fintype_card, card_szZeroConfig]

end NonInteractingClassification

/-! ### 2. Off-Diagonal Criticality Reduction and Orthogonal Frame Equivariance -/

section ChartReductionAndOrthogonalEquivariance

private theorem unitary_star_mul_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : U.1ᴴ * (U.1 * M * star U.1) * U.1 = M := by
  have h := Matrix.mem_unitaryGroup_iff'.1 U.2; rw [← Matrix.star_eq_conjTranspose U.1]
  simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_one, ← Matrix.mul_assoc _ U.1 M, h, Matrix.one_mul]

private theorem unitary_mul_conj_self {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : U.1 * (U.1ᴴ * M * U.1) * star U.1 = M := by
  have h := Matrix.mem_unitaryGroup_iff.1 U.2; rw [← Matrix.star_eq_conjTranspose U.1]
  simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_one, ← Matrix.mul_assoc U.1 _ M, h, Matrix.one_mul]

private theorem unitary_conj_mul_conj {Nb : ℕ} (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (A B : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (U.1ᴴ * A * U.1) * (U.1ᴴ * B * U.1) = U.1ᴴ * (A * B) * U.1 := by
  have h : U.1 * U.1ᴴ = 1 :=
    (Matrix.star_eq_conjTranspose U.1) ▸ Matrix.mem_unitaryGroup_iff.1 U.2
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U.1 U.1ᴴ, h, Matrix.one_mul]

private theorem unitary_conj_commutator {Nb : ℕ} (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (A B : Matrix (Fin Nb) (Fin Nb) ℂ) :
    U.1ᴴ * commutator A B * U.1 = commutator (U.1ᴴ * A * U.1) (U.1ᴴ * B * U.1) := by
  rw [commutator_def, commutator_def, Matrix.mul_sub, Matrix.sub_mul,
    unitary_conj_mul_conj, unitary_conj_mul_conj]

private theorem commutator_eq_zero_of_blockOffDiag_eq_zero {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) {H : Matrix (Fin Nb) (Fin Nb) ℂ} (hH : H.IsHermitian)
    (X : Matrix (Fin r) (Fin m) ℂ)
    (hA : ‖(1 : Matrix (Fin r) (Fin r) ℂ) - chartA X‖ < 1 / 4)
    (hB : ‖chartB X‖ < 1 / 4) {γ : GrassmannProjector r Nb}
    (hγ : γ.1 = grassmannChartMat hdim U X) (hoff : blockOffDiag hdim U (commutator H γ.1) = 0) :
    commutator H γ.1 = 0 := by
  let Q : Matrix (Fin Nb) (Fin Nb) ℂ := Complex.I • commutator γ.1 H
  have hQh : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_I,
      conjTranspose_commutator, hH.eq, γ.conjTranspose_eq, commutator_skew H γ.1, smul_neg,
      neg_smul, neg_neg]
  let rot : Matrix (Fin Nb) (Fin Nb) ℂ → Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℂ :=
    fun M ↦ Matrix.reindex (blockSumEquiv hdim).symm (blockSumEquiv hdim).symm (U.1ᴴ * M * U.1)
  let Qrot := rot Q; let Q₁₁ := Qrot.toBlocks₁₁; let Q₂₂ := Qrot.toBlocks₂₂
  have hQ12 : Qrot.toBlocks₁₂ = 0 := by
    ext i a; have h0 := congrFun (congrFun hoff i) a
    have hneg : Q = (-Complex.I) • commutator H γ.1 := by
      dsimp only [Q]; rw [commutator_skew γ.1 H, smul_neg, neg_smul]
    simp only [Qrot, rot, hneg, Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.of_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, blockOffDiag_apply, Matrix.zero_apply] at h0 ⊢; rw [h0, mul_zero]
  have hQ21 : Qrot.toBlocks₂₁ = 0 := by
    have hQrh : Qrot.IsHermitian := by
      dsimp only [Qrot, rot]; rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hQh.eq, Matrix.mul_assoc]
    ext a i; have hc := congrFun (congrFun hQrh.eq (Sum.inr a)) (Sum.inl i)
    have h12 : Qrot (Sum.inl i) (Sum.inr a) = 0 := congrFun (congrFun hQ12 i) a
    change Qrot (Sum.inr a) (Sum.inl i) = 0; rw [← hc, Matrix.conjTranspose_apply, h12, star_zero]
  have hQb : Qrot = Matrix.fromBlocks Q₁₁ 0 0 Q₂₂ := by
    rw [← hQ12, ← hQ21, Matrix.fromBlocks_toBlocks]
  have htr : rot γ.1 * Qrot + Qrot * rot γ.1 = Qrot := by
    have hQt : γ.1 * Q + Q * γ.1 = Q := by
      simp only [Q, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]; congr 1
      simp only [commutator_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc γ.1 γ.1 H, γ.mul_self]; abel
    have hm : ∀ A B, rot (A * B) = rot A * rot B := fun A B ↦ by
      dsimp only [rot]; rw [← unitary_conj_mul_conj U A B, Matrix.reindex_apply,
        Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [← show rot (γ.1 * Q + Q * γ.1) = rot γ.1 * Qrot + Qrot * rot γ.1 by
      rw [← hm, ← hm]; dsimp [rot]; ext a b; simp [Matrix.mul_add, Matrix.add_mul], hQt]
  have hγ_rot : rot γ.1 = Matrix.fromBlocks (chartA X) X Xᴴ (chartB X) := by
    dsimp only [rot]; rw [hγ, grassmannChartMat_def, unitary_star_mul_conj, blockMatrix_def]
    ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hγ_rot, hQb, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add] at htr
  have hsmall : ∀ {k : ℕ} (A M : Matrix (Fin k) (Fin k) ℂ),
      ‖A‖ < 1 / 4 → M = A * M + M * A → M = 0 := fun A M hAn hMeq ↦ norm_eq_zero.mp (by
    have hn : ‖M‖ ≤ 2 * ‖A‖ * ‖M‖ := by
      conv_lhs => rw [hMeq]
      exact ((norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
        (Matrix.frobenius_norm_mul _ _))).trans_eq (by ring)
    nlinarith [norm_nonneg M])
  have hQ11 : Q₁₁ = 0 := hsmall (1 - chartA X) Q₁₁ hA (by
    have h11 : chartA X * Q₁₁ + Q₁₁ * chartA X = Q₁₁ := by
      simpa using congrArg Matrix.toBlocks₁₁ htr
    calc Q₁₁ = (Q₁₁ + Q₁₁) - (chartA X * Q₁₁ + Q₁₁ * chartA X) := by rw [h11]; abel
      _ = (1 - chartA X) * Q₁₁ + Q₁₁ * (1 - chartA X) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel)
  have hQ22 : Q₂₂ = 0 := hsmall (chartB X) Q₂₂ hB
    (by simpa using (congrArg Matrix.toBlocks₂₂ htr).symm)
  have hQ0 : Q = 0 := by
    have hQrot0 : Qrot = 0 := by
      rw [hQb, hQ11, hQ22]; ext a b; rcases a with _ | _ <;> rcases b with _ | _ <;> simp
    have hinner : U.1ᴴ * Q * U.1 = 0 := by
      ext i j; simpa [Qrot, rot, Matrix.reindex_apply, Matrix.submatrix_apply] using
        congrFun (congrFun hQrot0 ((blockSumEquiv hdim).symm i)) ((blockSumEquiv hdim).symm j)
    rw [← unitary_mul_conj_self U Q, hinner, Matrix.mul_zero, Matrix.zero_mul]
  rw [commutator_skew H γ.1, show commutator γ.1 H = 0 by
    simpa [Q, smul_smul, Complex.I_mul_I] using congrArg (fun M ↦ (-Complex.I) • M) hQ0, neg_zero]

/-- Conjugate a rank-`r` Grassmann projector by a unitary matrix: `U \gamma U^*`. -/
def unitaryConjProj {r Nb : ℕ} (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (γ : GrassmannProjector r Nb) : GrassmannProjector r Nb :=
  ⟨U.1 * γ.1 * star U.1, by
    have hU2 := Matrix.mem_unitaryGroup_iff'.1 U.2
    have hstar : (star U.1)ᴴ = U.1 := by rw [← Matrix.star_eq_conjTranspose, star_star]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstar,
        ← Matrix.star_eq_conjTranspose U.1, γ.conjTranspose_eq, Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul,
        ← Matrix.mul_assoc γ.1 γ.1, γ.mul_self]
    · rw [Matrix.trace_mul_comm (U.1 * γ.1) (star U.1), ← Matrix.mul_assoc (star U.1) U.1, hU2,
        Matrix.one_mul, γ.trace]⟩

theorem unitaryConjProj_def {r Nb : ℕ} (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (γ : GrassmannProjector r Nb) : (unitaryConjProj U γ).1 = U.1 * γ.1 * star U.1 := by rfl

@[simp, grind =] theorem coe_unitaryConjProj {r Nb : ℕ} (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (γ : GrassmannProjector r Nb) : (unitaryConjProj U γ).1 = U.1 * γ.1 * star U.1 := by rfl

@[simp] theorem unitaryConjProj_inv_cancel {r Nb : ℕ} (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (γ : GrassmannProjector r Nb) : unitaryConjProj U (unitaryConjProj U⁻¹ γ) = γ := by
  ext1; change U.1 * (star U.1 * γ.1 * star (star U.1)) * star U.1 = γ.1
  rw [star_star]; simpa [← Matrix.star_eq_conjTranspose U.1] using unitary_mul_conj_self U γ.1

@[simp] theorem unitaryConjProj_cancel_inv {r Nb : ℕ} (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (γ : GrassmannProjector r Nb) : unitaryConjProj U⁻¹ (unitaryConjProj U γ) = γ := by
  simpa only [inv_inv] using unitaryConjProj_inv_cancel U⁻¹ γ

theorem unitaryConjProj_injective {r Nb : ℕ} (U : Matrix.unitaryGroup (Fin Nb) ℂ) :
    Function.Injective (@unitaryConjProj r Nb U) := fun _ _ h ↦ by
  simpa using congrArg (unitaryConjProj U⁻¹) h

private theorem coe_unitaryConjProj_inv {r Nb : ℕ} (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (γ : GrassmannProjector r Nb) : (unitaryConjProj U⁻¹ γ).1 = U.1ᴴ * γ.1 * U.1 := by
  rw [coe_unitaryConjProj]; change star U.1 * γ.1 * star (star U.1) = _
  rw [star_star, ← Matrix.star_eq_conjTranspose U.1]

private theorem matConj_orthogonalToUnitary_conj {Nb : ℕ}
    (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    matConj ((orthogonalToUnitary Φ).1 * M * star (orthogonalToUnitary Φ).1) =
      (orthogonalToUnitary Φ).1 * matConj M * star (orthogonalToUnitary Φ).1 := by
  rw [matConj_mul, matConj_mul]; congr 1
  · congr 1; ext i j; simp [matConj_def, coe_orthogonalToUnitary]
  · ext i j; simp [matConj_def, Matrix.star_apply, coe_orthogonalToUnitary]

private theorem sum6_last2 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g) =
      ∑ e, ∑ g, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e g := by
  have p1 : ∀ (h : Fin n → Fin n → Fin n → Fin n → Fin n → ℂ),
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, h a b c d e) = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, h a b c d e := fun _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
      Finset.sum_comm).trans Finset.sum_comm
  exact (p1 fun a b c d e ↦ ∑ g, f a b c d e g).trans
    (Finset.sum_congr rfl fun e _ ↦ p1 fun a b c d g ↦ f a b c d e g)

private theorem conj_ortho_apply {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) (p q : Fin Nb) :
    ((orthogonalToUnitary Φ).1ᴴ * M * (orthogonalToUnitary Φ).1) p q =
      ∑ κ, ∑ l, (Φ.1 κ p : ℂ) * M κ l * Φ.1 l q := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coe_orthogonalToUnitary,
    Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal, Finset.sum_mul]; rw [Finset.sum_comm]

private theorem ortho_conj_apply {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ)
    (N : Matrix (Fin Nb) (Fin Nb) ℂ) (r s : Fin Nb) :
    ((orthogonalToUnitary Φ).1 * N * star (orthogonalToUnitary Φ).1) r s =
      ∑ c, ∑ d, (Φ.1 r c : ℂ) * N c d * Φ.1 s d := by
  simp only [Matrix.mul_apply, Matrix.star_apply, coe_orthogonalToUnitary, Matrix.map_apply,
    RCLike.star_def, Complex.conj_ofReal, Finset.sum_mul]; rw [Finset.sum_comm]

/-- Orthogonal transformation equivariance of the Coulomb operator `J`. -/
theorem coulombMatrix_conj_orthogonal {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ)
    (V : TwoElectronIntegrals Nb) (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    let U := orthogonalToUnitary Φ
    U.1ᴴ * coulombMatrix V M * U.1 = coulombMatrix (V.transform Φ.1) (U.1ᴴ * M * U.1) := by
  intro U; suffices h : ∀ N : Matrix (Fin Nb) (Fin Nb) ℂ,
      U.1ᴴ * coulombMatrix V (U.1 * N * star U.1) * U.1 = coulombMatrix (V.transform Φ.1) N by
    simpa [unitary_mul_conj_self U M] using h (U.1ᴴ * M * U.1)
  intro N; ext p q
  simp only [U, conj_ortho_apply, coulombMatrix_apply, ortho_conj_apply,
    TwoElectronIntegrals.transform_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum6_last2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Orthogonal transformation equivariance of the exchange operator `K`. -/
theorem exchangeMatrix_conj_orthogonal {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ)
    (V : TwoElectronIntegrals Nb) (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    let U := orthogonalToUnitary Φ
    U.1ᴴ * exchangeMatrix V M * U.1 = exchangeMatrix (V.transform Φ.1) (U.1ᴴ * M * U.1) := by
  intro U; suffices h : ∀ N : Matrix (Fin Nb) (Fin Nb) ℂ,
      U.1ᴴ * exchangeMatrix V (U.1 * N * star U.1) * U.1 = exchangeMatrix (V.transform Φ.1) N by
    simpa [unitary_mul_conj_self U M] using h (U.1ᴴ * M * U.1)
  intro N; ext p q
  simp only [U, conj_ortho_apply, exchangeMatrix_apply, ortho_conj_apply,
    TwoElectronIntegrals.transform_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum6_last2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- Orthogonal transformation equivariance of `uhfFockAlpha`. -/
theorem uhfFockAlpha_conj_orthogonal {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    let U := orthogonalToUnitary Φ
    U.1ᴴ * uhfFockAlpha h V η γα γβ * U.1 =
      uhfFockAlpha (U.1ᴴ * h * U.1) (V.transform Φ.1) η
        (U.1ᴴ * γα * U.1) (U.1ᴴ * γβ * U.1) := by
  intro U; simp only [uhfFockAlpha_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [coulombMatrix_conj_orthogonal Φ V (γα + γβ), exchangeMatrix_conj_orthogonal Φ V γα,
    Matrix.mul_add, Matrix.add_mul]

/-- Orthogonal transformation equivariance of `uhfFockBeta`. -/
theorem uhfFockBeta_conj_orthogonal {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    let U := orthogonalToUnitary Φ
    U.1ᴴ * uhfFockBeta h V η γα γβ * U.1 =
      uhfFockBeta (U.1ᴴ * h * U.1) (V.transform Φ.1) η
        (U.1ᴴ * γα * U.1) (U.1ᴴ * γβ * U.1) := by
  intro U; rw [← uhfFockAlpha_swap, ← uhfFockAlpha_swap (U.1ᴴ * h * U.1)]
  exact uhfFockAlpha_conj_orthogonal Φ h V η γβ γα

/-- Orthogonal transformation equivariance of `uhfEnergy`. -/
theorem uhfEnergy_conj_orthogonal {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    let U := orthogonalToUnitary Φ
    uhfEnergy h V η γα γβ =
      uhfEnergy (U.1ᴴ * h * U.1) (V.transform Φ.1) η
        (U.1ᴴ * γα * U.1) (U.1ᴴ * γβ * U.1) := by
  intro U
  have htr : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ,
      (A * B).trace.re = ((U.1ᴴ * A * U.1) * (U.1ᴴ * B * U.1)).trace.re := fun A B ↦ by
    have hU1 : U.1 * U.1ᴴ = 1 :=
      (Matrix.star_eq_conjTranspose U.1) ▸ Matrix.mem_unitaryGroup_iff.1 U.2
    symm
    rw [unitary_conj_mul_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  simp only [uhfEnergy_def]
  rw [htr h γα, htr h γβ, htr (coulombMatrix V (γα + γβ)) (γα + γβ),
    htr (exchangeMatrix V γα) γα, htr (exchangeMatrix V γβ) γβ,
    coulombMatrix_conj_orthogonal Φ V (γα + γβ), exchangeMatrix_conj_orthogonal Φ V γα,
    exchangeMatrix_conj_orthogonal Φ V γβ, Matrix.mul_add, Matrix.add_mul]

/-- Orthogonal transformation equivariance of UHF critical-point equations. -/
theorem uhf_critical_equiv_orthogonal {Np Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (p : GrassmannProjector Np Nb × GrassmannProjector Np Nb) :
    let U := orthogonalToUnitary Φ
    (commutator (uhfFockAlpha h V η p.1.1 p.2.1) p.1.1 = 0 ∧
     commutator (uhfFockBeta h V η p.1.1 p.2.1) p.2.1 = 0) ↔
    (commutator (uhfFockAlpha (U.1ᴴ * h * U.1) (V.transform Φ.1) η
        (U.1ᴴ * p.1.1 * U.1) (U.1ᴴ * p.2.1 * U.1)) (U.1ᴴ * p.1.1 * U.1) = 0 ∧
     commutator (uhfFockBeta (U.1ᴴ * h * U.1) (V.transform Φ.1) η
        (U.1ᴴ * p.1.1 * U.1) (U.1ᴴ * p.2.1 * U.1)) (U.1ᴴ * p.2.1 * U.1) = 0) := by
  intro U
  have hinj : ∀ M : Matrix (Fin Nb) (Fin Nb) ℂ, U.1ᴴ * M * U.1 = 0 ↔ M = 0 := fun M ↦
    ⟨fun hz ↦ by simpa [unitary_mul_conj_self U M] using congrArg (fun A ↦ U.1 * A * star U.1) hz,
      fun hz ↦ by rw [hz, Matrix.mul_zero, Matrix.zero_mul]⟩
  rw [← hinj (commutator (uhfFockAlpha h V η p.1.1 p.2.1) p.1.1),
    ← hinj (commutator (uhfFockBeta h V η p.1.1 p.2.1) p.2.1),
    unitary_conj_commutator, unitary_conj_commutator,
    uhfFockAlpha_conj_orthogonal, uhfFockBeta_conj_orthogonal]

private theorem uhfHessian_ker_conj_orthogonal {Np Nb : ℕ}
    (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) {h : Matrix (Fin Nb) (Fin Nb) ℂ} (hh : h.IsHermitian)
    (hh' : ((orthogonalToUnitary Φ).1ᴴ * h * (orthogonalToUnitary Φ).1).IsHermitian)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γα₀ γβ₀ : GrassmannProjector Np Nb) :
    let U := orthogonalToUnitary Φ
    LinearMap.ker (uhfHessian (U.1ᴴ * h * U.1) hh' (V.transform Φ.1) η γα₀ γβ₀) = ⊥ →
      LinearMap.ker (uhfHessian h hh V η (unitaryConjProj U γα₀) (unitaryConjProj U γβ₀)) =
        ⊥ := by
  intro U hker
  have hback : ∀ γ : GrassmannProjector Np Nb, U.1ᴴ * (unitaryConjProj U γ).1 * U.1 = γ.1 :=
    fun γ ↦ by rw [coe_unitaryConjProj, unitary_star_mul_conj]
  have htang : ∀ (γ : GrassmannProjector Np Nb) (Q : Matrix (Fin Nb) (Fin Nb) ℂ),
      Q ∈ grassmannTangentSpace (unitaryConjProj U γ) →
        U.1ᴴ * Q * U.1 ∈ grassmannTangentSpace γ := fun γ Q hQ ↦ ⟨by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hQ.1.eq, Matrix.mul_assoc], by
    have hc := congrArg (fun M ↦ U.1ᴴ * M * U.1) hQ.2
    simp only [Matrix.mul_add, Matrix.add_mul, ← unitary_conj_mul_conj U, hback] at hc; exact hc⟩
  rw [LinearMap.ker_eq_bot'] at hker ⊢; intro Q hQ0
  let Q' : grassmannTangentSpace γα₀ × grassmannTangentSpace γβ₀ :=
    (⟨U.1ᴴ * Q.1.1 * U.1, htang γα₀ Q.1.1 Q.1.2⟩, ⟨U.1ᴴ * Q.2.1 * U.1, htang γβ₀ Q.2.1 Q.2.2⟩)
  have hproj : ∀ (γ : GrassmannProjector Np Nb) (M : Matrix (Fin Nb) (Fin Nb) ℂ),
      U.1ᴴ * grassmannProj (unitaryConjProj U γ) M * U.1 = grassmannProj γ (U.1ᴴ * M * U.1) :=
    fun γ M ↦ by
      rw [grassmannProj_eq_commutator, grassmannProj_eq_commutator, unitary_conj_commutator,
        unitary_conj_commutator, hback]
  have hsm : ∀ (c : ℝ) (M : Matrix (Fin Nb) (Fin Nb) ℂ),
      U.1ᴴ * (c • M) * U.1 = c • (U.1ᴴ * M * U.1) := fun c M ↦ by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul, Matrix.smul_mul]
  have hFa : U.1ᴴ * uhfFockAlpha h V η (unitaryConjProj U γα₀).1 (unitaryConjProj U γβ₀).1 * U.1 =
      uhfFockAlpha (U.1ᴴ * h * U.1) (V.transform Φ.1) η γα₀.1 γβ₀.1 := by
    dsimp only [U]; have e := uhfFockAlpha_conj_orthogonal Φ h V η
      (unitaryConjProj (orthogonalToUnitary Φ) γα₀).1
      (unitaryConjProj (orthogonalToUnitary Φ) γβ₀).1
    dsimp only at e; rw [e]; congr 1 <;> exact hback _
  have hFb : U.1ᴴ * uhfFockBeta h V η (unitaryConjProj U γα₀).1 (unitaryConjProj U γβ₀).1 * U.1 =
      uhfFockBeta (U.1ᴴ * h * U.1) (V.transform Φ.1) η γα₀.1 γβ₀.1 := by
    dsimp only [U]; have e := uhfFockBeta_conj_orthogonal Φ h V η
      (unitaryConjProj (orthogonalToUnitary Φ) γα₀).1
      (unitaryConjProj (orthogonalToUnitary Φ) γβ₀).1
    dsimp only at e; rw [e]; congr 1 <;> exact hback _
  have hJ : U.1ᴴ * coulombMatrix V (Q.1.1 + Q.2.1) * U.1 =
      coulombMatrix (V.transform Φ.1) (Q'.1.1 + Q'.2.1) := by
    dsimp only [U, Q']; have e := coulombMatrix_conj_orthogonal Φ V (Q.1.1 + Q.2.1)
    dsimp only at e; rw [e, Matrix.mul_add, Matrix.add_mul]
  have hK1 : U.1ᴴ * exchangeMatrix V Q.1.1 * U.1 = exchangeMatrix (V.transform Φ.1) Q'.1.1 := by
    dsimp only [U, Q']; have e := exchangeMatrix_conj_orthogonal Φ V Q.1.1
    dsimp only at e; exact e
  have hK2 : U.1ᴴ * exchangeMatrix V Q.2.1 * U.1 = exchangeMatrix (V.transform Φ.1) Q'.2.1 := by
    dsimp only [U, Q']; have e := exchangeMatrix_conj_orthogonal Φ V Q.2.1
    dsimp only at e; exact e
  have hQ'0 : uhfHessian (U.1ᴴ * h * U.1) hh' (V.transform Φ.1) η γα₀ γβ₀ Q' = 0 := by
    ext1 <;> ext1
    · have h1 := congrArg (fun x ↦ U.1ᴴ * x.1.1 * U.1) hQ0
      simp only [coe_uhfHessian_fst, Submodule.coe_zero, Prod.fst_zero, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul, unitary_conj_commutator, hproj, hback,
        hFa, hsm, Matrix.mul_sub, Matrix.sub_mul, hJ, hK1] at h1
      simpa [coe_uhfHessian_fst, Q', Matrix.mul_add, Matrix.add_mul] using h1
    · have h2 := congrArg (fun x ↦ U.1ᴴ * x.2.1 * U.1) hQ0
      simp only [coe_uhfHessian_snd, Submodule.coe_zero, Prod.snd_zero, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul, unitary_conj_commutator, hproj, hback,
        hFb, hsm, Matrix.mul_sub, Matrix.sub_mul, hJ, hK2] at h2
      simpa [coe_uhfHessian_snd, Q', Matrix.mul_add, Matrix.add_mul] using h2
  have hQz := hker Q' hQ'0
  ext1 <;> ext1
  · have h1 : U.1ᴴ * Q.1.1 * U.1 = 0 := congrArg (fun x ↦ x.1.1) hQz
    rw [← unitary_mul_conj_self U Q.1.1, h1, Matrix.mul_zero, Matrix.zero_mul]; rfl
  · have h2 : U.1ᴴ * Q.2.1 * U.1 = 0 := congrArg (fun x ↦ x.2.1) hQz
    rw [← unitary_mul_conj_self U Q.2.1, h2, Matrix.mul_zero, Matrix.zero_mul]; rfl

end ChartReductionAndOrthogonalEquivariance

/-! ### 3. Coupled Product-Grassmann Analytic IFT, Completeness, and Nondegeneracy -/

section AnalyticBranchesAndCompleteness

private def permEquivS {r m Nb : ℕ} (hdim : r + m = Nb)
    (S : { s : Finset (Fin Nb) // s.card = r }) : Fin Nb ≃ Fin Nb :=
  let h1 : Fintype.card { p : Fin Nb // p ∈ S.1 } = r := by rw [Fintype.card_coe]; exact S.2
  let h0 : Fintype.card { p : Fin Nb // ¬ p ∈ S.1 } = m := by
    have ha := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun p ↦ p ∈ S.1)
    rw [Finset.card_univ, Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter,
      S.2] at ha; rw [Fintype.card_subtype]; omega
  (blockSumEquiv hdim).symm.trans ((Equiv.sumCongr (Fintype.equivFinOfCardEq h1).symm
    (Fintype.equivFinOfCardEq h0).symm).trans (Equiv.sumCompl _))

private def permUnitaryS {r m Nb : ℕ} (hdim : r + m = Nb)
    (S : { s : Finset (Fin Nb) // s.card = r }) : Matrix.unitaryGroup (Fin Nb) ℂ :=
  ⟨Matrix.of (fun i j ↦ if permEquivS hdim S j = i then (1 : ℂ) else 0), by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, RCLike.star_def,
      Matrix.one_apply]
    rw [Finset.sum_eq_single ((permEquivS hdim S).symm j)
      (fun k _ hk ↦ by simp [show permEquivS hdim S k ≠ j from fun h ↦
        hk ((permEquivS hdim S).symm_apply_eq.mpr h.symm).symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    by_cases hij : i = j <;> simp [hij, eq_comm]⟩

private theorem permUnitaryS_conj_diag {r m Nb : ℕ} (hdim : r + m = Nb)
    (S : { s : Finset (Fin Nb) // s.card = r }) (f : Fin Nb → ℂ) :
    (permUnitaryS hdim S).1 * Matrix.diagonal f * star (permUnitaryS hdim S).1 =
      Matrix.diagonal (fun i ↦ f ((permEquivS hdim S).symm i)) := by
  ext i j; simp only [permUnitaryS, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
    Matrix.of_apply, RCLike.star_def]
  rw [Finset.sum_eq_single ((permEquivS hdim S).symm i) (fun x _ hx ↦ by
    have hne : permEquivS hdim S x ≠ i := fun h ↦
      hx ((permEquivS hdim S).symm_apply_eq.mpr h.symm).symm
    rw [Finset.sum_eq_zero fun y _ ↦ by by_cases hyx : y = x <;> simp [hyx, hne], zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ _))), Finset.sum_eq_single ((permEquivS hdim S).symm i)
    (fun k _ hk ↦ by simp [hk]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  by_cases hij : i = j <;> simp [hij]

private theorem diagProjector_permUnitaryS {r m Nb : ℕ} (hdim : r + m = Nb)
    (S : { s : Finset (Fin Nb) // s.card = r }) :
    diagProjector hdim (permUnitaryS hdim S) = subsetProjector S := by
  ext1; rw [coe_diagProjector, coe_subsetProjector]
  have hbp : blockProj r m hdim = Matrix.diagonal (fun k ↦
      if ((blockSumEquiv hdim).symm k).isLeft then (1 : ℂ) else 0) := by
    ext p q; obtain ⟨sp, rfl⟩ := (blockSumEquiv hdim).surjective p
    obtain ⟨sq, rfl⟩ := (blockSumEquiv hdim).surjective q
    simp only [blockProj_def, blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.diagonal_apply, (blockSumEquiv hdim).injective.eq_iff]
    rcases sp with i | a <;> rcases sq with j | b <;> simp [Matrix.one_apply, eq_comm]
  rw [hbp, permUnitaryS_conj_diag]; congr 1; ext i
  by_cases hi : i ∈ S.1
  · have hc : (Equiv.sumCompl (fun p ↦ p ∈ S.1)).symm i = Sum.inl ⟨i, hi⟩ :=
      (Equiv.sumCompl _).symm_apply_eq.mpr rfl
    simp [permEquivS, hc, hi]
  · have hc : (Equiv.sumCompl (fun p ↦ p ∈ S.1)).symm i = Sum.inr ⟨i, hi⟩ :=
      (Equiv.sumCompl _).symm_apply_eq.mpr rfl
    simp [permEquivS, hc, hi]

private theorem star_permUnitaryS_mul_diagonal {r m Nb : ℕ} (hdim : r + m = Nb)
    (S : { s : Finset (Fin Nb) // s.card = r }) (ε₀ : Fin Nb → ℝ) :
    (permUnitaryS hdim S).1ᴴ * Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) * (permUnitaryS hdim S).1 =
      Matrix.diagonal (fun k ↦ (ε₀ (permEquivS hdim S k) : ℂ)) := by
  rw [show (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) = (permUnitaryS hdim S).1 *
      Matrix.diagonal (fun k ↦ (ε₀ (permEquivS hdim S k) : ℂ)) * star (permUnitaryS hdim S).1 by
    rw [permUnitaryS_conj_diag]; congr 1; ext i; simp, unitary_star_mul_conj]

private def entryCMatCLM (r m : ℕ) (i : Fin r) (j : Fin m) :
    Matrix (Fin r) (Fin m) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def matOfCMatCLM (r m : ℕ) :
    (Fin r → Fin m → ℂ) →L[ℝ] Matrix (Fin r) (Fin m) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem analyticAt_cmat_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r m : ℕ} {M : E → Matrix (Fin r) (Fin m) ℂ} {x₀ : E} :
    AnalyticAt ℝ M x₀ ↔ ∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) x₀ :=
  ⟨fun h i j ↦ ((entryCMatCLM r m i j).analyticAt _).comp h,
   fun h ↦ ((matOfCMatCLM r m).analyticAt _).comp
     (analyticAt_pi_iff.mpr fun i ↦ analyticAt_pi_iff.mpr fun j ↦ h i j)⟩

private theorem analyticAt_cmat_commutator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nb : ℕ} {A B : E → Matrix (Fin Nb) (Fin Nb) ℂ} {x₀ : E}
    (hA : AnalyticAt ℝ A x₀) (hB : AnalyticAt ℝ B x₀) :
    AnalyticAt ℝ (fun x ↦ commutator (A x) (B x)) x₀ := by
  refine analyticAt_cmat_iff.mpr fun i j ↦ ?_
  simp only [commutator_def, Matrix.sub_apply, Matrix.mul_apply]
  exact (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
    (analyticAt_cmat_iff.mp hA i k).fun_mul (analyticAt_cmat_iff.mp hB k j)).sub
    (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
      (analyticAt_cmat_iff.mp hB i k).fun_mul (analyticAt_cmat_iff.mp hA k j))

private def diagGapCLE {r m Nb : ℕ} (hdim : r + m = Nb) {εt : Fin Nb → ℝ}
    (hεt : Function.Injective εt) :
    Matrix (Fin r) (Fin m) ℂ ≃L[ℝ] Matrix (Fin r) (Fin m) ℂ :=
  let g : Fin r → Fin m → ℝ := fun i a ↦
    εt (blockSumEquiv hdim (Sum.inl i)) - εt (blockSumEquiv hdim (Sum.inr a))
  have hne : ∀ i a, g i a ≠ 0 := fun i a ↦ sub_ne_zero.mpr (hεt.ne (by simp))
  let mkD (w : Fin r → Fin m → ℂ) : Matrix (Fin r) (Fin m) ℂ →L[ℝ] Matrix (Fin r) (Fin m) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ Matrix.of fun i a ↦ w i a * X i a
        map_add' := fun _ _ ↦ by ext i a; simp [mul_add]
        map_smul' := fun _ _ ↦ by ext i a; simp [Complex.real_smul]; ring }
  let L := mkD fun i a ↦ (g i a : ℂ); let L' := mkD fun i a ↦ ((g i a)⁻¹ : ℂ)
  { toFun := L, invFun := L'
    left_inv := fun X ↦ by
      ext i a; simp [L, L', mkD]; field_simp [Complex.ofReal_ne_zero.mpr (hne i a)]
    right_inv := fun Y ↦ by
      ext i a; simp [L, L', mkD]; field_simp [Complex.ofReal_ne_zero.mpr (hne i a)]
    map_add' := L.map_add, map_smul' := L.map_smul,
    continuous_toFun := L.continuous, continuous_invFun := L'.continuous }

private theorem hasFDerivAt_blockOffDiag_commutator_diag {r m Nb : ℕ} (hdim : r + m = Nb)
    (ε₀ εt : Fin Nb → ℝ) (hεt : Function.Injective εt) (U : Matrix.unitaryGroup (Fin Nb) ℂ)
    (hdiag : U.1ᴴ * Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) * U.1 =
      Matrix.diagonal (fun k ↦ (εt k : ℂ))) :
    HasFDerivAt
      (fun X ↦ blockOffDiag hdim U
        (commutator (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) (grassmannChartMat hdim U X)))
      (diagGapCLE hdim hεt).toContinuousLinearMap 0 := by
  let h₀ : Matrix (Fin Nb) (Fin Nb) ℂ := Matrix.diagonal fun p ↦ (ε₀ p : ℂ)
  let commL : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ commutator h₀ M, map_add' := commutator_add_right h₀
        map_smul' := fun c M ↦ by
          rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), commutator_smul_right,
            ← RCLike.real_smul_eq_coe_smul (K := ℂ)] }
  have hconj : ∀ M : Matrix (Fin Nb) (Fin Nb) ℂ,
      U.1ᴴ * commutator h₀ (U.1 * M * star U.1) * U.1 =
        commutator (Matrix.diagonal fun k ↦ (εt k : ℂ)) M := fun M ↦ by
    have h0' : h₀ = U.1 * Matrix.diagonal (fun k ↦ (εt k : ℂ)) * star U.1 := by
      rw [← hdiag, unitary_mul_conj_self U h₀]
    rw [h0', commutator_def, commutator_def, Matrix.mul_sub, Matrix.sub_mul]
    congr 1 <;> rw [← unitary_conj_mul_conj U, unitary_star_mul_conj U, unitary_star_mul_conj U]
  refine (((blockOffDiag hdim U).comp commL).hasFDerivAt.comp 0
    (hasFDerivAt_grassmannChartMat_zero hdim U)).congr_fderiv ?_
  ext X i a
  change blockOffDiag hdim U (commutator h₀ (grassmannChartDeriv0 hdim U X)) i a =
    ((εt (blockSumEquiv hdim (Sum.inl i)) - εt (blockSumEquiv hdim (Sum.inr a)) : ℝ) : ℂ) *
      X i a
  rw [blockOffDiag_apply, grassmannChartDeriv0_apply, hconj, commutator_def,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Complex.ofReal_sub]; ring

private theorem matConj_diagonal_ofReal {Nb : ℕ} (ε₀ : Fin Nb → ℝ) :
    matConj (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) = Matrix.diagonal fun p ↦ (ε₀ p : ℂ) := by
  ext p q; by_cases hpq : p = q <;> simp [matConj_def, hpq]

private theorem matConj_uhfFockAlpha {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    matConj (uhfFockAlpha (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) V η γα γβ) =
      uhfFockAlpha (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) V η (matConj γα) (matConj γβ) := by
  simp only [uhfFockAlpha_def]; ext p q
  simp only [matConj_def, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, map_add, map_sub, map_mul,
    Complex.conj_ofReal, coulombMatrix_apply, exchangeMatrix_apply, map_sum,
    Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem matConj_uhfFockBeta {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    matConj (uhfFockBeta (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) V η γα γβ) =
      uhfFockBeta (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) V η (matConj γα) (matConj γβ) := by
  rw [← uhfFockAlpha_swap, ← uhfFockAlpha_swap, matConj_uhfFockAlpha]

private theorem gap_mul_norm_le_commutator_subsetProjector {r Nb : ℕ} {ε₀ : Fin Nb → ℝ}
    (hε : Function.Injective ε₀) (S : { s : Finset (Fin Nb) // s.card = r }) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ Q : grassmannTangentSpace (subsetProjector S),
      gap * ‖Q.1‖ ≤ ‖commutator (subsetProjector S).1
        (commutator Q.1 (Matrix.diagonal fun p ↦ (ε₀ p : ℂ)))‖ := by
  let pairs := Finset.univ.filter fun pq : Fin Nb × Fin Nb ↦ pq.1 ≠ pq.2
  have ⟨gap, hgap_pos, hgap_le⟩ :
      ∃ gap : ℝ, 0 < gap ∧ ∀ p q : Fin Nb, p ≠ q → gap ≤ |ε₀ q - ε₀ p| := by
    by_cases hne : pairs.Nonempty
    · refine ⟨pairs.inf' hne (fun pq ↦ |ε₀ pq.2 - ε₀ pq.1|), ?_, fun p q hpq ↦
        Finset.inf'_le (fun pq : Fin Nb × Fin Nb ↦ |ε₀ pq.2 - ε₀ pq.1|)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hpq⟩)⟩
      rw [Finset.lt_inf'_iff]; exact fun pq hpq ↦
        abs_pos.mpr (sub_ne_zero.mpr (hε.ne ((Finset.mem_filter.mp hpq).2).symm))
    · exact ⟨1, one_pos, fun p q hpq ↦
        False.elim (hne ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩⟩)⟩
  refine ⟨gap, hgap_pos, fun Q ↦ ?_⟩
  let D : Matrix (Fin Nb) (Fin Nb) ℂ := Matrix.diagonal fun p ↦ (ε₀ p : ℂ)
  let ind : Fin Nb → ℂ := fun k ↦ if k ∈ S.1 then 1 else 0
  have hentry : ∀ p q : Fin Nb, gap ^ 2 * Complex.normSq (Q.1 p q) ≤
      Complex.normSq ((commutator (subsetProjector S).1 (commutator Q.1 D)) p q) := fun p q ↦ by
    have hc : (commutator (subsetProjector S).1 (commutator Q.1 D)) p q =
        (ind p - ind q) * ((ε₀ q - ε₀ p : ℝ) : ℂ) * Q.1 p q := by
      simp only [commutator_def, Matrix.sub_apply, coe_subsetProjector, Matrix.diagonal_mul,
        Matrix.mul_diagonal, D, Complex.ofReal_sub, ind]; ring
    have htan := congrFun (congrFun Q.2.2 p) q
    simp only [Matrix.add_apply, coe_subsetProjector, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at htan
    rw [hc]; by_cases hsame : p ∈ S.1 ↔ q ∈ S.1
    · have hQ0 : Q.1 p q = 0 := by
        by_cases hp : p ∈ S.1
        · simp only [hp, hsame.mp hp, ↓reduceIte, one_mul, mul_one] at htan
          linear_combination htan
        · simp only [hp, mt hsame.mpr hp, ↓reduceIte, zero_mul, mul_zero, add_zero] at htan
          exact htan.symm
      simp [hQ0]
    · have hg : gap ^ 2 ≤ (ε₀ q - ε₀ p) ^ 2 := by
        rw [← sq_abs (ε₀ q - ε₀ p)]
        exact pow_le_pow_left₀ hgap_pos.le (hgap_le p q fun h ↦ hsame (h ▸ Iff.rfl)) 2
      have hind : Complex.normSq (ind p - ind q) = 1 := by
        by_cases hp : p ∈ S.1
        · simp [ind, hp, show q ∉ S.1 from fun hq ↦ hsame ⟨fun _ ↦ hq, fun _ ↦ hp⟩]
        · have hq : q ∈ S.1 := by_contra fun hq ↦
            hsame ⟨fun h ↦ False.elim (hp h), fun h ↦ False.elim (hq h)⟩
          simp [ind, hp, hq]
      rw [Complex.normSq_mul, Complex.normSq_mul, hind, one_mul, Complex.normSq_ofReal, ← sq]
      exact mul_le_mul_of_nonneg_right hg (Complex.normSq_nonneg _)
  have hsq : (gap * ‖Q.1‖) ^ 2 ≤ ‖commutator (subsetProjector S).1 (commutator Q.1 D)‖ ^ 2 := by
    rw [mul_pow, Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ ↦ hentry p q
  nlinarith [norm_nonneg Q.1, norm_nonneg (commutator (subsetProjector S).1 (commutator Q.1 D))]

private theorem clusterPt_eq_of_tendsto {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {u : ι → X} {F : Filter ι} {x : X} {g : X → Y} {y : Y}
    (hx : ClusterPt x (Filter.map u F)) (hg : ContinuousAt g x)
    (hlim : Tendsto (fun k ↦ g (u k)) F (𝓝 y)) : g x = y :=
  eq_of_nhds_neBot (hx.map hg (Filter.tendsto_map'_iff.mpr hlim)).neBot

private theorem continuousAt_uhfFockAlpha {X : Type*} [TopologicalSpace X] {Nb : ℕ}
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) {x₀ : X}
    {η : X → ℝ} {γα γβ : X → Matrix (Fin Nb) (Fin Nb) ℂ}
    (hη : ContinuousAt η x₀) (hα : ContinuousAt γα x₀) (hβ : ContinuousAt γβ x₀) :
    ContinuousAt (fun x ↦ uhfFockAlpha h V (η x) (γα x) (γβ x)) x₀ := by
  simp_rw [uhfFockAlpha_def, ← coulombCLM_apply, ← exchangeCLM_apply]
  exact continuousAt_const.add (hη.smul
    (((coulombCLM V).continuous.continuousAt.comp (hα.add hβ)).sub
      ((exchangeCLM V).continuous.continuousAt.comp hα)))

private theorem continuousAt_uhfFockBeta {X : Type*} [TopologicalSpace X] {Nb : ℕ}
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) {x₀ : X}
    {η : X → ℝ} {γα γβ : X → Matrix (Fin Nb) (Fin Nb) ℂ}
    (hη : ContinuousAt η x₀) (hα : ContinuousAt γα x₀) (hβ : ContinuousAt γβ x₀) :
    ContinuousAt (fun x ↦ uhfFockBeta h V (η x) (γα x) (γβ x)) x₀ := by
  simp_rw [← uhfFockAlpha_swap]; exact continuousAt_uhfFockAlpha h V hη hβ hα

private theorem spin_hessian_perturbation_bound {Np Nb : ℕ}
    {h₀ H dH : Matrix (Fin Nb) (Fin Nb) ℂ} {P γ : GrassmannProjector Np Nb}
    {gap G B CF δ nQ : ℝ} (hgap : 0 < gap) (hgapG : gap ≤ G)
    (hgap_le : ∀ Q : grassmannTangentSpace P, gap * ‖Q.1‖ ≤ ‖commutator P.1 (commutator Q.1 h₀)‖)
    (hB : 0 ≤ B) (hCF : 0 ≤ CF) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hnQ : 0 ≤ nQ)
    (hPB : ‖P.1‖ + 1 ≤ B) (hγP : ‖γ.1 - P.1‖ ≤ δ) (hHh : ‖H - h₀‖ ≤ CF * δ)
    (hdH : ‖dH‖ ≤ CF * (δ * nQ)) {Q₁ : grassmannTangentSpace γ}
    (hEq : commutator γ.1 (commutator Q₁.1 H) + grassmannProj γ dH = 0) :
    gap * ‖Q₁.1‖ ≤
      (48 * B ^ 2 * ‖h₀‖ + 4 * B * CF + 8 * B * G + 4 * B ^ 2 * CF) * δ * (‖Q₁.1‖ + nQ) := by
  have hcb : ∀ {A X Y : Matrix (Fin Nb) (Fin Nb) ℂ} {a x y : ℝ},
      ‖A‖ ≤ a → ‖X‖ ≤ x → ‖Y‖ ≤ y → ‖commutator A (commutator X Y)‖ ≤ 4 * a * x * y := by
    have h1 : ∀ U V : Matrix (Fin Nb) (Fin Nb) ℂ, ‖commutator U V‖ ≤ 2 * ‖U‖ * ‖V‖ := fun U V ↦ by
      rw [commutator_def]; exact (norm_sub_le _ _).trans
        ((add_le_add (Matrix.frobenius_norm_mul U V) (Matrix.frobenius_norm_mul V U)).trans_eq
          (by ring))
    intro A X Y a x y ha hx hy
    have ha0 := (norm_nonneg A).trans ha; have hx0 := (norm_nonneg X).trans hx
    have hy0 := (norm_nonneg Y).trans hy
    calc ‖commutator A (commutator X Y)‖ ≤ 2 * ‖A‖ * ‖commutator X Y‖ := h1 A _
      _ ≤ 2 * a * (2 * ‖X‖ * ‖Y‖) := by gcongr; exact h1 X Y
      _ ≤ 2 * a * (2 * x * y) := by gcongr
      _ = 4 * a * x * y := by ring
  have hP_le : ‖P.1‖ ≤ B := by linarith only [hPB]
  have hγ_le : ‖γ.1‖ ≤ B :=
    (norm_le_norm_add_norm_sub' γ.1 P.1).trans (by linarith [hPB, hγP, hδ1])
  let Q' : grassmannTangentSpace P :=
    ⟨grassmannProj P Q₁.1, grassmannProj_mem P (grassmannTangentSpace.isHermitian Q₁)⟩
  have hQdiff : ‖Q₁.1 - Q'.1‖ ≤ 8 * B * δ * ‖Q₁.1‖ := by
    have hdeq : Q₁.1 - Q'.1 = commutator (γ.1 - P.1) (commutator γ.1 Q₁.1) +
        commutator P.1 (commutator (γ.1 - P.1) Q₁.1) := by
      change Q₁.1 - grassmannProj P Q₁.1 = _
      conv_lhs => lhs; rw [← grassmannProj_eq_self_of_mem γ Q₁.2]
      rw [grassmannProj_eq_commutator, grassmannProj_eq_commutator]
      simp only [commutator_def, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hdeq]; exact (norm_add_le _ _).trans
      ((add_le_add (hcb hγP hγ_le (le_refl ‖Q₁.1‖)) (hcb hP_le hγP (le_refl ‖Q₁.1‖))).trans_eq
        (by ring))
  have hQ'le : ‖Q'.1‖ ≤ 4 * B ^ 2 * ‖Q₁.1‖ := by
    change ‖grassmannProj P Q₁.1‖ ≤ _; rw [grassmannProj_eq_commutator]
    exact (hcb hP_le hP_le (le_refl ‖Q₁.1‖)).trans_eq (by ring)
  have hproj_dH : ‖commutator γ.1 (commutator Q₁.1 H)‖ ≤ 4 * B ^ 2 * CF * δ * nQ := by
    rw [eq_neg_of_add_eq_zero_left hEq, norm_neg, grassmannProj_eq_commutator]
    exact (hcb hγ_le hγ_le hdH).trans_eq (by ring)
  have hC0 : ‖commutator P.1 (commutator Q'.1 h₀)‖ ≤
      (48 * B ^ 2 * ‖h₀‖ + 4 * B * CF) * δ * ‖Q₁.1‖ + 4 * B ^ 2 * CF * δ * nQ := by
    have hdeq : commutator P.1 (commutator Q'.1 h₀) =
        (commutator (P.1 - γ.1) (commutator Q'.1 h₀) +
          (commutator γ.1 (commutator (Q'.1 - Q₁.1) h₀) +
           commutator γ.1 (commutator Q₁.1 (h₀ - H)))) +
          commutator γ.1 (commutator Q₁.1 H) := by
      simp only [commutator_def, Matrix.sub_mul, Matrix.mul_sub]; abel
    have h1 := hcb (by rwa [norm_sub_rev] : ‖P.1 - γ.1‖ ≤ δ) hQ'le (le_refl ‖h₀‖)
    have h2 := hcb hγ_le (by rwa [norm_sub_rev] : ‖Q'.1 - Q₁.1‖ ≤ 8 * B * δ * ‖Q₁.1‖)
      (le_refl ‖h₀‖)
    have h3 := hcb hγ_le (le_refl ‖Q₁.1‖) (by rwa [norm_sub_rev] : ‖h₀ - H‖ ≤ CF * δ)
    rw [hdeq]; exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))) hproj_dH)).trans_eq (by ring)
  have hG0 : 0 ≤ G := hgap.le.trans hgapG
  have htri : gap * ‖Q₁.1‖ ≤ gap * ‖Q'.1‖ + 8 * B * G * δ * ‖Q₁.1‖ := by
    have hq : ‖Q₁.1‖ ≤ ‖Q'.1‖ + ‖Q₁.1 - Q'.1‖ := by
      simpa only [add_sub_cancel] using norm_add_le Q'.1 (Q₁.1 - Q'.1)
    calc gap * ‖Q₁.1‖ ≤ gap * (‖Q'.1‖ + ‖Q₁.1 - Q'.1‖) := by gcongr
      _ = gap * ‖Q'.1‖ + gap * ‖Q₁.1 - Q'.1‖ := by ring
      _ ≤ gap * ‖Q'.1‖ + G * (8 * B * δ * ‖Q₁.1‖) := by gcongr
      _ = gap * ‖Q'.1‖ + 8 * B * G * δ * ‖Q₁.1‖ := by ring
  have h_lin := htri.trans (add_le_add ((hgap_le Q').trans hC0) (le_refl _))
  have hp1 : 0 ≤ 4 * B ^ 2 * CF * δ * ‖Q₁.1‖ := by positivity
  have hp2 : 0 ≤ (48 * B ^ 2 * ‖h₀‖ + 4 * B * CF + 8 * B * G) * δ * nQ := by positivity
  linarith only [h_lin, hp1, hp2]

private theorem uhfHessian_nondegenerate_near_zero {Np Nb : ℕ} (V : TwoElectronIntegrals Nb)
    {ε₀ : Fin Nb → ℝ} (hε : Function.Injective ε₀) (c : SzZeroConfig Np Nb)
    (γα γβ : ℝ → GrassmannProjector Np Nb)
    (hcontα : ContinuousAt (fun η ↦ (γα η).1) 0)
    (hcontβ : ContinuousAt (fun η ↦ (γβ η).1) 0)
    (h0 : (γα 0, γβ 0) = uhfConfigProjector c) :
    ∀ᶠ η : ℝ in 𝓝 0,
      LinearMap.ker (uhfHessian (Matrix.diagonal fun k ↦ (ε₀ k : ℂ))
        (diagonal_ofReal_isHermitian ε₀) V η (γα η) (γβ η)) = ⊥ := by
  let h₀ : Matrix (Fin Nb) (Fin Nb) ℂ := Matrix.diagonal fun k ↦ (ε₀ k : ℂ)
  let Pα := subsetProjector c.1; let Pβ := subsetProjector c.2
  obtain ⟨gα, hgα_pos, hgα_le⟩ := gap_mul_norm_le_commutator_subsetProjector hε c.1
  obtain ⟨gβ, hgβ_pos, hgβ_le⟩ := gap_mul_norm_le_commutator_subsetProjector hε c.2
  let g := min gα gβ; have hg_pos : 0 < g := lt_min hgα_pos hgβ_pos
  let J := LinearMap.toContinuousLinearMap
    ({ toFun := coulombMatrix V, map_add' := coulombMatrix_add V
       map_smul' := fun c M ↦ coulombMatrix_real_smul V c M } :
      Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ)
  let K := LinearMap.toContinuousLinearMap
    ({ toFun := exchangeMatrix V, map_add' := exchangeMatrix_add V
       map_smul' := fun c M ↦ exchangeMatrix_real_smul V c M } :
      Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ)
  obtain ⟨CJ, hCJ_pos, hCJ⟩ := J.bound; obtain ⟨CK, hCK_pos, hCK⟩ := K.bound
  let B := ‖Pα.1‖ + ‖Pβ.1‖ + 1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith only [norm_nonneg Pα.1, norm_nonneg Pβ.1]
  let CF := (CJ + CK) * (2 * B + 1) + 1; have hCF_pos : 0 < CF := by dsimp [CF]; positivity
  let G := gα + gβ; let C := 48 * B ^ 2 * ‖h₀‖ + 4 * B * CF + 8 * B * G + 4 * B ^ 2 * CF + 1
  have hC_pos : 0 < C := by dsimp [C, G]; positivity
  let δ : ℝ := min 1 (g / (8 * C)); have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hη_ev : ∀ᶠ η : ℝ in 𝓝 0, |η| < δ := Filter.Eventually.mono
    (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) fun _ h ↦ by simpa [Real.dist_eq] using h
  have hα_ev : ∀ᶠ η : ℝ in 𝓝 0, ‖(γα η).1 - Pα.1‖ < δ :=
    ((show Tendsto (fun η ↦ (γα η).1) (𝓝 0) (𝓝 Pα.1) by
      rw [← congrArg Subtype.val ((congrArg Prod.fst h0).trans (uhfConfigProjector_fst c))]
      exact hcontα.tendsto).eventually
        (Metric.ball_mem_nhds Pα.1 hδ_pos)).mono fun _ h ↦ by simpa [dist_eq_norm] using h
  have hβ_ev : ∀ᶠ η : ℝ in 𝓝 0, ‖(γβ η).1 - Pβ.1‖ < δ :=
    ((show Tendsto (fun η ↦ (γβ η).1) (𝓝 0) (𝓝 Pβ.1) by
      rw [← congrArg Subtype.val ((congrArg Prod.snd h0).trans (uhfConfigProjector_snd c))]
      exact hcontβ.tendsto).eventually
        (Metric.ball_mem_nhds Pβ.1 hδ_pos)).mono fun _ h ↦ by simpa [dist_eq_norm] using h
  filter_upwards [hη_ev, hα_ev, hβ_ev] with η hη hα hβ
  rw [LinearMap.ker_eq_bot']; intro Q hQ
  have h1 := congrArg (fun x ↦ x.1.1) hQ; have h2 := congrArg (fun x ↦ x.2.1) hQ
  simp only [coe_uhfHessian_fst, coe_uhfHessian_snd, Submodule.coe_zero, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  have hJK_lin : ∀ (A₁ A₂ A₃ : Matrix (Fin Nb) (Fin Nb) ℂ) {r : ℝ},
      0 ≤ r → ‖A₁‖ ≤ r → ‖A₂‖ ≤ r → ‖A₃‖ ≤ r →
      ‖coulombMatrix V (A₁ + A₂) - exchangeMatrix V A₃‖ ≤ (CJ + CK) * (2 * r) :=
    fun A₁ A₂ A₃ {r} hr0 hr1 hr2 hr3 ↦ by
      have hJ1 : ‖coulombMatrix V (A₁ + A₂)‖ ≤ CJ * (2 * r) :=
        (hCJ (A₁ + A₂)).trans (mul_le_mul_of_nonneg_left
          (by linarith [norm_add_le A₁ A₂]) hCJ_pos.le)
      have hK1 : ‖exchangeMatrix V A₃‖ ≤ CK * r :=
        (hCK A₃).trans (mul_le_mul_of_nonneg_left hr3 hCK_pos.le)
      have hK2 : CK * r ≤ CK * (2 * r) := mul_le_mul_of_nonneg_left (by linarith) hCK_pos.le
      exact (norm_sub_le _ _).trans (by linarith)
  have haB : ‖(γα η).1‖ ≤ B := (norm_le_norm_add_norm_sub' _ Pα.1).trans
    (by dsimp [B]; linarith only [hα.le, hδ1, norm_nonneg Pβ.1])
  have hbB : ‖(γβ η).1‖ ≤ B := (norm_le_norm_add_norm_sub' _ Pβ.1).trans
    (by dsimp [B]; linarith only [hβ.le, hδ1, norm_nonneg Pα.1])
  have hF_bd : ∀ {A₃ : Matrix (Fin Nb) (Fin Nb) ℂ}, ‖A₃‖ ≤ B →
      ‖η • (coulombMatrix V ((γα η).1 + (γβ η).1) - exchangeMatrix V A₃)‖ ≤ CF * δ := by
    intro A₃ hA₃; rw [norm_smul, Real.norm_eq_abs]
    have hJK : ‖coulombMatrix V ((γα η).1 + (γβ η).1) - exchangeMatrix V A₃‖ ≤ CF :=
      (hJK_lin _ _ _ (by positivity) haB hbB hA₃).trans
        (by dsimp [CF]; nlinarith only [hCJ_pos, hCK_pos, hB1])
    calc |η| * _ ≤ δ * CF := by gcongr
      _ = CF * δ := mul_comm _ _
  have hd_bd : ∀ {A₃ : Matrix (Fin Nb) (Fin Nb) ℂ}, ‖A₃‖ ≤ ‖Q.1.1‖ + ‖Q.2.1‖ →
      ‖η • (coulombMatrix V (Q.1.1 + Q.2.1) - exchangeMatrix V A₃)‖ ≤
        CF * (δ * (‖Q.1.1‖ + ‖Q.2.1‖)) := by
    intro A₃ hA₃; rw [norm_smul, Real.norm_eq_abs]
    have hJK : ‖coulombMatrix V (Q.1.1 + Q.2.1) - exchangeMatrix V A₃‖ ≤
        CF * (‖Q.1.1‖ + ‖Q.2.1‖) :=
      (hJK_lin _ _ _ (by positivity) (le_add_of_nonneg_right (norm_nonneg Q.2.1))
        (le_add_of_nonneg_left (norm_nonneg Q.1.1)) hA₃).trans (by
        have hq0 : 0 ≤ ‖Q.1.1‖ + ‖Q.2.1‖ := by positivity
        have hc : (CJ + CK) * 2 ≤ CF := by dsimp [CF]; nlinarith only [hCJ_pos, hCK_pos, hB1]
        calc (CJ + CK) * (2 * (‖Q.1.1‖ + ‖Q.2.1‖)) = (CJ + CK) * 2 * (‖Q.1.1‖ + ‖Q.2.1‖) := by ring
          _ ≤ CF * (‖Q.1.1‖ + ‖Q.2.1‖) := by gcongr)
    calc |η| * _ ≤ δ * (CF * (‖Q.1.1‖ + ‖Q.2.1‖)) := by gcongr
      _ = CF * (δ * (‖Q.1.1‖ + ‖Q.2.1‖)) := by ring
  have b1 := spin_hessian_perturbation_bound (G := G) (B := B) hgα_pos
    (by dsimp [G]; linarith only [hgβ_pos]) hgα_le (by positivity) hCF_pos.le hδ_pos.le hδ1
    (by positivity) (by dsimp [B]; linarith only [norm_nonneg Pβ.1]) hα.le
    (by rw [uhfFockAlpha_def, add_sub_cancel_left]; exact hF_bd haB)
    (hd_bd (le_add_of_nonneg_right (norm_nonneg Q.2.1))) h1
  have b2 := spin_hessian_perturbation_bound (G := G) (B := B) hgβ_pos
    (by dsimp [G]; linarith only [hgα_pos]) hgβ_le (by positivity) hCF_pos.le hδ_pos.le hδ1
    (by positivity) (by dsimp [B]; linarith only [norm_nonneg Pα.1]) hβ.le
    (by rw [uhfFockBeta_def, add_sub_cancel_left]; exact hF_bd hbB)
    (hd_bd (le_add_of_nonneg_left (norm_nonneg Q.1.1))) h2
  have hCδ : C * δ ≤ g / 8 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
  have hC0 : 48 * B ^ 2 * ‖h₀‖ + 4 * B * CF + 8 * B * G + 4 * B ^ 2 * CF ≤ C := by
    dsimp [C]; linarith only
  have hs_bd : ∀ {gap x : ℝ}, g ≤ gap →
      gap * x ≤ (48 * B ^ 2 * ‖h₀‖ + 4 * B * CF + 8 * B * G + 4 * B ^ 2 * CF) * δ *
        (x + (‖Q.1.1‖ + ‖Q.2.1‖)) →
      0 ≤ x → x ≤ ‖Q.1.1‖ + ‖Q.2.1‖ → g * x ≤ (g / 4) * (‖Q.1.1‖ + ‖Q.2.1‖) := by
    intro gap x hg hbx hx0 hxle
    calc g * x ≤ gap * x := mul_le_mul_of_nonneg_right hg hx0
      _ ≤ C * δ * (x + (‖Q.1.1‖ + ‖Q.2.1‖)) := hbx.trans (by gcongr)
      _ ≤ (g / 8) * (2 * (‖Q.1.1‖ + ‖Q.2.1‖)) := by gcongr; linarith only [hxle]
      _ = (g / 4) * (‖Q.1.1‖ + ‖Q.2.1‖) := by ring
  have hs1 := hs_bd (min_le_left _ _) b1 (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
  have hs2 := hs_bd (min_le_right _ _) b2 (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _))
  have hle : g * (‖Q.1.1‖ + ‖Q.2.1‖) ≤ (g / 2) * (‖Q.1.1‖ + ‖Q.2.1‖) := by
    calc g * (‖Q.1.1‖ + ‖Q.2.1‖) = g * ‖Q.1.1‖ + g * ‖Q.2.1‖ := by ring
      _ ≤ (g / 4) * (‖Q.1.1‖ + ‖Q.2.1‖) + (g / 4) * (‖Q.1.1‖ + ‖Q.2.1‖) := add_le_add hs1 hs2
      _ = (g / 2) * (‖Q.1.1‖ + ‖Q.2.1‖) := by ring
  have hzero : ‖Q.1.1‖ + ‖Q.2.1‖ ≤ 0 := by
    by_contra! hpos; linarith only [(mul_le_mul_iff_left₀ hpos).mp hle, hg_pos]
  exact Prod.ext (Subtype.ext (norm_eq_zero.mp
    (by linarith only [hzero, norm_nonneg Q.1.1, norm_nonneg Q.2.1]))) (Subtype.ext
    (norm_eq_zero.mp (by linarith only [hzero, norm_nonneg Q.1.1, norm_nonneg Q.2.1])))

private def chartProjBranch {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) (S : { s : Finset (Fin Nb) // s.card = r })
    (X : ℝ → Matrix (Fin r) (Fin m) ℂ) (η : ℝ) : GrassmannProjector r Nb :=
  if h : (grassmannChartMat hdim U (X η)).IsHermitian ∧
      grassmannChartMat hdim U (X η) * grassmannChartMat hdim U (X η) =
        grassmannChartMat hdim U (X η) ∧
      (grassmannChartMat hdim U (X η)).trace = (r : ℂ) then
    ⟨grassmannChartMat hdim U (X η), h⟩
  else subsetProjector S

private theorem chartProjBranch_eq {r m Nb : ℕ} (hdim : r + m = Nb)
    (U : Matrix.unitaryGroup (Fin Nb) ℂ) (S : { s : Finset (Fin Nb) // s.card = r })
    {X : ℝ → Matrix (Fin r) (Fin m) ℂ} (hX : Tendsto X (𝓝 0) (𝓝 0)) :
    ∀ᶠ η : ℝ in 𝓝 0, (chartProjBranch hdim U S X η).1 = grassmannChartMat hdim U (X η) := by
  filter_upwards [hX.eventually ((eventually_grassmannChartMat_isHermitian hdim U).and
    ((eventually_grassmannChartMat_mul_self hdim U).and
      (eventually_grassmannChartMat_trace hdim U)))] with η _; dsimp only [chartProjBranch]
  split_ifs; rfl

private theorem tendsto_chart_norm_lt {r m : ℕ} {X : ℝ → Matrix (Fin r) (Fin m) ℂ}
    (hX : Tendsto X (𝓝 0) (𝓝 0)) :
    ∀ᶠ η : ℝ in 𝓝 0,
      ‖(1 : Matrix (Fin r) (Fin r) ℂ) - chartA (X η)‖ < 1 / 4 ∧ ‖chartB (X η)‖ < 1 / 4 := by
  have htA : Tendsto (fun η ↦ chartA (X η)) (𝓝 0) (𝓝 1) :=
    chartA_zero ▸ (analyticAt_chartA_zero (r := r) (m := m)).continuousAt.tendsto.comp hX
  have htB : Tendsto (fun η ↦ chartB (X η)) (𝓝 0) (𝓝 0) :=
    chartB_zero ▸ (analyticAt_chartB_zero (r := r) (m := m)).continuousAt.tendsto.comp hX
  have hlt : (0 : ℝ) < 1 / 4 := by norm_num
  exact ((((tendsto_const_nhds (x := (1 : Matrix (Fin r) (Fin r) ℂ))).sub htA).norm.eventually
      (by rw [sub_self, norm_zero]; exact gt_mem_nhds hlt))).and
    (htB.norm.eventually (by rw [norm_zero]; exact gt_mem_nhds hlt))

/-- Coupled real-analytic branch around `uhfConfigProjector c` for `uhfEnergy`
(`diag(\varepsilon_0)`), with local uniqueness, reality (`matConj`), RHF symmetry when
`c.1 = c.2`, and Hessian nondegeneracy. -/
theorem uhf_local_analytic_branch {Np Nb : ℕ} (V : TwoElectronIntegrals Nb) {ε₀ : Fin Nb → ℝ}
    (hε : Function.Injective ε₀) (c : SzZeroConfig Np Nb) :
    ∃ (γα γβ : ℝ → GrassmannProjector Np Nb) (δ : ℝ)
      (W : Set (GrassmannProjector Np Nb × GrassmannProjector Np Nb)),
      0 < δ ∧ W ∈ 𝓝 (uhfConfigProjector c) ∧
      AnalyticAt ℝ (fun η ↦ (γα η).1) 0 ∧ AnalyticAt ℝ (fun η ↦ (γβ η).1) 0 ∧
      (γα 0, γβ 0) = uhfConfigProjector c ∧
      (∀ η ∈ Set.Ioo (-δ) δ,
        (commutator (uhfFockAlpha (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V η
            (γα η).1 (γβ η).1) (γα η).1 = 0 ∧
         commutator (uhfFockBeta (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V η
            (γα η).1 (γβ η).1) (γβ η).1 = 0) ∧
        (matConj (γα η).1 = (γα η).1 ∧ matConj (γβ η).1 = (γβ η).1) ∧
        (c.1 = c.2 → γα η = γβ η) ∧
        LinearMap.ker (uhfHessian (Matrix.diagonal fun k ↦ (ε₀ k : ℂ))
          (diagonal_ofReal_isHermitian ε₀) V η (γα η) (γβ η)) = ⊥) ∧
      (∀ η ∈ Set.Ioo (-δ) δ, ∀ p ∈ W,
        commutator (uhfFockAlpha (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V η p.1.1 p.2.1)
          p.1.1 = 0 →
        commutator (uhfFockBeta (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V η p.1.1 p.2.1)
          p.2.1 = 0 →
        p = (γα η, γβ η)) := by
  have hNp_le : Np ≤ Nb := c.1.2 ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin Nb)
  let m := Nb - Np; have hdim : Np + m = Nb := Nat.add_sub_of_le hNp_le
  let h₀ : Matrix (Fin Nb) (Fin Nb) ℂ := Matrix.diagonal fun k ↦ (ε₀ k : ℂ)
  have hh₀ := diagonal_ofReal_isHermitian ε₀
  let Uα := permUnitaryS hdim c.1; let Uβ := permUnitaryS hdim c.2
  have hεtα : Function.Injective (fun k ↦ ε₀ (permEquivS hdim c.1 k)) :=
    hε.comp (permEquivS hdim c.1).injective
  have hεtβ : Function.Injective (fun k ↦ ε₀ (permEquivS hdim c.2 k)) :=
    hε.comp (permEquivS hdim c.2).injective
  let E := Matrix (Fin Np) (Fin m) ℂ × Matrix (Fin Np) (Fin m) ℂ
  let Φ : ℝ × E → E := fun q ↦
    (blockOffDiag hdim Uα (commutator (uhfFockAlpha h₀ V q.1 (grassmannChartMat hdim Uα q.2.1)
        (grassmannChartMat hdim Uβ q.2.2)) (grassmannChartMat hdim Uα q.2.1)),
     blockOffDiag hdim Uβ (commutator (uhfFockBeta h₀ V q.1 (grassmannChartMat hdim Uα q.2.1)
        (grassmannChartMat hdim Uβ q.2.2)) (grassmannChartMat hdim Uβ q.2.2)))
  have hMα : AnalyticAt ℝ (fun q : ℝ × E ↦ grassmannChartMat hdim Uα q.2.1) (0, 0) :=
    (analyticAt_grassmannChartMat_zero hdim Uα).comp_of_eq
      (analyticAt_fst.comp analyticAt_snd) rfl
  have hMβ : AnalyticAt ℝ (fun q : ℝ × E ↦ grassmannChartMat hdim Uβ q.2.2) (0, 0) :=
    (analyticAt_grassmannChartMat_zero hdim Uβ).comp_of_eq
      (analyticAt_snd.comp analyticAt_snd) rfl
  have hHα : AnalyticAt ℝ (fun q : ℝ × E ↦ uhfFockAlpha h₀ V q.1
      (grassmannChartMat hdim Uα q.2.1) (grassmannChartMat hdim Uβ q.2.2)) (0, 0) := by
    simp_rw [uhfFockAlpha_def, ← coulombCLM_apply, ← exchangeCLM_apply]
    exact analyticAt_const.add (analyticAt_fst.smul (((coulombCLM V).analyticAt _).comp
      (hMα.add hMβ) |>.sub (((exchangeCLM V).analyticAt _).comp hMα)))
  have hHβ : AnalyticAt ℝ (fun q : ℝ × E ↦ uhfFockBeta h₀ V q.1
      (grassmannChartMat hdim Uα q.2.1) (grassmannChartMat hdim Uβ q.2.2)) (0, 0) := by
    simp_rw [uhfFockBeta_def, ← coulombCLM_apply, ← exchangeCLM_apply]
    exact analyticAt_const.add (analyticAt_fst.smul (((coulombCLM V).analyticAt _).comp
      (hMα.add hMβ) |>.sub (((exchangeCLM V).analyticAt _).comp hMβ)))
  have hΦ_ana : AnalyticAt ℝ Φ (0, 0) :=
    (((blockOffDiag hdim Uα).analyticAt _).comp (analyticAt_cmat_commutator hHα hMα)).prod
      (((blockOffDiag hdim Uβ).analyticAt _).comp (analyticAt_cmat_commutator hHβ hMβ))
  let L₂ : E ≃L[ℝ] E := (diagGapCLE hdim hεtα).prodCongr (diagGapCLE hdim hεtβ)
  have hd_slice : HasFDerivAt (fun X : E ↦ Φ (0, X)) L₂.toContinuousLinearMap 0 := by
    rw [show (fun X : E ↦ Φ (0, X)) = fun X ↦
        (blockOffDiag hdim Uα (commutator h₀ (grassmannChartMat hdim Uα X.1)),
         blockOffDiag hdim Uβ (commutator h₀ (grassmannChartMat hdim Uβ X.2))) by
      ext X <;> simp [Φ, h₀]]
    exact (((hasFDerivAt_blockOffDiag_commutator_diag hdim ε₀ _ hεtα Uα
        (star_permUnitaryS_mul_diagonal hdim c.1 ε₀)).comp 0
        (ContinuousLinearMap.fst ℝ (Matrix (Fin Np) (Fin m) ℂ)
          (Matrix (Fin Np) (Fin m) ℂ)).hasFDerivAt).prodMk
      ((hasFDerivAt_blockOffDiag_commutator_diag hdim ε₀ _ hεtβ Uβ
        (star_permUnitaryS_mul_diagonal hdim c.2 ε₀)).comp 0
        (ContinuousLinearMap.snd ℝ (Matrix (Fin Np) (Fin m) ℂ)
          (Matrix (Fin Np) (Fin m) ℂ)).hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hΦ_deriv := hΦ_ana.hasStrictFDerivAt
  have hinv2 : (fderiv ℝ Φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible := ⟨L₂,
    hd_slice.unique (hΦ_deriv.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right (0 : ℝ) (0 : E)))⟩
  let Xfn := hΦ_deriv.implicitFunctionOfProdDomain hinv2
  have hX_ana := hΦ_deriv.analyticAt_implicitFunctionOfProdDomain hinv2 hΦ_ana
  have hX_tend := hΦ_deriv.tendsto_implicitFunctionOfProdDomain hinv2
  have hX0 : Xfn 0 = 0 := eq_of_tendsto_nhds hX_tend
  have hΦ0 : Φ (0, 0) = 0 := by
    dsimp only [Φ, Uα, Uβ, h₀]
    ext1 <;> simp only [Prod.fst_zero, Prod.snd_zero, uhfFockAlpha_zero, uhfFockBeta_zero,
      grassmannChartMat_zero, diagProjector_permUnitaryS]
    · rw [(commutator_diagonal_inj_iff hε _).mpr ⟨c.1, rfl⟩, map_zero]
    · rw [(commutator_diagonal_inj_iff hε _).mpr ⟨c.2, rfl⟩, map_zero]
  have hΦ_ev : ∀ᶠ η : ℝ in 𝓝 0, Φ (η, Xfn η) = 0 := by
    simpa [hΦ0] using hΦ_deriv.eventually_apply_implicitFunctionOfProdDomain hinv2
  let Xα : ℝ → Matrix (Fin Np) (Fin m) ℂ := fun η ↦ (Xfn η).1
  let Xβ : ℝ → Matrix (Fin Np) (Fin m) ℂ := fun η ↦ (Xfn η).2
  have hXα_ana : AnalyticAt ℝ Xα 0 := analyticAt_fst.comp hX_ana
  have hXβ_ana : AnalyticAt ℝ Xβ 0 := analyticAt_snd.comp hX_ana
  have hXα_tend : Tendsto Xα (𝓝 0) (𝓝 0) :=
    show Tendsto (Prod.fst ∘ Xfn) (𝓝 0) (𝓝 (0 : Matrix (Fin Np) (Fin m) ℂ)) from
      continuous_fst.continuousAt.tendsto.comp hX_tend
  have hXβ_tend : Tendsto Xβ (𝓝 0) (𝓝 0) :=
    show Tendsto (Prod.snd ∘ Xfn) (𝓝 0) (𝓝 (0 : Matrix (Fin Np) (Fin m) ℂ)) from
      continuous_snd.continuousAt.tendsto.comp hX_tend
  have hX0α : Xα 0 = 0 := congrArg Prod.fst hX0
  have hX0β : Xβ 0 = 0 := congrArg Prod.snd hX0
  let γα := chartProjBranch hdim Uα c.1 Xα
  let γβ := chartProjBranch hdim Uβ c.2 Xβ
  have hγα_eq := chartProjBranch_eq hdim Uα c.1 hXα_tend
  have hγβ_eq := chartProjBranch_eq hdim Uβ c.2 hXβ_tend
  have hγα_ana : AnalyticAt ℝ (fun η ↦ (γα η).1) 0 :=
    ((analyticAt_grassmannChartMat_zero hdim Uα).comp_of_eq hXα_ana hX0α).congr
      (hγα_eq.mono fun _ h ↦ h.symm)
  have hγβ_ana : AnalyticAt ℝ (fun η ↦ (γβ η).1) 0 :=
    ((analyticAt_grassmannChartMat_zero hdim Uβ).comp_of_eq hXβ_ana hX0β).congr
      (hγβ_eq.mono fun _ h ↦ h.symm)
  have hγ0 : (γα 0, γβ 0) = uhfConfigProjector c := by
    ext1 <;> ext1
    · exact hγα_eq.self_of_nhds.trans (by
        rw [hX0α, grassmannChartMat_zero, diagProjector_permUnitaryS]; rfl)
    · exact hγβ_eq.self_of_nhds.trans (by
        rw [hX0β, grassmannChartMat_zero, diagProjector_permUnitaryS]; rfl)
  have hcomm_ev : ∀ᶠ η : ℝ in 𝓝 0,
      commutator (uhfFockAlpha h₀ V η (γα η).1 (γβ η).1) (γα η).1 = 0 ∧
      commutator (uhfFockBeta h₀ V η (γα η).1 (γβ η).1) (γβ η).1 = 0 := by
    filter_upwards [hΦ_ev, hγα_eq, hγβ_eq, tendsto_chart_norm_lt hXα_tend,
      tendsto_chart_norm_lt hXβ_tend] with η hΦη hγαη hγβη ⟨hAα, hBα⟩ ⟨hAβ, hBβ⟩
    refine ⟨commutator_eq_zero_of_blockOffDiag_eq_zero hdim Uα
        (uhfFockAlpha_isHermitian hh₀ V η (γα η).isHermitian (γβ η).isHermitian)
        (Xα η) hAα hBα hγαη ?_,
      commutator_eq_zero_of_blockOffDiag_eq_zero hdim Uβ
        (uhfFockBeta_isHermitian hh₀ V η (γα η).isHermitian (γβ η).isHermitian)
        (Xβ η) hAβ hBβ hγβη ?_⟩
    · have h1 := congrArg Prod.fst hΦη
      dsimp only [Φ] at h1
      change blockOffDiag hdim Uα (commutator (uhfFockAlpha h₀ V η
        (grassmannChartMat hdim Uα (Xα η)) (grassmannChartMat hdim Uβ (Xβ η)))
        (grassmannChartMat hdim Uα (Xα η))) = 0 at h1
      rwa [← hγαη, ← hγβη] at h1
    · have h2 := congrArg Prod.snd hΦη
      dsimp only [Φ] at h2
      change blockOffDiag hdim Uβ (commutator (uhfFockBeta h₀ V η
        (grassmannChartMat hdim Uα (Xα η)) (grassmannChartMat hdim Uβ (Xβ η)))
        (grassmannChartMat hdim Uβ (Xβ η))) = 0 at h2
      rwa [← hγαη, ← hγβη] at h2
  let Ψ : ℝ × (GrassmannProjector Np Nb × GrassmannProjector Np Nb) → ℝ × E :=
    fun q ↦ (q.1, (blockOffDiag hdim Uα q.2.1.1, blockOffDiag hdim Uβ q.2.2.1))
  have hΨ_tend : Tendsto Ψ (𝓝 (0, uhfConfigProjector c)) (𝓝 (0, 0)) := by
    have hcont : Continuous Ψ := continuous_fst.prodMk
      (((blockOffDiag hdim Uα).continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
        ((blockOffDiag hdim Uβ).continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
    have hΨ0 : Ψ (0, uhfConfigProjector c) = (0, 0) := by
      change (0, (blockOffDiag hdim Uα (uhfConfigProjector c).1.1,
        blockOffDiag hdim Uβ (uhfConfigProjector c).2.1)) = (0, (0, 0))
      rw [uhfConfigProjector_fst, uhfConfigProjector_snd, ← diagProjector_permUnitaryS hdim c.1,
        ← diagProjector_permUnitaryS hdim c.2, blockOffDiag_diagProjector,
        blockOffDiag_diagProjector]
    exact hΨ0 ▸ hcont.continuousAt.tendsto
  have huniq_nhds : ∀ᶠ q : ℝ × (GrassmannProjector Np Nb × GrassmannProjector Np Nb)
      in 𝓝 (0, uhfConfigProjector c),
      (commutator (uhfFockAlpha h₀ V q.1 q.2.1.1 q.2.2.1) q.2.1.1 = 0 ∧
       commutator (uhfFockBeta h₀ V q.1 q.2.1.1 q.2.2.1) q.2.2.1 = 0) →
      q.2 = (γα q.1, γβ q.1) := by
    have hinv_α := continuous_fst.continuousAt.tendsto.eventually (by
      rw [uhfConfigProjector_fst, ← diagProjector_permUnitaryS hdim c.1]
      exact eventually_grassmannChartMat_blockOffDiag hdim Uα)
    have hinv_β := continuous_snd.continuousAt.tendsto.eventually (by
      rw [uhfConfigProjector_snd, ← diagProjector_permUnitaryS hdim c.2]
      exact eventually_grassmannChartMat_blockOffDiag hdim Uβ)
    filter_upwards [hΨ_tend.eventually
        (hΦ_deriv.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv2),
      continuous_fst.continuousAt.tendsto.eventually hγα_eq,
      continuous_fst.continuousAt.tendsto.eventually hγβ_eq,
      continuous_snd.continuousAt.tendsto.eventually hinv_α,
      continuous_snd.continuousAt.tendsto.eventually hinv_β] with
      q hq hgaq hgbq hiaq hibq ⟨hcα, hcβ⟩
    have hΦη' : Φ (Ψ q) = Φ (0, 0) := by
      rw [hΦ0]; dsimp only [Φ, Ψ]
      rw [hiaq, hibq, hcα, hcβ, map_zero, map_zero]; rfl
    have hXeq := hq.mp hΦη'
    exact Prod.ext
      (Subtype.ext (by
        rw [hgaq, show Xα q.1 = blockOffDiag hdim Uα q.2.1.1 from congrArg Prod.fst hXeq, hiaq]))
      (Subtype.ext (by
        rw [hgbq, show Xβ q.1 = blockOffDiag hdim Uβ q.2.2.1 from congrArg Prod.snd hXeq, hibq]))
  rw [nhds_prod_eq] at huniq_nhds
  obtain ⟨s₁, hs₁, W, hW, hsW⟩ := Filter.mem_prod_iff.mp huniq_nhds
  have hreal_ev : ∀ᶠ η : ℝ in 𝓝 0,
      matConj (γα η).1 = (γα η).1 ∧ matConj (γβ η).1 = (γβ η).1 := by
    let conjG : GrassmannProjector Np Nb → GrassmannProjector Np Nb := fun γ ↦
      ⟨matConj γ.1, matConj_isHermitian γ.isHermitian,
        by rw [← matConj_mul, γ.mul_self], by rw [matConj_trace, γ.trace]; simp⟩
    let pConj := fun η ↦ (conjG (γα η), conjG (γβ η))
    have hconj_cont : Continuous (fun M : Matrix (Fin Nb) (Fin Nb) ℂ ↦ matConj M) :=
      continuous_matrix fun i j ↦ by
        simp_rw [matConj_def]; exact continuous_conj.comp (continuous_apply_apply i j)
    have hmat_sub : ∀ S : { s : Finset (Fin Nb) // s.card = Np },
        matConj (subsetProjector S).1 = (subsetProjector S).1 := fun S ↦ by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [matConj_def, Matrix.map_apply, coe_subsetProjector,
          Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> simp
      · simp [matConj_def, hij]
    have hp0 : pConj 0 = uhfConfigProjector c := by
      have h1 : (γα 0).1 = (subsetProjector c.1).1 :=
        (congrArg (fun p ↦ p.1.1) hγ0).trans (by rw [uhfConfigProjector_fst])
      have h2 : (γβ 0).1 = (subsetProjector c.2).1 :=
        (congrArg (fun p ↦ p.2.1) hγ0).trans (by rw [uhfConfigProjector_snd])
      ext1 <;> ext1
      · change matConj (γα 0).1 = (uhfConfigProjector c).1.1
        rw [h1, uhfConfigProjector_fst, hmat_sub c.1]
      · change matConj (γβ 0).1 = (uhfConfigProjector c).2.1
        rw [h2, uhfConfigProjector_snd, hmat_sub c.2]
    have hp_sub : Tendsto pConj (𝓝 0) (𝓝 (uhfConfigProjector c)) := hp0 ▸
      ((tendsto_subtype_rng.mpr (hconj_cont.continuousAt.tendsto.comp
        hγα_ana.continuousAt.tendsto)).prodMk_nhds
        (tendsto_subtype_rng.mpr (hconj_cont.continuousAt.tendsto.comp
          hγβ_ana.continuousAt.tendsto)) : Tendsto pConj (𝓝 0) (𝓝 (pConj 0)))
    have hp_tend : Tendsto (fun η ↦ (η, pConj η)) (𝓝 0) (𝓝 0 ×ˢ 𝓝 (uhfConfigProjector c)) := by
      rw [← nhds_prod_eq]; exact tendsto_id.prodMk_nhds hp_sub
    filter_upwards [hcomm_ev, hp_tend.eventually (Filter.prod_mem_prod hs₁ hW)] with
      η ⟨hcα, hcβ⟩ hmem
    have heq : pConj η = (γα η, γβ η) := hsW (Set.mk_mem_prod hmem.1 hmem.2) ⟨by
      change commutator (uhfFockAlpha h₀ V η (matConj (γα η).1) (matConj (γβ η).1))
        (matConj (γα η).1) = 0
      rw [← matConj_uhfFockAlpha, ← matConj_commutator, hcα]; ext i j; simp [matConj_def], by
      change commutator (uhfFockBeta h₀ V η (matConj (γα η).1) (matConj (γβ η).1))
        (matConj (γβ η).1) = 0
      rw [← matConj_uhfFockBeta, ← matConj_commutator, hcβ]; ext i j; simp [matConj_def]⟩
    exact ⟨congrArg (fun p ↦ p.1.1) heq, congrArg (fun p ↦ p.2.1) heq⟩
  have hrhf_ev : ∀ᶠ η : ℝ in 𝓝 0, c.1 = c.2 → γα η = γβ η := by
    by_cases hsym : c.1 = c.2
    · have hp0 : (γβ 0, γα 0) = uhfConfigProjector c := by
        have h1 : (γβ 0).1 = (uhfConfigProjector c).1.1 :=
          (congrArg (fun p ↦ p.2.1) hγ0).trans
            (by rw [uhfConfigProjector_snd, uhfConfigProjector_fst, hsym])
        have h2 : (γα 0).1 = (uhfConfigProjector c).2.1 :=
          (congrArg (fun p ↦ p.1.1) hγ0).trans
            (by rw [uhfConfigProjector_fst, uhfConfigProjector_snd, hsym])
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      have hr_sub : Tendsto (fun η ↦ (γβ η, γα η)) (𝓝 0) (𝓝 (uhfConfigProjector c)) := hp0 ▸
        ((tendsto_subtype_rng.mpr hγβ_ana.continuousAt.tendsto).prodMk_nhds
          (tendsto_subtype_rng.mpr hγα_ana.continuousAt.tendsto) :
          Tendsto (fun η ↦ (γβ η, γα η)) (𝓝 0) (𝓝 (γβ 0, γα 0)))
      have hr_tend : Tendsto (fun η ↦ (η, (γβ η, γα η))) (𝓝 0)
          (𝓝 0 ×ˢ 𝓝 (uhfConfigProjector c)) := by
        rw [← nhds_prod_eq]; exact tendsto_id.prodMk_nhds hr_sub
      filter_upwards [hcomm_ev, hr_tend.eventually (Filter.prod_mem_prod hs₁ hW)] with
        η ⟨hcα, hcβ⟩ hmem _
      exact (congrArg Prod.fst (hsW (Set.mk_mem_prod hmem.1 hmem.2) ⟨by rwa [uhfFockAlpha_swap],
        by rwa [uhfFockBeta_swap]⟩)).symm
    · exact .of_forall fun _ h ↦ False.elim (hsym h)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    ((Filter.eventually_mem_set.mpr hs₁).and (hcomm_ev.and (hreal_ev.and (hrhf_ev.and
      (uhfHessian_nondegenerate_near_zero V hε c γα γβ
        hγα_ana.continuousAt hγβ_ana.continuousAt hγ0)))))
  have hball : ∀ η ∈ Set.Ioo (-δ) δ, η ∈ Metric.ball (0 : ℝ) δ := fun η h ↦ by
    simpa [Real.dist_eq, abs_lt] using h
  refine ⟨γα, γβ, δ, W, hδ_pos, hW, hγα_ana, hγβ_ana, hγ0,
    fun η hη ↦ (hδ_sub (hball η hη)).2, fun η hη p hp hcα hcβ ↦
    hsW (Set.mk_mem_prod (hδ_sub (hball η hη)).1 hp) ⟨hcα, hcβ⟩⟩

/-- Global completeness, pairwise distinctness, reality, RHF symmetry, and Hessian nondegeneracy
of the `(Nb.choose Np)^2` CP-UHF real-analytic critical branches for `diag(\varepsilon_0)`
(`LR_Kahler_v2.tex`, Section 4.2 lines 749–769). -/
theorem uhf_critical_branches_complete {Np Nb : ℕ} (V : TwoElectronIntegrals Nb)
    {ε₀ : Fin Nb → ℝ} (hε : Function.Injective ε₀) :
    ∃ (ηc : ℝ) (γα γβ : SzZeroConfig Np Nb → ℝ → GrassmannProjector Np Nb),
      0 < ηc ∧
      (∀ c, AnalyticAt ℝ (fun η ↦ (γα c η).1) 0 ∧
            AnalyticAt ℝ (fun η ↦ (γβ c η).1) 0) ∧
      (∀ c, (γα c 0, γβ c 0) = uhfConfigProjector c) ∧
      (∀ c, ∀ η ∈ Set.Ioo (-ηc) ηc,
        matConj (γα c η).1 = (γα c η).1 ∧ matConj (γβ c η).1 = (γβ c η).1) ∧
      (∀ c, c.1 = c.2 → ∀ η ∈ Set.Ioo (-ηc) ηc, γα c η = γβ c η) ∧
      (∀ η ∈ Set.Ioo (-ηc) ηc,
        (∀ c,
          commutator (uhfFockAlpha (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V η
            (γα c η).1 (γβ c η).1) (γα c η).1 = 0 ∧
          commutator (uhfFockBeta (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V η
            (γα c η).1 (γβ c η).1) (γβ c η).1 = 0) ∧
        Function.Injective (fun c ↦ (γα c η, γβ c η)) ∧
        (∀ p : GrassmannProjector Np Nb × GrassmannProjector Np Nb,
          commutator (uhfFockAlpha (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V η p.1.1 p.2.1)
            p.1.1 = 0 →
          commutator (uhfFockBeta (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V η p.1.1 p.2.1)
            p.2.1 = 0 →
          ∃! c, p = (γα c η, γβ c η)) ∧
        (∀ c, LinearMap.ker (uhfHessian (Matrix.diagonal fun k ↦ (ε₀ k : ℂ))
          (diagonal_ofReal_isHermitian ε₀) V η (γα c η) (γβ c η)) = ⊥)) := by
  let h₀ : Matrix (Fin Nb) (Fin Nb) ℂ := Matrix.diagonal fun k ↦ (ε₀ k : ℂ)
  choose γα γβ δ W hδ hW hanaα hanaβ h0 hprop huniq using
    fun c : SzZeroConfig Np Nb ↦ uhf_local_analytic_branch V hε c
  have hinj_ev : ∀ᶠ η : ℝ in 𝓝 0, Function.Injective (fun c ↦ (γα c η, γβ c η)) := by
    have ht : ∀ c, Tendsto (fun η ↦ (γα c η, γβ c η)) (𝓝 0) (𝓝 (γα c 0, γβ c 0)) := fun c ↦
      (tendsto_subtype_rng.mpr (hanaα c).continuousAt.tendsto).prodMk_nhds
        (tendsto_subtype_rng.mpr (hanaβ c).continuousAt.tendsto)
    have hall : ∀ᶠ η : ℝ in 𝓝 0, ∀ p : SzZeroConfig Np Nb × SzZeroConfig Np Nb,
        p.1 ≠ p.2 → (γα p.1 η, γβ p.1 η) ≠ (γα p.2 η, γβ p.2 η) :=
      Filter.eventually_all.mpr fun ⟨c₁, c₂⟩ ↦
        if hne : c₁ ≠ c₂ then (((ht c₁).prodMk_nhds (ht c₂)).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds
            (by rw [h0 c₁, h0 c₂]; exact uhfConfigProjector_injective.ne hne))).mono fun _ h _ ↦ h
        else .of_forall fun _ h ↦ False.elim (hne h)
    filter_upwards [hall] with η hη c₁ c₂ heq; by_contra hne; exact hη (c₁, c₂) hne heq
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
    ((Filter.eventually_all.mpr fun c ↦ Ioo_mem_nhds (neg_lt_zero.mpr (hδ c)) (hδ c)).and hinj_ev)
  have hcomp_ex : ∃ ηc > 0, ηc ≤ δ₁ ∧ ∀ η ∈ Set.Ioo (-ηc) ηc,
      ∀ p : GrassmannProjector Np Nb × GrassmannProjector Np Nb,
        commutator (uhfFockAlpha h₀ V η p.1.1 p.2.1) p.1.1 = 0 →
        commutator (uhfFockBeta h₀ V η p.1.1 p.2.1) p.2.1 = 0 →
        ∃ c, p = (γα c η, γβ c η) := by
    by_contra hnot; push Not at hnot
    choose ηk hηk pk hpk1 hpk2 hpk_none using fun k : ℕ ↦
      hnot (min δ₁ (1 / (k + 1 : ℝ))) (lt_min hδ₁_pos (by positivity)) (min_le_left _ _)
    let P := ℝ × (GrassmannProjector Np Nb × GrassmannProjector Np Nb)
    let u : ℕ → P := fun k ↦ (ηk k, pk k)
    have hle : Filter.map u atTop ≤ Filter.principal (Metric.closedBall (0 : ℝ) δ₁ ×ˢ Set.univ) :=
      Filter.tendsto_principal.mpr (.of_forall fun k ↦ ⟨Metric.mem_closedBall.mpr (by
        rw [Real.dist_eq, sub_zero]
        exact (abs_lt.mpr (hηk k)).le.trans (min_le_left _ _)), Set.mem_univ _⟩)
    obtain ⟨⟨ηinf, pinf⟩, _, hcl⟩ :=
      ((isCompact_closedBall (0 : ℝ) δ₁).prod isCompact_univ).exists_clusterPt hle
    have hη_eq : ηinf = 0 := clusterPt_eq_of_tendsto hcl continuous_fst.continuousAt
      (tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        (.of_forall fun k ↦ norm_nonneg (ηk k))
        (.of_forall fun k ↦ (abs_lt.mpr (hηk k)).le.trans (min_le_right _ _))))
    subst hη_eq
    have ha : ContinuousAt (fun q : P ↦ q.2.1.1) (0, pinf) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousAt
    have hb : ContinuousAt (fun q : P ↦ q.2.2.1) (0, pinf) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousAt
    have hlim_comm : ∀ (f₁ f₂ : P → Matrix (Fin Nb) (Fin Nb) ℂ),
        ContinuousAt f₁ (0, pinf) → ContinuousAt f₂ (0, pinf) →
        (∀ k, commutator (f₁ (u k)) (f₂ (u k)) = 0) →
        commutator (f₁ (0, pinf)) (f₂ (0, pinf)) = 0 := fun f₁ f₂ hf₁ hf₂ hz ↦
      clusterPt_eq_of_tendsto (g := fun q ↦ commutator (f₁ q) (f₂ q)) hcl
        (by simp_rw [commutator_def]; exact (hf₁.mul hf₂).sub (hf₂.mul hf₁))
        (tendsto_const_nhds.congr fun k ↦ (hz k).symm)
    obtain ⟨c, hc_eq⟩ := (uhf_critical_zero_iff V hε pinf).mp
      ⟨hlim_comm _ _ (continuousAt_uhfFockAlpha h₀ V continuous_fst.continuousAt ha hb) ha hpk1,
       hlim_comm _ _ (continuousAt_uhfFockBeta h₀ V continuous_fst.continuousAt ha hb) hb hpk2⟩
    have hmem_nhds : (Set.univ ×ˢ W c) ∈ 𝓝 ((0, pinf) : P) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem (hc_eq ▸ hW c)
    obtain ⟨k, hkW⟩ := (Filter.frequently_map.mp ((clusterPt_iff_frequently.mp hcl)
      (Set.univ ×ˢ W c) hmem_nhds)).exists
    have hη_ball : ηk k ∈ Metric.ball (0 : ℝ) δ₁ := by
      simpa [Real.dist_eq] using (abs_lt.mpr (hηk k)).trans_le (min_le_left _ _)
    exact hpk_none k c (huniq c (ηk k) ((hδ₁_sub hη_ball).1 c) (pk k) hkW.2 (hpk1 k) (hpk2 k))
  obtain ⟨ηc, hηc_pos, hηc_le, hcomp⟩ := hcomp_ex
  have hball : ∀ η ∈ Set.Ioo (-ηc) ηc, η ∈ Metric.ball (0 : ℝ) δ₁ := fun η hη ↦ by
    simpa [Real.dist_eq, abs_lt] using
      And.intro (lt_of_le_of_lt (neg_le_neg hηc_le) hη.1) (lt_of_lt_of_le hη.2 hηc_le)
  refine ⟨ηc, γα, γβ, hηc_pos, fun c ↦ ⟨hanaα c, hanaβ c⟩, h0,
    fun c η hη ↦ (hprop c η ((hδ₁_sub (hball η hη)).1 c)).2.1,
    fun c hsym η hη ↦ (hprop c η ((hδ₁_sub (hball η hη)).1 c)).2.2.1 hsym, fun η hη ↦ ?_⟩
  have hIoo := (hδ₁_sub (hball η hη)).1; have hinj := (hδ₁_sub (hball η hη)).2
  refine ⟨fun c ↦ (hprop c η (hIoo c)).1, hinj, fun p hc1 hc2 ↦ ?_,
    fun c ↦ (hprop c η (hIoo c)).2.2.2⟩
  obtain ⟨c, hc⟩ := hcomp η hη p hc1 hc2; exact ⟨c, hc, fun c' hc' ↦ hinj (hc'.symm.trans hc)⟩

end AnalyticBranchesAndCompleteness

/-! ### 4. Orthogonal Lift to General Real Hermitian `h` and Ground-State RHF Symmetry -/

section GeneralRealHermitianLift

theorem isHermitian_of_orthogonalToUnitary_diag {Nb : ℕ}
    {h : Matrix (Fin Nb) (Fin Nb) ℂ} {Φ : Matrix.orthogonalGroup (Fin Nb) ℝ} {ε₀ : Fin Nb → ℝ}
    (hdiag : (orthogonalToUnitary Φ).1ᴴ * h * (orthogonalToUnitary Φ).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) : h.IsHermitian := by
  have heq : h = (orthogonalToUnitary Φ).1 * Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) *
      star (orthogonalToUnitary Φ).1 := by
    rw [← hdiag, unitary_mul_conj_self (orthogonalToUnitary Φ) h]
  have hstar : (star (orthogonalToUnitary Φ).1)ᴴ = (orthogonalToUnitary Φ).1 := by
    rw [← Matrix.star_eq_conjTranspose, star_star]
  rw [heq, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstar,
    ← Matrix.star_eq_conjTranspose (orthogonalToUnitary Φ).1,
    (diagonal_ofReal_isHermitian ε₀).eq, Matrix.mul_assoc]

theorem matConj_eq_self_of_orthogonalToUnitary_diag {Nb : ℕ}
    {h : Matrix (Fin Nb) (Fin Nb) ℂ} {Φ : Matrix.orthogonalGroup (Fin Nb) ℝ} {ε₀ : Fin Nb → ℝ}
    (hdiag : (orthogonalToUnitary Φ).1ᴴ * h * (orthogonalToUnitary Φ).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) : matConj h = h := by
  rw [show h = (orthogonalToUnitary Φ).1 * Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) *
      star (orthogonalToUnitary Φ).1 by
    rw [← hdiag, unitary_mul_conj_self (orthogonalToUnitary Φ) h],
    matConj_orthogonalToUnitary_conj, matConj_diagonal_ofReal]

/-- General real-Hermitian lift of `uhf_critical_branches_complete`: for any real Hermitian `h`
diagonalized by `Φ ∈ O(Nb)` with distinct eigenvalues `ε₀`, all `(Nb.choose Np)^2` CP-UHF
critical branches on `(-ηc, ηc)` are real-analytic, real-symmetric, pairwise distinct, complete,
Hessian-nondegenerate, and satisfy `γα c η = γβ c η` whenever `c.1 = c.2`. -/
theorem uhf_critical_branches_complete_general {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hε : Function.Injective ε₀)
    (hdiag : (orthogonalToUnitary Φ).1ᴴ * h * (orthogonalToUnitary Φ).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let hh := isHermitian_of_orthogonalToUnitary_diag hdiag
    let U := orthogonalToUnitary Φ
    ∃ (ηc : ℝ) (γα γβ : SzZeroConfig Np Nb → ℝ → GrassmannProjector Np Nb),
      0 < ηc ∧
      (∀ c, AnalyticAt ℝ (fun η ↦ (γα c η).1) 0 ∧
            AnalyticAt ℝ (fun η ↦ (γβ c η).1) 0) ∧
      (∀ c, (γα c 0, γβ c 0) =
        (unitaryConjProj U (subsetProjector c.1), unitaryConjProj U (subsetProjector c.2))) ∧
      (∀ c, ∀ η ∈ Set.Ioo (-ηc) ηc,
        matConj (γα c η).1 = (γα c η).1 ∧ matConj (γβ c η).1 = (γβ c η).1) ∧
      (∀ c, c.1 = c.2 → ∀ η ∈ Set.Ioo (-ηc) ηc, γα c η = γβ c η) ∧
      (∀ η ∈ Set.Ioo (-ηc) ηc,
        (∀ c,
          commutator (uhfFockAlpha h V η (γα c η).1 (γβ c η).1) (γα c η).1 = 0 ∧
          commutator (uhfFockBeta h V η (γα c η).1 (γβ c η).1) (γβ c η).1 = 0) ∧
        Function.Injective (fun c ↦ (γα c η, γβ c η)) ∧
        (∀ p : GrassmannProjector Np Nb × GrassmannProjector Np Nb,
          commutator (uhfFockAlpha h V η p.1.1 p.2.1) p.1.1 = 0 →
          commutator (uhfFockBeta h V η p.1.1 p.2.1) p.2.1 = 0 →
          ∃! c, p = (γα c η, γβ c η)) ∧
        (∀ c, LinearMap.ker (uhfHessian h hh V η (γα c η) (γβ c η)) = ⊥)) := by
  intro hh U
  obtain ⟨ηc, γα₀, γβ₀, hηc, hana, h0, hreal, hrhf, hrest⟩ :=
    uhf_critical_branches_complete (Np := Np) (V.transform Φ.1) hε
  let conjCLM := LinearMap.toContinuousLinearMap
    ({ toFun := fun M ↦ U.1 * M * star U.1
       map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c A ↦ by
         rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
           Matrix.smul_mul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)] } :
      Matrix (Fin Nb) (Fin Nb) ℂ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ)
  let γα := fun c η ↦ unitaryConjProj U (γα₀ c η)
  let γβ := fun c η ↦ unitaryConjProj U (γβ₀ c η)
  have hback : ∀ γ : GrassmannProjector Np Nb, U.1ᴴ * (unitaryConjProj U γ).1 * U.1 = γ.1 :=
    fun γ ↦ by rw [coe_unitaryConjProj, unitary_star_mul_conj]
  refine ⟨ηc, γα, γβ, hηc,
    fun c ↦ ⟨(conjCLM.analyticAt _).comp (hana c).1, (conjCLM.analyticAt _).comp (hana c).2⟩,
    fun c ↦ Prod.ext (congrArg (unitaryConjProj U) (congrArg Prod.fst (h0 c)))
      (congrArg (unitaryConjProj U) (congrArg Prod.snd (h0 c))),
    fun c η hη ↦ by
      dsimp only [γα, γβ]; rw [coe_unitaryConjProj, coe_unitaryConjProj]
      dsimp only [U]
      rw [matConj_orthogonalToUnitary_conj Φ, (hreal c η hη).1,
        matConj_orthogonalToUnitary_conj Φ, (hreal c η hη).2]
      exact ⟨rfl, rfl⟩,
    fun c hc η hη ↦ congrArg (unitaryConjProj U) (hrhf c hc η hη), fun η hη ↦ ?_⟩
  obtain ⟨hcrit, hinj, hcomp, hhess⟩ := hrest η hη
  refine ⟨fun c ↦ ?_, fun c₁ c₂ heq ↦ hinj (Prod.ext
      (unitaryConjProj_injective U (congrArg Prod.fst heq))
      (unitaryConjProj_injective U (congrArg Prod.snd heq))), fun p hp1 hp2 ↦ ?_, fun c ↦ ?_⟩
  · have hiff := uhf_critical_equiv_orthogonal Φ h V η (γα c η, γβ c η)
    dsimp only at hiff; rw [hiff, hback, hback, hdiag]; exact hcrit c
  · let p' := (unitaryConjProj U⁻¹ p.1, unitaryConjProj U⁻¹ p.2)
    have hpc := (uhf_critical_equiv_orthogonal Φ h V η p).mp ⟨hp1, hp2⟩
    rw [hdiag, ← coe_unitaryConjProj_inv U p.1, ← coe_unitaryConjProj_inv U p.2] at hpc
    obtain ⟨c, hc, huniq⟩ := hcomp p' hpc.1 hpc.2
    refine ⟨c, Prod.ext ?_ ?_, fun c' hc' ↦ huniq c' (Prod.ext ?_ ?_)⟩
    · simpa [p'] using congrArg (unitaryConjProj U) (congrArg Prod.fst hc)
    · simpa [p'] using congrArg (unitaryConjProj U) (congrArg Prod.snd hc)
    · simpa [p', γα] using congrArg (unitaryConjProj U⁻¹) (congrArg Prod.fst hc')
    · simpa [p', γβ] using congrArg (unitaryConjProj U⁻¹) (congrArg Prod.snd hc')
  · refine uhfHessian_ker_conj_orthogonal Φ hh (hdiag ▸ diagonal_ofReal_isHermitian ε₀) V η
      (γα₀ c η) (γβ₀ c η) ?_
    have heq : ∀ {h₁ h₂ : Matrix (Fin Nb) (Fin Nb) ℂ} (hh₁ : h₁.IsHermitian)
        (hh₂ : h₂.IsHermitian), h₁ = h₂ →
        LinearMap.ker (uhfHessian h₁ hh₁ (V.transform Φ.1) η (γα₀ c η) (γβ₀ c η)) =
          LinearMap.ker (uhfHessian h₂ hh₂ (V.transform Φ.1) η (γα₀ c η) (γβ₀ c η)) := by
      rintro h₁ _ hh₁ hh₂ rfl; rfl
    rw [heq _ (diagonal_ofReal_isHermitian ε₀) hdiag]; exact hhess c

/-- Along the CP-UHF ground-state branch (`gsConfig hNb`), the UHF ground state coincides with a
real-symmetric, Hessian-nondegenerate RHF ground state (`LR_Kahler_v2.tex`, line 767). -/
theorem uhf_gs_rhf_and_real_general {Np Nb : ℕ} (hNb : Np ≤ Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ} (hε : Function.Injective ε₀)
    (hdiag : (orthogonalToUnitary Φ).1ᴴ * h * (orthogonalToUnitary Φ).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let hh := isHermitian_of_orthogonalToUnitary_diag hdiag
    let U := orthogonalToUnitary Φ
    ∃ (ηc : ℝ) (γ : ℝ → GrassmannProjector Np Nb),
      0 < ηc ∧
      AnalyticAt ℝ (fun η ↦ (γ η).1) 0 ∧
      (γ 0).1 = U.1 * (subsetProjector ⟨occBelow Np Nb, card_occBelow hNb⟩).1 * star U.1 ∧
      ∀ η ∈ Set.Ioo (-ηc) ηc,
        matConj (γ η).1 = (γ η).1 ∧
        commutator (rhfFockMatrix h V η (γ η).1) (γ η).1 = 0 ∧
        commutator (uhfFockAlpha h V η (γ η).1 (γ η).1) (γ η).1 = 0 ∧
        commutator (uhfFockBeta h V η (γ η).1 (γ η).1) (γ η).1 = 0 ∧
        LinearMap.ker (uhfHessian h hh V η (γ η) (γ η)) = ⊥ := by
  intro hh U
  obtain ⟨ηc, γα, γβ, hηc, hana, h0, hreal, hrhf, hrest⟩ :=
    uhf_critical_branches_complete_general (Np := Np) h V Φ hε hdiag
  let gs := gsConfig hNb
  have hgs : gs.1 = gs.2 := by rw [show gs = gsConfig hNb from rfl, gsConfig_def]
  refine ⟨ηc, γα gs, hηc, (hana gs).1, ?_, fun η hη ↦ ?_⟩
  · have h0gs := congrArg (fun p ↦ p.1.1) (h0 gs)
    rw [coe_unitaryConjProj] at h0gs; dsimp only at h0gs
    rwa [show gs.1 = ⟨occBelow Np Nb, card_occBelow hNb⟩ from by
      rw [show gs = gsConfig hNb from rfl, gsConfig_def]] at h0gs
  · have heq : γα gs η = γβ gs η := hrhf gs hgs η hη
    obtain ⟨hcrit, _, _, hhess⟩ := hrest η hη
    have hcα : commutator (uhfFockAlpha h V η (γα gs η).1 (γα gs η).1) (γα gs η).1 = 0 := by
      have h1 := (hcrit gs).1; rwa [← heq] at h1
    refine ⟨(hreal gs η hη).1, by rwa [← uhfFockAlpha_diag_eq_rhfFockMatrix], hcα,
      by rw [← uhfFockAlpha_swap]; exact hcα, by have hh_eq := hhess gs; rwa [← heq] at hh_eq⟩

end GeneralRealHermitianLift

end Papers.arxiv_2506_16420
