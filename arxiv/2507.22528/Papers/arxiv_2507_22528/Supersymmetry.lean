module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Tuan Hiep, Khai-Hoan Nguyen-Dang,
   "Supersymmetric Schur polynomials have saturated Newton polytopes", arXiv:2507.22528v2,
   https://arxiv.org/abs/2507.22528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.SchurLittlewoodRichardson
public import PaperLib.Combinatorics.SymmetricFunction.SuperSchur
public import Papers.arxiv_2507_22528.Defs

import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Supersymmetry Cancellation Property, Determinantal Formula, and Linear Independence

This module formalizes the remaining algebraic properties of supersymmetric Schur polynomials
`superSchurPoly k ℓ R lam` stated in Section 1 and Section 2 of
`SuperSchur.tex` (`arXiv:2507.22528v2`):

* **Integer-hull characterization of SNP (L75–76)**:
  `newtonPolytope_eq_integerHull_exponentSupport`.
* **Supersymmetry and the cancellation property (L84–88, L298)**: `cancelSubst`,
  `IsSupersymmetric`, `isSupersymmetric_superHsymm`, and `isSupersymmetric_superSchurPoly`, proving
  simultaneous invariance under `S_k × S_ℓ` together with `f(x_{k-1} = t, y_{ℓ-1} = -t) =
  f(x_{k-1} = 0, y_{ℓ-1} = 0)`.
* **Moens–Van der Jeugt determinantal formula (L294–297)**: `superHsymm`,
  `superSchurPoly_eq_det_superHsymm`, and `superSchurPoly_eq_det_superHsymm_colLen`, expressing
  `S_λ(x, y)` as `det (H_{λ_i + j - i}(x, y))` in terms of
  `H_r(x, y) = ∑_{i=0}^r h_i(x) e_{r-i}(y)`.
* **Stembridge linear independence (L298–300)**:
  `linearIndependent_superSchurPoly_of_isHookPartition` and
  `linearIndependent_superSchurPoly_of_isHookPartition_graded`, proving linear independence of
  `{S_λ(x, y) | λ ∈ H(k, ℓ)}` over any commutative ring `R`.
-/

public section

namespace Papers.arxiv_2507_22528

open Finset MvPolynomial TauCeti

/-! ### Integer-hull identity for Newton polytopes (L75–76) -/

/-- For every multivariate polynomial `f`, its Newton polytope equals the integer hull of its
exponent support (`Newton(f) = \mathrm{integerHull}(\mathrm{Supp}(f))`). -/
theorem newtonPolytope_eq_integerHull_exponentSupport {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) :
    f.newtonPolytope = integerHull f.exponentSupport := by
  rw [MvPolynomial.newtonPolytope_def, integerHull_def]
  congr 1
  ext x
  constructor
  · intro hx
    refine ⟨hx, ?_⟩
    obtain ⟨u, _, rfl⟩ := MvPolynomial.mem_exponentSupport_iff.mp hx
    exact intCast_mem_intPoints (fun i ↦ (u i : ℤ))
  · exact fun hx ↦ hx.1

/-! ### Supersymmetric complete homogeneous polynomials and `y ↦ -y` bridge -/

/-- The supersymmetric complete homogeneous polynomial
`H_m(x, y) = ∑_{i=0}^m h_i(x) e_{m-i}(y)` for `m ≥ 0` and `0` for `m < 0` (`SuperSchur.tex`,
L297). -/
@[expose] noncomputable def superHsymm (k ℓ : ℕ) (R : Type*) [CommSemiring R] (m : ℤ) :
    MvPolynomial (Fin k ⊕ Fin ℓ) R :=
  if 0 ≤ m then
    ∑ p ∈ Finset.antidiagonal m.toNat,
      MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin k) R p.1) *
        MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin ℓ) R p.2)
  else 0

/-- Definitional unfolding of `superHsymm`. -/
theorem superHsymm_def (k ℓ : ℕ) (R : Type*) [CommSemiring R] (m : ℤ) :
    superHsymm k ℓ R m =
      if 0 ≤ m then
        ∑ p ∈ Finset.antidiagonal m.toNat,
          MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin k) R p.1) *
            MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin ℓ) R p.2)
      else 0 := rfl

/-- For negative integer index `m < 0`, `superHsymm k ℓ R m = 0`. -/
@[simp]
theorem superHsymm_of_neg (k ℓ : ℕ) (R : Type*) [CommSemiring R] {m : ℤ} (hm : m < 0) :
    superHsymm k ℓ R m = 0 := by
  rw [superHsymm_def, ite_eq_right (not_le.mpr hm)]

/-- For a natural number index `r : ℕ`, `superHsymm k ℓ R r` expands as
`∑ i ∈ Finset.range (r + 1), h_i(x) e_{r - i}(y)`. -/
theorem superHsymm_natCast (k ℓ : ℕ) (R : Type*) [CommSemiring R] (r : ℕ) :
    superHsymm k ℓ R r =
      ∑ i ∈ Finset.range (r + 1),
        MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin k) R i) *
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin ℓ) R (r - i)) := by
  rw [superHsymm_def, ite_eq_left (Int.natCast_nonneg r), Int.toNat_natCast,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The `R`-algebra endomorphism of `MvPolynomial (Fin k ⊕ Fin ℓ) R` sending `x_i ↦ x_i` and
`y_j ↦ -y_j`. -/
@[expose] noncomputable def negYAlgHom (k ℓ : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin k ⊕ Fin ℓ) R →ₐ[R] MvPolynomial (Fin k ⊕ Fin ℓ) R :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ X (Sum.inl i)) (fun j ↦ -X (Sum.inr j)))

@[simp]
private theorem negYAlgHom_X_inl (k ℓ : ℕ) (R : Type*) [CommRing R] (i : Fin k) :
    negYAlgHom k ℓ R (X (Sum.inl i)) = X (Sum.inl i) := by
  simp [negYAlgHom]

@[simp]
private theorem negYAlgHom_X_inr (k ℓ : ℕ) (R : Type*) [CommRing R] (j : Fin ℓ) :
    negYAlgHom k ℓ R (X (Sum.inr j)) = -X (Sum.inr j) := by
  simp [negYAlgHom]

private theorem negYAlgHom_involutive (k ℓ : ℕ) (R : Type*) [CommRing R]
    (p : MvPolynomial (Fin k ⊕ Fin ℓ) R) :
    negYAlgHom k ℓ R (negYAlgHom k ℓ R p) = p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p x hp =>
    rcases x with i | j <;> simp [hp]

/-- The `R`-algebra involution `x_i ↦ x_i`, `y_j ↦ -y_j` on `MvPolynomial (Fin k ⊕ Fin ℓ) R`. -/
@[expose] noncomputable def negYAlgEquiv (k ℓ : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin k ⊕ Fin ℓ) R ≃ₐ[R] MvPolynomial (Fin k ⊕ Fin ℓ) R :=
  AlgEquiv.ofAlgHom (negYAlgHom k ℓ R) (negYAlgHom k ℓ R)
    (MvPolynomial.algHom_ext fun x ↦ by rcases x with i | j <;> simp)
    (MvPolynomial.algHom_ext fun x ↦ by rcases x with i | j <;> simp)

@[simp]
theorem negYAlgEquiv_apply (k ℓ : ℕ) (R : Type*) [CommRing R]
    (x : MvPolynomial (Fin k ⊕ Fin ℓ) R) :
    negYAlgEquiv k ℓ R x = negYAlgHom k ℓ R x := rfl

private lemma negYAlgHom_rename_inl {k ℓ : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin k) R) :
    negYAlgHom k ℓ R (MvPolynomial.rename Sum.inl f) = MvPolynomial.rename Sum.inl f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma negYAlgHom_rename_inr_of_isHomogeneous {k ℓ d : ℕ} {R : Type*} [CommRing R]
    {g : MvPolynomial (Fin ℓ) R} (hg : g.IsHomogeneous d) :
    negYAlgHom k ℓ R (MvPolynomial.rename Sum.inr g) =
      (-1 : R) ^ d • MvPolynomial.rename Sum.inr g := by
  have hmon : ∀ (u : Fin ℓ →₀ ℕ) (c : R),
      negYAlgHom k ℓ R (MvPolynomial.rename Sum.inr (monomial u c)) =
        (-1 : R) ^ ((Finsupp.weight 1) u) • MvPolynomial.rename Sum.inr (monomial u c) := by
    intro u c
    induction u using Finsupp.induction generalizing c with
    | zero =>
      simp [negYAlgHom]
    | single_add j b u' _ _ ih =>
      have hsplit : (MvPolynomial.rename (Sum.inr : Fin ℓ → Fin k ⊕ Fin ℓ))
          (monomial (Finsupp.single j b + u') c) =
          X (Sum.inr j) ^ b *
            (MvPolynomial.rename (Sum.inr : Fin ℓ → Fin k ⊕ Fin ℓ)) (monomial u' c) := by
        rw [← one_mul c, ← monomial_mul_monomial, map_mul, MvPolynomial.rename_monomial,
          Finsupp.mapDomain_single, ← X_pow_eq_monomial]
        simp only [one_mul]
      rw [hsplit, map_mul, map_pow, negYAlgHom_X_inr, ih c,
        map_add (Finsupp.weight 1), Finsupp.weight_single, smul_eq_mul, Pi.one_apply, mul_one,
        pow_add]
      simp only [smul_eq_C_mul, map_mul, map_pow, map_neg, map_one]
      ring
  conv_lhs => rw [g.as_sum, map_sum, map_sum]
  conv_rhs => rw [g.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [hmon, hg (MvPolynomial.mem_support_iff.mp hu)]

/-- Under `y_j ↦ -y_j`, `superHsymm k ℓ R m` corresponds to `superSpec R k ℓ` applied to the
integer-indexed complete homogeneous symmetric function `stableHsymmInt R m`. -/
theorem negYAlgEquiv_superHsymm (k ℓ : ℕ) (R : Type*) [CommRing R] (m : ℤ) :
    negYAlgEquiv k ℓ R (superHsymm k ℓ R m) =
      TauCeti.SymmetricFunction.superSpec R k ℓ (SymmetricFunction.stableHsymmInt R m) := by
  change negYAlgHom k ℓ R (superHsymm k ℓ R m) = _
  rw [superHsymm_def, SymmetricFunction.stableHsymmInt_def]
  split_ifs with hm
  · rw [TauCeti.SymmetricFunction.superSpec_of_stableHsymm, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, negYAlgHom_rename_inl,
      negYAlgHom_rename_inr_of_isHomogeneous (MvPolynomial.isHomogeneous_esymm p.2),
      mul_smul_comm]
  · simp

/-- Under `y_j ↦ -y_j`, `superSchurPoly k ℓ R (YoungDiagram.ofPartition lam)` corresponds to
`superSpec R k ℓ` applied to `stableSchur R lam`. -/
theorem negYAlgEquiv_superSchurPoly (k ℓ : ℕ) (R : Type*) [CommRing R] {n : ℕ}
    (lam : n.Partition) :
    negYAlgEquiv k ℓ R (superSchurPoly k ℓ R (YoungDiagram.ofPartition lam)) =
      TauCeti.SymmetricFunction.superSpec R k ℓ
        (DirectSum.of _ n (TauCeti.stableSchur R lam)) := by
  change negYAlgHom k ℓ R (superSchurPoly k ℓ R (YoungDiagram.ofPartition lam)) = _
  rw [superSchurPoly_eq_sum_schur_mul_skewSchur,
    TauCeti.SymmetricFunction.superSpec_of_stableSchur, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hcard_t :
      (YoungDiagram.ofPartition lam).transpose.card - μ.transpose.card =
        (YoungDiagram.ofPartition lam).card - μ.card := by
    rw [YoungDiagram.card_transpose, YoungDiagram.card_transpose]
  have hhom :
      (TauCeti.skewSchurPoly ℓ R μ.transpose (YoungDiagram.ofPartition lam).transpose).IsHomogeneous
        ((YoungDiagram.ofPartition lam).card - μ.card) := by
    rw [← hcard_t]
    exact TauCeti.isHomogeneous_skewSchurPoly
  rw [map_mul, negYAlgHom_rename_inl, negYAlgHom_rename_inr_of_isHomogeneous hhom,
    mul_smul_comm]

/-! ### Moens–Van der Jeugt determinantal formula (`SuperSchur.tex`, L294–297) -/

/-- **Moens–Van der Jeugt determinantal formula (L294–297)**: for any commutative ring `R`, any
Young diagram `lam`, and any `r ≥ lam.colLen 0`,
`S_λ(x, y) = det (H_{λ_i + j - i}(x, y))_{0 ≤ i, j < r}`. -/
theorem superSchurPoly_eq_det_superHsymm (k ℓ : ℕ) (R : Type*) [CommRing R] (lam : YoungDiagram)
    {r : ℕ} (hr : lam.colLen 0 ≤ r) :
    superSchurPoly k ℓ R lam =
      (Matrix.of fun i j : Fin r ↦
        superHsymm k ℓ R ((lam.rowLen i.1 : ℤ) - (i.1 : ℕ) + (j.1 : ℕ))).det := by
  let n := lam.card
  let μ : n.Partition := lam.toPartition rfl
  have hof : YoungDiagram.ofPartition μ = lam := YoungDiagram.ofPartition_toPartition rfl
  have hparts : μ.parts.card ≤ r := by
    simpa [μ, hof] using hr
  have hjt := SymmetricFunction.of_stableSchur_eq_det_stableHsymmInt (R := R) μ hparts
  let φ : TauCeti.SymmetricFunction R →+* MvPolynomial (Fin k ⊕ Fin ℓ) R :=
    (negYAlgEquiv k ℓ R).symm.toRingHom.comp (TauCeti.SymmetricFunction.superSpec R k ℓ).toRingHom
  have hmap := congrArg φ hjt
  rw [RingHom.map_det] at hmap
  have hlhs : φ (DirectSum.of _ n (TauCeti.stableSchur R μ)) = superSchurPoly k ℓ R lam := by
    change (negYAlgEquiv k ℓ R).symm
        (TauCeti.SymmetricFunction.superSpec R k ℓ
          (DirectSum.of _ n (TauCeti.stableSchur R μ))) = _
    rw [← negYAlgEquiv_superSchurPoly, AlgEquiv.symm_apply_apply, hof]
  rw [hlhs] at hmap
  refine hmap.trans (congrArg Matrix.det (Matrix.ext fun i j ↦ ?_))
  simp only [Matrix.of_apply]
  change (negYAlgEquiv k ℓ R).symm
      (TauCeti.SymmetricFunction.superSpec R k ℓ
        (SymmetricFunction.stableHsymmInt R
          (((YoungDiagram.ofPartition μ).rowLen i.1 : ℤ) - (i.1 : ℕ) + (j.1 : ℕ)))) = _
  rw [← negYAlgEquiv_superHsymm, AlgEquiv.symm_apply_apply, hof]

/-- Exact `ℓ(λ) × ℓ(λ)` Moens–Van der Jeugt determinant (`r = lam.colLen 0`, L295). -/
theorem superSchurPoly_eq_det_superHsymm_colLen (k ℓ : ℕ) (R : Type*) [CommRing R]
    (lam : YoungDiagram) :
    superSchurPoly k ℓ R lam =
      (Matrix.of fun i j : Fin (lam.colLen 0) ↦
        superHsymm k ℓ R ((lam.rowLen i.1 : ℤ) - (i.1 : ℕ) + (j.1 : ℕ))).det :=
  superSchurPoly_eq_det_superHsymm k ℓ R lam le_rfl

/-! ### Cancellation property and supersymmetry (`SuperSchur.tex`, L84–88, L298) -/

/-- Variable substitution setting `x_{k - 1} = t` and `y_{ℓ - 1} = -t` while leaving all other
variables `x_0, …, x_{k - 2}` and `y_0, …, y_{ℓ - 2}` unchanged (`0 < k`, `0 < ℓ`). -/
@[expose] noncomputable def cancelSubst {k ℓ : ℕ} {R : Type*} [CommRing R]
    (t : MvPolynomial (Fin k ⊕ Fin ℓ) R) :
    Fin k ⊕ Fin ℓ → MvPolynomial (Fin k ⊕ Fin ℓ) R
  | Sum.inl i => if i.1 = k - 1 then t else X (Sum.inl i)
  | Sum.inr j => if j.1 = ℓ - 1 then -t else X (Sum.inr j)

/-- A polynomial `f : MvPolynomial (Fin k ⊕ Fin ℓ) R` is **supersymmetric** (`SuperSchur.tex`,
L87–88) if it is invariant under permutations of the `x`-variables, invariant under permutations of
the `y`-variables, and satisfies the cancellation property `f(x_{k-1} = t, y_{ℓ-1} = -t) =
f(x_{k-1} = 0, y_{ℓ-1} = 0)`. -/
def IsSupersymmetric {k ℓ : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin k ⊕ Fin ℓ) R) : Prop :=
  (∀ π : Equiv.Perm (Fin k),
    MvPolynomial.rename (Equiv.sumCongr π (.refl (Fin ℓ))) f = f) ∧
  (∀ τ : Equiv.Perm (Fin ℓ),
    MvPolynomial.rename (Equiv.sumCongr (.refl (Fin k)) τ) f = f) ∧
  (∀ (_ : 0 < k) (_ : 0 < ℓ) (t : MvPolynomial (Fin k ⊕ Fin ℓ) R),
    MvPolynomial.aeval (cancelSubst t) f =
      MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R)) f)

private lemma seriesH_aeval_specialization {m : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (ψ : Fin m → A) :
    TauCeti.SymmetricFunction.seriesH
        ((MvPolynomial.aeval ψ).comp (TauCeti.SymmetricFunction.specialization R m)) =
      ∏ i : Fin m, PowerSeries.mk fun n ↦ ψ i ^ n := by
  have hmk :
      TauCeti.SymmetricFunction.seriesH
          ((MvPolynomial.aeval ψ).comp (TauCeti.SymmetricFunction.specialization R m)) =
        PowerSeries.mk fun n ↦ MvPolynomial.aeval ψ (MvPolynomial.hsymm (Fin m) R n) := by
    ext n
    have hsp := SymmetricFunction.specialization_stableHsymmInt (R := R) m (n : ℤ)
    rw [SymmetricFunction.stableHsymmInt_natCast, TauCeti.hsymmInt_natCast] at hsp
    simp [TauCeti.SymmetricFunction.coeff_seriesH, hsp]
  rw [hmk, TauCeti.mk_aeval_hsymm_eq_prod_mk_pow]

private lemma one_sub_C_mul_X_mul_mk_pow {A : Type*} [CommRing A] (t : A) :
    (1 - PowerSeries.C t * PowerSeries.X) * (PowerSeries.mk fun n ↦ t ^ n) = 1 := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), mul_assoc, PowerSeries.coeff_C_mul,
      ← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk, pow_succ']
    exact sub_self _

private lemma seriesH_cancel_step {m : ℕ} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (hm : 0 < m) (f : Fin m → A) (t : A) :
    (1 - PowerSeries.C t * PowerSeries.X) *
        TauCeti.SymmetricFunction.seriesH
          ((MvPolynomial.aeval (fun i ↦ if i.1 = m - 1 then t else f i)).comp
            (TauCeti.SymmetricFunction.specialization R m)) =
      TauCeti.SymmetricFunction.seriesH
        ((MvPolynomial.aeval (fun i ↦ if i.1 = m - 1 then 0 else f i)).comp
          (TauCeti.SymmetricFunction.specialization R m)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [seriesH_aeval_specialization, seriesH_aeval_specialization,
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hcast :
      (∏ i : Fin d, PowerSeries.mk fun n ↦
          (if (i.castSucc : Fin (d + 1)).1 = d + 1 - 1 then t else f i.castSucc) ^ n) =
        ∏ i : Fin d, PowerSeries.mk fun n ↦
          (if (i.castSucc : Fin (d + 1)).1 = d + 1 - 1 then 0 else f i.castSucc) ^ n := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : (i.castSucc : Fin (d + 1)).1 ≠ d + 1 - 1 := by simp; omega
    simp only [hne, ↓reduceIte]
  have hlast_t :
      (PowerSeries.mk fun n ↦
          (if (Fin.last d : Fin (d + 1)).1 = d + 1 - 1 then t else f (Fin.last d)) ^ n) =
        PowerSeries.mk fun n ↦ t ^ n := by
    simp
  have hlast_0 :
      (PowerSeries.mk fun n ↦
          (if (Fin.last d : Fin (d + 1)).1 = d + 1 - 1 then (0 : A) else f (Fin.last d)) ^ n) =
        1 := by
    ext n
    cases n <;> simp
  rw [hcast, hlast_t, hlast_0, mul_one, ← mul_assoc, mul_comm (1 - PowerSeries.C t * PowerSeries.X),
    mul_assoc, one_sub_C_mul_X_mul_mk_pow, mul_one]

private lemma superHsymm_cancel_last {k ℓ : ℕ} {R : Type*} [CommRing R] (hk : 0 < k) (hℓ : 0 < ℓ)
    (t : MvPolynomial (Fin k ⊕ Fin ℓ) R) (m : ℤ) :
    MvPolynomial.aeval (cancelSubst t) (superHsymm k ℓ R m) =
      MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R))
        (superHsymm k ℓ R m) := by
  by_cases hm : 0 ≤ m
  · let ψ_t : MvPolynomial (Fin k ⊕ Fin ℓ) R →ₐ[R] MvPolynomial (Fin k ⊕ Fin ℓ) R :=
      (MvPolynomial.aeval (cancelSubst t)).comp (negYAlgHom k ℓ R)
    let ψ_0 : MvPolynomial (Fin k ⊕ Fin ℓ) R →ₐ[R] MvPolynomial (Fin k ⊕ Fin ℓ) R :=
      (MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R))).comp
        (negYAlgHom k ℓ R)
    let fX : Fin k → MvPolynomial (Fin k ⊕ Fin ℓ) R := fun i ↦ X (Sum.inl i)
    let fY : Fin ℓ → MvPolynomial (Fin k ⊕ Fin ℓ) R := fun j ↦ -X (Sum.inr j)
    let fX_t : Fin k → MvPolynomial (Fin k ⊕ Fin ℓ) R :=
      fun i ↦ if i.1 = k - 1 then t else fX i
    let fX_0 : Fin k → MvPolynomial (Fin k ⊕ Fin ℓ) R :=
      fun i ↦ if i.1 = k - 1 then 0 else fX i
    let fY_t : Fin ℓ → MvPolynomial (Fin k ⊕ Fin ℓ) R :=
      fun j ↦ if j.1 = ℓ - 1 then t else fY j
    let fY_0 : Fin ℓ → MvPolynomial (Fin k ⊕ Fin ℓ) R :=
      fun j ↦ if j.1 = ℓ - 1 then 0 else fY j
    have hcompX_t :
        ψ_t.comp ((MvPolynomial.rename Sum.inl).comp
            (TauCeti.SymmetricFunction.specialization R k)) =
          (MvPolynomial.aeval fX_t).comp (TauCeti.SymmetricFunction.specialization R k) := by
      refine (AlgHom.comp_assoc _ _ _).symm.trans ?_
      congr 1
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp [ψ_t, fX_t, fX, cancelSubst]
    have hcompX_0 :
        ψ_0.comp ((MvPolynomial.rename Sum.inl).comp
            (TauCeti.SymmetricFunction.specialization R k)) =
          (MvPolynomial.aeval fX_0).comp (TauCeti.SymmetricFunction.specialization R k) := by
      refine (AlgHom.comp_assoc _ _ _).symm.trans ?_
      congr 1
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp [ψ_0, fX_0, fX, cancelSubst]
    have hcompY_t :
        ψ_t.comp ((MvPolynomial.rename Sum.inr).comp
            (TauCeti.SymmetricFunction.specialization R ℓ)) =
          (MvPolynomial.aeval fY_t).comp (TauCeti.SymmetricFunction.specialization R ℓ) := by
      refine (AlgHom.comp_assoc _ _ _).symm.trans ?_
      congr 1
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, ψ_t, negYAlgHom_X_inr, map_neg,
        MvPolynomial.aeval_X, fY_t, fY, cancelSubst]
      split_ifs <;> simp
    have hcompY_0 :
        ψ_0.comp ((MvPolynomial.rename Sum.inr).comp
            (TauCeti.SymmetricFunction.specialization R ℓ)) =
          (MvPolynomial.aeval fY_0).comp (TauCeti.SymmetricFunction.specialization R ℓ) := by
      refine (AlgHom.comp_assoc _ _ _).symm.trans ?_
      congr 1
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, ψ_0, negYAlgHom_X_inr, map_neg,
        MvPolynomial.aeval_X, fY_0, fY, cancelSubst]
      split_ifs <;> simp
    have hseries_rel (ψ : MvPolynomial (Fin k ⊕ Fin ℓ) R →ₐ[R] MvPolynomial (Fin k ⊕ Fin ℓ) R) :
        TauCeti.SymmetricFunction.seriesH (ψ.comp (TauCeti.SymmetricFunction.superSpec R k ℓ)) *
            TauCeti.SymmetricFunction.seriesH
              (ψ.comp ((MvPolynomial.rename Sum.inr).comp
                (TauCeti.SymmetricFunction.specialization R ℓ))) =
          TauCeti.SymmetricFunction.seriesH
            (ψ.comp ((MvPolynomial.rename Sum.inl).comp
              (TauCeti.SymmetricFunction.specialization R k))) := by
      refine PowerSeries.ext_iff.mpr fun n ↦ ?_
      simp only [PowerSeries.coeff_mul, TauCeti.SymmetricFunction.coeff_seriesH, AlgHom.comp_apply]
      have hcomm :
          (∑ p ∈ Finset.antidiagonal n,
              ψ (TauCeti.SymmetricFunction.superSpec R k ℓ
                (DirectSum.of _ p.1 (TauCeti.stableHsymm R p.1))) *
              ψ ((MvPolynomial.rename Sum.inr) (TauCeti.SymmetricFunction.specialization R ℓ
                (DirectSum.of _ p.2 (TauCeti.stableHsymm R p.2))))) =
            ψ (∑ p ∈ Finset.antidiagonal n,
              TauCeti.SymmetricFunction.superSpec R k ℓ
                (DirectSum.of _ p.1 (TauCeti.stableHsymm R p.1)) *
              (MvPolynomial.rename Sum.inr) (TauCeti.SymmetricFunction.specialization R ℓ
                (DirectSum.of _ p.2 (TauCeti.stableHsymm R p.2)))) := by
        simp [map_sum, map_mul]
      rw [hcomm]
      have hprod := congrArg (PowerSeries.coeff n)
        (TauCeti.SymmetricFunction.seriesH_plethysmAdd
          (TauCeti.SymmetricFunction.superSpec R k ℓ)
          ((MvPolynomial.rename Sum.inr).comp (TauCeti.SymmetricFunction.specialization R ℓ)))
      rw [TauCeti.SymmetricFunction.superSpec_def,
        TauCeti.SymmetricFunction.plethysmAdd_plethysmSub_cancel,
        ← TauCeti.SymmetricFunction.superSpec_def] at hprod
      simp only [PowerSeries.coeff_mul, TauCeti.SymmetricFunction.coeff_seriesH,
        AlgHom.comp_apply] at hprod
      exact (congrArg ψ hprod).symm
    have hstepX := seriesH_cancel_step (R := R) hk fX t
    have hstepY := seriesH_cancel_step (R := R) hℓ fY t
    change (1 - PowerSeries.C t * PowerSeries.X) *
        TauCeti.SymmetricFunction.seriesH
          ((MvPolynomial.aeval fX_t).comp (TauCeti.SymmetricFunction.specialization R k)) =
      TauCeti.SymmetricFunction.seriesH
        ((MvPolynomial.aeval fX_0).comp (TauCeti.SymmetricFunction.specialization R k)) at hstepX
    change (1 - PowerSeries.C t * PowerSeries.X) *
        TauCeti.SymmetricFunction.seriesH
          ((MvPolynomial.aeval fY_t).comp (TauCeti.SymmetricFunction.specialization R ℓ)) =
      TauCeti.SymmetricFunction.seriesH
        ((MvPolynomial.aeval fY_0).comp (TauCeti.SymmetricFunction.specialization R ℓ)) at hstepY
    rw [← hcompX_t, ← hcompX_0] at hstepX
    rw [← hcompY_t, ← hcompY_0] at hstepY
    have hmul :
        TauCeti.SymmetricFunction.seriesH (ψ_t.comp (TauCeti.SymmetricFunction.superSpec R k ℓ)) *
            TauCeti.SymmetricFunction.seriesH
              (ψ_0.comp ((MvPolynomial.rename Sum.inr).comp
                (TauCeti.SymmetricFunction.specialization R ℓ))) =
          TauCeti.SymmetricFunction.seriesH (ψ_0.comp (TauCeti.SymmetricFunction.superSpec R k ℓ)) *
            TauCeti.SymmetricFunction.seriesH
              (ψ_0.comp ((MvPolynomial.rename Sum.inr).comp
                (TauCeti.SymmetricFunction.specialization R ℓ))) := by
      calc
        TauCeti.SymmetricFunction.seriesH (ψ_t.comp (TauCeti.SymmetricFunction.superSpec R k ℓ)) *
            TauCeti.SymmetricFunction.seriesH
              (ψ_0.comp ((MvPolynomial.rename Sum.inr).comp
                (TauCeti.SymmetricFunction.specialization R ℓ)))
          = TauCeti.SymmetricFunction.seriesH
              (ψ_t.comp (TauCeti.SymmetricFunction.superSpec R k ℓ)) *
              ((1 - PowerSeries.C t * PowerSeries.X) *
                TauCeti.SymmetricFunction.seriesH
                  (ψ_t.comp ((MvPolynomial.rename Sum.inr).comp
                    (TauCeti.SymmetricFunction.specialization R ℓ)))) := by
            rw [hstepY]
        _ = (1 - PowerSeries.C t * PowerSeries.X) *
              (TauCeti.SymmetricFunction.seriesH
                  (ψ_t.comp (TauCeti.SymmetricFunction.superSpec R k ℓ)) *
                TauCeti.SymmetricFunction.seriesH
                  (ψ_t.comp ((MvPolynomial.rename Sum.inr).comp
                    (TauCeti.SymmetricFunction.specialization R ℓ)))) := by
            ring
        _ = (1 - PowerSeries.C t * PowerSeries.X) *
              TauCeti.SymmetricFunction.seriesH
                (ψ_t.comp ((MvPolynomial.rename Sum.inl).comp
                  (TauCeti.SymmetricFunction.specialization R k))) := by
            rw [hseries_rel ψ_t]
        _ = TauCeti.SymmetricFunction.seriesH
              (ψ_0.comp ((MvPolynomial.rename Sum.inl).comp
                (TauCeti.SymmetricFunction.specialization R k))) := hstepX
        _ = TauCeti.SymmetricFunction.seriesH
              (ψ_0.comp (TauCeti.SymmetricFunction.superSpec R k ℓ)) *
              TauCeti.SymmetricFunction.seriesH
                (ψ_0.comp ((MvPolynomial.rename Sum.inr).comp
                  (TauCeti.SymmetricFunction.specialization R ℓ))) :=
            (hseries_rel ψ_0).symm
    have hunit := TauCeti.SymmetricFunction.isUnit_seriesH
      (ψ_0.comp ((MvPolynomial.rename Sum.inr).comp
        (TauCeti.SymmetricFunction.specialization R ℓ)))
    have hseries_eq := hunit.mul_right_cancel hmul
    have hcoeff := congrArg (PowerSeries.coeff m.toNat) hseries_eq
    simp only [TauCeti.SymmetricFunction.coeff_seriesH, AlgHom.comp_apply] at hcoeff
    have hbridge_t :
        ψ_t (TauCeti.SymmetricFunction.superSpec R k ℓ
          (DirectSum.of _ m.toNat (TauCeti.stableHsymm R m.toNat))) =
        MvPolynomial.aeval (cancelSubst t) (superHsymm k ℓ R m) := by
      have h1 :
          negYAlgHom k ℓ R (superHsymm k ℓ R m) =
            TauCeti.SymmetricFunction.superSpec R k ℓ
              (DirectSum.of _ m.toNat (TauCeti.stableHsymm R m.toNat)) := by
        rw [← negYAlgEquiv_apply, negYAlgEquiv_superHsymm,
          SymmetricFunction.stableHsymmInt_of_nonneg hm]
      rw [← h1]
      exact congrArg (MvPolynomial.aeval (cancelSubst t))
        (negYAlgHom_involutive k ℓ R (superHsymm k ℓ R m))
    have hbridge_0 :
        ψ_0 (TauCeti.SymmetricFunction.superSpec R k ℓ
          (DirectSum.of _ m.toNat (TauCeti.stableHsymm R m.toNat))) =
        MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R))
          (superHsymm k ℓ R m) := by
      have h1 :
          negYAlgHom k ℓ R (superHsymm k ℓ R m) =
            TauCeti.SymmetricFunction.superSpec R k ℓ
              (DirectSum.of _ m.toNat (TauCeti.stableHsymm R m.toNat)) := by
        rw [← negYAlgEquiv_apply, negYAlgEquiv_superHsymm,
          SymmetricFunction.stableHsymmInt_of_nonneg hm]
      rw [← h1]
      exact congrArg (MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R)))
        (negYAlgHom_involutive k ℓ R (superHsymm k ℓ R m))
    rwa [hbridge_t, hbridge_0] at hcoeff
  · simp [superHsymm_of_neg k ℓ R (not_le.mp hm)]

/-- Every `superHsymm k ℓ R m` is supersymmetric (`SuperSchur.tex`, L298). -/
theorem isSupersymmetric_superHsymm (k ℓ : ℕ) (R : Type*) [CommRing R] (m : ℤ) :
    IsSupersymmetric (superHsymm k ℓ R m) := by
  refine ⟨fun π ↦ ?_, fun τ ↦ ?_, fun hk hℓ t ↦ superHsymm_cancel_last hk hℓ t m⟩
  · rw [superHsymm_def]
    split_ifs with hm
    · rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
      have h1 : (⇑(Equiv.sumCongr π (Equiv.refl (Fin ℓ))) ∘ Sum.inl :
          Fin k → Fin k ⊕ Fin ℓ) = Sum.inl ∘ ⇑π := rfl
      have h2 : (⇑(Equiv.sumCongr π (Equiv.refl (Fin ℓ))) ∘ Sum.inr :
          Fin ℓ → Fin k ⊕ Fin ℓ) = Sum.inr := rfl
      rw [h1, h2, ← MvPolynomial.rename_rename, MvPolynomial.hsymm_isSymmetric (Fin k) R p.1 π]
    · simp
  · rw [superHsymm_def]
    split_ifs with hm
    · rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
      have h1 : (⇑(Equiv.sumCongr (Equiv.refl (Fin k)) τ) ∘ Sum.inl :
          Fin k → Fin k ⊕ Fin ℓ) = Sum.inl := rfl
      have h2 : (⇑(Equiv.sumCongr (Equiv.refl (Fin k)) τ) ∘ Sum.inr :
          Fin ℓ → Fin k ⊕ Fin ℓ) = Sum.inr ∘ ⇑τ := rfl
      rw [h1, h2, ← MvPolynomial.rename_rename, MvPolynomial.esymm_isSymmetric (Fin ℓ) R p.2 τ]
    · simp

/-- **Supersymmetry of `S_λ(x, y)` (`SuperSchur.tex`, L87–88, L298)**: for every commutative ring
`R` and every Young diagram `lam`, `superSchurPoly k ℓ R lam` is symmetric in `x`, symmetric in
`y`, and satisfies the cancellation property `S_λ(x_{k-1} = t, y_{ℓ-1} = -t) =
S_λ(x_{k-1} = 0, y_{ℓ-1} = 0)`. -/
theorem isSupersymmetric_superSchurPoly (k ℓ : ℕ) (R : Type*) [CommRing R] (lam : YoungDiagram) :
    IsSupersymmetric (superSchurPoly k ℓ R lam) := by
  refine ⟨isSymmetric_superSchurPoly_left k ℓ R lam,
    isSymmetric_superSchurPoly_right k ℓ R lam, fun hk hℓ t ↦ ?_⟩
  rw [superSchurPoly_eq_det_superHsymm_colLen]
  let M : Matrix (Fin (lam.colLen 0)) (Fin (lam.colLen 0)) (MvPolynomial (Fin k ⊕ Fin ℓ) R) :=
    Matrix.of fun i j ↦ superHsymm k ℓ R ((lam.rowLen i.1 : ℤ) - (i.1 : ℕ) + (j.1 : ℕ))
  have h1 : MvPolynomial.aeval (cancelSubst t) M.det =
      ((MvPolynomial.aeval (cancelSubst t)).toRingHom.mapMatrix M).det :=
    RingHom.map_det (MvPolynomial.aeval (cancelSubst t)).toRingHom M
  have h2 :
      MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R)) M.det =
        ((MvPolynomial.aeval
          (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R))).toRingHom.mapMatrix M).det :=
    RingHom.map_det
      (MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R))).toRingHom M
  rw [h1, h2]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  exact superHsymm_cancel_last hk hℓ t _

/-! ### Stembridge linear independence (`SuperSchur.tex`, L298–300) -/

/-- **Stembridge linear independence at fixed degree (L298–300)**: over any commutative ring `R`,
the supersymmetric Schur polynomials `{superSchurPoly k ℓ R lam | lam.IsHookPartition k ℓ,
lam.card = n}` are linearly independent over `R`. -/
theorem linearIndependent_superSchurPoly_of_isHookPartition (k ℓ n : ℕ) (R : Type*)
    [CommRing R] :
    LinearIndependent R
      (fun lam : {lam : YoungDiagram // lam.IsHookPartition k ℓ ∧ lam.card = n} ↦
        superSchurPoly k ℓ R lam.1) := by
  let toPart : {lam : YoungDiagram // lam.IsHookPartition k ℓ ∧ lam.card = n} →
      {μ : n.Partition // (YoungDiagram.ofPartition μ).InHook k ℓ} :=
    fun lam ↦ ⟨lam.1.toPartition lam.2.2, by
      rw [YoungDiagram.ofPartition_toPartition lam.2.2, YoungDiagram.inHook_iff]
      exact YoungDiagram.isHookPartition_iff_notMem.mp lam.2.1⟩
  have hinj : Function.Injective toPart := by
    intro lam₁ lam₂ h
    have hval := congrArg (fun x ↦ YoungDiagram.ofPartition x.1) h
    dsimp only [toPart] at hval
    rw [YoungDiagram.ofPartition_toPartition lam₁.2.2,
      YoungDiagram.ofPartition_toPartition lam₂.2.2] at hval
    exact Subtype.ext hval
  have hli :=
    (TauCeti.SymmetricFunction.linearIndependent_superSpec_stableSchur_inHook R k ℓ n).comp
      toPart hinj
  have hmap := hli.map' ((negYAlgEquiv k ℓ R).symm.toLinearEquiv.toLinearMap)
    (LinearEquiv.ker _)
  convert hmap using 1
  funext lam
  dsimp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, AlgEquiv.toLinearEquiv_apply,
    toPart]
  rw [← negYAlgEquiv_superSchurPoly, YoungDiagram.ofPartition_toPartition]
  exact (AlgEquiv.symm_apply_apply (negYAlgEquiv k ℓ R) _).symm

/-- **Stembridge graded linear independence (L298–300)**: over any commutative ring `R`, the entire
family `{superSchurPoly k ℓ R lam | lam.IsHookPartition k ℓ}` of supersymmetric Schur polynomials
indexed by `(k, ℓ)`-hook Young diagrams is linearly independent over `R`. -/
theorem linearIndependent_superSchurPoly_of_isHookPartition_graded (k ℓ : ℕ) (R : Type*)
    [CommRing R] :
    LinearIndependent R
      (fun lam : {lam : YoungDiagram // lam.IsHookPartition k ℓ} ↦
        superSchurPoly k ℓ R lam.1) := by
  let toPart : {lam : YoungDiagram // lam.IsHookPartition k ℓ} →
      Σ n : ℕ, {μ : n.Partition // (YoungDiagram.ofPartition μ).InHook k ℓ} :=
    fun lam ↦ ⟨lam.1.card, ⟨lam.1.toPartition rfl, by
      rw [YoungDiagram.ofPartition_toPartition rfl, YoungDiagram.inHook_iff]
      exact YoungDiagram.isHookPartition_iff_notMem.mp lam.2⟩⟩
  have hinj : Function.Injective toPart := by
    intro lam₁ lam₂ h
    have hval := congrArg (fun p ↦ YoungDiagram.ofPartition p.2.1) h
    dsimp only [toPart] at hval
    rw [YoungDiagram.ofPartition_toPartition rfl, YoungDiagram.ofPartition_toPartition rfl] at hval
    exact Subtype.ext hval
  have hli :=
    (TauCeti.SymmetricFunction.linearIndependent_superSpec_stableSchur_inHook_graded R k ℓ).comp
      toPart hinj
  have hmap := hli.map' ((negYAlgEquiv k ℓ R).symm.toLinearEquiv.toLinearMap)
    (LinearEquiv.ker _)
  convert hmap using 1
  funext lam
  dsimp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, AlgEquiv.toLinearEquiv_apply,
    toPart]
  rw [← negYAlgEquiv_superSchurPoly, YoungDiagram.ofPartition_toPartition]
  exact (AlgEquiv.symm_apply_apply (negYAlgEquiv k ℓ R) _).symm

/-- Applying `cancelSubst t` on `Sum.inl i` replaces `i = k - 1` by `t` and leaves others fixed. -/
theorem cancelSubst_inl {k ℓ : ℕ} {R : Type*} [CommRing R]
    (t : MvPolynomial (Fin k ⊕ Fin ℓ) R) (i : Fin k) :
    cancelSubst t (Sum.inl i) = if i.1 = k - 1 then t else X (Sum.inl i) := rfl

/-- Applying `cancelSubst t` on `Sum.inr j` replaces `j = ℓ - 1` by `-t` and leaves others fixed. -/
theorem cancelSubst_inr {k ℓ : ℕ} {R : Type*} [CommRing R]
    (t : MvPolynomial (Fin k ⊕ Fin ℓ) R) (j : Fin ℓ) :
    cancelSubst t (Sum.inr j) = if j.1 = ℓ - 1 then -t else X (Sum.inr j) := rfl

/-- Characterization of `IsSupersymmetric f` by left/right permutation invariance and the
cancellation identity. -/
theorem isSupersymmetric_iff {k ℓ : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin k ⊕ Fin ℓ) R) :
    IsSupersymmetric f ↔
      (∀ π : Equiv.Perm (Fin k),
        MvPolynomial.rename (Equiv.sumCongr π (.refl (Fin ℓ))) f = f) ∧
      (∀ τ : Equiv.Perm (Fin ℓ),
        MvPolynomial.rename (Equiv.sumCongr (.refl (Fin k)) τ) f = f) ∧
      (∀ (_ : 0 < k) (_ : 0 < ℓ) (t : MvPolynomial (Fin k ⊕ Fin ℓ) R),
        MvPolynomial.aeval (cancelSubst t) f =
          MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R)) f) :=
  Iff.rfl

/-- Left-variable permutation invariance of a supersymmetric polynomial. -/
theorem IsSupersymmetric.rename_inl {k ℓ : ℕ} {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin k ⊕ Fin ℓ) R} (hf : IsSupersymmetric f)
    (π : Equiv.Perm (Fin k)) :
    MvPolynomial.rename (Equiv.sumCongr π (.refl (Fin ℓ))) f = f :=
  hf.1 π

/-- Right-variable permutation invariance of a supersymmetric polynomial. -/
theorem IsSupersymmetric.rename_inr {k ℓ : ℕ} {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin k ⊕ Fin ℓ) R} (hf : IsSupersymmetric f)
    (τ : Equiv.Perm (Fin ℓ)) :
    MvPolynomial.rename (Equiv.sumCongr (.refl (Fin k)) τ) f = f :=
  hf.2.1 τ

/-- For any supersymmetric polynomial `f`, substituting `x_{i₀} = t` and `y_{j₀} = -t` for any
chosen indices `i₀ : Fin k`, `j₀ : Fin ℓ` gives the same result as substituting `x_{i₀} = 0` and
`y_{j₀} = 0`. -/
theorem IsSupersymmetric.aeval_cancel_at {k ℓ : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {f : MvPolynomial (Fin k ⊕ Fin ℓ) R} (hf : IsSupersymmetric f)
    (i₀ : Fin k) (j₀ : Fin ℓ) (x : Fin k → A) (y : Fin ℓ → A) (t : A) :
    MvPolynomial.aeval (Sum.elim (Function.update x i₀ t) (Function.update y j₀ (-t))) f =
      MvPolynomial.aeval (Sum.elim (Function.update x i₀ 0) (Function.update y j₀ 0)) f := by
  have hk : 0 < k := Fin.pos i₀
  have hℓ : 0 < ℓ := Fin.pos j₀
  let iLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let jLast : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  let π : Equiv.Perm (Fin k) := Equiv.swap i₀ iLast
  let τ : Equiv.Perm (Fin ℓ) := Equiv.swap j₀ jLast
  let tPoly : MvPolynomial (Fin k ⊕ Fin ℓ) R := X (Sum.inl iLast)
  have hcancel :
      MvPolynomial.aeval (cancelSubst tPoly) f =
        MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R)) f :=
    hf.2.2 hk hℓ tPoly
  have hperm :
      MvPolynomial.rename (Equiv.sumCongr π τ) f = f := by
    have hcomp : Equiv.sumCongr π τ =
        (Equiv.sumCongr π (Equiv.refl (Fin ℓ))).trans (Equiv.sumCongr (Equiv.refl (Fin k)) τ) := by
      ext (i | j) <;> rfl
    rw [hcomp, Equiv.coe_trans, ← MvPolynomial.rename_rename, hf.1 π, hf.2.1 τ]
  let ψ : Fin k ⊕ Fin ℓ → A :=
    Sum.elim (Function.update (x ∘ π) iLast t) (Function.update (y ∘ τ) jLast 0)
  have hL :
      MvPolynomial.aeval ψ (MvPolynomial.aeval (cancelSubst tPoly) f) =
        MvPolynomial.aeval (Sum.elim (Function.update x i₀ t) (Function.update y j₀ (-t))) f := by
    conv_rhs => rw [← hperm]
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, MvPolynomial.aeval_comp_rename]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v ↦ ?_) f
    rcases v with i | j
    · simp only [AlgHom.comp_apply, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl,
        MvPolynomial.aeval_X]
      by_cases hi : i = iLast
      · subst hi
        have hpi : π iLast = i₀ := Equiv.swap_apply_right i₀ iLast
        have hi_val : iLast.1 = k - 1 := rfl
        rw [cancelSubst_inl, ite_eq_left hi_val, MvPolynomial.aeval_X]
        simp only [ψ, Sum.elim_inl, Function.update_self, hpi]
      · have hi_val : i.1 ≠ k - 1 := fun hval ↦ hi (Fin.ext hval)
        have hpi_ne : π i ≠ i₀ :=
          fun heq ↦ hi (π.injective (heq.trans (Equiv.swap_apply_right i₀ iLast).symm))
        rw [cancelSubst_inl, ite_eq_right hi_val, MvPolynomial.aeval_X]
        simp only [ψ, Sum.elim_inl, Function.update_of_ne hi, Function.comp_apply,
          Function.update_of_ne hpi_ne]
    · simp only [AlgHom.comp_apply, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr,
        MvPolynomial.aeval_X]
      by_cases hj : j = jLast
      · subst hj
        have htau : τ jLast = j₀ := Equiv.swap_apply_right j₀ jLast
        have hj_val : jLast.1 = ℓ - 1 := rfl
        rw [cancelSubst_inr, ite_eq_left hj_val, map_neg]
        simp only [tPoly, MvPolynomial.aeval_X, ψ, Sum.elim_inl, Function.update_self,
          Sum.elim_inr, htau]
      · have hj_val : j.1 ≠ ℓ - 1 := fun hval ↦ hj (Fin.ext hval)
        have htau_ne : τ j ≠ j₀ :=
          fun heq ↦ hj (τ.injective (heq.trans (Equiv.swap_apply_right j₀ jLast).symm))
        rw [cancelSubst_inr, ite_eq_right hj_val, MvPolynomial.aeval_X]
        simp only [ψ, Sum.elim_inr, Function.update_of_ne hj, Function.comp_apply,
          Function.update_of_ne htau_ne]
  have hR :
      MvPolynomial.aeval ψ
          (MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R)) f) =
        MvPolynomial.aeval (Sum.elim (Function.update x i₀ 0) (Function.update y j₀ 0)) f := by
    conv_rhs => rw [← hperm]
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, MvPolynomial.aeval_comp_rename]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v ↦ ?_) f
    rcases v with i | j
    · simp only [AlgHom.comp_apply, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl,
        MvPolynomial.aeval_X]
      by_cases hi : i = iLast
      · subst hi
        have hpi : π iLast = i₀ := Equiv.swap_apply_right i₀ iLast
        have hi_val : iLast.1 = k - 1 := rfl
        rw [cancelSubst_inl, ite_eq_left hi_val, map_zero]
        simp only [Sum.elim_inl, hpi, Function.update_self]
      · have hi_val : i.1 ≠ k - 1 := fun hval ↦ hi (Fin.ext hval)
        have hpi_ne : π i ≠ i₀ :=
          fun heq ↦ hi (π.injective (heq.trans (Equiv.swap_apply_right i₀ iLast).symm))
        rw [cancelSubst_inl, ite_eq_right hi_val, MvPolynomial.aeval_X]
        simp only [ψ, Sum.elim_inl, Function.update_of_ne hi, Function.comp_apply,
          Function.update_of_ne hpi_ne]
    · simp only [AlgHom.comp_apply, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr,
        MvPolynomial.aeval_X]
      by_cases hj : j = jLast
      · subst hj
        have htau : τ jLast = j₀ := Equiv.swap_apply_right j₀ jLast
        have hj_val : jLast.1 = ℓ - 1 := rfl
        rw [cancelSubst_inr, ite_eq_left hj_val, neg_zero, map_zero]
        simp only [Sum.elim_inr, htau, Function.update_self]
      · have hj_val : j.1 ≠ ℓ - 1 := fun hval ↦ hj (Fin.ext hval)
        have htau_ne : τ j ≠ j₀ :=
          fun heq ↦ hj (τ.injective (heq.trans (Equiv.swap_apply_right j₀ jLast).symm))
        rw [cancelSubst_inr, ite_eq_right hj_val, MvPolynomial.aeval_X]
        simp only [ψ, Sum.elim_inr, Function.update_of_ne hj, Function.comp_apply,
          Function.update_of_ne htau_ne]
  rw [← hL, ← hR, hcancel]

/-- Non-vacuity and separation witness for `IsSupersymmetric`: for all `0 < k` and `0 < ℓ`,
`superHsymm k ℓ ℤ 1` is nonzero and supersymmetric, whereas `X (Sum.inl ⟨0, hk⟩)` is not
supersymmetric. -/
theorem exists_nontrivial_isSupersymmetric (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) :
    (∃ f : MvPolynomial (Fin k ⊕ Fin ℓ) ℤ, f ≠ 0 ∧ IsSupersymmetric f) ∧
      (∃ g : MvPolynomial (Fin k ⊕ Fin ℓ) ℤ, ¬ IsSupersymmetric g) := by
  refine ⟨⟨superHsymm k ℓ ℤ 1, ?_, isSupersymmetric_superHsymm k ℓ ℤ 1⟩,
    ⟨X (Sum.inl ⟨0, hk⟩), ?_⟩⟩
  · intro hz
    have hev : MvPolynomial.eval (Sum.elim (fun i : Fin k ↦ if i.1 = 0 then (1 : ℤ) else 0)
        (fun _ : Fin ℓ ↦ (0 : ℤ))) (superHsymm k ℓ ℤ 1) = 0 := by
      rw [hz, map_zero]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, superHsymm_natCast, Finset.sum_range_succ,
      Finset.sum_range_one] at hev
    simp only [Nat.sub_zero, Nat.sub_self, MvPolynomial.hsymm_zero, MvPolynomial.esymm_zero,
      MvPolynomial.hsymm_one, MvPolynomial.esymm_one, map_one, one_mul, mul_one, map_add,
      MvPolynomial.eval_rename, MvPolynomial.eval_sum, MvPolynomial.eval_X,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add] at hev
    rw [Finset.sum_eq_single ⟨0, hk⟩ (fun i _ hi ↦ by
      have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      exact ite_eq_right hne) (fun h ↦ absurd (Finset.mem_univ _) h)] at hev
    simp at hev
  · intro hg
    have hcan := hg.aeval_cancel_at ⟨0, hk⟩ ⟨0, hℓ⟩ (fun _ ↦ (0 : ℤ)) (fun _ ↦ (0 : ℤ)) (1 : ℤ)
    simp only [MvPolynomial.aeval_X, Sum.elim_inl, Function.update_self] at hcan
    omega

end Papers.arxiv_2507_22528
