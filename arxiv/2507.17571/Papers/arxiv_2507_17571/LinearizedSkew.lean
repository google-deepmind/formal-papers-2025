module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh
   Aydin, "Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields", arXiv:2507.17571
   (v2), https://arxiv.org/abs/2507.17571. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Papers.arxiv_2507_17571.SkewExponents

/-!
# Linearized Skew Polynomial Rings and Isomorphism with $F[x; \sigma]$

This module formalizes $(p^r)$-linearized polynomial rings under polynomial addition and
composition and their ring and $k$-algebra isomorphisms with $F[x; \sigma]$ from Section 2.2 of
Hassan Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic
Codes over Finite Fields* (`arXiv:2507.17571v2`).

## Main declarations

1. **The ring of $(p^r)$-linearized polynomials `LinearizedSkewPoly p r F`**:
   - Built canonically on `Polynomial.IsQLinearized (p ^ r)` from
     `PaperLib.FieldTheory.Finite.LinearizedPolynomial` with usual polynomial addition `+` and
     polynomial composition `Polynomial.comp` over any commutative ring `F` of prime
     characteristic `p` (`instRingLinearizedSkewPoly` scoped in
     `Papers.arxiv_2507_17571.Linearized`), together with its $k$-algebra structure
     (`linearizedSkewAlgebra`) whenever $k$ embeds into $(p^r)$-fixed elements of $F$.
2. **Ring and algebra isomorphism $\Lambda : F[x; \sigma] \simeq+* \mathcal{L}_{q, \sigma}[x]$**:
   - Constructed via `TauCeti.OreExtension.lift` (`skewToLinearized`, `skewToLinearizedEquiv`,
     and `skewToLinearizedAlgEquiv`) sending $\sum_i a_i x^i \mapsto \sum_i a_i x^{(p^r)^i}$
     whenever $\sigma(a) = a^{p^r}$ ($1 \le r$), with full coefficient and `qLinearizedMap` API.

## Source correspondence

- Remark 2.14 (`Version_2.tex:464-486`): `LinearizedSkewPoly`, `instRingLinearizedSkewPoly`,
  `linearizedSkewAlgebra`, `skewToLinearized`, `toPoly_skewToLinearized_eq_qLinearizedMap`,
  `skewToLinearizedEquiv`, `skewToLinearizedAlgEquiv`.

## Formalization notes

- Remark 2.14 (`Version_2.tex:471, 477`) writes $x^{q_0^i}$ for $x^{\sigma^i}$ where
  $q_0 = |F^\sigma|$. When $p^r \ne q_0$ (e.g., $\mathbb{F}_8$ with $\sigma(a) = a^4$, $r = 2$,
  $q_0 = 2$), the Ore relation requires $(p^r)^i$ rather than $q_0^i$; this module defines
  `LinearizedSkewPoly p r F` and `skewToLinearized` using $(p^r)^i$ (see
  `gf8_remark_2_14_q0_vs_pr_counterexample` in `LinearizedQuotients.lean` and `README.md`
  `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17571

/-! ### §2.2 Remark 2.14: The ring $(\mathcal{L}_{q, \sigma}[x], +, \circ)$ -/

section LinearizedSkewPolyDef

/-- A $(p^r)$-linearized polynomial over `F`, modeled via `Polynomial.IsQLinearized (p ^ r)` from
`PaperLib.FieldTheory.Finite.LinearizedPolynomial`. -/
@[ext]
structure LinearizedSkewPoly (p r : ℕ) (F : Type*) [Semiring F] where
  /-- Underlying polynomial in `F[X]`. -/
  toPoly : Polynomial F
  /-- Every nonzero coefficient of `toPoly` occurs at a degree of the form `(p ^ r) ^ i`. -/
  isQLinearized : toPoly.IsQLinearized (p ^ r)

theorem LinearizedSkewPoly.toPoly_injective {p r : ℕ} {F : Type*} [Semiring F] :
    Function.Injective (LinearizedSkewPoly.toPoly (p := p) (r := r) (F := F))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

end LinearizedSkewPolyDef

section LinearizedSkewRing

open Polynomial

variable {p r : ℕ} [Fact p.Prime] {F : Type*} [CommRing F]

/-- Every $(p^r)$-linearized polynomial over a ring when `p` is prime has zero constant term. -/
theorem coeff_zero_of_isQLinearized {P : F[X]} (hP : P.IsQLinearized (p ^ r)) :
    P.coeff 0 = 0 := by
  by_contra h0
  obtain ⟨i, hi⟩ := hP 0 h0
  have hpos : 0 < (p ^ r) ^ i := pow_pos (pow_pos (Fact.out : p.Prime).pos r) i
  omega

variable [CharP F p]

private lemma sum_finset_pow_char_pow {ι : Type*} (s : Finset ι) (f : ι → F[X]) (e : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ e) = ∑ i ∈ s, (f i) ^ (p ^ e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

theorem isQLinearized_pow_pow {Q : F[X]} (hQ : Q.IsQLinearized (p ^ r)) (i : ℕ) :
    (Q ^ ((p ^ r) ^ i)).IsQLinearized (p ^ r) := by
  rw [← pow_mul, ← Q.sum_monomial_eq, Polynomial.sum_def, sum_finset_pow_char_pow]
  intro m hm
  rw [finsetSum_coeff] at hm
  obtain ⟨k, hk_supp, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨j, hj⟩ := hQ k (mem_support_iff.mp hk_supp)
  have hpow_mon : (monomial k (Q.coeff k)) ^ (p ^ (r * i)) =
      monomial ((p ^ r) ^ (j + i)) (Q.coeff k ^ (p ^ (r * i))) := by
    rw [hj, ← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, ← pow_mul, ← pow_mul]
    have hexp : p ^ (r * j) * p ^ (r * i) = (p ^ r) ^ (j + i) := by
      rw [← pow_add, ← mul_add, pow_mul]
    rw [hexp, C_mul_X_pow_eq_monomial]
  rw [hpow_mon, coeff_monomial, Finsupp.single_apply] at hk_ne
  split_ifs at hk_ne with hmj
  · exact ⟨j + i, hmj.symm⟩
  · exact False.elim (hk_ne rfl)

/-- Composition of two $(p^r)$-linearized polynomials is $(p^r)$-linearized. -/
theorem isQLinearized_comp {P Q : F[X]}
    (hP : P.IsQLinearized (p ^ r)) (hQ : Q.IsQLinearized (p ^ r)) :
    (P.comp Q).IsQLinearized (p ^ r) := by
  rw [← P.sum_monomial_eq, Polynomial.sum_def, sum_comp]
  intro m hm
  rw [finsetSum_coeff] at hm
  obtain ⟨k, hk_supp, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨i, hi⟩ := hP k (mem_support_iff.mp hk_supp)
  rw [hi, monomial_comp] at hk_ne
  exact (IsQLinearized.C_mul (isQLinearized_pow_pow hQ i) (P.coeff ((p ^ r) ^ i))) m hk_ne

/-- Left distributivity of composition over addition for $(p^r)$-linearized polynomials. -/
theorem comp_add_of_isQLinearized {P : F[X]} (hP : P.IsQLinearized (p ^ r))
    (Q R : F[X]) : P.comp (Q + R) = P.comp Q + P.comp R := by
  conv_lhs => rw [← P.sum_monomial_eq, Polynomial.sum_def]
  conv_rhs => rw [← P.sum_monomial_eq, Polynomial.sum_def]
  rw [sum_comp, sum_comp, sum_comp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨i, hi⟩ := hP k (mem_support_iff.mp hk)
  rw [hi, monomial_comp, monomial_comp, monomial_comp, ← pow_mul, add_pow_char_pow, mul_add]

private theorem one_lt_pow_of_pos (hr : 1 ≤ r) : 1 < p ^ r :=
  one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)

namespace Linearized

/-- Over a commutative ring `F` of prime characteristic `p`, `LinearizedSkewPoly p r F` forms an
associative unital ring under polynomial addition and composition (scoped in
`Papers.arxiv_2507_17571.Linearized`). -/
scoped instance instRingLinearizedSkewPoly : Ring (LinearizedSkewPoly p r F) where
  add P Q := ⟨P.toPoly + Q.toPoly, P.isQLinearized.add Q.isQLinearized⟩
  add_assoc P Q R := LinearizedSkewPoly.toPoly_injective (add_assoc P.toPoly Q.toPoly R.toPoly)
  zero := ⟨0, IsQLinearized.zero _⟩
  zero_add P := LinearizedSkewPoly.toPoly_injective (zero_add P.toPoly)
  add_zero P := LinearizedSkewPoly.toPoly_injective (add_zero P.toPoly)
  nsmul n P := ⟨n • P.toPoly, P.isQLinearized.smul n⟩
  nsmul_zero P := LinearizedSkewPoly.toPoly_injective (zero_smul ℕ P.toPoly)
  nsmul_succ n P := LinearizedSkewPoly.toPoly_injective (by
    change (n + 1) • P.toPoly = n • P.toPoly + P.toPoly
    rw [succ_nsmul])
  neg P := ⟨-P.toPoly, P.isQLinearized.neg⟩
  sub P Q := ⟨P.toPoly - Q.toPoly, P.isQLinearized.sub Q.isQLinearized⟩
  zsmul z P := ⟨z • P.toPoly, P.isQLinearized.smul z⟩
  zsmul_zero' P := LinearizedSkewPoly.toPoly_injective (zero_smul ℤ P.toPoly)
  zsmul_succ' n P := LinearizedSkewPoly.toPoly_injective (by
    change ((n : ℤ) + 1) • P.toPoly = (n : ℤ) • P.toPoly + P.toPoly
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n P := LinearizedSkewPoly.toPoly_injective (by
    change (Int.negSucc n) • P.toPoly = -(((n + 1 : ℕ) : ℤ) • P.toPoly)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel P := LinearizedSkewPoly.toPoly_injective (neg_add_cancel P.toPoly)
  add_comm P Q := LinearizedSkewPoly.toPoly_injective (add_comm P.toPoly Q.toPoly)
  sub_eq_add_neg P Q := LinearizedSkewPoly.toPoly_injective (sub_eq_add_neg P.toPoly Q.toPoly)
  one := ⟨X, IsQLinearized.X _⟩
  mul P Q := ⟨P.toPoly.comp Q.toPoly, isQLinearized_comp P.isQLinearized Q.isQLinearized⟩
  mul_assoc P Q R := LinearizedSkewPoly.toPoly_injective (comp_assoc P.toPoly Q.toPoly R.toPoly)
  one_mul P := LinearizedSkewPoly.toPoly_injective X_comp
  mul_one P := LinearizedSkewPoly.toPoly_injective comp_X
  left_distrib P Q R :=
    LinearizedSkewPoly.toPoly_injective
      (comp_add_of_isQLinearized P.isQLinearized Q.toPoly R.toPoly)
  right_distrib P Q R := LinearizedSkewPoly.toPoly_injective add_comp
  zero_mul P := LinearizedSkewPoly.toPoly_injective zero_comp
  mul_zero P := LinearizedSkewPoly.toPoly_injective <| by
    change P.toPoly.comp 0 = 0
    rw [comp_zero, ← coeff_zero_eq_eval_zero, coeff_zero_of_isQLinearized P.isQLinearized, map_zero]
  natCast n := ⟨C (n : F) * X, IsQLinearized.C_mul_X _ _⟩
  natCast_zero := LinearizedSkewPoly.toPoly_injective (by
    change C ((0 : ℕ) : F) * X = 0
    simp)
  natCast_succ n := LinearizedSkewPoly.toPoly_injective (by
    change C ((n + 1 : ℕ) : F) * X = C (n : F) * X + X
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul])
  intCast z := ⟨C (z : F) * X, IsQLinearized.C_mul_X _ _⟩
  intCast_ofNat n := LinearizedSkewPoly.toPoly_injective (by
    change C ((n : ℤ) : F) * X = C (n : F) * X
    rw [Int.cast_natCast])
  intCast_negSucc n := LinearizedSkewPoly.toPoly_injective (by
    change C ((Int.negSucc n : ℤ) : F) * X = -(C ((n + 1 : ℕ) : F) * X)
    rw [Int.cast_negSucc, map_neg, neg_mul, Nat.cast_add, Nat.cast_one])

end Linearized

open scoped Papers.arxiv_2507_17571.Linearized

@[simp, grind =]
theorem toPoly_zero : ((0 : LinearizedSkewPoly p r F).toPoly : F[X]) = 0 := rfl

@[simp, grind =]
theorem toPoly_one : ((1 : LinearizedSkewPoly p r F).toPoly : F[X]) = X := rfl

@[simp, grind =]
theorem toPoly_add (P Q : LinearizedSkewPoly p r F) :
    (P + Q).toPoly = P.toPoly + Q.toPoly := rfl

@[simp, grind =]
theorem toPoly_neg (P : LinearizedSkewPoly p r F) : (-P).toPoly = -P.toPoly := rfl

@[simp, grind =]
theorem toPoly_sub (P Q : LinearizedSkewPoly p r F) :
    (P - Q).toPoly = P.toPoly - Q.toPoly := rfl

@[simp, grind =]
theorem toPoly_mul (P Q : LinearizedSkewPoly p r F) :
    (P * Q).toPoly = P.toPoly.comp Q.toPoly := rfl

@[simp, grind =]
theorem toPoly_nsmul (n : ℕ) (P : LinearizedSkewPoly p r F) :
    (n • P).toPoly = n • P.toPoly := rfl

@[simp, grind =]
theorem toPoly_zsmul (z : ℤ) (P : LinearizedSkewPoly p r F) :
    (z • P).toPoly = z • P.toPoly := rfl

/-- Canonical embedding $F \to+* \mathcal{L}_{q, \sigma}[x]$ sending $a \mapsto a x$. -/
@[expose]
def linearizedSkewScalarRingHom : F →+* LinearizedSkewPoly p r F where
  toFun a := ⟨C a * X, IsQLinearized.C_mul_X _ a⟩
  map_one' := LinearizedSkewPoly.toPoly_injective (by simp)
  map_mul' a b := LinearizedSkewPoly.toPoly_injective (by
    change C (a * b) * X = (C a * X).comp (C b * X)
    rw [C_mul, mul_comp, C_comp, X_comp, mul_assoc])
  map_zero' := LinearizedSkewPoly.toPoly_injective (by simp)
  map_add' a b := LinearizedSkewPoly.toPoly_injective (by
    change C (a + b) * X = C a * X + C b * X
    rw [C_add, add_mul])

@[simp, grind =]
theorem toPoly_linearizedSkewScalarRingHom (a : F) :
    (linearizedSkewScalarRingHom (p := p) (r := r) a).toPoly = C a * X := rfl

/-- Structure homomorphism $k \to+* \mathcal{L}_{q, \sigma}[x]$ for the $k$-algebra structure on
`LinearizedSkewPoly p r F`. -/
@[expose]
def linearizedSkewAlgHom (k : Type*) [CommSemiring k] [Algebra k F] :
    k →+* LinearizedSkewPoly p r F :=
  (linearizedSkewScalarRingHom (p := p) (r := r)).comp (algebraMap k F)

theorem linearizedSkewAlgebra_comm (k : Type*) [CommSemiring k] [Algebra k F]
    (hk : ∀ c : k, (algebraMap k F c) ^ (p ^ r) = algebraMap k F c)
    (c : k) (P : LinearizedSkewPoly p r F) :
    linearizedSkewAlgHom k c * P = P * linearizedSkewAlgHom k c := by
  have hpow : ∀ i : ℕ, (algebraMap k F c) ^ ((p ^ r) ^ i) = algebraMap k F c := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, hk]
  refine LinearizedSkewPoly.toPoly_injective ?_
  change (C (algebraMap k F c) * X).comp P.toPoly =
    P.toPoly.comp (C (algebraMap k F c) * X)
  rw [mul_comp, C_comp, X_comp]
  conv_rhs => rw [← P.toPoly.sum_monomial_eq, Polynomial.sum_def, sum_comp]
  conv_lhs => rw [← P.toPoly.sum_monomial_eq, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨i, rfl⟩ := P.isQLinearized m (mem_support_iff.mp hm)
  rw [monomial_comp, mul_pow, ← C_pow, hpow, ← C_mul_X_pow_eq_monomial]
  ring

/-- The base-$k$ algebra structure on `LinearizedSkewPoly p r F` when every element of the image
of `k` in `F` is fixed by $a \mapsto a^{p^r}$. -/
@[expose, instance_reducible]
def linearizedSkewAlgebra (k : Type*) [CommSemiring k] [Algebra k F]
    (hk : ∀ c : k, (algebraMap k F c) ^ (p ^ r) = algebraMap k F c) :
    Algebra k (LinearizedSkewPoly p r F) :=
  RingHom.toAlgebra' (linearizedSkewAlgHom k) (linearizedSkewAlgebra_comm k hk)

theorem algebraMap_linearizedSkewAlgebra (k : Type*) [CommSemiring k] [Algebra k F]
    (hk : ∀ c : k, (algebraMap k F c) ^ (p ^ r) = algebraMap k F c) (c : k) :
    ((@algebraMap k (LinearizedSkewPoly p r F) _ _ (linearizedSkewAlgebra k hk) c)).toPoly =
      C (algebraMap k F c) * X := rfl

/-- Explicit underlying-polynomial power identity in `LinearizedSkewPoly p r F`:
$(x^{p^r})^i = x^{(p^r)^i}$ under composition. -/
@[simp, grind =]
theorem toPoly_X_pow_linearized (i : ℕ) :
    ((⟨X ^ (p ^ r), by simpa using IsQLinearized.X_pow (p ^ r) 1⟩ :
      LinearizedSkewPoly p r F) ^ i).toPoly = X ^ ((p ^ r) ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    change ((⟨X ^ (p ^ r), by simpa using IsQLinearized.X_pow (p ^ r) 1⟩ :
      LinearizedSkewPoly p r F) ^ i *
      ⟨X ^ (p ^ r), by simpa using IsQLinearized.X_pow (p ^ r) 1⟩).toPoly = _
    rw [toPoly_mul, ih, X_pow_comp, ← pow_mul, ← pow_succ']

end LinearizedSkewRing

/-! ### §2.2 Remark 2.14: Isomorphism $\Lambda : F[x; \sigma] \simeq \mathcal{L}$ -/

section SkewToLinearizedEquiv

open TauCeti.OreExtension
open scoped Papers.arxiv_2507_17571.Linearized

variable {k F : Type*} [CommSemiring k] [CommRing F] [Algebra k F]
  (σ : F →ₐ[k] F) {p r : ℕ} [Fact p.Prime] [CharP F p]

theorem skewToLinearized_oreRel (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (a : F) :
    (⟨Polynomial.X ^ (p ^ r), by simpa using Polynomial.IsQLinearized.X_pow (p ^ r) 1⟩ :
      LinearizedSkewPoly p r F) * linearizedSkewScalarRingHom (p := p) (r := r) a =
      linearizedSkewScalarRingHom (p := p) (r := r) (σ a) *
        ⟨Polynomial.X ^ (p ^ r), by simpa using Polynomial.IsQLinearized.X_pow (p ^ r) 1⟩ +
        linearizedSkewScalarRingHom (p := p) (r := r) ((0 : TauCeti.SigmaDerivation σ) a) := by
  refine LinearizedSkewPoly.toPoly_injective ?_
  change (Polynomial.X ^ (p ^ r)).comp (Polynomial.C a * Polynomial.X) =
    (Polynomial.C (σ a) * Polynomial.X).comp (Polynomial.X ^ (p ^ r)) +
      Polynomial.C ((0 : TauCeti.SigmaDerivation σ) a) * Polynomial.X
  simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, zero_mul, add_zero]
  rw [Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow, ← hσ a, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp]

/-- Ring homomorphism $\Lambda : F[x; \sigma] \to+* \mathcal{L}_{q,\sigma}[x]$ sending
$C(a) \mapsto a x$ and $x \mapsto x^{p^r}$ whenever $\sigma(a) = a^{p^r}$ for all $a \in F$. -/
def skewToLinearized (hσ : ∀ a : F, σ a = a ^ (p ^ r)) :
    SkewPoly σ →+* LinearizedSkewPoly p r F :=
  TauCeti.OreExtension.lift (linearizedSkewScalarRingHom (p := p) (r := r))
    ⟨Polynomial.X ^ (p ^ r), by simpa using Polynomial.IsQLinearized.X_pow (p ^ r) 1⟩
    (skewToLinearized_oreRel σ hσ)

@[simp, grind =]
theorem skewToLinearized_C (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (a : F) :
    (skewToLinearized σ hσ (C a)).toPoly = Polynomial.C a * Polynomial.X := by
  dsimp [skewToLinearized]
  rw [lift_C, toPoly_linearizedSkewScalarRingHom]

@[simp, grind =]
theorem skewToLinearized_X (hσ : ∀ a : F, σ a = a ^ (p ^ r)) :
    (skewToLinearized σ hσ X).toPoly = Polynomial.X ^ (p ^ r) := by
  dsimp [skewToLinearized]
  rw [lift_X]

@[simp, grind =]
theorem skewToLinearized_monomial (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (i : ℕ) (a : F) :
    (skewToLinearized σ hσ (monomial i a)).toPoly = Polynomial.monomial ((p ^ r) ^ i) a := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, toPoly_mul, skewToLinearized_C]
  have hxp : ((skewToLinearized σ hσ X) ^ i).toPoly = Polynomial.X ^ ((p ^ r) ^ i) := by
    have h1 : skewToLinearized σ hσ X =
        (⟨Polynomial.X ^ (p ^ r), by simpa using Polynomial.IsQLinearized.X_pow (p ^ r) 1⟩ :
          LinearizedSkewPoly p r F) :=
      LinearizedSkewPoly.toPoly_injective (skewToLinearized_X σ hσ)
    rw [h1, toPoly_X_pow_linearized]
  rw [hxp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    Polynomial.C_mul_X_pow_eq_monomial]

private theorem coeff_skewToLinearized_pow (hr : 1 ≤ r) (hσ : ∀ a : F, σ a = a ^ (p ^ r))
    (f : SkewPoly σ) (i : ℕ) :
    (skewToLinearized σ hσ f).toPoly.coeff ((p ^ r) ^ i) = coeff f i := by
  induction f using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m a q _ _ ih =>
    rw [map_add, toPoly_add, Polynomial.coeff_add, skewToLinearized_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply, ih, coeff_add, coeff_monomial]
    have hinj : (p ^ r) ^ m = (p ^ r) ^ i ↔ m = i :=
      (Nat.pow_right_injective (one_lt_pow_of_pos hr)).eq_iff
    simp [hinj]

private theorem coeff_skewToLinearized_of_forall_ne (hσ : ∀ a : F, σ a = a ^ (p ^ r))
    (f : SkewPoly σ) {m : ℕ} (hm : ∀ i : ℕ, m ≠ (p ^ r) ^ i) :
    (skewToLinearized σ hσ f).toPoly.coeff m = 0 := by
  induction f using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add j a q _ _ ih =>
    rw [map_add, toPoly_add, Polynomial.coeff_add, skewToLinearized_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (hm j).symm, ih, zero_add]

/-- Formula expressing `(skewToLinearized σ hσ f).toPoly` via `Polynomial.qLinearizedMap`:
$\Lambda(\sum a_i x^i) = \sum a_i x^{(p^r)^i}$. -/
theorem toPoly_skewToLinearized_eq_qLinearizedMap (hr : 1 ≤ r)
    (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (f : SkewPoly σ) :
    (skewToLinearized σ hσ f).toPoly =
      Polynomial.qLinearizedMap F (p ^ r) (∑ i ∈ f.toFinsupp.support,
        Polynomial.monomial i (coeff f i)) := by
  ext m
  by_cases h : ∃ i : ℕ, m = (p ^ r) ^ i
  · obtain ⟨i, rfl⟩ := h
    rw [coeff_skewToLinearized_pow σ hr hσ f i,
      Polynomial.coeff_qLinearizedMap_pow (one_lt_pow_of_pos hr), Polynomial.finsetSum_coeff]
    by_cases hi : i ∈ f.toFinsupp.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hij; rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hij]
      · intro hnot; exact False.elim (hnot hi)
    · rw [Finset.sum_eq_zero]
      · have h0 : coeff f i = 0 := by rw [coeff_def]; exact Finsupp.notMem_support_iff.mp hi
        exact h0
      · intro j hj
        have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj)
        rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hji]
  · push Not at h
    rw [coeff_skewToLinearized_of_forall_ne σ hσ f h,
      Polynomial.coeff_qLinearizedMap_of_forall_ne _ h]

theorem skewToLinearized_bijective (hr : 1 ≤ r) (hσ : ∀ a : F, σ a = a ^ (p ^ r)) :
    Function.Bijective (skewToLinearized σ hσ) := by
  have hq : 1 < p ^ r := one_lt_pow_of_pos hr
  constructor
  · intro f g hfg
    ext i
    have hcoeff := congrArg (fun P : LinearizedSkewPoly p r F ↦ P.toPoly.coeff ((p ^ r) ^ i)) hfg
    rwa [coeff_skewToLinearized_pow _ hr, coeff_skewToLinearized_pow _ hr] at hcoeff
  · intro P
    classical
    obtain ⟨fP, hfP⟩ :=
      (Polynomial.isQLinearized_iff_mem_range_qLinearizedMap hq).mp P.isQLinearized
    let f : SkewPoly σ := ∑ i ∈ fP.support, monomial i (fP.coeff i)
    refine ⟨f, LinearizedSkewPoly.toPoly_injective ?_⟩
    rw [← hfP]
    ext m
    by_cases h : ∃ i : ℕ, m = (p ^ r) ^ i
    · obtain ⟨i, rfl⟩ := h
      rw [coeff_skewToLinearized_pow _ hr, Polynomial.coeff_qLinearizedMap_pow hq]
      dsimp [f]; rw [finsetSum_coeff]
      by_cases hi : i ∈ fP.support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hij; rw [coeff_monomial, ite_eq_right hij]
        · intro hnot; exact False.elim (hnot hi)
      · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hi]
        intro j hj
        have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj)
        rw [coeff_monomial, ite_eq_right hji]
    · push Not at h
      rw [coeff_skewToLinearized_of_forall_ne σ hσ f h,
        Polynomial.coeff_qLinearizedMap_of_forall_ne _ h]

/-- Ring isomorphism $\Lambda : F[x; \sigma] \simeq+* \mathcal{L}_{q,\sigma}[x]$ when
$\sigma(a) = a^{p^r}$ ($1 \le r$). -/
@[expose]
def skewToLinearizedEquiv (hr : 1 ≤ r) (hσ : ∀ a : F, σ a = a ^ (p ^ r)) :
    SkewPoly σ ≃+* LinearizedSkewPoly p r F :=
  RingEquiv.ofBijective (skewToLinearized σ hσ) (skewToLinearized_bijective σ hr hσ)

theorem coe_skewToLinearizedEquiv (hr : 1 ≤ r) (hσ : ∀ a : F, σ a = a ^ (p ^ r)) :
    ⇑(skewToLinearizedEquiv σ hr hσ) = skewToLinearized σ hσ := rfl

/-- The $k$-algebra structure on `LinearizedSkewPoly p r F` induced by
$\sigma : F \to_{\mathrm{Alg}[k]} F$ satisfying $\sigma(a) = a^{p^r}$. -/
@[expose, instance_reducible]
def linearizedSkewAlgebraOfAlgHom (hσ : ∀ a : F, σ a = a ^ (p ^ r)) :
    Algebra k (LinearizedSkewPoly p r F) :=
  linearizedSkewAlgebra k fun c ↦ by rw [← hσ (algebraMap k F c), AlgHom.commutes]

/-- When $\sigma : F \to_{\mathrm{Alg}[k]} F$ satisfies $\sigma(a) = a^{p^r}$ ($1 \le r$),
$\Lambda$ is a $k$-algebra isomorphism $F[x; \sigma] \simeq_k \mathcal{L}_{q,\sigma}[x]$. -/
def skewToLinearizedAlgEquiv (hr : 1 ≤ r) (hσ : ∀ a : F, σ a = a ^ (p ^ r)) :
    @AlgEquiv k (SkewPoly σ) (LinearizedSkewPoly p r F) _ _ _ _
      (linearizedSkewAlgebraOfAlgHom σ hσ) :=
  @AlgEquiv.mk k (SkewPoly σ) (LinearizedSkewPoly p r F) _ _ _ _
    (linearizedSkewAlgebraOfAlgHom σ hσ)
    (skewToLinearizedEquiv σ hr hσ).toEquiv
    (skewToLinearizedEquiv σ hr hσ).map_mul'
    (skewToLinearizedEquiv σ hr hσ).map_add'
    fun c ↦ LinearizedSkewPoly.toPoly_injective <| by
      change (skewToLinearizedEquiv σ hr hσ (algebraMap k (SkewPoly σ) c)).toPoly = _
      rw [coe_skewToLinearizedEquiv, TauCeti.OreExtension.algebraMap_apply, skewToLinearized_C]
      rfl

end SkewToLinearizedEquiv

end Papers.arxiv_2507_17571
