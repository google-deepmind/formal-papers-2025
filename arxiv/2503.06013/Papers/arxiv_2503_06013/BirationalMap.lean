module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Solutions to an
   autonomous discrete KdV equation via Painlevé-type ordinary difference equations",
   arXiv:2503.06013 (v4), https://arxiv.org/abs/2503.06013v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Birational Automorphism Infrastructure on Multivariate Rational Function Fields

This module provides shared infrastructure for birational automorphisms, field embeddings,
monomial power substitutions, and integer-iteration laws on rational function fields
$\mathbb{C}(x_0, \dots, x_{n-1})$ used in Section 3 of
Nobutaka Nakazono's paper (`arXiv:2503.06013v4`).

## Main declarations

- `PolyRing`, `RatFunc`: polynomial rings $\mathbb{C}[x_0, \dots, x_{n-1}]$ and rational
  function fields $\mathbb{C}(x_0, \dots, x_{n-1})$.
- `gen`, `const`: coordinate generators and complex scalar embeddings in `RatFunc n`.
- `compAut`, `zpowAut`, `zpowAut_comm`, `zpowAut_linear_step`, `zpowAut_fixed`: left
  composition (`sw = s ∘ w`) and integer powers of birational automorphisms.
- `mkBiratEquiv`, `mkBiratInvolution`: homogeneous-lifting constructors for birational
  automorphisms and involutions.
- `substPowPoly`, `substPowPoly_injective`: injective monomial power substitutions for
  parameter root extensions.
- `FixesC`, `ratFunc_ringEquiv_ext`: extensionality for $\mathbb{C}$-linear automorphisms of
  `RatFunc n`.

## Source correspondence

- `\label{section:proofs_DPsols}` (Sections 1.2, 3.1, 3.2): birational transformation groups
  acting on rational function fields with left composition `sw = s ∘ w`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06013

section RatFuncCore

/-- The $n$-variable polynomial ring $\mathbb{C}[x_0, \dots, x_{n-1}]$. -/
abbrev PolyRing (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- The rational function field $\mathbb{C}(x_0, \dots, x_{n-1})$. -/
abbrev RatFunc (n : ℕ) := FractionRing (PolyRing n)

/-- The $i$-th indeterminate generator in `RatFunc n`. -/
def gen {n : ℕ} (i : Fin n) : RatFunc n :=
  algebraMap (PolyRing n) (RatFunc n) (MvPolynomial.X i)

/-- Unfolding lemma for `gen`. -/
theorem gen_def {n : ℕ} (i : Fin n) :
    gen i = algebraMap (PolyRing n) (RatFunc n) (MvPolynomial.X i) := by rfl

/-- The canonical embedding of complex scalars into `RatFunc n`. -/
def const (n : ℕ) (z : ℂ) : RatFunc n := algebraMap ℂ (RatFunc n) z

/-- Unfolding lemma for `const`. -/
theorem const_def (n : ℕ) (z : ℂ) : const n z = algebraMap ℂ (RatFunc n) z := by rfl

/-- Left composition of birational automorphisms `(compAut g h) x = g (h x)`, matching Section 1.2
(`sw = s ∘ w`). -/
def compAut {n : ℕ} (g h : RatFunc n ≃+* RatFunc n) : RatFunc n ≃+* RatFunc n :=
  h.trans g

/-- Unfolding lemma for `compAut`. -/
theorem compAut_def {n : ℕ} (g h : RatFunc n ≃+* RatFunc n) :
    compAut g h = h.trans g := by rfl

/-- Evaluation lemma for `compAut`. -/
@[simp] theorem compAut_apply {n : ℕ} (g h : RatFunc n ≃+* RatFunc n) (x : RatFunc n) :
    compAut g h x = g (h x) := by rfl

/-- Integer power $g^k$ of a birational automorphism `g : RatFunc n ≃+* RatFunc n`. -/
def zpowAut {n : ℕ} (g : RatFunc n ≃+* RatFunc n) : ℤ → RatFunc n ≃+* RatFunc n
  | (k : ℕ) => Nat.iterate (compAut g) k (RingEquiv.refl _)
  | Int.negSucc k => Nat.iterate (compAut g.symm) (k + 1) (RingEquiv.refl _)

@[simp] theorem zpowAut_zero {n : ℕ} (g : RatFunc n ≃+* RatFunc n) :
    zpowAut g 0 = RingEquiv.refl _ := by rfl

@[simp] theorem zpowAut_one {n : ℕ} (g : RatFunc n ≃+* RatFunc n) :
    zpowAut g 1 = g := by
  ext x; rfl

@[simp] theorem zpowAut_neg_one {n : ℕ} (g : RatFunc n ≃+* RatFunc n) :
    zpowAut g (-1) = g.symm := by
  ext x; rfl

private lemma iterate_compAut_succ_left {n : ℕ} (g : RatFunc n ≃+* RatFunc n) (k : ℕ) :
    Nat.iterate (compAut g) (k + 1) (RingEquiv.refl _) =
      compAut g (Nat.iterate (compAut g) k (RingEquiv.refl _)) :=
  Function.iterate_succ_apply' (compAut g) k (RingEquiv.refl _)

private lemma compAut_iterate_symm {n : ℕ} (g : RatFunc n ≃+* RatFunc n) (k : ℕ) :
    compAut g (Nat.iterate (compAut g.symm) (k + 1) (RingEquiv.refl _)) =
      Nat.iterate (compAut g.symm) k (RingEquiv.refl _) := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    rw [iterate_compAut_succ_left]
    ext x
    have : compAut g (compAut g.symm (Nat.iterate (compAut g.symm) (k + 1) (RingEquiv.refl _))) x =
        g (g.symm (Nat.iterate (compAut g.symm) (k + 1) (RingEquiv.refl _) x)) := rfl
    rw [this, g.apply_symm_apply]

/-- Step identity $g^{k+1} = g \circ g^k$ for `zpowAut`. -/
theorem zpowAut_add_one {n : ℕ} (g : RatFunc n ≃+* RatFunc n) (k : ℤ) :
    zpowAut g (k + 1) = compAut g (zpowAut g k) := by
  cases k with
  | ofNat m => exact iterate_compAut_succ_left g m
  | negSucc m =>
    cases m with
    | zero => exact (compAut_iterate_symm g 0).symm
    | succ j => exact (compAut_iterate_symm g (j + 1)).symm

/-- Step identity $g^{k-1} = g^{-1} \circ g^k$ for `zpowAut`. -/
theorem zpowAut_sub_one {n : ℕ} (g : RatFunc n ≃+* RatFunc n) (k : ℤ) :
    zpowAut g (k - 1) = compAut g.symm (zpowAut g k) := by
  have h1 := zpowAut_add_one g (k - 1)
  rw [sub_add_cancel] at h1
  rw [h1]
  ext x
  simp

/-- If `g` fixes `x`, then `zpowAut g k` fixes `x` for every `k : ℤ`. -/
theorem zpowAut_fixed {n : ℕ} {g : RatFunc n ≃+* RatFunc n} {x : RatFunc n}
    (hx : g x = x) (k : ℤ) :
    zpowAut g k x = x := by
  have hsymm : g.symm x = x := by
    calc g.symm x = g.symm (g x) := by rw [hx]
      _ = x := g.symm_apply_apply x
  cases k with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ j ih =>
      change zpowAut g (Int.ofNat j + 1) x = x
      rw [zpowAut_add_one, compAut_apply, ih, hx]
  | negSucc m =>
    induction m with
    | zero => exact hsymm
    | succ j ih =>
      change zpowAut g (Int.negSucc j - 1) x = x
      rw [zpowAut_sub_one, compAut_apply, ih, hsymm]

/-- Exponential scaling along `zpowAut`: if `g c = c` (`c ≠ 0`) and `g x = c * x`, then
`zpowAut g k x = c ^ k * x` for all `k : ℤ`. -/
theorem zpowAut_linear_step {n : ℕ} {g : RatFunc n ≃+* RatFunc n} {c x : RatFunc n}
    (hc_ne : c ≠ 0) (hc : g c = c) (hx : g x = c * x) (k : ℤ) :
    zpowAut g k x = c ^ k * x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpowAut_add_one, compAut_apply, ih, map_mul, map_zpow₀, hc, hx, zpow_add_one₀ hc_ne]
    ring
  | pred m ih =>
    have hsymm_c : g.symm c = c := by
      calc g.symm c = g.symm (g c) := by rw [hc]
        _ = c := g.symm_apply_apply c
    have hsymm_x : g.symm x = c⁻¹ * x := by
      apply g.injective
      rw [g.apply_symm_apply, map_mul, map_inv₀, hc, hx]
      field_simp [hc_ne]
    rw [zpowAut_sub_one, compAut_apply, ih, map_mul, map_zpow₀, hsymm_c, hsymm_x,
      zpow_sub_one₀ hc_ne]
    ring

private lemma compAut_symm_of_comm {n : ℕ} {g h : RatFunc n ≃+* RatFunc n}
    (hcomm : compAut g h = compAut h g) : compAut g h.symm = compAut h.symm g := by
  ext x
  apply h.injective
  calc h (compAut g h.symm x) = compAut h g (h.symm x) := rfl
    _ = compAut g h (h.symm x) := by rw [hcomm]
    _ = g x := by simp [h.apply_symm_apply]
    _ = h (compAut h.symm g x) := by simp [h.apply_symm_apply]

/-- If `g` and `h` commute, then `zpowAut g l` and `zpowAut h m` commute for all `l m : ℤ`. -/
theorem zpowAut_comm {n : ℕ} {g h : RatFunc n ≃+* RatFunc n}
    (hcomm : compAut g h = compAut h g) (l m : ℤ) :
    compAut (zpowAut g l) (zpowAut h m) = compAut (zpowAut h m) (zpowAut g l) := by
  have hiter : ∀ (k : ℕ) (a b : RatFunc n ≃+* RatFunc n), compAut a b = compAut b a →
      compAut a (Nat.iterate (compAut b) k (RingEquiv.refl _)) =
        compAut (Nat.iterate (compAut b) k (RingEquiv.refl _)) a := by
    intro k a b hab
    induction k with
    | zero => ext x; rfl
    | succ k ih =>
      rw [iterate_compAut_succ_left]
      ext x
      calc a (b (Nat.iterate (compAut b) k (RingEquiv.refl _) x))
            = compAut b a (Nat.iterate (compAut b) k (RingEquiv.refl _) x) := by
              rw [← hab]; rfl
        _ = b (compAut (Nat.iterate (compAut b) k (RingEquiv.refl _)) a x) := by
            rw [← ih]; rfl
        _ = compAut b (Nat.iterate (compAut b) k (RingEquiv.refl _)) (a x) := rfl
  have hzpow : ∀ (a : RatFunc n ≃+* RatFunc n) (k : ℤ), compAut a h = compAut h a →
      compAut a (zpowAut h k) = compAut (zpowAut h k) a := by
    intro a k hah
    cases k with
    | ofNat j => exact hiter j a h hah
    | negSucc j => exact hiter (j + 1) a h.symm (compAut_symm_of_comm hah)
  cases l with
  | ofNat j => exact (hiter j (zpowAut h m) g (hzpow g m hcomm).symm).symm
  | negSucc j =>
    exact (hiter (j + 1) (zpowAut h m) g.symm
      (compAut_symm_of_comm (hzpow g m hcomm).symm)).symm

/-- Shifting the left-commuting iteration index:
`zpowAut g (l + 1) (zpowAut h m x) = zpowAut g l (zpowAut h m (g x))`. -/
theorem zpowAut_shift_l {n : ℕ} {g h : RatFunc n ≃+* RatFunc n}
    (hcomm : compAut g h = compAut h g) (l m : ℤ) (x : RatFunc n) :
    zpowAut g (l + 1) (zpowAut h m x) = zpowAut g l (zpowAut h m (g x)) := by
  have hg := DFunLike.congr_fun (zpowAut_comm (g := g) (h := g) rfl l 1) (zpowAut h m x)
  have hc1 := DFunLike.congr_fun (zpowAut_comm hcomm 1 m) x
  simp only [compAut_apply, zpowAut_one] at hg hc1
  rw [zpowAut_add_one, compAut_apply, ← hg, hc1]

end RatFuncCore

section BirationalLifting

/-- Coordinate-level nonvanishing of a generator `gen i ≠ 0` in `RatFunc n`. -/
theorem gen_ne_zero {n : ℕ} (i : Fin n) : gen i ≠ 0 := by
  rw [gen_def]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero i))

/-- Nonvanishing of a polynomial image in `RatFunc n` witnessed by a complex evaluation point. -/
theorem poly_ne_zero_of_eval {n : ℕ} {P : PolyRing n} (v : Fin n → ℂ)
    (hv : MvPolynomial.eval v P ≠ 0) : P ≠ 0 := by
  intro h0
  rw [h0, map_zero] at hv
  exact hv rfl

/-- Nonvanishing of `algebraMap (PolyRing n) (RatFunc n) P` witnessed by complex evaluation. -/
theorem rat_ne_zero_of_eval {n : ℕ} {P : PolyRing n} (v : Fin n → ℂ)
    (hv : MvPolynomial.eval v P ≠ 0) :
    algebraMap (PolyRing n) (RatFunc n) P ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr (poly_ne_zero_of_eval v hv))

/-- Predicate asserting that an endomorphism of `RatFunc n` fixes complex scalars. -/
def FixesC {n : ℕ} (e : RatFunc n ≃+* RatFunc n) : Prop :=
  ∀ z : ℂ, e (const n z) = const n z

/-- Evaluation lemma for `FixesC`. -/
theorem FixesC.apply {n : ℕ} {e : RatFunc n ≃+* RatFunc n} (he : FixesC e) (z : ℂ) :
    e (const n z) = const n z := he z

theorem fixesC_refl (n : ℕ) : FixesC (RingEquiv.refl (RatFunc n)) := fun _ ↦ rfl

theorem fixesC_comp {n : ℕ} {g h : RatFunc n ≃+* RatFunc n}
    (hg : FixesC g) (hh : FixesC h) : FixesC (compAut g h) :=
  fun z ↦ by rw [compAut_apply, hh z, hg z]

theorem fixesC_symm {n : ℕ} {g : RatFunc n ≃+* RatFunc n} (hg : FixesC g) : FixesC g.symm := by
  intro z
  apply g.injective
  rw [g.apply_symm_apply, hg z]

/-- Ring homomorphism extensionality on `RatFunc n`. -/
theorem ratFunc_ringHom_ext {n : ℕ} {g h : RatFunc n →+* RatFunc n}
    (hc : ∀ z : ℂ, g (const n z) = h (const n z))
    (hx : ∀ i : Fin n, g (gen i) = h (gen i)) : g = h := by
  have hpoly :
      g.comp (algebraMap (PolyRing n) (RatFunc n)) =
        h.comp (algebraMap (PolyRing n) (RatFunc n)) := by
    apply MvPolynomial.ringHom_ext'
    · ext z; exact hc z
    · exact hx
  exact IsFractionRing.ringHom_ext (fun r ↦ DFunLike.congr_fun hpoly r)

/-- Ring equivalence extensionality on `RatFunc n` for $\mathbb{C}$-linear automorphisms. -/
theorem ratFunc_ringEquiv_ext {n : ℕ} {e₁ e₂ : RatFunc n ≃+* RatFunc n}
    (hc₁ : FixesC e₁) (hc₂ : FixesC e₂) (hx : ∀ i : Fin n, e₁ (gen i) = e₂ (gen i)) :
    e₁ = e₂ := by
  ext x
  exact DFunLike.congr_fun
    (ratFunc_ringHom_ext (g := e₁.toRingHom) (h := e₂.toRingHom)
      (fun z ↦ (hc₁ z).trans (hc₂ z).symm) hx) x

private lemma c_eq_algebraMap {n : ℕ} (z : ℂ) :
    algebraMap (PolyRing n) (RatFunc n) (MvPolynomial.C z) = const n z := by
  rw [const_def, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

private lemma algebraMap_eq_eval₂Hom (n : ℕ) :
    algebraMap (PolyRing n) (RatFunc n) =
      MvPolynomial.eval₂Hom (algebraMap ℂ (RatFunc n)) gen := by
  refine MvPolynomial.ringHom_ext' ?_ ?_
  · ext z; simp [c_eq_algebraMap, const_def]
  · intro i; simp [gen_def]

private def homogEval {n : ℕ} (num den : Fin n → PolyRing n) (d : ℕ) (p : PolyRing n) :
    PolyRing n :=
  p.support.sum fun m ↦ MvPolynomial.C (p.coeff m) * ∏ i : Fin n, num i ^ m i * den i ^ (d - m i)

private lemma map_homogEval {n : ℕ} (num den : Fin n → PolyRing n)
    (hden : ∀ i : Fin n, den i ≠ 0) (d : ℕ) (p : PolyRing n)
    (hd : ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ d) :
    algebraMap (PolyRing n) (RatFunc n) (homogEval num den d p) =
      (∏ i : Fin n, algebraMap (PolyRing n) (RatFunc n) (den i) ^ d) *
        MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n))
          (fun i ↦ algebraMap (PolyRing n) (RatFunc n) (num i) /
            algebraMap (PolyRing n) (RatFunc n) (den i)) p := by
  rw [homogEval, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_mul, c_eq_algebraMap, const_def, map_prod]
  have hprod :
      (∏ i : Fin n, algebraMap (PolyRing n) (RatFunc n) (den i) ^ d) *
        (∏ i : Fin n,
          (algebraMap (PolyRing n) (RatFunc n) (num i) /
            algebraMap (PolyRing n) (RatFunc n) (den i)) ^ m i) =
        ∏ i : Fin n, algebraMap (PolyRing n) (RatFunc n) (num i ^ m i * den i ^ (d - m i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hdi : algebraMap (PolyRing n) (RatFunc n) (den i) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_ne_zero.mpr (hden i))
    have hsplit : d = m i + (d - m i) := (Nat.add_sub_of_le (hd m hm i)).symm
    rw [map_mul, map_pow, map_pow, div_pow]
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_right_comm, mul_div_cancel₀ _ (pow_ne_zero _ hdi)]
  rw [← mul_left_comm, hprod]

private lemma eval_homogEval {n : ℕ} (v : Fin n → RatFunc n) (num den : Fin n → PolyRing n)
    (hinv : ∀ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v (num i) =
      gen i * MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v (den i))
    (d : ℕ) (p : PolyRing n) (hd : ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ d) :
    MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v (homogEval num den d p) =
      (∏ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v (den i) ^ d) *
        algebraMap (PolyRing n) (RatFunc n) p := by
  have hp_eval : algebraMap (PolyRing n) (RatFunc n) p =
      MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) gen p :=
    DFunLike.congr_fun (algebraMap_eq_eval₂Hom n) p
  rw [homogEval, hp_eval]
  conv_rhs => rw [MvPolynomial.eval₂_eq']
  rw [Finset.mul_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod]
  have hprod :
      (∏ i : Fin n,
        MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v (num i ^ m i * den i ^ (d - m i))) =
      (∏ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v (den i) ^ d) *
        (∏ i : Fin n, gen i ^ m i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsplit : d = m i + (d - m i) := (Nat.add_sub_of_le (hd m hm i)).symm
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow, hinv i, mul_pow]
    conv_rhs => rw [hsplit, pow_add]
    ring
  rw [← mul_left_comm, hprod]

/-- Injectivity of evaluation of polynomials at a tuple of rational functions admitting a rational
left-inverse. -/
theorem eval₂_injective_of_ratInv {n : ℕ} (v : Fin n → RatFunc n) (wNum wDen : Fin n → PolyRing n)
    (hwDen : ∀ i : Fin n, wDen i ≠ 0)
    (hevalDen : ∀ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v (wDen i) ≠ 0)
    (hinv : ∀ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v (wNum i) =
      gen i * MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v (wDen i)) :
    Function.Injective (MvPolynomial.eval₂Hom (algebraMap ℂ (RatFunc n))
      (fun i ↦ algebraMap (PolyRing n) (RatFunc n) (wNum i) /
        algebraMap (PolyRing n) (RatFunc n) (wDen i))) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  simp only [MvPolynomial.coe_eval₂Hom] at hp
  let d : ℕ := p.support.sup fun m ↦ Finset.univ.sup fun i : Fin n ↦ m i
  have hd : ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ d := fun m hm i ↦
    le_trans (Finset.le_sup (f := fun j : Fin n ↦ m j) (Finset.mem_univ i))
      (Finset.le_sup (f := fun m' ↦ Finset.univ.sup fun j : Fin n ↦ m' j) hm)
  have hmap : algebraMap (PolyRing n) (RatFunc n) (homogEval wNum wDen d p) = 0 := by
    rw [map_homogEval wNum wDen hwDen d p hd, hp, mul_zero]
  have hpoly : homogEval wNum wDen d p = 0 :=
    IsFractionRing.injective (PolyRing n) (RatFunc n) (by rwa [map_zero])
  have heval := congrArg (MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v) hpoly
  rw [eval_homogEval v wNum wDen hinv d p hd, MvPolynomial.eval₂_zero] at heval
  have hprod_ne :
      (∏ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n)) v (wDen i) ^ d) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero d (hevalDen i)
  have hp_map : algebraMap (PolyRing n) (RatFunc n) p = 0 :=
    (mul_eq_zero.mp heval).resolve_left hprod_ne
  exact IsFractionRing.injective (PolyRing n) (RatFunc n) (by rwa [map_zero])

private lemma lift_comp_algebraMap_eq {n : ℕ} (v : Fin n → RatFunc n)
    (hv : Function.Injective (MvPolynomial.eval₂Hom (algebraMap ℂ (RatFunc n)) v)) :
    (IsFractionRing.lift hv).comp (algebraMap (PolyRing n) (RatFunc n)) =
      MvPolynomial.eval₂Hom (algebraMap ℂ (RatFunc n)) v := by
  refine MvPolynomial.ringHom_ext' ?_ ?_
  · ext z; simp [IsFractionRing.lift_algebraMap]
  · intro i; simp [IsFractionRing.lift_algebraMap]

/-- Construct a $\mathbb{C}$-linear birational automorphism of `RatFunc n` from mutually inverse
rational expressions `vNum / vDen` and `wNum / wDen`. -/
def mkBiratEquiv {n : ℕ} (vNum vDen wNum wDen : Fin n → PolyRing n)
    (hvDen : ∀ i : Fin n, vDen i ≠ 0) (hwDen : ∀ i : Fin n, wDen i ≠ 0)
    (heval_wDen_at_v : ∀ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n))
      (fun j ↦ algebraMap (PolyRing n) (RatFunc n) (vNum j) /
        algebraMap (PolyRing n) (RatFunc n) (vDen j)) (wDen i) ≠ 0)
    (heval_vDen_at_w : ∀ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n))
      (fun j ↦ algebraMap (PolyRing n) (RatFunc n) (wNum j) /
        algebraMap (PolyRing n) (RatFunc n) (wDen j)) (vDen i) ≠ 0)
    (h_wv : ∀ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n))
      (fun j ↦ algebraMap (PolyRing n) (RatFunc n) (vNum j) /
        algebraMap (PolyRing n) (RatFunc n) (vDen j)) (wNum i) =
      gen i * MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n))
        (fun j ↦ algebraMap (PolyRing n) (RatFunc n) (vNum j) /
          algebraMap (PolyRing n) (RatFunc n) (vDen j)) (wDen i))
    (h_vw : ∀ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n))
      (fun j ↦ algebraMap (PolyRing n) (RatFunc n) (wNum j) /
        algebraMap (PolyRing n) (RatFunc n) (wDen j)) (vNum i) =
      gen i * MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n))
        (fun j ↦ algebraMap (PolyRing n) (RatFunc n) (wNum j) /
          algebraMap (PolyRing n) (RatFunc n) (wDen j)) (vDen i)) :
    RatFunc n ≃+* RatFunc n :=
  let v : Fin n → RatFunc n :=
    fun j ↦ algebraMap (PolyRing n) (RatFunc n) (vNum j) /
      algebraMap (PolyRing n) (RatFunc n) (vDen j)
  let w : Fin n → RatFunc n :=
    fun j ↦ algebraMap (PolyRing n) (RatFunc n) (wNum j) /
      algebraMap (PolyRing n) (RatFunc n) (wDen j)
  let hψ₀ := eval₂_injective_of_ratInv v wNum wDen hwDen heval_wDen_at_v h_wv
  let hφ₀ := eval₂_injective_of_ratInv w vNum vDen hvDen heval_vDen_at_w h_vw
  let φ : RatFunc n →+* RatFunc n := IsFractionRing.lift hφ₀
  let ψ : RatFunc n →+* RatFunc n := IsFractionRing.lift hψ₀
  have hφ_comp := lift_comp_algebraMap_eq v hφ₀
  have hψ_comp := lift_comp_algebraMap_eq w hψ₀
  have hψφ : ∀ x : RatFunc n, ψ (φ x) = x := by
    have hhom : ψ.comp φ = RingHom.id (RatFunc n) := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (PolyRing n)) ?_
      refine MvPolynomial.ringHom_ext' ?_ ?_
      · ext z
        have h1 := RingHom.congr_fun hφ_comp (MvPolynomial.C z)
        have h2 := RingHom.congr_fun hψ_comp (MvPolynomial.C z)
        simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C] at h1 h2
        change ψ (φ (algebraMap (PolyRing n) (RatFunc n) (MvPolynomial.C z))) =
          algebraMap (PolyRing n) (RatFunc n) (MvPolynomial.C z)
        rw [h1, ← const_def, ← c_eq_algebraMap, h2, c_eq_algebraMap, const_def]
      · intro i
        have h1 := RingHom.congr_fun hφ_comp (MvPolynomial.X i)
        simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at h1
        change ψ (φ (algebraMap (PolyRing n) (RatFunc n) (MvPolynomial.X i))) = gen i
        rw [h1]
        dsimp [v]
        rw [map_div₀]
        have hnum := RingHom.congr_fun hψ_comp (vNum i)
        have hden := RingHom.congr_fun hψ_comp (vDen i)
        simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom] at hnum hden
        rw [hnum, hden, h_vw i, mul_div_cancel_right₀ _ (heval_vDen_at_w i)]
    exact fun x ↦ RingHom.congr_fun hhom x
  have hφψ : ∀ x : RatFunc n, φ (ψ x) = x := by
    have hhom : φ.comp ψ = RingHom.id (RatFunc n) := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (PolyRing n)) ?_
      refine MvPolynomial.ringHom_ext' ?_ ?_
      · ext z
        have h1 := RingHom.congr_fun hφ_comp (MvPolynomial.C z)
        have h2 := RingHom.congr_fun hψ_comp (MvPolynomial.C z)
        simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C] at h1 h2
        change φ (ψ (algebraMap (PolyRing n) (RatFunc n) (MvPolynomial.C z))) =
          algebraMap (PolyRing n) (RatFunc n) (MvPolynomial.C z)
        rw [h2, ← const_def, ← c_eq_algebraMap, h1, c_eq_algebraMap, const_def]
      · intro i
        have h2 := RingHom.congr_fun hψ_comp (MvPolynomial.X i)
        simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at h2
        change φ (ψ (algebraMap (PolyRing n) (RatFunc n) (MvPolynomial.X i))) = gen i
        rw [h2]
        dsimp [w]
        rw [map_div₀]
        have hnum := RingHom.congr_fun hφ_comp (wNum i)
        have hden := RingHom.congr_fun hφ_comp (wDen i)
        simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom] at hnum hden
        rw [hnum, hden, h_wv i, mul_div_cancel_right₀ _ (heval_wDen_at_v i)]
    exact fun x ↦ RingHom.congr_fun hhom x
  { φ with invFun := ψ, left_inv := hψφ, right_inv := hφψ }

theorem mkBiratEquiv_apply_gen {n : ℕ} {vNum vDen wNum wDen : Fin n → PolyRing n}
    {hvDen hwDen heval_wDen_at_v heval_vDen_at_w h_wv h_vw} (i : Fin n) :
    mkBiratEquiv vNum vDen wNum wDen hvDen hwDen heval_wDen_at_v heval_vDen_at_w
      h_wv h_vw (gen i) =
      algebraMap (PolyRing n) (RatFunc n) (vNum i) /
        algebraMap (PolyRing n) (RatFunc n) (vDen i) := by
  dsimp [mkBiratEquiv, gen]
  simp [IsFractionRing.lift_algebraMap]

theorem mkBiratEquiv_fixesC {n : ℕ} {vNum vDen wNum wDen : Fin n → PolyRing n}
    {hvDen hwDen heval_wDen_at_v heval_vDen_at_w h_wv h_vw} :
    FixesC (mkBiratEquiv vNum vDen wNum wDen hvDen hwDen heval_wDen_at_v heval_vDen_at_w
      h_wv h_vw) := by
  intro z
  dsimp [mkBiratEquiv]
  rw [← c_eq_algebraMap, IsFractionRing.lift_algebraMap]
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  exact (c_eq_algebraMap z).symm

/-- Construct a birational involution on `RatFunc n` from self-inverse rational expressions. -/
def mkBiratInvolution {n : ℕ} (vNum vDen : Fin n → PolyRing n)
    (hvDen : ∀ i : Fin n, vDen i ≠ 0)
    (hevalDen : ∀ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n))
      (fun j ↦ algebraMap (PolyRing n) (RatFunc n) (vNum j) /
        algebraMap (PolyRing n) (RatFunc n) (vDen j)) (vDen i) ≠ 0)
    (hinv : ∀ i : Fin n, MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n))
      (fun j ↦ algebraMap (PolyRing n) (RatFunc n) (vNum j) /
        algebraMap (PolyRing n) (RatFunc n) (vDen j)) (vNum i) =
      gen i * MvPolynomial.eval₂ (algebraMap ℂ (RatFunc n))
        (fun j ↦ algebraMap (PolyRing n) (RatFunc n) (vNum j) /
          algebraMap (PolyRing n) (RatFunc n) (vDen j)) (vDen i)) :
    RatFunc n ≃+* RatFunc n :=
  mkBiratEquiv vNum vDen vNum vDen hvDen hvDen hevalDen hevalDen hinv hinv

theorem mkBiratInvolution_apply_gen {n : ℕ} {vNum vDen : Fin n → PolyRing n}
    {hvDen hevalDen hinv} (i : Fin n) :
    mkBiratInvolution vNum vDen hvDen hevalDen hinv (gen i) =
      algebraMap (PolyRing n) (RatFunc n) (vNum i) /
        algebraMap (PolyRing n) (RatFunc n) (vDen i) :=
  mkBiratEquiv_apply_gen i

theorem mkBiratInvolution_fixesC {n : ℕ} {vNum vDen : Fin n → PolyRing n}
    {hvDen hevalDen hinv} :
    FixesC (mkBiratInvolution vNum vDen hvDen hevalDen hinv) :=
  mkBiratEquiv_fixesC

theorem mkBiratInvolution_sq {n : ℕ} {vNum vDen : Fin n → PolyRing n}
    {hvDen hevalDen hinv} :
    compAut (mkBiratInvolution vNum vDen hvDen hevalDen hinv)
      (mkBiratInvolution vNum vDen hvDen hevalDen hinv) = RingEquiv.refl (RatFunc n) :=
  RingEquiv.ext fun x ↦ (mkBiratInvolution vNum vDen hvDen hevalDen hinv).left_inv x

end BirationalLifting

section MonomialSubstitutions

/-- Monomial power substitution $X_i \mapsto X_i^{k_i}$ on `PolyRing n`. -/
def substPowPoly {n : ℕ} (k : Fin n → ℕ) : PolyRing n →+* PolyRing n :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin n ↦ MvPolynomial.X i ^ k i)

/-- Unfolding lemma for `substPowPoly`. -/
theorem substPowPoly_def {n : ℕ} (k : Fin n → ℕ) :
    substPowPoly k =
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin n ↦ MvPolynomial.X i ^ k i) := by
  rfl

/-- Evaluation of `substPowPoly` on scalar constants. -/
@[simp] theorem substPowPoly_C {n : ℕ} (k : Fin n → ℕ) (z : ℂ) :
    substPowPoly k (MvPolynomial.C z) = MvPolynomial.C z := by
  rw [substPowPoly_def, MvPolynomial.eval₂Hom_C]

/-- Evaluation of `substPowPoly` on coordinate indeterminates. -/
@[simp] theorem substPowPoly_X {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    substPowPoly k (MvPolynomial.X i) = MvPolynomial.X i ^ k i := by
  rw [substPowPoly_def, MvPolynomial.eval₂Hom_X']

private def scaleDeg {n : ℕ} (k : Fin n → ℕ) (m : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i ↦ k i * m i) (fun _ _ ↦ Finset.mem_univ _)

private lemma scaleDeg_injective {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i : Fin n, 0 < k i) :
    Function.Injective (scaleDeg k) := by
  intro m₁ m₂ h
  ext i
  have hi := DFunLike.congr_fun h i
  simp only [scaleDeg, Finsupp.onFinset_apply] at hi
  exact Nat.eq_of_mul_eq_mul_left (hk i) hi

private lemma scaleDeg_support {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i : Fin n, 0 < k i)
    (m : Fin n →₀ ℕ) : (scaleDeg k m).support = m.support := by
  ext i
  simp only [Finsupp.mem_support_iff, scaleDeg, Finsupp.onFinset_apply]
  exact mul_ne_zero_iff.trans (and_iff_right (Nat.ne_of_gt (hk i)))

private lemma substPowPoly_monomial {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i : Fin n, 0 < k i)
    (m : Fin n →₀ ℕ) (z : ℂ) :
    substPowPoly k (MvPolynomial.monomial m z) = MvPolynomial.monomial (scaleDeg k m) z := by
  simp only [substPowPoly, MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C]
  congr 1
  simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.eval₂Hom_X', scaleDeg_support hk]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [scaleDeg]
  rw [Finsupp.onFinset_apply, ← pow_mul]

private lemma coeff_substPowPoly {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i : Fin n, 0 < k i)
    (P : PolyRing n) (m : Fin n →₀ ℕ) :
    (substPowPoly k P).coeff (scaleDeg k m) = P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n' z =>
    rw [substPowPoly_monomial hk, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : n' = m
    · subst h; simp
    · have hs : scaleDeg k n' ≠ scaleDeg k m := fun heq ↦ h (scaleDeg_injective hk heq)
      simp [h, hs]

/-- Monomial power substitution $X_i \mapsto X_i^{k_i}$ is injective whenever $k_i > 0$. -/
theorem substPowPoly_injective {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i : Fin n, 0 < k i) :
    Function.Injective (substPowPoly k) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro P hP
  ext m
  rw [← coeff_substPowPoly hk, hP]
  rfl

/-- Field embedding $X_i \mapsto X_i^{k_i}$ on `RatFunc n` when all exponents are positive. -/
def substPowRat {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i : Fin n, 0 < k i) :
    RatFunc n →+* RatFunc n :=
  IsFractionRing.lift
    (g := (algebraMap (PolyRing n) (RatFunc n)).comp (substPowPoly k))
    ((IsFractionRing.injective (PolyRing n) (RatFunc n)).comp (substPowPoly_injective hk))

theorem substPowRat_const {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i : Fin n, 0 < k i) (z : ℂ) :
    substPowRat hk (const n z) = const n z := by
  rw [const_def, IsScalarTower.algebraMap_apply ℂ (PolyRing n) (RatFunc n),
    MvPolynomial.algebraMap_eq, substPowRat, IsFractionRing.lift_algebraMap]
  simp only [RingHom.comp_apply, substPowPoly, MvPolynomial.eval₂Hom_C]

theorem substPowRat_gen {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i : Fin n, 0 < k i) (i : Fin n) :
    substPowRat hk (gen i) = gen i ^ k i := by
  rw [gen_def, substPowRat, IsFractionRing.lift_algebraMap]
  simp only [RingHom.comp_apply, substPowPoly, MvPolynomial.eval₂Hom_X', map_pow, ← gen_def]

end MonomialSubstitutions

end Papers.arxiv_2503_06013
