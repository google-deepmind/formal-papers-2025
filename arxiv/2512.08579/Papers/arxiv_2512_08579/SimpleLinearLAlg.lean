module

/-
Source paper attribution (adapted work):
Title: L-algebras and their ideals: from simplicity to semidirect products
Authors: Silvia Properzi, Yufei Qin
Copyright © 2025 Silvia Properzi, Yufei Qin
Source: https://arxiv.org/abs/2512.08579 (arXiv:2512.08579v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation notice: AI-generated Lean 4 formalization adapted from the arXiv preprint.
Disclaimer: Provided "as is" without warranty of any kind (CC BY 4.0 §5).
No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2512_08579.Prerequisites.Logic.QuantumAlgebra.LAlgebraIdeal
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option

/-!
# Simple Linear L-Algebras and Classification of $\mathbf{A}_n$

This module formalizes the ideal theory and classification of finite simple linear L-algebras:

- Strict monotonicity of left multiplication below `x` and the KL property for well-founded and
  finite linear L-algebras (`linear_lMul_strictAnti_right`, `linear_kl_of_wellFoundedLT`,
  `linear_kl_of_finite`, `linearToKLAlgebra`).
- Descending chain representation `linearChainEquiv` and invariance under upsets determined by
  invariant elements (`invariant_under_ideal`).
- Characterization of ideals (`ideal_iff_of_chain`, `set_is_ideal_iff_of_chain`) and primality of
  all proper ideals (`isPrime_iff_ne_top_of_finite_linear`, `primeSpectrumEquivProperIdeals`) in
  finite linear L-algebras.
- The finite simple linear CKL-algebras `SimpleChainLAlg n` (`\mathbf{A}_n` for `n ≥ 1`), their
  initial L-subalgebras `linearInitSubalgebra`, the unique one-element extension construction on
  `Option X` (`linearExtensionLAlgebra`, `extension_linearLalg`), and the inductive classification
  theorem `simple_linear_iso_simpleChainLAlg`.

All results are verified under standard Lean axioms (`0` sorry).
-/

public section

namespace Papers.arxiv_2512_08579

open QuantumAlgebra
open QuantumAlgebra.LAlgebra

section LinearIsKL

@[instance_reducible]
private def localPartialOrder (X : Type*) [A : LAlgebra X] : PartialOrder X where
  toLE := A.toLE
  le_refl := LAlgebra.le_refl
  le_trans _ _ _ := LAlgebra.le_trans
  le_antisymm _ _ := LAlgebra.le_antisymm

@[instance_reducible]
private noncomputable def localLinearOrder {X : Type*} [A : LAlgebra X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) : LinearOrder X where
  toPartialOrder := localPartialOrder X
  le_total := htot
  toDecidableLE := Classical.decRel _

private lemma lMul_mono_right {X : Type*} [LAlgebra X] {u v : X} (h : u ≤ v) (a : X) :
    lMul a u ≤ lMul a v := by
  rw [le_iff_lMul_eq_one] at h ⊢
  rw [cycloid a u v, h, lMul_one]

/-- In any L-algebra, left multiplication `lMul x` is strictly monotone on the downset of `x`:
if `z < y ≤ x`, then `lMul x z < lMul x y` (expressed in terms of `≤` and `≠`). -/
theorem lMul_strictMono_right_of_le {X : Type*} [LAlgebra X] {x y z : X}
    (hzy : z ≤ y ∧ z ≠ y) (hyx : y ≤ x) : lMul x z ≤ lMul x y ∧ lMul x z ≠ lMul x y := by
  refine ⟨lMul_mono_right hzy.1 x, fun heq ↦ hzy.2 ?_⟩
  have h1 : lMul y z = 1 := by
    calc
      lMul y z = lMul 1 (lMul y z) := (one_lMul _).symm
      _ = lMul (lMul y x) (lMul y z) := by rw [(le_iff_lMul_eq_one y x).1 hyx]
      _ = lMul (lMul x y) (lMul x z) := cycloid y x z
      _ = lMul (lMul x y) (lMul x y) := by rw [heq]
      _ = 1 := lMul_self _
  exact LAlgebra.le_antisymm hzy.1 ((le_iff_lMul_eq_one y z).2 h1)

/-- In a linear L-algebra, if `z < y ≤ x`, then `lMul x z < lMul x y`. -/
theorem linear_lMul_strictAnti_right {X : Type*} [LAlgebra X] [LT X]
    (hlt : ∀ a b : X, a < b ↔ a ≤ b ∧ ¬ b ≤ a)
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {x y z : X} (h : z < y ∧ y ≤ x) :
    lMul x z < lMul x y := by
  rcases (hlt z y).1 h.1 with ⟨hzy, hnyz⟩
  have hmon := lMul_strictMono_right_of_le ⟨hzy, fun heq ↦ hnyz (heq ▸ LAlgebra.le_refl z)⟩ h.2
  refine (hlt _ _).2 ⟨hmon.1, fun hle ↦ (htot (lMul x z) (lMul x y)).elim
    (fun h1 ↦ hmon.2 (LAlgebra.le_antisymm h1 hle))
    (fun _ ↦ hmon.2 (LAlgebra.le_antisymm hmon.1 hle))⟩

/-- Every well-founded linear L-algebra satisfies the KL inequality `y ≤ lMul x y`. -/
theorem linear_kl_of_wellFoundedLT {X : Type*} [LAlgebra X] [LT X]
    (hlt : ∀ a b : X, a < b ↔ a ≤ b ∧ ¬ b ≤ a) [WellFoundedLT X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) : ∀ x y : X, y ≤ lMul x y := by
  intro x y
  refine (wellFounded_lt : WellFounded (· < · : X → X → Prop)).induction
    (C := fun z ↦ z ≤ lMul x z) y fun y ih ↦ ?_
  by_contra hnle
  have hxy_lt : lMul x y < y := (hlt _ _).2 ⟨(htot y (lMul x y)).resolve_left hnle, hnle⟩
  have hyx : y ≤ x := (htot x y).resolve_left fun hxy ↦
    hnle ((le_iff_lMul_eq_one x y).1 hxy ▸ le_one y)
  exact ((hlt _ _).1 (linear_lMul_strictAnti_right hlt htot ⟨hxy_lt, hyx⟩)).2
    (ih (lMul x y) hxy_lt)

/-- Every finite linear L-algebra satisfies the KL inequality `y ≤ lMul x y`. -/
theorem linear_kl_of_finite {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) : ∀ x y : X, y ≤ lMul x y := by
  let _ : PartialOrder X := localPartialOrder X
  exact linear_kl_of_wellFoundedLT (fun _ _ ↦ lt_iff_le_not_ge) htot

/-- Construct a `KLAlgebra` instance from a well-founded linear L-algebra. -/
@[instance_reducible]
def linearToKLAlgebraOfWellFoundedLT {X : Type*} [A : LAlgebra X] [LT X]
    (hlt : ∀ a b : X, a < b ↔ a ≤ b ∧ ¬ b ≤ a) [WellFoundedLT X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) : KLAlgebra X where
  toLAlgebra := A
  lMul_lMul_self x y :=
    (le_iff_lMul_eq_one x (lMul y x)).1 (linear_kl_of_wellFoundedLT hlt htot y x)

/-- Construct a `KLAlgebra` instance from a finite linear L-algebra. -/
@[instance_reducible]
def linearToKLAlgebra {X : Type*} [A : LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) : KLAlgebra X where
  toLAlgebra := A
  lMul_lMul_self x y := (le_iff_lMul_eq_one x (lMul y x)).1 (linear_kl_of_finite htot y x)

end LinearIsKL

section ChainAndInvariance

private lemma mem_lIci {X : Type*} [LAlgebra X] {a b : X} :
    b ∈ @Set.Ici X (LAlgebra.toPartialOrder X).toPreorder a ↔ a ≤ b :=
  toPartialOrder_le_iff a b

private noncomputable def univOrderIso {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {n : ℕ} (hcard : Fintype.card X = n) : Fin n ≃o X :=
  let _ : LinearOrder X := localLinearOrder htot
  (Finset.univ.orderIsoOfFin (by simpa using hcard)).trans
    { toFun := Subtype.val, invFun := fun a ↦ ⟨a, Finset.mem_univ a⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- Descending bijection `Fin n ≃ X` (`x 0 > x 1 > ... > x (n - 1)`) for any finite linear
L-algebra of cardinality `n`. -/
noncomputable def linearChainEquiv {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {n : ℕ} (hcard : Fintype.card X = n) : Fin n ≃ X :=
  Fin.revPerm.trans (univOrderIso htot hcard).toEquiv

/-- `linearChainEquiv` is bijective. -/
lemma linearChainEquiv_bijective {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {n : ℕ} (hcard : Fintype.card X = n) :
    Function.Bijective (linearChainEquiv htot hcard) :=
  (linearChainEquiv htot hcard).bijective

/-- Order-reversing characterization of `linearChainEquiv`: `x i ≤ x j ↔ j ≤ i`. -/
lemma linearChainEquiv_le_iff {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {n : ℕ} (hcard : Fintype.card X = n) (i j : Fin n) :
    linearChainEquiv htot hcard i ≤ linearChainEquiv htot hcard j ↔ j ≤ i := by
  change univOrderIso htot hcard (Fin.revPerm i) ≤ univOrderIso htot hcard (Fin.revPerm j) ↔ j ≤ i
  rw [(univOrderIso htot hcard).le_iff_le]; exact Fin.rev_le_rev

/-- `linearChainEquiv` is strictly antitone with respect to any compatible strict order. -/
lemma linearChainEquiv_strictAnti {X : Type*} [LAlgebra X] [LT X]
    (hlt : ∀ a b : X, a < b ↔ a ≤ b ∧ ¬ b ≤ a) [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {n : ℕ} (hcard : Fintype.card X = n) :
    ∀ ⦃i j : Fin n⦄, i < j →
      linearChainEquiv htot hcard j < linearChainEquiv htot hcard i := fun i j hij ↦
  (hlt _ _).2 ⟨(linearChainEquiv_le_iff htot hcard j i).2 (le_of_lt hij),
    by rw [linearChainEquiv_le_iff htot hcard i j]; exact not_le_of_gt hij⟩

/-- In any descending bijection `x : Fin n → X` with `x i ≤ x j ↔ j ≤ i`, `x 0 = 1`. -/
lemma chain_zero_eq_one {X : Type*} [LAlgebra X] {n : ℕ} (x : Fin n → X)
    (hbij : Function.Bijective x) (hanti : ∀ i j : Fin n, x i ≤ x j ↔ j ≤ i)
    (hn : 0 < n) : x ⟨0, hn⟩ = 1 := by
  obtain ⟨k, hk⟩ := hbij.2 (1 : X)
  have hk0 : k ≤ ⟨0, hn⟩ := (hanti ⟨0, hn⟩ k).1 (hk ▸ le_one (x ⟨0, hn⟩))
  exact (Fin.ext (Nat.le_zero.mp hk0) : k = ⟨0, hn⟩) ▸ hk

/-- `linearChainEquiv` maps `0` to `1`. -/
lemma linearChainEquiv_zero {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {n : ℕ} (hcard : Fintype.card X = n) (hn : 0 < n) :
    linearChainEquiv htot hcard ⟨0, hn⟩ = 1 :=
  chain_zero_eq_one (linearChainEquiv htot hcard) (linearChainEquiv_bijective htot hcard)
    (linearChainEquiv_le_iff htot hcard) hn

private lemma chain_total {X : Type*} [LAlgebra X] {n : ℕ} (x : Fin n → X)
    (hbij : Function.Bijective x) (hanti : ∀ i j : Fin n, x i ≤ x j ↔ j ≤ i) :
    ∀ a b : X, a ≤ b ∨ b ≤ a := fun a b ↦ by
  obtain ⟨i, rfl⟩ := hbij.2 a; obtain ⟨j, rfl⟩ := hbij.2 b
  exact (le_total i j).elim (fun h ↦ Or.inr ((hanti j i).2 h)) (fun h ↦ Or.inl ((hanti i j).2 h))

private lemma chain_kl {X : Type*} [LAlgebra X] {n : ℕ} (x : Fin n → X)
    (hbij : Function.Bijective x) (hanti : ∀ i j : Fin n, x i ≤ x j ↔ j ≤ i) :
    ∀ a b : X, b ≤ lMul a b :=
  let _ : Finite X := Finite.of_surjective x hbij.2
  linear_kl_of_finite (chain_total x hbij hanti)

/-- If `x_{i+1}` is invariant in a finite linear L-algebra `X = {x_0 > ... > x_{n-1}}` and
`I = Set.Ici (x i)`, then `lMul a b = b` for all `a ∈ I` and `b ∉ I`. -/
theorem invariant_under_ideal {X : Type*} [LAlgebra X] {n : ℕ} (x : Fin n → X)
    (hbij : Function.Bijective x) (hanti : ∀ i j : Fin n, x i ≤ x j ↔ j ≤ i)
    {i : ℕ} (hi : i + 1 < n) (hinv : IsInvariantElem (x ⟨i + 1, hi⟩)) :
    let I : Set X := @Set.Ici X (LAlgebra.toPartialOrder X).toPreorder
      (x ⟨i, Nat.lt_of_succ_lt hi⟩)
    ∀ a ∈ I, ∀ b ∉ I, lMul a b = b := by
  intro I a ha b hb
  have ha_le : x ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ a := mem_lIci.1 ha
  obtain ⟨k, rfl⟩ := hbij.2 b
  have hk_gt : i < k.val := Nat.lt_of_not_ge fun hle ↦
    hb (mem_lIci.2 ((hanti _ _).2 (Fin.mk_le_mk.mpr hle)))
  suffices hstep : ∀ (d : ℕ) (hd : i + 1 + d < n), lMul a (x ⟨i + 1 + d, hd⟩) = x ⟨i + 1 + d, hd⟩
  by
    have hk' : x ⟨i + 1 + (k.val - (i + 1)), by omega⟩ = x k :=
      congrArg x (Fin.ext (by dsimp only; omega))
    exact hk' ▸ hstep (k.val - (i + 1)) (by omega)
  intro d; induction d with
  | zero =>
    intro hd
    refine (isInvariantElem_iff.1 hinv) a
      ⟨LAlgebra.le_trans ((hanti _ _).2 (Fin.mk_le_mk.mpr (Nat.le_succ i))) ha_le, fun heq ↦ ?_⟩
    have : i + 1 ≤ i := Fin.mk_le_mk.mp ((hanti _ _).1 (heq ▸ ha_le)); omega
  | succ d ih =>
    intro hd; have hd0 : i + 1 + d < n := by omega
    have hsucc_lt : x ⟨i + 1 + (d + 1), hd⟩ ≤ x ⟨i + 1 + d, hd0⟩ ∧
        x ⟨i + 1 + (d + 1), hd⟩ ≠ x ⟨i + 1 + d, hd0⟩ :=
      ⟨(hanti _ _).2 (Fin.mk_le_mk.mpr (by omega)), fun heq ↦ by
        have := congrArg Fin.val (hbij.1 heq); dsimp only at this; omega⟩
    have hmono := lMul_strictMono_right_of_le hsucc_lt
      (LAlgebra.le_trans ((hanti _ _).2 (Fin.mk_le_mk.mpr (by omega))) ha_le)
    rw [ih hd0] at hmono
    have hkl := chain_kl x hbij hanti a (x ⟨i + 1 + (d + 1), hd⟩)
    obtain ⟨m, hm⟩ := hbij.2 (lMul a (x ⟨i + 1 + (d + 1), hd⟩)); rw [← hm] at hkl hmono
    have hm1 : m.val ≤ i + 1 + (d + 1) := (hanti _ _).1 hkl
    have hm2 : i + 1 + d ≤ m.val := (hanti _ _).1 hmono.1
    have hm_ne : m.val ≠ i + 1 + d := fun heq ↦ hmono.2 (congrArg x (Fin.ext heq))
    exact hm.symm.trans (congrArg x (Fin.ext (by dsimp only; omega)))

end ChainAndInvariance

section IdealsAndSpectrum

private lemma exists_ideal_of_upset {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (z : X)
    (hmul : ∀ a b : X, z ≤ a → ¬ z ≤ b → lMul a b = b) :
    ∃ I : Ideal X, ∀ a : X, a ∈ I ↔ z ≤ a := by
  let _ : KLAlgebra X := linearToKLAlgebra htot
  refine ⟨Ideal.ofKL {a : X | z ≤ a} (le_one z)
    (fun {a b} ha hab ↦ by_contra fun hb ↦ hb (hmul a b ha hb ▸ hab))
    (fun {a} b ha ↦ by
      by_cases hb : z ≤ b
      · exact LAlgebra.le_trans hb (KLAlgebra.le_lMul_left b (lMul a b))
      · rw [hmul a b ha hb, lMul_self]; exact le_one z),
    fun a ↦ Ideal.mem_ofKL _ _ _ _ a⟩

-- @probe_exempt
/-- Every ideal of a finite linear L-algebra `X = {x_0 > ... > x_{n-1}}` is an upset
`Set.Ici (x i)` where either `i = n - 1` or `x_{i+1}` is invariant. -/
theorem ideal_iff_of_chain {X : Type*} [LAlgebra X] {n : ℕ} (x : Fin n → X)
    (hbij : Function.Bijective x) (hanti : ∀ i j : Fin n, x i ≤ x j ↔ j ≤ i)
    (I : Ideal X) :
    ∃ i : Fin n,
      (i.val = n - 1 ∨ ∃ hi : i.val + 1 < n, IsInvariantElem (x ⟨i.val + 1, hi⟩)) ∧
      (I : Set X) = @Set.Ici X (LAlgebra.toPartialOrder X).toPreorder (x i) := by
  classical
  have hn : 0 < n := by obtain ⟨k, _⟩ := hbij.2 (1 : X); exact k.pos
  let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ x j ∈ I)
  have hS_ne : S.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (chain_zero_eq_one x hbij hanti hn) ▸ I.one_mem⟩⟩
  let i : Fin n := S.max' hS_ne
  have hi_mem : x i ∈ I := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hI_eq : (I : Set X) = @Set.Ici X (LAlgebra.toPartialOrder X).toPreorder (x i) := by
    ext a; rw [mem_lIci]
    refine ⟨fun ha ↦ ?_, fun hle ↦ I.mem_of_le hi_mem hle⟩
    obtain ⟨j, rfl⟩ := hbij.2 a
    exact (hanti i j).2 (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
  refine ⟨i, ?_, hI_eq⟩
  by_cases hlast : i.val = n - 1
  · exact Or.inl hlast
  · have hi1 : i.val + 1 < n := by omega
    refine Or.inr ⟨hi1, isInvariantElem_iff.2 fun y ⟨hy_le, hy_ne⟩ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hbij.2 y
    have hki : k ≤ i := Fin.mk_le_mk.mpr (by
      rcases eq_or_lt_of_le (Fin.mk_le_mk.mp ((hanti _ _).1 hy_le)) with heq | hlt
      · exact absurd (congrArg x (Fin.ext heq)).symm hy_ne
      · exact Nat.lt_succ_iff.mp hlt)
    have hnxI : x ⟨i.val + 1, hi1⟩ ∉ I := fun hmem ↦ by
      have hle : i.val + 1 ≤ i.val := S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      omega
    have hnxyI : lMul (x k) (x ⟨i.val + 1, hi1⟩) ∉ I :=
      fun hm ↦ hnxI (I.mem_of_lMul_mem (I.mem_of_le hi_mem ((hanti i k).2 hki)) hm)
    obtain ⟨m, hm⟩ := hbij.2 (lMul (x k) (x ⟨i.val + 1, hi1⟩))
    have hm_nle : ¬ m.val ≤ i.val := fun hmi ↦
      hnxyI (hm ▸ I.mem_of_le hi_mem ((hanti i m).2 (Fin.mk_le_mk.mpr hmi)))
    exact LAlgebra.le_antisymm
      (hm ▸ (hanti m ⟨i.val + 1, hi1⟩).2 (Fin.mk_le_mk.mpr (by omega)))
      (chain_kl x hbij hanti (x k) (x ⟨i.val + 1, hi1⟩))

-- @probe_exempt
/-- Characterization of subsets that are ideals of a finite linear L-algebra
`X = {x_0 > ... > x_{n-1}}`. -/
theorem set_is_ideal_iff_of_chain {X : Type*} [LAlgebra X] {n : ℕ} (x : Fin n → X)
    (hbij : Function.Bijective x) (hanti : ∀ i j : Fin n, x i ≤ x j ↔ j ≤ i) (s : Set X) :
    (∃ I : Ideal X, (I : Set X) = s) ↔
      ∃ i : Fin n,
        (i.val = n - 1 ∨ ∃ hi : i.val + 1 < n, IsInvariantElem (x ⟨i.val + 1, hi⟩)) ∧
        s = @Set.Ici X (LAlgebra.toPartialOrder X).toPreorder (x i) := by
  refine ⟨fun ⟨I, hI⟩ ↦ hI ▸ ideal_iff_of_chain x hbij hanti I, ?_⟩
  rintro ⟨i, hcond, rfl⟩
  rcases hcond with hlast | ⟨hi, hinv⟩
  · refine ⟨⊤, ?_⟩
    ext a; rw [Ideal.coe_top, mem_lIci]; simp only [Set.mem_univ, true_iff]
    obtain ⟨j, rfl⟩ := hbij.2 a; exact (hanti i j).2 (Fin.mk_le_mk.mpr (by omega))
  · have hfin : Finite X := Finite.of_surjective x hbij.2
    obtain ⟨I, hI⟩ := exists_ideal_of_upset (chain_total x hbij hanti) (x i) fun a b ha hb ↦
      invariant_under_ideal x hbij hanti hi hinv a (mem_lIci.2 ha) b (fun h ↦ hb (mem_lIci.1 h))
    exact ⟨I, by ext a; rw [SetLike.mem_coe, hI, mem_lIci]⟩

-- @probe_exempt
/-- Abstract characterization of ideals in any finite linear L-algebra: every ideal is `Set.Ici a`
where either `a` is minimal in `X` or the immediate predecessor below `a` is invariant. -/
theorem ideal_iff_of_finite_linear {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (I : Ideal X) :
    ∃ a : X, (I : Set X) = @Set.Ici X (LAlgebra.toPartialOrder X).toPreorder a ∧
      ((∀ b : X, a ≤ b) ∨ ∃ b : X, b ≤ a ∧ b ≠ a ∧ IsInvariantElem b ∧
        ∀ c : X, c ≤ a → c ≠ a → c ≤ b) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let x := linearChainEquiv htot (rfl : Fintype.card X = Fintype.card X)
  have hbij := linearChainEquiv_bijective htot (rfl : Fintype.card X = Fintype.card X)
  have hanti := linearChainEquiv_le_iff htot (rfl : Fintype.card X = Fintype.card X)
  obtain ⟨i, hcond, hi⟩ := ideal_iff_of_chain x hbij hanti I
  refine ⟨x i, hi, ?_⟩
  rcases hcond with hlast | ⟨hi1, hinv⟩
  · exact Or.inl fun b ↦ by
      obtain ⟨j, rfl⟩ := hbij.2 b; exact (hanti i j).2 (Fin.mk_le_mk.mpr (by omega))
  · refine Or.inr ⟨x ⟨i.val + 1, hi1⟩, (hanti _ _).2 (Fin.mk_le_mk.mpr (Nat.le_succ _)),
      fun heq ↦ by have : i.val + 1 = i.val := congrArg Fin.val (hbij.1 heq); omega, hinv,
      fun c hca hne ↦ ?_⟩
    obtain ⟨j, rfl⟩ := hbij.2 c
    have hij : i.val < j.val := lt_of_le_of_ne (Fin.mk_le_mk.mp ((hanti _ _).1 hca))
      fun heq ↦ hne (congrArg x (Fin.ext heq.symm))
    exact (hanti _ _).2 (Fin.mk_le_mk.mpr (by omega))

-- @probe_exempt
/-- Characterization of subsets that are ideals of an abstract finite linear L-algebra. -/
theorem set_is_ideal_iff_of_finite_linear {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (s : Set X) :
    (∃ I : Ideal X, (I : Set X) = s) ↔
      ∃ a : X, s = @Set.Ici X (LAlgebra.toPartialOrder X).toPreorder a ∧
        ((∀ b : X, a ≤ b) ∨ ∃ b : X, b ≤ a ∧ b ≠ a ∧ IsInvariantElem b ∧
          ∀ c : X, c ≤ a → c ≠ a → c ≤ b) := by
  refine ⟨fun ⟨I, hI⟩ ↦ hI ▸ ideal_iff_of_finite_linear htot I, ?_⟩
  rintro ⟨a, rfl, hcond⟩
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let n := Fintype.card X
  let x := linearChainEquiv htot (rfl : Fintype.card X = n)
  have hbij := linearChainEquiv_bijective htot (rfl : Fintype.card X = n)
  have hanti := linearChainEquiv_le_iff htot (rfl : Fintype.card X = n)
  obtain ⟨i, rfl⟩ := hbij.2 a; have hn : 0 < n := i.pos
  rw [set_is_ideal_iff_of_chain x hbij hanti]; refine ⟨i, ?_, rfl⟩
  rcases hcond with hmin | ⟨b, hba, hne, hinv, hmax⟩
  · have hle : n - 1 ≤ i.val := Fin.mk_le_mk.mp ((hanti i ⟨n - 1, by omega⟩).1 (hmin _))
    exact Or.inl (by omega)
  · obtain ⟨j, rfl⟩ := hbij.2 b
    have hij : i.val < j.val := lt_of_le_of_ne (Fin.mk_le_mk.mp ((hanti _ _).1 hba))
      fun heq ↦ hne (congrArg x (Fin.ext heq.symm))
    have hi1 : i.val + 1 < n := by omega
    have hsucc_lt : x ⟨i.val + 1, hi1⟩ ≤ x i ∧ x ⟨i.val + 1, hi1⟩ ≠ x i :=
      ⟨(hanti _ _).2 (Fin.mk_le_mk.mpr (Nat.le_succ _)), fun heq ↦ by
        have : i.val + 1 = i.val := congrArg Fin.val (hbij.1 heq); omega⟩
    have hji : j.val ≤ i.val + 1 := Fin.mk_le_mk.mp ((hanti _ _).1 (hmax _ hsucc_lt.1 hsucc_lt.2))
    exact Or.inr ⟨hi1, (Fin.ext (show i.val + 1 = j.val by omega) :
      (⟨i.val + 1, hi1⟩ : Fin n) = j) ▸ hinv⟩

/-- Any two ideals of a finite linear L-algebra are comparable by inclusion. -/
theorem ideal_isTotal_of_finite_linear {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (I J : Ideal X) : I ≤ J ∨ J ≤ I := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let x := linearChainEquiv htot rfl
  have hbij := linearChainEquiv_bijective htot rfl
  have hanti := linearChainEquiv_le_iff htot rfl
  obtain ⟨i, _, hi⟩ := ideal_iff_of_chain x hbij hanti I
  obtain ⟨j, _, hj⟩ := ideal_iff_of_chain x hbij hanti J
  rcases le_total i j with hij | hji
  · refine Or.inl fun a ha ↦ ?_; change a ∈ (J : Set X); rw [hj, mem_lIci]
    exact LAlgebra.le_trans ((hanti j i).2 hij) (mem_lIci.1 (hi ▸ ha))
  · refine Or.inr fun a ha ↦ ?_; change a ∈ (I : Set X); rw [hi, mem_lIci]
    exact LAlgebra.le_trans ((hanti i j).2 hji) (mem_lIci.1 (hj ▸ ha))

/-- Heyting implication `Ideal.lImp I P = ⊤` when `I ≤ P` in a finite linear L-algebra. -/
theorem ideal_lImp_eq_top_of_le {X : Type*} [LAlgebra X] {I P : Ideal X} (hIP : I ≤ P) :
    Ideal.lImp I P = ⊤ :=
  le_top.antisymm (Ideal.le_lImp_iff.mpr (inf_le_right.trans hIP))

/-- Heyting implication `Ideal.lImp I P = P` when `¬ I ≤ P` in a finite linear L-algebra. -/
theorem ideal_lImp_eq_right_of_not_le {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {I P : Ideal X} (hIP : ¬ I ≤ P) :
    Ideal.lImp I P = P := by
  apply _root_.le_antisymm
  · rcases ideal_isTotal_of_finite_linear htot I (Ideal.lImp I P) with hI | hImp
    · have h1 := Ideal.lImp_inf_le I P; rw [inf_eq_right.mpr hI] at h1; exact absurd h1 hIP
    · have h1 := Ideal.lImp_inf_le I P; rwa [inf_eq_left.mpr hImp] at h1
  · exact Ideal.le_lImp_iff.mpr inf_le_left

-- @probe_exempt
/-- Every proper ideal of a finite linear L-algebra is prime. -/
theorem isPrime_iff_ne_top_of_finite_linear {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {P : Ideal X} : P.IsPrime ↔ P ≠ ⊤ := by
  rw [Ideal.isPrime_iff_inf_le]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun I₁ I₂ hinf ↦ ?_⟩⟩
  rcases ideal_isTotal_of_finite_linear htot I₁ I₂ with h12 | h21
  · exact Or.inl ((inf_eq_left.mpr h12) ▸ hinf)
  · exact Or.inr ((inf_eq_right.mpr h21) ▸ hinf)

-- @probe_exempt
/-- The prime spectrum of a finite linear L-algebra is canonically equivalent to the set of
proper ideals. -/
noncomputable def primeSpectrumEquivProperIdeals {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) :
    PrimeSpectrum X ≃ {I : Ideal X // I ≠ ⊤} where
  toFun P := ⟨P.asIdeal, P.isPrime.ne_top⟩
  invFun I := ⟨I.1, (isPrime_iff_ne_top_of_finite_linear htot).2 I.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end IdealsAndSpectrum

section SimpleChainLAlg

/-- The family of finite simple linear CKL-algebras `\mathbf{A}_n` (`n ≥ 1`), with elements
`x_0 > x_1 > ... > x_{n-1}` and operation `x_i · x_j = x_{max(j - i, 0)}`. -/
@[ext]
structure SimpleChainLAlg (n : ℕ) [NeZero n] where
  /-- Underlying descending index `i : Fin n` corresponding to `x_i`. -/
  val : Fin n
  deriving DecidableEq

namespace SimpleChainLAlg

section

variable {n : ℕ} [NeZero n]

instance instFintype : Fintype (SimpleChainLAlg n) :=
  Fintype.ofEquiv (Fin n) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
lemma card_eq : Fintype.card (SimpleChainLAlg n) = n :=
  (Fintype.card_congr ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Fintype.card_fin n)

instance instOne : One (SimpleChainLAlg n) := ⟨⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩⟩
instance instLE : LE (SimpleChainLAlg n) := ⟨fun x y ↦ y.val ≤ x.val⟩
instance instLT : LT (SimpleChainLAlg n) := ⟨fun x y ↦ y.val < x.val⟩

@[simp] lemma val_one : ((1 : SimpleChainLAlg n).val : ℕ) = 0 := rfl
@[simp] lemma le_iff {x y : SimpleChainLAlg n} : x ≤ y ↔ y.val ≤ x.val := Iff.rfl
@[simp] lemma lt_iff {x y : SimpleChainLAlg n} : x < y ↔ y.val < x.val := Iff.rfl

instance instLinearOrder : LinearOrder (SimpleChainLAlg n) where
  toLE := instLE
  toLT := instLT
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ h1 h2 := Nat.le_trans h2 h1
  lt_iff_le_not_ge x y := by
    change y.val.val < x.val.val ↔ y.val.val ≤ x.val.val ∧ ¬ x.val.val ≤ y.val.val; omega
  le_antisymm _ _ h1 h2 := SimpleChainLAlg.ext (Fin.ext (Nat.le_antisymm h2 h1))
  le_total x y := Nat.le_total y.val.val x.val.val
  toDecidableLE x y := inferInstanceAs (Decidable (y.val ≤ x.val))
  toDecidableLT x y := inferInstanceAs (Decidable (y.val < x.val))
  toDecidableEq := inferInstance

/-- Canonical `CKLAlgebra` structure on `SimpleChainLAlg n` (`\mathbf{A}_n`). -/
instance instCKLAlgebra : CKLAlgebra (SimpleChainLAlg n) where
  toOne := instOne
  toLE := instLE
  lMul x y := ⟨⟨y.val.val - x.val.val, by omega⟩⟩
  one_lMul x := SimpleChainLAlg.ext (Fin.ext (by simp))
  lMul_one x := SimpleChainLAlg.ext (Fin.ext (by simp))
  lMul_self x := SimpleChainLAlg.ext (Fin.ext (by simp))
  cycloid x y z := SimpleChainLAlg.ext (Fin.ext (by dsimp only; omega))
  lMul_antisymm {x y} h1 h2 := SimpleChainLAlg.ext (Fin.ext (by
    have := congrArg (fun z ↦ z.val.val) h1; have := congrArg (fun z ↦ z.val.val) h2
    dsimp only at *; omega))
  le_iff_lMul_eq_one x y := ⟨fun h ↦ SimpleChainLAlg.ext (Fin.ext (by
    have := Fin.le_iff_val_le_val.mp h; simp only [val_one]; omega)),
    fun h ↦ Fin.le_iff_val_le_val.mpr (by
      have := (congrArg (fun z ↦ z.val.val) h).trans val_one; dsimp only at this; omega)⟩
  lMul_lMul_self x y := SimpleChainLAlg.ext (Fin.ext (by simp only [val_one]; omega))
  lMul_left_comm x y z := SimpleChainLAlg.ext (Fin.ext (by dsimp only; omega))

@[simp, grind =]
lemma val_lMul (x y : SimpleChainLAlg n) :
    ((lMul x y).val : ℕ) = y.val.val - x.val.val := rfl

lemma le_total (x y : SimpleChainLAlg n) : x ≤ y ∨ y ≤ x := _root_.le_total y.val x.val

/-- In `SimpleChainLAlg n`, an element `x_i` is invariant iff `i ≤ 1`. -/
theorem isInvariantElem_iff_val_le_one (x : SimpleChainLAlg n) :
    IsInvariantElem x ↔ x.val.val ≤ 1 := by
  simp only [isInvariantElem_iff]
  refine ⟨fun hinv ↦ ?_, fun hle y ⟨hxy, hne⟩ ↦ ?_⟩
  · by_contra hgt
    let y : SimpleChainLAlg n := ⟨⟨x.val.val - 1, by omega⟩⟩
    have hv := congrArg (fun z ↦ z.val.val) (hinv y
      ⟨Fin.le_iff_val_le_val.mpr (by dsimp [y]; omega), fun heq ↦ by
        have hv := congrArg (fun z ↦ z.val.val) heq; dsimp [y] at hv; omega⟩)
    rw [val_lMul] at hv; dsimp [y] at hv; omega
  · have hyx := Fin.le_iff_val_le_val.mp hxy
    have hnyx : y.val.val ≠ x.val.val := fun heq ↦ hne (SimpleChainLAlg.ext (Fin.ext heq.symm))
    have hy1 : y = 1 := SimpleChainLAlg.ext (Fin.ext (by rw [val_one]; omega))
    rw [hy1, one_lMul]

end

/-- Every `SimpleChainLAlg n` (`n ≥ 1`) is a simple L-algebra. -/
theorem isSimple (n : ℕ) [NeZero n] : LAlgebra.IsSimple (SimpleChainLAlg n) := by
  rw [isSimple_iff]; intro I
  let chain : Fin n → SimpleChainLAlg n := fun i ↦ ⟨i⟩
  have hbij : Function.Bijective chain := ⟨fun _ _ h ↦ congrArg val h, fun a ↦ ⟨a.val, rfl⟩⟩
  obtain ⟨k, hk_cond, hk_eq⟩ := ideal_iff_of_chain chain hbij (fun _ _ ↦ Iff.rfl) I
  rcases hk_cond with hlast | ⟨hk1, hinv⟩
  · right; ext a; simp only [Ideal.mem_top, iff_true]
    change a ∈ (I : Set (SimpleChainLAlg n)); rw [hk_eq, mem_lIci]
    exact Fin.le_iff_val_le_val.mpr (by change a.val.val ≤ k.val; omega)
  · have hle1 := (isInvariantElem_iff_val_le_one _).1 hinv
    have hk0 : k.val = 0 := by change k.val + 1 ≤ 1 at hle1; omega
    left; ext a; simp only [Ideal.mem_bot]
    change a ∈ (I : Set (SimpleChainLAlg n)) ↔ a = 1; rw [hk_eq, mem_lIci]
    rw [(SimpleChainLAlg.ext (Fin.ext hk0) : chain k = 1)]
    exact ⟨fun h ↦ eq_one_of_one_le h, fun h ↦ by rw [h]⟩

end SimpleChainLAlg

end SimpleChainLAlg

section InitialSubalgebra

/-- Minimum element of a finite linear L-algebra `X`. -/
noncomputable def linearMin {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) : X :=
  let _ : LinearOrder X := localLinearOrder htot
  Finset.univ.min' Finset.univ_nonempty

lemma linearMin_le {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (a : X) : linearMin htot ≤ a :=
  let _ : LinearOrder X := localLinearOrder htot
  Finset.univ.min'_le a (Finset.mem_univ a)

lemma linearMin_ne_one {X : Type*} [LAlgebra X] [Fintype X] [Nontrivial X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) : linearMin htot ≠ 1 := fun heq ↦ by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab ((eq_one_of_one_le (heq ▸ linearMin_le htot a)).trans
    (eq_one_of_one_le (heq ▸ linearMin_le htot b)).symm)

/-- Removing the minimum element `x_n` from a nontrivial finite linear L-algebra `X` yields an
L-subalgebra `Y = X \ {x_n}`. -/
noncomputable def linearInitSubalgebra {X : Type*} [LAlgebra X] [Fintype X] [Nontrivial X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) : LAlgebra.Subalgebra X where
  carrier := {a : X | a ≠ linearMin htot}
  one_mem' := (linearMin_ne_one htot).symm
  lMul_mem' {a b} _ hb heq := hb (LAlgebra.le_antisymm
    (heq ▸ linear_kl_of_finite htot a b) (linearMin_le htot b))

@[simp]
lemma mem_linearInitSubalgebra {X : Type*} [LAlgebra X] [Fintype X] [Nontrivial X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {a : X} :
    a ∈ linearInitSubalgebra htot ↔ a ≠ linearMin htot := Iff.rfl

lemma linearInitSubalgebra_card {X : Type*} [LAlgebra X] [Fintype X] [Nontrivial X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) [Fintype (linearInitSubalgebra htot)] :
    Fintype.card (linearInitSubalgebra htot) + 1 = Fintype.card X := by
  classical
  rw [show Fintype.card (linearInitSubalgebra htot) =
      Fintype.card {a : X // ¬ a = linearMin htot} from Fintype.card_congr (Equiv.refl _),
    Fintype.card_subtype_compl (· = linearMin htot), Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel Fintype.card_pos

lemma linearInitSubalgebra_total {X : Type*} [LAlgebra X] [Fintype X] [Nontrivial X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (a b : linearInitSubalgebra htot) : a ≤ b ∨ b ≤ a := by
  rw [Subalgebra.coe_le_iff, Subalgebra.coe_le_iff]; exact htot a.1 b.1

lemma isInvariantElem_linearInitSubalgebra_iff {X : Type*} [LAlgebra X] [Fintype X]
    [Nontrivial X] (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (a : linearInitSubalgebra htot) :
    IsInvariantElem a ↔ IsInvariantElem (a : X) := by
  simp only [isInvariantElem_iff]
  refine ⟨fun h y ⟨hay, hne⟩ ↦ ?_, fun h b ⟨hab, hne⟩ ↦ ?_⟩
  · have hy : y ≠ linearMin htot := fun heq ↦
      hne (LAlgebra.le_antisymm hay (heq ▸ linearMin_le htot a.1))
    have hstep := h ⟨y, hy⟩
      ⟨(Subalgebra.coe_le_iff _).2 hay, fun heq ↦ hne (congrArg Subtype.val heq)⟩
    exact (Subalgebra.coe_lMul _ ⟨y, hy⟩ a).symm.trans (congrArg Subtype.val hstep)
  · apply Subtype.ext; rw [Subalgebra.coe_lMul]
    exact h b.1 ⟨(Subalgebra.coe_le_iff _).1 hab, fun heq ↦ hne (Subtype.ext heq)⟩

/-- Every proper ideal `I` of a finite linear L-algebra `X` restricts faithfully to an ideal of
`linearInitSubalgebra htot` with identical underlying carrier in `X`. -/
theorem proper_ideal_linearInitSubalgebra {X : Type*} [LAlgebra X] [Fintype X] [Nontrivial X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {I : Ideal X} (hI : I ≠ ⊤) :
    let Y := linearInitSubalgebra htot
    let J : Ideal Y := Ideal.comap (Subalgebra.subtypeHom Y) I
    (I : Set X) = Subtype.val '' (J : Set Y) := by
  intro Y J
  have hmin : linearMin htot ∉ I := fun hmem ↦ hI (by
    ext a; simp only [Ideal.mem_top, iff_true]; exact I.mem_of_le hmem (linearMin_le htot a))
  ext a
  simp only [Set.mem_image, SetLike.mem_coe, J, Ideal.mem_comap, Subalgebra.subtypeHom_apply]
  exact ⟨fun ha ↦ ⟨⟨a, fun heq ↦ hmin (heq ▸ ha)⟩, ha, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩

private lemma invariant_mul_of_lt {Z : Type*} [LAlgebra Z] [Finite Z]
    (htot : ∀ x y : Z, x ≤ y ∨ y ≤ x) {z a b : Z} (hz : IsInvariantElem z)
    (hza : z ≤ a ∧ z ≠ a) (hbz : b ≤ z ∧ b ≠ z) : lMul a b = b := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  let n := Fintype.card Z
  let x := linearChainEquiv htot (rfl : Fintype.card Z = n)
  have hbij := linearChainEquiv_bijective htot (rfl : Fintype.card Z = n)
  have hanti := linearChainEquiv_le_iff htot (rfl : Fintype.card Z = n)
  obtain ⟨k, rfl⟩ := hbij.2 z; obtain ⟨m, rfl⟩ := hbij.2 a; obtain ⟨j, rfl⟩ := hbij.2 b
  have hmk : m.val < k.val := lt_of_le_of_ne ((hanti k m).1 hza.1)
    fun heq ↦ hza.2 (congrArg x (Fin.ext heq.symm))
  have hkj : k.val < j.val := lt_of_le_of_ne ((hanti j k).1 hbz.1)
    fun heq ↦ hbz.2 (congrArg x (Fin.ext heq.symm))
  let i := k.val - 1; have hi : i + 1 < n := by omega
  exact invariant_under_ideal x hbij hanti hi
    ((Fin.ext (by dsimp only [i]; omega) : (⟨i + 1, hi⟩ : Fin n) = k) ▸ hz)
    (x m) (mem_lIci.2 ((hanti _ _).2 (Fin.mk_le_mk.mpr (by omega))))
    (x j) fun hle ↦ by have := Fin.mk_le_mk.mp ((hanti _ _).1 (mem_lIci.1 hle)); omega

/-- If a nontrivial finite linear L-algebra `X` is simple, then its initial L-subalgebra
`linearInitSubalgebra htot` is also simple. -/
theorem isSimple_linearInitSubalgebra {X : Type*} [LAlgebra X] [Fintype X] [Nontrivial X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (hsimp : IsSimple X) :
    IsSimple (linearInitSubalgebra htot) := by
  classical
  let Y := linearInitSubalgebra htot
  let m := Fintype.card Y
  have hm_pos : 0 < m := Fintype.card_pos
  let htotY := linearInitSubalgebra_total htot
  let y := linearChainEquiv htotY (rfl : Fintype.card Y = m)
  have hbij := linearChainEquiv_bijective htotY (rfl : Fintype.card Y = m)
  have hanti := linearChainEquiv_le_iff htotY (rfl : Fintype.card Y = m)
  rw [isSimple_iff]; intro J
  obtain ⟨k, hk_cond, hk_eq⟩ := ideal_iff_of_chain y hbij hanti J
  rcases hk_cond with hlast | ⟨hk1, hinv⟩
  · right; ext a; simp only [Ideal.mem_top, iff_true]
    change a ∈ (J : Set Y); rw [hk_eq, mem_lIci]
    obtain ⟨j, rfl⟩ := hbij.2 a; exact (hanti k j).2 (Fin.mk_le_mk.mpr (by omega))
  · by_cases hk0 : k.val = 0
    · left; ext a; simp only [Ideal.mem_bot]
      change a ∈ (J : Set Y) ↔ a = 1; rw [hk_eq, mem_lIci]
      have hy0 : y k = 1 :=
        (Fin.ext hk0 : k = ⟨0, hm_pos⟩) ▸ chain_zero_eq_one y hbij hanti hm_pos
      rw [hy0]; exact ⟨fun h ↦ eq_one_of_one_le h, fun h ↦ by rw [h]; exact LAlgebra.le_refl _⟩
    · exfalso
      let pY := y ⟨k.val + 1, hk1⟩
      have hp_inv : IsInvariantElem (pY : X) :=
        (isInvariantElem_linearInitSubalgebra_iff htot pY).1 hinv
      have hpy_lt : (pY : X) ≤ (y k : X) ∧ (pY : X) ≠ (y k : X) :=
        ⟨(Subalgebra.coe_le_iff Y).1 ((hanti _ _).2 (Fin.mk_le_mk.mpr (by omega))), fun heq ↦ by
          have := congrArg Fin.val (hbij.1 (Subtype.ext heq)); dsimp only at this; omega⟩
      have hmul_below : ∀ a b : X, (y k : X) ≤ a → ¬ (y k : X) ≤ b → lMul a b = b :=
        fun a b ha hb ↦ by
          have hpa : (pY : X) ≤ a ∧ (pY : X) ≠ a := ⟨LAlgebra.le_trans hpy_lt.1 ha, fun heq ↦
            hpy_lt.2 (LAlgebra.le_antisymm hpy_lt.1 (heq ▸ ha))⟩
          have hba : b ≤ (pY : X) := by
            by_cases hbmin : b = linearMin htot
            · exact hbmin ▸ linearMin_le htot _
            · obtain ⟨j, hj⟩ := hbij.2 ⟨b, hbmin⟩
              have hkj : k.val < j.val := lt_of_not_ge fun hle ↦ hb (by
                have hle' := (Subalgebra.coe_le_iff Y).1 ((hanti k j).2 (Fin.mk_le_mk.mpr hle))
                rwa [hj] at hle')
              exact (Subalgebra.coe_le_iff Y).1
                (hj ▸ (hanti j ⟨k.val + 1, hk1⟩).2 (Fin.mk_le_mk.mpr (by omega)))
          by_cases hbp : b = (pY : X)
          · exact hbp ▸ (isInvariantElem_iff.1 hp_inv) a hpa
          · exact invariant_mul_of_lt htot hp_inv hpa ⟨hba, hbp⟩
      obtain ⟨I, hI⟩ := exists_ideal_of_upset htot (y k : X) hmul_below
      rcases (isSimple_iff.1 hsimp) I with hbot | htop
      · have hyk_mem : (y k : X) ∈ I := (hI _).2 (LAlgebra.le_refl _)
        rw [hbot, Ideal.mem_bot] at hyk_mem
        exact hk0 (congrArg Fin.val (hbij.1 ((Subtype.ext hyk_mem : y k = 1).trans
          (chain_zero_eq_one y hbij hanti hm_pos).symm)))
      · have hmem : linearMin htot ∈ I := htop ▸ Ideal.mem_top _
        exact (y k).2 (LAlgebra.le_antisymm ((hI _).1 hmem) (linearMin_le htot (y k).1))

end InitialSubalgebra

section ExtensionLinearLAlg

/-- Any finite linear L-algebra possesses a smallest invariant element. -/
theorem exists_smallest_invariantElem {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) :
    ∃ p : X, IsInvariantElem p ∧ ∀ q : X, IsInvariantElem q → p ≤ q := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : LinearOrder X := localLinearOrder htot
  let S : Finset X := Finset.univ.filter IsInvariantElem
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isInvariantElem_one⟩⟩
  exact ⟨S.min' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2,
    fun q hq ↦ S.min'_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)⟩

/-- The smallest invariant element of a finite linear L-algebra. -/
noncomputable def smallestInvariantElem {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) : X :=
  (exists_smallest_invariantElem htot).choose

lemma smallestInvariantElem_isInvariantElem {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) : IsInvariantElem (smallestInvariantElem htot) :=
  (exists_smallest_invariantElem htot).choose_spec.1

lemma smallestInvariantElem_le {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {q : X} (hq : IsInvariantElem q) :
    smallestInvariantElem htot ≤ q :=
  (exists_smallest_invariantElem htot).choose_spec.2 q hq

/-- If `p` is the smallest invariant element of a finite linear L-algebra `X` and `a < p`, then
`a < lMul p a`. -/
theorem lt_lMul_of_smallest_invariantElem {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {p a : X} (hp_inv : IsInvariantElem p)
    (hp_min : ∀ q : X, IsInvariantElem q → p ≤ q) (hap : a ≤ p ∧ a ≠ p) :
    a ≤ lMul p a ∧ a ≠ lMul p a := by
  classical
  refine ⟨linear_kl_of_finite htot p a, fun heq ↦ ?_⟩
  let _ : Fintype X := Fintype.ofFinite X
  let _ : LinearOrder X := localLinearOrder htot
  let S1 : Finset X := Finset.univ.filter (fun u : X ↦ u ≤ p ∧ u ≠ p ∧ lMul p u = u)
  have hS1 : S1.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hap.1, hap.2, heq.symm⟩⟩
  let u0 := S1.max' hS1
  obtain ⟨hu0p, hu0ne, hu0_fix⟩ := (Finset.mem_filter.mp (S1.max'_mem hS1)).2
  have hninv : ¬ IsInvariantElem u0 := fun hinv ↦ hu0ne (LAlgebra.le_antisymm hu0p (hp_min u0 hinv))
  rw [isInvariantElem_iff] at hninv; push Not at hninv
  obtain ⟨z, ⟨hu0z, hu0zne⟩, hz_ne⟩ := hninv
  have hltp : ∀ {v : X}, lMul v u0 ≠ u0 → v ≤ p ∧ v ≠ p := fun {v} hv ↦ by
    by_cases hpv : p ≤ v
    · by_cases hpvne : p = v
      · exact absurd (hpvne ▸ hu0_fix) hv
      · exact absurd (invariant_mul_of_lt htot hp_inv ⟨hpv, hpvne⟩ ⟨hu0p, hu0ne⟩) hv
    · exact ⟨(htot v p).resolve_right hpv, fun h ↦ hpv (h ▸ LAlgebra.le_refl _)⟩
  have hzp := hltp hz_ne
  let S2 : Finset X :=
    Finset.univ.filter (fun z : X ↦ u0 ≤ z ∧ u0 ≠ z ∧ z ≤ p ∧ z ≠ p ∧ lMul z u0 ≠ u0)
  have hS2 : S2.Nonempty :=
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0z, hu0zne, hzp.1, hzp.2, hz_ne⟩⟩
  let z0 := S2.max' hS2
  obtain ⟨hu0z0, hu0z0ne, hz0p, hz0pne, hz0_ne⟩ := (Finset.mem_filter.mp (S2.max'_mem hS2)).2
  let w := lMul p z0
  have hz0w : z0 ≤ w := linear_kl_of_finite htot p z0
  have hwu0_ne : lMul w u0 ≠ u0 := by
    have hcyc := cycloid z0 p u0
    rw [(le_iff_lMul_eq_one z0 p).1 hz0p, one_lMul, hu0_fix] at hcyc; exact hcyc ▸ hz0_ne
  have hwp := hltp hwu0_ne
  have hwz0 : w ≤ z0 := S2.le_max' w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    LAlgebra.le_trans hu0z0 hz0w, fun h ↦ hu0z0ne (LAlgebra.le_antisymm hu0z0 (h ▸ hz0w)),
    hwp.1, hwp.2, hwu0_ne⟩)
  exact hu0z0ne (LAlgebra.le_antisymm hu0z0 (S1.le_max' z0 (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hz0p, hz0pne, LAlgebra.le_antisymm hwz0 hz0w⟩)))

/-- Linear order on the one-element extension `Option X` with `none` strictly below all `some x`. -/
def OptionExtLE {X : Type*} [LE X] : Option X → Option X → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a ≤ b

/-- Strict order associated with `OptionExtLE`. -/
def OptionExtLT {X : Type*} [LE X] (x y : Option X) : Prop :=
  OptionExtLE x y ∧ ¬ OptionExtLE y x

@[simp] lemma optionExtLE_none {X : Type*} [LE X] (y : Option X) : OptionExtLE none y := trivial
@[simp] lemma optionExtLE_some_none {X : Type*} [LE X] (a : X) :
    ¬ OptionExtLE (some a) none := fun h ↦ h
@[simp] lemma optionExtLE_some_some {X : Type*} [LE X] (a b : X) :
    OptionExtLE (some a) (some b) ↔ a ≤ b := Iff.rfl
@[simp] lemma optionExtLT_none_none {X : Type*} [LE X] :
    ¬ OptionExtLT (none : Option X) none := fun h ↦ h.2 trivial
@[simp] lemma optionExtLT_none_some {X : Type*} [LE X] (b : X) :
    OptionExtLT none (some b) := ⟨trivial, fun h ↦ h⟩
@[simp] lemma optionExtLT_some_none {X : Type*} [LE X] (a : X) :
    ¬ OptionExtLT (some a) none := fun h ↦ h.1
@[simp] lemma optionExtLT_some_some {X : Type*} [LE X] (a b : X) :
    OptionExtLT (some a) (some b) ↔ a ≤ b ∧ ¬ b ≤ a := Iff.rfl

private noncomputable def extMul {X : Type*} [LAlgebra X] (p : X) (c : Option X) :
    Option X → Option X → Option X
  | none, _ => some 1
  | some a, some b => some (lMul a b)
  | some a, none =>
    let _ : Decidable (a ≤ p) := Classical.propDecidable _
    if a ≤ p then match c with | none => none | some c0 => some (lMul (lMul p a) c0) else none

private lemma extMul_self {X : Type*} [LAlgebra X] (p : X) (c x : Option X) :
    extMul p c x x = some 1 := by
  cases x with | none => rfl | some a => simp [extMul, lMul_self]

private lemma extMul_some_none_ne_one {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {p : X} {c : Option X}
    (hc : OptionExtLT c (some (lMul p (linearMin htot)))) (a : X) :
    extMul p c (some a) none ≠ some 1 := by
  dsimp only [extMul]; split_ifs with hap
  · cases c with
    | none => simp
    | some c0 =>
      simp only [ne_eq, Option.some.injEq]; intro heq; rw [optionExtLT_some_some] at hc
      exact hc.2 (LAlgebra.le_trans (lMul_mono_right (linearMin_le htot a) p)
        ((le_iff_lMul_eq_one (lMul p a) c0).2 heq))
  · simp

private lemma extMul_one_none {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {p : X} {c : Option X}
    (hc : OptionExtLT c (some (lMul p (linearMin htot)))) :
    extMul p c (some 1) none = none := by
  dsimp only [extMul]; split_ifs with h1p
  · cases c with
    | none => rfl
    | some c0 =>
      rw [optionExtLT_some_some, eq_one_of_one_le h1p, one_lMul] at hc
      exact absurd (linearMin_le htot c0) hc.2
  · rfl

private lemma extMul_cycloid_none_some {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {p : X} {c : Option X}
    (hc : OptionExtLT c (some (lMul p (linearMin htot)))) (b d : X) :
    extMul p c (extMul p c (some b) none) (some (lMul b d)) = some 1 := by
  dsimp only [extMul]; split_ifs with hbp
  · cases c with
    | none => rfl
    | some c0 =>
      dsimp only [extMul]; rw [optionExtLT_some_some] at hc
      have hmono := lMul_mono_right
        (LAlgebra.le_trans hc.1 (lMul_mono_right (linearMin_le htot d) p)) (lMul p b)
      have hcyc := cycloid p b d
      rw [(le_iff_lMul_eq_one b p).1 hbp, one_lMul] at hcyc
      exact congrArg some ((le_iff_lMul_eq_one _ _).1 (hcyc ▸ hmono))
  · rfl

private lemma extMul_cycloid_mixed {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {p : X} (hp_inv : IsInvariantElem p) (c0 a b : X)
    (ha : a ≤ p) (hb : ¬ b ≤ p) :
    extMul p (some c0) (some (lMul a b)) (extMul p (some c0) (some a) none) =
      extMul p (some c0) (some (lMul b a)) (extMul p (some c0) (some b) none) := by
  classical
  have hpb : p ≤ b ∧ p ≠ b := ⟨(htot b p).resolve_left hb, fun h ↦ hb (h ▸ LAlgebra.le_refl _)⟩
  have hab1 : lMul a b = 1 := (le_iff_lMul_eq_one a b).1 (LAlgebra.le_trans ha hpb.1)
  have hba_eq : lMul b a = a := by
    by_cases hap : a = p
    · exact hap ▸ (isInvariantElem_iff.1 hp_inv) b hpb
    · exact invariant_mul_of_lt htot hp_inv hpb ⟨ha, hap⟩
  simp only [extMul, ite_eq_left_iff.mpr (fun hn ↦ absurd ha hn),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hb), hab1, hba_eq, one_lMul]

/-- Explicit one-element linear L-algebra extension on `Option X` (`L_{n+1}`) extending `X` with
`lMul (some p) none = c` (Dietzel–Menchón–Vendramin Proposition 4.4). -/
@[instance_reducible]
noncomputable def linearExtensionLAlgebra {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (p : X) (hp_inv : IsInvariantElem p)
    (c : Option X) (hc : OptionExtLT c (some (lMul p (linearMin htot)))) :
    LAlgebra (Option X) where
  one := some 1
  le := OptionExtLE
  lMul := extMul p c
  one_lMul x := by
    cases x with
    | none => exact extMul_one_none htot hc
    | some b => exact congrArg some (one_lMul b)
  lMul_one x := by cases x with | none => rfl | some a => exact congrArg some (lMul_one a)
  lMul_self x := extMul_self p c x
  cycloid x y z := by
    classical
    cases x with
    | none => cases y with
      | none => rfl
      | some b => cases z with
        | none => change extMul p c (some 1) (some 1) = extMul p c _ _; simp [extMul_self]
        | some d =>
          exact (extMul_self p c (some 1)).trans (extMul_cycloid_none_some htot hc b d).symm
    | some a => cases y with
      | none => cases z with
        | none => change extMul p c _ _ = extMul p c (some 1) (some 1); simp [extMul_self]
        | some d =>
          exact (extMul_cycloid_none_some htot hc a d).trans (extMul_self p c (some 1)).symm
      | some b => cases z with
        | some d => exact congrArg some (cycloid a b d)
        | none => cases c with
          | none =>
            have hnone (u : X) : extMul p none (some u) none = none := by
              dsimp only [extMul]; split_ifs <;> rfl
            change extMul p none (some (lMul a b)) (extMul p none (some a) none) =
              extMul p none (some (lMul b a)) (extMul p none (some b) none)
            rw [hnone a, hnone b, hnone (lMul a b), hnone (lMul b a)]
          | some c0 =>
            change extMul p (some c0) (some (lMul a b)) (extMul p (some c0) (some a) none) =
              extMul p (some c0) (some (lMul b a)) (extMul p (some c0) (some b) none)
            by_cases ha : a ≤ p <;> by_cases hb : b ≤ p
            · simp only [extMul, ite_eq_left_iff.mpr (fun hn ↦ absurd ha hn),
                ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn)]
              have h1 : lMul (lMul p a) (lMul p b) = lMul a b := by
                rw [cycloid p a b, (le_iff_lMul_eq_one a p).1 ha, one_lMul]
              have h2 : lMul (lMul p b) (lMul p a) = lMul b a := by
                rw [cycloid p b a, (le_iff_lMul_eq_one b p).1 hb, one_lMul]
              rw [← h1, ← h2]; exact congrArg some (cycloid (lMul p a) (lMul p b) c0)
            · exact extMul_cycloid_mixed htot hp_inv c0 a b ha hb
            · exact (extMul_cycloid_mixed htot hp_inv c0 b a hb ha).symm
            · have hnot {u v : X} (hv : ¬ v ≤ p) : ¬ lMul u v ≤ p := fun hle ↦
                hv ((LAlgebra.le_antisymm ((htot v p).resolve_left hv)
                  (LAlgebra.le_trans (linear_kl_of_finite htot u v) hle)) ▸ LAlgebra.le_refl p)
              simp only [extMul, ite_eq_right_iff.mpr (fun h ↦ absurd h ha),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot hb)),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot ha))]
  lMul_antisymm {x y} hxy hyx := by
    cases x with
    | none => cases y with
      | none => rfl | some b => exact absurd hyx (extMul_some_none_ne_one htot hc b)
    | some a => cases y with
      | none => exact absurd hxy (extMul_some_none_ne_one htot hc a)
      | some b => exact congrArg some (lMul_antisymm (Option.some.inj hxy) (Option.some.inj hyx))
  le_iff_lMul_eq_one x y := by
    cases x with
    | none => simp only [optionExtLE_none, true_iff]; rfl
    | some a => cases y with
      | none => exact ⟨fun h ↦ h.elim, fun h ↦ absurd h (extMul_some_none_ne_one htot hc a)⟩
      | some b =>
        change a ≤ b ↔ some (lMul a b) = some 1
        rw [le_iff_lMul_eq_one a b, Option.some.injEq]

@[simp] lemma linearExtensionLAlgebra_one {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (p : X) (hp_inv : IsInvariantElem p) (c : Option X)
    (hc : OptionExtLT c (some (lMul p (linearMin htot)))) :
    @One.one (Option X) (linearExtensionLAlgebra htot p hp_inv c hc).toOne = some 1 := by rfl

lemma linearExtensionLAlgebra_le_iff {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (p : X) (hp_inv : IsInvariantElem p) (c : Option X)
    (hc : OptionExtLT c (some (lMul p (linearMin htot)))) (x y : Option X) :
    @LE.le (Option X) (linearExtensionLAlgebra htot p hp_inv c hc).toLE x y ↔
      OptionExtLE x y := Iff.rfl

@[simp] lemma linearExtensionLAlgebra_lMul_some_some {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (p : X) (hp_inv : IsInvariantElem p) (c : Option X)
    (hc : OptionExtLT c (some (lMul p (linearMin htot)))) (a b : X) :
    @lMul (Option X) (linearExtensionLAlgebra htot p hp_inv c hc) (some a) (some b) =
      some (lMul a b) := by rfl

@[simp] lemma linearExtensionLAlgebra_lMul_none {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (p : X) (hp_inv : IsInvariantElem p) (c : Option X)
    (hc : OptionExtLT c (some (lMul p (linearMin htot)))) (y : Option X) :
    @lMul (Option X) (linearExtensionLAlgebra htot p hp_inv c hc) none y = some 1 := by rfl

@[simp] lemma linearExtensionLAlgebra_lMul_p_none {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (p : X) (hp_inv : IsInvariantElem p) (c : Option X)
    (hc : OptionExtLT c (some (lMul p (linearMin htot)))) :
    @lMul (Option X) (linearExtensionLAlgebra htot p hp_inv c hc) (some p) none = c := by
  change extMul p c (some p) none = c; dsimp only [extMul]; split_ifs with hpp
  · cases c with | none => rfl | some c0 => simp [lMul_self, one_lMul]
  · exact absurd (LAlgebra.le_refl p) hpp

lemma linearExtensionLAlgebra_lMul_some_none_of_eq_none {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (p : X) (hp_inv : IsInvariantElem p) {c : Option X}
    (hc : OptionExtLT c (some (lMul p (linearMin htot)))) (hc_eq : c = none) (a : X) :
    @lMul (Option X) (linearExtensionLAlgebra htot p hp_inv c hc) (some a) none = none := by
  change extMul p c (some a) none = none
  rw [hc_eq]; dsimp only [extMul]; split_ifs <;> rfl

/-- Uniqueness of the one-element linear L-algebra extension on `Option X`
(Dietzel–Menchón–Vendramin Proposition 4.4). -/
theorem linearExtensionLAlgebra_unique {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {p : X} (hp_inv : IsInvariantElem p)
    (hp_min : ∀ q : X, IsInvariantElem q → p ≤ q)
    {c : Option X} (hc : OptionExtLT c (some (lMul p (linearMin htot))))
    (A : LAlgebra (Option X))
    (hle : ∀ x y : Option X, @LE.le (Option X) A.toLE x y ↔ OptionExtLE x y)
    (hmul : ∀ a b : X, @lMul (Option X) A (some a) (some b) = some (lMul a b))
    (hp : @lMul (Option X) A (some p) none = c) :
    A = linearExtensionLAlgebra htot p hp_inv c hc := by
  have h1 : @One.one (Option X) A.toOne = some 1 := by
    have hle1 := (hle (some 1) (@One.one (Option X) A.toOne)).1 (@LAlgebra.le_one _ A (some 1))
    cases h1_eq : @One.one (Option X) A.toOne with
    | none => rw [h1_eq] at hle1; exact absurd hle1 (optionExtLE_some_none 1)
    | some u => rw [h1_eq] at hle1; exact congrArg some (eq_one_of_one_le hle1)
  have htotA : ∀ x y : Option X, @LE.le (Option X) A.toLE x y ∨ @LE.le (Option X) A.toLE y x :=
    fun x y ↦ by rw [hle, hle]; cases x <;> cases y <;> simp [htot]
  have hinv_p : @IsInvariantElem (Option X) A (some p) := by
    rw [@isInvariantElem_iff (Option X) A]; rintro y ⟨hpy, hne⟩; rw [hle] at hpy
    cases y with
    | none => exact absurd hpy (optionExtLE_some_none p)
    | some b =>
      rw [hmul b p]
      exact congrArg some ((isInvariantElem_iff.1 hp_inv) b ⟨hpy, fun h ↦ hne (congrArg some h)⟩)
  have h1_mul : ∀ z : Option X, @lMul (Option X) A (@One.one (Option X) A.toOne) z = z :=
    @one_lMul (Option X) A
  classical
  have h_gt_p : ∀ u : X, ¬ u ≤ p → @lMul (Option X) A (some u) none = none := fun u hu ↦
    @invariant_mul_of_lt (Option X) A _ htotA (some p) (some u) none hinv_p
      ⟨(hle _ _).2 ((htot u p).resolve_left hu),
        fun h ↦ hu (Option.some.inj h ▸ LAlgebra.le_refl p)⟩
      ⟨(hle _ _).2 trivial, by simp⟩
  refine LAlgebra.ext h1 fun x y ↦ ?_
  cases x with
  | none => exact ((@le_iff_lMul_eq_one (Option X) A none y).1 ((hle none y).2 trivial)).trans h1
  | some a => cases y with
    | some b => exact hmul a b
    | none =>
      change @lMul (Option X) A (some a) none = extMul p c (some a) none
      dsimp only [extMul]; split_ifs with ha
      · rcases Option.eq_none_or_eq_some c with rfl | ⟨c0, rfl⟩
        · let _ : PartialOrder X := localPartialOrder X
          let _ : WellFoundedGT X := Finite.to_wellFoundedGT
          refine (WellFoundedGT.induction
            (motive := fun z ↦ z ≤ p → @lMul (Option X) A (some z) none = none) a
            fun u ih hu_le ↦ ?_) ha
          by_cases hup : u = p
          · exact hup ▸ hp
          · have hlt := lt_lMul_of_smallest_invariantElem htot hp_inv hp_min ⟨hu_le, hup⟩
            have hcyc := @cycloid (Option X) A (some u) (some p) none
            have hup1 : @lMul (Option X) A (some u) (some p) = @One.one (Option X) A.toOne :=
              (@le_iff_lMul_eq_one (Option X) A (some u) (some p)).1 ((hle _ _).2 hu_le)
            rw [hup1, h1_mul, hmul p u, hp] at hcyc; rw [hcyc]
            by_cases hw_le : lMul p u ≤ p
            · exact ih _ (lt_iff_le_not_ge.2
                ⟨hlt.1, fun h ↦ hlt.2 (LAlgebra.le_antisymm hlt.1 h)⟩) hw_le
            · exact h_gt_p (lMul p u) hw_le
        · have hcyc := @cycloid (Option X) A (some a) (some p) none
          have hap1 : @lMul (Option X) A (some a) (some p) = @One.one (Option X) A.toOne :=
            (@le_iff_lMul_eq_one (Option X) A (some a) (some p)).1 ((hle _ _).2 ha)
          rw [hap1, h1_mul, hmul p a, hp, hmul (lMul p a) c0] at hcyc; exact hcyc
      · exact h_gt_p a ha

/-- Existence and uniqueness of the one-element linear L-algebra extension on `Option X`
(Dietzel–Menchón–Vendramin Proposition 4.4). -/
theorem extension_linearLalg {X : Type*} [LAlgebra X] [Fintype X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) {p : X} (hp_inv : IsInvariantElem p)
    (hp_min : ∀ q : X, IsInvariantElem q → p ≤ q)
    {c : Option X} (hc : OptionExtLT c (some (lMul p (linearMin htot)))) :
    ∃! A : LAlgebra (Option X),
      (∀ x y : Option X, @LE.le (Option X) A.toLE x y ↔ OptionExtLE x y) ∧
      (∀ a b : X, @lMul (Option X) A (some a) (some b) = some (lMul a b)) ∧
      @lMul (Option X) A (some p) none = c :=
  ⟨linearExtensionLAlgebra htot p hp_inv c hc, ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl,
    linearExtensionLAlgebra_lMul_p_none htot p hp_inv c hc⟩, fun A ⟨hle, hmul, hp⟩ ↦
    linearExtensionLAlgebra_unique htot hp_inv hp_min hc A hle hmul hp⟩

end ExtensionLinearLAlg

section Classification

private lemma equiv_isInvariantElem_iff {U V : Type*} [LAlgebra U] [LAlgebra V]
    (e : LAlgebra.Equiv U V) (u : U) : IsInvariantElem (e u) ↔ IsInvariantElem u := by
  simp only [isInvariantElem_iff]
  refine ⟨fun h y ⟨huy, hne⟩ ↦ EquivLike.injective e ?_, fun h v ⟨huv, hne⟩ ↦ ?_⟩
  · have := h (e y) ⟨e.map_le_iff.2 huy, fun heq ↦ hne (EquivLike.injective e heq)⟩
    rwa [← e.map_lMul] at this
  · have hle : u ≤ e.symm v := e.map_le_iff.1 (by simpa [e.apply_symm_apply] using huv)
    have hne' : u ≠ e.symm v := fun heq ↦ hne (by rw [heq, e.apply_symm_apply])
    simpa [e.map_lMul, e.apply_symm_apply] using congrArg e (h (e.symm v) ⟨hle, hne'⟩)

@[instance_reducible]
private def pullbackLAlgebra {A B : Type*} [LAlgebra B] (e : A ≃ B) : LAlgebra A where
  one := e.symm 1
  le x y := e x ≤ e y
  lMul x y := e.symm (lMul (e x) (e y))
  one_lMul x := by
    change e.symm (lMul (e (e.symm 1)) (e x)) = x
    rw [e.apply_symm_apply, one_lMul, e.symm_apply_apply]
  lMul_one x := by
    change e.symm (lMul (e x) (e (e.symm 1))) = e.symm 1; rw [e.apply_symm_apply, lMul_one]
  lMul_self x := by change e.symm (lMul (e x) (e x)) = e.symm 1; rw [lMul_self]
  cycloid x y z := by simp only [e.apply_symm_apply]; rw [cycloid]
  lMul_antisymm h1 h2 :=
    e.injective (lMul_antisymm (e.symm.injective h1) (e.symm.injective h2))
  le_iff_lMul_eq_one x y := by
    change e x ≤ e y ↔ e.symm (lMul (e x) (e y)) = e.symm 1
    rw [e.symm.apply_eq_iff_eq]; exact le_iff_lMul_eq_one (e x) (e y)

private lemma simple_linear_step {m : ℕ} (hm : 2 ≤ m) {X : Type*} [LAlgebra X] [Fintype X]
    [NeZero m] [Nontrivial X] (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (hsimp : IsSimple X)
    (eY : LAlgebra.Equiv (linearInitSubalgebra htot) (SimpleChainLAlg m)) :
    Nonempty (LAlgebra.Equiv X (SimpleChainLAlg (m + 1))) := by
  classical
  let Y := linearInitSubalgebra htot
  let htotY := linearInitSubalgebra_total htot
  let pY : Y := eY.symm ⟨⟨1, by omega⟩⟩
  have hepY : eY pY = (⟨⟨1, by omega⟩⟩ : SimpleChainLAlg m) := eY.apply_symm_apply _
  have hpY_inv : IsInvariantElem pY := by
    rw [← equiv_isInvariantElem_iff eY pY, hepY, SimpleChainLAlg.isInvariantElem_iff_val_le_one]
  have hpY_min : ∀ q : Y, IsInvariantElem q → pY ≤ q := fun q hq ↦ by
    rw [← eY.map_le_iff, hepY, SimpleChainLAlg.le_iff]
    rw [← equiv_isInvariantElem_iff eY q, SimpleChainLAlg.isInvariantElem_iff_val_le_one] at hq
    exact Fin.le_iff_val_le_val.mpr hq
  let yMin := linearMin htotY
  have hyMin_eq : eY yMin = (⟨⟨m - 1, by omega⟩⟩ : SimpleChainLAlg m) := by
    apply SimpleChainLAlg.ext; apply Fin.ext
    have h1 : m - 1 ≤ (eY yMin).val.val := by
      have hle : yMin ≤ eY.symm ⟨⟨m - 1, by omega⟩⟩ := linearMin_le htotY _
      rw [← eY.map_le_iff, eY.apply_symm_apply, SimpleChainLAlg.le_iff] at hle
      exact Fin.le_iff_val_le_val.mp hle
    have h2 : (eY yMin).val.val < m := (eY yMin).val.isLt
    change (eY yMin).val.val = m - 1; omega
  let eX : Option Y ≃ X :=
    { toFun := fun o ↦ match o with | none => linearMin htot | some y => y.1
      invFun := fun a ↦ if h : a = linearMin htot then none else some ⟨a, h⟩
      left_inv := fun o ↦ by
        cases o with | none => simp | some y => have hy2 : y.1 ≠ linearMin htot := y.2; simp [hy2]
      right_inv := fun a ↦ by by_cases h : a = linearMin htot <;> simp [h] }
  let AX := pullbackLAlgebra eX
  have hle_AX : ∀ u v : Option Y, @LE.le (Option Y) AX.toLE u v ↔ OptionExtLE u v := fun u v ↦ by
    cases u with
    | none => simp only [optionExtLE_none, iff_true]; exact linearMin_le htot _
    | some a => cases v with
      | none =>
        simp only [optionExtLE_some_none, iff_false]
        exact fun hle ↦ a.2 (LAlgebra.le_antisymm hle (linearMin_le htot a.1))
      | some b => exact (Subalgebra.coe_le_iff Y).symm
  have hmul_AX : ∀ a b : Y, @lMul (Option Y) AX (some a) (some b) = some (lMul a b) := fun a b ↦ by
    change eX.symm (lMul a.1 b.1) = some (lMul a b)
    rw [← Subalgebra.coe_lMul Y a b]; exact eX.symm_apply_apply (some (lMul a b))
  let c : Option Y := @lMul (Option Y) AX (some pY) none
  have hc : OptionExtLT c (some (lMul pY yMin)) := by
    have hyMin_pY : yMin.1 ≤ pY.1 := by
      rw [← Subalgebra.coe_le_iff Y, ← eY.map_le_iff, hepY, hyMin_eq, SimpleChainLAlg.le_iff]
      exact Fin.le_iff_val_le_val.mpr (by change 1 ≤ m - 1; omega)
    have hstr := lMul_strictMono_right_of_le ⟨linearMin_le htot _, yMin.2.symm⟩ hyMin_pY
    have hc_val : eX c = lMul pY.1 (linearMin htot) := eX.apply_symm_apply _
    rw [← hc_val, ← Subalgebra.coe_lMul Y pY yMin] at hstr
    cases hc_eq : c with
    | none => exact optionExtLT_none_some _
    | some c0 =>
      rw [hc_eq] at hstr
      exact ⟨(Subalgebra.coe_le_iff Y).1 hstr.1, fun hle ↦
        hstr.2 (LAlgebra.le_antisymm hstr.1 ((Subalgebra.coe_le_iff Y).2 hle))⟩
  have hc_ne : c ≠ none := by
    intro hc_none
    have hAX_eq := linearExtensionLAlgebra_unique htotY hpY_inv hpY_min hc AX hle_AX hmul_AX rfl
    have hinv_min : IsInvariantElem (linearMin htot) := by
      rw [isInvariantElem_iff]; intro a ⟨_, hne⟩
      have ha_mul : @lMul (Option Y) AX (some ⟨a, hne.symm⟩) none = none :=
        hAX_eq ▸ linearExtensionLAlgebra_lMul_some_none_of_eq_none htotY pY hpY_inv hc hc_none _
      have happ := congrArg eX ha_mul
      change eX (eX.symm (lMul a (linearMin htot))) = linearMin htot at happ
      rwa [eX.apply_symm_apply] at happ
    have hyMin_le : ∀ a : X, yMin.1 ≤ a ↔ a ≠ linearMin htot := fun a ↦
      ⟨fun h heq ↦ yMin.2 (LAlgebra.le_antisymm (heq ▸ h) (linearMin_le htot yMin.1)),
       fun h ↦ (Subalgebra.coe_le_iff Y).1 (linearMin_le htotY ⟨a, h⟩)⟩
    obtain ⟨I, hI⟩ := exists_ideal_of_upset htot yMin.1 fun a b ha hb ↦ by
      have hb_eq : b = linearMin htot := by_contra fun h ↦ hb ((hyMin_le b).2 h)
      exact hb_eq ▸ (isInvariantElem_iff.1 hinv_min) a
        ⟨linearMin_le htot a, ((hyMin_le a).1 ha).symm⟩
    rcases (isSimple_iff.1 hsimp) I with hbot | htop
    · have hy : yMin.1 ∈ I := (hI _).2 (LAlgebra.le_refl _)
      rw [hbot, Ideal.mem_bot] at hy
      have hv := congrArg (fun z : SimpleChainLAlg m ↦ z.val.val)
        (((Subtype.ext hy : yMin = 1) ▸ eY.map_one).symm.trans hyMin_eq)
      rw [SimpleChainLAlg.val_one] at hv; dsimp only at hv; omega
    · exact yMin.2 (LAlgebra.le_antisymm ((hI _).1 (htop ▸ Ideal.mem_top _)) (linearMin_le htot _))
  obtain ⟨c0, hc_some⟩ := Option.ne_none_iff_exists'.mp hc_ne
  have hc0_eq : c0 = yMin := by
    have hlt : c0 ≤ lMul pY yMin ∧ ¬ lMul pY yMin ≤ c0 := by simpa [hc_some] using hc
    have h1 : (eY (lMul pY yMin)).val.val ≤ (eY c0).val.val :=
      Fin.le_iff_val_le_val.mp (SimpleChainLAlg.le_iff.mp (eY.map_le_iff.2 hlt.1))
    have h2 : ¬ (eY c0).val.val ≤ (eY (lMul pY yMin)).val.val := fun h ↦
      hlt.2 (eY.map_le_iff.1 (SimpleChainLAlg.le_iff.mpr (Fin.le_iff_val_le_val.mpr h)))
    rw [eY.map_lMul, hepY, hyMin_eq, SimpleChainLAlg.val_lMul] at h1 h2
    have hlt_m : (eY c0).val.val < m := (eY c0).val.isLt
    exact EquivLike.injective eY
      (hyMin_eq.symm ▸ SimpleChainLAlg.ext (Fin.ext (by dsimp only at h1 h2 ⊢; omega)))
  let f : Option Y ≃ SimpleChainLAlg (m + 1) :=
    { toFun := fun o ↦ match o with
        | none => ⟨⟨m, by omega⟩⟩ | some y => ⟨⟨(eY y).val.val, by omega⟩⟩
      invFun := fun z ↦
        if hz : z.val.val = m then none else some (eY.symm ⟨⟨z.val.val, by omega⟩⟩)
      left_inv := fun o ↦ by
        cases o with
        | none => simp | some y => simp [Nat.ne_of_lt (eY y).val.isLt, eY.symm_apply_apply]
      right_inv := fun z ↦ by
        dsimp only; split_ifs with hz
        · exact SimpleChainLAlg.ext (Fin.ext hz.symm)
        · simp only [eY.apply_symm_apply] }
  let BX := pullbackLAlgebra f
  have hle_BX : ∀ u v : Option Y, @LE.le (Option Y) BX.toLE u v ↔ OptionExtLE u v := fun u v ↦ by
    cases u with
    | none =>
      simp only [optionExtLE_none, iff_true]; cases v with
      | none => exact Fin.le_iff_val_le_val.mpr (Nat.le_refl m)
      | some b => exact Nat.le_of_lt (eY b).val.isLt
    | some a => cases v with
      | none => simp only [optionExtLE_some_none, iff_false]; exact Nat.not_le_of_gt (eY a).val.isLt
      | some b =>
        change (eY b).val.val ≤ (eY a).val.val ↔ a ≤ b
        rw [← eY.map_le_iff, SimpleChainLAlg.le_iff]; exact Fin.le_iff_val_le_val
  have hmul_BX : ∀ a b : Y, @lMul (Option Y) BX (some a) (some b) = some (lMul a b) := fun a b ↦ by
    have heq : f (some (lMul a b)) = lMul (f (some a)) (f (some b)) :=
      SimpleChainLAlg.ext (Fin.ext (by
        change (eY (lMul a b)).val.val = (eY b).val.val - (eY a).val.val
        rw [eY.map_lMul, SimpleChainLAlg.val_lMul]))
    exact (congrArg f.symm heq).symm.trans (f.symm_apply_apply _)
  have hp_BX : @lMul (Option Y) BX (some pY) none = c := by
    rw [hc_some, hc0_eq]
    have heq : f (some yMin) = lMul (f (some pY)) (f none) := SimpleChainLAlg.ext (Fin.ext (by
      change (eY yMin).val.val = m - (eY pY).val.val; rw [hyMin_eq, hepY]))
    exact (congrArg f.symm heq).symm.trans (f.symm_apply_apply _)
  have hAB : AX = BX :=
    (linearExtensionLAlgebra_unique htotY hpY_inv hpY_min hc AX hle_AX hmul_AX rfl).trans
      (linearExtensionLAlgebra_unique htotY hpY_inv hpY_min hc BX hle_BX hmul_BX hp_BX).symm
  refine ⟨{ toEquiv := eX.symm.trans f, map_lMul' := fun x y ↦ ?_ }⟩
  have hmul_eq := congrArg
    (fun L : LAlgebra (Option Y) ↦ @lMul (Option Y) L (eX.symm x) (eX.symm y)) hAB
  have hL : @lMul (Option Y) AX (eX.symm x) (eX.symm y) = eX.symm (lMul x y) := by
    change eX.symm (lMul (eX (eX.symm x)) (eX (eX.symm y))) = eX.symm (lMul x y)
    simp [eX.apply_symm_apply]
  have hR : @lMul (Option Y) BX (eX.symm x) (eX.symm y) =
      f.symm (lMul (f (eX.symm x)) (f (eX.symm y))) := rfl
  rw [hL, hR] at hmul_eq; exact f.eq_symm_apply.1 hmul_eq

/-- Every finite simple linear L-algebra of cardinality `n ≥ 1` is isomorphic to
`SimpleChainLAlg n` (`\mathbf{A}_n`). -/
theorem simple_linear_iso_simpleChainLAlg {n : ℕ} [NeZero n] {X : Type*} [LAlgebra X]
    [Fintype X] (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (hcard : Fintype.card X = n)
    (hsimp : IsSimple X) : Nonempty (LAlgebra.Equiv X (SimpleChainLAlg n)) := by
  classical
  suffices h : ∀ (k : ℕ) [NeZero k] (Z : Type _) [LAlgebra Z] [Fintype Z],
      (∀ x y : Z, x ≤ y ∨ y ≤ x) → Fintype.card Z = k → IsSimple Z →
      Nonempty (LAlgebra.Equiv Z (SimpleChainLAlg k)) from h n X htot hcard hsimp
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk Z _ _ htotZ hcardZ hsimpZ
    have hk0 := hk.ne
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨uZ⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcardZ
      obtain ⟨uA⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (SimpleChainLAlg.card_eq (n := 1))
      let e1 : Z ≃ SimpleChainLAlg 1 :=
        { toFun := fun _ ↦ 1, invFun := fun _ ↦ 1,
          left_inv := fun x ↦ (uZ.uniq 1).trans (uZ.uniq x).symm,
          right_inv := fun x ↦ (uA.uniq 1).trans (uA.uniq x).symm }
      exact ⟨{ toEquiv := e1, map_lMul' := fun _ _ ↦ (lMul_one (1 : SimpleChainLAlg 1)).symm }⟩
    · by_cases hk2 : k = 2
      · subst hk2
        let ch := linearChainEquiv htotZ hcardZ
        have h0 : ch 0 = 1 := linearChainEquiv_zero htotZ hcardZ (by omega)
        let e2 : Z ≃ SimpleChainLAlg 2 :=
          ch.symm.trans ⟨fun i ↦ ⟨i⟩, fun a ↦ a.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
        have he2 (t : Fin 2) : e2 (ch t) = ⟨t⟩ :=
          congrArg (fun u ↦ (⟨u⟩ : SimpleChainLAlg 2)) (ch.symm_apply_apply t)
        have hmap : ∀ a b : Z, e2 (lMul a b) = lMul (e2 a) (e2 b) := fun a b ↦ by
          obtain ⟨i, rfl⟩ := ch.surjective a; obtain ⟨j, rfl⟩ := ch.surjective b
          have hi2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun ⟨v, hv⟩ ↦ by
            rcases v with _ | _ | v <;> [exact Or.inl rfl; exact Or.inr rfl; omega]
          rcases hi2 i with rfl | rfl <;> rcases hi2 j with rfl | rfl
          · rw [h0, lMul_self, ← h0]; simp only [he2]; rfl
          · rw [h0, one_lMul, ← h0]; simp only [he2]; rfl
          · rw [h0, lMul_one, ← h0]; simp only [he2]; rfl
          · rw [lMul_self, ← h0]; simp only [he2]; rfl
        exact ⟨{ toEquiv := e2, map_lMul' := hmap }⟩
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hm : 2 ≤ m := by omega
        have : Nontrivial Z := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have : NeZero m := ⟨by omega⟩
        have hcardY : Fintype.card (linearInitSubalgebra htotZ) = m := by
          have := linearInitSubalgebra_card htotZ; omega
        obtain ⟨eY⟩ := ih m (by omega) (linearInitSubalgebra htotZ)
          (linearInitSubalgebra_total htotZ) hcardY (isSimple_linearInitSubalgebra htotZ hsimpZ)
        exact simple_linear_step hm htotZ hsimpZ eY

/-- Every finite simple linear L-algebra satisfies the CKL commutativity identity
`lMul x (lMul y z) = lMul y (lMul x z)`. -/
theorem simple_linear_isCKL {X : Type*} [LAlgebra X] [Finite X]
    (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (hsimp : IsSimple X) :
    ∀ x y z : X, lMul x (lMul y z) = lMul y (lMul x z) := by
  let _ : Fintype X := Fintype.ofFinite X
  have : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨e⟩ := simple_linear_iso_simpleChainLAlg htot rfl hsimp
  intro x y z
  apply EquivLike.injective e
  rw [e.map_lMul, e.map_lMul, e.map_lMul, e.map_lMul]
  exact CKLAlgebra.lMul_left_comm (e x) (e y) (e z)

end Classification

end Papers.arxiv_2512_08579
