module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2507_05719.NnomialSeq

/-!
# $N$-nomial Coefficients via Multisets

This module formalizes the multiset (macrostate) formulation of $N$-nomial coefficients
using Mathlib's `Sym X K` and `Multiset.countPerms`, proves the multinomial theorem and
reversal symmetry on multisets, establishes equivalence with the sequence formulation
`Papers.arxiv_2507_05719.nnomial`, derives the polynomial expansion characterization, and proves
a multiplicity-weighted sum identity used for marginal Boltzmann distributions.

## Main declarations

* `Papers.arxiv_2507_05719.sum_count_eq_size`: The multiplicities of `φ : Sym X K` sum to `K`.
* `Papers.arxiv_2507_05719.multisetSum`: Sum of elements of `φ : Sym (Fin N) K`, with
  multiplicity.
* `Papers.arxiv_2507_05719.multisetsWithSum`: `Finset` of multisets in `Sym (Fin N) K` with
  sum `i`.
* `Papers.arxiv_2507_05719.acc`: Accumulation map forgetting the order of `v : Fin K → X`.
* `Papers.arxiv_2507_05719.multisetCoef`: Multiset coefficient `φ.val.countPerms`.
* `Papers.arxiv_2507_05719.card_sym_eq_multichoose_card`: `Fintype.card (Sym X K)` equals
  `Nat.multichoose (Fintype.card X) K`.
* `Papers.arxiv_2507_05719.card_acc_fiber`: Fiber cardinality of `acc` equals `multisetCoef φ`.
* `Papers.arxiv_2507_05719.sum_multisetCoef`: Sum of `multisetCoef φ` over `Sym X K` equals
  `Fintype.card X ^ K`.
* `Papers.arxiv_2507_05719.sum_pow_eq_sum_sym`: Multinomial theorem in `Sym (Fin N) K` form.
* `Papers.arxiv_2507_05719.revertSym`: Reversal involution on `Sym (Fin N) K` via `Fin.rev`.
* `Papers.arxiv_2507_05719.nnomial_eq_sum_multisetCoef`: Expression of `nnomial N K i` as the sum
  of `multisetCoef φ` over `multisetsWithSum N K i`.
* `Papers.arxiv_2507_05719.nnomial_rev`: Reversal symmetry
  `nnomial N K i = nnomial N K ((N - 1) * K - i)` for `1 ≤ N` and `i ≤ (N - 1) * K`.
* `Papers.arxiv_2507_05719.sum_pow_eq_sum_nnomial_mul_pow`: Polynomial expansion
  `(∑ j ∈ Finset.range N, x ^ j) ^ K = ∑ i ∈ Finset.range ((N - 1) * K + 1), nnomial N K i * x ^ i`.
* `Papers.arxiv_2507_05719.sum_multisetCoef_mul_count`: Multiplicity-weighted sum of
  `multisetCoef φ` over `multisetsWithSum N K i`.

## Source correspondence

Formalizes Section 4 and a helper for Section 6 of Bart Jacobs,
*"Discrete Boltzmann distributions via multisets and their coefficients"*, `arXiv:2507.05719`
(`boltzmann-coefficients.tex`):

* Definition `\label{SumDef}`, equation `\label{SumEqn}`: `Papers.arxiv_2507_05719.multisetSum`,
  `Papers.arxiv_2507_05719.multisetsWithSum`.
* Functoriality and accumulation: `Papers.arxiv_2507_05719.acc`,
  `Papers.arxiv_2507_05719.acc_map`.
* Lemma `\label{MltLem}` item `\label{MltLemSize}`:
  `Papers.arxiv_2507_05719.card_sym_eq_multichoose_card`.
* Lemma `\label{MltLem}` item `\label{MltLemAcc}` and equation `\label{MltCoefEqn}`:
  `Papers.arxiv_2507_05719.multisetCoef`,
  `Papers.arxiv_2507_05719.multisetCoef_eq_factorial_div`,
  `Papers.arxiv_2507_05719.card_acc_fiber`.
* Lemma `\label{MltLem}` item `\label{MltLemSum}` and equation `\label{MltSumEqn}`:
  `Papers.arxiv_2507_05719.sum_multisetCoef`.
* Equation `\label{MultinomialThmEqn}`: `Papers.arxiv_2507_05719.sum_pow_eq_sum_sym`.
* Lemma `\label{RevertLem}` and diagram `\label{RevertSumDiag}`:
  `Papers.arxiv_2507_05719.revertSym`, `Papers.arxiv_2507_05719.multisetCoef_revertSym`,
  `Papers.arxiv_2507_05719.multisetSum_revertSym`.
* Proposition `\label{NnomialMltProp}` items `\label{NnomialMltPropCoef}` and
  `\label{NnomialMltPropRev}`:
  `Papers.arxiv_2507_05719.nnomial_eq_sum_multisetCoef`, `Papers.arxiv_2507_05719.nnomial_rev`.
* Theorem `\label{PolynomialThm}`: `Papers.arxiv_2507_05719.sum_pow_eq_sum_nnomial_mul_pow`.
* Multiplicity sum step in Proposition `\label{BoltzmannNumAltProp}` item
  `\label{BoltzmannNumAltPropNom}`: `Papers.arxiv_2507_05719.sum_multisetCoef_mul_count`.

## Formalization Notes

In item 2 of `\label{RevertLem}`, the displayed equivalence writes `\Revert_{K}(\varphi)` instead
of `\Revert_{N-1}(\varphi)`.
-/

public section

namespace Papers.arxiv_2507_05719

open scoped Nat

/-! ### Multiset sum and fixed-sum multisets -/

/-- The multiplicities of all elements `x : X` in `φ : Sym X K` sum to `K`. -/
theorem sum_count_eq_size {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ} (φ : Sym X K) :
    ∑ x : X, φ.val.count x = K :=
  (Multiset.sum_count_eq_card (s := Finset.univ) (m := φ.val)
    fun _ _ ↦ Finset.mem_univ _).trans φ.2

/-- Sum of the elements of a multiset `φ : Sym (Fin N) K`, weighted by multiplicity. -/
def multisetSum {N K : ℕ} (φ : Sym (Fin N) K) : ℕ :=
  ∑ j : Fin N, φ.val.count j * j.val

/-- Definitional unfolding of `multisetSum`. -/
theorem multisetSum_def {N K : ℕ} (φ : Sym (Fin N) K) :
    multisetSum φ = ∑ j : Fin N, φ.val.count j * j.val := by
  rfl

/-- `multisetSum φ` equals the sum of the mapped underlying multiset `(φ.val.map Fin.val).sum`. -/
theorem multisetSum_eq_map_sum {N K : ℕ} (φ : Sym (Fin N) K) :
    multisetSum φ = (φ.val.map Fin.val).sum := by
  rw [multisetSum_def, Sym.val_eq_coe, Finset.sum_multiset_map_count]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [Multiset.mem_toFinset] at hj
  simp [hj]

/-- For `1 ≤ N`, the sum of any multiset `φ : Sym (Fin N) K` is at most `(N - 1) * K`. -/
theorem multisetSum_le {N K : ℕ} (hN : 1 ≤ N) (φ : Sym (Fin N) K) :
    multisetSum φ ≤ (N - 1) * K := by
  rw [multisetSum_def]
  calc
    ∑ j : Fin N, φ.val.count j * j.val
      ≤ ∑ j : Fin N, φ.val.count j * (N - 1) := by
        refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ ?_
        have hj := j.isLt
        omega
    _ = (∑ j : Fin N, φ.val.count j) * (N - 1) := (Finset.sum_mul ..).symm
    _ = K * (N - 1) := by rw [sum_count_eq_size]
    _ = (N - 1) * K := Nat.mul_comm _ _

/-- Finite set of multisets `φ : Sym (Fin N) K` with element sum `i`. -/
def multisetsWithSum (N K i : ℕ) : Finset (Sym (Fin N) K) :=
  Finset.univ.filter fun φ ↦ multisetSum φ = i

/-- Membership characterization for `multisetsWithSum`. -/
@[simp]
theorem mem_multisetsWithSum_iff {N K i : ℕ} {φ : Sym (Fin N) K} :
    φ ∈ multisetsWithSum N K i ↔ multisetSum φ = i := by
  simp [multisetsWithSum]

/-- For `1 ≤ N` and `(N - 1) * K < i`, no multiset in `Sym (Fin N) K` has sum `i`. -/
theorem multisetsWithSum_eq_empty_of_gt {N K i : ℕ} (hN : 1 ≤ N) (hi : (N - 1) * K < i) :
    multisetsWithSum N K i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro φ hφ
  rw [mem_multisetsWithSum_iff] at hφ
  have hle := multisetSum_le hN φ
  omega

/-! ### Accumulation and multiset coefficients -/

/-- Accumulation map turning a sequence `v : Fin K → X` into a multiset in `Sym X K`. -/
def acc {X : Type*} {K : ℕ} (v : Fin K → X) : Sym X K :=
  ⟨Finset.univ.val.map v, by simp⟩

/-- Definitional unfolding of `acc`. -/
theorem acc_def {X : Type*} {K : ℕ} (v : Fin K → X) :
    acc v = ⟨Finset.univ.val.map v, by simp⟩ := by
  rfl

/-- Multiplicity of `x` in `acc v` equals the number of indices `k` with `v k = x`. -/
theorem count_acc {X : Type*} [DecidableEq X] {K : ℕ} (v : Fin K → X) (x : X) :
    (acc v).val.count x = (Finset.univ.filter fun k ↦ v k = x).card := by
  rw [acc_def]
  dsimp only
  rw [Multiset.count_map]
  simp only [eq_comm (a := x), ← Finset.filter_val, Finset.card_def]

/-- `acc` preserves sums: `multisetSum (acc v) = seqSum v`. -/
theorem multisetSum_acc {N K : ℕ} (v : Fin K → Fin N) :
    multisetSum (acc v) = seqSum v := by
  rw [multisetSum_eq_map_sum, acc_def]
  dsimp only
  rw [Multiset.map_map, seqSum_def]
  rfl

/-- Functoriality of `acc`: mapping `f` over `acc v` equals `acc (f ∘ v)`. -/
theorem acc_map {X Y : Type*} {K : ℕ} (f : X → Y) (v : Fin K → X) :
    (acc v).map f = acc (f ∘ v) := by
  refine Sym.ext ?_
  rw [Sym.coe_map, ← Sym.val_eq_coe, ← Sym.val_eq_coe, acc_def, acc_def]
  dsimp only
  rw [Multiset.map_map]

private theorem acc_cons {X : Type*} {K : ℕ} (x : X) (w : Fin K → X) :
    acc (Fin.cons x w) = x ::ₛ acc w := by
  refine Sym.ext ?_
  rw [Sym.coe_cons, ← Sym.val_eq_coe, ← Sym.val_eq_coe, acc_def, acc_def]
  dsimp only
  rw [Fin.univ_succ]
  simp

private theorem mem_acc_apply {X : Type*} {K : ℕ} (v : Fin K → X) (k : Fin K) :
    v k ∈ acc v := by
  rw [← Sym.mem_coe, ← Sym.val_eq_coe, acc_def]
  dsimp only
  exact Multiset.mem_map_of_mem v (Finset.mem_univ k)

/-- The multiset (multinomial) coefficient of `φ : Sym X K`, defined via
`Multiset.countPerms`. -/
noncomputable def multisetCoef {X : Type*} [DecidableEq X] {K : ℕ} (φ : Sym X K) : ℕ :=
  φ.val.countPerms

/-- Definitional unfolding of `multisetCoef`. -/
theorem multisetCoef_def {X : Type*} [DecidableEq X] {K : ℕ} (φ : Sym X K) :
    multisetCoef φ = φ.val.countPerms := by
  rfl

/-- Factorial formula for the multiset coefficient `multisetCoef φ`. -/
theorem multisetCoef_eq_factorial_div {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ}
    (φ : Sym X K) :
    multisetCoef φ = K ! / ∏ x : X, (φ.val.count x)! := by
  rw [multisetCoef_def, Multiset.countPerms,
    Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), Nat.multinomial]
  simp only [Multiset.toFinsupp_apply]
  rw [sum_count_eq_size]

/-- Product identity `multisetCoef φ * ∏ x : X, (φ.val.count x)! = K !`. -/
theorem multisetCoef_mul_prod_factorial {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ}
    (φ : Sym X K) :
    multisetCoef φ * ∏ x : X, (φ.val.count x)! = K ! := by
  rw [multisetCoef_def, Multiset.countPerms,
    Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  have hfn : (⇑φ.val.toFinsupp : X → ℕ) = fun x ↦ φ.val.count x :=
    funext fun x ↦ Multiset.toFinsupp_apply _ x
  rw [hfn, Nat.mul_comm, Nat.multinomial_spec, sum_count_eq_size]

/-- Every multiset coefficient `multisetCoef φ` is strictly positive. -/
theorem multisetCoef_pos {X : Type*} [DecidableEq X] {K : ℕ} (φ : Sym X K) :
    0 < multisetCoef φ := by
  rw [multisetCoef_def, Multiset.countPerms, Finsupp.multinomial_eq]
  exact Nat.multinomial_pos _ _

/-- The number of multisets of size `K` over a finite type `X` is
`Nat.multichoose (Fintype.card X) K`. -/
theorem card_sym_eq_multichoose_card (X : Type*) [Fintype X] [DecidableEq X] (K : ℕ) :
    Fintype.card (Sym X K) = Nat.multichoose (Fintype.card X) K :=
  Sym.card_sym_eq_multichoose X K

/-- The number of sequences `v : Fin K → X` accumulating to `φ` equals `multisetCoef φ`. -/
theorem card_acc_fiber {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ} (φ : Sym X K) :
    (Finset.univ.filter fun v : Fin K → X ↦ acc v = φ).card = multisetCoef φ := by
  induction K with
  | zero =>
    have huniq : Finset.univ.filter (fun v : Fin 0 → X ↦ acc v = φ) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro v _
      exact Subsingleton.elim (acc v) φ
    have hphi : φ.val = 0 := Multiset.card_eq_zero.mp φ.2
    rw [huniq, Finset.card_univ, Fintype.card_unique, multisetCoef_def, hphi,
      Multiset.countPerms_zero]
  | succ K ih =>
    let P : ℕ := ∏ y : X, (φ.val.count y)!
    have hP_pos : 0 < P := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
    have hpart :
        (Finset.univ.filter fun v : Fin (K + 1) → X ↦ acc v = φ).card =
          ∑ x : X,
            ((Finset.univ.filter fun v : Fin (K + 1) → X ↦ acc v = φ).filter
              fun v ↦ v 0 = x).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun v : Fin (K + 1) → X ↦ v 0)
        (t := (Finset.univ : Finset X)) fun _ _ ↦ Finset.mem_univ _]
    have hfiber :
        ∀ x : X,
          ((Finset.univ.filter fun v : Fin (K + 1) → X ↦ acc v = φ).filter
            fun v ↦ v 0 = x).card =
            if hx : x ∈ φ then multisetCoef (φ.erase x hx) else 0 := by
      intro x
      by_cases hx : x ∈ φ
      · simp only [hx, ↓reduceDIte]
        rw [← ih (φ.erase x hx)]
        refine Finset.card_bij (fun v _ ↦ Fin.tail v) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          have hcons : Fin.cons x (Fin.tail v) = v := by
            rw [← hv.2]
            exact Fin.cons_self_tail v
          rw [← Sym.cons_inj_right x, ← acc_cons, hcons, hv.1, Sym.cons_erase hx]
        · intro v₁ hv₁ v₂ hv₂ htail
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          funext k
          refine Fin.cases ?_ (fun k' ↦ congrFun htail k') k
          exact hv₁.2.trans hv₂.2.symm
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨Fin.cons x w, ?_, by ext k; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, rfl⟩
          rw [acc_cons, hw, Sym.cons_erase hx]
      · simp only [hx, ↓reduceDIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv h0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        apply hx
        rw [← hv, ← h0]
        exact mem_acc_apply v 0
    have hterm :
        ∀ x : X,
          (if hx : x ∈ φ then multisetCoef (φ.erase x hx) else 0) * P =
            K ! * φ.val.count x := by
      intro x
      by_cases hx : x ∈ φ
      · simp only [hx, ↓reduceDIte]
        have hcount_pos : 0 < φ.val.count x := Multiset.count_pos.mpr hx
        have hP_eq : P = φ.val.count x * ∏ y : X, ((φ.erase x hx).val.count y)! := by
          dsimp only [P]
          rw [← Finset.mul_prod_erase (Finset.univ : Finset X) (fun y ↦ (φ.val.count y)!)
            (Finset.mem_univ x)]
          have hrest :
              ∏ y ∈ Finset.univ.erase x, (φ.val.count y)! =
                ∏ y ∈ Finset.univ.erase x, ((φ.erase x hx).val.count y)! := by
            refine Finset.prod_congr rfl fun y hy ↦ ?_
            have hne : y ≠ x := Finset.ne_of_mem_erase hy
            have heq : (φ.erase x hx).val.count y = φ.val.count y := by
              rw [Sym.val_eq_coe, Sym.coe_erase hx, ← Sym.val_eq_coe,
                Multiset.count_erase_of_ne hne]
            rw [heq]
          rw [hrest, ← Finset.mul_prod_erase (Finset.univ : Finset X)
            (fun y ↦ ((φ.erase x hx).val.count y)!) (Finset.mem_univ x)]
          have hself : (φ.erase x hx).val.count x = φ.val.count x - 1 := by
            rw [Sym.val_eq_coe, Sym.coe_erase hx, ← Sym.val_eq_coe,
              Multiset.count_erase_self]
          rw [hself, ← Nat.mul_assoc, Nat.mul_factorial_pred hcount_pos.ne']
        calc
          multisetCoef (φ.erase x hx) * P
            = (multisetCoef (φ.erase x hx) * ∏ y : X, ((φ.erase x hx).val.count y)!) *
                φ.val.count x := by
              rw [hP_eq]
              ring
          _ = K ! * φ.val.count x := by
              rw [multisetCoef_mul_prod_factorial]
      · simp [hx]
    refine Nat.eq_of_mul_eq_mul_right hP_pos ?_
    calc
      (Finset.univ.filter fun v : Fin (K + 1) → X ↦ acc v = φ).card * P
        = (∑ x : X, if hx : x ∈ φ then multisetCoef (φ.erase x hx) else 0) * P := by
          rw [hpart]
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦ hfiber x
      _ = ∑ x : X, (if hx : x ∈ φ then multisetCoef (φ.erase x hx) else 0) * P :=
          Finset.sum_mul ..
      _ = ∑ x : X, K ! * φ.val.count x :=
          Finset.sum_congr rfl fun x _ ↦ hterm x
      _ = K ! * ∑ x : X, φ.val.count x := (Finset.mul_sum ..).symm
      _ = K ! * (K + 1) := by rw [sum_count_eq_size]
      _ = (K + 1)! := by rw [Nat.mul_comm, Nat.factorial_succ]
      _ = multisetCoef φ * P := (multisetCoef_mul_prod_factorial φ).symm

/-- The sum of all multiset coefficients `multisetCoef φ` over `φ : Sym X K` equals
`(Fintype.card X) ^ K`. -/
theorem sum_multisetCoef {X : Type*} [Fintype X] [DecidableEq X] (K : ℕ) :
    ∑ φ : Sym X K, multisetCoef φ = Fintype.card X ^ K := by
  calc
    ∑ φ : Sym X K, multisetCoef φ
      = ∑ φ : Sym X K, (Finset.univ.filter fun v : Fin K → X ↦ acc v = φ).card :=
        Finset.sum_congr rfl fun φ _ ↦ (card_acc_fiber φ).symm
    _ = (Finset.univ : Finset (Fin K → X)).card :=
        (Finset.card_eq_sum_card_fiberwise (f := acc) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _).symm
    _ = Fintype.card X ^ K := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-! ### Multinomial theorem in multiset form -/

/-- Multinomial theorem in multiset form over `Sym (Fin N) K`. -/
theorem sum_pow_eq_sum_sym {R : Type*} [CommSemiring R] (N K : ℕ) (x : Fin N → R) :
    (∑ j : Fin N, x j) ^ K =
      ∑ φ : Sym (Fin N) K, (multisetCoef φ : R) * ∏ j : Fin N, x j ^ (φ.val.count j) := by
  rw [Finset.sum_pow (s := (Finset.univ : Finset (Fin N))) x K, Finset.sym_univ K]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [multisetCoef_def]
  congr 1
  rw [Finset.prod_multiset_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [Multiset.mem_toFinset] at hj
  rw [Multiset.count_eq_zero_of_notMem hj, pow_zero]

/-! ### Reversal on multisets -/

/-- Reversal operation on `Sym (Fin N) K`, induced functorially by `Fin.rev`. -/
def revertSym {N K : ℕ} (φ : Sym (Fin N) K) : Sym (Fin N) K :=
  φ.map Fin.rev

/-- Definitional unfolding of `revertSym`. -/
theorem revertSym_def {N K : ℕ} (φ : Sym (Fin N) K) :
    revertSym φ = φ.map Fin.rev := by
  rfl

/-- `revertSym` is an involution on `Sym (Fin N) K`. -/
@[simp]
theorem revertSym_revertSym {N K : ℕ} (φ : Sym (Fin N) K) :
    revertSym (revertSym φ) = φ := by
  rw [revertSym_def, revertSym_def, Sym.map_map]
  have hrev : (Fin.rev ∘ Fin.rev : Fin N → Fin N) = id := funext Fin.rev_rev
  rw [hrev, Sym.map_id]

/-- Multiplicity of `j` in `revertSym φ` equals the multiplicity of `j.rev` in `φ`. -/
theorem count_revertSym {N K : ℕ} (φ : Sym (Fin N) K) (j : Fin N) :
    (revertSym φ).val.count j = φ.val.count j.rev := by
  rw [revertSym_def, Sym.val_eq_coe, Sym.coe_map, ← Sym.val_eq_coe]
  nth_rw 1 [← Fin.rev_rev j]
  exact Multiset.count_map_eq_count' Fin.rev φ.val Fin.rev_injective j.rev

/-- Reversal preserves multiset coefficients: `multisetCoef (revertSym φ) = multisetCoef φ`. -/
theorem multisetCoef_revertSym {N K : ℕ} (φ : Sym (Fin N) K) :
    multisetCoef (revertSym φ) = multisetCoef φ := by
  rw [multisetCoef_eq_factorial_div, multisetCoef_eq_factorial_div]
  congr 1
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
  rw [count_revertSym]
  rfl

/-- For `1 ≤ N`, reversal reflects the multiset sum:
`multisetSum (revertSym φ) = (N - 1) * K - multisetSum φ`. -/
theorem multisetSum_revertSym {N K : ℕ} (hN : 1 ≤ N) (φ : Sym (Fin N) K) :
    multisetSum (revertSym φ) = (N - 1) * K - multisetSum φ := by
  have hrev_sum :
      multisetSum (revertSym φ) = ∑ j : Fin N, φ.val.count j * j.rev.val := by
    rw [multisetSum_def]
    calc
      ∑ j : Fin N, (revertSym φ).val.count j * j.val
        = ∑ j : Fin N, φ.val.count j.rev * j.val :=
          Finset.sum_congr rfl fun j _ ↦ by rw [count_revertSym]
      _ = ∑ j : Fin N, φ.val.count j * j.rev.val :=
          Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by
            change φ.val.count j.rev * j.val = φ.val.count j.rev * j.rev.rev.val
            rw [Fin.rev_rev]
  have hadd : multisetSum (revertSym φ) + multisetSum φ = (N - 1) * K := by
    rw [hrev_sum, multisetSum_def, ← Finset.sum_add_distrib]
    calc
      ∑ j : Fin N, (φ.val.count j * j.rev.val + φ.val.count j * j.val)
        = ∑ j : Fin N, φ.val.count j * (j.rev.val + j.val) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← Nat.mul_add]
      _ = ∑ j : Fin N, φ.val.count j * (N - 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := j.isLt
          have hval : j.rev.val + j.val = N - 1 := by
            rw [Fin.val_rev]
            omega
          rw [hval]
      _ = (∑ j : Fin N, φ.val.count j) * (N - 1) := (Finset.sum_mul ..).symm
      _ = K * (N - 1) := by rw [sum_count_eq_size]
      _ = (N - 1) * K := Nat.mul_comm _ _
  omega

/-- Reversal sum characterization: for `1 ≤ N` and `i ≤ (N - 1) * K`,
`multisetSum φ = i` if and only if `multisetSum (revertSym φ) = (N - 1) * K - i`. -/
theorem multisetSum_revertSym_eq_iff {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K)
    (φ : Sym (Fin N) K) :
    multisetSum φ = i ↔ multisetSum (revertSym φ) = (N - 1) * K - i := by
  have hrev := multisetSum_revertSym hN φ
  have hle := multisetSum_le hN φ
  omega

/-! ### Multiset formulation of $N$-nomial coefficients and reversal symmetry -/

/-- Multiset formulation of the $N$-nomial coefficient: `nnomial N K i` equals the sum of
`multisetCoef φ` over all `φ ∈ multisetsWithSum N K i`. -/
theorem nnomial_eq_sum_multisetCoef (N K i : ℕ) :
    nnomial N K i = ∑ φ ∈ multisetsWithSum N K i, multisetCoef φ := by
  rw [nnomial_eq_card_seqsWithSum,
    Finset.card_eq_sum_card_fiberwise (f := acc) (t := multisetsWithSum N K i)
      fun v hv ↦ by
        rw [Finset.mem_coe, mem_seqsWithSum_iff] at hv
        rw [Finset.mem_coe, mem_multisetsWithSum_iff, multisetSum_acc, hv]]
  refine Finset.sum_congr rfl fun φ hφ ↦ ?_
  rw [mem_multisetsWithSum_iff] at hφ
  have hfilter :
      (seqsWithSum N K i).filter (fun v ↦ acc v = φ) =
        Finset.univ.filter (fun v ↦ acc v = φ) := by
    ext v
    simp only [Finset.mem_filter, mem_seqsWithSum_iff, Finset.mem_univ, true_and]
    constructor
    · intro hv
      exact hv.2
    · intro hv
      refine ⟨?_, hv⟩
      rw [← multisetSum_acc, hv, hφ]
  rw [hfilter, card_acc_fiber]

/-- Reversal symmetry of $N$-nomial coefficients: for `1 ≤ N` and `i ≤ (N - 1) * K`,
`nnomial N K i = nnomial N K ((N - 1) * K - i)`. -/
theorem nnomial_rev {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) :
    nnomial N K i = nnomial N K ((N - 1) * K - i) := by
  rw [nnomial_eq_sum_multisetCoef, nnomial_eq_sum_multisetCoef]
  refine Finset.sum_bij (fun φ _ ↦ revertSym φ) ?_ ?_ ?_ ?_
  · intro φ hφ
    rw [mem_multisetsWithSum_iff] at hφ ⊢
    exact (multisetSum_revertSym_eq_iff hN hi φ).mp hφ
  · intro φ₁ _ φ₂ _ h
    calc
      φ₁ = revertSym (revertSym φ₁) := (revertSym_revertSym φ₁).symm
      _ = revertSym (revertSym φ₂) := by rw [h]
      _ = φ₂ := revertSym_revertSym φ₂
  · intro ψ hψ
    rw [mem_multisetsWithSum_iff] at hψ
    refine ⟨revertSym ψ, ?_, revertSym_revertSym ψ⟩
    rw [mem_multisetsWithSum_iff, multisetSum_revertSym hN ψ, hψ]
    omega
  · intro φ _
    exact (multisetCoef_revertSym φ).symm

/-! ### Polynomial characterization of $N$-nomials -/

/-- Polynomial expansion theorem: for `1 ≤ N` and any `x` in a commutative semiring `R`,
`(∑ j ∈ Finset.range N, x ^ j) ^ K` equals
`∑ i ∈ Finset.range ((N - 1) * K + 1), (nnomial N K i : R) * x ^ i`. -/
theorem sum_pow_eq_sum_nnomial_mul_pow {R : Type*} [CommSemiring R] {N : ℕ} (hN : 1 ≤ N)
    (K : ℕ) (x : R) :
    (∑ j ∈ Finset.range N, x ^ j) ^ K =
      ∑ i ∈ Finset.range ((N - 1) * K + 1), (nnomial N K i : R) * x ^ i := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j) N, sum_pow_eq_sum_sym]
  have hterm :
      ∀ φ : Sym (Fin N) K,
        (multisetCoef φ : R) * ∏ j : Fin N, (x ^ j.val) ^ (φ.val.count j) =
          (multisetCoef φ : R) * x ^ multisetSum φ := by
    intro φ
    congr 1
    calc
      ∏ j : Fin N, (x ^ j.val) ^ (φ.val.count j)
        = ∏ j : Fin N, x ^ (φ.val.count j * j.val) :=
          Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, Nat.mul_comm]
      _ = x ^ (∑ j : Fin N, φ.val.count j * j.val) := Finset.prod_pow_eq_pow_sum ..
      _ = x ^ multisetSum φ := by rw [multisetSum_def]
  rw [Finset.sum_congr rfl fun φ _ ↦ hterm φ]
  rw [← Finset.sum_fiberwise_of_maps_to (g := multisetSum)
    (t := Finset.range ((N - 1) * K + 1))
    (fun φ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (multisetSum_le hN φ)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner :
      ∑ φ ∈ Finset.univ.filter (fun φ : Sym (Fin N) K ↦ multisetSum φ = i),
          (multisetCoef φ : R) * x ^ multisetSum φ =
        ∑ φ ∈ multisetsWithSum N K i, (multisetCoef φ : R) * x ^ i := by
    refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    rw [mem_multisetsWithSum_iff] at hφ
    rw [hφ]
  rw [hinner, ← Finset.sum_mul, ← Nat.cast_sum, ← nnomial_eq_sum_multisetCoef]

/-! ### Weighted multiplicity sum helper -/

/-- Multiplicity-weighted sum of `multisetCoef φ` over `multisetsWithSum N K i`: for `1 ≤ K`
and `j : Fin N`, `∑ φ ∈ multisetsWithSum N K i, multisetCoef φ * φ.val.count j` equals
`K * nnomial N (K - 1) (i - j.val)` if `j.val ≤ i` and `0` otherwise. -/
theorem sum_multisetCoef_mul_count {N K i : ℕ} (hK : 1 ≤ K) (j : Fin N) :
    ∑ φ ∈ multisetsWithSum N K i, multisetCoef φ * φ.val.count j =
      if j.val ≤ i then K * nnomial N (K - 1) (i - j.val) else 0 := by
  have hstep1 :
      ∀ φ ∈ multisetsWithSum N K i,
        multisetCoef φ * φ.val.count j =
          ∑ v ∈ (seqsWithSum N K i).filter (fun v ↦ acc v = φ), (acc v).val.count j := by
    intro φ hφ
    rw [mem_multisetsWithSum_iff] at hφ
    have hfilter :
        (seqsWithSum N K i).filter (fun v ↦ acc v = φ) =
          Finset.univ.filter (fun v ↦ acc v = φ) := by
      ext v
      simp only [Finset.mem_filter, mem_seqsWithSum_iff, Finset.mem_univ, true_and]
      constructor
      · intro hv
        exact hv.2
      · intro hv
        refine ⟨?_, hv⟩
        rw [← multisetSum_acc, hv, hφ]
    rw [hfilter]
    have hconst :
        ∑ v ∈ Finset.univ.filter (fun v : Fin K → Fin N ↦ acc v = φ), (acc v).val.count j =
          ∑ _v ∈ Finset.univ.filter (fun v : Fin K → Fin N ↦ acc v = φ), φ.val.count j := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.mem_filter] at hv
      rw [hv.2]
    rw [hconst, Finset.sum_const, smul_eq_mul, card_acc_fiber]
  rw [Finset.sum_congr rfl hstep1]
  rw [Finset.sum_fiberwise_of_maps_to (g := acc) (t := multisetsWithSum N K i)
    fun v hv ↦ by
      rw [mem_seqsWithSum_iff] at hv
      rw [mem_multisetsWithSum_iff, multisetSum_acc, hv]]
  have hcount :
      ∀ v : Fin K → Fin N,
        (acc v).val.count j = ∑ k : Fin K, if v k = j then 1 else 0 := by
    intro v
    rw [count_acc, Finset.card_filter]
  simp_rw [hcount]
  rw [Finset.sum_comm]
  have hproj :
      ∀ k : Fin K,
        (∑ v ∈ seqsWithSum N K i, if v k = j then 1 else 0) =
          if j.val ≤ i then nnomial N (K - 1) (i - j.val) else 0 := by
    intro k
    have hfilter :
        (seqsWithSum N K i).filter (fun v ↦ v k = j) =
          Finset.univ.filter (fun v : Fin K → Fin N ↦ seqSum v = i ∧ v k = j) := by
      ext v
      simp [mem_seqsWithSum_iff]
    rw [← Finset.card_filter, hfilter, card_seqsWithSum_proj_eq]
  rw [Finset.sum_congr rfl fun k _ ↦ hproj k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  split_ifs <;> simp

end Papers.arxiv_2507_05719
