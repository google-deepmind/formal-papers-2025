module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gurninder Singh Sandhu and Nadeem Ur Rehman,
"On derivations and semiprime ideal of rings", arXiv:2502.17965v3 (2025-11-26),
https://arxiv.org/abs/2502.17965v3. Original paper copyright (c) 2025 Gurninder Singh Sandhu and
Nadeem Ur Rehman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2502_17965.VukmanCommuting

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Centralizing Commutator Identities for Derivations on Semiprime Ideals

This module formalizes the semiprime-ideal centralizing Engel theorem and its semiprime- and
prime-ring corollaries from Section 2 of Sandhu and Rehman (`arXiv:2502.17965v3`, 2025-11-26).

Given a (possibly non-unital) associative ring $R$, a two-sided ideal $I$, a semiprime two-sided
ideal $T$ such that $R / T$ is $2$-torsion-free, and a derivation $d : R \to R$ such that the
coset of $\lbrack \lbrack d(x), x \rbrack, x \rbrack$ lies in the center $Z(R / T)$ for every
$x \in I$, we prove that $d$ is $T$-commuting on $I$ ($\lbrack d(x), x \rbrack \in T$ for all
$x \in I$). Iterating right commutation with $x$ on the exact polarized expansion
$6\lbrack y, x \rbrack \lbrack \lbrack d(x), x \rbrack, x \rbrack +
4\lbrack \lbrack y, x \rbrack, x \rbrack \lbrack d(x), x \rbrack +
\lbrack \lbrack \lbrack y, x \rbrack, x \rbrack, x \rbrack d(x) \in T$ eliminates the degree-$3$
commutator term via $4 - 3 = 1$ using only $2$-torsion-freeness (avoiding division by $3$).
Specializing to $T = \bot$ shows that on any $2$-torsion-free semiprime ring $R$, if
$x \mapsto \lbrack d(x), x \rbrack$ is centralizing on $I$, then $d$ is commuting on $I$ and maps
$I$ into $Z(R)$; on any noncommutative prime ring $R$ with $\mathrm{char}(R) \neq 2$ (including
$\mathrm{char}(R) = 3$), any derivation $d$ for which $x \mapsto \lbrack d(x), x \rbrack$ is
centralizing on $R$ vanishes identically.

## Main declarations

- `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_mk_lie_lie_mem_center`: semiprime-ideal
  theorem deducing `Ring.IsIdealCommutingOn d T I` from $2$-torsion-freeness of $R / T$ and
  centrality of `TwoSidedIdeal.Quotient.mk T ⁅⁅d x, x⁆, x⁆` in `R ⧸ T` for all $x \in I$.
- `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_lie_lie_mem`: elementwise
  commutator variant phrased directly via $(2 : \mathbb{N}) \bullet x \in T \implies x \in T$ and
  $\lbrack \lbrack \lbrack d(x), x \rbrack, x \rbrack, r \rbrack \in T$.
- `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn`,
  `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn_univ`:
  semiprime-ring corollaries for an arbitrary two-sided ideal $I$ (yielding $d(I) \subseteq Z(R)$)
  and for `Set.univ` (yielding $d(R) \subseteq Z(R)$).
- `Papers.arxiv_2502_17965.exists_lie_isCentralizingOn_ideal_not_apply_mem_center`: witness on
  $\mathbb{Q} \times M_2(\mathbb{Q})$ showing that when $I \neq \top$, centralizing behavior of
  $x \mapsto \lbrack d(x), x \rbrack$ on $I \neq \bot$ need not force $d(R) \subseteq Z(R)$.
- `Papers.arxiv_2502_17965.eq_zero_of_lie_isCentralizingOn_univ`,
  `Papers.arxiv_2502_17965.eq_zero_of_lie_isCentralizingOn_univ_nonUnital`: noncommutative
  prime-ring vanishing theorems (unital `ringChar R ≠ 2` and non-unital $2$-torsion-free
  formulations), valid in characteristic $3$.
- `Papers.arxiv_2502_17965.eq_zero_of_lie_isCentralizingOn_matrix_zmod_three`: characteristic-$3$
  benchmark on $M_2(\mathbb{Z} / 3\mathbb{Z})$ illustrating that $\mathrm{char}(R) \neq 3$ is
  unnecessary.

## Source correspondence

- `arXiv:2502.17965v3`, Theorem 2.5 (`arXiv.tex`, lines 231--271):
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_mk_lie_lie_mem_center`,
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_lie_lie_mem`.
- `arXiv:2502.17965v3`, Corollary 2.6 (`arXiv.tex`, lines 273--275):
  `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn`,
  `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn_univ`,
  `Papers.arxiv_2502_17965.exists_lie_isCentralizingOn_ideal_not_apply_mem_center`.
- `arXiv:2502.17965v3`, Corollary 2.7 and preceding remark (`arXiv.tex`, lines 277--281):
  `Papers.arxiv_2502_17965.eq_zero_of_lie_isCentralizingOn_univ`,
  `Papers.arxiv_2502_17965.eq_zero_of_lie_isCentralizingOn_univ_nonUnital`,
  `Papers.arxiv_2502_17965.eq_zero_of_lie_isCentralizingOn_matrix_zmod_three`.

## Formalization notes

- **Formalization note on $\mathrm{char}(R / T) \neq 2$ and ideal side conditions in Theorem 2.5
  and Corollary 2.6**: On a semiprime quotient $R / T$ (or semiprime ring $R$), additive
  characteristic $\neq 2$ does not by itself exclude nonzero $2$-torsion; following standard
  convention in semiprime ring theory, $\mathrm{char}(R / T) \neq 2$ is formalized as
  $2$-torsion-freeness of $R / T$ (and in Corollary 2.7, where $R$ is prime and unital, via
  `ringChar R ≠ 2`). The assumptions $I \neq \{0\}$ and $T \subsetneq I$ are unused and omitted.
- **Statement discrepancy in Corollary 2.6 (`arXiv.tex`, lines 273--275)**: For a proper nonzero
  ideal $I$ of a semiprime ring $R$, $d$ commuting on $I$ forces $d(I) \subseteq Z(R)$ rather than
  $d(R) \subseteq Z(R)$, as shown on $\mathbb{Q} \times M_2(\mathbb{Q})$ by
  `Papers.arxiv_2502_17965.exists_lie_isCentralizingOn_ideal_not_apply_mem_center`; when $I = R$,
  $d(R) \subseteq Z(R)$ holds
  (`Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn_univ`).
-/

public section

namespace Papers.arxiv_2502_17965

open RingDerivation

/-! ### 1. Semiprime-ideal centralizing Engel theorem -/

section CentralizingTheorem

variable {R : Type*} [NonUnitalRing R]

private lemma lie_mem_right {I : TwoSidedIdeal R} (r : R) {x : R} (hx : x ∈ I) :
    ⁅r, x⁆ ∈ I := by
  rw [Ring.lie_def]
  exact I.sub_mem (I.mul_mem_left r x hx) (I.mul_mem_right x r hx)

private lemma centralizing_polarize {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ∀ r : R, ⁅⁅⁅d x, x⁆, x⁆, r⁆ ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I)
    (r : R) :
    ⁅⁅⁅d x, x⁆, y⁆ + ⁅⁅d x, y⁆, x⁆ + ⁅⁅d y, x⁆, x⁆, r⁆ ∈ T := by
  apply hchar
  have hxy := h (x + y) (I.add_mem hx hy) r
  have hnxy := h (-x + y) (I.add_mem (I.neg_mem hx) hy) r
  have hyy := T.nsmul_mem 2 (h y hy r)
  have hcomb := T.sub_mem (T.add_mem hxy hnxy) hyy
  have hid : (2 : ℕ) • ⁅⁅⁅d x, x⁆, y⁆ + ⁅⁅d x, y⁆, x⁆ + ⁅⁅d y, x⁆, x⁆, r⁆ =
      ⁅⁅⁅d (x + y), x + y⁆, x + y⁆, r⁆ + ⁅⁅⁅d (-x + y), -x + y⁆, -x + y⁆, r⁆ -
        (2 : ℕ) • ⁅⁅⁅d y, y⁆, y⁆, r⁆ := by
    noncomm_ring [Ring.lie_def, map_add, map_neg]
  rwa [hid]

private lemma polar_mul_right_sub_eq (d : RingDerivation R) (x y : R) :
    (⁅⁅d x, x⁆, y * x⁆ + ⁅⁅d x, y * x⁆, x⁆ + ⁅⁅d (y * x), x⁆, x⁆) -
        (⁅⁅d x, x⁆, y⁆ + ⁅⁅d x, y⁆, x⁆ + ⁅⁅d y, x⁆, x⁆) * x =
      (3 : ℕ) • (y * ⁅⁅d x, x⁆, x⁆) + (3 : ℕ) • (⁅y, x⁆ * ⁅d x, x⁆) + ⁅⁅y, x⁆, x⁆ * d x := by
  noncomm_ring [Ring.lie_def, d.leibniz]

private lemma centralizing_rel_one {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ∀ r : R, ⁅⁅⁅d x, x⁆, x⁆, r⁆ ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    (6 : ℕ) • (⁅y, x⁆ * ⁅⁅d x, x⁆, x⁆) + (4 : ℕ) • (⁅⁅y, x⁆, x⁆ * ⁅d x, x⁆) +
      ⁅⁅⁅y, x⁆, x⁆, x⁆ * d x ∈ T := by
  have hyx := centralizing_polarize d hchar h hx (I.mul_mem_right y x hy) x
  have hy_x := T.mul_mem_right _ x (centralizing_polarize d hchar h hx hy x)
  have hex := T.nsmul_mem 3 (T.mul_mem_left y _ (h x hx x))
  have hdiff : ⁅(⁅⁅d x, x⁆, y * x⁆ + ⁅⁅d x, y * x⁆, x⁆ + ⁅⁅d (y * x), x⁆, x⁆) -
      (⁅⁅d x, x⁆, y⁆ + ⁅⁅d x, y⁆, x⁆ + ⁅⁅d y, x⁆, x⁆) * x, x⁆ ∈ T := by
    have hsub := T.sub_mem hyx hy_x
    have hbr : ∀ u : R, ⁅u, x⁆ * x = ⁅u * x, x⁆ := fun u ↦ by noncomm_ring [Ring.lie_def]
    have hlin : ∀ u v : R, ⁅u - v, x⁆ = ⁅u, x⁆ - ⁅v, x⁆ := fun u v ↦ by
      noncomm_ring [Ring.lie_def]
    rwa [hlin, ← hbr]
  rw [polar_mul_right_sub_eq] at hdiff
  have hcomb := T.sub_mem hdiff hex
  let a : R := ⁅d x, x⁆
  have hid : (6 : ℕ) • (⁅y, x⁆ * ⁅a, x⁆) + (4 : ℕ) • (⁅⁅y, x⁆, x⁆ * a) +
      ⁅⁅⁅y, x⁆, x⁆, x⁆ * d x =
      ⁅(3 : ℕ) • (y * ⁅a, x⁆) + (3 : ℕ) • (⁅y, x⁆ * a) + ⁅⁅y, x⁆, x⁆ * d x, x⁆ -
        (3 : ℕ) • (y * ⁅⁅a, x⁆, x⁆) := by
    dsimp only [a]
    noncomm_ring [Ring.lie_def]
  rwa [hid]

private lemma centralizing_rel_two {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ∀ r : R, ⁅⁅⁅d x, x⁆, x⁆, r⁆ ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    (4 : ℕ) • (⁅⁅y, x⁆, x⁆ * ⁅⁅d x, x⁆, x⁆) + ⁅⁅⁅y, x⁆, x⁆, x⁆ * ⁅d x, x⁆ ∈ T := by
  have h1 := T.mul_mem_right _ x (centralizing_rel_one d hchar h hx hy)
  have h2 := centralizing_rel_one d hchar h hx (I.mul_mem_right y x hy)
  have h3 := T.nsmul_mem 6 (T.mul_mem_left ⁅y, x⁆ _ (h x hx x))
  have hcomb := T.sub_mem (T.sub_mem h1 h2) h3
  let a : R := ⁅d x, x⁆
  have hid : (4 : ℕ) • (⁅⁅y, x⁆, x⁆ * ⁅a, x⁆) + ⁅⁅⁅y, x⁆, x⁆, x⁆ * a =
      ((6 : ℕ) • (⁅y, x⁆ * ⁅a, x⁆) + (4 : ℕ) • (⁅⁅y, x⁆, x⁆ * a) +
        ⁅⁅⁅y, x⁆, x⁆, x⁆ * d x) * x -
      ((6 : ℕ) • (⁅y * x, x⁆ * ⁅a, x⁆) + (4 : ℕ) • (⁅⁅y * x, x⁆, x⁆ * a) +
        ⁅⁅⁅y * x, x⁆, x⁆, x⁆ * d x) -
      (6 : ℕ) • (⁅y, x⁆ * ⁅⁅a, x⁆, x⁆) := by
    dsimp only [a]
    noncomm_ring [Ring.lie_def]
  rwa [hid]

private lemma centralizing_rel_three {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ∀ r : R, ⁅⁅⁅d x, x⁆, x⁆, r⁆ ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅⁅⁅y, x⁆, x⁆, x⁆ * ⁅⁅d x, x⁆, x⁆ ∈ T := by
  have h1 := T.mul_mem_right _ x (centralizing_rel_two d hchar h hx hy)
  have h2 := centralizing_rel_two d hchar h hx (I.mul_mem_right y x hy)
  have h3 := T.nsmul_mem 4 (T.mul_mem_left ⁅⁅y, x⁆, x⁆ _ (h x hx x))
  have hcomb := T.sub_mem (T.sub_mem h1 h2) h3
  let a : R := ⁅d x, x⁆
  have hid : ⁅⁅⁅y, x⁆, x⁆, x⁆ * ⁅a, x⁆ =
      ((4 : ℕ) • (⁅⁅y, x⁆, x⁆ * ⁅a, x⁆) + ⁅⁅⁅y, x⁆, x⁆, x⁆ * a) * x -
      ((4 : ℕ) • (⁅⁅y * x, x⁆, x⁆ * ⁅a, x⁆) + ⁅⁅⁅y * x, x⁆, x⁆, x⁆ * a) -
      (4 : ℕ) • (⁅⁅y, x⁆, x⁆ * ⁅⁅a, x⁆, x⁆) := by
    noncomm_ring [Ring.lie_def]
  rwa [hid]

private lemma lie_lie_mul_sq_mem {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ∀ r : R, ⁅⁅⁅d x, x⁆, x⁆, r⁆ ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅⁅y, x⁆, x⁆ * (⁅⁅d x, x⁆, x⁆ * ⁅⁅d x, x⁆, x⁆) ∈ T := by
  let a : R := ⁅d x, x⁆
  let e : R := ⁅a, x⁆
  have hex : ⁅e, x⁆ ∈ T := h x hx x
  have hexx : ⁅⁅e, x⁆, x⁆ ∈ T := by
    rw [Ring.lie_def]; exact T.sub_mem (T.mul_mem_right _ x hex) (T.mul_mem_left x _ hex)
  have h1 := T.mul_mem_right _ e (centralizing_rel_two d hchar h hx hy)
  have h2 := centralizing_rel_three d hchar h hx (I.mul_mem_right y a hy)
  have h3 := T.nsmul_mem 3 (T.mul_mem_right _ e (T.mul_mem_left ⁅y, x⁆ _ hex))
  have h4 := T.mul_mem_right _ e (T.mul_mem_left y _ hexx)
  have hcomb := T.add_mem (T.add_mem (T.sub_mem h1 h2) h3) h4
  have hid : ⁅⁅y, x⁆, x⁆ * (e * e) =
      ((4 : ℕ) • (⁅⁅y, x⁆, x⁆ * e) + ⁅⁅⁅y, x⁆, x⁆, x⁆ * a) * e -
      ⁅⁅⁅y * a, x⁆, x⁆, x⁆ * e +
      (3 : ℕ) • (⁅y, x⁆ * ⁅e, x⁆ * e) +
      y * ⁅⁅e, x⁆, x⁆ * e := by
    dsimp only [e]
    noncomm_ring [Ring.lie_def]
  rwa [hid]

private lemma mul_cube_add_two_nsmul_mem {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ∀ r : R, ⁅⁅⁅d x, x⁆, x⁆, r⁆ ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    y * (⁅⁅d x, x⁆, x⁆ * ⁅⁅d x, x⁆, x⁆ * ⁅⁅d x, x⁆, x⁆) +
      (2 : ℕ) • (⁅y, x⁆ * ⁅d x, x⁆ * (⁅⁅d x, x⁆, x⁆ * ⁅⁅d x, x⁆, x⁆)) ∈ T := by
  let a : R := ⁅d x, x⁆
  let e : R := ⁅a, x⁆
  have hedx : ⁅e, d x⁆ ∈ T := h x hx (d x)
  have he2dx : ⁅e * e, d x⁆ ∈ T := by
    have heq : ⁅e * e, d x⁆ = e * ⁅e, d x⁆ + ⁅e, d x⁆ * e := by noncomm_ring [Ring.lie_def]
    rw [heq]
    exact T.add_mem (T.mul_mem_left e _ hedx) (T.mul_mem_right _ e hedx)
  have h1 := lie_lie_mul_sq_mem d hchar h hx (I.mul_mem_right y (d x) hy)
  have h2 := T.mul_mem_right _ (d x) (lie_lie_mul_sq_mem d hchar h hx hy)
  have h3 := T.mul_mem_left ⁅⁅y, x⁆, x⁆ _ he2dx
  have hcomb := T.add_mem (T.sub_mem h1 h2) h3
  have hid : y * (e * e * e) + (2 : ℕ) • (⁅y, x⁆ * a * (e * e)) =
      ⁅⁅y * d x, x⁆, x⁆ * (e * e) - (⁅⁅y, x⁆, x⁆ * (e * e)) * d x +
        ⁅⁅y, x⁆, x⁆ * ⁅e * e, d x⁆ := by
    dsimp only [a, e]
    noncomm_ring [Ring.lie_def]
  rwa [hid]

private lemma lie_mul_sq_mem {I T : TwoSidedIdeal R} [hT : T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ∀ r : R, ⁅⁅⁅d x, x⁆, x⁆, r⁆ ∈ T) {x : R} (hx : x ∈ I) :
    ⁅d x, x⁆ * (⁅⁅d x, x⁆, x⁆ * ⁅⁅d x, x⁆, x⁆) ∈ T := by
  let a : R := ⁅d x, x⁆
  let e : R := ⁅a, x⁆
  have haI : a ∈ I := lie_mem_right (d x) hx
  have heI : e ∈ I := lie_mem_right a hx
  have he2I : e * e ∈ I := I.mul_mem_left e e heI
  have haya : ∀ y ∈ I, a * y * a * (e * e) ∈ T := fun y hy ↦ by
    apply hchar
    have h1 := mul_cube_add_two_nsmul_mem d hchar h hx (I.mul_mem_left (d x) y hy)
    have h2 := T.mul_mem_left (d x) _ (mul_cube_add_two_nsmul_mem d hchar h hx hy)
    have hcomb := T.sub_mem h1 h2
    have hid : (2 : ℕ) • (a * y * a * (e * e)) =
        ((d x * y) * (e * e * e) + (2 : ℕ) • (⁅d x * y, x⁆ * a * (e * e))) -
        d x * (y * (e * e * e) + (2 : ℕ) • (⁅y, x⁆ * a * (e * e))) := by
      dsimp only [a]
      noncomm_ring [Ring.lie_def]
    rwa [hid]
  refine hT.mem_of_forall_mul_mul_mem fun r ↦ ?_
  simpa only [mul_assoc] using haya ((e * e) * r) (I.mul_mem_right (e * e) r he2I)

/-- Elementwise $2$-torsion-free formulation of the semiprime-ideal centralizing Engel theorem: if
$T$ is a semiprime two-sided ideal of a (possibly non-unital) associative ring $R$ such that
$(2 : \mathbb{N}) \bullet x \in T \implies x \in T$, and a derivation $d : R \to R$ satisfies
$\lbrack \lbrack \lbrack d(x), x \rbrack, x \rbrack, r \rbrack \in T$ for all $x \in I$ and
$r \in R$, then $d$ is $T$-commuting on $I$. -/
theorem isIdealCommutingOn_of_forall_lie_lie_lie_mem (I T : TwoSidedIdeal R) [hT : T.IsSemiprime]
    (d : RingDerivation R) (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ∀ r : R, ⁅⁅⁅d x, x⁆, x⁆, r⁆ ∈ T) :
    Ring.IsIdealCommutingOn d T I := by
  refine isIdealCommutingOn_of_forall_lie_lie_mem' I T d hchar fun x hx ↦ ?_
  let e : R := ⁅⁅d x, x⁆, x⁆
  have heI : e ∈ I := lie_mem_right ⁅d x, x⁆ hx
  have hae2 : ⁅d x, x⁆ * (e * e) ∈ T := lie_mul_sq_mem d hchar h hx
  have hy_cube : ∀ y ∈ I, y * (e * e * e) ∈ T := fun y hy ↦ by
    have hstep : y * (e * e * e) + (2 : ℕ) • (⁅y, x⁆ * ⁅d x, x⁆ * (e * e)) ∈ T :=
      mul_cube_add_two_nsmul_mem d hchar h hx hy
    have hrem : (2 : ℕ) • (⁅y, x⁆ * ⁅d x, x⁆ * (e * e)) ∈ T := by
      rw [mul_assoc ⁅y, x⁆ ⁅d x, x⁆ (e * e)]
      exact T.nsmul_mem 2 (T.mul_mem_left ⁅y, x⁆ _ hae2)
    simpa only [add_sub_cancel_right] using T.sub_mem hstep hrem
  have he2T : e * e ∈ T := by
    refine hT.mem_of_forall_mul_mul_mem fun r ↦ ?_
    have h1 : (e * r) * (e * e * e) ∈ T := hy_cube (e * r) (I.mul_mem_right e r heI)
    have h2 : e * ⁅e, r⁆ * (e * e) ∈ T :=
      T.mul_mem_right _ (e * e) (T.mul_mem_left e _ (h x hx r))
    have hid : (e * e) * r * (e * e) = (e * r) * (e * e * e) + e * ⁅e, r⁆ * (e * e) := by
      noncomm_ring [Ring.lie_def]
    rw [hid]
    exact T.add_mem h1 h2
  refine hT.mem_of_forall_mul_mul_mem fun r ↦ ?_
  have hid : e * r * e = r * (e * e) + ⁅e, r⁆ * e := by noncomm_ring [Ring.lie_def]
  rw [hid]
  exact T.add_mem (T.mul_mem_left r _ he2T) (T.mul_mem_right _ e (h x hx r))

/-- **Semiprime-ideal centralizing Engel theorem**: if $T$ is a semiprime two-sided ideal of a
(possibly non-unital) associative ring $R$ such that $R / T$ is $2$-torsion-free, and a derivation
$d : R \to R$ satisfies $\overline{\lbrack \lbrack d(x), x \rbrack, x \rbrack} \in Z(R / T)$ for
every $x$ in a two-sided ideal $I$, then $d$ is $T$-commuting on $I$
($\lbrack d(x), x \rbrack \in T$ for all $x \in I$). -/
theorem isIdealCommutingOn_of_forall_mk_lie_lie_mem_center (I T : TwoSidedIdeal R)
    [T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, TwoSidedIdeal.Quotient.mk T ⁅⁅d x, x⁆, x⁆ ∈ Set.center (R ⧸ T)) :
    Ring.IsIdealCommutingOn d T I := by
  refine isIdealCommutingOn_of_forall_lie_lie_lie_mem I T d
    (fun a ha ↦ ?_) (fun x hx r ↦ ?_)
  · rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem] at ha ⊢
    exact hchar _ (by rwa [← map_nsmul])
  · have hcent := (Semigroup.mem_center_iff.mp (h x hx)) (TwoSidedIdeal.Quotient.mk T r)
    rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, Ring.lie_def, map_sub, map_mul, map_mul]
    exact sub_eq_zero.mpr hcent.symm

end CentralizingTheorem

/-! ### 2. Semiprime-ring centralizing commutator corollaries and ideal-vs-ring witness -/

section SemiprimeCorollaries

/-- On a (possibly non-unital) $2$-torsion-free semiprime associative ring $R$, if a derivation
$d : R \to R$ has the property that $x \mapsto \lbrack d(x), x \rbrack$ is centralizing on a
two-sided ideal $I$, then $d$ is commuting on $I$ and maps $I$ into $\mathrm{Set.center}\;R$. -/
theorem isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn {R : Type*} [NonUnitalRing R]
    [IsSemiprimeRing R] (I : TwoSidedIdeal R) (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x = 0 → x = 0)
    (h : Ring.IsCentralizingOn (fun x ↦ ⁅d x, x⁆) I) :
    Ring.IsCommutingOn d I ∧ ∀ x ∈ I, d x ∈ Set.center R := by
  have hbot : Ring.IsIdealCommutingOn d ⊥ I :=
    isIdealCommutingOn_of_forall_lie_lie_lie_mem I ⊥ d
      (fun x hx ↦ (TwoSidedIdeal.mem_bot R).mpr (hchar x ((TwoSidedIdeal.mem_bot R).mp hx)))
      fun x hx r ↦ by
        rw [TwoSidedIdeal.mem_bot, Ring.lie_def, sub_eq_zero]
        exact ((Semigroup.mem_center_iff.mp (Ring.isCentralizingOn_iff.mp h x hx)) r).symm
  have hcomm : Ring.IsCommutingOn d I := Ring.isIdealCommutingOn_bot_iff.mp hbot
  exact ⟨hcomm, fun x hx ↦ apply_mem_center_of_isCommutingOn_ideal d hcomm hx⟩

/-- Global specialization of
`Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn`: on a
(possibly non-unital) $2$-torsion-free semiprime associative ring $R$, if
$x \mapsto \lbrack d(x), x \rbrack$ is centralizing on $R$, then $d$ is commuting on $R$ and maps
all of $R$ into $\mathrm{Set.center}\;R$. -/
theorem isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn_univ {R : Type*}
    [NonUnitalRing R] [IsSemiprimeRing R] (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x = 0 → x = 0)
    (h : Ring.IsCentralizingOn (fun x ↦ ⁅d x, x⁆) Set.univ) :
    Ring.IsCommutingOn d Set.univ ∧ ∀ x : R, d x ∈ Set.center R := by
  have htop := isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn (⊤ : TwoSidedIdeal R)
    d hchar (h.mono (Set.subset_univ _))
  exact ⟨Ring.isCommutingOn_iff.mpr fun x _ ↦ Ring.isCommutingOn_iff.mp htop.1 x
      (TwoSidedIdeal.mem_top R),
    fun x ↦ htop.2 x (TwoSidedIdeal.mem_top R)⟩

/-- Counterexample on $\mathbb{Q} \times M_2(\mathbb{Q})$ showing that in a $2$-torsion-free
semiprime ring of characteristic $0 \neq 2$, a derivation $d$ for which
$x \mapsto \lbrack d(x), x \rbrack$ is centralizing on a nonzero two-sided ideal $I$ need not map
all of $R$ into $\mathrm{Set.center}\;R$. -/
theorem exists_lie_isCentralizingOn_ideal_not_apply_mem_center :
    IsSemiprimeRing (ℚ × Matrix (Fin 2) (Fin 2) ℚ) ∧
      ringChar (ℚ × Matrix (Fin 2) (Fin 2) ℚ) ≠ 2 ∧
      (∀ x : ℚ × Matrix (Fin 2) (Fin 2) ℚ, (2 : ℕ) • x = 0 → x = 0) ∧
      ∃ (I : TwoSidedIdeal (ℚ × Matrix (Fin 2) (Fin 2) ℚ))
        (d : RingDerivation (ℚ × Matrix (Fin 2) (Fin 2) ℚ)),
        I ≠ ⊥ ∧ Ring.IsCentralizingOn (fun x ↦ ⁅d x, x⁆) I ∧
        ¬ ∀ r : ℚ × Matrix (Fin 2) (Fin 2) ℚ,
          d r ∈ Set.center (ℚ × Matrix (Fin 2) (Fin 2) ℚ) := by
  obtain ⟨hsp, I, d, hI_ne_bot, -, hcomm, x₀, hx₀⟩ :=
    exists_isCommutingOn_ideal_not_apply_mem_center_rat_prod_matrix
  have hcz : CharZero (ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
    ⟨fun m n hmn ↦ Nat.cast_injective (R := ℚ) (congrArg Prod.fst hmn)⟩
  have hchar0 : ringChar (ℚ × Matrix (Fin 2) (Fin 2) ℚ) = 0 := ringChar.eq_zero
  refine ⟨hsp, by rw [hchar0]; decide, fun x hx ↦ ?_, I, d, hI_ne_bot, ?_, fun hall ↦ hx₀ (hall x₀)⟩
  · refine Prod.ext ?_ (Matrix.ext fun i j ↦ ?_)
    · have h1 : (2 : ℚ) * x.1 = 0 := by
        simpa only [two_mul, two_nsmul, Prod.fst_add, Prod.fst_zero] using congrArg Prod.fst hx
      exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
    · have h2 : (2 : ℚ) * x.2 i j = 0 := by
        simpa only [two_mul, two_nsmul, Prod.snd_add, Prod.snd_zero, Matrix.add_apply,
          Matrix.zero_apply] using
          congrArg (fun z : ℚ × Matrix (Fin 2) (Fin 2) ℚ ↦ z.2 i j) hx
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · refine Ring.isCentralizingOn_iff.mpr fun x hx ↦ ?_
    rw [Ring.isCommutingOn_iff.mp hcomm x hx, Ring.lie_def, zero_mul, mul_zero, sub_self,
      Semigroup.mem_center_iff]
    intro r
    rw [mul_zero, zero_mul]

end SemiprimeCorollaries

/-! ### 3. Noncommutative prime-ring vanishing theorem and characteristic-3 benchmark -/

section PrimeCorollaries

/-- Non-unital prime-ring centralizing commutator vanishing theorem: on a noncommutative,
$2$-torsion-free, possibly non-unital prime associative ring $R$, any derivation $d : R \to R$ such
that $x \mapsto \lbrack d(x), x \rbrack$ is centralizing on $R$ vanishes identically. -/
theorem eq_zero_of_lie_isCentralizingOn_univ_nonUnital {R : Type*} [NonUnitalRing R]
    [IsPrimeRing R] (hnc : ∃ x y : R, x * y ≠ y * x)
    (hchar : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) (d : RingDerivation R)
    (h : Ring.IsCentralizingOn (fun x ↦ ⁅d x, x⁆) Set.univ) :
    d = 0 :=
  eq_zero_of_isCommutingOn_univ hnc d
    (isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn_univ d hchar h).1

/-- On a unital noncommutative prime associative ring $R$ with $\mathrm{ringChar}(R) \neq 2$
(in particular including $\mathrm{ringChar}(R) = 3$), any derivation $d : R \to R$ such that
$x \mapsto \lbrack d(x), x \rbrack$ is centralizing on $R$ vanishes identically. -/
theorem eq_zero_of_lie_isCentralizingOn_univ {R : Type*} [Ring R] [IsPrimeRing R]
    (hnc : ∃ x y : R, x * y ≠ y * x) (hchar : ringChar R ≠ 2) (d : RingDerivation R)
    (h : Ring.IsCentralizingOn (fun x ↦ ⁅d x, x⁆) Set.univ) :
    d = 0 :=
  eq_zero_of_lie_isCentralizingOn_univ_nonUnital hnc
    (IsPrimeRing.ringChar_ne_two_iff.mp hchar) d h

/-- Characteristic-$3$ benchmark on $M_2(\mathbb{Z} / 3\mathbb{Z})$: although
$\mathrm{ringChar}(M_2(\mathbb{Z} / 3\mathbb{Z})) = 3$, every derivation $d$ of the noncommutative
prime ring $M_2(\mathbb{Z} / 3\mathbb{Z})$ for which $x \mapsto \lbrack d(x), x \rbrack$ is
centralizing on `Set.univ` vanishes identically. -/
theorem eq_zero_of_lie_isCentralizingOn_matrix_zmod_three
    (d : RingDerivation (Matrix (Fin 2) (Fin 2) (ZMod 3)))
    (h : Ring.IsCentralizingOn (fun x ↦ ⁅d x, x⁆) Set.univ) :
    d = 0 := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hM : IsPrimeRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    matrix_isPrimeRing_iff.mpr inferInstance
  have hcp : CharP (Matrix (Fin 2) (Fin 2) (ZMod 3)) 3 :=
    ⟨fun n ↦ by
      refine ⟨fun hn ↦ ?_, fun hdvd ↦ ?_⟩
      · have h00 : (n : ZMod 3) = 0 := by
          simpa only [Matrix.natCast_apply, ↓reduceIte, Matrix.zero_apply] using
            congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) ↦ M 0 0) hn
        exact (CharP.cast_eq_zero_iff (ZMod 3) 3 n).mp h00
      · obtain ⟨k, rfl⟩ := hdvd
        rw [Nat.cast_mul, show ((3 : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 0 from by
          ext i j
          simp only [Matrix.natCast_apply, Matrix.zero_apply]
          split_ifs
          · exact CharP.cast_eq_zero (ZMod 3) 3
          · rfl, zero_mul]⟩
  have hchar3 : ringChar (Matrix (Fin 2) (Fin 2) (ZMod 3)) = 3 :=
    ringChar.eq (Matrix (Fin 2) (Fin 2) (ZMod 3)) 3
  have hnc : ∃ x y : Matrix (Fin 2) (Fin 2) (ZMod 3), x * y ≠ y * x := by
    refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun heq ↦ ?_⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) ↦ M 0 0) heq
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [h01] at h00
  exact eq_zero_of_lie_isCentralizingOn_univ hnc (by rw [hchar3]; decide) d h

end PrimeCorollaries

end Papers.arxiv_2502_17965
