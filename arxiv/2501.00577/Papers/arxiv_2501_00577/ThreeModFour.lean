module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natália Bátorová, Stevan Gajović,
   "Arithmetic-geometric mean sequences over finite fields $\mathbb{F}_q$, where
   $q\equiv5\pmod{8}$", arXiv:2501.00577, https://arxiv.org/abs/2501.00577v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Papers.arxiv_2501_00577.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Jellyfish AGM Digraphs and Sequences for $q \equiv 3 \pmod{4}$

This module formalizes Section 4 and the $q \equiv 3 \pmod{4}$ branching analysis from Section 6
of Natália Bátorová and Stevan Gajović, *Arithmetic-geometric mean sequences over finite fields
$\mathbb{F}_q$, where $q \equiv 5 \pmod{8}$* (`arXiv:2501.00577v2`), under standard Lean axioms.

When $q \equiv 3 \pmod{4}$, $-1$ is a quadratic non-residue in $\mathbb{F}_q$. Consequently, every
square in $\mathbb{F}_q^\times$ has a unique square root of prescribed quadratic character sign
$\varepsilon \in \{\pm 1\}$, every vertex of the AGM directed graph $\mathcal{J}_{\mathbb{F}_q}$
has a unique child defining an infinite arithmetic-geometric mean sequence, and every connected
component of $\mathcal{J}_{\mathbb{F}_q}$ has the "jellyfish" structure consisting of a single
oriented cycle together with a directed path of length $1$ from a leaf vertex into each cycle
vertex, and no other directed or undirected cycles.

## Main declarations

* `existsUnique_sq_eq_and_quadCharHom_eq`, `signedSqrt`, `signedSqrt_sq`,
  `quadCharHom_signedSqrt`, `eq_signedSqrt_of_sq_eq`: existence, uniqueness, and canonical square
  root $\sqrt[\varepsilon]{x} \in \mathbb{F}_q^\times$ of prescribed quadratic character sign
  $\varepsilon \in \{\pm 1\}$ when $q \equiv 3 \pmod{4}$.
* `xor_quadCharHom_mul_and_mul_neg`, `isAgmVertexPair_branch_iff_not_neg`: one-step branching
  dichotomy showing that among $(a_2, b_2)$ and $(a_2, -b_2)$ with $b_2^2 = a_1 b_1$, one and
  only one satisfies $\phi_q(a_2 \cdot (\pm b_2)) = 1$ and forms an AGM vertex.
* `agmNext3Mod4`, `agmDigraph_adj_iff_eq_agmNext3Mod4`, `agmSeq3Mod4`,
  `mul_sq_sub_sq_ne_zero_agmSeq3Mod4`, `nonempty_agmVertex_iff_seven_le_of_mod_four_eq_three`:
  the unique child map, infinite AGM sequence $AGM_{\mathbb{F}_q}(a, b)$, non-vanishing invariant
  $a_n b_n (a_n^2 - b_n^2) \neq 0$, and nonemptiness threshold $q \ge 7$.
* `card_agmVertex_of_mod_four_eq_three`: vertex count $|\mathcal{J}_{\mathbb{F}_q}| =
  (q - 1)(q - 3)/2$ for $q \equiv 3 \pmod{4}$.
* `agmCorePerm`, `mem_periodicPts_agmNext3Mod4_iff_hasParent`,
  `existsUnique_directedCycle_in_component`, `agmComponentEquivSigmaCycle`,
  `supp_component_eq_verts_union_swap`, `ncard_supp_component_eq_two_mul`,
  `existsUnique_tentacle_parent_of_mem_cycle`, `isCycle_walk_support_eq_verts`: full jellyfish
  structure of every connected component of $\mathcal{J}_{\mathbb{F}_q}$ (unique directed cycle,
  unique length-$1$ tentacle into every cycle vertex, and absence of any other directed or
  undirected cycles).
* `agmSeq3Mod4_f11_4_1`, `agmSeq3Mod4_f11_1_4`, `agmSeq3Mod4_f11_9_1`, `agmSeq3Mod4_f11_1_9`,
  `agmSeq3Mod4_f11_7_2`, `numAgmComponents_zmod_eleven`: worked examples over $\mathbb{F}_3$ and
  $\mathbb{F}_{11}$, verifying the $10$-cycle and both $5$-cycles and proving
  $d(\mathbb{F}_{11}) = 3$.

## Source correspondence

* Section 4 (`\label{chap3mod4}`, lines 339–407 of `main.tex`):
  - Lemma 4.1 (`\label{lemmaEpsilon}`, lines 344–349) -> `existsUnique_sq_eq_and_quadCharHom_eq`,
    `signedSqrt`, `signedSqrt_sq`, `quadCharHom_signedSqrt`, `eq_signedSqrt_of_sq_eq`
  - Definition 4.2 (`\label{defAGMFq}`, lines 351–356) & line 362 -> `agmNext3Mod4`,
    `quadCharHom_snd_agmNext3Mod4`, `agmDigraph_adj_iff_eq_agmNext3Mod4`, `agmSeq3Mod4`,
    `agmSeq3Mod4_zero`, `agmSeq3Mod4_succ`, `mul_sq_sub_sq_ne_zero_agmSeq3Mod4`,
    `nonempty_agmVertex_iff_seven_le_of_mod_four_eq_three`
  - Examples 4.3, 4.4, 4.5 & Figure 1 (lines 358–393) -> `card_agmVertex_zmod_three`,
    `numAgmComponents_zmod_three`, `card_zmod_eleven_mod_four`, `agmSeq3Mod4_f11_4_1`,
    `agmSeq3Mod4_f11_1_4`, `agmSeq3Mod4_f11_9_1`, `agmSeq3Mod4_f11_1_9`, `agmSeq3Mod4_f11_7_2`,
    `numAgmComponents_zmod_eleven`
  - Theorem 4.6 (`\label{theoremShape3mod4}`, lines 397–402) ->
    `card_agmVertex_of_mod_four_eq_three`, `existsUnique_directedCycle_in_component`,
    `agmComponentEquivSigmaCycle`, `numDirectedCycles_eq_card_components_of_ncard_two_mul`,
    `supp_component_eq_verts_union_swap`, `existsUnique_tentacle_parent_of_mem_cycle`,
    `isCycle_walk_eq_iterate_or_reverse`, `isCycle_walk_support_eq_verts`
* Section 6 (`\ref{sec-challenge}`, lines 606–613 of `main.tex`):
  - One-step branching diagram for $q \equiv 3 \pmod{4}$ -> `xor_quadCharHom_mul_and_mul_neg`,
    `isAgmVertexPair_branch_iff_not_neg`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00577

/-! ### Quadratic character properties for $q \equiv 3 \pmod{4}$ -/

/-- If `Fintype.card F % 4 = 3`, then `Fintype.card F` is odd. -/
theorem odd_card_of_mod_four_eq_three {F : Type*} [Fintype F]
    (hq : Fintype.card F % 4 = 3) : Odd (Fintype.card F) := by
  rw [Nat.odd_iff]
  omega

/-- In a finite field of cardinality `q ≡ 3 (mod 4)`, `-1` is not a square. -/
theorem not_isSquare_neg_one_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) : ¬IsSquare (-1 : F) := by
  rw [FiniteField.isSquare_neg_one_iff]
  exact fun h => h hq

/-- In a finite field of cardinality `q ≡ 3 (mod 4)`, `quadCharHom F (-1) = -1`. -/
@[simp] theorem quadCharHom_neg_one_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) : quadCharHom F (-1) = -1 := by
  rw [quadCharHom_eq_neg_one_iff, Units.val_neg, Units.val_one]
  exact not_isSquare_neg_one_of_mod_four_eq_three hq

/-- In a finite field of cardinality `q ≡ 3 (mod 4)`, negating a unit negates its quadratic
character. -/
theorem quadCharHom_neg_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (x : Fˣ) : quadCharHom F (-x) = -quadCharHom F x := by
  have hnx : (-x : Fˣ) = (-1 : Fˣ) * x := by simp
  rw [hnx, map_mul, quadCharHom_neg_one_of_mod_four_eq_three hq, neg_one_mul]

private theorem intUnits_dichotomy (ε : ℤˣ) : ε = 1 ∨ ε = -1 := by
  rcases Int.isUnit_eq_one_or ε.isUnit with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

private theorem intUnits_ne_neg_self (ε : ℤˣ) : ε ≠ -ε := by
  rcases intUnits_dichotomy ε with rfl | rfl <;> decide

/-! ### Signed square roots $\sqrt[\varepsilon]{x}$ for $q \equiv 3 \pmod{4}$ -/

/-- When `q ≡ 3 (mod 4)`, every quadratic residue `x : Fˣ` (`quadCharHom F x = 1`) has a unique
square root `y : Fˣ` of prescribed quadratic character sign `ε : ℤˣ`. -/
theorem existsUnique_sq_eq_and_quadCharHom_eq {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (ε : ℤˣ) (x : Fˣ) (hx : quadCharHom F x = 1) :
    ∃! y : Fˣ, y ^ 2 = x ∧ quadCharHom F y = ε := by
  have hsqF : IsSquare (x : F) := (quadCharHom_eq_one_iff x).mp hx
  obtain ⟨t, ht⟩ :=
    (isQuadraticResidue_iff_isSquare_units x).mp ((isQuadraticResidue_iff x).mpr hsqF)
  have ht_sq : t ^ 2 = x := by rw [sq, ← ht]
  have hex : ∃ y : Fˣ, y ^ 2 = x ∧ quadCharHom F y = ε := by
    by_cases hε : quadCharHom F t = ε
    · exact ⟨t, ht_sq, hε⟩
    · refine ⟨-t, by rw [neg_sq, ht_sq], ?_⟩
      rw [quadCharHom_neg_of_mod_four_eq_three hq]
      rcases quadCharHom_dichotomy t with ht1 | ht1 <;>
        rcases intUnits_dichotomy ε with rfl | rfl
      · exact absurd ht1 hε
      · rw [ht1]
      · rw [ht1]; decide
      · exact absurd ht1 hε
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, hy, fun z ⟨hz_sq, hz_char⟩ => ?_⟩
  have hval_sq : (z : F) ^ 2 = (y : F) ^ 2 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hz_sq, hy.1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hval_sq with hzy | hzy
  · exact Units.ext hzy
  · have hz_neg : z = -y := Units.ext hzy
    exfalso
    apply intUnits_ne_neg_self ε
    calc
      ε = quadCharHom F z := hz_char.symm
      _ = quadCharHom F (-y) := by rw [hz_neg]
      _ = -quadCharHom F y := quadCharHom_neg_of_mod_four_eq_three hq y
      _ = -ε := by rw [hy.2]

/-- The canonical square root $\sqrt[\varepsilon]{x} \in F^\times$ of a quadratic residue `x : Fˣ`
with prescribed quadratic character sign `ε : ℤˣ` when `Fintype.card F % 4 = 3`. -/
noncomputable def signedSqrt {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (ε : ℤˣ) (x : Fˣ) (hx : quadCharHom F x = 1) : Fˣ :=
  (existsUnique_sq_eq_and_quadCharHom_eq hq ε x hx).choose

@[simp, grind =] theorem signedSqrt_sq {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (ε : ℤˣ) (x : Fˣ) (hx : quadCharHom F x = 1) :
    signedSqrt hq ε x hx ^ 2 = x :=
  (existsUnique_sq_eq_and_quadCharHom_eq hq ε x hx).choose_spec.1.1

@[simp] theorem coe_signedSqrt_sq {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (ε : ℤˣ) (x : Fˣ) (hx : quadCharHom F x = 1) :
    (signedSqrt hq ε x hx : F) ^ 2 = (x : F) := by
  rw [← Units.val_pow_eq_pow_val, signedSqrt_sq]

@[simp, grind =] theorem quadCharHom_signedSqrt {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (ε : ℤˣ) (x : Fˣ) (hx : quadCharHom F x = 1) :
    quadCharHom F (signedSqrt hq ε x hx) = ε :=
  (existsUnique_sq_eq_and_quadCharHom_eq hq ε x hx).choose_spec.1.2

/-- Uniqueness characterization of `signedSqrt`: any unit `y` with `y ^ 2 = x` and
`quadCharHom F y = ε` equals `signedSqrt hq ε x hx`. -/
theorem eq_signedSqrt_of_sq_eq {F : Type*} [Field F] [Fintype F]
    {hq : Fintype.card F % 4 = 3} {ε : ℤˣ} {x y : Fˣ} {hx : quadCharHom F x = 1}
    (hy_sq : y ^ 2 = x) (hy_char : quadCharHom F y = ε) :
    y = signedSqrt hq ε x hx :=
  (existsUnique_sq_eq_and_quadCharHom_eq hq ε x hx).choose_spec.2 y ⟨hy_sq, hy_char⟩

/-- Negating the sign parameter `ε` negates `signedSqrt`. -/
theorem signedSqrt_neg_sign {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (ε : ℤˣ) (x : Fˣ) (hx : quadCharHom F x = 1) :
    signedSqrt hq (-ε) x hx = -signedSqrt hq ε x hx := by
  symm
  refine eq_signedSqrt_of_sq_eq (by rw [neg_sq, signedSqrt_sq]) ?_
  rw [quadCharHom_neg_of_mod_four_eq_three hq, quadCharHom_signedSqrt]

/-! ### One-step AGM branching and infinite AGM sequences for $q \equiv 3 \pmod{4}$ -/

/-- In a finite field of odd cardinality, the arithmetic mean `(v.fst + v.snd) / 2` of an AGM
vertex `v` is nonzero. -/
theorem arithmeticMean_ne_zero {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (v : AgmVertex F) : (v.fst + v.snd) / 2 ≠ 0 :=
  div_ne_zero (add_eq_zero_iff_eq_neg.not.mpr v.fst_ne_neg_snd) (two_ne_zero_of_odd_card hq)

/-- One-step branching dichotomy for units when `q ≡ 3 (mod 4)`: for any `a₂ b₂ : Fˣ`, one and
only one of `a₂ * b₂` and `a₂ * (-b₂)` has quadratic character `1`. -/
theorem xor_quadCharHom_mul_and_mul_neg {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (a₂ b₂ : Fˣ) :
    Xor (quadCharHom F (a₂ * b₂) = 1) (quadCharHom F (a₂ * -b₂) = 1) := by
  have hneg : quadCharHom F (a₂ * -b₂) = -quadCharHom F (a₂ * b₂) := by
    rw [mul_neg, quadCharHom_neg_of_mod_four_eq_three hq]
  rw [hneg]
  rcases quadCharHom_dichotomy (a₂ * b₂) with h | h <;> rw [h] <;> decide

/-- One-step AGM vertex branching for `q ≡ 3 (mod 4)`: for any AGM vertex `v` and any square root
`b₂` of `v.fst * v.snd`, one and only one of `((v.fst + v.snd) / 2, b₂)` and
`((v.fst + v.snd) / 2, -b₂)` is a valid AGM vertex pair. -/
theorem isAgmVertexPair_branch_iff_not_neg {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) {b₂ : F} (hb₂ : b₂ ^ 2 = v.fst * v.snd) :
    IsAgmVertexPair ((v.fst + v.snd) / 2, b₂) ↔
      ¬IsAgmVertexPair ((v.fst + v.snd) / 2, -b₂) := by
  have hodd : Odd (Fintype.card F) := odd_card_of_mod_four_eq_three hq
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  have ha₂ : (v.fst + v.snd) / 2 ≠ 0 := arithmeticMean_ne_zero hodd v
  have hb₂_ne : b₂ ≠ 0 := fun h0 => v.mul_ne_zero' (by linear_combination -hb₂ + b₂ * h0)
  have hdiff_ne : ((v.fst + v.snd) / 2) ^ 2 - b₂ ^ 2 ≠ 0 := by
    have hid : ((v.fst + v.snd) / 2) ^ 2 - b₂ ^ 2 = ((v.fst - v.snd) / 2) ^ 2 := by
      rw [hb₂]; field_simp [h2]; ring
    rw [hid]
    exact pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr v.fst_ne_snd) h2)
  have hne_pos : (v.fst + v.snd) / 2 ≠ b₂ := fun h => hdiff_ne (by rw [h, sub_self])
  have hne_neg : (v.fst + v.snd) / 2 ≠ -b₂ := fun h => hdiff_ne (by rw [h, neg_sq, sub_self])
  let ua : Fˣ := Units.mk0 ((v.fst + v.snd) / 2) ha₂
  let ub : Fˣ := Units.mk0 b₂ hb₂_ne
  have hp1 : IsAgmVertexPair ((v.fst + v.snd) / 2, b₂) ↔ quadCharHom F (ua * ub) = 1 := by
    rw [isAgmVertexPair_iff, quadCharHom_eq_one_iff (ua * ub)]
    exact ⟨fun h => h.2.2.1, fun h => ⟨ha₂, hb₂_ne, h, hne_pos, hne_neg⟩⟩
  have hp2 : IsAgmVertexPair ((v.fst + v.snd) / 2, -b₂) ↔ quadCharHom F (ua * -ub) = 1 := by
    rw [isAgmVertexPair_iff, quadCharHom_eq_one_iff (ua * -ub)]
    exact ⟨fun h => h.2.2.1,
      fun h => ⟨ha₂, neg_ne_zero.mpr hb₂_ne, h, hne_neg, by rwa [neg_neg]⟩⟩
  rw [hp1, hp2, mul_neg, quadCharHom_neg_of_mod_four_eq_three hq]
  rcases quadCharHom_dichotomy (ua * ub) with h | h <;> rw [h] <;> decide

/-- The unique AGM successor `(a', b')` of `v = (a, b)` when `q ≡ 3 (mod 4)`, defined by
`a' = (a + b) / 2`, `ε = φ_q(a')`, and `b' = signedSqrt hq ε (a * b)`. -/
noncomputable def agmNext3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) : AgmVertex F :=
  let hodd := odd_card_of_mod_four_eq_three hq
  let ha' := arithmeticMean_ne_zero hodd v
  let ua : Fˣ := Units.mk0 ((v.fst + v.snd) / 2) ha'
  let uprod : Fˣ := Units.mk0 (v.fst * v.snd) v.mul_ne_zero'
  let hprod : quadCharHom F uprod = 1 := (quadCharHom_eq_one_iff uprod).mpr v.isSquare_mul
  let ub : Fˣ := signedSqrt hq (quadCharHom F ua) uprod hprod
  AgmVertex.mk' ((v.fst + v.snd) / 2) (ub : F) ha' ub.ne_zero
    (by
      have hchar : quadCharHom F (ua * ub) = 1 := by
        rw [map_mul, quadCharHom_signedSqrt, ← sq, quadCharHom_sq]
      exact (quadCharHom_eq_one_iff (ua * ub)).mp hchar)
    (by
      intro heq
      have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
      have hub_sq : (ub : F) ^ 2 = v.fst * v.snd := coe_signedSqrt_sq hq _ uprod hprod
      have hdiff : ((v.fst - v.snd) / 2) ^ 2 = 0 := by
        calc
          ((v.fst - v.snd) / 2) ^ 2 = ((v.fst + v.snd) / 2) ^ 2 - v.fst * v.snd := by
            field_simp [h2]; ring
          _ = ((v.fst + v.snd) / 2) ^ 2 - (ub : F) ^ 2 := by rw [hub_sq]
          _ = 0 := by rw [heq, sub_self]
      exact div_ne_zero (sub_ne_zero.mpr v.fst_ne_snd) h2 (sq_eq_zero_iff.mp hdiff))
    (by
      intro heq
      have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
      have hub_sq : (ub : F) ^ 2 = v.fst * v.snd := coe_signedSqrt_sq hq _ uprod hprod
      have hdiff : ((v.fst - v.snd) / 2) ^ 2 = 0 := by
        calc
          ((v.fst - v.snd) / 2) ^ 2 = ((v.fst + v.snd) / 2) ^ 2 - v.fst * v.snd := by
            field_simp [h2]; ring
          _ = ((v.fst + v.snd) / 2) ^ 2 - (ub : F) ^ 2 := by rw [hub_sq]
          _ = 0 := by rw [heq, neg_sq, sub_self]
      exact div_ne_zero (sub_ne_zero.mpr v.fst_ne_snd) h2 (sq_eq_zero_iff.mp hdiff))

@[simp, grind =] theorem fst_agmNext3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    (agmNext3Mod4 hq v).fst = (v.fst + v.snd) / 2 := by rfl

@[simp, grind =] theorem snd_agmNext3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    (agmNext3Mod4 hq v).snd =
      (signedSqrt hq
        (quadCharHom F (Units.mk0 ((v.fst + v.snd) / 2)
          (arithmeticMean_ne_zero (odd_card_of_mod_four_eq_three hq) v)))
        (Units.mk0 (v.fst * v.snd) v.mul_ne_zero')
        ((quadCharHom_eq_one_iff _).mpr v.isSquare_mul) : F) := by rfl

/-- The square of the second coordinate of `agmNext3Mod4 hq v` equals `v.fst * v.snd`. -/
theorem snd_agmNext3Mod4_sq {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    (agmNext3Mod4 hq v).snd ^ 2 = v.fst * v.snd := by
  rw [snd_agmNext3Mod4, coe_signedSqrt_sq, Units.val_mk0]

/-- The geometric mean coordinate of `agmNext3Mod4 hq v` has the same quadratic character sign as
its arithmetic mean coordinate. -/
theorem quadCharHom_snd_agmNext3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    quadCharHom F (Units.mk0 (agmNext3Mod4 hq v).snd (agmNext3Mod4 hq v).snd_ne_zero) =
      quadCharHom F (Units.mk0 (agmNext3Mod4 hq v).fst (agmNext3Mod4 hq v).fst_ne_zero) := by
  have hsnd : Units.mk0 (agmNext3Mod4 hq v).snd (agmNext3Mod4 hq v).snd_ne_zero =
      signedSqrt hq
        (quadCharHom F (Units.mk0 ((v.fst + v.snd) / 2)
          (arithmeticMean_ne_zero (odd_card_of_mod_four_eq_three hq) v)))
        (Units.mk0 (v.fst * v.snd) v.mul_ne_zero')
        ((quadCharHom_eq_one_iff _).mpr v.isSquare_mul) :=
    Units.ext (snd_agmNext3Mod4 hq v)
  have hfst : Units.mk0 (agmNext3Mod4 hq v).fst (agmNext3Mod4 hq v).fst_ne_zero =
      Units.mk0 ((v.fst + v.snd) / 2)
        (arithmeticMean_ne_zero (odd_card_of_mod_four_eq_three hq) v) :=
    Units.ext (fst_agmNext3Mod4 hq v)
  rw [hsnd, hfst, quadCharHom_signedSqrt]

/-- Every AGM vertex `v` has a directed edge to `agmNext3Mod4 hq v`. -/
theorem agmDigraph_adj_agmNext3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    (agmDigraph F).Adj v (agmNext3Mod4 hq v) := by
  rw [agmDigraph_adj]
  exact ⟨fst_agmNext3Mod4 hq v, snd_agmNext3Mod4_sq hq v⟩

/-- When `q ≡ 3 (mod 4)`, `agmNext3Mod4 hq u` is the unique child of `u` in `agmDigraph F`. -/
theorem agmDigraph_adj_iff_eq_agmNext3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (u v : AgmVertex F) :
    (agmDigraph F).Adj u v ↔ v = agmNext3Mod4 hq u := by
  refine ⟨?_, fun h => h ▸ agmDigraph_adj_agmNext3Mod4 hq u⟩
  rw [agmDigraph_adj]
  rintro ⟨hfst, hsnd⟩
  apply AgmVertex.ext
  · exact hfst
  · let ua : Fˣ := Units.mk0 ((u.fst + u.snd) / 2)
      (arithmeticMean_ne_zero (odd_card_of_mod_four_eq_three hq) u)
    let uv1 : Fˣ := Units.mk0 v.fst v.fst_ne_zero
    let uv2 : Fˣ := Units.mk0 v.snd v.snd_ne_zero
    have huv1 : uv1 = ua := Units.ext hfst
    have hmul1 : quadCharHom F (uv1 * uv2) = 1 :=
      (quadCharHom_eq_one_iff (uv1 * uv2)).mpr v.isSquare_mul
    have hchar : quadCharHom F uv2 = quadCharHom F ua := by
      calc
        quadCharHom F uv2 = quadCharHom F ua ^ 2 * quadCharHom F uv2 := by
          rw [quadCharHom_sq, one_mul]
        _ = quadCharHom F ua * (quadCharHom F uv1 * quadCharHom F uv2) := by
          rw [huv1, sq, mul_assoc]
        _ = quadCharHom F ua := by rw [← map_mul, hmul1, mul_one]
    let uprod : Fˣ := Units.mk0 (u.fst * u.snd) u.mul_ne_zero'
    have hsq_units : uv2 ^ 2 = uprod := Units.ext (by simp [uv2, uprod, hsnd])
    have heq_unit : uv2 = signedSqrt hq (quadCharHom F ua) uprod
        ((quadCharHom_eq_one_iff uprod).mpr u.isSquare_mul) :=
      eq_signedSqrt_of_sq_eq hsq_units hchar
    rw [snd_agmNext3Mod4]
    exact congrArg Units.val heq_unit

/-- Every AGM vertex has a child when `q ≡ 3 (mod 4)`. -/
theorem hasChild_agmDigraph_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) : HasChild (agmDigraph F) v :=
  hasChild_iff (agmDigraph F) v |>.mpr ⟨agmNext3Mod4 hq v, agmDigraph_adj_agmNext3Mod4 hq v⟩

/-- The `Finset` of children of `v` in `agmDigraph F` is `{agmNext3Mod4 hq v}`. -/
theorem childrenFinset_eq_singleton_agmNext3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    childrenFinset F v = {agmNext3Mod4 hq v} := by
  ext w
  rw [mem_childrenFinset, agmDigraph_adj_iff_eq_agmNext3Mod4, Finset.mem_singleton]

/-- Every AGM vertex has out-degree `1` (`(childrenFinset F v).card = 1`) when `q ≡ 3 (mod 4)`. -/
theorem card_childrenFinset_eq_one_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) : (childrenFinset F v).card = 1 := by
  rw [childrenFinset_eq_singleton_agmNext3Mod4 hq, Finset.card_singleton]

@[simp] theorem agmNext3Mod4_swap {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    agmNext3Mod4 hq v.swap = agmNext3Mod4 hq v :=
  ((agmDigraph_adj_iff_eq_agmNext3Mod4 hq v.swap _).mp
    ((agmDigraph_adj_swap_left v _).mpr (agmDigraph_adj_agmNext3Mod4 hq v))).symm

/-- Two AGM vertices have the same child under `agmNext3Mod4` if and only if they are equal or
coordinate swaps of one another. -/
theorem agmNext3Mod4_eq_iff {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (u v : AgmVertex F) :
    agmNext3Mod4 hq u = agmNext3Mod4 hq v ↔ u = v ∨ u = v.swap := by
  refine ⟨fun h => eq_or_eq_swap_of_agmDigraph_adj (odd_card_of_mod_four_eq_three hq)
    (agmDigraph_adj_agmNext3Mod4 hq u) (h ▸ agmDigraph_adj_agmNext3Mod4 hq v), ?_⟩
  rintro (rfl | rfl)
  · rfl
  · exact agmNext3Mod4_swap hq v

@[simp] theorem agmScaleAut_agmNext3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (α : Fˣ) (v : AgmVertex F) :
    agmScaleAut α (agmNext3Mod4 hq v) = agmNext3Mod4 hq (agmScaleAut α v) :=
  (agmDigraph_adj_iff_eq_agmNext3Mod4 hq (agmScaleAut α v) _).mp
    ((agmScaleAut α).map_rel_iff.mpr (agmDigraph_adj_agmNext3Mod4 hq v))

/-- The infinite arithmetic-geometric mean sequence $AGM_{\mathbb{F}_q}(a, b)$ over a finite field
of cardinality `q ≡ 3 (mod 4)`, defined by iterating `agmNext3Mod4`. -/
noncomputable def agmSeq3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) (n : ℕ) : AgmVertex F :=
  (agmNext3Mod4 hq)^[n] v

theorem agmSeq3Mod4_def {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) (n : ℕ) :
    agmSeq3Mod4 hq v n = (agmNext3Mod4 hq)^[n] v := by rfl

@[simp, grind =] theorem agmSeq3Mod4_zero {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) : agmSeq3Mod4 hq v 0 = v := by rfl

@[simp, grind =] theorem agmSeq3Mod4_succ {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) (n : ℕ) :
    agmSeq3Mod4 hq v (n + 1) = agmNext3Mod4 hq (agmSeq3Mod4 hq v n) := by
  rw [agmSeq3Mod4_def, agmSeq3Mod4_def, Function.iterate_succ_apply']

theorem agmDigraph_adj_agmSeq3Mod4_succ {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) (n : ℕ) :
    (agmDigraph F).Adj (agmSeq3Mod4 hq v n) (agmSeq3Mod4 hq v (n + 1)) := by
  rw [agmSeq3Mod4_succ]
  exact agmDigraph_adj_agmNext3Mod4 hq _

@[simp] theorem agmScaleAut_agmSeq3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (α : Fˣ) (v : AgmVertex F) (n : ℕ) :
    agmScaleAut α (agmSeq3Mod4 hq v n) = agmSeq3Mod4 hq (agmScaleAut α v) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [agmSeq3Mod4_succ, agmSeq3Mod4_succ, ← ih, agmScaleAut_agmNext3Mod4]

/-- Every term `(a_n, b_n)` of `agmSeq3Mod4` satisfies `a_n * b_n * (a_n ^ 2 - b_n ^ 2) ≠ 0`. -/
theorem mul_sq_sub_sq_ne_zero_agmSeq3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) (n : ℕ) :
    (agmSeq3Mod4 hq v n).fst * (agmSeq3Mod4 hq v n).snd *
      ((agmSeq3Mod4 hq v n).fst ^ 2 - (agmSeq3Mod4 hq v n).snd ^ 2) ≠ 0 :=
  mul_ne_zero (agmSeq3Mod4 hq v n).mul_ne_zero' (agmSeq3Mod4 hq v n).sq_fst_ne_sq_snd

/-- For `q ≡ 3 (mod 4)`, `AgmVertex F` is nonempty if and only if `7 ≤ Fintype.card F`. -/
theorem nonempty_agmVertex_iff_seven_le_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) : Nonempty (AgmVertex F) ↔ 7 ≤ Fintype.card F := by
  rw [nonempty_agmVertex_iff (odd_card_of_mod_four_eq_three hq)]
  omega

/-! ### Vertex count and jellyfish component structure for $q \equiv 3 \pmod{4}$ -/

/-- When `q ≡ 3 (mod 4)`, the AGM directed graph has `(q - 1) * (q - 3) / 2` vertices. -/
theorem card_agmVertex_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) :
    Fintype.card (AgmVertex F) = (Fintype.card F - 1) * (Fintype.card F - 3) / 2 := by
  classical
  let S1 : Finset Fˣ := Finset.univ.filter fun r => quadCharHom F r = 1
  have hmap : S1.map (Equiv.neg Fˣ).toEmbedding = S1ᶜ := by
    ext r
    simp only [S1, Finset.mem_map_equiv, Equiv.neg_symm, Equiv.neg_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_compl, quadCharHom_neg_of_mod_four_eq_three hq]
    rcases quadCharHom_dichotomy r with h | h <;> rw [h] <;> decide
  have hcard_compl : S1ᶜ.card = S1.card := by rw [← hmap, Finset.card_map]
  have htwo_S1 : 2 * S1.card = Fintype.card F - 1 := by
    have hsum := Finset.card_add_card_compl S1
    rw [hcard_compl, Fintype.card_units] at hsum
    omega
  have h1_mem : (1 : Fˣ) ∈ S1 := by simp [S1]
  let S1' : Finset Fˣ := S1.erase 1
  have hcard_S1' : S1'.card = S1.card - 1 := Finset.card_erase_of_mem h1_mem
  let e : AgmVertex F ≃ Fˣ × {r : Fˣ // r ∈ S1'} :=
    { toFun := fun v =>
        let ua : Fˣ := Units.mk0 v.fst v.fst_ne_zero
        let ub : Fˣ := Units.mk0 v.snd v.snd_ne_zero
        (ua, ⟨ua⁻¹ * ub, by
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro h1
            exact v.fst_ne_snd (congrArg Units.val (inv_mul_eq_one.mp h1))
          · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
            have hmul : ua * ub = ua ^ 2 * (ua⁻¹ * ub) := by
              rw [sq, mul_assoc, mul_inv_cancel_left]
            have hq1 : quadCharHom F (ua * ub) = 1 :=
              (quadCharHom_eq_one_iff (ua * ub)).mpr v.isSquare_mul
            rw [hmul, map_mul, quadCharHom_apply_sq, one_mul] at hq1
            exact hq1⟩)
      invFun := fun p =>
        let ua := p.1
        let r := p.2.1
        have hr_ne1 : r ≠ 1 := (Finset.mem_erase.mp p.2.2).1
        have hr_sq : quadCharHom F r = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp p.2.2).2).2
        AgmVertex.mk' (ua : F) ((ua * r : Fˣ) : F) ua.ne_zero (ua * r).ne_zero
          (by
            have hmul : ((ua * (ua * r) : Fˣ) : F) = (ua : F) * ((ua * r : Fˣ) : F) := rfl
            rw [← hmul, ← quadCharHom_eq_one_iff]
            have hgrp : ua * (ua * r) = ua ^ 2 * r := by rw [← mul_assoc, ← sq]
            rw [hgrp, map_mul, quadCharHom_apply_sq, one_mul]
            exact hr_sq)
          (by
            intro heq
            rw [Units.val_mul] at heq
            have hr1 : (r : F) = 1 :=
              mul_left_cancel₀ ua.ne_zero (by rw [mul_one]; exact heq.symm)
            exact hr_ne1 (Units.ext hr1))
          (by
            intro heq
            rw [Units.val_mul] at heq
            have hr_val : (r : F) = -1 :=
              mul_left_cancel₀ ua.ne_zero (by linear_combination heq)
            have hr_neg1 : r = -1 := Units.ext (by simpa using hr_val)
            rw [hr_neg1, quadCharHom_neg_one_of_mod_four_eq_three hq] at hr_sq
            exact absurd hr_sq (by decide))
      left_inv := fun v => by
        apply AgmVertex.ext
        · exact AgmVertex.fst_mk' _ _ _ _ _ _ _
        · rw [AgmVertex.snd_mk', Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
            Units.val_mk0, Units.val_mk0, mul_inv_cancel_left₀ v.fst_ne_zero]
      right_inv := fun ⟨ua, r, hr⟩ => by
        refine Prod.ext (Units.ext rfl) (Subtype.ext (Units.ext ?_))
        rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0,
          AgmVertex.fst_mk', AgmVertex.snd_mk', Units.val_mul, inv_mul_cancel_left₀ ua.ne_zero] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_units, hcard_S1']
  set k := Fintype.card F / 4
  have hq_eq : Fintype.card F = 4 * k + 3 := by omega
  have hS1_eq : S1.card = 2 * k + 1 := by omega
  rw [hq_eq, hS1_eq]
  have hnum : (4 * k + 3 - 1) * (4 * k + 3 - 3) = (4 * k + 3 - 1) * (2 * k) * 2 := by
    have h1 : 4 * k + 3 - 1 = 4 * k + 2 := by omega
    have h2 : 4 * k + 3 - 3 = 4 * k := by omega
    rw [h1, h2]
    ring
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub, hnum, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- For `q ≡ 3 (mod 4)`, a vertex `v` in `agmDigraph F` has a parent if and only if it lies in the
range of `agmNext3Mod4 hq`. -/
theorem hasParent_agmDigraph_iff_mem_range_agmNext3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    HasParent (agmDigraph F) v ↔ v ∈ Set.range (agmNext3Mod4 hq) := by
  rw [hasParent_iff, Set.mem_range]
  refine exists_congr fun u => ?_
  rw [agmDigraph_adj_iff_eq_agmNext3Mod4 hq, eq_comm]

theorem hasParent_agmNext3Mod4 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    HasParent (agmDigraph F) (agmNext3Mod4 hq v) :=
  (hasParent_agmDigraph_iff_mem_range_agmNext3Mod4 hq _).mpr ⟨v, rfl⟩

/-- When `q ≡ 3 (mod 4)`, coordinate swap toggles `HasParent (agmDigraph F)`: for every AGM vertex
`v`, one and only one of `v` and `v.swap` has parents. -/
theorem hasParent_swap_iff_not_hasParent {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    HasParent (agmDigraph F) v.swap ↔ ¬HasParent (agmDigraph F) v := by
  have hodd := odd_card_of_mod_four_eq_three hq
  rw [hasParent_agmDigraph_iff_quadCharHom hodd, hasParent_agmDigraph_iff_quadCharHom hodd]
  let u : Fˣ := Units.mk0 (v.fst ^ 2 - v.snd ^ 2) v.sq_fst_ne_sq_snd
  have hswap_u : Units.mk0 (v.swap.fst ^ 2 - v.swap.snd ^ 2) v.swap.sq_fst_ne_sq_snd = -u := by
    apply Units.ext
    change v.snd ^ 2 - v.fst ^ 2 = -(v.fst ^ 2 - v.snd ^ 2)
    ring
  rw [hswap_u, quadCharHom_neg_of_mod_four_eq_three hq]
  rcases quadCharHom_dichotomy u with h | h <;> rw [h] <;> decide

/-- Restriction of `agmNext3Mod4 hq` to `{v : AgmVertex F // HasParent (agmDigraph F) v}` is a
bijection (`Equiv.Perm`). -/
noncomputable def agmCorePerm {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) :
    Equiv.Perm {v : AgmVertex F // HasParent (agmDigraph F) v} :=
  Equiv.ofBijective
    (fun x => ⟨agmNext3Mod4 hq x.1, hasParent_agmNext3Mod4 hq x.1⟩)
    (by
      rw [← Finite.injective_iff_bijective]
      rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
      apply Subtype.ext
      rcases (agmNext3Mod4_eq_iff hq u v).mp (congrArg Subtype.val heq) with rfl | rfl
      · rfl
      · exact absurd hv ((hasParent_swap_iff_not_hasParent hq v).mp hu))

@[simp] theorem coe_agmCorePerm_apply {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (x : {v : AgmVertex F // HasParent (agmDigraph F) v}) :
    (agmCorePerm hq x : AgmVertex F) = agmNext3Mod4 hq x.1 := by rfl

/-- When `q ≡ 3 (mod 4)`, an AGM vertex is periodic under `agmNext3Mod4 hq` if and only if it has
a parent in `agmDigraph F`. -/
theorem mem_periodicPts_agmNext3Mod4_iff_hasParent {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    v ∈ Function.periodicPts (agmNext3Mod4 hq) ↔ HasParent (agmDigraph F) v := by
  refine ⟨fun hper => (hasParent_agmDigraph_iff_mem_range_agmNext3Mod4 hq v).mpr
    (Function.periodicPts_subset_range hper), fun hv => ?_⟩
  have hper_core : (⟨v, hv⟩ : {w : AgmVertex F // HasParent (agmDigraph F) w}) ∈
      Function.periodicPts (agmCorePerm hq) :=
    (agmCorePerm hq).injective.mem_periodicPts ⟨v, hv⟩
  have hsemi : Function.Semiconj Subtype.val (agmCorePerm hq) (agmNext3Mod4 hq) :=
    fun x => coe_agmCorePerm_apply hq x
  exact hsemi.mapsTo_periodicPts hper_core

private theorem rootedCycle_toFun_natCast {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {n : ℕ} (c : RootedDirectedCycle (agmDigraph F) n) (k : ℕ) :
    c.toFun (k : ZMod n) = (agmNext3Mod4 hq)^[k] (c.toFun 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add_one, Function.iterate_succ_apply', ← ih]
    exact (agmDigraph_adj_iff_eq_agmNext3Mod4 hq _ _).mp (c.adj_succ (k : ZMod n))

private theorem rootedCycle_length_eq_minimalPeriod {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {n : ℕ} (c : RootedDirectedCycle (agmDigraph F) n) :
    n = Function.minimalPeriod (agmNext3Mod4 hq) (c.toFun 0) := by
  have hn : 0 < n := c.pos
  have : NeZero n := ⟨hn.ne'⟩
  have hper : Function.IsPeriodicPt (agmNext3Mod4 hq) n (c.toFun 0) := by
    change (agmNext3Mod4 hq)^[n] (c.toFun 0) = c.toFun 0
    rw [← rootedCycle_toFun_natCast hq c n, ZMod.natCast_self]
  apply le_antisymm
  · by_contra! hlt
    have hm_pos : 0 < Function.minimalPeriod (agmNext3Mod4 hq) (c.toFun 0) :=
      hper.minimalPeriod_pos hn
    set m := Function.minimalPeriod (agmNext3Mod4 hq) (c.toFun 0)
    have hcm : c.toFun (m : ZMod n) = c.toFun 0 := by
      rw [rootedCycle_toFun_natCast hq c m, Function.iterate_minimalPeriod]
    have hm0 : (m : ZMod n) = 0 := c.injective hcm
    have hm_val := congrArg ZMod.val hm0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hm_val
    omega
  · exact hper.minimalPeriod_le hn

/-- Canonical rooted oriented cycle generated by any vertex `v` with
`HasParent (agmDigraph F) v`. -/
noncomputable def rootedCycleOfHasParent {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) (hv : HasParent (agmDigraph F) v) :
    RootedDirectedCycle (agmDigraph F) (Function.minimalPeriod (agmNext3Mod4 hq) v) :=
  let m := Function.minimalPeriod (agmNext3Mod4 hq) v
  have hper : v ∈ Function.periodicPts (agmNext3Mod4 hq) :=
    (mem_periodicPts_agmNext3Mod4_iff_hasParent hq v).mpr hv
  have hn : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  let _ : NeZero m := ⟨hn.ne'⟩
  { pos := hn
    toFun := fun i => (agmNext3Mod4 hq)^[i.val] v
    injective := fun i j hij => ZMod.val_injective _
      ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.val_lt j.val_lt).mp hij)
    adj_succ := fun i => by
      rw [agmDigraph_adj_iff_eq_agmNext3Mod4 hq,
        ← Function.iterate_succ_apply' (agmNext3Mod4 hq) i.val v]
      have hval : (i + 1).val = (i.val + 1) % m :=
        calc
          (i + 1).val = (((i.val : ZMod m) + 1 : ZMod m)).val := by rw [ZMod.natCast_zmod_val]
          _ = (((i.val + 1 : ℕ) : ZMod m)).val := by rw [Nat.cast_add_one]
          _ = (i.val + 1) % m := ZMod.val_natCast (n := m) (i.val + 1)
      rw [hval, Function.iterate_mod_minimalPeriod_eq] }

/-- Canonical unrooted oriented cycle containing a vertex `v` with `HasParent (agmDigraph F) v`. -/
noncomputable def cycleOfHasParent {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) (hv : HasParent (agmDigraph F) v) :
    DirectedCycle (agmDigraph F) (Function.minimalPeriod (agmNext3Mod4 hq) v) :=
  DirectedCycle.mk (rootedCycleOfHasParent hq v hv)

theorem mem_cycleOfHasParent_self {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) (hv : HasParent (agmDigraph F) v) :
    v ∈ cycleOfHasParent hq v hv := by
  refine DirectedCycle.mem_mk_iff.mpr ⟨0, ?_⟩
  change (agmNext3Mod4 hq)^[(0 : ZMod _).val] v = v
  simp

/-- Any two oriented cycles in `agmDigraph F` that share a vertex have the same length and are
equal. -/
theorem directedCycle_eq_of_mem_of_mem {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {n₁ n₂ : ℕ}
    {C₁ : DirectedCycle (agmDigraph F) n₁} {C₂ : DirectedCycle (agmDigraph F) n₂}
    {v : AgmVertex F} (h₁ : v ∈ C₁) (h₂ : v ∈ C₂) :
    (⟨n₁, C₁⟩ : Σ n : ℕ, DirectedCycle (agmDigraph F) n) = ⟨n₂, C₂⟩ := by
  obtain ⟨c₁, rfl, hc₁0⟩ := DirectedCycle.exists_rep_at h₁
  obtain ⟨c₂, rfl, hc₂0⟩ := DirectedCycle.exists_rep_at h₂
  have hn₁ : n₁ = Function.minimalPeriod (agmNext3Mod4 hq) v := by
    rw [← hc₁0]; exact rootedCycle_length_eq_minimalPeriod hq c₁
  have hn₂ : n₂ = Function.minimalPeriod (agmNext3Mod4 hq) v := by
    rw [← hc₂0]; exact rootedCycle_length_eq_minimalPeriod hq c₂
  have hn : n₁ = n₂ := hn₁.trans hn₂.symm
  subst hn
  congr 1
  have : NeZero n₁ := ⟨c₁.pos.ne'⟩
  have hc_eq : c₁ = c₂ := RootedDirectedCycle.ext fun i => by
    rw [← ZMod.natCast_zmod_val i, rootedCycle_toFun_natCast hq c₁,
      rootedCycle_toFun_natCast hq c₂, hc₁0, hc₂0]
  rw [hc_eq]

/-- An AGM vertex has a parent in `agmDigraph F` if and only if it belongs to some oriented
cycle. -/
theorem hasParent_iff_exists_directedCycle {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (v : AgmVertex F) :
    HasParent (agmDigraph F) v ↔ ∃ (n : ℕ) (C : DirectedCycle (agmDigraph F) n), v ∈ C := by
  refine ⟨fun hv => ⟨_, cycleOfHasParent hq v hv, mem_cycleOfHasParent_self hq v hv⟩, ?_⟩
  rintro ⟨n, C, hv⟩
  obtain ⟨u, -, huv⟩ := DirectedCycle.exists_mem_adj_left hv
  exact (hasParent_iff (agmDigraph F) v).mpr ⟨u, huv⟩

private theorem agmNext3Mod4_mem_directedCycle {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {n : ℕ} {C : DirectedCycle (agmDigraph F) n}
    {v : AgmVertex F} (hv : v ∈ C) : agmNext3Mod4 hq v ∈ C := by
  obtain ⟨w, hwC, hvw⟩ := DirectedCycle.exists_mem_adj_right hv
  rwa [(agmDigraph_adj_iff_eq_agmNext3Mod4 hq v w).mp hvw] at hwC

/-- For any oriented cycle `C` in `agmDigraph F`, `C.verts` and `AgmVertex.swap '' C.verts` are
disjoint. -/
theorem disjoint_verts_image_swap {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {n : ℕ} (C : DirectedCycle (agmDigraph F) n) :
    Disjoint C.verts (AgmVertex.swap '' C.verts) := by
  refine Set.disjoint_left.mpr ?_
  rintro v hv ⟨u, hu, rfl⟩
  have hpu : HasParent (agmDigraph F) u :=
    (hasParent_iff_exists_directedCycle hq u).mpr ⟨n, C, hu⟩
  have hp_swap : HasParent (agmDigraph F) u.swap :=
    (hasParent_iff_exists_directedCycle hq u.swap).mpr ⟨n, C, hv⟩
  exact ((hasParent_swap_iff_not_hasParent hq u).mp hp_swap) hpu

private theorem closed_verts_union_swap {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {n : ℕ} (C : DirectedCycle (agmDigraph F) n)
    {x y : AgmVertex F} (hx : x ∈ C.verts ∪ AgmVertex.swap '' C.verts)
    (hxy : (agmUnderlyingGraph F).Adj x y) :
    y ∈ C.verts ∪ AgmVertex.swap '' C.verts := by
  have hodd := odd_card_of_mod_four_eq_three hq
  rcases (agmUnderlyingGraph_adj_of_odd_card hodd x y).mp hxy with hxy_dir | hyx_dir
  · rw [agmDigraph_adj_iff_eq_agmNext3Mod4 hq] at hxy_dir
    subst hxy_dir
    rcases hx with hxC | ⟨z, hzC, rfl⟩
    · exact Or.inl (agmNext3Mod4_mem_directedCycle hq hxC)
    · rw [agmNext3Mod4_swap]
      exact Or.inl (agmNext3Mod4_mem_directedCycle hq hzC)
  · have hpx : HasParent (agmDigraph F) x := (hasParent_iff _ _).mpr ⟨y, hyx_dir⟩
    have hxC : x ∈ C.verts := by
      rcases hx with hxC | ⟨z, hzC, rfl⟩
      · exact hxC
      · have hpz : HasParent (agmDigraph F) z :=
          (hasParent_iff_exists_directedCycle hq z).mpr ⟨n, C, hzC⟩
        exact absurd hpz ((hasParent_swap_iff_not_hasParent hq z).mp hpx)
    obtain ⟨u, huC, hux⟩ := DirectedCycle.exists_mem_adj_left hxC
    rcases eq_or_eq_swap_of_agmDigraph_adj hodd hyx_dir hux with rfl | rfl
    · exact Or.inl huC
    · exact Or.inr ⟨u, huC, rfl⟩

/-- If an oriented cycle `C` has a vertex in a connected component `K` of `agmUnderlyingGraph F`,
then `K.supp` is the disjoint union `C.verts ∪ (AgmVertex.swap '' C.verts)`. -/
theorem supp_component_eq_verts_union_swap {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {K : (agmUnderlyingGraph F).ConnectedComponent}
    {n : ℕ} {C : DirectedCycle (agmDigraph F) n} {v₀ : AgmVertex F}
    (hv₀C : v₀ ∈ C) (hv₀K : v₀ ∈ K) :
    K.supp = C.verts ∪ AgmVertex.swap '' C.verts := by
  have hodd := odd_card_of_mod_four_eq_three hq
  ext w
  refine ⟨fun hwK => ?_, fun hw => ?_⟩
  · have hreach : (agmUnderlyingGraph F).Reachable v₀ w := by
      have hv₀_eq : (agmUnderlyingGraph F).connectedComponentMk v₀ = K := hv₀K
      have hw_eq : (agmUnderlyingGraph F).connectedComponentMk w = K := hwK
      exact SimpleGraph.ConnectedComponent.exact (hv₀_eq.trans hw_eq.symm)
    obtain ⟨p⟩ := hreach
    have hp_closed : ∀ {a b : AgmVertex F} (q : (agmUnderlyingGraph F).Walk a b),
        a ∈ C.verts ∪ AgmVertex.swap '' C.verts → b ∈ C.verts ∪ AgmVertex.swap '' C.verts := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | cons hadj _ ih => exact ih (closed_verts_union_swap hq C ha hadj)
    exact hp_closed p (Or.inl hv₀C)
  · rcases hw with hwC | ⟨z, hzC, rfl⟩
    · have hreach : (agmUnderlyingGraph F).Reachable v₀ w :=
        DirectedCycle.reachable_of_mem hv₀C hwC
      have hv₀_eq : (agmUnderlyingGraph F).connectedComponentMk v₀ = K := hv₀K
      exact (SimpleGraph.ConnectedComponent.sound hreach).symm.trans hv₀_eq
    · have hzw : (agmUnderlyingGraph F).Adj z.swap (agmNext3Mod4 hq z) := by
        rw [agmUnderlyingGraph_adj_of_odd_card hodd]
        left
        rw [agmDigraph_adj_iff_eq_agmNext3Mod4 hq, agmNext3Mod4_swap]
      have hreach1 : (agmUnderlyingGraph F).Reachable v₀ (agmNext3Mod4 hq z) :=
        DirectedCycle.reachable_of_mem hv₀C (agmNext3Mod4_mem_directedCycle hq hzC)
      have hreach : (agmUnderlyingGraph F).Reachable v₀ z.swap :=
        hreach1.trans hzw.symm.reachable
      have hv₀_eq : (agmUnderlyingGraph F).connectedComponentMk v₀ = K := hv₀K
      exact (SimpleGraph.ConnectedComponent.sound hreach).symm.trans hv₀_eq

/-- Every connected component `K` containing an oriented cycle of length `n` has `2 * n`
vertices. -/
theorem ncard_supp_component_eq_two_mul {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {K : (agmUnderlyingGraph F).ConnectedComponent}
    {n : ℕ} {C : DirectedCycle (agmDigraph F) n} {v₀ : AgmVertex F}
    (hv₀C : v₀ ∈ C) (hv₀K : v₀ ∈ K) :
    K.supp.ncard = 2 * n := by
  have hinj : Function.Injective (AgmVertex.swap : AgmVertex F → AgmVertex F) :=
    Function.Involutive.injective AgmVertex.swap_swap
  rw [supp_component_eq_verts_union_swap hq hv₀C hv₀K,
    Set.ncard_union_eq (disjoint_verts_image_swap hq C),
    Set.ncard_image_of_injective _ hinj, C.ncard_verts, two_mul]

/-- Every connected component `K` of `agmUnderlyingGraph F` contains one and only one oriented
cycle `C` of `agmDigraph F`. -/
theorem existsUnique_directedCycle_in_component {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (K : (agmUnderlyingGraph F).ConnectedComponent) :
    ∃! p : Σ n : ℕ, DirectedCycle (agmDigraph F) n, p.2.verts ⊆ K.supp := by
  have hodd := odd_card_of_mod_four_eq_three hq
  obtain ⟨w₀, hw₀K⟩ := K.nonempty_supp
  let v₀ := agmNext3Mod4 hq w₀
  have hv₀K : v₀ ∈ K := by
    have hadj : (agmUnderlyingGraph F).Adj w₀ v₀ :=
      (agmUnderlyingGraph_adj_of_odd_card hodd w₀ v₀).mpr
        (Or.inl (agmDigraph_adj_agmNext3Mod4 hq w₀))
    exact (K.mem_supp_congr_adj hadj).mp hw₀K
  have hv₀_par : HasParent (agmDigraph F) v₀ := hasParent_agmNext3Mod4 hq w₀
  let C₀ := cycleOfHasParent hq v₀ hv₀_par
  have hv₀C₀ : v₀ ∈ C₀ := mem_cycleOfHasParent_self hq v₀ hv₀_par
  have hsub₀ : C₀.verts ⊆ K.supp := by
    rw [supp_component_eq_verts_union_swap hq hv₀C₀ hv₀K]
    exact Set.subset_union_left
  refine ⟨⟨_, C₀⟩, hsub₀, ?_⟩
  rintro ⟨m, C⟩ hsub
  have hm_pos : 0 < m := C.pos
  have hne : C.verts.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [C.ncard_verts]; omega)
  obtain ⟨u, huC⟩ := hne
  have huK : u ∈ K.supp := hsub huC
  rw [supp_component_eq_verts_union_swap hq hv₀C₀ hv₀K] at huK
  have huC₀ : u ∈ C₀ := by
    rcases huK with huC₀ | ⟨z, hzC₀, rfl⟩
    · exact huC₀
    · have hpu : HasParent (agmDigraph F) z.swap :=
        (hasParent_iff_exists_directedCycle hq z.swap).mpr ⟨m, C, huC⟩
      have hpz : HasParent (agmDigraph F) z :=
        (hasParent_iff_exists_directedCycle hq z).mpr ⟨_, C₀, hzC₀⟩
      exact absurd hpz ((hasParent_swap_iff_not_hasParent hq z).mp hpu)
  exact directedCycle_eq_of_mem_of_mem hq huC huC₀

/-- Canonical equivalence between unrooted oriented cycles of `agmDigraph F` and connected
components of `agmUnderlyingGraph F` when `q ≡ 3 (mod 4)`. -/
noncomputable def agmComponentEquivSigmaCycle {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) :
    (agmUnderlyingGraph F).ConnectedComponent ≃ Σ n : ℕ, DirectedCycle (agmDigraph F) n where
  toFun K := (existsUnique_directedCycle_in_component hq K).choose
  invFun p :=
    have hne : p.2.verts.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [p.2.ncard_verts]; exact p.2.pos.ne')
    (agmUnderlyingGraph F).connectedComponentMk hne.some
  left_inv K := by
    set p := (existsUnique_directedCycle_in_component hq K).choose
    have hp : p.2.verts ⊆ K.supp :=
      (existsUnique_directedCycle_in_component hq K).choose_spec.1
    have hne : p.2.verts.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [p.2.ncard_verts]; exact p.2.pos.ne')
    exact hp hne.some_mem
  right_inv p := by
    have hne : p.2.verts.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [p.2.ncard_verts]; exact p.2.pos.ne')
    set K := (agmUnderlyingGraph F).connectedComponentMk hne.some
    have hsub : p.2.verts ⊆ K.supp := fun w hw =>
      SimpleGraph.ConnectedComponent.sound (DirectedCycle.reachable_of_mem hne.some_mem hw).symm
    exact ((existsUnique_directedCycle_in_component hq K).choose_spec.2 p hsub).symm

/-- For every `n : ℕ`, the number `M_n` of oriented cycles of length `n` in `agmDigraph F` equals
the number of connected components of `agmUnderlyingGraph F` of vertex cardinality `2 * n`. -/
theorem numDirectedCycles_eq_card_components_of_ncard_two_mul {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) (n : ℕ) :
    numDirectedCycles F n =
      Nat.card {K : (agmUnderlyingGraph F).ConnectedComponent // K.supp.ncard = 2 * n} := by
  let e := agmComponentEquivSigmaCycle hq
  have hncard : ∀ K : (agmUnderlyingGraph F).ConnectedComponent,
      K.supp.ncard = 2 * (e K).1 := by
    intro K
    have hsub : (e K).2.verts ⊆ K.supp :=
      (existsUnique_directedCycle_in_component hq K).choose_spec.1
    have hne : (e K).2.verts.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [(e K).2.ncard_verts]; exact (e K).2.pos.ne')
    obtain ⟨v₀, hv₀⟩ := hne
    exact ncard_supp_component_eq_two_mul hq hv₀ (hsub hv₀)
  let e_n : DirectedCycle (agmDigraph F) n ≃
      {K : (agmUnderlyingGraph F).ConnectedComponent // K.supp.ncard = 2 * n} :=
    Equiv.ofBijective
      (fun C => ⟨e.symm ⟨n, C⟩, by rw [hncard, e.apply_symm_apply]⟩)
      (by
        refine ⟨fun C₁ C₂ heq => ?_, fun ⟨K, hK⟩ => ?_⟩
        · have hsig : (⟨n, C₁⟩ : Σ m : ℕ, DirectedCycle (agmDigraph F) m) = ⟨n, C₂⟩ :=
            e.symm.injective (congrArg Subtype.val heq)
          exact eq_of_heq (Sigma.ext_iff.mp hsig).2
        · have hm : (e K).1 = n := by have := hncard K; omega
          rcases heK : e K with ⟨m, C⟩
          have hmn : m = n := by simpa [heK] using hm
          subst hmn
          refine ⟨C, Subtype.ext ?_⟩
          dsimp
          rw [← heK, e.symm_apply_apply])
  rw [numDirectedCycles_def, Nat.card_congr e_n]

/-- Every vertex `v` on an oriented cycle `C` in `agmDigraph F` has a unique non-cycle parent `t`
(a length-`1` directed tentacle `t → v`), and this tentacle vertex `t` has no parents. -/
theorem existsUnique_tentacle_parent_of_mem_cycle {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {n : ℕ} {C : DirectedCycle (agmDigraph F) n}
    {v : AgmVertex F} (hv : v ∈ C) :
    ∃! t : AgmVertex F, t ∉ C ∧ (agmDigraph F).Adj t v ∧ ¬HasParent (agmDigraph F) t := by
  have hodd := odd_card_of_mod_four_eq_three hq
  obtain ⟨u, huC, huv⟩ := DirectedCycle.exists_mem_adj_left hv
  have hpu : HasParent (agmDigraph F) u :=
    (hasParent_iff_exists_directedCycle hq u).mpr ⟨n, C, huC⟩
  have hnot_par_swap : ¬HasParent (agmDigraph F) u.swap :=
    fun h => ((hasParent_swap_iff_not_hasParent hq u).mp h) hpu
  have hu_swap_notMem : u.swap ∉ C := fun hmem =>
    hnot_par_swap ((hasParent_iff_exists_directedCycle hq u.swap).mpr ⟨n, C, hmem⟩)
  have hadj_swap : (agmDigraph F).Adj u.swap v := (agmDigraph_adj_swap_left u v).mpr huv
  refine ⟨u.swap, ⟨hu_swap_notMem, hadj_swap, hnot_par_swap⟩, ?_⟩
  rintro t ⟨ht_notMem, htv, -⟩
  rcases eq_or_eq_swap_of_agmDigraph_adj hodd htv huv with rfl | rfl
  · exact absurd huC ht_notMem
  · rfl

/-! ### Absence of other undirected cycles -/

/-- A tentacle leaf (`¬HasParent (agmDigraph F) w`) has unique neighbor `agmNext3Mod4 hq w` in
`agmUnderlyingGraph F`. -/
theorem agmUnderlyingGraph_adj_of_not_hasParent {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {w z : AgmVertex F} (hw : ¬HasParent (agmDigraph F) w) :
    (agmUnderlyingGraph F).Adj w z ↔ z = agmNext3Mod4 hq w := by
  rw [agmUnderlyingGraph_adj_of_odd_card (odd_card_of_mod_four_eq_three hq),
    agmDigraph_adj_iff_eq_agmNext3Mod4 hq]
  exact ⟨fun h => h.elim id fun hzw => absurd ((hasParent_iff _ _).mpr ⟨z, hzw⟩) hw, Or.inl⟩

/-- Every vertex lying on an undirected simple cycle of `agmUnderlyingGraph F` has a parent in
`agmDigraph F` (no tentacle leaf belongs to any undirected cycle). -/
theorem hasParent_of_mem_isCycle_support {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {u w : AgmVertex F}
    {p : (agmUnderlyingGraph F).Walk u u} (hp : p.IsCycle) (hw : w ∈ p.support) :
    HasParent (agmDigraph F) w := by
  classical
  by_contra hnot
  let q := p.rotate w hw
  have hq_cyc : q.IsCycle := hp.rotate hw
  have hlen : 3 ≤ q.length := hq_cyc.three_le_length
  have hadj1 : (agmUnderlyingGraph F).Adj w (q.getVert 1) := by
    simpa using q.adj_getVert_succ (by omega : 0 < q.length)
  have hadj2 : (agmUnderlyingGraph F).Adj (q.getVert (q.length - 1)) w := by
    have h := q.adj_getVert_succ (by omega : q.length - 1 < q.length)
    rwa [Nat.sub_add_cancel (by omega), q.getVert_length] at h
  have h1 : q.getVert 1 = agmNext3Mod4 hq w :=
    (agmUnderlyingGraph_adj_of_not_hasParent hq hnot).mp hadj1
  have h2 : q.getVert (q.length - 1) = agmNext3Mod4 hq w :=
    (agmUnderlyingGraph_adj_of_not_hasParent hq hnot).mp hadj2.symm
  have hinj := hq_cyc.getVert_injOn (by simp; omega : 1 ≤ 1 ∧ 1 ≤ q.length)
    (by simp; omega : 1 ≤ q.length - 1 ∧ q.length - 1 ≤ q.length) (h1.trans h2.symm)
  omega

private theorem isCycle_getVert_eq_iterate_of_first {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {u : AgmVertex F}
    {p : (agmUnderlyingGraph F).Walk u u} (hp : p.IsCycle)
    (h1 : p.getVert 1 = agmNext3Mod4 hq u) :
    ∀ k ≤ p.length, p.getVert k = (agmNext3Mod4 hq)^[k] u := by
  have hodd := odd_card_of_mod_four_eq_three hq
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simpa using h1
    · have hk_prev : k ≤ p.length := by omega
      have hk1_prev : k + 1 ≤ p.length := by omega
      have ih0 := ih k (by omega) hk_prev
      have ih1 := ih (k + 1) (by omega) hk1_prev
      have hadj : (agmUnderlyingGraph F).Adj (p.getVert (k + 1)) (p.getVert (k + 2)) :=
        p.adj_getVert_succ (by omega : k + 1 < p.length)
      rcases (agmUnderlyingGraph_adj_of_odd_card hodd _ _).mp hadj with hdir | hrev
      · rw [(agmDigraph_adj_iff_eq_agmNext3Mod4 hq _ _).mp hdir, ih1,
          ← Function.iterate_succ_apply' (agmNext3Mod4 hq) (k + 1) u]
      · exfalso
        have hp_k : HasParent (agmDigraph F) (p.getVert k) :=
          hasParent_of_mem_isCycle_support hq hp (p.getVert_mem_support k)
        have hp_k2 : HasParent (agmDigraph F) (p.getVert (k + 2)) :=
          hasParent_of_mem_isCycle_support hq hp (p.getVert_mem_support (k + 2))
        have hstep_k : agmNext3Mod4 hq (p.getVert k) = p.getVert (k + 1) := by
          rw [ih0, ih1, Function.iterate_succ_apply']
        have hstep_k2 : agmNext3Mod4 hq (p.getVert (k + 2)) = p.getVert (k + 1) :=
          ((agmDigraph_adj_iff_eq_agmNext3Mod4 hq _ _).mp hrev).symm
        have hcore_eq : agmCorePerm hq ⟨p.getVert k, hp_k⟩ =
            agmCorePerm hq ⟨p.getVert (k + 2), hp_k2⟩ :=
          Subtype.ext (by
            rw [coe_agmCorePerm_apply, coe_agmCorePerm_apply]
            exact hstep_k.trans hstep_k2.symm)
        have heq_vert : p.getVert k = p.getVert (k + 2) :=
          congrArg Subtype.val ((agmCorePerm hq).injective hcore_eq)
        exact hp.getVert_sub_one_ne_getVert_add_one hk1_prev heq_vert

/-- Every undirected simple cycle `p` in `agmUnderlyingGraph F` starting at `u` has length equal to
the minimal period of `u` under `agmNext3Mod4 hq`, and traverses the unique directed cycle either
forward or backward. -/
theorem isCycle_walk_eq_iterate_or_reverse {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {u : AgmVertex F}
    {p : (agmUnderlyingGraph F).Walk u u} (hp : p.IsCycle) :
    p.length = Function.minimalPeriod (agmNext3Mod4 hq) u ∧
      ((∀ k ≤ p.length, p.getVert k = (agmNext3Mod4 hq)^[k] u) ∨
        (∀ k ≤ p.length, p.reverse.getVert k = (agmNext3Mod4 hq)^[k] u)) := by
  have hodd := odd_card_of_mod_four_eq_three hq
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hadj01 : (agmUnderlyingGraph F).Adj u (p.getVert 1) := by
    simpa using p.adj_getVert_succ (by omega : 0 < p.length)
  have hlen_of_fwd : ∀ {q : (agmUnderlyingGraph F).Walk u u}, q.IsCycle →
      (∀ k ≤ q.length, q.getVert k = (agmNext3Mod4 hq)^[k] u) →
      q.length = Function.minimalPeriod (agmNext3Mod4 hq) u := by
    intro q hq_cyc hfwd
    have hq_pos : 0 < q.length := by have := hq_cyc.three_le_length; omega
    have hper : Function.IsPeriodicPt (agmNext3Mod4 hq) q.length u := by
      change (agmNext3Mod4 hq)^[q.length] u = u
      rw [← hfwd q.length le_rfl, q.getVert_length]
    apply le_antisymm
    · by_contra! hlt
      have hm_pos : 0 < Function.minimalPeriod (agmNext3Mod4 hq) u :=
        hper.minimalPeriod_pos hq_pos
      set m := Function.minimalPeriod (agmNext3Mod4 hq) u
      have hqm : q.getVert m = u := by
        rw [hfwd m hlt.le, Function.iterate_minimalPeriod]
      rcases (hq_cyc.getVert_endpoint_iff hlt.le).mp hqm with hm0 | hml
      · omega
      · omega
    · exact hper.minimalPeriod_le hq_pos
  rcases (agmUnderlyingGraph_adj_of_odd_card hodd _ _).mp hadj01 with hfwd1 | hrev1
  · have h1 : p.getVert 1 = agmNext3Mod4 hq u :=
      (agmDigraph_adj_iff_eq_agmNext3Mod4 hq _ _).mp hfwd1
    have hiter := isCycle_getVert_eq_iterate_of_first hq hp h1
    exact ⟨hlen_of_fwd hp hiter, Or.inl hiter⟩
  · have hrev_cyc : p.reverse.IsCycle := hp.reverse
    have hadj_last : (agmUnderlyingGraph F).Adj (p.getVert (p.length - 1)) u := by
      have h := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
      rwa [Nat.sub_add_cancel (by omega), p.getVert_length] at h
    rcases (agmUnderlyingGraph_adj_of_odd_card hodd _ _).mp hadj_last with hlast_in | hlast_out
    · exfalso
      have hp1 : HasParent (agmDigraph F) (p.getVert 1) :=
        hasParent_of_mem_isCycle_support hq hp (p.getVert_mem_support 1)
      have hp_last : HasParent (agmDigraph F) (p.getVert (p.length - 1)) :=
        hasParent_of_mem_isCycle_support hq hp (p.getVert_mem_support (p.length - 1))
      have hc1 : agmNext3Mod4 hq (p.getVert 1) = u :=
        ((agmDigraph_adj_iff_eq_agmNext3Mod4 hq _ _).mp hrev1).symm
      have hc2 : agmNext3Mod4 hq (p.getVert (p.length - 1)) = u :=
        ((agmDigraph_adj_iff_eq_agmNext3Mod4 hq _ _).mp hlast_in).symm
      have hcore : agmCorePerm hq ⟨p.getVert 1, hp1⟩ =
          agmCorePerm hq ⟨p.getVert (p.length - 1), hp_last⟩ :=
        Subtype.ext (by
          rw [coe_agmCorePerm_apply, coe_agmCorePerm_apply]
          exact hc1.trans hc2.symm)
      have heq_vert : p.getVert 1 = p.getVert (p.length - 1) :=
        congrArg Subtype.val ((agmCorePerm hq).injective hcore)
      have hinj := hp.getVert_injOn (by simp; omega : 1 ≤ 1 ∧ 1 ≤ p.length)
        (by simp; omega : 1 ≤ p.length - 1 ∧ p.length - 1 ≤ p.length) heq_vert
      omega
    · have hrev_get1 : p.reverse.getVert 1 = agmNext3Mod4 hq u := by
        rw [SimpleGraph.Walk.getVert_reverse]
        exact (agmDigraph_adj_iff_eq_agmNext3Mod4 hq _ _).mp hlast_out
      have hiter := isCycle_getVert_eq_iterate_of_first hq hrev_cyc hrev_get1
      have hlen_rev := hlen_of_fwd hrev_cyc hiter
      rw [SimpleGraph.Walk.length_reverse] at hlen_rev hiter
      exact ⟨hlen_rev, Or.inr hiter⟩

/-- There are no other cycles (even undirected) in any connected component `K` of
`agmUnderlyingGraph F`: every undirected simple cycle `p` in `K` has vertex set equal to `C.verts`
and length `n`, where `C` is the unique directed cycle in `K`. -/
theorem isCycle_walk_support_eq_verts {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {K : (agmUnderlyingGraph F).ConnectedComponent}
    {n : ℕ} {C : DirectedCycle (agmDigraph F) n} (hCK : C.verts ⊆ K.supp)
    {u : AgmVertex F} (huK : u ∈ K)
    {p : (agmUnderlyingGraph F).Walk u u} (hp : p.IsCycle) :
    {w : AgmVertex F | w ∈ p.support} = C.verts ∧ p.length = n := by
  have hpu : HasParent (agmDigraph F) u :=
    hasParent_of_mem_isCycle_support hq hp p.start_mem_support
  let C_u := cycleOfHasParent hq u hpu
  have hu_Cu : u ∈ C_u := mem_cycleOfHasParent_self hq u hpu
  have hCu_sub : C_u.verts ⊆ K.supp := by
    rw [supp_component_eq_verts_union_swap hq hu_Cu huK]
    exact Set.subset_union_left
  have hsigma_eq : (⟨_, C_u⟩ : Σ m : ℕ, DirectedCycle (agmDigraph F) m) = ⟨n, C⟩ := by
    have hex := existsUnique_directedCycle_in_component hq K
    exact (hex.choose_spec.2 ⟨_, C_u⟩ hCu_sub).trans (hex.choose_spec.2 ⟨n, C⟩ hCK).symm
  have hn_eq : Function.minimalPeriod (agmNext3Mod4 hq) u = n := congrArg Sigma.fst hsigma_eq
  obtain ⟨hlen, hdir⟩ := isCycle_walk_eq_iterate_or_reverse hq hp
  have hlen_n : p.length = n := hlen.trans hn_eq
  refine ⟨?_, hlen_n⟩
  have hCu_verts : C_u.verts = C.verts := by
    cases hsigma_eq
    rfl
  rw [← hCu_verts]
  have hCu_range : C_u.verts = {w : AgmVertex F | ∃ k < p.length, (agmNext3Mod4 hq)^[k] u = w} := by
    ext w
    rw [DirectedCycle.mem_verts_iff]
    change (∃ i : ZMod (Function.minimalPeriod (agmNext3Mod4 hq) u),
      (agmNext3Mod4 hq)^[i.val] u = w) ↔ _
    have hpos : 0 < Function.minimalPeriod (agmNext3Mod4 hq) u := by
      have := hp.three_le_length; omega
    have : NeZero (Function.minimalPeriod (agmNext3Mod4 hq) u) := ⟨hpos.ne'⟩
    refine ⟨fun ⟨i, hi⟩ => ⟨i.val, by rw [hlen]; exact i.val_lt, hi⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩
    rw [hlen] at hk
    refine ⟨(k : ZMod (Function.minimalPeriod (agmNext3Mod4 hq) u)), ?_⟩
    rw [ZMod.val_natCast_of_lt hk]
  rw [hCu_range]
  ext w
  simp only [Set.mem_ofPred_eq]
  rcases hdir with hfwd | hrev
  · refine ⟨fun hw => ?_, ?_⟩
    · obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact ⟨k, hlt, (hfwd k hlt.le).symm⟩
      · exact ⟨0, by have := hp.three_le_length; omega, by rw [p.getVert_length]; rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rw [← hfwd k hk.le]
      exact p.getVert_mem_support k
  · refine ⟨fun hw => ?_, ?_⟩
    · have hw_rev : w ∈ p.reverse.support := by simpa using hw
      obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw_rev
      rw [SimpleGraph.Walk.length_reverse] at hk
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact ⟨k, hlt, (hrev k hlt.le).symm⟩
      · refine ⟨0, by have := hp.three_le_length; omega, ?_⟩
        have hlen_rev : p.length = p.reverse.length := (SimpleGraph.Walk.length_reverse p).symm
        rw [hlen_rev, p.reverse.getVert_length]
        rfl
    · rintro ⟨k, hk, rfl⟩
      rw [← hrev k hk.le]
      have hmem : p.reverse.getVert k ∈ p.reverse.support := p.reverse.getVert_mem_support k
      simpa using hmem

/-! ### Worked examples over $\mathbb{F}_3$ and $\mathbb{F}_{11}$ -/

/-- For $q = 3$, the vertex count formula gives `Fintype.card (AgmVertex (ZMod 3)) = 0`. -/
theorem card_agmVertex_zmod_three : Fintype.card (AgmVertex (ZMod 3)) = 0 := by
  rw [card_agmVertex_of_mod_four_eq_three (by rw [ZMod.card] : Fintype.card (ZMod 3) % 4 = 3),
    ZMod.card]

/-- For $q = 3$, there are `0` connected components in the AGM graph. -/
theorem numAgmComponents_zmod_three : numAgmComponents (ZMod 3) = 0 := by
  have hemp : IsEmpty (AgmVertex (ZMod 3)) := isEmpty_agmVertex_zmod_three
  rw [numAgmComponents_def]
  exact Fintype.card_eq_zero

scoped instance instFactPrimeElevenAgm : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- `ZMod 11` satisfies `Fintype.card (ZMod 11) % 4 = 3`. -/
theorem card_zmod_eleven_mod_four : Fintype.card (ZMod 11) % 4 = 3 := by
  rw [ZMod.card]

private def mkF11Vertex (a b r : ZMod 11) (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide)
    (hr : a * b = r * r := by decide) (hne : a ≠ b := by decide)
    (hneg : a ≠ -b := by decide) : AgmVertex (ZMod 11) :=
  AgmVertex.mk' a b ha hb ⟨r, hr⟩ hne hneg

/-- Explicit `10`-cycle of `agmDigraph (ZMod 11)` starting at `(4, 1)`:
`[(4,1), (8,2), (5,4), (10,8), (9,5), (7,10), (3,9), (6,7), (1,3), (2,6)]`. -/
def f11Cycle10 : Fin 10 → AgmVertex (ZMod 11)
  | 0 => mkF11Vertex 4 1 2
  | 1 => mkF11Vertex 8 2 4
  | 2 => mkF11Vertex 5 4 3
  | 3 => mkF11Vertex 10 8 5
  | 4 => mkF11Vertex 9 5 1
  | 5 => mkF11Vertex 7 10 2
  | 6 => mkF11Vertex 3 9 4
  | 7 => mkF11Vertex 6 7 3
  | 8 => mkF11Vertex 1 3 5
  | 9 => mkF11Vertex 2 6 1

/-- Explicit all-square `5`-cycle of `agmDigraph (ZMod 11)` starting at `(9, 1)`:
`[(9,1), (5,3), (4,9), (1,5), (3,4)]`. -/
def f11Cycle5Sq : Fin 5 → AgmVertex (ZMod 11)
  | 0 => mkF11Vertex 9 1 3
  | 1 => mkF11Vertex 5 3 2
  | 2 => mkF11Vertex 4 9 5
  | 3 => mkF11Vertex 1 5 4
  | 4 => mkF11Vertex 3 4 1

/-- Explicit all-non-square `5`-cycle of `agmDigraph (ZMod 11)` starting at `(7, 2)`, obtained by
scaling `f11Cycle5Sq` by the non-square `2 : (ZMod 11)ˣ`:
`[(7,2), (10,6), (8,7), (2,10), (6,8)]`. -/
def f11Cycle5NonSq (i : Fin 5) : AgmVertex (ZMod 11) :=
  agmScaleAut (Units.mk0 (2 : ZMod 11) (by decide)) (f11Cycle5Sq i)

private theorem agmDigraph_adj_zmod_eleven (u v : AgmVertex (ZMod 11)) :
    (agmDigraph (ZMod 11)).Adj u v ↔
      v.fst * 2 = u.fst + u.snd ∧ v.snd ^ 2 = u.fst * u.snd := by
  rw [agmDigraph_adj, eq_div_iff (by decide : (2 : ZMod 11) ≠ 0)]

private theorem agmNext3Mod4_f11Cycle10 (i : Fin 10) :
    agmNext3Mod4 card_zmod_eleven_mod_four (f11Cycle10 i) =
      f11Cycle10 ⟨(i.val + 1) % 10, Nat.mod_lt _ (by decide)⟩ := by
  symm
  rw [← agmDigraph_adj_iff_eq_agmNext3Mod4, agmDigraph_adj_zmod_eleven]
  revert i
  dsimp only [f11Cycle10, mkF11Vertex]
  decide

private theorem agmNext3Mod4_f11Cycle5Sq (i : Fin 5) :
    agmNext3Mod4 card_zmod_eleven_mod_four (f11Cycle5Sq i) =
      f11Cycle5Sq ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
  symm
  rw [← agmDigraph_adj_iff_eq_agmNext3Mod4, agmDigraph_adj_zmod_eleven]
  revert i
  dsimp only [f11Cycle5Sq, mkF11Vertex]
  decide

/-- Over $\mathbb{F}_{11}$, the AGM sequence starting at `(4, 1)` is purely periodic of minimal
period `10`, cycling through `f11Cycle10`. -/
theorem agmSeq3Mod4_f11_4_1 (n : ℕ) :
    agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle10 0) n =
      f11Cycle10 ⟨n % 10, Nat.mod_lt _ (by decide)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [agmSeq3Mod4_succ, ih, agmNext3Mod4_f11Cycle10]
    congr 1
    exact Fin.ext (by simp [Nat.add_mod])

/-- Over $\mathbb{F}_{11}$, `(4, 1)` has minimal period `10` under `agmNext3Mod4`. -/
theorem minimalPeriod_f11_4_1 :
    Function.minimalPeriod (agmNext3Mod4 card_zmod_eleven_mod_four) (f11Cycle10 0) = 10 := by
  have hper : Function.IsPeriodicPt (agmNext3Mod4 card_zmod_eleven_mod_four) 10 (f11Cycle10 0) :=
    agmSeq3Mod4_f11_4_1 10
  apply le_antisymm (hper.minimalPeriod_le (by decide))
  by_contra! hlt
  have hm_pos : 0 < Function.minimalPeriod (agmNext3Mod4 card_zmod_eleven_mod_four)
      (f11Cycle10 0) := hper.minimalPeriod_pos (by decide)
  set m := Function.minimalPeriod (agmNext3Mod4 card_zmod_eleven_mod_four) (f11Cycle10 0)
  have heq : f11Cycle10 ⟨m, hlt⟩ = f11Cycle10 0 := by
    have hm10 : (⟨m % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = ⟨m, hlt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [← hm10, ← agmSeq3Mod4_f11_4_1 m, agmSeq3Mod4_def, Function.iterate_minimalPeriod]
  have hne : ∀ j : Fin 10, j ≠ 0 → (f11Cycle10 j).fst ≠ (f11Cycle10 0).fst := by
    dsimp only [f11Cycle10, mkF11Vertex]
    decide
  have hj0 : (⟨m, hlt⟩ : Fin 10) ≠ 0 := fun h => by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  exact hne ⟨m, hlt⟩ hj0 (congrArg AgmVertex.fst heq)

/-- Over $\mathbb{F}_{11}$, the AGM sequence starting at `(1, 4)` has preperiod `1` and enters
`f11Cycle10` at `(8, 2)`. -/
theorem agmSeq3Mod4_f11_1_4 (n : ℕ) :
    agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle10 0).swap (n + 1) =
      f11Cycle10 ⟨(n + 1) % 10, Nat.mod_lt _ (by decide)⟩ := by
  have hstep1 : agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle10 0).swap 1 =
      agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle10 0) 1 := by
    rw [agmSeq3Mod4_succ, agmSeq3Mod4_succ, agmSeq3Mod4_zero, agmSeq3Mod4_zero, agmNext3Mod4_swap]
  have hn : ∀ k : ℕ, agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle10 0).swap (k + 1) =
      agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle10 0) (k + 1) := by
    intro k
    induction k with
    | zero => exact hstep1
    | succ k ih => rw [agmSeq3Mod4_succ, ih, ← agmSeq3Mod4_succ]
  rw [hn n, agmSeq3Mod4_f11_4_1]

/-- Over $\mathbb{F}_{11}$, the AGM sequence starting at `(9, 1)` is purely periodic of minimal
period `5`, cycling through `f11Cycle5Sq`. -/
theorem agmSeq3Mod4_f11_9_1 (n : ℕ) :
    agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle5Sq 0) n =
      f11Cycle5Sq ⟨n % 5, Nat.mod_lt _ (by decide)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [agmSeq3Mod4_succ, ih, agmNext3Mod4_f11Cycle5Sq]
    congr 1
    exact Fin.ext (by simp [Nat.add_mod])

/-- Over $\mathbb{F}_{11}$, `(9, 1)` has minimal period `5` under `agmNext3Mod4`. -/
theorem minimalPeriod_f11_9_1 :
    Function.minimalPeriod (agmNext3Mod4 card_zmod_eleven_mod_four) (f11Cycle5Sq 0) = 5 := by
  have hper : Function.IsPeriodicPt (agmNext3Mod4 card_zmod_eleven_mod_four) 5 (f11Cycle5Sq 0) :=
    agmSeq3Mod4_f11_9_1 5
  apply le_antisymm (hper.minimalPeriod_le (by decide))
  by_contra! hlt
  have hm_pos : 0 < Function.minimalPeriod (agmNext3Mod4 card_zmod_eleven_mod_four)
      (f11Cycle5Sq 0) := hper.minimalPeriod_pos (by decide)
  set m := Function.minimalPeriod (agmNext3Mod4 card_zmod_eleven_mod_four) (f11Cycle5Sq 0)
  have heq : f11Cycle5Sq ⟨m, hlt⟩ = f11Cycle5Sq 0 := by
    have hm5 : (⟨m % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨m, hlt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [← hm5, ← agmSeq3Mod4_f11_9_1 m, agmSeq3Mod4_def, Function.iterate_minimalPeriod]
  have hne : ∀ j : Fin 5, j ≠ 0 → (f11Cycle5Sq j).fst ≠ (f11Cycle5Sq 0).fst := by
    dsimp only [f11Cycle5Sq, mkF11Vertex]
    decide
  have hj0 : (⟨m, hlt⟩ : Fin 5) ≠ 0 := fun h => by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  exact hne ⟨m, hlt⟩ hj0 (congrArg AgmVertex.fst heq)

/-- Over $\mathbb{F}_{11}$, the AGM sequence starting at `(1, 9)` has preperiod `1` and enters
`f11Cycle5Sq` at `(5, 3)`. -/
theorem agmSeq3Mod4_f11_1_9 (n : ℕ) :
    agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle5Sq 0).swap (n + 1) =
      f11Cycle5Sq ⟨(n + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
  have hstep1 : agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle5Sq 0).swap 1 =
      agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle5Sq 0) 1 := by
    rw [agmSeq3Mod4_succ, agmSeq3Mod4_succ, agmSeq3Mod4_zero, agmSeq3Mod4_zero, agmNext3Mod4_swap]
  have hn : ∀ k : ℕ, agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle5Sq 0).swap (k + 1) =
      agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle5Sq 0) (k + 1) := by
    intro k
    induction k with
    | zero => exact hstep1
    | succ k ih => rw [agmSeq3Mod4_succ, ih, ← agmSeq3Mod4_succ]
  rw [hn n, agmSeq3Mod4_f11_9_1]

/-- Over $\mathbb{F}_{11}$, the AGM sequence starting at `(7, 2) = 2 • (9, 1)` is purely periodic
of minimal period `5`, cycling through the non-square `5`-cycle `f11Cycle5NonSq`. -/
theorem agmSeq3Mod4_f11_7_2 (n : ℕ) :
    agmSeq3Mod4 card_zmod_eleven_mod_four (f11Cycle5NonSq 0) n =
      f11Cycle5NonSq ⟨n % 5, Nat.mod_lt _ (by decide)⟩ := by
  change agmSeq3Mod4 _ (agmScaleAut _ (f11Cycle5Sq 0)) n = _
  rw [← agmScaleAut_agmSeq3Mod4, agmSeq3Mod4_f11_9_1]
  rfl

/-- Over $\mathbb{F}_{11}$, `(7, 2)` has minimal period `5` under `agmNext3Mod4`. -/
theorem minimalPeriod_f11_7_2 :
    Function.minimalPeriod (agmNext3Mod4 card_zmod_eleven_mod_four) (f11Cycle5NonSq 0) = 5 := by
  let α : (ZMod 11)ˣ := Units.mk0 (2 : ZMod 11) (by decide)
  refine (Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n => ?_).trans minimalPeriod_f11_9_1
  change (agmSeq3Mod4 _ (agmScaleAut α (f11Cycle5Sq 0)) n = agmScaleAut α (f11Cycle5Sq 0)) ↔
    (agmSeq3Mod4 _ (f11Cycle5Sq 0) n = f11Cycle5Sq 0)
  rw [← agmScaleAut_agmSeq3Mod4, (agmScaleAut α).injective.eq_iff]

/-- Over $\mathbb{F}_{11}$, the AGM graph $\mathcal{J}_{\mathbb{F}_{11}}$ has `40` vertices. -/
theorem card_agmVertex_zmod_eleven : Fintype.card (AgmVertex (ZMod 11)) = 40 := by
  rw [card_agmVertex_of_mod_four_eq_three card_zmod_eleven_mod_four, ZMod.card]

/-- Over $\mathbb{F}_{11}$, the AGM graph $\mathcal{J}_{\mathbb{F}_{11}}$ consists of `3` connected
components (one jellyfish of size `20` around `f11Cycle10` and two jellyfishes of size `10` around
`f11Cycle5Sq` and `f11Cycle5NonSq`). -/
theorem numAgmComponents_zmod_eleven : numAgmComponents (ZMod 11) = 3 := by
  classical
  have hq11 := card_zmod_eleven_mod_four
  have hodd11 := odd_card_of_mod_four_eq_three hq11
  let K₁ := (agmUnderlyingGraph (ZMod 11)).connectedComponentMk (f11Cycle10 0)
  let K₂ := (agmUnderlyingGraph (ZMod 11)).connectedComponentMk (f11Cycle5Sq 0)
  let K₃ := (agmUnderlyingGraph (ZMod 11)).connectedComponentMk (f11Cycle5NonSq 0)
  have hp1 : HasParent (agmDigraph (ZMod 11)) (f11Cycle10 0) :=
    (mem_periodicPts_agmNext3Mod4_iff_hasParent hq11 _).mp
      ⟨10, by decide, agmSeq3Mod4_f11_4_1 10⟩
  have hp2 : HasParent (agmDigraph (ZMod 11)) (f11Cycle5Sq 0) :=
    (mem_periodicPts_agmNext3Mod4_iff_hasParent hq11 _).mp
      ⟨5, by decide, agmSeq3Mod4_f11_9_1 5⟩
  have hp3 : HasParent (agmDigraph (ZMod 11)) (f11Cycle5NonSq 0) :=
    (mem_periodicPts_agmNext3Mod4_iff_hasParent hq11 _).mp
      ⟨5, by decide, agmSeq3Mod4_f11_7_2 5⟩
  have hcard1 : K₁.supp.ncard = 20 := by
    have h := ncard_supp_component_eq_two_mul hq11
      (mem_cycleOfHasParent_self hq11 _ hp1)
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    rwa [minimalPeriod_f11_4_1] at h
  have hcard2 : K₂.supp.ncard = 10 := by
    have h := ncard_supp_component_eq_two_mul hq11
      (mem_cycleOfHasParent_self hq11 _ hp2)
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    rwa [minimalPeriod_f11_9_1] at h
  have hcard3 : K₃.supp.ncard = 10 := by
    have h := ncard_supp_component_eq_two_mul hq11
      (mem_cycleOfHasParent_self hq11 _ hp3)
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    rwa [minimalPeriod_f11_7_2] at h
  have h12 : K₁ ≠ K₂ := fun h => by have := congrArg (fun K => K.supp.ncard) h; omega
  have h13 : K₁ ≠ K₃ := fun h => by have := congrArg (fun K => K.supp.ncard) h; omega
  have h23 : K₂ ≠ K₃ := by
    intro h
    have hadj01 : (agmDigraph (ZMod 11)).Adj (f11Cycle5Sq 0) (f11Cycle5Sq 1) := by
      rw [agmDigraph_adj_iff_eq_agmNext3Mod4 hq11, agmNext3Mod4_f11Cycle5Sq 0]
      rfl
    have hsq0 : (f11Cycle5Sq 0).IsSquareVertex :=
      (isSquareVertex_iff_isSquare_fst _).mpr ⟨3, by dsimp only [f11Cycle5Sq, mkF11Vertex]; decide⟩
    have hsq1 : (f11Cycle5Sq 1).IsSquareVertex :=
      (isSquareVertex_iff_isSquare_fst _).mpr ⟨4, by dsimp only [f11Cycle5Sq, mkF11Vertex]; decide⟩
    have hmem3 : f11Cycle5NonSq 0 ∈ K₂ :=
      h ▸ SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    have hsq_non : (f11Cycle5NonSq 0).IsSquareVertex :=
      isSquareVertex_of_mem_component_of_adj hodd11
        SimpleGraph.ConnectedComponent.connectedComponentMk_mem hadj01 hsq0 hsq1 hmem3
    have hfst7 : (f11Cycle5NonSq 0).fst = 7 := by
      dsimp only [f11Cycle5NonSq, f11Cycle5Sq, mkF11Vertex]
      decide
    have hfst_sq : IsSquare (7 : ZMod 11) :=
      hfst7 ▸ (isSquareVertex_iff_isSquare_fst (f11Cycle5NonSq 0)).mp hsq_non
    exact (by decide : ¬IsSquare (7 : ZMod 11)) hfst_sq
  have hdisj : ∀ {A B : (agmUnderlyingGraph (ZMod 11)).ConnectedComponent},
      A ≠ B → Disjoint A.supp B.supp := fun hne =>
    Set.disjoint_left.mpr fun x hxA hxB =>
      hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex hxA hxB)
  have hdisj_12_3 : Disjoint (K₁.supp ∪ K₂.supp) K₃.supp :=
    (hdisj h13).union_left (hdisj h23)
  have hcard_union : (K₁.supp ∪ K₂.supp ∪ K₃.supp).ncard = 40 := by
    rw [Set.ncard_union_eq hdisj_12_3, Set.ncard_union_eq (hdisj h12), hcard1, hcard2, hcard3]
  have huniv_ncard : (Set.univ : Set (AgmVertex (ZMod 11))).ncard = 40 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_agmVertex_zmod_eleven]
  have huniv_eq : K₁.supp ∪ K₂.supp ∪ K₃.supp = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [huniv_ncard, hcard_union])
  have hfinset : (Finset.univ : Finset (agmUnderlyingGraph (ZMod 11)).ConnectedComponent) =
      {K₁, K₂, K₃} := by
    ext K
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine K.ind fun v => ?_
    have hv : v ∈ K₁.supp ∪ K₂.supp ∪ K₃.supp := by rw [huniv_eq]; trivial
    rcases hv with (hv1 | hv2) | hv3
    · exact Or.inl hv1
    · exact Or.inr (Or.inl hv2)
    · exact Or.inr (Or.inr hv3)
  rw [numAgmComponents_def, ← Finset.card_univ, hfinset,
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

end Papers.arxiv_2501_00577
