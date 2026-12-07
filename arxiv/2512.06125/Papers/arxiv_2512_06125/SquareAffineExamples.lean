module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josimar da Silva Rocha,
   "Classification of Associative Algebras Satisfying Quadratic Polynomial Identities",
   arXiv:2512.06125 (v1, 2025-12-05), https://arxiv.org/abs/2512.06125v1 (extended version of
   Asian Research Journal of Mathematics 21(6): 109-125, 2025, doi:10.9734/arjom/2025/v21i6947).
   Original paper copyright (c) 2025 Josimar da Silva Rocha, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author or licensor is implied. See README.md.
-/

public import Papers.arxiv_2512_06125.SquareAffineGeneral
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Tactic.Module

/-!
# Explicit Realizations and Boundary Counterexamples for $X^2 = aX + b$ ($a, b \in K^*$)

This module provides explicit realizations and boundary counterexamples complementing Section 4,
Theorems 4.2 and 4.3 (`polypos.tex`, lines 719–727, 933–950, 954–1065) of Josimar da Silva Rocha,
*Classification of Associative Algebras Satisfying Quadratic Polynomial Identities*
(`arXiv:2512.06125v1`), under standard Lean axioms:

1. **Universal $m$-generator realization of $\dim_K(A) = (m^2 + m + 2)/2$**:
   In the endomorphism algebra `Module.End K (AffineBasisIdx m → K)`, we define explicit
   coordinate-action operators `truncExtGen K m i` satisfying $X^2 = 2X - 1$ throughout their
   semigroup closure, generating `truncExtSubalgebra K m`, and realizing linear independence of
   `affineSpanFamily` and exact dimension $(m^2 + m + 2)/2$ over every field $K$ of
   characteristic $\neq 2$ (`truncExtSubalgebra_realizes_thm43`).
2. **Concrete $4 \times 4$ matrix realization of Theorem 4.2** (`polypos.tex`, lines 935–949):
   Over any field $K$ of characteristic $\neq 2$, `thm42GenX K` and `thm42GenY K` generate a
   $4$-dimensional subalgebra `thm42Subalgebra K` of $M_4(K)$ satisfying $X^2 = 2X - 1$ on the
   generating semigroup and having $(1, x, y, x y)$ as a $K$-basis
   (`thm42Subalgebra_realizes_thm42`).
3. **Concrete $7 \times 7$ matrix realization over $GF(3)$ of Example 4.1** (`polypos.tex`, lines
   1020–1065): `ex41GenX`, `ex41GenY`, `ex41GenZ` generate a $7$-dimensional subalgebra
   `ex41Subalgebra` of $M_7(\mathbb{F}_3)$ satisfying $X^2 = 2X - 1$ on the generating semigroup
   (`ex41Subalgebra_realizes_ex41`), and explicitly showing $x y z = 1 - x - y - z + x y + x z + y z
   \neq 1 - x - y - z + x y + x z + y x$ (`ex41_triple_ne_printed_typo`).
4. **Boundary counterexamples for Theorems 4.2 and 4.3**:
   - `affine_scalar_counterexample`: over $K = \mathbb{Q}$ and $A = \mathbb{Q}$ with $x = y = 1$,
     $X^2 = 3X - 2$ holds on $\langle x, y \rangle = \{1\}$ with $(a, b) = (3, -2) \neq (2, -1)$.
   - `dualNumbers_quotient_counterexample`: over $\mathbb{Q}[X]/(X^2)$ with $x = 1 + \bar{X}$
     and $y = 1 - \bar{X}$ (distinct non-scalar generators), $X^2 = 2X - 1$ holds throughout
     $\langle x, y \rangle$, yet $\dim_{\mathbb{Q}}(\mathbb{Q}[X]/(X^2)) = 2 < 4$.

## Main declarations

- `Papers.arxiv_2512_06125.truncExtMul`, `Papers.arxiv_2512_06125.truncExtGen`,
  `Papers.arxiv_2512_06125.truncExtSubalgebra`,
  `Papers.arxiv_2512_06125.truncExtSubalgebra_realizes_thm43`
- `Papers.arxiv_2512_06125.thm42GenX`, `Papers.arxiv_2512_06125.thm42GenY`,
  `Papers.arxiv_2512_06125.thm42Subalgebra`, `Papers.arxiv_2512_06125.finrank_thm42Subalgebra`,
  `Papers.arxiv_2512_06125.thm42Subalgebra_realizes_thm42`
- `Papers.arxiv_2512_06125.ex41GenX`, `Papers.arxiv_2512_06125.ex41GenY`,
  `Papers.arxiv_2512_06125.ex41GenZ`, `Papers.arxiv_2512_06125.ex41Subalgebra`,
  `Papers.arxiv_2512_06125.finrank_ex41Subalgebra`,
  `Papers.arxiv_2512_06125.ex41Subalgebra_realizes_ex41`,
  `Papers.arxiv_2512_06125.ex41_triple_ne_printed_typo`
- `Papers.arxiv_2512_06125.affine_scalar_counterexample`,
  `Papers.arxiv_2512_06125.dualNumbers_quotient_counterexample`

## Source correspondence

- Source document: `polypos.tex` (`arXiv:2512.06125v1`, Section 4,
  lines 933–950 and 1019–1065).
- Concrete $4 \times 4$ matrix algebra of Theorem 4.2 (lines 935–949): `thm42GenX`, `thm42GenY`,
  `thm42Subalgebra`, `finrank_thm42Subalgebra`, `thm42Subalgebra_realizes_thm42`.
- Example 4.1 (`polypos.tex`, lines 1019–1065): `ex41GenX`, `ex41GenY`, `ex41GenZ`,
  `ex41Subalgebra`, `finrank_ex41Subalgebra`, `ex41Subalgebra_realizes_ex41`,
  `ex41_triple_ne_printed_typo`.
- Theorem 4.3 sharpness and boundary witnesses: `truncExtSubalgebra_realizes_thm43`,
  `affine_scalar_counterexample`, `dualNumbers_quotient_counterexample`.

## Formalization Notes

- Verified Lean disproofs of the over-strong clauses in Theorems 4.2 and 4.3:
  `affine_scalar_counterexample` (missing $x_i \neq 1$ hypothesis for $(a, b) = (2, -1)$),
  `dualNumbers_quotient_counterexample` (proper quotient with dimension $2 < 4$), and
  `ex41_triple_ne_printed_typo` (Eq. (44) typo $yx$ vs $yz$).
-/

public section

namespace Papers.arxiv_2512_06125

private lemma two_ne_zero_of_ne_two {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    (2 : K) ≠ 0 := by
  intro h2
  have hcast : ((2 : ℕ) : K) = 0 := by simpa using h2
  rcases (Nat.dvd_prime Nat.prime_two).mp ((ringChar.spec K 2).mp hcast) with h1 | h2'
  · exact CharP.ringChar_ne_one h1
  · exact hchar h2'

/-! ### Part 1: Universal $m$-generator realization of $\dim_K(A) = (m^2 + m + 2)/2$ -/

/-- Coordinate multiplication on `AffineBasisIdx m → K` modeling the quotient algebra
$K\langle 1 + e_1, \dots, 1 + e_m \rangle / (e_i^2, e_i e_j + e_j e_i, e_i e_j e_k)$:
explicitly defined on basis elements $x_i = 1 + e_i$, where $e_i$ are degree-1 exterior elements
vanishing in degree $\ge 3$. -/
@[expose]
def truncExtMul {K : Type*} [Field K] {m : ℕ} (u v : AffineBasisIdx m → K) :
    AffineBasisIdx m → K :=
  fun idx ↦ match idx with
    | Sum.inl () => u (Sum.inl ()) * v (Sum.inl ())
    | Sum.inr (Sum.inl i) =>
        u (Sum.inl ()) * v (Sum.inr (Sum.inl i)) + u (Sum.inr (Sum.inl i)) * v (Sum.inl ())
    | Sum.inr (Sum.inr p) =>
        u (Sum.inl ()) * v (Sum.inr (Sum.inr p)) +
          u (Sum.inr (Sum.inr p)) * v (Sum.inl ()) +
          u (Sum.inr (Sum.inl p.1.1)) * v (Sum.inr (Sum.inl p.1.2)) -
          u (Sum.inr (Sum.inl p.1.2)) * v (Sum.inr (Sum.inl p.1.1))

/-- Unfolding equation for `truncExtMul`. -/
theorem truncExtMul_def {K : Type*} [Field K] {m : ℕ} (u v : AffineBasisIdx m → K) :
    truncExtMul u v = fun idx ↦ match idx with
      | Sum.inl () => u (Sum.inl ()) * v (Sum.inl ())
      | Sum.inr (Sum.inl i) =>
          u (Sum.inl ()) * v (Sum.inr (Sum.inl i)) + u (Sum.inr (Sum.inl i)) * v (Sum.inl ())
      | Sum.inr (Sum.inr p) =>
          u (Sum.inl ()) * v (Sum.inr (Sum.inr p)) +
            u (Sum.inr (Sum.inr p)) * v (Sum.inl ()) +
            u (Sum.inr (Sum.inl p.1.1)) * v (Sum.inr (Sum.inl p.1.2)) -
            u (Sum.inr (Sum.inl p.1.2)) * v (Sum.inr (Sum.inl p.1.1)) := rfl

private lemma truncExtMul_assoc {K : Type*} [Field K] {m : ℕ} (u v w : AffineBasisIdx m → K) :
    truncExtMul (truncExtMul u v) w = truncExtMul u (truncExtMul v w) := by
  ext idx
  rcases idx with ⟨⟩ | i | ⟨⟨j, k⟩, hjk⟩
  · simp [truncExtMul, mul_assoc]
  · simp [truncExtMul]; ring
  · simp [truncExtMul]; ring

private def truncExtOne (K : Type*) [Field K] (m : ℕ) : AffineBasisIdx m → K
  | Sum.inl () => 1
  | _ => 0

private lemma one_truncExtMul {K : Type*} [Field K] {m : ℕ} (u : AffineBasisIdx m → K) :
    truncExtMul (truncExtOne K m) u = u := by
  ext idx; rcases idx with ⟨⟩ | i | p <;> simp [truncExtMul, truncExtOne]

private lemma truncExtMul_one {K : Type*} [Field K] {m : ℕ} (u : AffineBasisIdx m → K) :
    truncExtMul u (truncExtOne K m) = u := by
  ext idx; rcases idx with ⟨⟩ | i | p <;> simp [truncExtMul, truncExtOne]

private lemma truncExtMul_add {K : Type*} [Field K] {m : ℕ} (u v w : AffineBasisIdx m → K) :
    truncExtMul u (v + w) = truncExtMul u v + truncExtMul u w := by
  ext idx; rcases idx with ⟨⟩ | i | p <;> simp [truncExtMul] <;> ring

private lemma truncExtMul_smul {K : Type*} [Field K] {m : ℕ} (c : K)
    (u v : AffineBasisIdx m → K) :
    truncExtMul u (c • v) = c • truncExtMul u v := by
  ext idx; rcases idx with ⟨⟩ | i | p <;> simp [truncExtMul] <;> ring

/-- Left-regular linear operator $L_u(v) = u \star v$ in `Module.End K (AffineBasisIdx m → K)`. -/
@[expose]
def truncExtOp (K : Type*) [Field K] {m : ℕ} (u : AffineBasisIdx m → K) :
    Module.End K (AffineBasisIdx m → K) where
  toFun := truncExtMul u
  map_add' := fun v w ↦ by
    ext idx; rcases idx with ⟨⟩ | i | p <;> simp [truncExtMul] <;> ring
  map_smul' := fun c v ↦ by
    ext idx; rcases idx with ⟨⟩ | i | p <;> simp [truncExtMul] <;> ring

/-- Unfolding equation for `truncExtOp`. -/
theorem truncExtOp_apply (K : Type*) [Field K] {m : ℕ} (u v : AffineBasisIdx m → K) :
    truncExtOp K u v = truncExtMul u v := rfl

private lemma truncExtOp_one (K : Type*) [Field K] (m : ℕ) :
    truncExtOp K (truncExtOne K m) = 1 :=
  LinearMap.ext fun v ↦ one_truncExtMul v

private lemma truncExtOp_mul (K : Type*) [Field K] {m : ℕ} (u v : AffineBasisIdx m → K) :
    truncExtOp K (truncExtMul u v) = truncExtOp K u * truncExtOp K v :=
  LinearMap.ext fun w ↦ truncExtMul_assoc u v w

private lemma truncExtOp_add (K : Type*) [Field K] {m : ℕ} (u v : AffineBasisIdx m → K) :
    truncExtOp K (u + v) = truncExtOp K u + truncExtOp K v := by
  ext w idx
  rcases idx with ⟨⟩ | i | p <;> simp [truncExtOp, truncExtMul] <;> ring

private lemma truncExtOp_sub (K : Type*) [Field K] {m : ℕ} (u v : AffineBasisIdx m → K) :
    truncExtOp K (u - v) = truncExtOp K u - truncExtOp K v := by
  ext w idx
  rcases idx with ⟨⟩ | i | p <;> simp [truncExtOp, truncExtMul] <;> ring

private lemma truncExtOp_smul (K : Type*) [Field K] {m : ℕ} (c : K)
    (u : AffineBasisIdx m → K) :
    truncExtOp K (c • u) = c • truncExtOp K u := by
  ext w idx
  rcases idx with ⟨⟩ | i | p <;> simp [truncExtOp, truncExtMul] <;> ring

private lemma truncExtOp_injective (K : Type*) [Field K] {m : ℕ} :
    Function.Injective (truncExtOp K (m := m)) := by
  intro u v huv
  have h := DFunLike.congr_fun huv (truncExtOne K m)
  simpa [truncExtOp_apply, truncExtMul_one] using h

/-- Coordinate vector $1 + e_i$ in `AffineBasisIdx m → K` for the $i$-th generator. -/
def truncExtGenVec (K : Type*) [Field K] {m : ℕ} (i : Fin m) : AffineBasisIdx m → K
  | Sum.inl () => 1
  | Sum.inr (Sum.inl j) => if j = i then 1 else 0
  | Sum.inr (Sum.inr _) => 0

/-- The $i$-th operator generator $x_i = L_{1 + e_i}$ in `Module.End K (AffineBasisIdx m → K)`. -/
@[expose]
def truncExtGen (K : Type*) [Field K] (m : ℕ) (i : Fin m) :
    Module.End K (AffineBasisIdx m → K) :=
  truncExtOp K (truncExtGenVec K i)

/-- Unfolding equation for `truncExtGen`. -/
theorem truncExtGen_def (K : Type*) [Field K] (m : ℕ) (i : Fin m) :
    truncExtGen K m i = truncExtOp K (truncExtGenVec K i) := rfl

/-- The unital subalgebra of `Module.End K (AffineBasisIdx m → K)` generated by
`truncExtGen K m`. -/
@[expose]
def truncExtSubalgebra (K : Type*) [Field K] (m : ℕ) :
    Subalgebra K (Module.End K (AffineBasisIdx m → K)) :=
  Algebra.adjoin K (Set.range (truncExtGen K m))

/-- Unfolding equation for `truncExtSubalgebra`. -/
theorem truncExtSubalgebra_def (K : Type*) [Field K] (m : ℕ) :
    truncExtSubalgebra K m = Algebra.adjoin K (Set.range (truncExtGen K m)) := rfl

private lemma truncExtMul_sq_eq_two_mul_sub_one {K : Type*} [Field K] {m : ℕ}
    (u : AffineBasisIdx m → K) (hu0 : u (Sum.inl ()) = 1) :
    truncExtMul u u = (2 : K) • u - truncExtOne K m := by
  ext idx
  rcases idx with ⟨⟩ | i | ⟨⟨j, k⟩, hjk⟩
  · simp [truncExtMul, truncExtOne, hu0]; ring
  · simp [truncExtMul, truncExtOne, hu0]; ring
  · simp [truncExtMul, truncExtOne, hu0]; ring

private lemma range_truncExtOp_closure {K : Type*} [Field K] (m : ℕ) :
    ∀ {X : Module.End K (AffineBasisIdx m → K)},
      X ∈ Subsemigroup.closure (Set.range (truncExtGen K m)) →
      ∃ u : AffineBasisIdx m → K, truncExtOp K u = X := by
  intro X hX
  induction hX using Subsemigroup.closure_induction with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    exact ⟨truncExtGenVec K i, rfl⟩
  | mul _ _ _ _ ih1 ih2 =>
    obtain ⟨a, ha⟩ := ih1
    obtain ⟨b, hb⟩ := ih2
    exact ⟨truncExtMul a b, by rw [truncExtOp_mul, ha, hb]⟩

private lemma truncExtMul_closure_head_eq_one {K : Type*} [Field K] {m : ℕ}
    {X : Module.End K (AffineBasisIdx m → K)}
    (hX : X ∈ Subsemigroup.closure (Set.range (truncExtGen K m))) :
    ∀ {u : AffineBasisIdx m → K}, truncExtOp K u = X → u (Sum.inl ()) = 1 := by
  induction hX using Subsemigroup.closure_induction with
  | mem _ hi =>
    intro u hXu
    obtain ⟨i, rfl⟩ := hi
    have h := truncExtOp_injective K hXu
    rw [h]; rfl
  | mul A B hA hB ihA ihB =>
    intro u hXu
    obtain ⟨a, ha⟩ := range_truncExtOp_closure m hA
    obtain ⟨b, hb⟩ := range_truncExtOp_closure m hB
    have ha1 := ihA ha
    have hb1 := ihB hb
    have hu_eq : u = truncExtMul a b := truncExtOp_injective K (by
      rw [hXu, truncExtOp_mul, ha, hb])
    rw [hu_eq]
    simp [truncExtMul, ha1, hb1]

private lemma truncExtGen_sq_eq {K : Type*} [Field K] {m : ℕ}
    {X : Module.End K (AffineBasisIdx m → K)}
    (hX : X ∈ Subsemigroup.closure (Set.range (truncExtGen K m))) :
    X ^ 2 = (2 : K) • X - 1 := by
  obtain ⟨u, rfl⟩ := range_truncExtOp_closure m hX
  have hu0 : u (Sum.inl ()) = 1 := truncExtMul_closure_head_eq_one hX rfl
  calc (truncExtOp K u) ^ 2 = truncExtOp K u * truncExtOp K u := sq _
    _ = truncExtOp K (truncExtMul u u) := (truncExtOp_mul K u u).symm
    _ = truncExtOp K ((2 : K) • u - truncExtOne K m) := by
          rw [truncExtMul_sq_eq_two_mul_sub_one u hu0]
    _ = (2 : K) • truncExtOp K u - 1 := by
          rw [truncExtOp_sub, truncExtOp_smul, truncExtOp_one]

private lemma truncExt_affineSpanFamily_eval_one {K : Type*} [Field K] {m : ℕ}
    (x : Fin m → truncExtSubalgebra K m)
    (hx : ∀ i, (x i : Module.End K (AffineBasisIdx m → K)) = truncExtGen K m i)
    (k : AffineBasisIdx m) :
    (((affineSpanFamily x k : truncExtSubalgebra K m) :
      Module.End K (AffineBasisIdx m → K)) (truncExtOne K m)) =
      match k with
      | Sum.inl () => truncExtOne K m
      | Sum.inr (Sum.inl i) => truncExtGenVec K i
      | Sum.inr (Sum.inr p) => truncExtMul (truncExtGenVec K p.1.1) (truncExtGenVec K p.1.2) := by
  rcases k with ⟨⟩ | i | p
  · rfl
  · simp [affineSpanFamily, hx, truncExtGen, truncExtOp_apply, truncExtMul_one]
  · simp [affineSpanFamily, hx, truncExtGen, ← truncExtOp_mul, truncExtOp_apply, truncExtMul_one]

private lemma truncExt_pair_term {K : Type*} [Field K] {m : ℕ}
    (p : {p : Fin m × Fin m // p.1 < p.2}) (i : Fin m) :
    (truncExtMul (truncExtGenVec K p.1.1) (truncExtGenVec K p.1.2)
      (Sum.inr (Sum.inl i)) : K) =
      (if p.1.1 = i then 1 else 0) + (if p.1.2 = i then 1 else 0) := by
  simp only [truncExtMul, truncExtGenVec]
  by_cases h1 : i = p.1.1
  · simp [h1, ne_of_lt p.2, (ne_of_lt p.2).symm]
  · by_cases h2 : i = p.1.2
    · simp [h2, ne_of_lt p.2, (ne_of_lt p.2).symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private lemma truncExt_pair_diag {K : Type*} [Field K] {m : ℕ}
    (p q : {p : Fin m × Fin m // p.1 < p.2}) :
    (truncExtMul (truncExtGenVec K p.1.1) (truncExtGenVec K p.1.2)
      (Sum.inr (Sum.inr q)) : K) =
      if p = q then 1 else 0 := by
  by_cases hp : p = q
  · subst hp
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp [truncExtMul, truncExtGenVec, hne]
  · rcases p with ⟨⟨j', k'⟩, hj'k'⟩
    rcases q with ⟨⟨j, k⟩, hjk⟩
    have hneq : ¬ (j' = j ∧ k' = k) := fun ⟨hjj, hkk⟩ ↦ by
      subst hjj hkk; exact hp rfl
    have hjk_lt : j.1 < k.1 := hjk
    have hj'k'_lt : j'.1 < k'.1 := hj'k'
    simp only [hp, ↓reduceIte, truncExtMul, truncExtGenVec,
      mul_zero, zero_mul, add_zero, zero_add]
    have ha : (if j = j' then (1 : K) else 0) * (if k = k' then 1 else 0) = 0 := by
      by_cases hj : j = j'
      · have hk : k ≠ k' := fun h ↦ hneq ⟨hj.symm, h.symm⟩
        simp [hk]
      · simp [hj]
    have hb : (if k = j' then (1 : K) else 0) * (if j = k' then 1 else 0) = 0 := by
      by_cases hk : k = j'
      · have hj : j ≠ k' := fun h ↦ by
          have : k.1 < k'.1 := by omega
          omega
        simp [hj]
      · simp [hk]
    rw [ha, hb, sub_self]

private lemma truncExt_coord_sum {K : Type*} [Field K] {m : ℕ}
    (x : Fin m → truncExtSubalgebra K m)
    (hx : ∀ i, (x i : Module.End K (AffineBasisIdx m → K)) = truncExtGen K m i)
    (c : AffineBasisIdx m → K) (r : AffineBasisIdx m) :
    (∑ k : AffineBasisIdx m,
      c k • (((affineSpanFamily x k : truncExtSubalgebra K m) :
        Module.End K (AffineBasisIdx m → K)) (truncExtOne K m))) r =
    match r with
    | Sum.inl () => ∑ k : AffineBasisIdx m, c k
    | Sum.inr (Sum.inl i) =>
        c (Sum.inr (Sum.inl i)) +
          (∑ p : {p : Fin m × Fin m // p.1 < p.2},
            if p.1.1 = i then c (Sum.inr (Sum.inr p)) else 0) +
          (∑ p : {p : Fin m × Fin m // p.1 < p.2},
            if p.1.2 = i then c (Sum.inr (Sum.inr p)) else 0)
    | Sum.inr (Sum.inr p) => c (Sum.inr (Sum.inr p)) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    truncExt_affineSpanFamily_eval_one x hx]
  rcases r with ⟨⟩ | i | q
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rcases idx with ⟨⟩ | i' | p
    · simp [truncExtOne]
    · simp [truncExtGenVec]
    · simp [truncExtMul, truncExtGenVec]
  · simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit]
    have hhead : (truncExtOne K m (Sum.inr (Sum.inl i)) : K) = 0 := rfl
    have hmid : (∑ i' : Fin m, c (Sum.inr (Sum.inl i')) *
        truncExtGenVec K i' (Sum.inr (Sum.inl i))) = c (Sum.inr (Sum.inl i)) := by
      have hfn : ∀ i' : Fin m, c (Sum.inr (Sum.inl i')) *
          truncExtGenVec K i' (Sum.inr (Sum.inl i)) =
          if i = i' then c (Sum.inr (Sum.inl i')) else 0 := fun i' ↦ by
        by_cases h : i = i'
        · subst h; simp [truncExtGenVec]
        · simp [truncExtGenVec, h]
      simp [hfn]
    have htail : ∀ p : {p : Fin m × Fin m // p.1 < p.2},
        c (Sum.inr (Sum.inr p)) *
          (truncExtMul (truncExtGenVec K p.1.1) (truncExtGenVec K p.1.2)
            (Sum.inr (Sum.inl i))) =
        (if p.1.1 = i then c (Sum.inr (Sum.inr p)) else 0) +
          (if p.1.2 = i then c (Sum.inr (Sum.inr p)) else 0) := fun p ↦ by
      rw [truncExt_pair_term, mul_add]
      congr 1 <;> split_ifs <;> simp
    rw [hhead, mul_zero, zero_add, hmid, Finset.sum_congr rfl fun p _ ↦ htail p,
      Finset.sum_add_distrib, add_assoc]
  · simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit]
    have h1 : (truncExtOne K m (Sum.inr (Sum.inr q)) : K) = 0 := rfl
    have h2 : (∑ i' : Fin m, c (Sum.inr (Sum.inl i')) *
        truncExtGenVec K i' (Sum.inr (Sum.inr q))) = 0 := by
      simp [truncExtGenVec]
    have h3 : (∑ p : {p : Fin m × Fin m // p.1 < p.2},
        c (Sum.inr (Sum.inr p)) *
          truncExtMul (truncExtGenVec K p.1.1) (truncExtGenVec K p.1.2)
            (Sum.inr (Sum.inr q))) = c (Sum.inr (Sum.inr q)) := by
      simp [truncExt_pair_diag]
    rw [h1, mul_zero, zero_add, h2, zero_add, h3]

private lemma truncExt_affineSpanFamily_linearIndependent {K : Type*} [Field K] {m : ℕ}
    (x : Fin m → truncExtSubalgebra K m)
    (hx : ∀ i, (x i : Module.End K (AffineBasisIdx m → K)) = truncExtGen K m i) :
    LinearIndependent K (affineSpanFamily x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have hval : ∑ k : AffineBasisIdx m,
      c k • ((affineSpanFamily x k : truncExtSubalgebra K m) :
        Module.End K (AffineBasisIdx m → K)) = 0 := by
    simpa using congrArg Subtype.val hc
  have heval : ∀ r : AffineBasisIdx m,
      (∑ k : AffineBasisIdx m,
        c k • (((affineSpanFamily x k : truncExtSubalgebra K m) :
          Module.End K (AffineBasisIdx m → K)) (truncExtOne K m))) r = 0 := fun r ↦ by
    have h0 : (∑ k : AffineBasisIdx m,
        c k • ((affineSpanFamily x k : truncExtSubalgebra K m) :
          Module.End K (AffineBasisIdx m → K))) (truncExtOne K m) = 0 := by
      rw [hval]; rfl
    simpa [LinearMap.sum_apply, LinearMap.smul_apply] using congrFun h0 r
  have htail_zero : ∀ p : {p : Fin m × Fin m // p.1 < p.2}, c (Sum.inr (Sum.inr p)) = 0 :=
    fun p ↦ by simpa [truncExt_coord_sum x hx] using heval (Sum.inr (Sum.inr p))
  have hmid_zero : ∀ i : Fin m, c (Sum.inr (Sum.inl i)) = 0 := fun i ↦ by
    have hi := heval (Sum.inr (Sum.inl i))
    rw [truncExt_coord_sum x hx] at hi
    simpa [htail_zero] using hi
  have hhead_zero : c (Sum.inl ()) = 0 := by
    have h0 := heval (Sum.inl ())
    rw [truncExt_coord_sum x hx] at h0
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, hmid_zero, htail_zero, Finset.sum_const_zero, add_zero] at h0
    exact h0
  rcases idx with ⟨⟩ | i | p
  · exact hhead_zero
  · exact hmid_zero i
  · exact htail_zero p

/-- Over every field $K$ of characteristic $\neq 2$ and every $m \in \mathbb{N}$, the universal
subalgebra `truncExtSubalgebra K m` is generated by $m$ elements whose semigroup closure
satisfies $X^2 = 2X - 1$, its spanning family `affineSpanFamily` is linearly independent, and
$\dim_K(\mathrm{truncExtSubalgebra}\ K\ m) = (m^2 + m + 2)/2$. -/
theorem truncExtSubalgebra_realizes_thm43 (K : Type*) [Field K] (hchar : ringChar K ≠ 2)
    (m : ℕ) :
    let x : Fin m → truncExtSubalgebra K m :=
      fun i ↦ ⟨truncExtGen K m i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    Algebra.adjoin K (Set.range x) = ⊤ ∧
      (∀ X ∈ Subsemigroup.closure (Set.range x), X ^ 2 = (2 : K) • X - 1) ∧
      LinearIndependent K (affineSpanFamily x) ∧
      Module.Finite K (truncExtSubalgebra K m) ∧
      Module.finrank K (truncExtSubalgebra K m) = (m ^ 2 + m + 2) / 2 := by
  intro x
  have hgen : Algebra.adjoin K (Set.range x) = ⊤ := by
    refine top_unique fun w htop ↦ ?_
    clear htop
    obtain ⟨w, hw⟩ := w
    induction hw using Algebra.adjoin_induction with
    | mem _ hi =>
      obtain ⟨i, rfl⟩ := hi
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
    | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2
  have hsq : ∀ X ∈ Subsemigroup.closure (Set.range x), X ^ 2 = (2 : K) • X - 1 := by
    intro X hX
    have hmap : (X : Module.End K (AffineBasisIdx m → K)) ∈
        Subsemigroup.closure (Set.range (truncExtGen K m)) := by
      have hsub : Subsemigroup.closure (Set.range x) ≤
          Subsemigroup.comap (Subalgebra.val (truncExtSubalgebra K m)).toMulHom
            (Subsemigroup.closure (Set.range (truncExtGen K m))) := by
        refine Subsemigroup.closure_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact Subsemigroup.subset_closure ⟨i, rfl⟩
      exact hsub hX
    exact Subtype.ext (truncExtGen_sq_eq hmap)
  have hli : LinearIndependent K (affineSpanFamily x) :=
    truncExt_affineSpanFamily_linearIndependent x fun _ ↦ rfl
  obtain ⟨_, hfin, _, hiff⟩ :=
    span_pairs_eq_top_and_finrank_le_of_sq_eq_two_mul_sub_one hchar x hgen hsq
  exact ⟨hgen, hsq, hli, hfin, hiff.mp hli⟩

/-! ### Part 2: Concrete $4 \times 4$ matrix algebra of Theorem 4.2 -/

/-- First $4 \times 4$ matrix generator of Theorem 4.2 (`polypos.tex`, lines 935–939). -/
@[expose]
def thm42GenX (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1
    else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then -1
    else if (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 2
    else 0

/-- Unfolding equation for `thm42GenX`. -/
theorem thm42GenX_def (K : Type*) [Field K] :
    thm42GenX K = Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1
      else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then -1
      else if (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 2
      else 0 := rfl

/-- Matrix entry formula for `thm42GenX`. -/
@[simp, grind =] theorem thm42GenX_apply (K : Type*) [Field K] (i j : Fin 4) :
    thm42GenX K i j =
      if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1
      else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then -1
      else if (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 2
      else 0 := rfl

/-- Second $4 \times 4$ matrix generator of Theorem 4.2 (`polypos.tex`, lines 943–948). -/
@[expose]
def thm42GenY (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 3 ∧ j = 1) then 1
    else if (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) then -1
    else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 0) then -2
    else if (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 2) then 2
    else 0

/-- Unfolding equation for `thm42GenY`. -/
theorem thm42GenY_def (K : Type*) [Field K] :
    thm42GenY K = Matrix.of fun i j ↦
      if (i = 0 ∧ j = 2) ∨ (i = 3 ∧ j = 1) then 1
      else if (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) then -1
      else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 0) then -2
      else if (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 2) then 2
      else 0 := rfl

/-- Matrix entry formula for `thm42GenY`. -/
@[simp, grind =] theorem thm42GenY_apply (K : Type*) [Field K] (i j : Fin 4) :
    thm42GenY K i j =
      if (i = 0 ∧ j = 2) ∨ (i = 3 ∧ j = 1) then 1
      else if (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) then -1
      else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 0) then -2
      else if (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 2) then 2
      else 0 := rfl

/-- The unital subalgebra of $M_4(K)$ generated by `thm42GenX K` and `thm42GenY K`. -/
@[expose]
def thm42Subalgebra (K : Type*) [Field K] : Subalgebra K (Matrix (Fin 4) (Fin 4) K) :=
  Algebra.adjoin K {thm42GenX K, thm42GenY K}

/-- Unfolding equation for `thm42Subalgebra`. -/
theorem thm42Subalgebra_def (K : Type*) [Field K] :
    thm42Subalgebra K = Algebra.adjoin K {thm42GenX K, thm42GenY K} := rfl

private lemma thm42GenX_sq (K : Type*) [Field K] :
    thm42GenX K ^ 2 = (2 : K) • thm42GenX K - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma thm42GenY_sq (K : Type*) [Field K] :
    thm42GenY K ^ 2 = (2 : K) • thm42GenY K - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma thm42GenXY_sq (K : Type*) [Field K] :
    (thm42GenX K * thm42GenY K) ^ 2 = (2 : K) • (thm42GenX K * thm42GenY K) - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma thm42GenYX_eq (K : Type*) [Field K] :
    thm42GenY K * thm42GenX K =
      (2 : K) • thm42GenX K + (2 : K) • thm42GenY K - 2 - thm42GenX K * thm42GenY K := by
  have h2 : (2 : Matrix (Fin 4) (Fin 4) K) = 1 + 1 := (one_add_one_eq_two).symm
  rw [h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Every element $X$ of the multiplicative semigroup generated by `thm42GenX K` and `thm42GenY K`
satisfies $X^2 = 2X - 1$ (over every field $K$). -/
theorem sq_eq_two_mul_sub_one_of_mem_closure_thm42 {K : Type*} [Field K]
    {X : Matrix (Fin 4) (Fin 4) K}
    (hX : X ∈ Subsemigroup.closure ({thm42GenX K, thm42GenY K} : Set (Matrix (Fin 4) (Fin 4) K))) :
    X ^ 2 = (2 : K) • X - 1 := by
  have hx := thm42GenX_sq K
  have hy := thm42GenY_sq K
  have hxy := thm42GenXY_sq K
  have hyx := thm42GenYX_eq K
  have h2one : (2 : Matrix (Fin 4) (Fin 4) K) = (2 : K) • (1 : Matrix (Fin 4) (Fin 4) K) := by
    rw [two_smul, one_add_one_eq_two]
  have hyx' : thm42GenY K * thm42GenX K =
      (2 : K) • thm42GenX K + (2 : K) • thm42GenY K -
        (2 : K) • (1 : Matrix (Fin 4) (Fin 4) K) - thm42GenX K * thm42GenY K := by
    simpa [h2one] using hyx
  let S : Set (Matrix (Fin 4) (Fin 4) K) :=
    {m | ∃ α₁ α₂ α₃ α₄ : K, α₁ + α₂ + α₃ + α₄ = 1 ∧
      m = α₁ • 1 + α₂ • thm42GenX K + α₃ • thm42GenY K + α₄ • (thm42GenX K * thm42GenY K)}
  have hS_mul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
    rintro _ ⟨α₁, α₂, α₃, α₄, hα, rfl⟩ _ ⟨β₁, β₂, β₃, β₄, hβ, rfl⟩
    refine ⟨_, _, _, _, ?_, affine_four_basis_mul_expansion (thm42GenX K) (thm42GenY K)
      hx hy hxy hyx α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄⟩
    calc (α₁ * β₁ - α₂ * β₂ - 2 * α₃ * β₂ - α₃ * β₃ - 2 * α₃ * β₄ - 2 * α₄ * β₂ - α₄ * β₄) +
          (α₁ * β₂ + α₂ * β₁ + 2 * α₃ * β₂ + 2 * α₂ * β₂ + α₃ * β₄ + 2 * α₄ * β₂ - α₄ * β₃) +
          (α₁ * β₃ - α₂ * β₄ + 2 * α₃ * β₂ + α₃ * β₁ + 2 * α₃ * β₃ + 2 * α₃ * β₄ + α₄ * β₂) +
          (α₁ * β₄ + α₂ * β₃ + 2 * α₂ * β₄ - α₃ * β₂ + α₄ * β₁ + 2 * α₄ * β₃ + 2 * α₄ * β₄)
      _ = (α₁ + α₂ + α₃ + α₄) * (β₁ + β₂ + β₃ + β₄) := by ring
      _ = 1 * 1 := by rw [hα, hβ]
      _ = 1 := one_mul 1
  have hX_mem : X ∈ S := by
    induction hX using Subsemigroup.closure_induction with
    | mem _ hm =>
      rcases hm with rfl | rfl
      · exact ⟨0, 1, 0, 0, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, 0, by norm_num, by simp⟩
    | mul _ _ _ _ ih1 ih2 => exact hS_mul _ ih1 _ ih2
  obtain ⟨α₁, α₂, α₃, α₄, hsum, rfl⟩ := hX_mem
  have hsq_form : (α₁ • (1 : Matrix (Fin 4) (Fin 4) K) + α₂ • thm42GenX K + α₃ • thm42GenY K +
      α₄ • (thm42GenX K * thm42GenY K)) ^ 2 =
      ((2 : K) • (α₁ • (1 : Matrix (Fin 4) (Fin 4) K) + α₂ • thm42GenX K + α₃ • thm42GenY K +
        α₄ • (thm42GenX K * thm42GenY K)) - 1) := by
    rw [sq, affine_four_basis_mul_expansion (thm42GenX K) (thm42GenY K) hx hy hxy hyx
      α₁ α₂ α₃ α₄ α₁ α₂ α₃ α₄]
    have hα₁ : α₁ = 1 - α₂ - α₃ - α₄ := by linear_combination hsum
    have hc1 : α₁ * α₁ - α₂ * α₂ - 2 * α₃ * α₂ - α₃ * α₃ - 2 * α₃ * α₄ -
        2 * α₄ * α₂ - α₄ * α₄ = 2 * α₁ - 1 := by rw [hα₁]; ring
    have hc2 : α₁ * α₂ + α₂ * α₁ + 2 * α₃ * α₂ + 2 * α₂ * α₂ + α₃ * α₄ +
        2 * α₄ * α₂ - α₄ * α₃ = 2 * α₂ := by rw [hα₁]; ring
    have hc3 : α₁ * α₃ - α₂ * α₄ + 2 * α₃ * α₂ + α₃ * α₁ + 2 * α₃ * α₃ +
        2 * α₃ * α₄ + α₄ * α₂ = 2 * α₃ := by rw [hα₁]; ring
    have hc4 : α₁ * α₄ + α₂ * α₃ + 2 * α₂ * α₄ - α₃ * α₂ + α₄ * α₁ +
        2 * α₄ * α₃ + 2 * α₄ * α₄ = 2 * α₄ := by rw [hα₁]; ring
    rw [hc1, hc2, hc3, hc4]
    simp only [sub_smul, one_smul, smul_add, smul_smul]
    module
  exact hsq_form

/-- Vector-space dimension of `thm42Subalgebra K` over any field $K$ is $4$. -/
@[simp] theorem finrank_thm42Subalgebra (K : Type*) [Field K] :
    Module.finrank K (thm42Subalgebra K) = 4 := by
  let x : thm42Subalgebra K := ⟨thm42GenX K, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let y : thm42Subalgebra K :=
    ⟨thm42GenY K, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hli : LinearIndependent K (![1, x, y, x * y] : Fin 4 → thm42Subalgebra K) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmat : ∑ k : Fin 4,
        c k • ((![1, x, y, x * y] k : thm42Subalgebra K) : Matrix (Fin 4) (Fin 4) K) = 0 := by
      simpa using congrArg Subtype.val hc
    rw [Fin.sum_univ_four] at hmat
    change c 0 • (1 : Matrix (Fin 4) (Fin 4) K) + c 1 • thm42GenX K +
      c 2 • thm42GenY K + c 3 • (thm42GenX K * thm42GenY K) = 0 at hmat
    have h00 := congrFun (congrFun hmat 0) 0
    have h01 := congrFun (congrFun hmat 0) 1
    have h02 := congrFun (congrFun hmat 0) 2
    have h03 := congrFun (congrFun hmat 0) 3
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
      thm42GenX_apply, thm42GenY_apply] at h00 h01 h02 h03
    fin_cases i <;> simp_all
  have hspan :
      Submodule.span K (Set.range (![1, x, y, x * y] : Fin 4 → thm42Subalgebra K)) = ⊤ := by
    refine top_unique fun w htop ↦ ?_
    clear htop
    have hw : (w : Matrix (Fin 4) (Fin 4) K) ∈ Algebra.adjoin K {thm42GenX K, thm42GenY K} := w.2
    let M : Submodule K (thm42Subalgebra K) :=
      Submodule.span K (Set.range (![1, x, y, x * y] : Fin 4 → thm42Subalgebra K))
    have h1M : (1 : thm42Subalgebra K) ∈ M := Submodule.subset_span ⟨0, rfl⟩
    have hxM : x ∈ M := Submodule.subset_span ⟨1, rfl⟩
    have hyM : y ∈ M := Submodule.subset_span ⟨2, rfl⟩
    have hxyM : x * y ∈ M := Submodule.subset_span ⟨3, rfl⟩
    let S : Subalgebra K (Matrix (Fin 4) (Fin 4) K) :=
      { carrier := {m | ∃ α₁ α₂ α₃ α₄ : K,
          m = α₁ • 1 + α₂ • thm42GenX K + α₃ • thm42GenY K + α₄ • (thm42GenX K * thm42GenY K)}
        algebraMap_mem' := fun r ↦ ⟨r, 0, 0, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
        add_mem' := fun ⟨a₁, a₂, a₃, a₄, h1⟩ ⟨b₁, b₂, b₃, b₄, h2⟩ ↦
          ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, a₄ + b₄, by rw [h1, h2]; module⟩
        mul_mem' := fun ⟨a₁, a₂, a₃, a₄, h1⟩ ⟨b₁, b₂, b₃, b₄, h2⟩ ↦
          ⟨_, _, _, _, by
            calc _ * _ = (a₁ • 1 + a₂ • thm42GenX K + a₃ • thm42GenY K +
                    a₄ • (thm42GenX K * thm42GenY K)) *
                  (b₁ • 1 + b₂ • thm42GenX K + b₃ • thm42GenY K +
                    b₄ • (thm42GenX K * thm42GenY K)) := by rw [h1, h2]
              _ = _ := affine_four_basis_mul_expansion (thm42GenX K) (thm42GenY K)
                    (thm42GenX_sq K) (thm42GenY_sq K) (thm42GenXY_sq K) (thm42GenYX_eq K)
                    a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄⟩ }
    have hle : Algebra.adjoin K {thm42GenX K, thm42GenY K} ≤ S := Algebra.adjoin_le (by
      rintro m (rfl | rfl)
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩)
    obtain ⟨α₁, α₂, α₃, α₄, hEq⟩ := hle hw
    have hw_eq : w = α₁ • (1 : thm42Subalgebra K) + α₂ • x + α₃ • y + α₄ • (x * y) :=
      Subtype.ext hEq
    rw [hw_eq]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem M α₁ h1M) (Submodule.smul_mem M α₂ hxM))
      (Submodule.smul_mem M α₃ hyM)) (Submodule.smul_mem M α₄ hxyM)
  have hdim := finrank_span_eq_card hli
  rw [hspan, finrank_top, Fintype.card_fin] at hdim
  exact hdim

/-- Over any field $K$ of characteristic $\neq 2$, `thm42Subalgebra K` satisfies every hypothesis
of Theorem 4.2 and attains $\dim_K(\mathrm{thm42Subalgebra}\ K) = 4$. -/
theorem thm42Subalgebra_realizes_thm42 (K : Type*) [Field K] :
    let x : thm42Subalgebra K := ⟨thm42GenX K, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    let y : thm42Subalgebra K :=
      ⟨thm42GenY K, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    (x ≠ 1 ∨ y ≠ 1) ∧
      Algebra.adjoin K ({x, y} : Set (thm42Subalgebra K)) = ⊤ ∧
      (∀ X ∈ Subsemigroup.closure ({x, y} : Set (thm42Subalgebra K)), X ^ 2 = (2 : K) • X - 1) ∧
      Module.finrank K (thm42Subalgebra K) = 4 := by
  intro x y
  refine ⟨Or.inl ?_, ?_, ?_, finrank_thm42Subalgebra K⟩
  · intro hx1
    have h01 := congrFun (congrFun (congrArg Subtype.val hx1) 0) 1
    simp [x, thm42GenX_apply] at h01
  · refine top_unique fun w htop ↦ ?_
    clear htop
    obtain ⟨w, hw⟩ := w
    induction hw using Algebra.adjoin_induction with
    | mem _ hm =>
      rcases hm with rfl | rfl
      · exact Algebra.subset_adjoin (Set.mem_insert _ _)
      · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
    | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2
  · intro X hX
    have hmap : (X : Matrix (Fin 4) (Fin 4) K) ∈ Subsemigroup.closure
        ({thm42GenX K, thm42GenY K} : Set (Matrix (Fin 4) (Fin 4) K)) := by
      have hsub : Subsemigroup.closure ({x, y} : Set (thm42Subalgebra K)) ≤
          Subsemigroup.comap (Subalgebra.val (thm42Subalgebra K)).toMulHom
            (Subsemigroup.closure
              ({thm42GenX K, thm42GenY K} : Set (Matrix (Fin 4) (Fin 4) K))) := by
        refine Subsemigroup.closure_le.mpr ?_
        rintro _ (rfl | rfl)
        · exact Subsemigroup.subset_closure (Set.mem_insert _ _)
        · exact Subsemigroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      exact hsub hX
    exact Subtype.ext (sq_eq_two_mul_sub_one_of_mem_closure_thm42 hmap)

/-! ### Part 3: Concrete $7 \times 7$ matrix algebra over $GF(3)$ of Example 4.1 -/

/-- First $7 \times 7$ matrix generator over $GF(3)$ in Example 4.1 (`polypos.tex`, lines
1022–1032). -/
@[expose]
def ex41GenX : Matrix (Fin 7) (Fin 7) (ZMod 3) :=
  Matrix.of ![
    ![0, 1, 0, 0, 0, 0, 0],
    ![2, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 2, 0, 2, 0, 0],
    ![0, 0, 0, 2, 0, 2, 0],
    ![1, 2, 2, 2, 1, 1, 1]
  ]

/-- Unfolding equation for `ex41GenX`. -/
theorem ex41GenX_def :
    ex41GenX = Matrix.of ![
      ![0, 1, 0, 0, 0, 0, 0],
      ![2, 2, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 2, 0, 2, 0, 0],
      ![0, 0, 0, 2, 0, 2, 0],
      ![1, 2, 2, 2, 1, 1, 1]
    ] := rfl

/-- Second $7 \times 7$ matrix generator over $GF(3)$ in Example 4.1 (`polypos.tex`, lines
1034–1044). -/
@[expose]
def ex41GenY : Matrix (Fin 7) (Fin 7) (ZMod 3) :=
  Matrix.of ![
    ![0, 0, 1, 0, 0, 0, 0],
    ![1, 2, 2, 0, 2, 0, 0],
    ![2, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![1, 1, 2, 0, 0, 0, 0],
    ![2, 1, 1, 2, 2, 1, 1],
    ![0, 0, 0, 2, 0, 0, 2]
  ]

/-- Unfolding equation for `ex41GenY`. -/
theorem ex41GenY_def :
    ex41GenY = Matrix.of ![
      ![0, 0, 1, 0, 0, 0, 0],
      ![1, 2, 2, 0, 2, 0, 0],
      ![2, 0, 2, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1],
      ![1, 1, 2, 0, 0, 0, 0],
      ![2, 1, 1, 2, 2, 1, 1],
      ![0, 0, 0, 2, 0, 0, 2]
    ] := rfl

/-- Third $7 \times 7$ matrix generator over $GF(3)$ in Example 4.1 (`polypos.tex`, lines
1050–1060). -/
@[expose]
def ex41GenZ : Matrix (Fin 7) (Fin 7) (ZMod 3) :=
  Matrix.of ![
    ![0, 0, 0, 1, 0, 0, 0],
    ![1, 2, 0, 2, 0, 2, 0],
    ![1, 0, 2, 2, 0, 0, 2],
    ![2, 0, 0, 2, 0, 0, 0],
    ![0, 1, 1, 0, 1, 2, 2],
    ![1, 1, 0, 2, 0, 0, 0],
    ![1, 0, 1, 2, 0, 0, 0]
  ]

/-- Unfolding equation for `ex41GenZ`. -/
theorem ex41GenZ_def :
    ex41GenZ = Matrix.of ![
      ![0, 0, 0, 1, 0, 0, 0],
      ![1, 2, 0, 2, 0, 2, 0],
      ![1, 0, 2, 2, 0, 0, 2],
      ![2, 0, 0, 2, 0, 0, 0],
      ![0, 1, 1, 0, 1, 2, 2],
      ![1, 1, 0, 2, 0, 0, 0],
      ![1, 0, 1, 2, 0, 0, 0]
    ] := rfl

/-- The unital $GF(3)$-subalgebra of $M_7(GF(3))$ generated by `ex41GenX`, `ex41GenY`,
and `ex41GenZ`. -/
@[expose]
def ex41Subalgebra : Subalgebra (ZMod 3) (Matrix (Fin 7) (Fin 7) (ZMod 3)) :=
  Algebra.adjoin (ZMod 3) {ex41GenX, ex41GenY, ex41GenZ}

/-- Unfolding equation for `ex41Subalgebra`. -/
theorem ex41Subalgebra_def :
    ex41Subalgebra = Algebra.adjoin (ZMod 3) {ex41GenX, ex41GenY, ex41GenZ} := rfl

private lemma ex41GenX_sq : ex41GenX ^ 2 = (2 : ZMod 3) • ex41GenX - 1 := by
  decide

private lemma ex41GenY_sq : ex41GenY ^ 2 = (2 : ZMod 3) • ex41GenY - 1 := by
  decide

private lemma ex41GenZ_sq : ex41GenZ ^ 2 = (2 : ZMod 3) • ex41GenZ - 1 := by
  decide

private lemma ex41GenYX_eq :
    ex41GenY * ex41GenX = (2 : ZMod 3) • ex41GenX + (2 : ZMod 3) • ex41GenY - 2 -
      ex41GenX * ex41GenY := by
  decide

private lemma ex41GenZX_eq :
    ex41GenZ * ex41GenX = (2 : ZMod 3) • ex41GenX + (2 : ZMod 3) • ex41GenZ - 2 -
      ex41GenX * ex41GenZ := by
  decide

private lemma ex41GenZY_eq :
    ex41GenZ * ex41GenY = (2 : ZMod 3) • ex41GenY + (2 : ZMod 3) • ex41GenZ - 2 -
      ex41GenY * ex41GenZ := by
  decide

private lemma ex41GenXY_sq :
    (ex41GenX * ex41GenY) ^ 2 = (2 : ZMod 3) • (ex41GenX * ex41GenY) - 1 := by
  decide

private lemma ex41GenXZ_sq :
    (ex41GenX * ex41GenZ) ^ 2 = (2 : ZMod 3) • (ex41GenX * ex41GenZ) - 1 := by
  decide

private lemma ex41GenYZ_sq :
    (ex41GenY * ex41GenZ) ^ 2 = (2 : ZMod 3) • (ex41GenY * ex41GenZ) - 1 := by
  decide

private lemma ex41GenXYZ_eq :
    ex41GenX * ex41GenY * ex41GenZ =
      1 - ex41GenX - ex41GenY - ex41GenZ +
        ex41GenX * ex41GenY + ex41GenX * ex41GenZ + ex41GenY * ex41GenZ := by
  decide

private def ex41Coords (M : Matrix (Fin 7) (Fin 7) (ZMod 3)) : Fin 7 → ZMod 3 :=
  ![M 0 0 - 2 * M 0 4 - 2 * M 0 5 - 2 * M 0 6,
    M 0 1 - M 0 4 - M 0 5,
    M 0 2 - M 0 4 - M 0 6,
    M 0 3 - M 0 5 - M 0 6,
    2 * M 0 4,
    2 * M 0 5,
    2 * M 0 6]

private lemma ex41Coords_zero : ex41Coords 0 = 0 := by
  ext k; fin_cases k <;> simp [ex41Coords]

private lemma ex41Coords_add (M N : Matrix (Fin 7) (Fin 7) (ZMod 3)) :
    ex41Coords (M + N) = ex41Coords M + ex41Coords N := by
  ext k; fin_cases k <;> simp [ex41Coords] <;> ring

private lemma ex41Coords_smul (a : ZMod 3) (M : Matrix (Fin 7) (Fin 7) (ZMod 3)) :
    ex41Coords (a • M) = a • ex41Coords M := by
  ext k; fin_cases k <;> simp [ex41Coords] <;> ring

private def ex41BasisVec : Fin 7 → Matrix (Fin 7) (Fin 7) (ZMod 3) :=
  ![1, ex41GenX, ex41GenY, ex41GenZ,
    ex41GenX * ex41GenY, ex41GenX * ex41GenZ, ex41GenY * ex41GenZ]

private lemma ex41Coords_basis (i k : Fin 7) :
    ex41Coords (ex41BasisVec i) k = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> dsimp only [ex41BasisVec] <;> decide

private lemma ex41_basis_mul_row0 (j : Fin 7) :
    ex41BasisVec 0 * ex41BasisVec j =
      ∑ k : Fin 7, ex41Coords (ex41BasisVec 0 * ex41BasisVec j) k • ex41BasisVec k := by
  fin_cases j <;> dsimp only [ex41BasisVec] <;> decide

private lemma ex41_basis_mul_row1 (j : Fin 7) :
    ex41BasisVec 1 * ex41BasisVec j =
      ∑ k : Fin 7, ex41Coords (ex41BasisVec 1 * ex41BasisVec j) k • ex41BasisVec k := by
  fin_cases j <;> dsimp only [ex41BasisVec] <;> decide

private lemma ex41_basis_mul_row2 (j : Fin 7) :
    ex41BasisVec 2 * ex41BasisVec j =
      ∑ k : Fin 7, ex41Coords (ex41BasisVec 2 * ex41BasisVec j) k • ex41BasisVec k := by
  fin_cases j <;> dsimp only [ex41BasisVec] <;> decide

private lemma ex41_basis_mul_row3 (j : Fin 7) :
    ex41BasisVec 3 * ex41BasisVec j =
      ∑ k : Fin 7, ex41Coords (ex41BasisVec 3 * ex41BasisVec j) k • ex41BasisVec k := by
  fin_cases j <;> dsimp only [ex41BasisVec] <;> decide

private lemma ex41_basis_mul_row4 (j : Fin 7) :
    ex41BasisVec 4 * ex41BasisVec j =
      ∑ k : Fin 7, ex41Coords (ex41BasisVec 4 * ex41BasisVec j) k • ex41BasisVec k := by
  fin_cases j <;> dsimp only [ex41BasisVec] <;> decide

private lemma ex41_basis_mul_row5 (j : Fin 7) :
    ex41BasisVec 5 * ex41BasisVec j =
      ∑ k : Fin 7, ex41Coords (ex41BasisVec 5 * ex41BasisVec j) k • ex41BasisVec k := by
  fin_cases j <;> dsimp only [ex41BasisVec] <;> decide

private lemma ex41_basis_mul_row6 (j : Fin 7) :
    ex41BasisVec 6 * ex41BasisVec j =
      ∑ k : Fin 7, ex41Coords (ex41BasisVec 6 * ex41BasisVec j) k • ex41BasisVec k := by
  fin_cases j <;> dsimp only [ex41BasisVec] <;> decide

private lemma ex41_basis_mul_row (i j : Fin 7) :
    ex41BasisVec i * ex41BasisVec j =
      ∑ k : Fin 7, ex41Coords (ex41BasisVec i * ex41BasisVec j) k • ex41BasisVec k := by
  fin_cases i
  · exact ex41_basis_mul_row0 j
  · exact ex41_basis_mul_row1 j
  · exact ex41_basis_mul_row2 j
  · exact ex41_basis_mul_row3 j
  · exact ex41_basis_mul_row4 j
  · exact ex41_basis_mul_row5 j
  · exact ex41_basis_mul_row6 j

/-- The $GF(3)$-subalgebra `ex41Subalgebra` of $M_7(GF(3))$ has exact dimension $7$. -/
@[simp] theorem finrank_ex41Subalgebra :
    Module.finrank (ZMod 3) ex41Subalgebra = 7 := by
  have hv_mem : ∀ i : Fin 7, ex41BasisVec i ∈ ex41Subalgebra := fun i ↦ by
    have hx : ex41GenX ∈ ex41Subalgebra := Algebra.subset_adjoin (Set.mem_insert _ _)
    have hy : ex41GenY ∈ ex41Subalgebra :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hz : ex41GenZ ∈ ex41Subalgebra :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _)))
    fin_cases i
    · exact one_mem _
    · exact hx
    · exact hy
    · exact hz
    · exact mul_mem hx hy
    · exact mul_mem hx hz
    · exact mul_mem hy hz
  let b : Fin 7 → ex41Subalgebra := fun i ↦ ⟨ex41BasisVec i, hv_mem i⟩
  have hli : LinearIndependent (ZMod 3) b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hmat : ∑ i : Fin 7, c i • ex41BasisVec i = 0 := by
      simpa [b] using congrArg Subtype.val hc
    have hcoord := congrFun (congrArg ex41Coords hmat) j
    rw [ex41Coords_zero, Pi.zero_apply] at hcoord
    have hsum_coord : ex41Coords (∑ i : Fin 7, c i • ex41BasisVec i) j = c j := by
      have hlin : ∀ s : Finset (Fin 7),
          ex41Coords (∑ i ∈ s, c i • ex41BasisVec i) j =
            ∑ i ∈ s, c i * ex41Coords (ex41BasisVec i) j := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp [ex41Coords_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ex41Coords_add, ex41Coords_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
      rw [hlin]
      have hfn : ∀ i : Fin 7, c i * ex41Coords (ex41BasisVec i) j = if i = j then c i else 0 :=
        fun i ↦ by rw [ex41Coords_basis]; split_ifs <;> ring
      simp [hfn]
    rwa [hsum_coord] at hcoord
  have hspan : Submodule.span (ZMod 3) (Set.range b) = ⊤ := by
    refine top_unique fun w htop ↦ ?_
    clear htop
    let M : Submodule (ZMod 3) ex41Subalgebra := Submodule.span (ZMod 3) (Set.range b)
    have hbM : ∀ i : Fin 7, b i ∈ M := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
    let S : Subalgebra (ZMod 3) (Matrix (Fin 7) (Fin 7) (ZMod 3)) :=
      { carrier := {m | ∃ c : Fin 7 → ZMod 3, m = ∑ i : Fin 7, c i • ex41BasisVec i}
        algebraMap_mem' := fun r ↦
          ⟨![r, 0, 0, 0, 0, 0, 0], by
            simp [Fin.sum_univ_seven, ex41BasisVec, Algebra.algebraMap_eq_smul_one]⟩
        add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦
          ⟨fun i ↦ c₁ i + c₂ i, by
            rw [h₁, h₂, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [add_smul]⟩
        mul_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ by
          refine ⟨fun k ↦ ∑ i : Fin 7, ∑ j : Fin 7,
            c₁ i * c₂ j * ex41Coords (ex41BasisVec i * ex41BasisVec j) k, ?_⟩
          rw [h₁, h₂, Finset.sum_mul]
          trans ∑ i : Fin 7, ∑ k : Fin 7, ∑ j : Fin 7,
              (c₁ i * c₂ j * ex41Coords (ex41BasisVec i * ex41BasisVec j) k) • ex41BasisVec k
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            trans ∑ j : Fin 7, ∑ k : Fin 7,
                (c₁ i * c₂ j * ex41Coords (ex41BasisVec i * ex41BasisVec j) k) • ex41BasisVec k
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [smul_mul_assoc, mul_smul_comm, smul_smul]
              conv_lhs => rw [ex41_basis_mul_row i j]
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [smul_smul, mul_assoc]
            · exact Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.sum_smul] }
    have hle : ex41Subalgebra ≤ S := by
      rw [ex41Subalgebra_def]
      refine Algebra.adjoin_le ?_
      rintro m (rfl | rfl | rfl)
      · exact ⟨![0, 1, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_seven, ex41BasisVec]⟩
      · exact ⟨![0, 0, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_seven, ex41BasisVec]⟩
      · exact ⟨![0, 0, 0, 1, 0, 0, 0], by simp [Fin.sum_univ_seven, ex41BasisVec]⟩
    obtain ⟨c, hc⟩ := hle w.2
    have hw_eq : w = ∑ i : Fin 7, c i • b i := Subtype.ext hc
    rw [hw_eq]
    exact Submodule.sum_mem M fun i _ ↦ Submodule.smul_mem M (c i) (hbM i)
  have hdim := finrank_span_eq_card hli
  rw [hspan, finrank_top, Fintype.card_fin] at hdim
  exact hdim

/-- Every element $X$ in the semigroup generated by `ex41GenX`, `ex41GenY`, `ex41GenZ` satisfies
$X^2 = 2X - 1$, and `ex41Subalgebra` realizes Example 4.1 with dimension $7 = (3^2 + 3 + 2)/2$. -/
theorem ex41Subalgebra_realizes_ex41 :
    let x : Fin 3 → ex41Subalgebra :=
      ![⟨ex41GenX, Algebra.subset_adjoin (Set.mem_insert _ _)⟩,
        ⟨ex41GenY, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩,
        ⟨ex41GenZ, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _)))⟩]
    ringChar (ZMod 3) ≠ 2 ∧
      (∃ i : Fin 3, x i ≠ 1) ∧
      Algebra.adjoin (ZMod 3) (Set.range x) = ⊤ ∧
      (∀ X ∈ Subsemigroup.closure (Set.range x), X ^ 2 = (2 : ZMod 3) • X - 1) ∧
      Module.finrank (ZMod 3) ex41Subalgebra = (3 ^ 2 + 3 + 2) / 2 := by
  intro x
  refine ⟨by rw [ZMod.ringChar_zmod_n]; decide, ⟨0, fun hx0 ↦ ?_⟩, ?_, ?_, ?_⟩
  · have h01 := congrFun (congrFun (congrArg Subtype.val hx0) 0) 1
    simp [x, ex41GenX] at h01
  · refine top_unique fun w hw_top ↦ ?_
    clear hw_top
    obtain ⟨w, hw⟩ := w
    induction hw using Algebra.adjoin_induction with
    | mem _ hm =>
      rcases hm with rfl | rfl | rfl
      · exact Algebra.subset_adjoin ⟨0, rfl⟩
      · exact Algebra.subset_adjoin ⟨1, rfl⟩
      · exact Algebra.subset_adjoin ⟨2, rfl⟩
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
    | mul _ _ _ _ ih1 ih2 => exact mul_mem ih1 ih2
  · let g1 : Matrix (Fin 7) (Fin 7) (ZMod 3) := ex41GenX - 1
    let g2 : Matrix (Fin 7) (Fin 7) (ZMod 3) := ex41GenY - 1
    let g3 : Matrix (Fin 7) (Fin 7) (ZMod 3) := ex41GenZ - 1
    let g : Fin 6 → Matrix (Fin 7) (Fin 7) (ZMod 3) :=
      ![g1, g2, g3, g1 * g2, g1 * g3, g2 * g3]
    let N : Submodule (ZMod 3) (Matrix (Fin 7) (Fin 7) (ZMod 3)) :=
      Submodule.span (ZMod 3) (Set.range g)
    have hg_sq : ∀ i : Fin 6, g i * g i = 0 := by
      dsimp only [g, g1, g2, g3]; decide
    have hg_anti : ∀ i j : Fin 6, g i * g j + g j * g i = 0 := by
      dsimp only [g, g1, g2, g3]; decide
    have hg_mul_mem : ∀ i j : Fin 6, g i * g j ∈ N := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only
      · exact (hg_sq 0).symm ▸ zero_mem N
      · exact Submodule.subset_span ⟨3, rfl⟩
      · exact Submodule.subset_span ⟨4, rfl⟩
      · have h0 : g 0 * g 3 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 0 * g 4 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 0 * g 5 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h10 : g 1 * g 0 = -(g 0 * g 1) := eq_neg_of_add_eq_zero_right (hg_anti 0 1)
        exact h10.symm ▸ neg_mem (Submodule.subset_span ⟨3, rfl⟩)
      · exact (hg_sq 1).symm ▸ zero_mem N
      · exact Submodule.subset_span ⟨5, rfl⟩
      · have h0 : g 1 * g 3 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 1 * g 4 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 1 * g 5 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h20 : g 2 * g 0 = -(g 0 * g 2) := eq_neg_of_add_eq_zero_right (hg_anti 0 2)
        exact h20.symm ▸ neg_mem (Submodule.subset_span ⟨4, rfl⟩)
      · have h21 : g 2 * g 1 = -(g 1 * g 2) := eq_neg_of_add_eq_zero_right (hg_anti 1 2)
        exact h21.symm ▸ neg_mem (Submodule.subset_span ⟨5, rfl⟩)
      · exact (hg_sq 2).symm ▸ zero_mem N
      · have h0 : g 2 * g 3 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 2 * g 4 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 2 * g 5 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 3 * g 0 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 3 * g 1 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 3 * g 2 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · exact (hg_sq 3).symm ▸ zero_mem N
      · have h0 : g 3 * g 4 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 3 * g 5 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 4 * g 0 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 4 * g 1 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 4 * g 2 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 4 * g 3 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · exact (hg_sq 4).symm ▸ zero_mem N
      · have h0 : g 4 * g 5 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 5 * g 0 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 5 * g 1 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 5 * g 2 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 5 * g 3 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · have h0 : g 5 * g 4 = 0 := by dsimp only [g, g1, g2, g3]; decide
        exact h0.symm ▸ zero_mem N
      · exact (hg_sq 5).symm ▸ zero_mem N
    have hN_mul_mem : ∀ u ∈ N, ∀ w ∈ N, u * w ∈ N := by
      intro u hu w hw
      dsimp only [N] at hu hw ⊢
      induction hu using Submodule.span_induction with
      | mem _ hi =>
        obtain ⟨i, rfl⟩ := hi
        induction hw using Submodule.span_induction with
        | mem _ hj =>
          obtain ⟨j, rfl⟩ := hj
          exact hg_mul_mem i j
        | zero => rw [mul_zero]; exact zero_mem _
        | add a b _ _ iha ihb => rw [mul_add]; exact add_mem iha ihb
        | smul r a _ iha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r iha
      | zero => rw [zero_mul]; exact zero_mem _
      | add a b _ _ iha ihb => rw [add_mul]; exact add_mem iha ihb
      | smul r a _ iha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r iha
    have hN_sq_zero : ∀ u ∈ N, u * u = 0 := by
      intro u hu
      dsimp only [N] at hu
      induction hu using Submodule.span_induction with
      | mem _ hi =>
        obtain ⟨i, rfl⟩ := hi
        exact hg_sq i
      | zero => exact zero_mul 0
      | add a b ha hb iha ihb =>
        have hab : a * b + b * a = 0 := by
          clear iha ihb
          induction ha using Submodule.span_induction with
          | mem _ hi =>
            obtain ⟨i, rfl⟩ := hi
            induction hb using Submodule.span_induction with
            | mem _ hj =>
              obtain ⟨j, rfl⟩ := hj
              exact hg_anti i j
            | zero => simp
            | add c d _ _ ihc ihd =>
              calc g i * (c + d) + (c + d) * g i
                _ = (g i * c + c * g i) + (g i * d + d * g i) := by
                      rw [mul_add, add_mul]; abel
                _ = 0 := by rw [ihc, ihd, add_zero]
            | smul r c _ ihc =>
              calc g i * (r • c) + (r • c) * g i
                _ = r • (g i * c + c * g i) := by
                      rw [mul_smul_comm, smul_mul_assoc, smul_add]
                _ = 0 := by rw [ihc, smul_zero]
          | zero => simp
          | add c d _ _ ihc ihd =>
            calc (c + d) * b + b * (c + d)
              _ = (c * b + b * c) + (d * b + b * d) := by
                    rw [add_mul, mul_add]; abel
              _ = 0 := by rw [ihc, ihd, add_zero]
          | smul r c _ ihc =>
            calc (r • c) * b + b * (r • c)
              _ = r • (c * b + b * c) := by
                    rw [smul_mul_assoc, mul_smul_comm, smul_add]
              _ = 0 := by rw [ihc, smul_zero]
        calc (a + b) * (a + b) = a * a + (a * b + b * a) + b * b := by
              rw [add_mul, mul_add, mul_add]; abel
          _ = 0 := by rw [iha, hab, ihb, add_zero, add_zero]
      | smul r a _ iha =>
        rw [smul_mul_assoc, mul_smul_comm, iha, smul_zero, smul_zero]
    intro X hX
    have hshape : ∃ u ∈ N, (X : Matrix (Fin 7) (Fin 7) (ZMod 3)) = 1 + u := by
      induction hX using Subsemigroup.closure_induction with
      | mem _ hi =>
        obtain ⟨i, rfl⟩ := hi
        fin_cases i <;> dsimp only [x]
        · exact ⟨g 0, Submodule.subset_span ⟨0, rfl⟩, by simp [g, g1]⟩
        · exact ⟨g 1, Submodule.subset_span ⟨1, rfl⟩, by simp [g, g2]⟩
        · exact ⟨g 2, Submodule.subset_span ⟨2, rfl⟩, by simp [g, g3]⟩
      | mul A B _ _ ihA ihB =>
        obtain ⟨u, hu, hAu⟩ := ihA
        obtain ⟨v, hv, hBv⟩ := ihB
        refine ⟨u + v + u * v, add_mem (add_mem hu hv) (hN_mul_mem u hu v hv), ?_⟩
        change (A : Matrix (Fin 7) (Fin 7) (ZMod 3)) *
          (B : Matrix (Fin 7) (Fin 7) (ZMod 3)) = 1 + (u + v + u * v)
        rw [hAu, hBv, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul]
        abel
    obtain ⟨u, hu, hXu⟩ := hshape
    ext1
    change (X : Matrix (Fin 7) (Fin 7) (ZMod 3)) ^ 2 =
      (2 : ZMod 3) • (X : Matrix (Fin 7) (Fin 7) (ZMod 3)) - 1
    rw [hXu, sq, add_mul, mul_add, mul_add, one_mul, mul_one, hN_sq_zero u hu, add_zero,
      smul_add, two_smul (ZMod 3) (1 : Matrix (Fin 7) (Fin 7) (ZMod 3)),
      two_smul (ZMod 3) u, one_mul]
    abel_nf
  · rw [finrank_ex41Subalgebra]; rfl

/-- Verification in Example 4.1 (`polypos.tex`, line 1007): the triple product $x y z$ equals
$1 - x - y - z + x y + x z + y z$, and differs strictly from the printed formula
$1 - x - y - z + x y + x z + y x$ (typographical index in Eq. (44)). -/
theorem ex41_triple_ne_printed_typo :
    ex41GenX * ex41GenY * ex41GenZ =
      1 - ex41GenX - ex41GenY - ex41GenZ +
        ex41GenX * ex41GenY + ex41GenX * ex41GenZ + ex41GenY * ex41GenZ ∧
      ex41GenX * ex41GenY * ex41GenZ ≠
        1 - ex41GenX - ex41GenY - ex41GenZ +
          ex41GenX * ex41GenY + ex41GenX * ex41GenZ + ex41GenY * ex41GenX := by
  exact ⟨ex41GenXYZ_eq, by decide⟩

/-! ### Part 4: Boundary counterexamples for Theorems 4.2 and 4.3 -/

/-- Counterexample showing that Theorem 4.2(i) / Theorem 4.3(i) requires a generator $x_i \neq 1_A$:
over $K = \mathbb{Q}$ and $A = \mathbb{Q}$ with $x = y = 1$, every element of $\langle x, y \rangle
= \{1\}$ satisfies $X^2 = 3X - 2$ with $a = 3 \neq 2$ and $b = -2 \neq -1$. -/
theorem affine_scalar_counterexample :
    ringChar ℚ ≠ 2 ∧
      Nontrivial ℚ ∧
      (3 : ℚ) ≠ 0 ∧ (-2 : ℚ) ≠ 0 ∧
      NonUnitalAlgebra.adjoin ℚ ({(1 : ℚ), 1} : Set ℚ) = ⊤ ∧
      Algebra.adjoin ℚ ({(1 : ℚ), 1} : Set ℚ) = ⊤ ∧
      (∀ X ∈ Subsemigroup.closure ({(1 : ℚ), 1} : Set ℚ),
        X ^ 2 = (3 : ℚ) • X + algebraMap ℚ ℚ (-2)) ∧
      ((3 : ℚ) ≠ 2 ∧ (-2 : ℚ) ≠ -1) := by
  have h1_mem : (1 : ℚ) ∈ NonUnitalAlgebra.adjoin ℚ ({(1 : ℚ), 1} : Set ℚ) :=
    NonUnitalAlgebra.subset_adjoin ℚ (Set.mem_insert _ _)
  refine ⟨by simp, inferInstance, by norm_num, by norm_num, top_unique fun q _ ↦ ?_,
    top_unique fun q _ ↦ ?_, fun X hX ↦ ?_, by norm_num⟩
  · simpa using SMulMemClass.smul_mem q h1_mem
  · exact Subalgebra.algebraMap_mem _ q
  · have h1 : X = 1 := by
      induction hX using Subsemigroup.closure_induction with
      | mem _ hm => rcases hm with rfl | rfl <;> rfl
      | mul _ _ _ _ ih1 ih2 => rw [ih1, ih2, mul_one]
    subst h1; norm_num

/-- Counterexample showing that Theorems 4.2(ii)–(iii) and 4.3(ii)–(iii) only give upper bounds
$\dim_K(A) \le 4$ ($\le (m^2 + m + 2)/2$) rather than equality for arbitrary algebras: in the
$2$-dimensional dual-number algebra $\mathbb{Q}[X]/(X^2)$, the distinct non-scalar generators
$x = 1 + \bar{X}$ and $y = 1 - \bar{X}$ generate the full algebra and satisfy $X^2 = 2X - 1$ on
$\langle x, y \rangle$, yet $\dim_{\mathbb{Q}}(\mathbb{Q}[X]/(X^2)) = 2 < 4$. -/
theorem dualNumbers_quotient_counterexample :
    let R := AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)
    let ε : R := AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial ℚ)
    let x : R := 1 + ε
    let y : R := 1 - ε
    ringChar ℚ ≠ 2 ∧
      (2 : ℚ) ≠ 0 ∧ (-1 : ℚ) ≠ 0 ∧
      x ≠ y ∧
      x ∉ Set.range (algebraMap ℚ R) ∧
      y ∉ Set.range (algebraMap ℚ R) ∧
      NonUnitalAlgebra.adjoin ℚ ({x, y} : Set R) = ⊤ ∧
      Algebra.adjoin ℚ ({x, y} : Set R) = ⊤ ∧
      (∀ X ∈ Subsemigroup.closure ({x, y} : Set R), X ^ 2 = (2 : ℚ) • X + algebraMap ℚ R (-1)) ∧
      Module.finrank ℚ R = 2 ∧
      Module.finrank ℚ R < 4 := by
  intro R ε x y
  have hε2 : ε ^ 2 = 0 := by
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 : Polynomial ℚ)
    simpa [ε] using hr
  have hdeg : (Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 2 := by
    rw [Polynomial.natDegree_X_pow]
  have hf : (Polynomial.X ^ 2 : Polynomial ℚ) ≠ 0 := by simp
  let hpow := AdjoinRoot.powerBasis hf
  have hpow_dim : hpow.dim = 2 := by
    dsimp only [hpow]
    rw [AdjoinRoot.powerBasis_dim hf, hdeg]
  have hdim : Module.finrank ℚ R = 2 := by
    rw [Module.finrank_eq_card_basis hpow.basis, Fintype.card_fin, hpow_dim]
  have hne_one_eps : ε ≠ 0 := by
    have hb1 := hpow.basis.ne_zero ⟨1, by rw [hpow_dim]; omega⟩
    dsimp only [hpow] at hb1
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen hf, pow_one] at hb1
    exact hb1
  have hlin_ind : LinearIndependent ℚ ![1, ε] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have hc' : c 0 • (1 : R) + c 1 • ε = 0 := hc
    have hmul : (c 0 • (1 : R) + c 1 • ε) * ε = 0 := by rw [hc', zero_mul]
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, ← sq, hε2, smul_zero, add_zero] at hmul
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hmul).resolve_right hne_one_eps
    rw [hc0, zero_smul, zero_add] at hc'
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hc').resolve_right hne_one_eps
    fin_cases i
    · exact hc0
    · exact hc1
  have hnot_scalar : ∀ c : ℚ, ∀ s : ℚ, s ≠ 0 → c • 1 + s • ε ∉ Set.range (algebraMap ℚ R) := by
    rintro c s hs ⟨q, hq⟩
    have hlin : (c - q) • (1 : R) + s • ε = 0 := by
      have hq' : algebraMap ℚ R q = q • (1 : R) := Algebra.algebraMap_eq_smul_one q
      calc (c - q) • (1 : R) + s • ε = (c • (1 : R) + s • ε) - algebraMap ℚ R q := by
            rw [hq', sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr hq.symm
    have hcoef := Fintype.linearIndependent_iff.mp hlin_ind ![c - q, s] (by simpa using hlin) 1
    exact hs hcoef
  refine ⟨by simp, by norm_num, by norm_num, fun hxy ↦ ?_, ?_, ?_, ?_, ?_, ?_, hdim, by omega⟩
  · have h2e : (2 : ℚ) • ε = 0 := by
      have hsub : (1 + ε) - (1 - ε) = 0 := sub_eq_zero.mpr hxy
      rw [two_smul]
      linear_combination hsub
    have h1 := Fintype.linearIndependent_iff.mp hlin_ind ![0, 2] (by simpa using h2e) 1
    norm_num at h1
  · simpa [x] using hnot_scalar 1 1 one_ne_zero
  · simpa [y, sub_eq_add_neg, neg_smul] using hnot_scalar 1 (-1) (by norm_num)
  · have hx_mem : x ∈ NonUnitalAlgebra.adjoin ℚ ({x, y} : Set R) :=
      NonUnitalAlgebra.subset_adjoin ℚ (Set.mem_insert _ _)
    have hy_mem : y ∈ NonUnitalAlgebra.adjoin ℚ ({x, y} : Set R) :=
      NonUnitalAlgebra.subset_adjoin ℚ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have h1_eq : (1 : R) = (1 / 2 : ℚ) • (x + y) := by
      have hxy_add : x + y = (2 : ℚ) • (1 : R) := by
        simp only [x, y, two_smul]
        abel
      rw [hxy_add, smul_smul]
      norm_num
    have h1_mem : (1 : R) ∈ NonUnitalAlgebra.adjoin ℚ ({x, y} : Set R) := by
      rw [h1_eq]
      exact SMulMemClass.smul_mem (1 / 2 : ℚ) (add_mem hx_mem hy_mem)
    have hε_mem : ε ∈ NonUnitalAlgebra.adjoin ℚ ({x, y} : Set R) := by
      have h : ε = x - 1 := by simp [x]
      rw [h]
      exact sub_mem hx_mem h1_mem
    have hpow_eps : ∀ k : ℕ, ε ^ (k + 1) ∈ NonUnitalAlgebra.adjoin ℚ ({x, y} : Set R) := by
      rintro (_ | k)
      · simpa using hε_mem
      · have h0 : ε ^ (k + 1 + 1) = 0 := by
          calc ε ^ (k + 1 + 1) = ε ^ 2 * ε ^ k := by ring
            _ = 0 := by rw [hε2, zero_mul]
        rw [h0]
        exact zero_mem _
    refine top_unique fun w hw_top ↦ ?_
    clear hw_top
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add]
      exact add_mem ihp ihq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
        AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc]
      refine SMulMemClass.smul_mem c ?_
      rcases n with _ | n
      · simpa using h1_mem
      · rw [one_mul]
        exact hpow_eps n
  · refine top_unique fun w hw_top ↦ ?_
    clear hw_top
    have hx_mem : x ∈ Algebra.adjoin ℚ ({x, y} : Set R) :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    have hε_mem : ε ∈ Algebra.adjoin ℚ ({x, y} : Set R) := by
      have h : ε = x - 1 := by simp [x]
      rw [h]; exact sub_mem hx_mem (one_mem _)
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add]
      exact add_mem ihp ihq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
        AdjoinRoot.mk_X]
      exact mul_mem (Subalgebra.algebraMap_mem _ c) (pow_mem hε_mem n)
  · intro X hX
    have hshape : ∀ Z ∈ Subsemigroup.closure ({x, y} : Set R), ∃ k : ℤ, Z = 1 + (k : R) * ε := by
      intro Z hZ
      induction hZ using Subsemigroup.closure_induction with
      | mem _ hm =>
        rcases hm with rfl | rfl
        · exact ⟨1, by simp [x]⟩
        · exact ⟨-1, by simp [y, sub_eq_add_neg]⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨ka, rfl⟩ := iha
        obtain ⟨kb, rfl⟩ := ihb
        refine ⟨ka + kb, ?_⟩
        calc (1 + (ka : R) * ε) * (1 + (kb : R) * ε)
          _ = 1 + ((ka + kb : ℤ) : R) * ε + (ka * kb : R) * ε ^ 2 := by push_cast; ring
          _ = 1 + ((ka + kb : ℤ) : R) * ε := by rw [hε2, mul_zero, add_zero]
    obtain ⟨k, rfl⟩ := hshape X hX
    rw [Algebra.algebraMap_eq_smul_one]
    calc (1 + (k : R) * ε) ^ 2
      _ = 1 + 2 * ((k : R) * ε) + (k : R) ^ 2 * ε ^ 2 := by ring
      _ = 1 + 2 * ((k : R) * ε) := by rw [hε2, mul_zero, add_zero]
      _ = (2 : ℚ) • (1 + (k : R) * ε) + (-1 : ℚ) • (1 : R) := by
            simp only [smul_add, neg_smul, one_smul, two_smul, two_mul]; abel

end Papers.arxiv_2512_06125
