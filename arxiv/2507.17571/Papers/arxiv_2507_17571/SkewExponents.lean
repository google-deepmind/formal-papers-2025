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

public import Papers.arxiv_2507_17571.SkewPolynomials

import Mathlib.Basic.Finite.Prod

/-!
# Vanishing Sets, W-Polynomials, and Exponents of Skew Polynomials

This module formalizes right vanishing sets, $\sigma$-algebraic sets, minimal polynomials and their
linear-factor $\sigma$-conjugacy decompositions, Wedderburn (W-)polynomials, $P$-independence, and
right and left exponents of skew polynomials from Section 2.2 of Hassan Ou-azzou, Anna-Lena
Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields*
(`arXiv:2507.17571v2`).

## Main declarations

1. **Right vanishing sets, $\sigma$-algebraic sets, and $\sigma$-conjugacy of minimal polynomials**:
   - `rightVanishingSet`, `vanishingIdeal`, `IsSigmaAlgebraic`, `minimalPolySet`,
     `minimalPolySet_eq_prod_X_sub_C_isSkewConj`,
     `exists_mem_isSkewConj_of_skewEval_minimalPolySet_eq_zero`, and `sigmaRank`.
2. **Wedderburn (W-)polynomials and $P$-independence**:
   - `IsWPolynomial` (`isWPolynomial_iff_isWedderburn`), `IsPDependent`, `IsPIndependent`, and
     `isWPolynomial_minimalPolySet`.
3. **Unique $x^h g$ and $g x^h$ factorizations and right/left exponents**:
   - `coeff_X_pow_mul`, `coeff_mul_X_pow`, `existsUnique_X_pow_mul_coeff_zero_ne_zero`,
     `existsUnique_mul_X_pow_coeff_zero_ne_zero`, `IsRightExponentNonzero`, `IsLeftExponentNonzero`,
     `IsRightExponent`, `IsLeftExponent`, and `exists_isRightExponent_of_finite`.

## Source correspondence

- Definition 2.15 & post-definition minimal-polynomial decomposition (`Version_2.tex:674-693`):
  `rightVanishingSet`, `vanishingIdeal`, `IsSigmaAlgebraic`, `isSigmaAlgebraic_rightVanishingSet`,
  `minimalPolySet`, `minimalPolySet_eq_prod_X_sub_C_isSkewConj`,
  `exists_mem_isSkewConj_of_skewEval_minimalPolySet_eq_zero`, `sigmaRank`.
- Definition 2.16 (`Version_2.tex:694-702`): `IsWPolynomial`, `isWPolynomial_iff_isWedderburn`,
  `IsPDependent`, `IsPIndependent`, `isWPolynomial_minimalPolySet`.
- Definition 2.17 (`Version_2.tex:706-709`): `IsRightExponentNonzero`, `IsLeftExponentNonzero`,
  `existsUnique_X_pow_mul_coeff_zero_ne_zero`, `existsUnique_mul_X_pow_coeff_zero_ne_zero`,
  `IsRightExponent`, `IsLeftExponent`, `exists_isRightExponent_of_finite`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-! ### §2.2 Vanishing sets, W-polynomials, and exponents (Definitions 2.15–2.17) -/

section VanishingAndExponents

variable {k L : Type*} [CommSemiring k] [Field L] [Algebra k L] (σ : L →ₐ[k] L)

/-- The right vanishing set $V(g) = \{a \in L : g(a) = 0\}$ of a skew polynomial
$g \in L[x; \sigma]$. -/
def rightVanishingSet (g : SkewPoly σ) : Set L := {a : L | skewEval a g = 0}

theorem rightVanishingSet_def (g : SkewPoly σ) :
    rightVanishingSet σ g = {a : L | skewEval a g = 0} := rfl

@[simp, grind =]
theorem mem_rightVanishingSet_iff {g : SkewPoly σ} {a : L} :
    a ∈ rightVanishingSet σ g ↔ skewEval a g = 0 := Iff.rfl

/-- The vanishing left ideal $I(A)$ of skew polynomials vanishing at every element of
$A \subseteq L$. -/
def vanishingIdeal (A : Set L) : Ideal (SkewPoly σ) :=
  ⨅ a ∈ A, Ideal.span ({X - C a} : Set (SkewPoly σ))

theorem vanishingIdeal_def (A : Set L) :
    vanishingIdeal σ A = ⨅ a ∈ A, Ideal.span ({X - C a} : Set (SkewPoly σ)) := rfl

theorem mem_vanishingIdeal_iff {A : Set L} {g : SkewPoly σ} :
    g ∈ vanishingIdeal σ A ↔ ∀ a ∈ A, skewEval a g = 0 := by
  simp [vanishingIdeal_def, ← skewEval_eq_zero_iff_mem_span]

/-- A subset $A \subseteq L$ is $\sigma$-algebraic if its vanishing left ideal $I(A)$ is nonzero. -/
def IsSigmaAlgebraic (A : Set L) : Prop := vanishingIdeal σ A ≠ ⊥

theorem isSigmaAlgebraic_def (A : Set L) : IsSigmaAlgebraic σ A ↔ vanishingIdeal σ A ≠ ⊥ := Iff.rfl

/-- For any nonzero skew polynomial $g$, $V(g)$ is $\sigma$-algebraic because $g \in I(V(g))$. -/
theorem isSigmaAlgebraic_rightVanishingSet {g : SkewPoly σ} (hg : g ≠ 0) :
    IsSigmaAlgebraic σ (rightVanishingSet σ g) := fun hbot ↦
  hg ((Submodule.mem_bot _).mp
    (hbot ▸ (mem_vanishingIdeal_iff σ).mpr fun _ ha ↦ ha))

/-- The minimal polynomial $m_A$ of a $\sigma$-algebraic set $A \subseteq L$: the unique monic
generator of the nonzero principal left ideal $I(A)$ (or $0$ if $I(A) = \perp$). -/
def minimalPolySet (A : Set L) : SkewPoly σ := by
  classical
  exact if h : IsSigmaAlgebraic σ A then
    (exists_monic_span_singleton_of_ne_bot h).choose
  else 0

theorem minimalPolySet_monic_and_span {A : Set L} (h : IsSigmaAlgebraic σ A) :
    (minimalPolySet σ A).Monic ∧
      vanishingIdeal σ A = Ideal.span ({minimalPolySet σ A} : Set (SkewPoly σ)) := by
  classical
  dsimp [minimalPolySet]
  simp only [h, ↓reduceDIte]
  exact (exists_monic_span_singleton_of_ne_bot h).choose_spec

theorem rightDvd_minimalPolySet_iff {A : Set L} (h : IsSigmaAlgebraic σ A) (g : SkewPoly σ) :
    TauCeti.OreExtension.RightDvd (minimalPolySet σ A) g ↔ ∀ a ∈ A, skewEval a g = 0 := by
  rw [rightDvd_iff_mem_span, ← (minimalPolySet_monic_and_span σ h).2, mem_vanishingIdeal_iff]

private theorem monic_and_natDegree_prod_X_sub_C (cs : List L) :
    ((cs.map fun c ↦ (X : SkewPoly σ) - C c).prod).Monic ∧
      ((cs.map fun c ↦ (X : SkewPoly σ) - C c).prod).natDegree = cs.length := by
  induction cs with
  | nil => exact ⟨monic_one, by simp⟩
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine ⟨(monic_X_sub_C c).mul ih.1, ?_⟩
    rw [ih.1.natDegree_mul (monic_X_sub_C c).ne_zero, natDegree_X_sub_C, ih.2, add_comm]

/-- For every $\sigma$-algebraic set $A \subseteq L$, the minimal polynomial $m_A$ decomposes as a
product $(x - c_0)(x - c_1) \cdots (x - c_{n - 1})$ of $n = \deg(m_A)$ monic linear skew factors
where each $c_i$ is $\sigma$-conjugate to an element of $A$. -/
theorem minimalPolySet_eq_prod_X_sub_C_isSkewConj {A : Set L} (hA : IsSigmaAlgebraic σ A) :
    ∃ cs : List L, cs.length = (minimalPolySet σ A).natDegree ∧
      (∀ c ∈ cs, ∃ a ∈ A, TauCeti.OreExtension.IsSkewConj σ 0 a c) ∧
      minimalPolySet σ A = (cs.map fun c ↦ X - C c).prod := by
  obtain ⟨hm_monic, hm_span⟩ := minimalPolySet_monic_and_span σ hA
  set m := minimalPolySet σ A
  have hm_van : ∀ a ∈ A, skewEval a m = 0 := by
    rw [← mem_vanishingIdeal_iff, hm_span]
    exact Ideal.mem_span_singleton_self m
  have hstep : ∀ k ≤ m.natDegree, ∃ cs : List L, cs.length = k ∧
      (∀ c ∈ cs, ∃ a ∈ A, TauCeti.OreExtension.IsSkewConj σ 0 a c) ∧
      TauCeti.OreExtension.RightDvd ((cs.map fun c ↦ (X : SkewPoly σ) - C c).prod) m := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), ⟨m, (mul_one m).symm⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨cs, hlen, hcs, Q, hQ⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hP_monic, hP_deg⟩ := monic_and_natDegree_prod_X_sub_C σ cs
      set P : SkewPoly σ := (cs.map fun c ↦ (X : SkewPoly σ) - C c).prod
      have hex : ∃ a ∈ A, skewEval a P ≠ 0 := by
        by_contra hall
        push Not at hall
        have hdvd : TauCeti.OreExtension.RightDvd m P :=
          (rightDvd_minimalPolySet_iff σ hA P).mpr hall
        have hle : m.natDegree ≤ P.natDegree := hdvd.natDegree_le hP_monic.ne_zero
        omega
      obtain ⟨a, haA, hPa⟩ := hex
      let u : Lˣ := Units.mk0 (skewEval a P) hPa
      let c : L := skewConj σ 0 u a
      have hmul_zero : skewEval a (Q * P) = 0 := hQ ▸ hm_van a haA
      rw [skewEval_mul a Q P] at hmul_zero
      split_ifs at hmul_zero with h0
      · exact False.elim (hPa h0)
      · have hcQ : skewEval c Q = 0 := (mul_eq_zero.mp hmul_zero).resolve_right hPa
        obtain ⟨R, hR⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C c Q).mp hcQ
        refine ⟨c :: cs, by simp [hlen], ?_, R, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx_mem
          · exact ⟨a, haA, u, rfl⟩
          · exact hcs x hx_mem
        · simp only [List.map_cons, List.prod_cons]
          rw [hQ, hR, mul_assoc]
  obtain ⟨cs, hlen, hcs, Q, hQ⟩ := hstep m.natDegree (le_refl _)
  obtain ⟨hP_monic, hP_deg⟩ := monic_and_natDegree_prod_X_sub_C σ cs
  refine ⟨cs, hlen, hcs, ?_⟩
  have hQ_ne : Q ≠ 0 := left_ne_zero_of_mul (hQ ▸ hm_monic.ne_zero)
  have hQ_deg : Q.natDegree = 0 := by
    have hd := hP_monic.natDegree_mul hQ_ne
    rw [← hQ, hP_deg, hlen] at hd
    omega
  have hQC := eq_C_coeff_zero_of_natDegree_eq_zero hQ_deg
  have hQ0 : coeff Q 0 = 1 := by
    have hlc := hP_monic.leadingCoeff_mul Q
    rw [← hQ, monic_iff.mp hm_monic, hQC, leadingCoeff_C] at hlc
    exact hlc.symm
  rw [hQ, hQC, hQ0, C_one, one_mul]

private theorem exists_isSkewConj_of_skewEval_prod_X_sub_C_eq_zero (cs : List L) {b : L}
    (hb : skewEval b ((cs.map fun c ↦ (X : SkewPoly σ) - C c).prod) = 0) :
    ∃ c ∈ cs, TauCeti.OreExtension.IsSkewConj σ 0 c b := by
  induction cs with
  | nil =>
    simp only [List.map_nil, List.prod_nil, skewEval_one] at hb
    exact False.elim (one_ne_zero hb)
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons] at hb
    rw [skewEval_mul] at hb
    split_ifs at hb with hP
    · obtain ⟨c', hc', hconj⟩ := ih hP
      exact ⟨c', List.mem_cons_of_mem c hc', hconj⟩
    · have hev : skewEval (skewConj σ 0 (Units.mk0 _ hP) b) ((X : SkewPoly σ) - C c) = 0 :=
        (mul_eq_zero.mp hb).resolve_right hP
      rw [map_sub, skewEval_X, skewEval_C, sub_eq_zero] at hev
      have hbc : TauCeti.OreExtension.IsSkewConj σ 0 b c := ⟨Units.mk0 _ hP, hev⟩
      exact ⟨c, List.mem_cons_self .., hbc.symm⟩

/-- Every right root $b \in L$ of the minimal polynomial $m_A$ of a $\sigma$-algebraic set
$A \subseteq L$ is $\sigma$-conjugate to some element of $A$. -/
theorem exists_mem_isSkewConj_of_skewEval_minimalPolySet_eq_zero {A : Set L}
    (hA : IsSigmaAlgebraic σ A) {b : L} (hb : skewEval b (minimalPolySet σ A) = 0) :
    ∃ a ∈ A, TauCeti.OreExtension.IsSkewConj σ 0 a b := by
  obtain ⟨cs, _, hcs, hm_eq⟩ := minimalPolySet_eq_prod_X_sub_C_isSkewConj σ hA
  rw [hm_eq] at hb
  obtain ⟨c, hc_mem, hcb⟩ := exists_isSkewConj_of_skewEval_prod_X_sub_C_eq_zero σ cs hb
  obtain ⟨a, haA, hac⟩ := hcs c hc_mem
  exact ⟨a, haA, hac.trans hcb⟩

/-- The $\sigma$-rank $\mathrm{rank}(A) := \deg(m_A)$ of a subset $A \subseteq L$. -/
def sigmaRank (A : Set L) : ℕ := (minimalPolySet σ A).natDegree

theorem sigmaRank_def (A : Set L) : sigmaRank σ A = (minimalPolySet σ A).natDegree := rfl

/-- A monic skew polynomial $g \in L[x; \sigma]$ is a W-polynomial if the minimal polynomial of its
right vanishing set $V(g)$ is $g$ itself. -/
def IsWPolynomial (g : SkewPoly σ) : Prop :=
  g.Monic ∧ minimalPolySet σ (rightVanishingSet σ g) = g

theorem isWPolynomial_def (g : SkewPoly σ) :
    IsWPolynomial σ g ↔ g.Monic ∧ minimalPolySet σ (rightVanishingSet σ g) = g := Iff.rfl

/-- Equivalence between `IsWPolynomial` and `TauCeti.OreExtension.IsWedderburn`. -/
theorem isWPolynomial_iff_isWedderburn (g : SkewPoly σ) :
    IsWPolynomial σ g ↔ TauCeti.OreExtension.IsWedderburn g := by
  rw [isWPolynomial_def, isWedderburn_def]
  constructor
  · rintro ⟨hg_mon, hmin⟩
    refine ⟨hg_mon, ?_⟩
    have hV := isSigmaAlgebraic_rightVanishingSet σ hg_mon.ne_zero
    have hspan := (minimalPolySet_monic_and_span σ hV).2
    rw [hmin, vanishingIdeal_def] at hspan
    exact hspan.symm
  · rintro ⟨hg_mon, hspan⟩
    refine ⟨hg_mon, ?_⟩
    have hV := isSigmaAlgebraic_rightVanishingSet σ hg_mon.ne_zero
    obtain ⟨hmon_m, hspan_m⟩ := minimalPolySet_monic_and_span σ hV
    rw [vanishingIdeal_def] at hspan_m
    exact eq_of_monic_span_singleton_eq hmon_m hg_mon (hspan_m.symm.trans hspan.symm)

/-- An element $a \in L$ is $P$-dependent on $A \subseteq L$ if $g(a) = 0$ for every
$g \in I(A)$. -/
def IsPDependent (A : Set L) (a : L) : Prop :=
  ∀ g ∈ vanishingIdeal σ A, skewEval a g = 0

theorem isPDependent_def (A : Set L) (a : L) :
    IsPDependent σ A a ↔ ∀ g ∈ vanishingIdeal σ A, skewEval a g = 0 := Iff.rfl

/-- A subset $A \subseteq L$ is $P$-independent if it is $\sigma$-algebraic and no $b \in A$ is
$P$-dependent on $A \setminus \{b\}$. -/
def IsPIndependent (A : Set L) : Prop :=
  IsSigmaAlgebraic σ A ∧ ∀ b ∈ A, ¬ IsPDependent σ (A \ {b}) b

theorem isPIndependent_def (A : Set L) :
    IsPIndependent σ A ↔ IsSigmaAlgebraic σ A ∧ ∀ b ∈ A, ¬ IsPDependent σ (A \ {b}) b := Iff.rfl

/-- For every $\sigma$-algebraic set $A \subseteq L$ (in particular, every $P$-independent set),
its minimal polynomial $m_A$ is a W-polynomial. -/
theorem isWPolynomial_minimalPolySet {A : Set L} (hA : IsSigmaAlgebraic σ A) :
    IsWPolynomial σ (minimalPolySet σ A) := by
  obtain ⟨hmon, hspan⟩ := minimalPolySet_monic_and_span σ hA
  refine ⟨hmon, ?_⟩
  have hV : vanishingIdeal σ (rightVanishingSet σ (minimalPolySet σ A)) =
      Ideal.span ({minimalPolySet σ A} : Set (SkewPoly σ)) := by
    refine le_antisymm ?_ ?_
    · intro g hg
      rw [mem_vanishingIdeal_iff] at hg
      rw [← hspan, mem_vanishingIdeal_iff]
      intro a ha
      refine hg a ?_
      have hm : minimalPolySet σ A ∈ vanishingIdeal σ A :=
        hspan ▸ Ideal.mem_span_singleton_self _
      exact (mem_vanishingIdeal_iff σ).mp hm a ha
    · rw [Ideal.span_le]
      rintro _ ⟨rfl⟩
      exact (mem_vanishingIdeal_iff σ).mpr fun a ha ↦ ha
  have hVA : IsSigmaAlgebraic σ (rightVanishingSet σ (minimalPolySet σ A)) :=
    isSigmaAlgebraic_rightVanishingSet σ hmon.ne_zero
  obtain ⟨hmonV, hspanV⟩ := minimalPolySet_monic_and_span σ hVA
  exact eq_of_monic_span_singleton_eq hmonV hmon (hspanV.symm.trans hV)

/-- For a skew polynomial $f$ with nonzero constant term, $e > 0$ is its right exponent if $e$ is
the least positive integer with $f \mid_r x^e - 1$. -/
def IsRightExponentNonzero (f : SkewPoly σ) (e : ℕ) : Prop :=
  0 < e ∧ TauCeti.OreExtension.RightDvd f (X ^ e - 1) ∧
    ∀ d : ℕ, 0 < d → TauCeti.OreExtension.RightDvd f (X ^ d - 1) → e ≤ d

theorem isRightExponentNonzero_def (f : SkewPoly σ) (e : ℕ) :
    IsRightExponentNonzero σ f e ↔
      0 < e ∧ TauCeti.OreExtension.RightDvd f (X ^ e - 1) ∧
        ∀ d : ℕ, 0 < d → TauCeti.OreExtension.RightDvd f (X ^ d - 1) → e ≤ d := Iff.rfl

/-- For a skew polynomial $f$ with nonzero constant term, $e > 0$ is its left exponent if $e$ is
the least positive integer with $f \mid_l x^e - 1$. -/
def IsLeftExponentNonzero (f : SkewPoly σ) (e : ℕ) : Prop :=
  0 < e ∧ TauCeti.OreExtension.LeftDvd f (X ^ e - 1) ∧
    ∀ d : ℕ, 0 < d → TauCeti.OreExtension.LeftDvd f (X ^ d - 1) → e ≤ d

theorem isLeftExponentNonzero_def (f : SkewPoly σ) (e : ℕ) :
    IsLeftExponentNonzero σ f e ↔
      0 < e ∧ TauCeti.OreExtension.LeftDvd f (X ^ e - 1) ∧
        ∀ d : ℕ, 0 < d → TauCeti.OreExtension.LeftDvd f (X ^ d - 1) → e ≤ d := Iff.rfl

@[scoped simp, scoped grind =]
theorem coeff_X_pow_mul (h : ℕ) (g : SkewPoly σ) (j : ℕ) :
    coeff ((X : SkewPoly σ) ^ h * g) j =
      if j < h then 0 else (σ : L → L)^[h] (coeff g (j - h)) := by
  rw [coeff_mul_zero_derivation,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun m n ↦
      coeff ((X : SkewPoly σ) ^ h) m * (σ : L → L)^[m] (coeff g n)]
  by_cases hj : j < h
  · rw [ite_eq_left hj]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_range_succ_iff] at hb
    rw [coeff_X_pow, ite_eq_right fun he ↦ by omega, zero_mul]
  · rw [ite_eq_right hj, Finset.sum_eq_single h]
    · simp
    · intro b _ hbh
      rw [coeff_X_pow, ite_eq_right fun he ↦ hbh he.symm, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range_succ_iff.mpr (Nat.le_of_not_lt hj)) hnot

@[scoped simp, scoped grind =]
theorem coeff_mul_X_pow (g : SkewPoly σ) (h j : ℕ) :
    coeff (g * (X : SkewPoly σ) ^ h) j = if j < h then 0 else coeff g (j - h) := by
  rw [coeff_mul_zero_derivation,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun m n ↦
      coeff g m * (σ : L → L)^[m] (coeff ((X : SkewPoly σ) ^ h) n)]
  by_cases hj : j < h
  · rw [ite_eq_left hj]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_range_succ_iff] at hb
    rw [coeff_X_pow, ite_eq_right fun he ↦ by omega, iterate_map_zero, mul_zero]
  · rw [ite_eq_right hj, Finset.sum_eq_single (j - h)]
    · have hsub : j - (j - h) = h := by omega
      simp [hsub]
    · intro b hb hbh
      rw [Finset.mem_range_succ_iff] at hb
      have hne : h ≠ j - b := by omega
      rw [coeff_X_pow, ite_eq_right hne, iterate_map_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range_succ_iff.mpr (Nat.sub_le j h)) hnot

private theorem X_pow_mul_ne_zero (h : ℕ) {r : SkewPoly σ} (hr : r ≠ 0) :
    (X : SkewPoly σ) ^ h * r ≠ 0 := by
  intro heq
  have hlc : coeff ((X : SkewPoly σ) ^ h * r) (h + r.natDegree) = 0 := by rw [heq, coeff_zero]
  rw [coeff_X_pow_mul, ite_eq_right (by omega), Nat.add_sub_cancel_left] at hlc
  have hiter_inj : Function.Injective ((σ : L → L)^[h]) := σ.toRingHom.injective.iterate h
  have hlc0 : coeff r r.natDegree = 0 := hiter_inj (hlc.trans (iterate_map_zero _ _).symm)
  rw [← leadingCoeff_def] at hlc0
  exact leadingCoeff_eq_zero.not.mpr hr hlc0

private theorem mul_X_pow_ne_zero {r : SkewPoly σ} (hr : r ≠ 0) (h : ℕ) :
    r * (X : SkewPoly σ) ^ h ≠ 0 := by
  intro heq
  have hlc : coeff (r * (X : SkewPoly σ) ^ h) (h + r.natDegree) = 0 := by rw [heq, coeff_zero]
  rw [coeff_mul_X_pow, ite_eq_right (by omega), Nat.add_sub_cancel_left] at hlc
  rw [← leadingCoeff_def] at hlc
  exact leadingCoeff_eq_zero.not.mpr hr hlc

/-- When $\sigma$ is surjective, every nonzero $f \in L[x; \sigma]$ factors uniquely as
$f = x^h g$ with $h \in \mathbb{N}$ and $g(0) \ne 0$. -/
theorem existsUnique_X_pow_mul_coeff_zero_ne_zero (hσ : Function.Surjective σ)
    {f : SkewPoly σ} (hf : f ≠ 0) :
    ∃! hg : ℕ × SkewPoly σ, coeff hg.2 0 ≠ 0 ∧ f = X ^ hg.1 * hg.2 := by
  suffices ∀ d (p : SkewPoly σ), p.natDegree = d → p ≠ 0 →
      ∃ hg : ℕ × SkewPoly σ, coeff hg.2 0 ≠ 0 ∧ p = X ^ hg.1 * hg.2 by
    obtain ⟨⟨h, g⟩, hg0, hfg⟩ := this f.natDegree f rfl hf
    refine ⟨(h, g), ⟨hg0, hfg⟩, ?_⟩
    rintro ⟨h', g'⟩ ⟨hg'0, hfg'⟩
    have hiter_inj : ∀ m, Function.Injective ((σ : L → L)^[m]) :=
      fun m ↦ σ.toRingHom.injective.iterate m
    have hcoeff_g : coeff (X ^ h * g) h ≠ 0 := by
      rw [coeff_X_pow_mul, ite_eq_right (lt_irrefl h), Nat.sub_self]
      exact fun h0 ↦ hg0 (hiter_inj h (h0.trans (iterate_map_zero _ _).symm))
    have hcoeff_g' : coeff (X ^ h' * g') h' ≠ 0 := by
      rw [coeff_X_pow_mul, ite_eq_right (lt_irrefl h'), Nat.sub_self]
      exact fun h0 ↦ hg'0 (hiter_inj h' (h0.trans (iterate_map_zero _ _).symm))
    have hh' : h = h' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : coeff (X ^ h' * g') h = 0 := by rw [coeff_X_pow_mul, ite_eq_left hlt]
        rw [← hfg', hfg] at h0; exact hcoeff_g h0
      · have h0 : coeff (X ^ h * g) h' = 0 := by rw [coeff_X_pow_mul, ite_eq_left hgt]
        rw [← hfg, hfg'] at h0; exact hcoeff_g' h0
    subst hh'
    have heq : X ^ h * (g - g') = 0 := by rw [mul_sub, ← hfg, ← hfg', sub_self]
    have hgg' : g = g' := by
      by_contra hne
      exact X_pow_mul_ne_zero σ h (sub_ne_zero.mpr hne) heq
    exact Prod.ext rfl hgg'.symm
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hpd hp0
    by_cases hp_zero : coeff p 0 = 0
    · have hp_deg_pos : 0 < p.natDegree := by
        by_contra hle0
        have hd0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle0)
        have hpC := eq_C_coeff_zero_of_natDegree_eq_zero hd0
        rw [hp_zero, map_zero] at hpC; exact hp0 hpC
      choose σinv hσinv using hσ
      let q : SkewPoly σ := ∑ i ∈ Finset.range p.natDegree, monomial i (σinv (coeff p (i + 1)))
      have hXq : (X : SkewPoly σ) * q = p := by
        ext j
        rw [← pow_one (X : SkewPoly σ), coeff_X_pow_mul]
        rcases j with _ | j
        · simp [hp_zero]
        · rw [ite_eq_right (by omega), Function.iterate_one, Nat.add_sub_cancel]
          dsimp [q]; rw [finsetSum_coeff]
          by_cases hj : j < p.natDegree
          · rw [Finset.sum_eq_single j]
            · simp [hσinv]
            · intro i _ hij
              rw [coeff_monomial, ite_eq_right fun h ↦ (hij h).elim]
            · intro hjnot; exact absurd (Finset.mem_range.mpr hj) hjnot
          · rw [Finset.sum_eq_zero fun i hi ↦ ?_, map_zero]
            · have hj1 : p.natDegree < j + 1 := by omega
              exact (coeff_eq_zero_of_natDegree_lt hj1).symm
            · rw [Finset.mem_range] at hi
              rw [coeff_monomial, ite_eq_right fun h ↦ by omega]
      have hq_ne : q ≠ 0 := by
        intro hq0; rw [hq0, mul_zero] at hXq; exact hp0 hXq.symm
      have hq_deg : q.natDegree < p.natDegree := by
        refine Nat.lt_of_le_of_lt (natDegree_le_iff.mpr fun j hj ↦ ?_)
          (Nat.sub_lt hp_deg_pos Nat.one_pos)
        dsimp [q]; rw [finsetSum_coeff]
        exact Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_range] at hi
          rw [coeff_monomial, ite_eq_right fun h ↦ by omega]
      obtain ⟨⟨h, g⟩, hg0, hqg⟩ := ih q.natDegree (hpd ▸ hq_deg) q rfl hq_ne
      refine ⟨(h + 1, g), hg0, ?_⟩
      rw [← hXq, hqg, ← mul_assoc, pow_succ']
    · exact ⟨(0, p), hp_zero, by simp⟩

/-- Every nonzero $f \in L[x; \sigma]$ factors uniquely as $f = g x^h$ with $h \in \mathbb{N}$ and
$g(0) \ne 0$. -/
theorem existsUnique_mul_X_pow_coeff_zero_ne_zero {f : SkewPoly σ} (hf : f ≠ 0) :
    ∃! hg : ℕ × SkewPoly σ, coeff hg.2 0 ≠ 0 ∧ f = hg.2 * X ^ hg.1 := by
  suffices ∀ d (p : SkewPoly σ), p.natDegree = d → p ≠ 0 →
      ∃ hg : ℕ × SkewPoly σ, coeff hg.2 0 ≠ 0 ∧ p = hg.2 * X ^ hg.1 by
    obtain ⟨⟨h, g⟩, hg0, hfg⟩ := this f.natDegree f rfl hf
    refine ⟨(h, g), ⟨hg0, hfg⟩, ?_⟩
    rintro ⟨h', g'⟩ ⟨hg'0, hfg'⟩
    have hcoeff_g : coeff (g * X ^ h) h ≠ 0 := by
      rw [coeff_mul_X_pow, ite_eq_right (lt_irrefl h), Nat.sub_self]; exact hg0
    have hcoeff_g' : coeff (g' * X ^ h') h' ≠ 0 := by
      rw [coeff_mul_X_pow, ite_eq_right (lt_irrefl h'), Nat.sub_self]; exact hg'0
    have hh' : h = h' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : coeff (g' * X ^ h') h = 0 := by rw [coeff_mul_X_pow, ite_eq_left hlt]
        rw [← hfg', hfg] at h0; exact hcoeff_g h0
      · have h0 : coeff (g * X ^ h) h' = 0 := by rw [coeff_mul_X_pow, ite_eq_left hgt]
        rw [← hfg, hfg'] at h0; exact hcoeff_g' h0
    subst hh'
    have heq : (g - g') * X ^ h = 0 := by rw [sub_mul, ← hfg, ← hfg', sub_self]
    have hgg' : g = g' := by
      by_contra hne
      exact mul_X_pow_ne_zero σ (sub_ne_zero.mpr hne) h heq
    exact Prod.ext rfl hgg'.symm
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hpd hp0
    by_cases hp_zero : coeff p 0 = 0
    · have hp_deg_pos : 0 < p.natDegree := by
        by_contra hle0
        have hd0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle0)
        have hpC := eq_C_coeff_zero_of_natDegree_eq_zero hd0
        rw [hp_zero, map_zero] at hpC; exact hp0 hpC
      let q : SkewPoly σ := ∑ i ∈ Finset.range p.natDegree, monomial i (coeff p (i + 1))
      have hqX : q * (X : SkewPoly σ) = p := by
        ext j
        rw [← pow_one (X : SkewPoly σ), coeff_mul_X_pow]
        rcases j with _ | j
        · simp [hp_zero]
        · rw [ite_eq_right (by omega), Nat.add_sub_cancel]
          dsimp [q]; rw [finsetSum_coeff]
          by_cases hj : j < p.natDegree
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij
              rw [coeff_monomial, ite_eq_right fun h ↦ (hij h).elim]
            · intro hjnot; exact absurd (Finset.mem_range.mpr hj) hjnot
          · rw [Finset.sum_eq_zero fun i hi ↦ ?_]
            · have hj1 : p.natDegree < j + 1 := by omega
              exact (coeff_eq_zero_of_natDegree_lt hj1).symm
            · rw [Finset.mem_range] at hi
              rw [coeff_monomial, ite_eq_right fun h ↦ by omega]
      have hq_ne : q ≠ 0 := by
        intro hq0; rw [hq0, zero_mul] at hqX; exact hp0 hqX.symm
      have hq_deg : q.natDegree < p.natDegree := by
        refine Nat.lt_of_le_of_lt (natDegree_le_iff.mpr fun j hj ↦ ?_)
          (Nat.sub_lt hp_deg_pos Nat.one_pos)
        dsimp [q]; rw [finsetSum_coeff]
        exact Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_range] at hi
          rw [coeff_monomial, ite_eq_right fun h ↦ by omega]
      obtain ⟨⟨h, g⟩, hg0, hqg⟩ := ih q.natDegree (hpd ▸ hq_deg) q rfl hq_ne
      refine ⟨(h + 1, g), hg0, ?_⟩
      rw [← hqX, hqg, mul_assoc, ← pow_succ]
    · exact ⟨(0, p), hp_zero, by simp⟩

/-- A nonzero skew polynomial $f = x^h g$ ($g(0) \ne 0$) has right exponent $e$ if $e$ is the
least positive integer such that $g \mid_r x^e - 1$. -/
def IsRightExponent (f : SkewPoly σ) (e : ℕ) : Prop :=
  ∃ (h : ℕ) (g : SkewPoly σ), coeff g 0 ≠ 0 ∧ f = X ^ h * g ∧ IsRightExponentNonzero σ g e

theorem isRightExponent_def (f : SkewPoly σ) (e : ℕ) :
    IsRightExponent σ f e ↔
      ∃ (h : ℕ) (g : SkewPoly σ), coeff g 0 ≠ 0 ∧ f = X ^ h * g ∧
        IsRightExponentNonzero σ g e := Iff.rfl

/-- When $f(0) \ne 0$, `IsRightExponent σ f e` simplifies directly to
`IsRightExponentNonzero σ f e`. -/
theorem isRightExponent_iff_of_coeff_zero_ne_zero {f : SkewPoly σ} (hf0 : coeff f 0 ≠ 0)
    (e : ℕ) :
    IsRightExponent σ f e ↔ IsRightExponentNonzero σ f e := by
  constructor
  · rintro ⟨h, g, _, rfl, hge⟩
    rcases h with _ | h
    · simpa using hge
    · exfalso; apply hf0
      rw [coeff_X_pow_mul, ite_eq_left (Nat.succ_pos h)]
  · intro he
    exact ⟨0, f, hf0, by simp, he⟩

/-- A nonzero skew polynomial $f = g x^h$ ($g(0) \ne 0$) has left exponent $e$ if $e$ is the
least positive integer such that $g \mid_l x^e - 1$. -/
def IsLeftExponent (f : SkewPoly σ) (e : ℕ) : Prop :=
  ∃ (h : ℕ) (g : SkewPoly σ), coeff g 0 ≠ 0 ∧ f = g * X ^ h ∧ IsLeftExponentNonzero σ g e

theorem isLeftExponent_def (f : SkewPoly σ) (e : ℕ) :
    IsLeftExponent σ f e ↔
      ∃ (h : ℕ) (g : SkewPoly σ), coeff g 0 ≠ 0 ∧ f = g * X ^ h ∧
        IsLeftExponentNonzero σ g e := Iff.rfl

theorem isLeftExponent_iff_of_coeff_zero_ne_zero {f : SkewPoly σ} (hf0 : coeff f 0 ≠ 0) (e : ℕ) :
    IsLeftExponent σ f e ↔ IsLeftExponentNonzero σ f e := by
  constructor
  · rintro ⟨h, g, _, rfl, hge⟩
    rcases h with _ | h
    · simpa using hge
    · exfalso; apply hf0
      rw [coeff_mul_X_pow, ite_eq_left (Nat.succ_pos h)]
  · intro he
    exact ⟨0, f, hf0, by simp, he⟩

/-- If $L$ is finite and $f \in L[x; \sigma]$ satisfies $f(0) \ne 0$, there exists a unique right
exponent $e > 0$ of $f$. -/
theorem exists_isRightExponent_of_finite [Finite L] {f : SkewPoly σ} (hf0 : coeff f 0 ≠ 0) :
    ∃! e : ℕ, IsRightExponent σ f e := by
  classical
  have hf_ne : f ≠ 0 := fun h ↦ hf0 (by rw [h, coeff_zero])
  have : Finite (SkewPoly σ ⧸ Ideal.span ({f} : Set (SkewPoly σ))) :=
    Finite.of_equiv _ (quotSpanEquivFin hf_ne).toEquiv.symm
  obtain ⟨a, b, hab_ne, hab_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun m : ℕ ↦ (Submodule.Quotient.mk ((X : SkewPoly σ) ^ m) :
        SkewPoly σ ⧸ Ideal.span ({f} : Set (SkewPoly σ))))
  wlog hlt : a < b generalizing a b
  · exact this b a hab_ne.symm hab_eq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab_ne.symm)
  have hmem : (X : SkewPoly σ) ^ a * (X ^ (b - a) - 1) ∈ Ideal.span ({f} : Set (SkewPoly σ)) := by
    have hsub : (X : SkewPoly σ) ^ b - X ^ a = X ^ a * (X ^ (b - a) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [← hsub, ← Submodule.Quotient.eq]
    exact hab_eq.symm
  have hσ_surj : Function.Surjective σ :=
    (Finite.injective_iff_bijective.mp σ.toRingHom.injective).2
  have hcancel : ∀ k (p : SkewPoly σ),
      (X : SkewPoly σ) ^ k * p ∈ Ideal.span ({f} : Set (SkewPoly σ)) →
        p ∈ Ideal.span ({f} : Set (SkewPoly σ)) := by
    intro k
    induction k with
    | zero => intro p hp; simpa using hp
    | succ k ih =>
      intro p hp
      apply ih
      have hXp : X * ((X : SkewPoly σ) ^ k * p) ∈ Ideal.span ({f} : Set (SkewPoly σ)) := by
        rwa [← mul_assoc, ← pow_succ']
      rw [← rightDvd_iff_mem_span] at hXp ⊢
      rcases hXp with ⟨q, hq⟩
      have hq0 : coeff q 0 = 0 := by
        have h0 : coeff (X * (X ^ k * p)) 0 = coeff (q * f) 0 := congrArg (fun r ↦ coeff r 0) hq
        have hX0 : coeff ((X : SkewPoly σ) ^ 1 * (X ^ k * p)) 0 = 0 := by
          rw [coeff_X_pow_mul, ite_eq_left Nat.zero_lt_one]
        rw [pow_one] at hX0
        have hqf0 : coeff (q * f) 0 = coeff q 0 * coeff f 0 := by
          rw [coeff_mul_zero_derivation]
          simp
        rw [hX0, hqf0] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_right hf0
      by_cases hq_ne : q = 0
      · subst hq_ne; rw [zero_mul] at hq
        have hpk0 : (X : SkewPoly σ) ^ k * p = 0 :=
          (mul_eq_zero.mp hq).resolve_left (monic_X (σ := σ) (δ := 0)).ne_zero
        exact hpk0 ▸ rightDvd_zero f
      · obtain ⟨⟨m, q'⟩, ⟨hq'0, hqq'⟩, _⟩ :=
          existsUnique_X_pow_mul_coeff_zero_ne_zero σ hσ_surj hq_ne
        rcases m with _ | m
        · exfalso; apply hq'0
          rw [hqq', pow_zero, one_mul] at hq0
          exact hq0
        · rw [hqq', pow_succ', mul_assoc, mul_assoc] at hq
          have heq := mul_left_cancel₀ (monic_X (σ := σ) (δ := 0)).ne_zero hq
          exact ⟨X ^ m * q', by rw [mul_assoc]; exact heq⟩
  have hex : ∃ d : ℕ, 0 < d ∧ TauCeti.OreExtension.RightDvd f (X ^ d - 1) :=
    ⟨b - a, Nat.sub_pos_of_lt hlt, rightDvd_iff_mem_span.mpr (hcancel a _ hmem)⟩
  let e := Nat.find hex
  have he_spec := Nat.find_spec hex
  have he_min : ∀ d, 0 < d → TauCeti.OreExtension.RightDvd f (X ^ d - 1) → e ≤ d :=
    fun d hd1 hd2 ↦ Nat.find_min' hex ⟨hd1, hd2⟩
  refine ⟨e, (isRightExponent_iff_of_coeff_zero_ne_zero σ hf0 e).mpr
    ⟨he_spec.1, he_spec.2, he_min⟩, fun e' he' ↦ ?_⟩
  dsimp only at he'
  rw [isRightExponent_iff_of_coeff_zero_ne_zero σ hf0] at he'
  exact le_antisymm (he'.2.2 e he_spec.1 he_spec.2) (he_min e' he'.1 he'.2.1)

end VanishingAndExponents

end Papers.arxiv_2507_17571
