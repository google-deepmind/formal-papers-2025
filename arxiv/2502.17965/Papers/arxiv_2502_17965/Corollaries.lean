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

/-!
# Semiprime, Prime, and Prime-Ideal Corollaries of the Vukman Commuting Theorem

This module formalizes the semiprime, prime, and prime-ideal corollaries deduced from the
semiprime-ideal Vukman commuting derivation theorem in Section 2 of Sandhu and Rehman
(`arXiv:2502.17965v3`, 2025-11-26), together with a characteristic-$0$ sharpness witness on
$\mathbb{Q} \times M_2(\mathbb{Q})$.

Starting from `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_lie_mem'` and the
prime-ideal dichotomy and semiprime centrality results in
`PaperLib.RingTheory.Derivation.RingDerivation.Posner`, we establish:

1. **Semiprime ideal-commuting and global centrality**: on a $2$-torsion-free semiprime ring $R$,
   any derivation $d$ for which $x \mapsto \lbrack d(x), x \rbrack$ is commuting on a two-sided
   ideal $I$ is itself commuting on $I$ and maps $I$ into $Z(R)$ (hence maps all of $R$ into $Z(R)$
   when $x \mapsto \lbrack d(x), x \rbrack$ is commuting on `Set.univ`), while a proper nonzero
   ideal $I \subsetneq R$ need not force $d(R) \subseteq Z(R)$.
2. **Vukman's theorem on noncommutative prime rings**: on a noncommutative prime ring of
   characteristic different from $2$ (and more generally on a possibly non-unital noncommutative
   prime ring with $2R \neq \{0\}$), any derivation $d$ whose commutator map
   $x \mapsto \lbrack d(x), x \rbrack$ is commuting on $R$ vanishes identically.
3. **Prime-ideal Engel dichotomy**: for a prime two-sided ideal $P$ of a ring $R$ with
   $\mathrm{char}(R / P) \neq 2$ (or $2R \not\subseteq P$ in the possibly non-unital setting), if
   $\lbrack \lbrack d(x), x \rbrack, x \rbrack \in P$ for all $x \in R$, then either
   $d(R) \subseteq P$ or $R / P$ is commutative.

## Main declarations

- `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn`: on a
  $2$-torsion-free semiprime ring $R$, if $x \mapsto \lbrack d(x), x \rbrack$ is commuting on a
  two-sided ideal $I$, then $d$ is commuting on $I$ and $d(I) \subseteq Z(R)$.
- `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn_univ`: global
  specialization on `Set.univ` yielding $d(R) \subseteq Z(R)$.
- `Papers.arxiv_2502_17965.exists_lie_isCommutingOn_ideal_not_apply_mem_center`:
  characteristic-$0$ witness on $\mathbb{Q} \times M_2(\mathbb{Q})$ with $I \neq \bot$ where
  $x \mapsto \lbrack d(x), x \rbrack$ is commuting on $I$ yet $d(R) \not\subseteq Z(R)$.
- `Papers.arxiv_2502_17965.eq_zero_of_lie_isCommutingOn_univ`,
  `Papers.arxiv_2502_17965.eq_zero_of_lie_isCommutingOn_univ_nonUnital`: Vukman's theorem on
  unital and possibly non-unital noncommutative prime rings.
- `Papers.arxiv_2502_17965.forall_apply_mem_or_mul_comm_quotient_of_forall_lie_lie_mem`,
  `Papers.arxiv_2502_17965.forall_apply_mem_or_mul_comm_quotient_of_forall_lie_lie_mem_nonUnital`:
  prime-ideal dichotomy under $\lbrack \lbrack d(x), x \rbrack, x \rbrack \in P$ on unital and
  possibly non-unital rings.

## Source correspondence

- `arXiv:2502.17965v3`, Corollary 2.2 (`arXiv.tex`, lines 194--196):
  `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn`,
  `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn_univ`,
  `Papers.arxiv_2502_17965.exists_lie_isCommutingOn_ideal_not_apply_mem_center`.
- `arXiv:2502.17965v3`, Corollary 2.3 (`arXiv.tex`, lines 216--218):
  `Papers.arxiv_2502_17965.eq_zero_of_lie_isCommutingOn_univ`,
  `Papers.arxiv_2502_17965.eq_zero_of_lie_isCommutingOn_univ_nonUnital`.
- `arXiv:2502.17965v3`, Corollary 2.4 (`arXiv.tex`, lines 224--229):
  `Papers.arxiv_2502_17965.forall_apply_mem_or_mul_comm_quotient_of_forall_lie_lie_mem`,
  `Papers.arxiv_2502_17965.forall_apply_mem_or_mul_comm_quotient_of_forall_lie_lie_mem_nonUnital`.

## Formalization notes

- **Statement discrepancy on the image of $d$ for proper ideals in Corollary 2.2**: At
  `arXiv.tex` lines 194--196, Corollary 2.2 concludes that if $d$ is a derivation of a semiprime
  ring $R$ with $\mathrm{char}(R) \neq 2$ and $x \mapsto \lbrack d(x), x \rbrack$ is commuting on a
  nonzero ideal $I$, then $d$ is commuting on $I$ "and hence maps $R$ into $Z(R)$". When
  $I \neq \top$, a derivation commuting on $I$ maps $I$ into $Z(R)$ rather than all of $R$: on the
  characteristic-$0$, $2$-torsion-free unital semiprime ring
  $R = \mathbb{Q} \times M_2(\mathbb{Q})$ with nonzero ideal
  $I = \mathbb{Q} \times \{0\}$ and inner derivation $d = \mathrm{ad}_{(0, E_{0,1})}$, $d$ vanishes
  on $I$ (so $x \mapsto \lbrack d(x), x \rbrack$ is commuting on $I$), whereas
  $d(0, E_{1,0}) = (0, E_{1,1} - E_{0,0}) \notin Z(R)$
  (`Papers.arxiv_2502_17965.exists_lie_isCommutingOn_ideal_not_apply_mem_center`). We formalize
  both the sharp ideal-level conclusion $d(I) \subseteq Z(R)$ (without needing $I \neq \bot$) in
  `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn` and the
  global $I = \top$ specialization $d(R) \subseteq Z(R)$ in
  `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn_univ`,
  phrasing $\mathrm{char}(R) \neq 2$ on a semiprime ring as $2$-torsion-freeness.
-/

public section

namespace Papers.arxiv_2502_17965

open RingDerivation

/-! ### 1. Semiprime ideal-commuting centrality and sharpness counterexample -/

/-- On a possibly non-unital $2$-torsion-free semiprime associative ring $R$, if a derivation
$d : R \to R$ satisfies that $x \mapsto \lbrack d(x), x \rbrack$ is commuting on a two-sided ideal
$I$, then $d$ is commuting on $I$ and maps every element of $I$ into $\mathrm{Set.center}\;R$. -/
theorem isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn {R : Type*} [NonUnitalRing R]
    [IsSemiprimeRing R] (I : TwoSidedIdeal R) (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x = 0 → x = 0)
    (h : Ring.IsCommutingOn (fun x ↦ ⁅d x, x⁆) I) :
    Ring.IsCommutingOn d I ∧ ∀ x ∈ I, d x ∈ Set.center R := by
  have hcomm : Ring.IsCommutingOn d I :=
    Ring.isIdealCommutingOn_bot_iff.mp <|
      isIdealCommutingOn_of_forall_lie_lie_mem' I ⊥ d
        (fun x hx ↦ (TwoSidedIdeal.mem_bot R).mpr (hchar x ((TwoSidedIdeal.mem_bot R).mp hx)))
        (fun x hx ↦ (TwoSidedIdeal.mem_bot R).mpr (Ring.isCommutingOn_iff.mp h x hx))
  exact ⟨hcomm, fun x hx ↦ apply_mem_center_of_isCommutingOn_ideal d hcomm hx⟩

/-- On a possibly non-unital $2$-torsion-free semiprime associative ring $R$, if a derivation
$d : R \to R$ satisfies that $x \mapsto \lbrack d(x), x \rbrack$ is commuting on `Set.univ`, then
$d$ is commuting on `Set.univ` and maps every element of $R$ into $\mathrm{Set.center}\;R$. -/
theorem isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn_univ {R : Type*}
    [NonUnitalRing R] [IsSemiprimeRing R] (d : RingDerivation R)
    (hchar : ∀ x : R, (2 : ℕ) • x = 0 → x = 0)
    (h : Ring.IsCommutingOn (fun x ↦ ⁅d x, x⁆) Set.univ) :
    Ring.IsCommutingOn d Set.univ ∧ ∀ x : R, d x ∈ Set.center R := by
  obtain ⟨hcomm, hcent⟩ :=
    isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn ⊤ d hchar (h.mono (Set.subset_univ _))
  exact ⟨hcomm.mono fun _ _ ↦ TwoSidedIdeal.mem_top R, fun x ↦ hcent x (TwoSidedIdeal.mem_top R)⟩

/-- On the characteristic-$0$, $2$-torsion-free unital semiprime ring
$\mathbb{Q} \times M_2(\mathbb{Q})$, there exist a nonzero two-sided ideal $I$ and a derivation $d$
such that $x \mapsto \lbrack d(x), x \rbrack$ is commuting on $I$, yet $d$ does not map all of
$\mathbb{Q} \times M_2(\mathbb{Q})$ into its center. -/
theorem exists_lie_isCommutingOn_ideal_not_apply_mem_center :
    ∃ (I : TwoSidedIdeal (ℚ × Matrix (Fin 2) (Fin 2) ℚ))
      (d : RingDerivation (ℚ × Matrix (Fin 2) (Fin 2) ℚ)),
      IsSemiprimeRing (ℚ × Matrix (Fin 2) (Fin 2) ℚ) ∧
      ringChar (ℚ × Matrix (Fin 2) (Fin 2) ℚ) ≠ 2 ∧
      (∀ x : ℚ × Matrix (Fin 2) (Fin 2) ℚ, (2 : ℕ) • x = 0 → x = 0) ∧
      I ≠ ⊥ ∧
      Ring.IsCommutingOn (fun x ↦ ⁅d x, x⁆) I ∧
      ¬ ∀ r : ℚ × Matrix (Fin 2) (Fin 2) ℚ, d r ∈ Set.center (ℚ × Matrix (Fin 2) (Fin 2) ℚ) := by
  obtain ⟨hsp, I, d, hI_bot, -, hd_comm, r₀, hr₀⟩ :=
    exists_isCommutingOn_ideal_not_apply_mem_center_rat_prod_matrix
  have hcz : CharZero (ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
    ⟨fun m n hmn ↦ Nat.cast_injective (R := ℚ) (congrArg Prod.fst hmn)⟩
  have hrat : ∀ q : ℚ, q + q = 0 → q = 0 := fun q hq ↦ by
    have hmul : (2 : ℚ) * q = 0 := by rwa [two_mul]
    exact (mul_eq_zero.mp hmul).resolve_left (by decide)
  refine ⟨I, d, hsp, by rw [ringChar.eq_zero]; decide, fun x hx ↦ ?_, hI_bot, ?_,
    fun hall ↦ hr₀ (hall r₀)⟩
  · rw [two_nsmul] at hx
    exact Prod.ext (hrat x.1 (congrArg Prod.fst hx))
      (Matrix.ext fun i j ↦
        hrat (x.2 i j) (congrArg (fun z : ℚ × Matrix (Fin 2) (Fin 2) ℚ ↦ z.2 i j) hx))
  · refine Ring.isCommutingOn_iff.mpr fun x hx ↦ ?_
    rw [Ring.isCommutingOn_iff.mp hd_comm x hx, Ring.lie_def, zero_mul, mul_zero, sub_self]

/-! ### 2. Vukman's commuting commutator theorem on noncommutative prime rings -/

/-- **Vukman's theorem**: on a noncommutative unital prime ring $R$ with
$\mathrm{ringChar}(R) \neq 2$, any derivation $d : R \to R$ for which
$x \mapsto \lbrack d(x), x \rbrack$ is commuting on `Set.univ` is the zero derivation. -/
theorem eq_zero_of_lie_isCommutingOn_univ {R : Type*} [Ring R] [IsPrimeRing R]
    (hnc : ∃ x y : R, x * y ≠ y * x) (hchar : ringChar R ≠ 2) (d : RingDerivation R)
    (h : Ring.IsCommutingOn (fun x ↦ ⁅d x, x⁆) Set.univ) :
    d = 0 :=
  eq_zero_of_isCommutingOn_univ hnc d
    (isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn_univ d
      (IsPrimeRing.ringChar_ne_two_iff.mp hchar) h).1

/-- Non-unital generalization of `Papers.arxiv_2502_17965.eq_zero_of_lie_isCommutingOn_univ`:
on a possibly non-unital noncommutative prime ring $R$ with $2R \neq \{0\}$, any derivation
$d : R \to R$ for which $x \mapsto \lbrack d(x), x \rbrack$ is commuting on `Set.univ` is the zero
derivation. -/
theorem eq_zero_of_lie_isCommutingOn_univ_nonUnital {R : Type*} [NonUnitalRing R]
    [IsPrimeRing R] (hnc : ∃ x y : R, x * y ≠ y * x)
    (hchar : ∃ x : R, (2 : ℕ) • x ≠ 0) (d : RingDerivation R)
    (h : Ring.IsCommutingOn (fun x ↦ ⁅d x, x⁆) Set.univ) :
    d = 0 :=
  eq_zero_of_isCommutingOn_univ hnc d
    (isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn_univ d
      (fun _ hx ↦ IsPrimeRing.eq_zero_of_two_nsmul_eq_zero_of_exists hchar hx) h).1

/-! ### 3. Prime-ideal dichotomy under nested Engel identities -/

/-- For a prime two-sided ideal $P$ of a unital associative ring $R$ with
$\mathrm{ringChar}(R / P) \neq 2$, if a derivation $d : R \to R$ satisfies
$\lbrack \lbrack d(x), x \rbrack, x \rbrack \in P$ for all $x \in R$, then either
$d(R) \subseteq P$ or the quotient ring $R / P$ is commutative. -/
theorem forall_apply_mem_or_mul_comm_quotient_of_forall_lie_lie_mem {R : Type*} [Ring R]
    (P : TwoSidedIdeal R) [P.IsPrime] (d : RingDerivation R)
    (hchar : ringChar (R ⧸ P) ≠ 2) (h : ∀ x : R, ⁅⁅d x, x⁆, x⁆ ∈ P) :
    (∀ x : R, d x ∈ P) ∨ ∀ x y : R ⧸ P, x * y = y * x := by
  have hP : P.IsPrime := inferInstance
  have hcomm : Ring.IsIdealCommutingOn d P ⊤ :=
    isIdealCommutingOn_of_forall_lie_lie_mem' ⊤ P d
      (hP.ringChar_quotient_ne_two_iff.mp hchar) (fun x _ ↦ h x)
  exact forall_apply_mem_or_mul_comm_quotient_of_isPrime hP d
    fun x ↦ Ring.isIdealCommutingOn_iff.mp hcomm x (TwoSidedIdeal.mem_top R)

/-- Non-unital generalization of
`Papers.arxiv_2502_17965.forall_apply_mem_or_mul_comm_quotient_of_forall_lie_lie_mem`: for a prime
two-sided ideal $P$ of a possibly non-unital associative ring $R$ with $2R \not\subseteq P$, if
$\lbrack \lbrack d(x), x \rbrack, x \rbrack \in P$ for all $x \in R$, then either
$d(R) \subseteq P$ or $R / P$ is commutative. -/
theorem forall_apply_mem_or_mul_comm_quotient_of_forall_lie_lie_mem_nonUnital {R : Type*}
    [NonUnitalRing R] (P : TwoSidedIdeal R) [P.IsPrime] (d : RingDerivation R)
    (hchar : ∃ x : R, (2 : ℕ) • x ∉ P) (h : ∀ x : R, ⁅⁅d x, x⁆, x⁆ ∈ P) :
    (∀ x : R, d x ∈ P) ∨ ∀ x y : R ⧸ P, x * y = y * x := by
  have hP : P.IsPrime := inferInstance
  have hcomm : Ring.IsIdealCommutingOn d P ⊤ :=
    isIdealCommutingOn_of_forall_lie_lie_mem' ⊤ P d
      (fun _ hx ↦ hP.mem_of_two_nsmul_mem_of_exists hchar hx) (fun x _ ↦ h x)
  exact forall_apply_mem_or_mul_comm_quotient_of_isPrime hP d
    fun x ↦ Ring.isIdealCommutingOn_iff.mp hcomm x (TwoSidedIdeal.mem_top R)

end Papers.arxiv_2502_17965
