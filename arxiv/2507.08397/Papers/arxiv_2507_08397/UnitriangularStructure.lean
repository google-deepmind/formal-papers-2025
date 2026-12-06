module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bich Van Nguyen, Nguyen Cao Manh Thang,
   "Representation Theory of $UT_3(\mathbb{F}_3)$ and its Applications to Equivariant
   Decomposition in Neural Architectures", arXiv:2507.08397, https://arxiv.org/abs/2507.08397.
   Original paper copyright (c) 2025 Bich Van Nguyen and Nguyen Cao Manh Thang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Algebraic Structure, Nilpotency, Abelianization, and Subgroup $H$ of $\mathrm{UT}_3(\mathbb{F}_3)$

This module formalizes the group-theoretic structure of the $3 \times 3$ upper-unitriangular matrix
group $\mathrm{UT}_3(\mathbb{F}_3) = \text{`TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)`}$
from Section 3.3.1 (together with the abelianization homomorphism theorem, abelianization
isomorphism, normal subgroup $H$, and right-coset parameterization from Section 3.3.3) of
Bich Van Nguyen and Nguyen Cao Manh Thang (`arXiv:2507.08397v1`, `Paper-AMC2025-nbvan-v6.tex`,
lines 593–640 and 690–835).

Over any ring `R`, elements are parameterized as
$$g(a, b, c) = \begin{pmatrix} 1 & a & b \\ 0 & 1 & c \\ 0 & 0 & 1 \end{pmatrix}$$
with $(0, 1)$-entry $a$, top-right $(0, 2)$-entry $b$, and $(1, 2)$-entry $c$, and identified
multiplicatively with `TauCeti.HeisenbergGroup R` via $\langle x, y, z \rangle \mapsto g(x, z, y)$.
Specializing to `ZMod 3` yields order $27$, center and commutator subgroup of order $3$, nilpotency
of exact class $2$, the canonical isomorphism $\mathrm{Hom}(G, \mathbb{C}^\times) \simeq
\mathrm{Hom}(G^{\mathrm{ab}}, \mathbb{C}^\times)$, the abelianization isomorphism
$G^{\mathrm{ab}} \simeq \mathbb{F}_3 \times \mathbb{F}_3$, and the index-$3$ abelian normal
subgroup $H = \{g(0, b, c)\}$ with right-coset space $\mathrm{UT}_3(\mathbb{F}_3) /_{\mathrm{r}} H
\simeq \mathbb{F}_3$.

## Main declarations

* `instDecidablePredMemUpperUnitriangular`: scoped decidability of membership in
  `TauCeti.upperUnitriangularGroup m R`.
* `ut3Matrix`, `ut3`, `ut3CoordA`, `ut3CoordB`, `ut3CoordC`: explicit $3 \times 3$
  upper-unitriangular matrix constructor $g(a, b, c)$ and strictly upper-triangular coordinate
  projections over a ring `R`, with `ut3Matrix_def`, `isUpperUnitriangular_ut3Matrix`, `coe_ut3`,
  `ut3_coords`, `ut3_inj`, `ut3_zero`, `ut3_mul`, `ut3_inv`, `commutatorElement_ut3`, and
  `conj_ut3`.
* `heisenbergMulEquivUt3`, `ut3EquivProd`, `card_ut3_zmod3`, `fintypeCard_ut3_zmod3`:
  multiplicative isomorphism with `TauCeti.HeisenbergGroup R`, product bijection with
  `R × R × R`, and cardinality $|\mathrm{UT}_3(\mathbb{F}_3)| = 27$.
* `mem_center_ut3_zmod3_iff`, `ut3_mem_center_zmod3_iff`, `ut3CenterMulEquiv`,
  `card_center_ut3_zmod3`, `commutator_ut3_zmod3_eq_center`, `not_isMulCommutative_ut3_zmod3`,
  `lowerCentralSeries_ut3_zmod3_zero`, `lowerCentralSeries_ut3_zmod3_one`,
  `lowerCentralSeries_ut3_zmod3_two`, `isNilpotent_ut3_zmod3`, `nilpotencyClass_ut3_zmod3`:
  center, commutator subgroup, lower central series, and nilpotency of exact class $2$.
* `abelianizationHomCommGroupMulEquiv`, `abelianizationHomComplexUnitsMulEquiv`,
  `abelianizationUt3MulEquiv`: canonical group isomorphism
  $\mathrm{Hom}(G, A) \simeq \mathrm{Hom}(G^{\mathrm{ab}}, A)$ (in particular for $A =
  \mathbb{C}^\times$) and $\mathrm{UT}_3(\mathbb{F}_3)^{\mathrm{ab}} \simeq \mathbb{F}_3 \times
  \mathbb{F}_3$.
* `ut3SubgroupH`, `mem_ut3SubgroupH_iff`, `ut3_mem_ut3SubgroupH_iff`, `instNormalUt3SubgroupH`,
  `ut3SubgroupHMulEquiv`, `card_ut3SubgroupH`, `index_ut3SubgroupH`, `rightRel_ut3SubgroupH_iff`,
  `ut3RightCosetEquiv`: the abelian normal subgroup $H = \{g(0, b, c)\}$ of order $9$ and index
  $3$, and its right-coset equivalence with $\mathbb{F}_3$.

## Source correspondence

* Section 3.3.1 (parameterization $g(a, b, c)$ and order $27$, lines 593–602):
  `ut3Matrix`, `ut3`, `ut3EquivProd`, `heisenbergMulEquivUt3`, `card_ut3_zmod3`,
  `fintypeCard_ut3_zmod3`.
* Section 3.3.1, Proposition 3.5 (nilpotency of class $2$, inverse, commutator, and center,
  lines 604–629 and 796–798): `ut3_inv`, `commutatorElement_ut3`,
  `mem_center_ut3_zmod3_iff`, `ut3_mem_center_zmod3_iff`, `ut3CenterMulEquiv`,
  `card_center_ut3_zmod3`, `commutator_ut3_zmod3_eq_center`, `not_isMulCommutative_ut3_zmod3`,
  `lowerCentralSeries_ut3_zmod3_zero`, `lowerCentralSeries_ut3_zmod3_one`,
  `lowerCentralSeries_ut3_zmod3_two`, `isNilpotent_ut3_zmod3`, `nilpotencyClass_ut3_zmod3`.
* Section 3.3.3(a), Definition 3.6 & Theorem 3.7 ($\mathrm{Hom}(G, \mathbb{C}^\times) \simeq
  \mathrm{Hom}(G^{\mathrm{ab}}, \mathbb{C}^\times)$, lines 690–725):
  `Group.Abelianization`, `abelianizationHomCommGroupMulEquiv`,
  `abelianizationHomComplexUnitsMulEquiv`.
* Section 3.3.3(a), Proposition 3.8 ($G^{\mathrm{ab}} \simeq \mathbb{F}_3 \times \mathbb{F}_3$,
  lines 727–763): `abelianizationUt3MulEquiv`,
  `abelianizationUt3MulEquiv_of`, `abelianizationUt3MulEquiv_symm_apply`.
* Section 3.3.3(b), subgroup $H$ and Proposition 3.9 (right cosets of $H$, lines 803–835):
  `ut3SubgroupH`, `ut3SubgroupHMulEquiv`, `card_ut3SubgroupH`, `index_ut3SubgroupH`,
  `rightRel_ut3SubgroupH_iff`, `ut3RightCosetEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_08397

open Matrix Subgroup TauCeti.UpperUnitriangularGroup
open scoped commutatorElement

/-- Membership in `TauCeti.upperUnitriangularGroup m R` is decidable when `m` is finite and
linearly ordered and `R` has decidable equality. -/
@[nolint defsWithUnderscore]
scoped instance instDecidablePredMemUpperUnitriangular {m R : Type*}
    [Fintype m] [LinearOrder m] [Ring R] [DecidableEq R] :
    DecidablePred (· ∈ TauCeti.upperUnitriangularGroup m R) := fun g ↦
  decidable_of_iff
    ((∀ p : m × m, p.2 < p.1 → (g : Matrix m m R) p.1 p.2 = 0) ∧
      ∀ i : m, (g : Matrix m m R) i i = 1)
    ⟨fun ⟨h1, h2⟩ ↦
        mem_iff.mpr ((Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hij ↦ h1 (i, j) hij, h2⟩),
      fun hg ↦
        let ⟨h1, h2⟩ := (Matrix.isUpperUnitriangular_def _).mp (mem_iff.mp hg)
        ⟨fun _ hij ↦ h1 hij, h2⟩⟩

section Ring

variable {R : Type*} [Ring R]

/-- The $3 \times 3$ upper-unitriangular matrix with $(0, 1)$-entry `a`, $(0, 2)$-entry `b`, and
$(1, 2)$-entry `c`, corresponding to
$\begin{pmatrix} 1 & a & b \\ 0 & 1 & c \\ 0 & 0 & 1 \end{pmatrix}$. -/
@[nolint defsWithUnderscore]
def ut3Matrix (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  1 + Matrix.single 0 1 a + Matrix.single 0 2 b + Matrix.single 1 2 c

/-- Explicit decomposition of `ut3Matrix a b c` as the identity matrix plus elementary off-diagonal
matrices. -/
theorem ut3Matrix_def (a b c : R) :
    ut3Matrix a b c = 1 + Matrix.single 0 1 a + Matrix.single 0 2 b + Matrix.single 1 2 c := by
  rfl

@[simp, grind =]
theorem ut3Matrix_zero_one (a b c : R) : ut3Matrix a b c 0 1 = a := by
  simp [ut3Matrix_def]

@[simp, grind =]
theorem ut3Matrix_zero_two (a b c : R) : ut3Matrix a b c 0 2 = b := by
  simp [ut3Matrix_def]

@[simp, grind =]
theorem ut3Matrix_one_two (a b c : R) : ut3Matrix a b c 1 2 = c := by
  simp [ut3Matrix_def]

@[simp, grind =]
theorem ut3Matrix_diag (a b c : R) (i : Fin 3) : ut3Matrix a b c i i = 1 := by
  fin_cases i <;> simp [ut3Matrix_def]

@[simp, grind =]
theorem ut3Matrix_one_zero (a b c : R) : ut3Matrix a b c 1 0 = 0 := by
  simp [ut3Matrix_def]

@[simp, grind =]
theorem ut3Matrix_two_zero (a b c : R) : ut3Matrix a b c 2 0 = 0 := by
  simp [ut3Matrix_def]

@[simp, grind =]
theorem ut3Matrix_two_one (a b c : R) : ut3Matrix a b c 2 1 = 0 := by
  simp [ut3Matrix_def]

/-- Every entry of `ut3Matrix a b c` strictly below the diagonal vanishes. -/
theorem ut3Matrix_of_gt (a b c : R) {i j : Fin 3} (h : j < i) : ut3Matrix a b c i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Every matrix `ut3Matrix a b c` is upper unitriangular. -/
theorem isUpperUnitriangular_ut3Matrix (a b c : R) : (ut3Matrix a b c).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  exact ⟨fun _ _ h ↦ ut3Matrix_of_gt a b c h, ut3Matrix_diag a b c⟩

/-- The element $g(a, b, c)$ of `TauCeti.upperUnitriangularGroup (Fin 3) R` with underlying matrix
`ut3Matrix a b c`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3 (a b c : R) : TauCeti.upperUnitriangularGroup (Fin 3) R :=
  ⟨(isUpperUnitriangular_ut3Matrix a b c).toGL, toGL_mem_upperUnitriangularGroup _⟩

/-- Unfolding equation for `ut3`. -/
theorem ut3_def (a b c : R) :
    ut3 a b c =
      ⟨(isUpperUnitriangular_ut3Matrix a b c).toGL, toGL_mem_upperUnitriangularGroup _⟩ := by
  rfl

@[simp, grind =]
theorem coe_ut3 (a b c : R) :
    ((ut3 a b c : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = ut3Matrix a b c :=
  (isUpperUnitriangular_ut3Matrix a b c).coe_toGL

/-- The $(0, 1)$-entry coordinate $a$ of an element of
`TauCeti.upperUnitriangularGroup (Fin 3) R`. -/
@[nolint defsWithUnderscore]
def ut3CoordA (g : TauCeti.upperUnitriangularGroup (Fin 3) R) : R :=
  ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 1

/-- The top-right $(0, 2)$-entry coordinate $b$ of an element of
`TauCeti.upperUnitriangularGroup (Fin 3) R`. -/
@[nolint defsWithUnderscore]
def ut3CoordB (g : TauCeti.upperUnitriangularGroup (Fin 3) R) : R :=
  ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 2

/-- The $(1, 2)$-entry coordinate $c$ of an element of
`TauCeti.upperUnitriangularGroup (Fin 3) R`. -/
@[nolint defsWithUnderscore]
def ut3CoordC (g : TauCeti.upperUnitriangularGroup (Fin 3) R) : R :=
  ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 1 2

/-- Unfolding equation for `ut3CoordA`. -/
theorem ut3CoordA_def (g : TauCeti.upperUnitriangularGroup (Fin 3) R) :
    ut3CoordA g = ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 1 := by
  rfl

/-- Unfolding equation for `ut3CoordB`. -/
theorem ut3CoordB_def (g : TauCeti.upperUnitriangularGroup (Fin 3) R) :
    ut3CoordB g = ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 2 := by
  rfl

/-- Unfolding equation for `ut3CoordC`. -/
theorem ut3CoordC_def (g : TauCeti.upperUnitriangularGroup (Fin 3) R) :
    ut3CoordC g = ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 1 2 := by
  rfl

@[simp, grind =]
theorem ut3CoordA_ut3 (a b c : R) : ut3CoordA (ut3 a b c) = a := by
  simp [ut3CoordA_def]

@[simp, grind =]
theorem ut3CoordB_ut3 (a b c : R) : ut3CoordB (ut3 a b c) = b := by
  simp [ut3CoordB_def]

@[simp, grind =]
theorem ut3CoordC_ut3 (a b c : R) : ut3CoordC (ut3 a b c) = c := by
  simp [ut3CoordC_def]

@[simp, grind =]
theorem ut3CoordA_one : ut3CoordA (1 : TauCeti.upperUnitriangularGroup (Fin 3) R) = 0 := by
  simp [ut3CoordA_def]

@[simp, grind =]
theorem ut3CoordB_one : ut3CoordB (1 : TauCeti.upperUnitriangularGroup (Fin 3) R) = 0 := by
  simp [ut3CoordB_def]

@[simp, grind =]
theorem ut3CoordC_one : ut3CoordC (1 : TauCeti.upperUnitriangularGroup (Fin 3) R) = 0 := by
  simp [ut3CoordC_def]

/-- Every element of `TauCeti.upperUnitriangularGroup (Fin 3) R` is uniquely reconstructed from its
three strictly upper-triangular coordinates. -/
@[simp]
theorem ut3_coords (g : TauCeti.upperUnitriangularGroup (Fin 3) R) :
    ut3 (ut3CoordA g) (ut3CoordB g) (ut3CoordC g) = g := by
  ext i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [ut3CoordA_def, ut3CoordB_def, ut3CoordC_def]

/-- Two parameterized elements `ut3 a b c` and `ut3 a' b' c'` are equal if and only if all three
coordinates agree. -/
@[simp, grind =]
theorem ut3_inj {a b c a' b' c' : R} :
    ut3 a b c = ut3 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact ⟨by simpa using congrArg ut3CoordA h,
      by simpa using congrArg ut3CoordB h,
      by simpa using congrArg ut3CoordC h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp, grind =]
theorem ut3_zero : ut3 (0 : R) 0 0 = 1 := by
  ext i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Group multiplication law in coordinates:
$g(a, b, c) g(a', b', c') = g(a + a', b + a c' + b', c + c')$. -/
@[simp, grind =]
theorem ut3_mul (a b c a' b' c' : R) :
    ut3 a b c * ut3 a' b' c' = ut3 (a + a') (b + a * c' + b') (c + c') := by
  ext i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_apply, Fin.sum_univ_three] <;> abel

/-- Group inversion law in coordinates:
$g(a, b, c)^{-1} = g(-a, -b + a c, -c)$. -/
@[simp, grind =]
theorem ut3_inv (a b c : R) : (ut3 a b c)⁻¹ = ut3 (-a) (-b + a * c) (-c) := by
  rw [inv_eq_iff_mul_eq_one, ut3_mul, ← ut3_zero, ut3_inj]
  refine ⟨add_neg_cancel a, ?_, add_neg_cancel c⟩
  simp only [mul_neg]
  abel

/-- Commutator formula in `TauCeti.upperUnitriangularGroup (Fin 3) R`:
$[g(a_1, b_1, c_1), g(a_2, b_2, c_2)] = g(0, a_1 c_2 - a_2 c_1, 0)$. -/
theorem commutatorElement_ut3 (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    ⁅ut3 a₁ b₁ c₁, ut3 a₂ b₂ c₂⁆ = ut3 0 (a₁ * c₂ - a₂ * c₁) 0 := by
  rw [commutatorElement_def, ut3_inv, ut3_inv, ut3_mul, ut3_mul, ut3_mul, ut3_inj]
  refine ⟨by abel, ?_, by abel⟩
  simp only [add_mul, mul_neg, neg_mul, sub_eq_add_neg]
  abel

/-- Conjugation formula in `TauCeti.upperUnitriangularGroup (Fin 3) R`:
$g(x, y, z) g(a, b, c) g(x, y, z)^{-1} = g(a, b + x c - a z, c)$. -/
theorem conj_ut3 (x y z a b c : R) :
    ut3 x y z * ut3 a b c * (ut3 x y z)⁻¹ = ut3 a (b + x * c - a * z) c := by
  rw [ut3_inv, ut3_mul, ut3_mul, ut3_inj]
  refine ⟨by abel, ?_, by abel⟩
  simp only [add_mul, mul_neg, sub_eq_add_neg]
  abel

/-- Multiplicative isomorphism between `TauCeti.HeisenbergGroup R` and
`TauCeti.upperUnitriangularGroup (Fin 3) R` matching the transposed off-diagonal coordinate order
$\langle x, y, z \rangle \mapsto g(x, z, y)$. -/
@[nolint defsWithUnderscore]
noncomputable def heisenbergMulEquivUt3 :
    TauCeti.HeisenbergGroup R ≃* TauCeti.upperUnitriangularGroup (Fin 3) R where
  toFun h := ut3 h.x h.z h.y
  invFun g := ⟨ut3CoordA g, ut3CoordC g, ut3CoordB g⟩
  left_inv h := by ext <;> simp
  right_inv g := ut3_coords g
  map_mul' h₁ h₂ := by
    simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z, ut3_mul, ut3_inj]
    refine ⟨trivial, ?_, trivial⟩
    abel

@[simp]
theorem heisenbergMulEquivUt3_apply (h : TauCeti.HeisenbergGroup R) :
    heisenbergMulEquivUt3 h = ut3 h.x h.z h.y := by
  rfl

@[simp]
theorem heisenbergMulEquivUt3_symm_apply (g : TauCeti.upperUnitriangularGroup (Fin 3) R) :
    heisenbergMulEquivUt3.symm g = ⟨ut3CoordA g, ut3CoordC g, ut3CoordB g⟩ := by
  rfl

/-- Bijection between `TauCeti.upperUnitriangularGroup (Fin 3) R` and `R × R × R` via the strictly
upper-triangular coordinates $(a, b, c)$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3EquivProd :
    TauCeti.upperUnitriangularGroup (Fin 3) R ≃ R × R × R where
  toFun g := (ut3CoordA g, ut3CoordB g, ut3CoordC g)
  invFun p := ut3 p.1 p.2.1 p.2.2
  left_inv g := ut3_coords g
  right_inv p := by simp

@[simp]
theorem ut3EquivProd_apply (g : TauCeti.upperUnitriangularGroup (Fin 3) R) :
    ut3EquivProd g = (ut3CoordA g, ut3CoordB g, ut3CoordC g) := by
  rfl

@[simp]
theorem ut3EquivProd_symm_apply (p : R × R × R) :
    ut3EquivProd.symm p = ut3 p.1 p.2.1 p.2.2 := by
  rfl

end Ring

/-! ### Order, Center, Commutator Subgroup, and Nilpotency of $\mathrm{UT}_3(\mathbb{F}_3)$ -/

/-- The upper-unitriangular group $\mathrm{UT}_3(\mathbb{F}_3)$ has order $3^3 = 27$. -/
theorem card_ut3_zmod3 :
    Nat.card (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) = 27 := by
  rw [Nat.card_congr ut3EquivProd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]

/-- The `Fintype` cardinality of $\mathrm{UT}_3(\mathbb{F}_3)$ is $27$. -/
theorem fintypeCard_ut3_zmod3 :
    Fintype.card (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) = 27 := by
  rw [← Nat.card_eq_fintype_card, card_ut3_zmod3]

/-- An element $g(a, b, c) \in \mathrm{UT}_3(\mathbb{F}_3)$ belongs to the center if and only if
$a = 0$ and $c = 0$. -/
@[simp, grind =]
theorem ut3_mem_center_zmod3_iff (a b c : ZMod 3) :
    ut3 a b c ∈ Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) ↔
      a = 0 ∧ c = 0 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hc := h (ut3 1 0 0)
    have ha := h (ut3 0 0 1)
    simp only [ut3_mul, ut3_inj, zero_add, add_zero, one_mul, mul_one, mul_zero, zero_mul] at hc ha
    exact ⟨by linear_combination -ha.2.1, by linear_combination hc.2.1⟩
  · rintro ⟨rfl, rfl⟩ g
    rw [← ut3_coords g, ut3_mul, ut3_mul, ut3_inj]
    exact ⟨by abel, by simp [add_comm], by abel⟩

/-- An element of $\mathrm{UT}_3(\mathbb{F}_3)$ belongs to the center if and only if its $(0, 1)$-
and $(1, 2)$-coordinates vanish. -/
theorem mem_center_ut3_zmod3_iff (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    g ∈ Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) ↔
      ut3CoordA g = 0 ∧ ut3CoordC g = 0 := by
  conv_lhs => rw [← ut3_coords g]
  exact ut3_mem_center_zmod3_iff (ut3CoordA g) (ut3CoordB g) (ut3CoordC g)

/-- Group isomorphism identifying the center $Z(\mathrm{UT}_3(\mathbb{F}_3))$ with the additive
group $\mathbb{F}_3$ (written multiplicatively) via the top-right coordinate $b$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3CenterMulEquiv :
    Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) ≃*
      Multiplicative (ZMod 3) where
  toFun g := Multiplicative.ofAdd (ut3CoordB g.1)
  invFun b := ⟨ut3 0 b.toAdd 0, (ut3_mem_center_zmod3_iff 0 b.toAdd 0).mpr ⟨rfl, rfl⟩⟩
  left_inv g := by
    obtain ⟨ha, hc⟩ := (mem_center_ut3_zmod3_iff g.1).mp g.2
    apply Subtype.ext
    simpa [ha, hc] using ut3_coords g.1
  right_inv b := by simp
  map_mul' g₁ g₂ := by
    obtain ⟨ha₁, hc₁⟩ := (mem_center_ut3_zmod3_iff g₁.1).mp g₁.2
    obtain ⟨ha₂, hc₂⟩ := (mem_center_ut3_zmod3_iff g₂.1).mp g₂.2
    change Multiplicative.ofAdd (ut3CoordB (g₁.1 * g₂.1)) =
      Multiplicative.ofAdd (ut3CoordB g₁.1 + ut3CoordB g₂.1)
    congr 1
    conv_lhs => rw [← ut3_coords g₁.1, ← ut3_coords g₂.1]
    simp [ha₁, hc₁, ha₂, hc₂]

@[simp]
theorem ut3CenterMulEquiv_apply
    (g : Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) :
    ut3CenterMulEquiv g = Multiplicative.ofAdd (ut3CoordB g.1) := by
  rfl

@[simp]
theorem ut3CenterMulEquiv_symm_apply (b : Multiplicative (ZMod 3)) :
    (ut3CenterMulEquiv.symm b : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) =
      ut3 0 b.toAdd 0 := by
  rfl

/-- The center of $\mathrm{UT}_3(\mathbb{F}_3)$ has order $3$. -/
theorem card_center_ut3_zmod3 :
    Nat.card (Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))) = 3 := by
  rw [Nat.card_congr ut3CenterMulEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The commutator subgroup $[\mathrm{UT}_3(\mathbb{F}_3), \mathrm{UT}_3(\mathbb{F}_3)]$ coincides
with the center $Z(\mathrm{UT}_3(\mathbb{F}_3))$. -/
theorem commutator_ut3_zmod3_eq_center :
    commutator (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) =
      Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun g _ h _ ↦ ?_) fun g hg ↦ ?_
  · rw [← ut3_coords g, ← ut3_coords h, commutatorElement_ut3]
    exact (ut3_mem_center_zmod3_iff _ _ _).mpr ⟨rfl, rfl⟩
  · obtain ⟨ha, hc⟩ := (mem_center_ut3_zmod3_iff g).mp hg
    have hcomm : ⁅ut3 (ut3CoordB g) 0 0, ut3 (0 : ZMod 3) 0 1⁆ = g := by
      rw [commutatorElement_ut3]
      simpa [ha, hc] using ut3_coords g
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The group $\mathrm{UT}_3(\mathbb{F}_3)$ is non-abelian. -/
theorem not_isMulCommutative_ut3_zmod3 :
    ¬ IsMulCommutative (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) := by
  intro hcomm
  have h := mul_comm' (ut3 (1 : ZMod 3) 0 0) (ut3 0 0 1)
  simp only [ut3_mul, ut3_inj] at h
  have h10 : (1 : ZMod 3) = 0 := by simpa using h.2.1
  exact one_ne_zero h10

/-- Zeroth term $G_0 = G$ of the lower central series of $\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem lowerCentralSeries_ut3_zmod3_zero :
    (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))).lowerCentralSeries 0 = ⊤ := by
  rfl

/-- First term $G_1 = [G, G] = Z(G)$ of the lower central series of
$\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem lowerCentralSeries_ut3_zmod3_one :
    (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))).lowerCentralSeries 1 =
      Subgroup.center (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) := by
  rw [Subgroup.top_lowerCentralSeries_one, commutator_ut3_zmod3_eq_center]

/-- Second term $G_2 = [G, G_1] = [G, Z(G)] = \{I_3\}$ of the lower central series of
$\mathrm{UT}_3(\mathbb{F}_3)$. -/
theorem lowerCentralSeries_ut3_zmod3_two :
    (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))).lowerCentralSeries 2 = ⊥ :=
  Subgroup.lowerCentralSeries_succ_eq_bot ⊤ lowerCentralSeries_ut3_zmod3_one.le

/-- The group $\mathrm{UT}_3(\mathbb{F}_3)$ is nilpotent. -/
theorem isNilpotent_ut3_zmod3 :
    Group.IsNilpotent (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, lowerCentralSeries_ut3_zmod3_two⟩

/-- The nilpotency class of $\mathrm{UT}_3(\mathbb{F}_3)$ is exactly $2$. -/
theorem nilpotencyClass_ut3_zmod3 :
    Group.nilpotencyClass (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) = 2 := by
  have : Group.IsNilpotent (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :=
    isNilpotent_ut3_zmod3
  apply le_antisymm
  · exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
      lowerCentralSeries_ut3_zmod3_two
  · by_contra! hlt
    have hle : Group.nilpotencyClass (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) ≤ 1 := by
      omega
    have hbot :
        (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))).lowerCentralSeries 1 =
          ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hle
    exact not_isMulCommutative_ut3_zmod3 (Subgroup.lowerCentralSeries_one_eq_bot_iff.mp hbot)

/-! ### Universal Property of Abelianization on Commutative Homomorphism Groups -/

/-- Canonical group isomorphism $\mathrm{Hom}(G, A) \simeq \mathrm{Hom}(G^{\mathrm{ab}}, A)$ for
any group `G` and commutative group `A`, sending $\varphi \mapsto \mathrm{lift}(\varphi)$ with
inverse $\psi \mapsto \psi \circ \mathrm{of}$. -/
@[nolint defsWithUnderscore]
def abelianizationHomCommGroupMulEquiv (G A : Type*) [Group G] [CommGroup A] :
    (G →* A) ≃* (Group.Abelianization G →* A) where
  toEquiv := Group.Abelianization.lift
  map_mul' φ₁ φ₂ := by
    ext x
    simp

@[simp]
theorem abelianizationHomCommGroupMulEquiv_apply {G A : Type*} [Group G] [CommGroup A]
    (φ : G →* A) :
    abelianizationHomCommGroupMulEquiv G A φ = Group.Abelianization.lift φ := by
  rfl

@[simp]
theorem abelianizationHomCommGroupMulEquiv_symm_apply {G A : Type*} [Group G] [CommGroup A]
    (ψ : Group.Abelianization G →* A) :
    (abelianizationHomCommGroupMulEquiv G A).symm ψ = ψ.comp Group.Abelianization.of := by
  rfl

/-- Canonical group isomorphism $\mathrm{Hom}(G, \mathbb{C}^\times) \simeq
\mathrm{Hom}(G^{\mathrm{ab}}, \mathbb{C}^\times)$ between complex multiplicative characters of `G`
and homomorphisms on its abelianization. -/
@[nolint defsWithUnderscore]
noncomputable def abelianizationHomComplexUnitsMulEquiv (G : Type*) [Group G] :
    (G →* ℂˣ) ≃* (Group.Abelianization G →* ℂˣ) :=
  abelianizationHomCommGroupMulEquiv G ℂˣ

@[simp]
theorem abelianizationHomComplexUnitsMulEquiv_apply {G : Type*} [Group G] (φ : G →* ℂˣ) :
    abelianizationHomComplexUnitsMulEquiv G φ = Group.Abelianization.lift φ := by
  rfl

@[simp]
theorem abelianizationHomComplexUnitsMulEquiv_symm_apply {G : Type*} [Group G]
    (ψ : Group.Abelianization G →* ℂˣ) :
    (abelianizationHomComplexUnitsMulEquiv G).symm ψ = ψ.comp Group.Abelianization.of := by
  rfl

/-! ### Abelianization of $\mathrm{UT}_3(\mathbb{F}_3)$, Subgroup $H$, and Right Cosets -/

/-- Group isomorphism identifying the abelianization of $\mathrm{UT}_3(\mathbb{F}_3)$ with the
additive group $\mathbb{F}_3 \times \mathbb{F}_3$ (written multiplicatively) via
$[g(a, b, c)] \mapsto (a, c)$. -/
@[nolint defsWithUnderscore]
noncomputable def abelianizationUt3MulEquiv :
    Group.Abelianization (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) ≃*
      Multiplicative (ZMod 3 × ZMod 3) :=
  heisenbergMulEquivUt3.symm.abelianizationCongr.trans
    TauCeti.HeisenbergGroup.abelianizationMulEquiv

@[simp]
theorem abelianizationUt3MulEquiv_of (a b c : ZMod 3) :
    abelianizationUt3MulEquiv (Group.Abelianization.of (ut3 a b c)) =
      Multiplicative.ofAdd (a, c) := by
  simp [abelianizationUt3MulEquiv]

@[simp]
theorem abelianizationUt3MulEquiv_symm_apply (v : Multiplicative (ZMod 3 × ZMod 3)) :
    abelianizationUt3MulEquiv.symm v = Group.Abelianization.of (ut3 v.toAdd.1 0 v.toAdd.2) := by
  simp [abelianizationUt3MulEquiv]

/-- The subgroup $H = \{g(0, b, c) \mid b, c \in \mathbb{F}_3\} \le \mathrm{UT}_3(\mathbb{F}_3)$ of
matrices with vanishing $(0, 1)$-coordinate. -/
@[nolint defsWithUnderscore]
def ut3SubgroupH : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) where
  carrier := {g | ut3CoordA g = 0}
  one_mem' := ut3CoordA_one
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    simp only [Set.mem_ofPred_eq] at hg₁ hg₂ ⊢
    rw [← ut3_coords g₁, ← ut3_coords g₂]
    simp [hg₁, hg₂]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [← ut3_coords g]
    simp [hg]

@[simp, grind =]
theorem mem_ut3SubgroupH_iff {g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)} :
    g ∈ ut3SubgroupH ↔ ut3CoordA g = 0 := by
  rfl

/-- Parameterized membership criterion for `ut3SubgroupH`: $g(a, b, c) \in H \iff a = 0$. -/
@[grind =]
theorem ut3_mem_ut3SubgroupH_iff (a b c : ZMod 3) :
    ut3 a b c ∈ ut3SubgroupH ↔ a = 0 := by
  simp

/-- The subgroup `ut3SubgroupH` is normal in $\mathrm{UT}_3(\mathbb{F}_3)$. -/
scoped instance instNormalUt3SubgroupH : ut3SubgroupH.Normal where
  conj_mem h hh g := by
    rw [mem_ut3SubgroupH_iff] at hh ⊢
    rw [← ut3_coords g, ← ut3_coords h, conj_ut3]
    simpa using hh

/-- Group isomorphism identifying the abelian subgroup $H = \{g(0, b, c)\}$ with the additive group
$\mathbb{F}_3 \times \mathbb{F}_3$ (written multiplicatively) via $g(0, b, c) \mapsto (b, c)$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3SubgroupHMulEquiv :
    ut3SubgroupH ≃* Multiplicative (ZMod 3 × ZMod 3) where
  toFun g := Multiplicative.ofAdd (ut3CoordB g.1, ut3CoordC g.1)
  invFun v := ⟨ut3 0 v.toAdd.1 v.toAdd.2, by simp⟩
  left_inv g := by
    have ha : ut3CoordA g.1 = 0 := g.2
    apply Subtype.ext
    simpa [ha] using ut3_coords g.1
  right_inv v := by simp
  map_mul' g₁ g₂ := by
    have ha₁ : ut3CoordA g₁.1 = 0 := g₁.2
    have ha₂ : ut3CoordA g₂.1 = 0 := g₂.2
    change Multiplicative.ofAdd (ut3CoordB (g₁.1 * g₂.1), ut3CoordC (g₁.1 * g₂.1)) =
      Multiplicative.ofAdd (ut3CoordB g₁.1 + ut3CoordB g₂.1, ut3CoordC g₁.1 + ut3CoordC g₂.1)
    congr 1
    conv_lhs => rw [← ut3_coords g₁.1, ← ut3_coords g₂.1]
    simp [ha₁, ha₂]

@[simp]
theorem ut3SubgroupHMulEquiv_apply (g : ut3SubgroupH) :
    ut3SubgroupHMulEquiv g = Multiplicative.ofAdd (ut3CoordB g.1, ut3CoordC g.1) := by
  rfl

@[simp]
theorem ut3SubgroupHMulEquiv_symm_apply (v : Multiplicative (ZMod 3 × ZMod 3)) :
    (ut3SubgroupHMulEquiv.symm v : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) =
      ut3 0 v.toAdd.1 v.toAdd.2 := by
  rfl

/-- The subgroup $H = \{g(0, b, c)\}$ has order $3^2 = 9$. -/
theorem card_ut3SubgroupH : Nat.card ut3SubgroupH = 9 := by
  rw [Nat.card_congr ut3SubgroupHMulEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_prod, Nat.card_zmod]

/-- The subgroup $H$ has index $[\mathrm{UT}_3(\mathbb{F}_3) : H] = 27 / 9 = 3$. -/
theorem index_ut3SubgroupH : ut3SubgroupH.index = 3 := by
  have hmul := Subgroup.index_mul_card ut3SubgroupH
  rw [card_ut3SubgroupH, card_ut3_zmod3] at hmul
  omega

/-- Two elements $g(a, b, c)$ and $g(a', b', c')$ of $\mathrm{UT}_3(\mathbb{F}_3)$ lie in the same
right coset of $H$ if and only if $a = a'$. -/
theorem rightRel_ut3SubgroupH_iff (a b c a' b' c' : ZMod 3) :
    QuotientGroup.rightRel ut3SubgroupH (ut3 a b c) (ut3 a' b' c') ↔ a = a' := by
  rw [QuotientGroup.rightRel_apply, ut3_inv, ut3_mul, mem_ut3SubgroupH_iff, ut3CoordA_ut3,
    add_neg_eq_zero, eq_comm]

/-- Two elements of $\mathrm{UT}_3(\mathbb{F}_3)$ lie in the same right coset of $H$ if and only if
their $(0, 1)$-coordinates coincide. -/
theorem rightRel_ut3SubgroupH_coord_iff
    (g g' : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    QuotientGroup.rightRel ut3SubgroupH g g' ↔ ut3CoordA g = ut3CoordA g' := by
  conv_lhs => rw [← ut3_coords g, ← ut3_coords g']
  exact rightRel_ut3SubgroupH_iff _ _ _ _ _ _

/-- Bijection between the right cosets $H \backslash \mathrm{UT}_3(\mathbb{F}_3)$ and $\mathbb{F}_3$
sending $H g(a, b, c) \mapsto a$, with inverse $n \mapsto H g(n, 0, 0)$ corresponding to the three
right-coset representatives $g(0, 0, 0), g(1, 0, 0), g(2, 0, 0)$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3RightCosetEquiv :
    Quotient (QuotientGroup.rightRel ut3SubgroupH) ≃ ZMod 3 where
  toFun := Quotient.lift ut3CoordA fun g g' h ↦ (rightRel_ut3SubgroupH_coord_iff g g').mp h
  invFun n := Quotient.mk'' (ut3 n 0 0)
  left_inv x := Quotient.inductionOn' x fun g ↦ Quotient.sound' <|
    (rightRel_ut3SubgroupH_coord_iff (ut3 (ut3CoordA g) 0 0) g).mpr (ut3CoordA_ut3 _ _ _)
  right_inv n := ut3CoordA_ut3 n 0 0

@[simp]
theorem ut3RightCosetEquiv_mk (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3RightCosetEquiv (Quotient.mk'' g) = ut3CoordA g := by
  rfl

@[simp]
theorem ut3RightCosetEquiv_symm_apply (n : ZMod 3) :
    ut3RightCosetEquiv.symm n = Quotient.mk'' (ut3 n 0 0) := by
  rfl

end Papers.arxiv_2507_08397
