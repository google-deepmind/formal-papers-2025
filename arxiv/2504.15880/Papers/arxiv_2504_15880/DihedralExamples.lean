module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "On key exchange
   protocol based on Two-side multiplication action", arXiv:2504.15880 (v2),
   https://arxiv.org/abs/2504.15880v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2504_15880.DihedralProtocol
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Dihedral Protocol Basis Errata and Finite-Field Cryptanalysis Examples

This module formalizes two complementary parts of Section 2.2 (`\subsection{Finite ring}`,
lines 442–454) of Alvaro Otero Sanchez, *On key exchange protocol based on Two-side multiplication
action* (`arXiv:2504.15880v2`):

1. **Counterexamples to literal Equations (14)–(15) (`Arkiv.tex:446-454`)**:
   - `errata_dihedralA2_missing_y`: $1 = \overline{x^0} \in R_1$, yet $1 \notin R_2$ and
     $1 \notin A_2$.
   - `errata_dihedralA2_even_missing_midpoint`: for $m = 4$, $\overline{x^2 y} \in A_2$ lies
     outside the $K$-span of $\{\overline{y}, \overline{x y} + \overline{x^{-1} y}\}$.
   - `errata_dihedralA2_odd_swapped_formula`: for $m = 3$, $\overline{x^{3/2} y} \notin A_2$ and
     $\overline{x y} + \overline{x^{-1} y} \in A_2$ lies outside $\mathrm{span}_K\{\overline{y}\}$.
2. **Concrete Finite-Field `AdjoinRoot` Non-Vacuity Witnesses**:
   - **Odd $m = 3$ over $\mathbb{F}_4 = \mathrm{AdjoinRoot}(X^2 + X + 1 : (\mathrm{ZMod}\ 2)[X])$**:
     `F4Poly`, `irreducible_F4Poly`, `tF4`, `oddBasisR1`, `oddBasisA2`, and
     `exists_nontrivial_dihedral_attack_odd`.
   - **Even $m = 4$ over $\mathbb{F}_9 = \mathrm{AdjoinRoot}(X^2 + 1 : (\mathrm{ZMod}\ 3)[X])$**:
     `F9Poly`, `irreducible_F9Poly`, `tF9`, `evenBasisR1`, `evenBasisA2`, and
     `exists_nontrivial_dihedral_attack_even`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15880

/-! ### 1. Counterexamples to Literal Equations (14)–(15) -/

section LiteralBasisErrata

private noncomputable def coordFunc {m : ℕ} {K : Type*} [CommRing K] [NeZero m] (t : Kˣ)
    [Fact (t ^ m = 1)] (h : DihedralGroup m) : DihedralTwistedRing m t →ₗ[K] K :=
  (TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m) (dihedralCocycle (m := m) t)).constr K
    fun g ↦ if g = h then 1 else 0

private lemma coordFunc_of {m : ℕ} {K : Type*} [CommRing K] [NeZero m] (t : Kˣ)
    [Fact (t ^ m = 1)] (g h : DihedralGroup m) :
    coordFunc t h (TauCeti.TwistedMonoidAlgebra.of g) = if g = h then 1 else 0 :=
  TauCeti.TwistedMonoidAlgebra.constr_of _ g

private lemma not_mem_dihedralR2_of_coord_rot {m : ℕ} {K : Type*} [CommRing K] [NeZero m]
    (t : Kˣ) [Fact (t ^ m = 1)] {x : DihedralTwistedRing m t} (i : ZMod m)
    (hx : coordFunc t (dihedralRot i) x ≠ 0) : x ∉ dihedralR2 t := by
  rintro ⟨r, rfl⟩; apply hx
  simp only [mkDihedralR2_def, map_sum, map_smul, coordFunc_of, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : dihedralRefl j ≠ dihedralRot i := by rw [dihedralRefl_def, dihedralRot_def]; simp
  simp [hne]

/-- **Erratum witness (missing right factor $y$ in Equations (14)–(15), `Arkiv.tex:448,452`)**:
over any nontrivial commutative ring $K$, $1 = \overline{x^0}$ belongs to $R_1$ but lies in neither
$R_2$ nor $A_2$. -/
theorem errata_dihedralA2_missing_y {m : ℕ} {K : Type*} [CommRing K] [Nontrivial K] [NeZero m]
    (t : Kˣ) [Fact (t ^ m = 1)] :
    (1 : DihedralTwistedRing m t) ∈ dihedralR1 t ∧
      (1 : DihedralTwistedRing m t) ∉ dihedralR2 t ∧
      (1 : DihedralTwistedRing m t) ∉ dihedralA2 t := by
  have honeR1 : (1 : DihedralTwistedRing m t) ∈ dihedralR1 t :=
    ⟨fun i ↦ if i = 0 then 1 else 0, by
      simp [mkDihedralR1_def, ← TauCeti.TwistedMonoidAlgebra.of_one,
        show dihedralRot (0 : ZMod m) = 1 from rfl]⟩
  have hrepr : coordFunc t (dihedralRot 0) (1 : DihedralTwistedRing m t) ≠ 0 := by
    rw [← TauCeti.TwistedMonoidAlgebra.of_one,
      show (1 : DihedralGroup m) = dihedralRot (0 : ZMod m) from rfl, coordFunc_of]; simp
  have honeR2 := not_mem_dihedralR2_of_coord_rot t 0 hrepr
  exact ⟨honeR1, honeR2, fun h ↦ honeR2 (dihedralA2_subset_dihedralR2 t h)⟩

private lemma coordFunc_refl_mkDihedralR2 {m : ℕ} {K : Type*} [CommRing K] [NeZero m] (t : Kˣ)
    [Fact (t ^ m = 1)] (r : ZMod m → K) (j : ZMod m) :
    coordFunc t (dihedralRefl j) (mkDihedralR2 t r) = r j := by
  simp only [mkDihedralR2_def, map_sum, map_smul, coordFunc_of, smul_eq_mul]
  have hinj : ∀ x : ZMod m, (dihedralRefl x = dihedralRefl j) ↔ x = j := fun x ↦ by
    rw [dihedralRefl_def, dihedralRefl_def, DihedralGroup.sr.injEq, neg_inj]
  simp [hinj]

/-- **Erratum witness (even case $m = 4$ missing midpoint $\overline{x^{m/2} y}$ in Equation (14),
`Arkiv.tex:448`)**: over any nontrivial commutative ring $K$, $\overline{x^2 y} \in A_2$ does not
belong to the $K$-span of $\{\overline{y}, \overline{x y} + \overline{x^{-1} y}\}$. -/
theorem errata_dihedralA2_even_missing_midpoint {K : Type*} [CommRing K] [Nontrivial K]
    (t : Kˣ) [Fact (t ^ 4 = 1)] :
    let S_even_lit : Submodule K (DihedralTwistedRing 4 t) :=
      Submodule.span K
        {TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 0),
          TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 1) +
            TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-1))}
    TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (2 : ZMod 4)) ∈ dihedralA2 t ∧
      TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (2 : ZMod 4)) ∉ S_even_lit := by
  intro S_even_lit
  refine ⟨⟨fun i ↦ if i = (2 : ZMod 4) then 1 else 0, fun i ↦ ?_, by
      simp [mkDihedralR2_def]⟩, ?_⟩
  · have hneg : (-i = (2 : ZMod 4)) ↔ (i = (2 : ZMod 4)) := by decide +revert
    simp [hneg]
  · rw [Submodule.mem_span_pair]; rintro ⟨a, b, hab⟩
    have hcoeff := congrArg (coordFunc (m := 4) t (dihedralRefl (2 : ZMod 4))) hab
    have h02 : dihedralRefl (0 : ZMod 4) ≠ dihedralRefl (2 : ZMod 4) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    have h12 : dihedralRefl (1 : ZMod 4) ≠ dihedralRefl (2 : ZMod 4) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    have hn12 : dihedralRefl (-1 : ZMod 4) ≠ dihedralRefl (2 : ZMod 4) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    simp only [map_add, map_smul, coordFunc_of, smul_eq_mul, h02, h12, hn12, ite_false,
      ite_true, mul_zero, add_zero] at hcoeff; exact one_ne_zero hcoeff.symm

/-- **Erratum witness (odd case $m = 3$ in Equation (15), `Arkiv.tex:452`)**: over any nontrivial
commutative ring $K$: (a) $\overline{x^{3/2} y} \notin A_2$; and
(b) $\overline{x y} + \overline{x^{-1} y} \in A_2$ lies outside $\mathrm{span}_K\{\overline{y}\}$.
-/
theorem errata_dihedralA2_odd_swapped_formula {K : Type*} [CommRing K] [Nontrivial K]
    (t : Kˣ) [Fact (t ^ 3 = 1)] :
    (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl ((3 / 2 : ℕ) : ZMod 3)) :
        DihedralTwistedRing 3 t) ∉ dihedralA2 t ∧
      ((TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (1 : ZMod 3)) :
          DihedralTwistedRing 3 t) +
          TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-1 : ZMod 3)) ∈ dihedralA2 t ∧
        (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (1 : ZMod 3)) :
            DihedralTwistedRing 3 t) +
            TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-1 : ZMod 3)) ∉
          Submodule.span K {TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (0 : ZMod 3))}) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, hr, hmk⟩
    have h1 := congrArg (coordFunc (m := 3) t (dihedralRefl (1 : ZMod 3))) hmk
    have hn1 := congrArg (coordFunc (m := 3) t (dihedralRefl (-1 : ZMod 3))) hmk
    have heq : dihedralRefl ((3 / 2 : ℕ) : ZMod 3) = dihedralRefl (1 : ZMod 3) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    have hne : dihedralRefl ((3 / 2 : ℕ) : ZMod 3) ≠ dihedralRefl (-1 : ZMod 3) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    rw [coordFunc_refl_mkDihedralR2, coordFunc_of, heq] at h1; simp only [ite_true] at h1
    rw [coordFunc_refl_mkDihedralR2, coordFunc_of] at hn1; simp only [hne, ite_false] at hn1
    exact one_ne_zero (h1.trans ((hr 1).symm.trans hn1.symm))
  · refine ⟨fun i ↦ if i = (1 : ZMod 3) ∨ i = (-1 : ZMod 3) then 1 else 0, fun i ↦ ?_, ?_⟩
    · have hiff : (-i = (1 : ZMod 3) ∨ -i = (-1 : ZMod 3)) ↔
          (i = (1 : ZMod 3) ∨ i = (-1 : ZMod 3)) := by decide +revert
      simp only [hiff]
    · simp only [mkDihedralR2_def, ite_smul, one_smul, zero_smul]
      have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, -1} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp
  · rw [Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
    have h01 : dihedralRefl (0 : ZMod 3) ≠ dihedralRefl (1 : ZMod 3) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    have hn11 : dihedralRefl (-1 : ZMod 3) ≠ dihedralRefl (1 : ZMod 3) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    have hcoeff := congrArg (coordFunc (m := 3) t (dihedralRefl (1 : ZMod 3))) ha
    simp only [map_add, map_smul, coordFunc_of, smul_eq_mul, h01, hn11, ite_false, ite_true,
      mul_zero, add_zero] at hcoeff; exact one_ne_zero hcoeff.symm

end LiteralBasisErrata

/-! ### 2. Concrete Finite-Field `AdjoinRoot` Non-Vacuity Witnesses -/
section FiniteFieldWitnesses

private lemma irreducible_quad_zmod {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = 2) (hnot : ∀ x : ZMod p, ¬ f.IsRoot x) : Irreducible f :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) hnot

private lemma root_ne_one_of_natDegree_two {K : Type*} [Field K] {f : Polynomial K}
    (hf : f.natDegree = 2) (hroot : AdjoinRoot.root f = 1) : False := by
  have hmk : AdjoinRoot.mk f (Polynomial.X - 1) = 0 := by simp [AdjoinRoot.mk_X, hroot]
  rw [AdjoinRoot.mk_eq_zero] at hmk
  have hle := Polynomial.natDegree_le_of_dvd hmk (Polynomial.X_sub_C_ne_zero 1)
  rw [hf, show (Polynomial.X - 1 : Polynomial K).natDegree = 1 from by
    simpa using Polynomial.natDegree_X_sub_C (1 : K)] at hle; omega

private lemma refl_pair_mem_dihedralA2 {m : ℕ} {K : Type*} [CommRing K] [NeZero m]
    (t : Kˣ) [Fact (t ^ m = 1)] (c : K) (j₀ : ZMod m) :
    c • (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl j₀) +
      TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-j₀))) ∈ dihedralA2 t := by
  refine ⟨fun j ↦ (if j = j₀ then c else 0) + (if j = -j₀ then c else 0), fun j ↦ ?_, ?_⟩
  · simp only [neg_eq_iff_eq_neg, neg_neg, add_comm]
  · simp only [mkDihedralR2_def, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_add]

/-! #### Odd case $m = 3$ over $\mathbb{F}_4 = \mathrm{AdjoinRoot}(X^2 + X + 1)$ -/

/-- Minimal polynomial $X^2 + X + 1$ over $\mathbb{F}_2$ defining
$\mathbb{F}_4 = \mathrm{AdjoinRoot}(X^2 + X + 1)$. -/
noncomputable def F4Poly : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1

private lemma F4Poly_natDegree : F4Poly.natDegree = 2 := by dsimp [F4Poly]; compute_degree!

/-- Irreducibility of $X^2 + X + 1$ over $\mathbb{F}_2$, giving `Field (AdjoinRoot F4Poly)`. -/
theorem irreducible_F4Poly : Irreducible F4Poly := by
  refine irreducible_quad_zmod F4Poly_natDegree fun x hx ↦ ?_
  rw [Polynomial.IsRoot, F4Poly] at hx
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hx
  fin_cases x <;> revert hx <;> decide

instance instFactIrreducibleF4Poly : Fact (Irreducible F4Poly) := ⟨irreducible_F4Poly⟩

private lemma two_eq_zero_F4 (x : AdjoinRoot F4Poly) : x + x = 0 := by
  have h2 : ((2 : ℕ) : AdjoinRoot F4Poly) = 0 := by
    rw [← map_natCast (AdjoinRoot.of F4Poly), show ((2 : ℕ) : ZMod 2) = 0 from rfl, map_zero]
  rw [← two_nsmul, nsmul_eq_mul, h2, zero_mul]

private lemma neg_eq_self_F4 (x : AdjoinRoot F4Poly) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (two_eq_zero_F4 x)

private lemma root_F4Poly_sq : AdjoinRoot.root F4Poly ^ 2 = AdjoinRoot.root F4Poly + 1 := by
  have h0 : AdjoinRoot.root F4Poly ^ 2 + AdjoinRoot.root F4Poly + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root F4Poly
    rw [F4Poly, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one] at h; exact h
  have h1 : AdjoinRoot.root F4Poly ^ 2 = -(AdjoinRoot.root F4Poly + 1) := by linear_combination h0
  rw [neg_add, neg_eq_self_F4, neg_eq_self_F4] at h1; exact h1

private lemma root_F4Poly_cube : AdjoinRoot.root F4Poly ^ 3 = 1 := by
  calc
    AdjoinRoot.root F4Poly ^ 3 = AdjoinRoot.root F4Poly * AdjoinRoot.root F4Poly ^ 2 := by ring
    _ = AdjoinRoot.root F4Poly * (AdjoinRoot.root F4Poly + 1) := by rw [root_F4Poly_sq]
    _ = (AdjoinRoot.root F4Poly ^ 2 + AdjoinRoot.root F4Poly) := by rw [mul_add, mul_one, ← sq]
    _ = (AdjoinRoot.root F4Poly + AdjoinRoot.root F4Poly) + 1 := by
        rw [root_F4Poly_sq, add_right_comm]
    _ = 1 := by rw [two_eq_zero_F4, zero_add]

/-- Primitive $3$-rd root of unity $t \in \mathbb{F}_4^\times$ given by `AdjoinRoot.root F4Poly`. -/
noncomputable def tF4 : (AdjoinRoot F4Poly)ˣ where
  val := AdjoinRoot.root F4Poly; inv := AdjoinRoot.root F4Poly ^ 2
  val_inv := by rw [← pow_succ', root_F4Poly_cube]
  inv_val := by rw [← pow_succ, root_F4Poly_cube]

instance instFactTF4Pow : Fact (tF4 ^ 3 = 1) :=
  ⟨Units.ext (by simpa [tF4] using root_F4Poly_cube)⟩

/-- $t_{\mathbb{F}_4}^1 \neq 1$. -/
theorem tF4_pow_one_ne_one : tF4 ^ 1 ≠ 1 := fun h ↦
  root_ne_one_of_natDegree_two F4Poly_natDegree (by simpa [tF4] using congrArg Units.val h)

/-- $t_{\mathbb{F}_4}^2 \neq 1$. -/
theorem tF4_pow_two_ne_one : tF4 ^ 2 ≠ 1 := by
  intro h; have hval : AdjoinRoot.root F4Poly ^ 2 = 1 := by simpa [tF4] using congrArg Units.val h
  rw [root_F4Poly_sq] at hval
  have hroot : AdjoinRoot.root F4Poly = 0 :=
    add_right_cancel (b := (1 : AdjoinRoot F4Poly)) (by simpa using hval)
  have hmk : AdjoinRoot.mk F4Poly Polynomial.X = 0 := by simpa [AdjoinRoot.mk_X] using hroot
  rw [AdjoinRoot.mk_eq_zero] at hmk
  have hle := Polynomial.natDegree_le_of_dvd hmk Polynomial.X_ne_zero
  rw [F4Poly_natDegree, Polynomial.natDegree_X] at hle; omega

/-- Explicit $\mathbb{F}_2$-basis of $R_1 \subseteq \mathbb{F}_4^\alpha D_6$ indexed by
`Fin 2 × ZMod 3`: $(i, j) \mapsto t^i \overline{x^j}$. -/
noncomputable def oddBasisR1 (p : Fin 2 × ZMod 3) : DihedralTwistedRing 3 tF4 :=
  ((tF4 ^ p.1.1 : (AdjoinRoot F4Poly)ˣ) : AdjoinRoot F4Poly) •
    TauCeti.TwistedMonoidAlgebra.of (dihedralRot p.2)

/-- Explicit $\mathbb{F}_2$-basis of $A_2 \subseteq \mathbb{F}_4^\alpha D_6$ indexed by
`Fin 2 × Fin 2`: $(i, 0) \mapsto t^i \overline{y}$ and
$(i, 1) \mapsto t^i (\overline{x y} + \overline{x^{-1} y})$. -/
noncomputable def oddBasisA2 (p : Fin 2 × Fin 2) : DihedralTwistedRing 3 tF4 :=
  ((tF4 ^ p.1.1 : (AdjoinRoot F4Poly)ˣ) : AdjoinRoot F4Poly) •
    if p.2 = 0 then TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 0)
    else TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 1) +
      TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-1))

private lemma oddBasisR1_mem_dihedralR1 (p : Fin 2 × ZMod 3) : oddBasisR1 p ∈ dihedralR1 tF4 :=
  ⟨fun j ↦ if j = p.2 then ((tF4 ^ p.1.1 : (AdjoinRoot F4Poly)ˣ) : AdjoinRoot F4Poly) else 0,
    by simp [oddBasisR1, mkDihedralR1_def]⟩

private lemma oddBasisA2_mem_dihedralA2 (p : Fin 2 × Fin 2) : oddBasisA2 p ∈ dihedralA2 tF4 := by
  rcases p with ⟨i, k⟩
  fin_cases k
  · exact ⟨fun j ↦ if j = 0 then ((tF4 ^ i.1 : (AdjoinRoot F4Poly)ˣ) : AdjoinRoot F4Poly) else 0,
      fun j ↦ by simp, by simp [oddBasisA2, mkDihedralR2_def]⟩
  · simpa [oddBasisA2] using refl_pair_mem_dihedralA2 tF4
      ((tF4 ^ i.1 : (AdjoinRoot F4Poly)ˣ) : AdjoinRoot F4Poly) (1 : ZMod 3)

private lemma zmodPow_tF4_one :
    ((zmodPow tF4 (1 : ZMod 3) : (AdjoinRoot F4Poly)ˣ) : AdjoinRoot F4Poly) =
      (tF4 : AdjoinRoot F4Poly) := by simp [zmodPow_def, show (1 : ZMod 3).val = 1 from rfl]

private lemma zmodPow_tF4_two :
    ((zmodPow tF4 (2 : ZMod 3) : (AdjoinRoot F4Poly)ˣ) : AdjoinRoot F4Poly) =
      (tF4 ^ 2 : AdjoinRoot F4Poly) := by simp [zmodPow_def, show (2 : ZMod 3).val = 2 from rfl]

/-- **Concrete finite-field non-vacuity witness for odd $m = 3$ over $\mathbb{F}_4$**:
there exist $h \in \mathbb{F}_4^\alpha D_6$, Alice/Bob secret pairs
$(g_1, k_1), (g_2, k_2) \in R_1 \times A_2$, and an $\mathbb{F}_2$-linear system solution $z$ in
`oddBasisR1`, `oddBasisA2` with $g_1 h \neq h g_1$, distinct public keys, nonzero shared secret
key, and exact shared-key recovery via `adjointAttackEval`. -/
theorem exists_nontrivial_dihedral_attack_odd :
    ∃ (h g₁ g₂ k₁ k₂ : DihedralTwistedRing 3 tF4)
      (z : (Fin 2 × ZMod 3) → (Fin 2 × Fin 2) → ZMod 2),
      g₁ ∈ dihedralR1 tF4 ∧ g₂ ∈ dihedralR1 tF4 ∧
      k₁ ∈ dihedralA2 tF4 ∧ k₂ ∈ dihedralA2 tF4 ∧
      g₁ * h ≠ h * g₁ ∧
      twoSidedPublicKey h g₁ k₁ ≠ twoSidedPublicKey h g₂ k₂ ∧
      bobAdjointSharedKey (dihedralStar tF4) g₂ k₂ (twoSidedPublicKey h g₁ k₁) ≠ 0 ∧
      adjointBilinearExpansion z oddBasisR1 h oddBasisA2 = twoSidedPublicKey h g₁ k₁ ∧
      adjointAttackEval (dihedralStar tF4) z oddBasisR1 (twoSidedPublicKey h g₂ k₂) oddBasisA2 =
        bobAdjointSharedKey (dihedralStar tF4) g₂ k₂ (twoSidedPublicKey h g₁ k₁) ∧
      adjointAttackEval (dihedralStar tF4) z oddBasisR1 (twoSidedPublicKey h g₂ k₂) oddBasisA2 =
        aliceAdjointSharedKey (dihedralStar tF4) g₁ k₁ (twoSidedPublicKey h g₂ k₂) := by
  let h : DihedralTwistedRing 3 tF4 := TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 0)
  let g₁ : DihedralTwistedRing 3 tF4 := TauCeti.TwistedMonoidAlgebra.of (dihedralRot 1)
  let g₂ : DihedralTwistedRing 3 tF4 := TauCeti.TwistedMonoidAlgebra.of (dihedralRot 2)
  let k₁ : DihedralTwistedRing 3 tF4 := TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 0)
  let k₂ : DihedralTwistedRing 3 tF4 :=
    TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 1) +
      TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-1))
  have hg₁ : g₁ ∈ dihedralR1 tF4 := ⟨fun i ↦ if i = 1 then 1 else 0, by simp [g₁, mkDihedralR1_def]⟩
  have hg₂ : g₂ ∈ dihedralR1 tF4 := ⟨fun i ↦ if i = 2 then 1 else 0, by simp [g₂, mkDihedralR1_def]⟩
  have hk₁ : k₁ ∈ dihedralA2 tF4 :=
    ⟨fun i ↦ if i = 0 then 1 else 0, fun i ↦ by simp, by simp [k₁, mkDihedralR2_def]⟩
  have hk₂ : k₂ ∈ dihedralA2 tF4 := by
    simpa [k₂] using refl_pair_mem_dihedralA2 tF4 (1 : AdjoinRoot F4Poly) (1 : ZMod 3)
  have hnoncomm : g₁ * h ≠ h * g₁ := by
    intro hEq; have hc := congrArg (coordFunc (m := 3) tF4 (dihedralRefl 1)) hEq
    have hL : g₁ * h = TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 1) := by
      simp [g₁, h, TauCeti.TwistedMonoidAlgebra.of_mul_of]
    have hR : h * g₁ = (tF4 : AdjoinRoot F4Poly) •
        TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-1)) := by
      simp [g₁, h, TauCeti.TwistedMonoidAlgebra.of_mul_of, zmodPow_tF4_one]
    rw [hL, hR, map_smul, coordFunc_of, coordFunc_of] at hc
    have hne : dihedralRefl (-1 : ZMod 3) ≠ dihedralRefl (1 : ZMod 3) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    simp only [ite_true, hne, ite_false, smul_eq_mul, mul_zero] at hc; exact one_ne_zero hc
  have hpk1 : twoSidedPublicKey h g₁ k₁ = TauCeti.TwistedMonoidAlgebra.of (dihedralRot 1) := by
    simp [g₁, h, k₁, TauCeti.TwistedMonoidAlgebra.of_mul_of]
  have hpk2 : twoSidedPublicKey h g₂ k₂ =
      (tF4 : AdjoinRoot F4Poly) • TauCeti.TwistedMonoidAlgebra.of (dihedralRot 1) +
        (tF4 ^ 2 : AdjoinRoot F4Poly) • TauCeti.TwistedMonoidAlgebra.of (dihedralRot 0) := by
    simp only [twoSidedPublicKey_def, g₂, h, k₂, mul_add, TauCeti.TwistedMonoidAlgebra.of_mul_of,
      dihedralCocycle_dihedralRot_left, Units.val_one, one_smul, dihedralRot_mul_dihedralRefl,
      add_zero, dihedralCocycle_dihedralRefl_dihedralRefl, dihedralRefl_mul_dihedralRefl,
      show (-1 : ZMod 3) = 2 from rfl, zmodPow_tF4_one, zmodPow_tF4_two]
    rw [show (2 : ZMod 3) - 1 = 1 from by decide, show (2 : ZMod 3) - 2 = 0 from by decide]
  have hpk_ne : twoSidedPublicKey h g₁ k₁ ≠ twoSidedPublicKey h g₂ k₂ := by
    intro hEq; have hc := congrArg (coordFunc (m := 3) tF4 (dihedralRot 0)) hEq
    rw [hpk1, hpk2, map_add, map_smul, map_smul, coordFunc_of, coordFunc_of] at hc
    have h10 : dihedralRot (1 : ZMod 3) ≠ dihedralRot (0 : ZMod 3) := by
      rw [dihedralRot_def, dihedralRot_def]; decide
    simp only [h10, ite_false, ite_true, smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    exact (pow_ne_zero 2 tF4.ne_zero) hc.symm
  have hshared_ne :
      bobAdjointSharedKey (dihedralStar tF4) g₂ k₂ (twoSidedPublicKey h g₁ k₁) ≠ 0 := by
    intro hZero
    have hbob : bobAdjointSharedKey (dihedralStar tF4) g₂ k₂ (twoSidedPublicKey h g₁ k₁) =
        (tF4 ^ 2 : AdjoinRoot F4Poly) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 1) +
          (tF4 : AdjoinRoot F4Poly) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 2) := by
      simp only [bobAdjointSharedKey_def, hpk1, g₂, k₂, map_add, dihedralStar_of_dihedralRefl,
        mul_add, mul_smul_comm, TauCeti.TwistedMonoidAlgebra.of_mul_of,
        dihedralCocycle_dihedralRot_left, Units.val_one, one_smul, dihedralRot_mul_dihedralRot,
        dihedralRot_mul_dihedralRefl, show (-1 : ZMod 3) = 2 from rfl,
        show -(2 : ZMod 3) = 1 from rfl, zmodPow_tF4_two, zmodPow_tF4_one]
      rw [show (2 : ZMod 3) + 1 + 1 = 1 from by decide,
        show (2 : ZMod 3) + 1 + 2 = 2 from by decide]
    have hc := congrArg (coordFunc (m := 3) tF4 (dihedralRefl 2)) hZero
    rw [hbob, map_zero, map_add, map_smul, map_smul, coordFunc_of, coordFunc_of] at hc
    have h12 : dihedralRefl (1 : ZMod 3) ≠ dihedralRefl (2 : ZMod 3) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    simp only [h12, ite_false, ite_true, smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    exact tF4.ne_zero hc
  have hg₁s : g₁ ∈ Submodule.span (ZMod 2) (Set.range oddBasisR1) :=
    Submodule.subset_span ⟨(0, 1), by simp [oddBasisR1, g₁]⟩
  have hk₁s : k₁ ∈ Submodule.span (ZMod 2) (Set.range oddBasisA2) :=
    Submodule.subset_span ⟨(0, 0), by simp [oddBasisA2, k₁]⟩
  obtain ⟨z, hz⟩ := exists_adjointBilinearExpansion_eq (F := ZMod 2) h hg₁s hk₁s
  obtain ⟨hrec1, hrec2⟩ := dihedral_attack_key_recovery tF4 oddBasisR1_mem_dihedralR1
    oddBasisA2_mem_dihedralA2 hg₁ hg₂ hk₁ hk₂ h z hz
  exact ⟨h, g₁, g₂, k₁, k₂, z, hg₁, hg₂, hk₁, hk₂, hnoncomm, hpk_ne, hshared_ne, hz, hrec1, hrec2⟩

/-! #### Even case $m = 4$ over $\mathbb{F}_9 = \mathrm{AdjoinRoot}(X^2 + 1)$ -/

/-- Minimal polynomial $X^2 + 1$ over $\mathbb{F}_3$ defining
$\mathbb{F}_9 = \mathrm{AdjoinRoot}(X^2 + 1)$. -/
noncomputable def F9Poly : Polynomial (ZMod 3) := Polynomial.X ^ 2 + 1

private lemma F9Poly_natDegree : F9Poly.natDegree = 2 := by dsimp [F9Poly]; compute_degree!
private lemma F9Poly_monic : F9Poly.Monic := by dsimp [F9Poly]; monicity!

/-- Irreducibility of $X^2 + 1$ over $\mathbb{F}_3$, equipping `AdjoinRoot F9Poly` with a
`Field` instance (`AdjoinRoot.instField`). -/
theorem irreducible_F9Poly : Irreducible F9Poly := by
  refine irreducible_quad_zmod F9Poly_natDegree fun x hx ↦ ?_
  rw [Polynomial.IsRoot, F9Poly] at hx
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hx
  fin_cases x <;> revert hx <;> decide

instance instFactIrreducibleF9Poly : Fact (Irreducible F9Poly) := ⟨irreducible_F9Poly⟩

private lemma root_F9Poly_sq : AdjoinRoot.root F9Poly ^ 2 = -1 := by
  have h0 := AdjoinRoot.eval₂_root F9Poly
  rw [F9Poly, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma root_F9Poly_pow_four : AdjoinRoot.root F9Poly ^ 4 = 1 := by
  calc
    AdjoinRoot.root F9Poly ^ 4 = (AdjoinRoot.root F9Poly ^ 2) ^ 2 := by ring
    _ = 1 := by rw [root_F9Poly_sq]; ring

/-- Primitive $4$-th root of unity $t \in \mathbb{F}_9^\times$ given by `AdjoinRoot.root F9Poly`. -/
noncomputable def tF9 : (AdjoinRoot F9Poly)ˣ where
  val := AdjoinRoot.root F9Poly; inv := -AdjoinRoot.root F9Poly
  val_inv := by rw [mul_neg, ← sq, root_F9Poly_sq, neg_neg]
  inv_val := by rw [neg_mul, ← sq, root_F9Poly_sq, neg_neg]

instance instFactTF9Pow : Fact (tF9 ^ 4 = 1) :=
  ⟨Units.ext (by simpa [tF9] using root_F9Poly_pow_four)⟩

/-- $t_{\mathbb{F}_9}^1 \neq 1$. -/
theorem tF9_pow_one_ne_one : tF9 ^ 1 ≠ 1 := fun h ↦
  root_ne_one_of_natDegree_two F9Poly_natDegree (by simpa [tF9] using congrArg Units.val h)

/-- $t_{\mathbb{F}_9}^2 \neq 1$. -/
theorem tF9_pow_two_ne_one : tF9 ^ 2 ≠ 1 := by
  intro h; have hval : AdjoinRoot.root F9Poly ^ 2 = 1 := by simpa [tF9] using congrArg Units.val h
  rw [root_F9Poly_sq] at hval
  have h2 : AdjoinRoot.of F9Poly (2 : ZMod 3) = AdjoinRoot.of F9Poly 0 := by
    have h1 : (1 + 1 : AdjoinRoot F9Poly) = 0 := by linear_combination -hval
    rw [map_zero, show (2 : ZMod 3) = 1 + 1 from rfl, map_add, map_one]; exact h1
  have hdeg : (0 : WithBot ℕ) < F9Poly.degree := by
    rw [Polynomial.degree_eq_natDegree F9Poly_monic.ne_zero, F9Poly_natDegree]; decide
  exact (by decide : (2 : ZMod 3) ≠ 0)
    (AdjoinRoot.of.injective_of_monic_of_degree_pos F9Poly_monic hdeg h2)

/-- $t_{\mathbb{F}_9}^3 \neq 1$. -/
theorem tF9_pow_three_ne_one : tF9 ^ 3 ≠ 1 := by
  intro h
  have h1 : tF9 = 1 := by
    calc
      tF9 = tF9 ^ 4 * (tF9 ^ 3)⁻¹ := by group
      _ = 1 := by rw [Fact.out (p := tF9 ^ 4 = 1), h, inv_one, mul_one]
  exact tF9_pow_one_ne_one (by simpa using h1)

/-- Explicit $\mathbb{F}_3$-basis of $R_1 \subseteq \mathbb{F}_9^\alpha D_8$ indexed by
`Fin 2 × ZMod 4`: $(i, j) \mapsto t^i \overline{x^j}$. -/
noncomputable def evenBasisR1 (p : Fin 2 × ZMod 4) : DihedralTwistedRing 4 tF9 :=
  ((tF9 ^ p.1.1 : (AdjoinRoot F9Poly)ˣ) : AdjoinRoot F9Poly) •
    TauCeti.TwistedMonoidAlgebra.of (dihedralRot p.2)

/-- Explicit $\mathbb{F}_3$-basis of $A_2 \subseteq \mathbb{F}_9^\alpha D_8$ indexed by
`Fin 2 × Fin 3`: $(i, 0) \mapsto t^i \overline{y}$,
$(i, 1) \mapsto t^i (\overline{x y} + \overline{x^{-1} y})$, and
$(i, 2) \mapsto t^i \overline{x^2 y}$. -/
noncomputable def evenBasisA2 (p : Fin 2 × Fin 3) : DihedralTwistedRing 4 tF9 :=
  ((tF9 ^ p.1.1 : (AdjoinRoot F9Poly)ˣ) : AdjoinRoot F9Poly) •
    match p.2 with
    | 0 => TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 0)
    | 1 => TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 1) +
        TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-1))
    | 2 => TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 2)

private lemma evenBasisR1_mem_dihedralR1 (p : Fin 2 × ZMod 4) : evenBasisR1 p ∈ dihedralR1 tF9 :=
  ⟨fun j ↦ if j = p.2 then ((tF9 ^ p.1.1 : (AdjoinRoot F9Poly)ˣ) : AdjoinRoot F9Poly) else 0,
    by simp [evenBasisR1, mkDihedralR1_def]⟩

private lemma evenBasisA2_mem_dihedralA2 (p : Fin 2 × Fin 3) : evenBasisA2 p ∈ dihedralA2 tF9 := by
  rcases p with ⟨i, k⟩
  fin_cases k
  · exact ⟨fun j ↦ if j = 0 then ((tF9 ^ i.1 : (AdjoinRoot F9Poly)ˣ) : AdjoinRoot F9Poly) else 0,
      fun j ↦ by simp, by simp [evenBasisA2, mkDihedralR2_def]⟩
  · simpa [evenBasisA2] using refl_pair_mem_dihedralA2 tF9
      ((tF9 ^ i.1 : (AdjoinRoot F9Poly)ˣ) : AdjoinRoot F9Poly) (1 : ZMod 4)
  · refine ⟨fun j ↦ if j = (2 : ZMod 4) then
        ((tF9 ^ i.1 : (AdjoinRoot F9Poly)ˣ) : AdjoinRoot F9Poly) else 0, fun j ↦ ?_, ?_⟩
    · have hiff : (-j = (2 : ZMod 4)) ↔ (j = (2 : ZMod 4)) := by decide +revert
      simp only [hiff]
    · simp [evenBasisA2, mkDihedralR2_def]

private lemma zmodPow_tF9_one :
    ((zmodPow tF9 (1 : ZMod 4) : (AdjoinRoot F9Poly)ˣ) : AdjoinRoot F9Poly) = tF9 := by
  simp [zmodPow_def, show (1 : ZMod 4).val = 1 from rfl]

private lemma zmodPow_tF9_two :
    ((zmodPow tF9 (2 : ZMod 4) : (AdjoinRoot F9Poly)ˣ) : AdjoinRoot F9Poly) = tF9 ^ 2 := by
  simp [zmodPow_def, show (2 : ZMod 4).val = 2 from rfl]

private lemma zmodPow_tF9_three :
    ((zmodPow tF9 (3 : ZMod 4) : (AdjoinRoot F9Poly)ˣ) : AdjoinRoot F9Poly) = tF9 ^ 3 := by
  simp [zmodPow_def, show (3 : ZMod 4).val = 3 from rfl]

/-- **Concrete finite-field non-vacuity witness for even $m = 4$ over $\mathbb{F}_9$**:
there exist $h \in \mathbb{F}_9^\alpha D_8$, Alice/Bob secret pairs
$(g_1, k_1), (g_2, k_2) \in R_1 \times A_2$, and an $\mathbb{F}_3$-linear system solution $z$ in
`evenBasisR1`, `evenBasisA2` with $g_1 h \neq h g_1$, distinct public keys, nonzero shared secret
key, and exact shared-key recovery via `adjointAttackEval`. -/
theorem exists_nontrivial_dihedral_attack_even :
    ∃ (h g₁ g₂ k₁ k₂ : DihedralTwistedRing 4 tF9)
      (z : (Fin 2 × ZMod 4) → (Fin 2 × Fin 3) → ZMod 3),
      g₁ ∈ dihedralR1 tF9 ∧ g₂ ∈ dihedralR1 tF9 ∧
      k₁ ∈ dihedralA2 tF9 ∧ k₂ ∈ dihedralA2 tF9 ∧
      g₁ * h ≠ h * g₁ ∧
      twoSidedPublicKey h g₁ k₁ ≠ twoSidedPublicKey h g₂ k₂ ∧
      bobAdjointSharedKey (dihedralStar tF9) g₂ k₂ (twoSidedPublicKey h g₁ k₁) ≠ 0 ∧
      adjointBilinearExpansion z evenBasisR1 h evenBasisA2 = twoSidedPublicKey h g₁ k₁ ∧
      adjointAttackEval (dihedralStar tF9) z evenBasisR1 (twoSidedPublicKey h g₂ k₂) evenBasisA2 =
        bobAdjointSharedKey (dihedralStar tF9) g₂ k₂ (twoSidedPublicKey h g₁ k₁) ∧
      adjointAttackEval (dihedralStar tF9) z evenBasisR1 (twoSidedPublicKey h g₂ k₂) evenBasisA2 =
        aliceAdjointSharedKey (dihedralStar tF9) g₁ k₁ (twoSidedPublicKey h g₂ k₂) := by
  let h : DihedralTwistedRing 4 tF9 := TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 0)
  let g₁ : DihedralTwistedRing 4 tF9 := TauCeti.TwistedMonoidAlgebra.of (dihedralRot 1)
  let g₂ : DihedralTwistedRing 4 tF9 := TauCeti.TwistedMonoidAlgebra.of (dihedralRot 2)
  let k₁ : DihedralTwistedRing 4 tF9 := TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 2)
  let k₂ : DihedralTwistedRing 4 tF9 :=
    TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 1) +
      TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-1))
  have hg₁ : g₁ ∈ dihedralR1 tF9 := ⟨fun i ↦ if i = 1 then 1 else 0, by simp [g₁, mkDihedralR1_def]⟩
  have hg₂ : g₂ ∈ dihedralR1 tF9 := ⟨fun i ↦ if i = 2 then 1 else 0, by simp [g₂, mkDihedralR1_def]⟩
  have hk₁ : k₁ ∈ dihedralA2 tF9 := by
    refine ⟨fun i ↦ if i = (2 : ZMod 4) then 1 else 0, fun i ↦ ?_, by simp [k₁, mkDihedralR2_def]⟩
    have hiff : (-i = (2 : ZMod 4)) ↔ (i = (2 : ZMod 4)) := by decide +revert
    simp only [hiff]
  have hk₂ : k₂ ∈ dihedralA2 tF9 := by
    simpa [k₂] using refl_pair_mem_dihedralA2 tF9 (1 : AdjoinRoot F9Poly) (1 : ZMod 4)
  have hnoncomm : g₁ * h ≠ h * g₁ := by
    intro hEq; have hc := congrArg (coordFunc (m := 4) tF9 (dihedralRefl 1)) hEq
    have hL : g₁ * h = TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 1) := by
      simp [g₁, h, TauCeti.TwistedMonoidAlgebra.of_mul_of]
    have hR : h * g₁ = (tF9 : AdjoinRoot F9Poly) •
        TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-1)) := by
      simp [g₁, h, TauCeti.TwistedMonoidAlgebra.of_mul_of, zmodPow_tF9_one]
    rw [hL, hR, map_smul, coordFunc_of, coordFunc_of] at hc
    have hne : dihedralRefl (-1 : ZMod 4) ≠ dihedralRefl (1 : ZMod 4) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    simp only [ite_true, hne, ite_false, smul_eq_mul, mul_zero] at hc; exact one_ne_zero hc
  have hpk1 : twoSidedPublicKey h g₁ k₁ =
      (tF9 ^ 2 : AdjoinRoot F9Poly) • TauCeti.TwistedMonoidAlgebra.of (dihedralRot 3) := by
    simp only [twoSidedPublicKey_def, g₁, h, k₁, TauCeti.TwistedMonoidAlgebra.of_mul_of,
      dihedralCocycle_dihedralRot_left, Units.val_one, one_smul, dihedralRot_mul_dihedralRefl,
      add_zero, dihedralCocycle_dihedralRefl_dihedralRefl, dihedralRefl_mul_dihedralRefl,
      zmodPow_tF9_two]
    rw [show (1 : ZMod 4) - 2 = 3 from by decide]
  have hpk2 : twoSidedPublicKey h g₂ k₂ =
      (tF9 : AdjoinRoot F9Poly) • TauCeti.TwistedMonoidAlgebra.of (dihedralRot 1) +
        (tF9 ^ 3 : AdjoinRoot F9Poly) • TauCeti.TwistedMonoidAlgebra.of (dihedralRot 3) := by
    simp only [twoSidedPublicKey_def, g₂, h, k₂, mul_add, TauCeti.TwistedMonoidAlgebra.of_mul_of,
      dihedralCocycle_dihedralRot_left, Units.val_one, one_smul, dihedralRot_mul_dihedralRefl,
      add_zero, dihedralCocycle_dihedralRefl_dihedralRefl, dihedralRefl_mul_dihedralRefl,
      show (-1 : ZMod 4) = 3 from rfl, zmodPow_tF9_one, zmodPow_tF9_three]
    rw [show (2 : ZMod 4) - 1 = 1 from by decide, show (2 : ZMod 4) - 3 = 3 from by decide]
  have hpk_ne : twoSidedPublicKey h g₁ k₁ ≠ twoSidedPublicKey h g₂ k₂ := by
    intro hEq; have hc := congrArg (coordFunc (m := 4) tF9 (dihedralRot 1)) hEq
    rw [hpk1, hpk2, map_add, map_smul, map_smul, map_smul, coordFunc_of, coordFunc_of] at hc
    have h31 : dihedralRot (3 : ZMod 4) ≠ dihedralRot (1 : ZMod 4) := by
      rw [dihedralRot_def, dihedralRot_def]; decide
    simp only [h31, ite_false, ite_true, smul_eq_mul, mul_zero, add_zero, mul_one] at hc
    exact tF9.ne_zero hc.symm
  have hshared_ne :
      bobAdjointSharedKey (dihedralStar tF9) g₂ k₂ (twoSidedPublicKey h g₁ k₁) ≠ 0 := by
    intro hZero
    have hpow5 : (tF9 ^ 2 : AdjoinRoot F9Poly) * (tF9 ^ 3 : AdjoinRoot F9Poly) =
        (tF9 : AdjoinRoot F9Poly) := by
      have h4 := congrArg Units.val (Fact.out (p := tF9 ^ 4 = 1))
      calc
        (tF9 ^ 2 : AdjoinRoot F9Poly) * (tF9 ^ 3 : AdjoinRoot F9Poly) =
            (tF9 ^ 4 : AdjoinRoot F9Poly) * (tF9 : AdjoinRoot F9Poly) := by ring
        _ = 1 * (tF9 : AdjoinRoot F9Poly) := by
            rw [show (tF9 ^ 4 : AdjoinRoot F9Poly) = ((tF9 ^ 4 : (AdjoinRoot F9Poly)ˣ) :
              AdjoinRoot F9Poly) from rfl, h4, Units.val_one]
        _ = tF9 := one_mul _
    have hbob : bobAdjointSharedKey (dihedralStar tF9) g₂ k₂ (twoSidedPublicKey h g₁ k₁) =
        (tF9 : AdjoinRoot F9Poly) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 2) +
          (tF9 ^ 3 : AdjoinRoot F9Poly) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl 0) := by
      simp only [bobAdjointSharedKey_def, hpk1, g₂, k₂, map_add, dihedralStar_of_dihedralRefl,
        show (-1 : ZMod 4) = 3 from rfl, show -(3 : ZMod 4) = 1 from rfl, zmodPow_tF9_three,
        zmodPow_tF9_one, mul_add, mul_smul_comm, smul_mul_assoc,
        TauCeti.TwistedMonoidAlgebra.of_mul_of, dihedralCocycle_dihedralRot_left, Units.val_one,
        one_smul, dihedralRot_mul_dihedralRot, dihedralRot_mul_dihedralRefl, smul_smul]
      rw [show (2 : ZMod 4) + 3 + 1 = 2 from by decide,
        show (2 : ZMod 4) + 3 + 3 = 0 from by decide,
        mul_comm (tF9 ^ 3 : AdjoinRoot F9Poly) (tF9 ^ 2 : AdjoinRoot F9Poly),
        mul_comm (tF9 : AdjoinRoot F9Poly) (tF9 ^ 2 : AdjoinRoot F9Poly), hpow5,
        show (tF9 ^ 2 : AdjoinRoot F9Poly) * (tF9 : AdjoinRoot F9Poly) =
          (tF9 ^ 3 : AdjoinRoot F9Poly) from by ring]
    have hc := congrArg (coordFunc (m := 4) tF9 (dihedralRefl 0)) hZero
    rw [hbob, map_zero, map_add, map_smul, map_smul, coordFunc_of, coordFunc_of] at hc
    have h20 : dihedralRefl (2 : ZMod 4) ≠ dihedralRefl (0 : ZMod 4) := by
      rw [dihedralRefl_def, dihedralRefl_def]; decide
    simp only [h20, ite_false, ite_true, smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    exact (pow_ne_zero 3 tF9.ne_zero) hc
  have hg₁s : g₁ ∈ Submodule.span (ZMod 3) (Set.range evenBasisR1) :=
    Submodule.subset_span ⟨(0, 1), by simp [evenBasisR1, g₁]⟩
  have hk₁s : k₁ ∈ Submodule.span (ZMod 3) (Set.range evenBasisA2) :=
    Submodule.subset_span ⟨(0, 2), by simp [evenBasisA2, k₁]⟩
  obtain ⟨z, hz⟩ := exists_adjointBilinearExpansion_eq (F := ZMod 3) h hg₁s hk₁s
  obtain ⟨hrec1, hrec2⟩ := dihedral_attack_key_recovery tF9 evenBasisR1_mem_dihedralR1
    evenBasisA2_mem_dihedralA2 hg₁ hg₂ hk₁ hk₂ h z hz
  exact ⟨h, g₁, g₂, k₁, k₂, z, hg₁, hg₂, hk₁, hk₂, hnoncomm, hpk_ne, hshared_ne, hz, hrec1, hrec2⟩

end FiniteFieldWitnesses

end Papers.arxiv_2504_15880
