module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cassia, Kiril Hristov, "Constant maps
   in equivariant topological strings and geometric modeling of fluxes", arXiv:2502.20444 (v4),
   https://arxiv.org/abs/2502.20444v4, DOI: https://doi.org/10.1088/1751-8121/ae22ac. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Bernoulli

/-!
# Core Definitions for Equivariant Volumes, Intersection Numbers, and Constant Maps

Formalizes the mathematical definitions of Section 2 of Luca Cassia and Kiril Hristov,
*Constant maps in equivariant topological strings and geometric modeling of fluxes*
(`arXiv:2502.20444v4`):

- **Classical constant-map polynomials** (Section 2.1): classical symplectic volume generating
  polynomial, classical genus-zero and genus-one constant maps, second Chern numbers, and the
  Faber–Pandharipande higher-genus Hodge factor in terms of Bernoulli numbers.
- **Jeffrey–Kirwan residue localization on toric quotients** (Section 2.2): equivariant Chern
  roots $x_i = \epsilon_i + \sum_a \phi_a Q_i^a$, chamber pole cones, Jeffrey–Kirwan residue
  operator, equivariant symplectic volume $\mathrm{vol}_X(t, \epsilon)$, and the generating
  function $\mathbb{V}_X(\lambda, \epsilon)$ of equivariant intersection numbers in redundant
  Kähler parameters.
- **Divisor operators and equivariant constant maps** (Section 2.2): Fréchet partial derivatives,
  divisor differential operators $\mathcal{D}_i = \epsilon_i + \sum_a Q_i^a \partial_{t^a}$,
  $m$-tuple equivariant intersection numbers $C_{i_1,\dots,i_m}(\epsilon)$, homogeneous components
  $\mathbb{V}^{(m)}(\lambda, \epsilon)$, and the equivariant constant-map contributions
  $N_{0,0}(\lambda, \epsilon)$, $N_{1,0}(\lambda, \epsilon)$, $N_{1,0}^{\mathrm{alt}}(t, \epsilon)$,
  and $N_{\mathfrak{g} \ge 2, 0}(\epsilon)$.
- **Calabi–Yau charge condition and mesonic twist** (Section 2.3): Calabi–Yau charge vanishing
  $\sum_i Q_i^a = 0$, toric fan cokernel matrices $Q v = 0$, effective equivariant parameters
  $\nu_\alpha(\epsilon) = \sum_i v_\alpha^i \epsilon_i$, mesonic twist $\sum_i Q_i^a \lambda^i = 0$,
  mesonic equivariant volume $\mathrm{vol}_X^{\mathrm{mes.}}(\epsilon)$, universal parametrization,
  and the mesonic constraint on equivariant parameters.

## Main declarations

- `Papers.arxiv_2502_20444.classicalVolume`, `Papers.arxiv_2502_20444.classicalConstMapZero`,
  `Papers.arxiv_2502_20444.secondChernNumber`, `Papers.arxiv_2502_20444.classicalConstMapOne`,
  `Papers.arxiv_2502_20444.hodgeIntegralCube`, `Papers.arxiv_2502_20444.classicalConstMapHigher`
- `Papers.arxiv_2502_20444.equivChernRoot`, `Papers.arxiv_2502_20444.poleSubmatrix`,
  `Papers.arxiv_2502_20444.polePoint`, `Papers.arxiv_2502_20444.IsJKPole`,
  `Papers.arxiv_2502_20444.jkPoles`, `Papers.arxiv_2502_20444.IsRegularEquivParam`,
  `Papers.arxiv_2502_20444.poleResidueTerm`, `Papers.arxiv_2502_20444.jkResidue`
- `Papers.arxiv_2502_20444.equivariantVolume`,
  `Papers.arxiv_2502_20444.equivariantIntersectionGenFun`,
  `Papers.arxiv_2502_20444.partialDeriv`, `Papers.arxiv_2502_20444.iteratedPartialDeriv`,
  `Papers.arxiv_2502_20444.divisorOp`, `Papers.arxiv_2502_20444.iteratedDivisorOp`
- `Papers.arxiv_2502_20444.equivariantIntersectionNumber`,
  `Papers.arxiv_2502_20444.tripleEquivIntersection`,
  `Papers.arxiv_2502_20444.equivariantIntersectionHomog`,
  `Papers.arxiv_2502_20444.equivConstMapZero`, `Papers.arxiv_2502_20444.altEquivConstMapOne`,
  `Papers.arxiv_2502_20444.equivConstMapOne`, `Papers.arxiv_2502_20444.equivConstMapHigher`,
  `Papers.arxiv_2502_20444.orbifoldEulerNumber`
- `Papers.arxiv_2502_20444.IsCalabiYauCharge`, `Papers.arxiv_2502_20444.IsFanCokernel`,
  `Papers.arxiv_2502_20444.effectiveEquivParam`, `Papers.arxiv_2502_20444.IsMesonicTwist`,
  `Papers.arxiv_2502_20444.mesonicLambda`, `Papers.arxiv_2502_20444.mesonicEquivVolume`,
  `Papers.arxiv_2502_20444.universalLambda`, `Papers.arxiv_2502_20444.IsMesonicEquivConstraint`
- `Papers.arxiv_2502_20444.complexSpaceCharge`, `Papers.arxiv_2502_20444.spindleCharge`,
  `Papers.arxiv_2502_20444.fibrationChargeMatrix`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Section 2):
  - `\label{eq:intnum}`, `\label{eq:hodge-integrals}`: classical constant-map definitions.
  - `\label{eq:equiv-chern-roots}`, Definition 2.1: equivariant Chern roots, Jeffrey–Kirwan
    equivariant volume, and
    intersection generating function.
  - `\label{eq:divisor-operator}`, Definition 2.2,
    `\label{eq:ggeq2equimap}`: divisor operators, equivariant intersection numbers, and constant
    maps in all genera.
  - `\label{eq:map-v}`, `\label{eq:mesonicconstraint}`: fan cokernel, mesonic twist, and
    mesonic constraint.

## Formalization Notes

None in Section 2.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open AlgebraicTopology Finset Matrix

/-! ### 1. Classical Symplectic Volume and Constant-Map Polynomials (Section 2.1) -/

section ClassicalConstantMaps

/-- Classical symplectic volume generating polynomial
$\mathrm{vol}_X(t) = \frac{1}{d!} \sum_{a_1,\dots,a_d} C_{a_1,\dots,a_d} t^{a_1} \cdots t^{a_d}$
for a $d$-fold with $d$-fold intersection tensor `C : (Fin d → Fin r) → ℝ`. -/
def classicalVolume {r d : ℕ} (C : (Fin d → Fin r) → ℝ) (t : Fin r → ℝ) : ℝ :=
  ((d.factorial : ℝ))⁻¹ * ∑ a : Fin d → Fin r, C a * ∏ s : Fin d, t (a s)

theorem classicalVolume_def {r d : ℕ} (C : (Fin d → Fin r) → ℝ) (t : Fin r → ℝ) :
    classicalVolume C t =
      ((d.factorial : ℝ))⁻¹ * ∑ a : Fin d → Fin r, C a * ∏ s : Fin d, t (a s) := rfl

/-- Classical genus-zero constant-map term
$N_{0,0}(t) = \frac{1}{6} \sum_{a,b,c} C_{a,b,c} t^a t^b t^c$ on a 3-fold. -/
def classicalConstMapZero {r : ℕ} (C : Fin r → Fin r → Fin r → ℝ) (t : Fin r → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, C a b c * t a * t b * t c

theorem classicalConstMapZero_def {r : ℕ} (C : Fin r → Fin r → Fin r → ℝ) (t : Fin r → ℝ) :
    classicalConstMapZero C t =
      (1 / 6 : ℝ) * ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, C a b c * t a * t b * t c := rfl

/-- Second Chern number $b_a = \frac{1}{2} \sum_{b, c} C_{a,b,c} c_2^{(b,c)}$ associated to the
expansion $c_2(TX) = \frac{1}{2} \sum_{b,c} c_2^{(b,c)} \phi_b \cup \phi_c$. -/
def secondChernNumber {r : ℕ} (C : Fin r → Fin r → Fin r → ℝ) (c2 : Matrix (Fin r) (Fin r) ℝ)
    (a : Fin r) : ℝ :=
  (1 / 2 : ℝ) * ∑ b : Fin r, ∑ c : Fin r, C a b c * c2 b c

theorem secondChernNumber_def {r : ℕ} (C : Fin r → Fin r → Fin r → ℝ)
    (c2 : Matrix (Fin r) (Fin r) ℝ) (a : Fin r) :
    secondChernNumber C c2 a = (1 / 2 : ℝ) * ∑ b : Fin r, ∑ c : Fin r, C a b c * c2 b c := rfl

/-- Classical genus-one constant-map term $N_{1,0}(t) = \frac{1}{24} \sum_a b_a t^a$. -/
def classicalConstMapOne {r : ℕ} (b : Fin r → ℝ) (t : Fin r → ℝ) : ℝ :=
  (1 / 24 : ℝ) * ∑ a : Fin r, b a * t a

theorem classicalConstMapOne_def {r : ℕ} (b : Fin r → ℝ) (t : Fin r → ℝ) :
    classicalConstMapOne b t = (1 / 24 : ℝ) * ∑ a : Fin r, b a * t a := rfl

/-- Faber–Pandharipande Hodge integral factor
$\int_{\overline{\mathcal{M}}_{\mathfrak{g}}} c_{\mathfrak{g}-1}^3
= \frac{|B_{2\mathfrak{g}}|}{2\mathfrak{g}} \frac{|B_{2\mathfrak{g}-2}|}{2\mathfrak{g}-2}
  \frac{1}{(2\mathfrak{g}-2)!}$ for genus $\mathfrak{g} \ge 2$. -/
def hodgeIntegralCube (g : ℕ) : ℝ :=
  |(bernoulli (2 * g) : ℝ)| / (2 * (g : ℝ)) *
    (|(bernoulli (2 * g - 2) : ℝ)| / (2 * (g : ℝ) - 2)) *
    (((2 * g - 2).factorial : ℝ))⁻¹

theorem hodgeIntegralCube_def (g : ℕ) :
    hodgeIntegralCube g =
      |(bernoulli (2 * g) : ℝ)| / (2 * (g : ℝ)) *
        (|(bernoulli (2 * g - 2) : ℝ)| / (2 * (g : ℝ) - 2)) *
        (((2 * g - 2).factorial : ℝ))⁻¹ := rfl

/-- Classical higher-genus constant-map contribution
$N_{\mathfrak{g}, 0} = (-1)^{\mathfrak{g}} \frac{\chi}{2}
  \int_{\overline{\mathcal{M}}_{\mathfrak{g}}} c_{\mathfrak{g}-1}^3$
for $\mathfrak{g} \ge 2$. -/
def classicalConstMapHigher (chi : ℝ) (g : ℕ) : ℝ :=
  (-1 : ℝ) ^ g * (chi / 2) * hodgeIntegralCube g

theorem classicalConstMapHigher_def (chi : ℝ) (g : ℕ) :
    classicalConstMapHigher chi g = (-1 : ℝ) ^ g * (chi / 2) * hodgeIntegralCube g := rfl

end ClassicalConstantMaps

/-! ### 2. Jeffrey–Kirwan Residue Localization and Generating Functions (Section 2.2) -/

section JKLocalization

/-- Equivariant Chern root $x_i(\phi, \epsilon) = \epsilon_i + \sum_{a=1}^r \phi_a Q_i^a$ of the
$i$-th toric divisor on $X = \mathbb{C}^n /\!/ U(1)^r$. -/
def equivChernRoot {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (ε : Fin n → ℝ)
    (φ : Fin r → ℝ) (i : Fin n) : ℝ :=
  ε i + ∑ a : Fin r, φ a * Q a i

theorem equivChernRoot_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (ε : Fin n → ℝ)
    (φ : Fin r → ℝ) (i : Fin n) :
    equivChernRoot Q ε φ i = ε i + ∑ a : Fin r, φ a * Q a i := rfl

@[simp, grind =]
theorem equivChernRoot_zero_phi {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (ε : Fin n → ℝ)
    (i : Fin n) :
    equivChernRoot Q ε 0 i = ε i := by
  simp [equivChernRoot]

/-- The $r \times r$ charge submatrix $Q_I$ formed by the columns of `Q` indexed by an $r$-element
subset `I : Finset (Fin n)` in increasing index order. -/
def poleSubmatrix {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (I : Finset (Fin n))
    (hI : I.card = r) : Matrix (Fin r) (Fin r) ℝ :=
  Q.submatrix id (fun b ↦ (I.orderIsoOfFin hI b).1)

theorem poleSubmatrix_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (I : Finset (Fin n))
    (hI : I.card = r) :
    poleSubmatrix Q I hI = Q.submatrix id (fun b ↦ (I.orderIsoOfFin hI b).1) := rfl

@[simp, grind =]
theorem poleSubmatrix_apply {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (I : Finset (Fin n))
    (hI : I.card = r) (a b : Fin r) :
    poleSubmatrix Q I hI a b = Q a (I.orderIsoOfFin hI b).1 := rfl

/-- The pole location $\phi^{(I)}(\epsilon) = -(Q_I^{\mathsf{T}})^{-1} (\epsilon|_I)$ where the
equivariant Chern roots indexed by `I` vanish simultaneously. -/
def polePoint {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (I : Finset (Fin n)) (hI : I.card = r)
    (ε : Fin n → ℝ) : Fin r → ℝ :=
  -((poleSubmatrix Q I hI)ᵀ⁻¹.mulVec (fun b ↦ ε (I.orderIsoOfFin hI b).1))

theorem polePoint_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (I : Finset (Fin n))
    (hI : I.card = r) (ε : Fin n → ℝ) :
    polePoint Q I hI ε =
      -((poleSubmatrix Q I hI)ᵀ⁻¹.mulVec (fun b ↦ ε (I.orderIsoOfFin hI b).1)) := rfl

/-- An $r$-element column set `I` is a Jeffrey–Kirwan pole for the charge matrix `Q` and chamber
stability vector `η` when $Q_I$ is invertible and `η` lies in the open positive cone spanned by
the columns of $Q_I$, i.e. $(Q_I^{-1} \eta)_b > 0$ for every $b$. -/
def IsJKPole {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (I : Finset (Fin n)) : Prop :=
  ∃ hI : I.card = r,
    (poleSubmatrix Q I hI).det ≠ 0 ∧
      ∀ b : Fin r, 0 < ((poleSubmatrix Q I hI)⁻¹.mulVec η) b

theorem isJKPole_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (I : Finset (Fin n)) :
    IsJKPole Q η I =
      ∃ hI : I.card = r,
        (poleSubmatrix Q I hI).det ≠ 0 ∧
          ∀ b : Fin r, 0 < ((poleSubmatrix Q I hI)⁻¹.mulVec η) b := rfl

@[simp, grind =]
theorem isJKPole_iff {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (I : Finset (Fin n)) :
    IsJKPole Q η I ↔
      ∃ hI : I.card = r,
        (poleSubmatrix Q I hI).det ≠ 0 ∧
          ∀ b : Fin r, 0 < ((poleSubmatrix Q I hI)⁻¹.mulVec η) b := Iff.rfl

/-- Finite set of Jeffrey–Kirwan poles associated to the charge matrix `Q` and chamber
vector `η`. -/
def jkPoles {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ) :
    Finset (Finset (Fin n)) :=
  @Finset.filter _ (IsJKPole Q η) (fun _ ↦ Classical.propDecidable _)
    (Finset.univ.powersetCard r)

theorem jkPoles_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ) :
    jkPoles Q η =
      @Finset.filter _ (IsJKPole Q η) (fun _ ↦ Classical.propDecidable _)
        (Finset.univ.powersetCard r) := rfl

@[simp, grind =]
theorem mem_jkPoles_iff {r n : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ} {η : Fin r → ℝ}
    {I : Finset (Fin n)} :
    I ∈ jkPoles Q η ↔ IsJKPole Q η I := by
  rw [jkPoles_def, @Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h.1⟩, h⟩⟩

/-- Regularity predicate on equivariant parameters `ε`: at every Jeffrey–Kirwan pole `I` in the
chamber `η`, all complementary equivariant Chern roots $x_j(\phi^{(I)}(\epsilon), \epsilon)$
($j \notin I$) are nonzero. -/
def IsRegularEquivParam {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (ε : Fin n → ℝ) : Prop :=
  ∀ I ∈ jkPoles Q η, ∀ hI : I.card = r, ∀ j ∈ Finset.univ \ I,
    equivChernRoot Q ε (polePoint Q I hI ε) j ≠ 0

theorem isRegularEquivParam_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (ε : Fin n → ℝ) :
    IsRegularEquivParam Q η ε =
      ∀ I ∈ jkPoles Q η, ∀ hI : I.card = r, ∀ j ∈ Finset.univ \ I,
        equivChernRoot Q ε (polePoint Q I hI ε) j ≠ 0 := rfl

@[simp, grind =]
theorem isRegularEquivParam_iff {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (ε : Fin n → ℝ) :
    IsRegularEquivParam Q η ε ↔
      ∀ I ∈ jkPoles Q η, ∀ hI : I.card = r, ∀ j ∈ Finset.univ \ I,
        equivChernRoot Q ε (polePoint Q I hI ε) j ≠ 0 := Iff.rfl

/-- Local Jeffrey–Kirwan residue contribution of an $r$-element column set `I` to the integral of
$f(\phi) / \prod_{i=1}^n x_i(\phi, \epsilon)$. -/
def poleResidueTerm {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (I : Finset (Fin n))
    (f : (Fin r → ℝ) → ℝ) (ε : Fin n → ℝ) : ℝ :=
  if hI : I.card = r then
    f (polePoint Q I hI ε) /
      (|(poleSubmatrix Q I hI).det| *
        ∏ j ∈ Finset.univ \ I, equivChernRoot Q ε (polePoint Q I hI ε) j)
  else 0

theorem poleResidueTerm_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (I : Finset (Fin n))
    (f : (Fin r → ℝ) → ℝ) (ε : Fin n → ℝ) :
    poleResidueTerm Q I f ε =
      if hI : I.card = r then
        f (polePoint Q I hI ε) /
          (|(poleSubmatrix Q I hI).det| *
            ∏ j ∈ Finset.univ \ I, equivChernRoot Q ε (polePoint Q I hI ε) j)
      else 0 := rfl

@[simp, grind =]
theorem poleResidueTerm_of_card_eq {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    {I : Finset (Fin n)} (hI : I.card = r) (f : (Fin r → ℝ) → ℝ) (ε : Fin n → ℝ) :
    poleResidueTerm Q I f ε =
      f (polePoint Q I hI ε) /
        (|(poleSubmatrix Q I hI).det| *
          ∏ j ∈ Finset.univ \ I, equivChernRoot Q ε (polePoint Q I hI ε) j) :=
  dite_eq_left hI

/-- Jeffrey–Kirwan residue functional
$\oint_{\mathrm{JK}} \prod_{a=1}^r \frac{\mathrm{d}\phi_a}{2\pi\mathrm{i}}
  \frac{f(\phi)}{\prod_{i=1}^n x_i(\phi, \epsilon)}$
in the chamber determined by `η`. -/
def jkResidue {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (f : (Fin r → ℝ) → ℝ) (ε : Fin n → ℝ) : ℝ :=
  ∑ I ∈ jkPoles Q η, poleResidueTerm Q I f ε

theorem jkResidue_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (f : (Fin r → ℝ) → ℝ) (ε : Fin n → ℝ) :
    jkResidue Q η f ε = ∑ I ∈ jkPoles Q η, poleResidueTerm Q I f ε := rfl

/-- Equivariant symplectic volume
$\mathrm{vol}_X(t, \epsilon) = \oint_{\mathrm{JK}} \prod_{a=1}^r
  \frac{\mathrm{d}\phi_a}{2\pi\mathrm{i}} \frac{\mathrm{e}^{\sum_a \phi_a t^a}}{\prod_{i=1}^n x_i}$
of the toric quotient $X = \mathbb{C}^n /\!/_\eta U(1)^r$. -/
def equivariantVolume {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (t : Fin r → ℝ) (ε : Fin n → ℝ) : ℝ :=
  jkResidue Q η (fun φ ↦ Real.exp (∑ a : Fin r, φ a * t a)) ε

theorem equivariantVolume_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (t : Fin r → ℝ) (ε : Fin n → ℝ) :
    equivariantVolume Q η t ε =
      jkResidue Q η (fun φ ↦ Real.exp (∑ a : Fin r, φ a * t a)) ε := rfl

/-- Generating function of equivariant intersection numbers
$\mathbb{V}_X(\lambda, \epsilon) = \oint_{\mathrm{JK}} \prod_{a=1}^r
  \frac{\mathrm{d}\phi_a}{2\pi\mathrm{i}}
  \frac{\mathrm{e}^{\sum_{i=1}^n x_i \lambda^i}}{\prod_{i=1}^n x_i}$
in redundant Kähler parameters $\lambda^i$ (Definition 2.1). -/
def equivariantIntersectionGenFun {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lam : Fin n → ℝ) (ε : Fin n → ℝ) : ℝ :=
  jkResidue Q η (fun φ ↦ Real.exp (∑ i : Fin n, equivChernRoot Q ε φ i * lam i)) ε

theorem equivariantIntersectionGenFun_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    (η : Fin r → ℝ) (lam : Fin n → ℝ) (ε : Fin n → ℝ) :
    equivariantIntersectionGenFun Q η lam ε =
      jkResidue Q η (fun φ ↦ Real.exp (∑ i : Fin n, equivChernRoot Q ε φ i * lam i)) ε := rfl

/-- Orbifold Euler characteristic $\chi_{\mathrm{orb}}(X) = \sum_{I \in \mathrm{jkPoles}(Q, \eta)}
  |\det Q_I|^{-1}$ of the toric quotient in chamber `η`. -/
def orbifoldEulerNumber {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ) : ℝ :=
  ∑ I ∈ jkPoles Q η, if hI : I.card = r then |(poleSubmatrix Q I hI).det|⁻¹ else 0

theorem orbifoldEulerNumber_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ) :
    orbifoldEulerNumber Q η =
      ∑ I ∈ jkPoles Q η, if hI : I.card = r then |(poleSubmatrix Q I hI).det|⁻¹ else 0 := rfl

end JKLocalization

/-! ### 3. Divisor Operators, Intersection Numbers, and Constant Maps (Section 2.2) -/

section ConstantMaps

/-- Partial derivative $\frac{\partial F}{\partial x_i}$ of `F : (Fin k → ℝ) → ℝ` along the $i$-th
coordinate basis vector, defined via `fderiv`. -/
def partialDeriv {k : ℕ} (i : Fin k) (F : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  fderiv ℝ F x (Pi.single i 1)

theorem partialDeriv_def {k : ℕ} (i : Fin k) (F : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :
    partialDeriv i F x = fderiv ℝ F x (Pi.single i 1) := rfl

/-- Iterated partial derivative $\frac{\partial^m F}{\partial x_{i_1} \cdots \partial x_{i_m}}$
along a tuple of coordinate indices `idx : Fin m → Fin k`. -/
def iteratedPartialDeriv {k : ℕ} :
    {m : ℕ} → (Fin m → Fin k) → ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → ℝ
  | 0, _, F => F
  | _ + 1, idx, F => partialDeriv (idx 0) (iteratedPartialDeriv (fun s ↦ idx s.succ) F)

@[simp, grind =]
theorem iteratedPartialDeriv_zero {k : ℕ} (idx : Fin 0 → Fin k) (F : (Fin k → ℝ) → ℝ) :
    iteratedPartialDeriv idx F = F := rfl

@[simp, grind =]
theorem iteratedPartialDeriv_succ {k m : ℕ} (idx : Fin (m + 1) → Fin k)
    (F : (Fin k → ℝ) → ℝ) :
    iteratedPartialDeriv idx F =
      partialDeriv (idx 0) (iteratedPartialDeriv (fun s ↦ idx s.succ) F) := rfl

/-- Equivariant divisor differential operator
$\mathcal{D}_i F(t) = \epsilon_i F(t) + \sum_{a=1}^r Q_i^a \frac{\partial F}{\partial t^a}(t)$. -/
def divisorOp {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (ε : Fin n → ℝ) (i : Fin n)
    (F : (Fin r → ℝ) → ℝ) (t : Fin r → ℝ) : ℝ :=
  ε i * F t + ∑ a : Fin r, Q a i * partialDeriv a F t

theorem divisorOp_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (ε : Fin n → ℝ) (i : Fin n)
    (F : (Fin r → ℝ) → ℝ) (t : Fin r → ℝ) :
    divisorOp Q ε i F t = ε i * F t + ∑ a : Fin r, Q a i * partialDeriv a F t := rfl

/-- Iterated divisor operator $\mathcal{D}_{i_1} \cdots \mathcal{D}_{i_m} F$ along an index tuple
`idx : Fin m → Fin n`. -/
def iteratedDivisorOp {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (ε : Fin n → ℝ) :
    {m : ℕ} → (Fin m → Fin n) → ((Fin r → ℝ) → ℝ) → (Fin r → ℝ) → ℝ
  | 0, _, F => F
  | _ + 1, idx, F => divisorOp Q ε (idx 0) (iteratedDivisorOp Q ε (fun s ↦ idx s.succ) F)

@[simp, grind =]
theorem iteratedDivisorOp_zero {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (ε : Fin n → ℝ)
    (idx : Fin 0 → Fin n) (F : (Fin r → ℝ) → ℝ) :
    iteratedDivisorOp Q ε idx F = F := rfl

@[simp, grind =]
theorem iteratedDivisorOp_succ {r n m : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (ε : Fin n → ℝ)
    (idx : Fin (m + 1) → Fin n) (F : (Fin r → ℝ) → ℝ) :
    iteratedDivisorOp Q ε idx F =
      divisorOp Q ε (idx 0) (iteratedDivisorOp Q ε (fun s ↦ idx s.succ) F) := rfl

/-- $m$-tuple equivariant intersection number
$C_{i_1,\dots,i_m}(\epsilon)
= \left.\frac{\partial^m \mathbb{V}_X(\lambda, \epsilon)}
  {\partial \lambda^{i_1} \cdots \partial \lambda^{i_m}}\right|_{\lambda = 0}$
(Definition 2.2). -/
def equivariantIntersectionNumber {r n m : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (idx : Fin m → Fin n) (ε : Fin n → ℝ) : ℝ :=
  iteratedPartialDeriv idx (fun lam ↦ equivariantIntersectionGenFun Q η lam ε) 0

theorem equivariantIntersectionNumber_def {r n m : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    (η : Fin r → ℝ) (idx : Fin m → Fin n) (ε : Fin n → ℝ) :
    equivariantIntersectionNumber Q η idx ε =
      iteratedPartialDeriv idx (fun lam ↦ equivariantIntersectionGenFun Q η lam ε) 0 := rfl

/-- Triple equivariant intersection number $C_{i, j, k}(\epsilon)$. -/
def tripleEquivIntersection {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (i j k : Fin n) (ε : Fin n → ℝ) : ℝ :=
  equivariantIntersectionNumber Q η ![i, j, k] ε

theorem tripleEquivIntersection_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (i j k : Fin n) (ε : Fin n → ℝ) :
    tripleEquivIntersection Q η i j k ε = equivariantIntersectionNumber Q η ![i, j, k] ε := rfl

/-- Homogeneous degree-$m$ part
$\mathbb{V}^{(m)}(\lambda, \epsilon)
= \frac{1}{m!} \sum_{i_1,\dots,i_m} C_{i_1,\dots,i_m}(\epsilon) \lambda^{i_1}\cdots\lambda^{i_m}$
of $\mathbb{V}_X(\lambda, \epsilon)$. -/
def equivariantIntersectionHomog {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (m : ℕ) (lam : Fin n → ℝ) (ε : Fin n → ℝ) : ℝ :=
  ((m.factorial : ℝ))⁻¹ *
    ∑ idx : Fin m → Fin n, equivariantIntersectionNumber Q η idx ε * ∏ s : Fin m, lam (idx s)

theorem equivariantIntersectionHomog_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    (η : Fin r → ℝ) (m : ℕ) (lam : Fin n → ℝ) (ε : Fin n → ℝ) :
    equivariantIntersectionHomog Q η m lam ε =
      ((m.factorial : ℝ))⁻¹ *
        ∑ idx : Fin m → Fin n,
          equivariantIntersectionNumber Q η idx ε * ∏ s : Fin m, lam (idx s) := rfl

/-- Genus-zero equivariant constant-map term
$N_{0,0}(\lambda, \epsilon)
= \frac{1}{6} \sum_{i,j,k} C_{i,j,k}(\epsilon)\lambda^i\lambda^j\lambda^k$. -/
def equivConstMapZero {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lam : Fin n → ℝ) (ε : Fin n → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    tripleEquivIntersection Q η i j k ε * lam i * lam j * lam k

theorem equivConstMapZero_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lam : Fin n → ℝ) (ε : Fin n → ℝ) :
    equivConstMapZero Q η lam ε =
      (1 / 6 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        tripleEquivIntersection Q η i j k ε * lam i * lam j * lam k := rfl

/-- Alternative $(t, \epsilon)$-dependent genus-one equivariant constant-map integral
$N_{1,0}^{\mathrm{alt}}(t, \epsilon) = \frac{1}{24} \oint_{\mathrm{JK}} \prod_a
  \frac{\mathrm{d}\phi_a}{2\pi\mathrm{i}} \mathrm{e}^{\phi_a t^a}
  \frac{c_{d-1}(x)}{\prod_i x_i}$ for $d = n - r \ge 1$, returning $0$
when $n \le r$ to avoid truncated $\mathbb{N}$-subtraction underflow. -/
def altEquivConstMapOne {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (t : Fin r → ℝ) (ε : Fin n → ℝ) : ℝ :=
  if 1 ≤ n - r then
    (1 / 24 : ℝ) * jkResidue Q η
      (fun φ ↦ Real.exp (∑ a : Fin r, φ a * t a) *
        chernClass (equivChernRoot Q ε φ) (n - r - 1)) ε
  else 0

theorem altEquivConstMapOne_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (t : Fin r → ℝ) (ε : Fin n → ℝ) :
    altEquivConstMapOne Q η t ε =
      if 1 ≤ n - r then
        (1 / 24 : ℝ) * jkResidue Q η
          (fun φ ↦ Real.exp (∑ a : Fin r, φ a * t a) *
            chernClass (equivChernRoot Q ε φ) (n - r - 1)) ε
      else 0 := rfl

/-- Explicit residue expression for `altEquivConstMapOne` when $d = n - r \ge 1$. -/
theorem altEquivConstMapOne_of_le {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (hd : 1 ≤ n - r) (t : Fin r → ℝ) (ε : Fin n → ℝ) :
    altEquivConstMapOne Q η t ε =
      (1 / 24 : ℝ) * jkResidue Q η
        (fun φ ↦ Real.exp (∑ a : Fin r, φ a * t a) *
          chernClass (equivChernRoot Q ε φ) (n - r - 1)) ε := by
  simp [altEquivConstMapOne_def, hd]

/-- Genus-one equivariant constant-map term
$N_{1,0}(\lambda, \epsilon) = \frac{1}{24} \sum_{i < j} \sum_k C_{i,j,k}(\epsilon) \lambda^k$
homogeneous of degree one in $\lambda$. -/
def equivConstMapOne {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lam : Fin n → ℝ) (ε : Fin n → ℝ) : ℝ :=
  (1 / 24 : ℝ) *
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ∑ k : Fin n,
      tripleEquivIntersection Q η i j k ε * lam k

theorem equivConstMapOne_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lam : Fin n → ℝ) (ε : Fin n → ℝ) :
    equivConstMapOne Q η lam ε =
      (1 / 24 : ℝ) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ∑ k : Fin n,
          tripleEquivIntersection Q η i j k ε * lam k := rfl

/-- Higher-genus equivariant constant-map term
$N_{\mathfrak{g}, 0}(\epsilon)
= \frac{(-1)^{\mathfrak{g}}}{2} \left(\sum_{i < j < k} C_{i,j,k}(\epsilon)\right)
  \int_{\overline{\mathcal{M}}_{\mathfrak{g}}} c_{\mathfrak{g}-1}^3$
for $\mathfrak{g} \ge 2$. -/
def equivConstMapHigher {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (g : ℕ) (ε : Fin n → ℝ) : ℝ :=
  ((-1 : ℝ) ^ g / 2) *
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ∑ k ∈ Finset.univ.filter (j < ·),
      tripleEquivIntersection Q η i j k ε) *
    hodgeIntegralCube g

theorem equivConstMapHigher_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (g : ℕ) (ε : Fin n → ℝ) :
    equivConstMapHigher Q η g ε =
      ((-1 : ℝ) ^ g / 2) *
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ∑ k ∈ Finset.univ.filter (j < ·),
          tripleEquivIntersection Q η i j k ε) *
        hodgeIntegralCube g := rfl

end ConstantMaps

/-! ### 4. Calabi–Yau Condition, Fan Cokernel, and Mesonic Twist (Section 2.3) -/

section MesonicTwist

/-- Toric Calabi–Yau charge condition $\sum_{i=1}^n Q_i^a = 0$ for every $a$
(Section 4, `main.tex` line 1178). -/
def IsCalabiYauCharge {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ∀ a : Fin r, ∑ i : Fin n, Q a i = 0

theorem isCalabiYauCharge_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) :
    IsCalabiYauCharge Q = ∀ a : Fin r, ∑ i : Fin n, Q a i = 0 := rfl

@[simp, grind =]
theorem isCalabiYauCharge_iff {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) :
    IsCalabiYauCharge Q ↔ ∀ a : Fin r, ∑ i : Fin n, Q a i = 0 := Iff.rfl

/-- Orthogonality predicate $\sum_{i=1}^n v_\alpha^i Q_i^a = 0$ identifying the columns of `v` as
toric fan vectors in the kernel of `Q`. -/
def IsFanCokernel {r n d : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    (v : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  ∀ a : Fin r, ∀ α : Fin d, ∑ i : Fin n, Q a i * v i α = 0

theorem isFanCokernel_def {r n d : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    (v : Matrix (Fin n) (Fin d) ℝ) :
    IsFanCokernel Q v = ∀ a : Fin r, ∀ α : Fin d, ∑ i : Fin n, Q a i * v i α = 0 := rfl

@[simp, grind =]
theorem isFanCokernel_iff {r n d : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    (v : Matrix (Fin n) (Fin d) ℝ) :
    IsFanCokernel Q v ↔ ∀ a : Fin r, ∀ α : Fin d, ∑ i : Fin n, Q a i * v i α = 0 := Iff.rfl

/-- Effective equivariant parameters $\nu_\alpha(\epsilon) = \sum_{i=1}^n v_\alpha^i \epsilon_i$
associated to the faithfully acting quotient torus. -/
def effectiveEquivParam {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ) (ε : Fin n → ℝ)
    (α : Fin d) : ℝ :=
  ∑ i : Fin n, v i α * ε i

theorem effectiveEquivParam_def {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ) (ε : Fin n → ℝ)
    (α : Fin d) :
    effectiveEquivParam v ε α = ∑ i : Fin n, v i α * ε i := rfl

@[simp, grind =]
theorem effectiveEquivParam_apply {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ) (ε : Fin n → ℝ)
    (α : Fin d) :
    effectiveEquivParam v ε α = ∑ i : Fin n, v i α * ε i := rfl

/-- Mesonic twist condition $\sum_{i=1}^n Q_i^a \lambda^i = 0$ on the redundant Kähler parameters,
setting all effective Kähler moduli $t^a = \sum_i Q_i^a \lambda^i$ to zero. -/
def IsMesonicTwist {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (lam : Fin n → ℝ) : Prop :=
  ∀ a : Fin r, ∑ i : Fin n, Q a i * lam i = 0

theorem isMesonicTwist_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (lam : Fin n → ℝ) :
    IsMesonicTwist Q lam = ∀ a : Fin r, ∑ i : Fin n, Q a i * lam i = 0 := rfl

@[simp, grind =]
theorem isMesonicTwist_iff {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (lam : Fin n → ℝ) :
    IsMesonicTwist Q lam ↔ ∀ a : Fin r, ∑ i : Fin n, Q a i * lam i = 0 := Iff.rfl

/-- Parametrization $\lambda_{\mathrm{mes.}}^i(\mu) = \sum_\alpha v_\alpha^i \mu^\alpha$ of
mesonic redundant Kähler moduli in terms of reduced parameters $\mu^\alpha$. -/
def mesonicLambda {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ) (μ : Fin d → ℝ) (i : Fin n) : ℝ :=
  ∑ α : Fin d, v i α * μ α

theorem mesonicLambda_def {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ) (μ : Fin d → ℝ)
    (i : Fin n) :
    mesonicLambda v μ i = ∑ α : Fin d, v i α * μ α := rfl

@[simp, grind =]
theorem mesonicLambda_apply {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ) (μ : Fin d → ℝ)
    (i : Fin n) :
    mesonicLambda v μ i = ∑ α : Fin d, v i α * μ α := rfl

/-- Mesonic equivariant volume
$\mathrm{vol}_X^{\mathrm{mes.}}(\epsilon) := \mathrm{vol}_X(0, \epsilon)$ at the origin of the
effective Kähler moduli space (`main.tex` line 840). -/
def mesonicEquivVolume {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (ε : Fin n → ℝ) : ℝ :=
  equivariantVolume Q η 0 ε

theorem mesonicEquivVolume_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (ε : Fin n → ℝ) :
    mesonicEquivVolume Q η ε = equivariantVolume Q η 0 ε := rfl

/-- Universal parametrization $\lambda^i = \mu^1$ along the constant Calabi–Yau fan vector
$v_1 = (1, \dots, 1)$ (`main.tex` line 926). -/
def universalLambda {n : ℕ} (μ₁ : ℝ) : Fin n → ℝ :=
  fun _ ↦ μ₁

theorem universalLambda_def {n : ℕ} (μ₁ : ℝ) :
    universalLambda (n := n) μ₁ = fun _ ↦ μ₁ := rfl

@[simp, grind =]
theorem universalLambda_apply {n : ℕ} (μ₁ : ℝ) (i : Fin n) :
    universalLambda (n := n) μ₁ i = μ₁ := rfl

/-- Mesonic constraint $\epsilon_i = \left.\frac{\partial}{\partial \lambda^i}
  \log \mathbb{V}_X(\lambda, \epsilon)\right|_{\lambda = \lambda_{\mathrm{mes.}}}$ on the
redundant equivariant parameters. -/
def IsMesonicEquivConstraint {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lamMes : Fin n → ℝ) (ε : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    ε i = partialDeriv i (fun lam ↦ Real.log (equivariantIntersectionGenFun Q η lam ε)) lamMes

theorem isMesonicEquivConstraint_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lamMes : Fin n → ℝ) (ε : Fin n → ℝ) :
    IsMesonicEquivConstraint Q η lamMes ε =
      ∀ i : Fin n,
        ε i = partialDeriv i
          (fun lam ↦ Real.log (equivariantIntersectionGenFun Q η lam ε)) lamMes := rfl

@[simp, grind =]
theorem isMesonicEquivConstraint_iff {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lamMes : Fin n → ℝ) (ε : Fin n → ℝ) :
    IsMesonicEquivConstraint Q η lamMes ε ↔
      ∀ i : Fin n,
        ε i = partialDeriv i
          (fun lam ↦ Real.log (equivariantIntersectionGenFun Q η lam ε)) lamMes := Iff.rfl

end MesonicTwist

/-! ### 5. Canonical Charge Matrices for Standard Toric Models (Sections 3 & 5) -/

section CanonicalChargeMatrices

/-- Charge matrix of $\mathbb{C}^n$ ($r = 0$, Section 3.1). -/
def complexSpaceCharge (n : ℕ) : Matrix (Fin 0) (Fin n) ℝ := 0

theorem complexSpaceCharge_def (n : ℕ) :
    complexSpaceCharge n = (0 : Matrix (Fin 0) (Fin n) ℝ) := rfl

@[simp, grind =]
theorem complexSpaceCharge_apply (n : ℕ) (a : Fin 0) (i : Fin n) :
    complexSpaceCharge n a i = 0 := Fin.elim0 a

/-- Charge matrix `(a, b)` of the rank-1 spindle $\mathbb{WP}^1_{a,b}$
(`\label{eq:spindleQ}`, Section 3.2). -/
def spindleCharge (a b : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![a, b]]

theorem spindleCharge_def (a b : ℝ) :
    spindleCharge a b = Matrix.of ![![a, b]] := rfl

@[simp, grind =]
theorem spindleCharge_apply (a b : ℝ) (i : Fin 1) (j : Fin 2) :
    spindleCharge a b i j = ![a, b] j := by
  rcases Fin.eq_zero i with rfl
  rfl

/-- Toric charge matrix $Q = (-n_1, \dots, -n_d, a, b)$ of the $\mathbb{C}^d$ fibration over
$\mathbb{WP}^1_{a,b}$ (`main.tex` line 1630, Section 5.1). -/
def fibrationChargeMatrix {d : ℕ} (n : Fin d → ℝ) (a b : ℝ) :
    Matrix (Fin 1) (Fin (d + 2)) ℝ :=
  Matrix.of fun _ ↦ Fin.addCases (fun i ↦ -n i) ![a, b]

theorem fibrationChargeMatrix_def {d : ℕ} (n : Fin d → ℝ) (a b : ℝ) :
    fibrationChargeMatrix n a b = Matrix.of fun _ ↦ Fin.addCases (fun i ↦ -n i) ![a, b] := rfl

end CanonicalChargeMatrices

end Papers.arxiv_2502_20444
