module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Bleiler, Shanyan Chen, Emma O'Neil,
   J. Eliot Reich, Julia Rezvani, Elijah Whitham-Powell, Ali Al-Bayaty, Jerzy Jegier, Sonia
   Yang, Marek Perkowski, "Visualizing the state space and transformations of higher order
   quantum logics via toric geometry", arXiv:2510.01455 (v3), https://arxiv.org/abs/2510.01455v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Papers.arxiv_2510_01455.ToricStateSpace
public import Papers.arxiv_2510_01455.UniformizingGates

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Qutrit Toffoli and MIN/MAX Circuits, and Ququadit / Two-Qubit Toric Geometry

Formalizes the three-qutrit Barenco-style reversible circuit template and 16-gate `GF(3)` ternary
Toffoli gate from Section 2.2 (Figures 21–22), the ternary Łukasiewicz, Post, and Kleene logic
operations and 4-multiplexer `MIN`/`MAX` circuits from Section 2.4 (Figures 27–28), and the
ququadit versus two-qubit state-space identification, proper subgroup inclusion
`SU(2) ⊗ SU(2) < SU(4)`, and `CNOT = (23)` toric reflections from Section 3 (Figures 29–30) of
Bleiler et al. (`arXiv:2510.01455v3`), under standard Lean axioms.

## Main declarations

* `basisVec3`, `embedState3`, `threeQutritPermUnitary`, `ctrlWire1To3`, `ctrlWire2To3`,
  `ctrlWire1To2`: three-qutrit computational basis and embedded wire-3 state vectors, permutation
  unitaries, and singly-controlled unitary gate homomorphisms in
  `Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ`.
* `toffoliMidWire2`, `toffoliTemplateExp`, `toffoliTemplateUnitary`,
  `toffoliTemplateUnitary_mulVec_embedState3`: the general 8-gate quasi-symmetrical reversible
  circuit template and its exact garbage-free action `G₁ ^ exp` on arbitrary wire-3 superpositions.
* `toffoliInstance1`, `toffoliInstance2`, `ternaryToffoliCircuit`, `gf3ToffoliPerm`,
  `gf3ToffoliUnitary`, `ternaryToffoliCircuit_eq_gf3ToffoliUnitary`,
  `ternaryToffoliCircuit_multiplier`, `ternaryToffoliCircuit_adder`: the two 8-gate template
  instances, the 16-gate ternary Toffoli circuit, exact `27 × 27` unitary equality with
  `(a, b, c) ↦ (a, b, a * b + c)` over `GF(3)`, and `GF(3)` multiplier and adder specializations.
* `lukasiewiczNeg`, `lukasiewiczImp`, `kleeneImp`, `postBiconditional`, `muxWire1To3`,
  `muxWire2To3`, `fig27DisplayedCircuit`, `fig28DisplayedCircuit`,
  `fig27DisplayedCircuit_not_min`, `fig28DisplayedCircuit_not_max`,
  `fig27DisplayedCircuit_computes_max`, `fig28DisplayedCircuit_computes_min`,
  `threeQutritCtrlChZ3Subgroup`: ternary multi-valued logic connectives, three-qutrit
  multiplexers, counterexamples and repaired `MAX`/`MIN` truth tables for the circuits displayed in
  Figures 27 and 28, and synthesis in singly-controlled `{CH, Z₃}` gates.
* `twoQubitEquivFin4`, `twoQubitHilbertIso`, `twoQubitKroneckerSUHom`,
  `twoQubitKroneckerSUHom_range_lt_top`, `twoQubitCnotPerm`, `permCongr_twoQubitCnotPerm`,
  `cnotSimplexReflection`, `cnotTorusReflection`, `permTorusGL_swap_two_three_sq`,
  `det_permTorusGL_swap_two_three`, `permUnitary_swap_two_three_smul_polarToricPoint`: radix-4
  identification of a two-qubit register with `ℂP³`, Kronecker embedding of `SU(2) × SU(2)` as a
  proper subgroup of `SU(4)`, equivalence of two-qubit `CNOT` with the radix-4 transposition
  `(23)`, and induced reflections on `StdSimplex ℝ (Fin 4)` and `Torus 3`.

## Source correspondence

* Section 2.2 (`manuscript.tex`, `arXiv:2510.01455v3`, lines 725–747), Figure 21, and Figure 22:
  `toffoliTemplateUnitary`,
  `toffoliTemplateUnitary_mulVec_embedState3`, `toffoliInstance1`, `toffoliInstance2`,
  `ternaryToffoliCircuit`, `gf3ToffoliUnitary`, `ternaryToffoliCircuit_eq_gf3ToffoliUnitary`,
  `ternaryToffoliCircuit_multiplier`, and `ternaryToffoliCircuit_adder`.
* Section 2.4 (`manuscript.tex`, `arXiv:2510.01455v3`, lines 794–835), Figure 27, and Figure 28:
  `lukasiewiczNeg`,
  `lukasiewiczImp`, `kleeneImp`, `postBiconditional`, `muxWire1To3`, `muxWire2To3`,
  `fig27DisplayedCircuit`, `fig28DisplayedCircuit`, `fig27DisplayedCircuit_eq_controlledGates`,
  `fig28DisplayedCircuit_eq_controlledGates`, `fig27DisplayedCircuit_not_min`,
  `fig28DisplayedCircuit_not_max`, `fig27DisplayedCircuit_computes_max`,
  `fig28DisplayedCircuit_computes_min`, and `threeQutritCtrlChZ3Subgroup`.
* Section 3 (`manuscript.tex`, `arXiv:2510.01455v3`, lines 837–858), Figure 29, and Figure 30:
  `twoQubitEquivFin4`,
  `twoQubitHilbertIso`, `twoQubitKroneckerSUHom`, `twoQubitKroneckerSUHom_range_lt_top`,
  `permUnitary_swap_two_three_not_kronecker`, `twoQubitCnotPerm`,
  `permCongr_twoQubitCnotPerm`, `bornProb_permUnitary_swap_two_three`, `cnotSimplexReflection`,
  `cnotTorusReflection`, `permTorusGL_swap_two_three_sq`, `permTorusGL_swap_two_three_ne_one`,
  `det_permTorusGL_swap_two_three`, and `permUnitary_swap_two_three_smul_polarToricPoint`.

## Formalization Notes

* In Section 2.4 (`manuscript.tex`, lines 813–829, `arXiv:2510.01455v3`), the 4-multiplexer
  circuits displayed in Figure 27 (captioned for the `MIN` operator) and
  Figure 28 (captioned for the `MAX` operator) are interchanged: on input
  `(a, b) = (2, 0)` with ancilla `0`, the Figure 27 circuit produces `|2, 0, 2⟩ ≠ |2, 0, min(2, 0)⟩`
  (`fig27DisplayedCircuit_not_min`) and realizes `|a, b, max(a, b)⟩` for all `a, b ∈ Fin 3`
  (`fig27DisplayedCircuit_computes_max`), whereas the Figure 28 circuit produces
  `|2, 0, 0⟩ ≠ |2, 0, max(2, 0)⟩` (`fig28DisplayedCircuit_not_max`) and realizes
  `|a, b, min(a, b)⟩` for all `a, b ∈ Fin 3` (`fig28DisplayedCircuit_computes_min`).
* In the summary list of multi-valued logic operators in Section 2.4 (`manuscript.tex`, lines
  806–807, `arXiv:2510.01455v3`), the `[0, 1]` formula `max(1 - A, B)` printed for Łukasiewicz
  implication corresponds on `{0, 1, 2}` to Kleene's strong implication `kleeneImp`
  (`max(2 - a, b)`), which fails reflexivity at the intermediate value `1`
  (`kleeneImp_one_one`, `kleeneImp_one_one_ne_lukasiewiczImp`), whereas classical Łukasiewicz
  implication is `lukasiewiczImp` (`min(2, 2 - a + b)`, `lukasiewiczImp_eq_two_iff`); likewise the
  biconditional evaluating to the designated top truth value `2` if and only if `a = b` is
  `min(a ⇒_Ł b, b ⇒_Ł a)` (`postBiconditional`, `postBiconditional_eq_two_iff`), whereas
  `max(lukasiewiczImp a b, lukasiewiczImp b a)` is identically `2` (`max_lukasiewiczImp_eq_two`)
  and `max(kleeneImp a b, kleeneImp b a)` fails both directions (`max_kleeneImp_zero_two_eq_two`,
  `max_kleeneImp_one_one_ne_two`).
-/

public section

noncomputable section

open Complex Convexity Matrix Metric Set TauCeti TauCeti.ComplexProjectiveSpace Topology

namespace Papers.arxiv_2510_01455

/-! ### 1. Three-Qutrit Unitary Carriers and Singly-Controlled Gates -/

/-- Three-qutrit computational basis vector `|a, b, c⟩` in `Fin 3 × Fin 3 × Fin 3 → ℂ`. -/
def basisVec3 (a b c : Fin 3) : Fin 3 × Fin 3 × Fin 3 → ℂ := Pi.single (a, b, c) 1

theorem basisVec3_def (a b c : Fin 3) : basisVec3 a b c = Pi.single (a, b, c) 1 := by rfl

@[simp, grind =] theorem basisVec3_apply (a b c : Fin 3) (p : Fin 3 × Fin 3 × Fin 3) :
    basisVec3 a b c p = if p = (a, b, c) then 1 else 0 :=
  Pi.single_apply (a, b, c) (1 : ℂ) p

/-- Three-qutrit computational basis vectors are injective in `(a, b, c)`. -/
theorem basisVec3_injective {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3}
    (h : basisVec3 a₁ b₁ c₁ = basisVec3 a₂ b₂ c₂) : (a₁, b₁, c₁) = (a₂, b₂, c₂) := by
  by_contra hne
  have hval := congrFun h (a₁, b₁, c₁)
  simp [hne] at hval

/-- Embedding of a single-qutrit state `ψ` on wire 3 with fixed computational basis controls
`a, b` on wires 1 and 2 (`|a⟩ ⊗ |b⟩ ⊗ ψ`). -/
def embedState3 (a b : Fin 3) (ψ : Fin 3 → ℂ) : Fin 3 × Fin 3 × Fin 3 → ℂ :=
  fun p ↦ if p.1 = a ∧ p.2.1 = b then ψ p.2.2 else 0

theorem embedState3_def (a b : Fin 3) (ψ : Fin 3 → ℂ) :
    embedState3 a b ψ = fun p ↦ if p.1 = a ∧ p.2.1 = b then ψ p.2.2 else 0 := by rfl

@[simp, grind =] theorem embedState3_apply (a b : Fin 3) (ψ : Fin 3 → ℂ)
    (p : Fin 3 × Fin 3 × Fin 3) :
    embedState3 a b ψ p = if p.1 = a ∧ p.2.1 = b then ψ p.2.2 else 0 := by rfl

@[simp] theorem embedState3_basisVec (a b c : Fin 3) :
    embedState3 a b (basisVec c) = basisVec3 a b c := by
  ext ⟨x, y, z⟩; rw [embedState3_apply, basisVec_apply, basisVec3_apply]
  by_cases hx : x = a <;> by_cases hy : y = b <;> by_cases hz : z = c <;> simp [hx, hy, hz]

/-- Extensionality of three-qutrit unitaries on the `27` computational basis vectors `basisVec3`. -/
theorem threeQutritUnitary_ext {U V : Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ}
    (h : ∀ a b c : Fin 3,
      (U : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ basisVec3 a b c =
        (V : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ basisVec3 a b c) :
    U = V := by
  apply Subtype.ext; ext ⟨x, y, z⟩ ⟨a, b, c⟩
  simpa [basisVec3_def, Matrix.mulVec_single_one] using congrFun (h a b c) (x, y, z)

/-- Group homomorphism embedding `Equiv.Perm (Fin 3 × Fin 3 × Fin 3)` into the three-qutrit
unitary group. -/
def threeQutritPermUnitaryHom :
    Equiv.Perm (Fin 3 × Fin 3 × Fin 3) →* Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  Matrix.permutationUnitary

/-- Three-qutrit permutation unitary mapping `|a, b, c⟩` to `|π(a, b, c)⟩`. -/
def threeQutritPermUnitary (π : Equiv.Perm (Fin 3 × Fin 3 × Fin 3)) :
    Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  threeQutritPermUnitaryHom π

theorem threeQutritPermUnitary_def (π : Equiv.Perm (Fin 3 × Fin 3 × Fin 3)) :
    threeQutritPermUnitary π = threeQutritPermUnitaryHom π := by rfl

theorem coe_threeQutritPermUnitary (π : Equiv.Perm (Fin 3 × Fin 3 × Fin 3)) :
    (threeQutritPermUnitary π : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) =
      π⁻¹.permMatrix ℂ :=
  Matrix.coe_permutationUnitary π

@[simp] theorem threeQutritPermUnitary_one :
    threeQutritPermUnitary (1 : Equiv.Perm (Fin 3 × Fin 3 × Fin 3)) = 1 :=
  map_one threeQutritPermUnitaryHom

@[simp] theorem threeQutritPermUnitary_mul (π₁ π₂ : Equiv.Perm (Fin 3 × Fin 3 × Fin 3)) :
    threeQutritPermUnitary π₁ * threeQutritPermUnitary π₂ = threeQutritPermUnitary (π₁ * π₂) :=
  (map_mul threeQutritPermUnitaryHom π₁ π₂).symm

@[simp] theorem threeQutritPermUnitary_inv (π : Equiv.Perm (Fin 3 × Fin 3 × Fin 3)) :
    (threeQutritPermUnitary π)⁻¹ = threeQutritPermUnitary π⁻¹ :=
  (map_inv threeQutritPermUnitaryHom π).symm

@[simp] theorem threeQutritPermUnitary_mulVec_basisVec3 (π : Equiv.Perm (Fin 3 × Fin 3 × Fin 3))
    (a b c : Fin 3) :
    (threeQutritPermUnitary π : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 a b c =
      basisVec3 (π (a, b, c)).1 (π (a, b, c)).2.1 (π (a, b, c)).2.2 := by
  ext p; rw [coe_threeQutritPermUnitary, Matrix.mulVec, dotProduct, basisVec3_apply]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    basisVec3_apply, Prod.mk.eta]
  rw [Finset.sum_eq_single (a, b, c) (fun q _ hq ↦ by simp [hq]) (by simp)]
  simp [Equiv.symm_apply_eq]

private def ctrlBlockMat (P : Fin 3 × Fin 3 → Bool) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix ((Fin 3 × Fin 3) × Fin 3) ((Fin 3 × Fin 3) × Fin 3) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      if P p.1 then A p.2 q.2 else (1 : Matrix (Fin 3) (Fin 3) ℂ) p.2 q.2
    else 0

private lemma ctrlBlockMat_one (P : Fin 3 × Fin 3 → Bool) : ctrlBlockMat P 1 = 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases hxy : x = y <;> simp [ctrlBlockMat, hxy, Matrix.one_apply, Prod.mk.injEq]

private lemma ctrlBlockMat_mul (P : Fin 3 × Fin 3 → Bool) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ctrlBlockMat P (A * B) = ctrlBlockMat P A * ctrlBlockMat P B := by
  ext ⟨x, i⟩ ⟨y, j⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x (fun z _ hz ↦ by simp [ctrlBlockMat, hz.symm]) (by simp)]
    cases hP : P x
    · by_cases hij : i = j <;> simp [ctrlBlockMat, hP, Matrix.one_apply, hij]
    · simp [ctrlBlockMat, hP, Matrix.mul_apply]
  · have hzero : ∀ z : Fin 3 × Fin 3,
        (∑ k : Fin 3, ctrlBlockMat P A (x, i) (z, k) * ctrlBlockMat P B (z, k) (y, j)) = 0 := by
      intro z; by_cases hxz : x = z
      · subst hxz; simp [ctrlBlockMat, hxy]
      · simp [ctrlBlockMat, hxz]
    simp_rw [hzero]; simp [ctrlBlockMat, hxy]

private lemma ctrlBlockMat_star (P : Fin 3 × Fin 3 → Bool) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    star (ctrlBlockMat P A) = ctrlBlockMat P (star A) := by
  ext ⟨x, i⟩ ⟨y, j⟩; by_cases hxy : x = y
  · subst hxy
    by_cases hij : i = j <;> cases hP : P x <;>
      simp [ctrlBlockMat, hP, hij, Ne.symm, Matrix.star_apply, Matrix.one_apply]
  · simp [ctrlBlockMat, hxy, Ne.symm hxy, Matrix.star_apply]

private lemma ctrlBlockMat_mulVec (P : Fin 3 × Fin 3 → Bool) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (w : (Fin 3 × Fin 3) × Fin 3 → ℂ) (x : Fin 3 × Fin 3) (i : Fin 3) :
    (ctrlBlockMat P A *ᵥ w) (x, i) =
      if P x then (A *ᵥ (fun j ↦ w (x, j))) i else w (x, i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single x (fun y _ hy ↦ by simp [ctrlBlockMat, hy.symm]) (by simp)]
  cases hP : P x <;> simp [ctrlBlockMat, hP, Matrix.one_apply, Matrix.mulVec, dotProduct]

private def reindexCtrlUnitaryHom (e : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3) × Fin 3)
    (P : Fin 3 × Fin 3 → Bool) :
    Matrix.unitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ where
  toFun U :=
    ⟨Matrix.reindexAlgEquiv ℂ ℂ e.symm (ctrlBlockMat P (U : Matrix (Fin 3) (Fin 3) ℂ)), by
      have hstar : ∀ M : Matrix ((Fin 3 × Fin 3) × Fin 3) ((Fin 3 × Fin 3) × Fin 3) ℂ,
          star (Matrix.reindexAlgEquiv ℂ ℂ e.symm M) =
            Matrix.reindexAlgEquiv ℂ ℂ e.symm (star M) := fun M ↦ by
        ext p q; simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.star_apply]
      rw [Matrix.mem_unitaryGroup_iff', hstar, ← map_mul, ctrlBlockMat_star, ← ctrlBlockMat_mul,
        Matrix.UnitaryGroup.star_mul_self U, ctrlBlockMat_one, map_one]⟩
  map_one' := Subtype.ext (by
    change Matrix.reindexAlgEquiv ℂ ℂ e.symm (ctrlBlockMat P 1) = 1
    rw [ctrlBlockMat_one, map_one])
  map_mul' U V := Subtype.ext (by
    change Matrix.reindexAlgEquiv ℂ ℂ e.symm
      (ctrlBlockMat P ((U : Matrix (Fin 3) (Fin 3) ℂ) * (V : Matrix (Fin 3) (Fin 3) ℂ))) = _
    rw [ctrlBlockMat_mul, map_mul]; rfl)

private lemma reindexCtrlUnitaryHom_mulVec
    (e : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3) × Fin 3)
    (P : Fin 3 × Fin 3 → Bool) (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (v : Fin 3 × Fin 3 × Fin 3 → ℂ) (p : Fin 3 × Fin 3 × Fin 3) :
    (((reindexCtrlUnitaryHom e P U : Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ) :
        Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ v) p =
      if P (e p).1 then
        ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ (fun j ↦ v (e.symm ((e p).1, j)))) (e p).2
      else v p := by
  change (Matrix.reindexAlgEquiv ℂ ℂ e.symm (ctrlBlockMat P (U : Matrix _ _ ℂ)) *ᵥ v) p = _
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e.symm]
  have h1 : (∑ r : (Fin 3 × Fin 3) × Fin 3,
      (Matrix.reindexAlgEquiv ℂ ℂ e.symm (ctrlBlockMat P (U : Matrix _ _ ℂ))) p (e.symm r) *
        v (e.symm r)) =
      (ctrlBlockMat P (U : Matrix _ _ ℂ) *ᵥ (fun r ↦ v (e.symm r))) ((e p).1, (e p).2) := by
    simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.mulVec, dotProduct]
  rw [h1, ctrlBlockMat_mulVec]; split_ifs <;> simp

private def wire3TargetEquiv : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3) × Fin 3 :=
  ⟨fun p ↦ ((p.1, p.2.1), p.2.2), fun q ↦ (q.1.1, q.1.2, q.2),
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

private def wire2TargetEquiv : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3) × Fin 3 :=
  ⟨fun p ↦ ((p.1, p.2.2), p.2.1), fun q ↦ (q.1.1, q.2, q.1.2),
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

/-- Singly-controlled three-qutrit gate homomorphism applying `U` to wire 3 when wire 1 is in
computational basis state `a₀`, and identity otherwise. -/
def ctrlWire1To3 (a₀ : Fin 3) :
    Matrix.unitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  reindexCtrlUnitaryHom wire3TargetEquiv (fun ab ↦ decide (ab.1 = a₀))

/-- Singly-controlled three-qutrit gate homomorphism applying `U` to wire 3 when wire 2 is in
computational basis state `b₀`, and identity otherwise. -/
def ctrlWire2To3 (b₀ : Fin 3) :
    Matrix.unitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  reindexCtrlUnitaryHom wire3TargetEquiv (fun ab ↦ decide (ab.2 = b₀))

/-- Singly-controlled three-qutrit gate homomorphism applying `U` to wire 2 when wire 1 is in
computational basis state `a₀`, and identity otherwise. -/
def ctrlWire1To2 (a₀ : Fin 3) :
    Matrix.unitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  reindexCtrlUnitaryHom wire2TargetEquiv (fun ac ↦ decide (ac.1 = a₀))

@[simp] theorem ctrlWire1To3_mulVec_embedState3 (a₀ : Fin 3) (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (a b : Fin 3) (ψ : Fin 3 → ℂ) :
    (ctrlWire1To3 a₀ U : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        embedState3 a b ψ =
      embedState3 a b (if a = a₀ then (U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ else ψ) := by
  ext ⟨x, y, z⟩; rw [ctrlWire1To3, reindexCtrlUnitaryHom_mulVec]; dsimp [wire3TargetEquiv]
  by_cases hxy : x = a ∧ y = b
  · rcases hxy with ⟨rfl, rfl⟩; by_cases ha : x = a₀ <;> simp [ha]
  · have hzero : (fun j ↦ embedState3 a b ψ (x, y, j)) = 0 := by
      ext j; simp [embedState3_apply, hxy]
    rw [hzero, Matrix.mulVec_zero]
    simp only [embedState3_apply, hxy, ↓reduceIte, Pi.zero_apply, ite_self]

@[simp] theorem ctrlWire2To3_mulVec_embedState3 (b₀ : Fin 3) (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (a b : Fin 3) (ψ : Fin 3 → ℂ) :
    (ctrlWire2To3 b₀ U : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        embedState3 a b ψ =
      embedState3 a b (if b = b₀ then (U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ else ψ) := by
  ext ⟨x, y, z⟩; rw [ctrlWire2To3, reindexCtrlUnitaryHom_mulVec]; dsimp [wire3TargetEquiv]
  by_cases hxy : x = a ∧ y = b
  · rcases hxy with ⟨rfl, rfl⟩; by_cases hb : y = b₀ <;> simp [hb]
  · have hzero : (fun j ↦ embedState3 a b ψ (x, y, j)) = 0 := by
      ext j; simp [embedState3_apply, hxy]
    rw [hzero, Matrix.mulVec_zero]
    simp only [embedState3_apply, hxy, ↓reduceIte, Pi.zero_apply, ite_self]

@[simp] theorem ctrlWire1To2_permUnitary_mulVec_embedState3 (a₀ : Fin 3) (σ : Equiv.Perm (Fin 3))
    (a b : Fin 3) (ψ : Fin 3 → ℂ) :
    (ctrlWire1To2 a₀ (permUnitary σ) :
        Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ embedState3 a b ψ =
      embedState3 a ((if a = a₀ then σ else 1) b) ψ := by
  ext ⟨x, y, z⟩; rw [ctrlWire1To2, reindexCtrlUnitaryHom_mulVec]; dsimp [wire2TargetEquiv]
  by_cases hxa : x = a
  · subst hxa
    by_cases ha : x = a₀ <;> simp [ha, permUnitary_mulVec_apply, Equiv.symm_apply_eq]
  · by_cases hx0 : x = a₀
    · subst hx0; rw [permUnitary_mulVec_apply]; simp [hxa]
    · simp [hx0, hxa]

/-- Action of `ctrlWire1To3` on a computational basis vector `basisVec3 a b c` for a permutation
gate `permUnitary σ`. -/
@[simp] theorem ctrlWire1To3_permUnitary_mulVec_basisVec3 (a₀ : Fin 3) (σ : Equiv.Perm (Fin 3))
    (a b c : Fin 3) :
    (ctrlWire1To3 a₀ (permUnitary σ) :
        Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ basisVec3 a b c =
      basisVec3 a b (if a = a₀ then σ c else c) := by
  rw [← embedState3_basisVec, ctrlWire1To3_mulVec_embedState3]
  by_cases ha : a = a₀ <;> simp [ha]

/-- Action of `ctrlWire2To3` on a computational basis vector `basisVec3 a b c` for a permutation
gate `permUnitary σ`. -/
@[simp] theorem ctrlWire2To3_permUnitary_mulVec_basisVec3 (b₀ : Fin 3) (σ : Equiv.Perm (Fin 3))
    (a b c : Fin 3) :
    (ctrlWire2To3 b₀ (permUnitary σ) :
        Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ basisVec3 a b c =
      basisVec3 a b (if b = b₀ then σ c else c) := by
  rw [← embedState3_basisVec, ctrlWire2To3_mulVec_embedState3]
  by_cases hb : b = b₀ <;> simp [hb]

/-- Action of `ctrlWire1To2` on a computational basis vector `basisVec3 a b c` for a permutation
gate `permUnitary σ`. -/
@[simp] theorem ctrlWire1To2_permUnitary_mulVec_basisVec3 (a₀ : Fin 3) (σ : Equiv.Perm (Fin 3))
    (a b c : Fin 3) :
    (ctrlWire1To2 a₀ (permUnitary σ) :
        Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ basisVec3 a b c =
      basisVec3 a ((if a = a₀ then σ else 1) b) c := by
  rw [← embedState3_basisVec, ctrlWire1To2_permUnitary_mulVec_embedState3, embedState3_basisVec]

/-! ### 2. Quasi-Symmetrical Barenco Template and 16-Gate Ternary Toffoli (Section 2.2) -/

/-- Intermediate computational state on wire 2 at the midpoint of the 8-gate Barenco-style
template after applying `σ₂` controlled on `a = a₂` and `σ₃` controlled on `a = a₃`. -/
def toffoliMidWire2 (a₂ a₃ : Fin 3) (σ₂ σ₃ : Equiv.Perm (Fin 3)) (a b : Fin 3) : Fin 3 :=
  (if a = a₃ then σ₃ else 1) ((if a = a₂ then σ₂ else 1) b)

theorem toffoliMidWire2_def (a₂ a₃ : Fin 3) (σ₂ σ₃ : Equiv.Perm (Fin 3)) (a b : Fin 3) :
    toffoliMidWire2 a₂ a₃ σ₂ σ₃ a b =
      (if a = a₃ then σ₃ else 1) ((if a = a₂ then σ₂ else 1) b) := by rfl

/-- Net integer exponent of the target unitary `G₁` accumulated on wire 3 across the 8-gate
quasi-symmetrical template for input controls `(a, b)`. -/
def toffoliTemplateExp (a₁ b₁ a₂ a₃ b₂ b₃ : Fin 3) (σ₂ σ₃ : Equiv.Perm (Fin 3)) (a b : Fin 3) :
    ℤ :=
  let b' := toffoliMidWire2 a₂ a₃ σ₂ σ₃ a b
  (if a = a₁ then 1 else 0) + (if b = b₁ then 1 else 0) -
    (if b' = b₂ then 1 else 0) - (if b' = b₃ then 1 else 0)

theorem toffoliTemplateExp_def (a₁ b₁ a₂ a₃ b₂ b₃ : Fin 3) (σ₂ σ₃ : Equiv.Perm (Fin 3))
    (a b : Fin 3) :
    toffoliTemplateExp a₁ b₁ a₂ a₃ b₂ b₃ σ₂ σ₃ a b =
      (if a = a₁ then 1 else 0) + (if b = b₁ then 1 else 0) -
        (if toffoliMidWire2 a₂ a₃ σ₂ σ₃ a b = b₂ then 1 else 0) -
        (if toffoliMidWire2 a₂ a₃ σ₂ σ₃ a b = b₃ then 1 else 0) := by rfl

/-- General 8-gate quasi-symmetrical reversible three-qutrit circuit template (left-to-right wire
order composed right-to-left on column vectors). -/
def toffoliTemplateUnitary (a₁ b₁ a₂ a₃ b₂ b₃ : Fin 3)
    (G₁ : Matrix.unitaryGroup (Fin 3) ℂ) (σ₂ σ₃ : Equiv.Perm (Fin 3)) :
    Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  ctrlWire1To2 a₂ (permUnitary σ₂)⁻¹ * ctrlWire1To2 a₃ (permUnitary σ₃)⁻¹ *
    ctrlWire2To3 b₃ G₁⁻¹ * ctrlWire2To3 b₂ G₁⁻¹ *
    ctrlWire1To2 a₃ (permUnitary σ₃) * ctrlWire1To2 a₂ (permUnitary σ₂) *
    ctrlWire2To3 b₁ G₁ * ctrlWire1To3 a₁ G₁

theorem toffoliTemplateUnitary_def (a₁ b₁ a₂ a₃ b₂ b₃ : Fin 3)
    (G₁ : Matrix.unitaryGroup (Fin 3) ℂ) (σ₂ σ₃ : Equiv.Perm (Fin 3)) :
    toffoliTemplateUnitary a₁ b₁ a₂ a₃ b₂ b₃ G₁ σ₂ σ₃ =
      ctrlWire1To2 a₂ (permUnitary σ₂)⁻¹ * ctrlWire1To2 a₃ (permUnitary σ₃)⁻¹ *
        ctrlWire2To3 b₃ G₁⁻¹ * ctrlWire2To3 b₂ G₁⁻¹ *
        ctrlWire1To2 a₃ (permUnitary σ₃) * ctrlWire1To2 a₂ (permUnitary σ₂) *
        ctrlWire2To3 b₁ G₁ * ctrlWire1To3 a₁ G₁ := by rfl

private lemma cond_zpow_pos (p : Prop) [Decidable p] (G : Matrix.unitaryGroup (Fin 3) ℂ)
    (ψ : Fin 3 → ℂ) :
    (if p then (G : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ else ψ) =
      (((G ^ (if p then (1 : ℤ) else 0) : Matrix.unitaryGroup (Fin 3) ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ) := by split_ifs <;> simp

private lemma cond_zpow_neg (p : Prop) [Decidable p] (G : Matrix.unitaryGroup (Fin 3) ℂ)
    (ψ : Fin 3 → ℂ) :
    (if p then ((G⁻¹ : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ else ψ) =
      (((G ^ (-(if p then (1 : ℤ) else 0)) : Matrix.unitaryGroup (Fin 3) ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ) := by split_ifs <;> simp

private lemma zpow_mulVec_zpow (G : Matrix.unitaryGroup (Fin 3) ℂ) (m n : ℤ) (ψ : Fin 3 → ℂ) :
    ((G ^ m : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
        (((G ^ n : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ) =
      (((G ^ (n + m) : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.UnitaryGroup.mul_val, ← _root_.zpow_add, add_comm]

private lemma ite_perm_inv_cancel (p : Prop) [Decidable p] (σ : Equiv.Perm (Fin 3)) (x : Fin 3) :
    (if p then σ⁻¹ else 1) ((if p then σ else 1) x) = x := by split_ifs <;> simp

/-- General action theorem for `toffoliTemplateUnitary`: for all computational controls
`a, b : Fin 3` and every wire-3 state vector `ψ : Fin 3 → ℂ`, the control wires `a, b` are
restored without garbage while wire 3 undergoes `G₁ ^ toffoliTemplateExp ... a b`. -/
theorem toffoliTemplateUnitary_mulVec_embedState3 (a₁ b₁ a₂ a₃ b₂ b₃ : Fin 3)
    (G₁ : Matrix.unitaryGroup (Fin 3) ℂ) (σ₂ σ₃ : Equiv.Perm (Fin 3))
    (a b : Fin 3) (ψ : Fin 3 → ℂ) :
    (toffoliTemplateUnitary a₁ b₁ a₂ a₃ b₂ b₃ G₁ σ₂ σ₃ :
        Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ embedState3 a b ψ =
      embedState3 a b
        (((G₁ ^ toffoliTemplateExp a₁ b₁ a₂ a₃ b₂ b₃ σ₂ σ₃ a b :
            Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ) := by
  rw [toffoliTemplateUnitary_def]
  simp only [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, permUnitary_inv]
  rw [ctrlWire1To3_mulVec_embedState3, cond_zpow_pos,
    ctrlWire2To3_mulVec_embedState3, cond_zpow_pos, zpow_mulVec_zpow,
    ctrlWire1To2_permUnitary_mulVec_embedState3,
    ctrlWire1To2_permUnitary_mulVec_embedState3, ← toffoliMidWire2_def,
    ctrlWire2To3_mulVec_embedState3, cond_zpow_neg, zpow_mulVec_zpow,
    ctrlWire2To3_mulVec_embedState3, cond_zpow_neg, zpow_mulVec_zpow,
    toffoliMidWire2_def, ctrlWire1To2_permUnitary_mulVec_embedState3, ite_perm_inv_cancel,
    ctrlWire1To2_permUnitary_mulVec_embedState3, ite_perm_inv_cancel,
    ← toffoliMidWire2_def, toffoliTemplateExp_def]
  rfl

/-- Action of `toffoliTemplateUnitary` on a computational basis vector `basisVec3 a b c` when the
target gate `G₁` is a permutation unitary `permUnitary τ`. -/
theorem toffoliTemplateUnitary_permUnitary_mulVec_basisVec3
    (a₁ b₁ a₂ a₃ b₂ b₃ : Fin 3) (τ σ₂ σ₃ : Equiv.Perm (Fin 3)) (a b c : Fin 3) :
    (toffoliTemplateUnitary a₁ b₁ a₂ a₃ b₂ b₃ (permUnitary τ) σ₂ σ₃ :
        Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ basisVec3 a b c =
      basisVec3 a b ((τ ^ toffoliTemplateExp a₁ b₁ a₂ a₃ b₂ b₃ σ₂ σ₃ a b) c) := by
  rw [← embedState3_basisVec, toffoliTemplateUnitary_mulVec_embedState3, permUnitary_def,
    ← MonoidHom.map_zpow (permUnitaryHom 2), ← permUnitary_def, permUnitary_mul_vec,
    embedState3_basisVec]

/-- First 8-gate instance of the quasi-symmetrical template, executing `SHIFT+1` on wire 3 when
`(a, b) ∈ {(0, 0), (1, 1), (2, 2)}` and identity otherwise. -/
def toffoliInstance1 : Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  toffoliTemplateUnitary 1 1 0 1 1 2 (permUnitary shiftMinus1Perm) shiftPlus1Perm shiftMinus1Perm

theorem toffoliInstance1_def :
    toffoliInstance1 = toffoliTemplateUnitary 1 1 0 1 1 2
      (permUnitary shiftMinus1Perm) shiftPlus1Perm shiftMinus1Perm := by rfl

private lemma toffoliInstance1_perm_eq (a b : Fin 3) :
    shiftMinus1Perm ^ toffoliTemplateExp 1 1 0 1 1 2 shiftPlus1Perm shiftMinus1Perm a b =
      if a = b then shiftPlus1Perm else 1 := by
  rw [toffoliTemplateExp_def, toffoliMidWire2_def, shiftPlus1Perm_def, shiftMinus1Perm_def]
  fin_cases a <;> fin_cases b <;> decide

/-- Exact computational-basis action of `toffoliInstance1`: control pairs `a = b` (`|00⟩, |11⟩,
|22⟩`) apply `SHIFT+1` (`shiftPlus1Perm`) to wire 3, while all other control pairs act
trivially. -/
@[simp] theorem toffoliInstance1_mulVec_basisVec3 (a b c : Fin 3) :
    (toffoliInstance1 : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 a b c =
      basisVec3 a b (if a = b then shiftPlus1Perm c else c) := by
  rw [toffoliInstance1_def, toffoliTemplateUnitary_permUnitary_mulVec_basisVec3,
    toffoliInstance1_perm_eq]
  by_cases hab : a = b <;> simp [hab]

/-- Second 8-gate instance of the quasi-symmetrical template, executing `SHIFT+2` (`SHIFT-1`) on
wire 3 when `(a, b) ∈ {(0, 0), (1, 2), (2, 1)}` and identity otherwise. -/
def toffoliInstance2 : Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  toffoliTemplateUnitary 1 2 0 2 0 1 (permUnitary shiftPlus1Perm) shiftPlus1Perm shiftMinus1Perm

theorem toffoliInstance2_def :
    toffoliInstance2 = toffoliTemplateUnitary 1 2 0 2 0 1
      (permUnitary shiftPlus1Perm) shiftPlus1Perm shiftMinus1Perm := by rfl

private lemma toffoliInstance2_perm_eq (a b : Fin 3) :
    shiftPlus1Perm ^ toffoliTemplateExp 1 2 0 2 0 1 shiftPlus1Perm shiftMinus1Perm a b =
      if a + b = 0 then shiftMinus1Perm else 1 := by
  rw [toffoliTemplateExp_def, toffoliMidWire2_def, shiftPlus1Perm_def, shiftMinus1Perm_def]
  fin_cases a <;> fin_cases b <;> decide

/-- Exact computational-basis action of `toffoliInstance2`: control pairs with `a + b = 0`
(`|00⟩, |12⟩, |21⟩`) apply `SHIFT+2` (`shiftMinus1Perm`) to wire 3, while all other control pairs
act trivially. -/
@[simp] theorem toffoliInstance2_mulVec_basisVec3 (a b c : Fin 3) :
    (toffoliInstance2 : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 a b c =
      basisVec3 a b (if a + b = 0 then shiftMinus1Perm c else c) := by
  rw [toffoliInstance2_def, toffoliTemplateUnitary_permUnitary_mulVec_basisVec3,
    toffoliInstance2_perm_eq]
  by_cases hab : a + b = 0 <;> simp [hab]

/-- The 16-gate ternary `GF(3)` Toffoli circuit composing `toffoliInstance1` followed by
`toffoliInstance2`. -/
def ternaryToffoliCircuit : Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  toffoliInstance2 * toffoliInstance1

theorem ternaryToffoliCircuit_def :
    ternaryToffoliCircuit = toffoliInstance2 * toffoliInstance1 := by rfl

/-- Reversible `GF(3)` Toffoli permutation `(a, b, c) ↦ (a, b, a * b + c)` on
`Fin 3 × Fin 3 × Fin 3`. -/
def gf3ToffoliPerm : Equiv.Perm (Fin 3 × Fin 3 × Fin 3) where
  toFun p := (p.1, p.2.1, p.1 * p.2.1 + p.2.2)
  invFun p := (p.1, p.2.1, p.2.2 - p.1 * p.2.1)
  left_inv := fun ⟨a, b, c⟩ ↦ by simp
  right_inv := fun ⟨a, b, c⟩ ↦ by simp

@[simp, grind =] theorem gf3ToffoliPerm_apply (a b c : Fin 3) :
    gf3ToffoliPerm (a, b, c) = (a, b, a * b + c) := by rfl

/-- Target `27 × 27` `GF(3)` Toffoli permutation unitary realizing `|a, b, c⟩ ↦ |a, b, a * b + c⟩`.
-/
def gf3ToffoliUnitary : Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  threeQutritPermUnitary gf3ToffoliPerm

theorem gf3ToffoliUnitary_def : gf3ToffoliUnitary = threeQutritPermUnitary gf3ToffoliPerm := by rfl

@[simp] theorem gf3ToffoliUnitary_mulVec_basisVec3 (a b c : Fin 3) :
    (gf3ToffoliUnitary : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 a b c =
      basisVec3 a b (a * b + c) := by
  rw [gf3ToffoliUnitary_def, threeQutritPermUnitary_mulVec_basisVec3, gf3ToffoliPerm_apply]

private lemma gf3_toffoli_combine_shifts (a b c : Fin 3) :
    (if a + b = 0 then shiftMinus1Perm (if a = b then shiftPlus1Perm c else c)
      else (if a = b then shiftPlus1Perm c else c)) = a * b + c := by
  rw [shiftPlus1Perm_def, shiftMinus1Perm_def]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Computational-basis action of the 16-gate `ternaryToffoliCircuit`: every `|a, b, c⟩` maps to
`|a, b, a * b + c⟩` over `GF(3)`. -/
@[simp] theorem ternaryToffoliCircuit_mulVec_basisVec3 (a b c : Fin 3) :
    (ternaryToffoliCircuit : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 a b c =
      basisVec3 a b (a * b + c) := by
  rw [ternaryToffoliCircuit_def, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    toffoliInstance1_mulVec_basisVec3, toffoliInstance2_mulVec_basisVec3,
    gf3_toffoli_combine_shifts]

/-- Exact `27 × 27` unitary equality between the 16-gate `ternaryToffoliCircuit` and
`gf3ToffoliUnitary`. -/
theorem ternaryToffoliCircuit_eq_gf3ToffoliUnitary : ternaryToffoliCircuit = gf3ToffoliUnitary :=
  threeQutritUnitary_ext fun a b c ↦ by
    rw [ternaryToffoliCircuit_mulVec_basisVec3, gf3ToffoliUnitary_mulVec_basisVec3]

/-- `GF(3)` multiplier specialization: initializing ancilla `c = 0` computes `|a, b, a * b⟩`. -/
theorem ternaryToffoliCircuit_multiplier (a b : Fin 3) :
    (ternaryToffoliCircuit : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 a b 0 =
      basisVec3 a b (a * b) := by
  rw [ternaryToffoliCircuit_mulVec_basisVec3, add_zero]

/-- `GF(3)` adder specialization: fixing control `b = 1` computes `|a, 1, a + c⟩`. -/
theorem ternaryToffoliCircuit_adder (a c : Fin 3) :
    (ternaryToffoliCircuit : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 a 1 c =
      basisVec3 a 1 (a + c) := by
  rw [ternaryToffoliCircuit_mulVec_basisVec3, mul_one]

/-! ### 3. Ternary Łukasiewicz / Post / Kleene Logic and 4-Multiplexer MIN/MAX Circuits -/

/-- Ternary Łukasiewicz / Post / Kleene negation `¬a = 2 - a` on `Fin 3` (`0 ↔ 2`, `1 ↦ 1`). -/
def lukasiewiczNeg (a : Fin 3) : Fin 3 := ⟨2 - a.1, by omega⟩

theorem lukasiewiczNeg_def (a : Fin 3) : lukasiewiczNeg a = ⟨2 - a.1, by omega⟩ := by rfl

@[simp, grind =] theorem val_lukasiewiczNeg (a : Fin 3) : (lukasiewiczNeg a).1 = 2 - a.1 := by rfl
@[simp] theorem lukasiewiczNeg_zero : lukasiewiczNeg 0 = 2 := by decide
@[simp] theorem lukasiewiczNeg_one : lukasiewiczNeg 1 = 1 := by decide
@[simp] theorem lukasiewiczNeg_two : lukasiewiczNeg 2 = 0 := by decide

/-- Ternary negation `lukasiewiczNeg` is an involution. -/
@[simp] theorem lukasiewiczNeg_lukasiewiczNeg (a : Fin 3) :
    lukasiewiczNeg (lukasiewiczNeg a) = a := by fin_cases a <;> decide

/-- De Morgan duality of `lukasiewiczNeg` over `min`. -/
theorem lukasiewiczNeg_min (a b : Fin 3) :
    lukasiewiczNeg (min a b) = max (lukasiewiczNeg a) (lukasiewiczNeg b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- De Morgan duality of `lukasiewiczNeg` over `max`. -/
theorem lukasiewiczNeg_max (a b : Fin 3) :
    lukasiewiczNeg (max a b) = min (lukasiewiczNeg a) (lukasiewiczNeg b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Classical ternary Łukasiewicz implication `a ⇒_Ł b = min(2, 2 - a + b)` on `Fin 3`. -/
def lukasiewiczImp (a b : Fin 3) : Fin 3 := ⟨min 2 (2 - a.1 + b.1), by omega⟩

theorem lukasiewiczImp_def (a b : Fin 3) :
    lukasiewiczImp a b = ⟨min 2 (2 - a.1 + b.1), by omega⟩ := by rfl

@[simp, grind =] theorem val_lukasiewiczImp (a b : Fin 3) :
    (lukasiewiczImp a b).1 = min 2 (2 - a.1 + b.1) := by rfl

/-- Ternary Łukasiewicz implication evaluates to top truth value `2` if and only if `a ≤ b`. -/
theorem lukasiewiczImp_eq_two_iff (a b : Fin 3) : lukasiewiczImp a b = 2 ↔ a ≤ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Kleene strong ternary implication `a ⇒_K b = max(¬a, b)` on `Fin 3`. -/
def kleeneImp (a b : Fin 3) : Fin 3 := max (lukasiewiczNeg a) b

theorem kleeneImp_def (a b : Fin 3) : kleeneImp a b = max (lukasiewiczNeg a) b := by rfl

/-- At the intermediate truth value `1`, `kleeneImp 1 1 = 1` rather than top truth value `2`. -/
@[simp] theorem kleeneImp_one_one : kleeneImp 1 1 = 1 := by decide

/-- Kleene implication fails the order-reflexivity law `a ⇒ a = 2` at `a = 1`. -/
theorem kleeneImp_one_one_ne_two : kleeneImp 1 1 ≠ 2 := by decide

/-- Kleene implication `max(2 - a, b)` differs from Łukasiewicz implication `min(2, 2 - a + b)` at
`(a, b) = (1, 1)`. -/
theorem kleeneImp_one_one_ne_lukasiewiczImp : kleeneImp 1 1 ≠ lukasiewiczImp 1 1 := by decide

/-- Standard ternary Łukasiewicz / Post biconditional `min(a ⇒_Ł b, b ⇒_Ł a)` on `Fin 3`. -/
def postBiconditional (a b : Fin 3) : Fin 3 := min (lukasiewiczImp a b) (lukasiewiczImp b a)

theorem postBiconditional_def (a b : Fin 3) :
    postBiconditional a b = min (lukasiewiczImp a b) (lukasiewiczImp b a) := by rfl

/-- Symmetry of `postBiconditional`. -/
theorem postBiconditional_comm (a b : Fin 3) : postBiconditional a b = postBiconditional b a :=
  min_comm _ _

/-- `postBiconditional a b` evaluates to `2` if and only if `a = b`, whereas `max` of the two
directed Łukasiewicz implications is identically `2`. -/
theorem postBiconditional_eq_two_iff (a b : Fin 3) : postBiconditional a b = 2 ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Taking `max` instead of `min` of the two directed Łukasiewicz implications yields the constant
value `2` for all `a, b : Fin 3`. -/
theorem max_lukasiewiczImp_eq_two (a b : Fin 3) :
    max (lukasiewiczImp a b) (lukasiewiczImp b a) = 2 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Under `kleeneImp`, `max(a ⇒_K b, b ⇒_K a)` evaluates to `2` on distinct inputs `(0, 2)`. -/
theorem max_kleeneImp_zero_two_eq_two : max (kleeneImp 0 2) (kleeneImp 2 0) = 2 := by decide

/-- Under `kleeneImp`, `max(1 ⇒_K 1, 1 ⇒_K 1)` equals `1 ≠ 2` on equal inputs `(1, 1)`. -/
theorem max_kleeneImp_one_one_ne_two : max (kleeneImp 1 1) (kleeneImp 1 1) ≠ 2 := by decide

/-- Even with `min`, `min(1 ⇒_K 1, 1 ⇒_K 1) = 1 ≠ 2` when `kleeneImp` is used in place of
`lukasiewiczImp`. -/
theorem min_kleeneImp_one_one_ne_two : min (kleeneImp 1 1) (kleeneImp 1 1) ≠ 2 := by decide

/-- Three-qutrit quantum multiplexer controlled by wire 1 and targeting wire 3 with branches
`(U₀, U₁, U₂)`. -/
def muxWire1To3 (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ) :
    Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  ctrlWire1To3 0 U₀ * ctrlWire1To3 1 U₁ * ctrlWire1To3 2 U₂

theorem muxWire1To3_def (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ) :
    muxWire1To3 U₀ U₁ U₂ = ctrlWire1To3 0 U₀ * ctrlWire1To3 1 U₁ * ctrlWire1To3 2 U₂ := by rfl

/-- Three-qutrit quantum multiplexer controlled by wire 2 and targeting wire 3 with branches
`(U₀, U₁, U₂)`. -/
def muxWire2To3 (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ) :
    Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  ctrlWire2To3 0 U₀ * ctrlWire2To3 1 U₁ * ctrlWire2To3 2 U₂

theorem muxWire2To3_def (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ) :
    muxWire2To3 U₀ U₁ U₂ = ctrlWire2To3 0 U₀ * ctrlWire2To3 1 U₁ * ctrlWire2To3 2 U₂ := by rfl

@[simp] theorem muxWire1To3_mulVec_embedState3 (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ)
    (a b : Fin 3) (ψ : Fin 3 → ℂ) :
    (muxWire1To3 U₀ U₁ U₂ : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        embedState3 a b ψ =
      embedState3 a b (((![U₀, U₁, U₂] a : Matrix.unitaryGroup (Fin 3) ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ) := by
  rw [muxWire1To3_def]
  simp only [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, ctrlWire1To3_mulVec_embedState3]
  fin_cases a <;> simp

@[simp] theorem muxWire2To3_mulVec_embedState3 (U₀ U₁ U₂ : Matrix.unitaryGroup (Fin 3) ℂ)
    (a b : Fin 3) (ψ : Fin 3 → ℂ) :
    (muxWire2To3 U₀ U₁ U₂ : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        embedState3 a b ψ =
      embedState3 a b (((![U₀, U₁, U₂] b : Matrix.unitaryGroup (Fin 3) ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ψ) := by
  rw [muxWire2To3_def]
  simp only [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, ctrlWire2To3_mulVec_embedState3]
  fin_cases b <;> simp

/-- Exact 4-multiplexer three-qutrit circuit with branches `[(1), I, I]` on wire 1,
`[(02), (2), I]` on wire 2, `[(01), (12), I]` on wire 1, and `[I, I, (2)]` on wire 2. -/
def fig27DisplayedCircuit : Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  muxWire2To3 1 1 (permUnitary shiftMinus1Perm) *
    muxWire1To3 (permUnitary (Equiv.swap 0 1)) (permUnitary (Equiv.swap 1 2)) 1 *
    muxWire2To3 (permUnitary (Equiv.swap 0 2)) (permUnitary shiftMinus1Perm) 1 *
    muxWire1To3 (permUnitary shiftPlus1Perm) 1 1

theorem fig27DisplayedCircuit_def :
    fig27DisplayedCircuit =
      muxWire2To3 1 1 (permUnitary shiftMinus1Perm) *
        muxWire1To3 (permUnitary (Equiv.swap 0 1)) (permUnitary (Equiv.swap 1 2)) 1 *
        muxWire2To3 (permUnitary (Equiv.swap 0 2)) (permUnitary shiftMinus1Perm) 1 *
        muxWire1To3 (permUnitary shiftPlus1Perm) 1 1 := by rfl

/-- Exact 4-multiplexer three-qutrit circuit with branches `[(1), I, I]` on wire 1,
`[(12), I, (1)]` on wire 2, `[(1), I, (12)]` on wire 1, and `[I, (1), I]` on wire 2. -/
def fig28DisplayedCircuit : Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ :=
  muxWire2To3 1 (permUnitary shiftPlus1Perm) 1 *
    muxWire1To3 (permUnitary shiftPlus1Perm) 1 (permUnitary (Equiv.swap 1 2)) *
    muxWire2To3 (permUnitary (Equiv.swap 1 2)) 1 (permUnitary shiftPlus1Perm) *
    muxWire1To3 (permUnitary shiftPlus1Perm) 1 1

theorem fig28DisplayedCircuit_def :
    fig28DisplayedCircuit =
      muxWire2To3 1 (permUnitary shiftPlus1Perm) 1 *
        muxWire1To3 (permUnitary shiftPlus1Perm) 1 (permUnitary (Equiv.swap 1 2)) *
        muxWire2To3 (permUnitary (Equiv.swap 1 2)) 1 (permUnitary shiftPlus1Perm) *
        muxWire1To3 (permUnitary shiftPlus1Perm) 1 1 := by rfl

/-- Decomposition of `fig27DisplayedCircuit` into its `6` non-identity singly-controlled gates. -/
theorem fig27DisplayedCircuit_eq_controlledGates :
    fig27DisplayedCircuit =
      ctrlWire2To3 2 (permUnitary shiftMinus1Perm) *
        ctrlWire1To3 0 (permUnitary (Equiv.swap 0 1)) *
        ctrlWire1To3 1 (permUnitary (Equiv.swap 1 2)) *
        ctrlWire2To3 0 (permUnitary (Equiv.swap 0 2)) *
        ctrlWire2To3 1 (permUnitary shiftMinus1Perm) *
        ctrlWire1To3 0 (permUnitary shiftPlus1Perm) := by
  simp [fig27DisplayedCircuit_def, muxWire1To3_def, muxWire2To3_def, mul_assoc]

/-- Decomposition of `fig28DisplayedCircuit` into its `6` non-identity singly-controlled gates. -/
theorem fig28DisplayedCircuit_eq_controlledGates :
    fig28DisplayedCircuit =
      ctrlWire2To3 1 (permUnitary shiftPlus1Perm) *
        ctrlWire1To3 0 (permUnitary shiftPlus1Perm) *
        ctrlWire1To3 2 (permUnitary (Equiv.swap 1 2)) *
        ctrlWire2To3 0 (permUnitary (Equiv.swap 1 2)) *
        ctrlWire2To3 2 (permUnitary shiftPlus1Perm) *
        ctrlWire1To3 0 (permUnitary shiftPlus1Perm) := by
  simp [fig28DisplayedCircuit_def, muxWire1To3_def, muxWire2To3_def, mul_assoc]

/-- Exact 9-input repaired truth-table theorem: `fig27DisplayedCircuit` computes `max a b` on
wire 3 for every computational input `(a, b)` initialized with ancilla `0`. -/
theorem fig27DisplayedCircuit_computes_max (a b : Fin 3) :
    (fig27DisplayedCircuit : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 a b 0 =
      basisVec3 a b (max a b) := by
  rw [fig27DisplayedCircuit_eq_controlledGates]
  simp only [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    ctrlWire1To3_permUnitary_mulVec_basisVec3, ctrlWire2To3_permUnitary_mulVec_basisVec3]
  congr 1; rw [shiftPlus1Perm_def, shiftMinus1Perm_def]; fin_cases a <;> fin_cases b <;> decide

/-- Exact 9-input repaired truth-table theorem: `fig28DisplayedCircuit` computes `min a b` on
wire 3 for every computational input `(a, b)` initialized with ancilla `0`. -/
theorem fig28DisplayedCircuit_computes_min (a b : Fin 3) :
    (fig28DisplayedCircuit : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 a b 0 =
      basisVec3 a b (min a b) := by
  rw [fig28DisplayedCircuit_eq_controlledGates]
  simp only [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    ctrlWire1To3_permUnitary_mulVec_basisVec3, ctrlWire2To3_permUnitary_mulVec_basisVec3]
  congr 1; rw [shiftPlus1Perm_def]; fin_cases a <;> fin_cases b <;> decide

/-- Explicit evaluation of `fig27DisplayedCircuit` on `|2, 0, 0⟩`, producing `|2, 0, 2⟩`. -/
theorem fig27DisplayedCircuit_two_zero_eq :
    (fig27DisplayedCircuit : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 2 0 0 =
      basisVec3 2 0 2 := by simpa using fig27DisplayedCircuit_computes_max 2 0

/-- Counterexample refuting the caption of `fig27DisplayedCircuit` as a `MIN` circuit at input
`(2, 0)`. -/
theorem fig27DisplayedCircuit_not_min :
    (fig27DisplayedCircuit : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 2 0 0 ≠
      basisVec3 2 0 (min 2 0) := by
  rw [fig27DisplayedCircuit_two_zero_eq]; exact fun h ↦ absurd (basisVec3_injective h) (by decide)

/-- Explicit evaluation of `fig28DisplayedCircuit` on `|2, 0, 0⟩`, producing `|2, 0, 0⟩`. -/
theorem fig28DisplayedCircuit_two_zero_eq :
    (fig28DisplayedCircuit : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 2 0 0 =
      basisVec3 2 0 0 := by simpa using fig28DisplayedCircuit_computes_min 2 0

/-- Counterexample refuting the caption of `fig28DisplayedCircuit` as a `MAX` circuit at input
`(2, 0)`. -/
theorem fig28DisplayedCircuit_not_max :
    (fig28DisplayedCircuit : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) ℂ) *ᵥ
        basisVec3 2 0 0 ≠
      basisVec3 2 0 (max 2 0) := by
  rw [fig28DisplayedCircuit_two_zero_eq]; exact fun h ↦ absurd (basisVec3_injective h) (by decide)

private lemma ch_mul_z3_mul_ch_eq_swap02_aux :
    chUnitary * z3Unitary * chUnitary = permUnitary (Equiv.swap 0 2) := by
  have hinv_sq : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = (3 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  have h02 : (Equiv.swap (0 : Fin 3) 2)⁻¹ = Equiv.swap 0 2 := by decide
  have h5 : omegaC ^ 5 = omegaC ^ 2 := (omegaC_pow_inj_mod 5 2).mpr rfl
  have h6 : omegaC ^ 6 = 1 := by rw [(omegaC_pow_inj_mod 6 0).mpr rfl, pow_zero]
  apply Subtype.ext; rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, coe_z3Unitary]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_diagonal, Matrix.mul_diagonal,
    Matrix.mul_diagonal, permUnitary_apply, h02]
  simp only [chUnitary_apply]
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, one_div, omegaC_pow_four] <;>
    ring_nf <;> simp only [hinv_sq, omegaC_cube, omegaC_pow_four, h5, h6, omegaC_sq_eq] <;> ring1

private lemma permUnitary_mem_closure_ch_z3_aux (σ : Equiv.Perm (Fin 3)) :
    permUnitary σ ∈
      Subgroup.closure ({chUnitary, z3Unitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ)) := by
  let S := Subgroup.closure ({chUnitary, z3Unitary} : Set (Matrix.unitaryGroup (Fin 3) ℂ))
  have hch : chUnitary ∈ S := Subgroup.subset_closure (by simp)
  have hz3 : z3Unitary ∈ S := Subgroup.subset_closure (by simp)
  have h12 : permUnitary (Equiv.swap (1 : Fin 3) 2) ∈ S := chUnitary_sq ▸ pow_mem hch 2
  have h02 : permUnitary (Equiv.swap (0 : Fin 3) 2) ∈ S :=
    ch_mul_z3_mul_ch_eq_swap02_aux ▸ mul_mem (mul_mem hch hz3) hch
  have hall : ∀ τ : Equiv.Perm (Fin 3),
      τ = 1 ∨ τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 2 ∨
      τ = Equiv.swap 0 2 * Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 0 2 ∨
      τ = Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 0 2 := by decide
  rcases hall σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact permUnitary_one.symm ▸ one_mem S
  · exact h12
  · exact h02
  · exact permUnitary_mul _ _ ▸ mul_mem h02 h12
  · exact permUnitary_mul _ _ ▸ mul_mem h12 h02
  · rw [← permUnitary_mul, ← permUnitary_mul]; exact mul_mem (mul_mem h02 h12) h02

/-- Subgroup of three-qutrit unitaries generated by singly-controlled Chrestenson (`chUnitary`) and
`Z₃` (`z3Unitary`) gates across control/target wire pairs `(1 → 3)`, `(2 → 3)`, and `(1 → 2)`. -/
def threeQutritCtrlChZ3Subgroup : Subgroup (Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ) :=
  Subgroup.closure
    ({U | ∃ c : Fin 3, U = ctrlWire1To3 c chUnitary ∨ U = ctrlWire1To3 c z3Unitary ∨
        U = ctrlWire2To3 c chUnitary ∨ U = ctrlWire2To3 c z3Unitary ∨
        U = ctrlWire1To2 c chUnitary ∨ U = ctrlWire1To2 c z3Unitary})

private lemma ctrlWire_perm_mem_threeQutritCtrlChZ3Subgroup (c : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    ctrlWire1To3 c (permUnitary σ) ∈ threeQutritCtrlChZ3Subgroup ∧
      ctrlWire2To3 c (permUnitary σ) ∈ threeQutritCtrlChZ3Subgroup ∧
      ctrlWire1To2 c (permUnitary σ) ∈ threeQutritCtrlChZ3Subgroup := by
  have hlift : ∀ f : Matrix.unitaryGroup (Fin 3) ℂ →*
      Matrix.unitaryGroup (Fin 3 × Fin 3 × Fin 3) ℂ,
      f chUnitary ∈ threeQutritCtrlChZ3Subgroup → f z3Unitary ∈ threeQutritCtrlChZ3Subgroup →
      f (permUnitary σ) ∈ threeQutritCtrlChZ3Subgroup := fun f hch hz3 ↦
    (Subgroup.closure_le (K := threeQutritCtrlChZ3Subgroup.comap f)).2
      (by rintro g (rfl | rfl) <;> assumption) (permUnitary_mem_closure_ch_z3_aux σ)
  exact ⟨hlift _ (Subgroup.subset_closure ⟨c, by simp⟩) (Subgroup.subset_closure ⟨c, by simp⟩),
    hlift _ (Subgroup.subset_closure ⟨c, by simp⟩) (Subgroup.subset_closure ⟨c, by simp⟩),
    hlift _ (Subgroup.subset_closure ⟨c, by simp⟩) (Subgroup.subset_closure ⟨c, by simp⟩)⟩

/-- Synthesis theorem for the three-qutrit circuits: `ternaryToffoliCircuit`,
`fig27DisplayedCircuit`, and `fig28DisplayedCircuit` all belong to `threeQutritCtrlChZ3Subgroup`.
-/
theorem circuits_mem_threeQutritCtrlChZ3Subgroup :
    ternaryToffoliCircuit ∈ threeQutritCtrlChZ3Subgroup ∧
      fig27DisplayedCircuit ∈ threeQutritCtrlChZ3Subgroup ∧
      fig28DisplayedCircuit ∈ threeQutritCtrlChZ3Subgroup := by
  have h13 := fun c σ ↦ (ctrlWire_perm_mem_threeQutritCtrlChZ3Subgroup c σ).1
  have h23 := fun c σ ↦ (ctrlWire_perm_mem_threeQutritCtrlChZ3Subgroup c σ).2.1
  have h12 := fun c σ ↦ (ctrlWire_perm_mem_threeQutritCtrlChZ3Subgroup c σ).2.2
  have htmpl : ∀ a₁ b₁ a₂ a₃ b₂ b₃ τ σ₂ σ₃,
      toffoliTemplateUnitary a₁ b₁ a₂ a₃ b₂ b₃ (permUnitary τ) σ₂ σ₃ ∈
        threeQutritCtrlChZ3Subgroup := fun _ _ _ _ _ _ _ _ _ ↦ by
    rw [toffoliTemplateUnitary_def]; simp only [permUnitary_inv]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem
      (mul_mem (h12 _ _) (h12 _ _)) (h23 _ _)) (h23 _ _)) (h12 _ _)) (h12 _ _))
      (h23 _ _)) (h13 _ _)
  refine ⟨mul_mem (htmpl _ _ _ _ _ _ _ _ _) (htmpl _ _ _ _ _ _ _ _ _), ?_, ?_⟩
  · rw [fig27DisplayedCircuit_eq_controlledGates]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (h23 _ _) (h13 _ _))
      (h13 _ _)) (h23 _ _)) (h23 _ _)) (h13 _ _)
  · rw [fig28DisplayedCircuit_eq_controlledGates]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (h23 _ _) (h13 _ _))
      (h13 _ _)) (h23 _ _)) (h23 _ _)) (h13 _ _)

/-! ### 4. Ququadit vs. Two-Qubit State Space, `SU(2) ⊗ SU(2) < SU(4)` & CNOT Toric Reflections -/

/-- Lexicographic radix-4 equivalence `(a, b) ↦ 2a + b` identifying a two-qubit basis register
`Fin 2 × Fin 2` with the ququadit basis `Fin 4`. -/
def twoQubitEquivFin4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun k ↦ by ext; dsimp; omega

@[simp, grind =] theorem val_twoQubitEquivFin4 (p : Fin 2 × Fin 2) :
    (twoQubitEquivFin4 p).1 = 2 * p.1.1 + p.2.1 := by rfl

@[simp, grind =] theorem twoQubitEquivFin4_symm_apply (k : Fin 4) :
    twoQubitEquivFin4.symm k = (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩) := by rfl

@[simp] theorem twoQubitEquivFin4_zero_zero : twoQubitEquivFin4 (0, 0) = 0 := by decide
@[simp] theorem twoQubitEquivFin4_zero_one : twoQubitEquivFin4 (0, 1) = 1 := by decide
@[simp] theorem twoQubitEquivFin4_one_zero : twoQubitEquivFin4 (1, 0) = 2 := by decide
@[simp] theorem twoQubitEquivFin4_one_one : twoQubitEquivFin4 (1, 1) = 3 := by decide

/-- Unitary Hilbert-space isomorphism identifying the two-qubit state space
`EuclideanSpace ℂ (Fin 2 × Fin 2)` with the radix-4 ququadit Hilbert space
`EuclideanSpace ℂ (Fin 4)` (whose projective state space is `ComplexProjectiveSpace 3`). -/
def twoQubitHilbertIso : EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ twoQubitEquivFin4

@[simp] theorem twoQubitHilbertIso_single (a b : Fin 2) :
    twoQubitHilbertIso (EuclideanSpace.single (a, b) 1) =
      EuclideanSpace.single (twoQubitEquivFin4 (a, b)) 1 := by
  ext k; fin_cases a <;> fin_cases b <;> fin_cases k <;> simp [twoQubitHilbertIso]

private lemma kronecker_mem_specialUnitaryGroup (U V : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Matrix.reindexAlgEquiv ℂ ℂ twoQubitEquivFin4
        (Matrix.kroneckerMap (· * ·) (U : Matrix (Fin 2) (Fin 2) ℂ)
          (V : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
  obtain ⟨hU_unit, hU_det⟩ := Matrix.mem_specialUnitaryGroup_iff.1 U.2
  obtain ⟨hV_unit, hV_det⟩ := Matrix.mem_specialUnitaryGroup_iff.1 V.2
  rw [Matrix.mem_unitaryGroup_iff'] at hU_unit hV_unit
  let A : Matrix (Fin 2) (Fin 2) ℂ := U; let B : Matrix (Fin 2) (Fin 2) ℂ := V
  have hstar_kron : star (Matrix.kroneckerMap (· * ·) A B) =
      Matrix.kroneckerMap (· * ·) (star A) (star B) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.star_apply, Matrix.kroneckerMap_apply]
  have hstar_re : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      star (Matrix.reindexAlgEquiv ℂ ℂ twoQubitEquivFin4 M) =
        Matrix.reindexAlgEquiv ℂ ℂ twoQubitEquivFin4 (star M) := fun M ↦ by
    ext i j; simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.star_apply]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, by rw [Matrix.det_reindexAlgEquiv, Matrix.det_kronecker, hU_det, hV_det]; simp⟩
  rw [hstar_re, ← map_mul, hstar_kron, ← Matrix.mul_kronecker_mul, hU_unit, hV_unit,
    Matrix.one_kronecker_one, map_one]

/-- Kronecker tensor-product group homomorphism `SU(2) × SU(2) →* SU(4)` transporting
`U ⊗ₖ V` across `twoQubitEquivFin4`. -/
def twoQubitKroneckerSUHom :
    Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ →*
      Matrix.specialUnitaryGroup (Fin 4) ℂ where
  toFun p :=
    ⟨Matrix.reindexAlgEquiv ℂ ℂ twoQubitEquivFin4
        (Matrix.kroneckerMap (· * ·) (p.1 : Matrix (Fin 2) (Fin 2) ℂ)
          (p.2 : Matrix (Fin 2) (Fin 2) ℂ)), kronecker_mem_specialUnitaryGroup p.1 p.2⟩
  map_one' := Subtype.ext (by
    change Matrix.reindexAlgEquiv ℂ ℂ twoQubitEquivFin4 (Matrix.kroneckerMap (· * ·) 1 1) = 1
    rw [Matrix.one_kronecker_one, map_one])
  map_mul' p q := Subtype.ext (by
    change Matrix.reindexAlgEquiv ℂ ℂ twoQubitEquivFin4
      (Matrix.kroneckerMap (· * ·)
        ((p.1 : Matrix (Fin 2) (Fin 2) ℂ) * (q.1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((p.2 : Matrix (Fin 2) (Fin 2) ℂ) * (q.2 : Matrix (Fin 2) (Fin 2) ℂ))) = _
    rw [Matrix.mul_kronecker_mul, map_mul]; rfl)

@[simp] theorem coe_twoQubitKroneckerSUHom
    (p : Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (twoQubitKroneckerSUHom p : Matrix (Fin 4) (Fin 4) ℂ) =
      Matrix.reindexAlgEquiv ℂ ℂ twoQubitEquivFin4
        (Matrix.kroneckerMap (· * ·) (p.1 : Matrix (Fin 2) (Fin 2) ℂ)
          (p.2 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

theorem twoQubitKroneckerSUHom_apply
    (U V : Matrix.specialUnitaryGroup (Fin 2) ℂ) (i j : Fin 4) :
    (twoQubitKroneckerSUHom (U, V) : Matrix (Fin 4) (Fin 4) ℂ) i j =
      (U : Matrix (Fin 2) (Fin 2) ℂ) (twoQubitEquivFin4.symm i).1 (twoQubitEquivFin4.symm j).1 *
        (V : Matrix (Fin 2) (Fin 2) ℂ)
          (twoQubitEquivFin4.symm i).2 (twoQubitEquivFin4.symm j).2 := by
  simp [coe_twoQubitKroneckerSUHom, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.kroneckerMap_apply]

/-- The image of `twoQubitKroneckerSUHom` consists precisely of all `SU(2) ⊗ SU(2)` product
gates inside `SU(4)`. -/
theorem mem_range_twoQubitKroneckerSUHom_iff (W : Matrix.specialUnitaryGroup (Fin 4) ℂ) :
    W ∈ twoQubitKroneckerSUHom.range ↔
      ∃ (U V : Matrix.specialUnitaryGroup (Fin 2) ℂ),
        (W : Matrix (Fin 4) (Fin 4) ℂ) =
          Matrix.reindexAlgEquiv ℂ ℂ twoQubitEquivFin4
            (Matrix.kroneckerMap (· * ·) (U : Matrix (Fin 2) (Fin 2) ℂ)
              (V : Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨fun ⟨⟨U, V⟩, h⟩ ↦ ⟨U, V, congrArg Subtype.val h.symm⟩,
   fun ⟨U, V, hW⟩ ↦ ⟨(U, V), Subtype.ext hW.symm⟩⟩

private def threeCycleFin4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Even 3-cycle permutation `(0 1 2)` in `Matrix.specialUnitaryGroup (Fin 4) ℂ` witnessing that
`SU(2) ⊗ SU(2)` is a proper subgroup of `SU(4)`. -/
def threeCycleQuquaditSU : Matrix.specialUnitaryGroup (Fin 4) ℂ :=
  ⟨(permUnitary threeCycleFin4 : Matrix (Fin 4) (Fin 4) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff]; refine ⟨(permUnitary _).2, ?_⟩
    have hinv : threeCycleFin4⁻¹ = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, permUnitary_apply, hinv, Equiv.swap_apply_def, Fin.succAbove]⟩

/-- `SU(2) ⊗ SU(2)` is a proper subgroup of `SU(4)`: `twoQubitKroneckerSUHom.range < ⊤`. -/
theorem twoQubitKroneckerSUHom_range_lt_top : twoQubitKroneckerSUHom.range < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have hmem : threeCycleQuquaditSU ∈ twoQubitKroneckerSUHom.range := htop ▸ Subgroup.mem_top _
  obtain ⟨⟨U, V⟩, hUV⟩ := hmem
  have hentry : ∀ i j : Fin 4,
      (twoQubitKroneckerSUHom (U, V) : Matrix (Fin 4) (Fin 4) ℂ) i j =
        (threeCycleQuquaditSU : Matrix (Fin 4) (Fin 4) ℂ) i j :=
    fun i j ↦ congrArg
      (fun M : Matrix.specialUnitaryGroup (Fin 4) ℂ ↦ (M : Matrix (Fin 4) (Fin 4) ℂ) i j) hUV
  have h10 := hentry 1 0; have h21 := hentry 2 1; have h30 := hentry 3 0
  have hp10 : (threeCycleQuquaditSU : Matrix (Fin 4) (Fin 4) ℂ) 1 0 = 1 := by
    change (permUnitary threeCycleFin4 : Matrix (Fin 4) (Fin 4) ℂ) 1 0 = 1
    rw [permUnitary_apply]; simp [show threeCycleFin4⁻¹ 1 = 0 by decide]
  have hp21 : (threeCycleQuquaditSU : Matrix (Fin 4) (Fin 4) ℂ) 2 1 = 1 := by
    change (permUnitary threeCycleFin4 : Matrix (Fin 4) (Fin 4) ℂ) 2 1 = 1
    rw [permUnitary_apply]; simp [show threeCycleFin4⁻¹ 2 = 1 by decide]
  have hp30 : (threeCycleQuquaditSU : Matrix (Fin 4) (Fin 4) ℂ) 3 0 = 0 := by
    change (permUnitary threeCycleFin4 : Matrix (Fin 4) (Fin 4) ℂ) 3 0 = 0
    rw [permUnitary_apply]; simp [show threeCycleFin4⁻¹ 3 = 3 by decide]
  rw [twoQubitKroneckerSUHom_apply, hp10] at h10
  rw [twoQubitKroneckerSUHom_apply, hp21] at h21
  rw [twoQubitKroneckerSUHom_apply, hp30] at h30
  simp only [twoQubitEquivFin4_symm_apply] at h10 h21 h30
  exact mul_ne_zero (left_ne_zero_of_mul (h21.symm ▸ one_ne_zero))
    (right_ne_zero_of_mul (h10.symm ▸ one_ne_zero)) h30

/-- Two-qubit `CNOT` permutation `(a, b) ↦ (a, a + b)` on `Fin 2 × Fin 2`. -/
def twoQubitCnotPerm : Equiv.Perm (Fin 2 × Fin 2) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.1 + p.2)
  left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
  right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl

@[simp, grind =] theorem twoQubitCnotPerm_apply (a b : Fin 2) :
    twoQubitCnotPerm (a, b) = (a, a + b) := by rfl

/-- Transported across `twoQubitEquivFin4`, the two-qubit `CNOT` permutation equals the radix-4
transposition `Equiv.swap 2 3`. -/
theorem permCongr_twoQubitCnotPerm :
    Equiv.permCongr twoQubitEquivFin4 twoQubitCnotPerm = Equiv.swap (2 : Fin 4) 3 := by
  ext k; fin_cases k <;> decide

/-- The radix-4 `CNOT` unitary `permUnitary (Equiv.swap 2 3)` is not of local Kronecker product
form `A ⊗ₖ B` for any `2 × 2` complex matrices `A, B`. -/
theorem permUnitary_swap_two_three_not_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (permUnitary (Equiv.swap (2 : Fin 4) 3) : Matrix (Fin 4) (Fin 4) ℂ) ≠
      Matrix.reindexAlgEquiv ℂ ℂ twoQubitEquivFin4 (Matrix.kroneckerMap (· * ·) A B) := by
  intro h
  have hentry : ∀ i j : Fin 4,
      (permUnitary (Equiv.swap (2 : Fin 4) 3) : Matrix (Fin 4) (Fin 4) ℂ) i j =
        A (twoQubitEquivFin4.symm i).1 (twoQubitEquivFin4.symm j).1 *
          B (twoQubitEquivFin4.symm i).2 (twoQubitEquivFin4.symm j).2 := fun i j ↦ by
    simpa [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.kroneckerMap_apply] using
      congrFun (congrFun h i) j
  have h00 := hentry 0 0; have h32 := hentry 3 2; have h10 := hentry 1 0
  rw [permUnitary_apply, show (Equiv.swap (2 : Fin 4) 3)⁻¹ 0 = 0 by decide] at h00
  rw [permUnitary_apply, show (Equiv.swap (2 : Fin 4) 3)⁻¹ 3 = 2 by decide] at h32
  rw [permUnitary_apply, show (Equiv.swap (2 : Fin 4) 3)⁻¹ 1 = 1 by decide] at h10
  simp only [twoQubitEquivFin4_symm_apply, Fin.reduceEq, ↓reduceIte] at h00 h32 h10
  exact mul_ne_zero (left_ne_zero_of_mul (h00 ▸ one_ne_zero))
    (right_ne_zero_of_mul (h32 ▸ one_ne_zero)) h10.symm

/-- Action of any permutation unitary `permUnitary σ` on Born probabilities in `ℂPⁿ`. -/
@[simp] theorem bornProb_permUnitary_smul {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (p : ComplexProjectiveSpace n) (k : Fin (n + 1)) :
    bornProb (permUnitary σ • p) k = bornProb p (σ⁻¹ k) := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v =>
    rw [ComplexProjectiveSpace.smul_mk, bornProb_mk, bornProb_mk,
      LinearIsometryEquiv.coe_smul_unitSphere, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (permUnitary_mulVec_apply σ v.1 k)

/-- Two-qubit `CNOT` (`permUnitary (Equiv.swap 2 3)`) permutes the Born measurement probabilities
on `ℂP³` via the transposition `(23)`. -/
theorem bornProb_permUnitary_swap_two_three (p : ComplexProjectiveSpace 3) (k : Fin 4) :
    bornProb (permUnitary (Equiv.swap (2 : Fin 4) 3) • p) k =
      bornProb p (Equiv.swap (2 : Fin 4) 3 k) := by
  rw [bornProb_permUnitary_smul, Equiv.swap_inv]

private def cnotSimplexMap (w : Convexity.StdSimplex ℝ (Fin 4)) :
    Convexity.StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm (fun k ↦ w.weights (Equiv.swap (2 : Fin 4) 3 k))
  nonneg k := by simp [w.weights_nonneg]
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change (∑ k : Fin 4, w.weights (Equiv.swap (2 : Fin 4) 3 k)) = 1
    exact (Equiv.sum_comp (Equiv.swap (2 : Fin 4) 3) (fun k ↦ w.weights k)).trans
      ((Finsupp.sum_fintype _ _ (fun _ ↦ rfl)).symm.trans w.total)

private lemma cnotSimplexMap_involutive (w : Convexity.StdSimplex ℝ (Fin 4)) :
    cnotSimplexMap (cnotSimplexMap w) = w := by
  apply Convexity.StdSimplex.ext; ext k; simp [cnotSimplexMap]

private lemma continuous_cnotSimplexMap : Continuous cnotSimplexMap := by
  have hemb := Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)
  refine hemb.continuous_iff.2 (continuous_pi fun k ↦ ?_)
  exact ((continuous_apply (Equiv.swap (2 : Fin 4) 3 k)).comp hemb.continuous).congr fun _ ↦ rfl

/-- Involutive convex-coordinate reflection on the tetrahedron `StdSimplex ℝ (Fin 4)` induced by
the two-qubit `CNOT` transposition `(23)`. -/
def cnotSimplexReflection :
    Convexity.StdSimplex ℝ (Fin 4) ≃ₜ Convexity.StdSimplex ℝ (Fin 4) where
  toFun := cnotSimplexMap
  invFun := cnotSimplexMap
  left_inv := cnotSimplexMap_involutive
  right_inv := cnotSimplexMap_involutive
  continuous_toFun := continuous_cnotSimplexMap
  continuous_invFun := continuous_cnotSimplexMap

@[simp, grind =] theorem cnotSimplexReflection_weights (w : Convexity.StdSimplex ℝ (Fin 4))
    (k : Fin 4) :
    (cnotSimplexReflection w).weights k = w.weights (Equiv.swap (2 : Fin 4) 3 k) := by rfl

/-- `bornProbSimplex` intertwines the projective `ℂP³` action of `permUnitary (Equiv.swap 2 3)`
with `cnotSimplexReflection` on `StdSimplex ℝ (Fin 4)`. -/
@[simp] theorem bornProbSimplex_permUnitary_swap_two_three (p : ComplexProjectiveSpace 3) :
    bornProbSimplex (permUnitary (Equiv.swap (2 : Fin 4) 3) • p) =
      cnotSimplexReflection (bornProbSimplex p) := by
  apply Convexity.StdSimplex.ext; ext k
  rw [bornProbSimplex_weights, cnotSimplexReflection_weights, bornProbSimplex_weights,
    bornProb_permUnitary_swap_two_three]

/-- `cnotSimplexReflection` is an involution fixing precisely the bisecting plane
`{w | w.weights 2 = w.weights 3}` of the convex tetrahedron `StdSimplex ℝ (Fin 4)`. -/
theorem cnotSimplexReflection_fixedPoints :
    (∀ w : Convexity.StdSimplex ℝ (Fin 4),
      cnotSimplexReflection (cnotSimplexReflection w) = w) ∧
    cnotSimplexReflection ≠ Homeomorph.refl (Convexity.StdSimplex ℝ (Fin 4)) ∧
    {w : Convexity.StdSimplex ℝ (Fin 4) | cnotSimplexReflection w = w} =
      {w | w.weights 2 = w.weights 3} := by
  refine ⟨cnotSimplexMap_involutive, fun h ↦ ?_, ?_⟩
  · have hpt := congrArg (fun f : Convexity.StdSimplex ℝ (Fin 4) ≃ₜ _ ↦
      (f (bornProbSimplex (basisState 3 2))).weights 2) h
    simp at hpt
  · ext w; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hw ↦ ?_, fun hw23 ↦ ?_⟩
    · simpa using (congrArg (fun s : Convexity.StdSimplex ℝ (Fin 4) ↦ s.weights 2) hw).symm
    · apply Convexity.StdSimplex.ext; ext k
      rw [cnotSimplexReflection_weights]; fin_cases k <;> simp [Equiv.swap_apply_def, hw23]

/-- Explicit `3 × 3` integer matrix of `permTorusGL 3 (Equiv.swap 2 3)`, fixing coordinate `0` and
interchanging coordinates `1` and `2`. -/
theorem coe_permTorusGL_swap_two_three :
    (permTorusGL 3 (Equiv.swap (2 : Fin 4) 3) : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] := by
  ext j k; rw [coe_permTorusGL, permTorusIntMatrix_apply]; fin_cases j <;> fin_cases k <;> decide

/-- The periodic `GL(3, ℤ)` matrix of `CNOT = (23)` has order `2`: `(permTorusGL 3 (23))² = 1`. -/
@[simp] theorem permTorusGL_swap_two_three_sq :
    permTorusGL 3 (Equiv.swap (2 : Fin 4) 3) ^ 2 = 1 := by
  rw [sq, ← map_mul, Equiv.swap_mul_self, map_one]

/-- The periodic `GL(3, ℤ)` matrix of `CNOT = (23)` is non-trivial (`≠ 1`). -/
theorem permTorusGL_swap_two_three_ne_one : permTorusGL 3 (Equiv.swap (2 : Fin 4) 3) ≠ 1 := by
  intro h
  have h11 := congrArg (fun A : GL (Fin 3) ℤ ↦ (A : Matrix (Fin 3) (Fin 3) ℤ) 1 1) h
  rw [coe_permTorusGL_swap_two_three] at h11; simp at h11

/-- The periodic `GL(3, ℤ)` matrix of `CNOT = (23)` has determinant `-1` (orientation-reversing
reflection on `Torus 3`). -/
theorem det_permTorusGL_swap_two_three :
    Matrix.GeneralLinearGroup.det (permTorusGL 3 (Equiv.swap (2 : Fin 4) 3)) = -1 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_permTorusGL_swap_two_three, Matrix.det_fin_three]
  norm_num

/-- Topological group automorphism of the periodic 3-torus `Torus 3` induced by `CNOT = (23)`,
fixing `q 0` and interchanging `q 1` and `q 2`. -/
def cnotTorusReflection : Torus 3 ≃ₜ* Torus 3 where
  toFun q j := q (Equiv.swap (1 : Fin 3) 2 j)
  invFun q j := q (Equiv.swap (1 : Fin 3) 2 j)
  left_inv q := torus_ext fun j ↦ by simp
  right_inv q := torus_ext fun j ↦ by simp
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_apply (Equiv.swap (1 : Fin 3) 2 j)
  continuous_invFun := continuous_pi fun j ↦ continuous_apply (Equiv.swap (1 : Fin 3) 2 j)

@[simp, grind =] theorem cnotTorusReflection_apply (q : Torus 3) (j : Fin 3) :
    cnotTorusReflection q j = q (Equiv.swap (1 : Fin 3) 2 j) := by rfl

/-- `cnotTorusReflection` realizes the monomial action of `permTorusGL 3 (Equiv.swap 2 3)` on
`Torus 3` and fixes the diagonal subtorus `{q | q 1 = q 2}`. -/
theorem cnotTorusReflection_eq_permTorusGL_and_fixedPoints :
    (∀ (q : Torus 3) (j : Fin 3),
      (∏ k : Fin 3,
        q k ^ ((permTorusGL 3 (Equiv.swap (2 : Fin 4) 3) : Matrix (Fin 3) (Fin 3) ℤ) j k)) =
        cnotTorusReflection q j) ∧
    {q : Torus 3 | cnotTorusReflection q = q} = {q : Torus 3 | q 1 = q 2} := by
  refine ⟨fun q j ↦ ?_, ?_⟩
  · rw [coe_permTorusGL_swap_two_three, Fin.prod_univ_three]
    fin_cases j <;> simp [Equiv.swap_apply_def]
  · ext q; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hq ↦ (congrArg (fun t : Torus 3 ↦ t 1) hq).symm, fun hq12 ↦ torus_ext fun j ↦ ?_⟩
    fin_cases j <;> simp [Equiv.swap_apply_def, hq12]

/-- Simultaneous convex and periodic reflection formula for `CNOT = (23)` on normalized polar-toric
states in `ℂP³`: `permUnitary (Equiv.swap 2 3)` maps `polarToricPoint x q` to
`polarToricPoint (x ∘ Equiv.swap 2 3) (cnotTorusReflection q)`. -/
theorem permUnitary_swap_two_three_smul_polarToricPoint {x : Fin 4 → ℝ}
    (hx : ∑ i : Fin 4, x i ^ 2 = 1) (q : Torus 3) :
    permUnitary (Equiv.swap (2 : Fin 4) 3) • polarToricPoint x q =
      polarToricPoint (x ∘ Equiv.swap (2 : Fin 4) 3) (cnotTorusReflection q) := by
  have hx' : ∑ i : Fin 4, (x ∘ Equiv.swap (2 : Fin 4) 3) i ^ 2 = 1 :=
    (Equiv.sum_comp (Equiv.swap (2 : Fin 4) 3) (fun i ↦ x i ^ 2)).trans hx
  rw [polarToricPoint_eq_mk hx q, polarToricPoint_eq_mk hx' (cnotTorusReflection q),
    ComplexProjectiveSpace.smul_mk]
  refine congrArg (ComplexProjectiveSpace.mk 3) (Subtype.ext (PiLp.ext fun i ↦ ?_))
  rw [LinearIsometryEquiv.coe_smul_unitSphere, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  change ((permUnitary (Equiv.swap (2 : Fin 4) 3) : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ
      (polarToricVec x q).ofLp) i =
    polarToricVec (x ∘ Equiv.swap (2 : Fin 4) 3) (cnotTorusReflection q) i
  rw [permUnitary_mulVec_apply, Equiv.swap_inv]
  change polarToricVec x q (Equiv.swap (2 : Fin 4) 3 i) =
    polarToricVec (x ∘ Equiv.swap (2 : Fin 4) 3) (cnotTorusReflection q) i
  have hsucc : ∀ j : Fin 3, Equiv.swap (2 : Fin 4) 3 j.succ = (Equiv.swap (1 : Fin 3) 2 j).succ :=
    by decide
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide, polarToricVec_zero, polarToricVec_zero]; rfl
  · rw [hsucc j, polarToricVec_succ, polarToricVec_succ, cnotTorusReflection_apply,
      Function.comp_apply, hsucc j]

end Papers.arxiv_2510_01455
