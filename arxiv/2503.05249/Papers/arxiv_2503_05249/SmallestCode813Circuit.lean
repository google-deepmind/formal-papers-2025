module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v1),
   https://arxiv.org/abs/2503.05249v1, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05249.SmallestCode813States

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Figure 1 Encoding Circuit for `[[8, 1, 3]]` (`fig:enc[[8,1,3]]`)

Formalization of the Figure 1 encoding circuit for the `[[8, 1, 3]]` dual extended Hamming code
(`arXiv:2503.05249v1`, Section III.A, lines 334-346):
1. Single-qubit gate operator `singleQubitGate` and explicit `S`, `H`, `T†` matrices `matS`,
   `matH`, `matTDag`, and `shtDagMat`.
2. Initial 8-qubit state `initCircuit813` and Fig. 1 gate sequence `encodingCircuit813`.
3. Exact correctness theorem `encodingCircuit813_eq_encodedLogicalState`.

## Source correspondence

- `arxiv.tex`, Section III.A, Figure 1 (`fig:enc[[8,1,3]]`,
  lines 334-346) (formalized for `arXiv:2503.05249v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Figure 1 Gates and State Evolution -/

section EncodingCircuit813

/-- Single-qubit linear gate `U` acting on wire `q : Fin n` of `QubitSpace n` in the
`{|0⟩ = false, |1⟩ = true}` basis. -/
@[nolint defsWithUnderscore]
def singleQubitGate {n : ℕ} (q : Fin n) (U : Matrix Bool Bool ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    U (x q) false * ψ.ofLp (Function.update x q false) +
      U (x q) true * ψ.ofLp (Function.update x q true)
  map_add' ψ φ := by ext x; simp; ring
  map_smul' c ψ := by ext x; simp; ring

@[simp]
theorem singleQubitGate_apply {n : ℕ} (q : Fin n) (U : Matrix Bool Bool ℂ)
    (ψ : QubitSpace n) (x : Fin n → Bool) :
    (singleQubitGate q U ψ).ofLp x =
      U (x q) false * ψ.ofLp (Function.update x q false) +
        U (x q) true * ψ.ofLp (Function.update x q true) := by rfl

/-- Phase gate `S = diag(1, i)`. -/
@[nolint defsWithUnderscore]
def matS : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => (1 : ℂ)
    | true, true   => Complex.I
    | _, _         => (0 : ℂ)

/-- Hadamard gate `H = (√2)⁻¹ [[1, 1], [1, -1]]`. -/
@[nolint defsWithUnderscore]
noncomputable def matH : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun a b : Bool ↦ if a && b then (-1 : ℂ) else (1 : ℂ)

/-- Adjoint `T`-gate `T† = diag(1, exp(-i π / 4))`. -/
@[nolint defsWithUnderscore]
noncomputable def matTDag : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => (1 : ℂ)
    | true, true   => Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
    | _, _         => (0 : ℂ)

/-- Composite Fig. 1 rotation gate `S H T†`. -/
@[nolint defsWithUnderscore]
noncomputable def shtDagMat : Matrix Bool Bool ℂ := matS * matH * matTDag

theorem matS_def : matS = Matrix.of fun a b ↦ match a, b with
    | false, false => (1 : ℂ) | true, true => Complex.I | _, _ => (0 : ℂ) := by rfl

theorem matH_def : matH =
    ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun a b : Bool ↦ if a && b then (-1 : ℂ) else (1 : ℂ) :=
  by rfl

theorem matTDag_def : matTDag = Matrix.of fun a b ↦ match a, b with
    | false, false => (1 : ℂ)
    | true, true   => Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
    | _, _         => (0 : ℂ) := by rfl

theorem shtDagMat_def : shtDagMat = matS * matH * matTDag := by rfl

private lemma exp_neg_I_pi_div_four_sq :
    Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) ^ 2 = -Complex.I := by
  rw [← Complex.exp_nat_mul]
  have harg : ((2 : ℕ) : ℂ) * (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
      -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, ← neg_mul, ← Complex.cos_sub_sin_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_neg_I_pi_div_four_pow_four :
    Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, exp_neg_I_pi_div_four_sq]
  ring_nf; simp [Complex.I_sq]

private lemma shtDagMat_eq_yKetAmp (a b : Bool) :
    shtDagMat a b =
      (if b then Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) * yKetAmp b a := by
  rw [shtDagMat_def, Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.mul_apply, Fintype.sum_bool, matS_def, matH_def, matTDag_def,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, yKetAmp_def]
  cases a <;> cases b <;> simp <;> ring

/-- Initial 8-qubit input state of Fig. 1 (`fig:enc[[8,1,3]]`):
`|+⟩ ⊗ S X (α|0⟩ + β|1⟩) ⊗ |0⟩^{⊗ 2} ⊗ |1⟩^{⊗ 4}`. -/
@[nolint defsWithUnderscore]
noncomputable def initCircuit813 (α β : ℂ) : QubitSpace 8 :=
  WithLp.toLp 2 fun x : Fin 8 → Bool ↦
    if !x 2 && !x 3 && x 4 && x 5 && x 6 && x 7 then
      ((Real.sqrt 2 : ℂ)⁻¹) * (if x 1 then Complex.I * α else β)
    else 0

@[simp]
theorem initCircuit813_apply (α β : ℂ) (x : Fin 8 → Bool) :
    (initCircuit813 α β).ofLp x =
      if !x 2 && !x 3 && x 4 && x 5 && x 6 && x 7 then
        ((Real.sqrt 2 : ℂ)⁻¹) * (if x 1 then Complex.I * α else β)
      else 0 := by rfl

/-- Full Figure 1 encoding circuit `fig:enc[[8,1,3]]` mapped onto `QubitSpace 8`. -/
@[nolint defsWithUnderscore]
noncomputable def encodingCircuit813 (α β : ℂ) : QubitSpace 8 :=
  let ψ0 := initCircuit813 α β
  let ψ1 := cnotOp 0 3 ψ0
  let ψ2 := cnotOp 1 2 ψ1
  let ψ3 := cnotOp 0 2 (cnotOp 0 1 ψ2)
  let ψ4 := singleQubitGate 3 shtDagMat (singleQubitGate 2 shtDagMat
    (singleQubitGate 1 shtDagMat (singleQubitGate 0 shtDagMat ψ3)))
  cnotOp 3 7 (cnotOp 2 6 (cnotOp 1 5 (cnotOp 0 4 ψ4)))

theorem encodingCircuit813_def (α β : ℂ) :
    encodingCircuit813 α β =
      cnotOp 3 7 (cnotOp 2 6 (cnotOp 1 5 (cnotOp 0 4
        (singleQubitGate 3 shtDagMat (singleQubitGate 2 shtDagMat
          (singleQubitGate 1 shtDagMat (singleQubitGate 0 shtDagMat
            (cnotOp 0 2 (cnotOp 0 1 (cnotOp 1 2 (cnotOp 0 3 (initCircuit813 α β)))))))))))) := by
  rfl

private lemma cnotOp_apply_eval {n : ℕ} (ctrl tgt : Fin n) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (cnotOp ctrl tgt ψ).ofLp x =
      ψ.ofLp fun i ↦ if i = tgt then xor (x ctrl) (x i) else x i := by
  rw [cnotOp_apply]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  by_cases hi : i = tgt
  · subst hi; cases hc : x ctrl <;> simp
  · cases hc : x ctrl <;> simp [hi, bitFlip_ne _ hi]

private lemma forall_fin4_iff (P : Fin 4 → Prop) :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma vec4_eq_cons_iff (f : Fin 4 → Bool) (a b c d : Bool) :
    f = ![a, b, c, d] ↔ f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
  rw [funext_iff, forall_fin4_iff]
  rfl

private lemma cnot_stage1_eq (α β : ℂ) :
    cnotOp 0 2 (cnotOp 0 1 (cnotOp 1 2 (cnotOp 0 3 (initCircuit813 α β)))) =
      concatAncilla (WithLp.toLp 2 fun x : Fin 4 → Bool ↦
        if x = ![false, false, false, false] ∨ x = ![true, true, true, true] then
          ((Real.sqrt 2 : ℂ)⁻¹) * β
        else if x = ![false, true, true, false] ∨ x = ![true, false, false, true] then
          ((Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * α)
        else 0) := by
  ext x
  rw [cnotOp_apply_eval, cnotOp_apply_eval, cnotOp_apply_eval, cnotOp_apply_eval,
    initCircuit813_apply, concatAncilla_apply]
  dsimp only
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
    show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
    show (7 : Fin 8).1 = 7 from rfl, Nat.reduceEqDiff, ↓reduceIte]
  have hcondR : (∀ q : Fin 4, x (Fin.natAdd 4 q) = true) ↔
      x 4 = true ∧ x 5 = true ∧ x 6 = true ∧ x 7 = true := by
    rw [forall_fin4_iff]; rfl
  simp only [hcondR, vec4_eq_cons_iff]
  change (if _ then _ else 0) = if x 4 = true ∧ x 5 = true ∧ x 6 = true ∧ x 7 = true then
      if (x 0 = false ∧ x 1 = false ∧ x 2 = false ∧ x 3 = false) ∨
          (x 0 = true ∧ x 1 = true ∧ x 2 = true ∧ x 3 = true) then
        ((Real.sqrt 2 : ℂ)⁻¹) * β
      else if (x 0 = false ∧ x 1 = true ∧ x 2 = true ∧ x 3 = false) ∨
          (x 0 = true ∧ x 1 = false ∧ x 2 = false ∧ x 3 = true) then
        ((Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * α)
      else 0
    else 0
  cases hx4 : x 4 <;> cases hx5 : x 5 <;> cases hx6 : x 6 <;> cases hx7 : x 7
  all_goals simp only [Bool.false_eq_true, and_false, false_and, ↓reduceIte, and_self,
    Bool.and_false, Bool.and_true]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> cases hx3 : x 3 <;> simp

private lemma singleQubitGate_concatAncilla (q : Fin 4) (U : Matrix Bool Bool ℂ)
    (ψ : QubitSpace 4) :
    singleQubitGate (Fin.castAdd 4 q) U (concatAncilla ψ) =
      concatAncilla (singleQubitGate q U ψ) := by
  ext x
  simp only [singleQubitGate_apply, concatAncilla_apply]
  have hupR : ∀ (b : Bool) (r : Fin 4),
      Function.update x (Fin.castAdd 4 q) b (Fin.natAdd 4 r) = x (Fin.natAdd 4 r) := by
    intro b r
    have hqlt : q.1 < 4 := q.2
    have hne : Fin.natAdd 4 r ≠ Fin.castAdd 4 q :=
      Fin.ext_iff.not.mpr (by rw [Fin.val_natAdd, Fin.val_castAdd]; omega)
    exact Function.update_of_ne hne b x
  have hupL : ∀ (b : Bool),
      (fun r : Fin 4 ↦ Function.update x (Fin.castAdd 4 q) b (Fin.castAdd 4 r)) =
        Function.update (fun r : Fin 4 ↦ x (Fin.castAdd 4 r)) q b := by
    intro b; ext r
    by_cases hr : r = q
    · subst hr; simp
    · have hne : Fin.castAdd 4 r ≠ Fin.castAdd 4 q := Fin.ext_iff.not.mpr (by
        rw [Fin.val_castAdd, Fin.val_castAdd]
        exact fun h ↦ hr (Fin.ext h))
      simp [Function.update_of_ne hr, Function.update_of_ne hne]
  change U (x (Fin.castAdd 4 q)) false *
      (if ∀ r : Fin 4, Function.update x (Fin.castAdd 4 q) false (Fin.natAdd 4 r) = true then
        ψ.ofLp (fun r ↦ Function.update x (Fin.castAdd 4 q) false (Fin.castAdd 4 r))
      else 0) +
      U (x (Fin.castAdd 4 q)) true *
      (if ∀ r : Fin 4, Function.update x (Fin.castAdd 4 q) true (Fin.natAdd 4 r) = true then
        ψ.ofLp (fun r ↦ Function.update x (Fin.castAdd 4 q) true (Fin.castAdd 4 r))
      else 0) =
    if ∀ r : Fin 4, x (Fin.natAdd 4 r) = true then
      U (x (Fin.castAdd 4 q)) false *
          ψ.ofLp (Function.update (fun r ↦ x (Fin.castAdd 4 r)) q false) +
        U (x (Fin.castAdd 4 q)) true *
          ψ.ofLp (Function.update (fun r ↦ x (Fin.castAdd 4 r)) q true)
    else 0
  simp_rw [hupR, hupL]
  by_cases hxR : ∀ r : Fin 4, x (Fin.natAdd 4 r) = true
  · simp only [eq_true hxR, ↓reduceIte]
  · simp only [eq_false hxR, ↓reduceIte, mul_zero, add_zero]

private lemma singleQubitGate_ket (q : Fin 4) (U : Matrix Bool Bool ℂ) (b : Fin 4 → Bool) :
    singleQubitGate q U (ket b) =
      WithLp.toLp 2 fun x : Fin 4 → Bool ↦
        if ∀ j : Fin 4, j ≠ q → x j = b j then U (x q) (b q) else 0 := by
  ext x
  simp only [singleQubitGate_apply, ket_apply]
  by_cases hother : ∀ j : Fin 4, j ≠ q → x j = b j
  · simp only [eq_true hother, ↓reduceIte]
    have hfalse : Function.update x q false = b ↔ b q = false := by
      constructor
      · intro h; simpa using congrFun h q
      · intro h; ext j; by_cases hj : j = q <;> simp [hj, h, hother]
    have htrue : Function.update x q true = b ↔ b q = true := by
      constructor
      · intro h; simpa using congrFun h q
      · intro h; ext j; by_cases hj : j = q <;> simp [hj, h, hother]
    cases hbq : b q <;> simp [hfalse, htrue, hbq]
  · simp only [eq_false hother, ↓reduceIte]
    obtain ⟨j, hjq, hjne⟩ := by simpa [Classical.not_forall] using hother
    have hne : ∀ c : Bool, Function.update x q c ≠ b := fun c h ↦
      hjne (by simpa [Function.update_of_ne hjq] using congrFun h j)
    simp [hne false, hne true]

private noncomputable def shtDag4 : QubitSpace 4 →ₗ[ℂ] QubitSpace 4 :=
  (singleQubitGate 3 shtDagMat).comp
    ((singleQubitGate 2 shtDagMat).comp
      ((singleQubitGate 1 shtDagMat).comp (singleQubitGate 0 shtDagMat)))

private lemma shtDag4_ket (b : Fin 4 → Bool) :
    shtDag4 (ket b) =
      (∏ q : Fin 4, if b q then Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) •
        yProdState b := by
  have h1 : ∀ (x : Fin 4 → Bool) (f0 : Bool → ℂ),
      (singleQubitGate 3 shtDagMat (singleQubitGate 2 shtDagMat
        (singleQubitGate 1 shtDagMat (WithLp.toLp 2 fun y : Fin 4 → Bool ↦
          f0 (y 0) * (if y 1 = b 1 ∧ y 2 = b 2 ∧ y 3 = b 3 then 1 else 0))))).ofLp x =
        f0 (x 0) * shtDagMat (x 1) (b 1) * shtDagMat (x 2) (b 2) * shtDagMat (x 3) (b 3) := by
    intro x f0
    simp only [singleQubitGate_apply, Function.update_apply]
    cases b 3 <;> cases b 2 <;> cases b 1 <;> simp <;> ring
  ext x
  change (singleQubitGate 3 shtDagMat (singleQubitGate 2 shtDagMat
    (singleQubitGate 1 shtDagMat (singleQubitGate 0 shtDagMat (ket b))))).ofLp x = _
  rw [PiLp.smul_apply, smul_eq_mul, yProdState_apply, singleQubitGate_ket 0]
  have hsplit : (WithLp.toLp 2 fun x : Fin 4 → Bool ↦
      if ∀ j : Fin 4, j ≠ 0 → x j = b j then shtDagMat (x 0) (b 0) else 0) =
      WithLp.toLp 2 fun y : Fin 4 → Bool ↦
        shtDagMat (y 0) (b 0) * (if y 1 = b 1 ∧ y 2 = b 2 ∧ y 3 = b 3 then 1 else 0) := by
    ext y
    have heqv : (∀ j : Fin 4, j ≠ 0 → y j = b j) ↔ y 1 = b 1 ∧ y 2 = b 2 ∧ y 3 = b 3 := by
      constructor
      · intro h; exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
      · rintro ⟨h1', h2', h3'⟩ j hj; fin_cases j <;> simp_all
    dsimp only
    by_cases hy : y 1 = b 1 ∧ y 2 = b 2 ∧ y 3 = b 3
    · simp only [eq_true (heqv.mpr hy), eq_true hy, ↓reduceIte, mul_one]
    · simp only [eq_false (mt heqv.mp hy), eq_false hy, ↓reduceIte, mul_zero]
  rw [hsplit, h1 x (fun t ↦ shtDagMat t (b 0)), Fin.prod_univ_four, Fin.prod_univ_four,
    shtDagMat_eq_yKetAmp, shtDagMat_eq_yKetAmp, shtDagMat_eq_yKetAmp, shtDagMat_eq_yKetAmp]
  ring

private lemma concatLift_eq_cnot_stage2 (ψ : QubitSpace 4) :
    cnotOp 3 7 (cnotOp 2 6 (cnotOp 1 5 (cnotOp 0 4 (concatAncilla ψ)))) = concatLift ψ := by
  ext x
  simp only [cnotOp_apply, concatAncilla_apply, concatLift_apply]
  let y : Fin 8 → Bool :=
    let x1 := if x 3 = true then bitFlip 7 x else x
    let x2 := if x1 2 = true then bitFlip 6 x1 else x1
    let x3 := if x2 1 = true then bitFlip 5 x2 else x2
    if x3 0 = true then bitFlip 4 x3 else x3
  have hyL : ∀ q : Fin 4, y (Fin.castAdd 4 q) = x (Fin.castAdd 4 q) := fun q ↦ by
    dsimp only [y]
    fin_cases q <;> split_ifs <;> simp [bitFlip_apply, Fin.ext_iff]
  have hyR : ∀ q : Fin 4,
      y (Fin.natAdd 4 q) = xor (x (Fin.castAdd 4 q)) (x (Fin.natAdd 4 q)) := fun q ↦ by
    fin_cases q <;> dsimp only [y] <;>
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp [bitFlip_apply, h0, h1, h2, h3]
  have hy_eq : (fun q : Fin 4 ↦ y (Fin.castAdd 4 q)) = (fun q : Fin 4 ↦ x (Fin.castAdd 4 q)) :=
    funext hyL
  have hcond : (∀ q : Fin 4, y (Fin.natAdd 4 q) = true) ↔
      (∀ q : Fin 4, x (Fin.natAdd 4 q) = !(x (Fin.castAdd 4 q))) := by
    refine forall_congr' fun q ↦ ?_
    rw [hyR q]
    generalize x (Fin.castAdd 4 q) = a; generalize x (Fin.natAdd 4 q) = b; revert a b; decide
  change (if ∀ q : Fin 4, y (Fin.natAdd 4 q) = true then ψ.ofLp (fun q ↦ y (Fin.castAdd 4 q))
      else 0) = _
  rw [hy_eq]
  by_cases hc : ∀ q : Fin 4, x (Fin.natAdd 4 q) = !(x (Fin.castAdd 4 q))
  · simp only [hcond.mpr hc, hc]
  · simp only [mt hcond.mp hc, hc]

/-- **Figure 1 Circuit Correctness (`fig:enc[[8,1,3]]`)**: for every `α β : ℂ`, the circuit
`encodingCircuit813 α β` prepares the exact encoded codeword `encodedLogicalState α β`. -/
theorem encodingCircuit813_eq_encodedLogicalState (α β : ℂ) :
    encodingCircuit813 α β = encodedLogicalState α β := by
  rw [encodingCircuit813_def, cnot_stage1_eq,
    show (0 : Fin 8) = Fin.castAdd 4 0 from rfl,
    show (1 : Fin 8) = Fin.castAdd 4 1 from rfl,
    show (2 : Fin 8) = Fin.castAdd 4 2 from rfl,
    show (3 : Fin 8) = Fin.castAdd 4 3 from rfl,
    singleQubitGate_concatAncilla, singleQubitGate_concatAncilla,
    singleQubitGate_concatAncilla, singleQubitGate_concatAncilla]
  rw [show Fin.castAdd 4 (0 : Fin 4) = 0 from rfl,
    show Fin.castAdd 4 (1 : Fin 4) = 1 from rfl,
    show Fin.castAdd 4 (2 : Fin 4) = 2 from rfl,
    show Fin.castAdd 4 (3 : Fin 4) = 3 from rfl,
    concatLift_eq_cnot_stage2, encodedLogicalState_def]
  congr 1
  let v : QubitSpace 4 := WithLp.toLp 2 fun x : Fin 4 → Bool ↦
    if x = ![false, false, false, false] ∨ x = ![true, true, true, true] then
      ((Real.sqrt 2 : ℂ)⁻¹) * β
    else if x = ![false, true, true, false] ∨ x = ![true, false, false, true] then
      ((Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * α)
    else 0
  have hv_ket :
      v = (((Real.sqrt 2 : ℂ)⁻¹) * β) •
          (ket ![false, false, false, false] + ket ![true, true, true, true]) +
        (((Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * α)) •
          (ket ![false, true, true, false] + ket ![true, false, false, true]) := by
    ext x
    simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    have hx : x = ![x 0, x 1, x 2, x 3] := by ext q; fin_cases q <;> rfl
    rw [hx]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> norm_num
  have hSHT : shtDag4 v = outerState α β := by
    rw [hv_ket, map_add, map_smul, map_smul, map_add, map_add,
      shtDag4_ket, shtDag4_ket, shtDag4_ket, shtDag4_ket]
    have hp0 : (∏ q : Fin 4, if ![false, false, false, false] q then
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) = 1 := by
      rw [Fin.prod_univ_four]; simp
    have hp1 : (∏ q : Fin 4, if ![true, true, true, true] q then
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) = -1 := by
      rw [Fin.prod_univ_four]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
        ↓reduceIte, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul, Matrix.cons_val_one,
        Matrix.cons_val]
      calc Complex.exp (-(Complex.I * (↑Real.pi / 4))) *
            Complex.exp (-(Complex.I * (↑Real.pi / 4))) *
            Complex.exp (-(Complex.I * (↑Real.pi / 4))) *
            Complex.exp (-(Complex.I * (↑Real.pi / 4)))
          = Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) ^ 4 := by
            push_cast; ring
        _ = -1 := exp_neg_I_pi_div_four_pow_four
    have hp2 : (∏ q : Fin 4, if ![false, true, true, false] q then
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) = -Complex.I := by
      rw [Fin.prod_univ_four]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
        Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_one, Complex.ofReal_div,
        Complex.ofReal_ofNat, neg_mul, one_mul, Matrix.cons_val, mul_one]
      rw [← sq]
      simpa using exp_neg_I_pi_div_four_sq
    have hp3 : (∏ q : Fin 4, if ![true, false, false, true] q then
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) = -Complex.I := by
      rw [Fin.prod_univ_four]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
        ↓reduceIte, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul, Matrix.cons_val_one,
        Bool.false_eq_true, mul_one, Matrix.cons_val]
      rw [← sq]
      simpa using exp_neg_I_pi_div_four_sq
    have hcoeff : ((Real.sqrt 2 : ℂ)⁻¹ * (Complex.I * α)) * (-Complex.I) =
        α * (Real.sqrt 2 : ℂ)⁻¹ := by
      calc ((Real.sqrt 2 : ℂ)⁻¹ * (Complex.I * α)) * (-Complex.I)
          = -(Complex.I * Complex.I) * α * (Real.sqrt 2 : ℂ)⁻¹ := by ring
        _ = α * (Real.sqrt 2 : ℂ)⁻¹ := by simp
    rw [hp0, hp1, hp2, hp3]
    simp only [one_smul, neg_one_smul, smul_add, smul_sub, smul_neg, smul_smul, hcoeff,
      mul_comm ((Real.sqrt 2 : ℂ)⁻¹) β, outerState_def, outerZeroState_def, outerOneState_def]
    abel
  exact hSHT

end EncodingCircuit813

end Papers.arxiv_2503_05249
