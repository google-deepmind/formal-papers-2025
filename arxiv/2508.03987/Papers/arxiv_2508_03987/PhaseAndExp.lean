module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Benjamin Rempfer, Kevin
   Obenland, Justin Elenewski, "A simpler Gaussian state-preparation", arXiv:2508.03987,
   https://arxiv.org/abs/2508.03987. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03987.Gates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Phase, LCU Sinusoidal, Exponential, and Stretched-Exponential Circuits

Quantum state-preparation circuits for complex polynomial-phase states (Section 3.2, Equations 8–9),
LCU sinusoidal polynomial-phase states (Section 1, `main.tex:59`), real exponential states
(Section 3.3, Equations 10–11), stretched-exponential states (Section 1 & 3.1, `main.tex:59, 150`),
and the general fresh-ancilla diagonal block-encoding theorem used throughout Sections 3.4, 4.3,
and 6 of `arXiv:2508.03987`.

## Main results

* `Papers.arxiv_2508_03987.eval_singleQubitLayer_ket_false`: exact tensor-product action of a
  layer of single-qubit gates on `|0⟩^{⊗n}`.
* `Papers.arxiv_2508_03987.eval_blockCircuit_of_fresh_ancillas`: universal fresh-ancilla diagonal
  block-encoding theorem for arbitrary sequences of multi-controlled single-qubit gates.
* `Papers.arxiv_2508_03987.linearPhaseOpCircuit_eval`,
  `linearPhaseCircuit_isStatePreparation`: Equation 9 and Equation 8 (`d = 1`).
* `Papers.arxiv_2508_03987.quadraticPhaseOpCircuit_eval`,
  `quadraticPhaseCircuit_isStatePreparation`: quadratic phase circuit (`d = 2`, Figure 4).
* `Papers.arxiv_2508_03987.polyPhaseOpCircuit_eval`, `polyPhaseCircuit_isStatePreparation`:
  general degree-`d` polynomial phase state preparation (Equation 8).
* `Papers.arxiv_2508_03987.lcuSinusoidCircuit_run`: 1-ancilla LCU circuit preparing
  `cos(α x^d)` and `sin(α x^d)` amplitudes (`main.tex:59`).
* `Papers.arxiv_2508_03987.expStateCircuit_run`, `expStateCircuit_isStatePreparation`,
  `expState_paper_norm_ne`: real exponential state preparation (Equations 10–11, repaired `2^k`
  exponent plus counterexample at `n = 3, α = 1/2` to literal `2k` in `main.tex:192`).
* `Papers.arxiv_2508_03987.stretchedExpCircuit_isStatePreparation`: stretched-exponential
  state preparation `∝ ∑_x α^{x^d} |x⟩` (`main.tex:59, 128, 150`).
-/

public section

namespace Papers.arxiv_2508_03987

open Cslib.Quantum Finset

private theorem inv_sqrt_two_pow (n : ℕ) :
    ((Real.sqrt 2)⁻¹ : ℝ) ^ n = (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
  rw [inv_pow, inv_inj]
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
    Real.sq_sqrt (by norm_num)]

private theorem list_map_sum_toList {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem list_map_prod_toList {α β : Type*} [CommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-! ### Core Circuit Evaluation Primitives: Single-Qubit Layers, Diagonal Gates, Block Encoding -/

/-- A single-qubit gate `G` placed on wire `w` of an `n`-qubit circuit. -/
noncomputable def placeSingle {n : ℕ} (w : Fin n) (G : Gate 1) : PlacedGate n :=
  ⟨1, G, wire1 w⟩

/-- Matrix-vector action of a single-qubit gate placed on wire `w`. -/
theorem eval_placeSingle {n : ℕ} (w : Fin n) (G : Gate 1) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placeSingle w G).eval ψ).ofLp y =
      (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y w) (fun _ ↦ false) *
        ψ.ofLp (Function.update y w false) +
      (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y w) (fun _ ↦ true) *
        ψ.ofLp (Function.update y w true) := by
  rw [placeSingle, PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hsum :
      ∑ x : Fin n → Bool,
        ((⟨1, G, wire1 w⟩ : PlacedGate n).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x =
      ∑ x ∈ ({Function.update y w false, Function.update y w true} : Finset (Fin n → Bool)),
        ((⟨1, G, wire1 w⟩ : PlacedGate n).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
    simp only [mem_insert, mem_singleton, not_or] at hx
    have hzero : ((⟨1, G, wire1 w⟩ : PlacedGate n).matrix : Matrix _ _ ℂ) y x = 0 := by
      rw [PlacedGate.matrix_apply]
      have hnc : ¬∀ j : Fin n, (¬∃ i : Fin 1, wire1 w i = j) → y j = x j := by
        intro hall
        cases hxw : x w
        · apply hx.1
          ext j
          by_cases hj : j = w
          · subst hj; simp [hxw]
          · rw [Function.update_of_ne hj]
            exact (hall j (by rintro ⟨i, hi⟩; rw [wire1_apply] at hi; exact hj hi.symm)).symm
        · apply hx.2
          ext j
          by_cases hj : j = w
          · subst hj; simp [hxw]
          · rw [Function.update_of_ne hj]
            exact (hall j (by rintro ⟨i, hi⟩; rw [wire1_apply] at hi; exact hj hi.symm)).symm
      simp only [eq_false hnc, ↓reduceIte]
    rw [hzero, zero_mul]
  rw [hsum, Finset.sum_pair]
  · have hmat : ∀ b : Bool,
        ((⟨1, G, wire1 w⟩ : PlacedGate n).matrix : Matrix _ _ ℂ) y (Function.update y w b) =
          (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y w) (fun _ ↦ b) := by
      intro b
      rw [PlacedGate.matrix_apply]
      have hcond : ∀ j : Fin n, (¬∃ i : Fin 1, wire1 w i = j) → y j = Function.update y w b j := by
        intro j hj
        have hne : j ≠ w := fun h ↦ hj ⟨0, by rw [wire1_apply, h]⟩
        rw [Function.update_of_ne hne]
      simp only [eq_true hcond, ↓reduceIte]
      have h1 : y ∘ wire1 w = fun _ ↦ y w := funext fun i ↦ by simp [wire1_apply]
      have h2 : Function.update y w b ∘ wire1 w = fun _ ↦ b := funext fun i ↦ by simp [wire1_apply]
      rw [h1, h2]
    rw [hmat false, hmat true]
  · intro heq
    have := congrFun heq w
    simp at this

/-- Layer of single-qubit gates `G j` applied to wires `j = 0, ..., n - 1`. -/
noncomputable def singleQubitLayer {n : ℕ} (G : Fin n → Gate 1) : Circuit n :=
  (List.finRange n).map fun j ↦ placeSingle j (G j)

/-- Action of a list of single-qubit gates on distinct wires applied to a state whose untouched
wires are initialized in `|0⟩`. -/
theorem eval_singleQubitList {n : ℕ} (ws : List (Fin n)) (hnd : ws.Nodup) (G : Fin n → Gate 1)
    (ψ : Qubits n) (hzero : ∀ w ∈ ws, ∀ z : Fin n → Bool, z w = true → ψ.ofLp z = 0)
    (y : Fin n → Bool) :
    (Circuit.eval (ws.map fun j ↦ placeSingle j (G j)) ψ).ofLp y =
      (ws.map fun j ↦
        (G j : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y j) (fun _ ↦ false)).prod *
        ψ.ofLp (fun j ↦ if j ∈ ws then false else y j) := by
  induction ws generalizing ψ y with
  | nil => simp
  | cons w rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hw_not_mem, hrest_nd⟩
    simp only [List.map_cons, Circuit.eval_cons, List.prod_cons]
    let ψ' := (placeSingle w (G w)).eval ψ
    have hzero' : ∀ u ∈ rest, ∀ z : Fin n → Bool, z u = true → ψ'.ofLp z = 0 := by
      intro u hu z hzu
      have huw : u ≠ w := fun h ↦ hw_not_mem (h ▸ hu)
      dsimp only [ψ']
      rw [eval_placeSingle]
      have h1 : ψ.ofLp (Function.update z w false) = 0 :=
        hzero u (List.mem_cons_of_mem w hu) _ (by rwa [Function.update_of_ne huw])
      have h2 : ψ.ofLp (Function.update z w true) = 0 :=
        hzero u (List.mem_cons_of_mem w hu) _ (by rwa [Function.update_of_ne huw])
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    rw [ih hrest_nd ψ' hzero' y]
    set y' : Fin n → Bool := fun j ↦ if j ∈ rest then false else y j
    have hy'w : y' w = y w := by simp [y', hw_not_mem]
    have hstep : ψ'.ofLp y' =
        (G w : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y w) (fun _ ↦ false) *
          ψ.ofLp (fun j ↦ if j ∈ w :: rest then false else y j) := by
      dsimp only [ψ']
      rw [eval_placeSingle]
      have htrue : ψ.ofLp (Function.update y' w true) = 0 :=
        hzero w List.mem_cons_self _ (by simp)
      rw [htrue, mul_zero, add_zero, hy'w]
      refine congrArg _ (congrArg ψ.ofLp (funext fun j ↦ ?_))
      by_cases hjw : j = w
      · subst hjw; simp
      · simp [y', hjw]
    rw [hstep]
    ring

/-- Tensor-product action of `singleQubitLayer G` on `|0⟩^{⊗n}`:
`(G_{n-1} ⊗ ... ⊗ G_0 |0...0⟩)_y = ∏_{j=0}^{n-1} (G_j)_{y_j, 0}`. -/
theorem eval_singleQubitLayer_ket_false {n : ℕ} (G : Fin n → Gate 1) (y : Fin n → Bool) :
    ((singleQubitLayer G).run (fun _ ↦ false)).ofLp y =
      ∏ j : Fin n, (G j : Matrix (Fin 1 → Bool) (Fin 1 →
        Bool) ℂ) (fun _ ↦ y j) (fun _ ↦ false) := by
  rw [Circuit.run, singleQubitLayer]
  have hzero : ∀ w ∈ List.finRange n, ∀ z : Fin n → Bool,
      z w = true → (ket (fun _ : Fin n ↦ false)).ofLp z = 0 := by
    intro w _ z hzw
    rw [ket_apply]
    have hne : z ≠ fun _ ↦ false := by
      intro h; have := congrFun h w; simp [hzw] at this
    simp only [eq_false hne, ↓reduceIte]
  rw [eval_singleQubitList (List.finRange n) (List.nodup_finRange n) G _ hzero y]
  have hket : (ket (fun _ : Fin n ↦ false)).ofLp
      (fun j ↦ if j ∈ List.finRange n then false else y j) = 1 := by
    rw [ket_apply]
    have heq : (fun j : Fin n ↦ if j ∈ List.finRange n then false else y j) = fun _ ↦ false := by
      ext j; simp [List.mem_finRange]
    simp only [eq_true heq, ↓reduceIte]
  rw [hket, mul_one]
  rw [← Fin.prod_univ_def]

/-- Parallel Hadamard layer `H^{⊗n}` on `n` qubits. -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  singleQubitLayer (fun _ ↦ Gate.hadamard)

/-- Parallel Hadamard layer on the `n`-qubit data register of an `(a + n)`-qubit circuit (leaving
the `a` ancilla wires untouched). -/
noncomputable def dataHadamardLayer (a n : ℕ) : Circuit (a + n) :=
  (List.finRange n).map fun j ↦ placeSingle (Fin.natAdd a j) Gate.hadamard

/-- Applying `dataHadamardLayer a n` to `|0⟩^{⊗(a+n)}` prepares `|0⟩^{⊗a} ⊗ H^{⊗n}|0⟩^{⊗n}`. -/
theorem dataHadamardLayer_run (a n : ℕ) (w : Fin (a + n) → Bool) :
    ((dataHadamardLayer a n).run (fun _ ↦ false)).ofLp w =
      if ∀ i : Fin a, w (Fin.castAdd n i) = false then
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [Circuit.run, dataHadamardLayer]
  have hmap : ((List.finRange n).map fun j ↦ placeSingle (Fin.natAdd a j) Gate.hadamard) =
      ((List.finRange n).map (Fin.natAdd a)).map fun u ↦ placeSingle u Gate.hadamard := by
    rw [List.map_map]; rfl
  rw [hmap]
  have hnd : ((List.finRange n).map (Fin.natAdd a)).Nodup :=
    (List.nodup_finRange n).map (Fin.natAdd_injective n a)
  have hzero : ∀ u ∈ (List.finRange n).map (Fin.natAdd a), ∀ v : Fin (a + n) → Bool,
      v u = true → (ket (fun _ : Fin (a + n) ↦ false)).ofLp v = 0 := by
    intro u _ v hv
    rw [ket_apply]
    have hne : v ≠ fun _ ↦ false := by
      intro h; have := congrFun h u; simp [hv] at this
    simp only [eq_false hne, ↓reduceIte]
  rw [eval_singleQubitList _ hnd (fun _ ↦ Gate.hadamard) _ hzero w]
  have hprod : (((List.finRange n).map (Fin.natAdd a)).map fun j ↦
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ w j) (fun _ ↦ false)).prod =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [List.map_map]
    have hconst : (List.finRange n).map ((fun j ↦
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ w j) (fun _ ↦ false)) ∘ Fin.natAdd a) =
        List.replicate n (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp [Gate.hadamard_apply]
    rw [hconst, List.prod_replicate]
    exact_mod_cast inv_sqrt_two_pow n
  rw [hprod, ket_apply]
  have hiff : ((fun j : Fin (a + n) ↦
      if j ∈ (List.finRange n).map (Fin.natAdd a) then false else w j) = fun _ ↦ false) ↔
      (∀ i : Fin a, w (Fin.castAdd n i) = false) := by
    constructor
    · intro h i
      have hi := congrFun h (Fin.castAdd n i)
      have hnot : Fin.castAdd n i ∉ (List.finRange n).map (Fin.natAdd a) := by
        simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
        intro j hj; have := congrArg Fin.val hj; dsimp at this; omega
      simpa [hnot] using hi
    · intro h
      ext j
      by_cases hj : j.1 < a
      · have hnot : j ∉ (List.finRange n).map (Fin.natAdd a) := by
          simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
          intro k hk; have := congrArg Fin.val hk; dsimp at this; omega
        simp only [hnot, ↓reduceIte]
        exact h ⟨j.1, hj⟩
      · have hmem : j ∈ (List.finRange n).map (Fin.natAdd a) := by
          simp only [List.mem_map, List.mem_finRange, true_and]
          exact ⟨⟨j.1 - a, by omega⟩, Fin.ext (by dsimp; omega)⟩
        simp [hmem]
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

/-- `H^{⊗n} |0⟩^{⊗n}` prepares the uniform superposition `2^{-n/2} ∑_x |x⟩`. -/
theorem hadamardLayer_run (n : ℕ) (y : Fin n → Bool) :
    ((hadamardLayer n).run (fun _ ↦ false)).ofLp y = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [hadamardLayer, eval_singleQubitLayer_ket_false]
  have hterm : ∀ j : Fin n,
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y j) (fun _ ↦ false) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro j
    rw [Gate.hadamard_apply]
    simp
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast inv_sqrt_two_pow n

/-- Action of a diagonal placed gate with eigenvalue `lam : (Fin n → Bool) → ℂ`. -/
theorem eval_diagonal_placedGate {n : ℕ} (g : PlacedGate n) (lam : (Fin n → Bool) → ℂ)
    (hdiag : ∀ y x, (g.matrix : Matrix _ _ ℂ) y x = if y = x then lam y else 0)
    (ψ : Qubits n) (y : Fin n → Bool) :
    (g.eval ψ).ofLp y = lam y * ψ.ofLp y := by
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · rw [hdiag y y]; simp
  · intro x _ hxy
    rw [hdiag y x]
    simp [Ne.symm hxy]
  · intro h; exact absurd (mem_univ y) h

/-- A `multiControlledPhase` gate placed on wires `e : Fin k ↪ Fin n` is diagonal with phase
`e^{i θ}` when all wires in `e` are `true`, and `1` otherwise. -/
theorem eval_multiControlledPhase {n k : ℕ} (e : Fin k ↪ Fin n) (θ : ℝ)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((⟨k, multiControlledPhase k θ, e⟩ : PlacedGate n).eval ψ).ofLp y =
      (if ∀ i : Fin k, y (e i) = true then Complex.exp (Complex.I * (θ : ℂ)) else 1) *
        ψ.ofLp y := by
  refine eval_diagonal_placedGate ⟨k, multiControlledPhase k θ, e⟩
    (fun y ↦ if ∀ i : Fin k, y (e i) = true then Complex.exp (Complex.I * (θ : ℂ)) else 1)
    (fun a b ↦ ?_) ψ y
  rw [PlacedGate.matrix_apply, multiControlledPhase_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [eq_false hab, ↓reduceIte]
    by_cases h1 : ∀ j, (¬∃ i : Fin k, e i = j) → a j = b j
    · simp only [eq_true h1, ↓reduceIte]
      have hne : a ∘ e ≠ b ∘ e := fun h2 ↦ hab (funext fun j ↦ by
        by_cases hj : ∃ i : Fin k, e i = j
        · rcases hj with ⟨i, rfl⟩
          exact congrFun h2 i
        · exact h1 j hj)
      simp only [eq_false hne, ↓reduceIte]
    · simp only [eq_false h1, ↓reduceIte]

/-- A `phaseGate θ` placed on wire `w` multiplies `|y⟩` by `e^{i θ}` iff `y w = true`. -/
theorem eval_phaseGate {n : ℕ} (w : Fin n) (θ : ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placeSingle w (phaseGate θ)).eval ψ).ofLp y =
      (if y w = true then Complex.exp (Complex.I * (θ : ℂ)) else 1) * ψ.ofLp y := by
  refine eval_diagonal_placedGate (placeSingle w (phaseGate θ))
    (fun y ↦ if y w = true then Complex.exp (Complex.I * (θ : ℂ)) else 1) (fun a b ↦ ?_) ψ y
  rw [placeSingle, PlacedGate.matrix_apply, phaseGate_apply]
  by_cases hab : a = b
  · subst hab
    simp [wire1_apply]
  · simp only [eq_false hab, ↓reduceIte]
    by_cases h1 : ∀ j, (¬∃ i : Fin 1, wire1 w i = j) → a j = b j
    · simp only [eq_true h1, ↓reduceIte]
      have hne : (a ∘ wire1 w) 0 ≠ (b ∘ wire1 w) 0 := fun h2 ↦ hab (funext fun j ↦ by
        by_cases hj : j = w
        · subst hj; simpa [wire1_apply] using h2
        · exact h1 j (by rintro ⟨i, hi⟩; rw [wire1_apply] at hi; exact hj hi.symm))
      simp only [eq_false hne, ↓reduceIte]
    · simp only [eq_false h1, ↓reduceIte]

/-- A controlled phase gate `Gate.controlled (phaseGate θ)` on wires `(c, t)` (`c ≠ t`) multiplies
`|y⟩` by `e^{i θ}` iff `y c = true ∧ y t = true`. -/
theorem eval_controlled_phaseGate {n : ℕ} {c t : Fin n} (hct : c ≠ t) (θ : ℝ)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((⟨2, Gate.controlled (phaseGate θ), wire2 c t hct⟩ : PlacedGate n).eval ψ).ofLp y =
      (if y c = true ∧ y t = true then Complex.exp (Complex.I * (θ : ℂ)) else 1) * ψ.ofLp y := by
  refine eval_diagonal_placedGate ⟨2, Gate.controlled (phaseGate θ), wire2 c t hct⟩
    (fun y ↦ if y c = true ∧ y t = true then Complex.exp (Complex.I * (θ : ℂ)) else 1)
    (fun a b ↦ ?_) ψ y
  rw [PlacedGate.matrix_apply, Gate.controlled_apply, phaseGate_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Function.comp_apply, wire2_zero, wire2_one]
    cases a c <;> cases a t <;> simp
  · simp only [eq_false hab, ↓reduceIte]
    by_cases h1 : ∀ j, (¬∃ i : Fin 2, wire2 c t hct i = j) → a j = b j
    · simp only [eq_true h1, ↓reduceIte]
      by_cases h2 : (a ∘ wire2 c t hct) 0 = (b ∘ wire2 c t hct) 0
      · simp only [eq_true h2, ↓reduceIte]
        have hne : (a ∘ wire2 c t hct) 1 ≠ (b ∘ wire2 c t hct) 1 := fun h4 ↦ hab (funext fun j ↦ by
          by_cases hjc : j = c
          · subst hjc; simpa [wire2_zero] using h2
          · by_cases hjt : j = t
            · subst hjt; simpa [wire2_one] using h4
            · exact h1 j (by
                rintro ⟨i, hi⟩
                fin_cases i
                · simp at hi; exact hjc hi.symm
                · simp at hi; exact hjt hi.symm))
        simp only [eq_false hne, ↓reduceIte]
        split_ifs <;> rfl
      · simp only [eq_false h2, ↓reduceIte]
    · simp only [eq_false h1, ↓reduceIte]

/-! ### Universal Fresh-Ancilla Diagonal Block-Encoding Theorem -/

/-- Specification of one multi-controlled single-qubit rotation targeting a designated ancilla wire
`anc : Fin a` with controls on data wires `ctrl : Fin arity ↪ Fin n`. -/
structure BlockGateSpec (a n : ℕ) where
  /-- Number of control qubits on the data register. -/
  arity : ℕ
  /-- Embedding of control qubits into the `n`-qubit data register. -/
  ctrl : Fin arity ↪ Fin n
  /-- Single-qubit gate applied to the target ancilla when all controls are `|1⟩`. -/
  gate : Gate 1
  /-- Target ancilla qubit index in the `a`-qubit ancilla register. -/
  anc : Fin a

/-- Wire embedding of a `BlockGateSpec` into the combined `(a + n)`-qubit register (ancillas on
wires `0 .. a - 1`, data on wires `a .. a + n - 1`). -/
def BlockGateSpec.wires {a n : ℕ} (s : BlockGateSpec a n) : Fin (s.arity + 1) ↪ Fin (a + n) where
  toFun := Fin.snoc (fun i ↦ Fin.natAdd a (s.ctrl i)) (Fin.castAdd n s.anc)
  inj' := by
    intro i j
    revert j
    refine Fin.lastCases ?_ ?_ i
    · intro j
      refine Fin.lastCases (fun _ ↦ rfl) ?_ j
      intro j' hij
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      have hval := congrArg Fin.val hij
      dsimp at hval
      omega
    · intro i' j
      refine Fin.lastCases ?_ ?_ j
      · intro hij
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        have hval := congrArg Fin.val hij
        dsimp at hval
        omega
      · intro j' hij
        simp only [Fin.snoc_castSucc] at hij
        have hval : (s.ctrl i' : ℕ) = (s.ctrl j' : ℕ) := by
          have := congrArg Fin.val hij
          dsimp at this
          omega
        exact congrArg Fin.castSucc (s.ctrl.injective (Fin.ext hval))

/-- Convert a `BlockGateSpec` into a concrete `PlacedGate (a + n)`. -/
noncomputable def BlockGateSpec.toPlacedGate {a n : ℕ} (s : BlockGateSpec a n) :
    PlacedGate (a + n) :=
  ⟨s.arity + 1, multiControlled s.arity s.gate, s.wires⟩

/-- Build the `(a + n)`-qubit circuit corresponding to a list of `BlockGateSpec` entries. -/
noncomputable def blockCircuit {a n : ℕ} (specs : List (BlockGateSpec a n)) : Circuit (a + n) :=
  specs.map BlockGateSpec.toPlacedGate

/-- Length of a `blockCircuit` equals the number of gate specifications. -/
theorem blockCircuit_length {a n : ℕ} (specs : List (BlockGateSpec a n)) :
    (blockCircuit specs).length = specs.length := by
  rw [blockCircuit, List.length_map]

/-- Membership characterization for `blockCircuit`. -/
theorem mem_blockCircuit {a n : ℕ} {specs : List (BlockGateSpec a n)} {g : PlacedGate (a + n)} :
    g ∈ blockCircuit specs ↔ ∃ s ∈ specs, s.toPlacedGate = g := by
  rw [blockCircuit, List.mem_map]

/-- Indexing into a `blockCircuit`. -/
theorem blockCircuit_getElem {a n : ℕ} (specs : List (BlockGateSpec a n)) (i : ℕ)
    (hi : i < (blockCircuit specs).length) :
    (blockCircuit specs)[i]'hi =
      (specs[i]'(by simpa [blockCircuit_length] using hi)).toPlacedGate := by
  simp only [blockCircuit, List.getElem_map]

/-- Arity of a `BlockGateSpec.toPlacedGate` is `s.arity + 1`. -/
theorem BlockGateSpec.toPlacedGate_arity {a n : ℕ} (s : BlockGateSpec a n) :
    s.toPlacedGate.arity = s.arity + 1 := by rfl

/-- Control wire projection of `BlockGateSpec.wires`. -/
theorem BlockGateSpec.wires_castSucc {a n : ℕ} (s : BlockGateSpec a n) (i : Fin s.arity) :
    s.wires i.castSucc = Fin.natAdd a (s.ctrl i) := by
  change Fin.snoc (α := fun _ ↦ Fin (a + n)) (fun j ↦ Fin.natAdd a (s.ctrl j))
    (Fin.castAdd n s.anc) i.castSucc = _
  simp

/-- Target ancilla wire projection of `BlockGateSpec.wires`. -/
theorem BlockGateSpec.wires_last {a n : ℕ} (s : BlockGateSpec a n) :
    s.wires (Fin.last s.arity) = Fin.castAdd n s.anc := by
  change Fin.snoc (α := fun _ ↦ Fin (a + n)) (fun j ↦ Fin.natAdd a (s.ctrl j))
    (Fin.castAdd n s.anc) (Fin.last s.arity) = _
  simp

/-- Wire membership characterization for `BlockGateSpec.toPlacedGate`. -/
theorem BlockGateSpec.exists_toPlacedGate_wire_iff {a n : ℕ} (s : BlockGateSpec a n)
    (w : Fin (a + n)) :
    (∃ i : Fin s.toPlacedGate.arity, s.toPlacedGate.wires i = w) ↔
      (∃ i : Fin s.arity, Fin.natAdd a (s.ctrl i) = w) ∨ Fin.castAdd n s.anc = w := by
  unfold BlockGateSpec.toPlacedGate
  dsimp only
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.lastCases ?_ ?_ i
    · intro hi; right; rwa [← BlockGateSpec.wires_last]
    · intro i' hi; left; exact ⟨i', by rwa [← BlockGateSpec.wires_castSucc]⟩
  · rintro (⟨i', hi'⟩ | hanc)
    · exact ⟨i'.castSucc, by rw [BlockGateSpec.wires_castSucc, hi']⟩
    · exact ⟨Fin.last s.arity, by rw [BlockGateSpec.wires_last, hanc]⟩

/-- Single-gate diagonal block-encoding step: if `ψ` vanishes whenever target ancilla `s.anc` is
`true`, then applying `s.toPlacedGate` preserves zero support on every other ancilla `u ≠ s.anc`
and multiplies every `y` with `y (castAdd n s.anc) = false` by the `(0, 0)` entry of `s.gate`
whenever all controls are `true` (and by `1` otherwise). -/
theorem eval_blockGateSpec_of_anc_zero {a n : ℕ} (s : BlockGateSpec a n) (ψ : Qubits (a + n))
    (hanc : ∀ z : Fin (a + n) → Bool, z (Fin.castAdd n s.anc) = true → ψ.ofLp z = 0)
    (y : Fin (a + n) → Bool) (hy : y (Fin.castAdd n s.anc) = false) :
    (s.toPlacedGate.eval ψ).ofLp y =
      (if ∀ i : Fin s.arity, y (Fin.natAdd a (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1) * ψ.ofLp y := by
  rw [BlockGateSpec.toPlacedGate, PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hsum :
      ∑ x : Fin (a + n) → Bool,
        ((⟨s.arity + 1, multiControlled s.arity s.gate, s.wires⟩ : PlacedGate (a + n)).matrix :
          Matrix _ _ ℂ) y x * ψ.ofLp x =
      ((⟨s.arity + 1, multiControlled s.arity s.gate, s.wires⟩ : PlacedGate (a + n)).matrix :
        Matrix _ _ ℂ) y y * ψ.ofLp y := by
    refine Finset.sum_eq_single y ?_ (fun h ↦ absurd (mem_univ y) h)
    intro x _ hxy
    by_cases hxa : x (Fin.castAdd n s.anc) = true
    · rw [hanc x hxa, mul_zero]
    · have hxa_f : x (Fin.castAdd n s.anc) = false := Bool.eq_false_iff.mpr hxa
      have hzero :
          ((⟨s.arity + 1, multiControlled s.arity s.gate, s.wires⟩ : PlacedGate (a + n)).matrix :
            Matrix _ _ ℂ) y x = 0 := by
        rw [PlacedGate.matrix_apply]
        split_ifs with hoff
        · rw [multiControlled_apply]
          have hni : Fin.init (y ∘ s.wires) ≠ Fin.init (x ∘ s.wires) := by
            intro hinit
            apply hxy
            ext j
            by_cases hj : ∃ i : Fin (s.arity + 1), s.wires i = j
            · rcases hj with ⟨i, rfl⟩
              refine Fin.lastCases ?_ ?_ i
              · rw [BlockGateSpec.wires_last, hxa_f, hy]
              · intro i'
                have := congrFun hinit i'
                exact this.symm
            · exact (hoff j hj).symm
          simp only [eq_false hni, ↓reduceIte]
        · rfl
      rw [hzero, zero_mul]
  rw [hsum, PlacedGate.matrix_apply]
  simp only [implies_true, ↓reduceIte, multiControlled_apply]
  have hlast : (y ∘ s.wires) (Fin.last s.arity) = false := by
    simp only [Function.comp_apply, BlockGateSpec.wires_last, hy]
  have hctrl : (∀ i : Fin s.arity, (y ∘ s.wires) i.castSucc = true) ↔
      (∀ i : Fin s.arity, y (Fin.natAdd a (s.ctrl i)) = true) := by
    refine forall_congr' fun i ↦ ?_
    simp only [Function.comp_apply, BlockGateSpec.wires_castSucc]
  rw [if_congr hctrl rfl rfl]
  by_cases h : ∀ i : Fin s.arity, y (Fin.natAdd a (s.ctrl i)) = true
  · have hfl : (fun _ : Fin 1 ↦ (y ∘ s.wires) (Fin.last s.arity)) = fun _ ↦ false :=
      funext fun _ ↦ hlast
    simp only [eq_true h, ↓reduceIte, hfl]
  · simp only [eq_false h, ↓reduceIte]

/-- Applying `s.toPlacedGate` preserves zero support on any ancilla wire `u ≠ s.anc`. -/
theorem eval_blockGateSpec_preserves_zero {a n : ℕ} (s : BlockGateSpec a n) (ψ : Qubits (a + n))
    {u : Fin a} (hu : u ≠ s.anc)
    (hzero : ∀ z : Fin (a + n) → Bool, z (Fin.castAdd n u) = true → ψ.ofLp z = 0)
    (y : Fin (a + n) → Bool) (hy : y (Fin.castAdd n u) = true) :
    (s.toPlacedGate.eval ψ).ofLp y = 0 := by
  rw [BlockGateSpec.toPlacedGate, PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hxu : x (Fin.castAdd n u) = true
  · rw [hzero x hxu, mul_zero]
  · have hnot : ¬∃ i : Fin (s.arity + 1), s.wires i = Fin.castAdd n u := by
      rintro ⟨i, hi⟩
      revert hi
      refine Fin.lastCases ?_ ?_ i
      · intro hi
        rw [BlockGateSpec.wires_last] at hi
        exact hu (Fin.castAdd_injective a n hi).symm
      · intro i' hi
        rw [BlockGateSpec.wires_castSucc] at hi
        have hval := congrArg Fin.val hi
        dsimp at hval
        omega
    have hmat : ((⟨s.arity + 1, multiControlled s.arity s.gate, s.wires⟩ :
        PlacedGate (a + n)).matrix : Matrix _ _ ℂ) y x = 0 := by
      rw [PlacedGate.matrix_apply]
      have hnc : ¬∀ j : Fin (a + n), (¬∃ i : Fin (s.arity + 1), s.wires i = j) → y j = x j := by
        intro hall
        have heq := hall (Fin.castAdd n u) hnot
        rw [hy] at heq
        exact hxu heq.symm
      simp only [eq_false hnc, ↓reduceIte]
    rw [hmat, zero_mul]

/-- Universal fresh-ancilla diagonal block-encoding theorem: if a list `specs` targets pairwise
distinct ancilla wires, and initial state `ψ` is supported on `ancillas = 0` for every ancilla in
`specs`, then the amplitude at any `y` whose used ancillas are all `0` equals the product of the
diagonal block-encoded factors times `ψ.ofLp y`. -/
theorem eval_blockCircuit_of_fresh_ancillas {a n : ℕ} (specs : List (BlockGateSpec a n))
    (hnd : (specs.map BlockGateSpec.anc).Nodup) (ψ : Qubits (a + n))
    (hzero : ∀ s ∈ specs, ∀ z : Fin (a + n) → Bool, z (Fin.castAdd n s.anc) = true → ψ.ofLp z = 0)
    (y : Fin (a + n) → Bool) (hy : ∀ s ∈ specs, y (Fin.castAdd n s.anc) = false) :
    ((blockCircuit specs).eval ψ).ofLp y =
      (specs.map fun s ↦
        if ∀ i : Fin s.arity, y (Fin.natAdd a (s.ctrl i)) = true then
          (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod * ψ.ofLp y := by
  induction specs generalizing ψ with
  | nil => simp [blockCircuit]
  | cons s rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hs_not_mem, hrest_nd⟩
    have hcons : blockCircuit (s :: rest) = s.toPlacedGate :: blockCircuit rest := rfl
    rw [hcons, Circuit.eval_cons, List.map_cons, List.prod_cons]
    let ψ' := s.toPlacedGate.eval ψ
    have hzero' : ∀ t ∈ rest, ∀ z : Fin (a + n) → Bool,
        z (Fin.castAdd n t.anc) = true → ψ'.ofLp z = 0 := by
      intro t ht z hzt
      have hne : t.anc ≠ s.anc := fun heq ↦ hs_not_mem (List.mem_map.mpr ⟨t, ht, heq⟩)
      exact eval_blockGateSpec_preserves_zero s ψ hne (hzero t (List.mem_cons_of_mem s ht)) z hzt
    have hy_rest : ∀ t ∈ rest, y (Fin.castAdd n t.anc) = false :=
      fun t ht ↦ hy t (List.mem_cons_of_mem s ht)
    rw [ih hrest_nd ψ' hzero' hy_rest]
    have hstep : ψ'.ofLp y =
        (if ∀ i : Fin s.arity, y (Fin.natAdd a (s.ctrl i)) = true then
          (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1) * ψ.ofLp y :=
      eval_blockGateSpec_of_anc_zero s ψ (hzero s List.mem_cons_self) y (hy s List.mem_cons_self)
    rw [hstep]
    ring

/-! ### Section 3.2: Polynomial Phase State-Preparation Circuits (Equations 8–9) -/

/-- Diagonal linear phase-gradient circuit `Z_{n-1} ⊗ ... ⊗ Z_0` (Equation 9, `main.tex:164`). -/
noncomputable def linearPhaseOpCircuit (n : ℕ) (α : ℝ) : Circuit n :=
  singleQubitLayer (fun j ↦ zGate α j.1)

/-- Action of a list of single-qubit phase gates on any state `ψ`. -/
private theorem eval_phaseGate_list {n : ℕ} (ws : List (Fin n)) (θ : Fin n → ℝ)
    (ψ : Qubits n) (y : Fin n → Bool) :
    (Circuit.eval (ws.map fun j ↦ placeSingle j (phaseGate (θ j))) ψ).ofLp y =
      Complex.exp (Complex.I * ((ws.map fun j ↦ θ j * (bitNat (y j) : ℝ)).sum : ℂ)) *
        ψ.ofLp y := by
  induction ws generalizing ψ with
  | nil => simp
  | cons w rest ih =>
    simp only [List.map_cons, Circuit.eval_cons, List.sum_cons, Complex.ofReal_add]
    rw [ih, eval_phaseGate]
    have hexp_bit :
        (if y w = true then Complex.exp (Complex.I * (θ w : ℂ)) else 1) =
          Complex.exp (Complex.I * ((θ w * (bitNat (y w) : ℝ) : ℝ) : ℂ)) := by
      cases y w <;> simp
    rw [hexp_bit, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Equation 9 (`main.tex:164`): `Z_{n-1} ⊗ ... ⊗ Z_0 = ∑_{x=0}^{2^n-1} e^{i α x} |x⟩⟨x|`,
acting diagonally on any `n`-qubit state `ψ`. -/
theorem linearPhaseOpCircuit_eval (n : ℕ) (α : ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    ((linearPhaseOpCircuit n α).eval ψ).ofLp y =
      Complex.exp (Complex.I * ((α * (natOfBits y : ℝ) : ℝ) : ℂ)) * ψ.ofLp y := by
  rw [linearPhaseOpCircuit, singleQubitLayer]
  simp_rw [zGate_eq_phase]
  rw [eval_phaseGate_list]
  congr 2
  have hsum : ((List.finRange n).map fun j : Fin n ↦ α * (2 ^ j.1 : ℕ) * (bitNat (y j) : ℝ)).sum =
      α * (natOfBits y : ℝ) := by
    rw [← Fin.sum_univ_def, natOfBits_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hsum]

/-- Full linear phase state-preparation circuit (Figure 3, `main.tex:169`). -/
noncomputable def linearPhaseCircuit (n : ℕ) (α : ℝ) : Circuit n :=
  hadamardLayer n ++ linearPhaseOpCircuit n α

/-- Equation 8 (`d = 1`, Figure 3): `linearPhaseCircuit n α` prepares `polyPhaseState n α 1`
exact on `n` qubits with zero ancillas. -/
theorem linearPhaseCircuit_run (n : ℕ) (α : ℝ) :
    (linearPhaseCircuit n α).run (fun _ ↦ false) = polyPhaseState n α 1 := by
  ext d
  rw [linearPhaseCircuit, Circuit.run, Circuit.eval_append, linearPhaseOpCircuit_eval]
  change _ * ((hadamardLayer n).run (fun _ ↦ false)).ofLp d = _
  rw [hadamardLayer_run, polyPhaseState_apply]
  simp only [pow_one]
  ring

/-- Equation 8 (`d = 1`, Figure 3) in `IsStatePreparation` form (`a_c = 0, a_p = 0, γ = 1`). -/
theorem linearPhaseCircuit_isStatePreparation (n : ℕ) (α : ℝ) :
    IsStatePreparation (a_c := 0) (a_p := 0)
      (castCircuit (Nat.zero_add n).symm (linearPhaseCircuit n α)) 1 (polyPhaseState n α 1) :=
  isStatePreparation_of_run_eq (linearPhaseCircuit_run n α)

/-- Canonical list of strictly ordered pairs `(j, k)` with `j < k` in `Fin n`. -/
noncomputable def strictPairsList (n : ℕ) : List (Fin n × Fin n) :=
  (strictPairs n).toList

/-- Length of `strictPairsList n` equals `n * (n - 1) / 2`. -/
theorem strictPairsList_length (n : ℕ) : (strictPairsList n).length = n * (n - 1) / 2 := by
  rw [strictPairsList, Finset.length_toList, card_strictPairs]

/-- Membership in `strictPairsList n` coincides with `strictPairs n`. -/
theorem mem_strictPairsList {n : ℕ} {p : Fin n × Fin n} :
    p ∈ strictPairsList n ↔ p ∈ strictPairs n := by
  rw [strictPairsList, Finset.mem_toList]

/-- Product over `strictPairsList n` equals product over `strictPairs n`. -/
theorem prod_strictPairsList {R : Type*} [CommMonoid R] (n : ℕ) (f : Fin n × Fin n → R) :
    ((strictPairsList n).map f).prod = ∏ p ∈ strictPairs n, f p := by
  rw [strictPairsList]
  exact list_map_prod_toList (strictPairs n) f

/-- Quadratic phase diagonal operator circuit (Figure 4, `main.tex:173-177`): `n` single-qubit
`Z_{2j}` gates followed by `n(n-1)/2` controlled `Z_{j+k+1}` gates. -/
noncomputable def quadraticPhaseOpCircuit (n : ℕ) (α : ℝ) : Circuit n :=
  singleQubitLayer (fun j ↦ zGate α (2 * j.1)) ++
    (strictPairsList n).attach.map fun ⟨p, hp⟩ ↦
      have hne : p.1 ≠ p.2 := ne_of_lt (mem_strictPairs.mp (mem_strictPairsList.mp hp))
      ⟨2, Gate.controlled (zGate α (p.1.1 + p.2.1 + 1)), wire2 p.1 p.2 hne⟩

/-- Helper: evaluating a list of controlled phase gates multiplies `ψ` by the exponential of the
sum of angles of active pairs. -/
private theorem eval_controlledPhase_list {n : ℕ} (L : List { p : Fin n × Fin n // p.1 ≠ p.2 })
    (θ : Fin n × Fin n → ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    (Circuit.eval (L.map fun p ↦
        ⟨2, Gate.controlled (phaseGate (θ p.1)), wire2 p.1.1 p.1.2 p.2⟩) ψ).ofLp y =
      Complex.exp (Complex.I *
        ((L.map fun p ↦ θ p.1 * ((bitNat (y p.1.1) * bitNat (y p.1.2) : ℕ) : ℝ)).sum : ℂ)) *
        ψ.ofLp y := by
  induction L generalizing ψ with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, Circuit.eval_cons, List.sum_cons, Complex.ofReal_add]
    rw [ih, eval_controlled_phaseGate]
    have hexp_pair :
        (if y p.1.1 = true ∧ y p.1.2 = true then Complex.exp (Complex.I * (θ p.1 : ℂ)) else 1) =
          Complex.exp (Complex.I *
            ((θ p.1 * ((bitNat (y p.1.1) * bitNat (y p.1.2) : ℕ) : ℝ) : ℝ) : ℂ)) := by
      cases y p.1.1 <;> cases y p.1.2 <;> simp
    rw [hexp_pair, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Section 3.2 (`main.tex:173`): `quadraticPhaseOpCircuit n α` implements the exact diagonal
quadratic phase operator `∑_{x=0}^{2^n-1} e^{i α x²} |x⟩⟨x|` on any initial state `ψ`. -/
theorem quadraticPhaseOpCircuit_eval (n : ℕ) (α : ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    ((quadraticPhaseOpCircuit n α).eval ψ).ofLp y =
      Complex.exp (Complex.I * ((α * ((natOfBits y : ℝ) ^ 2) : ℝ) : ℂ)) * ψ.ofLp y := by
  rw [quadraticPhaseOpCircuit, Circuit.eval_append]
  let L : List { p : Fin n × Fin n // p.1 ≠ p.2 } :=
    (strictPairsList n).attach.map fun ⟨p, hp⟩ ↦
      ⟨p, ne_of_lt (mem_strictPairs.mp (mem_strictPairsList.mp hp))⟩
  have hmapL : ((strictPairsList n).attach.map fun ⟨p, hp⟩ ↦
      (⟨2, Gate.controlled (zGate α (p.1.1 + p.2.1 + 1)),
        wire2 p.1 p.2 (ne_of_lt (mem_strictPairs.mp (mem_strictPairsList.mp hp)))⟩ :
          PlacedGate n)) =
      L.map fun p ↦ ⟨2, Gate.controlled (phaseGate (α * (2 ^ (p.1.1.1 + p.1.2.1 + 1) : ℕ))),
        wire2 p.1.1 p.1.2 p.2⟩ := by
    simp only [L, List.map_map]
    refine List.map_congr_left fun ⟨p, hp⟩ _ ↦ ?_
    simp [zGate_eq_phase]
  rw [hmapL, eval_controlledPhase_list L (fun q ↦ α * (2 ^ (q.1.1 + q.2.1 + 1) : ℕ))]
  rw [singleQubitLayer]
  simp_rw [zGate_eq_phase]
  rw [eval_phaseGate_list, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hsum1 : ((List.finRange n).map fun j : Fin n ↦
      α * (2 ^ (2 * j.1) : ℕ) * (bitNat (y j) : ℝ)).sum =
      α * ((∑ j : Fin n, 4 ^ (j : ℕ) * bitNat (y j) : ℕ) : ℝ) := by
    rw [← Fin.sum_univ_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h4 : (2 ^ (2 * j.1) : ℕ) = 4 ^ j.1 := by rw [pow_mul]; norm_num
    rw [h4]; push_cast; ring
  have hsum2 : (L.map fun p ↦
      α * (2 ^ (p.1.1.1 + p.1.2.1 + 1) : ℕ) *
        ((bitNat (y p.1.1) * bitNat (y p.1.2) : ℕ) : ℝ)).sum =
      α * ((∑ p ∈ strictPairs n,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2)) : ℕ) : ℝ) := by
    have hLmap : (L.map fun p ↦
        α * (2 ^ (p.1.1.1 + p.1.2.1 + 1) : ℕ) *
          ((bitNat (y p.1.1) * bitNat (y p.1.2) : ℕ) : ℝ)) =
        (strictPairsList n).map fun p ↦
          α * (2 ^ (p.1.1 + p.2.1 + 1) : ℕ) * ((bitNat (y p.1) * bitNat (y p.2) : ℕ) : ℝ) := by
      simp only [L, List.map_map, Function.comp_def]
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
    rw [hLmap, strictPairsList, list_map_sum_toList, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    push_cast; ring
  rw [hsum1, hsum2]
  have hsq : ((natOfBits y : ℝ) ^ 2) = ((natOfBits y ^ 2 : ℕ) : ℝ) := by push_cast; rfl
  rw [hsq, natOfBits_sq y, Nat.cast_add]
  push_cast
  ring

/-- Exact gate count of `quadraticPhaseOpCircuit n α`: `n + n(n-1)/2` gates (`n` single-qubit
`Z`-rotations and `n(n-1)/2` controlled `Z`-rotations). -/
theorem quadraticPhaseOpCircuit_length (n : ℕ) (α : ℝ) :
    (quadraticPhaseOpCircuit n α).length = n + n * (n - 1) / 2 := by
  simp only [quadraticPhaseOpCircuit, singleQubitLayer, List.length_append, List.length_map,
    List.length_finRange, List.length_attach, strictPairsList_length]

/-- Full quadratic phase state-preparation circuit (Figure 4, `main.tex:176`). -/
noncomputable def quadraticPhaseCircuit (n : ℕ) (α : ℝ) : Circuit n :=
  hadamardLayer n ++ quadraticPhaseOpCircuit n α

/-- Equation 8 (`d = 2`, Figure 4): `quadraticPhaseCircuit n α` prepares `polyPhaseState n α 2`
exact on `n` qubits with zero ancillas. -/
theorem quadraticPhaseCircuit_run (n : ℕ) (α : ℝ) :
    (quadraticPhaseCircuit n α).run (fun _ ↦ false) = polyPhaseState n α 2 := by
  ext d
  rw [quadraticPhaseCircuit, Circuit.run, Circuit.eval_append, quadraticPhaseOpCircuit_eval]
  change _ * ((hadamardLayer n).run (fun _ ↦ false)).ofLp d = _
  rw [hadamardLayer_run, polyPhaseState_apply]
  ring

/-- Equation 8 (`d = 2`, Figure 4) in `IsStatePreparation` form (`a_c = 0, a_p = 0, γ = 1`). -/
theorem quadraticPhaseCircuit_isStatePreparation (n : ℕ) (α : ℝ) :
    IsStatePreparation (a_c := 0) (a_p := 0)
      (castCircuit (Nat.zero_add n).symm (quadraticPhaseCircuit n α)) 1
      (polyPhaseState n α 2) :=
  isStatePreparation_of_run_eq (quadraticPhaseCircuit_run n α)

/-- Wire embedding of a finite subset `S : Finset (Fin n)` into `Fin n` via its sorted order. -/
def subsetWireEmb {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  (S.orderEmbOfFin rfl).toEmbedding

theorem range_subsetWireEmb {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    (∃ i : Fin S.card, subsetWireEmb S i = j) ↔ j ∈ S := by
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem S rfl i
  · intro hj
    have hmem : j ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hj
    exact hmem

/-- General degree-`d` diagonal monomial phase operator circuit (Section 3.2, Equation 8,
`main.tex:159, 173`): one multi-controlled phase gate per nonempty subset `S ⊆ Fin n` of size
`≤ d`. -/
noncomputable def polyPhaseOpCircuit (n : ℕ) (α : ℝ) (d : ℕ) : Circuit n :=
  ((boundedNonemptySubsets n d).toList).map fun S ↦
    ⟨S.card, multiControlledPhase S.card (α * (polyBinaryCoeff n d S : ℝ)), subsetWireEmb S⟩

/-- Exact gate count of `polyPhaseOpCircuit n α d`: `∑_{r=1}^{d} C(n, r)` multi-controlled
phase gates (`O(n^d)`, `main.tex:150`). -/
theorem polyPhaseOpCircuit_length (n : ℕ) (α : ℝ) (d : ℕ) :
    (polyPhaseOpCircuit n α d).length = ∑ r ∈ Finset.Icc 1 d, Nat.choose n r := by
  rw [polyPhaseOpCircuit, List.length_map, Finset.length_toList, card_boundedNonemptySubsets]

/-- Helper: evaluating a list of subset multi-controlled phase gates. -/
private theorem eval_subsetPhase_list {n : ℕ} (L : List (Finset (Fin n)))
    (θ : Finset (Fin n) → ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    (Circuit.eval (L.map fun S ↦
        ⟨S.card, multiControlledPhase S.card (θ S), subsetWireEmb S⟩) ψ).ofLp y =
      Complex.exp (Complex.I *
        ((L.map fun S ↦ θ S * (subsetBitProd S y : ℝ)).sum : ℂ)) * ψ.ofLp y := by
  induction L generalizing ψ with
  | nil => simp
  | cons S rest ih =>
    simp only [List.map_cons, Circuit.eval_cons, List.sum_cons, Complex.ofReal_add]
    rw [ih, eval_multiControlledPhase]
    have hall : (∀ i : Fin S.card, y (subsetWireEmb S i) = true) ↔ (∀ j ∈ S, y j = true) := by
      constructor
      · intro h j hj
        obtain ⟨i, rfl⟩ := (range_subsetWireEmb S j).mpr hj
        exact h i
      · intro h i
        exact h (subsetWireEmb S i) ((range_subsetWireEmb S _).mp ⟨i, rfl⟩)
    have hexp_S :
        (if ∀ i : Fin S.card, y (subsetWireEmb S i) = true then
          Complex.exp (Complex.I * (θ S : ℂ)) else 1) =
        Complex.exp (Complex.I * ((θ S * (subsetBitProd S y : ℝ) : ℝ) : ℂ)) := by
      rw [if_congr hall rfl rfl, subsetBitProd_apply]
      split_ifs <;> simp
    rw [hexp_S, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- General degree-`d` (`d ≥ 1`) diagonal polynomial phase operator: `polyPhaseOpCircuit n α d`
applies `∑_{x=0}^{2^n-1} e^{i α x^d} |x⟩⟨x|` to any initial state `ψ` (`main.tex:159, 173`). -/
theorem polyPhaseOpCircuit_eval (n : ℕ) (α : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((polyPhaseOpCircuit n α d).eval ψ).ofLp y =
      Complex.exp (Complex.I * ((α * ((natOfBits y : ℝ) ^ d) : ℝ) : ℂ)) * ψ.ofLp y := by
  rw [polyPhaseOpCircuit, eval_subsetPhase_list]
  congr 2
  have hsum : (((boundedNonemptySubsets n d).toList).map fun S ↦
      α * (polyBinaryCoeff n d S : ℝ) * (subsetBitProd S y : ℝ)).sum =
      α * ((natOfBits y : ℝ) ^ d) := by
    rw [list_map_sum_toList]
    have hpow : ((natOfBits y : ℝ) ^ d) = ((natOfBits y ^ d : ℕ) : ℝ) := by push_cast; rfl
    rw [hpow, natOfBits_pow_eq_sum hd y, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    push_cast
    ring
  rw [hsum]

/-- Full degree-`d` polynomial phase state-preparation circuit (Equation 8, `main.tex:159`). -/
noncomputable def polyPhaseCircuit (n : ℕ) (α : ℝ) (d : ℕ) : Circuit n :=
  hadamardLayer n ++ polyPhaseOpCircuit n α d

/-- Equation 8 (`main.tex:159`): for every `d ≥ 1`, `polyPhaseCircuit n α d` prepares
`polyPhaseState n α d` exact on `n` qubits with zero ancillas. -/
theorem polyPhaseCircuit_run (n : ℕ) (α : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    (polyPhaseCircuit n α d).run (fun _ ↦ false) = polyPhaseState n α d := by
  ext x
  rw [polyPhaseCircuit, Circuit.run, Circuit.eval_append, polyPhaseOpCircuit_eval n α hd]
  change _ * ((hadamardLayer n).run (fun _ ↦ false)).ofLp x = _
  rw [hadamardLayer_run, polyPhaseState_apply]
  ring

/-- Equation 8 (`main.tex:159`) in `IsStatePreparation` form (`a_c = 0, a_p = 0, γ = 1`). -/
theorem polyPhaseCircuit_isStatePreparation (n : ℕ) (α : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    IsStatePreparation (a_c := 0) (a_p := 0)
      (castCircuit (Nat.zero_add n).symm (polyPhaseCircuit n α d)) 1
      (polyPhaseState n α d) :=
  isStatePreparation_of_run_eq (polyPhaseCircuit_run n α hd)

/-! ### Section 1: LCU Sinusoid of Polynomial Phase (`main.tex:59`) -/

/-- Lift an embedding `Fin k ↪ Fin n` to `Fin (k + 1) ↪ Fin (1 + n)` by prepending control wire `0`
and shifting data wires by `1`. -/
def prependControlEmb {n k : ℕ} (e : Fin k ↪ Fin n) : Fin (k + 1) ↪ Fin (1 + n) where
  toFun := Fin.cons 0 (fun i ↦ Fin.natAdd 1 (e i))
  inj' := by
    intro i j
    revert j
    refine Fin.cases ?_ ?_ i
    · intro j
      refine Fin.cases (fun _ ↦ rfl) ?_ j
      intro j' hij
      simp only [Fin.cons_zero, Fin.cons_succ] at hij
      have := congrArg Fin.val hij
      dsimp at this; omega
    · intro i' j
      refine Fin.cases ?_ ?_ j
      · intro hij
        simp only [Fin.cons_zero, Fin.cons_succ] at hij
        have := congrArg Fin.val hij
        dsimp at this; omega
      · intro j' hij
        simp only [Fin.cons_succ] at hij
        have hval : (e i' : ℕ) = (e j' : ℕ) := by
          have := congrArg Fin.val hij; dsimp at this; omega
        exact congrArg Fin.succ (e.injective (Fin.ext hval))

/-- Controlled degree-`d` polynomial-phase operator on `1 + n` qubits (control on wire `0`, data on
wires `1..n`): applies `e^{i α x^d}` when wire `0` is `true`, identity when wire `0` is `false`. -/
noncomputable def ctrlPolyPhaseOpCircuit (n : ℕ) (α : ℝ) (d : ℕ) : Circuit (1 + n) :=
  ((boundedNonemptySubsets n d).toList).map fun S ↦
    ⟨S.card + 1, multiControlledPhase (S.card + 1) (α * (polyBinaryCoeff n d S : ℝ)),
      prependControlEmb (subsetWireEmb S)⟩

/-- Helper: action of a list of wire-0-controlled subset phase gates. -/
private theorem eval_ctrlSubsetPhase_list {n : ℕ} (L : List (Finset (Fin n)))
    (θ : Finset (Fin n) → ℝ) (ψ : Qubits (1 + n)) (y : Fin (1 + n) → Bool) :
    (Circuit.eval (L.map fun S ↦
        ⟨S.card + 1, multiControlledPhase (S.card + 1) (θ S),
          prependControlEmb (subsetWireEmb S)⟩) ψ).ofLp y =
      (if y 0 = true then
        Complex.exp (Complex.I *
          ((L.map fun S ↦ θ S * (subsetBitProd S (fun j ↦ y (Fin.natAdd 1 j)) : ℝ)).sum : ℂ))
      else 1) * ψ.ofLp y := by
  induction L generalizing ψ with
  | nil => simp
  | cons S rest ih =>
    simp only [List.map_cons, Circuit.eval_cons, List.sum_cons, Complex.ofReal_add]
    rw [ih, eval_multiControlledPhase]
    have hall : (∀ i : Fin (S.card + 1), y (prependControlEmb (subsetWireEmb S) i) = true) ↔
        (y 0 = true ∧ ∀ j ∈ S, y (Fin.natAdd 1 j) = true) := by
      constructor
      · intro h
        refine ⟨h 0, fun j hj ↦ ?_⟩
        obtain ⟨i, rfl⟩ := (range_subsetWireEmb S j).mpr hj
        exact h i.succ
      · rintro ⟨h0, hS⟩ i
        refine Fin.cases h0 ?_ i
        intro i'
        exact hS (subsetWireEmb S i') ((range_subsetWireEmb S _).mp ⟨i', rfl⟩)
    rw [if_congr hall rfl rfl]
    cases hy0 : y 0
    · simp
    · simp only [↓reduceIte, true_and]
      have hexp_S :
          (if ∀ j ∈ S, y (Fin.natAdd 1 j) = true then Complex.exp (Complex.I * (θ S : ℂ)) else 1) =
          Complex.exp (Complex.I *
            ((θ S * (subsetBitProd S (fun j ↦ y (Fin.natAdd 1 j)) : ℝ) : ℝ) : ℂ)) := by
        rw [subsetBitProd_apply]
        split_ifs <;> simp
      rw [hexp_S, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- Action of `ctrlPolyPhaseOpCircuit n α d`: multiplies `|1, x⟩` by `e^{i α x^d}` and fixes
`|0, x⟩`. -/
theorem ctrlPolyPhaseOpCircuit_eval (n : ℕ) (α : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (ψ : Qubits (1 + n)) (y : Fin (1 + n) → Bool) :
    ((ctrlPolyPhaseOpCircuit n α d).eval ψ).ofLp y =
      (if y 0 = true then
        Complex.exp (Complex.I * ((α * ((natOfBits (fun j ↦ y (Fin.natAdd 1 j)) : ℝ) ^ d) : ℝ) : ℂ))
      else 1) * ψ.ofLp y := by
  rw [ctrlPolyPhaseOpCircuit, eval_ctrlSubsetPhase_list]
  congr 1
  split_ifs
  · congr 2
    have hsum : (((boundedNonemptySubsets n d).toList).map fun S ↦
        α * (polyBinaryCoeff n d S : ℝ) *
          (subsetBitProd S (fun j ↦ y (Fin.natAdd 1 j)) : ℝ)).sum =
        α * ((natOfBits (fun j ↦ y (Fin.natAdd 1 j)) : ℝ) ^ d) := by
      rw [list_map_sum_toList]
      have hpow : ((natOfBits (fun j ↦ y (Fin.natAdd 1 j)) : ℝ) ^ d) =
          ((natOfBits (fun j ↦ y (Fin.natAdd 1 j)) ^ d : ℕ) : ℝ) := by push_cast; rfl
      rw [hpow, natOfBits_pow_eq_sum hd, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      push_cast; ring
    rw [hsum]
  · rfl

/-- One-ancilla LCU circuit combining `U_d(α)` and `U_d(-α)` to prepare sinusoids of polynomial
phase `cos(α x^d)` (ancilla `|0⟩`) and `i sin(α x^d)` (ancilla `|1⟩`) (Section 1, `main.tex:59`). -/
noncomputable def lcuSinusoidCircuit (n : ℕ) (α : ℝ) (d : ℕ) : Circuit (1 + n) :=
  hadamardLayer (1 + n) ++
    [placeSingle (0 : Fin (1 + n)) Gate.not] ++
    ctrlPolyPhaseOpCircuit n α d ++
    [placeSingle (0 : Fin (1 + n)) Gate.not] ++
    ctrlPolyPhaseOpCircuit n (-α) d ++
    [placeSingle (0 : Fin (1 + n)) Gate.hadamard]

/-- Exact amplitudes of the 1-ancilla LCU sinusoidal polynomial-phase circuit (`main.tex:59`):
post-selecting ancilla wire `0` on `|0⟩` produces `2^{-n/2} cos(α x^d)`, and on `|1⟩` produces
`2^{-n/2} i sin(α x^d)`. -/
theorem lcuSinusoidCircuit_run (n : ℕ) (α : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (b : Bool) (x : Fin n → Bool) :
    ((lcuSinusoidCircuit n α d).run (fun _ ↦ false)).ofLp (Fin.append (fun _ : Fin 1 ↦ b) x) =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
        if b = false then (Real.cos (α * (natOfBits x : ℝ) ^ d) : ℂ)
        else Complex.I * (Real.sin (α * (natOfBits x : ℝ) ^ d) : ℂ) := by
  rw [lcuSinusoidCircuit, Circuit.run]
  simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placeSingle]
  have hnot_eval : ∀ (ψ : Qubits (1 + n)) (z : Fin (1 + n) → Bool),
      ((placeSingle (0 : Fin (1 + n)) Gate.not).eval ψ).ofLp z =
        ψ.ofLp (Function.update z 0 (!z 0)) := by
    intro ψ z
    rw [eval_placeSingle]
    have hnot : ∀ a c : Bool,
        (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) (fun _ ↦ c) =
          if a = !c then 1 else 0 := by
      intro a c
      dsimp only [Gate.not, Gate.ofInvolutive]
      rw [Gate.ofPerm_apply]
      have heq : ((fun _ : Fin 1 ↦ a) = fun _ ↦ !c) ↔ a = !c :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      exact if_congr heq rfl rfl
    rw [hnot, hnot]
    cases hz : z 0 <;> simp
  simp only [ctrlPolyPhaseOpCircuit_eval n (-α) hd, hnot_eval, ctrlPolyPhaseOpCircuit_eval n α hd]
  have hdata_upd : ∀ c : Bool,
      (fun j : Fin n ↦ Function.update (Fin.append (fun _ : Fin 1 ↦ b) x) 0 c (Fin.natAdd 1 j)) =
        x := by
    intro c
    ext j
    have hne : (Fin.natAdd 1 j : Fin (1 + n)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne, Fin.append_right]
  have hdata_upd2 : ∀ c : Bool,
      (fun j : Fin n ↦
        Function.update (Function.update (Fin.append (fun _ : Fin 1 ↦ b) x) 0 c) 0 (!c)
          (Fin.natAdd 1 j)) = x := by
    intro c
    ext j
    have hne : (Fin.natAdd 1 j : Fin (1 + n)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne, Function.update_of_ne hne, Fin.append_right]
  have happ0 : Fin.append (fun _ : Fin 1 ↦ b) x (0 : Fin (1 + n)) = b := by
    have h0 : (0 : Fin (1 + n)) = Fin.castAdd n (0 : Fin 1) := Fin.ext rfl
    rw [h0, Fin.append_left]
  simp only [Function.update_self, Function.update_idem, hdata_upd, happ0,
    Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, one_mul]
  change _ * (_ * ((hadamardLayer (1 + n)).run (fun _ ↦ false)).ofLp _) +
    _ * (_ * ((hadamardLayer (1 + n)).run (fun _ ↦ false)).ofLp _) = _
  rw [hadamardLayer_run, hadamardLayer_run, Gate.hadamard_apply, Gate.hadamard_apply]
  have hsqrt_split : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (1 + n) : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) / 2 := by
    norm_cast
    rw [pow_add, pow_one]
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [h2]
    nlinarith
  set θ : ℝ := α * (natOfBits x : ℝ) ^ d
  have hneg_θ : ((-α * (natOfBits x : ℝ) ^ d : ℝ) : ℂ) = -(θ : ℂ) := by
    simp [θ]
  rw [hneg_θ]
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1; ring_nf
  have hsin : Complex.I * (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  cases b
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, hcos]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (θ : ℂ)) * (((Real.sqrt (2 ^ (1 + n) : ℝ))⁻¹ : ℝ) : ℂ)) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * -(θ : ℂ)) * (((Real.sqrt (2 ^ (1 + n) : ℝ))⁻¹ : ℝ) : ℂ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (1 + n) : ℝ))⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) := by
          rw [mul_neg]; ring
      _ = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2) := by
          rw [hsqrt_split]; ring
  · simp only [Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      one_mul, hsin]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (θ : ℂ)) * (((Real.sqrt (2 ^ (1 + n) : ℝ))⁻¹ : ℝ) : ℂ)) +
          (-1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * -(θ : ℂ)) * (((Real.sqrt (2 ^ (1 + n) : ℝ))⁻¹ : ℝ) : ℂ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (1 + n) : ℝ))⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) := by
          rw [mul_neg]; ring
      _ = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
            ((Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) / 2) := by
          rw [hsqrt_split]; ring

/-! ### Section 3.3: Exponential and Stretched-Exponential State-Preparation (Equations 10–11) -/

/-- Real exponential state-preparation circuit `A_{n-1} ⊗ ... ⊗ A_0` (Figure 5, Equation 11,
`main.tex:192`). -/
noncomputable def expStateCircuit (n : ℕ) (α : ℝ) : Circuit n :=
  singleQubitLayer (fun j ↦ aGate α j.1)

/-- Repaired Equation 11 (`main.tex:192`):
`A_{n-1} ⊗ ... ⊗ A_0 |0...0⟩ = (∏_{k=1}^n (1 + α^(2^k))^{-1/2}) ∑_{x=0}^{2^n-1} α^x |x⟩`
(with exponent `2^k`, correcting the printed `2k` in `main.tex:192`). -/
theorem expStateCircuit_run (n : ℕ) (α : ℝ) (x : Fin n → Bool) :
    ((expStateCircuit n α).run (fun _ ↦ false)).ofLp x =
      (((∏ k ∈ Finset.Icc 1 n, (Real.sqrt (1 + α ^ (2 ^ k)))⁻¹) * α ^ natOfBits x : ℝ) : ℂ) := by
  rw [expStateCircuit, eval_singleQubitLayer_ket_false]
  have hterm : ∀ j : Fin n,
      (aGate α j.1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x j) (fun _ ↦ false) =
        (((Real.sqrt (1 + α ^ (2 ^ (j.1 + 1))))⁻¹ : ℝ) : ℂ) *
          ((α ^ (2 ^ j.1 * bitNat (x j)) : ℝ) : ℂ) := by
    intro j
    rw [aGate_apply]
    cases hx : x j <;> simp
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hprod1 : (∏ j : Fin n, (((Real.sqrt (1 + α ^ (2 ^ (j.1 + 1))))⁻¹ : ℝ) : ℂ)) =
      (((∏ k ∈ Finset.Icc 1 n, (Real.sqrt (1 + α ^ (2 ^ k)))⁻¹ : ℝ) : ℂ)) := by
    norm_cast
    refine Finset.prod_nbij (fun j : Fin n ↦ j.1 + 1) ?_ ?_ ?_ ?_
    · intro j _
      simp only [mem_Icc]
      omega
    · intro a _ b _ h
      dsimp at h
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_coe, mem_Icc] at hk
      exact ⟨⟨k - 1, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro j _; rfl
  have hprod2 : (∏ j : Fin n, ((α ^ (2 ^ j.1 * bitNat (x j)) : ℝ) : ℂ)) =
      ((α ^ natOfBits x : ℝ) : ℂ) := by
    norm_cast
    exact (pow_natOfBits α x).symm
  rw [hprod1, hprod2, Complex.ofReal_mul]

/-- Equation 10 & repaired Equation 11: `expStateCircuit n α` prepares `expState n α` exact on
`n` qubits with zero ancillas. -/
theorem expStateCircuit_run_eq (n : ℕ) (α : ℝ) :
    (expStateCircuit n α).run (fun _ ↦ false) = expState n α := by
  ext x
  rw [expStateCircuit_run, expState_apply]
  congr 1
  congr 1
  rw [expStateNormSq_eq_prod]
  have hnonneg : ∀ j : Fin n, 0 ≤ 1 + α ^ (2 ^ (j.1 + 1)) := by
    intro j
    have hsq : 0 ≤ α ^ (2 ^ (j.1 + 1)) := by
      rw [pow_succ, pow_mul]; exact sq_nonneg _
    linarith
  rw [Real.sqrt_prod (univ : Finset (Fin n)) (fun j _ ↦ hnonneg j), ← Finset.prod_inv_distrib]
  symm
  refine Finset.prod_nbij (fun j : Fin n ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _; simp only [mem_Icc]; omega
  · intro a _ b _ h; dsimp at h; exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_coe, mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro j _; rfl

/-- Equation 10 & repaired Equation 11 in `IsStatePreparation` form (`a_c = 0, a_p = 0, γ = 1`). -/
theorem expStateCircuit_isStatePreparation (n : ℕ) (α : ℝ) :
    IsStatePreparation (a_c := 0) (a_p := 0)
      (castCircuit (Nat.zero_add n).symm (expStateCircuit n α)) 1 (expState n α) :=
  isStatePreparation_of_run_eq (expStateCircuit_run_eq n α)

/-- Counterexample to the literal normalization prefactor `∏_{k=1}^n (1 + α^(2k))^{-1/2}` printed
in Equation 11 (`main.tex:192`) at `n = 3, α = 1/2` (which satisfies `0 < α < 1`): the true
`|000⟩` amplitude of `A_2 ⊗ A_1 ⊗ A_0 |000⟩` is `((1 + 1/4)(1 + 1/16)(1 + 1/256))^{-1/2}`, which
strictly differs from `((1 + 1/4)(1 + 1/16)(1 + 1/64))^{-1/2}`. -/
theorem expState_paper_norm_ne :
    (0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
      ((expStateCircuit 3 (1 / 2 : ℝ)).run (fun _ ↦ false)).ofLp (fun _ ↦ false) ≠
        (((∏ k ∈ Finset.Icc 1 3, (Real.sqrt (1 + (1 / 2 : ℝ) ^ (2 * k)))⁻¹ : ℝ) : ℂ)) := by
  refine ⟨by norm_num, by norm_num, fun h ↦ ?_⟩
  rw [expStateCircuit_run, natOfBits_all_false, pow_zero, mul_one] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hre
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hIcc] at hsq
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton,
    mul_pow, inv_pow] at hsq
  repeat rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Unnormalized degree-`d` stretched-exponential state `∑_{x=0}^{2^n-1} α^{x^d} |x⟩`
(`main.tex:59, 128, 150`). -/
noncomputable def stretchedExpUnnorm (n : ℕ) (α : ℝ) (d : ℕ) : Qubits n :=
  WithLp.toLp 2 fun x ↦ ((α ^ (natOfBits x ^ d) : ℝ) : ℂ)

theorem stretchedExpUnnorm_norm_sq_pos (n : ℕ) (α : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    0 < ‖stretchedExpUnnorm n α d‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
  simp [stretchedExpUnnorm, natOfBits_all_false, zero_pow (by omega : d ≠ 0)]

/-- Normalized degree-`d` stretched-exponential state `∝ ∑_{x=0}^{2^n-1} α^{x^d} |x⟩`. -/
noncomputable def stretchedExpState (n : ℕ) (α : ℝ) (d : ℕ) : Qubits n :=
  ((‖stretchedExpUnnorm n α d‖⁻¹ : ℝ) : ℂ) • stretchedExpUnnorm n α d

theorem norm_stretchedExpState (n : ℕ) (α : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ‖stretchedExpState n α d‖ = 1 := by
  have hpos : 0 < ‖stretchedExpUnnorm n α d‖ := by
    nlinarith [stretchedExpUnnorm_norm_sq_pos n α hd, norm_nonneg (stretchedExpUnnorm n α d)]
  rw [stretchedExpState, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Number of persistent ancillas for the stretched-exponential circuit: one per nonempty subset
of `Fin n` of cardinality `≤ d`. -/
def stretchedExpAncillas (n d : ℕ) : ℕ :=
  (boundedNonemptySubsets n d).card

/-- Block-encoding gate list for the stretched-exponential window `∑_x α^{x^d} |x⟩⟨x|`. -/
noncomputable def stretchedExpSpecs (n : ℕ) (α : ℝ) (d : ℕ) :
    List (BlockGateSpec (stretchedExpAncillas n d) n) :=
  let L := (boundedNonemptySubsets n d).toList
  (List.finRange (stretchedExpAncillas n d)).map fun (i : Fin (stretchedExpAncillas n d)) ↦
    have hi : i.1 < L.length := by
      rw [Finset.length_toList]; exact i.2
    let S := L[i.1]'hi
    ⟨S.card, subsetWireEmb S, bGateOfCos (α ^ polyBinaryCoeff n d S), i⟩

/-- Full stretched-exponential state-preparation circuit on `stretchedExpAncillas n d + n`
qubits (`main.tex:59, 128, 150`). -/
noncomputable def stretchedExpCircuit (n : ℕ) (α : ℝ) (d : ℕ) :
    Circuit (stretchedExpAncillas n d + n) :=
  dataHadamardLayer (stretchedExpAncillas n d) n ++ blockCircuit (stretchedExpSpecs n α d)

/-- Stretched-exponential state-preparation theorem (`main.tex:59, 128, 150`): for `|α| ≤ 1` and
`d ≥ 1`, `stretchedExpCircuit n α d` prepares `stretchedExpState n α d` with subnormalization
`γ = 2^{-n/2} ‖stretchedExpUnnorm n α d‖`. -/
theorem stretchedExpCircuit_isStatePreparation (n : ℕ) {α : ℝ} (hα : |α| ≤ 1)
    {d : ℕ} (hd : 1 ≤ d) :
    IsStatePreparation (a_c := 0) (a_p := stretchedExpAncillas n d)
      (stretchedExpCircuit n α d)
      ((((Real.sqrt (2 ^ n : ℝ))⁻¹ * ‖stretchedExpUnnorm n α d‖ : ℝ) : ℂ))
      (stretchedExpState n α d) := by
  let a := stretchedExpAncillas n d
  refine isStatePreparation_of_postselect (norm_stretchedExpState n α hd)
    (fun y hy ↦ absurd (Subsingleton.elim _ _) hy) fun x ↦ ?_
  rw [joinRegister_zero_clean, stretchedExpCircuit, Circuit.run, Circuit.eval_append]
  let ψ_had := (dataHadamardLayer a n).run (fun _ ↦ false)
  have hnd_anc : ((stretchedExpSpecs n α d).map BlockGateSpec.anc).Nodup := by
    have heq : (stretchedExpSpecs n α d).map BlockGateSpec.anc = List.finRange a := by
      dsimp only [a]
      simp [stretchedExpSpecs, List.map_map, Function.comp_def]
    rw [heq]
    exact List.nodup_finRange a
  have hzero_had : ∀ s ∈ stretchedExpSpecs n α d, ∀ z : Fin (a + n) → Bool,
      z (Fin.castAdd n s.anc) = true → ψ_had.ofLp z = 0 := by
    intro s _ z hz
    dsimp only [ψ_had]
    rw [dataHadamardLayer_run]
    have hnc : ¬∀ i : Fin a, z (Fin.castAdd n i) = false := by
      push Not; exact ⟨s.anc, by simp [hz]⟩
    simp only [eq_false hnc, ↓reduceIte]
  have hy_anc : ∀ s ∈ stretchedExpSpecs n α d,
      (Fin.append (fun _ : Fin a ↦ false) x) (Fin.castAdd n s.anc) = false := by
    intro s _; exact Fin.append_left _ _ s.anc
  change ((blockCircuit (stretchedExpSpecs n α d)).eval ψ_had).ofLp
      (Fin.append (fun _ : Fin a ↦ false) x) = _
  rw [eval_blockCircuit_of_fresh_ancillas _ hnd_anc ψ_had hzero_had _ hy_anc]
  have hall_anc : ∀ i : Fin a, (Fin.append (fun _ : Fin a ↦ false) x) (Fin.castAdd n i) = false :=
    fun i ↦ Fin.append_left _ _ i
  dsimp only [ψ_had]
  rw [dataHadamardLayer_run]
  simp only [eq_true hall_anc, ↓reduceIte]
  have hprod_eq : ((stretchedExpSpecs n α d).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin a ↦ false) x) (Fin.natAdd a (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1).prod = ((α ^ (natOfBits x ^ d) : ℝ) : ℂ) := by
    let L := (boundedNonemptySubsets n d).toList
    have hLlen : L.length = a := Finset.length_toList _
    have hmap_eq : ((stretchedExpSpecs n α d).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) x) (Fin.natAdd a (s.ctrl i)) = true then
          (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1) =
        L.map (fun S ↦ ((α ^ (polyBinaryCoeff n d S * subsetBitProd S x) : ℝ) : ℂ)) := by
      rw [stretchedExpSpecs, List.map_map]
      refine List.ext_getElem (by simp [hLlen, a]) fun idx h1 h2 ↦ ?_
      have h2' : idx < L.length := by simpa using h2
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.val_cast]
      have hctrl_iff :
          (∀ i : Fin (L[idx]'h2').card,
            (Fin.append (fun _ : Fin a ↦ false) x)
              (Fin.natAdd a (subsetWireEmb (L[idx]'h2') i)) = true) ↔
          (∀ j ∈ L[idx]'h2', x j = true) := by
        constructor
        · intro h j hj
          obtain ⟨i, rfl⟩ := (range_subsetWireEmb (L[idx]'h2') j).mpr hj
          have hi := h i
          rwa [Fin.append_right] at hi
        · intro h i
          rw [Fin.append_right]
          exact h _ ((range_subsetWireEmb (L[idx]'h2') _).mp ⟨i, rfl⟩)
      have hc : |α ^ polyBinaryCoeff n d (L[idx]'h2')| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg α) hα
      rw [bGateOfCos_apply hc, if_congr hctrl_iff rfl rfl, subsetBitProd_apply]
      simp only [↓reduceIte]
      split_ifs <;> simp
    rw [hmap_eq]
    have hprod_fin :
        (L.map fun S ↦ ((α ^ (polyBinaryCoeff n d S * subsetBitProd S x) : ℝ) : ℂ)).prod =
        ∏ S ∈ boundedNonemptySubsets n d,
          ((α ^ (polyBinaryCoeff n d S * subsetBitProd S x) : ℝ) : ℂ) :=
      list_map_prod_toList (boundedNonemptySubsets n d) _
    rw [hprod_fin]
    norm_cast
    rw [Finset.prod_pow_eq_pow_sum, ← natOfBits_pow_eq_sum hd x]
  rw [hprod_eq]
  have hnorm_pos : 0 < ‖stretchedExpUnnorm n α d‖ := by
    nlinarith [stretchedExpUnnorm_norm_sq_pos n α hd, norm_nonneg (stretchedExpUnnorm n α d)]
  simp only [stretchedExpState, stretchedExpUnnorm, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  have hcancel : (‖stretchedExpUnnorm n α d‖ : ℂ) * ((‖stretchedExpUnnorm n α d‖⁻¹ : ℝ) : ℂ) =
    1 := by
    exact_mod_cast mul_inv_cancel₀ hnorm_pos.ne'
  calc ((α ^ (natOfBits x ^ d) : ℝ) : ℂ) * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)
      = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          ((‖stretchedExpUnnorm n α d‖ : ℂ) * ((‖stretchedExpUnnorm n α d‖⁻¹ : ℝ) : ℂ)) *
          ((α ^ (natOfBits x ^ d) : ℝ) : ℂ) := by rw [hcancel, mul_one]; ring
    _ = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (‖stretchedExpUnnorm n α d‖ : ℂ) *
          (((‖stretchedExpUnnorm n α d‖⁻¹ : ℝ) : ℂ) * ((α ^ (natOfBits x ^ d) : ℝ) : ℂ)) := by ring

attribute [nolint defsWithUnderscore] placeSingle singleQubitLayer hadamardLayer dataHadamardLayer
  BlockGateSpec.arity BlockGateSpec.ctrl BlockGateSpec.gate BlockGateSpec.anc
  BlockGateSpec.wires BlockGateSpec.toPlacedGate blockCircuit linearPhaseOpCircuit
  linearPhaseCircuit strictPairsList quadraticPhaseOpCircuit quadraticPhaseCircuit subsetWireEmb
  polyPhaseOpCircuit polyPhaseCircuit prependControlEmb ctrlPolyPhaseOpCircuit
  lcuSinusoidCircuit expStateCircuit stretchedExpUnnorm stretchedExpState stretchedExpAncillas
  stretchedExpSpecs stretchedExpCircuit

end Papers.arxiv_2508_03987
