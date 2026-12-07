module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, "A mathematical model for a
universal digital quantum computer with an application to the Grover-Rudolph algorithm",
arXiv:2503.13388 (v5), https://arxiv.org/abs/2503.13388. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2503_13388.ControlledQuantumGates
public import Papers.arxiv_2503_13388.GroverRudolphDensities

/-!
# Grover--Rudolph Quantum Circuit Synthesis and Concrete 3-Qubit Applications

Formalization of Section 4 (`The Grover-Rudolph Algorithm`: Theorem 4.1
`\label{theorem:Grover-Rudolph}`, Section 4.2 Theorem 4.3 `\label{theorem:Grover-RudolphX}` and its
inductive stage synthesis on lines 1444--1527, Section 4.3 powers-of-two circuit on lines
1530--1596, and Section 4.4 numerical tent-density circuit and Figure `fig:quantikz-circuit` on
lines 1601--1714) of Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, *"A
mathematical model for a universal digital quantum computer with an application to the
Grover-Rudolph algorithm"* (`arXiv:2503.13388v5`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- **Inductive Grover--Rudolph stage & circuit synthesis (Section 4.2, lines 1444--1527)**:
  - `groverStageGates`, `groverStageGates_length`, `groverStageGates_comm`,
    `groverCircuitGates`, `groverCircuitGates_length`.
  - `wireEmbedding_mulVec_ketBits`, `groverStage_mulVec_ketBits`, `groverPartialState`,
    `groverStage_mulVec_groverPartialState`, `groverCircuit_mulVec_ketBasis_zero`.
- **Quantum circuit length $2^n - 1$ and Theorems 4.3 & 4.1**:
  - `isQuantumCircuit_groverCircuitGates_reflRot`,
    `isQuantumCircuit_groverCircuitGates_rot_of_mem_Ioc`,
    `rotUnitary_zero_not_isQuantumCircuit`.
  - `grover_rudolph_trig_circuit`,
    `grover_rudolph_trig_circuit_rot_of_mem_Ioc`, `grover_rudolph_trig_circuit_rot_le`.
  - `grover_rudolph`, `grover_rudolph_canonicalUDQC`,
    `grover_rudolph_rot_of_mem_Ioc`, `grover_rudolph_rot_le`,
    `grover_rudolph_degenerate_udqc_counterexample`.
- **Section 4.3 & Section 4.4 3-qubit circuit constructions**:
  - `powersOfTwoCircuitGates`, `powersOfTwo_repaired_circuit`,
    `powersOfTwoLiteralCircuitGates`, `powersOfTwo_literal_circuit_counterexample`.
  - `tentCircuitGates`, `tentCircuitGates_eq_explicit` (Figure `fig:quantikz-circuit`),
    `tentDensity_grover_rudolph_circuit`, `tentDensity_initialState_law_ne`.

## Source correspondence

`article_v5.tex` (`arXiv:2503.13388v5`):
- Theorem 4.1 (`\label{theorem:Grover-Rudolph}`, lines 1072--1081): `grover_rudolph`,
  `grover_rudolph_canonicalUDQC`, `grover_rudolph_rot_of_mem_Ioc`, `grover_rudolph_rot_le`.
- Theorem 4.3 (`\label{theorem:Grover-RudolphX}`, lines 1286--1293, proof on lines 1444--1527):
  `grover_rudolph_trig_circuit`, `groverCircuit_mulVec_ketBasis_zero`.
- Section 4.3 (lines 1530--1596): `powersOfTwo_repaired_circuit`,
  `powersOfTwo_literal_circuit_counterexample`.
- Section 4.4 & Figure `fig:quantikz-circuit` (lines 1601--1714): `tentCircuitGates_eq_explicit`,
  `tentDensity_grover_rudolph_circuit`.

## Formalization Notes

1. **Computational-basis non-degeneracy in Theorems 4.1 & 4.3**: if the UDQC observable is
   degenerate (e.g., $A_0 = I_2$), the output law concentrates mass $1$ at $\lambda = 1$ for every
   unitary $U$, refuting uniform dyadic laws (`grover_rudolph_degenerate_udqc_counterexample`).
2. **Exact circuit length $N - 1$ when rotation angles vanish** (lines 1020--1028 & 1526): because
   the paper's `IsQuantumCircuit` definition forbids $I_N$ gates and $\mathsf{R}(0) = I_2$ (as
   used on line 1571 to drop $\theta_1 = 0$), raw $\mathsf{R}(\theta)$ lists reduce to length
   $< 2^n - 1$ when any angle is $0$ (`rotUnitary_zero_not_isQuantumCircuit`), whereas replacing
   $\mathsf{R}(\alpha)$ by the Householder reflection $\widetilde{\mathsf{R}}(\alpha)$ preserves
   action on $\ket{0}$ and achieves exact circuit length $2^n - 1$ for all angle families
   (`isQuantumCircuit_groverCircuitGates_reflRot`).
3. **Powers-of-two circuit parameters** (line 1593): substituting line 1593's literal angles
   $\theta = \pi / 6$ and $\theta_0 = \pi / 2$ yields probability $0 \ne 1 / 3$ at $k = 1$
   (`powersOfTwo_literal_circuit_counterexample`), whereas the exact Grover--Rudolph angles
   $\theta = \arccos\sqrt{2 / 3}$ and $\theta_0 = \pi / 4$ give a 4-gate quantum circuit preparing
   $\frac{1}{\sqrt{3}}(\ket{100} + \ket{010} + \ket{001})$ (`powersOfTwo_repaired_circuit`).
4. **Output-state subscript in Section 4.4** (line 1621): line 1621 writes $\mathbb{P}_{\rho_0}$ in
   place of $\mathbb{P}_{\mathcal{N}_{\rho_0}(\mathsf{U})}$ (`tentDensity_initialState_law_ne`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2503_13388

/-! ### 1. Grover--Rudolph stage and circuit gate lists -/

/-- Elementary quantum gates at stage target wire `j : Fin n` ($2^{n - 1 - j}$ gates controlled by
suffixes $w \in \mathbb{Z}_2^{n - 1 - j}$), parameterized by single-qubit family `g`. -/
noncomputable def groverStageGates (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) (n : ℕ) (j : Fin n)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) : List (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :=
  (List.finRange (2 ^ (n - 1 - j.val))).map fun m =>
    prefixControlGateEmbedding j (binaryEquiv (n - 1 - j.val) m)
      (g (θ (binaryEquiv (n - 1 - j.val) m)))

@[simp]
theorem groverStageGates_length (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) (n : ℕ) (j : Fin n)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    (groverStageGates g n j θ).length = 2 ^ (n - 1 - j.val) := by
  simp [groverStageGates]

/-- All elementary gates within the same stage `j` commute pairwise. -/
theorem groverStageGates_comm (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) (n : ℕ) (j : Fin n)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) {g₁ g₂ : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ}
    (hg₁ : g₁ ∈ groverStageGates g n j θ) (hg₂ : g₂ ∈ groverStageGates g n j θ) :
    g₁ * g₂ = g₂ * g₁ := by
  simp only [groverStageGates, List.mem_map, List.mem_finRange, true_and] at hg₁ hg₂
  obtain ⟨m₁, rfl⟩ := hg₁
  obtain ⟨m₂, rfl⟩ := hg₂
  by_cases hm : m₁ = m₂
  · subst hm; rfl
  · have hw : binaryEquiv (n - 1 - j.val) m₁ ≠ binaryEquiv (n - 1 - j.val) m₂ :=
      (binaryEquiv _).injective.ne hm
    exact Subtype.ext (by simp [prefixControlGateMat_mul_comm_of_ne j hw])

/-- Complete Grover--Rudolph gate list `[U_{2^n - 1}, …, U_1]` ordered from stage $j = 0$
($\mathsf{U}_n$) on the left to stage $j = n - 1$ ($\mathsf{U}_1$) on the right so
`.prod = U_n ⋯ U_1`. -/
noncomputable def groverCircuitGates (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) (n : ℕ)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) : List (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :=
  (List.finRange n).flatMap fun j => groverStageGates g n j θ

theorem groverCircuitGates_def (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) (n : ℕ)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    groverCircuitGates g n θ = (List.finRange n).flatMap fun j => groverStageGates g n j θ := by
  rfl

private lemma sum_stage_lengths :
    ∀ n : ℕ, ((List.finRange n).map fun j : Fin n => 2 ^ (n - 1 - j.val)).sum = 2 ^ n - 1
  | 0 => rfl
  | n + 1 => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    have hmap : ((fun j : Fin (n + 1) => 2 ^ (n + 1 - 1 - j.val)) ∘ Fin.succ) =
        fun i : Fin n => 2 ^ (n - 1 - i.val) := by
      ext i; dsimp; congr 1; omega
    rw [hmap, sum_stage_lengths n]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Nat.pow_succ]
    omega

/-- The Grover--Rudolph gate list on $n$ qubits contains exactly $2^n - 1$ gates. -/
@[simp]
theorem groverCircuitGates_length (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) (n : ℕ)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    (groverCircuitGates g n θ).length = 2 ^ n - 1 := by
  rw [groverCircuitGates_def, List.length_flatMap]
  simpa [groverStageGates_length] using sum_stage_lengths n

theorem mem_groverCircuitGates_elementaryQuantumGates (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ)
    (n : ℕ) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    {G : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ} (hG : G ∈ groverCircuitGates g n θ) :
    G ∈ elementaryQuantumGates (2 ^ n) := by
  simp only [groverCircuitGates_def, List.mem_flatMap, List.mem_finRange, true_and,
    groverStageGates, List.mem_map] at hG
  obtain ⟨j, m, rfl⟩ := hG
  exact prefixControlGateEmbedding_mem_elementaryQuantumGates j _ _

/-! ### 2. Inductive state-vector evolution across stages -/

@[simp]
theorem bitSuffix_update_self {n : ℕ} (u : Fin n → Fin 2) (j : Fin n) (b : Fin 2) :
    bitSuffix (Function.update u j b) j = bitSuffix u j := by
  ext i
  rw [bitSuffix_apply, bitSuffix_apply, Function.update_of_ne]
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

/-- Action of a single-wire gate $w_j^{(n)}(V)$ on a computational basis vector $\ket{u}$. -/
theorem wireEmbedding_mulVec_ketBits {n : ℕ} (j : Fin n) (V : Matrix.unitaryGroup (Fin 2) ℂ)
    (u : Fin n → Fin 2) :
    (wireEmbedding n j V).1 *ᵥ ketBits u =
      (V.1 0 (u j)) • ketBits (Function.update u j 0) +
        (V.1 1 (u j)) • ketBits (Function.update u j 1) := by
  rw [wireEmbedding_apply, coe_qubitTensorUnitary, qubitTensorMat_mulVec_ketBits]
  ext k
  simp only [qubitTensorVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketBits_apply]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  by_cases hrest : ∀ i : Fin n, i ≠ j → binaryEquiv n k i = u i
  · have hp : (∏ i ∈ Finset.univ.erase j,
        ((Function.update (1 : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) j V i).1 *ᵥ ketBit (u i))
          (binaryEquiv n k i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [Function.update_of_ne hij, hrest i hij]
    rw [hp, one_mul, Function.update_self]
    have hk_eq : ∀ b : Fin 2,
        (binaryEquiv n k = Function.update u j b) ↔ binaryEquiv n k j = b := fun b => by
      refine ⟨fun h => by simpa [Function.update_self] using congrFun h j, fun hjb => ?_⟩
      funext i
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self]; exact hjb
      · simp only [Function.update_of_ne hij]; exact hrest i hij
    simp only [hk_eq 0, hk_eq 1]
    have hv : (V.1 *ᵥ ketBit (u j)) (binaryEquiv n k j) = V.1 (binaryEquiv n k j) (u j) := by
      simp [ketBit_def]
    rw [hv]
    generalize binaryEquiv n k j = b
    fin_cases b <;> simp
  · push Not at hrest
    obtain ⟨i, hij, hne⟩ := hrest
    have hzero_fac :
        ((Function.update (1 : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) j V i).1 *ᵥ ketBit (u i))
          (binaryEquiv n k i) = 0 := by
      rw [Function.update_of_ne hij, Pi.one_apply, Submonoid.coe_one, Matrix.one_mulVec,
        ketBit_def]
      simp only [Pi.single_apply, hne, ↓reduceIte]
    have hp0 : (∏ x ∈ Finset.univ.erase j,
        ((Function.update (1 : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) j V x).1 *ᵥ ketBit (u x))
          (binaryEquiv n k x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hzero_fac
    have hne0 : binaryEquiv n k ≠ Function.update u j 0 := fun h =>
      hne ((congrFun h i).trans (Function.update_of_ne hij 0 u))
    have hne1 : binaryEquiv n k ≠ Function.update u j 1 := fun h =>
      hne ((congrFun h i).trans (Function.update_of_ne hij 1 u))
    rw [hp0]
    simp only [zero_mul, hne0, hne1, ↓reduceIte, mul_zero, add_zero]

private lemma stage_list_mulVec_of_not_mem (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) {n : ℕ}
    (j : Fin n) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (u : Fin n → Fin 2) :
    ∀ (ms : List (Fin (2 ^ (n - 1 - j.val)))),
      (binaryEquiv (n - 1 - j.val)).symm (bitSuffix u j) ∉ ms →
      ((ms.map fun m => prefixControlGateEmbedding j (binaryEquiv (n - 1 - j.val) m)
          (g (θ (binaryEquiv (n - 1 - j.val) m)))).prod).1 *ᵥ ketBits u = ketBits u
  | [], _ => by simp
  | m :: ms, hnot => by
    rw [List.mem_cons, not_or] at hnot
    have hw : bitSuffix u j ≠ binaryEquiv (n - 1 - j.val) m := fun h =>
      hnot.1 (by rw [h, Equiv.symm_apply_apply])
    rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
      stage_list_mulVec_of_not_mem g j θ u ms hnot.2, coe_prefixControlGateEmbedding,
      prefixControlGateMat_mulVec_ketBits]
    simp [hw]

private lemma stage_list_mulVec_of_mem (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) {n : ℕ}
    (j : Fin n) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (u : Fin n → Fin 2) :
    ∀ (ms : List (Fin (2 ^ (n - 1 - j.val)))),
      ms.Nodup →
      (binaryEquiv (n - 1 - j.val)).symm (bitSuffix u j) ∈ ms →
      ((ms.map fun m => prefixControlGateEmbedding j (binaryEquiv (n - 1 - j.val) m)
          (g (θ (binaryEquiv (n - 1 - j.val) m)))).prod).1 *ᵥ ketBits u =
        (wireEmbedding n j (g (θ (bitSuffix u j)))).1 *ᵥ ketBits u
  | [], _, hmem => by simp at hmem
  | m :: ms, hnodup, hmem => by
    rw [List.nodup_cons] at hnodup
    rw [List.mem_cons] at hmem
    rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    rcases hmem with rfl | hmem_ms
    · rw [stage_list_mulVec_of_not_mem g j θ u ms hnodup.1, coe_prefixControlGateEmbedding,
        prefixControlGateMat_mulVec_ketBits, Equiv.apply_symm_apply]
      simp
    · rw [stage_list_mulVec_of_mem g j θ u ms hnodup.2 hmem_ms, wireEmbedding_mulVec_ketBits,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hw : bitSuffix u j ≠ binaryEquiv (n - 1 - j.val) m := fun h =>
        hnodup.1 (by rw [h, Equiv.symm_apply_apply] at hmem_ms; exact hmem_ms)
      have hf : ∀ b : Fin 2,
          (prefixControlGateEmbedding j (binaryEquiv (n - 1 - j.val) m)
            (g (θ (binaryEquiv (n - 1 - j.val) m)))).1 *ᵥ ketBits (Function.update u j b) =
            ketBits (Function.update u j b) := fun b => by
        rw [coe_prefixControlGateEmbedding, prefixControlGateMat_mulVec_ketBits,
          bitSuffix_update_self]
        simp [hw]
      rw [hf 0, hf 1, ← wireEmbedding_mulVec_ketBits]

/-- Stage `j` acts on any computational basis state $\ket{u}$ by applying
$g(\theta(\mathrm{suffix}))$ to target wire $j$. -/
theorem groverStage_mulVec_ketBits (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) {n : ℕ} (j : Fin n)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (u : Fin n → Fin 2) :
    ((groverStageGates g n j θ).prod).1 *ᵥ ketBits u =
      (wireEmbedding n j (g (θ (bitSuffix u j)))).1 *ᵥ ketBits u :=
  stage_list_mulVec_of_mem g j θ u (List.finRange _) (List.nodup_finRange _) (List.mem_finRange _)

/-- Intermediate Grover--Rudolph state vector after rotating suffix wires $s, \dots, n - 1$ while
prefix wires $0, \dots, s - 1$ remain in $\ket{0}$ (lines 1453--1507). -/
noncomputable def groverPartialState (n s : ℕ) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    Fin (2 ^ n) → ℂ :=
  ∑ z : Fin n → Fin 2,
    (∏ i : Fin n,
      if i.val < s then (if z i = 0 then (1 : ℂ) else 0)
      else (trigAmp (z i) (θ (bitSuffix z i)) : ℂ)) • ketBits z

theorem groverPartialState_apply (n s : ℕ) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (k : Fin (2 ^ n)) :
    groverPartialState n s θ k =
      ∏ i : Fin n,
        if i.val < s then (if binaryEquiv n k i = 0 then (1 : ℂ) else 0)
        else (trigAmp (binaryEquiv n k i) (θ (bitSuffix (binaryEquiv n k) i)) : ℂ) := by
  simp only [groverPartialState, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ketBits_apply]
  rw [Finset.sum_eq_single (binaryEquiv n k)
    (fun z _ hz => by simp [hz.symm]) (by simp)]
  simp

theorem groverPartialState_self (n : ℕ) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    groverPartialState n n θ = ketBasis n 0 := by
  ext k
  rw [groverPartialState_apply, ← ketBits_zero n, ketBits_apply]
  have hall : (∏ i : Fin n,
      if i.val < n then (if binaryEquiv n k i = 0 then (1 : ℂ) else 0)
      else (trigAmp (binaryEquiv n k i) (θ (bitSuffix (binaryEquiv n k) i)) : ℂ)) =
      ∏ i : Fin n, (if binaryEquiv n k i = 0 then (1 : ℂ) else 0) :=
    Finset.prod_congr rfl fun i _ => by simp [i.isLt]
  rw [hall]
  by_cases hk : binaryEquiv n k = 0
  · rw [hk]; simp
  · simp only [hk, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi)

theorem groverPartialState_zero_apply (n : ℕ) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (k : Fin (2 ^ n)) :
    groverPartialState n 0 θ k =
      ∏ i : Fin n, (trigAmp (binaryEquiv n k i) (θ (bitSuffix (binaryEquiv n k) i)) : ℂ) := by
  rw [groverPartialState_apply]
  exact Finset.prod_congr rfl fun i _ => by simp

/-- Inductive step of Theorem 4.3: stage `j` maps `groverPartialState n (j + 1) θ` to
`groverPartialState n j θ` whenever `g α |0⟩ = T_0(α)|0⟩ + T_1(α)|1⟩`. -/
theorem groverStage_mulVec_groverPartialState {g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ}
    (hg : ∀ α : ℝ, (g α).1 *ᵥ ketBit 0 =
      (trigAmp 0 α : ℂ) • ketBit 0 + (trigAmp 1 α : ℂ) • ketBit 1)
    {n : ℕ} (j : Fin n) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    ((groverStageGates g n j θ).prod).1 *ᵥ groverPartialState n (j.val + 1) θ =
      groverPartialState n j.val θ := by
  have hg0 : ∀ α : ℝ, (g α).1 0 0 = (trigAmp 0 α : ℂ) ∧ (g α).1 1 0 = (trigAmp 1 α : ℂ) :=
    fun α => ⟨by simpa [ketBit_def, -trigAmp_zero, -trigAmp_one] using congrFun (hg α) 0,
      by simpa [ketBit_def, -trigAmp_zero, -trigAmp_one] using congrFun (hg α) 1⟩
  rw [groverPartialState, Matrix.mulVec_sum]
  ext k
  rw [Finset.sum_apply, groverPartialState_apply]
  let zStar := binaryEquiv n k
  let z0 := Function.update zStar j 0
  rw [Finset.sum_eq_single z0]
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, groverStage_mulVec_ketBits,
      wireEmbedding_mulVec_ketBits]
    have hz0j : z0 j = 0 := Function.update_self j 0 zStar
    rw [hz0j, (hg0 _).1, (hg0 _).2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketBits_apply]
    have hsuf_j : bitSuffix z0 j = bitSuffix zStar j := bitSuffix_update_self zStar j 0
    rw [hsuf_j]
    have hcoeff : (∏ i : Fin n,
        if i.val < j.val + 1 then (if z0 i = 0 then (1 : ℂ) else 0)
        else (trigAmp (z0 i) (θ (bitSuffix z0 i)) : ℂ)) =
        ∏ i ∈ Finset.univ.erase j,
          (if i.val < j.val then (if zStar i = 0 then (1 : ℂ) else 0)
           else (trigAmp (zStar i) (θ (bitSuffix zStar i)) : ℂ)) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      have hj_one : (if j.val < j.val + 1 then (if z0 j = 0 then (1 : ℂ) else 0)
          else (trigAmp (z0 j) (θ (bitSuffix z0 j)) : ℂ)) = 1 := by
        simp [hz0j]
      rw [hj_one, mul_one]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hz0i : z0 i = zStar i := Function.update_of_ne hij 0 zStar
      by_cases hlt : i.val < j.val
      · have hlt1 : i.val < j.val + 1 := by omega
        simp [hlt, hlt1, hz0i]
      · have hnot1 : ¬ i.val < j.val + 1 := by omega
        have hsuf_i : bitSuffix z0 i = bitSuffix zStar i := by
          funext r
          rw [bitSuffix_apply, bitSuffix_apply]
          have hne_r : (⟨i.val + 1 + r.val, by omega⟩ : Fin n) ≠ j := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          exact Function.update_of_ne hne_r 0 zStar
        simp [hlt, hnot1, hz0i, hsuf_i]
    rw [hcoeff, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    congr 1
    simp only [Nat.lt_irrefl, ↓reduceIte]
    have heq_c : ∀ c : Fin 2, (binaryEquiv n k = Function.update z0 j c) ↔ zStar j = c :=
      fun c => by
        rw [show z0 = Function.update zStar j 0 from rfl, Function.update_idem]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hj := congrFun h j; rw [Function.update_self] at hj; exact hj
        · change zStar = Function.update zStar j c; rw [← h, Function.update_eq_self]
    simp only [heq_c 0, heq_c 1]
    change _ = (trigAmp (zStar j) (θ (bitSuffix zStar j)) : ℂ)
    generalize zStar j = b
    fin_cases b <;> simp
  · intro z _ hne
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hzj : z j = 0
    · rw [groverStage_mulVec_ketBits, wireEmbedding_mulVec_ketBits]
      have hdiff : ∃ i : Fin n, i ≠ j ∧ z i ≠ zStar i := by
        by_contra hall; push Not at hall
        apply hne; funext i
        by_cases hij : i = j
        · rw [hij]; exact hzj.trans (Function.update_self j 0 zStar).symm
        · exact (hall i hij).trans (Function.update_of_ne hij 0 zStar).symm
      obtain ⟨i, hij, hzi⟩ := hdiff
      have hne0 : binaryEquiv n k ≠ Function.update z j 0 := fun h =>
        hzi (((congrFun h i).trans (Function.update_of_ne hij 0 z)).symm)
      have hne1 : binaryEquiv n k ≠ Function.update z j 1 := fun h =>
        hzi (((congrFun h i).trans (Function.update_of_ne hij 1 z)).symm)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketBits_apply, hne0, hne1, ↓reduceIte,
        mul_zero, add_zero]
    · have hc0 : (∏ i : Fin n,
          if i.val < j.val + 1 then (if z i = 0 then (1 : ℂ) else 0)
          else (trigAmp (z i) (θ (bitSuffix z i)) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hzj])
      rw [hc0, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ z0) hmem

private lemma drop_finRange_eq_cons :
    ∀ (n s : ℕ) (h : s < n),
      (List.finRange n).drop s = ⟨s, h⟩ :: (List.finRange n).drop (s + 1)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by rw [List.finRange_succ]; rfl
  | n + 1, s + 1, h => by
    rw [List.finRange_succ, List.drop_succ_cons, List.drop_succ_cons,
      ← List.map_drop, ← List.map_drop, drop_finRange_eq_cons n s (by omega), List.map_cons]
    rfl

private lemma flatMap_drop_mulVec_partial {g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ}
    (hg : ∀ α : ℝ, (g α).1 *ᵥ ketBit 0 =
      (trigAmp 0 α : ℂ) • ketBit 0 + (trigAmp 1 α : ℂ) • ketBit 1)
    (n : ℕ) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    ∀ s : ℕ, (hs : s ≤ n) →
      ((((List.finRange n).drop s).flatMap fun j => groverStageGates g n j θ).prod).1 *ᵥ
        ketBasis n 0 = groverPartialState n s θ := by
  intro s hs
  induction hdiff : n - s generalizing s with
  | zero =>
    have hsn : s = n := by omega
    subst hsn
    have hdrop : (List.finRange s).drop s = [] := by simp
    rw [hdrop, List.flatMap_nil, List.prod_nil, Submonoid.coe_one, Matrix.one_mulVec,
      groverPartialState_self]
  | succ d ih =>
    have hslt : s < n := by omega
    rw [drop_finRange_eq_cons n s hslt, List.flatMap_cons, List.prod_append, Submonoid.coe_mul,
      ← Matrix.mulVec_mulVec, ih (s + 1) (by omega) (by omega)]
    exact groverStage_mulVec_groverPartialState hg ⟨s, hslt⟩ θ

/-- Full $n$-stage Grover--Rudolph amplitude formula: the product of `groverCircuitGates g n θ`
maps $\ket{b_n(0)}$ to $\sum_k (\prod_{j=0}^{n-1} \mathsf{T}_{b_n(k)_j}(\theta_{\mathrm{suffix}}))
\ket{b_n(k)}$ (lines 1506--1507). -/
theorem groverCircuit_mulVec_ketBasis_zero {g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ}
    (hg : ∀ α : ℝ, (g α).1 *ᵥ ketBit 0 =
      (trigAmp 0 α : ℂ) • ketBit 0 + (trigAmp 1 α : ℂ) • ketBit 1)
    (n : ℕ) (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (k : Fin (2 ^ n)) :
    (((groverCircuitGates g n θ).prod).1 *ᵥ ketBasis n 0) k =
      ∏ j : Fin n, (trigAmp (binaryEquiv n k j) (θ (bitSuffix (binaryEquiv n k) j)) : ℂ) := by
  have h := congrFun (flatMap_drop_mulVec_partial hg n θ 0 (Nat.zero_le n)) k
  simpa [groverCircuitGates_def, groverPartialState_zero_apply] using h

/-! ### 3. Non-cancellation of consecutive gates and exact circuit length $2^n - 1$ -/

private lemma prefixControlGateEmbedding_mul_ne_one_same {n : ℕ} (j : Fin n)
    {w₂ w₁ : Fin (n - 1 - j.val) → Fin 2} (hw : w₂ ≠ w₁)
    {V₂ V₁ : Matrix.unitaryGroup (Fin 2) ℂ} (hV₂ : V₂ ≠ 1) :
    prefixControlGateEmbedding j w₂ V₂ * prefixControlGateEmbedding j w₁ V₁ ≠ 1 := by
  intro hprod
  apply hV₂
  apply Subtype.ext
  ext a b
  let u : Fin n → Fin 2 := fun i =>
    if hi_lt : i.val < j.val then 0
    else if hi_eq : i.val = j.val then b
    else w₂ ⟨i.val - 1 - j.val, by omega⟩
  have hsuf : bitSuffix u j = w₂ := by
    ext r
    rw [bitSuffix_apply]
    have hnotlt : ¬ (⟨j.val + 1 + r.val, by omega⟩ : Fin n).val < j.val := by dsimp; omega
    have hne : (⟨j.val + 1 + r.val, by omega⟩ : Fin n).val ≠ j.val := by dsimp; omega
    have hidx : (⟨(⟨j.val + 1 + r.val, by omega⟩ : Fin n).val - 1 - j.val, by omega⟩ :
        Fin (n - 1 - j.val)) = r := by ext; dsimp; omega
    simp only [u, hnotlt, hne, ↓reduceDIte, hidx]
  have huj : u j = b := by simp [u]
  have hact := congrArg (fun G : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ => G.1 *ᵥ ketBits u) hprod
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    coe_prefixControlGateEmbedding] at hact
  have hact1 : prefixControlGateMat j w₁ V₁.1 *ᵥ ketBits u = ketBits u := by
    rw [prefixControlGateMat_mulVec_ketBits]; simp [hsuf, hw]
  rw [hact1, prefixControlGateMat_mulVec_ketBits] at hact
  simp only [hsuf, ↓reduceIte] at hact
  rw [wireEmbedding_mulVec_ketBits, huj] at hact
  have heval := congrFun hact ((binaryEquiv n).symm (Function.update u j a))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketBits_apply, Equiv.apply_symm_apply]
    at heval
  have hinj : ∀ c : Fin 2, Function.update u j a = Function.update u j c ↔ a = c := fun c =>
    ⟨fun h => by simpa [Function.update_self] using congrFun h j, fun h => h ▸ rfl⟩
  have hub : (Function.update u j a = u) ↔ a = b := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hj := congrFun h j; simpa [huj] using hj
    · rw [h, ← huj]; simp
  simp only [hinj 0, hinj 1, hub] at heval
  fin_cases a <;> fin_cases b <;> simpa [Matrix.one_apply] using heval

private lemma prefixControlGateEmbedding_mul_ne_one_cross {n : ℕ} {j j' : Fin n}
    (hjj : j.val < j'.val) (w₂ : Fin (n - 1 - j.val) → Fin 2)
    (w₁ : Fin (n - 1 - j'.val) → Fin 2) {V₂ V₁ : Matrix.unitaryGroup (Fin 2) ℂ}
    (hV₂ : ¬ (V₂.1 1 0 = 0 ∧ V₂.1 0 0 = V₂.1 1 1)) :
    prefixControlGateEmbedding j w₂ V₂ * prefixControlGateEmbedding j' w₁ V₁ ≠ 1 := by
  intro hprod
  apply hV₂
  have hjne : j ≠ j' := fun h => by subst h; omega
  have heq : prefixControlGateEmbedding j w₂ V₂ = prefixControlGateEmbedding j' w₁ (star V₁) := by
    have hmul := congrArg (· * star (prefixControlGateEmbedding j' w₁ V₁)) hprod
    simpa [mul_assoc, (prefixControlGateEmbedding j' w₁).map_star] using hmul
  let r : Fin n → Fin 2 := fun i =>
    if hi_le : i.val ≤ j.val then 0 else w₂ ⟨i.val - 1 - j.val, by omega⟩
  have hsuf_r : bitSuffix r j = w₂ := by
    ext t
    rw [bitSuffix_apply]
    have hnle : ¬ (⟨j.val + 1 + t.val, by omega⟩ : Fin n).val ≤ j.val := by dsimp; omega
    have hidx : (⟨(⟨j.val + 1 + t.val, by omega⟩ : Fin n).val - 1 - j.val, by omega⟩ :
        Fin (n - 1 - j.val)) = t := by ext; dsimp; omega
    simp only [r, hnle, ↓reduceDIte, hidx]
  let u0 := Function.update r j 0
  let u1 := Function.update r j 1
  have hlhs : ∀ b : Fin 2,
      ((prefixControlGateEmbedding j w₂ V₂).1 *ᵥ ketBits (Function.update r j b)) =
        (V₂.1 0 b) • ketBits u0 + (V₂.1 1 b) • ketBits u1 := fun b => by
    rw [coe_prefixControlGateEmbedding, prefixControlGateMat_mulVec_ketBits,
      bitSuffix_update_self, hsuf_r]
    simp only [↓reduceIte]
    rw [wireEmbedding_mulVec_ketBits, Function.update_self, Function.update_idem,
      Function.update_idem]
  have hne_01 : u1 ≠ u0 := fun h => by
    have hj := congrFun h j; simp [u1, u0] at hj
  have hrhs_off :
      ((prefixControlGateEmbedding j' w₁ (star V₁)).1 *ᵥ ketBits u0)
        ((binaryEquiv n).symm u1) = 0 := by
    rw [coe_prefixControlGateEmbedding, prefixControlGateMat_mulVec_ketBits]
    have hne_u : ∀ c : Fin 2, u1 ≠ Function.update u0 j' c := fun c h => by
      have hj := congrFun h j
      simp [u1, u0, Function.update_of_ne hjne] at hj
    split_ifs
    · rw [wireEmbedding_mulVec_ketBits]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketBits_apply, Equiv.apply_symm_apply,
        hne_u 0, hne_u 1, ↓reduceIte, mul_zero, add_zero]
    · simp only [ketBits_apply, Equiv.apply_symm_apply, hne_01, ↓reduceIte]
  have hrhs_diag :
      ((prefixControlGateEmbedding j' w₁ (star V₁)).1 *ᵥ ketBits u0)
        ((binaryEquiv n).symm u0) =
      ((prefixControlGateEmbedding j' w₁ (star V₁)).1 *ᵥ ketBits u1)
        ((binaryEquiv n).symm u1) := by
    rw [coe_prefixControlGateEmbedding, prefixControlGateMat_mulVec_ketBits,
      prefixControlGateMat_mulVec_ketBits]
    have hsuf_eq : bitSuffix u0 j' = bitSuffix u1 j' := by
      ext t
      rw [bitSuffix_apply, bitSuffix_apply]
      have hne_t : (⟨j'.val + 1 + t.val, by omega⟩ : Fin n) ≠ j := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [u0, u1, hne_t]
    rw [hsuf_eq]
    split_ifs
    · rw [wireEmbedding_mulVec_ketBits, wireEmbedding_mulVec_ketBits]
      have huj' : ∀ b : Fin 2, Function.update r j b j' = r j' := fun b =>
        Function.update_of_ne hjne.symm b r
      have hup_self : ∀ (b c : Fin 2),
          (Function.update r j b = Function.update (Function.update r j b) j' c) ↔ r j' = c :=
        fun b c => by
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have hv := congrFun h j'; simpa [huj' b] using hv
          · ext i
            by_cases hij' : i = j'
            · subst hij'; simp [huj' b, h]
            · simp [hij']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketBits_apply, Equiv.apply_symm_apply,
        u0, u1, huj', hup_self]
    · simp only [ketBits_apply, Equiv.apply_symm_apply, ↓reduceIte]
  have hv10 : V₂.1 1 0 = 0 := by
    have heval := congrFun (congrArg (fun G => G.1 *ᵥ ketBits u0) heq) ((binaryEquiv n).symm u1)
    rw [hlhs 0, hrhs_off] at heval
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketBits_apply, Equiv.apply_symm_apply,
      hne_01, ↓reduceIte, mul_zero, mul_one, zero_add] at heval
    exact heval
  have hv_diag : V₂.1 0 0 = V₂.1 1 1 := by
    have he0 := congrFun (congrArg (fun G => G.1 *ᵥ ketBits u0) heq) ((binaryEquiv n).symm u0)
    have he1 := congrFun (congrArg (fun G => G.1 *ᵥ ketBits u1) heq) ((binaryEquiv n).symm u1)
    rw [hlhs 0] at he0
    rw [hlhs 1] at he1
    have hl0 : ((V₂.1 0 0 • ketBits u0 + V₂.1 1 0 • ketBits u1) ((binaryEquiv n).symm u0)) =
        V₂.1 0 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketBits_apply, Equiv.apply_symm_apply,
        hne_01.symm, ↓reduceIte, mul_one, mul_zero, add_zero]
    have hl1 : ((V₂.1 0 1 • ketBits u0 + V₂.1 1 1 • ketBits u1) ((binaryEquiv n).symm u1)) =
        V₂.1 1 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketBits_apply, Equiv.apply_symm_apply,
        hne_01, ↓reduceIte, mul_one, mul_zero, zero_add]
    rw [hl0] at he0
    rw [hl1] at he1
    exact he0.trans (hrhs_diag.trans he1.symm)
  exact ⟨hv10, hv_diag⟩

private lemma isChain_map_of_ne {α β : Type*} {R : β → β → Prop}
    (f : α → β) (hR : ∀ a b, a ≠ b → R (f a) (f b)) :
    ∀ l : List α, l.Nodup → List.IsChain R (l.map f)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: xs, hnodup => by
    rw [List.nodup_cons] at hnodup
    have hab : a ≠ b := fun h => hnodup.1 (by simp [h])
    exact List.IsChain.cons_cons (hR a b hab) (isChain_map_of_ne f hR (b :: xs) hnodup.2)

private lemma isChain_succ_map {n : ℕ} :
    ∀ l : List (Fin n), List.IsChain (fun i j : Fin n => i.val < j.val) l →
      List.IsChain (fun i j : Fin (n + 1) => i.val < j.val) (l.map Fin.succ)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: xs, .cons_cons hab htl =>
    .cons_cons (by simpa using hab) (isChain_succ_map (b :: xs) htl)

private lemma isChain_lt_finRange :
    ∀ n : ℕ, List.IsChain (fun i j : Fin n => i.val < j.val) (List.finRange n)
  | 0 => .nil
  | 1 => .singleton _
  | n + 2 => by
    rw [List.finRange_succ, List.finRange_succ, List.map_cons]
    refine List.IsChain.cons_cons (by simp) ?_
    rw [← List.map_cons, ← List.finRange_succ]
    exact isChain_succ_map _ (isChain_lt_finRange (n + 1))

private lemma isChain_flatMap_stages {α β : Type*} {S : α → α → Prop} {R : β → β → Prop}
    (f : α → List β) (hf_ne : ∀ a, f a ≠ [])
    (hf_in : ∀ a, List.IsChain R (f a))
    (hf_cross : ∀ a b, S a b → ∀ x ∈ f a, ∀ y ∈ f b, R x y) :
    ∀ l : List α, List.IsChain S l → List.IsChain R (l.flatMap f)
  | [], _ => .nil
  | [a], _ => by simpa using hf_in a
  | a :: b :: xs, hchain => by
    cases hchain with
    | cons_cons hab htl =>
      rw [List.flatMap_cons, List.isChain_append]
      refine ⟨hf_in a, isChain_flatMap_stages f hf_ne hf_in hf_cross (b :: xs) htl, ?_⟩
      intro x hx y hy
      have hx_mem : x ∈ f a := List.mem_of_mem_getLast? hx
      have hy_mem : y ∈ f b := by
        rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (hf_ne b)] at hy
        exact List.mem_of_mem_head? hy
      exact hf_cross a b hab x hx_mem y hy_mem

private lemma isQuantumCircuit_groverCircuitGates_of_props
    {g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ} {n : ℕ} (hn : 1 ≤ n)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (hne_one : ∀ {m : ℕ} (w : Fin m → Fin 2), m < n → g (θ w) ≠ 1)
    (hnot_diag : ∀ {m : ℕ} (w : Fin m → Fin 2), m < n →
      ¬ ((g (θ w)).1 1 0 = 0 ∧ (g (θ w)).1 0 0 = (g (θ w)).1 1 1))
    (hprod_ne : (groverCircuitGates g n θ).prod ≠ 1) :
    IsQuantumCircuit (groverCircuitGates g n θ).prod (groverCircuitGates g n θ) := by
  have hlen_pos : 0 < (groverCircuitGates g n θ).length := by
    rw [groverCircuitGates_length]
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  have hnil : groverCircuitGates g n θ ≠ [] := List.ne_nil_of_length_pos hlen_pos
  rw [isQuantumCircuit_iff]
  refine ⟨iff_of_false hnil hprod_ne, fun G hG => ⟨mem_groverCircuitGates_elementaryQuantumGates
    g n θ hG, ?_⟩, ?_, rfl⟩
  · simp only [groverCircuitGates_def, List.mem_flatMap, List.mem_finRange, true_and,
      groverStageGates, List.mem_map] at hG
    obtain ⟨j, m, rfl⟩ := hG
    intro h1
    exact hne_one _ (by omega)
      ((prefixControlGateEmbedding j _).injective (h1.trans (map_one _).symm))
  · rw [groverCircuitGates_def]
    refine isChain_flatMap_stages (fun j => groverStageGates g n j θ)
      (fun j => List.ne_nil_of_length_pos (by simp))
      (fun j => isChain_map_of_ne _ (fun m₁ m₂ hm =>
        prefixControlGateEmbedding_mul_ne_one_same j ((binaryEquiv _).injective.ne hm)
          (hne_one _ (by omega))) _ (List.nodup_finRange _))
      (fun j j' hjj x hx y hy => ?_) _ (isChain_lt_finRange n)
    simp only [groverStageGates, List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨m₂, rfl⟩ := hx
    obtain ⟨m₁, rfl⟩ := hy
    exact prefixControlGateEmbedding_mul_ne_one_cross hjj _ _ (hnot_diag _ (by omega))

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_cons_self a t)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_cons_self a t)
    have ht0 : 0 ≤ ∏ x ∈ t, f x :=
      Finset.prod_nonneg fun x hx => h0 x (Finset.mem_cons_of_mem hx)
    have ht1 : ∏ x ∈ t, f x ≤ 1 :=
      ih (fun x hx => h0 x (Finset.mem_cons_of_mem hx))
         (fun x hx => h1 x (Finset.mem_cons_of_mem hx))
    nlinarith

private lemma prod_eq_one_imp_all_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) (hprod : ∏ i ∈ s, f i = 1) :
    ∀ i ∈ s, f i = 1 := by
  classical
  intro i hi
  by_contra hne
  have hlt : f i < 1 := lt_of_le_of_ne (h1 i hi) hne
  have herase : ∏ j ∈ s.erase i, f j ≤ 1 :=
    prod_le_one_real (s.erase i) f (fun j hj => h0 j (Finset.mem_of_mem_erase hj))
      (fun j hj => h1 j (Finset.mem_of_mem_erase hj))
  have hsplit := Finset.mul_prod_erase s f hi
  nlinarith [h0 i hi]

private lemma reflRotUnitary_not_diag (α : ℝ) :
    ¬ ((reflRotUnitary α).1 1 0 = 0 ∧ (reflRotUnitary α).1 0 0 = (reflRotUnitary α).1 1 1) := by
  rintro ⟨hsin, hcos⟩
  simp only [coe_reflRotUnitary, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_eq_zero] at hsin hcos
  have hcos_eq : Real.cos α = -Real.cos α := Complex.ofReal_injective (by simpa using hcos)
  have hc0 : Real.cos α = 0 := by linarith
  have hsq := Real.cos_sq_add_sin_sq α
  rw [hc0, hsin] at hsq
  norm_num at hsq

private lemma groverCircuitGates_reflRot_prod_ne_one {n : ℕ} (hn : 1 ≤ n)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    (groverCircuitGates reflRotUnitary n θ).prod ≠ 1 := by
  intro hprod
  have h0_eq : ∏ j : Fin n, Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) = 1 := by
    have heval := congrFun (congrArg
      (fun U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ => U.1 *ᵥ ketBasis n 0) hprod) 0
    rw [groverCircuit_mulVec_ketBasis_zero reflRotUnitary_mulVec_ketBit_zero,
      Submonoid.coe_one, Matrix.one_mulVec] at heval
    simp only [binaryEquiv_zero, Pi.zero_apply, trigAmp_zero, ketBasis_apply, ↓reduceIte,
      ← Complex.ofReal_prod] at heval
    exact Complex.ofReal_injective heval
  have habs_prod : ∏ j : Fin n, |Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j))| = 1 := by
    rw [← Finset.abs_prod, h0_eq, abs_one]
  have habs_one : ∀ j : Fin n, |Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j))| = 1 := fun j =>
    prod_eq_one_imp_all_eq_one Finset.univ _ (fun _ _ => abs_nonneg _)
      (fun _ _ => Real.abs_cos_le_one _) habs_prod j (Finset.mem_univ j)
  have hsin_zero : ∀ j : Fin n, Real.sin (θ (bitSuffix (0 : Fin n → Fin 2) j)) = 0 := fun j => by
    have hcsq : Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) ^ 2 = 1 := by
      rw [← sq_abs, habs_one j, one_pow]
    have hssq : Real.sin (θ (bitSuffix (0 : Fin n → Fin 2) j)) ^ 2 = 0 := by
      linarith [Real.cos_sq_add_sin_sq (θ (bitSuffix (0 : Fin n → Fin 2) j))]
    exact sq_eq_zero_iff.mp hssq
  let u1 : Fin n → Fin 2 := Function.update 0 ⟨0, hn⟩ 1
  have hsuf_u1 : ∀ j : Fin n, bitSuffix u1 j = bitSuffix (0 : Fin n → Fin 2) j := fun j => by
    ext r
    rw [bitSuffix_apply, bitSuffix_apply]
    have hne0 : (⟨j.val + 1 + r.val, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [u1, hne0]
  have hstage_u1 : ∀ j : Fin n,
      ((groverStageGates reflRotUnitary n j θ).prod).1 *ᵥ ketBits u1 =
        (if j.val = 0 then -(Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) : ℂ)
         else (Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) : ℂ)) • ketBits u1 := fun j => by
    rw [groverStage_mulVec_ketBits, hsuf_u1, wireEmbedding_mulVec_ketBits]
    set α := θ (bitSuffix (0 : Fin n → Fin 2) j)
    have hs0 : Real.sin α = 0 := hsin_zero j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      subst hj_eq
      have hu1_0 : u1 ⟨0, hn⟩ = 1 := Function.update_self _ _ _
      have hup1 : Function.update u1 ⟨0, hn⟩ 1 = u1 := by simp [u1]
      rw [hu1_0, hup1]
      simp only [coe_reflRotUnitary, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hs0, Complex.ofReal_zero, zero_smul, zero_add, ↓reduceIte, neg_smul]
    · have hj_ne : j ≠ ⟨0, hn⟩ := fun h => hj0 (congrArg Fin.val h)
      have hu1_j : u1 j = 0 := by simp [u1, hj_ne]
      have hup0 : Function.update u1 j 0 = u1 := by
        ext i; by_cases hij : i = j
        · subst hij; simp [hu1_j]
        · simp [hij]
      rw [hu1_j, hup0]
      simp only [coe_reflRotUnitary, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hs0, Complex.ofReal_zero, zero_smul, add_zero, hj0, ↓reduceIte]
  have hdrop_u1 : ∀ s : ℕ, s ≤ n →
      ((((List.finRange n).drop s).flatMap fun j =>
        groverStageGates reflRotUnitary n j θ).prod).1 *ᵥ ketBits u1 =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => s ≤ j.val),
          if j.val = 0 then -(Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) : ℂ)
          else (Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) : ℂ)) • ketBits u1 := by
    intro s hs
    induction hdiff : n - s generalizing s with
    | zero =>
      have hsn : s = n := by omega
      subst hsn
      have hdrop : (List.finRange s).drop s = [] := by simp
      have hfilt : Finset.univ.filter (fun j : Fin s => s ≤ j.val) = ∅ := by ext j; simp
      rw [hdrop, List.flatMap_nil, List.prod_nil, Submonoid.coe_one, Matrix.one_mulVec,
        hfilt, Finset.prod_empty, one_smul]
    | succ d ih =>
      have hslt : s < n := by omega
      rw [drop_finRange_eq_cons n s hslt, List.flatMap_cons, List.prod_append,
        Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ih (s + 1) (by omega) (by omega),
        Matrix.mulVec_smul, hstage_u1 ⟨s, hslt⟩, smul_smul]
      congr 1
      have hins : Finset.univ.filter (fun j : Fin n => s ≤ j.val) =
          insert ⟨s, hslt⟩ (Finset.univ.filter (fun j : Fin n => s + 1 ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨s, hslt⟩ : Fin n) ∉
          Finset.univ.filter (fun j : Fin n => s + 1 ≤ j.val) := by simp
      rw [hins, Finset.prod_insert hnotmem, mul_comm]
  have hfull := hdrop_u1 0 (Nat.zero_le n)
  rw [List.drop_zero, ← groverCircuitGates_def, hprod, Submonoid.coe_one, Matrix.one_mulVec]
    at hfull
  have hfilt_univ : Finset.univ.filter (fun j : Fin n => 0 ≤ j.val) = Finset.univ := by
    ext j; simp
  rw [hfilt_univ] at hfull
  have hprod_neg : (∏ j : Fin n,
      if j.val = 0 then -(Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) : ℂ)
      else (Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) : ℂ)) = -1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
    have herase : (∏ j ∈ Finset.univ.erase ⟨0, hn⟩,
        if j.val = 0 then -(Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) : ℂ)
        else (Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) : ℂ)) =
        ∏ j ∈ Finset.univ.erase ⟨0, hn⟩,
          (Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) : ℂ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjne : j ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hj
      have hjv : j.val ≠ 0 := fun h => hjne (Fin.ext h)
      simp [hjv]
    rw [herase]
    simp only [↓reduceIte, neg_mul]
    rw [Finset.mul_prod_erase Finset.univ
      (fun j : Fin n => (Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) : ℂ))
      (Finset.mem_univ ⟨0, hn⟩), ← Complex.ofReal_prod, h0_eq, Complex.ofReal_one]
  rw [hprod_neg] at hfull
  have heval := congrFun hfull ((binaryEquiv n).symm u1)
  simp only [Pi.smul_apply, ketBits_apply, Equiv.apply_symm_apply, ↓reduceIte, smul_eq_mul,
    mul_one] at heval
  norm_num at heval

/-- For every $n \ge 1$ and every angle family $\theta$, `groverCircuitGates reflRotUnitary n θ`
is a valid quantum circuit of exact length $2^n - 1$. -/
theorem isQuantumCircuit_groverCircuitGates_reflRot {n : ℕ} (hn : 1 ≤ n)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    IsQuantumCircuit (groverCircuitGates reflRotUnitary n θ).prod
      (groverCircuitGates reflRotUnitary n θ) ∧
      (groverCircuitGates reflRotUnitary n θ).length = 2 ^ n - 1 :=
  ⟨isQuantumCircuit_groverCircuitGates_of_props hn θ (fun _ _ => reflRotUnitary_ne_one _)
    (fun _ _ => reflRotUnitary_not_diag _) (groverCircuitGates_reflRot_prod_ne_one hn θ),
    groverCircuitGates_length _ _ _⟩

/-- Whenever all angles $\theta_w$ ($m < n$) lie in $(0, \pi / 2]$, the literal rotation gate list
`groverCircuitGates rotUnitary n θ` is a valid quantum circuit of exact length $2^n - 1$. -/
theorem isQuantumCircuit_groverCircuitGates_rot_of_mem_Ioc {n : ℕ} (hn : 1 ≤ n)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (hθ : ∀ {m : ℕ} (w : Fin m → Fin 2), m < n → θ w ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    IsQuantumCircuit (groverCircuitGates rotUnitary n θ).prod
      (groverCircuitGates rotUnitary n θ) ∧
      (groverCircuitGates rotUnitary n θ).length = 2 ^ n - 1 := by
  refine ⟨isQuantumCircuit_groverCircuitGates_of_props hn θ
    (fun w hm => rotUnitary_ne_one_of_mem_Ioc (hθ w hm)) (fun w hm h => ?_) (fun hprod => ?_),
    groverCircuitGates_length _ _ _⟩
  · have hsin := h.1
    simp only [coe_rotUnitary, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Complex.ofReal_eq_zero] at hsin
    have hw := hθ w hm
    linarith [Real.sin_pos_of_pos_of_lt_pi hw.1 (by linarith [hw.2, Real.pi_pos])]
  · have heval := congrFun (congrArg
      (fun U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ => U.1 *ᵥ ketBasis n 0) hprod) 0
    rw [groverCircuit_mulVec_ketBasis_zero rotUnitary_mulVec_ketBit_zero,
      Submonoid.coe_one, Matrix.one_mulVec] at heval
    simp only [binaryEquiv_zero, Pi.zero_apply, trigAmp_zero, ketBasis_apply, ↓reduceIte,
      ← Complex.ofReal_prod] at heval
    have hcos_prod : ∏ j : Fin n, Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)) = 1 :=
      Complex.ofReal_injective heval
    have hall := prod_eq_one_imp_all_eq_one Finset.univ
      (fun j : Fin n => Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) j)))
      (fun j _ => by
        have hj := hθ (bitSuffix (0 : Fin n → Fin 2) j) (by omega)
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hj.1, Real.pi_pos], hj.2⟩)
      (fun _ _ => Real.cos_le_one _) hcos_prod ⟨0, hn⟩ (Finset.mem_univ _)
    have hw0 := hθ (bitSuffix (0 : Fin n → Fin 2) ⟨0, hn⟩) (by omega)
    have hlt1 : Real.cos (θ (bitSuffix (0 : Fin n → Fin 2) ⟨0, hn⟩)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨le_of_lt hw0.1, by linarith [hw0.2, Real.pi_pos]⟩ hw0.1
    linarith

/-- When all angles vanish ($\theta = 0$), every gate in
`groverCircuitGates rotUnitary n (fun _ => 0)` equals $I_{2^n}$, violating `IsQuantumCircuit`
for $n \ge 1$. -/
theorem rotUnitary_zero_not_isQuantumCircuit {n : ℕ} (hn : 1 ≤ n) :
    (groverCircuitGates rotUnitary n (fun {_} _ => 0)).prod = 1 ∧
      ¬ IsQuantumCircuit (groverCircuitGates rotUnitary n (fun {_} _ => 0)).prod
        (groverCircuitGates rotUnitary n (fun {_} _ => 0)) := by
  have hprod : (groverCircuitGates rotUnitary n (fun {_} _ => 0)).prod = 1 := by
    apply List.prod_eq_one
    intro G hG
    simp only [groverCircuitGates_def, List.mem_flatMap, List.mem_finRange, true_and,
      groverStageGates, List.mem_map] at hG
    obtain ⟨j, m, rfl⟩ := hG
    rw [rotUnitary_zero, map_one]
  refine ⟨hprod, fun hcirc => ?_⟩
  rw [isQuantumCircuit_iff] at hcirc
  have hnil := hcirc.1.mpr hprod
  have hlen := congrArg List.length hnil
  rw [groverCircuitGates_length, List.length_nil] at hlen
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  omega

/-! ### 4. Theorems 4.3 and 4.1 (Grover--Rudolph) -/

private lemma quantumLaw_groverCircuitGates {g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ}
    (hg : ∀ α : ℝ, (g α).1 *ᵥ ketBit 0 =
      (trigAmp 0 α : ℂ) • ketBit 0 + (trigAmp 1 α : ℂ) • ketBit 1)
    {n : ℕ} {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (k : Fin (2 ^ n)) :
    quantumLaw (Q.evolve (groverCircuitGates g n θ).prod) Q.obs (Q.eigenvalue k) =
      ∏ j : Fin n, trigAmp (binaryEquiv n k j) (θ (bitSuffix (binaryEquiv n k) j)) ^ 2 := by
  rw [hQ.quantumLaw_evolve, groverCircuit_mulVec_ketBasis_zero hg, ← Complex.ofReal_prod,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.prod_pow]

/-- **Theorem 4.3**: for any $n$-qubit computational-basis
non-degenerate UDQC ($n \ge 1$) and any angle family $\theta$, there exists a quantum circuit $U$
of exact length $2^n - 1$ whose output measurement law equals
$\prod_{j=0}^{n-1} \mathsf{T}_{b_n(k)_j}^2(\theta_{\mathrm{suffix}})$. -/
theorem grover_rudolph_trig_circuit {n : ℕ} (hn : 1 ≤ n)
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    ∃ (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
      (gates : List (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)),
      IsQuantumCircuit U gates ∧ gates.length = 2 ^ n - 1 ∧
      ∀ k : Fin (2 ^ n),
        quantumLaw (Q.evolve U) Q.obs (Q.eigenvalue k) =
          ∏ j : Fin n, trigAmp (binaryEquiv n k j) (θ (bitSuffix (binaryEquiv n k) j)) ^ 2 :=
  ⟨(groverCircuitGates reflRotUnitary n θ).prod, groverCircuitGates reflRotUnitary n θ,
    (isQuantumCircuit_groverCircuitGates_reflRot hn θ).1,
    (isQuantumCircuit_groverCircuitGates_reflRot hn θ).2,
    quantumLaw_groverCircuitGates reflRotUnitary_mulVec_ketBit_zero hQ θ⟩

/-- Literal $\mathsf{R}(\alpha)$-gate version of Theorem 4.3 when all angles lie in
$(0, \pi / 2]$: `groverCircuitGates rotUnitary n θ` has exact length $2^n - 1$. -/
theorem grover_rudolph_trig_circuit_rot_of_mem_Ioc {n : ℕ} (hn : 1 ≤ n)
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (hθ : ∀ {m : ℕ} (w : Fin m → Fin 2), m < n → θ w ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    IsQuantumCircuit (groverCircuitGates rotUnitary n θ).prod
      (groverCircuitGates rotUnitary n θ) ∧
    (groverCircuitGates rotUnitary n θ).length = 2 ^ n - 1 ∧
    ∀ k : Fin (2 ^ n),
      quantumLaw (Q.evolve (groverCircuitGates rotUnitary n θ).prod) Q.obs (Q.eigenvalue k) =
        ∏ j : Fin n, trigAmp (binaryEquiv n k j) (θ (bitSuffix (binaryEquiv n k) j)) ^ 2 :=
  ⟨(isQuantumCircuit_groverCircuitGates_rot_of_mem_Ioc hn θ hθ).1,
    (isQuantumCircuit_groverCircuitGates_rot_of_mem_Ioc hn θ hθ).2,
    quantumLaw_groverCircuitGates rotUnitary_mulVec_ketBit_zero hQ θ⟩

/-- Reduced $\mathsf{R}(\alpha)$-gate version of Theorem 4.3 for arbitrary angles $\theta$:
canceling identity/inverse gates yields a quantum circuit of length $\le 2^n - 1$. -/
theorem grover_rudolph_trig_circuit_rot_le {n : ℕ}
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    ∃ (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
      (gates : List (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)),
      IsQuantumCircuit U gates ∧ gates.length ≤ 2 ^ n - 1 ∧
      ∀ k : Fin (2 ^ n),
        quantumLaw (Q.evolve U) Q.obs (Q.eigenvalue k) =
          ∏ j : Fin n, trigAmp (binaryEquiv n k j) (θ (bitSuffix (binaryEquiv n k) j)) ^ 2 := by
  obtain ⟨gates, hcirc, hlen⟩ := exists_isQuantumCircuit_of_subset_elementaryQuantumGates
    (groverCircuitGates rotUnitary n θ) fun G hG =>
      mem_groverCircuitGates_elementaryQuantumGates rotUnitary n θ hG
  rw [groverCircuitGates_length] at hlen
  exact ⟨(groverCircuitGates rotUnitary n θ).prod, gates, hcirc, hlen,
    quantumLaw_groverCircuitGates rotUnitary_mulVec_ketBit_zero hQ θ⟩

/-- **Theorem 4.1 (Grover--Rudolph)**: given an $n$-qubit
computational-basis non-degenerate UDQC ($n \ge 1$) and a nonnegative integrable density
$\varrho : [0, 1] \to [0, \infty)$ with $\int_0^1 \varrho(x)\,dx = 1$, there exists a quantum
circuit $U$ of exact length $2^n - 1$ such that
$\mathbb{P}_{\mathcal{N}_{\rho_0}(U)}(A = \lambda_{b_n(k)}) = \int_{k/2^n}^{(k+1)/2^n}
\varrho(x)\,dx$ for every $k \in \mathbb{Z}_{2^n}$. -/
theorem grover_rudolph {n : ℕ} (hn : 1 ≤ n)
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate)
    {ϱ : ℝ → ℝ} (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hnorm : (∫ x in (0 : ℝ)..1, ϱ x) = 1) :
    ∃ (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
      (gates : List (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)),
      IsQuantumCircuit U gates ∧ gates.length = 2 ^ n - 1 ∧
      ∀ k : Fin (2 ^ n),
        quantumLaw (Q.evolve U) Q.obs (Q.eigenvalue k) =
          ∫ x in dyadicPoint n k.val..dyadicPoint n (k.val + 1), ϱ x := by
  obtain ⟨_, hdecomp, _⟩ := rudolph_grover_proposition hn hint hnonneg hnorm
  obtain ⟨U, gates, hcirc, hlen, hlaw⟩ := grover_rudolph_trig_circuit hn hQ (groverAngle ϱ)
  exact ⟨U, gates, hcirc, hlen, fun k => (hlaw k).trans (hdecomp k).symm⟩

/-- Concrete instantiation of Theorem 4.1 on `canonicalUDQC n` (eigenvalues $2^k$). -/
theorem grover_rudolph_canonicalUDQC {n : ℕ} (hn : 1 ≤ n)
    {ϱ : ℝ → ℝ} (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hnorm : (∫ x in (0 : ℝ)..1, ϱ x) = 1) :
    ∃ (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
      (gates : List (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)),
      IsQuantumCircuit U gates ∧ gates.length = 2 ^ n - 1 ∧
      ∀ k : Fin (2 ^ n),
        quantumLaw ((canonicalUDQC n).evolve U) (canonicalUDQC n).obs ((2 : ℝ) ^ k.val) =
          ∫ x in dyadicPoint n k.val..dyadicPoint n (k.val + 1), ϱ x := by
  obtain ⟨U, gates, hcirc, hlen, hlaw⟩ :=
    grover_rudolph hn (isComputationalNonDegenerate_canonicalUDQC n) hint hnonneg hnorm
  refine ⟨U, gates, hcirc, hlen, fun k => ?_⟩
  simpa [canonicalUDQC_eigenvalue] using hlaw k

/-- Literal $\mathsf{R}(\alpha)$-gate Grover--Rudolph theorem when all `groverAngle ϱ` parameters
for $m < n$ lie in $(0, \pi / 2]$. -/
theorem grover_rudolph_rot_of_mem_Ioc {n : ℕ} (hn : 1 ≤ n)
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate)
    {ϱ : ℝ → ℝ} (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hnorm : (∫ x in (0 : ℝ)..1, ϱ x) = 1)
    (hθ : ∀ {m : ℕ} (w : Fin m → Fin 2), m < n →
      groverAngle ϱ w ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    IsQuantumCircuit (groverCircuitGates rotUnitary n (groverAngle ϱ)).prod
      (groverCircuitGates rotUnitary n (groverAngle ϱ)) ∧
    (groverCircuitGates rotUnitary n (groverAngle ϱ)).length = 2 ^ n - 1 ∧
    ∀ k : Fin (2 ^ n),
      quantumLaw (Q.evolve (groverCircuitGates rotUnitary n (groverAngle ϱ)).prod)
          Q.obs (Q.eigenvalue k) =
        ∫ x in dyadicPoint n k.val..dyadicPoint n (k.val + 1), ϱ x := by
  obtain ⟨_, hdecomp, _⟩ := rudolph_grover_proposition hn hint hnonneg hnorm
  obtain ⟨hcirc, hlen, hlaw⟩ := grover_rudolph_trig_circuit_rot_of_mem_Ioc hn hQ (groverAngle ϱ) hθ
  exact ⟨hcirc, hlen, fun k => (hlaw k).trans (hdecomp k).symm⟩

/-- Reduced $\mathsf{R}(\alpha)$-gate Grover--Rudolph theorem of length $\le 2^n - 1$ for arbitrary
normalized nonnegative integrable densities $\varrho$. -/
theorem grover_rudolph_rot_le {n : ℕ} (hn : 1 ≤ n)
    {Q : UniversalDigitalQuantumComputer n} (hQ : Q.IsComputationalNonDegenerate)
    {ϱ : ℝ → ℝ} (hint : IntervalIntegrable ϱ MeasureTheory.volume 0 1)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hnorm : (∫ x in (0 : ℝ)..1, ϱ x) = 1) :
    ∃ (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
      (gates : List (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)),
      IsQuantumCircuit U gates ∧ gates.length ≤ 2 ^ n - 1 ∧
      ∀ k : Fin (2 ^ n),
        quantumLaw (Q.evolve U) Q.obs (Q.eigenvalue k) =
          ∫ x in dyadicPoint n k.val..dyadicPoint n (k.val + 1), ϱ x := by
  obtain ⟨_, hdecomp, _⟩ := rudolph_grover_proposition hn hint hnonneg hnorm
  obtain ⟨U, gates, hcirc, hlen, hlaw⟩ := grover_rudolph_trig_circuit_rot_le hQ (groverAngle ϱ)
  exact ⟨U, gates, hcirc, hlen, fun k => (hlaw k).trans (hdecomp k).symm⟩

/-- Counterexample when the UDQC observable is degenerate ($n = 1$, $A_0 = I_2$): for the uniform
density $\varrho(x) = 1$, $\int_0^{1/2} \varrho(x)\,dx = 1 / 2$, yet for EVERY unitary $U \in
\mathrm{U}(2)$ and EVERY outcome $x \in \mathbb{R}$ (in particular `Q.eigenvalue 0`),
`quantumLaw (Q.evolve U) Q.obs x ≠ 1 / 2`. -/
theorem grover_rudolph_degenerate_udqc_counterexample :
    ∃ Q : UniversalDigitalQuantumComputer 1,
      IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 : ℝ)) ∧
      (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 ∧
      (∫ _ in dyadicPoint 1 0..dyadicPoint 1 1, (1 : ℝ)) = 1 / 2 ∧
      ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
        quantumLaw (Q.evolve U) Q.obs 1 = 1 ∧
          quantumLaw (Q.evolve U) Q.obs (Q.eigenvalue 0) ≠ 1 / 2 := by
  let Q : UniversalDigitalQuantumComputer 1 := ⟨fun _ => 1, fun _ => Matrix.isHermitian_one⟩
  have hQobs : Q.obs = 1 := by
    rw [UniversalDigitalQuantumComputer.obs_def]
    simp [Q]
  let hH1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := Matrix.isHermitian_one
  have h1 : ∀ i : Fin 2, hH1.eigenvalues i = 1 := by
    intro i
    have hmul := hH1.mulVec_eigenvectorBasis i
    have hne : (hH1.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have h0' : hH1.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
      have hn1 := (hH1.eigenvectorBasis.orthonormal).1 i
      rw [h0'] at hn1
      simp at hn1
    rw [Matrix.one_mulVec] at hmul
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hjeq := congrFun hmul j
    rw [Pi.smul_apply, RCLike.real_smul_eq_coe_mul] at hjeq
    have hc : ((hH1.eigenvalues i : ℝ) : ℂ) = 1 :=
      mul_right_cancel₀ hj (hjeq.symm.trans (one_mul _).symm)
    exact Complex.ofReal_injective hc
  refine ⟨Q, intervalIntegrable_const, fun _ _ => zero_le_one, by simp,
    by norm_num [dyadicPoint_def], fun U => ?_⟩
  have hdm : (Q.evolve U).IsDensityMatrix := by
    rw [Q.evolve_eq]
    exact stateEvolution_isDensityMatrix U
      (mem_densityMatrixOfRank_iff.mp (udqcInitialState_mem_densityMatrixOfRank_one 1)).1
  have himg : Finset.univ.image hH1.eigenvalues = {1} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, h1]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  have hev1 : spectralEvent (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
    have hsum := sum_spectralEvent_eq_one hH1
    rwa [himg, Finset.sum_singleton] at hsum
  have hlaw1 : quantumLaw (Q.evolve U) Q.obs 1 = 1 := by
    rw [hQobs, quantumLaw_eq_re_trace_mul hdm.isHermitian, hev1, Matrix.mul_one,
      hdm.trace, Complex.one_re]
  refine ⟨hlaw1, ?_⟩
  by_cases hx1 : Q.eigenvalue 0 = 1
  · rw [hx1, hlaw1]; norm_num
  · have hnot : Q.eigenvalue 0 ∉ spectrum ℝ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hH1.spectrum_real_eq_range_eigenvalues, Set.mem_range, not_exists]
      intro i; rw [h1 i]; exact Ne.symm hx1
    rw [hQobs, quantumLaw_eq_zero_of_not_mem_spectrum _ _ hnot]
    norm_num

/-! ### 5. Section 4.3: Powers-of-two 3-qubit quantum circuit -/

/-- Repaired 4-gate quantum circuit of Section 4.3 (lines 1571--1595) preparing
$\frac{1}{\sqrt{3}}(\ket{100} + \ket{010} + \ket{001})$ after dropping the three identity gates at
$\theta_1 = \theta_{10} = \theta_{01} = 0$. -/
noncomputable def powersOfTwoCircuitGates : List (Matrix.unitaryGroup (Fin (2 ^ 3)) ℂ) :=
  [prefixControlGateEmbedding (0 : Fin 3) ![0, 0] (rotUnitary (Real.pi / 2)),
   prefixControlGateEmbedding (0 : Fin 3) ![1, 1] (rotUnitary (Real.pi / 2)),
   prefixControlGateEmbedding (1 : Fin 3) ![0] (rotUnitary (Real.pi / 4)),
   prefixControlGateEmbedding (2 : Fin 3) ![] (rotUnitary (Real.arccos (Real.sqrt (2 / 3))))]

private lemma binaryEquiv_two_vals :
    binaryEquiv 2 0 = ![0, 0] ∧ binaryEquiv 2 1 = ![1, 0] ∧
      binaryEquiv 2 2 = ![0, 1] ∧ binaryEquiv 2 3 = ![1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; rw [binaryEquiv_apply]; fin_cases i <;> decide)

private lemma binaryEquiv_one_vals :
    binaryEquiv 1 0 = ![0] ∧ binaryEquiv 1 1 = ![1] := by
  refine ⟨?_, ?_⟩ <;> (ext i; rw [binaryEquiv_apply]; fin_cases i; decide)

private lemma groverCircuitGates_three_eq (g : ℝ → Matrix.unitaryGroup (Fin 2) ℂ)
    (θ : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) :
    groverCircuitGates g 3 θ =
      [prefixControlGateEmbedding (0 : Fin 3) ![0, 0] (g (θ (![0, 0] : Fin 2 → Fin 2))),
       prefixControlGateEmbedding (0 : Fin 3) ![1, 0] (g (θ (![1, 0] : Fin 2 → Fin 2))),
       prefixControlGateEmbedding (0 : Fin 3) ![0, 1] (g (θ (![0, 1] : Fin 2 → Fin 2))),
       prefixControlGateEmbedding (0 : Fin 3) ![1, 1] (g (θ (![1, 1] : Fin 2 → Fin 2))),
       prefixControlGateEmbedding (1 : Fin 3) ![0] (g (θ (![0] : Fin 1 → Fin 2))),
       prefixControlGateEmbedding (1 : Fin 3) ![1] (g (θ (![1] : Fin 1 → Fin 2))),
       prefixControlGateEmbedding (2 : Fin 3) ![] (g (θ (![] : Fin 0 → Fin 2)))] := by
  obtain ⟨hb20, hb21, hb22, hb23⟩ := binaryEquiv_two_vals
  obtain ⟨hb10, hb11⟩ := binaryEquiv_one_vals
  have hfr3 : List.finRange 3 = [(0 : Fin 3), 1, 2] := by decide
  have hfr4 : List.finRange 4 = [(0 : Fin 4), 1, 2, 3] := by decide
  have hfr2 : List.finRange 2 = [(0 : Fin 2), 1] := by decide
  have hfr1 : List.finRange 1 = [(0 : Fin 1)] := by decide
  have hw0 : binaryEquiv 0 0 = ![] := by ext i; exact Fin.elim0 i
  rw [groverCircuitGates_def, hfr3]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, groverStageGates,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceSub, Nat.reducePow]
  rw [hfr4, hfr2, hfr1]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    hb20, hb21, hb22, hb23, hb10, hb11, hw0]

theorem powersOfTwoCircuitGates_prod_eq :
    powersOfTwoCircuitGates.prod =
      (groverCircuitGates rotUnitary 3 (groverAngle powersOfTwoDensity)).prod := by
  rw [groverCircuitGates_three_eq]
  simp only [groverAngle_powersOfTwoDensity_zero_zero, groverAngle_powersOfTwoDensity_one_zero,
    groverAngle_powersOfTwoDensity_zero_one, groverAngle_powersOfTwoDensity_one_one,
    groverAngle_powersOfTwoDensity_zero, groverAngle_powersOfTwoDensity_one,
    groverAngle_powersOfTwoDensity_nil ![], rotUnitary_zero, map_one,
    List.prod_cons, List.prod_nil, mul_one, one_mul, powersOfTwoCircuitGates]

/-- Repaired Section 4.3 theorem: `powersOfTwoCircuitGates` is a valid quantum circuit of exact
length $4$, maps $\ket{b_3(0)}$ to $\frac{1}{\sqrt{3}}(\ket{b_3(1)} + \ket{b_3(2)} + \ket{b_3(4)})$,
and realizes `powersOfTwoDensity` on any computational-basis non-degenerate 3-qubit UDQC. -/
theorem powersOfTwo_repaired_circuit {Q : UniversalDigitalQuantumComputer 3}
    (hQ : Q.IsComputationalNonDegenerate) :
    IsQuantumCircuit powersOfTwoCircuitGates.prod powersOfTwoCircuitGates ∧
    powersOfTwoCircuitGates.length = 4 ∧
    powersOfTwoCircuitGates.prod.1 *ᵥ ketBasis 3 0 = powersOfTwoStateVec.ofLp ∧
    ∀ k : Fin 8,
      quantumLaw (Q.evolve powersOfTwoCircuitGates.prod) Q.obs (Q.eigenvalue k) =
        ∫ x in dyadicPoint 3 k.val..dyadicPoint 3 (k.val + 1), powersOfTwoDensity x := by
  have hvec : powersOfTwoCircuitGates.prod.1 *ᵥ ketBasis 3 0 = powersOfTwoStateVec.ofLp := by
    rw [powersOfTwoCircuitGates_prod_eq]
    ext k
    rw [groverCircuit_mulVec_ketBasis_zero rotUnitary_mulVec_ketBit_zero, ← Complex.ofReal_prod,
      powersOfTwoStateVec_apply]
    have hnonneg : 0 ≤ ∏ j : Fin 3, trigAmp (binaryEquiv 3 k j)
        (groverAngle powersOfTwoDensity (bitSuffix (binaryEquiv 3 k) j)) :=
      Finset.prod_nonneg fun j _ =>
        trigAmp_nonneg_of_mem_Icc (groverAngle_mem_Icc _ _) _
    have hsq : (∏ j : Fin 3, trigAmp (binaryEquiv 3 k j)
        (groverAngle powersOfTwoDensity (bitSuffix (binaryEquiv 3 k) j))) ^ 2 =
        if k ∈ ({1, 2, 4} : Finset (Fin 8)) then (1 / 3 : ℝ) else 0 := by
      rw [← Finset.prod_pow, prod_trigAmp_groverAngle_powersOfTwoDensity_sq]
    have hval := (Real.sqrt_sq hnonneg).symm.trans (congrArg Real.sqrt hsq)
    rw [hval]
    split_ifs
    · rw [one_div, Real.sqrt_inv, Complex.ofReal_inv]
    · simp
  have hprod_ne : powersOfTwoCircuitGates.prod ≠ 1 := by
    intro h1
    have h0 := congrFun (congrArg
      (fun U : Matrix.unitaryGroup (Fin (2 ^ 3)) ℂ => U.1 *ᵥ ketBasis 3 0) h1) 0
    rw [hvec, Submonoid.coe_one, Matrix.one_mulVec] at h0
    have h0' : powersOfTwoStateVec 0 = 1 := by
      simp only [ketBasis_apply, ↓reduceIte] at h0
      exact h0
    rw [powersOfTwoStateVec_apply] at h0'
    norm_num at h0'
  have hpi2_Ioc : Real.pi / 2 ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hpi4_Ioc : Real.pi / 4 ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harc_Ioc : Real.arccos (Real.sqrt (2 / 3)) ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) := by
    refine ⟨Real.arccos_pos.mpr ?_, Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)⟩
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnot_diag_of_Ioc : ∀ {α : ℝ}, α ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) →
      ¬ ((rotUnitary α).1 1 0 = 0 ∧ (rotUnitary α).1 0 0 = (rotUnitary α).1 1 1) := by
    intro α hα h
    have hs := h.1
    simp only [coe_rotUnitary, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Complex.ofReal_eq_zero] at hs
    linarith [Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])]
  have hc12 : prefixControlGateEmbedding (0 : Fin 3) ![0, 0] (rotUnitary (Real.pi / 2)) *
      prefixControlGateEmbedding (0 : Fin 3) ![1, 1] (rotUnitary (Real.pi / 2)) ≠ 1 :=
    prefixControlGateEmbedding_mul_ne_one_same (0 : Fin 3) (by decide)
      (rotUnitary_ne_one_of_mem_Ioc hpi2_Ioc)
  have hc23 : prefixControlGateEmbedding (0 : Fin 3) ![1, 1] (rotUnitary (Real.pi / 2)) *
      prefixControlGateEmbedding (1 : Fin 3) ![0] (rotUnitary (Real.pi / 4)) ≠ 1 :=
    prefixControlGateEmbedding_mul_ne_one_cross (j := (0 : Fin 3)) (j' := (1 : Fin 3)) (by decide)
      ![1, 1] ![0] (hnot_diag_of_Ioc hpi2_Ioc)
  have hc34 : prefixControlGateEmbedding (1 : Fin 3) ![0] (rotUnitary (Real.pi / 4)) *
      prefixControlGateEmbedding (2 : Fin 3) ![]
        (rotUnitary (Real.arccos (Real.sqrt (2 / 3)))) ≠ 1 :=
    prefixControlGateEmbedding_mul_ne_one_cross (j := (1 : Fin 3)) (j' := (2 : Fin 3)) (by decide)
      ![0] ![] (hnot_diag_of_Ioc hpi4_Ioc)
  have hcirc : IsQuantumCircuit powersOfTwoCircuitGates.prod powersOfTwoCircuitGates := by
    rw [isQuantumCircuit_iff]
    refine ⟨iff_of_false (by decide) hprod_ne, ?_, ?_, rfl⟩
    · intro G hG
      simp only [powersOfTwoCircuitGates, List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl
      · exact ⟨prefixControlGateEmbedding_mem_elementaryQuantumGates (n := 3) _ _ _,
          fun h => rotUnitary_ne_one_of_mem_Ioc hpi2_Ioc
            ((prefixControlGateEmbedding _ _).injective (h.trans (map_one _).symm))⟩
      · exact ⟨prefixControlGateEmbedding_mem_elementaryQuantumGates (n := 3) _ _ _,
          fun h => rotUnitary_ne_one_of_mem_Ioc hpi2_Ioc
            ((prefixControlGateEmbedding _ _).injective (h.trans (map_one _).symm))⟩
      · exact ⟨prefixControlGateEmbedding_mem_elementaryQuantumGates (n := 3) _ _ _,
          fun h => rotUnitary_ne_one_of_mem_Ioc hpi4_Ioc
            ((prefixControlGateEmbedding _ _).injective (h.trans (map_one _).symm))⟩
      · exact ⟨prefixControlGateEmbedding_mem_elementaryQuantumGates (n := 3) _ _ _,
          fun h => rotUnitary_ne_one_of_mem_Ioc harc_Ioc
            ((prefixControlGateEmbedding _ _).injective (h.trans (map_one _).symm))⟩
    · exact List.IsChain.cons_cons hc12 (List.IsChain.cons_cons hc23
        (List.IsChain.cons_cons hc34 (List.IsChain.singleton _)))
  refine ⟨hcirc, rfl, hvec, fun k => ?_⟩
  rw [Q.evolve_eq, stateEvolution_udqcInitialState, hvec,
    (example2_powersOfTwo_quantumLaw hQ k).2, integral_powersOfTwoDensity_dyadic]

/-- Literal 4-gate circuit printed on line 1593 of `arXiv:2503.13388v5` (with $\theta_0 = \pi / 2$
in place of $\pi / 4$ and $\theta = \pi / 6$ in place of $\arccos\sqrt{2/3}$). -/
noncomputable def powersOfTwoLiteralCircuitGates : List (Matrix.unitaryGroup (Fin (2 ^ 3)) ℂ) :=
  [prefixControlGateEmbedding (0 : Fin 3) ![0, 0] (rotUnitary (Real.pi / 2)),
   prefixControlGateEmbedding (0 : Fin 3) ![1, 1] (rotUnitary (Real.pi / 2)),
   prefixControlGateEmbedding (1 : Fin 3) ![0] (rotUnitary (Real.pi / 2)),
   prefixControlGateEmbedding (2 : Fin 3) ![] (rotUnitary (Real.pi / 6))]

/-- Counterexample for line 1593: the literal circuit `powersOfTwoLiteralCircuitGates` gives
probability $0 \ne 1 / 3$ at $k = 1$ ($\ket{100}$). -/
theorem powersOfTwo_literal_circuit_counterexample :
    quantumLaw ((canonicalUDQC 3).evolve powersOfTwoLiteralCircuitGates.prod)
        (canonicalUDQC 3).obs ((canonicalUDQC 3).eigenvalue 1) = 0 ∧
      quantumLaw ((canonicalUDQC 3).evolve powersOfTwoLiteralCircuitGates.prod)
        (canonicalUDQC 3).obs ((canonicalUDQC 3).eigenvalue 1) ≠ 1 / 3 := by
  let θLit : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ := fun {m} w =>
    match m with
    | 0 => Real.pi / 6
    | 1 => if w 0 = 0 then Real.pi / 2 else 0
    | 2 => if w 0 = w 1 then Real.pi / 2 else 0
    | _ + 3 => 0
  have hprod_eq : powersOfTwoLiteralCircuitGates.prod =
      (groverCircuitGates rotUnitary 3 θLit).prod := by
    rw [groverCircuitGates_three_eq]
    simp [θLit, rotUnitary_zero, powersOfTwoLiteralCircuitGates]
  have hlaw0 : quantumLaw ((canonicalUDQC 3).evolve powersOfTwoLiteralCircuitGates.prod)
      (canonicalUDQC 3).obs ((canonicalUDQC 3).eigenvalue 1) = 0 := by
    rw [hprod_eq, quantumLaw_groverCircuitGates rotUnitary_mulVec_ketBit_zero
      (isComputationalNonDegenerate_canonicalUDQC 3) θLit 1]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 3)) ?_
    have hb31 : binaryEquiv 3 1 = ![1, 0, 0] := by
      ext i; rw [binaryEquiv_apply]; fin_cases i <;> decide
    have hsuf1 : bitSuffix (![1, 0, 0] : Fin 3 → Fin 2) 1 = ![0] := by
      ext i; rw [bitSuffix_apply]; fin_cases i; rfl
    rw [hb31, hsuf1]
    simp [θLit, Real.cos_pi_div_two]
  exact ⟨hlaw0, by rw [hlaw0]; norm_num⟩

/-! ### 6. Section 4.4: Tent-density 3-qubit circuit and Figure `fig:quantikz-circuit` -/

/-- The 7-gate 3-qubit Grover--Rudolph rotation circuit for `tentDensity` (Section 4.4, lines
1681--1683, and Figure `fig:quantikz-circuit`, lines 1707--1710). -/
noncomputable def tentCircuitGates : List (Matrix.unitaryGroup (Fin (2 ^ 3)) ℂ) :=
  groverCircuitGates rotUnitary 3 (groverAngle tentDensity)

/-- Explicit 7-gate expansion of `tentCircuitGates` matching Figure `fig:quantikz-circuit` and
lines 1674--1683. -/
theorem tentCircuitGates_eq_explicit :
    tentCircuitGates =
      [prefixControlGateEmbedding (0 : Fin 3) ![0, 0] (rotUnitary (Real.pi / 3)),
       prefixControlGateEmbedding (0 : Fin 3) ![1, 0]
         (rotUnitary (Real.arccos (Real.sqrt 15 / 6))),
       prefixControlGateEmbedding (0 : Fin 3) ![0, 1]
         (rotUnitary (Real.arccos (Real.sqrt 21 / 6))),
       prefixControlGateEmbedding (0 : Fin 3) ![1, 1] (rotUnitary (Real.pi / 6)),
       prefixControlGateEmbedding (1 : Fin 3) ![0] (rotUnitary (Real.pi / 3)),
       prefixControlGateEmbedding (1 : Fin 3) ![1] (rotUnitary (Real.pi / 6)),
       prefixControlGateEmbedding (2 : Fin 3) ![] (rotUnitary (Real.pi / 4))] := by
  rw [tentCircuitGates, groverCircuitGates_three_eq]
  simp only [groverAngle_tentDensity_zero_zero, groverAngle_tentDensity_one_zero,
    groverAngle_tentDensity_zero_one, groverAngle_tentDensity_one_one,
    groverAngle_tentDensity_zero, groverAngle_tentDensity_one,
    groverAngle_tentDensity_nil ![]]

/-- Section 4.4 main result: `tentCircuitGates` is a valid quantum circuit of exact length $7$
whose output measurement law on any computational-basis non-degenerate 3-qubit UDQC equals
$\int_{k/8}^{(k+1)/8} \varrho(x)\,dx = (1/32, 3/32, 5/32, 7/32, 7/32, 5/32, 3/32, 1/32)_k$. -/
theorem tentDensity_grover_rudolph_circuit {Q : UniversalDigitalQuantumComputer 3}
    (hQ : Q.IsComputationalNonDegenerate) :
    IsQuantumCircuit tentCircuitGates.prod tentCircuitGates ∧
    tentCircuitGates.length = 7 ∧
    ∀ k : Fin 8,
      quantumLaw (Q.evolve tentCircuitGates.prod) Q.obs (Q.eigenvalue k) =
        (∫ x in dyadicPoint 3 k.val..dyadicPoint 3 (k.val + 1), tentDensity x) ∧
      quantumLaw (Q.evolve tentCircuitGates.prod) Q.obs (Q.eigenvalue k) =
        (![1 / 32, 3 / 32, 5 / 32, 7 / 32, 7 / 32, 5 / 32, 3 / 32, 1 / 32] : Fin 8 → ℝ) k := by
  obtain ⟨hcirc, hlen, hlaw⟩ := grover_rudolph_rot_of_mem_Ioc (n := 3) (by omega) hQ
    intervalIntegrable_tentDensity tentDensity_nonneg integral_tentDensity_unit
    fun w hm => groverAngle_tentDensity_mem_Ioc w hm
  refine ⟨hcirc, hlen, fun k => ⟨hlaw k, (hlaw k).trans (integral_tentDensity_dyadic k)⟩⟩

/-- Clarification for line 1621: under the unevolved initial state `Q.initState` ($\rho_0$),
$\mathbb{P}_{\rho_0}(A = \lambda_{b_3(0)}) = 1 \ne 1 / 32 = \int_0^{1/8} \varrho(x)\,dx$. -/
theorem tentDensity_initialState_law_ne {Q : UniversalDigitalQuantumComputer 3}
    (hQ : Q.IsComputationalNonDegenerate) :
    quantumLaw Q.initState Q.obs (Q.eigenvalue 0) = 1 ∧
      quantumLaw Q.initState Q.obs (Q.eigenvalue 0) ≠
        ∫ x in dyadicPoint 3 0..dyadicPoint 3 1, tentDensity x := by
  have h1 : quantumLaw Q.initState Q.obs (Q.eigenvalue 0) = 1 := by
    have hex := (example1_udqc_identity_law hQ 0).2
    rw [Q.evolve_eq, stateEvolution_one, ← Q.initState_def] at hex
    simp only [↓reduceIte] at hex
    exact hex
  have hint0 : (∫ x in dyadicPoint 3 0..dyadicPoint 3 1, tentDensity x) = 1 / 32 :=
    integral_tentDensity_dyadic 0
  exact ⟨h1, by rw [h1, hint0]; norm_num⟩

end Papers.arxiv_2503_13388
