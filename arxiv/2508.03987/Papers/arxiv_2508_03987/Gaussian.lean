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

public import Papers.arxiv_2508_03987.PhaseAndExp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian State-Preparation Circuits (Half, Full Symmetric, Merged, and Fixed-Window)

Exact circuit constructions and state-preparation proofs for the half-Gaussian window operator,
single-qubit rotation merge (Figure 7), full symmetric `n`-qubit Gaussian state-preparation circuit
(Equation 13, Figure 8, Abstract), and fixed-window `β`-Gaussian reparameterization (Section 2.3)
from `arXiv:2508.03987`.

## Main results

* `Papers.arxiv_2508_03987.halfGaussWindow_eval`: exact diagonal block-encoding
  `D = ∑_x α^{x²} |x⟩⟨x|` applied to any initial `m`-qubit state (`main.tex:209`).
* `Papers.arxiv_2508_03987.halfGaussianCircuit_isStatePreparation`: unoptimized half-Gaussian
  state preparation (Figure 6, `main.tex:212`).
* `Papers.arxiv_2508_03987.mergePairCircuit_isStatePreparation`: Figure 7 equivalence between
  `A_m` + `CB_n` post-selected on `|0⟩` and the single rotation `A(log₂(2^m + 2^n))`
  (`main.tex:223-227`).
* `Papers.arxiv_2508_03987.fullGaussianCircuit_isStatePreparation`: main full symmetric
  `(m + 1)`-qubit Gaussian state-preparation theorem using `m` single-qubit rotations,
  `m(m - 1)/2` doubly-controlled rotations, `1` Hadamard, and `m` open-controlled CNOTs
  (Equation 13, Figure 8, Abstract, `main.tex:35, 219-238`).
* `Papers.arxiv_2508_03987.fullGaussSubnorm_gt_unmerged`: merging single-qubit controlled
  rotations into the initial `A`-rotations strictly boosts subnormalization for `m ≥ 1`.
* `Papers.arxiv_2508_03987.betaGaussianUnnorm_eq_gaussianUnnorm`: equivalence between the
  fixed-window `β`-Gaussian and Equation 13 via `α = β^{(2^n - 1)^{-2}}` (`main.tex:122`).
-/

public section

namespace Papers.arxiv_2508_03987

open Cslib.Quantum Finset

/-! ### Half-Gaussian Window Operator and State Preparation (Section 3.4, Figure 6) -/

/-- Number of persistent ancillas used by the unoptimized `m`-qubit half-Gaussian window:
`m` for single-controlled `CB_{2j}` gates plus `m(m - 1)/2` for doubly-controlled `CCB_{j+k+1}`
gates. -/
def halfGaussAncillas (m : ℕ) : ℕ :=
  m + m * (m - 1) / 2

/-- Block-encoding gate specifications for the `m`-qubit half-Gaussian window
`D = ∑_{x=0}^{2^m-1} α^{x²} |x⟩⟨x|` (`main.tex:209`). -/
noncomputable def halfGaussWindowSpecs (m : ℕ) (α : ℝ) :
    List (BlockGateSpec (halfGaussAncillas m) m) :=
  let singleSpecs : List (BlockGateSpec (halfGaussAncillas m) m) :=
    (List.finRange m).map fun j ↦
      ⟨1, wire1 j, bGate α (2 * j.1), Fin.castAdd (m * (m - 1) / 2) j⟩
  let P := strictPairsList m
  let pairSpecs : List (BlockGateSpec (halfGaussAncillas m) m) :=
    (List.finRange (m * (m - 1) / 2)).map fun (idx : Fin (m * (m - 1) / 2)) ↦
      have hidx : idx.1 < P.length := by
        rw [strictPairsList_length]; exact idx.2
      let p := P[idx.1]'hidx
      have hp_mem : p ∈ strictPairsList m := List.getElem_mem hidx
      have hne : p.1 ≠ p.2 := ne_of_lt (mem_strictPairs.mp (mem_strictPairsList.mp hp_mem))
      ⟨2, wire2 p.1 p.2 hne, bGate α (p.1.1 + p.2.1 + 1), Fin.natAdd m idx⟩
  singleSpecs ++ pairSpecs

/-- The `(halfGaussAncillas m + m)`-qubit half-Gaussian window circuit (`main.tex:209`). -/
noncomputable def halfGaussWindowCircuit (m : ℕ) (α : ℝ) : Circuit (halfGaussAncillas m + m) :=
  blockCircuit (halfGaussWindowSpecs m α)

/-- Ancilla wires of `halfGaussWindowSpecs m α` are pairwise distinct. -/
theorem halfGaussWindowSpecs_anc_nodup (m : ℕ) (α : ℝ) :
    ((halfGaussWindowSpecs m α).map BlockGateSpec.anc).Nodup := by
  unfold halfGaussWindowSpecs
  rw [List.map_append, List.map_map, List.map_map]
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact (List.nodup_finRange m).map (Fin.castAdd_injective m _)
  · exact (List.nodup_finRange _).map (Fin.natAdd_injective _ m)
  · intro u hu1 u2 hu2
    simp only [List.mem_map, List.mem_finRange, true_and] at hu1 hu2
    rcases hu1 with ⟨i, rfl⟩
    rcases hu2 with ⟨j, rfl⟩
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega

/-- Section 3.4 (`main.tex:209`): the half-Gaussian window circuit block-encodes the exact diagonal
matrix `D = ∑_{x=0}^{2^m-1} α^{x²} |x⟩⟨x|` when applied to any initial `m`-qubit state `φ`
tensored with `|0⟩^{⊗a}` on the persistent ancilla register. -/
theorem halfGaussWindow_eval (m : ℕ) {α : ℝ} (hα : |α| ≤ 1)
    (Ψ : Qubits (halfGaussAncillas m + m)) (φ : Qubits m)
    (hinit : ∀ z : Fin (halfGaussAncillas m + m) → Bool,
      Ψ.ofLp z =
        if ∀ i : Fin (halfGaussAncillas m), z (Fin.castAdd m i) = false then
          φ.ofLp (fun j ↦ z (Fin.natAdd (halfGaussAncillas m) j))
        else 0)
    (x : Fin m → Bool) :
    ((halfGaussWindowCircuit m α).eval Ψ).ofLp (Fin.append (fun _ ↦ false) x) =
      ((α ^ (natOfBits x ^ 2) : ℝ) : ℂ) * φ.ofLp x := by
  let a := halfGaussAncillas m
  have hzero : ∀ s ∈ halfGaussWindowSpecs m α, ∀ z : Fin (a + m) → Bool,
      z (Fin.castAdd m s.anc) = true → Ψ.ofLp z = 0 := by
    intro s _ z hz
    have hnot : ¬(∀ i : Fin (halfGaussAncillas m), z (Fin.castAdd m i) = false) := by
      push Not; exact ⟨s.anc, by simp [hz]⟩
    rw [hinit z]
    simp only [eq_false hnot, ↓reduceIte]
  have hy_anc : ∀ s ∈ halfGaussWindowSpecs m α,
      (Fin.append (fun _ : Fin a ↦ false) x) (Fin.castAdd m s.anc) = false :=
    fun s _ ↦ Fin.append_left _ _ s.anc
  rw [halfGaussWindowCircuit,
    eval_blockCircuit_of_fresh_ancillas _ (halfGaussWindowSpecs_anc_nodup m α) Ψ hzero _ hy_anc]
  have hΨx : Ψ.ofLp (Fin.append (fun _ : Fin a ↦ false) x) = φ.ofLp x := by
    have hall : ∀ i : Fin (halfGaussAncillas m),
        (Fin.append (fun _ : Fin a ↦ false) x) (Fin.castAdd m i) = false :=
      fun i ↦ Fin.append_left _ _ i
    rw [hinit]
    simp only [eq_true hall, ↓reduceIte]
    exact congrArg φ.ofLp (funext fun j ↦ Fin.append_right _ _ j)
  rw [hΨx]
  congr 1
  unfold halfGaussWindowSpecs
  rw [List.map_append, List.prod_append]
  have hprod1 : ((List.map (fun j : Fin m ↦
      ({ arity := 1, ctrl := wire1 j, gate := bGate α (2 * j.1),
         anc := Fin.castAdd (m * (m - 1) / 2) j } : BlockGateSpec a m))
      (List.finRange m)).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin a ↦ false) x) (Fin.natAdd a (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1).prod = ((∏ j : Fin m, α ^ (4 ^ (j : ℕ) * bitNat (x j)) : ℝ) : ℂ) := by
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have hmap : (List.finRange m).map (fun j : Fin m ↦
        if ∀ i : Fin 1, (Fin.append (fun _ : Fin a ↦ false) x) (Fin.natAdd a (wire1 j i)) = true
        then (bGate α (2 * j.1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ false) (fun _ ↦ false)
        else 1) =
        (List.finRange m).map (fun j : Fin m ↦ ((α ^ (4 ^ j.1 * bitNat (x j)) : ℝ) : ℂ)) := by
      refine List.map_congr_left fun j _ ↦ ?_
      rw [bGate_apply hα]
      have hcond : (∀ i : Fin 1, (Fin.append (fun _ : Fin a ↦ false) x)
          (Fin.natAdd a (wire1 j i)) = true) ↔ x j = true := by
        simp only [wire1_apply, Fin.append_right, forall_const]
      rw [if_congr hcond rfl rfl]
      have h4 : (2 ^ (2 * j.1) : ℕ) = 4 ^ j.1 := by rw [pow_mul]; norm_num
      cases hx : x j <;> simp [h4]
    rw [hmap, ← Fin.prod_univ_def]
    norm_cast
  let P := strictPairsList m
  have hPlen : P.length = m * (m - 1) / 2 := strictPairsList_length m
  have hprod2 : ((List.map (fun idx : Fin (m * (m - 1) / 2) ↦
      let hidx : idx.1 < P.length := by rw [hPlen]; exact idx.2
      let p := P[idx.1]'hidx
      let hne : p.1 ≠ p.2 := ne_of_lt (mem_strictPairs.mp
        (mem_strictPairsList.mp (List.getElem_mem hidx)))
      ({ arity := 2, ctrl := wire2 p.1 p.2 hne, gate := bGate α (p.1.1 + p.2.1 + 1),
         anc := Fin.natAdd m idx } : BlockGateSpec a m))
      (List.finRange (m * (m - 1) / 2))).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin a ↦ false) x) (Fin.natAdd a (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1).prod =
      ((∏ p ∈ strictPairs m,
        α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (x p.1) * bitNat (x p.2))) : ℝ) : ℂ) := by
    have hmap : ((List.map (fun idx : Fin (m * (m - 1) / 2) ↦
        let hidx : idx.1 < P.length := by rw [hPlen]; exact idx.2
        let p := P[idx.1]'hidx
        let hne : p.1 ≠ p.2 := ne_of_lt (mem_strictPairs.mp
          (mem_strictPairsList.mp (List.getElem_mem hidx)))
        ({ arity := 2, ctrl := wire2 p.1 p.2 hne, gate := bGate α (p.1.1 + p.2.1 + 1),
           anc := Fin.natAdd m idx } : BlockGateSpec a m))
        (List.finRange (m * (m - 1) / 2))).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) x) (Fin.natAdd a (s.ctrl i)) = true then
          (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1) =
        P.map (fun p ↦
          ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) +
            1) * (bitNat (x p.1) * bitNat (x p.2))) : ℝ) : ℂ)) := by
      rw [List.map_map]
      refine List.ext_getElem (by simp [hPlen]) fun idx h1 h2 ↦ ?_
      have h2' : idx < P.length := by simpa using h2
      have hne_idx : (P[idx]'h2').1 ≠ (P[idx]'h2').2 :=
        ne_of_lt (mem_strictPairs.mp (mem_strictPairsList.mp (List.getElem_mem h2')))
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.val_cast]
      have hcond : (∀ i : Fin 2, (Fin.append (fun _ : Fin a ↦ false) x)
          (Fin.natAdd a (wire2 (P[idx]'h2').1 (P[idx]'h2').2 hne_idx i)) = true) ↔
          (x (P[idx]'h2').1 = true ∧ x (P[idx]'h2').2 = true) := by
        simp only [Fin.forall_fin_two, Fin.isValue, wire2_zero, wire2_one, Fin.append_right]
      rw [bGate_apply hα, if_congr hcond rfl rfl]
      cases hx1 : x (P[idx]'h2').1 <;> cases hx2 : x (P[idx]'h2').2 <;> simp
    rw [hmap]
    have hsort : (P.map fun p ↦
        ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) +
          1) * (bitNat (x p.1) * bitNat (x p.2))) : ℝ) : ℂ)).prod =
        ∏ p ∈ strictPairs m,
          ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) +
            1) * (bitNat (x p.1) * bitNat (x p.2))) : ℝ) : ℂ) :=
      prod_strictPairsList m _
    rw [hsort]
    norm_cast
  rw [hprod1, hprod2]
  norm_cast
  exact (pow_natOfBits_sq α x).symm

/-- Unoptimized `m`-qubit half-Gaussian state-preparation circuit (Figure 6, `main.tex:212`):
`H^{⊗m}` on the data register followed by the half-Gaussian window. -/
noncomputable def halfGaussianCircuit (m : ℕ) (α : ℝ) :
    Circuit (halfGaussAncillas m + m) :=
  dataHadamardLayer (halfGaussAncillas m) m ++ halfGaussWindowCircuit m α

/-- Figure 6 (`main.tex:209-214`): for `|α| ≤ 1`, `halfGaussianCircuit m α` prepares
`halfGaussianState m α` with subnormalization `2^{-m/2} ‖halfGaussianUnnorm m α‖`. -/
theorem halfGaussianCircuit_isStatePreparation (m : ℕ) {α : ℝ} (hα : |α| ≤ 1) :
    IsStatePreparation (a_c := 0) (a_p := halfGaussAncillas m)
      (halfGaussianCircuit m α)
      ((((Real.sqrt (2 ^ m : ℝ))⁻¹ * ‖halfGaussianUnnorm m α‖ : ℝ) : ℂ))
      (halfGaussianState m α) := by
  let a := halfGaussAncillas m
  refine isStatePreparation_of_postselect (norm_halfGaussianState m α)
    (fun y hy ↦ absurd (Subsingleton.elim _ _) hy) fun x ↦ ?_
  rw [joinRegister_zero_clean, halfGaussianCircuit, Circuit.run, Circuit.eval_append]
  let ψ_had := (dataHadamardLayer a m).run (fun _ ↦ false)
  let φ_unif : Qubits m := WithLp.toLp 2 fun _ ↦ (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ)
  have hhad_init : ∀ z : Fin (a + m) → Bool,
      ψ_had.ofLp z =
        if ∀ i : Fin a, z (Fin.castAdd m i) = false then
          φ_unif.ofLp (fun j ↦ z (Fin.natAdd a j))
        else 0 := fun z ↦ dataHadamardLayer_run a m z
  change ((halfGaussWindowCircuit m α).eval ψ_had).ofLp (Fin.append (fun _ : Fin a ↦ false) x) = _
  rw [halfGaussWindow_eval m hα ψ_had φ_unif hhad_init x]
  have hnorm_pos : 0 < ‖halfGaussianUnnorm m α‖ := by
    nlinarith [halfGaussianUnnorm_norm_sq_pos m α, norm_nonneg (halfGaussianUnnorm m α)]
  have hcancel : (‖halfGaussianUnnorm m α‖ : ℂ) * ((‖halfGaussianUnnorm m α‖⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hnorm_pos.ne'
  rw [halfGaussianState_apply]
  simp only [φ_unif, Complex.ofReal_mul]
  calc ((α ^ (natOfBits x ^ 2) : ℝ) : ℂ) * (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ)
      = (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) *
          ((‖halfGaussianUnnorm m α‖ : ℂ) * ((‖halfGaussianUnnorm m α‖⁻¹ : ℝ) : ℂ)) *
          ((α ^ (natOfBits x ^ 2) : ℝ) : ℂ) := by rw [hcancel, mul_one]; ring
    _ = (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) * (‖halfGaussianUnnorm m α‖ : ℂ) *
          (((‖halfGaussianUnnorm m α‖⁻¹ : ℝ) : ℂ) * ((α ^ (natOfBits x ^ 2) : ℝ) : ℂ)) := by ring

/-! ### Single-Qubit Merge Equivalence (Section 3.4, Figure 7, `main.tex:223-228`) -/

/-- Two-qubit circuit from Figure 7 (Top): wire `0` is the persistent ancilla (top qubit), wire `1`
is the data qubit (bottom qubit); applies `A_m` on wire `1` followed by `CB_n` with target on
wire `0` and control on wire `1`. -/
noncomputable def mergePairCircuit (α : ℝ) (m n : ℕ) : Circuit (1 + 1) :=
  [ placeSingle (1 : Fin 2) (aGate α m),
    ⟨2, cbGate α n, wire2 0 1 (by decide)⟩ ]

/-- The single-qubit gate `A(log₂(2^m + 2^n))` from Figure 7 (Bottom) equals
`aGateOfRatio (α^(2^m + 2^n))`. -/
theorem aGateReal_logb_add_eq (α : ℝ) (m n : ℕ) :
    aGateReal α (Real.logb 2 ((2 ^ m : ℝ) + (2 ^ n : ℝ))) =
      aGateOfRatio (α ^ (2 ^ m + 2 ^ n)) := by
  rw [aGateReal_eq_ofRatio]
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) + (2 ^ n : ℝ) := by positivity
  rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
  congr 1
  have hnat : ((2 ^ m : ℝ) + (2 ^ n : ℝ)) = ((2 ^ m + 2 ^ n : ℕ) : ℝ) := by push_cast; rfl
  rw [hnat, Real.rpow_natCast]

/-- Figure 7 equivalence (`main.tex:223-227`): applying `A_m` and `CB_n` and post-selecting the
ancilla qubit on `|0⟩` prepares the exact same 1-qubit state as the single gate
`A(log₂(2^m + 2^n))` applied to `|0⟩`, with subnormalization
`γ = √((1 + α^(2(2^m + 2^n))) / (1 + α^(2^(m+1)))) < 1` (strictly worse than the unit
subnormalization of the merged single gate when `0 < α < 1`). -/
theorem mergePairCircuit_isStatePreparation {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m n : ℕ) :
    let γ : ℝ := Real.sqrt ((1 + α ^ (2 * (2 ^ m + 2 ^ n))) / (1 + α ^ (2 ^ (m + 1))))
    γ < 1 ∧
      IsStatePreparation (a_c := 0) (a_p := 1) (mergePairCircuit α m n) (γ : ℂ)
        ((singleQubitLayer (fun _ : Fin 1 ↦
          aGateReal α (Real.logb 2 ((2 ^ m : ℝ) + (2 ^ n : ℝ))))).run (fun _ ↦ false)) := by
  intro γ
  have hden_pos : 0 < 1 + α ^ (2 ^ (m + 1)) := by positivity
  have hnum_pos : 0 < 1 + α ^ (2 * (2 ^ m + 2 ^ n)) := by positivity
  have hexp_lt : 2 ^ (m + 1) < 2 * (2 ^ m + 2 ^ n) := by
    have h2n : 0 < 2 ^ n := Nat.two_pow_pos n
    rw [pow_succ']
    omega
  have hpow_lt : α ^ (2 * (2 ^ m + 2 ^ n)) < α ^ (2 ^ (m + 1)) :=
    pow_lt_pow_right_of_lt_one₀ hα0 hα1 hexp_lt
  have hγ_lt : γ < 1 := by
    dsimp only [γ]
    rw [Real.sqrt_lt' (by norm_num)]
    rw [one_pow, div_lt_one hden_pos]
    linarith
  refine ⟨hγ_lt, ?_⟩
  let target := (singleQubitLayer (fun _ : Fin 1 ↦
    aGateReal α (Real.logb 2 ((2 ^ m : ℝ) + (2 ^ n : ℝ))))).run (fun _ ↦ false)
  refine isStatePreparation_of_postselect (Circuit.norm_run _ _)
    (fun y hy ↦ absurd (Subsingleton.elim _ _) hy) fun d ↦ ?_
  have hd_eq : joinRegister (fun _ : Fin 0 ↦ false) (fun _ : Fin 1 ↦ false) d =
      fun i : Fin 2 ↦ if i = 0 then false else d 0 := by
    rw [joinRegister_zero_clean]
    ext i
    fin_cases i
    · change Fin.append (fun _ : Fin 1 ↦ false) d (Fin.castAdd 1 0) = _
      rw [Fin.append_left]; rfl
    · change Fin.append (fun _ : Fin 1 ↦ false) d (Fin.natAdd 1 0) = _
      rw [Fin.append_right]; rfl
  rw [hd_eq, mergePairCircuit, Circuit.run]
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  let ψ1 := (placeSingle (1 : Fin 2) (aGate α m)).eval (ket (fun _ : Fin 2 ↦ false))
  have hψ1 : ∀ z : Fin 2 → Bool,
      ψ1.ofLp z =
        if z 0 = false then
          (aGate α m : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ z 1) (fun _ ↦ false)
        else 0 := by
    intro z
    dsimp only [ψ1]
    rw [eval_placeSingle, ket_apply, ket_apply]
    have hiff0 : (Function.update z 1 false = fun _ : Fin 2 ↦ false) ↔ z 0 = false := by
      simp only [funext_iff, Fin.forall_fin_two, Fin.isValue, Function.update]
      simp
    have hiff1 : ¬(Function.update z 1 true = fun _ : Fin 2 ↦ false) := by
      intro h; have := congrFun h 1; simp at this
    rw [if_congr hiff0 rfl rfl]
    simp only [eq_false hiff1, ↓reduceIte, mul_zero, add_zero]
    split_ifs <;> simp
  set y0 : Fin 2 → Bool := fun i ↦ if i = 0 then false else d 0
  have hcb_eval : ((⟨2, cbGate α n, wire2 0 1 (by decide)⟩ : PlacedGate 2).eval ψ1).ofLp y0 =
      (cbGate α n : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (fun i ↦ if i = 0 then false else d 0)
        (fun i ↦ if i = 0 then false else d 0) * ψ1.ofLp y0 := by
    rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    have hsum_single : ∑ z : Fin 2 → Bool,
        ((⟨2, cbGate α n, wire2 0 1 (by decide)⟩ : PlacedGate 2).matrix :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y0 z * ψ1.ofLp z =
        ((⟨2, cbGate α n, wire2 0 1 (by decide)⟩ : PlacedGate 2).matrix :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y0 y0 * ψ1.ofLp y0 := by
      refine Finset.sum_eq_single y0 ?_ (fun h ↦ absurd (mem_univ y0) h)
      intro z _ hzy
      by_cases hz0 : z 0 = false
      · have hz1 : z 1 ≠ d 0 := by
          intro h1
          apply hzy
          ext i; fin_cases i <;> simp [y0, hz0, h1]
        have hmat : ((⟨2, cbGate α n, wire2 0 1 (by decide)⟩ : PlacedGate 2).matrix :
            Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y0 z = 0 := by
          have hall : ∀ j : Fin 2, (¬∃ i : Fin 2, wire2 (0 : Fin 2) 1 (by decide) i = j) →
              y0 j = z j := fun j hj ↦ by
            exfalso; fin_cases j
            · exact hj ⟨0, wire2_zero _ _ _⟩
            · exact hj ⟨1, wire2_one _ _ _⟩
          rw [PlacedGate.matrix_apply]
          simp only [eq_true hall, ↓reduceIte]
          rw [cbGate_apply (by rw [abs_of_pos hα0]; exact hα1.le)]
          have hcomp1 : (y0 ∘ wire2 (0 : Fin 2) 1 (by decide)) 1 = d 0 := by
            simp only [Function.comp_apply, wire2_one]; rfl
          have hcomp2 : (z ∘ wire2 (0 : Fin 2) 1 (by decide)) 1 = z 1 := by
            simp only [Function.comp_apply, wire2_one]
          rw [hcomp1, hcomp2]
          simp only [eq_false (Ne.symm hz1), ↓reduceIte]
        rw [hmat, zero_mul]
      · rw [hψ1 z]
        simp only [eq_false hz0, ↓reduceIte, mul_zero]
    rw [hsum_single]
    congr 1
    rw [PlacedGate.matrix_apply]
    have hcomp : y0 ∘ wire2 (0 : Fin 2) 1 (by decide) = fun i ↦ if i = 0 then false else d 0 := by
      ext i
      fin_cases i
      · change y0 (wire2 (0 : Fin 2) 1 (by decide) 0) = _
        rw [wire2_zero]; rfl
      · change y0 (wire2 (0 : Fin 2) 1 (by decide) 1) = _
        rw [wire2_one]; rfl
    simp [hcomp]
  rw [hcb_eval, hψ1 y0]
  have hy0_0 : y0 0 = false := rfl
  simp only [eq_true hy0_0, ↓reduceIte]
  have htarget_eval : target.ofLp d =
      (((Real.sqrt (1 + α ^ (2 * (2 ^ m + 2 ^ n))))⁻¹ : ℝ) : ℂ) *
        (if d 0 = false then 1 else ((α ^ (2 ^ m + 2 ^ n) : ℝ) : ℂ)) := by
    dsimp only [target]
    rw [eval_singleQubitLayer_ket_false, Fin.prod_univ_one, aGateReal_logb_add_eq α m n,
      aGateOfRatio_apply]
    have hsq : (α ^ (2 ^ m + 2 ^ n)) ^ 2 = α ^ (2 * (2 ^ m + 2 ^ n)) := by
      rw [← pow_mul, mul_comm]
    rw [hsq]
    cases d 0 <;> simp
  rw [htarget_eval, cbGate_apply (by rw [abs_of_pos hα0]; exact hα1.le), aGate_apply]
  have hγ_eq : (γ : ℂ) * (((Real.sqrt (1 + α ^ (2 * (2 ^ m + 2 ^ n))))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (1 + α ^ (2 ^ (m + 1))))⁻¹ : ℝ) : ℂ) := by
    dsimp only [γ]
    norm_cast
    rw [Real.sqrt_div hnum_pos.le]
    have hns : Real.sqrt (1 + α ^ (2 * (2 ^ m + 2 ^ n))) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hnum_pos)
    field_simp [hns]
  have hy0_1 : y0 1 = d 0 := rfl
  rw [hy0_1]
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  cases hd0 : d 0
  · simp only [eq_false hne10, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
    exact hγ_eq.symm
  · simp only [eq_false hne10, ↓reduceIte, Bool.true_eq_false]
    conv_rhs => rw [← mul_assoc, hγ_eq]
    rw [pow_add]
    push_cast
    ring

/-! ### Symmetrization Circuit and Full Symmetric `n`-Qubit Gaussian (Equation 13, Figure 8) -/

/-- Symmetrization subcircuit on `a + (m + 1)` qubits (ancillas `0..a-1`, lower data qubits
`a..a+m-1`, top data qubit `a+m`): applies `H` to the top data qubit followed by `m` open-controlled
CNOT gates controlled on the top data qubit and targeting each lower data qubit
(`main.tex:221`). -/
noncomputable def symmetrizeCircuit (a m : ℕ) : Circuit (a + (m + 1)) :=
  placeSingle (Fin.natAdd a (Fin.last m)) Gate.hadamard ::
    (List.finRange m).map fun (j : Fin m) ↦
      have hne : Fin.natAdd a (Fin.last m) ≠ Fin.natAdd a j.castSucc := by
        intro h
        have := congrArg Fin.val h
        dsimp at this; omega
      ⟨2, openCnot, wire2 (Fin.natAdd a (Fin.last m)) (Fin.natAdd a j.castSucc) hne⟩

/-- Helper: action of a single open-controlled CNOT gate `(c, t)` flips bit `t` iff bit `c` is
`false`. -/
private theorem eval_openCnot {N : ℕ} {c t : Fin N} (hct : c ≠ t)
    (ψ : Qubits N) (y : Fin N → Bool) :
    ((⟨2, openCnot, wire2 c t hct⟩ : PlacedGate N).eval ψ).ofLp y =
      ψ.ofLp (Function.update y t (y t ^^ !y c)) := by
  have hinv : Function.Involutive (fun w : Fin N → Bool ↦ Function.update w t (w t ^^ !w c)) := by
    intro w
    ext i
    by_cases hit : i = t
    · subst hit
      simp [Function.update_of_ne hct]
    · simp [Function.update_of_ne hit]
  refine PlacedGate.eval_apply_of_involutive _ hinv ?_ ψ y
  intro w
  rw [openCnot_eq_ofInvolutive]
  dsimp only [Gate.ofInvolutive]
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  ext i
  by_cases hic : i = c
  · subst hic
    let g := (splitEquiv (wire2 i t hct)).symm
      (((Function.Involutive.toPerm (fun x : Fin 2 → Bool ↦ Function.update x 1 (x 1 ^^ !x 0))
          (fun x ↦ by
            ext k; fin_cases k
            · simp
            · simp [Function.update])) (w ∘ wire2 i t hct)),
        (splitEquiv (wire2 i t hct) w).2)
    change g i = _
    rw [← wire2_zero i t hct]
    dsimp only [g]
    rw [splitEquiv_symm_apply_wire]
    dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
    simp [wire2_zero, Function.update, hct]
  · by_cases hit : i = t
    · subst hit
      let g := (splitEquiv (wire2 c i hct)).symm
        (((Function.Involutive.toPerm (fun x : Fin 2 → Bool ↦ Function.update x 1 (x 1 ^^ !x 0))
            (fun x ↦ by
              ext k; fin_cases k
              · simp
              · simp [Function.update])) (w ∘ wire2 c i hct)),
          (splitEquiv (wire2 c i hct) w).2)
      change g i = _
      rw [← wire2_one c i hct]
      dsimp only [g]
      rw [splitEquiv_symm_apply_wire]
      dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
      simp [wire2_zero, wire2_one, Function.update]
    · rw [splitEquiv_symm_apply_of_not]
      · simp [splitEquiv, Function.update_of_ne hit]
      · rintro ⟨j, hj⟩
        fin_cases j
        · simp only [Fin.zero_eta, wire2_zero] at hj; exact hic hj.symm
        · simp only [Fin.mk_one, wire2_one] at hj; exact hit hj.symm

/-- Helper: action of a list of open-controlled CNOTs with common control `c` and distinct targets
in `L` (none equal to `c`). -/
private theorem eval_openCnot_list {N : ℕ} (c : Fin N) (L : List { t : Fin N // c ≠ t })
    (hnd : (L.map Subtype.val).Nodup) (ψ : Qubits N) (y : Fin N → Bool) :
    (Circuit.eval (L.map fun p ↦ ⟨2, openCnot, wire2 c p.1 p.2⟩) ψ).ofLp y =
      ψ.ofLp (fun j ↦ if j ∈ L.map Subtype.val then (y j ^^ !y c) else y j) := by
  induction L generalizing ψ with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hp_not_mem, hrest_nd⟩
    simp only [List.map_cons, Circuit.eval_cons]
    rw [ih hrest_nd, eval_openCnot]
    refine congrArg ψ.ofLp (funext fun j ↦ ?_)
    have hc_not_rest : c ∉ rest.map Subtype.val := by
      simp only [List.mem_map, not_exists, not_and]
      intro q _ hq
      exact q.2 hq.symm
    have hcy : (if c ∈ rest.map Subtype.val then y c ^^ !y c else y c) = y c := by
      simp only [eq_false hc_not_rest, ↓reduceIte]
    by_cases hjp : j = p.1
    · subst hjp
      rw [Function.update_self, hcy]
      simp only [eq_false hp_not_mem, ↓reduceIte, List.mem_cons, true_or]
    · rw [Function.update_of_ne hjp]
      simp only [List.mem_cons, eq_false hjp, false_or]

/-- Exact action of `symmetrizeCircuit a m` on any state `Ψ` whose top data qubit starts in `|0⟩`:
copies the `m`-qubit half-state onto the `x_m = 1` branch and bit-reverses it onto the `x_m = 0`
branch with amplitude factor `1 / √2` (`main.tex:221`). -/
theorem eval_symmetrizeCircuit (a m : ℕ) (Ψ : Qubits (a + (m + 1)))
    (htop : ∀ z : Fin (a + (m + 1)) → Bool, z (Fin.natAdd a (Fin.last m)) = true → Ψ.ofLp z = 0)
    (p : Fin a → Bool) (x : Fin (m + 1) → Bool) :
    ((symmetrizeCircuit a m).eval Ψ).ofLp (Fin.append p x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        Ψ.ofLp (Fin.append p (Fin.snoc
          (if x (Fin.last m) then Fin.init x else fun j ↦ !(Fin.init x j)) false)) := by
  rw [symmetrizeCircuit, Circuit.eval_cons]
  let c : Fin (a + (m + 1)) := Fin.natAdd a (Fin.last m)
  let ts : List (Fin (a + (m + 1))) := (List.finRange m).map fun j ↦ Fin.natAdd a j.castSucc
  have hnd : ts.Nodup :=
    (List.nodup_finRange m).map (fun i j hij ↦ by
      have := congrArg Fin.val hij; dsimp at this; exact Fin.ext (by omega))
  let L : List { t : Fin (a + (m + 1)) // c ≠ t } :=
    (List.finRange m).map fun (j : Fin m) ↦
      ⟨Fin.natAdd a j.castSucc, by
        intro h; have := congrArg Fin.val h; dsimp [c] at this; omega⟩
  have hts : L.map Subtype.val = ts := by
    simp [L, ts, List.map_map, Function.comp_def]
  have hlist_eq :
      ((List.finRange m).map fun (j : Fin m) ↦
        (⟨2, openCnot, wire2 c (Fin.natAdd a j.castSucc) (by
          intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)⟩ :
          PlacedGate (a + (m + 1)))) =
      L.map fun q ↦ ⟨2, openCnot, wire2 c q.1 q.2⟩ := by
    simp [L, List.map_map, Function.comp_def]
  rw [hlist_eq, eval_openCnot_list c L (by rw [hts]; exact hnd), hts]
  set y' : Fin (a + (m + 1)) → Bool :=
    fun j ↦ if j ∈ ts then (Fin.append p x j ^^ !Fin.append p x c) else Fin.append p x j
  rw [eval_placeSingle]
  have htrue : Ψ.ofLp (Function.update y' c true) = 0 := htop _ (Function.update_self c true y')
  rw [htrue, mul_zero, add_zero, Gate.hadamard_apply]
  have hhad : (if y' c && false then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp
  rw [hhad]
  refine congrArg _ (congrArg Ψ.ofLp (funext fun i ↦ ?_))
  by_cases hi : i.1 < a
  · have hi_eq : i = Fin.castAdd (m + 1) ⟨i.1, hi⟩ := Fin.ext rfl
    have hnot_c : i ≠ c := by
      intro h; have := congrArg Fin.val h; dsimp [c] at this; omega
    have hnot_ts : i ∉ ts := by
      simp only [ts, List.mem_map, List.mem_finRange, true_and, not_exists]
      intro j hj; have := congrArg Fin.val hj; dsimp at this; omega
    rw [Function.update_of_ne hnot_c]
    dsimp only [y']
    simp only [eq_false hnot_ts, ↓reduceIte]
    rw [hi_eq, Fin.append_left, Fin.append_left]
  · have hi_eq : i = Fin.natAdd a ⟨i.1 - a, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq]
    refine Fin.lastCases ?_ ?_ (⟨i.1 - a, by omega⟩ : Fin (m + 1))
    · change Function.update y' c false c = _
      rw [Function.update_self, Fin.append_right, Fin.snoc_last]
    · intro j
      have hne_c : Fin.natAdd a j.castSucc ≠ c := by
        intro h; have := congrArg Fin.val h; dsimp [c] at this; omega
      have hmem_ts : Fin.natAdd a j.castSucc ∈ ts := by
        simp only [ts, List.mem_map, List.mem_finRange, true_and]
        exact ⟨j, rfl⟩
      rw [Function.update_of_ne hne_c]
      simp only [y', hmem_ts, ↓reduceIte, Fin.append_right, Fin.snoc_castSucc, c]
      cases hx : x (Fin.last m) <;> simp [Fin.init]

/-- Key algebraic identity for Gaussian symmetrization (`main.tex:221`): flipping the `m` lower
bits when the top bit is `0` transforms `(y + 1/2)²` identically into `(x - (2^{m+1} - 1)/2)²`. -/
theorem symmetrize_gaussian_exponent (m : ℕ) (x : Fin (m + 1) → Bool) :
    let y : Fin m → Bool := if x (Fin.last m) then Fin.init x else fun j ↦ !(Fin.init x j)
    ((natOfBits y : ℝ) + 1 / 2) ^ 2 =
      ((natOfBits x : ℝ) - ((2 ^ (m + 1) : ℝ) - 1) / 2) ^ 2 := by
  intro y
  have hx := natOfBits_succ x
  cases htop : x (Fin.last m)
  · have hy_def : y = fun j ↦ !(Fin.init x j) := by simp [y, htop]
    have hy : natOfBits y = 2 ^ m - 1 - natOfBits (Fin.init x) := by
      rw [hy_def]; exact natOfBits_not_eq (Fin.init x)
    have hlt : natOfBits (Fin.init x) < 2 ^ m := natOfBits_lt (Fin.init x)
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hnat : natOfBits y + natOfBits x = 2 ^ m - 1 := by
      rw [hx, htop, bitNat_false, mul_zero, add_zero]
      omega
    have hreal : (natOfBits y : ℝ) + (natOfBits x : ℝ) = (2 ^ m : ℝ) - 1 := by
      have h1 : ((natOfBits y + natOfBits x : ℕ) : ℝ) = ((2 ^ m - 1 : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      rw [Nat.cast_add, Nat.cast_sub hpow] at h1
      simpa using h1
    have hpow2 : (2 ^ (m + 1) : ℝ) = 2 * (2 ^ m : ℝ) := by rw [pow_succ']
    rw [hpow2]
    have hneg : (natOfBits y : ℝ) + 1 / 2 = -((natOfBits x : ℝ) - (2 * (2 ^ m : ℝ) - 1) / 2) := by
      linarith
    rw [hneg, neg_sq]
  · have hy_def : y = Fin.init x := by simp [y, htop]
    have hnat : natOfBits x = natOfBits y + 2 ^ m := by
      rw [hy_def, hx, htop, bitNat_true, mul_one]
    have hreal : (natOfBits x : ℝ) = (natOfBits y : ℝ) + (2 ^ m : ℝ) := by
      exact_mod_cast hnat
    have hpow2 : (2 ^ (m + 1) : ℝ) = 2 * (2 ^ m : ℝ) := by rw [pow_succ']
    rw [hreal, hpow2]
    ring

/-- The unnormalized norm squared of the `(m + 1)`-qubit full symmetric Gaussian equals
`2 · α^(1/2) · ∑_{y=0}^{2^m-1} α^(2 (y² + y))`. -/
theorem gaussianUnnorm_norm_sq_eq (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ‖gaussianUnnorm (m + 1) α‖ ^ 2 =
      2 * α ^ (1 / 2 : ℝ) * ∑ y : Fin m → Bool, (α ^ (natOfBits y ^ 2 + natOfBits y)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  let split : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
    { toFun := fun x ↦ (Fin.init x, x (Fin.last m))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := Fin.snoc_init_self
      right_inv := fun ⟨u, b⟩ ↦ by simp }
  have hterm : ∀ x : Fin (m + 1) → Bool,
      ‖(gaussianUnnorm (m + 1) α).ofLp x‖ ^ 2 =
        α ^ (1 / 2 : ℝ) *
          (α ^ (natOfBits (if x (Fin.last m) then Fin.init x else fun j ↦ !(Fin.init x j)) ^ 2 +
            natOfBits (if x (Fin.last m) then Fin.init x else fun j ↦ !(Fin.init x j)))) ^ 2 := by
    intro x
    rw [gaussianUnnorm_apply]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← symmetrize_gaussian_exponent m x]
    set k : ℕ := natOfBits (if x (Fin.last m) then Fin.init x else fun j ↦ !(Fin.init x j))
    have hexp : ((k : ℝ) + 1 / 2) ^ 2 = ((k ^ 2 + k : ℕ) : ℝ) + 1 / 4 := by
      push_cast; ring
    rw [hexp, Real.rpow_add hα, Real.rpow_natCast, mul_pow, ← Real.rpow_natCast (α ^ (1 / 4 : ℝ)),
      ← Real.rpow_mul hα.le]
    have h12 : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
    rw [h12, mul_comm]
  simp_rw [hterm]
  have hsum_split := Fintype.sum_equiv split
    (fun x ↦ α ^ (1 / 2 : ℝ) *
      (α ^ (natOfBits (if x (Fin.last m) then Fin.init x else fun j ↦ !(Fin.init x j)) ^ 2 +
        natOfBits (if x (Fin.last m) then Fin.init x else fun j ↦ !(Fin.init x j)))) ^ 2)
    (fun p ↦ α ^ (1 / 2 : ℝ) *
      (α ^ (natOfBits (if p.2 then p.1 else fun j ↦ !p.1 j) ^ 2 +
        natOfBits (if p.2 then p.1 else fun j ↦ !p.1 j))) ^ 2)
    (fun _ ↦ rfl)
  rw [hsum_split]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rw [Finset.sum_add_distrib]
  have hflip : (∑ u : Fin m → Bool, α ^ (1 / 2 : ℝ) *
      (α ^ (natOfBits (fun j ↦ !u j) ^ 2 + natOfBits (fun j ↦ !u j))) ^ 2) =
      ∑ u : Fin m → Bool, α ^ (1 / 2 : ℝ) * (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2 := by
    let flipEquiv : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun u j ↦ !u j
        invFun := fun u j ↦ !u j
        left_inv := fun u ↦ by ext j; simp
        right_inv := fun u ↦ by ext j; simp }
    exact Fintype.sum_equiv flipEquiv _ _ (fun _ ↦ rfl)
  rw [hflip, ← two_mul, ← Finset.mul_sum]
  ring

/-- The `m(m - 1)/2` doubly-controlled `B_{j+k+1}` gate specifications for the simplified
`(m + 1)`-qubit full Gaussian circuit (Figure 8, `main.tex:223-238`). -/
noncomputable def fullGaussPairSpecs (m : ℕ) (α : ℝ) :
    List (BlockGateSpec (m * (m - 1) / 2) (m + 1)) :=
  let P := strictPairsList m
  (List.finRange (m * (m - 1) / 2)).map fun (idx : Fin (m * (m - 1) / 2)) ↦
    have hidx : idx.1 < P.length := by
      rw [strictPairsList_length]; exact idx.2
    let p := P[idx.1]'hidx
    have hp_mem : p ∈ strictPairsList m := List.getElem_mem hidx
    have hne : p.1.castSucc ≠ p.2.castSucc :=
      Fin.castSucc_injective m |>.ne
        (ne_of_lt (mem_strictPairs.mp (mem_strictPairsList.mp hp_mem)))
    ⟨2, wire2 p.1.castSucc p.2.castSucc hne, bGate α (p.1.1 + p.2.1 + 1), idx⟩

/-- The simplified full symmetric `(m + 1)`-qubit Gaussian state-preparation circuit (Figure 8,
Equation 13, Abstract, `main.tex:35, 223-238`):
1. `m` single-qubit merged `A`-rotations `A(log₂(2^j + 4^j))` on lower data qubits `0..m-1`,
2. `m(m - 1)/2` doubly-controlled `B_{j+k+1}` gates targeting `m(m - 1)/2` persistent ancillas,
3. `1` Hadamard + `m` open-controlled CNOTs to symmetrize via the top data qubit `m`. -/
noncomputable def fullGaussianCircuit (m : ℕ) (α : ℝ) :
    Circuit (m * (m - 1) / 2 + (m + 1)) :=
  let a := m * (m - 1) / 2
  ((List.finRange m).map fun (j : Fin m) ↦
      placeSingle (Fin.natAdd a j.castSucc) (aGateOfRatio (α ^ (2 ^ j.1 + 4 ^ j.1)))) ++
    blockCircuit (fullGaussPairSpecs m α) ++
    symmetrizeCircuit a m

/-- Exact subnormalization factor of the simplified merged `(m + 1)`-qubit full Gaussian circuit
(Section 3.4, `main.tex:223-238`). -/
noncomputable def fullGaussSubnorm (m : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt ((∑ y : Fin m → Bool, (α ^ (natOfBits y ^ 2 + natOfBits y)) ^ 2) /
    ∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))))

/-- Exact subnormalization factor of the unmerged `(m + 1)`-qubit full Gaussian circuit (before
merging single-qubit `CB_{2j}` rotations into the initial `A_j` layer). -/
noncomputable def unmergedGaussSubnorm (m : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt ((∑ y : Fin m → Bool, (α ^ (natOfBits y ^ 2 + natOfBits y)) ^ 2) /
    ∏ j : Fin m, (1 + α ^ (2 ^ (j.1 + 1))))

/-- Quotient-of-square-roots form of `fullGaussSubnorm m α`. -/
theorem fullGaussSubnorm_eq_div (m : ℕ) (α : ℝ) :
    fullGaussSubnorm m α =
      Real.sqrt (∑ y : Fin m → Bool, (α ^ (natOfBits y ^ 2 + natOfBits y)) ^ 2) /
        Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))) := by
  have hS : 0 ≤ ∑ y : Fin m → Bool, (α ^ (natOfBits y ^ 2 + natOfBits y)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [fullGaussSubnorm, Real.sqrt_div hS]

theorem fullGaussSubnorm_pos (m : ℕ) {α : ℝ} (hα : 0 < α) : 0 < fullGaussSubnorm m α := by
  unfold fullGaussSubnorm
  refine Real.sqrt_pos.mpr (div_pos ?_ ?_)
  · refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
    simp [natOfBits_all_false]
  · refine Finset.prod_pos fun j _ ↦ by positivity

/-- Section 3.4 (`main.tex:223`): merging the single-qubit controlled rotations into the initial
`A`-rotations strictly boosts the subnormalization factor for every `m ≥ 1` (`n ≥ 2`) and
`0 < α < 1`. -/
theorem fullGaussSubnorm_gt_unmerged {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    unmergedGaussSubnorm m α < fullGaussSubnorm m α := by
  unfold unmergedGaussSubnorm fullGaussSubnorm
  have hnum_pos : 0 < ∑ y : Fin m → Bool, (α ^ (natOfBits y ^ 2 + natOfBits y)) ^ 2 := by
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
    simp [natOfBits_all_false]
  have hden1_pos : 0 < ∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have hden2_pos : 0 < ∏ j : Fin m, (1 + α ^ (2 ^ (j.1 + 1))) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have hprod_lt : ∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))) <
      ∏ j : Fin m, (1 + α ^ (2 ^ (j.1 + 1))) := by
    refine Finset.prod_lt_prod_of_nonempty₀ ?_ ?_ (by
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact univ_nonempty)
    · intro j _; positivity
    · intro j _
      have hexp : 2 ^ (j.1 + 1) < 2 * (2 ^ j.1 + 4 ^ j.1) := by
        have h4 : 0 < 4 ^ j.1 := by positivity
        rw [pow_succ']
        omega
      linarith [pow_lt_pow_right_of_lt_one₀ hα0 hα1 hexp]
  refine Real.sqrt_lt_sqrt (div_nonneg hnum_pos.le hden2_pos.le) ?_
  exact div_lt_div_of_pos_left hnum_pos hden1_pos hprod_lt

/-- Exact gate counts of `fullGaussianCircuit m α` (`n = m + 1` data qubits):
`m` single-qubit rotations, `m(m - 1)/2` doubly-controlled rotations, `1` Hadamard, and `m`
open-controlled CNOTs (Abstract & Section 3.4, `main.tex:35, 223-238`). -/
theorem fullGaussianCircuit_length (m : ℕ) (α : ℝ) :
    (fullGaussianCircuit m α).length = m + m * (m - 1) / 2 + (1 + m) := by
  simp only [fullGaussianCircuit, blockCircuit_length, fullGaussPairSpecs, symmetrizeCircuit,
    List.length_append, List.length_map, List.length_finRange, List.length_cons]
  ring

/-- **Main Theorem (Equation 13, Figure 8, Abstract, `main.tex:35, 219-238`)**:
For every `m : ℕ` (`n = m + 1 ≥ 1` data qubits) and `0 < α < 1`, `fullGaussianCircuit m α`
(using `m` single-qubit `A`-rotations, `m(m - 1)/2` doubly-controlled `B`-rotations, `1` Hadamard,
`m` open-controlled CNOTs, and `m(m - 1)/2` persistent ancillas) is an exact state-preparation
circuit for the normalized `(m + 1)`-qubit symmetric Gaussian state `gaussianState (m + 1) α` with
subnormalization factor `fullGaussSubnorm m α`. -/
theorem fullGaussianCircuit_isStatePreparation (m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStatePreparation (a_c := 0) (a_p := m * (m - 1) / 2)
      (fullGaussianCircuit m α) (fullGaussSubnorm m α : ℂ) (gaussianState (m + 1) α) := by
  let a := m * (m - 1) / 2
  have hα_abs : |α| ≤ 1 := by rw [abs_of_pos hα0]; exact hα1.le
  refine isStatePreparation_of_postselect (norm_gaussianState hα0)
    (fun y hy ↦ absurd (Subsingleton.elim _ _) hy) fun x ↦ ?_
  rw [joinRegister_zero_clean, fullGaussianCircuit, Circuit.run, Circuit.eval_append,
    Circuit.eval_append]
  -- Step 1: initial merged single-qubit A-rotation layer on lower m data qubits
  let initLayer : Circuit (a + (m + 1)) :=
    (List.finRange m).map fun j ↦
      placeSingle (Fin.natAdd a j.castSucc) (aGateOfRatio (α ^ (2 ^ j.1 + 4 ^ j.1)))
  let ψ_init := initLayer.eval (ket (fun _ : Fin (a + (m + 1)) ↦ false))
  have hinit_eval : ∀ z : Fin (a + (m + 1)) → Bool,
      ψ_init.ofLp z =
        if (∀ i : Fin a, z (Fin.castAdd (m + 1) i) = false) ∧
            z (Fin.natAdd a (Fin.last m)) = false then
          (((∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))))⁻¹) *
            α ^ (∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (z (Fin.natAdd a j.castSucc))) : ℝ) : ℂ)
        else 0 := by
    intro z
    dsimp only [ψ_init, initLayer]
    let ws : List (Fin (a + (m + 1))) := (List.finRange m).map fun j ↦ Fin.natAdd a j.castSucc
    let G : Fin (a + (m + 1)) → Gate 1 := fun w ↦
      if hw : a ≤ w.1 ∧ w.1 - a < m then
        aGateOfRatio (α ^ (2 ^ (w.1 - a) + 4 ^ (w.1 - a)))
      else 1
    have hmap : ((List.finRange m).map fun j ↦
        placeSingle (Fin.natAdd a j.castSucc) (aGateOfRatio (α ^ (2 ^ j.1 + 4 ^ j.1)))) =
        ws.map (fun w ↦ placeSingle w (G w)) := by
      rw [List.map_map]
      refine List.map_congr_left fun j _ ↦ ?_
      have hcond : a ≤ (Fin.natAdd a j.castSucc : Fin (a + (m + 1))).1 ∧
          (Fin.natAdd a j.castSucc : Fin (a + (m + 1))).1 - a < m := by
        dsimp; omega
      have hsub : (Fin.natAdd a j.castSucc : Fin (a + (m + 1))).1 - a = j.1 := by dsimp; omega
      dsimp only [Function.comp_def, G]
      split_ifs
      rw [hsub]
    rw [hmap]
    have hnd : ws.Nodup := (List.nodup_finRange m).map fun i j hij ↦ by
      have := congrArg Fin.val hij; dsimp at this; exact Fin.ext (by omega)
    have hzero : ∀ w ∈ ws, ∀ u : Fin (a + (m + 1)) → Bool,
        u w = true → (ket (fun _ : Fin (a + (m + 1)) ↦ false)).ofLp u = 0 := by
      intro w _ u hu
      rw [ket_apply]
      have hne : u ≠ fun _ ↦ false := by
        intro h; have := congrFun h w; simp [hu] at this
      simp only [eq_false hne, ↓reduceIte]
    rw [eval_singleQubitList ws hnd G _ hzero z]
    rw [ket_apply]
    have hket_iff : ((fun w : Fin (a + (m + 1)) ↦ if w ∈ ws then false else z w) = fun _ ↦ false) ↔
        ((∀ i : Fin a, z (Fin.castAdd (m + 1) i) = false) ∧
          z (Fin.natAdd a (Fin.last m)) = false) := by
      constructor
      · intro h
        refine ⟨fun i ↦ ?_, ?_⟩
        · have hnot : Fin.castAdd (m + 1) i ∉ ws := by
            simp only [ws, List.mem_map, List.mem_finRange, true_and, not_exists]
            intro j hj; have := congrArg Fin.val hj; dsimp at this; omega
          have heq := congrFun h (Fin.castAdd (m + 1) i)
          simp only [eq_false hnot, ↓reduceIte] at heq
          exact heq
        · have hnot : Fin.natAdd a (Fin.last m) ∉ ws := by
            simp only [ws, List.mem_map, List.mem_finRange, true_and, not_exists]
            intro j hj; have := congrArg Fin.val hj; dsimp at this; omega
          have heq := congrFun h (Fin.natAdd a (Fin.last m))
          simp only [eq_false hnot, ↓reduceIte] at heq
          exact heq
      · rintro ⟨hanc, htop⟩
        ext w
        by_cases hw1 : w.1 < a
        · have hnot : w ∉ ws := by
            simp only [ws, List.mem_map, List.mem_finRange, true_and, not_exists]
            intro j hj; have := congrArg Fin.val hj; dsimp at this; omega
          simp only [hnot, ↓reduceIte]
          exact hanc ⟨w.1, hw1⟩
        · by_cases hw2 : w.1 < a + m
          · have hmem : w ∈ ws := by
              simp only [ws, List.mem_map, List.mem_finRange, true_and]
              exact ⟨⟨w.1 - a, by omega⟩, Fin.ext (by dsimp; omega)⟩
            simp [hmem]
          · have hw_eq : w = Fin.natAdd a (Fin.last m) := Fin.ext (by dsimp; omega)
            have hnot : w ∉ ws := by
              simp only [ws, List.mem_map, List.mem_finRange, true_and, not_exists]
              intro j hj; have := congrArg Fin.val hj; dsimp at this; omega
            simp only [eq_false hnot, ↓reduceIte]
            rw [hw_eq]
            exact htop
    rw [if_congr hket_iff rfl rfl]
    split_ifs with hcond
    · rw [mul_one, List.map_map]
      dsimp only [Function.comp_def]
      have hterm : (List.finRange m).map (fun j : Fin m ↦
          (G (Fin.natAdd a j.castSucc) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ z (Fin.natAdd a j.castSucc)) (fun _ ↦ false)) =
          (List.finRange m).map (fun j : Fin m ↦
            (((Real.sqrt (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))))⁻¹ : ℝ) : ℂ) *
              ((α ^ ((2 ^ j.1 + 4 ^ j.1) * bitNat (z (Fin.natAdd a j.castSucc))) : ℝ) : ℂ)) := by
        refine List.map_congr_left fun j _ ↦ ?_
        have hc : a ≤ (Fin.natAdd a j.castSucc : Fin (a + (m + 1))).1 ∧
            (Fin.natAdd a j.castSucc : Fin (a + (m + 1))).1 - a < m := by dsimp; omega
        have hs : (Fin.natAdd a j.castSucc : Fin (a + (m + 1))).1 - a = j.1 := by dsimp; omega
        have hG : G (Fin.natAdd a j.castSucc) = aGateOfRatio (α ^ (2 ^ j.1 + 4 ^ j.1)) := by
          dsimp only [G]
          split_ifs
          rw [hs]
        rw [hG, aGateOfRatio_apply]
        have hsq : (α ^ (2 ^ j.1 + 4 ^ j.1)) ^ 2 = α ^ (2 * (2 ^ j.1 + 4 ^ j.1)) := by
          rw [← pow_mul, mul_comm]
        rw [hsq]
        cases hz : z (Fin.natAdd a j.castSucc) <;> simp
      rw [hterm, ← Fin.prod_univ_def, Finset.prod_mul_distrib]
      norm_cast
      rw [Finset.prod_pow_eq_pow_sum]
    · rw [mul_zero]
  -- Step 2: doubly-controlled B-rotation block preserves top qubit = |0⟩
  let ψ_block := (blockCircuit (fullGaussPairSpecs m α)).eval ψ_init
  have hblock_top : ∀ z : Fin (a + (m + 1)) → Bool,
      z (Fin.natAdd a (Fin.last m)) = true → ψ_block.ofLp z = 0 := by
    have hnot_touch : ∀ g ∈ blockCircuit (fullGaussPairSpecs m α),
        ¬∃ i : Fin g.arity, g.wires i = Fin.natAdd a (Fin.last m) := by
      intro g hg
      rw [mem_blockCircuit] at hg
      rcases hg with ⟨s, hs, rfl⟩
      simp only [fullGaussPairSpecs, List.mem_map, List.mem_finRange, true_and] at hs
      rcases hs with ⟨idx, rfl⟩
      rw [BlockGateSpec.exists_toPlacedGate_wire_iff]
      rintro (⟨i', hi'⟩ | hlast)
      · fin_cases i'
        · change Fin.natAdd a (wire2 _ _ _ 0) = _ at hi'
          rw [wire2_zero] at hi'
          have := congrArg Fin.val hi'; dsimp at this; omega
        · change Fin.natAdd a (wire2 _ _ _ 1) = _ at hi'
          rw [wire2_one] at hi'
          have := congrArg Fin.val hi'; dsimp at this; omega
      · have := congrArg Fin.val hlast; dsimp at this; omega
    intro z hz
    dsimp only [ψ_block]
    rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w (Fin.natAdd a (Fin.last m)) = true
    · have hnf : ¬((∀ i : Fin a, w (Fin.castAdd (m + 1) i) = false) ∧
          w (Fin.natAdd a (Fin.last m)) = false) := by
        rintro ⟨_, h2⟩; rw [hw] at h2; cases h2
      rw [hinit_eval w]
      simp only [eq_false hnf, ↓reduceIte, mul_zero]
    · have hne : z (Fin.natAdd a (Fin.last m)) ≠ w (Fin.natAdd a (Fin.last m)) := by
        rw [hz]; exact Ne.symm hw
      have hmat : ((Circuit.matrix (blockCircuit (fullGaussPairSpecs m α)) :
          Matrix (Fin (a + (m + 1)) → Bool) (Fin (a + (m + 1)) → Bool) ℂ) z w) = 0 := by
        -- Prove directly by induction on any circuit not touching wire c
        have hcirc_zero : ∀ (C : Circuit (a + (m + 1))),
            (∀ g ∈ C, ¬∃ i : Fin g.arity, g.wires i = Fin.natAdd a (Fin.last m)) →
            ∀ u v : Fin (a + (m + 1)) → Bool,
              u (Fin.natAdd a (Fin.last m)) ≠ v (Fin.natAdd a (Fin.last m)) →
              (Circuit.matrix C :
                Matrix (Fin (a + (m + 1)) → Bool) (Fin (a + (m + 1)) → Bool) ℂ) u v = 0 := by
          intro C hC
          induction C with
          | nil =>
            intro u v huv
            rw [Circuit.matrix_nil]
            change (1 : Matrix (Fin (a + (m + 1)) → Bool) (Fin (a + (m + 1)) → Bool) ℂ) u v = 0
            have hne_uv : u ≠ v := fun h ↦ huv (by rw [h])
            rw [Matrix.one_apply]
            simp only [eq_false hne_uv, ↓reduceIte]
          | cons g rest ih =>
            intro u v huv
            rw [Circuit.matrix_cons]
            change ((Circuit.matrix rest :
                Matrix (Fin (a + (m + 1)) → Bool) (Fin (a + (m + 1)) → Bool) ℂ) *
              (g.matrix :
                Matrix (Fin (a + (m + 1)) → Bool) (Fin (a + (m + 1)) → Bool) ℂ)) u v = 0
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun mid _ ↦ ?_
            by_cases hmid : u (Fin.natAdd a (Fin.last m)) = mid (Fin.natAdd a (Fin.last m))
            · have hg0 : (g.matrix :
                  Matrix (Fin (a + (m + 1)) → Bool) (Fin (a + (m + 1)) → Bool) ℂ) mid v = 0 := by
                have hnot_all : ¬∀ j : Fin (a + (m + 1)),
                    (¬∃ i : Fin g.arity, g.wires i = j) → mid j = v j := by
                  intro hall
                  exact huv (hmid.trans (hall _ (hC g List.mem_cons_self)))
                rw [PlacedGate.matrix_apply]
                simp only [eq_false hnot_all, ↓reduceIte]
              rw [hg0, mul_zero]
            · rw [ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem g hg')) u mid hmid, zero_mul]
        exact hcirc_zero _ hnot_touch z w hne
      rw [hmat, zero_mul]
  -- Step 3: apply symmetrization theorem
  change ((symmetrizeCircuit a m).eval ψ_block).ofLp (Fin.append (fun _ : Fin a ↦ false) x) = _
  rw [eval_symmetrizeCircuit a m ψ_block hblock_top (fun _ ↦ false) x]
  set y : Fin m → Bool := if x (Fin.last m) then Fin.init x else fun j ↦ !(Fin.init x j)
  -- Step 4: evaluate ψ_block on (0^a, y, 0) via universal fresh-ancilla theorem
  have hnd_anc : ((fullGaussPairSpecs m α).map BlockGateSpec.anc).Nodup := by
    have heq : (fullGaussPairSpecs m α).map BlockGateSpec.anc = List.finRange a := by
      simp [fullGaussPairSpecs, List.map_map, Function.comp_def, a]
    rw [heq]
    exact List.nodup_finRange a
  have hzero_init : ∀ s ∈ fullGaussPairSpecs m α, ∀ z : Fin (a + (m + 1)) → Bool,
      z (Fin.castAdd (m + 1) s.anc) = true → ψ_init.ofLp z = 0 := by
    intro s _ z hz
    have hnf : ¬((∀ i : Fin a, z (Fin.castAdd (m + 1) i) = false) ∧
        z (Fin.natAdd a (Fin.last m)) = false) := by
      rintro ⟨hanc, _⟩
      have := hanc s.anc
      simp [hz] at this
    rw [hinit_eval z]
    simp only [eq_false hnf, ↓reduceIte]
  have hy_anc : ∀ s ∈ fullGaussPairSpecs m α,
      (Fin.append (fun _ : Fin a ↦ false) (Fin.snoc y false)) (Fin.castAdd (m + 1) s.anc) = false :=
    fun s _ ↦ Fin.append_left _ _ s.anc
  dsimp only [ψ_block]
  rw [eval_blockCircuit_of_fresh_ancillas _ hnd_anc ψ_init hzero_init _ hy_anc]
  -- Evaluate ψ_init at (0^a, y, 0)
  have hinit_at : ψ_init.ofLp (Fin.append (fun _ : Fin a ↦ false) (Fin.snoc y false)) =
      (((∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))))⁻¹) *
        α ^ (∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (y j)) : ℝ) : ℂ) := by
    have hcond : (∀ i : Fin a,
        (Fin.append (fun _ : Fin a ↦ false) (Fin.snoc y false)) (Fin.castAdd (m + 1) i) = false) ∧
        (Fin.append (fun _ : Fin a ↦ false) (Fin.snoc y false))
          (Fin.natAdd a (Fin.last m)) = false :=
      ⟨fun i ↦ Fin.append_left _ _ i, by rw [Fin.append_right, Fin.snoc_last]⟩
    rw [hinit_eval]
    simp only [eq_true hcond, ↓reduceIte]
    congr 2; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.append_right, Fin.snoc_castSucc]
  rw [hinit_at]
  -- Evaluate block product
  let P := strictPairsList m
  have hPlen : P.length = a := strictPairsList_length m
  have hpair_prod : ((fullGaussPairSpecs m α).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin a ↦ false) (Fin.snoc y false)) (Fin.natAdd a (s.ctrl i)) = true
      then (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1).prod =
      ((α ^ (∑ p ∈ strictPairs m,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) : ℝ) : ℂ) := by
    have hmap : ((fullGaussPairSpecs m α).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) (Fin.snoc y false)) (Fin.natAdd a (s.ctrl i)) = true
        then (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1) =
        P.map (fun p ↦
          ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) +
            1) * (bitNat (y p.1) * bitNat (y p.2))) : ℝ) : ℂ)) := by
      rw [fullGaussPairSpecs, List.map_map]
      refine List.ext_getElem (by simp [hPlen, a]) fun idx h1 h2 ↦ ?_
      have h2' : idx < P.length := by simpa using h2
      have hne_idx : (P[idx]'h2').1.castSucc ≠ (P[idx]'h2').2.castSucc :=
        Fin.castSucc_injective m |>.ne
          (ne_of_lt (mem_strictPairs.mp (mem_strictPairsList.mp (List.getElem_mem h2'))))
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.val_cast]
      have hcond : (∀ i : Fin 2, (Fin.append (fun _ : Fin a ↦ false) (Fin.snoc y false))
          (Fin.natAdd a (wire2 (P[idx]'h2').1.castSucc (P[idx]'h2').2.castSucc hne_idx i)) =
            true) ↔
          (y (P[idx]'h2').1 = true ∧ y (P[idx]'h2').2 = true) := by
        simp only [Fin.forall_fin_two, Fin.isValue, wire2_zero, wire2_one, Fin.append_right,
          Fin.snoc_castSucc]
      rw [bGate_apply hα_abs, if_congr hcond rfl rfl]
      cases y (P[idx]'h2').1 <;> cases y (P[idx]'h2').2 <;> simp [P]
    rw [hmap]
    have hsort : (P.map fun p ↦
        ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) +
          1) * (bitNat (y p.1) * bitNat (y p.2))) : ℝ) : ℂ)).prod =
        ∏ p ∈ strictPairs m,
          ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) +
            1) * (bitNat (y p.1) * bitNat (y p.2))) : ℝ) : ℂ) :=
      prod_strictPairsList m _
    rw [hsort]
    norm_cast
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hpair_prod]
  -- Combine exponents into y² + y and relate to gaussianState (m + 1) α
  have hexp_sum :
      (∑ p ∈ strictPairs m, 2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) +
      (∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (y j)) =
      natOfBits y ^ 2 + natOfBits y := by
    have hsplit : ∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (y j) =
        natOfBits y + ∑ j : Fin m, 4 ^ j.1 * bitNat (y j) := by
      rw [natOfBits_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, natOfBits_sq y]
    ring
  have hgauss_amp :
      ((gaussianState (m + 1) α).ofLp x) =
        (((‖gaussianUnnorm (m + 1) α‖⁻¹ * (α ^ (1 / 4 : ℝ) * α ^ (natOfBits y ^ 2 + natOfBits y)) :
          ℝ) : ℂ)) := by
    rw [gaussianState_apply]
    rw [← symmetrize_gaussian_exponent m x]
    have hexp : ((natOfBits y : ℝ) + 1 / 2) ^ 2 =
        ((natOfBits y ^ 2 + natOfBits y : ℕ) : ℝ) + 1 / 4 := by
      push_cast; ring
    rw [hexp, Real.rpow_add hα0, Real.rpow_natCast]
    push_cast; ring
  rw [hgauss_amp]
  simp only [← Complex.ofReal_mul]
  congr 1
  -- Final real algebraic identity matching prefactors
  have hprod_sqrt :
      ∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))))⁻¹ =
        (Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))))⁻¹ := by
    rw [Real.sqrt_prod (univ : Finset (Fin m)) (fun j _ ↦ by positivity),
      ← Finset.prod_inv_distrib]
  have hnorm_eq : ‖gaussianUnnorm (m + 1) α‖ =
      Real.sqrt 2 * α ^ (1 / 4 : ℝ) *
        Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2) := by
    have hrhs_nn : 0 ≤ Real.sqrt 2 * α ^ (1 / 4 : ℝ) *
        Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hα0.le _)) (Real.sqrt_nonneg _)
    have hsq : ‖gaussianUnnorm (m + 1) α‖ ^ 2 =
        (Real.sqrt 2 * α ^ (1 / 4 : ℝ) *
          Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2)) ^ 2 := by
      rw [gaussianUnnorm_norm_sq_eq m hα0, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← Real.rpow_natCast (α ^ (1 / 4 : ℝ)), ← Real.rpow_mul hα0.le]
      have h12 : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
      rw [h12]
    nlinarith [norm_nonneg (gaussianUnnorm (m + 1) α)]
  have hS_pos : 0 < ∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2 := by
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
    simp [natOfBits_all_false]
  have hD_pos : 0 < ∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1))) :=
    Finset.prod_pos fun j _ ↦ by positivity
  rw [hprod_sqrt, hnorm_eq, fullGaussSubnorm, Real.sqrt_div hS_pos.le]
  have hpow_comb :
      α ^ (∑ p ∈ strictPairs m,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) *
      α ^ (∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (y j)) =
      α ^ (natOfBits y ^ 2 + natOfBits y) := by
    rw [← pow_add, hexp_sum]
  have hrtS : Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hS_pos)
  have hrtD : Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hD_pos)
  have hrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hα14 : α ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hα0 _)
  calc (Real.sqrt 2)⁻¹ *
        (α ^ (∑ p ∈ strictPairs m,
            2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) *
          ((Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))))⁻¹ *
            α ^ (∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (y j))))
      = (Real.sqrt 2)⁻¹ * (Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))))⁻¹ *
          (α ^ (∑ p ∈ strictPairs m,
            2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (y p.1) * bitNat (y p.2))) *
          α ^ (∑ j : Fin m, (2 ^ j.1 + 4 ^ j.1) * bitNat (y j))) := by ring
    _ = (Real.sqrt 2)⁻¹ * (Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))))⁻¹ *
          α ^ (natOfBits y ^ 2 + natOfBits y) := by rw [hpow_comb]
    _ = Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2) /
          Real.sqrt (∏ j : Fin m, (1 + α ^ (2 * (2 ^ j.1 + 4 ^ j.1)))) *
          ((Real.sqrt 2 * α ^ (1 / 4 : ℝ) *
            Real.sqrt (∑ u : Fin m → Bool, (α ^ (natOfBits u ^ 2 + natOfBits u)) ^ 2))⁻¹ *
            (α ^ (1 / 4 : ℝ) * α ^ (natOfBits y ^ 2 + natOfBits y))) := by
        field_simp [hrtS, hrtD, hrt2, hα14]

/-! ### Section 2.3: Fixed-Window `β`-Gaussian Reparameterization (`main.tex:122`) -/

/-- Unnormalized fixed-window `β`-Gaussian state
`∑_{x=0}^{N-1} β^{(x / (N - 1) - 1/2)²} |x⟩` where `N = 2^n` (`main.tex:122`). -/
noncomputable def betaGaussianUnnorm (n : ℕ) (β : ℝ) : Qubits n :=
  WithLp.toLp 2 fun x ↦
    ((β ^ (((natOfBits x : ℝ) / ((2 ^ n : ℝ) - 1) - 1 / 2) ^ 2) : ℝ) : ℂ)

/-- Equivalence between the fixed-window `β`-Gaussian and Equation 13 via
`α = β^{(2^n - 1)^{-2}}` (`main.tex:122`). -/
theorem betaGaussianUnnorm_eq_gaussianUnnorm {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β) :
    betaGaussianUnnorm n β =
      gaussianUnnorm n (β ^ ((((2 ^ n : ℝ) - 1) ^ 2)⁻¹)) := by
  ext x
  rw [gaussianUnnorm_apply]
  simp only [betaGaussianUnnorm]
  congr 1
  have hN : (1 : ℝ) < (2 ^ n : ℝ) := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    exact_mod_cast (by omega : 1 < 2 ^ n)
  have hNm1 : (2 ^ n : ℝ) - 1 ≠ 0 := by linarith
  rw [← Real.rpow_mul hβ.le]
  congr 1
  field_simp [hNm1]

/-- Exact endpoint (`x = 0`) amplitude and squared amplitude for the fixed-window `β`-Gaussian
(`main.tex:122`): at `x = 0`, the unnormalized amplitude is `β^(1/4)` and the squared amplitude
(probability weight) is `√β`. -/
theorem betaGaussian_endpoint_amplitude (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    (betaGaussianUnnorm n β).ofLp (fun _ ↦ false) = ((β ^ (1 / 4 : ℝ) : ℝ) : ℂ) ∧
      ‖(betaGaussianUnnorm n β).ofLp (fun _ ↦ false)‖ ^ 2 = Real.sqrt β := by
  have hamp : (betaGaussianUnnorm n β).ofLp (fun _ ↦ false) = ((β ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    simp only [betaGaussianUnnorm, natOfBits_all_false, Nat.cast_zero, zero_div, zero_sub]
    have hq : (-(1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
    rw [hq]
  refine ⟨hamp, ?_⟩
  rw [hamp, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hβ.le _),
    ← Real.rpow_natCast, ← Real.rpow_mul hβ.le, Real.sqrt_eq_rpow]
  norm_num

/-- Diagonal product evaluation of `halfGaussWindowSpecs m α` on any `m`-bit string `u`:
the product of `(0, 0)` block-encoded entries equals `α^(natOfBits u ^ 2)`. -/
theorem halfGaussWindowSpecs_prod_eq (m : ℕ) {α : ℝ} (hα : |α| ≤ 1) (u : Fin m → Bool) :
    ((halfGaussWindowSpecs m α).map fun s ↦
      if ∀ i : Fin s.arity, u (s.ctrl i) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1).prod = ((α ^ (natOfBits u ^ 2) : ℝ) : ℂ) := by
  let ax := halfGaussAncillas m
  let Ψu : Qubits (ax + m) := ket (Fin.append (fun _ : Fin ax ↦ false) u)
  have hinit_u : ∀ w : Fin (ax + m) → Bool,
      Ψu.ofLp w =
        if ∀ i : Fin ax, w (Fin.castAdd m i) = false then
          (ket u).ofLp (fun j ↦ w (Fin.natAdd ax j))
        else 0 := by
    intro w
    dsimp only [Ψu]
    rw [ket_apply, ket_apply]
    by_cases hw : ∀ i : Fin ax, w (Fin.castAdd m i) = false
    · simp only [eq_true hw, ↓reduceIte]
      have hiff : (w = Fin.append (fun _ : Fin ax ↦ false) u) ↔
          ((fun j : Fin m ↦ w (Fin.natAdd ax j)) = u) := by
        constructor
        · intro h; subst h; ext j; exact Fin.append_right _ _ j
        · intro h; ext k
          by_cases hk : k.1 < ax
          · have hk' : k = Fin.castAdd m ⟨k.1, hk⟩ := Fin.ext rfl
            rw [hk', Fin.append_left]; exact hw ⟨k.1, hk⟩
          · have hk' : k = Fin.natAdd ax ⟨k.1 - ax, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hk', Fin.append_right]; exact congrFun h ⟨k.1 - ax, by omega⟩
      exact if_congr hiff rfl rfl
    · have hne : w ≠ Fin.append (fun _ : Fin ax ↦ false) u := by
        intro h; subst h; exact hw (fun i ↦ Fin.append_left _ _ i)
      simp only [eq_false hw, eq_false hne, ↓reduceIte]
  have h1 := halfGaussWindow_eval m hα Ψu (ket u) hinit_u u
  have hzero_u : ∀ s ∈ halfGaussWindowSpecs m α, ∀ w : Fin (ax + m) → Bool,
      w (Fin.castAdd m s.anc) = true → Ψu.ofLp w = 0 := by
    intro s _ w hw
    have hnf : ¬∀ i : Fin ax, w (Fin.castAdd m i) = false := by
      push Not; exact ⟨s.anc, by simp [hw]⟩
    rw [hinit_u]
    simp only [eq_false hnf, ↓reduceIte]
  have h2 := eval_blockCircuit_of_fresh_ancillas (halfGaussWindowSpecs m α)
    (halfGaussWindowSpecs_anc_nodup m α) Ψu hzero_u (Fin.append (fun _ : Fin ax ↦ false) u)
    (fun s _ ↦ Fin.append_left _ _ s.anc)
  rw [halfGaussWindowCircuit, h2] at h1
  have hΨu_at : Ψu.ofLp (Fin.append (fun _ : Fin ax ↦ false) u) = 1 := by simp [Ψu, ket_apply]
  have hket_u : (ket u).ofLp u = 1 := by simp [ket_apply]
  rw [hΨu_at, hket_u, mul_one, mul_one] at h1
  have hmap_u : ((halfGaussWindowSpecs m α).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin ax ↦ false) u) (Fin.natAdd ax (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1) =
      ((halfGaussWindowSpecs m α).map fun s ↦
        if ∀ i : Fin s.arity, u (s.ctrl i) = true then
          (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1) := by
    refine List.map_congr_left fun s _ ↦ ?_; simp [Fin.append_right]
  rw [← hmap_u]; exact h1

attribute [nolint defsWithUnderscore] halfGaussAncillas halfGaussWindowSpecs halfGaussWindowCircuit
  halfGaussianCircuit mergePairCircuit symmetrizeCircuit fullGaussPairSpecs fullGaussianCircuit
  fullGaussSubnorm unmergedGaussSubnorm betaGaussianUnnorm

end Papers.arxiv_2508_03987


