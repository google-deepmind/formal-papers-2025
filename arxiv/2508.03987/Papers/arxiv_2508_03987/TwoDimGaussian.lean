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

public import Papers.arxiv_2508_03987.Optimizations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Gaussian State-Preparation Circuits

Two-dimensional zero-covariance (`∑_{x,y} α^{x² + y²} |x⟩|y⟩`) and correlated
(`∑_{x,y} α^{x² + x y + y²} |x⟩|y⟩`) Gaussian state-preparation circuits from Section 6 and
Figure 12 of `arXiv:2508.03987` (`main.tex:324-330`).

Both the fresh-ancilla diagonal block-encoding circuits and the merged ancilla-reused parallel
protocols (using `A_{2j}` single-qubit rotations, `⌊m/2⌋ + ⌊m/2⌋` reused ancillas for the
uncorrelated case, and `(m + m) / 2 = m` reused ancillas across `numPairLayers (m + m)`
vertex-disjoint parallel layers for the correlated case) are formalized.

## Main results

* `Papers.arxiv_2508_03987.twoDimUncorrelatedCircuit_isStatePreparation`: fresh-ancilla
  zero-covariance 2D Gaussian circuit with no entangling gates between `|x⟩` and `|y⟩`.
* `Papers.arxiv_2508_03987.twoDimCorrelatedCircuit_isStatePreparation`: fresh-ancilla correlated
  2D Gaussian circuit adding `m²` cross-register doubly-controlled `B_{j+k}` gates.
* `Papers.arxiv_2508_03987.twoDimUncorrReusedFinal_eq` and
  `twoDimUncorrReusedLayerCircuit_disjoint_wires`: merged ancilla-reused 2D zero-covariance
  protocol (Figure 12 Top) with strict subnormalization boost over the unmerged circuit.
* `Papers.arxiv_2508_03987.twoDimCorrReusedFinal_eq` and
  `twoDimCorrReusedLayerCircuit_disjoint_wires`: merged ancilla-reused 2D correlated protocol
  (Figure 12 Bottom) with strict subnormalization boost over the unmerged circuit.
* `Papers.arxiv_2508_03987.twoDimGaussian_neg_exponent_false` and
  `witness_fig12_six_qubit_2d_gaussian`: counterexample to the caption's negative-exponent typo
  and concrete 6-qubit Figure 12 witness (`m = 3, α = 1/2`).
-/

public section

namespace Papers.arxiv_2508_03987

open Cslib.Quantum Finset

/-- Unnormalized 2D zero-covariance Gaussian `∑_{x, y=0}^{2^m-1} α^{x² + y²} |x⟩|y⟩` (Figure 12
Top, `main.tex:328`). -/
noncomputable def twoDimUncorrelatedUnnorm (m : ℕ) (α : ℝ) : Qubits (m + m) :=
  WithLp.toLp 2 fun z ↦
    ((α ^ (natOfBits (fun j : Fin m ↦ z (Fin.castAdd m j)) ^ 2 +
      natOfBits (fun j : Fin m ↦ z (Fin.natAdd m j)) ^ 2) : ℝ) : ℂ)

theorem twoDimUncorrelatedUnnorm_norm_sq_pos (m : ℕ) (α : ℝ) :
    0 < ‖twoDimUncorrelatedUnnorm m α‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
  simp [twoDimUncorrelatedUnnorm, natOfBits_all_false]

/-- Normalized 2D zero-covariance Gaussian state `∝ ∑_{x, y=0}^{2^m-1} α^{x² + y²} |x⟩|y⟩`. -/
noncomputable def twoDimUncorrelatedState (m : ℕ) (α : ℝ) : Qubits (m + m) :=
  ((‖twoDimUncorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ) • twoDimUncorrelatedUnnorm m α

theorem norm_twoDimUncorrelatedState (m : ℕ) (α : ℝ) : ‖twoDimUncorrelatedState m α‖ = 1 := by
  have hpos : 0 < ‖twoDimUncorrelatedUnnorm m α‖ := by
    nlinarith [twoDimUncorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimUncorrelatedUnnorm m α)]
  rw [twoDimUncorrelatedState, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Non-interacting 2D zero-covariance block-encoding specs (no cross-register gates between `|x⟩`
and `|y⟩`, Figure 12 Top, `main.tex:328`). -/
noncomputable def twoDimUncorrelatedSpecs (m : ℕ) (α : ℝ) :
    List (BlockGateSpec (halfGaussAncillas m + halfGaussAncillas m) (m + m)) :=
  let ax := halfGaussAncillas m
  let xSpecs : List (BlockGateSpec (ax + ax) (m + m)) :=
    (halfGaussWindowSpecs m α).map fun s ↦
      ⟨s.arity, s.ctrl.trans ⟨Fin.castAdd m, Fin.castAdd_injective m m⟩, s.gate,
        Fin.castAdd ax s.anc⟩
  let ySpecs : List (BlockGateSpec (ax + ax) (m + m)) :=
    (halfGaussWindowSpecs m α).map fun s ↦
      ⟨s.arity, s.ctrl.trans ⟨Fin.natAdd m, Fin.natAdd_injective m m⟩, s.gate, Fin.natAdd ax s.anc⟩
  xSpecs ++ ySpecs

/-- Full 2D zero-covariance Gaussian state-preparation circuit (Figure 12 Top, `main.tex:328`). -/
noncomputable def twoDimUncorrelatedCircuit (m : ℕ) (α : ℝ) :
    Circuit ((halfGaussAncillas m + halfGaussAncillas m) + (m + m)) :=
  dataHadamardLayer (halfGaussAncillas m + halfGaussAncillas m) (m + m) ++
    blockCircuit (twoDimUncorrelatedSpecs m α)

/-- Figure 12 Top (`main.tex:324-330`): for `|α| ≤ 1`, `twoDimUncorrelatedCircuit m α` prepares
the normalized 2D zero-covariance Gaussian `∝ ∑_{x,y=0}^{2^m-1} α^{x² + y²} |x⟩|y⟩` with no
entangling gates between the `|x⟩` and `|y⟩` registers. -/
theorem twoDimUncorrelatedCircuit_isStatePreparation (m : ℕ) {α : ℝ} (hα : |α| ≤ 1) :
    IsStatePreparation (a_c := 0) (a_p := halfGaussAncillas m + halfGaussAncillas m)
      (twoDimUncorrelatedCircuit m α)
      ((((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ * ‖twoDimUncorrelatedUnnorm m α‖ : ℝ) : ℂ))
      (twoDimUncorrelatedState m α) := by
  let ax := halfGaussAncillas m
  let a := ax + ax
  refine isStatePreparation_of_postselect (norm_twoDimUncorrelatedState m α)
    (fun y hy ↦ absurd (Subsingleton.elim _ _) hy) fun z ↦ ?_
  rw [joinRegister_zero_clean, twoDimUncorrelatedCircuit, Circuit.run, Circuit.eval_append]
  have hnd_anc : ((twoDimUncorrelatedSpecs m α).map BlockGateSpec.anc).Nodup := by
    unfold twoDimUncorrelatedSpecs
    rw [List.map_append, List.map_map, List.map_map]
    have hbase := halfGaussWindowSpecs_anc_nodup m α
    have h1 : (((halfGaussWindowSpecs m α).map BlockGateSpec.anc).map
        (fun u : Fin ax ↦ Fin.castAdd ax u)).Nodup :=
      hbase.map (Fin.castAdd_injective ax ax)
    have h2 : (((halfGaussWindowSpecs m α).map BlockGateSpec.anc).map
        (fun u : Fin ax ↦ Fin.natAdd ax u)).Nodup :=
      hbase.map (Fin.natAdd_injective ax ax)
    rw [List.map_map] at h1 h2
    refine List.nodup_append.mpr ⟨h1, h2, ?_⟩
    intro u hu1 v hv2 heq
    simp only [List.mem_map] at hu1 hv2
    rcases hu1 with ⟨s1, _, rfl⟩
    rcases hv2 with ⟨s2, _, rfl⟩
    have := congrArg Fin.val heq; dsimp at this; omega
  have hzero_had : ∀ s ∈ twoDimUncorrelatedSpecs m α, ∀ w : Fin (a + (m + m)) → Bool,
      w (Fin.castAdd (m + m) s.anc) = true →
      ((dataHadamardLayer a (m + m)).run (fun _ ↦ false)).ofLp w = 0 := by
    intro s _ w hw
    have hnf : ¬∀ i : Fin a, w (Fin.castAdd (m + m) i) = false := by
      push Not; exact ⟨s.anc, by simp [hw]⟩
    rw [dataHadamardLayer_run]
    simp only [eq_false hnf, ↓reduceIte]
  have hz_anc : ∀ s ∈ twoDimUncorrelatedSpecs m α,
      (Fin.append (fun _ : Fin a ↦ false) z) (Fin.castAdd (m + m) s.anc) = false :=
    fun s _ ↦ Fin.append_left _ _ s.anc
  change ((blockCircuit (twoDimUncorrelatedSpecs m α)).eval
      ((dataHadamardLayer a (m + m)).run (fun _ ↦ false))).ofLp
      (Fin.append (fun _ : Fin a ↦ false) z) = _
  rw [eval_blockCircuit_of_fresh_ancillas _ hnd_anc _ hzero_had _ hz_anc]
  have hall : ∀ i : Fin a,
      (Fin.append (fun _ : Fin a ↦ false) z) (Fin.castAdd (m + m) i) = false :=
    fun i ↦ Fin.append_left _ _ i
  rw [dataHadamardLayer_run]
  simp only [eq_true hall, ↓reduceIte]
  set xBits : Fin m → Bool := fun j ↦ z (Fin.castAdd m j)
  set yBits : Fin m → Bool := fun j ↦ z (Fin.natAdd m j)
  have hprod_all : ((twoDimUncorrelatedSpecs m α).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin a ↦ false) z) (Fin.natAdd a (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1).prod =
      ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) := by
    unfold twoDimUncorrelatedSpecs
    rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    have h1 : (((halfGaussWindowSpecs m α).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) z)
            (Fin.natAdd a ((s.ctrl.trans ⟨Fin.castAdd m, Fin.castAdd_injective m m⟩) i)) = true
        then (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod) =
        ((α ^ (natOfBits xBits ^ 2) : ℝ) : ℂ) := by
      simpa [Fin.append_right, xBits] using halfGaussWindowSpecs_prod_eq m hα xBits
    have h2 : (((halfGaussWindowSpecs m α).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) z)
            (Fin.natAdd a ((s.ctrl.trans ⟨Fin.natAdd m, Fin.natAdd_injective m m⟩) i)) = true
        then (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod) =
        ((α ^ (natOfBits yBits ^ 2) : ℝ) : ℂ) := by
      simpa [Fin.append_right, yBits] using halfGaussWindowSpecs_prod_eq m hα yBits
    change _ * _ = _
    rw [h1, h2]
    norm_cast
    rw [← pow_add]
  rw [hprod_all]
  have hnorm_pos : 0 < ‖twoDimUncorrelatedUnnorm m α‖ := by
    nlinarith [twoDimUncorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimUncorrelatedUnnorm m α)]
  have hcancel :
      (‖twoDimUncorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimUncorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hnorm_pos.ne'
  have happ : (twoDimUncorrelatedUnnorm m α).ofLp z =
      ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) := rfl
  simp only [twoDimUncorrelatedState, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, happ]
  calc ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ : ℝ) : ℂ)
      = (((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ : ℝ) : ℂ) *
          ((‖twoDimUncorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimUncorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ)) *
          ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) := by
        rw [hcancel, mul_one]; ring
    _ = _ := by ring

/-- Unnormalized 2D correlated Gaussian `∑_{x, y=0}^{2^m-1} α^{x² + x y + y²} |x⟩|y⟩` (Figure 12
Bottom, `main.tex:328`). -/
noncomputable def twoDimCorrelatedUnnorm (m : ℕ) (α : ℝ) : Qubits (m + m) :=
  WithLp.toLp 2 fun z ↦
    ((α ^ (natOfBits (fun j : Fin m ↦ z (Fin.castAdd m j)) ^ 2 +
      natOfBits (fun j : Fin m ↦ z (Fin.castAdd m j)) *
        natOfBits (fun j : Fin m ↦ z (Fin.natAdd m j)) +
      natOfBits (fun j : Fin m ↦ z (Fin.natAdd m j)) ^ 2) : ℝ) : ℂ)

theorem twoDimCorrelatedUnnorm_norm_sq_pos (m : ℕ) (α : ℝ) :
    0 < ‖twoDimCorrelatedUnnorm m α‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ false, mem_univ _, ?_⟩
  simp [twoDimCorrelatedUnnorm, natOfBits_all_false]

/-- Normalized 2D correlated Gaussian state `∝ ∑_{x, y=0}^{2^m-1} α^{x² + x y + y²} |x⟩|y⟩`. -/
noncomputable def twoDimCorrelatedState (m : ℕ) (α : ℝ) : Qubits (m + m) :=
  ((‖twoDimCorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ) • twoDimCorrelatedUnnorm m α

theorem norm_twoDimCorrelatedState (m : ℕ) (α : ℝ) : ‖twoDimCorrelatedState m α‖ = 1 := by
  have hpos : 0 < ‖twoDimCorrelatedUnnorm m α‖ := by
    nlinarith [twoDimCorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimCorrelatedUnnorm m α)]
  rw [twoDimCorrelatedState, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Number of persistent ancillas for the 2D correlated Gaussian circuit: two half-Gaussian
windows plus `m * m` cross-register doubly-controlled `B_{j+k}` gates. -/
def twoDimCorrAncillas (m : ℕ) : ℕ :=
  halfGaussAncillas m + halfGaussAncillas m + m * m

/-- Block-encoding gate specifications for the 2D correlated Gaussian `α^{x² + x y + y²}`
(Figure 12 Bottom, `main.tex:328`). -/
noncomputable def twoDimCorrelatedSpecs (m : ℕ) (α : ℝ) :
    List (BlockGateSpec (twoDimCorrAncillas m) (m + m)) :=
  let ax := halfGaussAncillas m
  let xSpecs : List (BlockGateSpec (twoDimCorrAncillas m) (m + m)) :=
    (halfGaussWindowSpecs m α).map fun s ↦
      ⟨s.arity, s.ctrl.trans ⟨Fin.castAdd m, Fin.castAdd_injective m m⟩, s.gate,
        Fin.castAdd (m * m) (Fin.castAdd ax s.anc)⟩
  let ySpecs : List (BlockGateSpec (twoDimCorrAncillas m) (m + m)) :=
    (halfGaussWindowSpecs m α).map fun s ↦
      ⟨s.arity, s.ctrl.trans ⟨Fin.natAdd m, Fin.natAdd_injective m m⟩, s.gate,
        Fin.castAdd (m * m) (Fin.natAdd ax s.anc)⟩
  let crossSpecs : List (BlockGateSpec (twoDimCorrAncillas m) (m + m)) :=
    (List.finRange (m * m)).map fun (idx : Fin (m * m)) ↦
      let p : Fin m × Fin m := finProdFinEquiv.symm idx
      have hne : Fin.castAdd m p.1 ≠ Fin.natAdd m p.2 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      ⟨2, wire2 (Fin.castAdd m p.1) (Fin.natAdd m p.2) hne, bGate α (p.1.1 + p.2.1),
        Fin.natAdd (ax + ax) idx⟩
  xSpecs ++ ySpecs ++ crossSpecs

/-- Full 2D correlated Gaussian state-preparation circuit (Figure 12 Bottom, `main.tex:328`). -/
noncomputable def twoDimCorrelatedCircuit (m : ℕ) (α : ℝ) :
    Circuit (twoDimCorrAncillas m + (m + m)) :=
  dataHadamardLayer (twoDimCorrAncillas m) (m + m) ++
    blockCircuit (twoDimCorrelatedSpecs m α)

/-- Figure 12 Bottom (`main.tex:324-330`): for `|α| ≤ 1`, `twoDimCorrelatedCircuit m α` prepares
the normalized 2D correlated Gaussian `∝ ∑_{x,y=0}^{2^m-1} α^{x² + x y + y²} |x⟩|y⟩` using
cross-register doubly-controlled `B_{j+k}` gates. -/
theorem twoDimCorrelatedCircuit_isStatePreparation (m : ℕ) {α : ℝ} (hα : |α| ≤ 1) :
    IsStatePreparation (a_c := 0) (a_p := twoDimCorrAncillas m)
      (twoDimCorrelatedCircuit m α)
      ((((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ * ‖twoDimCorrelatedUnnorm m α‖ : ℝ) : ℂ))
      (twoDimCorrelatedState m α) := by
  let a := twoDimCorrAncillas m
  let ax := halfGaussAncillas m
  refine isStatePreparation_of_postselect (norm_twoDimCorrelatedState m α)
    (fun y hy ↦ absurd (Subsingleton.elim _ _) hy) fun z ↦ ?_
  rw [joinRegister_zero_clean, twoDimCorrelatedCircuit, Circuit.run, Circuit.eval_append]
  have hnd_anc : ((twoDimCorrelatedSpecs m α).map BlockGateSpec.anc).Nodup := by
    unfold twoDimCorrelatedSpecs
    rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
    have hbase := halfGaussWindowSpecs_anc_nodup m α
    have h1 : (((halfGaussWindowSpecs m α).map BlockGateSpec.anc).map
        (fun u : Fin ax ↦ Fin.castAdd (m * m) (Fin.castAdd ax u))).Nodup :=
      hbase.map (fun u v huv ↦ Fin.castAdd_injective ax ax (Fin.castAdd_injective _ _ huv))
    have h2 : (((halfGaussWindowSpecs m α).map BlockGateSpec.anc).map
        (fun u : Fin ax ↦ Fin.castAdd (m * m) (Fin.natAdd ax u))).Nodup :=
      hbase.map (fun u v huv ↦ Fin.natAdd_injective ax ax (Fin.castAdd_injective _ _ huv))
    have h3 : ((List.finRange (m * m)).map (fun idx ↦ Fin.natAdd (ax + ax) idx)).Nodup :=
      (List.nodup_finRange _).map (Fin.natAdd_injective _ _)
    rw [List.map_map] at h1 h2
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h1, h2, ?_⟩, h3, ?_⟩
    · intro u hu1 v hv2 heq
      simp only [List.mem_map] at hu1 hv2
      rcases hu1 with ⟨s1, _, rfl⟩
      rcases hv2 with ⟨s2, _, rfl⟩
      have := congrArg Fin.val heq; dsimp at this; omega
    · intro u hu1 v hv2 heq
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu1 hv2
      rcases hv2 with ⟨idx, rfl⟩
      rcases hu1 with ⟨s1, _, rfl⟩ | ⟨s2, _, rfl⟩ <;>
        (have := congrArg Fin.val heq; dsimp at this; omega)
  have hzero_had : ∀ s ∈ twoDimCorrelatedSpecs m α, ∀ w : Fin (a + (m + m)) → Bool,
      w (Fin.castAdd (m + m) s.anc) = true →
      ((dataHadamardLayer a (m + m)).run (fun _ ↦ false)).ofLp w = 0 := by
    intro s _ w hw
    have hnf : ¬∀ i : Fin a, w (Fin.castAdd (m + m) i) = false := by
      push Not; exact ⟨s.anc, by simp [hw]⟩
    rw [dataHadamardLayer_run]
    simp only [eq_false hnf, ↓reduceIte]
  have hz_anc : ∀ s ∈ twoDimCorrelatedSpecs m α,
      (Fin.append (fun _ : Fin a ↦ false) z) (Fin.castAdd (m + m) s.anc) = false :=
    fun s _ ↦ Fin.append_left _ _ s.anc
  change ((blockCircuit (twoDimCorrelatedSpecs m α)).eval
      ((dataHadamardLayer a (m + m)).run (fun _ ↦ false))).ofLp
      (Fin.append (fun _ : Fin a ↦ false) z) = _
  rw [eval_blockCircuit_of_fresh_ancillas _ hnd_anc _ hzero_had _ hz_anc]
  have hall : ∀ i : Fin a,
      (Fin.append (fun _ : Fin a ↦ false) z) (Fin.castAdd (m + m) i) = false :=
    fun i ↦ Fin.append_left _ _ i
  rw [dataHadamardLayer_run]
  simp only [eq_true hall, ↓reduceIte]
  set xBits : Fin m → Bool := fun j ↦ z (Fin.castAdd m j)
  set yBits : Fin m → Bool := fun j ↦ z (Fin.natAdd m j)
  have hprod_all : ((twoDimCorrelatedSpecs m α).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin a ↦ false) z) (Fin.natAdd a (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1).prod =
      ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
        ℝ) : ℂ) := by
    unfold twoDimCorrelatedSpecs
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    have hx_part : (((halfGaussWindowSpecs m α).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) z)
            (Fin.natAdd a ((s.ctrl.trans ⟨Fin.castAdd m, Fin.castAdd_injective m m⟩) i)) = true
        then (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod) =
        ((α ^ (natOfBits xBits ^ 2) : ℝ) : ℂ) := by
      simpa [Fin.append_right, xBits] using halfGaussWindowSpecs_prod_eq m hα xBits
    have hy_part : (((halfGaussWindowSpecs m α).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) z)
            (Fin.natAdd a ((s.ctrl.trans ⟨Fin.natAdd m, Fin.natAdd_injective m m⟩) i)) = true
        then (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod) =
        ((α ^ (natOfBits yBits ^ 2) : ℝ) : ℂ) := by
      simpa [Fin.append_right, yBits] using halfGaussWindowSpecs_prod_eq m hα yBits
    have hcross_part : (((List.finRange (m * m)).map fun (idx : Fin (m * m)) ↦
        let p : Fin m × Fin m := finProdFinEquiv.symm idx
        let hne : Fin.castAdd m p.1 ≠ Fin.natAdd m p.2 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        ({ arity := 2, ctrl := wire2 (Fin.castAdd m p.1) (Fin.natAdd m p.2) hne,
           gate := bGate α (p.1.1 + p.2.1), anc := Fin.natAdd (ax + ax) idx } :
          BlockGateSpec a (m + m))).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin a ↦ false) z) (Fin.natAdd a (s.ctrl i)) = true then
          (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1).prod = ((α ^ (natOfBits xBits * natOfBits yBits) : ℝ) : ℂ) := by
      rw [List.map_map, ← Fin.prod_univ_def]
      simp only [Function.comp_apply]
      have hterm : ∀ idx : Fin (m * m),
          (if ∀ i : Fin 2, (Fin.append (fun _ : Fin a ↦ false) z)
              (Fin.natAdd a (wire2 (Fin.castAdd m (finProdFinEquiv.symm idx).1)
                (Fin.natAdd m (finProdFinEquiv.symm idx).2) (by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega) i)) = true then
            (bGate α ((finProdFinEquiv.symm idx).1.1 + (finProdFinEquiv.symm idx).2.1) :
              Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
          else 1) =
          ((α ^ (2 ^ ((finProdFinEquiv.symm idx).1.1 + (finProdFinEquiv.symm idx).2.1) *
            (bitNat (xBits (finProdFinEquiv.symm idx).1) *
              bitNat (yBits (finProdFinEquiv.symm idx).2))) : ℝ) : ℂ) := by
        intro idx
        set p := finProdFinEquiv.symm idx
        have hne_p : Fin.castAdd m p.1 ≠ Fin.natAdd m p.2 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hcond : (∀ i : Fin 2, (Fin.append (fun _ : Fin a ↦ false) z)
            (Fin.natAdd a (wire2 (Fin.castAdd m p.1) (Fin.natAdd m p.2) hne_p i)) = true) ↔
            (xBits p.1 = true ∧ yBits p.2 = true) := by
          simp only [Fin.forall_fin_two, Fin.isValue, wire2_zero, wire2_one,
            Fin.append_right, xBits, yBits]
        rw [bGate_apply hα, if_congr hcond rfl rfl]
        cases xBits p.1 <;> cases yBits p.2 <;> simp
      simp_rw [hterm]
      rw [Fintype.prod_equiv finProdFinEquiv.symm _
        (fun p : Fin m × Fin m ↦ ((α ^ (2 ^ (p.1.1 + p.2.1) *
          (bitNat (xBits p.1) * bitNat (yBits p.2))) : ℝ) : ℂ)) (fun _ ↦ rfl)]
      rw [Fintype.prod_prod_type]
      norm_cast
      have hxy : natOfBits xBits * natOfBits yBits =
          ∑ j : Fin m, ∑ k : Fin m, 2 ^ (j.1 + k.1) * (bitNat (xBits j) * bitNat (yBits k)) := by
        rw [natOfBits_eq_sum, natOfBits_eq_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_add]; ring
      rw [hxy]
      simp_rw [Finset.prod_pow_eq_pow_sum]
    change (_ * _) * _ = _
    rw [hx_part, hy_part, hcross_part]
    norm_cast
    rw [← pow_add, ← pow_add]
    congr 1; ring
  rw [hprod_all]
  have hnorm_pos : 0 < ‖twoDimCorrelatedUnnorm m α‖ := by
    nlinarith [twoDimCorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimCorrelatedUnnorm m α)]
  have hcancel :
      (‖twoDimCorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimCorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hnorm_pos.ne'
  have happ : (twoDimCorrelatedUnnorm m α).ofLp z =
      ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
        ℝ) : ℂ) := rfl
  simp only [twoDimCorrelatedState, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, happ]
  calc ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
            ℝ) : ℂ) *
          (((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ : ℝ) : ℂ)
      = (((Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ : ℝ) : ℂ) *
          ((‖twoDimCorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimCorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ)) *
          ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
            ℝ) : ℂ) := by
        rw [hcancel, mul_one]; ring
    _ = _ := by ring

/-! ### Merged Ancilla-Reused 2D Gaussian Protocols (Section 6, Figure 12, `main.tex:324-330`) -/

/-- Initial merged single-qubit `A`-rotation layer on `m + m` data qubits (`A_{2j}` on each
`x_j` and each `y_j`), preparing `∝ ∑_{x,y} α^{∑_j 4^j x_j + ∑_j 4^j y_j} |x⟩|y⟩` with zero
ancillas (Figure 12, `main.tex:223, 324-330`). -/
noncomputable def twoDimMergedInitCircuit (m : ℕ) (α : ℝ) : Circuit (m + m) :=
  singleQubitLayer fun i : Fin (m + m) ↦
    if i.1 < m then aGate α (2 * i.1) else aGate α (2 * (i.1 - m))

/-- Unnormalized `(m + m)`-qubit data state prepared by `twoDimMergedInitCircuit m α`. -/
noncomputable def twoDimMergedInit (m : ℕ) (α : ℝ) : Qubits (m + m) :=
  (twoDimMergedInitCircuit m α).run (fun _ ↦ false)

/-- Exact amplitudes of `twoDimMergedInit m α`. -/
theorem twoDimMergedInit_apply (m : ℕ) (α : ℝ) (z : Fin (m + m) → Bool) :
    (twoDimMergedInit m α).ofLp z =
      (((∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹) *
        α ^ (∑ j : Fin m, 4 ^ j.1 * bitNat (z (Fin.castAdd m j)) +
          ∑ j : Fin m, 4 ^ j.1 * bitNat (z (Fin.natAdd m j))) : ℝ) : ℂ) := by
  rw [twoDimMergedInit, twoDimMergedInitCircuit, eval_singleQubitLayer_ket_false]
  rw [Fin.prod_univ_add]
  have hsingle : ∀ (k : ℕ) (b : Bool),
      (aGate α (2 * k) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ b) (fun _ ↦ false) =
        (((Real.sqrt (1 + α ^ (2 * 4 ^ k)))⁻¹ * α ^ (4 ^ k * bitNat b) : ℝ) : ℂ) := by
    intro k b
    rw [aGate_apply]
    have hpow4 : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    have hpow24 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ', hpow4]
    rw [hpow4, hpow24]
    cases b <;> simp [bitNat_false, bitNat_true]
  have hx_prod : (∏ j : Fin m,
      ((if (Fin.castAdd m j).1 < m then aGate α (2 * (Fin.castAdd m j).1)
        else aGate α (2 * ((Fin.castAdd m j).1 - m)) : Gate 1) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ z (Fin.castAdd m j)) (fun _ ↦ false)) =
      (((∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * 4 ^ j.1)))⁻¹) *
        α ^ (∑ j : Fin m, 4 ^ j.1 * bitNat (z (Fin.castAdd m j))) : ℝ) : ℂ) := by
    have hterm : ∀ j : Fin m,
        ((if (Fin.castAdd m j).1 < m then aGate α (2 * (Fin.castAdd m j).1)
          else aGate α (2 * ((Fin.castAdd m j).1 - m)) : Gate 1) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ z (Fin.castAdd m j)) (fun _ ↦ false) =
          (((Real.sqrt (1 + α ^ (2 * 4 ^ j.1)))⁻¹ *
            α ^ (4 ^ j.1 * bitNat (z (Fin.castAdd m j))) : ℝ) : ℂ) := by
      intro j
      simp only [Fin.val_castAdd, j.2, ↓reduceIte]
      exact hsingle j.1 (z (Fin.castAdd m j))
    simp_rw [hterm]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hy_prod : (∏ j : Fin m,
      ((if (Fin.natAdd m j).1 < m then aGate α (2 * (Fin.natAdd m j).1)
        else aGate α (2 * ((Fin.natAdd m j).1 - m)) : Gate 1) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ z (Fin.natAdd m j)) (fun _ ↦ false)) =
      (((∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * 4 ^ j.1)))⁻¹) *
        α ^ (∑ j : Fin m, 4 ^ j.1 * bitNat (z (Fin.natAdd m j))) : ℝ) : ℂ) := by
    have hterm : ∀ j : Fin m,
        ((if (Fin.natAdd m j).1 < m then aGate α (2 * (Fin.natAdd m j).1)
          else aGate α (2 * ((Fin.natAdd m j).1 - m)) : Gate 1) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ z (Fin.natAdd m j)) (fun _ ↦ false) =
          (((Real.sqrt (1 + α ^ (2 * 4 ^ j.1)))⁻¹ *
            α ^ (4 ^ j.1 * bitNat (z (Fin.natAdd m j))) : ℝ) : ℂ) := by
      intro j
      have hnot : ¬(Fin.natAdd m j).1 < m := by simp
      have hsub : (Fin.natAdd m j).1 - m = j.1 := by simp
      simp only [eq_false hnot, ↓reduceIte, hsub]
      exact hsingle j.1 (z (Fin.natAdd m j))
    simp_rw [hterm]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hx_prod, hy_prod, ← Complex.ofReal_mul]
  congr 1
  have hsq_prod :
      (∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * 4 ^ j.1)))⁻¹) *
        (∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * 4 ^ j.1)))⁻¹) =
        ∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnonneg : 0 ≤ α ^ (2 * 4 ^ j.1) := (even_two_mul _).pow_nonneg α
    rw [← mul_inv, Real.mul_self_sqrt (by linarith)]
  calc ((∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * 4 ^ j.1)))⁻¹) *
          α ^ (∑ j : Fin m, 4 ^ j.1 * bitNat (z (Fin.castAdd m j)))) *
        ((∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * 4 ^ j.1)))⁻¹) *
          α ^ (∑ j : Fin m, 4 ^ j.1 * bitNat (z (Fin.natAdd m j))))
      = ((∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * 4 ^ j.1)))⁻¹) *
          (∏ j : Fin m, (Real.sqrt (1 + α ^ (2 * 4 ^ j.1)))⁻¹)) *
        (α ^ (∑ j : Fin m, 4 ^ j.1 * bitNat (z (Fin.castAdd m j))) *
          α ^ (∑ j : Fin m, 4 ^ j.1 * bitNat (z (Fin.natAdd m j)))) := by ring
    _ = _ := by rw [hsq_prod, ← pow_add]

/-- Merged ancilla-reused parallel layer specs for the 2D zero-covariance Gaussian
(Figure 12 Top, `main.tex:328`): uses `m / 2` reused ancillas for `|x⟩` and `m / 2` reused
ancillas for `|y⟩`, with NO cross-register gates between `|x⟩` and `|y⟩`. -/
noncomputable def twoDimUncorrReusedLayerSpecs (m : ℕ) (α : ℝ)
    (c : Fin (numPairLayers m)) : List (BlockGateSpec (m / 2 + m / 2) (m + m)) :=
  let L := (layerPairs m c).toList
  ((List.finRange (m / 2)).map fun (idx : Fin (m / 2)) ↦
    have hidx : idx.1 < L.length := by rw [Finset.length_toList, card_layerPairs]; exact idx.2
    let p := L[idx.1]'hidx
    have hp_mem : p ∈ layerPairs m c := Finset.mem_toList.mp (List.getElem_mem hidx)
    have hne : Fin.castAdd m p.1 ≠ Fin.castAdd m p.2 :=
      (Fin.castAdd_injective m m).ne
        (ne_of_lt (mem_strictPairs.mp (mem_layerPairs hp_mem)))
    ⟨2, wire2 (Fin.castAdd m p.1) (Fin.castAdd m p.2) hne,
      bGate α (p.1.1 + p.2.1 + 1), Fin.castAdd (m / 2) idx⟩) ++
  ((List.finRange (m / 2)).map fun (idx : Fin (m / 2)) ↦
    have hidx : idx.1 < L.length := by rw [Finset.length_toList, card_layerPairs]; exact idx.2
    let p := L[idx.1]'hidx
    have hp_mem : p ∈ layerPairs m c := Finset.mem_toList.mp (List.getElem_mem hidx)
    have hne : Fin.natAdd m p.1 ≠ Fin.natAdd m p.2 :=
      (Fin.natAdd_injective m m).ne
        (ne_of_lt (mem_strictPairs.mp (mem_layerPairs hp_mem)))
    ⟨2, wire2 (Fin.natAdd m p.1) (Fin.natAdd m p.2) hne,
      bGate α (p.1.1 + p.2.1 + 1), Fin.natAdd (m / 2) idx⟩)

/-- Parallel circuit for layer `c` of the merged ancilla-reused 2D zero-covariance protocol. -/
noncomputable def twoDimUncorrReusedLayerCircuit (m : ℕ) (α : ℝ)
    (c : Fin (numPairLayers m)) : Circuit ((m / 2 + m / 2) + (m + m)) :=
  blockCircuit (twoDimUncorrReusedLayerSpecs m α c)

/-- Non-interacting property of Figure 12 Top (`main.tex:328`): every gate in
`twoDimUncorrReusedLayerSpecs` touches exclusively the `|x⟩` register (and `x`-ancillas) OR
exclusively the `|y⟩` register (and `y`-ancillas). -/
theorem twoDimUncorrReusedLayerSpecs_no_cross (m : ℕ) (α : ℝ)
    (c : Fin (numPairLayers m)) {s : BlockGateSpec (m / 2 + m / 2) (m + m)}
    (hs : s ∈ twoDimUncorrReusedLayerSpecs m α c) :
    ((∀ i : Fin s.arity, (s.ctrl i).1 < m) ∧ s.anc.1 < m / 2) ∨
      ((∀ i : Fin s.arity, m ≤ (s.ctrl i).1) ∧ m / 2 ≤ s.anc.1) := by
  dsimp only [twoDimUncorrReusedLayerSpecs] at hs
  rw [List.mem_append] at hs
  rcases hs with hx | hy
  · left
    rw [List.mem_map] at hx
    rcases hx with ⟨idx, _, rfl⟩
    refine ⟨fun i ↦ ?_, by simp [idx.2]⟩
    fin_cases i <;> simp [Fin.is_lt]
  · right
    rw [List.mem_map] at hy
    rcases hy with ⟨idx, _, rfl⟩
    refine ⟨fun i ↦ ?_, by simp⟩
    fin_cases i <;> simp

/-- All gates within layer `c` of `twoDimUncorrReusedLayerCircuit m α c` act on pairwise
disjoint wire sets (both data controls and reused ancilla targets), enabling depth-1 parallel
execution (`main.tex:268, 328`). -/
theorem twoDimUncorrReusedLayerCircuit_disjoint_wires (m : ℕ) (α : ℝ)
    (c : Fin (numPairLayers m))
    {i j : Fin (twoDimUncorrReusedLayerCircuit m α c).length} (hij : i ≠ j)
    (a : Fin ((twoDimUncorrReusedLayerCircuit m α c)[i]).arity)
    (b : Fin ((twoDimUncorrReusedLayerCircuit m α c)[j]).arity) :
    ((twoDimUncorrReusedLayerCircuit m α c)[i]).wires a ≠
      ((twoDimUncorrReusedLayerCircuit m α c)[j]).wires b := by
  let L := (layerPairs m c).toList
  have hLlen : L.length = m / 2 := by rw [Finset.length_toList, card_layerPairs]
  have hlen : (twoDimUncorrReusedLayerCircuit m α c).length = m / 2 + m / 2 := by
    simp [twoDimUncorrReusedLayerCircuit, blockCircuit_length, twoDimUncorrReusedLayerSpecs]
  have hi_tot : i.1 < m / 2 + m / 2 := by omega
  have hj_tot : j.1 < m / 2 + m / 2 := by omega
  let A := m / 2 + m / 2
  have hmem_wire : ∀ (k : Fin (twoDimUncorrReusedLayerCircuit m α c).length)
      (hk_tot : k.1 < m / 2 + m / 2)
      (t : Fin ((twoDimUncorrReusedLayerCircuit m α c)[k]).arity) (w : Fin (A + (m + m))),
      ((twoDimUncorrReusedLayerCircuit m α c)[k]).wires t = w →
      if hk : k.1 < m / 2 then
        have hkl : k.1 < L.length := by omega
        w.1 = A + (L[k.1]'hkl).1.1 ∨ w.1 = A + (L[k.1]'hkl).2.1 ∨ w.1 = k.1
      else
        have hkl : k.1 - m / 2 < L.length := by omega
        w.1 = A + m + (L[k.1 - m / 2]'hkl).1.1 ∨
          w.1 = A + m + (L[k.1 - m / 2]'hkl).2.1 ∨ w.1 = k.1 := by
    intro k hk_tot t w ht
    have hk_spec : k.1 < (twoDimUncorrReusedLayerSpecs m α c).length := by
      simp [twoDimUncorrReusedLayerSpecs]; omega
    by_cases hk : k.1 < m / 2
    · simp only [hk, ↓reduceDIte]
      have hkl : k.1 < L.length := by omega
      let p := L[k.1]'hkl
      have hp_mem : p ∈ layerPairs m c := Finset.mem_toList.mp (List.getElem_mem hkl)
      have hne : Fin.castAdd m p.1 ≠ Fin.castAdd m p.2 :=
        (Fin.castAdd_injective m m).ne
          (ne_of_lt (mem_strictPairs.mp (mem_layerPairs hp_mem)))
      let sk : BlockGateSpec A (m + m) :=
        ⟨2, wire2 (Fin.castAdd m p.1) (Fin.castAdd m p.2) hne,
          bGate α (p.1.1 + p.2.1 + 1), Fin.castAdd (m / 2) ⟨k.1, hk⟩⟩
      have hopt : (twoDimUncorrReusedLayerSpecs m α c)[k.1]? = some sk := by
        dsimp only [twoDimUncorrReusedLayerSpecs]
        rw [List.getElem?_append_left (by simp [hk])]
        dsimp only [sk, p, L]
        simp [hk]
      have hsk_eq : (twoDimUncorrReusedLayerSpecs m α c)[k.1]'hk_spec = sk :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hk_spec, hopt])
      have hgk : (twoDimUncorrReusedLayerCircuit m α c)[k] = sk.toPlacedGate := by
        change (blockCircuit (twoDimUncorrReusedLayerSpecs m α c))[k.1]'k.2 = _
        rw [blockCircuit_getElem _ k.1 k.2, hsk_eq]
      have hex : ∃ u : Fin sk.toPlacedGate.arity, sk.toPlacedGate.wires u = w := by
        have hsub : ∀ {g₁ g₂ : PlacedGate (A + (m + m))} (hg : g₁ = g₂)
            (u : Fin g₁.arity), g₁.wires u = w → ∃ v : Fin g₂.arity, g₂.wires v = w := by
          rintro g₁ _ rfl u hu; exact ⟨u, hu⟩
        exact hsub hgk t ht
      rw [BlockGateSpec.exists_toPlacedGate_wire_iff] at hex
      rcases hex with ⟨u, hu⟩ | hanc
      · dsimp only [sk] at u hu
        fin_cases u
        · change Fin.natAdd A (wire2 _ _ _ 0) = w at hu
          rw [wire2_zero] at hu
          left; exact (congrArg Fin.val hu).symm
        · change Fin.natAdd A (wire2 _ _ _ 1) = w at hu
          rw [wire2_one] at hu
          right; left; exact (congrArg Fin.val hu).symm
      · right; right; exact (congrArg Fin.val hanc).symm
    · simp only [hk, ↓reduceDIte]
      have hkl : k.1 - m / 2 < L.length := by omega
      let p := L[k.1 - m / 2]'hkl
      have hp_mem : p ∈ layerPairs m c := Finset.mem_toList.mp (List.getElem_mem hkl)
      have hne : Fin.natAdd m p.1 ≠ Fin.natAdd m p.2 :=
        (Fin.natAdd_injective m m).ne
          (ne_of_lt (mem_strictPairs.mp (mem_layerPairs hp_mem)))
      let sk : BlockGateSpec A (m + m) :=
        ⟨2, wire2 (Fin.natAdd m p.1) (Fin.natAdd m p.2) hne,
          bGate α (p.1.1 + p.2.1 + 1), Fin.natAdd (m / 2) ⟨k.1 - m / 2, by omega⟩⟩
      have hopt : (twoDimUncorrReusedLayerSpecs m α c)[k.1]? = some sk := by
        dsimp only [twoDimUncorrReusedLayerSpecs]
        rw [List.getElem?_append_right (by simp; omega)]
        dsimp only [sk, p, L]
        simp [show k.1 - m / 2 < m / 2 by omega]
      have hsk_eq : (twoDimUncorrReusedLayerSpecs m α c)[k.1]'hk_spec = sk :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hk_spec, hopt])
      have hgk : (twoDimUncorrReusedLayerCircuit m α c)[k] = sk.toPlacedGate := by
        change (blockCircuit (twoDimUncorrReusedLayerSpecs m α c))[k.1]'k.2 = _
        rw [blockCircuit_getElem _ k.1 k.2, hsk_eq]
      have hex : ∃ u : Fin sk.toPlacedGate.arity, sk.toPlacedGate.wires u = w := by
        have hsub : ∀ {g₁ g₂ : PlacedGate (A + (m + m))} (hg : g₁ = g₂)
            (u : Fin g₁.arity), g₁.wires u = w → ∃ v : Fin g₂.arity, g₂.wires v = w := by
          rintro g₁ _ rfl u hu; exact ⟨u, hu⟩
        exact hsub hgk t ht
      rw [BlockGateSpec.exists_toPlacedGate_wire_iff] at hex
      rcases hex with ⟨u, hu⟩ | hanc
      · dsimp only [sk] at u hu
        fin_cases u
        · change Fin.natAdd A (wire2 _ _ _ 0) = w at hu
          rw [wire2_zero] at hu
          have hv := congrArg Fin.val hu
          simp only [Fin.val_natAdd] at hv
          dsimp only [p] at hv
          left; omega
        · change Fin.natAdd A (wire2 _ _ _ 1) = w at hu
          rw [wire2_one] at hu
          have hv := congrArg Fin.val hu
          simp only [Fin.val_natAdd] at hv
          dsimp only [p] at hv
          right; left; omega
      · right; right
        have hv := congrArg Fin.val hanc
        simp only [Fin.val_castAdd, Fin.val_natAdd, sk] at hv
        omega
  intro hwire
  have hwi := hmem_wire i hi_tot a _ rfl
  have hwj := hmem_wire j hj_tot b _ hwire.symm
  have hci : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have hnd : L.Nodup := Finset.nodup_toList _
  by_cases hi1 : i.1 < m / 2 <;> by_cases hj1 : j.1 < m / 2
  · simp only [hi1, ↓reduceDIte] at hwi
    simp only [hj1, ↓reduceDIte] at hwj
    have hil : i.1 < L.length := by omega
    have hjl : j.1 < L.length := by omega
    have hdisj := layerPairs_vertex_disjoint c
      (Finset.mem_toList.mp (List.getElem_mem hil))
      (Finset.mem_toList.mp (List.getElem_mem hjl))
      (fun heq ↦ hci ((List.Nodup.getElem_inj_iff hnd).mp heq))
    rcases hwi with h1 | h2 | h3 <;> rcases hwj with k1 | k2 | k3
    · exact hdisj.1 (Fin.ext (by omega))
    · exact hdisj.2.1 (Fin.ext (by omega))
    · omega
    · exact hdisj.2.2.1 (Fin.ext (by omega))
    · exact hdisj.2.2.2 (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · exact hci (by omega)
  · simp only [hi1, ↓reduceDIte] at hwi
    simp only [hj1, ↓reduceDIte] at hwj
    have hil : i.1 < L.length := by omega
    have hjl : j.1 - m / 2 < L.length := by omega
    have hlt1 : (L[i.1]'hil).1.1 < m := (L[i.1]'hil).1.2
    have hlt2 : (L[i.1]'hil).2.1 < m := (L[i.1]'hil).2.2
    rcases hwi with h1 | h2 | h3 <;> rcases hwj with k1 | k2 | k3 <;> omega
  · simp only [hi1, ↓reduceDIte] at hwi
    simp only [hj1, ↓reduceDIte] at hwj
    have hil : i.1 - m / 2 < L.length := by omega
    have hjl : j.1 < L.length := by omega
    have hlt1 : (L[j.1]'hjl).1.1 < m := (L[j.1]'hjl).1.2
    have hlt2 : (L[j.1]'hjl).2.1 < m := (L[j.1]'hjl).2.2
    rcases hwi with h1 | h2 | h3 <;> rcases hwj with k1 | k2 | k3 <;> omega
  · simp only [hi1, ↓reduceDIte] at hwi
    simp only [hj1, ↓reduceDIte] at hwj
    have hil : i.1 - m / 2 < L.length := by omega
    have hjl : j.1 - m / 2 < L.length := by omega
    have hdisj := layerPairs_vertex_disjoint c
      (Finset.mem_toList.mp (List.getElem_mem hil))
      (Finset.mem_toList.mp (List.getElem_mem hjl))
      (fun heq ↦ hci (by have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega))
    rcases hwi with h1 | h2 | h3 <;> rcases hwj with k1 | k2 | k3
    · exact hdisj.1 (Fin.ext (by omega))
    · exact hdisj.2.1 (Fin.ext (by omega))
    · omega
    · exact hdisj.2.2.1 (Fin.ext (by omega))
    · exact hdisj.2.2.2 (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · exact hci (by omega)

/-- Single post-selected ancilla-reused layer step for the 2D zero-covariance Gaussian
(using `m / 2 + m / 2` reused ancillas). -/
noncomputable def twoDimUncorrReusedLayerStep (m : ℕ) (α : ℝ) (c : Fin (numPairLayers m))
    (φ : Qubits (m + m)) : Qubits (m + m) :=
  WithLp.toLp 2 fun z ↦
    ((twoDimUncorrReusedLayerCircuit m α c).eval
      (padAncillaZero (m / 2 + m / 2) φ)).ofLp
      (Fin.append (fun _ : Fin (m / 2 + m / 2) ↦ false) z)

private theorem if_and_eq_pow (α : ℝ) (e : ℕ) (b₁ b₂ : Bool) :
    (if b₁ = true ∧ b₂ = true then ((α ^ (2 ^ e) : ℝ) : ℂ) else 1) =
      ((α ^ (2 ^ e * (bitNat b₁ * bitNat b₂)) : ℝ) : ℂ) := by
  cases b₁ <;> cases b₂ <;> simp [bitNat_true, bitNat_false]

/-- Exact diagonal action of `twoDimUncorrReusedLayerStep m α c`. -/
theorem twoDimUncorrReusedLayerStep_apply (m : ℕ) {α : ℝ} (hα : |α| ≤ 1)
    (c : Fin (numPairLayers m)) (φ : Qubits (m + m)) (z : Fin (m + m) → Bool) :
    (twoDimUncorrReusedLayerStep m α c φ).ofLp z =
      ((α ^ ((∑ p ∈ layerPairs m c,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
          (bitNat (z (Fin.castAdd m p.1)) * bitNat (z (Fin.castAdd m p.2)))) +
        (∑ p ∈ layerPairs m c,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
          (bitNat (z (Fin.natAdd m p.1)) * bitNat (z (Fin.natAdd m p.2))))) : ℝ) : ℂ) *
        φ.ofLp z := by
  let A := m / 2 + m / 2
  dsimp only [twoDimUncorrReusedLayerStep, twoDimUncorrReusedLayerCircuit]
  have hnd : ((twoDimUncorrReusedLayerSpecs m α c).map BlockGateSpec.anc).Nodup := by
    have heq : (twoDimUncorrReusedLayerSpecs m α c).map BlockGateSpec.anc =
        ((List.finRange (m / 2)).map (Fin.castAdd (m / 2))) ++
          ((List.finRange (m / 2)).map (Fin.natAdd (m / 2))) := by
      simp [twoDimUncorrReusedLayerSpecs, List.map_append, List.map_map, Function.comp_def]
    rw [heq, List.nodup_append]
    refine ⟨(List.nodup_finRange _).map (Fin.castAdd_injective _ _),
      (List.nodup_finRange _).map (Fin.natAdd_injective _ _), ?_⟩
    intro u hu v hv heq'
    simp only [List.mem_map, List.mem_finRange, true_and] at hu hv
    rcases hu with ⟨i, rfl⟩; rcases hv with ⟨j, rfl⟩
    have := congrArg Fin.val heq'; dsimp at this; omega
  have hzero : ∀ s ∈ twoDimUncorrReusedLayerSpecs m α c, ∀ w : Fin (A + (m + m)) → Bool,
      w (Fin.castAdd (m + m) s.anc) = true → (padAncillaZero A φ).ofLp w = 0 := by
    intro s _ w hw
    have hnf : ¬∀ i : Fin A, w (Fin.castAdd (m + m) i) = false := by
      push Not; exact ⟨s.anc, by simp [hw]⟩
    rw [padAncillaZero_apply]
    simp only [eq_false hnf, ↓reduceIte]
  have hy_anc : ∀ s ∈ twoDimUncorrReusedLayerSpecs m α c,
      (Fin.append (fun _ : Fin A ↦ false) z) (Fin.castAdd (m + m) s.anc) = false :=
    fun s _ ↦ Fin.append_left _ _ s.anc
  rw [eval_blockCircuit_of_fresh_ancillas _ hnd _ hzero _ hy_anc]
  have hpad : (padAncillaZero A φ).ofLp (Fin.append (fun _ : Fin A ↦ false) z) = φ.ofLp z := by
    have hall : ∀ i : Fin A,
        (Fin.append (fun _ : Fin A ↦ false) z) (Fin.castAdd (m + m) i) = false :=
      fun i ↦ Fin.append_left _ _ i
    rw [padAncillaZero_apply]
    simp only [eq_true hall, ↓reduceIte]
    exact congrArg φ.ofLp (funext fun j ↦ Fin.append_right _ _ j)
  rw [hpad]
  congr 1
  dsimp only [twoDimUncorrReusedLayerSpecs]
  rw [List.map_append, List.prod_append]
  let L := (layerPairs m c).toList
  have hLlen : L.length = m / 2 := by rw [Finset.length_toList, card_layerPairs]
  have hidx_lt : ∀ idx : Fin (m / 2), idx.1 < (layerPairs m c).toList.length := fun idx ↦ by
    rw [Finset.length_toList, card_layerPairs]; exact idx.2
  have hbranch : ∀ (emb : Fin m → Fin (m + m)) (ancEmb : Fin (m / 2) → Fin A)
      (hne : ∀ idx : Fin (m / 2),
        emb ((layerPairs m c).toList[idx.1]'(hidx_lt idx)).1 ≠
          emb ((layerPairs m c).toList[idx.1]'(hidx_lt idx)).2),
      (((List.finRange (m / 2)).map fun (idx : Fin (m / 2)) ↦
          ({ arity := 2,
             ctrl := wire2 (emb ((layerPairs m c).toList[idx.1]'(hidx_lt idx)).1)
                           (emb ((layerPairs m c).toList[idx.1]'(hidx_lt idx)).2) (hne idx),
             gate := bGate α (((layerPairs m c).toList[idx.1]'(hidx_lt idx)).1.1 +
               ((layerPairs m c).toList[idx.1]'(hidx_lt idx)).2.1 + 1),
             anc := ancEmb idx } : BlockGateSpec (m / 2 + m / 2) (m + m))).map fun s ↦
          if ∀ i : Fin s.arity,
            (Fin.append (fun _ : Fin A ↦ false) z) (Fin.natAdd A (s.ctrl i)) = true then
            (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
          else 1).prod =
        ((α ^ (∑ p ∈ layerPairs m c,
          2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
            (bitNat (z (emb p.1)) * bitNat (z (emb p.2)))) : ℝ) : ℂ) := by
    intro emb ancEmb hne
    have hmap : (((List.finRange (m / 2)).map fun (idx : Fin (m / 2)) ↦
        ({ arity := 2,
           ctrl := wire2 (emb ((layerPairs m c).toList[idx.1]'(hidx_lt idx)).1)
                         (emb ((layerPairs m c).toList[idx.1]'(hidx_lt idx)).2) (hne idx),
           gate := bGate α (((layerPairs m c).toList[idx.1]'(hidx_lt idx)).1.1 +
             ((layerPairs m c).toList[idx.1]'(hidx_lt idx)).2.1 + 1),
           anc := ancEmb idx } : BlockGateSpec (m / 2 + m / 2) (m + m))).map fun s ↦
        if ∀ i : Fin s.arity,
          (Fin.append (fun _ : Fin A ↦ false) z) (Fin.natAdd A (s.ctrl i)) = true then
          (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
        else 1) =
        L.map (fun p ↦
          ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
            (bitNat (z (emb p.1)) * bitNat (z (emb p.2)))) : ℝ) : ℂ)) := by
      rw [List.map_map]
      refine List.ext_getElem (by simp [hLlen]) fun idx h1 h2 ↦ ?_
      have h2' : idx < L.length := by simpa using h2
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.val_cast]
      have hcond : (∀ i : Fin 2, (Fin.append (fun _ : Fin A ↦ false) z)
          (Fin.natAdd A (wire2 (emb (L[idx]'h2').1) (emb (L[idx]'h2').2)
            (hne ⟨idx, by omega⟩) i)) = true) ↔
          (z (emb (L[idx]'h2').1) = true ∧ z (emb (L[idx]'h2').2) = true) := by
        simp only [Fin.forall_fin_two, Fin.isValue, wire2_zero, wire2_one, Fin.append_right]
      rw [bGate_apply hα, if_congr hcond rfl rfl]
      exact if_and_eq_pow α _ _ _
    rw [hmap]
    have hsort : (L.map fun p ↦
        ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
          (bitNat (z (emb p.1)) * bitNat (z (emb p.2)))) : ℝ) : ℂ)).prod =
        ∏ p ∈ layerPairs m c,
          ((α ^ (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
            (bitNat (z (emb p.1)) * bitNat (z (emb p.2)))) : ℝ) : ℂ) := by
      dsimp only [L]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsort]
    norm_cast
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hbranch (Fin.castAdd m) (Fin.castAdd (m / 2)) (fun idx ↦ (Fin.castAdd_injective m m).ne
        (ne_of_lt (mem_strictPairs.mp (mem_layerPairs
          (Finset.mem_toList.mp (List.getElem_mem (hidx_lt idx))))))),
    hbranch (Fin.natAdd m) (Fin.natAdd (m / 2)) (fun idx ↦ (Fin.natAdd_injective m m).ne
        (ne_of_lt (mem_strictPairs.mp (mem_layerPairs
          (Finset.mem_toList.mp (List.getElem_mem (hidx_lt idx)))))))]
  norm_cast
  rw [← pow_add]

/-- Sequential execution of the merged ancilla-reused 2D zero-covariance protocol after `k`
layers in order `σ : Equiv.Perm (Fin (numPairLayers m))`. -/
noncomputable def twoDimUncorrReusedAfter (m : ℕ) (α : ℝ)
    (σ : Equiv.Perm (Fin (numPairLayers m))) : ℕ → Qubits (m + m)
  | 0 => twoDimMergedInit m α
  | k + 1 =>
    if hk : k < numPairLayers m then
      twoDimUncorrReusedLayerStep m α (σ ⟨k, hk⟩) (twoDimUncorrReusedAfter m α σ k)
    else twoDimUncorrReusedAfter m α σ k

/-- Final unnormalized state of the merged ancilla-reused 2D zero-covariance protocol
(Figure 12 Top). -/
noncomputable def twoDimUncorrReusedFinal (m : ℕ) (α : ℝ)
    (σ : Equiv.Perm (Fin (numPairLayers m))) : Qubits (m + m) :=
  twoDimUncorrReusedAfter m α σ (numPairLayers m)

/-- Subnormalization factor of the merged 2D zero-covariance Gaussian circuit. -/
noncomputable def twoDimUncorrMergedSubnorm (m : ℕ) (α : ℝ) : ℝ :=
  (∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹) * ‖twoDimUncorrelatedUnnorm m α‖

theorem twoDimUncorrReusedAfter_apply (m : ℕ) {α : ℝ} (hα : |α| ≤ 1)
    (σ : Equiv.Perm (Fin (numPairLayers m))) {k : ℕ} (hk : k ≤ numPairLayers m)
    (z : Fin (m + m) → Bool) :
    (twoDimUncorrReusedAfter m α σ k).ofLp z =
      ((α ^ ((∑ r ∈ (univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < k),
        ∑ p ∈ layerPairs m (σ r),
          2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
            (bitNat (z (Fin.castAdd m p.1)) * bitNat (z (Fin.castAdd m p.2)))) +
        (∑ r ∈ (univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < k),
        ∑ p ∈ layerPairs m (σ r),
          2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
            (bitNat (z (Fin.natAdd m p.1)) * bitNat (z (Fin.natAdd m p.2))))) : ℝ) : ℂ) *
        (twoDimMergedInit m α).ofLp z := by
  induction k with
  | zero =>
    simp [twoDimUncorrReusedAfter]
  | succ k ih =>
    have hk' : k < numPairLayers m := by omega
    rw [twoDimUncorrReusedAfter]
    simp only [hk', ↓reduceDIte]
    rw [twoDimUncorrReusedLayerStep_apply m hα, ih (Nat.le_of_lt hk')]
    have hsplit : (univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < k + 1) =
        insert ⟨k, hk'⟩
          ((univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < k)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotin : ⟨k, hk'⟩ ∉ (univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < k) := by
      simp
    rw [hsplit, Finset.sum_insert hnotin, Finset.sum_insert hnotin, ← mul_assoc]
    congr 1
    norm_cast
    rw [← pow_add]
    congr 1
    ring

/-- **Figure 12 Top (`main.tex:324-330`)**: for `|α| ≤ 1` and ANY layer permutation `σ`, the
merged ancilla-reused 2D zero-covariance protocol (using `2m` single-qubit `A_{2j}` gates and
`m / 2 + m / 2` reused ancillas across `numPairLayers m` parallel layers with zero cross-register
gates) prepares `(twoDimUncorrMergedSubnorm m α : ℂ) • twoDimUncorrelatedState m α`. -/
theorem twoDimUncorrReusedFinal_eq (m : ℕ) {α : ℝ} (hα : |α| ≤ 1)
    (σ : Equiv.Perm (Fin (numPairLayers m))) :
    twoDimUncorrReusedFinal m α σ =
      (twoDimUncorrMergedSubnorm m α : ℂ) • twoDimUncorrelatedState m α := by
  ext z
  rw [twoDimUncorrReusedFinal, twoDimUncorrReusedAfter_apply m hα σ le_rfl z,
    twoDimMergedInit_apply]
  have hfilt : (univ : Finset (Fin (numPairLayers m))).filter (fun r ↦ r.1 < numPairLayers m) =
      univ := by ext r; simp
  rw [hfilt]
  have hsum_part : ∀ f : Fin m × Fin m → ℕ,
      (∑ r : Fin (numPairLayers m), ∑ p ∈ layerPairs m (σ r), f p) =
        ∑ p ∈ strictPairs m, f p := by
    intro f
    rw [Fintype.sum_equiv σ _ (fun c ↦ ∑ p ∈ layerPairs m c, f p) (fun _ ↦ rfl)]
    rcases layerPairs_partition m with ⟨hpart, hdisj⟩
    rw [← Finset.sum_biUnion (fun a _ b _ h ↦ hdisj h), ← hpart]
  rw [hsum_part, hsum_part]
  set xBits : Fin m → Bool := fun j ↦ z (Fin.castAdd m j)
  set yBits : Fin m → Bool := fun j ↦ z (Fin.natAdd m j)
  have hexp :
      (∑ p ∈ strictPairs m,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (xBits p.1) * bitNat (xBits p.2))) +
      (∑ p ∈ strictPairs m,
        2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (yBits p.1) * bitNat (yBits p.2))) +
      (∑ j : Fin m, 4 ^ j.1 * bitNat (xBits j) +
        ∑ j : Fin m, 4 ^ j.1 * bitNat (yBits j)) =
      natOfBits xBits ^ 2 + natOfBits yBits ^ 2 := by
    rw [natOfBits_sq xBits, natOfBits_sq yBits]; ring
  have hnorm_pos : 0 < ‖twoDimUncorrelatedUnnorm m α‖ := by
    nlinarith [twoDimUncorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimUncorrelatedUnnorm m α)]
  have hcancel :
      (‖twoDimUncorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimUncorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hnorm_pos.ne'
  simp only [PiLp.smul_apply, smul_eq_mul, twoDimUncorrelatedState, twoDimUncorrMergedSubnorm,
    Complex.ofReal_mul]
  have happ : (twoDimUncorrelatedUnnorm m α).ofLp z =
      ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) := rfl
  rw [happ]
  have hpow_comb :
      ((α ^ ((∑ p ∈ strictPairs m,
          2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (xBits p.1) * bitNat (xBits p.2))) +
        (∑ p ∈ strictPairs m,
          2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) * (bitNat (yBits p.1) * bitNat (yBits p.2)))) : ℝ) : ℂ) *
      (((∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹ : ℝ) : ℂ) *
        ((α ^ (∑ j : Fin m, 4 ^ j.1 * bitNat (xBits j) +
          ∑ j : Fin m, 4 ^ j.1 * bitNat (yBits j)) : ℝ) : ℂ)) =
      ((∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹ : ℝ) : ℂ) *
        ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) := by
    norm_cast
    rw [mul_left_comm, ← pow_add, hexp]
  rw [hpow_comb]
  calc ((∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹ : ℝ) : ℂ) *
        ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ)
      = ((∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹ : ℝ) : ℂ) *
          ((‖twoDimUncorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimUncorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ)) *
          ((α ^ (natOfBits xBits ^ 2 + natOfBits yBits ^ 2) : ℝ) : ℂ) := by
        rw [hcancel, mul_one]
    _ = _ := by ring

private theorem inv_sqrt_two_pow_lt_prod_inv {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ < ∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹ := by
  have hsqrt : Real.sqrt (2 ^ (m + m) : ℝ) = (2 : ℝ) ^ m := by
    have hpow : (2 ^ (m + m) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
      rw [pow_add, ← pow_two]
    rw [hpow, Real.sqrt_sq (by positivity)]
  have hprod_lt : ∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1)) < (2 : ℝ) ^ m := by
    have hterm_lt : ∀ j : Fin m, 1 + α ^ (2 * 4 ^ j.1) < 2 := by
      intro j
      have hp : α ^ (2 * 4 ^ j.1) < 1 := pow_lt_one₀ hα0.le hα1 (by positivity)
      linarith
    have hle : ∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1)) < ∏ _j : Fin m, (2 : ℝ) :=
      Finset.prod_lt_prod_of_nonempty₀ (fun j _ ↦ by positivity) (fun j _ ↦ hterm_lt j)
        ⟨⟨0, hm⟩, mem_univ _⟩
    simpa using hle
  have hprod_pos : 0 < ∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1)) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have hinv_lt : ((2 : ℝ) ^ m)⁻¹ < (∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1)))⁻¹ :=
    inv_strictAnti₀ hprod_pos hprod_lt
  rw [← Finset.prod_inv_distrib] at hinv_lt
  simpa [hsqrt] using hinv_lt

/-- Merging `CB_{2j}` into `A_{2j}` strictly boosts the subnormalization of the 2D zero-covariance
Gaussian for every `m ≥ 1` and `0 < α < 1`. -/
theorem twoDimUncorrMergedSubnorm_gt_unmerged {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ * ‖twoDimUncorrelatedUnnorm m α‖ <
      twoDimUncorrMergedSubnorm m α := by
  have hnorm_pos : 0 < ‖twoDimUncorrelatedUnnorm m α‖ := by
    nlinarith [twoDimUncorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimUncorrelatedUnnorm m α)]
  exact mul_lt_mul_of_pos_right (inv_sqrt_two_pow_lt_prod_inv hm hα0 hα1) hnorm_pos

/-- Pairwise exponent in the correlated 2D Gaussian `x² + x y + y²` for any ordered pair
`p ∈ strictPairs (m + m)`: intra-`x` (`p.2 < m`), intra-`y` (`m ≤ p.1`), or cross-register
(`p.1 < m ≤ p.2`). -/
def twoDimCorrPairExp (m : ℕ) (p : Fin (m + m) × Fin (m + m)) : ℕ :=
  if p.2.1 < m then p.1.1 + p.2.1 + 1
  else if m ≤ p.1.1 then (p.1.1 - m) + (p.2.1 - m) + 1
  else p.1.1 + (p.2.1 - m)

/-- Partition identity equating the `strictPairs (m + m)` sum with `twoDimCorrPairExp` plus the
single-qubit `4^j` terms to `x² + x y + y²` (`main.tex:328`). -/
theorem sum_strictPairs_twoDimCorrPairExp (m : ℕ) (z : Fin (m + m) → Bool) :
    (∑ p ∈ strictPairs (m + m),
        2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2))) +
      (∑ j : Fin m, 4 ^ j.1 * bitNat (z (Fin.castAdd m j)) +
        ∑ j : Fin m, 4 ^ j.1 * bitNat (z (Fin.natAdd m j))) =
      natOfBits (fun j : Fin m ↦ z (Fin.castAdd m j)) ^ 2 +
        natOfBits (fun j : Fin m ↦ z (Fin.castAdd m j)) *
          natOfBits (fun j : Fin m ↦ z (Fin.natAdd m j)) +
        natOfBits (fun j : Fin m ↦ z (Fin.natAdd m j)) ^ 2 := by
  let Sx : Finset (Fin (m + m) × Fin (m + m)) :=
    (strictPairs (m + m)).filter fun p ↦ p.2.1 < m
  let Sy : Finset (Fin (m + m) × Fin (m + m)) :=
    (strictPairs (m + m)).filter fun p ↦ m ≤ p.1.1
  let Sxy : Finset (Fin (m + m) × Fin (m + m)) :=
    (strictPairs (m + m)).filter fun p ↦ p.1.1 < m ∧ m ≤ p.2.1
  have hpart : strictPairs (m + m) = Sx ∪ Sy ∪ Sxy := by
    ext p
    simp only [Sx, Sy, Sxy, Finset.mem_union, Finset.mem_filter, mem_strictPairs]
    constructor
    · intro hp
      have hlt : p.1.1 < p.2.1 := hp
      by_cases h2 : p.2.1 < m
      · exact Or.inl (Or.inl ⟨hp, h2⟩)
      · by_cases h1 : m ≤ p.1.1
        · exact Or.inl (Or.inr ⟨hp, h1⟩)
        · exact Or.inr ⟨hp, by omega, by omega⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint Sx Sy := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Sx, Sy, Finset.mem_filter, mem_strictPairs] at hp1 hp2
    have : p.1.1 < p.2.1 := hp1.1
    omega
  have hd2 : Disjoint (Sx ∪ Sy) Sxy := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Sx, Sy, Sxy, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp1 with ⟨_, h2⟩ | ⟨_, h1⟩ <;> omega
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hSx : ∑ p ∈ Sx, 2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2)) =
      ∑ p ∈ strictPairs m, 2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
        (bitNat (z (Fin.castAdd m p.1)) * bitNat (z (Fin.castAdd m p.2))) := by
    refine Finset.sum_bij (fun p _ ↦ (⟨p.1.1, by
        simp only [Sx, Finset.mem_filter, mem_strictPairs] at *; omega⟩,
      ⟨p.2.1, by simp only [Sx, Finset.mem_filter] at *; omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sx, Finset.mem_filter, mem_strictPairs] at hp ⊢
      exact hp.1
    · intro p₁ hp₁ p₂ hp₂ heq
      ext <;> simp only [Prod.mk.injEq, Fin.ext_iff] at heq <;> [exact heq.1; exact heq.2]
    · intro q hq
      refine ⟨(Fin.castAdd m q.1, Fin.castAdd m q.2), ?_, by ext <;> rfl⟩
      simp only [Sx, Finset.mem_filter, mem_strictPairs, Fin.val_castAdd]
      exact ⟨mem_strictPairs.mp hq, q.2.2⟩
    · intro p hp
      simp only [Sx, Finset.mem_filter] at hp
      simp [twoDimCorrPairExp, hp.2]
  have hSy : ∑ p ∈ Sy, 2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2)) =
      ∑ p ∈ strictPairs m, 2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) *
        (bitNat (z (Fin.natAdd m p.1)) * bitNat (z (Fin.natAdd m p.2))) := by
    refine Finset.sum_bij (fun p _ ↦ (⟨p.1.1 - m, by omega⟩, ⟨p.2.1 - m, by omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sy, Finset.mem_filter, mem_strictPairs] at hp ⊢
      change p.1.1 - m < p.2.1 - m
      have h12 : p.1.1 < p.2.1 := hp.1
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Sy, Finset.mem_filter, mem_strictPairs] at hp₁ hp₂
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq
      have h12_1 : p₁.1.1 < p₁.2.1 := hp₁.1
      have h12_2 : p₂.1.1 < p₂.2.1 := hp₂.1
      refine Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      refine ⟨(Fin.natAdd m q.1, Fin.natAdd m q.2), ?_, by ext <;> simp⟩
      simp only [Sy, Finset.mem_filter, mem_strictPairs, Fin.val_natAdd]
      have hq' := mem_strictPairs.mp hq
      exact ⟨by change m + q.1.1 < m + q.2.1; omega, Nat.le_add_right m q.1.1⟩
    · intro p hp
      simp only [Sy, Finset.mem_filter, mem_strictPairs] at hp
      have h12 : p.1.1 < p.2.1 := hp.1
      have hn : ¬p.2.1 < m := by omega
      have h1 : Fin.natAdd m ⟨p.1.1 - m, by omega⟩ = p.1 :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      have h2 : Fin.natAdd m ⟨p.2.1 - m, by omega⟩ = p.2 :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      rw [h1, h2]
      simp only [twoDimCorrPairExp, eq_false hn, ↓reduceIte, eq_true hp.2]
  have hSxy : ∑ p ∈ Sxy, 2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2)) =
      ∑ j : Fin m, ∑ k : Fin m, 2 ^ ((j : ℕ) + (k : ℕ)) *
        (bitNat (z (Fin.castAdd m j)) * bitNat (z (Fin.natAdd m k))) := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun p hp ↦
        (⟨p.1.1, by simp only [Sxy, Finset.mem_filter] at hp; exact hp.2.1⟩,
         ⟨p.2.1 - m, by omega⟩)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Sxy, Finset.mem_filter] at hp₁ hp₂
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq
      refine Prod.ext (Fin.ext heq.1) (Fin.ext (by omega))
    · intro q _
      refine ⟨(Fin.castAdd m q.1, Fin.natAdd m q.2), ?_, by ext <;> simp⟩
      simp only [Sxy, Finset.mem_filter, mem_strictPairs, Fin.val_castAdd, Fin.val_natAdd]
      refine ⟨?_, q.1.2, Nat.le_add_right m q.2.1⟩
      change q.1.1 < m + q.2.1; omega
    · intro p hp
      simp only [Sxy, Finset.mem_filter] at hp
      have hn2 : ¬p.2.1 < m := by omega
      have hn1 : ¬m ≤ p.1.1 := by omega
      have h1 : Fin.castAdd m ⟨p.1.1, hp.2.1⟩ = p.1 :=
        Fin.ext (by simp only [Fin.val_castAdd])
      have h2 : Fin.natAdd m ⟨p.2.1 - m, by omega⟩ = p.2 :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      rw [h1, h2]
      simp only [twoDimCorrPairExp, eq_false hn2, eq_false hn1, ↓reduceIte]
  rw [hSx, hSy, hSxy, natOfBits_twoDim_correlated]
  ring

/-- Merged ancilla-reused parallel layer specs for the 2D correlated Gaussian (Figure 12 Bottom,
`main.tex:328`): partitions ALL `(2m)(2m-1)/2 = m(m-1)/2 + m(m-1)/2 + m²` intra- and
cross-register doubly-controlled `B`-gates across `numPairLayers (m + m)` layers using only
`(m + m) / 2 = m` reused ancillas. -/
noncomputable def twoDimCorrReusedLayerSpecs (m : ℕ) (α : ℝ)
    (c : Fin (numPairLayers (m + m))) : List (BlockGateSpec ((m + m) / 2) (m + m)) :=
  let L := (layerPairs (m + m) c).toList
  (List.finRange ((m + m) / 2)).map fun (idx : Fin ((m + m) / 2)) ↦
    have hidx : idx.1 < L.length := by rw [Finset.length_toList, card_layerPairs]; exact idx.2
    let p := L[idx.1]'hidx
    have hp_mem : p ∈ layerPairs (m + m) c := Finset.mem_toList.mp (List.getElem_mem hidx)
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_strictPairs.mp (mem_layerPairs hp_mem))
    ⟨2, wire2 p.1 p.2 hne, bGate α (twoDimCorrPairExp m p), idx⟩

/-- Parallel circuit for layer `c` of the merged ancilla-reused 2D correlated protocol. -/
noncomputable def twoDimCorrReusedLayerCircuit (m : ℕ) (α : ℝ)
    (c : Fin (numPairLayers (m + m))) : Circuit ((m + m) / 2 + (m + m)) :=
  blockCircuit (twoDimCorrReusedLayerSpecs m α c)

/-- All `m` gates within layer `c` of `twoDimCorrReusedLayerCircuit m α c` act on pairwise
disjoint wire sets (both data controls and reused ancilla targets), enabling depth-1 parallel
execution (`main.tex:268, 328`). -/
theorem twoDimCorrReusedLayerCircuit_disjoint_wires (m : ℕ) (α : ℝ)
    (c : Fin (numPairLayers (m + m)))
    {i j : Fin (twoDimCorrReusedLayerCircuit m α c).length} (hij : i ≠ j)
    (a : Fin ((twoDimCorrReusedLayerCircuit m α c)[i]).arity)
    (b : Fin ((twoDimCorrReusedLayerCircuit m α c)[j]).arity) :
    ((twoDimCorrReusedLayerCircuit m α c)[i]).wires a ≠
      ((twoDimCorrReusedLayerCircuit m α c)[j]).wires b := by
  let L := (layerPairs (m + m) c).toList
  have hLlen : L.length = (m + m) / 2 := by rw [Finset.length_toList, card_layerPairs]
  have hlen : (twoDimCorrReusedLayerCircuit m α c).length = (m + m) / 2 := by
    simp [twoDimCorrReusedLayerCircuit, blockCircuit_length, twoDimCorrReusedLayerSpecs]
  have hi : i.1 < L.length := by omega
  have hj : j.1 < L.length := by omega
  have hp_mem : L[i.1]'hi ∈ layerPairs (m + m) c := Finset.mem_toList.mp (List.getElem_mem hi)
  have hq_mem : L[j.1]'hj ∈ layerPairs (m + m) c := Finset.mem_toList.mp (List.getElem_mem hj)
  have hnd : L.Nodup := Finset.nodup_toList _
  have hdisj := layerPairs_vertex_disjoint c hp_mem hq_mem
    (fun heq ↦ hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)))
  intro hwire
  have hci : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  set w : Fin ((m + m) / 2 + (m + m)) := ((twoDimCorrReusedLayerCircuit m α c)[i]).wires a
  have hmem_wire : ∀ (k : Fin (twoDimCorrReusedLayerCircuit m α c).length)
      (hk : k.1 < L.length) (t : Fin ((twoDimCorrReusedLayerCircuit m α c)[k]).arity),
      ((twoDimCorrReusedLayerCircuit m α c)[k]).wires t = w →
      w.1 = (m + m) / 2 + (L[k.1]'hk).1.1 ∨
        w.1 = (m + m) / 2 + (L[k.1]'hk).2.1 ∨ w.1 = k.1 := by
    intro k hk t ht
    have hk_spec : k.1 < (twoDimCorrReusedLayerSpecs m α c).length := by
      simp [twoDimCorrReusedLayerSpecs]; omega
    have hne_k : (L[k.1]'hk).1 ≠ (L[k.1]'hk).2 :=
      ne_of_lt (mem_strictPairs.mp
        (mem_layerPairs (Finset.mem_toList.mp (List.getElem_mem hk))))
    let sk : BlockGateSpec ((m + m) / 2) (m + m) :=
      ⟨2, wire2 (L[k.1]'hk).1 (L[k.1]'hk).2 hne_k,
        bGate α (twoDimCorrPairExp m (L[k.1]'hk)), ⟨k.1, by omega⟩⟩
    have hsk_eq : (twoDimCorrReusedLayerSpecs m α c)[k.1]'hk_spec = sk := by
      simp only [twoDimCorrReusedLayerSpecs, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
        sk, L]
    have hgk : (twoDimCorrReusedLayerCircuit m α c)[k] = sk.toPlacedGate := by
      change (blockCircuit (twoDimCorrReusedLayerSpecs m α c))[k.1]'k.2 = _
      rw [blockCircuit_getElem (twoDimCorrReusedLayerSpecs m α c) k.1 k.2, hsk_eq]
    have hex : ∃ u : Fin sk.toPlacedGate.arity, sk.toPlacedGate.wires u = w := by
      have hsub : ∀ {g₁ g₂ : PlacedGate ((m + m) / 2 + (m + m))} (hg : g₁ = g₂)
          (u : Fin g₁.arity), g₁.wires u = w → ∃ v : Fin g₂.arity, g₂.wires v = w := by
        rintro g₁ _ rfl u hu; exact ⟨u, hu⟩
      exact hsub hgk t ht
    rw [BlockGateSpec.exists_toPlacedGate_wire_iff] at hex
    rcases hex with ⟨u, hu⟩ | hanc
    · dsimp only [sk] at u hu
      fin_cases u
      · change Fin.natAdd ((m + m) / 2) (wire2 _ _ _ 0) = w at hu
        rw [wire2_zero] at hu; left; exact (congrArg Fin.val hu).symm
      · change Fin.natAdd ((m + m) / 2) (wire2 _ _ _ 1) = w at hu
        rw [wire2_one] at hu; right; left; exact (congrArg Fin.val hu).symm
    · right; right; exact (congrArg Fin.val hanc).symm
  have hwi := hmem_wire i hi a rfl
  have hwj := hmem_wire j hj b hwire.symm
  rcases hwi with hi1 | hi2 | hi3 <;> rcases hwj with hj1 | hj2 | hj3
  · exact hdisj.1 (Fin.ext (by omega))
  · exact hdisj.2.1 (Fin.ext (by omega))
  · omega
  · exact hdisj.2.2.1 (Fin.ext (by omega))
  · exact hdisj.2.2.2 (Fin.ext (by omega))
  · omega
  · omega
  · omega
  · exact hci (by omega)

/-- Single post-selected ancilla-reused layer step for the 2D correlated Gaussian
(using `(m + m) / 2 = m` reused ancillas). -/
noncomputable def twoDimCorrReusedLayerStep (m : ℕ) (α : ℝ)
    (c : Fin (numPairLayers (m + m))) (φ : Qubits (m + m)) : Qubits (m + m) :=
  WithLp.toLp 2 fun z ↦
    ((twoDimCorrReusedLayerCircuit m α c).eval
      (padAncillaZero ((m + m) / 2) φ)).ofLp
      (Fin.append (fun _ : Fin ((m + m) / 2) ↦ false) z)

theorem twoDimCorrReusedLayerStep_apply (m : ℕ) {α : ℝ} (hα : |α| ≤ 1)
    (c : Fin (numPairLayers (m + m))) (φ : Qubits (m + m)) (z : Fin (m + m) → Bool) :
    (twoDimCorrReusedLayerStep m α c φ).ofLp z =
      ((α ^ (∑ p ∈ layerPairs (m + m) c,
        2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2))) : ℝ) : ℂ) * φ.ofLp z := by
  let A := (m + m) / 2
  dsimp only [twoDimCorrReusedLayerStep, twoDimCorrReusedLayerCircuit]
  have hnd : ((twoDimCorrReusedLayerSpecs m α c).map BlockGateSpec.anc).Nodup := by
    have heq : (twoDimCorrReusedLayerSpecs m α c).map BlockGateSpec.anc = List.finRange A := by
      simp [twoDimCorrReusedLayerSpecs, List.map_map, Function.comp_def, A]
    rw [heq]; exact List.nodup_finRange _
  have hzero : ∀ s ∈ twoDimCorrReusedLayerSpecs m α c, ∀ w : Fin (A + (m + m)) → Bool,
      w (Fin.castAdd (m + m) s.anc) = true → (padAncillaZero A φ).ofLp w = 0 := by
    intro s _ w hw
    have hnf : ¬∀ i : Fin A, w (Fin.castAdd (m + m) i) = false := by
      push Not; exact ⟨s.anc, by simp [hw]⟩
    rw [padAncillaZero_apply]
    simp only [eq_false hnf, ↓reduceIte]
  have hy_anc : ∀ s ∈ twoDimCorrReusedLayerSpecs m α c,
      (Fin.append (fun _ : Fin A ↦ false) z) (Fin.castAdd (m + m) s.anc) = false :=
    fun s _ ↦ Fin.append_left _ _ s.anc
  rw [eval_blockCircuit_of_fresh_ancillas _ hnd _ hzero _ hy_anc]
  have hpad : (padAncillaZero A φ).ofLp (Fin.append (fun _ : Fin A ↦ false) z) = φ.ofLp z := by
    have hall : ∀ i : Fin A,
        (Fin.append (fun _ : Fin A ↦ false) z) (Fin.castAdd (m + m) i) = false :=
      fun i ↦ Fin.append_left _ _ i
    rw [padAncillaZero_apply]
    simp only [eq_true hall, ↓reduceIte]
    exact congrArg φ.ofLp (funext fun j ↦ Fin.append_right _ _ j)
  rw [hpad]
  congr 1
  let L := (layerPairs (m + m) c).toList
  have hLlen : L.length = A := by rw [Finset.length_toList, card_layerPairs]
  have hmap : ((twoDimCorrReusedLayerSpecs m α c).map fun s ↦
      if ∀ i : Fin s.arity,
        (Fin.append (fun _ : Fin A ↦ false) z) (Fin.natAdd A (s.ctrl i)) = true then
        (s.gate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)
      else 1) =
      L.map (fun p ↦
        ((α ^ (2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2))) : ℝ) : ℂ)) := by
    rw [twoDimCorrReusedLayerSpecs, List.map_map]
    refine List.ext_getElem (by simp [hLlen, A]) fun idx h1 h2 ↦ ?_
    have h2' : idx < L.length := by simpa using h2
    have hne_idx : (L[idx]'h2').1 ≠ (L[idx]'h2').2 :=
      ne_of_lt (mem_strictPairs.mp
        (mem_layerPairs (Finset.mem_toList.mp (List.getElem_mem h2'))))
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.val_cast]
    have hcond : (∀ i : Fin 2, (Fin.append (fun _ : Fin A ↦ false) z)
        (Fin.natAdd A (wire2 (L[idx]'h2').1 (L[idx]'h2').2 hne_idx i)) = true) ↔
        (z (L[idx]'h2').1 = true ∧ z (L[idx]'h2').2 = true) := by
      simp only [Fin.forall_fin_two, Fin.isValue, wire2_zero, wire2_one, Fin.append_right]
    rw [bGate_apply hα, if_congr hcond rfl rfl]
    exact if_and_eq_pow α _ _ _
  rw [hmap]
  have hsort : (L.map fun p ↦
      ((α ^ (2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2))) : ℝ) : ℂ)).prod =
      ∏ p ∈ layerPairs (m + m) c,
        ((α ^ (2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2))) : ℝ) : ℂ) := by
    dsimp only [L]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsort]
  norm_cast
  rw [Finset.prod_pow_eq_pow_sum]

/-- Sequential execution of the merged ancilla-reused 2D correlated protocol after `k` layers
in permutation order `σ : Equiv.Perm (Fin (numPairLayers (m + m)))`. -/
noncomputable def twoDimCorrReusedAfter (m : ℕ) (α : ℝ)
    (σ : Equiv.Perm (Fin (numPairLayers (m + m)))) : ℕ → Qubits (m + m)
  | 0 => twoDimMergedInit m α
  | k + 1 =>
    if hk : k < numPairLayers (m + m) then
      twoDimCorrReusedLayerStep m α (σ ⟨k, hk⟩) (twoDimCorrReusedAfter m α σ k)
    else twoDimCorrReusedAfter m α σ k

/-- Final unnormalized state of the merged ancilla-reused 2D correlated protocol
(Figure 12 Bottom). -/
noncomputable def twoDimCorrReusedFinal (m : ℕ) (α : ℝ)
    (σ : Equiv.Perm (Fin (numPairLayers (m + m)))) : Qubits (m + m) :=
  twoDimCorrReusedAfter m α σ (numPairLayers (m + m))

/-- Subnormalization factor of the merged 2D correlated Gaussian circuit. -/
noncomputable def twoDimCorrMergedSubnorm (m : ℕ) (α : ℝ) : ℝ :=
  (∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹) * ‖twoDimCorrelatedUnnorm m α‖

theorem twoDimCorrReusedAfter_apply (m : ℕ) {α : ℝ} (hα : |α| ≤ 1)
    (σ : Equiv.Perm (Fin (numPairLayers (m + m)))) {k : ℕ} (hk : k ≤ numPairLayers (m + m))
    (z : Fin (m + m) → Bool) :
    (twoDimCorrReusedAfter m α σ k).ofLp z =
      ((α ^ (∑ r ∈ (univ : Finset (Fin (numPairLayers (m + m)))).filter (fun r ↦ r.1 < k),
        ∑ p ∈ layerPairs (m + m) (σ r),
          2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2))) : ℝ) : ℂ) *
        (twoDimMergedInit m α).ofLp z := by
  induction k with
  | zero =>
    simp [twoDimCorrReusedAfter]
  | succ k ih =>
    have hk' : k < numPairLayers (m + m) := by omega
    rw [twoDimCorrReusedAfter]
    simp only [hk', ↓reduceDIte]
    rw [twoDimCorrReusedLayerStep_apply m hα, ih (Nat.le_of_lt hk')]
    have hsplit : (univ : Finset (Fin (numPairLayers (m + m)))).filter (fun r ↦ r.1 < k + 1) =
        insert ⟨k, hk'⟩
          ((univ : Finset (Fin (numPairLayers (m + m)))).filter (fun r ↦ r.1 < k)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotin :
        ⟨k, hk'⟩ ∉ (univ : Finset (Fin (numPairLayers (m + m)))).filter (fun r ↦ r.1 < k) := by
      simp
    rw [hsplit, Finset.sum_insert hnotin, ← mul_assoc]
    congr 1
    norm_cast
    rw [← pow_add]

/-- **Figure 12 Bottom (`main.tex:324-330`)**: for `|α| ≤ 1` and ANY layer permutation `σ`, the
merged ancilla-reused 2D correlated protocol (using `2m` single-qubit `A_{2j}` gates and
`(m + m) / 2 = m` reused ancillas across `numPairLayers (m + m)` parallel layers) prepares
`(twoDimCorrMergedSubnorm m α : ℂ) • twoDimCorrelatedState m α`. -/
theorem twoDimCorrReusedFinal_eq (m : ℕ) {α : ℝ} (hα : |α| ≤ 1)
    (σ : Equiv.Perm (Fin (numPairLayers (m + m)))) :
    twoDimCorrReusedFinal m α σ =
      (twoDimCorrMergedSubnorm m α : ℂ) • twoDimCorrelatedState m α := by
  ext z
  rw [twoDimCorrReusedFinal, twoDimCorrReusedAfter_apply m hα σ le_rfl z,
    twoDimMergedInit_apply]
  have hfilt :
      (univ : Finset (Fin (numPairLayers (m + m)))).filter (fun r ↦ r.1 < numPairLayers (m + m)) =
        univ := by ext r; simp
  rw [hfilt]
  have hsum_layers :
      (∑ r : Fin (numPairLayers (m + m)), ∑ p ∈ layerPairs (m + m) (σ r),
        2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2))) =
      ∑ p ∈ strictPairs (m + m),
        2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2)) := by
    rw [Fintype.sum_equiv σ _
      (fun c ↦ ∑ p ∈ layerPairs (m + m) c,
        2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2))) (fun _ ↦ rfl)]
    rcases layerPairs_partition (m + m) with ⟨hpart, hdisj⟩
    rw [← Finset.sum_biUnion (fun a _ b _ h ↦ hdisj h), ← hpart]
  rw [hsum_layers]
  set xBits : Fin m → Bool := fun j ↦ z (Fin.castAdd m j)
  set yBits : Fin m → Bool := fun j ↦ z (Fin.natAdd m j)
  have hnorm_pos : 0 < ‖twoDimCorrelatedUnnorm m α‖ := by
    nlinarith [twoDimCorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimCorrelatedUnnorm m α)]
  have hcancel :
      (‖twoDimCorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimCorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hnorm_pos.ne'
  simp only [PiLp.smul_apply, smul_eq_mul, twoDimCorrelatedState, twoDimCorrMergedSubnorm,
    Complex.ofReal_mul]
  have happ : (twoDimCorrelatedUnnorm m α).ofLp z =
      ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
        ℝ) : ℂ) := rfl
  rw [happ]
  have hpow_comb :
      ((α ^ (∑ p ∈ strictPairs (m + m),
          2 ^ twoDimCorrPairExp m p * (bitNat (z p.1) * bitNat (z p.2))) : ℝ) : ℂ) *
      (((∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹ : ℝ) : ℂ) *
        ((α ^ (∑ j : Fin m, 4 ^ j.1 * bitNat (xBits j) +
          ∑ j : Fin m, 4 ^ j.1 * bitNat (yBits j)) : ℝ) : ℂ)) =
      ((∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹ : ℝ) : ℂ) *
        ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
          ℝ) : ℂ) := by
    norm_cast
    rw [mul_left_comm, ← pow_add, sum_strictPairs_twoDimCorrPairExp m z]
  rw [hpow_comb]
  calc ((∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹ : ℝ) : ℂ) *
        ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
          ℝ) : ℂ)
      = ((∏ j : Fin m, (1 + α ^ (2 * 4 ^ j.1))⁻¹ : ℝ) : ℂ) *
          ((‖twoDimCorrelatedUnnorm m α‖ : ℂ) * ((‖twoDimCorrelatedUnnorm m α‖⁻¹ : ℝ) : ℂ)) *
          ((α ^ (natOfBits xBits ^ 2 + natOfBits xBits * natOfBits yBits + natOfBits yBits ^ 2) :
            ℝ) : ℂ) := by
        rw [hcancel, mul_one]
    _ = _ := by ring

/-- Merging `CB_{2j}` into `A_{2j}` strictly boosts the subnormalization of the 2D correlated
Gaussian for every `m ≥ 1` and `0 < α < 1`. -/
theorem twoDimCorrMergedSubnorm_gt_unmerged {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (Real.sqrt (2 ^ (m + m) : ℝ))⁻¹ * ‖twoDimCorrelatedUnnorm m α‖ <
      twoDimCorrMergedSubnorm m α := by
  have hnorm_pos : 0 < ‖twoDimCorrelatedUnnorm m α‖ := by
    nlinarith [twoDimCorrelatedUnnorm_norm_sq_pos m α, norm_nonneg (twoDimCorrelatedUnnorm m α)]
  exact mul_lt_mul_of_pos_right (inv_sqrt_two_pow_lt_prod_inv hm hα0 hα1) hnorm_pos

/-- Counterexample to the negative exponent sign printed in the Figure 12 caption (`main.tex:328`):
for `α = 1/2 ∈ (0, 1)`, the literal expression `α^{-(x² + y²)}` grows with `(x, y)` (taking value
`2 > 1` at `(1, 0)` vs `1` at `(0, 0)`), whereas the decaying Gaussian `α^{x² + y²}` has
amplitude `1/2 < 1` at `(1, 0)`. -/
theorem twoDimGaussian_neg_exponent_false :
    let α : ℝ := 1 / 2
    (0 < α ∧ α < 1) ∧
      α ^ (-(1 ^ 2 + 0 ^ 2 : ℤ)) = 2 ∧
      (1 : ℝ) < α ^ (-(1 ^ 2 + 0 ^ 2 : ℤ)) ∧
      ((twoDimUncorrelatedUnnorm 3 α).ofLp (fun i : Fin 6 ↦ decide (i.1 = 0))) =
        ((1 / 2 : ℝ) : ℂ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [twoDimUncorrelatedUnnorm]
  have hx : natOfBits (fun j : Fin 3 ↦ decide ((Fin.castAdd 3 j).1 = 0)) = 1 := by
    rw [natOfBits_eq_sum, Fin.sum_univ_three]
    simp only [Fin.val_castAdd, Fin.isValue]
    norm_num [bitNat_true, bitNat_false]
  have hy : natOfBits (fun j : Fin 3 ↦ decide ((Fin.natAdd 3 j).1 = 0)) = 0 := by
    rw [natOfBits_eq_sum, Fin.sum_univ_three]
    simp only [Fin.val_natAdd, Fin.isValue]
    norm_num [bitNat_false]
  rw [hx, hy]
  norm_num

/-- Non-degenerate 6-qubit Figure 12 witness (`m = 3`, `x, y ∈ {0..7}`, `α = 1/2`):
verifies both the merged ancilla-reused uncorrelated protocol (`2` reused ancillas across `3`
layers) and the merged ancilla-reused correlated protocol (`3` reused ancillas across `5` layers
of `3` vertex-disjoint gates), together with strict subnormalization boosts over the unmerged
circuits. -/
theorem witness_fig12_six_qubit_2d_gaussian :
    numPairLayers 3 = 3 ∧
      numPairLayers (3 + 3) = 5 ∧
      (3 + 3) / 2 = 3 ∧
      twoDimUncorrReusedFinal 3 (1 / 2 : ℝ) 1 =
        (twoDimUncorrMergedSubnorm 3 (1 / 2 : ℝ) : ℂ) • twoDimUncorrelatedState 3 (1 / 2 : ℝ) ∧
      (Real.sqrt (2 ^ (3 + 3) : ℝ))⁻¹ * ‖twoDimUncorrelatedUnnorm 3 (1 / 2 : ℝ)‖ <
        twoDimUncorrMergedSubnorm 3 (1 / 2 : ℝ) ∧
      twoDimCorrReusedFinal 3 (1 / 2 : ℝ) 1 =
        (twoDimCorrMergedSubnorm 3 (1 / 2 : ℝ) : ℂ) • twoDimCorrelatedState 3 (1 / 2 : ℝ) ∧
      (Real.sqrt (2 ^ (3 + 3) : ℝ))⁻¹ * ‖twoDimCorrelatedUnnorm 3 (1 / 2 : ℝ)‖ <
        twoDimCorrMergedSubnorm 3 (1 / 2 : ℝ) :=
  ⟨by decide, by decide, by decide,
   twoDimUncorrReusedFinal_eq 3 (by norm_num) 1,
   twoDimUncorrMergedSubnorm_gt_unmerged (by decide) (by norm_num) (by norm_num),
   twoDimCorrReusedFinal_eq 3 (by norm_num) 1,
   twoDimCorrMergedSubnorm_gt_unmerged (by decide) (by norm_num) (by norm_num)⟩

attribute [nolint defsWithUnderscore] twoDimUncorrelatedUnnorm twoDimUncorrelatedState
  twoDimUncorrelatedSpecs twoDimUncorrelatedCircuit twoDimCorrelatedUnnorm twoDimCorrelatedState
  twoDimCorrAncillas twoDimCorrelatedSpecs twoDimCorrelatedCircuit twoDimMergedInitCircuit
  twoDimMergedInit twoDimUncorrReusedLayerSpecs twoDimUncorrReusedLayerCircuit
  twoDimUncorrReusedLayerStep twoDimUncorrReusedAfter twoDimUncorrReusedFinal
  twoDimUncorrMergedSubnorm twoDimCorrPairExp twoDimCorrReusedLayerSpecs
  twoDimCorrReusedLayerCircuit twoDimCorrReusedLayerStep twoDimCorrReusedAfter
  twoDimCorrReusedFinal twoDimCorrMergedSubnorm

end Papers.arxiv_2508_03987
