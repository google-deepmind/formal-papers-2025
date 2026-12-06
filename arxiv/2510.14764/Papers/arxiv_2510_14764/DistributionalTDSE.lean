module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Quantum
   Knizhnik-Zamolodchikov Equations and Integrability of Quantum Field Theories with
   Time-dependent Interaction Strength", arXiv:2510.14764 (v1),
   https://arxiv.org/abs/2510.14764. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14764.ModelDefs
public import Papers.arxiv_2510_14764.NParticleAnsatz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Distributional TDSE Equivalence and Antisymmetrization Compatibility

Bridges the second-quantized distributional Gross-Neveu time-dependent Schrödinger equation
(`eq:Hamiltonian` L131, `eq:se2p` L212, `eq:se3p` L252, `eq:senp` L331) with the first-quantized
pointwise kinetic equation off collision hyperplanes and the algebraic jump condition
`nParticleJumpResidual 2`.

## Main declarations

- Antisymmetrization compatibility: `gnKineticAction_fermionPermAction`,
  `gnKineticAction_antisymmetrizeFock`.
- Symmetric collision average (`heaviside 0 = 1/2`): `nParticleAnsatz_at_simple_collision`.
- Transverse slice distributional TDSE pairing: `slicePath`, `gnNonTransverseKinetic`,
  `distributionalTDSEPairing`, `nParticleAnsatz_distributional_jump_eq`,
  `nParticleAnsatz_distributional_tdse_iff`.
-/

public section

namespace Papers.arxiv_2510_14764

open QuantumInformation XXXSpinChain
open scoped BigOperators Topology

section AntisymmetrizationKinetic

private noncomputable def spinPermCLM {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    QubitSpace N →L[ℂ] QubitSpace N where
  toFun ψ := WithLp.toLp 2 (fun s ↦ ψ.ofLp (s ∘ σ))
  map_add' _ _ := by ext s; rfl
  map_smul' _ _ := by ext s; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun s ↦ PiLp.continuous_apply 2 (fun _ : Fin N → Bool ↦ ℂ) (s ∘ σ))

private lemma fermionPermAction_eq_spinPermCLM {N : ℕ} (σ : Equiv.Perm (Fin N))
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N)
    (χ : Fin N → Chirality) (x : Fin N → ℝ) :
    fermionPermAction σ Φ χ x = spinPermCLM σ (Φ (χ ∘ σ) (x ∘ σ)) := by
  rw [fermionPermAction_def]; rfl

private lemma update_comp_perm {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (j : Fin N) (y : ℝ) :
    Function.update x j y ∘ σ = Function.update (x ∘ σ) (σ.symm j) y := by
  ext i; simp only [Function.comp_apply, Function.update_apply, σ.eq_symm_apply]

/-- `gnKineticAction` commutes with simultaneous particle permutations `fermionPermAction`. -/
theorem gnKineticAction_fermionPermAction {N : ℕ} (σ : Equiv.Perm (Fin N))
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → ℝ → QubitSpace N)
    (χ : Fin N → Chirality) (x : Fin N → ℝ) (t : ℝ)
    (ht : DifferentiableAt ℝ (fun s ↦ Φ (χ ∘ σ) (x ∘ σ) s) t)
    (hx : ∀ i : Fin N,
      DifferentiableAt ℝ (fun y ↦ Φ (χ ∘ σ) (Function.update (x ∘ σ) i y) t) ((x ∘ σ) i)) :
    gnKineticAction χ (fun x' s ↦ fermionPermAction σ (fun χ' y ↦ Φ χ' y s) χ x') x t =
      fermionPermAction σ (fun χ' x' ↦ gnKineticAction χ' (Φ χ') x' t) χ x := by
  have hclm : ∀ (g : ℝ → QubitSpace N) (u : ℝ), DifferentiableAt ℝ g u →
      deriv (fun v ↦ spinPermCLM σ (g v)) u = spinPermCLM σ (deriv g u) := fun g u hg ↦
    ((spinPermCLM σ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u hg.hasDerivAt |>.deriv
  have hdt : deriv (fun s ↦ fermionPermAction σ (fun χ' y ↦ Φ χ' y s) χ x) t =
      spinPermCLM σ (deriv (fun s ↦ Φ (χ ∘ σ) (x ∘ σ) s) t) := by
    simp_rw [fermionPermAction_eq_spinPermCLM]
    exact hclm _ t ht
  have hdx : ∀ j : Fin N,
      deriv (fun y ↦ fermionPermAction σ (fun χ' y' ↦ Φ χ' y' t) χ (Function.update x j y))
        (x j) =
      spinPermCLM σ
        (deriv (fun y ↦ Φ (χ ∘ σ) (Function.update (x ∘ σ) (σ.symm j) y) t)
          ((x ∘ σ) (σ.symm j))) := fun j ↦ by
    have hfun : (fun y ↦ fermionPermAction σ (fun χ' y' ↦ Φ χ' y' t) χ (Function.update x j y)) =
        fun y ↦ spinPermCLM σ (Φ (χ ∘ σ) (Function.update (x ∘ σ) (σ.symm j) y) t) :=
      funext fun y ↦ by rw [fermionPermAction_eq_spinPermCLM, update_comp_perm]
    rw [hfun]
    simpa [Function.comp_apply] using hclm _ ((x ∘ σ) (σ.symm j)) (hx (σ.symm j))
  have hsum : (∑ j : Fin N, (chiralitySign (χ j) : ℂ) •
      spinPermCLM σ (deriv (fun y ↦ Φ (χ ∘ σ) (Function.update (x ∘ σ) (σ.symm j) y) t)
        ((x ∘ σ) (σ.symm j)))) =
      spinPermCLM σ (∑ i : Fin N, (chiralitySign ((χ ∘ σ) i) : ℂ) •
        deriv (fun y ↦ Φ (χ ∘ σ) (Function.update (x ∘ σ) i y) t) ((x ∘ σ) i)) := by
    rw [map_sum]
    refine Fintype.sum_equiv σ.symm _ _ fun j ↦ ?_
    simp
  rw [gnKineticAction_def, hdt]
  simp_rw [hdx]
  rw [hsum, ← map_add, ← map_smul, fermionPermAction_eq_spinPermCLM, gnKineticAction_def]

/-- `gnKineticAction` commutes with fermionic antisymmetrization $\mathcal{A}$
(`eq:Hamiltonian`, `eq:senp`). -/
theorem gnKineticAction_antisymmetrizeFock {N : ℕ}
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → ℝ → QubitSpace N)
    (χ : Fin N → Chirality) (x : Fin N → ℝ) (t : ℝ)
    (ht : ∀ σ : Equiv.Perm (Fin N), DifferentiableAt ℝ (fun s ↦ Φ (χ ∘ σ) (x ∘ σ) s) t)
    (hx : ∀ (σ : Equiv.Perm (Fin N)) (i : Fin N),
      DifferentiableAt ℝ (fun y ↦ Φ (χ ∘ σ) (Function.update (x ∘ σ) i y) t) ((x ∘ σ) i)) :
    gnKineticAction χ (fun x' s ↦ antisymmetrizeFock (fun χ' y ↦ Φ χ' y s) χ x') x t =
      antisymmetrizeFock (fun χ' x' ↦ gnKineticAction χ' (Φ χ') x' t) χ x := by
  have hL : ∀ (σ : Equiv.Perm (Fin N)) (y : QubitSpace N),
      DifferentiableAt ℝ (spinPermCLM σ : QubitSpace N → QubitSpace N) y := fun σ _ ↦
    ((spinPermCLM σ).restrictScalars ℝ).differentiableAt
  have hdt : deriv (fun s ↦ antisymmetrizeFock (fun χ' y ↦ Φ χ' y s) χ x) t =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        deriv (fun s ↦ fermionPermAction σ (fun χ' y ↦ Φ χ' y s) χ x) t := by
    simp_rw [antisymmetrizeFock_def]
    refine (HasDerivAt.fun_sum fun σ _ ↦ ?_).deriv
    have hd : DifferentiableAt ℝ
        (fun s ↦ fermionPermAction σ (fun χ' y ↦ Φ χ' y s) χ x) t := by
      simp_rw [fermionPermAction_eq_spinPermCLM]
      exact (hL σ _).comp t (ht σ)
    exact hd.hasDerivAt.const_smul (((Equiv.Perm.sign σ : ℤ) : ℂ))
  have hdx : ∀ j : Fin N,
      deriv (fun y ↦ antisymmetrizeFock (fun χ' y' ↦ Φ χ' y' t) χ (Function.update x j y))
        (x j) =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        deriv (fun y ↦ fermionPermAction σ (fun χ' y' ↦ Φ χ' y' t) χ
          (Function.update x j y)) (x j) := fun j ↦ by
    have hdiff : ∀ σ : Equiv.Perm (Fin N),
        DifferentiableAt ℝ
          (fun y ↦ fermionPermAction σ (fun χ' y' ↦ Φ χ' y' t) χ (Function.update x j y)) (x j) :=
      fun σ ↦ by
        have hfun : (fun y ↦ fermionPermAction σ (fun χ' y' ↦ Φ χ' y' t) χ
            (Function.update x j y)) =
            fun y ↦ spinPermCLM σ (Φ (χ ∘ σ) (Function.update (x ∘ σ) (σ.symm j) y) t) :=
          funext fun y ↦ by rw [fermionPermAction_eq_spinPermCLM, update_comp_perm]
        rw [hfun]
        exact (hL σ _).comp (x j) (by simpa using hx σ (σ.symm j))
    simp_rw [antisymmetrizeFock_def]
    exact (HasDerivAt.fun_sum fun σ _ ↦
      (hdiff σ).hasDerivAt.const_smul ((Equiv.Perm.sign σ : ℤ) : ℂ)).deriv
  rw [gnKineticAction_def, hdt]
  simp_rw [hdx, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib, Finset.smul_sum]
  rw [antisymmetrizeFock_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hk := gnKineticAction_fermionPermAction σ Φ χ x t (ht σ) (hx σ)
  rw [gnKineticAction_def] at hk
  rw [← hk]
  have hsw : ∀ j : Fin N,
      (chiralitySign (χ j) : ℂ) • (((Equiv.Perm.sign σ : ℤ) : ℂ) •
        deriv (fun y ↦ fermionPermAction σ (fun χ' y' ↦ Φ χ' y' t) χ (Function.update x j y))
          (x j)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • ((chiralitySign (χ j) : ℂ) •
        deriv (fun y ↦ fermionPermAction σ (fun χ' y' ↦ Φ χ' y' t) χ (Function.update x j y))
          (x j)) := fun j ↦ smul_comm _ _ _
  simp_rw [hsw, ← Finset.smul_sum, ← smul_add, smul_comm (-Complex.I) _ _]

end AntisymmetrizationKinetic

section CollisionPointValue

private lemma perm_eq_one_of_adj_lt {N : ℕ} (P : Equiv.Perm (Fin N))
    (hadj : ∀ k : Fin (N - 1), P ⟨k.1, by omega⟩ < P ⟨k.1 + 1, by omega⟩) : P = 1 := by
  ext i
  have hmono : ∀ a b : Fin N, a < b → P a < P b := by
    have step : ∀ d : ℕ, ∀ a b : Fin N, b.1 = a.1 + d + 1 → P a < P b := by
      intro d; induction d with
      | zero =>
          intro a b hab; have := b.isLt
          simpa [show (⟨a.1 + 1, by omega⟩ : Fin N) = b from Fin.ext (by simp [hab])] using
            hadj ⟨a.1, by omega⟩
      | succ d ih =>
          intro a b hab; have := b.isLt; let c : Fin N := ⟨a.1 + d + 1, by omega⟩
          have hb : (⟨c.1 + 1, hab ▸ b.isLt⟩ : Fin N) = b := Fin.ext hab.symm
          have hc : (⟨c.1, by dsimp [c]; omega⟩ : Fin N) = c := Fin.ext rfl
          exact (ih a c rfl).trans (by simpa [hc, hb] using hadj ⟨c.1, by dsimp [c]; omega⟩)
    exact fun a b hab ↦ step (b.1 - a.1 - 1) a b (by omega)
  have himg : Finset.image P (Finset.Iio i) = Finset.Iio (P i) := by
    ext y; simp only [Finset.mem_image, Finset.mem_Iio]
    refine ⟨fun ⟨a, ha, e⟩ ↦ e ▸ hmono a i ha, fun hy ↦ ⟨P.symm y, ?_, P.apply_symm_apply y⟩⟩
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
    · exact hy.ne (by simpa using congrArg P heq.symm)
    · exact hy.not_gt (by simpa using hmono i (P.symm y) hgt)
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ P.injective, Fin.card_Iio, Fin.card_Iio] at hcard
  exact hcard.symm

private lemma swap_pair_lt_iff {N : ℕ} {s0 s1 x y : Fin N} (hs01 : s1.1 = s0.1 + 1)
    (hxy : (y = s0 ∧ x = s1) ∨ (x < y ∧ (x ≠ s0 ∨ y ≠ s1))) :
    Equiv.swap s0 s1 x < Equiv.swap s0 s1 y := by
  rcases hxy with ⟨hy, hx⟩ | ⟨hlt, hne⟩
  · subst hx hy
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left, Fin.lt_def, hs01]
    omega
  · rw [Fin.lt_def] at hlt ⊢
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

private lemma perm_eq_one_or_swap_of_adj_monotone {N : ℕ} (P : Equiv.Perm (Fin N))
    (s0 s1 : Fin N) (hs01 : s1.1 = s0.1 + 1)
    (hstep : ∀ a b : Fin N, a < b → P b < P a → P b = s0 ∧ P a = s1) :
    P = 1 ∨ P = Equiv.swap s0 s1 := by
  by_cases hadj : ∀ k : Fin (N - 1), P ⟨k.1, by omega⟩ < P ⟨k.1 + 1, by omega⟩
  · exact Or.inl (perm_eq_one_of_adj_lt P hadj)
  · right
    push Not at hadj
    obtain ⟨k₀, hk₀⟩ := hadj
    have hk₀_lt : P ⟨k₀.1 + 1, by omega⟩ < P ⟨k₀.1, by omega⟩ :=
      lt_of_le_of_ne hk₀ fun e ↦ by have := congrArg Fin.val (P.injective e); simp at this
    obtain ⟨hs0_eq, hs1_eq⟩ := hstep ⟨k₀.1, by omega⟩ ⟨k₀.1 + 1, by omega⟩ (by simp) hk₀_lt
    let P' : Equiv.Perm (Fin N) := Equiv.swap s0 s1 * P
    have hP'_adj : ∀ k : Fin (N - 1), P' ⟨k.1, by omega⟩ < P' ⟨k.1 + 1, by omega⟩ := by
      intro k
      let a : Fin N := ⟨k.1, by omega⟩
      let b : Fin N := ⟨k.1 + 1, by omega⟩
      change Equiv.swap s0 s1 (P a) < Equiv.swap s0 s1 (P b)
      apply swap_pair_lt_iff hs01
      rcases lt_trichotomy (P a) (P b) with hlt | heq | hgt
      · right; refine ⟨hlt, ?_⟩
        by_contra hnot
        push Not at hnot
        have ha_eq : a = ⟨k₀.1 + 1, by omega⟩ := P.injective (hnot.1.trans hs0_eq.symm)
        have hb_eq : b = ⟨k₀.1, by omega⟩ := P.injective (hnot.2.trans hs1_eq.symm)
        have := congrArg Fin.val ha_eq
        have := congrArg Fin.val hb_eq
        dsimp [a, b] at *
        omega
      · exact absurd (P.injective heq) (by dsimp [a, b]; simp [Fin.ext_iff])
      · left; exact hstep a b (by dsimp [a, b]; simp) hgt
    have hP'_eq : P' = 1 := perm_eq_one_of_adj_lt P' hP'_adj
    calc P = Equiv.swap s0 s1 * (Equiv.swap s0 s1 * P) := by
          rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      _ = Equiv.swap s0 s1 * 1 := congrArg _ hP'_eq
      _ = Equiv.swap s0 s1 := mul_one _

/-- At a simple two-particle collision point `x₀` where only `Q₀ s0` and `Q₀ s1` coincide
(`s1 = s0 + 1`), symmetric regularization `heaviside 0 = 1/2` evaluates `nParticleAnsatz` to the
exact midpoint `(1 / 2) • (v_before + v_after)` (`eq:npwf2`, `eq:senp`). -/
theorem nParticleAnsatz_at_simple_collision {N : ℕ}
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N)
    (N_L : ℕ) {L : ℝ} (t : ℝ) (x₀ : Fin N → ℝ) (Q₀ : Equiv.Perm (Fin N)) (s : Fin (N - 1))
    (hIoo : ∀ m : Fin N, 0 < x₀ m ∧ x₀ m < L)
    (hcol : x₀ (Q₀ ⟨s.1, by omega⟩) = x₀ (Q₀ ⟨s.1 + 1, by omega⟩))
    (hstrict : ∀ k : Fin (N - 1), k ≠ s →
      x₀ (Q₀ ⟨k.1, by omega⟩) < x₀ (Q₀ ⟨k.1 + 1, by omega⟩)) :
    let s0 : Fin N := ⟨s.1, by omega⟩
    let s1 : Fin N := ⟨s.1 + 1, by omega⟩
    let Q₁ := Q₀ * Equiv.swap s0 s1
    nParticleAnsatz f N_L L x₀ t =
      (1 / 2 : ℂ) • (f Q₀ (lightConeVec N_L N x₀ t) + f Q₁ (lightConeVec N_L N x₀ t)) := by
  intro s0 s1 Q₁
  have hadj_le : ∀ k : Fin (N - 1), x₀ (Q₀ ⟨k.1, by omega⟩) ≤ x₀ (Q₀ ⟨k.1 + 1, by omega⟩) :=
    fun k ↦ by
      by_cases hk : k = s
      · subst hk; exact le_of_eq hcol
      · exact le_of_lt (hstrict k hk)
  have hmono : ∀ a b : Fin N, a ≤ b → x₀ (Q₀ a) ≤ x₀ (Q₀ b) := by
    have step : ∀ d : ℕ, ∀ a b : Fin N, b.1 = a.1 + d → x₀ (Q₀ a) ≤ x₀ (Q₀ b) := by
      intro d; induction d with
      | zero => intro a b hab; have : a = b := Fin.ext hab.symm; rw [this]
      | succ d ih =>
          intro a b hab; have := b.isLt; let c : Fin N := ⟨a.1 + d, by omega⟩
          have hcb : x₀ (Q₀ c) ≤ x₀ (Q₀ b) := by
            have hb : (⟨c.1 + 1, by dsimp [c]; omega⟩ : Fin N) = b := Fin.ext (by dsimp [c]; omega)
            have hc' : (⟨c.1, by dsimp [c]; omega⟩ : Fin N) = c := Fin.ext rfl
            simpa [hc', hb] using hadj_le ⟨c.1, by dsimp [c]; omega⟩
          exact (ih a c rfl).trans hcb
    intro a b hab; exact step (b.1 - a.1) a b (by omega)
  have hlt_of_ne : ∀ a b : Fin N, a < b → (a ≠ s0 ∨ b ≠ s1) → x₀ (Q₀ a) < x₀ (Q₀ b) := by
    intro a b hab hne
    by_cases h1 : b.1 = a.1 + 1
    · have hk : (⟨a.1, by omega⟩ : Fin (N - 1)) ≠ s := fun e ↦ by
        have ha : a = s0 := Fin.ext (by simpa [s0] using congrArg Fin.val e)
        have hb : b = s1 := Fin.ext (by have := congrArg Fin.val e; dsimp [s1] at *; omega)
        rcases hne with ha' | hb' <;> [exact ha' ha; exact hb' hb]
      simpa [show (⟨a.1 + 1, by omega⟩ : Fin N) = b from Fin.ext h1.symm] using
        hstrict ⟨a.1, by omega⟩ hk
    · by_cases ha : a.1 = s.1
      · let c : Fin N := ⟨a.1 + 1, by omega⟩
        let d : Fin N := ⟨a.1 + 2, by omega⟩
        have hk : (⟨c.1, by dsimp [c]; omega⟩ : Fin (N - 1)) ≠ s := fun e ↦ by
          have := congrArg Fin.val e; dsimp [c] at this; omega
        have hcd : x₀ (Q₀ c) < x₀ (Q₀ d) := by
          simpa [show (⟨c.1 + 1, by dsimp [c]; omega⟩ : Fin N) = d from rfl] using
            hstrict ⟨c.1, by dsimp [c]; omega⟩ hk
        have hac : a ≤ c := by simp [Fin.le_def, c]
        have hdb : d ≤ b := by simp [Fin.le_def, d]; omega
        exact lt_of_le_of_lt (hmono a c hac) (lt_of_lt_of_le hcd (hmono d b hdb))
      · let c : Fin N := ⟨a.1 + 1, by omega⟩
        have hk : (⟨a.1, by omega⟩ : Fin (N - 1)) ≠ s := fun e ↦ ha (congrArg Fin.val e)
        have hac : x₀ (Q₀ a) < x₀ (Q₀ c) := by
          simpa [show (⟨a.1 + 1, by omega⟩ : Fin N) = c from rfl] using
            hstrict ⟨a.1, by omega⟩ hk
        have hcb : c ≤ b := by simp [Fin.le_def, c]; omega
        exact lt_of_lt_of_le hac (hmono c b hcb)
  have hQ0 : chamberIndicator Q₀ x₀ = 1 / 2 := by
    rw [chamberIndicator_def, Finset.prod_eq_single s]
    · simp [hcol, heaviside_zero]
    · intro k _ hk; rw [heaviside_pos (sub_pos.mpr (hstrict k hk))]
    · intro hmem; exact absurd (Finset.mem_univ s) hmem
  have hQ1 : chamberIndicator Q₁ x₀ = 1 / 2 := by
    rw [chamberIndicator_def, Finset.prod_eq_single s]
    · have hs0' : Q₁ ⟨s.1, by omega⟩ = Q₀ s1 := by
        simp [Q₁, Equiv.Perm.mul_apply, show (⟨s.1, by omega⟩ : Fin N) = s0 from rfl]
      have hs1' : Q₁ ⟨s.1 + 1, by omega⟩ = Q₀ s0 := by
        simp [Q₁, Equiv.Perm.mul_apply, show (⟨s.1 + 1, by omega⟩ : Fin N) = s1 from rfl]
      rw [hs0', hs1', hcol, sub_self, heaviside_zero]
    · intro k _ hk
      apply heaviside_pos; rw [sub_pos]
      let a : Fin N := ⟨k.1, by omega⟩; let b : Fin N := ⟨k.1 + 1, by omega⟩
      have hab : a < b := by rw [Fin.lt_def]; dsimp [a, b]; omega
      have ha_eq : Q₁ a = Q₀ (Equiv.swap s0 s1 a) := rfl
      have hb_eq : Q₁ b = Q₀ (Equiv.swap s0 s1 b) := rfl
      rw [ha_eq, hb_eq]
      have hswap_lt : Equiv.swap s0 s1 a < Equiv.swap s0 s1 b := by
        apply swap_pair_lt_iff (by simp [s0, s1])
        right; refine ⟨hab, ?_⟩
        by_contra hnot; push Not at hnot
        have : k = s := Fin.ext (by have := congrArg Fin.val hnot.1; simpa [a, s0] using this)
        exact hk this
      by_cases hp : Equiv.swap s0 s1 a = s0 ∧ Equiv.swap s0 s1 b = s1
      · have heq1 : a = s1 := (Equiv.swap s0 s1).injective
          (hp.1.trans (Equiv.swap_apply_right s0 s1).symm)
        have heq2 : b = s0 := (Equiv.swap s0 s1).injective
          (hp.2.trans (Equiv.swap_apply_left s0 s1).symm)
        have : s1 < s0 := heq1 ▸ heq2 ▸ hab
        rw [Fin.lt_def] at this; dsimp [s0, s1] at this; omega
      · exact hlt_of_ne _ _ hswap_lt (not_and_or.mp hp)
    · intro hmem; exact absurd (Finset.mem_univ s) hmem
  have hQne : ∀ Q' : Equiv.Perm (Fin N), Q' ≠ Q₀ → Q' ≠ Q₁ → chamberIndicator Q' x₀ = 0 := by
    intro Q' h0 h1
    by_contra hnz
    have hk_le : ∀ k : Fin (N - 1), x₀ (Q' ⟨k.1, by omega⟩) ≤ x₀ (Q' ⟨k.1 + 1, by omega⟩) := by
      intro k
      by_contra hlt
      rw [chamberIndicator_def] at hnz
      exact hnz (Finset.prod_eq_zero (Finset.mem_univ k)
        (heaviside_neg (sub_neg.mpr (not_le.mp hlt))))
    have hQ'mono : ∀ a b : Fin N, a < b → x₀ (Q' a) ≤ x₀ (Q' b) := by
      have step : ∀ d : ℕ, ∀ a b : Fin N, b.1 = a.1 + d + 1 → x₀ (Q' a) ≤ x₀ (Q' b) := by
        intro d; induction d with
        | zero =>
            intro a b hab; have := b.isLt
            simpa [show (⟨a.1 + 1, by omega⟩ : Fin N) = b from Fin.ext (by simp [hab])] using
              hk_le ⟨a.1, by omega⟩
        | succ d ih =>
            intro a b hab; have := b.isLt; let c : Fin N := ⟨a.1 + d + 1, by omega⟩
            have hb : (⟨c.1 + 1, hab ▸ b.isLt⟩ : Fin N) = b := Fin.ext hab.symm
            have hc : (⟨c.1, by dsimp [c]; omega⟩ : Fin N) = c := Fin.ext rfl
            exact (ih a c rfl).trans (by simpa [hc, hb] using hk_le ⟨c.1, by dsimp [c]; omega⟩)
      exact fun a b hab ↦ step (b.1 - a.1 - 1) a b (by omega)
    let P : Equiv.Perm (Fin N) := Q₀⁻¹ * Q'
    have hPstep : ∀ a b : Fin N, a < b → P b < P a → P b = s0 ∧ P a = s1 := by
      intro a b hab hgt
      have hle : x₀ (Q₀ (P a)) ≤ x₀ (Q₀ (P b)) := by
        simpa [P, Equiv.Perm.mul_apply] using hQ'mono a b hab
      by_contra hne
      exact hle.not_gt (hlt_of_ne (P b) (P a) hgt (not_and_or.mp hne))
    rcases perm_eq_one_or_swap_of_adj_monotone P s0 s1 (by simp [s0, s1]) hPstep with heq | hsw
    · exact h0 (by
        calc Q' = Q₀ * (Q₀⁻¹ * Q') := (mul_inv_cancel_left Q₀ Q').symm
          _ = Q₀ * 1 := congrArg _ heq
          _ = Q₀ := mul_one _)
    · exact h1 (by
        calc Q' = Q₀ * (Q₀⁻¹ * Q') := (mul_inv_cancel_left Q₀ Q').symm
          _ = Q₀ * Equiv.swap s0 s1 := congrArg _ hsw)
  have hQ01 : Q₀ ≠ Q₁ := fun e ↦ by
    have := congrArg (fun Q : Equiv.Perm (Fin N) ↦ Q s0) e
    simp only [Q₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this
    have hsne : s0 ≠ s1 := fun h ↦ by have := congrArg Fin.val h; dsimp [s0, s1] at this; omega
    exact hsne (Q₀.injective this)
  have hhalf : ∀ v : QubitSpace N, (1 / 2 : ℝ) • v = (1 / 2 : ℂ) • v := fun v ↦ by
    have hsm : ((1 / 2 : ℝ) : ℂ) • v = (1 / 2 : ℝ) • v :=
      IsScalarTower.algebraMap_smul ℂ (1 / 2 : ℝ) v
    rw [← hsm]; congr 1; push_cast; norm_num
  rw [nParticleAnsatz_def,
    Finset.prod_eq_one (fun j _ ↦ intervalCutoff_eq_one (hIoo j).1 (hIoo j).2),
    one_smul, Finset.sum_eq_add Q₀ Q₁ hQ01 (fun Q' _ hne ↦ by rw [hQne Q' hne.1 hne.2, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
    hQ0, hQ1, hhalf, hhalf, smul_add]

end CollisionPointValue

section DistributionalTDSE

/-- Transverse 1D coordinate slice `u ↦ x₀ + (u/2) e_j - (u/2) e_k` crossing the collision
hyperplane `x_j = x_k` (`u = x_j - x_k`). -/
noncomputable def slicePath {N : ℕ} (x₀ : Fin N → ℝ) (j k : Fin N) (u : ℝ) : Fin N → ℝ :=
  Function.update (Function.update x₀ j (x₀ j + u / 2)) k (x₀ k - u / 2)

@[simp] lemma slicePath_zero {N : ℕ} (x₀ : Fin N → ℝ) (j k : Fin N) :
    slicePath x₀ j k 0 = x₀ := by
  ext m
  by_cases hmk : m = k <;> by_cases hmj : m = j <;> simp_all [slicePath]

lemma slicePath_apply_left {N : ℕ} {j k : Fin N} (hjk : j ≠ k) (x₀ : Fin N → ℝ) (u : ℝ) :
    slicePath x₀ j k u j = x₀ j + u / 2 := by
  simp [slicePath, Function.update_of_ne hjk]

lemma slicePath_apply_right {N : ℕ} (j k : Fin N) (x₀ : Fin N → ℝ) (u : ℝ) :
    slicePath x₀ j k u k = x₀ k - u / 2 := by
  simp [slicePath]

lemma slicePath_apply_of_ne {N : ℕ} {j k m : Fin N} (hmj : m ≠ j) (hmk : m ≠ k)
    (x₀ : Fin N → ℝ) (u : ℝ) : slicePath x₀ j k u m = x₀ m := by
  simp [slicePath, Function.update_of_ne hmk, Function.update_of_ne hmj]

/-- Non-transverse part of `gnKineticAction`: `-i(∂_t + ∑_{m ∉ {j, k}} σ_m ∂_{x_m})`. -/
noncomputable def gnNonTransverseKinetic {N : ℕ} (χ : Fin N → Chirality)
    (F : (Fin N → ℝ) → ℝ → QubitSpace N) (j k : Fin N) (x : Fin N → ℝ) (t : ℝ) :
    QubitSpace N :=
  -Complex.I • (deriv (fun s ↦ F x s) t +
    ∑ m ∈ (Finset.univ.erase j).erase k, (chiralitySign (χ m) : ℂ) •
      deriv (fun y ↦ F (Function.update x m y) t) (x m))

lemma gnNonTransverseKinetic_def {N : ℕ} (χ : Fin N → Chirality)
    (F : (Fin N → ℝ) → ℝ → QubitSpace N) (j k : Fin N) (x : Fin N → ℝ) (t : ℝ) :
    gnNonTransverseKinetic χ F j k x t = -Complex.I • (deriv (fun s ↦ F x s) t +
      ∑ m ∈ (Finset.univ.erase j).erase k, (chiralitySign (χ m) : ℂ) •
        deriv (fun y ↦ F (Function.update x m y) t) (x m)) := by rfl

/-- Distributional weak-form Gross-Neveu TDSE pairing along the 1D transverse slice across the
opposite-chirality collision hyperplane `x_j = x_k` against a test function `φ` (`eq:Hamiltonian`,
`eq:se2p`, `eq:se3p`, `eq:senp`):
$\langle (-i\partial_t - i\sum_m \sigma_m \partial_{x_m} +
2 g(t)\delta(x_j - x_k)\boldsymbol{\sigma}_j\cdot\boldsymbol{\sigma}_k)\Psi, \varphi \rangle$. -/
noncomputable def distributionalTDSEPairing {N : ℕ} (g : ℝ → ℂ)
    (Ψ : (Fin N → ℝ) → ℝ → QubitSpace N) (χ : Fin N → Chirality)
    (x₀ : Fin N → ℝ) (j k : Fin N) (t R : ℝ) (φ φ' : ℝ → ℂ) : QubitSpace N :=
  (∫ u in (-R)..R, (2 * Complex.I * φ' u) • Ψ (slicePath x₀ j k u) t +
      φ u • gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t) +
    φ 0 • ((2 * g t) • pauliDotOp j k (Ψ x₀ t))

lemma distributionalTDSEPairing_def {N : ℕ} (g : ℝ → ℂ)
    (Ψ : (Fin N → ℝ) → ℝ → QubitSpace N) (χ : Fin N → Chirality)
    (x₀ : Fin N → ℝ) (j k : Fin N) (t R : ℝ) (φ φ' : ℝ → ℂ) :
    distributionalTDSEPairing g Ψ χ x₀ j k t R φ φ' =
      (∫ u in (-R)..R, (2 * Complex.I * φ' u) • Ψ (slicePath x₀ j k u) t +
          φ u • gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t) +
        φ 0 • ((2 * g t) • pauliDotOp j k (Ψ x₀ t)) := by
  rfl

private lemma hasDerivAt_lightConeVec_slicePath {N : ℕ} (N_L : ℕ) (x₀ : Fin N → ℝ)
    {j k : Fin N} (hjk : j ≠ k) (u t : ℝ) :
    HasDerivAt (fun v ↦ lightConeVec N_L N (slicePath x₀ j k v) t)
      (fun m ↦ if m = j then (1 / 2 : ℝ) else if m = k then -(1 / 2 : ℝ) else 0) u := by
  rw [hasDerivAt_pi]; intro m
  by_cases hmj : m = j
  · subst hmj
    simp_rw [lightConeVec_apply, slicePath_apply_left hjk]
    simp only [↓reduceIte]
    split_ifs
    · have h := ((hasDerivAt_id u).div_const 2).const_add (x₀ m)
      simpa [lightConeL_apply, add_right_comm] using h.add_const t
    · have h := ((hasDerivAt_id u).div_const 2).const_add (x₀ m)
      simpa [lightConeR_apply, add_right_comm] using h.sub_const t
  · by_cases hmk : m = k
    · subst hmk
      simp_rw [lightConeVec_apply, slicePath_apply_right]
      simp only [hmj, ↓reduceIte]
      split_ifs
      · have h := (hasDerivAt_const u (x₀ m)).sub ((hasDerivAt_id u).div_const 2)
        simpa [lightConeL_apply, zero_sub] using h.add_const t
      · have h := (hasDerivAt_const u (x₀ m)).sub ((hasDerivAt_id u).div_const 2)
        simpa [lightConeR_apply, zero_sub] using h.sub_const t
    · simp_rw [lightConeVec_apply, slicePath_apply_of_ne hmj hmk]
      simp only [hmj, hmk, ↓reduceIte]
      exact hasDerivAt_const u _

private lemma gnNonTransverseKinetic_eq_fderiv_eval {N : ℕ} (N_L : ℕ) (t : ℝ)
    {j k : Fin N} (hjk : j ≠ k) (hj : N_L ≤ j.1) (hk : k.1 < N_L)
    (F : (Fin N → ℝ) → QubitSpace N) (x : Fin N → ℝ)
    (hF : DifferentiableAt ℝ F (lightConeVec N_L N x t)) :
    let D := fderiv ℝ F (lightConeVec N_L N x t)
    gnNonTransverseKinetic (chiralityOf N_L N) (fun y s ↦ F (lightConeVec N_L N y s)) j k x t +
        (-2 * Complex.I) •
          D (fun m ↦ if m = j then (1 / 2 : ℝ) else if m = k then -(1 / 2 : ℝ) else 0) =
      gnKineticAction (chiralityOf N_L N) (fun y s ↦ F (lightConeVec N_L N y s)) x t := by
  intro D
  have hdt_vec : HasDerivAt (fun s ↦ lightConeVec N_L N x s)
      (fun m ↦ -chiralitySign (chiralityOf N_L N m)) t := by
    rw [hasDerivAt_pi]; intro m; simp only [lightConeVec_apply, chiralityOf_def]; split_ifs
    · simpa [lightConeL_apply] using (hasDerivAt_id t).const_add (x m)
    · simpa [lightConeR_apply] using (hasDerivAt_id t).const_sub (x m)
  have hdt : deriv (fun s ↦ F (lightConeVec N_L N x s)) t =
      D (fun m ↦ -chiralitySign (chiralityOf N_L N m)) :=
    (hF.hasFDerivAt.comp_hasDerivAt t hdt_vec).deriv
  have hdx : ∀ m : Fin N, deriv (fun y ↦ F (lightConeVec N_L N (Function.update x m y) t)) (x m) =
      D (Pi.single m (1 : ℝ)) := fun m ↦ by
    have hm_vec : HasDerivAt (fun y ↦ lightConeVec N_L N (Function.update x m y) t)
        (Pi.single m (1 : ℝ)) (x m) := by
      rw [hasDerivAt_pi]; intro i; by_cases hi : i = m
      · subst hi; simp only [lightConeVec_apply, Function.update_self, Pi.single_eq_same]
        split_ifs
        · simpa [lightConeL_apply] using (hasDerivAt_id (x i)).add_const t
        · simpa [lightConeR_apply] using (hasDerivAt_id (x i)).sub_const t
      · simp only [lightConeVec_apply, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
        exact hasDerivAt_const (x m) _
    have hF' : HasFDerivAt F D (lightConeVec N_L N (Function.update x m (x m)) t) := by
      rw [Function.update_eq_self]; exact hF.hasFDerivAt
    exact (hF'.comp_hasDerivAt (x m) hm_vec).deriv
  have hlin : ∀ c : ℝ, ∀ v : Fin N → ℝ, (c : ℂ) • D v = D (c • v) := fun c v ↦ by
    rw [map_smul]; exact (IsScalarTower.algebraMap_smul ℂ _ _).symm
  have hpair : (-2 * Complex.I) •
      D (fun m ↦ if m = j then (1 / 2 : ℝ) else if m = k then -(1 / 2 : ℝ) else 0) =
      -Complex.I • ((chiralitySign (chiralityOf N_L N j) : ℂ) • D (Pi.single j (1 : ℝ)) +
        (chiralitySign (chiralityOf N_L N k) : ℂ) • D (Pi.single k (1 : ℝ))) := by
    have hchj : chiralitySign (chiralityOf N_L N j) = 1 := by
      simp [chiralityOf_def, show ¬ j.1 < N_L by omega]
    have hchk : chiralitySign (chiralityOf N_L N k) = -1 := by
      simp [hk]
    rw [hchj, hchk, show (-2 * Complex.I : ℂ) = -Complex.I * ((2 : ℝ) : ℂ) by push_cast; ring,
      ← smul_smul, hlin 2 _, show ((2 : ℝ) • fun m ↦
        if m = j then (1 / 2 : ℝ) else if m = k then -(1 / 2 : ℝ) else 0) =
        ((1 : ℝ) • Pi.single j (1 : ℝ) + (-1 : ℝ) • Pi.single k (1 : ℝ)) from funext fun m ↦ by
          by_cases h1 : m = j <;> by_cases h2 : m = k <;> simp [h1, h2, hjk, hjk.symm]]
    rw [map_add, ← hlin 1 _, ← hlin (-1) _]
  rw [gnNonTransverseKinetic_def, gnKineticAction_def, hdt]
  simp_rw [hdx]
  rw [hpair, ← smul_add]
  congr 1
  have hsplit : ∑ m : Fin N, (chiralitySign (chiralityOf N_L N m) : ℂ) • D (Pi.single m 1) =
      (∑ m ∈ (Finset.univ.erase j).erase k,
        (chiralitySign (chiralityOf N_L N m) : ℂ) • D (Pi.single m 1)) +
      ((chiralitySign (chiralityOf N_L N j) : ℂ) • D (Pi.single j 1) +
        (chiralitySign (chiralityOf N_L N k) : ℂ) • D (Pi.single k 1)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase (Finset.univ.erase k) _
        (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩), Finset.erase_right_comm]
    abel
  rw [hsplit]; abel

private lemma chamber_open_nhds_of_mem {N : ℕ} (L : ℝ) (Q : Equiv.Perm (Fin N))
    {x : Fin N → ℝ} (hIoo : ∀ m, 0 < x m ∧ x m < L)
    (hx : ∀ a b : Fin N, a < b → x (Q a) < x (Q b)) :
    {y : Fin N → ℝ | (∀ m, 0 < y m ∧ y m < L) ∧
      ∀ a b : Fin N, a < b → y (Q a) < y (Q b)} ∈ 𝓝 x := by
  have ho : IsOpen {y : Fin N → ℝ | (∀ m, 0 < y m ∧ y m < L) ∧
      ∀ a b : Fin N, a < b → y (Q a) < y (Q b)} := by
    refine IsOpen.inter
      (s := {y : Fin N → ℝ | ∀ m, 0 < y m ∧ y m < L})
      (t := {y : Fin N → ℝ | ∀ a b : Fin N, a < b → y (Q a) < y (Q b)}) ?_ ?_
    · rw [show {y : Fin N → ℝ | ∀ m, 0 < y m ∧ y m < L} =
          ⋂ m : Fin N, (fun y : Fin N → ℝ ↦ y m) ⁻¹' Set.Ioo 0 L by ext; simp]
      exact isOpen_iInter_of_finite fun m ↦ isOpen_Ioo.preimage (continuous_apply m)
    · have hsub : {y : Fin N → ℝ | ∀ a b : Fin N, a < b → y (Q a) < y (Q b)} =
          ⋂ p : Fin N × Fin N, if p.1 < p.2 then
            {y : Fin N → ℝ | y (Q p.1) < y (Q p.2)} else Set.univ := by
        ext y; simp
      rw [hsub]
      refine isOpen_iInter_of_finite fun p ↦ ?_
      by_cases hp : p.1 < p.2
      · simp only [hp, ↓reduceIte]
        exact isOpen_lt (continuous_apply (Q p.1)) (continuous_apply (Q p.2))
      · simp only [hp, ↓reduceIte]
        exact isOpen_univ
  exact ho.mem_nhds ⟨hIoo, hx⟩

/-- **Distributional TDSE to algebraic jump residual (`eq:Hamiltonian`, `eq:se3p`, `eq:senp`)**:
testing the second-quantized distributional Gross-Neveu TDSE along any 1D transverse slice
crossing the opposite-chirality collision hyperplane `x_j = x_k` yields exactly `φ(0)` times the
`c = 2` algebraic jump residual `nParticleJumpResidual 2 (g t) j k v_before v_after`. -/
theorem nParticleAnsatz_distributional_jump_eq {N : ℕ}
    (g : ℝ → ℂ) (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N)
    (N_L : ℕ) {L : ℝ} (x₀ : Fin N → ℝ) (Q₀ : Equiv.Perm (Fin N)) (s : Fin (N - 1))
    (t R : ℝ) (hR : 0 < R)
    (hj : N_L ≤ (Q₀ ⟨s.1, by omega⟩).1) (hk : (Q₀ ⟨s.1 + 1, by omega⟩).1 < N_L)
    (hIoo₀ : ∀ m : Fin N, 0 < x₀ m ∧ x₀ m < L)
    (hcol : x₀ (Q₀ ⟨s.1, by omega⟩) = x₀ (Q₀ ⟨s.1 + 1, by omega⟩))
    (hstrict : ∀ k : Fin (N - 1), k ≠ s →
      x₀ (Q₀ ⟨k.1, by omega⟩) < x₀ (Q₀ ⟨k.1 + 1, by omega⟩))
    (hbefore : ∀ u ∈ Set.Icc (-R) 0,
      (∀ m : Fin N, 0 < slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u m ∧
        slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u m < L) ∧
      (u < 0 → ∀ a b : Fin N, a < b →
        slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u (Q₀ a) <
          slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u (Q₀ b)))
    (hafter : ∀ u ∈ Set.Icc 0 R,
      (∀ m : Fin N, 0 < slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u m ∧
        slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u m < L) ∧
      (0 < u → ∀ a b : Fin N, a < b →
        slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u
          ((Q₀ * Equiv.swap (⟨s.1, by omega⟩ : Fin N) ⟨s.1 + 1, by omega⟩) a) <
        slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u
          ((Q₀ * Equiv.swap (⟨s.1, by omega⟩ : Fin N) ⟨s.1 + 1, by omega⟩) b)))
    (hf₀ : ∀ u ∈ Set.Icc (-R) 0, DifferentiableAt ℝ (f Q₀)
      (lightConeVec N_L N (slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u) t))
    (hf₀' : ContinuousOn (fun u ↦ fderiv ℝ (f Q₀)
      (lightConeVec N_L N (slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u) t))
      (Set.Icc (-R) 0))
    (hf₁ : ∀ u ∈ Set.Icc 0 R, DifferentiableAt ℝ
      (f (Q₀ * Equiv.swap (⟨s.1, by omega⟩ : Fin N) ⟨s.1 + 1, by omega⟩))
      (lightConeVec N_L N (slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u) t))
    (hf₁' : ContinuousOn (fun u ↦ fderiv ℝ
      (f (Q₀ * Equiv.swap (⟨s.1, by omega⟩ : Fin N) ⟨s.1 + 1, by omega⟩))
      (lightConeVec N_L N (slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u) t))
      (Set.Icc 0 R))
    (φ φ' : ℝ → ℂ)
    (hφ : ∀ u ∈ Set.Icc (-R) R, HasDerivAt φ (φ' u) u)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-R) R))
    (hφ_L : φ (-R) = 0) (hφ_R : φ R = 0) :
    let s0 : Fin N := ⟨s.1, by omega⟩
    let s1 : Fin N := ⟨s.1 + 1, by omega⟩
    let j := Q₀ s0
    let k := Q₀ s1
    let Q₁ := Q₀ * Equiv.swap s0 s1
    let v_before := f Q₀ (lightConeVec N_L N x₀ t)
    let v_after := f Q₁ (lightConeVec N_L N x₀ t)
    distributionalTDSEPairing g (nParticleAnsatz f N_L L) (chiralityOf N_L N)
        x₀ j k t R φ φ' =
      φ 0 • nParticleJumpResidual 2 (g t) j k v_before v_after := by
  intro s0 s1 j k Q₁ v_before v_after
  have hjk : j ≠ k := Q₀.injective.ne (by dsimp [s0, s1]; simp [Fin.ext_iff])
  let vDir : Fin N → ℝ := fun m ↦ if m = j then (1 / 2 : ℝ) else if m = k then -(1 / 2 : ℝ) else 0
  let F₀ : ℝ → QubitSpace N := fun u ↦ f Q₀ (lightConeVec N_L N (slicePath x₀ j k u) t)
  let F₁ : ℝ → QubitSpace N := fun u ↦ f Q₁ (lightConeVec N_L N (slicePath x₀ j k u) t)
  let F₀' : ℝ → QubitSpace N :=
    fun u ↦ fderiv ℝ (f Q₀) (lightConeVec N_L N (slicePath x₀ j k u) t) vDir
  let F₁' : ℝ → QubitSpace N :=
    fun u ↦ fderiv ℝ (f Q₁) (lightConeVec N_L N (slicePath x₀ j k u) t) vDir
  let Ψ := nParticleAnsatz f N_L L
  let χ := chiralityOf N_L N
  have huIcc0 : Set.uIcc (-R) 0 = Set.Icc (-R) 0 := Set.uIcc_of_le (by linarith)
  have huIcc1 : Set.uIcc 0 R = Set.Icc 0 R := Set.uIcc_of_le hR.le
  have hF₀_deriv : ∀ u ∈ Set.uIcc (-R) 0, HasDerivAt F₀ (F₀' u) u := fun u hu ↦ by
    rw [huIcc0] at hu
    exact (hf₀ u hu).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_lightConeVec_slicePath N_L x₀ hjk u t)
  have hF₁_deriv : ∀ u ∈ Set.uIcc 0 R, HasDerivAt F₁ (F₁' u) u := fun u hu ↦ by
    rw [huIcc1] at hu
    exact (hf₁ u hu).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_lightConeVec_slicePath N_L x₀ hjk u t)
  have hF₀_cont : ContinuousOn F₀ (Set.Icc (-R) 0) := fun u hu ↦
    (hF₀_deriv u (huIcc0 ▸ hu)).continuousAt.continuousWithinAt
  have hF₁_cont : ContinuousOn F₁ (Set.Icc 0 R) := fun u hu ↦
    (hF₁_deriv u (huIcc1 ▸ hu)).continuousAt.continuousWithinAt
  have hF₀'_cont : ContinuousOn F₀' (Set.Icc (-R) 0) :=
    (ContinuousLinearMap.apply ℝ (QubitSpace N) vDir).continuous.comp_continuousOn hf₀'
  have hF₁'_cont : ContinuousOn F₁' (Set.Icc 0 R) :=
    (ContinuousLinearMap.apply ℝ (QubitSpace N) vDir).continuous.comp_continuousOn hf₁'
  have hφ_cont : ContinuousOn φ (Set.Icc (-R) R) := fun u hu ↦
    (hφ u hu).continuousAt.continuousWithinAt
  have hI0 : Set.Icc (-R) 0 ⊆ Set.Icc (-R) R := Set.Icc_subset_Icc_right hR.le
  have hI1 : Set.Icc 0 R ⊆ Set.Icc (-R) R := Set.Icc_subset_Icc_left (by linarith)
  have hint₀ : IntervalIntegrable (fun u ↦ (2 * Complex.I) • (φ u • F₀' u + φ' u • F₀ u))
      MeasureTheory.volume (-R) 0 := by
    have hcont : ContinuousOn (fun u ↦ (2 * Complex.I) • (φ u • F₀' u + φ' u • F₀ u))
        (Set.Icc (-R) 0) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 * Complex.I : ℂ)) _).smul
        (((hφ_cont.mono hI0).smul hF₀'_cont).add ((hφ'_cont.mono hI0).smul hF₀_cont))
    exact (huIcc0 ▸ hcont).intervalIntegrable
  have hint₁ : IntervalIntegrable (fun u ↦ (2 * Complex.I) • (φ u • F₁' u + φ' u • F₁ u))
      MeasureTheory.volume 0 R := by
    have hcont : ContinuousOn (fun u ↦ (2 * Complex.I) • (φ u • F₁' u + φ' u • F₁ u))
        (Set.Icc 0 R) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 * Complex.I : ℂ)) _).smul
        (((hφ_cont.mono hI1).smul hF₁'_cont).add ((hφ'_cont.mono hI1).smul hF₁_cont))
    exact (huIcc1 ▸ hcont).intervalIntegrable
  have hbulk : ∀ (Q : Equiv.Perm (Fin N)) (u : ℝ),
      (hIoo_u : ∀ m, 0 < slicePath x₀ j k u m ∧ slicePath x₀ j k u m < L) →
      (hx_u : ∀ a b : Fin N, a < b → slicePath x₀ j k u (Q a) < slicePath x₀ j k u (Q b)) →
      (hfQ : DifferentiableAt ℝ (f Q) (lightConeVec N_L N (slicePath x₀ j k u) t)) →
      (2 * Complex.I * φ' u) • Ψ (slicePath x₀ j k u) t +
        φ u • gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t =
      (2 * Complex.I) • (φ u • fderiv ℝ (f Q) (lightConeVec N_L N (slicePath x₀ j k u) t) vDir +
        φ' u • f Q (lightConeVec N_L N (slicePath x₀ j k u) t)) := by
    intro Q u hIoo_u hx_u hfQ
    have hloc : ∀ m : Fin N,
        deriv (fun z ↦ Ψ (Function.update (slicePath x₀ j k u) m z) t) (slicePath x₀ j k u m) =
        deriv (fun z ↦ f Q (lightConeVec N_L N (Function.update (slicePath x₀ j k u) m z) t))
          (slicePath x₀ j k u m) := fun m ↦ by
      refine Filter.EventuallyEq.deriv_eq ?_
      have hupd : ContinuousAt (fun z : ℝ ↦ Function.update (slicePath x₀ j k u) m z)
          (slicePath x₀ j k u m) := continuousAt_pi.mpr fun i ↦ by
        by_cases hi : i = m
        · subst hi; simp only [Function.update_self]; exact continuousAt_id
        · simp only [Function.update_of_ne hi]; exact continuousAt_const
      filter_upwards [hupd.tendsto (by
        simpa [Function.update_eq_self] using chamber_open_nhds_of_mem L Q hIoo_u hx_u)] with z hz
      exact nParticleAnsatz_eq_of_chamber f N_L t hz.1 hz.2
    have hdt_eq : (fun s ↦ Ψ (slicePath x₀ j k u) s) =
        fun s ↦ f Q (lightConeVec N_L N (slicePath x₀ j k u) s) :=
      funext fun s ↦ nParticleAnsatz_eq_of_chamber f N_L s hIoo_u hx_u
    have hnt_eq : gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t =
        gnNonTransverseKinetic χ (fun y s ↦ f Q (lightConeVec N_L N y s)) j k
          (slicePath x₀ j k u) t := by
      dsimp only [Ψ]
      rw [gnNonTransverseKinetic_def, gnNonTransverseKinetic_def, hdt_eq]
      congr 2
      refine Finset.sum_congr rfl fun m _ ↦ congrArg _ (hloc m)
    have hkin0 : gnKineticAction χ (fun y s ↦ f Q (lightConeVec N_L N y s))
        (slicePath x₀ j k u) t = 0 := by
      have h2 := gnKineticAction_nParticleAnsatz_eq_zero f N_L hIoo_u hx_u hfQ
      dsimp only [Ψ] at hdt_eq hloc
      rw [gnKineticAction_def] at h2 ⊢
      rw [← hdt_eq]
      simp_rw [← hloc]
      exact h2
    have h1 := gnNonTransverseKinetic_eq_fderiv_eval N_L t hjk hj hk (f Q)
      (slicePath x₀ j k u) hfQ
    rw [hkin0] at h1
    have hnt_val : gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t =
        (2 * Complex.I) • fderiv ℝ (f Q) (lightConeVec N_L N (slicePath x₀ j k u) t) vDir := by
      rw [hnt_eq]
      have hadd := eq_neg_of_add_eq_zero_left h1
      rw [hadd, ← neg_smul]
      congr 1; ring
    dsimp only [Ψ]
    rw [nParticleAnsatz_eq_of_chamber f N_L t hIoo_u hx_u, hnt_val, smul_add, add_comm]
    simp only [smul_smul]; ring_nf
  have hae_ne : ∀ᵐ u ∂MeasureTheory.volume, u ≠ (0 : ℝ) :=
    MeasureTheory.ae_iff.mpr (by simp)
  have hint_ae0 : (fun u ↦ (2 * Complex.I * φ' u) • Ψ (slicePath x₀ j k u) t +
        φ u • gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t) =ᵐ[
        MeasureTheory.volume.restrict (Set.uIoc (-R) 0)]
      fun u ↦ (2 * Complex.I) • (φ u • F₀' u + φ' u • F₀ u) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_ne] with u hne hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hu_icc : u ∈ Set.Icc (-R) 0 := ⟨hu.1.le, hu.2⟩
    have hlt : u < 0 := lt_of_le_of_ne hu.2 hne
    obtain ⟨hIoo_u, hx_u⟩ := hbefore u hu_icc
    exact hbulk Q₀ u hIoo_u (hx_u hlt) (hf₀ u hu_icc)
  have hint_ae1 : (fun u ↦ (2 * Complex.I * φ' u) • Ψ (slicePath x₀ j k u) t +
        φ u • gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t) =ᵐ[
        MeasureTheory.volume.restrict (Set.uIoc 0 R)]
      fun u ↦ (2 * Complex.I) • (φ u • F₁' u + φ' u • F₁ u) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_ne] with u hne hu
    rw [Set.uIoc_of_le hR.le] at hu
    have hu_icc : u ∈ Set.Icc 0 R := ⟨hu.1.le, hu.2⟩
    have hgt : 0 < u := lt_of_le_of_ne hu.1.le hne.symm
    obtain ⟨hIoo_u, hx_u⟩ := hafter u hu_icc
    exact hbulk Q₁ u hIoo_u (hx_u hgt) (hf₁ u hu_icc)
  have hint_tot0 : IntervalIntegrable
      (fun u ↦ (2 * Complex.I * φ' u) • Ψ (slicePath x₀ j k u) t +
        φ u • gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t)
      MeasureTheory.volume (-R) 0 := hint₀.congr_ae hint_ae0.symm
  have hint_tot1 : IntervalIntegrable
      (fun u ↦ (2 * Complex.I * φ' u) • Ψ (slicePath x₀ j k u) t +
        φ u • gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t)
      MeasureTheory.volume 0 R := hint₁.congr_ae hint_ae1.symm
  have hI0_eq : (∫ u in (-R)..0, (2 * Complex.I * φ' u) • Ψ (slicePath x₀ j k u) t +
      φ u • gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t) =
      (2 * Complex.I) • (φ 0 • v_before) := by
    rw [intervalIntegral.integral_congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp hint_ae0)]
    have hderiv0 : ∀ u ∈ Set.uIcc (-R) 0, HasDerivAt (fun v ↦ (2 * Complex.I) • (φ v • F₀ v))
        ((2 * Complex.I) • (φ u • F₀' u + φ' u • F₀ u)) u := fun u hu ↦
      ((hφ u (hI0 (huIcc0 ▸ hu))).smul (hF₀_deriv u hu)).const_smul (2 * Complex.I)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv0 hint₀, hφ_L, zero_smul, smul_zero,
      sub_zero]
    simp [F₀, slicePath_zero, v_before]
  have hI1_eq : (∫ u in 0..R, (2 * Complex.I * φ' u) • Ψ (slicePath x₀ j k u) t +
      φ u • gnNonTransverseKinetic χ Ψ j k (slicePath x₀ j k u) t) =
      -((2 * Complex.I) • (φ 0 • v_after)) := by
    rw [intervalIntegral.integral_congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp hint_ae1)]
    have hderiv1 : ∀ u ∈ Set.uIcc 0 R, HasDerivAt (fun v ↦ (2 * Complex.I) • (φ v • F₁ v))
        ((2 * Complex.I) • (φ u • F₁' u + φ' u • F₁ u)) u := fun u hu ↦
      ((hφ u (hI1 (huIcc1 ▸ hu))).smul (hF₁_deriv u hu)).const_smul (2 * Complex.I)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1 hint₁, hφ_R, zero_smul, smul_zero,
      zero_sub]
    simp [F₁, slicePath_zero, v_after]
  have hΨ₀ : Ψ x₀ t = (1 / 2 : ℂ) • (v_before + v_after) :=
    nParticleAnsatz_at_simple_collision f N_L t x₀ Q₀ s hIoo₀ hcol hstrict
  rw [distributionalTDSEPairing,
    ← intervalIntegral.integral_add_adjacent_intervals hint_tot0 hint_tot1,
    hI0_eq, hI1_eq]
  change (2 * Complex.I) • (φ 0 • v_before) + -((2 * Complex.I) • (φ 0 • v_after)) +
      φ 0 • ((2 * g t) • pauliDotOp j k (Ψ x₀ t)) = _
  have h1 : (2 * Complex.I) • (φ 0 • v_before) + -((2 * Complex.I) • (φ 0 • v_after)) =
      φ 0 • ((-2 * Complex.I) • (v_after - v_before)) := by
    rw [smul_sub]; simp only [smul_smul]; ext x; simp; ring
  rw [h1, hΨ₀, nParticleJumpResidual_def, ← smul_add]

/-- **Weak-form distributional TDSE equivalence (`eq:Hamiltonian`, `eq:senp`)**: under the slice
regularity hypotheses, the distributional TDSE pairing vanishes for all smooth test functions
`φ` supported in `[-R, R]` iff `nParticleJumpResidual 2 (g t) j k v_before v_after = 0` iff
`v_after = gnSMatrix g zR zL j k v_before` (away from poles of `gnSMatrix`). -/
theorem nParticleAnsatz_distributional_tdse_iff {N : ℕ}
    (g : ℝ → ℂ) (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N)
    (N_L : ℕ) {L : ℝ} (x₀ : Fin N → ℝ) (Q₀ : Equiv.Perm (Fin N)) (s : Fin (N - 1))
    (t R : ℝ) (hR : 0 < R)
    (hj : N_L ≤ (Q₀ ⟨s.1, by omega⟩).1) (hk : (Q₀ ⟨s.1 + 1, by omega⟩).1 < N_L)
    (hIoo₀ : ∀ m : Fin N, 0 < x₀ m ∧ x₀ m < L)
    (hcol : x₀ (Q₀ ⟨s.1, by omega⟩) = x₀ (Q₀ ⟨s.1 + 1, by omega⟩))
    (hstrict : ∀ k : Fin (N - 1), k ≠ s →
      x₀ (Q₀ ⟨k.1, by omega⟩) < x₀ (Q₀ ⟨k.1 + 1, by omega⟩))
    (hbefore : ∀ u ∈ Set.Icc (-R) 0,
      (∀ m : Fin N, 0 < slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u m ∧
        slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u m < L) ∧
      (u < 0 → ∀ a b : Fin N, a < b →
        slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u (Q₀ a) <
          slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u (Q₀ b)))
    (hafter : ∀ u ∈ Set.Icc 0 R,
      (∀ m : Fin N, 0 < slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u m ∧
        slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u m < L) ∧
      (0 < u → ∀ a b : Fin N, a < b →
        slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u
          ((Q₀ * Equiv.swap (⟨s.1, by omega⟩ : Fin N) ⟨s.1 + 1, by omega⟩) a) <
        slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u
          ((Q₀ * Equiv.swap (⟨s.1, by omega⟩ : Fin N) ⟨s.1 + 1, by omega⟩) b)))
    (hf₀ : ∀ u ∈ Set.Icc (-R) 0, DifferentiableAt ℝ (f Q₀)
      (lightConeVec N_L N (slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u) t))
    (hf₀' : ContinuousOn (fun u ↦ fderiv ℝ (f Q₀)
      (lightConeVec N_L N (slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u) t))
      (Set.Icc (-R) 0))
    (hf₁ : ∀ u ∈ Set.Icc 0 R, DifferentiableAt ℝ
      (f (Q₀ * Equiv.swap (⟨s.1, by omega⟩ : Fin N) ⟨s.1 + 1, by omega⟩))
      (lightConeVec N_L N (slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u) t))
    (hf₁' : ContinuousOn (fun u ↦ fderiv ℝ
      (f (Q₀ * Equiv.swap (⟨s.1, by omega⟩ : Fin N) ⟨s.1 + 1, by omega⟩))
      (lightConeVec N_L N (slicePath x₀ (Q₀ ⟨s.1, by omega⟩) (Q₀ ⟨s.1 + 1, by omega⟩) u) t))
      (Set.Icc 0 R))
    (hg0 : g t ≠ 0) (hg1 : 2 + Complex.I * g t ≠ 0)
    (hg2 : 2 - 3 * Complex.I * g t ≠ 0) (hg3 : 2 - Complex.I * g t ≠ 0) :
    let s0 : Fin N := ⟨s.1, by omega⟩
    let s1 : Fin N := ⟨s.1 + 1, by omega⟩
    let j := Q₀ s0
    let k := Q₀ s1
    let Q₁ := Q₀ * Equiv.swap s0 s1
    let v_before := f Q₀ (lightConeVec N_L N x₀ t)
    let v_after := f Q₁ (lightConeVec N_L N x₀ t)
    (∀ φ φ' : ℝ → ℂ, (∀ u ∈ Set.Icc (-R) R, HasDerivAt φ (φ' u) u) →
      ContinuousOn φ' (Set.Icc (-R) R) → φ (-R) = 0 → φ R = 0 →
      distributionalTDSEPairing g (nParticleAnsatz f N_L L) (chiralityOf N_L N)
        x₀ j k t R φ φ' = 0) ↔
      v_after = gnSMatrix g (lightConeR (x₀ j) t) (lightConeL (x₀ k) t) j k v_before := by
  intro s0 s1 j k Q₁ v_before v_after
  have hjk : j ≠ k := Q₀.injective.ne (by dsimp [s0, s1]; simp [Fin.ext_iff])
  have hgt_arg : (lightConeL (x₀ k) t - lightConeR (x₀ j) t) / 2 = t := by
    rw [lightConeL_apply, lightConeR_apply, hcol]; ring
  rw [← hgt_arg] at hg0 hg1 hg2 hg3
  rw [← nParticleJumpResidual_two_iff_gnSMatrix hjk hg0 hg1 hg2 hg3 v_before v_after, hgt_arg]
  refine ⟨fun h ↦ ?_, fun h φ φ' hφ hφ' hL hR' ↦ ?_⟩
  · let φ₀ : ℝ → ℂ := fun u ↦ ((R ^ 2 - u ^ 2 : ℝ) : ℂ)
    let φ₀' : ℝ → ℂ := fun u ↦ ((-2 * u : ℝ) : ℂ)
    have hφ₀_deriv : ∀ u ∈ Set.Icc (-R) R, HasDerivAt φ₀ (φ₀' u) u := fun u _ ↦ by
      have hd : HasDerivAt (fun v : ℝ ↦ R ^ 2 - v ^ 2) (-2 * u) u := by
        simpa [zero_sub] using (hasDerivAt_const u (R ^ 2)).fun_sub
          (((hasDerivAt_id u).fun_pow 2).congr_deriv (by dsimp; ring))
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hd
    have hφ₀'_cont : ContinuousOn φ₀' (Set.Icc (-R) R) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn
    have hφ₀_L : φ₀ (-R) = 0 := by simp [φ₀]
    have hφ₀_R : φ₀ R = 0 := by simp [φ₀]
    have hev := h φ₀ φ₀' hφ₀_deriv hφ₀'_cont hφ₀_L hφ₀_R
    rw [nParticleAnsatz_distributional_jump_eq g f N_L x₀ Q₀ s t R hR hj hk hIoo₀ hcol hstrict
      hbefore hafter hf₀ hf₀' hf₁ hf₁' φ₀ φ₀' hφ₀_deriv hφ₀'_cont hφ₀_L hφ₀_R] at hev
    have hnz : φ₀ 0 ≠ 0 := by simp [φ₀, Complex.ofReal_eq_zero, hR.ne']
    exact (smul_eq_zero.mp hev).resolve_left hnz
  · rw [nParticleAnsatz_distributional_jump_eq g f N_L x₀ Q₀ s t R hR hj hk hIoo₀ hcol hstrict
      hbefore hafter hf₀ hf₀' hf₁ hf₁' φ φ' hφ hφ' hL hR', h, smul_zero]

/-- Unconditional non-degenerate witness for `nParticleAnsatz_distributional_tdse_iff` and
`nParticleAnsatz_at_simple_collision` on $N = 2, N_L = 1, L = 1, g \equiv -2$ at the collision
point $x_0 = (1/2, 1/2)$. -/
theorem nParticleAnsatz_distributional_tdse_witness :
    let g : ℝ → ℂ := fun _ ↦ -2
    let f : Equiv.Perm (Fin 2) → (Fin 2 → ℝ) → QubitSpace 2 := fun Q _ ↦
      (if Q = Equiv.swap 0 1 then (1 : ℂ) else Complex.I) • ket (fun _ ↦ false)
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let Q₀ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let R : ℝ := 1 / 4
    nParticleAnsatz f 1 1 x₀ 0 = ((1 + Complex.I) / 2 : ℂ) • ket (fun _ ↦ false) ∧
    (∀ x : Fin 2 → ℝ, (∀ j, 0 < x j ∧ x j < 1) → Function.Injective x →
      gnKineticAction (chiralityOf 1 2) (nParticleAnsatz f 1 1) x 0 = 0) ∧
    (∀ φ φ' : ℝ → ℂ, (∀ u ∈ Set.Icc (-R) R, HasDerivAt φ (φ' u) u) →
      ContinuousOn φ' (Set.Icc (-R) R) → φ (-R) = 0 → φ R = 0 →
      distributionalTDSEPairing g (nParticleAnsatz f 1 1) (chiralityOf 1 2)
        x₀ 1 0 0 R φ φ' = 0) ∧
    nParticleJumpResidual 1 (g 0) 1 0 (f Q₀ (lightConeVec 1 2 x₀ 0))
      (f (Q₀ * Equiv.swap 0 1) (lightConeVec 1 2 x₀ 0)) ≠ 0 := by
  intro g f x₀ Q₀ R
  have hIoo₀ : ∀ m : Fin 2, 0 < x₀ m ∧ x₀ m < 1 := fun m ↦ by simp [x₀]; norm_num
  have hcol : x₀ (Q₀ ⟨(0 : Fin 1).1, by omega⟩) = x₀ (Q₀ ⟨(0 : Fin 1).1 + 1, by omega⟩) := by
    simp [x₀]
  have hstrict : ∀ k : Fin 1, k ≠ 0 →
      x₀ (Q₀ ⟨k.1, by omega⟩) < x₀ (Q₀ ⟨k.1 + 1, by omega⟩) := fun k hk ↦
    absurd (Fin.ext (by omega)) hk
  have hcol_val : nParticleAnsatz f 1 1 x₀ 0 =
      ((1 + Complex.I) / 2 : ℂ) • ket (fun _ ↦ false) := by
    have hmid := nParticleAnsatz_at_simple_collision f 1 0 x₀ Q₀ 0 hIoo₀ hcol hstrict
    have hQ1 : Q₀ * Equiv.swap (⟨(0 : Fin 1).1, by omega⟩ : Fin 2)
        ⟨(0 : Fin 1).1 + 1, by omega⟩ = 1 := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    rw [hmid, hQ1]; dsimp only [f, Q₀]
    simp only [↓reduceIte, hne, one_smul, smul_add, smul_smul, ← add_smul]
    congr 1; ring
  have hkin : ∀ x : Fin 2 → ℝ, (∀ j, 0 < x j ∧ x j < 1) → Function.Injective x →
      gnKineticAction (chiralityOf 1 2) (nParticleAnsatz f 1 1) x 0 = 0 := by
    intro x hIoo hx
    rcases lt_or_gt_of_ne (hx.ne (by decide : (0 : Fin 2) ≠ 1)) with hlt | hgt
    · exact gnKineticAction_nParticleAnsatz_eq_zero f 1 (Q := 1) hIoo
        (fun j k hjk ↦ by
          fin_cases j <;> fin_cases k <;>
            first | exact absurd hjk (by decide) | exact hlt)
        (differentiableAt_const _)
    · exact gnKineticAction_nParticleAnsatz_eq_zero f 1 (Q := Q₀) hIoo
        (fun j k hjk ↦ by
          fin_cases j <;> fin_cases k <;>
            first | exact absurd hjk (by decide) | exact hgt)
        (differentiableAt_const _)
  have hS : f (Q₀ * Equiv.swap 0 1) (lightConeVec 1 2 x₀ 0) =
      gnSMatrix g (lightConeR (x₀ 1) 0) (lightConeL (x₀ 0) 0) 1 0
        (f Q₀ (lightConeVec 1 2 x₀ 0)) := by
    have hQ1 : Q₀ * Equiv.swap (0 : Fin 2) 1 = 1 := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    have hpf : gnPhaseFactor g (lightConeL (x₀ 0) 0 - lightConeR (x₀ 1) 0) = Complex.I := by
      simp only [gnPhaseFactor_def, g]
      rw [div_eq_iff (by intro e; have := congrArg Complex.re e; simp at this; norm_num at this)]
      ring_nf; rw [Complex.I_sq]; ring
    have hcp : gnCouplingParam g (lightConeL (x₀ 0) 0 - lightConeR (x₀ 1) 0) = 1 / 2 := by
      simp only [gnCouplingParam_def, g]; norm_num
    have hden : Complex.I * (1 / 2 : ℂ) + 1 ≠ 0 := by
      intro e; have := congrArg Complex.re e; simp at this
    have hsw : siteSwapOp (1 : Fin 2) 0 (ket (fun _ : Fin 2 ↦ false)) =
        ket (fun _ : Fin 2 ↦ false) := by
      rw [siteSwapOp_ket]; congr 1; ext _; simp [bitSwap_apply]
    rw [hQ1]; dsimp only [f, Q₀]
    simp only [↓reduceIte, hne, one_smul, gnSMatrix_def, hpf, hcp, LinearMap.smul_apply,
      LinearMap.add_apply, Module.End.one_eq_id, LinearMap.id_apply, hsw]
    conv_rhs => rhs; rhs; rhs; rw [← one_smul ℂ (ket fun _ : Fin 2 ↦ false)]
    rw [← add_smul, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hden, mul_one]
  have hbefore : ∀ u ∈ Set.Icc (-R) 0,
      (∀ m : Fin 2, 0 < slicePath x₀ 1 0 u m ∧ slicePath x₀ 1 0 u m < 1) ∧
      (u < 0 → ∀ a b : Fin 2, a < b → slicePath x₀ 1 0 u (Q₀ a) < slicePath x₀ 1 0 u (Q₀ b)) :=
    fun u hu ↦ by
      rw [Set.mem_Icc] at hu
      refine ⟨fun m ↦ ?_, fun hu0 a b hab ↦ ?_⟩
      · fin_cases m <;> dsimp
        · rw [slicePath_apply_right]; simp only [x₀, R] at hu ⊢; constructor <;> linarith
        · rw [slicePath_apply_left (by decide : (1 : Fin 2) ≠ 0)]
          simp only [x₀, R] at hu ⊢; constructor <;> linarith
      · fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) |
            (change slicePath x₀ 1 0 u 1 < slicePath x₀ 1 0 u 0;
             rw [slicePath_apply_left (by decide : (1 : Fin 2) ≠ 0), slicePath_apply_right];
             simp only [x₀]; linarith)
  have hafter : ∀ u ∈ Set.Icc 0 R,
      (∀ m : Fin 2, 0 < slicePath x₀ 1 0 u m ∧ slicePath x₀ 1 0 u m < 1) ∧
      (0 < u → ∀ a b : Fin 2, a < b →
        slicePath x₀ 1 0 u ((Q₀ * Equiv.swap (0 : Fin 2) 1) a) <
          slicePath x₀ 1 0 u ((Q₀ * Equiv.swap (0 : Fin 2) 1) b)) :=
    fun u hu ↦ by
      rw [Set.mem_Icc] at hu
      refine ⟨fun m ↦ ?_, fun hu0 a b hab ↦ ?_⟩
      · fin_cases m <;> dsimp
        · rw [slicePath_apply_right]; simp only [x₀, R] at hu ⊢; constructor <;> linarith
        · rw [slicePath_apply_left (by decide : (1 : Fin 2) ≠ 0)]
          simp only [x₀, R] at hu ⊢; constructor <;> linarith
      · have hQ1 : Q₀ * Equiv.swap (0 : Fin 2) 1 = 1 := by decide
        rw [hQ1]
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) |
            (change slicePath x₀ 1 0 u 0 < slicePath x₀ 1 0 u 1;
             rw [slicePath_apply_left (by decide : (1 : Fin 2) ≠ 0), slicePath_apply_right];
             simp only [x₀]; linarith)
  have htdse : ∀ φ φ' : ℝ → ℂ, (∀ u ∈ Set.Icc (-R) R, HasDerivAt φ (φ' u) u) →
      ContinuousOn φ' (Set.Icc (-R) R) → φ (-R) = 0 → φ R = 0 →
      distributionalTDSEPairing g (nParticleAnsatz f 1 1) (chiralityOf 1 2)
        x₀ 1 0 0 R φ φ' = 0 := by
    refine (nParticleAnsatz_distributional_tdse_iff g f 1 x₀ Q₀ 0 0 R (by norm_num [R])
      (by decide) (by decide) hIoo₀ hcol hstrict hbefore hafter
      (fun _ _ ↦ differentiableAt_const _)
      (continuousOn_const.congr fun _ _ ↦ by dsimp only [f]; exact fderiv_const_apply _)
      (fun _ _ ↦ differentiableAt_const _)
      (continuousOn_const.congr fun _ _ ↦ by dsimp only [f]; exact fderiv_const_apply _)
      (by norm_num [g])
      (fun e ↦ by have := congrArg Complex.re e; simp [g] at this)
      (fun e ↦ by have := congrArg Complex.re e; simp [g] at this)
      (fun e ↦ by have := congrArg Complex.re e; simp [g] at this)).mpr ?_
    simpa [Q₀] using hS
  have hlit : nParticleJumpResidual 1 (g 0) 1 0 (f Q₀ (lightConeVec 1 2 x₀ 0))
      (f (Q₀ * Equiv.swap 0 1) (lightConeVec 1 2 x₀ 0)) ≠ 0 := by
    have hQ1 : Q₀ * Equiv.swap (0 : Fin 2) 1 = 1 := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    have hsw : siteSwapOp (1 : Fin 2) 0 (ket (fun _ : Fin 2 ↦ false)) =
        ket (fun _ : Fin 2 ↦ false) := by
      rw [siteSwapOp_ket]; congr 1; ext _; simp [bitSwap_apply]
    have hpd : pauliDotOp (1 : Fin 2) 0 (ket (fun _ : Fin 2 ↦ false)) =
        ket (fun _ : Fin 2 ↦ false) := by
      rw [pauliDotOp_eq_two_smul_siteSwapOp_sub_one (by decide : (1 : Fin 2) ≠ 0)]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id,
        LinearMap.id_apply, hsw]
      rw [two_smul]; abel
    intro h0
    have hpt := congrArg (fun ψ : QubitSpace 2 ↦ ψ.ofLp (fun _ ↦ false)) h0
    rw [nParticleJumpResidual_def, hQ1] at hpt
    dsimp only [f, Q₀, g] at hpt
    simp only [↓reduceIte, hne, one_smul, one_mul, map_smul, map_add, hpd, WithLp.ofLp_add,
      WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ket_apply, WithLp.ofLp_zero, Pi.zero_apply] at hpt
    have hre := congrArg Complex.re hpt
    simp at hre
    linarith
  exact ⟨hcol_val, hkin, htdse, hlit⟩

end DistributionalTDSE

attribute [nolint defsWithUnderscore] slicePath gnNonTransverseKinetic distributionalTDSEPairing

end Papers.arxiv_2510_14764

end
