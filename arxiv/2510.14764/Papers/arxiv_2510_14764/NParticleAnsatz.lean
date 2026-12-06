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
public import Papers.arxiv_2510_14764.OneTwoThreeParticle

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# N-Particle Wavefunction Ansatz, Yang-Baxter Algebra, and Transport Compatibility

Formalization of Section 2.4 (`arXiv:2510.14764v1`, lines 323-376) and the $N$-particle
distributional jump relations (`eq:se3p` L252, `eq:senp` L331) under standard Lean axioms.

## Main declarations

- Ansatz & free kinetic equation (`eq:npwf2` L336-L339, `eq:senp` L331): `lightConeVec`,
  `chamberIndicator`, `nParticleAnsatz`, `nParticleAnsatz_eq_of_chamber`,
  `gnKineticAction_nParticleAnsatz_eq_zero`.
- Distributional $\delta$-jump relations (`eq:se3p` L252, `eq:senp` L331):
  `nParticleJumpResidual`, `nParticleJumpResidual_two_iff_gnSMatrix`,
  `threeParticleJumpEq_literal_counterexample`, `nParticleJumpEq_literal_counterexample`.
- Pairwise $S$-matrices & Yang-Baxter algebra (`eq:rel1N`-`eq:rel3N` L341-L350,
  `eq:YBn1`-`eq:YBn3` L353-L359): `nSMatrix`, `NParticleRel`, `nSMatrix_mul_swap`,
  `nSMatrix_yangBaxter_RLL`, `nSMatrix_yangBaxter_RRL`, `sameChiralitySMatrix_yangBaxter`,
  `nSMatrix_yangBaxter_RRR`, `nSMatrix_yangBaxter_LLL`, `nSMatrix_yangBaxter`.
- PBC & transport operators (`eq:nppbc` L361, `eq:diffeq1` L365, `eq:diffeq2` L369,
  `eq:transportop` L373): `NParticlePBC`, `nTransportOp`, `nParticle_diffEq`, `nTransportOp_comm`.

## Source correspondence & formalization notes

- `arXivversion.tex` (`arXiv:2510.14764v1`): Section 2.3
  (`eq:se3p` L252) and Section 2.4 (L323-L376). Note on `eq:se3p` and `eq:senp`: the printed
  coupling `+ g(t)` (vs. `+ 2 g(t)` from `eq:Hamiltonian`, `eq:smatlr`) fails on chiral plane
  waves (`threeParticleJumpEq_literal_counterexample`, `nParticleJumpEq_literal_counterexample`)
  and is repaired in `nParticleJumpResidual_two_iff_gnSMatrix`.
-/

public section

namespace Papers.arxiv_2510_14764

open QuantumInformation XXXSpinChain
open scoped BigOperators Topology

section NParticleAnsatzAndKinetic

/-- Light-cone coordinate vector $(\bar{z}_1, \dots, \bar{z}_{N_L}, z_{N_L+1}, \dots, z_N)$ in
the canonical $(N_L, N - N_L)$ chirality sector (`arXiv:2510.14764v1`, L337-L339). -/
def lightConeVec (N_L N : ℕ) (x : Fin N → ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  if j.1 < N_L then lightConeL (x j) t else lightConeR (x j) t

lemma lightConeVec_def (N_L N : ℕ) (x : Fin N → ℝ) (t : ℝ) :
    lightConeVec N_L N x t = fun j ↦
      if j.1 < N_L then lightConeL (x j) t else lightConeR (x j) t := by rfl

@[simp] lemma lightConeVec_apply (N_L N : ℕ) (x : Fin N → ℝ) (t : ℝ) (j : Fin N) :
    lightConeVec N_L N x t j =
      if j.1 < N_L then lightConeL (x j) t else lightConeR (x j) t := by rfl

/-- Ordered spatial chamber indicator $\theta(\{x_{Q(j)}\})$ (`eq:npwf2`, L337-L339). -/
noncomputable def chamberIndicator {N : ℕ} (Q : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : ℝ :=
  ∏ k : Fin (N - 1), heaviside (x (Q ⟨k.1 + 1, by omega⟩) - x (Q ⟨k.1, by omega⟩))

lemma chamberIndicator_def {N : ℕ} (Q : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    chamberIndicator Q x =
      ∏ k : Fin (N - 1), heaviside (x (Q ⟨k.1 + 1, by omega⟩) - x (Q ⟨k.1, by omega⟩)) := by rfl

/-- $N$-particle Gross-Neveu wavefunction ansatz (`eq:npwf2`, L336-L339). -/
noncomputable def nParticleAnsatz {N : ℕ}
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N)
    (N_L : ℕ) (L : ℝ) (x : Fin N → ℝ) (t : ℝ) : QubitSpace N :=
  (∏ j : Fin N, intervalCutoff L (x j)) •
    ∑ Q : Equiv.Perm (Fin N), chamberIndicator Q x • f Q (lightConeVec N_L N x t)

lemma nParticleAnsatz_def {N : ℕ}
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N)
    (N_L : ℕ) (L : ℝ) (x : Fin N → ℝ) (t : ℝ) :
    nParticleAnsatz f N_L L x t = (∏ j : Fin N, intervalCutoff L (x j)) •
      ∑ Q : Equiv.Perm (Fin N), chamberIndicator Q x • f Q (lightConeVec N_L N x t) := by rfl

private lemma perm_eq_one_of_adj {N : ℕ} (P : Equiv.Perm (Fin N))
    (hadj : ∀ k : Fin (N - 1), P ⟨k.1, by omega⟩ < P ⟨k.1 + 1, by omega⟩) : P = 1 := by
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
  ext i
  have himg : Finset.image P (Finset.Iio i) = Finset.Iio (P i) := by
    ext y; simp only [Finset.mem_image, Finset.mem_Iio]
    refine ⟨fun ⟨a, ha, e⟩ ↦ e ▸ hmono a i ha, fun hy ↦ ⟨P.symm y, ?_, P.apply_symm_apply y⟩⟩
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
    · exact hy.ne (by simpa using congrArg P heq.symm)
    · exact hy.not_gt (by simpa using hmono i (P.symm y) hgt)
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ P.injective, Fin.card_Iio, Fin.card_Iio] at hcard
  exact hcard.symm

/-- In the strict chamber $x_{Q(0)} < \dots < x_{Q(N-1)}$, `chamberIndicator Q x = 1`. -/
theorem chamberIndicator_eq_one_of_ordered {N : ℕ} {Q : Equiv.Perm (Fin N)} {x : Fin N → ℝ}
    (hx : ∀ j k : Fin N, j < k → x (Q j) < x (Q k)) : chamberIndicator Q x = 1 := by
  rw [chamberIndicator_def]
  exact Finset.prod_eq_one fun k _ ↦ heaviside_pos (sub_pos.mpr (hx _ _ (by simp)))

/-- In the strict chamber $x_{Q(0)} < \dots < x_{Q(N-1)}$, every $Q' \ne Q$ has indicator $0$. -/
theorem chamberIndicator_eq_zero_of_ne {N : ℕ} {Q Q' : Equiv.Perm (Fin N)} {x : Fin N → ℝ}
    (hx : ∀ j k : Fin N, j < k → x (Q j) < x (Q k)) (hne : Q' ≠ Q) :
    chamberIndicator Q' x = 0 := by
  let P : Equiv.Perm (Fin N) := Q⁻¹ * Q'
  have hP : P ≠ 1 := fun h ↦ hne (by simpa [P] using congrArg (Q * ·) h)
  have hnot : ¬ ∀ k : Fin (N - 1), P ⟨k.1, by omega⟩ < P ⟨k.1 + 1, by omega⟩ :=
    fun hadj ↦ hP (perm_eq_one_of_adj P hadj)
  push Not at hnot; obtain ⟨k, hk⟩ := hnot
  have hklt : P ⟨k.1 + 1, by omega⟩ < P ⟨k.1, by omega⟩ :=
    lt_of_le_of_ne hk fun heq ↦ by have := congrArg Fin.val (P.injective heq); simp at this
  have hxlt : x (Q' ⟨k.1 + 1, by omega⟩) < x (Q' ⟨k.1, by omega⟩) := by
    simp only [show ∀ i : Fin N, Q' i = Q (P i) from fun i ↦ by simp [P, Equiv.Perm.mul_apply]]
    exact hx _ _ hklt
  rw [chamberIndicator_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (heaviside_neg (sub_neg.mpr hxlt))

/-- Chamber reduction of `nParticleAnsatz` (`eq:npwf2`) inside $(0, L)^N$. -/
theorem nParticleAnsatz_eq_of_chamber {N : ℕ}
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N)
    (N_L : ℕ) {L : ℝ} {x : Fin N → ℝ} (t : ℝ) {Q : Equiv.Perm (Fin N)}
    (hIoo : ∀ j : Fin N, 0 < x j ∧ x j < L)
    (hx : ∀ j k : Fin N, j < k → x (Q j) < x (Q k)) :
    nParticleAnsatz f N_L L x t = f Q (lightConeVec N_L N x t) := by
  rw [nParticleAnsatz_def,
    Finset.prod_eq_one (fun j _ ↦ intervalCutoff_eq_one (hIoo j).1 (hIoo j).2),
    one_smul, Finset.sum_eq_single Q]
  · rw [chamberIndicator_eq_one_of_ordered hx, one_smul]
  · intro Q' _ hne; rw [chamberIndicator_eq_zero_of_ne hx hne, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ Q) hmem

private lemma isOpen_chamber {N : ℕ} (L : ℝ) (Q : Equiv.Perm (Fin N)) :
    IsOpen {x : Fin N → ℝ | (∀ j : Fin N, 0 < x j ∧ x j < L) ∧
      ∀ j k : Fin N, j < k → x (Q j) < x (Q k)} := by
  have h1 : IsOpen {x : Fin N → ℝ | ∀ j : Fin N, 0 < x j ∧ x j < L} := by
    rw [show {x : Fin N → ℝ | ∀ j : Fin N, 0 < x j ∧ x j < L} =
        ⋂ j : Fin N, (fun x : Fin N → ℝ ↦ x j) ⁻¹' Set.Ioo 0 L by ext; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (continuous_apply j)
  have h2 : IsOpen {x : Fin N → ℝ | ∀ j k : Fin N, j < k → x (Q j) < x (Q k)} := by
    rw [show {x : Fin N → ℝ | ∀ j k : Fin N, j < k → x (Q j) < x (Q k)} =
        ⋂ p : {p : Fin N × Fin N // p.1 < p.2}, {x | x (Q p.1.1) < x (Q p.1.2)} by ext; simp]
    exact isOpen_iInter_of_finite fun p ↦
      isOpen_lt (continuous_apply (Q p.1.1)) (continuous_apply (Q p.1.2))
  exact h1.inter h2

/-- Off collision hyperplanes inside $(0, L)^N$, `nParticleAnsatz` solves the free $N$-particle
Gross-Neveu kinetic equation (`eq:senp`, L331) for any differentiable chamber amplitude $f^Q$. -/
theorem gnKineticAction_nParticleAnsatz_eq_zero {N : ℕ}
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N)
    (N_L : ℕ) {L : ℝ} {x : Fin N → ℝ} {t : ℝ} {Q : Equiv.Perm (Fin N)}
    (hIoo : ∀ j : Fin N, 0 < x j ∧ x j < L)
    (hx : ∀ j k : Fin N, j < k → x (Q j) < x (Q k))
    (hf : DifferentiableAt ℝ (f Q) (lightConeVec N_L N x t)) :
    gnKineticAction (chiralityOf N_L N) (nParticleAnsatz f N_L L) x t = 0 := by
  let D := fderiv ℝ (f Q) (lightConeVec N_L N x t)
  have hF : HasFDerivAt (f Q) D (lightConeVec N_L N x t) := hf.hasFDerivAt
  have hdt_vec : HasDerivAt (fun s ↦ lightConeVec N_L N x s)
      (fun j ↦ -chiralitySign (chiralityOf N_L N j)) t := by
    rw [hasDerivAt_pi]; intro j; simp only [lightConeVec_apply, chiralityOf_def]; split_ifs
    · simpa [lightConeL_apply] using (hasDerivAt_id t).const_add (x j)
    · simpa [lightConeR_apply] using (hasDerivAt_id t).const_sub (x j)
  have hdt : deriv (fun s ↦ nParticleAnsatz f N_L L x s) t =
      D (fun j ↦ -chiralitySign (chiralityOf N_L N j)) := by
    rw [show (fun s ↦ nParticleAnsatz f N_L L x s) = fun s ↦ f Q (lightConeVec N_L N x s) from
      funext fun s ↦ nParticleAnsatz_eq_of_chamber f N_L s hIoo hx]
    exact (hF.comp_hasDerivAt t hdt_vec).deriv
  have hdx : ∀ j : Fin N,
      deriv (fun y ↦ nParticleAnsatz f N_L L (Function.update x j y) t) (x j) =
        D (Pi.single j (1 : ℝ)) := fun j ↦ by
    have hcont : ContinuousAt (fun y : ℝ ↦ Function.update x j y) (x j) :=
      continuousAt_pi.mpr fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self]; exact continuousAt_id
        · simp only [Function.update_of_ne hi]; exact continuousAt_const
    have hev : (fun y ↦ nParticleAnsatz f N_L L (Function.update x j y) t) =ᶠ[𝓝 (x j)]
        fun y ↦ f Q (lightConeVec N_L N (Function.update x j y) t) := by
      filter_upwards [hcont ((isOpen_chamber L Q).mem_nhds (by
        dsimp only; rw [Function.update_eq_self]; exact ⟨hIoo, hx⟩))] with y hy
      exact nParticleAnsatz_eq_of_chamber f N_L t hy.1 hy.2
    have hdx_vec : HasDerivAt (fun y ↦ lightConeVec N_L N (Function.update x j y) t)
        (Pi.single j (1 : ℝ)) (x j) := by
      rw [hasDerivAt_pi]; intro i; by_cases hi : i = j
      · subst hi; simp only [lightConeVec_apply, Function.update_self, Pi.single_eq_same]
        split_ifs
        · simpa [lightConeL_apply] using (hasDerivAt_id (x i)).add_const t
        · simpa [lightConeR_apply] using (hasDerivAt_id (x i)).sub_const t
      · simp only [lightConeVec_apply, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
        exact hasDerivAt_const (x j) _
    rw [hev.deriv_eq]
    have hF' : HasFDerivAt (f Q) D (lightConeVec N_L N (Function.update x j (x j)) t) := by
      rwa [Function.update_eq_self]
    exact (hF'.comp_hasDerivAt (x j) hdx_vec).deriv
  have hsumVec : (∑ j : Fin N, chiralitySign (chiralityOf N_L N j) • Pi.single j (1 : ℝ)) =
      -(fun j ↦ -chiralitySign (chiralityOf N_L N j)) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hreal : ∀ j : Fin N, (chiralitySign (chiralityOf N_L N j) : ℂ) • D (Pi.single j (1 : ℝ)) =
      D (chiralitySign (chiralityOf N_L N j) • Pi.single j (1 : ℝ)) := fun j ↦ by
    rw [map_smul]; exact (IsScalarTower.algebraMap_smul ℂ _ _).symm
  rw [gnKineticAction_def, hdt]; simp_rw [hdx, hreal, ← map_sum, hsumVec, map_neg]
  rw [add_neg_cancel, smul_zero]

end NParticleAnsatzAndKinetic

section NParticleSMatrices

/-- Unified $N$-particle pairwise $S$-matrix (`eq:rel1N`-`eq:rel3N`, L341-L350). -/
noncomputable def nSMatrix {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (z : Fin N → ℝ)
    (j k : Fin N) : Module.End ℂ (QubitSpace N) :=
  if N_L ≤ j.1 ∧ k.1 < N_L then gnSMatrix g (z j) (z k) j k
  else if j.1 < N_L ∧ N_L ≤ k.1 then gnSMatrixInv g (z j) (z k) j k
  else sameChiralitySMatrix α (z j) (z k) j k

lemma nSMatrix_def {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (z : Fin N → ℝ) (j k : Fin N) :
    nSMatrix g α N_L z j k =
      if N_L ≤ j.1 ∧ k.1 < N_L then gnSMatrix g (z j) (z k) j k
      else if j.1 < N_L ∧ N_L ≤ k.1 then gnSMatrixInv g (z j) (z k) j k
      else sameChiralitySMatrix α (z j) (z k) j k := by rfl

@[simp] theorem nSMatrix_of_right_left {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (z : Fin N → ℝ)
    {j k : Fin N} (hj : N_L ≤ j.1) (hk : k.1 < N_L) :
    nSMatrix g α N_L z j k = gnSMatrix g (z j) (z k) j k := by simp [nSMatrix_def, hj, hk]

@[simp] theorem nSMatrix_of_left_right {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (z : Fin N → ℝ)
    {j k : Fin N} (hj : j.1 < N_L) (hk : N_L ≤ k.1) :
    nSMatrix g α N_L z j k = gnSMatrixInv g (z j) (z k) j k := by
  simp [nSMatrix_def, Nat.not_le.mpr hj, hj, hk]

@[simp] theorem nSMatrix_of_left_left {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (z : Fin N → ℝ)
    {j k : Fin N} (hj : j.1 < N_L) (hk : k.1 < N_L) :
    nSMatrix g α N_L z j k = sameChiralitySMatrix α (z j) (z k) j k := by
  simp [nSMatrix_def, Nat.not_le.mpr hj, Nat.not_le.mpr hk]

@[simp] theorem nSMatrix_of_right_right {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (z : Fin N → ℝ)
    {j k : Fin N} (hj : N_L ≤ j.1) (hk : N_L ≤ k.1) :
    nSMatrix g α N_L z j k = sameChiralitySMatrix α (z j) (z k) j k := by
  simp [nSMatrix_def, Nat.not_lt.mpr hj, Nat.not_lt.mpr hk]

/-- Updating a coordinate distinct from `j` and `k` leaves `nSMatrix` unchanged. -/
theorem nSMatrix_update_of_ne {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (z : Fin N → ℝ)
    {m j k : Fin N} (hmj : m ≠ j) (hmk : m ≠ k) (v : ℝ) :
    nSMatrix g α N_L (Function.update z m v) j k = nSMatrix g α N_L z j k := by
  simp only [nSMatrix_def, Function.update_of_ne hmj.symm, Function.update_of_ne hmk.symm]

/-- Shifting `z k` by `+L` in `nSMatrix g α N_L · j k` equals shifting `z j` by `-L` when `j ≠ k`.
-/
theorem nSMatrix_update_add_eq_update_sub {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (L : ℝ)
    (z : Fin N → ℝ) {j k : Fin N} (hjk : j ≠ k) :
    nSMatrix g α N_L (Function.update z k (z k + L)) j k =
      nSMatrix g α N_L (Function.update z j (z j - L)) j k := by
  have h1 : z k + L - z j = z k - (z j - L) := by ring
  have h2 : z j - (z k + L) = z j - L - z k := by ring
  have h3 : ((z k + L : ℝ) : ℂ) - (z j : ℂ) = (z k : ℂ) - ((z j - L : ℝ) : ℂ) := by
    push_cast; ring
  simp only [nSMatrix_def, Function.update_self, Function.update_of_ne hjk,
    Function.update_of_ne hjk.symm]
  split_ifs <;> [simp only [gnSMatrix_def, h1]; simp only [gnSMatrixInv_def, h2];
    simp only [sameChiralitySMatrix_def, h3]]

private lemma gnSMatrix_eq_smul_xxxRPoly {N : ℕ} (g : ℝ → ℂ) (zR zL : ℝ) (j k : Fin N) :
    gnSMatrix g zR zL j k =
      (gnPhaseFactor g (zL - zR) * (Complex.I * gnCouplingParam g (zL - zR) + 1)⁻¹) •
        xxxRPoly (Complex.I * gnCouplingParam g (zL - zR)) (-1) j k := by
  rw [gnSMatrix_def, xxxRPoly_def, smul_smul]; simp [sub_neg_eq_add, one_smul]

private lemma gnSMatrixInv_eq_smul_xxxRPoly {N : ℕ} (g : ℝ → ℂ) (zL zR : ℝ) (j k : Fin N) :
    gnSMatrixInv g zL zR j k =
      ((gnPhaseFactor g (zL - zR))⁻¹ * (1 - Complex.I * gnCouplingParam g (zL - zR))⁻¹) •
        xxxRPoly (-Complex.I * gnCouplingParam g (zL - zR)) (-1) j k := by
  rw [gnSMatrixInv_def, xxxRPoly_def, smul_smul]; simp [sub_neg_eq_add, one_smul]

private lemma sameChiralitySMatrix_eq_smul_xxxRPoly {N : ℕ} (α : ℂ) (z₁ z₂ : ℝ)
    (j k : Fin N) :
    sameChiralitySMatrix α z₁ z₂ j k = (Complex.I * α * (z₂ - z₁ : ℂ) + 1)⁻¹ •
      xxxRPoly (Complex.I * α * (z₂ - z₁ : ℂ)) (-1) j k := by
  rw [sameChiralitySMatrix_def, xxxRPoly_def]; simp [sub_neg_eq_add, one_smul]

private lemma nSMatrix_eq_smul_xxxRPoly {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (z : Fin N → ℝ)
    (j k : Fin N) : ∃ s u : ℂ, nSMatrix g α N_L z j k = s • xxxRPoly u (-1) j k := by
  rw [nSMatrix_def]; split_ifs
  · exact ⟨_, _, gnSMatrix_eq_smul_xxxRPoly g (z j) (z k) j k⟩
  · exact ⟨_, _, gnSMatrixInv_eq_smul_xxxRPoly g (z j) (z k) j k⟩
  · exact ⟨_, _, sameChiralitySMatrix_eq_smul_xxxRPoly α (z j) (z k) j k⟩

/-- Pairwise $S$-matrices on disjoint particle pairs commute. -/
theorem nSMatrix_comm_disjoint {N : ℕ} (g₁ g₂ : ℝ → ℂ) (α₁ α₂ : ℂ) (N_L₁ N_L₂ : ℕ)
    (z₁ z₂ : Fin N → ℝ) {i j k l : Fin N}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    nSMatrix g₁ α₁ N_L₁ z₁ i j * nSMatrix g₂ α₂ N_L₂ z₂ k l =
      nSMatrix g₂ α₂ N_L₂ z₂ k l * nSMatrix g₁ α₁ N_L₁ z₁ i j := by
  obtain ⟨s₁, u₁, h₁⟩ := nSMatrix_eq_smul_xxxRPoly g₁ α₁ N_L₁ z₁ i j
  obtain ⟨s₂, u₂, h₂⟩ := nSMatrix_eq_smul_xxxRPoly g₂ α₂ N_L₂ z₂ k l
  rw [h₁, h₂, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    xxxRPoly_disjoint_comm u₁ u₂ (-1) (-1) hik hil hjk hjl, smul_comm]

/-- $N$-particle adjacent amplitude jump relations (`eq:rel1N`-`eq:rel3N`, L341-L350). -/
def NParticleRel {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ)
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N) : Prop :=
  ∀ (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N) (z : Fin N → ℝ),
    let j := Q s; let k := Q ⟨s.1 + 1, hs⟩
    f (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z = nSMatrix g α N_L z j k (f Q z)

lemma nParticleRel_def {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ)
    (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N) :
    NParticleRel g α N_L f ↔
      ∀ (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N) (z : Fin N → ℝ),
        f (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z =
          nSMatrix g α N_L z (Q s) (Q ⟨s.1 + 1, hs⟩) (f Q z) := Iff.rfl

/-- Pairwise involution / unitarity of `nSMatrix` under index swap away from poles. -/
theorem nSMatrix_mul_swap {N : ℕ} {g : ℝ → ℂ} {α : ℂ} {N_L : ℕ} {z : Fin N → ℝ} {j k : Fin N}
    (hω₁ : N_L ≤ j.1 → k.1 < N_L → gnPhaseFactor g (z k - z j) ≠ 0)
    (hd₁ : N_L ≤ j.1 → k.1 < N_L → Complex.I * gnCouplingParam g (z k - z j) + 1 ≠ 0)
    (hd₁' : N_L ≤ j.1 → k.1 < N_L → 1 - Complex.I * gnCouplingParam g (z k - z j) ≠ 0)
    (hω₂ : j.1 < N_L → N_L ≤ k.1 → gnPhaseFactor g (z j - z k) ≠ 0)
    (hd₂ : j.1 < N_L → N_L ≤ k.1 → Complex.I * gnCouplingParam g (z j - z k) + 1 ≠ 0)
    (hd₂' : j.1 < N_L → N_L ≤ k.1 → 1 - Complex.I * gnCouplingParam g (z j - z k) ≠ 0)
    (hs₁ : (j.1 < N_L ↔ k.1 < N_L) → Complex.I * α * (z k - z j : ℂ) + 1 ≠ 0)
    (hs₂ : (j.1 < N_L ↔ k.1 < N_L) → Complex.I * α * (z j - z k : ℂ) + 1 ≠ 0) :
    nSMatrix g α N_L z j k * nSMatrix g α N_L z k j = 1 := by
  by_cases hj : j.1 < N_L <;> by_cases hk : k.1 < N_L
  · rw [nSMatrix_of_left_left g α N_L z hj hk, nSMatrix_of_left_left g α N_L z hk hj,
      sameChiralitySMatrix_comm_indices α (z k) (z j) k j]
    exact sameChiralitySMatrix_mul_swap j k (hs₁ ⟨fun _ ↦ hk, fun _ ↦ hj⟩)
      (hs₂ ⟨fun _ ↦ hk, fun _ ↦ hj⟩)
  · have hk' := Nat.not_lt.mp hk
    rw [nSMatrix_of_left_right g α N_L z hj hk', nSMatrix_of_right_left g α N_L z hk' hj]
    exact (gnSMatrix_mul_gnSMatrixInv k j (hω₂ hj hk') (hd₂ hj hk') (hd₂' hj hk')).2
  · have hj' := Nat.not_lt.mp hj
    rw [nSMatrix_of_right_left g α N_L z hj' hk, nSMatrix_of_left_right g α N_L z hk hj']
    exact (gnSMatrix_mul_gnSMatrixInv j k (hω₁ hj' hk) (hd₁ hj' hk) (hd₁' hj' hk)).1
  · rw [nSMatrix_of_right_right g α N_L z (Nat.not_lt.mp hj) (Nat.not_lt.mp hk),
      nSMatrix_of_right_right g α N_L z (Nat.not_lt.mp hk) (Nat.not_lt.mp hj),
      sameChiralitySMatrix_comm_indices α (z k) (z j) k j]
    exact sameChiralitySMatrix_mul_swap j k (hs₁ ⟨fun h ↦ absurd h hj, fun h ↦ absurd h hk⟩)
      (hs₂ ⟨fun h ↦ absurd h hj, fun h ↦ absurd h hk⟩)

private lemma xxxRPoly_smul_yangBaxter {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u₁ u₂ u₃ s₁ s₂ s₃ : ℂ) (hu : u₁ + u₃ = u₂) :
    (s₁ • xxxRPoly u₁ (-1) i j) * (s₂ • xxxRPoly u₂ (-1) i k) * (s₃ • xxxRPoly u₃ (-1) j k) =
      (s₃ • xxxRPoly u₃ (-1) j k) * (s₂ • xxxRPoly u₂ (-1) i k) *
        (s₁ • xxxRPoly u₁ (-1) i j) := by
  have hu3 : u₃ = u₂ - u₁ := by linear_combination hu
  subst hu3; simp only [smul_mul_assoc, mul_smul_comm]
  rw [xxxRPoly_yangBaxter hij hik hjk u₁ u₂ (-1)]; simp only [smul_smul]; congr 1; ring

/-- Yang-Baxter equation for one right mover `i` and two left movers `j`, `k` (`eq:YBn1`, L353).
-/
theorem nSMatrix_yangBaxter_RLL {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {g : ℝ → ℂ} {α β : ℂ} {z : Fin N → ℝ}
    (hij' : gnCouplingParam g (z j - z i) = α * (z j - z i : ℂ) + β)
    (hik' : gnCouplingParam g (z k - z i) = α * (z k - z i : ℂ) + β) :
    gnSMatrix g (z i) (z j) i j * gnSMatrix g (z i) (z k) i k *
        sameChiralitySMatrix α (z j) (z k) j k =
      sameChiralitySMatrix α (z j) (z k) j k * gnSMatrix g (z i) (z k) i k *
        gnSMatrix g (z i) (z j) i j := by
  rw [gnSMatrix_eq_smul_xxxRPoly, gnSMatrix_eq_smul_xxxRPoly,
    sameChiralitySMatrix_eq_smul_xxxRPoly, hij', hik']
  exact xxxRPoly_smul_yangBaxter hij hik hjk _ _ _ _ _ _ (by ring)

/-- Yang-Baxter equation for two right movers `i`, `j` and one left mover `k` (`eq:YBn2`, L355).
-/
theorem nSMatrix_yangBaxter_RRL {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {g : ℝ → ℂ} {α β : ℂ} {z : Fin N → ℝ}
    (hjk' : gnCouplingParam g (z k - z j) = α * (z k - z j : ℂ) + β)
    (hik' : gnCouplingParam g (z k - z i) = α * (z k - z i : ℂ) + β) :
    gnSMatrix g (z j) (z k) j k * gnSMatrix g (z i) (z k) i k *
        sameChiralitySMatrix α (z i) (z j) i j =
      sameChiralitySMatrix α (z i) (z j) i j * gnSMatrix g (z i) (z k) i k *
        gnSMatrix g (z j) (z k) j k := by
  rw [gnSMatrix_comm_indices g (z j) (z k) j k, gnSMatrix_comm_indices g (z i) (z k) i k,
    sameChiralitySMatrix_comm_indices α (z i) (z j) i j, gnSMatrix_eq_smul_xxxRPoly,
    gnSMatrix_eq_smul_xxxRPoly, sameChiralitySMatrix_eq_smul_xxxRPoly, hjk', hik']
  exact xxxRPoly_smul_yangBaxter hjk.symm hik.symm hij.symm _ _ _ _ _ _ (by ring)

/-- Same-chirality Yang-Baxter equation (`eq:YBn3`, L358) for `RRR` and `LLL`. -/
theorem sameChiralitySMatrix_yangBaxter {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (α : ℂ) (z : Fin N → ℝ) :
    sameChiralitySMatrix α (z i) (z j) i j * sameChiralitySMatrix α (z i) (z k) i k *
        sameChiralitySMatrix α (z j) (z k) j k =
      sameChiralitySMatrix α (z j) (z k) j k * sameChiralitySMatrix α (z i) (z k) i k *
        sameChiralitySMatrix α (z i) (z j) i j := by
  simp only [sameChiralitySMatrix_eq_smul_xxxRPoly]
  exact xxxRPoly_smul_yangBaxter hij hik hjk _ _ _ _ _ _ (by ring)

/-- Three-right-mover Yang-Baxter equation on `nSMatrix` (`eq:YBn3`, L358). -/
theorem nSMatrix_yangBaxter_RRR {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (z : Fin N → ℝ)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : N_L ≤ i.1) (hj : N_L ≤ j.1) (hk : N_L ≤ k.1) :
    nSMatrix g α N_L z i j * nSMatrix g α N_L z i k * nSMatrix g α N_L z j k =
      nSMatrix g α N_L z j k * nSMatrix g α N_L z i k * nSMatrix g α N_L z i j := by
  simp only [nSMatrix_of_right_right g α N_L z hi hj, nSMatrix_of_right_right g α N_L z hi hk,
    nSMatrix_of_right_right g α N_L z hj hk]
  exact sameChiralitySMatrix_yangBaxter hij hik hjk α z

/-- Three-left-mover Yang-Baxter equation on `nSMatrix` (`eq:YBn3`, L359). -/
theorem nSMatrix_yangBaxter_LLL {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (z : Fin N → ℝ)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : i.1 < N_L) (hj : j.1 < N_L) (hk : k.1 < N_L) :
    nSMatrix g α N_L z i j * nSMatrix g α N_L z i k * nSMatrix g α N_L z j k =
      nSMatrix g α N_L z j k * nSMatrix g α N_L z i k * nSMatrix g α N_L z i j := by
  simp only [nSMatrix_of_left_left g α N_L z hi hj, nSMatrix_of_left_left g α N_L z hi hk,
    nSMatrix_of_left_left g α N_L z hj hk]
  exact sameChiralitySMatrix_yangBaxter hij hik hjk α z

/-- Unified $N$-particle Yang-Baxter equation for `nSMatrix` across all $8$ chirality
combinations whenever `gnCouplingParam g` is affine `α * x + β`. -/
theorem nSMatrix_yangBaxter {N : ℕ} (g : ℝ → ℂ) (α β : ℂ) (N_L : ℕ) (z : Fin N → ℝ)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (haff : ∀ x : ℝ, gnCouplingParam g x = α * (x : ℂ) + β) :
    nSMatrix g α N_L z i j * nSMatrix g α N_L z i k * nSMatrix g α N_L z j k =
      nSMatrix g α N_L z j k * nSMatrix g α N_L z i k * nSMatrix g α N_L z i j := by
  let u : Fin N → ℂ := fun a ↦
    if a.1 < N_L then Complex.I * (α * (z a : ℂ) + β) else Complex.I * α * (z a : ℂ)
  have hrep : ∀ a b : Fin N,
      ∃ s : ℂ, nSMatrix g α N_L z a b = s • xxxRPoly (u b - u a) (-1) a b := fun a b ↦ by
    by_cases ha : a.1 < N_L <;> by_cases hb : b.1 < N_L
    · rw [nSMatrix_of_left_left g α N_L z ha hb, sameChiralitySMatrix_eq_smul_xxxRPoly,
        show Complex.I * α * (z b - z a : ℂ) = u b - u a by
          dsimp [u]; simp only [ha, hb, ↓reduceIte]; ring]; exact ⟨_, rfl⟩
    · rw [nSMatrix_of_left_right g α N_L z ha (Nat.not_lt.mp hb),
        gnSMatrixInv_eq_smul_xxxRPoly, haff,
        show -Complex.I * (α * (z a - z b : ℝ) + β) = u b - u a by
          dsimp [u]; simp only [ha, hb, ↓reduceIte]; push_cast; ring]; exact ⟨_, rfl⟩
    · rw [nSMatrix_of_right_left g α N_L z (Nat.not_lt.mp ha) hb,
        gnSMatrix_eq_smul_xxxRPoly, haff,
        show Complex.I * (α * (z b - z a : ℝ) + β) = u b - u a by
          dsimp [u]; simp only [ha, hb, ↓reduceIte]; push_cast; ring]; exact ⟨_, rfl⟩
    · rw [nSMatrix_of_right_right g α N_L z (Nat.not_lt.mp ha) (Nat.not_lt.mp hb),
        sameChiralitySMatrix_eq_smul_xxxRPoly,
        show Complex.I * α * (z b - z a : ℂ) = u b - u a by
          dsimp [u]; simp only [ha, hb, ↓reduceIte]; ring]; exact ⟨_, rfl⟩
  obtain ⟨s₁₂, h₁₂⟩ := hrep i j; obtain ⟨s₁₃, h₁₃⟩ := hrep i k; obtain ⟨s₂₃, h₂₃⟩ := hrep j k
  rw [h₁₂, h₁₃, h₂₃]
  exact xxxRPoly_smul_yangBaxter hij hik hjk _ _ _ s₁₂ s₁₃ s₂₃ (by ring)

end NParticleSMatrices

section NParticlePBCAndTransport

/-- $N$-particle periodic boundary conditions (`eq:nppbc`, L361). -/
def NParticlePBC {N : ℕ} (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N) (L : ℝ) : Prop :=
  ∀ (hN : 0 < N) (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ),
    f Q z = f (Q * finRotate N) (Function.update z (Q ⟨0, hN⟩) (z (Q ⟨0, hN⟩) + L))

lemma nParticlePBC_def {N : ℕ} (f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N) (L : ℝ) :
    NParticlePBC f L ↔
      ∀ (hN : 0 < N) (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ),
        f Q z = f (Q * finRotate N) (Function.update z (Q ⟨0, hN⟩) (z (Q ⟨0, hN⟩) + L)) :=
  Iff.rfl

/-- Transport operator $Z_j$ carrying particle `j` around the periodic ring (`eq:diffeq2`, L369).
-/
noncomputable def nTransportOp {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (L : ℝ)
    (z : Fin N → ℝ) (j : Fin N) : Module.End ℂ (QubitSpace N) :=
  ((List.finRange N).drop (j.1 + 1)).foldl
      (fun T k ↦ T * nSMatrix g α N_L (Function.update z k (z k + L)) j k) 1 *
    ((List.finRange N).take j.1).foldl (fun T k ↦ T * nSMatrix g α N_L z j k) 1

lemma nTransportOp_def {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ) (L : ℝ)
    (z : Fin N → ℝ) (j : Fin N) :
    nTransportOp g α N_L L z j =
      ((List.finRange N).drop (j.1 + 1)).foldl
          (fun T k ↦ T * nSMatrix g α N_L (Function.update z k (z k + L)) j k) 1 *
        ((List.finRange N).take j.1).foldl (fun T k ↦ T * nSMatrix g α N_L z j k) 1 := by rfl

private lemma list_foldl_mul {α M : Type*} [Monoid M] (f : α → M) (l : List α) (x : M) :
    l.foldl (fun T y ↦ T * f y) x = x * l.foldl (fun T y ↦ T * f y) 1 := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, one_mul]; rw [ih (x * f a), ih (f a), mul_assoc]

private lemma list_foldl_cons_mul {α M : Type*} [Monoid M] (f : α → M) (a : α) (l : List α) :
    (a :: l).foldl (fun T y ↦ T * f y) 1 = f a * l.foldl (fun T y ↦ T * f y) 1 := by
  rw [List.foldl_cons, one_mul, list_foldl_mul]

private lemma list_foldl_append {α M : Type*} [Monoid M] (f : α → M) (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldl (fun T y ↦ T * f y) 1 =
      l₁.foldl (fun T y ↦ T * f y) 1 * l₂.foldl (fun T y ↦ T * f y) 1 := by
  rw [List.foldl_append, list_foldl_mul]

private lemma drop_finRange_succ {N n : ℕ} (hn : n < N) :
    (List.finRange N).drop n = ⟨n, hn⟩ :: (List.finRange N).drop (n + 1) := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
  cases i <;> simp [List.getElem_drop, List.getElem_finRange]; omega

private def shiftPosVal (m r k : ℕ) : ℕ :=
  if k = m then r
  else if m < k ∧ k ≤ r then k - 1
  else if r ≤ k ∧ k < m then k + 1
  else k

private def shiftPos {N : ℕ} (m r : Fin N) : Equiv.Perm (Fin N) where
  toFun k := ⟨shiftPosVal m.1 r.1 k.1, by dsimp [shiftPosVal]; split_ifs <;> omega⟩
  invFun k := ⟨shiftPosVal r.1 m.1 k.1, by dsimp [shiftPosVal]; split_ifs <;> omega⟩
  left_inv k := Fin.ext (by dsimp [shiftPosVal]; split_ifs <;> omega)
  right_inv k := Fin.ext (by dsimp [shiftPosVal]; split_ifs <;> omega)

private lemma shiftPos_apply_val {N : ℕ} (m r k : Fin N) :
    (shiftPos m r k).1 = shiftPosVal m.1 r.1 k.1 := rfl

private lemma shiftPos_mul_swap {N : ℕ} (m r : Fin N) (hm : m.1 + 1 < N) :
    shiftPos m r * Equiv.swap m ⟨m.1 + 1, hm⟩ = shiftPos ⟨m.1 + 1, hm⟩ r := by
  ext k; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, shiftPos_apply_val]
  by_cases h1 : k = m
  · subst h1; simp [shiftPosVal]; split_ifs <;> omega
  · by_cases h2 : k = ⟨m.1 + 1, hm⟩
    · subst h2; simp [h1, shiftPosVal]
    · have hk1 : k.1 ≠ m.1 := Fin.val_ne_of_ne h1
      have hk2 : k.1 ≠ m.1 + 1 := fun e ↦ h2 (Fin.ext e)
      simp only [h1, h2, ↓reduceIte, shiftPosVal]; split_ifs <;> omega

private lemma shiftPos_zero_mul_finRotate {N : ℕ} (hN : 0 < N) (r : Fin N) :
    shiftPos ⟨0, hN⟩ r * finRotate N = shiftPos ⟨N - 1, by omega⟩ r := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'; subst hn
  ext k; have hk := k.isLt; simp only [Equiv.Perm.mul_apply, finRotate_apply, shiftPos_apply_val]
  by_cases hkn : k.1 < n
  · have hv : (k + 1 : Fin n.succ).1 = k.1 + 1 := by
      rw [Fin.val_add, show (1 : Fin n.succ).1 = 1 % n.succ from rfl, Nat.add_mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    rw [hv]; dsimp [shiftPosVal]; split_ifs <;> omega
  · have hv : (k + 1 : Fin n.succ).1 = 0 := by
      rw [Fin.val_add, show (1 : Fin n.succ).1 = 1 % n.succ from rfl, Nat.add_mod_mod,
        show k.1 + 1 = n.succ by omega, Nat.mod_self]
    rw [hv]; dsimp [shiftPosVal]; split_ifs <;> omega

private def moveToPos {N : ℕ} (j m : Fin N) : Equiv.Perm (Fin N) :=
  Fin.revPerm * shiftPos m (Fin.rev j)

private lemma moveToPos_rev {N : ℕ} (j : Fin N) : moveToPos j (Fin.rev j) = Fin.revPerm := by
  rw [moveToPos, show shiftPos (Fin.rev j) (Fin.rev j) = 1 from by
    ext k; rw [shiftPos_apply_val, Equiv.Perm.coe_one, id_eq]; dsimp [shiftPosVal]
    split_ifs <;> omega, mul_one]

private lemma moveToPos_apply_self {N : ℕ} (j m : Fin N) : moveToPos j m m = j := by
  rw [moveToPos, Equiv.Perm.mul_apply, show shiftPos m (Fin.rev j) m = Fin.rev j from
    Fin.ext (by simp [shiftPos_apply_val, shiftPosVal])]
  simp [Fin.revPerm]

private lemma moveToPos_apply_succ_lt {N : ℕ} (j m : Fin N) (hm : m.1 + 1 < N)
    (hlt : m.1 < (Fin.rev j).1) : moveToPos j m ⟨m.1 + 1, hm⟩ = ⟨N - 1 - m.1, by omega⟩ := by
  have := j.isLt; have hrev := Fin.val_rev j
  have hs : shiftPos m (Fin.rev j) ⟨m.1 + 1, hm⟩ = m :=
    Fin.ext (by rw [shiftPos_apply_val]; dsimp [shiftPosVal]; split_ifs <;> omega)
  rw [moveToPos, Equiv.Perm.mul_apply, hs]; ext; simp [Fin.revPerm, Fin.val_rev]; omega

private lemma moveToPos_apply_succ_ge {N : ℕ} (j m : Fin N) (hm : m.1 + 1 < N)
    (hge : (Fin.rev j).1 ≤ m.1) : moveToPos j m ⟨m.1 + 1, hm⟩ = ⟨N - 2 - m.1, by omega⟩ := by
  have := j.isLt; have hrev := Fin.val_rev j
  have hs : shiftPos m (Fin.rev j) ⟨m.1 + 1, hm⟩ = ⟨m.1 + 1, hm⟩ :=
    Fin.ext (by rw [shiftPos_apply_val]; dsimp [shiftPosVal]; split_ifs <;> omega)
  rw [moveToPos, Equiv.Perm.mul_apply, hs]; ext; simp [Fin.revPerm, Fin.val_rev]; omega

private lemma mem_drop_finRange_gt {N n : ℕ} {k : Fin N} (hk : k ∈ (List.finRange N).drop n) :
    n ≤ k.1 := by
  obtain ⟨i, _, rfl⟩ := List.getElem_of_mem hk; simp [List.getElem_drop, List.getElem_finRange]

private lemma list_foldl_mul_congr {α M : Type*} [Monoid M] (f₁ f₂ : α → M) (l : List α)
    (h : ∀ x ∈ l, f₁ x = f₂ x) (init : M) :
    l.foldl (fun T x ↦ T * f₁ x) init = l.foldl (fun T x ↦ T * f₂ x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; rw [h a (by simp), ih fun x hx ↦ h x (by simp [hx])]

/-- $N$-particle matrix difference equation (`eq:diffeq1`, L365): under `NParticleRel` and
`NParticlePBC`, shifting $z_j \mapsto z_j - L$ in $f^{N \dots 1}$ multiplies by `nTransportOp`. -/
theorem nParticle_diffEq {N : ℕ} (hN : 0 < N) {g : ℝ → ℂ} {α : ℂ} {N_L : ℕ} {L : ℝ}
    {f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N}
    (hrel : NParticleRel g α N_L f) (hpbc : NParticlePBC f L)
    (z : Fin N → ℝ) (j : Fin N) :
    f Fin.revPerm (Function.update z j (z j - L)) =
      nTransportOp g α N_L L z j (f Fin.revPerm z) := by
  let z' := Function.update z j (z j - L)
  have hz' : Function.update z' j (z' j + L) = z := by
    ext k; by_cases hk : k = j <;> simp [z', hk]
  have hdrop_eq : ((List.finRange N).drop (j.1 + 1)).foldl
      (fun T k ↦ T * nSMatrix g α N_L (Function.update z k (z k + L)) j k) 1 =
      ((List.finRange N).drop (j.1 + 1)).foldl (fun T k ↦ T * nSMatrix g α N_L z' j k) 1 :=
    list_foldl_mul_congr _ _ _ (fun k hk ↦ by
      have hgt := mem_drop_finRange_gt hk
      exact nSMatrix_update_add_eq_update_sub g α N_L L z (fun h ↦ by omega)) 1
  have hjrev := Fin.val_rev j
  have hmul : ∀ m : Fin N, (hm : m.1 + 1 < N) →
      moveToPos j m * Equiv.swap m ⟨m.1 + 1, hm⟩ = moveToPos j ⟨m.1 + 1, hm⟩ := fun m hm ↦ by
    rw [moveToPos, mul_assoc, shiftPos_mul_swap, moveToPos]
  have h1 : ∀ n : ℕ, (hn : n ≤ (Fin.rev j).1) → f (moveToPos j ⟨n, by omega⟩) z' =
      (((List.finRange N).drop (N - n)).foldl (fun T k ↦ T * nSMatrix g α N_L z' j k) 1)
        (f (moveToPos j ⟨0, hN⟩) z') := by
    intro n; induction n with
    | zero => intro _; rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp), List.foldl_nil]; rfl
    | succ n ih =>
        intro hn; have hn' : n < (Fin.rev j).1 := by omega
        have hnN : n + 1 < N := by omega
        have hstep := hrel (moveToPos j ⟨n, by omega⟩) ⟨n, by omega⟩ hnN z'
        rw [hmul, moveToPos_apply_self, moveToPos_apply_succ_lt j ⟨n, by omega⟩ hnN hn'] at hstep
        have hev : N - (n + 1) < N := by omega
        have hcons := drop_finRange_succ hev
        rw [show N - (n + 1) + 1 = N - n by omega] at hcons
        have hidx : (⟨N - 1 - n, by omega⟩ : Fin N) = ⟨N - (n + 1), hev⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp only at hstep
        rw [hstep, ih (by omega), hcons, hidx, list_foldl_cons_mul, mul_apply_eq_comp]
  have hpbc0 : f (moveToPos j ⟨0, hN⟩) z' = f (moveToPos j ⟨N - 1, by omega⟩) z := by
    have h := hpbc hN (moveToPos j ⟨0, hN⟩) z'
    rwa [moveToPos_apply_self, hz', moveToPos, mul_assoc, shiftPos_zero_mul_finRotate,
      ← moveToPos] at h
  have h2 : ∀ n : ℕ, (hn : n ≤ j.1) → f (moveToPos j ⟨(Fin.rev j).1 + n, by omega⟩) z =
      ((((List.finRange N).drop (j.1 - n)).take n).foldl
          (fun T k ↦ T * nSMatrix g α N_L z j k) 1) (f Fin.revPerm z) := by
    intro n; induction n with
    | zero =>
        intro _; simp only [Nat.add_zero, Fin.eta, moveToPos_rev, Nat.sub_zero, List.take_zero,
          List.foldl_nil, Module.End.one_eq_id, LinearMap.id_apply]
    | succ n ih =>
        intro hn; have hlt : (Fin.rev j).1 + n + 1 < N := by omega
        have hstep := hrel (moveToPos j ⟨(Fin.rev j).1 + n, by omega⟩)
          ⟨(Fin.rev j).1 + n, by omega⟩ hlt z
        rw [hmul, moveToPos_apply_self,
          moveToPos_apply_succ_ge j ⟨(Fin.rev j).1 + n, by omega⟩ hlt (by simp)] at hstep
        have hev : j.1 - (n + 1) < N := by omega
        have htake : ((List.finRange N).drop (j.1 - (n + 1))).take (n + 1) =
            ⟨j.1 - (n + 1), hev⟩ :: ((List.finRange N).drop (j.1 - n)).take n := by
          rw [drop_finRange_succ hev, List.take_succ_cons,
            show j.1 - (n + 1) + 1 = j.1 - n by omega]
        have hidx : (⟨N - 2 - ((Fin.rev j).1 + n), by omega⟩ : Fin N) = ⟨j.1 - (n + 1), hev⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp only at hstep
        rw [show (⟨(Fin.rev j).1 + (n + 1), by omega⟩ : Fin N) =
            ⟨(Fin.rev j).1 + n + 1, hlt⟩ from Fin.ext rfl,
          hstep, ih (by omega), htake, hidx, list_foldl_cons_mul, mul_apply_eq_comp]
  have h1r := h1 (Fin.rev j).1 le_rfl; have h2j := h2 j.1 le_rfl
  simp only [Fin.eta, moveToPos_rev] at h1r
  rw [show N - (Fin.rev j).1 = j.1 + 1 by omega] at h1r
  rw [show (⟨(Fin.rev j).1 + j.1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ from
    Fin.ext (by dsimp; omega), Nat.sub_self, List.drop_zero] at h2j
  rw [nTransportOp_def, hdrop_eq, h1r, hpbc0, h2j]; rfl

private lemma list_foldl_comm_left {α M : Type*} [Monoid M] {A : M} (f : α → M) (l : List α)
    (h : ∀ x ∈ l, A * f x = f x * A) :
    A * l.foldl (fun T x ↦ T * f x) 1 = l.foldl (fun T x ↦ T * f x) 1 * A := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [list_foldl_cons_mul, ← mul_assoc, h a (by simp), mul_assoc,
        ih fun x hx ↦ h x (by simp [hx]), mul_assoc]

private lemma list_foldl_comm_foldl {α β M : Type*} [Monoid M] (f₁ : α → M) (f₂ : β → M)
    (l₁ : List α) (l₂ : List β) (h : ∀ x ∈ l₁, ∀ y ∈ l₂, f₁ x * f₂ y = f₂ y * f₁ x) :
    l₁.foldl (fun T x ↦ T * f₁ x) 1 * l₂.foldl (fun T y ↦ T * f₂ y) 1 =
      l₂.foldl (fun T y ↦ T * f₂ y) 1 * l₁.foldl (fun T x ↦ T * f₁ x) 1 := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
      rw [list_foldl_cons_mul, mul_assoc, ih (fun x hx y hy ↦ h x (by simp [hx]) y hy),
        ← mul_assoc, list_foldl_comm_left f₂ l₂ (fun y hy ↦ h a (by simp) y hy), mul_assoc]

private lemma list_foldl_yb_slide {α M : Type*} [Monoid M] {Z : M} (f₁ f₂ : α → M)
    (l : List α) (hnodup : l.Nodup)
    (hcomm : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → f₁ x * f₂ y = f₂ y * f₁ x)
    (hyb : ∀ x ∈ l, Z * f₁ x * f₂ x = f₂ x * f₁ x * Z) :
    Z * l.foldl (fun T x ↦ T * f₁ x) 1 * l.foldl (fun T y ↦ T * f₂ y) 1 =
      l.foldl (fun T y ↦ T * f₂ y) 1 * l.foldl (fun T x ↦ T * f₁ x) 1 * Z := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.nodup_cons] at hnodup
      have hc1 : l.foldl (fun T x ↦ T * f₁ x) 1 * f₂ a =
          f₂ a * l.foldl (fun T x ↦ T * f₁ x) 1 := (list_foldl_comm_left f₁ l fun x hx ↦
        (hcomm x (by simp [hx]) a (by simp) fun e ↦ hnodup.1 (e ▸ hx)).symm).symm
      have hc2 : f₁ a * l.foldl (fun T y ↦ T * f₂ y) 1 =
          l.foldl (fun T y ↦ T * f₂ y) 1 * f₁ a := list_foldl_comm_left f₂ l fun y hy ↦
        hcomm a (by simp) y (by simp [hy]) fun e ↦ hnodup.1 (e ▸ hy)
      have hih := ih hnodup.2 (fun x hx y hy hne ↦ hcomm x (by simp [hx]) y (by simp [hy]) hne)
        (fun x hx ↦ hyb x (by simp [hx]))
      rw [list_foldl_cons_mul, list_foldl_cons_mul]
      calc Z * (f₁ a * l.foldl (fun T x ↦ T * f₁ x) 1) * (f₂ a * l.foldl (fun T y ↦ T * f₂ y) 1)
          = Z * f₁ a * (l.foldl (fun T x ↦ T * f₁ x) 1 * f₂ a) *
              l.foldl (fun T y ↦ T * f₂ y) 1 := by simp only [mul_assoc]
        _ = (Z * f₁ a * f₂ a) * l.foldl (fun T x ↦ T * f₁ x) 1 *
              l.foldl (fun T y ↦ T * f₂ y) 1 := by rw [hc1]; simp only [mul_assoc]
        _ = f₂ a * f₁ a * (Z * l.foldl (fun T x ↦ T * f₁ x) 1 *
              l.foldl (fun T y ↦ T * f₂ y) 1) := by rw [hyb a (by simp)]; simp only [mul_assoc]
        _ = f₂ a * (f₁ a * l.foldl (fun T y ↦ T * f₂ y) 1) *
              l.foldl (fun T x ↦ T * f₁ x) 1 * Z := by rw [hih]; simp only [mul_assoc]
        _ = (f₂ a * l.foldl (fun T y ↦ T * f₂ y) 1) *
              (f₁ a * l.foldl (fun T x ↦ T * f₁ x) 1) * Z := by rw [hc2]; simp only [mul_assoc]

private lemma foldl_nSMatrix_comm {N : ℕ} (g : ℝ → ℂ) (α : ℂ) (N_L : ℕ)
    {a b : Fin N} (hab : a ≠ b) (lA lB : List (Fin N)) (wA wB : Fin N → Fin N → ℝ)
    (hxb : ∀ x ∈ lA, x ≠ b) (hya : ∀ y ∈ lB, y ≠ a) (hxy : ∀ x ∈ lA, ∀ y ∈ lB, x ≠ y) :
    lA.foldl (fun T x ↦ T * nSMatrix g α N_L (wA x) a x) 1 *
        lB.foldl (fun T y ↦ T * nSMatrix g α N_L (wB y) b y) 1 =
      lB.foldl (fun T y ↦ T * nSMatrix g α N_L (wB y) b y) 1 *
        lA.foldl (fun T x ↦ T * nSMatrix g α N_L (wA x) a x) 1 :=
  list_foldl_comm_foldl _ _ lA lB fun x hx y hy ↦
    nSMatrix_comm_disjoint _ _ _ _ _ _ _ _ hab (hya y hy).symm (hxb x hx) (hxy x hx y hy)

private lemma nTransportOp_comm_lt {N : ℕ} {g : ℝ → ℂ} {α β : ℂ} {N_L : ℕ} {L : ℝ}
    {z : Fin N → ℝ} {j k : Fin N} (hjk : j.1 < k.1)
    (haff : ∀ x : ℝ, gnCouplingParam g x = α * (x : ℂ) + β)
    (hinv1 : nSMatrix g α N_L z j k * nSMatrix g α N_L z k j = 1)
    (hinv2 : nSMatrix g α N_L (Function.update z j (z j - L)) k j *
      nSMatrix g α N_L (Function.update z j (z j - L)) j k = 1) :
    nTransportOp g α N_L L (Function.update z k (z k - L)) j * nTransportOp g α N_L L z k =
      nTransportOp g α N_L L (Function.update z j (z j - L)) k * nTransportOp g α N_L L z j := by
  let z' := Function.update z j (z j - L); let z'' := Function.update z k (z k - L)
  let L₁ := (List.finRange N).take j.1
  let L₂ := ((List.finRange N).drop (j.1 + 1)).take (k.1 - j.1 - 1)
  let L₃ := (List.finRange N).drop (k.1 + 1)
  have hL1 : ∀ m ∈ L₁, m.1 < j.1 := fun _ hm ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    dsimp [L₁] at hi ⊢
    simp only [List.length_take, List.length_finRange] at hi
    simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega
  have hL2 : ∀ m ∈ L₂, j.1 < m.1 ∧ m.1 < k.1 := fun _ hm ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    dsimp [L₂] at hi ⊢
    simp only [List.length_take, List.length_drop, List.length_finRange] at hi
    simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega
  have hL3 : ∀ m ∈ L₃, k.1 < m.1 := fun _ hm ↦ by have := mem_drop_finRange_gt hm; omega
  have hsplit_drop : (List.finRange N).drop (j.1 + 1) = L₂ ++ k :: L₃ := by
    have hd : ((List.finRange N).drop (j.1 + 1)).drop (k.1 - j.1 - 1) = k :: L₃ := by
      rw [List.drop_drop, show j.1 + 1 + (k.1 - j.1 - 1) = k.1 by omega,
        drop_finRange_succ k.isLt]
    rw [← hd, List.take_append_drop]
  have hsplit_take : (List.finRange N).take k.1 = L₁ ++ j :: L₂ := by
    have hj := j.isLt; have := k.isLt
    rw [← List.take_append_drop j.1 ((List.finRange N).take k.1), List.take_take,
      min_eq_left (by omega), List.drop_take, drop_finRange_succ (by omega),
      show k.1 - j.1 = (k.1 - j.1 - 1) + 1 by omega, List.take_succ_cons]
  let wR (m : Fin N) := Function.update z m (z m + L)
  let R₁ⱼ := L₁.foldl (fun T m ↦ T * nSMatrix g α N_L z j m) 1
  let R₂ⱼ := L₂.foldl (fun T m ↦ T * nSMatrix g α N_L (wR m) j m) 1
  let R₃ⱼ := L₃.foldl (fun T m ↦ T * nSMatrix g α N_L (wR m) j m) 1
  let R₁ₖ := L₁.foldl (fun T m ↦ T * nSMatrix g α N_L z k m) 1
  let R₂ₖ := L₂.foldl (fun T m ↦ T * nSMatrix g α N_L z k m) 1
  let R₃ₖ := L₃.foldl (fun T m ↦ T * nSMatrix g α N_L (wR m) k m) 1
  have hupd_ne : ∀ m a b : Fin N, b ≠ a → m ≠ b →
      nSMatrix g α N_L (Function.update (Function.update z b (z b - L)) m
        (Function.update z b (z b - L) m + L)) a m = nSMatrix g α N_L (wR m) a m := by
    intro m a b hba hmb; simp only [Function.update_of_ne hmb]
    rw [Function.update_comm hmb.symm, nSMatrix_update_of_ne _ _ _ _ hba hmb.symm]
  have hZj'' : nTransportOp g α N_L L z'' j = R₂ⱼ * nSMatrix g α N_L z j k * R₃ⱼ * R₁ⱼ := by
    rw [nTransportOp_def, hsplit_drop, list_foldl_append, list_foldl_cons_mul,
      list_foldl_mul_congr _ _ L₂ (fun m hm ↦ hupd_ne m j k (Fin.ne_of_lt hjk).symm
        (Fin.ne_of_lt (hL2 m hm).2)) 1,
      list_foldl_mul_congr _ _ L₃ (fun m hm ↦ hupd_ne m j k (Fin.ne_of_lt hjk).symm
        (Fin.ne_of_gt (hL3 m hm))) 1,
      show Function.update z'' k (z'' k + L) = z by ext m; by_cases hm : m = k <;> simp [z'', hm],
      list_foldl_mul_congr _ _ L₁ (fun m hm ↦ nSMatrix_update_of_ne _ _ _ _
        (Fin.ne_of_lt hjk).symm (Fin.ne_of_lt ((hL1 m hm).trans hjk)).symm _) 1]
    simp only [mul_assoc]; rfl
  have hZk : nTransportOp g α N_L L z k = R₃ₖ * R₁ₖ * nSMatrix g α N_L z k j * R₂ₖ := by
    rw [nTransportOp_def, hsplit_take, list_foldl_append, list_foldl_cons_mul]
    simp only [mul_assoc]; rfl
  have hZk' : nTransportOp g α N_L L z' k = R₃ₖ * R₁ₖ * nSMatrix g α N_L z' k j * R₂ₖ := by
    rw [nTransportOp_def, hsplit_take, list_foldl_append, list_foldl_cons_mul,
      list_foldl_mul_congr _ _ L₃ (fun m hm ↦ hupd_ne m k j (Fin.ne_of_lt hjk)
        (Fin.ne_of_gt (hjk.trans (hL3 m hm)))) 1,
      list_foldl_mul_congr _ _ L₁ (fun m hm ↦ nSMatrix_update_of_ne _ _ _ _
        (Fin.ne_of_lt hjk) (Fin.ne_of_lt (hL1 m hm)).symm _) 1,
      list_foldl_mul_congr _ _ L₂ (fun m hm ↦ nSMatrix_update_of_ne _ _ _ _
        (Fin.ne_of_lt hjk) (Fin.ne_of_lt (hL2 m hm).1) _) 1]
    simp only [mul_assoc]; rfl
  have hZj : nTransportOp g α N_L L z j = R₂ⱼ * nSMatrix g α N_L z' j k * R₃ⱼ * R₁ⱼ := by
    rw [nTransportOp_def, hsplit_drop, list_foldl_append, list_foldl_cons_mul,
      nSMatrix_update_add_eq_update_sub g α N_L L z (Fin.ne_of_lt hjk)]
    simp only [mul_assoc]; rfl
  have hc13 : R₁ⱼ * R₃ₖ = R₃ₖ * R₁ⱼ := foldl_nSMatrix_comm g α N_L (Fin.ne_of_lt hjk) L₁ L₃ _ _
    (fun x hx ↦ Fin.ne_of_lt ((hL1 x hx).trans hjk))
    (fun y hy ↦ Fin.ne_of_gt (hjk.trans (hL3 y hy)))
    (fun x hx y hy ↦ Fin.ne_of_lt ((hL1 x hx).trans (hjk.trans (hL3 y hy))))
  have hc23 : R₂ⱼ * R₃ₖ = R₃ₖ * R₂ⱼ := foldl_nSMatrix_comm g α N_L (Fin.ne_of_lt hjk) L₂ L₃ _ _
    (fun x hx ↦ Fin.ne_of_lt (hL2 x hx).2)
    (fun y hy ↦ Fin.ne_of_gt (hjk.trans (hL3 y hy)))
    (fun x hx y hy ↦ Fin.ne_of_lt ((hL2 x hx).2.trans (hL3 y hy)))
  have hc21 : R₂ⱼ * R₁ₖ = R₁ₖ * R₂ⱼ := foldl_nSMatrix_comm g α N_L (Fin.ne_of_lt hjk) L₂ L₁ _ _
    (fun x hx ↦ Fin.ne_of_lt (hL2 x hx).2) (fun y hy ↦ Fin.ne_of_lt (hL1 y hy))
    (fun x hx y hy ↦ Fin.ne_of_gt ((hL1 y hy).trans (hL2 x hx).1))
  have hc31 : R₃ⱼ * R₁ₖ = R₁ₖ * R₃ⱼ := foldl_nSMatrix_comm g α N_L (Fin.ne_of_lt hjk) L₃ L₁ _ _
    (fun x hx ↦ Fin.ne_of_gt (hL3 x hx)) (fun y hy ↦ Fin.ne_of_lt (hL1 y hy))
    (fun x hx y hy ↦ Fin.ne_of_gt ((hL1 y hy).trans (hjk.trans (hL3 x hx))))
  have hc32 : R₃ⱼ * R₂ₖ = R₂ₖ * R₃ⱼ := foldl_nSMatrix_comm g α N_L (Fin.ne_of_lt hjk) L₃ L₂ _ _
    (fun x hx ↦ Fin.ne_of_gt (hL3 x hx)) (fun y hy ↦ Fin.ne_of_gt (hL2 y hy).1)
    (fun x hx y hy ↦ Fin.ne_of_gt ((hL2 y hy).2.trans (hL3 x hx)))
  have hc12 : R₁ⱼ * R₂ₖ = R₂ₖ * R₁ⱼ := foldl_nSMatrix_comm g α N_L (Fin.ne_of_lt hjk) L₁ L₂ _ _
    (fun x hx ↦ Fin.ne_of_lt ((hL1 x hx).trans hjk)) (fun y hy ↦ Fin.ne_of_gt (hL2 y hy).1)
    (fun x hx y hy ↦ Fin.ne_of_lt ((hL1 x hx).trans (hL2 y hy).1))
  have hyb3 : nSMatrix g α N_L z j k * R₃ⱼ * R₃ₖ = R₃ₖ * R₃ⱼ * nSMatrix g α N_L z j k := by
    refine list_foldl_yb_slide (fun m ↦ nSMatrix g α N_L (wR m) j m)
      (fun m ↦ nSMatrix g α N_L (wR m) k m) L₃ (List.nodup_finRange N).drop
      (fun x hx y hy hxy ↦ nSMatrix_comm_disjoint _ _ _ _ _ _ _ _ (Fin.ne_of_lt hjk)
        (Fin.ne_of_lt (hjk.trans (hL3 y hy))) (Fin.ne_of_gt (hL3 x hx)) hxy)
      fun m hm ↦ ?_
    have hmgt := hL3 m hm
    rw [← nSMatrix_update_of_ne g α N_L z (Fin.ne_of_gt (hjk.trans hmgt)) (Fin.ne_of_gt hmgt) _]
    exact nSMatrix_yangBaxter g α β N_L _ (Fin.ne_of_lt hjk) (by omega) (by omega) haff
  have hyb1 : nSMatrix g α N_L z j k * R₁ⱼ * R₁ₖ = R₁ₖ * R₁ⱼ * nSMatrix g α N_L z j k :=
    list_foldl_yb_slide (fun m ↦ nSMatrix g α N_L z j m) (fun m ↦ nSMatrix g α N_L z k m)
      L₁ (List.nodup_finRange N).take
      (fun x hx y hy hxy ↦ nSMatrix_comm_disjoint _ _ _ _ _ _ _ _ (Fin.ne_of_lt hjk)
        (Fin.ne_of_lt (hL1 y hy)).symm (Fin.ne_of_lt ((hL1 x hx).trans hjk)) hxy)
      fun m hm ↦ nSMatrix_yangBaxter g α β N_L z (Fin.ne_of_lt hjk)
        (Fin.ne_of_gt (hL1 m hm)) (Fin.ne_of_gt ((hL1 m hm).trans hjk)) haff
  have hyb2 : nSMatrix g α N_L z' k j * R₂ₖ * R₂ⱼ = R₂ⱼ * R₂ₖ * nSMatrix g α N_L z' k j := by
    refine list_foldl_yb_slide (fun m ↦ nSMatrix g α N_L z k m)
      (fun m ↦ nSMatrix g α N_L (wR m) j m) L₂ (List.nodup_finRange N).drop.take
      (fun x hx y hy hxy ↦ nSMatrix_comm_disjoint _ _ _ _ _ _ _ _ (Fin.ne_of_lt hjk).symm
        (Fin.ne_of_lt (hL2 y hy).2).symm (Fin.ne_of_lt (hL2 x hx).1).symm hxy)
      fun m hm ↦ ?_
    have hmb := hL2 m hm
    rw [← nSMatrix_update_of_ne g α N_L z (Fin.ne_of_lt hjk) (Fin.ne_of_lt hmb.1) _,
      nSMatrix_update_add_eq_update_sub g α N_L L z (Fin.ne_of_lt hmb.1)]
    exact nSMatrix_yangBaxter g α β N_L z' (Fin.ne_of_lt hjk).symm
      (Fin.ne_of_gt hmb.2) (Fin.ne_of_lt hmb.1) haff
  have hlhs : nTransportOp g α N_L L z'' j * nTransportOp g α N_L L z k =
      R₂ⱼ * R₃ₖ * R₃ⱼ * R₁ₖ * R₁ⱼ * R₂ₖ := by
    rw [hZj'', hZk]
    calc (R₂ⱼ * nSMatrix g α N_L z j k * R₃ⱼ * R₁ⱼ) * (R₃ₖ * R₁ₖ * nSMatrix g α N_L z k j * R₂ₖ)
        = R₂ⱼ * nSMatrix g α N_L z j k * R₃ⱼ * (R₁ⱼ * R₃ₖ) * R₁ₖ *
            nSMatrix g α N_L z k j * R₂ₖ := by simp only [mul_assoc]
      _ = R₂ⱼ * (nSMatrix g α N_L z j k * R₃ⱼ * R₃ₖ) * R₁ⱼ * R₁ₖ *
            nSMatrix g α N_L z k j * R₂ₖ := by rw [hc13]; simp only [mul_assoc]
      _ = R₂ⱼ * R₃ₖ * R₃ⱼ * (nSMatrix g α N_L z j k * R₁ⱼ * R₁ₖ) *
            nSMatrix g α N_L z k j * R₂ₖ := by rw [hyb3]; simp only [mul_assoc]
      _ = R₂ⱼ * R₃ₖ * R₃ⱼ * R₁ₖ * R₁ⱼ *
            (nSMatrix g α N_L z j k * nSMatrix g α N_L z k j) * R₂ₖ := by
          rw [hyb1]; simp only [mul_assoc]
      _ = R₂ⱼ * R₃ₖ * R₃ⱼ * R₁ₖ * R₁ⱼ * R₂ₖ := by rw [hinv1, mul_one]
  have hrhs : nTransportOp g α N_L L z' k * nTransportOp g α N_L L z j =
      R₂ⱼ * R₃ₖ * R₃ⱼ * R₁ₖ * R₁ⱼ * R₂ₖ := by
    rw [hZk', hZj]
    calc (R₃ₖ * R₁ₖ * nSMatrix g α N_L z' k j * R₂ₖ) * (R₂ⱼ * nSMatrix g α N_L z' j k * R₃ⱼ * R₁ⱼ)
        = R₃ₖ * R₁ₖ * (nSMatrix g α N_L z' k j * R₂ₖ * R₂ⱼ) *
            nSMatrix g α N_L z' j k * R₃ⱼ * R₁ⱼ := by simp only [mul_assoc]
      _ = R₃ₖ * R₁ₖ * R₂ⱼ * R₂ₖ * (nSMatrix g α N_L z' k j * nSMatrix g α N_L z' j k) *
            R₃ⱼ * R₁ⱼ := by rw [hyb2]; simp only [mul_assoc]
      _ = R₃ₖ * (R₁ₖ * R₂ⱼ) * R₂ₖ * R₃ⱼ * R₁ⱼ := by rw [hinv2, mul_one]; simp only [mul_assoc]
      _ = R₂ⱼ * R₃ₖ * R₁ₖ * (R₂ₖ * R₃ⱼ) * R₁ⱼ := by
          rw [← hc21, ← mul_assoc R₃ₖ R₂ⱼ R₁ₖ, ← hc23, mul_assoc (R₂ⱼ * R₃ₖ * R₁ₖ) R₂ₖ R₃ⱼ]
      _ = R₂ⱼ * R₃ₖ * R₃ⱼ * R₁ₖ * R₁ⱼ * R₂ₖ := by
          rw [← hc32, ← mul_assoc (R₂ⱼ * R₃ₖ * R₁ₖ) R₃ⱼ R₂ₖ, mul_assoc (R₂ⱼ * R₃ₖ) R₁ₖ R₃ⱼ,
            ← hc31, ← mul_assoc (R₂ⱼ * R₃ₖ) R₃ⱼ R₁ₖ,
            mul_assoc (R₂ⱼ * R₃ₖ * R₃ⱼ * R₁ₖ) R₂ₖ R₁ⱼ, ← hc12,
            ← mul_assoc (R₂ⱼ * R₃ₖ * R₃ⱼ * R₁ₖ) R₁ⱼ R₂ₖ]
  exact hlhs.trans hrhs.symm

/-- Transport operator compatibility (`eq:transportop`, L373): for distinct particles `j ≠ k`,
affine `gnCouplingParam`, and away from poles of the `(j, k)` scattering pair,
$Z_j(\dots, z_k - L, \dots) Z_k(\dots) = Z_k(\dots, z_j - L, \dots) Z_j(\dots)$. -/
theorem nTransportOp_comm {N : ℕ} {g : ℝ → ℂ} {α β : ℂ} {N_L : ℕ} {L : ℝ}
    (z : Fin N → ℝ) {j k : Fin N} (hjk : j ≠ k)
    (haff : ∀ x : ℝ, gnCouplingParam g x = α * (x : ℂ) + β)
    (hω : ∀ r l, (r = j ∧ l = k ∨ r = k ∧ l = j) → N_L ≤ r.1 → l.1 < N_L →
      ∀ d : ℝ, d = 0 ∨ d = L ∨ d = -L → gnPhaseFactor g (z l - z r + d) ≠ 0)
    (hd₁ : ∀ r l, (r = j ∧ l = k ∨ r = k ∧ l = j) → N_L ≤ r.1 → l.1 < N_L →
      ∀ d : ℝ, d = 0 ∨ d = L ∨ d = -L → Complex.I * gnCouplingParam g (z l - z r + d) + 1 ≠ 0)
    (hd₂ : ∀ r l, (r = j ∧ l = k ∨ r = k ∧ l = j) → N_L ≤ r.1 → l.1 < N_L →
      ∀ d : ℝ, d = 0 ∨ d = L ∨ d = -L → 1 - Complex.I * gnCouplingParam g (z l - z r + d) ≠ 0)
    (hs : (j.1 < N_L ↔ k.1 < N_L) → ∀ d : ℝ, d = 0 ∨ d = L ∨ d = -L →
      Complex.I * α * (z k - z j + d : ℂ) + 1 ≠ 0 ∧
        Complex.I * α * (z j - z k + d : ℂ) + 1 ≠ 0) :
    nTransportOp g α N_L L (Function.update z k (z k - L)) j * nTransportOp g α N_L L z k =
      nTransportOp g α N_L L (Function.update z j (z j - L)) k * nTransportOp g α N_L L z j := by
  have hinv_at : ∀ a b : Fin N, (a = j ∧ b = k ∨ a = k ∧ b = j) → ∀ w : Fin N → ℝ,
      ∀ d : ℝ, d = 0 ∨ d = L ∨ d = -L → w a - w b = z a - z b + d →
      nSMatrix g α N_L w a b * nSMatrix g α N_L w b a = 1 := by
    intro a b hab w d hd hw
    have hw' : w b - w a = z b - z a + -d := by linarith
    have hd' : -d = 0 ∨ -d = L ∨ -d = -L := by rcases hd with rfl | rfl | rfl <;> simp
    have hab' := hab.symm.imp And.symm And.symm
    refine nSMatrix_mul_swap (fun ha hb ↦ by rw [hw']; exact hω a b hab ha hb _ hd')
      (fun ha hb ↦ by rw [hw']; exact hd₁ a b hab ha hb _ hd')
      (fun ha hb ↦ by rw [hw']; exact hd₂ a b hab ha hb _ hd')
      (fun ha hb ↦ by rw [hw]; exact hω b a hab' hb ha _ hd)
      (fun ha hb ↦ by rw [hw]; exact hd₁ b a hab' hb ha _ hd)
      (fun ha hb ↦ by rw [hw]; exact hd₂ b a hab' hb ha _ hd)
      (fun heq ↦ ?_) (fun heq ↦ ?_)
    · rw [show (w b : ℂ) - w a = (z b : ℂ) - (z a : ℂ) + ((-d : ℝ) : ℂ) by
        simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, hw']]
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> subst ha hb
      · exact (hs heq _ hd').1
      · exact (hs heq.symm _ hd').2
    · rw [show (w a : ℂ) - w b = (z a : ℂ) - (z b : ℂ) + (d : ℂ) by
        simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, hw]]
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> subst ha hb
      · exact (hs heq _ hd).2
      · exact (hs heq.symm _ hd).1
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · refine nTransportOp_comm_lt hlt haff (hinv_at j k (Or.inl ⟨rfl,
    rfl⟩) z 0 (Or.inl rfl) (by ring))
      (hinv_at k j (Or.inr ⟨rfl, rfl⟩) (Function.update z j (z j - L)) L (Or.inr (Or.inl rfl)) ?_)
    simp [hjk.symm]; ring
  · refine (nTransportOp_comm_lt hgt haff (hinv_at k j (Or.inr ⟨rfl,
    rfl⟩) z 0 (Or.inl rfl) (by ring))
      (hinv_at j k (Or.inl ⟨rfl, rfl⟩) (Function.update z k (z k - L)) L (Or.inr (Or.inl rfl))
        ?_)).symm
    simp [hjk]; ring

end NParticlePBCAndTransport

section NParticleJumpResidual

/-- Distributional $\delta(x_j - x_k)$ jump residual (`eq:se3p` L252, `eq:senp` L331) with
coupling coefficient $c$ (printed literal $c = 1$; Hamiltonian-consistent $c = 2$). -/
noncomputable def nParticleJumpResidual {N : ℕ} (c γ : ℂ) (j k : Fin N)
    (v_before v_after : QubitSpace N) : QubitSpace N :=
  (-2 * Complex.I) • (v_after - v_before) +
    (c * γ) • pauliDotOp j k ((1 / 2 : ℂ) • (v_before + v_after))

lemma nParticleJumpResidual_def {N : ℕ} (c γ : ℂ) (j k : Fin N)
    (v_before v_after : QubitSpace N) :
    nParticleJumpResidual c γ j k v_before v_after = (-2 * Complex.I) • (v_after - v_before) +
      (c * γ) • pauliDotOp j k ((1 / 2 : ℂ) • (v_before + v_after)) := by rfl

theorem nParticleJumpResidual_two_eq (c γ : ℂ) (v₁₂ v₂₁ : QubitSpace 2) :
    nParticleJumpResidual c γ 0 1 v₁₂ v₂₁ = twoParticleJumpResidual c γ v₁₂ v₂₁ := by
  rw [nParticleJumpResidual_def, twoParticleJumpResidual_def]

/-- Sharp `c = 2` distributional jump equivalence (`eq:se3p`, `eq:senp` repaired): for $j \ne k$
and away from poles of `gnSMatrix`, the residual vanishes iff `v₂ = gnSMatrix g zR zL j k v₁`. -/
theorem nParticleJumpResidual_two_iff_gnSMatrix {N : ℕ} {g : ℝ → ℂ} {zR zL : ℝ} {j k : Fin N}
    (hjk : j ≠ k) (hg0 : g ((zL - zR) / 2) ≠ 0)
    (hg1 : 2 + Complex.I * g ((zL - zR) / 2) ≠ 0)
    (hg2 : 2 - 3 * Complex.I * g ((zL - zR) / 2) ≠ 0)
    (hg3 : 2 - Complex.I * g ((zL - zR) / 2) ≠ 0) (v₁ v₂ : QubitSpace N) :
    nParticleJumpResidual 2 (g ((zL - zR) / 2)) j k v₁ v₂ = 0 ↔
      v₂ = gnSMatrix g zR zL j k v₁ := by
  let γ : ℂ := g ((zL - zR) / 2)
  let A : Module.End ℂ (QubitSpace N) :=
    (2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) + (Complex.I * γ) • pauliDotOp j k
  let B : Module.End ℂ (QubitSpace N) :=
    (2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) - (Complex.I * γ) • pauliDotOp j k
  have hI : Complex.I • nParticleJumpResidual 2 γ j k v₁ v₂ = A v₂ - B v₁ := by
    rw [nParticleJumpResidual_def, smul_add, smul_smul, map_smul, smul_smul]
    simp only [A, B, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_eq_id, LinearMap.id_apply, map_add, smul_sub, smul_add, smul_smul]
    ext x; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination (-2 * (v₂.ofLp x - v₁.ofLp x)) * Complex.I_sq
  have hres : nParticleJumpResidual 2 γ j k v₁ v₂ = 0 ↔ A v₂ = B v₁ :=
    ⟨fun h ↦ by rw [h, smul_zero] at hI; exact sub_eq_zero.mp hI.symm,
     fun h ↦ (smul_eq_zero.mp (by rw [hI, h, sub_self])).resolve_left Complex.I_ne_zero⟩
  have hu : IsUnit A := isUnit_two_add_mul_pauliDotOp hjk hg1 hg2
  have hcomm : A * B = B * A := by
    have hBA : B = (4 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) - A := by
      ext ψ x; simp [A, B]; ring
    rw [hBA, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hinv_comm : Ring.inverse A * B = B * Ring.inverse A := calc
    Ring.inverse A * B = (Ring.inverse A * B) * (A * Ring.inverse A) := by
      rw [Ring.mul_inverse_cancel A hu, mul_one]
    _ = Ring.inverse A * (A * B) * Ring.inverse A := by rw [hcomm]; simp only [mul_assoc]
    _ = B * Ring.inverse A := by
      rw [← mul_assoc (Ring.inverse A), Ring.inverse_mul_cancel A hu, one_mul]
  rw [hres, gnSMatrix_eq_cayleyExchangeOp hjk hg0 hg1 hg2 hg3, cayleyExchangeOp_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc v₂ = (Ring.inverse A * A) v₂ := by rw [Ring.inverse_mul_cancel A hu]; rfl
      _ = (Ring.inverse A * B) v₁ := by change Ring.inverse A (A v₂) = _; rw [h]; rfl
      _ = (B * Ring.inverse A) v₁ := by rw [hinv_comm]
  · rw [h]
    calc A ((B * Ring.inverse A) v₁) = ((A * B) * Ring.inverse A) v₁ := by
          simp only [mul_apply_eq_comp]
      _ = ((B * A) * Ring.inverse A) v₁ := by rw [hcomm]
      _ = B v₁ := by rw [mul_assoc, Ring.mul_inverse_cancel A hu, mul_one]

private lemma siteSwapOp_ket_false_n {N : ℕ} (i j : Fin N) :
    siteSwapOp i j (ket (fun _ : Fin N ↦ false)) = ket (fun _ ↦ false) := by
  rw [siteSwapOp_ket]; congr 1; ext _; simp [bitSwap_apply]

private lemma gnPhaseFactor_neg2 (x : ℝ) : gnPhaseFactor (fun _ ↦ -2) x = Complex.I := by
  have h1 : 2 + Complex.I * (-2 : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have h2 : 2 - 3 * Complex.I * (-2 : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  rw [gnPhaseFactor_eq_cayley h1 h2, show 2 - Complex.I * (-2 : ℂ) =
    Complex.I * (2 + Complex.I * (-2 : ℂ)) by ring_nf; rw [Complex.I_sq]; ring]
  exact mul_div_cancel_right₀ _ h1

private lemma gnSMatrix_neg2_ket_false {N : ℕ} (zR zL : ℝ) (i j : Fin N) :
    gnSMatrix (fun _ ↦ -2) zR zL i j (ket (fun _ ↦ false)) = Complex.I • ket (fun _ ↦ false) := by
  have hden : Complex.I * gnCouplingParam (fun _ ↦ -2) (zL - zR) + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [gnCouplingParam_def] at this; norm_num at this
  have hadd : (Complex.I * gnCouplingParam (fun _ ↦ -2) (zL - zR)) •
      ket (fun _ : Fin N ↦ false) + ket (fun _ ↦ false) =
      (Complex.I * gnCouplingParam (fun _ ↦ -2) (zL - zR) + 1) • ket (fun _ ↦ false) := by module
  rw [gnSMatrix_def, gnPhaseFactor_neg2]; simp only [LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.one_eq_id, LinearMap.id_apply, siteSwapOp_ket_false_n]
  rw [hadd, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hden, mul_one]

private lemma gnSMatrixInv_neg2_ket_false {N : ℕ} (zL zR : ℝ) (i j : Fin N) :
    gnSMatrixInv (fun _ ↦ -2) zL zR i j (ket (fun _ ↦ false)) =
      (-Complex.I) • ket (fun _ ↦ false) := by
  have hden : 1 - Complex.I * gnCouplingParam (fun _ ↦ -2) (zL - zR) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [gnCouplingParam_def] at this; norm_num at this
  have hadd : (-Complex.I * gnCouplingParam (fun _ ↦ -2) (zL - zR)) •
      ket (fun _ : Fin N ↦ false) + ket (fun _ ↦ false) =
      (1 - Complex.I * gnCouplingParam (fun _ ↦ -2) (zL - zR)) • ket (fun _ ↦ false) := by module
  rw [gnSMatrixInv_def, gnPhaseFactor_neg2, Complex.inv_I]; simp only [LinearMap.smul_apply,
    LinearMap.add_apply, Module.End.one_eq_id, LinearMap.id_apply, siteSwapOp_ket_false_n]
  rw [hadd, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hden, mul_one]

private lemma chamber_perm_of_injective {N : ℕ} {x : Fin N → ℝ} (hx : Function.Injective x) :
    ∃ Q : Equiv.Perm (Fin N), ∀ j k : Fin N, j < k → x (Q j) < x (Q k) := by
  let s : Finset ℝ := Finset.univ.image x
  have hs : s.card = N := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  let o : Fin N ≃o s := s.orderIsoOfFin hs
  let e : Fin N ≃ s := Equiv.ofBijective
    (fun j ↦ ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩)
    ⟨fun a b h ↦ hx (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦
      let ⟨j, _, hj⟩ := Finset.mem_image.mp hy; ⟨j, Subtype.ext hj⟩⟩
  refine ⟨o.toEquiv.trans e.symm, fun j k hjk ↦ ?_⟩
  have he : ∀ i : Fin N, x ((o.toEquiv.trans e.symm) i) = (o i : ℝ) := fun i ↦ by
    dsimp [Equiv.trans_apply]; exact congrArg Subtype.val (e.apply_symm_apply (o i))
  rw [he j, he k]; exact o.strictMono hjk

private noncomputable def phaseLR (N_L N : ℕ) (Q : Equiv.Perm (Fin N)) : ℂ :=
  ∏ p : Fin N × Fin N, if p.1 < p.2 ∧ (Q p.1).1 < N_L ∧ N_L ≤ (Q p.2).1 then Complex.I else 1

private lemma phaseLR_swap_adj {N_L N : ℕ} (Q : Equiv.Perm (Fin N)) (s : Fin N)
    (hs : s.1 + 1 < N) :
    let s' : Fin N := ⟨s.1 + 1, hs⟩; let j := Q s; let k := Q s'
    phaseLR N_L N (Q * Equiv.swap s s') =
      if N_L ≤ j.1 ∧ k.1 < N_L then Complex.I * phaseLR N_L N Q
      else if j.1 < N_L ∧ N_L ≤ k.1 then (-Complex.I) * phaseLR N_L N Q
      else phaseLR N_L N Q := by
  intro s' j k; let σ := Equiv.swap s s'
  let g0 (p : Fin N × Fin N) : ℂ :=
    if p.1 < p.2 ∧ (Q p.1).1 < N_L ∧ N_L ≤ (Q p.2).1 then Complex.I else 1
  let g1 (p : Fin N × Fin N) : ℂ :=
    if p.1 < p.2 ∧ ((Q * σ) p.1).1 < N_L ∧ N_L ≤ ((Q * σ) p.2).1 then Complex.I else 1
  have hreidx : phaseLR N_L N (Q * σ) = ∏ p : Fin N × Fin N, g1 (σ p.1, σ p.2) := by
    rw [phaseLR]
    exact (Fintype.prod_equiv (Equiv.prodCongr σ σ) (fun p ↦ g1 (σ p.1, σ p.2)) g1
      fun _ ↦ rfl).symm
  have hsne : (s', s) ∈ Finset.univ.erase (s, s') := Finset.mem_erase.mpr
    ⟨fun e ↦ by have := congrArg (fun p : Fin N × Fin N ↦ p.1.1) e; dsimp [s'] at this; omega,
      Finset.mem_univ _⟩
  let U := (Finset.univ.erase (s, s')).erase (s', s)
  have hU : ∏ p ∈ U, g1 (σ p.1, σ p.2) = ∏ p ∈ U, g0 p := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : p.1 ≠ s' ∨ p.2 ≠ s := not_and_or.mp fun ⟨e1, e2⟩ ↦
      (Finset.mem_erase.mp hp).1 (Prod.ext e1 e2)
    have hp2 : p.1 ≠ s ∨ p.2 ≠ s' := not_and_or.mp fun ⟨e1, e2⟩ ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Prod.ext e1 e2)
    have hσ2 : ∀ x : Fin N, σ (σ x) = x := fun x ↦ Equiv.swap_apply_self s s' x
    have hlt : σ p.1 < σ p.2 ↔ p.1 < p.2 := by
      rw [Fin.lt_def, Fin.lt_def]; simp only [σ, Equiv.swap_apply_def]
      by_cases h1s : p.1 = s <;> by_cases h1s' : p.1 = s' <;>
        by_cases h2s : p.2 = s <;> by_cases h2s' : p.2 = s' <;>
        simp_all [Fin.ext_iff, s'] <;> omega
    simp only [g1, g0, Equiv.Perm.mul_apply, hσ2, hlt]
  have hsplit1 : (∏ p : Fin N × Fin N, g1 (σ p.1, σ p.2)) =
      g1 (s', s) * (g1 (s, s') * ∏ p ∈ U, g1 (σ p.1, σ p.2)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (s, s')), ← Finset.mul_prod_erase _ _ hsne]
    simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  have hsplit0 : phaseLR N_L N Q = g0 (s, s') * (g0 (s', s) * ∏ p ∈ U, g0 p) := by
    rw [phaseLR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (s, s')),
      ← Finset.mul_prod_erase _ _ hsne]
  have hnlt : ¬(s' < s) := by rw [Fin.lt_def]; dsimp [s']; omega
  have hslt : s < s' := by rw [Fin.lt_def]; dsimp [s']; omega
  rw [hreidx, hsplit1, hU, hsplit0, show g1 (s', s) = 1 from by simp [g1, hnlt],
    show g0 (s', s) = 1 from by simp [g0, hnlt], one_mul, one_mul,
    show g1 (s, s') = if N_L ≤ j.1 ∧ k.1 < N_L then Complex.I else 1 from by
      simp [g1, hslt, Equiv.Perm.mul_apply, σ, j, k, and_comm],
    show g0 (s, s') = if j.1 < N_L ∧ N_L ≤ k.1 then Complex.I else 1 from by
      simp [g0, hslt, j, k]]
  split_ifs with hRL hLR <;> try omega
  · ring
  · rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  · rfl

private lemma phaseLR_mul_finRotate {N_L N : ℕ} (hN : 0 < N) (hNL : N_L ≤ N)
    (Q : Equiv.Perm (Fin N)) :
    phaseLR N_L N (Q * finRotate N) =
      if (Q ⟨0, hN⟩).1 < N_L then (-Complex.I) ^ (N - N_L) * phaseLR N_L N Q
      else Complex.I ^ N_L * phaseLR N_L N Q := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'; subst hn
  let r := finRotate n.succ
  have hr_succ : ∀ a : Fin n, r.symm a.succ = a.castSucc := fun a ↦
    r.symm_apply_eq.mpr (by simp [r, finRotate_apply])
  have hr_zero : r.symm 0 = Fin.last n := r.symm_apply_eq.mpr (by simp [r, finRotate_apply])
  have hreidx : phaseLR N_L n.succ (Q * r) = ∏ a : Fin n.succ, ∏ b : Fin n.succ,
      if r.symm a < r.symm b ∧ (Q a).1 < N_L ∧ N_L ≤ (Q b).1 then Complex.I else 1 := by
    rw [phaseLR, Fintype.prod_prod_type]
    refine Fintype.prod_equiv r _ _ fun a ↦ Fintype.prod_equiv r _ _ fun b ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    by_cases h : a < b ∧ (Q (r a)).1 < N_L ∧ N_L ≤ (Q (r b)).1 <;> simp [h]
  have hQ0 : phaseLR N_L n.succ Q =
      (∏ b : Fin n, if (Q 0).1 < N_L ∧ N_L ≤ (Q b.succ).1 then Complex.I else 1) *
        ∏ a : Fin n, ∏ b : Fin n,
          if a < b ∧ (Q a.succ).1 < N_L ∧ N_L ≤ (Q b.succ).1 then Complex.I else 1 := by
    rw [phaseLR, Fintype.prod_prod_type, Fin.prod_univ_succ]; congr 1
    · rw [Fin.prod_univ_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (lt_irrefl 0)), one_mul]
      refine Finset.prod_congr rfl fun b _ ↦ ?_; simp [Fin.succ_pos]
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Fin.prod_univ_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (Fin.not_lt_zero _)),
        one_mul]
      refine Finset.prod_congr rfl fun b _ ↦ ?_; simp [Fin.succ_lt_succ_iff]
  have hQ1 : phaseLR N_L n.succ (Q * r) =
      (∏ a : Fin n, if (Q a.succ).1 < N_L ∧ N_L ≤ (Q 0).1 then Complex.I else 1) *
        ∏ a : Fin n, ∏ b : Fin n,
          if a < b ∧ (Q a.succ).1 < N_L ∧ N_L ≤ (Q b.succ).1 then Complex.I else 1 := by
    rw [hreidx, Fin.prod_univ_succ, Fin.prod_univ_succ, hr_zero]
    have htop : (if Fin.last n < Fin.last n ∧ (Q 0).1 < N_L ∧ N_L ≤ (Q 0).1 then Complex.I else 1) *
        (∏ b : Fin n, if Fin.last n < r.symm b.succ ∧ (Q 0).1 < N_L ∧ N_L ≤ (Q b.succ).1
          then Complex.I else 1) = 1 := by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (lt_irrefl _)), one_mul]
      exact Finset.prod_eq_one fun b _ ↦ by
        rw [hr_succ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Fin.castSucc_lt_last b).not_gt
    rw [htop, one_mul]
    simp_rw [Fin.prod_univ_succ, hr_zero, hr_succ]
    rw [Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun a _ ↦ by simp [Fin.castSucc_lt_last]
  have hprodR : (∏ k : Fin n.succ, if N_L ≤ k.1 then (Complex.I : ℂ) else 1) =
      Complex.I ^ (n.succ - N_L) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; congr 1
    simpa only [← chiralityOf_eq_right_iff, ← rightCount_def] using rightCount_chiralityOf hNL
  have hprodL : (∏ k : Fin n.succ, if k.1 < N_L then (Complex.I : ℂ) else 1) = Complex.I ^ N_L := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; congr 1
    simpa only [← chiralityOf_eq_left_iff, ← leftCount_def] using leftCount_chiralityOf hNL
  rw [show (⟨0, hN⟩ : Fin n.succ) = 0 from rfl]; split_ifs with h0
  · have h1 : (∏ a : Fin n, if (Q a.succ).1 < N_L ∧ N_L ≤ (Q 0).1 then Complex.I else 1) = 1 :=
      Finset.prod_eq_one fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    have h2 : (∏ b : Fin n, if (Q 0).1 < N_L ∧ N_L ≤ (Q b.succ).1 then Complex.I else 1) =
        Complex.I ^ (n.succ - N_L) := by
      have heq : (1 : ℂ) * ∏ b : Fin n,
          (if (Q 0).1 < N_L ∧ N_L ≤ (Q b.succ).1 then Complex.I else 1) =
          ∏ b : Fin n.succ, if N_L ≤ (Q b).1 then Complex.I else 1 := by
        rw [Fin.prod_univ_succ, ite_eq_right_iff.mpr (fun h ↦ by omega)]; congr 1
        refine Finset.prod_congr rfl fun b _ ↦ by simp [h0]
      rw [← one_mul (∏ b : Fin n, _), heq, ← hprodR]
      exact Fintype.prod_equiv Q _ (fun b ↦ if N_L ≤ b.1 then Complex.I else 1) fun _ ↦ rfl
    rw [hQ1, h1, one_mul, hQ0, h2, ← mul_assoc, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg,
      one_pow, one_mul]
  · have h1 : (∏ b : Fin n, if (Q 0).1 < N_L ∧ N_L ≤ (Q b.succ).1 then Complex.I else 1) = 1 :=
      Finset.prod_eq_one fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 h0
    have h2 : (∏ a : Fin n, if (Q a.succ).1 < N_L ∧ N_L ≤ (Q 0).1 then Complex.I else 1) =
        Complex.I ^ N_L := by
      have heq : (1 : ℂ) * ∏ a : Fin n,
          (if (Q a.succ).1 < N_L ∧ N_L ≤ (Q 0).1 then Complex.I else 1) =
          ∏ a : Fin n.succ, if (Q a).1 < N_L then Complex.I else 1 := by
        rw [Fin.prod_univ_succ, ite_eq_right_iff.mpr fun h ↦ absurd h h0]; congr 1
        refine Finset.prod_congr rfl fun a _ ↦ by simp [Nat.not_lt.mp h0]
      rw [← one_mul (∏ a : Fin n, _), heq, ← hprodL]
      exact Fintype.prod_equiv Q _ (fun a ↦ if a.1 < N_L then Complex.I else 1) fun _ ↦ rfl
    rw [hQ1, h2, hQ0, h1, one_mul]

/-- **Literal `eq:senp` counterexample (L331)**: for $0 < N_L < N$, explicit
periodic chiral plane waves solving the free TDSE off hyperplanes, `NParticleRel`, and
`NParticlePBC` satisfy `c = 2` while literal `c = 1` fails. -/
theorem nParticleJumpEq_literal_counterexample {N N_L : ℕ} (hNL0 : 0 < N_L) (hNL : N_L < N) :
    let g : ℝ → ℂ := fun _ ↦ -2; let α : ℂ := 0; let L : ℝ := 1; let t : ℝ := 0
    let c : Fin N → ℂ := fun j ↦
      if j.1 < N_L then Complex.I * (Real.pi / 2) * ((N - N_L : ℕ) : ℂ)
      else -Complex.I * (Real.pi / 2) * (N_L : ℂ)
    let f : Equiv.Perm (Fin N) → (Fin N → ℝ) → QubitSpace N := fun Q z ↦
      ((∏ p : Fin N × Fin N,
          if p.1 < p.2 ∧ (Q p.1).1 < N_L ∧ N_L ≤ (Q p.2).1 then Complex.I else 1) *
        ∏ j : Fin N, Complex.exp (c j * (z j : ℂ))) • ket (fun _ ↦ false)
    let s₀ : Fin N := ⟨N_L - 1, by omega⟩
    let hs₀ : s₀.1 + 1 < N := by dsimp [s₀]; omega
    let Q₀ : Equiv.Perm (Fin N) := Equiv.swap s₀ ⟨s₀.1 + 1, hs₀⟩
    let x₀ : Fin N → ℝ := fun _ ↦ 1 / 2
    NParticleRel g α N_L f ∧ NParticlePBC f L ∧
      (∀ x : Fin N → ℝ, (∀ j, 0 < x j ∧ x j < L) → Function.Injective x →
        gnKineticAction (chiralityOf N_L N) (nParticleAnsatz f N_L L) x t = 0) ∧
      (∀ j, 0 < x₀ j ∧ x₀ j < L) ∧
      nParticleJumpResidual 2 (g t) (Q₀ s₀) (Q₀ ⟨s₀.1 + 1, hs₀⟩)
        (f Q₀ (lightConeVec N_L N x₀ t))
        (f (Q₀ * Equiv.swap s₀ ⟨s₀.1 + 1, hs₀⟩) (lightConeVec N_L N x₀ t)) = 0 ∧
      nParticleJumpResidual 1 (g t) (Q₀ s₀) (Q₀ ⟨s₀.1 + 1, hs₀⟩)
        (f Q₀ (lightConeVec N_L N x₀ t))
        (f (Q₀ * Equiv.swap s₀ ⟨s₀.1 + 1, hs₀⟩) (lightConeVec N_L N x₀ t)) ≠ 0 := by
  intro g α L t c f s₀ hs₀ Q₀ x₀
  have hf_eq : ∀ Q z, f Q z = (phaseLR N_L N Q *
      ∏ j : Fin N, Complex.exp (c j * (z j : ℂ))) • ket (fun _ ↦ false) := fun _ _ ↦ rfl
  have hrel : NParticleRel g α N_L f := by
    intro Q s hs z
    have hph := phaseLR_swap_adj (N_L := N_L) Q s hs
    simp only [hf_eq, nSMatrix_def]
    split_ifs with hRL hLR
    · rw [hph, ite_eq_left_iff.mpr fun h ↦ absurd hRL h, map_smul, gnSMatrix_neg2_ket_false,
        smul_smul]; congr 1; ring
    · rw [hph, ite_eq_right_iff.mpr fun h ↦ absurd h hRL, ite_eq_left_iff.mpr fun h ↦ absurd hLR h,
        map_smul, gnSMatrixInv_neg2_ket_false, smul_smul]; congr 1; ring
    · rw [hph, ite_eq_right_iff.mpr fun h ↦ absurd h hRL, ite_eq_right_iff.mpr fun h ↦ absurd h hLR,
        sameChiralitySMatrix_zero, map_smul, siteSwapOp_ket_false_n]
  have hpbc : NParticlePBC f L := by
    intro hN Q z; let j₀ := Q ⟨0, hN⟩
    have hph := phaseLR_mul_finRotate hN (le_of_lt hNL) Q
    have hexp_upd : (∏ j : Fin N, Complex.exp (c j * (Function.update z j₀ (z j₀ + L) j : ℂ))) =
        (if j₀.1 < N_L then Complex.I ^ (N - N_L) else (-Complex.I) ^ N_L) *
          ∏ j : Fin N, Complex.exp (c j * (z j : ℂ)) := by
      have hfac : ∀ j : Fin N, Complex.exp (c j * (Function.update z j₀ (z j₀ + L) j : ℂ)) =
          (if j = j₀ then Complex.exp (c j₀ * (L : ℂ)) else 1) *
            Complex.exp (c j * (z j : ℂ)) := fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; simp only [Function.update_self, ↓reduceIte]; push_cast
          rw [mul_add, Complex.exp_add, mul_comm (Complex.exp (c j₀ * (z j₀ : ℂ)))]
        · simp [hj]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1; dsimp [c, L]; split_ifs
      · rw [mul_one, show Complex.I * (Real.pi / 2) * ((N - N_L : ℕ) : ℂ) =
          ((N - N_L : ℕ) : ℂ) * (Real.pi / 2 * Complex.I) by ring,
          Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
      · rw [mul_one, show -Complex.I * (Real.pi / 2) * (N_L : ℂ) =
          (N_L : ℂ) * (-(Real.pi / 2 * Complex.I)) by ring,
          Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [hf_eq, hf_eq, hexp_upd, hph]; congr 1; dsimp only [j₀]; split_ifs
    · calc phaseLR N_L N Q * ∏ j, Complex.exp (c j * (z j : ℂ))
          = ((-Complex.I * Complex.I) ^ (N - N_L) * phaseLR N_L N Q) *
              ∏ j, Complex.exp (c j * (z j : ℂ)) := by
            rw [neg_mul, Complex.I_mul_I, neg_neg, one_pow, one_mul]
        _ = (-Complex.I) ^ (N - N_L) * phaseLR N_L N Q *
              (Complex.I ^ (N - N_L) * ∏ j, Complex.exp (c j * (z j : ℂ))) := by
            rw [mul_pow]; ring
    · calc phaseLR N_L N Q * ∏ j, Complex.exp (c j * (z j : ℂ))
          = ((Complex.I * -Complex.I) ^ N_L * phaseLR N_L N Q) *
              ∏ j, Complex.exp (c j * (z j : ℂ)) := by
            rw [mul_neg, Complex.I_mul_I, neg_neg, one_pow, one_mul]
        _ = Complex.I ^ N_L * phaseLR N_L N Q *
              ((-Complex.I) ^ N_L * ∏ j, Complex.exp (c j * (z j : ℂ))) := by
            rw [mul_pow]; ring
  have hfree : ∀ x : Fin N → ℝ, (∀ j, 0 < x j ∧ x j < L) → Function.Injective x →
      gnKineticAction (chiralityOf N_L N) (nParticleAnsatz f N_L L) x t = 0 := by
    intro x hxIoo hxinj; obtain ⟨Q, hQ⟩ := chamber_perm_of_injective hxinj
    refine gnKineticAction_nParticleAnsatz_eq_zero f N_L hxIoo hQ ?_
    have hsum : ∀ z₀ : Fin N → ℝ, DifferentiableAt ℝ (fun z : Fin N → ℝ ↦
        Complex.exp (∑ j : Fin N, c j * (z j : ℂ))) z₀ := fun z₀ ↦
      (Complex.differentiableAt_exp (𝕜 := ℝ)).comp z₀ (DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.comp z₀
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) j).differentiableAt))
    rw [show f Q = fun z ↦ (phaseLR N_L N Q *
        Complex.exp (∑ j : Fin N, c j * (z j : ℂ))) • ket (fun _ ↦ false) from
      funext fun z ↦ by rw [hf_eq, Complex.exp_sum]]
    exact ((differentiableAt_const _).mul (hsum _)).smul (differentiableAt_const _)
  have hs0 : Q₀ s₀ = ⟨N_L, hNL⟩ := by
    dsimp [Q₀]; rw [Equiv.swap_apply_left]; ext; dsimp [s₀]; omega
  have hs1 : Q₀ ⟨s₀.1 + 1, hs₀⟩ = s₀ := by dsimp [Q₀]; rw [Equiv.swap_apply_right]
  have hjk : Q₀ s₀ ≠ Q₀ ⟨s₀.1 + 1, hs₀⟩ := fun h ↦ by
    have := congrArg Fin.val (Q₀.injective h); dsimp at this; omega
  have hrel0 := hrel Q₀ s₀ hs₀ (lightConeVec N_L N x₀ t); dsimp only at hrel0
  rw [nSMatrix_of_right_left g α N_L _ (by rw [hs0]) (by rw [hs1]; dsimp [s₀]; omega)] at hrel0
  have h1 : 2 + Complex.I * (-2 : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have h2 : 2 - 3 * Complex.I * (-2 : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have h3 : 2 - Complex.I * (-2 : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have hc2 : nParticleJumpResidual 2 (g t) (Q₀ s₀) (Q₀ ⟨s₀.1 + 1, hs₀⟩)
      (f Q₀ (lightConeVec N_L N x₀ t))
      (f (Q₀ * Equiv.swap s₀ ⟨s₀.1 + 1, hs₀⟩) (lightConeVec N_L N x₀ t)) = 0 :=
    (nParticleJumpResidual_two_iff_gnSMatrix (g := g) hjk (by simp [g]) h1 h2 h3 _ _).mpr hrel0
  have hv_after : f (Q₀ * Equiv.swap s₀ ⟨s₀.1 + 1, hs₀⟩) (lightConeVec N_L N x₀ t) =
      Complex.I • f Q₀ (lightConeVec N_L N x₀ t) := by
    rw [hrel0, hf_eq, map_smul, gnSMatrix_neg2_ket_false, smul_comm]
  refine ⟨hrel, hpbc, hfree, fun _ ↦ ⟨by norm_num [x₀], by norm_num [x₀, L]⟩, hc2, fun hc1 ↦ ?_⟩
  have hsub := congrArg (fun ψ : QubitSpace N ↦ ψ.ofLp (fun _ ↦ false))
    (show nParticleJumpResidual 2 (g t) (Q₀ s₀) (Q₀ ⟨s₀.1 + 1, hs₀⟩)
          (f Q₀ (lightConeVec N_L N x₀ t))
          (f (Q₀ * Equiv.swap s₀ ⟨s₀.1 + 1, hs₀⟩) (lightConeVec N_L N x₀ t)) -
        nParticleJumpResidual 1 (g t) (Q₀ s₀) (Q₀ ⟨s₀.1 + 1, hs₀⟩)
          (f Q₀ (lightConeVec N_L N x₀ t))
          (f (Q₀ * Equiv.swap s₀ ⟨s₀.1 + 1, hs₀⟩) (lightConeVec N_L N x₀ t)) = 0 by
      rw [hc2, hc1, sub_zero])
  have hp : pauliDotOp (Q₀ s₀) (Q₀ ⟨s₀.1 + 1, hs₀⟩) (ket (fun _ ↦ false)) =
      ket (fun _ ↦ false) := by
    rw [pauliDotOp_eq_two_smul_siteSwapOp_sub_one hjk]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id,
      LinearMap.id_apply, siteSwapOp_ket_false_n]; module
  have hnz : phaseLR N_L N Q₀ ≠ 0 := by
    rw [phaseLR]; exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ by
      split_ifs <;> [exact Complex.I_ne_zero; exact one_ne_zero]
  have hprod_nz : (phaseLR N_L N Q₀ * ∏ j : Fin N, Complex.exp (c j *
      ((lightConeVec N_L N x₀ t j : ℝ) : ℂ))) ≠ 0 :=
    mul_ne_zero hnz (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.exp_ne_zero _)
  simp only [PiLp.sub_apply, nParticleJumpResidual_def, hv_after, hf_eq, map_smul, map_add, hp,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply, ↓reduceIte, PiLp.zero_apply, g, t]
    at hsub
  have hcoef : (-(1 + Complex.I)) * (phaseLR N_L N Q₀ *
      ∏ j : Fin N, Complex.exp (c j * ((lightConeVec N_L N x₀ t j : ℝ) : ℂ))) = 0 := by
    linear_combination hsub
  rcases mul_eq_zero.mp hcoef with h0 | h0
  · norm_num [Complex.ext_iff] at h0
  · exact hprod_nz h0

/-- **Literal `eq:se3p` three-particle counterexample (L252)**: specialization of
`nParticleJumpEq_literal_counterexample` to $N = 3, N_L = 2$ (one right mover and two left
movers). -/
theorem threeParticleJumpEq_literal_counterexample :
    let g : ℝ → ℂ := fun _ ↦ -2; let α : ℂ := 0; let L : ℝ := 1; let t : ℝ := 0
    let c : Fin 3 → ℂ := fun j ↦
      if j.1 < 2 then Complex.I * (Real.pi / 2) * ((3 - 2 : ℕ) : ℂ)
      else -Complex.I * (Real.pi / 2) * (2 : ℂ)
    let f : Equiv.Perm (Fin 3) → (Fin 3 → ℝ) → QubitSpace 3 := fun Q z ↦
      ((∏ p : Fin 3 × Fin 3,
          if p.1 < p.2 ∧ (Q p.1).1 < 2 ∧ 2 ≤ (Q p.2).1 then Complex.I else 1) *
        ∏ j : Fin 3, Complex.exp (c j * (z j : ℂ))) • ket (fun _ ↦ false)
    let Q₀ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let x₀ : Fin 3 → ℝ := fun _ ↦ 1 / 2
    NParticleRel g α 2 f ∧ NParticlePBC f L ∧
      (∀ x : Fin 3 → ℝ, (∀ j, 0 < x j ∧ x j < L) → Function.Injective x →
        gnKineticAction (chiralityOf 2 3) (nParticleAnsatz f 2 L) x t = 0) ∧
      (∀ j, 0 < x₀ j ∧ x₀ j < L) ∧
      nParticleJumpResidual 2 (g t) 2 1 (f Q₀ (lightConeVec 2 3 x₀ t))
        (f (Q₀ * Equiv.swap 1 2) (lightConeVec 2 3 x₀ t)) = 0 ∧
      nParticleJumpResidual 1 (g t) 2 1 (f Q₀ (lightConeVec 2 3 x₀ t))
        (f (Q₀ * Equiv.swap 1 2) (lightConeVec 2 3 x₀ t)) ≠ 0 := by
  have h := nParticleJumpEq_literal_counterexample (N := 3) (N_L := 2) (by decide) (by decide)
  dsimp only at h
  have hs0_val : (⟨2 - 1, by decide⟩ : Fin 3) = 1 := rfl
  have hs1_val : (⟨2 - 1 + 1, by decide⟩ : Fin 3) = 2 := rfl
  rw [hs0_val, hs1_val, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  simpa only [Nat.cast_ofNat] using h

end NParticleJumpResidual

attribute [nolint defsWithUnderscore]
  lightConeVec chamberIndicator nParticleAnsatz nSMatrix NParticleRel NParticlePBC nTransportOp
  nParticleJumpResidual

end Papers.arxiv_2510_14764

end
