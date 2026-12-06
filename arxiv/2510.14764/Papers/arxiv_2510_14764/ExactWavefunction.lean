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

public import PaperLib.Algebra.QuantumGroup.XXXQKZEquations
public import Papers.arxiv_2510_14764.AnalyticDifference

import PaperLib.Algebra.QuantumGroup.XXXQKZAnalyticity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exact Many-Body Wavefunction and qKZ Solution for Time-Dependent SU(2) Gross-Neveu

Formalization of the exact `N`-particle wavefunction construction from Section 3 of P. R. Pasnoori,
*Quantum Knizhnik-Zamolodchikov Equations and Integrability of Quantum Field Theories with
Time-dependent Interaction Strength* (`arXiv:2510.14764v1`, lines 415-478) under standard Lean
axioms.

## Main declarations

- Rapidities & permutations (`eq:ansatz`, L468): `rescaledRapidities`, `sitePermOp`,
  `sitePermOp_mul_xxxRMatrix`, `commute_sitePermOp_totalSpinZ`.
- Exact qKZ/separated amplitudes & wavefunction: `qkzAmplitude`, `exactAmplitude`,
  `exactWavefunction`, `qkzAmplitude_swap_adj`, `exactAmplitude_swap_adj`,
  `exactAmplitude_nParticleRel`, `qkzAmplitude_finRotate`, `exactAmplitude_finRotate`,
  `exactAmplitude_nParticlePBC`, `qkzAmplitude_solves_qkz`, `exactAmplitude_nParticle_diffEq`.
- PDE, jump & symmetries: `exactWavefunction_gnKineticAction_eq_zero`,
  `exactWavefunction_jumpResidual_eq_zero`, `totalSpinZ_exactAmplitude`,
  `totalSpinZ_exactWavefunction`, `qkzAmplitude_zero_magnon`, `exactWavefunction_zero_magnon`.
- Literal source discrepancies (L436, L439, L451 fn. 2, L458) & witness:
  `qkzEq_L436_literal_counterexample`, `qkzOp_L439_literal_counterexample`,
  `abaB_footnote2_literal_counterexample`, `ansatzState_L458_literal_counterexample`,
  `exactWavefunction_nondegenerate_witness`.
-/

public section

namespace Papers.arxiv_2510_14764

open QuantumInformation XXXSpinChain
open scoped BigOperators Topology

section RescaledRapiditiesAndPermutations

/-- Rescaled inhomogeneous rapidities $w_i = z_i / L$ ($i \ge N_L$) and
$\bar{w}_i = \bar{z}_i / L + \beta / (\alpha L)$ ($i < N_L$) (`arXiv:2510.14764v1`, L468). -/
noncomputable def rescaledRapidities (α β : ℂ) (L : ℝ) (N_L : ℕ) {N : ℕ}
    (z : Fin N → ℝ) (i : Fin N) : ℂ :=
  if i.1 < N_L then ((z i : ℂ) + β / α) / (L : ℂ) else (z i : ℂ) / (L : ℂ)

lemma rescaledRapidities_def (α β : ℂ) (L : ℝ) (N_L : ℕ) {N : ℕ} (z : Fin N → ℝ) :
    rescaledRapidities α β L N_L z = fun i : Fin N ↦
      if i.1 < N_L then ((z i : ℂ) + β / α) / (L : ℂ) else (z i : ℂ) / (L : ℂ) := by rfl

@[simp] lemma rescaledRapidities_apply (α β : ℂ) (L : ℝ) (N_L : ℕ) {N : ℕ}
    (z : Fin N → ℝ) (i : Fin N) :
    rescaledRapidities α β L N_L z i =
      if i.1 < N_L then ((z i : ℂ) + β / α) / (L : ℂ) else (z i : ℂ) / (L : ℂ) := by rfl
private lemma rescaledRapidities_update_shift (α β : ℂ) {L : ℝ} (hL : L ≠ 0) (N_L : ℕ) {N : ℕ}
    (z : Fin N → ℝ) (j : Fin N) (s : ℝ) :
    rescaledRapidities α β L N_L (Function.update z j (z j + s * L)) =
      Function.update (rescaledRapidities α β L N_L z) j
        (rescaledRapidities α β L N_L z j + (s : ℂ)) := by
  ext i; by_cases hij : i = j
  · subst hij; simp only [rescaledRapidities_apply, Function.update_self, Complex.ofReal_add,
      Complex.ofReal_mul]; split_ifs
    · field_simp [Complex.ofReal_ne_zero.mpr hL]; ring
    · field_simp [Complex.ofReal_ne_zero.mpr hL]
  · simp only [rescaledRapidities_apply, Function.update_of_ne hij]
private lemma differentiableAt_rescaledRapidities (α β : ℂ) (L : ℝ) (N_L : ℕ) {N : ℕ}
    (z : Fin N → ℝ) : DifferentiableAt ℝ (rescaledRapidities α β L N_L) z := by
  rw [differentiableAt_pi]; intro i
  have hproj : DifferentiableAt ℝ (fun w : Fin N → ℝ ↦ (w i : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).differentiableAt
  by_cases hi : i.1 < N_L
  · simpa only [rescaledRapidities_def, hi, ↓reduceIte, div_eq_mul_inv] using
      (hproj.add_const (β / α)).mul_const ((L : ℂ)⁻¹)
  · simpa only [rescaledRapidities_def, hi, ↓reduceIte, div_eq_mul_inv] using
      hproj.mul_const ((L : ℂ)⁻¹)

/-- Unitary spin-space permutation operator acting by permuting tensor sites of `QubitSpace N`.
-/
def sitePermOp {N : ℕ} (σ : Equiv.Perm (Fin N)) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ σ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sitePermOp_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (ψ : QubitSpace N) :
    sitePermOp σ ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ σ)) := by rfl

@[simp, grind =] lemma sitePermOp_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (sitePermOp σ ψ).ofLp x = ψ.ofLp (x ∘ σ) := by rfl

@[simp] theorem sitePermOp_one {N : ℕ} : sitePermOp (1 : Equiv.Perm (Fin N)) = 1 := by ext ψ x; rfl

theorem sitePermOp_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    sitePermOp (σ * τ) = sitePermOp σ * sitePermOp τ := by ext ψ x; rfl

@[simp] theorem sitePermOp_swap {N : ℕ} (i j : Fin N) :
    sitePermOp (Equiv.swap i j) = siteSwapOp i j := by
  ext ψ x; simp only [sitePermOp_apply, siteSwapOp_apply]
  exact congrArg ψ.ofLp (funext fun k ↦ by simp [bitSwap_apply])

@[simp] theorem sitePermOp_cycSuccPerm (N : ℕ) : sitePermOp (cycSuccPerm N) = cycShiftRightOp N :=
  by ext ψ x; rw [sitePermOp_apply, cycShiftRightOp_apply]; rfl

@[simp] theorem sitePermOp_cycSuccPerm_symm (N : ℕ) :
    sitePermOp (cycSuccPerm N).symm = cycShiftLeftOp N := by
  ext ψ x; rw [sitePermOp_apply, cycShiftLeftOp_apply]; rfl

/-- Site-permutation equivariance of `xxxRMatrix`: conjugating by `sitePermOp σ` transforms site
indices by `σ`. -/
theorem sitePermOp_mul_xxxRMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) (u c : ℂ) (i j : Fin N) :
    sitePermOp σ * xxxRMatrix u c i j = xxxRMatrix u c (σ i) (σ j) * sitePermOp σ := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, sitePermOp_apply,
    xxxRMatrix_apply]
  congr 2; congr 1; exact congrArg ψ.ofLp (funext fun k ↦ by
    simp only [Function.comp_apply, bitSwap_apply, Equiv.swap_apply_def, σ.injective.eq_iff]
    split_ifs <;> rfl)
private lemma sitePermOp_refVacuum {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    sitePermOp σ refVacuum = refVacuum := by
  ext x; have h : (x ∘ σ) = (fun _ ↦ false) ↔ x = fun _ ↦ false :=
    ⟨fun h ↦ funext fun k ↦ by simpa using congrFun h (σ.symm k),
      fun h ↦ funext fun _ ↦ congrFun h _⟩
  simp only [sitePermOp_apply, refVacuum_apply, h]

/-- Every site permutation commutes with the total $z$-spin `totalSpinZ N`. -/
theorem commute_sitePermOp_totalSpinZ {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Commute (sitePermOp σ) (totalSpinZ N) := by
  rw [commute_iff_eq]; ext ψ x
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, sitePermOp_apply, totalSpinZ_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, pauliZOp_apply, Function.comp_apply,
    smul_eq_mul]
  congr 1; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
private lemma nSMatrix_eq_phase_xxxRMatrix {N : ℕ} {g : ℝ → ℂ} {α β : ℂ} {L : ℝ} {N_L : ℕ}
    (hα : α ≠ 0) (hL : L ≠ 0) (z : Fin N → ℝ) (a b : Fin N)
    (hf1 : N_L ≤ a.1 → b.1 < N_L → gnCouplingParam g (z b - z a) = α * (z b - z a : ℂ) + β)
    (hf2 : a.1 < N_L → N_L ≤ b.1 → gnCouplingParam g (z a - z b) = α * (z a - z b : ℂ) + β) :
    let w := rescaledRapidities α β L N_L z; let c := Complex.I / (α * (L : ℂ))
    nSMatrix g α N_L z a b =
      (if N_L ≤ a.1 ∧ b.1 < N_L then gnPhaseFactor g (z b - z a)
        else if a.1 < N_L ∧ N_L ≤ b.1 then (gnPhaseFactor g (z a - z b))⁻¹
        else 1) • xxxRMatrix (w b - w a) c a b := by
  intro w c; by_cases ha : a.1 < N_L <;> by_cases hb : b.1 < N_L
  · rw [nSMatrix_of_left_left g α N_L z ha hb,
      sameChiralitySMatrix_eq_xxxRMatrix_rescaled hα hL (z a) (z b) a b]
    split_ifs <;> try omega
    rw [one_smul]; congr 1; simp [w, rescaledRapidities_apply, ha, hb]; ring
  · rw [nSMatrix_of_left_right g α N_L z ha (Nat.not_lt.mp hb),
      gnSMatrixInv_eq_xxxRMatrix_rescaled a b hα hL (hf2 ha (Nat.not_lt.mp hb))]
    (split_ifs <;> try omega); congr 2; simp [w, rescaledRapidities_apply, ha, hb]
  · rw [nSMatrix_of_right_left g α N_L z (Nat.not_lt.mp ha) hb,
      gnSMatrix_eq_xxxRMatrix_rescaled a b hα hL (hf1 (Nat.not_lt.mp ha) hb)]
    (split_ifs <;> try omega); congr 2; simp [w, rescaledRapidities_apply, ha, hb]
  · rw [nSMatrix_of_right_right g α N_L z (Nat.not_lt.mp ha) (Nat.not_lt.mp hb),
      sameChiralitySMatrix_eq_xxxRMatrix_rescaled hα hL (z a) (z b) a b]
    split_ifs <;> try omega
    rw [one_smul]; congr 1; simp [w, rescaledRapidities_apply, ha, hb]

end RescaledRapiditiesAndPermutations

section ExactWavefunctionAndQKZ

/-- Spin-space qKZ amplitude $A^{Q}(\bar{z}_1, \dots, z_N)$ obtained from `offShellBetheQKZ` at
`rescaledRapidities` (`arXiv:2510.14764v1`, Section 3, L457-L469). -/
noncomputable def qkzAmplitude {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ) (N_L : ℕ)
    (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ) : QubitSpace N :=
  sitePermOp (Q * Fin.revPerm)
    (offShellBetheQKZ
      (fun i ↦ rescaledRapidities α β L N_L z ((Q * (Fin.revPerm : Equiv.Perm (Fin N))) i))
      uTilde (Complex.I / (α * (L : ℂ))))

lemma qkzAmplitude_def {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ) (N_L : ℕ)
    (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ) :
    qkzAmplitude α β L uTilde N_L Q z =
      sitePermOp (Q * Fin.revPerm)
        (offShellBetheQKZ
          (fun i ↦ rescaledRapidities α β L N_L z ((Q * (Fin.revPerm : Equiv.Perm (Fin N))) i))
          uTilde (Complex.I / (α * (L : ℂ)))) := by rfl

/-- Full separated Gross-Neveu amplitude $f^Q = (\text{phase factor}) \cdot A^Q$
(`eq:separation`, L422). -/
noncomputable def exactAmplitude {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ) (N_L : ℕ)
    (h : ℝ → ℂ) (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ) : QubitSpace N :=
  exactPhaseProd L N_L h Q z • qkzAmplitude α β L uTilde N_L Q z

lemma exactAmplitude_def {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ) (N_L : ℕ)
    (h : ℝ → ℂ) (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ) :
    exactAmplitude α β L uTilde N_L h Q z =
      exactPhaseProd L N_L h Q z • qkzAmplitude α β L uTilde N_L Q z := by rfl

/-- Complete exact $N$-particle Gross-Neveu wavefunction (`eq:npwf2`, L336; Section 3, L422-L469).
-/
noncomputable def exactWavefunction {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ) (N_L : ℕ)
    (h : ℝ → ℂ) (x : Fin N → ℝ) (t : ℝ) : QubitSpace N :=
  nParticleAnsatz (exactAmplitude α β L uTilde N_L h) N_L L x t

lemma exactWavefunction_def {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ) (N_L : ℕ)
    (h : ℝ → ℂ) (x : Fin N → ℝ) (t : ℝ) :
    exactWavefunction α β L uTilde N_L h x t =
      nParticleAnsatz (exactAmplitude α β L uTilde N_L h) N_L L x t := by rfl
private lemma revPerm_mul_self {N : ℕ} : (Fin.revPerm : Equiv.Perm (Fin N)) * Fin.revPerm = 1 := by
  ext i; simp [Fin.revPerm_apply, Fin.rev_rev]
private lemma fin_revPerm_swap_adj {N : ℕ} (s : Fin N) (hs : s.1 + 1 < N) :
    let t : Fin N := Fin.revPerm ⟨s.1 + 1, hs⟩
    have ht : t.1 + 1 < N := by simp only [t, Fin.revPerm_apply, Fin.val_rev]; omega
    Fin.revPerm * Equiv.swap s ⟨s.1 + 1, hs⟩ * Fin.revPerm =
      Equiv.swap t ⟨t.1 + 1, ht⟩ ∧ (⟨t.1 + 1, ht⟩ : Fin N) = Fin.revPerm s := by
  intro t
  have ht : t.1 + 1 < N := by simp only [t, Fin.revPerm_apply, Fin.val_rev]; omega
  have hts : (⟨t.1 + 1, ht⟩ : Fin N) = Fin.revPerm s := by
    ext; simp only [t, Fin.revPerm_apply, Fin.val_rev]; omega
  refine ⟨?_, hts⟩; ext i
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Equiv.swap_apply_def, hts]
  have hrev_inj (a b : Fin N) : a.rev = b ↔ a = b.rev :=
    ⟨fun e ↦ e ▸ (Fin.rev_rev a).symm, fun e ↦ e ▸ Fin.rev_rev b⟩
  have hst : Fin.rev s ≠ t := fun e ↦ by
    have := congrArg Fin.val e; simp only [t, Fin.revPerm_apply, Fin.val_rev] at this; omega
  simp only [hrev_inj i s, hrev_inj i ⟨s.1 + 1, hs⟩, show (⟨s.1 + 1, hs⟩ : Fin N).rev = t from rfl]
  split_ifs with h1 h2 <;> [exact absurd (h1.symm.trans h2) hst; rfl; simp; simp [Fin.rev_rev]]

/-- Adjacent-site R-matrix exchange relation for `qkzAmplitude`. -/
theorem qkzAmplitude_swap_adj {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ) (N_L : ℕ)
    (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N) (z : Fin N → ℝ)
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hdiff : rescaledRapidities α β L N_L z (Q ⟨s.1 + 1, hs⟩) -
      rescaledRapidities α β L N_L z (Q s) ≠ Complex.I / (α * (L : ℂ)))
    (hwu : ∀ i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    qkzAmplitude α β L uTilde N_L (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z =
      xxxRMatrix (rescaledRapidities α β L N_L z (Q ⟨s.1 + 1, hs⟩) -
          rescaledRapidities α β L N_L z (Q s)) (Complex.I / (α * (L : ℂ)))
        (Q s) (Q ⟨s.1 + 1, hs⟩) (qkzAmplitude α β L uTilde N_L Q z) := by
  let P := Q * Fin.revPerm; let w := rescaledRapidities α β L N_L z
  let c := Complex.I / (α * (L : ℂ)); let t : Fin N := Fin.revPerm ⟨s.1 + 1, hs⟩
  have ht : t.1 + 1 < N := by change (Fin.rev ⟨s.1 + 1, hs⟩).1 + 1 < N; simp; omega
  obtain ⟨hsw_conj, hts⟩ := fin_revPerm_swap_adj s hs
  have hP_eq : (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) * Fin.revPerm = P * Equiv.swap t ⟨t.1 + 1, ht⟩ := by
    rw [← hsw_conj]; simp only [P, mul_assoc]
    rw [← mul_assoc (Fin.revPerm : Equiv.Perm (Fin N)), revPerm_mul_self, one_mul]
  have hPt : P t = Q ⟨s.1 + 1, hs⟩ := by simp [P, t]
  have hPt' : P ⟨t.1 + 1, ht⟩ = Q s := by rw [hts]; simp [P]
  have hR := xxxRMatrix_mul_offShellBetheQKZ (fun i ↦ w (P i)) uTilde c t ht hc hNM
    (by rw [hPt, hPt']; exact hdiff) (fun i γ n ↦ hwu (P i) γ n) (fun i γ n ↦ hwuc (P i) γ n)
    huuc1 huuc2
  rw [qkzAmplitude_def, qkzAmplitude_def, hP_eq, sitePermOp_mul, sitePermOp_swap,
    Module.End.mul_eq_comp, LinearMap.comp_apply]
  change sitePermOp P (siteSwapOp t ⟨t.1 + 1, ht⟩
      (offShellBetheQKZ ((fun i ↦ w (P i)) ∘ Equiv.swap t ⟨t.1 + 1, ht⟩) uTilde c)) =
    xxxRMatrix (w (Q ⟨s.1 + 1, hs⟩) - w (Q s)) c (Q s) (Q ⟨s.1 + 1, hs⟩)
      (sitePermOp P (offShellBetheQKZ (fun i ↦ w (P i)) uTilde c))
  rw [← hR, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, sitePermOp_mul_xxxRMatrix, hPt, hPt',
    xxxRMatrix_comm_indices _ c (Q ⟨s.1 + 1, hs⟩) (Q s)]; rfl

/-- Pointwise adjacent-swap scattering relation (`eq:rel1N`-`eq:rel3N`) for `exactAmplitude`. -/
theorem exactAmplitude_swap_adj {N M : ℕ} {g : ℝ → ℂ} {α β : ℂ} {L : ℝ} (hα : α ≠ 0) (hL : L ≠ 0)
    (uTilde : Fin M → ℂ) {N_L : ℕ} {h : ℝ → ℂ} (heq : AnalyticDiffEq g L h)
    (hnz : ∀ x : ℝ, gnPhaseFactor g x ≠ 0) (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N)
    (z : Fin N → ℝ) (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (haff : ∀ x : ℝ, gnCouplingParam g x = α * (x : ℂ) + β)
    (hdiff : rescaledRapidities α β L N_L z (Q ⟨s.1 + 1, hs⟩) -
      rescaledRapidities α β L N_L z (Q s) ≠ Complex.I / (α * (L : ℂ)))
    (hwu : ∀ i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    exactAmplitude α β L uTilde N_L h (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z =
      nSMatrix g α N_L z (Q s) (Q ⟨s.1 + 1, hs⟩) (exactAmplitude α β L uTilde N_L h Q z) := by
  rw [exactAmplitude_def, exactAmplitude_def, exactPhaseProd_swap_adj heq hnz Q s hs z,
    qkzAmplitude_swap_adj α β L uTilde N_L Q s hs z hc hNM hdiff hwu hwuc huuc1 huuc2,
    nSMatrix_eq_phase_xxxRMatrix (β := β) hα hL z (Q s) (Q ⟨s.1 + 1, hs⟩)
      (fun _ _ ↦ by rw [haff, Complex.ofReal_sub]) (fun _ _ ↦ by rw [haff, Complex.ofReal_sub]),
    LinearMap.smul_apply, map_smul, smul_smul]

/-- Global `NParticleRel` (`eq:rel1N`-`eq:rel3N`, L341-L350) for `exactAmplitude` whenever
`rescaledRapidities` avoids resonances across all coordinates `z : Fin N → ℝ`. -/
theorem exactAmplitude_nParticleRel {N M : ℕ} {g : ℝ → ℂ} {α β : ℂ} {L : ℝ} (hα : α ≠ 0)
    (hL : L ≠ 0) (uTilde : Fin M → ℂ) {N_L : ℕ} {h : ℝ → ℂ} (heq : AnalyticDiffEq g L h)
    (hnz : ∀ x : ℝ, gnPhaseFactor g x ≠ 0) (hc : (Complex.I / (α * (L : ℂ))).re < 0)
    (hNM : 2 * (M - 1) < N) (haff : ∀ x : ℝ, gnCouplingParam g x = α * (x : ℂ) + β)
    (hdiff : ∀ (z : Fin N → ℝ) (a b : Fin N), a ≠ b →
      rescaledRapidities α β L N_L z b - rescaledRapidities α β L N_L z a ≠
        Complex.I / (α * (L : ℂ)))
    (hwu : ∀ (z : Fin N → ℝ) i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ (z : Fin N → ℝ) i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    NParticleRel (N := N) g α N_L (exactAmplitude (N := N) α β L uTilde N_L h) :=
  (nParticleRel_def _ _ _ _).mpr fun Q s hs z ↦
    exactAmplitude_swap_adj hα hL uTilde heq hnz Q s hs z hc hNM haff
      (hdiff z (Q s) (Q ⟨s.1 + 1, hs⟩) (Q.injective.ne (Fin.ne_of_val_ne (by simp))))
      (hwu z) (hwuc z) huuc1 huuc2
private lemma finRotate_mul_revPerm {n : ℕ} :
    finRotate (n + 1) * Fin.revPerm = Fin.revPerm * (cycSuccPerm (n + 1)).symm := by
  ext i; refine i.cases (by simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]) fun j ↦ ?_
  simp only [Equiv.Perm.mul_apply, cycSuccPerm_symm_succ, Fin.revPerm_apply, finRotate_apply]
  have hj := j.isLt
  rw [Fin.val_add, Fin.val_rev, Fin.val_rev, Fin.val_castSucc, Fin.val_succ,
    show (1 : Fin (n + 1)).1 = 1 % (n + 1) by rfl, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Cyclic periodic boundary invariance of `qkzAmplitude`. -/
theorem qkzAmplitude_finRotate {N M : ℕ} (hN : 0 < N) (α β : ℂ) {L : ℝ} (hL : L ≠ 0)
    (uTilde : Fin M → ℂ) (N_L : ℕ) (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ)
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ,
      uTilde γ - uTilde β - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    qkzAmplitude α β L uTilde N_L (Q * finRotate N)
        (Function.update z (Q ⟨0, hN⟩) (z (Q ⟨0, hN⟩) + L)) =
      qkzAmplitude α β L uTilde N_L Q z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let P := Q * Fin.revPerm; let P1 := (Q * finRotate (n + 1)) * Fin.revPerm
  let w := rescaledRapidities α β L N_L z
  let w1 := rescaledRapidities α β L N_L (Function.update z (Q ⟨0, hN⟩) (z (Q ⟨0, hN⟩) + L))
  let c := Complex.I / (α * (L : ℂ))
  have hP1 : P1 = P * (cycSuccPerm (n + 1)).symm := by
    dsimp [P1, P]; rw [mul_assoc, finRotate_mul_revPerm, ← mul_assoc]
  have hw1_eq : w1 = Function.update w (Q ⟨0, hN⟩) (w (Q ⟨0, hN⟩) + 1) := by
    simpa only [Complex.ofReal_one, one_mul] using
      rescaledRapidities_update_shift α β hL N_L z (Q ⟨0, hN⟩) 1
  have hP_last : P (Fin.last n) = Q ⟨0, hN⟩ := by simp [P, Fin.revPerm_apply]
  have hrot : Fin.snoc (fun k : Fin n ↦ w1 (P1 k.succ)) (w1 (P1 0) - 1) = fun i ↦ w (P i) := by
    ext i; refine i.lastCases (by
      rw [Fin.snoc_last, hP1, Equiv.Perm.mul_apply, cycSuccPerm_symm_zero, hP_last, hw1_eq,
        Function.update_self, add_sub_cancel_right]) fun k ↦ by
      rw [Fin.snoc_castSucc, hP1, Equiv.Perm.mul_apply, cycSuccPerm_symm_succ, hw1_eq,
        Function.update_of_ne fun h ↦ Fin.castSucc_ne_last k (P.injective (h.trans hP_last.symm))]
  have hw_sh (a : ℂ) (ha : ∀ i (m : ℤ), w i - a + m ≠ 0) (i) (m : ℤ) : w1 (P1 i) - a + m ≠ 0 := by
    rw [hw1_eq]; by_cases hi : P1 i = Q ⟨0, hN⟩
    · rw [hi, Function.update_self, show w (Q ⟨0, hN⟩) + 1 - a + m =
        w (Q ⟨0, hN⟩) - a + ((m + 1 : ℤ) : ℂ) by push_cast; ring]; exact ha _ (m + 1)
    · rw [Function.update_of_ne hi]; exact ha (P1 i) m
  have hcyc := offShellBetheQKZ_cyclic (fun i ↦ w1 (P1 i)) uTilde c hc hNM
    (fun i γ m ↦ hw_sh (uTilde γ) (fun k n ↦ hwu k γ n) i m)
    (fun i γ m ↦ by
      rw [sub_sub]
      exact hw_sh (uTilde γ + c) (fun k n ↦ by rw [← sub_sub]; exact hwuc k γ n) i m)
    huu_nz huuc huuc1 huuc2
  dsimp only at hcyc; rw [hrot] at hcyc
  have hinv := congrArg (cycShiftRightOp (n + 1)) hcyc
  rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, cycShiftRightOp_mul_cycShiftLeftOp,
    Module.End.one_eq_id, LinearMap.id_apply] at hinv
  rw [qkzAmplitude_def, qkzAmplitude_def]; change sitePermOp P1 _ = sitePermOp P _
  rw [hinv, ← sitePermOp_cycSuccPerm, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
    ← sitePermOp_mul, hP1, mul_assoc,
    show (cycSuccPerm (n + 1)).symm * cycSuccPerm (n + 1) = 1 from by ext i; simp, mul_one]

/-- Pointwise cyclic PBC invariance for `exactAmplitude`. -/
theorem exactAmplitude_finRotate {N M : ℕ} (hN : 0 < N) (α β : ℂ) {L : ℝ} (hL : L ≠ 0)
    (uTilde : Fin M → ℂ) (N_L : ℕ) (h : ℝ → ℂ) (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ)
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ,
      uTilde γ - uTilde β - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    exactAmplitude α β L uTilde N_L h (Q * finRotate N)
        (Function.update z (Q ⟨0, hN⟩) (z (Q ⟨0, hN⟩) + L)) =
      exactAmplitude α β L uTilde N_L h Q z := by
  rw [exactAmplitude_def, exactAmplitude_def, exactPhaseProd_finRotate hN,
    qkzAmplitude_finRotate hN α β hL uTilde N_L Q z hc hNM hwu hwuc huu_nz huuc huuc1 huuc2]

/-- Global `NParticlePBC` (`eq:nppbc`, L361) for `exactAmplitude` whenever `rescaledRapidities`
avoids lattice poles across `Fin N → ℝ`. -/
theorem exactAmplitude_nParticlePBC {N M : ℕ} (α β : ℂ) {L : ℝ} (hL : L ≠ 0)
    (uTilde : Fin M → ℂ) (N_L : ℕ) (h : ℝ → ℂ)
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ (z : Fin N → ℝ) i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ (z : Fin N → ℝ) i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ,
      uTilde γ - uTilde β - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    NParticlePBC (N := N) (exactAmplitude (N := N) α β L uTilde N_L h) L :=
  (nParticlePBC_def _ _).mpr fun hN Q z ↦
    (exactAmplitude_finRotate hN α β hL uTilde N_L h Q z hc hNM (hwu z) (hwuc z)
      huu_nz huuc huuc1 huuc2).symm

/-- Repaired qKZ matrix difference equation (`eq:qkz`, L436 with `A^{N...1}` on both sides):
shifting $z_j \mapsto z_j - L$ in `qkzAmplitude ... Fin.revPerm z` acts by `qkzTransportOp` on
`rescaledRapidities`. -/
theorem qkzAmplitude_solves_qkz {N M : ℕ} (α β : ℂ) {L : ℝ} (hL : L ≠ 0)
    (uTilde : Fin M → ℂ) (N_L : ℕ) (z : Fin N → ℝ) (j : Fin N)
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ,
      uTilde γ - uTilde β - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0)
    (hw_diff : ∀ k : Fin N, k ≠ j →
      let w := rescaledRapidities α β L N_L z; let c := Complex.I / (α * (L : ℂ))
      w k - w j ≠ c ∧ w k - w j ≠ -c ∧ w k - w j + 1 ≠ c ∧ w k - w j + 1 ≠ -c) :
    qkzAmplitude α β L uTilde N_L Fin.revPerm (Function.update z j (z j - L)) =
      qkzTransportOp (rescaledRapidities α β L N_L z) (Complex.I / (α * (L : ℂ))) j
        (qkzAmplitude α β L uTilde N_L Fin.revPerm z) := by
  have hupd : rescaledRapidities α β L N_L (Function.update z j (z j - L)) = Function.update
      (rescaledRapidities α β L N_L z) j (rescaledRapidities α β L N_L z j - 1) := by
    simpa [sub_eq_add_neg] using rescaledRapidities_update_shift α β hL N_L z j (-1)
  simp only [qkzAmplitude_def, revPerm_mul_self, sitePermOp_one, Module.End.one_eq_id,
    LinearMap.id_apply, hupd]
  exact offShellBetheQKZ_solves_qkz (rescaledRapidities α β L N_L z) uTilde
    (Complex.I / (α * (L : ℂ))) j hc hNM hwu hwuc huu_nz huuc huuc1 huuc2 hw_diff

/-- Full $N$-particle matrix difference equation (`eq:diffeq1`, L365) for `exactAmplitude`. -/
theorem exactAmplitude_nParticle_diffEq {N M : ℕ} (hN : 0 < N) {g : ℝ → ℂ} {α β : ℂ} {L : ℝ}
    (hα : α ≠ 0) (hL : L ≠ 0) (uTilde : Fin M → ℂ) {N_L : ℕ} {h : ℝ → ℂ}
    (heq : AnalyticDiffEq g L h) (hnz : ∀ x : ℝ, gnPhaseFactor g x ≠ 0)
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (haff : ∀ x : ℝ, gnCouplingParam g x = α * (x : ℂ) + β)
    (hdiff : ∀ (z : Fin N → ℝ) (a b : Fin N), a ≠ b →
      rescaledRapidities α β L N_L z b - rescaledRapidities α β L N_L z a ≠
        Complex.I / (α * (L : ℂ)))
    (hwu : ∀ (z : Fin N → ℝ) i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ (z : Fin N → ℝ) i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ,
      uTilde γ - uTilde β - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0)
    (z : Fin N → ℝ) (j : Fin N) :
    exactAmplitude α β L uTilde N_L h Fin.revPerm (Function.update z j (z j - L)) =
      nTransportOp g α N_L L z j (exactAmplitude α β L uTilde N_L h Fin.revPerm z) :=
  nParticle_diffEq hN
    (exactAmplitude_nParticleRel hα hL uTilde heq hnz hc hNM haff hdiff hwu hwuc huuc1 huuc2)
    (exactAmplitude_nParticlePBC α β hL uTilde N_L h hc hNM hwu hwuc huu_nz huuc huuc1 huuc2) z j

end ExactWavefunctionAndQKZ

section KineticJumpAndSymmetries

/-- Real differentiability of `qkzAmplitude α β L uTilde N_L Q` at non-resonant `z`. -/
theorem differentiableAt_qkzAmplitude {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ) (N_L : ℕ)
    (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ)
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    DifferentiableAt ℝ (qkzAmplitude α β L uTilde N_L Q) z := by
  let P := Q * Fin.revPerm
  let T : (Fin N → ℝ) → (Fin N → ℂ) := fun w i ↦ rescaledRapidities α β L N_L w (P i)
  have hT := differentiableAt_pi.mpr fun i ↦
    differentiableAt_pi.mp (differentiableAt_rescaledRapidities α β L N_L z) (P i)
  have hB : DifferentiableAt ℝ
      (fun w ↦ offShellBetheQKZ w uTilde (Complex.I / (α * (L : ℂ)))) (T z) :=
    (differentiableAt_offShellBetheQKZ (T z) uTilde (Complex.I / (α * (L : ℂ))) hc hNM
      (fun i γ n ↦ hwu (P i) γ n) (fun i γ n ↦ hwuc (P i) γ n) huuc1 huuc2).restrictScalars ℝ
  exact (((LinearMap.toContinuousLinearMap (sitePermOp P)).restrictScalars ℝ).differentiableAt).comp
    z (hB.comp z hT)

/-- Real differentiability of `exactAmplitude α β L uTilde N_L h Q` at non-resonant `z`. -/
theorem differentiableAt_exactAmplitude {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ)
    (N_L : ℕ) {h : ℝ → ℂ} (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ)
    (hd : ∀ r l : Fin N, N_L ≤ r.1 → l.1 < N_L →
      DifferentiableAt ℝ h (if Q.symm r < Q.symm l then z l - z r else z l - z r + L))
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    DifferentiableAt ℝ (exactAmplitude α β L uTilde N_L h Q) z :=
  (differentiableAt_exactPhaseProd L N_L Q hd).smul
    (differentiableAt_qkzAmplitude α β L uTilde N_L Q z hc hNM hwu hwuc huuc1 huuc2)

/-- Off collision hyperplanes inside $(0, L)^N$, `exactWavefunction` solves the free $N$-particle
Gross-Neveu kinetic equation (`eq:senp`, L331). -/
theorem exactWavefunction_gnKineticAction_eq_zero {N M : ℕ} (α β : ℂ) {L : ℝ}
    (uTilde : Fin M → ℂ) (N_L : ℕ) {h : ℝ → ℂ} {x : Fin N → ℝ} {t : ℝ} {Q : Equiv.Perm (Fin N)}
    (hIoo : ∀ j : Fin N, 0 < x j ∧ x j < L) (hx : ∀ j k : Fin N, j < k → x (Q j) < x (Q k))
    (hd : ∀ r l : Fin N, N_L ≤ r.1 → l.1 < N_L → let z := lightConeVec N_L N x t
      DifferentiableAt ℝ h (if Q.symm r < Q.symm l then z l - z r else z l - z r + L))
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ i γ n,
      rescaledRapidities α β L N_L (lightConeVec N_L N x t) i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n, rescaledRapidities α β L N_L (lightConeVec N_L N x t) i -
      uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    gnKineticAction (chiralityOf N_L N) (exactWavefunction α β L uTilde N_L h) x t = 0 :=
  gnKineticAction_nParticleAnsatz_eq_zero (exactAmplitude α β L uTilde N_L h) N_L hIoo hx
    (differentiableAt_exactAmplitude α β L uTilde N_L Q _ hd hc hNM hwu hwuc huuc1 huuc2)

/-- Distributional $\delta(x_j - x_k)$ jump condition (`eq:senp`, L331 with Hamiltonian-consistent
$c = 2$): for any adjacent opposite-chirality pair crossing at $x_j = x_k$, `nParticleJumpResidual`
vanishes between the adjacent chamber values of `exactAmplitude`. -/
theorem exactWavefunction_jumpResidual_eq_zero {N M : ℕ} {g : ℝ → ℂ} {α β : ℂ} {L : ℝ}
    (hα : α ≠ 0) (hL : L ≠ 0) (uTilde : Fin M → ℂ) {N_L : ℕ} {h : ℝ → ℂ}
    (heq : AnalyticDiffEq g L h) (hnz : ∀ x : ℝ, gnPhaseFactor g x ≠ 0)
    (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N) {x : Fin N → ℝ} {t : ℝ}
    (hj : N_L ≤ (Q s).1) (hk : (Q ⟨s.1 + 1, hs⟩).1 < N_L) (hxeq : x (Q s) = x (Q ⟨s.1 + 1, hs⟩))
    (hg0 : g t ≠ 0) (hg1 : 2 + Complex.I * g t ≠ 0) (hg2 : 2 - 3 * Complex.I * g t ≠ 0)
    (hg3 : 2 - Complex.I * g t ≠ 0) (hc : (Complex.I / (α * (L : ℂ))).re < 0)
    (hNM : 2 * (M - 1) < N) (haff : ∀ y : ℝ, gnCouplingParam g y = α * (y : ℂ) + β)
    (hdiff : rescaledRapidities α β L N_L (lightConeVec N_L N x t) (Q ⟨s.1 + 1, hs⟩) -
      rescaledRapidities α β L N_L (lightConeVec N_L N x t) (Q s) ≠ Complex.I / (α * (L : ℂ)))
    (hwu : ∀ i γ n,
      rescaledRapidities α β L N_L (lightConeVec N_L N x t) i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n, rescaledRapidities α β L N_L (lightConeVec N_L N x t) i -
      uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    let j := Q s; let k := Q ⟨s.1 + 1, hs⟩; let z := lightConeVec N_L N x t
    nParticleJumpResidual 2 (g t) j k (exactAmplitude α β L uTilde N_L h Q z)
      (exactAmplitude α β L uTilde N_L h (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z) = 0 := by
  intro j k z
  have hrel := exactAmplitude_swap_adj hα hL uTilde heq hnz Q s hs z hc hNM haff hdiff
    hwu hwuc huuc1 huuc2
  rw [nSMatrix_of_right_left g α N_L z hj hk] at hrel
  have harg : (z k - z j) / 2 = t := by
    change (lightConeVec N_L N x t k - lightConeVec N_L N x t j) / 2 = t
    rw [lightConeVec_apply, lightConeVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), lightConeL_apply, lightConeR_apply, hxeq]
    ring
  rw [← harg] at hg0 hg1 hg2 hg3 ⊢
  exact (nParticleJumpResidual_two_iff_gnSMatrix (fun e ↦ by omega) hg0 hg1 hg2 hg3 _ _).mpr hrel

/-- Spin-weight conservation for `qkzAmplitude` (`arXiv:2510.14764v1`, L447). -/
theorem totalSpinZ_qkzAmplitude {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ) (N_L : ℕ)
    (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ)
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    totalSpinZ N (qkzAmplitude α β L uTilde N_L Q z) =
      ((N : ℂ) / 2 - (M : ℂ)) • qkzAmplitude α β L uTilde N_L Q z := by
  let P := Q * Fin.revPerm
  rw [qkzAmplitude_def, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
    ← (commute_sitePermOp_totalSpinZ P).eq, Module.End.mul_eq_comp, LinearMap.comp_apply,
    totalSpinZ_offShellBetheQKZ (fun i ↦ rescaledRapidities α β L N_L z (P i)) uTilde
      (Complex.I / (α * (L : ℂ))) hc hNM (fun i γ n ↦ hwu (P i) γ n)
      (fun i γ n ↦ hwuc (P i) γ n) huuc1 huuc2, map_smul]

/-- Spin-weight conservation for `exactAmplitude` (`arXiv:2510.14764v1`, L447). -/
theorem totalSpinZ_exactAmplitude {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ) (N_L : ℕ)
    (h : ℝ → ℂ) (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ)
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ i γ n, rescaledRapidities α β L N_L z i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n,
      rescaledRapidities α β L N_L z i - uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    totalSpinZ N (exactAmplitude α β L uTilde N_L h Q z) =
      ((N : ℂ) / 2 - (M : ℂ)) • exactAmplitude α β L uTilde N_L h Q z := by
  rw [exactAmplitude_def, map_smul,
    totalSpinZ_qkzAmplitude α β L uTilde N_L Q z hc hNM hwu hwuc huuc1 huuc2, smul_comm]

/-- Spin-weight conservation for the full exact wavefunction (`arXiv:2510.14764v1`, L447):
$S^z |\Psi\rangle = \left(\frac{N}{2} - M\right) |\Psi\rangle$. -/
theorem totalSpinZ_exactWavefunction {N M : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin M → ℂ)
    (N_L : ℕ) (h : ℝ → ℂ) (x : Fin N → ℝ) (t : ℝ)
    (hc : (Complex.I / (α * (L : ℂ))).re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ i γ n,
      rescaledRapidities α β L N_L (lightConeVec N_L N x t) i - uTilde γ + (n : ℤ) ≠ 0)
    (hwuc : ∀ i γ n, rescaledRapidities α β L N_L (lightConeVec N_L N x t) i -
      uTilde γ - Complex.I / (α * (L : ℂ)) + (n : ℤ) ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j - Complex.I / (α * (L : ℂ)) + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ,
      uTilde i - uTilde j + Complex.I / (α * (L : ℂ)) + 1 + n ≠ 0) :
    totalSpinZ N (exactWavefunction α β L uTilde N_L h x t) =
      ((N : ℂ) / 2 - (M : ℂ)) • exactWavefunction α β L uTilde N_L h x t := by
  have hreal (r : ℝ) (v : QubitSpace N) : totalSpinZ N (r • v) = r • totalSpinZ N v := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  rw [exactWavefunction_def, nParticleAnsatz_def, hreal, map_sum]; simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [hreal, totalSpinZ_exactAmplitude α β L uTilde N_L h Q _ hc hNM hwu hwuc huuc1 huuc2,
    smul_comm (chamberIndicator Q x : ℝ), smul_comm]

/-- In the zero-magnon sector $M = 0$, `qkzAmplitude` reduces identically to `refVacuum`
(`arXiv:2510.14764v1`, L444-L446). -/
theorem qkzAmplitude_zero_magnon {N : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin 0 → ℂ) (N_L : ℕ)
    (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ) :
    qkzAmplitude α β L uTilde N_L Q z = refVacuum := by
  rw [qkzAmplitude_def, offShellBetheQKZ_zero, sitePermOp_refVacuum]

/-- In the zero-magnon sector $M = 0$, `exactWavefunction` is a pure scalar multiple of the
ferromagnetic reference vacuum `refVacuum` (`arXiv:2510.14764v1`, L444-L446). -/
theorem exactWavefunction_zero_magnon {N : ℕ} (α β : ℂ) (L : ℝ) (uTilde : Fin 0 → ℂ)
    (N_L : ℕ) (h : ℝ → ℂ) (x : Fin N → ℝ) (t : ℝ) :
    exactWavefunction α β L uTilde N_L h x t =
      (((∏ j : Fin N, intervalCutoff L (x j) : ℝ) : ℂ) *
        ∑ Q : Equiv.Perm (Fin N), (chamberIndicator Q x : ℂ) *
          exactPhaseProd L N_L h Q (lightConeVec N_L N x t)) • refVacuum := by
  rw [exactWavefunction_def, nParticleAnsatz_def, ← Complex.coe_smul, mul_smul, Finset.sum_smul]
  congr 1; refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [exactAmplitude_def, qkzAmplitude_zero_magnon, ← Complex.coe_smul, smul_smul]

end KineticJumpAndSymmetries

section LiteralDiscrepancyCounterexamples

private lemma complex_re_ne_zero {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 :=
  fun e ↦ h (by rw [e, Complex.zero_re])
private lemma complex_im_ne_zero {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 :=
  fun e ↦ h (by rw [e, Complex.zero_im])
private lemma complex_re_le_norm {z : ℂ} (r : ℝ) (h : r ≤ |z.re|) : r ≤ ‖z‖ :=
  h.trans (Complex.abs_re_le_norm _)
private lemma complex_norm_le_re_im {z : ℂ} (r : ℝ) (h : |z.re| + |z.im| ≤ r) : ‖z‖ ≤ r :=
  (Complex.norm_le_abs_re_add_abs_im _).trans h

private lemma complex_re_unit_add_int_ne_zero {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) (n : ℤ) :
    z + n ≠ 0 := complex_re_ne_zero fun e ↦ by
  simp only [Complex.add_re, Complex.intCast_re] at e
  rcases le_or_gt (0 : ℤ) n with hn | hn
  · linarith [show (0 : ℝ) ≤ n by exact_mod_cast hn]
  · linarith [show (n : ℝ) ≤ -1 by exact_mod_cast (by omega : n ≤ -1)]
private lemma complex_norm_add_nat_ge (z : ℂ) (n : ℕ) (h0 : 0 ≤ z.re) :
    z.re + n ≤ ‖z + (n : ℤ)‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp only [Complex.add_re, Int.cast_natCast, Complex.natCast_re,
    abs_of_nonneg (add_nonneg h0 (Nat.cast_nonneg n))]; rfl
private lemma complex_norm_add_negSucc_ge (z : ℂ) (j : ℕ) (h1 : z.re ≤ 1) :
    (j : ℝ) + 1 - z.re ≤ ‖z + (Int.negSucc j : ℤ)‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp only [Complex.add_re, Complex.intCast_re, Int.negSucc_eq]
  push_cast; rw [abs_of_nonpos (by linarith)]; ring_nf; rfl
private lemma norm_add_nat1 {z : ℂ} (hz : 0 ≤ z.re) (k : ℕ) : 1 ≤ ‖z + ((k + 1 : ℕ) : ℤ)‖ := by
  have := complex_norm_add_nat_ge z (k + 1) hz
  linarith [show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k]
private lemma norm_add_nat2 {z : ℂ} (hz : 0 ≤ z.re) (k : ℕ) :
    1 ≤ ‖z + ((k + 1 : ℕ) : ℤ) + 1‖ := by
  rw [show z + ((k + 1 : ℕ) : ℤ) + 1 = z + ((k + 2 : ℕ) : ℤ) by push_cast; ring]
  exact norm_add_nat1 hz (k + 1)
private lemma norm_add_neg1 {z : ℂ} (hz : z.re ≤ 1) (j : ℕ) :
    1 ≤ ‖z + (Int.negSucc (j + 1) : ℤ)‖ := by
  have := complex_norm_add_negSucc_ge z (j + 1) hz
  linarith [show (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos j]
private lemma norm_add_neg2 {z : ℂ} (hz : z.re ≤ 1) (j : ℕ) :
    1 ≤ ‖z + (Int.negSucc (j + 2) : ℤ) + 1‖ := by
  rw [show z + (Int.negSucc (j + 2) : ℤ) + 1 = z + (Int.negSucc (j + 1) : ℤ) by
    simp only [Int.negSucc_eq]; push_cast; ring]
  exact norm_add_neg1 hz j
private lemma two_site_im_nonres (w : Fin 2 → ℂ) (uTilde : Fin 1 → ℂ)
    (hw : ∀ i : Fin 2, (w i).im = 0 ∨ (w i).im = 1 / 10) (hu : uTilde 0 = Complex.I / 20) :
    (∀ (i : Fin 2) (β : Fin 1) (n : ℤ), w i - uTilde β + n ≠ 0) ∧
    (∀ (i : Fin 2) (β : Fin 1) (n : ℤ), w i - uTilde β - (-1) + n ≠ 0) := by
  have hwu (i : Fin 2) (β : Fin 1) (n : ℤ) : w i - uTilde β + n ≠ 0 := complex_im_ne_zero (by
    rw [Subsingleton.elim β 0, Complex.add_im, Complex.sub_im, hu, Complex.intCast_im, add_zero]
    rcases hw i with h | h <;> simp [h]; norm_num)
  exact ⟨hwu, fun i β n ↦ by
    rw [show w i - uTilde β - (-1) + n = w i - uTilde β + ((n + 1 : ℤ) : ℂ) by push_cast; ring]
    exact hwu i β (n + 1)⟩
private lemma tel_sum_range_le_one (h : ℕ → ℝ)
    (hh : ∀ k : ℕ, h k ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) (m : ℕ) :
    ∑ k ∈ Finset.range m, h k ≤ 1 := by
  have htel : ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) =
      1 - 1 / ((m : ℝ) + 1) := by
    simpa using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) m
  exact (Finset.sum_le_sum fun k _ ↦ (hh k).trans_eq (by push_cast; ring_nf)).trans
    (htel.le.trans (sub_le_self _ (by positivity)))
private lemma norm_inv_mul_three_le {a b c : ℂ} {ra rb rc C : ℝ} (ha : ra ≤ ‖a‖)
    (hb : rb ≤ ‖b‖) (hc : rc ≤ ‖c‖) (hra : 0 < ra) (hrb : 0 < rb) (hrc : 0 < rc)
    (hC : (ra * rb * rc)⁻¹ ≤ C) : ‖((a * b * c)⁻¹ : ℂ)‖ ≤ C := by
  rw [norm_inv, norm_mul, norm_mul]
  exact (inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul ha hb hrb.le (by positivity))
    hc hrc.le (by positivity))).trans hC
private lemma sum_int_pos_le {g : ℤ → ℝ} {A : ℝ} (hA : 0 ≤ A) (h0 : g 0 ≤ A)
    (hk : ∀ k : ℕ, g ((k + 1 : ℕ) : ℤ) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) (m : ℕ) :
    ∑ k ∈ Finset.range m, g k ≤ A + 1 := by
  rcases m with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty]; linarith
  · rw [Finset.sum_range_succ']; simp only [Nat.cast_zero]
    linarith [h0, tel_sum_range_le_one (fun k ↦ g ((k + 1 : ℕ) : ℤ)) hk m]
private lemma sum_int_neg_le {g : ℤ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : g (Int.negSucc 0) ≤ A) (h1 : g (Int.negSucc 1) ≤ B)
    (hk : ∀ j : ℕ, g (Int.negSucc (j + 2)) ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) (m : ℕ) :
    ∑ k ∈ Finset.range m, g (Int.negSucc k) ≤ A + B + 1 := by
  rcases m with _ | _ | m
  · simp only [Finset.range_zero, Finset.sum_empty]; linarith
  · rw [Finset.sum_range_one]; linarith
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    linarith [h0, h1, tel_sum_range_le_one (fun j ↦ g (Int.negSucc (j + 2))) hk m]
private lemma norm_tsum_int_contra {f : ℤ → ℂ} (hf : Summable f) (n₀ : ℤ) {M C₁ C₂ : ℝ}
    (hM : M ≤ ‖f n₀‖)
    (hpos : ∀ m : ℕ, ∑ k ∈ Finset.range m, ‖if (k : ℤ) = n₀ then 0 else f k‖ ≤ C₁)
    (hneg : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, ‖if Int.negSucc k = n₀ then 0 else f (Int.negSucc k)‖ ≤ C₂)
    (hMR : C₁ + C₂ < M) : ∑' n : ℤ, f n ≠ 0 := by
  intro hz; have hsplit := hf.tsum_eq_add_tsum_ite n₀; rw [hz] at hsplit
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hsplit.symm); rw [norm_neg] at hnorm
  obtain ⟨hg_sum, hg_bd⟩ := tsum_int_nonneg_le_of_sum_range_le
    (fun n ↦ ‖if n = n₀ then (0 : ℂ) else f n‖) (fun _ ↦ norm_nonneg _) hpos hneg
  linarith [(norm_tsum_le_tsum_norm hg_sum).trans hg_bd]
private lemma inv_shift_pair_bounds {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) (rem : ℤ → ℂ)
    (hpos : ∀ k : ℕ, 1 ≤ ‖rem ((k + 1 : ℕ) : ℤ)‖)
    (hneg : ∀ j : ℕ, 1 ≤ ‖rem (Int.negSucc (j + 2))‖) :
    let q : ℤ → ℂ := fun n ↦ ((z + n) * (z + n + 1) * rem n)⁻¹
    Summable q ∧ (∀ k : ℕ, ‖q ((k + 1 : ℕ) : ℤ)‖ ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) ∧
      (∀ j : ℕ, ‖q (Int.negSucc (j + 2))‖ ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
  intro q
  have hp : ∀ k : ℕ, ‖q ((k + 1 : ℕ) : ℤ)‖ ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := fun k ↦ by
    have ha := complex_norm_add_nat_ge z (k + 1) hz0.le
    have hb := complex_norm_add_nat_ge z (k + 2) hz0.le
    rw [show q ((k + 1 : ℕ) : ℤ) = ((z + ((k + 1 : ℕ) : ℤ)) *
        (z + ((k + 2 : ℕ) : ℤ)) * rem ((k + 1 : ℕ) : ℤ))⁻¹ by dsimp [q]; push_cast; ring_nf]
    exact norm_inv_mul_three_le (ra := (k : ℝ) + 1) (rb := (k : ℝ) + 2) (rc := 1)
      (by push_cast at ha ⊢; linarith) (by push_cast at hb ⊢; linarith) (hpos k)
      (by positivity) (by positivity) zero_lt_one (by rw [mul_one]; field_simp; ring_nf; rfl)
  have hn : ∀ j : ℕ, ‖q (Int.negSucc (j + 2))‖ ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := fun j ↦ by
    have ha := complex_norm_add_negSucc_ge z (j + 1) hz1.le
    have hb := complex_norm_add_negSucc_ge z (j + 2) hz1.le
    rw [show q (Int.negSucc (j + 2)) = ((z + (Int.negSucc (j + 1) : ℤ)) *
        (z + (Int.negSucc (j + 2) : ℤ)) * rem (Int.negSucc (j + 2)))⁻¹ by
      dsimp [q]; simp only [Int.negSucc_eq]; push_cast; ring_nf]
    exact norm_inv_mul_three_le (ra := (j : ℝ) + 1) (rb := (j : ℝ) + 2) (rc := 1)
      (by push_cast at ha ⊢; linarith) (by push_cast at hb ⊢; linarith) (hneg j)
      (by positivity) (by positivity) zero_lt_one (by rw [mul_one]; field_simp; ring_nf; rfl)
  exact ⟨(tsum_int_nonneg_le_of_sum_range_le (fun n ↦ ‖q n‖) (fun _ ↦ norm_nonneg _)
    (sum_int_pos_le (g := fun n ↦ ‖q n‖) (norm_nonneg _) le_rfl hp)
    (sum_int_neg_le (g := fun n ↦ ‖q n‖) (norm_nonneg _)
      (norm_nonneg _) le_rfl le_rfl hn)).1.of_norm, hp, hn⟩
private lemma inv_shift_pair_m1_ne_zero {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) (rem : ℤ → ℂ)
    (hpos : ∀ k : ℕ, 1 ≤ ‖rem ((k + 1 : ℕ) : ℤ)‖) (hneg : ∀ j : ℕ, 1 ≤ ‖rem (Int.negSucc (j + 2))‖)
    {M C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hM : M ≤ ‖((z + (-1 : ℤ)) * (z + (-1 : ℤ) + 1) * rem (-1))⁻¹‖)
    (h0 : ‖(z * (z + 1) * rem 0)⁻¹‖ ≤ C₀)
    (hm2 : ‖((z + (-2 : ℤ)) * (z + (-2 : ℤ) + 1) * rem (-2))⁻¹‖ ≤ C₁)
    (hstrict : C₀ + C₁ + 2 < M) :
    (Summable fun n : ℤ ↦ ((z + n) * (z + n + 1) * rem n)⁻¹) ∧
      ∑' n : ℤ, ((z + n) * (z + n + 1) * rem n)⁻¹ ≠ 0 := by
  let f : ℤ → ℂ := fun n ↦ ((z + n) * (z + n + 1) * rem n)⁻¹
  obtain ⟨hf_sum, hp, hn⟩ := inv_shift_pair_bounds hz0 hz1 rem hpos hneg
  let g : ℤ → ℝ := fun n ↦ ‖if n = -1 then (0 : ℂ) else f n‖
  refine ⟨hf_sum, norm_tsum_int_contra hf_sum (-1) hM
    (sum_int_pos_le (g := g) hC₀ (by simpa [g, f] using h0) fun k ↦ by
      simpa only [g, show ((k + 1 : ℕ) : ℤ) ≠ -1 by omega, ↓reduceIte] using hp k)
    (sum_int_neg_le (g := g) le_rfl hC₁ (by simp [g]) (by simpa [g, f] using hm2) fun j ↦ by
      simpa only [g, show Int.negSucc (j + 2) ≠ -1 by omega, ↓reduceIte] using hn j) (by linarith)⟩
private lemma inv_mul_three_ge_of_le {a b c : ℂ} {ra rb rc M : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hra : ‖a‖ ≤ ra) (hrb : ‖b‖ ≤ rb) (hrc : ‖c‖ ≤ rc) (hM : M ≤ (ra * rb * rc)⁻¹) :
    M ≤ ‖((a * b * c)⁻¹ : ℂ)‖ := by
  rw [norm_inv]
  refine hM.trans (inv_anti₀ (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero ha hb) hc)) ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul hra hrb (norm_nonneg _) ((norm_nonneg a).trans hra)) hrc
    (norm_nonneg _) (mul_nonneg ((norm_nonneg a).trans hra) ((norm_nonneg b).trans hrb))
private lemma gammaShiftRatio_neg_one {z : ℂ} (hnz : ∀ m : ℕ, z + m ≠ 0) :
    Complex.gammaShiftRatio z (-1) = z⁻¹ := by
  rw [Complex.gammaShiftRatio_def, sub_neg_eq_add, Complex.Gamma_add_one _ (by simpa using hnz 0),
    div_mul_cancel_right₀ (Complex.Gamma_ne_zero fun m e ↦ hnz m (by linear_combination e))]
private lemma spinLoweringOp_refVacuum_one {N : ℕ} {i : Fin N} {x : Fin N → Bool}
    (h : x i = true ∧ ∀ k, bitFlip i x k = false) : (spinLoweringOp i refVacuum).ofLp x = 1 := by
  simp only [spinLoweringOp_apply, refVacuum_apply, h.1, ↓reduceIte, funext h.2]
private lemma spinLoweringOp_refVacuum_zero {N : ℕ} {i : Fin N} {x : Fin N → Bool}
    (h : x i = false) : (spinLoweringOp i refVacuum).ofLp x = 0 := by
  simp [spinLoweringOp_apply, h]
private lemma two_site_single_magnon_terms (w : Fin 2 → ℂ) (uTilde : Fin 1 → ℂ)
    (hwu : ∀ (i : Fin 2) (n : ℤ), w i - uTilde 0 + n ≠ 0)
    (hwuc : ∀ (i : Fin 2) (n : ℤ), w i - uTilde 0 + n + 1 ≠ 0) (l : Fin 1 → ℤ) :
    let n := l 0
    (offShellBetheTerm w uTilde (-1) l).ofLp ![true, false] =
      ((w 0 - uTilde 0 + n) * (w 0 - uTilde 0 + n + 1) * (w 1 - uTilde 0 + n + 1))⁻¹ ∧
    (offShellBetheTerm w uTilde (-1) l).ofLp ![false, true] =
      ((w 0 - uTilde 0 + n) * (w 1 - uTilde 0 + n) * (w 1 - uTilde 0 + n + 1))⁻¹ := by
  intro n
  have hl : (fun β : Fin 1 ↦ uTilde β - (l β : ℂ)) = fun _ ↦ uTilde 0 - (n : ℂ) :=
    funext fun β ↦ by rw [Subsingleton.elim β 0]
  have hgam : ∀ i : Fin 2, Complex.gammaShiftRatio (w i - uTilde 0 + n) (-1) =
      (w i - uTilde 0 + n)⁻¹ := fun i ↦
    gammaShiftRatio_neg_one fun m e ↦ hwu i (n + m) (by push_cast; linear_combination e)
  have hsc : offShellBetheScalar w (fun _ : Fin 1 ↦ uTilde 0 - (n : ℂ)) (-1) =
      (w 0 - uTilde 0 + n)⁻¹ * (w 1 - uTilde 0 + n)⁻¹ := by
    rw [offShellBetheScalar_def, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one,
      Fin.prod_univ_one, show Finset.Ioi (0 : Fin 1) = ∅ by ext i; simp [Subsingleton.elim i 0],
      Finset.prod_empty, mul_one]
    simp only [show ∀ i : Fin 2, w i - (uTilde 0 - (n : ℂ)) = w i - uTilde 0 + n by intro i; ring,
      hgam]
  have hab : abaBProd w (fun _ : Fin 1 ↦ uTilde 0 - (n : ℂ)) (-1) refVacuum =
      abaB w (uTilde 0 - (n : ℂ)) (-1) refVacuum := by rw [abaBProd_def]; simp [List.finRange_succ]
  rw [offShellBetheTerm_def, hl, hab, abaB_apply_refVacuum w (u := uTilde 0 - (n : ℂ)) (c := -1)
    (fun k e ↦ hwuc k n (by linear_combination e)), Fin.sum_univ_two,
    show Finset.Ioi (0 : Fin 2) = {1} by ext i; fin_cases i <;> simp,
    show Finset.Ioi (1 : Fin 2) = ∅ by ext i; fin_cases i <;> simp,
    Finset.prod_singleton, Finset.prod_empty, mul_one, hsc]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sub_neg_eq_add, neg_neg,
    show w 0 - (uTilde 0 - (n : ℂ)) = w 0 - uTilde 0 + n by ring,
    show w 1 - (uTilde 0 - (n : ℂ)) = w 1 - uTilde 0 + n by ring,
    spinLoweringOp_refVacuum_one (i := (0 : Fin 2)) (x := ![true, false]) (by decide),
    spinLoweringOp_refVacuum_one (i := (1 : Fin 2)) (x := ![false, true]) (by decide),
    spinLoweringOp_refVacuum_zero (i := (1 : Fin 2)) (x := ![true, false]) (by decide),
    spinLoweringOp_refVacuum_zero (i := (0 : Fin 2)) (x := ![false, true]) (by decide),
    mul_one, mul_zero, add_zero, zero_add]
  exact ⟨by field_simp [hwu 0 n, hwuc 0 n, hwu 1 n, hwuc 1 n],
    by field_simp [hwu 0 n, hwu 1 n, hwuc 1 n]⟩
private lemma two_site_witness_qkz_setup {α β : ℂ} {L : ℝ} {uTilde : Fin 1 → ℂ} {z : Fin 2 → ℝ}
    {w : Fin 2 → ℂ} {c : ℂ} (hα : α = -Complex.I) (hβ : β = 1 / 10) (hL : L = 1)
    (hu : uTilde = fun _ ↦ Complex.I / 20) (hz : z = ![1 / 10, 1 / 2])
    (hw : w = rescaledRapidities α β L 1 z) (hc : c = Complex.I / (α * (L : ℂ))) :
    w 0 = 1 / 10 + Complex.I / 10 ∧ w 1 = 1 / 2 ∧
    qkzTransportOp w c 1 = xxxRMatrix (w 0 - w 1) (-1) 1 0 ∧
    qkzAmplitude α β L uTilde 1 Fin.revPerm z = offShellBetheQKZ w uTilde (-1) ∧
    qkzAmplitude α β L uTilde 1 (1 : Equiv.Perm (Fin 2)) z =
      xxxRMatrix (w 0 - w 1) (-1) 1 0 (offShellBetheQKZ w uTilde (-1)) ∧
    qkzAmplitude α β L uTilde 1 Fin.revPerm (Function.update z 1 (z 1 - L)) =
      xxxRMatrix (w 0 - w 1) (-1) 1 0 (offShellBetheQKZ w uTilde (-1)) := by
  subst hα hβ hL hu hz hw hc
  set z : Fin 2 → ℝ := ![1 / 10, 1 / 2]; set uTilde : Fin 1 → ℂ := fun _ ↦ Complex.I / 20
  set w := rescaledRapidities (-Complex.I) (1 / 10) 1 1 z
  set c := Complex.I / (-Complex.I * (1 : ℝ))
  have hc_val : c = -1 := by simp [c]
  have hw0 : w 0 = 1 / 10 + Complex.I / 10 := by
    simp only [w, z, rescaledRapidities_apply, Matrix.cons_val_zero]; norm_num
    rw [div_eq_mul_inv, inv_neg, Complex.inv_I]; ring
  have hw1 : w 1 = 1 / 2 := by
    simp only [w, z, rescaledRapidities_apply, Matrix.cons_val_one]; norm_num
  obtain ⟨hwu, hwuc'⟩ := two_site_im_nonres w uTilde
    (fun i ↦ by fin_cases i <;> [right; left] <;> simp [hw0, hw1]) rfl
  have hwuc : ∀ (i : Fin 2) (β : Fin 1) (n : ℤ), w i - uTilde β - c + n ≠ 0 := hc_val ▸ hwuc'
  have hw_d_im : (w 0 - w 1).im ≠ 0 := by rw [hw0, hw1]; simp
  have hdiff0 : w 0 - w 1 ≠ c := fun e ↦ hw_d_im (by rw [e, hc_val]; simp)
  have hc_re : c.re < 0 := by rw [hc_val]; norm_num
  have hZ : qkzTransportOp w c 1 = xxxRMatrix (w 0 - w 1) (-1) 1 0 := by
    rw [qkzTransportOp_def, Fin.val_one, show (List.finRange 2).drop (1 + 1) = [] by decide,
      show (List.finRange 2).take 1 = [0] by decide]; simp [hc_val]
  have hpsi : qkzAmplitude (-Complex.I) (1 / 10) 1 uTilde 1 Fin.revPerm z =
      offShellBetheQKZ w uTilde (-1) := by
    rw [qkzAmplitude_def, revPerm_mul_self, sitePermOp_one, Module.End.one_eq_id,
      LinearMap.id_apply, Equiv.Perm.coe_one]; change offShellBetheQKZ w uTilde c = _; rw [hc_val]
  have hswap : qkzAmplitude (-Complex.I) (1 / 10) 1 uTilde 1 (1 : Equiv.Perm (Fin 2)) z =
      xxxRMatrix (w 0 - w 1) (-1) 1 0 (offShellBetheQKZ w uTilde (-1)) := by
    have hsw := qkzAmplitude_swap_adj (-Complex.I) (1 / 10) 1 uTilde 1
      (Fin.revPerm : Equiv.Perm (Fin 2)) 0 (by norm_num) z hc_re (by norm_num)
      hdiff0 hwu hwuc (by simp) (by simp)
    rw [show (Fin.revPerm : Equiv.Perm (Fin 2)) *
      Equiv.swap 0 ⟨(0 : Fin 2).1 + 1, by norm_num⟩ = 1 by ext i; fin_cases i <;> rfl] at hsw
    change _ = xxxRMatrix (w 0 - w 1) c 1 0
      (qkzAmplitude (-Complex.I) (1 / 10) 1 uTilde 1 Fin.revPerm z) at hsw
    rw [hc_val, hpsi] at hsw; exact hsw
  have hlhs := qkzAmplitude_solves_qkz (-Complex.I) (1 / 10) (L := 1) (by norm_num) uTilde 1 z 1
    hc_re (by norm_num) hwu hwuc (by simp) (by simp) (by simp) (by simp) fun k hk ↦ by
      have hk0 : k = 0 := Fin.ext (by have := k.isLt; have := Fin.val_ne_of_ne hk; omega)
      subst hk0
      have him {x : ℂ} (hx : x.im = 0) (e : w 0 - w 1 + 1 = x) : False := by
        have h : (w 0 - w 1 + 1).im = x.im := congrArg Complex.im e
        rw [hw0, hw1, hx] at h; norm_num at h
      exact ⟨hdiff0, fun e ↦ hw_d_im (by rw [show w 0 - w 1 = -c from e, hc_val]; simp),
        him (by simp), him (by simp)⟩
  change _ = qkzTransportOp w c 1
    (qkzAmplitude (-Complex.I) (1 / 10) 1 uTilde 1 Fin.revPerm z) at hlhs
  rw [hZ, hpsi] at hlhs; exact ⟨hw0, hw1, hZ, hpsi, hswap, hlhs⟩

private lemma two_site_witness_diff_ne_zero :
    let w : Fin 2 → ℂ := rescaledRapidities (-Complex.I) (1 / 10) 1 1 ![1 / 10, 1 / 2]
    let uTilde : Fin 1 → ℂ := fun _ ↦ Complex.I / 20
    (offShellBetheQKZ w uTilde (-1)).ofLp ![false, true] ≠
      (offShellBetheQKZ w uTilde (-1)).ofLp ![true, false] := by
  intro w uTilde hEq
  obtain ⟨hw0, hw1, _, _, _, _⟩ := two_site_witness_qkz_setup (w := w) (uTilde := uTilde)
    (c := Complex.I / (-Complex.I * (1 : ℝ))) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hwu, hwuc⟩ := two_site_im_nonres w uTilde
    (fun i ↦ by fin_cases i <;> [right; left] <;> simp [hw0, hw1]) rfl
  have hs := offShellBetheTerm_summable w uTilde (-1) (by norm_num) (by norm_num) hwu hwuc
    (by simp) (by simp)
  let π₀ := PiLp.proj (𝕜 := ℂ) (2 : ENNReal) (fun _ : Fin 2 → Bool ↦ ℂ) ![true, false]
  let π₁ := PiLp.proj (𝕜 := ℂ) (2 : ENNReal) (fun _ : Fin 2 → Bool ↦ ℂ) ![false, true]
  let a := w 0 - uTilde 0; let b := w 1 - uTilde 0
  let rem : ℤ → ℂ := fun n ↦ (b + n) * (b + n + 1)
  let f : ℤ → ℂ := fun n ↦ ((a + n) * (a + n + 1) * rem n)⁻¹
  have hdiff_term : ∀ l : Fin 1 → ℤ,
      (π₁ - π₀) (offShellBetheTerm w uTilde (-1) l) = (w 0 - w 1 + 1) * f (l 0) := fun l ↦ by
    have htm := two_site_single_magnon_terms w uTilde (fun i n ↦ hwu i 0 n) (fun i n ↦ by
      rw [show w i - uTilde 0 + (n : ℤ) + 1 = w i - uTilde 0 - (-1) + n by ring]
      exact hwuc i 0 n) l
    rw [sub_apply, PiLp.proj_apply, PiLp.proj_apply, htm.1, htm.2]
    have h0b : a + (l 0 : ℤ) + 1 ≠ 0 := by
      rw [show a + (l 0 : ℤ) + 1 = w 0 - uTilde 0 - (-1) + (l 0 : ℤ) by ring]; exact hwuc 0 0 (l 0)
    have h1b : b + (l 0 : ℤ) + 1 ≠ 0 := by
      rw [show b + (l 0 : ℤ) + 1 = w 1 - uTilde 0 - (-1) + (l 0 : ℤ) by ring]; exact hwuc 1 0 (l 0)
    dsimp [f, a, b, rem] at h0b h1b ⊢; field_simp [hwu 0 0 (l 0), h0b, hwu 1 0 (l 0), h1b]; ring
  have hsum_eq : (π₁ - π₀) (offShellBetheQKZ w uTilde (-1)) = (w 0 - w 1 + 1) * ∑' n : ℤ, f n := by
    rw [offShellBetheQKZ_def, (π₁ - π₀).map_tsum hs]; simp_rw [hdiff_term, tsum_mul_left]
    congr 1; exact Equiv.tsum_eq (Equiv.funUnique (Fin 1) ℤ) f
  have hpref : w 0 - w 1 + 1 ≠ 0 := complex_im_ne_zero (by rw [hw0, hw1]; simp)
  have ha_val : a = 1 / 10 + Complex.I / 20 := by
    rw [show a = w 0 - uTilde 0 from rfl, hw0]; simp [uTilde]; ring
  have hb_val : b = 1 / 2 - Complex.I / 20 := by rw [show b = w 1 - uTilde 0 from rfl, hw1]
  have hbre : b.re = 1 / 2 := by rw [hb_val]; norm_num
  have hmul_b {x y : ℂ} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) : 1 ≤ ‖x * y‖ :=
    norm_mul x y ▸ one_le_mul_of_one_le_of_one_le hx hy
  refine (inv_shift_pair_m1_ne_zero (z := a) (by rw [ha_val]; norm_num) (by rw [ha_val]; norm_num)
    rem (fun k ↦ hmul_b (norm_add_nat1 (by linarith) k) (norm_add_nat2 (by linarith) k))
    (fun j ↦ hmul_b (norm_add_neg1 (by linarith) (j + 1)) (norm_add_neg2 (by linarith) j))
    (M := 500 / 27) (by norm_num : (0 : ℝ) ≤ 400 / 33) (by norm_num : (0 : ℝ) ≤ 1) ?_ ?_ ?_
    (by norm_num)).2
    ((mul_eq_zero.mp (by rw [← hsum_eq]; simp [π₁, π₀, sub_eq_zero.mpr hEq])).resolve_left hpref)
  · refine inv_mul_three_ge_of_le (rc := (3 / 5) * (3 / 5))
      (complex_re_ne_zero (by rw [ha_val]; norm_num))
      (complex_re_ne_zero (by rw [ha_val]; norm_num))
      (complex_re_ne_zero (by dsimp [rem]; rw [hb_val]; norm_num))
      (complex_norm_le_re_im 1 (by rw [ha_val]; norm_num))
      (complex_norm_le_re_im (3 / 20) (by rw [ha_val]; norm_num)) ?_ (by norm_num)
    dsimp [rem]; rw [norm_mul]
    exact mul_le_mul (complex_norm_le_re_im (3 / 5) (by rw [hb_val]; norm_num))
      (complex_norm_le_re_im (3 / 5) (by rw [hb_val]; norm_num)) (norm_nonneg _) (by positivity)
  · refine norm_inv_mul_three_le (complex_re_le_norm (1 / 10) (by rw [ha_val]; norm_num))
      (complex_re_le_norm (11 / 10) (by rw [ha_val]; norm_num)) ?_
      (by positivity) (by positivity) (by norm_num : (0 : ℝ) < (1 / 2) * (3 / 2)) (by norm_num)
    dsimp [rem]; rw [norm_mul]
    exact mul_le_mul (complex_re_le_norm (1 / 2) (by rw [hb_val]; norm_num))
      (complex_re_le_norm (3 / 2) (by rw [hb_val]; norm_num)) (by positivity) (by positivity)
  · refine norm_inv_mul_three_le (complex_re_le_norm (19 / 10) (by rw [ha_val]; norm_num))
      (complex_re_le_norm (9 / 10) (by rw [ha_val]; norm_num)) ?_
      (by positivity) (by positivity) (by norm_num : (0 : ℝ) < (3 / 2) * (1 / 2)) (by norm_num)
    dsimp [rem]; rw [norm_mul]
    exact mul_le_mul (complex_re_le_norm (3 / 2) (by rw [hb_val]; norm_num))
      (complex_re_le_norm (1 / 2) (by rw [hb_val]; norm_num)) (by positivity) (by positivity)

/-- Literal L436 counterexample (`eq:qkz`): printing `A^{1...N}` on the RHS while the LHS has
`A^{N...1}` fails on `N = 2, N_L = 1, M = 1`. -/
theorem qkzEq_L436_literal_counterexample :
    let α : ℂ := -Complex.I; let β : ℂ := 1 / 10; let L : ℝ := 1
    let uTilde : Fin 1 → ℂ := fun _ ↦ Complex.I / 20
    let z : Fin 2 → ℝ := ![1 / 10, 1 / 2]
    let w := rescaledRapidities α β L 1 z
    let c := Complex.I / (α * (L : ℂ))
    qkzAmplitude α β L uTilde 1 Fin.revPerm (Function.update z 1 (z 1 - L)) ≠
      qkzTransportOp w c 1 (qkzAmplitude α β L uTilde 1 (1 : Equiv.Perm (Fin 2)) z) := by
  intro α β L uTilde z w c heq
  obtain ⟨hw0, hw1, hZ, _, hswap, hlhs⟩ :=
    two_site_witness_qkz_setup (w := w) (c := c) rfl rfl rfl rfl rfl rfl rfl
  have hw_im : (w 0 - w 1).im ≠ 0 := by rw [hw0, hw1]; simp
  have hmul1 : xxxRMatrix (-(w 0 - w 1)) (-1) (1 : Fin 2) 0 *
      xxxRMatrix (w 0 - w 1) (-1) (1 : Fin 2) 0 = 1 := by
    simpa [neg_neg] using xxxRMatrix_mul_neg (u := -(w 0 - w 1)) (c := -1)
      (fun e ↦ hw_im (by rw [show w 0 - w 1 = 1 by linear_combination -e]; simp))
      (fun e ↦ hw_im (by rw [show w 0 - w 1 = -1 by linear_combination -e]; simp)) (1 : Fin 2) 0
  have hinv := congrArg (xxxRMatrix (-(w 0 - w 1)) (-1) (1 : Fin 2) 0) (hlhs.symm.trans heq)
  rw [hZ, hswap] at hinv
  simp_rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← mul_assoc, hmul1,
    one_mul, Module.End.one_eq_id, LinearMap.id_apply] at hinv
  have hpt := congrArg (fun ψ : QubitSpace 2 ↦ ψ.ofLp ![true, false]) hinv
  rw [xxxRMatrix_apply, show bitSwap (1 : Fin 2) 0 ![true, false] = ![false, true] by
    ext i; fin_cases i <;> simp [bitSwap_apply]] at hpt
  simp only [neg_mul, one_mul, sub_neg_eq_add] at hpt
  field_simp [complex_im_ne_zero (by rw [hw0, hw1]; simp : (w 0 - w 1 + 1).im ≠ 0)] at hpt
  exact two_site_witness_diff_ne_zero (by linear_combination -hpt)

/-- Literal L439 counterexample (`eq:qkzop`): omitting `+ β / α` on left-mover rapidities yields
the wrong transport operator and violates the `qkzAmplitude` difference equation. -/
theorem qkzOp_L439_literal_counterexample :
    let α : ℂ := -Complex.I; let β : ℂ := 1 / 10; let L : ℝ := 1
    let uTilde : Fin 1 → ℂ := fun _ ↦ Complex.I / 20
    let z : Fin 2 → ℝ := ![1 / 10, 1 / 2]
    let w := rescaledRapidities α β L 1 z
    let c := Complex.I / (α * (L : ℂ))
    xxxRMatrix ((z 0 : ℂ) - z 1) (Complex.I / α) 1 0 ≠ qkzTransportOp w c 1 ∧
    qkzAmplitude α β L uTilde 1 Fin.revPerm (Function.update z 1 (z 1 - L)) ≠
      xxxRMatrix ((z 0 : ℂ) - z 1) (Complex.I / α) 1 0
        (qkzAmplitude α β L uTilde 1 Fin.revPerm z) := by
  intro α β L uTilde z w c
  obtain ⟨hw0, hw1, hZ, hpsi, _, hlhs⟩ :=
    two_site_witness_qkz_setup (w := w) (c := c) rfl rfl rfl rfl rfl rfl rfl
  have hc_alt : Complex.I / α = -1 := by simp [α]
  have hu1 : w 0 - w 1 + 1 ≠ 0 := complex_im_ne_zero (by rw [hw0, hw1]; simp)
  have hv1 : ((z 0 : ℂ) - z 1) + 1 ≠ 0 := by simp [z]; norm_num
  have hsw01 : bitSwap (1 : Fin 2) 0 ![true, false] = ![false, true] := by
    ext i; fin_cases i <;> simp [bitSwap_apply]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hpt := congrArg (fun T : Module.End ℂ (QubitSpace 2) ↦
      (T (ket ![true, false])).ofLp ![true, false]) heq
    rw [hZ, hc_alt, xxxRMatrix_apply, xxxRMatrix_apply] at hpt
    simp only [hsw01, ket_apply, ↓reduceIte, mul_zero, sub_zero, sub_neg_eq_add,
      (by decide : (![false, true] : Fin 2 → Bool) ≠ ![true, false])] at hpt
    have him := congrArg Complex.im (by field_simp [hv1, hu1] at hpt; linear_combination hpt :
      (z 0 : ℂ) - z 1 = w 0 - w 1)
    rw [hw0, hw1] at him; simp [z] at him
  · have hpt := congrArg (fun ψ : QubitSpace 2 ↦ ψ.ofLp ![true, false]) (hlhs.symm.trans heq)
    rw [hpsi, hc_alt, xxxRMatrix_apply, xxxRMatrix_apply, hsw01] at hpt
    simp only [neg_one_mul, sub_neg_eq_add] at hpt
    have hmul0 : ((w 0 - w 1) - ((z 0 : ℂ) - z 1)) *
        ((offShellBetheQKZ w uTilde (-1)).ofLp ![false, true] -
          (offShellBetheQKZ w uTilde (-1)).ofLp ![true, false]) = 0 := by
      field_simp [hu1, hv1] at hpt; linear_combination -hpt
    exact two_site_witness_diff_ne_zero (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left
      (complex_im_ne_zero (by rw [hw0, hw1]; simp))))

/-- Literal L451 footnote 2 counterexample: no site-local single-variable formula
$\sum_i \eta_i(w_i - u) \sigma_i^- |\Omega\rangle$ captures the downstream Bethe product
$\prod_{j > i} (w_j - u)/(w_j - u - c)$ in `abaB w u c refVacuum`. -/
theorem abaB_footnote2_literal_counterexample :
    ¬ ∃ η : Fin 2 → ℂ → ℂ, ∀ (w : Fin 2 → ℂ) (u : ℂ),
      (∀ k : Fin 2, w k - u ≠ -1) →
      abaB w u (-1) refVacuum = ∑ i : Fin 2, η i (w i - u) • spinLoweringOp i refVacuum := by
  rintro ⟨η, hη⟩
  have h1 := congrArg (fun ψ : QubitSpace 2 ↦ ψ.ofLp ![true, false])
    (hη ![0, 0] 0 fun k ↦ by fin_cases k <;> norm_num)
  have h2 := congrArg (fun ψ : QubitSpace 2 ↦ ψ.ofLp ![true, false])
    (hη ![0, 1] 0 fun k ↦ by fin_cases k <;> norm_num)
  rw [abaB_apply_refVacuum _ (u := 0) (c := -1) (fun k ↦ by fin_cases k <;> norm_num)] at h1 h2
  simp only [Fin.sum_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by ext i; fin_cases i <;> simp,
    show Finset.Ioi (1 : Fin 2) = ∅ by ext i; fin_cases i <;> simp, Finset.prod_singleton,
    Finset.prod_empty, mul_one, PiLp.add_apply, PiLp.smul_apply,
    spinLoweringOp_refVacuum_one (i := (0 : Fin 2)) (x := ![true, false]) (by decide),
    spinLoweringOp_refVacuum_zero (i := (1 : Fin 2)) (x := ![true, false]) (by decide),
    smul_eq_mul, mul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h1 h2
  norm_num at h1 h2; rw [← h1] at h2; norm_num at h2

private lemma literalTerm_N3_decomp {v : Fin 3 → ℂ} (uTilde : Fin 1 → ℂ) (hu : uTilde 0 = 0)
    (hv : ∀ i : Fin 3, (v i).im = 0 ∧ 0 < (v i).re ∧ (v i).re < 1) :
    let c0 : ℤ → ℂ := fun n ↦ ((v 0 + n) ^ 2 * (v 0 + n + 1) * (v 1 + n + 1) * (v 2 + n + 1))⁻¹
    let c1 : ℤ → ℂ := fun n ↦ ((v 0 + n) ^ 2 * (v 1 + n) * (v 1 + n + 1) * (v 2 + n + 1))⁻¹
    let c2 : ℤ → ℂ := fun n ↦ ((v 0 + n) ^ 2 * (v 1 + n) * (v 2 + n) * (v 2 + n + 1))⁻¹
    (∀ l : Fin 1 → ℤ,
      (∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ i.1),
        ∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 1), ∏ β : Fin 1,
          Complex.gammaShiftRatio (v i - (uTilde β - (l β : ℂ))) (-1) *
            Complex.gammaShiftRatio (v j - (uTilde β - (l β : ℂ))) (-1)) •
        abaBProd v (fun β ↦ uTilde β - (l β : ℂ)) (-1) refVacuum =
      c0 (l 0) • spinLoweringOp 0 refVacuum + c1 (l 0) • spinLoweringOp 1 refVacuum +
        c2 (l 0) • spinLoweringOp 2 refVacuum) ∧
    Summable fun l : Fin 1 → ℤ ↦
      (∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ i.1),
        ∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 1), ∏ β : Fin 1,
          Complex.gammaShiftRatio (v i - (uTilde β - (l β : ℂ))) (-1) *
            Complex.gammaShiftRatio (v j - (uTilde β - (l β : ℂ))) (-1)) •
        abaBProd v (fun β ↦ uTilde β - (l β : ℂ)) (-1) refVacuum := by
  intro c0 c1 c2
  have hnz : ∀ (i : Fin 3) (n : ℤ), v i + n ≠ 0 ∧ v i + n + 1 ≠ 0 := fun i n ↦
    ⟨complex_re_unit_add_int_ne_zero (hv i).2.1 (hv i).2.2 n, by
      simpa [add_assoc] using complex_re_unit_add_int_ne_zero (hv i).2.1 (hv i).2.2 (n + 1)⟩
  have hgam : ∀ (i : Fin 3) (n : ℤ), Complex.gammaShiftRatio (v i + n) (-1) = (v i + n)⁻¹ :=
    fun i n ↦ gammaShiftRatio_neg_one fun m e ↦ (hnz i (n + m)).1
      (by push_cast; linear_combination e)
  have hrewrite : ∀ l : Fin 1 → ℤ,
      (∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ i.1),
        ∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 1), ∏ β : Fin 1,
          Complex.gammaShiftRatio (v i - (uTilde β - (l β : ℂ))) (-1) *
            Complex.gammaShiftRatio (v j - (uTilde β - (l β : ℂ))) (-1)) •
        abaBProd v (fun β ↦ uTilde β - (l β : ℂ)) (-1) refVacuum =
      c0 (l 0) • spinLoweringOp 0 refVacuum + c1 (l 0) • spinLoweringOp 1 refVacuum +
        c2 (l 0) • spinLoweringOp 2 refVacuum := fun l ↦ by
    let n := l 0
    have hl : (fun β : Fin 1 ↦ uTilde β - (l β : ℂ)) = fun _ ↦ -(n : ℂ) :=
      funext fun β ↦ by rw [Subsingleton.elim β 0, hu]; ring
    have hab : abaBProd v (fun β ↦ uTilde β - (l β : ℂ)) (-1) refVacuum =
        abaB v (-(n : ℂ)) (-1) refVacuum := by rw [hl, abaBProd_def]; simp [List.finRange_succ]
    have hprod : (∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ i.1),
        ∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 1), ∏ β : Fin 1,
          Complex.gammaShiftRatio (v i - (uTilde β - (l β : ℂ))) (-1) *
            Complex.gammaShiftRatio (v j - (uTilde β - (l β : ℂ))) (-1)) =
        (v 0 + n)⁻¹ ^ 2 * (v 1 + n)⁻¹ * (v 2 + n)⁻¹ := by
      rw [show Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ i.1) = {1, 2} by ext i; fin_cases i <;> simp,
        show Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 1) = {0} by ext i; fin_cases i <;> simp]
      simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_singleton,
        Fin.prod_univ_one, hu, zero_sub, sub_neg_eq_add, hgam]; ring
    rw [hab, abaB_apply_refVacuum v (u := -(n : ℂ)) (c := -1) (fun k e ↦
      (hnz k n).2 (by linear_combination e)), hprod, Fin.sum_univ_three,
      show Finset.Ioi (0 : Fin 3) = {1, 2} by ext i; fin_cases i <;> simp,
      show Finset.Ioi (1 : Fin 3) = {2} by ext i; fin_cases i <;> simp,
      show Finset.Ioi (2 : Fin 3) = ∅ by ext i; fin_cases i <;> simp]
    simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_singleton,
      Finset.prod_empty, sub_neg_eq_add, mul_one, neg_neg, smul_add, smul_smul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· • ·) ?_ rfl) (congrArg₂ (· • ·) ?_ rfl)) (congrArg₂ (· • ·) ?_ rfl) <;>
    · dsimp [c0, c1, c2, n]
      field_simp [(hnz 0 (l 0)).1, (hnz 0 (l 0)).2, (hnz 1 (l 0)).1, (hnz 1 (l 0)).2,
        (hnz 2 (l 0)).1, (hnz 2 (l 0)).2]
  have hmul1 {a b c : ℂ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) (hc : 1 ≤ ‖c‖) : 1 ≤ ‖a * b * c‖ :=
    norm_mul (a * b) c ▸ one_le_mul_of_one_le_of_one_le
      (norm_mul a b ▸ one_le_mul_of_one_le_of_one_le ha hb) hc
  have hp1 (i k) : 1 ≤ ‖v i + ((k + 1 : ℕ) : ℤ)‖ := norm_add_nat1 (hv i).2.1.le k
  have hp2 (i k) : 1 ≤ ‖v i + ((k + 1 : ℕ) : ℤ) + 1‖ := norm_add_nat2 (hv i).2.1.le k
  have hn1 (i j) : 1 ≤ ‖v i + (Int.negSucc (j + 2) : ℤ) + 1‖ := norm_add_neg2 (hv i).2.2.le j
  have hn2 (i j) : 1 ≤ ‖v i + (Int.negSucc (j + 2) : ℤ)‖ := norm_add_neg1 (hv i).2.2.le (j + 1)
  have hc0 : Summable c0 := (inv_shift_pair_bounds (hv 0).2.1 (hv 0).2.2
    (fun n ↦ (v 0 + n) * (v 1 + n + 1) * (v 2 + n + 1)) (fun k ↦ hmul1 (hp1 0 k) (hp2 1 k)
      (hp2 2 k)) (fun j ↦ hmul1 (hn2 0 j) (hn1 1 j) (hn1 2 j))).1.congr fun n ↦ by dsimp [c0]; ring
  have hc1 : Summable c1 := (inv_shift_pair_bounds (hv 1).2.1 (hv 1).2.2
    (fun n ↦ (v 0 + n) * (v 0 + n) * (v 2 + n + 1)) (fun k ↦ hmul1 (hp1 0 k) (hp1 0 k)
      (hp2 2 k)) (fun j ↦ hmul1 (hn2 0 j) (hn2 0 j) (hn1 2 j))).1.congr fun n ↦ by dsimp [c1]; ring
  have hc2 : Summable c2 := (inv_shift_pair_bounds (hv 2).2.1 (hv 2).2.2
    (fun n ↦ (v 0 + n) * (v 0 + n) * (v 1 + n)) (fun k ↦ hmul1 (hp1 0 k) (hp1 0 k)
      (hp1 1 k)) (fun j ↦ hmul1 (hn2 0 j) (hn2 0 j) (hn2 1 j))).1.congr fun n ↦ by dsimp [c2]; ring
  refine ⟨hrewrite, ((Equiv.summable_iff (Equiv.funUnique (Fin 1) ℤ).symm).mp ?_).congr
    fun l ↦ (hrewrite l).symm⟩
  exact ((hc0.smul_const (spinLoweringOp 0 refVacuum)).add
    (hc1.smul_const (spinLoweringOp 1 refVacuum))).add (hc2.smul_const (spinLoweringOp 2 refVacuum))

/-- Literal L458 counterexample (`eq:ansatzstatefinalform`): replacing the single site product
$\prod_{i=1}^N$ with the double product $\prod_{i=N_L+1}^N \prod_{j=1}^{N_L}$ diverges when
$N_L = 0$ (boundary degeneracy at $N = 2, N_L = 0$) and violates XXX $R$-matrix exchange for
interior chiralities ($N = 3, N_L = 1$). -/
theorem ansatzState_L458_literal_counterexample :
    let term := fun (N N_L : ℕ) (w : Fin N → ℂ) (uTilde : Fin 1 → ℂ) (c : ℂ) (l : Fin 1 → ℤ) ↦
      (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ N_L ≤ i.1),
        ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < N_L), ∏ β : Fin 1,
          Complex.gammaShiftRatio (w i - (uTilde β - (l β : ℂ))) c *
            Complex.gammaShiftRatio (w j - (uTilde β - (l β : ℂ))) c) •
        abaBProd w (fun β ↦ uTilde β - (l β : ℂ)) c refVacuum
    let w : Fin 3 → ℂ := ![1 / 10, 1 / 5, 1 / 2]
    ¬ Summable (term 2 0 ![1 / 10, 1 / 5] (fun _ ↦ 0) (-1)) ∧
    Summable (term 3 1 w (fun _ ↦ 0) (-1)) ∧
    Summable (term 3 1 (w ∘ Equiv.swap 0 1) (fun _ ↦ 0) (-1)) ∧
    siteSwapOp 0 1 (xxxRMatrix (w 0 - w 1) (-1) 0 1 (∑' l, term 3 1 w (fun _ ↦ 0) (-1) l)) ≠
      ∑' l, term 3 1 (w ∘ Equiv.swap 0 1) (fun _ ↦ 0) (-1) l := by
  intro term w
  have hw_bd : ∀ i : Fin 3, (w i).im = 0 ∧ 0 < (w i).re ∧ (w i).re < 1 :=
    fun i ↦ by fin_cases i <;> simp [w] <;> norm_num
  obtain ⟨hdec, hsum⟩ := literalTerm_N3_decomp (v := w) (fun _ ↦ 0) rfl hw_bd
  obtain ⟨hdec', hsum'⟩ := literalTerm_N3_decomp (v := w ∘ Equiv.swap 0 1) (fun _ ↦ 0) rfl
    (fun i ↦ hw_bd (Equiv.swap 0 1 i))
  refine ⟨fun hdiv ↦ ?_, hsum, hsum', fun heq ↦ ?_⟩
  · let π := PiLp.proj (𝕜 := ℂ) (2 : ENNReal) (fun _ : Fin 2 → Bool ↦ ℂ) ![false, true]
    have hre : Summable fun k : ℕ ↦
        (π (term 2 0 ![1 / 10, 1 / 5] (fun _ ↦ 0) (-1) (fun _ ↦ (k : ℤ)))).re :=
      Complex.reCLM.summable ((hdiv.map π π.continuous).comp_injective
        fun a b hab ↦ Int.ofNat.inj (congrFun hab 0))
    have hval : ∀ k : ℕ, (π (term 2 0 ![1 / 10, 1 / 5] (fun _ ↦ 0) (-1)
        (fun _ ↦ (k : ℤ)))).re = 1 / ((k : ℝ) + 6 / 5) := fun k ↦ by
      rw [PiLp.proj_apply]; dsimp only [term]
      simp only [show Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 0) = ∅ by ext j; simp,
        Finset.prod_empty, Finset.prod_const_one, one_smul, zero_sub, Int.cast_natCast]
      rw [show abaBProd (![1 / 10, 1 / 5] : Fin 2 → ℂ) (fun _ : Fin 1 ↦ -(k : ℂ)) (-1) refVacuum =
          abaB (![1 / 10, 1 / 5] : Fin 2 → ℂ) (-(k : ℂ)) (-1) refVacuum by
          rw [abaBProd_def]; simp [List.finRange_succ],
        abaB_apply_refVacuum (![1 / 10, 1 / 5] : Fin 2 → ℂ) (u := -(k : ℂ)) (c := -1) (fun i e ↦ by
          have := congrArg Complex.re e; fin_cases i <;> simp at this <;> linarith),
        Fin.sum_univ_two, show Finset.Ioi (1 : Fin 2) = ∅ by ext i; fin_cases i <;> simp,
        Finset.prod_empty]
      simp only [mul_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        spinLoweringOp_refVacuum_zero (i := (0 : Fin 2)) (x := ![false, true]) (by decide),
        spinLoweringOp_refVacuum_one (i := (1 : Fin 2)) (x := ![false, true]) (by decide),
        mul_zero, zero_add, sub_neg_eq_add, neg_neg, Matrix.cons_val_one]
      refine (congrArg Complex.re ?_).trans (Complex.ofReal_re _)
      push_cast; norm_num; ring
    simp_rw [hval] at hre
    have hcomp : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) / 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k : ℕ ↦ by
        rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith)) hre
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
      simpa [one_div] using (hcomp.const_smul 2).congr fun k ↦ by ring))
  · let π₂ := PiLp.proj (𝕜 := ℂ) (2 : ENNReal) (fun _ : Fin 3 → Bool ↦ ℂ) ![false, false, true]
    let T := ∑' l, term 3 1 w (fun _ ↦ 0) (-1) l
    let T' := ∑' l, term 3 1 (w ∘ Equiv.swap 0 1) (fun _ ↦ 0) (-1) l
    have hLHS : (siteSwapOp 0 1 (xxxRMatrix (w 0 - w 1) (-1) 0 1 T)).ofLp ![false, false, true] =
        T.ofLp ![false, false, true] := by
      have hsw : bitSwap (0 : Fin 3) 1 ![false, false, true] = ![false, false, true] := by
        ext i; fin_cases i <;> simp [bitSwap_apply, Equiv.swap_apply_def]
      simp only [siteSwapOp_apply, hsw, xxxRMatrix_apply]
      field_simp [(by simp [w]; norm_num : w 0 - w 1 + 1 ≠ 0)]
    have hpt : π₂ T - π₂ T' = 0 := sub_eq_zero.mpr
      (hLHS.symm.trans (congrArg (fun ψ : QubitSpace 3 ↦ ψ.ofLp ![false, false, true]) heq))
    let rem : ℤ → ℂ := fun n ↦ (w 0 + n) ^ 2 * (w 1 + n) ^ 2
    let f : ℤ → ℂ := fun n ↦ ((w 2 + n) * (w 2 + n + 1) * rem n)⁻¹
    have hterm_diff : ∀ l : Fin 1 → ℤ, π₂ (term 3 1 w (fun _ ↦ 0) (-1) l) -
        π₂ (term 3 1 (w ∘ Equiv.swap 0 1) (fun _ ↦ 0) (-1) l) = (w 1 - w 0) * f (l 0) := fun l ↦ by
      dsimp only [term]; rw [hdec l, hdec' l]
      simp only [π₂, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        spinLoweringOp_refVacuum_zero (i := (0 : Fin 3)) (x := ![false, false, true]) (by decide),
        spinLoweringOp_refVacuum_zero (i := (1 : Fin 3)) (x := ![false, false, true]) (by decide),
        spinLoweringOp_refVacuum_one (i := (2 : Fin 3)) (x := ![false, false, true]) (by decide),
        mul_zero, add_zero, zero_add, mul_one, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0)
          (by decide : (2 : Fin 3) ≠ 1)]
      have hnz (i : Fin 3) : w i + (l 0 : ℤ) ≠ 0 ∧ w i + (l 0 : ℤ) + 1 ≠ 0 :=
        ⟨complex_re_unit_add_int_ne_zero (hw_bd i).2.1 (hw_bd i).2.2 (l 0), by
          simpa [add_assoc] using complex_re_unit_add_int_ne_zero
            (hw_bd i).2.1 (hw_bd i).2.2 (l 0 + 1)⟩
      dsimp [f, rem]
      field_simp [(hnz 0).1, (hnz 0).2, (hnz 1).1, (hnz 1).2, (hnz 2).1, (hnz 2).2]; ring
    have hsum_diff : π₂ T - π₂ T' = (w 1 - w 0) * ∑' n : ℤ, f n := by
      rw [π₂.map_tsum hsum, π₂.map_tsum hsum']
      refine ((hsum.map π₂ π₂.continuous).tsum_sub (hsum'.map π₂ π₂.continuous)).symm.trans ?_
      change ∑' l, (π₂ (term 3 1 w (fun _ ↦ 0) (-1) l) -
        π₂ (term 3 1 (w ∘ Equiv.swap 0 1) (fun _ ↦ 0) (-1) l)) = _
      simp_rw [hterm_diff, tsum_mul_left]
      exact congrArg _ (Equiv.tsum_eq (Equiv.funUnique (Fin 1) ℤ) f)
    have hpref : w 1 - w 0 ≠ 0 := complex_re_ne_zero (by simp [w]; norm_num)
    have hrem_mul {a b : ℂ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) : 1 ≤ ‖a ^ 2 * b ^ 2‖ :=
      norm_mul (a ^ 2) (b ^ 2) ▸ one_le_mul_of_one_le_of_one_le
        (norm_pow a 2 ▸ one_le_pow₀ ha) (norm_pow b 2 ▸ one_le_pow₀ hb)
    obtain ⟨hf_sum, hp, hn⟩ := inv_shift_pair_bounds (hw_bd 2).2.1 (hw_bd 2).2.2 rem
      (fun k ↦ hrem_mul (norm_add_nat1 (hw_bd 0).2.1.le k) (norm_add_nat1 (hw_bd 1).2.1.le k))
      (fun j ↦ hrem_mul (norm_add_neg1 (hw_bd 0).2.2.le (j + 1))
        (norm_add_neg1 (hw_bd 1).2.2.le (j + 1)))
    have hf_0 : (3333 : ℝ) ≤ ‖f 0‖ := by
      rw [show f 0 = (10000 / 3 : ℂ) by norm_num [f, rem, w], Complex.norm_div]; norm_num
    let g : ℤ → ℝ := fun n ↦ ‖if n = 0 then (0 : ℂ) else f n‖
    refine norm_tsum_int_contra hf_sum 0 hf_0
      (sum_int_pos_le (g := g) le_rfl (by simp [g]) fun k ↦ by
        simpa only [g, show ((k + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte] using hp k)
      (sum_int_neg_le (g := g) (A := 8) (B := 1) (by norm_num) (by norm_num) ?_ ?_ fun j ↦ by
        simpa only [g, show Int.negSucc (j + 2) ≠ 0 by omega, ↓reduceIte] using hn j) (by norm_num)
      ((mul_eq_zero.mp (hsum_diff.symm.trans hpt)).resolve_left hpref)
    · simp only [g, show Int.negSucc 0 ≠ 0 by decide, ↓reduceIte]
      rw [show f (Int.negSucc 0) = (-2500 / 324 : ℂ) by norm_num [f, rem, w], norm_div,
        norm_neg]; norm_num
    · simp only [g, show Int.negSucc 1 ≠ 0 by decide, ↓reduceIte]
      rw [show f (Int.negSucc 1) = (10000 / 87723 : ℂ) by norm_num [f, rem, w], norm_div]
      norm_num

end LiteralDiscrepancyCounterexamples

section NonDegenerateWitness

/-- Unconditional non-degenerate joint-hypothesis witness for the full $N = 2, N_L = 1, M = 1$
Gross-Neveu exact wavefunction (`α = -i`, `β = 1/10`, `L = 1`, `ũ = i/20`,
`g = integrableCouplingPlus (-i) (1/10)`). -/
theorem exactWavefunction_nondegenerate_witness :
    let α : ℂ := -Complex.I; let β : ℂ := 1 / 10; let L : ℝ := 1
    let g := integrableCouplingPlus α β
    let uTilde : Fin 1 → ℂ := fun _ ↦ Complex.I / 20
    let x : Fin 2 → ℝ := ![1 / 10, 1 / 5]; let t : ℝ := 0
    ∃ h : ℝ → ℂ, Differentiable ℝ h ∧ (∀ y : ℝ, h y ≠ 0) ∧ AnalyticDiffEq g L h ∧
      NParticleRel (N := 2) g α 1 (exactAmplitude (N := 2) α β L uTilde 1 h) ∧
      NParticlePBC (N := 2) (exactAmplitude (N := 2) α β L uTilde 1 h) L ∧
      gnKineticAction (chiralityOf 1 2) (exactWavefunction α β L uTilde 1 h) x t = 0 ∧
      totalSpinZ 2 (exactWavefunction α β L uTilde 1 h x t) = 0 ∧
      exactWavefunction α β L uTilde 1 h x t ≠ 0 := by
  intro α β L g uTilde x t
  have hnonpole := integrableCouplingPlus_nonpoles_of_re_zero (α := α) (β := β) (by simp [α])
    (by simp [β])
  obtain ⟨h, hh_diff, hh_ne, heq⟩ := exists_differentiable_analyticDiffEq (g := g) (L := L)
    (by norm_num) (differentiable_integrableCouplingPlus α β
      (integrableCouplingPlus_slitPlane_of_re_zero (by simp [α]) (by simp [β])))
    (fun y ↦ (hnonpole y).1) (fun y ↦ (hnonpole y).2.1) (fun y ↦ (hnonpole y).2.2.1)
  have hc_val : Complex.I / (α * (L : ℂ)) = -1 := by simp [α, L]
  have hc : (Complex.I / (α * (L : ℂ))).re < 0 := by rw [hc_val]; norm_num
  have haff (y : ℝ) : gnCouplingParam g y = α * (y : ℂ) + β := by
    have h0 := (gnCouplingParam_integrableCoupling α β (y / 2)).2.2.1
    rw [show (2 : ℝ) * (y / 2) = y by ring] at h0; exact h0.trans (by push_cast; ring)
  have hw_im (z : Fin 2 → ℝ) (i : Fin 2) : (rescaledRapidities α β L 1 z i).im = 0 ∨
      (rescaledRapidities α β L 1 z i).im = 1 / 10 := by
    fin_cases i <;> simp [rescaledRapidities_apply, α, β, L, div_eq_mul_inv, Complex.inv_I]
  have hdiff (z : Fin 2 → ℝ) (a b : Fin 2) (hab : a ≠ b) : rescaledRapidities α β L 1 z b -
      rescaledRapidities α β L 1 z a ≠ Complex.I / (α * (L : ℂ)) := fun e ↦ by
    have him := congrArg Complex.im e; rw [hc_val] at him
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
      simp [rescaledRapidities_apply, α, β, L, div_eq_mul_inv, Complex.inv_I] at him
  have hres (z : Fin 2 → ℝ) :=
    two_site_im_nonres (rescaledRapidities α β L 1 z) uTilde (hw_im z) rfl
  have hwuc (z : Fin 2 → ℝ) (i) (γ) (n : ℤ) :
      rescaledRapidities α β L 1 z i - uTilde γ - Complex.I / (α * (L : ℂ)) + n ≠ 0 :=
    hc_val ▸ (hres z).2 i γ n
  let z := lightConeVec 1 2 x t
  have hIoo (j : Fin 2) : 0 < x j ∧ x j < L := by fin_cases j <;> simp [x, L] <;> norm_num
  have hxord (j k : Fin 2) (hjk : j < k) :
      x ((1 : Equiv.Perm (Fin 2)) j) < x ((1 : Equiv.Perm (Fin 2)) k) := by
    fin_cases j <;> fin_cases k <;> first | exact absurd hjk (by decide) | (simp [x]; norm_num)
  refine ⟨h, hh_diff, hh_ne, heq, exactAmplitude_nParticleRel (by simp [α]) (by norm_num [L]) uTilde
      heq (fun y ↦ (hnonpole y).2.2.2.1) hc (by norm_num) haff hdiff (fun z ↦ (hres z).1) hwuc
      (by simp) (by simp),
    exactAmplitude_nParticlePBC α β (by norm_num [L]) uTilde 1 h hc (by norm_num)
      (fun z ↦ (hres z).1) hwuc (by simp) (by simp) (by simp) (by simp),
    exactWavefunction_gnKineticAction_eq_zero α β uTilde 1 hIoo hxord
      (fun _ _ _ _ ↦ hh_diff.differentiableAt) hc (by norm_num) (hres z).1 (hwuc z)
      (by simp) (by simp),
    by simpa using (totalSpinZ_exactWavefunction α β L uTilde 1 h x t hc (by norm_num)
      (hres z).1 (hwuc z) (by simp) (by simp)), ?_⟩
  rw [exactWavefunction_def, nParticleAnsatz_eq_of_chamber _ 1 t hIoo hxord, exactAmplitude_def]
  refine smul_ne_zero (by rw [exactPhaseProd_def]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by split_ifs <;> exact hh_ne _) ?_
  rw [qkzAmplitude_def, hc_val, one_mul]; intro hqkz
  have hperm0 := congrArg (sitePermOp (Fin.revPerm : Equiv.Perm (Fin 2))) hqkz
  rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← sitePermOp_mul, revPerm_mul_self,
    sitePermOp_one, Module.End.one_eq_id, LinearMap.id_apply, map_zero] at hperm0
  let w' : Fin 2 → ℂ := fun i ↦ rescaledRapidities α β L 1 z (Fin.revPerm i)
  have hw'0 : w' 0 = 1 / 5 := by
    simp [w', z, lightConeVec_apply, lightConeR_apply, rescaledRapidities_apply, x, t, L]
  have hw'1 : w' 1 = 1 / 10 + Complex.I / 10 := by
    simp only [w', z, lightConeVec_apply, lightConeL_apply, rescaledRapidities_apply, α, β, L,
      x, t, Fin.revPerm_apply]; norm_num; rw [div_eq_mul_inv, inv_neg, Complex.inv_I]; ring
  obtain ⟨hwu', hwuc'⟩ := two_site_im_nonres w' uTilde
    (fun i ↦ by fin_cases i <;> [left; right] <;> simp [hw'0, hw'1]) rfl
  have hs := offShellBetheTerm_summable w' uTilde (-1) (by norm_num) (by norm_num) hwu' hwuc'
    (by simp) (by simp)
  let π₀ := PiLp.proj (𝕜 := ℂ) (2 : ENNReal) (fun _ : Fin 2 → Bool ↦ ℂ) ![true, false]
  let a := w' 0 - uTilde 0; let b := w' 1 - uTilde 0; let rem : ℤ → ℂ := fun n ↦ b + n + 1
  let f : ℤ → ℂ := fun n ↦ ((a + n) * (a + n + 1) * rem n)⁻¹
  have hpi0 : ∑' n : ℤ, f n = 0 := by
    have hz0 := congrArg π₀ hperm0
    change π₀ (offShellBetheQKZ w' uTilde (-1)) = π₀ 0 at hz0
    rw [map_zero, offShellBetheQKZ_def, π₀.map_tsum hs] at hz0
    simp_rw [show ∀ l : Fin 1 → ℤ, π₀ (offShellBetheTerm w' uTilde (-1) l) = f (l 0) from fun l ↦
      by simpa [π₀, PiLp.proj_apply, f, a, b, rem] using (two_site_single_magnon_terms w' uTilde
        (fun i n ↦ hwu' i 0 n) (fun i n ↦ by
          rw [show w' i - uTilde 0 + (n : ℤ) + 1 = w' i - uTilde 0 - (-1) + n by ring]
          exact hwuc' i 0 n) l).1] at hz0
    exact (Equiv.tsum_eq (Equiv.funUnique (Fin 1) ℤ) f).symm.trans hz0
  have ha_val : a = 1 / 5 - Complex.I / 20 := by rw [show a = w' 0 - uTilde 0 from rfl, hw'0]
  have hb_val : b = 1 / 10 + Complex.I / 20 := by
    rw [show b = w' 1 - uTilde 0 from rfl, hw'1]; simp [uTilde]; ring
  refine (inv_shift_pair_m1_ne_zero (by rw [ha_val]; norm_num) (by rw [ha_val]; norm_num) rem
    (fun k ↦ by dsimp [rem]; exact norm_add_nat2 (by rw [hb_val]; norm_num) k)
    (fun j ↦ by dsimp [rem]; exact norm_add_neg2 (by rw [hb_val]; norm_num) j)
    (M := 80 / 3) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 1) ?_ ?_ ?_
    (by norm_num)).2 hpi0
  · refine inv_mul_three_ge_of_le (complex_re_ne_zero (by rw [ha_val]; norm_num))
      (complex_re_ne_zero (by rw [ha_val]; norm_num))
      (complex_re_ne_zero (by dsimp [rem]; rw [hb_val]; norm_num))
      (complex_norm_le_re_im 1 (by rw [ha_val]; norm_num))
      (complex_norm_le_re_im (1 / 4) (by rw [ha_val]; norm_num))
      (complex_norm_le_re_im (3 / 20) (by dsimp [rem]; rw [hb_val]; norm_num)) (by norm_num)
  · exact norm_inv_mul_three_le (complex_re_le_norm (1 / 5) (by rw [ha_val]; norm_num))
      (complex_re_le_norm (6 / 5) (by rw [ha_val]; norm_num))
      (complex_re_le_norm (11 / 10) (by dsimp [rem]; rw [hb_val]; norm_num))
      (by positivity) (by positivity) (by norm_num) (by norm_num)
  · exact norm_inv_mul_three_le (complex_re_le_norm (9 / 5) (by rw [ha_val]; norm_num))
      (complex_re_le_norm (4 / 5) (by rw [ha_val]; norm_num))
      (complex_re_le_norm (9 / 10) (by dsimp [rem]; rw [hb_val]; norm_num))
      (by positivity) (by positivity) (by norm_num) (by norm_num)

end NonDegenerateWitness

attribute [nolint defsWithUnderscore]
  rescaledRapidities sitePermOp qkzAmplitude exactAmplitude exactWavefunction

end Papers.arxiv_2510_14764

end
