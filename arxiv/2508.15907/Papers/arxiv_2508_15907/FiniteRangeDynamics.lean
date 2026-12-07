module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Joscha Henheik, Marius Lemm,
   Tom Wessel, "Uniform-in-temperature locality estimates for weakly interacting quantum
   systems", arXiv:2508.15907 (v2), https://arxiv.org/abs/2508.15907v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinExt
public import Papers.arxiv_2508_15907.Defs

import PaperLib.Analysis.CStarAlgebra.KMSLimit
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Compact

/-!
# Thermodynamic-Limit $C^*$-Dynamics for Finite-Range Quantum Spin Systems

Self-contained construction of the strongly continuous one-parameter thermodynamic-limit
automorphism group `τ_t^{ℤ^D}` on the quasi-local spin $C^*$-algebra
`CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)` for uniformly bounded finite-range
interactions `H_Λ = H^0_Λ + V_Λ`, proving item (i) of the thermodynamic-limit corollary of
`arXiv:2508.15907v2` (Section 2.2) directly under standard Lean axioms.

## Main declarations

* Finite-volume $C^*$-dynamics: `finiteVolumeAction`, `finiteVolumeAction_def`,
  `finiteVolumeAction_embedLocalSpin_self`, `finiteVolumeAction_embedLocalSpin_eq_exp`.
* Hadamard power series for inner matrix dynamics: `adCLM`, `adCLM_apply`, `hasSum_hadamard_exp`.
* Locality and factorial commutator estimates: `ballExpand`, `iterBallExpand`, `activeBallCenters`,
  `adCLM_I_H_inclusion`, `iterComm`, `iterAd_H_eq_inclusion_iterComm`, `norm_iterAd_H_le`,
  `norm_iterComm_le`.
* Uniform Cauchy property on compact time intervals: `uniformCauchySeqOn_finiteVolumeAction`.
* Thermodynamic-limit dynamics (Corollary (i)): `infiniteVolumeAction`,
  `tendsto_finiteVolumeAction_atTop`, `tendsto_finiteVolumeAction_embedLocalSpin_atTop`,
  `tendstoUniformlyOn_finiteVolumeAction_atTop`, `tendsto_finiteVolumeAction_of_exhaustion`,
  `infiniteVolumeAction_eq_of_bounds`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* Section 2.2, Corollary (DoC and LI in the thermodynamic limit), item (i): existence and strong
  continuity of `τ_t^{ℤ^D}(A) = lim_{Λ ↗ ℤ^D} τ_t^Λ(A)` on the quasi-local $C^*$-algebra,
  independent of the exhausting sequence `(Λ_n)_n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Complex Filter Finset Matrix Topology TauCeti.QuantumSpin
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### 1. Finite-Volume $C^*$-Dynamics -/

section FiniteVolumeDynamics

variable {D q : ℕ}

/-- The finite-volume Heisenberg dynamics `τ_t^Λ` lifted as an inner one-parameter $C^*$-action
on the quasi-local spin algebra `QuasiLocalSpinAlgebra (Lattice D) (Fin q)`. -/
noncomputable def finiteVolumeAction [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    (Λ : Finset (Lattice D)) :
    TauCeti.CStarAction (Multiplicative ℝ)
      (CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)) :=
  CStarAlgebra.localSpinInnerAction (toInteraction R h hh v hv) Λ

/-- Definitional expansion of `finiteVolumeAction`. -/
theorem finiteVolumeAction_def [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    (Λ : Finset (Lattice D)) :
    finiteVolumeAction R h hh v hv Λ =
      CStarAlgebra.localSpinInnerAction (toInteraction R h hh v hv) Λ :=
  (rfl)

/-- On the finite region `Λ`, `finiteVolumeAction` agrees with the local matrix dynamics of
`toInteraction R h hh v hv`. -/
theorem finiteVolumeAction_embedLocalSpin_self [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    (Λ : Finset (Lattice D)) (t : Multiplicative ℝ) (A : LocalAlg Λ q) :
    finiteVolumeAction R h hh v hv Λ t (CStarAlgebra.embedLocalSpin Λ A) =
      CStarAlgebra.embedLocalSpin Λ ((toInteraction R h hh v hv).localDynamics Λ t A) :=
  CStarAlgebra.localSpinInnerAction_embedLocalSpin_self (toInteraction R h hh v hv) Λ t A

/-- Explicit exponential conjugation formula for `finiteVolumeAction` on an observable `A`
localized in a subregion `X ⊆ Λ`. -/
theorem finiteVolumeAction_embedLocalSpin_eq_exp [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    {X Λ : Finset (Lattice D)} (hXΛ : X ⊆ Λ) (t : ℝ) (A : LocalAlg X q) :
    finiteVolumeAction R h hh v hv Λ (.ofAdd t) (CStarAlgebra.embedLocalSpin X A) =
      CStarAlgebra.embedLocalSpin Λ
        (NormedSpace.exp ((t : ℂ) • (I • H R h v Λ)) *
          inclusion hXΛ A *
          NormedSpace.exp (-(t : ℂ) • (I • H R h v Λ))) := by
  rw [← CStarAlgebra.embedLocalSpin_inclusion hXΛ A,
    finiteVolumeAction_embedLocalSpin_self R h hh v hv Λ (.ofAdd t),
    Interaction.localDynamics_apply, localHamiltonian_toInteraction R h hh v hv Λ]
  simp only [toAdd_ofAdd, smul_smul, neg_mul, neg_smul, mul_comm I (t : ℂ)]

end FiniteVolumeDynamics

/-! ### 2. Hadamard Power Series for Inner Matrix Dynamics -/

section HadamardSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def mulLeftCLM (B : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous (LinearMap.mulLeft ℂ B) ‖B‖ fun X ↦ norm_mul_le B X

private noncomputable def mulRightCLM (B : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous (LinearMap.mulRight ℂ B) ‖B‖ fun X ↦ by
    simpa [mul_comm] using norm_mul_le X B

private lemma mulLeftCLM_apply (B X : Matrix ι ι ℂ) : mulLeftCLM B X = B * X := rfl

private lemma mulRightCLM_apply (B X : Matrix ι ι ℂ) : mulRightCLM B X = X * B := rfl

private lemma commute_mulLeftCLM_mulRightCLM (B C : Matrix ι ι ℂ) :
    Commute (mulLeftCLM B) (mulRightCLM C) := by
  ext X; simp [mulLeftCLM_apply, mulRightCLM_apply, mul_assoc]

private lemma mulLeftCLM_pow_apply (B X : Matrix ι ι ℂ) :
    ∀ n : ℕ, ((mulLeftCLM B) ^ n) X = B ^ n * X
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        mulLeftCLM_apply, mulLeftCLM_pow_apply B X n, pow_succ', mul_assoc]

private lemma mulRightCLM_pow_apply (B X : Matrix ι ι ℂ) :
    ∀ n : ℕ, ((mulRightCLM B) ^ n) X = X * B ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        mulRightCLM_apply, mulRightCLM_pow_apply B (X * B) n, pow_succ', mul_assoc]

private lemma exp_mulLeftCLM_apply (B X : Matrix ι ι ℂ) :
    NormedSpace.exp (mulLeftCLM B) X = NormedSpace.exp B * X := by
  let ev := ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) X
  have h1 : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℂ) • (B ^ n * X))
      (NormedSpace.exp (mulLeftCLM B) X) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (mulLeftCLM B)).map
      ev.toAddMonoidHom ev.continuous).congr fun _ ↦ by simp [ev, mulLeftCLM_pow_apply]
  have h2 : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℂ) • (B ^ n * X)) (NormedSpace.exp B * X) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).map
      (mulRightCLM X).toAddMonoidHom (mulRightCLM X).continuous).congr fun _ ↦ by
        simp [mulRightCLM_apply]
  exact h1.unique h2

private lemma exp_mulRightCLM_apply (B X : Matrix ι ι ℂ) :
    NormedSpace.exp (mulRightCLM B) X = X * NormedSpace.exp B := by
  let ev := ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) X
  have h1 : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℂ) • (X * B ^ n))
      (NormedSpace.exp (mulRightCLM B) X) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (mulRightCLM B)).map
      ev.toAddMonoidHom ev.continuous).congr fun _ ↦ by simp [ev, mulRightCLM_pow_apply]
  have h2 : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℂ) • (X * B ^ n)) (X * NormedSpace.exp B) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).map
      (mulLeftCLM X).toAddMonoidHom (mulLeftCLM X).continuous).congr fun _ ↦ by
        simp [mulLeftCLM_apply]
  exact h1.unique h2

/-- The commutator superoperator `ad_B(X) = B * X - X * B` as a continuous `ℂ`-linear map on
`Matrix ι ι ℂ`. -/
noncomputable def adCLM (B : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  mulLeftCLM B - mulRightCLM B

/-- Evaluation of `adCLM B` on a matrix `X`. -/
@[simp]
theorem adCLM_apply (B X : Matrix ι ι ℂ) : adCLM B X = B * X - X * B :=
  (rfl)

/-- **Hadamard power series** for inner matrix conjugation:
`∑_{n=0}^∞ (t^n / n!) (ad_B)^n(A) = exp(t B) * A * exp(-t B)`. -/
theorem hasSum_hadamard_exp (B A : Matrix ι ι ℂ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((t : ℂ) ^ n / (n.factorial : ℂ)) • ((adCLM B) ^ n) A)
      (NormedSpace.exp ((t : ℂ) • B) * A * NormedSpace.exp (-(t : ℂ) • B)) := by
  have hsmul : (t : ℂ) • adCLM B = mulLeftCLM ((t : ℂ) • B) + mulRightCLM (-(t : ℂ) • B) := by
    refine ContinuousLinearMap.ext fun X ↦ ?_
    simp only [smul_apply, add_apply, adCLM_apply, mulLeftCLM_apply,
      mulRightCLM_apply, smul_mul_assoc, mul_smul_comm, neg_smul, mul_neg,
      sub_eq_add_neg, smul_add, smul_neg]
  have hexp_add :
      NormedSpace.exp (mulLeftCLM ((t : ℂ) • B) + mulRightCLM (-(t : ℂ) • B)) =
        NormedSpace.exp (mulLeftCLM ((t : ℂ) • B)) *
          NormedSpace.exp (mulRightCLM (-(t : ℂ) • B)) :=
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (𝔸 := Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
      (commute_mulLeftCLM_mulRightCLM _ _)
      (by simp [NormedSpace.expSeries_radius_eq_top])
      (by simp [NormedSpace.expSeries_radius_eq_top])
  have hexp : NormedSpace.exp ((t : ℂ) • adCLM B) A =
      NormedSpace.exp ((t : ℂ) • B) * A * NormedSpace.exp (-(t : ℂ) • B) := by
    rw [hsmul, hexp_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      exp_mulRightCLM_apply, exp_mulLeftCLM_apply, mul_assoc]
  have hpow : ∀ n : ℕ, (((t : ℂ) • adCLM B) ^ n) A = (t : ℂ) ^ n • ((adCLM B) ^ n) A := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ' ((t : ℂ) • adCLM B), pow_succ' (adCLM B), pow_succ' (t : ℂ),
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, smul_apply, map_smul,
          smul_smul, mul_comm (t : ℂ)]
  let ev := ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) A
  rw [← hexp]
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • adCLM B)).map
    ev.toAddMonoidHom ev.continuous using 1
  · funext n
    change ((t : ℂ) ^ n / (n.factorial : ℂ)) • ((adCLM B) ^ n) A =
      (n.factorial⁻¹ : ℂ) • (((t : ℂ) • adCLM B) ^ n) A
    rw [hpow n, smul_smul, div_eq_inv_mul]
  · rfl

end HadamardSeries

/-! ### 3. Exact Locality and Factorial Norm Bounds on Iterated Commutators -/

section IteratedCommutators

variable {D q : ℕ}

/-- One-step `2R`-ball expansion of a finite lattice region `S`. -/
def ballExpand (R : ℕ) (S : Finset (Lattice D)) : Finset (Lattice D) :=
  S.biUnion (latticeBall (2 * R))

/-- Definitional expansion of `ballExpand`. -/
theorem ballExpand_def (R : ℕ) (S : Finset (Lattice D)) :
    ballExpand R S = S.biUnion (latticeBall (2 * R)) :=
  (rfl)

/-- Every region is contained in its `2R`-ball expansion. -/
theorem subset_ballExpand (R : ℕ) (S : Finset (Lattice D)) : S ⊆ ballExpand R S := fun y hy ↦
  Finset.mem_biUnion.mpr ⟨y, hy, self_mem_latticeBall (2 * R) y⟩

/-- Monotonicity of `ballExpand`. -/
theorem ballExpand_mono (R : ℕ) {S₁ S₂ : Finset (Lattice D)} (h : S₁ ⊆ S₂) :
    ballExpand R S₁ ⊆ ballExpand R S₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- `n`-fold iterated `2R`-ball expansion of a finite lattice region `S`. -/
@[expose] def iterBallExpand (R : ℕ) : ℕ → Finset (Lattice D) → Finset (Lattice D)
  | 0, S => S
  | n + 1, S => ballExpand R (iterBallExpand R n S)

@[simp]
theorem iterBallExpand_zero (R : ℕ) (S : Finset (Lattice D)) : iterBallExpand R 0 S = S :=
  (rfl)

@[simp]
theorem iterBallExpand_succ (R : ℕ) (n : ℕ) (S : Finset (Lattice D)) :
    iterBallExpand R (n + 1) S = ballExpand R (iterBallExpand R n S) :=
  (rfl)

/-- `iterBallExpand R n` is monotone in the region argument. -/
theorem iterBallExpand_mono_set (R : ℕ) :
    ∀ (n : ℕ) {S₁ S₂ : Finset (Lattice D)}, S₁ ⊆ S₂ → iterBallExpand R n S₁ ⊆ iterBallExpand R n S₂
  | 0, _, _, h => h
  | n + 1, _, _, h => ballExpand_mono R (iterBallExpand_mono_set R n h)

/-- `iterBallExpand R n S` is monotone in the step count `n`. -/
theorem iterBallExpand_mono (R : ℕ) {m n : ℕ} (hmn : m ≤ n) (S : Finset (Lattice D)) :
    iterBallExpand R m S ⊆ iterBallExpand R n S := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (subset_ballExpand R _)

/-- The initial region `S` is contained in `iterBallExpand R n S`. -/
theorem subset_iterBallExpand (R : ℕ) (n : ℕ) (S : Finset (Lattice D)) :
    S ⊆ iterBallExpand R n S :=
  iterBallExpand_mono R (Nat.zero_le n) S

/-- Shifting one step of `ballExpand` inside `iterBallExpand`. -/
theorem iterBallExpand_succ_eq (R : ℕ) (S : Finset (Lattice D)) :
    ∀ n : ℕ, iterBallExpand R (n + 1) S = iterBallExpand R n (ballExpand R S)
  | 0 => rfl
  | n + 1 => by rw [iterBallExpand_succ, iterBallExpand_succ_eq R S n, iterBallExpand_succ]

/-- Centers `x` whose `R`-ball intersects `S`. -/
def activeBallCenters (R : ℕ) (S : Finset (Lattice D)) : Finset (Lattice D) :=
  S.biUnion (latticeBall R)

/-- Definitional expansion of `activeBallCenters`. -/
theorem activeBallCenters_def (R : ℕ) (S : Finset (Lattice D)) :
    activeBallCenters R S = S.biUnion (latticeBall R) :=
  (rfl)

/-- A site `x` lies in `activeBallCenters R S` iff `B_R(x)` intersects `S`. -/
theorem mem_activeBallCenters_iff {R : ℕ} {S : Finset (Lattice D)} {x : Lattice D} :
    x ∈ activeBallCenters R S ↔ ¬ Disjoint (latticeBall R x) S := by
  rw [activeBallCenters, Finset.mem_biUnion, Finset.not_disjoint_iff]
  exact ⟨fun ⟨y, hyS, hxy⟩ ↦ ⟨y, mem_latticeBall_comm.mp hxy, hyS⟩,
    fun ⟨y, hyx, hyS⟩ ↦ ⟨y, hyS, mem_latticeBall_comm.mp hyx⟩⟩

/-- For every active center `x ∈ activeBallCenters R S`, `B_R(x) ⊆ ballExpand R S`. -/
theorem latticeBall_subset_ballExpand {R : ℕ} {S : Finset (Lattice D)} {x : Lattice D}
    (hx : x ∈ activeBallCenters R S) : latticeBall R x ⊆ ballExpand R S := by
  obtain ⟨y, hyS, hxy⟩ := Finset.mem_biUnion.mp hx
  intro z hz
  refine Finset.mem_biUnion.mpr ⟨y, hyS, mem_latticeBall.mpr ?_⟩
  have h1 : l1Dist y x ≤ R := mem_latticeBall.mp hxy
  have h2 : l1Dist x z ≤ R := mem_latticeBall.mp hz
  calc l1Dist y z ≤ l1Dist y x + l1Dist x z := l1Dist_triangle y x z
    _ ≤ R + R := Nat.add_le_add h1 h2
    _ = 2 * R := by omega

/-- Iterated expansion of `S ∪ B_R(x)` for `x ∈ activeBallCenters R S` stays in
`iterBallExpand R (n + 1) S`. -/
theorem iterBallExpand_union_latticeBall_subset (R n : ℕ) (S : Finset (Lattice D))
    {x : Lattice D} (hx : x ∈ activeBallCenters R S) :
    iterBallExpand R n (S ∪ latticeBall R x) ⊆ iterBallExpand R (n + 1) S := by
  rw [iterBallExpand_succ_eq]
  exact iterBallExpand_mono_set R n
    (Finset.union_subset (subset_ballExpand R S) (latticeBall_subset_ballExpand hx))

/-- Cardinality bound `#(activeBallCenters R S) ≤ #S * #B_R(0)`. -/
theorem card_activeBallCenters_le (R : ℕ) (S : Finset (Lattice D)) :
    #(activeBallCenters R S) ≤ #S * #(latticeBall R (0 : Lattice D)) := by
  calc #(activeBallCenters R S)
      ≤ ∑ y ∈ S, #(latticeBall R y) := Finset.card_biUnion_le
    _ = ∑ _y ∈ S, #(latticeBall R (0 : Lattice D)) :=
        Finset.sum_congr rfl fun y _ ↦ card_latticeBall_eq R y
    _ = #S * #(latticeBall R (0 : Lattice D)) := by simp

private def onSiteComm (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (S : Finset (Lattice D))
    (z : Lattice D) (hz : z ∈ S) (A : LocalAlg S q) : LocalAlg S q :=
  I • (onSiteTerm h S z hz * A - A * onSiteTerm h S z hz)

private def ballComm {R : ℕ} (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (S : Finset (Lattice D)) (x : Lattice D) (A : LocalAlg S q) :
    LocalAlg (S ∪ latticeBall R x) q :=
  I • (inclusion Finset.subset_union_right (v x) * inclusion Finset.subset_union_left A -
    inclusion Finset.subset_union_left A * inclusion Finset.subset_union_right (v x))

/-- Single-step commutator decomposition of `ad_{i H_Λ}` on an observable localized in `S ⊆ Λ`. -/
theorem adCLM_I_H_inclusion (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {S Λ : Finset (Lattice D)} (hSΛ : S ⊆ Λ) (A : LocalAlg S q) :
    adCLM (I • H R h v Λ) (inclusion hSΛ A) =
      (∑ z ∈ S.attach,
        inclusion hSΛ (I • (onSiteTerm h S z.1 z.2 * A - A * onSiteTerm h S z.1 z.2))) +
      (∑ x ∈ ((regionInterior R Λ).filter (· ∈ activeBallCenters R S)).attach,
        inclusion (Finset.union_subset hSΛ (mem_regionInterior.mp (Finset.mem_filter.mp x.2).1).2)
          (I • (inclusion Finset.subset_union_right (v x.1) *
                  inclusion Finset.subset_union_left A -
                inclusion Finset.subset_union_left A *
                  inclusion Finset.subset_union_right (v x.1)))) := by
  rw [adCLM_apply, H_def, smul_add, add_mul, mul_add]
  have hsplit : (I • H0 h Λ) * inclusion hSΛ A + (I • V R v Λ) * inclusion hSΛ A -
      (inclusion hSΛ A * (I • H0 h Λ) + inclusion hSΛ A * (I • V R v Λ)) =
      I • (H0 h Λ * inclusion hSΛ A - inclusion hSΛ A * H0 h Λ) +
      I • (V R v Λ * inclusion hSΛ A - inclusion hSΛ A * V R v Λ) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  rw [hsplit]
  congr 1
  · rw [H0_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum,
      ← Finset.sum_filter_add_sum_filter_not Λ.attach (fun z ↦ z.1 ∈ S)]
    have hzero : ∑ z ∈ Λ.attach.filter (fun z ↦ ¬ z.1 ∈ S),
        I • (onSiteTerm h Λ z.1 z.2 * inclusion hSΛ A -
          inclusion hSΛ A * onSiteTerm h Λ z.1 z.2) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        have hcomm := commute_inclusion_inclusion (Finset.singleton_subset_iff.mpr z.2) hSΛ
          (Finset.disjoint_singleton_left.mpr (Finset.mem_filter.mp hz).2) (siteOp z.1 (h z.1)) A
        rw [onSiteTerm_def, sub_eq_zero.mpr hcomm.eq, smul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_bij' (fun z hz ↦ ⟨z.1, (Finset.mem_filter.mp hz).2⟩)
      (fun z _ ↦ ⟨z.1, hSΛ z.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, z.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun z hz ↦ by
        rw [map_smul, map_sub, map_mul, map_mul,
          inclusion_onSiteTerm h hSΛ z.1 (Finset.mem_filter.mp hz).2]
  · rw [V_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum,
      ← Finset.sum_filter_add_sum_filter_not (regionInterior R Λ).attach
        (fun x ↦ x.1 ∈ activeBallCenters R S)]
    have hzero : ∑ x ∈ (regionInterior R Λ).attach.filter (fun x ↦ ¬ x.1 ∈ activeBallCenters R S),
        I • (inclusion (mem_regionInterior.mp x.2).2 (v x.1) * inclusion hSΛ A -
          inclusion hSΛ A * inclusion (mem_regionInterior.mp x.2).2 (v x.1)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hdisj : Disjoint (latticeBall R x.1) S :=
          not_not.mp (mt mem_activeBallCenters_iff.mpr (Finset.mem_filter.mp hx).2)
        have hcomm := commute_inclusion_inclusion (mem_regionInterior.mp x.2).2 hSΛ hdisj (v x.1) A
        rw [sub_eq_zero.mpr hcomm.eq, smul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_bij'
      (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩⟩)
      (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp x.2).2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ by
        simp only [map_smul, map_sub, map_mul, inclusion_inclusion]

/-- The volume-independent `n`-fold iterated commutator `ad_{i H}^n(A)`, explicitly localized in
`iterBallExpand R n S`. -/
def iterComm (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) :
    (n : ℕ) → (S : Finset (Lattice D)) → LocalAlg S q → LocalAlg (iterBallExpand R n S) q
  | 0, _, A => A
  | n + 1, S, A =>
      (∑ z ∈ S.attach,
        inclusion (iterBallExpand_mono R (Nat.le_succ n) S)
          (iterComm R h v n S (onSiteComm h S z.1 z.2 A))) +
      (∑ x ∈ (activeBallCenters R S).attach,
        inclusion (iterBallExpand_union_latticeBall_subset R n S x.2)
          (iterComm R h v n (S ∪ latticeBall R x.1) (ballComm v S x.1 A)))

@[simp]
theorem iterComm_zero (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (S : Finset (Lattice D))
    (A : LocalAlg S q) : iterComm R h v 0 S A = A :=
  (rfl)

/-- Exact locality of iterated commutators: whenever `iterBallExpand R n S ⊆ Λ`, the `n`-fold
commutator with `i H_Λ` coincides with the inclusion of `iterComm R h v n S A` and is independent
of `Λ`. -/
theorem iterAd_H_eq_inclusion_iterComm (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (Λ : Finset (Lattice D)) :
    ∀ (n : ℕ) (S : Finset (Lattice D)) (hSub : iterBallExpand R n S ⊆ Λ) (A : LocalAlg S q),
      ((adCLM (I • H R h v Λ)) ^ n) (inclusion ((subset_iterBallExpand R n S).trans hSub) A) =
        inclusion hSub (iterComm R h v n S A)
  | 0, _, _, _ => by
      simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, iterComm_zero]
      rfl
  | n + 1, S, hSub, A => by
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        adCLM_I_H_inclusion, map_add, map_sum, map_sum]
      simp only [iterComm, map_add, map_sum, inclusion_inclusion]
      congr 1
      · refine Finset.sum_congr rfl fun _ _ ↦ ?_
        exact iterAd_H_eq_inclusion_iterComm R h v Λ n S
          ((iterBallExpand_mono R (Nat.le_succ n) S).trans hSub) _
      · have hballΛ : ballExpand R S ⊆ Λ :=
          (iterBallExpand_mono R (Nat.succ_le_succ (Nat.zero_le n)) S).trans hSub
        refine Finset.sum_bij'
          (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
          (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr
            ⟨mem_regionInterior_iff_ball_subset.mpr
              ((latticeBall_subset_ballExpand x.2).trans hballΛ), x.2⟩⟩)
          (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun x _ ↦
            iterAd_H_eq_inclusion_iterComm R h v Λ n (S ∪ latticeBall R x.1)
              ((iterBallExpand_union_latticeBall_subset R n S
                (Finset.mem_filter.mp x.2).2).trans hSub) _

private lemma norm_I_smul_commutator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X A : Matrix ι ι ℂ) : ‖I • (X * A - A * X)‖ ≤ 2 * ‖X‖ * ‖A‖ := by
  calc ‖I • (X * A - A * X)‖
      = ‖X * A - A * X‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖X * A‖ + ‖A * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖A‖ + ‖A‖ * ‖X‖ := add_le_add (norm_mul_le X A) (norm_mul_le A X)
    _ = 2 * ‖X‖ * ‖A‖ := by ring

/-- Uniform-in-volume factorial norm bound for iterated commutators `ad_{i H_Λ}^n(A)`. -/
theorem norm_iterAd_H_le [NeZero q] (R : ℕ)
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {C_int : ℝ} (hCint : 0 ≤ C_int)
    (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int)
    (Λ : Finset (Lattice D)) :
    ∀ (n : ℕ) (S : Finset (Lattice D)) (hSΛ : S ⊆ Λ) (A : LocalAlg S q),
      ‖((adCLM (I • H R h v Λ)) ^ n) (inclusion hSΛ A)‖ ≤
        ‖A‖ * (2 * C_int * (1 + (#(latticeBall R (0 : Lattice D)) : ℝ))) ^ n *
          ∏ j ∈ Finset.range n, ((#S + j * #(latticeBall R (0 : Lattice D)) : ℕ) : ℝ)
  | 0, _, _, _ => by simp [norm_inclusion]
  | n + 1, S, hSΛ, A => by
      set b : ℕ := #(latticeBall R (0 : Lattice D))
      set K : ℝ := 2 * C_int * (1 + (b : ℝ))
      set P : ℝ := ∏ j ∈ Finset.range n, ((#S + (j + 1) * b : ℕ) : ℝ)
      have hK_nonneg : 0 ≤ K := by positivity
      have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hprod_shift : (#S : ℝ) * P = ∏ j ∈ Finset.range (n + 1), ((#S + j * b : ℕ) : ℝ) := by
        rw [Finset.prod_range_succ', mul_comm]; simp [P]
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        adCLM_I_H_inclusion, map_add, map_sum, map_sum]
      have hsum1 : ‖∑ z ∈ S.attach, ((adCLM (I • H R h v Λ)) ^ n)
            (inclusion hSΛ (onSiteComm h S z.1 z.2 A))‖ ≤
          (#S : ℝ) * (2 * C_int * ‖A‖) * K ^ n * P := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _z ∈ S.attach, (2 * C_int * ‖A‖) * K ^ n * P := by
              refine Finset.sum_le_sum fun z _ ↦ ?_
              have hterm : ‖onSiteComm h S z.1 z.2 A‖ ≤ 2 * C_int * ‖A‖ := by
                have hon : ‖onSiteTerm h S z.1 z.2‖ ≤ C_int := by
                  rw [onSiteTerm_def, norm_inclusion, norm_siteOp]; exact hnorm_h z.1
                exact (norm_I_smul_commutator_le _ A).trans (by gcongr)
              have hprod_le : (∏ j ∈ Finset.range n, ((#S + j * b : ℕ) : ℝ)) ≤ P := by
                dsimp only [P]
                exact_mod_cast Finset.prod_le_prod fun j _ ↦
                  Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_succ j)) #S
              exact (norm_iterAd_H_le R hCint hnorm_h hnorm_v Λ n S hSΛ _).trans (by gcongr)
          _ = (#S : ℝ) * (2 * C_int * ‖A‖) * K ^ n * P := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hsum2 :
          ‖∑ x ∈ ((regionInterior R Λ).filter (· ∈ activeBallCenters R S)).attach,
              ((adCLM (I • H R h v Λ)) ^ n)
                (inclusion
                  (Finset.union_subset hSΛ (mem_regionInterior.mp (Finset.mem_filter.mp x.2).1).2)
                  (ballComm v S x.1 A))‖ ≤
            (#S : ℝ) * (b : ℝ) * (2 * C_int * ‖A‖) * K ^ n * P := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _x ∈ ((regionInterior R Λ).filter (· ∈ activeBallCenters R S)).attach,
                (2 * C_int * ‖A‖) * K ^ n * P := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              have hterm : ‖ballComm v S x.1 A‖ ≤ 2 * C_int * ‖A‖ := by
                have hvx := hnorm_v x.1
                simpa [ballComm, norm_inclusion] using
                  (norm_I_smul_commutator_le (inclusion Finset.subset_union_right (v x.1))
                    (inclusion Finset.subset_union_left A)).trans
                    (by rw [norm_inclusion, norm_inclusion]; gcongr)
              have hcard_union : #(S ∪ latticeBall R x.1) ≤ #S + b :=
                (Finset.card_union_le _ _).trans (by rw [card_latticeBall_eq R x.1])
              have hprod_le :
                  (∏ j ∈ Finset.range n, ((#(S ∪ latticeBall R x.1) + j * b : ℕ) : ℝ)) ≤ P := by
                dsimp only [P]
                exact_mod_cast Finset.prod_le_prod fun j _ ↦ calc
                  #(S ∪ latticeBall R x.1) + j * b ≤ (#S + b) + j * b :=
                    Nat.add_le_add_right hcard_union _
                  _ = #S + (j + 1) * b := by ring
              exact (norm_iterAd_H_le R hCint hnorm_h hnorm_v Λ n (S ∪ latticeBall R x.1)
                (Finset.union_subset hSΛ (mem_regionInterior.mp (Finset.mem_filter.mp x.2).1).2)
                _).trans (by gcongr)
          _ = (#((regionInterior R Λ).filter (· ∈ activeBallCenters R S)) : ℝ) *
                ((2 * C_int * ‖A‖) * K ^ n * P) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((#S * b : ℕ) : ℝ) * ((2 * C_int * ‖A‖) * K ^ n * P) := by
              have hfilt : #((regionInterior R Λ).filter (· ∈ activeBallCenters R S)) ≤ #S * b :=
                (Finset.card_le_card fun _ hx ↦ (Finset.mem_filter.mp hx).2).trans
                  (card_activeBallCenters_le R S)
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfilt) (by positivity)
          _ = (#S : ℝ) * (b : ℝ) * (2 * C_int * ‖A‖) * K ^ n * P := by push_cast; ring
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (#S : ℝ) * (2 * C_int * ‖A‖) * K ^ n * P +
              (#S : ℝ) * (b : ℝ) * (2 * C_int * ‖A‖) * K ^ n * P := add_le_add hsum1 hsum2
        _ = ‖A‖ * K ^ (n + 1) * ((#S : ℝ) * P) := by simp only [K]; ring
        _ = ‖A‖ * K ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), ((#S + j * b : ℕ) : ℝ) := by
            rw [hprod_shift]

/-- Factorial norm bound for the volume-independent iterated commutator `iterComm`. -/
theorem norm_iterComm_le [NeZero q] (R : ℕ)
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {C_int : ℝ} (hCint : 0 ≤ C_int)
    (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int)
    (n : ℕ) (S : Finset (Lattice D)) (A : LocalAlg S q) :
    ‖iterComm R h v n S A‖ ≤
      ‖A‖ * (2 * C_int * (1 + (#(latticeBall R (0 : Lattice D)) : ℝ))) ^ n *
        ∏ j ∈ Finset.range n, ((#S + j * #(latticeBall R (0 : Lattice D)) : ℕ) : ℝ) := by
  have heq := iterAd_H_eq_inclusion_iterComm R h v (iterBallExpand R n S) n S Finset.Subset.rfl A
  have hbd := norm_iterAd_H_le R hCint hnorm_h hnorm_v (iterBallExpand R n S) n S
    ((subset_iterBallExpand R n S).trans Finset.Subset.rfl) A
  rwa [heq, norm_inclusion] at hbd

private lemma prod_add_mul_le (k n b : ℕ) (hb : 1 ≤ b) :
    ∏ j ∈ Finset.range n, (k + j * b) ≤ b ^ n * 2 ^ (k + n) * n.factorial := by
  have hstep1 : ∏ j ∈ Finset.range n, (k + j * b) ≤ ∏ j ∈ Finset.range n, (b * (k + j + 1)) :=
    Finset.prod_le_prod fun j _ ↦ by
      have hk : k ≤ b * k := Nat.le_mul_of_pos_left k (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
      calc k + j * b ≤ b * k + b * j := by rw [Nat.mul_comm j b]; exact Nat.add_le_add_right hk _
        _ = b * (k + j) := (Nat.mul_add b k j).symm
        _ ≤ b * (k + j + 1) := Nat.mul_le_mul_left b (Nat.le_succ _)
  have hstep2 : ∏ j ∈ Finset.range n, (k + j + 1) = (k + n).descFactorial n := by
    rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_range_reflect (fun j ↦ k + j + 1) n]
    refine Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
  calc ∏ j ∈ Finset.range n, (k + j * b)
      ≤ ∏ j ∈ Finset.range n, (b * (k + j + 1)) := hstep1
    _ = b ^ n * ∏ j ∈ Finset.range n, (k + j + 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = b ^ n * (n.factorial * (k + n).choose n) := by
        rw [hstep2, Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ b ^ n * (n.factorial * 2 ^ (k + n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow (k + n) n))
    _ = b ^ n * 2 ^ (k + n) * n.factorial := by ring

end IteratedCommutators

/-! ### 4. Small-Time Uniform Cauchy Property and Compactness Group-Extension -/

section UniformCauchy

variable {D q : ℕ}

private noncomputable def smallTimeRadius (D R : ℕ) (C_int : ℝ) : ℝ :=
  1 / (8 * C_int * (1 + (#(latticeBall R (0 : Lattice D)) : ℝ)) *
    (#(latticeBall R (0 : Lattice D)) : ℝ))

private lemma smallTimeRadius_pos (D R : ℕ) {C_int : ℝ} (hCint : 0 < C_int) :
    0 < smallTimeRadius D R C_int := by
  have hb : (0 : ℝ) < (#(latticeBall R (0 : Lattice D)) : ℝ) :=
    Nat.cast_pos.mpr (card_latticeBall_pos R 0)
  rw [smallTimeRadius]; positivity

section FixedInteraction

variable [NeZero q] (R : ℕ)
  (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
  (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
  {C_int : ℝ} (hCint : 0 < C_int)
  (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int)

include hCint hnorm_h hnorm_v

private lemma norm_hadamard_term_le {X Λ : Finset (Lattice D)} (hXΛ : X ⊆ Λ) (A : LocalAlg X q)
    {t : ℝ} (ht : t ∈ Set.Icc (-smallTimeRadius D R C_int) (smallTimeRadius D R C_int)) (n : ℕ) :
    ‖((t : ℂ) ^ n / (n.factorial : ℂ)) •
        ((adCLM (I • H R h v Λ)) ^ n) (inclusion hXΛ A)‖ ≤
      ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ n := by
  set b : ℕ := #(latticeBall R (0 : Lattice D))
  have hb1 : 1 ≤ b := card_latticeBall_pos R 0
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have ht_abs : |t| ≤ smallTimeRadius D R C_int := abs_le.mpr ht
  have hprod_real :
      (∏ j ∈ Finset.range n, ((#X + j * b : ℕ) : ℝ)) ≤
        (b : ℝ) ^ n * (2 : ℝ) ^ (#X + n) * (n.factorial : ℝ) := by
    exact_mod_cast prod_add_mul_le #X n b hb1
  have hrate : 4 * C_int * (1 + (b : ℝ)) * (b : ℝ) * |t| ≤ (1 : ℝ) / 2 := by
    calc 4 * C_int * (1 + (b : ℝ)) * (b : ℝ) * |t|
        ≤ 4 * C_int * (1 + (b : ℝ)) * (b : ℝ) * smallTimeRadius D R C_int := by gcongr
      _ = 4 * C_int * (1 + (b : ℝ)) * (b : ℝ) *
            (1 / (8 * C_int * (1 + (b : ℝ)) * (b : ℝ))) := rfl
      _ = (1 : ℝ) / 2 := by
          have hne1 : C_int ≠ 0 := hCint.ne'
          have hne2 : (1 + (b : ℝ)) ≠ 0 := by positivity
          have hne3 : (b : ℝ) ≠ 0 := hb_pos.ne'
          field_simp [hne1, hne2, hne3]; ring
  rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  calc |t| ^ n / (n.factorial : ℝ) * ‖((adCLM (I • H R h v Λ)) ^ n) (inclusion hXΛ A)‖
      ≤ |t| ^ n / (n.factorial : ℝ) *
          (‖A‖ * (2 * C_int * (1 + (b : ℝ))) ^ n *
            ∏ j ∈ Finset.range n, ((#X + j * b : ℕ) : ℝ)) := by
        gcongr; exact norm_iterAd_H_le R hCint.le hnorm_h hnorm_v Λ n X hXΛ A
    _ ≤ |t| ^ n / (n.factorial : ℝ) *
          (‖A‖ * (2 * C_int * (1 + (b : ℝ))) ^ n *
            ((b : ℝ) ^ n * (2 : ℝ) ^ (#X + n) * (n.factorial : ℝ))) := by gcongr
    _ = ‖A‖ * (2 : ℝ) ^ #X *
          ((2 * C_int * (1 + (b : ℝ))) ^ n * (b : ℝ) ^ n * (2 : ℝ) ^ n * |t| ^ n) := by
        rw [pow_add]; field_simp [hfac_pos.ne']
    _ = ‖A‖ * (2 : ℝ) ^ #X * (4 * C_int * (1 + (b : ℝ)) * (b : ℝ) * |t|) ^ n := by
        congr 1; simp only [← mul_pow]; congr 1; ring
    _ ≤ ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ n := by gcongr

private lemma norm_finiteVolumeAction_sub_le (X : Finset (Lattice D)) (A : LocalAlg X q) (N : ℕ)
    {Λ₁ Λ₂ : Finset (Lattice D)}
    (hΛ₁ : iterBallExpand R N X ⊆ Λ₁) (hΛ₂ : iterBallExpand R N X ⊆ Λ₂)
    {t : ℝ} (ht : t ∈ Set.Icc (-smallTimeRadius D R C_int) (smallTimeRadius D R C_int)) :
    ‖finiteVolumeAction R h hh v hv Λ₁ (.ofAdd t) (CStarAlgebra.embedLocalSpin X A) -
      finiteVolumeAction R h hh v hv Λ₂ (.ofAdd t) (CStarAlgebra.embedLocalSpin X A)‖ ≤
      4 * ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ N := by
  have hX₁ : X ⊆ Λ₁ := (subset_iterBallExpand R N X).trans hΛ₁
  have hX₂ : X ⊆ Λ₂ := (subset_iterBallExpand R N X).trans hΛ₂
  let f₁ : ℕ → CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q) := fun n ↦
    CStarAlgebra.embedLocalSpin Λ₁ (((t : ℂ) ^ n / (n.factorial : ℂ)) •
      ((adCLM (I • H R h v Λ₁)) ^ n) (inclusion hX₁ A))
  let f₂ : ℕ → CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q) := fun n ↦
    CStarAlgebra.embedLocalSpin Λ₂ (((t : ℂ) ^ n / (n.factorial : ℂ)) •
      ((adCLM (I • H R h v Λ₂)) ^ n) (inclusion hX₂ A))
  have hs₁ : HasSum f₁
      (finiteVolumeAction R h hh v hv Λ₁ (.ofAdd t) (CStarAlgebra.embedLocalSpin X A)) := by
    rw [finiteVolumeAction_embedLocalSpin_eq_exp R h hh v hv hX₁ t A]
    exact (hasSum_hadamard_exp (I • H R h v Λ₁) (inclusion hX₁ A) t).map
      (CStarAlgebra.embedLocalSpin Λ₁).toAddMonoidHom (CStarAlgebra.continuous_embedLocalSpin Λ₁)
  have hs₂ : HasSum f₂
      (finiteVolumeAction R h hh v hv Λ₂ (.ofAdd t) (CStarAlgebra.embedLocalSpin X A)) := by
    rw [finiteVolumeAction_embedLocalSpin_eq_exp R h hh v hv hX₂ t A]
    exact (hasSum_hadamard_exp (I • H R h v Λ₂) (inclusion hX₂ A) t).map
      (CStarAlgebra.embedLocalSpin Λ₂).toAddMonoidHom (CStarAlgebra.continuous_embedLocalSpin Λ₂)
  have hs_tail : HasSum (fun k ↦ f₁ (k + N) - f₂ (k + N))
      (finiteVolumeAction R h hh v hv Λ₁ (.ofAdd t) (CStarAlgebra.embedLocalSpin X A) -
        finiteVolumeAction R h hh v hv Λ₂ (.ofAdd t) (CStarAlgebra.embedLocalSpin X A)) := by
    have hsum0 : ∑ i ∈ Finset.range N, (f₁ i - f₂ i) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hlt := (Finset.mem_range.mp hn).le
        have heq₁ := iterAd_H_eq_inclusion_iterComm R h v Λ₁ n X
          ((iterBallExpand_mono R hlt X).trans hΛ₁) A
        have heq₂ := iterAd_H_eq_inclusion_iterComm R h v Λ₂ n X
          ((iterBallExpand_mono R hlt X).trans hΛ₂) A
        simp only [f₁, f₂, heq₁, heq₂, map_smul, CStarAlgebra.embedLocalSpin_inclusion, sub_self]
    simpa [hsum0] using (hasSum_nat_add_iff' N).mpr (hs₁.sub hs₂)
  have hbound : ∀ k : ℕ, ‖f₁ (k + N) - f₂ (k + N)‖ ≤
      (2 * ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ N) * ((1 : ℝ) / 2) ^ k := fun k ↦ by
    have h1 : ‖f₁ (k + N)‖ ≤ ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ (k + N) := by
      dsimp only [f₁]; rw [CStarAlgebra.norm_embedLocalSpin]
      exact norm_hadamard_term_le R h v hCint hnorm_h hnorm_v hX₁ A ht (k + N)
    have h2 : ‖f₂ (k + N)‖ ≤ ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ (k + N) := by
      dsimp only [f₂]; rw [CStarAlgebra.norm_embedLocalSpin]
      exact norm_hadamard_term_le R h v hCint hnorm_h hnorm_v hX₂ A ht (k + N)
    calc ‖f₁ (k + N) - f₂ (k + N)‖ ≤ ‖f₁ (k + N)‖ + ‖f₂ (k + N)‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ (k + N) +
            ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ (k + N) := add_le_add h1 h2
      _ = (2 * ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ N) * ((1 : ℝ) / 2) ^ k := by
          rw [pow_add]; ring
  have hgeom : HasSum (fun k : ℕ ↦
      (2 * ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ N) * ((1 : ℝ) / 2) ^ k)
      (4 * ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ N) := by
    convert hasSum_geometric_two.mul_left (2 * ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ N) using 1
    ring
  have hsummable_norm : Summable (fun k : ℕ ↦ ‖f₁ (k + N) - f₂ (k + N)‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  rw [← hs_tail.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsummable_norm).trans
    ((hsummable_norm.tsum_le_tsum hbound hgeom.summable).trans hgeom.tsum_eq.le)

private lemma uniformCauchySeqOn_finiteVolumeAction_local_smallTime
    (X : Finset (Lattice D)) (A : LocalAlg X q) :
    UniformCauchySeqOn
      (fun Λ (t : ℝ) ↦ finiteVolumeAction R h hh v hv Λ (.ofAdd t)
        (CStarAlgebra.embedLocalSpin X A))
      Filter.atTop (Set.Icc (-smallTimeRadius D R C_int) (smallTimeRadius D R C_int)) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have htend : Filter.Tendsto (fun N : ℕ ↦ 4 * ‖A‖ * (2 : ℝ) ^ #X * ((1 : ℝ) / 2) ^ N)
      Filter.atTop (nhds 0) := by
    have hhalf : Filter.Tendsto (fun N : ℕ ↦ ((1 : ℝ) / 2) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hhalf.const_mul (4 * ‖A‖ * (2 : ℝ) ^ #X)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨iterBallExpand R N X, fun Λ₁ hΛ₁ Λ₂ hΛ₂ t ht ↦ ?_⟩
  rw [dist_eq_norm]
  exact (norm_finiteVolumeAction_sub_le R h hh v hv hCint hnorm_h hnorm_v X A N hΛ₁ hΛ₂ ht).trans_lt
    hN

private lemma uniformCauchySeqOn_finiteVolumeAction_smallTime
    (a : CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)) :
    UniformCauchySeqOn
      (fun Λ (t : ℝ) ↦ finiteVolumeAction R h hh v hv Λ (.ofAdd t) a)
      Filter.atTop (Set.Icc (-smallTimeRadius D R C_int) (smallTimeRadius D R C_int)) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨b, hab, hb⟩ := Metric.dense_iff.mp
    (CStarAlgebra.dense_iUnion_range_embedLocalSpin (L := Lattice D) (S := Fin q)) a
    (ε / 3) (by positivity)
  have hba : dist b a < ε / 3 := Metric.mem_ball.mp hab
  have hab' : dist a b < ε / 3 := by rwa [dist_comm]
  obtain ⟨X, B, rfl⟩ := Set.mem_iUnion.mp hb
  obtain ⟨Λ₀, hΛ₀⟩ := Metric.uniformCauchySeqOn_iff.mp
    (uniformCauchySeqOn_finiteVolumeAction_local_smallTime R h hh v hv hCint hnorm_h hnorm_v X B)
    (ε / 3) (by positivity)
  refine ⟨Λ₀, fun Λ₁ hΛ₁ Λ₂ hΛ₂ t ht ↦ ?_⟩
  set α := finiteVolumeAction R h hh v hv
  calc dist (α Λ₁ (.ofAdd t) a) (α Λ₂ (.ofAdd t) a)
      ≤ dist (α Λ₁ (.ofAdd t) a) (α Λ₁ (.ofAdd t) (CStarAlgebra.embedLocalSpin X B)) +
          dist (α Λ₁ (.ofAdd t) (CStarAlgebra.embedLocalSpin X B))
            (α Λ₂ (.ofAdd t) (CStarAlgebra.embedLocalSpin X B)) +
          dist (α Λ₂ (.ofAdd t) (CStarAlgebra.embedLocalSpin X B))
            (α Λ₂ (.ofAdd t) a) := dist_triangle4 _ _ _ _
    _ = dist a (CStarAlgebra.embedLocalSpin X B) +
          dist (α Λ₁ (.ofAdd t) (CStarAlgebra.embedLocalSpin X B))
            (α Λ₂ (.ofAdd t) (CStarAlgebra.embedLocalSpin X B)) +
          dist (CStarAlgebra.embedLocalSpin X B) a := by
        rw [(StarAlgEquiv.isometry (α Λ₁ (.ofAdd t))).dist_eq,
          (StarAlgEquiv.isometry (α Λ₂ (.ofAdd t))).dist_eq]
    _ < ε / 3 + ε / 3 + ε / 3 := by have := hΛ₀ Λ₁ hΛ₁ Λ₂ hΛ₂ t ht; linarith
    _ = ε := by ring

private lemma uniformCauchySeqOn_finiteVolumeAction_natMul_smallTime :
    ∀ (m : ℕ) (a : CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)),
      UniformCauchySeqOn
        (fun Λ (s : ℝ) ↦ finiteVolumeAction R h hh v hv Λ (.ofAdd ((m : ℝ) * s)) a)
        Filter.atTop (Set.Icc (-smallTimeRadius D R C_int) (smallTimeRadius D R C_int))
  | 0, _ => Metric.uniformCauchySeqOn_iff.mpr fun _ hε ↦ ⟨∅, fun _ _ _ _ _ _ ↦ by simpa using hε⟩
  | m + 1, a => by
      classical
      set t₀ : ℝ := smallTimeRadius D R C_int
      set α := finiteVolumeAction R h hh v hv
      set F : Finset (Lattice D) → ℝ → CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q) :=
        fun Λ s ↦ α Λ (.ofAdd ((m : ℝ) * s)) a
      have hF : UniformCauchySeqOn F Filter.atTop (Set.Icc (-t₀) t₀) :=
        uniformCauchySeqOn_finiteVolumeAction_natMul_smallTime m a
      let f : ℝ → CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q) :=
        fun s ↦ limUnder Filter.atTop (fun Λ ↦ F Λ s)
      have hf_unif : TendstoUniformlyOn F f Filter.atTop (Set.Icc (-t₀) t₀) :=
        hF.tendstoUniformlyOn_of_tendsto fun s hs ↦
          tendsto_nhds_limUnder (CompleteSpace.complete (hF.cauchy_map hs))
      have hf_cont : ContinuousOn f (Set.Icc (-t₀) t₀) :=
        hf_unif.continuousOn (.of_forall fun Λ ↦
          ((α Λ).continuous_apply
            (continuous_ofAdd.comp (continuous_const.mul continuous_id))
            continuous_const).continuousOn)
      have hK : IsCompact (f '' Set.Icc (-t₀) t₀) := isCompact_Icc.image_of_continuousOn hf_cont
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨J, hJ⟩ := hK.elim_finite_subcover
        (fun y : CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q) ↦ Metric.ball y (ε / 6))
        (fun _ ↦ Metric.isOpen_ball)
        (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (by positivity)⟩)
      obtain ⟨Λf, hΛf⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hf_unif (ε / 6) (by positivity))
      have hJ_exists : ∀ y : CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q),
          ∃ Λy : Finset (Lattice D), ∀ Λ₁ ≥ Λy, ∀ Λ₂ ≥ Λy, ∀ s ∈ Set.Icc (-t₀) t₀,
            dist (α Λ₁ (.ofAdd s) y) (α Λ₂ (.ofAdd s) y) < ε / 3 := fun y ↦
        Metric.uniformCauchySeqOn_iff.mp
          (uniformCauchySeqOn_finiteVolumeAction_smallTime R h hh v hv hCint hnorm_h hnorm_v y)
          (ε / 3) (by positivity)
      let Λ₀ : Finset (Lattice D) := Λf ⊔ J.sup fun y ↦ (hJ_exists y).choose
      refine ⟨Λ₀, fun Λ₁ hΛ₁ Λ₂ hΛ₂ s hs ↦ ?_⟩
      obtain ⟨y, hyJ, hfs_y⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_image_of_mem f hs))
      have hfs_dist : dist (f s) y < ε / 6 := Metric.mem_ball.mp hfs_y
      have hΛy_le : (hJ_exists y).choose ≤ Λ₀ :=
        (Finset.le_sup (f := fun z ↦ (hJ_exists z).choose) hyJ).trans le_sup_right
      have hF₁_y : dist (F Λ₁ s) y < ε / 3 := by
        have h1 : dist (f s) (F Λ₁ s) < ε / 6 := hΛf Λ₁ (le_sup_left.trans hΛ₁) s hs
        rw [dist_comm] at h1
        exact (dist_triangle (F Λ₁ s) (f s) y).trans_lt (by linarith)
      have hF₂_y : dist y (F Λ₂ s) < ε / 3 := by
        have h2 : dist (f s) (F Λ₂ s) < ε / 6 := hΛf Λ₂ (le_sup_left.trans hΛ₂) s hs
        rw [dist_comm]
        exact (dist_triangle (F Λ₂ s) (f s) y).trans_lt (by rw [dist_comm (F Λ₂ s) (f s)]; linarith)
      have hy_cauchy : dist (α Λ₁ (.ofAdd s) y) (α Λ₂ (.ofAdd s) y) < ε / 3 :=
        (hJ_exists y).choose_spec Λ₁ (hΛy_le.trans hΛ₁) Λ₂ (hΛy_le.trans hΛ₂) s hs
      have hstep : ∀ Λ, α Λ (.ofAdd (((m + 1 : ℕ) : ℝ) * s)) a = α Λ (.ofAdd s) (F Λ s) := fun Λ ↦
        by rw [show (((m + 1 : ℕ) : ℝ) * s) = s + (m : ℝ) * s by push_cast; ring, ofAdd_add,
          (α Λ).mul_apply]
      rw [hstep Λ₁, hstep Λ₂]
      calc dist (α Λ₁ (.ofAdd s) (F Λ₁ s)) (α Λ₂ (.ofAdd s) (F Λ₂ s))
          ≤ dist (α Λ₁ (.ofAdd s) (F Λ₁ s)) (α Λ₁ (.ofAdd s) y) +
              dist (α Λ₁ (.ofAdd s) y) (α Λ₂ (.ofAdd s) y) +
              dist (α Λ₂ (.ofAdd s) y) (α Λ₂ (.ofAdd s) (F Λ₂ s)) := dist_triangle4 _ _ _ _
        _ = dist (F Λ₁ s) y + dist (α Λ₁ (.ofAdd s) y) (α Λ₂ (.ofAdd s) y) + dist y (F Λ₂ s) := by
            rw [(StarAlgEquiv.isometry (α Λ₁ (.ofAdd s))).dist_eq,
              (StarAlgEquiv.isometry (α Λ₂ (.ofAdd s))).dist_eq]
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring

end FixedInteraction

/-- **Uniform Cauchy property on arbitrary compact time intervals `[-T, T]`**: for every observable
`a` in the quasi-local $C^*$-algebra and every `T : ℝ`, the finite-volume orbits `t ↦ τ_t^Λ(a)` are
uniformly Cauchy on `[-T, T]` along `Filter.atTop : Filter (Finset (Lattice D))`. -/
theorem uniformCauchySeqOn_finiteVolumeAction [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    {C_int : ℝ} (hCint : 0 < C_int)
    (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int)
    (a : CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)) (T : ℝ) :
    UniformCauchySeqOn
      (fun Λ (t : ℝ) ↦ finiteVolumeAction R h hh v hv Λ (.ofAdd t) a)
      Filter.atTop (Set.Icc (-T) T) := by
  set t₀ : ℝ := smallTimeRadius D R C_int
  have ht₀ : 0 < t₀ := smallTimeRadius_pos D R hCint
  let m : ℕ := Nat.ceil (|T| / t₀) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hT_le : |T| ≤ (m : ℝ) * t₀ := (div_le_iff₀ ht₀).mp <|
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (|T| / t₀)))
  have huc := uniformCauchySeqOn_finiteVolumeAction_natMul_smallTime R h hh v hv
    hCint hnorm_h hnorm_v m a
  rw [Metric.uniformCauchySeqOn_iff] at huc ⊢
  intro ε hε
  obtain ⟨Λ₀, hΛ₀⟩ := huc ε hε
  refine ⟨Λ₀, fun Λ₁ hΛ₁ Λ₂ hΛ₂ t ht ↦ ?_⟩
  have hT_bound : T ≤ (m : ℝ) * t₀ := by rwa [abs_of_nonneg (by linarith [ht.1, ht.2])] at hT_le
  have hs_mem : t / (m : ℝ) ∈ Set.Icc (-t₀) t₀ :=
    ⟨(le_div_iff₀ hm_pos).mpr (by linarith [ht.1]), (div_le_iff₀ hm_pos).mpr (by linarith [ht.2])⟩
  simpa only [mul_div_cancel₀ t hm_pos.ne'] using hΛ₀ Λ₁ hΛ₁ Λ₂ hΛ₂ (t / (m : ℝ)) hs_mem

end UniformCauchy

/-! ### 5. Thermodynamic-Limit $C^*$-Dynamics (Corollary (i)) -/

section ThermodynamicLimitDynamics

variable {D q : ℕ}

/-- **Thermodynamic-limit $C^*$-dynamics `τ_t^{ℤ^D}`** (Corollary (i), `arXiv:2508.15907v2`):
the strongly continuous one-parameter group of `*`-automorphisms on the quasi-local spin
$C^*$-algebra obtained as the norm limit of the finite-volume dynamics `τ_t^Λ` along `Λ ↗ ℤ^D`. -/
noncomputable def infiniteVolumeAction [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    {C_int : ℝ} (hCint : 0 < C_int)
    (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int) :
    TauCeti.CStarAction (Multiplicative ℝ)
      (CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)) :=
  CStarAlgebra.cstarActionOfUniformCauchyOnDense
    (CStarAlgebra.dense_iUnion_range_embedLocalSpin (L := Lattice D) (S := Fin q))
    (fun a _ T ↦ uniformCauchySeqOn_finiteVolumeAction R h hh v hv hCint hnorm_h hnorm_v a T)

/-- **Strong convergence of finite-volume dynamics along `Filter.atTop`** (Corollary (i)):
for every `t : ℝ` and every observable `a` in the quasi-local $C^*$-algebra,
`τ_t^Λ(a) → τ_t^{ℤ^D}(a)` in norm as `Λ ↗ ℤ^D`. -/
theorem tendsto_finiteVolumeAction_atTop [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    {C_int : ℝ} (hCint : 0 < C_int)
    (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int)
    (t : ℝ) (a : CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)) :
    Filter.Tendsto
      (fun Λ ↦ finiteVolumeAction R h hh v hv Λ (.ofAdd t) a)
      Filter.atTop
      (nhds (infiniteVolumeAction R h hh v hv hCint hnorm_h hnorm_v (.ofAdd t) a)) :=
  CStarAlgebra.tendsto_cstarActionOfUniformCauchyOnDense
    (CStarAlgebra.dense_iUnion_range_embedLocalSpin (L := Lattice D) (S := Fin q))
    (fun b _ T ↦ uniformCauchySeqOn_finiteVolumeAction R h hh v hv hCint hnorm_h hnorm_v b T)
    t a

/-- Specialization of `tendsto_finiteVolumeAction_atTop` to strictly local observables
`A ∈ 𝒜_X ⊆ 𝒜_loc`. -/
theorem tendsto_finiteVolumeAction_embedLocalSpin_atTop [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    {C_int : ℝ} (hCint : 0 < C_int)
    (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int)
    (t : ℝ) (X : Finset (Lattice D)) (A : LocalAlg X q) :
    Filter.Tendsto
      (fun Λ ↦ finiteVolumeAction R h hh v hv Λ (.ofAdd t) (CStarAlgebra.embedLocalSpin X A))
      Filter.atTop
      (nhds (infiniteVolumeAction R h hh v hv hCint hnorm_h hnorm_v (.ofAdd t)
        (CStarAlgebra.embedLocalSpin X A))) :=
  tendsto_finiteVolumeAction_atTop R h hh v hv hCint hnorm_h hnorm_v t
    (CStarAlgebra.embedLocalSpin X A)

/-- Uniform convergence of finite-volume orbits `t ↦ τ_t^Λ(a)` to `t ↦ τ_t^{ℤ^D}(a)` on every
compact time interval `[-T, T]`. -/
theorem tendstoUniformlyOn_finiteVolumeAction_atTop [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    {C_int : ℝ} (hCint : 0 < C_int)
    (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int)
    (a : CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)) (T : ℝ) :
    TendstoUniformlyOn
      (fun Λ (t : ℝ) ↦ finiteVolumeAction R h hh v hv Λ (.ofAdd t) a)
      (fun t ↦ infiniteVolumeAction R h hh v hv hCint hnorm_h hnorm_v (.ofAdd t) a)
      Filter.atTop (Set.Icc (-T) T) :=
  (uniformCauchySeqOn_finiteVolumeAction R h hh v hv hCint hnorm_h hnorm_v a T)
    |>.tendstoUniformlyOn_of_tendsto fun t _ ↦
      tendsto_finiteVolumeAction_atTop R h hh v hv hCint hnorm_h hnorm_v t a

/-- **Exhaustion independence** (Corollary (i), `arXiv:2508.15907v2`): along any exhausting sequence
`Λ : ℕ → Finset (Lattice D)` with `Filter.Tendsto Λ Filter.atTop Filter.atTop`, the finite-volume
dynamics `τ_t^{Λ_n}(a)` converges in norm to the same thermodynamic-limit action `τ_t^{ℤ^D}(a)`. -/
theorem tendsto_finiteVolumeAction_of_exhaustion [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    {C_int : ℝ} (hCint : 0 < C_int)
    (hnorm_h : ∀ x, ‖h x‖ ≤ C_int) (hnorm_v : ∀ x, ‖v x‖ ≤ C_int)
    {Λ : ℕ → Finset (Lattice D)} (hΛ : Filter.Tendsto Λ Filter.atTop Filter.atTop)
    (t : ℝ) (a : CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)) :
    Filter.Tendsto
      (fun n ↦ finiteVolumeAction R h hh v hv (Λ n) (.ofAdd t) a)
      Filter.atTop
      (nhds (infiniteVolumeAction R h hh v hv hCint hnorm_h hnorm_v (.ofAdd t) a)) :=
  (tendsto_finiteVolumeAction_atTop R h hh v hv hCint hnorm_h hnorm_v t a).comp hΛ

/-- `infiniteVolumeAction` is independent of the choice of uniform interaction norm bound
`C_int`. -/
theorem infiniteVolumeAction_eq_of_bounds [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hh₁ : ∀ x, ‖h x‖ ≤ C₁) (hv₁ : ∀ x, ‖v x‖ ≤ C₁)
    (hh₂ : ∀ x, ‖h x‖ ≤ C₂) (hv₂ : ∀ x, ‖v x‖ ≤ C₂) :
    infiniteVolumeAction R h hh v hv hC₁ hh₁ hv₁ =
      infiniteVolumeAction R h hh v hv hC₂ hh₂ hv₂ := by
  ext t a
  simpa only [ofAdd_toAdd] using tendsto_nhds_unique
    (tendsto_finiteVolumeAction_atTop R h hh v hv hC₁ hh₁ hv₁ t.toAdd a)
    (tendsto_finiteVolumeAction_atTop R h hh v hv hC₂ hh₂ hv₂ t.toAdd a)

end ThermodynamicLimitDynamics

end Papers.arxiv_2508_15907

end
