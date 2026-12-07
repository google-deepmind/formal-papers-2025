module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, "Coherence and Transients in
   Nonlocally Coupled Dissipative Kicked Rotors", arXiv:2506.10828 (v2),
   https://arxiv.org/abs/2506.10828, DOI: https://doi.org/10.1103/652d-6vhw. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockCirculantSpectral
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Papers.arxiv_2506_10828.Criticality
public import Papers.arxiv_2506_10828.Model

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Linearization and Block-Circulant Spectrum of Coupled Kicked Rotors

Formalizes the linearization of the nonlocally coupled dissipative kicked rotor map around the
zero synchronized state `(0, 0)` and its block-circulant spectral factorization into `2 × 2`
Fourier mode blocks (Appendix B of Jin Yan, *Coherence and Transients in Nonlocally Coupled
Dissipative Kicked Rotors*, `arXiv:2506.10828v2`).

## Main declarations

- `Papers.arxiv_2506_10828.coupledRotorLinearMatrix`: explicit `2N × 2N` Jacobian matrix
  of `coupledRotorLiftStep` at `(0, 0)`, indexed by `Fin N × Fin 2`.
- `Papers.arxiv_2506_10828.hasFDerivAt_coupledRotorLiftStep_zero`: exact `HasFDerivAt`
  statement showing the Fréchet derivative of `coupledRotorLiftStep` at `(0, 0)` is given
  by `coupledRotorLinearCLM`.
- `Papers.arxiv_2506_10828.coupledRotorLinearBlocks`: block-row-circulant generator
  `b : Fin N → Matrix (Fin 2) (Fin 2) ℝ` representing the linearized dynamics.
- `Papers.arxiv_2506_10828.coupledRotorLinearMatrix_eq_blockRowCirculant`: exact equality
  `coupledRotorLinearMatrix = Matrix.blockRowCirculant coupledRotorLinearBlocks`.
- `Papers.arxiv_2506_10828.charpoly_coupledRotorLinearMatrix`: full characteristic
  polynomial factorization `∏ l : Fin N, modeCharpoly γ (modeCouplingCoeff K₀ K Pc (2π l / N))`.

## Source correspondence

- `nonlocal_ckr_PRE_final.tex`, Appendix B (lines 256–293; linearized momentum equation,
  `2 × 2` Fourier block matrix, and characteristic equation `λ^2 - (γ + 1 + A(w)) λ + γ = 0`).

## Formalization Notes

None for the linearization and block factorization themselves.
-/

public section

namespace Papers.arxiv_2506_10828

open Matrix Polynomial

section Linearization

/-- Linearized momentum operator at `θ = 0`:
`p'_j = γ * p_j - K₀ * θ_j + (K / (2 * Pc)) * ∑ m ∈ {1, ..., Pc}, (θ_{j+m} + θ_{j-m} - 2 θ_j)`. -/
@[expose] noncomputable def linearizedMomentum {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (p θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  γ * p j - K₀ * θ j +
    (K / (2 * (Pc : ℝ))) *
      ∑ m ∈ Finset.Icc 1 Pc, ((θ (j + Fin.ofNat N m) - θ j) + (θ (j - Fin.ofNat N m) - θ j))

/-- Full linearized step on `(Fin N → ℝ) × (Fin N → ℝ)` as a continuous linear map. -/
noncomputable def coupledRotorLinearCLM (N : ℕ) [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin N → ℝ)) where
  toFun v :=
    let p' := linearizedMomentum γ K₀ K Pc v.1 v.2
    (p', fun j ↦ v.2 j + p' j)
  map_add' x y := by
    ext j
    · simp only [Prod.fst_add, Prod.snd_add, linearizedMomentum, Pi.add_apply]
      have hsum :
          ∑ m ∈ Finset.Icc 1 Pc,
            (((x.2 (j + Fin.ofNat N m) + y.2 (j + Fin.ofNat N m)) - (x.2 j + y.2 j)) +
             ((x.2 (j - Fin.ofNat N m) + y.2 (j - Fin.ofNat N m)) - (x.2 j + y.2 j))) =
          (∑ m ∈ Finset.Icc 1 Pc,
            ((x.2 (j + Fin.ofNat N m) - x.2 j) + (x.2 (j - Fin.ofNat N m) - x.2 j))) +
          (∑ m ∈ Finset.Icc 1 Pc,
            ((y.2 (j + Fin.ofNat N m) - y.2 j) + (y.2 (j - Fin.ofNat N m) - y.2 j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, linearizedMomentum, Pi.add_apply]
      have hsum :
          ∑ m ∈ Finset.Icc 1 Pc,
            (((x.2 (j + Fin.ofNat N m) + y.2 (j + Fin.ofNat N m)) - (x.2 j + y.2 j)) +
             ((x.2 (j - Fin.ofNat N m) + y.2 (j - Fin.ofNat N m)) - (x.2 j + y.2 j))) =
          (∑ m ∈ Finset.Icc 1 Pc,
            ((x.2 (j + Fin.ofNat N m) - x.2 j) + (x.2 (j - Fin.ofNat N m) - x.2 j))) +
          (∑ m ∈ Finset.Icc 1 Pc,
            ((y.2 (j + Fin.ofNat N m) - y.2 j) + (y.2 (j - Fin.ofNat N m) - y.2 j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum]
      ring
  map_smul' c x := by
    ext j
    · simp only [Prod.smul_fst, Prod.smul_snd, linearizedMomentum, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      have hsum :
          ∑ m ∈ Finset.Icc 1 Pc,
            ((c * x.2 (j + Fin.ofNat N m) - c * x.2 j) +
             (c * x.2 (j - Fin.ofNat N m) - c * x.2 j)) =
          c * ∑ m ∈ Finset.Icc 1 Pc,
            ((x.2 (j + Fin.ofNat N m) - x.2 j) + (x.2 (j - Fin.ofNat N m) - x.2 j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, linearizedMomentum, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      have hsum :
          ∑ m ∈ Finset.Icc 1 Pc,
            ((c * x.2 (j + Fin.ofNat N m) - c * x.2 j) +
             (c * x.2 (j - Fin.ofNat N m) - c * x.2 j)) =
          c * ∑ m ∈ Finset.Icc 1 Pc,
            ((x.2 (j + Fin.ofNat N m) - x.2 j) + (x.2 (j - Fin.ofNat N m) - x.2 j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum]
      ring
  cont := by
    have hp_cont : Continuous fun v : (Fin N → ℝ) × (Fin N → ℝ) ↦
        linearizedMomentum γ K₀ K Pc v.1 v.2 := by
      refine continuous_pi fun j ↦ ?_
      dsimp [linearizedMomentum]
      have h1 : Continuous fun v : (Fin N → ℝ) × (Fin N → ℝ) ↦ γ * v.1 j :=
        continuous_const.mul ((continuous_apply j).comp continuous_fst)
      have h2 : Continuous fun v : (Fin N → ℝ) × (Fin N → ℝ) ↦ K₀ * v.2 j :=
        continuous_const.mul ((continuous_apply j).comp continuous_snd)
      have hsum_cont : ∀ s : Finset ℕ, Continuous fun v : (Fin N → ℝ) × (Fin N → ℝ) ↦
          ∑ m ∈ s, ((v.2 (j + Fin.ofNat N m) - v.2 j) + (v.2 (j - Fin.ofNat N m) - v.2 j)) := by
        intro s
        refine Finset.induction_on s (by simpa using continuous_const) fun a s ha ih ↦ ?_
        simp only [Finset.sum_insert ha]
        have ha_cont : Continuous fun v : (Fin N → ℝ) × (Fin N → ℝ) ↦
            ((v.2 (j + Fin.ofNat N a) - v.2 j) + (v.2 (j - Fin.ofNat N a) - v.2 j)) :=
          (((continuous_apply (j + Fin.ofNat N a)).comp continuous_snd).sub
            ((continuous_apply j).comp continuous_snd)).add
          (((continuous_apply (j - Fin.ofNat N a)).comp continuous_snd).sub
            ((continuous_apply j).comp continuous_snd))
        exact ha_cont.add ih
      exact (h1.sub h2).add (continuous_const.mul (hsum_cont _))
    exact hp_cont.prodMk (continuous_pi fun j ↦
      ((continuous_apply j).comp continuous_snd).add
        ((continuous_apply j).comp hp_cont))

private lemma hasFDerivAt_sin_coord {N : ℕ} (k : Fin N) :
    HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ Real.sin (x.2 k))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))) (0, 0) := by
  have hcoord :
      HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ x.2 k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
          (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))) (0, 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).hasFDerivAt.comp
      (0, 0) (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt
  have hsin := HasFDerivAt.sin hcoord
  simpa using hsin

private lemma hasFDerivAt_sin_diff {N : ℕ} (a b : Fin N) :
    HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ Real.sin (x.2 a - x.2 b))
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) a).comp
          (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))) -
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) b).comp
          (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))) (0, 0) := by
  have ha :
      HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ x.2 a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) a).comp
          (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))) (0, 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) a).hasFDerivAt.comp
      (0, 0) (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt
  have hb :
      HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ x.2 b)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) b).comp
          (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))) (0, 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) b).hasFDerivAt.comp
      (0, 0) (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt
  have hsub := ha.sub hb
  have hsin := HasFDerivAt.sin hsub
  simpa using hsin

/-- Exact Fréchet derivative of `coupledRotorLiftStep` at the zero synchronized state `(0, 0)`
(Appendix B). -/
theorem hasFDerivAt_coupledRotorLiftStep_zero (N : ℕ) [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ) :
    HasFDerivAt (coupledRotorLiftStep (N := N) γ K₀ K Pc)
      (coupledRotorLinearCLM N γ K₀ K Pc) ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) := by
  have hfst_site : ∀ j : Fin N,
      HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ (coupledRotorLiftStep γ K₀ K Pc x).1 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
          ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
            (coupledRotorLinearCLM N γ K₀ K Pc))) (0, 0) := by
    intro j
    have hp :
        HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ γ * x.1 j)
          (γ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
            (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)))) (0, 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt.comp
        (0, 0) (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt).const_mul γ
    have hK₀ :
        HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ K₀ * Real.sin (x.2 j))
          (K₀ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))) (0, 0) :=
      (hasFDerivAt_sin_coord j).const_mul K₀
    have hsum :
        HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ nonlocalSineSum Pc x.2 j)
          (∑ m ∈ Finset.Icc 1 Pc,
            ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
                  (j + Fin.ofNat N m)).comp
                (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))) -
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
                (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))) +
             (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
                  (j - Fin.ofNat N m)).comp
                (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))) -
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
                (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))))) (0, 0) := by
      simp only [nonlocalSineSum_def]
      exact HasFDerivAt.fun_sum fun m _ ↦
        (hasFDerivAt_sin_diff (j + Fin.ofNat N m) j).add
          (hasFDerivAt_sin_diff (j - Fin.ofNat N m) j)
    have hcoup := hsum.const_mul (K / (2 * (Pc : ℝ)))
    have hcomb := (hp.sub hK₀).add hcoup
    refine hcomb.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [coupledRotorLinearCLM, linearizedMomentum]
  have hfst :
      HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ (coupledRotorLiftStep γ K₀ K Pc x).1)
        ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
          (coupledRotorLinearCLM N γ K₀ K Pc)) (0, 0) :=
    hasFDerivAt_pi.mpr hfst_site
  have hsnd_site : ∀ j : Fin N,
      HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ (coupledRotorLiftStep γ K₀ K Pc x).2 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
          ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
            (coupledRotorLinearCLM N γ K₀ K Pc))) (0, 0) := by
    intro j
    have hθ :
        HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ x.2 j)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))) (0, 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt.comp
        (0, 0) (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt
    have hcomb := hθ.add (hfst_site j)
    refine hcomb.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [coupledRotorLinearCLM]
  have hsnd :
      HasFDerivAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ (coupledRotorLiftStep γ K₀ K Pc x).2)
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).comp
          (coupledRotorLinearCLM N γ K₀ K Pc)) (0, 0) :=
    hasFDerivAt_pi.mpr hsnd_site
  exact hfst.prodMk hsnd

end Linearization

section BlockCirculantSpectrum

/-- Coupling matrix entry weight `c(d)` of displacement `d : Fin N` in the linearized
momentum equation:
`-(K₀ + K)` at `d = 0`, plus `(K / (2 * Pc))` for each `m ∈ {1, ..., Pc}` such that
`(m : Fin N) = d` or `(-m : Fin N) = d`. -/
@[expose] noncomputable def couplingEntryWeight {N : ℕ} [NeZero N] (K₀ K : ℝ) (Pc : ℕ)
    (d : Fin N) : ℝ :=
  (if d = 0 then -(K₀ + K) else 0) +
    (K / (2 * (Pc : ℝ))) *
      ((∑ m ∈ Finset.Icc 1 Pc, if Fin.ofNat N m = d then (1 : ℝ) else 0) +
       (∑ m ∈ Finset.Icc 1 Pc, if -Fin.ofNat N m = d then (1 : ℝ) else 0))

/-- Matrix representation of the linearized coupled rotor step in `Fin N × Fin 2` coordinates
(where `(j, 0)` is momentum `p_j` and `(j, 1)` is angle `θ_j`). -/
@[expose] noncomputable def coupledRotorLinearMatrix (N : ℕ) [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    match p.2, q.2 with
    | 0, 0 => if p.1 = q.1 then γ else 0
    | 0, 1 => couplingEntryWeight K₀ K Pc (q.1 - p.1)
    | 1, 0 => if p.1 = q.1 then γ else 0
    | 1, 1 => (if p.1 = q.1 then 1 else 0) + couplingEntryWeight K₀ K Pc (q.1 - p.1)

/-- Action of `coupledRotorLinearMatrix` on `(p, θ)` matches `coupledRotorLinearCLM`
coordinatewise (assuming `1 ≤ Pc`, matching the model parameter domain). -/
theorem coupledRotorLinearMatrix_mulVec {N : ℕ} [NeZero N] (γ K₀ K : ℝ) {Pc : ℕ} (hPc : 1 ≤ Pc)
    (p θ : Fin N → ℝ) (j : Fin N) :
    let v : Fin N × Fin 2 → ℝ := fun idx ↦ if idx.2 = 0 then p idx.1 else θ idx.1
    (coupledRotorLinearMatrix N γ K₀ K Pc *ᵥ v) (j, 0) =
      (coupledRotorLinearCLM N γ K₀ K Pc (p, θ)).1 j ∧
    (coupledRotorLinearMatrix N γ K₀ K Pc *ᵥ v) (j, 1) =
      (coupledRotorLinearCLM N γ K₀ K Pc (p, θ)).2 j := by
  dsimp only
  have hPc_pos : (0 : ℝ) < (Pc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hweight :
      ∑ k : Fin N, couplingEntryWeight K₀ K Pc (k - j) * θ k =
        -K₀ * θ j +
          (K / (2 * (Pc : ℝ))) *
            ∑ m ∈ Finset.Icc 1 Pc,
              ((θ (j + Fin.ofNat N m) - θ j) + (θ (j - Fin.ofNat N m) - θ j)) := by
    simp only [couplingEntryWeight, add_mul]
    rw [Finset.sum_add_distrib]
    have h0 : ∑ k : Fin N, (if k - j = 0 then -(K₀ + K) else 0) * θ k = -(K₀ + K) * θ j := by
      have heq : ∑ k : Fin N, (if k - j = 0 then -(K₀ + K) else 0) * θ k =
          ∑ k : Fin N, (if k = j then -(K₀ + K) * θ k else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [sub_eq_zero]
        split_ifs <;> ring
      rw [heq, Finset.sum_ite_eq']
      simp
    have h1 :
        ∑ k : Fin N,
          (K / (2 * (Pc : ℝ))) *
            (∑ m ∈ Finset.Icc 1 Pc, if Fin.ofNat N m = k - j then (1 : ℝ) else 0) * θ k =
          (K / (2 * (Pc : ℝ))) * ∑ m ∈ Finset.Icc 1 Pc, θ (j + Fin.ofNat N m) := by
      have hpull :
          ∑ k : Fin N,
            (K / (2 * (Pc : ℝ))) *
              (∑ m ∈ Finset.Icc 1 Pc, if Fin.ofNat N m = k - j then (1 : ℝ) else 0) * θ k =
            (K / (2 * (Pc : ℝ))) *
              ∑ m ∈ Finset.Icc 1 Pc, ∑ k : Fin N,
                (if Fin.ofNat N m = k - j then θ k else 0) := by
        calc
          ∑ k : Fin N,
              (K / (2 * (Pc : ℝ))) *
                (∑ m ∈ Finset.Icc 1 Pc, if Fin.ofNat N m = k - j then (1 : ℝ) else 0) * θ k =
              ∑ k : Fin N,
                (K / (2 * (Pc : ℝ))) *
                  ∑ m ∈ Finset.Icc 1 Pc,
                    (if Fin.ofNat N m = k - j then θ k else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_assoc]
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            split_ifs <;> ring
          _ = (K / (2 * (Pc : ℝ))) *
                ∑ k : Fin N, ∑ m ∈ Finset.Icc 1 Pc,
                  (if Fin.ofNat N m = k - j then θ k else 0) := by
            rw [← Finset.mul_sum]
          _ = (K / (2 * (Pc : ℝ))) *
                ∑ m ∈ Finset.Icc 1 Pc, ∑ k : Fin N,
                  (if Fin.ofNat N m = k - j then θ k else 0) := by
            congr 1
            exact Finset.sum_comm
      rw [hpull]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have heq : ∑ k : Fin N, (if Fin.ofNat N m = k - j then θ k else 0) =
          ∑ k : Fin N, (if k = j + Fin.ofNat N m then θ k else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff : Fin.ofNat N m = k - j ↔ k = j + Fin.ofNat N m := by
          rw [eq_sub_iff_add_eq', eq_comm]
        simp only [hiff]
      rw [heq, Finset.sum_ite_eq']
      simp
    have h2 :
        ∑ k : Fin N,
          (K / (2 * (Pc : ℝ))) *
            (∑ m ∈ Finset.Icc 1 Pc, if -Fin.ofNat N m = k - j then (1 : ℝ) else 0) * θ k =
          (K / (2 * (Pc : ℝ))) * ∑ m ∈ Finset.Icc 1 Pc, θ (j - Fin.ofNat N m) := by
      have hpull :
          ∑ k : Fin N,
            (K / (2 * (Pc : ℝ))) *
              (∑ m ∈ Finset.Icc 1 Pc, if -Fin.ofNat N m = k - j then (1 : ℝ) else 0) * θ k =
            (K / (2 * (Pc : ℝ))) *
              ∑ m ∈ Finset.Icc 1 Pc, ∑ k : Fin N,
                (if -Fin.ofNat N m = k - j then θ k else 0) := by
        calc
          ∑ k : Fin N,
              (K / (2 * (Pc : ℝ))) *
                (∑ m ∈ Finset.Icc 1 Pc, if -Fin.ofNat N m = k - j then (1 : ℝ) else 0) * θ k =
              ∑ k : Fin N,
                (K / (2 * (Pc : ℝ))) *
                  ∑ m ∈ Finset.Icc 1 Pc,
                    (if -Fin.ofNat N m = k - j then θ k else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_assoc]
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            split_ifs <;> ring
          _ = (K / (2 * (Pc : ℝ))) *
                ∑ k : Fin N, ∑ m ∈ Finset.Icc 1 Pc,
                  (if -Fin.ofNat N m = k - j then θ k else 0) := by
            rw [← Finset.mul_sum]
          _ = (K / (2 * (Pc : ℝ))) *
                ∑ m ∈ Finset.Icc 1 Pc, ∑ k : Fin N,
                  (if -Fin.ofNat N m = k - j then θ k else 0) := by
            congr 1
            exact Finset.sum_comm
      rw [hpull]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have heq : ∑ k : Fin N, (if -Fin.ofNat N m = k - j then θ k else 0) =
          ∑ k : Fin N, (if k = j - Fin.ofNat N m then θ k else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff : -Fin.ofNat N m = k - j ↔ k = j - Fin.ofNat N m := by
          rw [eq_sub_iff_add_eq]
          constructor <;> intro h
          · rw [← h]
            abel
          · rw [h]
            abel
        simp only [hiff]
      rw [heq, Finset.sum_ite_eq']
      simp
    have hmul_split :
        ∑ k : Fin N,
          (K / (2 * (Pc : ℝ))) *
            ((∑ m ∈ Finset.Icc 1 Pc, if Fin.ofNat N m = k - j then (1 : ℝ) else 0) +
             (∑ m ∈ Finset.Icc 1 Pc, if -Fin.ofNat N m = k - j then (1 : ℝ) else 0)) * θ k =
          (∑ k : Fin N,
            (K / (2 * (Pc : ℝ))) *
              (∑ m ∈ Finset.Icc 1 Pc, if Fin.ofNat N m = k - j then (1 : ℝ) else 0) * θ k) +
          (∑ k : Fin N,
            (K / (2 * (Pc : ℝ))) *
              (∑ m ∈ Finset.Icc 1 Pc, if -Fin.ofNat N m = k - j then (1 : ℝ) else 0) * θ k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h0, hmul_split, h1, h2]
    have hcard : (Finset.Icc 1 Pc).card = Pc := by simp
    have hdiff_sum :
        ∑ m ∈ Finset.Icc 1 Pc,
          ((θ (j + Fin.ofNat N m) - θ j) + (θ (j - Fin.ofNat N m) - θ j)) =
        (∑ m ∈ Finset.Icc 1 Pc, θ (j + Fin.ofNat N m)) +
          (∑ m ∈ Finset.Icc 1 Pc, θ (j - Fin.ofNat N m)) - 2 * (Pc : ℝ) * θ j := by
      simp only [sub_add_sub_comm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    rw [hdiff_sum]
    field_simp [hPc_pos.ne']
    ring
  have hmul_p :
      ∑ k : Fin N, (if j = k then γ else 0) * p k = γ * p j := by
    have heq : ∑ k : Fin N, (if j = k then γ else 0) * p k =
        ∑ k : Fin N, (if j = k then γ * p k else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [heq, Finset.sum_ite_eq]
    simp
  have hmul_1 :
      ∑ k : Fin N, (if j = k then (1 : ℝ) else 0) * θ k = θ j := by
    have heq : ∑ k : Fin N, (if j = k then (1 : ℝ) else 0) * θ k =
        ∑ k : Fin N, (if j = k then θ k else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [heq, Finset.sum_ite_eq]
    simp
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, coupledRotorLinearMatrix, Matrix.of_apply,
      ite_true, h1ne0, ite_false, Finset.sum_add_distrib]
    simp only [coupledRotorLinearCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, linearizedMomentum]
    rw [hmul_p, hweight]
    ring
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, coupledRotorLinearMatrix, Matrix.of_apply,
      ite_true, h1ne0, ite_false, add_mul, Finset.sum_add_distrib]
    simp only [coupledRotorLinearCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, linearizedMomentum]
    rw [hmul_p, hmul_1, hweight]
    ring

/-- Block-row-circulant generator `b : Fin N → Matrix (Fin 2) (Fin 2) ℝ` for the linearized
coupled rotor Jacobian matrix. -/
@[expose] noncomputable def coupledRotorLinearBlocks (N : ℕ) [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (d : Fin N) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => if d = 0 then γ else 0
    | 0, 1 => couplingEntryWeight K₀ K Pc d
    | 1, 0 => if d = 0 then γ else 0
    | 1, 1 => (if d = 0 then 1 else 0) + couplingEntryWeight K₀ K Pc d

/-- Exact identification of `coupledRotorLinearMatrix` as a block-row-circulant matrix
(`Matrix.blockRowCirculant`). -/
theorem coupledRotorLinearMatrix_eq_blockRowCirculant (N : ℕ) [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ) :
    coupledRotorLinearMatrix N γ K₀ K Pc =
      Matrix.blockRowCirculant (coupledRotorLinearBlocks N γ K₀ K Pc) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  rw [Matrix.blockRowCirculant_apply]
  fin_cases r <;> fin_cases c <;>
    simp [coupledRotorLinearMatrix, coupledRotorLinearBlocks, eq_comm, sub_eq_zero]

/-- Explicit Fourier block `B_l = blockCirculantBlock b l` for wavenumber `l : Fin N`:
`B_l = !![γ, A_l; γ, 1 + A_l]` with `A_l = modeCouplingCoeff K₀ K Pc (2π l / N)` (Appendix B). -/
theorem blockCirculantBlock_coupledRotorLinearBlocks (N : ℕ) [NeZero N] (γ K₀ K : ℝ)
    {Pc : ℕ} (hPc : 1 ≤ Pc) (l : Fin N) :
    Matrix.blockCirculantBlock
        (fun k ↦ (coupledRotorLinearBlocks N γ K₀ K Pc k).map Complex.ofReal) l =
      Matrix.of fun r c : Fin 2 ↦
        match r, c with
        | 0, 0 => (γ : ℂ)
        | 0, 1 => (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) : ℂ)
        | 1, 0 => (γ : ℂ)
        | 1, 1 => (1 + modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) : ℂ) := by
  have hPc_ne : (Pc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA :
      ∑ k : Fin N, (Matrix.circulantRoot N l) ^ (k : ℕ) * (couplingEntryWeight K₀ K Pc k : ℂ) =
        (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) : ℂ) := by
    have hsum1 :
        ∑ k : Fin N,
          (Matrix.circulantRoot N l) ^ (k : ℕ) *
            ((if k = 0 then -(K₀ + K) else 0 : ℝ) : ℂ) =
          (-(K₀ + K) : ℂ) := by
      have heq :
          ∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) *
              ((if k = 0 then -(K₀ + K) else 0 : ℝ) : ℂ) =
            ∑ k : Fin N, if k = 0 then (-(K₀ + K) : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with h
        · rw [h]; simp
        · simp
      rw [heq, Finset.sum_ite_eq']
      simp
    have hroot_sum : ∀ m : ℕ,
        ∑ k : Fin N,
          (Matrix.circulantRoot N l) ^ (k : ℕ) *
            (((if Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) +
              (if -Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℝ) : ℂ) =
          ((2 * Real.cos (2 * Real.pi * (l : ℕ) / (N : ℝ) * (m : ℝ)) : ℝ) : ℂ) := by
      intro m
      have hpos :
          ∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) *
              ((if Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℂ) =
            (Matrix.circulantRoot N l) ^ ((Fin.ofNat N m : Fin N) : ℕ) := by
        have heq :
            ∑ k : Fin N,
              (Matrix.circulantRoot N l) ^ (k : ℕ) *
                ((if Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℂ) =
              ∑ k : Fin N,
                if Fin.ofNat N m = k then (Matrix.circulantRoot N l) ^ (k : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> simp
        rw [heq, Finset.sum_ite_eq]
        simp
      have hneg :
          ∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) *
              ((if -Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℂ) =
            (Matrix.circulantRoot N l) ^ ((-Fin.ofNat N m : Fin N) : ℕ) := by
        have heq :
            ∑ k : Fin N,
              (Matrix.circulantRoot N l) ^ (k : ℕ) *
                ((if -Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℂ) =
              ∑ k : Fin N,
                if -Fin.ofNat N m = k then (Matrix.circulantRoot N l) ^ (k : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> simp
        rw [heq, Finset.sum_ite_eq]
        simp
      have hsplit :
          ∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) *
              (((if Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) +
                (if -Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℝ) : ℂ) =
            (∑ k : Fin N,
              (Matrix.circulantRoot N l) ^ (k : ℕ) *
                ((if Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℂ)) +
            (∑ k : Fin N,
              (Matrix.circulantRoot N l) ^ (k : ℕ) *
                ((if -Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      rw [hsplit, hpos, hneg, Matrix.circulantRoot_pow_neg]
      have hmod :
          (Matrix.circulantRoot N l) ^ ((Fin.ofNat N m : Fin N) : ℕ) =
            (Matrix.circulantRoot N l) ^ m := by
        have hpow_mod : ((Fin.ofNat N m : Fin N) : ℕ) = m % N := by simp [Fin.ofNat]
        rw [hpow_mod]
        conv_rhs => rw [← Nat.div_add_mod m N]
        rw [pow_add, pow_mul, Matrix.circulantRoot_pow_n, one_pow, one_mul]
      rw [hmod]
      set θarg : ℝ := 2 * Real.pi * (l : ℕ) / (N : ℝ) * (m : ℝ)
      have hexp :
          (Matrix.circulantRoot N l) ^ m = Complex.exp ((θarg : ℂ) * Complex.I) := by
        rw [Matrix.circulantRoot_def, ← Complex.exp_nat_mul]
        congr 1
        dsimp [θarg]
        push_cast
        ring
      rw [hexp]
      have hconj : star (Complex.exp ((θarg : ℂ) * Complex.I)) =
          Complex.exp (((-θarg : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofReal]
      rw [hconj, Complex.exp_mul_I, Complex.exp_mul_I]
      have hcos_neg : Complex.cos ((-θarg : ℝ) : ℂ) = Complex.cos (θarg : ℂ) := by
        rw [Complex.ofReal_neg, Complex.cos_neg]
      have hsin_neg : Complex.sin ((-θarg : ℝ) : ℂ) = -Complex.sin (θarg : ℂ) := by
        rw [Complex.ofReal_neg, Complex.sin_neg]
      rw [hcos_neg, hsin_neg, ← Complex.ofReal_cos]
      push_cast
      ring
    simp only [couplingEntryWeight]
    have hsplit_all :
        ∑ k : Fin N,
          (Matrix.circulantRoot N l) ^ (k : ℕ) *
            (((if k = 0 then -(K₀ + K) else 0) +
              (K / (2 * (Pc : ℝ))) *
                ((∑ m ∈ Finset.Icc 1 Pc, if Fin.ofNat N m = k then (1 : ℝ) else 0) +
                 (∑ m ∈ Finset.Icc 1 Pc, if -Fin.ofNat N m = k then (1 : ℝ) else 0)) : ℝ) : ℂ) =
          (∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) *
              ((if k = 0 then -(K₀ + K) else 0 : ℝ) : ℂ)) +
          (K / (2 * (Pc : ℝ)) : ℂ) *
            ∑ m ∈ Finset.Icc 1 Pc,
              ∑ k : Fin N,
                (Matrix.circulantRoot N l) ^ (k : ℕ) *
                  (((if Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) +
                    (if -Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℝ) : ℂ) := by
      have h1 :
          ∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) *
              (((if k = 0 then -(K₀ + K) else 0) +
                (K / (2 * (Pc : ℝ))) *
                  ((∑ m ∈ Finset.Icc 1 Pc, if Fin.ofNat N m = k then (1 : ℝ) else 0) +
                   (∑ m ∈ Finset.Icc 1 Pc, if -Fin.ofNat N m = k then (1 : ℝ) else 0)) : ℝ) : ℂ) =
          (∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) *
              ((if k = 0 then -(K₀ + K) else 0 : ℝ) : ℂ)) +
          ∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) *
              ((K / (2 * (Pc : ℝ)) : ℂ) *
                ∑ m ∈ Finset.Icc 1 Pc,
                  (((if Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) +
                    (if -Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℝ) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        push_cast
        ring
      rw [h1]
      congr 1
      calc
        ∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) *
              ((K / (2 * (Pc : ℝ)) : ℂ) *
                ∑ m ∈ Finset.Icc 1 Pc,
                  (((if Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) +
                    (if -Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℝ) : ℂ)) =
            (K / (2 * (Pc : ℝ)) : ℂ) *
              ∑ k : Fin N, ∑ m ∈ Finset.Icc 1 Pc,
                (Matrix.circulantRoot N l) ^ (k : ℕ) *
                  (((if Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) +
                    (if -Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
        _ = (K / (2 * (Pc : ℝ)) : ℂ) *
              ∑ m ∈ Finset.Icc 1 Pc, ∑ k : Fin N,
                (Matrix.circulantRoot N l) ^ (k : ℕ) *
                  (((if Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) +
                    (if -Fin.ofNat N m = k then (1 : ℝ) else 0 : ℝ) : ℝ) : ℂ) := by
          congr 1
          exact Finset.sum_comm
    rw [hsplit_all, hsum1]
    simp_rw [hroot_sum]
    rw [modeCouplingCoeff_def, cosineSum_def]
    have hsum_two :
        ∑ m ∈ Finset.Icc 1 Pc,
          ((2 * Real.cos (2 * Real.pi * (l : ℕ) / (N : ℝ) * (m : ℝ)) : ℝ) : ℂ) =
          (2 : ℂ) * ∑ m ∈ Finset.Icc 1 Pc,
            ((Real.cos (2 * Real.pi * (l : ℕ) / (N : ℝ) * (m : ℝ)) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      push_cast
      ring
    rw [hsum_two]
    push_cast
    have htwo : ((2 * (Pc : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show 2 * (Pc : ℝ) ≠ 0 by positivity)
    have hPcC : (Pc : ℂ) ≠ 0 := by exact_mod_cast hPc_ne
    have harg_eq :
        ∑ m ∈ Finset.Icc 1 Pc,
          ((Real.cos (2 * Real.pi * (l : ℕ) / (N : ℝ) * (m : ℝ)) : ℝ) : ℂ) =
          ∑ m ∈ Finset.Icc 1 Pc,
            Complex.cos ((2 : ℂ) * (Real.pi : ℂ) * ((l : ℕ) : ℂ) / (N : ℂ) * (m : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have harg :
          ((2 * Real.pi * (l : ℕ) / (N : ℝ) * (m : ℝ) : ℝ) : ℂ) =
            (2 : ℂ) * (Real.pi : ℂ) * ((l : ℕ) : ℂ) / (N : ℂ) * (m : ℂ) := by
        push_cast
        rfl
      rw [← harg, Complex.ofReal_cos]
    rw [← harg_eq]
    field_simp [htwo, hPcC]
  have hdiag_gamma :
      ∑ k : Fin N,
        (Matrix.circulantRoot N l) ^ (k : ℕ) * ((if k = 0 then γ else 0 : ℝ) : ℂ) = (γ : ℂ) := by
    have heq :
        ∑ k : Fin N,
          (Matrix.circulantRoot N l) ^ (k : ℕ) * ((if k = 0 then γ else 0 : ℝ) : ℂ) =
          ∑ k : Fin N, if k = 0 then (γ : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · rw [h]; simp
      · simp
    rw [heq, Finset.sum_ite_eq']
    simp
  have hdiag_one :
      ∑ k : Fin N,
        (Matrix.circulantRoot N l) ^ (k : ℕ) * ((if k = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) = 1 := by
    have heq :
        ∑ k : Fin N,
          (Matrix.circulantRoot N l) ^ (k : ℕ) * ((if k = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) =
          ∑ k : Fin N, if k = 0 then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · rw [h]; simp
      · simp
    rw [heq, Finset.sum_ite_eq']
    simp
  ext r c
  rw [Matrix.blockCirculantBlock_apply]
  fin_cases r <;> fin_cases c
  · simp [coupledRotorLinearBlocks, hdiag_gamma]
  · simp [coupledRotorLinearBlocks, hA]
  · simp [coupledRotorLinearBlocks, hdiag_gamma]
  · have hsplit1 :
        ∑ k : Fin N,
          (Matrix.circulantRoot N l) ^ (k : ℕ) *
            (((if k = 0 then (1 : ℝ) else 0) + couplingEntryWeight K₀ K Pc k : ℝ) : ℂ) =
          (∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) * ((if k = 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) +
          ∑ k : Fin N,
            (Matrix.circulantRoot N l) ^ (k : ℕ) * (couplingEntryWeight K₀ K Pc k : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    simp only [coupledRotorLinearBlocks, Matrix.map_apply, Matrix.of_apply]
    rw [hsplit1, hdiag_one, hA]

/-- Characteristic polynomial of each `2 × 2` Fourier mode block equals
`modeCharpoly γ (modeCouplingCoeff K₀ K Pc (2π l / N))` (Appendix B). -/
theorem charpoly_blockCirculantBlock_coupledRotor (N : ℕ) [NeZero N] (γ K₀ K : ℝ)
    {Pc : ℕ} (hPc : 1 ≤ Pc) (l : Fin N) :
    (Matrix.blockCirculantBlock
        (fun k ↦ (coupledRotorLinearBlocks N γ K₀ K Pc k).map Complex.ofReal) l).charpoly =
      modeCharpoly γ (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ))) := by
  rw [blockCirculantBlock_coupledRotorLinearBlocks N γ K₀ K hPc l, Matrix.charpoly_fin_two]
  have htr :
      (Matrix.of fun r c : Fin 2 ↦
        match r, c with
        | 0, 0 => (γ : ℂ)
        | 0, 1 => (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) : ℂ)
        | 1, 0 => (γ : ℂ)
        | 1, 1 => (1 + modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) : ℂ)).trace =
      ((γ + 1 + modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply]
    push_cast
    ring
  have hdet :
      (Matrix.of fun r c : Fin 2 ↦
        match r, c with
        | 0, 0 => (γ : ℂ)
        | 0, 1 => (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) : ℂ)
        | 1, 0 => (γ : ℂ)
        | 1, 1 => (1 + modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ)) : ℂ)).det =
      (γ : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    ring
  rw [htr, hdet, modeCharpoly_def]

/-- Full `2N × 2N` characteristic polynomial factorization over `ℂ` of the linearized coupled
dissipative kicked rotor matrix into `N` quadratic Fourier blocks (Appendix B). -/
theorem charpoly_coupledRotorLinearMatrix (N : ℕ) [NeZero N] (γ K₀ K : ℝ)
    {Pc : ℕ} (hPc : 1 ≤ Pc) :
    ((coupledRotorLinearMatrix N γ K₀ K Pc).map Complex.ofReal).charpoly =
      ∏ l : Fin N,
        modeCharpoly γ (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ))) := by
  rw [coupledRotorLinearMatrix_eq_blockRowCirculant, Matrix.blockRowCirculant_map,
    Matrix.charpoly_blockRowCirculant]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  exact charpoly_blockCirculantBlock_coupledRotor N γ K₀ K hPc l

/-- Eigenvalue characterization for the full `2N × 2N` linearized coupled rotor Jacobian:
`μ : ℂ` is an eigenvalue (root of the characteristic polynomial) iff `μ = λ_w^+` or `μ = λ_w^-`
for some discrete Fourier mode `w = 2π l / N`. -/
theorem isRoot_charpoly_coupledRotorLinearMatrix_iff (N : ℕ) [NeZero N] (γ K₀ K : ℝ)
    {Pc : ℕ} (hPc : 1 ≤ Pc) (μ : ℂ) :
    ((coupledRotorLinearMatrix N γ K₀ K Pc).map Complex.ofReal).charpoly.IsRoot μ ↔
      ∃ l : Fin N,
        μ = modeEigenvaluePlus γ
              (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ))) ∨
        μ = modeEigenvalueMinus γ
              (modeCouplingCoeff K₀ K Pc (2 * Real.pi * (l : ℕ) / (N : ℝ))) := by
  rw [charpoly_coupledRotorLinearMatrix N γ K₀ K hPc, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, ← Polynomial.IsRoot.def, isRoot_modeCharpoly_iff]

/-- Complete linear-stability spectrum theorem (Section III.A and Appendix B combined):
for `γ ∈ (0, 1)`, `K₀ > 1`, `K > 0`, `Pc ≥ 1`, and even `N ≥ 2`:
1. Every upper eigenvalue `λ_l^+` lies strictly inside the open unit disk (`‖λ_l^+‖ < 1`).
2. `-1` is an eigenvalue of the linearized Jacobian at `K = periodDoublingCriticalCoupling`. -/
theorem coupledRotorLinearMatrix_critical_spectrum (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (heven : Even N) {γ K₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hK₀ : 1 < K₀)
    {Pc : ℕ} (hPc : 1 ≤ Pc) (hK_pos : 0 < periodDoublingCriticalCoupling N Pc γ K₀) :
    (∀ l : Fin N,
      ‖modeEigenvaluePlus γ
        (modeCouplingCoeff K₀ (periodDoublingCriticalCoupling N Pc γ K₀) Pc
          (2 * Real.pi * (l : ℕ) / (N : ℝ)))‖ < 1) ∧
    ((coupledRotorLinearMatrix N γ K₀
        (periodDoublingCriticalCoupling N Pc γ K₀) Pc).map Complex.ofReal).charpoly.IsRoot
      (-1 : ℂ) := by
  refine ⟨fun l ↦ norm_modeEigenvaluePlus_lt_one hγ0 hγ1 hK₀ hK_pos hPc _, ?_⟩
  rw [isRoot_charpoly_coupledRotorLinearMatrix_iff N γ K₀ _ hPc (-1 : ℂ)]
  have hcrit :=
    (periodDoublingCriticalCoupling_iff (N := N) (Pc := Pc) hN heven hPc hK_pos).mpr rfl
  rcases hcrit.2 with ⟨l, hl⟩
  refine ⟨l, Or.inr ?_⟩
  exact (modeEigenvalueMinus_eq_neg_one_of_eq hγ1 hl).symm

/-- Joint non-vacuity witness instantiating `coupledRotorLinearMatrix_critical_spectrum` on the
paper's primary example `(γ, K₀, N, Pc) = (0.8, 2, 100, 32)` (Section III.A, `Fig. 1`). -/
theorem paper_N100_Pc32_linearMatrix_witness :
    let γ : ℝ := 4 / 5
    let K₀ : ℝ := 2
    let K_crit : ℝ := periodDoublingCriticalCoupling 100 32 γ K₀
    (∀ l : Fin 100,
      ‖modeEigenvaluePlus γ
        (modeCouplingCoeff K₀ K_crit 32 (2 * Real.pi * (l : ℕ) / (100 : ℝ)))‖ < 1) ∧
    ((coupledRotorLinearMatrix 100 γ K₀ K_crit 32).map Complex.ofReal).charpoly.IsRoot
      (-1 : ℂ) :=
  coupledRotorLinearMatrix_critical_spectrum 100 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (periodDoublingCriticalCoupling_pos (by decide) (by decide) (by decide) (by norm_num))

end BlockCirculantSpectrum

end Papers.arxiv_2506_10828
