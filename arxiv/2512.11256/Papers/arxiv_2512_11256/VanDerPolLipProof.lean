module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_11256.OptimalControl
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2512_11256.VanDerPolBounds

/-!
# Certified Euclidean Lipschitz Derivative Bound ($M = 3/10$) for the Van der Pol RK4 Map

Quantitative proof that the Fréchet derivative `vdpDiscreteDF` of the 4-stage RK4 Van der Pol
discretization (`τ = 1/20`) on `EuclideanSpace ℝ (Fin 3)` has Euclidean Lipschitz constant
$M = 3 / 10$ on `vdpInEuclidDom`, supporting `Papers.arxiv_2512_11256.VanDerPolModel`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_11256.vdpInEuclidDom`, `Papers.arxiv_2512_11256.vdpRK4Map`,
  `Papers.arxiv_2512_11256.vdpDiscreteDF`: Euclidean domain predicate, 4-stage RK4 map at
  $\tau = 1/20$, and its explicit Fréchet derivative.
- `Papers.arxiv_2512_11256.vdpRK4Map_eq`, `Papers.arxiv_2512_11256.vdpRK4Map_hasFDerivAt`,
  `Papers.arxiv_2512_11256.vdpDiscreteDF_lipschitz_threeTenths`: 4-stage unfolding, global
  Fréchet differentiability, and certified Lipschitz bound $M = 3/10$.
-/

public section

namespace Papers.arxiv_2512_11256

private theorem abs_le_of_sq_le_sq_nonneg {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : |x| ≤ y := by
  calc
    |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h
    _ = y := Real.sqrt_sq hy

/-- Domain predicate `(p 0)^2 + (p 1)^2 ≤ 9 ∧ |p 2| ≤ 2` on `EuclideanSpace ℝ (Fin 3)`
corresponding to `euclidPairEquiv '' (vdpStateSet ×ˢ vdpInputSet)`. -/
def vdpInEuclidDom (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (p 0) ^ 2 + (p 1) ^ 2 ≤ 9 ∧ |p 2| ≤ 2

/-- Characterization of `vdpInEuclidDom`. -/
theorem vdpInEuclidDom_iff (p : EuclideanSpace ℝ (Fin 3)) :
    vdpInEuclidDom p ↔ (p 0) ^ 2 + (p 1) ^ 2 ≤ 9 ∧ |p 2| ≤ 2 := by
  unfold vdpInEuclidDom
  rfl

private theorem convex_vdpInEuclidDom :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | vdpInEuclidDom p} := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp_x, hp_u⟩ := hp
  obtain ⟨hq_x, hq_u⟩ := hq
  refine ⟨?_, ?_⟩
  · have h0 : (a • p + b • q) 0 = a * p 0 + b * q 0 := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [h0, h1]
    have hsum : (a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 2 =
        a * ((p 0) ^ 2 + (p 1) ^ 2) + b * ((q 0) ^ 2 + (q 1) ^ 2) -
          a * b * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
      calc
        (a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 2
          = (a + b) * (a * ((p 0) ^ 2 + (p 1) ^ 2) + b * ((q 0) ^ 2 + (q 1) ^ 2)) -
              a * b * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
        _ = _ := by rw [hab, one_mul]
    have hneg : 0 ≤ a * b * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by positivity
    nlinarith
  · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [abs_le] at hp_u hq_u ⊢
    constructor <;> nlinarith

private noncomputable def vdpVf (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -x 0 - (1 / 2) * x 1 * (1 - (x 0) ^ 2) + x 0 * u 0]

private noncomputable def vdpZ0 (p : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ := ![p 0, p 1]
private noncomputable def vdpK0 (p : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ :=
  vdpVf (vdpZ0 p) ![p 2]
private noncomputable def vdpZ1 : EuclideanSpace ℝ (Fin 3) → (Fin 2 → ℝ) :=
  vdpZ0 + (1 / 40 : ℝ) • vdpK0
private noncomputable def vdpK1 (p : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ :=
  vdpVf (vdpZ1 p) ![p 2]
private noncomputable def vdpZ2 : EuclideanSpace ℝ (Fin 3) → (Fin 2 → ℝ) :=
  vdpZ0 + (1 / 40 : ℝ) • vdpK1
private noncomputable def vdpK2 (p : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ :=
  vdpVf (vdpZ2 p) ![p 2]
private noncomputable def vdpZ3 : EuclideanSpace ℝ (Fin 3) → (Fin 2 → ℝ) :=
  vdpZ0 + (1 / 20 : ℝ) • vdpK2
private noncomputable def vdpK3 (p : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ :=
  vdpVf (vdpZ3 p) ![p 2]

/-- Four-stage RK4 Van der Pol map at $\tau = 1/20$ over `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def vdpRK4Map : EuclideanSpace ℝ (Fin 3) → (Fin 2 → ℝ) :=
  vdpZ0 + (1 / 120 : ℝ) • (vdpK0 + (2 : ℝ) • vdpK1 + (2 : ℝ) • vdpK2 + vdpK3)

/-- Explicit 4-stage expansion of `vdpRK4Map`. -/
theorem vdpRK4Map_eq (p : EuclideanSpace ℝ (Fin 3)) :
    let vf : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun x u ↦ ![x 1, -x 0 - (1 / 2) * x 1 * (1 - (x 0) ^ 2) + x 0 * u 0]
    let x : Fin 2 → ℝ := ![p 0, p 1]
    let u : Fin 1 → ℝ := ![p 2]
    let k₁ := vf x u
    let k₂ := vf (x + (1 / 40 : ℝ) • k₁) u
    let k₃ := vf (x + (1 / 40 : ℝ) • k₂) u
    let k₄ := vf (x + (1 / 20 : ℝ) • k₃) u
    vdpRK4Map p = x + (1 / 120 : ℝ) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := by
  simp only [vdpRK4Map, vdpZ0, vdpK0, vdpZ1, vdpK1, vdpZ2, vdpK2, vdpZ3, vdpK3, vdpVf,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private noncomputable def vdpVFDerivCLM (z : Fin 2 → ℝ) (u : ℝ)
    (DZ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ) :=
  let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ)
  let dz₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) 0).comp DZ
  let dz₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) 1).comp DZ
  ContinuousLinearMap.pi
    ![dz₁, (z 0 * z 1 + u - 1) • dz₀ + ((z 0 ^ 2 - 1) / 2) • dz₁ + z 0 • π 2]

private theorem vdp_hasFDerivAt_vf {Z : EuclideanSpace ℝ (Fin 3) → (Fin 2 → ℝ)}
    {DZ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ)} {p : EuclideanSpace ℝ (Fin 3)}
    (hZ : HasFDerivAt Z DZ p) :
    HasFDerivAt (fun x ↦ vdpVf (Z x) ![x 2]) (vdpVFDerivCLM (Z p) (p 2) DZ) p := by
  let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ)
  have hZ0 : HasFDerivAt (fun x ↦ Z x 0)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).comp DZ) p :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt.comp p hZ
  have hZ1 : HasFDerivAt (fun x ↦ Z x 1)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).comp DZ) p :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).hasFDerivAt.comp p hZ
  have hU : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) (π 2) p := (π 2).hasFDerivAt
  have hf1 :
      HasFDerivAt
        (fun x ↦ -Z x 0 - (1 / 2) * Z x 1 * (1 - (Z x 0) ^ 2) + Z x 0 * x 2)
        ((Z p 0 * Z p 1 + p 2 - 1) • ((ContinuousLinearMap.proj (R := ℝ) 0).comp DZ) +
          ((Z p 0 ^ 2 - 1) / 2) • ((ContinuousLinearMap.proj (R := ℝ) 1).comp DZ) +
          Z p 0 • π 2) p := by
    have h_eq1 :
        (fun x ↦ -Z x 0 - (1 / 2) * Z x 1 * (1 - (Z x 0) ^ 2) + Z x 0 * x 2) =
          fun x ↦ -Z x 0 - (1 / 2) * Z x 1 * (1 - Z x 0 * Z x 0) + Z x 0 * x 2 := by
      ext x; simp only [sq]
    rw [h_eq1]
    have hZ0_sq := hZ0.mul hZ0
    have h_raw :=
      (hZ0.neg.sub (((hZ1.const_mul (1 / 2)).mul ((hasFDerivAt_const (1 : ℝ) p).sub hZ0_sq)))).add
        (hZ0.mul hU)
    convert h_raw using 1
    ext dp
    simp only [add_apply, sub_apply, neg_apply, zero_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Pi.sub_apply, Pi.mul_apply, sq]
    ring
  have heq : (fun x ↦ vdpVf (Z x) ![x 2]) =
      fun x i ↦
        ![Z x 1, -Z x 0 - (1 / 2) * Z x 1 * (1 - (Z x 0) ^ 2) + Z x 0 * x 2] i := by
    ext x i; fin_cases i <;> simp [vdpVf]
  rw [heq]
  exact hasFDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact hZ1
    · exact hf1

private noncomputable def vdpDZ0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ) :=
  let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ)
  ContinuousLinearMap.pi ![π 0, π 1]
private noncomputable def vdpDK0 (p : EuclideanSpace ℝ (Fin 3)) :=
  vdpVFDerivCLM (vdpZ0 p) (p 2) vdpDZ0
private noncomputable def vdpDZ1 (p : EuclideanSpace ℝ (Fin 3)) :=
  vdpDZ0 + (1 / 40 : ℝ) • vdpDK0 p
private noncomputable def vdpDK1 (p : EuclideanSpace ℝ (Fin 3)) :=
  vdpVFDerivCLM (vdpZ1 p) (p 2) (vdpDZ1 p)
private noncomputable def vdpDZ2 (p : EuclideanSpace ℝ (Fin 3)) :=
  vdpDZ0 + (1 / 40 : ℝ) • vdpDK1 p
private noncomputable def vdpDK2 (p : EuclideanSpace ℝ (Fin 3)) :=
  vdpVFDerivCLM (vdpZ2 p) (p 2) (vdpDZ2 p)
private noncomputable def vdpDZ3 (p : EuclideanSpace ℝ (Fin 3)) :=
  vdpDZ0 + (1 / 20 : ℝ) • vdpDK2 p
private noncomputable def vdpDK3 (p : EuclideanSpace ℝ (Fin 3)) :=
  vdpVFDerivCLM (vdpZ3 p) (p 2) (vdpDZ3 p)

/-- Explicit Fréchet derivative of `vdpRK4Map`. -/
noncomputable def vdpDiscreteDF (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ) :=
  vdpDZ0 + (1 / 120 : ℝ) • (vdpDK0 p + (2 : ℝ) • vdpDK1 p + (2 : ℝ) • vdpDK2 p + vdpDK3 p)

private theorem vdpZ0_hasFDerivAt (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt vdpZ0 vdpDZ0 p := by
  let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ)
  have heq : vdpZ0 = fun x i ↦ ![x 0, x 1] i := by
    ext x i; fin_cases i <;> simp [vdpZ0]
  rw [heq]
  exact hasFDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact (π 0).hasFDerivAt
    · exact (π 1).hasFDerivAt

/-- Global Fréchet differentiability of `vdpRK4Map` with derivative `vdpDiscreteDF`. -/
theorem vdpRK4Map_hasFDerivAt (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt vdpRK4Map (vdpDiscreteDF p) p := by
  have hZ0 : HasFDerivAt vdpZ0 vdpDZ0 p := vdpZ0_hasFDerivAt p
  have hK0 : HasFDerivAt vdpK0 (vdpDK0 p) p := vdp_hasFDerivAt_vf hZ0
  have hZ1 : HasFDerivAt vdpZ1 (vdpDZ1 p) p := hZ0.add (hK0.const_smul (1 / 40))
  have hK1 : HasFDerivAt vdpK1 (vdpDK1 p) p := vdp_hasFDerivAt_vf hZ1
  have hZ2 : HasFDerivAt vdpZ2 (vdpDZ2 p) p := hZ0.add (hK1.const_smul (1 / 40))
  have hK2 : HasFDerivAt vdpK2 (vdpDK2 p) p := vdp_hasFDerivAt_vf hZ2
  have hZ3 : HasFDerivAt vdpZ3 (vdpDZ3 p) p := hZ0.add (hK2.const_smul (1 / 20))
  have hK3 : HasFDerivAt vdpK3 (vdpDK3 p) p := vdp_hasFDerivAt_vf hZ3
  exact hZ0.add ((((hK0.add (hK1.const_smul 2)).add (hK2.const_smul 2)).add hK3).const_smul
    (1 / 120))

private theorem vdp_vf_sub_norm_sq_le {z₁ z₀ : Fin 2 → ℝ} {u : Fin 1 → ℝ} {R J : ℝ}
    (hJ : 0 ≤ J) (hz0 : (z₀ 0) ^ 2 + (z₀ 1) ^ 2 ≤ R) (hz1 : (z₁ 0) ^ 2 + (z₁ 1) ^ 2 ≤ R)
    (hJ_bd : ∀ z : Fin 2 → ℝ, (z 0) ^ 2 + (z 1) ^ 2 ≤ R →
      1 + ((z 0 * z 1 + u 0 - 1) ^ 2 + ((z 0 ^ 2 - 1) / 2) ^ 2 + (z 0) ^ 2) ≤ J ^ 2) :
    (vdpVf z₁ u 0 - vdpVf z₀ u 0) ^ 2 + (vdpVf z₁ u 1 - vdpVf z₀ u 1) ^ 2 ≤
      J ^ 2 * ((z₁ 0 - z₀ 0) ^ 2 + (z₁ 1 - z₀ 1) ^ 2) := by
  let toE3 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun v ↦ euclidPairEquiv (v, (0 : Fin 1 → ℝ))
  have htoE3_norm : ∀ v : Fin 2 → ℝ, ‖toE3 v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := fun v ↦ by
    have h0 : toE3 v 0 = v 0 := euclidPairEquiv_apply_castAdd v (0 : Fin 1 → ℝ) 0
    have h1 : toE3 v 1 = v 1 := euclidPairEquiv_apply_castAdd v (0 : Fin 1 → ℝ) 1
    have h2 : toE3 v 2 = 0 := euclidPairEquiv_apply_natAdd v (0 : Fin 1 → ℝ) 0
    rw [vdp_euclid_sq, h0, h1, h2]; ring
  let e₀ : EuclideanSpace ℝ (Fin 3) := toE3 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := toE3 ![0, 1]
  have htoE3_eq : ∀ v : Fin 2 → ℝ, toE3 v = v 0 • e₀ + v 1 • e₁ := fun v ↦ by
    ext i
    have hv0 : toE3 v 0 = v 0 := euclidPairEquiv_apply_castAdd v (0 : Fin 1 → ℝ) 0
    have hv1 : toE3 v 1 = v 1 := euclidPairEquiv_apply_castAdd v (0 : Fin 1 → ℝ) 1
    have hv2 : toE3 v 2 = 0 := euclidPairEquiv_apply_natAdd v (0 : Fin 1 → ℝ) 0
    have ha0 : e₀ 0 = 1 := euclidPairEquiv_apply_castAdd ![1, 0] (0 : Fin 1 → ℝ) 0
    have ha1 : e₀ 1 = 0 := euclidPairEquiv_apply_castAdd ![1, 0] (0 : Fin 1 → ℝ) 1
    have ha2 : e₀ 2 = 0 := euclidPairEquiv_apply_natAdd ![1, 0] (0 : Fin 1 → ℝ) 0
    have hb0 : e₁ 0 = 0 := euclidPairEquiv_apply_castAdd ![0, 1] (0 : Fin 1 → ℝ) 0
    have hb1 : e₁ 1 = 1 := euclidPairEquiv_apply_castAdd ![0, 1] (0 : Fin 1 → ℝ) 1
    have hb2 : e₁ 2 = 0 := euclidPairEquiv_apply_natAdd ![0, 1] (0 : Fin 1 → ℝ) 0
    fin_cases i
    · change toE3 v 0 = (v 0 • e₀ + v 1 • e₁) 0
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        hv0, ha0, hb0]; ring
    · change toE3 v 1 = (v 0 • e₀ + v 1 • e₁) 1
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        hv1, ha1, hb1]; ring
    · change toE3 v 2 = (v 0 • e₀ + v 1 • e₁) 2
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        hv2, ha2, hb2]; ring
  let γ : ℝ → (Fin 2 → ℝ) := fun t ↦ (1 - t) • z₀ + t • z₁
  let dz₀ : ℝ := z₁ 0 - z₀ 0
  let dz₁ : ℝ := z₁ 1 - z₀ 1
  let ψ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ toE3 (vdpVf (γ t) u) - toE3 (vdpVf z₀ u)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t 0) ^ 2 + (γ t 1) ^ 2 ≤ R := by
    intro t ht
    have h0 : γ t 0 = (1 - t) * z₀ 0 + t * z₁ 0 := by simp [γ]
    have h1 : γ t 1 = (1 - t) * z₀ 1 + t * z₁ 1 := by simp [γ]
    rw [h0, h1]
    have hid : ((1 - t) * z₀ 0 + t * z₁ 0) ^ 2 + ((1 - t) * z₀ 1 + t * z₁ 1) ^ 2 =
        (1 - t) * ((z₀ 0) ^ 2 + (z₀ 1) ^ 2) + t * ((z₁ 0) ^ 2 + (z₁ 1) ^ 2) -
          (1 - t) * t * ((z₀ 0 - z₁ 0) ^ 2 + (z₀ 1 - z₁ 1) ^ 2) := by ring
    have hnn : 0 ≤ (1 - t) * t * ((z₀ 0 - z₁ 0) ^ 2 + (z₀ 1 - z₁ 1) ^ 2) := by
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have ht0 : 0 ≤ t := ht.1
      positivity
    nlinarith [ht.1, sub_nonneg.mpr ht.2]
  have hψ_deriv : ∀ t : ℝ,
      HasDerivAt ψ
        (toE3 ![dz₁, (γ t 0 * γ t 1 + u 0 - 1) * dz₀ + ((γ t 0 ^ 2 - 1) / 2) * dz₁]) t := by
    intro t
    have hγ0 : HasDerivAt (fun s ↦ γ s 0) dz₀ t := by
      have h_eq : (fun s ↦ γ s 0) = fun s ↦ z₀ 0 + s * dz₀ := by
        ext s; simp only [γ, dz₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h_eq]
      simpa using ((hasDerivAt_id' t).mul_const dz₀).const_add (z₀ 0)
    have hγ1 : HasDerivAt (fun s ↦ γ s 1) dz₁ t := by
      have h_eq : (fun s ↦ γ s 1) = fun s ↦ z₀ 1 + s * dz₁ := by
        ext s; simp only [γ, dz₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h_eq]
      simpa using ((hasDerivAt_id' t).mul_const dz₁).const_add (z₀ 1)
    have hf0 : HasDerivAt (fun s ↦ vdpVf (γ s) u 0) dz₁ t := by
      simpa [vdpVf] using hγ1
    have hf1 :
        HasDerivAt (fun s ↦ vdpVf (γ s) u 1)
          ((γ t 0 * γ t 1 + u 0 - 1) * dz₀ + ((γ t 0 ^ 2 - 1) / 2) * dz₁) t := by
      have h_eq : (fun s ↦ vdpVf (γ s) u 1) =
          fun s ↦ -γ s 0 - (1 / 2) * γ s 1 * (1 - γ s 0 * γ s 0) + γ s 0 * u 0 := by
        ext s; simp [vdpVf, sq]
      rw [h_eq]
      have hγ0_sq := hγ0.mul hγ0
      have h_raw := (hγ0.neg.sub
        (((hγ1.const_mul (1 / 2)).mul ((hasDerivAt_const t 1).sub hγ0_sq)))).add
        (hγ0.mul_const (u 0))
      exact h_raw.congr_deriv (by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring)
    have hψ_eq : ψ = fun s ↦
        (vdpVf (γ s) u 0 • e₀ + vdpVf (γ s) u 1 • e₁) - toE3 (vdpVf z₀ u) := by
      ext s i; exact congrArg (fun x ↦ (x - toE3 (vdpVf z₀ u)) i) (htoE3_eq _)
    rw [hψ_eq]
    convert ((hf0.smul_const e₀).add (hf1.smul_const e₁)).sub_const (toE3 (vdpVf z₀ u)) using 1
    rw [htoE3_eq]
    simp
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt
  have hψ_right : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt ψ
        (toE3 ![dz₁, (γ t 0 * γ t 1 + u 0 - 1) * dz₀ + ((γ t 0 ^ 2 - 1) / 2) * dz₁])
        (Set.Ici t) t :=
    fun t _ ↦ (hψ_deriv t).hasDerivWithinAt
  let N : ℝ := Real.sqrt (dz₀ ^ 2 + dz₁ ^ 2)
  have hN_sq : N ^ 2 = dz₀ ^ 2 + dz₁ ^ 2 := Real.sq_sqrt (by positivity)
  let B : ℝ → ℝ := fun t ↦ (J * N) * t
  have hB : ∀ t : ℝ, HasDerivAt B (J * N) t := fun t ↦ by
    simpa [B] using (hasDerivAt_id' t).const_mul (J * N)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖toE3 ![dz₁, (γ t 0 * γ t 1 + u 0 - 1) * dz₀ + ((γ t 0 ^ 2 - 1) / 2) * dz₁]‖ ≤ J * N := by
    intro t ht
    have hdisk := hJ_bd (γ t) (hγ_mem t (Set.Ico_subset_Icc_self ht))
    have hsq :
        ‖toE3 ![dz₁, (γ t 0 * γ t 1 + u 0 - 1) * dz₀ + ((γ t 0 ^ 2 - 1) / 2) * dz₁]‖ ^ 2 ≤
          (J * N) ^ 2 := by
      rw [htoE3_norm]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs :
          ((γ t 0 * γ t 1 + u 0 - 1) * dz₀ + ((γ t 0 ^ 2 - 1) / 2) * dz₁) ^ 2 ≤
            ((γ t 0 * γ t 1 + u 0 - 1) ^ 2 + ((γ t 0 ^ 2 - 1) / 2) ^ 2) *
              (dz₀ ^ 2 + dz₁ ^ 2) := by
        nlinarith [sq_nonneg ((γ t 0 * γ t 1 + u 0 - 1) * dz₁ - ((γ t 0 ^ 2 - 1) / 2) * dz₀)]
      have hdz_le : dz₁ ^ 2 ≤ 1 * (dz₀ ^ 2 + dz₁ ^ 2) := by linarith [sq_nonneg dz₀]
      have hrow : 1 + ((γ t 0 * γ t 1 + u 0 - 1) ^ 2 + ((γ t 0 ^ 2 - 1) / 2) ^ 2) ≤ J ^ 2 := by
        linarith [sq_nonneg (γ t 0), hdisk]
      have h1 : dz₁ ^ 2 + ((γ t 0 * γ t 1 + u 0 - 1) * dz₀ + ((γ t 0 ^ 2 - 1) / 2) * dz₁) ^ 2 ≤
          (1 + ((γ t 0 * γ t 1 + u 0 - 1) ^ 2 + ((γ t 0 ^ 2 - 1) / 2) ^ 2)) *
            (dz₀ ^ 2 + dz₁ ^ 2) := by
        linarith [hcs, hdz_le]
      have h2 := mul_le_mul_of_nonneg_right hrow (by positivity : 0 ≤ dz₀ ^ 2 + dz₁ ^ 2)
      rw [mul_pow, hN_sq]
      exact h1.trans h2
    calc
      ‖toE3 ![dz₁, (γ t 0 * γ t 1 + u 0 - 1) * dz₀ + ((γ t 0 ^ 2 - 1) / 2) * dz₁]‖
        = Real.sqrt (‖toE3 ![dz₁, (γ t 0 * γ t 1 + u 0 - 1) * dz₀ +
            ((γ t 0 ^ 2 - 1) / 2) * dz₁]‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((J * N) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = J * N := Real.sqrt_sq (mul_nonneg hJ (Real.sqrt_nonneg _))
  have ha : ‖ψ 0‖ ≤ B 0 := by
    have hγ0 : γ 0 = z₀ := by ext i; simp [γ]
    simp [ψ, hγ0, B]
  have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    hψ_cont hψ_right ha hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  have hψ1 : ψ 1 = toE3 (vdpVf z₁ u - vdpVf z₀ u) := by
    have hγ1 : γ 1 = z₁ := by ext i; simp [γ]
    simp only [ψ, hγ1, toE3]
    rw [← map_sub, Prod.mk_sub_mk, sub_zero]
  have hB1 : B 1 = J * N := by simp [B]
  rw [hψ1, hB1] at hmv
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv 2
  rw [htoE3_norm, mul_pow, hN_sq] at hsq
  simpa [Pi.sub_apply, dz₀, dz₁] using hsq

private theorem vdp_stage_radii {p : EuclideanSpace ℝ (Fin 3)} (hp : vdpInEuclidDom p) :
    ((vdpZ0 p 0) ^ 2 + (vdpZ0 p 1) ^ 2 ≤ 9) ∧
    ((vdpK0 p 0) ^ 2 + (vdpK0 p 1) ^ 2 ≤ 151) ∧
    ((vdpZ1 p 0) ^ 2 + (vdpZ1 p 1) ^ 2 ≤ 199 / 20) ∧
    ((vdpK1 p 0) ^ 2 + (vdpK1 p 1) ^ 2 ≤ 181) ∧
    ((vdpZ2 p 0) ^ 2 + (vdpZ2 p 1) ^ 2 ≤ 253 / 25) ∧
    ((vdpK2 p 0) ^ 2 + (vdpK2 p 1) ^ 2 ≤ 187) ∧
    ((vdpZ3 p 0) ^ 2 + (vdpZ3 p 1) ^ 2 ≤ 1153 / 100) := by
  obtain ⟨hp_x, hp_u⟩ := hp
  have hz0 : (vdpZ0 p 0) ^ 2 + (vdpZ0 p 1) ^ 2 ≤ 9 := by simpa [vdpZ0] using hp_x
  have hu : |(![p 2] : Fin 1 → ℝ) 0| ≤ 2 := by simpa using hp_u
  have hk0 : (vdpK0 p 0) ^ 2 + (vdpK0 p 1) ^ 2 ≤ 151 := by
    have hc : (vdpK0 p 0) ^ 2 + (vdpK0 p 1) ^ 2 ≤
        (9 - (vdpZ0 p 0) ^ 2) + 9 * (1 + (1 / 2 : ℝ)) * (vdpZ0 p 0) ^ 2 +
          ((1 + 1 / (1 / 2 : ℝ)) / 4) * (9 - (vdpZ0 p 0) ^ 2) * ((vdpZ0 p 0) ^ 2 - 1) ^ 2 := by
      simpa [vdpK0, vdpVf] using
        vdp_vf_norm_sq_le_cubic (R := 9) (lam := 1 / 2) (by norm_num) hz0 hu
    have hid : (151 : ℝ) - ((9 - (vdpZ0 p 0) ^ 2) + 9 * (1 + (1 / 2 : ℝ)) * (vdpZ0 p 0) ^ 2 +
        ((1 + 1 / (1 / 2 : ℝ)) / 4) * (9 - (vdpZ0 p 0) ^ 2) * ((vdpZ0 p 0) ^ 2 - 1) ^ 2) =
        ((vdpZ0 p 0) ^ 2 - 3613 / 500) ^ 2 * ((3 / 4) * (vdpZ0 p 0) ^ 2 + 2589 / 1000) +
          ((4921 / 1000000) * (vdpZ0 p 0) ^ 2 + 16292059 / 250000000) := by ring
    nlinarith [hc, sq_nonneg (vdpZ0 p 0), sq_nonneg ((vdpZ0 p 0) ^ 2 - 3613 / 500)]
  have hz1 : (vdpZ1 p 0) ^ 2 + (vdpZ1 p 1) ^ 2 ≤ 199 / 20 := by
    have hdot : vdpZ0 p 0 * vdpK0 p 0 + vdpZ0 p 1 * vdpK0 p 1 ≤ 9 + (9 - 1 : ℝ) ^ 2 / 8 := by
      simpa [vdpK0, vdpVf] using vdp_dot_vf_le hz0 hu (by norm_num)
    have hsq : (vdpZ1 p 0) ^ 2 + (vdpZ1 p 1) ^ 2 =
        ((vdpZ0 p 0) ^ 2 + (vdpZ0 p 1) ^ 2) +
          2 * (1 / 40) * (vdpZ0 p 0 * vdpK0 p 0 + vdpZ0 p 1 * vdpK0 p 1) +
          (1 / 40) ^ 2 * ((vdpK0 p 0) ^ 2 + (vdpK0 p 1) ^ 2) := by
      simp only [vdpZ1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    linarith [hsq, hdot, hk0, hz0]
  have hk1 : (vdpK1 p 0) ^ 2 + (vdpK1 p 1) ^ 2 ≤ 181 := by
    have hc : (vdpK1 p 0) ^ 2 + (vdpK1 p 1) ^ 2 ≤
        (199 / 20 - (vdpZ1 p 0) ^ 2) + 9 * (1 + (3 / 5 : ℝ)) * (vdpZ1 p 0) ^ 2 +
          ((1 + 1 / (3 / 5 : ℝ)) / 4) * (199 / 20 - (vdpZ1 p 0) ^ 2) *
            ((vdpZ1 p 0) ^ 2 - 1) ^ 2 := by
      simpa [vdpK1, vdpVf] using
        vdp_vf_norm_sq_le_cubic (R := 199 / 20) (lam := 3 / 5) (by norm_num) hz1 hu
    have htR : (vdpZ1 p 0) ^ 2 ≤ 199 / 20 := by linarith [sq_nonneg (vdpZ1 p 1)]
    have hid : (181 : ℝ) - ((199 / 20 - (vdpZ1 p 0) ^ 2) +
          9 * (1 + (3 / 5 : ℝ)) * (vdpZ1 p 0) ^ 2 +
          ((1 + 1 / (3 / 5 : ℝ)) / 4) * (199 / 20 - (vdpZ1 p 0) ^ 2) *
            ((vdpZ1 p 0) ^ 2 - 1) ^ 2) =
        ((vdpZ1 p 0) ^ 2 - 7933 / 1000) ^ 2 * ((2 / 3) * (vdpZ1 p 0) ^ 2 + 979 / 375) +
          ((411 / 500000) * (199 / 20 - (vdpZ1 p 0) ^ 2) + 28184121 / 250000000) := by ring
    nlinarith [hc, htR, sq_nonneg (vdpZ1 p 0), sq_nonneg ((vdpZ1 p 0) ^ 2 - 7933 / 1000)]
  have hdk01 : (vdpK1 p 0 - vdpK0 p 0) ^ 2 + (vdpK1 p 1 - vdpK0 p 1) ^ 2 ≤
      (8671 / 1000 : ℝ) ^ 2 * ((1 / 40) ^ 2 * 151) := by
    have hz0' : (vdpZ0 p 0) ^ 2 + (vdpZ0 p 1) ^ 2 ≤ 199 / 20 := by linarith
    have hsub := vdp_vf_sub_norm_sq_le (z₁ := vdpZ1 p) (z₀ := vdpZ0 p) (u := ![p 2])
      (R := 199 / 20) (J := 8671 / 1000) (by norm_num) hz0' hz1 fun z hz ↦ by
      have hr1 := vdp_row1_sq_bound_1 hz hu
      linarith [hr1, show (1 : ℝ) + (8613 / 1000 : ℝ) ^ 2 ≤ (8671 / 1000 : ℝ) ^ 2 by norm_num]
    have hdiff_z : (vdpZ1 p 0 - vdpZ0 p 0) ^ 2 + (vdpZ1 p 1 - vdpZ0 p 1) ^ 2 ≤
        (1 / 40) ^ 2 * 151 := by
      have hid : (vdpZ1 p 0 - vdpZ0 p 0) ^ 2 + (vdpZ1 p 1 - vdpZ0 p 1) ^ 2 =
          (1 / 40) ^ 2 * ((vdpK0 p 0) ^ 2 + (vdpK0 p 1) ^ 2) := by
        simp only [vdpZ1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hk0 (by positivity)
    exact hsub.trans (mul_le_mul_of_nonneg_left hdiff_z (by positivity))
  have hz2 : (vdpZ2 p 0) ^ 2 + (vdpZ2 p 1) ^ 2 ≤ 253 / 25 := by
    have hdot1 : vdpZ1 p 0 * vdpK1 p 0 + vdpZ1 p 1 * vdpK1 p 1 ≤
        199 / 20 + (199 / 20 - 1 : ℝ) ^ 2 / 8 := by
      simpa [vdpK1, vdpVf] using vdp_dot_vf_le hz1 hu (by norm_num)
    have hcross : -(vdpK0 p 0 * vdpK1 p 0 + vdpK0 p 1 * vdpK1 p 1) ≤
        ((vdpK1 p 0 - vdpK0 p 0) ^ 2 + (vdpK1 p 1 - vdpK0 p 1) ^ 2) / 2 := by
      nlinarith [sq_nonneg (vdpK0 p 0), sq_nonneg (vdpK0 p 1),
        sq_nonneg (vdpK1 p 0), sq_nonneg (vdpK1 p 1)]
    have hdot0 : vdpZ0 p 0 * vdpK1 p 0 + vdpZ0 p 1 * vdpK1 p 1 =
        (vdpZ1 p 0 * vdpK1 p 0 + vdpZ1 p 1 * vdpK1 p 1) -
          (1 / 40) * (vdpK0 p 0 * vdpK1 p 0 + vdpK0 p 1 * vdpK1 p 1) := by
      simp only [vdpZ1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsq : (vdpZ2 p 0) ^ 2 + (vdpZ2 p 1) ^ 2 =
        ((vdpZ0 p 0) ^ 2 + (vdpZ0 p 1) ^ 2) +
          2 * (1 / 40) * (vdpZ0 p 0 * vdpK1 p 0 + vdpZ0 p 1 * vdpK1 p 1) +
          (1 / 40) ^ 2 * ((vdpK1 p 0) ^ 2 + (vdpK1 p 1) ^ 2) := by
      simp only [vdpZ2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    linarith [hsq, hdot0, hdot1, hcross, hdk01, hk1, hz0]
  have hk2 : (vdpK2 p 0) ^ 2 + (vdpK2 p 1) ^ 2 ≤ 187 := by
    have hc : (vdpK2 p 0) ^ 2 + (vdpK2 p 1) ^ 2 ≤
        (253 / 25 - (vdpZ2 p 0) ^ 2) + 9 * (1 + (3 / 5 : ℝ)) * (vdpZ2 p 0) ^ 2 +
          ((1 + 1 / (3 / 5 : ℝ)) / 4) * (253 / 25 - (vdpZ2 p 0) ^ 2) *
            ((vdpZ2 p 0) ^ 2 - 1) ^ 2 := by
      simpa [vdpK2, vdpVf] using
        vdp_vf_norm_sq_le_cubic (R := 253 / 25) (lam := 3 / 5) (by norm_num) hz2 hu
    have htR : (vdpZ2 p 0) ^ 2 ≤ 253 / 25 := by linarith [sq_nonneg (vdpZ2 p 1)]
    have hid : (187 : ℝ) - ((253 / 25 - (vdpZ2 p 0) ^ 2) +
          9 * (1 + (3 / 5 : ℝ)) * (vdpZ2 p 0) ^ 2 +
          ((1 + 1 / (3 / 5 : ℝ)) / 4) * (253 / 25 - (vdpZ2 p 0) ^ 2) *
            ((vdpZ2 p 0) ^ 2 - 1) ^ 2) =
        ((vdpZ2 p 0) ^ 2 - 8033 / 1000) ^ 2 * ((2 / 3) * (vdpZ2 p 0) ^ 2 + 1973 / 750) +
          ((2449 / 500000) * (vdpZ2 p 0) ^ 2 + 284107403 / 750000000) := by ring
    nlinarith [hc, htR, sq_nonneg (vdpZ2 p 0), sq_nonneg ((vdpZ2 p 0) ^ 2 - 8033 / 1000)]
  have hdk12 : (vdpK2 p 0 - vdpK1 p 0) ^ 2 + (vdpK2 p 1 - vdpK1 p 1) ^ 2 ≤
      (8768 / 1000 : ℝ) ^ 2 * ((1 / 40) ^ 2 *
        ((8671 / 1000 : ℝ) ^ 2 * ((1 / 40) ^ 2 * 151))) := by
    have hz1' : (vdpZ1 p 0) ^ 2 + (vdpZ1 p 1) ^ 2 ≤ 253 / 25 := by linarith
    have hsub := vdp_vf_sub_norm_sq_le (z₁ := vdpZ2 p) (z₀ := vdpZ1 p) (u := ![p 2])
      (R := 253 / 25) (J := 8768 / 1000) (by norm_num) hz1' hz2 fun z hz ↦ by
      have hr2 := vdp_row1_sq_bound_2 hz hu
      linarith [hr2, show (1 : ℝ) + (871 / 100 : ℝ) ^ 2 ≤ (8768 / 1000 : ℝ) ^ 2 by norm_num]
    have hdiff_z : (vdpZ2 p 0 - vdpZ1 p 0) ^ 2 + (vdpZ2 p 1 - vdpZ1 p 1) ^ 2 =
        (1 / 40) ^ 2 * ((vdpK1 p 0 - vdpK0 p 0) ^ 2 + (vdpK1 p 1 - vdpK0 p 1) ^ 2) := by
      simp only [vdpZ2, vdpZ1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff_z] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdk01 (by positivity)) (by positivity))
  have hz3 : (vdpZ3 p 0) ^ 2 + (vdpZ3 p 1) ^ 2 ≤ 1153 / 100 := by
    have hdot2 : vdpZ2 p 0 * vdpK2 p 0 + vdpZ2 p 1 * vdpK2 p 1 ≤
        253 / 25 + (253 / 25 - 1 : ℝ) ^ 2 / 8 := by
      simpa [vdpK2, vdpVf] using vdp_dot_vf_le hz2 hu (by norm_num)
    have hcross : -(vdpK1 p 0 * vdpK2 p 0 + vdpK1 p 1 * vdpK2 p 1) ≤
        ((vdpK2 p 0 - vdpK1 p 0) ^ 2 + (vdpK2 p 1 - vdpK1 p 1) ^ 2) / 2 := by
      nlinarith [sq_nonneg (vdpK1 p 0), sq_nonneg (vdpK1 p 1),
        sq_nonneg (vdpK2 p 0), sq_nonneg (vdpK2 p 1)]
    have hdot0 : vdpZ0 p 0 * vdpK2 p 0 + vdpZ0 p 1 * vdpK2 p 1 =
        (vdpZ2 p 0 * vdpK2 p 0 + vdpZ2 p 1 * vdpK2 p 1) -
          (1 / 40) * (vdpK1 p 0 * vdpK2 p 0 + vdpK1 p 1 * vdpK2 p 1) := by
      simp only [vdpZ2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsq : (vdpZ3 p 0) ^ 2 + (vdpZ3 p 1) ^ 2 =
        ((vdpZ0 p 0) ^ 2 + (vdpZ0 p 1) ^ 2) +
          2 * (1 / 20) * (vdpZ0 p 0 * vdpK2 p 0 + vdpZ0 p 1 * vdpK2 p 1) +
          (1 / 20) ^ 2 * ((vdpK2 p 0) ^ 2 + (vdpK2 p 1) ^ 2) := by
      simp only [vdpZ3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    linarith [hsq, hdot0, hdot2, hcross, hdk12, hk2, hz0]
  exact ⟨hz0, hk0, hz1, hk1, hz2, hk2, hz3⟩

private noncomputable def mkE3 (x₀ x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm ![x₀, x₁, x₂]

private theorem mkE3_norm_sq (x₀ x₁ x₂ : ℝ) :
    ‖mkE3 x₀ x₁ x₂‖ ^ 2 = x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 := by
  rw [vdp_euclid_sq]; simp [mkE3]

private theorem vdp_dz2_err_norm {dp : EuclideanSpace ℝ (Fin 3)}
    {r₀ a₁ b₁ : ℝ} (hr0_abs : |r₀| ≤ (8072 / 1000 : ℝ) * ‖dp‖)
    (hdp1_abs : |dp 1| ≤ ‖dp‖)
    (ha1_abs : |a₁| ≤ 199 / 40 + 3) (hb1_abs : |b₁| ≤ (199 / 20 - 1) / 2) :
    ‖mkE3 ((1 / 1600) * r₀) ((1 / 1600) * (a₁ * dp 1 + b₁ * r₀)) 0‖ ≤
      (281 / 10000 : ℝ) * ‖dp‖ := by
  have hterm : |a₁ * dp 1 + b₁ * r₀| ≤
      ((199 / 40 + 3) + ((199 / 20 - 1) / 2) * (8072 / 1000)) * ‖dp‖ := by
    calc
      |a₁ * dp 1 + b₁ * r₀| ≤ |a₁| * |dp 1| + |b₁| * |r₀| := by
        simpa [abs_mul] using abs_add_le (a₁ * dp 1) (b₁ * r₀)
      _ ≤ (199 / 40 + 3) * ‖dp‖ + ((199 / 20 - 1) / 2) * ((8072 / 1000 : ℝ) * ‖dp‖) :=
        add_le_add (mul_le_mul ha1_abs hdp1_abs (abs_nonneg _) (by positivity))
          (mul_le_mul hb1_abs hr0_abs (abs_nonneg _) (by positivity))
      _ = ((199 / 40 + 3) + ((199 / 20 - 1) / 2) * (8072 / 1000)) * ‖dp‖ := by ring
  have hterm_sq : (a₁ * dp 1 + b₁ * r₀) ^ 2 ≤
      (((199 / 40 + 3) + ((199 / 20 - 1) / 2) * (8072 / 1000)) * ‖dp‖) ^ 2 := by
    rw [← sq_abs (a₁ * dp 1 + b₁ * r₀)]
    exact pow_le_pow_left₀ (abs_nonneg _) hterm 2
  have hr0_sq : r₀ ^ 2 ≤ ((8072 / 1000 : ℝ) * ‖dp‖) ^ 2 := by
    rw [← sq_abs r₀]; exact pow_le_pow_left₀ (abs_nonneg _) hr0_abs 2
  have hnum : (1 / 1600 : ℝ) ^ 2 * ((8072 / 1000 : ℝ) ^ 2 +
      ((199 / 40 + 3) + ((199 / 20 - 1) / 2) * (8072 / 1000)) ^ 2) ≤
      (281 / 10000 : ℝ) ^ 2 := by norm_num
  have hsq : ‖mkE3 ((1 / 1600) * r₀) ((1 / 1600) * (a₁ * dp 1 + b₁ * r₀)) 0‖ ^ 2 ≤
      ((281 / 10000 : ℝ) * ‖dp‖) ^ 2 := by
    rw [mkE3_norm_sq, zero_pow two_ne_zero, add_zero]
    have h1 : ((1 / 1600 : ℝ) * r₀) ^ 2 + ((1 / 1600 : ℝ) * (a₁ * dp 1 + b₁ * r₀)) ^ 2 ≤
        ((1 / 1600 : ℝ) ^ 2 * ((8072 / 1000 : ℝ) ^ 2 +
          ((199 / 40 + 3) + ((199 / 20 - 1) / 2) * (8072 / 1000)) ^ 2)) * ‖dp‖ ^ 2 := by
      simp only [mul_pow] at hr0_sq hterm_sq ⊢
      nlinarith only [hr0_sq, hterm_sq]
    exact h1.trans ((mul_le_mul_of_nonneg_right hnum (sq_nonneg _)).trans_eq (mul_pow _ _ 2).symm)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

private theorem vdp_dz2_bound {p : EuclideanSpace ℝ (Fin 3)} (hp : vdpInEuclidDom p)
    (hz0 : (vdpZ0 p 0) ^ 2 + (vdpZ0 p 1) ^ 2 ≤ 9)
    (hz1 : (vdpZ1 p 0) ^ 2 + (vdpZ1 p 1) ^ 2 ≤ 199 / 20)
    (dp : EuclideanSpace ℝ (Fin 3)) :
    (vdpDZ2 p dp 0) ^ 2 + (vdpDZ2 p dp 1) ^ 2 + (dp 2) ^ 2 ≤
      (11781 / 10000 : ℝ) ^ 2 * ‖dp‖ ^ 2 := by
  have hu : |(![p 2] : Fin 1 → ℝ) 0| ≤ 2 := by simpa using hp.2
  have hdp_sq : ‖dp‖ ^ 2 = (dp 0) ^ 2 + (dp 1) ^ 2 + (dp 2) ^ 2 := vdp_euclid_sq dp
  let r₀ : ℝ := (vdpZ0 p 0 * vdpZ0 p 1 + p 2 - 1) * dp 0 +
    ((vdpZ0 p 0 ^ 2 - 1) / 2) * dp 1 + vdpZ0 p 0 * dp 2
  let a₁ : ℝ := vdpZ1 p 0 * vdpZ1 p 1 + p 2 - 1
  let b₁ : ℝ := (vdpZ1 p 0 ^ 2 - 1) / 2
  let c₁ : ℝ := vdpZ1 p 0
  let main2 := mkE3 (dp 0 + (1 / 40) * dp 1)
    (dp 1 + (1 / 40) * (a₁ * dp 0 + b₁ * dp 1 + c₁ * dp 2)) (dp 2)
  let err2 := mkE3 ((1 / 1600) * r₀) ((1 / 1600) * (a₁ * dp 1 + b₁ * r₀)) 0
  have hsplit : mkE3 (vdpDZ2 p dp 0) (vdpDZ2 p dp 1) (dp 2) = main2 + err2 := by
    ext i
    fin_cases i
    · simp [mkE3, main2, err2, vdpDZ2, vdpDK1, vdpDZ1, vdpDK0, vdpDZ0, vdpVFDerivCLM,
        r₀, a₁, b₁, c₁]
      ring
    · simp [mkE3, main2, err2, vdpDZ2, vdpDK1, vdpDZ1, vdpDK0, vdpDZ0, vdpVFDerivCLM,
        r₀, a₁, b₁, c₁]
      ring
    · simp [mkE3, main2, err2]
  have hmain_norm : ‖main2‖ ≤ (23 / 20 : ℝ) * ‖dp‖ := by
    have hsq : ‖main2‖ ^ 2 ≤ ((23 / 20 : ℝ) * ‖dp‖) ^ 2 := by
      rw [mkE3_norm_sq, mul_pow, hdp_sq]
      exact vdp_step_op_norm_1 (u := ![p 2]) hz1 hu (dp 0) (dp 1) (dp 2)
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hr0_abs : |r₀| ≤ (8072 / 1000 : ℝ) * ‖dp‖ := by
    have hr1 := vdp_row1_sq_bound_0 (u := ![p 2]) hz0 hu
    have hcs : r₀ ^ 2 ≤ ((vdpZ0 p 0 * vdpZ0 p 1 + p 2 - 1) ^ 2 +
        ((vdpZ0 p 0 ^ 2 - 1) / 2) ^ 2 + (vdpZ0 p 0) ^ 2) * ‖dp‖ ^ 2 := by
      rw [hdp_sq]
      dsimp [r₀]
      nlinarith only [sq_nonneg ((vdpZ0 p 0 * vdpZ0 p 1 + p 2 - 1) * dp 1 -
          ((vdpZ0 p 0 ^ 2 - 1) / 2) * dp 0),
        sq_nonneg ((vdpZ0 p 0 * vdpZ0 p 1 + p 2 - 1) * dp 2 - vdpZ0 p 0 * dp 0),
        sq_nonneg (((vdpZ0 p 0 ^ 2 - 1) / 2) * dp 2 - vdpZ0 p 0 * dp 1)]
    have hsq : r₀ ^ 2 ≤ ((8072 / 1000 : ℝ) * ‖dp‖) ^ 2 := by
      rw [mul_pow]; exact hcs.trans (mul_le_mul_of_nonneg_right hr1 (by positivity))
    exact abs_le_of_sq_le_sq_nonneg hsq (by positivity)
  have hdp1_abs : |dp 1| ≤ ‖dp‖ := by
    have hsq : (dp 1) ^ 2 ≤ ‖dp‖ ^ 2 := by
      rw [hdp_sq]; linarith only [sq_nonneg (dp 0), sq_nonneg (dp 2)]
    exact abs_le_of_sq_le_sq_nonneg hsq (norm_nonneg _)
  have ha1_abs : |a₁| ≤ 199 / 40 + 3 := by
    have h1 : |vdpZ1 p 0 * vdpZ1 p 1| ≤ 199 / 40 := by
      have hsq2 : 2 * |vdpZ1 p 0| * |vdpZ1 p 1| ≤ (vdpZ1 p 0) ^ 2 + (vdpZ1 p 1) ^ 2 := by
        nlinarith only [sq_nonneg (|vdpZ1 p 0| - |vdpZ1 p 1|),
          sq_abs (vdpZ1 p 0), sq_abs (vdpZ1 p 1)]
      rw [abs_mul]; linarith only [hsq2, hz1]
    have hu1 : |p 2 - 1| ≤ 3 := by
      rcases abs_le.mp hp.2 with ⟨hl, hr⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp [a₁]; rw [add_sub_assoc]
    exact (abs_add_le (vdpZ1 p 0 * vdpZ1 p 1) (p 2 - 1)).trans (add_le_add h1 hu1)
  have hb1_abs : |b₁| ≤ (199 / 20 - 1) / 2 := by
    have h0 : 0 ≤ (vdpZ1 p 0) ^ 2 := sq_nonneg _
    have hR : (vdpZ1 p 0) ^ 2 ≤ 199 / 20 := by linarith only [hz1, sq_nonneg (vdpZ1 p 1)]
    dsimp [b₁]; rw [abs_le]; constructor <;> linarith only [h0, hR]
  have herr_norm := vdp_dz2_err_norm hr0_abs hdp1_abs ha1_abs hb1_abs
  have htri_norm : ‖mkE3 (vdpDZ2 p dp 0) (vdpDZ2 p dp 1) (dp 2)‖ ≤
      (11781 / 10000 : ℝ) * ‖dp‖ := by
    rw [hsplit]
    calc
      ‖main2 + err2‖ ≤ ‖main2‖ + ‖err2‖ := norm_add_le _ _
      _ ≤ (23 / 20 : ℝ) * ‖dp‖ + (281 / 10000 : ℝ) * ‖dp‖ := add_le_add hmain_norm herr_norm
      _ = (11781 / 10000 : ℝ) * ‖dp‖ := by ring
  rw [← mkE3_norm_sq]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri_norm 2
  rwa [mul_pow] at hsq

private theorem vdp_dz3_err_norm {dp : EuclideanSpace ℝ (Fin 3)}
    {r₁ a₂ b₂ dz1_1 : ℝ}
    (hr1_abs : |r₁| ≤ (8613 / 1000 : ℝ) * (1137 / 1000 : ℝ) * ‖dp‖)
    (hdz1_abs : |dz1_1| ≤ (1137 / 1000 : ℝ) * ‖dp‖)
    (ha2_abs : |a₂| ≤ 253 / 50 + 3) (hb2_abs : |b₂| ≤ (253 / 25 - 1) / 2) :
    ‖mkE3 ((1 / 800) * r₁) ((1 / 800) * (a₂ * dz1_1 + b₂ * r₁)) 0‖ ≤
      (684 / 10000 : ℝ) * ‖dp‖ := by
  have hterm : |a₂ * dz1_1 + b₂ * r₁| ≤
      ((253 / 50 + 3) * (1137 / 1000) +
        ((253 / 25 - 1) / 2) * ((8613 / 1000) * (1137 / 1000))) * ‖dp‖ := by
    calc
      |a₂ * dz1_1 + b₂ * r₁| ≤ |a₂| * |dz1_1| + |b₂| * |r₁| := by
        simpa [abs_mul] using abs_add_le (a₂ * dz1_1) (b₂ * r₁)
      _ ≤ (253 / 50 + 3) * ((1137 / 1000 : ℝ) * ‖dp‖) +
          ((253 / 25 - 1) / 2) * ((8613 / 1000 : ℝ) * (1137 / 1000 : ℝ) * ‖dp‖) :=
        add_le_add (mul_le_mul ha2_abs hdz1_abs (abs_nonneg _) (by positivity))
          (mul_le_mul hb2_abs hr1_abs (abs_nonneg _) (by positivity))
      _ = ((253 / 50 + 3) * (1137 / 1000) +
          ((253 / 25 - 1) / 2) * ((8613 / 1000) * (1137 / 1000))) * ‖dp‖ := by ring
  have hterm_sq : (a₂ * dz1_1 + b₂ * r₁) ^ 2 ≤
      (((253 / 50 + 3) * (1137 / 1000) +
        ((253 / 25 - 1) / 2) * ((8613 / 1000) * (1137 / 1000))) * ‖dp‖) ^ 2 := by
    rw [← sq_abs (a₂ * dz1_1 + b₂ * r₁)]
    exact pow_le_pow_left₀ (abs_nonneg _) hterm 2
  have hr1_sq : r₁ ^ 2 ≤ ((8613 / 1000 : ℝ) * (1137 / 1000 : ℝ) * ‖dp‖) ^ 2 := by
    rw [← sq_abs r₁]; exact pow_le_pow_left₀ (abs_nonneg _) hr1_abs 2
  have hnum : (1 / 800 : ℝ) ^ 2 * (((8613 / 1000 : ℝ) * (1137 / 1000 : ℝ)) ^ 2 +
      ((253 / 50 + 3) * (1137 / 1000) +
        ((253 / 25 - 1) / 2) * ((8613 / 1000) * (1137 / 1000))) ^ 2) ≤
      (684 / 10000 : ℝ) ^ 2 := by norm_num
  have hsq : ‖mkE3 ((1 / 800) * r₁) ((1 / 800) * (a₂ * dz1_1 + b₂ * r₁)) 0‖ ^ 2 ≤
      ((684 / 10000 : ℝ) * ‖dp‖) ^ 2 := by
    rw [mkE3_norm_sq, zero_pow two_ne_zero, add_zero]
    have h1 : ((1 / 800 : ℝ) * r₁) ^ 2 + ((1 / 800 : ℝ) * (a₂ * dz1_1 + b₂ * r₁)) ^ 2 ≤
        ((1 / 800 : ℝ) ^ 2 * (((8613 / 1000 : ℝ) * (1137 / 1000 : ℝ)) ^ 2 +
          ((253 / 50 + 3) * (1137 / 1000) +
            ((253 / 25 - 1) / 2) * ((8613 / 1000) * (1137 / 1000))) ^ 2)) * ‖dp‖ ^ 2 := by
      simp only [mul_pow] at hr1_sq hterm_sq ⊢
      nlinarith only [hr1_sq, hterm_sq]
    exact h1.trans ((mul_le_mul_of_nonneg_right hnum (sq_nonneg _)).trans_eq (mul_pow _ _ 2).symm)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

private theorem vdp_dz3_bound {p : EuclideanSpace ℝ (Fin 3)} (hp : vdpInEuclidDom p)
    (hz1 : (vdpZ1 p 0) ^ 2 + (vdpZ1 p 1) ^ 2 ≤ 199 / 20)
    (hz2 : (vdpZ2 p 0) ^ 2 + (vdpZ2 p 1) ^ 2 ≤ 253 / 25)
    (dp : EuclideanSpace ℝ (Fin 3))
    (h1 : (vdpDZ1 p dp 0) ^ 2 + (vdpDZ1 p dp 1) ^ 2 + (dp 2) ^ 2 ≤
      (1137 / 1000 : ℝ) ^ 2 * ‖dp‖ ^ 2) :
    (vdpDZ3 p dp 0) ^ 2 + (vdpDZ3 p dp 1) ^ 2 + (dp 2) ^ 2 ≤
      (13934 / 10000 : ℝ) ^ 2 * ‖dp‖ ^ 2 := by
  have hu : |(![p 2] : Fin 1 → ℝ) 0| ≤ 2 := by simpa using hp.2
  have hdp_sq : ‖dp‖ ^ 2 = (dp 0) ^ 2 + (dp 1) ^ 2 + (dp 2) ^ 2 := vdp_euclid_sq dp
  let r₁ : ℝ := (vdpZ1 p 0 * vdpZ1 p 1 + p 2 - 1) * vdpDZ1 p dp 0 +
    ((vdpZ1 p 0 ^ 2 - 1) / 2) * vdpDZ1 p dp 1 + vdpZ1 p 0 * dp 2
  let a₂ : ℝ := vdpZ2 p 0 * vdpZ2 p 1 + p 2 - 1
  let b₂ : ℝ := (vdpZ2 p 0 ^ 2 - 1) / 2
  let c₂ : ℝ := vdpZ2 p 0
  let main3 := mkE3 (dp 0 + (1 / 20) * dp 1)
    (dp 1 + (1 / 20) * (a₂ * dp 0 + b₂ * dp 1 + c₂ * dp 2)) (dp 2)
  let err3 := mkE3 ((1 / 800) * r₁) ((1 / 800) * (a₂ * vdpDZ1 p dp 1 + b₂ * r₁)) 0
  have hsplit : mkE3 (vdpDZ3 p dp 0) (vdpDZ3 p dp 1) (dp 2) = main3 + err3 := by
    have hdz0_0 : vdpDZ0 dp 0 = dp 0 := rfl
    have hdz0_1 : vdpDZ0 dp 1 = dp 1 := rfl
    ext i
    fin_cases i
    · simp [mkE3, main3, err3, vdpDZ3, vdpDK2, vdpDZ2, vdpDK1, vdpVFDerivCLM, r₁, a₂, b₂, c₂,
        hdz0_0, hdz0_1]
      ring
    · simp [mkE3, main3, err3, vdpDZ3, vdpDK2, vdpDZ2, vdpDK1, vdpVFDerivCLM, r₁, a₂, b₂, c₂,
        hdz0_0, hdz0_1]
      ring
    · simp [mkE3, main3, err3]
  have hmain_norm : ‖main3‖ ≤ (53 / 40 : ℝ) * ‖dp‖ := by
    have hsq : ‖main3‖ ^ 2 ≤ ((53 / 40 : ℝ) * ‖dp‖) ^ 2 := by
      rw [mkE3_norm_sq, mul_pow, hdp_sq]
      exact vdp_step_op_norm_2 (u := ![p 2]) hz2 hu (dp 0) (dp 1) (dp 2)
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hr1_abs : |r₁| ≤ (8613 / 1000 : ℝ) * (1137 / 1000 : ℝ) * ‖dp‖ := by
    have hrow1 : (vdpZ1 p 0 * vdpZ1 p 1 + p 2 - 1) ^ 2 +
        ((vdpZ1 p 0 ^ 2 - 1) / 2) ^ 2 + (vdpZ1 p 0) ^ 2 ≤ (8613 / 1000 : ℝ) ^ 2 := by
      simpa using vdp_row1_sq_bound_1 (u := ![p 2]) hz1 hu
    have hcs : r₁ ^ 2 ≤ ((vdpZ1 p 0 * vdpZ1 p 1 + p 2 - 1) ^ 2 +
        ((vdpZ1 p 0 ^ 2 - 1) / 2) ^ 2 + (vdpZ1 p 0) ^ 2) *
        ((vdpDZ1 p dp 0) ^ 2 + (vdpDZ1 p dp 1) ^ 2 + (dp 2) ^ 2) := by
      dsimp [r₁]
      nlinarith only [sq_nonneg ((vdpZ1 p 0 * vdpZ1 p 1 + p 2 - 1) * vdpDZ1 p dp 1 -
          ((vdpZ1 p 0 ^ 2 - 1) / 2) * vdpDZ1 p dp 0),
        sq_nonneg ((vdpZ1 p 0 * vdpZ1 p 1 + p 2 - 1) * dp 2 - vdpZ1 p 0 * vdpDZ1 p dp 0),
        sq_nonneg (((vdpZ1 p 0 ^ 2 - 1) / 2) * dp 2 - vdpZ1 p 0 * vdpDZ1 p dp 1)]
    have hsq : r₁ ^ 2 ≤ ((8613 / 1000 : ℝ) * (1137 / 1000 : ℝ) * ‖dp‖) ^ 2 := by
      have hmul := mul_le_mul hrow1 h1 (by positivity) (by positivity)
      rw [mul_pow, mul_pow, mul_assoc]
      exact hcs.trans hmul
    exact abs_le_of_sq_le_sq_nonneg hsq (by positivity)
  have hdz1_abs : |vdpDZ1 p dp 1| ≤ (1137 / 1000 : ℝ) * ‖dp‖ := by
    have hsq : (vdpDZ1 p dp 1) ^ 2 ≤ ((1137 / 1000 : ℝ) * ‖dp‖) ^ 2 := by
      rw [mul_pow]
      nlinarith only [h1, sq_nonneg (vdpDZ1 p dp 0), sq_nonneg (dp 2)]
    exact abs_le_of_sq_le_sq_nonneg hsq (by positivity)
  have ha2_abs : |a₂| ≤ 253 / 50 + 3 := by
    have h2' : |vdpZ2 p 0 * vdpZ2 p 1| ≤ 253 / 50 := by
      have hsq2 : 2 * |vdpZ2 p 0| * |vdpZ2 p 1| ≤ (vdpZ2 p 0) ^ 2 + (vdpZ2 p 1) ^ 2 := by
        nlinarith only [sq_nonneg (|vdpZ2 p 0| - |vdpZ2 p 1|),
          sq_abs (vdpZ2 p 0), sq_abs (vdpZ2 p 1)]
      rw [abs_mul]; linarith only [hsq2, hz2]
    have hu1 : |p 2 - 1| ≤ 3 := by
      rcases abs_le.mp hp.2 with ⟨hl, hr⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp [a₂]; rw [add_sub_assoc]
    exact (abs_add_le (vdpZ2 p 0 * vdpZ2 p 1) (p 2 - 1)).trans (add_le_add h2' hu1)
  have hb2_abs : |b₂| ≤ (253 / 25 - 1) / 2 := by
    have h0 : 0 ≤ (vdpZ2 p 0) ^ 2 := sq_nonneg _
    have hR : (vdpZ2 p 0) ^ 2 ≤ 253 / 25 := by linarith only [hz2, sq_nonneg (vdpZ2 p 1)]
    dsimp [b₂]; rw [abs_le]; constructor <;> linarith only [h0, hR]
  have herr_norm := vdp_dz3_err_norm hr1_abs hdz1_abs ha2_abs hb2_abs
  have htri_norm : ‖mkE3 (vdpDZ3 p dp 0) (vdpDZ3 p dp 1) (dp 2)‖ ≤
      (13934 / 10000 : ℝ) * ‖dp‖ := by
    rw [hsplit]
    calc
      ‖main3 + err3‖ ≤ ‖main3‖ + ‖err3‖ := norm_add_le _ _
      _ ≤ (53 / 40 : ℝ) * ‖dp‖ + (684 / 10000 : ℝ) * ‖dp‖ := add_le_add hmain_norm herr_norm
      _ = (13934 / 10000 : ℝ) * ‖dp‖ := by ring
  rw [← mkE3_norm_sq]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri_norm 2
  rwa [mul_pow] at hsq

private theorem vdp_dz_bounds {p : EuclideanSpace ℝ (Fin 3)} (hp : vdpInEuclidDom p)
    (dp : EuclideanSpace ℝ (Fin 3)) :
    ((vdpDZ0 dp 0) ^ 2 + (vdpDZ0 dp 1) ^ 2 + (dp 2) ^ 2 ≤ (1 : ℝ) ^ 2 * ‖dp‖ ^ 2) ∧
    ((vdpDZ1 p dp 0) ^ 2 + (vdpDZ1 p dp 1) ^ 2 + (dp 2) ^ 2 ≤
      (1137 / 1000 : ℝ) ^ 2 * ‖dp‖ ^ 2) ∧
    ((vdpDZ2 p dp 0) ^ 2 + (vdpDZ2 p dp 1) ^ 2 + (dp 2) ^ 2 ≤
      (11781 / 10000 : ℝ) ^ 2 * ‖dp‖ ^ 2) ∧
    ((vdpDZ3 p dp 0) ^ 2 + (vdpDZ3 p dp 1) ^ 2 + (dp 2) ^ 2 ≤
      (13934 / 10000 : ℝ) ^ 2 * ‖dp‖ ^ 2) := by
  obtain ⟨hz0, _, hz1, _, hz2, _, _⟩ := vdp_stage_radii hp
  have hu : |(![p 2] : Fin 1 → ℝ) 0| ≤ 2 := by simpa using hp.2
  have hdp_sq : ‖dp‖ ^ 2 = (dp 0) ^ 2 + (dp 1) ^ 2 + (dp 2) ^ 2 := vdp_euclid_sq dp
  have h0 : (vdpDZ0 dp 0) ^ 2 + (vdpDZ0 dp 1) ^ 2 + (dp 2) ^ 2 ≤ (1 : ℝ) ^ 2 * ‖dp‖ ^ 2 := by
    rw [hdp_sq]; simp [vdpDZ0]
  have h1 : (vdpDZ1 p dp 0) ^ 2 + (vdpDZ1 p dp 1) ^ 2 + (dp 2) ^ 2 ≤
      (1137 / 1000 : ℝ) ^ 2 * ‖dp‖ ^ 2 := by
    rw [hdp_sq]
    simpa [vdpDZ1, vdpDK0, vdpDZ0, vdpVFDerivCLM] using
      vdp_step_op_norm_0 (u := ![p 2]) hz0 hu (dp 0) (dp 1) (dp 2)
  exact ⟨h0, h1, vdp_dz2_bound hp hz0 hz1 dp, vdp_dz3_bound hp hz1 hz2 dp h1⟩

private theorem vdp_extZ_lip {Z : EuclideanSpace ℝ (Fin 3) → (Fin 2 → ℝ)}
    {DZ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ)}
    (hZ : ∀ p, HasFDerivAt Z (DZ p) p)
    {C : ℝ} (hC : 0 ≤ C)
    (hDZ : ∀ p, vdpInEuclidDom p → ∀ dp,
      (DZ p dp 0) ^ 2 + (DZ p dp 1) ^ 2 + (dp 2) ^ 2 ≤ C ^ 2 * ‖dp‖ ^ 2)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : vdpInEuclidDom p) (hq : vdpInEuclidDom q) :
    Real.sqrt ((Z p 0 - Z q 0) ^ 2 + (Z p 1 - Z q 1) ^ 2 + (p 2 - q 2) ^ 2) ≤
      C * ‖p - q‖ := by
  let extZ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm ![Z x 0, Z x 1, x 2]
  let extDZ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x ↦
    let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![(ContinuousLinearMap.proj (R := ℝ) 0).comp (DZ x),
          (ContinuousLinearMap.proj (R := ℝ) 1).comp (DZ x), π 2])
  have h_deriv : ∀ x ∈ {y : EuclideanSpace ℝ (Fin 3) | vdpInEuclidDom y},
      HasFDerivWithinAt extZ (extDZ x) {y : EuclideanSpace ℝ (Fin 3) | vdpInEuclidDom y} x := by
    intro x _
    let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ)
    have h0 : HasFDerivAt (fun y ↦ Z y 0)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).comp (DZ x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt.comp
        x (hZ x)
    have h1 : HasFDerivAt (fun y ↦ Z y 1)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).comp (DZ x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).hasFDerivAt.comp
        x (hZ x)
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) (π 2) x := (π 2).hasFDerivAt
    have hpi : HasFDerivAt (fun y ↦ ![Z y 0, Z y 1, y 2])
        (ContinuousLinearMap.pi
          ![(ContinuousLinearMap.proj (R := ℝ) 0).comp (DZ x),
            (ContinuousLinearMap.proj (R := ℝ) 1).comp (DZ x), π 2]) x :=
      hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
    exact ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp x hpi).hasFDerivWithinAt
  have h_bound : ∀ x ∈ {y : EuclideanSpace ℝ (Fin 3) | vdpInEuclidDom y}, ‖extDZ x‖ ≤ C := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun dp ↦ ?_
    have hsq : ‖extDZ x dp‖ ^ 2 ≤ (C * ‖dp‖) ^ 2 := by
      rw [vdp_euclid_sq, mul_pow]
      simpa [extDZ] using hDZ x hx dp
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (mul_nonneg hC (norm_nonneg _)))
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le h_deriv h_bound
    convex_vdpInEuclidDom hq hp
  have heq : ‖extZ p - extZ q‖ =
      Real.sqrt ((Z p 0 - Z q 0) ^ 2 + (Z p 1 - Z q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (extZ p - extZ q)), vdp_euclid_sq]
    rfl
  exact heq ▸ hmv

private theorem vdp_dk_stage_lip
    {Z : EuclideanSpace ℝ (Fin 3) → (Fin 2 → ℝ)}
    {DZ DK : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ)}
    (hZ : ∀ p, HasFDerivAt Z (DZ p) p)
    (hDK_eq : ∀ p dp, DK p dp = vdpVFDerivCLM (Z p) (p 2) (DZ p) dp)
    {R H C Lz0 Lz1 Lk1 : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hR : 2 ≤ R)
    (hH_sq : (4 * R + 4) / 3 ≤ H ^ 2)
    (hZ_disk : ∀ p, vdpInEuclidDom p → (Z p 0) ^ 2 + (Z p 1) ^ 2 ≤ R)
    (hDZ_norm : ∀ p, vdpInEuclidDom p → ∀ dp,
      (DZ p dp 0) ^ 2 + (DZ p dp 1) ^ 2 + (dp 2) ^ 2 ≤ C ^ 2 * ‖dp‖ ^ 2)
    (hDZ_lip : ∀ p, vdpInEuclidDom p → ∀ q, vdpInEuclidDom q → ∀ dp,
      |DZ p dp 0 - DZ q dp 0| ≤ Lz0 * ‖p - q‖ * ‖dp‖ ∧
      |DZ p dp 1 - DZ q dp 1| ≤ Lz1 * ‖p - q‖ * ‖dp‖)
    (hLk1 : H * C ^ 2 + (R / 2 + 3) * Lz0 + ((R - 1) / 2) * Lz1 ≤ Lk1)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : vdpInEuclidDom p) (hq : vdpInEuclidDom q)
    (dp : EuclideanSpace ℝ (Fin 3)) :
    |DK p dp 0 - DK q dp 0| ≤ Lz1 * ‖p - q‖ * ‖dp‖ ∧
    |DK p dp 1 - DK q dp 1| ≤ Lk1 * ‖p - q‖ * ‖dp‖ := by
  have hc0 : |DK p dp 0 - DK q dp 0| ≤ Lz1 * ‖p - q‖ * ‖dp‖ := by
    rw [hDK_eq p dp, hDK_eq q dp]
    simpa [vdpVFDerivCLM] using (hDZ_lip p hp q hq dp).2
  have hc1 : |DK p dp 1 - DK q dp 1| ≤ Lk1 * ‖p - q‖ * ‖dp‖ := by
    have hsplit : DK p dp 1 - DK q dp 1 =
        (((Z p 0 * Z p 1 + p 2 - 1) - (Z q 0 * Z q 1 + q 2 - 1)) * DZ p dp 0 +
          (((Z p 0 ^ 2 - 1) / 2) - ((Z q 0 ^ 2 - 1) / 2)) * DZ p dp 1 +
          (Z p 0 - Z q 0) * dp 2) +
        ((Z q 0 * Z q 1 + q 2 - 1) * (DZ p dp 0 - DZ q dp 0) +
          ((Z q 0 ^ 2 - 1) / 2) * (DZ p dp 1 - DZ q dp 1)) := by
      rw [hDK_eq p dp, hDK_eq q dp]
      simp only [vdpVFDerivCLM, ContinuousLinearMap.pi_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    rw [hsplit]
    have hm_bound := vdp_vf1_df_midpoint_bound (z₁ := Z p) (z₂ := Z q) (u₁ := ![p 2])
      (u₂ := ![q 2]) hH (hZ_disk p hp) (hZ_disk q hq) hH_sq (DZ p dp 0) (DZ p dp 1) (dp 2)
    simp only [Matrix.cons_val_zero] at hm_bound
    have hz_diff := vdp_extZ_lip hZ hC hDZ_norm hp hq
    have hdz_p : Real.sqrt ((DZ p dp 0) ^ 2 + (DZ p dp 1) ^ 2 + (dp 2) ^ 2) ≤ C * ‖dp‖ :=
      (Real.sqrt_le_sqrt (hDZ_norm p hp dp)).trans_eq
        (by rw [← mul_pow]; exact Real.sqrt_sq (mul_nonneg hC (norm_nonneg _)))
    have h1 :
        |((Z p 0 * Z p 1 + p 2 - 1) - (Z q 0 * Z q 1 + q 2 - 1)) * DZ p dp 0 +
          (((Z p 0 ^ 2 - 1) / 2) - ((Z q 0 ^ 2 - 1) / 2)) * DZ p dp 1 +
          (Z p 0 - Z q 0) * dp 2| ≤ H * C ^ 2 * ‖p - q‖ * ‖dp‖ := by
      have hm' : H * Real.sqrt ((Z p 0 - Z q 0) ^ 2 + (Z p 1 - Z q 1) ^ 2 + (p 2 - q 2) ^ 2) *
          Real.sqrt ((DZ p dp 0) ^ 2 + (DZ p dp 1) ^ 2 + (dp 2) ^ 2) ≤
          H * (C * ‖p - q‖) * (C * ‖dp‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz_diff hH) hdz_p
          (Real.sqrt_nonneg _) (mul_nonneg hH (mul_nonneg hC (norm_nonneg _)))
      linarith only [hm_bound, hm']
    have ha_q : |Z q 0 * Z q 1 + q 2 - 1| ≤ R / 2 + 3 := by
      have hprod : |Z q 0 * Z q 1| ≤ R / 2 := by
        have hsq2 : 2 * |Z q 0| * |Z q 1| ≤ (Z q 0) ^ 2 + (Z q 1) ^ 2 := by
          nlinarith only [sq_nonneg (|Z q 0| - |Z q 1|), sq_abs (Z q 0), sq_abs (Z q 1)]
        rw [abs_mul]; linarith only [hsq2, hZ_disk q hq]
      have hu1 : |q 2 - 1| ≤ 3 := by
        rcases abs_le.mp hq.2 with ⟨hl, hr⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [add_sub_assoc]
      exact (abs_add_le (Z q 0 * Z q 1) (q 2 - 1)).trans (add_le_add hprod hu1)
    have hb_q : |(Z q 0 ^ 2 - 1) / 2| ≤ (R - 1) / 2 := by
      have h0 : 0 ≤ (Z q 0) ^ 2 := sq_nonneg _
      have hR' : (Z q 0) ^ 2 ≤ R := by linarith only [hZ_disk q hq, sq_nonneg (Z q 1)]
      rw [abs_le]; constructor <;> linarith only [h0, hR', hR]
    have h2 :
        |(Z q 0 * Z q 1 + q 2 - 1) * (DZ p dp 0 - DZ q dp 0) +
          ((Z q 0 ^ 2 - 1) / 2) * (DZ p dp 1 - DZ q dp 1)| ≤
          ((R / 2 + 3) * Lz0 + ((R - 1) / 2) * Lz1) * ‖p - q‖ * ‖dp‖ := by
      have hd := hDZ_lip p hp q hq dp
      calc
        |(Z q 0 * Z q 1 + q 2 - 1) * (DZ p dp 0 - DZ q dp 0) +
            ((Z q 0 ^ 2 - 1) / 2) * (DZ p dp 1 - DZ q dp 1)|
          ≤ |Z q 0 * Z q 1 + q 2 - 1| * |DZ p dp 0 - DZ q dp 0| +
              |(Z q 0 ^ 2 - 1) / 2| * |DZ p dp 1 - DZ q dp 1| := by
            have htri := abs_add_le
              ((Z q 0 * Z q 1 + q 2 - 1) * (DZ p dp 0 - DZ q dp 0))
              (((Z q 0 ^ 2 - 1) / 2) * (DZ p dp 1 - DZ q dp 1))
            rwa [abs_mul, abs_mul] at htri
        _ ≤ (R / 2 + 3) * (Lz0 * ‖p - q‖ * ‖dp‖) +
              ((R - 1) / 2) * (Lz1 * ‖p - q‖ * ‖dp‖) :=
            add_le_add (mul_le_mul ha_q hd.1 (abs_nonneg _) (by positivity))
              (mul_le_mul hb_q hd.2 (abs_nonneg _) (by linarith only [hR]))
        _ = ((R / 2 + 3) * Lz0 + ((R - 1) / 2) * Lz1) * ‖p - q‖ * ‖dp‖ := by ring
    calc
      |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ (H * C ^ 2 + ((R / 2 + 3) * Lz0 + ((R - 1) / 2) * Lz1)) * ‖p - q‖ * ‖dp‖ := by
        linarith only [h1, h2]
      _ ≤ Lk1 * ‖p - q‖ * ‖dp‖ := by
        have hnn : 0 ≤ ‖p - q‖ * ‖dp‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hLk1]) hnn
  exact ⟨hc0, hc1⟩

/-- Certified Euclidean Lipschitz constant $M = 3/10$ for `vdpDiscreteDF` on `vdpInEuclidDom`. -/
theorem vdpDiscreteDF_lipschitz_threeTenths
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : vdpInEuclidDom p) (hq : vdpInEuclidDom q) :
    ‖vdpDiscreteDF p - vdpDiscreteDF q‖ ≤ 3 / 10 * ‖p - q‖ := by
  have hZ0 : ∀ x, HasFDerivAt vdpZ0 vdpDZ0 x := vdpZ0_hasFDerivAt
  have hK0 : ∀ x, HasFDerivAt vdpK0 (vdpDK0 x) x := fun x ↦ vdp_hasFDerivAt_vf (hZ0 x)
  have hZ1 : ∀ x, HasFDerivAt vdpZ1 (vdpDZ1 x) x := fun x ↦
    (hZ0 x).add ((hK0 x).const_smul (1 / 40))
  have hK1 : ∀ x, HasFDerivAt vdpK1 (vdpDK1 x) x := fun x ↦ vdp_hasFDerivAt_vf (hZ1 x)
  have hZ2 : ∀ x, HasFDerivAt vdpZ2 (vdpDZ2 x) x := fun x ↦
    (hZ0 x).add ((hK1 x).const_smul (1 / 40))
  have hK2 : ∀ x, HasFDerivAt vdpK2 (vdpDK2 x) x := fun x ↦ vdp_hasFDerivAt_vf (hZ2 x)
  have hZ3 : ∀ x, HasFDerivAt vdpZ3 (vdpDZ3 x) x := fun x ↦
    (hZ0 x).add ((hK2 x).const_smul (1 / 20))
  have hdk0 : ∀ a, vdpInEuclidDom a → ∀ b, vdpInEuclidDom b → ∀ dp,
      |vdpDK0 a dp 0 - vdpDK0 b dp 0| ≤ (0 : ℝ) * ‖a - b‖ * ‖dp‖ ∧
      |vdpDK0 a dp 1 - vdpDK0 b dp 1| ≤ (913 / 250 : ℝ) * ‖a - b‖ * ‖dp‖ :=
    fun a ha b hb dp ↦
      vdp_dk_stage_lip (Z := vdpZ0) (DZ := fun _ ↦ vdpDZ0) (DK := vdpDK0)
        hZ0 (fun _ _ ↦ rfl) (R := 9) (H := 913 / 250) (C := 1) (Lz0 := 0) (Lz1 := 0)
        (Lk1 := 913 / 250) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun x hx ↦ (vdp_stage_radii hx).1)
        (fun x hx d ↦ (vdp_dz_bounds hx d).1)
        (fun _ _ _ _ _ ↦ ⟨by simp, by simp⟩) (by norm_num) ha hb dp
  have hdz1_lip : ∀ a, vdpInEuclidDom a → ∀ b, vdpInEuclidDom b → ∀ dp,
      |vdpDZ1 a dp 0 - vdpDZ1 b dp 0| ≤ (0 : ℝ) * ‖a - b‖ * ‖dp‖ ∧
      |vdpDZ1 a dp 1 - vdpDZ1 b dp 1| ≤ (913 / 10000 : ℝ) * ‖a - b‖ * ‖dp‖ := by
    intro a ha b hb dp
    have hk := hdk0 a ha b hb dp
    have h0 : vdpDZ1 a dp 0 - vdpDZ1 b dp 0 = (1 / 40) * (vdpDK0 a dp 0 - vdpDK0 b dp 0) := by
      simp [vdpDZ1]; ring
    have h1 : vdpDZ1 a dp 1 - vdpDZ1 b dp 1 = (1 / 40) * (vdpDK0 a dp 1 - vdpDK0 b dp 1) := by
      simp [vdpDZ1]; ring
    rw [h0, h1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40)]
    exact ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have hdk1 : ∀ a, vdpInEuclidDom a → ∀ b, vdpInEuclidDom b → ∀ dp,
      |vdpDK1 a dp 0 - vdpDK1 b dp 0| ≤ (913 / 10000 : ℝ) * ‖a - b‖ * ‖dp‖ ∧
      |vdpDK1 a dp 1 - vdpDK1 b dp 1| ≤ (107 / 20 : ℝ) * ‖a - b‖ * ‖dp‖ :=
    fun a ha b hb dp ↦
      vdp_dk_stage_lip (Z := vdpZ1) (DZ := vdpDZ1) (DK := vdpDK1)
        hZ1 (fun _ _ ↦ rfl) (R := 199 / 20) (H := 3821 / 1000) (C := 1137 / 1000)
        (Lz0 := 0) (Lz1 := 913 / 10000) (Lk1 := 107 / 20)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun x hx ↦ (vdp_stage_radii hx).2.2.1)
        (fun x hx d ↦ (vdp_dz_bounds hx d).2.1)
        hdz1_lip (by norm_num) ha hb dp
  have hdz2_lip : ∀ a, vdpInEuclidDom a → ∀ b, vdpInEuclidDom b → ∀ dp,
      |vdpDZ2 a dp 0 - vdpDZ2 b dp 0| ≤ (913 / 400000 : ℝ) * ‖a - b‖ * ‖dp‖ ∧
      |vdpDZ2 a dp 1 - vdpDZ2 b dp 1| ≤ (107 / 800 : ℝ) * ‖a - b‖ * ‖dp‖ := by
    intro a ha b hb dp
    have hk := hdk1 a ha b hb dp
    have h0 : vdpDZ2 a dp 0 - vdpDZ2 b dp 0 = (1 / 40) * (vdpDK1 a dp 0 - vdpDK1 b dp 0) := by
      simp [vdpDZ2]; ring
    have h1 : vdpDZ2 a dp 1 - vdpDZ2 b dp 1 = (1 / 40) * (vdpDK1 a dp 1 - vdpDK1 b dp 1) := by
      simp [vdpDZ2]; ring
    rw [h0, h1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40)]
    exact ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have hdk2 : ∀ a, vdpInEuclidDom a → ∀ b, vdpInEuclidDom b → ∀ dp,
      |vdpDK2 a dp 0 - vdpDK2 b dp 0| ≤ (107 / 800 : ℝ) * ‖a - b‖ * ‖dp‖ ∧
      |vdpDK2 a dp 1 - vdpDK2 b dp 1| ≤ (299 / 50 : ℝ) * ‖a - b‖ * ‖dp‖ :=
    fun a ha b hb dp ↦
      vdp_dk_stage_lip (Z := vdpZ2) (DZ := vdpDZ2) (DK := vdpDK2)
        hZ2 (fun _ _ ↦ rfl) (R := 253 / 25) (H := 3851 / 1000) (C := 11781 / 10000)
        (Lz0 := 913 / 400000) (Lz1 := 107 / 800) (Lk1 := 299 / 50)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun x hx ↦ (vdp_stage_radii hx).2.2.2.2.1)
        (fun x hx d ↦ (vdp_dz_bounds hx d).2.2.1)
        hdz2_lip (by norm_num) ha hb dp
  have hdz3_lip : ∀ a, vdpInEuclidDom a → ∀ b, vdpInEuclidDom b → ∀ dp,
      |vdpDZ3 a dp 0 - vdpDZ3 b dp 0| ≤ (107 / 16000 : ℝ) * ‖a - b‖ * ‖dp‖ ∧
      |vdpDZ3 a dp 1 - vdpDZ3 b dp 1| ≤ (299 / 1000 : ℝ) * ‖a - b‖ * ‖dp‖ := by
    intro a ha b hb dp
    have hk := hdk2 a ha b hb dp
    have h0 : vdpDZ3 a dp 0 - vdpDZ3 b dp 0 = (1 / 20) * (vdpDK2 a dp 0 - vdpDK2 b dp 0) := by
      simp [vdpDZ3]; ring
    have h1 : vdpDZ3 a dp 1 - vdpDZ3 b dp 1 = (1 / 20) * (vdpDK2 a dp 1 - vdpDK2 b dp 1) := by
      simp [vdpDZ3]; ring
    rw [h0, h1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    exact ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have hdk3 : ∀ a, vdpInEuclidDom a → ∀ b, vdpInEuclidDom b → ∀ dp,
      |vdpDK3 a dp 0 - vdpDK3 b dp 0| ≤ (299 / 1000 : ℝ) * ‖a - b‖ * ‖dp‖ ∧
      |vdpDK3 a dp 1 - vdpDK3 b dp 1| ≤ (48 / 5 : ℝ) * ‖a - b‖ * ‖dp‖ :=
    fun a ha b hb dp ↦
      vdp_dk_stage_lip (Z := vdpZ3) (DZ := vdpDZ3) (DK := vdpDK3)
        hZ3 (fun _ _ ↦ rfl) (R := 1153 / 100) (H := 511 / 125) (C := 13934 / 10000)
        (Lz0 := 107 / 16000) (Lz1 := 299 / 1000) (Lk1 := 48 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun x hx ↦ (vdp_stage_radii hx).2.2.2.2.2.2)
        (fun x hx d ↦ (vdp_dz_bounds hx d).2.2.2)
        hdz3_lip (by norm_num) ha hb dp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dp ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  have h0 := hdk0 p hp q hq dp
  have h1 := hdk1 p hp q hq dp
  have h2 := hdk2 p hp q hq dp
  have h3 := hdk3 p hp q hq dp
  intro i
  fin_cases i
  · change ‖(vdpDiscreteDF p - vdpDiscreteDF q) dp 0‖ ≤ 3 / 10 * ‖p - q‖ * ‖dp‖
    have hdiff : (vdpDiscreteDF p - vdpDiscreteDF q) dp 0 =
        (1 / 120) * ((vdpDK0 p dp 0 - vdpDK0 q dp 0) +
          2 * (vdpDK1 p dp 0 - vdpDK1 q dp 0) +
          2 * (vdpDK2 p dp 0 - vdpDK2 q dp 0) +
          (vdpDK3 p dp 0 - vdpDK3 q dp 0)) := by
      simp [vdpDiscreteDF]; ring
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 120)]
    have hsum : |(vdpDK0 p dp 0 - vdpDK0 q dp 0) + 2 * (vdpDK1 p dp 0 - vdpDK1 q dp 0) +
        2 * (vdpDK2 p dp 0 - vdpDK2 q dp 0) + (vdpDK3 p dp 0 - vdpDK3 q dp 0)| ≤
        |vdpDK0 p dp 0 - vdpDK0 q dp 0| + 2 * |vdpDK1 p dp 0 - vdpDK1 q dp 0| +
          2 * |vdpDK2 p dp 0 - vdpDK2 q dp 0| + |vdpDK3 p dp 0 - vdpDK3 q dp 0| := by
      have t1 := abs_add_le ((vdpDK0 p dp 0 - vdpDK0 q dp 0) + 2 * (vdpDK1 p dp 0 - vdpDK1 q dp 0) +
        2 * (vdpDK2 p dp 0 - vdpDK2 q dp 0)) (vdpDK3 p dp 0 - vdpDK3 q dp 0)
      have t2 := abs_add_le ((vdpDK0 p dp 0 - vdpDK0 q dp 0) + 2 * (vdpDK1 p dp 0 - vdpDK1 q dp 0))
        (2 * (vdpDK2 p dp 0 - vdpDK2 q dp 0))
      have t3 := abs_add_le (vdpDK0 p dp 0 - vdpDK0 q dp 0) (2 * (vdpDK1 p dp 0 - vdpDK1 q dp 0))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t2 t3
      linarith only [t1, t2, t3]
    have hnn : 0 ≤ ‖p - q‖ * ‖dp‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith only [h0.1, h1.1, h2.1, h3.1, hsum, hnn]
  · change ‖(vdpDiscreteDF p - vdpDiscreteDF q) dp 1‖ ≤ 3 / 10 * ‖p - q‖ * ‖dp‖
    have hdiff : (vdpDiscreteDF p - vdpDiscreteDF q) dp 1 =
        (1 / 120) * ((vdpDK0 p dp 1 - vdpDK0 q dp 1) +
          2 * (vdpDK1 p dp 1 - vdpDK1 q dp 1) +
          2 * (vdpDK2 p dp 1 - vdpDK2 q dp 1) +
          (vdpDK3 p dp 1 - vdpDK3 q dp 1)) := by
      simp [vdpDiscreteDF]; ring
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 120)]
    have hsum : |(vdpDK0 p dp 1 - vdpDK0 q dp 1) + 2 * (vdpDK1 p dp 1 - vdpDK1 q dp 1) +
        2 * (vdpDK2 p dp 1 - vdpDK2 q dp 1) + (vdpDK3 p dp 1 - vdpDK3 q dp 1)| ≤
        |vdpDK0 p dp 1 - vdpDK0 q dp 1| + 2 * |vdpDK1 p dp 1 - vdpDK1 q dp 1| +
          2 * |vdpDK2 p dp 1 - vdpDK2 q dp 1| + |vdpDK3 p dp 1 - vdpDK3 q dp 1| := by
      have t1 := abs_add_le ((vdpDK0 p dp 1 - vdpDK0 q dp 1) + 2 * (vdpDK1 p dp 1 - vdpDK1 q dp 1) +
        2 * (vdpDK2 p dp 1 - vdpDK2 q dp 1)) (vdpDK3 p dp 1 - vdpDK3 q dp 1)
      have t2 := abs_add_le ((vdpDK0 p dp 1 - vdpDK0 q dp 1) + 2 * (vdpDK1 p dp 1 - vdpDK1 q dp 1))
        (2 * (vdpDK2 p dp 1 - vdpDK2 q dp 1))
      have t3 := abs_add_le (vdpDK0 p dp 1 - vdpDK0 q dp 1) (2 * (vdpDK1 p dp 1 - vdpDK1 q dp 1))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t2 t3
      linarith only [t1, t2, t3]
    have hnn : 0 ≤ ‖p - q‖ * ‖dp‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith only [h0.2, h1.2, h2.2, h3.2, hsum, hnn]

end Papers.arxiv_2512_11256
