module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Anton Åkerman, Pontus Giselsson,
   "Extending Douglas-Rachford Splitting for Convex Optimization", arXiv:2511.19637 (v2),
   https://arxiv.org/abs/2511.19637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2511_19637.Foundations
public import Papers.arxiv_2511_19637.LyapunovConvergence

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Doubly Relaxed Chambolle–Pock (Section 6.2 of `arXiv:2511.19637v2`)

Formalization under standard Lean axioms of Section 6.2
of Max Nilsson, Anton Åkerman, and Pontus Giselsson, "Extending Douglas-Rachford Splitting for
Convex Optimization" (`arXiv:2511.19637v2`).

## Main declarations

- `CPState`, `cpMk`, `cpLiftedF`, `cpB`, `cpLiftedOp`, `exists_cpLift_factor`: O'Connor–
  Vandenberghe lifting to `CPState H₁ H₂ := WithLp 2 (H₁ × H₂)` with factor $C = (\gamma^{-2} I -
  A A^*)^{1/2}$ and resolvent formula `resolvent_cpLiftedOp_eq`.
- `cpXBar`, `cpZBar`, `cpStep`, `cpSeq`: Algorithm 4 (Doubly Relaxed Chambolle–Pock).
- `cp_edr_equivalence`, `doublyRelaxedCP_param_mem_union_iff`,
  `doublyRelaxedCP_convergence_of_lift`, `doublyRelaxedCP_convergence`,
  `doublyRelaxedCP_convergence_euclidean`: unconditional weak and finite-dimensional strong
  convergence whenever $\tau, \sigma, \theta, \rho > 0$, $\rho < \min\{2, 2\theta\}$, and
  $\tau\sigma \|A\|^2 \le 1/\theta$.
- `cpTightnessMatrix`, `cpLambdaMinus`, `cpLambdaMinus_boundary`,
  `exists_cpSeq_diverges_outside_bounds`: $2 \times 2$ scalar spectral tightness proof showing
  divergence when $\rho > \min\{2, 2\theta\}$ or $\tau\sigma > 1/\theta$.

## Source correspondence

Anchored to `sections/6_ADMM_and_CP.tex`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2511_19637

section CPHelpers

private lemma cp_tendsto_toWeakSpace_comp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (T : H₁ →L[ℝ] H₂) {u : ℕ → H₁} {xStar : H₁}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H₁ (u k)) atTop (𝓝 (toWeakSpace ℝ H₁ xStar))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H₂ (T (u k))) atTop (𝓝 (toWeakSpace ℝ H₂ (T xStar))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  exact fun f ↦ by simpa only [ContinuousLinearMap.comp_apply] using hu (f.comp T)

private lemma cp_tendsto_toWeakSpace_of_affine_rel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b : ℕ → H} {bStar : H} {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2)
    (hstep : ∀ k, a (k + 1) = (1 - r) • a k + r • b k)
    (hb : Tendsto (fun k ↦ toWeakSpace ℝ H (b k)) atTop (𝓝 (toWeakSpace ℝ H bStar))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (a k)) atTop (𝓝 (toWeakSpace ℝ H bStar)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hb ⊢
  intro f
  let e : ℕ → ℝ := fun k ↦ |f (a k) - f bStar|
  let δ : ℕ → ℝ := fun k ↦ |f (b k) - f bStar|
  have hrec : ∀ k, e (k + 1) ≤ |1 - r| * e k + |r| * δ k := fun k ↦ by
    have hdiff : f (a (k + 1)) - f bStar =
        (1 - r) * (f (a k) - f bStar) + r * (f (b k) - f bStar) := by
      rw [hstep k, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have h1 := (abs_add_le ((1 - r) * (f (a k) - f bStar)) (r * (f (b k) - f bStar))).trans
      (by rw [abs_mul, abs_mul])
    simpa only [e, δ, hdiff] using h1
  have hκ1 : |1 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h0 := (hb f).sub (tendsto_const_nhds (x := f bStar))
    simpa only [δ, Function.comp_def, sub_self, abs_zero] using
      continuous_abs.continuousAt.tendsto.comp h0
  have he := MonotoneOperator.tendsto_zero_of_le_mul_add_vanishing (e := e) (δ := δ) (c := |r|)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (abs_nonneg _) hκ1 (abs_nonneg _) hrec hδ
  have hsub : Tendsto (fun k ↦ f (a k) - f bStar) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using he)
  simpa using hsub.add (tendsto_const_nhds (x := f bStar))

private lemma cp_exists_coe_eq {u : EReal} (hb : u ≠ ⊥) (ht : u ≠ ⊤) :
    ∃ r : ℝ, (r : EReal) = u := ⟨u.toReal, EReal.coe_toReal ht hb⟩

private lemma cp_flip_innerₗ_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (innerₗ H).flip = innerₗ H := by ext x y; exact real_inner_comm x y

private lemma cp_lsc_ereal_add {X : Type*} [TopologicalSpace X] {f g : X → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) :=
  hf.add' hg fun x ↦ EReal.continuousAt_add (Or.inr (hg_bot x)) (Or.inl (hf_bot x))

end CPHelpers

/-! ### Lifted Chambolle–Pock Space and Operators -/

section DoublyRelaxedCP

/-- Hilbert-space product carrier $\mathcal{H}_1 \times \mathcal{H}_2$ equipped with the $\ell^2$
inner product for lifting the Chambolle–Pock primal problem. -/
abbrev CPState (H₁ H₂ : Type*) := WithLp 2 (H₁ × H₂)

/-- Helper constructor for `CPState H₁ H₂`. -/
@[expose] def cpMk {H₁ H₂ : Type*} (u₁ : H₁) (u₂ : H₂) : CPState H₁ H₂ := WithLp.toLp 2 (u₁, u₂)

@[simp] theorem cpMk_fst {H₁ H₂ : Type*} (u₁ : H₁) (u₂ : H₂) : (cpMk u₁ u₂).fst = u₁ := rfl
@[simp] theorem cpMk_snd {H₁ H₂ : Type*} (u₁ : H₁) (u₂ : H₂) : (cpMk u₁ u₂).snd = u₂ := rfl

/-- Lifted objective $\tilde{f}(u_1, u_2) := f(u_1) + \iota_{\{0\}}(u_2)$ on `CPState H₁ H₂`. -/
@[expose]
noncomputable def cpLiftedF {H₁ H₂ : Type*} [Zero H₂] (f : H₁ → EReal) (u : CPState H₁ H₂) :
    EReal :=
  f u.fst + VariationalAnalysis.charIndicator ({0} : Set H₂) u.snd

/-- Definitional unfolding of `cpLiftedF`. -/
theorem cpLiftedF_def {H₁ H₂ : Type*} [Zero H₂] (f : H₁ → EReal) (u : CPState H₁ H₂) :
    cpLiftedF f u = f u.fst + VariationalAnalysis.charIndicator ({0} : Set H₂) u.snd := rfl

/-- Evaluation of `cpLiftedF` when the second component vanishes. -/
@[simp] theorem cpLiftedF_cpMk_zero {H₁ H₂ : Type*} [Zero H₂] (f : H₁ → EReal) (x : H₁) :
    cpLiftedF f (cpMk x (0 : H₂)) = f x := by simp [cpLiftedF_def]

section CPLift

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- When $f$ is closed, proper, and convex, `cpLiftedF f` is closed, proper, and convex on
`CPState H₁ H₂`. -/
theorem inGamma0_cpLiftedF {f : H₁ → EReal} (hf : VariationalAnalysis.InGamma0 f) :
    VariationalAnalysis.InGamma0 (cpLiftedF (H₂ := H₂) f) := by
  have hind := inGamma0_charIndicator_singleton (0 : H₂)
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  refine VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun u ↦ EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot u.fst, hind.ne_bot u.snd⟩,
      cpMk x₀ 0, by simp [hx₀]⟩, ?_, ?_⟩
  · exact cp_lsc_ereal_add
      (hf.lowerSemicontinuous.comp (WithLp.fstL 2 ℝ H₁ H₂).continuous)
      (hind.lowerSemicontinuous.comp (WithLp.sndL 2 ℝ H₁ H₂).continuous)
      (fun u ↦ hf.ne_bot u.fst) (fun u ↦ hind.ne_bot u.snd)
  · intro ⟨u, r₁⟩ hu ⟨v, r₂⟩ hv a b ha hb hab
    simp only [Set.mem_ofPred_eq, cpLiftedF_def] at hu hv ⊢
    by_cases hu0 : u.snd = 0
    · by_cases hv0 : v.snd = 0
      · simp only [hu0, hv0, Set.mem_singleton_iff, VariationalAnalysis.charIndicator_of_mem,
          add_zero] at hu hv
        have huv0 : (a • (u, r₁) + b • (v, r₂)).1.snd = 0 := by
          change a • u.snd + b • v.snd = 0; simp [hu0, hv0]
        rw [VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton_iff.mpr huv0), add_zero]
        exact hf.convex_epigraph (show (u.fst, r₁) ∈ {p | f p.1 ≤ p.2} from hu)
          (show (v.fst, r₂) ∈ {p | f p.1 ≤ p.2} from hv) ha hb hab
      · rw [VariationalAnalysis.charIndicator_of_notMem (by simp [hv0]),
          EReal.add_top_of_ne_bot (hf.ne_bot v.fst)] at hv
        exact absurd hv (EReal.coe_ne_top _ ∘ top_le_iff.mp)
    · rw [VariationalAnalysis.charIndicator_of_notMem (by simp [hu0]),
        EReal.add_top_of_ne_bot (hf.ne_bot u.fst)] at hu
      exact absurd hu (EReal.coe_ne_top _ ∘ top_le_iff.mp)

/-- Proximal operator of `cpLiftedF f`:
$\mathrm{prox}_{\tau \tilde{f}}(y_1, y_2) = (\mathrm{prox}_{\tau f}(y_1), 0)$. -/
theorem proximalOp_cpLiftedF [CompleteSpace H₁] [CompleteSpace H₂] {f : H₁ → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {τ : ℝ} (hτ : 0 < τ) (y : CPState H₁ H₂) :
    VariationalAnalysis.proximalOp (cpLiftedF (H₂ := H₂) f) ⟨τ, hτ.le⟩ y =
      cpMk (VariationalAnalysis.proximalOp f ⟨τ, hτ.le⟩ y.fst) (0 : H₂) := by
  have hft := inGamma0_cpLiftedF (H₂ := H₂) hf
  let τnn : ℝ≥0 := ⟨τ, hτ.le⟩
  have hpos : (0 : ℝ≥0) < τnn := hτ
  let p : CPState H₁ H₂ := cpMk (VariationalAnalysis.proximalOp f τnn y.fst) 0
  change VariationalAnalysis.proximalOp (cpLiftedF f) τnn y = p
  rw [eq_comm, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hft.isProperPotential
    hft.convex_epigraph hft.lowerSemicontinuous hpos]
  have hf_sub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hf.isProperPotential
    hf.convex_epigraph hf.lowerSemicontinuous hpos y.fst
  rw [TauCeti.mem_subdifferential_iff] at hf_sub ⊢
  refine ⟨hft.ne_bot p, by simpa [p] using hf_sub.2.1, fun u ↦ ?_⟩
  by_cases hu0 : u.snd = 0
  · have hin : innerₗ (CPState H₁ H₂) (u - p) ((τnn : ℝ)⁻¹ • (y - p)) =
        innerₗ H₁ (u.fst - VariationalAnalysis.proximalOp f τnn y.fst)
          ((τnn : ℝ)⁻¹ • (y.fst - VariationalAnalysis.proximalOp f τnn y.fst)) := by
      rw [innerₗ_apply_apply, innerₗ_apply_apply, WithLp.prod_inner_apply]
      simp [p, cpMk, hu0]
    simpa only [p, cpLiftedF_def, cpMk_fst, cpMk_snd, hu0, Set.mem_singleton_iff,
      VariationalAnalysis.charIndicator_of_mem, add_zero, hin] using hf_sub.2.2 u.fst
  · rw [cpLiftedF_def, cpLiftedF_def,
      VariationalAnalysis.charIndicator_of_mem (by simp [p]),
      VariationalAnalysis.charIndicator_of_notMem (by simp [hu0]), add_zero,
      EReal.add_top_of_ne_bot (hf.ne_bot u.fst)]
    exact le_top

/-- Lifted linear operator $B = [A\;\; C] : \mathcal{H}_1 \times \mathcal{H}_2 \to_L \mathcal{H}_2$
sending $(u_1, u_2)$ to $A u_1 + C u_2$. -/
@[expose] def cpB (A : H₁ →L[ℝ] H₂) (C : H₂ →L[ℝ] H₂) : CPState H₁ H₂ →L[ℝ] H₂ :=
  A.comp (WithLp.fstL 2 ℝ H₁ H₂) + C.comp (WithLp.sndL 2 ℝ H₁ H₂)

/-- Definitional evaluation of `cpB`. -/
@[simp] theorem cpB_apply (A : H₁ →L[ℝ] H₂) (C : H₂ →L[ℝ] H₂) (u : CPState H₁ H₂) :
    cpB A C u = A u.fst + C u.snd := rfl

/-- Adjoint of `cpB A C`: $(B^* z) = (A^* z, C^* z)$. -/
theorem cpB_adjoint_apply [CompleteSpace H₁] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (C : H₂ →L[ℝ] H₂) (z : H₂) :
    (cpB A C).adjoint z = cpMk (A.adjoint z) (C.adjoint z) := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, cpB_apply, inner_add_left,
    WithLp.prod_inner_apply]
  simp [ContinuousLinearMap.adjoint_inner_right, cpMk]

/-- Composition formula $B \circ B^* = A A^* + C C^*$. -/
theorem cpB_comp_adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (C : H₂ →L[ℝ] H₂) :
    cpB A C ∘L (cpB A C).adjoint = A ∘L A.adjoint + C ∘L C.adjoint := by
  ext z; simp [cpB_adjoint_apply]

/-- Existence of the positive symmetric lifting factor $C = (\gamma^{-2} I - A A^*)^{1/2}$ on any
finite-dimensional real Hilbert space whenever $\gamma > 0$ and $\gamma \|A\| \le 1$. -/
theorem exists_cpLift_factor [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    (A : H₁ →L[ℝ] H₂) {γ : ℝ} (hγ : 0 < γ) (hγA : γ * ‖A‖ ≤ 1) :
    ∃ C : H₂ →L[ℝ] H₂, C.adjoint = C ∧
      A ∘L A.adjoint + C ∘L C.adjoint = (γ⁻¹ ^ 2) • ContinuousLinearMap.id ℝ H₂ := by
  let T : H₂ →ₗ[ℝ] H₂ := ((γ⁻¹ ^ 2) • ContinuousLinearMap.id ℝ H₂ - A ∘L A.adjoint).toLinearMap
  have hTapp : ∀ x : H₂, T x = (γ⁻¹ ^ 2) • x - A (A.adjoint x) := fun _ ↦ rfl
  have hTsym : T.IsSymmetric := fun x y ↦ by
    have hAA : ⟪A (A.adjoint x), y⟫_ℝ = ⟪x, A (A.adjoint y)⟫_ℝ := calc
      ⟪A (A.adjoint x), y⟫_ℝ = ⟪A.adjoint x, A.adjoint y⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪A.adjoint y, A.adjoint x⟫_ℝ := real_inner_comm _ _
      _ = ⟪A (A.adjoint y), x⟫_ℝ := ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = ⟪x, A (A.adjoint y)⟫_ℝ := real_inner_comm _ _
    simp only [hTapp, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hAA]
  have hTnonneg : ∀ x : H₂, 0 ≤ ⟪T x, x⟫_ℝ := fun x ↦ by
    rw [hTapp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← ContinuousLinearMap.adjoint_inner_right A (A.adjoint x) x, real_inner_self_eq_norm_sq]
    have hA_le : ‖A‖ ≤ γ⁻¹ := by
      rw [← one_div]; exact (le_div_iff₀ hγ).mpr (by linarith [mul_comm γ ‖A‖])
    have hle1 : ‖A.adjoint x‖ ≤ γ⁻¹ * ‖x‖ :=
      (A.adjoint.le_opNorm x).trans (by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr)
    have hle2 : ‖A.adjoint x‖ ^ 2 ≤ (γ⁻¹ * ‖x‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle1
    nlinarith
  have hTpos : T.IsPositive := ⟨hTsym, hTnonneg⟩
  let n : ℕ := Module.finrank ℝ H₂
  have hn : Module.finrank ℝ H₂ = n := rfl
  let b := hTpos.isSymmetric.eigenvectorBasis hn
  let μ := hTpos.isSymmetric.eigenvalues hn
  let Slin : H₂ →ₗ[ℝ] H₂ :=
    { toFun := fun x ↦ b.repr.symm (WithLp.toLp 2 fun i ↦ Real.sqrt (μ i) * b.repr x i)
      map_add' := fun x y ↦ by
        rw [← map_add]; refine congrArg b.repr.symm (PiLp.ext fun i ↦ ?_)
        change Real.sqrt (μ i) * (b.repr (x + y) i) =
          Real.sqrt (μ i) * (b.repr x i) + Real.sqrt (μ i) * (b.repr y i)
        rw [map_add, PiLp.add_apply]; ring
      map_smul' := fun r x ↦ by
        change _ = r • _; rw [← map_smul]; refine congrArg b.repr.symm (PiLp.ext fun i ↦ ?_)
        change Real.sqrt (μ i) * (b.repr (r • x) i) = r * (Real.sqrt (μ i) * (b.repr x i))
        rw [map_smul, PiLp.smul_apply, smul_eq_mul]; ring }
  have hSrepr : ∀ (x : H₂) (i : Fin n), b.repr (Slin x) i = Real.sqrt (μ i) * b.repr x i :=
    fun x i ↦ by simp [Slin]
  have hSsym : Slin.IsSymmetric := fun x y ↦ by
    rw [← b.repr.inner_map_map, ← b.repr.inner_map_map]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hSrepr]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hSS : ∀ x : H₂, Slin (Slin x) = T x := fun x ↦ by
    apply b.repr.injective; ext i
    rw [hSrepr, hSrepr, ← mul_assoc, Real.mul_self_sqrt (hTpos.nonneg_eigenvalues hn i)]
    exact (hTpos.isSymmetric.eigenvectorBasis_apply_self_apply hn x i).symm
  let C : H₂ →L[ℝ] H₂ := Slin.toContinuousLinearMap
  have hCadj : C.adjoint = C := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]; exact (hSsym x y).symm
  refine ⟨C, hCadj, ?_⟩
  ext x
  change A (A.adjoint x) + C (C.adjoint x) = (γ⁻¹ ^ 2) • x
  rw [hCadj]
  change A (A.adjoint x) + Slin (Slin x) = (γ⁻¹ ^ 2) • x
  rw [hSS x, hTapp]; abel

/-- Lifted maximally monotone operator $\tilde{G} := B^* \circ \partial g \circ B$ on
`CPState H₁ H₂`. -/
@[expose] def cpLiftedOp [CompleteSpace H₁] [CompleteSpace H₂] (g : H₂ → EReal) (A : H₁ →L[ℝ] H₂)
    (C : H₂ →L[ℝ] H₂) (u : CPState H₁ H₂) : Set (CPState H₁ H₂) :=
  {v | ∃ w ∈ TauCeti.subdifferential (innerₗ H₂) g (cpB A C u), v = (cpB A C).adjoint w}

/-- Membership characterization for `cpLiftedOp`. -/
@[simp, grind =]
theorem mem_cpLiftedOp_iff [CompleteSpace H₁] [CompleteSpace H₂] {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₂} {C : H₂ →L[ℝ] H₂} {u v : CPState H₁ H₂} :
    v ∈ cpLiftedOp g A C u ↔
      ∃ w ∈ TauCeti.subdifferential (innerₗ H₂) g (cpB A C u), v = (cpB A C).adjoint w := Iff.rfl

/-- `cpLiftedOp g A C` is monotone for any closed proper convex `g`. -/
theorem isSetMonotone_cpLiftedOp [CompleteSpace H₁] [CompleteSpace H₂] {g : H₂ → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₂) (C : H₂ →L[ℝ] H₂) :
    MonotoneOperator.IsSetMonotone (cpLiftedOp g A C) := by
  intro u₁ u₂ v₁ v₂ hv₁ hv₂
  rcases hv₁ with ⟨w₁, hw₁, rfl⟩
  rcases hv₂ with ⟨w₂, hw₂, rfl⟩
  have hm := (isMaximalMonotone_subdifferential_of_inGamma0 hg).isSetMonotone hw₁ hw₂
  rw [← map_sub, ContinuousLinearMap.adjoint_inner_right, map_sub]
  exact hm

private lemma cpLiftedOp_surjective_scaled [CompleteSpace H₁] [CompleteSpace H₂]
    {g : H₂ → EReal} (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₂) (C : H₂ →L[ℝ] H₂)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hCC : A ∘L A.adjoint + C ∘L C.adjoint = (γ⁻¹ ^ 2) • ContinuousLinearMap.id ℝ H₂)
    (u : CPState H₁ H₂) :
    let σ := γ ^ 2 / η
    let zBar := VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H₂) g)
      ⟨σ, (div_pos (sq_pos_of_pos hγ) hη).le⟩ (σ • cpB A C u)
    let w := u - η • (cpB A C).adjoint zBar
    η⁻¹ • (u - w) ∈ cpLiftedOp g A C w := by
  intro σ zBar w
  have hσ : 0 < σ := div_pos (sq_pos_of_pos hγ) hη
  have hσ_pos : (0 : ℝ≥0) < ⟨σ, hσ.le⟩ := hσ
  have hconj := hg.fenchelConjugate
  have hz_sub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hconj.isProperPotential
    hconj.convex_epigraph hconj.lowerSemicontinuous hσ_pos (σ • cpB A C u)
  change σ⁻¹ • (σ • cpB A C u - zBar) ∈ TauCeti.subdifferential (innerₗ H₂)
      (TauCeti.fenchelConjugate (innerₗ H₂) g) zBar at hz_sub
  have hbiconj : TauCeti.fenchelConjugate (innerₗ H₂).flip
      (TauCeti.fenchelConjugate (innerₗ H₂) g) (σ⁻¹ • (σ • cpB A C u - zBar)) =
      g (σ⁻¹ • (σ • cpB A C u - zBar)) := by
    rw [cp_flip_innerₗ_eq]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hg.convex_epigraph hg.lowerSemicontinuous hg.ne_bot) _
  have hw_sub : zBar ∈ TauCeti.subdifferential (innerₗ H₂) g (σ⁻¹ • (σ • cpB A C u - zBar)) :=
    (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H₂) hbiconj).mp
      (by simpa only [cp_flip_innerₗ_eq] using hz_sub)
  have hBB : cpB A C ((cpB A C).adjoint zBar) = (γ⁻¹ ^ 2) • zBar := by
    have hcomp := congrArg (fun L : H₂ →L[ℝ] H₂ ↦ L zBar) (cpB_comp_adjoint A C)
    rw [hCC] at hcomp; exact hcomp
  have hBw : cpB A C w = σ⁻¹ • (σ • cpB A C u - zBar) := by
    simp only [w, map_sub, map_smul, hBB, smul_sub, inv_smul_smul₀ hσ.ne', smul_smul]
    congr 2; dsimp only [σ]; field_simp [hγ.ne', hη.ne']
  exact ⟨zBar, by rwa [hBw], by simp only [w, sub_sub_cancel, inv_smul_smul₀ hη.ne']⟩

/-- **Maximal monotonicity of $\tilde{G} = B^* \circ \partial g \circ B$** via Minty's theorem
whenever $B B^* = \gamma^{-2} I$. -/
theorem isMaximalMonotone_cpLiftedOp [CompleteSpace H₁] [CompleteSpace H₂]
    {g : H₂ → EReal} (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₂) (C : H₂ →L[ℝ] H₂)
    {γ : ℝ} (hγ : 0 < γ)
    (hCC : A ∘L A.adjoint + C ∘L C.adjoint = (γ⁻¹ ^ 2) • ContinuousLinearMap.id ℝ H₂) :
    MonotoneOperator.IsMaximalMonotone (cpLiftedOp g A C) :=
  (isSetMonotone_cpLiftedOp hg A C).isMaximalMonotone_of_surjective_id_add fun u ↦
    ⟨_, by simpa only [inv_one, one_smul] using
      cpLiftedOp_surjective_scaled hg A C hγ zero_lt_one hCC u⟩

/-- **O'Connor–Vandenberghe resolvent identity**: for $\sigma = \gamma^2 / \eta$,
$$J_{\eta \tilde{G}}(u) = u - \eta B^* \mathrm{prox}_{\sigma g^\star}(\sigma B u).$$ -/
theorem resolvent_cpLiftedOp_eq [CompleteSpace H₁] [CompleteSpace H₂]
    {g : H₂ → EReal} (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₂) (C : H₂ →L[ℝ] H₂)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hCC : A ∘L A.adjoint + C ∘L C.adjoint = (γ⁻¹ ^ 2) • ContinuousLinearMap.id ℝ H₂)
    (u : CPState H₁ H₂) :
    MonotoneOperator.resolvent (cpLiftedOp g A C) η u =
      u - η • (cpB A C).adjoint
        (VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H₂) g)
          ⟨γ ^ 2 / η, (div_pos (sq_pos_of_pos hγ) hη).le⟩ ((γ ^ 2 / η) • cpB A C u)) := by
  rw [eq_comm, (isMaximalMonotone_cpLiftedOp hg A C hγ hCC).eq_resolvent_iff_mem hη]
  exact cpLiftedOp_surjective_scaled hg A C hγ hη hCC u

/-- **Primal–dual optimality characterization for the lifted inclusion**:
$u \in \mathrm{zer}(\partial \tilde{f} + \tilde{G})$ iff $u_2 = 0$ and there exists $z \in H_2$
with $-A^* z \in \partial f(u_1)$ and $z \in \partial g(A u_1)$. -/
theorem mem_zeroSet_cpLifted_iff [CompleteSpace H₁] [CompleteSpace H₂]
    {f : H₁ → EReal} {g : H₂ → EReal} (hf : VariationalAnalysis.InGamma0 f) (A : H₁ →L[ℝ] H₂)
    (C : H₂ →L[ℝ] H₂) (u : CPState H₁ H₂) :
    u ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ (CPState H₁ H₂)) (cpLiftedF f))
          (cpLiftedOp g A C)) ↔
      u.snd = 0 ∧ ∃ z : H₂, -A.adjoint z ∈ TauCeti.subdifferential (innerₗ H₁) f u.fst ∧
        z ∈ TauCeti.subdifferential (innerₗ H₂) g (A u.fst) := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨v₁, hv₁, v₂, ⟨z, hz, rfl⟩, hsum⟩
    have hv₁_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (CPState H₁ H₂)) hv₁
    have hu2 : u.snd = 0 := by
      by_contra hne
      rw [cpLiftedF_def, VariationalAnalysis.charIndicator_of_notMem (by simp [hne]),
        EReal.add_top_of_ne_bot (hf.ne_bot u.fst)] at hv₁_top
      exact hv₁_top rfl
    have hv₁_fst : v₁.fst = -A.adjoint z := by
      have hfst := congrArg (fun p : CPState H₁ H₂ ↦ p.fst) hsum
      simpa [cpB_adjoint_apply] using eq_neg_of_add_eq_zero_left hfst
    have hsub_f : -A.adjoint z ∈ TauCeti.subdifferential (innerₗ H₁) f u.fst := by
      rw [← hv₁_fst, TauCeti.mem_subdifferential_iff]
      refine ⟨hf.ne_bot u.fst, by simpa [cpLiftedF_def, hu2] using hv₁_top, fun x ↦ ?_⟩
      have hle := ((TauCeti.mem_subdifferential_iff (innerₗ (CPState H₁ H₂))).mp hv₁).2.2
        (cpMk x 0)
      have hin : innerₗ (CPState H₁ H₂) (cpMk x (0 : H₂) - u) v₁ =
          innerₗ H₁ (x - u.fst) v₁.fst := by
        rw [innerₗ_apply_apply, innerₗ_apply_apply, WithLp.prod_inner_apply]
        simp [cpMk, hu2]
      simpa only [cpLiftedF_def, cpMk_fst, cpMk_snd, hu2, Set.mem_singleton_iff,
        VariationalAnalysis.charIndicator_of_mem, add_zero, hin] using hle
    exact ⟨hu2, z, hsub_f, by simpa [hu2] using hz⟩
  · rintro ⟨hu2, z, hfz, hgz⟩
    refine ⟨-(cpB A C).adjoint z, ?_, (cpB A C).adjoint z,
      ⟨z, by simpa [hu2] using hgz, rfl⟩, neg_add_cancel _⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨(inGamma0_cpLiftedF hf).ne_bot u,
      by simpa [cpLiftedF_def, hu2] using TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hfz,
      fun y ↦ ?_⟩
    by_cases hy2 : y.snd = 0
    · have hle := ((TauCeti.mem_subdifferential_iff (innerₗ H₁)).mp hfz).2.2 y.fst
      have hin : innerₗ (CPState H₁ H₂) (y - u) (-(cpB A C).adjoint z) =
          innerₗ H₁ (y.fst - u.fst) (-A.adjoint z) := by
        rw [innerₗ_apply_apply, innerₗ_apply_apply, WithLp.prod_inner_apply]
        simp [cpB_adjoint_apply, cpMk, hu2, hy2]
      simpa only [cpLiftedF_def, hu2, hy2, Set.mem_singleton_iff,
        VariationalAnalysis.charIndicator_of_mem, add_zero, hin] using hle
    · rw [cpLiftedF_def, cpLiftedF_def,
        VariationalAnalysis.charIndicator_of_mem (by simp [hu2]),
        VariationalAnalysis.charIndicator_of_notMem (by simp [hy2]), add_zero,
        EReal.add_top_of_ne_bot (hf.ne_bot y.fst)]
      exact le_top

/-- Any KKT/saddle-point solution `(xStar, zStar)` (`-A^* z* ∈ ∂f(x*)` and `z* ∈ ∂g(A x*)`)
minimizes `x ↦ f x + g (A x)` globally. -/
theorem mem_argminSet_comp_of_saddlePoint [CompleteSpace H₁] [CompleteSpace H₂]
    {f : H₁ → EReal} {g : H₂ → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₂) {xStar : H₁} {zStar : H₂}
    (hfz : -A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ H₁) f xStar)
    (hgz : zStar ∈ TauCeti.subdifferential (innerₗ H₂) g (A xStar)) :
    xStar ∈ argminSet (fun x ↦ f x + g (A x)) := by
  rw [mem_argminSet_iff_forall_le]; intro x
  have h1 := ((TauCeti.mem_subdifferential_iff (innerₗ H₁)).mp hfz).2.2 x
  have h2 := ((TauCeti.mem_subdifferential_iff (innerₗ H₂)).mp hgz).2.2 (A x)
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot (hg.ne_bot _)]; exact le_top
  rcases eq_or_ne (g (A x)) ⊤ with hgx | hgx
  · rw [hgx, EReal.add_top_of_ne_bot (hf.ne_bot _)]; exact le_top
  obtain ⟨rfx, hrfx⟩ := cp_exists_coe_eq (hf.ne_bot x) hfx
  obtain ⟨rgx, hrgx⟩ := cp_exists_coe_eq (hg.ne_bot (A x)) hgx
  obtain ⟨rf0, hrf0⟩ := cp_exists_coe_eq (hf.ne_bot xStar)
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hfz)
  obtain ⟨rg0, hrg0⟩ := cp_exists_coe_eq (hg.ne_bot (A xStar))
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hgz)
  rw [← hrf0, ← hrfx] at h1
  rw [← hrg0, ← hrgx] at h2
  rw [← hrf0, ← hrg0, ← hrfx, ← hrgx]
  have hin_eq : innerₗ H₁ (x - xStar) (-A.adjoint zStar) + innerₗ H₂ (A x - A xStar) zStar = 0 := by
    simp only [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      ← map_sub, neg_add_cancel]
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2 ⊢
  linarith

end CPLift

section CPAlgorithm

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Primal update $\bar{x} = \mathrm{prox}_{\tau f}(x - \tau A^* z)$ in Doubly Relaxed
Chambolle–Pock. -/
@[expose]
noncomputable def cpXBar (f : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (τ : ℝ) (x : H₁) (z : H₂) : H₁ :=
  VariationalAnalysis.proximalOp f (Real.toNNReal τ) (x - τ • A.adjoint z)

/-- Dual update $\bar{z} = \mathrm{prox}_{\sigma g^\star}(z + \sigma A(\bar{x} + \theta(\bar{x} -
x)))$ in Doubly Relaxed Chambolle–Pock. -/
@[expose] noncomputable def cpZBar (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₂) (τ σ θ : ℝ)
    (x : H₁) (z : H₂) : H₂ :=
  let xb := cpXBar f A τ x z
  VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H₂) g) (Real.toNNReal σ)
    (z + σ • A (xb + θ • (xb - x)))

/-- One iteration of Doubly Relaxed Chambolle–Pock. -/
@[expose] noncomputable def cpStep (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₂)
    (τ σ θ ρ : ℝ) (xz : H₁ × H₂) : H₁ × H₂ :=
  let xb := cpXBar f A τ xz.1 xz.2
  let zb := cpZBar f g A τ σ θ xz.1 xz.2
  (xz.1 + ρ • (xb - xz.1), xz.2 + ρ • (zb - xz.2))

/-- Iterated sequence $(x^k, z^k)$ generated by Doubly Relaxed Chambolle–Pock. -/
@[expose] noncomputable def cpSeq (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₂)
    (τ σ θ ρ : ℝ) (x₀ : H₁) (z₀ : H₂) (k : ℕ) : H₁ × H₂ :=
  (cpStep f g A τ σ θ ρ)^[k] (x₀, z₀)

/-- Base case of `cpSeq`. -/
@[simp] theorem cpSeq_zero (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₂)
    (τ σ θ ρ : ℝ) (x₀ : H₁) (z₀ : H₂) :
    cpSeq f g A τ σ θ ρ x₀ z₀ 0 = (x₀, z₀) := rfl

/-- Step recurrence of `cpSeq`. -/
theorem cpSeq_succ (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₂)
    (τ σ θ ρ : ℝ) (x₀ : H₁) (z₀ : H₂) (k : ℕ) :
    cpSeq f g A τ σ θ ρ x₀ z₀ (k + 1) = cpStep f g A τ σ θ ρ (cpSeq f g A τ σ θ ρ x₀ z₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- **Equivalence between Doubly Relaxed Chambolle–Pock and Extended Douglas–Rachford**:
given any factor $C$ with $A A^* + C C^* = \gamma^{-2} I$ where $\gamma^2 = \sigma \theta \tau$,
the lifted EDR iterates starting at $y^0 = (x^0, 0) - \tau B^* z^0$ track `cpSeq` and
`(cpXBar, cpZBar)` exactly. -/
theorem cp_edr_equivalence {f : H₁ → EReal} {g : H₂ → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₂)
    (C : H₂ →L[ℝ] H₂) {τ σ θ ρ γ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hγ : 0 < γ) (hγ_eq : γ ^ 2 = σ * (θ * τ))
    (hCC : A ∘L A.adjoint + C ∘L C.adjoint = (γ⁻¹ ^ 2) • ContinuousLinearMap.id ℝ H₂)
    (x₀ : H₁) (z₀ : H₂) :
    let ATilde := TauCeti.subdifferential (innerₗ (CPState H₁ H₂)) (cpLiftedF f)
    let BTilde := cpLiftedOp g A C
    let η := θ * τ
    let y₀ : CPState H₁ H₂ := cpMk x₀ 0 - τ • (cpB A C).adjoint z₀
    let xz := cpSeq f g A τ σ θ ρ x₀ z₀
    let xb := fun k ↦ cpXBar f A τ (xz k).1 (xz k).2
    let zb := fun k ↦ cpZBar f g A τ σ θ (xz k).1 (xz k).2
    (∀ k : ℕ,
      edrZSeq ATilde BTilde y₀ τ η (ρ / θ) k =
        cpMk (xz k).1 0 - τ • (cpB A C).adjoint (xz k).2 ∧
      edrX1Seq ATilde BTilde y₀ τ η (ρ / θ) k = cpMk (xb k) 0 ∧
      edrX2Seq ATilde BTilde y₀ τ η (ρ / θ) k =
        ((1 + η / τ) • cpMk (xb k) 0 - (η / τ) • edrZSeq ATilde BTilde y₀ τ η (ρ / θ) k) -
          η • (cpB A C).adjoint (zb k)) := by
  intro ATilde BTilde η y₀ xz xb zb k
  have hη : 0 < η := mul_pos hθ hτ
  have hft := inGamma0_cpLiftedF (H₂ := H₂) hf
  have hτ_nn : Real.toNNReal τ = ⟨τ, hτ.le⟩ := Subtype.ext (max_eq_left hτ.le)
  have hσ_nn : Real.toNNReal σ = ⟨σ, hσ.le⟩ := Subtype.ext (max_eq_left hσ.le)
  have hσ_eq : γ ^ 2 / η = σ := by dsimp only [η]; rw [hγ_eq, mul_div_cancel_right₀ _ hη.ne']
  have hz_step : ∀ m : ℕ,
      edrZSeq ATilde BTilde y₀ τ η (ρ / θ) m =
        cpMk (xz m).1 0 - τ • (cpB A C).adjoint (xz m).2 →
      edrX1Seq ATilde BTilde y₀ τ η (ρ / θ) m = cpMk (xb m) 0 ∧
      edrX2Seq ATilde BTilde y₀ τ η (ρ / θ) m =
        ((1 + η / τ) • cpMk (xb m) 0 - (η / τ) • edrZSeq ATilde BTilde y₀ τ η (ρ / θ) m) -
          η • (cpB A C).adjoint (zb m) := by
    intro m ihm
    have hx1 : edrX1Seq ATilde BTilde y₀ τ η (ρ / θ) m = cpMk (xb m) 0 := by
      rw [edrX1Seq_def, edrX1_def, ihm,
        resolvent_subdifferential_eq_proximalOp_of_inGamma0 hft hτ,
        proximalOp_cpLiftedF hf hτ]
      simp [xb, cpXBar, hτ_nn, cpB_adjoint_apply, cpMk]
    refine ⟨hx1, ?_⟩
    rw [edrX2Seq_def, edrX2_def, ← edrX1Seq_def, hx1, resolvent_cpLiftedOp_eq hg A C hγ hη hCC]
    have hBBz : cpB A C ((cpB A C).adjoint (xz m).2) = (γ⁻¹ ^ 2) • (xz m).2 := by
      have hcomp := congrArg (fun L : H₂ →L[ℝ] H₂ ↦ L (xz m).2) (cpB_comp_adjoint A C)
      rw [hCC] at hcomp; exact hcomp
    have harg : (γ ^ 2 / η) • cpB A C
        ((1 + η / τ) • cpMk (xb m) (0 : H₂) - (η / τ) • edrZSeq ATilde BTilde y₀ τ η (ρ / θ) m) =
        (xz m).2 + σ • A (xb m + θ • (xb m - (xz m).1)) := by
      rw [hσ_eq, ihm]
      simp only [map_sub, map_smul, cpB_apply, cpMk_fst, cpMk_snd, map_zero, add_zero, hBBz]
      have hcoef1 : σ * (θ * (τ * γ⁻¹ ^ 2)) = 1 := by
        rw [show σ * (θ * (τ * γ⁻¹ ^ 2)) = σ * (θ * τ) * γ⁻¹ ^ 2 by ring, ← hγ_eq]
        field_simp [hγ.ne']
      have hcoef2 : η / τ = θ := by dsimp only [η]; field_simp [hτ.ne']
      simp only [smul_sub, smul_smul, hcoef2, map_add, map_sub, map_smul]
      rw [hcoef1, one_smul]; module
    have hnn : (⟨γ ^ 2 / η, (div_pos (sq_pos_of_pos hγ) hη).le⟩ : ℝ≥0) = ⟨σ, hσ.le⟩ :=
      Subtype.ext hσ_eq
    rw [harg, hnn]
    simp only [zb, cpZBar, xb, hσ_nn]
  induction k with
  | zero => exact ⟨rfl, hz_step 0 rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihz, ih1, ih2⟩
    have hz1 : edrZSeq ATilde BTilde y₀ τ η (ρ / θ) (k + 1) =
        cpMk (xz (k + 1)).1 0 - τ • (cpB A C).adjoint (xz (k + 1)).2 := by
      have hητ : η / τ = θ := by dsimp only [η]; field_simp [hτ.ne']
      have hη_eq : η = θ * τ := rfl
      have hdiff : edrX2Seq ATilde BTilde y₀ τ η (ρ / θ) k -
            edrX1Seq ATilde BTilde y₀ τ η (ρ / θ) k =
          θ • (cpMk (xb k) 0 - cpMk (xz k).1 0 + τ • (cpB A C).adjoint (xz k).2 -
            τ • (cpB A C).adjoint (zb k)) := by
        rw [ih1, ih2, ihz, hητ, hη_eq]; module
      rw [edrZSeq_succ_eq, hdiff, ihz, smul_smul, div_mul_cancel₀ _ hθ.ne']
      have h1 : (xz (k + 1)).1 = (xz k).1 + ρ • (xb k - (xz k).1) := by
        simp [xz, cpSeq_succ, cpStep, xb]
      have h2 : (xz (k + 1)).2 = (xz k).2 + ρ • (zb k - (xz k).2) := by
        simp [xz, cpSeq_succ, cpStep, zb]
      apply WithLp.ofLp_injective; ext
      · simp only [h1, h2, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_add,
          Prod.fst_sub, Prod.smul_fst, cpMk, cpB_adjoint_apply, map_add, map_sub, map_smul]
        module
      · simp only [h2, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.snd_add,
          Prod.snd_sub, Prod.smul_snd, cpMk, cpB_adjoint_apply, map_add, map_sub, map_smul]
        module
    exact ⟨hz1, hz_step (k + 1) hz1⟩

/-- Exact equivalence between the Doubly Relaxed Chambolle–Pock parameter bounds and
`(τ, θ * τ, ρ / θ) ∈ S1 ∪ S2`. -/
theorem doublyRelaxedCP_param_mem_union_iff {τ θ ρ : ℝ} :
    (τ, θ * τ, ρ / θ) ∈ paramRegionS1 ∪ paramRegionS2 ↔
      0 < τ ∧ 0 < θ ∧ 0 < ρ ∧ ρ < min 2 (2 * θ) := by
  rw [mem_paramRegionS1_union_paramRegionS2_iff]
  constructor
  · rintro ⟨hτ, hη, hρ', hlt⟩
    dsimp only at hτ hη hρ' hlt
    have hθ : 0 < θ := pos_of_mul_pos_left hη hτ.le
    have hρ : 0 < ρ := (div_pos_iff_of_pos_right hθ).mp hρ'
    have hrat : 2 * (τ / (θ * τ)) = 2 / θ := by field_simp [hτ.ne', hθ.ne']
    rw [hrat] at hlt
    refine ⟨hτ, hθ, hρ, lt_min ?_ ?_⟩
    · exact (div_lt_div_iff_of_pos_right hθ).mp (lt_of_lt_of_le hlt (min_le_right _ _))
    · exact (div_lt_iff₀ hθ).mp (lt_of_lt_of_le hlt (min_le_left _ _))
  · rintro ⟨hτ, hθ, hρ, hlt⟩
    dsimp only
    have hrat : 2 * (τ / (θ * τ)) = 2 / θ := by field_simp [hτ.ne', hθ.ne']
    rw [hrat]
    refine ⟨hτ, mul_pos hθ hτ, div_pos hρ hθ, lt_min ?_ ?_⟩
    · exact (div_lt_iff₀ hθ).mpr (lt_of_lt_of_le hlt (min_le_right _ _))
    · exact (div_lt_div_iff_of_pos_right hθ).mpr (lt_of_lt_of_le hlt (min_le_left _ _))

/-- **Convergence of Doubly Relaxed Chambolle–Pock** from any
lifted factor $C$ with $A A^* + C C^* = \gamma^{-2} I$ and $\gamma^2 = \sigma\theta\tau$. -/
theorem doublyRelaxedCP_convergence_of_lift {f : H₁ → EReal} {g : H₂ → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₂)
    (C : H₂ →L[ℝ] H₂) {τ σ θ ρ γ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hρ_lt : ρ < min 2 (2 * θ)) (hγ : 0 < γ) (hγ_eq : γ ^ 2 = σ * (θ * τ))
    (hCC : A ∘L A.adjoint + C ∘L C.adjoint = (γ⁻¹ ^ 2) • ContinuousLinearMap.id ℝ H₂)
    (x₀ : H₁) (z₀ : H₂)
    (hzer : ∃ xStar : H₁, ∃ zStar : H₂,
      -A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ H₁) f xStar ∧
      zStar ∈ TauCeti.subdifferential (innerₗ H₂) g (A xStar)) :
    ∃ xStar : H₁, ∃ zStar : H₂,
      -A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ H₁) f xStar ∧
      zStar ∈ TauCeti.subdifferential (innerₗ H₂) g (A xStar) ∧
      xStar ∈ argminSet (fun x ↦ f x + g (A x)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₁ (cpSeq f g A τ σ θ ρ x₀ z₀ k).1) atTop
        (𝓝 (toWeakSpace ℝ H₁ xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₂ (cpSeq f g A τ σ θ ρ x₀ z₀ k).2) atTop
        (𝓝 (toWeakSpace ℝ H₂ zStar)) := by
  let ATilde := TauCeti.subdifferential (innerₗ (CPState H₁ H₂)) (cpLiftedF f)
  let BTilde := cpLiftedOp g A C
  let η := θ * τ
  let y₀ : CPState H₁ H₂ := cpMk x₀ 0 - τ • (cpB A C).adjoint z₀
  have hη : 0 < η := mul_pos hθ hτ
  have hft := inGamma0_cpLiftedF (H₂ := H₂) hf
  have hmaxB := isMaximalMonotone_cpLiftedOp hg A C hγ hCC
  have hzer_lift : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd ATilde BTilde)).Nonempty := by
    obtain ⟨xS, zS, hfxS, hgzS⟩ := hzer
    exact ⟨cpMk xS 0, (mem_zeroSet_cpLifted_iff hf A C (cpMk xS 0)).mpr ⟨rfl, zS, hfxS, hgzS⟩⟩
  have huncond := convergesUnconditionally_subdifferential_maximalMonotone_of_mem_union
    (H := CPState H₁ H₂) (doublyRelaxedCP_param_mem_union_iff.mpr ⟨hτ, hθ, hρ, hρ_lt⟩)
  rcases huncond with ⟨-, -, -, huncond_all⟩
  obtain ⟨uStar, yStar, hfix, hweak⟩ :=
    huncond_all y₀ ATilde BTilde ⟨⟨cpLiftedF f, hft, rfl⟩, hmaxB⟩ hzer_lift
  rw [tendstoWeakTriple_iff] at hweak
  obtain ⟨hx1_weak, hx2_weak, hz_weak⟩ := hweak
  dsimp only [edrTripleSeq_def] at hx1_weak hx2_weak hz_weak
  have hmem_sub := (mem_extendedDRFix_iff_mem_sub
    (isMaximalMonotone_subdifferential_of_inGamma0 hft) hmaxB hτ hη).mp hfix
  rcases show τ⁻¹ • (uStar - yStar) ∈ BTilde uStar by
    simpa only [← smul_neg, neg_sub] using hmem_sub.2 with ⟨zStar, hzStar, hBw⟩
  have hA_mem : -(cpB A C).adjoint zStar ∈ ATilde uStar := by
    rw [← hBw, show -(τ⁻¹ • (uStar - yStar)) = τ⁻¹ • (yStar - uStar) by rw [← smul_neg, neg_sub]]
    exact hmem_sub.1
  have hu2 : uStar.snd = 0 := by
    have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ (CPState H₁ H₂)) hA_mem
    by_contra hne
    rw [cpLiftedF_def, VariationalAnalysis.charIndicator_of_notMem (by simp [hne]),
      EReal.add_top_of_ne_bot (hf.ne_bot uStar.fst)] at htop
    exact htop rfl
  have hgz : zStar ∈ TauCeti.subdifferential (innerₗ H₂) g (A uStar.fst) := by
    simpa [hu2] using hzStar
  have hfz : -A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ H₁) f uStar.fst := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hf.ne_bot uStar.fst,
      by simpa [cpLiftedF_def, hu2] using
        TauCeti.ne_top_of_mem_subdifferential (innerₗ (CPState H₁ H₂)) hA_mem, fun x ↦ ?_⟩
    have hle := ((TauCeti.mem_subdifferential_iff (innerₗ (CPState H₁ H₂))).mp hA_mem).2.2
      (cpMk x 0)
    have hin : innerₗ (CPState H₁ H₂) (cpMk x (0 : H₂) - uStar) (-(cpB A C).adjoint zStar) =
        innerₗ H₁ (x - uStar.fst) (-A.adjoint zStar) := by
      rw [innerₗ_apply_apply, innerₗ_apply_apply, WithLp.prod_inner_apply]
      simp [cpB_adjoint_apply, cpMk, hu2]
    simpa only [cpLiftedF_def, cpMk_fst, cpMk_snd, hu2, Set.mem_singleton_iff,
      VariationalAnalysis.charIndicator_of_mem, add_zero, hin] using hle
  have heq := cp_edr_equivalence hf hg A C hτ hσ hθ (ρ := ρ) hγ hγ_eq hCC x₀ z₀
  have hxb_weak : Tendsto
      (fun k ↦ toWeakSpace ℝ H₁ (cpXBar f A τ (cpSeq f g A τ σ θ ρ x₀ z₀ k).1
        (cpSeq f g A τ σ θ ρ x₀ z₀ k).2)) atTop (𝓝 (toWeakSpace ℝ H₁ uStar.fst)) := by
    have hcomp := cp_tendsto_toWeakSpace_comp (WithLp.fstL 2 ℝ H₁ H₂) hx1_weak
    exact hcomp.congr fun k ↦ by rw [(heq k).2.1]; rfl
  have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H₁ (cpSeq f g A τ σ θ ρ x₀ z₀ k).1) atTop
      (𝓝 (toWeakSpace ℝ H₁ uStar.fst)) :=
    cp_tendsto_toWeakSpace_of_affine_rel hρ (lt_of_lt_of_le hρ_lt (min_le_left _ _))
      (fun k ↦ by rw [cpSeq_succ, cpStep]; dsimp only; module) hxb_weak
  have hBB : ∀ z : H₂, cpB A C ((cpB A C).adjoint z) = (γ⁻¹ ^ 2) • z := fun z ↦ by
    have hcomp := congrArg (fun L : H₂ →L[ℝ] H₂ ↦ L z) (cpB_comp_adjoint A C)
    rw [hCC] at hcomp; exact hcomp
  have hz_eq_v : zStar = (γ ^ 2 / τ) • cpB A C (uStar - yStar) := by
    have hcomp := congrArg (fun z : H₂ ↦ (γ ^ 2) • z) (congrArg (cpB A C) hBw)
    rw [map_smul, hBB, smul_smul, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hγ.ne', one_pow, one_smul, ← div_eq_mul_inv] at hcomp
    exact hcomp.symm
  have hzb_eq : ∀ k : ℕ,
      cpZBar f g A τ σ θ (cpSeq f g A τ σ θ ρ x₀ z₀ k).1 (cpSeq f g A τ σ θ ρ x₀ z₀ k).2 =
        σ • cpB A C ((1 + η / τ) • edrX1Seq ATilde BTilde y₀ τ η (ρ / θ) k -
          (η / τ) • edrZSeq ATilde BTilde y₀ τ η (ρ / θ) k -
          edrX2Seq ATilde BTilde y₀ τ η (ρ / θ) k) := fun k ↦ by
    have hsub : (1 + η / τ) • edrX1Seq ATilde BTilde y₀ τ η (ρ / θ) k -
        (η / τ) • edrZSeq ATilde BTilde y₀ τ η (ρ / θ) k -
        edrX2Seq ATilde BTilde y₀ τ η (ρ / θ) k =
        η • (cpB A C).adjoint (cpZBar f g A τ σ θ (cpSeq f g A τ σ θ ρ x₀ z₀ k).1
          (cpSeq f g A τ σ θ ρ x₀ z₀ k).2) := by
      rw [(heq k).2.1, (heq k).2.2]; abel
    rw [hsub, map_smul, hBB, smul_smul, smul_smul,
      show σ * η * γ⁻¹ ^ 2 = 1 by dsimp only [η]; rw [← hγ_eq]; field_simp [hγ.ne', hθ.ne', hτ.ne'],
      one_smul]
  have hzb_weak : Tendsto
      (fun k ↦ toWeakSpace ℝ H₂ (cpZBar f g A τ σ θ (cpSeq f g A τ σ θ ρ x₀ z₀ k).1
        (cpSeq f g A τ σ θ ρ x₀ z₀ k).2)) atTop (𝓝 (toWeakSpace ℝ H₂ zStar)) := by
    have hlim_eq : σ • cpB A C ((1 + η / τ) • uStar - (η / τ) • yStar - uStar) = zStar := by
      rw [show (1 + η / τ) • uStar - (η / τ) • yStar - uStar = (η / τ) • (uStar - yStar) by
        module, map_smul, smul_smul,
        show σ * (η / τ) = γ ^ 2 / τ by dsimp only [η]; rw [hγ_eq]; field_simp [hτ.ne', hθ.ne'],
        ← hz_eq_v]
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx1_weak hx2_weak hz_weak ⊢
    intro φ
    have hcomb := ((hx1_weak (φ.comp (σ • cpB A C))).const_mul (1 + η / τ)).sub
      ((hz_weak (φ.comp (σ • cpB A C))).const_mul (η / τ))
    have hcomb2 := hcomb.sub (hx2_weak (φ.comp (σ • cpB A C)))
    have hfun : ∀ k,
        (1 + η / τ) * (φ.comp (σ • cpB A C)) (edrX1Seq ATilde BTilde y₀ τ (θ * τ) (ρ / θ) k) -
          (η / τ) * (φ.comp (σ • cpB A C)) (edrZSeq ATilde BTilde y₀ τ (θ * τ) (ρ / θ) k) -
          (φ.comp (σ • cpB A C)) (edrX2Seq ATilde BTilde y₀ τ (θ * τ) (ρ / θ) k) =
        φ (cpZBar f g A τ σ θ (cpSeq f g A τ σ θ ρ x₀ z₀ k).1
          (cpSeq f g A τ σ θ ρ x₀ z₀ k).2) := fun k ↦ by
      rw [hzb_eq k]; simp only [ContinuousLinearMap.comp_apply, smul_apply, map_sub, map_smul,
        smul_eq_mul]; ring
    have hlim' :
        (1 + η / τ) * (φ.comp (σ • cpB A C)) uStar -
          (η / τ) * (φ.comp (σ • cpB A C)) yStar - (φ.comp (σ • cpB A C)) uStar =
        φ zStar := by
      rw [← hlim_eq]; simp only [ContinuousLinearMap.comp_apply, smul_apply, map_sub, map_smul,
        smul_eq_mul]; ring
    exact hlim' ▸ hcomb2.congr hfun
  exact ⟨uStar.fst, zStar, hfz, hgz, mem_argminSet_comp_of_saddlePoint hf hg A hfz hgz, hx_weak,
    cp_tendsto_toWeakSpace_of_affine_rel hρ (lt_of_lt_of_le hρ_lt (min_le_left _ _))
      (fun k ↦ by rw [cpSeq_succ, cpStep]; dsimp only; module) hzb_weak⟩

end CPAlgorithm

section CPFiniteDimensional

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Convergence of Doubly Relaxed Chambolle–Pock on
finite-dimensional real Hilbert spaces**. -/
theorem doublyRelaxedCP_convergence [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {f : H₁ → EReal} {g : H₂ → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (A : H₁ →L[ℝ] H₂)
    {τ σ θ ρ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hρ_lt : ρ < min 2 (2 * θ)) (hstep : τ * σ * ‖A‖ ^ 2 ≤ 1 / θ)
    (x₀ : H₁) (z₀ : H₂)
    (hzer : ∃ xStar : H₁, ∃ zStar : H₂,
      -A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ H₁) f xStar ∧
      zStar ∈ TauCeti.subdifferential (innerₗ H₂) g (A xStar)) :
    ∃ xStar : H₁, ∃ zStar : H₂,
      -A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ H₁) f xStar ∧
      zStar ∈ TauCeti.subdifferential (innerₗ H₂) g (A xStar) ∧
      xStar ∈ argminSet (fun x ↦ f x + g (A x)) ∧
      Tendsto (fun k ↦ (cpSeq f g A τ σ θ ρ x₀ z₀ k).1) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ (cpSeq f g A τ σ θ ρ x₀ z₀ k).2) atTop (𝓝 zStar) := by
  let γ : ℝ := Real.sqrt (σ * (θ * τ))
  have hγ2 : γ ^ 2 = σ * (θ * τ) := Real.sq_sqrt (by positivity)
  have hγ : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  have hγA : γ * ‖A‖ ≤ 1 := by
    have hsq : (γ * ‖A‖) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, hγ2, one_pow, show σ * (θ * τ) * ‖A‖ ^ 2 = θ * (τ * σ * ‖A‖ ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_left hstep hθ.le).trans_eq (mul_one_div_cancel hθ.ne')
    exact le_of_sq_le_sq hsq zero_le_one
  obtain ⟨C, -, hCC⟩ := exists_cpLift_factor A hγ hγA
  obtain ⟨xStar, zStar, hfz, hgz, hmin, hx, hz⟩ :=
    doublyRelaxedCP_convergence_of_lift hf hg A C hτ hσ hθ hρ hρ_lt hγ hγ2 hCC x₀ z₀ hzer
  exact ⟨xStar, zStar, hfz, hgz, hmin,
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx,
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz⟩

/-- **Euclidean specialization ($\mathbb{R}^n \times \mathbb{R}^m$) of Doubly Relaxed
Chambolle–Pock convergence**. -/
theorem doublyRelaxedCP_convergence_euclidean {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {g : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {τ σ θ ρ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hρ_lt : ρ < min 2 (2 * θ)) (hstep : τ * σ * ‖A‖ ^ 2 ≤ 1 / θ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin m))
    (hzer : ∃ xStar : EuclideanSpace ℝ (Fin n), ∃ zStar : EuclideanSpace ℝ (Fin m),
      -A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ _) f xStar ∧
      zStar ∈ TauCeti.subdifferential (innerₗ _) g (A xStar)) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), ∃ zStar : EuclideanSpace ℝ (Fin m),
      -A.adjoint zStar ∈ TauCeti.subdifferential (innerₗ _) f xStar ∧
      zStar ∈ TauCeti.subdifferential (innerₗ _) g (A xStar) ∧
      xStar ∈ argminSet (fun x ↦ f x + g (A x)) ∧
      Tendsto (fun k ↦ (cpSeq f g A τ σ θ ρ x₀ z₀ k).1) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ (cpSeq f g A τ σ θ ρ x₀ z₀ k).2) atTop (𝓝 zStar) :=
  doublyRelaxedCP_convergence hf hg A hτ hσ hθ hρ hρ_lt hstep x₀ z₀ hzer

end CPFiniteDimensional

section CPTightness

/-- The $2 \times 2$ scalar transition matrix for Doubly Relaxed Chambolle–Pock on
$n = m = 1$, $A = 1$, $f = 0$, $g^\star = 0$ (`g = δ_{0}`). -/
@[expose] def cpTightnessMatrix (ρ τ σ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -(ρ * τ); ρ * σ, 1 - ρ * σ * τ * (1 + θ)]

/-- Definitional unfolding of `cpTightnessMatrix`. -/
theorem cpTightnessMatrix_def (ρ τ σ θ : ℝ) :
    cpTightnessMatrix ρ τ σ θ = !![1, -(ρ * τ); ρ * σ, 1 - ρ * σ * τ * (1 + θ)] := rfl

/-- On $\mathbb{R}$ with $f \equiv 0$, $g = \iota_{\{0\}}$ ($g^\star \equiv 0$),
and $A = \mathrm{id}$, one step of Doubly Relaxed Chambolle–Pock agrees with
`cpTightnessMatrix ρ τ σ θ`. -/
theorem cpStep_scalar_eq_tightnessMatrix {τ σ θ ρ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (x z : ℝ) :
    let xz' := cpStep (0 : ℝ → EReal) (VariationalAnalysis.charIndicator ({0} : Set ℝ))
      (ContinuousLinearMap.id ℝ ℝ) τ σ θ ρ (x, z)
    ![xz'.1, xz'.2] = cpTightnessMatrix ρ τ σ θ *ᵥ ![x, z] := by
  have hprox0 : ∀ {r : ℝ}, 0 < r → ∀ u : ℝ,
      VariationalAnalysis.proximalOp (0 : ℝ → EReal) (Real.toNNReal r) u = u :=
    fun {r} hr u ↦ by
      have hr_nn : Real.toNNReal r = ⟨r, hr.le⟩ := Subtype.ext (max_eq_left hr.le)
      have hpos : (0 : ℝ≥0) < ⟨r, hr.le⟩ := hr
      rw [hr_nn, eq_comm, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
        inGamma0_zero.isProperPotential inGamma0_zero.convex_epigraph
        inGamma0_zero.lowerSemicontinuous hpos, TauCeti.mem_subdifferential_iff]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ ↦ by simp⟩
  have hconj_ind : TauCeti.fenchelConjugate (innerₗ ℝ)
      (VariationalAnalysis.charIndicator ({0} : Set ℝ)) = 0 := by
    ext u; rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun w ↦ by
      by_cases hw : w = 0
      · subst hw; simp [VariationalAnalysis.charIndicator_of_mem]
      · rw [VariationalAnalysis.charIndicator_of_notMem (by simp [hw])]; simp [EReal.sub_top])
      ((le_iSup (fun w : ℝ ↦ (innerₗ ℝ w u : EReal) -
        VariationalAnalysis.charIndicator ({0} : Set ℝ) w) 0).trans' (by simp))
  dsimp only [cpStep, cpXBar, cpZBar]
  rw [hconj_ind, hprox0 hσ, hprox0 hτ]
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id]
  ext i; fin_cases i <;> simp [cpTightnessMatrix, Matrix.mulVec, dotProduct] <;> ring

/-- Lower eigenvalue `λ₋(ρ, ω, θ)` of `cpTightnessMatrix` where $\omega = \tau \sigma \|A\|^2$. -/
@[expose] noncomputable def cpLambdaMinus (ρ ω θ : ℝ) : ℝ :=
  1 - ρ * ω * (1 + θ) / 2 - (ρ * Real.sqrt ω / 2) * Real.sqrt (ω * (1 + θ) ^ 2 - 4)

/-- Definitional unfolding of `cpLambdaMinus`. -/
theorem cpLambdaMinus_def (ρ ω θ : ℝ) :
    cpLambdaMinus ρ ω θ =
      1 - ρ * ω * (1 + θ) / 2 - (ρ * Real.sqrt ω / 2) * Real.sqrt (ω * (1 + θ) ^ 2 - 4) := rfl

/-- Boundary identity $\lambda_-(\min\{2, 2\theta\}, 1/\theta, \theta) = -1$
for all $\theta > 0$. -/
theorem cpLambdaMinus_boundary {θ : ℝ} (hθ : 0 < θ) :
    cpLambdaMinus (min 2 (2 * θ)) (1 / θ) θ = -1 := by
  rw [cpLambdaMinus_def]
  have hdisc : (1 / θ) * (1 + θ) ^ 2 - 4 = (1 - θ) ^ 2 / θ := by field_simp [hθ.ne']; ring
  have hsq : Real.sqrt (1 / θ) * Real.sqrt ((1 - θ) ^ 2 / θ) = |1 - θ| / θ := by
    rw [← Real.sqrt_mul (by positivity), show (1 / θ) * ((1 - θ) ^ 2 / θ) =
      ((1 - θ) / θ) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hθ]
  have hmul : (min 2 (2 * θ) * Real.sqrt (1 / θ) / 2) * Real.sqrt ((1 - θ) ^ 2 / θ) =
      (min 2 (2 * θ) / 2) * (Real.sqrt (1 / θ) * Real.sqrt ((1 - θ) ^ 2 / θ)) := by ring
  rw [hdisc, hmul, hsq]
  rcases le_total θ 1 with hle | hge
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; field_simp [hθ.ne']; ring
  · rw [min_eq_left (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    field_simp [hθ.ne']; ring

/-- Strict antitonicity of `cpLambdaMinus` in $\rho$ on $\omega \ge 1/\theta > 0$. -/
theorem cpLambdaMinus_strictAnti_rho {θ ω ρ₁ ρ₂ : ℝ} (hθ : 0 < θ) (hω : 1 / θ ≤ ω)
    (hρ : ρ₁ < ρ₂) : cpLambdaMinus ρ₂ ω θ < cpLambdaMinus ρ₁ ω θ := by
  rw [cpLambdaMinus_def, cpLambdaMinus_def]
  have hω_pos : 0 < ω := lt_of_lt_of_le (one_div_pos.mpr hθ) hω
  have hpos_coeff : 0 < ω * (1 + θ) / 2 +
      (Real.sqrt ω / 2) * Real.sqrt (ω * (1 + θ) ^ 2 - 4) := by
    have h1 : 0 < ω * (1 + θ) / 2 := by positivity
    have h2 : 0 ≤ (Real.sqrt ω / 2) * Real.sqrt (ω * (1 + θ) ^ 2 - 4) := by positivity
    linarith
  nlinarith

/-- Strict antitonicity of `cpLambdaMinus` in $\omega \ge 1/\theta$ when $\rho > 0$. -/
theorem cpLambdaMinus_strictAnti_omega {θ ρ ω₁ ω₂ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (hω₁ : 1 / θ ≤ ω₁) (hω : ω₁ < ω₂) :
    cpLambdaMinus ρ ω₂ θ < cpLambdaMinus ρ ω₁ θ := by
  rw [cpLambdaMinus_def, cpLambdaMinus_def]
  have hω₁_pos : 0 < ω₁ := lt_of_lt_of_le (one_div_pos.mpr hθ) hω₁
  have h1 : 0 ≤ ω₁ * (1 + θ) ^ 2 - 4 := by
    have ha : 1 / θ * (1 + θ) ^ 2 - 4 = (1 - θ) ^ 2 / θ := by field_simp [hθ.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hω₁ (sq_nonneg (1 + θ)),
      show 0 ≤ (1 - θ) ^ 2 / θ from div_nonneg (sq_nonneg _) hθ.le]
  have h2 : ω₁ * (1 + θ) ^ 2 - 4 ≤ ω₂ * (1 + θ) ^ 2 - 4 := by nlinarith [sq_nonneg (1 + θ)]
  have hsqrt_le : Real.sqrt ω₁ * Real.sqrt (ω₁ * (1 + θ) ^ 2 - 4) ≤
      Real.sqrt ω₂ * Real.sqrt (ω₂ * (1 + θ) ^ 2 - 4) :=
    mul_le_mul (Real.sqrt_le_sqrt hω.le) (Real.sqrt_le_sqrt h2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hlin1 : ρ * ω₁ * (1 + θ) / 2 < ρ * ω₂ * (1 + θ) / 2 := by
    rw [div_lt_div_iff_of_pos_right two_pos]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hω hρ) (by positivity)
  have hlin2 : (ρ / 2) * (Real.sqrt ω₁ * Real.sqrt (ω₁ * (1 + θ) ^ 2 - 4)) ≤
      (ρ / 2) * (Real.sqrt ω₂ * Real.sqrt (ω₂ * (1 + θ) ^ 2 - 4)) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  linarith

/-- Explicit eigenvector relation for `cpTightnessMatrix`. -/
theorem cpTightnessMatrix_mulVec_eigenvector {ρ τ σ θ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hω : 1 / θ ≤ τ * σ) :
    let lam := cpLambdaMinus ρ (τ * σ) θ
    let v : Fin 2 → ℝ := ![1, (1 - lam) / (ρ * τ)]
    cpTightnessMatrix ρ τ σ θ *ᵥ v = lam • v := by
  intro lam v
  have hdisc : 0 ≤ τ * σ * (1 + θ) ^ 2 - 4 := by
    have ha : 1 / θ * (1 + θ) ^ 2 - 4 = (1 - θ) ^ 2 / θ := by field_simp [hθ.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hω (sq_nonneg (1 + θ)),
      show 0 ≤ (1 - θ) ^ 2 / θ from div_nonneg (sq_nonneg _) hθ.le]
  have hchar : lam ^ 2 - (2 - ρ * (τ * σ) * (1 + θ)) * lam +
      (1 - ρ * (τ * σ) * (1 + θ) + ρ ^ 2 * (τ * σ)) = 0 := by
    set s := ρ * (τ * σ) * (1 + θ) / 2
    set d := (ρ * Real.sqrt (τ * σ) / 2) * Real.sqrt (τ * σ * (1 + θ) ^ 2 - 4)
    have hd2 : d ^ 2 = s ^ 2 - ρ ^ 2 * (τ * σ) := by
      dsimp only [d, s]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (mul_pos hτ hσ).le, Real.sq_sqrt hdisc]; ring
    rw [show lam = 1 - s - d from rfl,
      show 2 - ρ * (τ * σ) * (1 + θ) = 2 - 2 * s by dsimp only [s]; ring,
      show 1 - ρ * (τ * σ) * (1 + θ) + ρ ^ 2 * (τ * σ) = 1 - 2 * s + ρ ^ 2 * (τ * σ) by
        dsimp only [s]; ring]
    linear_combination hd2
  ext i; fin_cases i <;>
    dsimp [cpTightnessMatrix, v, Matrix.mulVec, dotProduct] <;>
    rw [Fin.sum_univ_two]
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hρ.ne', hτ.ne']; ring
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hρ.ne', hτ.ne']; linarith

/-- **Tightness of Doubly Relaxed Chambolle–Pock parameter bounds**:
if $\rho > \min\{2, 2\theta\}$ (at $\omega = 1/\theta$) or $\omega > 1/\theta$ (at
$\rho = \min\{2, 2\theta\}$), then on the $1$-D benchmark $f \equiv 0$, $g = \iota_{\{0\}}$,
$A = \mathrm{id}$, `cpSeq` diverges for an explicit initial vector. -/
theorem exists_cpSeq_diverges_outside_bounds {τ σ θ ρ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hθ : 0 < θ) (hρ : 0 < ρ)
    (hbad : (τ * σ = 1 / θ ∧ min 2 (2 * θ) < ρ) ∨ (ρ = min 2 (2 * θ) ∧ 1 / θ < τ * σ)) :
    ∃ x₀ z₀ : ℝ, ¬ ∃ xStar : ℝ,
      Tendsto (fun k ↦ (cpSeq (0 : ℝ → EReal) (VariationalAnalysis.charIndicator ({0} : Set ℝ))
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ ρ x₀ z₀ k).1) atTop (𝓝 xStar) := by
  have hω : 1 / θ ≤ τ * σ := by
    rcases hbad with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1.symm.le
    · exact h2.le
  have hlam : cpLambdaMinus ρ (τ * σ) θ < -1 := by
    rcases hbad with ⟨h1, hgt⟩ | ⟨rfl, hgt⟩
    · rw [h1, ← cpLambdaMinus_boundary hθ]; exact cpLambdaMinus_strictAnti_rho hθ le_rfl hgt
    · rw [← cpLambdaMinus_boundary hθ]
      exact cpLambdaMinus_strictAnti_omega hθ (lt_min two_pos (by positivity)) le_rfl hgt
  let lam := cpLambdaMinus ρ (τ * σ) θ
  refine ⟨1, (1 - lam) / (ρ * τ), fun ⟨xStar, hxStar⟩ ↦ ?_⟩
  have hpow : ∀ k : ℕ,
      (cpSeq (0 : ℝ → EReal) (VariationalAnalysis.charIndicator ({0} : Set ℝ))
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ ρ 1 ((1 - lam) / (ρ * τ)) k).1 = lam ^ k ∧
      (cpSeq (0 : ℝ → EReal) (VariationalAnalysis.charIndicator ({0} : Set ℝ))
        (ContinuousLinearMap.id ℝ ℝ) τ σ θ ρ 1 ((1 - lam) / (ρ * τ)) k).2 =
        lam ^ k * ((1 - lam) / (ρ * τ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := cpStep_scalar_eq_tightnessMatrix (θ := θ) (ρ := ρ) hτ hσ
        (cpSeq (0 : ℝ → EReal) (VariationalAnalysis.charIndicator ({0} : Set ℝ))
          (ContinuousLinearMap.id ℝ ℝ) τ σ θ ρ 1 ((1 - lam) / (ρ * τ)) k).1
        (cpSeq (0 : ℝ → EReal) (VariationalAnalysis.charIndicator ({0} : Set ℝ))
          (ContinuousLinearMap.id ℝ ℝ) τ σ θ ρ 1 ((1 - lam) / (ρ * τ)) k).2
      have hvec : ![ (cpSeq (0 : ℝ → EReal) (VariationalAnalysis.charIndicator ({0} : Set ℝ))
          (ContinuousLinearMap.id ℝ ℝ) τ σ θ ρ 1 ((1 - lam) / (ρ * τ)) k).1,
          (cpSeq (0 : ℝ → EReal) (VariationalAnalysis.charIndicator ({0} : Set ℝ))
            (ContinuousLinearMap.id ℝ ℝ) τ σ θ ρ 1 ((1 - lam) / (ρ * τ)) k).2 ] =
          (lam ^ k) • ![1, (1 - lam) / (ρ * τ)] := by
        ext i; fin_cases i <;> simp [ih.1, ih.2]
      have heig := cpTightnessMatrix_mulVec_eigenvector hρ hτ hσ hθ hω
      change _ = lam • _ at heig
      rw [hvec, Matrix.mulVec_smul, heig, smul_smul, ← pow_succ] at hstep
      have h0 := congrFun hstep 0; have h1 := congrFun hstep 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
        mul_one] at h0 h1
      rw [cpSeq_succ]
      exact ⟨h0, h1⟩
  have hnorm : Tendsto (fun k : ℕ ↦ ‖lam ^ k‖) atTop atTop := by
    simp_rw [norm_pow]
    exact tendsto_pow_atTop_atTop_of_one_lt (by rw [Real.norm_eq_abs]; linarith [neg_le_abs lam])
  exact not_tendsto_nhds_of_tendsto_atTop hnorm ‖xStar‖
    (by simpa only [fun k ↦ (hpow k).1] using hxStar.norm)

end CPTightness

end DoublyRelaxedCP

end Papers.arxiv_2511_19637
end
