module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geivison Ribeiro, "Operator Ranges and
   Spaceability: Extending a Result of Kitson and Timoney", arXiv:2510.11332 (v2),
   https://arxiv.org/abs/2510.11332v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Papers.arxiv_2510_11332.OperatorSumSpace

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Proof-Step Counterexamples for Fréchet Operator-Sum Spaces

This module formalizes under standard Lean axioms two concrete Fréchet-space counterexamples
documenting proof-step adjustments relative to the manuscript text of Geivison Ribeiro,
*Operator Ranges and Spaceability: Extending a Result of Kitson and Timoney* (`arXiv:2510.11332v2`).

## Main declarations

- `Papers.arxiv_2510_11332.supCondition_counterexample`: concrete Fréchet counterexample on
  $X = \mathbb{R}^{\mathbb{N}} \times \ell^1(\mathbb{N})$, $Z_0 = \mathbb{R}^{\mathbb{N}}$, and
  $Z_{n + 1} = \mathbb{R}$ showing that imposing a uniform bound $\sup_r \rho_r(z) < \infty$ in
  the definition of $E$ can exclude single-coordinate vectors $e^{(0)}$, violate $S(D) = Y$, and
  render $(E, \mathcal{P})$ incomplete.
- `Papers.arxiv_2510_11332.intersectionClosed_counterexample`: concrete separable Banach/Fréchet
  counterexample on $X = \ell^1(\mathbb{N})$ with $S(E) = X$ closed and $Y = T_0(\ell^1)$ dense
  and non-closed, showing that for $C = \overline{(y + W_y) \cap T_0(\ell^1)}$ the intersection
  $C \cap T_0(\ell^1)$ need not be closed in $X$.

## Source correspondence

- `Kitson_open_problem.tex`, proof of `\label{thm:Frechet-KT}`
  (lines 240–286 and 303–319): `supCondition_counterexample` and
  `intersectionClosed_counterexample`.

## Formalization notes

- Proof of `\label{thm:Frechet-KT}`, lines 240–247, 264, and 285–286 (`arXiv:2510.11332v2`): in
  non-normable Fréchet domains such as $Z_0 = \mathbb{R}^{\mathbb{N}}$, the seminorms
  $\|\cdot\|_{0, m}$ on a single vector $u_0 \in Z_0$ can grow faster than $2^m$, so requiring a
  uniform bound $\sup_r \rho_r(z) < \infty$ rather than convergence of $\rho_r(z)$ for each
  $r \in \mathbb{N}$ excludes coordinate vectors, prevents $S(D) = Y$, and breaks completeness of
  $(E, \mathcal{P})$; see `supCondition_counterexample`.
- Proof of `\label{thm:Frechet-KT}`, lines 303–319 (`arXiv:2510.11332v2`): when
  $\widetilde{S}^{(N)}(W_N)$ is not closed in $\widetilde{X}$, the set
  $C_{N, j} \cap \widetilde{S}^{(N)}(W_N)$ is closed in the subspace topology of
  $\widetilde{S}^{(N)}(W_N)$ rather than in $\widetilde{X}$ itself; see
  `intersectionClosed_counterexample`.
-/

public section

namespace Papers.arxiv_2510_11332

open Filter Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### Counterexample 1: uniform `sup_r` condition in non-normable Fréchet domains -/

namespace SupConditionCounterexample

/-- Concrete Fréchet target space `X = (ℕ → ℝ) × ℓ¹(ℕ, ℝ)`. -/
abbrev SpaceX : Type := (ℕ → ℝ) × lp (fun _ : ℕ ↦ ℝ) 1

/-- Concrete Fréchet domain family with `Z 0 = (ℕ → ℝ)` and `Z (n + 1) = ℝ`. -/
abbrev SpaceZ : ℕ → Type | 0 => ℕ → ℝ | _ + 1 => ℝ

/-- Additive commutative group structure on `SpaceZ n`. -/
scoped instance instAddCommGroupSpaceZ : ∀ n : ℕ, AddCommGroup (SpaceZ n)
  | 0 => inferInstanceAs (AddCommGroup (ℕ → ℝ)) | _ + 1 => inferInstanceAs (AddCommGroup ℝ)
/-- Real module structure on `SpaceZ n`. -/
scoped instance instModuleSpaceZ : ∀ n : ℕ, Module ℝ (SpaceZ n)
  | 0 => inferInstanceAs (Module ℝ (ℕ → ℝ)) | _ + 1 => inferInstanceAs (Module ℝ ℝ)
/-- Uniform structure on `SpaceZ n`. -/
scoped instance instUniformSpaceSpaceZ : ∀ n : ℕ, UniformSpace (SpaceZ n)
  | 0 => inferInstanceAs (UniformSpace (ℕ → ℝ)) | _ + 1 => inferInstanceAs (UniformSpace ℝ)

/-- `SpaceX = (ℕ → ℝ) × ℓ¹(ℕ, ℝ)` is a Fréchet space over `ℝ`. -/
theorem isFrechetSpace_spaceX : IsFrechetSpace ℝ SpaceX :=
  let _ : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  let _ : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
  let _ : IsFrechetSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := IsFrechetSpace.of_normed
  IsFrechetSpace.prod

/-- Each domain `SpaceZ n` is a Fréchet space over `ℝ`. -/
theorem isFrechetSpace_spaceZ (n : ℕ) : IsFrechetSpace ℝ (SpaceZ n) := by
  cases n with
  | zero =>
    let _ : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
    exact IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
  | succ _ => exact IsFrechetSpace.of_normed

/-- Each domain `SpaceZ n` is nontrivial. -/
theorem nontrivial_spaceZ (n : ℕ) : Nontrivial (SpaceZ n) := by cases n <;> infer_instance

/-- Generating seminorm sequence on `SpaceX`: `pX 0 (u, w) = ‖w‖` and `pX (k + 1) (u, w) = |u k|`.
-/
noncomputable def pX : ℕ → Seminorm ℝ SpaceX
  | 0 => (normSeminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).comp
      (LinearMap.snd ℝ (ℕ → ℝ) (lp (fun _ : ℕ ↦ ℝ) 1))
  | k + 1 => (normSeminorm ℝ ℝ).comp ((LinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) k).comp
      (LinearMap.fst ℝ (ℕ → ℝ) (lp (fun _ : ℕ ↦ ℝ) 1)))

@[simp, grind =] theorem pX_zero_apply (x : SpaceX) : pX 0 x = ‖x.2‖ := by simp [pX]
@[simp, grind =] theorem pX_succ_apply (k : ℕ) (x : SpaceX) : pX (k + 1) x = |x.1 k| := by
  simp [pX]

/-- `pX` generates the product topology of `SpaceX`. -/
theorem withSeminorms_pX : WithSeminorms pX := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]; refine le_antisymm (le_iInf fun k ↦ ?_) ?_
  · rw [← Filter.tendsto_iff_comap]; cases k with
    | zero => exact (continuous_norm.comp continuous_snd).tendsto' 0 0 (by simp)
    | succ m =>
      exact (continuous_abs.comp ((continuous_apply m).comp continuous_fst)).tendsto' 0 0 (by simp)
  · rw [nhds_prod_eq, Filter.prod_eq_inf]; refine le_inf ?_ ((iInf_le _ 0).trans ?_)
    · change ⨅ i, Filter.comap (pX i) (𝓝 0) ≤ Filter.comap Prod.fst (𝓝 (0 : ℕ → ℝ))
      rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp
        (OperatorSumSpace.withSeminorms_piCoordSeminorm ℝ), Filter.comap_iInf]
      refine le_iInf fun m ↦ (iInf_le _ (m + 1)).trans ?_; rw [Filter.comap_comap]; rfl
    · change Filter.comap (pX 0) (𝓝 0) ≤ Filter.comap Prod.snd (𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 1))
      rw [← comap_norm_nhds_zero (E := lp (fun _ : ℕ ↦ ℝ) 1), Filter.comap_comap]; rfl

/-- Generating seminorm sequences on `SpaceZ n`: `pZ 0 m u = |u m|` and `pZ (n + 1) m c = |c|`. -/
noncomputable def pZ : ∀ n : ℕ, ℕ → Seminorm ℝ (SpaceZ n)
  | 0 => OperatorSumSpace.piCoordSeminorm ℝ | _ + 1 => fun _ ↦ normSeminorm ℝ ℝ

/-- `pZ n` generates the topology of `SpaceZ n` for every `n : ℕ`. -/
theorem withSeminorms_pZ : ∀ n : ℕ, WithSeminorms (pZ n)
  | 0 => OperatorSumSpace.withSeminorms_piCoordSeminorm ℝ
  | _ + 1 => by
    change WithSeminorms (fun _ : ℕ ↦ normSeminorm ℝ ℝ)
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, iInf_const, coe_normSeminorm,
      comap_norm_nhds_zero]

/-- Operators `opT 0 u = (u, 0)` and `opT (n + 1) c = (0, lp.single 1 n c)`. -/
noncomputable def opT : ∀ n : ℕ, SpaceZ n →L[ℝ] SpaceX
  | 0 => ContinuousLinearMap.inl ℝ (ℕ → ℝ) (lp (fun _ : ℕ ↦ ℝ) 1)
  | n + 1 => (ContinuousLinearMap.inr ℝ (ℕ → ℝ) (lp (fun _ : ℕ ↦ ℝ) 1)).comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (lp.single 1 n (1 : ℝ)))

private lemma opT_zero_apply (u : SpaceZ 0) : opT 0 u = (u, 0) := rfl

private lemma opT_succ_apply (n : ℕ) (c : SpaceZ (n + 1)) :
    opT (n + 1) c = (0, lp.single 1 n c) := by
  refine Prod.ext rfl (lp.ext (funext fun k ↦ ?_))
  change c * (lp.single 1 n (1 : ℝ) : ℕ → ℝ) k = (lp.single 1 n c : ℕ → ℝ) k
  simp only [lp.coeFn_single]
  rcases eq_or_ne k n with rfl | h <;> simp [*]

/-- The `r`-th weighted domain series `ρ_r(z)` on `∀ n, SpaceZ n`. -/
noncomputable def rhoSeq (r : ℕ) (z : ∀ n : ℕ, SpaceZ n) : ℝ :=
  ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n)

/-- The `k`-th operator-image series `τ_k(z)` on `∀ n, SpaceZ n`. -/
noncomputable def tauSeq (k : ℕ) (z : ∀ n : ℕ, SpaceZ n) : ℝ := ∑' n : ℕ, pX k (opT n (z n))

/-- The manuscript's uniform-`sup_r` sequence set inside `∀ n, SpaceZ n`. -/
def uniformSupSet : Set (∀ n : ℕ, SpaceZ n) :=
  {z | (∀ k : ℕ, Summable (fun n : ℕ ↦ pX k (opT n (z n)))) ∧
    (∀ r : ℕ, Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
      ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n))) ∧
    BddAbove (Set.range fun r : ℕ ↦ rhoSeq r z)}

/-- Definitional unfolding of `uniformSupSet`. -/
theorem uniformSupSet_def :
    uniformSupSet = {z | (∀ k : ℕ, Summable (fun n : ℕ ↦ pX k (opT n (z n)))) ∧
      (∀ r : ℕ, Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
        ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n))) ∧
      BddAbove (Set.range fun r : ℕ ↦ rhoSeq r z)} := by
  dsimp [uniformSupSet]

@[simp, grind =]
theorem mem_uniformSupSet_iff {z : ∀ n : ℕ, SpaceZ n} :
    z ∈ uniformSupSet ↔ (∀ k : ℕ, Summable (fun n : ℕ ↦ pX k (opT n (z n)))) ∧
      (∀ r : ℕ, Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
        ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n))) ∧
      BddAbove (Set.range fun r : ℕ ↦ rhoSeq r z) := by
  dsimp [uniformSupSet]; rfl

/-- Rapidly growing vector `u₀ m = 2 ^ (m + 1)` in `SpaceZ 0 = (ℕ → ℝ)`. -/
def u₀ : SpaceZ 0 := fun m : ℕ ↦ (2 : ℝ) ^ (m + 1)

/-- Single-coordinate vector `e₀ = Pi.single 0 u₀` in `∀ n, SpaceZ n`. -/
noncomputable def e₀ : ∀ n : ℕ, SpaceZ n := Pi.single 0 u₀

/-- Truncated sequence `z^{(s)} = Pi.single 0 (fun m ↦ if m < s then 2 ^ (m + 1) else 0)`. -/
noncomputable def truncSeq (s : ℕ) : ∀ n : ℕ, SpaceZ n :=
  Pi.single 0 (fun m : ℕ ↦ if m < s then (2 : ℝ) ^ (m + 1) else 0)

private lemma rhoSeq_single_zero (r : ℕ) (v : SpaceZ 0) :
    rhoSeq r (Pi.single 0 v) =
      (2 : ℝ)⁻¹ * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * |v m| := by
  rw [rhoSeq, tsum_eq_single 0]
  · simp only [zero_add, pow_one, Pi.single_eq_same]; rfl
  · intro n hn; cases n with | zero => exact absurd rfl hn | succ j => simp

private lemma tauSeq_single_zero (k : ℕ) (v : SpaceZ 0) :
    tauSeq k (Pi.single 0 v) = match k with | 0 => 0 | m + 1 => |v m| := by
  rw [tauSeq, tsum_eq_single 0]
  · cases k <;> simp [opT]
  · intro n hn; cases n with | zero => exact absurd rfl hn | succ j => simp

private lemma pi_single_zero_sub (v w : SpaceZ 0) :
    (Pi.single 0 v : ∀ n, SpaceZ n) - Pi.single 0 w = Pi.single 0 (v - w) := by
  ext n; cases n with | zero => rfl | succ j => simp

/-- `Submodule.span ℝ (⋃ n, Set.range (opT n))` is not closed in `SpaceX`. -/
theorem not_isClosed_span_range :
    ¬ IsClosed ((Submodule.span ℝ (⋃ n : ℕ, Set.range (opT n)) : Submodule ℝ SpaceX) :
      Set SpaceX) := by
  intro hClosed
  set Y : Submodule ℝ SpaceX := Submodule.span ℝ (⋃ n : ℕ, Set.range (opT n))
  let F : Submodule ℝ SpaceX :=
    { carrier := {x | ∃ N : ℕ, ∀ n > N, x.2 n = 0}
      zero_mem' := by exact ⟨0, fun _ _ ↦ rfl⟩
      add_mem' := by
        rintro a b ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩; exact ⟨max N₁ N₂, fun n hn ↦ by
          change a.2 n + b.2 n = 0
          rw [hN₁ n ((le_max_left N₁ N₂).trans_lt hn),
            hN₂ n ((le_max_right N₁ N₂).trans_lt hn), add_zero]⟩
      smul_mem' := by
        rintro c a ⟨N, hN⟩; exact ⟨N, fun n hn ↦ by change c * a.2 n = 0; rw [hN n hn, mul_zero]⟩ }
  have hle : Y ≤ F := Submodule.span_le.mpr fun x hx ↦ by
    obtain ⟨n, u, rfl⟩ := Set.mem_iUnion.mp hx
    cases n with
    | zero => exact ⟨0, fun _ _ ↦ rfl⟩
    | succ j =>
      refine ⟨j, fun m hm ↦ ?_⟩
      rw [opT_succ_apply]; exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 j u hm.ne'
  have hmemℓp : Memℓp (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) 1 := by
    rw [memℓp_gen_iff zero_lt_one]
    refine (summable_geometric_two.mul_left (2 : ℝ)⁻¹).congr fun n ↦ ?_
    rw [one_div, ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (by positivity), pow_succ']
  let wStar : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1), hmemℓp⟩
  have hsum : HasSum (fun n : ℕ ↦ opT (n + 1) (wStar n)) ((0 : ℕ → ℝ), wStar) :=
    ((ContinuousLinearMap.inr ℝ (ℕ → ℝ) (lp (fun _ : ℕ ↦ ℝ) 1)).hasSum
      (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) wStar)).congr_fun fun n ↦
        opT_succ_apply n (wStar n)
  have hw_mem : ((0 : ℕ → ℝ), wStar) ∈ Y :=
    hClosed.mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun s ↦
      Submodule.sum_mem Y fun n _ ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨n + 1, _, rfl⟩))
  obtain ⟨N, hN⟩ := hle hw_mem
  exact (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (N + 2)).ne' (hN (N + 1) (Nat.lt_succ_self N))

/-- Exact evaluation `rhoSeq r e₀ = (r + 1 : ℝ) / 2`. -/
theorem rhoSeq_e₀ (r : ℕ) : rhoSeq r e₀ = (r + 1 : ℝ) / 2 := by
  rw [e₀, rhoSeq_single_zero]
  have hterm : ∀ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) * |u₀ m| = 1 := fun m ↦ by
    rw [u₀, abs_of_pos (by positivity), ← mul_pow]; norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one]
  ring

/-- `u₀ ≠ 0` and `rhoSeq r e₀` is unbounded in `r : ℕ`. -/
theorem not_bddAbove_rhoSeq_e₀ :
    u₀ ≠ 0 ∧ ¬ BddAbove (Set.range fun r : ℕ ↦ rhoSeq r e₀) := by
  refine ⟨fun h ↦ by have h0 := congr_fun h 0; norm_num [u₀] at h0, fun ⟨M, hM⟩ ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * M)
  have hle : (r + 1 : ℝ) / 2 ≤ M := rhoSeq_e₀ r ▸ hM ⟨r, rfl⟩
  linarith

/-- `opT 0 u₀ ∈ Y`, yet has no finitely supported preimage satisfying `sup_r ρ_r(z) < ∞`. -/
theorem no_finSupp_preimage_with_sup_bound :
    opT 0 u₀ ∈ Submodule.span ℝ (⋃ n : ℕ, Set.range (opT n)) ∧
      ¬ ∃ z : ∀ n : ℕ, SpaceZ n, (∃ N : ℕ, ∀ n > N, z n = 0) ∧
        BddAbove (Set.range fun r : ℕ ↦ rhoSeq r z) ∧
        (∑' n : ℕ, opT n (z n)) = opT 0 u₀ := by
  refine ⟨Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, u₀, rfl⟩), ?_⟩
  rintro ⟨z, ⟨N, hN⟩, ⟨M, hM⟩, hsum⟩
  have htsum : (∑' n : ℕ, opT n (z n)) = ∑ n ∈ Finset.range (N + 1), opT n (z n) :=
    tsum_eq_sum fun n hn ↦ by
      simp [hN n (Nat.lt_of_not_ge (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn))]
  have hfst_sum : ∀ m : ℕ, (∑ k ∈ Finset.range m, opT (k + 1) (z (k + 1))).1 = 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.sum_range_succ, Prod.fst_add, ih, opT_succ_apply, add_zero]
  have hz0 : z 0 = u₀ := by
    have h1 := congr_arg Prod.fst hsum
    rwa [htsum, Finset.sum_range_succ', Prod.fst_add, hfst_sum N, opT_zero_apply, zero_add] at h1
  refine not_bddAbove_rhoSeq_e₀.2 ⟨M, ?_⟩
  rintro _ ⟨r, rfl⟩; refine le_trans ?_ (hM ⟨r, rfl⟩)
  change rhoSeq r e₀ ≤ rhoSeq r z; rw [e₀, rhoSeq_single_zero, rhoSeq]
  have hsumm : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
      ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n)) :=
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ by
      simp [hN n (Nat.lt_of_not_ge (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn))]
  have hle0 := hsumm.le_tsum 0 fun n _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (apply_nonneg _ _))
  rw [hz0, zero_add, pow_one] at hle0; exact hle0

/-- Properties of `truncSeq`: each `truncSeq s` belongs to `uniformSupSet`, converges to `e₀` in
every fixed `rhoSeq r` and `tauSeq k` (and is Cauchy for all `tauSeq k, rhoSeq r`), while
`rhoSeq r (truncSeq s - e₀)` is unbounded in `r` for every `s : ℕ`. -/
theorem truncSeq_properties :
    (∀ s : ℕ, truncSeq s ∈ uniformSupSet) ∧
    (∀ r : ℕ, Tendsto (fun s : ℕ ↦ rhoSeq r (truncSeq s - e₀)) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun s : ℕ ↦ tauSeq k (truncSeq s - e₀)) atTop (𝓝 0)) ∧
    (∀ k : ℕ, ∀ s ≥ k, ∀ t ≥ k, tauSeq k (truncSeq s - truncSeq t) = 0) ∧
    (∀ r : ℕ, ∀ s > r, ∀ t > r, rhoSeq r (truncSeq s - truncSeq t) = 0) ∧
    (∀ s : ℕ, ¬ BddAbove (Set.range fun r : ℕ ↦ rhoSeq r (truncSeq s - e₀))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨fun k ↦ summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [truncSeq, Pi.single_eq_of_ne (by simpa using hn : n ≠ 0)],
      fun r ↦ summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [truncSeq, Pi.single_eq_of_ne (by simpa using hn : n ≠ 0)], ⟨(s : ℝ) / 2, ?_⟩⟩
    rintro _ ⟨r, rfl⟩; change rhoSeq r (truncSeq s) ≤ (s : ℝ) / 2
    rw [truncSeq, rhoSeq_single_zero]
    have hsum_le : ∑ m ∈ Finset.range (r + 1),
        (2 : ℝ)⁻¹ ^ (m + 1) * |if m < s then (2 : ℝ) ^ (m + 1) else 0| ≤ (s : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun m ↦ m < s)]
      have hzero : ∑ m ∈ (Finset.range (r + 1)).filter (fun m ↦ ¬ m < s),
          (2 : ℝ)⁻¹ ^ (m + 1) * |if m < s then (2 : ℝ) ^ (m + 1) else 0| = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2]
      have hone : ∑ m ∈ (Finset.range (r + 1)).filter (fun m ↦ m < s),
          (2 : ℝ)⁻¹ ^ (m + 1) * |if m < s then (2 : ℝ) ^ (m + 1) else 0| =
          ∑ _m ∈ (Finset.range (r + 1)).filter (fun m ↦ m < s), (1 : ℝ) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hm).2 h,
            abs_of_pos (by positivity), ← mul_pow]; norm_num
      rw [hzero, add_zero, hone]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
        fun _ _ _ ↦ zero_le_one).trans (by simp)
    linarith
  · intro r; refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop r] with s hs
    rw [truncSeq, e₀, pi_single_zero_sub, rhoSeq_single_zero]
    have hzero : ∑ m ∈ Finset.range (r + 1),
        (2 : ℝ)⁻¹ ^ (m + 1) * |((fun j ↦ if j < s then (2 : ℝ) ^ (j + 1) else 0) - u₀) m| = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp [u₀, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans_lt hs]
    rw [hzero, mul_zero]
  · intro k; refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop k] with s hs
    rw [truncSeq, e₀, pi_single_zero_sub, tauSeq_single_zero]
    cases k with | zero => rfl | succ m => simp [u₀, Nat.lt_of_succ_le hs]
  · intro k s hs t ht; rw [truncSeq, truncSeq, pi_single_zero_sub, tauSeq_single_zero]
    cases k with | zero => rfl | succ m => simp [Nat.lt_of_succ_le hs, Nat.lt_of_succ_le ht]
  · intro r s hs t ht; rw [truncSeq, truncSeq, pi_single_zero_sub, rhoSeq_single_zero]
    have hzero : ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) *
        |((fun j ↦ if j < s then (2 : ℝ) ^ (j + 1) else 0) -
          (fun j ↦ if j < t then (2 : ℝ) ^ (j + 1) else 0)) m| = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hmr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp [hmr.trans_lt hs, hmr.trans_lt ht]
    rw [hzero, mul_zero]
  · intro s ⟨M, hM⟩
    have hM0 : 0 ≤ M := by
      refine le_trans ?_ (hM ⟨0, rfl⟩); change 0 ≤ rhoSeq 0 (truncSeq s - e₀)
      rw [truncSeq, e₀, pi_single_zero_sub, rhoSeq_single_zero]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
    obtain ⟨r, hr⟩ := exists_nat_gt (2 * M + s)
    have hrs : s ≤ r := by exact_mod_cast (show (s : ℝ) < r by linarith).le
    have hlen : s + (r + 1 - s) = r + 1 := by omega
    have hleM : rhoSeq r (truncSeq s - e₀) ≤ M := hM ⟨r, rfl⟩
    rw [truncSeq, e₀, pi_single_zero_sub, rhoSeq_single_zero, ← hlen, Finset.sum_range_add] at hleM
    have hfirst : ∑ m ∈ Finset.range s, (2 : ℝ)⁻¹ ^ (m + 1) *
        |((fun j ↦ if j < s then (2 : ℝ) ^ (j + 1) else 0) - u₀) m| = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [u₀, Finset.mem_range.mp hm]
    have hsecond : ∑ k ∈ Finset.range (r + 1 - s), (2 : ℝ)⁻¹ ^ (s + k + 1) *
        |((fun j ↦ if j < s then (2 : ℝ) ^ (j + 1) else 0) - u₀) (s + k)| =
        ((r + 1 - s : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.range (r + 1 - s), (2 : ℝ)⁻¹ ^ (s + k + 1) *
            |((fun j ↦ if j < s then (2 : ℝ) ^ (j + 1) else 0) - u₀) (s + k)|
          = ∑ _k ∈ Finset.range (r + 1 - s), (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ by
            have hnot : ¬ s + k < s := by omega
            change (2 : ℝ)⁻¹ ^ (s + k + 1) *
              |(if s + k < s then (2 : ℝ) ^ (s + k + 1) else 0) - u₀ (s + k)| = 1
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_sub, abs_neg, u₀,
              abs_of_pos (by positivity), ← mul_pow]; norm_num
        _ = ((r + 1 - s : ℕ) : ℝ) := by simp
    rw [hfirst, zero_add, hsecond, Nat.cast_sub (Nat.le_succ_of_le hrs)] at hleM
    push_cast at hleM; linarith

end SupConditionCounterexample

open SupConditionCounterexample in
open scoped SupConditionCounterexample in
/-- Combined counterexample showing that on `X = (ℕ → ℝ) × ℓ¹(ℕ, ℝ)` with `Z 0 = (ℕ → ℝ)` and
`Z (n + 1) = ℝ`, imposing `sup_r ρ_r(z) < ∞` excludes `e₀`, breaks `S(D) = Y`, and breaks
completeness of `(E, P)`. -/
theorem supCondition_counterexample :
    IsFrechetSpace ℝ SpaceX ∧ (∀ n : ℕ, IsFrechetSpace ℝ (SpaceZ n)) ∧
    (∀ n : ℕ, Nontrivial (SpaceZ n)) ∧
    ¬ IsClosed ((Submodule.span ℝ (⋃ n : ℕ, Set.range (opT n)) :
      Submodule ℝ SpaceX) : Set SpaceX) ∧
    u₀ ≠ 0 ∧ (∀ r : ℕ, rhoSeq r e₀ = (r + 1 : ℝ) / 2) ∧ e₀ ∉ uniformSupSet ∧
    ¬ BddAbove (Set.range fun r : ℕ ↦ rhoSeq r e₀) ∧
    (opT 0 u₀ ∈ Submodule.span ℝ (⋃ n : ℕ, Set.range (opT n)) ∧
      ¬ ∃ z : ∀ n : ℕ, SpaceZ n, (∃ N : ℕ, ∀ n > N, z n = 0) ∧
        BddAbove (Set.range fun r : ℕ ↦ rhoSeq r z) ∧ (∑' n : ℕ, opT n (z n)) = opT 0 u₀) ∧
    (∀ s : ℕ, truncSeq s ∈ uniformSupSet) ∧
    (∀ r : ℕ, Tendsto (fun s : ℕ ↦ rhoSeq r (truncSeq s - e₀)) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun s : ℕ ↦ tauSeq k (truncSeq s - e₀)) atTop (𝓝 0)) ∧
    (∀ s : ℕ, ¬ BddAbove (Set.range fun r : ℕ ↦ rhoSeq r (truncSeq s - e₀))) :=
  ⟨isFrechetSpace_spaceX, isFrechetSpace_spaceZ, nontrivial_spaceZ, not_isClosed_span_range,
    not_bddAbove_rhoSeq_e₀.1, rhoSeq_e₀, fun h ↦ not_bddAbove_rhoSeq_e₀.2 h.2.2,
    not_bddAbove_rhoSeq_e₀.2, no_finSupp_preimage_with_sup_bound, truncSeq_properties.1,
    truncSeq_properties.2.1, truncSeq_properties.2.2.1, truncSeq_properties.2.2.2.2.2⟩

/-! ### Counterexample 2: non-closedness of `C ∩ range(T 0)` in `X` -/

namespace IntersectionClosedCounterexample

/-- Separable Banach/Fréchet target space `X = ℓ¹(ℕ, ℝ)`. -/
abbrev SpaceX : Type := lp (fun _ : ℕ ↦ ℝ) 1

/-- Banach/Fréchet domain family `Z 0 = ℓ¹(ℕ, ℝ)` and `Z (n + 1) = ℝ`. -/
abbrev SpaceZ : ℕ → Type | 0 => lp (fun _ : ℕ ↦ ℝ) 1 | _ + 1 => ℝ

/-- Normed additive commutative group structure on `SpaceZ n`. -/
noncomputable scoped instance instNormedAddCommGroupSpaceZ : ∀ n : ℕ, NormedAddCommGroup (SpaceZ n)
  | 0 => inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℕ ↦ ℝ) 1))
  | _ + 1 => inferInstanceAs (NormedAddCommGroup ℝ)
/-- Real normed space structure on `SpaceZ n`. -/
noncomputable scoped instance instNormedSpaceSpaceZ : ∀ n : ℕ, NormedSpace ℝ (SpaceZ n)
  | 0 => inferInstanceAs (NormedSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
  | _ + 1 => inferInstanceAs (NormedSpace ℝ ℝ)

/-- Each domain `SpaceZ n` is complete. -/
theorem completeSpace_spaceZ (n : ℕ) : CompleteSpace (SpaceZ n) := by cases n <;> infer_instance

/-- `SpaceX = ℓ¹(ℕ, ℝ)` is a Fréchet space over `ℝ`. -/
theorem isFrechetSpace_spaceX : IsFrechetSpace ℝ SpaceX := IsFrechetSpace.of_normed

/-- Each domain `SpaceZ n` is a Fréchet space over `ℝ`. -/
theorem isFrechetSpace_spaceZ (n : ℕ) : IsFrechetSpace ℝ (SpaceZ n) := by
  have : CompleteSpace (SpaceZ n) := completeSpace_spaceZ n
  exact IsFrechetSpace.of_normed

/-- `SpaceX = ℓ¹(ℕ, ℝ)` is separable. -/
theorem separableSpace_spaceX : TopologicalSpace.SeparableSpace SpaceX :=
  lp.separableSpace (by simp : (1 : ℝ≥0∞) ≠ ⊤)

/-- Constant norm-seminorm sequence on `SpaceX`. -/
noncomputable def pX : ℕ → Seminorm ℝ SpaceX := fun _ ↦ normSeminorm ℝ SpaceX

/-- `pX` generates the norm topology of `SpaceX`. -/
theorem withSeminorms_pX : WithSeminorms pX := by
  change WithSeminorms (fun _ : ℕ ↦ normSeminorm ℝ SpaceX)
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, iInf_const, coe_normSeminorm,
    comap_norm_nhds_zero]

/-- Constant norm-seminorm sequence on each `SpaceZ n`. -/
noncomputable def pZ (n : ℕ) : ℕ → Seminorm ℝ (SpaceZ n) := fun _ ↦ normSeminorm ℝ (SpaceZ n)

/-- `pZ n` generates the norm topology of `SpaceZ n` for every `n : ℕ`. -/
theorem withSeminorms_pZ (n : ℕ) : WithSeminorms (pZ n) := by
  change WithSeminorms (fun _ : ℕ ↦ normSeminorm ℝ (SpaceZ n))
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, iInf_const, coe_normSeminorm,
    comap_norm_nhds_zero]

private lemma memℓp_diagDiv (a : SpaceX) : Memℓp (fun k : ℕ ↦ a k / (k + 1 : ℝ)) 1 := by
  refine (lp.memℓp a).mono' fun k ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
  exact div_le_self (abs_nonneg (a k)) (by linarith)

/-- Diagonal multiplier `diagOp : ℓ¹(ℕ, ℝ) →L[ℝ] ℓ¹(ℕ, ℝ)` with `(diagOp a) k = a k / (k + 1)`.
-/
noncomputable def diagOp : SpaceX →L[ℝ] SpaceX :=
  ({ toFun := fun a ↦ ⟨fun k ↦ a k / (k + 1 : ℝ), by exact memℓp_diagDiv a⟩
     map_add' := fun a b ↦ lp.ext (funext fun k ↦ add_div (a k) (b k) (k + 1 : ℝ))
     map_smul' := fun c a ↦ lp.ext (funext fun k ↦ mul_div_assoc c (a k) (k + 1 : ℝ)) } :
    SpaceX →ₗ[ℝ] SpaceX).mkContinuous 1 fun a ↦ by
      rw [one_mul]; refine lp.norm_mono (by simp : (1 : ℝ≥0∞) ≠ 0) fun k ↦ ?_
      change |a k / ((k : ℝ) + 1)| ≤ |a k|
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
      exact div_le_self (abs_nonneg (a k)) (by linarith)

@[simp, grind =]
theorem diagOp_apply (a : SpaceX) (k : ℕ) : diagOp a k = a k / (k + 1 : ℝ) := by
  dsimp [diagOp]

/-- Operator family `opT 0 = diagOp` and `opT (n + 1) c = lp.single 1 n c`. -/
noncomputable def opT : ∀ n : ℕ, SpaceZ n →L[ℝ] SpaceX
  | 0 => diagOp | n + 1 => (ContinuousLinearMap.id ℝ ℝ).smulRight (lp.single 1 n (1 : ℝ))

@[simp, grind =] theorem opT_zero : opT 0 = diagOp := by dsimp [opT]

private lemma opT_succ_apply (n : ℕ) (c : ℝ) : opT (n + 1) c = lp.single 1 n c := by
  refine lp.ext (funext fun k ↦ ?_)
  change c * (lp.single 1 n (1 : ℝ) : ℕ → ℝ) k = (lp.single 1 n c : ℕ → ℝ) k
  simp only [lp.coeFn_single]; rcases eq_or_ne k n with rfl | h <;> simp [*]

/-- `x ∈ Set.range (opT 0)` if and only if `k ↦ |(k + 1) * x k|` is summable. -/
theorem mem_range_opT_zero_iff {x : SpaceX} :
    x ∈ Set.range (opT 0) ↔ Summable (fun k : ℕ ↦ |(k + 1 : ℝ) * x k|) := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · subst ha; refine (lp.hasSum_norm_one a).summable.congr fun k ↦ ?_
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [opT_zero, diagOp_apply, mul_div_cancel₀ _ hk]; rfl
  · have hmem : Memℓp (fun k : ℕ ↦ (k + 1 : ℝ) * x k) 1 := by
      rw [memℓp_gen_iff zero_lt_one]
      simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hsum
    refine ⟨⟨fun k ↦ (k + 1 : ℝ) * x k, hmem⟩, lp.ext (funext fun k ↦ ?_)⟩
    exact mul_div_cancel_left₀ (x k) (by positivity)

/-- `Submodule.span ℝ (⋃ n, Set.range (opT n))` equals `LinearMap.range (opT 0).toLinearMap`. -/
theorem span_iUnion_range_eq_range_opT_zero :
    Submodule.span ℝ (⋃ n : ℕ, Set.range (opT n)) = LinearMap.range (opT 0).toLinearMap := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦
    Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, hx⟩)
  intro x hx; obtain ⟨n, u, rfl⟩ := Set.mem_iUnion.mp hx
  cases n with
  | zero => exact ⟨u, rfl⟩
  | succ j =>
    refine ⟨lp.single 1 j ((j + 1 : ℝ) * u), lp.ext (funext fun k ↦ ?_)⟩
    change diagOp (lp.single 1 j ((j + 1 : ℝ) * u)) k = (opT (j + 1) u) k
    rw [diagOp_apply, opT_succ_apply]; simp only [lp.coeFn_single]
    rcases eq_or_ne k j with rfl | h
    · simp [mul_div_cancel_left₀ u (by positivity : (k + 1 : ℝ) ≠ 0)]
    · simp [Pi.single_eq_of_ne h]

/-- `Set.range (opT 0)` is dense in `SpaceX = ℓ¹(ℕ, ℝ)`. -/
theorem dense_range_opT_zero : Dense (Set.range (opT 0)) := fun x ↦ by
  refine mem_closure_of_tendsto
    (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat
    (Eventually.of_forall fun s ↦ ?_)
  change ∑ n ∈ Finset.range s, lp.single 1 n (x n) ∈
    ((LinearMap.range (opT 0).toLinearMap : Submodule ℝ SpaceX) : Set SpaceX)
  rw [← span_iUnion_range_eq_range_opT_zero]
  exact Submodule.sum_mem _ fun n _ ↦
    Submodule.subset_span (Set.mem_iUnion.mpr ⟨n + 1, x n, opT_succ_apply n (x n)⟩)

private lemma memℓp_invSq : Memℓp (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2)) 1 := by
  rw [memℓp_gen_iff zero_lt_one]
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun k ↦ ?_
  rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (by positivity), Nat.cast_add,
    Nat.cast_one]

/-- Inverse-square vector `xStar k = 1 / (k + 1) ^ 2` in `SpaceX \ Set.range (opT 0)`. -/
noncomputable def xStar : SpaceX := ⟨fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2), by exact memℓp_invSq⟩

/-- `xStar ≠ 0` and `xStar ∉ Set.range (opT 0)`. -/
theorem xStar_not_mem_range_opT_zero : xStar ≠ 0 ∧ xStar ∉ Set.range (opT 0) := by
  refine ⟨fun h ↦ by
    have h0 : (xStar : ℕ → ℝ) 0 = 0 := congr_arg (fun z : SpaceX ↦ z 0) h
    norm_num [xStar] at h0, fun hmem ↦ ?_⟩
  have hharm : Summable (fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹) :=
    (mem_range_opT_zero_iff.mp hmem).congr fun k ↦ by
      have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      change |(k + 1 : ℝ) * (1 / ((k + 1 : ℝ) ^ 2))| = (k + 1 : ℝ)⁻¹
      rw [abs_of_pos (by positivity)]; field_simp
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1 (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).mp
    (hharm.congr fun k ↦ by simp [Nat.cast_add, Nat.cast_one]))

/-- Neither `Set.range (opT 0)` nor `Submodule.span ℝ (⋃ n, Set.range (opT n))` is closed in
`SpaceX`. -/
theorem not_isClosed_range_and_span :
    ¬ IsClosed (Set.range (opT 0)) ∧
      ¬ IsClosed ((Submodule.span ℝ (⋃ n : ℕ, Set.range (opT n)) : Submodule ℝ SpaceX) :
        Set SpaceX) := by
  have hnot0 : ¬ IsClosed (Set.range (opT 0)) := fun hClosed ↦ by
    have huniv : Set.range (opT 0) = Set.univ := by
      rw [← hClosed.closure_eq, dense_range_opT_zero.closure_eq]
    exact xStar_not_mem_range_opT_zero.2 (huniv.symm ▸ Set.mem_univ xStar)
  exact ⟨hnot0, span_iUnion_range_eq_range_opT_zero ▸ hnot0⟩

/-- `Set.range (OperatorSumSpace.sumOp ...)` equals `Set.univ`, hence is closed in `SpaceX`. -/
theorem range_sumOp_eq_univ :
    Set.range (OperatorSumSpace.sumOp (hX := isFrechetSpace_spaceX) (pX := pX) (pZ := pZ)
        (T := opT) withSeminorms_pX) = Set.univ ∧
    IsClosed (Set.range (OperatorSumSpace.sumOp (hX := isFrechetSpace_spaceX) (pX := pX)
        (pZ := pZ) (T := opT) withSeminorms_pX)) := by
  have : IsFrechetSpace ℝ SpaceX := isFrechetSpace_spaceX
  have huniv : Set.range (OperatorSumSpace.sumOp (hX := isFrechetSpace_spaceX) (pX := pX)
      (pZ := pZ) (T := opT) withSeminorms_pX) = Set.univ := by
    ext x; simp only [Set.mem_range, Set.mem_univ, iff_true]
    let zFun : ∀ n : ℕ, SpaceZ n | 0 => 0 | n + 1 => x n
    have hop : ∀ k : ℕ, Summable (fun n : ℕ ↦ pX k (opT n (zFun n))) := fun k ↦ by
      rw [← summable_nat_add_iff 1]
      refine (lp.hasSum_norm_one x).summable.congr fun n ↦ ?_
      change ‖x n‖ = ‖opT (n + 1) (x n)‖; rw [opT_succ_apply, lp.norm_single zero_lt_one]
    have hrho : ∀ r : ℕ, Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
        ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (zFun n)) := fun r ↦ by
      rw [← summable_nat_add_iff 1]
      have hgeom : Summable (fun n : ℕ ↦ ((r + 1 : ℝ) * ‖x‖ * (2 : ℝ)⁻¹ ^ 2) * ((2 : ℝ)⁻¹ ^ n)) :=
        (summable_geometric_two.mul_left _).congr fun n ↦ by rw [one_div]
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (by positivity)
          (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (apply_nonneg _ _)))
        (fun n ↦ ?_) hgeom
      have hcoord : |x n| ≤ ‖x‖ := lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0) x n
      have hsum_le : ∑ m ∈ Finset.range (r + 1),
          (2 : ℝ)⁻¹ ^ (m + 1) * pZ (n + 1) m (zFun (n + 1)) ≤ (r + 1 : ℝ) * ‖x‖ := by
        calc ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ (n + 1) m (zFun (n + 1))
            ≤ ∑ _m ∈ Finset.range (r + 1), ‖x‖ := Finset.sum_le_sum fun m _ ↦ by
              change (2 : ℝ)⁻¹ ^ (m + 1) * |x n| ≤ ‖x‖
              simpa only [one_mul] using mul_le_mul
                (pow_le_one₀ (by positivity) (by norm_num) : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1)
                hcoord (abs_nonneg _) zero_le_one
          _ = (r + 1 : ℝ) * ‖x‖ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      calc (2 : ℝ)⁻¹ ^ (n + 1 + 1) *
            ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ (n + 1) m (zFun (n + 1))
          ≤ (2 : ℝ)⁻¹ ^ (n + 2) * ((r + 1 : ℝ) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((r + 1 : ℝ) * ‖x‖ * (2 : ℝ)⁻¹ ^ 2) * ((2 : ℝ)⁻¹ ^ n) := by rw [pow_add]; ring
    let z : OperatorSumSpace pX pZ opT := ⟨zFun, hop, hrho⟩
    refine ⟨z, ?_⟩; rw [OperatorSumSpace.sumOp_apply]
    have hsum_single : HasSum (fun n : ℕ ↦ opT (n + 1) (z (n + 1))) x :=
      (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) x).congr_fun fun n ↦ opT_succ_apply n (x n)
    rw [(OperatorSumSpace.summable_op_apply withSeminorms_pX z).tsum_eq_zero_add,
      show z 0 = 0 from rfl, map_zero, zero_add, hsum_single.tsum_eq]
  exact ⟨huniv, huniv ▸ isClosed_univ⟩

/-- Unit coordinate vector `y = lp.single 1 0 1 ∈ Set.range (opT 0) \ {0}`. -/
noncomputable def vecY : SpaceX := lp.single 1 0 (1 : ℝ)

/-- Convex balanced `0`-neighborhood `W_y = Metric.ball 0 (1 / 2)` in `SpaceX`. -/
noncomputable def nhdWy : Set SpaceX := Metric.ball (0 : SpaceX) (1 / 2)

/-- Relatively open convex slice `O = ({vecY} + nhdWy) ∩ Set.range (opT 0)`. -/
noncomputable def relOpenO : Set SpaceX := (({vecY} + nhdWy) : Set SpaceX) ∩ Set.range (opT 0)

/-- Closed convex hull closure `C = closure relOpenO` in `SpaceX`. -/
noncomputable def closedConvC : Set SpaceX := closure relOpenO

private lemma singleton_add_nhdWy_eq_ball :
    (({vecY} + nhdWy) : Set SpaceX) = Metric.ball vecY (1 / 2) := by
  ext z; simp only [Set.singleton_add, Set.mem_image, nhdWy, Metric.mem_ball, dist_eq_norm,
    sub_zero]
  exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ by simpa only [add_sub_cancel_left] using hw,
    fun hz ↦ ⟨z - vecY, hz, add_sub_cancel vecY z⟩⟩

/-- Verification of all manuscript hypotheses at `N = 0` together with
`¬ IsClosed (closedConvC ∩ Set.range (opT 0))`. -/
theorem not_isClosed_closedConvC_inter_range :
    Set.range (fun z : OperatorSumSpace pX pZ opT ↦ opT 0 (z 0)) = Set.range (opT 0) ∧
    vecY ∈ Set.range (opT 0) \ {0} ∧ nhdWy ∈ 𝓝 (0 : SpaceX) ∧ Convex ℝ nhdWy ∧
    Balanced ℝ nhdWy ∧ -vecY ∉ closure nhdWy ∧ IsClosed closedConvC ∧ Convex ℝ closedConvC ∧
    (0 : SpaceX) ∉ closedConvC ∧ ¬ IsClosed (closedConvC ∩ Set.range (opT 0)) := by
  have hnormY : ‖vecY‖ = 1 := by rw [vecY, lp.norm_single zero_lt_one, norm_one]
  have hy_range : vecY ∈ Set.range (opT 0) := ⟨vecY, lp.ext (funext fun k ↦ by
    rw [opT_zero, diagOp_apply, vecY]; simp only [lp.coeFn_single]
    rcases eq_or_ne k 0 with rfl | h <;> simp [*])⟩
  have hrangeS0 : Set.range (fun z : OperatorSumSpace pX pZ opT ↦ opT 0 (z 0)) =
      Set.range (opT 0) :=
    Set.Subset.antisymm (fun _ ⟨z, hz⟩ ↦ hz ▸ ⟨z 0, rfl⟩) fun _ ⟨a, ha⟩ ↦
      ha ▸ ⟨OperatorSumSpace.single withSeminorms_pX withSeminorms_pZ 0 a, by simp⟩
  have hnegY : -vecY ∉ closure nhdWy := fun hmem ↦ by
    have hcb := Metric.closure_ball_subset_closedBall hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hnormY] at hcb; norm_num at hcb
  have hconvO : Convex ℝ relOpenO := by
    rw [relOpenO, singleton_add_nhdWy_eq_ball]
    exact (convex_ball vecY (1 / 2)).inter (LinearMap.range (opT 0).toLinearMap).convex
  have h0_not_C : (0 : SpaceX) ∉ closedConvC := fun h0 ↦ by
    have h0cb := closure_minimal (Set.inter_subset_left.trans
      (singleton_add_nhdWy_eq_ball.subset.trans Metric.ball_subset_closedBall))
      Metric.isClosed_closedBall h0
    rw [Metric.mem_closedBall, dist_zero_left, hnormY] at h0cb; norm_num at h0cb
  refine ⟨hrangeS0, ⟨hy_range, fun h ↦ by
      rw [Set.mem_singleton_iff.mp h, norm_zero] at hnormY; norm_num at hnormY⟩,
    Metric.ball_mem_nhds 0 (by norm_num), convex_ball 0 (1 / 2), balanced_ball_zero, hnegY,
    isClosed_closure, hconvO.closure, h0_not_C, fun hClosedInter ↦ ?_⟩
  have hnorm_pos : 0 < ‖xStar‖ := norm_pos_iff.mpr xStar_not_mem_range_opT_zero.1
  let c : ℝ := (4 * ‖xStar‖)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) hnorm_pos.ne')
  let q : SpaceX := vecY + c • xStar
  have hq_ball : q ∈ Metric.ball vecY (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have hval : c * ‖xStar‖ = 1 / 4 := by simp only [c]; field_simp [hnorm_pos.ne']
    linarith
  have hq_C : q ∈ closedConvC := by
    rw [closedConvC, mem_closure_iff_nhds]; intro V hV
    obtain ⟨w, hw_range, hwV, hw_ball⟩ := dense_range_opT_zero.inter_nhds_nonempty
      (Filter.inter_mem hV (Metric.isOpen_ball.mem_nhds hq_ball))
    rw [relOpenO, singleton_add_nhdWy_eq_ball]; exact ⟨w, hwV, hw_ball, hw_range⟩
  have hC_sub : closedConvC ⊆ closedConvC ∩ Set.range (opT 0) :=
    closure_minimal (fun _ hx ↦ ⟨subset_closure hx, hx.2⟩) hClosedInter
  have hq_range : q ∈ LinearMap.range (opT 0).toLinearMap := (hC_sub hq_C).2
  have hsub_mem : c • xStar ∈ LinearMap.range (opT 0).toLinearMap :=
    (show c • xStar = q - vecY by simp [q]) ▸
      (LinearMap.range (opT 0).toLinearMap).sub_mem hq_range hy_range
  exact xStar_not_mem_range_opT_zero.2 <| by
    change xStar ∈ LinearMap.range (opT 0).toLinearMap
    simpa only [inv_smul_smul₀ hc_ne] using
      (LinearMap.range (opT 0).toLinearMap).smul_mem c⁻¹ hsub_mem

end IntersectionClosedCounterexample

open IntersectionClosedCounterexample in
open scoped IntersectionClosedCounterexample in
/-- Combined counterexample on the separable Banach/Fréchet space `X = ℓ¹(ℕ, ℝ)` showing that
`Y = range (T 0)` is dense and non-closed, `Set.range sumOp = Set.univ` is closed, and
`C ∩ Set.range (T 0)` is not closed in `X`. -/
theorem intersectionClosed_counterexample :
    IsFrechetSpace ℝ SpaceX ∧ TopologicalSpace.SeparableSpace SpaceX ∧
    (∀ n : ℕ, IsFrechetSpace ℝ (SpaceZ n)) ∧
    Submodule.span ℝ (⋃ n : ℕ, Set.range (opT n)) = LinearMap.range (opT 0).toLinearMap ∧
    Dense (Set.range (opT 0)) ∧
    ¬ IsClosed ((Submodule.span ℝ (⋃ n : ℕ, Set.range (opT n)) : Submodule ℝ SpaceX) :
      Set SpaceX) ∧
    Set.range (OperatorSumSpace.sumOp (hX := isFrechetSpace_spaceX) (pX := pX) (pZ := pZ)
        (T := opT) withSeminorms_pX) = Set.univ ∧
    IsClosed (Set.range (OperatorSumSpace.sumOp (hX := isFrechetSpace_spaceX) (pX := pX)
        (pZ := pZ) (T := opT) withSeminorms_pX)) ∧
    vecY ∈ Set.range (opT 0) \ {0} ∧ nhdWy ∈ 𝓝 (0 : SpaceX) ∧ Convex ℝ nhdWy ∧
    Balanced ℝ nhdWy ∧ -vecY ∉ closure nhdWy ∧ IsClosed closedConvC ∧ Convex ℝ closedConvC ∧
    (0 : SpaceX) ∉ closedConvC ∧ ¬ IsClosed (closedConvC ∩ Set.range (opT 0)) :=
  ⟨isFrechetSpace_spaceX, separableSpace_spaceX, isFrechetSpace_spaceZ,
    span_iUnion_range_eq_range_opT_zero, dense_range_opT_zero, not_isClosed_range_and_span.2,
    range_sumOp_eq_univ.1, range_sumOp_eq_univ.2, not_isClosed_closedConvC_inter_range.2⟩

end Papers.arxiv_2510_11332
