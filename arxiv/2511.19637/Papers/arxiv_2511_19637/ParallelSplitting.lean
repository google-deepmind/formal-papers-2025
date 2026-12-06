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

public import Papers.arxiv_2511_19637.Foundations
public import Papers.arxiv_2511_19637.LyapunovConvergence

import PaperLib.Optimization.MonotoneOperator.Perturbation
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Extended Parallel Splitting (Section 6.3 of `arXiv:2511.19637v2`)

Formalization under standard Lean axioms of Section 6.3 (Algorithm 5) of Max Nilsson, Anton
Åkerman, and Pontus Giselsson, "Extending Douglas-Rachford Splitting for Convex Optimization"
(`arXiv:2511.19637v2`).

## Main declarations

- `ConsensusSpace`, `consensusConst`, `consensusDiagSet`, `consensusDiag`, `consensusObj`,
  `consensusAvg`, `inGamma0_consensusObj`, `inGamma0_consensusDiagSet`.
- `resolvent_subdifferential_consensusObj`, `resolvent_subdifferential_consensusDiagSet`.
- `parallelSplitStep`, `parallelSplitSeq`, `parallelSplit_eq_edr`,
  `extendedParallelSplitting_param_mem_union_iff`, `extendedParallelSplitting_convergence`,
  `extendedParallelSplitting_convergence_finiteDimensional`.

## Source correspondence

Anchored to `sections/6_ADMM_and_CP.tex`:
- Section 6.3 and Algorithm 5:
  `ConsensusSpace`, `consensusDiag`, `consensusObj`, `parallelSplitStep`, `parallelSplitSeq`,
  `parallelSplit_eq_edr`, `extendedParallelSplitting_param_mem_union_iff`,
  `extendedParallelSplitting_convergence`,
  `extendedParallelSplitting_convergence_finiteDimensional`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_19637

/-! ### Section 6.3: Extended Parallel Splitting -/

section ExtendedParallelSplitting

private lemma tendsto_toWeakSpace_comp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (T : H₁ →L[ℝ] H₂) {u : ℕ → H₁} {xStar : H₁}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H₁ (u k)) atTop (𝓝 (toWeakSpace ℝ H₁ xStar))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H₂ (T (u k))) atTop (𝓝 (toWeakSpace ℝ H₂ (T xStar))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  exact fun f ↦ by simpa only [ContinuousLinearMap.comp_apply] using hu (f.comp T)

private lemma exists_coe_eq {u : EReal} (hb : u ≠ ⊥) (ht : u ≠ ⊤) : ∃ r : ℝ, (r : EReal) = u :=
  ⟨u.toReal, EReal.coe_toReal ht hb⟩

private lemma lowerSemicontinuous_ereal_add_of_ne_bot {X : Type*} [TopologicalSpace X]
    {f g : X → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) :=
  hf.add' hg fun x ↦ EReal.continuousAt_add (Or.inr (hg_bot x)) (Or.inl (hf_bot x))

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by cases a <;> cases b <;> simp at ha hb ⊢

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact EReal.add_ne_bot_iff.mpr ⟨hg a (Finset.mem_insert_self _ _),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)⟩

private lemma finset_sum_ereal_ne_top_iff {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hbot : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊤ ↔ ∀ i ∈ s, g i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, ereal_add_ne_top_iff
      (hbot a (Finset.mem_insert_self _ _))
      (finset_sum_ereal_ne_bot s fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)]
    exact ⟨fun ⟨ha, hs⟩ i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ ha) (hs i),
      fun h ↦ ⟨h a (Finset.mem_insert_self _ _), fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩⟩

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has, EReal.coe_add, ih]

/-- Consensus Hilbert space $\mathcal{H}^n$ equipped with the $\ell^2$ inner product. -/
abbrev ConsensusSpace (n : ℕ) (H : Type*) := PiLp 2 (fun _ : Fin n ↦ H)

/-- Constant diagonal embedding $x \mapsto (x, \dots, x)$ into `ConsensusSpace n H`. -/
@[expose]
def consensusConst (n : ℕ) {H : Type*} (x : H) : ConsensusSpace n H := WithLp.toLp 2 (fun _ ↦ x)

@[simp] theorem consensusConst_apply (n : ℕ) {H : Type*} (x : H) (i : Fin n) :
    consensusConst n x i = x := rfl

/-- Consensus diagonal set $\Delta = \{y \in \mathcal{H}^n \mid y_1 = \cdots = y_n\}$. -/
@[expose] def consensusDiagSet (n : ℕ) (H : Type*) : Set (ConsensusSpace n H) :=
  {y | ∀ i j : Fin n, y i = y j}

@[simp] theorem mem_consensusDiagSet_iff {n : ℕ} {H : Type*} {y : ConsensusSpace n H} :
    y ∈ consensusDiagSet n H ↔ ∀ i j : Fin n, y i = y j := Iff.rfl

/-- Consensus diagonal subspace $\Delta \le \mathcal{H}^n$. -/
@[expose] def consensusDiag (n : ℕ) (H : Type*) [AddCommGroup H] [Module ℝ H] :
    Submodule ℝ (ConsensusSpace n H) where
  carrier := consensusDiagSet n H
  zero_mem' _ _ := rfl
  add_mem' {a b} hx hy i j := show a.ofLp i + b.ofLp i = a.ofLp j + b.ofLp j from
    congrArg₂ (· + ·) (hx i j) (hy i j)
  smul_mem' r {x} hx i j := show r • x.ofLp i = r • x.ofLp j from
    congrArg (r • ·) (hx i j)

/-- Separated consensus objective $f(y) = \sum_{i=1}^n f_i(y_i)$ on `ConsensusSpace n H`. -/
@[expose] noncomputable def consensusObj {n : ℕ} {H : Type*} (f : Fin n → H → EReal)
    (y : ConsensusSpace n H) : EReal :=
  ∑ i : Fin n, f i (y i)

/-- Definitional unfolding of `consensusObj`. -/
theorem consensusObj_def {n : ℕ} {H : Type*} (f : Fin n → H → EReal) (y : ConsensusSpace n H) :
    consensusObj f y = ∑ i : Fin n, f i (y i) := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Arithmetic average $\frac{1}{n}\sum_{j=1}^n y_j$ of a consensus vector
`y : ConsensusSpace n H`. -/
@[expose] noncomputable def consensusAvg {n : ℕ} (y : ConsensusSpace n H) : H :=
  ((n : ℝ)⁻¹) • ∑ j : Fin n, y j

/-- Definitional unfolding of `consensusAvg`. -/
theorem consensusAvg_def {n : ℕ} (y : ConsensusSpace n H) :
    consensusAvg y = ((n : ℝ)⁻¹) • ∑ j : Fin n, y j := rfl

/-- When each $f_i \in \Gamma_0(H)$, `consensusObj f` belongs to $\Gamma_0(\mathcal{H}^n)$. -/
theorem inGamma0_consensusObj {n : ℕ} {f : Fin n → H → EReal}
    (hf : ∀ i : Fin n, VariationalAnalysis.InGamma0 (f i)) :
    VariationalAnalysis.InGamma0 (consensusObj f) := by
  have hne_bot : ∀ y : ConsensusSpace n H, consensusObj f y ≠ ⊥ := fun y ↦
    finset_sum_ereal_ne_bot Finset.univ fun i _ ↦ (hf i).ne_bot (y i)
  have hne_top : ∃ y₀ : ConsensusSpace n H, consensusObj f y₀ ≠ ⊤ := by
    choose x₀ hx₀ using fun i ↦ (hf i).exists_ne_top
    exact ⟨WithLp.toLp 2 x₀, (finset_sum_ereal_ne_top_iff Finset.univ
      fun i _ ↦ (hf i).ne_bot _).mpr fun i _ ↦ hx₀ i⟩
  have hlsc : LowerSemicontinuous (consensusObj f) := by
    have hsum : ∀ s : Finset (Fin n), LowerSemicontinuous (fun y : ConsensusSpace n H ↦
        ∑ i ∈ s, f i (y i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using lowerSemicontinuous_const
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        exact lowerSemicontinuous_ereal_add_of_ne_bot
          ((hf a).lowerSemicontinuous.comp (PiLp.continuous_apply 2 _ a)) ih
          (fun y ↦ (hf a).ne_bot (y a))
          (fun y ↦ finset_sum_ereal_ne_bot s fun i _ ↦ (hf i).ne_bot _)
    exact hsum Finset.univ
  refine VariationalAnalysis.inGamma0_iff.mpr ⟨⟨hne_bot, hne_top⟩, hlsc, ?_⟩
  intro ⟨u, r₁⟩ hu ⟨v, r₂⟩ hv a b ha hb hab
  simp only [Set.mem_ofPred_eq, consensusObj_def] at hu hv ⊢
  have hu_top : ∀ i : Fin n, f i (u i) ≠ ⊤ := fun i ↦
    (finset_sum_ereal_ne_top_iff Finset.univ fun j _ ↦ (hf j).ne_bot _).mp
      (hu.trans_lt (EReal.coe_lt_top r₁)).ne i (Finset.mem_univ i)
  have hv_top : ∀ i : Fin n, f i (v i) ≠ ⊤ := fun i ↦
    (finset_sum_ereal_ne_top_iff Finset.univ fun j _ ↦ (hf j).ne_bot _).mp
      (hv.trans_lt (EReal.coe_lt_top r₂)).ne i (Finset.mem_univ i)
  let rᵢ : Fin n → ℝ := fun i ↦ (f i (u i)).toReal
  let sᵢ : Fin n → ℝ := fun i ↦ (f i (v i)).toReal
  have hrᵢ : ∀ i, (rᵢ i : EReal) = f i (u i) := fun i ↦
    EReal.coe_toReal (hu_top i) ((hf i).ne_bot _)
  have hsᵢ : ∀ i, (sᵢ i : EReal) = f i (v i) := fun i ↦
    EReal.coe_toReal (hv_top i) ((hf i).ne_bot _)
  have hsum_u : ∑ i : Fin n, rᵢ i ≤ r₁ := by
    rw [← EReal.coe_le_coe_iff, coe_finset_sum_ereal]; simpa [hrᵢ] using hu
  have hsum_v : ∑ i : Fin n, sᵢ i ≤ r₂ := by
    rw [← EReal.coe_le_coe_iff, coe_finset_sum_ereal]; simpa [hsᵢ] using hv
  have hcomb : ∀ i : Fin n,
      f i ((a • u + b • v) i) ≤ ((a * rᵢ i + b * sᵢ i : ℝ) : EReal) := fun i ↦
    (hf i).convex_epigraph (show (u i, rᵢ i) ∈ {p | f i p.1 ≤ p.2} from (hrᵢ i).symm.le)
      (show (v i, sᵢ i) ∈ {p | f i p.1 ≤ p.2} from (hsᵢ i).symm.le) ha hb hab
  refine (Finset.sum_le_sum fun i _ ↦ hcomb i).trans ?_
  rw [← coe_finset_sum_ereal, EReal.coe_le_coe_iff]
  calc ∑ i : Fin n, (a * rᵢ i + b * sᵢ i)
      = a * ∑ i : Fin n, rᵢ i + b * ∑ i : Fin n, sᵢ i := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * r₁ + b * r₂ := by nlinarith [mul_le_mul_of_nonneg_left hsum_u ha,
        mul_le_mul_of_nonneg_left hsum_v hb]

/-- The diagonal indicator $\iota_\Delta$ belongs to $\Gamma_0(\mathcal{H}^n)$. -/
theorem inGamma0_consensusDiagSet (n : ℕ) :
    VariationalAnalysis.InGamma0 (VariationalAnalysis.charIndicator (consensusDiagSet n H)) := by
  refine VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨⟨0, fun _ _ ↦ rfl⟩, ?_, (consensusDiag n H).convex⟩
  rw [show consensusDiagSet n H = ⋂ (i : Fin n) (j : Fin n),
      {y : ConsensusSpace n H | y i = y j} by ext y; simp [consensusDiagSet]]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (PiLp.continuous_apply 2 _ i) (PiLp.continuous_apply 2 _ j)

section ConsensusAlgorithm

variable [CompleteSpace H]

/-- Coordinate-wise resolvent identity for `consensusObj f`:
$(J_{\alpha \partial f}(y))_i = \mathrm{prox}_{\alpha f_i}(y_i)$. -/
theorem resolvent_subdifferential_consensusObj {n : ℕ} {f : Fin n → H → EReal}
    (hf : ∀ i : Fin n, VariationalAnalysis.InGamma0 (f i)) {α : ℝ} (hα : 0 < α)
    (y : ConsensusSpace n H) :
    MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ (ConsensusSpace n H))
        (consensusObj f)) α y =
      WithLp.toLp 2 (fun i ↦ VariationalAnalysis.proximalOp (f i) ⟨α, hα.le⟩ (y i)) := by
  have hcf := inGamma0_consensusObj hf
  let τ : ℝ≥0 := ⟨α, hα.le⟩
  let p : ConsensusSpace n H :=
    WithLp.toLp 2 (fun i ↦ VariationalAnalysis.proximalOp (f i) τ (y i))
  rw [resolvent_subdifferential_eq_proximalOp_of_inGamma0 hcf hα]
  change VariationalAnalysis.proximalOp (consensusObj f) τ y = p
  rw [eq_comm, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hcf.isProperPotential
    hcf.convex_epigraph hcf.lowerSemicontinuous hα, TauCeti.mem_subdifferential_iff]
  have hf_sub : ∀ i : Fin n, τ⁻¹ • (y i - p i) ∈ TauCeti.subdifferential (innerₗ H) (f i) (p i) :=
    fun i ↦ VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential (hf i).isProperPotential
      (hf i).convex_epigraph (hf i).lowerSemicontinuous hα (y i)
  refine ⟨hcf.ne_bot p, (finset_sum_ereal_ne_top_iff Finset.univ
      fun i _ ↦ (hf i).ne_bot _).mpr fun i _ ↦
        TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hf_sub i), fun u ↦ ?_⟩
  have hsum_le : ∑ i : Fin n, (f i (p i) + (innerₗ H (u i - p i) (τ⁻¹ • (y i - p i)) : EReal)) ≤
      ∑ i : Fin n, f i (u i) :=
    Finset.sum_le_sum fun i _ ↦
      ((TauCeti.mem_subdifferential_iff (innerₗ H)).mp (hf_sub i)).2.2 (u i)
  have hsplit : ∑ i : Fin n, (f i (p i) + (innerₗ H (u i - p i) (τ⁻¹ • (y i - p i)) : EReal)) =
      consensusObj f p + (innerₗ (ConsensusSpace n H) (u - p) ((τ : ℝ)⁻¹ • (y - p)) : EReal) := by
    rw [Finset.sum_add_distrib, ← coe_finset_sum_ereal]; congr 1
  rwa [hsplit] at hsum_le

/-- Projection resolvent identity for $\iota_\Delta$:
$(J_{\beta \partial \iota_\Delta}(y))_i = \frac{1}{n}\sum_{j=1}^n y_j$ for all $\beta > 0$
and $n \ge 1$. -/
theorem resolvent_subdifferential_consensusDiagSet {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (y : ConsensusSpace n H) :
    MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ (ConsensusSpace n H))
        (VariationalAnalysis.charIndicator (consensusDiagSet n H))) β y =
      consensusConst n (consensusAvg y) := by
  have hind := inGamma0_consensusDiagSet (H := H) n
  let τ : ℝ≥0 := ⟨β, hβ.le⟩
  let p : ConsensusSpace n H := consensusConst n (consensusAvg y)
  rw [resolvent_subdifferential_eq_proximalOp_of_inGamma0 hind hβ]
  change VariationalAnalysis.proximalOp
    (VariationalAnalysis.charIndicator (consensusDiagSet n H)) τ y = p
  rw [eq_comm, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hind.isProperPotential
    hind.convex_epigraph hind.lowerSemicontinuous hβ, TauCeti.mem_subdifferential_iff]
  have hp_mem : p ∈ consensusDiagSet n H := fun _ _ ↦ rfl
  refine ⟨hind.ne_bot p, by simp [hp_mem], fun u ↦ ?_⟩
  by_cases hu : u ∈ consensusDiagSet n H
  · have hin : innerₗ (ConsensusSpace n H) (u - p) ((τ : ℝ)⁻¹ • (y - p)) = 0 := by
      rw [innerₗ_apply_apply, PiLp.inner_apply]
      have hterm : ∀ i : Fin n, ⟪(u - p) i, ((τ : ℝ)⁻¹ • (y - p)) i⟫_ℝ =
          (τ : ℝ)⁻¹ * ⟪u ⟨0, hn⟩ - consensusAvg y, y i - p i⟫_ℝ := fun i ↦ by
        rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.sub_apply, inner_smul_right, hu i ⟨0, hn⟩]; rfl
      simp_rw [hterm, ← Finset.mul_sum, ← inner_sum]
      have hsum0 : ∑ i : Fin n, (y i - p i) = 0 := by
        simp only [Finset.sum_sub_distrib, p, consensusConst_apply, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, consensusAvg_def]
        rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul, sub_self]
      rw [hsum0, inner_zero_right, mul_zero]
    simp only [VariationalAnalysis.charIndicator_of_mem hp_mem,
      VariationalAnalysis.charIndicator_of_mem hu, hin, EReal.coe_zero, add_zero, le_rfl]
  · simp only [VariationalAnalysis.charIndicator_of_notMem hu, le_top]

/-- One step of Extended Parallel Splitting. -/
@[expose] noncomputable def parallelSplitStep {n : ℕ} (f : Fin n → H → EReal) (α γ θ : ℝ)
    (y : ConsensusSpace n H) : ConsensusSpace n H :=
  let p : H := consensusAvg y
  let x : Fin n → H := fun i ↦ VariationalAnalysis.proximalOp (f i) (Real.toNNReal α) (y i)
  let q : H := ((n : ℝ)⁻¹) • ∑ j : Fin n, x j
  WithLp.toLp 2 (fun i ↦ y i + θ • ((1 + γ) • q - γ • p - x i))

/-- Iterated sequence $y^k$ generated by Extended Parallel Splitting. -/
@[expose] noncomputable def parallelSplitSeq {n : ℕ} (f : Fin n → H → EReal) (α γ θ : ℝ)
    (y₀ : ConsensusSpace n H) (k : ℕ) : ConsensusSpace n H :=
  (parallelSplitStep f α γ θ)^[k] y₀

/-- Exact equivalence between Extended Parallel Splitting and Extended Douglas–Rachford applied to
$(\partial f, \partial \iota_\Delta)$ with $(\alpha, \gamma \alpha, \theta)$. -/
theorem parallelSplit_eq_edr {n : ℕ} (hn : 0 < n) {f : Fin n → H → EReal}
    (hf : ∀ i : Fin n, VariationalAnalysis.InGamma0 (f i)) {α γ θ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (y₀ : ConsensusSpace n H) (k : ℕ) :
    let A := TauCeti.subdifferential (innerₗ (ConsensusSpace n H)) (consensusObj f)
    let B := TauCeti.subdifferential (innerₗ (ConsensusSpace n H))
      (VariationalAnalysis.charIndicator (consensusDiagSet n H))
    parallelSplitSeq f α γ θ y₀ k = edrZSeq A B y₀ α (γ * α) θ k := by
  intro A B
  have hβ : 0 < γ * α := mul_pos hγ hα
  have hα_nn : Real.toNNReal α = ⟨α, hα.le⟩ := Subtype.ext (max_eq_left hα.le)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parallelSplitSeq, Function.iterate_succ_apply', ← parallelSplitSeq, ih,
      edrZSeq_succ_eq, edrX1Seq_def, edrX2Seq_def, edrX1_def, edrX2_def, edrX1_def]
    set z := edrZSeq A B y₀ α (γ * α) θ k
    rw [resolvent_subdifferential_consensusObj hf hα z,
      resolvent_subdifferential_consensusDiagSet hn hβ]
    ext i
    simp only [parallelSplitStep, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hα_nn]
    have hcoef : γ * α / α = γ := mul_div_cancel_right₀ _ hα.ne'
    have havg : consensusAvg ((1 + γ * α / α) • WithLp.toLp 2
        (fun j ↦ VariationalAnalysis.proximalOp (f j) ⟨α, hα.le⟩ (z j)) - (γ * α / α) • z) =
        (1 + γ) • (((n : ℝ)⁻¹) • ∑ j : Fin n,
          VariationalAnalysis.proximalOp (f j) ⟨α, hα.le⟩ (z j)) - γ • consensusAvg z := by
      simp only [consensusAvg_def, hcoef, PiLp.sub_apply, PiLp.smul_apply,
        Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, smul_comm ((n : ℝ)⁻¹)]
    rw [consensusConst_apply, havg]

/-- Exact equivalence between the Extended Parallel Splitting parameter condition
`0 < α ∧ 0 < γ ∧ 0 < θ ∧ θ < min 2 (2 / γ)` and `(α, γ * α, θ) ∈ S1 ∪ S2`. -/
theorem extendedParallelSplitting_param_mem_union_iff {α γ θ : ℝ} :
    (α, γ * α, θ) ∈ paramRegionS1 ∪ paramRegionS2 ↔
      0 < α ∧ 0 < γ ∧ 0 < θ ∧ θ < min 2 (2 / γ) := by
  rw [mem_paramRegionS1_union_paramRegionS2_iff]
  constructor
  · rintro ⟨hα, hβ, hθ, hlt⟩
    have hγ : 0 < γ := pos_of_mul_pos_left hβ hα.le
    have hrat : 2 * (α / (γ * α)) = 2 / γ := by field_simp [hα.ne', hγ.ne']
    rw [hrat] at hlt; exact ⟨hα, hγ, hθ, hlt⟩
  · rintro ⟨hα, hγ, hθ, hlt⟩
    have hrat : 2 * (α / (γ * α)) = 2 / γ := by field_simp [hα.ne', hγ.ne']
    rw [hrat]; exact ⟨hα, mul_pos hγ hα, hθ, hlt⟩

/-- **Convergence of Extended Parallel Splitting**: for any $n \ge 1$ and $\alpha,\gamma,\theta > 0$
with $\theta < \min\{2, 2/\gamma\}$, if a solution exists then the consensus average and each local
proximal shadow converge weakly to a global minimizer of $\sum_{i=1}^n f_i$. -/
theorem extendedParallelSplitting_convergence {n : ℕ} (hn : 0 < n)
    {f : Fin n → H → EReal} (hf : ∀ i : Fin n, VariationalAnalysis.InGamma0 (f i))
    {α γ θ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hθ : 0 < θ) (hlt : θ < min 2 (2 / γ))
    (y₀ : ConsensusSpace n H)
    (hzer : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd
      (TauCeti.subdifferential (innerₗ (ConsensusSpace n H)) (consensusObj f))
      (TauCeti.subdifferential (innerₗ (ConsensusSpace n H))
        (VariationalAnalysis.charIndicator (consensusDiagSet n H))))).Nonempty) :
    ∃ xStar : H,
      xStar ∈ argminSet (fun x ↦ ∑ i : Fin n, f i x) ∧
      (∀ i : Fin n, Tendsto (fun k ↦ toWeakSpace ℝ H
          (VariationalAnalysis.proximalOp (f i) ⟨α, hα.le⟩
            (parallelSplitSeq f α γ θ y₀ k i))) atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (consensusAvg (parallelSplitSeq f α γ θ y₀ k))) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) := by
  let A := TauCeti.subdifferential (innerₗ (ConsensusSpace n H)) (consensusObj f)
  let B := TauCeti.subdifferential (innerₗ (ConsensusSpace n H))
    (VariationalAnalysis.charIndicator (consensusDiagSet n H))
  have hcf := inGamma0_consensusObj hf
  have hind := inGamma0_consensusDiagSet (H := H) n
  have hU : (α, γ * α, θ) ∈
      uncondConvRegion (subdifferentialOpSet (ConsensusSpace n H) ×ˢ
        maximalMonotoneSet (ConsensusSpace n H)) :=
    convergesUnconditionally_subdifferential_maximalMonotone_of_mem_union
      (extendedParallelSplitting_param_mem_union_iff.mpr ⟨hα, hγ, hθ, hlt⟩)
  rcases uncondConvRegion_anti
      (Set.prod_mono Subset.rfl
        (subdifferentialOpSet_subset_maximalMonotoneSet (ConsensusSpace n H))) hU with
    ⟨-, -, -, huncond_all⟩
  obtain ⟨uStar, yStar, hfix, hweak⟩ := huncond_all y₀ A B
    ⟨⟨consensusObj f, hcf, rfl⟩,
      ⟨VariationalAnalysis.charIndicator (consensusDiagSet n H), hind, rfl⟩⟩ hzer
  rw [tendstoWeakTriple_iff] at hweak
  obtain ⟨hx1_weak, hx2_weak, -⟩ := hweak
  dsimp only [edrTripleSeq_def] at hx1_weak hx2_weak
  have huStar_zer : uStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B) :=
    (mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix
      (isMaximalMonotone_subdifferential_of_inGamma0 hcf)
      (isMaximalMonotone_subdifferential_of_inGamma0 hind) hα (mul_pos hγ hα) uStar).mpr
      ⟨yStar, hfix⟩
  rcases huStar_zer with ⟨v₁, hv₁, v₂, hv₂, hsum0⟩
  have hu_diag : uStar ∈ consensusDiagSet n H := by
    have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ (ConsensusSpace n H)) hv₂
    by_contra hne; rw [VariationalAnalysis.charIndicator_of_notMem hne] at htop; exact htop rfl
  let xStar : H := uStar ⟨0, hn⟩
  have hu_const : ∀ i : Fin n, uStar i = xStar := fun i ↦ hu_diag i ⟨0, hn⟩
  have hmin : xStar ∈ argminSet (fun x ↦ ∑ i : Fin n, f i x) := by
    rw [mem_argminSet_iff_forall_le]; intro z
    have h1 := ((TauCeti.mem_subdifferential_iff (innerₗ (ConsensusSpace n H))).mp hv₁).2.2
      (consensusConst n z)
    have h2 := ((TauCeti.mem_subdifferential_iff (innerₗ (ConsensusSpace n H))).mp hv₂).2.2
      (consensusConst n z)
    have hz_diag : consensusConst n z ∈ consensusDiagSet n H := fun _ _ ↦ rfl
    rw [VariationalAnalysis.charIndicator_of_mem hu_diag,
      VariationalAnalysis.charIndicator_of_mem hz_diag, zero_add] at h2
    have h2r : (innerₗ (ConsensusSpace n H) (consensusConst n z - uStar) v₂ : ℝ) ≤ 0 := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_zero]; exact h2
    have hv12 : (innerₗ (ConsensusSpace n H) (consensusConst n z - uStar) v₁ : ℝ) +
        (innerₗ (ConsensusSpace n H) (consensusConst n z - uStar) v₂ : ℝ) = 0 := by
      simp only [innerₗ_apply_apply, ← inner_add_right, hsum0, inner_zero_right]
    have hnonneg : 0 ≤ (innerₗ (ConsensusSpace n H) (consensusConst n z - uStar) v₁ : ℝ) := by
      linarith
    have hle1 : consensusObj f uStar ≤ consensusObj f (consensusConst n z) := by
      rcases eq_or_ne (consensusObj f (consensusConst n z)) ⊤ with htop | htop
      · rw [htop]; exact le_top
      obtain ⟨ru, hru⟩ := exists_coe_eq (hcf.ne_bot uStar)
        (TauCeti.ne_top_of_mem_subdifferential (innerₗ (ConsensusSpace n H)) hv₁)
      obtain ⟨rz, hrz⟩ := exists_coe_eq (hcf.ne_bot _) htop
      rw [← hru, ← hrz, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← hru, ← hrz, EReal.coe_le_coe_iff]; linarith
    simpa only [consensusObj_def, hu_const, consensusConst_apply] using hle1
  have hx_weak : ∀ i : Fin n, Tendsto (fun k ↦ toWeakSpace ℝ H
      (VariationalAnalysis.proximalOp (f i) ⟨α, hα.le⟩ (parallelSplitSeq f α γ θ y₀ k i)))
      atTop (𝓝 (toWeakSpace ℝ H xStar)) := fun i ↦ by
    have hcomp := tendsto_toWeakSpace_comp (PiLp.proj 2 (fun _ : Fin n ↦ H) i) hx1_weak
    have hstep_eq : ∀ k : ℕ, (edrX1Seq A B y₀ α (γ * α) θ k) i =
        VariationalAnalysis.proximalOp (f i) ⟨α, hα.le⟩ (parallelSplitSeq f α γ θ y₀ k i) :=
      fun k ↦ by
        rw [edrX1Seq_def, edrX1_def, ← parallelSplit_eq_edr hn hf hα hγ y₀ k,
          resolvent_subdifferential_consensusObj hf hα]
    simpa only [hstep_eq, PiLp.proj_apply, hu_const i] using hcomp
  let avgL : ConsensusSpace n H →L[ℝ] H :=
    ((n : ℝ)⁻¹) • ∑ j : Fin n, PiLp.proj 2 (fun _ : Fin n ↦ H) j
  have havg_eq : ∀ y : ConsensusSpace n H, avgL y = consensusAvg y := fun y ↦ by
    simp [avgL, consensusAvg_def]
  have hx1_avg := tendsto_toWeakSpace_comp avgL hx1_weak
  have hx2_avg := tendsto_toWeakSpace_comp avgL hx2_weak
  have havg_u : avgL uStar = xStar := by
    rw [havg_eq, consensusAvg_def]; simp_rw [hu_const]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
      one_smul]
  rw [havg_u] at hx1_avg hx2_avg
  have hp_eq : ∀ k : ℕ, consensusAvg (parallelSplitSeq f α γ θ y₀ k) =
      γ⁻¹ • ((1 + γ) • avgL (edrX1Seq A B y₀ α (γ * α) θ k) -
        avgL (edrX2Seq A B y₀ α (γ * α) θ k)) := fun k ↦ by
    have hx2_k : edrX2Seq A B y₀ α (γ * α) θ k = consensusConst n (consensusAvg
        ((1 + γ) • edrX1Seq A B y₀ α (γ * α) θ k - γ • parallelSplitSeq f α γ θ y₀ k)) := by
      rw [edrX2Seq_def, edrX2_def, ← edrX1Seq_def, ← parallelSplit_eq_edr hn hf hα hγ y₀ k,
        resolvent_subdifferential_consensusDiagSet hn (mul_pos hγ hα)]
      simp only [mul_div_cancel_right₀ _ hα.ne']
    have havg_c : avgL (edrX2Seq A B y₀ α (γ * α) θ k) =
        (1 + γ) • avgL (edrX1Seq A B y₀ α (γ * α) θ k) -
          γ • consensusAvg (parallelSplitSeq f α γ θ y₀ k) := by
      rw [hx2_k, havg_eq, consensusAvg_def]
      simp only [consensusConst_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
        one_smul, ← havg_eq, map_sub, map_smul, map_smul, havg_eq (parallelSplitSeq f α γ θ y₀ k)]
    rw [havg_c, show (1 + γ) • avgL (edrX1Seq A B y₀ α (γ * α) θ k) -
        ((1 + γ) • avgL (edrX1Seq A B y₀ α (γ * α) θ k) -
          γ • consensusAvg (parallelSplitSeq f α γ θ y₀ k)) =
        γ • consensusAvg (parallelSplitSeq f α γ θ y₀ k) by abel, inv_smul_smul₀ hγ.ne']
  have hp_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (consensusAvg (parallelSplitSeq f α γ θ y₀ k)))
      atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx1_avg hx2_avg ⊢
    intro φ
    have hcomb := (((hx1_avg φ).const_mul (1 + γ)).sub (hx2_avg φ)).const_mul γ⁻¹
    have hfun : ∀ k,
        γ⁻¹ * ((1 + γ) * φ (avgL (edrX1Seq A B y₀ α (γ * α) θ k)) -
          φ (avgL (edrX2Seq A B y₀ α (γ * α) θ k))) =
        φ (consensusAvg (parallelSplitSeq f α γ θ y₀ k)) := fun k ↦ by
      rw [hp_eq k, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
    have hlim : γ⁻¹ * ((1 + γ) * φ xStar - φ xStar) = φ xStar := by
      field_simp [hγ.ne']; ring
    exact hlim ▸ hcomb.congr hfun
  exact ⟨xStar, hmin, hx_weak, hp_weak⟩

end ConsensusAlgorithm

/-- **Finite-dimensional strong convergence of Extended Parallel Splitting**. -/
theorem extendedParallelSplitting_convergence_finiteDimensional
    [FiniteDimensional ℝ H] {n : ℕ} (hn : 0 < n)
    {f : Fin n → H → EReal} (hf : ∀ i : Fin n, VariationalAnalysis.InGamma0 (f i))
    {α γ θ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hθ : 0 < θ) (hlt : θ < min 2 (2 / γ))
    (y₀ : ConsensusSpace n H)
    (hzer : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd
      (TauCeti.subdifferential (innerₗ (ConsensusSpace n H)) (consensusObj f))
      (TauCeti.subdifferential (innerₗ (ConsensusSpace n H))
        (VariationalAnalysis.charIndicator (consensusDiagSet n H))))).Nonempty) :
    ∃ xStar : H,
      xStar ∈ argminSet (fun x ↦ ∑ i : Fin n, f i x) ∧
      (∀ i : Fin n, Tendsto (fun k ↦ VariationalAnalysis.proximalOp (f i) ⟨α, hα.le⟩
          (parallelSplitSeq f α γ θ y₀ k i)) atTop (𝓝 xStar)) ∧
      Tendsto (fun k ↦ consensusAvg (parallelSplitSeq f α γ θ y₀ k)) atTop (𝓝 xStar) := by
  obtain ⟨xStar, hmin, hx, hp⟩ :=
    extendedParallelSplitting_convergence hn hf hα hγ hθ hlt y₀ hzer
  exact ⟨xStar, hmin,
    fun i ↦ MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional (hx i),
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hp⟩

end ExtendedParallelSplitting

end Papers.arxiv_2511_19637
