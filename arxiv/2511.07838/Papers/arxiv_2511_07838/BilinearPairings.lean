module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.CoproductCoassoc
public import Papers.arxiv_2511_07838.PartialDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear Pairings, `ExpPoly` Truncation Bounds, and Coassociativity Pairing

This module provides the bilinear pairings on $\mathcal{H} \otimes T(A)$, time-interval truncation
and amplitude bounds on `ExpPoly`, structural support lemmas for $\Delta_{\mathrm{BCK}}$ and
$\tilde{\Delta}_{\mathrm{BCK}}$, and the evaluated coassociativity pairing for Proposition
`co-asso` of `arXiv:2511.07838` under standard Lean axioms.

## Main declarations

- `evalForestWordPair`, `evalForestWordExpPoly`, `forestWordToFinsupp`: bilinear pairings and
  canonical coordinate extraction on $\mathcal{H} \otimes T(A)$.
- `truncTailNormOn`, `expPolyBoundOn`, `norm_evalExpPoly_sub_truncExpPoly_le_on`,
  `norm_evalExpPoly_le_on`: time-interval truncation and amplitude bounds on `ExpPoly`.
- `spanLeftPred`, `deltaBCK_mem_spanLeftAltH2_tree`, `reducedDeltaBCK_t2_support_size_lt`,
  `reducedDeltaBCK_t2_support_alt`, `leftEpsZero`, `leftEpsZero_deltaBCK_tree`,
  `lTensor_arboOrd_deltaBCK_support`, `lTensor_arboOrd_deltaBCK_eq_zero_of_gt`: structural support
  and counit identities for $\Delta_{\mathrm{BCK}}$ and $\tilde{\Delta}_{\mathrm{BCK}}$.
- `evalPair_coassoc`: evaluated form of Proposition `co-asso` for multiplicative characters and
  $\varepsilon_0$-derivations.
-/

public section

namespace Papers.arxiv_2511_07838

open scoped TensorProduct

/-! ### 1. Bilinear pairings, canonical coordinates, and `ExpPoly` bounds -/

/-- Bilinear pairing $\mathcal{H} \otimes T(A) \to \mathbb{C}$ sending
$x \otimes w \mapsto f(x)\, g(w)$. -/
noncomputable def evalForestWordPair {ι : Type*}
    (f : ForestAlg ι →ₗ[ℂ] ℂ) (g : WordAlg ι →ₗ[ℂ] ℂ) :
    ForestAlg ι ⊗[ℂ] WordAlg ι →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ f g)

@[simp]
theorem evalForestWordPair_tmul {ι : Type*}
    (f : ForestAlg ι →ₗ[ℂ] ℂ) (g : WordAlg ι →ₗ[ℂ] ℂ) (x : ForestAlg ι) (y : WordAlg ι) :
    evalForestWordPair f g (x ⊗ₜ[ℂ] y) = f x * g y := by simp [evalForestWordPair]

/-- Bilinear pairing $\mathcal{H} \otimes T(A) \to \mathcal{C}$ multiplying `ExpPoly` values. -/
noncomputable def evalForestWordExpPoly {ι : Type*}
    (f : ForestAlg ι →ₗ[ℂ] ExpPoly) (g : WordAlg ι →ₗ[ℂ] ExpPoly) :
    ForestAlg ι ⊗[ℂ] WordAlg ι →ₗ[ℂ] ExpPoly :=
  TensorProduct.lift ((LinearMap.mul ℂ ExpPoly).compl₁₂ f g)

@[simp]
theorem evalForestWordExpPoly_tmul {ι : Type*}
    (f : ForestAlg ι →ₗ[ℂ] ExpPoly) (g : WordAlg ι →ₗ[ℂ] ExpPoly)
    (x : ForestAlg ι) (y : WordAlg ι) :
    evalForestWordExpPoly f g (x ⊗ₜ[ℂ] y) = f x * g y := by simp [evalForestWordExpPoly]

/-- Evaluating `evalForestWordExpPoly` at time `t` matches `evalForestWordPair`. -/
theorem evalExpPoly_evalForestWordExpPoly {ι : Type*}
    (f : ForestAlg ι →ₗ[ℂ] ExpPoly) (g : WordAlg ι →ₗ[ℂ] ExpPoly) (t : ℝ)
    (u : ForestAlg ι ⊗[ℂ] WordAlg ι) :
    evalExpPoly t (evalForestWordExpPoly f g u) =
      evalForestWordPair ((evalExpPoly t).toLinearMap ∘ₗ f)
        ((evalExpPoly t).toLinearMap ∘ₗ g) u :=
  TensorProduct.inductionOn u (fun _ _ ↦ by simp) (fun _ _ ha hb ↦ by simp [map_add, ha, hb])

/-- Canonical coordinate extraction $\mathcal{H} \otimes T(A) \to (\mathrm{Forest}\,\iota \times
\mathrm{Word}\,\iota \to_0 \mathbb{C})$. -/
noncomputable def forestWordToFinsupp {ι : Type*} :
    ForestAlg ι ⊗[ℂ] WordAlg ι →ₗ[ℂ] (Forest ι × Word ι →₀ ℂ) :=
  TensorProduct.lift <|
    liftForestLin fun F ↦ liftWordLin fun w ↦ Finsupp.single (F, w) (1 : ℂ)

@[simp]
theorem forestWordToFinsupp_tmul {ι : Type*} (F : Forest ι) (w : Word ι) :
    forestWordToFinsupp (forestBasis F ⊗ₜ[ℂ] wordBasis w) = Finsupp.single (F, w) (1 : ℂ) := by
  simp [forestWordToFinsupp]

private lemma forestWordToFinsupp_tmul_wordAlg {ι : Type*} (F : Forest ι) (y : WordAlg ι) :
    forestWordToFinsupp (forestBasis F ⊗ₜ[ℂ] y) = Finsupp.mapDomain (fun w ↦ (F, w)) y := by
  induction y using wordAlg_induction_linear with
  | h0 => simp
  | hadd _ _ hy₁ hy₂ => simp [TensorProduct.tmul_add, hy₁, hy₂, Finsupp.mapDomain_add]
  | hsmul w c =>
    rw [TensorProduct.tmul_smul, map_smul, forestWordToFinsupp_tmul, wordBasis_def,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
      Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma forestWord_linearMap_ext {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    {L₁ L₂ : ForestAlg ι ⊗[ℂ] WordAlg ι →ₗ[ℂ] M}
    (h : ∀ F w, L₁ (forestBasis F ⊗ₜ[ℂ] wordBasis w) = L₂ (forestBasis F ⊗ₜ[ℂ] wordBasis w)) :
    L₁ = L₂ := by
  apply LinearMap.ext; intro u
  refine TensorProduct.inductionOn u (fun x y ↦ ?_) (fun _ _ ha hb ↦ by simp [ha, hb])
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd _ _ hx₁ hx₂ => simp [TensorProduct.add_tmul, hx₁, hx₂]
  | hsmul F c₁ =>
    induction y using wordAlg_induction_linear with
    | h0 => simp
    | hadd _ _ hy₁ hy₂ => simp [TensorProduct.tmul_add, hy₁, hy₂]
    | hsmul w c₂ =>
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
        map_smul, h]

/-- Coordinate expansion of `evalForestWordPair` over `forestWordToFinsupp`. -/
theorem evalForestWordPair_eq_sum {ι : Type*}
    (f : ForestAlg ι →ₗ[ℂ] ℂ) (g : WordAlg ι →ₗ[ℂ] ℂ) (u : ForestAlg ι ⊗[ℂ] WordAlg ι) :
    evalForestWordPair f g u =
      (forestWordToFinsupp u).sum fun q c ↦ c * f (forestBasis q.1) * g (wordBasis q.2) := by
  let rhs : ForestAlg ι ⊗[ℂ] WordAlg ι →ₗ[ℂ] ℂ :=
    (Finsupp.lsum ℂ fun q : Forest ι × Word ι ↦
      LinearMap.toSpanSingleton ℂ ℂ (f (forestBasis q.1) * g (wordBasis q.2))) ∘ₗ
        forestWordToFinsupp
  have hrhs : ∀ v, rhs v =
      (forestWordToFinsupp v).sum fun q c ↦ c * f (forestBasis q.1) * g (wordBasis q.2) := by
    intro v
    change (forestWordToFinsupp v).sum
      (fun q c ↦ c • (f (forestBasis q.1) * g (wordBasis q.2))) = _
    exact Finsupp.sum_congr fun _ _ ↦ by simp [smul_eq_mul, mul_assoc]
  rw [← hrhs u]
  exact LinearMap.congr_fun (forestWord_linearMap_ext fun F w ↦ by
    rw [evalForestWordPair_tmul, hrhs, forestWordToFinsupp_tmul,
      Finsupp.sum_single_index (by simp)]; simp) u

/-- Coordinate expansion of `evalForestWordExpPoly` over `forestWordToFinsupp`. -/
theorem evalForestWordExpPoly_eq_sum {ι : Type*}
    (f : ForestAlg ι →ₗ[ℂ] ExpPoly) (g : WordAlg ι →ₗ[ℂ] ExpPoly)
    (u : ForestAlg ι ⊗[ℂ] WordAlg ι) :
    evalForestWordExpPoly f g u =
      (forestWordToFinsupp u).sum fun q c ↦ c • (f (forestBasis q.1) * g (wordBasis q.2)) := by
  let rhs : ForestAlg ι ⊗[ℂ] WordAlg ι →ₗ[ℂ] ExpPoly :=
    (Finsupp.lsum ℂ fun q : Forest ι × Word ι ↦
      LinearMap.toSpanSingleton ℂ ExpPoly (f (forestBasis q.1) * g (wordBasis q.2))) ∘ₗ
        forestWordToFinsupp
  have hrhs : ∀ v, rhs v =
      (forestWordToFinsupp v).sum fun q c ↦ c • (f (forestBasis q.1) * g (wordBasis q.2)) :=
    fun _ ↦ rfl
  rw [← hrhs u]
  exact LinearMap.congr_fun (forestWord_linearMap_ext fun F w ↦ by
    rw [evalForestWordExpPoly_tmul, hrhs, forestWordToFinsupp_tmul,
      Finsupp.sum_single_index (by simp), one_smul]) u

/-- Triangle inequality for `evalForestWordPair` via `forestWordToFinsupp`. -/
theorem norm_evalForestWordPair_le {ι : Type*}
    (f : ForestAlg ι →ₗ[ℂ] ℂ) (g : WordAlg ι →ₗ[ℂ] ℂ) (u : ForestAlg ι ⊗[ℂ] WordAlg ι) :
    ‖evalForestWordPair f g u‖ ≤
      (forestWordToFinsupp u).sum fun q c ↦
        ‖c‖ * ‖f (forestBasis q.1)‖ * ‖g (wordBasis q.2)‖ := by
  rw [evalForestWordPair_eq_sum, Finsupp.sum, Finsupp.sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul, norm_mul])

/-- Time-weighted truncation tail norm for `f : ExpPoly` on $|t| \le T_{\max}$. -/
noncomputable def truncTailNormOn (Tmax : ℝ) (r : ℕ) (f : ExpPoly) : ℝ :=
  f.coeff.sum fun p c ↦ if r < p.1 then ‖c‖ * Tmax ^ (p.1 - (r + 1)) else 0

theorem truncTailNormOn_def (Tmax : ℝ) (r : ℕ) (f : ExpPoly) :
    truncTailNormOn Tmax r f =
      f.coeff.sum fun p c ↦ if r < p.1 then ‖c‖ * Tmax ^ (p.1 - (r + 1)) else 0 := by rfl

theorem truncTailNormOn_nonneg {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) (f : ExpPoly) :
    0 ≤ truncTailNormOn Tmax r f :=
  Finsupp.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Truncation error bound for `truncExpPoly` on any symmetric interval $|t| \le T_{\max}$. -/
theorem norm_evalExpPoly_sub_truncExpPoly_le_on {Tmax : ℝ} (r : ℕ) (f : ExpPoly)
    {t : ℝ} (ht : |t| ≤ Tmax) :
    ‖evalExpPoly t f - evalExpPoly t (truncExpPoly r f)‖ ≤
      |t| ^ (r + 1) * truncTailNormOn Tmax r f := by
  classical
  have hf : f = ∑ p ∈ f.coeff.support, AddMonoidAlgebra.single p (f.coeff p) := by
    apply AddMonoidAlgebra.coeff_injective; rw [AddMonoidAlgebra.coeff_sum]
    conv_lhs => rw [← Finsupp.sum_single f.coeff]
    simp [Finsupp.sum]
  have hsub : f - truncExpPoly r f =
      ∑ p ∈ f.coeff.support, if r < p.1 then AddMonoidAlgebra.single p (f.coeff p) else 0 := by
    conv_lhs => rw [hf]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ⟨m, ω⟩ _ ↦ ?_
    rw [truncExpPoly_single]
    by_cases hle : m ≤ r <;> simp [hle, show (r < m ↔ ¬ m ≤ r) by omega]
  rw [← map_sub, hsub, map_sum, truncTailNormOn_def, Finsupp.sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ⟨m, ω⟩ _ ↦ ?_)
  split_ifs with hlt
  · rw [evalExpPoly_single, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, norm_exp_I_mul_real, mul_one,
      show |t| ^ m = |t| ^ (r + 1) * |t| ^ (m - (r + 1)) by
        rw [← pow_add, show (r + 1) + (m - (r + 1)) = m by omega]]
    calc
      ‖f.coeff (m, ω)‖ * (|t| ^ (r + 1) * |t| ^ (m - (r + 1)))
        = |t| ^ (r + 1) * (‖f.coeff (m, ω)‖ * |t| ^ (m - (r + 1))) := by ring
      _ ≤ |t| ^ (r + 1) * (‖f.coeff (m, ω)‖ * Tmax ^ (m - (r + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg t) ht _) (norm_nonneg _)) (by positivity)
  · simp

/-- Uniform amplitude bound for `evalExpPoly t f` on $|t| \le T_{\max}$. -/
noncomputable def expPolyBoundOn (Tmax : ℝ) (f : ExpPoly) : ℝ :=
  f.coeff.sum fun p c ↦ ‖c‖ * Tmax ^ p.1

theorem expPolyBoundOn_def (Tmax : ℝ) (f : ExpPoly) :
    expPolyBoundOn Tmax f = f.coeff.sum fun p c ↦ ‖c‖ * Tmax ^ p.1 := by rfl

theorem expPolyBoundOn_nonneg {Tmax : ℝ} (hT : 0 ≤ Tmax) (f : ExpPoly) :
    0 ≤ expPolyBoundOn Tmax f :=
  Finsupp.sum_nonneg fun _ _ ↦ by positivity

theorem norm_evalExpPoly_le_on {Tmax : ℝ} (f : ExpPoly) {t : ℝ} (ht : |t| ≤ Tmax) :
    ‖evalExpPoly t f‖ ≤ expPolyBoundOn Tmax f := by
  rw [evalExpPoly_eq_sum, expPolyBoundOn_def, Finsupp.sum, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_real,
    mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht p.1) (norm_nonneg _)

/-- Continuity of a finite sum of continuous functions `ℝ → ℂ`. -/
theorem continuous_finset_sum_fun {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun t : ℝ ↦ ∑ a ∈ s, f a t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfun : (fun t : ℝ ↦ ∑ x ∈ insert a s, f x t) = fun t ↦ f a t + ∑ x ∈ s, f x t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Interval integral commutes with finite sums of continuous functions `ℝ → ℂ`. -/
theorem integral_finset_sum_cont {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a)) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, (∑ a ∈ s, f a u) = ∑ a ∈ s, ∫ u in (0 : ℝ)..t, f a u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun u : ℝ ↦ ∑ x ∈ insert a s, f x u) = fun u ↦ f a u + ∑ x ∈ s, f x u := by
      ext u; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      intervalIntegral.integral_add ((hf a (Finset.mem_insert_self a s)).intervalIntegrable 0 t)
        ((continuous_finset_sum_fun s f fun x hx ↦
          hf x (Finset.mem_insert_of_mem hx)).intervalIntegrable 0 t),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

/-- Continuity of a time-dependent bilinear pairing `evalForestWordPair (f s) (g s) u`. -/
theorem continuous_evalForestWordPair {ι : Type*}
    {f : ℝ → ForestAlg ι →ₗ[ℂ] ℂ} {g : ℝ → WordAlg ι →ₗ[ℂ] ℂ}
    (hf : ∀ F, Continuous fun s : ℝ ↦ f s (forestBasis F))
    (hg : ∀ w, Continuous fun s : ℝ ↦ g s (wordBasis w))
    (u : ForestAlg ι ⊗[ℂ] WordAlg ι) :
    Continuous fun s : ℝ ↦ evalForestWordPair (f s) (g s) u := by
  have hfun : (fun s : ℝ ↦ evalForestWordPair (f s) (g s) u) =
      fun s ↦ ∑ q ∈ (forestWordToFinsupp u).support,
        forestWordToFinsupp u q * f s (forestBasis q.1) * g s (wordBasis q.2) := by
    ext s; rw [evalForestWordPair_eq_sum, Finsupp.sum]
  rw [hfun]
  exact continuous_finset_sum_fun _ _ fun q _ ↦
    (continuous_const.fun_mul (hf q.1)).fun_mul (hg q.2)

/-- Rewriting a $\mathfrak{t}_1$-rooted tree via `plantT1`. -/
theorem eq_plantT1 {ι : Type*} {T : DecTree ι} (h : T.rootLabel.1 = .t1) :
    T = plantT1 T.rootLabel.2 T.rootFreq T.children := by
  rw [plantT1_def]; have hlab : T.rootLabel = (.t1, T.rootLabel.2) := Prod.ext h rfl
  conv_lhs => rw [← DecTree.plant_eta T, hlab]

/-- Rewriting a $\mathfrak{t}_2$-rooted tree via `plantT2`. -/
theorem eq_plantT2 {ι : Type*} {T : DecTree ι} (h : T.rootLabel.1 = .t2) :
    T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
  rw [plantT2_def]; have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext h rfl
  conv_lhs => rw [← DecTree.plant_eta T, hlab]

/-! ### 2. Structural support lemmas and coassociativity pairing for $\Delta_{\mathrm{BCK}}$ -/

/-- Submodule of $\mathcal{H} \otimes \mathcal{H}$ spanned by elementary tensors whose left factor
is a forest of trees satisfying predicate `P`. -/
noncomputable def spanLeftPred {ι : Type*} (P : DecTree ι → Prop) :
    Submodule ℂ (ForestAlg ι ⊗[ℂ] ForestAlg ι) :=
  Submodule.span ℂ
    {u | ∃ (F : Forest ι) (y : ForestAlg ι), (∀ T ∈ F, P T) ∧ u = forestBasis F ⊗ₜ[ℂ] y}

theorem spanLeftPred_def {ι : Type*} (P : DecTree ι → Prop) :
    spanLeftPred P = Submodule.span ℂ
      {u | ∃ (F : Forest ι) (y : ForestAlg ι), (∀ T ∈ F, P T) ∧ u = forestBasis F ⊗ₜ[ℂ] y} := by
  rfl

private lemma spanLeftPred_mul_mem {ι : Type*} {P : DecTree ι → Prop}
    {u v : ForestAlg ι ⊗[ℂ] ForestAlg ι}
    (hu : u ∈ spanLeftPred P) (hv : v ∈ spanLeftPred P) : u * v ∈ spanLeftPred P := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨F₁, y₁, h1, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨F₂, y₂, h2, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← forestBasis_add]
      exact Submodule.subset_span ⟨F₁ + F₂, y₁ * y₂,
        fun U hU ↦ (Multiset.mem_add.mp hU).elim (h1 U) (h2 U), rfl⟩
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  · simp
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

private lemma spanLeftPred_lTensor_mem {ι : Type*} {P : DecTree ι → Prop}
    (f : ForestAlg ι →ₗ[ℂ] ForestAlg ι) {u : ForestAlg ι ⊗[ℂ] ForestAlg ι}
    (hu : u ∈ spanLeftPred P) : LinearMap.lTensor (ForestAlg ι) f u ∈ spanLeftPred P :=
  Submodule.span_induction (fun _ ⟨F, y, h, hr⟩ ↦ hr ▸ Submodule.subset_span ⟨F, f y, h, rfl⟩)
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hu

private lemma spanLeftPred_support_of_lTensor {ι : Type*} {P : DecTree ι → Prop}
    (g : ForestAlg ι →ₗ[ℂ] WordAlg ι) {u : ForestAlg ι ⊗[ℂ] ForestAlg ι}
    (hu : u ∈ spanLeftPred P) {q : Forest ι × Word ι}
    (hq : q ∈ (forestWordToFinsupp (LinearMap.lTensor (ForestAlg ι) g u)).support) :
    ∀ U ∈ q.1, P U := by
  classical
  refine Submodule.span_induction
    (p := fun v _ ↦ ∀ q ∈ (forestWordToFinsupp (LinearMap.lTensor (ForestAlg ι) g v)).support,
      ∀ U ∈ q.1, P U)
    ?_ (fun _ h ↦ by simp at h)
    (fun _ _ _ _ ha hb q h ↦ by
      rw [map_add, map_add] at h
      exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (ha q) (hb q))
    (fun _ _ _ ha q h ↦ by rw [map_smul, map_smul] at h; exact ha q (Finsupp.support_smul h))
    hu q hq
  rintro _ ⟨F, y, hP, rfl⟩ q h
  rw [LinearMap.lTensor_tmul, forestWordToFinsupp_tmul_wordAlg] at h
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support h) with ⟨_, _, rfl⟩
  exact hP

private lemma deltaBCK_mem_spanLeftPred_tree {ι : Type*} {P : DecTree ι → Prop}
    (hclosed : ∀ T : DecTree ι, P T → ∀ c ∈ T.children, P c)
    {T : DecTree ι} (hT : P T) :
    deltaBCK (treeBasis T) ∈ spanLeftPred (fun U ↦ U.rootLabel.1 = .t2 ∧ P U) := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    have hch : ∀ c ∈ F, P c := fun c hc ↦ hclosed (DecTree.plant o k F) hT c (by simpa using hc)
    have hF : deltaBCK (forestBasis F) ∈ spanLeftPred (fun U ↦ U.rootLabel.1 = .t2 ∧ P U) := by
      clear hT
      induction F using Multiset.induction_on with
      | empty =>
        rw [forestBasis_zero, deltaBCK_one]
        exact Submodule.subset_span ⟨0, 1, fun _ h ↦ by simp at h, by rw [forestBasis_zero]⟩
      | cons c G ihG =>
        rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul, ← treeBasis_def]
        exact spanLeftPred_mul_mem
          (ih c (Multiset.mem_cons_self c G) (hch c (Multiset.mem_cons_self c G)))
          (ihG (fun x hx ↦ ih x (Multiset.mem_cons_of_mem hx))
            (fun x hx ↦ hch x (Multiset.mem_cons_of_mem hx)))
    rcases o with ⟨ty, p⟩
    cases ty with
    | t1 => rw [← plantT1_def, deltaBCK_plantT1]; exact spanLeftPred_lTensor_mem _ hF
    | t2 =>
      rw [← plantT2_def, deltaBCK_plantT2]
      refine Submodule.add_mem _ (spanLeftPred_lTensor_mem _ hF)
        (Submodule.subset_span ⟨{plantT2 p k F}, 1, fun U hU ↦ ?_, by rw [treeBasis_def]⟩)
      rw [Multiset.mem_singleton.mp hU, plantT2_def]; exact ⟨by simp, hT⟩

/-- For any alternating tree `T`, the left tensor factor of $\Delta_{\mathrm{BCK}} T$ lies in the
span of forests of alternating $\mathfrak{t}_2$-rooted trees. -/
theorem deltaBCK_mem_spanLeftAltH2_tree {ι : Type*} {T : DecTree ι}
    (halt : IsAlternatingTree T) :
    deltaBCK (treeBasis T) ∈ spanLeftPred (fun U ↦ U.rootLabel.1 = .t2 ∧ IsAlternatingTree U) := by
  refine deltaBCK_mem_spanLeftPred_tree (fun S hS c hc ↦ ?_) halt
  cases hty : S.rootLabel.1 with
  | t1 =>
    rw [eq_plantT1 hty, isAlternatingTree_plantT1] at hS
    rcases hS with h0 | ⟨U, hU, _, hUalt⟩
    · simp [h0] at hc
    · rw [hU, Multiset.mem_singleton] at hc; subst hc; exact hUalt
  | t2 =>
    rw [eq_plantT2 hty, isAlternatingTree_plantT2] at hS; exact (hS c hc).2

private lemma reducedDeltaBCK_t2_eq_lTensor {ι : Type*} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) :
    reducedDeltaBCK (treeBasis T) =
      LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, T.rootLabel.2) T.rootFreq)
        (deltaBCK (forestBasis T.children)) := by
  rw [reducedDeltaBCK_apply]
  conv_lhs => rw [eq_plantT2 ht2, deltaBCK_plantT2, ← eq_plantT2 ht2]
  abel

/-- Every tree appearing in the left forest support of
$(\mathrm{id} \otimes \mathfrak{a})(\tilde{\Delta}_{\mathrm{BCK}} T)$ has strictly smaller size
than $T$. -/
theorem reducedDeltaBCK_t2_support_size_lt {ι : Type*} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) {q : Forest ι × Word ι}
    (hq : q ∈ (forestWordToFinsupp
      (LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T)))).support) :
    ∀ U ∈ q.1, U.size < T.size := by
  have hmem : reducedDeltaBCK (treeBasis T) ∈
      spanLeftPred (fun U ↦ U.rootLabel.1 = .t2 ∧ U.size < T.size) := by
    rw [reducedDeltaBCK_t2_eq_lTensor ht2]
    refine spanLeftPred_lTensor_mem _ ?_
    have hch : ∀ c ∈ T.children, c.size < T.size := fun _ hc ↦ DecTree.size_lt_of_mem_children hc
    generalize T.children = G at hch
    induction G using Multiset.induction_on with
    | empty =>
      rw [forestBasis_zero, deltaBCK_one]
      exact Submodule.subset_span ⟨0, 1, fun _ h ↦ by simp at h, by rw [forestBasis_zero]⟩
    | cons c G' ih =>
      rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul, ← treeBasis_def]
      exact spanLeftPred_mul_mem
        (deltaBCK_mem_spanLeftPred_tree (fun _ hS _ hu ↦
          lt_trans (DecTree.size_lt_of_mem_children hu) hS) (hch c (Multiset.mem_cons_self c G')))
        (ih fun x hx ↦ hch x (Multiset.mem_cons_of_mem hx))
  exact fun U hU ↦ (spanLeftPred_support_of_lTensor arbo hmem hq U hU).2

/-- Every forest appearing in the left support of
$(\mathrm{id} \otimes \mathfrak{a})(\tilde{\Delta}_{\mathrm{BCK}} T)$ for an alternating
$\mathfrak{t}_2$-rooted tree $T$ belongs to $\mathcal{H}_2$ and consists of alternating trees. -/
theorem reducedDeltaBCK_t2_support_alt {ι : Type*} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) {q : Forest ι × Word ι}
    (hq : q ∈ (forestWordToFinsupp
      (LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T)))).support) :
    IsForestH2 q.1 ∧ ∀ U ∈ q.1, IsAlternatingTree U := by
  have hmem : reducedDeltaBCK (treeBasis T) ∈
      spanLeftPred (fun U ↦ U.rootLabel.1 = .t2 ∧ IsAlternatingTree U) := by
    rw [reducedDeltaBCK_apply]
    refine Submodule.sub_mem _ (deltaBCK_mem_spanLeftAltH2_tree halt)
      (Submodule.subset_span ⟨{T}, 1,
        fun U hU ↦ by rw [Multiset.mem_singleton.mp hU]; exact ⟨ht2, halt⟩,
        by rw [treeBasis_def]⟩)
  have hall := spanLeftPred_support_of_lTensor arbo hmem hq
  exact ⟨(isForestH2_iff q.1).mpr fun U hU ↦ (hall U hU).1, fun U hU ↦ (hall U hU).2⟩

/-- Left counit map $(\varepsilon_0 \otimes \mathrm{id}) : \mathcal{H} \otimes \mathcal{H} \to
\mathcal{H}$. -/
noncomputable def leftEpsZero {ι : Type*} :
    ForestAlg ι ⊗[ℂ] ForestAlg ι →ₗ[ℂ] ForestAlg ι :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun x y ↦ epsZero x • y)
    (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [mul_smul])
    (fun _ _ _ ↦ by simp [smul_add]) (fun _ _ _ ↦ smul_comm _ _ _)

@[simp]
theorem leftEpsZero_tmul {ι : Type*} (x y : ForestAlg ι) :
    leftEpsZero (x ⊗ₜ[ℂ] y) = epsZero x • y := by simp [leftEpsZero]

private lemma leftEpsZero_mul {ι : Type*} (u v : ForestAlg ι ⊗[ℂ] ForestAlg ι) :
    leftEpsZero (u * v) = leftEpsZero u * leftEpsZero v := by
  refine TensorProduct.inductionOn u (fun _ _ ↦ ?_)
    (fun _ _ hx hy ↦ by rw [add_mul, map_add, hx, hy, map_add, add_mul])
  refine TensorProduct.inductionOn v (fun _ _ ↦ ?_)
    (fun _ _ hx hy ↦ by rw [mul_add, map_add, hx, hy, map_add, mul_add])
  rw [Algebra.TensorProduct.tmul_mul_tmul, leftEpsZero_tmul, leftEpsZero_tmul, leftEpsZero_tmul,
    epsZero_mul, smul_mul_smul_comm]

private lemma leftEpsZero_lTensor {ι : Type*} (f : ForestAlg ι →ₗ[ℂ] ForestAlg ι)
    (u : ForestAlg ι ⊗[ℂ] ForestAlg ι) :
    leftEpsZero (LinearMap.lTensor (ForestAlg ι) f u) = f (leftEpsZero u) :=
  TensorProduct.inductionOn u (fun _ _ ↦ by simp [leftEpsZero_tmul])
    (fun _ _ hx hy ↦ by simp [map_add, hx, hy])

/-- Left counit identity $(\varepsilon_0 \otimes \mathrm{id})(\Delta_{\mathrm{BCK}} T) = T$. -/
theorem leftEpsZero_deltaBCK_tree {ι : Type*} (T : DecTree ι) :
    leftEpsZero (deltaBCK (treeBasis T)) = treeBasis T := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    have hF : leftEpsZero (deltaBCK (forestBasis F)) = forestBasis F := by
      induction F using Multiset.induction_on with
      | empty => rw [forestBasis_zero, deltaBCK_one, leftEpsZero_tmul, epsZero_one, one_smul]
      | cons c G ihG =>
        rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul, leftEpsZero_mul,
          ← treeBasis_def, ih c (Multiset.mem_cons_self c G),
          ihG fun y hy ↦ ih y (Multiset.mem_cons_of_mem hy)]
    rcases o with ⟨ty, p⟩
    cases ty with
    | t1 =>
      rw [← plantT1_def, deltaBCK_plantT1, leftEpsZero_lTensor, hF, plantLin_forestBasis,
        ← plantT1_def]
    | t2 =>
      rw [← plantT2_def, deltaBCK_plantT2, map_add, leftEpsZero_lTensor, hF, plantLin_forestBasis,
        ← plantT2_def, leftEpsZero_tmul, epsZero_treeBasis, zero_smul, add_zero]

/-- Support grading of $(\mathrm{id} \otimes \mathfrak{a}_p)(\Delta_{\mathrm{BCK}} T)$: every pair
`(F, w)` in the support has `w.length = p`, all entries of `w` letters, and
`forestOrd F + p = treeOrd T`. -/
theorem lTensor_arboOrd_deltaBCK_support {ι : Type*} (p : ℕ) (T : DecTree ι)
    {q : Forest ι × Word ι}
    (hq : q ∈ (forestWordToFinsupp
      (LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T)))).support) :
    q.2.length = p ∧ (∀ A ∈ q.2, IsLetter A) ∧ forestOrd q.1 + p = treeOrd T := by
  classical
  have hhom : deltaBCK (treeBasis T) ∈ ordHomogSubmodule (treeOrd T) := by
    rw [treeBasis_def]; simpa [forestOrd_singleton] using deltaBCK_mem_ordHomog ({T} : Forest ι)
  rw [ordHomogSubmodule_def] at hhom
  refine Submodule.span_induction
    (p := fun v _ ↦
      ∀ q ∈ (forestWordToFinsupp (LinearMap.lTensor (ForestAlg ι) (arboOrd p) v)).support,
        q.2.length = p ∧ (∀ A ∈ q.2, IsLetter A) ∧ forestOrd q.1 + p = treeOrd T)
    ?_ (fun _ h ↦ by simp at h)
    (fun _ _ _ _ ha hb q h ↦ by
      rw [map_add, map_add] at h
      exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (ha q) (hb q))
    (fun _ _ _ ha q h ↦ by rw [map_smul, map_smul] at h; exact ha q (Finsupp.support_smul h))
    hhom q hq
  rintro _ ⟨G₁, G₂, hord, rfl⟩ q h
  rw [LinearMap.lTensor_tmul, forestWordToFinsupp_tmul_wordAlg] at h
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support h) with ⟨w, hw, rfl⟩
  obtain ⟨hlen, hlet⟩ := arboOrd_mem_length_letters p (forestBasis G₂) hw
  have hord2 : forestOrd G₂ = p := by
    by_contra hne2; rw [arboOrd_eq_zero_of_ne hne2, Finsupp.support_zero] at hw
    exact Finset.notMem_empty _ hw
  exact ⟨hlen, hlet, by dsimp; omega⟩

/-- Vanishing of $(\mathrm{id} \otimes \mathfrak{a}_p)(\Delta_{\mathrm{BCK}} T)$ whenever
$p > |T|_{\mathrm{ord}}$. -/
theorem lTensor_arboOrd_deltaBCK_eq_zero_of_gt {ι : Type*} {p : ℕ} {T : DecTree ι}
    (hp : treeOrd T < p) :
    LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T)) = 0 := by
  have hhom : deltaBCK (treeBasis T) ∈ ordHomogSubmodule (treeOrd T) := by
    rw [treeBasis_def]; simpa [forestOrd_singleton] using deltaBCK_mem_ordHomog ({T} : Forest ι)
  rw [ordHomogSubmodule_def] at hhom
  exact Submodule.span_induction
    (fun _ ⟨_, G₂, hord, hr⟩ ↦ by
      subst hr
      rw [LinearMap.lTensor_tmul, arboOrd_eq_zero_of_ne (by omega), TensorProduct.tmul_zero])
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hhom

/-- Evaluated form of Proposition `co-asso` for any multiplicative character `f` and
$\varepsilon_0$-derivation `g` vanishing on `1`. -/
theorem evalPair_coassoc {ι : Type*} (f g : ForestAlg ι →ₗ[ℂ] ℂ)
    (hf1 : f 1 = 1) (hfmul : ∀ x y, f (x * y) = f x * f y)
    (hg1 : g 1 = 0) (hgmul : ∀ x y, g (x * y) = g x * epsZero y + epsZero x * g y) :
    ∀ (F : Forest ι) (h : ForestAlg ι →ₗ[ℂ] ℂ),
      evalPair (evalPair f g ∘ₗ deltaBCK) h (deltaBCK (forestBasis F)) =
        evalPair f (evalPair g h ∘ₗ graftAdj) (deltaBCK (forestBasis F)) := by
  have hev_mul : ∀ (u v : ForestAlg ι ⊗[ℂ] ForestAlg ι),
      evalPair f g (u * v) =
        evalPair f g u * f (rightEpsZero v) + f (rightEpsZero u) * evalPair f g v := by
    intro u v
    refine TensorProduct.inductionOn u (fun a₁ b₁ ↦ ?_)
      (fun _ _ ha hb ↦ by simp only [add_mul, map_add]; rw [ha, hb]; ring)
    refine TensorProduct.inductionOn v (fun a₂ b₂ ↦ ?_)
      (fun _ _ ha hb ↦ by simp only [mul_add, map_add]; rw [ha, hb]; ring)
    rw [Algebra.TensorProduct.tmul_mul_tmul, evalPair_tmul, evalPair_tmul, evalPair_tmul,
      rightEpsZero_tmul, rightEpsZero_tmul, hfmul, hgmul, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  have hstep_mul : ∀ (F₁ F₂ : Forest ι),
      (∀ h, evalPair (evalPair f g ∘ₗ deltaBCK) h (deltaBCK (forestBasis F₁)) =
        evalPair f (evalPair g h ∘ₗ graftAdj) (deltaBCK (forestBasis F₁))) →
      (∀ h, evalPair (evalPair f g ∘ₗ deltaBCK) h (deltaBCK (forestBasis F₂)) =
        evalPair f (evalPair g h ∘ₗ graftAdj) (deltaBCK (forestBasis F₂))) →
      ∀ h, evalPair (evalPair f g ∘ₗ deltaBCK) h (deltaBCK (forestBasis (F₁ + F₂))) =
        evalPair f (evalPair g h ∘ₗ graftAdj) (deltaBCK (forestBasis (F₁ + F₂))) := by
    intro F₁ F₂ ih₁ ih₂ h
    let hLeft (z : ForestAlg ι ⊗[ℂ] ForestAlg ι) : ForestAlg ι →ₗ[ℂ] ℂ :=
      { toFun := fun c₁ ↦ evalPair f (h ∘ₗ LinearMap.mulLeft ℂ c₁) z
        map_add' := fun a b ↦ TensorProduct.inductionOn z
          (fun x y ↦ by simp [add_mul, mul_add])
          (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]; ring)
        map_smul' := fun r a ↦ TensorProduct.inductionOn z
          (fun x y ↦ by simp [smul_eq_mul]; ring)
          (fun _ _ ha hb ↦ by simp only [map_add, RingHom.id_apply, smul_eq_mul, ha, hb, mul_add]) }
    let hRight (z : ForestAlg ι ⊗[ℂ] ForestAlg ι) : ForestAlg ι →ₗ[ℂ] ℂ :=
      { toFun := fun c₂ ↦ evalPair f (h ∘ₗ LinearMap.mulRight ℂ c₂) z
        map_add' := fun a b ↦ TensorProduct.inductionOn z
          (fun x y ↦ by simp [mul_add])
          (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]; ring)
        map_smul' := fun r a ↦ TensorProduct.inductionOn z
          (fun x y ↦ by simp [smul_eq_mul]; ring)
          (fun _ _ ha hb ↦ by simp only [map_add, RingHom.id_apply, smul_eq_mul, ha, hb, mul_add]) }
    have hLeft_zero : hLeft 0 = 0 := LinearMap.ext fun _ ↦ by
      change evalPair f _ 0 = 0; exact map_zero _
    have hLeft_add : ∀ z₁ z₂, hLeft (z₁ + z₂) = hLeft z₁ + hLeft z₂ :=
      fun _ _ ↦ LinearMap.ext fun _ ↦ by
        change evalPair f _ (_ + _) = evalPair f _ _ + evalPair f _ _; exact map_add _ _ _
    have hLeft_smul : ∀ (r : ℂ) z, hLeft (r • z) = r • hLeft z :=
      fun r z ↦ LinearMap.ext fun _ ↦ by
        change evalPair f _ (r • z) = r • evalPair f _ z; exact map_smul _ r z
    have hRight_zero : hRight 0 = 0 := LinearMap.ext fun _ ↦ by
      change evalPair f _ 0 = 0; exact map_zero _
    have hRight_add : ∀ z₁ z₂, hRight (z₁ + z₂) = hRight z₁ + hRight z₂ :=
      fun _ _ ↦ LinearMap.ext fun _ ↦ by
        change evalPair f _ (_ + _) = evalPair f _ _ + evalPair f _ _; exact map_add _ _ _
    have hRight_smul : ∀ (r : ℂ) z, hRight (r • z) = r • hRight z :=
      fun r z ↦ LinearMap.ext fun _ ↦ by
        change evalPair f _ (r • z) = r • evalPair f _ z; exact map_smul _ r z
    have hpair_mul : ∀ u v : ForestAlg ι ⊗[ℂ] ForestAlg ι,
        u ∈ spanLeftPred (fun U : DecTree ι ↦ U.rootLabel.1 = .t2) →
        v ∈ spanLeftPred (fun U : DecTree ι ↦ U.rootLabel.1 = .t2) →
        evalPair (evalPair f g ∘ₗ deltaBCK) h (u * v) =
          evalPair (evalPair f g ∘ₗ deltaBCK) (hLeft v) u +
          evalPair (evalPair f g ∘ₗ deltaBCK) (hRight u) v := by
      intro u v hu hv
      refine Submodule.span_induction ?_
        (by
          have h0 : evalPair (evalPair f g ∘ₗ deltaBCK) (hRight 0) v = 0 := by
            rw [hRight_zero]
            exact TensorProduct.inductionOn v (fun _ _ ↦ by simp)
              (fun _ _ ha hb ↦ by simp [ha, hb])
          simp [h0])
        (fun a b _ _ ha hb ↦ by
          have hR : evalPair (evalPair f g ∘ₗ deltaBCK) (hRight (a + b)) v =
              evalPair (evalPair f g ∘ₗ deltaBCK) (hRight a) v +
              evalPair (evalPair f g ∘ₗ deltaBCK) (hRight b) v := by
            rw [hRight_add]
            exact TensorProduct.inductionOn v (fun _ _ ↦ by simp [mul_add])
              (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]; ring)
          rw [add_mul, map_add, map_add, hR, ha, hb]; ring)
        (fun r a _ ha ↦ by
          have hR : evalPair (evalPair f g ∘ₗ deltaBCK) (hRight (r • a)) v =
              r • evalPair (evalPair f g ∘ₗ deltaBCK) (hRight a) v := by
            rw [hRight_smul]
            exact TensorProduct.inductionOn v (fun _ _ ↦ by simp [smul_eq_mul]; ring)
              (fun _ _ h₁ h₂ ↦ by simp only [map_add, smul_add, h₁, h₂])
          rw [smul_mul_assoc, map_smul, map_smul, hR, ha, smul_add])
        hu
      rintro _ ⟨G₁, c₁, hG₁, rfl⟩
      refine Submodule.span_induction ?_
        (by
          have h0 :
              evalPair (evalPair f g ∘ₗ deltaBCK) (hLeft 0) (forestBasis G₁ ⊗ₜ[ℂ] c₁) = 0 := by
            rw [hLeft_zero]; simp
          simp [h0])
        (fun a b _ _ ha hb ↦ by
          rw [mul_add, map_add, map_add, ha, hb, evalPair_tmul, evalPair_tmul, evalPair_tmul,
            hLeft_add, LinearMap.add_apply]; ring)
        (fun r a _ ha ↦ by
          rw [mul_smul_comm, map_smul, map_smul, ha, evalPair_tmul, evalPair_tmul, hLeft_smul,
            LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)
        hv
      rintro _ ⟨G₂, c₂, hG₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, evalPair_tmul, evalPair_tmul, evalPair_tmul,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, deltaBCK_mul, hev_mul,
        rightEpsZero_deltaBCK_of_isForestH2 ((isForestH2_iff G₁).mpr hG₁),
        rightEpsZero_deltaBCK_of_isForestH2 ((isForestH2_iff G₂).mpr hG₂)]
      change (evalPair f g (deltaBCK (forestBasis G₁)) * f (forestBasis G₂) +
          f (forestBasis G₁) * evalPair f g (deltaBCK (forestBasis G₂))) * h (c₁ * c₂) =
        evalPair f g (deltaBCK (forestBasis G₁)) *
          evalPair f (h ∘ₗ LinearMap.mulLeft ℂ c₁) (forestBasis G₂ ⊗ₜ[ℂ] c₂) +
        evalPair f g (deltaBCK (forestBasis G₂)) *
          evalPair f (h ∘ₗ LinearMap.mulRight ℂ c₂) (forestBasis G₁ ⊗ₜ[ℂ] c₁)
      simp only [evalPair_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply]
      ring
    have hrhs_mul : ∀ u v : ForestAlg ι ⊗[ℂ] ForestAlg ι,
        evalPair f (evalPair g h ∘ₗ graftAdj) (u * v) =
          evalPair f (evalPair g (hLeft v) ∘ₗ graftAdj) u +
          evalPair f (evalPair g (hRight u) ∘ₗ graftAdj) v := by
      intro u v
      refine TensorProduct.inductionOn u (fun a₁ c₁ ↦ ?_)
        (fun a b ha hb ↦ by
          have hR : evalPair f (evalPair g (hRight (a + b)) ∘ₗ graftAdj) v =
              evalPair f (evalPair g (hRight a) ∘ₗ graftAdj) v +
              evalPair f (evalPair g (hRight b) ∘ₗ graftAdj) v := by
            rw [hRight_add]
            refine TensorProduct.inductionOn v (fun x y ↦ ?_)
              (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]; ring)
            simp only [evalPair_tmul, LinearMap.comp_apply, ← mul_add]
            congr 1
            exact TensorProduct.inductionOn (graftAdj y)
              (fun _ _ ↦ by simp [mul_add])
              (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]; ring)
          rw [add_mul, map_add, map_add, hR, ha, hb]; ring)
      refine TensorProduct.inductionOn v (fun a₂ c₂ ↦ ?_)
        (fun a b ha hb ↦ by
          have hL : evalPair f (evalPair g (hLeft (a + b)) ∘ₗ graftAdj) (a₁ ⊗ₜ[ℂ] c₁) =
              evalPair f (evalPair g (hLeft a) ∘ₗ graftAdj) (a₁ ⊗ₜ[ℂ] c₁) +
              evalPair f (evalPair g (hLeft b) ∘ₗ graftAdj) (a₁ ⊗ₜ[ℂ] c₁) := by
            rw [hLeft_add]
            simp only [evalPair_tmul, LinearMap.comp_apply, ← mul_add]
            congr 1
            exact TensorProduct.inductionOn (graftAdj c₁)
              (fun _ _ ↦ by simp [mul_add])
              (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]; ring)
          rw [mul_add, map_add, map_add, hL, ha, hb]; ring)
      rw [Algebra.TensorProduct.tmul_mul_tmul, evalPair_tmul, evalPair_tmul, evalPair_tmul,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hfmul, graftAdj_mul,
        map_add]
      have h1 : evalPair g h (graftAdj c₁ * ((1 : ForestAlg ι) ⊗ₜ[ℂ] c₂)) =
          evalPair g (h ∘ₗ LinearMap.mulRight ℂ c₂) (graftAdj c₁) :=
        TensorProduct.inductionOn (graftAdj c₁)
          (fun _ _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul])
          (fun _ _ ha hb ↦ by rw [add_mul, map_add, map_add, ha, hb])
      have h2 : evalPair g h (((1 : ForestAlg ι) ⊗ₜ[ℂ] c₁) * graftAdj c₂) =
          evalPair g (h ∘ₗ LinearMap.mulLeft ℂ c₁) (graftAdj c₂) :=
        TensorProduct.inductionOn (graftAdj c₂)
          (fun _ _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul])
          (fun _ _ ha hb ↦ by rw [mul_add, map_add, map_add, ha, hb])
      have h3 : evalPair g (hLeft (a₂ ⊗ₜ[ℂ] c₂)) (graftAdj c₁) =
          f a₂ * evalPair g (h ∘ₗ LinearMap.mulRight ℂ c₂) (graftAdj c₁) :=
        TensorProduct.inductionOn (graftAdj c₁)
          (fun _ _ ↦ by
            simp only [evalPair_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply]
            change g _ * evalPair f (h ∘ₗ LinearMap.mulLeft ℂ _) (a₂ ⊗ₜ[ℂ] c₂) = _
            simp only [evalPair_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply]; ring)
          (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, mul_add])
      have h4 : evalPair g (hRight (a₁ ⊗ₜ[ℂ] c₁)) (graftAdj c₂) =
          f a₁ * evalPair g (h ∘ₗ LinearMap.mulLeft ℂ c₁) (graftAdj c₂) :=
        TensorProduct.inductionOn (graftAdj c₂)
          (fun _ _ ↦ by
            simp only [evalPair_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply]
            change g _ * evalPair f (h ∘ₗ LinearMap.mulRight ℂ _) (a₁ ⊗ₜ[ℂ] c₁) = _
            simp only [evalPair_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply]; ring)
          (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, mul_add])
      rw [h1, h2, h3, h4]; ring
    have hH2 : ∀ G : Forest ι, deltaBCK (forestBasis G) ∈
        spanLeftPred (fun U : DecTree ι ↦ U.rootLabel.1 = .t2) := fun G ↦ by
      induction G using Multiset.induction_on with
      | empty =>
        rw [forestBasis_zero, deltaBCK_one]
        exact Submodule.subset_span ⟨0, 1, fun _ h ↦ by simp at h, by rw [forestBasis_zero]⟩
      | cons T G' ih =>
        rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul, ← treeBasis_def]
        refine spanLeftPred_mul_mem ?_ ih
        have htr := deltaBCK_mem_spanLeftPred_tree (P := fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
          (T := T) trivial
        rw [spanLeftPred_def] at htr ⊢
        refine Submodule.span_mono ?_ htr
        rintro _ ⟨F, y, hF, heq⟩
        exact ⟨F, y, fun U hU ↦ (hF U hU).1, heq⟩
    rw [forestBasis_add, deltaBCK_mul, hpair_mul _ _ (hH2 F₁) (hH2 F₂), hrhs_mul, ih₁, ih₂]
  have htree : ∀ (T : DecTree ι) (h : ForestAlg ι →ₗ[ℂ] ℂ),
      evalPair (evalPair f g ∘ₗ deltaBCK) h (deltaBCK (treeBasis T)) =
        evalPair f (evalPair g h ∘ₗ graftAdj) (deltaBCK (treeBasis T)) := by
    intro T
    induction T using DecTree.induction with
    | hplant o k F ih =>
      have hF : ∀ h, evalPair (evalPair f g ∘ₗ deltaBCK) h (deltaBCK (forestBasis F)) =
          evalPair f (evalPair g h ∘ₗ graftAdj) (deltaBCK (forestBasis F)) := by
        induction F using Multiset.induction_on with
        | empty => intro h; simp [forestBasis_zero, hf1, hg1]
        | cons c G ihG =>
          rw [← Multiset.singleton_add]
          exact hstep_mul {c} G (by simpa [treeBasis_def] using ih c (Multiset.mem_cons_self c G))
            (ihG fun x hx ↦ ih x (Multiset.mem_cons_of_mem hx))
      intro h
      have hL_lt : ∀ u : ForestAlg ι ⊗[ℂ] ForestAlg ι,
          evalPair (evalPair f g ∘ₗ deltaBCK) h
            (LinearMap.lTensor (ForestAlg ι) (plantLin o k) u) =
            evalPair (evalPair f g ∘ₗ deltaBCK) (h ∘ₗ plantLin o k) u := fun u ↦
        TensorProduct.inductionOn u (fun _ _ ↦ by simp) (fun _ _ ha hb ↦ by simp [ha, hb])
      rcases o with ⟨ty, p⟩
      cases ty with
      | t1 =>
        have hR_lt : ∀ u : ForestAlg ι ⊗[ℂ] ForestAlg ι,
            evalPair f (evalPair g h ∘ₗ graftAdj)
              (LinearMap.lTensor (ForestAlg ι) (plantLin (.t1, p) k) u) =
            evalPair f (evalPair g (h ∘ₗ plantLin (.t1, p) k) ∘ₗ graftAdj) u := fun u ↦ by
          refine TensorProduct.inductionOn u (fun a b ↦ ?_) (fun _ _ ha hb ↦ by simp [ha, hb])
          simp only [LinearMap.lTensor_tmul, evalPair_tmul, LinearMap.comp_apply]
          congr 1
          induction b using forestAlg_induction_linear with
          | h0 => simp
          | hadd _ _ hb₁ hb₂ => simp [hb₁, hb₂]
          | hsmul G c =>
            rw [map_smul, map_smul, map_smul, map_smul, map_smul, plantLin_forestBasis,
              ← plantT1_def, graftAdj_plantT1]
            congr 1
            exact TensorProduct.inductionOn (graftAdj (forestBasis G)) (fun _ _ ↦ by simp)
              (fun _ _ ha hb ↦ by simp [ha, hb])
        rw [← plantT1_def, deltaBCK_plantT1, hL_lt, hR_lt, hF]
      | t2 =>
        have hR_lt : ∀ u : ForestAlg ι ⊗[ℂ] ForestAlg ι,
            evalPair f (evalPair g h ∘ₗ graftAdj)
              (LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, p) k) u) =
            evalPair f (evalPair g (h ∘ₗ plantLin (.t2, p) k) ∘ₗ graftAdj) u +
              evalPair f (g ∘ₗ plantLin (.t2, p) k) u * h 1 := fun u ↦ by
          refine TensorProduct.inductionOn u (fun a b ↦ ?_)
            (fun _ _ ha hb ↦ by simp [ha, hb, add_mul]; ring)
          simp only [LinearMap.lTensor_tmul, evalPair_tmul, LinearMap.comp_apply]
          induction b using forestAlg_induction_linear with
          | h0 => simp
          | hadd _ _ hb₁ hb₂ =>
            simp only [map_add, mul_add, add_mul] at hb₁ hb₂ ⊢
            linear_combination hb₁ + hb₂
          | hsmul G c =>
            rw [map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, plantLin_forestBasis,
              ← plantT2_def, graftAdj_plantT2, map_add, evalPair_tmul, smul_eq_mul, smul_eq_mul,
              smul_eq_mul]
            have hg_lt : evalPair g h
                (LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, p) k)
                  (graftAdj (forestBasis G))) =
                evalPair g (h ∘ₗ plantLin (.t2, p) k) (graftAdj (forestBasis G)) :=
              TensorProduct.inductionOn (graftAdj (forestBasis G)) (fun _ _ ↦ by simp)
                (fun _ _ ha hb ↦ by simp [ha, hb])
            rw [hg_lt]; ring
        rw [← plantT2_def, deltaBCK_plantT2, map_add, map_add, evalPair_tmul, evalPair_tmul,
          LinearMap.comp_apply, LinearMap.comp_apply, graftAdj_one, map_zero, mul_zero, add_zero,
          deltaBCK_plantT2, map_add, evalPair_tmul, hg1, mul_zero, add_zero, hL_lt, hR_lt, hF]
        congr 1
        refine congrArg (· * h 1) ?_
        exact TensorProduct.inductionOn (deltaBCK (forestBasis F)) (fun _ _ ↦ by simp)
          (fun _ _ ha hb ↦ by simp [ha, hb])
  intro F
  induction F using Multiset.induction_on with
  | empty => intro h; simp [forestBasis_zero, hf1, hg1]
  | cons T G ih =>
    rw [← Multiset.singleton_add]
    exact hstep_mul {T} G (by simpa [treeBasis_def] using htree T) ih

end Papers.arxiv_2511_07838
