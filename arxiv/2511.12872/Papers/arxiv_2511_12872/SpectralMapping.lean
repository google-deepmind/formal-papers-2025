module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk between two arbitrary graphs with weakly connected bridge", arXiv:2511.12872
   (v2), https://arxiv.org/abs/2511.12872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12872.RandomWalkPerturbation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Spectral Mapping, Overlaps, and Finding-Probability Transfer on Bridge-Joined Graphs

Formalizes Section 5 of `main.tex` (`arXiv:2511.12872v2`) for
`U(ε) = bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε`: forward spectral lifts and unit eigenvectors
(`stationaryEvolutionVec`, `liftedEvolutionVec`), unitary orthogonality
(`unitary_eigenvector_inner_eq_zero`, `unitary_pow_eigenvector_inner_eq_zero`) and converse
spectral mapping (`bridgeEvolution_eigenvalue_spec`), dart-reversal cancellation
(`sum_dart_inl_sub_fst_snd`, `sum_dart_inr_sub_fst_snd`) and overlaps
(`inner_stationaryEvolutionVec_initialState`, `inner_liftedEvolutionVec_initialState`,
`norm_inner_liftedEvolutionVec_sub_le`), and uniform `O(ε)` finding-probability transfer
(`findingProb_sub_approx_le`).

## Formalization Notes

Exact unit normalization of `stationaryEvolutionVec` carries `√(|A₁| + |A₂| + 2 ε)` (reflected in
`inner_stationaryEvolutionVec_initialState`), whereas Lemma `\ref{lem: eigenpair of U}` and
Lemma `\ref{lem: overlap}` omit the `2 ε` bridge-weight term in the denominator.
-/

@[expose] public section

open Finset Matrix Complex

namespace Papers.arxiv_2511_12872

private lemma card_dart_ge_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (h2 : 2 ≤ Fintype.card V) :
    (1 : ℝ) ≤ Fintype.card H.Dart := by
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
    (H.card_neighborFinset_eq_degree v₀ ▸ hconn.degree_pos_of_two_le_card h2 v₀)
  exact_mod_cast Fintype.card_pos_iff.mpr
    ⟨(⟨(v₀, w₀), (H.mem_neighborFinset v₀ w₀).mp hw₀⟩ : H.Dart)⟩

private lemma card_dart_pos_of_connected {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (h2 : 2 ≤ Fintype.card V) :
    (0 : ℝ) < Fintype.card H.Dart := zero_lt_one.trans_le (card_dart_ge_one H hconn h2)

private lemma sum_bridgeDart_eq {V₁ V₂ M : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [AddCommMonoid M]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (ξ₁ : V₁) (ξ₂ : V₂) (g : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → M) :
    ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart, g a =
      (∑ d₁ : H₁.Dart, g ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁))) +
        ((∑ d₂ : H₂.Dart, g ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂)))) +
          (g ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true))) +
            g ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false))))) := by
  rw [Fintype.sum_equiv (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂) g
      (fun y ↦ g ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y))
      (fun a ↦ by rw [(bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]

/-! ### 1. Forward Spectral Mapping and Normalized Eigenvectors -/

section ForwardSMT

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

private lemma bridgeGraph_degree_pos (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) (x : V₁ ⊕ V₂) :
    0 < (bridgeGraph H₁ H₂ ξ₁ ξ₂).degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
  rcases x with u | w
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (H₁.card_neighborFinset_eq_degree u ▸ hconn₁.degree_pos_of_two_le_card h2₁ u)
    exact ⟨.inl v, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.bridgeJoin_adj_inl_inl H₁ H₂ ξ₁ ξ₂ u v).mpr
        ((H₁.mem_neighborFinset u v).mp hv))⟩
  · obtain ⟨z, hz⟩ := Finset.card_pos.mp
      (H₂.card_neighborFinset_eq_degree w ▸ hconn₂.degree_pos_of_two_le_card h2₂ w)
    exact ⟨.inr z, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.bridgeJoin_adj_inr_inr H₁ H₂ ξ₁ ξ₂ w z).mpr
        ((H₂.mem_neighborFinset w z).mp hz))⟩

private lemma bridgeWalkMatrix_map_mulVec_ofReal {ε c : ℝ} {f : V₁ ⊕ V₂ → ℝ}
    (hf : bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ f = c • f) :
    (bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε).map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ f) =
      (c : ℂ) • (Complex.ofReal ∘ f) := by
  ext x; simpa only [Matrix.mulVec_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Function.comp_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.row_apply,
    Complex.ofReal_sum, Complex.ofReal_mul] using congrArg Complex.ofReal (congrFun hf x)

/-- Forward spectral mapping lift for `μ = exp (i θ)`. -/
theorem bridgeEvolution_lift_exp_I {ε : ℝ} (hε : 0 < ε) (θ : ℝ) (f : V₁ ⊕ V₂ → ℂ)
    (hf : (bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε).map Complex.ofRealHom *ᵥ f = (Real.cos θ : ℂ) • f) :
    let μ := Complex.exp (Complex.I * θ)
    let ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ :=
      fun a ↦ (Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ) * (f a.snd - μ * f a.fst)
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = μ • ψ := by
  rw [bridgeEvolution_def]; exact (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedGroverMatrix_mulVec_lift_exp_I _
    (bridgeWeight_symm H₁ H₂ ξ₁ ξ₂ ε) (bridgeWeight_pos H₁ H₂ ξ₁ ξ₂ hε) θ f
    (by simpa only [bridgeWalkMatrix_def] using hf)

/-- Forward spectral mapping lift for `μ = exp (-i θ)`. -/
theorem bridgeEvolution_lift_neg_exp_I {ε : ℝ} (hε : 0 < ε) (θ : ℝ) (f : V₁ ⊕ V₂ → ℂ)
    (hf : (bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε).map Complex.ofRealHom *ᵥ f = (Real.cos θ : ℂ) • f) :
    let μ := Complex.exp (-Complex.I * θ)
    let ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ :=
      fun a ↦ (Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ) * (f a.snd - μ * f a.fst)
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = μ • ψ := by
  rw [bridgeEvolution_def]
  exact (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedGroverMatrix_mulVec_lift_neg_exp_I _
    (bridgeWeight_symm H₁ H₂ ξ₁ ξ₂ ε) (bridgeWeight_pos H₁ H₂ ξ₁ ξ₂ hε) θ f
    (by simpa only [bridgeWalkMatrix_def] using hf)

/-- Squared Euclidean norm of the unnormalized lifted eigenvector of `bridgeEvolution`. -/
theorem normSq_bridgeLift_exp_I {ε : ℝ} (hε : 0 < ε) (θ s : ℝ) (hs : s ^ 2 = 1)
    (f : V₁ ⊕ V₂ → ℂ)
    (hf : (bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε).map Complex.ofRealHom *ᵥ f = (Real.cos θ : ℂ) • f) :
    let μ := Complex.exp ((s : ℂ) * Complex.I * θ)
    ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
        Complex.normSq ((Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ) *
          (f a.snd - μ * f a.fst)) =
      2 * (Real.sin θ) ^ 2 *
        ∑ x : V₁ ⊕ V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * Complex.normSq (f x) := by
  simpa only [bridgeMeasure_def] using
    (bridgeGraph H₁ H₂ ξ₁ ξ₂).normSq_lift_exp_I (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
      (bridgeWeight_symm H₁ H₂ ξ₁ ξ₂ ε) (bridgeWeight_pos H₁ H₂ ξ₁ ξ₂ hε) θ s hs f
      (by simpa only [bridgeWalkMatrix_def] using hf)

/-- The unnormalized vector `a ↦ √(w_ε(a))` is an exact `1`-eigenvector of `bridgeEvolution`. -/
theorem bridgeEvolution_lift_one_const (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) {ε : ℝ} (hε : 0 < ε) :
    let ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ :=
      fun a ↦ (Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ)
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = ψ := by
  rw [bridgeEvolution_def]
  exact (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedGroverMatrix_mulVec_one_of_const _
    (bridgeGraph_degree_pos H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂)
    (bridgeWeight_symm H₁ H₂ ξ₁ ξ₂ ε) (bridgeWeight_pos H₁ H₂ ξ₁ ξ₂ hε)

omit [DecidableEq V₁] [DecidableEq V₂] in
/-- Normalized stationary `1`-eigenvector `φ₁(a) = √(w_ε(a)) / √(|A₁| + |A₂| + 2 ε)`. -/
noncomputable def stationaryEvolutionVec (ε : ℝ) : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ :=
  fun a ↦ (Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ) /
    (Real.sqrt ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) + 2 * ε) : ℂ)

omit [DecidableEq V₁] [DecidableEq V₂] in
/-- Definitional expansion of `stationaryEvolutionVec`. -/
theorem stationaryEvolutionVec_def (ε : ℝ) :
    stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε = fun a ↦
      (Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ) /
        (Real.sqrt ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) + 2 * ε) : ℂ) := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem stationaryEvolutionVec_apply (ε : ℝ) (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε a = (Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ) /
      (Real.sqrt ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) + 2 * ε) : ℂ) := rfl

/-- `stationaryEvolutionVec` has unit `L²` norm whenever `0 ≤ ε`. -/
theorem sum_normSq_stationaryEvolutionVec
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
        Complex.normSq (stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε a) = 1 := by
  have ha₁ : (0 : ℝ) < Fintype.card H₁.Dart := card_dart_pos_of_connected H₁ hconn₁ h2₁
  set D : ℝ := (Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) + 2 * ε
  have hD_pos : 0 < D := by positivity
  have hterm (a) : Complex.normSq (stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε a) =
      bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a / D := by
    rw [stationaryEvolutionVec_apply, Complex.normSq_div, Complex.normSq_ofReal,
      Complex.normSq_ofReal, Real.mul_self_sqrt (bridgeWeight_nonneg H₁ H₂ ξ₁ ξ₂ hε a),
      Real.mul_self_sqrt hD_pos.le]
  simp_rw [hterm, ← Finset.sum_div]
  rw [show (∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart, bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) = D by
    rw [sum_bridgeDart_eq]; simp [D]; ring, div_self hD_pos.ne']

/-- `stationaryEvolutionVec` is an exact `1`-eigenvector of `bridgeEvolution` for `0 < ε`. -/
theorem bridgeEvolution_mulVec_stationaryEvolutionVec (hconn₁ : H₁.Connected)
    (h2₁ : 2 ≤ Fintype.card V₁) (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 < ε) :
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε =
      stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε := by
  let c : ℂ :=
    (Real.sqrt ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) + 2 * ε) : ℂ)⁻¹
  let ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ :=
    fun a ↦ (Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ)
  rw [show stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε = c • ψ by
      ext a; simp [stationaryEvolutionVec_apply, c, ψ, div_eq_inv_mul],
    Matrix.mulVec_smul, bridgeEvolution_lift_one_const H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε]

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] in
/-- Normalized lifted eigenvector `φ_{s·θ}` of `bridgeEvolution` (`s ^ 2 = 1`). -/
noncomputable def liftedEvolutionVec (ε θ s : ℝ) (f : V₁ ⊕ V₂ → ℝ) :
    (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ :=
  fun a ↦ (Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ) *
    ((f a.snd : ℂ) - Complex.exp ((s : ℂ) * Complex.I * θ) * (f a.fst : ℂ)) /
    ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ)

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] in
/-- Definitional expansion of `liftedEvolutionVec`. -/
theorem liftedEvolutionVec_def (ε θ s : ℝ) (f : V₁ ⊕ V₂ → ℝ) :
    liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f = fun a ↦
      (Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ) *
        ((f a.snd : ℂ) - Complex.exp ((s : ℂ) * Complex.I * θ) * (f a.fst : ℂ)) /
        ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) := rfl

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] in
@[simp, grind =]
theorem liftedEvolutionVec_apply (ε θ s : ℝ) (f : V₁ ⊕ V₂ → ℝ)
    (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f a = (Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ) *
      ((f a.snd : ℂ) - Complex.exp ((s : ℂ) * Complex.I * θ) * (f a.fst : ℂ)) /
      ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) := rfl

/-- `liftedEvolutionVec` has unit `L²` norm when `f` is an `L²(m_ε)`-normalized `cos θ`-eigenvector
of `bridgeWalkMatrix` and `sin θ ≠ 0`. -/
theorem sum_normSq_liftedEvolutionVec {ε θ s : ℝ} (hε : 0 < ε) (hsin : Real.sin θ ≠ 0)
    (hs : s ^ 2 = 1) (f : V₁ ⊕ V₂ → ℝ)
    (hf : bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ f = Real.cos θ • f)
    (hnorm : ∑ x : V₁ ⊕ V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * f x ^ 2 = 1) :
    ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
        Complex.normSq (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f a) = 1 := by
  have hden_eq : Complex.normSq ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) = 2 * Real.sin θ ^ 2 := by
    rw [Complex.normSq_ofReal]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  simp_rw [liftedEvolutionVec_apply, Complex.normSq_div, hden_eq, ← Finset.sum_div]
  have hlift := normSq_bridgeLift_exp_I H₁ H₂ ξ₁ ξ₂ hε θ s hs (Complex.ofReal ∘ f)
    (bridgeWalkMatrix_map_mulVec_ofReal H₁ H₂ ξ₁ ξ₂ hf)
  dsimp only [Function.comp_apply] at hlift
  rw [hlift, show (∑ x : V₁ ⊕ V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * Complex.normSq (f x : ℂ)) = 1 by
    simpa only [Complex.normSq_ofReal, ← sq] using hnorm, mul_one]
  exact div_self (mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin))

/-- `liftedEvolutionVec` is an exact `exp (s i θ)`-eigenvector of `bridgeEvolution`. -/
theorem bridgeEvolution_mulVec_liftedEvolutionVec {ε θ s : ℝ} (hε : 0 < ε) (hs : s ^ 2 = 1)
    (f : V₁ ⊕ V₂ → ℝ) (hf : bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ f = Real.cos θ • f) :
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f =
      Complex.exp ((s : ℂ) * Complex.I * θ) • liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f := by
  let c : ℂ := ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ)⁻¹
  let ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ := fun a ↦ (Real.sqrt
    (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a) : ℂ) * ((f a.snd : ℂ) - Complex.exp ((s : ℂ) * Complex.I * θ) *
      (f a.fst : ℂ))
  have hf_c := bridgeWalkMatrix_map_mulVec_ofReal H₁ H₂ ξ₁ ξ₂ hf
  have hψ : bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = Complex.exp ((s : ℂ) * Complex.I * θ) • ψ := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · simpa [ψ] using bridgeEvolution_lift_exp_I H₁ H₂ ξ₁ ξ₂ hε θ (Complex.ofReal ∘ f) hf_c
    · simpa [ψ] using bridgeEvolution_lift_neg_exp_I H₁ H₂ ξ₁ ξ₂ hε θ (Complex.ofReal ∘ f) hf_c
  rw [show liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f = c • ψ by
      ext a; simp [liftedEvolutionVec_apply, c, ψ, div_eq_inv_mul],
    Matrix.mulVec_smul, hψ, smul_comm]

end ForwardSMT

/-! ### 2. Unitary Orthogonality and Converse Spectral Mapping Theorem -/

section ConverseSMT

/-- Unitary matrices preserve the standard sesquilinear inner product on `α → ℂ`. -/
theorem unitary_mulVec_inner {α : Type*} [Fintype α] [DecidableEq α] {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (x y : α → ℂ) :
    ∑ a : α, star ((U *ᵥ x) a) * (U *ᵥ y) a = ∑ a : α, star (x a) * y a := by
  have hstar : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  change star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hstar, Matrix.vecMul_one]

private lemma unitary_eigenvalue_normSq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) {x : α → ℂ} (hx : x ≠ 0)
    {μ : ℂ} (heig : U *ᵥ x = μ • x) : Complex.normSq μ = 1 := by
  have hinner := unitary_mulVec_inner hU x x; rw [heig] at hinner
  have hsq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have hlhs : (∑ a : α, star ((μ • x) a) * (μ • x) a) =
      (Complex.normSq μ : ℂ) * ∑ a : α, (Complex.normSq (x a) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, star_mul]; rw [← hsq μ, ← hsq (x a)]; ring
  have hrhs : (∑ a : α, star (x a) * x a) = ∑ a : α, (Complex.normSq (x a) : ℂ) :=
    Finset.sum_congr rfl fun a _ ↦ hsq (x a)
  rw [hlhs, hrhs] at hinner
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hx
  have hsum_pos : (0 : ℝ) < ∑ a : α, Complex.normSq (x a) := Finset.sum_pos'
    (fun _ _ ↦ Complex.normSq_nonneg _) ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
  have hsum_ne : (∑ a : α, (Complex.normSq (x a) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum]; exact Complex.ofReal_ne_zero.mpr hsum_pos.ne'
  exact_mod_cast mul_right_cancel₀ hsum_ne (hinner.trans (one_mul _).symm)

/-- Eigenvectors of a unitary matrix belonging to distinct eigenvalues are orthogonal. -/
theorem unitary_eigenvector_inner_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) {x y : α → ℂ} {μ₁ μ₂ : ℂ}
    (hx : U *ᵥ x = μ₁ • x) (hy : U *ᵥ y = μ₂ • y) (hμ : μ₁ ≠ μ₂) :
    ∑ a : α, star (x a) * y a = 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hμ1_mul : μ₁ * star μ₁ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, unitary_eigenvalue_normSq_eq_one hU hx0 hx,
      Complex.ofReal_one]
  have hinner := unitary_mulVec_inner hU x y; rw [hx, hy] at hinner
  have hscale :
      (∑ a : α, star ((μ₁ • x) a) * (μ₂ • y) a) = (star μ₁ * μ₂) * ∑ a : α, star (x a) * y a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [star_mul]; ring
  rw [hscale] at hinner
  set I : ℂ := ∑ a : α, star (x a) * y a
  have hmul : μ₁ * I = μ₂ * I := by
    conv_lhs => rw [← hinner]
    rw [← mul_assoc, ← mul_assoc, hμ1_mul, one_mul]
  exact (mul_eq_zero.mp (show (μ₁ - μ₂) * I = 0 by linear_combination hmul)).resolve_left
    (sub_ne_zero.mpr hμ)

/-- Orthogonality of eigenvectors of a unitary matrix is preserved under all powers `U ^ t`. -/
theorem unitary_pow_eigenvector_inner_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) {x y : α → ℂ} {μ₁ μ₂ : ℂ}
    (hx : U *ᵥ x = μ₁ • x) (hy : U *ᵥ y = μ₂ • y) (hμ : μ₁ ≠ μ₂) (t : ℕ) :
    ∑ a : α, star (((U ^ t) *ᵥ x) a) * ((U ^ t) *ᵥ y) a = 0 := by
  rw [unitary_mulVec_inner (pow_mem hU t)]; exact unitary_eigenvector_inner_eq_zero hU hx hy hμ

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

/-- Converse Spectral Mapping Theorem for `bridgeEvolution`: every eigenvalue `μ` of `U(ε)`
(`0 ≤ ε`) lies on the unit circle (`‖μ‖ = 1`), and either `μ ∈ {1, -1}` or `μ.re` is a real
eigenvalue of `(bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedSymWalkMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)`. -/
theorem bridgeEvolution_eigenvalue_spec {ε : ℝ} (hε : 0 ≤ ε) {μ : ℂ}
    {ψ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ} (hψ : ψ ≠ 0)
    (heig : bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε *ᵥ ψ = μ • ψ) :
    ‖μ‖ = 1 ∧
      ((μ = 1 ∨ μ = -1) ∨
        ∃ g : V₁ ⊕ V₂ → ℝ, g ≠ 0 ∧
          (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedSymWalkMatrix
              (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) *ᵥ g = μ.re • g) := by
  have hnormSq : Complex.normSq μ = 1 :=
    unitary_eigenvalue_normSq_eq_one (bridgeEvolution_mem_unitaryGroup H₁ H₂ ξ₁ ξ₂ hε) hψ heig
  refine ⟨by rw [Complex.norm_def, hnormSq, Real.sqrt_one], ?_⟩
  let G := bridgeGraph H₁ H₂ ξ₁ ξ₂; let w := bridgeWeight H₁ H₂ ξ₁ ξ₂ ε
  let D : Matrix G.Dart (V₁ ⊕ V₂) ℂ := (G.weightedDartIncidence w).map Complex.ofRealHom
  let S : Matrix G.Dart G.Dart ℂ := G.dartReversal.map Complex.ofRealHom
  have hS_sq : S * S = 1 := by
    rw [← Matrix.map_mul, G.dartReversal_mul_dartReversal]; ext a b; simp [Matrix.one_apply]
  have hDT_eq : Dᵀ = (G.weightedDartIncidence w)ᵀ.map Complex.ofRealHom := by ext x a; rfl
  have hDT_D_DT : Dᵀ * D * Dᵀ = Dᵀ := by
    have h := congrArg Matrix.transpose
      (G.weightedDartIncidence_mul_transpose_mul_self w (bridgeWeight_nonneg H₁ H₂ ξ₁ ξ₂ hε))
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at h
    rw [hDT_eq, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.mul_assoc, h]
  have hU_eq : bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε = ((2 : ℂ) • (D * Dᵀ) - 1) * S := by
    rw [bridgeEvolution_def, SimpleGraph.weightedGroverMatrix_def,
      SimpleGraph.weightedGroverRealMatrix_def, Matrix.map_mul]; congr 1; ext a b
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, D, G, w]
  have hEq1 : S *ᵥ ψ + μ • ψ = (2 : ℂ) • (D *ᵥ (Dᵀ *ᵥ (S *ᵥ ψ))) := by
    have h := heig; rw [hU_eq, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h
    ext a; have ha := congrFun h a; simp at ha ⊢; linear_combination -ha
  have hEq2 : Dᵀ *ᵥ (S *ᵥ ψ) = μ • (Dᵀ *ᵥ ψ) := by
    have h := congrArg (Dᵀ *ᵥ ·) hEq1
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec _ Dᵀ D,
      Matrix.mulVec_mulVec _ (Dᵀ * D) Dᵀ, hDT_D_DT] at h
    ext x; have hx := congrFun h x; simp at hx ⊢; linear_combination -hx
  set z : V₁ ⊕ V₂ → ℂ := Dᵀ *ᵥ ψ
  have hEq3 : S *ᵥ ψ + μ • ψ = (2 * μ) • (D *ᵥ z) := by
    rw [hEq1, hEq2, Matrix.mulVec_smul, smul_smul]
  by_cases hz : z = 0
  · left; rw [hz, Matrix.mulVec_zero, smul_zero] at hEq3
    have hSψ : S *ᵥ ψ = (-μ) • ψ := by
      ext a; have ha := congrFun hEq3 a; simp at ha ⊢; linear_combination ha
    have hψ2 : (μ ^ 2) • ψ = ψ := by
      calc (μ ^ 2) • ψ = (-μ) • ((-μ) • ψ) := by rw [smul_smul]; ring_nf
        _ = (-μ) • (S *ᵥ ψ) := by rw [hSψ]
        _ = S *ᵥ ((-μ) • ψ) := (Matrix.mulVec_smul S (-μ) ψ).symm
        _ = (S * S) *ᵥ ψ := by rw [← hSψ, Matrix.mulVec_mulVec]
        _ = ψ := by rw [hS_sq, Matrix.one_mulVec]
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hψ
    have ha := congrFun hψ2 a₀; simp only [Pi.smul_apply, smul_eq_mul] at ha
    exact sq_eq_one_iff.mp (mul_right_cancel₀ ha₀ (ha.trans (one_mul _).symm))
  · right
    have hW_eq : (G.weightedSymWalkMatrix w).map Complex.ofRealHom = Dᵀ * S * D := by
      rw [SimpleGraph.weightedSymWalkMatrix_def, Matrix.map_mul, Matrix.map_mul, ← hDT_eq]
    have hLHS := congrArg ((Dᵀ * S) *ᵥ ·) hEq3
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec (S *ᵥ ψ) Dᵀ S, Matrix.mulVec_mulVec ψ S S, hS_sq, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec ψ Dᵀ S, hEq2, smul_smul, Matrix.mulVec_mulVec z (Dᵀ * S) D, ← hW_eq]
      at hLHS
    have h2μ_ne : (2 * μ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero fun h0 ↦ by
      rw [h0, Complex.normSq_zero] at hnormSq; norm_num at hnormSq
    have hre_id : (1 + μ ^ 2 : ℂ) = (2 * μ) * (μ.re : ℂ) := by
      have hre2 : (2 : ℂ) * (μ.re : ℂ) = μ + star μ := by
        rw [Complex.star_def, Complex.add_conj μ, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hmul : μ * star μ = 1 := by
        rw [Complex.star_def, Complex.mul_conj, hnormSq, Complex.ofReal_one]
      calc (1 + μ ^ 2 : ℂ) = μ * star μ + μ ^ 2 := by rw [hmul]
        _ = μ * ((2 : ℂ) * (μ.re : ℂ)) := by rw [hre2]; ring
        _ = (2 * μ) * (μ.re : ℂ) := by ring
    have hWz : (G.weightedSymWalkMatrix w).map Complex.ofRealHom *ᵥ z = (μ.re : ℂ) • z := by
      ext x; have hx := congrFun hLHS x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      refine mul_left_cancel₀ h2μ_ne ?_
      calc (2 * μ) * (((G.weightedSymWalkMatrix w).map Complex.ofRealHom *ᵥ z) x)
          = (1 + μ ^ 2) * z x := by linear_combination -hx
        _ = (2 * μ) * ((μ.re : ℂ) * z x) := by rw [hre_id]; ring
    by_cases hre0 : (fun x ↦ (z x).re) = 0
    · refine ⟨fun x ↦ (z x).im, fun him0 ↦ hz (funext fun x ↦
        Complex.ext (congrFun hre0 x) (congrFun him0 x)), ?_⟩
      ext x; simpa [Matrix.mulVec_apply, dotProduct, Complex.im_sum] using
        congrArg Complex.im (congrFun hWz x)
    · refine ⟨fun x ↦ (z x).re, hre0, ?_⟩
      ext x; simpa [Matrix.mulVec_apply, dotProduct, Complex.re_sum] using
        congrArg Complex.re (congrFun hWz x)

end ConverseSMT

/-! ### 3. Dart-Reversal Cancellation and Initial-State Overlaps -/

section DartReversalAndOverlaps

private lemma sum_dart_snd_eq_fst {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (g : V → ℝ) :
    ∑ d : H.Dart, g d.snd = ∑ d : H.Dart, g d.fst :=
  Finset.sum_bij (fun d _ ↦ d.symm) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa using congrArg SimpleGraph.Dart.symm h)
    (fun d _ ↦ ⟨d.symm, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)

/-- Dart-reversal cancellation on `H₁`: `∑ d₁, (f (.inl d₁.snd) - f (.inl d₁.fst)) = 0`. -/
theorem sum_dart_inl_sub_fst_snd {V₁ V₂ : Type*} [Fintype V₁]
    (H₁ : SimpleGraph V₁) [DecidableRel H₁.Adj] (f : V₁ ⊕ V₂ → ℝ) :
    ∑ d₁ : H₁.Dart, (f (.inl d₁.snd) - f (.inl d₁.fst)) = 0 := by
  rw [Finset.sum_sub_distrib, sum_dart_snd_eq_fst H₁ (fun u ↦ f (.inl u)), sub_self]

/-- Dart-reversal cancellation on `H₂`: `∑ d₂, (f (.inr d₂.snd) - f (.inr d₂.fst)) = 0`. -/
theorem sum_dart_inr_sub_fst_snd {V₁ V₂ : Type*} [Fintype V₂]
    (H₂ : SimpleGraph V₂) [DecidableRel H₂.Adj] (f : V₁ ⊕ V₂ → ℝ) :
    ∑ d₂ : H₂.Dart, (f (.inr d₂.snd) - f (.inr d₂.fst)) = 0 := by
  rw [Finset.sum_sub_distrib, sum_dart_snd_eq_fst H₂ (fun w ↦ f (.inr w)), sub_self]

private lemma exp_ofReal_mul_I_eq (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_neg_ofReal_mul_I_eq (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  rw [show -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring,
    exp_ofReal_mul_I_eq, Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

private lemma exp_ofReal_mul_I_im (x : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [exp_ofReal_mul_I_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.ofReal_re,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

private lemma exp_neg_ofReal_mul_I_im (x : ℝ) :
    (Complex.exp (-Complex.I * (x : ℂ))).im = -Real.sin x := by
  rw [exp_neg_ofReal_mul_I_eq]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.ofReal_re,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_sub]

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

/-- Exact overlap `⟨φ₁, ψ₀⟩ = √(|A₁| / (|A₁| + |A₂| + 2 ε))` between the stationary eigenvector
and the initial state. -/
theorem inner_stationaryEvolutionVec_initialState
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
        star (stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε a) * (initialState H₁ H₂ ξ₁ ξ₂).ofLp a =
      (Real.sqrt ((Fintype.card H₁.Dart : ℝ) /
        ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) + 2 * ε)) : ℂ) := by
  have ha₁ : (0 : ℝ) < Fintype.card H₁.Dart := card_dart_pos_of_connected H₁ hconn₁ h2₁
  set D : ℝ := (Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) + 2 * ε
  have hD_pos : 0 < D := by positivity
  rw [sum_bridgeDart_eq]
  simp only [stationaryEvolutionVec_apply, bridgeWeight_symm_inl, Real.sqrt_one,
    Complex.ofReal_one, one_div, initialState_symm_inl, initialState_symm_inr_inl,
    initialState_symm_inr_inr, mul_zero, Finset.sum_const_zero, add_zero, D, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.sqrt_div ha₁.le, Complex.ofReal_div,
    show (Fintype.card H₁.Dart : ℂ) = (Real.sqrt (Fintype.card H₁.Dart) : ℂ) *
      (Real.sqrt (Fintype.card H₁.Dart) : ℂ) by exact_mod_cast (Real.mul_self_sqrt ha₁.le).symm]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha₁).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD_pos).ne']

/-- Exact overlap `⟨φ_{s·θ}, ψ₀⟩` between a lifted eigenvector and the initial state, simplified
via dart-reversal cancellation on `H₁`. -/
theorem inner_liftedEvolutionVec_initialState (ε θ s : ℝ) (f : V₁ ⊕ V₂ → ℝ) :
    ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
        star (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f a) * (initialState H₁ H₂ ξ₁ ξ₂).ofLp a =
      ((1 - Complex.exp (-(s : ℂ) * Complex.I * θ)) /
        ((Real.sqrt 2 * Real.sin θ * Real.sqrt (Fintype.card H₁.Dart) : ℝ) : ℂ)) *
        ((∑ d₁ : H₁.Dart, f (.inl d₁.fst) : ℝ) : ℂ) := by
  rw [sum_bridgeDart_eq]
  simp only [liftedEvolutionVec_apply, bridgeWeight_symm_inl, Real.sqrt_one, Complex.ofReal_one,
    one_mul, bridgeDartEquiv_symm_inl_fst, bridgeDartEquiv_symm_inl_snd, initialState_symm_inl,
    initialState_symm_inr_inl, initialState_symm_inr_inr, mul_zero, Finset.sum_const_zero, add_zero]
  have hstar_exp : starRingEnd ℂ (Complex.exp ((s : ℂ) * Complex.I * (θ : ℂ))) =
      Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) := by
    simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; ring
  have hterm (d₁ : H₁.Dart) :
      star (((f (.inl d₁.snd) : ℂ) -
            Complex.exp ((s : ℂ) * Complex.I * (θ : ℂ)) * (f (.inl d₁.fst) : ℂ)) /
          ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ)) * ((Real.sqrt (Fintype.card H₁.Dart) : ℂ))⁻¹ =
      (((Real.sqrt 2 * Real.sin θ * Real.sqrt (Fintype.card H₁.Dart) : ℝ) : ℂ))⁻¹ *
        ((f (.inl d₁.snd) : ℂ) -
          Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) * (f (.inl d₁.fst) : ℂ)) := by
    simp only [star_div₀, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, hstar_exp]
    push_cast; rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ d₁ : H₁.Dart, (f (.inl d₁.snd) : ℂ)) = ∑ d₁ : H₁.Dart, (f (.inl d₁.fst) : ℂ) by
    exact_mod_cast sum_dart_snd_eq_fst H₁ (fun u ↦ f (.inl u)), Complex.ofReal_sum]; ring

private lemma normSq_one_sub_exp_mul_I (θ s : ℝ) (hs : s ^ 2 = 1) :
    Complex.normSq (1 - Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ))) = 2 * (1 - Real.cos θ) := by
  rw [show -(s : ℂ) * Complex.I * (θ : ℂ) = -Complex.I * ((s * θ : ℝ) : ℂ) by push_cast; ring,
    exp_neg_ofReal_mul_I_eq, Complex.normSq_apply]
  have hcos : Real.cos (s * θ) = Real.cos θ := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
  have hsc := Real.sin_sq_add_cos_sq (s * θ); rw [hcos] at hsc
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, add_zero, sub_zero, zero_sub, sub_neg_eq_add, hcos]
  nlinarith

/-- Exact squared magnitude of the overlap `⟨φ_{s·θ}, ψ₀⟩`. -/
theorem normSq_inner_liftedEvolutionVec_initialState
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    {θ s : ℝ} (hsin : Real.sin θ ≠ 0) (hs : s ^ 2 = 1) (ε : ℝ) (f : V₁ ⊕ V₂ → ℝ) :
    Complex.normSq (∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
        star (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f a) * (initialState H₁ H₂ ξ₁ ξ₂).ofLp a) =
      (1 / (1 + Real.cos θ)) *
        ((∑ d₁ : H₁.Dart, f (.inl d₁.fst)) ^ 2 / (Fintype.card H₁.Dart : ℝ)) := by
  have ha₁ : (0 : ℝ) < Fintype.card H₁.Dart := card_dart_pos_of_connected H₁ hconn₁ h2₁
  rw [inner_liftedEvolutionVec_initialState, Complex.normSq_mul, Complex.normSq_div,
    normSq_one_sub_exp_mul_I θ s hs, Complex.normSq_ofReal, Complex.normSq_ofReal,
    show (Real.sqrt 2 * Real.sin θ * Real.sqrt (Fintype.card H₁.Dart)) *
        (Real.sqrt 2 * Real.sin θ * Real.sqrt (Fintype.card H₁.Dart)) =
      2 * Real.sin θ ^ 2 * (Fintype.card H₁.Dart : ℝ) by
      calc _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sin θ ^ 2 *
              (Real.sqrt (Fintype.card H₁.Dart) * Real.sqrt (Fintype.card H₁.Dart)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt ha₁.le], ← sq]
  have hsin_sq : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have h1m : 1 - Real.cos θ ≠ 0 := fun h0 ↦ hsin (sq_eq_zero_iff.mp (by rw [hsin_sq, h0, zero_mul]))
  have h1p : 1 + Real.cos θ ≠ 0 := fun h0 ↦ hsin (sq_eq_zero_iff.mp (by rw [hsin_sq, h0, mul_zero]))
  rw [hsin_sq]; field_simp [h1m, h1p, ha₁.ne']

omit [DecidableEq V₁] [DecidableEq V₂] in
private lemma sum_f_inl_bounds
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε C_f : ℝ} (hε : 0 < ε) {f f₀ : V₁ ⊕ V₂ → ℝ}
    (hf₀_inl : ∀ u : V₁, f₀ (.inl u) = -Real.sqrt ((Fintype.card H₂.Dart : ℝ) /
      ((Fintype.card H₁.Dart : ℝ) *
        ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))))
    (hdiff : ∀ x : V₁ ⊕ V₂, |f x - f₀ x| ≤ C_f * ε) :
    let a₁ : ℝ := Fintype.card H₁.Dart; let a₂ : ℝ := Fintype.card H₂.Dart
    0 ≤ C_f ∧ (∑ d₁ : H₁.Dart, f₀ (.inl d₁.fst)) / Real.sqrt a₁ = -Real.sqrt (a₂ / (a₁ + a₂)) ∧
      |(∑ d₁ : H₁.Dart, f (.inl d₁.fst)) - (∑ d₁ : H₁.Dart, f₀ (.inl d₁.fst))| / Real.sqrt a₁ ≤
        Real.sqrt a₁ * C_f * ε := by
  intro a₁ a₂
  have ha₁ : 0 < a₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ : 0 < a₂ := card_dart_pos_of_connected H₂ hconn₂ h2₂
  have hM : 0 < a₁ + a₂ := by positivity
  have hCf : 0 ≤ C_f := by
    obtain ⟨v₀⟩ := hconn₁.nonempty; nlinarith [(abs_nonneg _).trans (hdiff (.inl v₀))]
  refine ⟨hCf, ?_, ?_⟩
  · rw [show (∑ d₁ : H₁.Dart, f₀ (.inl d₁.fst)) = a₁ * (-Real.sqrt (a₂ / (a₁ * (a₁ + a₂)))) by
      simp [hf₀_inl, a₁, a₂], Real.sqrt_div ha₂.le, Real.sqrt_mul ha₁.le, Real.sqrt_div ha₂.le]
    field_simp [(Real.sqrt_pos.mpr ha₁).ne', (Real.sqrt_pos.mpr hM).ne']; rw [Real.sq_sqrt ha₁.le]
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr ha₁)]
    calc |(∑ d₁ : H₁.Dart, f (.inl d₁.fst)) - (∑ d₁ : H₁.Dart, f₀ (.inl d₁.fst))|
        ≤ a₁ * (C_f * ε) := by
          rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun d₁ _ ↦ hdiff (.inl d₁.fst)).trans (by simp [a₁]))
      _ = (Real.sqrt a₁ * Real.sqrt a₁) * (C_f * ε) := by rw [Real.mul_self_sqrt ha₁.le]
      _ = Real.sqrt a₁ * C_f * ε * Real.sqrt a₁ := by ring

/-- Asymptotic `O(ε)` overlap bound for `|⟨φ_{s·θ}, ψ₀⟩|` (Lemma `\ref{lem: overlap}`). -/
theorem norm_inner_liftedEvolutionVec_sub_le
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε θ s C_f : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hs : s ^ 2 = 1) {f f₀ : V₁ ⊕ V₂ → ℝ}
    (hf₀_inl : ∀ u : V₁, f₀ (.inl u) = -Real.sqrt ((Fintype.card H₂.Dart : ℝ) /
      ((Fintype.card H₁.Dart : ℝ) *
        ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))))
    (hdiff : ∀ x : V₁ ⊕ V₂, |f x - f₀ x| ≤ C_f * ε) :
    |‖∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
          star (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f a) * (initialState H₁ H₂ ξ₁ ξ₂).ofLp a‖ -
        (1 / Real.sqrt 2) * Real.sqrt ((Fintype.card H₂.Dart : ℝ) /
          ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))| ≤
      (1 - Real.cos θ) * (1 + Real.sqrt (Fintype.card H₁.Dart) * |C_f|) +
        Real.sqrt (Fintype.card H₁.Dart) * |C_f| * ε := by
  have ha₁ : (0 : ℝ) < Fintype.card H₁.Dart := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ : (0 : ℝ) < Fintype.card H₂.Dart := card_dart_pos_of_connected H₂ hconn₂ h2₂
  set a₁ : ℝ := (Fintype.card H₁.Dart : ℝ); set a₂ : ℝ := (Fintype.card H₂.Dart : ℝ)
  set M : ℝ := a₁ + a₂; have hM : 0 < M := by positivity
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have h1m_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  obtain ⟨hCf, hS10_eq, hS1_diff⟩ :=
    sum_f_inl_bounds H₁ H₂ hconn₁ h2₁ hconn₂ h2₂ hε hf₀_inl hdiff
  set S₁ : ℝ := ∑ d₁ : H₁.Dart, f (.inl d₁.fst); set S10 : ℝ := ∑ d₁ : H₁.Dart, f₀ (.inl d₁.fst)
  rw [Complex.norm_def, normSq_inner_liftedEvolutionVec_initialState H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁
    hsin_pos.ne' hs ε f, Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq_eq_abs, abs_of_nonneg hCf]
  have hinv_diff : |1 / Real.sqrt (1 + Real.cos θ) - 1 / Real.sqrt 2| ≤ 1 - Real.cos θ := by
    have hsx : (1 : ℝ) ≤ Real.sqrt (1 + Real.cos θ) := Real.one_le_sqrt.mpr (by linarith)
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have h12 := one_le_mul_of_one_le_of_one_le hsx hs2
    have hid : 1 / Real.sqrt (1 + Real.cos θ) - 1 / Real.sqrt 2 =
        (1 - Real.cos θ) / (Real.sqrt (1 + Real.cos θ) * Real.sqrt 2 *
          (Real.sqrt 2 + Real.sqrt (1 + Real.cos θ))) := by
      field_simp [(by linarith : Real.sqrt (1 + Real.cos θ) ≠ 0),
        (by linarith : Real.sqrt 2 ≠ 0),
        (by linarith : Real.sqrt 2 + Real.sqrt (1 + Real.cos θ) ≠ 0)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by linarith : 0 ≤ 1 + Real.cos θ)]
    rw [hid, abs_of_nonneg (div_nonneg h1m_nn (by positivity))]
    exact div_le_self h1m_nn (by nlinarith)
  have hS10_abs : |S10| / Real.sqrt a₁ = Real.sqrt (a₂ / M) := by
    rw [← abs_of_pos (Real.sqrt_pos.mpr ha₁), ← abs_div, hS10_eq, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hS10_le : Real.sqrt (a₂ / M) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one hM).mpr (by linarith))
  have hS1_abs_diff : |(|S₁| / Real.sqrt a₁) - Real.sqrt (a₂ / M)| ≤ Real.sqrt a₁ * C_f * ε := by
    rw [← hS10_abs, ← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr ha₁)]
    exact (div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub S₁ S10)
      (Real.sqrt_nonneg _)).trans hS1_diff
  have hS1_le : |S₁| / Real.sqrt a₁ ≤ 1 + Real.sqrt a₁ * C_f := by
    have h1 := (abs_sub_le_iff.mp hS1_abs_diff).1
    have h2 := mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg a₁) hCf) hε1; linarith
  have hinv2_le : (1 / Real.sqrt 2 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (Real.sqrt_nonneg _)
  rw [show (1 / Real.sqrt (1 + Real.cos θ)) * (|S₁| / Real.sqrt a₁) -
      (1 / Real.sqrt 2) * Real.sqrt (a₂ / M) =
    (1 / Real.sqrt (1 + Real.cos θ) - 1 / Real.sqrt 2) * (|S₁| / Real.sqrt a₁) +
      (1 / Real.sqrt 2) * (|S₁| / Real.sqrt a₁ - Real.sqrt (a₂ / M)) by ring]
  have htri := abs_add_le
    ((1 / Real.sqrt (1 + Real.cos θ) - 1 / Real.sqrt 2) * (|S₁| / Real.sqrt a₁))
    ((1 / Real.sqrt 2) * (|S₁| / Real.sqrt a₁ - Real.sqrt (a₂ / M)))
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |S₁| / Real.sqrt a₁),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)] at htri
  exact htri.trans ((add_le_add (mul_le_mul hinv_diff hS1_le (by positivity) h1m_nn)
    (mul_le_mul hinv2_le hS1_abs_diff (by positivity) zero_le_one)).trans_eq (by ring))

end DartReversalAndOverlaps

/-! ### 4. Uniform Projection and Finding-Probability Transfer -/

section FindingProbTransfer

private lemma normSq_add_three_le (z₁ z₂ z₃ : ℂ) :
    Complex.normSq (z₁ + z₂ + z₃) ≤
      3 * (Complex.normSq z₁ + Complex.normSq z₂ + Complex.normSq z₃) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (z₁.re - z₂.re), sq_nonneg (z₂.re - z₃.re), sq_nonneg (z₃.re - z₁.re),
    sq_nonneg (z₁.im - z₂.im), sq_nonneg (z₂.im - z₃.im), sq_nonneg (z₃.im - z₁.im)]

private lemma sum_normSq_pert_bound {ι : Type*} [Fintype ι] {c ε C_δ C_P2 C_r C_perp : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : |c| ≤ 1) (δ P₂ : ι → ℝ) (r : ι → ℂ)
    (hδ : ∀ i, |δ i| ≤ C_δ * ε) (hP2 : ∀ i, |P₂ i| ≤ C_P2 * Real.sqrt ε)
    (hP2_sum : ∑ i : ι, P₂ i = 0) (hr_sum : ‖∑ i : ι, r i‖ ≤ C_r * ε)
    (hr_sq : ∑ i : ι, Complex.normSq (r i) ≤ C_perp * ε) :
    |(∑ i : ι, Complex.normSq ((c : ℂ) + ((δ i : ℂ) + (P₂ i : ℂ) + r i))) -
        (Fintype.card ι : ℝ) * c ^ 2| ≤
      (2 * ((Fintype.card ι : ℝ) * C_δ + C_r) +
        3 * ((Fintype.card ι : ℝ) * C_δ ^ 2 + (Fintype.card ι : ℝ) * C_P2 ^ 2 + C_perp)) * ε := by
  let e : ι → ℂ := fun i ↦ (δ i : ℂ) + (P₂ i : ℂ) + r i; set N : ℝ := (Fintype.card ι : ℝ)
  have hterm (i : ι) :
      Complex.normSq ((c : ℂ) + e i) = c ^ 2 + 2 * c * (e i).re + Complex.normSq (e i) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_add]; ring
  rw [show (∑ i : ι, Complex.normSq ((c : ℂ) + e i)) - N * c ^ 2 =
      2 * c * (∑ i : ι, e i).re + ∑ i : ι, Complex.normSq (e i) by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Complex.re_sum, N]; ring]
  have hre : (∑ i : ι, e i).re = (∑ i : ι, δ i) + (∑ i : ι, r i).re := by
    simp [e, Finset.sum_add_distrib, Complex.re_sum, hP2_sum]
  have hδ_sum : |∑ i : ι, δ i| ≤ N * C_δ * ε := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hδ i).trans (by simp [N, mul_assoc]))
  have hlin : |2 * c * (∑ i : ι, e i).re| ≤ 2 * (N * C_δ + C_r) * ε := by
    rw [abs_mul, abs_mul, abs_two, hre]
    have htri := (abs_add_le _ _).trans
      (add_le_add hδ_sum ((Complex.abs_re_le_norm _).trans hr_sum))
    nlinarith [abs_nonneg ((∑ i : ι, δ i) + (∑ i : ι, r i).re)]
  have hquad : ∑ i : ι, Complex.normSq (e i) ≤ 3 * (N * C_δ ^ 2 + N * C_P2 ^ 2 + C_perp) * ε := by
    have h3 : ∑ i : ι, Complex.normSq (e i) ≤
        3 * ((∑ i : ι, δ i ^ 2) + (∑ i : ι, P₂ i ^ 2) + ∑ i : ι, Complex.normSq (r i)) :=
      (Finset.sum_le_sum fun i _ ↦ by
        have hi := normSq_add_three_le (δ i : ℂ) (P₂ i : ℂ) (r i)
        simpa only [Complex.normSq_ofReal, ← sq] using hi).trans_eq
        (by simp only [← Finset.mul_sum, Finset.sum_add_distrib])
    have hδ_sq : ∑ i : ι, δ i ^ 2 ≤ N * C_δ ^ 2 * ε := by
      have h1 : ∑ i : ι, δ i ^ 2 ≤ (N * C_δ ^ 2) * ε ^ 2 := (Finset.sum_le_sum fun i _ ↦
        le_of_eq_of_le (sq_abs _).symm (pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2)).trans_eq
        (by simp [N]; ring)
      exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hP2_sq : ∑ i : ι, P₂ i ^ 2 ≤ N * C_P2 ^ 2 * ε := (Finset.sum_le_sum fun i _ ↦
      le_of_eq_of_le (sq_abs _).symm (pow_le_pow_left₀ (abs_nonneg _) (hP2 i) 2)).trans_eq
      (by simp [mul_pow, Real.sq_sqrt hε.le, N]; ring)
    linarith
  exact (abs_add_le _ _).trans
    (by rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)]; linarith)

private lemma norm_sum_star_mul_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ i : ι, star (u i) * v i‖ ^ 2 ≤
      (∑ i : ι, Complex.normSq (u i)) * (∑ i : ι, Complex.normSq (v i)) := by
  have htri : ‖∑ i : ι, star (u i) * v i‖ ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
  have hnorm_sq (w : ι → ℂ) : (∑ i : ι, ‖w i‖ ^ 2) = ∑ i : ι, Complex.normSq (w i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  rw [hnorm_sq u, hnorm_sq v] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

private lemma mulVec_pow_of_eigenvector {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) {v : α → ℂ} {μ : ℂ} (hv : M *ᵥ v = μ • v) :
    ∀ t : ℕ, (M ^ t) *ᵥ v = (μ ^ t) • v
  | 0 => by simp
  | t + 1 => by
      rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
        mulVec_pow_of_eigenvector M hv t, smul_smul, pow_succ']

private lemma exp_I_comb_fst (θ τ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (Complex.exp (Complex.I * (τ : ℂ)) * (1 - Complex.exp (-Complex.I * (θ : ℂ))) *
        (1 - Complex.exp (Complex.I * (θ : ℂ))) +
      Complex.exp (-Complex.I * (τ : ℂ)) * (1 - Complex.exp (Complex.I * (θ : ℂ))) *
        (1 - Complex.exp (-Complex.I * (θ : ℂ)))) /
        ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) = ((2 / (1 + Real.cos θ) * Real.cos τ : ℝ) : ℂ) := by
  have hnum :
      Complex.exp (Complex.I * (τ : ℂ)) * (1 - Complex.exp (-Complex.I * (θ : ℂ))) *
          (1 - Complex.exp (Complex.I * (θ : ℂ))) +
        Complex.exp (-Complex.I * (τ : ℂ)) * (1 - Complex.exp (Complex.I * (θ : ℂ))) *
          (1 - Complex.exp (-Complex.I * (θ : ℂ))) =
      ((4 * (1 - Real.cos θ) * Real.cos τ : ℝ) : ℂ) := by
    rw [exp_ofReal_mul_I_eq τ, exp_neg_ofReal_mul_I_eq τ,
      exp_ofReal_mul_I_eq θ, exp_neg_ofReal_mul_I_eq θ]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    linear_combination 2 * (Real.cos τ : ℂ) * hsc -
      2 * (Real.cos τ : ℂ) * (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  rw [hnum, ← Complex.ofReal_div]; congr 1
  have hsin_sq : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have h1m : 1 - Real.cos θ ≠ 0 := fun h0 ↦ hsin (sq_eq_zero_iff.mp (by rw [hsin_sq, h0, zero_mul]))
  have h1p : 1 + Real.cos θ ≠ 0 := fun h0 ↦ hsin (sq_eq_zero_iff.mp (by rw [hsin_sq, h0, mul_zero]))
  rw [hsin_sq]; field_simp [h1m, h1p]; ring

private lemma exp_I_comb_diff (θ τ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (Complex.exp (Complex.I * (τ : ℂ)) * (1 - Complex.exp (-Complex.I * (θ : ℂ))) +
      Complex.exp (-Complex.I * (τ : ℂ)) * (1 - Complex.exp (Complex.I * (θ : ℂ)))) /
        ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) =
      ((Real.cos τ / (1 + Real.cos θ) - Real.sin τ / Real.sin θ : ℝ) : ℂ) := by
  have hnum :
      Complex.exp (Complex.I * (τ : ℂ)) * (1 - Complex.exp (-Complex.I * (θ : ℂ))) +
        Complex.exp (-Complex.I * (τ : ℂ)) * (1 - Complex.exp (Complex.I * (θ : ℂ))) =
      ((2 * (Real.cos τ * (1 - Real.cos θ) - Real.sin τ * Real.sin θ) : ℝ) : ℂ) := by
    rw [exp_ofReal_mul_I_eq τ, exp_neg_ofReal_mul_I_eq τ,
      exp_ofReal_mul_I_eq θ, exp_neg_ofReal_mul_I_eq θ]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination 2 * (Real.sin τ : ℂ) * (Real.sin θ : ℂ) * Complex.I_sq
  rw [hnum, ← Complex.ofReal_div]; congr 1
  have hsin_sq : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have h1p : 1 + Real.cos θ ≠ 0 := fun h0 ↦ hsin (sq_eq_zero_iff.mp (by rw [hsin_sq, h0, mul_zero]))
  field_simp [hsin, h1p]; linear_combination -Real.cos τ * hsin_sq

private noncomputable def fpCPerp (a₁ a₂ C_f : ℝ) : ℝ :=
  2 / (a₁ + a₂) + |C_f| * (2 * Real.sqrt a₁ + a₁ * |C_f|)

private noncomputable def fpCDelta (a₁ a₂ C_f : ℝ) : ℝ :=
  let r := 1 / a₁ + 1 / a₂
  2 * Real.sqrt a₁ / (a₁ + a₂) ^ 2 +
    ((3 * r / 2) * (1 + Real.sqrt a₁ * |C_f|) * (1 + |C_f|) +
      Real.sqrt a₁ * |C_f| * (1 + |C_f|) + |C_f|)

private noncomputable def fpCP2 (a₁ a₂ C_f : ℝ) : ℝ :=
  4 * (1 + Real.sqrt a₁ * |C_f|) * Real.sqrt (2 / (1 / a₁ + 1 / a₂)) * |C_f|

private noncomputable def fpC1 (a₁ a₂ C_f : ℝ) : ℝ :=
  let C_perp := fpCPerp a₁ a₂ C_f; let C_δ := fpCDelta a₁ a₂ C_f; let C_P2 := fpCP2 a₁ a₂ C_f
  2 * (a₁ * C_δ + Real.sqrt a₁ * C_perp) + 3 * (a₁ * C_δ ^ 2 + a₁ * C_P2 ^ 2 + C_perp)

private noncomputable def fpC2 (a₁ a₂ C_f : ℝ) : ℝ :=
  let C_perp := fpCPerp a₁ a₂ C_f; let C_δ := fpCDelta a₁ a₂ C_f; let C_P2 := fpCP2 a₁ a₂ C_f
  2 * (a₂ * C_δ + (Real.sqrt a₁ * C_perp + 2 * Real.sqrt C_perp)) +
    3 * (a₂ * C_δ ^ 2 + a₂ * C_P2 ^ 2 + C_perp)

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

private noncomputable def bridgeProjEvolved (ε θ : ℝ) (f : V₁ ⊕ V₂ → ℝ) (t : ℕ) :
    (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ :=
  let φ₁ := stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε; let ψ₀ := (initialState H₁ H₂ ξ₁ ξ₂).ofLp
  let φp := liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ 1 f
  let φm := liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ (-1) f
  fun a ↦ (∑ b, star (φ₁ b) * ψ₀ b) * φ₁ a +
    Complex.exp (Complex.I * (θ : ℂ)) ^ t * (∑ b, star (φp b) * ψ₀ b) * φp a +
    Complex.exp (-Complex.I * (θ : ℂ)) ^ t * (∑ b, star (φm b) * ψ₀ b) * φm a

private noncomputable def bridgeRemEvolved (ε θ : ℝ) (f : V₁ ⊕ V₂ → ℝ) (t : ℕ) :
    (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ :=
  fun a ↦ ((bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) *ᵥ (initialState H₁ H₂ ξ₁ ξ₂).ofLp) a -
    bridgeProjEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t a

private lemma proj_evolved_on_unit_weight
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    {ε θ : ℝ} (hε : 0 < ε) (hsin : Real.sin θ ≠ 0) (f : V₁ ⊕ V₂ → ℝ) (t : ℕ)
    (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) (hwa : bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a = 1) :
    let a₁ : ℝ := Fintype.card H₁.Dart; let a₂ : ℝ := Fintype.card H₂.Dart
    let S₁ : ℝ := ∑ d₁ : H₁.Dart, f (.inl d₁.fst); let τ : ℝ := (t : ℝ) * θ
    bridgeProjEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t a =
      ((Real.sqrt a₁ / (a₁ + a₂ + 2 * ε) +
        (2 / (1 + Real.cos θ)) * (S₁ / Real.sqrt a₁) * Real.cos τ * f a.fst +
        (S₁ / Real.sqrt a₁) * (Real.cos τ / (1 + Real.cos θ) - Real.sin τ / Real.sin θ) *
          (f a.snd - f a.fst) : ℝ) : ℂ) := by
  intro a₁ a₂ S₁ τ
  have ha₁ : 0 < a₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have hD : 0 < a₁ + a₂ + 2 * ε := by positivity
  dsimp only [bridgeProjEvolved]
  have hterm1 :
      (∑ b, star (stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε b) * (initialState H₁ H₂ ξ₁ ξ₂).ofLp b) *
          stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε a =
        ((Real.sqrt a₁ / (a₁ + a₂ + 2 * ε) : ℝ) : ℂ) := by
    rw [inner_stationaryEvolutionVec_initialState H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hε.le,
      stationaryEvolutionVec_apply, hwa, Real.sqrt_one, Complex.ofReal_one, Real.sqrt_div ha₁.le,
      Complex.ofReal_div, Complex.ofReal_div]
    have hsq : ((a₁ + a₂ + 2 * ε : ℝ) : ℂ) =
        (Real.sqrt (a₁ + a₂ + 2 * ε) : ℂ) * (Real.sqrt (a₁ + a₂ + 2 * ε) : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt hD.le).symm
    change ((Real.sqrt a₁ : ℂ) / (Real.sqrt (a₁ + a₂ + 2 * ε) : ℂ)) *
        (1 / (Real.sqrt (a₁ + a₂ + 2 * ε) : ℂ)) = _; rw [hsq]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne']
  have hexp_t (c : ℂ) : Complex.exp (c * (θ : ℂ)) ^ t = Complex.exp (c * (τ : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; simp only [τ]; push_cast; ring
  let eP := Complex.exp (Complex.I * (θ : ℂ)); let eM := Complex.exp (-Complex.I * (θ : ℂ))
  let ePt := Complex.exp (Complex.I * (τ : ℂ)); let eMt := Complex.exp (-Complex.I * (τ : ℂ))
  have hprod_split :
      eP ^ t * (∑ b, star (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ 1 f b) *
          (initialState H₁ H₂ ξ₁ ξ₂).ofLp b) * liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ 1 f a +
        eM ^ t * (∑ b, star (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ (-1) f b) *
          (initialState H₁ H₂ ξ₁ ξ₂).ofLp b) * liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ (-1) f a =
      ((S₁ / Real.sqrt a₁ : ℝ) : ℂ) *
        (((ePt * (1 - eM) * (1 - eP) + eMt * (1 - eP) * (1 - eM)) /
            ((2 * Real.sin θ ^ 2 : ℝ) : ℂ)) * (f a.fst : ℂ) +
         ((ePt * (1 - eM) + eMt * (1 - eP)) /
            ((2 * Real.sin θ ^ 2 : ℝ) : ℂ)) * ((f a.snd : ℂ) - (f a.fst : ℂ))) := by
    rw [show eP ^ t = ePt from hexp_t Complex.I, show eM ^ t = eMt from hexp_t (-Complex.I),
      inner_liftedEvolutionVec_initialState H₁ H₂ ξ₁ ξ₂ ε θ 1 f,
      inner_liftedEvolutionVec_initialState H₁ H₂ ξ₁ ξ₂ ε θ (-1) f]
    simp only [liftedEvolutionVec_apply, hwa, Real.sqrt_one, Complex.ofReal_one, one_mul,
      Complex.ofReal_neg, neg_mul, neg_neg, a₁, S₁, eP, eM]
    have hmul_den : ((Real.sqrt 2 * Real.sin θ * Real.sqrt (Fintype.card H₁.Dart) : ℝ) : ℂ) =
        ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) * (Real.sqrt (Fintype.card H₁.Dart) : ℂ) := by
      simp only [Complex.ofReal_mul]
    have h2_sq : ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) ^ 2 = ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast (show (Real.sqrt 2 * Real.sin θ) ^ 2 = 2 * Real.sin θ ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by norm_num)])
    rw [hmul_den, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha₁).ne',
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' hsin),
      Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin))]
    rw [h2_sq, mul_comm (Real.sin θ ^ 2) 2]; ring
  rw [add_assoc, hterm1, hprod_split, exp_I_comb_fst θ τ hsin, exp_I_comb_diff θ τ hsin]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]; ring

private lemma orth_remainder_l2_eq
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    {f : V₁ ⊕ V₂ → ℝ} (hf : bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ f = Real.cos θ • f)
    (hnorm : ∑ x : V₁ ⊕ V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * f x ^ 2 = 1) (t : ℕ) :
    let φ₁ := stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε
    let ψ₀ := (initialState H₁ H₂ ξ₁ ξ₂).ofLp
    let α₁ : ℂ := ∑ b, star (φ₁ b) * ψ₀ b
    let αp : ℂ := ∑ b, star (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ 1 f b) * ψ₀ b
    let αm : ℂ := ∑ b, star (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ (-1) f b) * ψ₀ b
    let r_t := bridgeRemEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t
    (∑ a, Complex.normSq (r_t a)) =
        1 - Complex.normSq α₁ - Complex.normSq αp - Complex.normSq αm ∧
      star φ₁ ⬝ᵥ r_t = 0 ∧ ‖star ψ₀ ⬝ᵥ r_t‖ ≤ ∑ a, Complex.normSq (r_t a) := by
  intro φ₁ ψ₀ α₁ αp αm r_t
  set U := bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε
  set φp := liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ 1 f
  set φm := liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ (-1) f
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hU_mem := bridgeEvolution_mem_unitaryGroup H₁ H₂ ξ₁ ξ₂ hε.le
  have hφ1_eig : U *ᵥ φ₁ = (1 : ℂ) • φ₁ := by
    rw [one_smul]; exact bridgeEvolution_mulVec_stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁
      hconn₂ h2₂ hε
  have hφp_eig : U *ᵥ φp = Complex.exp (Complex.I * (θ : ℂ)) • φp := by
    simpa [φp] using bridgeEvolution_mulVec_liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ hε (s := 1)
      (by norm_num) f hf
  have hφm_eig : U *ᵥ φm = Complex.exp (-Complex.I * (θ : ℂ)) • φm := by
    simpa [φm] using bridgeEvolution_mulVec_liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ hε (s := -1)
      (by norm_num) f hf
  have hne1p : (1 : ℂ) ≠ Complex.exp (Complex.I * (θ : ℂ)) := fun h ↦ by
    have := congrArg Complex.im h; rw [Complex.one_im, exp_ofReal_mul_I_im] at this; linarith
  have hne1m : (1 : ℂ) ≠ Complex.exp (-Complex.I * (θ : ℂ)) := fun h ↦ by
    have := congrArg Complex.im h; rw [Complex.one_im, exp_neg_ofReal_mul_I_im] at this; linarith
  have hnepm : Complex.exp (Complex.I * (θ : ℂ)) ≠ Complex.exp (-Complex.I * (θ : ℂ)) := fun h ↦
    by have := congrArg Complex.im h; rw [exp_ofReal_mul_I_im, exp_neg_ofReal_mul_I_im] at this
       linarith
  have hdot_symm {u v : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ} (h : star u ⬝ᵥ v = 0) :
      star v ⬝ᵥ u = 0 := by
    have hc : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by simp [dotProduct, star_sum, mul_comm]
    rw [← hc, h, star_zero]
  have h1p : star φ₁ ⬝ᵥ φp = 0 := unitary_eigenvector_inner_eq_zero hU_mem hφ1_eig hφp_eig hne1p
  have h1m : star φ₁ ⬝ᵥ φm = 0 := unitary_eigenvector_inner_eq_zero hU_mem hφ1_eig hφm_eig hne1m
  have hpm : star φp ⬝ᵥ φm = 0 := unitary_eigenvector_inner_eq_zero hU_mem hφp_eig hφm_eig hnepm
  have hp1 := hdot_symm h1p; have hm1 := hdot_symm h1m; have hmp := hdot_symm hpm
  have hdot_norm (v : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ) :
      star v ⬝ᵥ v = ((∑ a, Complex.normSq (v a) : ℝ) : ℂ) := by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self, mul_comm]
  have h11 : star φ₁ ⬝ᵥ φ₁ = 1 := by
    rw [hdot_norm, sum_normSq_stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hε.le,
      Complex.ofReal_one]
  have hnorm_l (s : ℝ) (hs : s ^ 2 = 1) :
      let φ := liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ s f; star φ ⬝ᵥ φ = 1 := by
    intro φ; rw [hdot_norm, sum_normSq_liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ hε hsin_pos.ne' hs f hf hnorm,
      Complex.ofReal_one]
  have hpp : star φp ⬝ᵥ φp = 1 := hnorm_l 1 (by norm_num)
  have hmm : star φm ⬝ᵥ φm = 1 := hnorm_l (-1) (by norm_num)
  let ψ_sub : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ := α₁ • φ₁ + αp • φp + αm • φm
  let ψ_perp : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ := ψ₀ - ψ_sub
  have hdecomp : ψ₀ = ψ_sub + ψ_perp := (add_sub_cancel ψ_sub ψ₀).symm
  have hr_eq : r_t = (U ^ t) *ᵥ ψ_perp := by
    have hpt : (U ^ t) *ᵥ ψ_sub = bridgeProjEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t := by
      simp only [ψ_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
        mulVec_pow_of_eigenvector U hφ1_eig t, mulVec_pow_of_eigenvector U hφp_eig t,
        mulVec_pow_of_eigenvector U hφm_eig t, one_pow, one_smul]
      ext a; simp only [bridgeProjEvolved, α₁, αp, αm, φ₁, φp, φm, ψ₀, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    ext a; simp only [r_t, bridgeRemEvolved, ψ_perp, U, ψ₀, Matrix.mulVec_sub, Pi.sub_apply, hpt]
  have horth1 : star φ₁ ⬝ᵥ ψ_perp = 0 := by
    simp only [ψ_perp, ψ_sub, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      h11, h1p, h1m, mul_one, mul_zero, add_zero]; exact sub_self _
  have horthp : star φp ⬝ᵥ ψ_perp = 0 := by
    simp only [ψ_perp, ψ_sub, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hp1, hpp, hpm, mul_one, mul_zero, zero_add, add_zero]; exact sub_self _
  have horthm : star φm ⬝ᵥ ψ_perp = 0 := by
    simp only [ψ_perp, ψ_sub, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hm1, hmp, hmm, mul_one, mul_zero, zero_add]; exact sub_self _
  have hnorm_r_eq : (∑ a, Complex.normSq (r_t a)) =
      1 - Complex.normSq α₁ - Complex.normSq αp - Complex.normSq αm := by
    have hinner_r : star r_t ⬝ᵥ r_t = star ψ_perp ⬝ᵥ ψ_perp := by
      rw [hr_eq]; exact unitary_mulVec_inner (pow_mem hU_mem t) ψ_perp ψ_perp
    have hsub_perp : star ψ_sub ⬝ᵥ ψ_perp = 0 := by
      simp [ψ_sub, star_add, star_smul, add_dotProduct, smul_dotProduct, horth1, horthp, horthm]
    have hsub_sub : star ψ_sub ⬝ᵥ ψ_sub =
        (Complex.normSq α₁ : ℂ) + (Complex.normSq αp : ℂ) + (Complex.normSq αm : ℂ) := by
      simp only [ψ_sub, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h11, h1p, h1m, hp1, hpp, hpm, hm1, hmp, hmm, mul_one,
        mul_zero, add_zero, zero_add, Complex.star_def, Complex.mul_conj]
    have h00 : star ψ₀ ⬝ᵥ ψ₀ = 1 := by
      rw [hdot_norm]; have hn0 := normSq_initialState H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁
      rw [PiLp.norm_sq_eq_of_L2] at hn0
      simp only [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)] at hn0
      rw [hn0, Complex.ofReal_one]
    have hpyth : star ψ₀ ⬝ᵥ ψ₀ = star ψ_sub ⬝ᵥ ψ_sub + star ψ_perp ⬝ᵥ ψ_perp := by
      conv_lhs => rw [hdecomp]
      simp [star_add, add_dotProduct, dotProduct_add, hsub_perp, hdot_symm hsub_perp]
    exact_mod_cast (show ((∑ a, Complex.normSq (r_t a) : ℝ) : ℂ) =
        ((1 - Complex.normSq α₁ - Complex.normSq αp - Complex.normSq αm : ℝ) : ℂ) by
      rw [← hdot_norm, hinner_r]; push_cast; linear_combination h00 - hpyth - hsub_sub)
  have hrt_orth (φ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ) (μ : ℂ) (hμ : μ ≠ 0)
      (heig : U *ᵥ φ = μ • φ) (horth : star φ ⬝ᵥ ψ_perp = 0) : star φ ⬝ᵥ r_t = 0 := by
    have h1 : star ((U ^ t) *ᵥ φ) ⬝ᵥ r_t = 0 := by
      rw [hr_eq]; exact (unitary_mulVec_inner (pow_mem hU_mem t) φ ψ_perp).trans horth
    rw [mulVec_pow_of_eigenvector U heig t, star_smul, smul_dotProduct, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (pow_ne_zero t hμ))
  have hr_orth1 := hrt_orth φ₁ 1 one_ne_zero hφ1_eig horth1
  have hsub_r : star ψ_sub ⬝ᵥ r_t = 0 := by
    simp [ψ_sub, star_add, star_smul, add_dotProduct, smul_dotProduct, hr_orth1,
      hrt_orth φp _ (Complex.exp_ne_zero _) hφp_eig horthp,
      hrt_orth φm _ (Complex.exp_ne_zero _) hφm_eig horthm]
  have hψ0_r : star ψ₀ ⬝ᵥ r_t = star ψ_perp ⬝ᵥ r_t := by
    conv_lhs => rw [hdecomp]; simp [star_add, add_dotProduct, hsub_r]
  have hsum_r_eq_perp : (∑ a, Complex.normSq (ψ_perp a)) = ∑ a, Complex.normSq (r_t a) := by
    have h := unitary_mulVec_inner (pow_mem hU_mem t) ψ_perp ψ_perp; rw [← hr_eq] at h
    exact (Complex.ofReal_inj.mp (by rw [← hdot_norm, ← hdot_norm]; exact h)).symm
  have hψ0_r_le : ‖star ψ₀ ⬝ᵥ r_t‖ ≤ ∑ a, Complex.normSq (r_t a) := by
    rw [hψ0_r]; have hcs := norm_sum_star_mul_sq_le ψ_perp r_t; rw [hsum_r_eq_perp, ← sq] at hcs
    have hnn := Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ Complex.normSq_nonneg (r_t a)
    change ‖∑ a, star (ψ_perp a) * r_t a‖ ≤ _
    nlinarith [norm_nonneg (∑ a, star (ψ_perp a) * r_t a)]
  exact ⟨hnorm_r_eq, hr_orth1, hψ0_r_le⟩

private lemma orth_remainder_bounds
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε θ C_f : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    {f f₀ : V₁ ⊕ V₂ → ℝ} (hf : bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ f = Real.cos θ • f)
    (hnorm : ∑ x : V₁ ⊕ V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * f x ^ 2 = 1)
    (hf₀_inl : ∀ u : V₁, f₀ (.inl u) = -Real.sqrt ((Fintype.card H₂.Dart : ℝ) /
      ((Fintype.card H₁.Dart : ℝ) * ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))))
    (hdiff : ∀ x : V₁ ⊕ V₂, |f x - f₀ x| ≤ C_f * ε) (t : ℕ) :
    let a₁ : ℝ := Fintype.card H₁.Dart; let a₂ : ℝ := Fintype.card H₂.Dart
    let C_perp : ℝ := fpCPerp a₁ a₂ C_f
    (∑ a, Complex.normSq (bridgeRemEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t a)) ≤ C_perp * ε ∧
      ‖∑ d₁ : H₁.Dart, bridgeRemEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t
          ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁))‖ ≤ Real.sqrt a₁ * C_perp * ε ∧
      ‖∑ d₂ : H₂.Dart, bridgeRemEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t
          ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂)))‖ ≤
        (Real.sqrt a₁ * C_perp + 2 * Real.sqrt C_perp) * ε := by
  intro a₁ a₂ C_perp
  let bd := (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm
  let bT := bd (.inr (.inr true)); let bF := bd (.inr (.inr false))
  set φ₁ := stationaryEvolutionVec H₁ H₂ ξ₁ ξ₂ ε; set ψ₀ := (initialState H₁ H₂ ξ₁ ξ₂).ofLp
  set α₁ : ℂ := ∑ b, star (φ₁ b) * ψ₀ b
  set αp : ℂ := ∑ b, star (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ 1 f b) * ψ₀ b
  set αm : ℂ := ∑ b, star (liftedEvolutionVec H₁ H₂ ξ₁ ξ₂ ε θ (-1) f b) * ψ₀ b
  set r_t := bridgeRemEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t
  have ha₁ : 0 < a₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ : 0 < a₂ := card_dart_pos_of_connected H₂ hconn₂ h2₂
  have hM : 0 < a₁ + a₂ := by positivity
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  obtain ⟨hnorm_r_eq, hr_orth1, hψ0_r_sum⟩ :=
    orth_remainder_l2_eq H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε hθ0 hθ1 hf hnorm t
  obtain ⟨hCf, hS10_div, hS1_diff_div⟩ :=
    sum_f_inl_bounds H₁ H₂ hconn₁ h2₁ hconn₂ h2₂ hε hf₀_inl hdiff
  have hnorm_r_le : (∑ a, Complex.normSq (r_t a)) ≤ C_perp * ε := by
    rw [hnorm_r_eq]
    have hα1_ge : a₁ / (a₁ + a₂) - (2 / (a₁ + a₂)) * ε ≤ Complex.normSq α₁ := by
      rw [show α₁ = (Real.sqrt (a₁ / (a₁ + a₂ + 2 * ε)) : ℂ) from
        inner_stationaryEvolutionVec_initialState H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hε.le,
        Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
      have hD : 0 < a₁ + a₂ + 2 * ε := by positivity
      have hdiff1 : a₁ / (a₁ + a₂) - a₁ / (a₁ + a₂ + 2 * ε) =
          2 * a₁ * ε / ((a₁ + a₂) * (a₁ + a₂ + 2 * ε)) := by field_simp [hM.ne', hD.ne']; ring
      have hle1 : 2 * a₁ * ε / ((a₁ + a₂) * (a₁ + a₂ + 2 * ε)) ≤ (2 / (a₁ + a₂)) * ε := by
        rw [div_le_iff₀ (by positivity), show (2 / (a₁ + a₂)) * ε * ((a₁ + a₂) *
          (a₁ + a₂ + 2 * ε)) = 2 * (a₁ + a₂ + 2 * ε) * ε by field_simp [hM.ne']]; nlinarith
      linarith
    set S₁ : ℝ := ∑ d₁ : H₁.Dart, f (.inl d₁.fst); set S10 : ℝ := ∑ d₁ : H₁.Dart, f₀ (.inl d₁.fst)
    have hS10_sq : (S10 / Real.sqrt a₁) ^ 2 = a₂ / (a₁ + a₂) := by
      rw [hS10_div, neg_sq, Real.sq_sqrt (by positivity)]
    have hS10_abs : |S10 / Real.sqrt a₁| ≤ 1 := by
      rw [hS10_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one hM).mpr (by linarith))
    have hS1_sq_diff :
        |S₁ ^ 2 / a₁ - a₂ / (a₁ + a₂)| ≤ C_f * (2 * Real.sqrt a₁ + a₁ * C_f) * ε := by
      rw [show S₁ ^ 2 / a₁ = (S₁ / Real.sqrt a₁) ^ 2 by rw [div_pow, Real.sq_sqrt ha₁.le],
        ← hS10_sq, show (S₁ / Real.sqrt a₁) ^ 2 - (S10 / Real.sqrt a₁) ^ 2 = ((S₁ - S10) /
          Real.sqrt a₁) * ((S₁ - S10) / Real.sqrt a₁ + 2 * (S10 / Real.sqrt a₁)) by ring,
        abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr ha₁)]
      have hadd : |(S₁ - S10) / Real.sqrt a₁ + 2 * (S10 / Real.sqrt a₁)| ≤
          2 + Real.sqrt a₁ * C_f := by
        have h1 := mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg a₁) hCf) hε1
        have h2 := abs_add_le ((S₁ - S10) / Real.sqrt a₁) (2 * (S10 / Real.sqrt a₁))
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr ha₁), abs_mul, abs_two] at h2; linarith
      calc _ ≤ (Real.sqrt a₁ * C_f * ε) * (2 + Real.sqrt a₁ * C_f) :=
            mul_le_mul hS1_diff_div hadd (abs_nonneg _) (by positivity)
        _ = C_f * (2 * Real.sqrt a₁ + Real.sqrt a₁ ^ 2 * C_f) * ε := by ring
        _ = C_f * (2 * Real.sqrt a₁ + a₁ * C_f) * ε := by rw [Real.sq_sqrt ha₁.le]
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
    have hinv_ge : (1 / 2 : ℝ) ≤ 1 / (1 + Real.cos θ) := by
      rw [div_le_div_iff₀ two_pos (by linarith)]; linarith [Real.cos_le_one θ]
    have hpm_ge : a₂ / (a₁ + a₂) - C_f * (2 * Real.sqrt a₁ + a₁ * C_f) * ε ≤
        Complex.normSq αp + Complex.normSq αm := by
      rw [show Complex.normSq αp = (1 / (1 + Real.cos θ)) * (S₁ ^ 2 / a₁) from
          normSq_inner_liftedEvolutionVec_initialState H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁
            hsin_pos.ne' (s := 1) (by norm_num) ε f,
        show Complex.normSq αm = (1 / (1 + Real.cos θ)) * (S₁ ^ 2 / a₁) from
          normSq_inner_liftedEvolutionVec_initialState H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁
            hsin_pos.ne' (s := -1) (by norm_num) ε f]
      nlinarith [hinv_ge, show 0 ≤ S₁ ^ 2 / a₁ by positivity, (abs_sub_le_iff.mp hS1_sq_diff).2]
    have hsum_frac : a₁ / (a₁ + a₂) + a₂ / (a₁ + a₂) = 1 := by rw [← add_div, div_self hM.ne']
    have hCp_eq : C_perp * ε = (2 / (a₁ + a₂)) * ε + C_f * (2 * Real.sqrt a₁ + a₁ * C_f) * ε := by
      simp only [C_perp, fpCPerp, abs_of_nonneg hCf]; ring
    linarith
  have hψ0_r_le : ‖star ψ₀ ⬝ᵥ r_t‖ ≤ C_perp * ε := hψ0_r_sum.trans hnorm_r_le
  set sA1 : ℂ := ∑ d₁ : H₁.Dart, r_t (bd (.inl d₁))
  set sA2 : ℂ := ∑ d₂ : H₂.Dart, r_t (bd (.inr (.inl d₂)))
  have hA1_le : ‖sA1‖ ≤ Real.sqrt a₁ * C_perp * ε := by
    have hdot : star ψ₀ ⬝ᵥ r_t = ((Real.sqrt a₁ : ℂ))⁻¹ * sA1 := by
      change (∑ a, star (ψ₀ a) * r_t a) = _; rw [sum_bridgeDart_eq]
      simp [ψ₀, sA1, bd, ← Finset.mul_sum, a₁]
    rw [show sA1 = (Real.sqrt a₁ : ℂ) * (star ψ₀ ⬝ᵥ r_t) by
        rw [hdot, ← mul_assoc, mul_inv_cancel₀
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha₁).ne'), one_mul],
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left hψ0_r_le (Real.sqrt_nonneg _)
  have hA2_le : ‖sA2‖ ≤ (Real.sqrt a₁ * C_perp + 2 * Real.sqrt C_perp) * ε := by
    have hD : 0 < a₁ + a₂ + 2 * ε := by positivity
    have hCp_nn : 0 ≤ C_perp := by unfold C_perp fpCPerp; positivity
    have hsplit : (sA1 + sA2) + (Real.sqrt ε : ℂ) * (r_t bT + r_t bF) = 0 := by
      have h0 : (∑ a, star (φ₁ a) * r_t a) = 0 := hr_orth1; rw [sum_bridgeDart_eq] at h0
      simp only [φ₁, stationaryEvolutionVec_apply, bridgeWeight_symm_inl,
        bridgeWeight_symm_inr_inl, bridgeWeight_symm_inr_inr, Real.sqrt_one, Complex.ofReal_one,
        Complex.star_def, map_div₀, map_inv₀, Complex.conj_ofReal, one_div] at h0
      refine (mul_eq_zero.mp ?_).resolve_left
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'))
      rw [← h0]; simp only [Finset.mul_sum, mul_add, a₁, sA1, sA2, bT, bF, bd, div_eq_inv_mul]
      ring
    have hpt_le (a) : ‖r_t a‖ ≤ Real.sqrt C_perp * Real.sqrt ε := by
      rw [Complex.norm_def, ← Real.sqrt_mul hCp_nn]
      exact Real.sqrt_le_sqrt
        ((Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ _)).trans
          hnorm_r_le)
    have hbridge_le : ‖(Real.sqrt ε : ℂ) * (r_t bT + r_t bF)‖ ≤ 2 * Real.sqrt C_perp * ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc _ ≤ Real.sqrt ε * (Real.sqrt C_perp * Real.sqrt ε + Real.sqrt C_perp * Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (add_le_add (hpt_le bT) (hpt_le bF))) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt C_perp * (Real.sqrt ε * Real.sqrt ε) := by ring
        _ = 2 * Real.sqrt C_perp * ε := by rw [Real.mul_self_sqrt hε.le]
    rw [show sA2 = -sA1 + -((Real.sqrt ε : ℂ) * (r_t bT + r_t bF)) by linear_combination hsplit]
    have htri := norm_add_le (-sA1) (-((Real.sqrt ε : ℂ) * (r_t bT + r_t bF)))
    rw [norm_neg, norm_neg] at htri; linarith
  exact ⟨hnorm_r_le, hA1_le, hA2_le⟩

omit [DecidableEq V₁] [DecidableEq V₂] in
private lemma bridge_f_abs_bounds
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε C_f : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {f f₀ : V₁ ⊕ V₂ → ℝ}
    (hf₀_inl : ∀ u : V₁, f₀ (.inl u) = -Real.sqrt ((Fintype.card H₂.Dart : ℝ) /
      ((Fintype.card H₁.Dart : ℝ) * ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))))
    (hf₀_inr : ∀ w : V₂, f₀ (.inr w) = Real.sqrt ((Fintype.card H₁.Dart : ℝ) /
      ((Fintype.card H₂.Dart : ℝ) * ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))))
    (hdiff : ∀ x : V₁ ⊕ V₂, |f x - f₀ x| ≤ C_f * ε) :
    let a₁ : ℝ := Fintype.card H₁.Dart
    |(∑ d₁ : H₁.Dart, f₀ (.inl d₁.fst)) / Real.sqrt a₁| ≤ 1 ∧
      |(∑ d₁ : H₁.Dart, f (.inl d₁.fst)) / Real.sqrt a₁| ≤ 1 + Real.sqrt a₁ * C_f ∧
      ∀ x : V₁ ⊕ V₂, |f x| ≤ 1 + C_f := by
  intro a₁; set a₂ : ℝ := (Fintype.card H₂.Dart : ℝ)
  have ha₁ : 0 < a₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ : 0 < a₂ := card_dart_pos_of_connected H₂ hconn₂ h2₂
  have ha₁_ge1 : 1 ≤ a₁ := card_dart_ge_one H₁ hconn₁ h2₁
  have ha₂_ge1 : 1 ≤ a₂ := card_dart_ge_one H₂ hconn₂ h2₂
  have hM : 0 < a₁ + a₂ := add_pos ha₁ ha₂
  obtain ⟨hCf, hS10_div, hS1_diff⟩ :=
    sum_f_inl_bounds H₁ H₂ hconn₁ h2₁ hconn₂ h2₂ hε hf₀_inl hdiff
  set S₁ : ℝ := ∑ d₁ : H₁.Dart, f (.inl d₁.fst); set S10 : ℝ := ∑ d₁ : H₁.Dart, f₀ (.inl d₁.fst)
  have hS10_le1 : |S10 / Real.sqrt a₁| ≤ 1 := by
    rw [hS10_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hM).mpr (by linarith))
  have hS1_le : |S₁ / Real.sqrt a₁| ≤ 1 + Real.sqrt a₁ * C_f := by
    rw [show S₁ / Real.sqrt a₁ = S10 / Real.sqrt a₁ + (S₁ - S10) / Real.sqrt a₁ by ring]
    have h1 := (abs_add_le (S10 / Real.sqrt a₁) ((S₁ - S10) / Real.sqrt a₁)).trans_eq
      (by rw [abs_div (S₁ - S10), abs_of_pos (Real.sqrt_pos.mpr ha₁)])
    have h2 := mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg a₁) hCf) hε1; linarith
  refine ⟨hS10_le1, hS1_le, fun x ↦ ?_⟩
  have hf0 : |f₀ x| ≤ 1 := by
    rcases x with u | w
    · rw [hf₀_inl, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr (by nlinarith))
    · rw [hf₀_inr, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr (by nlinarith))
  rw [show f x = f₀ x + (f x - f₀ x) by ring]
  have htri := (abs_add_le (f₀ x) (f x - f₀ x)).trans (add_le_add hf0 (hdiff x))
  have hCfε := mul_le_of_le_one_right hCf hε1; linarith

private lemma bridge_delta_v_bound
    {a₁ a₂ ε θ C_f S₁ S10 f₀x fx τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hε : 0 < ε) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (h1m_hi : 1 - Real.cos θ ≤ (3 * (1 / a₁ + 1 / a₂) / 2) * ε)
    (hCf : 0 ≤ C_f) (hS10_le1 : |S10 / Real.sqrt a₁| ≤ 1)
    (hS1_le : |S₁ / Real.sqrt a₁| ≤ 1 + Real.sqrt a₁ * C_f) (hfx : |fx| ≤ 1 + C_f)
    (hS1_diff : |S₁ - S10| / Real.sqrt a₁ ≤ Real.sqrt a₁ * C_f * ε)
    (hdx : |fx - f₀x| ≤ C_f * ε) :
    |(Real.sqrt a₁ / (a₁ + a₂ + 2 * ε) - Real.sqrt a₁ / (a₁ + a₂)) +
      ((2 / (1 + Real.cos θ)) * (S₁ / Real.sqrt a₁) * fx -
        (S10 / Real.sqrt a₁) * f₀x) * Real.cos τ| ≤ fpCDelta a₁ a₂ C_f * ε := by
  set M : ℝ := a₁ + a₂; set r : ℝ := 1 / a₁ + 1 / a₂
  have hM : 0 < M := add_pos ha₁ ha₂
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have h1 : |Real.sqrt a₁ / (M + 2 * ε) - Real.sqrt a₁ / M| ≤ (2 * Real.sqrt a₁ / M ^ 2) * ε := by
    have hD : 0 < M + 2 * ε := by positivity
    rw [show Real.sqrt a₁ / (M + 2 * ε) - Real.sqrt a₁ / M =
        -(2 * Real.sqrt a₁ * ε / (M * (M + 2 * ε))) by field_simp [hD.ne', hM.ne']; ring,
      abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (mul_pos hM hD)]
    calc 2 * Real.sqrt a₁ * ε = (2 * Real.sqrt a₁ / M ^ 2) * ε * (M * M) := by field_simp [hM.ne']
      _ ≤ (2 * Real.sqrt a₁ / M ^ 2) * ε * (M * (M + 2 * ε)) := by gcongr; linarith
  have h2 : |2 / (1 + Real.cos θ) - 1| ≤ (3 * r / 2) * ε := by
    rw [show 2 / (1 + Real.cos θ) - 1 = (1 - Real.cos θ) / (1 + Real.cos θ) by
        field_simp [(by linarith : 1 + Real.cos θ ≠ 0)]; ring,
      abs_of_nonneg (div_nonneg (by linarith [Real.cos_le_one θ]) (by linarith))]
    exact (div_le_self (by linarith [Real.cos_le_one θ]) (by linarith)).trans h1m_hi
  set C_g : ℝ := (3 * r / 2) * (1 + Real.sqrt a₁ * C_f) * (1 + C_f) +
    Real.sqrt a₁ * C_f * (1 + C_f) + C_f
  have h3 : |(2 / (1 + Real.cos θ)) * (S₁ / Real.sqrt a₁) * fx -
      (S10 / Real.sqrt a₁) * f₀x| ≤ C_g * ε := by
    rw [show (2 / (1 + Real.cos θ)) * (S₁ / Real.sqrt a₁) * fx - (S10 / Real.sqrt a₁) * f₀x =
      (2 / (1 + Real.cos θ) - 1) * (S₁ / Real.sqrt a₁) * fx +
        ((S₁ - S10) / Real.sqrt a₁) * fx + (S10 / Real.sqrt a₁) * (fx - f₀x) by ring]
    have ha : |(2 / (1 + Real.cos θ) - 1) * (S₁ / Real.sqrt a₁) * fx| ≤
        (3 * r / 2) * (1 + Real.sqrt a₁ * C_f) * (1 + C_f) * ε := by
      rw [abs_mul, abs_mul]
      exact (by gcongr : _ ≤ ((3 * r / 2) * ε) * (1 + Real.sqrt a₁ * C_f) * (1 + C_f)).trans_eq
        (by ring)
    have hb : |((S₁ - S10) / Real.sqrt a₁) * fx| ≤ Real.sqrt a₁ * C_f * (1 + C_f) * ε := by
      rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr ha₁)]
      exact (by gcongr : _ ≤ (Real.sqrt a₁ * C_f * ε) * (1 + C_f)).trans_eq (by ring)
    have hc : |(S10 / Real.sqrt a₁) * (fx - f₀x)| ≤ C_f * ε := by
      rw [abs_mul]; exact (by gcongr : _ ≤ 1 * (C_f * ε)).trans_eq (one_mul _)
    have hCg_eq : C_g * ε = (3 * r / 2) * (1 + Real.sqrt a₁ * C_f) * (1 + C_f) * ε +
        Real.sqrt a₁ * C_f * (1 + C_f) * ε + C_f * ε := by simp only [C_g]; ring
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
  have hprod : |((2 / (1 + Real.cos θ)) * (S₁ / Real.sqrt a₁) * fx -
      (S10 / Real.sqrt a₁) * f₀x) * Real.cos τ| ≤ C_g * ε := by
    rw [abs_mul]; exact (mul_le_mul h3 (Real.abs_cos_le_one τ) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hCd_eq : fpCDelta a₁ a₂ C_f * ε = (2 * Real.sqrt a₁ / M ^ 2) * ε + C_g * ε := by
    simp only [fpCDelta, M, r, C_g, abs_of_nonneg hCf]; ring
  exact (abs_add_le _ _).trans (by linarith)

private lemma bridge_p2_bound
    {a₁ a₂ ε θ C_f S₁ τ fy fx : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hε : 0 < ε) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (h1m_lo : ((1 / a₁ + 1 / a₂) / 2) * ε ≤ 1 - Real.cos θ)
    (hCf : 0 ≤ C_f) (hS1_le : |S₁ / Real.sqrt a₁| ≤ 1 + Real.sqrt a₁ * C_f)
    (hfyx : |fy - fx| ≤ 2 * C_f * ε) :
    |(S₁ / Real.sqrt a₁) * (Real.cos τ / (1 + Real.cos θ) - Real.sin τ / Real.sin θ) *
      (fy - fx)| ≤ fpCP2 a₁ a₂ C_f * Real.sqrt ε := by
  set r : ℝ := 1 / a₁ + 1 / a₂; have hr_pos : 0 < r := by positivity
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hinv_sin_le : 1 / Real.sin θ ≤ Real.sqrt (2 / r) / Real.sqrt ε := by
    have hsin_lo : Real.sqrt (r / 2) * Real.sqrt ε ≤ Real.sin θ := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ r / 2), ← Real.sqrt_sq hsin_pos.le]
      refine Real.sqrt_le_sqrt ?_
      have hsq : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
        linarith [Real.sin_sq_add_cos_sq θ]
      nlinarith [h1m_lo]
    rw [show Real.sqrt (2 / r) = (Real.sqrt (r / 2))⁻¹ by rw [← Real.sqrt_inv, inv_div],
      one_div, div_eq_mul_inv, ← mul_inv]; exact inv_anti₀ (by positivity) hsin_lo
  have htrig : |Real.cos τ / (1 + Real.cos θ) - Real.sin τ / Real.sin θ| ≤
      2 * Real.sqrt (2 / r) / Real.sqrt ε := by
    have h1 : |Real.cos τ / (1 + Real.cos θ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (show 0 < 1 + Real.cos θ by linarith), div_le_one (by linarith)]
      exact (Real.abs_cos_le_one τ).trans (by linarith)
    have h2 : |Real.sin τ / Real.sin θ| ≤ 1 / Real.sin θ := by
      rw [abs_div, abs_of_pos hsin_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one τ) hsin_pos.le
    have h3 : (1 : ℝ) ≤ 1 / Real.sin θ := (one_le_div hsin_pos).mpr (Real.sin_le_one θ)
    have h4 := abs_sub (Real.cos τ / (1 + Real.cos θ)) (Real.sin τ / Real.sin θ)
    linarith [show 2 * (Real.sqrt (2 / r) / Real.sqrt ε) = 2 * Real.sqrt (2 / r) / Real.sqrt ε by
      ring]
  have hK_le : |(S₁ / Real.sqrt a₁) * (Real.cos τ / (1 + Real.cos θ) - Real.sin τ / Real.sin θ)| ≤
      (1 + Real.sqrt a₁ * C_f) * (2 * Real.sqrt (2 / r) / Real.sqrt ε) := by
    rw [abs_mul]; exact mul_le_mul hS1_le htrig (abs_nonneg _) (by positivity)
  rw [abs_mul]
  calc _ ≤ ((1 + Real.sqrt a₁ * C_f) * (2 * Real.sqrt (2 / r) / Real.sqrt ε)) * (2 * C_f * ε) :=
        mul_le_mul hK_le hfyx (abs_nonneg _) (by positivity)
    _ = fpCP2 a₁ a₂ C_f * Real.sqrt ε := by
        simp only [fpCP2, r, abs_of_nonneg hCf]
        field_simp [(Real.sqrt_pos.mpr hε).ne']; rw [Real.sq_sqrt hε.le]; ring

private lemma findingProb_small_eps_bounds
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε θ C_f : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    {f f₀ : V₁ ⊕ V₂ → ℝ} (hf : bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ f = Real.cos θ • f)
    (hnorm : ∑ x : V₁ ⊕ V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * f x ^ 2 = 1)
    (h1m_lo : ((1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ)) / 2) * ε ≤
      1 - Real.cos θ)
    (h1m_hi : 1 - Real.cos θ ≤
      (3 * (1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ)) / 2) * ε)
    (hf₀_inl : ∀ u : V₁, f₀ (.inl u) = -Real.sqrt ((Fintype.card H₂.Dart : ℝ) /
      ((Fintype.card H₁.Dart : ℝ) * ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))))
    (hf₀_inr : ∀ w : V₂, f₀ (.inr w) = Real.sqrt ((Fintype.card H₁.Dart : ℝ) /
      ((Fintype.card H₂.Dart : ℝ) * ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))))
    (hdiff : ∀ x : V₁ ⊕ V₂, |f x - f₀ x| ≤ C_f * ε) (t : ℕ) :
    let a₁ : ℝ := Fintype.card H₁.Dart; let a₂ : ℝ := Fintype.card H₂.Dart
    |findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t - ((a₁ + a₂ * Real.cos (t * θ)) / (a₁ + a₂)) ^ 2| ≤
        fpC1 a₁ a₂ C_f * ε ∧
      |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t -
          (Real.sqrt (a₁ * a₂) / (a₁ + a₂) * (1 - Real.cos (t * θ))) ^ 2| ≤
        fpC2 a₁ a₂ C_f * ε := by
  intro a₁ a₂; let bd := (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm
  let rE := bridgeRemEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t
  let eT := (bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) *ᵥ (initialState H₁ H₂ ξ₁ ξ₂).ofLp
  let bT := bd (.inr (.inr true)); let bF := bd (.inr (.inr false))
  have ha₁ : 0 < a₁ := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ : 0 < a₂ := card_dart_pos_of_connected H₂ hconn₂ h2₂
  have ha₁_ge1 : 1 ≤ a₁ := card_dart_ge_one H₁ hconn₁ h2₁
  have ha₂_ge1 : 1 ≤ a₂ := card_dart_ge_one H₂ hconn₂ h2₂
  set M : ℝ := a₁ + a₂; set τ : ℝ := (t : ℝ) * θ; have hM : 0 < M := add_pos ha₁ ha₂
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  obtain ⟨hCf, hS10_div, hS1_diff⟩ :=
    sum_f_inl_bounds H₁ H₂ hconn₁ h2₁ hconn₂ h2₂ hε hf₀_inl hdiff
  obtain ⟨hS10_le1, hS1_le, hf_le⟩ :=
    bridge_f_abs_bounds H₁ H₂ hconn₁ h2₁ hconn₂ h2₂ hε hε1 hf₀_inl hf₀_inr hdiff
  obtain ⟨hr_norm, hr_A1, hr_A2⟩ := orth_remainder_bounds H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε
    hε1 hθ0 hθ1 hf hnorm hf₀_inl hdiff t
  set S₁ : ℝ := ∑ d₁ : H₁.Dart, f (.inl d₁.fst); set S10 : ℝ := ∑ d₁ : H₁.Dart, f₀ (.inl d₁.fst)
  let δv : V₁ ⊕ V₂ → ℝ := fun x ↦ (Real.sqrt a₁ / (M + 2 * ε) - Real.sqrt a₁ / M) +
    ((2 / (1 + Real.cos θ)) * (S₁ / Real.sqrt a₁) * f x - (S10 / Real.sqrt a₁) * f₀ x) *
      Real.cos τ
  have hδ_le (x : V₁ ⊕ V₂) : |δv x| ≤ fpCDelta a₁ a₂ C_f * ε :=
    bridge_delta_v_bound ha₁ ha₂ hε hθ0 hθ1 h1m_hi hCf hS10_le1 hS1_le (hf_le x) hS1_diff
      (hdiff x)
  set K : ℝ := (S₁ / Real.sqrt a₁) * (Real.cos τ / (1 + Real.cos θ) - Real.sin τ / Real.sin θ)
  have hP2_le {x y : V₁ ⊕ V₂} (hf0_eq : f₀ y = f₀ x) :
      |K * (f y - f x)| ≤ fpCP2 a₁ a₂ C_f * Real.sqrt ε := by
    refine bridge_p2_bound ha₁ ha₂ hε hθ0 hθ1 h1m_lo hCf hS1_le ?_
    rw [show f y - f x = (f y - f₀ y) - (f x - f₀ x) by rw [hf0_eq]; ring]
    exact (abs_sub _ _).trans (by linarith [hdiff y, hdiff x])
  have hstep1 :
      |findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t - ((a₁ + a₂ * Real.cos τ) / M) ^ 2| ≤ fpC1 a₁ a₂ C_f * ε := by
    set c₁ : ℝ := (a₁ + a₂ * Real.cos τ) / (M * Real.sqrt a₁)
    have hc1_sq : a₁ * c₁ ^ 2 = ((a₁ + a₂ * Real.cos τ) / M) ^ 2 := by
      simp only [c₁, div_pow, mul_pow, Real.sq_sqrt ha₁.le]; field_simp [ha₁.ne', hM.ne']
    have hc1_abs : |c₁| ≤ 1 := by
      rw [abs_div, abs_of_pos (mul_pos hM (Real.sqrt_pos.mpr ha₁)),
        div_le_one (mul_pos hM (Real.sqrt_pos.mpr ha₁))]
      have hnum : |a₁ + a₂ * Real.cos τ| ≤ M := (abs_add_le _ _).trans (by
        rw [abs_of_pos ha₁, abs_mul, abs_of_pos ha₂]; nlinarith [Real.abs_cos_le_one τ])
      exact hnum.trans (le_mul_of_one_le_right hM.le (Real.one_le_sqrt.mpr ha₁_ge1))
    let P₂₁ : H₁.Dart → ℝ := fun d₁ ↦ K * (f (.inl d₁.snd) - f (.inl d₁.fst))
    let r₁ : H₁.Dart → ℂ := fun d₁ ↦ rE (bd (.inl d₁))
    have hmain (d₁ : H₁.Dart) :
        eT (bd (.inl d₁)) = (c₁ : ℂ) + ((δv (.inl d₁.fst) : ℂ) + (P₂₁ d₁ : ℂ) + r₁ d₁) := by
      rw [show eT (bd (.inl d₁)) = bridgeProjEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t (bd (.inl d₁)) + r₁ d₁ by
          simp only [eT, r₁, rE, bridgeRemEvolved]; ring,
        proj_evolved_on_unit_weight H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hε hsin_pos.ne' f t _
          (bridgeWeight_symm_inl H₁ H₂ ξ₁ ξ₂ ε d₁)]
      simp only [bridgeDartEquiv_symm_inl_fst, bridgeDartEquiv_symm_inl_snd, δv, P₂₁, K, τ]
      have hbase :
          Real.sqrt a₁ / M + (S10 / Real.sqrt a₁) * f₀ (.inl d₁.fst) * Real.cos τ = c₁ := by
        rw [hS10_div, hf₀_inl, show (Fintype.card H₁.Dart : ℝ) = a₁ from rfl,
          show (Fintype.card H₂.Dart : ℝ) = a₂ from rfl, show a₁ + a₂ = M from rfl,
          Real.sqrt_div ha₂.le, Real.sqrt_div ha₂.le, Real.sqrt_mul ha₁.le]
        simp only [c₁]; field_simp [hM.ne', (Real.sqrt_pos.mpr ha₁).ne',
          (Real.sqrt_pos.mpr hM).ne']
        ring_nf; rw [Real.sq_sqrt ha₂.le, Real.sq_sqrt hM.le, Real.sq_sqrt ha₁.le]; ring
      rw [← hbase]; simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]; ring
    have hr1_sq : ∑ d₁ : H₁.Dart, Complex.normSq (r₁ d₁) ≤ fpCPerp a₁ a₂ C_f * ε := by
      refine le_trans ?_ hr_norm; rw [sum_bridgeDart_eq]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (d₂ : H₂.Dart) _ ↦
        Complex.normSq_nonneg (rE (bd (.inr (.inl d₂)))),
        Complex.normSq_nonneg (rE bT), Complex.normSq_nonneg (rE bF)]
    have hbd := sum_normSq_pert_bound (c := c₁) (C_δ := fpCDelta a₁ a₂ C_f)
      (C_P2 := fpCP2 a₁ a₂ C_f) (C_r := Real.sqrt a₁ * fpCPerp a₁ a₂ C_f)
      (C_perp := fpCPerp a₁ a₂ C_f) hε hε1 hc1_abs (fun d₁ ↦ δv (.inl d₁.fst)) P₂₁ r₁
      (fun d₁ ↦ hδ_le (.inl d₁.fst)) (fun d₁ ↦ hP2_le (by rw [hf₀_inl, hf₀_inl]))
      (by simp only [P₂₁, ← Finset.mul_sum, sum_dart_inl_sub_fst_snd H₁ f, mul_zero]) hr_A1 hr1_sq
    rw [findingProb_one_eq_sum, ← hc1_sq]
    change |(∑ d₁ : H₁.Dart, Complex.normSq (eT (bd (.inl d₁)))) - a₁ * c₁ ^ 2| ≤ _
    simp_rw [hmain]; unfold fpC1; exact hbd
  have hstep2 :
      |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t - (Real.sqrt (a₁ * a₂) / M * (1 - Real.cos τ)) ^ 2| ≤
        fpC2 a₁ a₂ C_f * ε := by
    set c₂ : ℝ := Real.sqrt a₁ / M * (1 - Real.cos τ)
    have hc2_sq : a₂ * c₂ ^ 2 = (Real.sqrt (a₁ * a₂) / M * (1 - Real.cos τ)) ^ 2 := by
      simp only [c₂, mul_pow, div_pow, Real.sq_sqrt ha₁.le,
        Real.sq_sqrt (by positivity : 0 ≤ a₁ * a₂)]; ring
    have hc2_abs : |c₂| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith [Real.cos_le_one τ]))]
      have h2a1 : 2 * Real.sqrt a₁ ≤ M := by
        nlinarith [sq_nonneg (Real.sqrt a₁ - 1), Real.sq_sqrt ha₁.le]
      exact (mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos τ] :
          1 - Real.cos τ ≤ 2) (by positivity)).trans
        (by rw [div_mul_eq_mul_div, div_le_one hM]; linarith)
    let P₂₂ : H₂.Dart → ℝ := fun d₂ ↦ K * (f (.inr d₂.snd) - f (.inr d₂.fst))
    let r₂ : H₂.Dart → ℂ := fun d₂ ↦ rE (bd (.inr (.inl d₂)))
    have hmain (d₂ : H₂.Dart) :
        eT (bd (.inr (.inl d₂))) = (c₂ : ℂ) + ((δv (.inr d₂.fst) : ℂ) + (P₂₂ d₂ : ℂ) + r₂ d₂) := by
      rw [show eT (bd (.inr (.inl d₂))) =
          bridgeProjEvolved H₁ H₂ ξ₁ ξ₂ ε θ f t (bd (.inr (.inl d₂))) + r₂ d₂ by
          simp only [eT, r₂, rE, bridgeRemEvolved]; ring,
        proj_evolved_on_unit_weight H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hε hsin_pos.ne' f t _
          (bridgeWeight_symm_inr_inl H₁ H₂ ξ₁ ξ₂ ε d₂)]
      simp only [bridgeDartEquiv_symm_inr_inl_fst, bridgeDartEquiv_symm_inr_inl_snd, δv, P₂₂, K, τ]
      have hbase :
          Real.sqrt a₁ / M + (S10 / Real.sqrt a₁) * f₀ (.inr d₂.fst) * Real.cos τ = c₂ := by
        rw [hS10_div, hf₀_inr, show (Fintype.card H₁.Dart : ℝ) = a₁ from rfl,
          show (Fintype.card H₂.Dart : ℝ) = a₂ from rfl, show a₁ + a₂ = M from rfl,
          Real.sqrt_div ha₂.le, Real.sqrt_div ha₁.le, Real.sqrt_mul ha₂.le]
        have ht : -(Real.sqrt a₂ / Real.sqrt M) *
            (Real.sqrt a₁ / (Real.sqrt a₂ * Real.sqrt M)) = -(Real.sqrt a₁ / M) := by
          rw [neg_mul, div_mul_div_comm, mul_left_comm (Real.sqrt M), Real.mul_self_sqrt hM.le,
            mul_div_mul_left _ _ (Real.sqrt_pos.mpr ha₂).ne']
        rw [ht]; simp only [c₂]; ring
      rw [← hbase]; simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]; ring
    have hr2_sq : ∑ d₂ : H₂.Dart, Complex.normSq (r₂ d₂) ≤ fpCPerp a₁ a₂ C_f * ε := by
      refine le_trans ?_ hr_norm; rw [sum_bridgeDart_eq]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (d₁ : H₁.Dart) _ ↦
        Complex.normSq_nonneg (rE (bd (.inl d₁))),
        Complex.normSq_nonneg (rE bT), Complex.normSq_nonneg (rE bF)]
    have hbd := sum_normSq_pert_bound (c := c₂) (C_δ := fpCDelta a₁ a₂ C_f)
      (C_P2 := fpCP2 a₁ a₂ C_f)
      (C_r := Real.sqrt a₁ * fpCPerp a₁ a₂ C_f + 2 * Real.sqrt (fpCPerp a₁ a₂ C_f))
      (C_perp := fpCPerp a₁ a₂ C_f) hε hε1 hc2_abs (fun d₂ ↦ δv (.inr d₂.fst)) P₂₂ r₂
      (fun d₂ ↦ hδ_le (.inr d₂.fst)) (fun d₂ ↦ hP2_le (by rw [hf₀_inr, hf₀_inr]))
      (by simp only [P₂₂, ← Finset.mul_sum, sum_dart_inr_sub_fst_snd H₂ f, mul_zero]) hr_A2 hr2_sq
    rw [findingProb_two_eq_sum, ← hc2_sq]
    change |(∑ d₂ : H₂.Dart, Complex.normSq (eT (bd (.inr (.inl d₂))))) - a₂ * c₂ ^ 2| ≤ _
    simp_rw [hmain]; unfold fpC2; exact hbd
  exact ⟨hstep1, hstep2⟩

/-- Uniform projection and finding-probability transfer lemma: given perturbative `O(ε^2)`
eigenvalue and `O(ε)` eigenvector bounds for `bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε`, the finding
probabilities `findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t` and `findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t` match their
asymptotic cosine pulsation profiles up to `C_prob * ε` uniformly for all `0 < ε ≤ 1` and all
`t : ℕ` (with `C_prob > 0` depending only on `H₁`, `H₂`, `C_lam`, and `C_f`). -/
theorem findingProb_sub_approx_le
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) (C_lam C_f : ℝ) :
    ∃ C_prob > 0, ∀ {ε θ : ℝ} {f f₀ : V₁ ⊕ V₂ → ℝ},
      0 < ε → ε ≤ 1 → 0 < θ → θ < Real.pi / 2 →
      bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ f = Real.cos θ • f →
      (∑ x : V₁ ⊕ V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * f x ^ 2) = 1 →
      |Real.cos θ - (1 - (1 / (Fintype.card H₁.Dart : ℝ) +
        1 / (Fintype.card H₂.Dart : ℝ)) * ε)| ≤ C_lam * ε ^ 2 →
      (∀ u : V₁, f₀ (.inl u) = -Real.sqrt ((Fintype.card H₂.Dart : ℝ) /
        ((Fintype.card H₁.Dart : ℝ) *
          ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ))))) →
      (∀ w : V₂, f₀ (.inr w) = Real.sqrt ((Fintype.card H₁.Dart : ℝ) /
        ((Fintype.card H₂.Dart : ℝ) *
          ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ))))) →
      (∀ x : V₁ ⊕ V₂, |f x - f₀ x| ≤ C_f * ε) →
      ∀ t : ℕ,
        |findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t -
          (((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) * Real.cos (t * θ)) /
            ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ))) ^ 2| ≤ C_prob * ε ∧
        |findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t -
          (Real.sqrt ((Fintype.card H₁.Dart : ℝ) * (Fintype.card H₂.Dart : ℝ)) /
            ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)) *
            (1 - Real.cos (t * θ))) ^ 2| ≤ C_prob * ε := by
  have ha₁ : (0 : ℝ) < Fintype.card H₁.Dart := card_dart_pos_of_connected H₁ hconn₁ h2₁
  have ha₂ : (0 : ℝ) < Fintype.card H₂.Dart := card_dart_pos_of_connected H₂ hconn₂ h2₂
  set a₁ : ℝ := (Fintype.card H₁.Dart : ℝ); set a₂ : ℝ := (Fintype.card H₂.Dart : ℝ)
  set M : ℝ := a₁ + a₂; have hM : 0 < M := by positivity
  set r : ℝ := 1 / a₁ + 1 / a₂; have hr_pos : 0 < r := by positivity
  set ε₀ : ℝ := min 1 (r / (2 * (|C_lam| + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  set C₁ : ℝ := fpC1 a₁ a₂ C_f; set C₂ : ℝ := fpC2 a₁ a₂ C_f
  set C_prob : ℝ := max (1 / ε₀) (max C₁ C₂) + 1
  have hC_pos : 0 < C_prob := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ε₀)
    (by linarith [le_max_left (1 / ε₀) (max C₁ C₂)])
  refine ⟨C_prob, hC_pos, fun {ε θ f f₀} hε hε1 hθ0 hθ1 hf hnorm hcos hf₀_inl hf₀_inr hdiff t ↦ ?_⟩
  set τ : ℝ := (t : ℝ) * θ
  by_cases hε_big : ε₀ ≤ ε
  · have hbig : 1 ≤ C_prob * ε := by
      calc (1 : ℝ) = (1 / ε₀) * ε₀ := by field_simp [hε₀_pos.ne']
        _ ≤ C_prob * ε := mul_le_mul (by linarith [le_max_left (1 / ε₀) (max C₁ C₂)])
            hε_big hε₀_pos.le hC_pos.le
    have hsq_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    have htarget1_le : ((a₁ + a₂ * Real.cos τ) / M) ^ 2 ≤ 1 := hsq_le_one (by
      rw [abs_div, abs_of_pos hM, div_le_one hM]
      exact (abs_add_le _ _).trans (by
        rw [abs_of_pos ha₁, abs_mul, abs_of_pos ha₂]; nlinarith [Real.abs_cos_le_one τ]))
    have htarget2_le : (Real.sqrt (a₁ * a₂) / M * (1 - Real.cos τ)) ^ 2 ≤ 1 := by
      have hgeom : 2 * Real.sqrt (a₁ * a₂) ≤ M := by
        nlinarith [sq_nonneg (Real.sqrt a₁ - Real.sqrt a₂), Real.mul_self_sqrt ha₁.le,
          Real.mul_self_sqrt ha₂.le, Real.sqrt_mul ha₁.le a₂, Real.sqrt_nonneg (a₁ * a₂)]
      refine hsq_le_one ?_
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith [Real.cos_le_one τ]))]
      exact (mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos τ] : 1 - Real.cos τ ≤ 2)
        (by positivity)).trans (by rw [div_mul_eq_mul_div, div_le_one hM]; linarith)
    have h01 {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
        |p - q| ≤ C_prob * ε := (abs_le.mpr ⟨by linarith, by linarith⟩).trans hbig
    exact ⟨h01 (findingProb_nonneg H₁ H₂ ξ₁ ξ₂ ε 1 t)
        (findingProb_le_one H₁ H₂ ξ₁ ξ₂ hε.le hconn₁ h2₁ 1 t) (sq_nonneg _) htarget1_le,
      h01 (findingProb_nonneg H₁ H₂ ξ₁ ξ₂ ε 2 t)
        (findingProb_le_one H₁ H₂ ξ₁ ξ₂ hε.le hconn₁ h2₁ 2 t) (sq_nonneg _) htarget2_le⟩
  push Not at hε_big
  have hlam_bound : C_lam * ε ^ 2 ≤ (r / 2) * ε := by
    have h1 : |C_lam| * ε ≤ r / 2 := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|C_lam| + 1))).mp
        (hε_big.le.trans (min_le_right _ _))
      nlinarith [abs_nonneg C_lam]
    nlinarith [(mul_le_mul_of_nonneg_right (le_abs_self C_lam) hε.le).trans h1]
  obtain ⟨hstep1, hstep2⟩ := findingProb_small_eps_bounds H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε hε1
    hθ0 hθ1 hf hnorm (by linarith [(abs_sub_le_iff.mp hcos).1])
    (by linarith [(abs_sub_le_iff.mp hcos).2]) hf₀_inl hf₀_inr hdiff t
  exact ⟨hstep1.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left C₁ C₂, le_max_right (1 / ε₀) (max C₁ C₂)]) hε.le),
    hstep2.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_right C₁ C₂, le_max_right (1 / ε₀) (max C₁ C₂)]) hε.le)⟩

end FindingProbTransfer

end Papers.arxiv_2511_12872
