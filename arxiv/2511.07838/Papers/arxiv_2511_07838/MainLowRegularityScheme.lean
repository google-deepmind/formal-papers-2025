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

public import Papers.arxiv_2511_07838.LowRegularityScheme
public import Papers.arxiv_2511_07838.DuhamelError
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollary `main_low_schemes` and Physical-Space Local Error (`local_error_physical`)

This module formalizes Section 5 Corollary `main_low_schemes` (`\eqref{genscheme_low}`–
`\eqref{local_low}`) and Remark `local_error_physical` (`\eqref{eq:deflocalErr}`–
`\eqref{eq:deflocalErrBound}`) of `arXiv:2511.07838` under standard Lean axioms for general
splitting families `(domSplit, lowSplit)`, together with joint non-vacuity witnesses on the exact
spatially constant cubic NLS wave solution. The symbolic-leaf regularity-adaptive specialization
is formalized in `AdaptiveLowRegularityScheme.lean`.

## Main declarations

- `isAlternatingTree_decorate`, `isAlternatingTree_decorate_pos`: every decorated planar Duhamel
  tree `π.decorate a κ` is alternating.
- `approxPlanarTerm`, `approxUpsilonTreeTerm`, `approxShapeTerm`, `lowRegScheme`,
  `lowRegScheme_eq_sum_approxPlanarTerm`: low-regularity B-series scheme $U_k^{n,r}(t, u_0)$
  (`\eqref{genscheme_low}`) and its exact equivalence with the unweighted planar tree expansion.
- `localErrPlanarTerm`, `localErrUpsilonTerm`, `localErrShapeTerm`, `lowRegSchemeErrSum`,
  `lowRegSchemeErrSum_eq_sum_localErrPlanarTerm`: local-error B-series sum from `\eqref{local_low}`.
- `norm_treeSeries_sub_lowRegScheme_le`, `main_low_schemes`, `tsum_norm_sub_lowRegScheme_le`:
  Corollary `main_low_schemes` in Fourier space (pointwise per mode and in $\ell^1(\mathbb{Z}^d)$).
- `fourierEval`, `norm_fourierEval_sub_le_tsum`, `local_error_physical`:
  Remark `local_error_physical` (`\eqref{eq:deflocalErr}`–`\eqref{eq:deflocalErrBound}`).
- `constNlsWave_main_low_schemes`, `constNlsWave_local_error_physical`,
  `constNlsWave_fourierEval_ne_zero`: joint non-vacuity witnesses on the exact spatially constant
  cubic NLS wave solution.

## Source correspondence

- Corollary `main_low_schemes` (`arXiv:2511.07838`, Section 5, `\eqref{genscheme_low}`–
  `\eqref{local_low}`): `lowRegScheme`, `lowRegSchemeErrSum`, `main_low_schemes`,
  `tsum_norm_sub_lowRegScheme_le`.
- Remark `local_error_physical` (`arXiv:2511.07838`, Section 5, `\eqref{eq:deflocalErr}`–
  `\eqref{eq:deflocalErrBound}`): `fourierEval`, `norm_fourierEval_sub_le_tsum`,
  `local_error_physical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Alternating structure of decorated planar Duhamel trees -/

/-- Every decorated planar Duhamel tree `π.decorate a κ` satisfies the alternating
$\mathfrak{t}_1/\mathfrak{t}_2$ structure predicate `IsAlternatingTree`. -/
theorem isAlternatingTree_decorate {nPos nNeg d : ℕ} (π : PlanarShape nPos nNeg)
    (a : EdgeParity) (κ : π.Leaf → Fin d → ℤ) :
    IsAlternatingTree (π.decorate a κ) := by
  induction π generalizing a with
  | single =>
    rw [PlanarShape.decorate_single, leaf_def, ← plantT1_def, isAlternatingTree_plantT1]
    exact Or.inl rfl
  | node posCh negCh ihpos ihneg =>
    rw [PlanarShape.decorate_node, isAlternatingTree_plantT1]
    refine Or.inr ⟨_, rfl, by simp [plantT2_def], ?_⟩
    rw [isAlternatingTree_plantT2]
    intro c hc
    rcases Multiset.mem_add.mp hc with h1 | h2
    · rcases Multiset.mem_map.mp h1 with ⟨i, _, rfl⟩
      exact ⟨by rw [PlanarShape.decorate_rootLabel], ihpos i a _⟩
    · rcases Multiset.mem_map.mp h2 with ⟨j, _, rfl⟩
      exact ⟨by rw [PlanarShape.decorate_rootLabel], ihneg j a.flip _⟩

/-- Positive-root specialization of `isAlternatingTree_decorate`. -/
theorem isAlternatingTree_decorate_pos {nPos nNeg d : ℕ} (π : PlanarShape nPos nNeg)
    (κ : π.Leaf → Fin d → ℤ) :
    IsAlternatingTree (π.decorate .pos κ) :=
  isAlternatingTree_decorate π .pos κ

/-! ### 2. Low-regularity scheme `U_k^{n,r}(t, u_0)` and local-error sum -/

private lemma erasedShapesLe_eq_biUnion {ι : Type*} [DecidableEq (DecTree ι)] (nPos nNeg : ℕ)
    (a : EdgeParity) (r : ℕ) :
    erasedShapesLe (ι := ι) nPos nNeg a r =
      (Finset.range (r + 1)).biUnion (erasedShapesOfOrd (ι := ι) nPos nNeg a) := by
  ext T₀
  simp only [mem_erasedShapesLe, mem_planarShapesLe, Finset.mem_biUnion, Finset.mem_range,
    mem_erasedShapesOfOrd, mem_planarShapesOfOrd]
  exact ⟨fun ⟨π, hle, h⟩ ↦ ⟨π.ord, by omega, π, rfl, h⟩,
    fun ⟨m, hm, π, ho, h⟩ ↦ ⟨π, by omega, h⟩⟩

private lemma pairwiseDisjoint_erasedShapesOfOrd {ι : Type*} (nPos nNeg : ℕ)
    (a : EdgeParity) (r : ℕ) :
    Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ)
      (erasedShapesOfOrd (ι := ι) nPos nNeg a) := by
  intro m₁ _ m₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro T₀ h1 h2
  rcases mem_erasedShapesOfOrd.mp h1 with ⟨π₁, hπ₁, rfl⟩
  rcases mem_erasedShapesOfOrd.mp h2 with ⟨π₂, hπ₂, heq⟩
  have ho1 : treeOrd (π₁.toErasedTree (ι := ι) a) = m₁ := by
    rw [PlanarShape.treeOrd_toErasedTree, mem_planarShapesOfOrd.mp hπ₁]
  have ho2 : treeOrd (π₂.toErasedTree (ι := ι) a) = m₂ := by
    rw [PlanarShape.treeOrd_toErasedTree, mem_planarShapesOfOrd.mp hπ₂]
  exact hne (by rw [← ho1, ← heq, ho2])

private lemma filter_eq_planarFiber {ι : Type*} [DecidableEq (DecTree ι)] (nPos nNeg : ℕ)
    (a : EdgeParity) (m : ℕ) (T₀ : DecTree ι) :
    ((planarShapesOfOrd nPos nNeg m).filter fun π ↦ π.toErasedTree (ι := ι) a = T₀) =
      planarFiber nPos nNeg a m T₀ := by
  ext π
  simp [mem_planarFiber]

section SchemeDefs

variable {d : ℕ} (nPos nNeg : ℕ) (ω : EdgeLabel → (Fin d → ℤ) → ℝ)
  (domSplit lowSplit : ℕ → Word (Fin d) → List ℕ → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)

/-- Planar-shape sum for the low-regularity scheme `U_k^{n,r}(t, u_0)` using `approxTreeOsc`. -/
noncomputable def approxPlanarTerm (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑' κ : π.Leaf → (Fin d → ℤ),
    if π.rootFreq κ = k then
      π.leafProd a κ u₀ *
        approxTreeOsc (liftPhase ω) domSplit lowSplit (liftMult μ) r (π.decorate a κ) t
    else 0

theorem approxPlanarTerm_def (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    approxPlanarTerm nPos nNeg ω domSplit lowSplit μ r a π k t u₀ =
      ∑' κ : π.Leaf → (Fin d → ℤ),
        if π.rootFreq κ = k then
          π.leafProd a κ u₀ *
            approxTreeOsc (liftPhase ω) domSplit lowSplit (liftMult μ) r (π.decorate a κ) t
        else 0 := by rfl

/-- B-series contribution $\sum_{\kappa} \frac{\Upsilon(T)(u_0)}{S(T)} (\Pi^{n,r} T)(t)$ along
a planar representative `π`. -/
noncomputable def approxUpsilonTreeTerm (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑' κ : π.Leaf → (Fin d → ℤ),
    if π.rootFreq κ = k then
      (elemDiff nPos nNeg (π.decorate a κ) (fun ℓ ↦ u₀ (symToFreq ℓ)) /
        (treeSymFactor (π.decorate a κ) : ℂ)) *
        approxTreeOsc (liftPhase ω) domSplit lowSplit (liftMult μ) r (π.decorate a κ) t
    else 0

theorem approxUpsilonTreeTerm_def (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    approxUpsilonTreeTerm nPos nNeg ω domSplit lowSplit μ r a π k t u₀ =
      ∑' κ : π.Leaf → (Fin d → ℤ),
        if π.rootFreq κ = k then
          (elemDiff nPos nNeg (π.decorate a κ) (fun ℓ ↦ u₀ (symToFreq ℓ)) /
            (treeSymFactor (π.decorate a κ) : ℂ)) *
            approxTreeOsc (liftPhase ω) domSplit lowSplit (liftMult μ) r (π.decorate a κ) t
        else 0 := by rfl

theorem approxUpsilonTreeTerm_eq_scale_approxPlanarTerm (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    approxUpsilonTreeTerm nPos nNeg ω domSplit lowSplit μ r a π k t u₀ =
      ((((nPos.factorial * nNeg.factorial) ^ π.ord : ℕ) : ℂ) /
        (treeSymFactor (π.toErasedTree (ι := Fin d) a) : ℂ)) *
        approxPlanarTerm nPos nNeg ω domSplit lowSplit μ r a π k t u₀ := by
  rw [approxUpsilonTreeTerm_def, approxPlanarTerm_def, ← tsum_mul_left]
  refine tsum_congr fun κ ↦ ?_
  split_ifs with hk
  · rw [PlanarShape.elemDiff_decorate, ← treeSymFactor_eraseFreq (π.decorate a κ),
      PlanarShape.eraseFreq_decorate]
    ring
  · simp

/-- Unconditional fiber invariance for `approxPlanarTerm`. -/
theorem approxPlanarTerm_eq_of_toErasedTree_eq (r : ℕ) (a : EdgeParity)
    {π₁ π₂ : PlanarShape nPos nNeg} (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    approxPlanarTerm nPos nNeg ω domSplit lowSplit μ r a π₁ k t u₀ =
      approxPlanarTerm nPos nNeg ω domSplit lowSplit μ r a π₂ k t u₀ := by
  obtain ⟨e, hrf, hlp, hdec⟩ := exists_leafEquiv_of_toErasedTree_eq a h
  let E : (π₂.Leaf → Fin d → ℤ) ≃ (π₁.Leaf → Fin d → ℤ) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  rw [approxPlanarTerm_def, approxPlanarTerm_def, ← Equiv.tsum_eq E]
  refine tsum_congr fun κ ↦ ?_
  have hE : E κ = κ ∘ e := rfl
  rw [hE, hrf κ, hlp κ u₀, hdec κ]

/-- Unconditional fiber invariance for `approxUpsilonTreeTerm`. -/
theorem approxUpsilonTreeTerm_eq_of_toErasedTree_eq (r : ℕ) (a : EdgeParity)
    {π₁ π₂ : PlanarShape nPos nNeg} (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    approxUpsilonTreeTerm nPos nNeg ω domSplit lowSplit μ r a π₁ k t u₀ =
      approxUpsilonTreeTerm nPos nNeg ω domSplit lowSplit μ r a π₂ k t u₀ := by
  have hord : π₁.ord = π₂.ord := by
    have := congrArg treeOrd h
    simpa [PlanarShape.treeOrd_toErasedTree] using this
  rw [approxUpsilonTreeTerm_eq_scale_approxPlanarTerm,
    approxUpsilonTreeTerm_eq_scale_approxPlanarTerm, h, hord,
    approxPlanarTerm_eq_of_toErasedTree_eq nPos nNeg ω domSplit lowSplit μ r a h]

/-- Canonical unordered shape contribution to the low-regularity scheme `U_k^{n,r}(t, u_0)`. -/
noncomputable def approxShapeTerm (r : ℕ) (a : EdgeParity) (T₀ : DecTree (Fin d))
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) : ℂ := by
  classical
  exact if h : ∃ π : PlanarShape nPos nNeg, π.toErasedTree (ι := Fin d) a = T₀ then
    approxUpsilonTreeTerm nPos nNeg ω domSplit lowSplit μ r a h.choose k t u₀
  else 0

@[simp]
theorem approxShapeTerm_toErasedTree (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    approxShapeTerm nPos nNeg ω domSplit lowSplit μ r a (π.toErasedTree a) k t u₀ =
      approxUpsilonTreeTerm nPos nNeg ω domSplit lowSplit μ r a π k t u₀ := by
  classical
  rw [approxShapeTerm]
  split_ifs with h
  · exact approxUpsilonTreeTerm_eq_of_toErasedTree_eq nPos nNeg ω domSplit lowSplit μ r a
      h.choose_spec k t u₀
  · exact absurd ⟨π, rfl⟩ h

/-- Low-regularity normal-form scheme $U_k^{n,r}(t, u_0)$ from Corollary `main_low_schemes`
(`\eqref{genscheme_low}`):
$$U_k^{n,r}(t, u_0) = \sum_{T \in \mathcal{T}_0^{\le r, k}}
  \frac{\Upsilon(T)(u_0)}{S(T)} (\Pi^{n,r} T)(t).$$ -/
noncomputable def lowRegScheme (r : ℕ) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ T₀ ∈ erasedShapesLe (ι := Fin d) nPos nNeg .pos r,
    approxShapeTerm nPos nNeg ω domSplit lowSplit μ r .pos T₀ k t u₀

theorem lowRegScheme_def (r : ℕ) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀ =
      ∑ T₀ ∈ erasedShapesLe (ι := Fin d) nPos nNeg .pos r,
        approxShapeTerm nPos nNeg ω domSplit lowSplit μ r .pos T₀ k t u₀ := by rfl

/-- Exact B-series identity matching `treeSeries_eq_sum_planarTerm`: the unordered low-regularity
scheme $U_k^{n,r}(t, u_0)$ equals the unweighted sum over planar Duhamel shapes of order `≤ r`. -/
theorem lowRegScheme_eq_sum_approxPlanarTerm (r : ℕ) (k : Fin d → ℤ) (t : ℝ)
    (u₀ : (Fin d → ℤ) → ℂ) :
    lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀ =
      ∑ m ∈ Finset.range (r + 1),
        ∑ π ∈ planarShapesOfOrd nPos nNeg m,
          approxPlanarTerm nPos nNeg ω domSplit lowSplit μ r .pos π k t u₀ := by
  classical
  rw [lowRegScheme_def, erasedShapesLe_eq_biUnion,
    Finset.sum_biUnion (pairwiseDisjoint_erasedShapesOfOrd nPos nNeg .pos r)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := planarShapesOfOrd nPos nNeg m)
    (t := erasedShapesOfOrd (ι := Fin d) nPos nNeg .pos m)
    (g := PlanarShape.toErasedTree (ι := Fin d) .pos)
    (fun π hπ ↦ mem_erasedShapesOfOrd.mpr ⟨π, hπ, rfl⟩)]
  refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
  rcases mem_erasedShapesOfOrd.mp hT₀ with ⟨π₀, hπ₀, rfl⟩
  have hord : π₀.ord = m := mem_planarShapesOfOrd.mp hπ₀
  have hconst : ∀ π ∈ (planarShapesOfOrd nPos nNeg m).filter
      (fun π ↦ π.toErasedTree (ι := Fin d) .pos = π₀.toErasedTree .pos),
      approxPlanarTerm nPos nNeg ω domSplit lowSplit μ r .pos π k t u₀ =
        approxPlanarTerm nPos nNeg ω domSplit lowSplit μ r .pos π₀ k t u₀ :=
    fun π hπ ↦ approxPlanarTerm_eq_of_toErasedTree_eq nPos nNeg ω domSplit lowSplit μ r .pos
      (Finset.mem_filter.mp hπ).2 k t u₀
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    approxShapeTerm_toErasedTree, approxUpsilonTreeTerm_eq_scale_approxPlanarTerm, hord]
  have hcard := card_planarFiber_mul_treeSymFactor nPos nNeg .pos m hT₀
  have hS_ne : (treeSymFactor (π₀.toErasedTree (ι := Fin d) .pos) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (treeSymFactor_pos _).ne'
  have hcard_c :
      ((planarFiber nPos nNeg .pos m (π₀.toErasedTree (ι := Fin d) .pos)).card : ℂ) =
        (((nPos.factorial * nNeg.factorial) ^ m : ℕ) : ℂ) /
          (treeSymFactor (π₀.toErasedTree (ι := Fin d) .pos) : ℂ) := by
    rw [eq_div_iff hS_ne]
    exact_mod_cast hcard
  rw [filter_eq_planarFiber]
  exact congrArg (· * approxPlanarTerm nPos nNeg ω domSplit lowSplit μ r .pos π₀ k t u₀)
    hcard_c.symm

/-- Planar-shape sum for the local error bound in `\eqref{local_low}` using `localErrConst`. -/
noncomputable def localErrPlanarTerm (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑' κ : π.Leaf → (Fin d → ℤ),
    if π.rootFreq κ = k then
      ‖π.leafProd a κ u₀‖ *
        localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) Tmax r (π.decorate a κ)
    else 0

theorem localErrPlanarTerm_def (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    localErrPlanarTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π k u₀ =
      ∑' κ : π.Leaf → (Fin d → ℤ),
        if π.rootFreq κ = k then
          ‖π.leafProd a κ u₀‖ *
            localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) Tmax r (π.decorate a κ)
        else 0 := by rfl

theorem localErrPlanarTerm_nonneg {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    0 ≤ localErrPlanarTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π k u₀ := by
  rw [localErrPlanarTerm_def]
  refine tsum_nonneg fun κ ↦ ?_
  split_ifs
  · exact mul_nonneg (norm_nonneg _)
      (localErrConst_nonneg (liftPhase ω) domSplit lowSplit (liftMult μ) hT r _)
  · exact le_rfl

/-- B-series error contribution $\sum_{\kappa} \frac{\|\Upsilon(T)(u_0)\|}{S(T)} E^{n,r}(T)$
along a planar representative `π`. -/
noncomputable def localErrUpsilonTerm (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑' κ : π.Leaf → (Fin d → ℤ),
    if π.rootFreq κ = k then
      (‖elemDiff nPos nNeg (π.decorate a κ) (fun ℓ ↦ u₀ (symToFreq ℓ))‖ /
        (treeSymFactor (π.decorate a κ) : ℝ)) *
        localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) Tmax r (π.decorate a κ)
    else 0

theorem localErrUpsilonTerm_def (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    localErrUpsilonTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π k u₀ =
      ∑' κ : π.Leaf → (Fin d → ℤ),
        if π.rootFreq κ = k then
          (‖elemDiff nPos nNeg (π.decorate a κ) (fun ℓ ↦ u₀ (symToFreq ℓ))‖ /
            (treeSymFactor (π.decorate a κ) : ℝ)) *
            localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) Tmax r (π.decorate a κ)
        else 0 := by rfl

theorem localErrUpsilonTerm_eq_scale_localErrPlanarTerm (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    localErrUpsilonTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π k u₀ =
      ((((nPos.factorial * nNeg.factorial) ^ π.ord : ℕ) : ℝ) /
        (treeSymFactor (π.toErasedTree (ι := Fin d) a) : ℝ)) *
        localErrPlanarTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π k u₀ := by
  rw [localErrUpsilonTerm_def, localErrPlanarTerm_def, ← tsum_mul_left]
  refine tsum_congr fun κ ↦ ?_
  split_ifs with hk
  · rw [PlanarShape.elemDiff_decorate, norm_mul, Complex.norm_natCast,
      ← treeSymFactor_eraseFreq (π.decorate a κ), PlanarShape.eraseFreq_decorate]
    ring
  · simp

/-- Unconditional fiber invariance for `localErrPlanarTerm`. -/
theorem localErrPlanarTerm_eq_of_toErasedTree_eq (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    {π₁ π₂ : PlanarShape nPos nNeg} (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a)
    (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    localErrPlanarTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π₁ k u₀ =
      localErrPlanarTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π₂ k u₀ := by
  obtain ⟨e, hrf, hlp, hdec⟩ := exists_leafEquiv_of_toErasedTree_eq a h
  let E : (π₂.Leaf → Fin d → ℤ) ≃ (π₁.Leaf → Fin d → ℤ) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  rw [localErrPlanarTerm_def, localErrPlanarTerm_def, ← Equiv.tsum_eq E]
  refine tsum_congr fun κ ↦ ?_
  have hE : E κ = κ ∘ e := rfl
  rw [hE, hrf κ, hlp κ u₀, hdec κ]

/-- Unconditional fiber invariance for `localErrUpsilonTerm`. -/
theorem localErrUpsilonTerm_eq_of_toErasedTree_eq (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    {π₁ π₂ : PlanarShape nPos nNeg} (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a)
    (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    localErrUpsilonTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π₁ k u₀ =
      localErrUpsilonTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π₂ k u₀ := by
  have hord : π₁.ord = π₂.ord := by
    have := congrArg treeOrd h
    simpa [PlanarShape.treeOrd_toErasedTree] using this
  rw [localErrUpsilonTerm_eq_scale_localErrPlanarTerm,
    localErrUpsilonTerm_eq_scale_localErrPlanarTerm, h, hord,
    localErrPlanarTerm_eq_of_toErasedTree_eq nPos nNeg ω domSplit lowSplit μ Tmax r a h]

/-- Canonical unordered shape contribution to the local-error sum in `\eqref{local_low}`. -/
noncomputable def localErrShapeTerm (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (T₀ : DecTree (Fin d)) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) : ℝ := by
  classical
  exact if h : ∃ π : PlanarShape nPos nNeg, π.toErasedTree (ι := Fin d) a = T₀ then
    localErrUpsilonTerm nPos nNeg ω domSplit lowSplit μ Tmax r a h.choose k u₀
  else 0

@[simp]
theorem localErrShapeTerm_toErasedTree (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    localErrShapeTerm nPos nNeg ω domSplit lowSplit μ Tmax r a (π.toErasedTree a) k u₀ =
      localErrUpsilonTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π k u₀ := by
  classical
  rw [localErrShapeTerm]
  split_ifs with h
  · exact localErrUpsilonTerm_eq_of_toErasedTree_eq nPos nNeg ω domSplit lowSplit μ Tmax r a
      h.choose_spec k u₀
  · exact absurd ⟨π, rfl⟩ h

/-- Local-error B-series sum from `\eqref{local_low}`:
$$\sum_{T \in \mathcal{T}_0^{\le r, k}} \frac{\|\Upsilon(T)(u_0)\|}{S(T)} E^{n,r}(T).$$ -/
noncomputable def lowRegSchemeErrSum (Tmax : ℝ) (r : ℕ) (k : Fin d → ℤ)
    (u₀ : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ T₀ ∈ erasedShapesLe (ι := Fin d) nPos nNeg .pos r,
    localErrShapeTerm nPos nNeg ω domSplit lowSplit μ Tmax r .pos T₀ k u₀

theorem lowRegSchemeErrSum_def (Tmax : ℝ) (r : ℕ) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ Tmax r k u₀ =
      ∑ T₀ ∈ erasedShapesLe (ι := Fin d) nPos nNeg .pos r,
        localErrShapeTerm nPos nNeg ω domSplit lowSplit μ Tmax r .pos T₀ k u₀ := by rfl

/-- Exact B-series identity for `lowRegSchemeErrSum`: the symmetry-weighted unordered error sum
equals the unweighted sum over planar Duhamel shapes of order `≤ r`. -/
theorem lowRegSchemeErrSum_eq_sum_localErrPlanarTerm (Tmax : ℝ) (r : ℕ) (k : Fin d → ℤ)
    (u₀ : (Fin d → ℤ) → ℂ) :
    lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ Tmax r k u₀ =
      ∑ m ∈ Finset.range (r + 1),
        ∑ π ∈ planarShapesOfOrd nPos nNeg m,
          localErrPlanarTerm nPos nNeg ω domSplit lowSplit μ Tmax r .pos π k u₀ := by
  classical
  rw [lowRegSchemeErrSum_def, erasedShapesLe_eq_biUnion,
    Finset.sum_biUnion (pairwiseDisjoint_erasedShapesOfOrd nPos nNeg .pos r)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := planarShapesOfOrd nPos nNeg m)
    (t := erasedShapesOfOrd (ι := Fin d) nPos nNeg .pos m)
    (g := PlanarShape.toErasedTree (ι := Fin d) .pos)
    (fun π hπ ↦ mem_erasedShapesOfOrd.mpr ⟨π, hπ, rfl⟩)]
  refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
  rcases mem_erasedShapesOfOrd.mp hT₀ with ⟨π₀, hπ₀, rfl⟩
  have hord : π₀.ord = m := mem_planarShapesOfOrd.mp hπ₀
  have hconst : ∀ π ∈ (planarShapesOfOrd nPos nNeg m).filter
      (fun π ↦ π.toErasedTree (ι := Fin d) .pos = π₀.toErasedTree .pos),
      localErrPlanarTerm nPos nNeg ω domSplit lowSplit μ Tmax r .pos π k u₀ =
        localErrPlanarTerm nPos nNeg ω domSplit lowSplit μ Tmax r .pos π₀ k u₀ :=
    fun π hπ ↦ localErrPlanarTerm_eq_of_toErasedTree_eq nPos nNeg ω domSplit lowSplit μ Tmax r .pos
      (Finset.mem_filter.mp hπ).2 k u₀
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    localErrShapeTerm_toErasedTree, localErrUpsilonTerm_eq_scale_localErrPlanarTerm, hord]
  have hcard := card_planarFiber_mul_treeSymFactor nPos nNeg .pos m hT₀
  have hS_ne : (treeSymFactor (π₀.toErasedTree (ι := Fin d) .pos) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (treeSymFactor_pos _).ne'
  have hcard_r :
      ((planarFiber nPos nNeg .pos m (π₀.toErasedTree (ι := Fin d) .pos)).card : ℝ) =
        (((nPos.factorial * nNeg.factorial) ^ m : ℕ) : ℝ) /
          (treeSymFactor (π₀.toErasedTree (ι := Fin d) .pos) : ℝ) := by
    rw [eq_div_iff hS_ne]
    exact_mod_cast hcard
  rw [filter_eq_planarFiber]
  exact congrArg (· * localErrPlanarTerm nPos nNeg ω domSplit lowSplit μ Tmax r .pos π₀ k u₀)
    hcard_r.symm

/-- Nonnegativity of `lowRegSchemeErrSum` whenever `0 ≤ Tmax`. -/
theorem lowRegSchemeErrSum_nonneg {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) (k : Fin d → ℤ)
    (u₀ : (Fin d → ℤ) → ℂ) :
    0 ≤ lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ Tmax r k u₀ := by
  rw [lowRegSchemeErrSum_eq_sum_localErrPlanarTerm]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    localErrPlanarTerm_nonneg nPos nNeg ω domSplit lowSplit μ hT r .pos _ k u₀

end SchemeDefs

/-! ### 3. Corollary `main_low_schemes` and regularity-adaptive specialization -/

private lemma abs_le_of_mem_uIcc_zero {t T : ℝ} (ht : t ∈ Set.uIcc 0 T) : |t| ≤ |T| := by
  rcases Set.mem_uIcc.mp ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
    exact h1
  · rw [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)]
    linarith

private lemma duhamelSolution_at_zero {d nPos nNeg : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    (hsol : IsDuhamelSolution nPos nNeg ω μ u₀ u T) (k : Fin d → ℤ) :
    u 0 k = u₀ k := by
  have h := hsol.duhamel_eq 0 Set.left_mem_uIcc k
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    intervalIntegral.integral_same, sub_zero] at h
  exact h

private lemma norm_planarTerm_sub_approxPlanarTerm_le {d nPos nNeg : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ}
    {domSplit lowSplit : ℕ → Word (Fin d) → List ℕ → ℝ}
    {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    (hdomNil : ∀ r', domSplit r' [] [] = 0)
    (hsplit : ∀ r' S w m ms,
      domSplit r' (S :: w) (m :: ms) + lowSplit r' (S :: w) (m :: ms) =
        evalTreePhase (liftPhase ω) S + domSplit r' w ms)
    {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) {t : ℝ} (ht : |t| ≤ Tmax) (u₀ : (Fin d → ℤ) → ℂ)
    (hoscSum : Summable fun κ : π.Leaf → Fin d → ℤ ↦
      if π.rootFreq κ = k then
        π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t
      else 0)
    (herrSum : Summable fun κ : π.Leaf → Fin d → ℤ ↦
      if π.rootFreq κ = k then
        ‖π.leafProd a κ u₀‖ *
          localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) Tmax r (π.decorate a κ)
      else 0) :
    ‖planarTerm nPos nNeg ω μ a π k t u₀ -
        approxPlanarTerm nPos nNeg ω domSplit lowSplit μ r a π k t u₀‖ ≤
      |t| ^ (r + 1) * localErrPlanarTerm nPos nNeg ω domSplit lowSplit μ Tmax r a π k u₀ := by
  let f : (π.Leaf → Fin d → ℤ) → ℂ := fun κ ↦
    if π.rootFreq κ = k then
      π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t
    else 0
  let g : (π.Leaf → Fin d → ℤ) → ℂ := fun κ ↦
    if π.rootFreq κ = k then
      π.leafProd a κ u₀ *
        approxTreeOsc (liftPhase ω) domSplit lowSplit (liftMult μ) r (π.decorate a κ) t
    else 0
  let e : (π.Leaf → Fin d → ℤ) → ℝ := fun κ ↦
    if π.rootFreq κ = k then
      ‖π.leafProd a κ u₀‖ *
        localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) Tmax r (π.decorate a κ)
    else 0
  have hdiff_le : ∀ κ, ‖f κ - g κ‖ ≤ |t| ^ (r + 1) * e κ := fun κ ↦ by
    dsimp only [f, g, e]
    split_ifs with hk
    · rw [← mul_sub, norm_mul]
      have htree := norm_treeOsc_sub_approxTreeOsc_le (liftPhase ω) domSplit lowSplit
        (liftMult μ) hdomNil hsplit hT r (isAlternatingTree_decorate π a κ) ht
      calc
        ‖π.leafProd a κ u₀‖ *
            ‖treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t -
              approxTreeOsc (liftPhase ω) domSplit lowSplit (liftMult μ) r (π.decorate a κ) t‖
          ≤ ‖π.leafProd a κ u₀‖ *
              (|t| ^ (r + 1) *
                localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) Tmax r
                  (π.decorate a κ)) :=
            mul_le_mul_of_nonneg_left htree (norm_nonneg _)
        _ = |t| ^ (r + 1) *
              (‖π.leafProd a κ u₀‖ *
                localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) Tmax r
                  (π.decorate a κ)) := by ring
    · simp
  have hnorm_sum : Summable fun κ ↦ ‖f κ - g κ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_le (herrSum.mul_left _)
  have hg_sum : Summable g := by
    have hgeq : g = fun κ ↦ f κ - (f κ - g κ) := funext fun κ ↦ by ring
    rw [hgeq]
    exact hoscSum.sub hnorm_sum.of_norm
  rw [planarTerm_def, approxPlanarTerm_def]
  change ‖(∑' κ, f κ) - (∑' κ, g κ)‖ ≤ |t| ^ (r + 1) * ∑' κ, e κ
  rw [← hoscSum.tsum_sub hg_sum]
  calc
    ‖∑' κ, (f κ - g κ)‖ ≤ ∑' κ, ‖f κ - g κ‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' κ, |t| ^ (r + 1) * e κ := hnorm_sum.tsum_le_tsum hdiff_le (herrSum.mul_left _)
    _ = |t| ^ (r + 1) * ∑' κ, e κ := tsum_mul_left

/-- Difference between the exact decorated-tree B-series $U_k^r(t, u_0)$ and the low-regularity
scheme $U_k^{n,r}(t, u_0)$ bounded by $|t|^{r+1}$ times `lowRegSchemeErrSum`. -/
theorem norm_treeSeries_sub_lowRegScheme_le {d nPos nNeg : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ}
    {domSplit lowSplit : ℕ → Word (Fin d) → List ℕ → ℝ}
    {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    (hdomNil : ∀ r', domSplit r' [] [] = 0)
    (hsplit : ∀ r' S w m ms,
      domSplit r' (S :: w) (m :: ms) + lowSplit r' (S :: w) (m :: ms) =
        evalTreePhase (liftPhase ω) S + domSplit r' w ms)
    {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) (k : Fin d → ℤ) {t : ℝ} (ht : |t| ≤ Tmax)
    (u₀ : (Fin d → ℤ) → ℂ)
    (hoscSum : ∀ m ≤ r, ∀ π ∈ planarShapesOfOrd nPos nNeg m,
      Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          π.leafProd .pos κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate .pos κ) t
        else 0)
    (herrSum : ∀ m ≤ r, ∀ π ∈ planarShapesOfOrd nPos nNeg m,
      Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          ‖π.leafProd .pos κ u₀‖ *
            localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) Tmax r (π.decorate .pos κ)
        else 0) :
    ‖treeSeries nPos nNeg ω μ r k t u₀ -
        lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀‖ ≤
      |t| ^ (r + 1) * lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ Tmax r k u₀ := by
  rw [treeSeries_eq_sum_planarTerm, lowRegScheme_eq_sum_approxPlanarTerm,
    lowRegSchemeErrSum_eq_sum_localErrPlanarTerm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π hπ ↦ ?_)
  exact norm_planarTerm_sub_approxPlanarTerm_le hdomNil hsplit hT r .pos π k ht u₀
    (hoscSum m hmr π hπ) (herrSum m hmr π hπ)

/-- Under `IsDuhamelSolution` and `WeightedL1Bound`, every planar Duhamel oscillatory sum at
order `m ≤ r` is summable over leaf frequencies `κ`. -/
theorem oscLeaf_summable_of_weightedL1 {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hsol : IsDuhamelSolution nPos nNeg ω μ u₀ u T)
    (hbd : WeightedL1Bound μ u T r W CW Cμ M)
    (k : Fin d → ℤ) (t : ℝ) {m : ℕ} (hm : m ≤ r) {π : PlanarShape nPos nNeg}
    (hπ : π ∈ planarShapesOfOrd nPos nNeg m) :
    Summable fun κ : π.Leaf → Fin d → ℤ ↦
      if π.rootFreq κ = k then
        π.leafProd .pos κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate .pos κ) t
      else 0 := by
  have hu₀_eq : u 0 = u₀ := funext (duhamelSolution_at_zero hsol)
  have hu₀_sum : Summable fun q ↦ W q ^ (r + 1) * ‖u₀ q‖ := by
    simpa only [hu₀_eq] using hbd.summable_weight 0 Set.left_mem_uIcc
  have hu₀_le : (∑' q, W q ^ (r + 1) * ‖u₀ q‖) ≤ M := by
    simpa only [hu₀_eq] using hbd.tsum_weight_le 0 Set.left_mem_uIcc
  have hord : π.ord = m := mem_planarShapesOfOrd.mp hπ
  exact (planarTerm_mode_summable (ω := ω) (μ := μ) hbd.cw_ge_one hbd.weight_ge_one
    hbd.weight_zero_le hbd.weight_neg hbd.weight_add_le hbd.cμ_nonneg hbd.mult_le
    hu₀_sum hu₀_le .pos π 0 (by omega) t).1 k

/-- **Corollary `main_low_schemes`** (`arXiv:2511.07838`, Section 5, `\eqref{local_low}`):
pointwise Fourier-mode local error bound for the low-regularity scheme $U_k^{n,r}(t, u_0)$:
$$\|u_k(t) - U_k^{n,r}(t, u_0)\| \le |t|^{r+1} \Bigl(C_{\mathrm{tree}} +
  \sum_{T \in \mathcal{T}_0^{\le r, k}} \frac{\|\Upsilon(T)(u_0)\|}{S(T)} E^{n,r}(T)\Bigr).$$ -/
theorem main_low_schemes {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ}
    {domSplit lowSplit : ℕ → Word (Fin d) → List ℕ → ℝ}
    {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hdomNil : ∀ r', domSplit r' [] [] = 0)
    (hsplit : ∀ r' S w m ms,
      domSplit r' (S :: w) (m :: ms) + lowSplit r' (S :: w) (m :: ms) =
        evalTreePhase (liftPhase ω) S + domSplit r' w ms)
    (hsym : DispersiveSymmetry ω μ)
    (hsol : IsDuhamelSolution nPos nNeg ω μ u₀ u T)
    (hbd : WeightedL1Bound μ u T r W CW Cμ M)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (k : Fin d → ℤ)
    (herrSum : ∀ m ≤ r, ∀ π ∈ planarShapesOfOrd nPos nNeg m,
      Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          ‖π.leafProd .pos κ u₀‖ *
            localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) |T| r (π.decorate .pos κ)
        else 0) :
    ‖u t k - lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst nPos nNeg r CW Cμ M T +
          lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀) := by
  have h1 := norm_sub_treeSeries_le hsym hsol hbd ht k
  have h2 := norm_treeSeries_sub_lowRegScheme_le hdomNil hsplit (abs_nonneg T) r k
    (abs_le_of_mem_uIcc_zero ht) u₀
    (fun m hm π hπ ↦ oscLeaf_summable_of_weightedL1 hsol hbd k t hm hπ) herrSum
  have hsplit_sub : u t k - lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀ =
      (u t k - treeSeries nPos nNeg ω μ r k t u₀) +
        (treeSeries nPos nNeg ω μ r k t u₀ -
          lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀) := by ring
  rw [hsplit_sub, mul_add]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- $\ell^1(\mathbb{Z}^d)$ version of Corollary `main_low_schemes`: summability and global
Fourier-space $\ell^1$ error bound for $u(t) - U^{n,r}(t, u_0)$. -/
theorem tsum_norm_sub_lowRegScheme_le {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ}
    {domSplit lowSplit : ℕ → Word (Fin d) → List ℕ → ℝ}
    {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hdomNil : ∀ r', domSplit r' [] [] = 0)
    (hsplit : ∀ r' S w m ms,
      domSplit r' (S :: w) (m :: ms) + lowSplit r' (S :: w) (m :: ms) =
        evalTreePhase (liftPhase ω) S + domSplit r' w ms)
    (hsym : DispersiveSymmetry ω μ)
    (hsol : IsDuhamelSolution nPos nNeg ω μ u₀ u T)
    (hbd : WeightedL1Bound μ u T r W CW Cμ M)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T)
    (herrLeaf : ∀ k, ∀ m ≤ r, ∀ π ∈ planarShapesOfOrd nPos nNeg m,
      Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          ‖π.leafProd .pos κ u₀‖ *
            localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) |T| r (π.decorate .pos κ)
        else 0)
    (herrMode : Summable fun k : Fin d → ℤ ↦
      lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀) :
    (Summable fun k : Fin d → ℤ ↦
        ‖u t k - lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀‖) ∧
      (∑' k : Fin d → ℤ,
        ‖u t k - lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀‖) ≤
        |t| ^ (r + 1) *
          (duhamelTreeErrConst nPos nNeg r CW Cμ M T +
            ∑' k : Fin d → ℤ,
              lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀) := by
  have hts := tsum_norm_sub_treeSeries_le hsym hsol hbd ht
  have hdom : ∀ k : Fin d → ℤ,
      ‖u t k - lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀‖ ≤
        ‖u t k - treeSeries nPos nNeg ω μ r k t u₀‖ +
          |t| ^ (r + 1) * lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀ := by
    intro k
    have h2 := norm_treeSeries_sub_lowRegScheme_le hdomNil hsplit (abs_nonneg T) r k
      (abs_le_of_mem_uIcc_zero ht) u₀
      (fun m hm π hπ ↦ oscLeaf_summable_of_weightedL1 hsol hbd k t hm hπ) (herrLeaf k)
    have hsplit_sub : u t k - lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀ =
        (u t k - treeSeries nPos nNeg ω μ r k t u₀) +
          (treeSeries nPos nNeg ω μ r k t u₀ -
            lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀) := by ring
    rw [hsplit_sub]
    exact (norm_add_le _ _).trans (add_le_add le_rfl h2)
  have hrhs_sum : Summable fun k : Fin d → ℤ ↦
      ‖u t k - treeSeries nPos nNeg ω μ r k t u₀‖ +
        |t| ^ (r + 1) * lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀ :=
    hts.1.add (herrMode.mul_left _)
  have hsum : Summable fun k : Fin d → ℤ ↦
      ‖u t k - lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hrhs_sum
  refine ⟨hsum, ?_⟩
  calc
    ∑' k, ‖u t k - lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀‖
      ≤ ∑' k, (‖u t k - treeSeries nPos nNeg ω μ r k t u₀‖ +
          |t| ^ (r + 1) * lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀) :=
        hsum.tsum_le_tsum hdom hrhs_sum
    _ = (∑' k, ‖u t k - treeSeries nPos nNeg ω μ r k t u₀‖) +
          |t| ^ (r + 1) * ∑' k, lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀ := by
        rw [hts.1.tsum_add (herrMode.mul_left _), tsum_mul_left]
    _ ≤ |t| ^ (r + 1) * duhamelTreeErrConst nPos nNeg r CW Cμ M T +
          |t| ^ (r + 1) * ∑' k, lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀ :=
        add_le_add hts.2 le_rfl
    _ = |t| ^ (r + 1) *
          (duhamelTreeErrConst nPos nNeg r CW Cμ M T +
            ∑' k, lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀) := by ring

/-! ### 4. Remark `local_error_physical` (Fourier synthesis and physical-space error) -/

/-- Physical-space evaluation of a Fourier coefficient sequence $v \in \ell^1(\mathbb{Z}^d)$
at $x \in \mathbb{R}^d$:
$$(\mathcal{F}^{-1} v)(x) = \sum_{k \in \mathbb{Z}^d} v_k
  \exp\Bigl(i \sum_{j=0}^{d-1} k_j x_j\Bigr).$$ -/
noncomputable def fourierEval {d : ℕ} (v : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑' k : Fin d → ℤ, v k * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ))

theorem fourierEval_def {d : ℕ} (v : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) :
    fourierEval v x =
      ∑' k : Fin d → ℤ, v k * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ)) := by
  rfl

private lemma norm_fourierBasis {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ))‖ = 1 := by
  have h : Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ) =
      ((∑ j : Fin d, (k j : ℝ) * x j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Pointwise physical-space difference bound by the $\ell^1(\mathbb{Z}^d)$ norm of Fourier
coefficient differences. -/
theorem norm_fourierEval_sub_le_tsum {d : ℕ} {v w : (Fin d → ℤ) → ℂ}
    (hv : Summable fun k : Fin d → ℤ ↦ ‖v k‖)
    (hw : Summable fun k : Fin d → ℤ ↦ ‖w k‖)
    (x : Fin d → ℝ) :
    ‖fourierEval v x - fourierEval w x‖ ≤ ∑' k : Fin d → ℤ, ‖v k - w k‖ := by
  have hvf : Summable fun k : Fin d → ℤ ↦
      v k * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ)) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, norm_fourierBasis, mul_one] using hv
  have hwf : Summable fun k : Fin d → ℤ ↦
      w k * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ)) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, norm_fourierBasis, mul_one] using hw
  have hdiff_norm : Summable fun k : Fin d → ℤ ↦ ‖v k - w k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sub_le (v k) (w k)) (hv.add hw)
  have hterm_norm : Summable fun k : Fin d → ℤ ↦
      ‖(v k - w k) * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ))‖ := by
    simpa only [norm_mul, norm_fourierBasis, mul_one] using hdiff_norm
  rw [fourierEval_def, fourierEval_def, ← hvf.tsum_sub hwf]
  have hcongr : (fun k : Fin d → ℤ ↦
      v k * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ)) -
      w k * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ))) =
      fun k : Fin d → ℤ ↦
        (v k - w k) * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ)) :=
    funext fun k ↦ by ring
  rw [hcongr]
  refine (norm_tsum_le_tsum_norm hterm_norm).trans_eq ?_
  exact tsum_congr fun k ↦ by rw [norm_mul, norm_fourierBasis, mul_one]

/-- **Remark `local_error_physical`** (`arXiv:2511.07838`, Section 5, `\eqref{eq:deflocalErr}`–
`\eqref{eq:deflocalErrBound}`): physical-space $L^\infty$ local error estimate for the
low-regularity scheme $U^{n,r}(t, u_0)$ at every $x \in \mathbb{R}^d$ and $t \in [0, T]$. -/
theorem local_error_physical {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ}
    {domSplit lowSplit : ℕ → Word (Fin d) → List ℕ → ℝ}
    {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hdomNil : ∀ r', domSplit r' [] [] = 0)
    (hsplit : ∀ r' S w m ms,
      domSplit r' (S :: w) (m :: ms) + lowSplit r' (S :: w) (m :: ms) =
        evalTreePhase (liftPhase ω) S + domSplit r' w ms)
    (hsym : DispersiveSymmetry ω μ)
    (hsol : IsDuhamelSolution nPos nNeg ω μ u₀ u T)
    (hbd : WeightedL1Bound μ u T r W CW Cμ M)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T)
    (herrLeaf : ∀ k, ∀ m ≤ r, ∀ π ∈ planarShapesOfOrd nPos nNeg m,
      Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          ‖π.leafProd .pos κ u₀‖ *
            localErrConst (liftPhase ω) domSplit lowSplit (liftMult μ) |T| r (π.decorate .pos κ)
        else 0)
    (herrMode : Summable fun k : Fin d → ℤ ↦
      lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀)
    (x : Fin d → ℝ) :
    ‖fourierEval (u t) x -
        fourierEval (fun k ↦ lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀) x‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst nPos nNeg r CW Cμ M T +
          ∑' k : Fin d → ℤ,
            lowRegSchemeErrSum nPos nNeg ω domSplit lowSplit μ |T| r k u₀) := by
  have hl1 := tsum_norm_sub_lowRegScheme_le hdomNil hsplit hsym hsol hbd ht herrLeaf herrMode
  have hu_sum : Summable fun k : Fin d → ℤ ↦ ‖u t k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hbd.weight_ge_one k)))
      (hbd.summable_weight t ht)
  have hsch_sum : Summable fun k : Fin d → ℤ ↦
      ‖lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hu_sum.add hl1.1)
    have hrew : lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀ =
        u t k - (u t k - lowRegScheme nPos nNeg ω domSplit lowSplit μ r k t u₀) := by ring
    conv_lhs => rw [hrew]
    exact norm_sub_le (u t k) _
  exact (norm_fourierEval_sub_le_tsum hu_sum hsch_sum x).trans hl1.2

/-! ### 5. Joint non-vacuity witness: exact spatially constant cubic NLS wave -/

/-- Any non-zero leaf-frequency tuple yields zero leaf product on `constNlsInit c`. -/
theorem leafProd_constNlsInit_eq_zero_of_ne_zero {nPos nNeg : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) {κ : π.Leaf → Fin 1 → ℤ} (hκ : κ ≠ 0) (c : ℂ) :
    π.leafProd a κ (constNlsInit c) = 0 := by
  have hex : ∃ ℓ : π.Leaf, κ ℓ ≠ 0 := by
    by_contra h
    push Not at h
    exact hκ (funext h)
  rcases hex with ⟨ℓ, hℓ⟩
  rw [← norm_eq_zero, leafProd_norm_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ])

/-- Evaluating `PlanarShape.rootFreq` on the identically zero leaf assignment gives `0`. -/
theorem rootFreq_zero {nPos nNeg d : ℕ} (π : PlanarShape nPos nNeg) :
    π.rootFreq (0 : π.Leaf → Fin d → ℤ) = 0 := by
  induction π with
  | single => rw [PlanarShape.rootFreq_single]; rfl
  | node posCh negCh ihpos ihneg =>
    simp only [PlanarShape.rootFreq_node]
    have h1 : ∀ i,
        (posCh i).rootFreq
          (fun ℓ ↦ (0 : (PlanarShape.node posCh negCh).Leaf → Fin d → ℤ) (Sum.inl ⟨i, ℓ⟩)) = 0 :=
      fun i ↦ ihpos i
    have h2 : ∀ j,
        (negCh j).rootFreq
          (fun ℓ ↦ (0 : (PlanarShape.node posCh negCh).Leaf → Fin d → ℤ) (Sum.inr ⟨j, ℓ⟩)) = 0 :=
      fun j ↦ ihneg j
    simp [h1, h2]

private lemma constNlsInit_errLeaf_summable
    (domSplit lowSplit : ℕ → Word (Fin 1) → List ℕ → ℝ)
    (c : ℂ) (T : ℝ) (r : ℕ) (k : Fin 1 → ℤ) (π : PlanarShape 2 1) :
    Summable fun κ : π.Leaf → Fin 1 → ℤ ↦
      if π.rootFreq κ = k then
        ‖π.leafProd .pos κ (constNlsInit c)‖ *
          localErrConst (liftPhase duhamelNlsPhase) domSplit lowSplit (liftMult duhamelNlsMult)
            |T| r (π.decorate .pos κ)
      else 0 := by
  classical
  refine summable_of_ne_finset_zero (s := {(0 : π.Leaf → Fin 1 → ℤ)}) fun κ hκ ↦ ?_
  have hne : κ ≠ 0 := by simpa using hκ
  rw [leafProd_constNlsInit_eq_zero_of_ne_zero .pos π hne c, norm_zero, zero_mul, ite_self]

private lemma constNlsInit_errSum_eq_zero_of_ne_zero
    (domSplit lowSplit : ℕ → Word (Fin 1) → List ℕ → ℝ)
    (c : ℂ) (T : ℝ) (r : ℕ) {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    lowRegSchemeErrSum 2 1 duhamelNlsPhase domSplit lowSplit duhamelNlsMult |T| r k
      (constNlsInit c) = 0 := by
  rw [lowRegSchemeErrSum_eq_sum_localErrPlanarTerm]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun π _ ↦ ?_
  rw [localErrPlanarTerm_def]
  refine (tsum_congr fun κ ↦ ?_).trans tsum_zero
  by_cases hκ : κ = 0
  · subst hκ
    rw [rootFreq_zero, ite_eq_right hk.symm]
  · rw [leafProd_constNlsInit_eq_zero_of_ne_zero .pos π hκ c, norm_zero, zero_mul, ite_self]

private lemma constNlsInit_errMode_summable
    (domSplit lowSplit : ℕ → Word (Fin 1) → List ℕ → ℝ)
    (c : ℂ) (T : ℝ) (r : ℕ) :
    Summable fun k : Fin 1 → ℤ ↦
      lowRegSchemeErrSum 2 1 duhamelNlsPhase domSplit lowSplit duhamelNlsMult |T| r k
        (constNlsInit c) := by
  classical
  refine summable_of_ne_finset_zero (s := {(0 : Fin 1 → ℤ)}) fun k hk ↦ ?_
  exact constNlsInit_errSum_eq_zero_of_ne_zero domSplit lowSplit c T r (by simpa using hk)

/-- Exact physical-space evaluation of the spatially constant cubic NLS wave `constNlsWave c t`. -/
theorem fourierEval_constNlsWave (c : ℂ) (t : ℝ) (x : Fin 1 → ℝ) :
    fourierEval (constNlsWave c t) x =
      c * Complex.exp (-Complex.I * (t : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) := by
  rw [fourierEval_def]
  have hfun : (fun k : Fin 1 → ℤ ↦
      constNlsWave c t k * Complex.exp (Complex.I * ∑ j : Fin 1, (k j : ℂ) * (x j : ℂ))) =
      fun k : Fin 1 → ℤ ↦
        if k = 0 then c * Complex.exp (-Complex.I * (t : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) else 0 := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  rw [hfun, tsum_ite_eq]

/-- Non-degeneracy in physical space: for `c ≠ 0`, `fourierEval (constNlsWave c t) x ≠ 0`. -/
theorem constNlsWave_fourierEval_ne_zero {c : ℂ} (hc : c ≠ 0) (t : ℝ) (x : Fin 1 → ℝ) :
    fourierEval (constNlsWave c t) x ≠ 0 := by
  rw [fourierEval_constNlsWave]
  exact mul_ne_zero hc (Complex.exp_ne_zero _)

/-- Joint non-vacuity witness for Corollary `main_low_schemes` on the exact spatially constant
cubic NLS wave solution under any valid phase splitting `(domSplit, lowSplit)`. -/
theorem constNlsWave_main_low_schemes
    (domSplit lowSplit : ℕ → Word (Fin 1) → List ℕ → ℝ)
    (hdomNil : ∀ r', domSplit r' [] [] = 0)
    (hsplit : ∀ r' S w m ms,
      domSplit r' (S :: w) (m :: ms) + lowSplit r' (S :: w) (m :: ms) =
        evalTreePhase (liftPhase duhamelNlsPhase) S + domSplit r' w ms)
    (c : ℂ) (T : ℝ) (r : ℕ) {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (k : Fin 1 → ℤ) :
    ‖constNlsWave c t k -
        lowRegScheme 2 1 duhamelNlsPhase domSplit lowSplit duhamelNlsMult r k t
          (constNlsInit c)‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst 2 1 r 1 1 ‖c‖ T +
          lowRegSchemeErrSum 2 1 duhamelNlsPhase domSplit lowSplit duhamelNlsMult |T| r k
            (constNlsInit c)) :=
  main_low_schemes hdomNil hsplit duhamelNls_dispersiveSymmetry
    (constNlsWave_isDuhamelSolution c T) (constNlsWave_weightedL1Bound c T r) ht k
    (fun _ _ π _ ↦ constNlsInit_errLeaf_summable domSplit lowSplit c T r k π)

/-- Joint non-vacuity witness for Remark `local_error_physical` on the exact spatially constant
cubic NLS wave solution under any valid phase splitting `(domSplit, lowSplit)`. -/
theorem constNlsWave_local_error_physical
    (domSplit lowSplit : ℕ → Word (Fin 1) → List ℕ → ℝ)
    (hdomNil : ∀ r', domSplit r' [] [] = 0)
    (hsplit : ∀ r' S w m ms,
      domSplit r' (S :: w) (m :: ms) + lowSplit r' (S :: w) (m :: ms) =
        evalTreePhase (liftPhase duhamelNlsPhase) S + domSplit r' w ms)
    (c : ℂ) (T : ℝ) (r : ℕ) {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (x : Fin 1 → ℝ) :
    ‖fourierEval (constNlsWave c t) x -
        fourierEval (fun k ↦ lowRegScheme 2 1 duhamelNlsPhase domSplit lowSplit duhamelNlsMult
          r k t (constNlsInit c)) x‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst 2 1 r 1 1 ‖c‖ T +
          ∑' k : Fin 1 → ℤ,
            lowRegSchemeErrSum 2 1 duhamelNlsPhase domSplit lowSplit duhamelNlsMult |T| r k
              (constNlsInit c)) :=
  local_error_physical hdomNil hsplit duhamelNls_dispersiveSymmetry
    (constNlsWave_isDuhamelSolution c T) (constNlsWave_weightedL1Bound c T r) ht
    (fun k _ _ π _ ↦ constNlsInit_errLeaf_summable domSplit lowSplit c T r k π)
    (constNlsInit_errMode_summable domSplit lowSplit c T r) x

end Papers.arxiv_2511_07838
