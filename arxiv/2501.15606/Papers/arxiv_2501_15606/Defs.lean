module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Cho, James Oxley, "Weak maps and
   the Tutte Polynomial", arXiv:2501.15606v3, https://arxiv.org/abs/2501.15606v3, DOI:
   https://doi.org/10.1016/j.aam.2025.102933. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.WeakMap
public import PaperLib.Combinatorics.Matroid.UniformTutte
public import PaperLib.Combinatorics.Matroid.Truncation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Tutte Evaluation Identities for `arXiv:2501.15606`

Defines real Tutte polynomial evaluation `tutteEval`, the real sign function `realSgn`,
element-level counting invariants (`numBases`, `numBasesContaining`, `numRankFlatsContaining`,
`numHyperplanes`, `numHyperplanesContaining`, `numCircuits`, `numCircuitsContaining`,
`numSpanningCircuitsContaining`), and establishes deletion-contraction, duality, hyperbola
`H_1`, continuity, and counting identities used throughout the paper.
-/

public section

open Set Function Matroid

namespace Papers.arxiv_2501_15606

section TutteEval

variable {α β : Type*} {M N : Matroid α} {e : α}

/-- Real evaluation `T(M; x, y)` of the Tutte polynomial of a matroid `M`. -/
@[expose] noncomputable def tutteEval (M : Matroid α) (x y : ℝ) : ℝ :=
  MvPolynomial.aeval ![x, y] M.tuttePoly

/-- Unfolding lemma for `tutteEval`. -/
lemma tutteEval_def (M : Matroid α) (x y : ℝ) :
    tutteEval M x y = MvPolynomial.aeval ![x, y] M.tuttePoly :=
  rfl

/-- Isomorphic matroids (`M.Iso N`) have identical Tutte polynomial evaluations. -/
lemma tutteEval_eq_of_iso {N : Matroid β} (f : M.Iso N) (x y : ℝ) :
    tutteEval M x y = tutteEval N x y := by
  simp only [tutteEval_def, f.tuttePoly_eq]

/-- Isomorphic matroids (`M.IsIso N`) have identical Tutte polynomial evaluations. -/
lemma tutteEval_eq_of_isIso {N : Matroid β} (h : M.IsIso N) (x y : ℝ) :
    tutteEval M x y = tutteEval N x y := by
  obtain ⟨f⟩ := h
  exact tutteEval_eq_of_iso f x y

/-- Empty matroid Tutte evaluation: `T(emptyOn α; x, y) = 1`. -/
@[simp] lemma emptyOn_tutteEval (α : Type*) (x y : ℝ) :
    tutteEval (emptyOn α) x y = 1 := by
  simp [tutteEval_def]

/-- Loop recurrence for `tutteEval`: `T(M; x, y) = y * T(M \ {e}; x, y)`. -/
lemma tutteEval_eq_of_isLoop [M.Finite] (he : M.IsLoop e) (x y : ℝ) :
    tutteEval M x y = y * tutteEval (M ＼ {e}) x y := by
  simp [tutteEval_def, he.tuttePoly_eq]

/-- Coloop contraction recurrence for `tutteEval`: `T(M; x, y) = x * T(M / {e}; x, y)`. -/
lemma tutteEval_eq_of_isColoop [M.Finite] (he : M.IsColoop e) (x y : ℝ) :
    tutteEval M x y = x * tutteEval (M ／ {e}) x y := by
  simp [tutteEval_def, he.tuttePoly_eq]

/-- Coloop deletion recurrence for `tutteEval`: `T(M; x, y) = x * T(M \ {e}; x, y)`. -/
lemma tutteEval_eq_deleteElem_of_isColoop [M.Finite] (he : M.IsColoop e) (x y : ℝ) :
    tutteEval M x y = x * tutteEval (M ＼ {e}) x y := by
  simp [tutteEval_def, he.tuttePoly_eq_deleteElem]

/-- Deletion-contraction recurrence for `tutteEval` at an ordinary element. -/
lemma tutteEval_eq_add_of_not_isLoop_of_not_isColoop [M.Finite] (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) (x y : ℝ) :
    tutteEval M x y = tutteEval (M ＼ {e}) x y + tutteEval (M ／ {e}) x y := by
  simp [tutteEval_def, tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc]

/-- Direct-sum multiplicativity for `tutteEval`. -/
@[simp] lemma disjointSum_tutteEval [M.Finite] [N.Finite] (h : Disjoint M.E N.E) (x y : ℝ) :
    tutteEval (M.disjointSum N h) x y = tutteEval M x y * tutteEval N x y := by
  simp [tutteEval_def]

private lemma mapEmbedding_finite {M : Matroid α} [M.Finite] (f : α ↪ β) :
    (M.mapEmbedding f).Finite :=
  ⟨by rw [mapEmbedding_ground_eq]; exact M.ground_finite.image f⟩

/-- Finiteness of `M.sum N` when `M` and `N` are finite. -/
lemma sum_finite {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] : (M.sum N).Finite :=
  ⟨by rw [sum_ground]; exact (M.ground_finite.image Sum.inl).union (N.ground_finite.image Sum.inr)⟩

private noncomputable def isoMapEmbedding {M : Matroid α} (f : α ↪ β) :
    M.Iso (M.mapEmbedding f) :=
  let g : M.E ≃ (M.mapEmbedding f).E :=
    { toFun := fun x ↦ ⟨f x.1, by rw [mapEmbedding_ground_eq]; exact mem_image_of_mem f x.2⟩
      invFun := fun y ↦
        ⟨Classical.choose ((mapEmbedding_ground_eq M f ▸ y.2) : y.1 ∈ f '' M.E),
          (Classical.choose_spec ((mapEmbedding_ground_eq M f ▸ y.2) : y.1 ∈ f '' M.E)).1⟩
      left_inv := fun x ↦ Subtype.ext (f.injective
        (Classical.choose_spec ((mapEmbedding_ground_eq M f ▸
          (mem_image_of_mem f x.2)) : f x.1 ∈ f '' M.E)).2)
      right_inv := fun y ↦ Subtype.ext
        (Classical.choose_spec ((mapEmbedding_ground_eq M f ▸ y.2) : y.1 ∈ f '' M.E)).2 }
  Iso.ofForallIndep g fun I ↦ by
    have himg : ((↑) '' (g '' I) : Set β) = f '' ((↑) '' I) := by
      ext y
      simp only [mem_image, Subtype.exists]
      constructor
      · rintro ⟨w, hw, ⟨a, ha, haI, hga⟩, hwy⟩
        have hval : f a = y := (congrArg Subtype.val hga).trans hwy
        exact ⟨a, ⟨a, ha, haI, rfl⟩, hval⟩
      · rintro ⟨a, ⟨a', ha', haI, rfl⟩, rfl⟩
        exact ⟨f a', mem_image_of_mem f ha', ⟨a', ha', haI, rfl⟩, rfl⟩
    rw [himg, mapEmbedding_indep_iff, preimage_image_eq _ f.injective,
      and_iff_left (image_subset_range _ _)]

/-- Disjoint-type sum `M.sum N` is isomorphic to the internal `disjointSum` of their canonical
embeddings into `α ⊕ β`. -/
private noncomputable def sumIsoDisjointSum (M : Matroid α) (N : Matroid β) :
    (M.sum N).Iso ((M.mapEmbedding (Function.Embedding.inl (α := α) (β := β))).disjointSum
      (N.mapEmbedding (Function.Embedding.inr (α := α) (β := β))) (by
        rw [mapEmbedding_ground_eq, mapEmbedding_ground_eq, disjoint_left]
        rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
        exact Sum.inl_ne_inr h.symm)) :=
  let fL : α ↪ α ⊕ β := Function.Embedding.inl
  let fR : β ↪ α ⊕ β := Function.Embedding.inr
  let M' := M.mapEmbedding fL
  let N' := N.mapEmbedding fR
  let hdisj : Disjoint M'.E N'.E := by
    rw [mapEmbedding_ground_eq, mapEmbedding_ground_eq, disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    exact Sum.inl_ne_inr h.symm
  let hE : (M.sum N).E = (M'.disjointSum N' hdisj).E := by
    rw [sum_ground, disjointSum_ground_eq, mapEmbedding_ground_eq, mapEmbedding_ground_eq]
    rfl
  let e : (M.sum N).E ≃ (M'.disjointSum N' hdisj).E :=
    { toFun := fun x ↦ ⟨x.1, hE ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hE.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  Iso.ofForallIndep e fun I ↦ by
    have himg : ((↑) '' (e '' I) : Set (α ⊕ β)) = (↑) '' I := by
      ext x
      simp only [mem_image]
      exact ⟨fun ⟨_, ⟨a, ha, hay⟩, hyx⟩ ↦ ⟨a, ha, (congrArg Subtype.val hay).trans hyx⟩,
        fun ⟨a, ha, hax⟩ ↦ ⟨e a, ⟨a, ha, rfl⟩, hax⟩⟩
    rw [himg, disjointSum_indep_iff, sum_indep_iff]
    change M.Indep ((Sum.inl (β := β)) ⁻¹' ((↑) '' I)) ∧
        N.Indep ((Sum.inr (α := α)) ⁻¹' ((↑) '' I)) ↔
      M'.Indep (((↑) '' I) ∩ M'.E) ∧ N'.Indep (((↑) '' I) ∩ N'.E) ∧
        ((↑) '' I : Set (α ⊕ β)) ⊆ M'.E ∪ N'.E
    rw [mapEmbedding_indep_iff, mapEmbedding_indep_iff]
    have hM'E : M'.E = Sum.inl '' M.E := mapEmbedding_ground_eq M fL
    have hN'E : N'.E = Sum.inr '' N.E := mapEmbedding_ground_eq N fR
    have hpreL : fL ⁻¹' (((↑) '' I : Set (α ⊕ β)) ∩ M'.E) =
        (Sum.inl (β := β)) ⁻¹' (((↑) '' I : Set (α ⊕ β))) := by
      ext a
      simp only [mem_preimage, mem_inter_iff, hM'E, mem_image, fL, Function.Embedding.inl_apply]
      refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, ?_⟩⟩
      rcases ha with ⟨w, _, hwa⟩
      have hwE : (w : α ⊕ β) ∈ Sum.inl '' M.E ∪ Sum.inr '' N.E := sum_ground M N ▸ w.2
      rcases hwE with ⟨u, hu, huw⟩ | ⟨v, _, hvw⟩
      · exact ⟨u, hu, congrArg Sum.inl (Sum.inl.inj (huw.trans hwa))⟩
      · exact False.elim (Sum.inr_ne_inl (hvw.trans hwa))
    have hpreR : fR ⁻¹' (((↑) '' I : Set (α ⊕ β)) ∩ N'.E) =
        (Sum.inr (α := α)) ⁻¹' (((↑) '' I : Set (α ⊕ β))) := by
      ext b
      simp only [mem_preimage, mem_inter_iff, hN'E, mem_image, fR, Function.Embedding.inr_apply]
      refine ⟨fun h ↦ h.1, fun hb ↦ ⟨hb, ?_⟩⟩
      rcases hb with ⟨w, _, hwb⟩
      have hwE : (w : α ⊕ β) ∈ Sum.inl '' M.E ∪ Sum.inr '' N.E := sum_ground M N ▸ w.2
      rcases hwE with ⟨u, _, huw⟩ | ⟨v, hv, hvw⟩
      · exact False.elim (Sum.inl_ne_inr (huw.trans hwb))
      · exact ⟨v, hv, congrArg Sum.inr (Sum.inr.inj (hvw.trans hwb))⟩
    have hsubL : ((↑) '' I : Set (α ⊕ β)) ∩ M'.E ⊆ range fL := by
      rintro x ⟨_, hxM⟩
      rw [hM'E] at hxM
      rcases hxM with ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩
    have hsubR : ((↑) '' I : Set (α ⊕ β)) ∩ N'.E ⊆ range fR := by
      rintro x ⟨_, hxN⟩
      rw [hN'E] at hxN
      rcases hxN with ⟨b, _, rfl⟩
      exact ⟨b, rfl⟩
    have hsubI : ((↑) '' I : Set (α ⊕ β)) ⊆ M'.E ∪ N'.E := by
      rw [hM'E, hN'E, ← sum_ground]
      exact Subtype.coe_image_subset (M.sum N).E I
    rw [hpreL, hpreR]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsubL⟩, ⟨h2, hsubR⟩, hsubI⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1.1, h2.1⟩⟩

/-- Tutte polynomial evaluation multiplicativity for `Matroid.sum`. -/
lemma sum_tutteEval {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] (x y : ℝ) :
    tutteEval (M.sum N) x y = tutteEval M x y * tutteEval N x y := by
  have h1 := mapEmbedding_finite (M := M) (Function.Embedding.inl (α := α) (β := β))
  have h2 := mapEmbedding_finite (M := N) (Function.Embedding.inr (α := α) (β := β))
  rw [tutteEval_eq_of_iso (sumIsoDisjointSum M N), disjointSum_tutteEval,
    ← tutteEval_eq_of_iso (isoMapEmbedding (Function.Embedding.inl (α := α) (β := β))),
    ← tutteEval_eq_of_iso (isoMapEmbedding (Function.Embedding.inr (α := α) (β := β)))]

/-- Rank additivity for `Matroid.sum`. -/
lemma sum_rank {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] :
    (M.sum N).rank = M.rank + N.rank := by
  have h1 := mapEmbedding_finite (M := M) (Function.Embedding.inl (α := α) (β := β))
  have h2 := mapEmbedding_finite (M := N) (Function.Embedding.inr (α := α) (β := β))
  rw [(sumIsoDisjointSum M N).rank_eq, disjointSum_rank,
    ← (isoMapEmbedding (M := M) (Function.Embedding.inl (α := α) (β := β))).rank_eq,
    ← (isoMapEmbedding (M := N) (Function.Embedding.inr (α := α) (β := β))).rank_eq]

/-- Ground-set cardinality additivity for `Matroid.sum`. -/
lemma sum_ncard_ground {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] :
    (M.sum N).E.ncard = M.E.ncard + N.E.ncard := by
  have hdisj : Disjoint (Sum.inl '' M.E : Set (α ⊕ β)) (Sum.inr '' N.E) := by
    rw [disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [sum_ground, ncard_union_eq hdisj (M.ground_finite.image Sum.inl)
    (N.ground_finite.image Sum.inr),
    ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective]

/-- Nullity additivity for `Matroid.sum`. -/
lemma sum_nullity_ground {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite] :
    (M.sum N).nullity (M.sum N).E = M.nullity M.E + N.nullity N.E := by
  have hSfin := sum_finite (M := M) (N := N)
  have hS := (M.sum N).rk_add_nullity (X := (M.sum N).E) (by simpa using (M.sum N).ground_finite)
  have hM := M.rk_add_nullity (X := M.E) (by simpa using M.ground_finite)
  have hN := N.rk_add_nullity (X := N.E) (by simpa using N.ground_finite)
  rw [inter_self, rk_ground] at hS hM hN
  have hrk := sum_rank (M := M) (N := N)
  have hcard := sum_ncard_ground (M := M) (N := N)
  omega

/-- Whitney duality for `tutteEval`: `T(M*; x, y) = T(M; y, x)`. -/
lemma dual_tutteEval [M.Finite] (x y : ℝ) :
    tutteEval M✶ x y = tutteEval M y x := by
  rw [tutteEval_def, tutteEval_def, dual_tuttePoly, MvPolynomial.aeval_rename]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Uniform matroid `U_{0, n}` Tutte evaluation: `T(U_{0, n}; x, y) = y ^ n`. -/
@[simp] lemma unif_zero_tutteEval (n : ℕ) (x y : ℝ) :
    tutteEval (unif 0 n) x y = y ^ n := by
  simp [tutteEval_def, unif_zero_tuttePoly]

/-- Uniform matroid `U_{n, n}` Tutte evaluation: `T(U_{n, n}; x, y) = x ^ n`. -/
@[simp] lemma unif_self_tutteEval (n : ℕ) (x y : ℝ) :
    tutteEval (unif n n) x y = x ^ n := by
  simp [tutteEval_def, unif_self_tuttePoly]

/-- Tutte evaluation of `U_{k,k} ⊕ U_{0,m}`: `T(U_{k,k} ⊕ U_{0,m}; x, y) = x^k y^m`. -/
@[simp] lemma unif_sum_unif_tutteEval (k m : ℕ) (x y : ℝ) :
    tutteEval ((unif k k).sum (unif 0 m)) x y = x ^ k * y ^ m := by
  rw [sum_tutteEval, unif_self_tutteEval, unif_zero_tutteEval]

/-- Rank of `U_{k,k} ⊕ U_{0,m}` equals `k`. -/
lemma unif_sum_unif_rank (k m : ℕ) :
    ((unif k k).sum (unif 0 m)).rank = k := by
  rw [sum_rank, unif_rank_eq, unif_rank_eq]
  simp

/-- Ground-set cardinality of `U_{k,k} ⊕ U_{0,m}` equals `k + m`. -/
lemma unif_sum_unif_ncard (k m : ℕ) :
    ((unif k k).sum (unif 0 m)).E.ncard = k + m := by
  rw [sum_ncard_ground, unif_ground, unif_ground, ncard_univ, ncard_univ,
    Nat.card_fin, Nat.card_fin]

/-- Nullity of `U_{k,k} ⊕ U_{0,m}` equals `m`. -/
lemma unif_sum_unif_nullity (k m : ℕ) :
    ((unif k k).sum (unif 0 m)).nullity ((unif k k).sum (unif 0 m)).E = m := by
  have hS := sum_finite (M := unif k k) (N := unif 0 m)
  have h1 := ((unif k k).sum (unif 0 m)).rk_add_nullity
    (X := ((unif k k).sum (unif 0 m)).E) (by simp)
  rw [inter_self, rk_ground, unif_sum_unif_rank, unif_sum_unif_ncard] at h1
  omega

/-- Uniform matroid `U_{1, 2}` Tutte evaluation: `T(U_{1, 2}; x, y) = x + y`. -/
@[simp] lemma unif_one_two_tutteEval (x y : ℝ) :
    tutteEval (unif 1 2) x y = x + y := by
  have h := unif_aeval_tuttePoly_eq (R := ℝ) (r := 1) (n := 2) (by decide) (by decide) x y
  rw [tutteEval_def, h]
  simp

private lemma induction_ncard_ground (P : ∀ M : Matroid α, [M.Finite] → Prop)
    (hbase : ∀ M : Matroid α, [M.Finite] → M.E = ∅ → P M)
    (hstep : ∀ M : Matroid α, [M.Finite] → M.E.Nonempty →
      (∀ N : Matroid α, [N.Finite] → N.E.ncard < M.E.ncard → P N) → P M)
    (M : Matroid α) [M.Finite] : P M := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n → P M from
    this M.E.ncard M le_rfl
  intro n
  induction n with
  | zero =>
    intro M _ h0
    exact hbase M ((ncard_eq_zero M.ground_finite).mp (by omega))
  | succ n ih =>
    intro M _ hle
    rcases eq_or_lt_of_le hle with _ | hlt
    · exact hstep M (nonempty_of_ncard_ne_zero (by omega)) fun N _ _ ↦ ih N (by omega)
    · exact ih M (Nat.lt_succ_iff.mp hlt)

/-- Evaluation of `T(M; x, y)` along the hyperbola `H_1` (`x + y = x * y`, equivalently
`(x - 1) * (y - 1) = 1`): `T(M; x, y) = (x - 1) ^ r(M) * y ^ |E(M)|`. -/
theorem tutteEval_eq_on_hyperbola [M.Finite] {x y : ℝ} (hxy : x + y = x * y) :
    tutteEval M x y = (x - 1) ^ M.rank * y ^ M.E.ncard := by
  refine induction_ncard_ground
    (fun M _ ↦ tutteEval M x y = (x - 1) ^ M.rank * y ^ M.E.ncard) ?_ ?_ M
  · intro M _ hE
    have hE1 : IsEmpty M.E := Set.isEmpty_coe_sort.mpr hE
    have hE2 : IsEmpty (emptyOn α).E := Set.isEmpty_coe_sort.mpr emptyOn_ground
    have hiso : M.Iso (emptyOn α) :=
      Iso.ofForallIndep (Equiv.equivOfIsEmpty M.E (emptyOn α).E) fun I ↦ by
        have hI : I = ∅ := Set.eq_empty_of_isEmpty I
        subst hI
        simp
    have hrk : M.rank = 0 := by rw [← rk_ground, hE, rk_empty]
    rw [tutteEval_eq_of_iso hiso, emptyOn_tutteEval, hrk, hE, ncard_empty, pow_zero, pow_zero,
      mul_one]
  · intro M _ hne ih
    obtain ⟨e, he⟩ := hne
    have hdel_card : (M ＼ {e}).E.ncard + 1 = M.E.ncard := by
      rw [delete_ground]
      exact ncard_sdiff_singleton_add_one he M.ground_finite
    have hcon_card : (M ／ {e}).E.ncard + 1 = M.E.ncard := by
      rw [contract_ground]
      exact ncard_sdiff_singleton_add_one he M.ground_finite
    by_cases hloop : M.IsLoop e
    · have hrk : (M ＼ {e}).rank = M.rank :=
        deleteElem_rank_eq_of_not_isColoop hloop.not_isColoop
      rw [tutteEval_eq_of_isLoop hloop, ih (M ＼ {e}) (by omega), hrk, ← hdel_card, pow_succ]
      ring
    · by_cases hcoloop : M.IsColoop e
      · have hrk : (M ＼ {e}).rank + 1 = M.rank := hcoloop.deleteElem_rank_add_one_eq
        rw [tutteEval_eq_deleteElem_of_isColoop hcoloop, ih (M ＼ {e}) (by omega), ← hrk,
          ← hdel_card, pow_succ, pow_succ]
        have hstep1 : (x - 1) * y = x := by linarith
        calc
          x * ((x - 1) ^ (M ＼ {e}).rank * y ^ (M ＼ {e}).E.ncard)
              = ((x - 1) * y) * (x - 1) ^ (M ＼ {e}).rank * y ^ (M ＼ {e}).E.ncard := by
                  rw [hstep1]; ring
          _ = (x - 1) ^ (M ＼ {e}).rank * (x - 1) * (y ^ (M ＼ {e}).E.ncard * y) := by ring
      · have hnl : M.IsNonloop e := isNonloop_of_not_isLoop he hloop
        have hrk_del : (M ＼ {e}).rank = M.rank := deleteElem_rank_eq_of_not_isColoop hcoloop
        have hrk_con : (M ／ {e}).rank + 1 = M.rank := hnl.contractElem_rank_add_one_eq
        rw [tutteEval_eq_add_of_not_isLoop_of_not_isColoop he hloop hcoloop,
          ih (M ＼ {e}) (by omega), ih (M ／ {e}) (by omega), hrk_del, ← hrk_con,
          ← hdel_card, pow_succ, pow_succ]
        have hstep1 : (x - 1) * y = x := by linarith
        calc
          (x - 1) ^ ((M ／ {e}).rank + 1) * y ^ (M ＼ {e}).E.ncard +
              (x - 1) ^ (M ／ {e}).rank * y ^ (M ／ {e}).E.ncard
              = x * (x - 1) ^ (M ／ {e}).rank * y ^ (M ＼ {e}).E.ncard := by
                  rw [pow_succ, show (M ／ {e}).E.ncard = (M ＼ {e}).E.ncard by omega]
                  ring
          _ = ((x - 1) * y) * (x - 1) ^ (M ／ {e}).rank * y ^ (M ＼ {e}).E.ncard := by
                  rw [hstep1]
          _ = (x - 1) ^ (M ／ {e}).rank * (x - 1) * (y ^ (M ＼ {e}).E.ncard * y) := by ring

/-- Continuity of `y ↦ T(M; x, y)` for fixed `x`. -/
lemma tutteEval_continuous_right (M : Matroid α) (x : ℝ) :
    Continuous (fun y : ℝ ↦ tutteEval M x y) := by
  change Continuous (fun y : ℝ ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) ![x, y] M.tuttePoly)
  induction M.tuttePoly using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    fin_cases i
    · exact hp.mul continuous_const
    · exact hp.mul continuous_id

/-- Continuity of `x ↦ T(M; x, y)` for fixed `y`. -/
lemma tutteEval_continuous_left (M : Matroid α) (y : ℝ) :
    Continuous (fun x : ℝ ↦ tutteEval M x y) := by
  change Continuous (fun x : ℝ ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) ![x, y] M.tuttePoly)
  induction M.tuttePoly using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    fin_cases i
    · exact hp.mul continuous_id
    · exact hp.mul continuous_const

end TutteEval

section RealSgn

/-- The real sign function `sgn : ℝ → {-1, 0, 1}` defined in Section 2 of the paper. -/
noncomputable def realSgn (x : ℝ) : ℤ :=
  if x < 0 then -1 else if x = 0 then 0 else 1

/-- Unfolding lemma for `realSgn`. -/
lemma realSgn_def (x : ℝ) :
    realSgn x = if x < 0 then -1 else if x = 0 then 0 else 1 := by
  unfold realSgn
  rfl

lemma realSgn_eq_one_iff {x : ℝ} : realSgn x = 1 ↔ 0 < x := by
  unfold realSgn
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith⟩
  · have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    exact ⟨fun _ ↦ hpos, fun _ ↦ rfl⟩

lemma realSgn_eq_zero_iff {x : ℝ} : realSgn x = 0 ↔ x = 0 := by
  unfold realSgn
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ False.elim (h2 h)⟩

lemma realSgn_eq_neg_one_iff {x : ℝ} : realSgn x = -1 ↔ x < 0 := by
  unfold realSgn
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ False.elim (h1 h)⟩

lemma realSgn_pos_mul {c x : ℝ} (hc : 0 < c) : realSgn (c * x) = realSgn x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSgn_eq_neg_one_iff.mpr hx, realSgn_eq_neg_one_iff.mpr (mul_neg_of_pos_of_neg hc hx)]
  · rw [mul_zero]
  · rw [realSgn_eq_one_iff.mpr hx, realSgn_eq_one_iff.mpr (mul_pos hc hx)]

lemma realSgn_add_of_eq {a b : ℝ} (h : realSgn a = realSgn b) :
    realSgn (a + b) = realSgn a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hb : b < 0 := realSgn_eq_neg_one_iff.mp (h.symm.trans (realSgn_eq_neg_one_iff.mpr ha))
    rw [realSgn_eq_neg_one_iff.mpr ha, realSgn_eq_neg_one_iff.mpr (by linarith)]
  · have hb : b = 0 := realSgn_eq_zero_iff.mp (h.symm.trans (realSgn_eq_zero_iff.mpr rfl))
    rw [hb, add_zero]
  · have hb : 0 < b := realSgn_eq_one_iff.mp (h.symm.trans (realSgn_eq_one_iff.mpr ha))
    rw [realSgn_eq_one_iff.mpr ha, realSgn_eq_one_iff.mpr (by linarith)]

lemma realSgn_ge_zero_iff {x : ℝ} : 0 ≤ realSgn x ↔ 0 ≤ x := by
  unfold realSgn
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ le_of_eq h2.symm, fun _ ↦ le_rfl⟩
  · exact ⟨fun _ ↦ not_lt.mp h1, fun _ ↦ zero_le_one⟩

end RealSgn

section CountingInvariants

variable {α β : Type*} {M N : Matroid α} {e : α}

/-- `b(M)`: the number of bases of a matroid `M`. -/
noncomputable def numBases (M : Matroid α) : ℕ :=
  {B : Set α | M.IsBase B}.ncard

/-- Unfolding lemma for `numBases`. -/
lemma numBases_def (M : Matroid α) :
    numBases M = {B : Set α | M.IsBase B}.ncard := by
  unfold numBases
  rfl

/-- `b(e; M)`: the number of bases of `M` containing `e`. -/
noncomputable def numBasesContaining (M : Matroid α) (e : α) : ℕ :=
  {B : Set α | M.IsBase B ∧ e ∈ B}.ncard

/-- Unfolding lemma for `numBasesContaining`. -/
lemma numBasesContaining_def (M : Matroid α) (e : α) :
    numBasesContaining M e = {B : Set α | M.IsBase B ∧ e ∈ B}.ncard := by
  unfold numBasesContaining
  rfl

/-- `W_k(e; M)`: the number of rank-`k` flats of `M` containing `e`. -/
noncomputable def numRankFlatsContaining (M : Matroid α) (k : ℕ) (e : α) : ℕ :=
  {F : Set α | M.IsFlat F ∧ M.rk F = k ∧ e ∈ F}.ncard

/-- Unfolding lemma for `numRankFlatsContaining`. -/
lemma numRankFlatsContaining_def (M : Matroid α) (k : ℕ) (e : α) :
    numRankFlatsContaining M k e = {F : Set α | M.IsFlat F ∧ M.rk F = k ∧ e ∈ F}.ncard := by
  unfold numRankFlatsContaining
  rfl

/-- `h(M)`: the number of hyperplanes of `M`. -/
noncomputable def numHyperplanes (M : Matroid α) : ℕ :=
  {H : Set α | M.IsHyperplane H}.ncard

/-- Unfolding lemma for `numHyperplanes`. -/
lemma numHyperplanes_def (M : Matroid α) :
    numHyperplanes M = {H : Set α | M.IsHyperplane H}.ncard := by
  unfold numHyperplanes
  rfl

/-- `h(e; M)`: the number of hyperplanes of `M` containing `e`. -/
noncomputable def numHyperplanesContaining (M : Matroid α) (e : α) : ℕ :=
  {H : Set α | M.IsHyperplane H ∧ e ∈ H}.ncard

/-- Unfolding lemma for `numHyperplanesContaining`. -/
lemma numHyperplanesContaining_def (M : Matroid α) (e : α) :
    numHyperplanesContaining M e = {H : Set α | M.IsHyperplane H ∧ e ∈ H}.ncard := by
  unfold numHyperplanesContaining
  rfl

/-- `γ(M)`: the number of circuits of `M`. -/
noncomputable def numCircuits (M : Matroid α) : ℕ :=
  {C : Set α | M.IsCircuit C}.ncard

/-- Unfolding lemma for `numCircuits`. -/
lemma numCircuits_def (M : Matroid α) :
    numCircuits M = {C : Set α | M.IsCircuit C}.ncard := by
  unfold numCircuits
  rfl

/-- `γ(e; M)`: the number of circuits of `M` containing `e`. -/
noncomputable def numCircuitsContaining (M : Matroid α) (e : α) : ℕ :=
  {C : Set α | M.IsCircuit C ∧ e ∈ C}.ncard

/-- Unfolding lemma for `numCircuitsContaining`. -/
lemma numCircuitsContaining_def (M : Matroid α) (e : α) :
    numCircuitsContaining M e = {C : Set α | M.IsCircuit C ∧ e ∈ C}.ncard := by
  unfold numCircuitsContaining
  rfl

/-- A circuit `C` of `M` is *spanning* if `M.Spanning C`. -/
def IsSpanningCircuit (M : Matroid α) (C : Set α) : Prop :=
  M.IsCircuit C ∧ M.Spanning C

/-- Characterization lemma for `IsSpanningCircuit`. -/
@[simp] lemma isSpanningCircuit_iff (M : Matroid α) (C : Set α) :
    IsSpanningCircuit M C ↔ M.IsCircuit C ∧ M.Spanning C := by
  unfold IsSpanningCircuit
  rfl

/-- `γ'(e; M)`: the number of spanning circuits of `M` containing `e`. -/
noncomputable def numSpanningCircuitsContaining (M : Matroid α) (e : α) : ℕ :=
  {C : Set α | IsSpanningCircuit M C ∧ e ∈ C}.ncard

/-- Unfolding lemma for `numSpanningCircuitsContaining`. -/
lemma numSpanningCircuitsContaining_def (M : Matroid α) (e : α) :
    numSpanningCircuitsContaining M e = {C : Set α | IsSpanningCircuit M C ∧ e ∈ C}.ncard := by
  unfold numSpanningCircuitsContaining
  rfl

private lemma aeval_tuttePoly_int_eq_cast (M : Matroid α) (v : Fin 2 → ℤ) :
    MvPolynomial.aeval (fun i ↦ (v i : ℝ)) M.tuttePoly =
      ((MvPolynomial.eval v M.tuttePoly : ℤ) : ℝ) := by
  change MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i ↦ Int.castRingHom ℝ (v i)) M.tuttePoly =
    Int.castRingHom ℝ (MvPolynomial.eval₂ (RingHom.id ℤ) v M.tuttePoly)
  exact (MvPolynomial.hom_eval₂ M.tuttePoly (RingHom.id ℤ) (Int.castRingHom ℝ) v).symm

lemma tutteEval_one_one_eq_numBases [M.Finite] :
    tutteEval M 1 1 = (numBases M : ℝ) := by
  have h1 : (![1, 1] : Fin 2 → ℝ) = fun i ↦ ((![1, 1] : Fin 2 → ℤ) i : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [tutteEval_def, h1, aeval_tuttePoly_int_eq_cast, eval_one_one_tuttePoly]
  simp [numBases]

lemma tutteEval_two_one_eq_ncard_indep [M.Finite] :
    tutteEval M 2 1 = ({I : Set α | M.Indep I}.ncard : ℝ) := by
  have h1 : (![2, 1] : Fin 2 → ℝ) = fun i ↦ ((![2, 1] : Fin 2 → ℤ) i : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [tutteEval_def, h1, aeval_tuttePoly_int_eq_cast, eval_two_one_tuttePoly]
  simp

lemma tutteEval_one_two_eq_ncard_spanning [M.Finite] :
    tutteEval M 1 2 = ({S : Set α | M.Spanning S}.ncard : ℝ) := by
  have h1 : (![1, 2] : Fin 2 → ℝ) = fun i ↦ ((![1, 2] : Fin 2 → ℤ) i : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [tutteEval_def, h1, aeval_tuttePoly_int_eq_cast, eval_one_two_tuttePoly]
  simp

lemma numBasesContaining_eq_zero_of_isLoop (he : M.IsLoop e) :
    numBasesContaining M e = 0 := by
  unfold numBasesContaining
  have hempty : {B : Set α | M.IsBase B ∧ e ∈ B} = ∅ := by
    ext B
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hB heB
    exact he.not_indep_of_mem heB hB.indep
  rw [hempty, ncard_empty]

lemma numBasesContaining_eq_numBases_of_isColoop (he : M.IsColoop e) :
    numBasesContaining M e = numBases M := by
  unfold numBasesContaining numBases
  congr 1
  ext B
  simp only [mem_ofPred_eq, and_iff_left_iff_imp]
  exact fun hB ↦ he.mem_of_isBase hB

lemma numBasesContaining_eq_numBases_contractElem (he : M.IsNonloop e) :
    numBasesContaining M e = numBases (M ／ {e}) := by
  unfold numBasesContaining numBases
  have hbij : BijOn (fun B : Set α ↦ B \ {e})
      {B : Set α | M.IsBase B ∧ e ∈ B} {B' : Set α | (M ／ {e}).IsBase B'} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro B ⟨hB, heB⟩
      rw [mem_ofPred_eq, he.indep.contract_isBase_iff]
      refine ⟨?_, disjoint_sdiff_left⟩
      rwa [union_singleton, insert_sdiff_singleton, insert_eq_of_mem heB]
    · rintro B₁ ⟨_, he₁⟩ B₂ ⟨_, he₂⟩ (heq : B₁ \ {e} = B₂ \ {e})
      have h1 : insert e (B₁ \ {e}) = insert e (B₂ \ {e}) := congrArg (insert e) heq
      rwa [insert_sdiff_singleton, insert_eq_of_mem he₁,
        insert_sdiff_singleton, insert_eq_of_mem he₂] at h1
    · rintro B' (hB' : (M ／ {e}).IsBase B')
      rw [he.indep.contract_isBase_iff, disjoint_singleton_right, union_singleton] at hB'
      refine ⟨insert e B', ⟨hB'.1, mem_insert e B'⟩, ?_⟩
      exact insert_sdiff_self_of_notMem hB'.2
  exact hbij.ncard_eq

lemma numRankFlatsContaining_zero_eq_zero [RankFinite M] (he : M.IsNonloop e) :
    numRankFlatsContaining M 0 e = 0 := by
  unfold numRankFlatsContaining
  have hempty : {F : Set α | M.IsFlat F ∧ M.rk F = 0 ∧ e ∈ F} = ∅ := by
    ext F
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hF hrk heF
    have h1 : 1 ≤ M.rk F := by
      calc
        1 = ({e} : Set α).ncard := (ncard_singleton e).symm
        _ = M.rk {e} := he.indep.rk_eq_ncard.symm
        _ ≤ M.rk F := M.rk_mono (singleton_subset_iff.mpr heF)
    omega
  rw [hempty, ncard_empty]

lemma numRankFlatsContaining_eq_whitneySecond_contractElem [M.Finite]
    (he : M.IsNonloop e) {k : ℕ} (hk : 1 ≤ k) :
    numRankFlatsContaining M k e = (M ／ {e}).whitneySecond (k - 1) := by
  unfold numRankFlatsContaining
  rw [whitneySecond_eq_ncard_isFlat]
  have hbij : BijOn (fun F : Set α ↦ F \ {e})
      {F : Set α | M.IsFlat F ∧ M.rk F = k ∧ e ∈ F}
      {F' : Set α | (M ／ {e}).IsFlat F' ∧ (M ／ {e}).rk F' = k - 1} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro F ⟨hF, hrk, heF⟩
      simp only [mem_ofPred_eq]
      have hF' : (M ／ {e}).IsFlat (F \ {e}) := by
        rw [isFlat_iff_closure_eq, contract_closure_eq,
          sdiff_union_of_subset (singleton_subset_iff.mpr heF), hF.closure]
      refine ⟨hF', ?_⟩
      have h1 := M.contract_rk_add_rk_eq {e} (F \ {e})
      rw [sdiff_union_of_subset (singleton_subset_iff.mpr heF),
        he.indep.rk_eq_ncard, ncard_singleton, hrk] at h1
      omega
    · rintro F₁ ⟨_, _, he₁⟩ F₂ ⟨_, _, he₂⟩ (heq : F₁ \ {e} = F₂ \ {e})
      have h1 : insert e (F₁ \ {e}) = insert e (F₂ \ {e}) := congrArg (insert e) heq
      rwa [insert_sdiff_singleton, insert_eq_of_mem he₁,
        insert_sdiff_singleton, insert_eq_of_mem he₂] at h1
    · rintro F' ⟨hF', hrk'⟩
      have hsub' : F' ⊆ M.E \ {e} := hF'.subset_ground
      have henot : e ∉ F' := fun h ↦ (hsub' h).2 rfl
      have hcl : M.closure (insert e F') \ {e} = F' := by
        have h1 := hF'.closure
        rwa [contract_closure_eq, union_singleton] at h1
      have hcl_eq : M.closure (insert e F') = insert e F' := by
        have h2 : insert e (M.closure (insert e F') \ {e}) = insert e F' :=
          congrArg (insert e) hcl
        rw [insert_sdiff_singleton, insert_eq_of_mem
          (M.mem_closure_of_mem' (mem_insert e F') he.mem_ground)] at h2
        exact h2
      have hflat : M.IsFlat (insert e F') := isFlat_iff_closure_eq.mpr hcl_eq
      refine ⟨insert e F', ⟨hflat, ?_, mem_insert e F'⟩, insert_sdiff_self_of_notMem henot⟩
      have h1 := M.contract_rk_add_rk_eq {e} F'
      rw [union_singleton, he.indep.rk_eq_ncard, ncard_singleton, hrk'] at h1
      omega
  exact hbij.ncard_eq

lemma numHyperplanes_eq_whitneySecond [RankFinite M] (hr : 1 ≤ M.rank) :
    numHyperplanes M = M.whitneySecond (M.rank - 1) := by
  unfold numHyperplanes
  rw [whitneySecond_eq_ncard_isFlat]
  congr 1
  ext H
  simp only [mem_ofPred_eq, M.isHyperplane_iff_rk_add_one_eq_rank]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

lemma numHyperplanesContaining_eq_numRankFlatsContaining [RankFinite M] (hr : 1 ≤ M.rank) (e : α) :
    numHyperplanesContaining M e = numRankFlatsContaining M (M.rank - 1) e := by
  unfold numHyperplanesContaining numRankFlatsContaining
  congr 1
  ext H
  simp only [mem_ofPred_eq, M.isHyperplane_iff_rk_add_one_eq_rank, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

lemma numCircuitsContaining_add_numHyperplanesContaining_dual [M.Finite] (he : e ∈ M.E) :
    numCircuitsContaining M e + numHyperplanesContaining M✶ e = numHyperplanes M✶ := by
  unfold numCircuitsContaining numHyperplanesContaining numHyperplanes
  have hbij : BijOn (fun C : Set α ↦ M.E \ C)
      {C : Set α | M.IsCircuit C ∧ e ∈ C}
      {H : Set α | M✶.IsHyperplane H ∧ e ∉ H} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro C ⟨hC, heC⟩
      simp only [mem_ofPred_eq, mem_sdiff, heC, not_true_eq_false, and_false, not_false_eq_true,
        and_true]
      rw [M✶.isHyperplane_iff_compl_isCocircuit, dual_ground, dual_isCocircuit_iff,
        sdiff_sdiff_cancel_left hC.subset_ground]
      exact ⟨hC, sdiff_subset⟩
    · rintro C₁ ⟨hC₁, _⟩ C₂ ⟨hC₂, _⟩ (heq : M.E \ C₁ = M.E \ C₂)
      rw [← sdiff_sdiff_cancel_left hC₁.subset_ground, heq,
        sdiff_sdiff_cancel_left hC₂.subset_ground]
    · rintro H ⟨hH, heH⟩
      rw [M✶.isHyperplane_iff_compl_isCocircuit, dual_ground, dual_isCocircuit_iff] at hH
      refine ⟨M.E \ H, ⟨hH.1, ⟨he, heH⟩⟩, ?_⟩
      exact sdiff_sdiff_cancel_left hH.2
  rw [hbij.ncard_eq]
  have hfin : {H : Set α | M✶.IsHyperplane H}.Finite :=
    M✶.ground_finite.powerset.subset fun H hH ↦ hH.subset_ground
  have hunion : {H : Set α | M✶.IsHyperplane H ∧ e ∉ H} ∪
      {H : Set α | M✶.IsHyperplane H ∧ e ∈ H} = {H : Set α | M✶.IsHyperplane H} := by
    ext H
    simp only [mem_union, mem_ofPred_eq]
    tauto
  have hdisj : Disjoint {H : Set α | M✶.IsHyperplane H ∧ e ∉ H}
      {H : Set α | M✶.IsHyperplane H ∧ e ∈ H} := by
    rw [disjoint_left]
    intro H h1 h2
    exact h1.2 h2.2
  rw [← hunion, ncard_union_eq hdisj (hfin.subset fun H hH ↦ hH.1)
    (hfin.subset fun H hH ↦ hH.1)]

lemma numBases_pos [M.Finite] : 0 < numBases M := by
  rw [numBases_def]
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hfin : {B : Set α | M.IsBase B}.Finite :=
    M.ground_finite.powerset.subset fun B hB ↦ hB.subset_ground
  exact (ncard_pos hfin).mpr ⟨B, hB⟩

lemma numBasesContaining_le_numBases [M.Finite] (e : α) :
    numBasesContaining M e ≤ numBases M := by
  rw [numBasesContaining_def, numBases_def]
  exact ncard_le_ncard (fun B hB ↦ hB.1)
    (M.ground_finite.powerset.subset fun B hB ↦ hB.subset_ground)

lemma numBasesContaining_pos_iff [M.Finite] (he : e ∈ M.E) :
    0 < numBasesContaining M e ↔ ¬ M.IsLoop e := by
  rw [numBasesContaining_def]
  have hfin : {B : Set α | M.IsBase B ∧ e ∈ B}.Finite :=
    M.ground_finite.powerset.subset fun B hB ↦ hB.1.subset_ground
  rw [ncard_pos hfin]
  refine ⟨fun ⟨B, hB, heB⟩ hloop ↦ hloop.not_indep_of_mem heB hB.indep, fun hnl ↦ ?_⟩
  have hnl' : M.IsNonloop e := isNonloop_of_not_isLoop he hnl
  obtain ⟨B, hB, heB⟩ := hnl'.indep.exists_isBase_superset
  exact ⟨B, hB, heB (mem_singleton e)⟩

lemma numBasesContaining_eq_numBases_iff [M.Finite] :
    numBasesContaining M e = numBases M ↔ M.IsColoop e := by
  refine ⟨fun heq ↦ ?_, numBasesContaining_eq_numBases_of_isColoop⟩
  rw [isColoop_iff_forall_mem_isBase]
  intro B hB
  have hfin : {B : Set α | M.IsBase B}.Finite :=
    M.ground_finite.powerset.subset fun B hB ↦ hB.subset_ground
  have hsub : {B : Set α | M.IsBase B ∧ e ∈ B} = {B : Set α | M.IsBase B} := by
    apply Set.eq_of_subset_of_ncard_le (s := {B : Set α | M.IsBase B ∧ e ∈ B})
      (t := {B : Set α | M.IsBase B}) (fun _ h ↦ h.1) _ hfin
    rw [← numBasesContaining_def, ← numBases_def, heq]
  have hmem : B ∈ {B : Set α | M.IsBase B ∧ e ∈ B} := hsub ▸ hB
  exact hmem.2

lemma numBasesContaining_deleteElem_of_isLoop_or_isColoop {f : α} (hfe : f ≠ e)
    (he : M.IsLoop e ∨ M.IsColoop e) :
    numBasesContaining (M ＼ {e}) f = numBasesContaining M f := by
  rw [numBasesContaining_def, numBasesContaining_def]
  rcases he with hloop | hcoloop
  · congr 1
    ext B
    simp only [mem_ofPred_eq, delete_isBase_iff]
    refine and_congr_left fun _ ↦ ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
    · have hcl : M.E ⊆ M.closure B := by
        intro x hx
        by_cases hxe : x = e
        · subst hxe; exact hloop.mem_closure B
        · exact hB.subset_closure ⟨hx, hxe⟩
      exact hB.indep.isBase_of_spanning ⟨Subset.antisymm (M.closure_subset_ground B) hcl,
        hB.indep.subset_ground⟩
    · have heB : e ∉ B := fun h ↦ hloop.not_indep_of_mem h hB.indep
      exact hB.indep.isBasis_of_subset_of_subset_closure
        (subset_sdiff_singleton hB.subset_ground heB) (sdiff_subset.trans hB.closure_eq.symm.subset)
  · have hdel : M ＼ {e} = M ／ {e} :=
      (contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr hcoloop)).symm
    rw [hdel]
    have hbij : BijOn (fun B : Set α ↦ B \ {e})
        {B : Set α | M.IsBase B ∧ f ∈ B} {B' : Set α | (M ／ {e}).IsBase B' ∧ f ∈ B'} := by
      refine ⟨?_, ?_, ?_⟩
      · rintro B ⟨hB, hfB⟩
        refine ⟨?_, ⟨hfB, hfe⟩⟩
        rw [hcoloop.isNonloop.indep.contract_isBase_iff, union_singleton, insert_sdiff_singleton,
          insert_eq_of_mem (hcoloop.mem_of_isBase hB)]
        exact ⟨hB, disjoint_sdiff_left⟩
      · rintro B₁ ⟨hB₁, _⟩ B₂ ⟨hB₂, _⟩ (heq : B₁ \ {e} = B₂ \ {e})
        have he₁ : e ∈ B₁ := hcoloop.mem_of_isBase hB₁
        have he₂ : e ∈ B₂ := hcoloop.mem_of_isBase hB₂
        have h1 := congrArg (insert e) heq
        rwa [insert_sdiff_singleton, insert_eq_of_mem he₁,
          insert_sdiff_singleton, insert_eq_of_mem he₂] at h1
      · rintro B' ⟨hB', hfB'⟩
        rw [hcoloop.isNonloop.indep.contract_isBase_iff, union_singleton,
          disjoint_singleton_right] at hB'
        exact ⟨insert e B', ⟨hB'.1, mem_insert_of_mem e hfB'⟩,
          insert_sdiff_self_of_notMem hB'.2⟩
    exact hbij.ncard_eq.symm

lemma numBases_deleteElem_of_isLoop_or_isColoop [M.Finite]
    (he : M.IsLoop e ∨ M.IsColoop e) :
    numBases (M ＼ {e}) = numBases M := by
  rw [← Nat.cast_inj (R := ℝ), ← tutteEval_one_one_eq_numBases, ← tutteEval_one_one_eq_numBases]
  rcases he with hloop | hcoloop
  · rw [tutteEval_eq_of_isLoop hloop 1 1, one_mul]
  · rw [tutteEval_eq_deleteElem_of_isColoop hcoloop 1 1, one_mul]

lemma numBases_eq_add_deleteElem_contractElem [M.Finite] (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) :
    numBases M = numBases (M ＼ {e}) + numBases (M ／ {e}) := by
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, ← tutteEval_one_one_eq_numBases,
    ← tutteEval_one_one_eq_numBases, ← tutteEval_one_one_eq_numBases]
  exact tutteEval_eq_add_of_not_isLoop_of_not_isColoop he hl hc 1 1

lemma numHyperplanesContaining_le_numHyperplanes [M.Finite] (e : α) :
    numHyperplanesContaining M e ≤ numHyperplanes M := by
  rw [numHyperplanesContaining_def, numHyperplanes_def]
  exact ncard_le_ncard (fun _ h ↦ h.1)
    (M.ground_finite.powerset.subset fun H hH ↦ hH.subset_ground)

lemma numHyperplanesContaining_eq_numHyperplanes_of_isLoop (he : M.IsLoop e) :
    numHyperplanesContaining M e = numHyperplanes M := by
  rw [numHyperplanesContaining_def, numHyperplanes_def]
  congr 1
  ext H
  simp only [mem_ofPred_eq, and_iff_left_iff_imp]
  intro hH
  exact hH.isFlat.loops_subset he

lemma exists_isHyperplane_notMem_of_isNonloop [M.Finite] (he : M.IsNonloop e) :
    ∃ H : Set α, M.IsHyperplane H ∧ e ∉ H := by
  obtain ⟨B, hB, heB⟩ := he.indep.exists_isBase_superset
  have heB' : e ∈ B := heB (mem_singleton e)
  refine ⟨M.closure (B \ {e}), ?_, ?_⟩
  · have hr : 1 ≤ M.rank := by
      have := hB.ncard_eq_rank
      have hpos : 0 < B.ncard := (ncard_pos hB.finite).mpr ⟨e, heB'⟩
      omega
    rw [M.isHyperplane_iff_rk_add_one_eq_rank]
    refine ⟨M.isFlat_closure (B \ {e}), ?_⟩
    rw [rk_closure_eq, (hB.indep.sdiff {e}).rk_eq_ncard,
      ncard_sdiff_singleton_add_one heB' hB.finite, hB.ncard_eq_rank]
  · intro hecl
    refine ((hB.indep.sdiff {e}).notMem_closure_iff he.mem_ground).mpr ?_ hecl
    rw [insert_sdiff_singleton, insert_eq_of_mem heB']
    exact ⟨hB.indep, fun h ↦ h.2 rfl⟩

lemma numHyperplanesContaining_lt_numHyperplanes_of_isNonloop [M.Finite] (he : M.IsNonloop e) :
    numHyperplanesContaining M e < numHyperplanes M := by
  rw [numHyperplanesContaining_def, numHyperplanes_def]
  obtain ⟨H₀, hH₀, heH₀⟩ := exists_isHyperplane_notMem_of_isNonloop he
  have hfin : {H : Set α | M.IsHyperplane H}.Finite :=
    M.ground_finite.powerset.subset fun H hH ↦ hH.subset_ground
  exact ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨fun _ h ↦ h.1, fun heq ↦ by
    have hmem : H₀ ∈ {H : Set α | M.IsHyperplane H ∧ e ∈ H} := heq ▸ hH₀
    exact heH₀ hmem.2⟩) hfin

lemma numRankFlatsContaining_zero_eq_one_of_isLoop [M.Finite] (he : M.IsLoop e) :
    numRankFlatsContaining M 0 e = 1 := by
  rw [numRankFlatsContaining_def]
  have hset : {F : Set α | M.IsFlat F ∧ M.rk F = 0 ∧ e ∈ F} = {M.loops} := by
    ext F
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hF, hrk, _⟩ ↦ ?_, fun hF ↦ ?_⟩
    · rw [← hF.closure]
      have hrk0 : M.rk F = 0 := hrk
      exact Subset.antisymm (fun x hx ↦ by
        rw [← isLoop_iff]
        by_contra hnot
        have hxF : x ∈ F := hF.closure ▸ hx
        have hxnl : M.IsNonloop x := isNonloop_of_not_isLoop (hF.subset_ground hxF) hnot
        have h1 : 1 ≤ M.rk F := by
          calc
            1 = ({x} : Set α).ncard := (ncard_singleton x).symm
            _ = M.rk {x} := hxnl.indep.rk_eq_ncard.symm
            _ ≤ M.rk F := M.rk_mono (singleton_subset_iff.mpr hxF)
        omega) (M.closure_subset_closure (empty_subset F))
    · subst hF
      exact ⟨M.isFlat_closure ∅, by rw [loops, rk_closure_eq, rk_empty], he⟩
  rw [hset, ncard_singleton]

lemma numRankFlatsContaining_le_whitneySecond [M.Finite] (k : ℕ) (e : α) :
    numRankFlatsContaining M k e ≤ M.whitneySecond k := by
  rw [numRankFlatsContaining_def, whitneySecond_eq_ncard_isFlat]
  exact ncard_le_ncard (fun _ ⟨hF, hrk, _⟩ ↦ ⟨hF, hrk⟩)
    (M.ground_finite.powerset.subset fun F hF ↦ hF.1.subset_ground)

lemma numCircuitsContaining_eq_numHyperplanes_sub_dual [M.Finite] (he : e ∈ M.E) :
    numCircuitsContaining M e = numHyperplanes M✶ - numHyperplanesContaining M✶ e := by
  have h := numCircuitsContaining_add_numHyperplanesContaining_dual he
  omega

end CountingInvariants

end Papers.arxiv_2501_15606
