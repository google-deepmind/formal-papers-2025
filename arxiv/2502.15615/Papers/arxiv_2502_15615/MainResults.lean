module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson Tezzin, Bárbara Amaral, Jonte R.
   Hance, "Sufficiency of the counterfactual account of Lüders' rule to rule out ontological
   models of quantum mechanics", arXiv:2502.15615 (v3), https://arxiv.org/abs/2502.15615v3, DOI:
   https://doi.org/10.1103/65zd-1lys. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15615.OntologicalModels
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.TFAE

import Mathlib.Data.Finset.Sort

/-!
# Kolmogorov Extension, Impossibility Theorem, Counterexamples, and Non-Vacuity

Formalization of Appendix A (`sec:measureTheory`, Theorem `thm:kolmogorov`), Section 6.2
(`sec:incompatibilityObstructs`, Proposition `prop:impossibility` and Corollary
`cor:impossibility`), and Appendix B (`Proof of Proposition~\ref{prop:impossibility}`) of Tezzin,
Amaral, and Hance (*Phys. Rev. A* 112, 052208, `arXiv:2502.15615v3`).

## Main declarations

- `Papers.arxiv_2502_15615.kolmogorov_finite_extension`,
  `Papers.arxiv_2502_15615.existsUnique_kolmogorov_finite_extension`: Kolmogorov extension
  theorem for finite probability spaces over arbitrary index sets (`thm:kolmogorov`), repaired by
  indexing finite sequences via distinct-coordinate embeddings `Fin m ↪ ι`.
- `Papers.arxiv_2502_15615.kolmogorov_without_distinctness_counterexample`: counterexample on
  `Unit → Bool` demonstrating failure of `thm:kolmogorov` when repeated indices are allowed.
- `Papers.arxiv_2502_15615.PairwiseCompatibleSet.of_stateUpdatingModel`: forward implication
  `(a) → (c)` of Proposition 1 showing any state-updating ontological model forces pairwise
  compatibility across arbitrary measurable ontic spaces.
- `Papers.arxiv_2502_15615.DeterministicOntologicalModel.canonicalModel`: converse `(c) → (b)`
  constructing a canonical deterministic state-updating ontological model on the product spectrum
  $\prod_{\hat{A} \in \mathcal{O}_S} \sigma(\hat{A})$ via Kolmogorov extension.
- `Papers.arxiv_2502_15615.prop_impossibility`: full equivalence Proposition 1
  (`prop:impossibility`) between state-updating ontological models, deterministic state-updating
  ontological models, and pairwise compatibility.
- `Papers.arxiv_2502_15615.cor_impossibility`,
  `Papers.arxiv_2502_15615.exists_noncompatible_observables`: impossibility corollary
  (`cor:impossibility`) repaired with `2 ≤ Module.finrank ℂ H`, paired with
  `Papers.arxiv_2502_15615.cor_impossibility_one_dim_counterexample` on $H = \mathbb{C}$.
- `Papers.arxiv_2502_15615.qubit_compatible_scenario_nonvacuous`,
  `Papers.arxiv_2502_15615.qubit_impossibility_nonvacuous`: concrete intended-domain
  non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

- `main.tex` (`arXiv:2502.15615v3`):
  - Appendix A (`thm:kolmogorov`, `eq:kolmogorovViaSet`, `ll. 770–801`):
    `kolmogorov_finite_extension`, `existsUnique_kolmogorov_finite_extension`,
    `kolmogorov_without_distinctness_counterexample`.
  - Section 6.2 & Appendix B (`prop:impossibility`, `ll. 594–600`, `ll. 910–952`):
    `PairwiseCompatibleSet.of_stateUpdatingModel`, `DeterministicOntologicalModel.canonicalModel`,
    `prop_impossibility`, `prop_impossibility_iff_det`, `prop_impossibility_iff_compatible`.
  - Section 6.2 (`cor:impossibility`, `ll. 603–606`):
    `exists_noncompatible_observables`, `cor_impossibility`,
    `cor_impossibility_one_dim_counterexample`.

## Formalization Notes

1. `thm:kolmogorov` (`main.tex` ll. 770–795): missing distinctness hypothesis on finite
   sequences $(A_1, \dots, A_m)$. Repaired using embeddings `Fin m ↪ ι`; counterexample proved in
   `kolmogorov_without_distinctness_counterexample`.
2. `cor:impossibility` (`main.tex` ll. 603–606): requires $2 \le \dim_{\mathbb{C}} \mathcal{H}$
   because $1$-dimensional systems such as $H = \mathbb{C}$ have nonempty quantum states and all
   observables compatible (`cor_impossibility_one_dim_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2502_15615

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

universe u

section KolmogorovFiniteExtension

/-- Canonical embedding of `Fin J.card` into `ι` enumerating a finite subset `J : Finset ι`. -/
noncomputable def finsetEmb {ι : Type*} (J : Finset ι) : Fin J.card ↪ ι :=
  ⟨fun k ↦ (J.equivFin.symm k).1, fun _ _ h ↦ J.equivFin.symm.injective (Subtype.ext h)⟩

lemma finsetEmb_apply {ι : Type*} (J : Finset ι) (k : Fin J.card) :
    finsetEmb J k = (J.equivFin.symm k).1 :=
  rfl

/-- Measurable equivalence identifying coordinates indexed by `finsetEmb J` with those indexed
by `J`. -/
noncomputable def finsetEquiv {ι : Type*} (Λ : ι → Type*) [∀ i, MeasurableSpace (Λ i)]
    (J : Finset ι) :
    (∀ k : Fin J.card, Λ (finsetEmb J k)) ≃ᵐ (∀ j : J, Λ j.1) :=
  MeasurableEquiv.piCongrLeft (fun j : J ↦ Λ j.1) J.equivFin.symm

lemma finsetEquiv_symm_apply {ι : Type*} (Λ : ι → Type*) [∀ i, MeasurableSpace (Λ i)]
    (J : Finset ι) (y : ∀ j : J, Λ j.1) (k : Fin J.card) :
    (finsetEquiv Λ J).symm y k = y (J.equivFin.symm k) :=
  Equiv.piCongrLeft_symm_apply (fun j : J ↦ Λ j.1) J.equivFin.symm y k

lemma finsetEquiv_apply_symm {ι : Type*} (Λ : ι → Type*) [∀ i, MeasurableSpace (Λ i)]
    (J : Finset ι) (z : ∀ k : Fin J.card, Λ (finsetEmb J k)) (k : Fin J.card) :
    finsetEquiv Λ J z (J.equivFin.symm k) = z k :=
  Equiv.piCongrLeft_apply_apply (fun j : J ↦ Λ j.1) J.equivFin.symm z k

/-- Finite-subset projective measure family induced by finite-tuple probability measures `P`. -/
noncomputable def kolmogorovProjectiveFamily {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    (J : Finset ι) : Measure (∀ j : J, Λ j.1) :=
  (P (finsetEmb J)).map (finsetEquiv Λ J)

lemma kolmogorovProjectiveFamily_def {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j))) (J : Finset ι) :
    kolmogorovProjectiveFamily P J = (P (finsetEmb J)).map (finsetEquiv Λ J) :=
  rfl

instance instIsProbabilityMeasureKolmogorovProjectiveFamily {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    [∀ {m : ℕ} (A : Fin m ↪ ι), IsProbabilityMeasure (P A)] (J : Finset ι) :
    IsProbabilityMeasure (kolmogorovProjectiveFamily P J) :=
  (Measure.isProbabilityMeasure_map_iff (finsetEquiv Λ J).measurable.aemeasurable).mpr inferInstance

private lemma set_heq_of_dep_eq {α : Type*} {f : α → Type*} {a b : α} (h : a = b)
    (g : ∀ x, Set (f x)) : HEq (g a) (g b) := by
  subst h
  exact HEq.rfl

private lemma singleton_heq_of_eq {α : Type*} {f : α → Type*} {a b : α} (h : a = b)
    (g : ∀ x, f x) : HEq ({g a} : Set (f a)) ({g b} : Set (f b)) := by
  subst h
  exact HEq.rfl

private lemma heq_eval_of_eq {α : Type*} {f : α → Type*} {a b : α} (h : a = b)
    (w : ∀ x, f x) : HEq (w a) (w b) := by
  subst h
  exact HEq.rfl

private lemma cast_heq_of_eq {α : Type*} {f : α → Type*} {a b : α} (h : a = b) (x : f a) :
    HEq (congrArg f h ▸ x) x := by
  subst h
  exact HEq.rfl

private lemma measure_univ_pi_congr_emb {ι : Type*} {Λ : ι → Type*} [∀ i, MeasurableSpace (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    {m : ℕ} {A B : Fin m ↪ ι} (hAB : A = B)
    (ΔA : ∀ j : Fin m, Set (Λ (A j))) (ΔB : ∀ j : Fin m, Set (Λ (B j)))
    (hΔ : ∀ j : Fin m, HEq (ΔA j) (ΔB j)) :
    P A (Set.univ.pi ΔA) = P B (Set.univ.pi ΔB) := by
  subst hAB
  have heq : ΔA = ΔB := funext fun j ↦ eq_of_heq (hΔ j)
  subst heq
  rfl

private lemma marg_emb_of_strictMono {ι : Type*} {Λ : ι → Type*} [∀ i, MeasurableSpace (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    (hperm : ∀ {m : ℕ} (A : Fin m ↪ ι) (π : Fin m ≃ Fin m)
      (Δ : ∀ i : Fin m, Set (Λ (A i))),
      P A (Set.univ.pi Δ) = P (π.toEmbedding.trans A) (Set.univ.pi fun i ↦ Δ (π i)))
    (hmarg : ∀ {m n : ℕ} (A : Fin m ↪ ι) (f : Fin n ↪ Fin m), StrictMono f →
      ∀ (Δ : ∀ i : Fin m, Set (Λ (A i))),
        (∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) →
        P (f.trans A) (Set.univ.pi fun j ↦ Δ (f j)) = P A (Set.univ.pi Δ))
    {m n : ℕ} (A : Fin m ↪ ι) (f : Fin n ↪ Fin m) (Δ : ∀ i : Fin m, Set (Λ (A i)))
    (hU : ∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) :
    P (f.trans A) (Set.univ.pi fun j ↦ Δ (f j)) = P A (Set.univ.pi Δ) := by
  classical
  let s : Finset (Fin m) := Finset.univ.image f
  have hs : s.card = n :=
    (Finset.card_image_of_injective Finset.univ f.injective).trans (Finset.card_fin n)
  let g : Fin n ↪o Fin m := s.orderEmbOfFin hs
  have hmem : ∀ j : Fin n, ∃ k : Fin n, f k = g j := fun j ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem s hs j) |>.imp fun _ hk ↦ hk.2
  let σFun : Fin n → Fin n := fun j ↦ Classical.choose (hmem j)
  have hσFun : ∀ j : Fin n, f (σFun j) = g j := fun j ↦ Classical.choose_spec (hmem j)
  have hσ_inj : Function.Injective σFun := by
    intro j₁ j₂ h
    apply g.injective
    rw [← hσFun j₁, ← hσFun j₂, h]
  let σ : Fin n ≃ Fin n := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ : ∀ j : Fin n, f (σ j) = g j := fun j ↦ hσFun j
  have hrange : Set.range g.toEmbedding = Set.range f := by
    ext i
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨σ j, hσ j⟩
    · rintro ⟨k, rfl⟩
      have his : f k ∈ (s : Set (Fin m)) := Finset.mem_image_of_mem f (Finset.mem_univ k)
      rw [← Finset.range_orderEmbOfFin s hs] at his
      rcases his with ⟨j, hj⟩
      exact ⟨j, hj⟩
  have hUg : ∀ i : Fin m, i ∉ Set.range g.toEmbedding → Δ i = Set.univ := by
    intro i hi
    exact hU i (hrange ▸ hi)
  have hg_eq := hmarg A g.toEmbedding g.strictMono Δ hUg
  have hp_eq := hperm (f.trans A) σ (fun k ↦ Δ (f k))
  have hemb : σ.toEmbedding.trans (f.trans A) = g.toEmbedding.trans A := by
    ext j
    simp [hσ j]
  have hcongr := measure_univ_pi_congr_emb P hemb
    (fun j ↦ Δ (f (σ j))) (fun j ↦ Δ (g j)) (fun j ↦ set_heq_of_dep_eq (hσ j) (fun i ↦ Δ i))
  exact hp_eq.trans (hcongr.trans hg_eq)

lemma isProjectiveMeasureFamily_kolmogorovProjectiveFamily {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)] [∀ i, DiscreteMeasurableSpace (Λ i)] [∀ i, Finite (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    (hperm : ∀ {m : ℕ} (A : Fin m ↪ ι) (π : Fin m ≃ Fin m)
      (Δ : ∀ i : Fin m, Set (Λ (A i))),
      P A (Set.univ.pi Δ) = P (π.toEmbedding.trans A) (Set.univ.pi fun i ↦ Δ (π i)))
    (hmarg : ∀ {m n : ℕ} (A : Fin m ↪ ι) (f : Fin n ↪ Fin m), StrictMono f →
      ∀ (Δ : ∀ i : Fin m, Set (Λ (A i))),
        (∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) →
        P (f.trans A) (Set.univ.pi fun j ↦ Δ (f j)) = P A (Set.univ.pi Δ)) :
    IsProjectiveMeasureFamily (kolmogorovProjectiveFamily P) := by
  classical
  intro I J hJI
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hy_meas : MeasurableSet ({y} : Set (∀ j : J, Λ j.1)) := MeasurableSet.singleton y
  rw [kolmogorovProjectiveFamily_def, kolmogorovProjectiveFamily_def,
    Measure.map_apply (Finset.measurable_restrict₂ hJI) hy_meas,
    Measure.map_apply (finsetEquiv Λ J).measurable hy_meas,
    Measure.map_apply (finsetEquiv Λ I).measurable
      (Finset.measurable_restrict₂ hJI hy_meas)]
  have hpreJ : finsetEquiv Λ J ⁻¹' {y} =
      Set.univ.pi fun k : Fin J.card ↦ {(finsetEquiv Λ J).symm y k} := by
    ext z
    constructor
    · intro hz k _
      have hz' : finsetEquiv Λ J z = y := hz
      rw [← hz', (finsetEquiv Λ J).symm_apply_apply]
      rfl
    · intro hz
      apply (finsetEquiv Λ J).symm.injective
      ext k
      have hzk := hz k (Set.mem_univ k)
      rw [Set.mem_singleton_iff] at hzk
      rw [(finsetEquiv Λ J).symm_apply_apply, hzk]
  let Δ : ∀ k : Fin I.card, Set (Λ (finsetEmb I k)) := fun k ↦
    if h : (I.equivFin.symm k).1 ∈ J then {y ⟨(I.equivFin.symm k).1, h⟩} else Set.univ
  have hpreI : finsetEquiv Λ I ⁻¹' (Finset.restrict₂ hJI ⁻¹' {y}) = Set.univ.pi Δ := by
    ext z
    constructor
    · intro hz k _
      by_cases hk : (I.equivFin.symm k).1 ∈ J
      · simp only [Δ, hk, ↓reduceDIte]
        have hres : Finset.restrict₂ hJI (finsetEquiv Λ I z) = y := hz
        have hj := congrFun hres ⟨(I.equivFin.symm k).1, hk⟩
        have hsub : (⟨(I.equivFin.symm k).1, hJI hk⟩ : I) = I.equivFin.symm k :=
          Subtype.ext rfl
        rw [Finset.restrict₂_def] at hj
        change finsetEquiv Λ I z ⟨(I.equivFin.symm k).1, hJI hk⟩ =
          y ⟨(I.equivFin.symm k).1, hk⟩ at hj
        have heq_eval := heq_eval_of_eq hsub (finsetEquiv Λ I z)
        have happly : finsetEquiv Λ I z (I.equivFin.symm k) = z k :=
          finsetEquiv_apply_symm Λ I z k
        exact eq_of_heq (happly.symm ▸ (heq_eval.symm.trans (heq_of_eq hj)))
      · simp only [Δ, hk, ↓reduceDIte, Set.mem_univ]
    · intro hz
      ext j
      change finsetEquiv Λ I z ⟨j.1, hJI j.2⟩ = y j
      let k : Fin I.card := I.equivFin ⟨j.1, hJI j.2⟩
      have hk_symm : I.equivFin.symm k = ⟨j.1, hJI j.2⟩ := I.equivFin.symm_apply_apply _
      have hk_mem : (I.equivFin.symm k).1 ∈ J := by simp [hk_symm]
      have hzk := hz k (Set.mem_univ k)
      simp only [Δ, hk_mem, ↓reduceDIte] at hzk
      have happly : finsetEquiv Λ I z (I.equivFin.symm k) = z k :=
        finsetEquiv_apply_symm Λ I z k
      have heq_lhs : HEq (finsetEquiv Λ I z ⟨j.1, hJI j.2⟩) (z k) := by
        have := heq_eval_of_eq hk_symm.symm (finsetEquiv Λ I z)
        exact this.trans (heq_of_eq happly)
      have hj_eq : (⟨(I.equivFin.symm k).1, hk_mem⟩ : J) = j :=
        Subtype.ext (by simp [hk_symm])
      have heq_rhs : HEq (y ⟨(I.equivFin.symm k).1, hk_mem⟩) (y j) := by
        rw [hj_eq]
      exact eq_of_heq ((heq_lhs.trans (heq_of_eq hzk)).trans heq_rhs)
  let inc : Fin J.card ↪ Fin I.card :=
    { toFun := fun k ↦ I.equivFin ⟨(J.equivFin.symm k).1, hJI (J.equivFin.symm k).2⟩
      inj' := fun k₁ k₂ h ↦ by
        have hsub := I.equivFin.injective h
        have hval : (J.equivFin.symm k₁).1 = (J.equivFin.symm k₂).1 :=
          congrArg (fun x : I ↦ x.1) hsub
        exact J.equivFin.symm.injective (Subtype.ext hval) }
  have hU : ∀ k : Fin I.card, k ∉ Set.range inc → Δ k = Set.univ := by
    intro k hk
    by_cases hmem : (I.equivFin.symm k).1 ∈ J
    · exfalso
      apply hk
      refine ⟨J.equivFin ⟨(I.equivFin.symm k).1, hmem⟩, ?_⟩
      change I.equivFin ⟨(J.equivFin.symm (J.equivFin ⟨(I.equivFin.symm k).1, hmem⟩)).1,
        hJI (J.equivFin.symm (J.equivFin ⟨(I.equivFin.symm k).1, hmem⟩)).2⟩ = k
      apply I.equivFin.symm.injective
      rw [I.equivFin.symm_apply_apply]
      apply Subtype.ext
      simp [J.equivFin.symm_apply_apply]
    · simp only [Δ, hmem, ↓reduceDIte]
  have hmarg_eq := marg_emb_of_strictMono P hperm hmarg (finsetEmb I) inc Δ hU
  have hemb : inc.trans (finsetEmb I) = finsetEmb J := by
    ext k
    simp only [Function.Embedding.trans_apply, finsetEmb_apply, inc]
    exact congrArg (fun x : I ↦ x.1) (I.equivFin.symm_apply_apply _)
  have hΔ_heq : ∀ k : Fin J.card,
      HEq (Δ (inc k)) ({(finsetEquiv Λ J).symm y k} : Set (Λ (finsetEmb J k))) := by
    intro k
    have hk_symm : I.equivFin.symm (inc k) = ⟨(J.equivFin.symm k).1, hJI (J.equivFin.symm k).2⟩ :=
      I.equivFin.symm_apply_apply _
    have hk_mem : (I.equivFin.symm (inc k)).1 ∈ J := by simp [hk_symm]
    have hΔk : Δ (inc k) = {y ⟨(I.equivFin.symm (inc k)).1, hk_mem⟩} := by
      simp only [Δ, hk_mem, ↓reduceDIte]
    have hsub : (⟨(I.equivFin.symm (inc k)).1, hk_mem⟩ : J) = J.equivFin.symm k :=
      Subtype.ext (by simp [hk_symm])
    have hs1 : HEq (Δ (inc k)) ({y (J.equivFin.symm k)} : Set (Λ (J.equivFin.symm k).1)) := by
      rw [hΔk]
      exact singleton_heq_of_eq hsub y
    have hs2 : ({y (J.equivFin.symm k)} : Set (Λ (finsetEmb J k))) =
        {(finsetEquiv Λ J).symm y k} :=
      congrArg (fun a : Λ (finsetEmb J k) ↦ ({a} : Set (Λ (finsetEmb J k))))
        (finsetEquiv_symm_apply Λ J y k).symm
    exact hs1.trans (heq_of_eq hs2)
  have hcongr := measure_univ_pi_congr_emb P hemb (fun k ↦ Δ (inc k))
    (fun k ↦ {(finsetEquiv Λ J).symm y k}) hΔ_heq
  rw [hpreJ, hpreI, ← hmarg_eq, hcongr]

/-- Explicit Kolmogorov projective-limit probability measure on `∀ i, Λ i` for a consistent
family of finite-tuple probability measures indexed by embeddings `Fin m ↪ ι`. -/
noncomputable def kolmogorovExtension {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)] [∀ i, DiscreteMeasurableSpace (Λ i)] [∀ i, Finite (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    [∀ {m : ℕ} (A : Fin m ↪ ι), IsProbabilityMeasure (P A)]
    (hperm : ∀ {m : ℕ} (A : Fin m ↪ ι) (π : Fin m ≃ Fin m)
      (Δ : ∀ i : Fin m, Set (Λ (A i))),
      P A (Set.univ.pi Δ) = P (π.toEmbedding.trans A) (Set.univ.pi fun i ↦ Δ (π i)))
    (hmarg : ∀ {m n : ℕ} (A : Fin m ↪ ι) (f : Fin n ↪ Fin m), StrictMono f →
      ∀ (Δ : ∀ i : Fin m, Set (Λ (A i))),
        (∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) →
        P (f.trans A) (Set.univ.pi fun j ↦ Δ (f j)) = P A (Set.univ.pi Δ)) :
    Measure (∀ i, Λ i) :=
  projectiveLimitExtension (kolmogorovProjectiveFamily P)
    (isProjectiveMeasureFamily_kolmogorovProjectiveFamily P hperm hmarg)

instance instIsProbabilityMeasureKolmogorovExtension {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)] [∀ i, DiscreteMeasurableSpace (Λ i)] [∀ i, Finite (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    [∀ {m : ℕ} (A : Fin m ↪ ι), IsProbabilityMeasure (P A)]
    (hperm : ∀ {m : ℕ} (A : Fin m ↪ ι) (π : Fin m ≃ Fin m)
      (Δ : ∀ i : Fin m, Set (Λ (A i))),
      P A (Set.univ.pi Δ) = P (π.toEmbedding.trans A) (Set.univ.pi fun i ↦ Δ (π i)))
    (hmarg : ∀ {m n : ℕ} (A : Fin m ↪ ι) (f : Fin n ↪ Fin m), StrictMono f →
      ∀ (Δ : ∀ i : Fin m, Set (Λ (A i))),
        (∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) →
        P (f.trans A) (Set.univ.pi fun j ↦ Δ (f j)) = P A (Set.univ.pi Δ)) :
    IsProbabilityMeasure (kolmogorovExtension P hperm hmarg) :=
  instIsProbabilityMeasureProjectiveLimit _ _

private lemma map_equiv_singleton_of_hperm {ι : Type*} {Λ : ι → Type*} [∀ i, MeasurableSpace (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    (hperm : ∀ {m : ℕ} (A : Fin m ↪ ι) (π : Fin m ≃ Fin m)
      (Δ : ∀ i : Fin m, Set (Λ (A i))),
      P A (Set.univ.pi Δ) = P (π.toEmbedding.trans A) (Set.univ.pi fun i ↦ Δ (π i)))
    {m n : ℕ} (hmn : m = n) (A : Fin m ↪ ι) (B : Fin n ↪ ι) (π : Fin m ≃ Fin n)
    (hπ : ∀ i : Fin m, B (π i) = A i) (y : ∀ i : Fin m, Λ (A i)) :
    P B {z : ∀ k : Fin n, Λ (B k) | ∀ i : Fin m, HEq (z (π i)) (y i)} = P A {y} := by
  subst hmn
  have hemb : π.toEmbedding.trans B = A := Function.Embedding.ext hπ
  subst hemb
  let z₀ : ∀ k : Fin m, Λ (B k) := fun k ↦
    congrArg (fun k' ↦ Λ (B k')) (π.apply_symm_apply k) ▸ y (π.symm k)
  have hz₀_heq : ∀ k : Fin m, HEq (z₀ k) (y (π.symm k)) := fun k ↦
    cast_heq_of_eq (f := fun k' ↦ Λ (B k')) (π.apply_symm_apply k) (y (π.symm k))
  have hz₀_pi : ∀ i : Fin m, z₀ (π i) = y i := fun i ↦
    eq_of_heq ((hz₀_heq (π i)).trans (heq_eval_of_eq (π.symm_apply_apply i) y))
  have hsetB : {z : ∀ k : Fin m, Λ (B k) | ∀ i : Fin m, HEq (z (π i)) (y i)} =
      Set.univ.pi fun k ↦ {z₀ k} := by
    ext z
    constructor
    · intro hz k _
      have hi := hz (π.symm k)
      have hzk : HEq (z k) (y (π.symm k)) :=
        (heq_eval_of_eq (π.apply_symm_apply k).symm z).trans hi
      exact eq_of_heq (hzk.trans (hz₀_heq k).symm)
    · intro hz i
      have hzk := hz (π i) (Set.mem_univ _)
      simp only [Set.mem_singleton_iff] at hzk
      rw [hzk]
      exact heq_of_eq (hz₀_pi i)
  have hsetA : ({y} : Set (∀ i : Fin m, Λ ((π.toEmbedding.trans B) i))) =
      Set.univ.pi fun i ↦ {z₀ (π i)} := by
    ext w
    constructor
    · intro hw i _
      have hw' : w = y := hw
      change w i = z₀ (π i)
      rw [hw', hz₀_pi i]
    · intro hw
      ext i
      have hwi := hw i (Set.mem_univ i)
      change w i = z₀ (π i) at hwi
      rw [hwi, hz₀_pi i]
  rw [hsetB, hsetA]
  exact hperm B π (fun k ↦ {z₀ k})

lemma map_kolmogorovExtension {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)] [∀ i, DiscreteMeasurableSpace (Λ i)] [∀ i, Finite (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    [∀ {m : ℕ} (A : Fin m ↪ ι), IsProbabilityMeasure (P A)]
    (hperm : ∀ {m : ℕ} (A : Fin m ↪ ι) (π : Fin m ≃ Fin m)
      (Δ : ∀ i : Fin m, Set (Λ (A i))),
      P A (Set.univ.pi Δ) = P (π.toEmbedding.trans A) (Set.univ.pi fun i ↦ Δ (π i)))
    (hmarg : ∀ {m n : ℕ} (A : Fin m ↪ ι) (f : Fin n ↪ Fin m), StrictMono f →
      ∀ (Δ : ∀ i : Fin m, Set (Λ (A i))),
        (∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) →
        P (f.trans A) (Set.univ.pi fun j ↦ Δ (f j)) = P A (Set.univ.pi Δ))
    {m : ℕ} (A : Fin m ↪ ι) :
    (kolmogorovExtension P hperm hmarg).map (fun x : ∀ i, Λ i ↦ fun i : Fin m ↦ x (A i)) =
      P A := by
  classical
  refine Measure.ext_of_singleton fun y ↦ ?_
  let J : Finset ι := Finset.univ.image A
  let ASub : Fin m → J := fun i ↦ ⟨A i, Finset.mem_image_of_mem A (Finset.mem_univ i)⟩
  have hASub_inj : Function.Injective ASub := fun i₁ i₂ h ↦ A.injective (congrArg Subtype.val h)
  have hcard : m = J.card := ((Finset.card_image_of_injective Finset.univ A.injective).trans
    (Finset.card_fin m)).symm
  have hASub_bij : Function.Bijective ASub :=
    (Fintype.bijective_iff_injective_and_card ASub).mpr
      ⟨hASub_inj, by simp [Fintype.card_fin, Fintype.card_coe, hcard]⟩
  let e : Fin m ≃ J := Equiv.ofBijective ASub hASub_bij
  have he_val : ∀ i : Fin m, (e i).1 = A i := fun _ ↦ rfl
  let π : Fin m ≃ Fin J.card := e.trans J.equivFin
  have hπ_val : ∀ i : Fin m, finsetEmb J (π i) = A i := by
    intro i
    simp [π, finsetEmb_apply, J.equivFin.symm_apply_apply, he_val i]
  have hm_proj : Measurable (fun x : ∀ i, Λ i ↦ fun i : Fin m ↦ x (A i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (A i)
  let S : Set (∀ j : J, Λ j.1) := {w | ∀ i : Fin m, HEq (w (e i)) (y i)}
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete (s := S)
  have hpre : ((fun x : ∀ i, Λ i ↦ fun i : Fin m ↦ x (A i)) ⁻¹' {y}) = J.restrict ⁻¹' S := by
    ext x
    constructor
    · intro hx i
      have hxi : x (A i) = y i := congrFun hx i
      have h1 : HEq (J.restrict x (e i)) (x (A i)) := by
        change HEq (x (e i).1) (x (A i))
        exact heq_eval_of_eq (he_val i) x
      exact h1.trans (heq_of_eq hxi)
    · intro hx
      ext i
      have hxi := hx i
      have h1 : HEq (J.restrict x (e i)) (x (A i)) := by
        change HEq (x (e i).1) (x (A i))
        exact heq_eval_of_eq (he_val i) x
      exact eq_of_heq (h1.symm.trans hxi)
  rw [Measure.map_apply hm_proj (MeasurableSet.singleton y), hpre,
    ← Measure.map_apply (Finset.measurable_restrict J) hS_meas,
    kolmogorovExtension, map_restrict_projectiveLimit, kolmogorovProjectiveFamily_def,
    Measure.map_apply (finsetEquiv Λ J).measurable hS_meas]
  have hpre_eq : finsetEquiv Λ J ⁻¹' S =
      {z : ∀ k : Fin J.card, Λ (finsetEmb J k) | ∀ i : Fin m, HEq (z (π i)) (y i)} := by
    ext z
    constructor
    · intro hz i
      have h1 : J.equivFin.symm (π i) = e i := J.equivFin.symm_apply_apply (e i)
      have h2 := heq_eval_of_eq h1.symm (finsetEquiv Λ J z)
      have h3 : finsetEquiv Λ J z (J.equivFin.symm (π i)) = z (π i) :=
        finsetEquiv_apply_symm Λ J z (π i)
      exact (heq_of_eq h3.symm).trans (h2.symm.trans (hz i))
    · intro hz i
      have h1 : J.equivFin.symm (π i) = e i := J.equivFin.symm_apply_apply (e i)
      have h2 := heq_eval_of_eq h1 (finsetEquiv Λ J z)
      have h3 : finsetEquiv Λ J z (J.equivFin.symm (π i)) = z (π i) :=
        finsetEquiv_apply_symm Λ J z (π i)
      exact h2.symm.trans ((heq_of_eq h3).trans (hz i))
  rw [hpre_eq]
  exact map_equiv_singleton_of_hperm P hperm hcard A (finsetEmb J) π hπ_val y

lemma kolmogorovExtension_cylinder {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)] [∀ i, DiscreteMeasurableSpace (Λ i)] [∀ i, Finite (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    [∀ {m : ℕ} (A : Fin m ↪ ι), IsProbabilityMeasure (P A)]
    (hperm : ∀ {m : ℕ} (A : Fin m ↪ ι) (π : Fin m ≃ Fin m)
      (Δ : ∀ i : Fin m, Set (Λ (A i))),
      P A (Set.univ.pi Δ) = P (π.toEmbedding.trans A) (Set.univ.pi fun i ↦ Δ (π i)))
    (hmarg : ∀ {m n : ℕ} (A : Fin m ↪ ι) (f : Fin n ↪ Fin m), StrictMono f →
      ∀ (Δ : ∀ i : Fin m, Set (Λ (A i))),
        (∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) →
        P (f.trans A) (Set.univ.pi fun j ↦ Δ (f j)) = P A (Set.univ.pi Δ))
    {m : ℕ} (A : Fin m ↪ ι) (Δ : ∀ i : Fin m, Set (Λ (A i))) :
    kolmogorovExtension P hperm hmarg {x | ∀ i : Fin m, x (A i) ∈ Δ i} =
      P A (Set.univ.pi Δ) := by
  have hm_proj : Measurable (fun x : ∀ i, Λ i ↦ fun i : Fin m ↦ x (A i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (A i)
  have hpi_meas : MeasurableSet (Set.univ.pi Δ) :=
    MeasurableSet.univ_pi fun i ↦ MeasurableSet.of_discrete (s := Δ i)
  have hpre : (fun x : ∀ i, Λ i ↦ fun i : Fin m ↦ x (A i)) ⁻¹' (Set.univ.pi Δ) =
      {x | ∀ i : Fin m, x (A i) ∈ Δ i} := by
    ext x
    simp
  rw [← hpre, ← Measure.map_apply hm_proj hpi_meas, map_kolmogorovExtension]

lemma kolmogorovExtension_eq_of_cylinder {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)] [∀ i, DiscreteMeasurableSpace (Λ i)] [∀ i, Finite (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    [∀ {m : ℕ} (A : Fin m ↪ ι), IsProbabilityMeasure (P A)]
    (hperm : ∀ {m : ℕ} (A : Fin m ↪ ι) (π : Fin m ≃ Fin m)
      (Δ : ∀ i : Fin m, Set (Λ (A i))),
      P A (Set.univ.pi Δ) = P (π.toEmbedding.trans A) (Set.univ.pi fun i ↦ Δ (π i)))
    (hmarg : ∀ {m n : ℕ} (A : Fin m ↪ ι) (f : Fin n ↪ Fin m), StrictMono f →
      ∀ (Δ : ∀ i : Fin m, Set (Λ (A i))),
        (∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) →
        P (f.trans A) (Set.univ.pi fun j ↦ Δ (f j)) = P A (Set.univ.pi Δ))
    {μ : Measure (∀ i, Λ i)}
    (hμ : ∀ {m : ℕ} (A : Fin m ↪ ι) (Δ : ∀ i : Fin m, Set (Λ (A i))),
      μ {x | ∀ i : Fin m, x (A i) ∈ Δ i} = P A (Set.univ.pi Δ)) :
    μ = kolmogorovExtension P hperm hmarg := by
  classical
  refine projectiveLimit_eq_of_isProjectiveLimit
    (isProjectiveMeasureFamily_kolmogorovProjectiveFamily P hperm hmarg) fun I ↦ ?_
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hy_meas : MeasurableSet ({y} : Set (∀ j : I, Λ j.1)) := MeasurableSet.singleton y
  rw [Measure.map_apply (Finset.measurable_restrict I) hy_meas,
    kolmogorovProjectiveFamily_def, Measure.map_apply (finsetEquiv Λ I).measurable hy_meas]
  let sg : ∀ k : Fin I.card, Set (Λ (finsetEmb I k)) := fun k ↦
    ({(finsetEquiv Λ I).symm y k} : Set (Λ (finsetEmb I k)))
  have hpre : I.restrict ⁻¹' {y} = {x : ∀ i, Λ i | ∀ k : Fin I.card, x (finsetEmb I k) ∈ sg k} := by
    ext x
    constructor
    · intro hx k
      have hx' : I.restrict x = y := hx
      change x (finsetEmb I k) = (finsetEquiv Λ I).symm y k
      rw [finsetEquiv_symm_apply, ← hx']
      rfl
    · intro hx
      ext j
      have hxj : x (finsetEmb I (I.equivFin j)) = (finsetEquiv Λ I).symm y (I.equivFin j) :=
        hx (I.equivFin j)
      have h1 : HEq (x (finsetEmb I (I.equivFin j))) (x j.1) :=
        heq_eval_of_eq (congrArg Subtype.val (I.equivFin.symm_apply_apply j)) x
      have h2 : HEq ((finsetEquiv Λ I).symm y (I.equivFin j)) (y j) := by
        rw [finsetEquiv_symm_apply]
        exact heq_eval_of_eq (I.equivFin.symm_apply_apply j) y
      exact eq_of_heq ((h1.symm.trans (heq_of_eq hxj)).trans h2)
  have hpre_eq : finsetEquiv Λ I ⁻¹' {y} = Set.univ.pi sg := by
    ext z
    constructor
    · intro hz k _
      have hz' : finsetEquiv Λ I z = y := hz
      change z k = (finsetEquiv Λ I).symm y k
      rw [← hz', (finsetEquiv Λ I).symm_apply_apply]
    · intro hz
      apply (finsetEquiv Λ I).symm.injective
      ext k
      have hzk : z k = (finsetEquiv Λ I).symm y k := hz k (Set.mem_univ k)
      rw [(finsetEquiv Λ I).symm_apply_apply, hzk]
  rw [hpre, hpre_eq]
  exact hμ (finsetEmb I) sg

/-- Kolmogorov extension theorem for finite probability spaces over an arbitrary index type `ι`,
indexing finite cylinder distributions by distinct-coordinate embeddings `Fin m ↪ ι`. -/
theorem kolmogorov_finite_extension {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)] [∀ i, DiscreteMeasurableSpace (Λ i)] [∀ i, Finite (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    [∀ {m : ℕ} (A : Fin m ↪ ι), IsProbabilityMeasure (P A)]
    (hperm : ∀ {m : ℕ} (A : Fin m ↪ ι) (π : Fin m ≃ Fin m)
      (Δ : ∀ i : Fin m, Set (Λ (A i))),
      P A (Set.univ.pi Δ) = P (π.toEmbedding.trans A) (Set.univ.pi fun i ↦ Δ (π i)))
    (hmarg : ∀ {m n : ℕ} (A : Fin m ↪ ι) (f : Fin n ↪ Fin m), StrictMono f →
      ∀ (Δ : ∀ i : Fin m, Set (Λ (A i))),
        (∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) →
        P (f.trans A) (Set.univ.pi fun j ↦ Δ (f j)) = P A (Set.univ.pi Δ)) :
    ∃ μ : Measure (∀ i, Λ i), IsProbabilityMeasure μ ∧
      ∀ {m : ℕ} (A : Fin m ↪ ι) (Δ : ∀ i : Fin m, Set (Λ (A i))),
        μ {x | ∀ i : Fin m, x (A i) ∈ Δ i} = P A (Set.univ.pi Δ) :=
  ⟨kolmogorovExtension P hperm hmarg, inferInstance,
    fun A Δ ↦ kolmogorovExtension_cylinder P hperm hmarg A Δ⟩

/-- Existence and uniqueness (`∃!`) of the finite-space Kolmogorov extension measure. -/
theorem existsUnique_kolmogorov_finite_extension {ι : Type*} {Λ : ι → Type*}
    [∀ i, MeasurableSpace (Λ i)] [∀ i, DiscreteMeasurableSpace (Λ i)] [∀ i, Finite (Λ i)]
    (P : ∀ {m : ℕ} (A : Fin m ↪ ι), Measure (∀ j : Fin m, Λ (A j)))
    [∀ {m : ℕ} (A : Fin m ↪ ι), IsProbabilityMeasure (P A)]
    (hperm : ∀ {m : ℕ} (A : Fin m ↪ ι) (π : Fin m ≃ Fin m)
      (Δ : ∀ i : Fin m, Set (Λ (A i))),
      P A (Set.univ.pi Δ) = P (π.toEmbedding.trans A) (Set.univ.pi fun i ↦ Δ (π i)))
    (hmarg : ∀ {m n : ℕ} (A : Fin m ↪ ι) (f : Fin n ↪ Fin m), StrictMono f →
      ∀ (Δ : ∀ i : Fin m, Set (Λ (A i))),
        (∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) →
        P (f.trans A) (Set.univ.pi fun j ↦ Δ (f j)) = P A (Set.univ.pi Δ)) :
    ∃! μ : Measure (∀ i, Λ i), IsProbabilityMeasure μ ∧
      ∀ {m : ℕ} (A : Fin m ↪ ι) (Δ : ∀ i : Fin m, Set (Λ (A i))),
        μ {x | ∀ i : Fin m, x (A i) ∈ Δ i} = P A (Set.univ.pi Δ) :=
  ⟨kolmogorovExtension P hperm hmarg,
    ⟨inferInstance, fun A Δ ↦ kolmogorovExtension_cylinder P hperm hmarg A Δ⟩,
    fun _ ⟨_, hμ⟩ ↦ kolmogorovExtension_eq_of_cylinder P hperm hmarg hμ⟩

/-- Uniform Bernoulli(1/2) probability measure on `Bool`, used in the counterexample to the
unrestricted sequence formulation of finite Kolmogorov extension. -/
noncomputable def unifBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureUnifBool : IsProbabilityMeasure unifBoolMeasure := by
  refine ⟨?_⟩
  simp only [unifBoolMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- I.i.d. uniform product family on `Fin m → Bool` for arbitrary sequences `Fin m → Unit`. -/
noncomputable def iidBoolFamily {m : ℕ} (_A : Fin m → Unit) : Measure (Fin m → Bool) :=
  Measure.pi (fun _ ↦ unifBoolMeasure)

instance instIsProbabilityMeasureIidBoolFamily {m : ℕ} (A : Fin m → Unit) :
    IsProbabilityMeasure (iidBoolFamily A) := by
  dsimp [iidBoolFamily]
  infer_instance

/-- Counterexample to finite Kolmogorov extension without distinctness: on the nonempty index set
`Unit` with finite space `Bool`, the family `iidBoolFamily` satisfies probability normalization,
permutation invariance, and subsequence marginalization for all finite sequences `Fin m → Unit`, yet
no measure on `Unit → Bool` matches it on repeated coordinates `((), ())` at `{true} × {false}`. -/
theorem kolmogorov_without_distinctness_counterexample :
    (∀ {m : ℕ} (A : Fin m → Unit), IsProbabilityMeasure (iidBoolFamily A)) ∧
    (∀ {m : ℕ} (A : Fin m → Unit) (π : Fin m ≃ Fin m) (Δ : Fin m → Set Bool),
      iidBoolFamily A (Set.univ.pi Δ) =
        iidBoolFamily (A ∘ π) (Set.univ.pi fun i ↦ Δ (π i))) ∧
    (∀ {m n : ℕ} (A : Fin m → Unit) (f : Fin n ↪ Fin m) (Δ : Fin m → Set Bool),
      (∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) →
      iidBoolFamily (A ∘ f) (Set.univ.pi fun j ↦ Δ (f j)) = iidBoolFamily A (Set.univ.pi Δ)) ∧
    ¬ ∃ μ : Measure (Unit → Bool), IsProbabilityMeasure μ ∧
      ∀ {m : ℕ} (A : Fin m → Unit) (Δ : Fin m → Set Bool),
        μ {x | ∀ i : Fin m, x (A i) ∈ Δ i} = iidBoolFamily A (Set.univ.pi Δ) := by
  refine ⟨fun _ ↦ inferInstance, ?_, ?_, ?_⟩
  · intro m A π Δ
    simp only [iidBoolFamily, Measure.pi_pi]
    exact (Equiv.prod_comp π (fun i ↦ unifBoolMeasure (Δ i))).symm
  · intro m n A f Δ hU
    simp only [iidBoolFamily, Measure.pi_pi]
    calc
      ∏ j : Fin n, unifBoolMeasure (Δ (f j))
          = ∏ i ∈ Finset.univ.image f, unifBoolMeasure (Δ i) := by
            symm
            exact Finset.prod_image fun x _ y _ h ↦ f.injective h
      _ = ∏ i : Fin m, unifBoolMeasure (Δ i) := by
            refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
            have hnot : i ∉ Set.range f := by
              rintro ⟨j, rfl⟩
              exact hi (Finset.mem_image_of_mem f (Finset.mem_univ j))
            rw [hU i hnot, measure_univ]
  · rintro ⟨μ, _, hμ⟩
    let A : Fin 2 → Unit := fun _ ↦ ()
    let Δ : Fin 2 → Set Bool := fun i ↦ if i = 0 then {true} else {false}
    have hcyl := hμ A Δ
    have hempty : {x : Unit → Bool | ∀ i : Fin 2, x (A i) ∈ Δ i} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have h0 : x () = true := by simpa [A, Δ] using hx 0
      have h1 : x () = false := by simpa [A, Δ] using hx 1
      rw [h0] at h1
      exact Bool.noConfusion h1
    rw [hempty, measure_empty, iidBoolFamily, Measure.pi_pi, Fin.prod_univ_two] at hcyl
    have h0 : Δ 0 = {true} := rfl
    have h1 : Δ 1 = {false} := rfl
    have ht : unifBoolMeasure ({true} : Set Bool) = 1 / 2 := by
      simp [unifBoolMeasure]
    have hf : unifBoolMeasure ({false} : Set Bool) = 1 / 2 := by
      simp [unifBoolMeasure]
    rw [h0, h1, ht, hf] at hcyl
    norm_num at hcyl

end KolmogorovFiniteExtension

section ImpossibilityTheorem

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Forward implication of the impossibility theorem: if a set of observables $\mathcal{O}_S$
admits a state-updating ontological model on any measurable ontic space $\boldsymbol{\Lambda}$,
then the observables in $\mathcal{O}_S$ are pairwise compatible. -/
theorem PairwiseCompatibleSet.of_stateUpdatingModel {O_S : Set (Observable H)}
    {Λ : Type*} [MeasurableSpace Λ] (M : StateUpdatingOntologicalModel O_S Λ) :
    PairwiseCompatibleSet O_S := by
  rw [pairwiseCompatibleSet_iff]
  intro A hA B hB
  rw [compatibility_iff_seqProb]
  intro ρ Δ Γ'
  rw [M.seqProb_eq_integral_mul ρ ⟨A, hA⟩ ⟨B, hB⟩ Δ Γ',
    M.seqProb_eq_integral_mul ρ ⟨B, hB⟩ ⟨A, hA⟩ Γ' Δ]
  simp_rw [mul_comm]

lemma seqProbFinMeasure_perm {O_S : Set (Observable H)}
    (hcompat : PairwiseCompatibleSet O_S) (ρ : QuantumState H) {m : ℕ} (A : Fin m ↪ O_S)
    (π : Fin m ≃ Fin m) (Δ : ∀ i : Fin m, Set (Spectrum (A i).1)) :
    seqProbFinMeasure ρ (fun i ↦ (A i).1) (Set.univ.pi Δ) =
      seqProbFinMeasure ρ (fun i ↦ ((π.toEmbedding.trans A) i).1)
        (Set.univ.pi fun i ↦ Δ (π i)) := by
  have hA : Pairwise (fun i j ↦ Compatible (A i).1 (A j).1) :=
    fun i j _ ↦ (pairwiseCompatibleSet_iff O_S).mp hcompat (A i).1 (A i).2 (A j).1 (A j).2
  change _ = seqProbFinMeasure ρ (fun i ↦ (A (π i)).1) (Set.univ.pi fun i ↦ Δ (π i))
  rw [seqProbFinMeasure_apply_pi, seqProbFinMeasure_apply_pi]
  exact congrArg ENNReal.ofReal
    (seqProbFin_comp_equiv_of_pairwise_commute ρ (fun i ↦ (A i).1) hA Δ π).symm

lemma seqProbFinMeasure_marg {O_S : Set (Observable H)}
    (hcompat : PairwiseCompatibleSet O_S) (ρ : QuantumState H) {m n : ℕ} (A : Fin m ↪ O_S)
    (f : Fin n ↪ Fin m) (Δ : ∀ i : Fin m, Set (Spectrum (A i).1))
    (hU : ∀ i : Fin m, i ∉ Set.range f → Δ i = Set.univ) :
    seqProbFinMeasure ρ (fun j ↦ ((f.trans A) j).1) (Set.univ.pi fun j ↦ Δ (f j)) =
      seqProbFinMeasure ρ (fun i ↦ (A i).1) (Set.univ.pi Δ) := by
  have hA : Pairwise (fun i j ↦ Compatible (A i).1 (A j).1) :=
    fun i j _ ↦ (pairwiseCompatibleSet_iff O_S).mp hcompat (A i).1 (A i).2 (A j).1 (A j).2
  change seqProbFinMeasure ρ (fun j ↦ (A (f j)).1) (Set.univ.pi fun j ↦ Δ (f j)) = _
  rw [seqProbFinMeasure_apply_pi, seqProbFinMeasure_apply_pi]
  exact congrArg ENNReal.ofReal
    (seqProbFin_comp_embedding_of_pairwise_commute ρ (fun i ↦ (A i).1) hA Δ f hU)

/-- Canonical Kolmogorov probability measure on the product spectrum
$\prod_{\hat{A} \in \mathcal{O}_S} \sigma(\hat{A})$ for a pairwise compatible set of
observables $\mathcal{O}_S$. -/
noncomputable def canonicalStateMeasure {O_S : Set (Observable H)}
    (hcompat : PairwiseCompatibleSet O_S) (ρ : QuantumState H) :
    ProbabilityMeasure (∀ A : O_S, Spectrum A.1) :=
  ⟨kolmogorovExtension (fun {m} (A : Fin m ↪ O_S) ↦ seqProbFinMeasure ρ (fun i ↦ (A i).1))
    (fun A π Δ ↦ seqProbFinMeasure_perm hcompat ρ A π Δ)
    (fun A f _ Δ hU ↦ seqProbFinMeasure_marg hcompat ρ A f Δ hU),
   inferInstance⟩

private lemma canonicalStateMeasure_coe_eq {O_S : Set (Observable H)}
    (hcompat : PairwiseCompatibleSet O_S) (ρ : QuantumState H) :
    (canonicalStateMeasure hcompat ρ : Measure (∀ X : O_S, Spectrum X.1)) =
      kolmogorovExtension (fun {m} (A : Fin m ↪ O_S) ↦ seqProbFinMeasure ρ (fun i ↦ (A i).1))
        (fun A π Δ ↦ seqProbFinMeasure_perm hcompat ρ A π Δ)
        (fun A f _ Δ hU ↦ seqProbFinMeasure_marg hcompat ρ A f Δ hU) :=
  rfl

lemma canonicalStateMeasure_cylinder {O_S : Set (Observable H)}
    (hcompat : PairwiseCompatibleSet O_S) (ρ : QuantumState H) {m : ℕ} (A : Fin m ↪ O_S)
    (Δ : ∀ i : Fin m, Set (Spectrum (A i).1)) :
    (canonicalStateMeasure hcompat ρ : Measure (∀ X : O_S, Spectrum X.1))
      {x | ∀ i : Fin m, x (A i) ∈ Δ i} =
      ENNReal.ofReal (seqProbFin ρ (fun i ↦ (A i).1) Δ) := by
  rw [canonicalStateMeasure_coe_eq, kolmogorovExtension_cylinder, seqProbFinMeasure_apply_pi]

private lemma canonicalStateMeasure_eq_of_cylinder {O_S : Set (Observable H)}
    (hcompat : PairwiseCompatibleSet O_S) (ρ : QuantumState H)
    {μ : Measure (∀ X : O_S, Spectrum X.1)}
    (hμ : ∀ {m : ℕ} (A : Fin m ↪ O_S) (Δ : ∀ i : Fin m, Set (Spectrum (A i).1)),
      μ {x | ∀ i : Fin m, x (A i) ∈ Δ i} =
        ENNReal.ofReal (seqProbFin ρ (fun i ↦ (A i).1) Δ)) :
    μ = (canonicalStateMeasure hcompat ρ : Measure (∀ X : O_S, Spectrum X.1)) := by
  rw [canonicalStateMeasure_coe_eq]
  refine kolmogorovExtension_eq_of_cylinder _ _ _ fun {m} A Δ ↦ ?_
  rw [seqProbFinMeasure_apply_pi]
  exact hμ A Δ

omit [FiniteDimensional ℂ H] in
private lemma spectrum_val_eval_eq_of_eq {O_S : Set (Observable H)}
    {A B : O_S} (h : B = A) (x : ∀ X : O_S, Spectrum X.1) :
    (x B).val = (x A).val := by
  subst h
  rfl

private lemma canonicalStateMeasure_inter_of_mem_range {O_S : Set (Observable H)}
    (hcompat : PairwiseCompatibleSet O_S) (ρ : QuantumState H) (A : O_S)
    (Δ : Set (Spectrum A.1)) (hpos : 0 < prob ρ A.1 Δ) {m : ℕ} (B : Fin m ↪ O_S)
    (Γ : ∀ i : Fin m, Set (Spectrum (B i).1)) (hmem : A ∈ Set.range B) :
    (canonicalStateMeasure hcompat ρ : Measure (∀ X : O_S, Spectrum X.1))
        ((fun x ↦ x A) ⁻¹' Δ ∩ {x | ∀ i : Fin m, x (B i) ∈ Γ i}) =
      ENNReal.ofReal (prob ρ A.1 Δ *
        seqProbFin (ludersUpdate ρ A.1 Δ hpos) (fun i ↦ (B i).1) Γ) := by
  rcases hmem with ⟨k, hk⟩
  cases m with
  | zero => exact Fin.elim0 k
  | succ m' =>
    have hB_compat : Pairwise (fun i j ↦ Compatible (B i).1 (B j).1) :=
      fun i j _ ↦ (pairwiseCompatibleSet_iff O_S).mp hcompat (B i).1 (B i).2 (B j).1 (B j).2
    have hAB_compat : ∀ i : Fin (m' + 1), Compatible A.1 (B i).1 :=
      fun i ↦ (pairwiseCompatibleSet_iff O_S).mp hcompat A.1 A.2 (B i).1 (B i).2
    let ΔB : Set (Spectrum (B k).1) := {α | ∃ β ∈ Δ, α.val = β.val}
    let Γ' : ∀ i : Fin (m' + 1), Set (Spectrum (B i).1) := fun i ↦
      if h : i = k then (h ▸ ΔB) ∩ Γ i else Γ i
    have hinter : (fun x : ∀ X : O_S, Spectrum X.1 ↦ x A) ⁻¹' Δ ∩
        {x | ∀ i : Fin (m' + 1), x (B i) ∈ Γ i} =
        {x | ∀ i : Fin (m' + 1), x (B i) ∈ Γ' i} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxA, hxB⟩ i
        by_cases hi : i = k
        · subst hi
          simp only [Γ', ↓reduceDIte, Set.mem_inter_iff]
          refine ⟨?_, hxB i⟩
          have hval : (x (B i)).val = (x A).val := spectrum_val_eval_eq_of_eq hk x
          exact ⟨x A, hxA, hval⟩
        · simp [Γ', hi, hxB i]
      · intro hx
        refine ⟨?_, fun i ↦ ?_⟩
        · have hxk := hx k
          simp only [Γ', ↓reduceDIte, Set.mem_inter_iff] at hxk
          rcases hxk.1 with ⟨β, hβΔ, hval⟩
          have hxBk : (x (B k)).val = (x A).val := spectrum_val_eval_eq_of_eq hk x
          have hxeq : x A = β := Spectrum.ext (hxBk.symm.trans hval)
          rwa [hxeq]
        · have hxi := hx i
          by_cases hi : i = k
          · subst hi
            simp only [Γ', ↓reduceDIte, Set.mem_inter_iff] at hxi
            exact hxi.2
          · simp only [Γ', hi, ↓reduceDIte] at hxi
            exact hxi
    rw [hinter, canonicalStateMeasure_cylinder]
    congr 1
    rw [seqProbFin_eq_expectation_prod_of_pairwise_commute
        (ludersUpdate ρ A.1 Δ hpos) (fun i ↦ (B i).1) hB_compat Γ,
      seqProbFin_eq_expectation_prod_of_pairwise_commute ρ (fun i ↦ (B i).1) hB_compat Γ',
      ← Complex.ofReal_inj, Complex.ofReal_mul, coe_expectation, coe_expectation,
      expectationC_def, expectationC_def]
    dsimp only
    have hlud : (prob ρ A.1 Δ : ℂ) • (ludersUpdate ρ A.1 Δ hpos).1 = ludersOp A.1 Δ ρ.1 := by
      rw [coe_ludersUpdate, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
    have hcomm : ∀ α : Spectrum A.1,
        Commute (spectralProjVal A.1 α) (seqProjProd (fun i ↦ (B i).1) Γ) := by
      intro α
      refine (commute_seqProjProd (fun i ↦ (B i).1) Γ fun i ↦ ?_).symm
      rw [← spectralProj_singleton]
      exact (commute_spectralProj_of_commute (hAB_compat i) {α} (Γ i)).symm
    have hΔB_proj : spectralProj A.1 Δ = spectralProj (B k).1 ΔB := by
      have hhk : A.1 = (B k).1 := congrArg Subtype.val hk.symm
      have hspec : ∀ (X Y : Observable H) (hXY : X = Y) (S : Set (Spectrum X)),
          spectralProj X S = spectralProj Y {α | ∃ β ∈ S, α.val = β.val} := by
        intro X Y hXY S
        subst hXY
        congr 1
        ext α
        exact ⟨fun hα ↦ ⟨α, hα, rfl⟩, fun ⟨β, hβ, hval⟩ ↦ by rwa [Spectrum.ext hval]⟩
      exact hspec A.1 (B k).1 hhk Δ
    have hΓ'k : Γ' k = ΔB ∩ Γ k := by simp [Γ']
    have htail :
        seqProjProd (fun i : Fin m' ↦ (B (k.succAbove i)).1) (fun i ↦ Γ (k.succAbove i)) =
          seqProjProd (fun i : Fin m' ↦ (B (k.succAbove i)).1)
            (fun i ↦ Γ' (k.succAbove i)) := by
      congr 1
      funext i
      have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
      simp [Γ', hne]
    have hprod_eq : spectralProj A.1 Δ * seqProjProd (fun i ↦ (B i).1) Γ =
        seqProjProd (fun i ↦ (B i).1) Γ' := by
      rw [seqProjProd_eq_mul_succAbove (fun i ↦ (B i).1) hB_compat Γ k,
        seqProjProd_eq_mul_succAbove (fun i ↦ (B i).1) hB_compat Γ' k,
        ← mul_assoc, hΔB_proj, ← spectralProj_inter, ← hΓ'k, htail]
    symm
    calc
      (prob ρ A.1 Δ : ℂ) *
          LinearMap.trace ℂ H
            (((ludersUpdate ρ A.1 Δ hpos).1 : H →ₗ[ℂ] H) *
              ((seqProjProd (fun i ↦ (B i).1) Γ : H →L[ℂ] H) : H →ₗ[ℂ] H))
          = LinearMap.trace ℂ H
              ((((prob ρ A.1 Δ : ℂ) • (ludersUpdate ρ A.1 Δ hpos).1 : H →L[ℂ] H) : H →ₗ[ℂ] H) *
                ((seqProjProd (fun i ↦ (B i).1) Γ : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
            rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc,
              ← ContinuousLinearMap.toLinearMap_smul]
      _ = LinearMap.trace ℂ H
            ((ludersOp A.1 Δ ρ.1 : H →ₗ[ℂ] H) *
              ((seqProjProd (fun i ↦ (B i).1) Γ : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
            rw [hlud]
      _ = LinearMap.trace ℂ H
            ((ρ.1 : H →ₗ[ℂ] H) *
              ((spectralProj A.1 Δ * seqProjProd (fun i ↦ (B i).1) Γ : H →L[ℂ] H) :
                H →ₗ[ℂ] H)) := trace_ludersOp_mul_of_commute ρ.1 _ A.1 Δ hcomm
      _ = LinearMap.trace ℂ H
            ((ρ.1 : H →ₗ[ℂ] H) *
              ((seqProjProd (fun i ↦ (B i).1) Γ' : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
            rw [hprod_eq]

private lemma canonicalStateMeasure_inter_of_not_mem_range {O_S : Set (Observable H)}
    (hcompat : PairwiseCompatibleSet O_S) (ρ : QuantumState H) (A : O_S)
    (Δ : Set (Spectrum A.1)) (hpos : 0 < prob ρ A.1 Δ) {m : ℕ} (B : Fin m ↪ O_S)
    (Γ : ∀ i : Fin m, Set (Spectrum (B i).1)) (hmem : A ∉ Set.range B) :
    (canonicalStateMeasure hcompat ρ : Measure (∀ X : O_S, Spectrum X.1))
        ((fun x ↦ x A) ⁻¹' Δ ∩ {x | ∀ i : Fin m, x (B i) ∈ Γ i}) =
      ENNReal.ofReal (prob ρ A.1 Δ *
        seqProbFin (ludersUpdate ρ A.1 Δ hpos) (fun i ↦ (B i).1) Γ) := by
  let consEmb : Fin (m + 1) ↪ O_S :=
    { toFun := Fin.cases A B
      inj' := fun i₁ i₂ ↦ by
        revert i₂
        refine Fin.cases ?_ ?_ i₁
        · refine Fin.cases (fun _ ↦ rfl) (fun j₂ h ↦ False.elim (hmem ⟨j₂, h.symm⟩))
        · intro j₁
          refine Fin.cases (fun h ↦ False.elim (hmem ⟨j₁, h⟩))
            (fun j₂ h ↦ congrArg Fin.succ (B.injective h)) }
  let Γ' : ∀ i : Fin (m + 1), Set (Spectrum (consEmb i).1) :=
    Fin.cases (motive := fun i ↦ Set (Spectrum (consEmb i).1)) Δ Γ
  have hinter : (fun x : ∀ X : O_S, Spectrum X.1 ↦ x A) ⁻¹' Δ ∩
      {x | ∀ i : Fin m, x (B i) ∈ Γ i} =
      {x | ∀ i : Fin (m + 1), x (consEmb i) ∈ Γ' i} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_succ]
    rfl
  rw [hinter, canonicalStateMeasure_cylinder,
    seqProbFin_succ_of_pos ρ (fun i ↦ (consEmb i).1) Γ' hpos]
  rfl

private lemma canonicalStateMeasure_ludersUpdate_eq_cond {O_S : Set (Observable H)}
    (hcompat : PairwiseCompatibleSet O_S) (ρ : QuantumState H) (A : O_S)
    (Δ : Set (Spectrum A.1)) (hpos : 0 < prob ρ A.1 Δ) :
    (canonicalStateMeasure hcompat (ludersUpdate ρ A.1 Δ hpos) :
        Measure (∀ X : O_S, Spectrum X.1)) =
      (canonicalStateMeasure hcompat ρ :
        Measure (∀ X : O_S, Spectrum X.1))[|(fun x : ∀ X : O_S, Spectrum X.1 ↦ x A) ⁻¹' Δ] := by
  let preA : Set (∀ X : O_S, Spectrum X.1) := (fun x ↦ x A) ⁻¹' Δ
  have hpreA_meas : MeasurableSet preA :=
    (measurable_pi_apply A) (MeasurableSet.of_discrete (s := Δ))
  let embA : Fin 1 ↪ O_S := ⟨fun _ ↦ A, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let famA : ∀ i : Fin 1, Set (Spectrum (embA i).1) := fun _ ↦ Δ
  have hpreA_eq : preA = {x : ∀ X : O_S, Spectrum X.1 | ∀ i : Fin 1, x (embA i) ∈ famA i} := by
    ext x
    constructor
    · intro hx _
      exact hx
    · intro hx
      exact hx 0
  have hμ_preA : (canonicalStateMeasure hcompat ρ : Measure (∀ X : O_S, Spectrum X.1)) preA =
      ENNReal.ofReal (prob ρ A.1 Δ) := by
    rw [hpreA_eq, canonicalStateMeasure_cylinder hcompat ρ embA famA, seqProbFin_one]
    rfl
  symm
  refine canonicalStateMeasure_eq_of_cylinder hcompat (ludersUpdate ρ A.1 Δ hpos) fun {m} B Γ ↦ ?_
  rw [cond_apply hpreA_meas, hμ_preA]
  have htarget :
      (canonicalStateMeasure hcompat ρ : Measure (∀ X : O_S, Spectrum X.1))
          (preA ∩ {x | ∀ i : Fin m, x (B i) ∈ Γ i}) =
        ENNReal.ofReal (prob ρ A.1 Δ *
          seqProbFin (ludersUpdate ρ A.1 Δ hpos) (fun i ↦ (B i).1) Γ) := by
    by_cases hmem : A ∈ Set.range B
    · exact canonicalStateMeasure_inter_of_mem_range hcompat ρ A Δ hpos B Γ hmem
    · exact canonicalStateMeasure_inter_of_not_mem_range hcompat ρ A Δ hpos B Γ hmem
  rw [htarget, ENNReal.ofReal_mul hpos.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Canonical construction of a deterministic state-updating ontological model on the product
spectrum $\Lambda = \prod_{\hat{A} \in \mathcal{O}_S} \sigma(\hat{A})$ for any pairwise
compatible set of observables $\mathcal{O}_S$. -/
noncomputable def DeterministicOntologicalModel.canonicalModel {O_S : Set (Observable H)}
    (hcompat : PairwiseCompatibleSet O_S) :
    DeterministicOntologicalModel O_S (∀ A : O_S, Spectrum A.1) where
  stateMeasure ρ := canonicalStateMeasure hcompat ρ
  obsRV A x := x A
  measurable_obsRV A := measurable_pi_apply A
  prob_eq ρ A Δ := by
    let embA : Fin 1 ↪ O_S := ⟨fun _ ↦ A, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let famA : ∀ i : Fin 1, Set (Spectrum (embA i).1) := fun _ ↦ Δ
    have heq : ((fun x : ∀ X : O_S, Spectrum X.1 ↦ x A) ⁻¹' Δ) =
        {x | ∀ i : Fin 1, x (embA i) ∈ famA i} := by
      ext x
      exact ⟨fun h _ ↦ h, fun h ↦ h 0⟩
    rw [measureReal_def, heq, canonicalStateMeasure_cylinder hcompat ρ embA famA, seqProbFin_one,
      ENNReal.toReal_ofReal (prob_nonneg _ _ _)]
    rfl
  update_eq ρ A Δ hpos Ω _ := by
    let embA : Fin 1 ↪ O_S := ⟨fun _ ↦ A, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let famA : ∀ i : Fin 1, Set (Spectrum (embA i).1) := fun _ ↦ Δ
    have hcond := canonicalStateMeasure_ludersUpdate_eq_cond hcompat ρ A Δ hpos
    have hpre_meas : MeasurableSet ((fun x : ∀ X : O_S, Spectrum X.1 ↦ x A) ⁻¹' Δ) :=
      (measurable_pi_apply A) (MeasurableSet.of_discrete (s := Δ))
    have hpre_val :
        (canonicalStateMeasure hcompat ρ : Measure (∀ X : O_S, Spectrum X.1))
          ((fun x ↦ x A) ⁻¹' Δ) = ENNReal.ofReal (prob ρ A.1 Δ) := by
      have heq : ((fun x : ∀ X : O_S, Spectrum X.1 ↦ x A) ⁻¹' Δ) =
          {x | ∀ i : Fin 1, x (embA i) ∈ famA i} := by
        ext x
        exact ⟨fun h _ ↦ h, fun h ↦ h 0⟩
      rw [heq, canonicalStateMeasure_cylinder hcompat ρ embA famA, seqProbFin_one]
      rfl
    have hm := congrArg (fun m : Measure (∀ X : O_S, Spectrum X.1) ↦ (m Ω).toReal) hcond
    rw [cond_apply hpre_meas, hpre_val, Set.inter_comm] at hm
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
      ← measureReal_def] at hm
    rw [hm, div_eq_inv_mul]

/-- Impossibility equivalence: for any set of observables $\mathcal{O}_S$ in a finite-dimensional
quantum system, the existence of a state-updating ontological model, the existence of a
deterministic state-updating ontological model, and pairwise compatibility of $\mathcal{O}_S$ are
equivalent. -/
theorem prop_impossibility (O_S : Set (Observable H)) :
    [ ∃ (Λ : Type u) (_ : MeasurableSpace Λ), Nonempty (StateUpdatingOntologicalModel O_S Λ),
      ∃ (Λ : Type u) (_ : MeasurableSpace Λ), Nonempty (DeterministicOntologicalModel O_S Λ),
      PairwiseCompatibleSet O_S ].TFAE := by
  tfae_have 1 → 3 := by
    rintro ⟨Λ, _, ⟨M⟩⟩
    exact PairwiseCompatibleSet.of_stateUpdatingModel M
  tfae_have 3 → 2 := fun hcompat ↦
    ⟨∀ A : O_S, Spectrum A.1, inferInstance, ⟨DeterministicOntologicalModel.canonicalModel hcompat⟩⟩
  tfae_have 2 → 1 := by
    rintro ⟨Λ, _, ⟨D⟩⟩
    exact ⟨Λ, inferInstance, ⟨D.toStateUpdatingModel⟩⟩
  tfae_finish

lemma prop_impossibility_iff_det (O_S : Set (Observable H)) :
    (∃ (Λ : Type u) (_ : MeasurableSpace Λ), Nonempty (StateUpdatingOntologicalModel O_S Λ)) ↔
      (∃ (Λ : Type u) (_ : MeasurableSpace Λ), Nonempty (DeterministicOntologicalModel O_S Λ)) :=
  (prop_impossibility O_S).out 1 2

lemma prop_impossibility_iff_compatible (O_S : Set (Observable H)) :
    (∃ (Λ : Type u) (_ : MeasurableSpace Λ), Nonempty (StateUpdatingOntologicalModel O_S Λ)) ↔
      PairwiseCompatibleSet O_S :=
  (prop_impossibility O_S).out 1 3

lemma det_ontological_model_iff_compatible (O_S : Set (Observable H)) :
    (∃ (Λ : Type u) (_ : MeasurableSpace Λ), Nonempty (DeterministicOntologicalModel O_S Λ)) ↔
      PairwiseCompatibleSet O_S :=
  (prop_impossibility O_S).out 2 3

/-- Every complex Hilbert space of dimension at least $2$ admits a pair of incompatible
observables. -/
theorem exists_noncompatible_observables (hdim : 2 ≤ Module.finrank ℂ H) :
    ∃ A B : Observable H, ¬ Compatible A B := by
  let b := stdOrthonormalBasis ℂ H
  let i₀ : Fin (Module.finrank ℂ H) := ⟨0, lt_of_lt_of_le (by decide) hdim⟩
  let i₁ : Fin (Module.finrank ℂ H) := ⟨1, lt_of_lt_of_le (by decide) hdim⟩
  let e₀ : H := b i₀
  let e₁ : H := b i₁
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hbo : ∀ i j, ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have he₀n : ‖e₀‖ = 1 := b.orthonormal.1 i₀
  have he₁n : ‖e₁‖ = 1 := b.orthonormal.1 i₁
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by
    change ⟪b i₀, b i₁⟫_ℂ = 0
    simp [hbo i₀ i₁, hne]
  let Aop : H →L[ℂ] H := InnerProductSpace.rankOne ℂ e₀ e₀
  let Bop : H →L[ℂ] H := InnerProductSpace.rankOne ℂ e₀ e₁ + InnerProductSpace.rankOne ℂ e₁ e₀
  have hAsa : IsSelfAdjoint Aop := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    exact InnerProductSpace.adjoint_rankOne e₀ e₀
  have hBsa : IsSelfAdjoint Bop := by
    rw [IsSelfAdjoint, star_add, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne,
      InnerProductSpace.adjoint_rankOne, add_comm]
  refine ⟨⟨Aop, hAsa⟩, ⟨Bop, hBsa⟩, ?_⟩
  intro hcomm
  have heq := congrArg (fun T : H →L[ℂ] H ↦ T e₁) hcomm.eq
  have hAB : (Aop * Bop) e₁ = e₀ := by
    change Aop (Bop e₁) = e₀
    simp [Aop, Bop, InnerProductSpace.rankOne_apply, he₀n, he₁n, h01]
  have hBA : (Bop * Aop) e₁ = 0 := by
    change Bop (Aop e₁) = 0
    simp [Aop, Bop, InnerProductSpace.rankOne_apply, h01]
  have he₀0 : e₀ = 0 := by
    simpa [hAB, hBA] using heq
  have hnorm : (1 : ℝ) = 0 := by
    rw [← he₀n, he₀0, norm_zero]
  norm_num at hnorm

/-- No finite-dimensional quantum system of complex dimension at least $2$ admits a
state-updating ontological model over any measurable ontic space. -/
theorem cor_impossibility (hdim : 2 ≤ Module.finrank ℂ H) (Λ : Type*) [MeasurableSpace Λ] :
    IsEmpty (StateUpdatingOntologicalModel (Set.univ : Set (Observable H)) Λ) := by
  refine ⟨fun M ↦ ?_⟩
  obtain ⟨A, B, hAB⟩ := exists_noncompatible_observables (H := H) hdim
  exact hAB ((pairwiseCompatibleSet_iff _).mp
    (PairwiseCompatibleSet.of_stateUpdatingModel M) A (Set.mem_univ A) B (Set.mem_univ B))

/-- Existential form of the impossibility result for systems of complex dimension at least $2$. -/
theorem cor_impossibility_not_exists (hdim : 2 ≤ Module.finrank ℂ H) :
    ¬ ∃ (Λ : Type u) (_ : MeasurableSpace Λ),
      Nonempty (StateUpdatingOntologicalModel (Set.univ : Set (Observable H)) Λ) := by
  rintro ⟨Λ, _, ⟨M⟩⟩
  exact (cor_impossibility (H := H) hdim Λ).false M

/-- Counterexample in dimension $1$: on the $1$-dimensional complex Hilbert space
$H = \mathbb{C}$, `QuantumState ℂ` is nonempty, yet every pair of observables commutes, so the
entire system admits a deterministic state-updating ontological model. -/
theorem cor_impossibility_one_dim_counterexample :
    Module.finrank ℂ ℂ = 1 ∧
    Nonempty (QuantumState ℂ) ∧
    PairwiseCompatibleSet (Set.univ : Set (Observable ℂ)) ∧
    (∃ (Λ : Type) (_ : MeasurableSpace Λ),
      Nonempty (DeterministicOntologicalModel (Set.univ : Set (Observable ℂ)) Λ)) ∧
    (∃ (Λ : Type) (_ : MeasurableSpace Λ),
      Nonempty (StateUpdatingOntologicalModel (Set.univ : Set (Observable ℂ)) Λ)) := by
  have hfin : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hstate : Nonempty (QuantumState ℂ) := ⟨QuantumState.pure (1 : ℂ) norm_one⟩
  have hcompat : PairwiseCompatibleSet (Set.univ : Set (Observable ℂ)) := by
    rw [pairwiseCompatibleSet_iff]
    intro A _ B _
    rw [compatible_iff, commute_iff_eq]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hA : ∀ w : ℂ, A.1 w = w * A.1 1 := fun w ↦ by
      calc
        A.1 w = A.1 (w • (1 : ℂ)) := by simp
        _ = w • A.1 1 := A.1.map_smul w 1
        _ = w * A.1 1 := smul_eq_mul w (A.1 1)
    have hB : ∀ w : ℂ, B.1 w = w * B.1 1 := fun w ↦ by
      calc
        B.1 w = B.1 (w • (1 : ℂ)) := by simp
        _ = w • B.1 1 := B.1.map_smul w 1
        _ = w * B.1 1 := smul_eq_mul w (B.1 1)
    change A.1 (B.1 z) = B.1 (A.1 z)
    rw [hA (B.1 z), hB z, hB (A.1 z), hA z]
    ring
  let D : DeterministicOntologicalModel (Set.univ : Set (Observable ℂ)) _ :=
    DeterministicOntologicalModel.canonicalModel hcompat
  exact ⟨hfin, hstate, hcompat,
    ⟨_, inferInstance, ⟨D⟩⟩, ⟨_, inferInstance, ⟨D.toStateUpdatingModel⟩⟩⟩

end ImpossibilityTheorem

section NonVacuityWitnesses

/-- Non-vacuous intended-domain witness on a $2$-dimensional qubit Hilbert space
`EuclideanSpace ℂ (Fin 2)` for a compatible measurement scenario `{P₀, Z}`: exhibits strictly
distinct observables, a nontrivial superposition state `|+⟩` with Born expectation `1/2` for `P₀`
and `0` for `Z`, and a deterministic state-updating ontological model reproducing the `1/2`
marginal probability and Bayesian conditional state update. -/
theorem qubit_compatible_scenario_nonvacuous :
    ∃ (P₀ Z : Observable (EuclideanSpace ℂ (Fin 2)))
      (ψ : QuantumState (EuclideanSpace ℂ (Fin 2))),
      P₀ ≠ Z ∧
      PairwiseCompatibleSet ({P₀, Z} : Set (Observable (EuclideanSpace ℂ (Fin 2)))) ∧
      expectation ψ P₀ = 1 / 2 ∧
      expectation ψ Z = 0 ∧
      ∃ (D : DeterministicOntologicalModel
          ({P₀, Z} : Set (Observable (EuclideanSpace ℂ (Fin 2))))
          (∀ A : ({P₀, Z} : Set (Observable (EuclideanSpace ℂ (Fin 2)))), Spectrum A.1)),
        ∃ (α : Spectrum P₀),
          0 < prob ψ P₀ {α} ∧ prob ψ P₀ {α} < 1 ∧
            (D.stateMeasure ψ : Measure _).real
              (D.obsRV ⟨P₀, Set.mem_insert P₀ {Z}⟩ ⁻¹' {α}) = 1 / 2 := by
  let H := EuclideanSpace ℂ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let e₀ : H := b 0
  let e₁ : H := b 1
  have hbo : ∀ i j : Fin 2, ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have he₀n : ‖e₀‖ = 1 := b.orthonormal.1 0
  have he₁n : ‖e₁‖ = 1 := b.orthonormal.1 1
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by change ⟪b 0, b 1⟫_ℂ = 0; simp [hbo 0 1]
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by change ⟪b 1, b 0⟫_ℂ = 0; simp [hbo 1 0]
  let P₀op : H →L[ℂ] H := InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁op : H →L[ℂ] H := InnerProductSpace.rankOne ℂ e₁ e₁
  let Zop : H →L[ℂ] H := P₀op - P₁op
  have hP₀sa : IsSelfAdjoint P₀op := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    exact InnerProductSpace.adjoint_rankOne e₀ e₀
  have hP₁sa : IsSelfAdjoint P₁op := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    exact InnerProductSpace.adjoint_rankOne e₁ e₁
  have hZsa : IsSelfAdjoint Zop := hP₀sa.sub hP₁sa
  let P₀ : Observable H := ⟨P₀op, hP₀sa⟩
  let Z : Observable H := ⟨Zop, hZsa⟩
  have hne : P₀ ≠ Z := by
    intro heq
    have hv := congrArg (fun O : Observable H ↦ O.1 e₁) heq
    have hL : P₀.1 e₁ = 0 := by simp [P₀, P₀op, InnerProductSpace.rankOne_apply, h01]
    have hR : Z.1 e₁ = -e₁ := by
      simp [Z, Zop, P₀op, P₁op, InnerProductSpace.rankOne_apply, h01, he₁n]
    rw [hL, hR] at hv
    have he10 : e₁ = 0 := neg_eq_zero.mp hv.symm
    have hn : (1 : ℝ) = 0 := by rw [← he₁n, he10, norm_zero]
    norm_num at hn
  have hcomm_op : Commute P₀op P₁op := by
    rw [commute_iff_eq]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change P₀op (P₁op x) = P₁op (P₀op x)
    simp [P₀op, P₁op, InnerProductSpace.rankOne_apply, h01, h10]
  have hcompat : PairwiseCompatibleSet ({P₀, Z} : Set (Observable H)) := by
    rw [pairwiseCompatibleSet_iff]
    intro A hA B hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact Compatible.refl _
    · rw [compatible_iff, commute_iff_eq]
      change P₀op * (P₀op - P₁op) = (P₀op - P₁op) * P₀op
      rw [mul_sub, sub_mul, hcomm_op.eq]
    · rw [compatible_iff, commute_iff_eq]
      change (P₀op - P₁op) * P₀op = P₀op * (P₀op - P₁op)
      rw [mul_sub, sub_mul, hcomm_op.eq]
    · exact Compatible.refl _
  let v : H := ((Real.sqrt 2)⁻¹ : ℂ) • (e₀ + e₁)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖e₀ + e₁‖ ^ 2 = 2 := by
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ e₁ h01, he₀n, he₁n]
      norm_num
    have hnorm_sum : ‖e₀ + e₁‖ = Real.sqrt 2 := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_smul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), hnorm_sum,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
  let ψ : QuantumState H := QuantumState.pure v hv_norm
  have hP₀e₀ : P₀.1 e₀ = (1 : ℂ) • e₀ := by
    simp [P₀, P₀op, InnerProductSpace.rankOne_apply, he₀n]
  have hP₀e₁ : P₀.1 e₁ = 0 := by
    simp [P₀, P₀op, InnerProductSpace.rankOne_apply, h01]
  have hP₁e₀ : P₁op e₀ = 0 := by
    simp [P₁op, InnerProductSpace.rankOne_apply, h10]
  have hP₁e₁ : P₁op e₁ = e₁ := by
    simp [P₁op, InnerProductSpace.rankOne_apply, he₁n]
  have h00_c : ⟪e₀, e₀⟫_ℂ = 1 := by change ⟪b 0, b 0⟫_ℂ = 1; simp
  have h11_c : ⟪e₁, e₁⟫_ℂ = 1 := by change ⟪b 1, b 1⟫_ℂ = 1; simp
  have hsqrt_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hexpP₀ : expectation ψ P₀ = 1 / 2 := by
    rw [expectation_pure]
    have hv_p : P₀.1 v = ((Real.sqrt 2)⁻¹ : ℂ) • e₀ := by
      simp [v, map_smul, map_add, hP₀e₀, hP₀e₁]
    rw [hv_p]
    have hip : ⟪v, ((Real.sqrt 2)⁻¹ : ℂ) • e₀⟫_ℂ = (1 / 2 : ℂ) := by
      simp only [v, inner_smul_left, inner_smul_right, inner_add_left, h00_c, h10,
        add_zero, mul_one, ← Complex.ofReal_inv, Complex.conj_ofReal]
      exact hsqrt_sq
    rw [hip]
    norm_num
  have hexpZ : expectation ψ Z = 0 := by
    rw [expectation_pure]
    have hv_z : Z.1 v = ((Real.sqrt 2)⁻¹ : ℂ) • (e₀ - e₁) := by
      change (P₀.1 - P₁op) v = _
      simp [v, map_smul, map_add, hP₀e₀, hP₀e₁, hP₁e₀, hP₁e₁, sub_eq_add_neg]
    rw [hv_z]
    have hip : ⟪v, ((Real.sqrt 2)⁻¹ : ℂ) • (e₀ - e₁)⟫_ℂ = 0 := by
      simp only [v, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
        h00_c, h01, h10, h11_c]
      ring
    rw [hip, Complex.zero_re]
  have heig1 : (1 : ℝ) ∈ spectrum ℝ P₀.1 := by
    rw [mem_spectrum_iff_hasEigenvalue]
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hP₀e₀, ?_⟩
    intro hz
    have hn : (1 : ℝ) = 0 := by rw [← he₀n, hz, norm_zero]
    norm_num at hn
  let α : Spectrum P₀ := ⟨1, heig1⟩
  have hproj_eq : spectralProjVal P₀ α = P₀.1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [← b.sum_repr' x, Fin.sum_univ_two]
    change spectralProjVal P₀ α (⟪b 0, x⟫_ℂ • e₀ + ⟪b 1, x⟫_ℂ • e₁) =
      P₀.1 (⟪b 0, x⟫_ℂ • e₀ + ⟪b 1, x⟫_ℂ • e₁)
    have hsp0 : spectralProjVal P₀ α e₀ = e₀ :=
      (spectralProjVal_apply_eq_self_iff P₀ α e₀).mpr (by simpa [α] using hP₀e₀)
    have hsp1 : spectralProjVal P₀ α e₁ = 0 := by
      rw [spectralProjVal_def, Submodule.starProjection_apply_eq_zero_iff]
      intro u hu
      rw [Module.End.mem_eigenspace_iff] at hu
      have hsym := P₀.isSymmetric
      have heq : ⟪e₁, (P₀.1 : H →ₗ[ℂ] H) u⟫_ℂ = ⟪(P₀.1 : H →ₗ[ℂ] H) e₁, u⟫_ℂ := (hsym e₁ u).symm
      have hu' : (P₀.1 : H →ₗ[ℂ] H) u = (1 : ℂ) • u := by simpa [α] using hu
      have he₁' : (P₀.1 : H →ₗ[ℂ] H) e₁ = 0 := hP₀e₁
      rw [hu', he₁', one_smul, inner_zero_left] at heq
      exact inner_eq_zero_symm.mp heq
    simp only [map_add, map_smul, hsp0, hsp1, hP₀e₀, hP₀e₁, one_smul, smul_zero, add_zero]
  have hprob_val : prob ψ P₀ {α} = 1 / 2 := by
    rw [prob_singleton, probVal_def, ← hexpP₀]
    congr 1
    exact Observable.ext hproj_eq
  let D : DeterministicOntologicalModel ({P₀, Z} : Set (Observable H)) _ :=
    DeterministicOntologicalModel.canonicalModel hcompat
  refine ⟨P₀, Z, ψ, hne, hcompat, hexpP₀, hexpZ, D, α, by linarith, by linarith, ?_⟩
  rw [← D.prob_eq ψ ⟨P₀, Set.mem_insert P₀ {Z}⟩ {α}]
  exact hprob_val

/-- Joint intended-domain non-vacuity witness for `cor_impossibility` on the qubit space
`EuclideanSpace ℂ (Fin 2)`: exhibits `2 ≤ Module.finrank ℂ H`, incompatible Pauli observables,
and `IsEmpty` for any state-updating ontological model. -/
theorem qubit_impossibility_nonvacuous (Λ : Type*) [MeasurableSpace Λ] :
    2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) ∧
    IsEmpty (StateUpdatingOntologicalModel
      (Set.univ : Set (Observable (EuclideanSpace ℂ (Fin 2)))) Λ) := by
  have hdim : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  exact ⟨hdim, cor_impossibility hdim Λ⟩

end NonVacuityWitnesses

end Papers.arxiv_2502_15615
