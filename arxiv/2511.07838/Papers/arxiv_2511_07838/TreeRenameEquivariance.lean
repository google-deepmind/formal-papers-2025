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

public import Papers.arxiv_2511_07838.MainLowRegularityScheme
import Mathlib.Tactic.Ring

/-!
# Frequency-Map Transport and Index-Bijection Equivariance

This module establishes frequency-map transport (`decTreeMapFreq`) and index-bijection
equivariance (`decTreeRename`, `forestRename`, `wordRename`, `forestAlgRename`, `wordAlgRename`)
across the forest/word Hopf-algebraic operators $\Delta_{\mathrm{BCK}}$, $\curvearrowright^*$,
$\tilde{\Delta}_{\mathrm{BCK}}$, $\mathfrak{a}_p$, $\mathfrak{a}$, normal-form characters
$\Psi_{m,a}$, adaptive word splittings, low-regularity approximations $\Pi^{n,r}$, and local-error
constants $E^{n,r}$.

## Main declarations

- `decTreeMapFreq`, `treeOscExp_decTreeMapFreq`, `treeOsc_decTreeMapFreq`,
  `treeSymFactor_decTreeMapFreq`, `isAlternatingTree_decTreeMapFreq`: transport of decorated trees,
  oscillatory integrals, symmetry factors, and alternating structure under arbitrary frequency maps.
- `decTreeRename`, `forestRename`, `wordRename`, `forestAlgRename`, `wordAlgRename`,
  `deltaBCK_forestAlgRename`, `graftAdj_forestAlgRename`, `reducedDeltaBCK_forestAlgRename`,
  `arboOrd_forestAlgRename`, `arbo_forestAlgRename`: index-bijection equivariance.
- `approxTreeOscExp_decTreeRename`, `localErrConst_decTreeRename`: general transport of
  `approxTreeOscExp` and `localErrConst` under compatible splittings.
- `dispEdgePhase`, `evalFreqPoly_edgePoly_dispBasePoly`, `dispEdgePhase_nlsDispersion`,
  `adaptWordDom_wordRename`, `adaptWordLow_wordRename`, `adaptApproxTreeOsc_decTreeRename`,
  `adaptLocalErrConst_decTreeRename`: dispersion-symbol edge phases and adaptive scheme invariance.

## Source correspondence

- Structural relabeling invariance underlying Section 5 Corollary `main_low_schemes` and
  Remark `local_error_physical` (`arXiv:2511.07838`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07838

open scoped TensorProduct

/-! ### 1. Frequency-map transport `decTreeMapFreq` -/

/-- Map all node frequency decorations of a decorated tree `T : DecTree ι₁` along
`f : SymFreq ι₁ → SymFreq ι₂`, preserving edge labels and tree topology. -/
noncomputable def decTreeMapFreq {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (T : DecTree ι₁) : DecTree ι₂ :=
  DecTree.fold (fun o k cs ↦ DecTree.plant o (f k) (cs.map Prod.snd)) T

@[simp]
theorem decTreeMapFreq_plant {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (o : EdgeLabel) (k : SymFreq ι₁) (F : Forest ι₁) :
    decTreeMapFreq f (DecTree.plant o k F) = DecTree.plant o (f k) (F.map (decTreeMapFreq f)) := by
  rw [decTreeMapFreq, DecTree.fold_plant, Multiset.map_map]; rfl

@[simp]
theorem decTreeMapFreq_leaf {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (p : EdgeParity) (k : SymFreq ι₁) :
    decTreeMapFreq f (leaf p k) = leaf p (f k) := by
  simp [leaf_def]

@[simp]
theorem decTreeMapFreq_plantT1 {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (p : EdgeParity) (k : SymFreq ι₁) (F : Forest ι₁) :
    decTreeMapFreq f (plantT1 p k F) = plantT1 p (f k) (F.map (decTreeMapFreq f)) := by
  simp [plantT1_def]

@[simp]
theorem decTreeMapFreq_plantT2 {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (p : EdgeParity) (k : SymFreq ι₁) (F : Forest ι₁) :
    decTreeMapFreq f (plantT2 p k F) = plantT2 p (f k) (F.map (decTreeMapFreq f)) := by
  simp [plantT2_def]

@[simp]
theorem decTreeMapFreq_rootLabel {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂) (T : DecTree ι₁) :
    (decTreeMapFreq f T).rootLabel = T.rootLabel := by
  conv_lhs => rw [← DecTree.plant_eta T]
  rw [decTreeMapFreq_plant, DecTree.rootLabel_plant]

@[simp]
theorem decTreeMapFreq_rootFreq {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂) (T : DecTree ι₁) :
    (decTreeMapFreq f T).rootFreq = f T.rootFreq := by
  conv_lhs => rw [← DecTree.plant_eta T]
  rw [decTreeMapFreq_plant, DecTree.rootFreq_plant]

@[simp]
theorem decTreeMapFreq_children {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂) (T : DecTree ι₁) :
    (decTreeMapFreq f T).children = T.children.map (decTreeMapFreq f) := by
  conv_lhs => rw [← DecTree.plant_eta T]
  rw [decTreeMapFreq_plant, DecTree.children_plant]

theorem decTreeMapFreq_comp {ι₁ ι₂ ι₃ : Type*} (g : SymFreq ι₂ → SymFreq ι₃)
    (f : SymFreq ι₁ → SymFreq ι₂) (T : DecTree ι₁) :
    decTreeMapFreq g (decTreeMapFreq f T) = decTreeMapFreq (g ∘ f) T := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [decTreeMapFreq_plant, decTreeMapFreq_plant, decTreeMapFreq_plant, Multiset.map_map]
    exact congrArg (DecTree.plant o (g (f k))) (Multiset.map_congr rfl fun c hc ↦ ih c hc)

theorem decTreeMapFreq_id {ι : Type*} (T : DecTree ι) :
    decTreeMapFreq id T = T := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [decTreeMapFreq_plant, id_eq]
    have hF : F.map (decTreeMapFreq id) = F := by
      simpa using Multiset.map_congr rfl fun c hc ↦ ih c hc
    rw [hF]

@[simp]
theorem decTreeMapFreq_size {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂) (T : DecTree ι₁) :
    (decTreeMapFreq f T).size = T.size := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [decTreeMapFreq_plant, DecTree.size_plant, DecTree.size_plant, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun c hc ↦ ih c hc

@[simp]
theorem treeOrd_decTreeMapFreq {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂) (T : DecTree ι₁) :
    treeOrd (decTreeMapFreq f T) = treeOrd T := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [decTreeMapFreq_plant, treeOrd_plant, treeOrd_plant, forestOrd_def, forestOrd_def,
      Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun c hc ↦ ih c hc

theorem forestOrd_map_decTreeMapFreq {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (F : Forest ι₁) :
    forestOrd (F.map (decTreeMapFreq f)) = forestOrd F := by
  rw [forestOrd_def, forestOrd_def, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun c _ ↦ treeOrd_decTreeMapFreq f c)

theorem isLetter_decTreeMapFreq_iff {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂) (T : DecTree ι₁) :
    IsLetter (decTreeMapFreq f T) ↔ IsLetter T := by
  simp only [isLetter_iff, decTreeMapFreq_rootLabel, decTreeMapFreq_children, Multiset.mem_map]
  constructor
  · rintro ⟨ht2, hch⟩
    refine ⟨ht2, fun c hc ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hch (decTreeMapFreq f c) ⟨c, hc, rfl⟩
    rw [decTreeMapFreq_rootLabel] at h1
    rw [decTreeMapFreq_children, Multiset.map_eq_zero] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨ht2, hch⟩
    refine ⟨ht2, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨h1, h2⟩ := hch c hc
    simp [h1, h2]

/-- `decTreeMapFreq` preserves `IsAlternatingTree`. -/
theorem isAlternatingTree_decTreeMapFreq {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    {T : DecTree ι₁} (halt : IsAlternatingTree T) :
    IsAlternatingTree (decTreeMapFreq f T) := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rcases o with ⟨ty, p⟩
    cases ty with
    | t1 =>
      rw [← plantT1_def, isAlternatingTree_plantT1] at halt
      rw [← plantT1_def, decTreeMapFreq_plantT1, isAlternatingTree_plantT1]
      rcases halt with rfl | ⟨S, rfl, hSt2, hSalt⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨decTreeMapFreq f S, by simp, by simp [hSt2],
          ih S (Multiset.mem_singleton_self S) hSalt⟩
    | t2 =>
      rw [← plantT2_def, isAlternatingTree_plantT2] at halt
      rw [← plantT2_def, decTreeMapFreq_plantT2, isAlternatingTree_plantT2]
      intro c hc
      rcases Multiset.mem_map.mp hc with ⟨u, hu, rfl⟩
      obtain ⟨hu1, hualt⟩ := halt u hu
      exact ⟨by simp [hu1], ih u hu hualt⟩

theorem treeDAlpha_decTreeMapFreq {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (μ : EdgeParity → SymFreq ι₂ → ℂ) (T : DecTree ι₁) :
    treeDAlpha μ (decTreeMapFreq f T) = treeDAlpha (fun p k ↦ μ p (f k)) T := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [decTreeMapFreq_plant, treeDAlpha_plant, treeDAlpha_plant, forestDAlpha_def,
      forestDAlpha_def, Multiset.map_map]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun c hc ↦ ih c hc)

theorem treeOscExp_decTreeMapFreq {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (ω : EdgeLabel → SymFreq ι₂ → ℝ) (μ : EdgeParity → SymFreq ι₂ → ℂ) (T : DecTree ι₁) :
    treeOscExp ω μ (decTreeMapFreq f T) =
      treeOscExp (fun o k ↦ ω o (f k)) (fun p k ↦ μ p (f k)) T := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rcases o with ⟨ty, p⟩
    have hF : forestOscExp ω μ (F.map (decTreeMapFreq f)) =
        forestOscExp (fun o k ↦ ω o (f k)) (fun p k ↦ μ p (f k)) F := by
      rw [forestOscExp_def, forestOscExp_def, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun c hc ↦ ih c hc)
    cases ty with
    | t1 => rw [← plantT1_def, decTreeMapFreq_plantT1, treeOscExp_plantT1, treeOscExp_plantT1, hF]
    | t2 => rw [← plantT2_def, decTreeMapFreq_plantT2, treeOscExp_plantT2, treeOscExp_plantT2, hF]

theorem treeOsc_decTreeMapFreq {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (ω : EdgeLabel → SymFreq ι₂ → ℝ) (μ : EdgeParity → SymFreq ι₂ → ℂ) (T : DecTree ι₁) (t : ℝ) :
    treeOsc ω μ (decTreeMapFreq f T) t =
      treeOsc (fun o k ↦ ω o (f k)) (fun p k ↦ μ p (f k)) T t := by
  rw [treeOsc_def, treeOsc_def, treeOscExp_decTreeMapFreq]

private lemma eraseFreq_decTreeMapFreq {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (T : DecTree ι₁) :
    eraseFreq (decTreeMapFreq f T) =
      decTreeMapFreq (fun _ : SymFreq ι₁ ↦ (0 : SymFreq ι₂)) (eraseFreq T) := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [decTreeMapFreq_plant, eraseFreq_plant, eraseFreq_plant, decTreeMapFreq_plant,
      Multiset.map_map, Multiset.map_map]
    exact congrArg (DecTree.plant o 0) (Multiset.map_congr rfl fun c hc ↦ ih c hc)

private lemma eraseZero_left_inv {ι₁ ι₂ : Type*} (T : DecTree ι₁) :
    decTreeMapFreq (fun _ : SymFreq ι₂ ↦ (0 : SymFreq ι₁))
        (decTreeMapFreq (fun _ : SymFreq ι₁ ↦ (0 : SymFreq ι₂)) (eraseFreq T)) =
      eraseFreq T := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [eraseFreq_plant, decTreeMapFreq_plant, decTreeMapFreq_plant, Multiset.map_map,
      Multiset.map_map]
    exact congrArg (DecTree.plant o 0) (Multiset.map_congr rfl fun c hc ↦ ih c hc)

theorem treeSymFactor_decTreeMapFreq {ι₁ ι₂ : Type*} (f : SymFreq ι₁ → SymFreq ι₂)
    (T : DecTree ι₁) :
    treeSymFactor (decTreeMapFreq f T) = treeSymFactor T := by
  classical
  let g : DecTree ι₁ → DecTree ι₂ := decTreeMapFreq (fun _ : SymFreq ι₁ ↦ (0 : SymFreq ι₂))
  let gInv : DecTree ι₂ → DecTree ι₁ := decTreeMapFreq (fun _ : SymFreq ι₂ ↦ (0 : SymFreq ι₁))
  have hg_inj : ∀ {S₁ S₂ : DecTree ι₁}, eraseFreq S₁ = S₁ → eraseFreq S₂ = S₂ →
      g S₁ = g S₂ → S₁ = S₂ := fun h1 h2 heq ↦ by
    have h := congrArg gInv heq
    rw [← h1, ← h2] at h
    dsimp only [g, gInv] at h
    rw [eraseZero_left_inv, eraseZero_left_inv] at h
    rwa [h1, h2] at h
  have hcount : ∀ (M : Multiset (DecTree ι₁)), (∀ S ∈ M, eraseFreq S = S) →
      ∀ S ∈ M, (M.map g).count (g S) = M.count S := fun M hM S hS ↦ by
    induction M using Multiset.induction_on with
    | empty => simp at hS
    | cons x xs ih =>
      rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons]
      have hx : eraseFreq x = x := hM x (Multiset.mem_cons_self x xs)
      have hS' : eraseFreq S = S := hM S hS
      have heq_iff : g S = g x ↔ S = x := ⟨hg_inj hS' hx, congrArg g⟩
      by_cases hSx : S = x
      · subst hSx
        have hxs : ∀ y ∈ xs, eraseFreq y = y := fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy)
        by_cases hmem : S ∈ xs
        · rw [ite_eq_left rfl, ite_eq_left rfl, ih hxs hmem]
        · have hnot : g S ∉ xs.map g := by
            intro hm
            rcases Multiset.mem_map.mp hm with ⟨y, hy, hyEq⟩
            exact hmem ((hg_inj (hxs y hy) hx hyEq) ▸ hy)
          rw [ite_eq_left rfl, ite_eq_left rfl, Multiset.count_eq_zero.mpr hmem,
            Multiset.count_eq_zero.mpr hnot]
      · have hSmem : S ∈ xs := (Multiset.mem_cons.mp hS).resolve_left hSx
        rw [ite_eq_right (mt heq_iff.mp hSx), ite_eq_right hSx,
          ih (fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy)) hSmem]
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [decTreeMapFreq_plant, treeSymFactor_plant, treeSymFactor_plant,
      forestSymFactor_eq_prod_eraseFreq, forestSymFactor_eq_prod_eraseFreq]
    have hmap : (F.map (decTreeMapFreq f)).map eraseFreq = (F.map eraseFreq).map g := by
      rw [Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun c _ ↦ eraseFreq_decTreeMapFreq f c
    have hM_er : ∀ S ∈ F.map eraseFreq, eraseFreq S = S := fun S hS ↦ by
      rcases Multiset.mem_map.mp hS with ⟨c, _, rfl⟩
      exact eraseFreq_idem c
    rw [hmap, Multiset.toFinset_map, Finset.prod_image]
    · refine Finset.prod_congr rfl fun S hS ↦ ?_
      have hSm : S ∈ F.map eraseFreq := Multiset.mem_toFinset.mp hS
      rcases Multiset.mem_map.mp hSm with ⟨c, hc, rfl⟩
      rw [hcount (F.map eraseFreq) hM_er (eraseFreq c) hSm]
      have hsym : treeSymFactor (g (eraseFreq c)) = treeSymFactor (eraseFreq c) := by
        dsimp only [g]
        rw [← eraseFreq_decTreeMapFreq f c, treeSymFactor_eraseFreq, ih c hc,
          treeSymFactor_eraseFreq]
      rw [hsym]
    · intro S₁ h₁ S₂ h₂ heq
      exact hg_inj (hM_er S₁ (Multiset.mem_toFinset.mp h₁))
        (hM_er S₂ (Multiset.mem_toFinset.mp h₂)) heq

/-! ### 2. Index-bijection renaming on trees, forests, words, and Hopf operators -/

/-- Index-bijection renaming on decorated trees induced by `e : ι₁ ≃ ι₂`. -/
noncomputable def decTreeRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₁) : DecTree ι₂ :=
  decTreeMapFreq (Finsupp.mapDomain e) T

theorem decTreeRename_def {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₁) :
    decTreeRename e T = decTreeMapFreq (Finsupp.mapDomain e) T := by rfl

/-- Index-bijection renaming on forests induced by `e : ι₁ ≃ ι₂`. -/
noncomputable def forestRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (F : Forest ι₁) : Forest ι₂ :=
  F.map (decTreeRename e)

theorem forestRename_def {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (F : Forest ι₁) :
    forestRename e F = F.map (decTreeRename e) := by rfl

/-- Index-bijection renaming on words induced by `e : ι₁ ≃ ι₂`. -/
noncomputable def wordRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (w : Word ι₁) : Word ι₂ :=
  w.map (decTreeRename e)

@[simp]
theorem decTreeRename_plant {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (o : EdgeLabel) (k : SymFreq ι₁) (F : Forest ι₁) :
    decTreeRename e (DecTree.plant o k F) =
      DecTree.plant o (Finsupp.mapDomain e k) (forestRename e F) :=
  decTreeMapFreq_plant (Finsupp.mapDomain e) o k F

@[simp]
theorem decTreeRename_plantT1 {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (p : EdgeParity) (k : SymFreq ι₁) (F : Forest ι₁) :
    decTreeRename e (plantT1 p k F) =
      plantT1 p (Finsupp.mapDomain e k) (forestRename e F) :=
  decTreeMapFreq_plantT1 (Finsupp.mapDomain e) p k F

@[simp]
theorem decTreeRename_plantT2 {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (p : EdgeParity) (k : SymFreq ι₁) (F : Forest ι₁) :
    decTreeRename e (plantT2 p k F) =
      plantT2 p (Finsupp.mapDomain e k) (forestRename e F) :=
  decTreeMapFreq_plantT2 (Finsupp.mapDomain e) p k F

@[simp]
theorem decTreeRename_rootLabel {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₁) :
    (decTreeRename e T).rootLabel = T.rootLabel :=
  decTreeMapFreq_rootLabel (Finsupp.mapDomain e) T

@[simp]
theorem decTreeRename_rootFreq {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₁) :
    (decTreeRename e T).rootFreq = Finsupp.mapDomain e T.rootFreq :=
  decTreeMapFreq_rootFreq (Finsupp.mapDomain e) T

@[simp]
theorem treeOrd_decTreeRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₁) :
    treeOrd (decTreeRename e T) = treeOrd T :=
  treeOrd_decTreeMapFreq (Finsupp.mapDomain e) T

@[simp]
theorem forestOrd_forestRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (F : Forest ι₁) :
    forestOrd (forestRename e F) = forestOrd F :=
  forestOrd_map_decTreeMapFreq (Finsupp.mapDomain e) F

@[simp]
theorem decTreeRename_symm_apply {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₁) :
    decTreeRename e.symm (decTreeRename e T) = T := by
  rw [decTreeRename_def, decTreeRename_def, decTreeMapFreq_comp]
  have hcomp : (Finsupp.mapDomain e.symm ∘ Finsupp.mapDomain e : SymFreq ι₁ → SymFreq ι₁) = id := by
    funext ℓ
    rw [Function.comp_apply, ← Finsupp.mapDomain_comp]
    simp
  rw [hcomp, decTreeMapFreq_id]

@[simp]
theorem decTreeRename_apply_symm {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₂) :
    decTreeRename e (decTreeRename e.symm T) = T :=
  decTreeRename_symm_apply e.symm T

theorem decTreeRename_injective {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    Function.Injective (decTreeRename e) :=
  Function.LeftInverse.injective (decTreeRename_symm_apply e)

@[simp]
theorem forestRename_zero {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    forestRename e (0 : Forest ι₁) = 0 := by simp [forestRename]

@[simp]
theorem forestRename_singleton {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₁) :
    forestRename e ({T} : Forest ι₁) = {decTreeRename e T} := by simp [forestRename]

@[simp]
theorem forestRename_add {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (F₁ F₂ : Forest ι₁) :
    forestRename e (F₁ + F₂) = forestRename e F₁ + forestRename e F₂ := by simp [forestRename]

theorem forestRename_injective {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    Function.Injective (forestRename e) := fun F₁ F₂ h ↦ by
  have := congrArg (forestRename e.symm) h
  simpa [forestRename, Multiset.map_map, Function.comp_def] using this

@[simp]
theorem wordRename_nil {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    wordRename e ([] : Word ι₁) = [] := by rfl

@[simp]
theorem wordRename_cons {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₁) (w : Word ι₁) :
    wordRename e (T :: w) = decTreeRename e T :: wordRename e w := by rfl

@[simp]
theorem wordRename_length {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (w : Word ι₁) :
    (wordRename e w).length = w.length := List.length_map _

theorem wordRename_injective {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    Function.Injective (wordRename e) := List.map_injective_iff.mpr (decTreeRename_injective e)

/-- Linear map on `ForestAlg` induced by an index bijection `e : ι₁ ≃ ι₂`. -/
noncomputable def forestAlgRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    ForestAlg ι₁ →ₗ[ℂ] ForestAlg ι₂ :=
  liftForestLin fun F ↦ forestBasis (forestRename e F)

@[simp]
theorem forestAlgRename_forestBasis {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (F : Forest ι₁) :
    forestAlgRename e (forestBasis F) = forestBasis (forestRename e F) := by
  simp [forestAlgRename]

@[simp]
theorem forestAlgRename_treeBasis {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₁) :
    forestAlgRename e (treeBasis T) = treeBasis (decTreeRename e T) := by
  simp [treeBasis_def]

@[simp]
theorem forestAlgRename_one {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    forestAlgRename e (1 : ForestAlg ι₁) = 1 := by
  rw [← forestBasis_zero, forestAlgRename_forestBasis, forestRename_zero, forestBasis_zero]

theorem forestAlgRename_mul {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x y : ForestAlg ι₁) :
    forestAlgRename e (x * y) = forestAlgRename e x * forestAlgRename e y := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul]
  | hsmul F₁ c₁ =>
    induction y using forestAlg_induction_linear with
    | h0 => simp
    | hadd y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add]
    | hsmul F₂ c₂ =>
      rw [smul_mul_smul_comm, ← forestBasis_add, map_smul, map_smul, map_smul,
        forestAlgRename_forestBasis, forestAlgRename_forestBasis, forestAlgRename_forestBasis,
        forestRename_add, forestBasis_add, smul_mul_smul_comm]

/-- Linear map on `WordAlg` induced by an index bijection `e : ι₁ ≃ ι₂`. -/
noncomputable def wordAlgRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    WordAlg ι₁ →ₗ[ℂ] WordAlg ι₂ :=
  liftWordLin fun w ↦ wordBasis (wordRename e w)

@[simp]
theorem wordAlgRename_wordBasis {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (w : Word ι₁) :
    wordAlgRename e (wordBasis w) = wordBasis (wordRename e w) := by
  simp [wordAlgRename]

@[simp]
theorem wordAlgRename_emptyWord {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    wordAlgRename e (emptyWord (ι := ι₁)) = emptyWord (ι := ι₂) := by
  simp [emptyWord_def]

private lemma forestAlgRename_plantLin {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (o : EdgeLabel) (k : SymFreq ι₁) (x : ForestAlg ι₁) :
    forestAlgRename e (plantLin o k x) =
      plantLin o (Finsupp.mapDomain e k) (forestAlgRename e x) := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | hsmul F c => simp

private lemma projA_forestAlgRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : ForestAlg ι₁) :
    projA (forestAlgRename e x) = forestAlgRename e (projA x) := by
  classical
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | hsmul F c =>
    rw [map_smul, map_smul, map_smul, map_smul, forestAlgRename_forestBasis, projA_forestBasis,
      projA_forestBasis]
    have hiff : (∃ T : DecTree ι₂, forestRename e F = {T} ∧ IsLetter T) ↔
        (∃ T : DecTree ι₁, F = {T} ∧ IsLetter T) := by
      constructor
      · rintro ⟨T, hT, hL⟩
        refine ⟨decTreeRename e.symm T, forestRename_injective e ?_, ?_⟩
        · rw [hT, forestRename_singleton, decTreeRename_apply_symm]
        · exact (isLetter_decTreeMapFreq_iff _ T).mpr hL
      · rintro ⟨T, rfl, hL⟩
        exact ⟨decTreeRename e T, forestRename_singleton e T,
          (isLetter_decTreeMapFreq_iff _ T).mpr hL⟩
    by_cases h : ∃ T : DecTree ι₁, F = {T} ∧ IsLetter T
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, forestAlgRename_forestBasis]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, map_zero]

private lemma tensorMap_forestAlgRename_mul {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (u v : ForestAlg ι₁ ⊗[ℂ] ForestAlg ι₁) :
    TensorProduct.map (forestAlgRename e) (forestAlgRename e) (u * v) =
      TensorProduct.map (forestAlgRename e) (forestAlgRename e) u *
        TensorProduct.map (forestAlgRename e) (forestAlgRename e) v := by
  refine TensorProduct.inductionOn u (fun a₁ b₁ ↦ ?_)
    (fun x y hx hy ↦ by rw [add_mul, map_add, map_add, add_mul, hx, hy])
  refine TensorProduct.inductionOn v (fun a₂ b₂ ↦ ?_)
    (fun x y hx hy ↦ by rw [mul_add, map_add, map_add, mul_add, hx, hy])
  simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, forestAlgRename_mul]

private lemma tensorMap_forestAlgRename_lTensor_plantLin {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (o : EdgeLabel) (k : SymFreq ι₁) (u : ForestAlg ι₁ ⊗[ℂ] ForestAlg ι₁) :
    TensorProduct.map (forestAlgRename e) (forestAlgRename e)
        (LinearMap.lTensor (ForestAlg ι₁) (plantLin o k) u) =
      LinearMap.lTensor (ForestAlg ι₂) (plantLin o (Finsupp.mapDomain e k))
        (TensorProduct.map (forestAlgRename e) (forestAlgRename e) u) := by
  refine TensorProduct.inductionOn u (fun a b ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
  simp [forestAlgRename_plantLin]

theorem deltaBCK_forestAlgRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : ForestAlg ι₁) :
    deltaBCK (forestAlgRename e x) =
      TensorProduct.map (forestAlgRename e) (forestAlgRename e) (deltaBCK x) := by
  have htree : ∀ T : DecTree ι₁,
      deltaBCK (treeBasis (decTreeRename e T)) =
        TensorProduct.map (forestAlgRename e) (forestAlgRename e) (deltaBCK (treeBasis T)) := by
    intro T
    induction T using DecTree.induction with
    | hplant o k F ih =>
      have hF : deltaBCK (forestBasis (forestRename e F)) =
          TensorProduct.map (forestAlgRename e) (forestAlgRename e)
            (deltaBCK (forestBasis F)) := by
        induction F using Multiset.induction_on with
        | empty => simp
        | cons c F' ihF =>
          rw [← Multiset.singleton_add, forestRename_add, forestRename_singleton,
            forestBasis_add, forestBasis_add, deltaBCK_mul, deltaBCK_mul,
            tensorMap_forestAlgRename_mul, ← treeBasis_def, ← treeBasis_def]
          exact congrArg₂ (· * ·) (ih c (Multiset.mem_cons_self c F'))
            (ihF fun y hy ↦ ih y (Multiset.mem_cons_of_mem hy))
      rcases o with ⟨ty, p⟩
      cases ty with
      | t1 =>
        rw [← plantT1_def, decTreeRename_plantT1, deltaBCK_plantT1, deltaBCK_plantT1,
          tensorMap_forestAlgRename_lTensor_plantLin, ← hF]
      | t2 =>
        rw [← plantT2_def, decTreeRename_plantT2, deltaBCK_plantT2, deltaBCK_plantT2, map_add,
          tensorMap_forestAlgRename_lTensor_plantLin, ← hF, TensorProduct.map_tmul,
          forestAlgRename_treeBasis, forestAlgRename_one, decTreeRename_plantT2]
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | hsmul F c =>
    rw [map_smul, map_smul, map_smul, map_smul, forestAlgRename_forestBasis]
    congr 1
    induction F using Multiset.induction_on with
    | empty => simp
    | cons T F' ihF =>
      rw [← Multiset.singleton_add, forestRename_add, forestRename_singleton,
        forestBasis_add, forestBasis_add, deltaBCK_mul, deltaBCK_mul,
        tensorMap_forestAlgRename_mul, ← treeBasis_def, ← treeBasis_def, htree T, ihF]

theorem graftAdj_forestAlgRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : ForestAlg ι₁) :
    graftAdj (forestAlgRename e x) =
      TensorProduct.map (forestAlgRename e) (forestAlgRename e) (graftAdj x) := by
  have htree : ∀ T : DecTree ι₁,
      graftAdj (treeBasis (decTreeRename e T)) =
        TensorProduct.map (forestAlgRename e) (forestAlgRename e) (graftAdj (treeBasis T)) := by
    intro T
    induction T using DecTree.induction with
    | hplant o k F ih =>
      have hF : graftAdj (forestBasis (forestRename e F)) =
          TensorProduct.map (forestAlgRename e) (forestAlgRename e)
            (graftAdj (forestBasis F)) := by
        induction F using Multiset.induction_on with
        | empty => simp
        | cons c F' ihF =>
          rw [← Multiset.singleton_add, forestRename_add, forestRename_singleton,
            forestBasis_add, forestBasis_add, graftAdj_mul, graftAdj_mul, map_add,
            tensorMap_forestAlgRename_mul, tensorMap_forestAlgRename_mul,
            TensorProduct.map_tmul, TensorProduct.map_tmul, forestAlgRename_one,
            forestAlgRename_forestBasis, forestAlgRename_forestBasis, forestRename_singleton,
            ← treeBasis_def, ← treeBasis_def]
          exact congrArg₂ (· + ·)
            (congrArg (· * _) (ih c (Multiset.mem_cons_self c F')))
            (congrArg (_ * ·) (ihF fun y hy ↦ ih y (Multiset.mem_cons_of_mem hy)))
      rcases o with ⟨ty, p⟩
      cases ty with
      | t1 =>
        rw [← plantT1_def, decTreeRename_plantT1, graftAdj_plantT1, graftAdj_plantT1,
          tensorMap_forestAlgRename_lTensor_plantLin, ← hF]
      | t2 =>
        rw [← plantT2_def, decTreeRename_plantT2, graftAdj_plantT2, graftAdj_plantT2, map_add,
          tensorMap_forestAlgRename_lTensor_plantLin, ← hF, TensorProduct.map_tmul,
          forestAlgRename_treeBasis, forestAlgRename_one, decTreeRename_plantT2]
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | hsmul F c =>
    rw [map_smul, map_smul, map_smul, map_smul, forestAlgRename_forestBasis]
    congr 1
    induction F using Multiset.induction_on with
    | empty => simp
    | cons T F' ihF =>
      rw [← Multiset.singleton_add, forestRename_add, forestRename_singleton,
        forestBasis_add, forestBasis_add, graftAdj_mul, graftAdj_mul, map_add,
        tensorMap_forestAlgRename_mul, tensorMap_forestAlgRename_mul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, forestAlgRename_one,
        forestAlgRename_forestBasis, forestAlgRename_forestBasis, forestRename_singleton,
        ← treeBasis_def, ← treeBasis_def, htree T, ihF]

theorem reducedDeltaBCK_forestAlgRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : ForestAlg ι₁) :
    reducedDeltaBCK (forestAlgRename e x) =
      TensorProduct.map (forestAlgRename e) (forestAlgRename e) (reducedDeltaBCK x) := by
  rw [reducedDeltaBCK_apply, reducedDeltaBCK_apply, map_sub, deltaBCK_forestAlgRename,
    TensorProduct.map_tmul, forestAlgRename_one]

private lemma concatLin_projA_rename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (u : ForestAlg ι₁ ⊗[ℂ] WordAlg ι₁) :
    concatLin (TensorProduct.map (forestAlgRename e) (wordAlgRename e)
        (LinearMap.rTensor (WordAlg ι₁) projA u)) =
      wordAlgRename e (concatLin (LinearMap.rTensor (WordAlg ι₁) projA u)) := by
  classical
  refine TensorProduct.inductionOn u (fun x y ↦ ?_)
    (fun a b ha hb ↦ by rw [map_add, map_add, map_add, map_add, map_add, ha, hb])
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add, hx₁, hx₂]
  | hsmul F c₁ =>
    induction y using wordAlg_induction_linear with
    | h0 => simp
    | hadd y₁ y₂ hy₁ hy₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, map_add, hy₁, hy₂]
    | hsmul w c₂ =>
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
        map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
        LinearMap.rTensor_tmul, projA_forestBasis]
      congr 1; congr 1
      by_cases h : ∃ T : DecTree ι₁, F = {T} ∧ IsLetter T
      · rcases h with ⟨T, rfl, hlet⟩
        have hex : ∃ T' : DecTree ι₁, ({T} : Forest ι₁) = {T'} ∧ IsLetter T' := ⟨T, rfl, hlet⟩
        rw [ite_eq_left hex, ← treeBasis_def, TensorProduct.map_tmul, forestAlgRename_treeBasis,
          wordAlgRename_wordBasis, concatLin_treeBasis, concatLin_treeBasis,
          prependWordAlg_wordBasis, prependWordAlg_wordBasis, wordAlgRename_wordBasis,
          wordRename_cons]
      · rw [ite_eq_right h, TensorProduct.zero_tmul, map_zero, map_zero, map_zero, map_zero]

theorem arboOrd_forestAlgRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (n : ℕ) (x : ForestAlg ι₁) :
    arboOrd n (forestAlgRename e x) = wordAlgRename e (arboOrd n x) := by
  classical
  induction n generalizing x with
  | zero =>
    induction x using forestAlg_induction_linear with
    | h0 => simp
    | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
    | hsmul F c =>
      rw [map_smul, map_smul, map_smul, map_smul, forestAlgRename_forestBasis,
        arboOrd_zero_forestBasis, arboOrd_zero_forestBasis]
      by_cases hF : F = 0
      · subst hF; simp
      · have hF' : forestRename e F ≠ 0 := by simpa [forestRename] using hF
        simp [hF, hF']
  | succ n ih =>
    rw [arboOrd_succ, arboOrd_succ, graftAdj_forestAlgRename]
    have hcomp :
        TensorProduct.map projA (arboOrd n) ∘ₗ
          TensorProduct.map (forestAlgRename e) (forestAlgRename e) =
        TensorProduct.map (forestAlgRename e) (wordAlgRename e) ∘ₗ
          LinearMap.rTensor (WordAlg ι₁) projA ∘ₗ
          LinearMap.lTensor (ForestAlg ι₁) (arboOrd n) := by
      rw [← TensorProduct.map_comp]
      change TensorProduct.map (projA ∘ₗ forestAlgRename e) (arboOrd n ∘ₗ forestAlgRename e) =
        TensorProduct.map (forestAlgRename e) (wordAlgRename e) ∘ₗ
          (TensorProduct.map projA LinearMap.id ∘ₗ TensorProduct.map LinearMap.id (arboOrd n))
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
      congr 1
      · exact LinearMap.ext fun y ↦ projA_forestAlgRename e y
      · exact LinearMap.ext fun y ↦ ih y
    have hfac :
        TensorProduct.map projA (arboOrd n) (graftAdj x) =
          LinearMap.rTensor (WordAlg ι₁) projA
            (LinearMap.lTensor (ForestAlg ι₁) (arboOrd n) (graftAdj x)) := by
      change TensorProduct.map projA (arboOrd n) (graftAdj x) =
        (TensorProduct.map projA LinearMap.id ∘ₗ TensorProduct.map LinearMap.id (arboOrd n))
          (graftAdj x)
      rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    have hstep := LinearMap.congr_fun hcomp (graftAdj x)
    simp only [LinearMap.comp_apply] at hstep
    rw [hstep, hfac, concatLin_projA_rename]

theorem arbo_forestAlgRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : ForestAlg ι₁) :
    arbo (forestAlgRename e x) = wordAlgRename e (arbo x) := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | hsmul F c =>
    rw [map_smul, map_smul, map_smul, map_smul, forestAlgRename_forestBasis, arbo_forestBasis,
      arbo_forestBasis, forestOrd_forestRename, ← forestAlgRename_forestBasis,
      arboOrd_forestAlgRename]

private lemma forestWordToFinsupp_map_rename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (u : ForestAlg ι₁ ⊗[ℂ] WordAlg ι₁) :
    forestWordToFinsupp (TensorProduct.map (forestAlgRename e) (wordAlgRename e) u) =
      Finsupp.mapDomain (Prod.map (forestRename e) (wordRename e)) (forestWordToFinsupp u) := by
  refine TensorProduct.inductionOn u (fun x y ↦ ?_)
    (fun a b ha hb ↦ by simp [map_add, Finsupp.mapDomain_add, ha, hb])
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, Finsupp.mapDomain_add, hx₁, hx₂]
  | hsmul F c₁ =>
    induction y using wordAlg_induction_linear with
    | h0 => simp
    | hadd y₁ y₂ hy₁ hy₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, Finsupp.mapDomain_add, hy₁, hy₂]
    | hsmul w c₂ =>
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
        map_smul, map_smul, map_smul, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
        TensorProduct.map_tmul, forestAlgRename_forestBasis, wordAlgRename_wordBasis,
        forestWordToFinsupp_tmul, forestWordToFinsupp_tmul, Finsupp.mapDomain_single]
      rfl

private lemma lTensor_arbo_reducedDeltaBCK_rename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (T : DecTree ι₁) :
    LinearMap.lTensor (ForestAlg ι₂) arbo (reducedDeltaBCK (treeBasis (decTreeRename e T))) =
      TensorProduct.map (forestAlgRename e) (wordAlgRename e)
        (LinearMap.lTensor (ForestAlg ι₁) arbo (reducedDeltaBCK (treeBasis T))) := by
  rw [← forestAlgRename_treeBasis, reducedDeltaBCK_forestAlgRename]
  have hcomp :
      LinearMap.lTensor (ForestAlg ι₂) arbo ∘ₗ
        TensorProduct.map (forestAlgRename e) (forestAlgRename e) =
      TensorProduct.map (forestAlgRename e) (wordAlgRename e) ∘ₗ
        LinearMap.lTensor (ForestAlg ι₁) arbo := by
    change TensorProduct.map LinearMap.id arbo ∘ₗ _ = _ ∘ₗ TensorProduct.map LinearMap.id arbo
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
    congr 1
    exact LinearMap.ext fun y ↦ arbo_forestAlgRename e y
  exact LinearMap.congr_fun hcomp (reducedDeltaBCK (treeBasis T))

private lemma lTensor_arboOrd_deltaBCK_rename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (p : ℕ) (T : DecTree ι₁) :
    LinearMap.lTensor (ForestAlg ι₂) (arboOrd p) (deltaBCK (treeBasis (decTreeRename e T))) =
      TensorProduct.map (forestAlgRename e) (wordAlgRename e)
        (LinearMap.lTensor (ForestAlg ι₁) (arboOrd p) (deltaBCK (treeBasis T))) := by
  rw [← forestAlgRename_treeBasis, deltaBCK_forestAlgRename]
  have hcomp :
      LinearMap.lTensor (ForestAlg ι₂) (arboOrd p) ∘ₗ
        TensorProduct.map (forestAlgRename e) (forestAlgRename e) =
      TensorProduct.map (forestAlgRename e) (wordAlgRename e) ∘ₗ
        LinearMap.lTensor (ForestAlg ι₁) (arboOrd p) := by
    change TensorProduct.map LinearMap.id (arboOrd p) ∘ₗ _ =
      _ ∘ₗ TensorProduct.map LinearMap.id (arboOrd p)
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
    congr 1
    exact LinearMap.ext fun y ↦ arboOrd_forestAlgRename e p y
  exact LinearMap.congr_fun hcomp (deltaBCK (treeBasis T))

/-! ### 3. Transport of normal-form characters, `approxTreeOscExp`, and `localErrConst` -/

private lemma psiStepFactor_wordRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {domSplit₁ lowSplit₁ : Word ι₁ → List ℕ → ℝ}
    {domSplit₂ lowSplit₂ : Word ι₂ → List ℕ → ℝ}
    {μ₁ : EdgeParity → SymFreq ι₁ → ℂ} {μ₂ : EdgeParity → SymFreq ι₂ → ℂ}
    (hdom : ∀ w ms, domSplit₂ (wordRename e w) ms = domSplit₁ w ms)
    (hlow : ∀ w ms, lowSplit₂ (wordRename e w) ms = lowSplit₁ w ms)
    (hμ : ∀ p ℓ, μ₂ p (Finsupp.mapDomain e ℓ) = μ₁ p ℓ)
    (T : DecTree ι₁) (w : Word ι₁) (m : ℕ) (ms : List ℕ) (p : ℕ) (q : ℤ) :
    psiStepFactor domSplit₂ lowSplit₂ μ₂ (decTreeRename e T) (wordRename e w) m ms p q =
      psiStepFactor domSplit₁ lowSplit₁ μ₁ T w m ms p q := by
  have hd : domSplit₂ (decTreeRename e T :: wordRename e w) (m :: ms) =
      domSplit₁ (T :: w) (m :: ms) := by rw [← wordRename_cons, hdom]
  have hl : lowSplit₂ (decTreeRename e T :: wordRename e w) (m :: ms) =
      lowSplit₁ (T :: w) (m :: ms) := by rw [← wordRename_cons, hlow]
  by_cases h0 : domSplit₁ (T :: w) (m :: ms) = 0
  · rw [psiStepFactor_of_dom_eq_zero domSplit₂ lowSplit₂ μ₂ (hd.trans h0),
      psiStepFactor_of_dom_eq_zero domSplit₁ lowSplit₁ μ₁ h0,
      decTreeRename_rootLabel, decTreeRename_rootFreq, hμ, hl]
  · rw [psiStepFactor_of_dom_ne_zero domSplit₂ lowSplit₂ μ₂ (hd.symm ▸ h0),
      psiStepFactor_of_dom_ne_zero domSplit₁ lowSplit₁ μ₁ h0,
      decTreeRename_rootLabel, decTreeRename_rootFreq, hμ, hd, hl]

private lemma psiState_wordRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {domSplit₁ lowSplit₁ : Word ι₁ → List ℕ → ℝ}
    {domSplit₂ lowSplit₂ : Word ι₂ → List ℕ → ℝ}
    {μ₁ : EdgeParity → SymFreq ι₁ → ℂ} {μ₂ : EdgeParity → SymFreq ι₂ → ℂ}
    (hdom : ∀ w ms, domSplit₂ (wordRename e w) ms = domSplit₁ w ms)
    (hlow : ∀ w ms, lowSplit₂ (wordRename e w) ms = lowSplit₁ w ms)
    (hμ : ∀ p ℓ, μ₂ p (Finsupp.mapDomain e ℓ) = μ₁ p ℓ)
    (r : ℕ) (w : Word ι₁) :
    psiState domSplit₂ lowSplit₂ μ₂ r (wordRename e w) =
      psiState domSplit₁ lowSplit₁ μ₁ r w := by
  classical
  induction w with
  | nil => simp
  | cons T w ih =>
    rw [wordRename_cons, psiState_cons, psiState_cons, ih]
    refine Finsupp.sum_congr fun p hp ↦ ?_
    have hle : p.1 ≤ r + w.length := (psiState_support_invariants domSplit₁ lowSplit₁ μ₁ r w hp).1
    have hle2 : p.1 ≤ r + (wordRename e w).length := by rwa [wordRename_length]
    rw [psiStepBasis_of_le domSplit₂ lowSplit₂ μ₂ hle2,
      psiStepBasis_of_le domSplit₁ lowSplit₁ μ₁ hle, wordRename_length]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← wordRename_cons, hdom]
    split_ifs
    · rw [psiStepFactor_wordRename e hdom hlow hμ]
    · exact Finset.sum_congr rfl fun q _ ↦ by rw [psiStepFactor_wordRename e hdom hlow hμ]

private lemma psiExpPoly_wordRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {domSplit₁ lowSplit₁ : Word ι₁ → List ℕ → ℝ}
    {domSplit₂ lowSplit₂ : Word ι₂ → List ℕ → ℝ}
    {μ₁ : EdgeParity → SymFreq ι₁ → ℂ} {μ₂ : EdgeParity → SymFreq ι₂ → ℂ}
    (hdom : ∀ w ms, domSplit₂ (wordRename e w) ms = domSplit₁ w ms)
    (hlow : ∀ w ms, lowSplit₂ (wordRename e w) ms = lowSplit₁ w ms)
    (hμ : ∀ p ℓ, μ₂ p (Finsupp.mapDomain e ℓ) = μ₁ p ℓ)
    (r m : ℕ) (a : Bool) (w : Word ι₁) :
    psiExpPoly domSplit₂ lowSplit₂ μ₂ r m a (wordRename e w) =
      psiExpPoly domSplit₁ lowSplit₁ μ₁ r m a w := by
  by_cases hw : w = []
  · subst hw; simp
  · have hw' : wordRename e w ≠ [] := by simpa [wordRename] using hw
    rw [psiExpPoly_def, ite_eq_right hw', psiExpPoly_def, ite_eq_right hw,
      psiState_wordRename e hdom hlow hμ]
    set st := psiState domSplit₁ lowSplit₁ μ₁ r w
    have hst : st = ∑ p ∈ st.support, Finsupp.single p (st p) := by
      conv_lhs => rw [← Finsupp.sum_single st]
      rfl
    conv_lhs => rw [hst]
    conv_rhs => rw [hst]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨k, ms⟩
    rw [psiStateToExpPoly_single, psiStateToExpPoly_single, hdom]

private lemma psiExpPolyLin_wordAlgRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {domSplit₁ lowSplit₁ : Word ι₁ → List ℕ → ℝ}
    {domSplit₂ lowSplit₂ : Word ι₂ → List ℕ → ℝ}
    {μ₁ : EdgeParity → SymFreq ι₁ → ℂ} {μ₂ : EdgeParity → SymFreq ι₂ → ℂ}
    (hdom : ∀ w ms, domSplit₂ (wordRename e w) ms = domSplit₁ w ms)
    (hlow : ∀ w ms, lowSplit₂ (wordRename e w) ms = lowSplit₁ w ms)
    (hμ : ∀ p ℓ, μ₂ p (Finsupp.mapDomain e ℓ) = μ₁ p ℓ)
    (r m : ℕ) (a : Bool) (x : WordAlg ι₁) :
    psiExpPolyLin domSplit₂ lowSplit₂ μ₂ r m a (wordAlgRename e x) =
      psiExpPolyLin domSplit₁ lowSplit₁ μ₁ r m a x := by
  induction x using wordAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | hsmul w c => simp [psiExpPoly_wordRename e hdom hlow hμ]

private lemma psiValCoeffBound_wordRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {domSplit₁ lowSplit₁ : Word ι₁ → List ℕ → ℝ}
    {domSplit₂ lowSplit₂ : Word ι₂ → List ℕ → ℝ}
    {μ₁ : EdgeParity → SymFreq ι₁ → ℂ} {μ₂ : EdgeParity → SymFreq ι₂ → ℂ}
    (hdom : ∀ w ms, domSplit₂ (wordRename e w) ms = domSplit₁ w ms)
    (hlow : ∀ w ms, lowSplit₂ (wordRename e w) ms = lowSplit₁ w ms)
    (hμ : ∀ p ℓ, μ₂ p (Finsupp.mapDomain e ℓ) = μ₁ p ℓ)
    (r m : ℕ) (w : Word ι₁) :
    psiValCoeffBound domSplit₂ lowSplit₂ μ₂ r m (wordRename e w) =
      psiValCoeffBound domSplit₁ lowSplit₁ μ₁ r m w := by
  classical
  have hvalid : ∀ w : Word ι₁,
      validTrajs domSplit₂ r (wordRename e w) = validTrajs domSplit₁ r w := fun w ↦ by
    induction w with
    | nil => simp
    | cons T w ih =>
      rw [wordRename_cons, validTrajs_cons, validTrajs_cons, ih, wordRename_length]
      refine Finset.biUnion_congr rfl fun pq _ ↦ Finset.biUnion_congr rfl fun p _ ↦ ?_
      rw [← wordRename_cons, hdom]
  have hprod : ∀ (w : Word ι₁) (ps : List ℕ) (qs : List ℤ),
      ps.length = w.length → qs.length = w.length →
      trajProd domSplit₂ lowSplit₂ μ₂ (wordRename e w) ps qs =
        trajProd domSplit₁ lowSplit₁ μ₁ w ps qs := fun w ↦ by
    induction w with
    | nil => intros; simp
    | cons T w ih =>
      intro ps qs hps hqs
      cases ps with
      | nil => simp at hps
      | cons p ps' =>
        cases qs with
        | nil => simp at hqs
        | cons q qs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hps hqs
          rw [wordRename_cons, trajProd_cons, trajProd_cons, ih ps' qs' hps hqs,
            psiStepFactor_wordRename e hdom hlow hμ]
  by_cases hw : w = []
  · subst hw; simp [psiValCoeffBound_def]
  · have hw' : wordRename e w ≠ [] := by simpa [wordRename] using hw
    rw [psiValCoeffBound_def, ite_eq_right hw', psiValCoeffBound_def, ite_eq_right hw, hvalid]
    congr 1
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hinv := validTrajs_invariants domSplit₁ r w (Finset.mem_filter.mp hpq).1
    rw [hprod w pq.1 pq.2 hinv.1 hinv.2.1]

private lemma psiRemBoundWord_wordRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {domSplit₁ lowSplit₁ : Word ι₁ → List ℕ → ℝ}
    {domSplit₂ lowSplit₂ : Word ι₂ → List ℕ → ℝ}
    {μ₁ : EdgeParity → SymFreq ι₁ → ℂ} {μ₂ : EdgeParity → SymFreq ι₂ → ℂ}
    (hdom : ∀ w ms, domSplit₂ (wordRename e w) ms = domSplit₁ w ms)
    (hlow : ∀ w ms, lowSplit₂ (wordRename e w) ms = lowSplit₁ w ms)
    (hμ : ∀ p ℓ, μ₂ p (Finsupp.mapDomain e ℓ) = μ₁ p ℓ)
    (r : ℕ) (w : Word ι₁) :
    psiRemBoundWord domSplit₂ lowSplit₂ μ₂ r (wordRename e w) =
      psiRemBoundWord domSplit₁ lowSplit₁ μ₁ r w := by
  cases w with
  | nil => simp
  | cons T w' =>
    rw [wordRename_cons, psiRemBoundWord_cons, psiRemBoundWord_cons, psiRemBound_def,
      psiRemBound_def, psiState_wordRename e hdom hlow hμ]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [decTreeRename_rootLabel, decTreeRename_rootFreq, hμ, wordRename_length,
      ← wordRename_cons, hlow]

private lemma taylorPhiStepRemBound_decTreeRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {domSplit₁ lowSplit₁ : Word ι₁ → List ℕ → ℝ}
    {domSplit₂ lowSplit₂ : Word ι₂ → List ℕ → ℝ}
    {μ₁ : EdgeParity → SymFreq ι₁ → ℂ} {μ₂ : EdgeParity → SymFreq ι₂ → ℂ}
    (hdom : ∀ w ms, domSplit₂ (wordRename e w) ms = domSplit₁ w ms)
    (hlow : ∀ w ms, lowSplit₂ (wordRename e w) ms = lowSplit₁ w ms)
    (hμ : ∀ p ℓ, μ₂ p (Finsupp.mapDomain e ℓ) = μ₁ p ℓ)
    (r p : ℕ) (T : DecTree ι₁) :
    taylorPhiStepRemBound domSplit₂ lowSplit₂ μ₂ r p (decTreeRename e T) =
      taylorPhiStepRemBound domSplit₁ lowSplit₁ μ₁ r p T := by
  rw [taylorPhiStepRemBound_def, taylorPhiStepRemBound_def, lTensor_arboOrd_deltaBCK_rename,
    forestWordToFinsupp_map_rename,
    Finsupp.sum_mapDomain_index_inj
      (Prod.map_injective.mpr ⟨forestRename_injective e, wordRename_injective e⟩)]
  refine Finsupp.sum_congr fun q _ ↦ ?_
  rcases q with ⟨F, w⟩
  have hD : forestDAlpha μ₂ (forestRename e F) = forestDAlpha μ₁ F := by
    rw [forestDAlpha_def, forestDAlpha_def, forestRename_def, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun U _ ↦ ?_)
    rw [Function.comp_apply, decTreeRename_def, treeDAlpha_decTreeMapFreq]
    have hμ' : (fun p ℓ ↦ μ₂ p (Finsupp.mapDomain e ℓ)) = μ₁ := by ext a b; exact hμ a b
    rw [hμ']
  simp only [Prod.map_apply, hD, psiRemBoundWord_wordRename e hdom hlow hμ]

/-- Index-bijection transport for `approxTreeOscExp`. -/
theorem approxTreeOscExp_decTreeRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {ω₁ : EdgeLabel → SymFreq ι₁ → ℝ} {ω₂ : EdgeLabel → SymFreq ι₂ → ℝ}
    {domSplit₁ lowSplit₁ : ℕ → Word ι₁ → List ℕ → ℝ}
    {domSplit₂ lowSplit₂ : ℕ → Word ι₂ → List ℕ → ℝ}
    {μ₁ : EdgeParity → SymFreq ι₁ → ℂ} {μ₂ : EdgeParity → SymFreq ι₂ → ℂ}
    (hω : ∀ o ℓ, ω₂ o (Finsupp.mapDomain e ℓ) = ω₁ o ℓ)
    (hdom : ∀ r' w ms, domSplit₂ r' (wordRename e w) ms = domSplit₁ r' w ms)
    (hlow : ∀ r' w ms, lowSplit₂ r' (wordRename e w) ms = lowSplit₁ r' w ms)
    (hμ : ∀ p ℓ, μ₂ p (Finsupp.mapDomain e ℓ) = μ₁ p ℓ)
    (r : ℕ) (T : DecTree ι₁) :
    approxTreeOscExp ω₂ domSplit₂ lowSplit₂ μ₂ r (decTreeRename e T) =
      approxTreeOscExp ω₁ domSplit₁ lowSplit₁ μ₁ r T := by
  have aux : ∀ n (T : DecTree ι₁) (r : ℕ), T.size ≤ n →
      approxTreeOscExp ω₂ domSplit₂ lowSplit₂ μ₂ r (decTreeRename e T) =
        approxTreeOscExp ω₁ domSplit₁ lowSplit₁ μ₁ r T := fun n ↦ by
    induction n with
    | zero =>
      intro T _ hsz
      have : 0 < T.size := by rw [← DecTree.plant_eta T, DecTree.size_plant]; omega
      omega
    | succ n ih =>
      intro T r hsz
      cases hty : T.rootLabel.1 with
      | t1 =>
        have hT := eq_plantT1 hty
        have hT2 : decTreeRename e T =
            plantT1 T.rootLabel.2 (Finsupp.mapDomain e T.rootFreq) (forestRename e T.children) := by
          conv_lhs => rw [hT, decTreeRename_plantT1]
        rw [hT2, approxTreeOscExp_plantT1, hω]
        conv_rhs => rw [hT, approxTreeOscExp_plantT1]
        congr 1
        rw [approxForestOscExp_def, approxForestOscExp_def, forestRename_def, Multiset.map_map]
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun c hc ↦ ?_)
        exact ih c r (by have := DecTree.size_lt_of_mem_children hc; omega)
      | t2 =>
        have hty2 : (decTreeRename e T).rootLabel.1 = .t2 := by
          rw [decTreeRename_rootLabel, hty]
        have hord_eq : treeOrd (decTreeRename e T) = treeOrd T := treeOrd_decTreeRename e T
        by_cases hord : treeOrd T ≤ r
        · have hord2 : treeOrd (decTreeRename e T) ≤ r := hord_eq ▸ hord
          rw [approxTreeOscExp_t2_eq ω₂ domSplit₂ lowSplit₂ μ₂ hty2 hord2,
            approxTreeOscExp_t2_eq ω₁ domSplit₁ lowSplit₁ μ₁ hty hord, hord_eq]
          have harbo : arbo (treeBasis (decTreeRename e T)) =
              wordAlgRename e (arbo (treeBasis T)) := by
            rw [← forestAlgRename_treeBasis, arbo_forestAlgRename]
          rw [harbo, psiExpPolyLin_wordAlgRename e (hdom _) (hlow _) hμ,
            psiExpPolyLin_wordAlgRename e (hdom _) (hlow _) hμ]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [evalForestWordExpPoly_eq_sum, evalForestWordExpPoly_eq_sum,
            lTensor_arbo_reducedDeltaBCK_rename, forestWordToFinsupp_map_rename,
            Finsupp.sum_mapDomain_index_inj
              (Prod.map_injective.mpr ⟨forestRename_injective e, wordRename_injective e⟩)]
          refine Finsupp.sum_congr fun q hq ↦ ?_
          rcases q with ⟨F, w⟩
          simp only [Prod.map_apply, liftForestLin_forestBasis, psiExpPolyLin_wordBasis]
          rw [psiExpPoly_wordRename e (hdom _) (hlow _) hμ]
          have hqsz := reducedDeltaBCK_t2_support_size_lt hty hq
          have hF : approxForestOscExp ω₂ domSplit₂ lowSplit₂ μ₂ (r - m) (forestRename e F) =
              approxForestOscExp ω₁ domSplit₁ lowSplit₁ μ₁ (r - m) F := by
            rw [approxForestOscExp_def, approxForestOscExp_def, forestRename_def, Multiset.map_map]
            refine congrArg Multiset.prod (Multiset.map_congr rfl fun U hU ↦ ?_)
            exact ih U (r - m) (by have := hqsz U hU; omega)
          rw [hF]
        · have hlt : r < treeOrd T := by omega
          rw [approxTreeOscExp_t2_of_lt ω₂ domSplit₂ lowSplit₂ μ₂ hty2 (hord_eq ▸ hlt),
            approxTreeOscExp_t2_of_lt ω₁ domSplit₁ lowSplit₁ μ₁ hty hlt]
  exact aux T.size T r le_rfl

private lemma multiset_map_erase_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s : Multiset α) (a : α) :
    (s.map f).erase (f a) = (s.erase a).map f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    rw [Multiset.map_cons]
    by_cases hax : a = x
    · subst hax
      rw [Multiset.erase_cons_head, Multiset.erase_cons_head]
    · have hxa : x ≠ a := Ne.symm hax
      have hfx : f x ≠ f a := fun h ↦ hxa (hf h)
      rw [Multiset.erase_cons_tail _ hfx, Multiset.erase_cons_tail _ hxa, Multiset.map_cons, ih]

/-- Index-bijection transport for `localErrConst`. -/
theorem localErrConst_decTreeRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {ω₁ : EdgeLabel → SymFreq ι₁ → ℝ} {ω₂ : EdgeLabel → SymFreq ι₂ → ℝ}
    {domSplit₁ lowSplit₁ : ℕ → Word ι₁ → List ℕ → ℝ}
    {domSplit₂ lowSplit₂ : ℕ → Word ι₂ → List ℕ → ℝ}
    {μ₁ : EdgeParity → SymFreq ι₁ → ℂ} {μ₂ : EdgeParity → SymFreq ι₂ → ℂ}
    (hω : ∀ o ℓ, ω₂ o (Finsupp.mapDomain e ℓ) = ω₁ o ℓ)
    (hdom : ∀ r' w ms, domSplit₂ r' (wordRename e w) ms = domSplit₁ r' w ms)
    (hlow : ∀ r' w ms, lowSplit₂ r' (wordRename e w) ms = lowSplit₁ r' w ms)
    (hμ : ∀ p ℓ, μ₂ p (Finsupp.mapDomain e ℓ) = μ₁ p ℓ)
    (Tmax : ℝ) (r : ℕ) (T : DecTree ι₁) :
    localErrConst ω₂ domSplit₂ lowSplit₂ μ₂ Tmax r (decTreeRename e T) =
      localErrConst ω₁ domSplit₁ lowSplit₁ μ₁ Tmax r T := by
  classical
  have hD : ∀ U : DecTree ι₁, treeDAlpha μ₂ (decTreeRename e U) = treeDAlpha μ₁ U := fun U ↦ by
    rw [decTreeRename_def, treeDAlpha_decTreeMapFreq]
    have hμ' : (fun p ℓ ↦ μ₂ p (Finsupp.mapDomain e ℓ)) = μ₁ := by ext a b; exact hμ a b
    rw [hμ']
  have hamp : ∀ r' (U : DecTree ι₁),
      treeAmpBound ω₂ domSplit₂ lowSplit₂ μ₂ Tmax r' (decTreeRename e U) =
        treeAmpBound ω₁ domSplit₁ lowSplit₁ μ₁ Tmax r' U := fun r' U ↦ by
    rw [treeAmpBound_def, treeAmpBound_def, treeOrd_decTreeRename, hD,
      approxTreeOscExp_decTreeRename e hω hdom hlow hμ]
  have aux : ∀ n (T : DecTree ι₁) (r : ℕ), T.size ≤ n →
      localErrConst ω₂ domSplit₂ lowSplit₂ μ₂ Tmax r (decTreeRename e T) =
        localErrConst ω₁ domSplit₁ lowSplit₁ μ₁ Tmax r T := fun n ↦ by
    induction n with
    | zero =>
      intro T _ hsz
      have : 0 < T.size := by rw [← DecTree.plant_eta T, DecTree.size_plant]; omega
      omega
    | succ n ih =>
      intro T r hsz
      have hF : ∀ (F : Forest ι₁) (r' : ℕ), (∀ U ∈ F, U.size < T.size) →
          localErrConstForest ω₂ domSplit₂ lowSplit₂ μ₂ Tmax r' (forestRename e F) =
            localErrConstForest ω₁ domSplit₁ lowSplit₁ μ₁ Tmax r' F := fun F r' hFsz ↦ by
        rw [localErrConstForest_def, localErrConstForest_def, forestRename_def, Multiset.map_map]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun U hU ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [ih U r' (by have := hFsz U hU; omega),
          multiset_map_erase_of_inj (decTreeRename_injective e), Multiset.map_map]
        congr 2
        exact Multiset.map_congr rfl fun V _ ↦ hamp r' V
      cases hty : T.rootLabel.1 with
      | t1 =>
        have hT := eq_plantT1 hty
        have hT2 : decTreeRename e T =
            plantT1 T.rootLabel.2 (Finsupp.mapDomain e T.rootFreq) (forestRename e T.children) := by
          conv_lhs => rw [hT, decTreeRename_plantT1]
        rw [hT2, localErrConst_plantT1]
        conv_rhs => rw [hT, localErrConst_plantT1]
        exact hF T.children r fun c hc ↦ DecTree.size_lt_of_mem_children hc
      | t2 =>
        have hty2 : (decTreeRename e T).rootLabel.1 = .t2 := by
          rw [decTreeRename_rootLabel, hty]
        have hord_eq : treeOrd (decTreeRename e T) = treeOrd T := treeOrd_decTreeRename e T
        by_cases hord : treeOrd T ≤ r
        · have hord2 : treeOrd (decTreeRename e T) ≤ r := hord_eq ▸ hord
          rw [localErrConst_t2_eq ω₂ domSplit₂ lowSplit₂ μ₂ Tmax hty2 hord2,
            localErrConst_t2_eq ω₁ domSplit₁ lowSplit₁ μ₁ Tmax hty hord, hord_eq]
          congr 1
          · exact Finset.sum_congr rfl fun p _ ↦
              taylorPhiStepRemBound_decTreeRename e (hdom _) (hlow _) hμ _ p T
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [lTensor_arbo_reducedDeltaBCK_rename, forestWordToFinsupp_map_rename,
              Finsupp.sum_mapDomain_index_inj
                (Prod.map_injective.mpr ⟨forestRename_injective e, wordRename_injective e⟩)]
            refine Finsupp.sum_congr fun q hq ↦ ?_
            rcases q with ⟨F, w⟩
            have hqsz := reducedDeltaBCK_t2_support_size_lt hty hq
            have hFA : approxForestOscExp ω₂ domSplit₂ lowSplit₂ μ₂ (r - m) (forestRename e F) =
                approxForestOscExp ω₁ domSplit₁ lowSplit₁ μ₁ (r - m) F := by
              rw [approxForestOscExp_def, approxForestOscExp_def, forestRename_def,
                Multiset.map_map]
              exact congrArg Multiset.prod (Multiset.map_congr rfl fun U _ ↦
                approxTreeOscExp_decTreeRename e hω hdom hlow hμ (r - m) U)
            simp only [Prod.map_apply]
            rw [hF F (r - m) hqsz, hFA, psiValCoeffBound_wordRename e (hdom _) (hlow _) hμ]
        · have hlt : r < treeOrd T := by omega
          rw [localErrConst_t2_of_lt ω₂ domSplit₂ lowSplit₂ μ₂ Tmax hty2 (hord_eq ▸ hlt),
            localErrConst_t2_of_lt ω₁ domSplit₁ lowSplit₁ μ₁ Tmax hty hlt, hord_eq, hD]
  exact aux T.size T r le_rfl

/-! ### 4. Dispersion-symbol edge phases and adaptive splitting equivariance -/

/-- Concrete Fourier edge phase $\omega : \mathrm{EdgeLabel} \to \mathbb{Z}^d \to \mathbb{R}$
attached to a polynomial dispersion symbol $L$:
$\omega((\mathfrak{t}_1, p), k) = -(-1)^p \mathcal{L}((-1)^p k)$ and
$\omega((\mathfrak{t}_2, p), k) = (-1)^p \mathcal{L}((-1)^p k)$. -/
noncomputable def dispEdgePhase {d σ : ℕ} (L : DispersionSymbol d σ) :
    EdgeLabel → (Fin d → ℤ) → ℝ
  | (.t1, p), k => -(p.sign : ℝ) * L.evalVec (p.sign • k)
  | (.t2, p), k => (p.sign : ℝ) * L.evalVec (p.sign • k)

theorem dispEdgePhase_t1 {d σ : ℕ} (L : DispersionSymbol d σ) (p : EdgeParity) (k : Fin d → ℤ) :
    dispEdgePhase L (.t1, p) k = -(p.sign : ℝ) * L.evalVec (p.sign • k) := by rfl

theorem dispEdgePhase_t2 {d σ : ℕ} (L : DispersionSymbol d σ) (p : EdgeParity) (k : Fin d → ℤ) :
    dispEdgePhase L (.t2, p) k = (p.sign : ℝ) * L.evalVec (p.sign • k) := by rfl

/-- Evaluating `edgePoly (dispBasePoly L) o ℓ` at `κ` equals
`dispEdgePhase L o (evalSymFreq κ ℓ)`. -/
@[simp]
theorem evalFreqPoly_edgePoly_dispBasePoly {ι : Type*} {d σ : ℕ} (L : DispersionSymbol d σ)
    (κ : ι → Fin d → ℤ) (o : EdgeLabel) (ℓ : SymFreq ι) :
    evalFreqPoly κ (edgePoly (dispBasePoly L) o ℓ) = dispEdgePhase L o (evalSymFreq κ ℓ) := by
  rcases o with ⟨ty, p⟩
  have hsmul : evalSymFreq κ (p.sign • ℓ) = p.sign • evalSymFreq κ ℓ := by
    ext r
    simp only [evalSymFreq_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum, mul_assoc]
  cases ty <;>
    simp [edgePoly_def, dispEdgePhase, evalFreqPoly_evalSym, hsmul]

/-- The 1D NLS dispersion symbol `nlsDispersion 1` induces the exact phase `duhamelNlsPhase`. -/
theorem dispEdgePhase_nlsDispersion :
    dispEdgePhase (nlsDispersion 1) = duhamelNlsPhase := by
  ext o k
  rcases o with ⟨ty, p⟩
  cases ty <;> cases p <;>
    simp [dispEdgePhase, duhamelNlsPhase_t1_pos, duhamelNlsPhase_t1_conj,
      duhamelNlsPhase_t2_pos, duhamelNlsPhase_t2_conj, freqVecPow_def,
      EdgeParity.sign_pos, EdgeParity.sign_conj]

theorem evalSymFreq_mapDomain {ι₁ ι₂ : Type*} {d : ℕ} (f : ι₁ → ι₂) (κ : ι₂ → Fin d → ℤ)
    (ℓ : SymFreq ι₁) :
    evalSymFreq κ (Finsupp.mapDomain f ℓ) = evalSymFreq (κ ∘ f) ℓ := by
  ext r
  simp only [evalSymFreq_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  rfl

private lemma evalFreqPoly_rename_equiv {ι₁ ι₂ : Type*} {d : ℕ} (e : ι₁ ≃ ι₂)
    (κ : ι₂ → Fin d → ℤ) (Q : FreqPoly ι₁ d) :
    evalFreqPoly κ (MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) Q) =
      evalFreqPoly (κ ∘ e) Q := by
  have hcomp :
      (evalFreqPoly κ).comp (MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d)))) =
        evalFreqPoly (κ ∘ e) := by
    ext ⟨i, r⟩; simp
  exact AlgHom.congr_fun hcomp Q

private lemma rename_equiv_symFreqCoord {ι₁ ι₂ : Type*} {d : ℕ} (e : ι₁ ≃ ι₂)
    (ℓ : SymFreq ι₁) (r : Fin d) :
    MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) (symFreqCoord d ℓ r) =
      symFreqCoord d (Finsupp.mapDomain e ℓ) r := by
  classical
  simp only [symFreqCoord_def]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul, map_add]),
    Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]; rfl

/-- Index-bijection equivariance of `DispersionSymbol.evalSym`. -/
theorem rename_equiv_evalSym {ι₁ ι₂ : Type*} {d σ : ℕ} (e : ι₁ ≃ ι₂)
    (L : DispersionSymbol d σ) (ℓ : SymFreq ι₁) :
    MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) (L.evalSym ℓ) =
      L.evalSym (Finsupp.mapDomain e ℓ) := by
  rw [DispersionSymbol.evalSym_def, DispersionSymbol.evalSym_def]
  have hcomp :
      (MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d)))).comp
          (MvPolynomial.aeval (symFreqCoord d ℓ)) =
        MvPolynomial.aeval (symFreqCoord d (Finsupp.mapDomain e ℓ)) := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact rename_equiv_symFreqCoord e ℓ r
  exact AlgHom.congr_fun hcomp L.toMvPoly

/-- Index-bijection equivariance of `treePhase (dispBasePoly L)`. -/
theorem rename_equiv_treePhase_dispBasePoly {ι₁ ι₂ : Type*} {d σ : ℕ} (e : ι₁ ≃ ι₂)
    (L : DispersionSymbol d σ) (T : DecTree ι₁) :
    MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d)))
        (treePhase (dispBasePoly L) T) =
      treePhase (dispBasePoly L) (decTreeRename e T) := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [decTreeRename_plant, treePhase_plant, treePhase_plant, map_add, forestPhase_def,
      forestPhase_def, forestRename_def, Multiset.map_map, map_multiset_sum, Multiset.map_map]
    congr 1
    · rcases o with ⟨ty, p⟩
      have hsmul : Finsupp.mapDomain e (p.sign • k) = p.sign • Finsupp.mapDomain e k :=
        map_zsmul (Finsupp.mapDomain.addMonoidHom e) p.sign k
      cases ty with
      | t1 =>
        rw [edgePoly_def, edgePoly_def, dispBasePoly_t1, dispBasePoly_t1, map_mul,
          MvPolynomial.rename_C, map_neg, rename_equiv_evalSym, hsmul]
      | t2 =>
        rw [edgePoly_def, edgePoly_def, dispBasePoly_t2, dispBasePoly_t2, map_mul,
          MvPolynomial.rename_C, rename_equiv_evalSym, hsmul]
    · exact congrArg Multiset.sum (Multiset.map_congr rfl fun c hc ↦ ih c hc)

private lemma wordPrefix_wordRename {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (j : ℕ) (w : Word ι₁) :
    wordPrefix j (wordRename e w) = wordRename e (wordPrefix j w) := by
  simp [wordPrefix_def, wordRename]

/-- Index-bijection equivariance of `adaptWordDom` on `treePhase (dispBasePoly L)`. -/
theorem adaptWordDom_wordRename {ι₁ ι₂ : Type*} {d σ : ℕ} (e : ι₁ ≃ ι₂)
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (L : DispersionSymbol d σ) (w : Word ι₁) (ms : List ℕ) :
    adaptWordDom n r αOrd (treePhase (dispBasePoly L)) (wordRename e w) ms =
      MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d)))
        (adaptWordDom n r αOrd (treePhase (dispBasePoly L)) w ms) := by
  classical
  have aux : ∀ len (w : Word ι₁) (ms : List ℕ), w.length ≤ len →
      adaptWordDom n r αOrd (treePhase (dispBasePoly L)) (wordRename e w) ms =
        MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d)))
          (adaptWordDom n r αOrd (treePhase (dispBasePoly L)) w ms) := fun len ↦ by
    induction len with
    | zero =>
      intro w ms hlen
      cases w with
      | nil => simp
      | cons _ _ => simp at hlen
    | succ len ih =>
      intro w ms hlen
      cases w with
      | nil => simp
      | cons T w' =>
        simp only [List.length_cons] at hlen
        rw [wordRename_cons, adaptWordDom_cons, adaptWordDom_cons]
        have hcand :
            treePhase (dispBasePoly L) (decTreeRename e T) +
                adaptWordDom n r αOrd (treePhase (dispBasePoly L)) (wordRename e w') ms.tail =
              MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d)))
                (treePhase (dispBasePoly L) T +
                  adaptWordDom n r αOrd (treePhase (dispBasePoly L)) w' ms.tail) := by
          rw [map_add, rename_equiv_treePhase_dispBasePoly, ih w' ms.tail (by omega)]
        have hcond :
            adaptSplitCond n r αOrd (treePhase (dispBasePoly L))
                (decTreeRename e T :: wordRename e w') ms ↔
              adaptSplitCond n r αOrd (treePhase (dispBasePoly L)) (T :: w') ms := by
          rw [adaptSplitCond_cons, adaptSplitCond_cons, wordRename_length, hcand,
            freqDeg_rename_equiv]
          have hsum :
              ∑ j ∈ Finset.Icc 1 w'.length,
                  ((r + (j : ℤ) + 1 - (weightEntry j ms : ℤ) : ℤ) : ℝ) *
                    (freqDeg (adaptWordDom n r αOrd (treePhase (dispBasePoly L))
                      (wordPrefix (j - 1) (decTreeRename e T :: wordRename e w'))
                      (wordPrefix (j - 1) ms)) : ℝ) =
              ∑ j ∈ Finset.Icc 1 w'.length,
                  ((r + (j : ℤ) + 1 - (weightEntry j ms : ℤ) : ℤ) : ℝ) *
                    (freqDeg (adaptWordDom n r αOrd (treePhase (dispBasePoly L))
                      (wordPrefix (j - 1) (T :: w')) (wordPrefix (j - 1) ms)) : ℝ) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjle : j ≤ w'.length := (Finset.mem_Icc.mp hj).2
            rw [← wordRename_cons, wordPrefix_wordRename,
              ih (wordPrefix (j - 1) (T :: w')) (wordPrefix (j - 1) ms)
                (by rw [length_wordPrefix]; simp only [List.length_cons]; omega),
              freqDeg_rename_equiv]
          rw [hsum]
        by_cases hc : adaptSplitCond n r αOrd (treePhase (dispBasePoly L)) (T :: w') ms
        · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, map_zero]
        · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc, hcand, projDom_rename_equiv]
  exact aux w.length w ms le_rfl

/-- Index-bijection equivariance of `adaptWordLow` on `treePhase (dispBasePoly L)`. -/
theorem adaptWordLow_wordRename {ι₁ ι₂ : Type*} {d σ : ℕ} (e : ι₁ ≃ ι₂)
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (L : DispersionSymbol d σ) (w : Word ι₁) (ms : List ℕ) :
    adaptWordLow n r αOrd (treePhase (dispBasePoly L)) (wordRename e w) ms =
      MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d)))
        (adaptWordLow n r αOrd (treePhase (dispBasePoly L)) w ms) := by
  classical
  cases w with
  | nil => simp
  | cons T w' =>
    cases ms with
    | nil =>
      rw [wordRename_cons, adaptWordLow_cons, adaptWordLow_cons]
      have hcand :
          treePhase (dispBasePoly L) (decTreeRename e T) +
              adaptWordDom n r αOrd (treePhase (dispBasePoly L)) (wordRename e w') [] =
            MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d)))
              (treePhase (dispBasePoly L) T +
                adaptWordDom n r αOrd (treePhase (dispBasePoly L)) w' []) := by
        rw [map_add, rename_equiv_treePhase_dispBasePoly, adaptWordDom_wordRename]
      have hcond :
          adaptSplitCond n r αOrd (treePhase (dispBasePoly L))
              (decTreeRename e T :: wordRename e w') [] ↔
            adaptSplitCond n r αOrd (treePhase (dispBasePoly L)) (T :: w') [] := by
        rw [adaptSplitCond_cons, adaptSplitCond_cons, wordRename_length, List.tail_nil, hcand,
          freqDeg_rename_equiv]
        have hsum :
            ∑ j ∈ Finset.Icc 1 w'.length,
                ((r + (j : ℤ) + 1 - (weightEntry j [] : ℤ) : ℤ) : ℝ) *
                  (freqDeg (adaptWordDom n r αOrd (treePhase (dispBasePoly L))
                    (wordPrefix (j - 1) (decTreeRename e T :: wordRename e w'))
                    (wordPrefix (j - 1) [])) : ℝ) =
            ∑ j ∈ Finset.Icc 1 w'.length,
                ((r + (j : ℤ) + 1 - (weightEntry j [] : ℤ) : ℤ) : ℝ) *
                  (freqDeg (adaptWordDom n r αOrd (treePhase (dispBasePoly L))
                    (wordPrefix (j - 1) (T :: w')) (wordPrefix (j - 1) [])) : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [← wordRename_cons, wordPrefix_wordRename, adaptWordDom_wordRename,
              freqDeg_rename_equiv]
        rw [hsum]
      by_cases hc : adaptSplitCond n r αOrd (treePhase (dispBasePoly L)) (T :: w') []
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, List.tail_nil, hcand]
      · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc, List.tail_nil, hcand,
          projLow_rename_equiv]
    | cons m₀ ms' =>
      have hsum1 := adaptWordDom_add_adaptWordLow_cons n r αOrd (treePhase (dispBasePoly L))
        (decTreeRename e T) (wordRename e w') m₀ ms'
      have hsum2 := adaptWordDom_add_adaptWordLow_cons n r αOrd (treePhase (dispBasePoly L))
        T w' m₀ ms'
      rw [wordRename_cons]
      have hL := congrArg (MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d)))) hsum2
      rw [map_add, map_add, rename_equiv_treePhase_dispBasePoly, ← adaptWordDom_wordRename,
        ← adaptWordDom_wordRename] at hL
      exact add_left_cancel (hsum1.trans hL.symm)

theorem adaptiveDomEval_wordRename {ι₁ ι₂ : Type*} {d σ : ℕ} (e : ι₁ ≃ ι₂)
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (L : DispersionSymbol d σ)
    (κ : ι₂ → Fin d → ℤ) (w : Word ι₁) (ms : List ℕ) :
    adaptiveDomEval n r αOrd (dispBasePoly L) κ (wordRename e w) ms =
      adaptiveDomEval n r αOrd (dispBasePoly L) (κ ∘ e) w ms := by
  rw [adaptiveDomEval_def, adaptiveDomEval_def, adaptWordDom_wordRename,
    evalFreqPoly_rename_equiv]

theorem adaptiveLowEval_wordRename {ι₁ ι₂ : Type*} {d σ : ℕ} (e : ι₁ ≃ ι₂)
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (L : DispersionSymbol d σ)
    (κ : ι₂ → Fin d → ℤ) (w : Word ι₁) (ms : List ℕ) :
    adaptiveLowEval n r αOrd (dispBasePoly L) κ (wordRename e w) ms =
      adaptiveLowEval n r αOrd (dispBasePoly L) (κ ∘ e) w ms := by
  rw [adaptiveLowEval_def, adaptiveLowEval_def, adaptWordLow_wordRename,
    evalFreqPoly_rename_equiv]

/-- Index-bijection invariance of `adaptApproxTreeOsc` for a `DispersionSymbol`. -/
theorem adaptApproxTreeOsc_decTreeRename {ι₁ ι₂ : Type*} {d σ : ℕ} (e : ι₁ ≃ ι₂)
    (n : ℕ) (αOrd : ℝ) (L : DispersionSymbol d σ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (κ : ι₂ → Fin d → ℤ) (r : ℕ) (T : DecTree ι₁) (t : ℝ) :
    adaptApproxTreeOsc n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) r
        (decTreeRename e T) t =
      adaptApproxTreeOsc n αOrd (dispBasePoly L) (κ ∘ e) (fun p ℓ ↦ μ p (evalSymFreq (κ ∘ e) ℓ))
        r T t := by
  rw [adaptApproxTreeOsc_def, adaptApproxTreeOsc_def, approxTreeOsc_def, approxTreeOsc_def]
  congr 1
  exact approxTreeOscExp_decTreeRename e
    (fun o ℓ ↦ by simp [evalSymFreq_mapDomain])
    (fun r' w ms ↦ adaptiveDomEval_wordRename e n (r' : ℤ) αOrd L κ w ms)
    (fun r' w ms ↦ adaptiveLowEval_wordRename e n (r' : ℤ) αOrd L κ w ms)
    (fun p ℓ ↦ by simp [evalSymFreq_mapDomain])
    r T

/-- Index-bijection invariance of `adaptLocalErrConst` for a `DispersionSymbol`. -/
theorem adaptLocalErrConst_decTreeRename {ι₁ ι₂ : Type*} {d σ : ℕ} (e : ι₁ ≃ ι₂)
    (n : ℕ) (αOrd : ℝ) (L : DispersionSymbol d σ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (κ : ι₂ → Fin d → ℤ) (Tmax : ℝ) (r : ℕ) (T : DecTree ι₁) :
    adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) Tmax r
        (decTreeRename e T) =
      adaptLocalErrConst n αOrd (dispBasePoly L) (κ ∘ e) (fun p ℓ ↦ μ p (evalSymFreq (κ ∘ e) ℓ))
        Tmax r T := by
  rw [adaptLocalErrConst_def, adaptLocalErrConst_def]
  exact localErrConst_decTreeRename e
    (fun o ℓ ↦ by simp [evalSymFreq_mapDomain])
    (fun r' w ms ↦ adaptiveDomEval_wordRename e n (r' : ℤ) αOrd L κ w ms)
    (fun r' w ms ↦ adaptiveLowEval_wordRename e n (r' : ℤ) αOrd L κ w ms)
    (fun p ℓ ↦ by simp [evalSymFreq_mapDomain])
    Tmax r T

end Papers.arxiv_2511_07838
