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

public import «Papers».arxiv_2501_15606.Defs
public import PaperLib.Combinatorics.Polymatroid.MatroidMinor

/-!
# Relative Freedom, Free Elements, Clones, and Truncation for `arXiv:2501.15606`

Defines relative freedom (`IsFreer`) and free elements (`IsFree`), proves the cyclic-flat
characterization, Duke's duality, minor, and truncation preservation properties, establishes the
Geelen–Oxley–Vertigan–Whittle clone equivalence on `Matroid.IsClone`, and develops iterated
truncation `truncIter` and hyperplane/parallel APIs.
-/

public section

open Set Function Matroid

namespace Papers.arxiv_2501_15606

section FreedomAndClones

variable {α β : Type*} {M N : Matroid α} {x y z e f g : α}

/-- Element `f` is *freer* than `g` in `M` if `f, g ∈ M.E` are distinct and `g` lies in the
closure of every circuit of `M` containing `f`. -/
def IsFreer (M : Matroid α) (f g : α) : Prop :=
  f ∈ M.E ∧ g ∈ M.E ∧ f ≠ g ∧ ∀ C : Set α, M.IsCircuit C → f ∈ C → g ∈ M.closure C

/-- Unfolding lemma for `IsFreer`. -/
lemma isFreer_def (M : Matroid α) (f g : α) :
    IsFreer M f g ↔
      f ∈ M.E ∧ g ∈ M.E ∧ f ≠ g ∧ ∀ C : Set α, M.IsCircuit C → f ∈ C → g ∈ M.closure C := by
  unfold IsFreer
  rfl

lemma IsFreer.mem_ground_left (h : IsFreer M f g) : f ∈ M.E := h.1

lemma IsFreer.mem_ground_right (h : IsFreer M f g) : g ∈ M.E := h.2.1

lemma IsFreer.ne (h : IsFreer M f g) : f ≠ g := h.2.2.1

/-- Every coloop `f` is freer than any other element `g ∈ M.E`. -/
lemma isFreer_of_isColoop (hf : M.IsColoop f) (hg : g ∈ M.E) (hne : f ≠ g) :
    IsFreer M f g := by
  refine ⟨hf.mem_ground, hg, hne, fun C hC hfC ↦ False.elim ?_⟩
  obtain ⟨B, hB, hCB⟩ := (hC.sdiff_singleton_indep hfC).exists_isBase_superset
  have hfB : f ∈ B := hf.mem_of_isBase hB
  have hsub : C ⊆ B := by
    intro w hw
    by_cases hwf : w = f
    · rwa [hwf]
    · exact hCB ⟨hw, hwf⟩
  exact hC.not_indep (hB.indep.subset hsub)

/-- Every element `f ≠ g` in `M.E` is freer than a loop `g`. -/
lemma isFreer_of_isLoop (hf : f ∈ M.E) (hg : M.IsLoop g) (hne : f ≠ g) :
    IsFreer M f g :=
  ⟨hf, hg.mem_ground, hne, fun C _ _ ↦ hg.mem_closure C⟩

lemma IsFreer.not_isLoop_left_of_not_isLoop_right (h : IsFreer M f g) (hg : ¬ M.IsLoop g) :
    ¬ M.IsLoop f := by
  intro hf
  have hcl : g ∈ M.closure {f} := h.2.2.2 {f} hf.isCircuit (mem_singleton f)
  rw [hf.closure] at hcl
  exact hg hcl

/-- An element `e` of `M` is *free* if `e ∈ M.E` and every circuit of `M` containing `e` is
spanning. -/
def IsFree (M : Matroid α) (e : α) : Prop :=
  e ∈ M.E ∧ ∀ C : Set α, M.IsCircuit C → e ∈ C → M.Spanning C

/-- Unfolding lemma for `IsFree`. -/
lemma isFree_def (M : Matroid α) (e : α) :
    IsFree M e ↔ e ∈ M.E ∧ ∀ C : Set α, M.IsCircuit C → e ∈ C → M.Spanning C := by
  unfold IsFree
  rfl

lemma IsFree.mem_ground (h : IsFree M e) : e ∈ M.E := h.1

/-- A free element `e` is freer than every other element `g ∈ M.E`. -/
lemma IsFree.isFreer (h : IsFree M e) (hg : g ∈ M.E) (hne : e ≠ g) : IsFreer M e g :=
  ⟨h.1, hg, hne, fun C hC heC ↦ (h.2 C hC heC).closure_eq.symm ▸ hg⟩

/-- Cyclic-flat characterization of relative freedom: `f` is freer than `g` iff `g` belongs to
every cyclic flat of `M` containing `f`. -/
theorem isFreer_iff_forall_isCyclicFlat :
    IsFreer M f g ↔
      f ∈ M.E ∧ g ∈ M.E ∧ f ≠ g ∧ ∀ Z : Set α, M.IsCyclicFlat Z → f ∈ Z → g ∈ Z := by
  refine ⟨fun ⟨hf, hg, hne, hC⟩ ↦ ⟨hf, hg, hne, fun Z hZ hfZ ↦ ?_⟩,
    fun ⟨hf, hg, hne, hZ⟩ ↦ ⟨hf, hg, hne, fun C hC hfC ↦ ?_⟩⟩
  · have hcyc : f ∈ M.cyclicCore Z := by rwa [hZ.isCyclic.cyclicCore_eq]
    obtain ⟨C, hC', hCZ, hfC⟩ := mem_cyclicCore_iff.mp hcyc
    have hgcl : g ∈ M.closure C := hC C hC' hfC
    exact (M.closure_subset_closure hCZ).trans_eq hZ.isFlat.closure hgcl
  · exact hZ (M.closure C) ⟨M.isFlat_closure C, hC.isCyclic.closure⟩
      (M.mem_closure_of_mem' hfC hf)

/-- An element `e ∈ M.E` is free iff every cyclic flat containing `e` is `M.E`. -/
theorem isFree_iff_forall_isCyclicFlat :
    IsFree M e ↔ e ∈ M.E ∧ ∀ Z : Set α, M.IsCyclicFlat Z → e ∈ Z → Z = M.E := by
  refine ⟨fun ⟨he, hC⟩ ↦ ⟨he, fun Z hZ heZ ↦ ?_⟩,
    fun ⟨he, hZ⟩ ↦ ⟨he, fun C hC heC ↦ ?_⟩⟩
  · have hcyc : e ∈ M.cyclicCore Z := by rwa [hZ.isCyclic.cyclicCore_eq]
    obtain ⟨C, hC', hCZ, heC⟩ := mem_cyclicCore_iff.mp hcyc
    exact Subset.antisymm hZ.subset_ground
      ((hC C hC' heC).closure_eq.symm.subset.trans
        ((M.closure_subset_closure hCZ).trans_eq hZ.isFlat.closure))
  · exact ⟨hZ (M.closure C) ⟨M.isFlat_closure C, hC.isCyclic.closure⟩
      (M.mem_closure_of_mem' heC he), hC.subset_ground⟩

/-- Duke's duality lemma: if `f` is freer than `g` in `M`, then `g` is freer than `f` in `M*`. -/
theorem IsFreer.dual (h : IsFreer M f g) : IsFreer M✶ g f := by
  rw [isFreer_iff_forall_isCyclicFlat] at h ⊢
  obtain ⟨hf, hg, hne, hZ⟩ := h
  refine ⟨hg, hf, hne.symm, fun Z hZ' hgZ ↦ ?_⟩
  have hZ'' : Z ⊆ M.E ∧ M.IsCyclicFlat (M.E \ Z) := by
    have h1 := (isCyclicFlat_iff_compl_isCyclicFlat_dual (M := M✶) (Z := Z)).mp hZ'
    rwa [dual_dual, dual_ground] at h1
  by_contra hfnot
  have hfcomp : f ∈ M.E \ Z := ⟨hf, hfnot⟩
  have hgcomp : g ∈ M.E \ Z := hZ (M.E \ Z) hZ''.2 hfcomp
  exact hgcomp.2 hgZ

lemma IsFreer.not_isColoop_right_of_not_isColoop_left (h : IsFreer M f g) (hf : ¬ M.IsColoop f) :
    ¬ M.IsColoop g := by
  intro hg
  have hf' : ¬ M✶.IsLoop f := fun hloop ↦ hf (by simpa using hloop.dual_isColoop)
  exact h.dual.not_isLoop_left_of_not_isLoop_right hf' hg.dual_isLoop

/-- Duke's deletion lemma: relative freedom is preserved under deleting elements outside
`{f, g}`. -/
theorem IsFreer.delete (h : IsFreer M f g) {X : Set α} (hfX : f ∉ X) (hgX : g ∉ X) :
    IsFreer (M ＼ X) f g := by
  obtain ⟨hf, hg, hne, hC⟩ := h
  refine ⟨⟨hf, hfX⟩, ⟨hg, hgX⟩, hne, fun C hC' hfC ↦ ?_⟩
  rw [delete_isCircuit_iff] at hC'
  rw [delete_closure_eq, sdiff_eq_left.mpr hC'.2]
  exact ⟨hC C hC'.1 hfC, hgX⟩

/-- Relative freedom is preserved under restriction to any subset `R ⊆ M.E` containing
`{f, g}`. -/
theorem IsFreer.restrict (h : IsFreer M f g) {R : Set α} (hRE : R ⊆ M.E)
    (hfR : f ∈ R) (hgR : g ∈ R) : IsFreer (M ↾ R) f g := by
  have h1 : M ↾ R = M ＼ (M.E \ R) := by
    rw [delete_compl hRE]
  rw [h1]
  exact h.delete (fun hmem ↦ hmem.2 hfR) (fun hmem ↦ hmem.2 hgR)

/-- Duke's contraction lemma: relative freedom is preserved under contracting elements outside
`{f, g}`. -/
theorem IsFreer.contract (h : IsFreer M f g) {Y : Set α} (hfY : f ∉ Y) (hgY : g ∉ Y) :
    IsFreer (M ／ Y) f g := by
  rw [← dual_dual (M ／ Y), dual_contract]
  exact (h.dual.delete hgY hfY).dual

/-- Relative freedom is preserved under truncation `M.truncation k`. -/
theorem IsFreer.truncation (h : IsFreer M f g) (k : ℕ) :
    IsFreer (M.truncation k) f g := by
  obtain ⟨hf, hg, hne, hC⟩ := h
  refine ⟨by rwa [truncation_ground], by rwa [truncation_ground], hne, fun C hC' hfC ↦ ?_⟩
  by_cases hMind : M.Indep C
  · have hnot : ¬ (M.Indep C ∧ C.encard ≤ k) := by
      rw [← truncation_indep_iff]
      exact hC'.not_indep
    push Not at hnot
    have hklt : (k : ℕ∞) < C.encard := hnot hMind
    have hMeC : M.eRk C = C.encard := hMind.eRk_eq_encard
    have hMeIns : (k : ℕ∞) ≤ M.eRk (insert g C) :=
      hklt.le.trans (hMeC ▸ M.eRk_mono (subset_insert g C))
    rw [mem_closure_iff_rk_insert_eq ((M.truncation k).isRkFinite_set C)
      (by rwa [truncation_ground]), rk_def, rk_def, truncation_eRk_eq, truncation_eRk_eq,
      min_eq_right hMeIns, min_eq_right (hMeC ▸ hklt.le)]
  · have hCE : C ⊆ M.E := by
      have h1 := hC'.subset_ground
      rwa [truncation_ground] at h1
    have hMdep : M.Dep C := ⟨hMind, hCE⟩
    obtain ⟨C₀, hC₀C, hC₀⟩ := hMdep.exists_isCircuit_subset
    by_cases hfC₀ : f ∈ C₀
    · have hgcl : g ∈ M.closure C := M.closure_subset_closure hC₀C (hC C₀ hC₀ hfC₀)
      by_cases hgC : g ∈ C
      · exact (M.truncation k).mem_closure_of_mem' hgC (by rwa [truncation_ground])
      · have hcl : M.closure (insert g C) = M.closure C :=
          closure_insert_eq_of_mem_closure hgcl
        have hMeRk : M.eRk (insert g C) = M.eRk C := by
          rw [← M.eRk_closure_eq (insert g C), ← M.eRk_closure_eq C, hcl]
        rw [mem_closure_iff_rk_insert_eq ((M.truncation k).isRkFinite_set C)
          (by rwa [truncation_ground]), rk_def, rk_def, truncation_eRk_eq, truncation_eRk_eq,
          hMeRk]
    · have hindC₀ : (M.truncation k).Indep (C \ {f}) :=
        hC'.sdiff_singleton_indep hfC
      rw [truncation_indep_iff] at hindC₀
      have hsub : C₀ ⊆ C \ {f} := subset_sdiff_singleton hC₀C hfC₀
      exact False.elim (hC₀.not_indep (hindC₀.1.subset hsub))

/-- If `f` is freer than `g` in `M`, `g` is not a loop, and `{e, f}` is a 2-circuit, then
`f` and `g` are parallel in `M`. -/
lemma IsFreer.parallel_of_isCircuit_pair (hfg : IsFreer M f g) (hg : ¬ M.IsLoop g)
    (hef : M.IsCircuit {e, f}) : M.Parallel f g := by
  have hne : e ≠ f := by
    rintro rfl
    rw [pair_eq_singleton] at hef
    exact hfg.not_isLoop_left_of_not_isLoop_right hg (singleton_isCircuit.mp hef)
  have hpar : M.Parallel e f := (parallel_iff_isCircuit_of_ne hne).mpr hef
  have heE : e ∈ M.E := hpar.mem_ground_left
  have hfE : f ∈ M.E := hpar.mem_ground_right
  have hgcl : g ∈ M.closure {e, f} := hfg.2.2.2 {e, f} hef (mem_insert_of_mem e rfl)
  have hcl_eq : M.closure {e, f} = M.closure {f} := by
    apply Subset.antisymm
    · rw [closure_subset_closure_iff_subset_closure (pair_subset heE hfE)]
      intro w hw
      rcases mem_insert_iff.mp hw with hw | hwf
      · rw [hw, ← hpar.closure_eq]
        exact M.mem_closure_self e heE
      · rw [mem_singleton_iff.mp hwf]
        exact M.mem_closure_self f hfE
    · exact M.closure_subset_closure (singleton_subset_iff.mpr (mem_insert_of_mem e rfl))
  rw [hcl_eq] at hgcl
  exact parallel_iff_mem_closure.mpr ⟨hpar.isNonloop_right,
    isNonloop_of_not_isLoop hfg.mem_ground_right hg, hgcl⟩

private lemma swap_image_eq_self_of_mem [DecidableEq α] {R : Set α} (hx : x ∈ R) (hy : y ∈ R) :
    Equiv.swap x y '' R = R := by
  ext w
  simp only [mem_image]
  refine ⟨?_, fun hw ↦ ⟨Equiv.swap x y w, ?_, Equiv.swap_apply_self x y w⟩⟩
  · rintro ⟨a, ha, rfl⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  · rw [Equiv.swap_apply_def]
    split_ifs <;> assumption

private lemma swap_image_eq_self_of_notMem [DecidableEq α] {I : Set α}
    (hx : x ∉ I) (hy : y ∉ I) : Equiv.swap x y '' I = I := by
  ext w
  simp only [mem_image]
  refine ⟨?_, fun hw ↦ ⟨w, hw, ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    have hax : a ≠ x := fun h ↦ hx (h ▸ ha)
    have hay : a ≠ y := fun h ↦ hy (h ▸ ha)
    rwa [Equiv.swap_apply_of_ne_of_ne hax hay]
  · have hwx : w ≠ x := fun h ↦ hx (h ▸ hw)
    have hwy : w ≠ y := fun h ↦ hy (h ▸ hw)
    exact Equiv.swap_apply_of_ne_of_ne hwx hwy

private lemma isCircuit_mapEquiv_image {e : α ≃ β} {C : Set α} (hC : M.IsCircuit C) :
    (M.mapEquiv e).IsCircuit (e '' C) := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep] at hC ⊢
  refine ⟨⟨fun hind ↦ ?_, image_mono hC.1.2⟩, fun y hy ↦ ?_⟩
  · rw [mapEquiv_indep_iff, Equiv.symm_image_image] at hind
    exact hC.1.1 hind
  · rcases hy with ⟨x, hxC, rfl⟩
    rw [mapEquiv_indep_iff, Set.image_sdiff e.symm.injective,
      Equiv.symm_image_image, image_singleton, Equiv.symm_apply_apply]
    exact hC.2 x hxC

/-- **Geelen–Oxley–Vertigan–Whittle Proposition 4.9**: elements `x, y ∈ M.E` are clones
in `M` if and only if either `x = y` or `x` is freer than `y` and `y` is freer than `x`. -/
theorem isClone_iff_isFreer_and_isFreer :
    M.IsClone x y ↔ x ∈ M.E ∧ y ∈ M.E ∧ (x = y ∨ (IsFreer M x y ∧ IsFreer M y x)) := by
  classical
  rw [isClone_def]
  refine ⟨fun ⟨hx, hy, hswap⟩ ↦ ⟨hx, hy, ?_⟩, fun ⟨hx, hy, hor⟩ ↦ ?_⟩
  · by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr ⟨⟨hx, hy, hxy, fun C hC hxC ↦ ?_⟩, ⟨hy, hx, Ne.symm hxy, fun C hC hyC ↦ ?_⟩⟩
      · by_cases hyC : y ∈ C
        · exact M.mem_closure_of_mem' hyC hy
        · have hC2 : M.IsCircuit (Equiv.swap x y '' C) := by
            have h1 := isCircuit_mapEquiv_image (e := Equiv.swap x y) hC
            rwa [hswap] at h1
          by_cases hdisj : Disjoint C (Equiv.swap x y '' C)
          · have hCeq : C = {x} := by
              ext w
              refine ⟨fun hwC ↦ ?_, fun hw ↦ by rwa [mem_singleton_iff.mp hw]⟩
              by_contra hwx
              have hwy : w ≠ y := fun h ↦ hyC (h ▸ hwC)
              have hwmem : w ∈ Equiv.swap x y '' C :=
                ⟨w, hwC, Equiv.swap_apply_of_ne_of_ne hwx hwy⟩
              exact disjoint_left.mp hdisj hwC hwmem
            subst hCeq
            rw [image_singleton, Equiv.swap_apply_left] at hC2
            exact M.closure_subset_closure (empty_subset {x})
              (by simpa using hC2.mem_closure_sdiff_singleton_of_mem (mem_singleton y))
          · obtain ⟨z, hzC, _⟩ := not_disjoint_iff.mp hdisj
            have hneC : C ≠ Equiv.swap x y '' C := fun heq ↦
              hyC (heq ▸ ⟨x, hxC, Equiv.swap_apply_left x y⟩)
            obtain ⟨C₃, hC₃sub, hC₃⟩ := hC.elimination hC2 hneC z
            have hyC₃ : y ∈ C₃ := by
              by_contra hynot
              have hsubC : C₃ ⊆ C \ {z} := by
                intro w hw
                rcases hC₃sub hw with ⟨hwu, hwz⟩
                refine ⟨?_, hwz⟩
                rcases hwu with hwC | ⟨a, haC, rfl⟩
                · exact hwC
                · by_cases hax : a = x
                  · subst hax
                    rw [Equiv.swap_apply_left] at hw
                    exact False.elim (hynot hw)
                  · by_cases hay : a = y
                    · exact False.elim (hyC (hay ▸ haC))
                    · rwa [Equiv.swap_apply_of_ne_of_ne hax hay]
              have hC₃eq : C₃ = C := hC₃.eq_of_subset_isCircuit hC (hsubC.trans sdiff_subset)
              exact (hC₃sub (hC₃eq.symm ▸ hzC)).2 rfl
            have hsub : C₃ \ {y} ⊆ C := by
              intro w ⟨hwC₃, hwy⟩
              rcases hC₃sub hwC₃ with ⟨hwu, _⟩
              rcases hwu with hwC | ⟨a, haC, rfl⟩
              · exact hwC
              · by_cases hax : a = x
                · subst hax
                  rw [Equiv.swap_apply_left] at hwy
                  exact False.elim (hwy rfl)
                · by_cases hay : a = y
                  · exact False.elim (hyC (hay ▸ haC))
                  · rwa [Equiv.swap_apply_of_ne_of_ne hax hay]
            exact M.closure_subset_closure hsub (hC₃.mem_closure_sdiff_singleton_of_mem hyC₃)
      · by_cases hxC : x ∈ C
        · exact M.mem_closure_of_mem' hxC hx
        · have hswap' : M.mapEquiv (Equiv.swap y x) = M := by
            rwa [Equiv.swap_comm]
          have hC2 : M.IsCircuit (Equiv.swap y x '' C) := by
            have h1 := isCircuit_mapEquiv_image (e := Equiv.swap y x) hC
            rwa [hswap'] at h1
          by_cases hdisj : Disjoint C (Equiv.swap y x '' C)
          · have hCeq : C = {y} := by
              ext w
              refine ⟨fun hwC ↦ ?_, fun hw ↦ by rwa [mem_singleton_iff.mp hw]⟩
              by_contra hwy
              have hwx : w ≠ x := fun h ↦ hxC (h ▸ hwC)
              have hwmem : w ∈ Equiv.swap y x '' C :=
                ⟨w, hwC, Equiv.swap_apply_of_ne_of_ne hwy hwx⟩
              exact disjoint_left.mp hdisj hwC hwmem
            subst hCeq
            rw [image_singleton, Equiv.swap_apply_left] at hC2
            exact M.closure_subset_closure (empty_subset {y})
              (by simpa using hC2.mem_closure_sdiff_singleton_of_mem (mem_singleton x))
          · obtain ⟨z, hzC, _⟩ := not_disjoint_iff.mp hdisj
            have hneC : C ≠ Equiv.swap y x '' C := fun heq ↦
              hxC (heq ▸ ⟨y, hyC, Equiv.swap_apply_left y x⟩)
            obtain ⟨C₃, hC₃sub, hC₃⟩ := hC.elimination hC2 hneC z
            have hxC₃ : x ∈ C₃ := by
              by_contra hxnot
              have hsubC : C₃ ⊆ C \ {z} := by
                intro w hw
                rcases hC₃sub hw with ⟨hwu, hwz⟩
                refine ⟨?_, hwz⟩
                rcases hwu with hwC | ⟨a, haC, rfl⟩
                · exact hwC
                · by_cases hay : a = y
                  · subst hay
                    rw [Equiv.swap_apply_left] at hw
                    exact False.elim (hxnot hw)
                  · by_cases hax : a = x
                    · exact False.elim (hxC (hax ▸ haC))
                    · rwa [Equiv.swap_apply_of_ne_of_ne hay hax]
              have hC₃eq : C₃ = C := hC₃.eq_of_subset_isCircuit hC (hsubC.trans sdiff_subset)
              exact (hC₃sub (hC₃eq.symm ▸ hzC)).2 rfl
            have hsub : C₃ \ {x} ⊆ C := by
              intro w ⟨hwC₃, hwx⟩
              rcases hC₃sub hwC₃ with ⟨hwu, _⟩
              rcases hwu with hwC | ⟨a, haC, rfl⟩
              · exact hwC
              · by_cases hay : a = y
                · subst hay
                  rw [Equiv.swap_apply_left] at hwx
                  exact False.elim (hwx rfl)
                · by_cases hax : a = x
                  · exact False.elim (hxC (hax ▸ haC))
                  · rwa [Equiv.swap_apply_of_ne_of_ne hay hax]
            exact M.closure_subset_closure hsub (hC₃.mem_closure_sdiff_singleton_of_mem hxC₃)
  · rcases hor with rfl | ⟨hxy, hyx⟩
    · rw [← isClone_def]
      exact isClone_refl hx
    · refine ⟨hx, hy, ?_⟩
      have hind_imp : ∀ I : Set α, M.Indep I → M.Indep (Equiv.swap x y '' I) := by
        intro I hI
        by_cases hxI : x ∈ I
        · by_cases hyI : y ∈ I
          · rwa [swap_image_eq_self_of_mem hxI hyI]
          · have himg : Equiv.swap x y '' I = insert y (I \ {x}) := by
              have hdecomp : I = insert x (I \ {x}) :=
                (insert_eq_of_mem hxI).symm.trans insert_sdiff_singleton.symm
              conv_lhs => rw [hdecomp]
              rw [image_insert_eq, Equiv.swap_apply_left]
              congr 1
              ext w
              simp only [mem_image, mem_sdiff, mem_singleton_iff]
              refine ⟨?_, ?_⟩
              · rintro ⟨a, ⟨haI, hax⟩, rfl⟩
                have hay : a ≠ y := fun h ↦ hyI (h ▸ haI)
                rw [Equiv.swap_apply_of_ne_of_ne hax hay]
                exact ⟨haI, hax⟩
              · rintro ⟨hwI, hwx⟩
                have hwy : w ≠ y := fun h ↦ hyI (h ▸ hwI)
                exact ⟨w, ⟨hwI, hwx⟩, Equiv.swap_apply_of_ne_of_ne hwx hwy⟩
            rw [himg]
            have hdiff : M.Indep (I \ {x}) := hI.sdiff {x}
            by_contra hnot
            rw [hdiff.insert_indep_iff] at hnot
            push Not at hnot
            have hycl' : y ∈ M.closure (I \ {x}) := by
              by_contra hy_not
              exact hnot.1 ⟨hy, hy_not⟩
            obtain ⟨C, hCss, hC, hyC⟩ := exists_isCircuit_of_mem_closure hycl'
              (fun hy' ↦ hyI hy'.1)
            have hxcl : x ∈ M.closure (I \ {x}) := by
              have h1 := hyx.2.2.2 C hC hyC
              have hclC : M.closure C ⊆ M.closure (I \ {x}) := by
                rw [closure_subset_closure_iff_subset_closure]
                intro w hwC
                by_cases hwy : w = y
                · subst hwy
                  exact hycl'
                · have hwdiff : w ∈ I \ {x} := (mem_insert_iff.mp (hCss hwC)).resolve_left hwy
                  exact M.mem_closure_of_mem' hwdiff (hdiff.subset_ground hwdiff)
              exact hclC h1
            exact (((hI.sdiff {x}).notMem_closure_iff (hI.subset_ground hxI)).mpr
              ⟨by rwa [insert_sdiff_singleton, insert_eq_of_mem hxI], fun h ↦ h.2 rfl⟩) hxcl
        · by_cases hyI : y ∈ I
          · have himg : Equiv.swap x y '' I = insert x (I \ {y}) := by
              have hdecomp : I = insert y (I \ {y}) :=
                (insert_eq_of_mem hyI).symm.trans insert_sdiff_singleton.symm
              conv_lhs => rw [hdecomp]
              rw [image_insert_eq, Equiv.swap_apply_right]
              congr 1
              ext w
              simp only [mem_image, mem_sdiff, mem_singleton_iff]
              refine ⟨?_, ?_⟩
              · rintro ⟨a, ⟨haI, hay⟩, rfl⟩
                have hax : a ≠ x := fun h ↦ hxI (h ▸ haI)
                rw [Equiv.swap_apply_of_ne_of_ne hax hay]
                exact ⟨haI, hay⟩
              · rintro ⟨hwI, hwy⟩
                have hwx : w ≠ x := fun h ↦ hxI (h ▸ hwI)
                exact ⟨w, ⟨hwI, hwy⟩, Equiv.swap_apply_of_ne_of_ne hwx hwy⟩
            rw [himg]
            have hdiff : M.Indep (I \ {y}) := hI.sdiff {y}
            by_contra hnot
            rw [hdiff.insert_indep_iff] at hnot
            push Not at hnot
            have hxcl' : x ∈ M.closure (I \ {y}) := by
              by_contra hx_not
              exact hnot.1 ⟨hx, hx_not⟩
            obtain ⟨C, hCss, hC, hxC⟩ := exists_isCircuit_of_mem_closure hxcl'
              (fun hx' ↦ hxI hx'.1)
            have hycl : y ∈ M.closure (I \ {y}) := by
              have h1 := hxy.2.2.2 C hC hxC
              have hclC : M.closure C ⊆ M.closure (I \ {y}) := by
                rw [closure_subset_closure_iff_subset_closure]
                intro w hwC
                by_cases hwx : w = x
                · subst hwx
                  exact hxcl'
                · have hwdiff : w ∈ I \ {y} := (mem_insert_iff.mp (hCss hwC)).resolve_left hwx
                  exact M.mem_closure_of_mem' hwdiff (hdiff.subset_ground hwdiff)
              exact hclC h1
            exact (((hI.sdiff {y}).notMem_closure_iff (hI.subset_ground hyI)).mpr
              ⟨by rwa [insert_sdiff_singleton, insert_eq_of_mem hyI], fun h ↦ h.2 rfl⟩) hycl
          · rwa [swap_image_eq_self_of_notMem hxI hyI]
      ext I
      · simp [swap_image_eq_self_of_mem hx hy]
      · simp only [mapEquiv_indep_iff]
        have hsymm : (Equiv.swap x y).symm = Equiv.swap x y := by ext w; simp
        rw [hsymm]
        refine ⟨fun hI ↦ ?_, hind_imp I⟩
        have h1 := hind_imp _ hI
        have hinv : Equiv.swap x y '' (Equiv.swap x y '' I) = I := by
          ext w
          simp only [mem_image]
          exact ⟨by rintro ⟨a, ⟨b, hbI, rfl⟩, rfl⟩; simpa using hbI,
            fun hwI ↦ ⟨Equiv.swap x y w, ⟨w, hwI, rfl⟩, Equiv.swap_apply_self x y w⟩⟩
        rwa [hinv] at h1

/-- **Geelen–Oxley–Vertigan–Whittle Proposition 4.9** (cyclic-flat formulation): `x, y ∈ M.E`
are clones iff they belong to the same cyclic flats of `M`. -/
theorem isClone_iff_forall_isCyclicFlat :
    M.IsClone x y ↔ x ∈ M.E ∧ y ∈ M.E ∧ ∀ Z : Set α, M.IsCyclicFlat Z → (x ∈ Z ↔ y ∈ Z) := by
  rw [isClone_iff_isFreer_and_isFreer, isFreer_iff_forall_isCyclicFlat,
    isFreer_iff_forall_isCyclicFlat]
  constructor
  · rintro ⟨hx, hy, rfl | ⟨⟨_, _, _, h1⟩, ⟨_, _, _, h2⟩⟩⟩
    · exact ⟨hx, hy, fun _ _ ↦ Iff.rfl⟩
    · exact ⟨hx, hy, fun Z hZ ↦ ⟨h1 Z hZ, h2 Z hZ⟩⟩
  · rintro ⟨hx, hy, hZ⟩
    refine ⟨hx, hy, ?_⟩
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr ⟨⟨hx, hy, hxy, fun Z hZ' ↦ (hZ Z hZ').mp⟩,
        ⟨hy, hx, Ne.symm hxy, fun Z hZ' ↦ (hZ Z hZ').mpr⟩⟩

lemma isClone_of_isParallel (h : M.Parallel x y) : M.IsClone x y := by
  rw [isClone_iff_isFreer_and_isFreer]
  refine ⟨h.mem_ground_left, h.mem_ground_right, ?_⟩
  by_cases hxy : x = y
  · exact Or.inl hxy
  · refine Or.inr ⟨⟨h.mem_ground_left, h.mem_ground_right, hxy, fun C hC hxC ↦ ?_⟩,
      ⟨h.mem_ground_right, h.mem_ground_left, Ne.symm hxy, fun C hC hyC ↦ ?_⟩⟩
    · have hycl : y ∈ M.closure {x} := by
        rw [h.closure_eq]
        exact M.mem_closure_of_mem' (mem_singleton y) h.mem_ground_right
      exact M.closure_subset_closure (singleton_subset_iff.mpr hxC) hycl
    · have hxcl : x ∈ M.closure {y} := by
        rw [← h.closure_eq]
        exact M.mem_closure_of_mem' (mem_singleton x) h.mem_ground_left
      exact M.closure_subset_closure (singleton_subset_iff.mpr hyC) hxcl

lemma isClone_of_isLoop (hx : M.IsLoop x) (hy : M.IsLoop y) : M.IsClone x y := by
  rw [isClone_iff_isFreer_and_isFreer]
  refine ⟨hx.mem_ground, hy.mem_ground, ?_⟩
  by_cases hxy : x = y
  · exact Or.inl hxy
  · exact Or.inr ⟨isFreer_of_isLoop hx.mem_ground hy hxy,
      isFreer_of_isLoop hy.mem_ground hx (Ne.symm hxy)⟩

lemma isClone_of_isColoop (hx : M.IsColoop x) (hy : M.IsColoop y) : M.IsClone x y := by
  rw [← dual_isClone_iff]
  exact isClone_of_isLoop hx.dual_isLoop hy.dual_isLoop

lemma isClone_delete_of_notMem (h : M.IsClone x y) {X : Set α} (hxX : x ∉ X) (hyX : y ∉ X) :
    (M ＼ X).IsClone x y := by
  rw [isClone_iff_isFreer_and_isFreer] at h ⊢
  rcases h with ⟨hx, hy, rfl | ⟨hxy, hyx⟩⟩
  · exact ⟨⟨hx, hxX⟩, ⟨hy, hyX⟩, Or.inl rfl⟩
  · exact ⟨⟨hx, hxX⟩, ⟨hy, hyX⟩, Or.inr ⟨hxy.delete hxX hyX, hyx.delete hyX hxX⟩⟩

lemma isClone_contract_of_notMem (h : M.IsClone x y) {Y : Set α} (hxY : x ∉ Y) (hyY : y ∉ Y) :
    (M ／ Y).IsClone x y := by
  rw [← dual_isClone_iff, dual_contract]
  exact isClone_delete_of_notMem h.dual hxY hyY

private lemma isCircuit_image_of_iso {N : Matroid β} (e : M.Iso N) {C : Set α}
    (hC : M.IsCircuit C) : N.IsCircuit (e.image C) := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep] at hC ⊢
  refine ⟨⟨fun hind ↦ hC.1.1 ((e.indep_image_iff hC.1.2).mp hind),
    e.image_subset_ground C⟩, fun y hy ↦ ?_⟩
  rcases hy with ⟨_, ⟨x, hxC, rfl⟩, rfl⟩
  have himg : e.image C \ {(e.toEquiv x : β)} = e.image (C \ {(x : α)}) := by
    rw [e.image_sdiff]
    congr 1
    ext z
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨_, ⟨x, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      obtain rfl := Subtype.ext ha
      rfl
  rw [himg]
  exact (e.indep_image_iff (sdiff_subset.trans hC.1.2)).mpr (hC.2 x hxC)

private lemma mem_closure_image_of_iso {N : Matroid β} (e : M.Iso N) {C : Set α}
    {g : α} (hg : g ∈ M.E) (hgcl : g ∈ M.closure C) :
    (e.toEquiv ⟨g, hg⟩ : β) ∈ N.closure (e.image C) := by
  let fg : β := e.toEquiv ⟨g, hg⟩
  have hfg : fg ∈ N.E := (e.toEquiv ⟨g, hg⟩).2
  change fg ∈ N.closure (e.image C)
  by_cases hgC : g ∈ C
  · exact N.mem_closure_of_mem' ⟨_, ⟨⟨g, hg⟩, hgC, rfl⟩, rfl⟩ hfg
  · obtain ⟨C₀, hC₀sub, hC₀, hgC₀⟩ := exists_isCircuit_of_mem_closure hgcl hgC
    have hC₀' : N.IsCircuit (e.image C₀) := isCircuit_image_of_iso e hC₀
    have hfgC₀ : fg ∈ e.image C₀ := ⟨_, ⟨⟨g, hg⟩, hgC₀, rfl⟩, rfl⟩
    have hsub : e.image C₀ \ {fg} ⊆ e.image C := by
      rintro z ⟨⟨_, ⟨x, hxC₀, rfl⟩, rfl⟩, hzne⟩
      have hxg : (x : α) ≠ g := fun h ↦
        hzne (congrArg Subtype.val (congrArg e.toEquiv (Subtype.ext h)))
      rcases hC₀sub hxC₀ with h1 | hxC
      · exact False.elim (hxg h1)
      · exact ⟨_, ⟨x, hxC, rfl⟩, rfl⟩
    exact N.closure_subset_closure hsub (hC₀'.mem_closure_sdiff_singleton_of_mem hfgC₀)

lemma isFreer_iff_of_iso {N : Matroid β} (e : M.Iso N) (hf : f ∈ M.E) (hg : g ∈ M.E) :
    IsFreer N (e.toEquiv ⟨f, hf⟩ : β) (e.toEquiv ⟨g, hg⟩ : β) ↔ IsFreer M f g := by
  let ff : β := e.toEquiv ⟨f, hf⟩
  let fg : β := e.toEquiv ⟨g, hg⟩
  have hff : ff ∈ N.E := (e.toEquiv ⟨f, hf⟩).2
  have hfg : fg ∈ N.E := (e.toEquiv ⟨g, hg⟩).2
  have hne_iff : ff ≠ fg ↔ f ≠ g := by
    constructor
    · intro h heq
      subst heq
      exact h rfl
    · intro h heq
      exact h (congrArg Subtype.val (e.toEquiv.injective (Subtype.ext heq)))
  refine ⟨fun hN ↦ ⟨hf, hg, hne_iff.mp hN.2.2.1, fun C hC hfC ↦ ?_⟩,
    fun hM ↦ ⟨hff, hfg, hne_iff.mpr hM.2.2.1, fun C hC hffC ↦ ?_⟩⟩
  · have hfgcl := hN.2.2.2 (e.image C) (isCircuit_image_of_iso e hC)
      ⟨_, ⟨⟨f, hf⟩, hfC, rfl⟩, rfl⟩
    have h1 := mem_closure_image_of_iso e.symm hfg hfgcl
    have hsymm_f : (e.symm.toEquiv ⟨fg, hfg⟩ : α) = g := by
      have : e.symm.toEquiv ⟨fg, hfg⟩ = ⟨g, hg⟩ := by
        apply e.toEquiv.injective
        exact Subtype.ext (by simp [fg])
      exact congrArg Subtype.val this
    rw [hsymm_f, e.symm_image_image hC.subset_ground] at h1
    exact h1
  · let C₁ : Set α := e.symm.image C
    have hC₁img : e.image C₁ = C := e.image_symm_image hC.subset_ground
    have hC₁ : M.IsCircuit C₁ := isCircuit_image_of_iso e.symm hC
    have hsymm_ff : e.symm.toEquiv ⟨ff, hff⟩ = ⟨f, hf⟩ := by
      apply e.toEquiv.injective
      exact Subtype.ext (by simp [ff])
    have hfC₁ : f ∈ C₁ := ⟨_, ⟨⟨ff, hff⟩, hffC, rfl⟩, congrArg Subtype.val hsymm_ff⟩
    have h1 := mem_closure_image_of_iso e hg (hM.2.2.2 C₁ hC₁ hfC₁)
    rwa [hC₁img] at h1

end FreedomAndClones

section Truncation

variable {α : Type*} {M : Matroid α} {f g : α}

/-- Iterated truncation `τ^i(M)` defined recursively by `τ^0(M) = M` and
`τ^(i+1)(M) = τ(τ^i(M))`, where `τ(N) = N.truncation (N.rank - 1)`. -/
noncomputable def truncIter (M : Matroid α) : ℕ → Matroid α
  | 0 => M
  | i + 1 => (truncIter M i).truncation ((truncIter M i).rank - 1)

@[simp] lemma truncIter_zero (M : Matroid α) : truncIter M 0 = M := by
  unfold truncIter
  rfl

lemma truncIter_succ (M : Matroid α) (i : ℕ) :
    truncIter M (i + 1) = (truncIter M i).truncation ((truncIter M i).rank - 1) := by
  conv_lhs => unfold truncIter

lemma truncIter_eq_truncation (M : Matroid α) [RankFinite M] (i : ℕ) :
    truncIter M i = M.truncation (M.rank - i) := by
  induction i with
  | zero =>
    rw [truncIter_zero, Nat.sub_zero, truncation_eq_self M le_rfl]
  | succ i ih =>
    rw [truncIter_succ, ih, truncation_rank_eq, min_eq_right (Nat.sub_le M.rank i),
      truncation_truncation, min_eq_right (Nat.sub_le (M.rank - i) 1), Nat.sub_sub]

@[simp] lemma truncIter_E (M : Matroid α) (i : ℕ) : (truncIter M i).E = M.E := by
  induction i with
  | zero => rw [truncIter_zero]
  | succ i ih => rw [truncIter_succ, truncation_ground, ih]

instance instFiniteTruncIter (M : Matroid α) [M.Finite] (i : ℕ) : (truncIter M i).Finite :=
  ⟨by rw [truncIter_E]; exact M.ground_finite⟩

instance instRankFiniteTruncIter (M : Matroid α) [RankFinite M] (i : ℕ) :
    RankFinite (truncIter M i) := by
  cases i with
  | zero => rw [truncIter_zero]; infer_instance
  | succ i => rw [truncIter_succ]; infer_instance

lemma truncIter_rank (M : Matroid α) [RankFinite M] (i : ℕ) :
    (truncIter M i).rank = M.rank - i := by
  rw [truncIter_eq_truncation, truncation_rank_eq, min_eq_right (Nat.sub_le M.rank i)]

lemma IsFreer.truncIter (h : IsFreer M f g) (i : ℕ) : IsFreer (truncIter M i) f g := by
  induction i with
  | zero => rwa [truncIter_zero]
  | succ i ih =>
    rw [truncIter_succ]
    exact ih.truncation _

theorem isHyperplane_truncation_iff [RankFinite M] {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ M.rank)
    {H : Set α} :
    (M.truncation k).IsHyperplane H ↔ M.IsFlat H ∧ M.rk H = k - 1 := by
  rw [(M.truncation k).isHyperplane_iff_rk_add_one_eq_rank, truncation_rk_eq, truncation_rank_eq,
    truncation_isFlat_iff, min_eq_right hkr]
  constructor
  · rintro ⟨rfl | ⟨hF, _⟩, hrk⟩
    · rw [rk_ground] at hrk
      omega
    · refine ⟨hF, ?_⟩
      omega
  · rintro ⟨hF, hrk⟩
    refine ⟨Or.inr ⟨hF, by omega⟩, by omega⟩

private lemma truncation_rk_eq_of_finite (M : Matroid α) (k : ℕ) {X : Set α} (hX : X.Finite) :
    (M.truncation k).rk X = min (M.rk X) k := by
  rw [rk_def, truncation_eRk_eq, ← cast_rk_eq (M.isRkFinite_of_finite hX)]
  rcases le_total (M.rk X) k with hle | hle
  · rw [min_eq_left (Nat.cast_le.mpr hle), min_eq_left hle, ENat.toNat_natCast]
  · rw [min_eq_right (Nat.cast_le.mpr hle), min_eq_right hle, ENat.toNat_natCast]

theorem parallel_truncation_iff {k : ℕ} (hk : 2 ≤ k) {x y : α} :
    (M.truncation k).Parallel x y ↔ M.Parallel x y := by
  rw [parallel_iff_rk, parallel_iff_rk,
    truncation_rk_eq_of_finite M k (finite_singleton x),
    truncation_rk_eq_of_finite M k (finite_singleton y),
    truncation_rk_eq_of_finite M k ((finite_singleton y).insert x)]
  have hle1 : M.rk {x} ≤ 1 := by
    calc M.rk {x} ≤ ({x} : Set α).ncard := M.rk_le_ncard (finite_singleton x)
      _ = 1 := ncard_singleton x
  have hle2 : M.rk {y} ≤ 1 := by
    calc M.rk {y} ≤ ({y} : Set α).ncard := M.rk_le_ncard (finite_singleton y)
      _ = 1 := ncard_singleton y
  have hle12 : M.rk {x, y} ≤ 2 := by
    calc M.rk {x, y} ≤ ({x, y} : Set α).ncard := M.rk_le_ncard ((finite_singleton y).insert x)
      _ ≤ 2 := (ncard_insert_le x {y}).trans (by simp)
  rw [min_eq_left (hle1.trans (by omega)), min_eq_left (hle2.trans (by omega)),
    min_eq_left (hle12.trans hk)]

end Truncation

end Papers.arxiv_2501_15606
