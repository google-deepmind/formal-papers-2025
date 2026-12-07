module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Mynard, "On (pre)-approach
   spaces within convergence approach spaces", arXiv:2506.10951v1,
   https://arxiv.org/abs/2506.10951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.ConvergenceFramePoints
public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import PaperLib.Topology.ApproachSpace.ConvergenceMetric
public import PaperLib.Topology.ApproachSpace.Pointfree
public import Papers.arxiv_2506_10951.Defs


/-!
# Point Space of `V^X`, Functor Diagram `C = pt ∘ V^{(-)}`, and Euclidean Refutation

This module formalizes Theorem 7 from Section 3.1 of Frédéric Mynard, *"On (pre)-approach spaces
within convergence approach spaces"* (`arXiv:2506.10951v1`, lines 1310–1328), together with the
finite-depth limit-space property for `pt(V^X)` and the explicit refutation on Euclidean `ℝ` of
identifying `pt(V^ℝ)` with `(ℝ × [0, 1], ξ)`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms.

## Main declarations

- `Papers.arxiv_2506_10951.exists_pt_theta_singleton`,
  `Papers.arxiv_2506_10951.pt_theta_singleton_unique`,
  `Papers.arxiv_2506_10951.pt_not_const_sSup`,
  `Papers.arxiv_2506_10951.ptUnitFunEquiv`,
  `Papers.arxiv_2506_10951.pointUnitFunEquiv`,
  `Papers.arxiv_2506_10951.mem_ptLimit_pointfreeLimit_iff`: canonical identifications
  `Locale.PT (X → unitInterval) ≃ X × Set.Iio (1 : unitInterval)` and
  `(pointfreeLimit X).Point ≃ X × Set.Iio (1 : unitInterval)`, and the convergence
  characterization in `(pointfreeLimit X).ptLimit`.
- `Papers.arxiv_2506_10951.isInitial_pointUnitFunEquiv`,
  `Papers.arxiv_2506_10951.isInitial_pointUnitFunEquiv_symm`,
  `Papers.arxiv_2506_10951.limit_eq_sSup_ptLimit`,
  `Papers.arxiv_2506_10951.ptFunLimit_injective`: initiality equivalence
  `(pointfreeLimit X).ptLimit ≅ ptFunLimit X`, recovery of `limit F x` from
  `(pointfreeLimit X).ptLimit`, and object injectivity of `ptFunLimit`.
- `Papers.arxiv_2506_10951.ptCompMap`,
  `Papers.arxiv_2506_10951.pointUnitFunEquiv_ptCompMap`,
  `Papers.arxiv_2506_10951.ptCompMap_eq_ptMap`,
  `Papers.arxiv_2506_10951.ptCompMap_id`,
  `Papers.arxiv_2506_10951.ptCompMap_comp`,
  `Papers.arxiv_2506_10951.ptCompMap_injective`,
  `Papers.arxiv_2506_10951.isContraction_iff_isContinuous_ptCompMap`,
  `Papers.arxiv_2506_10951.isContraction_iff_isContinuous_ptFunLimit`: functoriality,
  commutativity with `pt ∘ V^{(-)}`, and embedding characterization for the diagram
  `C = pt ∘ V^{(-)} : Cap → Conv`.
- `Papers.arxiv_2506_10951.isLimitSpace_ptFunLimit_of_isFiniteDepth`,
  `Papers.arxiv_2506_10951.isLimitSpace_ptLimit_of_isFiniteDepth`:
  `FilterConvergence.IsLimitSpace` property of `ptFunLimit X` and `(pointfreeLimit X).ptLimit`
  whenever `[IsFiniteDepth X]`.
- `Papers.arxiv_2506_10951.thm7Limit_real_zero_one_pure_property`,
  `Papers.arxiv_2506_10951.not_pure_transitive_ptLimit_pointfreeLimit_real`,
  `Papers.arxiv_2506_10951.no_initial_equiv_ptLimit_thm7Limit_real`,
  `Papers.arxiv_2506_10951.no_bicontinuous_equiv_ptLimit_thm7Limit_real`: refutation of
  `pt(V^ℝ) ≅ (ℝ × [0, 1], ξ)` on Euclidean `ℝ`.

## Source correspondence

- `APinCaprevisedApril25.tex` (`arXiv:2506.10951v1`), §3.1
  (lines 1310–1328): Theorem 7 (`pt(V^X)`, diagram `C = pt ∘ V^{(-)} : Cap → Conv`, embedding
  property).

## Formalization notes

- Lines 1310–1328: the source text identifies `pt(V^X)` with `(X × [0, 1], ξ)` (`thm7Limit X`)
  rather than `X × [0, 1)` (`ptFunLimit X`). Because `1 = ⨆ {t : unitInterval | t < 1}` in the
  frame `X → unitInterval`, every locale point has threshold `< 1`, giving
  `(pointfreeLimit X).Point ≃ X × Set.Iio (1 : unitInterval)` (`pointUnitFunEquiv`). On Euclidean
  `ℝ`, `(0, 1)` satisfies pure-convergence transitivity in `thm7Limit ℝ` whereas no point of
  `(pointfreeLimit ℝ).ptLimit` does, so no initial or bicontinuous bijection exists with
  `thm7Limit ℝ`.
-/

public section

namespace Papers.arxiv_2506_10951

open Filter Topology Topology.ConvergenceApproachSpace Order Order.ConvergenceFrame

section Points

private lemma iSup_theta_singleton {X : Type*} :
    (⊤ : X → unitInterval) = ⨆ x : X, theta ({x} : Set X) := by
  funext y
  rw [Pi.top_apply, iSup_apply]
  apply le_antisymm _ le_top
  change (1 : unitInterval) ≤ ⨆ x : X, theta ({x} : Set X) y
  rw [← theta_apply_mem (Set.mem_singleton y)]
  exact le_iSup (fun x : X ↦ theta ({x} : Set X) y) y

/-- Every locale point of `X → unitInterval` holds at `theta {x}` for some `x : X`. -/
lemma exists_pt_theta_singleton {X : Type*} (φ : Locale.PT (X → unitInterval)) :
    ∃ x : X, φ (theta {x}) := by
  have htop : φ (⨆ x : X, theta ({x} : Set X)) := by
    rw [← iSup_theta_singleton, TopHomClass.map_top]
    trivial
  rw [_root_.map_iSup, iSup_Prop_eq] at htop
  exact htop

/-- At most one singleton indicator `theta {x}` can satisfy a locale point
`φ : Locale.PT (X → unitInterval)`. -/
lemma pt_theta_singleton_unique {X : Type*} (φ : Locale.PT (X → unitInterval))
    {x y : X} (hx : φ (theta {x})) (hy : φ (theta {y})) : x = y := by
  by_contra hne
  have hinter : ({x} : Set X) ∩ {y} = ∅ := Set.singleton_inter_eq_empty.mpr hne
  have hinf : theta ({x} : Set X) ⊓ theta {y} = ⊥ := by
    rw [← theta_inter, hinter, theta_empty]
  have hbot : φ ⊥ := by
    rw [← hinf, InfHomClass.map_inf]
    exact ⟨hx, hy⟩
  rw [BotHomClass.map_bot] at hbot
  exact hbot

private lemma pt_const_eq_of_theta_singleton {X : Type*} (φ : Locale.PT (X → unitInterval))
    {x : X} (hx : φ (theta {x})) (f : X → unitInterval) :
    φ f ↔ φ (fun _ : X ↦ f x) := by
  have heq : f ⊓ theta {x} = (fun _ : X ↦ f x) ⊓ theta {x} := by
    funext y
    by_cases hy : y = x
    · subst hy
      rw [Pi.inf_apply, Pi.inf_apply]
    · rw [Pi.inf_apply, Pi.inf_apply,
        theta_apply_notMem (Set.notMem_singleton_iff.mpr hy)]
      exact (min_eq_right bot_le).trans (min_eq_right bot_le).symm
  calc
    φ f ↔ φ f ∧ φ (theta {x}) := (and_iff_left hx).symm
    _ ↔ φ (f ⊓ theta {x}) := by rw [InfHomClass.map_inf]; rfl
    _ ↔ φ ((fun _ : X ↦ f x) ⊓ theta {x}) := by rw [heq]
    _ ↔ φ (fun _ : X ↦ f x) ∧ φ (theta {x}) := by rw [InfHomClass.map_inf]; rfl
    _ ↔ φ (fun _ : X ↦ f x) := and_iff_left hx

private lemma const_sSup_eq {X : Type*} (S : Set unitInterval) :
    (fun _ : X ↦ sSup S) = sSup ((fun t (_ : X) ↦ t) '' S) := by
  funext y
  rw [sSup_apply]
  apply le_antisymm
  · refine sSup_le fun t ht ↦ ?_
    exact le_iSup (fun (g : ((fun t (_ : X) ↦ t) '' S)) ↦ g.1 y)
      ⟨fun _ ↦ t, t, ht, rfl⟩
  · refine iSup_le fun g ↦ ?_
    rcases g.2 with ⟨t, ht, hg⟩
    rw [← hg]
    exact le_sSup ht

/-- A locale point `φ : Locale.PT (X → unitInterval)` cannot hold at the constant function
`fun _ ↦ sSup {t | ¬ φ (fun _ ↦ t)}`. -/
lemma pt_not_const_sSup {X : Type*} (φ : Locale.PT (X → unitInterval)) :
    ¬ φ (fun _ : X ↦ sSup {t : unitInterval | ¬ φ (fun _ : X ↦ t)}) := by
  let S : Set unitInterval := {t : unitInterval | ¬ φ (fun _ : X ↦ t)}
  intro h
  rw [const_sSup_eq, sSupHomClass.map_sSup] at h
  change sSup (φ '' ((fun t (_ : X) ↦ t) '' S)) at h
  rw [sSup_Prop_eq] at h
  rcases h with ⟨p, ⟨g, ⟨t, ht, rfl⟩, rfl⟩, hp⟩
  exact ht hp

private lemma pt_const_iff_lt {X : Type*} (φ : Locale.PT (X → unitInterval))
    (t : unitInterval) :
    φ (fun _ : X ↦ t) ↔ sSup {s : unitInterval | ¬ φ (fun _ : X ↦ s)} < t := by
  let v : unitInterval := sSup {s : unitInterval | ¬ φ (fun _ : X ↦ s)}
  constructor
  · intro ht
    refine lt_of_not_ge fun htv ↦ pt_not_const_sSup φ ?_
    have hle : (fun _ : X ↦ t) ≤ fun _ : X ↦ v := fun _ ↦ htv
    exact OrderHomClass.mono φ hle ht
  · intro hvt
    by_contra hnt
    exact not_le_of_gt hvt (le_sSup hnt)

/-- Canonical bijection `Locale.PT (X → unitInterval) ≃ X × Set.Iio (1 : unitInterval)`
identifying locale points of `V^X` with `X × [0, 1)`. -/
noncomputable def ptUnitFunEquiv (X : Type*) :
    Locale.PT (X → unitInterval) ≃ X × Set.Iio (1 : unitInterval) where
  toFun φ := by
    classical
    let x := Classical.choose (exists_pt_theta_singleton φ)
    let v : unitInterval := sSup {t : unitInterval | ¬ φ (fun _ : X ↦ t)}
    have hv : v < 1 := by
      refine lt_of_le_of_ne le_top fun h1 ↦ pt_not_const_sSup φ ?_
      change φ (fun _ : X ↦ v)
      rw [h1]
      change φ ⊤
      rw [TopHomClass.map_top]
      trivial
    exact (x, ⟨v, hv⟩)
  invFun p :=
    { toFun f := p.2.1 < f p.1
      map_inf' f g := propext (by simp only [Pi.inf_apply, lt_inf_iff]; rfl)
      map_top' := propext (iff_true_intro p.2.2)
      map_sSup' S := propext (by
        change p.2.1 < (sSup S) p.1 ↔ sSup ((fun f ↦ p.2.1 < f p.1) '' S)
        rw [sSup_apply, sSup_Prop_eq, lt_iSup_iff]
        simp only [Subtype.exists, Set.mem_image, exists_prop, exists_exists_and_eq_and]) }
  left_inv φ := by
    classical
    ext f
    change (sSup {t : unitInterval | ¬ φ (fun _ : X ↦ t)}) <
        f (Classical.choose (exists_pt_theta_singleton φ)) ↔ φ f
    have hx := Classical.choose_spec (exists_pt_theta_singleton φ)
    rw [← pt_const_iff_lt φ, ← pt_const_eq_of_theta_singleton φ hx f]
  right_inv p := by
    rcases p with ⟨x, ⟨v, hv⟩⟩
    classical
    refine Prod.ext ?_ ?_
    · refine pt_theta_singleton_unique _
        (Classical.choose_spec (exists_pt_theta_singleton _)) ?_
      change v < theta ({x} : Set X) x
      rw [theta_apply_mem (Set.mem_singleton x)]
      exact hv
    · refine Subtype.ext ?_
      change sSup {t : unitInterval | ¬ v < t} = v
      exact le_antisymm (sSup_le fun t ht ↦ not_lt.mp ht)
        (le_sSup (not_lt_of_ge le_rfl))

/-- Inverse evaluation formula for `ptUnitFunEquiv`. -/
@[simp]
lemma ptUnitFunEquiv_symm_apply (X : Type*) (x : X) (v : Set.Iio (1 : unitInterval))
    (f : X → unitInterval) :
    (ptUnitFunEquiv X).symm (x, v) f ↔ v.1 < f x := Iff.rfl

/-- Membership characterization of `ptUnitFunEquiv`: `φ f ↔ v < f x` where
`(x, v) = ptUnitFunEquiv X φ`. -/
lemma mem_ptUnitFunEquiv_iff (X : Type*) (φ : Locale.PT (X → unitInterval))
    (f : X → unitInterval) :
    φ f ↔ (ptUnitFunEquiv X φ).2.1 < f (ptUnitFunEquiv X φ).1 := by
  have hsymm : (ptUnitFunEquiv X).symm (ptUnitFunEquiv X φ) = φ :=
    (ptUnitFunEquiv X).left_inv φ
  conv_lhs => rw [← hsymm]
  exact Iff.rfl

/-- Canonical bijection `(pointfreeLimit X).Point ≃ X × Set.Iio (1 : unitInterval)` identifying
convergence-frame points of `V^X` with `X × [0, 1)`. -/
@[expose]
noncomputable def pointUnitFunEquiv (X : Type*) [ConvergenceApproachSpace X] :
    (pointfreeLimit X).Point ≃ X × Set.Iio (1 : unitInterval) where
  toFun p := ptUnitFunEquiv X p.1
  invFun q :=
    ⟨(ptUnitFunEquiv X).symm q, by
      rcases q with ⟨x, v⟩
      change (ptUnitFunEquiv X).symm (x, v)
        ((pointfreeLimit X).lim
          (Order.ProperPFilter.ofFrameHom ((ptUnitFunEquiv X).symm (x, v))))
      rw [ptUnitFunEquiv_symm_apply, pointfreeLimit_lim]
      have hpre : thetaPreimage
          (Order.ProperPFilter.ofFrameHom ((ptUnitFunEquiv X).symm (x, v))) = pure x := by
        ext A
        rw [mem_thetaPreimage_iff, Order.ProperPFilter.mem_ofFrameHom_iff,
          ptUnitFunEquiv_symm_apply, Filter.mem_pure]
        by_cases hx : x ∈ A
        · rw [theta_apply_mem hx]
          exact iff_of_true v.2 hx
        · rw [theta_apply_notMem hx]
          exact iff_of_false (not_lt_of_ge bot_le) hx
      rw [hpre, limit_pure_self]
      exact v.2⟩
  left_inv p := Subtype.ext ((ptUnitFunEquiv X).left_inv p.1)
  right_inv q := (ptUnitFunEquiv X).right_inv q

/-- Underlying locale-point evaluation of `pointUnitFunEquiv`. -/
@[simp]
lemma pointUnitFunEquiv_apply (X : Type*) [ConvergenceApproachSpace X]
    (p : (pointfreeLimit X).Point) :
    pointUnitFunEquiv X p = ptUnitFunEquiv X p.1 := rfl

/-- Inverse evaluation formula for `pointUnitFunEquiv`. -/
@[simp]
lemma pointUnitFunEquiv_symm_apply_coe (X : Type*) [ConvergenceApproachSpace X] (x : X)
    (v : Set.Iio (1 : unitInterval)) (f : X → unitInterval) :
    ((pointUnitFunEquiv X).symm (x, v)).1 f ↔ v.1 < f x := by
  change (ptUnitFunEquiv X).symm (x, v) f ↔ v.1 < f x
  exact ptUnitFunEquiv_symm_apply X x v f

/-- Characterization of convergence in `(pointfreeLimit X).ptLimit`: `p ∈ ptLimit F` iff
`v < limit (map (Prod.fst ∘ pointUnitFunEquiv X) F) x` where `(x, v) = pointUnitFunEquiv X p`. -/
theorem mem_ptLimit_pointfreeLimit_iff {X : Type*} [ConvergenceApproachSpace X]
    (F : Filter ((pointfreeLimit X).Point)) (p : (pointfreeLimit X).Point) :
    p ∈ (pointfreeLimit X).ptLimit F ↔
      (pointUnitFunEquiv X p).2.1 <
        limit (Filter.map (Prod.fst ∘ pointUnitFunEquiv X) F)
          (pointUnitFunEquiv X p).1 := by
  by_cases hF : F.NeBot
  · rw [ConvergenceFrame.mem_ptLimit_iff_of_neBot (pointfreeLimit X) hF, pointfreeLimit_lim]
    have hmem : p.1 (limit (thetaPreimage ((pointfreeLimit X).circFilter F hF))) ↔
        (pointUnitFunEquiv X p).2.1 <
          limit (thetaPreimage ((pointfreeLimit X).circFilter F hF))
            (pointUnitFunEquiv X p).1 := by
      rw [pointUnitFunEquiv_apply, mem_ptUnitFunEquiv_iff]
    rw [hmem]
    have hpre : thetaPreimage ((pointfreeLimit X).circFilter F hF) =
        Filter.map (Prod.fst ∘ pointUnitFunEquiv X) F := by
      ext A
      rw [mem_thetaPreimage_iff, ConvergenceFrame.mem_circFilter_iff, Filter.mem_map]
      have hset : {q : (pointfreeLimit X).Point | q.1 (theta A)} =
          (Prod.fst ∘ pointUnitFunEquiv X) ⁻¹' A := by
        ext q
        change q.1 (theta A) ↔ (pointUnitFunEquiv X q).1 ∈ A
        rw [pointUnitFunEquiv_apply, mem_ptUnitFunEquiv_iff]
        by_cases hq : (pointUnitFunEquiv X q).1 ∈ A
        · rw [pointUnitFunEquiv_apply] at hq
          rw [theta_apply_mem hq]
          exact iff_of_true (ptUnitFunEquiv X q.1).2.2 hq
        · rw [pointUnitFunEquiv_apply] at hq
          rw [theta_apply_notMem hq]
          exact iff_of_false (not_lt_of_ge bot_le) hq
      rw [hset]
    rw [hpre]
  · have hbot : F = ⊥ := Filter.not_neBot.mp hF
    subst hbot
    rw [Filter.map_bot, limit_bot]
    refine iff_of_true (fun hne ↦ absurd rfl hne.ne) (pointUnitFunEquiv X p).2.2

end Points

section Theorem7AndDiagram

/-- `pointUnitFunEquiv X` is an initial bijection from `(pointfreeLimit X).ptLimit` to
`ptFunLimit X`. -/
theorem isInitial_pointUnitFunEquiv (X : Type*) [ConvergenceApproachSpace X] :
    FilterConvergence.IsInitial (pointfreeLimit X).ptLimit (ptFunLimit X)
      (pointUnitFunEquiv X) := by
  intro F p
  rw [mem_ptLimit_pointfreeLimit_iff, mem_ptFunLimit_iff, Filter.map_map]

/-- `(pointUnitFunEquiv X).symm` is an initial bijection from `ptFunLimit X` to
`(pointfreeLimit X).ptLimit`. -/
theorem isInitial_pointUnitFunEquiv_symm (X : Type*) [ConvergenceApproachSpace X] :
    FilterConvergence.IsInitial (ptFunLimit X) (pointfreeLimit X).ptLimit
      (pointUnitFunEquiv X).symm := by
  intro F q
  have h := isInitial_pointUnitFunEquiv X (F := Filter.map (pointUnitFunEquiv X).symm F)
    (x := (pointUnitFunEquiv X).symm q)
  rw [Filter.map_map, Equiv.self_comp_symm, Filter.map_id, Equiv.apply_symm_apply] at h
  exact h.symm

private lemma sSup_Iio_unitInterval (a : unitInterval) :
    sSup {v : unitInterval | v < a} = a := by
  apply le_antisymm
  · exact sSup_le fun _ hv ↦ hv.le
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between (Subtype.coe_lt_coe.mpr hlt)
    let rI : unitInterval := ⟨r, (unitInterval.nonneg _).trans hr1.le,
      hr2.le.trans (unitInterval.le_one _)⟩
    have hrI_lt : rI < a := Subtype.coe_lt_coe.mp hr2
    have hle : (rI : ℝ) ≤ ((sSup {v : unitInterval | v < a} : unitInterval) : ℝ) :=
      Subtype.coe_le_coe.mpr (le_sSup hrI_lt)
    exact not_lt_of_ge hle hr1

/-- Recovery of `limit F x` from `(pointfreeLimit X).ptLimit` via `pointUnitFunEquiv`. -/
theorem limit_eq_sSup_ptLimit {X : Type*} [ConvergenceApproachSpace X]
    (F : Filter X) (x : X) :
    limit F x = sSup {v : unitInterval | ∃ hv : v < 1,
      (pointUnitFunEquiv X).symm (x, ⟨v, hv⟩) ∈
        (pointfreeLimit X).ptLimit
          (Filter.map (fun y ↦ (pointUnitFunEquiv X).symm (y, ⟨0, zero_lt_one⟩)) F)} := by
  have hmap : Filter.map (Prod.fst ∘ pointUnitFunEquiv X)
      (Filter.map (fun y ↦ (pointUnitFunEquiv X).symm (y, ⟨0, zero_lt_one⟩)) F) = F := by
    rw [Filter.map_map]
    convert Filter.map_id
    funext y
    simp
  have hset : {v : unitInterval | ∃ hv : v < 1,
      (pointUnitFunEquiv X).symm (x, ⟨v, hv⟩) ∈
        (pointfreeLimit X).ptLimit
          (Filter.map (fun y ↦ (pointUnitFunEquiv X).symm (y, ⟨0, zero_lt_one⟩)) F)} =
      {v : unitInterval | v < limit F x} := by
    ext v
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    refine ⟨?_, fun hv ↦ ⟨lt_of_lt_of_le hv (unitInterval.le_one _), ?_⟩⟩
    · rintro ⟨hv, hmem⟩
      rw [mem_ptLimit_pointfreeLimit_iff, Equiv.apply_symm_apply, hmap] at hmem
      exact hmem
    · rw [mem_ptLimit_pointfreeLimit_iff, Equiv.apply_symm_apply, hmap]
      exact hv
  rw [hset, sSup_Iio_unitInterval]

/-- `ptFunLimit` is injective on `ConvergenceApproachSpace` structures on `X`. -/
theorem ptFunLimit_injective {X : Type*} {C₁ C₂ : ConvergenceApproachSpace X}
    (h : @ptFunLimit X C₁ = @ptFunLimit X C₂) : C₁ = C₂ := by
  refine ConvergenceApproachSpace.ext fun F ↦ funext fun x ↦ ?_
  have hmap : Filter.map Prod.fst
      (Filter.map (fun y : X ↦ (y, (⟨0, zero_lt_one⟩ : Set.Iio (1 : unitInterval)))) F) =
      F := by
    rw [Filter.map_map]
    rfl
  have hs : {v : unitInterval | v < @limit X C₁ F x} =
      {v : unitInterval | v < @limit X C₂ F x} := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have hv1 : v < 1 := lt_of_lt_of_le hv (unitInterval.le_one _)
      have hmem : (x, ⟨v, hv1⟩) ∈
          @ptFunLimit X C₁ (Filter.map (fun y ↦ (y, ⟨0, zero_lt_one⟩)) F) := by
        rw [mem_ptFunLimit_iff, hmap]
        exact hv
      rw [h, mem_ptFunLimit_iff, hmap] at hmem
      exact hmem
    · have hv1 : v < 1 := lt_of_lt_of_le hv (unitInterval.le_one _)
      have hmem : (x, ⟨v, hv1⟩) ∈
          @ptFunLimit X C₂ (Filter.map (fun y ↦ (y, ⟨0, zero_lt_one⟩)) F) := by
        rw [mem_ptFunLimit_iff, hmap]
        exact hv
      rw [← h, mem_ptFunLimit_iff, hmap] at hmem
      exact hmem
  rw [← sSup_Iio_unitInterval (@limit X C₁ F x), hs, sSup_Iio_unitInterval]

/-- Map on convergence-frame points `(pointfreeLimit X).Point → (pointfreeLimit Y).Point`
induced by an arbitrary map `f : X → Y` via precomposition with `compFrameHom f`. -/
@[expose]
noncomputable def ptCompMap {X Y : Type*} [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] (f : X → Y) (p : (pointfreeLimit X).Point) :
    (pointfreeLimit Y).Point :=
  ⟨p.1.comp (compFrameHom f), by
    let q := pointUnitFunEquiv X p
    have hpre : thetaPreimage
        (Order.ProperPFilter.ofFrameHom (p.1.comp (compFrameHom f))) = pure (f q.1) := by
      ext A
      rw [mem_thetaPreimage_iff, Order.ProperPFilter.mem_ofFrameHom_iff, FrameHom.comp_apply,
        compFrameHom_apply, mem_ptUnitFunEquiv_iff X p.1, Filter.mem_pure]
      change q.2.1 < (theta A ∘ f) q.1 ↔ f q.1 ∈ A
      by_cases hx : f q.1 ∈ A
      · rw [Function.comp_apply, theta_apply_mem hx]
        exact iff_of_true q.2.2 hx
      · rw [Function.comp_apply, theta_apply_notMem hx]
        exact iff_of_false (not_lt_of_ge bot_le) hx
    change p.1 (((pointfreeLimit Y).lim
      (Order.ProperPFilter.ofFrameHom (p.1.comp (compFrameHom f)))) ∘ f)
    rw [mem_ptUnitFunEquiv_iff X p.1]
    change q.2.1 < ((pointfreeLimit Y).lim
      (Order.ProperPFilter.ofFrameHom (p.1.comp (compFrameHom f))) ∘ f) q.1
    rw [Function.comp_apply, pointfreeLimit_lim, hpre, limit_pure_self]
    exact q.2.2⟩

/-- Evaluation of `ptCompMap` on underlying frame elements. -/
@[simp]
lemma ptCompMap_apply_coe {X Y : Type*} [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] (f : X → Y) (p : (pointfreeLimit X).Point)
    (g : Y → unitInterval) :
    (ptCompMap f p).1 g ↔ p.1 (g ∘ f) := Iff.rfl

/-- Action of `ptCompMap f` in `pointUnitFunEquiv` coordinates. -/
lemma pointUnitFunEquiv_ptCompMap {X Y : Type*} [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] (f : X → Y) (p : (pointfreeLimit X).Point) :
    pointUnitFunEquiv Y (ptCompMap f p) =
      (f (pointUnitFunEquiv X p).1, (pointUnitFunEquiv X p).2) := by
  refine (pointUnitFunEquiv Y).symm.injective ?_
  rw [Equiv.symm_apply_apply]
  refine Point.ext fun g ↦ ?_
  rw [ptCompMap_apply_coe, pointUnitFunEquiv_symm_apply_coe, pointUnitFunEquiv_apply,
    mem_ptUnitFunEquiv_iff, Function.comp_apply]

/-- When `f` is a contraction, `ptCompMap f` coincides definitionally with `ptMap` of
`compFrameHom f`. -/
lemma ptCompMap_eq_ptMap {X Y : Type*} [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] {f : X → Y} (hf : IsContraction f) :
    ptCompMap f =
      ConvergenceFrame.ptMap
        ⟨compFrameHom f, (isContraction_iff_isContinuous_compFrameHom f).mp hf⟩ :=
  rfl

/-- `ptCompMap` sends the identity map on `X` to the identity map on
`(pointfreeLimit X).Point`. -/
@[simp]
lemma ptCompMap_id (X : Type*) [ConvergenceApproachSpace X] :
    ptCompMap (id : X → X) = id := by
  ext p g
  exact Iff.rfl

/-- `ptCompMap` is functorial under function composition. -/
@[simp]
lemma ptCompMap_comp {X Y Z : Type*} [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] [ConvergenceApproachSpace Z] (g : Y → Z) (f : X → Y) :
    ptCompMap (g ∘ f) = ptCompMap g ∘ ptCompMap f := by
  ext p h
  exact Iff.rfl

/-- `ptCompMap` is injective on functions `X → Y`. -/
lemma ptCompMap_injective {X Y : Type*} [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] :
    Function.Injective (@ptCompMap X Y _ _) := by
  intro f g h
  funext x
  have hx := congrArg (fun p ↦ (pointUnitFunEquiv Y p).1)
    (congrFun h ((pointUnitFunEquiv X).symm (x, ⟨0, zero_lt_one⟩)))
  rwa [pointUnitFunEquiv_ptCompMap, pointUnitFunEquiv_ptCompMap,
    Equiv.apply_symm_apply] at hx

/-- Continuity equivalence for `C = pt ∘ V^{(-)}`: `f : X → Y` is a contraction iff `ptCompMap f`
is convergence-continuous from `(pointfreeLimit X).ptLimit` to `(pointfreeLimit Y).ptLimit`. -/
theorem isContraction_iff_isContinuous_ptCompMap {X Y : Type*} [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] (f : X → Y) :
    IsContraction f ↔
      FilterConvergence.IsContinuous (pointfreeLimit X).ptLimit (pointfreeLimit Y).ptLimit
        (ptCompMap f) := by
  refine ⟨fun hf ↦ ?_, fun hcont F x ↦ ?_⟩
  · rw [ptCompMap_eq_ptMap hf]
    exact ConvergenceFrame.isContinuous_ptMap
      ⟨compFrameHom f, (isContraction_iff_isContinuous_compFrameHom f).mp hf⟩
  · refine le_of_forall_lt fun v hv ↦ ?_
    have hv1 : v < 1 := lt_of_lt_of_le hv (unitInterval.le_one _)
    let vI : Set.Iio (1 : unitInterval) := ⟨v, hv1⟩
    let p : (pointfreeLimit X).Point := (pointUnitFunEquiv X).symm (x, vI)
    let F' : Filter ((pointfreeLimit X).Point) :=
      Filter.map (fun y ↦ (pointUnitFunEquiv X).symm (y, ⟨0, zero_lt_one⟩)) F
    have hmapX : Filter.map (Prod.fst ∘ pointUnitFunEquiv X) F' = F := by
      rw [Filter.map_map]
      convert Filter.map_id
      funext y
      simp
    have hmapY : Filter.map (Prod.fst ∘ pointUnitFunEquiv Y) (Filter.map (ptCompMap f) F') =
        Filter.map f F := by
      rw [Filter.map_map, Filter.map_map]
      congr 1
      funext y
      simp only [Function.comp_apply, pointUnitFunEquiv_ptCompMap, Equiv.apply_symm_apply]
    have hp : p ∈ (pointfreeLimit X).ptLimit F' := by
      rw [mem_ptLimit_pointfreeLimit_iff, Equiv.apply_symm_apply, hmapX]
      exact hv
    have hp' := hcont hp
    rw [mem_ptLimit_pointfreeLimit_iff, pointUnitFunEquiv_ptCompMap,
      Equiv.apply_symm_apply, hmapY] at hp'
    exact hp'

/-- Continuity equivalence in `ptFunLimit` coordinates: `f : X → Y` is a contraction iff
`Prod.map f id` is continuous from `ptFunLimit X` to `ptFunLimit Y`. -/
theorem isContraction_iff_isContinuous_ptFunLimit {X Y : Type*} [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] (f : X → Y) :
    IsContraction f ↔
      FilterConvergence.IsContinuous (ptFunLimit X) (ptFunLimit Y) (Prod.map f id) := by
  rw [isContraction_iff_isContinuous_ptCompMap]
  refine ⟨fun h F q hq ↦ ?_, fun h F p hp ↦ ?_⟩
  · have hp := (isInitial_pointUnitFunEquiv_symm X).mp hq
    have hp' := h hp
    have hmap : Filter.map (Prod.fst ∘ pointUnitFunEquiv Y)
        (Filter.map (ptCompMap f) (Filter.map (pointUnitFunEquiv X).symm F)) =
        Filter.map (Prod.fst ∘ Prod.map f id) F := by
      rw [Filter.map_map, Filter.map_map]
      congr 1
      funext r
      simp only [Function.comp_apply, pointUnitFunEquiv_ptCompMap, Equiv.apply_symm_apply,
        Prod.map_fst]
    rw [mem_ptLimit_pointfreeLimit_iff, pointUnitFunEquiv_ptCompMap, Equiv.apply_symm_apply,
      hmap] at hp'
    exact hp'
  · have hq : pointUnitFunEquiv X p ∈ ptFunLimit X (Filter.map (pointUnitFunEquiv X) F) :=
      (isInitial_pointUnitFunEquiv X).mp hp
    have hq' := h hq
    rw [mem_ptFunLimit_iff, Filter.map_map, Filter.map_map] at hq'
    have hmap : Filter.map ((Prod.fst ∘ Prod.map f id) ∘ pointUnitFunEquiv X) F =
        Filter.map (Prod.fst ∘ pointUnitFunEquiv Y) (Filter.map (ptCompMap f) F) := by
      rw [Filter.map_map]
      congr 1
      funext r
      simp only [Function.comp_apply, Prod.map_fst, pointUnitFunEquiv_ptCompMap]
    change (pointUnitFunEquiv X p).2.1 <
      limit (Filter.map ((Prod.fst ∘ Prod.map f id) ∘ pointUnitFunEquiv X) F)
        (f (pointUnitFunEquiv X p).1) at hq'
    rw [hmap] at hq'
    rw [mem_ptLimit_pointfreeLimit_iff, pointUnitFunEquiv_ptCompMap]
    exact hq'

/-- When `X` has finite depth, `ptFunLimit X` is a limit space. -/
theorem isLimitSpace_ptFunLimit_of_isFiniteDepth (X : Type*) [ConvergenceApproachSpace X]
    [IsFiniteDepth X] :
    FilterConvergence.IsLimitSpace (ptFunLimit X) := by
  refine ⟨isKentSpace_ptFunLimit X, fun F G q ⟨hqF, hqG⟩ ↦ ?_⟩
  rw [mem_ptFunLimit_iff, Filter.map_sup, IsFiniteDepth.limit_sup]
  exact lt_inf_iff.mpr ⟨hqF, hqG⟩

/-- When `X` has finite depth, `(pointfreeLimit X).ptLimit` is a limit space. -/
theorem isLimitSpace_ptLimit_of_isFiniteDepth (X : Type*) [ConvergenceApproachSpace X]
    [IsFiniteDepth X] :
    FilterConvergence.IsLimitSpace (pointfreeLimit X).ptLimit := by
  refine ⟨ConvergenceFrame.isKentSpace_ptLimit (pointfreeLimit X), ?_⟩
  intro F G p ⟨hpF, hpG⟩
  rw [mem_ptLimit_pointfreeLimit_iff, Filter.map_sup, IsFiniteDepth.limit_sup]
  rw [mem_ptLimit_pointfreeLimit_iff] at hpF hpG
  exact lt_inf_iff.mpr ⟨hpF, hpG⟩

end Theorem7AndDiagram

section RealWitnesses

attribute [local instance] ConvergenceApproachSpace.ofPseudoEMetricSpace

/-- In `(ℝ × unitInterval, thm7Limit ℝ)` for Euclidean `ℝ`, the point `(0, 1)` satisfies a
pure-convergence transitivity property on its fiber. -/
theorem thm7Limit_real_zero_one_pure_property :
    let p₀ : ℝ × unitInterval := ((0 : ℝ), (1 : unitInterval))
    ∀ q₁ q₂ : ℝ × unitInterval,
      p₀ ∈ thm7Limit ℝ (pure q₁) → p₀ ∈ thm7Limit ℝ (pure q₂) →
        q₁ ∈ thm7Limit ℝ (pure q₂) := by
  intro p₀ q₁ q₂ h₁ h₂
  rcases q₁ with ⟨x₁, v₁⟩
  rcases q₂ with ⟨x₂, v₂⟩
  rw [mem_thm7Limit_iff_one, Filter.map_pure, ofPseudoEMetricSpace_limit, Filter.unitLiminf_pure,
    expNegEDist_eq_one_iff, edist_eq_zero] at h₁ h₂
  subst h₁
  subst h₂
  refine ⟨fun hv₁ ↦ ?_, fun _ ↦ ?_⟩ <;>
    rw [Filter.map_pure, ofPseudoEMetricSpace_limit, Filter.unitLiminf_pure, edist_self,
      expNegEDist_zero]
  exact hv₁

/-- In `(pointfreeLimit ℝ).ptLimit` for Euclidean `ℝ`, no point satisfies the pure-convergence
transitivity property held by `(0, 1)` in `thm7Limit ℝ`. -/
theorem not_pure_transitive_ptLimit_pointfreeLimit_real :
    ∀ p : (pointfreeLimit ℝ).Point,
      ∃ q₁ q₂ : (pointfreeLimit ℝ).Point,
        p ∈ (pointfreeLimit ℝ).ptLimit (pure q₁) ∧
        p ∈ (pointfreeLimit ℝ).ptLimit (pure q₂) ∧
        q₁ ∉ (pointfreeLimit ℝ).ptLimit (pure q₂) := by
  intro p
  let x := (pointUnitFunEquiv ℝ p).1
  let v := (pointUnitFunEquiv ℝ p).2
  let vr : ℝ := (v.1 : unitInterval)
  have hvr0 : 0 ≤ vr := unitInterval.nonneg v.1
  have hvr1 : vr < 1 := Subtype.coe_lt_coe.mpr v.2
  let m : ℝ := (vr + 1) / 2
  have hm0 : 0 ≤ m := by dsimp only [m]; linarith
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hm_lt1 : m < 1 := by dsimp only [m]; linarith
  have hvm : vr < m := by dsimp only [m]; linarith
  let mI : Set.Iio (1 : unitInterval) :=
    ⟨⟨m, hm0, hm_lt1.le⟩, Subtype.coe_lt_coe.mp hm_lt1⟩
  let δ : ℝ := -Real.log m
  have hδ : 0 < δ := neg_pos.mpr (Real.log_neg hm_pos hm_lt1)
  let q₁ : (pointfreeLimit ℝ).Point := (pointUnitFunEquiv ℝ).symm (x + δ, mI)
  let q₂ : (pointfreeLimit ℝ).Point := (pointUnitFunEquiv ℝ).symm (x, ⟨0, zero_lt_one⟩)
  have hed : edist (x + δ) x = ENNReal.ofReal δ := by
    rw [edist_dist, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
  have hexp : expNegEDist (edist (x + δ) x) = mI.1 := by
    ext
    rw [hed, expNegEDist_def, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le]
    change Real.exp (-(-Real.log m)) = m
    rw [neg_neg, Real.exp_log hm_pos]
  refine ⟨q₁, q₂, ?_, ?_, ?_⟩
  · rw [mem_ptLimit_pointfreeLimit_iff, Filter.map_pure, Function.comp_apply,
      Equiv.apply_symm_apply, ofPseudoEMetricSpace_limit, Filter.unitLiminf_pure, hexp]
    exact Subtype.coe_lt_coe.mp hvm
  · rw [mem_ptLimit_pointfreeLimit_iff, Filter.map_pure, Function.comp_apply,
      Equiv.apply_symm_apply, ofPseudoEMetricSpace_limit, Filter.unitLiminf_pure, edist_self,
      expNegEDist_zero]
    exact v.2
  · rw [mem_ptLimit_pointfreeLimit_iff, Filter.map_pure, Function.comp_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, ofPseudoEMetricSpace_limit,
      Filter.unitLiminf_pure, edist_comm, hexp]
    exact lt_irrefl mI.1

/-- Refutation of `pt (V^ℝ) ≅ (ℝ × V, ξ)`: there is no bijection `(pointfreeLimit ℝ).Point ≃
ℝ × unitInterval` that is initial from `(pointfreeLimit ℝ).ptLimit` to `thm7Limit ℝ`. -/
theorem no_initial_equiv_ptLimit_thm7Limit_real :
    ¬ ∃ e : (pointfreeLimit ℝ).Point ≃ ℝ × unitInterval,
      FilterConvergence.IsInitial (pointfreeLimit ℝ).ptLimit (thm7Limit ℝ) e := by
  rintro ⟨e, he⟩
  let p : (pointfreeLimit ℝ).Point := e.symm ((0 : ℝ), (1 : unitInterval))
  obtain ⟨q₁, q₂, h₁, h₂, hnot⟩ := not_pure_transitive_ptLimit_pointfreeLimit_real p
  have he₁ : ((0 : ℝ), (1 : unitInterval)) ∈ thm7Limit ℝ (pure (e q₁)) := by
    have h := (@he (pure q₁) p).mp h₁
    rwa [Filter.map_pure, Equiv.apply_symm_apply] at h
  have he₂ : ((0 : ℝ), (1 : unitInterval)) ∈ thm7Limit ℝ (pure (e q₂)) := by
    have h := (@he (pure q₂) p).mp h₂
    rwa [Filter.map_pure, Equiv.apply_symm_apply] at h
  have he₁₂ := thm7Limit_real_zero_one_pure_property (e q₁) (e q₂) he₁ he₂
  have h₁₂ : q₁ ∈ (pointfreeLimit ℝ).ptLimit (pure q₂) :=
    (@he (pure q₂) q₁).mpr (by rwa [Filter.map_pure])
  exact hnot h₁₂

/-- There is no bicontinuous bijection between `(pointfreeLimit ℝ).Point` and
`ℝ × unitInterval` with respect to `thm7Limit ℝ`. -/
theorem no_bicontinuous_equiv_ptLimit_thm7Limit_real :
    ¬ ∃ e : (pointfreeLimit ℝ).Point ≃ ℝ × unitInterval,
      FilterConvergence.IsContinuous (pointfreeLimit ℝ).ptLimit (thm7Limit ℝ) e ∧
      FilterConvergence.IsContinuous (thm7Limit ℝ) (pointfreeLimit ℝ).ptLimit e.symm := by
  rintro ⟨e, hef, heg⟩
  refine no_initial_equiv_ptLimit_thm7Limit_real
    ⟨e, fun {F} {p} ↦ ⟨fun h ↦ hef h, fun h ↦ ?_⟩⟩
  have h' := heg h
  rwa [Filter.map_map, Equiv.symm_comp_self, Filter.map_id, Equiv.symm_apply_apply] at h'

end RealWitnesses

end Papers.arxiv_2506_10951
