module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2501_08151.SubgraphDegree

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Kruskal Spanning Trees, Tree Coordinates, and Ordered-Cone Integral Bounds

Combinatorial and measure-theoretic infrastructure for proving Hepp-sector convergence of Feynman
amplitudes in Section 2.2 (`prop:divergence_degree`, L1698–1701) of Yvain Bruned and Yingtong Hou,
*Renormalising Feynman diagrams with multi-indices* (`arXiv:2501.08151v3`), under standard Lean
axioms.

## Main declarations

- `kruskalTree`, `kruskalIdx`, `kruskalClosure`, `kruskalClosure_deg_pos`: greedy Kruskal spanning
  tree adapted to a Hepp edge permutation `σ`, component-closure edge filtration, and strict
  positivity of cumulative filtration degrees under `HasPosSubgraphDeg`.
- `exists_piSplit`, `exists_tree_change_of_vars`: Lebesgue-measure-preserving change of variables
  from vertex coordinates to a root coordinate and spanning-tree edge differences.
- `normCone`, `measurableSet_normCone`, `lintegral_normCone_le`: iterated radial Lebesgue integral
  bound over the ordered norm cone `{y | (∀ r, ‖y r‖ ≤ R) ∧ Monotone (‖y ·‖)}`.

## Source correspondence

- Hepp-sector spanning-tree estimate for `prop:divergence_degree` (`multi_indices_QFT.tex`,
  Section 2.2, L1698–1701)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators ENNReal
open MeasureTheory

public section

/-! ### Kruskal Spanning Tree and Component-Filtration Positivity -/

private theorem reachIn_insert {G : ConcreteDiagram} {T : Finset (Fin G.ne)} {e : Fin G.ne}
    {a b : Fin G.nv} :
    ReachIn G (insert e T) a b ↔
      ReachIn G T a b ∨
      (ReachIn G T a (edgeEnd₁ G e) ∧ ReachIn G T (edgeEnd₂ G e) b) ∨
      (ReachIn G T a (edgeEnd₂ G e) ∧ ReachIn G T (edgeEnd₁ G e) b) := by
  have heuv : ReachIn G (insert e T) (edgeEnd₁ G e) (edgeEnd₂ G e) :=
    Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self e T, isLink_edgeEnd G e⟩
  constructor
  · intro hr
    induction hr with
    | refl => exact Or.inl (reachIn_refl G T _)
    | @tail x y _ hstep ih =>
      obtain ⟨e', he', hl⟩ := hstep
      rcases Finset.mem_insert.mp he' with rfl | heT
      · have hx := hl.inc_left.eq_or_eq_of_isLink (isLink_edgeEnd G e')
        have hy := hl.inc_right.eq_or_eq_of_isLink (isLink_edgeEnd G e')
        have hne := G.ne_of_isLink hl
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hne
        · rcases ih with h | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h, reachIn_refl G T _⟩)
          · exact Or.inr (Or.inl ⟨h1, reachIn_refl G T _⟩)
          · exact Or.inl h1
        · rcases ih with h | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h, reachIn_refl G T _⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, reachIn_refl G T _⟩)
        · exact absurd rfl hne
      · have hxy : ReachIn G T x y := Relation.ReflTransGen.single ⟨e', heT, hl⟩
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h.trans hxy)
        · exact Or.inr (Or.inl ⟨h1, h2.trans hxy⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans hxy⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reachIn_mono (Finset.subset_insert e T) h
    · exact ((reachIn_mono (Finset.subset_insert e T) h1).trans heuv).trans
        (reachIn_mono (Finset.subset_insert e T) h2)
    · exact ((reachIn_mono (Finset.subset_insert e T) h1).trans (reachIn_symm heuv)).trans
        (reachIn_mono (Finset.subset_insert e T) h2)

private theorem fullCompCount_empty (G : ConcreteDiagram) : fullCompCount G ∅ = G.nv := by
  classical
  have h1 : ∀ v : Fin G.nv, compVerts G ∅ v = {v} := fun v ↦
    compVerts_of_not_active (by simp [mem_activeVerts])
  have h2 : (Finset.univ : Finset (Fin G.nv)).image (compVerts G ∅) =
      Finset.univ.image fun v : Fin G.nv ↦ ({v} : Finset (Fin G.nv)) := by
    ext C; simp [h1]
  rw [fullCompCount_def, h2,
    Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h]
  simp

private theorem fullCompCount_insert {G : ConcreteDiagram} {T : Finset (Fin G.ne)} {e : Fin G.ne}
    (hne : ¬ ReachIn G T (edgeEnd₁ G e) (edgeEnd₂ G e)) :
    fullCompCount G (insert e T) + 1 = fullCompCount G T := by
  classical
  let Cu := compVerts G T (edgeEnd₁ G e)
  let Cv := compVerts G T (edgeEnd₂ G e)
  let Cuv := Cu ∪ Cv
  have hneC : Cu ≠ Cv := fun h ↦ hne (compVerts_eq_iff.mp h)
  have hCuv : ∀ w : Fin G.nv,
      compVerts G (insert e T) w = if w ∈ Cuv then Cuv else compVerts G T w := by
    intro w; split_ifs with hw
    · ext z; simp only [mem_compVerts, reachIn_insert, Finset.mem_union, Cuv, Cu, Cv]
      rcases Finset.mem_union.mp hw with hwu | hwv
      · have hu := mem_compVerts.mp hwu
        refine ⟨?_, ?_⟩
        · rintro (hz | ⟨_, hvz⟩ | ⟨hwv, _⟩)
          · exact Or.inl (hu.trans hz)
          · exact Or.inr hvz
          · exact absurd (hu.trans hwv) hne
        · rintro (huz | hvz)
          · exact Or.inl ((reachIn_symm hu).trans huz)
          · exact Or.inr (Or.inl ⟨reachIn_symm hu, hvz⟩)
      · have hv := mem_compVerts.mp hwv
        refine ⟨?_, ?_⟩
        · rintro (hz | ⟨hwu, _⟩ | ⟨_, huz⟩)
          · exact Or.inr (hv.trans hz)
          · exact absurd ((reachIn_symm hwu).trans (reachIn_symm hv)) hne
          · exact Or.inl huz
        · rintro (huz | hvz)
          · exact Or.inr (Or.inr ⟨reachIn_symm hv, huz⟩)
          · exact Or.inl ((reachIn_symm hv).trans hvz)
    · ext z; simp only [mem_compVerts, reachIn_insert]
      have hwu : ¬ ReachIn G T w (edgeEnd₁ G e) := fun h ↦
        hw (Finset.mem_union_left _ (mem_compVerts.mpr (reachIn_symm h)))
      have hwv : ¬ ReachIn G T w (edgeEnd₂ G e) := fun h ↦
        hw (Finset.mem_union_right _ (mem_compVerts.mpr (reachIn_symm h)))
      refine ⟨fun h ↦ ?_, Or.inl⟩
      rcases h with h | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h
      · exact absurd h1 hwu
      · exact absurd h1 hwv
  let fcT := (Finset.univ : Finset (Fin G.nv)).image (compVerts G T)
  have hset : (Finset.univ : Finset (Fin G.nv)).image (compVerts G (insert e T)) =
      insert Cuv ((fcT.erase Cu).erase Cv) := by
    ext C
    simp only [fcT, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨w, rfl⟩; rw [hCuv w]; split_ifs with hw
      · exact Or.inl rfl
      · refine Or.inr ⟨?_, ?_, w, rfl⟩
        · exact fun h ↦ hw (Finset.mem_union_right _ (h ▸ mem_compVerts.mpr (reachIn_refl _ _ _)))
        · exact fun h ↦ hw (Finset.mem_union_left _ (h ▸ mem_compVerts.mpr (reachIn_refl _ _ _)))
    · rintro (rfl | ⟨hCv, hCu, w, rfl⟩)
      · refine ⟨edgeEnd₁ G e, ?_⟩
        have hmem1 : edgeEnd₁ G e ∈ Cuv :=
          Finset.mem_union_left _ (mem_compVerts.mpr (reachIn_refl _ _ _))
        rw [hCuv, ite_eq_left_iff.mpr fun h ↦ absurd hmem1 h]
      · refine ⟨w, ?_⟩
        have hnot : w ∉ Cuv := fun hw ↦ by
          rcases Finset.mem_union.mp hw with hwu | hwv
          · exact hCu (compVerts_eq_iff.mpr (reachIn_symm (mem_compVerts.mp hwu)))
          · exact hCv (compVerts_eq_iff.mpr (reachIn_symm (mem_compVerts.mp hwv)))
        rw [hCuv, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hnotmem : Cuv ∉ (fcT.erase Cu).erase Cv := by
    intro hm
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
    have hu : edgeEnd₁ G e ∈ compVerts G T w :=
      hw ▸ Finset.mem_union_left _ (mem_compVerts.mpr (reachIn_refl _ _ _))
    have hv : edgeEnd₂ G e ∈ compVerts G T w :=
      hw ▸ Finset.mem_union_right _ (mem_compVerts.mpr (reachIn_refl _ _ _))
    exact hne ((reachIn_symm (mem_compVerts.mp hu)).trans (mem_compVerts.mp hv))
  have hCu : Cu ∈ fcT := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hCv : Cv ∈ fcT.erase Cu :=
    Finset.mem_erase.mpr ⟨hneC.symm, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have hge2 : 2 ≤ fcT.card := by
    calc 2 = ({Cu, Cv} : Finset _).card := (Finset.card_pair hneC).symm
      _ ≤ fcT.card := Finset.card_le_card fun X hX ↦ by
        rcases Finset.mem_insert.mp hX with rfl | hX'
        · exact hCu
        · exact Finset.mem_singleton.mp hX' ▸ (Finset.mem_erase.mp hCv).2
  rw [fullCompCount_def, fullCompCount_def, hset, Finset.card_insert_of_notMem hnotmem,
    Finset.card_erase_of_mem hCv, Finset.card_erase_of_mem hCu]
  change fcT.card - 1 - 1 + 1 + 1 = fcT.card
  omega

private theorem exists_crossing_edge {G : ConcreteDiagram} (σ : Equiv.Perm (Fin G.ne))
    {T : Finset (Fin G.ne)} (h2 : 2 ≤ fullCompCount G T) :
    ∃ k : Fin G.ne, ¬ ReachIn G T (edgeEnd₁ G (σ k)) (edgeEnd₂ G (σ k)) := by
  classical
  have hlt : 1 < ((Finset.univ : Finset (Fin G.nv)).image (compVerts G T)).card := by
    rw [fullCompCount_def] at h2; omega
  obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.mp hlt
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC₁
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hC₂
  have hab : ¬ ReachIn G T a b := fun h ↦ hne (compVerts_eq_iff.mpr h)
  have hex : ∀ y : Fin G.nv, ReachIn G Finset.univ a y → ¬ ReachIn G T a y →
      ∃ e : Fin G.ne, ¬ ReachIn G T (edgeEnd₁ G e) (edgeEnd₂ G e) := by
    intro y hr
    induction hr with
    | refl => intro h; exact absurd (reachIn_refl G T a) h
    | @tail x y _ hstep ih =>
      intro hay
      by_cases hax : ReachIn G T a x
      · obtain ⟨e, _, hl⟩ := hstep
        refine ⟨e, fun h12 ↦ hay (hax.trans ?_)⟩
        rcases hl.inc_left.eq_or_eq_of_isLink (isLink_edgeEnd G e) with rfl | rfl <;>
        rcases hl.inc_right.eq_or_eq_of_isLink (isLink_edgeEnd G e) with rfl | rfl
        · exact reachIn_refl G T _
        · exact h12
        · exact reachIn_symm h12
        · exact reachIn_refl G T _
      · exact ih hax
  obtain ⟨e, he⟩ := hex b (reachIn_univ G a b) hab
  exact ⟨σ.symm e, by simpa using he⟩

private noncomputable def kruskalNext (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne))
    (T : Finset (Fin G.ne)) : Option (Fin G.ne) := by
  classical
  let cross := Finset.univ.filter fun k : Fin G.ne ↦
    ¬ ReachIn G T (edgeEnd₁ G (σ k)) (edgeEnd₂ G (σ k))
  exact if h : cross.Nonempty then some (cross.min' h) else none

/-- Stage-`r` edge forest produced by Kruskal's greedy algorithm along edge permutation `σ`. -/
noncomputable def kruskalTree (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne)) :
    ℕ → Finset (Fin G.ne)
  | 0 => ∅
  | r + 1 => match kruskalNext G σ (kruskalTree G σ r) with
    | some k => insert (σ k) (kruskalTree G σ r)
    | none => kruskalTree G σ r

private theorem kruskalTree_mono (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne)) :
    Monotone (kruskalTree G σ) :=
  monotone_nat_of_le_succ fun r ↦ by
    dsimp [kruskalTree]
    cases kruskalNext G σ (kruskalTree G σ r) with
    | none => exact Finset.Subset.rfl
    | some _ => exact Finset.subset_insert _ _

private theorem kruskalNext_some_of_le {G : ConcreteDiagram} (σ : Equiv.Perm (Fin G.ne))
    {T : Finset (Fin G.ne)} (h2 : 2 ≤ fullCompCount G T) :
    ∃ k : Fin G.ne, kruskalNext G σ T = some k ∧
      ¬ ReachIn G T (edgeEnd₁ G (σ k)) (edgeEnd₂ G (σ k)) ∧
      ∀ j : Fin G.ne, ¬ ReachIn G T (edgeEnd₁ G (σ j)) (edgeEnd₂ G (σ j)) → k ≤ j := by
  classical
  let cross := Finset.univ.filter fun k : Fin G.ne ↦
    ¬ ReachIn G T (edgeEnd₁ G (σ k)) (edgeEnd₂ G (σ k))
  have hne : cross.Nonempty := by
    obtain ⟨k, hk⟩ := exists_crossing_edge σ h2
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  refine ⟨cross.min' hne, by simp [kruskalNext, cross, hne],
    (Finset.mem_filter.mp (Finset.min'_mem cross hne)).2,
    fun j hj ↦ Finset.min'_le cross j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩

/-- For `r ≤ G.nv - 1`, `kruskalTree G σ r` has `G.nv - r` full components and `r` edges. -/
theorem kruskalTree_props (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne)) :
    ∀ r ≤ G.nv - 1, fullCompCount G (kruskalTree G σ r) = G.nv - r ∧
      (kruskalTree G σ r).card = r := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨by simpa [kruskalTree] using fullCompCount_empty G, by simp [kruskalTree]⟩
  | succ r ih =>
    intro hr
    obtain ⟨hcomp, hcard⟩ := ih (by omega)
    obtain ⟨k, hnext, hcross, _⟩ := kruskalNext_some_of_le σ (T := kruskalTree G σ r) (by omega)
    have hstep : kruskalTree G σ (r + 1) = insert (σ k) (kruskalTree G σ r) := by
      dsimp only [kruskalTree]; rw [hnext]
    have hnotmem : σ k ∉ kruskalTree G σ r := fun hmem ↦
      hcross (Relation.ReflTransGen.single ⟨σ k, hmem, isLink_edgeEnd G (σ k)⟩)
    rw [hstep]
    have hdrop := fullCompCount_insert hcross
    exact ⟨by omega, by rw [Finset.card_insert_of_notMem hnotmem, hcard]⟩

/-- Index in `Fin G.ne` (under `σ`) of the `(r + 1)`-th edge selected by Kruskal's algorithm. -/
noncomputable def kruskalIdx (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne))
    (r : Fin (G.nv - 1)) : Fin G.ne :=
  (kruskalNext_some_of_le σ (T := kruskalTree G σ r.1) (by
    have h := (kruskalTree_props G σ r.1 (by omega)).1; omega)).choose

/-- Step equation, crossing property, and minimality of `kruskalIdx G σ r`. -/
theorem kruskalIdx_spec (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne))
    (r : Fin (G.nv - 1)) :
    kruskalTree G σ (r.1 + 1) = insert (σ (kruskalIdx G σ r)) (kruskalTree G σ r.1) ∧
    ¬ ReachIn G (kruskalTree G σ r.1)
        (edgeEnd₁ G (σ (kruskalIdx G σ r))) (edgeEnd₂ G (σ (kruskalIdx G σ r))) ∧
    ∀ j : Fin G.ne,
      ¬ ReachIn G (kruskalTree G σ r.1) (edgeEnd₁ G (σ j)) (edgeEnd₂ G (σ j)) →
      kruskalIdx G σ r ≤ j := by
  have hspec := (kruskalNext_some_of_le σ (T := kruskalTree G σ r.1) (by
    have h := (kruskalTree_props G σ r.1 (by omega)).1; omega)).choose_spec
  refine ⟨?_, hspec.2.1, hspec.2.2⟩
  dsimp only [kruskalTree]; rw [hspec.1]; rfl

/-- The Kruskal selection indices `kruskalIdx G σ` are strictly increasing. -/
theorem kruskalIdx_strictMono (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne)) :
    StrictMono (kruskalIdx G σ) := by
  intro r s hrs
  have h1 := kruskalIdx_spec G σ r
  have h2 := kruskalIdx_spec G σ s
  have hle : kruskalIdx G σ r ≤ kruskalIdx G σ s :=
    h1.2.2 _ fun hr ↦ h2.2.1 (reachIn_mono (kruskalTree_mono G σ (Nat.le_of_lt hrs)) hr)
  refine lt_of_le_of_ne hle fun heq ↦ h2.2.1 ?_
  have hm : σ (kruskalIdx G σ r) ∈ kruskalTree G σ (r.1 + 1) := by
    rw [h1.1]; exact Finset.mem_insert_self _ _
  exact Relation.ReflTransGen.single
    ⟨σ (kruskalIdx G σ s), kruskalTree_mono G σ hrs (heq ▸ hm), isLink_edgeEnd G _⟩

/-- The final Kruskal spanning tree is the image of `r ↦ σ (kruskalIdx G σ r)`. -/
theorem kruskalTree_eq_image (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne)) :
    kruskalTree G σ (G.nv - 1) =
      Finset.univ.image (fun r : Fin (G.nv - 1) ↦ σ (kruskalIdx G σ r)) := by
  classical
  have hsub : Finset.univ.image (fun r : Fin (G.nv - 1) ↦ σ (kruskalIdx G σ r)) ⊆
      kruskalTree G σ (G.nv - 1) := by
    intro e he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
    have hmem : σ (kruskalIdx G σ r) ∈ kruskalTree G σ (r.1 + 1) := by
      rw [(kruskalIdx_spec G σ r).1]; exact Finset.mem_insert_self _ _
    exact kruskalTree_mono G σ (Nat.succ_le_of_lt r.2) hmem
  have hinj : Function.Injective (fun r : Fin (G.nv - 1) ↦ σ (kruskalIdx G σ r)) :=
    σ.injective.comp (kruskalIdx_strictMono G σ).injective
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    (kruskalTree_props G σ (G.nv - 1) le_rfl).2]

/-- Edges of `G` whose endpoints lie in the same connected component of `kruskalTree G σ r`. -/
noncomputable def kruskalClosure (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne))
    (r : ℕ) : Finset (Fin G.ne) := by
  classical
  exact Finset.univ.filter fun e ↦
    ReachIn G (kruskalTree G σ r) (edgeEnd₁ G e) (edgeEnd₂ G e)

@[simp]
theorem mem_kruskalClosure {G : ConcreteDiagram} {σ : Equiv.Perm (Fin G.ne)}
    {r : ℕ} {e : Fin G.ne} :
    e ∈ kruskalClosure G σ r ↔ ReachIn G (kruskalTree G σ r) (edgeEnd₁ G e) (edgeEnd₂ G e) := by
  classical
  simp [kruskalClosure]

private theorem reachIn_kruskalClosure_iff (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne))
    (r : ℕ) (a b : Fin G.nv) :
    ReachIn G (kruskalClosure G σ r) a b ↔ ReachIn G (kruskalTree G σ r) a b := by
  refine ⟨fun h ↦ ?_, reachIn_mono fun e he ↦ mem_kruskalClosure.mpr
    (Relation.ReflTransGen.single ⟨e, he, isLink_edgeEnd G e⟩)⟩
  induction h with
  | refl => exact reachIn_refl _ _ _
  | @tail x y _ hstep ih =>
    obtain ⟨e, he, hl⟩ := hstep
    have h12 := mem_kruskalClosure.mp he
    refine ih.trans ?_
    rcases hl.inc_left.eq_or_eq_of_isLink (isLink_edgeEnd G e) with rfl | rfl <;>
    rcases hl.inc_right.eq_or_eq_of_isLink (isLink_edgeEnd G e) with rfl | rfl
    · exact reachIn_refl _ _ _
    · exact h12
    · exact reachIn_symm h12
    · exact reachIn_refl _ _ _

/-- At stage `0`, `kruskalClosure` is empty because `G` has no self-loops. -/
theorem kruskalClosure_zero (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne)) :
    kruskalClosure G σ 0 = ∅ := by
  ext e
  simp only [mem_kruskalClosure, Finset.notMem_empty, iff_false]
  intro h
  have h1 : edgeEnd₂ G e ∈ compVerts G ∅ (edgeEnd₁ G e) := mem_compVerts.mpr h
  rw [compVerts_of_not_active (by simp [mem_activeVerts]), Finset.mem_singleton] at h1
  exact edgeEnd₁_ne_edgeEnd₂ G e h1.symm

/-- The final Kruskal tree `kruskalTree G σ (G.nv - 1)` connects all vertices of `G`. -/
theorem kruskalTree_reach_all (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne))
    (u v : Fin G.nv) : ReachIn G (kruskalTree G σ (G.nv - 1)) u v := by
  have h1 : fullCompCount G (kruskalTree G σ (G.nv - 1)) = 1 := by
    have h := (kruskalTree_props G σ (G.nv - 1) le_rfl).1; have := G.two_le_nv; omega
  rw [fullCompCount_def] at h1
  obtain ⟨C, hC⟩ := Finset.card_eq_one.mp h1
  have hm : ∀ w : Fin G.nv, compVerts G (kruskalTree G σ (G.nv - 1)) w = C := fun w ↦ by
    have : compVerts G (kruskalTree G σ (G.nv - 1)) w ∈ Finset.univ.image (compVerts G _) :=
      Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
    rw [hC, Finset.mem_singleton] at this; exact this
  exact compVerts_eq_iff.mp ((hm u).trans (hm v).symm)

/-- At stage `G.nv - 1`, `kruskalClosure` contains every edge of `G`. -/
theorem kruskalClosure_last (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne)) :
    kruskalClosure G σ (G.nv - 1) = Finset.univ := by
  ext e; simp only [mem_kruskalClosure, Finset.mem_univ, iff_true]
  exact kruskalTree_reach_all G σ _ _

/-- `kruskalClosure G σ` is monotone in the stage index. -/
theorem kruskalClosure_mono (G : ConcreteDiagram) (σ : Equiv.Perm (Fin G.ne)) :
    Monotone (kruskalClosure G σ) := by
  intro r s hrs e he
  exact mem_kruskalClosure.mpr
    (reachIn_mono (kruskalTree_mono G σ hrs) (mem_kruskalClosure.mp he))

/-- Under `HasPosSubgraphDeg`, every nonempty stage `r + 1` of `kruskalClosure` has strictly
positive cumulative degree `ℓ |kruskalClosure (r + 1)| + d (r + 1)`. -/
theorem kruskalClosure_deg_pos {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (hdeg : HasPosSubgraphDeg d ℓ G) (σ : Equiv.Perm (Fin G.ne)) (r : Fin (G.nv - 1)) :
    0 < ℓ * ((kruskalClosure G σ (r.1 + 1)).card : ℝ) + (d : ℝ) * ((r.1 + 1 : ℕ) : ℝ) := by
  have hne : (kruskalClosure G σ (r.1 + 1)).Nonempty := by
    refine ⟨σ (kruskalIdx G σ r), mem_kruskalClosure.mpr ?_⟩
    exact Relation.ReflTransGen.single
      ⟨_, by rw [(kruskalIdx_spec G σ r).1]; exact Finset.mem_insert_self _ _, isLink_edgeEnd G _⟩
  have hpos := forestSubgraphDeg_pos_of_hasPosSubgraphDeg hdeg hne
  rw [card_activeVerts_sub_compCount] at hpos
  have hfc : fullCompCount G (kruskalClosure G σ (r.1 + 1)) =
      fullCompCount G (kruskalTree G σ (r.1 + 1)) := by
    have hcv : compVerts G (kruskalClosure G σ (r.1 + 1)) =
        compVerts G (kruskalTree G σ (r.1 + 1)) := by
      ext v w; simp only [mem_compVerts, reachIn_kruskalClosure_iff]
    simp [fullCompCount_def, hcv]
  have htr := (kruskalTree_props G σ (r.1 + 1) (by omega)).1
  have hsub : G.nv - fullCompCount G (kruskalClosure G σ (r.1 + 1)) = r.1 + 1 := by
    rw [hfc, htr]; omega
  rwa [hsub] at hpos

/-! ### Measure-Preserving Spanning-Tree Coordinates and Ordered-Cone Integrals -/

private theorem measurePreserving_shear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (e : α × β ≃ᵐ α × β) (hsnd : ∀ p, (e p).2 = p.2)
    (hfiber : ∀ b, MeasurePreserving (fun a ↦ (e (a, b)).1) μ μ) :
    MeasurePreserving e (μ.prod ν) (μ.prod ν) := by
  refine ⟨e.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.measurable hs, Measure.prod_apply_symm (e.measurable hs),
    Measure.prod_apply_symm hs]
  refine lintegral_congr fun b ↦ ?_
  have hpre : (fun a ↦ (a, b)) ⁻¹' (e ⁻¹' s) =
      (fun a ↦ (e (a, b)).1) ⁻¹' ((fun a ↦ (a, b)) ⁻¹' s) := by
    ext a; simp only [Set.mem_preimage]
    have hpair : e (a, b) = ((e (a, b)).1, b) := Prod.ext rfl (hsnd (a, b))
    rw [hpair]
  rw [hpre]
  exact (hfiber b).measure_preimage
    (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

/-- Measure-preserving decomposition of `S → ℝ^d` isolating one coordinate `a ∈ S`. -/
theorem exists_piSplit {α : Type*} [DecidableEq α] {d : ℕ}
    (S : Finset α) (a : α) (ha : a ∈ S) :
    ∃ e : (S → EuclideanSpace ℝ (Fin d)) ≃ᵐ
        EuclideanSpace ℝ (Fin d) × ((S.erase a) → EuclideanSpace ℝ (Fin d)),
      MeasurePreserving e volume volume ∧
      (∀ x, (e x).1 = x ⟨a, ha⟩) ∧
      (∀ x (b : S.erase a), (e x).2 b = x ⟨b.1, Finset.mem_of_mem_erase b.2⟩) := by
  let E := EuclideanSpace ℝ (Fin d)
  let p : S → Prop := fun s ↦ s.1 = a
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ E) p
  have h1 : MeasurePreserving e1 volume (volume.prod volume) :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : S ↦ E) p
  let _ : Unique {s : S // p s} :=
    ⟨⟨⟨⟨a, ha⟩, rfl⟩⟩, fun ⟨⟨x, _⟩, hx⟩ ↦ Subtype.ext (Subtype.ext hx)⟩
  let e2 : ({s : S // p s} → E) ≃ᵐ E := MeasurableEquiv.piUnique (fun _ ↦ E)
  have h2 : MeasurePreserving e2 volume volume := volume_preserving_piUnique (fun _ ↦ E)
  let eqv : {s : S // ¬ p s} ≃ S.erase a :=
    { toFun := fun s ↦ ⟨s.1.1, Finset.mem_erase.mpr ⟨s.2, s.1.2⟩⟩
      invFun := fun b ↦ ⟨⟨b.1, Finset.mem_of_mem_erase b.2⟩, (Finset.mem_erase.mp b.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e3 : ({s : S // ¬ p s} → E) ≃ᵐ (S.erase a → E) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ E) eqv
  have h3 : MeasurePreserving e3 volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ E) eqv
  refine ⟨e1.trans (e2.prodCongr e3), h1.trans (h2.prod h3), fun _ ↦ rfl, fun x b ↦ ?_⟩
  change e3 (e1 x).2 b = x ⟨b.1, Finset.mem_of_mem_erase b.2⟩
  simp [e1, e3, eqv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

private theorem exists_leaf_of_tree (G : ConcreteDiagram)
    (V : Finset (Fin G.nv)) (T : Finset (Fin G.ne)) (v₀ : Fin G.nv)
    (hv₀ : v₀ ∈ V) (hV2 : 2 ≤ V.card)
    (hinc : ∀ e ∈ T, edgeEnd₁ G e ∈ V ∧ edgeEnd₂ G e ∈ V)
    (hconn : ∀ u ∈ V, ∀ v ∈ V, ReachIn G T u v)
    (hcard : T.card + 1 = V.card) :
    ∃ w ∈ V, w ≠ v₀ ∧ ∃ e ∈ T, G.graph.Inc e w ∧ ∀ e' ∈ T, G.graph.Inc e' w → e' = e := by
  classical
  let deg : Fin G.nv → ℕ := fun v ↦ (T.filter fun e ↦ G.graph.Inc e v).card
  have hdeg_pos : ∀ v ∈ V, 1 ≤ deg v := by
    intro v hv
    have hne : (V.erase v).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega)
    obtain ⟨u, hu⟩ := hne
    have hvu : v ≠ u := (Finset.mem_erase.mp hu).1.symm
    rcases Relation.ReflTransGen.cases_head (hconn v hv u (Finset.mem_of_mem_erase hu)) with
      rfl | ⟨_, ⟨e, he, hl⟩, _⟩
    · exact absurd rfl hvu
    · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hl.inc_left⟩⟩
  have hsum : ∑ v ∈ V, deg v = 2 * T.card := by
    calc ∑ v ∈ V, deg v
        = ∑ v ∈ V, ∑ e ∈ T, if G.graph.Inc e v then 1 else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by dsimp only [deg]; rw [Finset.card_filter]
      _ = ∑ e ∈ T, ∑ v ∈ V, if G.graph.Inc e v then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ T, 2 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hf : V.filter (fun v ↦ G.graph.Inc e v) = {edgeEnd₁ G e, edgeEnd₂ G e} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ⟨_, hi⟩ ↦ hi.eq_or_eq_of_isLink (isLink_edgeEnd G e), ?_⟩
            rintro (rfl | rfl)
            · exact ⟨(hinc e he).1, (isLink_edgeEnd G e).inc_left⟩
            · exact ⟨(hinc e he).2, (isLink_edgeEnd G e).inc_right⟩
          rw [← Finset.card_filter, hf, Finset.card_pair (edgeEnd₁_ne_edgeEnd₂ G e)]
      _ = 2 * T.card := by simp [mul_comm]
  have hex : ∃ w ∈ V.erase v₀, deg w < 2 := by
    by_contra h
    push Not at h
    have hge : 2 * (V.erase v₀).card ≤ ∑ w ∈ V.erase v₀, deg w := by
      simpa [mul_comm] using Finset.sum_le_sum fun w hw ↦ h w hw
    have hsplit := Finset.add_sum_erase V deg hv₀
    have hv0 := hdeg_pos v₀ hv₀
    have her : (V.erase v₀).card = V.card - 1 := Finset.card_erase_of_mem hv₀
    omega
  obtain ⟨w, hw, hwlt⟩ := hex
  have hwV : w ∈ V := Finset.mem_of_mem_erase hw
  have hw1 : deg w = 1 := by have := hdeg_pos w hwV; omega
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hw1
  have he_mem : e ∈ T.filter fun e' ↦ G.graph.Inc e' w := by rw [he_eq]; simp
  refine ⟨w, hwV, (Finset.mem_erase.mp hw).1, e, (Finset.mem_filter.mp he_mem).1,
    (Finset.mem_filter.mp he_mem).2, fun e' he' hinc' ↦ ?_⟩
  have : e' ∈ T.filter fun e' ↦ G.graph.Inc e' w := Finset.mem_filter.mpr ⟨he', hinc'⟩
  rw [he_eq, Finset.mem_singleton] at this
  exact this

/-- Measure-preserving spanning-tree change of variables mapping `x : V → ℝ^d` to `(x v₀, y)`
where `y e = x (edgeEnd₁ G e) - x (edgeEnd₂ G e)` for `e ∈ T`. -/
theorem exists_tree_change_of_vars {d : ℕ} (G : ConcreteDiagram) :
    ∀ (n : ℕ) (V : Finset (Fin G.nv)) (T : Finset (Fin G.ne)) (v₀ : Fin G.nv),
      V.card = n → (hv₀ : v₀ ∈ V) →
      (hinc : ∀ e ∈ T, edgeEnd₁ G e ∈ V ∧ edgeEnd₂ G e ∈ V) →
      (∀ u ∈ V, ∀ v ∈ V, ReachIn G T u v) →
      T.card + 1 = V.card →
      ∃ Φ : (V → EuclideanSpace ℝ (Fin d)) ≃ᵐ
          EuclideanSpace ℝ (Fin d) × (T → EuclideanSpace ℝ (Fin d)),
        MeasurePreserving Φ volume volume ∧
        ∀ x : V → EuclideanSpace ℝ (Fin d),
          (Φ x).1 = x ⟨v₀, hv₀⟩ ∧
          ∀ e : T, (Φ x).2 e = x ⟨edgeEnd₁ G e.1, (hinc e.1 e.2).1⟩ -
                               x ⟨edgeEnd₂ G e.1, (hinc e.1 e.2).2⟩ := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  intro n
  induction n with
  | zero => intro V _ v₀ hV hv₀; exact absurd (Finset.card_pos.mpr ⟨v₀, hv₀⟩) (by omega)
  | succ m ih =>
    intro V T v₀ hV hv₀ hinc hconn hcard
    rcases m with _ | m'
    · have hV1 : V = {v₀} :=
        (Finset.eq_singleton_iff_unique_mem.mpr ⟨hv₀, fun u hu ↦ by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hV
          have h1 : u = a := Finset.mem_singleton.mp (ha ▸ hu)
          have h2 : v₀ = a := Finset.mem_singleton.mp (ha ▸ hv₀)
          exact h1.trans h2.symm⟩)
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
      let _ : Unique V :=
        ⟨⟨⟨v₀, hv₀⟩⟩, fun ⟨u, hu⟩ ↦ Subtype.ext (Finset.mem_singleton.mp (hV1 ▸ hu))⟩
      let _ : IsEmpty T := ⟨fun e ↦ Finset.notMem_empty e.1 (hT0 ▸ e.2)⟩
      let e1 : (V → E) ≃ᵐ E := MeasurableEquiv.piUnique (fun _ ↦ E)
      have h1 : MeasurePreserving e1 volume volume := volume_preserving_piUnique (fun _ ↦ E)
      let e2 : E ≃ᵐ E × (T → E) :=
        { toFun := fun z ↦ (z, isEmptyElim)
          invFun := Prod.fst
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨z, f⟩ ↦ Prod.ext rfl (funext fun t ↦ isEmptyElim t)
          measurable_toFun := measurable_id.prodMk measurable_const
          measurable_invFun := measurable_fst }
      have h2 : MeasurePreserving e2 volume (volume.prod volume) := by
        refine ⟨e2.measurable, Measure.ext fun s hs ↦ ?_⟩
        rw [Measure.map_apply e2.measurable hs, Measure.prod_apply hs]
        have hvol : (volume : Measure (T → E)) Set.univ = 1 := by
          change (Measure.pi fun _ : T ↦ (volume : Measure E)) Set.univ = 1
          rw [Measure.pi_univ, Finset.prod_eq_one fun t _ ↦ isEmptyElim t]
        have hfun : (fun z : E ↦ (volume : Measure (T → E)) (Prod.mk z ⁻¹' s)) =
            Set.indicator (e2 ⁻¹' s) (fun _ ↦ 1) := by
          ext z
          by_cases hz : e2 z ∈ s
          · have hpre : Prod.mk z ⁻¹' s = Set.univ := by
              ext f; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
              have hf : f = isEmptyElim := funext fun t ↦ isEmptyElim t
              simpa [e2, hf] using hz
            rw [hpre, hvol, Set.indicator_of_mem (show z ∈ e2 ⁻¹' s from hz)]
          · have hpre : Prod.mk z ⁻¹' s = ∅ := by
              ext f; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
              have hf : f = isEmptyElim := funext fun t ↦ isEmptyElim t
              simpa [e2, hf] using hz
            rw [hpre, measure_empty, Set.indicator_of_notMem (show z ∉ e2 ⁻¹' s from hz)]
        rw [hfun, lintegral_indicator (e2.measurable hs), lintegral_one,
          Measure.restrict_apply_univ]
      refine ⟨e1.trans e2, h1.trans h2, fun x ↦ ⟨rfl, fun t ↦ isEmptyElim t⟩⟩
    · obtain ⟨w, hwV, hw_ne, e0, he0T, he0_inc, he0_uniq⟩ :=
        exists_leaf_of_tree G V T v₀ hv₀ (by omega) hinc hconn hcard
      let V' := V.erase w
      let T' := T.erase e0
      have hv0' : v₀ ∈ V' := Finset.mem_erase.mpr ⟨hw_ne.symm, hv₀⟩
      have hV'card : V'.card = m' + 1 := by rw [Finset.card_erase_of_mem hwV]; omega
      have hT'card : T'.card + 1 = V'.card := by
        rw [Finset.card_erase_of_mem he0T, hV'card]; omega
      have hinc' : ∀ e ∈ T', edgeEnd₁ G e ∈ V' ∧ edgeEnd₂ G e ∈ V' := by
        intro e he
        have heT := Finset.mem_of_mem_erase he
        have he_ne := (Finset.mem_erase.mp he).1
        refine ⟨Finset.mem_erase.mpr ⟨fun h1 ↦ he_ne (he0_uniq e heT
            (h1 ▸ (isLink_edgeEnd G e).inc_left)), (hinc e heT).1⟩,
          Finset.mem_erase.mpr ⟨fun h2 ↦ he_ne (he0_uniq e heT
            (h2 ▸ (isLink_edgeEnd G e).inc_right)), (hinc e heT).2⟩⟩
      let p : Fin G.nv := if edgeEnd₁ G e0 = w then edgeEnd₂ G e0 else edgeEnd₁ G e0
      have hp_ne : p ≠ w := by
        dsimp only [p]; split_ifs with h1
        · exact (h1 ▸ (edgeEnd₁_ne_edgeEnd₂ G e0).symm)
        · exact h1
      have hpV' : p ∈ V' := by
        refine Finset.mem_erase.mpr ⟨hp_ne, ?_⟩
        dsimp only [p]; split_ifs
        · exact (hinc e0 he0T).2
        · exact (hinc e0 he0T).1
      have hconn' : ∀ u ∈ V', ∀ v ∈ V', ReachIn G T' u v := by
        let f : Fin G.nv → Fin G.nv := fun x ↦ if x = w then p else x
        have hfp : ∀ z : Fin G.nv, G.graph.Inc e0 z → f z = p := by
          intro z hz
          rcases hz.eq_or_eq_of_isLink (isLink_edgeEnd G e0) with rfl | rfl
          · dsimp only [f, p]; split_ifs <;> rfl
          · dsimp only [f, p]
            by_cases h1 : edgeEnd₁ G e0 = w
            · have h2 : edgeEnd₂ G e0 ≠ w := fun h ↦ edgeEnd₁_ne_edgeEnd₂ G e0 (h1.trans h.symm)
              simp [h1, h2]
            · have h2 : edgeEnd₂ G e0 = w := by
                rcases he0_inc.eq_or_eq_of_isLink (isLink_edgeEnd G e0) with hw1 | hw2
                · exact absurd hw1.symm h1
                · exact hw2.symm
              simp [h1, h2]
        have hmap : ∀ a b : Fin G.nv, ReachIn G T a b → ReachIn G T' (f a) (f b) := by
          intro a b hr
          induction hr with
          | refl => exact reachIn_refl G T' _
          | @tail x y _ hstep ih =>
            obtain ⟨e, heT, hl⟩ := hstep
            by_cases hee : e = e0
            · subst hee
              rw [hfp x hl.inc_left] at ih
              rwa [hfp y hl.inc_right]
            · have hx : x ≠ w := fun h ↦ hee (he0_uniq e heT (h ▸ hl.inc_left))
              have hy : y ≠ w := fun h ↦ hee (he0_uniq e heT (h ▸ hl.inc_right))
              have hstep' : AdjIn G T' (f x) (f y) := by
                simp only [f, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hy]
                exact ⟨e, Finset.mem_erase.mpr ⟨hee, heT⟩, hl⟩
              exact ih.trans (Relation.ReflTransGen.single hstep')
        intro u hu v hv
        have := hmap u v (hconn u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
        simpa [f, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp hv).1] using this
      obtain ⟨Φ', hΦ'mp, hΦ'eq⟩ := ih V' T' v₀ hV'card hv0' hinc' hconn' hT'card
      obtain ⟨sV, hsVmp, hsV1, hsV2⟩ := exists_piSplit (d := d) V w hwV
      obtain ⟨sT, hsTmp, hsT1, hsT2⟩ := exists_piSplit (d := d) T e0 he0T
      let pSub : V' := ⟨p, hpV'⟩
      have hmeas_sub1 : Measurable fun q : E × (V' → E) ↦ (q.1 - q.2 pSub, q.2) := by fun_prop
      have hmeas_add1 : Measurable fun q : E × (V' → E) ↦ (q.1 + q.2 pSub, q.2) := by fun_prop
      have hmeas_sub2 : Measurable fun q : E × (V' → E) ↦ (q.2 pSub - q.1, q.2) := by fun_prop
      let shear : E × (V' → E) ≃ᵐ E × (V' → E) :=
        if edgeEnd₁ G e0 = w then
          { toFun := fun q ↦ (q.1 - q.2 pSub, q.2)
            invFun := fun q ↦ (q.1 + q.2 pSub, q.2)
            left_inv := fun ⟨z, x'⟩ ↦ by simp
            right_inv := fun ⟨z, x'⟩ ↦ by simp
            measurable_toFun := hmeas_sub1
            measurable_invFun := hmeas_add1 }
        else
          { toFun := fun q ↦ (q.2 pSub - q.1, q.2)
            invFun := fun q ↦ (q.2 pSub - q.1, q.2)
            left_inv := fun ⟨z, x'⟩ ↦ by simp
            right_inv := fun ⟨z, x'⟩ ↦ by simp
            measurable_toFun := hmeas_sub2
            measurable_invFun := hmeas_sub2 }
      have hshear_mp : MeasurePreserving shear (volume.prod volume) (volume.prod volume) := by
        dsimp only [shear]
        split_ifs
        · exact measurePreserving_shear _ (fun _ ↦ rfl) fun x' ↦
            measurePreserving_sub_right volume (x' pSub)
        · exact measurePreserving_shear _ (fun _ ↦ rfl) fun x' ↦ by
            have hfun : (fun a : E ↦ x' pSub - a) = (fun a ↦ x' pSub + a) ∘ Neg.neg := by
              ext a; simp [sub_eq_add_neg]
            change MeasurePreserving (fun a : E ↦ x' pSub - a) volume volume
            rw [hfun]
            exact (measurePreserving_add_left volume (x' pSub)).comp
              (Measure.measurePreserving_neg volume)
      let reassoc : E × (E × (T' → E)) ≃ᵐ E × (E × (T' → E)) :=
        (MeasurableEquiv.prodAssoc.symm.trans
          (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (T' → E)))).trans
          MeasurableEquiv.prodAssoc
      have hreassoc_mp : MeasurePreserving reassoc volume volume :=
        (volume_preserving_prodAssoc.symm.trans
          (Measure.measurePreserving_swap.prod (MeasurePreserving.id _))).trans
          volume_preserving_prodAssoc
      let Φ : (V → E) ≃ᵐ E × (T → E) :=
        (((sV.trans shear).trans ((MeasurableEquiv.refl E).prodCongr Φ')).trans reassoc).trans
          ((MeasurableEquiv.refl E).prodCongr sT.symm)
      have hΦmp : MeasurePreserving Φ volume volume :=
        (((hsVmp.trans hshear_mp).trans ((MeasurePreserving.id _).prod hΦ'mp)).trans
          hreassoc_mp).trans ((MeasurePreserving.id _).prod hsTmp.symm)
      refine ⟨Φ, hΦmp, fun x ↦ ?_⟩
      have hshear_snd : (shear (sV x)).2 = (sV x).2 := by dsimp only [shear]; split_ifs <;> rfl
      have hshear_fst : (shear (sV x)).1 =
          x ⟨edgeEnd₁ G e0, (hinc e0 he0T).1⟩ - x ⟨edgeEnd₂ G e0, (hinc e0 he0T).2⟩ := by
        dsimp only [shear]; split_ifs with h1
        · change (sV x).1 - (sV x).2 pSub = _
          rw [hsV1, hsV2]
          have hp2 : p = edgeEnd₂ G e0 := by simp [p, h1]
          congr 1 <;> apply congrArg x <;> apply Subtype.ext <;> [exact h1.symm; exact hp2]
        · change (sV x).2 pSub - (sV x).1 = _
          rw [hsV1, hsV2]
          have h2 : edgeEnd₂ G e0 = w := by
            rcases he0_inc.eq_or_eq_of_isLink (isLink_edgeEnd G e0) with hw1 | hw2
            · exact absurd hw1.symm h1
            · exact hw2.symm
          have hp1 : p = edgeEnd₁ G e0 := by simp [p, h1]
          congr 1 <;> apply congrArg x <;> apply Subtype.ext <;> [exact hp1; exact h2.symm]
      refine ⟨?_, fun e ↦ ?_⟩
      · change (Φ' (shear (sV x)).2).1 = x ⟨v₀, hv₀⟩
        rw [hshear_snd, (hΦ'eq (sV x).2).1, hsV2]
      · change (sT.symm ((shear (sV x)).1, (Φ' (shear (sV x)).2).2)) e = _
        by_cases he : e.1 = e0
        · have heq : e = ⟨e0, he0T⟩ := Subtype.ext he
          rw [heq]
          have hfirst := hsT1 (sT.symm ((shear (sV x)).1, (Φ' (shear (sV x)).2).2))
          rw [sT.apply_symm_apply] at hfirst
          rw [← hfirst, hshear_fst]
        · have he' : e.1 ∈ T' := Finset.mem_erase.mpr ⟨he, e.2⟩
          have hsec := hsT2 (sT.symm ((shear (sV x)).1, (Φ' (shear (sV x)).2).2)) ⟨e.1, he'⟩
          rw [sT.apply_symm_apply] at hsec
          change (sT.symm ((shear (sV x)).1, (Φ' (shear (sV x)).2).2)) ⟨e.1, e.2⟩ = _
          rw [← hsec, hshear_snd, (hΦ'eq (sV x).2).2 ⟨e.1, he'⟩, hsV2, hsV2]

/-- Ordered radial cone `{y : Fin m → ℝ^d | (∀ r, ‖y r‖ ≤ R) ∧ Monotone (‖y ·‖)}`. -/
def normCone (d m : ℕ) (R : ℝ) : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
  {y | (∀ r : Fin m, ‖y r‖ ≤ R) ∧ ∀ r₁ r₂ : Fin m, r₁ ≤ r₂ → ‖y r₁‖ ≤ ‖y r₂‖}

@[simp]
theorem mem_normCone {d m : ℕ} {R : ℝ} {y : Fin m → EuclideanSpace ℝ (Fin d)} :
    y ∈ normCone d m R ↔
      (∀ r : Fin m, ‖y r‖ ≤ R) ∧ ∀ r₁ r₂ : Fin m, r₁ ≤ r₂ → ‖y r₁‖ ≤ ‖y r₂‖ := by rfl

/-- `normCone d m R` is closed, hence measurable. -/
theorem measurableSet_normCone (d m : ℕ) (R : ℝ) : MeasurableSet (normCone d m R) := by
  have hcl : IsClosed (normCone d m R) := by
    have h1 : IsClosed {y : Fin m → EuclideanSpace ℝ (Fin d) | ∀ r : Fin m, ‖y r‖ ≤ R} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun r ↦ isClosed_le ((continuous_apply r).norm) continuous_const
    have h2 : IsClosed {y : Fin m → EuclideanSpace ℝ (Fin d) |
        ∀ r₁ r₂ : Fin m, r₁ ≤ r₂ → ‖y r₁‖ ≤ ‖y r₂‖} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter fun r₁ ↦ isClosed_iInter fun r₂ ↦
        isClosed_iInter fun _ ↦
          isClosed_le ((continuous_apply r₁).norm) ((continuous_apply r₂).norm)
    exact h1.inter h2
  exact hcl.measurableSet

/-- Real-power map `x ↦ x ^ c` on `ℝ≥0∞` is measurable for every `c : ℝ`. -/
theorem measurable_ennreal_rpow (c : ℝ) : Measurable (fun x : ℝ≥0∞ ↦ x ^ c) := by
  by_cases hc : 0 ≤ c
  · exact (ENNReal.monotone_rpow_of_nonneg hc).measurable
  · have h : (fun x : ℝ≥0∞ ↦ x ^ c) = fun x ↦ (x ^ (-c))⁻¹ :=
      funext fun x ↦ by rw [← ENNReal.rpow_neg, neg_neg]
    rw [h]
    exact (ENNReal.monotone_rpow_of_nonneg (by linarith)).measurable.inv

/-- Explicit iterated radial Lebesgue integral bound over `normCone d m R` whenever all cumulative
exponent sums `(∑_{j ≤ r} a j) + d (r + 1)` are strictly positive. -/
theorem lintegral_normCone_le {d : ℕ} (hd : 0 < d) (m : ℕ) (a : Fin m → ℝ)
    (hpos : ∀ r : Fin m,
      0 < (∑ j ∈ Finset.univ.filter (· ≤ r), a j) + (d : ℝ) * ((r.1 + 1 : ℕ) : ℝ))
    (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ y in normCone d m R, ∏ r : Fin m, ‖y r‖ₑ ^ (a r) ∂volume ≤
      ENNReal.ofReal (R ^ ((∑ r : Fin m, a r) + (d : ℝ) * (m : ℝ)) *
        ∏ r : Fin m, ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (Metric.ball 0 1) /
          ((∑ j ∈ Finset.univ.filter (· ≤ r), a j) + (d : ℝ) * ((r.1 + 1 : ℕ) : ℝ)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let cd : ℝ := (d : ℝ) * (volume : Measure E).real (Metric.ball 0 1)
  have hcd_nn : 0 ≤ cd := mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), hfin]; exact hd
  revert a hpos R hR
  induction m with
  | zero =>
    intro a _ R _
    have hcone : normCone d 0 R = Set.univ := by ext y; simp [normCone]
    have hvol : (volume : Measure (Fin 0 → E)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure E)) Set.univ = 1
      rw [Measure.pi_univ, Finset.prod_eq_one fun i _ ↦ Fin.elim0 i]
    rw [hcone, Measure.restrict_univ]
    simp [hvol]
  | succ m ih =>
    intro a hpos R hR
    let a' : Fin m → ℝ := fun i ↦ a i.castSucc
    have hsum_cast : ∀ i : Fin m,
        (∑ j ∈ Finset.univ.filter (· ≤ i), a' j) =
        ∑ j ∈ Finset.univ.filter (· ≤ i.castSucc), a j := by
      intro i
      refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact Fin.castSucc_le_castSucc_iff.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective m h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : j.1 < m := lt_of_le_of_lt hj i.2
        refine ⟨⟨j.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext rfl⟩
    have hpos' : ∀ i : Fin m,
        0 < (∑ j ∈ Finset.univ.filter (· ≤ i), a' j) + (d : ℝ) * ((i.1 + 1 : ℕ) : ℝ) := by
      intro i; rw [hsum_cast i]; exact hpos i.castSucc
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) (Fin.last m)
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) (Fin.last m)).symm
    let F : (Fin (m + 1) → E) → ℝ≥0∞ :=
      Set.indicator (normCone d (m + 1) R) fun y ↦ ∏ r : Fin (m + 1), ‖y r‖ₑ ^ (a r)
    have hF_meas : Measurable F := by
      refine Measurable.indicator ?_ (measurableSet_normCone d (m + 1) R)
      exact Finset.measurable_prod Finset.univ fun r _ ↦
        (measurable_ennreal_rpow (a r)).comp (measurable_pi_apply r).eNorm
    rw [← lintegral_indicator (measurableSet_normCone d (m + 1) R)]
    change ∫⁻ y, F y ∂volume ≤ _
    rw [← hmp.lintegral_comp hF_meas]
    change ∫⁻ p, (F ∘ e.symm) p ∂(volume.prod volume) ≤ _
    rw [lintegral_prod _ (hF_meas.comp e.symm.measurable).aemeasurable]
    change ∫⁻ z : E, ∫⁻ y' : Fin m → E, F (e.symm (z, y')) ∂volume ∂volume ≤ _
    have hinner : ∀ z : E,
        ∫⁻ y' : Fin m → E, F (e.symm (z, y')) ∂volume =
        Set.indicator (Metric.closedBall (0 : E) R)
          (fun z ↦ ‖z‖ₑ ^ (a (Fin.last m)) *
            ∫⁻ y' in normCone d m ‖z‖, ∏ i : Fin m, ‖y' i‖ₑ ^ (a' i) ∂volume) z := by
      intro z
      have hcoord_last : ∀ y' : Fin m → E, e.symm (z, y') (Fin.last m) = z := fun y' ↦ by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hcoord_cast : ∀ (y' : Fin m → E) (i : Fin m), e.symm (z, y') i.castSucc = y' i :=
        fun y' i ↦ by
          have h : (Fin.last m).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
          rw [← h]
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hz : z ∈ Metric.closedBall (0 : E) R
      · rw [Set.indicator_of_mem hz]
        have hmem_iff : ∀ y' : Fin m → E,
            e.symm (z, y') ∈ normCone d (m + 1) R ↔ y' ∈ normCone d m ‖z‖ := by
          intro y'
          simp only [normCone]
          constructor
          · rintro ⟨_, hmono⟩
            refine ⟨fun i ↦ ?_, fun i₁ i₂ hle ↦ ?_⟩
            · simpa [hcoord_cast, hcoord_last] using
                hmono i.castSucc (Fin.last m) (Fin.le_last i.castSucc)
            · simpa [hcoord_cast] using
                hmono i₁.castSucc i₂.castSucc (Fin.castSucc_le_castSucc_iff.mpr hle)
          · rintro ⟨hb, hmono⟩
            refine ⟨fun r ↦ ?_, fun r₁ r₂ hle ↦ ?_⟩
            · refine Fin.lastCases ?_ (fun i ↦ ?_) r
              · rw [hcoord_last]; exact mem_closedBall_zero_iff.mp hz
              · rw [hcoord_cast]; exact (hb i).trans (mem_closedBall_zero_iff.mp hz)
            · revert hle
              refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ hle ↦ ?_) r₂
              · refine Fin.lastCases ?_ (fun i₁ ↦ ?_) r₁
                · exact le_rfl
                · rw [hcoord_cast, hcoord_last]; exact hb i₁
              · revert hle
                refine Fin.lastCases (fun h ↦ ?_) (fun i₁ h ↦ ?_) r₁
                · exact absurd h (not_le_of_gt i₂.castSucc_lt_last)
                · rw [hcoord_cast, hcoord_cast]
                  exact hmono i₁ i₂ (Fin.castSucc_le_castSucc_iff.mp h)
        have hfun : (fun y' : Fin m → E ↦ F (e.symm (z, y'))) =
            fun y' ↦ ‖z‖ₑ ^ (a (Fin.last m)) *
              Set.indicator (normCone d m ‖z‖) (fun y' ↦ ∏ i : Fin m, ‖y' i‖ₑ ^ (a' i)) y' := by
          ext y'
          dsimp only [F]
          by_cases hy : y' ∈ normCone d m ‖z‖
          · rw [Set.indicator_of_mem ((hmem_iff y').mpr hy), Set.indicator_of_mem hy,
              Fin.prod_univ_castSucc, hcoord_last, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ by rw [hcoord_cast]
          · rw [Set.indicator_of_notMem (mt (hmem_iff y').mp hy), Set.indicator_of_notMem hy,
              mul_zero]
        have hm_ind : Measurable (fun y' : Fin m → E ↦
            Set.indicator (normCone d m ‖z‖) (fun y' ↦ ∏ i : Fin m, ‖y' i‖ₑ ^ (a' i)) y') :=
          (Finset.measurable_prod Finset.univ fun i _ ↦
            (measurable_ennreal_rpow (a' i)).comp (measurable_pi_apply i).eNorm).indicator
            (measurableSet_normCone d m ‖z‖)
        rw [hfun, lintegral_const_mul _ hm_ind,
          lintegral_indicator (measurableSet_normCone d m ‖z‖)]
      · rw [Set.indicator_of_notMem hz]
        have hzero : ∀ y' : Fin m → E, F (e.symm (z, y')) = 0 := fun y' ↦ by
          refine Set.indicator_of_notMem (fun hm ↦ hz ?_) _
          rw [mem_closedBall_zero_iff]
          simpa [hcoord_last] using hm.1 (Fin.last m)
        simp [hzero]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_closedBall]
    let Sm : ℝ := (∑ i : Fin m, a' i) + (d : ℝ) * (m : ℝ)
    let Cm : ℝ := ∏ i : Fin m, (cd /
      ((∑ j ∈ Finset.univ.filter (· ≤ i), a' j) + (d : ℝ) * ((i.1 + 1 : ℕ) : ℝ)))
    have hCm_nn : 0 ≤ Cm := Finset.prod_nonneg fun i _ ↦ div_nonneg hcd_nn (hpos' i).le
    have hbound : ∫⁻ z in Metric.closedBall (0 : E) R,
        ‖z‖ₑ ^ (a (Fin.last m)) *
          ∫⁻ y' in normCone d m ‖z‖, ∏ i : Fin m, ‖y' i‖ₑ ^ (a' i) ∂volume ∂volume ≤
        ENNReal.ofReal Cm *
          ∫⁻ z in Metric.closedBall (0 : E) R, ‖0 - z‖ₑ ^ (a (Fin.last m) + Sm) ∂volume := by
      have hm_z : Measurable (fun z : E ↦ ‖0 - z‖ₑ ^ (a (Fin.last m) + Sm)) :=
        (measurable_ennreal_rpow _).comp (continuous_const.sub continuous_id).measurable.eNorm
      rw [← lintegral_const_mul _ hm_z]
      refine lintegral_mono_ae ?_
      have h0_ae : ∀ᵐ z : E ∂volume, z ∉ ({0} : Set E) :=
        compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (0 : E))
      filter_upwards [ae_restrict_of_ae h0_ae] with z hz
      have hz_ne : z ≠ 0 := fun h ↦ hz (Set.mem_singleton_iff.mpr h)
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      have hih := ih a' hpos' ‖z‖ (norm_nonneg z)
      have hrhs : ENNReal.ofReal (‖z‖ ^ Sm * Cm) = ENNReal.ofReal Cm * ‖z‖ₑ ^ Sm := by
        rw [mul_comm, ENNReal.ofReal_mul hCm_nn, ← ENNReal.ofReal_rpow_of_pos hz_pos, ofReal_norm]
      calc ‖z‖ₑ ^ (a (Fin.last m)) *
            ∫⁻ y' in normCone d m ‖z‖, ∏ i : Fin m, ‖y' i‖ₑ ^ (a' i) ∂volume
          ≤ ‖z‖ₑ ^ (a (Fin.last m)) * ENNReal.ofReal (‖z‖ ^ Sm * Cm) := by gcongr
        _ = ENNReal.ofReal Cm * (‖z‖ₑ ^ (a (Fin.last m)) * ‖z‖ₑ ^ Sm) := by rw [hrhs]; ring
        _ = ENNReal.ofReal Cm * ‖0 - z‖ₑ ^ (a (Fin.last m) + Sm) := by
            rw [← ENNReal.rpow_add _ _ (by simp [hz_ne]) (by simp), zero_sub, eNorm_neg]
    have hs_gt : -(Module.finrank ℝ E : ℝ) < a (Fin.last m) + Sm := by
      rw [hfin]
      have hlast := hpos (Fin.last m)
      have hfilt : Finset.univ.filter (· ≤ Fin.last m) = Finset.univ := by
        ext r; simp [Fin.le_last]
      rw [hfilt, Fin.sum_univ_castSucc] at hlast
      have hcast : (((Fin.last m).1 + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by simp
      rw [hcast] at hlast
      dsimp only [Sm, a']
      linarith
    have htau := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (mu := (volume : Measure E))
      hs_gt hR (0 : E)
    refine hbound.trans ?_
    rw [htau, ← ENNReal.ofReal_mul hCm_nn]
    have hsum_all : (∑ r : Fin (m + 1), a r) + (d : ℝ) * ((m + 1 : ℕ) : ℝ) =
        (Module.finrank ℝ E : ℝ) + (a (Fin.last m) + Sm) := by
      rw [hfin, Fin.sum_univ_castSucc]; dsimp only [Sm, a']; push_cast; ring
    have hprod_all : (∏ r : Fin (m + 1), (cd /
        ((∑ j ∈ Finset.univ.filter (· ≤ r), a j) + (d : ℝ) * ((r.1 + 1 : ℕ) : ℝ)))) =
        Cm * (cd / ((Module.finrank ℝ E : ℝ) + (a (Fin.last m) + Sm))) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ by rw [hsum_cast i]; rfl
      · have hfilt : Finset.univ.filter (· ≤ Fin.last m) = Finset.univ := by
          ext r; simp [Fin.le_last]
        rw [hfilt, ← hsum_all]; rfl
    have heq : Cm * ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (Metric.ball 0 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + (a (Fin.last m) + Sm)) /
          ((Module.finrank ℝ E : ℝ) + (a (Fin.last m) + Sm)))) =
        R ^ ((∑ r : Fin (m + 1), a r) + (d : ℝ) * ((m + 1 : ℕ) : ℝ)) *
          ∏ r : Fin (m + 1), (cd /
            ((∑ j ∈ Finset.univ.filter (· ≤ r), a j) + (d : ℝ) * ((r.1 + 1 : ℕ) : ℝ))) := by
      rw [hprod_all, ← hsum_all, hfin]
      dsimp only [cd]; ring
    rw [heq]

end

end Papers.arxiv_2501_08151
