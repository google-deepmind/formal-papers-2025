module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Daniel W. Cranston, "A
   Linear Kernel for Independent Set Reconfiguration in Planar Graphs", arXiv:2506.03319 (v2),
   https://arxiv.org/abs/2506.03319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03319.Defs
public import PaperLib.Combinatorics.GraphMinor.MaderDensity
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Ring

/-!
# Bounding $\mathcal{C}_1$ and $\mathcal{C}_3$ and Neighborhood Complexity

Formalizes Section 2.2 of Nicolas Bousquet and Daniel W. Cranston, *A Linear Kernel for Independent
Set Reconfiguration in Planar Graphs* (`arXiv:2506.03319v2`), proved strictly under standard Lean
axioms. All general $K_{3,r}$-minor-free bounds (including `clm:C1`, `clm:C3`, Corollary
`general-complexity`, and the combined $|\mathcal{C}_1| + |\mathcal{C}_3|$ lemma), Euler
planar-complexity bounds, and $5$-color planar bounds are unconditional; the sharp $4$-color planar
bounds (`tokenJumpReachable_of_card_classC1_ge_four_mul_of_planar` and
`card_classC1_add_classC3_le_twelve_mul_of_planar`) take an explicit $4$-colorability hypothesis
`G.Colorable 4` (reflecting the Four Color Theorem without custom axioms).

## Main results

- Lemma `clm:C1`: `tokenJumpReachable_of_card_classC1_ge_mul_of_colorable`,
  `card_classC1_lt_mul_of_not_tokenJumpReachable`,
  `tokenJumpReachable_of_card_classC1_ge_of_not_isMinor_K3r`,
  `tokenJumpReachable_of_card_classC1_ge_four_mul_of_planar`,
  `tokenJumpReachable_of_card_classC1_ge_five_mul_of_planar`.
- Lemma `clm:C3`: `card_projClass_lt_of_not_isMinor_K3r`, `card_classC3_le`,
  `card_classC3_le_two_mul_of_planar`.
- Lemma `planar-complexity`: `card_twoClassKeys_subset_le`,
  `numTwoClasses_le_three_mul_of_planar`, `numGeThreeClasses_le_two_mul_of_planar`,
  `planar_complexity`.
- Corollary `general-complexity`: `numTwoClasses_add_numGeThreeClasses_le_of_not_isMinor_K3r`,
  `numTwoClasses_add_numGeThreeClasses_le_general_card`, `general_complexity`.
- Combined Lemma (L451--462): `card_classC1_add_classC3_le_of_not_isMinor_K3r_linear`,
  `card_classC1_add_classC3_le_of_not_isMinor_K3r`,
  `card_classC1_add_classC3_le_twelve_mul_of_planar`,
  `card_classC1_add_classC3_le_thirteen_mul_of_planar`.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`), Section 2.2 (`subsec:C1C3`, `C1C3:sec`): Lemmas `clm:C1`/`clm1`,
`clm:C3`/`clm2`, `planar-complexity`, Corollary `general-complexity`, and the combined
$|\mathcal{C}_1| + |\mathcal{C}_3|$ lemma (L451--462).
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 1. Lemma `clm:C1`: Reachability from a Large $\mathcal{C}_1$ -/

section ClassC1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two-phase token-jumping reconfiguration from an independent set `I ⊆ X` to an equicardinal
independent set `I_m ⊆ classC1 G X`: while some `v ∈ J \ I_m` has a neighbor `w ∈ I_m \ J`, jump
`v → w` (unique neighbor in `X` preserves independence); once no such edge remains, jump remaining
tokens arbitrarily to unoccupied vertices of `I_m`. -/
private lemma tokenJumpReachable_of_subset_classC1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I I_m : Finset V} (hIX : I ⊆ X) (hIm_sub : I_m ⊆ classC1 G X)
    (hI : G.IsIndepSet (I : Set V)) (hIm : G.IsIndepSet (I_m : Set V))
    (hcard : I.card = I_m.card) : TokenJumpReachable G I I_m := by
  suffices h_ind : ∀ n : ℕ, ∀ J : Finset V,
      J ⊆ I ∪ I_m → G.IsIndepSet (J : Set V) → J.card = I_m.card → (J \ I_m).card = n →
      TokenJumpReachable G J I_m from
    h_ind (I \ I_m).card I Finset.subset_union_left hI hcard rfl
  intro n
  induction n with
  | zero =>
    intro J _ _ hJcard hsdiff
    have hsub : J ⊆ I_m := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff)
    rw [Finset.eq_of_subset_of_card_le hsub hJcard.ge]; exact .refl
  | succ m ih =>
    intro J hJsub hJind hJcard hsdiff
    have hcard_J := Finset.card_sdiff_add_card_inter J I_m
    have hcard_Im := Finset.card_sdiff_add_card_inter I_m J
    rw [Finset.inter_comm] at hcard_Im
    have hstep : ∃ v ∈ J \ I_m, ∃ w ∈ I_m \ J, ∀ u ∈ J.erase v, ¬ G.Adj u w := by
      by_cases hedge : ∃ v ∈ J \ I_m, ∃ w ∈ I_m \ J, G.Adj v w
      · obtain ⟨v, hv, w, hw, hvw⟩ := hedge
        refine ⟨v, hv, w, hw, fun u hu hadj ↦ ?_⟩
        obtain ⟨huv, huJ⟩ := Finset.mem_erase.mp hu
        have hwIm : w ∈ I_m := (Finset.mem_sdiff.mp hw).1
        by_cases huIm : u ∈ I_m
        · exact hIm huIm hwIm hadj.ne hadj
        · have huI : u ∈ I := (Finset.mem_union.mp (hJsub huJ)).resolve_right huIm
          have hvI : v ∈ I := (Finset.mem_union.mp (hJsub (Finset.mem_sdiff.mp hv).1)).resolve_right
            (Finset.mem_sdiff.mp hv).2
          have hpair : ({u, v} : Finset V) ⊆ xNbr G X w := fun z hz ↦ by
            rw [mem_xNbr_iff]
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ⟨hIX huI, hadj.symm⟩
            · rw [Finset.mem_singleton.mp hz']; exact ⟨hIX hvI, hvw.symm⟩
          have h2 : 2 ≤ (xNbr G X w).card := by
            simpa [Finset.card_pair huv] using Finset.card_le_card hpair
          have h1 : (xNbr G X w).card ≤ 1 := (mem_classC1_iff.mp (hIm_sub hwIm)).2
          omega
      · push Not at hedge
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (J \ I_m).card by omega)
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (I_m \ J).card by omega)
        refine ⟨v, hv, w, hw, fun u hu hadj ↦ ?_⟩
        by_cases huIm : u ∈ I_m
        · exact hIm huIm (Finset.mem_sdiff.mp hw).1 hadj.ne hadj
        · exact hedge u (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hu).2, huIm⟩) w hw hadj
    obtain ⟨v, hv, w, hw, hno⟩ := hstep
    obtain ⟨hvJ, _⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hwIm, hwJ⟩ := Finset.mem_sdiff.mp hw
    let J' : Finset V := insert w (J.erase v)
    have hJ'sub : J' ⊆ I ∪ I_m := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_union_right I hwIm
      · exact hJsub (Finset.mem_of_mem_erase hz')
    have hJ'ind : G.IsIndepSet (J' : Set V) := fun x hx y hy hxy hadj ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hxy rfl
      · exact hno y hy' hadj.symm
      · exact hno x hx' hadj
      · exact hJind (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy hadj
    have hadj : TokenJumpAdj G J J' := TokenJumpAdj.of_insert_erase hJind hJ'ind hvJ hwJ
    have hsdiff_eq : J' \ I_m = (J \ I_m).erase v := by
      ext z; simp only [J', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      refine ⟨?_, fun ⟨hzv, hzJ, hzIm⟩ ↦ ⟨Or.inr ⟨hzv, hzJ⟩, hzIm⟩⟩
      rintro ⟨rfl | ⟨hzv, hzJ⟩, hzIm⟩
      · exact (hzIm hwIm).elim
      · exact ⟨hzv, hzJ, hzIm⟩
    have hsdiff' : (J' \ I_m).card = m := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hv, hsdiff, Nat.add_sub_cancel]
    exact (TokenJumpReachable.single hadj).trans
      (ih J' hJ'sub hJ'ind (hadj.card_eq.symm.trans hJcard) hsdiff')

/-- **Lemma `clm:C1` (coloring form)**: if `G` is `c`-colorable and the projection class
$\mathcal{C}_1$ relative to $X = I_s \cup I_t$ has size at least $c k$, then `I_s` and `I_t`
are token-jump reachable in `G`. -/
theorem tokenJumpReachable_of_card_classC1_ge_mul_of_colorable
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {c k : ℕ} (hcol : G.Colorable c)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hC1 : c * k ≤ (classC1 G (keyVertices I_s I_t)).card) : TokenJumpReachable G I_s I_t := by
  set X := keyVertices I_s I_t
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · obtain ⟨C⟩ := hcol
    have : IsEmpty V := ⟨fun v ↦ (C v).elim0⟩
    rw [Finset.eq_empty_of_isEmpty I_s, Finset.eq_empty_of_isEmpty I_t]; exact .refl
  · obtain ⟨C⟩ := hcol
    have hcol_ind : (G.induce (classC1 G X : Set V)).Colorable c :=
      ⟨C.comp (Embedding.induce (classC1 G X : Set V)).toHom⟩
    obtain ⟨J, hJind, hJcard⟩ := exists_isIndepSet_mul_card_ge_of_colorable hcol_ind
    have hk_le : k ≤ J.card := by
      have hcard_eq : Fintype.card (classC1 G X : Set V) = (classC1 G X).card := Fintype.card_coe _
      rw [hcard_eq] at hJcard
      exact Nat.le_of_mul_le_mul_left (hC1.trans hJcard) hc_pos
    let I_m' : Finset V := J.map (Function.Embedding.subtype (· ∈ (classC1 G X : Set V)))
    obtain ⟨I_m, hIm_sub', hIm_card⟩ :=
      Finset.exists_subset_card_eq (by simpa [I_m'] using hk_le : k ≤ I_m'.card)
    have hIm_sub : I_m ⊆ classC1 G X := fun v hv ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (hIm_sub' hv); exact u.2
    have hIm_ind : G.IsIndepSet (I_m : Set V) := fun u hu v hv hne hadj ↦ by
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp (hIm_sub' hu)
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (hIm_sub' hv)
      exact hJind hu' hv' (fun h ↦ hne (congrArg Subtype.val h)) hadj
    have hIsX : I_s ⊆ X := by rw [show X = keyVertices I_s I_t from rfl, keyVertices_def]; simp
    have hItX : I_t ⊆ X := by rw [show X = keyVertices I_s I_t from rfl, keyVertices_def]; simp
    exact (tokenJumpReachable_of_subset_classC1 hIsX hIm_sub hIs hIm_ind
      (hIs_card.trans hIm_card.symm)).trans
      (tokenJumpReachable_of_subset_classC1 hItX hIm_sub hIt hIm_ind
        (hIt_card.trans hIm_card.symm)).symm

/-- Contrapositive of Lemma `clm:C1`: if `I_s` and `I_t` are not token-jump reachable in a
`c`-colorable graph `G`, then $|\mathcal{C}_1| < c k$. -/
theorem card_classC1_lt_mul_of_not_tokenJumpReachable
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {c k : ℕ} (hcol : G.Colorable c)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hnot : ¬ TokenJumpReachable G I_s I_t) :
    (classC1 G (keyVertices I_s I_t)).card < c * k :=
  lt_of_not_ge fun hge ↦
    hnot (tokenJumpReachable_of_card_classC1_ge_mul_of_colorable hcol hIs hIt hIs_card hIt_card hge)

/-- Unconditional $K_{3,r}$-minor-free specialization of Lemma `clm:C1` via the linear
$(4 r + 2)$-coloring bound under standard Lean axioms. -/
theorem tokenJumpReachable_of_card_classC1_ge_of_not_isMinor_K3r
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {r k : ℕ}
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hC1 : (4 * r + 2) * k ≤ (classC1 G (keyVertices I_s I_t)).card) :
    TokenJumpReachable G I_s I_t :=
  tokenJumpReachable_of_card_classC1_ge_mul_of_colorable
    (colorable_of_not_isMinor_completeBipartiteGraph_fin3 hminor) hIs hIt hIs_card hIt_card hC1

/-- Sharp planar specialization of Lemma `clm:C1` ($|\mathcal{C}_1| \ge 4 k$) given an explicit
$4$-coloring of `G`. -/
theorem tokenJumpReachable_of_card_classC1_ge_four_mul_of_planar
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {k : ℕ}
    (_hplanar : G.IsTopologicallyPlanar) (h4col : G.Colorable 4)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hC1 : 4 * k ≤ (classC1 G (keyVertices I_s I_t)).card) : TokenJumpReachable G I_s I_t :=
  tokenJumpReachable_of_card_classC1_ge_mul_of_colorable
    h4col hIs hIt hIs_card hIt_card hC1

/-- Planar specialization of Lemma `clm:C1` ($|\mathcal{C}_1| \ge 5 k$) under standard Lean
axioms via Thomassen's $5$-colorability theorem. -/
theorem tokenJumpReachable_of_card_classC1_ge_five_mul_of_planar
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {k : ℕ}
    (hplanar : G.IsTopologicallyPlanar)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hC1 : 5 * k ≤ (classC1 G (keyVertices I_s I_t)).card) : TokenJumpReachable G I_s I_t :=
  tokenJumpReachable_of_card_classC1_ge_mul_of_colorable
    hplanar.colorable_five hIs hIt hIs_card hIt_card hC1

end ClassC1

/-! ### 2. Lemma `clm:C3`: Bounding $\mathcal{C}_3$ via $K_{3,r}$-Minor Exclusion -/

section ClassC3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every projection class $\mathcal{C}_Y$ with $|Y| \ge 3$ in a $K_{3,r}$-minor-free graph has
strictly fewer than $r$ vertices. -/
theorem card_projClass_lt_of_not_isMinor_K3r {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {r : ℕ}
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G) (hY3 : 3 ≤ Y.card) :
    (projClass G X Y).card < r := by
  by_contra hge
  push Not at hge
  obtain ⟨Y₀, hY₀_sub, hY₀_card⟩ := Finset.exists_subset_card_eq hY3
  obtain ⟨C₀, hC₀_sub, hC₀_card⟩ := Finset.exists_subset_card_eq hge
  let eY : Fin 3 ≃ Y₀ := (Fintype.equivFinOfCardEq (by simp [hY₀_card])).symm
  let eC : Fin r ≃ C₀ := (Fintype.equivFinOfCardEq (by simp [hC₀_card])).symm
  let f : Fin 3 ⊕ Fin r → V := Sum.elim (fun i ↦ (eY i).1) (fun j ↦ (eC j).1)
  have hf_adj : ∀ (i : Fin 3) (j : Fin r), G.Adj (eY i).1 (eC j).1 := fun i j ↦
    (adj_of_mem_projClass (hC₀_sub (eC j).2) (hY₀_sub (eY i).2)).symm
  have hf_inj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · exact congrArg Sum.inl (eY.injective (Subtype.ext heq))
    · exact ((hf_adj i₁ j₂).ne heq).elim
    · exact ((hf_adj i₂ j₁).ne' heq).elim
    · exact congrArg Sum.inr (eC.injective (Subtype.ext heq))
  exact hminor <| IsMinor.of_injective_of_adj hf_inj fun u v huv ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · simp at huv
    · exact hf_adj i j'
    · exact (hf_adj i' j).symm
    · simp at huv

/-- **Lemma `clm:C3`**: in any $K_{3,r}$-minor-free graph,
$|\mathcal{C}_3| \le (r - 1) N_3(G)$. -/
theorem card_classC3_le {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {r : ℕ}
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G) :
    (classC3 G X).card ≤ (r - 1) * numGeThreeClasses G X := by
  rw [card_classC3_eq_sum, numGeThreeClasses_def]
  calc ∑ Y ∈ geThreeClassKeys G X, (projClass G X Y).card
      ≤ ∑ _Y ∈ geThreeClassKeys G X, (r - 1) := Finset.sum_le_sum fun Y hY ↦ by
        have hlt := card_projClass_lt_of_not_isMinor_K3r (X := X) hminor
          (mem_geThreeClassKeys_iff.mp hY).2.1
        omega
    _ = (r - 1) * (geThreeClassKeys G X).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Planar ($r = 3$) specialization of Lemma `clm:C3`: every topologically planar graph excludes
$K_{3,3}$ as a minor and hence satisfies $|\mathcal{C}_3| \le 2 N_3(G)$. -/
theorem card_classC3_le_two_mul_of_planar {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V}
    (hplanar : G.IsTopologicallyPlanar) :
    (classC3 G X).card ≤ 2 * numGeThreeClasses G X := by
  have hnot33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
    ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hplanar)
      |>.not_isMinor_completeBipartiteGraph_fin3
  simpa using card_classC3_le (X := X) hnot33

end ClassC3

/-! ### 3. Lemma `planar-complexity`: Euler Complexity Bounds for Planar Graphs -/

section PlanarComplexity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite graph satisfying Euler's planar edge bound has at most `3 * |W|` edges. -/
private lemma ncard_edgeSet_le_three_mul_of_euler {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.SatisfiesEulerPlanarBound) : H.edgeSet.ncard ≤ 3 * Fintype.card W := by
  by_cases h3 : 3 ≤ Fintype.card W
  · have h := hH.1 (by rwa [Nat.card_eq_fintype_card])
    rw [Nat.card_eq_fintype_card] at h; omega
  · classical
    have hsum : 2 * H.edgeFinset.card = ∑ u : W, H.degree u :=
      H.sum_degrees_eq_twice_card_edges.symm
    have hle : ∑ u : W, H.degree u ≤ Fintype.card W * Fintype.card W :=
      (Finset.sum_le_sum fun u _ ↦ (H.degree_lt_card_verts u).le).trans (by simp)
    have hedge : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have hsq : Fintype.card W * Fintype.card W ≤ 2 * Fintype.card W :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Localized $2$-class bound when `S ⊆ X`: contracting each $2$-class witness onto the smaller
endpoint in `S` realizes the $2$-class adjacency graph on `S` as a minor of `G`. -/
private lemma card_twoClassKeys_subset_le_of_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {X S : Finset V} (hplanar : G.IsTopologicallyPlanar) (hSX : S ⊆ X) :
    ((twoClassKeys G X).filter (· ⊆ S)).card ≤ 3 * S.card := by
  classical
  let H : SimpleGraph S :=
    { Adj := fun u v ↦ u ≠ v ∧ ({u.1, v.1} : Finset V) ∈ twoClassKeys G X
      symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let B : S → Set V := fun u ↦
    {u.1} ∪ {x : V | ∃ (v : S) (_ : eS u < eS v)
      (hmem : ({u.1, v.1} : Finset V) ∈ twoClassKeys G X),
      x = (mem_twoClassKeys_iff.mp hmem).2.2.choose}
  have hH_minor : IsMinor H G := by
    refine (isMinor_iff H G).mpr ⟨B, (isMinorModel_iff H G B).mpr ⟨fun u ↦ ⟨u.1, Or.inl rfl⟩,
      ?_, ?_, ?_⟩⟩
    · intro u
      rw [connected_iff]
      refine ⟨fun x y ↦ ?_, ⟨⟨u.1, Or.inl rfl⟩⟩⟩
      have hreach : ∀ z : B u, (G.induce (B u)).Reachable ⟨u.1, Or.inl rfl⟩ z := by
        rintro ⟨z, rfl | ⟨v, _, hmem, rfl⟩⟩
        · exact .refl _
        · have hw := (mem_twoClassKeys_iff.mp hmem).2.2.choose_spec
          exact Adj.reachable (adj_of_mem_projClass hw (Finset.mem_insert_self u.1 {v.1})).symm
      exact (hreach x).symm.trans (hreach y)
    · intro u₁ u₂ hne
      rw [Set.disjoint_left]
      rintro x (rfl | ⟨v₁, hlt₁, hmem₁, rfl⟩) (hx₂ | ⟨v₂, hlt₂, hmem₂, heq⟩)
      · exact hne (Subtype.ext hx₂)
      · exact (mem_projClass_iff.mp (mem_twoClassKeys_iff.mp hmem₂).2.2.choose_spec).1
          (heq ▸ hSX u₁.2)
      · exact (mem_projClass_iff.mp (mem_twoClassKeys_iff.mp hmem₁).2.2.choose_spec).1
          (hx₂ ▸ hSX u₂.2)
      · have hw₁ := (mem_twoClassKeys_iff.mp hmem₁).2.2.choose_spec
        have hw₂ := (mem_twoClassKeys_iff.mp hmem₂).2.2.choose_spec
        have hpair : ({u₁.1, v₁.1} : Finset V) = {u₂.1, v₂.1} := by
          rw [← (mem_projClass_iff.mp hw₁).2, heq, (mem_projClass_iff.mp hw₂).2]
        rcases Finset.mem_insert.mp (hpair ▸ Finset.mem_insert_self u₁.1 {v₁.1}) with hu_eq | hv₂
        · exact hne (Subtype.ext hu_eq)
        · rcases Finset.mem_insert.mp (hpair.symm ▸ Finset.mem_insert_self u₂.1 {v₂.1}) with
            hu_eq | hv₁
          · exact hne (Subtype.ext hu_eq.symm)
          · have h1 : u₁ = v₂ := Subtype.ext (Finset.mem_singleton.mp hv₂)
            have h2 : u₂ = v₁ := Subtype.ext (Finset.mem_singleton.mp hv₁)
            exact lt_asymm (h2 ▸ hlt₁) (h1 ▸ hlt₂)
    · intro u v ⟨hne, hmem⟩
      rcases lt_or_gt_of_ne (eS.injective.ne hne) with hlt | hlt
      · exact ⟨_, Or.inr ⟨v, hlt, hmem, rfl⟩, v.1, Or.inl rfl,
          adj_of_mem_projClass (mem_twoClassKeys_iff.mp hmem).2.2.choose_spec
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self v.1))⟩
      · have hmem' : ({v.1, u.1} : Finset V) ∈ twoClassKeys G X := by rwa [Finset.pair_comm]
        exact ⟨u.1, Or.inl rfl, _, Or.inr ⟨u, hlt, hmem', rfl⟩,
          (adj_of_mem_projClass (mem_twoClassKeys_iff.mp hmem').2.2.choose_spec
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self u.1))).symm⟩
  have hH_wagner : H.IsWagnerPlanar :=
    ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hplanar).of_isMinor hH_minor
  have hH_edges : H.edgeSet.ncard ≤ 3 * S.card := by
    simpa [Fintype.card_coe] using
      ncard_edgeSet_le_three_mul_of_euler hH_wagner.satisfiesEulerPlanarBound
  let φ : Sym2 S → Finset V :=
    Sym2.lift ⟨fun u v ↦ ({u.1, v.1} : Finset V), fun u v ↦ Finset.pair_comm u.1 v.1⟩
  have hcover : (twoClassKeys G X).filter (· ⊆ S) ⊆ H.edgeFinset.image φ := fun Y hY ↦ by
    obtain ⟨hY2, hYS⟩ := Finset.mem_filter.mp hY
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_twoClassKeys_iff.mp hY2).2.1
    refine Finset.mem_image.mpr
      ⟨s(⟨a, hYS (Finset.mem_insert_self a {b})⟩,
        ⟨b, hYS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩), ?_, rfl⟩
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨fun h ↦ hab (congrArg Subtype.val h), hY2⟩
  calc ((twoClassKeys G X).filter (· ⊆ S)).card
      ≤ (H.edgeFinset.image φ).card := Finset.card_le_card hcover
    _ ≤ H.edgeFinset.card := Finset.card_image_le
    _ = H.edgeSet.ncard := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
    _ ≤ 3 * S.card := hH_edges

/-- Localized planar $2$-class bound: for any subset `S` of vertices in a topologically planar
graph `G`, at most `3 * S.card` nonempty $2$-classes have their key pair contained in `S`. -/
theorem card_twoClassKeys_subset_le {G : SimpleGraph V} [DecidableRel G.Adj] {X S : Finset V}
    (hplanar : G.IsTopologicallyPlanar) :
    ((twoClassKeys G X).filter (· ⊆ S)).card ≤ 3 * S.card := by
  have hsub : (twoClassKeys G X).filter (· ⊆ S) ⊆ (twoClassKeys G X).filter (· ⊆ S ∩ X) :=
    fun Y hY ↦ by
      rw [Finset.mem_filter] at hY ⊢
      exact ⟨hY.1, Finset.subset_inter hY.2 (mem_twoClassKeys_iff.mp hY.1).1⟩
  calc ((twoClassKeys G X).filter (· ⊆ S)).card
      ≤ ((twoClassKeys G X).filter (· ⊆ S ∩ X)).card := Finset.card_le_card hsub
    _ ≤ 3 * (S ∩ X).card :=
        card_twoClassKeys_subset_le_of_subset hplanar Finset.inter_subset_right
    _ ≤ 3 * S.card := Nat.mul_le_mul_left 3 (Finset.card_le_card Finset.inter_subset_left)

/-- First part of Lemma `planar-complexity`: in a topologically planar graph,
$N_2(G) \le 3 |X|$. -/
theorem numTwoClasses_le_three_mul_of_planar {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V}
    (hplanar : G.IsTopologicallyPlanar) : numTwoClasses G X ≤ 3 * X.card := by
  have hfilt : (twoClassKeys G X).filter (· ⊆ X) = twoClassKeys G X :=
    Finset.filter_true_of_mem fun Y hY ↦ (mem_twoClassKeys_iff.mp hY).1
  rw [numTwoClasses_def, ← hfilt]
  exact card_twoClassKeys_subset_le hplanar

/-- Second part of Lemma `planar-complexity`: in a topologically planar graph,
$N_3(G) \le 2 |X|$, proved via the bipartite subgraph on $X \sqcup \mathrm{geThreeClassKeys}$
and Euler's triangle-free planar edge bound. -/
theorem numGeThreeClasses_le_two_mul_of_planar {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hplanar : G.IsTopologicallyPlanar) :
    numGeThreeClasses G X ≤ 2 * X.card := by
  classical
  rw [numGeThreeClasses_def]
  let K := geThreeClassKeys G X
  change K.card ≤ 2 * X.card
  rcases Nat.eq_zero_or_pos K.card with hK0 | hKpos
  · omega
  · obtain ⟨Y₀, hY₀⟩ := Finset.card_pos.mp hKpos
    have hX3 : 3 ≤ X.card :=
      (mem_geThreeClassKeys_iff.mp hY₀).2.1.trans
        (Finset.card_le_card (mem_geThreeClassKeys_iff.mp hY₀).1)
    let B : SimpleGraph (X ⊕ K) :=
      { Adj := fun a b ↦ match a, b with
          | Sum.inl x, Sum.inr Y => x.1 ∈ Y.1
          | Sum.inr Y, Sum.inl x => x.1 ∈ Y.1
          | _, _ => False
        symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
        loopless := ⟨fun a h ↦ by cases a <;> exact h⟩ }
    have hB_cf : B.CliqueFree 3 := fun s hs ↦ by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
      have h1 := hs.1 (by simp) (by simp) hab
      have h2 := hs.1 (by simp) (by simp) hac
      have h3 := hs.1 (by simp) (by simp) hbc
      rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;>
        simp [B] at h1 h2 h3
    let w : K → V := fun Y ↦ (mem_geThreeClassKeys_iff.mp Y.2).2.2.choose
    have hw : ∀ Y : K, w Y ∈ projClass G X Y.1 :=
      fun Y ↦ (mem_geThreeClassKeys_iff.mp Y.2).2.2.choose_spec
    let f0 : X ⊕ K → V := Sum.elim Subtype.val w
    have hf0_adj : ∀ ⦃a b : X ⊕ K⦄, B.Adj a b → G.Adj (f0 a) (f0 b) := by
      rintro (x | Y) (x' | Y') h
      · exact h.elim
      · exact (adj_of_mem_projClass (hw Y') h).symm
      · exact adj_of_mem_projClass (hw Y) h
      · exact h.elim
    have hf0_inj : Function.Injective f0 := by
      rintro (x₁ | Y₁) (x₂ | Y₂) heq
      all_goals dsimp only [f0, Sum.elim_inl, Sum.elim_inr] at heq
      · exact congrArg Sum.inl (Subtype.ext heq)
      · exact ((mem_projClass_iff.mp (hw Y₂)).1 (heq ▸ x₁.2)).elim
      · exact ((mem_projClass_iff.mp (hw Y₁)).1 (heq.symm ▸ x₂.2)).elim
      · have hYeq : Y₁.1 = Y₂.1 := by
          rw [← (mem_projClass_iff.mp (hw Y₁)).2, heq, (mem_projClass_iff.mp (hw Y₂)).2]
        exact congrArg Sum.inr (Subtype.ext hYeq)
    have hB_planar : B.IsTopologicallyPlanar :=
      (Copy.mk ⟨f0, fun h ↦ hf0_adj h⟩ hf0_inj).isTopologicallyPlanar hplanar
    have hcard_B : Nat.card (X ⊕ K) = X.card + K.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have heuler : B.edgeSet.ncard + 4 ≤ 2 * (X.card + K.card) := by
      simpa [hcard_B] using hB_planar.ncard_edgeSet_add_four_le_of_cliqueFree (by omega) hB_cf
    let P : Finset (Σ _ : K, V) := (Finset.univ : Finset K).sigma fun Y ↦ Y.1
    have hP_lb : 3 * K.card ≤ P.card := by
      rw [Finset.card_sigma]
      calc 3 * K.card = ∑ _Y : K, 3 := by simp [mul_comm]
        _ ≤ ∑ Y : K, Y.1.card :=
            Finset.sum_le_sum fun Y _ ↦ (mem_geThreeClassKeys_iff.mp Y.2).2.1
    let g : {p : Σ _ : K, V // p ∈ P} → Sym2 (X ⊕ K) := fun p ↦
      s(Sum.inl ⟨p.1.2, (mem_geThreeClassKeys_iff.mp p.1.1.2).1 (Finset.mem_sigma.mp p.2).2⟩,
        Sum.inr p.1.1)
    have hP_ub : P.card ≤ B.edgeFinset.card := by
      rw [show P.card = (Finset.univ : Finset {p // p ∈ P}).card by simp]
      refine Finset.card_le_card_of_injOn g (fun p _ ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
      · rw [Finset.mem_coe, mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact (Finset.mem_sigma.mp p.2).2
      · rcases Sym2.eq_iff.mp heq with ⟨hx, hY⟩ | ⟨habs, _⟩
        · exact Subtype.ext (Sigma.ext (Sum.inr.inj hY)
            (heq_of_eq (congrArg Subtype.val (Sum.inl.inj hx))))
        · exact (Sum.inl_ne_inr habs).elim
    have hedge_eq : B.edgeFinset.card = B.edgeSet.ncard := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    omega

/-- **Lemma `planar-complexity`**: if `G` is topologically planar and $|I_s| = |I_t| = k$, then
$N_2(G) \le 3 |X| \le 6 k$ and $N_3(G) \le 2 |X| \le 4 k$ for $X = I_s \cup I_t$. -/
theorem planar_complexity {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {k : ℕ}
    (hplanar : G.IsTopologicallyPlanar) (hIs_card : I_s.card = k) (hIt_card : I_t.card = k) :
    let X := keyVertices I_s I_t
    numTwoClasses G X ≤ 3 * X.card ∧ numTwoClasses G X ≤ 6 * k ∧
      numGeThreeClasses G X ≤ 2 * X.card ∧ numGeThreeClasses G X ≤ 4 * k := by
  intro X
  have hX : X.card ≤ 2 * k := card_keyVertices_le_two_mul hIs_card hIt_card
  have hN2 : numTwoClasses G X ≤ 3 * X.card := numTwoClasses_le_three_mul_of_planar hplanar
  have hN3 : numGeThreeClasses G X ≤ 2 * X.card := numGeThreeClasses_le_two_mul_of_planar hplanar
  exact ⟨hN2, by omega, hN3, by omega⟩

end PlanarComplexity

/-! ### 4. Corollary `general-complexity` Under Standard Lean Axioms -/

section GeneralComplexity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma four_mul_add_two_le_pow (r : ℕ) : 4 * r + 2 ≤ 2 ^ (4 * r + 2) := by
  induction r with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (4 * (m + 1) + 2) = 16 * 2 ^ (4 * m + 2) := by
      rw [show 4 * (m + 1) + 2 = (4 * m + 2) + 4 by omega, pow_add]; ring
    omega

private lemma linear_trace_const_le_pow (r : ℕ) :
    4 * r + 2 + 2 ^ (4 * r + 2) ≤ 2 ^ (4 * r + 3) := by
  have hlin := four_mul_add_two_le_pow r
  have h2 : 2 ^ (4 * r + 3) = 2 * 2 ^ (4 * r + 2) := by
    rw [show 4 * r + 3 = (4 * r + 2) + 1 by omega, pow_succ]; ring
  omega

/-- Unconditional $K_{3,r}$-minor-free neighborhood complexity bound under standard Lean axioms,
combining the linear $K_{3,r}$-minor edge-density bound with radius-$1$ linear neighborhood
complexity: $N_2(G) + N_3(G) \le (4 r + 2 + 2^{4 r + 2}) |X|$. -/
theorem numTwoClasses_add_numGeThreeClasses_le_of_not_isMinor_K3r
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {r : ℕ}
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G) :
    numTwoClasses G X + numGeThreeClasses G X ≤
      (4 * r + 2 + 2 ^ (4 * r + 2)) * X.card := by
  have hc : ∀ {n : ℕ} (F : SimpleGraph (Fin n)), IsMinor F G →
      F.edgeSet.ncard ≤ (2 * r + 1) * n := fun F hFG ↦ by
    simpa [Nat.card_fin] using
      ncard_edgeSet_le_of_not_isMinor_completeBipartiteGraph_fin3
        (fun h ↦ hminor (h.trans hFG))
  have hbound := card_openNeighborTracesGeTwo_le_of_minor_edge_bound hc X
  rw [numTwoClasses_add_numGeThreeClasses]
  simpa [show 2 * (2 * r + 1) = 4 * r + 2 by omega] using hbound

/-- Intermediate complexity bound from Corollary `general-complexity` proved strictly under
standard Lean axioms: $N_2(G) + N_3(G) \le 4^{r+3} r (r+3)^{2r+4} 2^{3r+6} |X|$ for any
$K_{3,r}$-minor-free graph `G` with $r \ge 1$. -/
theorem numTwoClasses_add_numGeThreeClasses_le_general_card
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {r : ℕ} (hr : 1 ≤ r)
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G) :
    numTwoClasses G X + numGeThreeClasses G X ≤
      4 ^ (r + 3) * r * (r + 3) ^ (2 * r + 4) * 2 ^ (3 * r + 6) * X.card := by
  have h1 := numTwoClasses_add_numGeThreeClasses_le_of_not_isMinor_K3r (X := X) hminor
  have h4 : 4 ^ (r + 3) = 2 ^ (2 * r + 6) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show 2 * (r + 3) = 2 * r + 6 by omega]
  have hpow : 2 ^ (4 * r + 3) ≤ 2 ^ (5 * r + 12) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : 2 ^ (5 * r + 12) = 4 ^ (r + 3) * 2 ^ (3 * r + 6) := by
    rw [h4, ← pow_add, show 2 * r + 6 + (3 * r + 6) = 5 * r + 12 by omega]
  have hfactor : 1 ≤ r * (r + 3) ^ (2 * r + 4) :=
    Nat.mul_pos hr (Nat.pow_pos (by omega))
  have hcoef : 4 * r + 2 + 2 ^ (4 * r + 2) ≤
      4 ^ (r + 3) * r * (r + 3) ^ (2 * r + 4) * 2 ^ (3 * r + 6) := by
    calc 4 * r + 2 + 2 ^ (4 * r + 2)
        ≤ 2 ^ (4 * r + 3) := linear_trace_const_le_pow r
      _ ≤ 2 ^ (5 * r + 12) := hpow
      _ = 2 ^ (5 * r + 12) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (5 * r + 12) * (r * (r + 3) ^ (2 * r + 4)) := Nat.mul_le_mul_left _ hfactor
      _ = 4 ^ (r + 3) * r * (r + 3) ^ (2 * r + 4) * 2 ^ (3 * r + 6) := by rw [hmul]; ring
  exact h1.trans (Nat.mul_le_mul_right X.card hcoef)

/-- **Corollary `general-complexity`**: proved strictly under standard Lean axioms for every
$K_{3,r}$-minor-free graph ($r \ge 1$) and $k$-element sets $I_s, I_t$,
$N_2(G) + N_3(G) \le 2^{5r+13} (r + 3)^{2r+5} k$. -/
theorem general_complexity
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {r k : ℕ} (hr : 1 ≤ r)
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k) :
    numTwoClasses G (keyVertices I_s I_t) + numGeThreeClasses G (keyVertices I_s I_t) ≤
      2 ^ (5 * r + 13) * (r + 3) ^ (2 * r + 5) * k := by
  have h1 := numTwoClasses_add_numGeThreeClasses_le_general_card
    (X := keyVertices I_s I_t) hr hminor
  have hX : (keyVertices I_s I_t).card ≤ 2 * k := card_keyVertices_le_two_mul hIs_card hIt_card
  have h4 : 4 ^ (r + 3) = 2 ^ (2 * r + 6) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show 2 * (r + 3) = 2 * r + 6 by omega]
  have hpow2 : 2 ^ (2 * r + 6) * 2 ^ (3 * r + 6) * 2 = 2 ^ (5 * r + 13) := by
    rw [← pow_add, ← pow_succ, show 2 * r + 6 + (3 * r + 6) + 1 = 5 * r + 13 by omega]
  have hr_le : r * (r + 3) ^ (2 * r + 4) ≤ (r + 3) ^ (2 * r + 5) :=
    (Nat.mul_le_mul_right _ (by omega)).trans_eq (pow_succ' (r + 3) (2 * r + 4)).symm
  calc numTwoClasses G (keyVertices I_s I_t) + numGeThreeClasses G (keyVertices I_s I_t)
      ≤ 4 ^ (r + 3) * r * (r + 3) ^ (2 * r + 4) * 2 ^ (3 * r + 6) *
          (keyVertices I_s I_t).card := h1
    _ ≤ 4 ^ (r + 3) * r * (r + 3) ^ (2 * r + 4) * 2 ^ (3 * r + 6) * (2 * k) :=
        Nat.mul_le_mul_left _ hX
    _ = (2 ^ (2 * r + 6) * 2 ^ (3 * r + 6) * 2) * (r * (r + 3) ^ (2 * r + 4)) * k := by
        rw [h4]; ac_rfl
    _ = 2 ^ (5 * r + 13) * (r * (r + 3) ^ (2 * r + 4)) * k := by rw [hpow2]
    _ ≤ 2 ^ (5 * r + 13) * (r + 3) ^ (2 * r + 5) * k :=
        Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ hr_le)

end GeneralComplexity

/-! ### 5. Combined Bounds on $|\mathcal{C}_1| + |\mathcal{C}_3|$ -/

section CombinedC1C3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sharper unconditional combined bound on $|\mathcal{C}_1| + |\mathcal{C}_3|$ for a no-instance
in a $K_{3,r}$-minor-free graph under standard Lean axioms. -/
theorem card_classC1_add_classC3_le_of_not_isMinor_K3r_linear
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {r k : ℕ}
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hnot : ¬ TokenJumpReachable G I_s I_t) :
    (classC1 G (keyVertices I_s I_t)).card + (classC3 G (keyVertices I_s I_t)).card ≤
      (4 * r + 2 + 2 * (r - 1) * (4 * r + 2 + 2 ^ (4 * r + 2))) * k := by
  set X := keyVertices I_s I_t
  have hC1 : (classC1 G X).card < (4 * r + 2) * k :=
    card_classC1_lt_mul_of_not_tokenJumpReachable
      (colorable_of_not_isMinor_completeBipartiteGraph_fin3 hminor) hIs hIt hIs_card hIt_card hnot
  have hC3_bound : (classC3 G X).card ≤
      2 * (r - 1) * (4 * r + 2 + 2 ^ (4 * r + 2)) * k := by
    calc (classC3 G X).card
        ≤ (r - 1) * numGeThreeClasses G X := card_classC3_le hminor
      _ ≤ (r - 1) * (numTwoClasses G X + numGeThreeClasses G X) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      _ ≤ (r - 1) * ((4 * r + 2 + 2 ^ (4 * r + 2)) * X.card) :=
          Nat.mul_le_mul_left _ (numTwoClasses_add_numGeThreeClasses_le_of_not_isMinor_K3r hminor)
      _ ≤ (r - 1) * ((4 * r + 2 + 2 ^ (4 * r + 2)) * (2 * k)) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (card_keyVertices_le_two_mul hIs_card hIt_card))
      _ = 2 * (r - 1) * (4 * r + 2 + 2 ^ (4 * r + 2)) * k := by ac_rfl
  rw [Nat.add_mul]
  exact Nat.add_le_add hC1.le hC3_bound

/-- **Combined Lemma (general $K_{3,r}$-minor-free case, L451--462)**: proved strictly under
standard Lean axioms for every $K_{3,r}$-minor-free graph ($r \ge 1$) and non-reachable $k$-element
independent sets `I_s, I_t`,
$|\mathcal{C}_1| + |\mathcal{C}_3| \le k(\max(r, 6300) + 3 + (r - 1) 2^{5r+13}
(r + 3)^{2r+5})$. -/
theorem card_classC1_add_classC3_le_of_not_isMinor_K3r
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {r k : ℕ} (hr : 1 ≤ r)
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hnot : ¬ TokenJumpReachable G I_s I_t) :
    (classC1 G (keyVertices I_s I_t)).card + (classC3 G (keyVertices I_s I_t)).card ≤
      k * (max r 6300 + 3 + (r - 1) * (2 ^ (5 * r + 13) * (r + 3) ^ (2 * r + 5))) := by
  have hbase := card_classC1_add_classC3_le_of_not_isMinor_K3r_linear hminor hIs hIt hIs_card
    hIt_card hnot
  have hcoef :
      4 * r + 2 + 2 * (r - 1) * (4 * r + 2 + 2 ^ (4 * r + 2)) ≤
        max r 6300 + 3 + (r - 1) * (2 ^ (5 * r + 13) * (r + 3) ^ (2 * r + 5)) := by
    by_cases hr1 : r = 1
    · subst hr1; simp
    · have hr2 : 2 ≤ r := by omega
      have hlin := four_mul_add_two_le_pow r
      have htr := linear_trace_const_le_pow r
      have hpow1 : 2 * 2 ^ (4 * r + 3) = 2 ^ (4 * r + 4) := by
        rw [show 4 * r + 4 = (4 * r + 3) + 1 by omega, pow_succ]; ring
      have hpow2 : 2 ^ (4 * r + 2) + 2 ^ (4 * r + 4) ≤ 2 ^ (4 * r + 5) := by
        have h1 : 2 ^ (4 * r + 2) ≤ 2 ^ (4 * r + 4) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (4 * r + 5) = 2 * 2 ^ (4 * r + 4) := by
          rw [show 4 * r + 5 = (4 * r + 4) + 1 by omega, pow_succ]; ring
        omega
      have hpow3 : 2 ^ (4 * r + 5) ≤ 2 ^ (5 * r + 13) * (r + 3) ^ (2 * r + 5) := by
        calc 2 ^ (4 * r + 5)
            ≤ 2 ^ (5 * r + 13) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ (5 * r + 13) * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ (5 * r + 13) * (r + 3) ^ (2 * r + 5) :=
              Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
      have hterm1 : 4 * r + 2 ≤ (r - 1) * 2 ^ (4 * r + 2) := by
        calc 4 * r + 2 ≤ 2 ^ (4 * r + 2) := hlin
          _ = 1 * 2 ^ (4 * r + 2) := (Nat.one_mul _).symm
          _ ≤ (r - 1) * 2 ^ (4 * r + 2) := Nat.mul_le_mul_right _ (by omega)
      have hterm2 : 2 * (r - 1) * (4 * r + 2 + 2 ^ (4 * r + 2)) ≤
          (r - 1) * 2 ^ (4 * r + 4) := by
        calc 2 * (r - 1) * (4 * r + 2 + 2 ^ (4 * r + 2))
            = (r - 1) * (2 * (4 * r + 2 + 2 ^ (4 * r + 2))) := by ring
          _ ≤ (r - 1) * (2 * 2 ^ (4 * r + 3)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 htr)
          _ = (r - 1) * 2 ^ (4 * r + 4) := by rw [hpow1]
      have hcomb :
          4 * r + 2 + 2 * (r - 1) * (4 * r + 2 + 2 ^ (4 * r + 2)) ≤
            (r - 1) * (2 ^ (5 * r + 13) * (r + 3) ^ (2 * r + 5)) := by
        calc 4 * r + 2 + 2 * (r - 1) * (4 * r + 2 + 2 ^ (4 * r + 2))
            ≤ (r - 1) * 2 ^ (4 * r + 2) + (r - 1) * 2 ^ (4 * r + 4) :=
              Nat.add_le_add hterm1 hterm2
          _ = (r - 1) * (2 ^ (4 * r + 2) + 2 ^ (4 * r + 4)) := (Nat.mul_add _ _ _).symm
          _ ≤ (r - 1) * 2 ^ (4 * r + 5) := Nat.mul_le_mul_left _ hpow2
          _ ≤ (r - 1) * (2 ^ (5 * r + 13) * (r + 3) ^ (2 * r + 5)) :=
              Nat.mul_le_mul_left _ hpow3
      omega
  rw [Nat.mul_comm]
  exact hbase.trans (Nat.mul_le_mul_right k hcoef)

/-- **Combined Lemma (sharp planar case)**: if `G` is topologically planar and $4$-colorable, and
`I_s, I_t` are non-reachable $k$-element independent sets, then
$|\mathcal{C}_1| + |\mathcal{C}_3| \le 12 k$. -/
theorem card_classC1_add_classC3_le_twelve_mul_of_planar
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {k : ℕ}
    (hplanar : G.IsTopologicallyPlanar) (h4col : G.Colorable 4)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hnot : ¬ TokenJumpReachable G I_s I_t) :
    (classC1 G (keyVertices I_s I_t)).card + (classC3 G (keyVertices I_s I_t)).card ≤ 12 * k := by
  set X := keyVertices I_s I_t
  have hC1 : (classC1 G X).card < 4 * k :=
    card_classC1_lt_mul_of_not_tokenJumpReachable
      h4col hIs hIt hIs_card hIt_card hnot
  have hC3 : (classC3 G X).card ≤ 2 * numGeThreeClasses G X :=
    card_classC3_le_two_mul_of_planar hplanar
  have hN3 : numGeThreeClasses G X ≤ 4 * k := (planar_complexity hplanar hIs_card hIt_card).2.2.2
  omega

/-- Combined planar bound under standard Lean axioms via Thomassen's $5$-colorability theorem:
if `G` is topologically planar and `I_s, I_t` are non-reachable $k$-element independent sets,
then $|\mathcal{C}_1| + |\mathcal{C}_3| \le 13 k$. -/
theorem card_classC1_add_classC3_le_thirteen_mul_of_planar
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {k : ℕ}
    (hplanar : G.IsTopologicallyPlanar)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hnot : ¬ TokenJumpReachable G I_s I_t) :
    (classC1 G (keyVertices I_s I_t)).card + (classC3 G (keyVertices I_s I_t)).card ≤ 13 * k := by
  set X := keyVertices I_s I_t
  have hC1 : (classC1 G X).card < 5 * k :=
    card_classC1_lt_mul_of_not_tokenJumpReachable
      hplanar.colorable_five hIs hIt hIs_card hIt_card hnot
  have hC3 : (classC3 G X).card ≤ 2 * numGeThreeClasses G X :=
    card_classC3_le_two_mul_of_planar hplanar
  have hN3 : numGeThreeClasses G X ≤ 4 * k := (planar_complexity hplanar hIs_card hIt_card).2.2.2
  omega

end CombinedC1C3

end Papers.arxiv_2506_03319
