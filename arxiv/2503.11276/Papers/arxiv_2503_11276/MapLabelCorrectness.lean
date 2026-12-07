module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Permutation
   Equivariant Neural Networks for Symmetric Tensors", arXiv:2503.11276 (v2),
   https://arxiv.org/abs/2503.11276v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11276.DiagramBasis
public import Papers.arxiv_2503_11276.MapLabels
public import Papers.arxiv_2503_11276.Unrolling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sym.Card

/-!
# Correctness and Large-`n` Uniformity of the Map Label Procedure (Section 7 & Appendix D)

This module proves the main correctness theorem and large-`n` uniformity theorem for the
transformation map label procedure in Section 7 and Appendix D of `arXiv:2503.11276` (`v1`)
under standard Lean axioms.

## Main results

- `Papers.arxiv_2503_11276.mapLabelProcedure_elem_correct`: for every ambient dimension `n`,
  orders `k, l`, arbitrary `(k, l)`-bipartition `π` (with no restriction on `π.parts.card`),
  input tensor `T`, and output multi-index `I`, evaluating `mapLabelProcedure n π` equals the
  `I`-th coordinate of the unrolled diagram element `D_π(T)` (`diagramElemHom n k l π`),
  faithfully capturing Figure `\ref{maplabelprocedure}`.
- `Papers.arxiv_2503_11276.mapLabelProcedure_correct`: specialization of
  `mapLabelProcedure_elem_correct` to basis elements `diagramBasisHom n k l π` (`π.parts.card ≤ n`).
- `Papers.arxiv_2503_11276.subprocedureII_uniform_for_large_n`,
  `Papers.arxiv_2503_11276.mapLabelProcedure_uniform_for_large_n`: whenever `k + l ≤ n`, the
  generated set of transformation map labels is independent of `n` and equals
  `mapLabelProcedure (k + l) π`.
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276 TensorProduct

private theorem finset_univ_val_map_eq_ofFn_ml {t : ℕ} {α : Type*} (f : Fin t → α) :
    (Finset.univ : Finset (Fin t)).val.map f = ↑(List.ofFn f) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, List.ofFn_succ, ← Multiset.cons_coe]
    congr 1
    rw [Finset.map_val, Multiset.map_map]
    exact ih (f ∘ Fin.succ)

private theorem count_Sym_ofFn_eq_card_filter {t : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin t → α) (a : α) :
    Multiset.count a (Sym.ofFn f).1 = (Finset.univ.filter fun i => f i = a).card := by
  rw [Sym.val_eq_coe, Sym.coe_ofFn, ← finset_univ_val_map_eq_ofFn_ml, Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

/-! ### Canonical Fully Labelled Diagram Associated to an Index Pair `(I, J)` -/

/-- Canonical fully labelled diagram constructed from an output multi-index `I`, an injective
color assignment `c` of `outputShape I`, and an input multi-index `J`. -/
def diagramFromPair {n k l : ℕ} (I : Fin l → Fin n)
    (c : Fin (outputShape I).numColors ↪ Fin n)
    (hc : Finset.univ.image c = Finset.univ.image I)
    (J : Fin k → Fin n) : FullyLabelledDiagram k l :=
  let score (a : Fin n) : ℕ := (Finset.univ.filter fun j => J j = a).card
  let S_free : Finset (Fin n) := Finset.univ.image J \ Finset.univ.image I
  let cs_free : List (Fin n) := S_free.sort (scoreGe score)
  { groupedOutput := outputShape I
    fixIn := fun q => score (c q)
    numFree := cs_free.length
    freeIn := fun p => score cs_free[p.1]
    freeIn_antitone := by exact antitone_score_sort S_free score
    freeIn_pos := fun p => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp
        ((Finset.mem_sort (scoreGe score)).mp (List.getElem_mem p.2))).1
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    sum_in := by
      have hdisj : Disjoint (Finset.univ.image c) S_free := hc ▸ disjoint_sdiff_self_right
      have hunion : Finset.univ.image J ⊆ Finset.univ.image c ∪ S_free := fun a ha => by
        rw [hc]
        by_cases h : a ∈ Finset.univ.image I
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
      have h1 : (∑ q : Fin (outputShape I).numColors, score (c q)) =
          ∑ a ∈ Finset.univ.image c, score a :=
        (Finset.sum_image (f := score) fun _ _ _ _ hxy => c.injective hxy).symm
      rw [h1, sum_sort_scoreGe S_free score score, ← Finset.sum_union hdisj]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)))
        (t := Finset.univ.image c ∪ S_free)
        (fun j _ => hunion (Finset.mem_image_of_mem J (Finset.mem_univ j))) (fun _ => (1 : ℕ))
      simpa [score, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
        Fintype.card_fin] using hfib }

private theorem toBipartition_diagramFromPair {n k l : ℕ} (I : Fin l → Fin n)
    (c : Fin (outputShape I).numColors ↪ Fin n)
    (hc : Finset.univ.image c = Finset.univ.image I)
    (hc_cnt : ∀ q, (Finset.univ.filter fun i => I i = c q).card = (outputShape I).counts q)
    (J : Fin k → Fin n) :
    (diagramFromPair I c hc J).toBipartition = orbitBipartition (Sym.ofFn I, Sym.ofFn J) := by
  let score (a : Fin n) : ℕ := (Finset.univ.filter fun j => J j = a).card
  let S_free : Finset (Fin n) := Finset.univ.image J \ Finset.univ.image I
  let cs_free : List (Fin n) := S_free.sort (scoreGe score)
  have hact : activeColors (Sym.ofFn I) (Sym.ofFn J) = Finset.univ.image c ∪ S_free := by
    ext a
    rw [activeColors_def]
    simp only [Finset.mem_union, Multiset.mem_toFinset, Sym.val_eq_coe, Sym.coe_ofFn,
      S_free, Finset.mem_sdiff, hc]
    have hmem_iff : ∀ {m : ℕ} (f : Fin m → Fin n),
        a ∈ (List.ofFn f : Multiset (Fin n)) ↔ a ∈ Finset.univ.image f := fun f => by
      simp only [Multiset.mem_coe, List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
    rw [hmem_iff J, hmem_iff I]
    tauto
  have hdisj : Disjoint (Finset.univ.image c) S_free := hc ▸ disjoint_sdiff_self_right
  ext1
  rw [FullyLabelledDiagram.toBipartition_parts, orbitBipartition_parts]
  change (Finset.univ : Finset (Fin (outputShape I).numColors)).val.map
      (fun q => ((diagramFromPair I c hc J).fixIn q, (outputShape I).counts q)) +
      (Finset.univ : Finset (Fin (diagramFromPair I c hc J).numFree)).val.map
      (fun p => ((diagramFromPair I c hc J).freeIn p, 0)) =
    (activeColors (Sym.ofFn I) (Sym.ofFn J)).val.map (fullProfile (Sym.ofFn I) (Sym.ofFn J))
  rw [hact, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add]
  congr 1
  · rw [Finset.image_val_of_injOn c.injective.injOn, Multiset.map_map]
    refine Multiset.map_congr rfl fun q _ => ?_
    change (score (c q), (outputShape I).counts q) = fullProfile (Sym.ofFn I) (Sym.ofFn J) (c q)
    rw [fullProfile_apply, count_Sym_ofFn_eq_card_filter, count_Sym_ofFn_eq_card_filter, hc_cnt q]
  · rw [finset_univ_val_map_eq_ofFn_ml]
    have hofFn : ((List.ofFn (fun p : Fin (diagramFromPair I c hc J).numFree =>
        ((diagramFromPair I c hc J).freeIn p, 0)) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
        (cs_free.map fun a => (score a, 0) : List (ℕ × ℕ)) := by
      congr 1
      refine List.ext_getElem
        (by simp only [List.length_ofFn, List.length_map, diagramFromPair, cs_free, S_free,
          Finset.length_sort])
        fun p _ _ => ?_
      simp only [List.getElem_ofFn, List.getElem_map, diagramFromPair, cs_free, S_free, score]
    rw [hofFn, ← Multiset.map_coe]
    change Multiset.map (fun a => (score a, 0)) (cs_free : Multiset (Fin n)) = _
    rw [Finset.sort_eq S_free (scoreGe score)]
    refine Multiset.map_congr rfl fun a ha => ?_
    have ha_not : a ∉ Finset.univ.image I := (Finset.mem_sdiff.mp (Finset.mem_val.mp ha)).2
    have hI0 : (Finset.univ.filter fun i => I i = a).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi =>
        ha_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))
    change (score a, 0) = fullProfile (Sym.ofFn I) (Sym.ofFn J) a
    rw [fullProfile_apply, count_Sym_ofFn_eq_card_filter, count_Sym_ofFn_eq_card_filter, hI0]

private theorem evalGrouped_toGroupedMapLabel_eq {n k l : ℕ} (I : Fin l → Fin n)
    (c : Fin (outputShape I).numColors ↪ Fin n)
    (hc : Finset.univ.image c = Finset.univ.image I)
    (F : FullyLabelledDiagram k l) (hFg : F.groupedOutput = outputShape I)
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) :
    let G := toGroupedMapLabel F
    let cF : Fin G.groupedOutput.numColors ↪ Fin n :=
      ⟨fun q => c (Fin.cast (congrArg GroupedOutput.numColors hFg) q),
       fun _ _ h => Fin.cast_injective _ (c.injective h)⟩
    evalGroupedMapLabel G T cF =
      ∑ J ∈ Finset.univ.filter (fun J : Fin k → Fin n => diagramFromPair I c hc J = F),
        (TauCeti.tensorPowerBasis ℝ n k).repr T J := by
  classical
  intro G cF
  rw [evalGroupedMapLabel_def]
  congr 1
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let score (a : Fin n) : ℕ := (Finset.univ.filter fun j => J j = a).card
  let S_free : Finset (Fin n) := Finset.univ.image J \ Finset.univ.image I
  let cs_free : List (Fin n) := S_free.sort (scoreGe score)
  have hcF_img : Finset.univ.image cF = Finset.univ.image I := by
    rw [← hc]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, cF]
    exact ⟨fun ⟨q, hq⟩ => ⟨_, hq⟩, fun ⟨q, hq⟩ =>
      ⟨Fin.cast (congrArg GroupedOutput.numColors hFg).symm q, by congr 1⟩⟩
  constructor
  · rintro ⟨φ, hφ_c, hsym⟩
    have hcntJ : ∀ a : Fin n, score a = Multiset.count a (G.rhs.map φ).1 := fun a => by
      change (Finset.univ.filter fun j => J j = a).card = _
      rw [← count_Sym_ofFn_eq_card_filter, hsym]
    have hfix : ∀ q : Fin G.groupedOutput.numColors, score (cF q) = F.fixIn q := fun q => by
      rw [hcntJ (cF q), ← hφ_c q, Sym.val_eq_coe, Sym.coe_map,
        Multiset.count_map_eq_count' _ _ φ.injective]
      exact G.rhs_fix_count q
    let f_free : Fin G.numFree ↪ Fin n :=
      ⟨fun p => φ (Fin.natAdd G.groupedOutput.numColors p),
       fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (φ.injective h))⟩
    have hS_free : S_free = Finset.univ.image f_free := by
      ext a
      simp only [S_free, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, haI⟩
        have hmem_m : J j ∈ (G.rhs.map φ).1 := by
          rw [← hsym, Sym.val_eq_coe, Sym.coe_ofFn]
          exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
        rw [Sym.val_eq_coe, Sym.coe_map] at hmem_m
        rcases Multiset.mem_map.mp hmem_m with ⟨x, _, hxa⟩
        have hcase : ∀ y : Fin (G.groupedOutput.numColors + G.numFree),
            φ y = J j → ∃ p, f_free p = J j :=
          Fin.addCases
            (fun q hq => by
              exfalso
              have hq_img : φ (Fin.castAdd G.numFree q) ∈ Finset.univ.image I := by
                rw [← hcF_img]
                exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, (hφ_c q).symm⟩
              rw [hq] at hq_img
              exact haI (by simpa using hq_img))
            (fun p hp => ⟨p, hp⟩)
        exact hcase x hxa
      · rintro ⟨p, rfl⟩
        refine ⟨?_, fun haI => ?_⟩
        · have hpos : 0 < score (f_free p) := by
            rw [hcntJ, Sym.val_eq_coe, Sym.coe_map]
            change 0 < Multiset.count (φ (Fin.natAdd G.groupedOutput.numColors p))
              (Multiset.map φ ↑G.rhs)
            rw [Multiset.count_map_eq_count' _ _ φ.injective, ← Sym.val_eq_coe, G.rhs_free_count p]
            exact G.freeIn_pos p
          obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        · have haI' : f_free p ∈ Finset.univ.image I :=
            Finset.mem_image.mpr
              ⟨Classical.choose haI, Finset.mem_univ _, Classical.choose_spec haI⟩
          rw [← hcF_img, Finset.mem_image] at haI'
          rcases haI' with ⟨q, _, hq⟩
          have := congrArg Fin.val (φ.injective ((hφ_c q).trans hq))
          change (Fin.castAdd G.numFree q).1 = (Fin.natAdd G.groupedOutput.numColors p).1 at this
          simp at this
          omega
    obtain ⟨hlen_free, hcnt_free⟩ := sort_scoreGe_counts_eq S_free score f_free hS_free
      F.freeIn F.freeIn_antitone fun p => by
        rw [hcntJ, Sym.val_eq_coe, Sym.coe_map]
        change Multiset.count (φ (Fin.natAdd G.groupedOutput.numColors p))
          (Multiset.map φ ↑G.rhs) = F.freeIn p
        rw [Multiset.count_map_eq_count' _ _ φ.injective, ← Sym.val_eq_coe]
        exact G.rhs_free_count p
    refine FullyLabelledDiagram.ext_of_eq hFg.symm (fun q => ?_) hlen_free (fun p => ?_)
    · let q₀ : Fin (outputShape I).numColors := q
      change score (c q₀) = F.fixIn (Fin.cast (congrArg GroupedOutput.numColors hFg.symm) q₀)
      have hfix_q := hfix (Fin.cast (congrArg GroupedOutput.numColors hFg.symm) q₀)
      change score (c (Fin.cast (congrArg GroupedOutput.numColors hFg)
        (Fin.cast (congrArg GroupedOutput.numColors hFg.symm) q₀))) = _ at hfix_q
      rw [Fin.cast_cast] at hfix_q
      exact hfix_q
    · exact hcnt_free p
  · intro hDF
    have hfree_len : cs_free.length = F.numFree := by
      have := congrArg FullyLabelledDiagram.numFree hDF
      simpa [diagramFromPair, cs_free, S_free, score] using this
    let φ_fun : Fin (G.groupedOutput.numColors + G.numFree) → Fin n :=
      Fin.addCases cF fun p => cs_free[(Fin.cast hfree_len.symm p).1]
    have hnodup_free : cs_free.Nodup := Finset.sort_nodup S_free (scoreGe score)
    have hφ_inj : Function.Injective φ_fun := by
      intro x₁ x₂ hx
      revert x₁ x₂
      refine Fin.addCases (fun q₁ => Fin.addCases (fun q₂ h => ?_) (fun p₂ h => ?_))
          (fun p₁ => Fin.addCases (fun q₂ h => ?_) (fun p₂ h => ?_))
      · simp only [φ_fun, Fin.addCases_left] at h
        exact congrArg (Fin.castAdd G.numFree) (cF.injective h)
      · exfalso
        simp only [φ_fun, Fin.addCases_left, Fin.addCases_right] at h
        have hmem := (Finset.mem_sort (scoreGe score)).mp (List.getElem_mem
          (Fin.cast hfree_len.symm p₂).2)
        exact (Finset.mem_sdiff.mp hmem).2
          (h ▸ hcF_img ▸ Finset.mem_image_of_mem cF (Finset.mem_univ q₁))
      · exfalso
        simp only [φ_fun, Fin.addCases_right, Fin.addCases_left] at h
        have hmem := (Finset.mem_sort (scoreGe score)).mp (List.getElem_mem
          (Fin.cast hfree_len.symm p₁).2)
        exact (Finset.mem_sdiff.mp hmem).2
          (h.symm ▸ hcF_img ▸ Finset.mem_image_of_mem cF (Finset.mem_univ q₂))
      · simp only [φ_fun, Fin.addCases_right] at h
        exact congrArg (Fin.natAdd G.groupedOutput.numColors)
          (Fin.cast_injective hfree_len.symm
            (Fin.ext ((List.Nodup.getElem_inj_iff hnodup_free).mp h)))
    let φ : Fin (G.groupedOutput.numColors + G.numFree) ↪ Fin n := ⟨φ_fun, hφ_inj⟩
    refine ⟨φ, fun q => by simp [φ, φ_fun], ?_⟩
    ext a
    rw [← Sym.val_eq_coe (Sym.ofFn J), count_Sym_ofFn_eq_card_filter, Sym.coe_map]
    by_cases haI : a ∈ Finset.univ.image I
    · rw [← hcF_img, Finset.mem_image] at haI
      rcases haI with ⟨q, _, rfl⟩
      have hφq : φ (Fin.castAdd G.numFree q) = cF q := by simp [φ, φ_fun]
      have hfixG := G.rhs_fix_count q
      rw [← hφq, Multiset.count_map_eq_count' _ _ φ.injective, ← Sym.val_eq_coe, hfixG, hφq]
      have hfix_eq :
          (diagramFromPair I c hc J).fixIn
            (Fin.cast (congrArg (fun D : FullyLabelledDiagram k l => D.groupedOutput.numColors)
              hDF.symm) q) = F.fixIn q := by
        revert hDF
        rintro rfl
        rfl
      exact hfix_eq
    · by_cases haJ : a ∈ Finset.univ.image J
      · have haL : a ∈ cs_free :=
          (Finset.mem_sort (scoreGe score)).mpr (Finset.mem_sdiff.mpr ⟨haJ, haI⟩)
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp haL
        let p : Fin G.numFree := Fin.cast hfree_len ⟨idx, hidx⟩
        have hφp : φ (Fin.natAdd G.groupedOutput.numColors p) = a := by
          simp only [φ, φ_fun, p, Function.Embedding.coeFn_mk, Fin.addCases_right]
          exact hget
        have hfreeG := G.rhs_free_count p
        rw [← hφp, Multiset.count_map_eq_count' _ _ φ.injective, ← Sym.val_eq_coe, hfreeG,
          hφp, ← hget]
        exact FullyLabelledDiagram.freeIn_eq_of_eq hDF hfree_len ⟨idx, hidx⟩
      · have h0L : (Finset.univ.filter fun j => J j = a).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ hj =>
            haJ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
        have h0R : Multiset.count a (Multiset.map φ ↑G.rhs) = 0 := by
          refine Multiset.count_eq_zero_of_notMem fun hm => ?_
          rcases Multiset.mem_map.mp hm with ⟨x, _, hxa⟩
          have hcase : ∀ y : Fin (G.groupedOutput.numColors + G.numFree), φ y = a → False :=
            Fin.addCases
              (fun q hxq => haI (hcF_img ▸ Finset.mem_image.mpr
                ⟨q, Finset.mem_univ q, by simpa [φ, φ_fun] using hxq⟩))
              (fun p hxp => by
                have hmem := (Finset.mem_sdiff.mp ((Finset.mem_sort (scoreGe score)).mp
                  (List.getElem_mem (Fin.cast hfree_len.symm p).2))).1
                simp only [φ, φ_fun, Function.Embedding.coeFn_mk, Fin.addCases_right] at hxp
                exact haJ (hxp ▸ hmem))
          exact hcase x hxa
        exact h0L.trans h0R.symm

private theorem exists_unique_orbitRep_lhs {n l : ℕ} (I : Fin l → Fin n) :
    ∃ u₀ ∈ orbitReps (G := outSymmetries (outputShape I))
        (X := MatchingOutputWords (outputShape I)),
      ∃ c₀ : Fin (outputShape I).numColors ↪ Fin n, c₀ ∘ u₀.1 = I ∧
        ∀ u ∈ orbitReps (G := outSymmetries (outputShape I))
            (X := MatchingOutputWords (outputShape I)),
          ∀ c : Fin (outputShape I).numColors ↪ Fin n, c ∘ u.1 = I → u = u₀ ∧ c = c₀ := by
  classical
  let g₀ := outputShape I
  obtain ⟨u_base, c_base, hu_base, hc_base⟩ := exists_outPattern_of_outputShape I
  obtain ⟨u₀, hu₀_orb, σ, hσ⟩ :=
    exists_orbitRep_of_free (G := outSymmetries g₀) (X := MatchingOutputWords g₀)
      ⟨u_base, hu_base⟩
  let c₀ : Fin g₀.numColors ↪ Fin n := σ.1.toEmbedding.trans c_base
  have hc₀ : c₀ ∘ u₀.1 = I := by
    have hsm : σ.1 ∘ u₀.1 = u_base := congrArg Subtype.val hσ
    calc c₀ ∘ u₀.1 = c_base ∘ (σ.1 ∘ u₀.1) := rfl
      _ = c_base ∘ u_base := by rw [hsm]
      _ = I := hc_base
  refine ⟨u₀, hu₀_orb, c₀, hc₀, fun u hu_orb c hcu => ?_⟩
  have hhit : ∀ q : Fin g₀.numColors, ∃ q' : Fin g₀.numColors, c₀ q' = c q := fun q => by
    have hmem : c q ∈ Finset.univ.image c₀ := by
      rw [image_eq_of_outPattern u₀.2 hc₀, ← image_eq_of_outPattern u.2 hcu]
      exact Finset.mem_image_of_mem c (Finset.mem_univ q)
    rcases Finset.mem_image.mp hmem with ⟨q', _, hq'⟩
    exact ⟨q', hq'⟩
  let τ_fun : Fin g₀.numColors → Fin g₀.numColors := fun q => Classical.choose (hhit q)
  have hτ_spec : ∀ q, c₀ (τ_fun q) = c q := fun q => Classical.choose_spec (hhit q)
  let τ : Equiv.Perm (Fin g₀.numColors) := Equiv.ofBijective τ_fun
    (Finite.injective_iff_bijective.mp fun q₁ q₂ h =>
      c.injective (by rw [← hτ_spec q₁, ← hτ_spec q₂, h]))
  have hcomp_u : τ ∘ u.1 = u₀.1 := funext fun i => c₀.injective (by
    calc c₀ (τ (u.1 i)) = c (u.1 i) := hτ_spec (u.1 i)
      _ = I i := congrFun hcu i
      _ = c₀ (u₀.1 i) := (congrFun hc₀ i).symm)
  have hτ_mem : τ ∈ outSymmetries g₀ := funext fun q => by
    have h1 : (Finset.univ.filter fun i => τ (u.1 i) = τ q).card = g₀.counts q := by
      rw [← u.2 q]
      exact congrArg Finset.card (Finset.ext fun i => by simp [τ.injective.eq_iff])
    have h2 : (Finset.univ.filter fun i => τ (u.1 i) = τ q).card = g₀.counts (τ q) := by
      rw [← u₀.2 (τ q)]
      exact congrArg Finset.card (Finset.ext fun i => by simp [← hcomp_u])
    exact h2.symm.trans h1
  have hu_eq : u = u₀ :=
    orbitReps_unique_of_orbit hu_orb hu₀_orb ⟨⟨τ, hτ_mem⟩, Subtype.ext hcomp_u⟩
  subst hu_eq
  refine ⟨rfl, Function.Embedding.ext fun q => ?_⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp ((u.2 q).symm ▸ g₀.counts_pos q)
  rw [← (Finset.mem_filter.mp hi).2]
  exact (congrFun hcu i).trans (congrFun hc₀ i).symm

private theorem counts_of_mem_subprocedureIV_cast {k l r₀ : ℕ} {F : FullyLabelledDiagram k l}
    (h : (toGroupedMapLabel F).groupedOutput.numColors = r₀) {t : LeftGroupedTerm k r₀}
    (ht : t ∈ (subprocedureIV (toGroupedMapLabel F)).image (LeftGroupedTerm.cast h)) :
    ∃ hf : t.numFree = F.numFree,
      (∀ q : Fin r₀, Multiset.count (Fin.castAdd t.numFree q) (Sym.ofFn t.word).1 =
        F.fixIn (Fin.cast h.symm q)) ∧
      (∀ p : Fin t.numFree, Multiset.count (Fin.natAdd r₀ p) (Sym.ofFn t.word).1 =
        F.freeIn (Fin.cast hf p)) := by
  simp only [subprocedureIV_def, Finset.mem_image, LeftGroupedTerm.cast_def] at ht
  rcases ht with ⟨t₀, ⟨w, _, rfl⟩, rfl⟩
  let G := toGroupedMapLabel F
  let e : Fin (G.groupedOutput.numColors + G.numFree) ≃ Fin (r₀ + G.numFree) :=
    (Fin.castOrderIso (congrArg (· + G.numFree) h)).toEquiv
  suffices hmain :
      ∀ (w_val : Fin k → Fin (G.groupedOutput.numColors + G.numFree)),
        Sym.ofFn w_val = G.rhs →
        let t' : LeftGroupedTerm k r₀ :=
          { numFree := G.numFree, word := fun i => Fin.cast (congrArg (· + G.numFree) h) (w_val i) }
        ∃ hf : t'.numFree = F.numFree,
          (∀ q : Fin r₀, Multiset.count (Fin.castAdd t'.numFree q) (Sym.ofFn t'.word).1 =
            F.fixIn (Fin.cast h.symm q)) ∧
          (∀ p : Fin t'.numFree, Multiset.count (Fin.natAdd r₀ p) (Sym.ofFn t'.word).1 =
            F.freeIn (Fin.cast hf p)) from hmain w.1 w.2
  intro w_val hw_eq
  have hsym :
      Sym.ofFn (fun i => Fin.cast (congrArg (· + G.numFree) h) (w_val i)) = Sym.map e G.rhs :=
    (Sym.map_ofFn e w_val).symm.trans (congrArg (Sym.map e) hw_eq)
  refine ⟨rfl, fun q => ?_, fun p => ?_⟩
  · have heq : Fin.castAdd G.numFree q = e (Fin.castAdd G.numFree (Fin.cast h.symm q)) :=
      Fin.ext rfl
    rw [hsym, heq, Sym.val_eq_coe, Sym.coe_map, Multiset.count_map_eq_count' _ _ e.injective]
    exact G.rhs_fix_count _
  · have heq : Fin.natAdd r₀ p = e (Fin.natAdd G.groupedOutput.numColors p) :=
      Fin.ext (by
        have hcol : G.groupedOutput.numColors = r₀ := h
        change r₀ + p.1 = G.groupedOutput.numColors + p.1
        omega)
    rw [hsym, heq, Sym.val_eq_coe, Sym.coe_map, Multiset.count_map_eq_count' _ _ e.injective]
    exact G.rhs_free_count _

/-- **Unrestricted Main Correctness Theorem** (Section 7, Figure `\ref{maplabelprocedure}` &
Appendix D): for all dimensions `n`, orders `k, l`, arbitrary `(k, l)`-bipartition `π` (with no
bound on `π.parts.card`), input tensor `T`, and output multi-index `I`, evaluating the
transformation map labels generated by `mapLabelProcedure n π` equals the `I`-th coordinate of
the unrolled diagram element `D_π(T)` (`diagramElemHom n k l π`). -/
theorem mapLabelProcedure_elem_correct (n k l : ℕ) (π : Bipartition k l)
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (I : Fin l → Fin n) :
    evalMapLabels n k l (mapLabelProcedure n π) T I =
      (TauCeti.tensorPowerBasis ℝ n l).repr
        ((unrollHom n k l (diagramElemHom n k l π)) T) I := by
  classical
  have hRHS :
      (TauCeti.tensorPowerBasis ℝ n l).repr ((unrollHom n k l (diagramElemHom n k l π)) T) I =
        ∑ J ∈ Finset.univ.filter (fun J : Fin k → Fin n =>
            π ≤ orbitBipartition (Sym.ofFn I, Sym.ofFn J)),
          (TauCeti.tensorPowerBasis ℝ n k).repr T J := by
    change (TauCeti.tensorPowerBasis ℝ n l).repr
        (unrollLinearMap n k l (diagramElemHom n k l π).toLinearMap T) I = _
    rw [unrollLinearMap_coord_eq_sum]
    simp only [toMatrix_diagramElemHom, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
  let g₀ := outputShape I
  let S_g := (Finset.univ : Finset (GroupedOutput l)).filter fun g =>
    ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ n).Nonempty
  have hdisj_g : Set.PairwiseDisjoint (↑S_g : Set (GroupedOutput l))
      (fun g => subprocedureV (subprocedureIVGrouped π n g)) := fun g₁ _ g₂ _ hne =>
    Finset.disjoint_left.mpr fun M h1 h2 => by
      simp only [subprocedureV_def, Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, hM⟩
      exact hne (congrArg (fun M : MapLabel k l => M.groupedOutput) hM.symm)
  have hLHS_split : evalMapLabels n k l (mapLabelProcedure n π) T I =
      ∑ g ∈ S_g, ∑ M ∈ subprocedureV (subprocedureIVGrouped π n g), evalMapLabel n k l M T I := by
    rw [evalMapLabels_def, mapLabelProcedure_def, Finset.sum_biUnion hdisj_g]
  have hother : ∀ g ∈ S_g, g ≠ g₀ →
      ∑ M ∈ subprocedureV (subprocedureIVGrouped π n g), evalMapLabel n k l M T I = 0 :=
    fun g _ hne => Finset.sum_eq_zero fun M hM => by
      simp only [subprocedureV_def, Finset.mem_image] at hM
      rcases hM with ⟨u, _, rfl⟩
      rw [evalMapLabel_def]
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs with hcu
      · exact absurd (groupedOutput_eq_of_injective_comp u.2 hcu).symm hne
      · rfl
  obtain ⟨u₀, hu₀_orb, c₀, hc₀, huniq⟩ := exists_unique_orbitRep_lhs I
  have hc₀_img : Finset.univ.image c₀ = Finset.univ.image I := image_eq_of_outPattern u₀.2 hc₀
  have hc₀_cnt : ∀ q, (Finset.univ.filter fun i => I i = c₀ q).card = g₀.counts q := fun q => by
    rw [← u₀.2 q]
    exact congrArg Finset.card (Finset.ext fun i => by simp [← hc₀])
  by_cases hg₀ : g₀ ∈ S_g
  · have hLHS1 : evalMapLabels n k l (mapLabelProcedure n π) T I =
        ∑ M ∈ subprocedureV (subprocedureIVGrouped π n g₀), evalMapLabel n k l M T I := by
      rw [hLHS_split]
      exact Finset.sum_eq_single g₀ (fun g hg hne => hother g hg hne)
        (fun hnot => absurd hg₀ hnot)
    have hLHS2 : ∑ M ∈ subprocedureV (subprocedureIVGrouped π n g₀), evalMapLabel n k l M T I =
        ∑ t ∈ (subprocedureIVGrouped π n g₀).terms, evalLeftGroupedTerm t T c₀ := by
      let L := subprocedureIVGrouped π n g₀
      have hV_inj : Function.Injective (fun u : MatchingOutputWords g₀ =>
          (⟨g₀, u.1, u.2, L.terms⟩ : MapLabel k l)) := by
        rintro ⟨u₁, h1⟩ ⟨u₂, h2⟩ hu
        cases hu
        rfl
      change ∑ M ∈ (orbitReps (G := outSymmetries g₀) (X := MatchingOutputWords g₀)).image
          (fun u => ⟨g₀, u.1, u.2, L.terms⟩), evalMapLabel n k l M T I =
        ∑ t ∈ L.terms, evalLeftGroupedTerm t T c₀
      rw [Finset.sum_image (fun _ _ _ _ h => hV_inj h)]
      refine (Finset.sum_eq_single u₀
        (fun u hu hune => by
          rw [evalMapLabel_def]
          refine Finset.sum_eq_zero fun c _ => ?_
          split_ifs with hcu
          · exact absurd (huniq u hu c hcu).1 hune
          · rfl)
        (fun hnot => absurd hu₀_orb hnot)).trans ?_
      rw [evalMapLabel_def]
      exact (Finset.sum_eq_single c₀
        (fun c _ hcne => by
          split_ifs with hcc
          · exact absurd (huniq u₀ hu₀_orb c hcc).2 hcne
          · rfl)
        (fun hnot => absurd (Finset.mem_univ c₀) hnot)).trans
          (by simp only [hc₀, ↓reduceIte]; rfl)
    let S_F := (subprocedureIIForGrouped π g₀).filter fun F => F.numSpiders ≤ n
    let piece (F : FullyLabelledDiagram k l) : Finset (LeftGroupedTerm k g₀.numColors) :=
      let G := toGroupedMapLabel F
      if h : G.groupedOutput.numColors = g₀.numColors then
        (subprocedureIV G).image (LeftGroupedTerm.cast h)
      else ∅
    have hdisj_F : Set.PairwiseDisjoint (↑S_F : Set (FullyLabelledDiagram k l)) piece :=
      fun F₁ hF₁ F₂ hF₂ hne => Finset.disjoint_left.mpr fun t ht₁ ht₂ => by
        have hF₁g : F₁.groupedOutput = g₀ :=
          ((mem_subprocedureIIForGrouped_iff π g₀ F₁).mp (Finset.mem_filter.mp hF₁).1).1
        have hF₂g : F₂.groupedOutput = g₀ :=
          ((mem_subprocedureIIForGrouped_iff π g₀ F₂).mp (Finset.mem_filter.mp hF₂).1).1
        have h₁ : (toGroupedMapLabel F₁).groupedOutput.numColors = g₀.numColors :=
          congrArg GroupedOutput.numColors hF₁g
        have h₂ : (toGroupedMapLabel F₂).groupedOutput.numColors = g₀.numColors :=
          congrArg GroupedOutput.numColors hF₂g
        simp only [piece, h₁, h₂, ↓reduceDIte] at ht₁ ht₂
        obtain ⟨hf1, hfx1, hfr1⟩ := counts_of_mem_subprocedureIV_cast h₁ ht₁
        obtain ⟨hf2, hfx2, hfr2⟩ := counts_of_mem_subprocedureIV_cast h₂ ht₂
        have hfix_eq : ∀ q : Fin F₁.groupedOutput.numColors,
            F₁.fixIn q =
              F₂.fixIn (Fin.cast (congrArg GroupedOutput.numColors (hF₁g.trans hF₂g.symm)) q) :=
          fun q => by
            have e1 := hfx1 (Fin.cast h₁ q)
            have e2 := hfx2 (Fin.cast h₁ q)
            have hq1 : F₁.fixIn (Fin.cast (congrArg GroupedOutput.numColors hF₁g.symm)
                (Fin.cast h₁ q)) = F₁.fixIn q := congrArg F₁.fixIn (Fin.ext rfl)
            have hq2 : F₂.fixIn (Fin.cast (congrArg GroupedOutput.numColors hF₂g.symm)
                (Fin.cast h₁ q)) =
                F₂.fixIn (Fin.cast (congrArg GroupedOutput.numColors (hF₁g.trans hF₂g.symm)) q) :=
              congrArg F₂.fixIn (Fin.ext rfl)
            rw [hq1] at e1
            rw [hq2] at e2
            exact e1.symm.trans e2
        have hfree_eq : ∀ p : Fin F₁.numFree,
            F₁.freeIn p = F₂.freeIn (Fin.cast (hf1.symm.trans hf2) p) :=
          fun p => by
            have e1 := hfr1 (Fin.cast hf1.symm p)
            have e2 := hfr2 (Fin.cast hf1.symm p)
            have hp1 : F₁.freeIn (Fin.cast hf1 (Fin.cast hf1.symm p)) = F₁.freeIn p :=
              congrArg F₁.freeIn (Fin.ext rfl)
            have hp2 : F₂.freeIn (Fin.cast hf2 (Fin.cast hf1.symm p)) =
                F₂.freeIn (Fin.cast (hf1.symm.trans hf2) p) :=
              congrArg F₂.freeIn (Fin.ext rfl)
            rw [hp1] at e1
            rw [hp2] at e2
            exact e1.symm.trans e2
        exact hne (FullyLabelledDiagram.ext_of_eq
          (hF₁g.trans hF₂g.symm) hfix_eq (hf1.symm.trans hf2) hfree_eq)
    have hLHS3 : ∑ t ∈ (subprocedureIVGrouped π n g₀).terms, evalLeftGroupedTerm t T c₀ =
        ∑ F ∈ S_F, ∑ J ∈ Finset.univ.filter (fun J : Fin k → Fin n =>
            diagramFromPair I c₀ hc₀_img J = F),
          (TauCeti.tensorPowerBasis ℝ n k).repr T J := by
      rw [subprocedureIVGrouped_terms]
      change ∑ t ∈ S_F.biUnion piece, evalLeftGroupedTerm t T c₀ = _
      rw [Finset.sum_biUnion hdisj_F]
      refine Finset.sum_congr rfl fun F hF => ?_
      have hFg : F.groupedOutput = g₀ :=
        ((mem_subprocedureIIForGrouped_iff π g₀ F).mp (Finset.mem_filter.mp hF).1).1
      have hcol : (toGroupedMapLabel F).groupedOutput.numColors = g₀.numColors :=
        congrArg GroupedOutput.numColors hFg
      dsimp only [piece]
      rw [dite_eq_left hcol,
        Finset.sum_image (fun _ _ _ _ h => LeftGroupedTerm.cast_injective hcol h)]
      simp_rw [evalLeftGroupedTerm_cast]
      rw [evalLeftGrouped_eq_evalGrouped]
      exact evalGrouped_toGroupedMapLabel_eq I c₀ hc₀_img F hFg T
    have hdisj_J : Set.PairwiseDisjoint (↑S_F : Set (FullyLabelledDiagram k l))
        (fun F => Finset.univ.filter fun J : Fin k → Fin n => diagramFromPair I c₀ hc₀_img J = F) :=
      fun F₁ _ F₂ _ hne => Finset.disjoint_left.mpr fun J h1 h2 =>
        hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    have hbiUnion_J : S_F.biUnion (fun F => Finset.univ.filter fun J : Fin k → Fin n =>
          diagramFromPair I c₀ hc₀_img J = F) =
        Finset.univ.filter (fun J : Fin k → Fin n =>
          π ≤ orbitBipartition (Sym.ofFn I, Sym.ofFn J)) := by
      ext J
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S_F]
      constructor
      · rintro ⟨F, ⟨hF, _⟩, rfl⟩
        rw [← toBipartition_diagramFromPair I c₀ hc₀_img hc₀_cnt J]
        exact ((mem_subprocedureIIForGrouped_iff π g₀ _).mp hF).2
      · intro hle
        refine ⟨diagramFromPair I c₀ hc₀_img J,
          ⟨(mem_subprocedureIIForGrouped_iff π g₀ _).mpr ⟨rfl, ?_⟩, ?_⟩, rfl⟩
        · rwa [toBipartition_diagramFromPair I c₀ hc₀_img hc₀_cnt J]
        · rw [← FullyLabelledDiagram.card_parts_toBipartition,
            toBipartition_diagramFromPair I c₀ hc₀_img hc₀_cnt J]
          exact card_orbitBipartition_le (Sym.ofFn I, Sym.ofFn J)
    rw [hRHS, hLHS1, hLHS2, hLHS3, ← Finset.sum_biUnion hdisj_J, hbiUnion_J]
  · have hLHS0 : evalMapLabels n k l (mapLabelProcedure n π) T I = 0 := by
      rw [hLHS_split]
      exact Finset.sum_eq_zero fun g hg => hother g hg (fun heq => hg₀ (heq ▸ hg))
    have hRHS0 : (Finset.univ.filter (fun J : Fin k → Fin n =>
        π ≤ orbitBipartition (Sym.ofFn I, Sym.ofFn J))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro J _ hle
      apply hg₀
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g₀,
        ⟨diagramFromPair I c₀ hc₀_img J, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩⟩
      · refine (mem_subprocedureIIForGrouped_iff π g₀ _).mpr ⟨rfl, ?_⟩
        rwa [toBipartition_diagramFromPair I c₀ hc₀_img hc₀_cnt J]
      · rw [← FullyLabelledDiagram.card_parts_toBipartition,
          toBipartition_diagramFromPair I c₀ hc₀_img hc₀_cnt J]
        exact card_orbitBipartition_le (Sym.ofFn I, Sym.ofFn J)
    rw [hRHS, hLHS0, hRHS0, Finset.sum_empty]

/-- **Main Correctness Theorem** (Section 7 / Appendix D): for all dimensions `n`, orders
`k, l`, `(k, l)`-bipartition `π` with at most `n` blocks, input tensor `T`, and output multi-index
`I`, evaluating the transformation map labels generated by `mapLabelProcedure` equals the `I`-th
coordinate of the unrolled diagram basis operator `D_π(T)`. -/
theorem mapLabelProcedure_correct (n k l : ℕ)
    (π : {π : Bipartition k l // π.parts.card ≤ n})
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (I : Fin l → Fin n) :
    evalMapLabels n k l (mapLabelProcedure n π.1) T I =
      (TauCeti.tensorPowerBasis ℝ n l).repr
        ((unrollHom n k l (diagramBasisHom n k l π)) T) I := by
  rw [diagramBasisHom_apply]
  exact mapLabelProcedure_elem_correct n k l π.1 T I

/-- For `k + l ≤ n`, the `n`-filtering step in Subprocedure II drops no fully labelled diagrams
because every coarsening `F` of `π` has at most `π.parts.card ≤ k + l ≤ n` spiders. -/
theorem subprocedureII_uniform_for_large_n {n k l : ℕ} (π : Bipartition k l)
    (h : k + l ≤ n) (g : GroupedOutput l) :
    ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ n) =
      subprocedureIIForGrouped π g := by
  refine Finset.filter_true_of_mem fun F hF => ?_
  have hle := ((mem_subprocedureIIForGrouped_iff π g F).mp hF).2
  calc F.numSpiders = F.toBipartition.parts.card := (F.card_parts_toBipartition).symm
    _ ≤ π.parts.card := Bipartition.card_le_of_refines hle
    _ ≤ k + l := π.card_parts_le
    _ ≤ n := h

/-- **Large-`n` Uniformity Theorem** (Section 7, L1512–1519, Example `mainexmaplabels`):
whenever `k + l ≤ n`, the symbolic set of transformation map labels generated by
`mapLabelProcedure n π` depends only on `π` and equals `mapLabelProcedure (k + l) π`. -/
theorem mapLabelProcedure_uniform_for_large_n {n k l : ℕ} (π : Bipartition k l)
    (h : k + l ≤ n) :
    mapLabelProcedure n π = mapLabelProcedure (k + l) π := by
  classical
  have hsub : ∀ g : GroupedOutput l,
      ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ n) =
        ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ k + l) := fun g => by
    rw [subprocedureII_uniform_for_large_n π h g, subprocedureII_uniform_for_large_n π le_rfl g]
  have hL : ∀ g : GroupedOutput l,
      subprocedureIVGrouped π n g = subprocedureIVGrouped π (k + l) g := fun g =>
    LeftGroupedMapLabel.ext rfl HEq.rfl
      (heq_of_eq (by simp only [subprocedureIVGrouped_terms, hsub]; rfl))
  simp only [mapLabelProcedure_def, hsub, hL]

end Papers.arxiv_2503_11276
