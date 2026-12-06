module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Colli, "Monitoring graph edges via
   shortest paths: computational complexity and approximation algorithms", arXiv:2506.12021,
   https://arxiv.org/abs/2506.12021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12021.EncodedGadget
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Inapproximability of the MEG-Set Optimization Problem (`arXiv:2506.12021`, §5)

Formalizes **Algorithm `Apx-VC`**, **Theorem 5.3** (`main.tex:427-486`), and **Corollary 5.3.1**
(`main.tex:491-493`) of Giordano Colli, *Monitoring graph edges via shortest paths: computational
complexity and approximation algorithms* (`arXiv:2506.12021`):

* **Theorem 5.3 (`exists_vc_approx_of_meg_approx`)**: for any real constants `r ≥ 1` (in particular
  `r > 1`) and `ε > 0`, a polynomial-time `r`-approximation algorithm for the MEG-set optimization
  problem (`minMEGSet`) yields a polynomial-time `(r + ε)`-approximation algorithm (`apxVC`) for
  minimum Vertex Cover (`minVertexCover`).
* **Corollary 5.3.1 (`megSet_apxHard`, `megSet_no_approx_of_P_ne_NP`)**: combining Theorem 5.3 with
  `Cslib.Complexity.GapVertexCover_npHard` (`r = 1 + 1 / (3 * 2 ^ 78)`), the MEG-set optimization
  problem is `APX`-hard (under `P ≠ NP`, no polynomial-time `ρ`-approximation algorithm exists for
  any `ρ < 1 + 1 / (3 * 2 ^ 78)`).
* **Reusable link (`P_eq_NP_of_meg_approx_of_gapVertexCover_npHard`)**: any `NP`-hard
  `GapVertexCover r₀` rules out polynomial-time `ρ`-approximations for `minMEGSet` for every
  `ρ < r₀` unless `P = NP` (used directly in `KhotRegev.lean` for Corollary 5.3.2).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2506_12021.findSmallVC`: constant-depth exhaustive search for vertex covers of
  size `< B`.
* `Papers.arxiv_2506_12021.apxVC`: Algorithm `Apx-VC` (`main.tex:432-447`).

## Main results

* `Papers.arxiv_2506_12021.apxVC_ratio_bound`: exact algebraic ratio bound (`main.tex:460-482`).
* `Papers.arxiv_2506_12021.exists_vc_approx_of_meg_approx`: **Theorem 5.3**.
* `Papers.arxiv_2506_12021.P_eq_NP_of_meg_approx_of_gapVertexCover_npHard`: gap transfer.
* `Papers.arxiv_2506_12021.megSet_apxHard`,
  `Papers.arxiv_2506_12021.megSet_no_approx_of_P_ne_NP`: **Corollary 5.3.1**.
-/

public section

namespace Papers.arxiv_2506_12021

open PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Exhaustive Search for Small Vertex Covers (`|VC| < B`) -/

/-- All length-`k` lists with elements drawn from `V`. -/
def allTuplesOfLen : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, V => V.flatMap fun v => (allTuplesOfLen k V).map fun l => v :: l

private theorem mem_allTuplesOfLen_iff {k : ℕ} {V l : List ℕ} :
    l ∈ allTuplesOfLen k V ↔ l.length = k ∧ ∀ x ∈ l, x ∈ V := by
  induction k generalizing l with
  | zero =>
    simp only [allTuplesOfLen, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ k ih =>
    simp only [allTuplesOfLen, List.mem_flatMap, List.mem_map, ih]
    constructor
    · rintro ⟨v, hv, t, ⟨htlen, htV⟩, rfl⟩
      refine ⟨by simp [htlen], fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact hv
      · exact htV x hxt
    · rintro ⟨hlen, hlV⟩
      cases l with
      | nil => simp at hlen
      | cons v t =>
        exact ⟨v, hlV v List.mem_cons_self, t,
          ⟨by simpa using hlen, fun x hx => hlV x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

private theorem computableInPolyTime_allTuplesOfLen (k : ℕ) :
    ComputableInPolyTime (allTuplesOfLen k) (encList encNat) (encList (encList encNat)) := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    change ComputableInPolyTime
      (fun V : List ℕ => V.flatMap fun v => (allTuplesOfLen k V).map fun l => v :: l)
      (encList encNat) (encList (encList encNat))
    have hinner : ComputableInPolyTime
        (fun p : List ℕ × ℕ => (allTuplesOfLen k p.1).map fun l => p.2 :: l)
        (encPair (encList encNat) encNat) (encList (encList encNat)) :=
      mapWithInput (ih.comp' (fst _ _))
        ((cons encNat).comp'
          (((snd (encList encNat) encNat).comp' (fst _ _)).prod (snd _ _)))
    exact flatMapWithInput id' hinner

/-- Find a vertex cover of `H` of size exactly `k`, if one exists. -/
def findCoverOfSize (k : ℕ) (H : Cslib.Complexity.Graph) : Option (List ℕ) :=
  (allTuplesOfLen k H.distinctVertices).find? fun C => VertexCover.isCover H C

private theorem computableInPolyTime_findCoverOfSize (k : ℕ) :
    ComputableInPolyTime (findCoverOfSize k) encGraph (encOption (encList encNat)) := by
  unfold findCoverOfSize
  exact findWithInput
    ((computableInPolyTime_allTuplesOfLen k).comp'
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices)
    VertexCover.computableInPolyTime_isCover

/-- Exhaustive search for a minimum vertex cover of `H` of size strictly less than `B`
(`main.tex:436-437`). -/
def findSmallVC : ℕ → Cslib.Complexity.Graph → Option (List ℕ)
  | 0, _ => none
  | b + 1, H => (findSmallVC b H).elim (findCoverOfSize b H) some

private theorem computableInPolyTime_findSmallVC (B : ℕ) :
    ComputableInPolyTime (findSmallVC B) encGraph (encOption (encList encNat)) := by
  induction B with
  | zero => exact const none
  | succ b ih =>
    change ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => (findSmallVC b H).elim (findCoverOfSize b H) some)
      encGraph (encOption (encList encNat))
    exact optionElimWithInput ih (computableInPolyTime_findCoverOfSize b)
      ((optionSome (encList encNat)).comp' (snd encGraph (encList encNat)))

private theorem findSmallVC_none_spec {B : ℕ} {H : Cslib.Complexity.Graph}
    (h : findSmallVC B H = none) : B ≤ H.vertexCoverNum := by
  by_contra hlt
  push Not at hlt
  induction B with
  | zero => omega
  | succ b ih =>
    unfold findSmallVC at h
    cases hb : findSmallVC b H with
    | some _ => simp [hb] at h
    | none =>
      simp only [hb, Option.elim_none] at h
      by_cases hltb : H.vertexCoverNum < b
      · exact ih hb hltb
      · have heq : H.vertexCoverNum = b := by omega
        have hvc := Cslib.Complexity.Graph.vertexCoverNum_mem_VertexCover H
        rw [Cslib.Complexity.mem_VertexCover_iff_mk] at hvc
        obtain ⟨S, hSV, hScov, hScard⟩ := hvc
        have hmemS : S.toList ∈ allTuplesOfLen b H.distinctVertices := by
          rw [mem_allTuplesOfLen_iff]
          exact ⟨by rw [Finset.length_toList, hScard, heq],
            fun v hv => H.mem_distinctVertices.2 (hSV v (Finset.mem_toList.1 hv))⟩
        have hcovS : VertexCover.isCover H S.toList = true := by
          rw [VertexCover.isCover_eq_true_iff]
          intro u hu v hv huv
          rcases hScov u hu v hv huv with huS | hvS
          · exact Or.inl (Finset.mem_toList.2 huS)
          · exact Or.inr (Finset.mem_toList.2 hvS)
        have := List.find?_eq_none.1 h S.toList hmemS
        exact this hcovS

private theorem findSmallVC_some_spec {B : ℕ} {H : Cslib.Complexity.Graph} {C : List ℕ}
    (h : findSmallVC B H = some C) :
    minVertexCover.Feasible H C ∧ C.length = H.vertexCoverNum ∧ C.length < B := by
  induction B generalizing C with
  | zero => simp [findSmallVC] at h
  | succ b ih =>
    unfold findSmallVC at h
    cases hb : findSmallVC b H with
    | some C' =>
      simp only [hb, Option.elim_some, Option.some.injEq] at h
      subst h
      obtain ⟨hfeas, hlen, hlt⟩ := ih hb
      exact ⟨hfeas, hlen, by omega⟩
    | none =>
      simp only [hb, Option.elim_none] at h
      have hmem : C ∈ allTuplesOfLen b H.distinctVertices := List.mem_of_find?_eq_some h
      have hcov : VertexCover.isCover H C = true := List.find?_some h
      obtain ⟨hClen, hCV⟩ := mem_allTuplesOfLen_iff.1 hmem
      have hCV' : ∀ v ∈ C, v ∈ H.vertices := fun v hv => H.mem_distinctVertices.1 (hCV v hv)
      rw [VertexCover.isCover_eq_true_iff] at hcov
      have hfeas : minVertexCover.Feasible H C := by
        rw [minVertexCover_feasible_iff]
        refine ⟨hCV', fun u v huv => ?_⟩
        exact hcov u.1 u.2 v.1 v.2 huv
      have hle_opt : H.vertexCoverNum ≤ b := by
        have hopt := minVertexCover.opt_le H C (minVertexCover_isValid H) hfeas
        simp only [minVertexCover_opt, minVertexCover_cost, hClen] at hopt
        exact_mod_cast hopt
      have hge_b : b ≤ H.vertexCoverNum := findSmallVC_none_spec hb
      exact ⟨hfeas, by omega, by omega⟩

/-! ### Algorithm `Apx-VC` and Theorem 5.3 (`main.tex:427-486`) -/

/-- **Algorithm `Apx-VC`** (`main.tex:432-447`): given exhaustive-search threshold `B`, replication
multiplier `K`, and a MEG-set algorithm `A_meg`, returns an exact cover when `|OPT_VC(H)| < B`
and otherwise constructs `G = encodeReplicatedMegGraph (addUniversalGraph H) (K * (|V(H)| + 2))`,
invokes `A_meg G`, extracts the smallest copy slice, and strips the universal vertex. -/
def apxVC (B K : ℕ) (A_meg : Cslib.Complexity.Graph → List ℕ)
    (H : Cslib.Complexity.Graph) : List ℕ :=
  (findSmallVC B H).getD <|
    let Hs := addUniversalGraph H
    let c := K * (H.distinctVertices.length + 2)
    let G := encodeReplicatedMegGraph Hs c
    stripUniversal (extractBestCopy Hs c (A_meg G))

/-- **Exact algebraic bound of Theorem 5.3 (`main.tex:439, 460-482`)**: for any real `r ≥ 1`,
`ε > 0`, `opt ≥ 2r/ε`, and replication count `c ≥ (2/ε) * (n * (r - 1) + 2r - 2)`, an
`r`-approximate MEG-set `M` of size at most `r * (c * (opt + 1) + n + 2)` yields a vertex cover of
size at most `(r + ε) * opt`. -/
theorem apxVC_ratio_bound {r ε n c opt vc : ℝ}
    (hε : 0 < ε) (hc_pos : 0 < c)
    (hopt1 : 1 ≤ opt) (hopt : 2 * r / ε ≤ opt)
    (hc : (2 / ε) * (n * (r - 1) + 2 * r - 2) ≤ c)
    (hbound : c * vc + n + 2 ≤ r * (c * (opt + 1) + n + 2)) :
    vc ≤ (r + ε) * opt := by
  have hterm1 : r ≤ (ε / 2) * opt := by
    have h1 : 2 * r ≤ opt * ε := (div_le_iff₀ hε).1 hopt
    linarith
  have hterm2 : (r - 1) * (n + 2) ≤ (ε / 2) * c := by
    have h1 : 2 * (n * (r - 1) + 2 * r - 2) ≤ ε * c := by
      have h2 := mul_le_mul_of_nonneg_left hc (le_of_lt hε)
      have h3 : ε * ((2 / ε) * (n * (r - 1) + 2 * r - 2)) = 2 * (n * (r - 1) + 2 * r - 2) := by
        field_simp
      linarith
    linarith
  have hkey : c * vc ≤ c * ((r + ε) * opt) := by
    have hmul : (ε / 2) * c ≤ (ε / 2) * c * opt := le_mul_of_one_le_right (by positivity) hopt1
    nlinarith
  exact le_of_mul_le_mul_left hkey hc_pos

/-- Polynomial-time computability of `apxVC` whenever `A_meg` runs in polynomial time. -/
theorem computableInPolyTime_apxVC (B K : ℕ) {A_meg : Cslib.Complexity.Graph → List ℕ}
    (hA : ComputableInPolyTime A_meg encGraph (encList encNat)) :
    ComputableInPolyTime (apxVC B K A_meg) encGraph (encList encNat) := by
  unfold apxVC
  have hHs : ComputableInPolyTime addUniversalGraph encGraph encGraph :=
    computableInPolyTime_addUniversalGraph
  have hlen : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => H.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp' Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hc : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => K * (H.distinctVertices.length + 2)) encGraph encUnary :=
    unary_mul' (const K) (unary_add' hlen (const 2))
  have hG : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph =>
        encodeReplicatedMegGraph (addUniversalGraph H) (K * (H.distinctVertices.length + 2)))
      encGraph encGraph :=
    computableInPolyTime_encodeReplicatedMegGraph.comp' (hHs.prod hc)
  have hfallback : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph =>
        stripUniversal (extractBestCopy (addUniversalGraph H)
          (K * (H.distinctVertices.length + 2))
          (A_meg (encodeReplicatedMegGraph (addUniversalGraph H)
            (K * (H.distinctVertices.length + 2))))))
      encGraph (encList encNat) :=
    computableInPolyTime_stripUniversal.comp'
      (computableInPolyTime_extractBestCopy.comp' ((hHs.prod hc).prod (hA.comp' hG)))
  exact optionGetDWithInput (computableInPolyTime_findSmallVC B) hfallback

/-- **Theorem 5.3 (`main.tex:427-486`)**: for any constants `r ≥ 1` (in particular `r > 1`) and
`ε > 0`, if there exists a polynomial-time `r`-approximation algorithm for the MEG-set optimization
problem (`minMEGSet`), then there exists a polynomial-time `(r + ε)`-approximation algorithm for
minimum Vertex Cover (`minVertexCover`). -/
theorem exists_vc_approx_of_meg_approx {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε)
    {A_meg : Cslib.Complexity.Graph → List ℕ}
    (hA_poly : ComputableInPolyTime A_meg encGraph (encList encNat))
    (hA_approx : minMEGSet.IsApprox (fun _ => r) A_meg) :
    ∃ A_vc : Cslib.Complexity.Graph → List ℕ,
      ComputableInPolyTime A_vc encGraph (encList encNat) ∧
        minVertexCover.IsApprox (fun _ => r + ε) A_vc := by
  let B : ℕ := max 1 (Nat.ceil (2 * r / ε))
  let K : ℕ := max 1 (Nat.ceil (2 * (r - 1) / ε))
  refine ⟨apxVC B K A_meg, computableInPolyTime_apxVC B K hA_poly, fun H _ => ?_⟩
  unfold apxVC
  cases hsmall : findSmallVC B H with
  | some C =>
    simp only [Option.getD_some]
    obtain ⟨hfeas, hlen, _⟩ := findSmallVC_some_spec hsmall
    refine ⟨hfeas, ?_⟩
    simp only [minVertexCover_cost, minVertexCover_opt, hlen]
    have h1 : (1 : ℝ) ≤ r + ε := by linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) H.vertexCoverNum]
  | none =>
    simp only [Option.getD_none]
    have hopt_ge_B : B ≤ H.vertexCoverNum := findSmallVC_none_spec hsmall
    have hB_pos : 1 ≤ B := le_max_left _ _
    have hK_pos : 1 ≤ K := le_max_left _ _
    have hopt_pos_nat : 1 ≤ H.vertexCoverNum := hB_pos.trans hopt_ge_B
    have hHne : H.vertices ≠ [] := by
      intro hnil
      have h0 : (⟨H, 0⟩ : VertexCoverInstance) ∈ VertexCover := by
        rw [Cslib.Complexity.mem_VertexCover_iff_mk]
        exact ⟨∅, fun _ h => by simp at h, fun u hu => by rw [hnil] at hu; simp at hu, rfl⟩
      have hle0 := Cslib.Complexity.Graph.vertexCoverNum_le_of_mem_VertexCover h0
      omega
    let Hs := addUniversalGraph H
    let c := K * (H.distinctVertices.length + 2)
    let G := encodeReplicatedMegGraph Hs c
    have hc_pos_nat : 0 < c := Nat.mul_pos (by omega) (by omega)
    have hvalidG : minMEGSet.IsValid G :=
      minMEGSet_isValid_iff.2 (connected_encodeReplicatedMegGraph Hs c)
    obtain ⟨hM_feas, hM_cost⟩ := hA_approx G hvalidG
    rw [minMEGSet_feasible_iff] at hM_feas
    simp only [minMEGSet_cost, minMEGSet_opt] at hM_cost
    have hHs_ne : Hs.vertices ≠ [] := fun h => by
      have h0 : 0 ∈ Hs.vertices := mem_vertices_addUniversalGraph.2 (Or.inl rfl)
      rw [h] at h0
      cases h0
    obtain ⟨_, hVC_s_mem, hVC_s_cov, hVC_s_bound⟩ :=
      extractBestCopy_isCover_and_bound hHs_ne (edist_addUniversalGraph_le_two H)
        hM_feas.2
    obtain ⟨hVC_mem, hVC_cov, hVC_len_le, _⟩ := stripUniversal_isCover hVC_s_mem hVC_s_cov
    have hVC_feas :
        minVertexCover.Feasible H (stripUniversal (extractBestCopy Hs c (A_meg G))) := by
      rw [minVertexCover_feasible_iff]
      rw [VertexCover.isCover_eq_true_iff] at hVC_cov
      exact ⟨hVC_mem, fun u v huv => hVC_cov u.1 u.2 v.1 v.2 huv⟩
    refine ⟨hVC_feas, ?_⟩
    simp only [minVertexCover_cost, minVertexCover_opt]
    have hmegNum := megNum_encodeReplicatedMegGraph_addUniversal H hHne c
    have hfilt_le :
        ((A_meg G).filter fun x => decide (x ∈ G.vertices)).toFinset.card ≤ (A_meg G).length := by
      calc
        ((A_meg G).filter fun x => decide (x ∈ G.vertices)).toFinset.card
            ≤ (A_meg G).toFinset.card :=
              Finset.card_le_card fun x hx =>
                List.mem_toFinset.2 (List.mem_of_mem_filter (List.mem_toFinset.1 hx))
        _ ≤ (A_meg G).length := List.toFinset_card_le _
    have hcard_Hs : Hs.vertices.toFinset.card = H.vertices.toFinset.card + 1 :=
      card_vertices_addUniversalGraph H
    have hVC_s_bound' :
        c * (extractBestCopy Hs c (A_meg G)).length + Hs.vertices.toFinset.card + 1 ≤
          (A_meg G).length := hVC_s_bound.trans hfilt_le
    have hnat_bound :
        c * (stripUniversal (extractBestCopy Hs c (A_meg G))).length +
          H.vertices.toFinset.card + 2 ≤ (A_meg G).length := by
      have hmul := Nat.mul_le_mul_left c hVC_len_le
      omega
    have hreal_bound :
        (c : ℝ) * ((stripUniversal (extractBestCopy Hs c (A_meg G))).length : ℝ) +
          (H.vertices.toFinset.card : ℝ) + 2 ≤
          r * ((c : ℝ) * ((H.vertexCoverNum : ℝ) + 1) + (H.vertices.toFinset.card : ℝ) + 2) := by
      have h1 : ((c * (stripUniversal (extractBestCopy Hs c (A_meg G))).length +
          H.vertices.toFinset.card + 2 : ℕ) : ℝ) ≤ ((A_meg G).length : ℝ) := by
        exact_mod_cast hnat_bound
      have h2 : (megNum G.induced : ℝ) =
          (c : ℝ) * ((H.vertexCoverNum : ℝ) + 1) + (H.vertices.toFinset.card : ℝ) + 2 := by
        rw [hmegNum]
        push_cast
        ring
      rw [h2] at hM_cost
      push_cast at h1
      linarith
    have hopt_real : 2 * r / ε ≤ (H.vertexCoverNum : ℝ) := by
      have hceil : 2 * r / ε ≤ (Nat.ceil (2 * r / ε) : ℝ) := Nat.le_ceil _
      have hleB : (Nat.ceil (2 * r / ε) : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_max_right 1 _
      have hBle : (B : ℝ) ≤ (H.vertexCoverNum : ℝ) := by exact_mod_cast hopt_ge_B
      linarith
    have hopt1 : (1 : ℝ) ≤ (H.vertexCoverNum : ℝ) := by exact_mod_cast hopt_pos_nat
    have hK_real : 2 * (r - 1) / ε ≤ (K : ℝ) := by
      have hceil : 2 * (r - 1) / ε ≤ (Nat.ceil (2 * (r - 1) / ε) : ℝ) := Nat.le_ceil _
      have hleK : (Nat.ceil (2 * (r - 1) / ε) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast le_max_right 1 _
      linarith
    have hc_real :
        (2 / ε) * ((H.vertices.toFinset.card : ℝ) * (r - 1) + 2 * r - 2) ≤ (c : ℝ) := by
      have hc_eq : (c : ℝ) = (K : ℝ) * ((H.vertices.toFinset.card : ℝ) + 2) := by
        simp only [c, Cslib.Complexity.Graph.length_distinctVertices]
        push_cast
        rfl
      rw [hc_eq]
      have hfac : (2 / ε) * ((H.vertices.toFinset.card : ℝ) * (r - 1) + 2 * r - 2) =
          (2 * (r - 1) / ε) * ((H.vertices.toFinset.card : ℝ) + 2) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hK_real (by positivity)
    have hc_pos_real : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos_nat
    exact apxVC_ratio_bound hε hc_pos_real hopt1 hopt_real hc_real hreal_bound

/-! ### From `GapVertexCover` Hardness to Inapproximability of `minMEGSet` (Corollary 5.3.1) -/

/-- Find a rational `p / q` strictly between `ρ` and `r` (copied cleanly from `ApproxReduction`). -/
private theorem exists_nat_rat_between {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < r) :
    ∃ p q : ℕ, 0 < q ∧ ρ * q ≤ p ∧ (p : ℝ) < r * q := by
  obtain ⟨q0, hq0⟩ := exists_rat_btwn hρ
  have hq0_nonneg : (0 : ℚ) ≤ q0 := by
    have : (0 : ℝ) ≤ (q0 : ℝ) := hρ0.trans hq0.1.le
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < q0.den := Nat.cast_pos.2 q0.pos
  have hcast : (q0.num.toNat : ℝ) / q0.den = (q0 : ℝ) := by
    rw [Rat.cast_def]
    have hnum_nonneg : (0 : ℤ) ≤ q0.num := Rat.num_nonneg.2 hq0_nonneg
    have hnum_cast : (q0.num.toNat : ℝ) = (q0.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    rw [hnum_cast]
  refine ⟨q0.num.toNat, q0.den, q0.pos, ?_, ?_⟩
  · exact (le_div_iff₀ hden_pos).1 (hcast.symm ▸ hq0.1.le)
  · exact (div_lt_iff₀ hden_pos).1 (hcast.symm ▸ hq0.2)

/-- Any polynomial-time `ρ`-approximation algorithm for `minVertexCover` with `0 ≤ ρ < r` places
`GapVertexCover r` in `PromiseP`. -/
theorem gapVertexCover_mem_PromiseP_of_approx {A_vc : Cslib.Complexity.Graph → List ℕ} {ρ r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < r)
    (hA : ComputableInPolyTime A_vc encGraph (encList encNat))
    (happrox : minVertexCover.IsApprox (fun _ => ρ) A_vc) :
    GapVertexCover r ∈ PromiseP encVertexCoverInstance := by
  obtain ⟨p, q, hq, hlow, hhigh⟩ := exists_nat_rat_between hρ0 hρ
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph := encVertexCoverInstance_graph_polyTime id'
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := encVertexCoverInstance_k_polyTime id'
  have hcost : ComputableInPolyTime (fun x : VertexCoverInstance => (A_vc x.graph).length)
      encVertexCoverInstance encNat :=
    unary_to_binary.comp' ((length_list encNat).comp' (hA.comp' hG))
  refine mem_PromiseP_iff.2 ⟨fun x => decide (q * (A_vc x.graph).length ≤ p * x.k),
    binary_le' (binary_mul.comp' ((const q).prod hcost)) (binary_mul.comp' ((const p).prod hk)),
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [GapVertexCover, PromiseProblem.mem_yes_gapMin] at hx
    obtain ⟨_, hratio⟩ := happrox x.graph (minVertexCover_isValid x.graph)
    simp only [minVertexCover_cost, minVertexCover_opt] at hratio
    rw [decide_eq_true_eq]
    have hreal : (q * (A_vc x.graph).length : ℝ) ≤ p * x.k :=
      calc
        (q * (A_vc x.graph).length : ℝ)
            ≤ q * (ρ * x.graph.vertexCoverNum) :=
              mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        _ = (ρ * q) * x.graph.vertexCoverNum := by ring
        _ ≤ (p : ℝ) * x.k :=
              mul_le_mul hlow hx (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast hreal
  · rw [GapVertexCover, PromiseProblem.mem_no_gapMin] at hx
    obtain ⟨hopt, hlt⟩ := hx
    obtain ⟨hfeas, _⟩ := happrox x.graph (minVertexCover_isValid x.graph)
    have hlb : (x.graph.vertexCoverNum : ℝ) ≤ (A_vc x.graph).length := by
      have := minVertexCover.opt_le x.graph (A_vc x.graph) (minVertexCover_isValid x.graph) hfeas
      simpa only [minVertexCover_opt, minVertexCover_cost] using this
    rw [decide_eq_false_iff_not, not_le]
    have hk0 : (0 : ℝ) < x.k := by
      rcases Nat.eq_zero_or_pos x.k with h0 | hpos
      · simp [h0] at hlt
      · exact_mod_cast hpos
    have hreal : (p : ℝ) * x.k < q * (A_vc x.graph).length :=
      calc
        (p : ℝ) * x.k
            < (r * q) * x.k := mul_lt_mul_of_pos_right hhigh hk0
        _ = q * (r * x.k) := by ring
        _ ≤ q * x.graph.vertexCoverNum := mul_le_mul_of_nonneg_left hopt (Nat.cast_nonneg _)
        _ ≤ q * (A_vc x.graph).length := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg _)
    exact_mod_cast hreal

/-- If `GapVertexCover r₀` is `NP`-hard, then no polynomial-time `ρ`-approximation algorithm for
`minMEGSet` exists with `ρ < r₀`, unless `P = NP`. -/
theorem P_eq_NP_of_meg_approx_of_gapVertexCover_npHard {r₀ ρ : ℝ}
    (hhard : PromiseProblem.NPHard encVertexCoverInstance (GapVertexCover r₀))
    (hρ : ρ < r₀)
    {A_meg : Cslib.Complexity.Graph → List ℕ}
    (hA_poly : ComputableInPolyTime A_meg encGraph (encList encNat))
    (hA_approx : minMEGSet.IsApprox (fun _ => ρ) A_meg)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  -- Every approximation ratio of `minMEGSet` satisfies `1 ≤ ρ` (evaluated on a nontrivial gadget).
  have hρ_ge_one : 1 ≤ ρ := by
    let H₀ : Cslib.Complexity.Graph := ⟨[0], []⟩
    let G₀ : Cslib.Complexity.Graph := encodeReplicatedMegGraph (addUniversalGraph H₀) 1
    have hvalid₀ : minMEGSet.IsValid G₀ :=
      minMEGSet_isValid_iff.2 (connected_encodeReplicatedMegGraph _ 1)
    obtain ⟨hfeas, hratio⟩ := hA_approx G₀ hvalid₀
    have hopt_le := minMEGSet.opt_le G₀ (A_meg G₀) hvalid₀ hfeas
    have hopt_pos : (0 : ℝ) < minMEGSet.opt G₀ := by
      simp only [minMEGSet_opt]
      have hmeg₀ : megNum G₀.induced =
          1 * (H₀.vertexCoverNum + 1) + (H₀.vertices.toFinset.card + 1) + 1 :=
        megNum_encodeReplicatedMegGraph_addUniversal H₀ (by simp [H₀]) 1
      have hpos : 0 < megNum G₀.induced := by omega
      exact_mod_cast hpos
    nlinarith
  let ε := (r₀ - ρ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨A_vc, hAvc_poly, hAvc_approx⟩ :=
    exists_vc_approx_of_meg_approx hρ_ge_one hε hA_poly hA_approx
  have hmem : GapVertexCover r₀ ∈ PromiseP encVertexCoverInstance :=
    gapVertexCover_mem_PromiseP_of_approx (by linarith) (by dsimp [ε]; linarith) hAvc_poly
      hAvc_approx
  exact hhard.P_eq_NP_of_mem_PromiseP hmem enc

/-- **Corollary 5.3.1 (`main.tex:491-493`)**, explicit inapproximability form: unless `P = NP`,
no polynomial-time `ρ`-approximation algorithm exists for `minMEGSet` with
`ρ < 1 + 1 / (3 * 2 ^ 78)`. -/
theorem megSet_no_approx_of_P_ne_NP {α : Type} {enc : α ↪ List Bool} (hPneNP : P enc ≠ NP enc)
    {ρ : ℝ} (hρ : ρ < 1 + 1 / (3 * 2 ^ 78 : ℝ))
    {A_meg : Cslib.Complexity.Graph → List ℕ}
    (hA_poly : ComputableInPolyTime A_meg encGraph (encList encNat)) :
    ¬ minMEGSet.IsApprox (fun _ => ρ) A_meg :=
  fun happrox =>
    hPneNP (P_eq_NP_of_meg_approx_of_gapVertexCover_npHard GapVertexCover_npHard hρ hA_poly
      happrox enc)

/-- **Corollary 5.3.1 (`main.tex:491-493`)**, `APX`-hardness form: assuming `P ≠ NP`, the MEG-set
optimization problem (`minMEGSet`) is `APX`-hard (`IsAPXHard`). -/
theorem megSet_apxHard {α : Type} {enc : α ↪ List Bool} (hPneNP : P enc ≠ NP enc) :
    IsAPXHard minMEGSet encGraph (encList encNat) := by
  rw [isAPXHard_iff]
  refine ⟨1 / (3 * 2 ^ 78 : ℝ), by positivity, fun r A hA happrox => ?_⟩
  by_contra hlt
  push Not at hlt
  exact megSet_no_approx_of_P_ne_NP hPneNP hlt hA happrox

end Papers.arxiv_2506_12021
