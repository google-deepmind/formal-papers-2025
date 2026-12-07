module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter Spreen, "Domains, Information
   Frames, Rough Sets: An Equivalence of Categories", arXiv:2502.20991 (v2),
   https://arxiv.org/abs/2502.20991v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20991.DomInfoEquiv
public import Papers.arxiv_2502_20991.CFRelations

/-!
# Equivalence of CF-Approximation Spaces, Information Frames, and Domains

This module formalizes the second half of Section 6 (`\label{sect-CFapp}`, lines 1133--1538) of
Dieter Spreen, *Domains, Information Frames, Rough Sets: An Equivalence of Categories*
(`arXiv:2502.20991v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_20991.upsilonRel`, `gammaRel`, `lem_C_1`, `lem_C_2`, `lem_C_3`, `lem_C_4`,
  `lem_natrdelt`, `deltaNatIso`, `pn_deltaiso`: unit/counit CF-approximable relations
  `\Upsilon_U` and `\Gamma_U` and natural isomorphism
  `\delta : \ID_{\CFA} \cong \EEE \circ \CCC`.
- `Papers.arxiv_2502_20991.qRel`, `pRel`, `lem_propPQ_1`, `lem_propPQ_2`, `lem_propPQ_3`,
  `lem_propPQ_4`, `lem_natrgam`, `gammaNatIso`, `pn_gamiso`: unit/counit approximable mappings
  `Q_A` and `P_A` and natural isomorphism
  `\gamma : \ID_{\INF} \cong \CCC \circ \EEE`.
- `Papers.arxiv_2502_20991.thm_cfainf`, `equiv_CFA_sINF`, `equiv_tCFA_aINF`,
  `equiv_tCFA_asINF`, `equiv_CFAM_INFT`, `equiv_CFAM_sINFT`, `equiv_tCFAM_aINFT`,
  `equiv_tCFAM_asINFT`, `cor_subcfainf`: equivalence `CFA ≌ INF` and its
  seven restricted equivalences.
- `Papers.arxiv_2502_20991.cor_wx`, `cor_wx_nonempty`, `equiv_tCFA_aDOM`, `equiv_CFAM_DOMBot`,
  `equiv_tCFAM_aDOMBot`, `cor_refwx`: Wu--Xu equivalence `CFA ≌ DOM` and
  three refined domain equivalences.
- `Papers.arxiv_2502_20991.nonvacuity_equiv_chain`: concrete nontrivial `tCFAM` witness
  transporting across the equivalence chain into `asINFT` and `aDOMBot`.

## Source correspondence

- `dom-ifr-rough-rev.tex`: Section `\label{sect-CFapp}` (lines 1133--1538):
  Lemmas `\label{lem-C}`;
  Propositions `\label{pn-deltaiso}`;
  Theorem `\label{thm-cfainf}`;
  Corollaries `\label{cor-subcfainf}`, `\label{cor-refwx}`.
- Note that `dom-ifr-rough-rev.tex` line 1482 cites `pn-amint(2)`
  where `pn-amint(1)` (`(pn_amint H).1`) is required, and line 1519 writes
  "CA-approximation spaces" for "CF-approximation spaces".
-/

public section

universe u

namespace Papers.arxiv_2502_20991

open CategoryTheory Set

/-! ### Private Helpers -/

private theorem singleToken_subset_upperApprox_iff {A : InfoFrame.{u}} {p q : FrameToken A} :
    ((singleToken q).1 : Set (cfApproxSpaceOfInfoFrame A).carrier) ⊆
        (cfApproxSpaceOfInfoFrame A).toGASpace.upperApprox
          ((singleToken p).1 : Set (cfApproxSpaceOfInfoFrame A).carrier) ↔
      A.entails p.node p.set q.node ∧ A.entailsFin p.node p.set q.set := by
  constructor
  · intro h
    obtain ⟨y, hy1, hy2⟩ := (GASpace.mem_upperApprox_iff _).mp
      (h (Finset.mem_coe.mpr (Finset.mem_singleton_self q)))
    obtain rfl : y = p := Finset.mem_singleton.mp (Finset.mem_coe.mp hy1)
    exact cfApproxSpaceOfInfoFrame_rel_iff.mp hy2
  · intro h x hx
    obtain rfl : x = q := Finset.mem_singleton.mp (Finset.mem_coe.mp hx)
    exact (GASpace.mem_upperApprox_iff _).mpr
      ⟨p, Finset.mem_coe.mpr (Finset.mem_singleton_self p), cfApproxSpaceOfInfoFrame_rel_iff.mpr h⟩

private theorem frameOfCFApproxSpace_token_entails_iff {U : CFApproxSpace.{u}}
    (p : FrameToken (frameOfCFApproxSpace U)) (K : U.family) :
    (frameOfCFApproxSpace U).entails p.node p.set K ↔
      ∃ E, (E = p.node ∨ E ∈ p.set) ∧
        (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (E.1 : Set U.carrier) := by
  have h1 : (frameOfCFApproxSpace U).entails p.node p.set K ↔ _ := frameOfCFApproxSpace_entails_iff
  exact h1.trans (and_iff_right (frameOfCFApproxSpace_con_iff.mp p.mem_con))

private theorem frame_singleToken_subset_upperApprox_iff {U : CFApproxSpace.{u}}
    {p q : FrameToken (frameOfCFApproxSpace U)} :
    ((singleToken q).1 : Set (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)).carrier) ⊆
        (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)).toGASpace.upperApprox
          ((singleToken p).1 :
            Set (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)).carrier) ↔
      (∃ E, (E = p.node ∨ E ∈ p.set) ∧
          (q.node.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (E.1 : Set U.carrier)) ∧
        ∀ K ∈ q.set, ∃ E, (E = p.node ∨ E ∈ p.set) ∧
          (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (E.1 : Set U.carrier) :=
  singleToken_subset_upperApprox_iff.trans (and_congr
    (frameOfCFApproxSpace_token_entails_iff p q.node)
    ((InfoFrame.entailsFin_iff _).trans
      (forall₂_congr fun K _ ↦ frameOfCFApproxSpace_token_entails_iff p K)))

private theorem frameToken_subset_upperApprox_of_mem {U : CFApproxSpace.{u}}
    (p : FrameToken (frameOfCFApproxSpace U)) {E : U.family} (hE : E = p.node ∨ E ∈ p.set)
    {S : Set U.carrier} (hS : S ⊆ U.toGASpace.upperApprox (E.1 : Set U.carrier)) :
    S ⊆ U.toGASpace.upperApprox (p.node.1 : Set U.carrier) := by
  rcases hE with rfl | hEp
  · exact hS
  · rcases frameOfCFApproxSpace_con_iff.mp p.mem_con with hEq | hSub
    · rw [hEq] at hEp; rw [Finset.mem_singleton.mp hEp] at hS; exact hS
    · exact Subset.trans hS (lem_rsprop_4 U.toGASpace U.trans (hSub E hEp))

private def singletonCFToken {U : CFApproxSpace.{u}} (F : U.family) :
    FrameToken (frameOfCFApproxSpace U) :=
  ⟨{F}, F, frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl)⟩

private theorem cfApproxRel_directed_finset' {U V : CFApproxSpace.{u}} (Δ : CFApproxRel U V)
    (C : U.family) (S : Finset V.family) (hS : ∀ N ∈ S, Δ.rel C N) :
    ∃ Q : V.family,
      (∀ N ∈ S, (N.1 : Set V.carrier) ⊆ V.toGASpace.upperApprox (Q.1 : Set V.carrier)) ∧
        Δ.rel C Q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨Q, hCQ⟩ := Δ.serial C
    exact ⟨Q, fun _ h ↦ False.elim (Finset.notMem_empty _ h), hCQ⟩
  | @insert a s _ ih =>
    obtain ⟨Q₀, hsQ₀, hCQ₀⟩ := ih fun N hN ↦ hS N (Finset.mem_insert_of_mem hN)
    obtain ⟨Q, haQ, hQ₀Q, hCQ⟩ := Δ.directed (hS a (Finset.mem_insert_self a s)) hCQ₀
    refine ⟨Q, fun N hN ↦ ?_, hCQ⟩
    rcases Finset.mem_insert.mp hN with rfl | hNs
    · exact haQ
    · exact Subset.trans (hsQ₀ N hNs) (lem_rsprop_4 V.toGASpace V.trans hQ₀Q)

private theorem infoFrame_entails_of_token {A : InfoFrame.{u}}
    {i : A.carrier} {X : Finset A.carrier} (hX : X ∈ A.con i)
    {q : FrameToken A} (hqn : A.entails i X q.node) (hqs : A.entailsFin i X q.set)
    {a : A.carrier} (hqa : A.entails q.node q.set a) : A.entails i X a := by
  classical
  have hqn_con : ({q.node} : Finset A.carrier) ∈ A.con i :=
    A.soundness hX fun _ hb ↦ Finset.mem_singleton.mp hb ▸ hqn
  exact A.cut hX (fun b hb ↦ hqs b hb) (A.entails_transfer hqn_con q.mem_con hqa)

private theorem pRel_entails_of_mem_con {A : InfoFrame.{u}}
    {p : FrameToken A} {XF : Finset (cfApproxSpaceOfInfoFrame A).family}
    (hXF : XF ∈ (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)).con (singleToken p))
    {a : A.carrier} (h : A.entails p.node p.set a ∨
      ∃ G ∈ XF, ∃ q : FrameToken A, G.1 = {q} ∧ A.entails q.node q.set a) :
    A.entails p.node p.set a := by
  rcases h with hpa | ⟨G, hG, q, hGq, hqa⟩
  · exact hpa
  · obtain rfl : G = singleToken q := Subtype.ext hGq
    rcases frameOfCFApproxSpace_con_iff.mp hXF with rfl | hsub
    · exact singleToken_injective (Finset.mem_singleton.mp hG) ▸ hqa
    · obtain ⟨hqn, hqs⟩ := singleToken_subset_upperApprox_iff.mp (hsub (singleToken q) hG)
      exact infoFrame_entails_of_token p.mem_con hqn hqs hqa

/-! ### Unit and Counit CF-Approximable Relations -/

/-- Unit CF-approximable relation `\Upsilon_U : U → E(C(U))`. -/
def upsilonRel (U : CFApproxSpace.{u}) :
    CFApproxRel U (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)) where
  rel F YG := ∃ q : FrameToken (frameOfCFApproxSpace U), YG.1 = {q} ∧
    (q.node.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) ∧
    ∀ K ∈ q.set, (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier)
  serial F := by
    obtain ⟨G, hGm, _, hGF⟩ := U.cf F.2 (K := ∅) fun _ hx ↦
      False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp hx))
    let q := singletonCFToken (⟨G, hGm⟩ : U.family)
    exact ⟨singleToken q, q, rfl, hGF, fun K hK ↦ Finset.mem_singleton.mp hK ▸ hGF⟩
  upper_left {F F' YG} hFF' := by
    rintro ⟨q, hYG, hnode, hset⟩; have hU := lem_rsprop_4 U.toGASpace U.trans hFF'
    exact ⟨q, hYG, Subset.trans hnode hU, fun K hK ↦ Subset.trans (hset K hK) hU⟩
  upper_right {F YG YG'} := by
    rintro ⟨q, hYG, hnode, hset⟩ hY'Y
    obtain rfl : YG = singleToken q := Subtype.ext hYG
    obtain ⟨q', rfl⟩ := singleToken_surjective YG'
    obtain ⟨hq'n, hq's⟩ := frame_singleToken_subset_upperApprox_iff.mp hY'Y
    have hsub : ∀ {K : U.family}, (∃ E, (E = q.node ∨ E ∈ q.set) ∧
        (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (E.1 : Set U.carrier)) →
        (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) := by
      rintro K ⟨E, rfl | hEq, hKE⟩
      · exact Subset.trans hKE (lem_rsprop_4 U.toGASpace U.trans hnode)
      · exact Subset.trans hKE (lem_rsprop_4 U.toGASpace U.trans (hset E hEq))
    exact ⟨q', rfl, hsub hq'n, fun K hK ↦ hsub (hq's K hK)⟩
  interp {F YG} := by
    rintro ⟨q, hYG, hnode, _⟩
    obtain rfl : YG = singleToken q := Subtype.ext hYG
    obtain ⟨G', hG'm, hqG', hG'F⟩ := U.cf F.2 hnode
    obtain ⟨F', hF'm, hG'F', hF'F⟩ := U.cf F.2 hG'F
    let G₀ : U.family := ⟨G', hG'm⟩
    let q' := singletonCFToken G₀
    refine ⟨⟨F', hF'm⟩, singleToken q', hF'F, ?_, q', rfl, hG'F',
      fun K hK ↦ Finset.mem_singleton.mp hK ▸ hG'F'⟩
    refine frame_singleToken_subset_upperApprox_iff.mpr
      ⟨⟨G₀, Or.inl rfl, hqG'⟩, fun K hK ↦ ⟨G₀, Or.inl rfl, ?_⟩⟩
    rcases frameOfCFApproxSpace_con_iff.mp q.mem_con with hEq | hSub
    · rw [hEq] at hK; rw [Finset.mem_singleton.mp hK]; exact hqG'
    · exact Subset.trans (hSub K hK) (lem_rsprop_4 U.toGASpace U.trans hqG')
  directed {F YG₁ YG₂} := by
    classical
    rintro ⟨q₁, hYG₁, h₁n, h₁s⟩ ⟨q₂, hYG₂, h₂n, h₂s⟩
    obtain rfl : YG₁ = singleToken q₁ := Subtype.ext hYG₁
    obtain rfl : YG₂ = singleToken q₂ := Subtype.ext hYG₂
    let fam : Finset U.family := insert q₁.node q₁.set ∪ insert q₂.node q₂.set
    have hSF : ((fam.biUnion Subtype.val : Finset U.carrier) : Set U.carrier) ⊆
        U.toGASpace.upperApprox (F.1 : Set U.carrier) := fun x hx ↦ by
      obtain ⟨K, hKf, hxK⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
      exact (Finset.mem_union.mp hKf).elim
        (fun h ↦ (Finset.mem_insert.mp h).elim (fun h' ↦ h₁n (h' ▸ hxK)) fun h' ↦ h₁s K h' hxK)
        (fun h ↦ (Finset.mem_insert.mp h).elim (fun h' ↦ h₂n (h' ▸ hxK)) fun h' ↦ h₂s K h' hxK)
    obtain ⟨Z, hZm, hSZ, hZF⟩ := U.cf F.2 hSF
    let Z₀ : U.family := ⟨Z, hZm⟩; let qZ := singletonCFToken Z₀
    have hKZ : ∀ K ∈ fam,
        (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (Z₀.1 : Set U.carrier) :=
      fun K hK x hx ↦ hSZ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨K, hK, hx⟩))
    refine ⟨singleToken qZ,
      frame_singleToken_subset_upperApprox_iff.mpr
        ⟨⟨Z₀, Or.inl rfl, hKZ _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩,
          fun K hK ↦ ⟨Z₀, Or.inl rfl,
            hKZ K (Finset.mem_union_left _ (Finset.mem_insert_of_mem hK))⟩⟩,
      frame_singleToken_subset_upperApprox_iff.mpr
        ⟨⟨Z₀, Or.inl rfl, hKZ _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))⟩,
          fun K hK ↦ ⟨Z₀, Or.inl rfl,
            hKZ K (Finset.mem_union_right _ (Finset.mem_insert_of_mem hK))⟩⟩,
      qZ, rfl, hZF, fun K hK ↦ Finset.mem_singleton.mp hK ▸ hZF⟩

theorem upsilonRel_def (U : CFApproxSpace.{u}) (F : U.family)
    (YG : (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)).family) :
    (upsilonRel U).rel F YG = (∃ q : FrameToken (frameOfCFApproxSpace U), YG.1 = {q} ∧
      (q.node.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) ∧
      ∀ K ∈ q.set, (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier)) := by
  unfold upsilonRel; rfl

theorem upsilonRel_rel_iff {U : CFApproxSpace.{u}} {F : U.family}
    {YG : (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)).family} :
    (upsilonRel U).rel F YG ↔ ∃ q : FrameToken (frameOfCFApproxSpace U), YG.1 = {q} ∧
      (q.node.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) ∧
      ∀ K ∈ q.set, (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) := by
  rw [upsilonRel_def]

@[simp, grind =]
theorem upsilonRel_singleToken_iff {U : CFApproxSpace.{u}} {F : U.family}
    {q : FrameToken (frameOfCFApproxSpace U)} :
    (upsilonRel U).rel F (singleToken q) ↔
      (q.node.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) ∧
        ∀ K ∈ q.set, (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) := by
  rw [upsilonRel_rel_iff]
  exact ⟨fun ⟨_, hq', hn, hs⟩ ↦ Finset.singleton_injective hq' ▸ ⟨hn, hs⟩,
    fun ⟨hn, hs⟩ ↦ ⟨q, rfl, hn, hs⟩⟩

/-- Lemma `lem-C-1`: `\Upsilon_U` is a CF-approximable relation from `U` to `E(C(U))`. -/
theorem lem_C_1 (U : CFApproxSpace.{u}) :
    ∃ Δ : CFApproxRel U (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)),
      ∀ (F : U.family) (YG : (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)).family),
        Δ.rel F YG ↔ ∃ q : FrameToken (frameOfCFApproxSpace U), YG.1 = {q} ∧
          (q.node.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) ∧
          ∀ K ∈ q.set, (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) :=
  ⟨upsilonRel U, fun _ _ ↦ upsilonRel_rel_iff⟩

/-- Counit/inverse CF-approximable relation `\Gamma_U : E(C(U)) → U`. -/
def gammaRel (U : CFApproxSpace.{u}) :
    CFApproxRel (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)) U where
  rel XF G := ∃ p : FrameToken (frameOfCFApproxSpace U), XF.1 = {p} ∧
    ((G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (p.node.1 : Set U.carrier) ∨
      ∃ K ∈ p.set, (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (K.1 : Set U.carrier))
  serial XF := by
    obtain ⟨p, rfl⟩ := singleToken_surjective XF
    obtain ⟨G, hGm, _, hGF⟩ := U.cf p.node.2 (K := ∅) fun _ hx ↦
      False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp hx))
    exact ⟨⟨G, hGm⟩, p, rfl, Or.inl hGF⟩
  upper_left {XF XF' G} hXX' := by
    rintro ⟨p, hXF, hG⟩; obtain rfl : XF = singleToken p := Subtype.ext hXF
    obtain ⟨p', rfl⟩ := singleToken_surjective XF'
    obtain ⟨hp'n, hp's⟩ := frame_singleToken_subset_upperApprox_iff.mp hXX'
    have hlift : ∀ {M : U.family}, (M = p.node ∨ M ∈ p.set) →
        (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (M.1 : Set U.carrier) →
        (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (p'.node.1 : Set U.carrier) ∨
          ∃ K ∈ p'.set, (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (K.1 : Set U.carrier) := by
      intro M hM hGM; obtain ⟨E, hEp', hME⟩ := hM.elim (fun h ↦ h ▸ hp'n) fun h ↦ hp's M h
      have hGE := Subset.trans hGM (lem_rsprop_4 U.toGASpace U.trans hME)
      exact hEp'.elim (fun h ↦ h ▸ Or.inl hGE) fun h ↦ Or.inr ⟨E, h, hGE⟩
    exact ⟨p', rfl, hG.elim (hlift (Or.inl rfl)) fun ⟨M, hMp, hGM⟩ ↦ hlift (Or.inr hMp) hGM⟩
  upper_right {XF G G'} := by
    rintro ⟨p, hXF, hG⟩ hG'G; exact ⟨p, hXF, hG.elim
      (fun h ↦ Or.inl (Subset.trans hG'G (lem_rsprop_4 U.toGASpace U.trans h)))
      fun ⟨K, hKp, hGK⟩ ↦
        Or.inr ⟨K, hKp, Subset.trans hG'G (lem_rsprop_4 U.toGASpace U.trans hGK)⟩⟩
  interp {XF G} := by
    rintro ⟨p, hXF, hG⟩; obtain rfl : XF = singleToken p := Subtype.ext hXF
    obtain ⟨K, hKp, hGK⟩ : ∃ K : U.family, (K = p.node ∨ K ∈ p.set) ∧
        (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (K.1 : Set U.carrier) :=
      hG.elim (fun h ↦ ⟨p.node, Or.inl rfl, h⟩) fun ⟨K, hK, hGK⟩ ↦ ⟨K, Or.inr hK, hGK⟩
    obtain ⟨K', hK'm, hGK', hK'K⟩ := U.cf K.2 hGK
    obtain ⟨G', hG'm, hGG', hG'K'⟩ := U.cf hK'm hGK'
    let p' := singletonCFToken (⟨K', hK'm⟩ : U.family)
    exact ⟨singleToken p', ⟨G', hG'm⟩, frame_singleToken_subset_upperApprox_iff.mpr
      ⟨⟨K, hKp, hK'K⟩, fun M hM ↦ ⟨K, hKp, Finset.mem_singleton.mp hM ▸ hK'K⟩⟩,
      hGG', p', rfl, Or.inl hG'K'⟩
  directed {XF G₁ G₂} := by
    classical
    rintro ⟨p, hXF₁, hG₁⟩ ⟨p', hXF₂, hG₂⟩
    obtain rfl : XF = singleToken p := Subtype.ext hXF₁
    obtain rfl : p = p' := singleToken_injective (Subtype.ext hXF₂)
    have hGp : ∀ {G : U.family},
        ((G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (p.node.1 : Set U.carrier) ∨
          ∃ K ∈ p.set,
            (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (K.1 : Set U.carrier)) →
        (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (p.node.1 : Set U.carrier) := fun hG ↦
      hG.elim (fun h ↦ h) fun ⟨K, hKp, hGK⟩ ↦
        frameToken_subset_upperApprox_of_mem p (Or.inr hKp) hGK
    have hU : ((G₁.1 ∪ G₂.1 : Finset U.carrier) : Set U.carrier) ⊆
        U.toGASpace.upperApprox (p.node.1 : Set U.carrier) := fun x hx ↦
      (Finset.mem_union.mp (Finset.mem_coe.mp hx)).elim (fun h ↦ hGp hG₁ h) (fun h ↦ hGp hG₂ h)
    obtain ⟨H, hHm, hUH, hHp⟩ := U.cf p.node.2 hU
    exact ⟨⟨H, hHm⟩, fun x hx ↦ hUH (Finset.mem_coe.mpr (Finset.mem_union_left _ hx)),
      fun x hx ↦ hUH (Finset.mem_coe.mpr (Finset.mem_union_right _ hx)), p, rfl, Or.inl hHp⟩

theorem gammaRel_def (U : CFApproxSpace.{u})
    (XF : (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)).family) (G : U.family) :
    (gammaRel U).rel XF G = (∃ p : FrameToken (frameOfCFApproxSpace U), XF.1 = {p} ∧
      ((G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (p.node.1 : Set U.carrier) ∨
        ∃ K ∈ p.set,
          (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (K.1 : Set U.carrier))) := by
  unfold gammaRel; rfl

theorem gammaRel_rel_iff {U : CFApproxSpace.{u}}
    {XF : (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)).family} {G : U.family} :
    (gammaRel U).rel XF G ↔ ∃ p : FrameToken (frameOfCFApproxSpace U), XF.1 = {p} ∧
      ((G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (p.node.1 : Set U.carrier) ∨
        ∃ K ∈ p.set, (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (K.1 : Set U.carrier)) := by
  rw [gammaRel_def]

@[simp, grind =]
theorem gammaRel_singleToken_iff {U : CFApproxSpace.{u}}
    {p : FrameToken (frameOfCFApproxSpace U)} {G : U.family} :
    (gammaRel U).rel (singleToken p) G ↔
      (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (p.node.1 : Set U.carrier) ∨
        ∃ K ∈ p.set, (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (K.1 : Set U.carrier) := by
  rw [gammaRel_rel_iff]
  exact ⟨fun ⟨_, hp', h⟩ ↦ Finset.singleton_injective hp' ▸ h, fun h ↦ ⟨p, rfl, h⟩⟩

/-- Lemma `lem-C-2`: `\Gamma_U` is a CF-approximable relation from `E(C(U))` to `U`. -/
theorem lem_C_2 (U : CFApproxSpace.{u}) :
    ∃ Δ : CFApproxRel (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)) U,
      ∀ (XF : (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)).family) (G : U.family),
        Δ.rel XF G ↔ ∃ p : FrameToken (frameOfCFApproxSpace U), XF.1 = {p} ∧
          ((G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (p.node.1 : Set U.carrier) ∨
            ∃ K ∈ p.set,
              (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (K.1 : Set U.carrier)) :=
  ⟨gammaRel U, fun _ _ ↦ gammaRel_rel_iff⟩

/-- Lemma `lem-C-3`: `\Upsilon_U \circ \Gamma_U = \Id_U`. -/
theorem lem_C_3 (U : CFApproxSpace.{u}) :
    (upsilonRel U).comp (gammaRel U) = CFApproxRel.id U := by
  apply CFApproxRel.ext_rel; intro F G
  rw [CFApproxRel.comp_rel_iff, CFApproxRel.id_rel_iff]
  constructor
  · rintro ⟨YG, hUp, hGam⟩
    obtain ⟨q, rfl⟩ := singleToken_surjective YG
    obtain ⟨hqn, hqs⟩ := upsilonRel_singleToken_iff.mp hUp
    rcases gammaRel_singleToken_iff.mp hGam with hG | ⟨K, hKq, hGK⟩
    · exact Subset.trans hG (lem_rsprop_4 U.toGASpace U.trans hqn)
    · exact Subset.trans hGK (lem_rsprop_4 U.toGASpace U.trans (hqs K hKq))
  · intro hGF
    obtain ⟨Ghat, hGm, hGGhat, hGhatF⟩ := U.cf F.2 hGF
    let q := singletonCFToken (⟨Ghat, hGm⟩ : U.family)
    exact ⟨singleToken q,
      upsilonRel_singleToken_iff.mpr ⟨hGhatF, fun K hK ↦ Finset.mem_singleton.mp hK ▸ hGhatF⟩,
      gammaRel_singleToken_iff.mpr (Or.inl hGGhat)⟩

/-- Lemma `lem-C-4`: `\Gamma_U \circ \Upsilon_U = \Id_{E(C(U))}`. -/
theorem lem_C_4 (U : CFApproxSpace.{u}) :
    (gammaRel U).comp (upsilonRel U) =
      CFApproxRel.id (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U)) := by
  apply CFApproxRel.ext_rel; intro XF YG
  obtain ⟨p, rfl⟩ := singleToken_surjective XF; obtain ⟨q, rfl⟩ := singleToken_surjective YG
  rw [CFApproxRel.comp_rel_iff, CFApproxRel.id_rel_iff, frame_singleToken_subset_upperApprox_iff]
  constructor
  · rintro ⟨L, hGam, hUp⟩
    obtain ⟨hqn, hqs⟩ := upsilonRel_singleToken_iff.mp hUp
    have hfin : ∀ {E}, (E = p.node ∨ E ∈ p.set) →
        (L.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (E.1 : Set U.carrier) →
        (∃ E', (E' = p.node ∨ E' ∈ p.set) ∧
            (q.node.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (E'.1 : Set U.carrier)) ∧
          ∀ M ∈ q.set, ∃ E', (E' = p.node ∨ E' ∈ p.set) ∧
            (M.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (E'.1 : Set U.carrier) := fun hE hL ↦
      ⟨⟨_, hE, Subset.trans hqn (lem_rsprop_4 U.toGASpace U.trans hL)⟩,
        fun M hM ↦ ⟨_, hE, Subset.trans (hqs M hM) (lem_rsprop_4 U.toGASpace U.trans hL)⟩⟩
    exact (gammaRel_singleToken_iff.mp hGam).elim
      (fun hL ↦ hfin (Or.inl rfl) hL) (fun ⟨K, hKp, hLK⟩ ↦ hfin (Or.inr hKp) hLK)
  · rintro ⟨hqn, hqs⟩
    have hid : (CFApproxRel.id (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace U))).rel
        (singleToken p) (singleToken q) :=
      CFApproxRel.id_rel_iff.mpr (frame_singleToken_subset_upperApprox_iff.mpr ⟨hqn, hqs⟩)
    obtain ⟨ZF, ZF', hZp, hqZ', hZZ'⟩ := (CFApproxRel.id _).interp hid
    have hqZ := Subset.trans hqZ'
      (lem_rsprop_4 _ (cfApproxSpaceOfInfoFrame _).trans (CFApproxRel.id_rel_iff.mp hZZ'))
    obtain ⟨r, rfl⟩ := singleToken_surjective ZF
    obtain ⟨⟨E, hEp, hrE⟩, _⟩ := frame_singleToken_subset_upperApprox_iff.mp hZp
    obtain ⟨⟨E₁, hE₁r, hqnE₁⟩, hqsE₁⟩ := frame_singleToken_subset_upperApprox_iff.mp hqZ
    exact ⟨r.node,
      gammaRel_singleToken_iff.mpr (hEp.elim (fun h ↦ h ▸ Or.inl hrE) fun h ↦ Or.inr ⟨E, h, hrE⟩),
      upsilonRel_singleToken_iff.mpr ⟨frameToken_subset_upperApprox_of_mem r hE₁r hqnE₁,
        fun M hM ↦ let ⟨_, hE₂r, hME₂⟩ := hqsE₁ M hM
          frameToken_subset_upperApprox_of_mem r hE₂r hME₂⟩⟩

/-- Lemma `lem-natrdelt`: naturality of `\delta_U = \Upsilon_U`. -/
theorem lem_natrdelt {U V : CFA.{u}} (Δ : U ⟶ V) :
    (upsilonRel U.obj).comp (EEE.map (CCC_inf.map Δ)) = Δ.comp (upsilonRel V.obj) := by
  classical
  apply CFApproxRel.ext_rel; intro F YG
  let YG' : (cfApproxSpaceOfInfoFrame (frameOfCFApproxSpace V.obj)).family := YG
  change ((upsilonRel U.obj).comp (cfApproxRelOfAppMap (appMapOfCFApproxRel Δ))).rel F YG' ↔
    (Δ.comp (upsilonRel V.obj)).rel F YG'
  rw [CFApproxRel.comp_rel_iff, CFApproxRel.comp_rel_iff]
  obtain ⟨q', rfl⟩ := singleToken_surjective YG'
  constructor
  · rintro ⟨ZF, hUp, hMap⟩
    obtain ⟨q, rfl⟩ := singleToken_surjective ZF
    obtain ⟨hqn, hqs⟩ := upsilonRel_singleToken_iff.mp hUp
    obtain ⟨hDq'n, hDq's⟩ := cfApproxRelOfAppMap_singleToken_iff.mp hMap
    have hrelK : ∀ {K' : V.obj.family}, (appMapOfCFApproxRel Δ).rel q.node q.set K' →
        Δ.rel F K' := fun hK' ↦ by
      obtain ⟨_, L, hLq, hLK'⟩ := appMapOfCFApproxRel_rel_iff.mp hK'
      exact Δ.upper_left (hLq.elim (fun h ↦ h ▸ hqn) fun h ↦ hqs L h) hLK'
    obtain ⟨M₀, hM₀sub, hFM₀⟩ := cfApproxRel_directed_finset' Δ F (q'.set : Finset V.obj.family)
      fun K' hK' ↦ hrelK (hDq's K' hK')
    obtain ⟨M', hq'n, hM₀M', hFM'⟩ := Δ.directed (hrelK hDq'n) hFM₀
    exact ⟨M', hFM', upsilonRel_singleToken_iff.mpr ⟨hq'n, fun K' hK' ↦
      Subset.trans (hM₀sub K' hK') (lem_rsprop_4 V.obj.toGASpace V.obj.trans hM₀M')⟩⟩
  · rintro ⟨M', hFM', hUp'⟩
    obtain ⟨hq'n, hq's⟩ := upsilonRel_singleToken_iff.mp hUp'
    let pF := singletonCFToken F
    have hMapF : (cfApproxRelOfAppMap (appMapOfCFApproxRel Δ)).rel
        (singleToken pF) (singleToken q') :=
      cfApproxRelOfAppMap_singleToken_iff.mpr
        ⟨appMapOfCFApproxRel_rel_iff.mpr ⟨Or.inl rfl, F, Or.inl rfl, Δ.upper_right hFM' hq'n⟩,
          fun K' hK' ↦ appMapOfCFApproxRel_rel_iff.mpr
            ⟨Or.inl rfl, F, Or.inl rfl, Δ.upper_right hFM' (hq's K' hK')⟩⟩
    obtain ⟨ZF, YG', hZF, hYG', hZFYG'⟩ :=
      (cfApproxRelOfAppMap (appMapOfCFApproxRel Δ)).interp hMapF
    obtain ⟨q, rfl⟩ := singleToken_surjective ZF
    obtain ⟨⟨E₁, hE₁, hqnE₁⟩, hqsE₁⟩ := frame_singleToken_subset_upperApprox_iff.mp hZF
    have hEqF : ∀ {E : U.obj.family}, E = pF.node ∨ E ∈ pF.set → E = F :=
      fun hE ↦ hE.elim (fun h ↦ h) Finset.mem_singleton.mp
    exact ⟨singleToken q, upsilonRel_singleToken_iff.mpr ⟨hEqF hE₁ ▸ hqnE₁,
        fun K hK ↦ let ⟨_, hE₂, hKE₂⟩ := hqsE₁ K hK; hEqF hE₂ ▸ hKE₂⟩,
      (cfApproxRelOfAppMap (appMapOfCFApproxRel Δ)).upper_right hZFYG' hYG'⟩

/-- Proposition `pn-deltaiso`: `\delta : \ID_{\CFA} \cong \EEE \circ \CCC` is a natural
isomorphism. -/
def deltaNatIso : 𝟭 CFA.{u} ≅ CCC_inf ⋙ EEE :=
  NatIso.ofComponents
    (fun U ↦ CFApproxSpaceCat.isoMk (upsilonRel U.obj) (gammaRel U.obj)
      (lem_C_3 U.obj) (lem_C_4 U.obj))
    fun Δ ↦ (lem_natrdelt Δ).symm

@[simp] theorem deltaNatIso_hom_app (U : CFA.{u}) :
    deltaNatIso.hom.app U = upsilonRel U.obj := by unfold deltaNatIso; rfl
@[simp] theorem deltaNatIso_inv_app (U : CFA.{u}) :
    deltaNatIso.inv.app U = gammaRel U.obj := by unfold deltaNatIso; rfl

/-- Proposition `pn-deltaiso` (existence formulation). -/
theorem pn_deltaiso : Nonempty (𝟭 CFA.{u} ≅ CCC_inf ⋙ EEE) := ⟨deltaNatIso⟩

/-! ### Unit and Counit Approximable Mappings -/

/-- Unit approximable mapping `Q_A : A → C(E(A))`. -/
def qRel (A : InfoFrame.{u}) :
    ApproximableMap A (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)) where
  rel i X F :=
    X ∈ A.con i ∧ ∃ q : FrameToken A, F.1 = {q} ∧ A.entails i X q.node ∧ A.entailsFin i X q.set
  rel_con h := h.1
  entails_right := by
    rintro i X K YF E ⟨hX, r₀, hK, hr₀n, hr₀s⟩ hXY hYb
    obtain ⟨q, rfl⟩ := singleToken_surjective E
    obtain ⟨_, C, hC, hqC⟩ := frameOfCFApproxSpace_entails_iff.mp hYb
    obtain ⟨r, hrC, hrn, hrs⟩ : ∃ r : FrameToken A, C = singleToken r ∧
        A.entails i X r.node ∧ A.entailsFin i X r.set := by
      rcases hC with rfl | hCYF
      · exact ⟨r₀, Subtype.ext hK, hr₀n, hr₀s⟩
      · obtain ⟨_, r, hCr, hrn, hrs⟩ := hXY C hCYF; exact ⟨r, Subtype.ext hCr, hrn, hrs⟩
    rw [hrC] at hqC; obtain ⟨hqn, hqs⟩ := singleToken_subset_upperApprox_iff.mp hqC
    exact ⟨hX, q, rfl, infoFrame_entails_of_token hX hrn hrs hqn,
      fun d hd ↦ infoFrame_entails_of_token hX hrn hrs (hqs d hd)⟩
  subset_left := by
    rintro i X X' F hX' hsub ⟨hX, q, hF, hqn, hqs⟩
    exact ⟨hX', q, hF, A.weakening hX hX' hsub hqn, fun d hd ↦ A.weakening hX hX' hsub (hqs d hd)⟩
  entails_left := by
    rintro i X X' F hX _ hXX' ⟨_, q, hF, hqn, hqs⟩
    exact ⟨hX, q, hF, A.cut hX hXX' hqn, fun d hd ↦ A.cut hX hXX' (hqs d hd)⟩
  acc_left := by
    rintro i j X F hij ⟨hX, q, hF, hqn, hqs⟩
    exact ⟨A.con_transfer hij hX, q, hF, A.entails_transfer hij hX hqn,
      fun d hd ↦ A.entails_transfer hij hX (hqs d hd)⟩
  interp := by
    classical
    intro i X ZF hX hZF
    let S : Finset A.carrier :=
      ZF.biUnion fun F ↦ let q := frameTokenOfSingleton A F; insert q.node q.set
    have hXS : ∀ b ∈ S, A.entails i X b := fun b hb ↦ by
      obtain ⟨F, hFZ, hbF⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨_, q, hFq, hqn, hqs⟩ := hZF F hFZ
      rw [Finset.singleton_injective ((frameTokenOfSingleton_spec A F).symm.trans hFq)] at hbF
      exact (Finset.mem_insert.mp hbF).elim (fun h ↦ h ▸ hqn) fun h ↦ hqs b h
    obtain ⟨c, U, hUc, hXc, hXU, hUS⟩ := A.interpolation hX hXS
    obtain ⟨e, V, hVe, hce, hcV, hVS⟩ := A.interpolation hUc hUS
    let pV : FrameToken A := ⟨V, e, hVe⟩; let FV := singleToken pV
    refine ⟨c, FV, U, hUc, {FV}, frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl), hXc, hXU,
      ⟨hUc, pV, rfl, hce, hcV⟩,
      fun G hG ↦ Finset.mem_singleton.mp hG ▸ ⟨hUc, pV, rfl, hce, hcV⟩, fun F hF ↦ ?_⟩
    obtain ⟨q, hFq⟩ := singleToken_surjective F; rw [← hFq]
    refine frameOfCFApproxSpace_entails_iff.mpr ⟨Or.inl rfl, FV, Or.inl rfl,
      singleToken_subset_upperApprox_iff.mpr ⟨hVS _ (Finset.mem_biUnion.mpr ⟨F, hF, by
        rw [← hFq, frameTokenOfSingleton_singleToken]; exact Finset.mem_insert_self _ _⟩),
      fun d hd ↦ hVS _ (Finset.mem_biUnion.mpr ⟨F, hF, by
        rw [← hFq, frameTokenOfSingleton_singleToken]; exact Finset.mem_insert_of_mem hd⟩)⟩⟩

theorem qRel_def (A : InfoFrame.{u}) (i : A.carrier) (X : Finset A.carrier)
    (F : (cfApproxSpaceOfInfoFrame A).family) :
    (qRel A).rel i X F = (X ∈ A.con i ∧ ∃ q : FrameToken A, F.1 = {q} ∧
      A.entails i X q.node ∧ A.entailsFin i X q.set) := by unfold qRel; rfl

theorem qRel_rel_iff {A : InfoFrame.{u}} {i : A.carrier} {X : Finset A.carrier}
    {F : (cfApproxSpaceOfInfoFrame A).family} :
    (qRel A).rel i X F ↔ X ∈ A.con i ∧ ∃ q : FrameToken A, F.1 = {q} ∧
      A.entails i X q.node ∧ A.entailsFin i X q.set := by rw [qRel_def]

@[simp, grind =]
theorem qRel_singleToken_iff {A : InfoFrame.{u}} {i : A.carrier} {X : Finset A.carrier}
    {q : FrameToken A} :
    (qRel A).rel i X (singleToken q) ↔
      X ∈ A.con i ∧ A.entails i X q.node ∧ A.entailsFin i X q.set := by
  rw [qRel_rel_iff]
  exact ⟨fun ⟨hX, _, hq', hn, hs⟩ ↦ Finset.singleton_injective hq' ▸ ⟨hX, hn, hs⟩,
    fun ⟨hX, hn, hs⟩ ↦ ⟨hX, q, rfl, hn, hs⟩⟩

/-- Lemma `lem-propPQ-1`: `Q_A : A → C(E(A))` respects truth elements. -/
theorem lem_propPQ_1 (A : InfoFrame.{u}) : (qRel A).RespectsTruthElements :=
  (qRel A).respectsTruthElements_of_truth

/-- Counit/inverse approximable mapping `P_A : C(E(A)) → A`. -/
def pRel (A : InfoFrame.{u}) :
    ApproximableMap (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)) A where
  rel F XF a :=
    XF ∈ (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)).con F ∧
      ((∃ p : FrameToken A, F.1 = {p} ∧ A.entails p.node p.set a) ∨
        ∃ G ∈ XF, ∃ q : FrameToken A, G.1 = {q} ∧ A.entails q.node q.set a)
  rel_con h := h.1
  entails_right := by
    classical
    rintro F XF k Y b ⟨hXF, hk⟩ hXY hYkb
    obtain ⟨p, rfl⟩ := singleToken_surjective F
    have hnorm : ∀ {c : A.carrier},
        ((∃ p₀ : FrameToken A, (singleToken p).1 = {p₀} ∧ A.entails p₀.node p₀.set c) ∨
          ∃ G ∈ XF, ∃ q : FrameToken A, G.1 = {q} ∧ A.entails q.node q.set c) →
        A.entails p.node p.set c := fun h ↦ pRel_entails_of_mem_con hXF
      (h.elim (fun ⟨p₀, hp₀, hpc⟩ ↦ Or.inl (Finset.singleton_injective hp₀ ▸ hpc)) Or.inr)
    have hkcon : ({k} : Finset A.carrier) ∈ A.con p.node :=
      A.soundness p.mem_con fun _ hx ↦ Finset.mem_singleton.mp hx ▸ hnorm hk
    exact ⟨hXF, Or.inl ⟨p, rfl, A.cut p.mem_con (fun d hd ↦ hnorm (hXY d hd).2)
      (A.entails_transfer hkcon (A.entails_con hYkb) hYkb)⟩⟩
  subset_left := by
    rintro F XF XF' a hXF' hsub ⟨_, h⟩
    exact ⟨hXF', h.elim Or.inl fun ⟨G, hG, q, hGq, hqa⟩ ↦ Or.inr ⟨G, hsub hG, q, hGq, hqa⟩⟩
  entails_left := by
    rintro F XF XF' a hXF _ hXX' ⟨_, h⟩; refine ⟨hXF, ?_⟩
    rcases h with h | ⟨G, hG, q, hGq, hqa⟩
    · exact Or.inl h
    · obtain ⟨_, E, hEF, hGE⟩ := frameOfCFApproxSpace_entails_iff.mp (hXX' G hG)
      obtain ⟨r, rfl⟩ := singleToken_surjective E; obtain rfl : G = singleToken q := Subtype.ext hGq
      obtain ⟨hrn, hrs⟩ := singleToken_subset_upperApprox_iff.mp hGE
      have hra := infoFrame_entails_of_token r.mem_con hrn hrs hqa
      exact hEF.elim (fun h ↦ Or.inl ⟨r, congrArg Subtype.val h.symm, hra⟩)
        fun h ↦ Or.inr ⟨singleToken r, h, r, rfl, hra⟩
  acc_left := by
    rintro F F' XF a hFF' ⟨hXF, h⟩
    refine ⟨(frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)).con_transfer hFF' hXF, ?_⟩
    rcases h with ⟨p₀, hFp₀, hpa⟩ | h
    · obtain ⟨p, rfl⟩ := singleToken_surjective F
      obtain rfl := Finset.singleton_injective hFp₀
      obtain ⟨p', rfl⟩ := singleToken_surjective F'
      rcases frameOfCFApproxSpace_con_iff.mp hFF' with hEq | hSub
      · obtain rfl := singleToken_injective (Finset.mem_singleton.mp
          (hEq ▸ Finset.mem_singleton_self (singleToken p)))
        exact Or.inl ⟨p, rfl, hpa⟩
      · obtain ⟨hp'n, hp's⟩ := singleToken_subset_upperApprox_iff.mp
          (hSub (singleToken p) (Finset.mem_singleton_self _))
        exact Or.inl ⟨p', rfl, infoFrame_entails_of_token p'.mem_con hp'n hp's hpa⟩
    · exact Or.inr h
  interp := by
    intro F XF K hXF hK; obtain ⟨p, rfl⟩ := singleToken_surjective F
    have hpK : ∀ k ∈ K, A.entails p.node p.set k := fun k hk ↦ pRel_entails_of_mem_con hXF
      ((hK k hk).2.elim (fun ⟨p₀, hp₀, hpk⟩ ↦ Or.inl (Finset.singleton_injective hp₀ ▸ hpk)) Or.inr)
    obtain ⟨b, Y, hYb, hpb, hpY, hYK⟩ := A.interpolation p.mem_con hpK
    obtain ⟨e, U, hUe, hbe, hbU, hUK⟩ := A.interpolation hYb hYK
    let q : FrameToken A := ⟨Y, b, hYb⟩; let G := singleToken q
    have hG_ent : (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)).entails
        (singleToken p) XF G := frameOfCFApproxSpace_entails_iff.mpr
      ⟨hXF, singleToken p, Or.inl rfl, singleToken_subset_upperApprox_iff.mpr ⟨hpb, hpY⟩⟩
    exact ⟨G, e, {G}, frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl), U, hUe, hG_ent,
      fun G' hG' ↦ Finset.mem_singleton.mp hG' ▸ hG_ent,
      ⟨frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl), Or.inl ⟨q, rfl, hbe⟩⟩,
      fun u hu ↦ ⟨frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl), Or.inl ⟨q, rfl, hbU u hu⟩⟩, hUK⟩

theorem pRel_def (A : InfoFrame.{u}) (F : (cfApproxSpaceOfInfoFrame A).family)
    (XF : Finset (cfApproxSpaceOfInfoFrame A).family) (a : A.carrier) :
    (pRel A).rel F XF a = (XF ∈ (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)).con F ∧
      ((∃ p : FrameToken A, F.1 = {p} ∧ A.entails p.node p.set a) ∨
        ∃ G ∈ XF, ∃ q : FrameToken A, G.1 = {q} ∧ A.entails q.node q.set a)) := by
  unfold pRel; rfl

theorem pRel_rel_iff {A : InfoFrame.{u}} {F : (cfApproxSpaceOfInfoFrame A).family}
    {XF : Finset (cfApproxSpaceOfInfoFrame A).family} {a : A.carrier} :
    (pRel A).rel F XF a ↔ XF ∈ (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)).con F ∧
      ((∃ p : FrameToken A, F.1 = {p} ∧ A.entails p.node p.set a) ∨
        ∃ G ∈ XF, ∃ q : FrameToken A, G.1 = {q} ∧ A.entails q.node q.set a) := by rw [pRel_def]

@[simp, grind =]
theorem pRel_singleToken_iff {A : InfoFrame.{u}} {p : FrameToken A}
    {XF : Finset (cfApproxSpaceOfInfoFrame A).family} {a : A.carrier} :
    (pRel A).rel (singleToken p) XF a ↔
      XF ∈ (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)).con (singleToken p) ∧
        (A.entails p.node p.set a ∨
          ∃ G ∈ XF, ∃ q : FrameToken A, G.1 = {q} ∧ A.entails q.node q.set a) := by
  rw [pRel_rel_iff]
  exact ⟨fun ⟨hXF, h⟩ ↦ ⟨hXF, h.elim (fun ⟨_, hp', hpa⟩ ↦
      Or.inl (Finset.singleton_injective hp' ▸ hpa)) Or.inr⟩,
    fun ⟨hXF, h⟩ ↦ ⟨hXF, h.elim (fun hpa ↦ Or.inl ⟨p, rfl, hpa⟩) Or.inr⟩⟩

/-- Lemma `lem-propPQ-2`: `P_A : C(E(A)) → A` respects truth elements. -/
theorem lem_propPQ_2 (A : InfoFrame.{u}) : (pRel A).RespectsTruthElements :=
  (pRel A).respectsTruthElements_of_truth

/-- Lemma `lem-propPQ-3`: `Q_A \circ P_A = \Id_A`. -/
theorem lem_propPQ_3 (A : InfoFrame.{u}) : (qRel A).comp (pRel A) = ApproximableMap.id A := by
  apply ApproximableMap.ext_rel; intro i X b
  rw [ApproximableMap.comp_rel_iff, ApproximableMap.id_rel_iff]
  constructor
  · rintro ⟨F, YF, _, hQF, hQYF, hPb⟩
    rcases pRel_rel_iff.mp hPb with ⟨_, ⟨p, hFp, hpb⟩ | ⟨G, hG, q, hGq, hqb⟩⟩
    · obtain rfl : F = singleToken p := Subtype.ext hFp
      obtain ⟨hX, hpn, hps⟩ := qRel_singleToken_iff.mp hQF
      exact infoFrame_entails_of_token hX hpn hps hpb
    · obtain rfl : G = singleToken q := Subtype.ext hGq
      obtain ⟨hX, hqn, hqs⟩ := qRel_singleToken_iff.mp (hQYF (singleToken q) hG)
      exact infoFrame_entails_of_token hX hqn hqs hqb
  · intro hXb; have hX := A.entails_con hXb
    obtain ⟨e, V, hVe, hXe, hXV, heb⟩ := A.interpolation hX (Y := {b}) fun _ hy ↦
      Finset.mem_singleton.mp hy ▸ hXb
    let F := singleToken ⟨V, e, hVe⟩
    exact ⟨F, {F}, frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl),
      qRel_singleToken_iff.mpr ⟨hX, hXe, hXV⟩,
      fun G hG ↦ Finset.mem_singleton.mp hG ▸ qRel_singleToken_iff.mpr ⟨hX, hXe, hXV⟩,
      pRel_singleToken_iff.mpr ⟨frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl),
        Or.inl (heb b (Finset.mem_singleton_self b))⟩⟩

/-- Lemma `lem-propPQ-4`: `P_A \circ Q_A = \Id_{C(E(A))}`. -/
theorem lem_propPQ_4 (A : InfoFrame.{u}) :
    (pRel A).comp (qRel A) =
      ApproximableMap.id (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)) := by
  classical
  apply ApproximableMap.ext_rel; intro F XF G
  rw [ApproximableMap.comp_rel_iff, ApproximableMap.id_rel_iff]
  have h_ent : (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)).entails F XF G ↔ _ :=
    frameOfCFApproxSpace_entails_iff
  rw [h_ent]
  let F' : (cfApproxSpaceOfInfoFrame A).family := F
  let G' : (cfApproxSpaceOfInfoFrame A).family := G
  obtain ⟨p, hp⟩ := singleToken_surjective F'; obtain ⟨q, hq⟩ := singleToken_surjective G'
  have hFp' : F' = singleToken p := hp.symm; have hGq' : G' = singleToken q := hq.symm
  constructor
  · rintro ⟨e, Z, hZe, hPe, hPZ, hQq⟩
    change (pRel A).rel F' XF e at hPe; rw [hFp'] at hPe
    obtain ⟨hXF, he⟩ := pRel_singleToken_iff.mp hPe
    have hpe : A.entails p.node p.set e := pRel_entails_of_mem_con hXF he
    have hpZ : A.entailsFin p.node p.set Z := fun d hd ↦ by
      have hd' := hPZ d hd; change (pRel A).rel F' XF d at hd'; rw [hFp'] at hd'
      exact pRel_entails_of_mem_con hXF (pRel_singleToken_iff.mp hd').2
    change (qRel A).rel e Z G' at hQq; rw [hGq'] at hQq
    obtain ⟨_, hqn, hqs⟩ := qRel_singleToken_iff.mp hQq
    let r : FrameToken A := ⟨Z, e, hZe⟩
    refine ⟨?_, F, Or.inl rfl, ?_⟩
    · change XF = {F'} ∨ ∀ H ∈ XF,
          (H.1 : Set (cfApproxSpaceOfInfoFrame A).carrier) ⊆
            (cfApproxSpaceOfInfoFrame A).toGASpace.upperApprox (F'.1 : Set _)
      rw [hFp']; exact frameOfCFApproxSpace_con_iff.mp hXF
    · change ((G'.1 : Set (cfApproxSpaceOfInfoFrame A).carrier) ⊆
          (cfApproxSpaceOfInfoFrame A).toGASpace.upperApprox (F'.1 : Set _))
      rw [hGq', hFp']
      exact singleToken_subset_upperApprox_iff.mpr
        ⟨infoFrame_entails_of_token (q := r) p.mem_con hpe hpZ hqn,
          fun d hd ↦ infoFrame_entails_of_token (q := r) p.mem_con hpe hpZ (hqs d hd)⟩
  · rintro ⟨hXF', E, hEp, hqE⟩
    have hXF : XF ∈ (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)).con (singleToken p) := by
      change XF ∈ (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A)).con F' at hXF'
      rw [hFp'] at hXF'; exact frameOfCFApproxSpace_con_iff.mpr hXF'
    let E' : (cfApproxSpaceOfInfoFrame A).family := E
    obtain ⟨r, hr⟩ := singleToken_surjective E'; have hEr' : E' = singleToken r := hr.symm
    change ((G'.1 : Set _) ⊆ (cfApproxSpaceOfInfoFrame A).toGASpace.upperApprox (E'.1 : Set _))
      at hqE
    rw [hGq', hEr'] at hqE; obtain ⟨hrn, hrs⟩ := singleToken_subset_upperApprox_iff.mp hqE
    have hrS : ∀ b ∈ insert q.node q.set, A.entails r.node r.set b := fun b hb ↦
      (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ hrn) (fun h ↦ hrs b h)
    obtain ⟨k, V, hVk, hrk, hrV, hkS⟩ := A.interpolation r.mem_con hrS
    have hPd : ∀ {d : A.carrier}, A.entails r.node r.set d →
        (pRel A).rel F XF d := fun {d} hrd ↦ by
      change (pRel A).rel F' XF d; rw [hFp']; refine pRel_singleToken_iff.mpr ⟨hXF, ?_⟩
      rcases hEp with hEF | hEXF
      · have hEF' : E' = F' := hEF
        exact Or.inl (singleToken_injective (hr.trans hEF' |>.trans hp.symm) ▸ hrd)
      · exact Or.inr ⟨E, hEXF, r, congrArg Subtype.val hEr', hrd⟩
    refine ⟨k, V, hVk, hPd hrk, fun d hd ↦ hPd (hrV d hd), ?_⟩
    change (qRel A).rel k V G'; rw [hGq']
    exact qRel_singleToken_iff.mpr ⟨hVk, hkS q.node (Finset.mem_insert_self _ _),
      fun d hd ↦ hkS d (Finset.mem_insert_of_mem hd)⟩

/-- Lemma `lem-natrgam`: naturality of `\gamma_A = Q_A`. -/
theorem lem_natrgam {A B : INF.{u}} (H : A ⟶ B) :
    (qRel A.obj).comp (CCC_inf.map (EEE.map H)) = H.comp (qRel B.obj) := by
  classical
  apply ApproximableMap.ext_rel; intro i X G
  let G' : (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame B.obj)).carrier := G
  change ((qRel A.obj).comp (appMapOfCFApproxRel (cfApproxRelOfAppMap H))).rel i X G' ↔
    (H.comp (qRel B.obj)).rel i X G'
  rw [ApproximableMap.comp_rel_iff, ApproximableMap.comp_rel_iff]
  let G'' : (cfApproxSpaceOfInfoFrame B.obj).family := G'
  obtain ⟨q, hq⟩ := singleToken_surjective G''; have hGq'' : G'' = singleToken q := hq.symm
  constructor
  · rintro ⟨F, VF, _, hQF, hQVF, hMap⟩
    obtain ⟨_, E, hEF, hEq⟩ := appMapOfCFApproxRel_rel_iff.mp hMap
    obtain ⟨r, rfl⟩ := singleToken_surjective E
    obtain ⟨hX, hrn, hrs⟩ := qRel_singleToken_iff.mp
      (hEF.elim (fun h ↦ h ▸ hQF) fun h ↦ hQVF (singleToken r) h)
    change (cfApproxRelOfAppMap H).rel (singleToken r) G'' at hEq; rw [hGq''] at hEq
    obtain ⟨hHqn, hHqs⟩ := cfApproxRelOfAppMap_singleToken_iff.mp hEq
    have hHF : H.relFin i X (insert q.node q.set) := fun b hb ↦
      (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ lem_amstrong3 H hX r.mem_con hrn hrs hHqn)
        (fun h ↦ lem_amstrong3 H hX r.mem_con hrn hrs (hHqs b h))
    obtain ⟨e, W, hWe, hHe, hHW, hWq⟩ := (pn_amint H).2 hX hHF
    refine ⟨e, W, hWe, hHe, hHW, ?_⟩
    change (qRel B.obj).rel e W G''; rw [hGq'']
    exact qRel_singleToken_iff.mpr
      ⟨hWe, hWq q.node (Finset.mem_insert_self _ _), fun d hd ↦ hWq d (Finset.mem_insert_of_mem hd)⟩
  · rintro ⟨e, W, hWe, hHe, hHW, hQq⟩
    have hX := H.rel_con hHe
    change (qRel B.obj).rel e W G'' at hQq; rw [hGq''] at hQq
    obtain ⟨_, hWqn, hWqs⟩ := qRel_singleToken_iff.mp hQq
    have hHF : H.relFin i X (insert q.node q.set) := fun b hb ↦
      (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ H.entails_right hHe hHW hWqn)
        (fun h ↦ H.entails_right hHe hHW (hWqs b h))
    obtain ⟨d, Z, hZd, hXd, hXZ, hZF⟩ := (pn_amint H).1 hX hHF
    let F := singleToken (⟨Z, d, hZd⟩ : FrameToken A.obj)
    refine ⟨F, {F}, frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl),
      qRel_singleToken_iff.mpr ⟨hX, hXd, hXZ⟩,
      fun F' hF' ↦ Finset.mem_singleton.mp hF' ▸ qRel_singleToken_iff.mpr ⟨hX, hXd, hXZ⟩,
      appMapOfCFApproxRel_rel_iff.mpr ⟨frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl), F,
        Or.inl rfl, ?_⟩⟩
    change (cfApproxRelOfAppMap H).rel F G''; rw [hGq'']
    exact cfApproxRelOfAppMap_singleToken_iff.mpr
      ⟨hZF q.node (Finset.mem_insert_self _ _), fun b hb ↦ hZF b (Finset.mem_insert_of_mem hb)⟩

/-- Proposition `pn-gamiso`: `\gamma : \ID_{\INF} \cong \CCC \circ \EEE` is a natural
isomorphism. -/
def gammaNatIso : 𝟭 INF.{u} ≅ EEE ⋙ CCC_inf :=
  NatIso.ofComponents
    (fun A ↦ InfoFrameCat.isoMk (qRel A.obj) (pRel A.obj) (lem_propPQ_3 A.obj) (lem_propPQ_4 A.obj))
    fun H ↦ (lem_natrgam H).symm

@[simp] theorem gammaNatIso_hom_app (A : INF.{u}) :
    gammaNatIso.hom.app A = qRel A.obj := by unfold gammaNatIso; rfl
@[simp] theorem gammaNatIso_inv_app (A : INF.{u}) :
    gammaNatIso.inv.app A = pRel A.obj := by unfold gammaNatIso; rfl

/-- Proposition `pn-gamiso` (existence formulation). -/
theorem pn_gamiso : Nonempty (𝟭 INF.{u} ≅ EEE ⋙ CCC_inf) := ⟨gammaNatIso⟩

/-! ### Equivalence of `CFA` and `INF` -/

/-- Triangle identity `CCC_inf(delta_U) ≫ gamma_{CCC_inf(U)}⁻¹ = id` for `CFA ≌ INF`. -/
theorem triangle_CCC_delta_gamma (U : CFA.{u}) :
    CCC_inf.map (deltaNatIso.hom.app U) ≫ gammaNatIso.symm.hom.app (CCC_inf.obj U) =
      𝟙 (CCC_inf.obj U) := by
  apply InfoFrameCat.hom_ext; intro F XF G
  let F' : (frameOfCFApproxSpace U.obj).carrier := F
  let XF' : Finset (frameOfCFApproxSpace U.obj).carrier := XF
  let G' : (frameOfCFApproxSpace U.obj).carrier := G
  change ((appMapOfCFApproxRel (upsilonRel U.obj)).comp
      (pRel (frameOfCFApproxSpace U.obj))).rel F' XF' G' ↔
    (ApproximableMap.id (frameOfCFApproxSpace U.obj)).rel F' XF' G'
  rw [ApproximableMap.comp_rel_iff, ApproximableMap.id_rel_iff]
  constructor
  · rintro ⟨YG, ZF, _, hUF, hUZF, hPG⟩
    obtain ⟨r, hUF_r, hrG⟩ : ∃ r : FrameToken (frameOfCFApproxSpace U.obj),
        (appMapOfCFApproxRel (upsilonRel U.obj)).rel F' XF' (singleToken r) ∧
        (frameOfCFApproxSpace U.obj).entails r.node r.set G' := by
      obtain ⟨_, ⟨p, hYp, hpG⟩ | ⟨H, hH, q, hHq, hqG⟩⟩ := pRel_rel_iff.mp hPG
      · exact ⟨p, (Subtype.ext hYp : YG = singleToken p) ▸ hUF, hpG⟩
      · exact ⟨q, (Subtype.ext hHq : H = singleToken q) ▸ hUZF H hH, hqG⟩
    obtain ⟨hXF, Z, hZF, hZr⟩ := appMapOfCFApproxRel_rel_iff.mp hUF_r
    obtain ⟨hrn, hrs⟩ := upsilonRel_singleToken_iff.mp hZr
    obtain ⟨_, E, hEr, hGE⟩ := frameOfCFApproxSpace_entails_iff.mp hrG
    exact frameOfCFApproxSpace_entails_iff.mpr ⟨hXF, Z, hZF, Subset.trans hGE
      (lem_rsprop_4 U.obj.toGASpace U.obj.trans (hEr.elim (fun h ↦ h ▸ hrn) fun h ↦ hrs E h))⟩
  · intro hFG; obtain ⟨hXF, Z, hZF, hGZ⟩ := frameOfCFApproxSpace_entails_iff.mp hFG
    obtain ⟨E, hEm, hGE, hEZ⟩ := U.obj.cf Z.2 hGZ
    let E' : U.obj.family := ⟨E, hEm⟩; let YG := singleToken (singletonCFToken E')
    have hUF : (appMapOfCFApproxRel (upsilonRel U.obj)).rel F' XF' YG :=
      appMapOfCFApproxRel_rel_iff.mpr ⟨hXF, Z, hZF, upsilonRel_singleToken_iff.mpr
        ⟨hEZ, fun K hK ↦ Finset.mem_singleton.mp hK ▸ hEZ⟩⟩
    exact ⟨YG, {YG}, frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl), hUF,
      fun H hH ↦ Finset.mem_singleton.mp hH ▸ hUF,
      pRel_singleToken_iff.mpr ⟨frameOfCFApproxSpace_con_iff.mpr (Or.inl rfl),
        Or.inl (frameOfCFApproxSpace_entails_iff.mpr ⟨Or.inl rfl, E', Or.inl rfl, hGE⟩)⟩⟩

/-- Theorem `thm-cfainf`: equivalence of categories `CFA ≌ INF` via `CCC_inf` and `EEE`. -/
def thm_cfainf : CFA.{u} ≌ INF.{u} where
  functor := CCC_inf; inverse := EEE; unitIso := deltaNatIso; counitIso := gammaNatIso.symm
  functor_unitIso_comp := triangle_CCC_delta_gamma

private def cfaSubUnitIso (P : ObjectProperty CFA.{u}) (U : P.FullSubcategory)
    (h : P (EEE.obj (CCC_inf.obj U.obj))) :
    U ≅ (⟨EEE.obj (CCC_inf.obj U.obj), h⟩ : P.FullSubcategory) :=
  cfaFullSubcategoryIsoMk P (upsilonRel U.obj.obj) (gammaRel U.obj.obj)
    (lem_C_3 U.obj.obj) (lem_C_4 U.obj.obj)

private def infSubCounitIso (P : ObjectProperty INF.{u}) (A : P.FullSubcategory)
    (h : P (CCC_inf.obj (EEE.obj A.obj))) :
    (⟨CCC_inf.obj (EEE.obj A.obj), h⟩ : P.FullSubcategory) ≅ A :=
  fullSubcategoryIsoMk P (pRel A.obj.obj) (qRel A.obj.obj)
    (lem_propPQ_4 A.obj.obj) (lem_propPQ_3 A.obj.obj)

private def inftSubCounitIso (P : ObjectProperty INFT.{u}) (A : P.FullSubcategory)
    (hT : ∃ t : (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A.obj.obj)).carrier,
      (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A.obj.obj)).IsTruthElement t)
    (h : P (TruthInfoFrameCat.of (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A.obj.obj)) hT)) :
    (⟨TruthInfoFrameCat.of
      (frameOfCFApproxSpace (cfApproxSpaceOfInfoFrame A.obj.obj)) hT, h⟩ :
      P.FullSubcategory) ≅ A :=
  truthFullSubcategoryIsoMk P (pRel A.obj.obj) (qRel A.obj.obj)
    (lem_propPQ_4 A.obj.obj) (lem_propPQ_3 A.obj.obj)

/-- Corollary `cor-subcfainf` (1): equivalence `CFA ≌ sINF`. -/
def equiv_CFA_sINF : CFA.{u} ≌ sINF.{u} where
  functor := CCC; inverse := EEE_s; unitIso := deltaNatIso
  counitIso := NatIso.ofComponents (fun A ↦ infSubCounitIso _ A (CCC_strong (EEE_s.obj A)))
    fun H ↦ ObjectProperty.hom_ext _ (gammaNatIso.symm.hom.naturality H.hom)
  functor_unitIso_comp U := ObjectProperty.hom_ext _ (triangle_CCC_delta_gamma U)

/-- Corollary `cor-subcfainf` (2a): equivalence `tCFA ≌ aINF`. -/
def equiv_tCFA_aINF : tCFA.{u} ≌ aINF.{u} where
  functor := algebraicInfoFrameProperty.lift (topologicalCFProperty.ι ⋙ CCC_inf)
    fun U ↦ (CCC_top_alg_strong U).1
  inverse := EEE_a
  unitIso := NatIso.ofComponents
    (fun U ↦ cfaSubUnitIso _ U ((thm_inf_cfa _).1.mpr (CCC_top_alg_strong U).1))
    fun Δ ↦ ObjectProperty.hom_ext _ (deltaNatIso.hom.naturality Δ.hom)
  counitIso := NatIso.ofComponents
    (fun A ↦ infSubCounitIso _ A (CCC_top_alg_strong (EEE_a.obj A)).1)
    fun H ↦ ObjectProperty.hom_ext _ (gammaNatIso.symm.hom.naturality H.hom)
  functor_unitIso_comp U := ObjectProperty.hom_ext _ (triangle_CCC_delta_gamma U.obj)

/-- Corollary `cor-subcfainf` (2b): equivalence `tCFA ≌ asINF`. -/
def equiv_tCFA_asINF : tCFA.{u} ≌ asINF.{u} where
  functor := CCC_t; inverse := EEE_as
  unitIso := NatIso.ofComponents
    (fun U ↦ cfaSubUnitIso _ U ((thm_inf_cfa _).1.mpr (CCC_top_alg_strong U).1))
    fun Δ ↦ ObjectProperty.hom_ext _ (deltaNatIso.hom.naturality Δ.hom)
  counitIso := NatIso.ofComponents (fun A ↦ infSubCounitIso _ A (CCC_top_alg_strong (EEE_as.obj A)))
    fun H ↦ ObjectProperty.hom_ext _ (gammaNatIso.symm.hom.naturality H.hom)
  functor_unitIso_comp U := ObjectProperty.hom_ext _ (triangle_CCC_delta_gamma U.obj)

/-- Corollary `cor-subcfainf` (3a): equivalence `CFAM ≌ INFT`. -/
def equiv_CFAM_INFT : CFAM.{u} ≌ INFT.{u} where
  functor := CCC_toINFT; inverse := EEE_t
  unitIso := NatIso.ofComponents (fun U ↦ cfaSubUnitIso _ U ((thm_inf_cfa _).2 (CCC_truth U)))
    fun Δ ↦ ObjectProperty.hom_ext _ (deltaNatIso.hom.naturality Δ.hom)
  counitIso := NatIso.ofComponents
    (fun A ↦ TruthInfoFrameCat.isoMk (pRel A.obj) (qRel A.obj)
      (lem_propPQ_4 A.obj) (lem_propPQ_3 A.obj))
    fun H ↦ TruthInfoFrameCat.hom_ext
      (gammaNatIso.symm.hom.naturality (TruthInfoFrameCat.forget.map H))
  functor_unitIso_comp U := TruthInfoFrameCat.hom_ext (triangle_CCC_delta_gamma U.obj)

/-- Corollary `cor-subcfainf` (3b): equivalence `CFAM ≌ sINFT`. -/
def equiv_CFAM_sINFT : CFAM.{u} ≌ sINFT.{u} where
  functor := CCC_M; inverse := EEE_st
  unitIso := NatIso.ofComponents (fun U ↦ cfaSubUnitIso _ U ((thm_inf_cfa _).2 (CCC_truth U)))
    fun Δ ↦ ObjectProperty.hom_ext _ (deltaNatIso.hom.naturality Δ.hom)
  counitIso := NatIso.ofComponents
    (fun A ↦ inftSubCounitIso _ A (CCC_truth (EEE_st.obj A)) (CCC_strong (EEE_st.obj A).obj))
    fun H ↦ ObjectProperty.hom_ext _ (TruthInfoFrameCat.hom_ext
      (gammaNatIso.symm.hom.naturality (TruthInfoFrameCat.forget.map H.hom)))
  functor_unitIso_comp U := ObjectProperty.hom_ext _
    (TruthInfoFrameCat.hom_ext (triangle_CCC_delta_gamma U.obj))

/-- Corollary `cor-subcfainf` (4a): equivalence `tCFAM ≌ aINFT`. -/
def equiv_tCFAM_aINFT : tCFAM.{u} ≌ aINFT.{u} where
  functor := algebraicTruthInfoFrameProperty.lift (tCFAMToCFAM ⋙ CCC_toINFT)
    fun U ↦ (CCC_top_alg_strong ⟨U.obj, U.property.1⟩).1
  inverse := EEE_at
  unitIso := NatIso.ofComponents (fun U ↦ cfaSubUnitIso _ U
      ⟨(thm_inf_cfa _).1.mpr (CCC_top_alg_strong ⟨U.obj, U.property.1⟩).1,
        (thm_inf_cfa _).2 (CCC_truth ⟨U.obj, U.property.2⟩)⟩)
    fun Δ ↦ ObjectProperty.hom_ext _ (deltaNatIso.hom.naturality Δ.hom)
  counitIso := NatIso.ofComponents (fun A ↦ inftSubCounitIso _ A
      (CCC_truth ⟨(EEE_at.obj A).obj, (EEE_at.obj A).property.2⟩)
      (CCC_top_alg_strong ⟨(EEE_at.obj A).obj, (EEE_at.obj A).property.1⟩).1)
    fun H ↦ ObjectProperty.hom_ext _ (TruthInfoFrameCat.hom_ext
      (gammaNatIso.symm.hom.naturality (TruthInfoFrameCat.forget.map H.hom)))
  functor_unitIso_comp U := ObjectProperty.hom_ext _
    (TruthInfoFrameCat.hom_ext (triangle_CCC_delta_gamma U.obj))

/-- Corollary `cor-subcfainf` (4b): equivalence `tCFAM ≌ asINFT`. -/
def equiv_tCFAM_asINFT : tCFAM.{u} ≌ asINFT.{u} where
  functor := CCC_tM; inverse := EEE_ast
  unitIso := NatIso.ofComponents (fun U ↦ cfaSubUnitIso _ U
      ⟨(thm_inf_cfa _).1.mpr (CCC_top_alg_strong ⟨U.obj, U.property.1⟩).1,
        (thm_inf_cfa _).2 (CCC_truth ⟨U.obj, U.property.2⟩)⟩)
    fun Δ ↦ ObjectProperty.hom_ext _ (deltaNatIso.hom.naturality Δ.hom)
  counitIso := NatIso.ofComponents (fun A ↦ inftSubCounitIso _ A
      (CCC_truth ⟨(EEE_ast.obj A).obj, (EEE_ast.obj A).property.2⟩)
      (CCC_top_alg_strong ⟨(EEE_ast.obj A).obj, (EEE_ast.obj A).property.1⟩))
    fun H ↦ ObjectProperty.hom_ext _ (TruthInfoFrameCat.hom_ext
      (gammaNatIso.symm.hom.naturality (TruthInfoFrameCat.forget.map H.hom)))
  functor_unitIso_comp U := ObjectProperty.hom_ext _
    (TruthInfoFrameCat.hom_ext (triangle_CCC_delta_gamma U.obj))

/-- Corollary `cor-subcfainf`: summary of all seven restricted equivalences between
subcategories of `\CFA` and `\INF`. -/
theorem cor_subcfainf :
    Nonempty (CFA.{u} ≌ sINF.{u}) ∧ Nonempty (tCFA.{u} ≌ aINF.{u}) ∧
      Nonempty (tCFA.{u} ≌ asINF.{u}) ∧ Nonempty (CFAM.{u} ≌ INFT.{u}) ∧
      Nonempty (CFAM.{u} ≌ sINFT.{u}) ∧ Nonempty (tCFAM.{u} ≌ aINFT.{u}) ∧
      Nonempty (tCFAM.{u} ≌ asINFT.{u}) :=
  ⟨⟨equiv_CFA_sINF⟩, ⟨equiv_tCFA_aINF⟩, ⟨equiv_tCFA_asINF⟩,
    ⟨equiv_CFAM_INFT⟩, ⟨equiv_CFAM_sINFT⟩, ⟨equiv_tCFAM_aINFT⟩, ⟨equiv_tCFAM_asINFT⟩⟩

/-! ### Wu--Xu Equivalence and Refinements -/

/-- Corollary `cor-wx`: equivalence `CFA ≌ DOM` (`\CFA ≌ \INF ≌ \DOM`). -/
noncomputable def cor_wx : CFA.{u} ≌ DOM.{u} := thm_cfainf.trans thm_eqIFDOM.symm
/-- Corollary `cor-wx` (existence formulation). -/
theorem cor_wx_nonempty : Nonempty (CFA.{u} ≌ DOM.{u}) := ⟨cor_wx⟩
/-- Corollary `cor-refwx` (1): equivalence `tCFA ≌ aDOM`. -/
noncomputable def equiv_tCFA_aDOM : tCFA.{u} ≌ aDOM.{u} :=
  equiv_tCFA_aINF.trans equiv_aDOM_aINF.symm
/-- Corollary `cor-refwx` (2): equivalence `CFAM ≌ DOMBot`. -/
noncomputable def equiv_CFAM_DOMBot : CFAM.{u} ≌ DOMBot.{u} :=
  equiv_CFAM_INFT.trans equiv_DOMBot_INFT.symm
/-- Corollary `cor-refwx` (3): equivalence `tCFAM ≌ aDOMBot`. -/
noncomputable def equiv_tCFAM_aDOMBot : tCFAM.{u} ≌ aDOMBot.{u} :=
  equiv_tCFAM_aINFT.trans equiv_aDOMBot_aINFT.symm

/-- Corollary `cor-refwx`: summary of all three refined equivalences between subcategories of
`\CFA` and `\DOM`. -/
theorem cor_refwx :
    Nonempty (tCFA.{u} ≌ aDOM.{u}) ∧ Nonempty (CFAM.{u} ≌ DOMBot.{u}) ∧
      Nonempty (tCFAM.{u} ≌ aDOMBot.{u}) :=
  ⟨⟨equiv_tCFA_aDOM⟩, ⟨equiv_CFAM_DOMBot⟩, ⟨equiv_tCFAM_aDOMBot⟩⟩

/-! ### Joint Non-Vacuity Witness -/

private def twoElemCFApproxSpace : CFApproxSpace.{0} where
  carrier := Bool; rel x y := x ≤ y; trans _ _ _ := le_trans; family := Set.univ
  cf {_} _ {_} hKF := ⟨_, Set.mem_univ _,
    fun x hx ↦ (GASpace.mem_upperApprox_iff _).mpr ⟨x, hx, le_rfl⟩, hKF⟩

private theorem twoElem_self_sub {S : Set twoElemCFApproxSpace.carrier} :
    S ⊆ twoElemCFApproxSpace.toGASpace.upperApprox S :=
  fun x hx ↦ (GASpace.mem_upperApprox_iff _).mpr ⟨x, hx, le_rfl⟩

private theorem twoElem_not_true_le_false : ¬twoElemCFApproxSpace.rel true false := by
  unfold twoElemCFApproxSpace; decide

private theorem twoElem_not_true_mem_upperApprox_false
    {F₀ F₁ : twoElemCFApproxSpace.family} (h₀ : F₀.1 = ({false} : Finset Bool))
    (h₁ : F₁.1 = ({true} : Finset Bool))
    (hsub : (F₁.1 : Set twoElemCFApproxSpace.carrier) ⊆
      twoElemCFApproxSpace.toGASpace.upperApprox (F₀.1 : Set twoElemCFApproxSpace.carrier)) :
    False := by
  obtain ⟨y, hy, hty⟩ := (GASpace.mem_upperApprox_iff _).mp
    (hsub (Finset.mem_coe.mpr (h₁ ▸ Finset.mem_singleton_self true)))
  have hy' : y = (false : twoElemCFApproxSpace.carrier) :=
    Finset.mem_singleton.mp (Finset.mem_coe.mp (h₀ ▸ hy))
  rw [hy'] at hty; exact twoElem_not_true_le_false hty

private theorem equiv_tCFAM_asINFT_functor_eq : equiv_tCFAM_asINFT.functor = CCC_tM := by
  unfold equiv_tCFAM_asINFT; rfl

/-- Joint non-vacuity check: constructs a concrete nontrivial `tCFAM` object (on `Bool` with
order `false ≤ true`), transports it via `equiv_tCFAM_asINFT` to a nontrivial `asINFT` frame
and via `equiv_tCFAM_aDOMBot` to a nontrivial `aDOMBot` domain (both on
`GlobalState (frameOfCFApproxSpace U.obj.obj)` and `(equiv_tCFAM_aDOMBot.functor.obj U).obj.obj`),
and verifies explicit unit/counit isomorphism actions. -/
theorem nonvacuity_equiv_chain :
    ∃ (U : tCFAM.{0}),
      (∃ x y : U.obj.obj.carrier, U.obj.obj.rel x y ∧ ¬U.obj.obj.rel y x) ∧
      (let A := equiv_tCFAM_asINFT.functor.obj U
       (∃ i j : A.obj.obj.carrier,
         A.obj.obj.entails i {i} j ∧ ¬A.obj.obj.entails j {j} i) ∧
       ∃ t : A.obj.obj.carrier, A.obj.obj.IsTruthElement t) ∧
      (∃ d₀ d₁ : (equiv_tCFAM_aDOMBot.functor.obj U).obj.obj, d₀ ≠ d₁) ∧
      (∃ s₀ s₁ : GlobalState (frameOfCFApproxSpace U.obj.obj), s₀ ≠ s₁) ∧
      (equiv_tCFAM_asINFT.unitIso.hom.app U ≫ equiv_tCFAM_asINFT.unitIso.inv.app U = 𝟙 U) ∧
      (equiv_tCFAM_asINFT.counitIso.inv.app (equiv_tCFAM_asINFT.functor.obj U) ≫
        equiv_tCFAM_asINFT.counitIso.hom.app (equiv_tCFAM_asINFT.functor.obj U) =
          𝟙 (equiv_tCFAM_asINFT.functor.obj U)) ∧
      (equiv_tCFAM_aDOMBot.unitIso.hom.app U ≫ equiv_tCFAM_aDOMBot.unitIso.inv.app U = 𝟙 U) ∧
      (∃ (F₀ : U.obj.obj.family) (q₀ : FrameToken (frameOfCFApproxSpace U.obj.obj)),
        (upsilonRel U.obj.obj).rel F₀ (singleToken q₀) ∧
        (gammaRel U.obj.obj).rel (singleToken q₀) F₀ ∧
        (qRel (frameOfCFApproxSpace U.obj.obj)).rel F₀ {F₀} (singleToken q₀) ∧
        (pRel (frameOfCFApproxSpace U.obj.obj)).rel (singleToken q₀) {singleToken q₀} F₀) := by
  let U : tCFAM.{0} := ⟨CFApproxSpaceCat.of twoElemCFApproxSpace, ⟨fun _ ↦ le_rfl,
    ⟨∅, Set.mem_univ _, fun _ _ _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩⟩⟩
  let F₀ : twoElemCFApproxSpace.family := ⟨{false}, Set.mem_univ _⟩
  let F₁ : twoElemCFApproxSpace.family := ⟨{true}, Set.mem_univ _⟩
  let s₀ := GlobalState.canonicalState (frameOfCFApproxSpace U.obj.obj) F₀ {F₀}
    ((frameOfCFApproxSpace U.obj.obj).self_con F₀)
  let s₁ := GlobalState.canonicalState (frameOfCFApproxSpace U.obj.obj) F₁ {F₁}
    ((frameOfCFApproxSpace U.obj.obj).self_con F₁)
  have hs_ne : s₀ ≠ s₁ := fun heq ↦ by
    have hmem₁ : F₁ ∈ s₁ := (GlobalState.mem_canonicalState_iff _).mpr
      (frameOfCFApproxSpace_entails_iff.mpr ⟨Or.inl rfl, F₁, Or.inl rfl, twoElem_self_sub⟩)
    rw [← heq] at hmem₁
    obtain ⟨_, E, hE, hsub⟩ :=
      frameOfCFApproxSpace_entails_iff.mp ((GlobalState.mem_canonicalState_iff _).mp hmem₁)
    rw [hE.elim (fun h ↦ h) Finset.mem_singleton.mp] at hsub
    exact twoElem_not_true_mem_upperApprox_false rfl rfl hsub
  have h10 : (frameOfCFApproxSpace U.obj.obj).entails F₁ {F₁} F₀ :=
    frameOfCFApproxSpace_entails_iff.mpr ⟨Or.inl rfl, F₁, Or.inl rfl, fun x hx ↦ by
      rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hx)]
      exact (GASpace.mem_upperApprox_iff _).mpr
        ⟨true, Finset.mem_coe.mpr (Finset.mem_singleton_self true), Bool.false_le true⟩⟩
  have hn01 : ¬(frameOfCFApproxSpace U.obj.obj).entails F₀ {F₀} F₁ := fun h ↦ by
    obtain ⟨_, E, hE, hsub⟩ := frameOfCFApproxSpace_entails_iff.mp h
    rw [hE.elim (fun h ↦ h) Finset.mem_singleton.mp] at hsub
    exact twoElem_not_true_mem_upperApprox_false rfl rfl hsub
  have hA_wit : (let A := equiv_tCFAM_asINFT.functor.obj U
      (∃ i j : A.obj.obj.carrier,
        A.obj.obj.entails i {i} j ∧ ¬A.obj.obj.entails j {j} i) ∧
      ∃ t : A.obj.obj.carrier, A.obj.obj.IsTruthElement t) := by
    rw [equiv_tCFAM_asINFT_functor_eq]
    exact ⟨⟨F₁, F₀, h10, hn01⟩, (CCC_tM.obj U).obj.hasTruth⟩
  let univF : twoElemCFApproxSpace.family := ⟨(Finset.univ : Finset Bool), Set.mem_univ _⟩
  have huniv : ∀ {S : twoElemCFApproxSpace.family}, (S.1 : Set twoElemCFApproxSpace.carrier) ⊆
      twoElemCFApproxSpace.toGASpace.upperApprox (univF.1 : Set twoElemCFApproxSpace.carrier) :=
    fun {S} (x : Bool) _ ↦ (GASpace.mem_upperApprox_iff _).mpr
      ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x), le_rfl⟩
  let constRel : CFApproxRel twoElemCFApproxSpace twoElemCFApproxSpace :=
    { rel := fun _ _ ↦ True, serial := fun _ ↦ ⟨F₀, trivial⟩
      upper_left := fun _ _ ↦ trivial, upper_right := fun _ _ ↦ trivial
      interp := fun {F G} _ ↦ ⟨F, G, twoElem_self_sub, twoElem_self_sub, trivial⟩
      directed := fun {_ _ _} _ _ ↦ ⟨univF, huniv, huniv, trivial⟩ }
  have hhom_ne : (𝟙 U : U ⟶ U) ≠ ObjectProperty.homMk constRel := fun heq ↦ by
    have hrel : (𝟙 U : U ⟶ U).hom.rel F₀ F₁ := by rw [heq]; trivial
    exact twoElem_not_true_mem_upperApprox_false rfl rfl (CFApproxRel.id_rel_iff.mp hrel)
  have hd_ne : ∃ d₀ d₁ : (equiv_tCFAM_aDOMBot.functor.obj U).obj.obj, d₀ ≠ d₁ := by
    by_contra hsub; push Not at hsub
    exact hhom_ne (equiv_tCFAM_aDOMBot.functor.map_injective
      (ObjectProperty.hom_ext _ (Order.DomainCat.hom_ext fun d ↦ hsub _ _)))
  let q₀ := singletonCFToken F₀
  have hq₀_self : (frameOfCFApproxSpace U.obj.obj).entails q₀.node q₀.set F₀ :=
    frameOfCFApproxSpace_entails_iff.mpr ⟨Or.inl rfl, F₀, Or.inl rfl, twoElem_self_sub⟩
  refine ⟨U, ⟨false, true, Bool.false_le true, twoElem_not_true_le_false⟩,
    hA_wit, hd_ne, ⟨s₀, s₁, hs_ne⟩,
    equiv_tCFAM_asINFT.unitIso.hom_inv_id_app U,
    equiv_tCFAM_asINFT.counitIso.inv_hom_id_app (equiv_tCFAM_asINFT.functor.obj U),
    equiv_tCFAM_aDOMBot.unitIso.hom_inv_id_app U,
    ⟨F₀, q₀, upsilonRel_singleToken_iff.mpr
        ⟨twoElem_self_sub, fun K hK ↦ Finset.mem_singleton.mp hK ▸ twoElem_self_sub⟩,
      gammaRel_singleToken_iff.mpr (Or.inl twoElem_self_sub),
      qRel_singleToken_iff.mpr ⟨Or.inl rfl, hq₀_self,
        fun K hK ↦ by rw [Finset.mem_singleton.mp hK]; exact hq₀_self⟩,
      pRel_singleToken_iff.mpr ⟨Or.inl rfl, Or.inl hq₀_self⟩⟩⟩

end Papers.arxiv_2502_20991
