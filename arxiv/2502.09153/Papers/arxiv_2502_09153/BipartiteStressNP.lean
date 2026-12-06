module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Anil, Manoj Changat, Tanja Dravec,
   Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, Rishi Ranjan Singh, "On
   the stress transit function", arXiv:2502.09153, https://arxiv.org/abs/2502.09153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09153.BipartiteStressGadget

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Computability and $\mathrm{NP}$-Completeness of Bipartite Stress Set

Formalizes the polynomial-time computability of the stress-gadget reduction
(`computableInPolyTime_bipartiteDomToBipartiteStress`) and the $\mathrm{NP}$-completeness of
Bipartite Stress Set (`bipartiteStressSetLanguage_isNPComplete`, Theorem 30) from Section 4 of
Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin,
Polona Repolusk, and Rishi Ranjan Singh, *On the stress transit function* (`arXiv:2502.09153`).

## Source correspondence

- `main.tex`, Section 4 (`\label{sec4}`): Theorem 30
  (`\label{fig:bipartite}`, line 665).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09153

open SimpleGraph Computability

/-! ### Polynomial-Time Reduction and $\mathrm{NP}$-Completeness -/

section BipartiteStressNP

section PolyTimeHelpers

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma c_fst [Finite αΓ] {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma c_snd [Finite αΓ] {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma c_const [Finite αΓ] {β βΓ : Type} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma c_add {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma c_mul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma c_sub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma c_lt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma c_le {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma c_eq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma c_getD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma c_numVertices :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma c_graphBits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma c_bipColorStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) bipartiteColorStep := by
  let enc0 := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
    (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hI0 : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph
      (fun p : (SimpleGraph.FinGraph × ℕ) × List Bool ↦ p.1.1) := c_fst.comp c_fst
  have hn0 := hI0.comp c_numVertices
  have hI1 : ComputableInPolyTime enc1 SimpleGraph.encodeFinGraph
      (fun q : ((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ ↦ q.1.1.1) := c_fst.comp hI0
  have hn1 := hI1.comp c_numVertices
  have hbits1 := hI1.comp c_graphBits
  have hst1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ ↦ q.1.2) := c_fst.comp c_snd
  have hidx1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ ↦ q.2) := c_snd
  have hI2 : ComputableInPolyTime enc2 SimpleGraph.encodeFinGraph (fun r ↦ r.1.1.1.1) :=
    c_fst.comp hI1
  have hn2 := hI2.comp c_numVertices
  have hbits2 := hI2.comp c_graphBits
  have hst2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    c_fst.comp hst1
  have hidx2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := c_fst.comp hidx1
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.2) := c_snd
  have hnbrIdx :=
    hn1.exists_lt ((c_getD hst2 hu2).and (c_getD hbits2 (c_add (c_mul hu2 hn2) hidx2)))
  have hbits3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun s ↦ SimpleGraph.encodeFinGraph s.1.1.1.1.1) := c_fst.comp hbits2
  have hn3 : ComputableInPolyTime enc3 unaryUnit (fun s ↦ s.1.1.1.1.1.1) := c_fst.comp hn2
  have hst3 : ComputableInPolyTime enc3 (id : List Bool → List Bool) (fun s ↦ s.1.1.1.2) :=
    c_fst.comp hst2
  have hv3 : ComputableInPolyTime enc3 unaryUnit (fun s ↦ s.1.2) := c_fst.comp hu2
  have hu3 : ComputableInPolyTime enc3 unaryUnit (fun s ↦ s.2) := c_snd
  have hnbrV2 := hn2.exists_lt ((c_getD hst3 hu3).and (c_getD hbits3 (c_add (c_mul hu3 hn3) hv3)))
  have hfr1 := hn1.exists_lt ((c_getD hst2 hu2).not.and hnbrV2)
  have hminUnvis1 :=
    (c_getD hst1 hidx1).not.and
      (hn1.forall_lt ((c_lt hu2 hidx2).and (c_getD hst2 hu2).not).not)
  have hvis1 := ((c_getD hst1 hidx1).or hnbrIdx).or (hfr1.not.and hminUnvis1)
  have hv1 := c_sub hidx1 hn1
  have hnbrSub1 := hn1.exists_lt
    ((c_getD hst2 hu2).and (c_getD hbits2 (c_add (c_mul hu2 hn2) (c_fst.comp hv1))))
  have hminCol1 : ComputableInPolyTime enc1 encodeBool
      (fun q : ((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ ↦
        (List.range q.1.1.1.1).any fun u ↦
          q.1.2.getD u false &&
            (SimpleGraph.encodeFinGraph q.1.1.1).getD
              (u * q.1.1.1.1 + (q.2 - q.1.1.1.1)) false &&
            (List.range q.1.1.1.1).all (fun w ↦
              !(decide (w < u) && q.1.2.getD w false &&
                (SimpleGraph.encodeFinGraph q.1.1.1).getD
                  (w * q.1.1.1.1 + (q.2 - q.1.1.1.1)) false)) &&
            !(q.1.2.getD (q.1.1.1.1 + u) false)) := by
    have hv3' : ComputableInPolyTime enc3 unaryUnit (fun s ↦ s.1.1.2 - s.1.1.1.1.1.1) :=
      c_fst.comp (c_fst.comp hv1)
    have hminW2 := hn2.forall_lt
      (((c_lt hu3 (c_fst.comp hu2)).and (c_getD hst3 hu3)).and
        (c_getD hbits3 (c_add (c_mul hu3 hn3) hv3'))).not
    have hadjU2 := c_getD hbits2 (c_add (c_mul hu2 hn2) (c_fst.comp hv1))
    exact hn1.exists_lt ((((c_getD hst2 hu2).and hadjU2).and hminW2).and
      (c_getD hst2 (c_add hn2 hu2)).not)
  have hcol1 := ComputableInPolyTime.ite (c_getD hst1 hv1)
    (c_getD hst1 (c_add hn1 hv1))
    (ComputableInPolyTime.ite hnbrSub1 hminCol1 (c_const false))
  have hbit1 := ComputableInPolyTime.ite (c_lt hidx1 hn1) hvis1 hcol1
  exact ((c_mul (c_const 2) hn0).build_bool_list hbit1).of_eq fun p ↦ by
    rw [bipartiteColorStep_def]; rfl

private lemma c_bipColorRun :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool) bipColorRun := by
  have hn0 := c_numVertices
  have hinit : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      (fun G : SimpleGraph.FinGraph ↦ List.replicate (2 * G.1) false) :=
    ((c_mul (c_const 2) hn0).prodMk (c_const false)).comp computableInPolyTime_list_replicate
  refine hn0.iterate_unary hinit c_bipColorStep (Polynomial.C 2 * Polynomial.X) fun I j _ ↦ ?_
  have hlen : ∀ m, (iterUnary bipartiteColorStep
      (fun G : SimpleGraph.FinGraph ↦ List.replicate (2 * G.1) false) I m).length = 2 * I.1 := by
    intro m; cases m with
    | zero => simp
    | succ m => simp [bipartiteColorStep_def]
  rw [hlen j, SimpleGraph.length_encodeFinGraph]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hsq : I.1 ≤ I.1 * I.1 := Nat.le_mul_self I.1
  omega

end PolyTimeHelpers

/-- `bipartiteDomToBipartiteStress` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_bipartiteDomToBipartiteStress :
    ComputableInPolyTime encodeFinGraphNat encodeFinGraphNat
      bipartiteDomToBipartiteStress := by
  let enc0 := encodeFinGraphNat
  let encU := encodeProdList enc0 unaryUnit
  let encUW := encodeProdList encU unaryUnit
  have hI0 : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph
      (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1) := c_fst
  have hk0 : ComputableInPolyTime enc0 unaryUnit (fun p : SimpleGraph.FinGraph × ℕ ↦ p.2) := c_snd
  have hn0 := hI0.comp c_numVertices
  have hrun0 := hI0.comp c_bipColorRun
  have hIU : ComputableInPolyTime encU SimpleGraph.encodeFinGraph (fun q ↦ q.1.1) :=
    c_fst.comp hI0
  have hnU := hIU.comp c_numVertices
  have hrunU := hIU.comp c_bipColorRun
  have huU : ComputableInPolyTime encU unaryUnit (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.2) :=
    c_snd
  have hcolU := c_getD hrunU (c_add hnU huU)
  have hcntA0 := hn0.count_lt hcolU.not
  have hcntB0 := hn0.count_lt hcolU
  have hIUW : ComputableInPolyTime encUW SimpleGraph.encodeFinGraph (fun r ↦ r.1.1.1) :=
    c_fst.comp hIU
  have hnUW := hIUW.comp c_numVertices
  have hbitsUW := hIUW.comp c_graphBits
  have hrunUW := hIUW.comp c_bipColorRun
  have huUW : ComputableInPolyTime encUW unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.2) := c_fst.comp huU
  have hwUW : ComputableInPolyTime encUW unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.2) := c_snd
  have hcolWUW := c_getD hrunUW (c_add hnUW hwUW)
  have hsmall0 : ComputableInPolyTime enc0 encodeBool (fun p ↦ smallClassDomDecider p.1 p.2) := by
    have hisoB_u := hcolU.and (hnU.forall_lt (hcolWUW.not.and
      (c_getD hbitsUW (c_add (c_mul hwUW hnUW) huUW))).not)
    have hisoA_u := hcolU.not.and (hnU.forall_lt (hcolWUW.and
      (c_getD hbitsUW (c_add (c_mul huUW hnUW) hwUW))).not)
    exact ComputableInPolyTime.ite (c_lt hcntA0 (c_const 2))
      (c_le (c_add hcntA0 (hn0.count_lt hisoB_u)) hk0)
      (c_le (c_add hcntB0 (hn0.count_lt hisoA_u)) hk0)
  have h2nUW := c_mul (c_const 2) hnUW
  have h3nUW := c_mul (c_const 3) hnUW
  have h3n1UW := c_add h3nUW (c_const 1)
  have hcolSubUUW := c_getD hrunUW (c_add hnUW (c_sub huUW hnUW))
  have hcolSubWUW := c_getD hrunUW (c_add hnUW (c_sub hwUW hnUW))
  have he1 := ((c_lt huUW hnUW).and (c_lt hwUW hnUW)).and
    (c_getD hbitsUW (c_add (c_mul huUW hnUW) hwUW))
  have he2 := (c_lt huUW hnUW).and (c_eq hwUW (c_add hnUW huUW))
  have he3 := (c_lt hwUW hnUW).and (c_eq huUW (c_add hnUW hwUW))
  have he4 := ((c_le hnUW huUW).and (c_lt huUW h2nUW)).and (c_eq hwUW (c_add hnUW huUW))
  have he5 := ((c_le hnUW hwUW).and (c_lt hwUW h2nUW)).and (c_eq huUW (c_add hnUW hwUW))
  have he6 := (((c_le hnUW huUW).and (c_lt huUW h2nUW)).and hcolSubUUW.not).and
    (c_eq hwUW h3nUW)
  have he7 := (((c_le hnUW hwUW).and (c_lt hwUW h2nUW)).and hcolSubWUW.not).and
    (c_eq huUW h3nUW)
  have he8 := (((c_le hnUW huUW).and (c_lt huUW h2nUW)).and hcolSubUUW).and
    (c_eq hwUW h3n1UW)
  have he9 := (((c_le hnUW hwUW).and (c_lt hwUW h2nUW)).and hcolSubWUW).and
    (c_eq huUW h3n1UW)
  have he10 := (c_eq huUW h3nUW).and (c_eq hwUW h3n1UW)
  have he11 := (c_eq hwUW h3nUW).and (c_eq huUW h3n1UW)
  have hadjUW :=
    ((((((((((he1.or he2).or he3).or he4).or he5).or he6).or he7).or he8).or he9).or he10).or
      he11)
  have hdimU := c_add (c_mul (c_const 3) hnU) (c_const 2)
  have hdim0 := c_add (c_mul (c_const 3) hn0) (c_const 2)
  have hgbits0 := hdim0.build_flatMap_bool (hdimU.build_bool_list hadjUW)
  have hbip0 := hI0.comp computableInPolyTime_isBipartiteFinGraph
  have hcond1 := (hbip0.and (c_le (c_const 2) hcntA0)).and (c_le (c_const 2) hcntB0)
  have hcond2 := hbip0.and hsmall0
  let rawEnc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hb1 : ComputableInPolyTime enc0 rawEnc
      (fun p : SimpleGraph.FinGraph × ℕ ↦
        ((List.range (3 * p.1.1 + 2)).flatMap fun u ↦
          (List.range (3 * p.1.1 + 2)).map fun w ↦ stressGadgetAdj p.1 u w,
         p.2 + p.1.1)) :=
    hgbits0.prodMk (c_add hk0 hn0)
  have hb2 : ComputableInPolyTime enc0 rawEnc
      (fun _ : SimpleGraph.FinGraph × ℕ ↦ ([false, true, true, false], 2)) :=
    c_const ([false, true, true, false], 2)
  have hb3 : ComputableInPolyTime enc0 rawEnc
      (fun _ : SimpleGraph.FinGraph × ℕ ↦ ([false, true, true, false], 0)) :=
    c_const ([false, true, true, false], 0)
  have hraw := ComputableInPolyTime.ite hcond1 hb1 (ComputableInPolyTime.ite hcond2 hb2 hb3)
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun p ↦ ?_ }⟩
  have hout := M.outputsFun p
  have henc_top : SimpleGraph.encodeFinGraph ⟨2, (⊤ : SimpleGraph (Fin 2))⟩ =
      [false, true, true, false] := by
    classical
    simp [SimpleGraph.encodeFinGraph_def, List.finRange]
  have heq_enc : encodeFinGraphNat (bipartiteDomToBipartiteStress p) =
      rawEnc
        (if isBipartiteFinGraphDecider p.1 && decide (2 ≤ countClassA p.1) &&
            decide (2 ≤ countClassB p.1) then
          ((List.range (3 * p.1.1 + 2)).flatMap fun u ↦
            (List.range (3 * p.1.1 + 2)).map fun w ↦ stressGadgetAdj p.1 u w,
           p.2 + p.1.1)
        else if isBipartiteFinGraphDecider p.1 && smallClassDomDecider p.1 p.2 then
          ([false, true, true, false], 2)
        else
          ([false, true, true, false], 0)) := by
    rw [bipartiteDomToBipartiteStress_def]
    change encodeProdList SimpleGraph.encodeFinGraph unaryUnit _ = _
    dsimp only [rawEnc]
    split_ifs with h1 h2
    · rw [encodeProdList_apply, encodeProdList_apply, stressGadgetGraph_def,
        encodeFinGraph_mkFinGraph]
      rfl
    · rw [encodeProdList_apply, encodeProdList_apply, henc_top]; rfl
    · rw [encodeProdList_apply, encodeProdList_apply, henc_top]; rfl
  exact heq_enc ▸ hout

/-- `bipartiteStressSetLanguage` is $\mathrm{NP}$-complete under `encodeFinGraphNat`. -/
theorem bipartiteStressSetLanguage_isNPComplete :
    IsNPComplete encodeFinGraphNat bipartiteStressSetLanguage :=
  isNPComplete_iff.mpr
    ⟨bipartiteStressSetLanguage_inNP,
     isNPHard_iff.mpr fun L' hL' ↦
       (isNPHard_iff.mp bipartiteDominatingSetLanguage_isNPHard L' hL').trans
         (polyTimeManyOneReducible_iff.mpr
           ⟨bipartiteDomToBipartiteStress, computableInPolyTime_bipartiteDomToBipartiteStress,
            fun p ↦ (bipartiteDomToBipartiteStress_mem_iff p).symm⟩)⟩

end BipartiteStressNP

end Papers.arxiv_2502_09153
