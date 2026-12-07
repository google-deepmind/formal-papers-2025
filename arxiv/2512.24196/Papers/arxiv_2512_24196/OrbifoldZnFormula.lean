module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24196.OrbifoldZnNotations
public import Papers.arxiv_2512_24196.VertexOperators

/-!
# Finite-Window Transfer Matrix for the $\mathbb{Z}_n$-Vertex (`arXiv:2512.24196v2`, Section 2.3)

Finite-window vertex-operator normal-ordering and slice-chain bijection for the
Bryan–Cadman–Young $\mathbb{Z}_n$-vertex formula (Theorem 2.21, lines 557–568,
completed in `OrbifoldZnVertex.lean`), proved under standard Lean axioms.

## Formalization Notes

None in this module (the line-560 swapped-$(\nu', \nu)$ counterexample and repaired BCY formula
appear in `OrbifoldZnVertex.lean`).
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Finite-window transfer matrix for the $\mathbb{Z}_n$-vertex -/

section WindowTransferMatrix

private abbrev PS (n : ℕ) := MvPowerSeries (ZMod n) ℚ

private def skewInitShape (m : ℕ) {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT (m + 1) inner outer) : YoungDiagram where
  cells := outer.cells.filter fun c ↦ c ∈ inner ∨ T.1 c.1 c.2 < m
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ h₂; dsimp only at hi hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, YoungDiagram.mem_cells] at h₂ ⊢
    refine ⟨outer.up_left_mem hi hj h₂.1, ?_⟩
    by_cases hin : (i₁, j₁) ∈ inner; · exact Or.inl hin
    have hlt₂ : T.1 i₂ j₂ < m := h₂.2.resolve_left fun hm ↦ hin (inner.up_left_mem hi hj hm)
    have hrow := T.1.row_weak_of_le hj (outer.up_left_mem hi le_rfl h₂.1)
    rcases hi.eq_or_lt with rfl | hlt_i
    · exact Or.inr (hrow.trans_lt hlt₂)
    · exact Or.inr ((hrow.trans_lt (T.1.col_strict hlt_i
        (fun hm ↦ hin (inner.up_left_mem le_rfl hj hm)) h₂.1)).trans hlt₂)
private lemma inner_le_skewInitShape (m : ℕ) {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT (m + 1) inner outer) : inner ≤ skewInitShape m T :=
  fun c hc ↦ Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells c).mpr (T.1.le hc), Or.inl hc⟩
private lemma interlacedBy_skewInitShape (m : ℕ) {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT (m + 1) inner outer) : outer.InterlacedBy (skewInitShape m T) := by
  refine YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one.mpr
    ⟨fun c hc ↦ (YoungDiagram.mem_cells c).mp (Finset.mem_filter.mp hc).1, fun j ↦ ?_⟩
  by_contra hgt; set a := (skewInitShape m T).colLen j
  have ha_not : (a, j) ∉ skewInitShape m T := by rw [YoungDiagram.mem_iff_lt_colLen]; omega
  have ha1_mem : (a + 1, j) ∈ outer := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have ha_mem : (a, j) ∈ outer := outer.up_left_mem (Nat.le_succ a) le_rfl ha1_mem
  have ha1_not : (a + 1, j) ∉ skewInitShape m T :=
    fun hm ↦ ha_not ((skewInitShape m T).up_left_mem (Nat.le_succ a) le_rfl hm)
  have h1 : ¬ ((a, j) ∈ inner ∨ T.1 a j < m) := fun h ↦ ha_not <|
    (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr ha_mem, h⟩)
  have h2 : ¬ ((a + 1, j) ∈ inner ∨ T.1 (a + 1) j < m) := fun h ↦ ha1_not <|
    (YoungDiagram.mem_cells _).mp
      (Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr ha1_mem, h⟩)
  have := T.1.col_strict (by omega : a < a + 1) (fun hm ↦ h1 (Or.inl hm)) ha1_mem
  have := T.entry_lt <| Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr ha1_mem,
    fun hm ↦ h2 (Or.inl ((YoungDiagram.mem_cells _).mp hm))⟩; omega
private def skewInitLeft (m : ℕ) {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT (m + 1) inner outer) :
    TauCeti.BoundedSkewSSYT m inner (skewInitShape m T) :=
  ⟨{ entry := fun i j ↦ if (i, j) ∈ skewInitShape m T then T.1 i j else 0
     le := inner_le_skewInitShape m T
     row_weak' := fun hj h₁ h₂ ↦ by
       rw [ite_eq_left ((skewInitShape m T).up_left_mem le_rfl hj.le h₂), ite_eq_left h₂]
       exact T.1.row_weak' hj h₁ ((YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp h₂).1)
     col_strict' := fun hi h₁ h₂ ↦ by
       rw [ite_eq_left ((skewInitShape m T).up_left_mem hi.le le_rfl h₂), ite_eq_left h₂]
       exact T.1.col_strict' hi h₁ ((YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp h₂).1)
     zeros_inner' := fun hc ↦ by
       rw [ite_eq_left (inner_le_skewInitShape m T hc)]; exact T.1.zeros_of_mem_inner hc
     zeros' := fun hc ↦ ite_eq_right hc },
   fun i j hc ↦ by
     obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hc
     change (if (i, j) ∈ skewInitShape m T then T.1 i j else 0) < m
     rw [ite_eq_left ((YoungDiagram.mem_cells _).mp hmem)]
     exact (Finset.mem_filter.mp hmem).2.resolve_left (mt (YoungDiagram.mem_cells _).mpr hnot)⟩
private def skewSnoc {m : ℕ} {inner mid outer : YoungDiagram}
    (hmid : outer.InterlacedBy mid) (P : TauCeti.BoundedSkewSSYT m inner mid) :
    TauCeti.BoundedSkewSSYT (m + 1) inner outer :=
  ⟨{ entry := fun i j ↦ if (i, j) ∈ mid then P.1 i j else if (i, j) ∈ outer then m else 0
     le := P.1.le.trans hmid.le
     row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
       by_cases hm₂ : (i, j₂) ∈ mid
       · rw [ite_eq_left (mid.up_left_mem le_rfl hj.le hm₂), ite_eq_left hm₂]
         exact P.1.row_weak' hj h₁ hm₂
       · rw [ite_eq_right hm₂, ite_eq_left h₂]; by_cases hm₁ : (i, j₁) ∈ mid
         · rw [ite_eq_left hm₁]; exact (P.entry_lt (Finset.mem_sdiff.mpr
             ⟨(YoungDiagram.mem_cells _).mpr hm₁, mt (YoungDiagram.mem_cells _).mp h₁⟩)).le
         · rw [ite_eq_right hm₁, ite_eq_left (outer.up_left_mem le_rfl hj.le h₂)]
     col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
       by_cases hm₂ : (i₂, j) ∈ mid
       · rw [ite_eq_left (mid.up_left_mem hi.le le_rfl hm₂), ite_eq_left hm₂]
         exact P.1.col_strict' hi h₁ hm₂
       · rw [ite_eq_right hm₂, ite_eq_left h₂]; by_cases hm₁ : (i₁, j) ∈ mid
         · rw [ite_eq_left hm₁]; exact P.entry_lt (Finset.mem_sdiff.mpr
             ⟨(YoungDiagram.mem_cells _).mpr hm₁, mt (YoungDiagram.mem_cells _).mp h₁⟩)
         · have := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hm₁)
           have := YoungDiagram.mem_iff_lt_colLen.mp h₂
           have := (YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one.mp hmid).2 j; omega
     zeros_inner' := fun hc ↦ by rw [ite_eq_left (P.1.le hc)]; exact P.1.zeros_of_mem_inner hc
     zeros' := fun hc ↦ by rw [ite_eq_right fun hm ↦ hc (hmid.le hm), ite_eq_right hc] },
   fun i j hc ↦ by
     obtain ⟨ho, hn⟩ := Finset.mem_sdiff.mp hc
     change (if (i, j) ∈ mid then P.1 i j else if (i, j) ∈ outer then m else 0) < m + 1
     by_cases hm : (i, j) ∈ mid
     · rw [ite_eq_left hm]; exact (P.entry_lt (Finset.mem_sdiff.mpr
         ⟨(YoungDiagram.mem_cells _).mpr hm, hn⟩)).trans (Nat.lt_succ_self m)
     · rw [ite_eq_right hm, ite_eq_left ((YoungDiagram.mem_cells _).mp ho)]; omega⟩
private lemma skewSigma_ext {m : ℕ} {inner outer : YoungDiagram}
    {u v : Σ mid : {mid : YoungDiagram // mid ∈ outer.subdiagrams.filter outer.InterlacedBy},
      TauCeti.BoundedSkewSSYT m inner mid.1}
    (h₁ : u.1.1 = v.1.1) (h₂ : ∀ i j, u.2.1 i j = v.2.1 i j) : u = v := by
  obtain ⟨⟨μ₁, hμ₁⟩, P₁⟩ := u; obtain ⟨⟨μ₂, hμ₂⟩, P₂⟩ := v; dsimp at h₁ h₂; subst h₁
  exact Sigma.ext (Subtype.ext rfl)
    (heq_of_eq (Subtype.ext (TauCeti.SkewSemistandardYoungTableau.ext h₂)))
private lemma eval_skewSchurPoly_succ {R : Type*} [CommRing R] (m : ℕ)
    (inner outer : YoungDiagram) (x : Fin (m + 1) → R) :
    MvPolynomial.eval x (TauCeti.skewSchurPoly (m + 1) R inner outer) =
      ∑ mid ∈ outer.subdiagrams with outer.InterlacedBy mid,
        MvPolynomial.eval (x ∘ Fin.castSucc) (TauCeti.skewSchurPoly m R inner mid) *
          (x (Fin.last m)) ^ (outer.card - mid.card) := by
  classical
  let eqv : TauCeti.BoundedSkewSSYT (m + 1) inner outer ≃
      Σ mid : {mid : YoungDiagram // mid ∈ outer.subdiagrams.filter outer.InterlacedBy},
        TauCeti.BoundedSkewSSYT m inner mid.1 :=
    { toFun := fun T ↦ ⟨⟨skewInitShape m T, Finset.mem_filter.mpr
        ⟨YoungDiagram.mem_subdiagrams.mpr (interlacedBy_skewInitShape m T).le,
          interlacedBy_skewInitShape m T⟩⟩, skewInitLeft m T⟩
      invFun := fun ⟨⟨mid, hmid⟩, P⟩ ↦ skewSnoc (Finset.mem_filter.mp hmid).2 P
      left_inv := fun T ↦ Subtype.ext <| TauCeti.SkewSemistandardYoungTableau.ext fun i j ↦ by
        change (if (i, j) ∈ skewInitShape m T then (if (i, j) ∈ skewInitShape m T then T.1 i j
          else 0) else if (i, j) ∈ outer then m else 0) = T.1 i j
        by_cases hs : (i, j) ∈ skewInitShape m T; · simp [hs]
        rw [ite_eq_right hs]; by_cases ho : (i, j) ∈ outer
        · rw [ite_eq_left ho]
          have hnot : ¬ ((i, j) ∈ inner ∨ T.1 i j < m) := fun h ↦ hs <|
            (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mpr
              ⟨(YoungDiagram.mem_cells _).mpr ho, h⟩)
          have := T.entry_lt <| Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr ho,
            fun hm ↦ hnot (Or.inl ((YoungDiagram.mem_cells _).mp hm))⟩; omega
        · rw [ite_eq_right ho, T.1.zeros ho]
      right_inv := fun ⟨⟨mid, hmid⟩, P⟩ ↦ by
        have hmid' := (Finset.mem_filter.mp hmid).2
        have hshape : skewInitShape m (skewSnoc hmid' P) = mid := by
          ext ⟨i, j⟩; simp only [skewInitShape, Finset.mem_filter, YoungDiagram.mem_cells]
          refine ⟨fun ⟨ho, h⟩ ↦ h.elim (fun hin ↦ P.1.le hin) fun hlt ↦ ?_,
            fun hm ↦ ⟨hmid'.le hm, ?_⟩⟩
          · by_contra hnm
            change (if (i, j) ∈ mid then P.1 i j else if (i, j) ∈ outer then m else 0) < m at hlt
            rw [ite_eq_right hnm, ite_eq_left ho] at hlt; omega
          · by_cases hin : (i, j) ∈ inner; · exact Or.inl hin
            refine Or.inr ?_; change (if (i, j) ∈ mid then P.1 i j else _) < m
            rw [ite_eq_left hm]; exact P.entry_lt (Finset.mem_sdiff.mpr
              ⟨(YoungDiagram.mem_cells _).mpr hm, mt (YoungDiagram.mem_cells _).mpr hin⟩)
        refine skewSigma_ext hshape fun i j ↦ ?_
        change (if (i, j) ∈ skewInitShape m (skewSnoc hmid' P) then
          (skewSnoc hmid' P).1 i j else 0) = P.1 i j
        rw [hshape]; by_cases hm : (i, j) ∈ mid <;> [exact (ite_eq_left hm).trans (ite_eq_left hm);
          rw [ite_eq_right hm, P.1.zeros hm]] }
  rw [TauCeti.eval_skewSchurPoly, ← Equiv.sum_comp eqv.symm, Fintype.sum_sigma]
  conv_rhs =>
    rw [Finset.sum_subtype (outer.subdiagrams.filter outer.InterlacedBy) (fun _ ↦ Iff.rfl)]
  refine Fintype.sum_congr _ _ fun ⟨mid, hmid⟩ ↦ ?_
  have hmid' := (Finset.mem_filter.mp hmid).2
  rw [TauCeti.eval_skewSchurPoly, Finset.sum_mul]; refine Fintype.sum_congr _ _ fun P ↦ ?_
  rw [Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ congrArg (x i.castSucc ^ ·) ?_
    simp only [eqv, Equiv.coe_fn_symm_mk, TauCeti.BoundedSkewSSYT.weight_apply,
      TauCeti.SkewSemistandardYoungTableau.content_apply]
    refine congrArg Finset.card (Finset.ext fun ⟨r, c⟩ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells]
    change ((r, c) ∈ outer ∧ (r, c) ∉ inner) ∧
        (if (r, c) ∈ mid then P.1 r c else if (r, c) ∈ outer then m else 0) = i.1 ↔
      ((r, c) ∈ mid ∧ (r, c) ∉ inner) ∧ P.1 r c = i.1
    by_cases hm : (r, c) ∈ mid; · simp [hm, hmid'.le hm]
    have := i.isLt; by_cases ho : (r, c) ∈ outer
    · simp [hm, ho]; omega
    · simp [hm, ho]
  · refine congrArg (x (Fin.last m) ^ ·) ?_
    simp only [eqv, Equiv.coe_fn_symm_mk, TauCeti.BoundedSkewSSYT.weight_apply,
      TauCeti.SkewSemistandardYoungTableau.content_apply, Fin.val_last]
    rw [show ((outer.cells \ inner.cells).filter fun c ↦ (skewSnoc hmid' P).1 c.1 c.2 = m) =
        outer.cells \ mid.cells by
      ext ⟨r, c⟩; simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells]
      change ((r, c) ∈ outer ∧ (r, c) ∉ inner) ∧
          (if (r, c) ∈ mid then P.1 r c else if (r, c) ∈ outer then m else 0) = m ↔
        (r, c) ∈ outer ∧ (r, c) ∉ mid
      by_cases hm : (r, c) ∈ mid
      · rw [ite_eq_left hm]; refine ⟨fun ⟨⟨_, hnin⟩, _⟩ ↦ ?_, fun ⟨_, hnm⟩ ↦ absurd hm hnm⟩
        have := P.entry_lt (Finset.mem_sdiff.mpr
          ⟨(YoungDiagram.mem_cells _).mpr hm, mt (YoungDiagram.mem_cells _).mpr hnin⟩); omega
      · by_cases ho : (r, c) ∈ outer
        · simp [hm, ho, show (r, c) ∉ inner from fun hin ↦ hm (P.1.le hin)]
        · simp [hm, ho], Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hmid'.le)]
private lemma partKet_apply_eq {R : Type*} [CommSemiring R] (lam μ : YoungDiagram) :
    partKet R lam μ = if lam = μ then 1 else 0 := by
  rw [← partInner_partKet_left μ, partInner_partKet]
  by_cases h : lam = μ <;> [simp [h]; simp [h, Ne.symm h]]
private lemma toCompPartFock_partKet {R : Type*} [CommSemiring R] (lam : YoungDiagram) :
    toCompPartFock R (partKet R lam) = compKet R lam := rfl
private lemma dualEnd_gammaPlus_eq {R : Type*} [CommRing R] (y : R) :
    dualEnd (gammaPlus y) = gammaMinus y := rfl
/-- Finite product $\prod_{x \in \mathrm{xs}} \Gamma_+(x)$ on `PartFock R`. -/
noncomputable def gammaPlusListProd {R : Type*} [CommRing R] : List R → PartEnd R
  | [] => 1 | x :: xs => gammaPlus x * gammaPlusListProd xs
theorem gammaPlusListProd_partKet_apply {R : Type*} [CommRing R] (xs : List R)
    (outer inner : YoungDiagram) : gammaPlusListProd xs (partKet R outer) inner =
      MvPolynomial.eval (fun i ↦ xs.get i) (TauCeti.skewSchurPoly xs.length R inner outer) := by
  induction xs generalizing outer inner with
  | nil =>
    change partKet R outer inner = _; by_cases h : inner = outer
    · subst h; simp [partKet_apply_eq]
    · have : IsEmpty (TauCeti.BoundedSkewSSYT 0 inner outer) := ⟨fun T ↦ by
        obtain ⟨c, hc⟩ : (outer.cells \ inner.cells).Nonempty :=
          Finset.sdiff_nonempty.mpr fun hsub ↦
            h (le_antisymm T.1.le (YoungDiagram.cells_subset_iff.mp hsub))
        exact Nat.not_lt_zero _ (T.entry_lt hc)⟩
      simp [partKet_apply_eq, Ne.symm h, TauCeti.eval_skewSchurPoly]
  | cons x xs ih =>
    have hcomm : gammaPlus x * gammaPlusListProd xs = gammaPlusListProd xs * gammaPlus x := by
      clear ih; induction xs with
      | nil => simp [gammaPlusListProd]
      | cons y ys ihs => simp only [gammaPlusListProd]; rw [← mul_assoc, (commute_gammaPlus x y).eq,
          mul_assoc, ihs, mul_assoc]
    rw [gammaPlusListProd, hcomm, mul_apply_eq_comp, gammaPlus_partKet, map_sum,
      Finsupp.finsetSum_apply]
    let x' : Fin (xs.length + 1) → R := Fin.snoc (fun i : Fin xs.length ↦ xs.get i) x
    have hsym : MvPolynomial.eval (fun i : Fin (x :: xs).length ↦ (x :: xs).get i)
          (TauCeti.skewSchurPoly (x :: xs).length R inner outer) =
        MvPolynomial.eval x' (TauCeti.skewSchurPoly (xs.length + 1) R inner outer) := by
      let perm : Equiv.Perm (Fin (xs.length + 1)) := Fin.cycleRange (Fin.last xs.length)
      have hev := congrArg (MvPolynomial.eval (fun i : Fin (xs.length + 1) ↦ (x :: xs).get i))
        (TauCeti.isSymmetric_skewSchurPoly (xs.length + 1) R inner outer perm)
      rw [MvPolynomial.eval_rename] at hev
      refine hev.symm.trans (congrArg (fun f ↦ MvPolynomial.eval f _) (funext fun i ↦ ?_))
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [perm, x']
    rw [hsym, eval_skewSchurPoly_succ]; refine Finset.sum_congr rfl fun mid _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ih mid inner,
      show (x' ∘ Fin.castSucc) = (fun i : Fin xs.length ↦ xs.get i) by funext i; simp [x'],
      show x' (Fin.last xs.length) = x by simp [x'], mul_comm]
/-- Finite ordered action of $\prod_{y \in \mathrm{ys}} \Gamma_-(y)$ on `CompPartFock R`. -/
noncomputable def applyGammaMinusList {R : Type*} [CommRing R] :
    List R → CompPartFock R → CompPartFock R
  | [], Ψ => Ψ | y :: ys, Ψ => gammaMinus y (applyGammaMinusList ys Ψ)
/-- Equational lemma for empty list `applyGammaMinusList []`. -/
theorem applyGammaMinusList_nil {R : Type*} [CommRing R] (Ψ : CompPartFock R) :
    applyGammaMinusList [] Ψ = Ψ := by rfl
/-- Equational lemma for cons `applyGammaMinusList (y :: ys)`. -/
theorem applyGammaMinusList_cons {R : Type*} [CommRing R] (y : R) (ys : List R)
    (Ψ : CompPartFock R) :
    applyGammaMinusList (y :: ys) Ψ = gammaMinus y (applyGammaMinusList ys Ψ) := by rfl
theorem applyGammaMinusList_compKet_apply {R : Type*} [CommRing R] (ys : List R)
    (inner outer : YoungDiagram) : applyGammaMinusList ys (compKet R inner) outer =
      MvPolynomial.eval (fun i ↦ ys.get i) (TauCeti.skewSchurPoly ys.length R inner outer) := by
  have hrev_dual : ∀ (zs : List R) (Ψ : CompPartFock R),
      applyGammaMinusList zs Ψ = dualEnd (gammaPlusListProd zs.reverse) Ψ := fun zs ↦ by
    induction zs with
    | nil => intro Ψ; simp [applyGammaMinusList, gammaPlusListProd]
    | cons y zs ih =>
      have happend : ∀ ws : List R, gammaPlusListProd (ws ++ [y]) =
          gammaPlusListProd ws * gammaPlus y := fun ws ↦ by
        induction ws <;> simp [gammaPlusListProd, *, mul_assoc]
      intro Ψ; rw [applyGammaMinusList, ih Ψ, List.reverse_cons, happend, dualEnd_mul,
        mul_apply_eq_comp, dualEnd_gammaPlus_eq]
  rw [hrev_dual, dualEnd_apply, ← toCompPartFock_partKet, compPair_toCompPartFock, partInner_comm,
    partInner_partKet_left, gammaPlusListProd_partKet_apply]
  let revEquiv : Fin ys.reverse.length ≃ Fin ys.length :=
    (finCongr List.length_reverse).trans Fin.revPerm
  have hsym := congrArg (MvPolynomial.eval (fun i : Fin ys.length ↦ ys.get i))
    (TauCeti.rename_skewSchurPoly inner outer revEquiv)
  rw [MvPolynomial.eval_rename] at hsym
  rw [show (fun i : Fin ys.reverse.length ↦ ys.reverse.get i) =
      (fun i : Fin ys.length ↦ ys.get i) ∘ revEquiv by
    funext i; simp only [Function.comp_apply, List.get_eq_getElem, List.getElem_reverse,
      revEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.revPerm_apply, Fin.val_rev]
    congr 1; omega, hsym]
private lemma evalLoweringFn_toCompPartFock {σ : Type*}
    {L : PartEnd (MvPowerSeries σ ℚ)} (hL : IsFormalLowering L)
    (v : PartFock (MvPowerSeries σ ℚ)) :
    evalLoweringFn L (toCompPartFock _ v) = toCompPartFock _ (L v) := by
  classical
  funext μ; ext d
  change (∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
    coeff d (L (partKet _ lam) μ * v lam)) = coeff d (L v μ)
  have hv : v = ∑ lam ∈ v.support, v lam • partKet (MvPowerSeries σ ℚ) lam := by
    ext ξ; by_cases hξ : ξ ∈ v.support <;>
      simp [partKet_apply_eq, Finsupp.finsetSum_apply, eq_comm, hξ,
        Finsupp.notMem_support_iff.mp]
  conv_rhs => rw [hv, map_sum, Finsupp.finsetSum_apply, map_sum]
  simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm (v _) (L _ μ)]
  rw [← Finset.sum_subset (s₁ := youngDiagramsLeCard (μ.card + d.degree) ∩ v.support)
      Finset.inter_subset_left (fun lam _ hn ↦ by
        rw [Finsupp.notMem_support_iff.mp (fun hs ↦ hn (Finset.mem_inter.mpr ⟨‹_›, hs⟩)),
          mul_zero, map_zero]),
    ← Finset.sum_subset (s₁ := youngDiagramsLeCard (μ.card + d.degree) ∩ v.support)
      Finset.inter_subset_right (fun lam hsupp hn ↦ by
        classical
        have := not_le.mp fun hle ↦ hn (Finset.mem_inter.mpr
          ⟨mem_youngDiagramsLeCard.mpr hle, hsupp⟩)
        rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
        have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
        rw [(hL lam μ).2 p.1 (by omega), zero_mul])]
private lemma compWeightOp_gammaMinus {R : Type*} [CommRing R] (q y : R) (Ψ : CompPartFock R) :
    compWeightOp q (gammaMinus y Ψ) = gammaMinus (q * y) (compWeightOp q Ψ) := by
  funext μ; rw [compWeightOp_apply, gammaMinus_apply, gammaMinus_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  rw [compWeightOp_apply, mul_pow, show q ^ μ.card = q ^ (μ.card - lam.card) * q ^ lam.card by
    rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_card
      (YoungDiagram.cells_subset_iff.mpr (Finset.mem_filter.mp hlam).2.le))]]; ring
private lemma compWeightOp_applyGammaMinusList {R : Type*} [CommRing R] (q : R)
    (ys : List R) (Ψ : CompPartFock R) :
    compWeightOp q (applyGammaMinusList ys Ψ) =
      applyGammaMinusList (ys.map (q * ·)) (compWeightOp q Ψ) := by
  induction ys <;> simp [applyGammaMinusList, compWeightOp_gammaMinus, *]
private lemma evalLoweringFn_gammaPlus_compWeightOp {σ : Type*}
    (x q : MvPowerSeries σ ℚ) (Ψ : CompPartFock (MvPowerSeries σ ℚ))
    (hconv : constantCoeff x = 0 ∨ constantCoeff q = 0) :
    evalLoweringFn (gammaPlus x) (compWeightOp q Ψ) =
      compWeightOp q (evalLoweringFn (gammaPlus (x * q)) Ψ) := by
  have hxq : constantCoeff (x * q) = 0 := by rcases hconv with hx | hq <;> [simp [hx]; simp [hq]]
  have hw_formal : IsFormalLowering (weightOp q) := fun lam ν ↦ ⟨fun h ↦ by
    rw [weightOp_apply, partKet_apply_eq] at h
    by_cases heq : lam = ν <;> [exact heq.symm.le; simp [heq] at h], fun deg hdeg ↦ by
    by_cases heq : lam = ν; · subst heq; simp at hdeg
    · rw [weightOp_apply, partKet_apply_eq, ite_eq_right heq, mul_zero, map_zero]⟩
  have hrhs : compWeightOp q (evalLoweringFn (gammaPlus (x * q)) Ψ) =
      evalLoweringFn (weightOp q * gammaPlus (x * q)) Ψ := by
    rw [← evalLoweringFn_weightOp, ← evalLoweringFn_mul (fun l m ↦ (hw_formal l m).1)
      (fun l m ↦ (isFormalLowering_gammaPlus hxq l m).1)
      (Or.inl ⟨hw_formal, isFormalLowering_gammaPlus hxq⟩)]
  funext μ; ext d; rw [hrhs]; refine Finset.sum_congr rfl fun lam _ ↦ congrArg (coeff d) ?_
  rw [compWeightOp_apply, mul_apply_eq_comp, weightOp_apply, gammaPlus_partKet_apply,
    gammaPlus_partKet_apply]
  split_ifs with hi
  · rw [mul_pow, show q ^ lam.card = q ^ μ.card * q ^ (lam.card - μ.card) by
      rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_card
        (YoungDiagram.cells_subset_iff.mpr hi.le))]]; ring
  · ring
private lemma evalLoweringFn_gammaPlus_applyGammaMinusList {σ : Type*}
    {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0)
    (ys : List (MvPowerSeries σ ℚ)) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    evalLoweringFn (gammaPlus x) (applyGammaMinusList ys Ψ) =
      (ys.map fun y ↦ (1 - x * y)⁻¹).prod •
        applyGammaMinusList ys (evalLoweringFn (gammaPlus x) Ψ) := by
  induction ys with
  | nil => simp [applyGammaMinusList]
  | cons y ys ih => rw [applyGammaMinusList, evalLoweringFn_gammaPlus_gammaMinus x y _ (Or.inl hx),
      ih, map_smul, smul_smul, List.map_cons, List.prod_cons, applyGammaMinusList]

/-- Product $\prod_{u = a}^b q_{-u}$ in `MvPowerSeries (ZMod n) ℚ`. -/
noncomputable def znWindowProd (n : ℕ) (a b : ℤ) : MvPowerSeries (ZMod n) ℚ :=
  ∏ u ∈ Finset.Icc a b, MvPowerSeries.X ((-u : ℤ) : ZMod n)
theorem znWindowProd_def (n : ℕ) (a b : ℤ) :
    znWindowProd n a b = ∏ u ∈ Finset.Icc a b, MvPowerSeries.X ((-u : ℤ) : ZMod n) := by rfl
theorem znWindowProd_cons (n : ℕ) {a b : ℤ} (h : a ≤ b) :
    MvPowerSeries.X ((-a : ℤ) : ZMod n) * znWindowProd n (a + 1) b = znWindowProd n a b := by
  rw [znWindowProd, znWindowProd, show Finset.Icc a b = insert a (Finset.Icc (a + 1) b) by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by rw [Finset.mem_Icc]; omega)]
theorem znWindowProd_gt (n : ℕ) {a b : ℤ} (h : b < a) : znWindowProd n a b = 1 := by
  rw [znWindowProd, Finset.Icc_eq_empty (not_le.mpr h), Finset.prod_empty]
theorem constantCoeff_znWindowProd_of_le (n : ℕ) {a b : ℤ} (h : a ≤ b) :
    constantCoeff (znWindowProd n a b) = 0 := by
  rw [← znWindowProd_cons n h, map_mul, constantCoeff_X, zero_mul]
/-- Normal-ordering denominator $\prod_{a \le s_1 < s_2 \le b,\, \tau(s_1) = 1,\, \tau(s_2) \ne 1}
(1 - \prod_{u = s_1+1}^{s_2} q_{-u})$ in `MvPowerSeries (ZMod n) ℚ`. -/
noncomputable def znCommDen (n : ℕ) (τ : ℤ → ℤ) (a b : ℤ) : MvPowerSeries (ZMod n) ℚ :=
  ∏ p ∈ (Finset.Icc a b ×ˢ Finset.Icc a b).filter (fun p ↦ p.1 < p.2 ∧ τ p.1 = 1 ∧ τ p.2 ≠ 1),
    (1 - znWindowProd n (p.1 + 1) p.2)
theorem znCommDen_def (n : ℕ) (τ : ℤ → ℤ) (a b : ℤ) :
    znCommDen n τ a b =
      ∏ p ∈ (Finset.Icc a b ×ˢ Finset.Icc a b).filter
        (fun p ↦ p.1 < p.2 ∧ τ p.1 = 1 ∧ τ p.2 ≠ 1),
          (1 - znWindowProd n (p.1 + 1) p.2) := by rfl
theorem constantCoeff_znCommDen (n : ℕ) (τ : ℤ → ℤ) (a b : ℤ) :
    constantCoeff (znCommDen n τ a b) = 1 := by
  rw [znCommDen, map_prod]; refine Finset.prod_eq_one fun p hp ↦ ?_
  have hlt := (Finset.mem_filter.mp hp).2.1
  rw [map_sub, map_one, constantCoeff_znWindowProd_of_le n (by omega), sub_zero]
theorem isUnit_znCommDen (n : ℕ) (τ : ℤ → ℤ) (a b : ℤ) : IsUnit (znCommDen n τ a b) :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_znCommDen]; exact isUnit_one)
/-- Arguments accumulated by $\Gamma_-$ operators across a finite window $[M - k, M]$. -/
noncomputable def znMinusArgs (n : ℕ) (τ : ℤ → ℤ) (M : ℤ) : ℕ → List (MvPowerSeries (ZMod n) ℚ)
  | 0 => [1]
  | k + 1 =>
    let s := M - (k + 1 : ℤ)
    let ys' := (znMinusArgs n τ M k).map (MvPowerSeries.X ((-(s + 1) : ℤ) : ZMod n) * ·)
    if τ s = 1 then ys' else 1 :: ys'
/-- Arguments accumulated by $\Gamma_+$ operators across a finite window $[M - k, M]$. -/
noncomputable def znPlusArgs (n : ℕ) (τ : ℤ → ℤ) (M : ℤ) : ℕ → List (MvPowerSeries (ZMod n) ℚ)
  | 0 => []
  | k + 1 =>
    let s := M - (k + 1 : ℤ)
    if τ s = 1 then znWindowProd n (s + 1) M :: znPlusArgs n τ M k else znPlusArgs n τ M k
private lemma ps_mul_inv {σ : Type*} {a b : MvPowerSeries σ ℚ}
    (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  symm; rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [ha, hb]),
    show (a⁻¹ * b⁻¹) * (a * b) = (a⁻¹ * a) * (b⁻¹ * b) by ring,
    MvPowerSeries.inv_mul_cancel _ ha, MvPowerSeries.inv_mul_cancel _ hb, one_mul]
theorem znMinusArgs_eq_filter_map (n : ℕ) {τ : ℤ → ℤ} {M : ℤ} (hM : τ M ≠ 1) (k : ℕ) :
    znMinusArgs n τ M k =
      ((List.range (k + 1)).filter fun j : ℕ ↦ τ (M - (k : ℤ) + (j : ℤ)) ≠ 1).map
        fun j : ℕ ↦ znWindowProd n (M - (k : ℤ) + 1) (M - (k : ℤ) + (j : ℤ)) := by
  induction k with
  | zero => simp [znMinusArgs, List.range_succ, hM, znWindowProd_gt n (by omega : M < M + 1)]
  | succ k ih =>
    set s := M - ((k : ℤ) + 1); have hs1 : s + 1 = M - (k : ℤ) := by omega
    have hmap : (znMinusArgs n τ M k).map (MvPowerSeries.X ((-(s + 1) : ℤ) : ZMod n) * ·) =
        (((List.range (k + 1)).filter fun j : ℕ ↦ τ (M - (k : ℤ) + (j : ℤ)) ≠ 1).map fun j : ℕ ↦
          znWindowProd n (s + 1) (M - (k : ℤ) + (j : ℤ))) := by
      rw [ih, List.map_map]; refine List.map_congr_left fun j hj ↦ ?_
      have := List.mem_range.mp (List.mem_of_mem_filter hj)
      rw [Function.comp_apply, ← znWindowProd_cons n (by omega : s + 1 ≤ M - (k : ℤ) + (j : ℤ)),
        hs1]
    dsimp only [znMinusArgs]
    rw [show M - ((k : ℤ) + 1) = s from rfl, hmap, show M - ↑(k + 1) = s by push_cast; rfl,
      show List.range (k + 1 + 1) = 0 :: (List.range (k + 1)).map (· + 1) from
        List.range_succ_eq_map, List.filter_cons]
    have htail : (((List.range (k + 1)).map (· + 1)).filter fun j : ℕ ↦ τ (s + (j : ℤ)) ≠ 1).map
          (fun j : ℕ ↦ znWindowProd n (s + 1) (s + (j : ℤ))) =
        (((List.range (k + 1)).filter fun j : ℕ ↦ τ (M - (k : ℤ) + (j : ℤ)) ≠ 1).map
          fun j : ℕ ↦ znWindowProd n (s + 1) (M - (k : ℤ) + (j : ℤ))) := by
      rw [List.filter_map, List.map_map, show ((fun j : ℕ ↦ decide (τ (s + (j : ℤ)) ≠ 1)) ∘
          (· + 1)) = (fun j : ℕ ↦ decide (τ (M - (k : ℤ) + (j : ℤ)) ≠ 1)) by
        funext j; dsimp only [Function.comp_apply]; congr 3; push_cast; omega]
      exact List.map_congr_left fun j _ ↦ by
        dsimp only [Function.comp_apply]; congr 1; push_cast; omega
    by_cases hτ : τ s = 1
    · simp only [hτ, Nat.cast_zero, add_zero, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, htail]
    · simp only [hτ, Nat.cast_zero, add_zero, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, htail, znWindowProd_gt n (by omega : s < s + 1)]
theorem znPlusArgs_eq_filter_map (n : ℕ) {τ : ℤ → ℤ} {M : ℤ} (hM : τ M ≠ 1) (k : ℕ) :
    znPlusArgs n τ M k =
      ((List.range (k + 1)).filter fun j : ℕ ↦ τ (M - (k : ℤ) + (j : ℤ)) = 1).map
        fun j : ℕ ↦ znWindowProd n (M - (k : ℤ) + (j : ℤ) + 1) M := by
  induction k with
  | zero => simp [znPlusArgs, List.range_succ, hM]
  | succ k ih =>
    set s := M - ((k : ℤ) + 1); dsimp only [znPlusArgs]
    rw [ih, show M - ((k : ℤ) + 1) = s from rfl, show M - ↑(k + 1) = s by push_cast; rfl,
      show List.range (k + 1 + 1) = 0 :: (List.range (k + 1)).map (· + 1) from
        List.range_succ_eq_map, List.filter_cons]
    have htail : (((List.range (k + 1)).map (· + 1)).filter fun j : ℕ ↦ τ (s + (j : ℤ)) = 1).map
          (fun j : ℕ ↦ znWindowProd n (s + (j : ℤ) + 1) M) =
        (((List.range (k + 1)).filter fun j : ℕ ↦ τ (M - (k : ℤ) + (j : ℤ)) = 1).map
          fun j : ℕ ↦ znWindowProd n (M - (k : ℤ) + (j : ℤ) + 1) M) := by
      rw [List.filter_map, List.map_map, show ((fun j : ℕ ↦ decide (τ (s + (j : ℤ)) = 1)) ∘
          (· + 1)) = (fun j : ℕ ↦ decide (τ (M - (k : ℤ) + (j : ℤ)) = 1)) by
        funext j; dsimp only [Function.comp_apply]; congr 3; push_cast; omega]
      exact List.map_congr_left fun j _ ↦ by
        dsimp only [Function.comp_apply]; congr 2; push_cast; omega
    by_cases hτ : τ s = 1
    · simp only [hτ, Nat.cast_zero, add_zero, decide_true, ↓reduceIte, List.map_cons, htail]
    · simp only [hτ, Nat.cast_zero, add_zero, decide_false, Bool.false_eq_true, ↓reduceIte, htail]
/-- Finite-window transfer ket starting from $\Gamma_-(1)|\mu\rangle$ at $s = M$ down to $M - k$. -/
noncomputable def znStepChain (n : ℕ) (τ : ℤ → ℤ) (M : ℤ) (μ : YoungDiagram) :
    ℕ → CompPartFock (MvPowerSeries (ZMod n) ℚ)
  | 0 => gammaMinus 1 (compKet (MvPowerSeries (ZMod n) ℚ) μ)
  | k + 1 =>
    let s := M - (k + 1 : ℤ)
    let Φ := compWeightOp (MvPowerSeries.X ((-(s + 1) : ℤ) : ZMod n)) (znStepChain n τ M μ k)
    if τ s = 1 then evalLoweringFn (gammaPlus 1) Φ else gammaMinus 1 Φ
/-- Base-case equational lemma `znStepChain ... 0`. -/
theorem znStepChain_zero (n : ℕ) (τ : ℤ → ℤ) (M : ℤ) (μ : YoungDiagram) :
    znStepChain n τ M μ 0 = gammaMinus 1 (compKet (MvPowerSeries (ZMod n) ℚ) μ) := by rfl
/-- Step equational lemma `znStepChain ... (k + 1)`. -/
theorem znStepChain_succ (n : ℕ) (τ : ℤ → ℤ) (M : ℤ) (μ : YoungDiagram) (k : ℕ) :
    znStepChain n τ M μ (k + 1) =
      let s := M - (k + 1 : ℤ)
      let Φ := compWeightOp (MvPowerSeries.X ((-(s + 1) : ℤ) : ZMod n)) (znStepChain n τ M μ k)
      if τ s = 1 then evalLoweringFn (gammaPlus 1) Φ else gammaMinus 1 Φ := by rfl

/-- **Normal-ordering identity for the finite-window $\mathbb{Z}_n$-transfer chain**. -/
theorem znStepChain_eq_normal_form (n : ℕ) {τ : ℤ → ℤ} {M : ℤ} (hM : τ M ≠ 1)
    (μ : YoungDiagram) (k : ℕ) :
    znStepChain n τ M μ k =
      (znCommDen n τ (M - k) M)⁻¹ •
        applyGammaMinusList (znMinusArgs n τ M k)
          (compWeightOp (znWindowProd n (M - k + 1) M)
            (toCompPartFock _ (gammaPlusListProd (znPlusArgs n τ M k) (partKet _ μ)))) := by
  induction k with
  | zero =>
    have hden : znCommDen n τ M M = 1 := Finset.prod_eq_one fun p hp ↦ by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      have h2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
      have hlt := (Finset.mem_filter.mp hp).2.1; omega
    have hw : compWeightOp (1 : PS n) = 1 := by ext Ψ ξ; simp
    simp [znStepChain, znMinusArgs, znPlusArgs, applyGammaMinusList, gammaPlusListProd, hden,
      znWindowProd_gt n (by omega : M < M + 1), hw, toCompPartFock_partKet]
  | succ k ih =>
    set s := M - ((k : ℤ) + 1); set q : PS n := MvPowerSeries.X ((-(s + 1) : ℤ) : ZMod n)
    have hq0 : constantCoeff q = 0 := constantCoeff_X _
    have hqprod : q * znWindowProd n (M - k + 1) M = znWindowProd n (s + 1) M := by
      dsimp only [q]; rw [← znWindowProd_cons n (by omega : s + 1 ≤ M),
        show s + 1 + 1 = M - k + 1 by omega]
    have hcompQ : ∀ Ψ : CompPartFock (PS n),
        compWeightOp q (compWeightOp (znWindowProd n (M - k + 1) M) Ψ) =
          compWeightOp (znWindowProd n (s + 1) M) Ψ := fun Ψ ↦ by
      funext ξ; rw [compWeightOp_apply, compWeightOp_apply, compWeightOp_apply, ← mul_assoc,
        ← mul_pow, hqprod]
    dsimp only [znStepChain]
    rw [show M - ((k : ℤ) + 1) = s from rfl, show M - ↑(k + 1) = s by push_cast; rfl,
      show MvPowerSeries.X ((-(s + 1) : ℤ) : ZMod n) = q from rfl, ih, map_smul]
    by_cases hτ : τ s = 1
    · rw [ite_eq_left hτ]
      set Inner := applyGammaMinusList (znMinusArgs n τ M k)
        (compWeightOp (znWindowProd n (M - k + 1) M)
          (toCompPartFock _ (gammaPlusListProd (znPlusArgs n τ M k) (partKet _ μ))))
      rw [evalLoweringFn_smul (Or.inr (isWeightGradedKet_compWeightOp_of_zero hq0 Inner)),
        evalLoweringFn_gammaPlus_compWeightOp 1 q Inner (Or.inr hq0), one_mul,
        evalLoweringFn_gammaPlus_applyGammaMinusList hq0, map_smul, smul_smul,
        compWeightOp_applyGammaMinusList, evalLoweringFn_gammaPlus_compWeightOp q _ _ (Or.inl hq0),
        hcompQ, hqprod, evalLoweringFn_toCompPartFock
          (isFormalLowering_gammaPlus (constantCoeff_znWindowProd_of_le n (by omega))),
        ← (show znMinusArgs n τ M (k + 1) = (znMinusArgs n τ M k).map (q * ·) by
          simp [znMinusArgs, s, q, hτ]),
        show gammaPlus (znWindowProd n (s + 1) M)
            (gammaPlusListProd (znPlusArgs n τ M k) (partKet _ μ)) =
          gammaPlusListProd (znPlusArgs n τ M (k + 1)) (partKet _ μ) by
          simp [znPlusArgs, s, hτ, gammaPlusListProd]]
      congr 1
      have hprod_eq : ((znMinusArgs n τ M k).map fun y ↦ (1 - q * y)⁻¹).prod =
          (∏ s₂ ∈ (Finset.Icc (M - k) M).filter (fun s₂ ↦ τ s₂ ≠ 1),
            (1 - znWindowProd n (s + 1) s₂))⁻¹ := by
        rw [znMinusArgs_eq_filter_map n hM k, List.map_map]
        let L := (List.range (k + 1)).filter fun j : ℕ ↦ τ (M - (k : ℤ) + (j : ℤ)) ≠ 1
        have hstep : ∀ l : List (PS n), (∀ u ∈ l, constantCoeff u = 1) →
            (l.map Inv.inv).prod = l.prod⁻¹ ∧ constantCoeff l.prod = 1 := fun l hl ↦ by
          induction l with
          | nil => simp
          | cons u l ihl =>
            have hu := hl u List.mem_cons_self
            obtain ⟨ih1, ih2⟩ := ihl fun v hv ↦ hl v (List.mem_cons_of_mem u hv)
            exact ⟨by rw [List.map_cons, List.prod_cons, List.prod_cons, ih1,
              ps_mul_inv (by simp [hu]) (by simp [ih2])], by simp [hu, ih2]⟩
        have hmap_eq : L.map ((fun y ↦ (1 - q * y)⁻¹) ∘
              fun j : ℕ ↦ znWindowProd n (M - k + 1) (M - k + j)) =
            (L.map fun j : ℕ ↦ 1 - znWindowProd n (s + 1) (M - k + j)).map Inv.inv := by
          rw [List.map_map]; refine List.map_congr_left fun j hj ↦ congrArg Inv.inv ?_
          have := List.mem_range.mp (List.mem_of_mem_filter hj)
          dsimp only [Function.comp_apply, q]
          rw [← znWindowProd_cons n (by omega : s + 1 ≤ M - k + j),
            show s + 1 + 1 = M - k + 1 by omega]
        change (L.map ((fun y ↦ (1 - q * y)⁻¹) ∘
          fun j : ℕ ↦ znWindowProd n (M - k + 1) (M - k + j))).prod = _
        rw [hmap_eq, (hstep _ fun u hu ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
          have := List.mem_range.mp (List.mem_of_mem_filter hj)
          rw [map_sub, map_one, constantCoeff_znWindowProd_of_le n (by omega), sub_zero]).1]
        congr 1; rw [← List.prod_toFinset _ (List.nodup_range.filter _)]
        refine Finset.prod_bij (fun j _ ↦ M - k + (j : ℤ))
          (fun j hj ↦ by
            rw [List.mem_toFinset] at hj; have := List.mem_range.mp (List.mem_of_mem_filter hj)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              of_decide_eq_true (List.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun s₂ hs₂ ↦ by
            obtain ⟨hIcc, hne⟩ := Finset.mem_filter.mp hs₂; rw [Finset.mem_Icc] at hIcc
            exact ⟨(s₂ - (M - k)).toNat, by
              rw [List.mem_toFinset, List.mem_filter, List.mem_range]
              exact ⟨by omega, decide_eq_true (by rwa [show M - k + ↑(s₂ - (M - k)).toNat = s₂ by
                omega])⟩, by omega⟩) (fun _ _ ↦ rfl)
      have hsplit : znCommDen n τ s M = znCommDen n τ (M - k) M *
          ∏ s₂ ∈ (Finset.Icc (M - k) M).filter (fun s₂ ↦ τ s₂ ≠ 1),
            (1 - znWindowProd n (s + 1) s₂) := by
        let S_old := (Finset.Icc (M - k) M ×ˢ Finset.Icc (M - k) M).filter
          fun p ↦ p.1 < p.2 ∧ τ p.1 = 1 ∧ τ p.2 ≠ 1
        let S_add := ((Finset.Icc (M - k) M).filter fun s₂ ↦ τ s₂ ≠ 1).map
          ⟨fun s₂ ↦ (s, s₂), fun _ _ h ↦ (Prod.mk.inj h).2⟩
        have hdisj : Disjoint S_old S_add := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
          have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1).1
          obtain ⟨s₂, _, heq⟩ := Finset.mem_map.mp hp2
          have : s = p.1 := congrArg Prod.fst heq; omega
        rw [znCommDen, show (Finset.Icc s M ×ˢ Finset.Icc s M).filter
            (fun p ↦ p.1 < p.2 ∧ τ p.1 = 1 ∧ τ p.2 ≠ 1) = S_old ∪ S_add by
          ext ⟨p1, p2⟩; simp only [S_old, S_add, Finset.mem_union, Finset.mem_filter,
            Finset.mem_product, Finset.mem_Icc, Finset.mem_map]
          refine ⟨fun ⟨⟨hp1, hp2⟩, hlt, ht1, ht2⟩ ↦ ?_, fun h ↦ ?_⟩
          · by_cases hp1s : p1 = s
            · exact Or.inr ⟨p2, ⟨⟨by omega, by omega⟩, ht2⟩, by subst hp1s; rfl⟩
            · exact Or.inl ⟨⟨⟨by omega, hp1.2⟩, ⟨by omega, hp2.2⟩⟩, hlt, ht1, ht2⟩
          · rcases h with ⟨⟨hp1, hp2⟩, hlt, ht1, ht2⟩ | ⟨s₂, ⟨hs2, ht2⟩, heq⟩
            · exact ⟨⟨⟨by omega, hp1.2⟩, ⟨by omega, hp2.2⟩⟩, hlt, ht1, ht2⟩
            · cases heq; exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, hs2.2⟩⟩, by omega, hτ, ht2⟩,
          Finset.prod_union hdisj, ← znCommDen, Finset.prod_map]; rfl
      rw [hprod_eq, hsplit, ps_mul_inv (by rw [constantCoeff_znCommDen]; exact one_ne_zero) (by
        rw [map_prod, Finset.prod_eq_one fun s₂ hs₂ ↦ by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₂).1).1
          rw [map_sub, map_one, constantCoeff_znWindowProd_of_le n (by omega), sub_zero]]
        exact one_ne_zero)]
    · rw [ite_eq_right hτ, map_smul, compWeightOp_applyGammaMinusList, hcompQ,
        show gammaMinus 1 (applyGammaMinusList ((znMinusArgs n τ M k).map (q * ·))
            (compWeightOp (znWindowProd n (s + 1) M)
              (toCompPartFock _ (gammaPlusListProd (znPlusArgs n τ M k) (partKet _ μ))))) =
          applyGammaMinusList (znMinusArgs n τ M (k + 1))
            (compWeightOp (znWindowProd n (s + 1) M)
              (toCompPartFock _ (gammaPlusListProd (znPlusArgs n τ M (k + 1)) (partKet _ μ)))) by
          simp [znMinusArgs, znPlusArgs, s, q, hτ, applyGammaMinusList]]
      congr 2; rw [znCommDen, znCommDen]; congr 1; ext ⟨p1, p2⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hp1, hp2⟩, hlt, ht1, ht2⟩ ↦ ⟨⟨⟨by omega, hp1.2⟩, ⟨by omega, hp2.2⟩⟩,
        hlt, ht1, ht2⟩, fun ⟨⟨hp1, hp2⟩, hlt, ht1, ht2⟩ ↦ by
        have : p1 ≠ s := fun he ↦ hτ (he ▸ ht1)
        exact ⟨⟨⟨by omega, hp1.2⟩, ⟨by omega, hp2.2⟩⟩, hlt, ht1, ht2⟩⟩

/-- Support bound beyond which every slice $\pi_m$ stabilizes to $\lambda'$ or $\mu$. -/
def znLegBound (lam μ ν : YoungDiagram) : ℕ :=
  max (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
theorem znLegBound_def (lam μ ν : YoungDiagram) :
    znLegBound lam μ ν =
      max (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0)) := by rfl

private lemma diagSlice_eq_transpose_of_le {lam μ ν : YoungDiagram}
    (π : Asymptotic3DPartition lam μ ν) {m : ℤ}
    (hm : (znLegBound lam μ ν + π.extraCells.card : ℤ) ≤ m) :
    π.diagSlice m = lam.transpose := by
  have hbR := le_max_right (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
  have hb1 := le_max_left (μ.colLen 0) (ν.rowLen 0)
  have hb2 := le_max_right (μ.colLen 0) (ν.rowLen 0)
  have hν0 : (ν.rowLen 0 : ℤ) ≤ m := by dsimp only [znLegBound] at hm; omega
  have hray : ∀ r, ν.sliceRay m r = (m.toNat + r, r) := fun r ↦ by
    rw [YoungDiagram.sliceRay_def, YoungDiagram.sliceOrigin_def,
      YoungDiagram.bcyDiagCount_eq_zero_of_rowLen_le hν0]; ext <;> dsimp only <;> omega
  ext ⟨r, k⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    Asymptotic3DPartition.rowLen_diagSlice,
    ← Asymptotic3DPartition.mem_iff_lt_colHeight (ν.not_memBCY_sliceRay m r), hray r,
    YoungDiagram.mem_transpose, YoungDiagram.mem_iff_lt_rowLen]
  refine ⟨fun hk ↦ ?_, fun hk ↦ π.leg1_subset ((Asymptotic3DPartition.mem_legCylinder1).mpr hk)⟩
  by_cases hleg : (m.toNat + r, r, k) ∈ Asymptotic3DPartition.legUnion lam μ ν
  · rw [Asymptotic3DPartition.mem_legUnion] at hleg; dsimp only at hleg
    rcases hleg with h1 | h2 | h3
    · exact h1
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by dsimp only [znLegBound] at hm; omega)] at h2
      omega
    · have := ν.rowLen_anti 0 r (Nat.zero_le r); omega
  · have hlt := (π.coords_lt_of_mem_extraCells le_rfl
      (Asymptotic3DPartition.mem_extraCells.mpr ⟨hk, hleg⟩)).1
    dsimp only [znLegBound] at hm hlt; omega

private lemma diagSlice_eq_of_le_neg {lam μ ν : YoungDiagram}
    (π : Asymptotic3DPartition lam μ ν) {m : ℤ}
    (hm : m ≤ -(znLegBound lam μ ν + π.extraCells.card : ℤ)) :
    π.diagSlice m = μ := by
  have hbL := le_max_left (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
  have hb1 := le_max_left (lam.rowLen 0) (ν.colLen 0)
  have hb2 := le_max_right (lam.rowLen 0) (ν.colLen 0)
  have hν0 : m ≤ -(ν.colLen 0 : ℤ) := by dsimp only [znLegBound] at hm; omega
  have hray : ∀ r, ν.sliceRay m r = (r, (-m).toNat + r) := fun r ↦ by
    rw [YoungDiagram.sliceRay_def, YoungDiagram.sliceOrigin_def,
      YoungDiagram.bcyDiagCount_eq_zero_of_le_neg_colLen hν0]; ext <;> dsimp only <;> omega
  ext ⟨r, k⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    Asymptotic3DPartition.rowLen_diagSlice,
    ← Asymptotic3DPartition.mem_iff_lt_colHeight (ν.not_memBCY_sliceRay m r), hray r,
    YoungDiagram.mem_iff_lt_rowLen]
  refine ⟨fun hk ↦ ?_, fun hk ↦ π.leg2_subset ((Asymptotic3DPartition.mem_legCylinder2).mpr hk)⟩
  by_cases hleg : (r, (-m).toNat + r, k) ∈ Asymptotic3DPartition.legUnion lam μ ν
  · rw [Asymptotic3DPartition.mem_legUnion] at hleg; dsimp only at hleg
    rcases hleg with h1 | h2 | h3
    · have := lam.rowLen_anti 0 k (Nat.zero_le k); dsimp only [znLegBound] at hm; omega
    · exact h2
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by dsimp only [znLegBound] at hm; omega)] at h3
      omega
  · have hlt := (π.coords_lt_of_mem_extraCells le_rfl
      (Asymptotic3DPartition.mem_extraCells.mpr ⟨hk, hleg⟩)).2.1
    dsimp only [znLegBound] at hm hlt; omega

/-- Base multidegree of the minimal configuration
$\bot \in \mathrm{Asymptotic3DPartition}(\lambda,\mu,\nu)$ across slices $m \in [-B, B]$. -/
noncomputable def znBaseDeg (n : ℕ) (lam μ ν : YoungDiagram) (B : ℕ) : ZMod n →₀ ℕ :=
  ∑ m ∈ Finset.Icc (-(B : ℤ)) B,
    Finsupp.single (m : ZMod n) ((⊥ : Asymptotic3DPartition lam μ ν).diagSlice m).card
theorem znBaseDeg_def (n : ℕ) (lam μ ν : YoungDiagram) (B : ℕ) :
    znBaseDeg n lam μ ν B =
      ∑ m ∈ Finset.Icc (-(B : ℤ)) B,
        Finsupp.single (m : ZMod n) ((⊥ : Asymptotic3DPartition lam μ ν).diagSlice m).card := by rfl

theorem znBaseDeg_bot_bot (n : ℕ) (ν : YoungDiagram) (B : ℕ) :
    znBaseDeg n ⊥ ⊥ ν B = 0 := by
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hbot : ((⊥ : Asymptotic3DPartition ⊥ ⊥ ν).diagSlice m) = ⊥ := by
    ext ⟨r, k⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      Asymptotic3DPartition.rowLen_diagSlice,
      ← Asymptotic3DPartition.mem_iff_lt_colHeight (ν.not_memBCY_sliceRay m r),
      Asymptotic3DPartition.mem_bot, Asymptotic3DPartition.mem_legUnion, YoungDiagram.rowLen_bot,
      Nat.not_lt_zero, false_or, iff_false]
    exact ν.not_memBCY_sliceRay m r ∘ YoungDiagram.memBCY_iff.mpr
  simp [hbot]

private lemma extraColorFinsupp_add_znBaseDeg_of_maps (n : ℕ) {lam μ ν : YoungDiagram}
    (π : Asymptotic3DPartition lam μ ν) {B : ℕ}
    (hmaps : ∀ x ∈ π.extraCells, (x.1 : ℤ) - (x.2.1 : ℤ) ∈ Finset.Icc (-(B : ℤ)) B) :
    π.extraColorFinsupp (znColoring n) + znBaseDeg n lam μ ν B =
      ∑ m ∈ Finset.Icc (-(B : ℤ)) B, Finsupp.single (m : ZMod n) (π.diagSlice m).card := by
  have hcard_slice : ∀ m : ℤ, (π.diagSlice m).card =
      ((⊥ : Asymptotic3DPartition lam μ ν).diagSlice m).card +
        (π.extraCells.filter fun x ↦ (x.1 : ℤ) - (x.2.1 : ℤ) = m).card := fun m ↦ by
    let embFn (p : ℕ × ℕ) : ℕ × ℕ × ℕ := ((ν.sliceRay m p.1).1, (ν.sliceRay m p.1).2, p.2)
    let emb : ℕ × ℕ ↪ ℕ × ℕ × ℕ :=
      ⟨embFn, fun ⦃p₁ p₂⦄ h ↦ by
        have h1 := congrArg Prod.fst h; have h3 := congrArg (fun x ↦ x.2.2) h
        dsimp only [embFn] at h1 h3; simp only [YoungDiagram.sliceRay_def] at h1; ext <;> omega⟩
    let S₀ := ((⊥ : Asymptotic3DPartition lam μ ν).diagSlice m).cells.map emb
    let S₁ := π.extraCells.filter fun x ↦ (x.1 : ℤ) - (x.2.1 : ℤ) = m
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx₀
      have hmem := (Asymptotic3DPartition.mem_iff_lt_colHeight (ν.not_memBCY_sliceRay m p.1)).mpr
        ((Asymptotic3DPartition.rowLen_diagSlice _ m p.1) ▸
          YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells p).mp hp))
      exact (Asymptotic3DPartition.mem_extraCells.mp (Finset.mem_filter.mp hx₁).1).2
        (Asymptotic3DPartition.mem_bot.mp hmem)
    have hunion : (π.diagSlice m).cells.map emb = S₀ ∪ S₁ := by
      ext x; simp only [S₀, S₁, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        YoungDiagram.mem_cells, Asymptotic3DPartition.mem_extraCells]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨p, hp, rfl⟩
        have hp' := (Asymptotic3DPartition.rowLen_diagSlice _ m p.1) ▸
          YoungDiagram.mem_iff_lt_rowLen.mp hp
        have hπ := (Asymptotic3DPartition.mem_iff_lt_colHeight
          (ν.not_memBCY_sliceRay m p.1)).mpr hp'
        by_cases hleg : emb p ∈ Asymptotic3DPartition.legUnion lam μ ν
        · have hbot := (Asymptotic3DPartition.mem_iff_lt_colHeight
            (ν.not_memBCY_sliceRay m p.1)).mp (Asymptotic3DPartition.mem_bot.mpr hleg)
          exact Or.inl ⟨p, YoungDiagram.mem_iff_lt_rowLen.mpr
            ((Asymptotic3DPartition.rowLen_diagSlice _ m p.1).symm ▸ hbot), rfl⟩
        · exact Or.inr ⟨⟨hπ, hleg⟩, ν.fst_sub_snd_sliceRay m p.1⟩
      · rcases h with ⟨p, hp, rfl⟩ | ⟨⟨hπ, hnot⟩, hm⟩
        · have hp' := (Asymptotic3DPartition.rowLen_diagSlice _ m p.1) ▸
            YoungDiagram.mem_iff_lt_rowLen.mp hp
          have hbot := Asymptotic3DPartition.mem_bot.mp
            ((Asymptotic3DPartition.mem_iff_lt_colHeight (ν.not_memBCY_sliceRay m p.1)).mpr hp')
          have hπ := (Asymptotic3DPartition.mem_iff_lt_colHeight
            (ν.not_memBCY_sliceRay m p.1)).mp (π.legUnion_subset hbot)
          exact ⟨p, YoungDiagram.mem_iff_lt_rowLen.mpr
            ((Asymptotic3DPartition.rowLen_diagSlice _ m p.1).symm ▸ hπ), rfl⟩
        · have hnot3 : ¬ ν.memBCY (x.1, x.2.1) := fun h3 ↦ hnot
            (Asymptotic3DPartition.mem_legUnion.mpr
              (Or.inr (Or.inr (YoungDiagram.memBCY_iff.mp h3))))
          have hray : ν.sliceRay m (min x.1 x.2.1 - ν.bcyDiagCount m) = (x.1, x.2.1) := by
            simpa only [hm] using ν.sliceRay_sub_bcyDiagCount hnot3
          refine ⟨(min x.1 x.2.1 - ν.bcyDiagCount m, x.2.2), ?_,
            show embFn _ = x by dsimp only [embFn]; rw [hray]⟩
          rw [YoungDiagram.mem_iff_lt_rowLen, Asymptotic3DPartition.rowLen_diagSlice, hray]
          exact (Asymptotic3DPartition.mem_iff_lt_colHeight hnot3).mp hπ
    have hc := congrArg Finset.card hunion
    rwa [Finset.card_map, Finset.card_union_of_disjoint hdisj, Finset.card_map] at hc
  have hextra : π.extraColorFinsupp (znColoring n) =
      ∑ m ∈ Finset.Icc (-(B : ℤ)) B, Finsupp.single (m : ZMod n)
        (π.extraCells.filter fun x ↦ (x.1 : ℤ) - (x.2.1 : ℤ) = m).card := by
    rw [Asymptotic3DPartition.extraColorFinsupp_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcongr : ∀ x ∈ π.extraCells.filter (fun x ↦ (x.1 : ℤ) - (x.2.1 : ℤ) = m),
        Finsupp.single (znColoring n x) (1 : ℕ) = Finsupp.single (m : ZMod n) 1 := fun x hx ↦ by
      have hm := congrArg (Int.cast (R := ZMod n)) (Finset.mem_filter.mp hx).2
      push_cast at hm; rw [znColoring_apply, hm]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hextra, znBaseDeg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm, ← Finsupp.single_add, ← hcard_slice m]

private lemma sigma_subtype_ext {α β : Type*} {P : α → β → Prop}
    {p q : (a : α) × {b : β // P a b}} (ha : p.1 = q.1) (hb : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨a₁, b₁, h₁⟩; rcases q with ⟨a₂, b₂, h₂⟩
  dsimp only at ha hb; subst ha hb; rfl

private def znChainSet (n : ℕ) (τ : ℤ → ℤ) (B : ℤ) (μ : YoungDiagram)
    (k : ℕ) (ξ : YoungDiagram) (d' : ZMod n →₀ ℕ) : Set (ℤ → YoungDiagram) :=
  {η | (∀ m < -B, η m = μ) ∧ (∀ m, (k : ℤ) - B ≤ m → η m = ξ) ∧
    (∀ m, -B ≤ m → m ≤ (k : ℤ) - B →
      YoungDiagram.SignedInterlaced (τ (-m)) (η m) (η (m - 1))) ∧
    (∑ m ∈ Finset.Ico (-B) ((k : ℤ) - B), Finsupp.single (m : ZMod n) (η m).card) = d'}

private lemma finite_and_coeff_znStepChain_eq_card_znChainSet (n : ℕ) {τ : ℤ → ℤ}
    (hτ_pair : ∀ s, τ s = 1 ∨ τ s = -1) {B : ℤ} (hB : τ B = -1)
    (μ : YoungDiagram) : ∀ (k : ℕ) (ξ : YoungDiagram) (d' : ZMod n →₀ ℕ),
      Set.Finite (znChainSet n τ B μ k ξ d') ∧
        coeff d' (znStepChain n τ B μ k ξ) = (Nat.card (znChainSet n τ B μ k ξ d') : ℚ)
  | 0, ξ, d' => by
    classical
    let η₀ : ℤ → YoungDiagram := fun m ↦ if m < -B then μ else ξ
    have hset : znChainSet n τ B μ 0 ξ d' = if ξ.InterlacedBy μ ∧ d' = 0 then {η₀} else ∅ := by
      ext η; simp only [znChainSet, Set.mem_ofPred, Nat.cast_zero, zero_sub, Finset.Ico_self,
        Finset.sum_empty]
      by_cases hcond : ξ.InterlacedBy μ ∧ d' = 0
      · rw [ite_eq_left hcond]; refine ⟨fun ⟨h1, h2, _, _⟩ ↦ Set.mem_singleton_iff.mpr <|
          funext fun m ↦ by
            dsimp only [η₀]; split_ifs with hm <;> [exact h1 m hm; exact h2 m (by omega)],
          fun hη ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hη]
        refine ⟨fun m hm ↦ ite_eq_left hm, fun m hm ↦ ite_eq_right (by omega),
          fun m hm1 hm2 ↦ ?_, hcond.2.symm⟩
        have hm : m = -B := by omega
        subst hm; rw [neg_neg, hB, YoungDiagram.signedInterlaced_neg_one]
        dsimp only [η₀]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact hcond.1
      · rw [ite_eq_right hcond]; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, hs, hd⟩; apply hcond; refine ⟨?_, hd.symm⟩
        have hB0 := hs (-B) le_rfl le_rfl
        rwa [neg_neg, hB, h2 (-B) le_rfl, h1 (-B - 1) (by omega),
          YoungDiagram.signedInterlaced_neg_one] at hB0
    rw [hset]; dsimp only [znStepChain]; rw [gammaMinus_compKet]
    by_cases h : ξ.InterlacedBy μ
    · by_cases hd0 : d' = 0
      · rw [ite_eq_left ⟨h, hd0⟩, ite_eq_left h, hd0, one_pow, coeff_one]
        exact ⟨Set.finite_singleton _, by simp⟩
      · rw [ite_eq_right (not_and_of_not_right _ hd0), ite_eq_left h, one_pow, coeff_one]
        exact ⟨Set.finite_empty, by simp [hd0]⟩
    · rw [ite_eq_right (not_and_of_not_left _ h), ite_eq_right h, map_zero]
      exact ⟨Set.finite_empty, by simp⟩
  | k + 1, ξ, d' => by
    classical
    set m₀ : ℤ := (k : ℤ) - B; set s : ℤ := B - ((k : ℤ) + 1)
    set c : ZMod n := (m₀ : ZMod n); set q : PS n := MvPowerSeries.X c
    have htop_eq : ((k + 1 : ℕ) : ℤ) - B = m₀ + 1 := by dsimp only [m₀]; push_cast; ring
    have hqc : MvPowerSeries.X ((-(s + 1) : ℤ) : ZMod n) = q := by
      dsimp only [q, c, m₀, s]; congr 1; push_cast; ring
    have hIco : Finset.Ico (-B) (m₀ + 1) = insert m₀ (Finset.Ico (-B) m₀) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; dsimp only [m₀]; omega
    have hsum_Ico : ∀ f : ℤ → (ZMod n →₀ ℕ),
        ∑ m ∈ Finset.Ico (-B) (m₀ + 1), f m = (∑ m ∈ Finset.Ico (-B) m₀, f m) + f m₀ :=
      fun f ↦ by rw [hIco, Finset.sum_insert (by simp), add_comm]
    have hq_pow : ∀ m : ℕ, q ^ m = monomial (Finsupp.single c m) 1 := fun m ↦ by
      dsimp only [q]; induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, ihm, X_def, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    have hq_coeff : ∀ (ζ : YoungDiagram) (g : PS n), coeff d' (q ^ ζ.card * g) =
        if Finsupp.single c ζ.card ≤ d' then coeff (d' - Finsupp.single c ζ.card) g else 0 :=
      fun ζ g ↦ by
        rw [hq_pow, coeff_mul]; by_cases hle : Finsupp.single c ζ.card ≤ d'
        · rw [ite_eq_left hle, Finset.sum_eq_single
            (Finsupp.single c ζ.card, d' - Finsupp.single c ζ.card)
            (fun p _ hp ↦ by
              rw [coeff_monomial]; split_ifs with heq
              · exfalso; apply hp; ext1; · exact heq
                have hsum := Finset.mem_antidiagonal.mp ‹_›
                rw [heq] at hsum; exact (tsub_eq_of_eq_add_rev hsum.symm).symm
              · exact zero_mul _)
            (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)) hnot),
            coeff_monomial_same, one_mul]
        · rw [ite_eq_right hle]; refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [coeff_monomial]; split_ifs with heq
          · exfalso; apply hle; rw [← Finset.mem_antidiagonal.mp hp, heq]; exact le_self_add
          · exact zero_mul _
    let I := (youngDiagramsLeCard d'.degree).filter fun ζ ↦
      (if τ s = 1 then ζ.InterlacedBy ξ else ξ.InterlacedBy ζ) ∧ Finsupp.single c ζ.card ≤ d'
    have hstep_iff : ∀ ζ : YoungDiagram,
        (if τ s = 1 then ζ.InterlacedBy ξ else ξ.InterlacedBy ζ) ↔
          YoungDiagram.SignedInterlaced (τ s) ξ ζ := fun ζ ↦ by
      rcases hτ_pair s with h1 | h2
      · simp [h1, YoungDiagram.signedInterlaced_one]
      · simp [h2, YoungDiagram.signedInterlaced_neg_one]
    have hlhs : coeff d' (znStepChain n τ B μ (k + 1) ξ) =
        ∑ ζ ∈ I, coeff (d' - Finsupp.single c ζ.card) (znStepChain n τ B μ k ζ) := by
      dsimp only [znStepChain]; rw [show B - (k + 1 : ℤ) = s from rfl, hqc]
      have hrw : ∀ ζ ∈ I, coeff d' (q ^ ζ.card * znStepChain n τ B μ k ζ) =
          coeff (d' - Finsupp.single c ζ.card) (znStepChain n τ B μ k ζ) := fun ζ hζ ↦ by
        rw [hq_coeff, ite_eq_left (Finset.mem_filter.mp hζ).2.2]
      rw [← Finset.sum_congr rfl hrw]; by_cases hτ : τ s = 1
      · rw [ite_eq_left hτ]
        change (∑ ζ ∈ youngDiagramsLeCard (ξ.card + d'.degree),
          coeff d' (gammaPlus 1 (partKet _ ζ) ξ * compWeightOp q (znStepChain n τ B μ k) ζ)) = _
        simp_rw [compWeightOp_apply]
        rw [← Finset.sum_subset (s₁ := I) (fun ζ hζ ↦ mem_youngDiagramsLeCard.mpr <|
            (mem_youngDiagramsLeCard.mp (Finset.mem_filter.mp hζ).1).trans (Nat.le_add_left _ _))
          fun ζ _ hn ↦ by
            rw [gammaPlus_partKet_apply]; split_ifs with hi
            · rw [one_pow, one_mul, hq_coeff]; split_ifs with hle; swap; · rfl
              exfalso; apply hn; refine Finset.mem_filter.mpr ⟨mem_youngDiagramsLeCard.mpr ?_,
                by rwa [ite_eq_left hτ], hle⟩
              have := Finsupp.degree_mono hle; rwa [Finsupp.degree_single] at this
            · simp]
        refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
        have hi : ζ.InterlacedBy ξ := by
          have h := (Finset.mem_filter.mp hζ).2.1; rwa [ite_eq_left hτ] at h
        rw [gammaPlus_partKet_apply, ite_eq_left hi, one_pow, one_mul]
      · rw [ite_eq_right hτ, gammaMinus_apply, map_sum]
        simp_rw [one_pow, one_mul, compWeightOp_apply]
        exact (Finset.sum_subset (fun ζ hζ ↦ by
          have hi : ξ.InterlacedBy ζ := by
            have h := (Finset.mem_filter.mp hζ).2.1; rwa [ite_eq_right hτ] at h
          exact Finset.mem_filter.mpr ⟨YoungDiagram.mem_subdiagrams.mpr hi.le, hi⟩)
          fun ζ hζ hn ↦ by
            rw [hq_coeff]; split_ifs with hle; swap; · rfl
            exfalso; apply hn; refine Finset.mem_filter.mpr ⟨mem_youngDiagramsLeCard.mpr ?_,
              by rw [ite_eq_right hτ]; exact (Finset.mem_filter.mp hζ).2, hle⟩
            have := Finsupp.degree_mono hle; rwa [Finsupp.degree_single] at this).symm
    let ih := fun ζ : I ↦
      finite_and_coeff_znStepChain_eq_card_znChainSet n hτ_pair hB μ k ζ.1
        (d' - Finsupp.single c ζ.1.card)
    let trunc (η : ℤ → YoungDiagram) (m : ℤ) : YoungDiagram := if m₀ ≤ m then η m₀ else η m
    let extC (η' : ℤ → YoungDiagram) (m : ℤ) : YoungDiagram := if m₀ + 1 ≤ m then ξ else η' m
    have htrunc_le : ∀ (η : ℤ → YoungDiagram) {m : ℤ}, m ≤ m₀ → trunc η m = η m :=
      fun η {m} hm ↦ by dsimp only [trunc]; split_ifs with h <;> [exact congrArg η (by omega); rfl]
    have heqv : znChainSet n τ B μ (k + 1) ξ d' ≃
        (ζ : I) × znChainSet n τ B μ k ζ.1 (d' - Finsupp.single c ζ.1.card) :=
      { toFun := fun u ↦
          ⟨⟨u.1 m₀, by
            rcases u with ⟨η, _, h2, hs, hd⟩
            have hsum : (∑ m ∈ Finset.Ico (-B) m₀, Finsupp.single (m : ZMod n) (η m).card) +
                Finsupp.single c (η m₀).card = d' := by rwa [htop_eq, hsum_Ico] at hd
            have hle : Finsupp.single c (η m₀).card ≤ d' := hsum ▸ le_add_self
            have hcard : (η m₀).card ≤ d'.degree := by
              have := Finsupp.degree_mono hle; rwa [Finsupp.degree_single] at this
            have htop := hs (m₀ + 1) (by dsimp only [m₀]; omega) (by rw [htop_eq])
            rw [show -(m₀ + 1) = s by omega, h2 (m₀ + 1) (by rw [htop_eq]), add_sub_cancel_right,
              ← hstep_iff] at htop
            exact Finset.mem_filter.mpr ⟨mem_youngDiagramsLeCard.mpr hcard, htop, hle⟩⟩,
          ⟨trunc u.1, by
            rcases u with ⟨η, h1, _, hs, hd⟩
            have hsum : (∑ m ∈ Finset.Ico (-B) m₀, Finsupp.single (m : ZMod n) (η m).card) +
                Finsupp.single c (η m₀).card = d' := by rwa [htop_eq, hsum_Ico] at hd
            refine ⟨fun m hm ↦ ?_, fun m hm ↦ ite_eq_left hm, fun m hm1 hm2 ↦ ?_, ?_⟩
            · rw [htrunc_le η (by dsimp only [m₀]; omega)]; exact h1 m hm
            · rw [htrunc_le η hm2, htrunc_le η (by omega)]; exact hs m hm1 (by rw [htop_eq]; omega)
            · rw [Finset.sum_congr rfl fun m hm ↦ by
                rw [htrunc_le η (by have := (Finset.mem_Ico.mp hm).2; omega)]]
              exact eq_tsub_of_add_eq hsum⟩⟩
        invFun := fun q ↦
          ⟨extC q.2.1, by
            rcases q with ⟨⟨ζ, hζ⟩, ⟨η', h1, h2, hs, hd⟩⟩
            obtain ⟨_, htop, hle⟩ := Finset.mem_filter.mp hζ
            have hext_le : ∀ {m : ℤ}, m ≤ m₀ → extC η' m = η' m := fun hm ↦ ite_eq_right (by omega)
            refine ⟨fun m hm ↦ by rw [hext_le (by dsimp only [m₀]; omega)]; exact h1 m hm,
              fun m hm ↦ ite_eq_left (by rw [htop_eq] at hm; exact hm), fun m hm1 hm2 ↦ ?_, ?_⟩
            · rw [htop_eq] at hm2; by_cases heq : m = m₀ + 1
              · subst heq; dsimp only [extC]; rw [show -(m₀ + 1) = s by omega, ite_eq_left le_rfl,
                  add_sub_cancel_right, ite_eq_right (by omega), h2 m₀ le_rfl]
                exact (hstep_iff ζ).mp htop
              · rw [hext_le (by omega), hext_le (by omega)]; exact hs m hm1 (by omega)
            · rw [htop_eq, hsum_Ico, Finset.sum_congr rfl fun m hm ↦ by
                  rw [hext_le (by have := (Finset.mem_Ico.mp hm).2; omega)],
                hext_le le_rfl, h2 m₀ le_rfl, hd, tsub_add_cancel_of_le hle]⟩
        left_inv := fun ⟨η, _, h2, _, _⟩ ↦ Subtype.ext <| funext fun m ↦ by
          by_cases hm : m₀ + 1 ≤ m
          · exact (ite_eq_left hm).trans (h2 m (by rw [htop_eq]; exact hm)).symm
          · exact (ite_eq_right hm).trans (htrunc_le η (by omega))
        right_inv := fun ⟨⟨ζ, _⟩, ⟨η', _, h2, _, _⟩⟩ ↦ by
          have hm0 : extC η' m₀ = ζ := (ite_eq_right (by omega)).trans (h2 m₀ le_rfl)
          refine sigma_subtype_ext (Subtype.ext hm0) (funext fun m ↦ ?_)
          dsimp only [trunc]; split_ifs with hm
          · exact hm0.trans (h2 m hm).symm
          · exact ite_eq_right (by omega) }
    have : ∀ ζ : I, Fintype (znChainSet n τ B μ k ζ.1 (d' - Finsupp.single c ζ.1.card)) :=
      fun ζ ↦ (ih ζ).1.fintype
    refine ⟨Finite.of_equiv _ heqv.symm, ?_⟩
    rw [hlhs, Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum,
      ← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun ζ _ ↦ by rw [(ih ζ).2, Nat.card_eq_fintype_card]

/-- **Multidegree extraction identity**: for $B > \mathrm{znLegBound}(\lambda,\mu,\nu) + \deg d$,
the coefficient $[q^d] \widetilde{P}^{\mathbb{Z}_n}_{\lambda\mu\nu}$ equals the coefficient at
$d + \mathrm{znBaseDeg}$ of the finite-window vertex-operator ket `znStepChain`. -/
theorem coeff_extraPartitionSeries_eq_znStepChain (n : ℕ) (lam μ ν : YoungDiagram)
    {d : ZMod n →₀ ℕ} {B : ℕ} (hB : znLegBound lam μ ν + d.degree < B) :
    coeff d (extraPartitionSeries (znColoring n) lam μ ν) =
      coeff (d + znBaseDeg n lam μ ν B)
        (znStepChain n ν.transpose.edgeSeq B μ (2 * B + 1) lam.transpose) := by
  classical
  set d' := d + znBaseDeg n lam μ ν B
  have hbL := le_max_left (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
  have hbR := le_max_right (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
  have hbL2 := le_max_right (lam.rowLen 0) (ν.colLen 0)
  have hbR2 := le_max_right (μ.colLen 0) (ν.rowLen 0)
  have hB_neg : ν.transpose.edgeSeq B = -1 := YoungDiagram.edgeSeq_eq_neg_one_of_ge <| by
    rw [YoungDiagram.rowLen_transpose]; dsimp only [znLegBound] at hB; omega
  have htop_int : ((2 * B + 1 : ℕ) : ℤ) - (B : ℤ) = (B : ℤ) + 1 := by push_cast; ring
  have hIco_eq : Finset.Ico (-(B : ℤ)) (((2 * B + 1 : ℕ) : ℤ) - B) = Finset.Icc (-(B : ℤ)) B := by
    rw [htop_int]; ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [(finite_and_coeff_znStepChain_eq_card_znChainSet n ν.transpose.edgeSeq_mem_pair hB_neg μ
      (2 * B + 1) lam.transpose d').2, coeff_extraPartitionSeries]
  congr 1; refine Nat.card_congr
    { toFun := fun u ↦ ⟨u.1.diagSlice, ?_⟩
      invFun := fun v ↦
        have hchain : Asymptotic3DPartition.IsDiagSliceChain lam μ ν v.1 := by
          rcases v with ⟨η, h1, h2, hs, _⟩; dsimp only
          rw [Asymptotic3DPartition.isDiagSliceChain_def]
          refine ⟨fun m ↦ ?_, ⟨(B : ℤ) + 1, fun m hm ↦ h2 m (by rw [htop_int]; exact hm)⟩,
            ⟨-(B : ℤ) - 1, fun m hm ↦ h1 m (by omega)⟩⟩
          by_cases hm1 : m < -(B : ℤ)
          · rw [h1 m hm1, h1 (m - 1) (by omega), YoungDiagram.edgeSeq_eq_neg_one_of_ge (by
              rw [YoungDiagram.rowLen_transpose]; dsimp only [znLegBound] at hB; omega),
              YoungDiagram.signedInterlaced_neg_one]
            exact YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one.mpr
              ⟨le_rfl, fun _ ↦ by omega⟩
          · by_cases hm2 : m ≤ (B : ℤ) + 1
            · exact hs m (by omega) (by rw [htop_int]; exact hm2)
            · rw [h2 m (by rw [htop_int]; omega), h2 (m - 1) (by rw [htop_int]; omega),
                YoungDiagram.edgeSeq_eq_one_of_lt (by
                  rw [YoungDiagram.colLen_transpose]; dsimp only [znLegBound] at hB; omega),
                YoungDiagram.signedInterlaced_one]
              exact YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one.mpr
                ⟨le_rfl, fun _ ↦ by omega⟩
        ⟨(Asymptotic3DPartition.diagSliceEquiv lam μ ν).symm ⟨v.1, hchain⟩, ?_⟩
      left_inv := fun u ↦ Subtype.ext <| by
        dsimp only
        apply (Asymptotic3DPartition.diagSliceEquiv lam μ ν).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (funext fun m ↦ (Asymptotic3DPartition.diagSliceEquiv_apply u.1 m).symm)
      right_inv := fun v ↦ Subtype.ext <| funext fun m ↦ by
        dsimp only
        rw [← Asymptotic3DPartition.diagSliceEquiv_apply, Equiv.apply_symm_apply] }
  · rcases u with ⟨π, hπ⟩; dsimp only
    have hcard : π.extraCells.card = d.degree := by
      rw [← π.degree_extraColorFinsupp (znColoring n), hπ]
    have hsum := extraColorFinsupp_add_znBaseDeg_of_maps n π (B := B) fun x hx ↦ by
      obtain ⟨_, _, _⟩ := π.coords_lt_of_mem_extraCells le_rfl hx
      rw [Finset.mem_Icc]; dsimp only [znLegBound] at hB; omega
    have hds := π.isDiagSliceChain_diagSlice
    rw [Asymptotic3DPartition.isDiagSliceChain_def] at hds
    exact ⟨fun m hm ↦ diagSlice_eq_of_le_neg π (by omega),
      fun m hm ↦ diagSlice_eq_transpose_of_le π (by rw [htop_int] at hm; omega),
      fun m _ _ ↦ hds.1 m, by rw [hIco_eq, ← hsum, hπ]⟩
  · rcases v with ⟨η, h1, h2, hs, hd⟩; dsimp only
    set π := (Asymptotic3DPartition.diagSliceEquiv lam μ ν).symm ⟨η, _⟩
    have hslice : π.diagSlice = η := funext fun m ↦
      (Asymptotic3DPartition.diagSliceEquiv_apply π m).symm.trans
        (congrFun (congrArg Subtype.val
          ((Asymptotic3DPartition.diagSliceEquiv lam μ ν).apply_symm_apply _)) m)
    have hsum := extraColorFinsupp_add_znBaseDeg_of_maps n π (B := B) fun x hx ↦ by
      obtain ⟨hπ, hnot⟩ := Asymptotic3DPartition.mem_extraCells.mp hx
      have hnot3 : ¬ ν.memBCY (x.1, x.2.1) := fun h3 ↦ hnot
        (Asymptotic3DPartition.mem_legUnion.mpr (Or.inr (Or.inr (YoungDiagram.memBCY_iff.mp h3))))
      set m := (x.1 : ℤ) - (x.2.1 : ℤ); set r := min x.1 x.2.1 - ν.bcyDiagCount m
      have hray : ν.sliceRay m r = (x.1, x.2.1) := ν.sliceRay_sub_bcyDiagCount hnot3
      have hk : x.2.2 < (η m).rowLen r := by
        rw [← hslice, Asymptotic3DPartition.rowLen_diagSlice, hray]
        exact (Asymptotic3DPartition.mem_iff_lt_colHeight hnot3).mp hπ
      rw [Finset.mem_Icc]; by_contra hout; by_cases hgt : (B : ℤ) < m
      · rw [h2 m (by rw [htop_int]; omega), YoungDiagram.rowLen_transpose] at hk
        have h1' : ν.sliceRay m r = (m.toNat + r, r) := by
          rw [YoungDiagram.sliceRay_def, YoungDiagram.sliceOrigin_def,
            YoungDiagram.bcyDiagCount_eq_zero_of_rowLen_le
              (by dsimp only [znLegBound] at hB; omega)]
          ext <;> dsimp only <;> omega
        rw [h1'] at hray
        have hr : r = x.2.1 := congrArg Prod.snd hray; rw [hr] at hk
        exact hnot (Asymptotic3DPartition.mem_legUnion.mpr (Or.inl
          (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hk))))
      · rw [h1 m (by omega)] at hk
        have h1' : ν.sliceRay m r = (r, (-m).toNat + r) := by
          rw [YoungDiagram.sliceRay_def, YoungDiagram.sliceOrigin_def,
            YoungDiagram.bcyDiagCount_eq_zero_of_le_neg_colLen
              (by dsimp only [znLegBound] at hB; omega)]
          ext <;> dsimp only <;> omega
        rw [h1'] at hray
        have hr : r = x.1 := congrArg Prod.fst hray; rw [hr] at hk
        exact hnot (Asymptotic3DPartition.mem_legUnion.mpr (Or.inr (Or.inl hk)))
    rw [hslice, ← hIco_eq, hd] at hsum; exact add_right_cancel hsum

end WindowTransferMatrix

end Papers.arxiv_2512_24196
