module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Bardyla, L. Elliott, J. D. Mitchell, Y.
   Péresse, "A note on intrinsic topologies of groups", arXiv:2506.11500,
   https://arxiv.org/abs/2506.11500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2506_11500.«SymHausdorffMarkov»

import PaperLib.GroupTheory.Perm.FinitaryTopology

/-!
# Counterexample to Lemma 4.2 when $x = y$ (`setwiseStabilizerPair_self_not_isClosed`)

Lemma 4.2 (`\label{sstab(x,y) closed}`, lines 795–803 of
`Group_paper__Serhii_version___1_.tex`, `arXiv:2506.11500v1`)
states that $\mathrm{Sym}(X)_{\{x, y\}}$ is closed in
$(\mathrm{Sym}(X), \mathfrak{Z}(\mathrm{Sym}(X)))$ for all $x, y \in X$, using the transposition
$\phi_{x, y}$ swapping $x$ and $y$.

When $x = y$, $\phi_{x, x} = \mathrm{id}_X$ is central, while
$\mathrm{Sym}(X)_{\{x, x\}} = U_{x, x}$ is proper and dense in
$(\mathrm{Sym}(X), \mathfrak{Z}(\mathrm{Sym}(X)))$ for every infinite set $X$. This module proves
`setwiseStabilizerPair_self_not_isClosed` on `Equiv.Perm ℕ` at `x = y = 0`.
-/

@[expose] public section

open PaperLib Set Topology

namespace Papers.arxiv_2506_11500

section SetwiseStabilizerCounterexample

private def definedSuffixCount {X : Type*} {G : Subgroup (Equiv.Perm X)}
    (b : X ≃. X) (x : X) : List G → ℕ
  | [] => 0
  | _ :: tl =>
    definedSuffixCount b x tl +
      match evalCoeffsRight b tl x with
      | none => 0
      | some u =>
        match b u with
        | none => 0
        | some _ => 1

private lemma definedSuffixCount_le_length {X : Type*} {G : Subgroup (Equiv.Perm X)}
    (b : X ≃. X) (x : X) : ∀ cs : List G, definedSuffixCount b x cs ≤ cs.length
  | [] => le_rfl
  | _ :: tl => by
    dsimp only [definedSuffixCount, List.length_cons]
    have ih := definedSuffixCount_le_length b x tl
    cases evalCoeffsRight b tl x with
    | none => simp; omega
    | some u =>
      dsimp only
      cases b u <;> simp <;> omega

private lemma definedSuffixCount_mono {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {b b' : X ≃. X} (hsub : ∀ u v : X, b u = some v → b' u = some v) (x : X) :
    ∀ cs : List G, definedSuffixCount b x cs ≤ definedSuffixCount b' x cs
  | [] => le_rfl
  | _ :: tl => by
    dsimp only [definedSuffixCount]
    have ih := definedSuffixCount_mono hsub x tl
    have hmon := evalCoeffsRight_mono hsub tl x
    rcases hev : evalCoeffsRight b tl x with _ | u
    · dsimp only
      cases evalCoeffsRight b' tl x with
      | none => simp; omega
      | some u' =>
        dsimp only
        cases b' u' <;> simp <;> omega
    · rw [hmon u hev]
      dsimp only
      rcases hbu : b u with _ | v
      · cases b' u <;> simp <;> omega
      · rw [hsub u v hbu]
        simp only
        omega

private lemma definedSuffixCount_strict_of_suffix {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {b b' : X ≃. X} (hsub : ∀ u v : X, b u = some v → b' u = some v)
    (a : G) (c : G) (tl : List G) (q q' x : X)
    (hq_eval : evalCoeffsRight b (c :: tl) x = some q)
    (hq_none : b q = none) (hq'_some : b' q = some q') :
    ∀ cs : List G, a :: c :: tl <:+ cs →
      definedSuffixCount b x cs < definedSuffixCount b' x cs
  | [], hsuf => by
    obtain ⟨pre, hpre⟩ := hsuf
    cases pre <;> simp at hpre
  | d :: rest, hsuf => by
    dsimp only [definedSuffixCount]
    have hle := definedSuffixCount_mono hsub x rest
    rcases List.suffix_cons_iff.mp hsuf with heq | htail
    · injection heq with _ hrest
      subst hrest
      rw [hq_eval, evalCoeffsRight_mono hsub (c :: tl) x q hq_eval]
      dsimp only
      rw [hq_none, hq'_some]
      simp only
      omega
    · have hlt := definedSuffixCount_strict_of_suffix hsub a c tl q q' x
        hq_eval hq_none hq'_some rest htail
      have hterm : (match evalCoeffsRight b rest x with
          | none => 0
          | some u => match b u with | none => 0 | some _ => 1) ≤
          (match evalCoeffsRight b' rest x with
          | none => 0
          | some u => match b' u with | none => 0 | some _ => 1) := by
        rcases hev : evalCoeffsRight b rest x with _ | u
        · dsimp only
          cases evalCoeffsRight b' rest x with
          | none => simp
          | some u' =>
            dsimp only
            cases b' u' <;> simp
        · rw [evalCoeffsRight_mono hsub rest x u hev]
          dsimp only
          rcases hbu : b u with _ | v
          · cases b' u <;> simp
          · rw [hsub u v hbu]
      omega

private lemma evalCoeffsRight_head_mem_img {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {b : X ≃. X} : ∀ (cs : List G) (x y : X),
    2 ≤ cs.length → evalCoeffsRight b cs x = some y →
    ∃ w ∈ cs, ∃ z : X, z ∈ Equiv.Perm.pEquivImg b ∧ y = (w : Equiv.Perm X) z
  | [], _, _, hlen, _ => by simp at hlen
  | [_], _, _, hlen, _ => by simp at hlen
  | a :: c :: rest, x, y, _, h => by
    rw [evalCoeffsRight, Option.bind_eq_some_iff] at h
    rcases h with ⟨u, _, hv⟩
    rw [Option.map_eq_some_iff] at hv
    rcases hv with ⟨v, hbu, rfl⟩
    exact ⟨a, by simp, v, Equiv.Perm.mem_pEquivImg_of_eq_some hbu, rfl⟩

private lemma exists_finitary_extendsPEquiv {X : Type*}
    (b : X ≃. X) (hb : (Equiv.Perm.pEquivDom b).Finite) :
    ∃ g : Equiv.Perm X, g ∈ Equiv.Perm.finitary X ∧ Equiv.Perm.ExtendsPEquiv g b := by
  classical
  have hind : ∀ (S : Finset X) (b' : X ≃. X),
      Equiv.Perm.pEquivDom b' = (S : Set X) →
      ∃ g : Equiv.Perm X, g ∈ Equiv.Perm.finitary X ∧ Equiv.Perm.ExtendsPEquiv g b' := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro b' hdom
      refine ⟨1, one_mem _, fun u v huv => ?_⟩
      have hu : u ∈ Equiv.Perm.pEquivDom b' := Equiv.Perm.mem_pEquivDom_of_eq_some huv
      rw [hdom, Finset.coe_empty] at hu
      exact False.elim hu
    | @insert x S hxS ih =>
      intro b' hdom
      have hxdom : x ∈ Equiv.Perm.pEquivDom b' := by
        rw [hdom]
        simp
      rw [Equiv.Perm.mem_pEquivDom_iff, Option.isSome_iff_exists] at hxdom
      obtain ⟨y, hb'xy⟩ := hxdom
      let b₀ : X ≃. X :=
        { toFun := fun u => if u = x then none else b' u
          invFun := fun v => if v = y then none else b'.symm v
          inv := fun u v => by
            split_ifs with hv hu hu
            · simp only
            · simp only [false_iff]
              intro hbu
              exact hu (b'.inj hbu (hv ▸ hb'xy))
            · simp only [iff_false]
              intro hbv
              have hbu : b' u = some v := (b'.eq_some_iff).mp hbv
              exact hv (Option.some.inj (hbu.symm.trans (hu ▸ hb'xy)))
            · exact b'.eq_some_iff }
      have hdom₀ : Equiv.Perm.pEquivDom b₀ = (S : Set X) := by
        ext u
        simp only [Equiv.Perm.mem_pEquivDom_iff, b₀, Finset.mem_coe]
        by_cases hux : u = x
        · subst hux
          simp [hxS]
        · change (if u = x then none else b' u).isSome ↔ u ∈ S
          split_ifs
          have hu_iff : (b' u).isSome ↔ u ∈ (insert x S : Finset X) := by
            rw [← Finset.mem_coe, ← hdom, Equiv.Perm.mem_pEquivDom_iff]
          rw [hu_iff, Finset.mem_insert, or_iff_right hux]
      obtain ⟨g₀, hg₀fin, hg₀ext⟩ := ih b₀ hdom₀
      by_cases hg₀x : g₀ x = y
      · refine ⟨g₀, hg₀fin, fun u v huv => ?_⟩
        by_cases hux : u = x
        · subst hux
          rw [hb'xy, Option.some.injEq] at huv
          exact huv ▸ hg₀x
        · apply hg₀ext u v
          change (if u = x then none else b' u) = some v
          simp [hux, huv]
      · refine ⟨Equiv.swap (g₀ x) y * g₀,
          mul_mem (Equiv.Perm.swap_mem_finitary (g₀ x) y) hg₀fin, fun u v huv => ?_⟩
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hux : u = x
        · subst hux
          rw [hb'xy, Option.some.injEq] at huv
          subst huv
          exact Equiv.swap_apply_left (g₀ u) y
        · have hb₀u : b₀ u = some v := by
            change (if u = x then none else b' u) = some v
            simp [hux, huv]
          have hg₀u : g₀ u = v := hg₀ext u v hb₀u
          rw [hg₀u]
          have hv_ne1 : v ≠ g₀ x := fun h => hux (g₀.injective (hg₀u.trans h))
          have hv_ne2 : v ≠ y := fun h => hux (b'.inj huv (h ▸ hb'xy))
          exact Equiv.swap_apply_of_ne_of_ne hv_ne1 hv_ne2
  obtain ⟨g, hgfin, hgext⟩ := hind hb.toFinset b (by simp)
  exact ⟨g, hgfin, hgext⟩

private def polyHeadLocal {M : Type*} (p : MonoidPolynomial M) : M :=
  match p.factors with
  | [] => p.last
  | a :: _ => a

private lemma polyHeadLocal_append_singleton {M : Type*} (l : List M) (x y : M) :
    polyHeadLocal ⟨l ++ [x], y⟩ = polyHeadLocal ⟨l, x⟩ := by
  cases l <;> rfl

private def toOpPolyLocal {M : Type*} : MonoidPolynomial M → MonoidPolynomial Mᵐᵒᵖ
  | ⟨[], last⟩ => ⟨[], MulOpposite.op last⟩
  | ⟨a :: rest, last⟩ =>
    let r := toOpPolyLocal ⟨rest, last⟩
    ⟨r.factors ++ [r.last], MulOpposite.op a⟩

private lemma evalFactors_append_singleton_local {M : Type*} [Monoid M]
    (x : M) (l : List M) (c : M) :
    MonoidPolynomial.evalFactors x (l ++ [c]) =
      MonoidPolynomial.evalFactors x l * c * x := by
  induction l with
  | nil => simp [MonoidPolynomial.evalFactors_cons]
  | cons a rest ih =>
    simp only [List.cons_append, MonoidPolynomial.evalFactors_cons, ih, mul_assoc]

private lemma toOpPolyLocal_eval {M : Type*} [Monoid M] (p : MonoidPolynomial M) (x : M) :
    (toOpPolyLocal p).eval (MulOpposite.op x) = MulOpposite.op (p.eval x) := by
  rcases p with ⟨factors, last⟩
  induction factors with
  | nil => simp [toOpPolyLocal, MonoidPolynomial.eval_def]
  | cons a rest ih =>
    simp only [toOpPolyLocal, MonoidPolynomial.eval_def, MonoidPolynomial.evalFactors_cons,
      evalFactors_append_singleton_local] at ih ⊢
    rw [ih]
    apply MulOpposite.unop_injective
    simp [MulOpposite.unop_mul, mul_assoc]

private def fromOpPolyLocal {M : Type*} : MonoidPolynomial Mᵐᵒᵖ → MonoidPolynomial M
  | ⟨[], last⟩ => ⟨[], MulOpposite.unop last⟩
  | ⟨a :: rest, last⟩ =>
    let r := fromOpPolyLocal ⟨rest, last⟩
    ⟨r.factors ++ [r.last], MulOpposite.unop a⟩

private lemma last_fromOpPolyLocal {M : Type*} (q : MonoidPolynomial Mᵐᵒᵖ) :
    (fromOpPolyLocal q).last = MulOpposite.unop (polyHeadLocal q) := by
  rcases q with ⟨factors, last⟩
  cases factors <;> simp [fromOpPolyLocal, polyHeadLocal]

private lemma fromOpPolyLocal_eval {M : Type*} [Monoid M] (q : MonoidPolynomial Mᵐᵒᵖ) (x : M) :
    MulOpposite.op ((fromOpPolyLocal q).eval x) = q.eval (MulOpposite.op x) := by
  rcases q with ⟨factors, last⟩
  induction factors with
  | nil => simp [fromOpPolyLocal, MonoidPolynomial.eval_def]
  | cons a rest ih =>
    simp only [fromOpPolyLocal, MonoidPolynomial.eval_def, MonoidPolynomial.evalFactors_cons,
      evalFactors_append_singleton_local] at ih ⊢
    rw [MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_unop, ih, ← mul_assoc, ← mul_assoc]

private noncomputable def coeffFinsetLocal {G : Type*} [Group G] [DecidableEq G]
    {k : ℕ} (P Q : RaggedMatrix G k) : Finset G :=
  {1} ∪ Finset.univ.biUnion fun i : Fin k =>
    (P.rows i).factors.toFinset ∪ {(P.rows i).last} ∪
    ((Q.rows i).factors.toFinset ∪ {(Q.rows i).last})

private noncomputable def prodCoeffFinsetLocal {G : Type*} [Group G] [DecidableEq G]
    {k : ℕ} (P Q : RaggedMatrix G k) : Finset G :=
  let C := coeffFinsetLocal P Q
  {1} ∪ C ∪ C.image Inv.inv ∪
  (C.biUnion fun a => C.image fun b => a * b) ∪
  (C.biUnion fun a => C.image fun b => a * b⁻¹) ∪
  (C.biUnion fun a => C.image fun b => a⁻¹ * b) ∪
  (C.biUnion fun a => C.image fun b => a⁻¹ * b⁻¹)

private lemma mem_coeffFinsetLocal {G : Type*} [Group G] [DecidableEq G]
    {k : ℕ} (P Q : RaggedMatrix G k) (i : Fin k) :
    (∀ a ∈ monoidPolyCoeffs (P.rows i), a ∈ coeffFinsetLocal P Q) ∧
    (∀ b ∈ monoidPolyCoeffs (Q.rows i), b ∈ coeffFinsetLocal P Q) := by
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · simp only [monoidPolyCoeffs, List.mem_append, List.mem_singleton] at ha
    simp only [coeffFinsetLocal, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and, List.mem_toFinset]
    right; exact ⟨i, by tauto⟩
  · simp only [monoidPolyCoeffs, List.mem_append, List.mem_singleton] at hb
    simp only [coeffFinsetLocal, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and, List.mem_toFinset]
    right; exact ⟨i, by tauto⟩

private lemma one_mem_prodCoeffFinsetLocal {G : Type*} [Group G] [DecidableEq G]
    {k : ℕ} (P Q : RaggedMatrix G k) : (1 : G) ∈ prodCoeffFinsetLocal P Q := by
  simp [prodCoeffFinsetLocal]

private lemma mem_prodCoeffFinsetLocal_of_mem_coeff {G : Type*} [Group G] [DecidableEq G]
    {k : ℕ} (P Q : RaggedMatrix G k) {a : G} (ha : a ∈ coeffFinsetLocal P Q) :
    a ∈ prodCoeffFinsetLocal P Q :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))))

private lemma inv_mem_prodCoeffFinsetLocal {G : Type*} [Group G] [DecidableEq G]
    {k : ℕ} (P Q : RaggedMatrix G k) {a : G} (ha : a ∈ coeffFinsetLocal P Q) :
    a⁻¹ ∈ prodCoeffFinsetLocal P Q := by
  simp only [prodCoeffFinsetLocal, Finset.mem_union, Finset.mem_image]
  left; left; left; left; right
  exact ⟨a, ha, rfl⟩

private lemma inv_mul_mem_prodCoeffFinsetLocal {G : Type*} [Group G] [DecidableEq G]
    {k : ℕ} (P Q : RaggedMatrix G k) {a b : G}
    (ha : a ∈ coeffFinsetLocal P Q) (hb : b ∈ coeffFinsetLocal P Q) :
    a⁻¹ * b ∈ prodCoeffFinsetLocal P Q := by
  simp only [prodCoeffFinsetLocal, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  left; right
  exact ⟨a, ha, b, hb, rfl⟩

private lemma exists_mem_zariskiSet_fix_zero
    {G : Subgroup (Equiv.Perm ℕ)} (hfinitary : Equiv.Perm.finitary ℕ ≤ G)
    {k : ℕ} {P Q : RaggedMatrix G k}
    (hnice_last : ∀ i : Fin k, (P.rows i).last ≠ (Q.rows i).last) :
    ∃ g : G, (g : Equiv.Perm ℕ) 0 = 0 ∧ g ∈ RaggedMatrix.zariskiSet P Q := by
  classical
  have hnoalg : Equiv.Perm.HasNoAlgebraicity G :=
    Equiv.Perm.hasNoAlgebraicity_of_finitary_le hfinitary
  let C := coeffFinsetLocal P Q
  let Fset := prodCoeffFinsetLocal P Q
  let b₀ : ℕ ≃. ℕ := Equiv.Perm.pEquivInsert ⊥ 0 0 (by simp) (by simp)
  have hb₀_zero : b₀ 0 = some 0 :=
    Equiv.Perm.pEquivInsert_apply_self ⊥ 0 0 (by simp) (by simp)
  have hb₀_of_ne : ∀ u : ℕ, u ≠ 0 → b₀ u = none := fun u hu =>
    Equiv.Perm.pEquivInsert_apply_of_ne ⊥ (by simp) (by simp) hu
  have hb₀_eval_len_ge_two : ∀ (p : MonoidPolynomial G) (suf : List G) (x y : ℕ),
      suf <:+ monoidPolyCoeffs p → 2 ≤ suf.length →
      evalCoeffsRight b₀ suf x = some y →
      ((p.last : Equiv.Perm ℕ) x) = 0 := by
    intro p suf x y hsuf hlen hev
    induction suf generalizing y with
    | nil => simp at hlen
    | cons a rest ih =>
      cases rest with
      | nil => simp at hlen
      | cons c tl =>
        rw [evalCoeffsRight, Option.bind_eq_some_iff] at hev
        rcases hev with ⟨u, hu_eval, hv⟩
        rw [Option.map_eq_some_iff] at hv
        rcases hv with ⟨v, hb₀u, _⟩
        have hu0 : u = 0 := by
          by_contra hu0
          rw [hb₀_of_ne u hu0] at hb₀u
          cases hb₀u
        subst hu0
        cases tl with
        | nil =>
          obtain ⟨pre, hpre⟩ := hsuf
          have hc_last : c = p.last := by
            have h1 : pre ++ [a, c] = (p.factors ++ [p.last]) := by
              simpa [monoidPolyCoeffs] using hpre
            have h2 : (pre ++ [a]) ++ [c] = p.factors ++ [p.last] := by
              simpa [List.append_assoc] using h1
            exact List.singleton_inj.mp (List.append_inj_right' h2 rfl)
          subst hc_last
          simp only [evalCoeffsRight, Option.some.injEq] at hu_eval
          exact hu_eval
        | cons d tl' =>
          exact ih 0 ((List.suffix_cons a (c :: d :: tl')).trans hsuf) (by simp) hu_eval
  let InvPred (i : Fin k) (suf₁ suf₂ : List G) (y₁ y₂ : ℕ) : Prop :=
    y₁ ≠ y₂ ∨
    (monoidPolyCoeffs (P.rows i)).length - suf₁.length ≠
      (monoidPolyCoeffs (Q.rows i)).length - suf₂.length
  have hm_ex : ∀ i : Fin k, ∃ m_i : ℕ,
      ∀ (suf₁ suf₂ : List G) (y₁ y₂ : ℕ),
        suf₁ <:+ monoidPolyCoeffs (P.rows i) → suf₂ <:+ monoidPolyCoeffs (Q.rows i) →
        evalCoeffsRight b₀ suf₁ m_i = some y₁ →
        evalCoeffsRight b₀ suf₂ m_i = some y₂ →
        InvPred i suf₁ suf₂ y₁ y₂ := by
    intro i
    let σ : Equiv.Perm ℕ := ((P.rows i).last : Equiv.Perm ℕ)
    let τ : Equiv.Perm ℕ := ((Q.rows i).last : Equiv.Perm ℕ)
    have hστ : σ ≠ τ := fun h => hnice_last i (Subtype.ext h)
    have htwo : ∃ w₁ w₂ : ℕ, w₁ ≠ w₂ ∧ σ w₁ ≠ τ w₁ ∧ σ w₂ ≠ τ w₂ := by
      by_contra hlt2
      push Not at hlt2
      apply hστ
      ext z
      by_cases hz : σ z = τ z
      · exact hz
      · exfalso
        apply hστ
        ext u
        by_cases huz : u = z
        · subst huz
          by_contra hne_u
          obtain ⟨v, hv⟩ := τ.surjective (σ u)
          have hvu : v ≠ u := fun h => hne_u (h ▸ hv.symm)
          have hv_eq : σ v = τ v := by
            by_contra hne_v
            exact hne_u (hlt2 v u hvu hne_v)
          exact hvu (σ.injective (hv_eq.trans hv))
        · by_contra hne_u
          exact hz (hlt2 u z huz hne_u)
    obtain ⟨w₁, w₂, hw12, hne1, hne2⟩ := htwo
    have hgood_of_nonzero : ∀ w : ℕ, σ w ≠ τ w → σ w ≠ 0 → τ w ≠ 0 →
        ∃ m_i : ℕ,
          ∀ (suf₁ suf₂ : List G) (y₁ y₂ : ℕ),
            suf₁ <:+ monoidPolyCoeffs (P.rows i) → suf₂ <:+ monoidPolyCoeffs (Q.rows i) →
            evalCoeffsRight b₀ suf₁ m_i = some y₁ →
            evalCoeffsRight b₀ suf₂ m_i = some y₂ →
            InvPred i suf₁ suf₂ y₁ y₂ := by
      intro w hne hσ0 hτ0
      refine ⟨w, fun suf₁ suf₂ y₁ y₂ hsuf₁ hsuf₂ hev₁ hev₂ => Or.inl ?_⟩
      have hlen1 : suf₁.length < 2 := by
        by_contra hge
        push Not at hge
        exact hσ0 (hb₀_eval_len_ge_two (P.rows i) suf₁ w y₁ hsuf₁ hge hev₁)
      have hlen2 : suf₂.length < 2 := by
        by_contra hge
        push Not at hge
        exact hτ0 (hb₀_eval_len_ge_two (Q.rows i) suf₂ w y₂ hsuf₂ hge hev₂)
      have hs1 : suf₁ = [(P.rows i).last] := by
        cases suf₁ with
        | nil => simp [evalCoeffsRight] at hev₁
        | cons a tl =>
          cases tl with
          | nil =>
            obtain ⟨pre, hpre⟩ := hsuf₁
            have ha := List.singleton_inj.mp (List.append_inj_right' hpre rfl)
            subst ha; rfl
          | cons _ _ => simp at hlen1
      have hs2 : suf₂ = [(Q.rows i).last] := by
        cases suf₂ with
        | nil => simp [evalCoeffsRight] at hev₂
        | cons a tl =>
          cases tl with
          | nil =>
            obtain ⟨pre, hpre⟩ := hsuf₂
            have ha := List.singleton_inj.mp (List.append_inj_right' hpre rfl)
            subst ha; rfl
          | cons _ _ => simp at hlen2
      subst hs1 hs2
      simp only [evalCoeffsRight, Option.some.injEq] at hev₁ hev₂
      subst hev₁ hev₂
      exact hne
    by_cases h1_ok : σ w₁ ≠ 0 ∧ τ w₁ ≠ 0
    · exact hgood_of_nonzero w₁ hne1 h1_ok.1 h1_ok.2
    · by_cases h2_ok : σ w₂ ≠ 0 ∧ τ w₂ ≠ 0
      · exact hgood_of_nonzero w₂ hne2 h2_ok.1 h2_ok.2
      · have hswap_zero : (σ w₁ = 0 ∧ τ w₂ = 0) ∨ (σ w₂ = 0 ∧ τ w₁ = 0) := by
          by_cases hσ1 : σ w₁ = 0
          · have hσ2 : σ w₂ ≠ 0 := fun h => hw12 (σ.injective (h.trans hσ1.symm)).symm
            have hτ2 : τ w₂ = 0 := by
              by_contra hτ2
              exact h2_ok ⟨hσ2, hτ2⟩
            exact Or.inl ⟨hσ1, hτ2⟩
          · have hτ1 : τ w₁ = 0 := by
              by_contra hτ1
              exact h1_ok ⟨hσ1, hτ1⟩
            have hτ2 : τ w₂ ≠ 0 := fun h => hw12 (τ.injective (h.trans hτ1.symm)).symm
            have hσ2 : σ w₂ = 0 := by
              by_contra hσ2
              exact h2_ok ⟨hσ2, hτ2⟩
            exact Or.inr ⟨hσ2, hτ1⟩
        have h_of_sigma_zero : ∀ w : ℕ, σ w ≠ τ w → σ w = 0 →
            (monoidPolyCoeffs (P.rows i)).length ≤ (monoidPolyCoeffs (Q.rows i)).length →
            ∃ m_i : ℕ,
              ∀ (suf₁ suf₂ : List G) (y₁ y₂ : ℕ),
                suf₁ <:+ monoidPolyCoeffs (P.rows i) → suf₂ <:+ monoidPolyCoeffs (Q.rows i) →
                evalCoeffsRight b₀ suf₁ m_i = some y₁ →
                evalCoeffsRight b₀ suf₂ m_i = some y₂ →
                InvPred i suf₁ suf₂ y₁ y₂ := by
          intro w hne hσw hlenPQ
          have hτw : τ w ≠ 0 := fun hτ0 => hne (hσw.trans hτ0.symm)
          refine ⟨w, fun suf₁ suf₂ y₁ y₂ hsuf₁ hsuf₂ hev₁ hev₂ => ?_⟩
          have hlen2 : suf₂.length < 2 := by
            by_contra hge
            push Not at hge
            exact hτw (hb₀_eval_len_ge_two (Q.rows i) suf₂ w y₂ hsuf₂ hge hev₂)
          have hs2 : suf₂ = [(Q.rows i).last] := by
            cases suf₂ with
            | nil => simp [evalCoeffsRight] at hev₂
            | cons a tl =>
              cases tl with
              | nil =>
                obtain ⟨pre, hpre⟩ := hsuf₂
                have ha := List.singleton_inj.mp (List.append_inj_right' hpre rfl)
                subst ha; rfl
              | cons _ _ => simp at hlen2
          subst hs2
          by_cases hlen1 : suf₁.length < 2
          · have hs1 : suf₁ = [(P.rows i).last] := by
              cases suf₁ with
              | nil => simp [evalCoeffsRight] at hev₁
              | cons a tl =>
                cases tl with
                | nil =>
                  obtain ⟨pre, hpre⟩ := hsuf₁
                  have ha := List.singleton_inj.mp (List.append_inj_right' hpre rfl)
                  subst ha; rfl
                | cons _ _ => simp at hlen1
            subst hs1
            simp only [evalCoeffsRight, Option.some.injEq] at hev₁ hev₂
            subst hev₁ hev₂
            exact Or.inl hne
          · push Not at hlen1
            right
            have h1_le := hsuf₁.length_le
            simp only [List.length_singleton]
            omega
        have h_of_tau_zero : ∀ w : ℕ, σ w ≠ τ w → τ w = 0 →
            (monoidPolyCoeffs (Q.rows i)).length < (monoidPolyCoeffs (P.rows i)).length →
            ∃ m_i : ℕ,
              ∀ (suf₁ suf₂ : List G) (y₁ y₂ : ℕ),
                suf₁ <:+ monoidPolyCoeffs (P.rows i) → suf₂ <:+ monoidPolyCoeffs (Q.rows i) →
                evalCoeffsRight b₀ suf₁ m_i = some y₁ →
                evalCoeffsRight b₀ suf₂ m_i = some y₂ →
                InvPred i suf₁ suf₂ y₁ y₂ := by
          intro w hne hτw hlenQP
          have hσw : σ w ≠ 0 := fun hσ0 => hne (hσ0.trans hτw.symm)
          refine ⟨w, fun suf₁ suf₂ y₁ y₂ hsuf₁ hsuf₂ hev₁ hev₂ => ?_⟩
          have hlen1 : suf₁.length < 2 := by
            by_contra hge
            push Not at hge
            exact hσw (hb₀_eval_len_ge_two (P.rows i) suf₁ w y₁ hsuf₁ hge hev₁)
          have hs1 : suf₁ = [(P.rows i).last] := by
            cases suf₁ with
            | nil => simp [evalCoeffsRight] at hev₁
            | cons a tl =>
              cases tl with
              | nil =>
                obtain ⟨pre, hpre⟩ := hsuf₁
                have ha := List.singleton_inj.mp (List.append_inj_right' hpre rfl)
                subst ha; rfl
              | cons _ _ => simp at hlen1
          subst hs1
          by_cases hlen2 : suf₂.length < 2
          · have hs2 : suf₂ = [(Q.rows i).last] := by
              cases suf₂ with
              | nil => simp [evalCoeffsRight] at hev₂
              | cons a tl =>
                cases tl with
                | nil =>
                  obtain ⟨pre, hpre⟩ := hsuf₂
                  have ha := List.singleton_inj.mp (List.append_inj_right' hpre rfl)
                  subst ha; rfl
                | cons _ _ => simp at hlen2
            subst hs2
            simp only [evalCoeffsRight, Option.some.injEq] at hev₁ hev₂
            subst hev₁ hev₂
            exact Or.inl hne
          · push Not at hlen2
            right
            have h2_le := hsuf₂.length_le
            simp only [List.length_singleton]
            omega
        by_cases hlenPQ :
            (monoidPolyCoeffs (P.rows i)).length ≤ (monoidPolyCoeffs (Q.rows i)).length
        · rcases hswap_zero with ⟨hσ1, _⟩ | ⟨hσ2, _⟩
          · exact h_of_sigma_zero w₁ hne1 hσ1 hlenPQ
          · exact h_of_sigma_zero w₂ hne2 hσ2 hlenPQ
        · push Not at hlenPQ
          rcases hswap_zero with ⟨_, hτ2⟩ | ⟨_, hτ1⟩
          · exact h_of_tau_zero w₂ hne2 hτ2 hlenPQ
          · exact h_of_tau_zero w₁ hne1 hτ1 hlenPQ
  choose m hm_b0 using hm_ex
  let Good (b : ℕ ≃. ℕ) : Prop :=
    (Equiv.Perm.pEquivDom b).Finite ∧
    (∃ g ∈ G, Equiv.Perm.ExtendsPEquiv (g : Equiv.Perm ℕ) b) ∧
    b 0 = some 0 ∧
    (∀ (i : Fin k) (suf₁ suf₂ : List G) (y₁ y₂ : ℕ),
      suf₁ <:+ monoidPolyCoeffs (P.rows i) → suf₂ <:+ monoidPolyCoeffs (Q.rows i) →
      evalCoeffsRight b suf₁ (m i) = some y₁ →
      evalCoeffsRight b suf₂ (m i) = some y₂ →
      InvPred i suf₁ suf₂ y₁ y₂)
  have hGood₀ : Good b₀ := by
    refine ⟨?_, ?_, hb₀_zero, hm_b0⟩
    · refine (Set.finite_singleton 0).subset fun u hu => ?_
      rw [Equiv.Perm.mem_pEquivDom_iff, Option.isSome_iff_exists] at hu
      obtain ⟨v, hv⟩ := hu
      by_contra hu0
      rw [hb₀_of_ne u hu0] at hv
      cases hv
    · exact ⟨1, one_mem G, fun u v huv => by
        by_cases hu0 : u = 0
        · subst hu0
          rw [hb₀_zero, Option.some.injEq] at huv
          exact huv
        · rw [hb₀_of_ne u hu0] at huv
          cases huv⟩
  let score (b : ℕ ≃. ℕ) : ℕ :=
    ∑ i : Fin k,
      (definedSuffixCount b (m i) (monoidPolyCoeffs (P.rows i)) +
       definedSuffixCount b (m i) (monoidPolyCoeffs (Q.rows i)))
  let maxScore : ℕ :=
    ∑ i : Fin k, ((monoidPolyCoeffs (P.rows i)).length + (monoidPolyCoeffs (Q.rows i)).length)
  have hstep : ∀ b : ℕ ≃. ℕ, Good b →
      (∀ i : Fin k,
        (evalCoeffsRight b (monoidPolyCoeffs (P.rows i)) (m i)).isSome ∧
        (evalCoeffsRight b (monoidPolyCoeffs (Q.rows i)) (m i)).isSome) ∨
      ∃ b' : ℕ ≃. ℕ, Good b' ∧ score b < score b' := by
    intro b hb
    by_cases hdone : ∀ i : Fin k,
        (evalCoeffsRight b (monoidPolyCoeffs (P.rows i)) (m i)).isSome ∧
        (evalCoeffsRight b (monoidPolyCoeffs (Q.rows i)) (m i)).isSome
    · exact Or.inl hdone
    · right
      push Not at hdone
      obtain ⟨j, hj⟩ := hdone
      have hj' : evalCoeffsRight b (monoidPolyCoeffs (P.rows j)) (m j) = none ∨
          evalCoeffsRight b (monoidPolyCoeffs (Q.rows j)) (m j) = none := by
        by_cases hp : (evalCoeffsRight b (monoidPolyCoeffs (P.rows j)) (m j)).isSome
        · exact Or.inr (Option.not_isSome_iff_eq_none.mp (hj hp))
        · exact Or.inl (Option.not_isSome_iff_eq_none.mp hp)
      have hstep_single : ∀ (p : MonoidPolynomial G),
          evalCoeffsRight b (monoidPolyCoeffs p) (m j) = none →
          ∃ (b' : ℕ ≃. ℕ), (∀ u v : ℕ, b u = some v → b' u = some v) ∧
            Good b' ∧
            definedSuffixCount b (m j) (monoidPolyCoeffs p) <
              definedSuffixCount b' (m j) (monoidPolyCoeffs p) := by
        intro p hpnone
        obtain ⟨a, c, tl, q, hsuf, hq_eval, hqdom⟩ :=
          exists_unextended_suffix (monoidPolyCoeffs p) (m j)
            (by simp [monoidPolyCoeffs]) hpnone
        rcases hb with ⟨hbdom, hbext, hb_zero, hbneq⟩
        let T : Set ℕ :=
          Equiv.Perm.pEquivDom b ∪ Equiv.Perm.pEquivImg b ∪ {q} ∪ Set.range m
        have hTfin : T.Finite :=
          ((hbdom.union (Equiv.Perm.finite_pEquivImg_of_finite_pEquivDom hbdom)).union
            (Set.finite_singleton q)).union (Set.finite_range m)
        let TP : Set ℕ := {z : ℕ | ∃ t ∈ T, ∃ f ∈ Fset, z = (f : Equiv.Perm ℕ) t}
        have hTPfin : TP.Finite := by
          have heq : TP = ⋃ f ∈ (Fset : Set G), (fun t : ℕ => (f : Equiv.Perm ℕ) t) '' T := by
            ext z
            simp only [TP, mem_ofPred_eq, mem_iUnion, Finset.mem_coe, mem_image]
            exact ⟨fun ⟨t, ht, f, hf, hz⟩ => ⟨f, hf, t, ht, hz.symm⟩,
              fun ⟨f, hf, t, ht, hz⟩ => ⟨t, ht, f, hf, hz.symm⟩⟩
          rw [heq]
          exact Fset.finite_toSet.biUnion fun _ _ => hTfin.image _
        have hinf_ext :=
          (Equiv.Perm.hasNoAlgebraicity_iff_forall_pEquiv G).mp hnoalg b hbdom hbext q hqdom
        obtain ⟨q', ⟨hq'img, g', hg'G, hg'ext⟩, hq'TP⟩ := (hinf_ext.sdiff hTPfin).nonempty
        let b' := Equiv.Perm.pEquivInsert b q q' hqdom hq'img
        have hsub : ∀ u v : ℕ, b u = some v → b' u = some v := by
          intro u v huv
          have huq : u ≠ q := fun h => hqdom (h ▸ Equiv.Perm.mem_pEquivDom_of_eq_some huv)
          exact (Equiv.Perm.pEquivInsert_apply_of_ne b hqdom hq'img huq).trans huv
        have hq'_not_T : ∀ f ∈ Fset, (f : Equiv.Perm ℕ) q' ∉ T := by
          intro f hf hmemT
          apply hq'TP
          refine ⟨(f : Equiv.Perm ℕ) q', hmemT, f⁻¹, ?_, by simp⟩
          simp only [Fset, prodCoeffFinsetLocal, Finset.mem_union, Finset.mem_image,
            Finset.mem_biUnion, Finset.mem_singleton] at hf ⊢
          rcases hf with (((((rfl | hc) | ⟨a', ha', rfl⟩) | ⟨a', ha', b₁, hb₁, rfl⟩) |
            ⟨a', ha', b₁, hb₁, rfl⟩) | ⟨a', ha', b₁, hb₁, rfl⟩) | ⟨a', ha', b₁, hb₁, rfl⟩
          · left; left; left; left; left; left; simp
          · left; left; left; left; right; exact ⟨f, hc, rfl⟩
          · left; left; left; left; left; right; simpa using ha'
          · right; refine ⟨b₁, hb₁, a', ha', ?_⟩; simp [mul_inv_rev]
          · left; left; right; refine ⟨b₁, hb₁, a', ha', ?_⟩; simp [mul_inv_rev]
          · left; right; refine ⟨b₁, hb₁, a', ha', ?_⟩; simp [mul_inv_rev]
          · left; left; left; right; refine ⟨b₁, hb₁, a', ha', ?_⟩; simp [mul_inv_rev]
        have hq'_not_dom : ∀ d ∈ C, (d : Equiv.Perm ℕ) q' ∉ Equiv.Perm.pEquivDom b' := by
          intro d hdC hdom'
          rw [Equiv.Perm.mem_pEquivDom_iff, Option.isSome_iff_exists] at hdom'
          obtain ⟨v, hv⟩ := hdom'
          by_cases hdq : (d : Equiv.Perm ℕ) q' = q
          · have hqT : q ∈ T := Or.inl (Or.inr (mem_singleton q))
            exact hq'_not_T d (mem_prodCoeffFinsetLocal_of_mem_coeff P Q hdC) (hdq.symm ▸ hqT)
          · rw [Equiv.Perm.pEquivInsert_apply_of_ne b hqdom hq'img hdq] at hv
            have : (d : Equiv.Perm ℕ) q' ∈ T :=
              Or.inl (Or.inl (Or.inl (Equiv.Perm.mem_pEquivDom_of_eq_some hv)))
            exact hq'_not_T d (mem_prodCoeffFinsetLocal_of_mem_coeff P Q hdC) this
        refine ⟨b', hsub, ?_, ?_⟩
        · refine ⟨?_, ⟨g', hg'G, hg'ext⟩, hsub 0 0 hb_zero, ?_⟩
          · refine (hbdom.union (Set.finite_singleton q)).subset ?_
            intro u hu
            rw [Equiv.Perm.mem_pEquivDom_iff, Option.isSome_iff_exists] at hu
            obtain ⟨v, hv⟩ := hu
            by_cases huq : u = q
            · exact Or.inr (mem_singleton_iff.mpr huq)
            · rw [Equiv.Perm.pEquivInsert_apply_of_ne b hqdom hq'img huq] at hv
              exact Or.inl (Equiv.Perm.mem_pEquivDom_of_eq_some hv)
          · intro i suf₁ suf₂ y₁ y₂ hsuf₁ hsuf₂ hev₁ hev₂
            by_cases heq_y : y₁ = y₂
            · subst heq_y
              have hsuf₁_nd : ∀ d ∈ suf₁, (d : Equiv.Perm ℕ) q' ∉ Equiv.Perm.pEquivDom b' :=
                fun d hd => hq'_not_dom d ((mem_coeffFinsetLocal P Q i).1 d (hsuf₁.subset hd))
              have hsuf₂_nd : ∀ d ∈ suf₂, (d : Equiv.Perm ℕ) q' ∉ Equiv.Perm.pEquivDom b' :=
                fun d hd => hq'_not_dom d ((mem_coeffFinsetLocal P Q i).2 d (hsuf₂.subset hd))
              rcases evalCoeffsRight_insert_step b q q' hqdom hq'img
                  suf₁ (m i) y₁ hsuf₁_nd hev₁ with
                h1b | ⟨a₁, rest₁, rfl, _, hq₁, rfl⟩
              · rcases evalCoeffsRight_insert_step b q q' hqdom hq'img
                  suf₂ (m i) y₁ hsuf₂_nd hev₂ with
                  h2b | ⟨a₂, rest₂, rfl, _, _, heq_a⟩
                · exact hbneq i suf₁ suf₂ y₁ y₁ hsuf₁ hsuf₂ h1b h2b
                · exfalso
                  rcases suf₁ with _ | ⟨d₀, _ | ⟨d₁, tl₁⟩⟩
                  · simp [evalCoeffsRight] at h1b
                  · simp only [evalCoeffsRight, Option.some.injEq] at h1b
                    have hd₀C : d₀ ∈ C := (mem_coeffFinsetLocal P Q i).1 d₀ (hsuf₁.subset (by simp))
                    have ha₂C : a₂ ∈ C := (mem_coeffFinsetLocal P Q i).2 a₂ (hsuf₂.subset (by simp))
                    have hq'eq : ((a₂⁻¹ * d₀ : G) : Equiv.Perm ℕ) (m i) = q' := by
                      calc ((a₂⁻¹ * d₀ : G) : Equiv.Perm ℕ) (m i)
                          = (a₂ : Equiv.Perm ℕ)⁻¹ ((d₀ : Equiv.Perm ℕ) (m i)) := rfl
                        _ = (a₂ : Equiv.Perm ℕ)⁻¹ ((a₂ : Equiv.Perm ℕ) q') := by rw [h1b, heq_a]
                        _ = q' := Equiv.symm_apply_apply (a₂ : Equiv.Perm ℕ) q'
                    exact hq'TP ⟨m i, Or.inr ⟨i, rfl⟩, a₂⁻¹ * d₀,
                      inv_mul_mem_prodCoeffFinsetLocal P Q ha₂C hd₀C, hq'eq.symm⟩
                  · obtain ⟨w, hw_mem, z', hz'img, hy₁_w⟩ :=
                      evalCoeffsRight_head_mem_img (d₀ :: d₁ :: tl₁) (m i) y₁ (by simp) h1b
                    have hwC : w ∈ C := (mem_coeffFinsetLocal P Q i).1 w (hsuf₁.subset hw_mem)
                    have ha₂C : a₂ ∈ C := (mem_coeffFinsetLocal P Q i).2 a₂ (hsuf₂.subset (by simp))
                    have hq'eq : ((a₂⁻¹ * w : G) : Equiv.Perm ℕ) z' = q' := by
                      calc ((a₂⁻¹ * w : G) : Equiv.Perm ℕ) z'
                          = (a₂ : Equiv.Perm ℕ)⁻¹ ((w : Equiv.Perm ℕ) z') := rfl
                        _ = (a₂ : Equiv.Perm ℕ)⁻¹ ((a₂ : Equiv.Perm ℕ) q') := by rw [← hy₁_w, heq_a]
                        _ = q' := Equiv.symm_apply_apply (a₂ : Equiv.Perm ℕ) q'
                    exact hq'TP ⟨z', Or.inl (Or.inl (Or.inr hz'img)), a₂⁻¹ * w,
                      inv_mul_mem_prodCoeffFinsetLocal P Q ha₂C hwC, hq'eq.symm⟩
              · rcases evalCoeffsRight_insert_step b q q' hqdom hq'img
                  suf₂ (m i) ((a₁ : Equiv.Perm ℕ) q') hsuf₂_nd hev₂ with
                  h2b | ⟨a₂, rest₂, rfl, _, hq₂, _⟩
                · exfalso
                  rcases suf₂ with _ | ⟨d₀, _ | ⟨d₁, tl₂⟩⟩
                  · simp [evalCoeffsRight] at h2b
                  · simp only [evalCoeffsRight, Option.some.injEq] at h2b
                    have hd₀C : d₀ ∈ C := (mem_coeffFinsetLocal P Q i).2 d₀ (hsuf₂.subset (by simp))
                    have ha₁C : a₁ ∈ C := (mem_coeffFinsetLocal P Q i).1 a₁ (hsuf₁.subset (by simp))
                    have hq'eq : ((a₁⁻¹ * d₀ : G) : Equiv.Perm ℕ) (m i) = q' := by
                      calc ((a₁⁻¹ * d₀ : G) : Equiv.Perm ℕ) (m i)
                          = (a₁ : Equiv.Perm ℕ)⁻¹ ((d₀ : Equiv.Perm ℕ) (m i)) := rfl
                        _ = (a₁ : Equiv.Perm ℕ)⁻¹ ((a₁ : Equiv.Perm ℕ) q') := by rw [h2b]
                        _ = q' := Equiv.symm_apply_apply (a₁ : Equiv.Perm ℕ) q'
                    exact hq'TP ⟨m i, Or.inr ⟨i, rfl⟩, a₁⁻¹ * d₀,
                      inv_mul_mem_prodCoeffFinsetLocal P Q ha₁C hd₀C, hq'eq.symm⟩
                  · obtain ⟨w, hw_mem, z', hz'img, hy₂_w⟩ :=
                      evalCoeffsRight_head_mem_img (d₀ :: d₁ :: tl₂) (m i)
                        ((a₁ : Equiv.Perm ℕ) q') (by simp) h2b
                    have hwC : w ∈ C := (mem_coeffFinsetLocal P Q i).2 w (hsuf₂.subset hw_mem)
                    have ha₁C : a₁ ∈ C := (mem_coeffFinsetLocal P Q i).1 a₁ (hsuf₁.subset (by simp))
                    have hq'eq : ((a₁⁻¹ * w : G) : Equiv.Perm ℕ) z' = q' := by
                      calc ((a₁⁻¹ * w : G) : Equiv.Perm ℕ) z'
                          = (a₁ : Equiv.Perm ℕ)⁻¹ ((w : Equiv.Perm ℕ) z') := rfl
                        _ = (a₁ : Equiv.Perm ℕ)⁻¹ ((a₁ : Equiv.Perm ℕ) q') := by rw [← hy₂_w]
                        _ = q' := Equiv.symm_apply_apply (a₁ : Equiv.Perm ℕ) q'
                    exact hq'TP ⟨z', Or.inl (Or.inl (Or.inr hz'img)), a₁⁻¹ * w,
                      inv_mul_mem_prodCoeffFinsetLocal P Q ha₁C hwC, hq'eq.symm⟩
                · have hs1' : rest₁ <:+ monoidPolyCoeffs (P.rows i) :=
                    (List.suffix_cons a₁ rest₁).trans hsuf₁
                  have hs2' : rest₂ <:+ monoidPolyCoeffs (Q.rows i) :=
                    (List.suffix_cons a₂ rest₂).trans hsuf₂
                  rcases hbneq i rest₁ rest₂ q q hs1' hs2' hq₁ hq₂ with hne_qq | hlen_ne
                  · exact absurd rfl hne_qq
                  · right
                    have h1 := hsuf₁.length_le
                    have h2 := hsuf₂.length_le
                    simp only [List.length_cons] at h1 h2 ⊢
                    omega
            · exact Or.inl heq_y
        · exact definedSuffixCount_strict_of_suffix hsub a c tl q q' (m j) hq_eval
            (Option.not_isSome_iff_eq_none.mp hqdom)
            (Equiv.Perm.pEquivInsert_apply_self b q q' hqdom hq'img)
            (monoidPolyCoeffs p) hsuf
      rcases hj' with hpnone | hqnone
      · obtain ⟨b', hsub, hb', hlt_j⟩ := hstep_single (P.rows j) hpnone
        refine ⟨b', hb', Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩⟩
        · exact Nat.add_le_add
            (definedSuffixCount_mono hsub (m i) _)
            (definedSuffixCount_mono hsub (m i) _)
        · exact Nat.add_lt_add_of_lt_of_le hlt_j (definedSuffixCount_mono hsub (m j) _)
      · obtain ⟨b', hsub, hb', hlt_j⟩ := hstep_single (Q.rows j) hqnone
        refine ⟨b', hb', Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩⟩
        · exact Nat.add_le_add
            (definedSuffixCount_mono hsub (m i) _)
            (definedSuffixCount_mono hsub (m i) _)
        · exact Nat.add_lt_add_of_le_of_lt (definedSuffixCount_mono hsub (m j) _) hlt_j
  have hscore_le : ∀ b : ℕ ≃. ℕ, score b ≤ maxScore := fun b =>
    Finset.sum_le_sum fun i _ =>
      Nat.add_le_add
        (definedSuffixCount_le_length b (m i) _)
        (definedSuffixCount_le_length b (m i) _)
  have hreach : ∀ d : ℕ, ∀ b : ℕ ≃. ℕ, Good b → maxScore - score b ≤ d →
      ∃ b_end : ℕ ≃. ℕ, Good b_end ∧
        ∀ i : Fin k,
          (evalCoeffsRight b_end (monoidPolyCoeffs (P.rows i)) (m i)).isSome ∧
          (evalCoeffsRight b_end (monoidPolyCoeffs (Q.rows i)) (m i)).isSome := by
    intro d
    induction d with
    | zero =>
      intro b hb hd
      rcases hstep b hb with hdone | ⟨b', _, hlt⟩
      · exact ⟨b, hb, hdone⟩
      · exfalso
        have hle := hscore_le b'
        omega
    | succ d ih =>
      intro b hb hd
      rcases hstep b hb with hdone | ⟨b', hb', hlt⟩
      · exact ⟨b, hb, hdone⟩
      · apply ih b' hb'
        have hle := hscore_le b'
        omega
  obtain ⟨b_end, ⟨_, ⟨g, hgG, hgext⟩, hb_end_zero, hbneq⟩, hdone⟩ :=
    hreach maxScore b₀ hGood₀ (by omega)
  refine ⟨⟨g, hgG⟩, hgext 0 0 hb_end_zero, ?_⟩
  intro i
  obtain ⟨hp_some, hq_some⟩ := hdone i
  obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp hp_some
  obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp hq_some
  have hne_y : y₁ ≠ y₂ := by
    rcases hbneq i (monoidPolyCoeffs (P.rows i)) (monoidPolyCoeffs (Q.rows i)) y₁ y₂
      (List.suffix_refl _) (List.suffix_refl _) hy₁ hy₂ with hne | hlen_ne
    · exact hne
    · exact False.elim (hlen_ne (by simp))
  have heval1 : (((P.rows i).eval ⟨g, hgG⟩ : G) : Equiv.Perm ℕ) (m i) = y₁ := by
    simpa [MonoidPolynomial.eval_def] using
      evalCoeffsRight_sound (g := ⟨g, hgG⟩) hgext
        (P.rows i).last (P.rows i).factors (m i) y₁ hy₁
  have heval2 : (((Q.rows i).eval ⟨g, hgG⟩ : G) : Equiv.Perm ℕ) (m i) = y₂ := by
    simpa [MonoidPolynomial.eval_def] using
      evalCoeffsRight_sound (g := ⟨g, hgG⟩) hgext
        (Q.rows i).last (Q.rows i).factors (m i) y₂ hy₂
  intro heq_poly
  apply hne_y
  rw [← heval1, ← heval2, heq_poly]

private lemma exists_finset_semigroupPolynomial_subset_local {S : Type*} [Semigroup S]
    {U : Set S} (hU : @IsOpen S (semigroupZariskiTopology S) U) {x : S} (hxU : x ∈ U) :
    ∃ (n : ℕ) (A B : RaggedMatrix (WithOne S) n),
      (x : WithOne S) ∈ RaggedMatrix.zariskiSet A B ∧
      {y : S | (y : WithOne S) ∈ RaggedMatrix.zariskiSet A B} ⊆ U := by
  classical
  have hgen : ∀ V : Set S, TopologicalSpace.GenerateOpen (semigroupZariskiSubbasis S) V →
      x ∈ V → ∃ (T : Set (Set S)), T.Finite ∧ T ⊆ semigroupZariskiSubbasis S ∧
        x ∈ ⋂₀ T ∧ ⋂₀ T ⊆ V := by
    intro V hV
    induction hV with
    | basic W hW =>
      intro hxW
      exact ⟨{W}, Set.finite_singleton W, Set.singleton_subset_iff.mpr hW,
        by simpa using hxW, by simp⟩
    | univ =>
      intro _
      exact ⟨∅, Set.finite_empty, Set.empty_subset _, by simp, by simp⟩
    | inter A B _ _ ihA ihB =>
      rintro ⟨hxA, hxB⟩
      obtain ⟨TA, hTAfin, hTAsub, hxTA, hTA_A⟩ := ihA hxA
      obtain ⟨TB, hTBfin, hTBsub, hxTB, hTB_B⟩ := ihB hxB
      refine ⟨TA ∪ TB, hTAfin.union hTBfin, Set.union_subset hTAsub hTBsub, ?_, ?_⟩
      · rw [Set.sInter_union]
        exact ⟨hxTA, hxTB⟩
      · rw [Set.sInter_union]
        exact Set.inter_subset_inter hTA_A hTB_B
    | sUnion 𝒮 _ ih =>
      rintro ⟨W, hW𝒮, hxW⟩
      obtain ⟨T, hTfin, hTsub, hxT, hTW⟩ := ih W hW𝒮 hxW
      exact ⟨T, hTfin, hTsub, hxT, hTW.trans (Set.subset_sUnion_of_mem hW𝒮)⟩
  obtain ⟨T, hTfin, hTsub, hxT, hTsubU⟩ := hgen U hU hxU
  have hex : ∀ W : T, ∃ pq : SemigroupPolynomial S × SemigroupPolynomial S,
      W.1 = {y : S | pq.1.eval (y : WithOne S) ≠ pq.2.eval (y : WithOne S)} := by
    intro W
    rcases hTsub W.2 with ⟨p, q, hpq⟩
    exact ⟨(p, q), hpq⟩
  choose PQ hPQ using hex
  let : Fintype T := hTfin.fintype
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let A : RaggedMatrix (WithOne S) (Fintype.card T) := ⟨fun i => (PQ (e i)).1⟩
  let B : RaggedMatrix (WithOne S) (Fintype.card T) := ⟨fun i => (PQ (e i)).2⟩
  refine ⟨Fintype.card T, A, B, ?_, ?_⟩
  · intro i
    have hxW : x ∈ (e i).1 := hxT (e i).1 (e i).2
    rw [hPQ (e i)] at hxW
    exact hxW
  · intro y hy
    apply hTsubU
    intro W hWT
    have hw := hPQ ⟨W, hWT⟩
    dsimp only at hw
    rw [hw]
    have hi := hy (e.symm ⟨W, hWT⟩)
    simp only [A, B, Equiv.apply_symm_apply] at hi
    exact hi

/-- **Counterexample to Lemma 4.2 when $x = y$**: On $X = \mathbb{N}$ with $x = y = 0$, the
setwise stabilizer $\mathrm{Sym}(\mathbb{N})_{\{0, 0\}} = U_{0, 0}$ is proper (excluding
`Equiv.swap 0 1`) and dense in $(\mathrm{Sym}(\mathbb{N}), \mathfrak{Z}(\mathrm{Sym}(\mathbb{N})))$,
so it is not closed. -/
theorem setwiseStabilizerPair_self_not_isClosed :
    ¬ @IsClosed (Equiv.Perm ℕ) (semigroupZariskiTopology (Equiv.Perm ℕ))
      (setwiseStabilizerPair (0 : ℕ) 0) := by
  classical
  let : TopologicalSpace (Equiv.Perm ℕ) := semigroupZariskiTopology (Equiv.Perm ℕ)
  intro hclosed
  have hopen : @IsOpen (Equiv.Perm ℕ) (semigroupZariskiTopology (Equiv.Perm ℕ))
      ((setwiseStabilizerPair (0 : ℕ) 0 : Set (Equiv.Perm ℕ)))ᶜ :=
    @IsClosed.isOpen_compl _ (semigroupZariskiTopology (Equiv.Perm ℕ)) _ hclosed
  let s₀ : Equiv.Perm ℕ := Equiv.swap 0 1
  have hs₀ : s₀ ∈ ((setwiseStabilizerPair (0 : ℕ) 0 : Set (Equiv.Perm ℕ)))ᶜ := by
    rw [Set.mem_compl_iff, SetLike.mem_coe]
    intro hmem
    change s₀ '' ({(0 : ℕ), 0} : Set ℕ) = {(0 : ℕ), 0} at hmem
    have h0 : (0 : ℕ) ∈ s₀ '' ({(0 : ℕ), 0} : Set ℕ) := by
      rw [hmem]
      simp
    simp [s₀] at h0
  obtain ⟨k, A, B, hs₀AB, hAB_sub⟩ := exists_finset_semigroupPolynomial_subset_local hopen hs₀
  let G : Subgroup (Equiv.Perm ℕ) := ⊤
  let s₀G : G := ⟨s₀, trivial⟩
  let liftG : WithOne G → G := WithOne.recOneCoe 1 id
  let mapPoly : MonoidPolynomial (WithOne G) → MonoidPolynomial G := fun p =>
    ⟨p.factors.map liftG, liftG p.last⟩
  have heval_nonone : ∀ (l : List (WithOne G)) (c : WithOne G) (g : G),
      (l ≠ [] ∨ c ≠ 1) →
      MonoidPolynomial.evalFactors (g : WithOne G) l * c =
        ((MonoidPolynomial.evalFactors g (l.map liftG) * liftG c : G) : WithOne G) := by
    intro l
    induction l with
    | nil =>
      intro c g hc
      rcases hc with hne | hc1
      · exact False.elim (hne rfl)
      · cases c with
        | one => exact False.elim (hc1 rfl)
        | coe a => simp [liftG]
    | cons a rest ih =>
      intro c g _
      simp only [List.map_cons, MonoidPolynomial.evalFactors_cons, mul_assoc]
      rcases rest with _ | ⟨b, tl⟩
      · cases a <;> cases c <;> simp [liftG, ← WithOne.coe_mul]
      · rw [ih c g (Or.inl (List.cons_ne_nil b tl))]
        cases a <;> simp [liftG, ← WithOne.coe_mul]
  let liftOp : WithOne (Equiv.Perm ℕ) → WithOne G :=
    WithOne.recOneCoe 1 (fun f => (⟨f, trivial⟩ : G))
  let mapOpPoly : MonoidPolynomial (WithOne (Equiv.Perm ℕ)) → MonoidPolynomial (WithOne G) :=
    fun p => ⟨p.factors.map liftOp, liftOp p.last⟩
  have hliftOp_mul : ∀ x y : WithOne (Equiv.Perm ℕ), liftOp (x * y) = liftOp x * liftOp y := by
    intro x y
    cases x <;> cases y <;> rfl
  have hliftOp_eval : ∀ (p : MonoidPolynomial (WithOne (Equiv.Perm ℕ))) (f : Equiv.Perm ℕ),
      (mapOpPoly p).eval (⟨f, trivial⟩ : G) = liftOp (p.eval f) := by
    intro p f
    rcases p with ⟨factors, last⟩
    simp only [mapOpPoly, MonoidPolynomial.eval_def]
    induction factors with
    | nil => cases last <;> simp [liftOp]
    | cons a rest ih =>
      simp only [List.map_cons, MonoidPolynomial.evalFactors_cons, mul_assoc, hliftOp_mul, ih]
      rfl
  have hliftOp_inj : Function.Injective liftOp := by
    intro x y h
    cases x <;> cases y
    · rfl
    · cases h
    · cases h
    · injection h with h'
      exact congrArg WithOne.coe (congrArg Subtype.val h')
  let A' : RaggedMatrix (WithOne G) k := ⟨fun i => mapOpPoly (A.rows i)⟩
  let B' : RaggedMatrix (WithOne G) k := ⟨fun i => mapOpPoly (B.rows i)⟩
  have hs₀A'B' : (s₀G : WithOne G) ∈ RaggedMatrix.zariskiSet A' B' := by
    intro i
    simp only [A', B', hliftOp_eval]
    intro heq
    exact hs₀AB i (hliftOp_inj heq)
  let P_keep : Fin k → Prop := fun i =>
    ¬ ((A'.rows i).factors = [] ∧ (A'.rows i).last = 1) ∧
    ¬ ((B'.rows i).factors = [] ∧ (B'.rows i).last = 1)
  let I := {i : Fin k // P_keep i}
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let AG : RaggedMatrix G (Fintype.card I) := ⟨fun j => mapPoly (A'.rows (eI j).1)⟩
  let BG : RaggedMatrix G (Fintype.card I) := ⟨fun j => mapPoly (B'.rows (eI j).1)⟩
  have hs₀AG : s₀G ∈ RaggedMatrix.zariskiSet AG BG := by
    intro j
    have hAi : (A'.rows (eI j).1).factors ≠ [] ∨ (A'.rows (eI j).1).last ≠ 1 :=
      not_and_or.mp (eI j).2.1
    have hBi : (B'.rows (eI j).1).factors ≠ [] ∨ (B'.rows (eI j).1).last ≠ 1 :=
      not_and_or.mp (eI j).2.2
    have hxi := hs₀A'B' (eI j).1
    simp only [MonoidPolynomial.eval_def] at hxi
    rw [heval_nonone _ _ s₀G hAi, heval_nonone _ _ s₀G hBi, ne_eq, WithOne.coe_inj] at hxi
    exact hxi
  let AOp : RaggedMatrix Gᵐᵒᵖ (Fintype.card I) := ⟨fun j => toOpPolyLocal (AG.rows j)⟩
  let BOp : RaggedMatrix Gᵐᵒᵖ (Fintype.card I) := ⟨fun j => toOpPolyLocal (BG.rows j)⟩
  have hs₀Op : MulOpposite.op s₀G ∈ RaggedMatrix.zariskiSet AOp BOp := by
    intro j
    simp only [AOp, BOp, toOpPolyLocal_eval, ne_eq, MulOpposite.op_inj]
    exact hs₀AG j
  have hG_nontriv : Nontrivial G :=
    ⟨⟨⟨1, trivial⟩, ⟨s₀, trivial⟩, fun h => by
      have h1 := congrArg (fun x : G => (x : Equiv.Perm ℕ) 0) h
      simp [s₀] at h1⟩⟩
  have : Nontrivial Gᵐᵒᵖ := MulOpposite.op_injective.nontrivial
  obtain ⟨m, POp, QOp, hPQ, hnice⟩ :=
    RaggedMatrix.exists_isNice_eq AOp BOp ⟨MulOpposite.op s₀G, hs₀Op⟩
  let P : RaggedMatrix G m := ⟨fun i => fromOpPolyLocal (POp.rows i)⟩
  let Q : RaggedMatrix G m := ⟨fun i => fromOpPolyLocal (QOp.rows i)⟩
  have hnice_last : ∀ i : Fin m, (P.rows i).last ≠ (Q.rows i).last := by
    intro i hlast
    apply (hnice i).2
    have h1 : POp.head i = MulOpposite.op (P.rows i).last := by
      simp only [P, last_fromOpPolyLocal, MulOpposite.op_unop, RaggedMatrix.head_def]
      rfl
    have h2 : QOp.head i = MulOpposite.op (Q.rows i).last := by
      simp only [Q, last_fromOpPolyLocal, MulOpposite.op_unop, RaggedMatrix.head_def]
      rfl
    rw [h1, h2, hlast]
  obtain ⟨g, hg0, hgPQ⟩ :=
    exists_mem_zariskiSet_fix_zero (G := G) (fun _ _ => trivial) hnice_last
  have hgOp : MulOpposite.op g ∈ RaggedMatrix.zariskiSet POp QOp := by
    intro i
    have hi := hgPQ i
    simp only [P, Q] at hi
    rw [← fromOpPolyLocal_eval, ← fromOpPolyLocal_eval]
    exact fun h => hi (MulOpposite.op_inj.mp h)
  rw [hPQ] at hgOp
  have hgAG : g ∈ RaggedMatrix.zariskiSet AG BG := by
    intro j
    have hj := hgOp j
    simp only [AOp, BOp, toOpPolyLocal_eval, ne_eq, MulOpposite.op_inj] at hj
    exact hj
  have hgA'B' : (g : WithOne G) ∈ RaggedMatrix.zariskiSet A' B' := by
    intro i
    by_cases hA1 : (A'.rows i).factors = [] ∧ (A'.rows i).last = 1
    · have hBnot1 : ¬ ((B'.rows i).factors = [] ∧ (B'.rows i).last = 1) := by
        intro hB1
        have hx := hs₀A'B' i
        rw [(SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one
              (A'.rows i) s₀G).mpr hA1,
          (SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one
              (B'.rows i) s₀G).mpr hB1] at hx
        exact hx rfl
      rw [(SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one (A'.rows i) g).mpr hA1]
      exact fun h => hBnot1
        ((SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one (B'.rows i) g).mp h.symm)
    · by_cases hB1 : (B'.rows i).factors = [] ∧ (B'.rows i).last = 1
      · rw [(SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one
              (B'.rows i) g).mpr hB1]
        exact fun h => hA1
          ((SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one (A'.rows i) g).mp h)
      · have hj := hgAG (eI.symm ⟨i, ⟨hA1, hB1⟩⟩)
        simp only [AG, BG, Equiv.apply_symm_apply, mapPoly, MonoidPolynomial.eval_def] at hj
        simp only [MonoidPolynomial.eval_def]
        rw [heval_nonone _ _ g (not_and_or.mp hA1), heval_nonone _ _ g (not_and_or.mp hB1),
          ne_eq, WithOne.coe_inj]
        exact hj
  have hgAB : ((g : Equiv.Perm ℕ) : WithOne (Equiv.Perm ℕ)) ∈ RaggedMatrix.zariskiSet A B := by
    intro i
    have hi := hgA'B' i
    simp only [A', B', hliftOp_eval] at hi
    exact fun heq => hi (congrArg liftOp heq)
  have hg_not_stab := hAB_sub hgAB
  rw [Set.mem_compl_iff, SetLike.mem_coe] at hg_not_stab
  apply hg_not_stab
  change (g : Equiv.Perm ℕ) '' ({(0 : ℕ), 0} : Set ℕ) = {(0 : ℕ), 0}
  simp [hg0]

end SetwiseStabilizerCounterexample

end Papers.arxiv_2506_11500
