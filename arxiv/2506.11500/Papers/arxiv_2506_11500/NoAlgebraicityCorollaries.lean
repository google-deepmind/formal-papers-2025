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

public import «Papers».arxiv_2506_11500.«NoAlgebraicityZariski»
public import Mathlib.Topology.Irreducible

import PaperLib.GroupTheory.Perm.FinitaryTopology
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Separation.Hausdorff

/-!
# Hyperconnectedness of $\mathfrak{Z}(G)$ Under No Algebraicity and Corollaries (Sections 1 & 3)

This module formalizes the nice Zariski neighbourhood basis, the finite partial-bijection
extension argument of Section 3, and the resulting hyperconnectedness and separation theorems
(Theorems 1.8, 1.12 and Corollaries 1.13, 1.15, 3.4) of S. Bardyla, L. Elliott, J. D. Mitchell,
and Y. Péresse, *A note on intrinsic topologies of groups* (`arXiv:2506.11500`):

1. **Lemma 3.2 (`isTopologicalBasis_nice_zariskiSet`)**: for every cancellative monoid $S$, the
   sets $N_{A, B}$ (`RaggedMatrix.zariskiSet A B`) arising from nice ragged matrices $(A, B)$
   form a topological basis for $\mathfrak{Z}(S)$.
2. **Lemma 3.3 (`hasNoAlgebraicity_iff_forall_pEquiv`)**: folklore characterization of no
   algebraicity in terms of extending finite partial bijections of $X$ by infinitely many images
   outside their range.
3. **Zariski realization (`exists_mem_zariskiSet`)**: for any infinite set $X$, any subgroup
   $G \le \mathrm{Sym}(X)$ with no algebraicity, and any $k$-rowed ragged matrices $(P, Q)$ over $G$
   with distinct constant terms `(P.rows i).last ≠ (Q.rows i).last`, there exists $g \in G$
   lying in $N_{P, Q}$ (`P.zariskiSet Q`).
4. **Theorem 1.12 (`preirreducibleSpace_semigroupZariskiTopology_of_hasNoAlgebraicity`)**:
   $\mathfrak{Z}(G)$ is hyperconnected (`PreirreducibleSpace`).
5. **Corollary 1.13 (`preirreducibleSpace_boundedGroupZariskiTopology_three`,
   `not_discreteTopology_boundedGroupZariskiTopology_three`)**: $\mathfrak{Z}_3^{\pm}(G)$ is
   hyperconnected and hence non-discrete.
6. **Theorem 1.8 (`boundedGroupZariskiTopology_four_ne_semigroupZariskiTopology`)**: when
   $\mathrm{Sym}_\omega(X) \le G \le \mathrm{Sym}(X)$ for an infinite set $X$,
   $\mathfrak{Z}_4^{\pm}(G) = \mathfrak{Z}^{\pm}(G) \neq \mathfrak{Z}(G)$.
7. **Corollary 1.15 (`boundedGroupZariskiTopology_dichotomy`)**: dichotomy for
   $\mathfrak{Z}_n^{\pm}(G)$ on $\mathrm{Sym}_\omega(X) \le G \le \mathrm{Sym}(X)$: pointwise and
   totally disconnected for $n \ge 4$, hyperconnected for $n \le 3$.
8. **Corollary 3.4 (`not_t2Space_semigroupZariskiTopology_of_hasNoAlgebraicity`,
   `not_continuousMul_semigroupZariskiTopology_of_hasNoAlgebraicity`)**: for any infinite group
   $G \le \mathrm{Sym}(X)$ with no algebraicity, $\mathfrak{Z}(G)$ is neither Hausdorff nor a
   semigroup topology.

## Main declarations

* `Papers.arxiv_2506_11500.isTopologicalBasis_nice_zariskiSet`: Lemma 3.2.
* `Papers.arxiv_2506_11500.hasNoAlgebraicity_iff_forall_pEquiv`: Lemma 3.3.
* `Papers.arxiv_2506_11500.exists_mem_zariskiSet`: Section 3 extension lemma.
* `Papers.arxiv_2506_11500.preirreducibleSpace_semigroupZariskiTopology_of_hasNoAlgebraicity`:
  Theorem 1.12.
* `Papers.arxiv_2506_11500.preirreducibleSpace_boundedGroupZariskiTopology_three`: Corollary 1.13.
* `Papers.arxiv_2506_11500.boundedGroupZariskiTopology_four_ne_semigroupZariskiTopology`:
  Theorem 1.8.
* `Papers.arxiv_2506_11500.boundedGroupZariskiTopology_dichotomy`: Corollary 1.15.
* `Papers.arxiv_2506_11500.not_t2Space_semigroupZariskiTopology_of_hasNoAlgebraicity`:
  Corollary 3.4 (non-Hausdorffness).
* `Papers.arxiv_2506_11500.not_continuousMul_semigroupZariskiTopology_of_hasNoAlgebraicity`:
  Corollary 3.4 (discontinuity of multiplication).

## Source correspondence

* `Group_paper__Serhii_version___1_.tex`:
  Section 1 (`\label{thmain1}` at line 242, `\label{hype}` at line 264, `\label{CorolD}` at
  line 270, Corollary 1.15 at line 283) and Section 3 (`\label{SN nice zariski neighbourhood}`
  at line 426, folklore Lemma 3.3 at line 533, and lines 615–708).

## Formalization notes

None.
-/

@[expose] public section

open PaperLib Set Topology

namespace Papers.arxiv_2506_11500

section HyperconnectedZariski

private def definedSuffixCount {X : Type*} {G : Subgroup (Equiv.Perm X)}
    (b : X ≃. X) (x : X) : List G → ℕ
  | [] => 0
  | [_] => 1
  | _ :: c :: rest =>
    match evalCoeffsRight b (c :: rest) x with
    | none => definedSuffixCount b x (c :: rest)
    | some u =>
      match b u with
      | none => definedSuffixCount b x (c :: rest)
      | some _ => 1 + definedSuffixCount b x (c :: rest)

private lemma definedSuffixCount_le_length {X : Type*} {G : Subgroup (Equiv.Perm X)}
    (b : X ≃. X) (x : X) : ∀ cs : List G, definedSuffixCount b x cs ≤ cs.length
  | [] => le_rfl
  | [_] => le_rfl
  | a :: c :: rest => by
    rw [definedSuffixCount]
    have ih := definedSuffixCount_le_length b x (c :: rest)
    simp only [List.length_cons] at ih ⊢
    cases evalCoeffsRight b (c :: rest) x with
    | none =>
      dsimp only
      omega
    | some u =>
      dsimp only
      cases b u with
      | none =>
        dsimp only
        omega
      | some _ =>
        dsimp only
        omega

private lemma definedSuffixCount_mono {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {b b' : X ≃. X} (hsub : ∀ u v : X, b u = some v → b' u = some v) :
    ∀ (cs : List G) (x : X), definedSuffixCount b x cs ≤ definedSuffixCount b' x cs
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | a :: c :: rest, x => by
    rw [definedSuffixCount, definedSuffixCount]
    have ih := definedSuffixCount_mono hsub (c :: rest) x
    cases hev : evalCoeffsRight b (c :: rest) x with
    | none =>
      dsimp only
      cases evalCoeffsRight b' (c :: rest) x with
      | none => exact ih
      | some u' =>
        dsimp only
        cases b' u' with
        | none => exact ih
        | some _ =>
          dsimp only
          omega
    | some u =>
      rw [evalCoeffsRight_mono hsub (c :: rest) x u hev]
      dsimp only
      cases hbu : b u with
      | none =>
        dsimp only
        cases b' u with
        | none => exact ih
        | some _ =>
          dsimp only
          omega
      | some v =>
        rw [hsub u v hbu]
        dsimp only
        omega

private lemma definedSuffixCount_strict_of_suffix {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {b b' : X ≃. X} (hsub : ∀ u v : X, b u = some v → b' u = some v)
    (a c : G) (tl : List G) (q q' : X) (x : X)
    (hq : evalCoeffsRight b (c :: tl) x = some q)
    (hbq : b q = none) (hb'q : b' q = some q') :
    ∀ cs : List G, (a :: c :: tl) <:+ cs →
      definedSuffixCount b x cs < definedSuffixCount b' x cs
  | [], hsuf => by
    obtain ⟨pre, hpre⟩ := hsuf
    cases pre <;> cases hpre
  | [_], hsuf => by
    obtain ⟨pre, hpre⟩ := hsuf
    cases pre with
    | nil => cases hpre
    | cons _ pre' => cases pre' <;> cases hpre
  | d :: e :: rest, hsuf => by
    rcases hsuf with ⟨pre, hpre⟩
    cases pre with
    | nil =>
      simp only [List.nil_append] at hpre
      injection hpre with hd he_rest
      subst hd
      have hce : c :: tl = e :: rest := he_rest
      rw [definedSuffixCount, definedSuffixCount, ← hce, hq,
        evalCoeffsRight_mono hsub (c :: tl) x q hq]
      dsimp only
      rw [hbq, hb'q]
      dsimp only
      have ih := definedSuffixCount_mono hsub (c :: tl) x
      omega
    | cons p pre' =>
      simp only [List.cons_append] at hpre
      injection hpre with _ htail
      have hsuf' : (a :: c :: tl) <:+ (e :: rest) := ⟨pre', htail⟩
      have ih := definedSuffixCount_strict_of_suffix hsub a c tl q q' x hq hbq hb'q
        (e :: rest) hsuf'
      rw [definedSuffixCount, definedSuffixCount]
      cases hev : evalCoeffsRight b (e :: rest) x with
      | none =>
        dsimp only
        cases evalCoeffsRight b' (e :: rest) x with
        | none => exact ih
        | some u' =>
          dsimp only
          cases b' u' with
          | none => exact ih
          | some _ =>
            dsimp only
            omega
      | some u =>
        rw [evalCoeffsRight_mono hsub (e :: rest) x u hev]
        dsimp only
        cases hbu : b u with
        | none =>
          dsimp only
          cases b' u with
          | none => exact ih
          | some _ =>
            dsimp only
            omega
        | some v =>
          rw [hsub u v hbu]
          dsimp only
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

/-- **Key extension lemma (Section 3)**: Given an infinite set $X$, a subgroup
$G \le \mathrm{Sym}(X)$ with no algebraicity, and $k$-rowed ragged matrices $(P, Q)$ over $G$
whose rows have distinct constant terms `(P.rows i).last ≠ (Q.rows i).last`, there exists
$g \in G$ lying in $N_{P, Q}$ (`P.zariskiSet Q`). -/
theorem exists_mem_zariskiSet {X : Type*}
    {G : Subgroup (Equiv.Perm X)} (hnoalg : Equiv.Perm.HasNoAlgebraicity G)
    {k : ℕ} {P Q : RaggedMatrix G k}
    (hnice_last : ∀ i : Fin k, (P.rows i).last ≠ (Q.rows i).last) :
    ∃ g : G, g ∈ RaggedMatrix.zariskiSet P Q := by
  classical
  let C : Finset G :=
    Finset.univ.biUnion fun i : Fin k =>
      (P.rows i).factors.toFinset ∪ {(P.rows i).last} ∪
      ((Q.rows i).factors.toFinset ∪ {(Q.rows i).last})
  have hC_mem : ∀ (i : Fin k),
      (∀ a ∈ monoidPolyCoeffs (P.rows i), a ∈ C) ∧
      (∀ b ∈ monoidPolyCoeffs (Q.rows i), b ∈ C) := by
    intro i
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · simp only [monoidPolyCoeffs, List.mem_append, List.mem_singleton] at ha
      simp only [C, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
        List.mem_toFinset, Finset.mem_singleton]
      exact ⟨i, by tauto⟩
    · simp only [monoidPolyCoeffs, List.mem_append, List.mem_singleton] at hb
      simp only [C, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
        List.mem_toFinset, Finset.mem_singleton]
      exact ⟨i, by tauto⟩
  let Fset : Finset G :=
    {1} ∪ C ∪ C.image Inv.inv ∪
    (C.biUnion fun a => C.image fun b => a * b) ∪
    (C.biUnion fun a => C.image fun b => a * b⁻¹) ∪
    (C.biUnion fun a => C.image fun b => a⁻¹ * b) ∪
    (C.biUnion fun a => C.image fun b => a⁻¹ * b⁻¹)
  have hCinvF : ∀ a ∈ C, a⁻¹ ∈ Fset := fun a ha => by
    simp only [Fset, Finset.mem_union, Finset.mem_image]
    left; left; left; left; right
    exact ⟨a, ha, rfl⟩
  have hCinvCF : ∀ a ∈ C, ∀ b ∈ C, a⁻¹ * b ∈ Fset := fun a ha b hb => by
    simp only [Fset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    left; right
    exact ⟨a, ha, b, hb, rfl⟩
  have hm_ex : ∀ i : Fin k, ∃ w : X,
      (((P.rows i).last : Equiv.Perm X) w) ≠ (((Q.rows i).last : Equiv.Perm X) w) := by
    intro i
    by_contra h
    push Not at h
    exact hnice_last i (Subtype.ext (Equiv.ext h))
  choose m hm_last using hm_ex
  let Good (b : X ≃. X) : Prop :=
    (Equiv.Perm.pEquivDom b).Finite ∧
    (∃ g ∈ G, Equiv.Perm.ExtendsPEquiv (g : Equiv.Perm X) b) ∧
    (∀ (i : Fin k) (suf₁ suf₂ : List G) (y₁ y₂ : X),
      suf₁ <:+ monoidPolyCoeffs (P.rows i) → suf₂ <:+ monoidPolyCoeffs (Q.rows i) →
      evalCoeffsRight b suf₁ (m i) = some y₁ →
      evalCoeffsRight b suf₂ (m i) = some y₂ →
      y₁ ≠ y₂)
  have hGood₀ : Good (⊥ : X ≃. X) := by
    refine ⟨?_, ?_, ?_⟩
    · refine Set.finite_empty.subset fun u hu => ?_
      simp [Equiv.Perm.mem_pEquivDom_iff] at hu
    · exact ⟨1, one_mem G, fun u v huv => by simp at huv⟩
    · intro i suf₁ suf₂ y₁ y₂ hsuf₁ hsuf₂ hev₁ hev₂
      have hlen_bot : ∀ (p : MonoidPolynomial G) (suf : List G) (y : X),
          suf <:+ monoidPolyCoeffs p →
          evalCoeffsRight (⊥ : X ≃. X) suf (m i) = some y →
          suf = [p.last] := by
        intro p suf y hsuf hev
        cases suf with
        | nil => simp [evalCoeffsRight] at hev
        | cons a rest =>
          cases rest with
          | nil =>
            obtain ⟨pre, hpre⟩ := hsuf
            have hlast : a = p.last :=
              List.singleton_inj.mp (List.append_inj_right' hpre rfl)
            subst hlast
            rfl
          | cons c rest' =>
            simp [evalCoeffsRight] at hev
      have hs1 := hlen_bot (P.rows i) suf₁ y₁ hsuf₁ hev₁
      have hs2 := hlen_bot (Q.rows i) suf₂ y₂ hsuf₂ hev₂
      subst hs1 hs2
      simp only [evalCoeffsRight, Option.some.injEq] at hev₁ hev₂
      subst hev₁ hev₂
      exact hm_last i
  let score (b : X ≃. X) : ℕ :=
    ∑ i : Fin k,
      (definedSuffixCount b (m i) (monoidPolyCoeffs (P.rows i)) +
       definedSuffixCount b (m i) (monoidPolyCoeffs (Q.rows i)))
  let maxScore : ℕ :=
    ∑ i : Fin k, ((monoidPolyCoeffs (P.rows i)).length + (monoidPolyCoeffs (Q.rows i)).length)
  have hstep : ∀ b : X ≃. X, Good b →
      (∀ i : Fin k,
        (evalCoeffsRight b (monoidPolyCoeffs (P.rows i)) (m i)).isSome ∧
        (evalCoeffsRight b (monoidPolyCoeffs (Q.rows i)) (m i)).isSome) ∨
      ∃ b' : X ≃. X, Good b' ∧ score b < score b' := by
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
          ∃ (b' : X ≃. X), (∀ u v : X, b u = some v → b' u = some v) ∧
            Good b' ∧
            definedSuffixCount b (m j) (monoidPolyCoeffs p) <
              definedSuffixCount b' (m j) (monoidPolyCoeffs p) := by
        intro p hpnone
        obtain ⟨a, c, tl, q, hsuf, hq_eval, hqdom⟩ :=
          exists_unextended_suffix (monoidPolyCoeffs p) (m j)
            (by simp [monoidPolyCoeffs]) hpnone
        rcases hb with ⟨hbdom, hbext, hbneq⟩
        let T : Set X :=
          Equiv.Perm.pEquivDom b ∪ Equiv.Perm.pEquivImg b ∪ {q} ∪ Set.range m
        have hTfin : T.Finite :=
          ((hbdom.union (Equiv.Perm.finite_pEquivImg_of_finite_pEquivDom hbdom)).union
            (Set.finite_singleton q)).union (Set.finite_range m)
        let TP : Set X := {z : X | ∃ t ∈ T, ∃ f ∈ Fset, z = (f : Equiv.Perm X) t}
        have hTPfin : TP.Finite := by
          have heq : TP = ⋃ f ∈ (Fset : Set G), (fun t : X => (f : Equiv.Perm X) t) '' T := by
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
        have hsub : ∀ u v : X, b u = some v → b' u = some v := by
          intro u v huv
          have huq : u ≠ q := fun h => hqdom (h ▸ Equiv.Perm.mem_pEquivDom_of_eq_some huv)
          exact (Equiv.Perm.pEquivInsert_apply_of_ne b hqdom hq'img huq).trans huv
        have hq'_not_T : ∀ f ∈ Fset, (f : Equiv.Perm X) q' ∉ T := by
          intro f hf hmemT
          apply hq'TP
          refine ⟨(f : Equiv.Perm X) q', hmemT, f⁻¹, ?_, by simp⟩
          simp only [Fset, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
            Finset.mem_singleton] at hf ⊢
          rcases hf with (((((rfl | hc) | ⟨a', ha', rfl⟩) | ⟨a', ha', b₁, hb₁, rfl⟩) |
            ⟨a', ha', b₁, hb₁, rfl⟩) | ⟨a', ha', b₁, hb₁, rfl⟩) | ⟨a', ha', b₁, hb₁, rfl⟩
          · left; left; left; left; left; left; simp
          · left; left; left; left; right; exact ⟨f, hc, rfl⟩
          · left; left; left; left; left; right; simpa using ha'
          · right; refine ⟨b₁, hb₁, a', ha', ?_⟩; simp [mul_inv_rev]
          · left; left; right; refine ⟨b₁, hb₁, a', ha', ?_⟩; simp [mul_inv_rev]
          · left; right; refine ⟨b₁, hb₁, a', ha', ?_⟩; simp [mul_inv_rev]
          · left; left; left; right; refine ⟨b₁, hb₁, a', ha', ?_⟩; simp [mul_inv_rev]
        have hCF : ∀ a ∈ C, a ∈ Fset := fun a ha =>
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))))
        have hq'_not_dom : ∀ d ∈ C, (d : Equiv.Perm X) q' ∉ Equiv.Perm.pEquivDom b' := by
          intro d hdC hdom'
          rw [Equiv.Perm.mem_pEquivDom_iff, Option.isSome_iff_exists] at hdom'
          obtain ⟨v, hv⟩ := hdom'
          by_cases hdq : (d : Equiv.Perm X) q' = q
          · have hqT : q ∈ T := Or.inl (Or.inr (mem_singleton q))
            exact hq'_not_T d (hCF d hdC) (hdq.symm ▸ hqT)
          · rw [Equiv.Perm.pEquivInsert_apply_of_ne b hqdom hq'img hdq] at hv
            have : (d : Equiv.Perm X) q' ∈ T :=
              Or.inl (Or.inl (Or.inl (Equiv.Perm.mem_pEquivDom_of_eq_some hv)))
            exact hq'_not_T d (hCF d hdC) this
        refine ⟨b', hsub, ?_, ?_⟩
        · refine ⟨?_, ⟨g', hg'G, hg'ext⟩, ?_⟩
          · refine (hbdom.union (Set.finite_singleton q)).subset ?_
            intro u hu
            rw [Equiv.Perm.mem_pEquivDom_iff, Option.isSome_iff_exists] at hu
            obtain ⟨v, hv⟩ := hu
            by_cases huq : u = q
            · exact Or.inr (mem_singleton_iff.mpr huq)
            · rw [Equiv.Perm.pEquivInsert_apply_of_ne b hqdom hq'img huq] at hv
              exact Or.inl (Equiv.Perm.mem_pEquivDom_of_eq_some hv)
          · intro i suf₁ suf₂ y₁ y₂ hsuf₁ hsuf₂ hev₁ hev₂ heq_y
            subst heq_y
            have hsuf₁_nd : ∀ d ∈ suf₁, (d : Equiv.Perm X) q' ∉ Equiv.Perm.pEquivDom b' :=
              fun d hd => hq'_not_dom d ((hC_mem i).1 d (hsuf₁.subset hd))
            have hsuf₂_nd : ∀ d ∈ suf₂, (d : Equiv.Perm X) q' ∉ Equiv.Perm.pEquivDom b' :=
              fun d hd => hq'_not_dom d ((hC_mem i).2 d (hsuf₂.subset hd))
            rcases evalCoeffsRight_insert_step b q q' hqdom hq'img suf₁ (m i) y₁ hsuf₁_nd hev₁ with
              h1b | ⟨a₁, rest₁, rfl, hne₁, hq₁, rfl⟩
            · rcases evalCoeffsRight_insert_step b q q' hqdom hq'img
                suf₂ (m i) y₁ hsuf₂_nd hev₂ with
                h2b | ⟨a₂, rest₂, rfl, _, _, heq_a⟩
              · exact hbneq i suf₁ suf₂ y₁ y₁ hsuf₁ hsuf₂ h1b h2b rfl
              · rcases suf₁ with _ | ⟨d₀, _ | ⟨d₁, tl₁⟩⟩
                · simp [evalCoeffsRight] at h1b
                · simp only [evalCoeffsRight, Option.some.injEq] at h1b
                  have hd₀C : d₀ ∈ C := (hC_mem i).1 d₀ (hsuf₁.subset (by simp))
                  have ha₂C : a₂ ∈ C := (hC_mem i).2 a₂ (hsuf₂.subset (by simp))
                  have hq'eq : ((a₂⁻¹ * d₀ : G) : Equiv.Perm X) (m i) = q' := by
                    calc ((a₂⁻¹ * d₀ : G) : Equiv.Perm X) (m i)
                        = (a₂ : Equiv.Perm X)⁻¹ ((d₀ : Equiv.Perm X) (m i)) := rfl
                      _ = (a₂ : Equiv.Perm X)⁻¹ ((a₂ : Equiv.Perm X) q') := by rw [h1b, heq_a]
                      _ = q' := Equiv.symm_apply_apply (a₂ : Equiv.Perm X) q'
                  exact hq'TP ⟨m i, Or.inr ⟨i, rfl⟩, a₂⁻¹ * d₀, hCinvCF a₂ ha₂C d₀ hd₀C, hq'eq.symm⟩
                · obtain ⟨w, hw_mem, z', hz'img, hy₁_w⟩ :=
                    evalCoeffsRight_head_mem_img (d₀ :: d₁ :: tl₁) (m i) y₁ (by simp) h1b
                  have hwC : w ∈ C := (hC_mem i).1 w (hsuf₁.subset hw_mem)
                  have ha₂C : a₂ ∈ C := (hC_mem i).2 a₂ (hsuf₂.subset (by simp))
                  have hq'eq : ((a₂⁻¹ * w : G) : Equiv.Perm X) z' = q' := by
                    calc ((a₂⁻¹ * w : G) : Equiv.Perm X) z'
                        = (a₂ : Equiv.Perm X)⁻¹ ((w : Equiv.Perm X) z') := rfl
                      _ = (a₂ : Equiv.Perm X)⁻¹ ((a₂ : Equiv.Perm X) q') := by rw [← hy₁_w, heq_a]
                      _ = q' := Equiv.symm_apply_apply (a₂ : Equiv.Perm X) q'
                  exact hq'TP ⟨z', Or.inl (Or.inl (Or.inr hz'img)), a₂⁻¹ * w,
                    hCinvCF a₂ ha₂C w hwC, hq'eq.symm⟩
            · rcases evalCoeffsRight_insert_step b q q' hqdom hq'img
                suf₂ (m i) ((a₁ : Equiv.Perm X) q') hsuf₂_nd hev₂ with
                h2b | ⟨a₂, rest₂, rfl, hne₂, hq₂, _⟩
              · rcases suf₂ with _ | ⟨d₀, _ | ⟨d₁, tl₂⟩⟩
                · simp [evalCoeffsRight] at h2b
                · simp only [evalCoeffsRight, Option.some.injEq] at h2b
                  have hd₀C : d₀ ∈ C := (hC_mem i).2 d₀ (hsuf₂.subset (by simp))
                  have ha₁C : a₁ ∈ C := (hC_mem i).1 a₁ (hsuf₁.subset (by simp))
                  have hq'eq : ((a₁⁻¹ * d₀ : G) : Equiv.Perm X) (m i) = q' := by
                    calc ((a₁⁻¹ * d₀ : G) : Equiv.Perm X) (m i)
                        = (a₁ : Equiv.Perm X)⁻¹ ((d₀ : Equiv.Perm X) (m i)) := rfl
                      _ = (a₁ : Equiv.Perm X)⁻¹ ((a₁ : Equiv.Perm X) q') := by rw [h2b]
                      _ = q' := Equiv.symm_apply_apply (a₁ : Equiv.Perm X) q'
                  exact hq'TP ⟨m i, Or.inr ⟨i, rfl⟩, a₁⁻¹ * d₀, hCinvCF a₁ ha₁C d₀ hd₀C, hq'eq.symm⟩
                · obtain ⟨w, hw_mem, z', hz'img, hy₂_w⟩ :=
                    evalCoeffsRight_head_mem_img (d₀ :: d₁ :: tl₂) (m i)
                      ((a₁ : Equiv.Perm X) q') (by simp) h2b
                  have hwC : w ∈ C := (hC_mem i).2 w (hsuf₂.subset hw_mem)
                  have ha₁C : a₁ ∈ C := (hC_mem i).1 a₁ (hsuf₁.subset (by simp))
                  have hq'eq : ((a₁⁻¹ * w : G) : Equiv.Perm X) z' = q' := by
                    calc ((a₁⁻¹ * w : G) : Equiv.Perm X) z'
                        = (a₁ : Equiv.Perm X)⁻¹ ((w : Equiv.Perm X) z') := rfl
                      _ = (a₁ : Equiv.Perm X)⁻¹ ((a₁ : Equiv.Perm X) q') := by rw [← hy₂_w]
                      _ = q' := Equiv.symm_apply_apply (a₁ : Equiv.Perm X) q'
                  exact hq'TP ⟨z', Or.inl (Or.inl (Or.inr hz'img)), a₁⁻¹ * w,
                    hCinvCF a₁ ha₁C w hwC, hq'eq.symm⟩
              · have hs1 : rest₁ <:+ monoidPolyCoeffs (P.rows i) :=
                  (List.suffix_cons a₁ rest₁).trans hsuf₁
                have hs2 : rest₂ <:+ monoidPolyCoeffs (Q.rows i) :=
                  (List.suffix_cons a₂ rest₂).trans hsuf₂
                exact hbneq i rest₁ rest₂ q q hs1 hs2 hq₁ hq₂ rfl
        · exact definedSuffixCount_strict_of_suffix hsub a c tl q q' (m j) hq_eval
            (Option.not_isSome_iff_eq_none.mp hqdom)
            (Equiv.Perm.pEquivInsert_apply_self b q q' hqdom hq'img)
            (monoidPolyCoeffs p) hsuf
      rcases hj' with hpnone | hqnone
      · obtain ⟨b', hsub, hb', hlt_j⟩ := hstep_single (P.rows j) hpnone
        refine ⟨b', hb', Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩⟩
        · exact Nat.add_le_add
            (definedSuffixCount_mono hsub _ (m i))
            (definedSuffixCount_mono hsub _ (m i))
        · exact Nat.add_lt_add_of_lt_of_le hlt_j (definedSuffixCount_mono hsub _ (m j))
      · obtain ⟨b', hsub, hb', hlt_j⟩ := hstep_single (Q.rows j) hqnone
        refine ⟨b', hb', Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩⟩
        · exact Nat.add_le_add
            (definedSuffixCount_mono hsub _ (m i))
            (definedSuffixCount_mono hsub _ (m i))
        · exact Nat.add_lt_add_of_le_of_lt (definedSuffixCount_mono hsub _ (m j)) hlt_j
  have hscore_le : ∀ b : X ≃. X, score b ≤ maxScore := fun b =>
    Finset.sum_le_sum fun i _ =>
      Nat.add_le_add
        (definedSuffixCount_le_length b (m i) _)
        (definedSuffixCount_le_length b (m i) _)
  have hreach : ∀ d : ℕ, ∀ b : X ≃. X, Good b → maxScore - score b ≤ d →
      ∃ b_end : X ≃. X, Good b_end ∧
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
  obtain ⟨b_end, ⟨_, ⟨g, hgG, hgext⟩, hbneq⟩, hdone⟩ :=
    hreach maxScore ⊥ hGood₀ (by omega)
  refine ⟨⟨g, hgG⟩, ?_⟩
  intro i
  obtain ⟨hp_some, hq_some⟩ := hdone i
  obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp hp_some
  obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp hq_some
  have hne_y : y₁ ≠ y₂ :=
    hbneq i (monoidPolyCoeffs (P.rows i)) (monoidPolyCoeffs (Q.rows i)) y₁ y₂
      (List.suffix_refl _) (List.suffix_refl _) hy₁ hy₂
  have heval1 : (((P.rows i).eval ⟨g, hgG⟩ : G) : Equiv.Perm X) (m i) = y₁ := by
    simpa [MonoidPolynomial.eval_def] using
      evalCoeffsRight_sound (g := ⟨g, hgG⟩) hgext (P.rows i).last (P.rows i).factors (m i) y₁ hy₁
  have heval2 : (((Q.rows i).eval ⟨g, hgG⟩ : G) : Equiv.Perm X) (m i) = y₂ := by
    simpa [MonoidPolynomial.eval_def] using
      evalCoeffsRight_sound (g := ⟨g, hgG⟩) hgext (Q.rows i).last (Q.rows i).factors (m i) y₂ hy₂
  intro heq_poly
  apply hne_y
  rw [← heval1, ← heval2, heq_poly]

private lemma exists_finset_semigroupPolynomial_subset {S : Type*} [Semigroup S]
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
  let A : RaggedMatrix (WithOne S) (Fintype.card T) :=
    ⟨fun i => (PQ (e i)).1⟩
  let B : RaggedMatrix (WithOne S) (Fintype.card T) :=
    ⟨fun i => (PQ (e i)).2⟩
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

/-- **Lemma 3.2** (`\label{SN nice zariski neighbourhood}`, Section 3): For every cancellative
monoid $S$, the semigroup Zariski topology $\mathfrak{Z}(S)$ admits a topological basis
consisting of the sets $N_{A, B}$ (`RaggedMatrix.zariskiSet A B`) where $(A, B)$ are
$k$-rowed ragged matrices over $S$ satisfying `RaggedMatrix.IsNice A B`, i.e., for every row
$i \in \{0, \dots, k - 1\}$, $\deg(A_i) > 0$ or $\deg(B_i) > 0$, and $a_{i, 0} \neq b_{i, 0}$. -/
theorem isTopologicalBasis_nice_zariskiSet (S : Type*) [CancelMonoid S] :
    @TopologicalSpace.IsTopologicalBasis S (semigroupZariskiTopology S)
      {U : Set S | ∃ (k : ℕ) (A B : RaggedMatrix S k),
        RaggedMatrix.IsNice A B ∧ U = RaggedMatrix.zariskiSet A B} := by
  classical
  let : TopologicalSpace S := semigroupZariskiTopology S
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨k, A, B, _, rfl⟩
    exact RaggedMatrix.isOpen_zariskiSet A B
  · intro x U hxU hU
    obtain ⟨n, A₀, B₀, hx₀, hsub₀⟩ := exists_finset_semigroupPolynomial_subset hU hxU
    rcases subsingleton_or_nontrivial S with hsub | hnt
    · let A : RaggedMatrix S 0 := ⟨Fin.elim0⟩
      let B : RaggedMatrix S 0 := ⟨Fin.elim0⟩
      refine ⟨RaggedMatrix.zariskiSet A B, ⟨0, A, B, fun i => Fin.elim0 i, rfl⟩,
        fun i => Fin.elim0 i, ?_⟩
      intro y _
      rw [Subsingleton.elim y x]
      exact hxU
    · let rowSet : Fin n → Set S := fun i =>
        {y : S | (A₀.rows i).eval (y : WithOne S) ≠ (B₀.rows i).eval (y : WithOne S)}
      let I := {i : Fin n // rowSet i ≠ Set.univ}
      let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
      let A₁ : RaggedMatrix S (Fintype.card I) :=
        ⟨fun j => SemigroupPolynomial.toMonoidPolynomial (A₀.rows (eI j).1)⟩
      let B₁ : RaggedMatrix S (Fintype.card I) :=
        ⟨fun j => SemigroupPolynomial.toMonoidPolynomial (B₀.rows (eI j).1)⟩
      have hrow_eq : ∀ i : Fin n, rowSet i ≠ Set.univ →
          rowSet i = {y : S | (SemigroupPolynomial.toMonoidPolynomial (A₀.rows i)).eval y ≠
            (SemigroupPolynomial.toMonoidPolynomial (B₀.rows i)).eval y} := by
        intro i hne
        exact (isOpen_of_subbasis_semigroupZariski (A₀.rows i) (B₀.rows i)).resolve_left hne
      have hx₁ : x ∈ RaggedMatrix.zariskiSet A₁ B₁ := by
        intro j
        have hxj : x ∈ rowSet (eI j).1 := hx₀ (eI j).1
        rw [hrow_eq (eI j).1 (eI j).2] at hxj
        exact hxj
      obtain ⟨k, P, Q, hPQ_eq, hPQ_nice⟩ := RaggedMatrix.exists_isNice_eq A₁ B₁ ⟨x, hx₁⟩
      refine ⟨RaggedMatrix.zariskiSet P Q, ⟨k, P, Q, hPQ_nice, rfl⟩, ?_, ?_⟩
      · rw [hPQ_eq]
        exact hx₁
      · rw [hPQ_eq]
        intro y hy
        apply hsub₀
        intro i
        by_cases hi : rowSet i = Set.univ
        · change y ∈ rowSet i
          rw [hi]
          exact mem_univ y
        · have hyj := hy (eI.symm ⟨i, hi⟩)
          simp only [A₁, B₁, Equiv.apply_symm_apply] at hyj
          change y ∈ rowSet i
          rw [hrow_eq i hi]
          exact hyj

/-- **Lemma 3.3** (`Folklore`, Section 3): A subgroup $G \le \mathrm{Sym}(X)$ has no
algebraicity if and only if for every finite partial bijection $b$ of $X$ admitting an
extension in $G$ and every $q \in X \setminus \mathrm{dom}(b)$, infinitely many points
$a \in X \setminus \mathrm{im}(b)$ satisfy that $b \cup \{(q, a)\}$ extends to an element
of $G$. -/
theorem hasNoAlgebraicity_iff_forall_pEquiv {X : Type*}
    (G : Subgroup (Equiv.Perm X)) :
    Equiv.Perm.HasNoAlgebraicity G ↔
      ∀ b : X ≃. X, (Equiv.Perm.pEquivDom b).Finite →
        (∃ g ∈ G, Equiv.Perm.ExtendsPEquiv (g : Equiv.Perm X) b) →
        ∀ q : X, (hq : q ∉ Equiv.Perm.pEquivDom b) →
          {a : X | ∃ (ha : a ∉ Equiv.Perm.pEquivImg b) (g : Equiv.Perm X),
            g ∈ G ∧ Equiv.Perm.ExtendsPEquiv g
              (Equiv.Perm.pEquivInsert b q a hq ha)}.Infinite :=
  Equiv.Perm.hasNoAlgebraicity_iff_forall_pEquiv G

private def polyHead {M : Type*} (p : MonoidPolynomial M) : M :=
  match p.factors with
  | [] => p.last
  | a :: _ => a

private lemma polyHead_append_singleton {M : Type*} (l : List M) (x y : M) :
    polyHead ⟨l ++ [x], y⟩ = polyHead ⟨l, x⟩ := by
  cases l <;> rfl

private def toOpPoly {M : Type*} : MonoidPolynomial M → MonoidPolynomial Mᵐᵒᵖ
  | ⟨[], last⟩ => ⟨[], MulOpposite.op last⟩
  | ⟨a :: rest, last⟩ =>
    let r := toOpPoly ⟨rest, last⟩
    ⟨r.factors ++ [r.last], MulOpposite.op a⟩

private lemma polyHead_toOpPoly {M : Type*} (p : MonoidPolynomial M) :
    polyHead (toOpPoly p) = MulOpposite.op p.last := by
  rcases p with ⟨factors, last⟩
  induction factors with
  | nil => simp [toOpPoly, polyHead]
  | cons a rest ih =>
    simp only [toOpPoly, polyHead_append_singleton]
    exact ih

private lemma evalFactors_append_singleton {M : Type*} [Monoid M] (x : M) (l : List M) (c : M) :
    MonoidPolynomial.evalFactors x (l ++ [c]) =
      MonoidPolynomial.evalFactors x l * c * x := by
  induction l with
  | nil => simp [MonoidPolynomial.evalFactors_cons]
  | cons a rest ih =>
    simp only [List.cons_append, MonoidPolynomial.evalFactors_cons, ih, mul_assoc]

private lemma toOpPoly_eval {M : Type*} [Monoid M] (p : MonoidPolynomial M) (x : M) :
    (toOpPoly p).eval (MulOpposite.op x) = MulOpposite.op (p.eval x) := by
  rcases p with ⟨factors, last⟩
  induction factors with
  | nil => simp [toOpPoly, MonoidPolynomial.eval_def]
  | cons a rest ih =>
    simp only [toOpPoly, MonoidPolynomial.eval_def, MonoidPolynomial.evalFactors_cons,
      evalFactors_append_singleton] at ih ⊢
    rw [ih]
    apply MulOpposite.unop_injective
    simp [MulOpposite.unop_mul, mul_assoc]

private def fromOpPoly {M : Type*} : MonoidPolynomial Mᵐᵒᵖ → MonoidPolynomial M
  | ⟨[], last⟩ => ⟨[], MulOpposite.unop last⟩
  | ⟨a :: rest, last⟩ =>
    let r := fromOpPoly ⟨rest, last⟩
    ⟨r.factors ++ [r.last], MulOpposite.unop a⟩

private lemma last_fromOpPoly {M : Type*} (q : MonoidPolynomial Mᵐᵒᵖ) :
    (fromOpPoly q).last = MulOpposite.unop (polyHead q) := by
  rcases q with ⟨factors, last⟩
  cases factors <;> simp [fromOpPoly, polyHead]

private lemma fromOpPoly_eval {M : Type*} [Monoid M] (q : MonoidPolynomial Mᵐᵒᵖ) (x : M) :
    MulOpposite.op ((fromOpPoly q).eval x) = q.eval (MulOpposite.op x) := by
  rcases q with ⟨factors, last⟩
  induction factors with
  | nil => simp [fromOpPoly, MonoidPolynomial.eval_def]
  | cons a rest ih =>
    simp only [fromOpPoly, MonoidPolynomial.eval_def, MonoidPolynomial.evalFactors_cons,
      evalFactors_append_singleton] at ih ⊢
    rw [MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_unop, ih, ← mul_assoc, ← mul_assoc]

/-- **Theorem 1.12** (`\label{hype}`): For every infinite set $X$ and every subgroup
$G \le \mathrm{Sym}(X)$ with no algebraicity, the semigroup Zariski topology $\mathfrak{Z}(G)$
is hyperconnected (`PreirreducibleSpace`). -/
theorem preirreducibleSpace_semigroupZariskiTopology_of_hasNoAlgebraicity
    {X : Type*} [Infinite X] {G : Subgroup (Equiv.Perm X)}
    (hnoalg : Equiv.Perm.HasNoAlgebraicity G) :
    @PreirreducibleSpace G (semigroupZariskiTopology G) := by
  classical
  let : TopologicalSpace G := semigroupZariskiTopology G
  refine PreirreducibleSpace.of_forall_nonempty_inter fun U V hU hV ⟨x₁, hx₁U⟩ ⟨x₂, hx₂V⟩ => ?_
  obtain ⟨k₁, A₁, B₁, hx₁AB, hAB₁U⟩ := exists_finset_semigroupPolynomial_subset hU hx₁U
  obtain ⟨k₂, A₂, B₂, hx₂AB, hAB₂V⟩ := exists_finset_semigroupPolynomial_subset hV hx₂V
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
  have hreduce : ∀ {k : ℕ} (A B : RaggedMatrix (WithOne G) k) (x : G),
      (x : WithOne G) ∈ RaggedMatrix.zariskiSet A B →
      ∃ (k' : ℕ) (AG BG : RaggedMatrix G k'),
        x ∈ RaggedMatrix.zariskiSet AG BG ∧
        ∀ g : G, g ∈ RaggedMatrix.zariskiSet AG BG →
          (g : WithOne G) ∈ RaggedMatrix.zariskiSet A B := by
    intro k A B x hxAB
    let P_keep : Fin k → Prop := fun i =>
      ¬ ((A.rows i).factors = [] ∧ (A.rows i).last = 1) ∧
      ¬ ((B.rows i).factors = [] ∧ (B.rows i).last = 1)
    let I := {i : Fin k // P_keep i}
    let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let AG : RaggedMatrix G (Fintype.card I) := ⟨fun j => mapPoly (A.rows (eI j).1)⟩
    let BG : RaggedMatrix G (Fintype.card I) := ⟨fun j => mapPoly (B.rows (eI j).1)⟩
    refine ⟨Fintype.card I, AG, BG, ?_, ?_⟩
    · intro j
      have hAi : (A.rows (eI j).1).factors ≠ [] ∨ (A.rows (eI j).1).last ≠ 1 :=
        not_and_or.mp (eI j).2.1
      have hBi : (B.rows (eI j).1).factors ≠ [] ∨ (B.rows (eI j).1).last ≠ 1 :=
        not_and_or.mp (eI j).2.2
      have hxi := hxAB (eI j).1
      simp only [MonoidPolynomial.eval_def] at hxi
      rw [heval_nonone _ _ x hAi, heval_nonone _ _ x hBi, ne_eq, WithOne.coe_inj] at hxi
      exact hxi
    · intro g hgAG i
      by_cases hA1 : (A.rows i).factors = [] ∧ (A.rows i).last = 1
      · have hBnot1 : ¬ ((B.rows i).factors = [] ∧ (B.rows i).last = 1) := by
          intro hB1
          have hx := hxAB i
          rw [(SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one
                (A.rows i) x).mpr hA1,
            (SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one
                (B.rows i) x).mpr hB1] at hx
          exact hx rfl
        rw [(SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one (A.rows i) g).mpr hA1]
        exact fun h => hBnot1
          ((SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one (B.rows i) g).mp h.symm)
      · by_cases hB1 : (B.rows i).factors = [] ∧ (B.rows i).last = 1
        · rw [(SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one
              (B.rows i) g).mpr hB1]
          exact fun h => hA1
            ((SemigroupPolynomial.eval_eq_one_iff_factors_nil_and_last_eq_one (A.rows i) g).mp h)
        · have hj := hgAG (eI.symm ⟨i, ⟨hA1, hB1⟩⟩)
          simp only [AG, BG, Equiv.apply_symm_apply, mapPoly, MonoidPolynomial.eval_def] at hj
          simp only [MonoidPolynomial.eval_def]
          rw [heval_nonone _ _ g (not_and_or.mp hA1), heval_nonone _ _ g (not_and_or.mp hB1),
            ne_eq, WithOne.coe_inj]
          exact hj
  obtain ⟨k₁', A₁G, B₁G, hx₁G, hG₁⟩ := hreduce A₁ B₁ x₁ hx₁AB
  obtain ⟨k₂', A₂G, B₂G, hx₂G, hG₂⟩ := hreduce A₂ B₂ x₂ hx₂AB
  let A₁Op : RaggedMatrix Gᵐᵒᵖ k₁' := ⟨fun i => toOpPoly (A₁G.rows i)⟩
  let B₁Op : RaggedMatrix Gᵐᵒᵖ k₁' := ⟨fun i => toOpPoly (B₁G.rows i)⟩
  let A₂Op : RaggedMatrix Gᵐᵒᵖ k₂' := ⟨fun i => toOpPoly (A₂G.rows i)⟩
  let B₂Op : RaggedMatrix Gᵐᵒᵖ k₂' := ⟨fun i => toOpPoly (B₂G.rows i)⟩
  have hx₁Op : MulOpposite.op x₁ ∈ RaggedMatrix.zariskiSet A₁Op B₁Op := by
    intro i
    simp only [A₁Op, B₁Op, toOpPoly_eval, ne_eq, MulOpposite.op_inj]
    exact hx₁G i
  have hx₂Op : MulOpposite.op x₂ ∈ RaggedMatrix.zariskiSet A₂Op B₂Op := by
    intro i
    simp only [A₂Op, B₂Op, toOpPoly_eval, ne_eq, MulOpposite.op_inj]
    exact hx₂G i
  have hG_nontriv : Nontrivial G := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hinf : (Equiv.Perm.stabilizerOrbit G ∅ x₀).Infinite :=
      hnoalg ∅ Set.finite_empty x₀ (notMem_empty _)
    obtain ⟨y₁, hy₁⟩ := hinf.nonempty
    obtain ⟨y₂, hy₂, hne⟩ := (hinf.sdiff (Set.finite_singleton y₁)).nonempty
    obtain ⟨g₁, hg₁G, _, hg₁⟩ := hy₁
    obtain ⟨g₂, hg₂G, _, hg₂⟩ := hy₂
    refine ⟨⟨⟨g₁, hg₁G⟩, ⟨g₂, hg₂G⟩, fun heq => hne ?_⟩⟩
    rw [← hg₁, ← hg₂, Subtype.mk.inj heq]
    exact mem_singleton _
  have : Nontrivial Gᵐᵒᵖ := MulOpposite.op_injective.nontrivial
  obtain ⟨m₁, P₁Op, Q₁Op, hPQ₁, hnice₁⟩ :=
    RaggedMatrix.exists_isNice_eq A₁Op B₁Op ⟨MulOpposite.op x₁, hx₁Op⟩
  obtain ⟨m₂, P₂Op, Q₂Op, hPQ₂, hnice₂⟩ :=
    RaggedMatrix.exists_isNice_eq A₂Op B₂Op ⟨MulOpposite.op x₂, hx₂Op⟩
  let P : RaggedMatrix G (m₁ + m₂) :=
    ⟨Fin.addCases (fun i => fromOpPoly (P₁Op.rows i)) (fun i => fromOpPoly (P₂Op.rows i))⟩
  let Q : RaggedMatrix G (m₁ + m₂) :=
    ⟨Fin.addCases (fun i => fromOpPoly (Q₁Op.rows i)) (fun i => fromOpPoly (Q₂Op.rows i))⟩
  have hnice_last : ∀ i : Fin (m₁ + m₂), (P.rows i).last ≠ (Q.rows i).last := by
    intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · intro hlast
      apply (hnice₁ i₁).2
      have h1 : P₁Op.head i₁ = MulOpposite.op (P.rows (Fin.castAdd m₂ i₁)).last := by
        simp only [P, Fin.addCases_left, last_fromOpPoly, MulOpposite.op_unop,
          RaggedMatrix.head_def]
        rfl
      have h2 : Q₁Op.head i₁ = MulOpposite.op (Q.rows (Fin.castAdd m₂ i₁)).last := by
        simp only [Q, Fin.addCases_left, last_fromOpPoly, MulOpposite.op_unop,
          RaggedMatrix.head_def]
        rfl
      rw [h1, h2, hlast]
    · intro hlast
      apply (hnice₂ i₂).2
      have h1 : P₂Op.head i₂ = MulOpposite.op (P.rows (Fin.natAdd m₁ i₂)).last := by
        simp only [P, Fin.addCases_right, last_fromOpPoly, MulOpposite.op_unop,
          RaggedMatrix.head_def]
        rfl
      have h2 : Q₂Op.head i₂ = MulOpposite.op (Q.rows (Fin.natAdd m₁ i₂)).last := by
        simp only [Q, Fin.addCases_right, last_fromOpPoly, MulOpposite.op_unop,
          RaggedMatrix.head_def]
        rfl
      rw [h1, h2, hlast]
  obtain ⟨g, hgPQ⟩ := exists_mem_zariskiSet hnoalg hnice_last
  refine ⟨g, hAB₁U (hG₁ g ?_), hAB₂V (hG₂ g ?_)⟩
  · have hg₁ : MulOpposite.op g ∈ RaggedMatrix.zariskiSet P₁Op Q₁Op := by
      intro i₁
      have hi := hgPQ (Fin.castAdd m₂ i₁)
      simp only [P, Q, Fin.addCases_left] at hi
      rw [← fromOpPoly_eval, ← fromOpPoly_eval]
      exact fun h => hi (MulOpposite.op_inj.mp h)
    rw [hPQ₁] at hg₁
    intro i₁
    have hi := hg₁ i₁
    simp only [A₁Op, B₁Op, toOpPoly_eval, ne_eq, MulOpposite.op_inj] at hi
    exact hi
  · have hg₂ : MulOpposite.op g ∈ RaggedMatrix.zariskiSet P₂Op Q₂Op := by
      intro i₂
      have hi := hgPQ (Fin.natAdd m₁ i₂)
      simp only [P, Q, Fin.addCases_right] at hi
      rw [← fromOpPoly_eval, ← fromOpPoly_eval]
      exact fun h => hi (MulOpposite.op_inj.mp h)
    rw [hPQ₂] at hg₂
    intro i₂
    have hi := hg₂ i₂
    simp only [A₂Op, B₂Op, toOpPoly_eval, ne_eq, MulOpposite.op_inj] at hi
    exact hi

/-- **Corollary 1.13** (`\label{CorolD}`): For every infinite set $X$ and every subgroup
$G \le \mathrm{Sym}(X)$ with no algebraicity, $\mathfrak{Z}_3^{\pm}(G)$ is hyperconnected and
hence non-discrete. -/
theorem preirreducibleSpace_boundedGroupZariskiTopology_three
    {X : Type*} [Infinite X] {G : Subgroup (Equiv.Perm X)}
    (hnoalg : Equiv.Perm.HasNoAlgebraicity G) :
    @PreirreducibleSpace G (boundedGroupZariskiTopology G 3) := by
  have hpre : @PreirreducibleSpace G (semigroupZariskiTopology G) :=
    preirreducibleSpace_semigroupZariskiTopology_of_hasNoAlgebraicity hnoalg
  refine @PreirreducibleSpace.mk G (boundedGroupZariskiTopology G 3) fun U V hU hV hUne hVne => ?_
  simpa using hpre.isPreirreducible_univ U V
    (semigroupZariskiTopology_le_boundedGroupZariskiTopology_three U hU)
    (semigroupZariskiTopology_le_boundedGroupZariskiTopology_three V hV)
    (by simpa using hUne) (by simpa using hVne)

/-- Second part of Corollary 1.13: $\mathfrak{Z}_3^{\pm}(G)$ is non-discrete whenever $G \le
\mathrm{Sym}(X)$ has no algebraicity on an infinite set $X$. -/
theorem not_discreteTopology_boundedGroupZariskiTopology_three
    {X : Type*} [Infinite X] {G : Subgroup (Equiv.Perm X)}
    (hnoalg : Equiv.Perm.HasNoAlgebraicity G) :
    ¬ @DiscreteTopology G (boundedGroupZariskiTopology G 3) := by
  intro hdisc
  have hpre := preirreducibleSpace_boundedGroupZariskiTopology_three hnoalg
  have : Infinite G := by
    have hinf : (Equiv.Perm.stabilizerOrbit G ∅ (Classical.arbitrary X)).Infinite :=
      hnoalg ∅ Set.finite_empty (Classical.arbitrary X) (notMem_empty _)
    have : Infinite ↑(Equiv.Perm.stabilizerOrbit G ∅ (Classical.arbitrary X)) := hinf.to_subtype
    refine Infinite.of_injective (fun y : Equiv.Perm.stabilizerOrbit G ∅ (Classical.arbitrary X) =>
      (⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩ : G)) ?_
    intro a b hab
    have h1 : (Classical.choose a.2 : Equiv.Perm X) (Classical.arbitrary X) =
        (Classical.choose b.2 : Equiv.Perm X) (Classical.arbitrary X) :=
      congrArg (fun g : G => (g : Equiv.Perm X) (Classical.arbitrary X)) hab
    rw [(Classical.choose_spec a.2).2.2, (Classical.choose_spec b.2).2.2] at h1
    exact Subtype.ext h1
  let : TopologicalSpace G := boundedGroupZariskiTopology G 3
  have : DiscreteTopology G := hdisc
  have : PreirreducibleSpace G := hpre
  exact not_preirreducible_nontrivial_t2 G

/-- **Theorem 1.8** (`\label{thmain1}`): For every infinite set $X$ and every subgroup $G$ with
$\mathrm{Sym}_\omega(X) \le G \le \mathrm{Sym}(X)$,
$\mathfrak{Z}_4^{\pm}(G) = \mathfrak{Z}^{\pm}(G) \neq \mathfrak{Z}(G)$. -/
theorem boundedGroupZariskiTopology_four_ne_semigroupZariskiTopology
    {X : Type*} [Infinite X] {G : Subgroup (Equiv.Perm X)}
    (hfin : Equiv.Perm.finitary X ≤ G) :
    boundedGroupZariskiTopology G 4 = groupZariskiTopology G ∧
      groupZariskiTopology G ≠ semigroupZariskiTopology G := by
  classical
  obtain ⟨h4, hpw⟩ := boundedGroupZariskiTopology_four_eq_groupZariskiTopology hfin
  refine ⟨h4, fun heq => ?_⟩
  have hnoalg : Equiv.Perm.HasNoAlgebraicity G := Equiv.Perm.hasNoAlgebraicity_of_finitary_le hfin
  have hpre : @PreirreducibleSpace G (semigroupZariskiTopology G) :=
    preirreducibleSpace_semigroupZariskiTopology_of_hasNoAlgebraicity hnoalg
  obtain ⟨_, ht2⟩ := isTopologicalGroup_and_t2Space_pointwiseSubgroupTopology G
  rw [← hpw, heq] at ht2
  have : Infinite G := by
    have hinf : ({w : X | w ≠ Classical.arbitrary X} : Set X).Infinite :=
      (Set.finite_singleton (Classical.arbitrary X)).infinite_compl
    have : Infinite ↑({w : X | w ≠ Classical.arbitrary X} : Set X) := hinf.to_subtype
    refine Infinite.of_injective (fun y : {w : X | w ≠ Classical.arbitrary X} =>
      (⟨Equiv.swap (Classical.arbitrary X) y.1,
        hfin (Equiv.Perm.swap_mem_finitary _ _)⟩ : G)) ?_
    intro a b hab
    have h1 := congrArg (fun g : G => (g : Equiv.Perm X) (Classical.arbitrary X)) hab
    simp only [Equiv.swap_apply_left] at h1
    exact Subtype.ext h1
  let : TopologicalSpace G := semigroupZariskiTopology G
  have : T2Space G := ht2
  exact not_preirreducible_nontrivial_t2 G

/-- **Corollary 1.15**: Dichotomy for $\mathfrak{Z}_n^{\pm}(G)$ when
$\mathrm{Sym}_\omega(X) \le G \le \mathrm{Sym}(X)$ for an infinite set $X$:
for $n \ge 4$, $\mathfrak{Z}_n^{\pm}(G)$ is the topology of pointwise convergence (and totally
disconnected), whereas for $n \le 3$, $\mathfrak{Z}_n^{\pm}(G)$ is hyperconnected. -/
theorem boundedGroupZariskiTopology_dichotomy
    {X : Type*} [Infinite X] {G : Subgroup (Equiv.Perm X)}
    (hfin : Equiv.Perm.finitary X ≤ G) (n : ℕ) :
    (4 ≤ n →
      boundedGroupZariskiTopology G n = pointwiseSubgroupTopology G ∧
      @TotallyDisconnectedSpace G (boundedGroupZariskiTopology G n)) ∧
    (n ≤ 3 → @PreirreducibleSpace G (boundedGroupZariskiTopology G n)) := by
  constructor
  · intro hn4
    obtain ⟨h4, hpw⟩ := boundedGroupZariskiTopology_four_eq_groupZariskiTopology hfin
    have heq : boundedGroupZariskiTopology G n = pointwiseSubgroupTopology G := by
      apply le_antisymm
      · exact (boundedGroupZariskiTopology_antitone hn4).trans (h4.trans hpw).le
      · exact hpw.symm.le.trans (groupZariskiTopology_le_bounded n)
    refine ⟨heq, ?_⟩
    rw [heq]
    exact totallyDisconnectedSpace_pointwiseSubgroupTopology G
  · intro hn3
    have hpre3 := preirreducibleSpace_boundedGroupZariskiTopology_three
      (Equiv.Perm.hasNoAlgebraicity_of_finitary_le hfin)
    refine @PreirreducibleSpace.mk G (boundedGroupZariskiTopology G n) fun U V hU hV hUne hVne => ?_
    simpa using hpre3.isPreirreducible_univ U V
      (boundedGroupZariskiTopology_antitone hn3 _ hU)
      (boundedGroupZariskiTopology_antitone hn3 _ hV)
      (by simpa using hUne) (by simpa using hVne)

/-- **Corollary 3.4 (part 1)**: For every infinite group $G \le \mathrm{Sym}(X)$ with no
algebraicity, $\mathfrak{Z}(G)$ is not Hausdorff. -/
theorem not_t2Space_semigroupZariskiTopology_of_hasNoAlgebraicity
    {X : Type*} [Infinite X] {G : Subgroup (Equiv.Perm X)}
    (hnoalg : Equiv.Perm.HasNoAlgebraicity G) :
    ¬ @T2Space G (semigroupZariskiTopology G) := by
  intro ht2
  have hpre := preirreducibleSpace_semigroupZariskiTopology_of_hasNoAlgebraicity hnoalg
  have : Infinite G := by
    have hinf : (Equiv.Perm.stabilizerOrbit G ∅ (Classical.arbitrary X)).Infinite :=
      hnoalg ∅ Set.finite_empty (Classical.arbitrary X) (notMem_empty _)
    have : Infinite ↑(Equiv.Perm.stabilizerOrbit G ∅ (Classical.arbitrary X)) := hinf.to_subtype
    refine Infinite.of_injective (fun y : Equiv.Perm.stabilizerOrbit G ∅ (Classical.arbitrary X) =>
      (⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩ : G)) ?_
    intro a b hab
    have h1 := congrArg (fun g : G => (g : Equiv.Perm X) (Classical.arbitrary X)) hab
    rw [(Classical.choose_spec a.2).2.2, (Classical.choose_spec b.2).2.2] at h1
    exact Subtype.ext h1
  let : TopologicalSpace G := semigroupZariskiTopology G
  have : T2Space G := ht2
  exact not_preirreducible_nontrivial_t2 G

/-- **Corollary 3.4 (part 2)**: For every infinite group $G \le \mathrm{Sym}(X)$ with no
algebraicity, multiplication is not continuous in $(G, \mathfrak{Z}(G))$. -/
theorem not_continuousMul_semigroupZariskiTopology_of_hasNoAlgebraicity
    {X : Type*} [Infinite X] {G : Subgroup (Equiv.Perm X)}
    (hnoalg : Equiv.Perm.HasNoAlgebraicity G) :
    ¬ @ContinuousMul G (semigroupZariskiTopology G) _ := by
  intro hmul
  let : TopologicalSpace G := semigroupZariskiTopology G
  have : ContinuousMul G := hmul
  have : ContinuousInv G := ⟨continuous_inv_semigroupZariski⟩
  have : IsTopologicalGroup G := {}
  have : T1Space G := t1Space_semigroupZariski
  have : T2Space G := inferInstance
  exact not_t2Space_semigroupZariskiTopology_of_hasNoAlgebraicity hnoalg ‹_›

end HyperconnectedZariski

end Papers.arxiv_2506_11500
