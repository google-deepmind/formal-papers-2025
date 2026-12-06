module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri, Nicanor
   Carrasco-Vargas, Paola Rivera-Burgos, "The automorphism group of a strongly irreducible
   subshift on a group", arXiv:2501.14463, https://arxiv.org/abs/2501.14463. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14463.EggExistence
public import Papers.arxiv_2501_14463.ConveyorBelt
public import Mathlib.GroupTheory.FreeGroup.Reduce

import Mathlib.Algebra.Group.Opposite
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Free-Group Conveyor Belts and Proof of Main Theorem C

This module formalizes Section 6.1 and Main Theorem C (`main.tex:231-236, 1694-1795`) of Barbieri,
Carrasco-Vargas, and Rivera-Burgos (`arXiv:2501.14463v1`) under standard Lean axioms, together with
the reusable `EggConveyorLens` machinery shared with Section 6.2 (`EmbeddingNonamenable.lean`).

## Main declarations

* `freeGroupEmbedFin2`, `freeGroupEmbedFin2_injective`: explicit injective homomorphism
  `FreeGroup (Fin k) →* FreeGroup (Fin 2)` for every `k : ℕ`.
* `lem_fat_free_group`: separated free subgroup inside any group `G`
  admitting an embedding of `FreeGroup (Fin k)`.
* `IsEggMarker.mono_subset`: monotonicity of `(Y, W)`-egg markers under subset restriction.
* `EggConveyorLens`, `eggConveyorHom`, `eggConveyorHom_injective_of_witness`: general multi-track
  `FreeGroup (Fin k)` conveyor-belt homomorphism `Aut(A^{F_k}) →* EggAut X E` and its geometric
  injectivity criterion.
* `thm_embedding_Z_countable`: embedding `Aut(A^{F_k})` into
  `Aut(X)` for any non-trivial strongly irreducible `G`-subshift `X` whenever `F_k` embeds into `G`.
* `thm_embedding_Z`, `thm_embedding_Z_part_one`,
  `thm_embedding_Z_part_two`: Main Theorem C (both additive-`ℤ` `FullShiftAut A ℤ` and
  multiplicative `AutSubshift` formulations).

## Formalization Notes

None in Section 6.1 (`main.tex:1694-1795`).
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Free-group embeddings and separated free subgroups -/

section FreeGroupCombinatorics

private theorem toWord_mk_pow_mul_of_head_ne {α : Type*} [DecidableEq α] (a : α) (b : Bool) :
    ∀ (m : ℕ) {x : FreeGroup α}, x.toWord.head? ≠ some (a, !b) →
      (FreeGroup.mk [(a, b)] ^ m * x).toWord = List.replicate m (a, b) ++ x.toWord := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    rw [pow_succ', mul_assoc, FreeGroup.toWord_mk_mul_eq]
    have hrec := ih hx
    have hhead : (FreeGroup.mk [(a, b)] ^ m * x).toWord.head? ≠ some (a, !b) := by
      rw [hrec]
      cases m with
      | zero => simpa using hx
      | succ m' => simp [List.replicate_succ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hhead, hrec, List.replicate_succ, List.cons_append]

private theorem head_ne_zero_of_mul_b_pow {x : FreeGroup (Fin 2)} {i j : ℕ} {sgn sgn₂ : Bool}
    {rest : List (Fin 2 × Bool)} (hdiff : (i, sgn) ≠ (j, !sgn₂))
    (hx : x.toWord = List.replicate (j + 1) (1, sgn₂) ++ (0, sgn₂) :: rest) :
    (FreeGroup.mk [(1, sgn)] ^ (i + 1) * x).toWord.head? ≠ some (0, !sgn) := by
  by_cases hsgn : sgn₂ = sgn
  · subst hsgn
    have hhead_x : x.toWord.head? ≠ some (1, !sgn₂) := by
      rw [hx, List.replicate_succ]; simp
    rw [toWord_mk_pow_mul_of_head_ne 1 sgn₂ (i + 1) hhead_x, List.replicate_succ]
    simp
  · have hsgn₂ : sgn₂ = !sgn := by cases sgn <;> cases sgn₂ <;> simp_all
    subst hsgn₂
    have hij_ne : i ≠ j := fun heq ↦ hdiff (by simp [heq])
    have hpop : ∀ (p q : ℕ) {y : FreeGroup (Fin 2)} {tail : List (Fin 2 × Bool)},
        y.toWord = List.replicate (p + q) (1, !sgn) ++ tail →
        (FreeGroup.mk [(1, sgn)] ^ p * y).toWord = List.replicate q (1, !sgn) ++ tail := by
      intro p
      induction p with
      | zero => intro q y tail hy; simpa using hy
      | succ p ih =>
        intro q y tail hy
        have hy' : y.toWord = List.replicate (p + (q + 1)) (1, !sgn) ++ tail := by
          rwa [show p + (q + 1) = p + 1 + q by omega]
        rw [pow_succ', mul_assoc, FreeGroup.toWord_mk_mul_eq, ih (q + 1) hy',
          List.replicate_succ]
        simp
    rcases Nat.lt_or_gt_of_ne hij_ne with hlt | hgt
    · obtain ⟨d, hd⟩ : ∃ d, j + 1 = (i + 1) + (d + 1) := ⟨j - i - 1, by omega⟩
      have hx' : x.toWord = List.replicate ((i + 1) + (d + 1)) (1, !sgn) ++ (0, !sgn) :: rest := by
        rwa [← hd]
      rw [hpop (i + 1) (d + 1) hx', List.replicate_succ]
      simp
    · obtain ⟨d, hd⟩ : ∃ d, i + 1 = (d + 1) + (j + 1) := ⟨i - j - 1, by omega⟩
      rw [hd, pow_add, mul_assoc]
      have hx' : x.toWord = List.replicate ((j + 1) + 0) (1, !sgn) ++ (0, !sgn) :: rest := by
        simpa using hx
      let y₁ := FreeGroup.mk [(1, sgn)] ^ (j + 1) * x
      have hy₁ : y₁.toWord = (0, !sgn) :: rest := by
        simpa [y₁] using hpop (j + 1) 0 hx'
      have hy₁_head : y₁.toWord.head? ≠ some (1, !sgn) := by rw [hy₁]; simp
      change (FreeGroup.mk [(1, sgn)] ^ (d + 1) * y₁).toWord.head? ≠ some (0, !sgn)
      rw [toWord_mk_pow_mul_of_head_ne 1 sgn (d + 1) hy₁_head, List.replicate_succ]
      simp

/-- Explicit group homomorphism `FreeGroup (Fin k) →* FreeGroup (Fin 2)` sending generator `i` to
`b^(i + 1) * a * b^(i + 1)`, where `a = of 0` and `b = of 1`. -/
@[nolint defsWithUnderscore]
def freeGroupEmbedFin2 {k : ℕ} : FreeGroup (Fin k) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun i : Fin k ↦
    FreeGroup.of 1 ^ (i.1 + 1) * FreeGroup.of 0 * FreeGroup.of 1 ^ (i.1 + 1)

private theorem freeGroupEmbedFin2_letter {k : ℕ} (i : Fin k) (sgn : Bool) :
    freeGroupEmbedFin2 (FreeGroup.mk [(i, sgn)]) =
      FreeGroup.mk [(1, sgn)] ^ (i.1 + 1) * FreeGroup.mk [(0, sgn)] *
        FreeGroup.mk [(1, sgn)] ^ (i.1 + 1) := by
  cases sgn with
  | true =>
    change freeGroupEmbedFin2 (FreeGroup.of i) =
      FreeGroup.of 1 ^ (i.1 + 1) * FreeGroup.of 0 * FreeGroup.of 1 ^ (i.1 + 1)
    rw [freeGroupEmbedFin2, FreeGroup.lift_apply_of]
  | false =>
    have hinv : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
    have h0 : (FreeGroup.of (0 : Fin 2))⁻¹ = FreeGroup.mk [(0, false)] := rfl
    have h1 : (FreeGroup.of (1 : Fin 2))⁻¹ = FreeGroup.mk [(1, false)] := rfl
    rw [hinv, map_inv, freeGroupEmbedFin2, FreeGroup.lift_apply_of]
    simp only [mul_inv_rev, ← inv_pow, h0, h1, mul_assoc]

/-- For every `k : ℕ`, `freeGroupEmbedFin2 : FreeGroup (Fin k) →* FreeGroup (Fin 2)` is injective.
-/
theorem freeGroupEmbedFin2_injective {k : ℕ} :
    Function.Injective (freeGroupEmbedFin2 (k := k)) := by
  have hind : ∀ L : List (Fin k × Bool), FreeGroup.IsReduced L →
      ∀ p ∈ L.head?, ∃ rest : List (Fin 2 × Bool),
        (freeGroupEmbedFin2 (FreeGroup.mk L)).toWord =
          List.replicate (p.1.1 + 1) (1, p.2) ++ (0, p.2) :: rest := by
    intro L
    induction L with
    | nil => intro _ p hp; simp at hp
    | cons hd tl ih =>
      intro hred p hp
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      subst hp
      rcases hd with ⟨i, sgn⟩
      have hmk_cons : FreeGroup.mk ((i, sgn) :: tl) =
          FreeGroup.mk [(i, sgn)] * FreeGroup.mk tl := by
        rw [FreeGroup.mul_mk, List.singleton_append]
      rw [hmk_cons, map_mul, freeGroupEmbedFin2_letter]
      let x := freeGroupEmbedFin2 (FreeGroup.mk tl)
      let y₁ := FreeGroup.mk [(1, sgn)] ^ (i.1 + 1) * x
      have hy₁_head : y₁.toWord.head? ≠ some (0, !sgn) := by
        cases tl with
        | nil =>
          have hx1 : x = 1 := by simp [x, ← FreeGroup.one_eq_mk]
          have hnil : x.toWord.head? ≠ some (1, !sgn) := by simp [hx1]
          dsimp [y₁]
          rw [toWord_mk_pow_mul_of_head_ne 1 sgn (i.1 + 1) hnil, List.replicate_succ]
          simp
        | cons hd2 tl' =>
          rcases hd2 with ⟨j, sgn₂⟩
          have hchain := List.isChain_cons_cons.mp hred
          have hdiff : (i.1, sgn) ≠ (j.1, !sgn₂) := by
            intro heq
            have hij : i = j := Fin.ext (congrArg Prod.fst heq)
            have hs : sgn = !sgn₂ := congrArg Prod.snd heq
            have hs_eq : sgn = sgn₂ := hchain.1 hij
            rw [hs_eq] at hs
            cases sgn₂ <;> cases hs
          obtain ⟨rest₀, hrest₀⟩ := ih hchain.2 (j, sgn₂) rfl
          exact head_ne_zero_of_mul_b_pow hdiff hrest₀
      let y₂ := FreeGroup.mk [(0, sgn)] * y₁
      have hy₂_word : y₂.toWord = (0, sgn) :: y₁.toWord := by
        dsimp [y₂]
        rw [FreeGroup.toWord_mk_mul_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hy₁_head]
      have hy₂_head : y₂.toWord.head? ≠ some (1, !sgn) := by rw [hy₂_word]; simp
      have htot : FreeGroup.mk [(1, sgn)] ^ (i.1 + 1) * FreeGroup.mk [(0, sgn)] *
          FreeGroup.mk [(1, sgn)] ^ (i.1 + 1) * x =
          FreeGroup.mk [(1, sgn)] ^ (i.1 + 1) * y₂ := by
        dsimp [y₂, y₁]; group
      rw [htot, toWord_mk_pow_mul_of_head_ne 1 sgn (i.1 + 1) hy₂_head, hy₂_word]
      exact ⟨y₁.toWord, rfl⟩
  refine (injective_iff_map_eq_one freeGroupEmbedFin2).mpr fun u hu ↦ ?_
  by_contra hu1
  have hne_nil : u.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hu1
  cases hword : u.toWord with
  | nil => exact hne_nil hword
  | cons p tl =>
    have hred : FreeGroup.IsReduced (p :: tl) := hword ▸ FreeGroup.isReduced_toWord
    obtain ⟨rest, hrest⟩ := hind (p :: tl) hred p rfl
    have hmk_u : FreeGroup.mk (p :: tl) = u := by rw [← hword, FreeGroup.mk_toWord]
    rw [hmk_u, hu, FreeGroup.toWord_one] at hrest
    simp [List.replicate_succ] at hrest

private def powFreeHom {k : ℕ} (n₀ : ℕ) : FreeGroup (Fin k) →* FreeGroup (Fin k) :=
  FreeGroup.lift fun i : Fin k ↦ FreeGroup.of i ^ n₀

private theorem norm_powFreeHom {k : ℕ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (u : FreeGroup (Fin k)) :
    (powFreeHom n₀ u).norm = n₀ * u.norm := by
  have hletter : ∀ (i : Fin k) (sgn : Bool),
      powFreeHom n₀ (FreeGroup.mk [(i, sgn)]) = FreeGroup.mk [(i, sgn)] ^ n₀ := by
    intro i sgn
    cases sgn with
    | true =>
      change powFreeHom n₀ (FreeGroup.of i) = FreeGroup.of i ^ n₀
      rw [powFreeHom, FreeGroup.lift_apply_of]
    | false =>
      have hinv : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [hinv, map_inv, powFreeHom, FreeGroup.lift_apply_of, ← inv_pow]
  have hind : ∀ L : List (Fin k × Bool), FreeGroup.IsReduced L →
      ((powFreeHom n₀ (FreeGroup.mk L)).toWord.length = n₀ * L.length ∧
        ∀ p ∈ L.head?, (powFreeHom n₀ (FreeGroup.mk L)).toWord.head? = some p) := by
    intro L
    induction L with
    | nil =>
      intro _
      have h1 : FreeGroup.mk ([] : List (Fin k × Bool)) = 1 := rfl
      simp [h1]
    | cons hd tl ih =>
      intro hred
      rcases hd with ⟨i, sgn⟩
      have hmk_cons : FreeGroup.mk ((i, sgn) :: tl) =
          FreeGroup.mk [(i, sgn)] * FreeGroup.mk tl := by
        rw [FreeGroup.mul_mk, List.singleton_append]
      rw [hmk_cons, map_mul, hletter]
      let x := powFreeHom n₀ (FreeGroup.mk tl)
      have hx_ih : x.toWord.length = n₀ * tl.length ∧
          ∀ p ∈ tl.head?, x.toWord.head? = some p := by
        cases tl with
        | nil =>
          have h1 : FreeGroup.mk ([] : List (Fin k × Bool)) = 1 := rfl
          simp [x, h1]
        | cons hd2 tl' => exact ih (List.isChain_cons_cons.mp hred).2
      have hx_head : x.toWord.head? ≠ some (i, !sgn) := by
        cases tl with
        | nil =>
          have h1 : FreeGroup.mk ([] : List (Fin k × Bool)) = 1 := rfl
          simp [x, h1]
        | cons hd2 tl' =>
          rcases hd2 with ⟨j, sgn₂⟩
          have hchain := List.isChain_cons_cons.mp hred
          rw [hx_ih.2 (j, sgn₂) rfl, ne_eq, Option.some.injEq]
          intro heq
          have hi_eq : i = j := (congrArg Prod.fst heq).symm
          have hs_eq : sgn = sgn₂ := hchain.1 hi_eq
          have hs_not : sgn₂ = !sgn := congrArg Prod.snd heq
          rw [hs_eq] at hs_not
          cases sgn₂ <;> cases hs_not
      rw [toWord_mk_pow_mul_of_head_ne i sgn n₀ hx_head]
      obtain ⟨m', rfl⟩ : ∃ m', n₀ = m' + 1 := ⟨n₀ - 1, by omega⟩
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, List.length_replicate, hx_ih.1, List.length_cons]
        ring
      · intro p hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp
        simp [List.replicate_succ]
  have hmain := (hind u.toWord FreeGroup.isReduced_toWord).1
  rw [FreeGroup.mk_toWord] at hmain
  exact hmain

/-- **Lemma 6.3**: if `FreeGroup (Fin k)` embeds into `G` (`k ≥ 1`),
then for every finite subset `T : Finset G` there exists an injective homomorphism
`ι : FreeGroup (Fin k) →* G` (with generators `γ i = ι (FreeGroup.of i)` generating a subgroup
isomorphic to `FreeGroup (Fin k)`) such that `{ι w • T}_{w ∈ FreeGroup (Fin k)}` is pairwise
disjoint. -/
theorem lem_fat_free_group {G : Type*} [Group G] [DecidableEq G] {k : ℕ}
    (hFk : ∃ ψ : FreeGroup (Fin k) →* G, Function.Injective ψ) (T : Finset G) :
    ∃ ι : FreeGroup (Fin k) →* G, Function.Injective ι ∧
      Pairwise (fun u v : FreeGroup (Fin k) ↦ Disjoint (ι u • T) (ι v • T)) := by
  classical
  obtain ⟨ψ, hψ_inj⟩ := hFk
  let TTinv : Finset G := T * T⁻¹
  let Bad : Finset (FreeGroup (Fin k)) := TTinv.preimage ψ hψ_inj.injOn
  let n₀ : ℕ := 1 + Bad.sup FreeGroup.norm
  have hn₀ : 1 ≤ n₀ := by omega
  let ι : FreeGroup (Fin k) →* G := ψ.comp (powFreeHom n₀)
  have hpow_inj : Function.Injective (powFreeHom (k := k) n₀) :=
    (injective_iff_map_eq_one _).mpr fun u hu ↦ by
      have h0 : (powFreeHom n₀ u).norm = 0 := by rw [hu, FreeGroup.norm_one]
      rw [norm_powFreeHom hn₀ u] at h0
      have hun : u.norm = 0 := by
        rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
      exact FreeGroup.norm_eq_zero.mp hun
  refine ⟨ι, hψ_inj.comp hpow_inj, fun u v huv ↦ Finset.disjoint_left.mpr fun g hgu hgv ↦ ?_⟩
  rcases Finset.mem_smul_finset.mp hgu with ⟨t₁, ht₁, hgt₁⟩
  rcases Finset.mem_smul_finset.mp hgv with ⟨t₂, ht₂, hgt₂⟩
  rw [smul_eq_mul] at hgt₁ hgt₂
  let w : FreeGroup (Fin k) := powFreeHom n₀ (u⁻¹ * v)
  have hψw : ψ w = t₁ * t₂⁻¹ := by
    have heq : ι u * t₁ = ι v * t₂ := hgt₁.trans hgt₂.symm
    have hmul : ψ w = (ι u)⁻¹ * ι v := by
      change ι (u⁻¹ * v) = (ι u)⁻¹ * ι v
      rw [map_mul, map_inv]
    rw [hmul]
    calc (ι u)⁻¹ * ι v = (ι u)⁻¹ * (ι u * t₁ * t₂⁻¹) := by
          have : ι v = ι u * t₁ * t₂⁻¹ := eq_mul_inv_of_mul_eq heq.symm
          rw [this]
      _ = t₁ * t₂⁻¹ := by group
  have hw_bad : w ∈ Bad := Finset.mem_preimage.mpr (by
    rw [hψw]
    exact Finset.mul_mem_mul ht₁ (Finset.mem_inv.mpr (by simpa using ht₂)))
  have hw_le : w.norm ≤ Bad.sup FreeGroup.norm := Finset.le_sup (f := FreeGroup.norm) hw_bad
  have hw_eq : w.norm = n₀ * (u⁻¹ * v).norm := norm_powFreeHom hn₀ (u⁻¹ * v)
  have hlt1 : (u⁻¹ * v).norm = 0 := by
    have : n₀ * (u⁻¹ * v).norm < n₀ * 1 := by dsimp [n₀] at hw_eq ⊢; omega
    have hlt := (Nat.mul_lt_mul_left (by omega : 0 < n₀)).mp this
    omega
  exact huv (inv_mul_eq_one.mp (FreeGroup.norm_eq_zero.mp hlt1))

end FreeGroupCombinatorics

/-! ### 2. Multi-track `FreeGroup (Fin k)` conveyor-belt lens into `EggAut X E` -/

section EggConveyorLens

/-- Restricting a `(Y, W)`-egg marker `E'` to any subset `E ⊆ E'` preserves `IsEggMarker`. -/
theorem IsEggMarker.mono_subset {A G : Type*} [TopologicalSpace A] [Group G]
    {X : MulSubshift A G} {Y W : Finset G} {E E' : Set (W → A)}
    (hE' : IsEggMarker X Y W E') (hsub : E ⊆ E') : IsEggMarker X Y W E := by
  obtain ⟨hYW, hlang, ⟨d, hdM, hdq⟩, hexch⟩ := isEggMarker_iff.mp hE'
  exact isEggMarker_iff.mpr ⟨hYW, hsub.trans hlang, ⟨d, hdM, fun q hq ↦ hdq q (hsub hq)⟩,
    fun x hx q hq q' hq' ↦ hexch x hx q (hsub hq) q' (hsub hq')⟩

/-- Flipping coordinate `i : Fin k` of a track vector `t : Fin k → Bool`. -/
@[nolint defsWithUnderscore]
def flipTrack {k : ℕ} (i : Fin k) (t : Fin k → Bool) : Fin k → Bool :=
  fun j ↦ if j = i then !t j else t j

@[simp]
theorem flipTrack_self {k : ℕ} (i : Fin k) (t : Fin k → Bool) :
    flipTrack i (flipTrack i t) = t := by
  funext j
  dsimp [flipTrack]
  by_cases hji : j = i <;> simp [hji]

@[simp]
theorem flipTrack_apply_self {k : ℕ} (i : Fin k) (t : Fin k → Bool) :
    flipTrack i t i = !t i := by
  simp [flipTrack]

theorem flipTrack_apply_ne {k : ℕ} {i j : Fin k} (t : Fin k → Bool) (hne : j ≠ i) :
    flipTrack i t j = t j := by
  simp [flipTrack, hne]

/-- Abstract lens packaging `k` backward/forward direction pointers and `2^k` alphabet tracks on an
egg-marker alphabet `E`. -/
structure EggConveyorLens (G E A : Type*) (k : ℕ) where
  /-- Backward step direction `b_i(q) ∈ G` along generator `i : Fin k`. -/
  bwdDir : E → Fin k → G
  /-- Forward step direction `f_i(q) ∈ G` along generator `i : Fin k`. -/
  fwdDir : E → Fin k → G
  /-- Track-reading projection `E → ((Fin k → Bool) → A)`. -/
  readTrack : E → (Fin k → Bool) → A
  /-- Track-updating map overwriting the `2^k` track symbols of an egg marker `q ∈ E`. -/
  writeTrack : E → ((Fin k → Bool) → A) → E
  /-- Updating track symbols preserves backward step directions. -/
  bwdDir_writeTrack : ∀ (q : E) (w : (Fin k → Bool) → A), bwdDir (writeTrack q w) = bwdDir q
  /-- Updating track symbols preserves forward step directions. -/
  fwdDir_writeTrack : ∀ (q : E) (w : (Fin k → Bool) → A), fwdDir (writeTrack q w) = fwdDir q
  /-- Reading tracks immediately after `writeTrack q w` returns `w`. -/
  readTrack_writeTrack : ∀ (q : E) (w : (Fin k → Bool) → A), readTrack (writeTrack q w) = w
  /-- Writing back `readTrack q` leaves `q` unchanged. -/
  writeTrack_readTrack : ∀ q : E, writeTrack q (readTrack q) = q
  /-- Consecutive track updates overwrite the earlier track assignment. -/
  writeTrack_writeTrack : ∀ (q : E) (w₁ w₂ : (Fin k → Bool) → A),
    writeTrack (writeTrack q w₁) w₂ = writeTrack q w₂

attribute [nolint defsWithUnderscore] EggConveyorLens.bwdDir EggConveyorLens.fwdDir
  EggConveyorLens.readTrack EggConveyorLens.writeTrack

section LensDynamics

private def dirOfBool {G E A : Type*} {k : ℕ} (L : EggConveyorLens G E A k)
    (q : E) (i : Fin k) (b : Bool) : G :=
  match b with | true => L.fwdDir q i | false => L.bwdDir q i

private theorem dirOfBool_writeTrack {G E A : Type*} {k : ℕ} (L : EggConveyorLens G E A k)
    (q : E) (w : (Fin k → Bool) → A) (i : Fin k) (b : Bool) :
    dirOfBool L (L.writeTrack q w) i b = dirOfBool L q i b := by
  cases b
  · exact congrFun (L.bwdDir_writeTrack q w) i
  · exact congrFun (L.fwdDir_writeTrack q w) i

private def flipPair {G : Type*} {k : ℕ} (i : Fin k) (p : G × (Fin k → Bool)) :
    G × (Fin k → Bool) :=
  (p.1, flipTrack i p.2)

private theorem flipPair_invol {G : Type*} {k : ℕ} (i : Fin k) (p : G × (Fin k → Bool)) :
    flipPair i (flipPair i p) = p :=
  Prod.ext rfl (flipTrack_self i p.2)

private noncomputable def getEgg {G A₀ : Type*} {W : Finset G} {E : Set (W → A₀)}
    {y : G → EggSymbol E} {g : G} (hg : y g ≠ .star) : E :=
  match hm : y g with
  | .egg q => q
  | .star => False.elim (hg hm)

private theorem egg_getEgg {G A₀ : Type*} {W : Finset G} {E : Set (W → A₀)}
    {y : G → EggSymbol E} {g : G} (hg : y g ≠ .star) :
    EggSymbol.egg (getEgg hg) = y g := by
  dsimp [getEgg]
  split
  · next q hm => exact hm.symm
  · next hm => exact False.elim (hg hm)

private theorem getEgg_congr {G A₀ : Type*} {W : Finset G} {E : Set (W → A₀)}
    {y₁ y₂ : G → EggSymbol E} {g₁ g₂ : G}
    (heq : y₁ g₁ = y₂ g₂) {h₁ : y₁ g₁ ≠ .star} {h₂ : y₂ g₂ ≠ .star} :
    getEgg h₁ = getEgg h₂ :=
  EggSymbol.egg.inj ((egg_getEgg h₁).trans (heq.trans (egg_getEgg h₂).symm))

variable {G A₀ A : Type*} [Group G] {W : Finset G} {E : Set (W → A₀)} {k : ℕ}

private def IsDirConsistent (L : EggConveyorLens G E A k)
    (i : Fin k) (b : Bool) (y : G → EggSymbol E) (g : G) : Prop :=
  ∃ q q' : E, y g = .egg q ∧ y (g * dirOfBool L q i b) = .egg q' ∧
    (dirOfBool L q i b)⁻¹ = dirOfBool L q' i (!b)

private noncomputable def lensStepFun (L : EggConveyorLens G E A k)
    (i : Fin k) (y : G → EggSymbol E)
    (p : G × (Fin k → Bool)) : G × (Fin k → Bool) :=
  @dite _ (IsDirConsistent L i (p.2 i) y p.1) (Classical.propDecidable _)
    (fun hc ↦ (p.1 * dirOfBool L hc.choose i (p.2 i), p.2))
    (fun _ ↦ (p.1, flipTrack i p.2))

private theorem lensStepFun_of_consistent (L : EggConveyorLens G E A k)
    {i : Fin k} {y : G → EggSymbol E}
    {g : G} {t : Fin k → Bool} {q q' : E}
    (hq : y g = .egg q) (hq' : y (g * dirOfBool L q i (t i)) = .egg q')
    (hinv : (dirOfBool L q i (t i))⁻¹ = dirOfBool L q' i (!t i)) :
    lensStepFun L i y (g, t) = (g * dirOfBool L q i (t i), t) := by
  have hc : IsDirConsistent L i (t i) y g := ⟨q, q', hq, hq', hinv⟩
  dsimp only [lensStepFun]
  rw [dite_eq_left hc]
  have hq_eq : hc.choose = q := EggSymbol.egg.inj (hc.choose_spec.choose_spec.1.symm.trans hq)
  rw [hq_eq]

private theorem lensStepFun_of_not_consistent (L : EggConveyorLens G E A k)
    {i : Fin k} {y : G → EggSymbol E}
    {g : G} {t : Fin k → Bool} (hnc : ¬ IsDirConsistent L i (t i) y g) :
    lensStepFun L i y (g, t) = (g, flipTrack i t) := by
  dsimp only [lensStepFun]
  exact dite_eq_right hnc

private theorem lensStepFun_inv_cancel (L : EggConveyorLens G E A k)
    (i : Fin k) (y : G → EggSymbol E)
    (p : G × (Fin k → Bool)) :
    flipPair i (lensStepFun L i y (flipPair i (lensStepFun L i y p))) = p := by
  rcases p with ⟨g, t⟩
  by_cases hc : IsDirConsistent L i (t i) y g
  · rcases hc with ⟨q, q', hq, hq', hinv⟩
    rw [lensStepFun_of_consistent L hq hq' hinv]
    dsimp [flipPair]
    have hti' : flipTrack i t i = !t i := flipTrack_apply_self i t
    have hq'_step : y ((g * dirOfBool L q i (t i)) *
        dirOfBool L q' i (flipTrack i t i)) = .egg q := by
      rw [hti', ← hinv, mul_inv_cancel_right]; exact hq
    have hinv' : (dirOfBool L q' i (flipTrack i t i))⁻¹ =
        dirOfBool L q i (!flipTrack i t i) := by
      rw [hti', Bool.not_not, ← hinv, inv_inv]
    rw [lensStepFun_of_consistent L hq' hq'_step hinv']
    dsimp [flipPair]
    refine Prod.ext ?_ (flipTrack_self i t)
    rw [hti', ← hinv, mul_inv_cancel_right]
  · rw [lensStepFun_of_not_consistent L hc]
    dsimp [flipPair]
    have hnc' : ¬ IsDirConsistent L i (flipTrack i (flipTrack i t) i) y g := by
      rwa [flipTrack_self]
    rw [lensStepFun_of_not_consistent L hnc']
    simp [flipTrack_self]

/-- The `i`-th conveyor-belt permutation `f_{i, y} ∈ Equiv.Perm (G × (Fin k → Bool))`. -/
@[nolint defsWithUnderscore]
noncomputable def lensStepEquiv (L : EggConveyorLens G E A k)
    (i : Fin k) (y : G → EggSymbol E) :
    Equiv.Perm (G × (Fin k → Bool)) where
  toFun := lensStepFun L i y
  invFun p := flipPair i (lensStepFun L i y (flipPair i p))
  left_inv := lensStepFun_inv_cancel L i y
  right_inv p := by
    have h := congrArg (flipPair i) (lensStepFun_inv_cancel L i y (flipPair i p))
    simpa only [flipPair_invol] using h

private theorem lensStepEquiv_symm_apply (L : EggConveyorLens G E A k)
    (i : Fin k) (y : G → EggSymbol E)
    (p : G × (Fin k → Bool)) :
    (lensStepEquiv L i y).symm p = flipPair i (lensStepEquiv L i y (flipPair i p)) := rfl

private noncomputable def lensActionHom (L : EggConveyorLens G E A k) (y : G → EggSymbol E) :
    FreeGroup (Fin k) →* (Equiv.Perm (G × (Fin k → Bool)))ᵐᵒᵖ :=
  FreeGroup.lift fun i : Fin k ↦ MulOpposite.op (lensStepEquiv L i y)

/-- Right action `ξ_y(p, u)` of `FreeGroup (Fin k)` on `G × (Fin k → Bool)`. -/
@[nolint defsWithUnderscore]
noncomputable def lensXi (L : EggConveyorLens G E A k) (y : G → EggSymbol E)
    (p : G × (Fin k → Bool)) (u : FreeGroup (Fin k)) : G × (Fin k → Bool) :=
  (MulOpposite.unop (lensActionHom L y u)) p

@[simp]
theorem lensXi_one (L : EggConveyorLens G E A k) (y : G → EggSymbol E)
    (p : G × (Fin k → Bool)) :
    lensXi L y p 1 = p := by
  dsimp [lensXi]; rw [(lensActionHom L y).map_one]; rfl

@[simp]
theorem lensXi_mul (L : EggConveyorLens G E A k) (y : G → EggSymbol E)
    (p : G × (Fin k → Bool)) (u₁ u₂ : FreeGroup (Fin k)) :
    lensXi L y p (u₁ * u₂) = lensXi L y (lensXi L y p u₁) u₂ := by
  dsimp [lensXi]
  rw [(lensActionHom L y).map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]

@[simp]
theorem lensXi_of (L : EggConveyorLens G E A k) (y : G → EggSymbol E)
    (p : G × (Fin k → Bool)) (i : Fin k) :
    lensXi L y p (FreeGroup.of i) = lensStepEquiv L i y p := by
  dsimp [lensXi, lensActionHom]
  rw [FreeGroup.lift_apply_of (f := fun j : Fin k ↦ MulOpposite.op (lensStepEquiv L j y)),
    MulOpposite.unop_op]

@[simp]
theorem lensXi_of_inv (L : EggConveyorLens G E A k) (y : G → EggSymbol E)
    (p : G × (Fin k → Bool)) (i : Fin k) :
    lensXi L y p (FreeGroup.of i)⁻¹ = (lensStepEquiv L i y).symm p := by
  dsimp [lensXi]
  rw [(lensActionHom L y).map_inv, MulOpposite.unop_inv, lensActionHom, FreeGroup.lift_apply_of,
    MulOpposite.unop_op, Equiv.Perm.inv_def]

private theorem ne_star_of_lensStepEquiv (L : EggConveyorLens G E A k)
    {i : Fin k} {y : G → EggSymbol E}
    {p : G × (Fin k → Bool)} (hp : y p.1 ≠ .star) :
    y (lensStepEquiv L i y p).1 ≠ .star := by
  rcases p with ⟨g, t⟩
  by_cases hc : IsDirConsistent L i (t i) y g
  · rcases hc with ⟨q, q', hq, hq', hinv⟩
    change y (lensStepFun L i y (g, t)).1 ≠ .star
    rw [lensStepFun_of_consistent L hq hq' hinv, hq']
    simp
  · change y (lensStepFun L i y (g, t)).1 ≠ .star
    rw [lensStepFun_of_not_consistent L hc]
    exact hp

private theorem ne_star_of_lensXi (L : EggConveyorLens G E A k)
    {y : G → EggSymbol E} {p : G × (Fin k → Bool)}
    (hp : y p.1 ≠ .star) (u : FreeGroup (Fin k)) :
    y (lensXi L y p u).1 ≠ .star := by
  induction u using FreeGroup.induction_on generalizing p with
  | one => simpa using hp
  | of i => rw [lensXi_of]; exact ne_star_of_lensStepEquiv L hp
  | inv_of i _ =>
    rw [lensXi_of_inv, lensStepEquiv_symm_apply]
    exact ne_star_of_lensStepEquiv L hp
  | mul u₁ u₂ ih₁ ih₂ =>
    rw [lensXi_mul]
    exact ih₂ (ih₁ hp)

/-- Induced `FreeGroup (Fin k)` tape configuration `c[y, g, t] : FreeGroup (Fin k) → A`. -/
@[nolint defsWithUnderscore]
noncomputable def lensTape (L : EggConveyorLens G E A k)
    (y : G → EggSymbol E) (g : G) (t : Fin k → Bool)
    (hg : y g ≠ .star) : FreeGroup (Fin k) → A :=
  fun u ↦
    let p := lensXi L y (g, t) u
    L.readTrack (getEgg (ne_star_of_lensXi L (p := (g, t)) hg u)) p.2

private theorem lensStepEquiv_leftShift (L : EggConveyorLens G E A k)
    (i : Fin k) (y : G → EggSymbol E) (h : G)
    (p : G × (Fin k → Bool)) :
    lensStepEquiv L i (leftShift h y) (h * p.1, p.2) =
      (h * (lensStepEquiv L i y p).1, (lensStepEquiv L i y p).2) := by
  rcases p with ⟨g, t⟩
  have hcons_iff :
      IsDirConsistent L i (t i) (leftShift h y) (h * g) ↔ IsDirConsistent L i (t i) y g := by
    simp only [IsDirConsistent, leftShift_apply, mul_assoc, inv_mul_cancel_left]
  by_cases hc : IsDirConsistent L i (t i) y g
  · rcases hc with ⟨q, q', hq, hq', hinv⟩
    have hq_sh : leftShift h y (h * g) = .egg q := by
      rw [leftShift_apply, inv_mul_cancel_left]; exact hq
    have hq'_sh : leftShift h y ((h * g) * dirOfBool L q i (t i)) = .egg q' := by
      rw [leftShift_apply, mul_assoc, inv_mul_cancel_left]; exact hq'
    change lensStepFun L i (leftShift h y) (h * g, t) =
      (h * (lensStepFun L i y (g, t)).1, (lensStepFun L i y (g, t)).2)
    rw [lensStepFun_of_consistent L hq_sh hq'_sh hinv,
      lensStepFun_of_consistent L hq hq' hinv, mul_assoc]
  · have hnc_sh := mt hcons_iff.mp hc
    change lensStepFun L i (leftShift h y) (h * g, t) =
      (h * (lensStepFun L i y (g, t)).1, (lensStepFun L i y (g, t)).2)
    rw [lensStepFun_of_not_consistent L hnc_sh, lensStepFun_of_not_consistent L hc]

private theorem lensXi_leftShift (L : EggConveyorLens G E A k)
    (y : G → EggSymbol E) (h : G) (p : G × (Fin k → Bool))
    (u : FreeGroup (Fin k)) :
    lensXi L (leftShift h y) (h * p.1, p.2) u =
      (h * (lensXi L y p u).1, (lensXi L y p u).2) := by
  induction u using FreeGroup.induction_on generalizing p with
  | one => rfl
  | of i => rw [lensXi_of, lensXi_of, lensStepEquiv_leftShift]
  | inv_of i _ =>
    rw [lensXi_of_inv, lensXi_of_inv, lensStepEquiv_symm_apply, lensStepEquiv_symm_apply]
    dsimp [flipPair]
    rw [lensStepEquiv_leftShift L i y h (p.1, flipTrack i p.2)]
  | mul u₁ u₂ ih₁ ih₂ =>
    rw [lensXi_mul, lensXi_mul, ih₁]
    exact ih₂ (lensXi L y p u₁)

private theorem lensTape_leftShift (L : EggConveyorLens G E A k)
    (y : G → EggSymbol E) (h g : G) (t : Fin k → Bool)
    (hg : y (h⁻¹ * g) ≠ .star) :
    lensTape L (leftShift h y) g t (by rwa [leftShift_apply]) =
      lensTape L y (h⁻¹ * g) t hg := by
  funext u
  dsimp [lensTape]
  have hxi := lensXi_leftShift L y h (h⁻¹ * g, t) u
  rw [mul_inv_cancel_left] at hxi
  have hget : getEgg (ne_star_of_lensXi L (p := (g, t))
        (by rwa [leftShift_apply] : leftShift h y g ≠ .star) u) =
      getEgg (ne_star_of_lensXi L (p := (h⁻¹ * g, t)) hg u) :=
    getEgg_congr (by
      rw [congrArg Prod.fst hxi, leftShift_apply, inv_mul_cancel_left])
  rw [hget, congrArg Prod.snd hxi]

private theorem lensTape_xi (L : EggConveyorLens G E A k)
    (y : G → EggSymbol E) (g : G) (t : Fin k → Bool)
    (hg : y g ≠ .star) (m : FreeGroup (Fin k)) :
    lensTape L y (lensXi L y (g, t) m).1 (lensXi L y (g, t) m).2
        (ne_star_of_lensXi L (p := (g, t)) hg m) =
      leftShift m⁻¹ (lensTape L y g t hg) := by
  funext u
  rw [leftShift_apply, inv_inv]
  dsimp [lensTape]
  have hxi : lensXi L y (lensXi L y (g, t) m) u = lensXi L y (g, t) (m * u) :=
    (lensXi_mul L y (g, t) m u).symm
  have hget : getEgg (ne_star_of_lensXi L (p := lensXi L y (g, t) m)
        (ne_star_of_lensXi L (p := (g, t)) hg m) u) =
      getEgg (ne_star_of_lensXi L (p := (g, t)) hg (m * u)) :=
    getEgg_congr (congrArg (fun p ↦ y p.1) hxi)
  rw [hget, congrArg Prod.snd hxi]

private theorem exists_finset_lensXi_eq (L : EggConveyorLens G E A k)
    (y₀ : G → EggSymbol E) (p₀ : G × (Fin k → Bool))
    (u : FreeGroup (Fin k)) :
    ∃ M : Finset G, ∀ y : G → EggSymbol E, (∀ m ∈ M, y m = y₀ m) →
      lensXi L y p₀ u = lensXi L y₀ p₀ u := by
  classical
  have hstep : ∀ (i : Fin k) (q : G × (Fin k → Bool)),
      ∃ M : Finset G, ∀ y : G → EggSymbol E, (∀ m ∈ M, y m = y₀ m) →
        lensStepEquiv L i y q = lensStepEquiv L i y₀ q := by
    intro i ⟨g, t⟩
    cases hy₀g : y₀ g with
    | star =>
      refine ⟨{g}, fun y hy ↦ ?_⟩
      have hyg : y g = .star := (hy g (Finset.mem_singleton_self g)).trans hy₀g
      have hnc : ¬ IsDirConsistent L i (t i) y g := fun ⟨e, _, he, _, _⟩ ↦ by
        rw [hyg] at he; cases he
      have hnc₀ : ¬ IsDirConsistent L i (t i) y₀ g := fun ⟨e, _, he, _, _⟩ ↦ by
        rw [hy₀g] at he; cases he
      change lensStepFun L i y (g, t) = lensStepFun L i y₀ (g, t)
      rw [lensStepFun_of_not_consistent L hnc, lensStepFun_of_not_consistent L hnc₀]
    | egg e₀ =>
      let g' := g * dirOfBool L e₀ i (t i)
      refine ⟨{g, g'}, fun y hy ↦ ?_⟩
      have hyg : y g = .egg e₀ := (hy g (by simp)).trans hy₀g
      have hyg' : y g' = y₀ g' := hy g' (by simp)
      have hc_iff : IsDirConsistent L i (t i) y g ↔ IsDirConsistent L i (t i) y₀ g := by
        constructor
        · rintro ⟨q, q', hq, hq', hinv⟩
          obtain rfl : e₀ = q := EggSymbol.egg.inj (hyg.symm.trans hq)
          exact ⟨e₀, q', hy₀g, hyg' ▸ hq', hinv⟩
        · rintro ⟨q, q', hq, hq', hinv⟩
          obtain rfl : e₀ = q := EggSymbol.egg.inj (hy₀g.symm.trans hq)
          exact ⟨e₀, q', hyg, hyg'.symm ▸ hq', hinv⟩
      change lensStepFun L i y (g, t) = lensStepFun L i y₀ (g, t)
      by_cases hc₀ : IsDirConsistent L i (t i) y₀ g
      · rcases hc₀ with ⟨q, q', hq, hq', hinv⟩
        obtain rfl : e₀ = q := EggSymbol.egg.inj (hy₀g.symm.trans hq)
        rw [lensStepFun_of_consistent L hyg (hyg'.symm ▸ hq') hinv,
          lensStepFun_of_consistent L hy₀g hq' hinv]
      · rw [lensStepFun_of_not_consistent L (mt hc_iff.mp hc₀),
          lensStepFun_of_not_consistent L hc₀]
  induction u using FreeGroup.induction_on generalizing p₀ with
  | one => exact ⟨∅, fun _ _ ↦ rfl⟩
  | of i =>
    obtain ⟨M, hM⟩ := hstep i p₀
    exact ⟨M, fun y hy ↦ by rw [lensXi_of, lensXi_of, hM y hy]⟩
  | inv_of i _ =>
    obtain ⟨M, hM⟩ := hstep i (flipPair i p₀)
    refine ⟨M, fun y hy ↦ ?_⟩
    rw [lensXi_of_inv, lensXi_of_inv, lensStepEquiv_symm_apply, lensStepEquiv_symm_apply, hM y hy]
  | mul u₁ u₂ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁⟩ := ih₁ p₀
    obtain ⟨M₂, hM₂⟩ := ih₂ (lensXi L y₀ p₀ u₁)
    refine ⟨M₁ ∪ M₂, fun y hy ↦ ?_⟩
    rw [lensXi_mul, lensXi_mul, hM₁ y fun m hm ↦ hy m (Finset.mem_union_left _ hm)]
    exact hM₂ y fun m hm ↦ hy m (Finset.mem_union_right _ hm)

end LensDynamics

section LensHom

private abbrev AutFk (A : Type*) [TopologicalSpace A] (k : ℕ) :=
  AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k)))

section LensHomPure

variable {G A₀ A : Type*} [Group G] [TopologicalSpace A] {W : Finset G} {E : Set (W → A₀)} {k : ℕ}

private noncomputable def lensPsiRaw (L : EggConveyorLens G E A k)
    (φ : AutFk A k) (y : G → EggSymbol E) : G → EggSymbol E :=
  fun g ↦
    @dite _ (y g ≠ .star) (Classical.propDecidable _)
      (fun hg ↦
        .egg (L.writeTrack (getEgg hg) fun t ↦
          ((φ.1 ⟨lensTape L y g t hg, MulSubshift.mem_top _⟩) : FreeGroup (Fin k) → A) 1))
      (fun _ ↦ .star)

private theorem lensPsiRaw_eq_star_iff (L : EggConveyorLens G E A k)
    (φ : AutFk A k) (y : G → EggSymbol E) (g : G) :
    lensPsiRaw L φ y g = .star ↔ y g = .star := by
  dsimp [lensPsiRaw]
  by_cases hg : y g = .star <;> simp [hg]

private theorem lensPsiRaw_of_ne_star (L : EggConveyorLens G E A k)
    (φ : AutFk A k) (y : G → EggSymbol E) {g : G}
    (hg : y g ≠ .star) :
    lensPsiRaw L φ y g =
      .egg (L.writeTrack (getEgg hg) fun t ↦
        ((φ.1 ⟨lensTape L y g t hg, MulSubshift.mem_top _⟩) : FreeGroup (Fin k) → A) 1) := by
  dsimp [lensPsiRaw]; rw [dite_eq_left hg]

private theorem lensStepEquiv_lensPsiRaw (L : EggConveyorLens G E A k)
    (φ : AutFk A k) (y : G → EggSymbol E) (i : Fin k) :
    lensStepEquiv L i (lensPsiRaw L φ y) = lensStepEquiv L i y := by
  ext ⟨g, t⟩ : 1
  have hcons_iff :
      IsDirConsistent L i (t i) (lensPsiRaw L φ y) g ↔ IsDirConsistent L i (t i) y g := by
    constructor
    · rintro ⟨q₁, q₁', hq₁, hq₁', hinv₁⟩
      have hg : y g ≠ .star := fun hs ↦ by
        rw [(lensPsiRaw_eq_star_iff L φ y g).mpr hs] at hq₁; cases hq₁
      rw [lensPsiRaw_of_ne_star L φ y hg] at hq₁
      have hq₁_eq := EggSymbol.egg.inj hq₁
      have hdir : dirOfBool L q₁ i (t i) = dirOfBool L (getEgg hg) i (t i) := by
        rw [← hq₁_eq, dirOfBool_writeTrack]
      rw [hdir] at hq₁' hinv₁
      have hg' : y (g * dirOfBool L (getEgg hg) i (t i)) ≠ .star := fun hs ↦ by
        rw [(lensPsiRaw_eq_star_iff L φ y _).mpr hs] at hq₁'; cases hq₁'
      rw [lensPsiRaw_of_ne_star L φ y hg'] at hq₁'
      have hq₁'_eq := EggSymbol.egg.inj hq₁'
      have hdir' : dirOfBool L q₁' i (!t i) = dirOfBool L (getEgg hg') i (!t i) := by
        rw [← hq₁'_eq, dirOfBool_writeTrack]
      rw [hdir'] at hinv₁
      exact ⟨getEgg hg, getEgg hg', (egg_getEgg hg).symm, (egg_getEgg hg').symm, hinv₁⟩
    · rintro ⟨q, q', hq, hq', hinv⟩
      have hg : y g ≠ .star := by rw [hq]; simp
      have hg' : y (g * dirOfBool L q i (t i)) ≠ .star := by rw [hq']; simp
      have hget : getEgg hg = q := EggSymbol.egg.inj ((egg_getEgg hg).trans hq)
      have hget' : getEgg hg' = q' := EggSymbol.egg.inj ((egg_getEgg hg').trans hq')
      let w_g : (Fin k → Bool) → A := fun s ↦
        ((φ.1 ⟨lensTape L y g s hg, MulSubshift.mem_top _⟩) : FreeGroup (Fin k) → A) 1
      let w_g' : (Fin k → Bool) → A := fun s ↦
        ((φ.1 ⟨lensTape L y _ s hg', MulSubshift.mem_top _⟩) : FreeGroup (Fin k) → A) 1
      refine ⟨L.writeTrack (getEgg hg) w_g, L.writeTrack (getEgg hg') w_g',
        lensPsiRaw_of_ne_star L φ y hg, ?_, ?_⟩
      · rw [dirOfBool_writeTrack, hget]
        exact lensPsiRaw_of_ne_star L φ y hg'
      · rw [dirOfBool_writeTrack, dirOfBool_writeTrack, hget, hget']
        exact hinv
  change lensStepFun L i (lensPsiRaw L φ y) (g, t) = lensStepFun L i y (g, t)
  by_cases hc : IsDirConsistent L i (t i) y g
  · obtain ⟨q₁, q₁', hq₁, hq₁', hinv₁⟩ := hcons_iff.mpr hc
    rcases hc with ⟨q, q', hq, hq', hinv⟩
    rw [lensStepFun_of_consistent L hq₁ hq₁' hinv₁, lensStepFun_of_consistent L hq hq' hinv]
    have hg : y g ≠ .star := by rw [hq]; simp
    rw [lensPsiRaw_of_ne_star L φ y hg] at hq₁
    have hq₁_eq := EggSymbol.egg.inj hq₁
    have hget : getEgg hg = q := EggSymbol.egg.inj ((egg_getEgg hg).trans hq)
    rw [← hq₁_eq, dirOfBool_writeTrack, hget]
  · rw [lensStepFun_of_not_consistent L (mt hcons_iff.mp hc),
      lensStepFun_of_not_consistent L hc]

private theorem lensXi_lensPsiRaw (L : EggConveyorLens G E A k)
    (φ : AutFk A k) (y : G → EggSymbol E)
    (p : G × (Fin k → Bool)) (u : FreeGroup (Fin k)) :
    lensXi L (lensPsiRaw L φ y) p u = lensXi L y p u := by
  have hhom : lensActionHom L (lensPsiRaw L φ y) = lensActionHom L y := by
    apply FreeGroup.ext_hom
    intro i
    simp [lensActionHom, lensStepEquiv_lensPsiRaw]
  dsimp [lensXi]
  rw [hhom]

private theorem lensTape_lensPsiRaw (L : EggConveyorLens G E A k)
    (φ : AutFk A k) (y : G → EggSymbol E) (g : G)
    (t : Fin k → Bool) (hg : y g ≠ .star) :
    lensTape L (lensPsiRaw L φ y) g t (mt (lensPsiRaw_eq_star_iff L φ y g).mp hg) =
      ((φ.1 ⟨lensTape L y g t hg, MulSubshift.mem_top _⟩) : FreeGroup (Fin k) → A) := by
  funext u
  dsimp only [lensTape]
  let p := lensXi L y (g, t) u
  have hxi : lensXi L (lensPsiRaw L φ y) (g, t) u = p := lensXi_lensPsiRaw L φ y (g, t) u
  have hyp : y p.1 ≠ .star := ne_star_of_lensXi L (p := (g, t)) hg u
  have hψp : lensPsiRaw L φ y (lensXi L (lensPsiRaw L φ y) (g, t) u).1 =
      .egg (L.writeTrack (getEgg hyp) fun s ↦
        ((φ.1 ⟨lensTape L y p.1 s hyp, MulSubshift.mem_top _⟩) : FreeGroup (Fin k) → A) 1) := by
    rw [congrArg Prod.fst hxi]
    exact lensPsiRaw_of_ne_star L φ y hyp
  have hget_eq : getEgg (ne_star_of_lensXi L (p := (g, t))
        (mt (lensPsiRaw_eq_star_iff L φ y g).mp hg) u) =
      L.writeTrack (getEgg hyp) fun s ↦
        ((φ.1 ⟨lensTape L y p.1 s hyp, MulSubshift.mem_top _⟩) : FreeGroup (Fin k) → A) 1 :=
    EggSymbol.egg.inj ((egg_getEgg _).trans hψp)
  rw [hget_eq, L.readTrack_writeTrack, congrArg Prod.snd hxi]
  have hsh : (⟨lensTape L y p.1 p.2 hyp, MulSubshift.mem_top _⟩ :
      (⊤ : MulSubshift A (FreeGroup (Fin k)))) =
      restrictLeftShift ⊤ u⁻¹ ⟨lensTape L y g t hg, MulSubshift.mem_top _⟩ := by
    apply Subtype.ext
    rw [coe_restrictLeftShift]
    exact lensTape_xi L y g t hg u
  rw [hsh, φ.map_restrictLeftShift, coe_restrictLeftShift, leftShift_apply, inv_inv, mul_one]

private theorem lensPsiRaw_one (L : EggConveyorLens G E A k) (y : G → EggSymbol E) :
    lensPsiRaw L 1 y = y := by
  funext g
  by_cases hg : y g = .star
  · rw [(lensPsiRaw_eq_star_iff L 1 y g).mpr hg, hg]
  · rw [lensPsiRaw_of_ne_star L 1 y hg]
    have hw : (fun t ↦ (((1 : AutFk A k).1 ⟨lensTape L y g t hg, MulSubshift.mem_top _⟩) :
        FreeGroup (Fin k) → A) 1) = L.readTrack (getEgg hg) := by
      funext t
      simp [lensTape]
    rw [hw, L.writeTrack_readTrack, egg_getEgg]

private theorem lensPsiRaw_mul (L : EggConveyorLens G E A k)
    (φ₁ φ₂ : AutFk A k) (y : G → EggSymbol E) :
    lensPsiRaw L (φ₁ * φ₂) y = lensPsiRaw L φ₁ (lensPsiRaw L φ₂ y) := by
  funext g
  by_cases hg : y g = .star
  · have hg₂ : lensPsiRaw L φ₂ y g = .star := (lensPsiRaw_eq_star_iff L φ₂ y g).mpr hg
    rw [(lensPsiRaw_eq_star_iff L (φ₁ * φ₂) y g).mpr hg,
      (lensPsiRaw_eq_star_iff L φ₁ _ g).mpr hg₂]
  · have hg₂ : lensPsiRaw L φ₂ y g ≠ .star := mt (lensPsiRaw_eq_star_iff L φ₂ y g).mp hg
    rw [lensPsiRaw_of_ne_star L (φ₁ * φ₂) y hg, lensPsiRaw_of_ne_star L φ₁ _ hg₂]
    congr 1
    have hget₂ : getEgg hg₂ = L.writeTrack (getEgg hg) fun s ↦
        ((φ₂.1 ⟨lensTape L y g s hg, MulSubshift.mem_top _⟩) : FreeGroup (Fin k) → A) 1 :=
      EggSymbol.egg.inj ((egg_getEgg hg₂).trans (lensPsiRaw_of_ne_star L φ₂ y hg))
    rw [hget₂, L.writeTrack_writeTrack]
    congr 1; funext t
    have htape₂ : (⟨lensTape L (lensPsiRaw L φ₂ y) g t hg₂, MulSubshift.mem_top _⟩ :
        (⊤ : MulSubshift A (FreeGroup (Fin k)))) =
        φ₂.1 ⟨lensTape L y g t hg, MulSubshift.mem_top _⟩ :=
      Subtype.ext (lensTape_lensPsiRaw L φ₂ y g t hg)
    rw [htape₂, AutSubshift.mul_apply]

private theorem lensPsiRaw_leftShift (L : EggConveyorLens G E A k)
    (φ : AutFk A k) (h : G) (y : G → EggSymbol E) :
    lensPsiRaw L φ (leftShift h y) = leftShift h (lensPsiRaw L φ y) := by
  funext g
  rw [leftShift_apply]
  by_cases hg : y (h⁻¹ * g) = .star
  · have hg' : leftShift h y g = .star := by rwa [leftShift_apply]
    rw [(lensPsiRaw_eq_star_iff L φ _ g).mpr hg', (lensPsiRaw_eq_star_iff L φ y _).mpr hg]
  · have hg' : leftShift h y g ≠ .star := by rwa [leftShift_apply]
    rw [lensPsiRaw_of_ne_star L φ _ hg', lensPsiRaw_of_ne_star L φ y hg]
    congr 1
    have hget : getEgg hg' = getEgg hg := getEgg_congr (leftShift_apply h y g)
    rw [hget]
    congr 1; funext t
    rw [lensTape_leftShift L y h g t hg]

end LensHomPure

variable {G A₀ A : Type*} [Group G] [TopologicalSpace A₀] [CompactSpace A₀] [DiscreteTopology A₀]
  [TopologicalSpace A] [DiscreteTopology A] {X : MulSubshift A₀ G} {Y W : Finset G}
  {E : Set (W → A₀)} {k : ℕ}

omit [DiscreteTopology A] in
private theorem lensPsiRaw_mem_eggModelSubshift (hE : IsEggMarker X Y W E)
    (L : EggConveyorLens G E A k) (φ : AutFk A k) (y : eggModelSubshift X E) :
    lensPsiRaw L φ y.1 ∈ eggModelSubshift X E := by
  obtain ⟨x, hxX, hxy⟩ := mem_eggModelSubshift_iff.mp y.2
  rw [← hxy]
  let z := eggModelMap E x
  have hz_ne : ∀ h : eggPositions E x, lensPsiRaw L φ z h.1 ≠ .star := fun h ↦
    mt (lensPsiRaw_eq_star_iff L φ z h.1).mp (eggModelMap_ne_star_iff_mem_eggPositions.mpr h.2)
  let θ : eggPositions E x → E := fun h ↦ getEgg (hz_ne h)
  have hθ : ∀ a b : eggPositions E x, b.1⁻¹ * a.1 ∈ fixSubgroup X → θ a = θ b := by
    intro a b hfix
    let u : G := a.1 * b.1⁻¹
    have hu_conj : u = a.1 * (b.1⁻¹ * a.1) * a.1⁻¹ := by dsimp [u]; group
    have hu_fix : u ∈ fixSubgroup X := hu_conj ▸ (fixSubgroup_normal X).conj_mem _ hfix a.1
    have hzx : leftShift u z = z := by
      dsimp [z]
      rw [← eggModelMap_leftShift, mem_fixSubgroup_iff.mp hu_fix x hxX]
    have hψ_eq : lensPsiRaw L φ z a.1 = lensPsiRaw L φ z b.1 := by
      conv_lhs => rw [← hzx, lensPsiRaw_leftShift, leftShift_apply]
      have hub : u⁻¹ * a.1 = b.1 := by dsimp [u]; group
      rw [hub]
    exact getEgg_congr hψ_eq
  refine mem_eggModelSubshift_iff.mpr ⟨eggExchange E x θ, eggExchange_mem hE hxX θ hθ, ?_⟩
  funext g
  rw [eggModelMap_eggExchange hE hxX θ hθ g]
  by_cases hg : g ∈ eggPositions E x
  · rw [dite_eq_left hg]
    exact egg_getEgg (hz_ne ⟨g, hg⟩)
  · rw [dite_eq_right hg]
    have hzs : z g = .star := eggModelMap_eq_star_iff.mpr (mt mem_eggPositions_iff.mpr hg)
    exact ((lensPsiRaw_eq_star_iff L φ z g).mpr hzs).symm

omit [TopologicalSpace A₀] [CompactSpace A₀] [DiscreteTopology A₀] in
private theorem continuous_lensPsiRaw (L : EggConveyorLens G E A k) (φ : AutFk A k) :
    Continuous (lensPsiRaw L φ) := by
  by_cases hA : Nonempty A
  · obtain ⟨a₀⟩ := hA
    refine continuous_pi fun g ↦ ?_
    let τ (t : Fin k → Bool) (y : G → EggSymbol E) : (⊤ : MulSubshift A (FreeGroup (Fin k))) :=
      ⟨fun u ↦ @dite _ (y g ≠ .star) (Classical.propDecidable _)
        (fun hg ↦ lensTape L y g t hg u) (fun _ ↦ a₀), MulSubshift.mem_top _⟩
    have hτ : ∀ t : Fin k → Bool, Continuous (τ t) := fun t ↦ by
      refine (continuous_pi fun u ↦ continuous_iff_continuousAt.mpr fun y₀ ↦ ?_).subtype_mk _
      obtain ⟨M, hM⟩ := exists_finset_lensXi_eq L y₀ (g, t) u
      let p₀ := lensXi L y₀ (g, t) u
      let M' : Finset G := by classical exact insert g (insert p₀.1 M)
      have hopen : IsOpen (⋂ m ∈ M', (fun y : G → EggSymbol E ↦ y m) ⁻¹' {y₀ m}) :=
        isOpen_biInter_finset fun m _ ↦
          (isOpen_discrete {y₀ m}).preimage (continuous_apply m)
      refine tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem
        (hopen.mem_nhds (Set.mem_iInter₂.mpr fun _ _ ↦ Set.mem_singleton _)) fun y hy ↦ ?_)
      have hm : ∀ m ∈ M', y m = y₀ m := fun m hm' ↦
        Set.mem_singleton_iff.mp (Set.mem_iInter₂.mp hy m hm')
      have hyg_eq : y g = y₀ g := hm g (by classical exact Finset.mem_insert_self _ _)
      by_cases hy₀ : y₀ g ≠ .star
      · have hyg : y g ≠ .star := hyg_eq.symm ▸ hy₀
        have hp : lensXi L y (g, t) u = p₀ := hM y fun m hmM ↦
          hm m (by classical exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmM))
        have hyp₀ : y p₀.1 = y₀ p₀.1 := hm p₀.1
          (by classical exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        dsimp only [τ]
        rw [dite_eq_left hyg, dite_eq_left hy₀]
        dsimp only [lensTape]
        have hget : getEgg (ne_star_of_lensXi L (p := (g, t)) hyg u) =
            getEgg (ne_star_of_lensXi L (p := (g, t)) hy₀ u) :=
          getEgg_congr ((congrArg y (congrArg Prod.fst hp)).trans hyp₀)
        rw [hget, congrArg Prod.snd hp]
      · have hyg_not : ¬ y g ≠ .star := hyg_eq.symm ▸ hy₀
        dsimp only [τ]
        rw [dite_eq_right hyg_not, dite_eq_right hy₀]
    let combine : EggSymbol E × ((Fin k → Bool) → A) → EggSymbol E := fun ⟨sym, w⟩ ↦
      match sym with
      | .star => .star
      | .egg q => .egg (L.writeTrack q w)
    have hfn : (fun y : G → EggSymbol E ↦ lensPsiRaw L φ y g) = fun y ↦
        combine (y g, fun t ↦ ((φ.1 (τ t y)) : FreeGroup (Fin k) → A) 1) := funext fun y ↦ by
      by_cases hy : y g = .star
      · rw [(lensPsiRaw_eq_star_iff L φ y g).mpr hy, hy]
      · have hτ_eq : ∀ t, τ t y = ⟨lensTape L y g t hy, MulSubshift.mem_top _⟩ := fun t ↦
          Subtype.ext (funext fun u ↦ by dsimp only [τ]; rw [dite_eq_left hy])
        rw [lensPsiRaw_of_ne_star L φ y hy]
        cases hyg : y g with
        | star => exact absurd hyg hy
        | egg q =>
          have hget : getEgg hy = q := EggSymbol.egg.inj ((egg_getEgg hy).trans hyg)
          dsimp only [combine]
          rw [hget]
          congr 2; funext t; rw [hτ_eq t]
    rw [hfn]
    exact (continuous_of_discreteTopology (f := combine)).comp
      ((continuous_apply g).prodMk (continuous_pi fun t ↦
        (continuous_apply 1).comp (continuous_subtype_val.comp (φ.1.continuous.comp (hτ t)))))
  · have hE_emp : IsEmpty E := ⟨fun q ↦ hA ⟨L.readTrack q fun _ ↦ true⟩⟩
    have hid : lensPsiRaw L φ = id := funext fun y ↦ funext fun g ↦ by
      dsimp only [id]
      cases hyg : y g with
      | star => exact (lensPsiRaw_eq_star_iff L φ y g).mpr hyg
      | egg q => exact False.elim (hE_emp.false q)
    rw [hid]; exact continuous_id

/-- Conveyor-belt group homomorphism `ψ_E : Aut(A^{F_k}) →* EggAut X E` induced by `hE` and `L`. -/
@[nolint defsWithUnderscore]
noncomputable def eggConveyorHom (hE : IsEggMarker X Y W E) (L : EggConveyorLens G E A k) :
    AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →* EggAut X E where
  toFun φ :=
    ⟨AutSubshift.mkOfHomeomorph
      { toFun := fun y ↦ ⟨lensPsiRaw L φ y.1, lensPsiRaw_mem_eggModelSubshift hE L φ y⟩
        invFun := fun y ↦ ⟨lensPsiRaw L φ⁻¹ y.1, lensPsiRaw_mem_eggModelSubshift hE L φ⁻¹ y⟩
        left_inv := fun y ↦ Subtype.ext (by
          dsimp; rw [← lensPsiRaw_mul L, inv_mul_cancel, lensPsiRaw_one L])
        right_inv := fun y ↦ Subtype.ext (by
          dsimp; rw [← lensPsiRaw_mul L, mul_inv_cancel, lensPsiRaw_one L])
        continuous_toFun :=
          ((continuous_lensPsiRaw L φ).comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          ((continuous_lensPsiRaw L φ⁻¹).comp continuous_subtype_val).subtype_mk _ }
      (fun h y ↦ Subtype.ext (by
        change lensPsiRaw L φ ((restrictLeftShift _ h y : eggModelSubshift X E) : _) =
          ((restrictLeftShift _ h ⟨lensPsiRaw L φ y.1, _⟩ : eggModelSubshift X E) : _)
        rw [coe_restrictLeftShift, coe_restrictLeftShift]
        exact lensPsiRaw_leftShift L φ h y.1)),
     mem_eggAutSubgroup_iff.mpr fun y g ↦ by
      rw [AutSubshift.coe_mkOfHomeomorph]
      exact lensPsiRaw_eq_star_iff L φ y.1 g⟩
  map_one' := EggAut.ext fun y ↦ Subtype.ext (by
    rw [AutSubshift.coe_mkOfHomeomorph, Subgroup.coe_one, AutSubshift.one_apply]
    exact lensPsiRaw_one L y.1)
  map_mul' φ₁ φ₂ := EggAut.ext fun y ↦ Subtype.ext (by
    simp only [Subgroup.coe_mul, AutSubshift.coe_mkOfHomeomorph]
    exact lensPsiRaw_mul L φ₁ φ₂ y.1)

/-- Unified geometric injectivity criterion for `eggConveyorHom hE L`: if `X` is strongly
irreducible with constant `K`, `(γ u • W)` is a `K`-disjoint family indexed by `u : FreeGroup (Fin
k)`, and every step `(γ u)⁻¹ * γ (u * of i^±1)` and track assignment `w` can be simultaneously
encoded in `E` via `L`, then `eggConveyorHom hE L` is injective. -/
theorem eggConveyorHom_injective_of_witness (hE : IsEggMarker X Y W E)
    (L : EggConveyorLens G E A k) {K : Finset G}
    (hneX : (X : Set (G → A₀)).Nonempty) (hSIK : IsStronglyIrreducibleWith X K)
    (γ : FreeGroup (Fin k) → G)
    (hKdisj : ∀ u v : FreeGroup (Fin k), u ≠ v →
      ∀ a ∈ W, ∀ s ∈ K, (γ u * a) * s ∉ ({g | ∃ b ∈ W, γ v * b = g} : Set G))
    (hencode : ∀ (u : FreeGroup (Fin k)) (w : (Fin k → Bool) → A),
      ∃ q : E, (∀ i : Fin k, L.fwdDir q i = (γ u)⁻¹ * γ (u * FreeGroup.of i)) ∧
        (∀ i : Fin k, L.bwdDir q i = (γ u)⁻¹ * γ (u * (FreeGroup.of i)⁻¹)) ∧
        L.readTrack q = w) :
    Function.Injective (eggConveyorHom hE L) := by
  classical
  by_cases hA : Nonempty A
  · obtain ⟨a_def⟩ := hA
    intro φ₁ φ₂ heq
    refine AutSubshift.ext fun z₀ ↦ Subtype.ext (funext fun u₀ ↦ ?_)
    let zSub : (⊤ : MulSubshift A (FreeGroup (Fin k))) := restrictLeftShift ⊤ u₀⁻¹ z₀
    let tTop : Fin k → Bool := fun _ ↦ true
    let w_u : FreeGroup (Fin k) → ((Fin k → Bool) → A) := fun u t ↦
      if t = tTop then zSub.1 u else a_def
    let q_u : FreeGroup (Fin k) → E := fun u ↦ (hencode u (w_u u)).choose
    have hq_fwd : ∀ u i, L.fwdDir (q_u u) i = (γ u)⁻¹ * γ (u * FreeGroup.of i) :=
      fun u ↦ (hencode u (w_u u)).choose_spec.1
    have hq_bwd : ∀ u i, L.bwdDir (q_u u) i = (γ u)⁻¹ * γ (u * (FreeGroup.of i)⁻¹) :=
      fun u ↦ (hencode u (w_u u)).choose_spec.2.1
    have hq_trk : ∀ u, L.readTrack (q_u u) = w_u u :=
      fun u ↦ (hencode u (w_u u)).choose_spec.2.2
    let U : FreeGroup (Fin k) → Finset G := fun u ↦ γ u • W
    have hU_disj : IsKDisjoint K U := by
      rw [isKDisjoint_iff]
      intro u v huv g hgu s hsK hgv
      rcases Finset.mem_smul_finset.mp hgu with ⟨a, haW, rfl⟩
      rcases Finset.mem_smul_finset.mp hgv with ⟨b, hbW, hb_eq⟩
      simp only [smul_eq_mul] at hb_eq
      exact hKdisj u v huv a haW s hsK ⟨b, hbW, hb_eq⟩
    have hqu_lang : ∀ u, (q_u u).1 ∈ lang X W := fun u ↦ hE.mem_lang_of_mem (q_u u).2
    let z_witness : FreeGroup (Fin k) → G → A₀ := fun u ↦ (mem_lang_iff.mp (hqu_lang u)).choose
    have hzw_mem : ∀ u, z_witness u ∈ X := fun u ↦ (mem_lang_iff.mp (hqu_lang u)).choose_spec.1
    have hzw_res : ∀ u, res W (z_witness u) = (q_u u).1 :=
      fun u ↦ (mem_lang_iff.mp (hqu_lang u)).choose_spec.2
    let p_pat : ∀ u : FreeGroup (Fin k), U u → A₀ := fun u ↦
      res (U u) (leftShift (γ u) (z_witness u))
    have hp_lang : ∀ u, p_pat u ∈ lang X (U u) := fun u ↦
      res_mem_lang (mem_mulSubshift_leftShift_iff.mpr (hzw_mem u)) (U u)
    obtain ⟨xHat, hxHatX, hxHat_res⟩ := lem_k_irreducible_main hSIK hneX hU_disj p_pat hp_lang
    let yHat : G → EggSymbol E := eggModelMap E xHat
    have hyHat_γ : ∀ u : FreeGroup (Fin k), yHat (γ u) = .egg (q_u u) := fun u ↦ by
      have hresW : res W (leftShift (γ u)⁻¹ xHat) = (q_u u).1 := by
        funext w
        rw [res_apply, leftShift_apply, inv_inv]
        have hmemU : γ u * w.1 ∈ U u :=
          Finset.mem_smul_finset.mpr ⟨w.1, w.2, smul_eq_mul (γ u) w.1⟩
        have hv := congrFun (hxHat_res u) ⟨γ u * w.1, hmemU⟩
        simp only [res_apply, p_pat, leftShift_apply, inv_mul_cancel_left] at hv
        have hw_eq := congrFun (hzw_res u) w
        rw [res_apply] at hw_eq
        exact hv.trans hw_eq
      have hmemE : res W (leftShift (γ u)⁻¹ xHat) ∈ E := hresW ▸ (q_u u).2
      dsimp [yHat]
      rw [eggModelMap_apply_of_mem hmemE]
      exact congrArg EggSymbol.egg (Subtype.ext hresW)
    have hstep_of : ∀ (v : FreeGroup (Fin k)) (i : Fin k),
        lensStepEquiv L i yHat (γ v, tTop) = (γ (v * FreeGroup.of i), tTop) := by
      intro v i
      have hqv : yHat (γ v) = .egg (q_u v) := hyHat_γ v
      have hmul_fwd : γ v * dirOfBool L (q_u v) i (tTop i) = γ (v * FreeGroup.of i) := by
        dsimp [dirOfBool, tTop]
        rw [hq_fwd v i, mul_inv_cancel_left]
      have hqv' : yHat (γ v * dirOfBool L (q_u v) i (tTop i)) =
          .egg (q_u (v * FreeGroup.of i)) := by
        rw [hmul_fwd]; exact hyHat_γ _
      have hinv : (dirOfBool L (q_u v) i (tTop i))⁻¹ =
          dirOfBool L (q_u (v * FreeGroup.of i)) i (!tTop i) := by
        change (L.fwdDir (q_u v) i)⁻¹ = L.bwdDir (q_u (v * FreeGroup.of i)) i
        rw [hq_fwd v i, hq_bwd (v * FreeGroup.of i) i, mul_inv_cancel_right, mul_inv_rev, inv_inv]
      change lensStepFun L i yHat (γ v, tTop) = _
      rw [lensStepFun_of_consistent L hqv hqv' hinv, hmul_fwd]
    have hxi_all : ∀ (u v : FreeGroup (Fin k)),
        lensXi L yHat (γ v, tTop) u = (γ (v * u), tTop) := by
      intro u
      induction u using FreeGroup.induction_on with
      | one => intro v; simp
      | of i => intro v; rw [lensXi_of, hstep_of]
      | inv_of i _ =>
        intro v
        rw [lensXi_of_inv]
        apply (lensStepEquiv L i yHat).injective
        rw [Equiv.apply_symm_apply, hstep_of, inv_mul_cancel_right]
      | mul u₁ u₂ ih₁ ih₂ =>
        intro v
        rw [lensXi_mul, ih₁ v, ih₂ (v * u₁), mul_assoc]
    have hy1_ne : yHat (γ 1) ≠ .star := by rw [hyHat_γ 1]; simp
    have htape1 : lensTape L yHat (γ 1) tTop hy1_ne = zSub.1 := by
      funext u
      dsimp [lensTape]
      have hxi1 := hxi_all u 1
      rw [one_mul] at hxi1
      have hget_u : getEgg (ne_star_of_lensXi L (p := (γ 1, tTop)) hy1_ne u) = q_u u :=
        EggSymbol.egg.inj ((egg_getEgg _).trans
          ((congrArg yHat (congrArg Prod.fst hxi1)).trans (hyHat_γ u)))
      rw [hget_u, congrArg Prod.snd hxi1, hq_trk u]
      simp [w_u]
    let ySub : eggModelSubshift X E := eggModelProj X E ⟨xHat, hxHatX⟩
    have hψ_eq : (((eggConveyorHom hE L φ₁).1.1 ySub).1 (γ 1)) =
        (((eggConveyorHom hE L φ₂).1.1 ySub).1 (γ 1)) := by rw [heq]
    simp only [eggConveyorHom, MonoidHom.coe_mk, OneHom.coe_mk,
      AutSubshift.coe_mkOfHomeomorph] at hψ_eq
    change lensPsiRaw L φ₁ ySub.1 (γ 1) = lensPsiRaw L φ₂ ySub.1 (γ 1) at hψ_eq
    rw [coe_eggModelProj] at hψ_eq
    change lensPsiRaw L φ₁ yHat (γ 1) = lensPsiRaw L φ₂ yHat (γ 1) at hψ_eq
    rw [lensPsiRaw_of_ne_star L φ₁ yHat hy1_ne,
      lensPsiRaw_of_ne_star L φ₂ yHat hy1_ne] at hψ_eq
    have hw_eq := congrArg L.readTrack (EggSymbol.egg.inj hψ_eq)
    rw [L.readTrack_writeTrack, L.readTrack_writeTrack] at hw_eq
    have hev := congrFun hw_eq tTop
    have hsub_z : (⟨lensTape L yHat (γ 1) tTop hy1_ne, MulSubshift.mem_top _⟩ :
        (⊤ : MulSubshift A (FreeGroup (Fin k)))) = zSub := Subtype.ext htape1
    rw [hsub_z] at hev
    simpa [zSub, φ₁.map_restrictLeftShift, φ₂.map_restrictLeftShift] using hev
  · intro φ₁ φ₂ _
    have hE_top : IsEmpty (⊤ : MulSubshift A (FreeGroup (Fin k))) := ⟨fun x ↦ hA ⟨x.1 1⟩⟩
    exact AutSubshift.ext fun x ↦ False.elim (hE_top.false x)

end LensHom

end EggConveyorLens

/-! ### 3. Theorem 6.4 (`thm_embedding_Z_countable`) and Main Theorem C (`thm_embedding_Z`) -/

section MainTheoremEmbeddingZ

/-- **Theorem 6.4**: for any group `G`, any `k ≥ 1`, any
non-trivial strongly irreducible `G`-subshift `X` over a finite discrete alphabet, and any finite
discrete alphabet `A`, if `FreeGroup (Fin k)` embeds into `G`, then `Aut(A^{F_k})` embeds into
`Aut(X)`. -/
theorem thm_embedding_Z_countable {G A₀ A : Type*} [Group G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {k : ℕ} (hk : 1 ≤ k) {X : MulSubshift A₀ G}
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducible X)
    (hFk : ∃ ψ : FreeGroup (Fin k) →* G, Function.Injective ψ) :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →* AutSubshift X,
      Function.Injective Θ := by
  classical
  by_cases hA : Nonempty A
  · obtain ⟨ψ₀, hψ₀_inj⟩ := hFk
    have _ : Infinite G := Infinite.of_injective
      (fun n : ℕ ↦ ψ₀ (FreeGroup.of ⟨0, hk⟩ ^ n))
      (fun m n hmn ↦ by
        have h1 := hψ₀_inj hmn
        have h2 := congrArg FreeGroup.norm h1
        simpa only [FreeGroup.norm_of_pow] using h2)
    obtain ⟨K, hSIK⟩ := isStronglyIrreducible_iff.mp hSI
    let B := (Fin k → Bool) → A
    let _ : Fintype A := Fintype.ofFinite A
    let bCard : ℕ := Fintype.card B
    obtain ⟨F₀, _, hF₀_card⟩ :=
      (Set.infinite_univ : (Set.univ : Set G).Infinite).exists_subset_card_eq (2 * K.card * bCard)
    have hK_pos : 1 ≤ K.card :=
      Finset.card_pos.mpr ⟨1, one_mem_of_isStronglyIrreducibleWith hnt hSIK⟩
    have hb_le_lang : bCard ≤ (lang X F₀).ncard := by
      have hpow := prop_lang_two_pow hnt hSIK F₀
      have hexp : (F₀.card : ℝ) / (2 * (K.card : ℝ)) = (bCard : ℝ) := by
        rw [hF₀_card]; push_cast
        have h2K_ne : (2 * (K.card : ℝ)) ≠ 0 := by positivity
        field_simp
      rw [hexp, Real.rpow_natCast] at hpow
      have hnat_pow : 2 ^ bCard ≤ (lang X F₀).ncard := by exact_mod_cast hpow
      exact le_of_lt (lt_of_lt_of_le (Nat.lt_two_pow_self) hnat_pow)
    have hegg := lem_existence_egg_markers_general X hnt.nonempty hSI
    obtain ⟨Y, W, hF₀W, E', _, hE', hreal'⟩ := admitsCompleteEggMarkers_iff.mp hegg F₀
    have hreal_eq : lang X F₀ = patSub hF₀W '' E' := isEggMarkerRealizes_iff.mp hreal'
    have hE'_fin : E'.Finite := Set.toFinite E'
    have hb_le_E' : bCard ≤ E'.ncard := by
      have himg : (lang X F₀).ncard ≤ E'.ncard := by
        rw [hreal_eq]; exact Set.ncard_image_le hE'_fin
      exact hb_le_lang.trans himg
    have hb_le_toFin : bCard ≤ hE'_fin.toFinset.card := by
      rwa [← Set.ncard_eq_toFinset_card E' hE'_fin]
    obtain ⟨E_fin, hE_sub_fin, hE_card⟩ := Finset.exists_subset_card_eq hb_le_toFin
    let E : Set (W → A₀) := (E_fin : Set (W → A₀))
    have hEE' : E ⊆ E' := fun q hq ↦ (hE'_fin.mem_toFinset).mp (hE_sub_fin hq)
    have hE : IsEggMarker X Y W E := hE'.mono_subset hEE'
    have hcard_EB : Fintype.card ↥E_fin = Fintype.card B := by
      rw [Fintype.card_coe, hE_card]
    let Φ : E ≃ B := (Equiv.refl E).trans (Fintype.equivOfCardEq hcard_EB)
    obtain ⟨ι, _, hdisj_WK⟩ := lem_fat_free_group ⟨ψ₀, hψ₀_inj⟩ (W * K)
    let γ : Fin k → G := fun i ↦ ι (FreeGroup.of i)
    let L : EggConveyorLens G E A k :=
      { bwdDir := fun _ i ↦ (γ i)⁻¹
        fwdDir := fun _ i ↦ γ i
        readTrack := Φ
        writeTrack := fun _ w ↦ Φ.symm w
        bwdDir_writeTrack := fun _ _ ↦ rfl
        fwdDir_writeTrack := fun _ _ ↦ rfl
        readTrack_writeTrack := fun _ w ↦ Φ.apply_symm_apply w
        writeTrack_readTrack := fun q ↦ Φ.symm_apply_apply q
        writeTrack_writeTrack := fun _ _ _ ↦ rfl }
    have h1K : (1 : G) ∈ K := one_mem_of_isStronglyIrreducibleWith hnt hSIK
    have hKdisj : ∀ u v : FreeGroup (Fin k), u ≠ v →
        ∀ a ∈ W, ∀ s ∈ K, (ι u * a) * s ∉ ({g | ∃ b ∈ W, ι v * b = g} : Set G) := by
      intro u v huv a haW s hsK ⟨b, hbW, hb_eq⟩
      have hgu : (ι u * a) * s ∈ ι u • (W * K) := Finset.mem_smul_finset.mpr
        ⟨a * s, Finset.mul_mem_mul haW hsK, by simp [smul_eq_mul, mul_assoc]⟩
      have hgv : (ι u * a) * s ∈ ι v • (W * K) := by
        rw [← hb_eq]
        exact Finset.mem_smul_finset.mpr ⟨b * 1, Finset.mul_mem_mul hbW h1K, by simp [smul_eq_mul]⟩
      exact Finset.disjoint_left.mp (hdisj_WK huv) hgu hgv
    have hencode : ∀ (u : FreeGroup (Fin k)) (w : (Fin k → Bool) → A),
        ∃ q : E, (∀ i : Fin k, L.fwdDir q i = (ι u)⁻¹ * ι (u * FreeGroup.of i)) ∧
          (∀ i : Fin k, L.bwdDir q i = (ι u)⁻¹ * ι (u * (FreeGroup.of i)⁻¹)) ∧
          L.readTrack q = w := by
      intro u w
      refine ⟨Φ.symm w, fun i ↦ ?_, fun i ↦ ?_, Φ.apply_symm_apply w⟩
      · dsimp [L, γ]; rw [map_mul, inv_mul_cancel_left]
      · dsimp [L, γ]; rw [map_mul, map_inv, inv_mul_cancel_left]
    have hinj_conv := eggConveyorHom_injective_of_witness hE L hnt.nonempty hSIK ι hKdisj hencode
    have hinj_psi := (lem_master_replacement hE).1
    exact ⟨(eggAutPsi hE).comp (eggConveyorHom hE L), hinj_psi.comp hinj_conv⟩
  · refine ⟨1, fun φ₁ φ₂ _ ↦ ?_⟩
    have hE_top : IsEmpty (⊤ : MulSubshift A (FreeGroup (Fin k))) := ⟨fun x ↦ hA ⟨x.1 1⟩⟩
    exact AutSubshift.ext fun x ↦ False.elim (hE_top.false x)

private def freeGroupFin1MulEquivInt : FreeGroup (Fin 1) ≃* Multiplicative ℤ where
  toFun := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  invFun m := FreeGroup.of 0 ^ Multiplicative.toAdd m
  left_inv u := by
    let f : FreeGroup (Fin 1) →* FreeGroup (Fin 1) :=
      { toFun := fun x ↦
          FreeGroup.of 0 ^ Multiplicative.toAdd
            ((FreeGroup.lift fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ)) x)
        map_one' := by simp
        map_mul' := fun x y ↦ by simp [toAdd_mul, zpow_add] }
    have hf : f = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [f]
    exact congrFun (congrArg DFunLike.coe hf) u
  right_inv m := by
    rw [map_zpow, FreeGroup.lift_apply_of]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
  map_mul' := map_mul _

/-- **Main Theorem C, Part (1)**: if `G` admits a torsion-free element
and `X` is a non-trivial strongly irreducible `G`-subshift over a finite discrete alphabet, then
`Aut(A^ℤ)` embeds into `Aut(X)` for every finite discrete alphabet `A`. -/
theorem thm_embedding_Z_part_one {G A₀ A : Type*} [Group G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducible X)
    (htf : ∃ g : G, ¬ IsOfFinOrder g) :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →* AutSubshift X,
      Function.Injective Θ := by
  obtain ⟨g₀, hg₀⟩ := htf
  let zpowHom : Multiplicative ℤ →* G :=
    { toFun := fun m ↦ g₀ ^ Multiplicative.toAdd m
      map_one' := by simp
      map_mul' := fun m₁ m₂ ↦ by rw [toAdd_mul, zpow_add] }
  have hzpow_inj : Function.Injective zpowHom :=
    (injective_iff_map_eq_one zpowHom).mpr fun m hm ↦ by
      by_contra hm1
      have hne0 : Multiplicative.toAdd m ≠ 0 := fun h0 ↦ hm1 (Multiplicative.toAdd.injective h0)
      have hn_pos : 0 < (Multiplicative.toAdd m).natAbs := Int.natAbs_pos.mpr hne0
      have hpow1 : g₀ ^ (Multiplicative.toAdd m).natAbs = 1 := by
        dsimp [zpowHom] at hm
        rcases le_or_gt 0 (Multiplicative.toAdd m) with hnonneg | hneg
        · have heq : ((Multiplicative.toAdd m).natAbs : ℤ) = Multiplicative.toAdd m :=
            Int.natAbs_of_nonneg hnonneg
          rw [← zpow_natCast, heq]; exact hm
        · have heq : ((Multiplicative.toAdd m).natAbs : ℤ) = -Multiplicative.toAdd m :=
            Int.ofNat_natAbs_of_nonpos hneg.le
          rw [← zpow_natCast, heq, zpow_neg, hm, inv_one]
      exact hg₀ (isOfFinOrder_iff_pow_eq_one.mpr ⟨(Multiplicative.toAdd m).natAbs, hn_pos, hpow1⟩)
  have hF1 : ∃ ψ : FreeGroup (Fin 1) →* G, Function.Injective ψ :=
    ⟨zpowHom.comp freeGroupFin1MulEquivInt.toMonoidHom,
      hzpow_inj.comp freeGroupFin1MulEquivInt.injective⟩
  obtain ⟨Θ₁, hΘ₁⟩ := thm_embedding_Z_countable (A := A) le_rfl hnt hSI hF1
  let ιAut := embedFullShiftAutOfGroupInj (A := A) freeGroupFin1MulEquivInt.symm.toMonoidHom
  have hιAut := embedFullShiftAutOfGroupInj_injective (A := A)
    freeGroupFin1MulEquivInt.symm.toMonoidHom freeGroupFin1MulEquivInt.symm.injective
  exact ⟨Θ₁.comp ιAut, hΘ₁.comp hιAut⟩

/-- **Main Theorem C, Part (2)**: if `FreeGroup (Fin 2)` embeds into `G`
and `X` is a non-trivial strongly irreducible `G`-subshift over a finite discrete alphabet, then
`Aut(A^{F_k})` embeds into `Aut(X)` for every finite discrete alphabet `A` and every `k ≥ 1`. -/
theorem thm_embedding_Z_part_two {G A₀ A : Type*} [Group G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducible X)
    (hF2 : ∃ ψ : FreeGroup (Fin 2) →* G, Function.Injective ψ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Θ : AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →* AutSubshift X,
      Function.Injective Θ := by
  obtain ⟨ψ₂, hψ₂⟩ := hF2
  exact thm_embedding_Z_countable hk hnt hSI
    ⟨ψ₂.comp freeGroupEmbedFin2, hψ₂.comp freeGroupEmbedFin2_injective⟩

/-- **Main Theorem C**: combined statement of Parts (1) and (2) for any
non-trivial strongly irreducible `G`-subshift `X` over a finite discrete alphabet. -/
theorem thm_embedding_Z {G A₀ A : Type*} [Group G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducible X) :
    ((∃ g : G, ¬ IsOfFinOrder g) →
      ∃ Θ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →* AutSubshift X,
        Function.Injective Θ) ∧
    ((∃ ψ : FreeGroup (Fin 2) →* G, Function.Injective ψ) →
      ∀ k : ℕ, 1 ≤ k →
        ∃ Θ : AutSubshift (⊤ : MulSubshift A (FreeGroup (Fin k))) →* AutSubshift X,
          Function.Injective Θ) :=
  ⟨thm_embedding_Z_part_one hnt hSI, fun hF2 _ hk ↦ thm_embedding_Z_part_two hnt hSI hF2 hk⟩

/-- Additive-`ℤ` formulation of Main Theorem C(1): `FullShiftAut A ℤ` embeds into `AutSubshift X`
whenever `G` admits a torsion-free element. -/
theorem thm_embedding_Z_fullShiftAut {G A₀ A : Type*} [Group G]
    [TopologicalSpace A₀] [DiscreteTopology A₀] [Finite A₀]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A₀ G} (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducible X)
    (htf : ∃ g : G, ¬ IsOfFinOrder g) :
    ∃ Θ : FullShiftAut A ℤ →* AutSubshift X, Function.Injective Θ := by
  obtain ⟨Θ₀, hΘ₀⟩ := thm_embedding_Z_part_one (A := A) hnt hSI htf
  exact ⟨Θ₀.comp fullShiftAutMulEquiv.toMonoidHom, hΘ₀.comp fullShiftAutMulEquiv.injective⟩

end MainTheoremEmbeddingZ

end Papers.arxiv_2501_14463
end
