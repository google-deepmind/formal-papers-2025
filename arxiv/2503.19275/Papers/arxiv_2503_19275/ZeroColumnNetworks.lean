module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19275.PositiveNetworks

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Scalar Re-scaling and Full Constructive Network Realization (`Proposition 3.5`)

This module completes the constructive direction of `Proposition 3.5` for all elementary column
operations of `Definition 3.3`, including `Re-scale` by `a = 0`:

- `HasCollarNetwork.colRescale_zero`: pruning vertices and edges that only reach sink `i` leaves
  `snks i` as an isolated sink on `S¹ × {N.b}` and realizes `colRescale M i 0`.
- `HasCollarNetwork.colRescale`: closure of `HasCollarNetwork` under all `0 ≤ a` rescalings.
- `isBoundaryMeasurementMatrix_of_isConstructibleFrom_one`: every matrix constructible from
  `I_m` under `IsConstructibleFrom` (`0 ≤ a`) is the boundary measurement matrix of an explicit
  cylindrical network.
- `isBoundaryMeasurementMatrix_of_isPosConstructibleFrom_one`: corollary for
  `IsPosConstructibleFrom`.
- `exists_finRotate_pow_of_lift_lt_two_pi`, `exists_finRotate_pow_of_strictMono_arg`: cyclic-shift
  uniqueness of circular `Complex.arg` orderings.
- `rem_representation_invariance_identity` (`Remark 3.8`): full representation invariance of
  `IsConstructibleFrom _ I_m` across any two coherent boundary orderings `(srcs, snks)` and
  `(srcs', snks')` of a cylindrical network `N`.
- `exists_representation_not_constructibleFrom_general`: counterexample to literal `Corollary 3.7`
  (`main.tex`, lines 544–546) showing that when `M'' ≠ I_m`, rotating the source ordering on
  `S¹ × {a}` does not preserve `IsConstructibleFrom _ M''`.
-/

public section

namespace Papers.arxiv_2503_19275

section ZeroColumnNetworks

/-- Helper: if `N.walkWeightSumOfLen L a b ≠ 0`, there exists a directed walk from `a` to `b`. -/
private theorem exists_walk_of_walkWeightSumOfLen_ne_zero (N : CylindricalNetwork) :
    ∀ (L : ℕ) (a b : N.V), N.walkWeightSumOfLen L a b ≠ 0 →
      Nonempty (DirectedWalk N.src N.dst a b)
  | 0, a, b, hne => by
      rw [CylindricalNetwork.walkWeightSumOfLen_zero] at hne
      by_cases hab : a = b
      · subst hab; exact ⟨.nil⟩
      · simp [hab] at hne
  | L + 1, a, b, hne => by
      rw [CylindricalNetwork.walkWeightSumOfLen_succ] at hne
      obtain ⟨e, he_mem, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have he_src : N.src e = a := (Finset.mem_filter.1 he_mem).2
      have hsub : N.walkWeightSumOfLen L (N.dst e) b ≠ 0 := right_ne_zero_of_mul he_ne
      obtain ⟨q⟩ := exists_walk_of_walkWeightSumOfLen_ne_zero N L (N.dst e) b hsub
      subst he_src
      exact ⟨.cons e q⟩

/-- Helper: walks of length `≥ Fintype.card N.V` have zero weight sum by acyclicity. -/
private theorem walkWeightSumOfLen_eq_zero_of_card_le (N : CylindricalNetwork)
    {L : ℕ} (hL : Fintype.card N.V ≤ L) (a b : N.V) :
    N.walkWeightSumOfLen L a b = 0 := by
  induction L generalizing a with
  | zero =>
      have hpos : 0 < Fintype.card N.V := Fintype.card_pos_iff.2 ⟨a⟩
      omega
  | succ L ih =>
      rw [CylindricalNetwork.walkWeightSumOfLen_succ]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hL' : Fintype.card N.V ≤ L
      · rw [ih hL', mul_zero]
      · by_cases hne : N.walkWeightSumOfLen L (N.dst e) b = 0
        · rw [hne, mul_zero]
        · have hex : ∃ q : DirectedWalk N.src N.dst (N.dst e) b, q.length = L := by
            have aux : ∀ (d : ℕ) (x y : N.V), N.walkWeightSumOfLen d x y ≠ 0 →
                ∃ p : DirectedWalk N.src N.dst x y, p.length = d := by
              intro d
              induction d with
              | zero =>
                  intro x y hx
                  rw [CylindricalNetwork.walkWeightSumOfLen_zero] at hx
                  by_cases hxy : x = y
                  · subst hxy; exact ⟨.nil, rfl⟩
                  · simp [hxy] at hx
              | succ d ihd =>
                  intro x y hx
                  rw [CylindricalNetwork.walkWeightSumOfLen_succ] at hx
                  obtain ⟨e', he'_mem, he'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
                  have he'_src : N.src e' = x := (Finset.mem_filter.1 he'_mem).2
                  obtain ⟨q, hq⟩ := ihd (N.dst e') y (right_ne_zero_of_mul he'_ne)
                  subst he'_src
                  exact ⟨.cons e' q, by simp [hq]⟩
            exact aux L (N.dst e) b hne
          obtain ⟨q, hq⟩ := hex
          have hlt := (DirectedWalk.cons e q).length_lt_card N.acyclic
          rw [DirectedWalk.length_cons] at hlt
          omega

/-- Map a directed walk along compatible vertex and edge functions. -/
private def mapWalk {V₁ E₁ V₂ E₂ : Type} {src₁ dst₁ : E₁ → V₁} {src₂ dst₂ : E₂ → V₂}
    (fV : V₁ → V₂) (fE : E₁ → E₂)
    (hsrc : ∀ e, src₂ (fE e) = fV (src₁ e)) (hdst : ∀ e, dst₂ (fE e) = fV (dst₁ e))
    {a b : V₁} : DirectedWalk src₁ dst₁ a b → DirectedWalk src₂ dst₂ (fV a) (fV b)
  | .nil => .nil
  | .cons e p => hsrc e ▸ .cons (fE e) (hdst e ▸ mapWalk fV fE hsrc hdst p)

/-- **Re-scale (`a = 0`)** preserves `HasCollarNetwork` by pruning vertices/edges that only reach
sink `i`, leaving `snks i` as an isolated sink on `S¹ × {N.b}`. -/
theorem HasCollarNetwork.colRescale_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : HasCollarNetwork M) (i : Fin n) :
    HasCollarNetwork (colRescale M i 0) := by
  classical
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, hmat⟩ := hM
  let LiveV : N.V → Prop := fun v ↦
    N.IsSource v ∨ N.IsSink v ∨ ∃ j : Fin n, j ≠ i ∧ Nonempty (DirectedWalk N.src N.dst v (snks j))
  let LiveE : N.E → Prop := fun e ↦ N.dst e ≠ snks i ∧ LiveV (N.dst e)
  have hlive_src : ∀ e : N.E, LiveE e → LiveV (N.src e) := by
    intro e ⟨hne_i, hdst⟩
    rcases hdst with hds | hdt | ⟨j, hji, ⟨p⟩⟩
    · exact False.elim (N.boundary_in (N.dst e) hds e rfl)
    · obtain ⟨j, hj⟩ := hsnk_surj (N.dst e) hdt
      have hji : j ≠ i := fun h ↦ hne_i (hj ▸ congrArg snks h)
      exact Or.inr (Or.inr ⟨j, hji, ⟨hj ▸ .cons e .nil⟩⟩)
    · exact Or.inr (Or.inr ⟨j, hji, ⟨.cons e p⟩⟩)
  let N' : CylindricalNetwork :=
    { V := {v : N.V // LiveV v}
      E := {e : N.E // LiveE e}
      src := fun e ↦ ⟨N.src e.1, hlive_src e.1 e.2⟩
      dst := fun e ↦ ⟨N.dst e.1, e.2.2⟩
      weight := fun e ↦ N.weight e.1
      a := N.a
      b := N.b
      hab := N.hab
      embedV := ⟨fun v ↦ N.embedV v.1, N.embedV.injective.comp Subtype.val_injective⟩
      embedE := fun e ↦ N.embedE e.1
      embedE_zero := fun e ↦ N.embedE_zero e.1
      embedE_one := fun e ↦ N.embedE_one e.1
      embedE_interior := fun e t ht0 ht1 ⟨v, hv⟩ ↦ N.embedE_interior e.1 t ht0 ht1 ⟨v.1, hv⟩
      embedE_disjoint := fun hne ↦
        N.embedE_disjoint (fun h ↦ hne (Subtype.ext h))
      embedE_strictMono := fun e s₁ s₂ hlt ↦ N.embedE_strictMono e.1 s₁ s₂ hlt
      boundary_in := fun v hv e he ↦ N.boundary_in v.1 hv e.1 (congrArg Subtype.val he)
      boundary_out := fun v hv e he ↦ N.boundary_out v.1 hv e.1 (congrArg Subtype.val he)
      interior_in := fun v hva hvb ↦ by
        change N.a < ((N.embedV v.1).2 : ℝ) at hva
        change ((N.embedV v.1).2 : ℝ) < N.b at hvb
        obtain ⟨e, he⟩ := N.interior_in v.1 hva hvb
        have hne_i : N.dst e ≠ snks i := by
          intro h
          have hs : ((N.embedV (snks i)).2 : ℝ) = N.b := hsnk i
          rw [← h, he] at hs
          linarith
        exact ⟨⟨e, hne_i, he ▸ v.2⟩, Subtype.ext he⟩
      interior_out := fun v hva hvb ↦ by
        change N.a < ((N.embedV v.1).2 : ℝ) at hva
        change ((N.embedV v.1).2 : ℝ) < N.b at hvb
        rcases v.2 with hvs | hvt | ⟨j, hji, ⟨p⟩⟩
        · change ((N.embedV v.1).2 : ℝ) = N.a at hvs; linarith
        · change ((N.embedV v.1).2 : ℝ) = N.b at hvt; linarith
        · generalize hv1_eq : v.1 = u1 at p
          generalize hsnk_eq : snks j = w at p
          cases p with
          | nil =>
              rw [hv1_eq, ← hsnk_eq] at hvb
              have hs : ((N.embedV (snks j)).2 : ℝ) = N.b := hsnk j
              linarith
          | cons e q =>
              subst hsnk_eq
              have hne_i : N.dst e ≠ snks i := by
                intro h
                rw [h] at q
                generalize hsrc_eq2 : snks i = u2 at q
                generalize hsnk_eq2 : snks j = w2 at q
                cases q with
                | nil => exact hji (snks.injective (hsnk_eq2.trans hsrc_eq2.symm))
                | cons e' _ => exact N.boundary_out (snks i) (hsnk i) e' hsrc_eq2.symm
              exact ⟨⟨e, hne_i, Or.inr (Or.inr ⟨j, hji, ⟨q⟩⟩)⟩, Subtype.ext hv1_eq.symm⟩
      acyclic := fun v p ↦ by
        have h := N.acyclic v.1
          (mapWalk (src₁ := fun e : {e : N.E // LiveE e} ↦ ⟨N.src e.1, hlive_src e.1 e.2⟩)
            (dst₁ := fun e : {e : N.E // LiveE e} ↦ ⟨N.dst e.1, e.2.2⟩)
            (src₂ := N.src) (dst₂ := N.dst)
            Subtype.val Subtype.val (fun _ ↦ rfl) (fun _ ↦ rfl) p)
        cases p with
        | nil => rfl
        | cons e q => nomatch h }
  let srcs' : Fin m ↪ N'.V :=
    ⟨fun r ↦ ⟨srcs r, Or.inl (hsrc r)⟩, fun r₁ r₂ h ↦ srcs.injective (congrArg Subtype.val h)⟩
  let snks' : Fin n ↪ N'.V :=
    ⟨fun j ↦ ⟨snks j, Or.inr (Or.inl (hsnk j))⟩,
      fun j₁ j₂ h ↦ snks.injective (congrArg Subtype.val h)⟩
  have hno_to_i : ∀ (L : ℕ) (u : N'.V), u ≠ snks' i →
      N'.walkWeightSumOfLen L u (snks' i) = 0 := by
    intro L
    induction L with
    | zero =>
        intro u hu
        rw [CylindricalNetwork.walkWeightSumOfLen_zero]
        exact ite_eq_right hu
    | succ L ih =>
        intro u _
        rw [CylindricalNetwork.walkWeightSumOfLen_succ]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hdst_ne : N'.dst e ≠ snks' i := fun h ↦ e.2.1 (congrArg Subtype.val h)
        rw [ih (N'.dst e) hdst_ne, mul_zero]
  have hwalk_j : ∀ (j : Fin n), j ≠ i → ∀ (L : ℕ) (u : N'.V),
      N'.walkWeightSumOfLen L u (snks' j) = N.walkWeightSumOfLen L u.1 (snks j) := by
    intro j hji L
    induction L with
    | zero =>
        intro u
        rw [CylindricalNetwork.walkWeightSumOfLen_zero, CylindricalNetwork.walkWeightSumOfLen_zero]
        exact ite_congr
          (propext ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
    | succ L ih =>
        intro u
        rw [CylindricalNetwork.walkWeightSumOfLen_succ, CylindricalNetwork.walkWeightSumOfLen_succ]
        rw [Finset.sum_filter, Finset.sum_filter]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun e : N.E ↦ LiveE e))]
        · rw [Finset.sum_subtype (p := fun e : N.E ↦ LiveE e)
            (Finset.univ.filter fun e : N.E ↦ LiveE e)
            (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
            (fun e ↦ if N.src e = u.1 then
              (N.weight e : ℝ) * N.walkWeightSumOfLen L (N.dst e) (snks j) else 0)]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hs : N.src e.1 = u.1
          · have hs' : N'.src e = u := Subtype.ext hs
            rw [ite_eq_left hs', ite_eq_left hs]
            change (N.weight e.1 : ℝ) * N.walkWeightSumOfLen L (N.dst e.1) (snks j) =
              (N.weight e.1 : ℝ) * N'.walkWeightSumOfLen L (N'.dst e) (snks' j)
            rw [ih]
          · have hs' : N'.src e ≠ u := fun h ↦ hs (congrArg Subtype.val h)
            rw [ite_eq_right hs', ite_eq_right hs]
        · intro e _ hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          by_cases hs : N.src e = u.1
          · rw [ite_eq_left hs]
            have h0 : N.walkWeightSumOfLen L (N.dst e) (snks j) = 0 := by
              by_contra hne
              obtain ⟨q⟩ := exists_walk_of_walkWeightSumOfLen_ne_zero N L (N.dst e) (snks j) hne
              apply hnot
              refine ⟨?_, Or.inr (Or.inr ⟨j, hji, ⟨q⟩⟩)⟩
              intro hdst_i
              rw [hdst_i] at q
              generalize hsrc_eq3 : snks i = u3 at q
              generalize hsnk_eq3 : snks j = w3 at q
              cases q with
              | nil => exact hji (snks.injective (hsnk_eq3.trans hsrc_eq3.symm))
              | cons e' _ => exact N.boundary_out (snks i) (hsnk i) e' hsrc_eq3.symm
            rw [h0, mul_zero]
          · exact ite_eq_right hs
  refine ⟨N', srcs', snks', θ_src, θ_snk, fun r ↦ hsrc r, fun j ↦ hsnk j, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨r, hr⟩ := hsrc_surj v.1 hv
    exact ⟨r, Subtype.ext hr⟩
  · intro v hv
    obtain ⟨j, hj⟩ := hsnk_surj v.1 hv
    exact ⟨j, Subtype.ext hj⟩
  · intro i₁ i₂ hlt; exact hinc_s i₁ i₂ hlt
  · intro j₁ j₂ hlt; exact hinc_t j₁ j₂ hlt
  · ext r j
    rw [colRescale_apply, hmat]
    simp only [CylindricalNetwork.boundaryMatrix_apply, CylindricalNetwork.boundaryMeasurement_def]
    have hcard_le : Fintype.card N'.V ≤ Fintype.card N.V := Fintype.card_subtype_le _
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcard_le
    by_cases hji : j = i
    · subst hji
      simp only [ite_true, zero_mul]
      symm
      refine Finset.sum_eq_zero fun L _ ↦ ?_
      apply hno_to_i L (srcs' r)
      intro heq
      have h1 : ((N.embedV (srcs r)).2 : ℝ) = N.a := hsrc r
      have h2 : ((N.embedV (snks j)).2 : ℝ) = N.b := hsnk j
      have h3 : srcs r = snks j := congrArg Subtype.val heq
      rw [h3] at h1
      linarith [N.hab]
    · simp only [hji, ite_false]
      rw [hd, Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range d,
          N.walkWeightSumOfLen (Fintype.card N'.V + x) (srcs r) (snks j) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        change N.walkWeightSumOfLen (Fintype.card N'.V + x) (srcs' r).1 (snks j) = 0
        rw [← hwalk_j j hji]
        exact walkWeightSumOfLen_eq_zero_of_card_le N' (Nat.le_add_right _ _) _ _
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      exact (hwalk_j j hji L (srcs' r)).symm

/-- **Re-scale (`0 ≤ a`)** preserves `HasCollarNetwork`. -/
theorem HasCollarNetwork.colRescale {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : HasCollarNetwork M) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) :
    HasCollarNetwork (colRescale M i a) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact hM.colRescale_zero i
  · exact hM.colRescale_pos i ha_pos

/-- **Proposition 3.5 (constructive direction)**: Every matrix
`M` constructed from `I_m` via Join, Double, Cyclic Shift, and Re-scale (`0 ≤ a`, including
`a = 0`) is the boundary measurement matrix of an explicit cylindrical network. -/
theorem isBoundaryMeasurementMatrix_of_isConstructibleFrom_one {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ}
    (hcons : IsConstructibleFrom M (1 : Matrix (Fin m) (Fin m) ℝ)) :
    IsBoundaryMeasurementMatrix M := by
  have hcollar : ∀ {n₁ n₂ : ℕ} {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ},
      IsConstructibleFrom B A → HasCollarNetwork A → HasCollarNetwork B := by
    intro n₁ n₂ A B hAB hA
    induction hAB with
    | refl => exact hA
    | step hstep _ ih =>
        apply ih
        cases hstep with
        | join M' i => exact hA.colJoin i
        | double M' i => exact hA.colDouble i
        | shift M' => exact hA.shift
        | rescale M' i ha => exact hA.colRescale i ha
  exact (hcollar hcons (hasPositiveCollarNetwork_one m)).toIsBoundaryMeasurementMatrix

/-- Corollary of `isBoundaryMeasurementMatrix_of_isConstructibleFrom_one` for positive
constructibility (`0 < a`). -/
theorem isBoundaryMeasurementMatrix_of_isPosConstructibleFrom_one {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ}
    (hcons : IsPosConstructibleFrom M (1 : Matrix (Fin m) (Fin m) ℝ)) :
    IsBoundaryMeasurementMatrix M :=
  isBoundaryMeasurementMatrix_of_isConstructibleFrom_one hcons.toIsConstructibleFrom

end ZeroColumnNetworks

section RepresentationInvariance

theorem strictMono_perm_eq_id {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : StrictMono π) :
    ∀ x : Fin n, π x = x := by
  have hle : ∀ (v : ℕ) (x : Fin n), x.val = v → x ≤ π x := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
        intro x hxv
        by_contra hlt
        push Not at hlt
        have hy := ih (π x).val (by subst hxv; exact hlt) (π x) rfl
        have hlt2 : π (π x) < π x := hπ hlt
        exact absurd (hy.trans_lt hlt2) (lt_irrefl _)
  have hsymm : StrictMono π.symm := by
    intro a b hab
    by_contra hge
    push Not at hge
    have hab' := hπ.monotone hge
    rw [π.apply_symm_apply, π.apply_symm_apply] at hab'
    exact absurd (hab.trans_le hab') (lt_irrefl _)
  have hle_symm : ∀ (v : ℕ) (x : Fin n), x.val = v → x ≤ π.symm x := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
        intro x hxv
        by_contra hlt
        push Not at hlt
        have hy := ih (π.symm x).val (by subst hxv; exact hlt) (π.symm x) rfl
        have hlt2 : π.symm (π.symm x) < π.symm x := hsymm hlt
        exact absurd (hy.trans_lt hlt2) (lt_irrefl _)
  intro x
  have h1 : x ≤ π x := hle x.val x rfl
  have h2 : π x ≤ x := by
    simpa only [π.symm_apply_apply] using hle_symm (π x).val (π x) rfl
  exact le_antisymm h2 h1

private theorem finRotate_pow_val {k : ℕ} (t : ℕ) (j : Fin (k + 1)) :
    ((finRotate (k + 1) ^ t) j).val = (j.val + t) % (k + 1) := by
  induction t generalizing j with
  | zero =>
      change j.val = (j.val + 0) % (k + 1)
      simp [Nat.mod_eq_of_lt j.isLt]
  | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply]
      rcases k with _ | k'
      · simp [Nat.mod_one]
      · rw [Fin.val_add, ih j]
        have h1 : (1 : Fin (k' + 2)).val = 1 := rfl
        rw [h1, Nat.mod_add_mod, Nat.add_assoc]

/-- Any permutation `σ` that strictly orders `Complex.arg (Circle.exp (ψ (σ ·)))` for a strictly
increasing real tuple `ψ` of total span `< 2π` is a power of `finRotate k`. -/
theorem exists_finRotate_pow_of_lift_lt_two_pi {k : ℕ} (ψ : Fin k → ℝ)
    (hmono : ∀ i₁ i₂ : Fin k, i₁ < i₂ → ψ i₁ < ψ i₂)
    (hspan : ∀ i j : Fin k, ψ j < ψ i + 2 * Real.pi)
    (σ : Equiv.Perm (Fin k))
    (harg : ∀ i₁ i₂ : Fin k, i₁ < i₂ →
      Complex.arg ((Circle.exp (ψ (σ i₁)) : Circle) : ℂ) <
        Complex.arg ((Circle.exp (ψ (σ i₂)) : Circle) : ℂ)) :
    ∃ t : ℕ, σ = finRotate k ^ t := by
  rcases k with _ | k
  · exact ⟨0, Subsingleton.elim _ _⟩
  · let α₀ : ℝ := Complex.arg ((Circle.exp (ψ 0) : Circle) : ℂ)
    have hα₀_gt : -Real.pi < α₀ := Complex.neg_pi_lt_arg _
    have hα₀_le : α₀ ≤ Real.pi := Complex.arg_le_pi _
    have hexp₀ : Circle.exp α₀ = Circle.exp (ψ 0) := Circle.exp_arg _
    have hexp_shift : ∀ i : Fin (k + 1),
        Circle.exp (α₀ + (ψ i - ψ 0)) = Circle.exp (ψ i) := by
      intro i
      have hsub : ψ i - ψ 0 = -(ψ 0) + ψ i := by ring
      rw [Circle.exp_add, hexp₀, hsub, Circle.exp_add, ← mul_assoc, ← Circle.exp_add,
        add_neg_cancel, Circle.exp_zero, one_mul]
    have hδ_nonneg : ∀ i : Fin (k + 1), 0 ≤ ψ i - ψ 0 := by
      intro i
      rcases eq_or_lt_of_le (Fin.zero_le i) with h0 | hpos
      · rw [← h0]; linarith
      · linarith [hmono 0 i hpos]
    have hδ_lt : ∀ i : Fin (k + 1), ψ i - ψ 0 < 2 * Real.pi := by
      intro i; linarith [hspan 0 i]
    let f : Fin (k + 1) → ℝ := fun i ↦ Complex.arg ((Circle.exp (ψ i) : Circle) : ℂ)
    have hf_le : ∀ i : Fin (k + 1), α₀ + (ψ i - ψ 0) ≤ Real.pi →
        f i = α₀ + (ψ i - ψ 0) := by
      intro i hle
      change Complex.arg ((Circle.exp (ψ i) : Circle) : ℂ) = α₀ + (ψ i - ψ 0)
      rw [← hexp_shift i]
      exact Circle.arg_exp (by linarith [hδ_nonneg i]) hle
    have hf_gt : ∀ i : Fin (k + 1), Real.pi < α₀ + (ψ i - ψ 0) →
        f i = α₀ + (ψ i - ψ 0) - 2 * Real.pi := by
      intro i hgt
      change Complex.arg ((Circle.exp (ψ i) : Circle) : ℂ) = α₀ + (ψ i - ψ 0) - 2 * Real.pi
      have hexp2 : Circle.exp (α₀ + (ψ i - ψ 0) - 2 * Real.pi) = Circle.exp (ψ i) := by
        have h2pi : Circle.exp (-(2 * Real.pi)) = 1 := by ext; simp
        rw [sub_eq_add_neg, Circle.exp_add, h2pi, mul_one, hexp_shift i]
      rw [← hexp2]
      exact Circle.arg_exp (by linarith) (by linarith [hδ_lt i])
    by_cases hall : ∀ i : Fin (k + 1), α₀ + (ψ i - ψ 0) ≤ Real.pi
    · refine ⟨0, ?_⟩
      have hf_mono : StrictMono f := by
        intro i₁ i₂ hlt
        rw [hf_le i₁ (hall i₁), hf_le i₂ (hall i₂)]
        linarith [hmono i₁ i₂ hlt]
      have hσ_mono : StrictMono (f ∘ σ) := fun i₁ i₂ hlt ↦ harg i₁ i₂ hlt
      have hπ : StrictMono σ := fun i₁ i₂ hlt ↦ hf_mono.lt_iff_lt.mp (hσ_mono hlt)
      ext x
      rw [pow_zero, Equiv.Perm.coe_one, id_eq, strictMono_perm_eq_id σ hπ x]
    · push Not at hall
      let bad : Finset (Fin (k + 1)) :=
        Finset.univ.filter fun i : Fin (k + 1) ↦ Real.pi < α₀ + (ψ i - ψ 0)
      have hbad_ne : bad.Nonempty := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let r₀ : Fin (k + 1) := bad.min' hbad_ne
      have hr₀_mem : Real.pi < α₀ + (ψ r₀ - ψ 0) :=
        (Finset.mem_filter.mp (Finset.min'_mem bad hbad_ne)).2
      have hr₀_pos : 0 < r₀.val := by
        by_contra h0
        have hr0 : r₀ = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
        rw [hr0] at hr₀_mem
        linarith
      have hiff_le : ∀ i : Fin (k + 1), α₀ + (ψ i - ψ 0) ≤ Real.pi ↔ i.val < r₀.val := by
        intro i
        constructor
        · intro hle
          by_contra hge
          have hle_fin : r₀ ≤ i := Fin.le_def.mpr (by omega)
          rcases eq_or_lt_of_le hle_fin with rfl | hlt
          · linarith
          · linarith [hmono r₀ i hlt]
        · intro hlt
          by_contra hgt
          push Not at hgt
          have hmem : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
          have hmin : r₀ ≤ i := Finset.min'_le bad i hmem
          exact absurd (Fin.le_def.mp hmin) (by omega)
      let τ : Equiv.Perm (Fin (k + 1)) := finRotate (k + 1) ^ r₀.val
      have hτ_val_lt : ∀ j : Fin (k + 1), j.val < k + 1 - r₀.val →
          (τ j).val = j.val + r₀.val := by
        intro j hj
        dsimp [τ]
        rw [finRotate_pow_val, Nat.mod_eq_of_lt (by omega)]
      have hτ_val_ge : ∀ j : Fin (k + 1), k + 1 - r₀.val ≤ j.val →
          (τ j).val = j.val + r₀.val - (k + 1) := by
        intro j hj
        dsimp [τ]
        rw [finRotate_pow_val]
        have hsum : j.val + r₀.val = (k + 1) + (j.val + r₀.val - (k + 1)) := by
          have := r₀.isLt; omega
        conv_lhs => rw [hsum]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := j.isLt; have := r₀.isLt; omega)]
      have hτ_mono : StrictMono (f ∘ τ) := by
        intro j₁ j₂ hlt
        have hjlt : j₁.val < j₂.val := hlt
        by_cases h1 : j₁.val < k + 1 - r₀.val
        · have hv1 := hτ_val_lt j₁ h1
          have hgt1 : Real.pi < α₀ + (ψ (τ j₁) - ψ 0) := by
            by_contra hle1
            push Not at hle1
            have := (hiff_le (τ j₁)).mp hle1
            omega
          by_cases h2 : j₂.val < k + 1 - r₀.val
          · have hv2 := hτ_val_lt j₂ h2
            have hgt2 : Real.pi < α₀ + (ψ (τ j₂) - ψ 0) := by
              by_contra hle2
              push Not at hle2
              have := (hiff_le (τ j₂)).mp hle2
              omega
            dsimp [Function.comp]
            rw [hf_gt (τ j₁) hgt1, hf_gt (τ j₂) hgt2]
            have hτ12 : τ j₁ < τ j₂ := Fin.lt_def.mpr (by omega)
            linarith [hmono (τ j₁) (τ j₂) hτ12]
          · have h2' : k + 1 - r₀.val ≤ j₂.val := by omega
            have hv2 := hτ_val_ge j₂ h2'
            have hle2 : α₀ + (ψ (τ j₂) - ψ 0) ≤ Real.pi :=
              (hiff_le (τ j₂)).mpr (by have := j₂.isLt; omega)
            dsimp [Function.comp]
            rw [hf_gt (τ j₁) hgt1, hf_le (τ j₂) hle2]
            linarith [hδ_lt (τ j₁), hδ_nonneg (τ j₂)]
        · have h1' : k + 1 - r₀.val ≤ j₁.val := by omega
          have h2' : k + 1 - r₀.val ≤ j₂.val := by omega
          have hv1 := hτ_val_ge j₁ h1'
          have hv2 := hτ_val_ge j₂ h2'
          have hle1 : α₀ + (ψ (τ j₁) - ψ 0) ≤ Real.pi :=
            (hiff_le (τ j₁)).mpr (by have := j₁.isLt; omega)
          have hle2 : α₀ + (ψ (τ j₂) - ψ 0) ≤ Real.pi :=
            (hiff_le (τ j₂)).mpr (by have := j₂.isLt; omega)
          dsimp [Function.comp]
          rw [hf_le (τ j₁) hle1, hf_le (τ j₂) hle2]
          have hτ12 : τ j₁ < τ j₂ := Fin.lt_def.mpr (by omega)
          linarith [hmono (τ j₁) (τ j₂) hτ12]
      have hσ_mono : StrictMono (f ∘ σ) := fun i₁ i₂ hlt ↦ harg i₁ i₂ hlt
      let π : Equiv.Perm (Fin (k + 1)) := τ.trans σ.symm
      have hπ_mono : StrictMono π := by
        intro a b hab
        have hfab : (f ∘ σ) (π a) < (f ∘ σ) (π b) := by
          simp only [π, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
          exact hτ_mono hab
        exact hσ_mono.lt_iff_lt.mp hfab
      refine ⟨r₀.val, Equiv.ext fun x ↦ ?_⟩
      have hx := congrArg σ (strictMono_perm_eq_id π hπ_mono x)
      simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply] at hx
      exact hx.symm

/-- Two strictly increasing `Complex.arg` orderings of the same `k`-tuple on `Circle` differ by a
power of `finRotate k`. -/
theorem exists_finRotate_pow_of_strictMono_arg {k : ℕ} (z : Fin k → Circle) (θ₁ θ₂ : ℝ)
    (h₁ : ∀ i₁ i₂ : Fin k, i₁ < i₂ →
      Complex.arg ((Circle.exp (-θ₁) * z i₁ : Circle) : ℂ) <
        Complex.arg ((Circle.exp (-θ₁) * z i₂ : Circle) : ℂ))
    (σ : Equiv.Perm (Fin k))
    (h₂ : ∀ i₁ i₂ : Fin k, i₁ < i₂ →
      Complex.arg ((Circle.exp (-θ₂) * z (σ i₁) : Circle) : ℂ) <
        Complex.arg ((Circle.exp (-θ₂) * z (σ i₂) : Circle) : ℂ)) :
    ∃ t : ℕ, σ = finRotate k ^ t := by
  let α : Fin k → ℝ := fun i ↦ Complex.arg ((Circle.exp (-θ₁) * z i : Circle) : ℂ)
  let ψ : Fin k → ℝ := fun i ↦ θ₁ - θ₂ + α i
  have hexp_ψ : ∀ i : Fin k, Circle.exp (ψ i) = Circle.exp (-θ₂) * z i := by
    intro i
    have hexp_α : Circle.exp (α i) = Circle.exp (-θ₁) * z i := Circle.exp_arg _
    have hsplit : ψ i = -θ₂ + (θ₁ + α i) := by dsimp [ψ]; ring
    rw [hsplit, Circle.exp_add, Circle.exp_add, hexp_α, ← mul_assoc (Circle.exp θ₁),
      ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
  refine exists_finRotate_pow_of_lift_lt_two_pi ψ (fun i₁ i₂ hlt ↦ ?_) (fun i j ↦ ?_) σ
    (fun i₁ i₂ hlt ↦ ?_)
  · dsimp [ψ]; linarith [h₁ i₁ i₂ hlt]
  · dsimp [ψ]
    linarith [Complex.neg_pi_lt_arg ((Circle.exp (-θ₁) * z i : Circle) : ℂ),
      Complex.arg_le_pi ((Circle.exp (-θ₁) * z j : Circle) : ℂ)]
  · rw [hexp_ψ (σ i₁), hexp_ψ (σ i₂)]
    exact h₂ i₁ i₂ hlt

/-- Row reindexing preserves `PosColOpStep`. -/
theorem PosColOpStep.submatrix_row {k m n₁ n₂ : ℕ} (f : Fin k → Fin m)
    {M₁ : Matrix (Fin m) (Fin n₁) ℝ} {M₂ : Matrix (Fin m) (Fin n₂) ℝ}
    (h : PosColOpStep M₁ M₂) :
    PosColOpStep (M₁.submatrix f id) (M₂.submatrix f id) := by
  match n₁, n₂, M₁, M₂, h with
  | _, _, _, _, .join M i =>
      have heq : (colJoin M i).submatrix f id = colJoin (M.submatrix f id) i := by
        ext r j; simp only [Matrix.submatrix_apply, id_eq, colJoin_apply]
      rw [heq]; exact PosColOpStep.join _ i
  | _, _, _, _, .double M i =>
      have heq : (colDouble M i).submatrix f id = colDouble (M.submatrix f id) i := by
        ext r j; simp only [Matrix.submatrix_apply, id_eq, colDouble_apply]
      rw [heq]; exact PosColOpStep.double _ i
  | _, _, _, _, .shift M =>
      exact PosColOpStep.shift (M.submatrix f id)
  | _, _, _, _, @PosColOpStep.rescale _ _ M i a ha =>
      have heq : (colRescale M i a).submatrix f id = colRescale (M.submatrix f id) i a := by
        ext r j; simp only [Matrix.submatrix_apply, id_eq, colRescale_apply]
      rw [heq]; exact PosColOpStep.rescale _ i ha

/-- Row reindexing preserves `IsPosConstructibleFrom`. -/
theorem IsPosConstructibleFrom.submatrix_row {k m n₁ n₂ : ℕ} (f : Fin k → Fin m)
    {M : Matrix (Fin m) (Fin n₂) ℝ} {M' : Matrix (Fin m) (Fin n₁) ℝ}
    (h : IsPosConstructibleFrom M M') :
    IsPosConstructibleFrom (M.submatrix f id) (M'.submatrix f id) := by
  induction h with
  | refl M => exact IsPosConstructibleFrom.refl _
  | step h₁₂ _ ih => exact IsPosConstructibleFrom.step (h₁₂.submatrix_row f) ih

/-- Iterated right cyclic shifts belong to `IsPosConstructibleFrom`. -/
theorem isPosConstructibleFrom_colShift_iterate {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    IsPosConstructibleFrom (colShift^[k] M) M := by
  induction k with
  | zero => exact IsPosConstructibleFrom.refl M
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (PosColOpStep.shift _).toIsPosConstructibleFrom.trans ih

/-- Left cyclic shift belongs to `IsPosConstructibleFrom`. -/
theorem isPosConstructibleFrom_colShiftLeft {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsPosConstructibleFrom (colShiftLeft M) M := by
  rw [colShiftLeft_eq_colShift_iterate]
  exact isPosConstructibleFrom_colShift_iterate (n - 1) M

/-- Reversing column order preserves `IsPosConstructibleFrom`. -/
theorem IsPosConstructibleFrom.submatrix_revPerm {m n₁ n₂ : ℕ}
    {M : Matrix (Fin m) (Fin n₂) ℝ} {M' : Matrix (Fin m) (Fin n₁) ℝ}
    (h : IsPosConstructibleFrom M M') :
    IsPosConstructibleFrom (M.submatrix id Fin.revPerm) (M'.submatrix id Fin.revPerm) := by
  induction h with
  | refl => exact IsPosConstructibleFrom.refl _
  | step h₁₂ _ ih =>
      refine ih.trans ?_
      cases h₁₂ with
      | join M₁ i =>
          rw [colJoin_submatrix_revPerm]
          exact (PosColOpStep.join _ _).toIsPosConstructibleFrom
      | double M₁ i =>
          rw [colDouble_submatrix_revPerm]
          exact (PosColOpStep.double _ _).toIsPosConstructibleFrom
      | shift M₁ =>
          rw [colShift_submatrix_revPerm]
          exact isPosConstructibleFrom_colShiftLeft _
      | rescale M₁ i ha =>
          rw [colRescale_submatrix_revPerm]
          exact (PosColOpStep.rescale _ _ ha).toIsPosConstructibleFrom

/-- Simultaneous row and column reversal preserves positive constructibility from `I_m`. -/
theorem IsPosConstructibleFrom.submatrix_revPerm_revPerm_one {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ}
    (h : IsPosConstructibleFrom M (1 : Matrix (Fin m) (Fin m) ℝ)) :
    IsPosConstructibleFrom (M.submatrix Fin.revPerm Fin.revPerm)
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have h1 : ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.revPerm).submatrix Fin.revPerm id =
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext r j; simp [Matrix.one_apply, Fin.rev_inj]
  have h2 := h.submatrix_revPerm.submatrix_row Fin.revPerm
  rwa [h1] at h2

/-- Simultaneous row and column reversal preserves constructibility from `I_m`. -/
theorem IsConstructibleFrom.submatrix_revPerm_revPerm_one {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ}
    (h : IsConstructibleFrom M (1 : Matrix (Fin m) (Fin m) ℝ)) :
    IsConstructibleFrom (M.submatrix Fin.revPerm Fin.revPerm)
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let R : Matrix (Fin m) (Fin m) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.revPerm id
  have hR1 : R * ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.revPerm) =
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext r j
    simp [R, Matrix.mul_apply, Matrix.one_apply, Fin.rev_inj]
  have hRM : R * (M.submatrix id Fin.revPerm) = M.submatrix Fin.revPerm Fin.revPerm := by
    ext r j
    simp [R, Matrix.mul_apply, Matrix.one_apply]
  have hmul := h.submatrix_revPerm.mul_left R
  rwa [hR1, hRM] at hmul

/-- Iterated cyclic row rotation preserves constructibility from `I_m`. -/
theorem isConstructibleFrom_one_submatrix_finRotate_pow {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (t : ℕ)
    (h : IsConstructibleFrom M (1 : Matrix (Fin m) (Fin m) ℝ)) :
    IsConstructibleFrom (M.submatrix (finRotate m ^ t) id) (1 : Matrix (Fin m) (Fin m) ℝ) := by
  induction t generalizing M with
  | zero =>
      simpa [pow_zero] using h
  | succ t ih =>
      let C : Matrix (Fin m) (Fin m) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix (finRotate m) id
      have hCM : C * M = M.submatrix (finRotate m) id := by
        ext r j; simp [C, Matrix.mul_apply, Matrix.one_apply]
      have hC1 : C * (1 : Matrix (Fin m) (Fin m) ℝ) = colShift (1 : Matrix (Fin m) (Fin m) ℝ) := by
        ext r j
        rw [Matrix.mul_one]
        simp only [C, Matrix.submatrix_apply, id_eq, colShift_apply, Matrix.one_apply]
        by_cases h : finRotate m r = j
        · subst h
          have hsymm : r = (finRotate m).symm (finRotate m r) :=
            ((finRotate m).symm_apply_apply r).symm
          rw [ite_eq_left rfl, ite_eq_left hsymm]
        · have h' : r ≠ (finRotate m).symm j :=
            fun hr ↦ h (by rw [hr, (finRotate m).apply_symm_apply])
          rw [ite_eq_right h, ite_eq_right h']
      have hstep : IsConstructibleFrom (M.submatrix (finRotate m) id)
          (1 : Matrix (Fin m) (Fin m) ℝ) := by
        have hmul := h.mul_left C
        rw [hCM, hC1] at hmul
        exact hmul.trans (ColOpStep.shift _).toIsConstructibleFrom
      have hpow : M.submatrix (finRotate m ^ (t + 1)) id =
          (M.submatrix (finRotate m) id).submatrix (finRotate m ^ t) id := by
        ext r j
        simp [pow_succ']
      rw [hpow]
      exact ih hstep

private theorem exists_perm_of_same_range {α : Type*} {k : ℕ}
    (f g : Fin k ↪ α) (hrange : ∀ x : α, x ∈ Set.range g → x ∈ Set.range f) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, g i = f (σ i) := by
  have hex : ∀ i : Fin k, ∃ j : Fin k, f j = g i := fun i ↦ hrange (g i) ⟨i, rfl⟩
  let σFun : Fin k → Fin k := fun i ↦ (hex i).choose
  have hσ_eq : ∀ i : Fin k, f (σFun i) = g i := fun i ↦ (hex i).choose_spec
  have hσ_inj : Function.Injective σFun := fun i₁ i₂ h ↦
    g.injective ((hσ_eq i₁).symm.trans ((congrArg f h).trans (hσ_eq i₂)))
  exact ⟨Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj),
    fun i ↦ (hσ_eq i).symm⟩

/-- **Remark 3.8 (full representation invariance for `I_m`)**: Given any
cylindrical network `N` and any two coherent boundary orderings `(srcs, snks)` and `(srcs', snks')`
enumerating all sources and sinks of `N` (allowing arbitrary cyclic rotations of both sources and
sinks as well as simultaneous orientation reversal of both boundary circles), the resulting
boundary measurement matrices `M` and `M'` satisfy
`IsConstructibleFrom M' I_m ↔ IsConstructibleFrom M I_m`. -/
theorem rem_representation_invariance_identity {m n : ℕ} (N : CylindricalNetwork)
    (srcs srcs' : Fin m ↪ N.V) (snks snks' : Fin n ↪ N.V)
    (hsrc : ∀ i : Fin m, N.IsSource (srcs i))
    (hsnk : ∀ j : Fin n, N.IsSink (snks j))
    (hsrc_surj : ∀ v : N.V, N.IsSource v → v ∈ Set.range srcs)
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks)
    (hcoh : N.IsCoherentBoundaryOrder srcs snks)
    (hsrc' : ∀ i : Fin m, N.IsSource (srcs' i))
    (hsnk' : ∀ j : Fin n, N.IsSink (snks' j))
    (hsrc'_surj : ∀ v : N.V, N.IsSource v → v ∈ Set.range srcs')
    (hsnk'_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks')
    (hcoh' : N.IsCoherentBoundaryOrder srcs' snks') :
    IsConstructibleFrom (N.boundaryMatrix srcs' snks') (1 : Matrix (Fin m) (Fin m) ℝ) ↔
      IsConstructibleFrom (N.boundaryMatrix srcs snks) (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have dir : ∀ (s₁ s₂ : Fin m ↪ N.V) (t₁ t₂ : Fin n ↪ N.V),
      (∀ v, v ∈ Set.range s₂ → v ∈ Set.range s₁) →
      (∀ v, v ∈ Set.range t₂ → v ∈ Set.range t₁) →
      N.IsCoherentBoundaryOrder s₁ t₁ →
      N.IsCoherentBoundaryOrder s₂ t₂ →
      IsConstructibleFrom (N.boundaryMatrix s₁ t₁) (1 : Matrix (Fin m) (Fin m) ℝ) →
        IsConstructibleFrom (N.boundaryMatrix s₂ t₂) (1 : Matrix (Fin m) (Fin m) ℝ) := by
    intro s₁ s₂ t₁ t₂ hrs hrt hc₁ hc₂ hM₁
    have pos_step : ∀ (a₁ a₂ : Fin m ↪ N.V) (b₁ b₂ : Fin n ↪ N.V) (θs₁ θt₁ θs₂ θt₂ : ℝ),
        (∀ v, v ∈ Set.range a₂ → v ∈ Set.range a₁) →
        (∀ v, v ∈ Set.range b₂ → v ∈ Set.range b₁) →
        (∀ i₁ i₂ : Fin m, i₁ < i₂ →
          Complex.arg ((Circle.exp (-θs₁) * (N.embedV (a₁ i₁)).1 : Circle) : ℂ) <
            Complex.arg ((Circle.exp (-θs₁) * (N.embedV (a₁ i₂)).1 : Circle) : ℂ)) →
        (∀ j₁ j₂ : Fin n, j₁ < j₂ →
          Complex.arg ((Circle.exp (-θt₁) * (N.embedV (b₁ j₁)).1 : Circle) : ℂ) <
            Complex.arg ((Circle.exp (-θt₁) * (N.embedV (b₁ j₂)).1 : Circle) : ℂ)) →
        (∀ i₁ i₂ : Fin m, i₁ < i₂ →
          Complex.arg ((Circle.exp (-θs₂) * (N.embedV (a₂ i₁)).1 : Circle) : ℂ) <
            Complex.arg ((Circle.exp (-θs₂) * (N.embedV (a₂ i₂)).1 : Circle) : ℂ)) →
        (∀ j₁ j₂ : Fin n, j₁ < j₂ →
          Complex.arg ((Circle.exp (-θt₂) * (N.embedV (b₂ j₁)).1 : Circle) : ℂ) <
            Complex.arg ((Circle.exp (-θt₂) * (N.embedV (b₂ j₂)).1 : Circle) : ℂ)) →
        IsConstructibleFrom (N.boundaryMatrix a₁ b₁) (1 : Matrix (Fin m) (Fin m) ℝ) →
          IsConstructibleFrom (N.boundaryMatrix a₂ b₂) (1 : Matrix (Fin m) (Fin m) ℝ) := by
      intro a₁ a₂ b₁ b₂ θs₁ θt₁ θs₂ θt₂ ha_rng hb_rng hs₁ ht₁ hs₂ ht₂ hA
      obtain ⟨σs, hσs⟩ := exists_perm_of_same_range a₁ a₂ ha_rng
      obtain ⟨σt, hσt⟩ := exists_perm_of_same_range b₁ b₂ hb_rng
      obtain ⟨ks, hks⟩ := exists_finRotate_pow_of_strictMono_arg
        (fun i ↦ (N.embedV (a₁ i)).1) θs₁ θs₂ hs₁ σs
        (fun i₁ i₂ hlt ↦ by simpa only [← hσs] using hs₂ i₁ i₂ hlt)
      obtain ⟨kt, hkt⟩ := exists_finRotate_pow_of_strictMono_arg
        (fun j ↦ (N.embedV (b₁ j)).1) θt₁ θt₂ ht₁ σt
        (fun j₁ j₂ hlt ↦ by simpa only [← hσt] using ht₂ j₁ j₂ hlt)
      have hrot_s := isConstructibleFrom_one_submatrix_finRotate_pow ks hA
      let a₂' : Fin m ↪ N.V := ((finRotate m ^ ks).toEmbedding).trans a₁
      have hmat_s : (N.boundaryMatrix a₁ b₁).submatrix (finRotate m ^ ks) id =
          N.boundaryMatrix a₂' b₁ := by
        ext r j; rfl
      rw [hmat_s] at hrot_s
      have hrot_t := (cor_cyclic_order_invariance N a₂' b₁ kt
        (1 : Matrix (Fin m) (Fin m) ℝ)).2.mpr hrot_s
      have heq_mat : N.boundaryMatrix a₂ b₂ =
          N.boundaryMatrix a₂' (((finRotate n ^ kt).toEmbedding).trans b₁) := by
        ext r j
        simp only [CylindricalNetwork.boundaryMatrix_apply, hσs, hσt, hks, hkt]
        rfl
      rwa [heq_mat]
    obtain ⟨θs₁, θt₁, h₁ | h₁⟩ := hc₁ <;> obtain ⟨θs₂, θt₂, h₂ | h₂⟩ := hc₂
    · exact pos_step s₁ s₂ t₁ t₂ θs₁ θt₁ θs₂ θt₂ hrs hrt h₁.1 h₁.2 h₂.1 h₂.2 hM₁
    · let s₂r : Fin m ↪ N.V := Fin.revPerm.toEmbedding.trans s₂
      let t₂r : Fin n ↪ N.V := Fin.revPerm.toEmbedding.trans t₂
      have hstep := pos_step s₁ s₂r t₁ t₂r θs₁ θt₁ θs₂ θt₂
        (fun _ ⟨i, hi⟩ ↦ hrs _ ⟨i.rev, hi⟩) (fun _ ⟨j, hj⟩ ↦ hrt _ ⟨j.rev, hj⟩)
        h₁.1 h₁.2
        (fun i₁ i₂ hlt ↦ h₂.1 i₂.rev i₁.rev (Fin.rev_lt_rev.mpr hlt))
        (fun j₁ j₂ hlt ↦ h₂.2 j₂.rev j₁.rev (Fin.rev_lt_rev.mpr hlt)) hM₁
      have hrev := hstep.submatrix_revPerm_revPerm_one
      have heq : (N.boundaryMatrix s₂r t₂r).submatrix Fin.revPerm Fin.revPerm =
          N.boundaryMatrix s₂ t₂ := by
        ext r j; simp [s₂r, t₂r, CylindricalNetwork.boundaryMatrix_apply]
      rwa [heq] at hrev
    · let s₁r : Fin m ↪ N.V := Fin.revPerm.toEmbedding.trans s₁
      let t₁r : Fin n ↪ N.V := Fin.revPerm.toEmbedding.trans t₁
      have hM₁r : IsConstructibleFrom (N.boundaryMatrix s₁r t₁r)
          (1 : Matrix (Fin m) (Fin m) ℝ) := by
        have hrev := hM₁.submatrix_revPerm_revPerm_one
        have heq : (N.boundaryMatrix s₁ t₁).submatrix Fin.revPerm Fin.revPerm =
            N.boundaryMatrix s₁r t₁r := by
          ext r j; rfl
        rwa [heq] at hrev
      exact pos_step s₁r s₂ t₁r t₂ θs₁ θt₁ θs₂ θt₂
        (fun v hv ↦ by obtain ⟨i, rfl⟩ := hrs v hv; exact ⟨i.rev, by simp [s₁r]⟩)
        (fun v hv ↦ by obtain ⟨j, rfl⟩ := hrt v hv; exact ⟨j.rev, by simp [t₁r]⟩)
        (fun i₁ i₂ hlt ↦ h₁.1 i₂.rev i₁.rev (Fin.rev_lt_rev.mpr hlt))
        (fun j₁ j₂ hlt ↦ h₁.2 j₂.rev j₁.rev (Fin.rev_lt_rev.mpr hlt))
        h₂.1 h₂.2 hM₁r
    · let s₁r : Fin m ↪ N.V := Fin.revPerm.toEmbedding.trans s₁
      let t₁r : Fin n ↪ N.V := Fin.revPerm.toEmbedding.trans t₁
      let s₂r : Fin m ↪ N.V := Fin.revPerm.toEmbedding.trans s₂
      let t₂r : Fin n ↪ N.V := Fin.revPerm.toEmbedding.trans t₂
      have hM₁r : IsConstructibleFrom (N.boundaryMatrix s₁r t₁r)
          (1 : Matrix (Fin m) (Fin m) ℝ) := by
        have hrev := hM₁.submatrix_revPerm_revPerm_one
        have heq : (N.boundaryMatrix s₁ t₁).submatrix Fin.revPerm Fin.revPerm =
            N.boundaryMatrix s₁r t₁r := by
          ext r j; rfl
        rwa [heq] at hrev
      have hstep := pos_step s₁r s₂r t₁r t₂r θs₁ θt₁ θs₂ θt₂
        (fun _ ⟨i, hi⟩ ↦ by obtain ⟨k, hk⟩ := hrs _ ⟨i.rev, hi⟩; exact ⟨k.rev, by simp [s₁r, hk]⟩)
        (fun _ ⟨j, hj⟩ ↦ by obtain ⟨k, hk⟩ := hrt _ ⟨j.rev, hj⟩; exact ⟨k.rev, by simp [t₁r, hk]⟩)
        (fun i₁ i₂ hlt ↦ h₁.1 i₂.rev i₁.rev (Fin.rev_lt_rev.mpr hlt))
        (fun j₁ j₂ hlt ↦ h₁.2 j₂.rev j₁.rev (Fin.rev_lt_rev.mpr hlt))
        (fun i₁ i₂ hlt ↦ h₂.1 i₂.rev i₁.rev (Fin.rev_lt_rev.mpr hlt))
        (fun j₁ j₂ hlt ↦ h₂.2 j₂.rev j₁.rev (Fin.rev_lt_rev.mpr hlt)) hM₁r
      have hrev := hstep.submatrix_revPerm_revPerm_one
      have heq : (N.boundaryMatrix s₂r t₂r).submatrix Fin.revPerm Fin.revPerm =
          N.boundaryMatrix s₂ t₂ := by
        ext r j; simp [s₂r, t₂r, CylindricalNetwork.boundaryMatrix_apply]
      rwa [heq] at hrev
  exact ⟨dir srcs' srcs snks' snks
    (fun _ ⟨i, hi⟩ ↦ hi ▸ hsrc'_surj _ (hsrc i))
    (fun _ ⟨j, hj⟩ ↦ hj ▸ hsnk'_surj _ (hsnk j)) hcoh' hcoh,
    dir srcs srcs' snks snks'
    (fun _ ⟨i, hi⟩ ↦ hi ▸ hsrc_surj _ (hsrc' i))
    (fun _ ⟨j, hj⟩ ↦ hj ▸ hsnk_surj _ (hsnk' j)) hcoh hcoh'⟩

/-- **Counterexample to literal Corollary 3.7 (`main.tex`, lines 544–546) when `M'' ≠ I_m`**:
There exists a cylindrical network `N`, two valid coherent boundary representations `(srcs, snks)`
and `(srcs', snks)` of `N` (differing by a cyclic rotation of the two sources on `S¹ × {a}`), and
a `2 × 2` matrix `M'' = !![1, 2; 0, 1]` such that `N.boundaryMatrix srcs snks` is constructible
from `M''` whereas `N.boundaryMatrix srcs' snks` is **not** constructible from `M''`. -/
theorem exists_representation_not_constructibleFrom_general :
    ∃ (N : CylindricalNetwork) (srcs srcs' : Fin 2 ↪ N.V) (snks : Fin 2 ↪ N.V)
      (M'' : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i : Fin 2, N.IsSource (srcs i)) ∧
      (∀ j : Fin 2, N.IsSink (snks j)) ∧
      (∀ v : N.V, N.IsSource v → v ∈ Set.range srcs) ∧
      (∀ v : N.V, N.IsSink v → v ∈ Set.range snks) ∧
      N.IsCoherentBoundaryOrder srcs snks ∧
      (∀ i : Fin 2, N.IsSource (srcs' i)) ∧
      (∀ v : N.V, N.IsSource v → v ∈ Set.range srcs') ∧
      N.IsCoherentBoundaryOrder srcs' snks ∧
      IsConstructibleFrom (N.boundaryMatrix srcs snks) M'' ∧
      ¬ IsConstructibleFrom (N.boundaryMatrix srcs' snks) M'' := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A₁ := colDouble I₂ 0
  let A₂ := colRescale A₁ 1 2
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
  have hA₃ : colJoin A₂ 1 = M₀ := by
    ext r j; fin_cases r <;> fin_cases j <;>
      simp [A₂, A₁, I₂, M₀, colJoin_apply, colRescale_apply, colDouble_apply, Matrix.one_apply]
  have hcol_M₀ : HasCollarNetwork M₀ := by
    rw [← hA₃]
    exact (((hasPositiveCollarNetwork_one 2).colDouble 0).colRescale_pos 1
      (by norm_num)).colJoin 1
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, hmat⟩ := hcol_M₀
  let srcs' : Fin 2 ↪ N.V := (finRotate 2).toEmbedding.trans srcs
  let α₀ := Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs 0)).1 : Circle) : ℂ)
  let α₁ := Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs 1)).1 : Circle) : ℂ)
  have hα_lt : α₀ < α₁ := hinc_s 0 1 (by decide)
  have hα₀_gt : -Real.pi < α₀ := Complex.neg_pi_lt_arg _
  have hα₁_le : α₁ ≤ Real.pi := Complex.arg_le_pi _
  let μ : ℝ := (α₀ + α₁) / 2
  let θ_src' : ℝ := θ_src + μ + Real.pi
  have hcoh' : N.IsCoherentBoundaryOrder srcs' snks := by
    refine ⟨θ_src', θ_snk, Or.inl ⟨fun i₁ i₂ hlt ↦ ?_, hinc_t⟩⟩
    have hi : i₁ = 0 ∧ i₂ = 1 := by
      fin_cases i₁ <;> fin_cases i₂ <;> first | exact ⟨rfl, rfl⟩ | omega
    rcases hi with ⟨rfl, rfl⟩
    have hs'0 : srcs' 0 = srcs 1 := rfl
    have hs'1 : srcs' 1 = srcs 0 := rfl
    rw [hs'0, hs'1]
    have hexp1 : Circle.exp (-θ_src') * (N.embedV (srcs 1)).1 =
        Circle.exp (α₁ - μ - Real.pi) := by
      have hexp_α₁ : Circle.exp α₁ = Circle.exp (-θ_src) * (N.embedV (srcs 1)).1 :=
        Circle.exp_arg _
      have hlin : α₁ - μ - Real.pi = (-μ - Real.pi) + α₁ := by ring
      have hθ : -θ_src' = (-μ - Real.pi) + (-θ_src) := by dsimp [θ_src']; ring
      rw [hlin, Circle.exp_add, hexp_α₁, hθ, Circle.exp_add, mul_assoc]
    have hexp0 : Circle.exp (-θ_src') * (N.embedV (srcs 0)).1 =
        Circle.exp (α₀ - μ + Real.pi) := by
      have hexp_α₀ : Circle.exp α₀ = Circle.exp (-θ_src) * (N.embedV (srcs 0)).1 :=
        Circle.exp_arg _
      have h2pi : Circle.exp (-(2 * Real.pi)) = 1 := by ext; simp
      have hlin : α₀ - μ - Real.pi = (α₀ - μ + Real.pi) + (-(2 * Real.pi)) := by ring
      have hθ : -θ_src' = (-μ - Real.pi) + (-θ_src) := by dsimp [θ_src']; ring
      have hsub : Circle.exp (α₀ - μ - Real.pi) = Circle.exp (α₀ - μ + Real.pi) := by
        rw [hlin, Circle.exp_add, h2pi, mul_one]
      rw [← hsub, show α₀ - μ - Real.pi = (-μ - Real.pi) + α₀ by ring,
        Circle.exp_add, hexp_α₀, hθ, Circle.exp_add, mul_assoc]
    rw [hexp1, hexp0,
      Circle.arg_exp (by dsimp [μ]; linarith) (by dsimp [μ]; linarith),
      Circle.arg_exp (by dsimp [μ]; linarith) (by dsimp [μ]; linarith)]
    linarith
  refine ⟨N, srcs, srcs', snks, M₀, hsrc, hsnk, hsrc_surj, hsnk_surj,
    ⟨θ_src, θ_snk, Or.inl ⟨hinc_s, hinc_t⟩⟩,
    fun i ↦ hsrc (finRotate 2 i),
    fun v hv ↦ by
      obtain ⟨i, rfl⟩ := hsrc_surj v hv
      exact ⟨(finRotate 2).symm i, by simp [srcs']⟩,
    hcoh',
    by rw [← hmat]; exact IsConstructibleFrom.refl M₀,
    ?_⟩
  intro hcons
  have hcone : ∀ {k : ℕ} {B : Matrix (Fin 2) (Fin k) ℝ},
      IsConstructibleFrom B M₀ → ∀ j : Fin k, 0 ≤ B 1 j ∧ 2 * B 1 j ≤ B 0 j := by
    intro k B hB
    have hstep_pres : ∀ {n₁ n₂ : ℕ} {X : Matrix (Fin 2) (Fin n₁) ℝ}
        {Y : Matrix (Fin 2) (Fin n₂) ℝ},
        ColOpStep X Y →
        (∀ j : Fin n₁, 0 ≤ X 1 j ∧ 2 * X 1 j ≤ X 0 j) →
        (∀ j : Fin n₂, 0 ≤ Y 1 j ∧ 2 * Y 1 j ≤ Y 0 j) := by
      intro n₁ n₂ X Y hXY hX j
      cases hXY with
      | join X i =>
          simp only [colJoin_apply]
          split_ifs
          · exact hX _
          · exact ⟨by linarith [(hX ⟨i.val, by omega⟩).1, (hX ⟨i.val + 1, by omega⟩).1],
              by linarith [(hX ⟨i.val, by omega⟩).2, (hX ⟨i.val + 1, by omega⟩).2]⟩
          · exact hX _
      | double X i =>
          simp only [colDouble_apply]
          split_ifs <;> exact hX _
      | shift X =>
          exact hX _
      | rescale X i ha =>
          simp only [colRescale_apply]
          split_ifs with hji
          · subst hji
            exact ⟨mul_nonneg ha (hX j).1, by nlinarith [(hX j).2]⟩
          · exact hX j
    have hinit : ∀ j : Fin 2, 0 ≤ M₀ 1 j ∧ 2 * M₀ 1 j ≤ M₀ 0 j := by
      intro j; fin_cases j <;> simp [M₀]
    have hgen : ∀ {n₁ n₂ : ℕ} {X : Matrix (Fin 2) (Fin n₁) ℝ}
        {Y : Matrix (Fin 2) (Fin n₂) ℝ},
        IsConstructibleFrom Y X →
        (∀ j : Fin n₁, 0 ≤ X 1 j ∧ 2 * X 1 j ≤ X 0 j) →
        (∀ j : Fin n₂, 0 ≤ Y 1 j ∧ 2 * Y 1 j ≤ Y 0 j) := by
      intro n₁ n₂ X Y hYX hX
      induction hYX with
      | refl => exact hX
      | step h₁₂ _ ih => exact ih (hstep_pres h₁₂ hX)
    exact hgen hB hinit
  have hcol1 := (hcone hcons 1).2
  have h01 : N.boundaryMatrix srcs' snks 0 1 = M₀ 1 1 := by
    have h := congrFun (congrFun hmat 1) 1
    simpa [srcs', CylindricalNetwork.boundaryMatrix_apply,
      show finRotate 2 0 = 1 by decide] using h.symm
  have h11 : N.boundaryMatrix srcs' snks 1 1 = M₀ 0 1 := by
    have h := congrFun (congrFun hmat 0) 1
    simpa [srcs', CylindricalNetwork.boundaryMatrix_apply,
      show finRotate 2 1 = 0 by decide] using h.symm
  rw [h01, h11] at hcol1
  norm_num [M₀] at hcol1

end RepresentationInvariance

end Papers.arxiv_2503_19275
