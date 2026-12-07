module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen, Haoyu Song, Young-San Lin, "A
   few good choices", arXiv:2506.22133 (v2), https://arxiv.org/abs/2506.22133. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2506_22133.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

/-!
# Lower Bound for $(t, \alpha)$-Undominated Committees

This module formalizes the lower-bound construction and impossibility theorem of Song, Nguyen, and
Lin, *A few good choices* (`arXiv:2506.22133v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.22133».exists_small_window_of_sum_eq`: cyclic window bound (Claim `cl:pig`)
  showing that any nonnegative assignment on $\mathbb{Z}/(k+1)\mathbb{Z}$ with total sum $k$ has a
  $(t+1)$-term cyclic window summing either to strictly less than $t$, or to $t$ with a positive
  leading entry.
- `Papers.«arxiv-2506.22133».lowerBoundPref`, `prefers_lowerBoundPref_iff`: cyclic lexicographic
  preference profile on $\mathbb{Z}/(k+1)\mathbb{Z} \times \mathbb{Z}/\ell\mathbb{Z}$ and its
  characterization.
- `Papers.«arxiv-2506.22133».exists_candidate_many_tPrefers`: every $k$-candidate committee in the
  cyclic product election is $t$-beaten by an outside candidate for at least $(t + 1)(\ell - 1)$
  voters.
- `Papers.«arxiv-2506.22133».exists_election_no_tAlpha_undominated`,
  `exists_election_no_tAlpha_undominated_le`: main lower bound (Theorem `thm:k-alpha-lower`):
  whenever $\alpha < (t + 1)/(k + 1)$, there is a cyclic product election admitting no
  $(t, \alpha)$-undominated committee of size $k$ (or of size at most $k$).
- `Papers.«arxiv-2506.22133».exists_fintype_election_no_tAlpha_undominated` and
  `Papers.«arxiv-2506.22133».exists_election_tAlpha_undominated_card_ge_ceil`: existential finite
  election and minimum-size ceiling corollaries.

## Source correspondence

- `intro.tex:90-94` (`thm:k-alpha-lower` and the ceiling lower bound on committee size)
- `appendix.tex:241-295` (`app:pf-thm:k-alpha-lower`, Claim `cl:pig`, cyclic product election)

## Proof note

In `appendix.tex:282`, the double-counting step for Claim `cl:pig` writes
$k(t + 1) \ge (t + 1) + k t$, which yields a contradiction only when $k = t$. The claim itself
holds for all $k \in \mathbb{N}$ and $t \ge 1$; we prove it directly via a prefix-sum argument on
$\mathbb{Z}/(k+1)\mathbb{Z}$.
-/

@[expose] public section

namespace Papers.arxiv_2506_22133

/-! ### Cyclic window bound -/

section CyclicWindow

/-- Any function $s : \mathbb{Z}/(k+1)\mathbb{Z} \to \mathbb{N}$ summing to $k$ admits a cyclic
window of length $t + 1$ whose sum is either strictly less than $t$, or equal to $t$ with a
strictly positive right endpoint. -/
theorem exists_small_window_of_sum_eq {k t : ℕ} (ht : 1 ≤ t)
    (s : ZMod (k + 1) → ℕ) (hsum : ∑ x : ZMod (k + 1), s x = k) :
    ∃ x : ZMod (k + 1),
      (∑ i ∈ Finset.range (t + 1), s (x - (i : ZMod (k + 1))) < t) ∨
      (∑ i ∈ Finset.range (t + 1), s (x - (i : ZMod (k + 1))) = t ∧ 0 < s x) := by
  by_contra hnone
  push Not at hnone
  let a : ℕ → ℤ := fun u ↦ (s (u : ZMod (k + 1)) : ℤ) - 1
  let P : ℕ → ℤ := fun m ↦ ∑ u ∈ Finset.range m, a u
  have hblock : ∀ m : ℕ, ∑ r ∈ Finset.range (k + 1), a (m + r) = -1 := by
    intro m
    have hbij : ∑ r ∈ Finset.range (k + 1), a (m + r) =
        ∑ x : ZMod (k + 1), ((s x : ℤ) - 1) := by
      refine Finset.sum_bij (fun r _ ↦ ((m + r : ℕ) : ZMod (k + 1)))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
      · intro r₁ hr₁ r₂ hr₂ heq
        have hr₁' : r₁ < k + 1 := Finset.mem_range.mp hr₁
        have hr₂' : r₂ < k + 1 := Finset.mem_range.mp hr₂
        have hcast : (r₁ : ZMod (k + 1)) = (r₂ : ZMod (k + 1)) := by
          simpa [Nat.cast_add] using heq
        have hval := congrArg ZMod.val hcast
        simpa [ZMod.val_natCast_of_lt hr₁', ZMod.val_natCast_of_lt hr₂'] using hval
      · intro x _
        refine ⟨(x - (m : ZMod (k + 1))).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
    rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
    have hsumZ : ∑ x : ZMod (k + 1), (s x : ℤ) = (k : ℤ) := by
      exact_mod_cast hsum
    rw [hsumZ]
    push_cast
    ring
  have hperiod : ∀ m : ℕ, P (m + (k + 1)) = P m - 1 := by
    intro m
    change ∑ u ∈ Finset.range (m + (k + 1)), a u = (∑ u ∈ Finset.range m, a u) - 1
    rw [Finset.sum_range_add, hblock m]
    ring
  have hmod_div : ∀ q r : ℕ, P (r + q * (k + 1)) = P r - (q : ℤ) := by
    intro q
    induction q with
    | zero =>
      intro r
      simp
    | succ q ih =>
      intro r
      have heq : r + (q + 1) * (k + 1) = (r + q * (k + 1)) + (k + 1) := by ring
      rw [heq, hperiod, ih r]
      push_cast
      ring
  let M : ℤ := (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ P
  have hP_upper : ∀ j : ℕ, P j ≤ M - ((j / (k + 1) : ℕ) : ℤ) := by
    intro j
    have hdecomp : j = j % (k + 1) + j / (k + 1) * (k + 1) := by
      simpa [Nat.mul_comm] using (Nat.mod_add_div j (k + 1)).symm
    have hr : j % (k + 1) ∈ Finset.range (k + 1) :=
      Finset.mem_range.mpr (Nat.mod_lt j (Nat.succ_pos k))
    have hle : P (j % (k + 1)) ≤ M := Finset.le_sup' P hr
    conv_lhs => rw [hdecomp]
    rw [hmod_div]
    linarith
  have hwindow : ∀ j : ℕ,
      P (j + t + 1) - P j =
        ((∑ i ∈ Finset.range (t + 1),
          s (((j + t : ℕ) : ZMod (k + 1)) - (i : ZMod (k + 1))) : ℕ) : ℤ) -
          ((t + 1 : ℕ) : ℤ) := by
    intro j
    have hadd : P (j + (t + 1)) = P j + ∑ u ∈ Finset.range (t + 1), a (j + u) :=
      Finset.sum_range_add a j (t + 1)
    have hsub : P (j + t + 1) - P j = ∑ u ∈ Finset.range (t + 1), a (j + u) := by
      have heq : j + t + 1 = j + (t + 1) := by omega
      rw [heq, hadd]
      ring
    rw [hsub]
    have hsum_eq : ∑ u ∈ Finset.range (t + 1), a (j + u) =
        (∑ u ∈ Finset.range (t + 1), (s ((j + u : ℕ) : ZMod (k + 1)) : ℤ)) -
          ((t + 1 : ℕ) : ℤ) := by
      simp [a, Finset.sum_sub_distrib]
    rw [hsum_eq]
    congr 1
    rw [Nat.cast_sum]
    refine Finset.sum_bij (fun u _ ↦ t - u) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega)
    · intro u₁ hu₁ u₂ hu₂ heq
      have h₁ := Finset.mem_range.mp hu₁
      have h₂ := Finset.mem_range.mp hu₂
      omega
    · intro i hi
      refine ⟨t - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), ?_⟩
      have hi' := Finset.mem_range.mp hi
      omega
    · intro u hu
      have hu' : u ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hcast : ((j + u : ℕ) : ZMod (k + 1)) =
          ((j + t : ℕ) : ZMod (k + 1)) - ((t - u : ℕ) : ZMod (k + 1)) := by
        apply eq_sub_of_add_eq
        rw [← Nat.cast_add]
        congr 1
        omega
      rw [hcast]
  have hstep : ∀ j : ℕ, P j ≤ max (P (j + t)) (P (j + t + 1)) := by
    intro j
    let x : ZMod (k + 1) := ((j + t : ℕ) : ZMod (k + 1))
    let W : ℕ := ∑ i ∈ Finset.range (t + 1), s (x - (i : ZMod (k + 1)))
    obtain ⟨hge, hne⟩ := hnone x
    have hW : P (j + t + 1) - P j = (W : ℤ) - ((t + 1 : ℕ) : ℤ) := hwindow j
    by_cases hsx : s x = 0
    · have hsucc : P (j + t + 1) = P (j + t) - 1 := by
        change ∑ u ∈ Finset.range (j + t + 1), a u = (∑ u ∈ Finset.range (j + t), a u) - 1
        rw [Finset.sum_range_succ]
        have hax : a (j + t) = -1 := by
          change (s x : ℤ) - 1 = -1
          rw [hsx]
          rfl
        rw [hax]
        ring
      have hle : P j ≤ P (j + t) := by
        have hgeZ : (t : ℤ) ≤ (W : ℤ) := Nat.cast_le.mpr hge
        push_cast at hW
        linarith
      exact le_max_of_le_left hle
    · have hspos : 0 < s x := Nat.pos_of_ne_zero hsx
      have hWgt : t + 1 ≤ W := by
        have hWne : W ≠ t := fun hEq ↦ Nat.not_lt.mpr (hne hEq) hspos
        omega
      have hle : P j ≤ P (j + t + 1) := by
        have hgeZ : ((t + 1 : ℕ) : ℤ) ≤ (W : ℤ) := Nat.cast_le.mpr hWgt
        linarith
      exact le_max_of_le_right hle
  let y : ℕ → ℕ := Nat.rec 0 fun _ prev ↦
    if P (prev + t + 1) ≤ P (prev + t) then prev + t else prev + t + 1
  have hy_prop : ∀ m : ℕ, m * t ≤ y m ∧ 0 ≤ P (y m) := by
    intro m
    induction m with
    | zero =>
      simp [y, P]
    | succ m ih =>
      obtain ⟨hym, hPm⟩ := ih
      change (m + 1) * t ≤
          (if P (y m + t + 1) ≤ P (y m + t) then y m + t else y m + t + 1) ∧
        0 ≤ P (if P (y m + t + 1) ≤ P (y m + t) then y m + t else y m + t + 1)
      have hmax := hstep (y m)
      split_ifs with hle
      · refine ⟨by nlinarith, ?_⟩
        rw [max_eq_left hle] at hmax
        linarith
      · refine ⟨by nlinarith, ?_⟩
        rw [max_eq_right (le_of_not_ge hle)] at hmax
        linarith
  let m : ℕ := (M.toNat + 1) * (k + 1)
  obtain ⟨hym, hPm⟩ := hy_prop m
  have hmul_le : (M.toNat + 1) * (k + 1) ≤ y m := by
    have hm_le : m ≤ m * t := Nat.le_mul_of_pos_right m (by omega)
    exact hm_le.trans hym
  have hdiv_ge : M.toNat + 1 ≤ y m / (k + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr hmul_le
  have hupper := hP_upper (y m)
  have hdivZ : ((M.toNat + 1 : ℕ) : ℤ) ≤ ((y m / (k + 1) : ℕ) : ℤ) := Nat.cast_le.mpr hdiv_ge
  rw [Nat.cast_add, Nat.cast_one] at hdivZ
  have hMle : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
  linarith

end CyclicWindow

/-! ### Cyclic product election -/

section CyclicElection

/-- Cyclic lexicographic preference profile on
$\mathbb{Z}/(k+1)\mathbb{Z} \times \mathbb{Z}/\ell\mathbb{Z}$. Voter $(p, q)$ ranks $(x, y)$
strictly above $(x', y')$ iff either $(x - p) \bmod (k + 1) < (x' - p) \bmod (k + 1)$, or
$x = x'$ and $(y - q) \bmod \ell < (y' - q) \bmod \ell$. -/
@[instance_reducible]
def lowerBoundPref (k ℓ : ℕ) [NeZero ℓ] :
    (ZMod (k + 1) × ZMod ℓ) → LinearOrder (ZMod (k + 1) × ZMod ℓ) :=
  fun v ↦ LinearOrder.lift'
    (fun c : ZMod (k + 1) × ZMod ℓ ↦
      toLex (OrderDual.toDual (c.1 - v.1).val, OrderDual.toDual (c.2 - v.2).val))
    (fun c₁ c₂ h ↦ by
      have h1 : (c₁.1 - v.1).val = (c₂.1 - v.1).val := congrArg (fun u ↦ (ofLex u).1) h
      have h2 : (c₁.2 - v.2).val = (c₂.2 - v.2).val := congrArg (fun u ↦ (ofLex u).2) h
      exact Prod.ext
        (sub_left_inj.mp (ZMod.val_injective (k + 1) h1))
        (sub_left_inj.mp (ZMod.val_injective ℓ h2)))

/-- Explicit characterization of strict preference under `lowerBoundPref`. -/
lemma prefers_lowerBoundPref_iff {k ℓ : ℕ} [NeZero ℓ]
    {p x x' : ZMod (k + 1)} {q y y' : ZMod ℓ} :
    prefers (lowerBoundPref k ℓ) (p, q) (x, y) (x', y') ↔
      (x - p).val < (x' - p).val ∨ (x = x' ∧ (y - q).val < (y' - q).val) := by
  rw [prefers_iff]
  change toLex (OrderDual.toDual (x' - p).val, OrderDual.toDual (y' - q).val) <
      toLex (OrderDual.toDual (x - p).val, OrderDual.toDual (y - q).val) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [OrderDual.toDual_lt_toDual, OrderDual.toDual_inj,
    (ZMod.val_injective (k + 1)).eq_iff, sub_left_inj, eq_comm (a := x')]

private lemma val_sub_one_lt {ℓ : ℕ} [NeZero ℓ] {u : ZMod ℓ} (hu : u ≠ 0) :
    (u - 1).val < u.val := by
  have hpos : 0 < u.val := Nat.pos_of_ne_zero (fun h ↦ hu ((ZMod.val_eq_zero u).mp h))
  have hlt : u.val - 1 < ℓ := lt_trans (Nat.sub_lt hpos Nat.one_pos) (ZMod.val_lt u)
  have hcast : u - 1 = ((u.val - 1 : ℕ) : ZMod ℓ) := by
    apply sub_eq_of_eq_add
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast_of_lt hlt]
  omega

private lemma exists_mem_and_pred_notMem {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ))
    (hne : S.Nonempty) (hcard : S.card < ℓ) :
    ∃ y : ZMod ℓ, y ∈ S ∧ y - 1 ∉ S := by
  classical
  obtain ⟨y₁, hy₁⟩ := hne
  have hcard' : S.card < (Finset.univ : Finset (ZMod ℓ)).card := by
    simpa [ZMod.card] using hcard
  obtain ⟨y₂, -, hy₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard'
  have hex : ∃ m : ℕ, y₁ - (m : ZMod ℓ) ∉ S := by
    refine ⟨(y₁ - y₂).val, ?_⟩
    rw [ZMod.natCast_zmod_val, sub_sub_cancel]
    exact hy₂
  let m : ℕ := Nat.find hex
  have hm_spec : y₁ - (m : ZMod ℓ) ∉ S := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro h0
    have : y₁ ∉ S := by simpa [h0] using hm_spec
    exact this hy₁
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hm'_lt : m' < Nat.find hex := by omega
  have hm'_mem : y₁ - (m' : ZMod ℓ) ∈ S := by
    by_contra hnot
    exact Nat.find_min hex hm'_lt hnot
  refine ⟨y₁ - (m' : ZMod ℓ), hm'_mem, ?_⟩
  have hpred : y₁ - (m' : ZMod ℓ) - 1 = y₁ - ((m' + 1 : ℕ) : ZMod ℓ) := by
    rw [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
  rw [hpred]
  have hm'_eq : m' + 1 = m := hm'.symm
  rw [hm'_eq]
  exact hm_spec

private lemma fst_mem_window_of_prefers {k t ℓ : ℕ} [NeZero ℓ] (htk : t ≤ k)
    {x p : ZMod (k + 1)} {q y : ZMod ℓ} {c : ZMod (k + 1) × ZMod ℓ}
    (hp : p ∈ (Finset.range (t + 1)).image (fun i : ℕ ↦ x - (i : ZMod (k + 1))))
    (hpref : prefers (lowerBoundPref k ℓ) (p, q) c (x, y)) :
    c.1 ∈ (Finset.range (t + 1)).image (fun i : ℕ ↦ x - (i : ZMod (k + 1))) := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
  have hr_lt : r < t + 1 := Finset.mem_range.mp hr
  have hr_lt_k : r < k + 1 := lt_of_lt_of_le hr_lt (Nat.succ_le_succ htk)
  have hxp : (x - (x - (r : ZMod (k + 1)))).val = r := by
    rw [sub_sub_cancel, ZMod.val_natCast_of_lt hr_lt_k]
  have hle : (c.1 - (x - (r : ZMod (k + 1)))).val ≤ r := by
    rcases c with ⟨cx, cy⟩
    rw [prefers_lowerBoundPref_iff] at hpref
    rcases hpref with hlt | ⟨rfl, _⟩
    · rw [hxp] at hlt
      exact le_of_lt hlt
    · exact le_of_eq hxp
  refine Finset.mem_image.mpr ⟨r - (c.1 - (x - (r : ZMod (k + 1)))).val,
    Finset.mem_range.mpr (by omega), ?_⟩
  set d : ℕ := (c.1 - (x - (r : ZMod (k + 1)))).val
  have hc1 : c.1 = (x - (r : ZMod (k + 1))) + (d : ZMod (k + 1)) := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have hd_add : ((r - d : ℕ) : ZMod (k + 1)) + (d : ZMod (k + 1)) = (r : ZMod (k + 1)) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hle]
  rw [hc1]
  apply eq_of_sub_eq_zero
  calc
    x - ((r - d : ℕ) : ZMod (k + 1)) - (x - (r : ZMod (k + 1)) + (d : ZMod (k + 1)))
        = (r : ZMod (k + 1)) - (((r - d : ℕ) : ZMod (k + 1)) + (d : ZMod (k + 1))) := by ring
    _ = 0 := by rw [hd_add, sub_self]

/-- In the cyclic product election on
$\mathbb{Z}/(k+1)\mathbb{Z} \times \mathbb{Z}/\ell\mathbb{Z}$ with $1 \le t \le k < \ell$, every
committee of size $k$ is $t$-beaten by some outside candidate for at least $(t + 1)(\ell - 1)$
voters. -/
theorem exists_candidate_many_tPrefers {k t ℓ : ℕ} [NeZero ℓ]
    (ht : 1 ≤ t) (htk : t ≤ k) (hkl : k < ℓ)
    (C : Finset (ZMod (k + 1) × ZMod ℓ)) (hC : C.card = k) :
    ∃ a : ZMod (k + 1) × ZMod ℓ, a ∉ C ∧
      (t + 1) * (ℓ - 1) ≤
        Set.ncard {v : ZMod (k + 1) × ZMod ℓ |
          TPrefersCandidate (lowerBoundPref k ℓ) t v a C} := by
  classical
  let s : ZMod (k + 1) → ℕ := fun x ↦ (C.filter fun c ↦ c.1 = x).card
  have hsum : ∑ x : ZMod (k + 1), s x = k := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (s := C) (t := (Finset.univ : Finset (ZMod (k + 1))))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [s, hC] using hfib.symm
  obtain ⟨x, hx⟩ := exists_small_window_of_sum_eq ht s hsum
  let R : Finset (ZMod (k + 1)) :=
    (Finset.range (t + 1)).image (fun i : ℕ ↦ x - (i : ZMod (k + 1)))
  have hinj : Set.InjOn (fun i : ℕ ↦ x - (i : ZMod (k + 1))) (Finset.range (t + 1)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' : i₁ < k + 1 := lt_of_lt_of_le (Finset.mem_range.mp hi₁) (Nat.succ_le_succ htk)
    have hi₂' : i₂ < k + 1 := lt_of_lt_of_le (Finset.mem_range.mp hi₂) (Nat.succ_le_succ htk)
    have hcast : (i₁ : ZMod (k + 1)) = (i₂ : ZMod (k + 1)) := sub_right_inj.mp heq
    have hval := congrArg ZMod.val hcast
    simpa [ZMod.val_natCast_of_lt hi₁', ZMod.val_natCast_of_lt hi₂'] using hval
  have hR_card : R.card = t + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  let CR : Finset (ZMod (k + 1) × ZMod ℓ) := C.filter fun c ↦ c.1 ∈ R
  have hCR_card : CR.card = ∑ i ∈ Finset.range (t + 1), s (x - (i : ZMod (k + 1))) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := CR) (t := R)
      (fun c hc ↦ (Finset.mem_filter.mp hc).2)
    have hsumR : ∑ r ∈ R, (CR.filter fun c ↦ c.1 = r).card = ∑ r ∈ R, s r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      congr 1
      ext c
      simp only [CR, Finset.mem_filter]
      exact ⟨fun ⟨⟨hcC, _⟩, hcr⟩ ↦ ⟨hcC, hcr⟩, fun ⟨hcC, hcr⟩ ↦ ⟨⟨hcC, hcr ▸ hr⟩, hcr⟩⟩
    rw [hfib, hsumR, Finset.sum_image (by simpa using hinj)]
  let Sx : Finset (ZMod ℓ) := (C.filter fun c ↦ c.1 = x).image Prod.snd
  have hSx_mem : ∀ y : ZMod ℓ, y ∈ Sx ↔ (x, y) ∈ C := by
    intro y
    simp only [Sx, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨cx, cy⟩, ⟨hcC, hcx⟩, rfl⟩
      dsimp only at hcx ⊢
      rwa [← hcx]
    · intro hxy
      exact ⟨(x, y), ⟨hxy, rfl⟩, rfl⟩
  have hSx_card_lt : Sx.card < ℓ := by
    have h1 : Sx.card ≤ (C.filter fun c ↦ c.1 = x).card := Finset.card_image_le
    have h2 : (C.filter fun c ↦ c.1 = x).card ≤ C.card := Finset.card_filter_le _ _
    omega
  rcases hx with hlt | ⟨heq, hsx_pos⟩
  · have hSx_card_univ : Sx.card < (Finset.univ : Finset (ZMod ℓ)).card := by
      simpa [ZMod.card] using hSx_card_lt
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hSx_card_univ
    refine ⟨(x, y), fun hmem ↦ hy ((hSx_mem y).mpr hmem), ?_⟩
    have hsub_voters : ((R ×ˢ (Finset.univ : Finset (ZMod ℓ)) : Finset _) :
        Set (ZMod (k + 1) × ZMod ℓ)) ⊆
        {v | TPrefersCandidate (lowerBoundPref k ℓ) t v (x, y) C} := by
      rintro ⟨p, q⟩ hv
      have hp : p ∈ R := (Finset.mem_product.mp hv).1
      rw [Set.mem_ofPred_eq, tPrefersCandidate_iff]
      have hsubC : {c : ZMod (k + 1) × ZMod ℓ |
          c ∈ C ∧ prefers (lowerBoundPref k ℓ) (p, q) c (x, y)} ⊆ (CR : Set _) := by
        intro c ⟨hcC, hpref⟩
        exact Finset.mem_filter.mpr ⟨hcC, fst_mem_window_of_prefers htk hp hpref⟩
      calc
        Set.ncard {c : ZMod (k + 1) × ZMod ℓ |
            c ∈ C ∧ prefers (lowerBoundPref k ℓ) (p, q) c (x, y)}
            ≤ Set.ncard (CR : Set _) := Set.ncard_le_ncard hsubC CR.finite_toSet
        _ = CR.card := Set.ncard_coe_finset CR
        _ < t := hCR_card ▸ hlt
    have hcard_prod : (t + 1) * (ℓ - 1) ≤ (R ×ˢ (Finset.univ : Finset (ZMod ℓ))).card := by
      rw [Finset.card_product, hR_card, Finset.card_univ, ZMod.card]
      exact Nat.mul_le_mul_left (t + 1) (Nat.sub_le ℓ 1)
    calc
      (t + 1) * (ℓ - 1) ≤ (R ×ˢ (Finset.univ : Finset (ZMod ℓ))).card := hcard_prod
      _ = Set.ncard ((R ×ˢ (Finset.univ : Finset (ZMod ℓ)) : Finset _) :
            Set (ZMod (k + 1) × ZMod ℓ)) := (Set.ncard_coe_finset _).symm
      _ ≤ Set.ncard {v | TPrefersCandidate (lowerBoundPref k ℓ) t v (x, y) C} :=
            Set.ncard_le_ncard hsub_voters (Set.toFinite _)
  · have hSx_ne : Sx.Nonempty := by
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hsx_pos
      exact ⟨c.2, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
    obtain ⟨y₀, hy₀_mem, hy₀_pred⟩ := exists_mem_and_pred_notMem Sx hSx_ne hSx_card_lt
    have hc₀_mem : (x, y₀) ∈ C := (hSx_mem y₀).mp hy₀_mem
    have ha_notMem : (x, y₀ - 1) ∉ C := fun hmem ↦ hy₀_pred ((hSx_mem (y₀ - 1)).mpr hmem)
    have hxR : x ∈ R := by
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos t), ?_⟩
      simp
    have hc₀_CR : (x, y₀) ∈ CR := Finset.mem_filter.mpr ⟨hc₀_mem, hxR⟩
    refine ⟨(x, y₀ - 1), ha_notMem, ?_⟩
    let Q : Finset (ZMod ℓ) := Finset.univ.erase y₀
    have hQ_card : Q.card = ℓ - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ, ZMod.card]
    have hsub_voters : ((R ×ˢ Q : Finset _) : Set (ZMod (k + 1) × ZMod ℓ)) ⊆
        {v | TPrefersCandidate (lowerBoundPref k ℓ) t v (x, y₀ - 1) C} := by
      rintro ⟨p, q⟩ hv
      have hp : p ∈ R := (Finset.mem_product.mp hv).1
      have hq : q ≠ y₀ := (Finset.mem_erase.mp (Finset.mem_product.mp hv).2).1
      rw [Set.mem_ofPred_eq, tPrefersCandidate_iff]
      have hnot_pref : ¬ prefers (lowerBoundPref k ℓ) (p, q) (x, y₀) (x, y₀ - 1) := by
        rw [prefers_lowerBoundPref_iff]
        have hu_ne : y₀ - q ≠ 0 := sub_ne_zero.mpr hq.symm
        have hlt_val : (y₀ - 1 - q).val < (y₀ - q).val := by
          have hsub_eq : y₀ - 1 - q = (y₀ - q) - 1 := by ring
          rw [hsub_eq]
          exact val_sub_one_lt hu_ne
        rintro (habs | ⟨_, hlt'⟩)
        · exact lt_irrefl _ habs
        · exact not_lt_of_gt hlt_val hlt'
      have hsubC : {c : ZMod (k + 1) × ZMod ℓ |
          c ∈ C ∧ prefers (lowerBoundPref k ℓ) (p, q) c (x, y₀ - 1)} ⊆
          ((CR.erase (x, y₀) : Finset _) : Set _) := by
        intro c ⟨hcC, hpref⟩
        refine Finset.mem_erase.mpr ⟨?_,
          Finset.mem_filter.mpr ⟨hcC, fst_mem_window_of_prefers htk hp hpref⟩⟩
        intro hceq
        exact hnot_pref (hceq ▸ hpref)
      have herase_card : (CR.erase (x, y₀)).card = t - 1 := by
        rw [Finset.card_erase_of_mem hc₀_CR, hCR_card, heq]
      calc
        Set.ncard {c : ZMod (k + 1) × ZMod ℓ |
            c ∈ C ∧ prefers (lowerBoundPref k ℓ) (p, q) c (x, y₀ - 1)}
            ≤ Set.ncard ((CR.erase (x, y₀) : Finset _) : Set _) :=
              Set.ncard_le_ncard hsubC (CR.erase _).finite_toSet
        _ = (CR.erase (x, y₀)).card := Set.ncard_coe_finset _
        _ = t - 1 := herase_card
        _ < t := by omega
    calc
      (t + 1) * (ℓ - 1) = (R ×ˢ Q).card := by rw [Finset.card_product, hR_card, hQ_card]
      _ = Set.ncard ((R ×ˢ Q : Finset _) : Set (ZMod (k + 1) × ZMod ℓ)) :=
            (Set.ncard_coe_finset _).symm
      _ ≤ Set.ncard {v | TPrefersCandidate (lowerBoundPref k ℓ) t v (x, y₀ - 1) C} :=
            Set.ncard_le_ncard hsub_voters (Set.toFinite _)

end CyclicElection

/-! ### Main lower bound theorem and corollaries -/

section LowerBoundTheorem

/-- If $\alpha < (t + 1)/(k + 1)$ and $t \ge 1$, there exists a cyclic product election on
$\mathbb{Z}/(k+1)\mathbb{Z} \times \mathbb{Z}/\ell\mathbb{Z}$ admitting no
$(t, \alpha)$-undominated committee of size $k$. -/
theorem exists_election_no_tAlpha_undominated {t k : ℕ} {α : ℝ}
    (ht : 1 ≤ t) (hα : α < ((t : ℝ) + 1) / ((k : ℝ) + 1)) :
    ∃ (ℓ : ℕ) (_ : NeZero ℓ),
      ∀ C : Finset (ZMod (k + 1) × ZMod ℓ), C.card = k →
        ¬ IsTAlphaUndominated (lowerBoundPref k ℓ) t α C := by
  by_cases htk : t ≤ k
  · have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hα_mul : α * ((k : ℝ) + 1) < (t : ℝ) + 1 := (lt_div_iff₀ hk1_pos).mp hα
    let δ : ℝ := ((t : ℝ) + 1) - α * ((k : ℝ) + 1)
    have hδ_pos : 0 < δ := sub_pos.mpr hα_mul
    obtain ⟨N, hN⟩ := exists_nat_gt (((t : ℝ) + 1) / δ)
    let ℓ : ℕ := max (k + 1) N
    have hkl : k < ℓ := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
    have hℓ_ne : NeZero ℓ := ⟨by omega⟩
    refine ⟨ℓ, hℓ_ne, fun C hC hU ↦ ?_⟩
    obtain ⟨a, ha_notMem, hncard⟩ := exists_candidate_many_tPrefers ht htk hkl C hC
    have hU_bound := (isTAlphaUndominated_iff_real.mp hU).2 a ha_notMem
    have hcardV : (Fintype.card (ZMod (k + 1) × ZMod ℓ) : ℝ) = ((k : ℝ) + 1) * (ℓ : ℝ) := by
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      push_cast
      ring
    have hncardR : ((t : ℝ) + 1) * ((ℓ : ℝ) - 1) ≤
        (Set.ncard {v : ZMod (k + 1) × ZMod ℓ |
          TPrefersCandidate (lowerBoundPref k ℓ) t v a C} : ℝ) := by
      have hcast : (((t + 1) * (ℓ - 1) : ℕ) : ℝ) ≤
          (Set.ncard {v : ZMod (k + 1) × ZMod ℓ |
            TPrefersCandidate (lowerBoundPref k ℓ) t v a C} : ℝ) := Nat.cast_le.mpr hncard
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega),
        Nat.cast_one] at hcast
      exact hcast
    have hN_le : (N : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hstrict : (t : ℝ) + 1 < (ℓ : ℝ) * δ := by
      have hlt : ((t : ℝ) + 1) / δ < (ℓ : ℝ) := lt_of_lt_of_le hN hN_le
      exact (div_lt_iff₀ hδ_pos).mp hlt
    have hcontra : α * (((k : ℝ) + 1) * (ℓ : ℝ)) < ((t : ℝ) + 1) * ((ℓ : ℝ) - 1) := by
      dsimp only [δ] at hstrict
      linarith
    rw [hcardV] at hU_bound
    linarith
  · refine ⟨1, inferInstance, fun C hC hU ↦ ?_⟩
    have hle : t ≤ C.card := (isTAlphaUndominated_iff_real.mp hU).1
    omega

/-- In the same cyclic product election, no committee of size at most $k$ is
$(t, \alpha)$-undominated. -/
theorem exists_election_no_tAlpha_undominated_le {t k : ℕ} {α : ℝ}
    (ht : 1 ≤ t) (hα : α < ((t : ℝ) + 1) / ((k : ℝ) + 1)) :
    ∃ (ℓ : ℕ) (_ : NeZero ℓ),
      ∀ C : Finset (ZMod (k + 1) × ZMod ℓ), C.card ≤ k →
        ¬ IsTAlphaUndominated (lowerBoundPref k ℓ) t α C := by
  obtain ⟨ℓ, hℓ, hno⟩ := exists_election_no_tAlpha_undominated ht hα
  refine ⟨ℓ, hℓ, fun C hC hU ↦ ?_⟩
  have hk_le : k ≤ Fintype.card (ZMod (k + 1) × ZMod ℓ) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
    nlinarith
  obtain ⟨C', hsub, hC'⟩ := exists_superset_card_eq hC hk_le
  exact hno C' hC' (hU.mono hsub)

/-- Existential finite-election formulation of the lower bound: if $\alpha < (t + 1)/(k + 1)$ and
$t \ge 1$, there exists a finite nonempty election admitting no $(t, \alpha)$-undominated
committee of size $k$. -/
theorem exists_fintype_election_no_tAlpha_undominated.{u, v} {t k : ℕ} {α : ℝ}
    (ht : 1 ≤ t) (hα : α < ((t : ℝ) + 1) / ((k : ℝ) + 1)) :
    ∃ (V : Type u) (A : Type v) (_ : Fintype V) (_ : Fintype A) (_ : Nonempty V) (_ : Nonempty A)
      (pref : V → LinearOrder A),
      ∀ C : Finset A, C.card = k → ¬ IsTAlphaUndominated pref t α C := by
  classical
  obtain ⟨ℓ, hℓ, hno⟩ := exists_election_no_tAlpha_undominated ht hα
  let pref' : ULift.{u} (ZMod (k + 1) × ZMod ℓ) →
      LinearOrder (ULift.{v} (ZMod (k + 1) × ZMod ℓ)) :=
    fun v ↦
      let _ : LinearOrder (ZMod (k + 1) × ZMod ℓ) := lowerBoundPref k ℓ v.down
      LinearOrder.lift' ULift.down ULift.down_injective
  refine ⟨ULift.{u} (ZMod (k + 1) × ZMod ℓ), ULift.{v} (ZMod (k + 1) × ZMod ℓ),
    inferInstance, inferInstance, ⟨ULift.up (0, 0)⟩, ⟨ULift.up (0, 0)⟩, pref', ?_⟩
  intro C hC hU
  let C₀ : Finset (ZMod (k + 1) × ZMod ℓ) := C.image ULift.down
  have hC₀ : C₀.card = k := by
    rw [Finset.card_image_of_injective C ULift.down_injective, hC]
  apply hno C₀ hC₀
  rw [isTAlphaUndominated_iff_real] at hU ⊢
  refine ⟨by simpa [C₀, hC₀, hC] using hU.1, fun a ha ↦ ?_⟩
  have ha' : ULift.up a ∉ C :=
    fun hmem ↦ ha (Finset.mem_image.mpr ⟨ULift.up a, hmem, rfl⟩)
  have hle := hU.2 (ULift.up a) ha'
  have hcardV : Fintype.card (ULift.{u} (ZMod (k + 1) × ZMod ℓ)) =
      Fintype.card (ZMod (k + 1) × ZMod ℓ) := Fintype.card_ulift _
  have himg : ULift.up '' {v | TPrefersCandidate (lowerBoundPref k ℓ) t v a C₀} =
      {v : ULift.{u} (ZMod (k + 1) × ZMod ℓ) | TPrefersCandidate pref' t v (ULift.up a) C} := by
    ext v
    rcases v with ⟨v⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, ULift.up.injEq, exists_eq_right,
      tPrefersCandidate_iff]
    have himgC : ULift.down ''
        {c : ULift.{v} _ | c ∈ C ∧ prefers pref' (ULift.up v) c (ULift.up a)} =
        {c | c ∈ C₀ ∧ prefers (lowerBoundPref k ℓ) v c a} := by
      ext c
      simp only [Set.mem_image, Set.mem_ofPred_eq, C₀, Finset.mem_image]
      constructor
      · rintro ⟨⟨c'⟩, ⟨hc'C, hpref⟩, rfl⟩
        exact ⟨⟨⟨c'⟩, hc'C, rfl⟩, hpref⟩
      · rintro ⟨⟨⟨c'⟩, hc'C, rfl⟩, hpref⟩
        exact ⟨⟨c'⟩, ⟨hc'C, hpref⟩, rfl⟩
    rw [← himgC, Set.ncard_image_of_injective _ ULift.down_injective]
  have hncard : Set.ncard {v | TPrefersCandidate (lowerBoundPref k ℓ) t v a C₀} =
      Set.ncard {v | TPrefersCandidate pref' t v (ULift.up a) C} := by
    rw [← himg, Set.ncard_image_of_injective _ ULift.up_injective]
  rw [hncard, ← hcardV]
  exact hle

/-- For any $t \ge 1$ and $\alpha \in (0, 1]$, there exists a cyclic product election in which
every $(t, \alpha)$-undominated committee has cardinality at least
$\lceil (t + 1)/\alpha - 1 \rceil$. -/
theorem exists_election_tAlpha_undominated_card_ge_ceil {t : ℕ} {α : ℝ}
    (ht : 1 ≤ t) (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ∃ (k ℓ : ℕ) (_ : NeZero ℓ),
      ∀ C : Finset (ZMod (k + 1) × ZMod ℓ),
        IsTAlphaUndominated (lowerBoundPref k ℓ) t α C →
          Nat.ceil (((t : ℝ) + 1) / α - 1) ≤ C.card := by
  set m : ℕ := Nat.ceil (((t : ℝ) + 1) / α - 1)
  have hm_pos : 1 ≤ m := by
    have hge : (1 : ℝ) ≤ ((t : ℝ) + 1) / α - 1 := by
      have htR : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
      have hdiv : (t : ℝ) + 1 ≤ ((t : ℝ) + 1) / α := by
        rw [le_div_iff₀ hα_pos]
        nlinarith
      linarith
    exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hle0 : ((t : ℝ) + 1) / α - 1 ≤ 0 := by
        have := Nat.le_ceil (((t : ℝ) + 1) / α - 1)
        simpa [m, h0] using this
      linarith
  let k : ℕ := m - 1
  have hk_lt : (k : ℝ) < ((t : ℝ) + 1) / α - 1 := by
    have hk_lt_m : k < m := Nat.sub_lt hm_pos Nat.one_pos
    exact Nat.lt_ceil.mp hk_lt_m
  have hα_lt : α < ((t : ℝ) + 1) / ((k : ℝ) + 1) := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ hk1_pos]
    have hlt_div : (k : ℝ) + 1 < ((t : ℝ) + 1) / α := by linarith
    have := (lt_div_iff₀ hα_pos).mp hlt_div
    linarith
  obtain ⟨ℓ, hℓ, hno⟩ := exists_election_no_tAlpha_undominated_le ht hα_lt
  refine ⟨k, ℓ, hℓ, fun C hU ↦ ?_⟩
  by_contra hlt
  have hle : C.card ≤ k := by omega
  exact hno C hle hU

end LowerBoundTheorem

end Papers.arxiv_2506_22133
