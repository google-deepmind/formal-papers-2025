module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Compression and
   complexity for sumset sizes in additive number theory", arXiv:2505.20998 (v2),
   https://arxiv.org/abs/2505.20998v2, DOI: https://doi.org/10.1016/j.jnt.2025.09.025. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetCompression.Threshold
public import PaperLib.Combinatorics.Additive.SumsetSizes
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Section 3 Lattice Reduction via Base-`g` Freiman Isomorphism (`arXiv:2505.20998v2`)

Formalization of Section 3 of Melvyn B. Nathanson, *Compression and complexity for sumset sizes
in additive number theory* (`arXiv:2505.20998v2`, `Compression_of_sumsets.tex`, lines 687–795):
the tuple-sum characterization of Freiman `h`-isomorphisms, the `ℓ∞` norm on `Fin n → ℝ`, the
explicit base-`g` Freiman `h`-isomorphism from any finite lattice subset `A ⊆ Fin n → ℤ` into
`ℤ`, the dimension-collapse theorem
`Finset.sumsetSizeSet (Fin n → ℤ) h k = Finset.sumsetSizeSet ℤ h k` for all `1 ≤ n`
(`compression:theorem:LatticePoints`), and the `n = 0` sharpness witness.

## Main declarations

* `Papers.arxiv_2505_20998.isAddFreimanIso_card_nsmul_iff_fin_sum`: tuple-sum characterization
  and `#(h • A) = #(h • B)` invariance.
* `Papers.arxiv_2505_20998.norm_fin_real_eq_sup`: the `ℓ∞` norm on `Fin n → ℝ`.
* `Papers.arxiv_2505_20998.isAddFreimanIso_sum_mul_pow_of_lt`: base-`g` Freiman `h`-isomorphism
  on `Fin n → ℕ`.
* `Papers.arxiv_2505_20998.isAddFreimanIso_sum_mul_pow_pi_int`: base-`g` Freiman `h`-isomorphism
  from any finite subset of `Fin n → ℤ` (translated into `ℕ₀ⁿ`) into `ℤ`.
* `Papers.arxiv_2505_20998.sumsetSizeSet_pi_int_eq_int_of_pos`: dimension collapse
  `Finset.sumsetSizeSet (Fin n → ℤ) h k = Finset.sumsetSizeSet ℤ h k` for `1 ≤ n`.
* `Papers.arxiv_2505_20998.sumsetSizeSet_pi_zero_ne_int_sharpness`: `n = 0` sharpness witness.

## Source correspondence

* `Compression_of_sumsets.tex`:
  - Section 3 (lines 687–702): `isAddFreimanIso_card_nsmul_iff_fin_sum`.
  - Line 708: `norm_fin_real_eq_sup`.
  - `\label{compression:theorem:LatticePoints}` (lines 714–795):
    `isAddFreimanIso_sum_mul_pow_of_lt`, `isAddFreimanIso_sum_mul_pow_pi_int`,
    `sumsetSizeSet_pi_int_eq_int_of_pos`, `sumsetSizeSet_pi_zero_ne_int_sharpness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_20998

open Finset
open scoped Pointwise

section LatticeFreiman

/-- A map `f` between finite subsets `A` and `B` of additive commutative monoids is a Freiman
`h`-isomorphism if and only if it is bijective from `A` onto `B` and preserves equality of `h`-term
sums; in particular, it preserves `#(h • A) = #(h • B)`. -/
theorem isAddFreimanIso_card_nsmul_iff_fin_sum {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    [DecidableEq X] [DecidableEq Y] {h : ℕ} {A : Finset X} {B : Finset Y} {f : X → Y} :
    (IsAddFreimanIso h (A : Set X) (B : Set Y) f ↔
      Set.BijOn f (A : Set X) (B : Set Y) ∧
        ∀ a b : Fin h → X, (∀ i, a i ∈ A) → (∀ i, b i ∈ A) →
          (∑ i : Fin h, a i = ∑ i : Fin h, b i ↔
            ∑ i : Fin h, f (a i) = ∑ i : Fin h, f (b i))) ∧
    (IsAddFreimanIso h (A : Set X) (B : Set Y) f → #(h • A) = #(h • B)) := by
  refine ⟨?_, fun hf ↦ hf.card_nsmul_eq⟩
  rw [IsAddFreimanIso.iff_fin_sum_eq]
  exact and_congr_right fun _ ↦ forall₄_congr fun _ _ _ _ ↦ iff_comm

/-- The `ℓ∞` norm on `Fin n → ℝ` equals the real coercion of the supremum of coordinatewise
`nnnorm`s. -/
theorem norm_fin_real_eq_sup {n : ℕ} (x : Fin n → ℝ) :
    ‖x‖ = ((Finset.univ.sup fun j : Fin n ↦ ‖x j‖₊ : NNReal) : ℝ) :=
  Pi.norm_def x

/-- Base-`g` evaluation on `Fin n → ℕ` is a Freiman `h`-isomorphism when `h * v j < g`. -/
theorem isAddFreimanIso_sum_mul_pow_of_lt {n g h : ℕ} (hh : 1 ≤ h) (hg : 0 < g)
    {A : Finset (Fin n → ℕ)} (hA : ∀ v ∈ A, ∀ j : Fin n, h * v j < g) :
    let f : (Fin n → ℕ) → ℕ := fun v ↦ ∑ j : Fin n, v j * g ^ j.1
    IsAddFreimanIso h (A : Set (Fin n → ℕ)) ((A.image f : Finset ℕ) : Set ℕ) f := by
  intro f
  have hsum_eq (s : Multiset (Fin n → ℕ)) : (s.map f).sum = ∑ j : Fin n, s.sum j * g ^ j.1 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons v s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, Pi.add_apply, f, add_mul,
        Finset.sum_add_distrib]
  have hbound (s : Multiset (Fin n → ℕ)) (hs : ∀ v ∈ s, v ∈ A) (hsc : Multiset.card s = h)
      (j : Fin n) : s.sum j < g := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · have : s = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun v hv ↦ by simpa using hs v hv
      subst this
      simpa using hg
    · obtain ⟨v_max, hv_max, hv_le⟩ := Finset.exists_max_image A (fun w ↦ w j) ⟨v₀, hv₀⟩
      have hsum_le : ∀ t : Multiset (Fin n → ℕ), (∀ v ∈ t, v ∈ A) →
          t.sum j ≤ Multiset.card t * v_max j := fun t ht ↦ by
        induction t using Multiset.induction_on with
        | empty => simp
        | @cons v t iht =>
          simp only [Multiset.sum_cons, Pi.add_apply, Multiset.card_cons, Nat.add_one_mul]
          have := hv_le v (ht v (Multiset.mem_cons_self _ _))
          have := iht fun w hw ↦ ht w (Multiset.mem_cons_of_mem hw)
          omega
      exact lt_of_le_of_lt (hsc ▸ hsum_le s hs) (hA v_max hv_max j)
  have huniq : ∀ {c c' : Fin n → ℕ}, (∀ j, c j < g) → (∀ j, c' j < g) →
      (∑ j : Fin n, c j * g ^ j.1 = ∑ j : Fin n, c' j * g ^ j.1 ↔ c = c') := fun {c c'} hc hc' ↦ by
    refine ⟨fun heq ↦ funext fun j ↦ ?_, fun hcc ↦ by rw [hcc]⟩
    have hrange (d : Fin n → ℕ) : ∑ i : Fin n, d i * g ^ i.1 =
        ∑ i ∈ Finset.range n, (if hi : i < n then d ⟨i, hi⟩ else 0) * g ^ i := by
      rw [Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hrange c, hrange c'] at heq
    simpa [j.2] using eq_of_sum_range_mul_pow_lt hg (fun i hi ↦ by simpa [hi] using hc ⟨i, hi⟩)
      (fun i hi ↦ by simpa [hi] using hc' ⟨i, hi⟩) heq j.1 j.2
  have hinjOn : Set.InjOn f (A : Set (Fin n → ℕ)) := fun u hu v hv huv ↦
    (huniq (fun j ↦ lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hh) (hA u hu j))
      (fun j ↦ lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hh) (hA v hv j))).mp huv
  refine ⟨⟨fun _ hx ↦ mem_coe.mpr (mem_image_of_mem f (mem_coe.mp hx)), hinjOn, fun y hy ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hy); exact ⟨v, mem_coe.mpr hv, rfl⟩⟩,
    fun s t hs ht hsc htc ↦ by rw [hsum_eq s, hsum_eq t, huniq (hbound s hs hsc) (hbound t ht htc)]⟩

/-- Explicit base-`g` Freiman `h`-isomorphism from any finite lattice subset `A ⊆ Fin n → ℤ`
(after translation into `ℕ₀ⁿ`) onto a finite subset of `ℤ`. -/
theorem isAddFreimanIso_sum_mul_pow_pi_int {n h : ℕ} (hh : 1 ≤ h) (A : Finset (Fin n → ℤ)) :
    ∃ (m : Fin n → ℤ) (g : ℕ), 0 < g ∧
      (∀ v ∈ A, ∀ j : Fin n, 0 ≤ v j - m j) ∧
      (∀ v ∈ A, (h : ℝ) * ‖fun j : Fin n ↦ ((v j - m j : ℤ) : ℝ)‖ < g) ∧
      let f : (Fin n → ℤ) → ℤ := fun v ↦ ∑ j : Fin n, (v j - m j) * (g : ℤ) ^ j.1
      IsAddFreimanIso h (A : Set (Fin n → ℤ)) ((A.image f : Finset ℤ) : Set ℤ) f := by
  let m : Fin n → ℤ := fun j ↦
    if hA : A.Nonempty then (A.image fun v ↦ v j).min' (hA.image _) else 0
  have hnn : ∀ v ∈ A, ∀ j : Fin n, 0 ≤ v j - m j := fun v hv j ↦ by
    have hAne : A.Nonempty := ⟨v, hv⟩
    have hm_le : m j ≤ v j := by
      simp only [m, hAne, ↓reduceDIte]
      exact Finset.min'_le _ _ (mem_image_of_mem (fun w : Fin n → ℤ ↦ w j) hv)
    omega
  let toNatVec : (Fin n → ℤ) → (Fin n → ℕ) := fun v j ↦ (v j - m j).toNat
  let A₀ : Finset (Fin n → ℕ) := A.image toNatVec
  let g : ℕ := 1 + h * (A₀.sup fun w ↦ Finset.univ.sup w)
  have hg : 0 < g := by omega
  have hnorm_lt : ∀ v ∈ A, (h : ℝ) * ‖fun j : Fin n ↦ ((v j - m j : ℤ) : ℝ)‖ < g := fun v hv ↦ by
    have hsup_le : (Finset.univ.sup fun j : Fin n ↦ ‖((v j - m j : ℤ) : ℝ)‖₊) ≤
        ((Finset.univ.sup (toNatVec v) : ℕ) : NNReal) :=
      Finset.sup_le fun j _ ↦ by
        have hcoe : ((v j - m j : ℤ) : ℝ) = ((toNatVec v j : ℕ) : ℝ) := by
          simp only [toNatVec]
          exact_mod_cast (Int.toNat_of_nonneg (hnn v hv j)).symm
        have hnn_eq : ‖((v j - m j : ℤ) : ℝ)‖₊ = (toNatVec v j : NNReal) := by
          rw [hcoe]
          exact Real.nnNorm_natCast _
        rw [hnn_eq]
        exact_mod_cast Finset.le_sup (f := toNatVec v) (mem_univ j)
    have hnorm_le : ‖fun j : Fin n ↦ ((v j - m j : ℤ) : ℝ)‖ ≤
        ((A₀.sup fun w ↦ Finset.univ.sup w : ℕ) : ℝ) := by
      rw [norm_fin_real_eq_sup]
      have h1 : ((Finset.univ.sup fun j : Fin n ↦ ‖((v j - m j : ℤ) : ℝ)‖₊ : NNReal) : ℝ) ≤
          ((Finset.univ.sup (toNatVec v) : ℕ) : ℝ) := by
        exact_mod_cast hsup_le
      have h2 : ((Finset.univ.sup (toNatVec v) : ℕ) : ℝ) ≤
          ((A₀.sup fun w ↦ Finset.univ.sup w : ℕ) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun w ↦ Finset.univ.sup w)
          (mem_image_of_mem toNatVec hv)
      exact h1.trans h2
    have hmul : (h : ℝ) * ‖fun j : Fin n ↦ ((v j - m j : ℤ) : ℝ)‖ ≤
        ((h * (A₀.sup fun w ↦ Finset.univ.sup w) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg h)
    have hlt_nat : ((h * (A₀.sup fun w ↦ Finset.univ.sup w) : ℕ) : ℝ) < (g : ℝ) := by
      exact_mod_cast (by dsimp [g]; omega)
    exact lt_of_le_of_lt hmul hlt_nat
  have hA₀ : ∀ w ∈ A₀, ∀ j : Fin n, h * w j < g := fun w hw j ↦ by
    have hle : w j ≤ A₀.sup fun u ↦ Finset.univ.sup u :=
      (Finset.le_sup (f := w) (mem_univ j)).trans
        (Finset.le_sup (f := fun u ↦ Finset.univ.sup u) hw)
    have := Nat.mul_le_mul_left h hle
    dsimp [g]
    omega
  let f₀ : (Fin n → ℕ) → ℕ := fun w ↦ ∑ j : Fin n, w j * g ^ j.1
  let f : (Fin n → ℤ) → ℤ := fun v ↦ ∑ j : Fin n, (v j - m j) * (g : ℤ) ^ j.1
  have hiso₀ := isAddFreimanIso_sum_mul_pow_of_lt hh hg hA₀
  have hf_eq : ∀ v ∈ A, f v = (f₀ (toNatVec v) : ℤ) := fun v hv ↦ by
    simp only [f, f₀, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [toNatVec, Int.toNat_of_nonneg (hnn v hv j)]
  have htoNat_eq : ∀ u ∈ A, ∀ v ∈ A, toNatVec u = toNatVec v → u = v := fun u hu v hv huv ↦ by
    ext j
    have hcj := congr_fun huv j
    have hcu : ((toNatVec u j : ℕ) : ℤ) = u j - m j := Int.toNat_of_nonneg (hnn u hu j)
    have hcv : ((toNatVec v j : ℕ) : ℤ) = v j - m j := Int.toNat_of_nonneg (hnn v hv j)
    omega
  have hbij : Set.BijOn f (A : Set (Fin n → ℤ)) ((A.image f : Finset ℤ) : Set ℤ) := by
    refine ⟨fun _ hx ↦ mem_coe.mpr (mem_image_of_mem f (mem_coe.mp hx)),
      fun u hu v hv huv ↦ ?_, fun y hy ↦ ?_⟩
    · have huA : u ∈ A := mem_coe.mp hu
      have hvA : v ∈ A := mem_coe.mp hv
      rw [hf_eq u huA, hf_eq v hvA] at huv
      have heq₀ : toNatVec u = toNatVec v := hiso₀.bijOn.injOn
        (mem_coe.mpr (mem_image_of_mem toNatVec huA))
        (mem_coe.mpr (mem_image_of_mem toNatVec hvA)) (Int.ofNat.inj huv)
      exact htoNat_eq u huA v hvA heq₀
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact ⟨v, mem_coe.mpr hv, rfl⟩
  refine ⟨m, g, hg, hnn, hnorm_lt, ?_⟩
  dsimp only
  rw [IsAddFreimanIso.iff_fin_sum_eq]
  refine ⟨hbij, fun a b ha hb ↦ ?_⟩
  have haA : ∀ i, a i ∈ A := fun i ↦ mem_coe.mp (ha i)
  have hbA : ∀ i, b i ∈ A := fun i ↦ mem_coe.mp (hb i)
  have hsum_f : (∑ i : Fin h, f (a i) = ∑ i : Fin h, f (b i)) ↔
      (∑ i : Fin h, toNatVec (a i) = ∑ i : Fin h, toNatVec (b i)) := by
    have h1 : ∑ i : Fin h, f (a i) = ((∑ i : Fin h, f₀ (toNatVec (a i)) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hf_eq (a i) (haA i)
    have h2 : ∑ i : Fin h, f (b i) = ((∑ i : Fin h, f₀ (toNatVec (b i)) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hf_eq (b i) (hbA i)
    rw [h1, h2, Int.natCast_inj]
    exact (IsAddFreimanIso.iff_fin_sum_eq.mp hiso₀).2 (fun i ↦ toNatVec (a i))
      (fun i ↦ toNatVec (b i)) (fun i ↦ mem_coe.mpr (mem_image_of_mem toNatVec (haA i)))
      (fun i ↦ mem_coe.mpr (mem_image_of_mem toNatVec (hbA i)))
  have hsum_v : (∑ i : Fin h, toNatVec (a i) = ∑ i : Fin h, toNatVec (b i)) ↔
      (∑ i : Fin h, a i = ∑ i : Fin h, b i) := by
    constructor
    · intro hEq
      ext j
      have hj := congr_fun hEq j
      simp only [Finset.sum_apply] at hj ⊢
      have hjZ : (∑ i : Fin h, (a i j - m j)) = ∑ i : Fin h, (b i j - m j) := by
        calc ∑ i : Fin h, (a i j - m j)
            = ∑ i : Fin h, ((toNatVec (a i) j : ℕ) : ℤ) :=
                Finset.sum_congr rfl fun i _ ↦ (Int.toNat_of_nonneg (hnn (a i) (haA i) j)).symm
          _ = ((∑ i : Fin h, toNatVec (a i) j : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
          _ = ((∑ i : Fin h, toNatVec (b i) j : ℕ) : ℤ) := congrArg Nat.cast hj
          _ = ∑ i : Fin h, ((toNatVec (b i) j : ℕ) : ℤ) := Nat.cast_sum _ _
          _ = ∑ i : Fin h, (b i j - m j) :=
                Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnn (b i) (hbA i) j)
      simp only [Finset.sum_sub_distrib, sub_left_inj] at hjZ
      exact hjZ
    · intro hEq
      ext j
      have hj : ∑ i : Fin h, (a i j - m j) = ∑ i : Fin h, (b i j - m j) := by
        have hcj := congr_fun hEq j
        simp only [Finset.sum_apply] at hcj
        simp only [Finset.sum_sub_distrib, hcj]
      have hjN : ((∑ i : Fin h, toNatVec (a i) j : ℕ) : ℤ) =
          ((∑ i : Fin h, toNatVec (b i) j : ℕ) : ℤ) := by
        rw [Nat.cast_sum, Nat.cast_sum]
        calc ∑ i : Fin h, ((toNatVec (a i) j : ℕ) : ℤ)
            = ∑ i : Fin h, (a i j - m j) :=
                Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnn (a i) (haA i) j)
          _ = ∑ i : Fin h, (b i j - m j) := hj
          _ = ∑ i : Fin h, ((toNatVec (b i) j : ℕ) : ℤ) :=
                Finset.sum_congr rfl fun i _ ↦ (Int.toNat_of_nonneg (hnn (b i) (hbA i) j)).symm
      simpa only [Finset.sum_apply] using Int.natCast_inj.mp hjN
  exact hsum_f.trans hsum_v

/-- Dimension collapse `Finset.sumsetSizeSet (Fin n → ℤ) h k = Finset.sumsetSizeSet ℤ h k`
for all positive dimensions `1 ≤ n`, `h : ℕ+`, and `k : ℕ`. -/
theorem sumsetSizeSet_pi_int_eq_int_of_pos {n : ℕ} (hn : 1 ≤ n) (h : ℕ+) (k : ℕ) :
    sumsetSizeSet (Fin n → ℤ) h k = sumsetSizeSet ℤ h k := by
  apply Set.Subset.antisymm
  · rw [← sumsetSizeSet_pi_nat_eq_int_pnat, ← sumsetSizeSet_nat_eq_int_pnat]
    intro t ht
    rw [mem_sumsetSizeSet_iff] at ht ⊢
    obtain ⟨A, hA, rfl⟩ := ht
    let g : ℕ := 2 + (h : ℕ) * (A.sup fun v ↦ Finset.univ.sup v)
    have hiso := isAddFreimanIso_sum_mul_pow_of_lt h.pos (by omega : 0 < g) fun v hv j ↦ by
      have := Nat.mul_le_mul_left (h : ℕ) ((Finset.le_sup (f := v) (mem_univ j)).trans
        (Finset.le_sup (s := A) (f := fun w ↦ Finset.univ.sup w) hv))
      omega
    refine ⟨A.image _, by rw [← hA]; exact Finset.card_image_of_injOn hiso.bijOn.injOn, ?_⟩
    rw [pnatSumset_eq_nsmul, pnatSumset_eq_nsmul]
    exact hiso.card_nsmul_eq.symm
  · let i₀ : Fin n := ⟨0, hn⟩
    let emb : ℤ →+ (Fin n → ℤ) :=
      { toFun := fun z j ↦ if j = i₀ then z else 0
        map_zero' := by ext; simp
        map_add' := fun x y ↦ by ext j; by_cases hji : j = i₀ <;> simp [hji] }
    exact sumsetSizeSet_subset_of_injective_pnat (f := emb) (fun x y hxy ↦ by
      have h₀ := congr_fun hxy i₀
      change (if i₀ = i₀ then x else 0) = (if i₀ = i₀ then y else 0) at h₀
      simpa using h₀) h k

/-- Sharpness of `1 ≤ n` in `sumsetSizeSet_pi_int_eq_int_of_pos`: in dimension `n = 0`,
`Finset.sumsetSizeSet (Fin 0 → ℤ) 2 2 = ∅`, whereas `Finset.sumsetSizeSet ℤ 2 2 ≠ ∅`. -/
theorem sumsetSizeSet_pi_zero_ne_int_sharpness :
    sumsetSizeSet (Fin 0 → ℤ) 2 2 = ∅ ∧
      sumsetSizeSet (Fin 0 → ℤ) 2 2 ≠ sumsetSizeSet ℤ 2 2 := by
  have hempty : sumsetSizeSet (Fin 0 → ℤ) 2 2 = ∅ := by
    ext t
    simp only [mem_sumsetSizeSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A hA _
    have hle : #A ≤ 1 := (Finset.card_le_univ A).trans (by simp)
    omega
  refine ⟨hempty, fun heq ↦ ?_⟩
  have hmem : 3 ∈ sumsetSizeSet ℤ 2 2 := by
    rw [sumsetSizeSet_int_two_right_pnat 2]
    norm_num
  rw [← heq, hempty] at hmem
  exact hmem

end LatticeFreiman

end Papers.arxiv_2505_20998
