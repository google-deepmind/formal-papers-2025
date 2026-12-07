module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuya Aokage, Eriko Shinkawa, Hiro-Fumi
   Yamada, "Skew Plücker Relations", arXiv:2504.08293 (v2), https://arxiv.org/abs/2504.08293,
   DOI: https://doi.org/10.3842/SIGMA.2025.080. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08293.HookBlockDet

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear and Proportionality Relations for Hook-Pair Bilinear Skew Determinants

Building on `HookBlockDet`, this module proves all linear vanishing, proportionality, and
two- and four-term symmetry identities for the alternating bilinear skew-Schur sums
`xiHookSum h K L a b c d` (`Propositions 3.1, 3.2, 3.3` of Aokage, Shinkawa, and Yamada,
`arXiv:2504.08293v2`) over an arbitrary commutative ring `R` and sequence `h : ℤ → R`:

1. **Proposition 3.1**: vanishing when one hook is empty `(0)` and the other
   lies within the `m`-strip (`1 ≤ a ≤ m` on the left, or `1 ≤ c` and `0 ≤ d ≤ m - 1` on the
   right): `xiHookSum_prop31_left` and `xiHookSum_prop31_right`.
2. **Proposition 3.2**: proportionality relations along the diagonal
   `a + d = m` (`m ≥ 1`, `a, c ≥ 1`): `xiHookSum_prop32_1` through `xiHookSum_prop32_4`.
3. **Proposition 3.3**: linear relations off the diagonal (`a + d ≠ m`,
   valid for all `m ≥ 0`, including `m = 0`):
   - four-term relation for `a ≥ m + 1`, `d ≥ m` (`xiHookSum_prop33_1`),
   - two-term relation for `a ≥ m + 1`, `0 ≤ d ≤ m - 1` (`xiHookSum_prop33_2`),
   - two-term relation for `1 ≤ a ≤ m`, `d ≥ m` (`xiHookSum_prop33_3`),
   - single-term vanishing for `1 ≤ a ≤ m`, `0 ≤ d ≤ m - 1`, `a + d ≠ m` (`xiHookSum_prop33_4`).
4. **Section 3 concrete example (`lines 252–282`)**: explicit evaluation of
   `xiHookSum` at `n = 3, m = 1, (a, b, c, d) = (2, 2, 2, 1)` vs `(3, 2, 1, 1)` showing
   non-proportionality when two nonzero entries survive in row `n - 1`.

## Main declarations

* `hookBlockDet_prop31_left`, `hookBlockDet_prop31_right`,
  `xiHookSum_prop31_left`, `xiHookSum_prop31_right`
* `hookBlockDet_prop32_1`, `hookBlockDet_prop32_2`, `hookBlockDet_prop32_3`,
  `hookBlockDet_prop32_4`, `xiHookSum_prop32_1`, `xiHookSum_prop32_2`,
  `xiHookSum_prop32_3`, `xiHookSum_prop32_4`
* `hookBlockDet_prop33_1`, `hookBlockDet_prop33_2`, `hookBlockDet_prop33_3`,
  `hookBlockDet_prop33_4`, `xiHookSum_prop33_1`, `xiHookSum_prop33_2`,
  `xiHookSum_prop33_3`, `xiHookSum_prop33_4`
* `xiHookSum_nonproportional_witness`

## Source correspondence

* Section 3 (`sigma25-080.tex`, `arXiv:2504.08293v2`):
  - Proposition 3.1 -> `xiHookSum_prop31_left`, `xiHookSum_prop31_right`.
  - Proposition 3.2 -> `xiHookSum_prop32_1`, `xiHookSum_prop32_2`,
    `xiHookSum_prop32_3`, `xiHookSum_prop32_4`.
  - Proposition 3.3 and the remark `m = 0` (`line 763`) ->
    `xiHookSum_prop33_1`, `xiHookSum_prop33_2`, `xiHookSum_prop33_3`, `xiHookSum_prop33_4`.
  - Non-proportionality example `\xi(H^1_2, H^1_1)` vs `\xi(H^2_2, H^0_1)` (`lines 252–282`) ->
    `xiHookSum_nonproportional_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_08293

open Finset

section Relations

variable {R : Type*} [CommRing R]

private theorem hookBlockLowerPart_eq_zero_of_lt_m {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {α γ b d : ℕ} (hα : 1 ≤ α)
    (hγ : γ = 0 ∨ 1 ≤ γ ∧ d < m) (hb : b < n' + 1) :
    hookBlockLowerPart h K L (hookColSeq (n' + 1) α b) (hookColSeq (n' + 1 + m) γ d) = 0 := by
  refine hookBlockLowerPart_eq_zero_of_forall_mem_range h K L _ _ fun q ↦ ?_
  have hlt := hookColSeq_lt_of_lt hα hb (by simp : (q.castSucc : ℕ) < n' + 1 - 1)
  rcases hγ with rfl | ⟨hγ1, hd⟩
  · rw [hookColSeq_zero_left]
    exact ⟨⟨hookColSeq (n' + 1) α b q.castSucc, by omega⟩, rfl⟩
  · exact (mem_range_hookColSeq_lt_iff hγ1 (by omega) (by omega)).mpr (by omega)

/-! ### 1. Proposition 3.1: Vanishing with an empty hook -/

theorem hookBlockDet_prop31_left {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {a b : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) :
    hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) 0 0) = 0 := by
  rw [hookBlockDet_eq_sum_filter]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have hlt : hookColSeq (n' + 1) a b q < n' + 1 + m := by
    rw [hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]; split_ifs <;> omega
  exact absurd (by simp : hookColSeq (n' + 1 + m) 0 0 ⟨hookColSeq (n' + 1) a b q, hlt⟩ = _)
    (Ne.symm (hq ⟨hookColSeq (n' + 1) a b q, hlt⟩))

theorem hookBlockDet_prop31_right {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {c d : ℕ} (hc : 1 ≤ c) (hd : d < m) :
    hookBlockDet h K L (hookColSeq (n' + 1) 0 0) (hookColSeq (n' + 1 + m) c d) = 0 := by
  rw [hookBlockDet_eq_sum_filter]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have hmem : hookColSeq (n' + 1) 0 0 q ∈ Set.range (hookColSeq (n' + 1 + m) c d) := by
    rw [hookColSeq_zero_left]
    exact (mem_range_hookColSeq_lt_iff hc (by omega) (by omega)).mpr (by omega)
  obtain ⟨t, ht⟩ := hmem
  exact absurd ht.symm (hq t)

/-- **Proposition 3.1 (1)**: for `1 ≤ a ≤ m` and arbitrary `b : ℕ`,
`ξ(H^{a-1}_b, (0)) = 0`. -/
theorem xiHookSum_prop31_left (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ)
    {a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) (b : ℕ) : xiHookSum h K L a b 0 0 = 0 := by
  by_cases hb : b < n
  · rcases n with _ | n'
    · exact absurd hn (by omega)
    let K' : Fin n' → ℕ := K
    change xiHookSum (n := n' + 1) h K' L a b 0 0 = 0
    rw [xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inl rfl)]
    exact hookBlockDet_prop31_left h K' L ha1 ham
  · exact xiHookSum_eq_zero_of_left_le h hneg hn K L ha1 (Nat.le_of_not_lt hb) 0 0

/-- **Proposition 3.1 (2)**: for `c ≥ 1` and `0 ≤ d ≤ m - 1`,
`ξ((0), H^{c-1}_d) = 0`. -/
theorem xiHookSum_prop31_right (h : ℤ → R)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ)
    {c d : ℕ} (hc : 1 ≤ c) (hd : d < m) : xiHookSum h K L 0 0 c d = 0 := by
  rcases n with _ | n'
  · exact absurd hn (by omega)
  let K' : Fin n' → ℕ := K
  change xiHookSum (n := n' + 1) h K' L 0 0 c d = 0
  rw [xiHookSum_eq_hookBlockDet h K' L (Or.inl rfl) (Or.inr (by omega))]
  exact hookBlockDet_prop31_right h K' L hc hd

/-! ### 2. Proposition 3.2: Proportionality relations when `a + d = m` -/

private theorem hookBlockDet_eq_canon_of_add_eq {n' m : ℕ} (h : ℤ → R)
    (K : Fin n' → ℕ) (L : Fin (n' + 1 + m + 1) → ℕ)
    {a b c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (had : a + d = m) (hb : b < n' + 1) :
    hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) =
      (-1 : ℤˣ) ^ (n' + a) • (canonTopMinor h K b * canonBotMinor h L c) := by
  have hd_lt : d < n' + 1 + m := by omega
  rw [hookBlockDet_succ_eq_sum,
    hookBlockLowerPart_eq_zero_of_lt_m h K L ha (Or.inr ⟨hc, by omega⟩) hb,
    zero_add, hookBlockLastPart_def, seqTopMinor_hookColSeq_last h K ha, hookColSeq_last ha,
    show n' + a = n' + 1 + m - 1 - d from by omega, seqBotMinor_hookColSeq_eq h L hc hd_lt,
    mul_smul_comm]

private theorem hookBlockDet_left_add_zero_eq_canon {n' m : ℕ} (h : ℤ → R)
    (K : Fin n' → ℕ) (L : Fin (n' + 1 + m + 1) → ℕ)
    {b c : ℕ} (hc : 1 ≤ c) (hb : b < n' + 1) :
    hookBlockDet h K L (hookColSeq (n' + 1) (c + m) b) (hookColSeq (n' + 1 + m) 0 0) =
      (-1 : ℤˣ) ^ (n' + 1 + m) • (canonTopMinor h K b * canonBotMinor h L c) := by
  have hcm : 1 ≤ c + m := by omega
  rw [hookBlockDet_succ_eq_sum, hookBlockLowerPart_eq_zero_of_lt_m h K L hcm (Or.inl rfl) hb,
    zero_add, hookBlockLastPart_def, seqTopMinor_hookColSeq_last h K hcm, hookColSeq_last hcm,
    show n' + (c + m) = ((n' + 1 + m) - 1) + c from by omega, seqBotMinor_zero_eq h L,
    mul_smul_comm]

private theorem hookBlockDet_zero_right_add_eq_canon {n' m : ℕ} (h : ℤ → R)
    (K : Fin n' → ℕ) (L : Fin (n' + 1 + m + 1) → ℕ)
    {b c : ℕ} (hc : 1 ≤ c) (hb : b < n' + 1) :
    hookBlockDet h K L (hookColSeq (n' + 1) 0 0) (hookColSeq (n' + 1 + m) c (b + m)) =
      (-1 : ℤˣ) ^ n' • (canonTopMinor h K b * canonBotMinor h L c) := by
  have hbm : b + m < n' + 1 + m := by omega
  rw [hookBlockDet_eq_sum_filter]
  let q₀ : Fin (n' + 1) := ⟨n' - b, by omega⟩
  have hq₀ : q₀ ∈ Finset.univ.filter
      (fun q : Fin (n' + 1) ↦ ∀ t : Fin (n' + 1 + m),
        hookColSeq (n' + 1) 0 0 q ≠ hookColSeq (n' + 1 + m) c (b + m) t) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hookColSeq_zero_left]
    intro t ht
    have hmem := (mem_range_hookColSeq_lt_iff hc hbm (by omega : (q₀ : ℕ) < n' + 1 + m)).mp
      ⟨t, ht.symm⟩
    exact hmem (by simp [q₀]; omega)
  rw [Finset.sum_eq_single q₀]
  · have htop : seqTopMinor h K (hookColSeq (n' + 1) 0 0) q₀ = canonTopMinor h K b := by
      rw [canonTopMinor_def, seqTopMinor_def, seqTopMinor_def]
      let f : Fin n' → ℕ := fun j ↦ (q₀.succAbove j : ℕ)
      let g : Fin n' → ℕ := fun j ↦ hookColSeq (n' + 1) 1 b j.castSucc
      have hrange : Finset.univ.image f = Finset.univ.image g := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, f, g]; constructor
        · rintro ⟨j, rfl⟩
          have hx_ne : (q₀.succAbove j : ℕ) ≠ n' - b := fun heq ↦
            Fin.succAbove_ne q₀ j (Fin.ext (by simp [q₀, heq]))
          obtain ⟨k, hk⟩ := (mem_range_hookColSeq_lt_iff (a := 1) le_rfl hb
            (q₀.succAbove j).isLt).mpr (by omega)
          have hk_lt : (k : ℕ) < n' := by
            by_contra hkge
            rw [show k = Fin.last n' from Fin.ext (by simp; omega), hookColSeq_last le_rfl] at hk
            omega
          exact ⟨⟨k.val, hk_lt⟩, hk⟩
        · rintro ⟨j, rfl⟩
          have hj_lt := hookColSeq_lt_of_lt (a := 1) le_rfl hb (by simp : (j.castSucc : ℕ) < n')
          have hj_ne : hookColSeq (n' + 1) 1 b j.castSucc ≠ n' - b := by
            rw [hookColSeq_apply, ite_eq_right (by omega : (1 : ℕ) ≠ 0)]; split_ifs <;> omega
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq
            (show (⟨hookColSeq (n' + 1) 1 b j.castSucc, hj_lt⟩ : Fin (n' + 1)) ≠ q₀ from
              fun heq ↦ hj_ne (congrArg Fin.val heq))
          exact ⟨k, congrArg Fin.val hk⟩
      have hfg : f = g := strictMono_eq_of_image_eq
        (fun _ _ hij ↦ Fin.strictMono_succAbove q₀ hij)
        (hookColSeq_strictMono.comp (Fin.strictMono_castSucc)) hrange
      congr 1; ext i j
      simp only [Matrix.of_apply, hookColSeq_zero_left, Fin.succAbove_last]
      rw [show (q₀.succAbove j : ℕ) = f j from rfl, congrFun hfg j]
    have hbot : seqBotMinor h L (hookColSeq (n' + 1) 0 0 q₀) (hookColSeq (n' + 1 + m) c (b + m)) =
        (-1 : ℤˣ) ^ (n' - b) • canonBotMinor h L c := by
      rw [hookColSeq_zero_left,
        show (q₀ : ℕ) = (n' + 1 + m) - 1 - (b + m) from by simp [q₀]; omega,
        seqBotMinor_hookColSeq_eq h L hc hbm]
      congr 2
      omega
    have heven : Even ((n' - (q₀ : ℕ) + (n' - b)) + n') := ⟨n', by simp [q₀]⟩
    rw [htop, hbot, mul_smul_comm, smul_smul, ← pow_add, units_neg_one_pow_eq_of_even_add heven]
  · intro q hq hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hookColSeq_zero_left] at hq
    exfalso
    obtain ⟨t, ht⟩ := (mem_range_hookColSeq_lt_iff hc hbm (by omega : (q : ℕ) < n' + 1 + m)).mpr
      (fun heq ↦ hne (Fin.ext (by simp [q₀] at heq ⊢; omega)))
    exact hq t ht.symm
  · intro hnot; exact absurd hq₀ hnot

private theorem zsmul_neg_one_pow_eq_mul_pow {α : Type*} [Ring α] (k : ℕ) (x : α) :
    ((-1 : ℤˣ) ^ k) • x = (-1 : α) ^ k * x := by
  rw [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem ring_neg_one_pow_eq_of_even_add {α : Type*} [Ring α] {a b : ℕ}
    (h : Even (a + b)) : (-1 : α) ^ a = (-1 : α) ^ b := by
  simpa using congrArg (fun u : ℤˣ ↦ ((u : ℤ) : α)) (units_neg_one_pow_eq_of_even_add h)

theorem hookBlockDet_prop32_1 {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {a b c d j : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (had : a + d = m) (hb : b < n' + 1) (hja : j ≤ a - 1) :
    hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) =
      (-1 : R) ^ j *
        hookBlockDet h K L (hookColSeq (n' + 1) (a - j) b) (hookColSeq (n' + 1 + m) c (d + j)) := by
  rw [hookBlockDet_eq_canon_of_add_eq h K L ha hc had hb,
    hookBlockDet_eq_canon_of_add_eq h K L (by omega) hc (by omega) hb,
    zsmul_neg_one_pow_eq_mul_pow, zsmul_neg_one_pow_eq_mul_pow,
    ← mul_assoc ((-1 : R) ^ j), ← pow_add (-1 : R) j (n' + (a - j))]
  congr 1
  exact ring_neg_one_pow_eq_of_even_add ⟨n' + a, by omega⟩

theorem hookBlockDet_prop32_2 {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {a b c d r : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (had : a + d = m) (hb : b < n' + 1) (hrd : r ≤ d) :
    hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) =
      (-1 : R) ^ r *
        hookBlockDet h K L (hookColSeq (n' + 1) (a + r) b) (hookColSeq (n' + 1 + m) c (d - r)) := by
  rw [hookBlockDet_eq_canon_of_add_eq h K L ha hc had hb,
    hookBlockDet_eq_canon_of_add_eq h K L (by omega) hc (by omega) hb,
    zsmul_neg_one_pow_eq_mul_pow, zsmul_neg_one_pow_eq_mul_pow,
    ← mul_assoc ((-1 : R) ^ r), ← pow_add (-1 : R) r (n' + (a + r))]
  congr 1
  exact ring_neg_one_pow_eq_of_even_add ⟨n' + a + r, by omega⟩

theorem hookBlockDet_prop32_3 {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {a b c d : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (had : a + d = m) (hb : b < n' + 1) :
    hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) =
      ((-1 : ℤˣ) ^ ((m : ℤ) - a - 1)) •
        hookBlockDet h K L (hookColSeq (n' + 1) (c + m) b) (hookColSeq (n' + 1 + m) 0 0) := by
  rw [hookBlockDet_eq_canon_of_add_eq h K L ha hc had hb,
    hookBlockDet_left_add_zero_eq_canon h K L hc hb, smul_smul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add]
  congr 1
  have hz : ((n' + a : ℕ) : ℤ) =
      (((m : ℤ) - a - 1) + ((n' + 1 + m : ℕ) : ℤ)) - 2 * (m - a : ℤ) := by omega
  rw [hz, zpow_sub, zpow_mul]; norm_num

theorem hookBlockDet_prop32_4 {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {a b c d : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (had : a + d = m) (hb : b < n' + 1) :
    hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) =
      (-1 : R) ^ a *
        hookBlockDet h K L (hookColSeq (n' + 1) 0 0) (hookColSeq (n' + 1 + m) c (b + m)) := by
  rw [hookBlockDet_eq_canon_of_add_eq h K L ha hc had hb,
    hookBlockDet_zero_right_add_eq_canon h K L hc hb,
    zsmul_neg_one_pow_eq_mul_pow, zsmul_neg_one_pow_eq_mul_pow,
    ← mul_assoc ((-1 : R) ^ a), ← pow_add (-1 : R) a n']
  congr 1
  exact ring_neg_one_pow_eq_of_even_add ⟨n' + a, by omega⟩

/-- **Proposition 3.2 (i)** (`\label{mabcd}`, `\eqref{mabcd1}`): for `a, c ≥ 1`, `a + d = m`,
and `1 ≤ j ≤ a - 1`, `ξ(H^{a-1}_b, H^{c-1}_d) = (-1)^j ξ(H^{a-1-j}_b, H^{c-1}_{d+j})`. -/
theorem xiHookSum_prop32_1 (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ)
    {a c d j : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (had : a + d = m) (b : ℕ) (hja : j ≤ a - 1) :
    xiHookSum h K L a b c d = (-1 : R) ^ j * xiHookSum h K L (a - j) b c (d + j) := by
  by_cases hb : b < n
  · rcases n with _ | n'; · exact absurd hn (by omega)
    let K' : Fin n' → ℕ := K
    change xiHookSum (n := n' + 1) h K' L a b c d =
      (-1 : R) ^ j * xiHookSum (n := n' + 1) h K' L (a - j) b c (d + j)
    rw [xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr (by omega)),
      xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr (by omega))]
    exact hookBlockDet_prop32_1 h K' L ha hc had hb hja
  · have hle := Nat.le_of_not_lt hb
    rw [xiHookSum_eq_zero_of_left_le h hneg hn K L ha hle,
      xiHookSum_eq_zero_of_left_le h hneg hn K L (by omega) hle, mul_zero]

/-- **Proposition 3.2 (ii)** (`\label{mabcd}`, `\eqref{mabcd2}`): for `a, c ≥ 1`, `a + d = m`,
and `1 ≤ r ≤ d`, `ξ(H^{a-1}_b, H^{c-1}_d) = (-1)^r ξ(H^{a-1+r}_b, H^{c-1}_{d-r})`. -/
theorem xiHookSum_prop32_2 (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ)
    {a c d r : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (had : a + d = m) (b : ℕ) (hrd : r ≤ d) :
    xiHookSum h K L a b c d = (-1 : R) ^ r * xiHookSum h K L (a + r) b c (d - r) := by
  by_cases hb : b < n
  · rcases n with _ | n'; · exact absurd hn (by omega)
    let K' : Fin n' → ℕ := K
    change xiHookSum (n := n' + 1) h K' L a b c d =
      (-1 : R) ^ r * xiHookSum (n := n' + 1) h K' L (a + r) b c (d - r)
    rw [xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr (by omega)),
      xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr (by omega))]
    exact hookBlockDet_prop32_2 h K' L ha hc had hb hrd
  · have hle := Nat.le_of_not_lt hb
    rw [xiHookSum_eq_zero_of_left_le h hneg hn K L ha hle,
      xiHookSum_eq_zero_of_left_le h hneg hn K L (by omega) hle, mul_zero]

/-- **Proposition 3.2 (iii)** (`\label{mabcd}`, `\eqref{mabcd3}`): for `a, c ≥ 1` and `a + d = m`,
`ξ(H^{a-1}_b, H^{c-1}_d) = (-1)^{m-a-1} ξ(H^{c-1+m}_b, (0))`. -/
theorem xiHookSum_prop32_3 (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ)
    {a c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (had : a + d = m) (b : ℕ) :
    xiHookSum h K L a b c d =
      ((-1 : ℤˣ) ^ ((m : ℤ) - a - 1)) • xiHookSum h K L (c + m) b 0 0 := by
  by_cases hb : b < n
  · rcases n with _ | n'; · exact absurd hn (by omega)
    let K' : Fin n' → ℕ := K
    change xiHookSum (n := n' + 1) h K' L a b c d =
      ((-1 : ℤˣ) ^ ((m : ℤ) - a - 1)) • xiHookSum (n := n' + 1) h K' L (c + m) b 0 0
    rw [xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr (by omega)),
      xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inl rfl)]
    exact hookBlockDet_prop32_3 h K' L ha hc had hb
  · have hle := Nat.le_of_not_lt hb
    rw [xiHookSum_eq_zero_of_left_le h hneg hn K L ha hle,
      xiHookSum_eq_zero_of_left_le h hneg hn K L (by omega) hle, smul_zero]

/-- **Proposition 3.2 (iv)** (`\label{mabcd}`, `\eqref{mabcd4}`): for `a, c ≥ 1` and `a + d = m`,
`ξ(H^{a-1}_b, H^{c-1}_d) = (-1)^a ξ((0), H^{c-1}_{b+m})`. -/
theorem xiHookSum_prop32_4 (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ)
    {a c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (had : a + d = m) (b : ℕ) :
    xiHookSum h K L a b c d = (-1 : R) ^ a * xiHookSum h K L 0 0 c (b + m) := by
  by_cases hb : b < n
  · rcases n with _ | n'; · exact absurd hn (by omega)
    let K' : Fin n' → ℕ := K
    change xiHookSum (n := n' + 1) h K' L a b c d =
      (-1 : R) ^ a * xiHookSum (n := n' + 1) h K' L 0 0 c (b + m)
    rw [xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr (by omega)),
      xiHookSum_eq_hookBlockDet h K' L (Or.inl rfl) (Or.inr (by omega))]
    exact hookBlockDet_prop32_4 h K' L ha hc had hb
  · have hle := Nat.le_of_not_lt hb
    rw [xiHookSum_eq_zero_of_left_le h hneg hn K L ha hle,
      xiHookSum_eq_zero_of_right_le h hneg K L 0 0 hc (by omega), mul_zero]

/-! ### 3. Proposition 3.3: Linear relations when `a + d ≠ m` (including `m = 0`) -/

private theorem hookBlockLastPart_add_swap_eq_zero {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {b d α₁ γ₁ α₂ γ₂ : ℕ}
    (hα₁ : 1 ≤ α₁) (hγ₁ : 1 ≤ γ₁) (hα₂ : 1 ≤ α₂) (hγ₂ : 1 ≤ γ₂)
    (hsw1 : n' + α₁ = n' + m + γ₂) (hsw2 : n' + α₂ = n' + m + γ₁) :
    hookBlockLastPart h K L (hookColSeq (n' + 1) α₁ b) (hookColSeq (n' + 1 + m) γ₁ d) +
      hookBlockLastPart h K L (hookColSeq (n' + 1) α₂ b) (hookColSeq (n' + 1 + m) γ₂ d) = 0 := by
  rw [hookBlockLastPart_def, hookBlockLastPart_def, seqTopMinor_hookColSeq_last h K hα₁,
    seqTopMinor_hookColSeq_last h K hα₂, hookColSeq_last hα₁, hookColSeq_last hα₂]
  have hbot_neg :
      seqBotMinor h L (n' + α₂) (hookColSeq (n' + 1 + m) γ₂ d) =
        -seqBotMinor h L (n' + α₁) (hookColSeq (n' + 1 + m) γ₁ d) := by
    rw [seqBotMinor_def, seqBotMinor_def]
    let B : Matrix (Fin (n' + 1 + m + 1)) (Fin (n' + 1 + m + 1)) R :=
      Matrix.of fun i j ↦
        h ((L i : ℤ) -
          ((Fin.cons (α := fun _ ↦ ℕ) (n' + α₁) (hookColSeq (n' + 1 + m) γ₁ d) j : ℕ) : ℤ))
    let σ : Equiv.Perm (Fin (n' + 1 + m + 1)) := Equiv.swap 0 (Fin.last (n' + 1 + m))
    have hmat :
        Matrix.of (fun i j ↦
          h ((L i : ℤ) -
            ((Fin.cons (α := fun _ ↦ ℕ) (n' + α₂) (hookColSeq (n' + 1 + m) γ₂ d) j : ℕ) : ℤ))) =
          B.submatrix id σ := by
      ext i j; simp only [Matrix.submatrix_apply, id_eq, B, Matrix.of_apply]; congr 2
      refine Fin.cases ?_ (fun t ↦ ?_) j
      · rw [Equiv.swap_apply_left, Fin.cons_zero]
        have hlast : (Fin.last (n' + 1 + m) : Fin (n' + 1 + m + 1)) =
            (⟨n' + m, by omega⟩ : Fin (n' + 1 + m)).succ := Fin.ext (by simp; omega)
        rw [hlast, Fin.cons_succ, hookColSeq_last_val hγ₁ (by simp),
          show n' + 1 + m - 1 = n' + m from by omega, hsw2]
      · by_cases ht : (t : ℕ) = n' + m
        · have hts : t.succ = Fin.last (n' + 1 + m) := Fin.ext (by simp [ht]; omega)
          rw [hts, Equiv.swap_apply_right, Fin.cons_zero, ← hts, Fin.cons_succ,
            hookColSeq_last_val hγ₂ (by omega), show n' + 1 + m - 1 = n' + m from by omega, hsw1]
        · have hne0 : t.succ ≠ 0 := Fin.succ_ne_zero t
          have hne_last : t.succ ≠ Fin.last (n' + 1 + m) := fun heq ↦ ht (by
            have := congrArg Fin.val heq; simp [Fin.val_last] at this; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne_last, Fin.cons_succ, Fin.cons_succ,
            hookColSeq_eq_of_lt hγ₂ hγ₁ (by have := t.isLt; omega)]
    rw [hmat, Matrix.det_permute', Equiv.Perm.sign_swap
      (Fin.ne_of_lt (Fin.lt_def.mpr (by simp)))]
    simp [B]
  rw [hbot_neg, mul_neg, add_neg_cancel]

private theorem image_hookColSeq_succAbove {n' α b : ℕ} (hα : 1 ≤ α) (hb : b < n' + 1)
    {p : Fin (n' + 1)} (hp : (p : ℕ) < n') :
    Finset.univ.image (fun j : Fin n' ↦ hookColSeq (n' + 1) α b (p.succAbove j)) =
      (insert (n' + α) ((Finset.range (n' + 1)).erase (n' - b))).erase
        (hookColSeq (n' + 1) α b p) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨fun heq ↦ Fin.succAbove_ne p j (hookColSeq_strictMono.injective heq), ?_⟩
    by_cases hlast : p.succAbove j = Fin.last n'
    · left; rw [hlast, hookColSeq_last hα]
    · right
      have hlt := hookColSeq_lt_of_lt hα hb (Fin.val_lt_last hlast)
      have hne : hookColSeq (n' + 1) α b (p.succAbove j) ≠ n' - b := by
        rw [hookColSeq_apply, ite_eq_right (by omega : α ≠ 0)]; split_ifs <;> omega
      exact ⟨hne, hlt⟩
  · rintro ⟨hxne, rfl | ⟨hne, hxlt⟩⟩
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show Fin.last n' ≠ p from Fin.ne_of_gt hp)
      exact ⟨j, by rw [hj, hookColSeq_last hα]⟩
    · obtain ⟨k, hk⟩ := (mem_range_hookColSeq_lt_iff hα hb hxlt).mpr (by omega)
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show k ≠ p from fun heq ↦ hxne (by rw [← hk, heq]))
      exact ⟨j, by rw [hj, hk]⟩

private theorem hookBlockLowerPart_eq_canon_of_single {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {α γ b₁ b₂ : ℕ}
    (hα : 1 ≤ α) (hγ : 1 ≤ γ) (hb₁ : b₁ < n' + 1) (hb₂ : b₂ < n' + 1)
    (q₀ : Fin n') (hq₀ : hookColSeq (n' + 1) α b₁ q₀.castSucc = n' - b₂) :
    hookBlockLowerPart h K L (hookColSeq (n' + 1) α b₁) (hookColSeq (n' + 1 + m) γ (b₂ + m)) =
      (-1 : ℤˣ) ^ (n' - (q₀ : ℕ) + (n' - b₂)) •
        ((Matrix.of fun i j : Fin n' ↦
          h ((K i : ℤ) - (hookColSeq (n' + 1) α b₁ (q₀.castSucc.succAbove j) : ℤ))).det *
          canonBotMinor h L γ) := by
  have hb₂m : b₂ + m < n' + 1 + m := by omega
  rw [hookBlockLowerPart_def, Finset.sum_eq_single q₀]
  · have hbot : seqBotMinor h L (hookColSeq (n' + 1) α b₁ q₀.castSucc)
        (hookColSeq (n' + 1 + m) γ (b₂ + m)) = (-1 : ℤˣ) ^ (n' - b₂) • canonBotMinor h L γ := by
      rw [hq₀, show n' - b₂ = (n' + 1 + m) - 1 - (b₂ + m) from by omega,
        seqBotMinor_hookColSeq_eq h L hγ hb₂m]
    rw [seqTopMinor_def, hbot, mul_smul_comm, smul_smul, ← pow_add]
  · intro q _ hne
    have hlt := hookColSeq_lt_of_lt hα hb₁ (by simp : (q.castSucc : ℕ) < n' + 1 - 1)
    have hne_val : hookColSeq (n' + 1) α b₁ q.castSucc ≠ n' - b₂ := fun heq ↦
      hne (Fin.castSucc_injective _ (hookColSeq_strictMono.injective (heq.trans hq₀.symm)))
    have hmem : hookColSeq (n' + 1) α b₁ q.castSucc ∈
        Set.range (hookColSeq (n' + 1 + m) γ (b₂ + m)) :=
      (mem_range_hookColSeq_lt_iff hγ hb₂m (by omega)).mpr (by omega)
    rw [seqBotMinor_eq_zero_of_mem_range h L hmem, mul_zero, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ q₀) hnot

private theorem hookBlockLowerPart_add_cross_lt {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {α γ b d' : ℕ}
    (hα : 1 ≤ α) (hγ : 1 ≤ γ) (hb : b < n' + 1) (hd' : d' < b) :
    hookBlockLowerPart h K L (hookColSeq (n' + 1) α b) (hookColSeq (n' + 1 + m) γ (d' + m)) +
      hookBlockLowerPart h K L (hookColSeq (n' + 1) α d') (hookColSeq (n' + 1 + m) γ (b + m)) =
        0 := by
  have hd'_lt : d' < n' + 1 := by omega
  let q₁ : Fin n' := ⟨n' - d' - 1, by omega⟩
  let q₂ : Fin n' := ⟨n' - b, by omega⟩
  have hq₁ : hookColSeq (n' + 1) α b q₁.castSucc = n' - d' := by
    rw [hookColSeq_apply, ite_eq_right (by omega : α ≠ 0)]
    simp only [Fin.val_castSucc]; split_ifs <;> simp [q₁] at * <;> omega
  have hq₂ : hookColSeq (n' + 1) α d' q₂.castSucc = n' - b := by
    rw [hookColSeq_apply, ite_eq_right (by omega : α ≠ 0)]
    simp only [Fin.val_castSucc]; split_ifs <;> simp [q₂] at * <;> omega
  rw [hookBlockLowerPart_eq_canon_of_single h K L hα hγ hb hd'_lt q₁ hq₁,
    hookBlockLowerPart_eq_canon_of_single h K L hα hγ hd'_lt hb q₂ hq₂]
  let f : Fin n' → ℕ := fun j ↦ hookColSeq (n' + 1) α b (q₁.castSucc.succAbove j)
  let g : Fin n' → ℕ := fun j ↦ hookColSeq (n' + 1) α d' (q₂.castSucc.succAbove j)
  have hrange : Finset.univ.image f = Finset.univ.image g := by
    rw [image_hookColSeq_succAbove hα hb (by simp [q₁]; omega),
      image_hookColSeq_succAbove hα hd'_lt (by simp [q₂]; omega), hq₁, hq₂]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]; omega
  have hfg : f = g := strictMono_eq_of_image_eq
    (hookColSeq_strictMono.comp (Fin.strictMono_succAbove _))
    (hookColSeq_strictMono.comp (Fin.strictMono_succAbove _)) hrange
  have hdet : (Matrix.of fun i j : Fin n' ↦ h ((K i : ℤ) - (f j : ℤ))).det =
      (Matrix.of fun i j : Fin n' ↦ h ((K i : ℤ) - (g j : ℤ))).det := by
    congr 1; ext i j; simp only [Matrix.of_apply]; rw [congrFun hfg j]
  have hs1 : (-1 : ℤˣ) ^ (n' - (q₁ : ℕ) + (n' - d')) = (-1 : ℤˣ) ^ (n' + 1) :=
    units_neg_one_pow_eq_of_even_add ⟨n' + 1, by simp [q₁]; omega⟩
  have hs2 : (-1 : ℤˣ) ^ (n' - (q₂ : ℕ) + (n' - b)) = (-1 : ℤˣ) ^ n' :=
    units_neg_one_pow_eq_of_even_add ⟨n', by simp [q₂]⟩
  rw [hs1, hs2]
  change (-1 : ℤˣ) ^ (n' + 1) • ((Matrix.of fun i j : Fin n' ↦
        h ((K i : ℤ) - (f j : ℤ))).det * canonBotMinor h L γ) +
      (-1 : ℤˣ) ^ n' • ((Matrix.of fun i j : Fin n' ↦
        h ((K i : ℤ) - (g j : ℤ))).det * canonBotMinor h L γ) = 0
  rw [hdet, pow_succ, mul_smul, Units.neg_smul, one_smul, smul_neg, neg_add_cancel]

private theorem hookBlockLowerPart_add_cross_eq_zero {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {α γ b d' : ℕ}
    (hα : 1 ≤ α) (hγ : 1 ≤ γ) (hb : b < n' + 1) (hd' : d' < n' + 1) :
    hookBlockLowerPart h K L (hookColSeq (n' + 1) α b) (hookColSeq (n' + 1 + m) γ (d' + m)) +
      hookBlockLowerPart h K L (hookColSeq (n' + 1) α d') (hookColSeq (n' + 1 + m) γ (b + m)) =
        0 := by
  rcases lt_trichotomy d' b with hlt | rfl | hgt
  · exact hookBlockLowerPart_add_cross_lt h K L hα hγ hb hlt
  · have hzero : hookBlockLowerPart h K L
        (hookColSeq (n' + 1) α d') (hookColSeq (n' + 1 + m) γ (d' + m)) = 0 := by
      refine hookBlockLowerPart_eq_zero_of_forall_mem_range h K L _ _ fun q ↦ ?_
      have hlt := hookColSeq_lt_of_lt hα hd' (by simp : (q.castSucc : ℕ) < n' + 1 - 1)
      refine (mem_range_hookColSeq_lt_iff hγ (by omega) (by omega)).mpr fun heq ↦ ?_
      rw [hookColSeq_apply, ite_eq_right (by omega : α ≠ 0)] at heq
      simp only [Fin.val_castSucc] at heq; split_ifs at heq <;> omega
    rw [hzero, add_zero]
  · rw [add_comm]; exact hookBlockLowerPart_add_cross_lt h K L hα hγ hd' hgt

theorem hookBlockDet_prop33_1 {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {a b c d : ℕ} (ham : m + 1 ≤ a) (hdm : m ≤ d)
    (hc : 1 ≤ c) (hb : b < n' + 1) (hd : d < n' + 1 + m) :
    hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) +
      hookBlockDet h K L (hookColSeq (n' + 1) (c + m) b) (hookColSeq (n' + 1 + m) (a - m) d) +
      hookBlockDet h K L (hookColSeq (n' + 1) a (d - m)) (hookColSeq (n' + 1 + m) c (b + m)) +
      hookBlockDet h K L (hookColSeq (n' + 1) (c + m) (d - m))
        (hookColSeq (n' + 1 + m) (a - m) (b + m)) = 0 := by
  let d' := d - m
  have hd_eq : d = d' + m := (Nat.sub_add_cancel hdm).symm
  have hd'_lt : d' < n' + 1 := by omega
  rw [hd_eq, Nat.add_sub_cancel, hookBlockDet_succ_eq_sum, hookBlockDet_succ_eq_sum,
    hookBlockDet_succ_eq_sum, hookBlockDet_succ_eq_sum]
  have hL1 := hookBlockLowerPart_add_cross_eq_zero h K L (by omega) hc hb hd'_lt (α := a) (γ := c)
  have hL2 := hookBlockLowerPart_add_cross_eq_zero h K L (by omega) (by omega) hb hd'_lt
    (α := c + m) (γ := a - m)
  have hR1 := hookBlockLastPart_add_swap_eq_zero h K L (b := b) (d := d' + m)
    (α₁ := a) (γ₁ := c) (α₂ := c + m) (γ₂ := a - m)
    (by omega) hc (by omega) (by omega) (by omega) (by omega)
  have hR2 := hookBlockLastPart_add_swap_eq_zero h K L (b := d') (d := b + m)
    (α₁ := a) (γ₁ := c) (α₂ := c + m) (γ₂ := a - m)
    (by omega) hc (by omega) (by omega) (by omega) (by omega)
  calc
    _ = (hookBlockLowerPart h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c (d' + m)) +
          hookBlockLowerPart h K L (hookColSeq (n' + 1) a d') (hookColSeq (n' + 1 + m) c (b + m))) +
        (hookBlockLowerPart h K L (hookColSeq (n' + 1) (c + m) b)
            (hookColSeq (n' + 1 + m) (a - m) (d' + m)) +
          hookBlockLowerPart h K L (hookColSeq (n' + 1) (c + m) d')
            (hookColSeq (n' + 1 + m) (a - m) (b + m))) +
        (hookBlockLastPart h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c (d' + m)) +
          hookBlockLastPart h K L (hookColSeq (n' + 1) (c + m) b)
            (hookColSeq (n' + 1 + m) (a - m) (d' + m))) +
        (hookBlockLastPart h K L (hookColSeq (n' + 1) a d') (hookColSeq (n' + 1 + m) c (b + m)) +
          hookBlockLastPart h K L (hookColSeq (n' + 1) (c + m) d')
            (hookColSeq (n' + 1 + m) (a - m) (b + m))) := by ring
    _ = 0 := by rw [hL1, hL2, hR1, hR2]; ring

theorem hookBlockDet_prop33_2 {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {a b c d : ℕ} (ham : m + 1 ≤ a) (hd : d < m)
    (hc : 1 ≤ c) (hb : b < n' + 1) :
    hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) +
      hookBlockDet h K L (hookColSeq (n' + 1) (c + m) b) (hookColSeq (n' + 1 + m) (a - m) d) =
        0 := by
  have hL1 := hookBlockLowerPart_eq_zero_of_lt_m h K L (α := a) (γ := c) (by omega)
    (Or.inr ⟨hc, hd⟩) hb
  have hL2 := hookBlockLowerPart_eq_zero_of_lt_m h K L (α := c + m) (γ := a - m) (by omega)
    (Or.inr ⟨by omega, hd⟩) hb
  rw [hookBlockDet_succ_eq_sum, hookBlockDet_succ_eq_sum, hL1, hL2, zero_add, zero_add]
  exact hookBlockLastPart_add_swap_eq_zero h K L (α₁ := a) (γ₁ := c) (α₂ := c + m) (γ₂ := a - m)
    (by omega) hc (by omega) (by omega) (by omega) (by omega)

theorem hookBlockDet_prop33_3 {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {a b c d : ℕ}
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hdm : m ≤ d) (hc : 1 ≤ c)
    (hb : b < n' + 1) (hd : d < n' + 1 + m) :
    hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) +
      hookBlockDet h K L (hookColSeq (n' + 1) a (d - m)) (hookColSeq (n' + 1 + m) c (b + m)) =
        0 := by
  let d' := d - m
  have hd_eq : d = d' + m := (Nat.sub_add_cancel hdm).symm
  have hd'_lt : d' < n' + 1 := by omega
  have hR1 : hookBlockLastPart h K L
      (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) = 0 := by
    rw [hookBlockLastPart_def, hookColSeq_last ha1,
      seqBotMinor_eq_zero_of_mem_range h L
        ((mem_range_hookColSeq_lt_iff hc (by omega) (by omega)).mpr (by omega)), mul_zero]
  have hR2 : hookBlockLastPart h K L
      (hookColSeq (n' + 1) a d') (hookColSeq (n' + 1 + m) c (b + m)) = 0 := by
    rw [hookBlockLastPart_def, hookColSeq_last ha1,
      seqBotMinor_eq_zero_of_mem_range h L
        ((mem_range_hookColSeq_lt_iff hc (by omega) (by omega)).mpr (by omega)), mul_zero]
  rw [hookBlockDet_succ_eq_sum, hookBlockDet_succ_eq_sum, hR1, hR2, add_zero, add_zero, hd_eq,
    Nat.add_sub_cancel]
  exact hookBlockLowerPart_add_cross_eq_zero h K L ha1 hc hb hd'_lt

theorem hookBlockDet_prop33_4 {n' m : ℕ} (h : ℤ → R) (K : Fin n' → ℕ)
    (L : Fin (n' + 1 + m + 1) → ℕ) {a b c d : ℕ}
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hd : d < m) (hc : 1 ≤ c) (hne : a + d ≠ m) (hb : b < n' + 1) :
    hookBlockDet h K L (hookColSeq (n' + 1) a b) (hookColSeq (n' + 1 + m) c d) = 0 := by
  have hd_lt : d < n' + 1 + m := by omega
  rw [hookBlockDet_eq_sum_filter]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exfalso
  have hmem : hookColSeq (n' + 1) a b q ∈ Set.range (hookColSeq (n' + 1 + m) c d) := by
    by_cases hqlast : (q : ℕ) < n'
    · have hlt := hookColSeq_lt_of_lt ha1 hb (by omega : (q : ℕ) < n' + 1 - 1)
      exact (mem_range_hookColSeq_lt_iff hc hd_lt (by omega)).mpr (by omega)
    · rw [show q = Fin.last n' from Fin.ext (by simp; omega), hookColSeq_last ha1]
      exact (mem_range_hookColSeq_lt_iff hc hd_lt (by omega)).mpr (by omega)
  obtain ⟨t, ht⟩ := hmem
  exact hq t ht.symm

/-- **Proposition 3.3 (1)** (`\label{abcd}`, `\eqref{abcd1}`): four-term relation for `a ≥ m + 1`,
`d ≥ m` (valid for all `m ≥ 0`, `b, d : ℕ`). -/
theorem xiHookSum_prop33_1 (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ)
    {a c d : ℕ} (ham : m + 1 ≤ a) (hdm : m ≤ d) (hc : 1 ≤ c) (b : ℕ) :
    xiHookSum h K L a b c d + xiHookSum h K L (c + m) b (a - m) d +
      xiHookSum h K L a (d - m) c (b + m) +
      xiHookSum h K L (c + m) (d - m) (a - m) (b + m) = 0 := by
  by_cases hb : b < n
  · by_cases hd : d < n + m
    · rcases n with _ | n'; · exact absurd hn (by omega)
      let K' : Fin n' → ℕ := K
      change xiHookSum (n := n' + 1) h K' L a b c d +
          xiHookSum (n := n' + 1) h K' L (c + m) b (a - m) d +
          xiHookSum (n := n' + 1) h K' L a (d - m) c (b + m) +
          xiHookSum (n := n' + 1) h K' L (c + m) (d - m) (a - m) (b + m) = 0
      rw [xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr hd),
        xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr hd),
        xiHookSum_eq_hookBlockDet h K' L (Or.inr (by omega)) (Or.inr (by omega)),
        xiHookSum_eq_hookBlockDet h K' L (Or.inr (by omega)) (Or.inr (by omega))]
      exact hookBlockDet_prop33_1 h K' L ham hdm hc hb hd
    · have hdle := Nat.le_of_not_lt hd
      rw [xiHookSum_eq_zero_of_right_le h hneg K L a b hc hdle,
        xiHookSum_eq_zero_of_right_le h hneg K L (c + m) b (by omega) hdle,
        xiHookSum_eq_zero_of_left_le h hneg hn K L (by omega) (by omega),
        xiHookSum_eq_zero_of_left_le h hneg hn K L (by omega) (by omega),
        add_zero, add_zero, add_zero]
  · have hble := Nat.le_of_not_lt hb
    rw [xiHookSum_eq_zero_of_left_le h hneg hn K L (by omega) hble,
      xiHookSum_eq_zero_of_left_le h hneg hn K L (by omega) hble,
      xiHookSum_eq_zero_of_right_le h hneg K L a (d - m) hc (by omega),
      xiHookSum_eq_zero_of_right_le h hneg K L (c + m) (d - m) (by omega) (by omega),
      add_zero, add_zero, add_zero]

/-- **Proposition 3.3 (2)** (`\label{abcd}`, `\eqref{abcd2}`): two-term relation for `a ≥ m + 1`,
`0 ≤ d ≤ m - 1` (valid for all `b : ℕ`). -/
theorem xiHookSum_prop33_2 (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ)
    {a c d : ℕ} (ham : m + 1 ≤ a) (hd : d < m) (hc : 1 ≤ c) (b : ℕ) :
    xiHookSum h K L a b c d + xiHookSum h K L (c + m) b (a - m) d = 0 := by
  by_cases hb : b < n
  · rcases n with _ | n'; · exact absurd hn (by omega)
    let K' : Fin n' → ℕ := K
    change xiHookSum (n := n' + 1) h K' L a b c d +
        xiHookSum (n := n' + 1) h K' L (c + m) b (a - m) d = 0
    rw [xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr (by omega)),
      xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr (by omega))]
    exact hookBlockDet_prop33_2 h K' L ham hd hc hb
  · have hble := Nat.le_of_not_lt hb
    rw [xiHookSum_eq_zero_of_left_le h hneg hn K L (by omega) hble,
      xiHookSum_eq_zero_of_left_le h hneg hn K L (by omega) hble, add_zero]

/-- **Proposition 3.3 (3)** (`\label{abcd}`, `\eqref{abcd3}`): two-term relation for `1 ≤ a ≤ m`,
`d ≥ m` (valid for all `b, d : ℕ`). -/
theorem xiHookSum_prop33_3 (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ)
    {a c d : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) (hdm : m ≤ d) (hc : 1 ≤ c) (b : ℕ) :
    xiHookSum h K L a b c d + xiHookSum h K L a (d - m) c (b + m) = 0 := by
  by_cases hb : b < n
  · by_cases hd : d < n + m
    · rcases n with _ | n'; · exact absurd hn (by omega)
      let K' : Fin n' → ℕ := K
      change xiHookSum (n := n' + 1) h K' L a b c d +
          xiHookSum (n := n' + 1) h K' L a (d - m) c (b + m) = 0
      rw [xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr hd),
        xiHookSum_eq_hookBlockDet h K' L (Or.inr (by omega)) (Or.inr (by omega))]
      exact hookBlockDet_prop33_3 h K' L ha1 ham hdm hc hb hd
    · have hdle := Nat.le_of_not_lt hd
      rw [xiHookSum_eq_zero_of_right_le h hneg K L a b hc hdle,
        xiHookSum_eq_zero_of_left_le h hneg hn K L ha1 (by omega), add_zero]
  · have hble := Nat.le_of_not_lt hb
    rw [xiHookSum_eq_zero_of_left_le h hneg hn K L ha1 hble,
      xiHookSum_eq_zero_of_right_le h hneg K L a (d - m) hc (by omega), add_zero]

/-- **Proposition 3.3 (4)** (`\label{abcd}`, `\eqref{abcd4}`): single-term vanishing for
`1 ≤ a ≤ m`, `0 ≤ d ≤ m - 1`, `a + d ≠ m` (valid for all `b : ℕ`). -/
theorem xiHookSum_prop33_4 (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ)
    {a c d : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) (hd : d < m) (hc : 1 ≤ c)
    (hne : a + d ≠ m) (b : ℕ) :
    xiHookSum h K L a b c d = 0 := by
  by_cases hb : b < n
  · rcases n with _ | n'; · exact absurd hn (by omega)
    let K' : Fin n' → ℕ := K
    change xiHookSum (n := n' + 1) h K' L a b c d = 0
    rw [xiHookSum_eq_hookBlockDet h K' L (Or.inr hb) (Or.inr (by omega))]
    exact hookBlockDet_prop33_4 h K' L ha1 ham hd hc hne hb
  · exact xiHookSum_eq_zero_of_left_le h hneg hn K L ha1 (Nat.le_of_not_lt hb) c d

/-- Concrete witness (`Section 3`, `lines 252–282`) at $n = 3, m = 1$ showing that
$\xi(H^1_2, H^1_1)$ (`(a, b, c, d) = (2, 2, 2, 1)`) and $\xi(H^2_2, H^0_1)$
(`(a, b, c, d) = (3, 2, 1, 1)`) are not proportional (neither equal nor opposite): for
$K = (1, 3)$, $L = (0, 1, 2, 3, 5)$, and $h_k = \delta_{k,0} + \delta_{k,-1}$,
$\xi(H^1_2, H^1_1) = -1$ while $\xi(H^2_2, H^0_1) = 0$. -/
theorem xiHookSum_nonproportional_witness [Nontrivial R] :
    let h : ℤ → R := fun k ↦ if k = 0 ∨ k = -1 then 1 else 0
    let K : Fin 2 → ℕ := ![1, 3]
    let L : Fin 5 → ℕ := ![0, 1, 2, 3, 5]
    xiHookSum (n := 3) (m := 1) h K L 2 2 2 1 ≠ xiHookSum (n := 3) (m := 1) h K L 3 2 1 1 ∧
      xiHookSum (n := 3) (m := 1) h K L 2 2 2 1 ≠ -xiHookSum (n := 3) (m := 1) h K L 3 2 1 1 := by
  dsimp only
  let h : ℤ → R := fun k ↦ if k = 0 ∨ k = -1 then 1 else 0
  let K : Fin 2 → ℕ := ![1, 3]
  let L : Fin 5 → ℕ := ![0, 1, 2, 3, 5]
  have hh0 : h 0 = 1 := ite_eq_left (Or.inl rfl)
  have hhm1 : h (-1) = 1 := ite_eq_left (Or.inr rfl)
  have hhne : ∀ {k : ℤ}, ¬(k = 0 ∨ k = -1) → h k = 0 := fun hk ↦ ite_eq_right hk
  have hr0_zero : seqSkewDet h (L ∘ (0 : Fin 5).succAbove) (hookSeq 2 1) = 0 := by
    change (Matrix.of fun i j : Fin 4 ↦
      h ((padSeq 4 (le_max_left 4 2) (L ∘ (0 : Fin 5).succAbove) i : ℤ) -
        (padSeq 4 (le_max_right 4 2) (hookSeq 2 1) j : ℤ))).det = 0
    refine Matrix.det_eq_zero_of_column_eq_zero (0 : Fin 4) fun i ↦ ?_
    simp only [Matrix.of_apply]
    have hc0 : padSeq 4 (le_max_right 4 2) (hookSeq 2 1) 0 = 0 := rfl
    rw [hc0]
    apply hhne
    fin_cases i <;> decide
  have hl1 : seqSkewDet h (Fin.snoc K (L 1)) (hookSeq 2 2) = 0 := by
    rw [seqSkewDet_eq_det]
    exact Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 2) (funext fun _ ↦ rfl)
  have hl3 : seqSkewDet h (Fin.snoc K (L 3)) (hookSeq 2 2) = 0 := by
    rw [seqSkewDet_eq_det]
    exact Matrix.det_zero_of_row_eq (by decide : (1 : Fin 3) ≠ 2) (funext fun _ ↦ rfl)
  have hl4 : seqSkewDet h (Fin.snoc K (L 4)) (hookSeq 2 2) = 0 := by
    rw [seqSkewDet_eq_det]
    refine Matrix.det_eq_zero_of_row_eq_zero (2 : Fin 3) fun j ↦ ?_
    simp only [Matrix.of_apply]
    have hk2 : (Fin.snoc K (L 4) : Fin 3 → ℕ) 2 = 5 := rfl
    rw [hk2]
    apply hhne
    fin_cases j <;> decide
  have hl2 : seqSkewDet h (Fin.snoc K (L 2)) (hookSeq 2 2) = -1 := by
    rw [seqSkewDet_eq_det, Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    have hk0 : (Fin.snoc K (L 2) : Fin 3 → ℕ) 0 = 1 := rfl
    have hk1 : (Fin.snoc K (L 2) : Fin 3 → ℕ) 1 = 3 := rfl
    have hk2 : (Fin.snoc K (L 2) : Fin 3 → ℕ) 2 = 2 := rfl
    have hh_0 : hookSeq 2 2 0 = 1 := rfl
    have hh_1 : hookSeq 2 2 1 = 2 := rfl
    have hh_2 : hookSeq 2 2 2 = 4 := rfl
    rw [hk0, hk1, hk2, hh_0, hh_1, hh_2]
    simp only [Nat.cast_ofNat, Nat.cast_one, sub_self,
      show (1 : ℤ) - 2 = -1 from rfl, show (3 : ℤ) - 4 = -1 from rfl, hh0, hhm1,
      hhne (by decide : ¬((1 : ℤ) - 4 = 0 ∨ (1 : ℤ) - 4 = -1)),
      hhne (by decide : ¬((3 : ℤ) - 1 = 0 ∨ (3 : ℤ) - 1 = -1)),
      hhne (by decide : ¬((3 : ℤ) - 2 = 0 ∨ (3 : ℤ) - 2 = -1)),
      hhne (by decide : ¬((2 : ℤ) - 1 = 0 ∨ (2 : ℤ) - 1 = -1)),
      hhne (by decide : ¬((2 : ℤ) - 4 = 0 ∨ (2 : ℤ) - 4 = -1))]
    ring
  have hr2 : seqSkewDet h (L ∘ (2 : Fin 5).succAbove) (hookSeq 2 1) = 1 := by
    change (Matrix.of fun i j : Fin 4 ↦
      h ((padSeq 4 (le_max_left 4 2) (L ∘ (2 : Fin 5).succAbove) i : ℤ) -
        (padSeq 4 (le_max_right 4 2) (hookSeq 2 1) j : ℤ))).det = 1
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.of_apply, Fin.succAbove_zero, Fin.val_zero,
      Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      pow_zero, pow_one, pow_two, show (-1 : R) ^ 3 = -1 by norm_num,
      one_mul, neg_mul]
    have hr0 : padSeq 4 (le_max_left 4 2) (L ∘ (2 : Fin 5).succAbove) 0 = 0 := rfl
    have hc0 : padSeq 4 (le_max_right 4 2) (hookSeq 2 1) 0 = 0 := rfl
    have hc1 : padSeq 4 (le_max_right 4 2) (hookSeq 2 1) 1 = 1 := rfl
    have hc2 : padSeq 4 (le_max_right 4 2) (hookSeq 2 1) 2 = 3 := rfl
    have hc3 : padSeq 4 (le_max_right 4 2) (hookSeq 2 1) 3 = 5 := rfl
    rw [hr0, hc0, hc1, hc2, hc3]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_self,
      show (0 : ℤ) - 1 = -1 from rfl, hh0, hhm1,
      hhne (by decide : ¬((0 : ℤ) - 3 = 0 ∨ (0 : ℤ) - 3 = -1)),
      hhne (by decide : ¬((0 : ℤ) - 5 = 0 ∨ (0 : ℤ) - 5 = -1)),
      zero_mul, neg_zero, add_zero, one_mul]
    have hminor01 :
        ((Matrix.of fun i j : Fin 4 ↦
          h ((padSeq 4 (le_max_left 4 2) (L ∘ (2 : Fin 5).succAbove) i : ℤ) -
            (padSeq 4 (le_max_right 4 2) (hookSeq 2 1) j : ℤ))).submatrix
          Fin.succ (1 : Fin 4).succAbove).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 3) fun j ↦ ?_
      simp only [Matrix.submatrix_apply, Matrix.of_apply,
        show Fin.succ (0 : Fin 3) = (1 : Fin 4) from rfl]
      have hr1 : padSeq 4 (le_max_left 4 2) (L ∘ (2 : Fin 5).succAbove) 1 = 1 := rfl
      rw [hr1]
      apply hhne
      fin_cases j <;> decide
    rw [hminor01, neg_zero, add_zero, Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Matrix.of_apply,
      show Fin.succ (0 : Fin 3) = (1 : Fin 4) from rfl,
      show Fin.succ (1 : Fin 3) = (2 : Fin 4) from rfl,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
    have hr1 : padSeq 4 (le_max_left 4 2) (L ∘ (2 : Fin 5).succAbove) 1 = 1 := rfl
    have hr2' : padSeq 4 (le_max_left 4 2) (L ∘ (2 : Fin 5).succAbove) 2 = 3 := rfl
    have hr3 : padSeq 4 (le_max_left 4 2) (L ∘ (2 : Fin 5).succAbove) 3 = 5 := rfl
    rw [hr1, hr2', hr3, hc1, hc2, hc3]
    simp only [Nat.cast_one, Nat.cast_ofNat, sub_self, hh0,
      hhne (by decide : ¬((1 : ℤ) - 3 = 0 ∨ (1 : ℤ) - 3 = -1)),
      hhne (by decide : ¬((1 : ℤ) - 5 = 0 ∨ (1 : ℤ) - 5 = -1)),
      hhne (by decide : ¬((3 : ℤ) - 1 = 0 ∨ (3 : ℤ) - 1 = -1)),
      hhne (by decide : ¬((3 : ℤ) - 5 = 0 ∨ (3 : ℤ) - 5 = -1)),
      hhne (by decide : ¬((5 : ℤ) - 1 = 0 ∨ (5 : ℤ) - 1 = -1)),
      hhne (by decide : ¬((5 : ℤ) - 3 = 0 ∨ (5 : ℤ) - 3 = -1))]
    ring
  have hl_other_zero : ∀ i : Fin 5, seqSkewDet h (Fin.snoc K (L i)) (hookSeq 3 2) = 0 := by
    intro i
    rw [seqSkewDet_eq_det]
    refine Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 3) fun j ↦ ?_
    simp only [Matrix.of_apply]
    have hk1 : (Fin.snoc K (L i) : Fin 3 → ℕ) 1 = 3 := rfl
    rw [hk1]
    apply hhne
    fin_cases j <;> decide
  have h1 : xiHookSum (n := 3) (m := 1) h K L 2 2 2 1 = -1 := by
    rw [xiHookSum_def, Fin.sum_univ_five]
    simp only [seqSkewHook_of_ne_zero _ _ (by decide : (2 : ℕ) ≠ 0),
      hr0_zero, hl1, hl2, hr2, hl3, hl4]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show ((4 : Fin 5) : ℕ) = 4 from rfl]
    ring
  have h2 : xiHookSum (n := 3) (m := 1) h K L 3 2 1 1 = 0 := by
    rw [xiHookSum_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [seqSkewHook_of_ne_zero _ _ (by decide : (3 : ℕ) ≠ 0),
      hl_other_zero i, mul_zero, zero_mul]
  change xiHookSum (n := 3) (m := 1) h K L 2 2 2 1 ≠ xiHookSum (n := 3) (m := 1) h K L 3 2 1 1 ∧
    xiHookSum (n := 3) (m := 1) h K L 2 2 2 1 ≠ -xiHookSum (n := 3) (m := 1) h K L 3 2 1 1
  rw [h1, h2, neg_zero]
  exact ⟨neg_ne_zero.mpr one_ne_zero, neg_ne_zero.mpr one_ne_zero⟩

end Relations

end Papers.arxiv_2504_08293
