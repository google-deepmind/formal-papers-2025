module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lindermayr, Kirk Pruhs, Andréa W.
   Richa, Tegan Wilson, "Indirect Coflow Scheduling", arXiv:2511.12854,
   https://arxiv.org/abs/2511.12854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12854.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Radix and Node-Folding Schedule Mechanics (Section 4)

This module defines the parameterized 4-phase mixed-radix + node-folding connection schedule
`MRConfig.schedule` and canonical time-expanded paths `MRConfig.mrPath` used to construct
integral uniform-demand routings for arbitrary `n ≥ 2` and `B > 0` without power-of-two or
integer-root assumptions.

- **Block 0** (`len0 = mf` steps): involutive folding `foldSwap` mapping `u ≥ M` to `u - M < M`.
- **Block 1** (`len1 = mr * (r - 1)` steps): cyclic top radix-`r` digit shifts `topShift`.
- **Block 2** (`len2 = k * mb * (b - 1)` steps): base-`b` digit shifts `digitShift` from MSB
  `k - 1` down to LSB `0`.
- **Block 3** (`len3 = mf` steps): involutive unfolding `foldSwap` mapping `v - M` to `v ≥ M`.

We also establish `mrPath_usesSchedule`, the per-block edge-usage characterizations
`block0_use_props` through `block3_use_props`, and the non-visiting lemma `mrPath_not_visit`.
-/

namespace Papers.arxiv_2511_12854

public section

/-- Parameters for the unified 4-phase mixed-radix + folding routing schedule on `n` nodes. -/
public structure MRConfig where
  /-- Number of nodes. -/
  n : ℕ
  /-- Base for the lower `k` digits. -/
  b : ℕ
  /-- Number of base-`b` digits. -/
  k : ℕ
  /-- Radix of the top digit (`1 ≤ r < b`), so `M = r * b ^ k` satisfies `M ≤ n < 2 * M`. -/
  r : ℕ
  /-- Replication factor for fold/unfold phases. -/
  mf : ℕ
  /-- Replication factor for top-digit shifts. -/
  mr : ℕ
  /-- Replication factor for base-`b` digit shifts. -/
  mb : ℕ
  hn : 2 ≤ n
  hb : 2 ≤ b
  hk : 1 ≤ k
  hr_pos : 1 ≤ r
  hr_lt : r < b
  hM_le : r * b ^ k ≤ n
  hn_lt : n < 2 * (r * b ^ k)
  hmf : 1 ≤ mf
  hmr : 1 ≤ mr
  hmb : 1 ≤ mb

namespace MRConfig

/-- Core folded index range `M = r * b ^ k`. -/
@[expose] public def M (c : MRConfig) : ℕ := c.r * c.b ^ c.k

/-- `c.M` equals `c.r * c.b ^ c.k`. -/
public theorem M_eq (c : MRConfig) : c.M = c.r * c.b ^ c.k := rfl

/-- Length of Block 0 (folding nodes `≥ M` onto `< M`). -/
@[expose] public def len0 (c : MRConfig) : ℕ := c.mf

/-- `c.len0` equals `c.mf`. -/
public theorem len0_eq (c : MRConfig) : c.len0 = c.mf := rfl

/-- Length of Block 1 (adjusting the top radix-`r` digit). -/
@[expose] public def len1 (c : MRConfig) : ℕ := c.mr * (c.r - 1)

/-- `c.len1` equals `c.mr * (c.r - 1)`. -/
public theorem len1_eq (c : MRConfig) : c.len1 = c.mr * (c.r - 1) := rfl

/-- Length of one digit sub-block in Block 2. -/
@[expose] public def digitLen (c : MRConfig) : ℕ := c.mb * (c.b - 1)

/-- `c.digitLen` equals `c.mb * (c.b - 1)`. -/
public theorem digitLen_eq (c : MRConfig) : c.digitLen = c.mb * (c.b - 1) := rfl

/-- Length of Block 2 (adjusting the `k` base-`b` digits from MSB to LSB). -/
@[expose] public def len2 (c : MRConfig) : ℕ := c.k * c.digitLen

/-- `c.len2` equals `c.k * c.digitLen`. -/
public theorem len2_eq (c : MRConfig) : c.len2 = c.k * c.digitLen := rfl

/-- Length of Block 3 (unfolding nodes `< M` back to `≥ M`). -/
@[expose] public def len3 (c : MRConfig) : ℕ := c.mf

/-- `c.len3` equals `c.mf`. -/
public theorem len3_eq (c : MRConfig) : c.len3 = c.mf := rfl

/-- Total makespan of the mixed-radix schedule. -/
@[expose] public def T (c : MRConfig) : ℕ := c.len0 + c.len1 + c.len2 + c.len3

/-- `c.T` equals `c.len0 + c.len1 + c.len2 + c.len3`. -/
public theorem T_eq (c : MRConfig) : c.T = c.len0 + c.len1 + c.len2 + c.len3 := rfl

/-- Total number of parallel path copies per ordered pair `(u, v)`. -/
@[expose] public def copies (c : MRConfig) : ℕ := c.mf * c.mr * c.mb * c.mf

/-- `c.copies` equals `c.mf * c.mr * c.mb * c.mf`. -/
public theorem copies_eq (c : MRConfig) : c.copies = c.mf * c.mr * c.mb * c.mf := rfl

public theorem M_pos (c : MRConfig) : 0 < c.M := by
  have hb : 0 < c.b := by have := c.hb; omega
  exact Nat.mul_pos (by have := c.hr_pos; omega) (Nat.pow_pos hb)

public theorem T_pos (c : MRConfig) : 0 < c.T := by
  dsimp only [T, len0]; have := c.hmf; omega

public theorem digitLen_pos (c : MRConfig) : 0 < c.digitLen := by
  dsimp only [digitLen]; have := c.hmb; have := c.hb; exact Nat.mul_pos (by omega) (by omega)

public theorem copies_pos (c : MRConfig) : 0 < c.copies := by
  dsimp only [copies]
  have h1 := c.hmf; have h2 := c.hmr; have h3 := c.hmb
  positivity

/-- Fold a node index `x : Fin c.n` into `[0, c.M)`. -/
@[expose] public def foldIdx (c : MRConfig) (x : Fin c.n) : ℕ :=
  if x.val < c.M then x.val else x.val - c.M

/-- For `x.val < c.M`, `c.foldIdx x = x.val`. -/
public theorem foldIdx_of_lt (c : MRConfig) {x : Fin c.n} (hx : x.val < c.M) :
    c.foldIdx x = x.val := by
  dsimp only [foldIdx]; simp only [hx, ↓reduceIte]

/-- For `c.M ≤ x.val`, `c.foldIdx x = x.val - c.M`. -/
public theorem foldIdx_of_ge (c : MRConfig) {x : Fin c.n} (hx : c.M ≤ x.val) :
    c.foldIdx x = x.val - c.M := by
  have hnot : ¬ x.val < c.M := not_lt.mpr hx
  dsimp only [foldIdx]; simp only [hnot, ↓reduceIte]

public theorem foldIdx_lt_M (c : MRConfig) (x : Fin c.n) : c.foldIdx x < c.M := by
  dsimp only [foldIdx]
  have hx := x.isLt
  have h2 : c.n < 2 * c.M := c.hn_lt
  split_ifs <;> omega

public theorem foldIdx_lt_n (c : MRConfig) (x : Fin c.n) : c.foldIdx x < c.n :=
  lt_of_lt_of_le (c.foldIdx_lt_M x) c.hM_le

/-- Recover `x` from `c.foldIdx x` and the indicator `decide (x.val < c.M)`. -/
public theorem eq_of_foldIdx_eq (c : MRConfig) {x y : Fin c.n}
    (hf : c.foldIdx x = c.foldIdx y)
    (hb : decide (x.val < c.M) = decide (y.val < c.M)) : x = y := by
  apply Fin.ext
  by_cases hx : x.val < c.M
  · have hy : y.val < c.M := of_decide_eq_true (hb ▸ decide_eq_true hx)
    simpa only [foldIdx, hx, hy, ↓reduceIte] using hf
  · have hy : ¬ y.val < c.M := of_decide_eq_false (hb ▸ decide_eq_false hx)
    simp only [foldIdx, hx, hy, ↓reduceIte] at hf
    omega

/-- Blend the upper digits (above `b^m`) of `a'` with the lower `m` base-`b` digits of `a`. -/
@[expose] public def blend (b m a a' : ℕ) : ℕ :=
  (a' / b ^ m) * b ^ m + a % b ^ m

public theorem blend_zero (b a a' : ℕ) : blend b 0 a a' = a' := by
  simp [blend, Nat.mod_one]

public theorem blend_lt_M (c : MRConfig) {m a a' : ℕ} (hm : m ≤ c.k) (ha' : a' < c.M) :
    blend c.b m a a' < c.M := by
  have hb_pos : 0 < c.b := by have := c.hb; omega
  have hbm_pos : 0 < c.b ^ m := Nat.pow_pos hb_pos
  have hM_eq : c.M = (c.r * c.b ^ (c.k - m)) * c.b ^ m := by
    dsimp only [M]
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hm]
  have hq_lt : a' / c.b ^ m < c.r * c.b ^ (c.k - m) := by
    rw [Nat.div_lt_iff_lt_mul hbm_pos, ← hM_eq]; exact ha'
  have hq_le : a' / c.b ^ m + 1 ≤ c.r * c.b ^ (c.k - m) := hq_lt
  have hrem : a % c.b ^ m < c.b ^ m := Nat.mod_lt a hbm_pos
  have hmul : (a' / c.b ^ m + 1) * c.b ^ m ≤ c.M := by
    rw [hM_eq]; exact Nat.mul_le_mul_right _ hq_le
  dsimp only [blend]
  nlinarith

public theorem blend_div (b m a a' : ℕ) (hb : 0 < b) :
    blend b m a a' / b ^ m = a' / b ^ m := by
  have hbm : 0 < b ^ m := Nat.pow_pos hb
  dsimp only [blend]
  rw [Nat.mul_comm (a' / b ^ m) (b ^ m), Nat.mul_add_div hbm,
    Nat.div_eq_of_lt (Nat.mod_lt a hbm), Nat.add_zero]

public theorem blend_mod (b m a a' : ℕ) :
    blend b m a a' % b ^ m = a % b ^ m := by
  dsimp only [blend]
  rw [Nat.mul_add_mod_self_right, Nat.mod_mod]

public theorem blend_mod_base (b m a a' : ℕ) (hm : 1 ≤ m) :
    blend b m a a' % b = a % b := by
  have hdvd : b ∣ b ^ m := dvd_pow_self b (by omega)
  have h1 : blend b m a a' % b = (blend b m a a' % b ^ m) % b := (Nat.mod_mod_of_dvd _ hdvd).symm
  rw [h1, blend_mod, Nat.mod_mod_of_dvd _ hdvd]

/-! ### Step Permutations (Involutions and Digit Shifts) -/

/-- Involutive folding swap pairing `x < n - M` with `x + M` and fixing `[n - M, M)`. -/
@[expose] public def foldSwap (c : MRConfig) (x : Fin c.n) : Fin c.n :=
  if _ : x.val < c.n - c.M then
    ⟨x.val + c.M, by omega⟩
  else if _ : c.M ≤ x.val then
    ⟨x.val - c.M, by have := x.isLt; have := c.M_pos; omega⟩
  else x

public theorem foldSwap_involutive (c : MRConfig) : Function.Involutive c.foldSwap := by
  intro x
  have hx := x.isLt
  have hM : c.M ≤ c.n := c.hM_le
  have h2M : c.n < 2 * c.M := c.hn_lt
  apply Fin.ext
  by_cases h1 : x.val < c.n - c.M
  · have h1' : (c.foldSwap x).val = x.val + c.M := by
      dsimp only [foldSwap]; simp only [h1, ↓reduceDIte]
    have h2 : ¬ (c.foldSwap x).val < c.n - c.M := by omega
    have h3 : c.M ≤ (c.foldSwap x).val := by omega
    conv_lhs => rw [foldSwap]
    simp only [h2, h3, ↓reduceDIte]
    rw [h1']; omega
  · by_cases h2 : c.M ≤ x.val
    · have h2' : (c.foldSwap x).val = x.val - c.M := by
        dsimp only [foldSwap]; simp only [h1, h2, ↓reduceDIte]
      have h3 : (c.foldSwap x).val < c.n - c.M := by omega
      conv_lhs => rw [foldSwap]
      simp only [h3, ↓reduceDIte]
      rw [h2']; omega
    · have hfix : c.foldSwap x = x := by dsimp only [foldSwap]; simp only [h1, h2, ↓reduceDIte]
      rw [hfix, hfix]

public theorem foldSwap_bijective (c : MRConfig) : Function.Bijective c.foldSwap :=
  c.foldSwap_involutive.bijective

public theorem foldSwap_of_ge_M (c : MRConfig) (x : Fin c.n) (hx : c.M ≤ x.val) :
    (c.foldSwap x).val = x.val - c.M := by
  have hlt : ¬ x.val < c.n - c.M := by
    have : c.n < 2 * c.M := c.hn_lt; omega
  dsimp only [foldSwap]
  simp only [hlt, hx, ↓reduceDIte]

public theorem foldSwap_of_sub_M (c : MRConfig) (x : Fin c.n) (hx : c.M ≤ x.val) :
    c.foldSwap ⟨x.val - c.M, by have := x.isLt; have := c.M_pos; omega⟩ = x := by
  have hlt : x.val - c.M < c.n - c.M := by have := x.isLt; omega
  apply Fin.ext
  dsimp only [foldSwap]
  simp only [hlt, ↓reduceDIte]
  omega

/-- Shift the top radix-`r` digit of `x < M` by `s` modulo `r`, fixing `x ≥ M`. -/
@[expose] public def topShift (c : MRConfig) (s : ℕ) (x : Fin c.n) : Fin c.n :=
  if _ : x.val < c.M then
    ⟨((x.val / c.b ^ c.k + s) % c.r) * c.b ^ c.k + x.val % c.b ^ c.k, by
      have hb_pos : 0 < c.b := by have := c.hb; omega
      have hbk : 0 < c.b ^ c.k := Nat.pow_pos hb_pos
      have hr : 0 < c.r := by have := c.hr_pos; omega
      have hq : (x.val / c.b ^ c.k + s) % c.r + 1 ≤ c.r := Nat.mod_lt _ hr
      have hrem : x.val % c.b ^ c.k < c.b ^ c.k := Nat.mod_lt _ hbk
      have hmul : ((x.val / c.b ^ c.k + s) % c.r + 1) * c.b ^ c.k ≤ c.M :=
        Nat.mul_le_mul_right _ hq
      have hle : c.M ≤ c.n := c.hM_le
      nlinarith⟩
  else x

private theorem topShift_lt_M (c : MRConfig) (s : ℕ) (x : Fin c.n) (hx : x.val < c.M) :
    (c.topShift s x).val < c.M := by
  dsimp only [topShift]
  simp only [hx, ↓reduceDIte]
  have hb_pos : 0 < c.b := by have := c.hb; omega
  have hbk : 0 < c.b ^ c.k := Nat.pow_pos hb_pos
  have hr : 0 < c.r := by have := c.hr_pos; omega
  have hq : (x.val / c.b ^ c.k + s) % c.r + 1 ≤ c.r := Nat.mod_lt _ hr
  have hrem : x.val % c.b ^ c.k < c.b ^ c.k := Nat.mod_lt _ hbk
  have hmul : ((x.val / c.b ^ c.k + s) % c.r + 1) * c.b ^ c.k ≤ c.M :=
    Nat.mul_le_mul_right _ hq
  nlinarith

private theorem topShift_val_of_lt (c : MRConfig) (s : ℕ) (x : Fin c.n) (hx : x.val < c.M) :
    (c.topShift s x).val = ((x.val / c.b ^ c.k + s) % c.r) * c.b ^ c.k + x.val % c.b ^ c.k := by
  dsimp only [topShift]; simp only [hx, ↓reduceDIte]

private theorem topShift_of_not_lt (c : MRConfig) (s : ℕ) (x : Fin c.n) (hx : ¬ x.val < c.M) :
    c.topShift s x = x := by
  dsimp only [topShift]; simp only [hx, ↓reduceDIte]

private theorem topShift_comp (c : MRConfig) (s₁ s₂ : ℕ) (x : Fin c.n) :
    c.topShift s₂ (c.topShift s₁ x) = c.topShift (s₁ + s₂) x := by
  have hb_pos : 0 < c.b := by have := c.hb; omega
  have hbk : 0 < c.b ^ c.k := Nat.pow_pos hb_pos
  apply Fin.ext
  by_cases hx : x.val < c.M
  · have hx1 : (c.topShift s₁ x).val < c.M := c.topShift_lt_M s₁ x hx
    rw [c.topShift_val_of_lt s₂ _ hx1, c.topShift_val_of_lt s₁ x hx,
      c.topShift_val_of_lt (s₁ + s₂) x hx]
    have hdiv : (((x.val / c.b ^ c.k + s₁) % c.r) * c.b ^ c.k + x.val % c.b ^ c.k) /
        c.b ^ c.k = (x.val / c.b ^ c.k + s₁) % c.r := by
      rw [Nat.mul_comm _ (c.b ^ c.k), Nat.mul_add_div hbk,
        Nat.div_eq_of_lt (Nat.mod_lt _ hbk), Nat.add_zero]
    rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  · rw [c.topShift_of_not_lt s₁ x hx, c.topShift_of_not_lt s₂ x hx,
      c.topShift_of_not_lt (s₁ + s₂) x hx]

private theorem topShift_zero (c : MRConfig) (x : Fin c.n) :
    c.topShift 0 x = x := by
  have hb_pos : 0 < c.b := by have := c.hb; omega
  have hbk : 0 < c.b ^ c.k := Nat.pow_pos hb_pos
  apply Fin.ext
  by_cases hx : x.val < c.M
  · rw [c.topShift_val_of_lt 0 x hx]
    have hq_lt : x.val / c.b ^ c.k < c.r := by
      rw [Nat.div_lt_iff_lt_mul hbk]; exact hx
    rw [Nat.add_zero, Nat.mod_eq_of_lt hq_lt, Nat.mul_comm, Nat.div_add_mod]
  · rw [c.topShift_of_not_lt 0 x hx]

private theorem topShift_mod (c : MRConfig) (s : ℕ) (x : Fin c.n) :
    c.topShift (s % c.r) x = c.topShift s x := by
  apply Fin.ext
  by_cases hx : x.val < c.M
  · rw [c.topShift_val_of_lt (s % c.r) x hx, c.topShift_val_of_lt s x hx, Nat.add_mod_mod]
  · rw [c.topShift_of_not_lt (s % c.r) x hx, c.topShift_of_not_lt s x hx]

public theorem topShift_bijective (c : MRConfig) (s : ℕ) :
    Function.Bijective (c.topShift s) := by
  have hr : 0 < c.r := by have := c.hr_pos; omega
  let invS : ℕ := c.r - s % c.r
  have hsum : (s + invS) % c.r = 0 := by
    have hlt : s % c.r < c.r := Nat.mod_lt s hr
    rw [Nat.add_mod]
    by_cases hs : s % c.r = 0
    · simp [hs, invS]
    · have hlt2 : c.r - s % c.r < c.r := by omega
      dsimp only [invS]
      rw [Nat.mod_eq_of_lt hlt2, show s % c.r + (c.r - s % c.r) = c.r by omega, Nat.mod_self]
  have hleft : Function.LeftInverse (c.topShift invS) (c.topShift s) := fun x ↦ by
    rw [c.topShift_comp, ← c.topShift_mod, hsum, c.topShift_zero]
  have hright : Function.RightInverse (c.topShift invS) (c.topShift s) := fun x ↦ by
    rw [c.topShift_comp, Nat.add_comm, ← c.topShift_mod, hsum, c.topShift_zero]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Shift base-`b` digit `j` (`j < k`) of `x < M` by `s` modulo `b`, fixing `x ≥ M`. -/
@[expose] public def digitShift (c : MRConfig) (j s : ℕ) (hj : j < c.k) (x : Fin c.n) : Fin c.n :=
  if _ : x.val < c.M then
    ⟨(x.val / c.b ^ (j + 1)) * c.b ^ (j + 1) +
        (((x.val / c.b ^ j) % c.b + s) % c.b) * c.b ^ j +
        x.val % c.b ^ j, by
      have hb_pos : 0 < c.b := by have := c.hb; omega
      have hbj : 0 < c.b ^ j := Nat.pow_pos hb_pos
      have hbj1 : 0 < c.b ^ (j + 1) := Nat.pow_pos hb_pos
      have hM_eq : c.M = (c.r * c.b ^ (c.k - (j + 1))) * c.b ^ (j + 1) := by
        dsimp only [M]
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hj]
      have hhi_lt : x.val / c.b ^ (j + 1) < c.r * c.b ^ (c.k - (j + 1)) := by
        rw [Nat.div_lt_iff_lt_mul hbj1, ← hM_eq]; exact ‹x.val < c.M›
      have hhi_le : x.val / c.b ^ (j + 1) + 1 ≤ c.r * c.b ^ (c.k - (j + 1)) := hhi_lt
      have hd_le : ((x.val / c.b ^ j) % c.b + s) % c.b + 1 ≤ c.b := Nat.mod_lt _ hb_pos
      have hlo_lt : x.val % c.b ^ j < c.b ^ j := Nat.mod_lt _ hbj
      have hpow : c.b ^ (j + 1) = c.b * c.b ^ j := by rw [pow_succ, Nat.mul_comm]
      have hmid : (((x.val / c.b ^ j) % c.b + s) % c.b) * c.b ^ j + x.val % c.b ^ j <
          c.b ^ (j + 1) := by
        rw [hpow]
        have h1 : (((x.val / c.b ^ j) % c.b + s) % c.b + 1) * c.b ^ j ≤ c.b * c.b ^ j :=
          Nat.mul_le_mul_right _ hd_le
        nlinarith
      have hmul : (x.val / c.b ^ (j + 1) + 1) * c.b ^ (j + 1) ≤ c.M := by
        rw [hM_eq]; exact Nat.mul_le_mul_right _ hhi_le
      have hle : c.M ≤ c.n := c.hM_le
      nlinarith⟩
  else x

private theorem digitShift_val_of_lt (c : MRConfig) (j s : ℕ) (hj : j < c.k) (x : Fin c.n)
    (hx : x.val < c.M) :
    (c.digitShift j s hj x).val =
      (x.val / c.b ^ (j + 1)) * c.b ^ (j + 1) +
        (((x.val / c.b ^ j) % c.b + s) % c.b) * c.b ^ j + x.val % c.b ^ j := by
  dsimp only [digitShift]; simp only [hx, ↓reduceDIte]

private theorem digitShift_of_not_lt (c : MRConfig) (j s : ℕ) (hj : j < c.k) (x : Fin c.n)
    (hx : ¬ x.val < c.M) : c.digitShift j s hj x = x := by
  dsimp only [digitShift]; simp only [hx, ↓reduceDIte]

private theorem digitShift_lt_M (c : MRConfig) (j s : ℕ) (hj : j < c.k) (x : Fin c.n)
    (hx : x.val < c.M) : (c.digitShift j s hj x).val < c.M := by
  rw [c.digitShift_val_of_lt j s hj x hx]
  have hb_pos : 0 < c.b := by have := c.hb; omega
  have hbj : 0 < c.b ^ j := Nat.pow_pos hb_pos
  have hbj1 : 0 < c.b ^ (j + 1) := Nat.pow_pos hb_pos
  have hM_eq : c.M = (c.r * c.b ^ (c.k - (j + 1))) * c.b ^ (j + 1) := by
    dsimp only [M]
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hj]
  have hhi_lt : x.val / c.b ^ (j + 1) < c.r * c.b ^ (c.k - (j + 1)) := by
    rw [Nat.div_lt_iff_lt_mul hbj1, ← hM_eq]; exact hx
  have hhi_le : x.val / c.b ^ (j + 1) + 1 ≤ c.r * c.b ^ (c.k - (j + 1)) := hhi_lt
  have hd_le : ((x.val / c.b ^ j) % c.b + s) % c.b + 1 ≤ c.b := Nat.mod_lt _ hb_pos
  have hlo_lt : x.val % c.b ^ j < c.b ^ j := Nat.mod_lt _ hbj
  have hpow : c.b ^ (j + 1) = c.b * c.b ^ j := by rw [pow_succ, Nat.mul_comm]
  have hmid : (((x.val / c.b ^ j) % c.b + s) % c.b) * c.b ^ j + x.val % c.b ^ j <
      c.b ^ (j + 1) := by
    rw [hpow]
    have h1 : (((x.val / c.b ^ j) % c.b + s) % c.b + 1) * c.b ^ j ≤ c.b * c.b ^ j :=
      Nat.mul_le_mul_right _ hd_le
    nlinarith
  have hmul : (x.val / c.b ^ (j + 1) + 1) * c.b ^ (j + 1) ≤ c.M := by
    rw [hM_eq]; exact Nat.mul_le_mul_right _ hhi_le
  nlinarith

private theorem digit_decomp (b j x : ℕ) :
    (x / b ^ (j + 1)) * b ^ (j + 1) + ((x / b ^ j) % b) * b ^ j + x % b ^ j = x := by
  have hpow : b ^ (j + 1) = b ^ j * b := pow_succ b j
  have hdiv : x / b ^ (j + 1) = (x / b ^ j) / b := by
    rw [hpow, Nat.div_div_eq_div_mul]
  calc
    (x / b ^ (j + 1)) * b ^ (j + 1) + ((x / b ^ j) % b) * b ^ j + x % b ^ j
      = (((x / b ^ j) / b) * b + (x / b ^ j) % b) * b ^ j + x % b ^ j := by
          rw [hdiv, hpow]; ring
    _ = (x / b ^ j) * b ^ j + x % b ^ j := by
          rw [Nat.mul_comm ((x / b ^ j) / b) b, Nat.div_add_mod]
    _ = x := by
          rw [Nat.mul_comm, Nat.div_add_mod]

private theorem digit_parts {b j hi d lo : ℕ} (hb : 0 < b) (hd : d < b) (hlo : lo < b ^ j) :
    (hi * b ^ (j + 1) + d * b ^ j + lo) / b ^ (j + 1) = hi ∧
    ((hi * b ^ (j + 1) + d * b ^ j + lo) / b ^ j) % b = d ∧
    (hi * b ^ (j + 1) + d * b ^ j + lo) % b ^ j = lo := by
  have hbj : 0 < b ^ j := Nat.pow_pos hb
  have hbj1 : 0 < b ^ (j + 1) := Nat.pow_pos hb
  have hpow : b ^ (j + 1) = b * b ^ j := by rw [pow_succ, Nat.mul_comm]
  have hrem_lt : d * b ^ j + lo < b ^ (j + 1) := by
    rw [hpow]
    have h1 : (d + 1) * b ^ j ≤ b * b ^ j := Nat.mul_le_mul_right _ hd
    nlinarith
  have heq : hi * b ^ (j + 1) + d * b ^ j + lo = (hi * b + d) * b ^ j + lo := by
    rw [hpow]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_assoc, Nat.mul_comm hi (b ^ (j + 1)), Nat.mul_add_div hbj1,
      Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  · rw [heq, Nat.mul_comm (hi * b + d) (b ^ j), Nat.mul_add_div hbj,
      Nat.div_eq_of_lt hlo, Nat.add_zero, Nat.mul_comm hi b,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hd]
  · rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlo]

private theorem digitShift_comp (c : MRConfig) (j s₁ s₂ : ℕ) (hj : j < c.k) (x : Fin c.n) :
    c.digitShift j s₂ hj (c.digitShift j s₁ hj x) = c.digitShift j (s₁ + s₂) hj x := by
  have hb_pos : 0 < c.b := by have := c.hb; omega
  have hbj : 0 < c.b ^ j := Nat.pow_pos hb_pos
  apply Fin.ext
  by_cases hx : x.val < c.M
  · have hx1 : (c.digitShift j s₁ hj x).val < c.M := c.digitShift_lt_M j s₁ hj x hx
    rw [c.digitShift_val_of_lt j s₂ hj _ hx1, c.digitShift_val_of_lt j s₁ hj x hx,
      c.digitShift_val_of_lt j (s₁ + s₂) hj x hx]
    have hparts := digit_parts (b := c.b) (j := j)
      (hi := x.val / c.b ^ (j + 1))
      (d := ((x.val / c.b ^ j) % c.b + s₁) % c.b)
      (lo := x.val % c.b ^ j)
      hb_pos (Nat.mod_lt _ hb_pos) (Nat.mod_lt _ hbj)
    rw [hparts.1, hparts.2.1, hparts.2.2, Nat.mod_add_mod,
      Nat.add_assoc (x.val / c.b ^ j % c.b)]
  · rw [c.digitShift_of_not_lt j s₁ hj x hx, c.digitShift_of_not_lt j s₂ hj x hx,
      c.digitShift_of_not_lt j (s₁ + s₂) hj x hx]

private theorem digitShift_zero (c : MRConfig) (j : ℕ) (hj : j < c.k) (x : Fin c.n) :
    c.digitShift j 0 hj x = x := by
  apply Fin.ext
  by_cases hx : x.val < c.M
  · rw [c.digitShift_val_of_lt j 0 hj x hx]
    simp only [Nat.add_zero, Nat.mod_mod]
    exact digit_decomp c.b j x.val
  · rw [c.digitShift_of_not_lt j 0 hj x hx]

private theorem digitShift_mod (c : MRConfig) (j s : ℕ) (hj : j < c.k) (x : Fin c.n) :
    c.digitShift j (s % c.b) hj x = c.digitShift j s hj x := by
  apply Fin.ext
  by_cases hx : x.val < c.M
  · rw [c.digitShift_val_of_lt j (s % c.b) hj x hx, c.digitShift_val_of_lt j s hj x hx,
      Nat.add_mod_mod]
  · rw [c.digitShift_of_not_lt j (s % c.b) hj x hx, c.digitShift_of_not_lt j s hj x hx]

public theorem digitShift_bijective (c : MRConfig) (j s : ℕ) (hj : j < c.k) :
    Function.Bijective (c.digitShift j s hj) := by
  have hb : 0 < c.b := by have := c.hb; omega
  let invS : ℕ := c.b - s % c.b
  have hsum : (s + invS) % c.b = 0 := by
    have hlt : s % c.b < c.b := Nat.mod_lt s hb
    rw [Nat.add_mod]
    by_cases hs : s % c.b = 0
    · simp [hs, invS]
    · have hlt2 : c.b - s % c.b < c.b := by omega
      dsimp only [invS]
      rw [Nat.mod_eq_of_lt hlt2, show s % c.b + (c.b - s % c.b) = c.b by omega, Nat.mod_self]
  have hleft : Function.LeftInverse (c.digitShift j invS hj) (c.digitShift j s hj) := fun x ↦ by
    rw [c.digitShift_comp, ← c.digitShift_mod, hsum, c.digitShift_zero]
  have hright : Function.RightInverse (c.digitShift j invS hj) (c.digitShift j s hj) := fun x ↦ by
    rw [c.digitShift_comp, Nat.add_comm, ← c.digitShift_mod, hsum, c.digitShift_zero]
  exact ⟨hleft.injective, hright.surjective⟩

/-! ### Schedule and Explicit Mixed-Radix Paths -/

/-- Underlying permutation of `Fin c.n` active at time step `t : Fin c.T`. -/
@[expose] public noncomputable def stepPerm (c : MRConfig) (t : Fin c.T) : Equiv.Perm (Fin c.n) :=
  if _ : t.val < c.len0 then
    Equiv.ofBijective c.foldSwap c.foldSwap_bijective
  else if _ : t.val < c.len0 + c.len1 then
    let s := (t.val - c.len0) / c.mr + 1
    Equiv.ofBijective (c.topShift s) (c.topShift_bijective s)
  else if h2 : t.val < c.len0 + c.len1 + c.len2 then
    let t' := t.val - (c.len0 + c.len1)
    let i := t' / c.digitLen
    let s := (t' % c.digitLen) / c.mb + 1
    have hi : i < c.k := Nat.div_lt_of_lt_mul (by
      have hpos : 0 < c.k * c.digitLen := Nat.mul_pos c.hk c.digitLen_pos
      have hlt : t' < c.k * c.digitLen := by dsimp only [t', len2] at h2 ⊢; omega
      rwa [Nat.mul_comm])
    have hj : c.k - 1 - i < c.k :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt c.hk Nat.one_pos)
    Equiv.ofBijective (c.digitShift (c.k - 1 - i) s hj) (c.digitShift_bijective _ s hj)
  else
    Equiv.ofBijective c.foldSwap c.foldSwap_bijective

/-- The 4-phase connection schedule for configuration `c`. -/
@[expose] public noncomputable def schedule (c : MRConfig) : ConnectionSchedule c.n c.T :=
  fun t ↦ StepMatching.ofPerm (c.stepPerm t)

/-- Node position at time `t ∈ {0, …, c.T}` along the canonical mixed-radix path for
`(u, v, cf, cr, cb, cu)`. -/
@[expose] public def mrNode (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf) (t : ℕ) : Fin c.n :=
  let a := c.foldIdx u
  let a' := c.foldIdx v
  if t < c.len0 then
    if t ≤ cf.val then u else ⟨a, c.foldIdx_lt_n u⟩
  else if t < c.len0 + c.len1 then
    let s1 := (a' / c.b ^ c.k + c.r - a / c.b ^ c.k) % c.r
    if s1 = 0 then ⟨a, c.foldIdx_lt_n u⟩
    else if t ≤ c.len0 + (s1 - 1) * c.mr + cr.val then ⟨a, c.foldIdx_lt_n u⟩
    else ⟨blend c.b c.k a a', lt_of_lt_of_le (c.blend_lt_M le_rfl (c.foldIdx_lt_M v)) c.hM_le⟩
  else if h2 : t < c.len0 + c.len1 + c.len2 then
    let t' := t - (c.len0 + c.len1)
    let i := t' / c.digitLen
    let loc := t' % c.digitLen
    have hi : i < c.k := Nat.div_lt_of_lt_mul (by
      have hpos : 0 < c.k * c.digitLen := Nat.mul_pos c.hk c.digitLen_pos
      have hlt : t' < c.k * c.digitLen := by dsimp only [t', len2] at h2 ⊢; omega
      rwa [Nat.mul_comm])
    let j := c.k - 1 - i
    have hj_lt : j < c.k :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt c.hk Nat.one_pos)
    have hj1 : j + 1 ≤ c.k := hj_lt
    have hj : j ≤ c.k := le_of_lt hj_lt
    let sd := ((a' / c.b ^ j) % c.b + c.b - (a / c.b ^ j) % c.b) % c.b
    if sd = 0 then
      ⟨blend c.b (j + 1) a a',
        lt_of_lt_of_le (c.blend_lt_M hj1 (c.foldIdx_lt_M v)) c.hM_le⟩
    else if loc ≤ (sd - 1) * c.mb + cb.val then
      ⟨blend c.b (j + 1) a a',
        lt_of_lt_of_le (c.blend_lt_M hj1 (c.foldIdx_lt_M v)) c.hM_le⟩
    else
      ⟨blend c.b j a a',
        lt_of_lt_of_le (c.blend_lt_M hj (c.foldIdx_lt_M v)) c.hM_le⟩
  else
    if t ≤ c.len0 + c.len1 + c.len2 + cu.val then ⟨a', c.foldIdx_lt_n v⟩ else v

/-- Action of `topShift` on `a < M` with shift `(a' / b^k + r - a / b^k) % r`. -/
private theorem topShift_blend (c : MRConfig) {a a' : ℕ} (ha : a < c.M) (ha' : a' < c.M) :
    let s1 := (a' / c.b ^ c.k + c.r - a / c.b ^ c.k) % c.r
    (c.topShift s1 ⟨a, lt_of_lt_of_le ha c.hM_le⟩).val = blend c.b c.k a a' := by
  have hb_pos : 0 < c.b := by have := c.hb; omega
  have hbk : 0 < c.b ^ c.k := Nat.pow_pos hb_pos
  have ha_q : a / c.b ^ c.k < c.r := (Nat.div_lt_iff_lt_mul hbk).mpr ha
  have ha'_q : a' / c.b ^ c.k < c.r := (Nat.div_lt_iff_lt_mul hbk).mpr ha'
  dsimp only
  rw [c.topShift_val_of_lt _ _ ha]
  dsimp only [blend]
  congr 1
  congr 1
  rw [Nat.add_mod_mod]
  have hsum : a / c.b ^ c.k + (a' / c.b ^ c.k + c.r - a / c.b ^ c.k) =
      a' / c.b ^ c.k + c.r := by
    generalize a / c.b ^ c.k = qa at ha_q ⊢
    generalize a' / c.b ^ c.k = qa' at ha'_q ⊢
    omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha'_q]

/-- When `s1 = 0`, `blend b k a a' = a`. -/
private theorem blend_eq_of_top_zero (c : MRConfig) {a a' : ℕ} (ha : a < c.M) (ha' : a' < c.M)
    (hs1 : (a' / c.b ^ c.k + c.r - a / c.b ^ c.k) % c.r = 0) :
    blend c.b c.k a a' = a := by
  have h := c.topShift_blend ha ha'
  dsimp only at h
  rw [hs1, c.topShift_zero] at h
  exact h.symm

/-- Action of `digitShift` on `blend b (j + 1) a a'` with digit shift `sd`. -/
private theorem digitShift_blend (c : MRConfig) {j a a' : ℕ} (hj : j < c.k) (ha' : a' < c.M) :
    let sd := ((a' / c.b ^ j) % c.b + c.b - (a / c.b ^ j) % c.b) % c.b
    (c.digitShift j sd hj
      ⟨blend c.b (j + 1) a a',
        lt_of_lt_of_le (c.blend_lt_M hj ha') c.hM_le⟩).val =
    blend c.b j a a' := by
  have hb_pos : 0 < c.b := by have := c.hb; omega
  have hbj : 0 < c.b ^ j := Nat.pow_pos hb_pos
  have hlt : blend c.b (j + 1) a a' < c.M := c.blend_lt_M hj ha'
  dsimp only
  rw [c.digitShift_val_of_lt j _ hj _ hlt]
  dsimp only
  have hhi : blend c.b (j + 1) a a' / c.b ^ (j + 1) = a' / c.b ^ (j + 1) :=
    blend_div c.b (j + 1) a a' hb_pos
  have hlo : blend c.b (j + 1) a a' % c.b ^ j = a % c.b ^ j := by
    have hdvd : c.b ^ j ∣ c.b ^ (j + 1) := by rw [pow_succ]; exact dvd_mul_right _ _
    rw [← Nat.mod_mod_of_dvd (blend c.b (j + 1) a a') hdvd, blend_mod,
      Nat.mod_mod_of_dvd a hdvd]
  have hdig : (blend c.b (j + 1) a a' / c.b ^ j) % c.b = (a / c.b ^ j) % c.b := by
    have hpow : c.b ^ (j + 1) = c.b * c.b ^ j := by rw [pow_succ, Nat.mul_comm]
    dsimp only [blend]
    have heq : (a' / c.b ^ (j + 1)) * c.b ^ (j + 1) + a % c.b ^ (j + 1) =
        c.b ^ j * ((a' / c.b ^ (j + 1)) * c.b) + a % c.b ^ (j + 1) := by
      rw [hpow]; ring
    rw [heq, Nat.mul_add_div hbj, Nat.mul_add_mod_self_right]
    have hmod_div : a % c.b ^ (j + 1) / c.b ^ j = (a / c.b ^ j) % c.b := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [hmod_div, Nat.mod_mod]
  rw [hhi, hlo, hdig, Nat.add_mod_mod]
  have hda : (a / c.b ^ j) % c.b < c.b := Nat.mod_lt _ hb_pos
  have hda' : (a' / c.b ^ j) % c.b < c.b := Nat.mod_lt _ hb_pos
  have hsum : (a / c.b ^ j) % c.b + ((a' / c.b ^ j) % c.b + c.b - (a / c.b ^ j) % c.b) =
      (a' / c.b ^ j) % c.b + c.b := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hda']
  have hpow : c.b ^ (j + 1) = c.b ^ j * c.b := pow_succ c.b j
  have hdiv : a' / c.b ^ (j + 1) = (a' / c.b ^ j) / c.b := by
    rw [hpow, Nat.div_div_eq_div_mul]
  dsimp only [blend]
  calc
    (a' / c.b ^ (j + 1)) * c.b ^ (j + 1) + ((a' / c.b ^ j) % c.b) * c.b ^ j + a % c.b ^ j
      = (((a' / c.b ^ j) / c.b) * c.b + (a' / c.b ^ j) % c.b) * c.b ^ j + a % c.b ^ j := by
          rw [hdiv, hpow]; ring
    _ = (a' / c.b ^ j) * c.b ^ j + a % c.b ^ j := by
          rw [Nat.mul_comm ((a' / c.b ^ j) / c.b) c.b, Nat.div_add_mod]

/-- When `sd = 0`, `blend b (j + 1) a a' = blend b j a a'`. -/
private theorem blend_succ_eq_of_digit_zero (c : MRConfig) {j a a' : ℕ} (hj : j < c.k)
    (ha' : a' < c.M) (hsd : ((a' / c.b ^ j) % c.b + c.b - (a / c.b ^ j) % c.b) % c.b = 0) :
    blend c.b (j + 1) a a' = blend c.b j a a' := by
  have h := c.digitShift_blend (a := a) hj ha'
  dsimp only at h
  rw [hsd, c.digitShift_zero] at h
  exact h

/-- `mrNode` at `t = 0` is `u`. -/
public theorem mrNode_zero (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf) :
    c.mrNode u v cf cr cb cu 0 = u := by
  have h0 : 0 < c.len0 := c.hmf
  simp only [mrNode, h0, ↓reduceIte, Nat.zero_le]

/-- `mrNode` at `t = c.len0` has value `c.foldIdx u`. -/
private theorem mrNode_len0 (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf) :
    (c.mrNode u v cf cr cb cu c.len0).val = c.foldIdx u := by
  dsimp only [mrNode]
  simp only [lt_irrefl, ↓reduceIte]
  by_cases h1 : c.len0 < c.len0 + c.len1
  · simp only [h1, ↓reduceIte]
    split_ifs with hs1 hle
    · rfl
    · rfl
    · exfalso; apply hle; omega
  · simp only [h1, ↓reduceIte]
    have hlen1 : c.len1 = 0 := by omega
    have hr1 : c.r = 1 := by
      dsimp only [len1] at hlen1
      rcases Nat.mul_eq_zero.mp hlen1 with hmr0 | hr0
      · have := c.hmr; omega
      · have := c.hr_pos; omega
    have hblend_eq : blend c.b c.k (c.foldIdx u) (c.foldIdx v) = c.foldIdx u := by
      apply c.blend_eq_of_top_zero (c.foldIdx_lt_M u) (c.foldIdx_lt_M v)
      rw [hr1, Nat.mod_one]
    have hlen2_pos : 0 < c.len2 := Nat.mul_pos c.hk c.digitLen_pos
    have h2 : c.len0 < c.len0 + c.len1 + c.len2 := by omega
    simp only [h2, ↓reduceDIte]
    have ht0 : c.len0 - (c.len0 + c.len1) = 0 := by omega
    have hkj : c.k - 1 - 0 + 1 = c.k := by have := c.hk; omega
    simp only [ht0, Nat.zero_div, Nat.zero_mod, hkj, Nat.zero_le, ↓reduceIte, hblend_eq]
    split_ifs <;> rfl

/-- `mrNode` at `t = c.len0 + c.len1` has value `blend c.b c.k (foldIdx u) (foldIdx v)`. -/
private theorem mrNode_len01 (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf) :
    (c.mrNode u v cf cr cb cu (c.len0 + c.len1)).val =
      blend c.b c.k (c.foldIdx u) (c.foldIdx v) := by
  have hlen2_pos : 0 < c.len2 := Nat.mul_pos c.hk c.digitLen_pos
  have h0 : ¬ c.len0 + c.len1 < c.len0 := by omega
  have h2 : c.len0 + c.len1 < c.len0 + c.len1 + c.len2 := by omega
  have hkj : c.k - 1 - 0 + 1 = c.k := by have := c.hk; omega
  dsimp only [mrNode]
  simp only [h0, lt_irrefl, h2, ↓reduceIte, ↓reduceDIte, Nat.sub_self, Nat.zero_div, Nat.zero_mod,
    hkj, Nat.zero_le]
  split_ifs <;> rfl

/-- `mrNode` at boundary `t = c.len0 + c.len1 + i * c.digitLen` (`i ≤ c.k`). -/
private theorem mrNode_block2_start (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf)
    {i : ℕ} (hi : i ≤ c.k) :
    (c.mrNode u v cf cr cb cu (c.len0 + c.len1 + i * c.digitLen)).val =
      blend c.b (c.k - i) (c.foldIdx u) (c.foldIdx v) := by
  have h0 : ¬ c.len0 + c.len1 + i * c.digitLen < c.len0 := by omega
  have h1 : ¬ c.len0 + c.len1 + i * c.digitLen < c.len0 + c.len1 := by omega
  dsimp only [mrNode]
  simp only [h0, h1, ↓reduceIte]
  by_cases hlt : i < c.k
  · have h2 : c.len0 + c.len1 + i * c.digitLen < c.len0 + c.len1 + c.len2 := by
      dsimp only [len2]
      have h1m : (i + 1) * c.digitLen ≤ c.k * c.digitLen := Nat.mul_le_mul_right _ hlt
      have hd := c.digitLen_pos
      nlinarith
    simp only [h2, ↓reduceDIte]
    have hsub : c.len0 + c.len1 + i * c.digitLen - (c.len0 + c.len1) = i * c.digitLen := by omega
    have hkj : c.k - 1 - i + 1 = c.k - i := by omega
    simp only [hsub, Nat.mul_div_cancel _ c.digitLen_pos, Nat.mul_mod_left, hkj, Nat.zero_le,
      ↓reduceIte]
    split_ifs <;> rfl
  · have hik : i = c.k := by omega
    subst hik
    have hnot2 : ¬ c.len0 + c.len1 + c.k * c.digitLen < c.len0 + c.len1 + c.len2 := by
      dsimp only [len2]; omega
    have hle : c.len0 + c.len1 + c.k * c.digitLen ≤ c.len0 + c.len1 + c.len2 + cu.val := by
      dsimp only [len2]; omega
    simp only [hnot2, ↓reduceDIte, hle, ↓reduceIte, Nat.sub_self, blend_zero]

/-- `mrNode` at `t = c.T` is `v`. -/
public theorem mrNode_end (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf) :
    c.mrNode u v cf cr cb cu c.T = v := by
  dsimp only [mrNode, T, len3]
  have hcu := cu.isLt
  have h0 : ¬ c.len0 + c.len1 + c.len2 + c.mf < c.len0 := by omega
  have h1 : ¬ c.len0 + c.len1 + c.len2 + c.mf < c.len0 + c.len1 := by omega
  have h2 : ¬ c.len0 + c.len1 + c.len2 + c.mf < c.len0 + c.len1 + c.len2 := by omega
  have h3 : ¬ c.len0 + c.len1 + c.len2 + c.mf ≤ c.len0 + c.len1 + c.len2 + cu.val := by omega
  simp only [h0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]

/-! ### Unified Per-Block Step Characterizations (Valid Edge + Tuple Constraints) -/

/-- Block 0 step analysis: proves both schedule validity and exact `(cf, u)` constraints on hops. -/
private theorem block0_step (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf)
    {t : Fin c.T} (h0 : t.val < c.len0) :
    let x := c.mrNode u v cf cr cb cu t.val
    let y := c.mrNode u v cf cr cb cu (t.val + 1)
    x = y ∨ (y = c.stepPerm t x ∧ cf.val = t.val ∧ u = x) := by
  have hx : c.mrNode u v cf cr cb cu t.val =
      if t.val ≤ cf.val then u else ⟨c.foldIdx u, c.foldIdx_lt_n u⟩ := by
    dsimp only [mrNode]; simp only [h0, ↓reduceIte]
  have hy : c.mrNode u v cf cr cb cu (t.val + 1) =
      if t.val + 1 ≤ cf.val then u else ⟨c.foldIdx u, c.foldIdx_lt_n u⟩ := by
    by_cases h0' : t.val + 1 < c.len0
    · dsimp only [mrNode]; simp only [h0', ↓reduceIte]
    · have hteq : t.val + 1 = c.len0 := by omega
      have hnot : ¬ c.len0 ≤ cf.val := by dsimp only [len0]; have := cf.isLt; omega
      rw [hteq]
      simp only [hnot, ↓reduceIte]
      exact Fin.ext (c.mrNode_len0 u v cf cr cb cu)
  dsimp only
  rw [hx, hy]
  by_cases hcf : t.val = cf.val
  · have hle : t.val ≤ cf.val := by omega
    have hgt : ¬ t.val + 1 ≤ cf.val := by omega
    simp only [hle, hgt, ↓reduceIte]
    by_cases hu : u.val < c.M
    · left; apply Fin.ext; dsimp only [foldIdx]; simp only [hu, ↓reduceIte]
    · right
      refine ⟨?_, hcf.symm, trivial⟩
      apply Fin.ext
      have hperm : (c.stepPerm t u).val = (c.foldSwap u).val := by
        dsimp only [stepPerm]; simp only [h0, ↓reduceDIte, Equiv.ofBijective_apply]
      rw [hperm, c.foldSwap_of_ge_M u (by omega)]
      dsimp only [foldIdx]; simp only [hu, ↓reduceIte]
  · left
    by_cases hlt : t.val < cf.val
    · have h1 : t.val ≤ cf.val := by omega
      have h2 : t.val + 1 ≤ cf.val := by omega
      simp only [h1, h2, ↓reduceIte]
    · have h1 : ¬ t.val ≤ cf.val := by omega
      have h2 : ¬ t.val + 1 ≤ cf.val := by omega
      simp only [h1, h2, ↓reduceIte]

/-- Block 1 step analysis: proves both schedule validity and exact `(cr, u, v)` constraints. -/
private theorem block1_step (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf)
    {t : Fin c.T} (h0 : ¬ t.val < c.len0) (h1 : t.val < c.len0 + c.len1) :
    let x := c.mrNode u v cf cr cb cu t.val
    let y := c.mrNode u v cf cr cb cu (t.val + 1)
    x = y ∨ (y = c.stepPerm t x ∧ cr.val = (t.val - c.len0) % c.mr ∧
      c.foldIdx u = x.val ∧ c.foldIdx v / c.b ^ c.k = y.val / c.b ^ c.k) := by
  let a := c.foldIdx u
  let a' := c.foldIdx v
  let s1 := (a' / c.b ^ c.k + c.r - a / c.b ^ c.k) % c.r
  have hx : (c.mrNode u v cf cr cb cu t.val).val =
      if s1 = 0 then a
      else if t.val ≤ c.len0 + (s1 - 1) * c.mr + cr.val then a
      else blend c.b c.k a a' := by
    dsimp only [mrNode, s1, a, a']; simp only [h0, h1, ↓reduceIte]; split_ifs <;> rfl
  have hy : (c.mrNode u v cf cr cb cu (t.val + 1)).val =
      if s1 = 0 then a
      else if t.val + 1 ≤ c.len0 + (s1 - 1) * c.mr + cr.val then a
      else blend c.b c.k a a' := by
    by_cases h1' : t.val + 1 < c.len0 + c.len1
    · have h0' : ¬ t.val + 1 < c.len0 := by omega
      dsimp only [mrNode, s1, a, a']; simp only [h0', h1', ↓reduceIte]; split_ifs <;> rfl
    · have hteq : t.val + 1 = c.len0 + c.len1 := by omega
      rw [hteq, c.mrNode_len01]
      by_cases hs1 : s1 = 0
      · simp only [hs1, ↓reduceIte]
        exact c.blend_eq_of_top_zero (c.foldIdx_lt_M u) (c.foldIdx_lt_M v) hs1
      · have hs1_lt : s1 < c.r := Nat.mod_lt _ (by have := c.hr_pos; omega)
        have hle_mr : (s1 - 1) * c.mr + cr.val < c.len1 := by
          dsimp only [len1]
          have hcr := cr.isLt
          have h1m : s1 * c.mr ≤ (c.r - 1) * c.mr := Nat.mul_le_mul_right _ (by omega)
          have h2m : (s1 - 1) * c.mr + c.mr = s1 * c.mr := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          rw [Nat.mul_comm c.mr (c.r - 1)]; omega
        have hnot : ¬ c.len0 + c.len1 ≤ c.len0 + (s1 - 1) * c.mr + cr.val := by omega
        simp only [hs1, hnot, ↓reduceIte]; rfl
  dsimp only
  by_cases hs1 : s1 = 0
  · left; apply Fin.ext; rw [hx, hy]; simp only [hs1, ↓reduceIte]
  · by_cases ht_eq : t.val = c.len0 + (s1 - 1) * c.mr + cr.val
    · right
      have hle : t.val ≤ c.len0 + (s1 - 1) * c.mr + cr.val := by omega
      have hgt : ¬ t.val + 1 ≤ c.len0 + (s1 - 1) * c.mr + cr.val := by omega
      have hx_val : (c.mrNode u v cf cr cb cu t.val).val = a := by
        rw [hx]; simp only [hs1, hle, ↓reduceIte]
      have hy_val : (c.mrNode u v cf cr cb cu (t.val + 1)).val = blend c.b c.k a a' := by
        rw [hy]; simp only [hs1, hgt, ↓reduceIte]
      have hx_eq : c.mrNode u v cf cr cb cu t.val = ⟨a, c.foldIdx_lt_n u⟩ := Fin.ext hx_val
      have hsub : t.val - c.len0 = (s1 - 1) * c.mr + cr.val := by omega
      have hs_eq : (t.val - c.len0) / c.mr + 1 = s1 := by
        rw [hsub, Nat.mul_comm (s1 - 1) c.mr, Nat.mul_add_div (by have := c.hmr; omega),
          Nat.div_eq_of_lt cr.isLt, Nat.add_zero]
        omega
      have hcr_eq : cr.val = (t.val - c.len0) % c.mr := by
        rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt cr.isLt]
      have hperm : (c.stepPerm t (c.mrNode u v cf cr cb cu t.val)).val =
          (c.topShift s1 ⟨a, c.foldIdx_lt_n u⟩).val := by
        dsimp only [stepPerm]
        simp only [h0, h1, ↓reduceDIte, Equiv.ofBijective_apply, hs_eq, hx_eq]
      refine ⟨Fin.ext ?_, hcr_eq, hx_val.symm, ?_⟩
      · rw [hy_val, hperm]
        exact (c.topShift_blend (c.foldIdx_lt_M u) (c.foldIdx_lt_M v)).symm
      · rw [hy_val, blend_div c.b c.k a a' (by have := c.hb; omega)]
    · left; apply Fin.ext; rw [hx, hy]
      by_cases hlt : t.val < c.len0 + (s1 - 1) * c.mr + cr.val
      · have ha1 : t.val ≤ c.len0 + (s1 - 1) * c.mr + cr.val := by omega
        have ha2 : t.val + 1 ≤ c.len0 + (s1 - 1) * c.mr + cr.val := by omega
        simp only [hs1, ha1, ha2, ↓reduceIte]
      · have ha1 : ¬ t.val ≤ c.len0 + (s1 - 1) * c.mr + cr.val := by omega
        have ha2 : ¬ t.val + 1 ≤ c.len0 + (s1 - 1) * c.mr + cr.val := by omega
        simp only [hs1, ha1, ha2, ↓reduceIte]

/-- Block 2 step analysis: proves both schedule validity and exact `(cb, u, v)` constraints. -/
private theorem block2_step (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf)
    {t : Fin c.T} (h0 : ¬ t.val < c.len0) (h1 : ¬ t.val < c.len0 + c.len1)
    (h2 : t.val < c.len0 + c.len1 + c.len2) :
    let x := c.mrNode u v cf cr cb cu t.val
    let y := c.mrNode u v cf cr cb cu (t.val + 1)
    let t' := t.val - (c.len0 + c.len1)
    let j := c.k - 1 - t' / c.digitLen
    x = y ∨ (y = c.stepPerm t x ∧ cb.val = (t' % c.digitLen) % c.mb ∧
      c.foldIdx u % c.b ^ (j + 1) = x.val % c.b ^ (j + 1) ∧
      c.foldIdx v / c.b ^ j = y.val / c.b ^ j) := by
  let a := c.foldIdx u
  let a' := c.foldIdx v
  let t' := t.val - (c.len0 + c.len1)
  let i := t' / c.digitLen
  let loc := t' % c.digitLen
  have hi : i < c.k := Nat.div_lt_of_lt_mul (by
    have hlt : t' < c.k * c.digitLen := by dsimp only [t', len2] at h2 ⊢; omega
    rwa [Nat.mul_comm])
  let j := c.k - 1 - i
  have hj : j < c.k :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt c.hk Nat.one_pos)
  let sd := ((a' / c.b ^ j) % c.b + c.b - (a / c.b ^ j) % c.b) % c.b
  have hx : (c.mrNode u v cf cr cb cu t.val).val =
      if sd = 0 then blend c.b (j + 1) a a'
      else if loc ≤ (sd - 1) * c.mb + cb.val then blend c.b (j + 1) a a'
      else blend c.b j a a' := by
    dsimp only [mrNode, sd, j, i, loc, t', a, a']
    simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]
    split_ifs <;> rfl
  have hy : (c.mrNode u v cf cr cb cu (t.val + 1)).val =
      if sd = 0 then blend c.b (j + 1) a a'
      else if loc + 1 ≤ (sd - 1) * c.mb + cb.val then blend c.b (j + 1) a a'
      else blend c.b j a a' := by
    by_cases hloc : loc + 1 < c.digitLen
    · have hdiv_mod : t' = i * c.digitLen + loc := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod t' c.digitLen).symm
      have ht'_eq : t.val = c.len0 + c.len1 + t' := by dsimp only [t']; omega
      have h2' : t.val + 1 < c.len0 + c.len1 + c.len2 := by
        dsimp only [len2]
        have h1m : (i + 1) * c.digitLen ≤ c.k * c.digitLen := Nat.mul_le_mul_right _ hi
        nlinarith
      have hsub' : t.val + 1 - (c.len0 + c.len1) = i * c.digitLen + (loc + 1) := by omega
      have hi' : (t.val + 1 - (c.len0 + c.len1)) / c.digitLen = i := by
        rw [hsub', Nat.mul_comm i c.digitLen, Nat.mul_add_div c.digitLen_pos,
          Nat.div_eq_of_lt hloc, Nat.add_zero]
      have hloc' : (t.val + 1 - (c.len0 + c.len1)) % c.digitLen = loc + 1 := by
        rw [hsub', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hloc]
      have h0' : ¬ t.val + 1 < c.len0 := by omega
      have h1' : ¬ t.val + 1 < c.len0 + c.len1 := by omega
      dsimp only [mrNode]
      simp only [h0', h1', h2', ↓reduceIte, ↓reduceDIte, hi', hloc']
      dsimp only [sd, j, a, a']; split_ifs <;> rfl
    · have hloc_eq : loc + 1 = c.digitLen := by
        have := Nat.mod_lt t' c.digitLen_pos; omega
      have hdiv_mod : t' = i * c.digitLen + loc := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod t' c.digitLen).symm
      have ht'_eq : t.val = c.len0 + c.len1 + t' := by dsimp only [t']; omega
      have hteq : t.val + 1 = c.len0 + c.len1 + (i + 1) * c.digitLen := by nlinarith
      rw [hteq, c.mrNode_block2_start u v cf cr cb cu (by omega)]
      have hkj : c.k - (i + 1) = j := by dsimp only [j]; omega
      rw [hkj]
      by_cases hsd : sd = 0
      · simp only [hsd, ↓reduceIte]
        exact (c.blend_succ_eq_of_digit_zero hj (c.foldIdx_lt_M v) hsd).symm
      · have hsd_lt : sd < c.b := Nat.mod_lt _ (by have := c.hb; omega)
        have hhop_lt : (sd - 1) * c.mb + cb.val < c.digitLen := by
          dsimp only [digitLen]
          have hcb := cb.isLt
          have h1m : sd * c.mb ≤ (c.b - 1) * c.mb := Nat.mul_le_mul_right _ (by omega)
          have h2m : (sd - 1) * c.mb + c.mb = sd * c.mb := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          rw [Nat.mul_comm c.mb (c.b - 1)]; omega
        have hnot : ¬ loc + 1 ≤ (sd - 1) * c.mb + cb.val := by omega
        simp only [hsd, hnot, ↓reduceIte]; rfl
  dsimp only
  by_cases hsd : sd = 0
  · left; apply Fin.ext; rw [hx, hy]; simp only [hsd, ↓reduceIte]
  · by_cases hloc_eq : loc = (sd - 1) * c.mb + cb.val
    · right
      have hle : loc ≤ (sd - 1) * c.mb + cb.val := by omega
      have hgt : ¬ loc + 1 ≤ (sd - 1) * c.mb + cb.val := by omega
      have hx_val : (c.mrNode u v cf cr cb cu t.val).val = blend c.b (j + 1) a a' := by
        rw [hx]; simp only [hsd, hle, ↓reduceIte]
      have hy_val : (c.mrNode u v cf cr cb cu (t.val + 1)).val = blend c.b j a a' := by
        rw [hy]; simp only [hsd, hgt, ↓reduceIte]
      have hx_eq : c.mrNode u v cf cr cb cu t.val =
          ⟨blend c.b (j + 1) a a',
            lt_of_lt_of_le (c.blend_lt_M hj (c.foldIdx_lt_M v)) c.hM_le⟩ := Fin.ext hx_val
      have hs_eq : loc / c.mb + 1 = sd := by
        rw [hloc_eq, Nat.mul_comm (sd - 1) c.mb, Nat.mul_add_div (by have := c.hmb; omega),
          Nat.div_eq_of_lt cb.isLt, Nat.add_zero]
        omega
      have hcb_eq : cb.val = loc % c.mb := by
        rw [hloc_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt cb.isLt]
      have hperm : (c.stepPerm t (c.mrNode u v cf cr cb cu t.val)).val =
          (c.digitShift j sd hj
            ⟨blend c.b (j + 1) a a',
              lt_of_lt_of_le (c.blend_lt_M hj (c.foldIdx_lt_M v)) c.hM_le⟩).val := by
        dsimp only [stepPerm]
        simp only [h0, h1, h2, ↓reduceDIte, Equiv.ofBijective_apply]
        change (c.digitShift j (loc / c.mb + 1) hj _).val = _
        rw [hs_eq, hx_eq]
      refine ⟨Fin.ext ?_, hcb_eq, ?_, ?_⟩
      · rw [hy_val, hperm]
        exact (c.digitShift_blend hj (c.foldIdx_lt_M v)).symm
      · rw [hx_val, blend_mod]
      · rw [hy_val, blend_div c.b j a a' (by have := c.hb; omega)]
    · left; apply Fin.ext; rw [hx, hy]
      by_cases hlt : loc < (sd - 1) * c.mb + cb.val
      · have ha1 : loc ≤ (sd - 1) * c.mb + cb.val := by omega
        have ha2 : loc + 1 ≤ (sd - 1) * c.mb + cb.val := by omega
        simp only [hsd, ha1, ha2, ↓reduceIte]
      · have ha1 : ¬ loc ≤ (sd - 1) * c.mb + cb.val := by omega
        have ha2 : ¬ loc + 1 ≤ (sd - 1) * c.mb + cb.val := by omega
        simp only [hsd, ha1, ha2, ↓reduceIte]

/-- Block 3 step analysis: proves both schedule validity and exact `(cu, v)` constraints. -/
private theorem block3_step (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf)
    {t : Fin c.T} (h0 : ¬ t.val < c.len0) (h1 : ¬ t.val < c.len0 + c.len1)
    (h2 : ¬ t.val < c.len0 + c.len1 + c.len2) :
    let x := c.mrNode u v cf cr cb cu t.val
    let y := c.mrNode u v cf cr cb cu (t.val + 1)
    x = y ∨ (y = c.stepPerm t x ∧ cu.val = t.val - (c.len0 + c.len1 + c.len2) ∧ v = y) := by
  have hx : c.mrNode u v cf cr cb cu t.val =
      if t.val ≤ c.len0 + c.len1 + c.len2 + cu.val then
        ⟨c.foldIdx v, c.foldIdx_lt_n v⟩ else v := by
    dsimp only [mrNode]; simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]
  have hy : c.mrNode u v cf cr cb cu (t.val + 1) =
      if t.val + 1 ≤ c.len0 + c.len1 + c.len2 + cu.val then
        ⟨c.foldIdx v, c.foldIdx_lt_n v⟩ else v := by
    have h0' : ¬ t.val + 1 < c.len0 := by omega
    have h1' : ¬ t.val + 1 < c.len0 + c.len1 := by omega
    have h2' : ¬ t.val + 1 < c.len0 + c.len1 + c.len2 := by omega
    dsimp only [mrNode]; simp only [h0', h1', h2', ↓reduceIte, ↓reduceDIte]
  dsimp only
  rw [hx, hy]
  by_cases hcu : t.val = c.len0 + c.len1 + c.len2 + cu.val
  · have hle : t.val ≤ c.len0 + c.len1 + c.len2 + cu.val := by omega
    have hgt : ¬ t.val + 1 ≤ c.len0 + c.len1 + c.len2 + cu.val := by omega
    simp only [hle, hgt, ↓reduceIte]
    by_cases hv : v.val < c.M
    · left; apply Fin.ext; dsimp only [foldIdx]; simp only [hv, ↓reduceIte]
    · right
      refine ⟨?_, by omega, trivial⟩
      have hperm : c.stepPerm t ⟨c.foldIdx v, c.foldIdx_lt_n v⟩ =
          c.foldSwap ⟨c.foldIdx v, c.foldIdx_lt_n v⟩ := by
        dsimp only [stepPerm]; simp only [h0, h1, h2, ↓reduceDIte, Equiv.ofBijective_apply]
      rw [hperm]
      have ha'_eq : (⟨c.foldIdx v, c.foldIdx_lt_n v⟩ : Fin c.n) =
          ⟨v.val - c.M, by have := v.isLt; have := c.M_pos; omega⟩ := by
        apply Fin.ext; dsimp only [foldIdx]; simp only [hv, ↓reduceIte]
      rw [ha'_eq, c.foldSwap_of_sub_M v (by omega)]
  · left
    by_cases hlt : t.val < c.len0 + c.len1 + c.len2 + cu.val
    · have ha1 : t.val ≤ c.len0 + c.len1 + c.len2 + cu.val := by omega
      have ha2 : t.val + 1 ≤ c.len0 + c.len1 + c.len2 + cu.val := by omega
      simp only [ha1, ha2, ↓reduceIte]
    · have ha1 : ¬ t.val ≤ c.len0 + c.len1 + c.len2 + cu.val := by omega
      have ha2 : ¬ t.val + 1 ≤ c.len0 + c.len1 + c.len2 + cu.val := by omega
      simp only [ha1, ha2, ↓reduceIte]

/-! ### Canonical Path `mrPath` and Key Properties -/

/-- The time-expanded path `mrPath c u v cf cr cb cu` from `u` to `v` of length `c.T`. -/
@[expose] public def mrPath (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf) : TimePath c.n c.T where
  arrival := ⟨c.T - 1, Nat.sub_lt c.T_pos Nat.one_pos⟩
  nodes := fun t ↦ c.mrNode u v cf cr cb cu t.val

public theorem mrPath_src (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf) :
    (c.mrPath u v cf cr cb cu).src = u :=
  c.mrNode_zero u v cf cr cb cu

public theorem mrPath_dst (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf) :
    (c.mrPath u v cf cr cb cu).dst = v := by
  rw [TimePath.dst_eq_last]
  dsimp only [mrPath]
  rw [Fin.val_last, Nat.sub_add_cancel c.T_pos]
  exact c.mrNode_end u v cf cr cb cu

public theorem mrPath_completionTime (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf) :
    (c.mrPath u v cf cr cb cu).completionTime = c.T := by
  rw [TimePath.completionTime_eq_succ]
  dsimp only [mrPath]
  exact Nat.sub_add_cancel c.T_pos

/-- Every physical edge traversed by `mrPath` belongs to `c.schedule`. -/
public theorem mrPath_usesSchedule (c : MRConfig) (u v : Fin c.n)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf)
    (t : Fin c.T) (x y : Fin c.n)
    (huse : (c.mrPath u v cf cr cb cu).usesPhysEdge t x y) :
    (c.schedule t).outEdge x = some y := by
  rcases huse with ⟨hne, _, hx, hy⟩
  have hx' : c.mrNode u v cf cr cb cu t.val = x := hx
  have hy' : c.mrNode u v cf cr cb cu (t.val + 1) = y := hy
  have hperm : y = c.stepPerm t x := by
    by_cases h0 : t.val < c.len0
    · rcases c.block0_step u v cf cr cb cu h0 with heq | ⟨hp, _, _⟩
      · exact False.elim (hne (hx'.symm.trans (heq.trans hy')))
      · exact hy'.symm.trans (hx' ▸ hp)
    · by_cases h1 : t.val < c.len0 + c.len1
      · rcases c.block1_step u v cf cr cb cu h0 h1 with heq | ⟨hp, _, _, _⟩
        · exact False.elim (hne (hx'.symm.trans (heq.trans hy')))
        · exact hy'.symm.trans (hx' ▸ hp)
      · by_cases h2 : t.val < c.len0 + c.len1 + c.len2
        · rcases c.block2_step u v cf cr cb cu h0 h1 h2 with heq | ⟨hp, _, _, _⟩
          · exact False.elim (hne (hx'.symm.trans (heq.trans hy')))
          · exact hy'.symm.trans (hx' ▸ hp)
        · rcases c.block3_step u v cf cr cb cu h0 h1 h2 with heq | ⟨hp, _, _⟩
          · exact False.elim (hne (hx'.symm.trans (heq.trans hy')))
          · exact hy'.symm.trans (hx' ▸ hp)
  have hne' : c.stepPerm t x ≠ x := hperm ▸ Ne.symm hne
  dsimp only [schedule]
  rw [StepMatching.ofPerm_outEdge_of_ne _ hne', ← hperm]

public theorem block0_use_props (c : MRConfig) {u v x y : Fin c.n}
    {cf : Fin c.mf} {cr : Fin c.mr} {cb : Fin c.mb} {cu : Fin c.mf} {t : Fin c.T}
    (h0 : t.val < c.len0) (huse : (c.mrPath u v cf cr cb cu).usesPhysEdge t x y) :
    cf.val = t.val ∧ u = x := by
  rcases huse with ⟨hne, _, hx, hy⟩
  have hx' : c.mrNode u v cf cr cb cu t.val = x := hx
  have hy' : c.mrNode u v cf cr cb cu (t.val + 1) = y := hy
  rcases c.block0_step u v cf cr cb cu h0 with heq | ⟨_, hcf, hu⟩
  · exact False.elim (hne (hx'.symm.trans (heq.trans hy')))
  · exact ⟨hcf, hu.trans hx'⟩

public theorem block1_use_props (c : MRConfig) {u v x y : Fin c.n}
    {cf : Fin c.mf} {cr : Fin c.mr} {cb : Fin c.mb} {cu : Fin c.mf} {t : Fin c.T}
    (h0 : ¬ t.val < c.len0) (h1 : t.val < c.len0 + c.len1)
    (huse : (c.mrPath u v cf cr cb cu).usesPhysEdge t x y) :
    cr.val = (t.val - c.len0) % c.mr ∧
    c.foldIdx u = x.val ∧
    c.foldIdx v / c.b ^ c.k = y.val / c.b ^ c.k := by
  rcases huse with ⟨hne, _, hx, hy⟩
  have hx' : c.mrNode u v cf cr cb cu t.val = x := hx
  have hy' : c.mrNode u v cf cr cb cu (t.val + 1) = y := hy
  rcases c.block1_step u v cf cr cb cu h0 h1 with heq | ⟨_, hcr, hu, hv⟩
  · exact False.elim (hne (hx'.symm.trans (heq.trans hy')))
  · exact ⟨hcr, hu.trans (congrArg Fin.val hx'),
      hv.trans (congrArg (fun z : Fin c.n ↦ z.val / c.b ^ c.k) hy')⟩

public theorem block2_use_props (c : MRConfig) {u v x y : Fin c.n}
    {cf : Fin c.mf} {cr : Fin c.mr} {cb : Fin c.mb} {cu : Fin c.mf} {t : Fin c.T}
    (h0 : ¬ t.val < c.len0) (h1 : ¬ t.val < c.len0 + c.len1)
    (h2 : t.val < c.len0 + c.len1 + c.len2)
    (huse : (c.mrPath u v cf cr cb cu).usesPhysEdge t x y) :
    let t' := t.val - (c.len0 + c.len1)
    let j := c.k - 1 - t' / c.digitLen
    cb.val = (t' % c.digitLen) % c.mb ∧
    c.foldIdx u % c.b ^ (j + 1) = x.val % c.b ^ (j + 1) ∧
    c.foldIdx v / c.b ^ j = y.val / c.b ^ j := by
  rcases huse with ⟨hne, _, hx, hy⟩
  have hx' : c.mrNode u v cf cr cb cu t.val = x := hx
  have hy' : c.mrNode u v cf cr cb cu (t.val + 1) = y := hy
  rcases c.block2_step u v cf cr cb cu h0 h1 h2 with heq | ⟨_, hcb, hu, hv⟩
  · exact False.elim (hne (hx'.symm.trans (heq.trans hy')))
  · refine ⟨hcb, ?_, ?_⟩
    · rw [hu, hx']
    · rw [hv, hy']

public theorem block3_use_props (c : MRConfig) {u v x y : Fin c.n}
    {cf : Fin c.mf} {cr : Fin c.mr} {cb : Fin c.mb} {cu : Fin c.mf} {t : Fin c.T}
    (h0 : ¬ t.val < c.len0) (h1 : ¬ t.val < c.len0 + c.len1)
    (h2 : ¬ t.val < c.len0 + c.len1 + c.len2)
    (huse : (c.mrPath u v cf cr cb cu).usesPhysEdge t x y) :
    cu.val = t.val - (c.len0 + c.len1 + c.len2) ∧ v = y := by
  rcases huse with ⟨hne, _, hx, hy⟩
  have hx' : c.mrNode u v cf cr cb cu t.val = x := hx
  have hy' : c.mrNode u v cf cr cb cu (t.val + 1) = y := hy
  rcases c.block3_step u v cf cr cb cu h0 h1 h2 with heq | ⟨_, hcu, hv⟩
  · exact False.elim (hne (hx'.symm.trans (heq.trans hy')))
  · exact ⟨hcu, hv.trans hy'⟩

/-- Non-visiting property: if `u, v < M` have distinct lowest base-`b` digits and
`foldIdx w ≠ v`, then `mrPath c u w cf cr cb cu` never visits `v` at any time step. -/
public theorem mrPath_not_visit (c : MRConfig) {u v w : Fin c.n}
    (hu : u.val < c.M) (hv : v.val < c.M)
    (hmod : u.val % c.b ≠ v.val % c.b) (hw : c.foldIdx w ≠ v.val)
    (cf : Fin c.mf) (cr : Fin c.mr) (cb : Fin c.mb) (cu : Fin c.mf)
    (t : Fin ((c.mrPath u w cf cr cb cu).arrival.val + 2)) :
    (c.mrPath u w cf cr cb cu).nodes t ≠ v := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [mrPath, mrNode] at hval
  have ha : c.foldIdx u = u.val := by dsimp only [foldIdx]; simp only [hu, ↓reduceIte]
  split_ifs at hval with h0 hcf h1 hs1 hcr h2 hsd hcb hcu
  · exact hmod (by rw [hval])
  · exact hmod (by rw [← ha]; exact congrArg (· % c.b) hval)
  · exact hmod (by rw [← ha]; exact congrArg (· % c.b) hval)
  · exact hmod (by rw [← ha]; exact congrArg (· % c.b) hval)
  · have hbm := blend_mod_base c.b c.k (c.foldIdx u) (c.foldIdx w) c.hk
    exact hmod (by rw [← ha, ← hbm]; exact congrArg (· % c.b) hval)
  · have hbm := blend_mod_base c.b (c.k - 1 - (t.val - (c.len0 + c.len1)) / c.digitLen + 1)
      (c.foldIdx u) (c.foldIdx w) (Nat.succ_pos _)
    exact hmod (by rw [← ha, ← hbm]; exact congrArg (· % c.b) hval)
  · have hbm := blend_mod_base c.b (c.k - 1 - (t.val - (c.len0 + c.len1)) / c.digitLen + 1)
      (c.foldIdx u) (c.foldIdx w) (Nat.succ_pos _)
    exact hmod (by rw [← ha, ← hbm]; exact congrArg (· % c.b) hval)
  · let j := c.k - 1 - (t.val - (c.len0 + c.len1)) / c.digitLen
    by_cases hj0 : j = 0
    · dsimp only [j] at hj0
      dsimp only at hval
      rw [hj0, blend_zero] at hval
      exact hw hval
    · have hbm := blend_mod_base c.b j (c.foldIdx u) (c.foldIdx w) (by omega)
      exact hmod (by rw [← ha, ← hbm]; exact congrArg (· % c.b) hval)
  · exact hw hval
  · have hwv : w.val = v.val := hval
    have : c.foldIdx w = v.val := by dsimp only [foldIdx]; simp only [hwv, hv, ↓reduceIte]
    exact hw this

end MRConfig

end

end Papers.arxiv_2511_12854
