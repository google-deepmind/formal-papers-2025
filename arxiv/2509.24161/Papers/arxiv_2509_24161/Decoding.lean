module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   "Capacity-Achieving Codes for Noisy Insertion Channels", arXiv:2509.24161 (v2),
   https://arxiv.org/abs/2509.24161v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24161.BurstAndFinalCodes

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Decoding Algorithm for Noisy Insertion Codes

This module formalizes the linear-time decoding algorithm (Section 3.1, Algorithm 1) of
Liu, Tang, and Fan, *Capacity-Achieving Codes for Noisy Insertion Channels* (`arXiv:2509.24161v2`):

1. **Closed-form $O(n)$ decoder for $C_{(a,b)}(n)$ (`decodeCab`)**: evaluates the weight and
   positional syndromes $(S_0, S_1)$ and, when a complementary point substitution occurred,
   solves $q - 1 - 2v \equiv S_0 - a \pmod{2q}$ and $i(q - 1 - 2v) \equiv S_1 - b \pmod{qn}$
   via `Nat.gcdA`, restoring $r_{i-1} \leftarrow v$ (`decodeCab_eq_of_eq_or_complPointSub`).
2. **Shared $O(m)$ single-pass incremental-syndrome scanner (`eraseIdxScan`, `eraseIdxScan0`)**:
   instantiated to construct linear-time decoders `decodeCT` for $C_{T(c,d)}(n)$ and `decodeSVT`
   for windowed $SVT_{(e,f,g)}(m, P, q)$.
3. **Linear-time $2$-burst array decoder (`decodeArrayBurst`)**: splits the received sequence via
   `evenSubseq`/`oddSubseq`, decodes $A_2(r)_1$ via `decodeCT`, localizes the SVT insertion
   window via `firstMismatch` using the RLL bound, decodes $A_2(r)_2$ via `decodeSVT`, and
   reconstructs $x$ via `interleave`.
4. **Full Algorithm 1 decoder (`decodeCF`)**: computes the signature $r = \sigma(y)$ and
   dispatches by $|r| \in \{n, n+1, n+2\}$ to `decodeCab`, `decodeCT`, or `decodeArrayBurst`,
   proving unique recovery for every $x \in \mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n)$ and every noisy
   descendant $y \in D_{ct}^{*(\le 1)}(x)$ (`decodeCF_eq_of_noisyDescendant`).

## Main declarations

* `Papers.arxiv_2509_24161.decodeCab`,
  `Papers.arxiv_2509_24161.decodeCab_eq_of_eq_or_complPointSub`,
  `Papers.arxiv_2509_24161.alg1_literal_update_counterexample`: closed-form complementary
  substitution decoder and literal update counterexample.
* `Papers.arxiv_2509_24161.eraseIdxScan`,
  `Papers.arxiv_2509_24161.eraseIdxScan0`,
  `Papers.arxiv_2509_24161.decodeCT`,
  `Papers.arxiv_2509_24161.decodeCT_eq_of_isPointInsertion`: $O(n)$ modified VT decoder.
* `Papers.arxiv_2509_24161.decodeSVT`,
  `Papers.arxiv_2509_24161.decodeSVT_eq_of_eraseIdx`,
  `Papers.arxiv_2509_24161.firstMismatch`,
  `Papers.arxiv_2509_24161.decodeArrayBurst`,
  `Papers.arxiv_2509_24161.decodeArrayBurst_eq_of_isTwoBurstInsertion`: $O(n)$ SVT and $2$-burst
  array decoder.
* `Papers.arxiv_2509_24161.decodeCF`,
  `Papers.arxiv_2509_24161.decodeCF_eq_of_noisyDescendant`: full $O(N)$ Algorithm 1 decoder for
  `codeCF`.

## Source correspondence

* `Capacity-Achieving_Codes_for_Noisy_Insertion_Channels_20260311164203.tex` (`arXiv:2509.24161v2`):
  * Section 3.1, Algorithm 1 (`\label{alg:decoding}`, lines 520–546):
    `decodeCab`, `decodeCT`, `decodeSVT`, `decodeArrayBurst`, `decodeCF`,
    `decodeCF_eq_of_noisyDescendant`.

## Formalization Notes

* Algorithm 1 (`\label{alg:decoding}`, `.tex` lines 540–541) solves
  $q - 1 - 2v \equiv S_0 - a \pmod{2q}$ and $i(q - 1 - 2v) \equiv S_1 - b \pmod{qn}$ and then
  writes "Set $x \leftarrow r$, and update $x_i \leftarrow q - 1 - v$." Because the congruence on
  line 540 defines $v$ as the original transmitted symbol $x_i$ (consistent with
  `int_weightSum_complPointSub`), setting $x_i \leftarrow q - 1 - v$ preserves the corrupted
  symbol $r_i = q - 1 - x_i$ rather than restoring $x_i \leftarrow v$
  (`alg1_literal_update_counterexample`). The repaired decoder `decodeCab` updates
  $x_i \leftarrow v$ (`decodeCab_eq_of_eq_or_complPointSub`).
-/

@[expose] public section

namespace Papers.arxiv_2509_24161

/-! ### Explicit $O(n)$ decoder for $C_{(a,b)}(n)$ (`decodeCab`) -/

private lemma list_set_append_singleton {α : Type*} (u : List α) (a b : α) (w : List α) :
    (u ++ [a] ++ w).set u.length b = u ++ [b] ++ w := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.cons_append, List.length_cons, List.set_cons_succ, List.cons.injEq,
      true_and] using ih

/-- Explicit closed-form $O(n)$ decoder for $C_{(a,b)}(n)$: evaluates syndromes
$S_0 = \sum u_j \bmod 2q$ and $S_1 = \sum j u_j \bmod qn$; if $(S_0, S_1) = (a, b)$ returns $r$,
and otherwise solves $q - 1 - 2v \equiv S_0 - a \pmod{2q}$ and
$i(q - 1 - 2v) \equiv S_1 - b \pmod{qn}$ via `Nat.gcdA` and updates $r_{i-1} \leftarrow v$. -/
def decodeCab (q n a b : ℕ) (r : List (Fin q)) : Option (List (Fin q)) :=
  if _ : r.length = n then
    let S₀ := weightSum r % (2 * q)
    let S₁ := posWeightSum r % (q * n)
    if S₀ = a % (2 * q) ∧ S₁ = b % (q * n) then
      some r
    else if _ : 0 < q ∧ 0 < n then
      let M := q * n
      let diff0 : ℤ := ((S₀ : ℤ) - ((a % (2 * q) : ℕ) : ℤ)) % (2 * (q : ℤ))
      let delta : ℤ := if diff0 < (q : ℤ) then diff0 else diff0 - 2 * (q : ℤ)
      let vInt : ℤ := ((q : ℤ) - 1 - delta) / 2
      let diff1 : ℤ := ((S₁ : ℤ) - ((b % M : ℕ) : ℤ)) % (M : ℤ)
      let g : ℕ := Nat.gcd delta.natAbs M
      let s : ℤ := if 0 ≤ delta then Nat.gcdA delta.natAbs M else -Nat.gcdA delta.natAbs M
      let M' : ℕ := M / g
      let iCand : ℕ := Int.toNat (((diff1 / (g : ℤ)) * s) % (M' : ℤ))
      if hv : 0 ≤ vInt ∧ vInt < (q : ℤ) then
        if _ : 1 ≤ iCand ∧ iCand ≤ n then
          some (r.set (iCand - 1) ⟨vInt.toNat, by omega⟩)
        else none
      else none
    else none
  else none

/-- Correctness of `decodeCab`: for even $q$, if $x \in C_{(a,b)}(n)$ and $r$ is obtained from
$x$ by at most one complementary point substitution, then `decodeCab q n a b r = some x`. -/
theorem decodeCab_eq_of_eq_or_complPointSub {q n a b : ℕ} (hq : Even q)
    {x r : List (Fin q)} (hx : x ∈ codeCab q n a b)
    (h : r = x ∨ IsComplPointSub x r) :
    decodeCab q n a b r = some x := by
  rw [mem_codeCab] at hx
  rcases hx with ⟨hx_len, hx_w, hx_p⟩
  rcases h with rfl | ⟨u, w, v₀, rfl, rfl⟩
  · unfold decodeCab
    simp [hx_len, hx_w, hx_p]
  · have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) v₀.isLt
    have hn_pos : 0 < n := by
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_cons] at hx_len
      omega
    have hr_len : (u ++ [complSymbol v₀] ++ w).length = n := by
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_cons] at hx_len ⊢
      exact hx_len
    have hw_ne : weightSum (u ++ [complSymbol v₀] ++ w) % (2 * q) ≠ a % (2 * q) := by
      rw [← hx_w]
      exact weightSum_mod_ne_of_isComplPointSub hq ⟨u, w, v₀, rfl, rfl⟩
    let delta₀ : ℤ := (q : ℤ) - 1 - 2 * (v₀.val : ℤ)
    have hdiff_w :
        (weightSum (u ++ [complSymbol v₀] ++ w) : ℤ) - (weightSum (u ++ [v₀] ++ w) : ℤ) =
          delta₀ :=
      int_weightSum_complPointSub u w v₀
    have hdiff0_eq :
        (((weightSum (u ++ [complSymbol v₀] ++ w) % (2 * q) : ℕ) : ℤ) -
            ((a % (2 * q) : ℕ) : ℤ)) % (2 * (q : ℤ)) =
          delta₀ % (2 * (q : ℤ)) := by
      have ha : (a : ℤ) % (2 * (q : ℤ)) =
          (weightSum (u ++ [v₀] ++ w) : ℤ) % (2 * (q : ℤ)) := by
        exact_mod_cast hx_w.symm
      have hmod_cast : ∀ m : ℕ, ((m % (2 * q) : ℕ) : ℤ) = (m : ℤ) % (2 * (q : ℤ)) :=
        fun m ↦ by rw [Int.natCast_mod]; push_cast; rfl
      rw [hmod_cast, hmod_cast, ha, ← Int.sub_emod, hdiff_w]
    have hdelta₀_lo : -(q : ℤ) + 1 ≤ delta₀ := by
      have : (v₀.val : ℤ) < (q : ℤ) := by exact_mod_cast v₀.isLt
      omega
    have hdelta₀_hi : delta₀ ≤ (q : ℤ) - 1 := by omega
    have hdelta_eq :
        (if delta₀ % (2 * (q : ℤ)) < (q : ℤ) then delta₀ % (2 * (q : ℤ))
         else delta₀ % (2 * (q : ℤ)) - 2 * (q : ℤ)) = delta₀ := by
      by_cases h0 : 0 ≤ delta₀
      · have hmod : delta₀ % (2 * (q : ℤ)) = delta₀ := Int.emod_eq_of_lt h0 (by omega)
        rw [hmod]
        split_ifs
        · rfl
        · omega
      · have hadd : 0 ≤ delta₀ + 2 * (q : ℤ) := by omega
        have hlt : delta₀ + 2 * (q : ℤ) < 2 * (q : ℤ) := by omega
        have hmod : delta₀ % (2 * (q : ℤ)) = delta₀ + 2 * (q : ℤ) := by
          rw [← Int.add_mul_emod_self_right delta₀ 1 (2 * (q : ℤ)), one_mul]
          exact Int.emod_eq_of_lt hadd hlt
        rw [hmod]
        split_ifs
        · omega
        · omega
    have hvInt_eq : ((q : ℤ) - 1 - delta₀) / 2 = (v₀.val : ℤ) := by
      dsimp [delta₀]
      omega
    have hdelta₀_ne : delta₀ ≠ 0 := by
      rcases hq with ⟨k, rfl⟩
      dsimp [delta₀]
      omega
    let M := q * n
    have hM_pos : 0 < M := Nat.mul_pos hq_pos hn_pos
    let g := Nat.gcd delta₀.natAbs M
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hM_pos
    have hg_le : g ≤ delta₀.natAbs := Nat.gcd_le_left M (Int.natAbs_pos.mpr hdelta₀_ne)
    have hda_lt : delta₀.natAbs < q := by omega
    have hg_lt_q : g < q := lt_of_le_of_lt hg_le hda_lt
    let M' := M / g
    have hg_dvd_M : g ∣ M := Nat.gcd_dvd_right _ _
    have hg_dvd_da : g ∣ delta₀.natAbs := Nat.gcd_dvd_left _ _
    have hM_eq : M = g * M' := (Nat.mul_div_cancel' hg_dvd_M).symm
    have hM'_gt_n : n < M' := by
      have hmul : g * n < g * M' := by
        calc g * n < q * n := Nat.mul_lt_mul_of_pos_right hg_lt_q hn_pos
          _ = M := rfl
          _ = g * M' := hM_eq
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hM'_pos : 0 < M' := by omega
    let i₀ : ℕ := u.length + 1
    have hi₀_ge1 : 1 ≤ i₀ := by omega
    have hi₀_le_n : i₀ ≤ n := by
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_cons] at hx_len
      omega
    have hdiff_p :
        (posWeightSum (u ++ [complSymbol v₀] ++ w) : ℤ) - (posWeightSum (u ++ [v₀] ++ w) : ℤ) =
          (i₀ : ℤ) * delta₀ := by
      simpa [i₀, delta₀] using int_posWeightSum_complPointSub u w v₀
    let diff1 : ℤ :=
      (((posWeightSum (u ++ [complSymbol v₀] ++ w) % M : ℕ) : ℤ) - ((b % M : ℕ) : ℤ)) % (M : ℤ)
    have hdiff1_dvd : (M : ℤ) ∣ (diff1 - (i₀ : ℤ) * delta₀) := by
      have hb : (b : ℤ) % (M : ℤ) = (posWeightSum (u ++ [v₀] ++ w) : ℤ) % (M : ℤ) := by
        exact_mod_cast hx_p.symm
      rw [Int.dvd_iff_emod_eq_zero]
      dsimp [diff1]
      rw [hb, ← Int.sub_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, hdiff_p, sub_self,
        Int.zero_emod]
    have hg_dvd_delta₀ : (g : ℤ) ∣ delta₀ := Int.natCast_dvd.mpr hg_dvd_da
    have hg_dvd_M_int : (g : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hg_dvd_M
    have hg_dvd_diff1 : (g : ℤ) ∣ diff1 := by
      have h1 : (g : ℤ) ∣ (diff1 - (i₀ : ℤ) * delta₀) := hg_dvd_M_int.trans hdiff1_dvd
      have h2 : (g : ℤ) ∣ (i₀ : ℤ) * delta₀ := dvd_mul_of_dvd_right hg_dvd_delta₀ _
      simpa using dvd_add h1 h2
    let s : ℤ := if 0 ≤ delta₀ then Nat.gcdA delta₀.natAbs M else -Nat.gcdA delta₀.natAbs M
    have hbezout : (M : ℤ) ∣ (delta₀ * s - (g : ℤ)) := by
      have hbez := Nat.gcd_eq_gcd_ab delta₀.natAbs M
      have hds : delta₀ * s = (delta₀.natAbs : ℤ) * Nat.gcdA delta₀.natAbs M := by
        dsimp [s]
        split_ifs with h0
        · rw [Int.natAbs_of_nonneg h0]
        · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]
          ring
      refine ⟨-Nat.gcdB delta₀.natAbs M, ?_⟩
      linarith
    let z : ℤ := ((diff1 / (g : ℤ)) * s) % (M' : ℤ)
    have hz_nonneg : 0 ≤ z := Int.emod_nonneg _ (by exact_mod_cast hM'_pos.ne')
    have hz_lt : z < (M' : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hM'_pos)
    have hz_dvd_M' : (M' : ℤ) ∣ (z - (diff1 / (g : ℤ)) * s) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
      simp [z]
    have hM_dvd_z : (M : ℤ) ∣ ((z - (i₀ : ℤ)) * delta₀) := by
      have hM_eq_int : (M : ℤ) = (g : ℤ) * (M' : ℤ) := by exact_mod_cast hM_eq
      have h1 : (M : ℤ) ∣ (z - (diff1 / (g : ℤ)) * s) * delta₀ := by
        rcases hz_dvd_M' with ⟨k, hk⟩
        rcases hg_dvd_delta₀ with ⟨d', hd'⟩
        refine ⟨k * d', ?_⟩
        rw [hk, hd', hM_eq_int]
        ring
      have h2 : (M : ℤ) ∣ ((diff1 / (g : ℤ)) * s * delta₀ - diff1) := by
        rcases hbezout with ⟨k, hk⟩
        rcases hg_dvd_diff1 with ⟨c, hc⟩
        refine ⟨c * k, ?_⟩
        have hdiv : diff1 / (g : ℤ) = c := by
          rw [hc]
          exact Int.mul_ediv_cancel_left c (by exact_mod_cast hg_pos.ne')
        rw [hdiv]
        have hlin : c * s * delta₀ - diff1 = c * (delta₀ * s - (g : ℤ)) := by
          rw [hc]
          ring
        rw [hlin, hk]
        ring
      have hadd := dvd_add (dvd_add h1 h2) hdiff1_dvd
      have hlin : (z - (diff1 / (g : ℤ)) * s) * delta₀ +
          ((diff1 / (g : ℤ)) * s * delta₀ - diff1) + (diff1 - (i₀ : ℤ) * delta₀) =
            (z - (i₀ : ℤ)) * delta₀ := by
        ring
      rwa [hlin] at hadd
    have hM'_dvd_abs : M' ∣ (z - (i₀ : ℤ)).natAbs := by
      have hdiv_nat : M ∣ (z - (i₀ : ℤ)).natAbs * delta₀.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hM_dvd_z
      have hdiv_g : g * M' ∣ g * ((z - (i₀ : ℤ)).natAbs * (delta₀.natAbs / g)) := by
        have hda_eq : delta₀.natAbs = g * (delta₀.natAbs / g) :=
          (Nat.mul_div_cancel' hg_dvd_da).symm
        calc g * M' = M := hM_eq.symm
          _ ∣ (z - (i₀ : ℤ)).natAbs * delta₀.natAbs := hdiv_nat
          _ = (z - (i₀ : ℤ)).natAbs * (g * (delta₀.natAbs / g)) := by nth_rw 1 [hda_eq]
          _ = g * ((z - (i₀ : ℤ)).natAbs * (delta₀.natAbs / g)) := by ring
      have hdiv_M' : M' ∣ (z - (i₀ : ℤ)).natAbs * (delta₀.natAbs / g) :=
        Nat.dvd_of_mul_dvd_mul_left hg_pos hdiv_g
      have hcop : Nat.Coprime (delta₀.natAbs / g) M' :=
        Nat.coprime_div_gcd_div_gcd hg_pos
      exact hcop.symm.dvd_of_dvd_mul_right hdiv_M'
    have hz_eq_i₀ : z = (i₀ : ℤ) := by
      have hlt_abs : (z - (i₀ : ℤ)).natAbs < M' := by omega
      have hzero : (z - (i₀ : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hM'_dvd_abs hlt_abs
      omega
    have hiCand_eq : z.toNat = i₀ := by
      rw [hz_eq_i₀]
      exact Int.toNat_natCast i₀
    have hw_not : ¬ (weightSum (u ++ [complSymbol v₀] ++ w) % (2 * q) = a % (2 * q) ∧
        posWeightSum (u ++ [complSymbol v₀] ++ w) % (q * n) = b % (q * n)) :=
      fun ⟨h, _⟩ ↦ hw_ne h
    unfold decodeCab
    simp only [hr_len, ↓reduceDIte, hw_not, hq_pos, hn_pos, and_self, ↓reduceIte]
    simp only [hdiff0_eq, hdelta_eq, hvInt_eq]
    have hv_true : (0 ≤ (v₀.val : ℤ) ∧ (v₀.val : ℤ) < (q : ℤ)) = True :=
      eq_true ⟨by omega, by exact_mod_cast v₀.isLt⟩
    simp only [hv_true, ↓reduceDIte]
    change (if _ : 1 ≤ z.toNat ∧ z.toNat ≤ n then
        some ((u ++ [complSymbol v₀] ++ w).set (z.toNat - 1) ⟨(v₀.val : ℤ).toNat, by omega⟩)
      else none) = some (u ++ [v₀] ++ w)
    rw [hiCand_eq]
    have hi_true : (1 ≤ i₀ ∧ i₀ ≤ n) = True := eq_true ⟨hi₀_ge1, hi₀_le_n⟩
    simp only [hi_true, ↓reduceDIte]
    congr 1
    have hv_fin : (⟨(v₀.val : ℤ).toNat, by omega⟩ : Fin q) = v₀ := by
      ext
      simp
    rw [hv_fin]
    exact list_set_append_singleton u (complSymbol v₀) v₀ w

/-- Literal complement-update variant setting $x_i \leftarrow q - 1 - v$ when solving
$q - 1 - 2v \equiv S_0 - a \pmod{2q}$ and $i(q - 1 - 2v) \equiv S_1 - b \pmod{qn}$. -/
def decodeCabLiteralAlg1 (q n a b : ℕ) (r : List (Fin q)) : Option (List (Fin q)) :=
  (decodeCab q n a b r).map fun x ↦
    if weightSum r % (2 * q) = a % (2 * q) ∧ posWeightSum r % (q * n) = b % (q * n) then
      r
    else
      let S₀ := weightSum r % (2 * q)
      let diff0 : ℤ := ((S₀ : ℤ) - ((a % (2 * q) : ℕ) : ℤ)) % (2 * (q : ℤ))
      let delta : ℤ := if diff0 < (q : ℤ) then diff0 else diff0 - 2 * (q : ℤ)
      let vNat : ℕ := Int.toNat (((q : ℤ) - 1 - delta) / 2)
      if hv : vNat < q then
        let M := q * n
        let S₁ := posWeightSum r % M
        let diff1 : ℤ := ((S₁ : ℤ) - ((b % M : ℕ) : ℤ)) % (M : ℤ)
        let g : ℕ := Nat.gcd delta.natAbs M
        let s : ℤ := if 0 ≤ delta then Nat.gcdA delta.natAbs M else -Nat.gcdA delta.natAbs M
        let iCand : ℕ := Int.toNat (((diff1 / (g : ℤ)) * s) % ((M / g : ℕ) : ℤ))
        r.set (iCand - 1) (complSymbol ⟨vNat, hv⟩)
      else x

/-! ### Shared $O(m)$-time single-deletion syndrome scanner and `decodeCT` / `decodeSVT` -/

private lemma betaSeq_tail_append_singleton {q : ℕ} (p0 : List (Fin q)) (prev curr : Fin q) :
    (betaSeq (p0 ++ [prev] ++ [curr])).tail =
      (betaSeq (p0 ++ [prev])).tail ++ [if prev ≤ curr then 1 else 0] := by
  induction p0 with
  | nil => rfl
  | cons a ps ih =>
    cases ps with
    | nil => rfl
    | cons b ps' =>
      have ih' := ih
      simp only [List.cons_append, betaSeq_cons, List.tail_cons, betaTail_cons] at ih' ⊢
      congr 1

private lemma betaSeq_tail_splice {q : ℕ} (p0 : List (Fin q)) (prev curr next : Fin q)
    (rest : List (Fin q)) :
    ∃ U : List ℕ,
      U.length = p0.length ∧
      (betaSeq (p0 ++ [prev, curr, next] ++ rest)).tail =
        U ++ [if prev ≤ curr then 1 else 0, if curr ≤ next then 1 else 0] ++
          betaTail next rest ∧
      (betaSeq (p0 ++ [prev, next] ++ rest)).tail =
        U ++ [if prev ≤ next then 1 else 0] ++ betaTail next rest := by
  induction p0 with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons a ps ih =>
    obtain ⟨U, hlen, h1, h2⟩ := ih
    cases ps with
    | nil => exact ⟨[if a ≤ prev then 1 else 0], rfl, rfl, rfl⟩
    | cons b ps' =>
      refine ⟨(if a ≤ b then 1 else 0) :: U, by simp [hlen], ?_, ?_⟩
      · simp only [List.cons_append, betaSeq_cons, List.tail_cons, betaTail_cons] at h1 ⊢
        simpa [List.cons_append] using congrArg ((if a ≤ b then 1 else 0) :: ·) h1
      · simp only [List.cons_append, betaSeq_cons, List.tail_cons, betaTail_cons] at h2 ⊢
        simpa [List.cons_append] using congrArg ((if a ≤ b then 1 else 0) :: ·) h2

private lemma betaTail_eraseIdx_zero_sum {q : ℕ} (r₀ r₁ : Fin q) (rest : List (Fin q)) :
    (betaSeq (r₀ :: r₁ :: rest)).tail.sum =
        (betaSeq (r₁ :: rest)).tail.sum + (if r₀ ≤ r₁ then 1 else 0) ∧
      vtBetaSyndrome (r₀ :: r₁ :: rest) =
        (betaSeq (r₀ :: r₁ :: rest)).tail.sum + vtBetaSyndrome (r₁ :: rest) := by
  have hs : (betaSeq (r₀ :: r₁ :: rest)).tail =
      (if r₀ ≤ r₁ then 1 else 0) :: (betaSeq (r₁ :: rest)).tail := rfl
  rw [vtBetaSyndrome_def, vtBetaSyndrome_def, hs, List.sum_cons, natPosSum_cons]
  exact ⟨Nat.add_comm _ _, rfl⟩

private lemma betaTail_eraseIdx_last {q : ℕ} (p0 : List (Fin q)) (prev curr : Fin q) :
    (betaSeq (p0 ++ [prev] ++ [curr])).tail.sum =
        (betaSeq (p0 ++ [prev])).tail.sum + (if prev ≤ curr then 1 else 0) ∧
      vtBetaSyndrome (p0 ++ [prev] ++ [curr]) =
        vtBetaSyndrome (p0 ++ [prev]) +
          (p0.length + 1) * (if prev ≤ curr then 1 else 0) := by
  rw [vtBetaSyndrome_def, vtBetaSyndrome_def, betaSeq_tail_append_singleton,
    List.sum_append, List.sum_singleton, natPosSum_append, natPosSum_cons, natPosSum_nil]
  have hlen : (betaSeq (p0 ++ [prev])).tail.length = p0.length := by simp
  rw [hlen, List.sum_singleton, List.sum_nil, add_zero]
  exact ⟨rfl, by ring⟩

private lemma betaTail_eraseIdx_mid {q : ℕ} (p0 : List (Fin q)) (prev curr next : Fin q)
    (rest : List (Fin q)) :
    ((betaSeq (p0 ++ [prev, curr, next] ++ rest)).tail.sum + (if prev ≤ next then 1 else 0) =
        (betaSeq (p0 ++ [prev, next] ++ rest)).tail.sum +
          ((if prev ≤ curr then 1 else 0) + (if curr ≤ next then 1 else 0))) ∧
      (vtBetaSyndrome (p0 ++ [prev, curr, next] ++ rest) +
          (p0.length + 1) * (if prev ≤ next then 1 else 0) =
        vtBetaSyndrome (p0 ++ [prev, next] ++ rest) +
          ((p0.length + 1) * (if prev ≤ curr then 1 else 0) +
            (p0.length + 2) * (if curr ≤ next then 1 else 0) +
            (betaTail next rest).sum)) := by
  obtain ⟨U, hlen, h1, h2⟩ := betaSeq_tail_splice p0 prev curr next rest
  rw [vtBetaSyndrome_def, vtBetaSyndrome_def, h1, h2]
  constructor
  · simp only [List.append_assoc, List.singleton_append, List.sum_append, List.sum_cons,
      List.sum_nil]
    ring
  · simp only [List.append_assoc, List.singleton_append, natPosSum_append, natPosSum_cons,
      natPosSum_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, hlen]
    ring

private lemma svtSyndromes_of_nonempty {q : ℕ} {u : List (Fin q)} (hu : u ≠ []) :
    svtParitySyndrome u = 1 + (betaSeq u).tail.sum ∧
      svtPosSyndrome u = 1 + (betaSeq u).tail.sum + vtBetaSyndrome u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a xs =>
    rw [svtParitySyndrome_def, svtPosSyndrome_def, vtBetaSyndrome_def, betaSeq_cons,
      List.tail_cons, natPosSum_cons, List.sum_cons]
    constructor <;> omega

private lemma weightSum_eraseIdx_eq {q : ℕ} (p : List (Fin q)) (curr : Fin q)
    (tail : List (Fin q)) :
    weightSum (p ++ curr :: tail) = weightSum (p ++ tail) + curr.val := by
  simp only [weightSum_append, weightSum_cons]
  omega

/-- Single-pass $O(m)$ scanner iterating indices $k = 1, \dots, m$ of a list $r$ of length
$m + 1 \ge 3$ and evaluating `pred k w_k s_k vt_k` in $O(1)$ arithmetic per step, where `w_k`,
`s_k`, and `vt_k` equal `weightSum`, `(betaSeq ·).tail.sum`, and `vtBetaSyndrome` of
`r.eraseIdx k`. -/
def eraseIdxScan {q : ℕ} (m W T S : ℕ) (pred : ℕ → ℕ → ℕ → ℕ → Bool)
    (prev curr : Fin q) (tail : List (Fin q)) (k suff : ℕ) (prefRev : List (Fin q)) :
    Option (List (Fin q)) :=
  let bL := if prev ≤ curr then 1 else 0
  match tail with
  | [] =>
    if pred k (W - curr.val) (S - bL) (T - m * bL) then some prefRev.reverse else none
  | next :: rest =>
    let bR := if curr ≤ next then 1 else 0
    let bNew := if prev ≤ next then 1 else 0
    let suff' := suff - bR
    if pred k (W - curr.val) (S + bNew - (bL + bR))
        (T + k * bNew - (k * bL + (k + 1) * bR + suff')) then
      some (prefRev.reverse ++ tail)
    else
      eraseIdxScan m W T S pred curr next rest (k + 1) suff' (curr :: prefRev)

/-- Full single-pass $O(m)$ scanner for $m \ge 2$ testing indices $k = 0, \dots, m$ of a list $r$
of length $m + 1$. -/
def eraseIdxScan0 {q : ℕ} (m : ℕ) (pred : ℕ → ℕ → ℕ → ℕ → Bool)
    (r : List (Fin q)) : Option (List (Fin q)) :=
  if r.length ≠ m + 1 then
    none
  else
    match r with
    | r₀ :: r₁ :: r₂ :: rest =>
      let tail := r₂ :: rest
      let W := weightSum r
      let βtail := (betaSeq r).tail
      let T := natPosSum βtail
      let S := βtail.sum
      let b₀ := if r₀ ≤ r₁ then 1 else 0
      if pred 0 (W - r₀.val) (S - b₀) (T - S) then
        some (r₁ :: tail)
      else
        eraseIdxScan m W T S pred r₀ r₁ tail 1 (S - b₀) [r₀]
    | _ => none

private lemma eraseIdxScan_sound_and_complete {q : ℕ} {m W T S : ℕ} (hm2 : 2 ≤ m)
    (pred : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ (tail : List (Fin q)) (prev curr : Fin q) (k suff : ℕ) (prefRev : List (Fin q)),
      (prefRev.reverse ++ curr :: tail).length = m + 1 →
      prefRev.length = k →
      1 ≤ k →
      (∃ p0, prefRev.reverse = p0 ++ [prev]) →
      suff = (betaTail curr tail).sum →
      W = weightSum (prefRev.reverse ++ curr :: tail) →
      T = vtBetaSyndrome (prefRev.reverse ++ curr :: tail) →
      S = (betaSeq (prefRev.reverse ++ curr :: tail)).tail.sum →
      (∀ res, eraseIdxScan m W T S pred prev curr tail k suff prefRev = some res →
        ∃ j, k ≤ j ∧ j < m + 1 ∧ res = (prefRev.reverse ++ curr :: tail).eraseIdx j ∧
          pred j (weightSum res) (betaSeq res).tail.sum (vtBetaSyndrome res) = true) ∧
      ((∃ j, k ≤ j ∧ j < m + 1 ∧
          let u := (prefRev.reverse ++ curr :: tail).eraseIdx j
          pred j (weightSum u) (betaSeq u).tail.sum (vtBetaSyndrome u) = true) →
        (eraseIdxScan m W T S pred prev curr tail k suff prefRev).isSome) := by
  intro tail
  induction tail with
  | nil =>
    intro prev curr k suff prefRev hlen hk_len hk1 hp0 _ hW hT hS
    rcases hp0 with ⟨p0, hp0⟩
    have hp0_len : p0.length = k - 1 := by
      have h1 := congrArg List.length hp0
      simp only [List.length_reverse, hk_len, List.length_append, List.length_singleton] at h1
      omega
    have hk_eq_m : k = m := by
      simp only [List.length_append, List.length_reverse, hk_len, List.length_singleton] at hlen
      omega
    have hfull : prefRev.reverse ++ [curr] = p0 ++ [prev] ++ [curr] := by
      rw [hp0, List.append_assoc]
    have herase_k : (prefRev.reverse ++ [curr]).eraseIdx k = prefRev.reverse := by
      have hlen_p : prefRev.reverse.length = k := by simp [hk_len]
      rw [← hlen_p, List.eraseIdx_append_of_length_le le_rfl]
      simp
    have hw_eq : W - curr.val = weightSum prefRev.reverse := by
      rw [hW, weightSum_eraseIdx_eq prefRev.reverse curr []]
      simp
    have hsyn := betaTail_eraseIdx_last p0 prev curr
    have hs_eq : S - (if prev ≤ curr then 1 else 0) = (betaSeq prefRev.reverse).tail.sum := by
      rw [hS, hfull, hsyn.1, hp0]
      omega
    have hvt_eq :
        T - m * (if prev ≤ curr then 1 else 0) = vtBetaSyndrome prefRev.reverse := by
      rw [hT, hfull, hsyn.2, hp0, hp0_len]
      have hkm : k - 1 + 1 = m := by omega
      rw [hkm]
      omega
    unfold eraseIdxScan
    dsimp only
    rw [hw_eq, hs_eq, hvt_eq]
    constructor
    · intro res hres
      by_cases hcond : pred k (weightSum prefRev.reverse) (betaSeq prefRev.reverse).tail.sum
          (vtBetaSyndrome prefRev.reverse) = true
      · simp only [hcond, ↓reduceIte] at hres
        obtain rfl := Option.some.inj hres
        exact ⟨k, le_rfl, by omega, herase_k.symm, hcond⟩
      · simp only [hcond] at hres
        cases hres
    · rintro ⟨j, hjk, hj_lt, hj_pred⟩
      have hj_eq : j = k := by omega
      subst hj_eq
      rw [herase_k] at hj_pred
      simp only [hj_pred, ↓reduceIte]
      rfl
  | cons next rest ih =>
    intro prev curr k suff prefRev hlen hk_len hk1 hp0 hsuff hW hT hS
    rcases hp0 with ⟨p0, hp0⟩
    have hp0_len : p0.length = k - 1 := by
      have h1 := congrArg List.length hp0
      simp only [List.length_reverse, hk_len, List.length_append, List.length_singleton] at h1
      omega
    have hk_lt_m : k < m := by
      simp only [List.length_append, List.length_reverse, hk_len, List.length_cons] at hlen
      omega
    have hfull :
        prefRev.reverse ++ curr :: next :: rest = p0 ++ [prev, curr, next] ++ rest := by
      rw [hp0]
      simp [List.append_assoc]
    have herase_k :
        (prefRev.reverse ++ curr :: next :: rest).eraseIdx k =
          prefRev.reverse ++ (next :: rest) := by
      have hlen_p : prefRev.reverse.length = k := by simp [hk_len]
      rw [← hlen_p, List.eraseIdx_append_of_length_le le_rfl]
      simp
    have hw_eq : W - curr.val = weightSum (prefRev.reverse ++ (next :: rest)) := by
      rw [hW, weightSum_eraseIdx_eq prefRev.reverse curr (next :: rest)]
      omega
    have hsuff' : suff - (if curr ≤ next then 1 else 0) = (betaTail next rest).sum := by
      rw [hsuff, betaTail_cons, List.sum_cons]
      omega
    have hsyn := betaTail_eraseIdx_mid p0 prev curr next rest
    have hfull2 : p0 ++ [prev, next] ++ rest = prefRev.reverse ++ (next :: rest) := by
      rw [hp0]
      simp [List.append_assoc]
    have hs_eq :
        S + (if prev ≤ next then 1 else 0) -
            ((if prev ≤ curr then 1 else 0) + (if curr ≤ next then 1 else 0)) =
          (betaSeq (prefRev.reverse ++ (next :: rest))).tail.sum := by
      have h1 := hsyn.1
      rw [← hfull, ← hS, hfull2] at h1
      omega
    have hvt_eq :
        T + k * (if prev ≤ next then 1 else 0) -
            (k * (if prev ≤ curr then 1 else 0) + (k + 1) * (if curr ≤ next then 1 else 0) +
              (suff - (if curr ≤ next then 1 else 0))) =
          vtBetaSyndrome (prefRev.reverse ++ (next :: rest)) := by
      have h2 := hsyn.2
      have hlen1 : p0.length + 1 = k := by omega
      have hlen2 : p0.length + 2 = k + 1 := by omega
      rw [hlen1, hlen2] at h2
      rw [← hfull, ← hT, hfull2, ← hsuff'] at h2
      omega
    have ih' := ih curr next (k + 1) (suff - (if curr ≤ next then 1 else 0)) (curr :: prefRev)
      (by simpa [List.append_assoc] using hlen)
      (by simp [hk_len]) (by omega)
      ⟨prefRev.reverse, by simp⟩ hsuff'
      (by simpa [List.append_assoc] using hW)
      (by simpa [List.append_assoc] using hT)
      (by simpa [List.append_assoc] using hS)
    have hrec_eq : (curr :: prefRev).reverse ++ next :: rest =
        prefRev.reverse ++ curr :: next :: rest := by
      simp [List.append_assoc]
    rw [hrec_eq] at ih'
    unfold eraseIdxScan
    dsimp only
    rw [hw_eq, hs_eq, hvt_eq]
    constructor
    · intro res hres
      by_cases hcond : pred k (weightSum (prefRev.reverse ++ (next :: rest)))
          (betaSeq (prefRev.reverse ++ (next :: rest))).tail.sum
          (vtBetaSyndrome (prefRev.reverse ++ (next :: rest))) = true
      · simp only [hcond, ↓reduceIte] at hres
        obtain rfl := Option.some.inj hres
        exact ⟨k, le_rfl, by omega, herase_k.symm, hcond⟩
      · simp only [hcond] at hres
        obtain ⟨j, hjk, hj_lt, hj_res, hj_pred⟩ := ih'.1 res hres
        exact ⟨j, by omega, hj_lt, hj_res, hj_pred⟩
    · rintro ⟨j, hjk, hj_lt, hj_pred⟩
      by_cases hcond : pred k (weightSum (prefRev.reverse ++ (next :: rest)))
          (betaSeq (prefRev.reverse ++ (next :: rest))).tail.sum
          (vtBetaSyndrome (prefRev.reverse ++ (next :: rest))) = true
      · simp only [hcond, ↓reduceIte]
        rfl
      · simp only [hcond]
        have hj_ne : j ≠ k := by
          intro hjk'
          subst hjk'
          rw [herase_k] at hj_pred
          exact hcond hj_pred
        exact ih'.2 ⟨j, by omega, hj_lt, hj_pred⟩

private lemma eraseIdxScan0_eq_of_unique {q m : ℕ} (hm2 : 2 ≤ m)
    (pred : ℕ → ℕ → ℕ → ℕ → Bool) {r x : List (Fin q)} (hr : r.length = m + 1)
    (hex : ∃ k < m + 1, r.eraseIdx k = x ∧
      pred k (weightSum x) (betaSeq x).tail.sum (vtBetaSyndrome x) = true)
    (huniq : ∀ j < m + 1,
      let u := r.eraseIdx j
      pred j (weightSum u) (betaSeq u).tail.sum (vtBetaSyndrome u) = true → u = x) :
    eraseIdxScan0 m pred r = some x := by
  cases h_r : r with
  | nil => simp [h_r] at hr
  | cons r₀ rs =>
    cases rs with
    | nil =>
      simp [h_r] at hr
      omega
    | cons r₁ rs' =>
      cases rs' with
      | nil =>
        simp [h_r] at hr
        omega
      | cons r₂ rest =>
        have hr' : (r₀ :: r₁ :: r₂ :: rest).length = m + 1 := h_r ▸ hr
        have hsyn0 := betaTail_eraseIdx_zero_sum r₀ r₁ (r₂ :: rest)
        have h0_w :
            weightSum (r₀ :: r₁ :: r₂ :: rest) - r₀.val = weightSum (r₁ :: r₂ :: rest) := by
          simp [weightSum_cons]
        have h0_s :
            (betaSeq (r₀ :: r₁ :: r₂ :: rest)).tail.sum - (if r₀ ≤ r₁ then 1 else 0) =
              (betaSeq (r₁ :: r₂ :: rest)).tail.sum := by
          omega
        have h0_vt :
            natPosSum (betaSeq (r₀ :: r₁ :: r₂ :: rest)).tail -
                (betaSeq (r₀ :: r₁ :: r₂ :: rest)).tail.sum =
              vtBetaSyndrome (r₁ :: r₂ :: rest) := by
          have h2 := hsyn0.2
          rw [vtBetaSyndrome_def] at h2
          omega
        unfold eraseIdxScan0
        simp only [hr', ne_eq, not_true_eq_false, ↓reduceIte]
        rw [h0_w, h0_s, h0_vt]
        by_cases h0 : pred 0 (weightSum (r₁ :: r₂ :: rest))
            (betaSeq (r₁ :: r₂ :: rest)).tail.sum (vtBetaSyndrome (r₁ :: r₂ :: rest)) = true
        · simp only [h0, ↓reduceIte]
          congr 1
          have h0_res := huniq 0 (by omega) (by simpa [h_r] using h0)
          simpa [h_r] using h0_res
        · have h0_false : pred 0 (weightSum (r₁ :: r₂ :: rest))
              (betaSeq (r₁ :: r₂ :: rest)).tail.sum (vtBetaSyndrome (r₁ :: r₂ :: rest)) = false :=
            Bool.eq_false_iff.mpr h0
          simp only [h0_false, Bool.false_eq_true, ↓reduceIte]
          have hsuff :
              (betaSeq (r₀ :: r₁ :: r₂ :: rest)).tail.sum - (if r₀ ≤ r₁ then 1 else 0) =
                (betaTail r₁ (r₂ :: rest)).sum := by
            simp [betaSeq_cons, betaTail_cons]
          have hT_eq : natPosSum (betaSeq (r₀ :: r₁ :: r₂ :: rest)).tail =
              vtBetaSyndrome (r₀ :: r₁ :: r₂ :: rest) := by
            rw [vtBetaSyndrome_def]
          have hloop := eraseIdxScan_sound_and_complete
            (W := weightSum (r₀ :: r₁ :: r₂ :: rest))
            (T := natPosSum (betaSeq (r₀ :: r₁ :: r₂ :: rest)).tail)
            (S := (betaSeq (r₀ :: r₁ :: r₂ :: rest)).tail.sum)
            hm2 pred (r₂ :: rest) r₀ r₁ 1
            ((betaSeq (r₀ :: r₁ :: r₂ :: rest)).tail.sum - (if r₀ ≤ r₁ then 1 else 0)) [r₀]
            (by simpa using hr') rfl le_rfl ⟨[], rfl⟩ hsuff rfl
            (by simpa using hT_eq) rfl
          rw [h0_s] at hloop
          have hex1 :
              ∃ j, 1 ≤ j ∧ j < m + 1 ∧
                let u' := ([r₀].reverse ++ r₁ :: r₂ :: rest).eraseIdx j
                pred j (weightSum u') (betaSeq u').tail.sum (vtBetaSyndrome u') = true := by
            obtain ⟨k, hk_lt, hkx, hk_pred⟩ := hex
            rw [h_r] at hkx
            have hk_ne0 : k ≠ 0 := by
              intro hk0
              subst hk0
              rw [List.eraseIdx_zero] at hkx
              rw [← hkx] at hk_pred
              exact h0 hk_pred
            refine ⟨k, by omega, hk_lt, ?_⟩
            simpa [hkx] using hk_pred
          have hsome := hloop.2 hex1
          rw [Option.isSome_iff_exists] at hsome
          obtain ⟨res, hres⟩ := hsome
          rw [hres]
          congr 1
          obtain ⟨j, _, hj_lt, hj_res, hj_pred⟩ := hloop.1 res hres
          rw [hj_res] at hj_pred ⊢
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append] at hj_pred ⊢
          rw [← h_r] at hj_pred ⊢
          exact huniq j hj_lt hj_pred

/-- Explicit $O(n)$-time modified VT decoder for $C_{T(c,d)}(n)$, testing each candidate
deletion index via the $O(1)$ incremental syndrome update. -/
def decodeCT (q n c d : ℕ) (r : List (Fin q)) : Option (List (Fin q)) :=
  if r.length ≠ n + 1 then
    none
  else if n = 0 then
    if 0 = c % (2 * q) ∧ 0 = d then some [] else none
  else if n = 1 then
    match r with
    | [r₀, r₁] =>
      if r₁.val % (2 * q) = c % (2 * q) then some [r₁]
      else if r₀.val % (2 * q) = c % (2 * q) then some [r₀]
      else none
    | _ => none
  else
    eraseIdxScan0 n (fun _ w _ vt ↦ decide (w % (2 * q) = c % (2 * q) ∧ vt % n = d % n)) r

/-- Correctness of `decodeCT`: if $x \in C_{T(c,d)}(n)$ and $r$ is obtained from $x$ by a single
point insertion, then `decodeCT q n c d r = some x`. -/
theorem decodeCT_eq_of_isPointInsertion {q n c d : ℕ}
    {x r : List (Fin q)} (hx : x ∈ codeCT q n c d) (hins : IsPointInsertion x r) :
    decodeCT q n c d r = some x := by
  have hx_len : x.length = n := (mem_codeCT.mp hx).1
  rcases hins with ⟨u, w, v₀, rfl, rfl⟩
  have hr_len : (u ++ [v₀] ++ w).length = n + 1 := by
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_cons] at hx_len ⊢
    omega
  have hcheck : ∀ k : ℕ, k < n + 1 →
      (u ++ [v₀] ++ w).eraseIdx k ∈ codeCT q n c d →
      (u ++ [v₀] ++ w).eraseIdx k = u ++ w := by
    intro k hk hmem
    have hk' : k < (u ++ [v₀] ++ w).length := hr_len ▸ hk
    have hins' : IsPointInsertion ((u ++ [v₀] ++ w).eraseIdx k) (u ++ [v₀] ++ w) := by
      refine ⟨(u ++ [v₀] ++ w).take k, (u ++ [v₀] ++ w).drop (k + 1),
        (u ++ [v₀] ++ w)[k]'hk', List.eraseIdx_eq_take_drop_succ _ _, by simp⟩
    exact codeCT_corrects_pointInsertion hmem hx hins' ⟨u, w, v₀, rfl, rfl⟩
  have hk_ex : ∃ k < n + 1, (u ++ [v₀] ++ w).eraseIdx k = u ++ w := by
    refine ⟨u.length, by
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_cons] at hr_len ⊢
      omega, ?_⟩
    rw [List.append_assoc, List.singleton_append, List.eraseIdx_append_of_length_le le_rfl]
    simp
  by_cases hn0 : n = 0
  · subst hn0
    simp only [List.length_append] at hx_len
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu hw
    have hx0 := mem_codeCT.mp hx
    simp only [vtBetaSyndrome_def, Nat.mod_zero] at hx0
    unfold decodeCT
    simp [hx0.2.1.symm, hx0.2.2.symm]
  · by_cases hn1 : n = 1
    · subst hn1
      cases h_r : u ++ [v₀] ++ w with
      | nil => simp [h_r] at hr_len
      | cons r₀ rs =>
        cases rs with
        | nil => simp [h_r] at hr_len
        | cons r₁ rs' =>
          cases rs' with
          | nil =>
            have h0_mem : [r₁] ∈ codeCT q 1 c d ↔ r₁.val % (2 * q) = c % (2 * q) := by
              simp [mem_codeCT, vtBetaSyndrome_def, Nat.mod_one]
            have h1_mem : [r₀] ∈ codeCT q 1 c d ↔ r₀.val % (2 * q) = c % (2 * q) := by
              simp [mem_codeCT, vtBetaSyndrome_def, Nat.mod_one]
            unfold decodeCT
            simp only [List.length_cons, List.length_nil, ne_eq, not_true_eq_false, ↓reduceIte,
              Nat.one_ne_zero]
            split_ifs with h0 h1
            · exact congrArg some (by
                have h := hcheck 0 (by omega) (by rw [h_r]; exact h0_mem.mpr h0)
                simpa [h_r] using h)
            · exact congrArg some (by
                have h := hcheck 1 (by omega) (by rw [h_r]; exact h1_mem.mpr h1)
                simpa [h_r] using h)
            · exfalso
              obtain ⟨k, hk, hkx⟩ := hk_ex
              rw [h_r] at hkx
              interval_cases k
              · rw [List.eraseIdx_zero] at hkx
                rw [← hkx] at hx
                exact h0 (h0_mem.mp hx)
              · rw [List.eraseIdx_cons_succ, List.eraseIdx_zero] at hkx
                rw [← hkx] at hx
                exact h1 (h1_mem.mp hx)
          | cons _ _ => simp [h_r] at hr_len
    · unfold decodeCT
      simp only [hr_len, ne_eq, not_true_eq_false, ↓reduceIte, hn0, hn1]
      refine eraseIdxScan0_eq_of_unique (by omega) _ hr_len ?_ ?_
      · obtain ⟨k, hk, hkx⟩ := hk_ex
        exact ⟨k, hk, hkx, by simpa using (mem_codeCT.mp hx).2⟩
      · intro j hj u' hpred
        simp only [decide_eq_true_eq] at hpred
        have hj_len : u'.length = n := by
          dsimp [u']
          rw [List.length_eraseIdx_of_lt (hr_len ▸ hj), hr_len]
          omega
        exact hcheck j hj (mem_codeCT.mpr ⟨hj_len, hpred⟩)

/-- Explicit $O(m)$-time windowed decoder for $SVT_{(e,f,g)}(m, P, q)$: recovers the unique
codeword in `codeSVT q m P e f g` obtained by deleting a single symbol of $r$ at an index
$k \in [w_{\mathrm{lo}}, w_{\mathrm{hi}}]$ when $w_{\mathrm{hi}} - w_{\mathrm{lo}} \le P$. -/
def decodeSVT (q m P e f g wLo wHi : ℕ) (r : List (Fin q)) : Option (List (Fin q)) :=
  if r.length ≠ m + 1 then
    none
  else if m = 0 then
    if wLo ≤ 0 ∧ 0 = e % (P + 1) ∧ 0 = f % q ∧ 0 = g % 2 then some [] else none
  else if m = 1 then
    match r with
    | [r₀, r₁] =>
      if wLo ≤ 0 ∧ 1 % (P + 1) = e % (P + 1) ∧ r₁.val % q = f % q ∧ 1 % 2 = g % 2 then
        some [r₁]
      else if wLo ≤ 1 ∧ 1 ≤ wHi ∧
          1 % (P + 1) = e % (P + 1) ∧ r₀.val % q = f % q ∧ 1 % 2 = g % 2 then
        some [r₀]
      else none
    | _ => none
  else
    eraseIdxScan0 m (fun k w s vt ↦
      decide (wLo ≤ k ∧ k ≤ wHi ∧ (1 + s + vt) % (P + 1) = e % (P + 1) ∧
        w % q = f % q ∧ (1 + s) % 2 = g % 2)) r

private lemma eraseIdx_eraseIdx_comm_lt {α : Type*} :
    ∀ (L : List α) {a b : ℕ}, a < b → b < L.length →
      (L.eraseIdx a).eraseIdx (b - 1) = (L.eraseIdx b).eraseIdx a
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _ + 1, _, _ => by simp
  | x :: xs, a + 1, b + 1, hab, h => by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    simp only [List.eraseIdx_cons_succ, Nat.add_sub_cancel]
    exact congrArg (x :: ·) (@eraseIdx_eraseIdx_comm_lt α xs a (b' + 1)
      (by omega) (by simpa using h))

private lemma unique_codeSVT_of_window_eraseIdx {q m P e f g wLo wHi : ℕ}
    (hwin : wHi - wLo ≤ P) {r x y : List (Fin q)} (hr : r.length = m + 1)
    {j₁ j₂ : ℕ} (hj₁_lt : j₁ < m + 1) (hj₂_lt : j₂ < m + 1)
    (hj₁ : wLo ≤ j₁ ∧ j₁ ≤ wHi) (hj₂ : wLo ≤ j₂ ∧ j₂ ≤ wHi)
    (hx : x ∈ codeSVT q m P e f g) (hy : y ∈ codeSVT q m P e f g)
    (hx_eq : r.eraseIdx j₁ = x) (hy_eq : r.eraseIdx j₂ = y) :
    x = y := by
  have hsvt := isPBoundedSingleDelCode_codeSVT q m P e f g
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hcommon : x.eraseIdx (j₂ - 1) = y.eraseIdx j₁ := by
      rw [← hx_eq, ← hy_eq]
      exact eraseIdx_eraseIdx_comm_lt r hlt (hr ▸ hj₂_lt)
    have hxm : x.length = m := (mem_codeSVT.mp hx).1
    have hym : y.length = m := (mem_codeSVT.mp hy).1
    exact hsvt.2 x hx y hy j₁ (j₂ - 1) j₁ (by omega) (by omega) le_rfl (by omega)
      (by omega) (by omega) hcommon
  · rw [← hx_eq, ← hy_eq]
  · have hcommon : y.eraseIdx (j₁ - 1) = x.eraseIdx j₂ := by
      rw [← hx_eq, ← hy_eq]
      exact eraseIdx_eraseIdx_comm_lt r hgt (hr ▸ hj₁_lt)
    have hxm : x.length = m := (mem_codeSVT.mp hx).1
    have hym : y.length = m := (mem_codeSVT.mp hy).1
    exact (hsvt.2 y hy x hx j₂ (j₁ - 1) j₂ (by omega) (by omega) le_rfl (by omega)
      (by omega) (by omega) hcommon).symm

/-- Correctness of `decodeSVT`: if $x \in SVT_{(e,f,g)}(m, P, q)$ equals `r.eraseIdx k` for some
$k \in [w_{\mathrm{lo}}, w_{\mathrm{hi}}]$ with $w_{\mathrm{hi}} - w_{\mathrm{lo}} \le P$, then
`decodeSVT q m P e f g wLo wHi r = some x`. -/
theorem decodeSVT_eq_of_eraseIdx {q m P e f g wLo wHi : ℕ}
    (hwin : wHi - wLo ≤ P) {r x : List (Fin q)} (hr : r.length = m + 1)
    {k : ℕ} (hk_lt : k < m + 1) (hk_lo : wLo ≤ k) (hk_hi : k ≤ wHi)
    (hx : x ∈ codeSVT q m P e f g) (hx_eq : r.eraseIdx k = x) :
    decodeSVT q m P e f g wLo wHi r = some x := by
  have hunique := fun (j : ℕ) (hj_lt : j < m + 1) (hj_lo : wLo ≤ j) (hj_hi : j ≤ wHi)
      (hmem : r.eraseIdx j ∈ codeSVT q m P e f g) ↦
    unique_codeSVT_of_window_eraseIdx hwin hr hj_lt hk_lt ⟨hj_lo, hj_hi⟩ ⟨hk_lo, hk_hi⟩
      hmem hx rfl hx_eq
  by_cases hm0 : m = 0
  · subst hm0
    have hk0 : k = 0 := by omega
    subst hk0
    cases h_r : r with
    | nil => simp [h_r] at hr
    | cons r₀ rs =>
      cases rs with
      | nil =>
        rw [h_r, List.eraseIdx_zero] at hx_eq
        subst hx_eq
        have hx0 := mem_codeSVT.mp hx
        simp only [svtPosSyndrome_def, svtParitySyndrome_def] at hx0
        unfold decodeSVT
        simp [hk_lo, hx0.2.1.symm, hx0.2.2.1.symm, hx0.2.2.2.symm]
      | cons _ _ => simp [h_r] at hr
  · by_cases hm1 : m = 1
    · subst hm1
      cases h_r : r with
      | nil => simp [h_r] at hr
      | cons r₀ rs =>
        cases rs with
        | nil => simp [h_r] at hr
        | cons r₁ rs' =>
          cases rs' with
          | nil =>
            have h0_mem : [r₁] ∈ codeSVT q 1 P e f g ↔
                1 % (P + 1) = e % (P + 1) ∧ r₁.val % q = f % q ∧ 1 % 2 = g % 2 := by
              simp [mem_codeSVT, svtPosSyndrome_def, svtParitySyndrome_def]
            have h1_mem : [r₀] ∈ codeSVT q 1 P e f g ↔
                1 % (P + 1) = e % (P + 1) ∧ r₀.val % q = f % q ∧ 1 % 2 = g % 2 := by
              simp [mem_codeSVT, svtPosSyndrome_def, svtParitySyndrome_def]
            unfold decodeSVT
            simp only [List.length_cons, List.length_nil, ne_eq, not_true_eq_false, ↓reduceIte,
              Nat.one_ne_zero]
            split_ifs with h0 h1
            · exact congrArg some (by
                have h := hunique 0 (by omega) h0.1 (by omega)
                  (by rw [h_r]; exact h0_mem.mpr h0.2)
                simpa [h_r] using h)
            · exact congrArg some (by
                have h := hunique 1 (by omega) h1.1 h1.2.1
                  (by rw [h_r]; exact h1_mem.mpr h1.2.2)
                simpa [h_r] using h)
            · exfalso
              interval_cases k
              · rw [h_r, List.eraseIdx_zero] at hx_eq
                rw [← hx_eq] at hx
                exact h0 ⟨hk_lo, h0_mem.mp hx⟩
              · rw [h_r, List.eraseIdx_cons_succ, List.eraseIdx_zero] at hx_eq
                rw [← hx_eq] at hx
                exact h1 ⟨hk_lo, hk_hi, h1_mem.mp hx⟩
          | cons _ _ => simp [h_r] at hr
    · have hm2 : 2 ≤ m := by omega
      unfold decodeSVT
      simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte, hm0, hm1]
      refine eraseIdxScan0_eq_of_unique hm2 _ hr ?_ ?_
      · have hx_ne : x ≠ [] := by
          intro hnil
          have := (mem_codeSVT.mp hx).1
          simp only [hnil, List.length_nil] at this
          omega
        have hsvt := svtSyndromes_of_nonempty hx_ne
        have hmem := (mem_codeSVT.mp hx).2
        refine ⟨k, hk_lt, hx_eq, ?_⟩
        rw [decide_eq_true_eq, ← hsvt.2, ← hsvt.1]
        exact ⟨hk_lo, hk_hi, hmem⟩
      · intro j hj u hpred
        simp only [decide_eq_true_eq] at hpred
        have hu_len : u.length = m := by
          dsimp [u]
          rw [List.length_eraseIdx_of_lt (hr ▸ hj), hr]
          omega
        have hu_ne : u ≠ [] := by
          intro hnil
          simp [hnil] at hu_len
          omega
        have hsvt := svtSyndromes_of_nonempty hu_ne
        have hu_mem : u ∈ codeSVT q m P e f g := by
          rw [mem_codeSVT, hsvt.1, hsvt.2]
          exact ⟨hu_len, hpred.2.2⟩
        exact hunique j hj hpred.1 hpred.2.1 hu_mem

/-! ### RLL window localization and $2$-burst array decoder (`decodeArrayBurst`) -/

/-- Index of the first position where two lists differ (or the length of the shorter list if one
is a prefix of the other). -/
def firstMismatch {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then firstMismatch as bs + 1 else 0

private lemma le_firstMismatch_of_eraseIdx_eq {α : Type*} [DecidableEq α] :
    ∀ (r u : List α) {k : ℕ}, k < r.length → r.eraseIdx k = u → k ≤ firstMismatch r u
  | [], _, _, hk, _ => by simp at hk
  | _ :: _, [], k, _, her => by
    cases k with
    | zero => exact Nat.zero_le _
    | succ _ =>
      simp only [List.eraseIdx_cons_succ] at her
      cases her
  | _ :: _, _ :: _, 0, _, _ => Nat.zero_le _
  | a :: as, b :: bs, k' + 1, hk, her => by
    simp only [List.eraseIdx_cons_succ, List.cons.injEq] at her
    rcases her with ⟨rfl, hbs⟩
    simp only [firstMismatch, ↓reduceIte]
    exact Nat.succ_le_succ (le_firstMismatch_of_eraseIdx_eq as bs (by simpa using hk) hbs)

private lemma replicate_firstMismatch_cons_self_prefix {α : Type*} [DecidableEq α] (a : α)
    (as : List α) :
    List.replicate (firstMismatch (a :: as) as) a <+: as := by
  induction as with
  | nil => simp [firstMismatch]
  | cons b bs ih =>
    simp only [firstMismatch]
    split_ifs with hab
    · subst hab
      rw [List.replicate_succ]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩
    · simp

private lemma exists_replicate_infix_firstMismatch_sub {α : Type*} [DecidableEq α] :
    ∀ (r u : List α) {k : ℕ}, k < r.length → r.eraseIdx k = u →
      ∃ c : α, List.replicate (firstMismatch r u - k) c <:+: u
  | [], _, _, hk, _ => by simp at hk
  | a :: as, u, 0, _, her => by
    simp only [List.eraseIdx_zero] at her
    subst her
    exact ⟨a, (replicate_firstMismatch_cons_self_prefix a as).isInfix⟩
  | _ :: _, [], _ + 1, _, her => by
    simp only [List.eraseIdx_cons_succ] at her
    cases her
  | a :: as, b :: bs, k' + 1, hk, her => by
    simp only [List.eraseIdx_cons_succ, List.cons.injEq] at her
    rcases her with ⟨rfl, hbs⟩
    simp only [firstMismatch, ↓reduceIte, Nat.add_sub_add_right]
    obtain ⟨c, hc⟩ := exists_replicate_infix_firstMismatch_sub as bs (by simpa using hk) hbs
    exact ⟨c, hc.trans ⟨[a], [], by simp⟩⟩

/-- Explicit $O(n)$-time $2$-burst array decoder for codes built from
$A_2(x)_1 \in C_{T(h,w)}(m) \cap S_m(R)$ and
$A_2(x)_2 \in SVT_{(e,f,g)}(m, \lfloor R \rfloor + 1, q)$: decodes $A_2(r)_1$ via `decodeCT`,
localizes the insertion window of width $\lfloor R \rfloor + 1$ via `firstMismatch`, decodes
$A_2(r)_2$ via `decodeSVT`, and interleaves the two rows. -/
noncomputable def decodeArrayBurst (q n h w e f g : ℕ) (R : ℝ) (r : List (Fin q)) :
    Option (List (Fin q)) :=
  let m := n / 2
  let P := Nat.floor R + 1
  let r₁ := evenSubseq r
  let r₂ := oddSubseq r
  match decodeCT q m h w r₁ with
  | none => none
  | some u₁ =>
    let j := firstMismatch r₁ u₁
    let wLo := j - P
    let wHi := min j m
    match decodeSVT q m P e f g wLo wHi r₂ with
    | none => none
    | some u₂ => some (interleave u₁ u₂)

/-- Correctness of `decodeArrayBurst`: for even $n = 2m$, if $x$ satisfies
$A_2(x)_1 \in C_{T(h,w)}(m)$, $A_2(x)_1 \in S_m(R)$ with $0 \le R$, and
$A_2(x)_2 \in SVT_{(e,f,g)}(m, \lfloor R \rfloor + 1, q)$, and $r$ is obtained from $x$ by a burst
insertion of length $2$, then `decodeArrayBurst q n h w e f g R r = some x`. -/
theorem decodeArrayBurst_eq_of_isTwoBurstInsertion {q n h w e f g : ℕ} {R : ℝ}
    (hR : 0 ≤ R) {x r : List (Fin q)}
    (hx_ev : evenSubseq x ∈ codeCT q (n / 2) h w)
    (hx_rll : IsRll R (evenSubseq x))
    (hx_od : oddSubseq x ∈ codeSVT q (n / 2) (Nat.floor R + 1) e f g)
    (hburst : IsTwoBurstInsertion x r) :
    decodeArrayBurst q n h w e f g R r = some x := by
  obtain ⟨p₁, s₁, d₁, p₂, s₂, d₂, hx₁, hr₁, hx₂, hr₂, hp_rel⟩ :=
    array_split_of_isTwoBurstInsertion hburst
  have hins₁ : IsPointInsertion (evenSubseq x) (evenSubseq r) := ⟨p₁, s₁, d₁, hx₁, hr₁⟩
  have hdec₁ : decodeCT q (n / 2) h w (evenSubseq r) = some (evenSubseq x) :=
    decodeCT_eq_of_isPointInsertion hx_ev hins₁
  have her₁ : (evenSubseq r).eraseIdx p₁.length = evenSubseq x := by
    rw [hr₁, hx₁, List.append_assoc, List.singleton_append,
      List.eraseIdx_append_of_length_le le_rfl]
    simp
  have hp₁_lt : p₁.length < (evenSubseq r).length := by
    rw [hr₁]
    simp
  have hp₁_le_j : p₁.length ≤ firstMismatch (evenSubseq r) (evenSubseq x) :=
    le_firstMismatch_of_eraseIdx_eq (evenSubseq r) (evenSubseq x) hp₁_lt her₁
  have hj_sub_le :
      firstMismatch (evenSubseq r) (evenSubseq x) - p₁.length ≤ Nat.floor R := by
    obtain ⟨c, hc⟩ :=
      exists_replicate_infix_firstMismatch_sub (evenSubseq r) (evenSubseq x) hp₁_lt her₁
    have hc_le := (isRll_iff_forall_replicate hR (evenSubseq x)).mp hx_rll c
      (firstMismatch (evenSubseq r) (evenSubseq x) - p₁.length) hc
    exact Nat.le_floor hc_le
  have hm_od : (oddSubseq x).length = n / 2 := (mem_codeSVT.mp hx_od).1
  have hr₂_len : (oddSubseq r).length = n / 2 + 1 := by
    have hp₂_sum : p₂.length + s₂.length = n / 2 := by
      have h := congrArg List.length hx₂
      simp only [hm_od, List.length_append] at h
      exact h.symm
    rw [hr₂]
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons]
    omega
  have her₂ : (oddSubseq r).eraseIdx p₂.length = oddSubseq x := by
    rw [hr₂, hx₂, List.append_assoc, List.singleton_append,
      List.eraseIdx_append_of_length_le le_rfl]
    simp
  have hp₂_lt : p₂.length < n / 2 + 1 := by
    have h1 := congrArg List.length hx₂
    simp only [hm_od, List.length_append] at h1
    omega
  have hj_le_m : p₂.length ≤ n / 2 := by
    have h1 := congrArg List.length hx₂
    simp only [hm_od, List.length_append] at h1
    omega
  let j := firstMismatch (evenSubseq r) (evenSubseq x)
  let P := Nat.floor R + 1
  have hp₂_lo : j - P ≤ p₂.length := by
    rcases hp_rel with h | h <;> omega
  have hp₂_hi : p₂.length ≤ min j (n / 2) := by
    refine le_min ?_ hj_le_m
    rcases hp_rel with h | h <;> omega
  have hwin : min j (n / 2) - (j - P) ≤ P := by omega
  have hdec₂ :
      decodeSVT q (n / 2) P e f g (j - P) (min j (n / 2)) (oddSubseq r) =
        some (oddSubseq x) :=
    decodeSVT_eq_of_eraseIdx hwin hr₂_len hp₂_lt hp₂_lo hp₂_hi hx_od her₂
  unfold decodeArrayBurst
  dsimp only
  rw [hdec₁]
  dsimp only
  rw [hdec₂]
  simp [interleave_evenSubseq_oddSubseq]

/-! ### Full Algorithm 1 linear-time decoder (`decodeCF`) -/

private lemma floor_three_logb_add_three_eq (q n : ℕ) :
    Nat.floor (3 * Real.logb (q : ℝ) (n : ℝ) + 3) =
      Nat.floor (3 * Real.logb (q : ℝ) (n : ℝ) + 2) + 1 ∧
      0 ≤ 3 * Real.logb (q : ℝ) (n : ℝ) + 2 := by
  have hlog : 0 ≤ Real.logb (q : ℝ) (n : ℝ) := by
    by_cases hq : q ≤ 1
    · have hlogq : Real.log (q : ℝ) = 0 := by
        interval_cases q <;> simp
      simp [Real.logb, hlogq]
    · by_cases hn : n = 0
      · simp [hn, Real.logb]
      · exact Real.logb_nonneg (by exact_mod_cast (by omega : 1 < q))
          (by exact_mod_cast (by omega : 1 ≤ n))
  refine ⟨?_, by linarith⟩
  rw [show 3 * Real.logb (q : ℝ) (n : ℝ) + 3 = (3 * Real.logb (q : ℝ) (n : ℝ) + 2) + 1 by ring]
  exact Nat.floor_add_one (by linarith)

/-- Algorithm 1 linear-time decoder for $\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n)$:
1. Computes the signature $r = \sigma(y)$ in a single $O(|y|)$ pass.
2. Dispatches by $|r|$:
   * $|r| = n$: calls `decodeCab q n a b r` (no signature error or complementary substitution).
   * $|r| = n + 1$: calls `decodeCT q n a d r` (single point insertion in signature).
   * $|r| = n + 2$: calls `decodeArrayBurst q n h w e f g (3 * Real.logb q n + 2) r` ($2$-burst
     insertion in signature). -/
noncomputable def decodeCF (q n a b d h w e f g : ℕ) (y : List (Fin q)) :
    Option (List (Fin q)) :=
  let r := signature y
  if r.length = n then
    decodeCab q n a b r
  else if r.length = n + 1 then
    decodeCT q n a d r
  else if r.length = n + 2 then
    decodeArrayBurst q n h w e f g (3 * Real.logb (q : ℝ) (n : ℝ) + 2) r
  else
    none

/-- Correctness of `decodeCF`: for even $q$, any codeword
$x \in \mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n)$ and any noisy descendant $y \in D_{ct}^{*(\le 1)}(x)$,
the decoder recovers `decodeCF q n a b d h w e f g y = some x`. -/
theorem decodeCF_eq_of_noisyDescendant {q n a b d h w e f g : ℕ} (hq : Even q)
    {x y : List (Fin q)} (hx : x ∈ codeCF q n a b d h w e f g)
    (hy : y ∈ noisyDescendantCone x) :
    decodeCF q n a b d h w e f g y = some x := by
  rw [mem_codeCF] at hx
  rcases hx with ⟨hx_cab, hx_ct, hx_cb⟩
  rw [mem_codeCB] at hx_cb
  rcases hx_cb with ⟨hx_rll_irr, hx_ev, hx_od⟩
  have hx_irr : x ∈ irrWords q n := Finset.filter_subset _ _ hx_rll_irr
  have hx_len : x.length = n := (mem_irrWords.mp hx_irr).1
  have hx_rll : IsRll (3 * Real.logb (q : ℝ) (n : ℝ) + 2) (evenSubseq x) :=
    (mem_irrRllWords.mp hx_rll_irr).2.2.2
  obtain ⟨hfl, hR_nonneg⟩ := floor_three_logb_add_three_eq q n
  rw [hfl] at hx_od
  rcases signature_mem_noisyDescendantCone_cases hx_irr hy with
      hsig_eq | hpoint | hcompl | hburst
  · have hlen_r : (signature y).length = n := by rw [hsig_eq, hx_len]
    unfold decodeCF
    simp only [hlen_r, ↓reduceIte]
    exact decodeCab_eq_of_eq_or_complPointSub hq hx_cab (Or.inl hsig_eq)
  · have hlen_r : (signature y).length = n + 1 := by
      rw [hpoint.length_eq, hx_len]
    unfold decodeCF
    simp only [hlen_r, show ¬(n + 1 = n) by omega, ↓reduceIte]
    exact decodeCT_eq_of_isPointInsertion hx_ct hpoint
  · have hlen_r : (signature y).length = n := by
      rw [hcompl.length_eq, hx_len]
    unfold decodeCF
    simp only [hlen_r, ↓reduceIte]
    exact decodeCab_eq_of_eq_or_complPointSub hq hx_cab (Or.inr hcompl)
  · have hlen_r : (signature y).length = n + 2 := by
      rw [hburst.length_eq, hx_len]
    unfold decodeCF
    simp only [hlen_r, show ¬(n + 2 = n) by omega, show ¬(n + 2 = n + 1) by omega, ↓reduceIte]
    exact decodeArrayBurst_eq_of_isTwoBurstInsertion hR_nonneg hx_ev hx_rll hx_od hburst

/-- Concrete counterexample showing that the literal complement update $x_i \leftarrow q - 1 - v$
fails to recover a genuine codeword $x \in \mathcal{C}_{F(6,3,3,3,1,3,3,0)}(4)$ over
$\mathbb{Z}_4$, whereas the repaired decoder `decodeCF` (via `decodeCab` updating
$x_i \leftarrow v$) recovers $x$. -/
theorem alg1_literal_update_counterexample :
    let x : List (Fin 4) := [0, 1, 3, 2]
    let y : List (Fin 4) := [0, 1, 0, 3, 2]
    let r : List (Fin 4) := signature y
    x ∈ codeCF 4 4 6 3 3 3 1 3 3 0 ∧
      y ∈ noisyDescendantCone x ∧
      r = [0, 1, 0, 2] ∧
      decodeCF 4 4 6 3 3 3 1 3 3 0 y = some x ∧
      decodeCabLiteralAlg1 4 4 6 3 r = some [0, 1, 0, 2] ∧
      decodeCabLiteralAlg1 4 4 6 3 r ≠ some x := by
  have hlog : Real.logb ((4 : ℕ) : ℝ) ((4 : ℕ) : ℝ) = 1 := by
    norm_num [Real.logb_self_eq_one]
  have hfl : Nat.floor (3 * Real.logb ((4 : ℕ) : ℝ) ((4 : ℕ) : ℝ) + 3) = 6 := by
    rw [hlog]
    norm_num
  have hcab : ([0, 1, 3, 2] : List (Fin 4)) ∈ codeCab 4 4 6 3 := by decide
  have hct : ([0, 1, 3, 2] : List (Fin 4)) ∈ codeCT 4 4 6 3 := by decide
  have hirr : ([0, 1, 3, 2] : List (Fin 4)) ∈ irrWords 4 4 := by decide
  have hirr' := mem_irrWords.mp hirr
  have hev_len : (evenSubseq ([0, 1, 3, 2] : List (Fin 4))).length = 4 / 2 := by simp
  have hrll : IsRll (3 * Real.logb ((4 : ℕ) : ℝ) ((4 : ℕ) : ℝ) + 2)
      (evenSubseq ([0, 1, 3, 2] : List (Fin 4))) := by
    rw [isRll_iff, hlog]
    have hmax : maxRunLength (evenSubseq ([0, 1, 3, 2] : List (Fin 4))) = 1 := by decide
    rw [hmax]
    norm_num
  have hev_ct : evenSubseq ([0, 1, 3, 2] : List (Fin 4)) ∈ codeCT 4 (4 / 2) 3 1 := by decide
  have hod_svt : oddSubseq ([0, 1, 3, 2] : List (Fin 4)) ∈
      codeSVT 4 (4 / 2) (Nat.floor (3 * Real.logb ((4 : ℕ) : ℝ) ((4 : ℕ) : ℝ) + 3)) 3 3 0 := by
    rw [hfl]
    decide
  have hx_cf : ([0, 1, 3, 2] : List (Fin 4)) ∈ codeCF 4 4 6 3 3 3 1 3 3 0 := by
    rw [mem_codeCF, mem_codeCB, mem_irrRllWords]
    exact ⟨hcab, hct, ⟨hirr'.1, hirr'.2, hev_len, hrll⟩, hev_ct, hod_svt⟩
  have hy_cone : ([0, 1, 0, 3, 2] : List (Fin 4)) ∈
      noisyDescendantCone ([0, 1, 3, 2] : List (Fin 4)) := by
    right
    refine ⟨[0, 1, 3, 2], [0, 1, 0, 3, 2], .refl, ?_, .refl⟩
    exact ⟨[0, 1], [3, 2], 0, rfl, rfl⟩
  have hdec_cab : decodeCab 4 4 6 3 ([0, 1, 0, 2] : List (Fin 4)) =
      some ([0, 1, 3, 2] : List (Fin 4)) :=
    decodeCab_eq_of_eq_or_complPointSub (by decide) hcab
      (Or.inr ⟨[0, 1], [2], 3, rfl, rfl⟩)
  have hlit_eq : decodeCabLiteralAlg1 4 4 6 3 ([0, 1, 0, 2] : List (Fin 4)) =
      some ([0, 1, 0, 2] : List (Fin 4)) := by
    have hws : weightSum ([0, 1, 0, 2] : List (Fin 4)) = 3 := by decide
    have hpws : posWeightSum ([0, 1, 0, 2] : List (Fin 4)) = 10 := by decide
    have hdiff0 : (((3 : ℤ) - (6 : ℤ)) % (2 * (4 : ℤ))) = 5 := by norm_num
    have hdelta : (if (5 : ℤ) < 4 then (5 : ℤ) else 5 - 2 * 4) = -3 := by norm_num
    have hv : Int.toNat (((4 : ℤ) - 1 - (-3)) / 2) = 3 := by norm_num
    have hdiff1 : (((10 : ℤ) - (3 : ℤ)) % (16 : ℤ)) = 7 := by norm_num
    have hg : Nat.gcd (-3 : ℤ).natAbs (4 * 4) = 1 := by decide
    have hMdiv : (4 * 4) / 1 = 16 := by norm_num
    let s : ℤ := -Nat.gcdA 3 16
    have hbez : (16 : ℤ) ∣ (-3 * s - 1) := by
      have h := Nat.gcd_eq_gcd_ab 3 16
      have hgcd : Nat.gcd 3 16 = 1 := by decide
      rw [hgcd] at h
      norm_num at h
      refine ⟨-Nat.gcdB 3 16, ?_⟩
      dsimp [s]
      linarith
    have hi : Int.toNat (((7 / (1 : ℤ)) * s) % (16 : ℤ)) = 3 := by
      let z : ℤ := ((7 / (1 : ℤ)) * s) % (16 : ℤ)
      have hz0 : 0 ≤ z := Int.emod_nonneg _ (by norm_num)
      have hz16 : z < 16 := Int.emod_lt_of_pos _ (by norm_num)
      have hz_dvd : (16 : ℤ) ∣ (z - 7 * s) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
        simp [z]
      have hmul : (16 : ℤ) ∣ (3 * (z - 3)) := by
        have h1 : (16 : ℤ) ∣ (-3) * (z - 7 * s) := dvd_mul_of_dvd_right hz_dvd _
        have h2 : (16 : ℤ) ∣ 7 * (-3 * s - 1) := dvd_mul_of_dvd_right hbez _
        have hsum := dvd_add h1 h2
        have hlin : (-3) * (z - 7 * s) + 7 * (-3 * s - 1) = -(3 * (z - 3)) - 16 := by ring
        rw [hlin] at hsum
        have hpos : (16 : ℤ) ∣ (-(3 * (z - 3)) - 16) + 16 := dvd_add hsum dvd_rfl
        have hneg : (16 : ℤ) ∣ -(3 * (z - 3)) := by simpa using hpos
        exact Int.dvd_neg.mp hneg
      have hdvd_nat : 16 ∣ (z - 3).natAbs * 3 := by
        have hd := Int.natAbs_dvd_natAbs.mpr hmul
        rw [Int.natAbs_mul] at hd
        simpa [mul_comm] using hd
      have h16 : 16 ∣ (z - 3).natAbs :=
        (by decide : Nat.Coprime 16 3).dvd_of_dvd_mul_right hdvd_nat
      have hlt : (z - 3).natAbs < 16 := by omega
      have hz_eq : z = 3 := by
        have := Nat.eq_zero_of_dvd_of_lt h16 hlt
        omega
      rw [show (((7 / (1 : ℤ)) * s) % (16 : ℤ)) = z from rfl, hz_eq]
      rfl
    unfold decodeCabLiteralAlg1
    rw [hdec_cab, Option.map_some]
    rw [hws, hpws]
    simp only [Nat.reduceMod, Nat.reduceMul, Nat.reduceEqDiff, false_and, ↓reduceIte]
    simp only [Nat.cast_ofNat, hdiff0, hdelta, hv]
    simp only [show (3 : ℕ) < 4 by norm_num, ↓reduceDIte]
    simp only [Nat.cast_ofNat, hdiff1, hg, hMdiv]
    have hs_eq : (if (0 : ℤ) ≤ -3 then (Nat.gcdA (-3 : ℤ).natAbs (4 * 4) : ℤ)
        else -Nat.gcdA (-3 : ℤ).natAbs (4 * 4)) = s := by
      simp [s]
    rw [hs_eq]
    rw [show (7 / ((1 : ℕ) : ℤ) * s % (16 : ℤ)).toNat = 3 by simpa using hi]
    rfl
  have hsig_y : signature ([0, 1, 0, 3, 2] : List (Fin 4)) = [0, 1, 0, 2] := rfl
  refine ⟨hx_cf, hy_cone, rfl, decodeCF_eq_of_noisyDescendant (by decide) hx_cf hy_cone, ?_, ?_⟩
  · rw [hsig_y]
    exact hlit_eq
  · rw [hsig_y, hlit_eq]
    decide

end Papers.arxiv_2509_24161
