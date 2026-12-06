module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2507_05719.BoltzmannDist

/-!
# Single-Particle Shift Operations and the Multiset Shift Channel

This module constructs the single-particle downgrade and upgrade operations on `Sym (Fin N) K`,
proves their mutual inversion and multiset-coefficient identities, and defines the sum-preserving
Markov transition channel `shiftChannel` on `Sym (Fin N) K` from Subsection 8.2 of Bart Jacobs
(`arXiv:2507.05719`).

## Main declarations

* `Papers.arxiv_2507_05719.downgradeSym`: Single-particle downgrade `d ↦ d - 1` on
  `Sym (Fin N) K`, with multiplicity, sum, and `multisetCoef` identity
  `Papers.arxiv_2507_05719.multisetCoef_downgradeSym_mul_count`.
* `Papers.arxiv_2507_05719.upgradeSym`: Single-particle upgrade `u ↦ u + 1` on `Sym (Fin N) K`,
  mutual inverse to `Papers.arxiv_2507_05719.downgradeSym`, with
  `Papers.arxiv_2507_05719.multisetCoef_upgradeSym_mul_count`.
* `Papers.arxiv_2507_05719.upgradeChannel`: Non-top particle upgrade distribution used in the
  second half of a Markov shift step.
* `Papers.arxiv_2507_05719.shiftChannel`: Sum-preserving Markov transition channel on
  `Sym (Fin N) K`, with evaluation `Papers.arxiv_2507_05719.shiftChannel_apply` and support
  sum-preservation `Papers.arxiv_2507_05719.multisetSum_eq_of_mem_support_shiftChannel`.

## Source correspondence

Formalizes the downgrade/upgrade mechanics and `\shift` channel definition in Subsection 8.2 of
Bart Jacobs, *"Discrete Boltzmann distributions via multisets
and their coefficients"*, `arXiv:2507.05719` (`boltzmann-coefficients.tex`):

* Intermediate downgrade `\varphi_{d}` and upgrade `\varphi_{d} - 1|u\rangle + 1|u + 1\rangle`:
  `Papers.arxiv_2507_05719.downgradeSym`, `Papers.arxiv_2507_05719.upgradeSym`,
  `Papers.arxiv_2507_05719.upgradeSym_downgradeSym`,
  `Papers.arxiv_2507_05719.downgradeSym_upgradeSym`.
* Shift channel `\shift` on multisets: `Papers.arxiv_2507_05719.upgradeChannel`,
  `Papers.arxiv_2507_05719.shiftChannel`, `Papers.arxiv_2507_05719.shiftChannel_apply`,
  `Papers.arxiv_2507_05719.multisetSum_eq_of_mem_support_shiftChannel`.

## Formalization Notes

The definition of `\shift` implicitly requires `1 ≤ N` and `1 ≤ K` so that level `0` exists and
multisets have nonzero size `K`.
-/

public section

namespace Papers.arxiv_2507_05719

open scoped ENNReal

/-! ### Single-step downgrade and upgrade on multisets -/

/-- Single-step downgrade on `φ : Sym (Fin N) K`: replaces one copy of `d` (with `0 < d.val` and
`d ∈ φ.val`) by `⟨d.val - 1, _⟩`. -/
def downgradeSym {N K : ℕ} (φ : Sym (Fin N) K) (d : Fin N) (hd : 0 < d.val)
    (hmem : d ∈ φ.val) : Sym (Fin N) K :=
  ⟨⟨d.val - 1, by omega⟩ ::ₘ φ.val.erase d, by
    rw [Multiset.card_cons, Multiset.card_erase_of_mem hmem, Nat.pred_eq_sub_one]
    have hcard : φ.val.card = K := φ.2
    have hK : 0 < K := by
      rw [← hcard]
      exact Multiset.card_pos.mpr fun h0 ↦ by rw [h0] at hmem; exact Multiset.notMem_zero _ hmem
    rw [hcard]
    omega⟩

/-- Underlying multiset of `downgradeSym φ d hd hmem`. -/
theorem downgradeSym_val {N K : ℕ} (φ : Sym (Fin N) K) (d : Fin N) (hd : 0 < d.val)
    (hmem : d ∈ φ.val) :
    (downgradeSym φ d hd hmem).val = ⟨d.val - 1, by omega⟩ ::ₘ φ.val.erase d := by
  rfl

/-- Multiplicity of `d` decreases by `1` in `downgradeSym φ d hd hmem`. -/
theorem count_downgradeSym_self {N K : ℕ} (φ : Sym (Fin N) K) (d : Fin N) (hd : 0 < d.val)
    (hmem : d ∈ φ.val) :
    (downgradeSym φ d hd hmem).val.count d = φ.val.count d - 1 := by
  have hne : (⟨d.val - 1, by omega⟩ : Fin N) ≠ d := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  rw [downgradeSym_val, Multiset.count_cons_of_ne hne.symm, Multiset.count_erase_self]

/-- Multiplicity of `⟨d.val - 1, _⟩` increases by `1` in `downgradeSym φ d hd hmem`. -/
theorem count_downgradeSym_pred {N K : ℕ} (φ : Sym (Fin N) K) (d : Fin N) (hd : 0 < d.val)
    (hmem : d ∈ φ.val) :
    (downgradeSym φ d hd hmem).val.count ⟨d.val - 1, by omega⟩ =
      φ.val.count ⟨d.val - 1, by omega⟩ + 1 := by
  have hne : (⟨d.val - 1, by omega⟩ : Fin N) ≠ d := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  rw [downgradeSym_val, Multiset.count_cons_self, Multiset.count_erase_of_ne hne]

/-- Multiplicities outside `{d, ⟨d.val - 1, _⟩}` are unchanged by `downgradeSym φ d hd hmem`. -/
theorem count_downgradeSym_of_ne {N K : ℕ} (φ : Sym (Fin N) K) (d : Fin N) (hd : 0 < d.val)
    (hmem : d ∈ φ.val) {x : Fin N} (hxd : x ≠ d)
    (hxp : x ≠ ⟨d.val - 1, by omega⟩) :
    (downgradeSym φ d hd hmem).val.count x = φ.val.count x := by
  rw [downgradeSym_val, Multiset.count_cons_of_ne hxp, Multiset.count_erase_of_ne hxd]

/-- The downgraded element `⟨d.val - 1, _⟩` belongs to `downgradeSym φ d hd hmem`. -/
theorem pred_mem_downgradeSym {N K : ℕ} (φ : Sym (Fin N) K) (d : Fin N) (hd : 0 < d.val)
    (hmem : d ∈ φ.val) :
    (⟨d.val - 1, by omega⟩ : Fin N) ∈ (downgradeSym φ d hd hmem).val := by
  rw [downgradeSym_val]
  exact Multiset.mem_cons_self _ _

/-- In `downgradeSym φ d hd hmem`, the multiplicity of the top level `N - 1` is strictly less
than `K`. -/
theorem count_last_downgradeSym_lt {N K : ℕ} (hN : 1 ≤ N) (φ : Sym (Fin N) K) (d : Fin N)
    (hd : 0 < d.val) (hmem : d ∈ φ.val) :
    (downgradeSym φ d hd hmem).val.count ⟨N - 1, by omega⟩ < K := by
  let χ := downgradeSym φ d hd hmem
  let p : Fin N := ⟨d.val - 1, by omega⟩
  let top : Fin N := ⟨N - 1, by omega⟩
  have hne : p ≠ top := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [p, top] at hv
    have hd_lt := d.isLt
    omega
  have hp_pos : 0 < χ.val.count p :=
    Multiset.count_pos.mpr (pred_mem_downgradeSym φ d hd hmem)
  have hsum : χ.val.count p + χ.val.count top ≤ K := by
    have hcard := sum_count_eq_size χ
    have hsub : {p, top} ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun x : Fin N ↦ χ.val.count x) hsub
    rw [Finset.sum_pair hne, hcard] at hle
    exact hle
  have hlt : χ.val.count top < K := by omega
  exact hlt

/-- Downgrading one particle reduces `multisetSum` by `1`. -/
theorem multisetSum_downgradeSym {N K : ℕ} (φ : Sym (Fin N) K) (d : Fin N) (hd : 0 < d.val)
    (hmem : d ∈ φ.val) :
    multisetSum (downgradeSym φ d hd hmem) + 1 = multisetSum φ := by
  rw [multisetSum_eq_map_sum, multisetSum_eq_map_sum, downgradeSym_val]
  rw [Multiset.map_cons, Multiset.sum_cons]
  have hcons : d ::ₘ φ.val.erase d = φ.val := Multiset.cons_erase hmem
  have hmap : (φ.val.map Fin.val).sum = d.val + ((φ.val.erase d).map Fin.val).sum := by
    conv_lhs => rw [← hcons, Multiset.map_cons, Multiset.sum_cons]
  rw [hmap]
  dsimp only
  omega

/-- Single-step upgrade on `χ : Sym (Fin N) K`: replaces one copy of `u` (with `u.val + 1 < N`
and `u ∈ χ.val`) by `⟨u.val + 1, hu⟩`. -/
def upgradeSym {N K : ℕ} (χ : Sym (Fin N) K) (u : Fin N) (hu : u.val + 1 < N)
    (hmem : u ∈ χ.val) : Sym (Fin N) K :=
  ⟨⟨u.val + 1, hu⟩ ::ₘ χ.val.erase u, by
    rw [Multiset.card_cons, Multiset.card_erase_of_mem hmem, Nat.pred_eq_sub_one]
    have hcard : χ.val.card = K := χ.2
    have hK : 0 < K := by
      rw [← hcard]
      exact Multiset.card_pos.mpr fun h0 ↦ by rw [h0] at hmem; exact Multiset.notMem_zero _ hmem
    rw [hcard]
    omega⟩

/-- Underlying multiset of `upgradeSym χ u hu hmem`. -/
theorem upgradeSym_val {N K : ℕ} (χ : Sym (Fin N) K) (u : Fin N) (hu : u.val + 1 < N)
    (hmem : u ∈ χ.val) :
    (upgradeSym χ u hu hmem).val = ⟨u.val + 1, hu⟩ ::ₘ χ.val.erase u := by
  rfl

/-- Multiplicity of `u` decreases by `1` in `upgradeSym χ u hu hmem`. -/
theorem count_upgradeSym_self {N K : ℕ} (χ : Sym (Fin N) K) (u : Fin N) (hu : u.val + 1 < N)
    (hmem : u ∈ χ.val) :
    (upgradeSym χ u hu hmem).val.count u = χ.val.count u - 1 := by
  have hne : (⟨u.val + 1, hu⟩ : Fin N) ≠ u := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  rw [upgradeSym_val, Multiset.count_cons_of_ne hne.symm, Multiset.count_erase_self]

/-- Multiplicity of `⟨u.val + 1, hu⟩` increases by `1` in `upgradeSym χ u hu hmem`. -/
theorem count_upgradeSym_succ {N K : ℕ} (χ : Sym (Fin N) K) (u : Fin N) (hu : u.val + 1 < N)
    (hmem : u ∈ χ.val) :
    (upgradeSym χ u hu hmem).val.count ⟨u.val + 1, hu⟩ =
      χ.val.count ⟨u.val + 1, hu⟩ + 1 := by
  have hne : (⟨u.val + 1, hu⟩ : Fin N) ≠ u := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  rw [upgradeSym_val, Multiset.count_cons_self, Multiset.count_erase_of_ne hne]

/-- Multiplicities outside `{u, ⟨u.val + 1, hu⟩}` are unchanged by `upgradeSym χ u hu hmem`. -/
theorem count_upgradeSym_of_ne {N K : ℕ} (χ : Sym (Fin N) K) (u : Fin N) (hu : u.val + 1 < N)
    (hmem : u ∈ χ.val) {x : Fin N} (hxu : x ≠ u)
    (hxs : x ≠ ⟨u.val + 1, hu⟩) :
    (upgradeSym χ u hu hmem).val.count x = χ.val.count x := by
  rw [upgradeSym_val, Multiset.count_cons_of_ne hxs, Multiset.count_erase_of_ne hxu]

/-- The upgraded element `⟨u.val + 1, hu⟩` belongs to `upgradeSym χ u hu hmem`. -/
theorem succ_mem_upgradeSym {N K : ℕ} (χ : Sym (Fin N) K) (u : Fin N) (hu : u.val + 1 < N)
    (hmem : u ∈ χ.val) :
    (⟨u.val + 1, hu⟩ : Fin N) ∈ (upgradeSym χ u hu hmem).val := by
  rw [upgradeSym_val]
  exact Multiset.mem_cons_self _ _

/-- Upgrading one particle increases `multisetSum` by `1`. -/
theorem multisetSum_upgradeSym {N K : ℕ} (χ : Sym (Fin N) K) (u : Fin N) (hu : u.val + 1 < N)
    (hmem : u ∈ χ.val) :
    multisetSum (upgradeSym χ u hu hmem) = multisetSum χ + 1 := by
  rw [multisetSum_eq_map_sum, multisetSum_eq_map_sum, upgradeSym_val]
  rw [Multiset.map_cons, Multiset.sum_cons]
  have hcons : u ::ₘ χ.val.erase u = χ.val := Multiset.cons_erase hmem
  have hmap : (χ.val.map Fin.val).sum = u.val + ((χ.val.erase u).map Fin.val).sum := by
    conv_lhs => rw [← hcons, Multiset.map_cons, Multiset.sum_cons]
  rw [hmap]
  dsimp only
  omega

/-- Upgrading at `⟨d.val - 1, _⟩` inverts downgrading at `d`. -/
@[simp]
theorem upgradeSym_downgradeSym {N K : ℕ} (φ : Sym (Fin N) K) (d : Fin N) (hd : 0 < d.val)
    (hmem : d ∈ φ.val) :
    upgradeSym (downgradeSym φ d hd hmem) ⟨d.val - 1, by omega⟩
      (by rw [Fin.val_mk, Nat.sub_add_cancel hd]; exact d.isLt)
      (pred_mem_downgradeSym φ d hd hmem) = φ := by
  refine Sym.ext ?_
  rw [← Sym.val_eq_coe, ← Sym.val_eq_coe, upgradeSym_val, downgradeSym_val,
    Multiset.erase_cons_head]
  have hsucc :
      (⟨(⟨d.val - 1, by omega⟩ : Fin N).val + 1,
        by rw [Fin.val_mk, Nat.sub_add_cancel hd]; exact d.isLt⟩ : Fin N) = d :=
    Fin.ext (by dsimp only; omega)
  rw [hsucc, Multiset.cons_erase hmem]

/-- Downgrading at `⟨u.val + 1, hu⟩` inverts upgrading at `u`. -/
@[simp]
theorem downgradeSym_upgradeSym {N K : ℕ} (χ : Sym (Fin N) K) (u : Fin N) (hu : u.val + 1 < N)
    (hmem : u ∈ χ.val) :
    downgradeSym (upgradeSym χ u hu hmem) ⟨u.val + 1, hu⟩ (by simp)
      (succ_mem_upgradeSym χ u hu hmem) = χ := by
  refine Sym.ext ?_
  rw [← Sym.val_eq_coe, ← Sym.val_eq_coe, downgradeSym_val, upgradeSym_val,
    Multiset.erase_cons_head]
  have hpred : (⟨(⟨u.val + 1, hu⟩ : Fin N).val - 1, by simp⟩ : Fin N) = u :=
    Fin.ext (by dsimp only; omega)
  rw [hpred, Multiset.cons_erase hmem]

/-- Key combinatorial identity for detailed balance:
`multisetCoef φ * φ.val.count d = multisetCoef χ * χ.val.count ⟨d.val - 1, _⟩`
for `χ = downgradeSym φ d hd hmem`. -/
theorem multisetCoef_downgradeSym_mul_count {N K : ℕ} (φ : Sym (Fin N) K) (d : Fin N)
    (hd : 0 < d.val) (hmem : d ∈ φ.val) :
    multisetCoef φ * φ.val.count d =
      multisetCoef (downgradeSym φ d hd hmem) *
        (downgradeSym φ d hd hmem).val.count ⟨d.val - 1, by omega⟩ := by
  let χ := downgradeSym φ d hd hmem
  let p : Fin N := ⟨d.val - 1, by omega⟩
  have hne : p ≠ d := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [p] at hv
    omega
  let rest : Finset (Fin N) := (Finset.univ.erase d).erase p
  let R : ℕ := ∏ x ∈ rest, Nat.factorial (φ.val.count x)
  let P : ℕ := Nat.factorial (φ.val.count d - 1) * Nat.factorial (φ.val.count p) * R
  have hP_pos : 0 < P :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  have hp_mem : p ∈ Finset.univ.erase d := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hR_chi : ∏ x ∈ rest, Nat.factorial (χ.val.count x) = R := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    simp only [rest, Finset.mem_erase] at hx
    rw [count_downgradeSym_of_ne φ d hd hmem hx.2.1 hx.1]
  have hprod_phi : ∏ x : Fin N, Nat.factorial (φ.val.count x) = φ.val.count d * P := by
    have hsplit :
        ∏ x : Fin N, Nat.factorial (φ.val.count x) =
          Nat.factorial (φ.val.count d) * (Nat.factorial (φ.val.count p) * R) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
        (fun x ↦ Nat.factorial (φ.val.count x)) (Finset.mem_univ d),
        ← Finset.mul_prod_erase (Finset.univ.erase d)
        (fun x ↦ Nat.factorial (φ.val.count x)) hp_mem]
    have hcnt_pos : 0 < φ.val.count d := Multiset.count_pos.mpr hmem
    have hfac :
        Nat.factorial (φ.val.count d) = φ.val.count d * Nat.factorial (φ.val.count d - 1) :=
      (Nat.mul_factorial_pred hcnt_pos.ne').symm
    rw [hsplit, hfac]
    dsimp only [P]
    ring
  have hprod_chi : ∏ x : Fin N, Nat.factorial (χ.val.count x) = χ.val.count p * P := by
    have hsplit :
        ∏ x : Fin N, Nat.factorial (χ.val.count x) =
          Nat.factorial (χ.val.count d) *
            (Nat.factorial (χ.val.count p) * ∏ x ∈ rest, Nat.factorial (χ.val.count x)) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
        (fun x ↦ Nat.factorial (χ.val.count x)) (Finset.mem_univ d),
        ← Finset.mul_prod_erase (Finset.univ.erase d)
        (fun x ↦ Nat.factorial (χ.val.count x)) hp_mem]
    have hcd : χ.val.count d = φ.val.count d - 1 := count_downgradeSym_self φ d hd hmem
    have hcp : χ.val.count p = φ.val.count p + 1 := count_downgradeSym_pred φ d hd hmem
    have hfac_p :
        Nat.factorial (χ.val.count p) = χ.val.count p * Nat.factorial (φ.val.count p) := by
      rw [hcp, Nat.factorial_succ]
    rw [hsplit, hcd, hR_chi, hfac_p]
    dsimp only [P]
    ring
  refine Nat.eq_of_mul_eq_mul_right hP_pos ?_
  calc
    (multisetCoef φ * φ.val.count d) * P
      = multisetCoef φ * (φ.val.count d * P) := by ring
    _ = multisetCoef φ * ∏ x : Fin N, Nat.factorial (φ.val.count x) := by rw [hprod_phi]
    _ = Nat.factorial K := multisetCoef_mul_prod_factorial φ
    _ = multisetCoef χ * ∏ x : Fin N, Nat.factorial (χ.val.count x) :=
        (multisetCoef_mul_prod_factorial χ).symm
    _ = multisetCoef χ * (χ.val.count p * P) := by rw [hprod_chi]
    _ = (multisetCoef χ * χ.val.count p) * P := by ring

/-- Dual combinatorial identity for `upgradeSym`:
`multisetCoef (upgradeSym χ u hu hmem) * (upgradeSym χ u hu hmem).val.count ⟨u.val + 1, hu⟩ =`
`multisetCoef χ * χ.val.count u`. -/
theorem multisetCoef_upgradeSym_mul_count {N K : ℕ} (χ : Sym (Fin N) K) (u : Fin N)
    (hu : u.val + 1 < N) (hmem : u ∈ χ.val) :
    multisetCoef (upgradeSym χ u hu hmem) *
        (upgradeSym χ u hu hmem).val.count ⟨u.val + 1, hu⟩ =
      multisetCoef χ * χ.val.count u := by
  have h := multisetCoef_downgradeSym_mul_count (upgradeSym χ u hu hmem) ⟨u.val + 1, hu⟩
    (by simp) (succ_mem_upgradeSym χ u hu hmem)
  have hdg :
      downgradeSym (upgradeSym χ u hu hmem) ⟨u.val + 1, hu⟩ (by simp)
        (succ_mem_upgradeSym χ u hu hmem) = χ :=
    downgradeSym_upgradeSym χ u hu hmem
  have hpred : (⟨(⟨u.val + 1, hu⟩ : Fin N).val - 1, by simp⟩ : Fin N) = u :=
    Fin.ext (by dsimp only; omega)
  rwa [hdg, hpred] at h

/-! ### Shift Markov chain on multisets -/

/-- Non-top particle upgrade distribution on `χ : Sym (Fin N) K` (provided at least one particle
lies below `N - 1`): picks a level `u` with `u.val + 1 < N` with probability
`χ.val.count u / (K - χ.val.count ⟨N - 1, _⟩)` and returns `upgradeSym χ u _ _`. -/
noncomputable def upgradeChannel {N K : ℕ} (hN : 1 ≤ N) (χ : Sym (Fin N) K)
    (hχ : χ.val.count ⟨N - 1, by omega⟩ < K) : PMF (Sym (Fin N) K) :=
  (PMF.ofFintype
    (fun u : Fin N ↦
      if u.val + 1 < N then
        (χ.val.count u : ℝ≥0∞) / ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)
      else 0)
    (by
      have hden_ne : ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by omega)
      have hsum_nat :
          (∑ u : Fin N, if u.val + 1 < N then χ.val.count u else 0) =
            K - χ.val.count ⟨N - 1, by omega⟩ := by
        have htop :
            ∑ u : Fin N, χ.val.count u =
              χ.val.count ⟨N - 1, by omega⟩ +
                ∑ u ∈ Finset.univ.erase ⟨N - 1, by omega⟩, χ.val.count u :=
          (Finset.add_sum_erase Finset.univ (fun u : Fin N ↦ χ.val.count u)
            (Finset.mem_univ _)).symm
        have hiff : ∀ u : Fin N, u.val + 1 < N ↔ u ≠ ⟨N - 1, by omega⟩ := by
          intro u
          rw [ne_eq, Fin.ext_iff]
          dsimp only
          have hu := u.isLt
          omega
        have hsub :
            (∑ u : Fin N, if u.val + 1 < N then χ.val.count u else 0) =
              ∑ u ∈ Finset.univ.erase ⟨N - 1, by omega⟩, χ.val.count u := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            hiff u, and_true]
        rw [hsub]
        have hcard : ∑ u : Fin N, χ.val.count u = K := sum_count_eq_size χ
        omega
      have hterm :
          ∀ u : Fin N,
            (if u.val + 1 < N then
              (χ.val.count u : ℝ≥0∞) / ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)
            else 0) =
              ((if u.val + 1 < N then χ.val.count u else 0 : ℕ) : ℝ≥0∞) *
                ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)⁻¹ := by
        intro u
        split_ifs <;> simp [div_eq_mul_inv]
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.sum_mul, ← Nat.cast_sum, hsum_nat,
        ← div_eq_mul_inv]
      exact ENNReal.div_self hden_ne (ENNReal.natCast_ne_top _))).bind fun u ↦
    if hu : u.val + 1 < N then
      if hmem : u ∈ χ.val then PMF.pure (upgradeSym χ u hu hmem)
      else PMF.pure χ
    else PMF.pure χ

/-- Pointwise evaluation of `upgradeChannel hN χ hχ ψ`. -/
theorem upgradeChannel_apply {N K : ℕ} (hN : 1 ≤ N) (χ : Sym (Fin N) K)
    (hχ : χ.val.count ⟨N - 1, by omega⟩ < K) (ψ : Sym (Fin N) K) :
    upgradeChannel hN χ hχ ψ =
      ∑ u : Fin N, if hu : u.val + 1 < N then
        if hmem : u ∈ χ.val then
          if upgradeSym χ u hu hmem = ψ then
            (χ.val.count u : ℝ≥0∞) / ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)
          else 0
        else 0
      else 0 := by
  rw [upgradeChannel, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change (if u.val + 1 < N then
      (χ.val.count u : ℝ≥0∞) / ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)
    else 0) * _ = _
  by_cases hu : u.val + 1 < N
  · by_cases hum : u ∈ χ.val
    · simp only [hu, hum, ↓reduceIte, ↓reduceDIte, PMF.pure_apply, eq_comm (a := ψ)]
      split_ifs <;> simp
    · have hcnt : χ.val.count u = 0 := Multiset.count_eq_zero_of_notMem hum
      trans 0
      · rw [ite_eq_left hu, hcnt, Nat.cast_zero, ENNReal.zero_div, zero_mul]
      · symm
        rw [dite_eq_left hu, dite_eq_right hum]
  · trans 0
    · simp [hu]
    · symm
      rw [dite_eq_right hu]

/-- Sum-preserving shift Markov transition channel on `Sym (Fin N) K` (for `1 ≤ N` and `1 ≤ K`):
picks a particle via `flrn hK φ`; if it is at level `0`, stays at `φ`, and otherwise downgrades
it one level to `χ` and upgrades one non-top particle in `χ` one level. -/
noncomputable def shiftChannel {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (φ : Sym (Fin N) K) :
    PMF (Sym (Fin N) K) :=
  (flrn hK φ).bind fun d ↦
    if hd : 0 < d.val then
      if hmem : d ∈ φ.val then
        upgradeChannel hN (downgradeSym φ d hd hmem) (count_last_downgradeSym_lt hN φ d hd hmem)
      else PMF.pure φ
    else PMF.pure φ

/-- Explicit transition formula for `shiftChannel hN hK φ ψ`. -/
theorem shiftChannel_apply {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (φ ψ : Sym (Fin N) K) :
    shiftChannel hN hK φ ψ =
      (if φ = ψ then (φ.val.count ⟨0, hN⟩ : ℝ≥0∞) / (K : ℝ≥0∞) else 0) +
        ∑ d : Fin N, if hd : 0 < d.val then
          if hdm : d ∈ φ.val then
            ∑ u : Fin N, if hu : u.val + 1 < N then
              if hum : u ∈ (downgradeSym φ d hd hdm).val then
                if upgradeSym (downgradeSym φ d hd hdm) u hu hum = ψ then
                  ((φ.val.count d : ℝ≥0∞) / (K : ℝ≥0∞)) *
                    (((downgradeSym φ d hd hdm).val.count u : ℝ≥0∞) /
                      ((K - (downgradeSym φ d hd hdm).val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞))
                else 0
              else 0
            else 0
          else 0
        else 0 := by
  rw [shiftChannel, PMF.bind_apply, tsum_fintype]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ ⟨0, hN⟩)]
  have hzero_term :
      flrn hK φ ⟨0, hN⟩ *
          (if hd : 0 < (⟨0, hN⟩ : Fin N).val then
            if hmem : (⟨0, hN⟩ : Fin N) ∈ φ.val then
              upgradeChannel hN (downgradeSym φ ⟨0, hN⟩ hd hmem)
                (count_last_downgradeSym_lt hN φ ⟨0, hN⟩ hd hmem)
            else PMF.pure φ
          else PMF.pure φ) ψ =
        if φ = ψ then (φ.val.count ⟨0, hN⟩ : ℝ≥0∞) / (K : ℝ≥0∞) else 0 := by
    have hnot : ¬ (0 < (⟨0, hN⟩ : Fin N).val) := by simp
    rw [dite_eq_right hnot, PMF.pure_apply, flrn_apply, eq_comm (a := ψ)]
    split_ifs <;> simp
  rw [hzero_term]
  congr 1
  have hzero_rhs :
      (if hd : 0 < (⟨0, hN⟩ : Fin N).val then
        if hdm : (⟨0, hN⟩ : Fin N) ∈ φ.val then
          ∑ u : Fin N, if hu : u.val + 1 < N then
            if hum : u ∈ (downgradeSym φ ⟨0, hN⟩ hd hdm).val then
              if upgradeSym (downgradeSym φ ⟨0, hN⟩ hd hdm) u hu hum = ψ then
                ((φ.val.count ⟨0, hN⟩ : ℝ≥0∞) / (K : ℝ≥0∞)) *
                  (((downgradeSym φ ⟨0, hN⟩ hd hdm).val.count u : ℝ≥0∞) /
                    ((K - (downgradeSym φ ⟨0, hN⟩ hd hdm).val.count
                      ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞))
              else 0
            else 0
          else 0
        else 0
      else 0) = 0 := by
    have hnot : ¬ (0 < (⟨0, hN⟩ : Fin N).val) := by simp
    rw [dite_eq_right hnot]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ ⟨0, hN⟩),
    hzero_rhs, zero_add]
  refine Finset.sum_congr rfl fun d hd_mem ↦ ?_
  have hd_pos : 0 < d.val := by
    rw [Finset.mem_erase, ne_eq, Fin.ext_iff] at hd_mem
    dsimp only at hd_mem
    omega
  rw [dite_eq_left hd_pos, dite_eq_left hd_pos, flrn_apply]
  by_cases hdm : d ∈ φ.val
  · rw [dite_eq_left hdm, dite_eq_left hdm, upgradeChannel_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp
  · have hcnt : φ.val.count d = 0 := Multiset.count_eq_zero_of_notMem hdm
    rw [dite_eq_right hdm, dite_eq_right hdm, hcnt, Nat.cast_zero, ENNReal.zero_div, zero_mul]

/-- `shiftChannel` preserves the element sum `multisetSum`: every `ψ` in the support of
`shiftChannel hN hK φ` has `multisetSum ψ = multisetSum φ`. -/
theorem multisetSum_eq_of_mem_support_shiftChannel {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    {φ ψ : Sym (Fin N) K} (hψ : ψ ∈ (shiftChannel hN hK φ).support) :
    multisetSum ψ = multisetSum φ := by
  rw [PMF.mem_support_iff, shiftChannel_apply] at hψ
  rcases add_ne_zero.mp hψ with hstay | hmove
  · by_cases hEq : φ = ψ
    · rw [hEq]
    · exact absurd (by simp [hEq]) hstay
  · obtain ⟨d, _, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmove
    by_cases hd : 0 < d.val
    · rw [dite_eq_left hd] at hd_ne
      by_cases hdm : d ∈ φ.val
      · rw [dite_eq_left hdm] at hd_ne
        obtain ⟨u, _, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd_ne
        by_cases hu : u.val + 1 < N
        · rw [dite_eq_left hu] at hu_ne
          by_cases hum : u ∈ (downgradeSym φ d hd hdm).val
          · rw [dite_eq_left hum] at hu_ne
            by_cases hEq : upgradeSym (downgradeSym φ d hd hdm) u hu hum = ψ
            · rw [← hEq, multisetSum_upgradeSym, multisetSum_downgradeSym]
            · exact absurd (ite_eq_right hEq) hu_ne
          · exact absurd (dite_eq_right hum) hu_ne
        · exact absurd (dite_eq_right hu) hu_ne
      · exact absurd (dite_eq_right hdm) hd_ne
    · exact absurd (dite_eq_right hd) hd_ne

end Papers.arxiv_2507_05719
