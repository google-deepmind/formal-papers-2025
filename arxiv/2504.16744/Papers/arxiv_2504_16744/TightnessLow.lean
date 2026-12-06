module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen,
   "Traffic-Oblivious Multi-Commodity Flow Network Design", arXiv:2504.16744,
   https://arxiv.org/abs/2504.16744, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16744.LPApprox
public import Papers.arxiv_2504_16744.RelatedWork
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_16744.LPApproxTools
import TauCeti.Combinatorics.Network.Excess

/-!
# Tightness for Low `α = 1/q` and Integrality Gap on Trees (Section 6)

Formalizes the potential-based LP duality and complementary slackness tool, **Lemma 2**
(`th:mcfs_approx_tightness_low`, `main.tex:1233-1282`), and **Remark 2** (`main.tex:1500-1510`)
of `arXiv:2504.16744`:

- `CapacitatedDigraph.sum_potential_diff_mul_flow` and `CapacitatedDigraph.lp_potential_duality`:
  potential-based LP duality and full complementary slackness (tight capacity, upper-bound slack,
  and reduced-cost slack).
- **Lemma 2 (`approx_ratio_tight_inv_alpha`)**: for every `q > 1` and `α = 1 / q`, there exists a
  simple complete bidirected graph `G` on `q + 1` vertices whose optimal integral MMCFS solution is
  a Hamiltonian cycle `H` of size `q + 1`, while the uniform solution `x* ≡ α` (with direct flow
  `f*`) is both a projected extreme point (`IsProjectedBasicLPOptimal`) and an `(x, f)`-space
  extreme point (`IsBasicLPOptimal`) whose rounded edge set has cardinality `(1 / α) * |H|`.
- **Remark 2 (`integrality_gap_med_eq_univ`, `integrality_gap_tree_example`)**: on every finite
  simple DAG whose MED is the entire edge set (in particular, directed trees), the unique optimal
  integral solution is `E`, the unique optimal LP solution is `x* ≡ α`, the integrality gap is
  `1 / α`, and LP rounding returns the exact optimal integral solution `E`.
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti

namespace CapacitatedDigraph

variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype V] [DecidableEq V]

/-! ### Potential-Based LP Duality and Complementary Slackness -/

omit [IsStrictOrderedRing K] in
/-- Potential telescoping identity for a conserved flow: for any vertex potential `φ : V → K` and
any flow `f` conserving demand `d` from `s` to `t`,
`∑ a, (φ a.2.1 - φ a.1) * f a = d * (φ t - φ s)`. -/
theorem sum_potential_diff_mul_flow (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {s t : V} {d : K} {f : G.Edge → K} (hf_cons : G.FlowConserves s t d f) (φ : V → K) :
    ∑ a : G.Edge, (φ a.2.1 - φ a.1) * f a = d * (φ t - φ s) := by
  have h1 : ∑ a : G.Edge, (φ a.2.1 - φ a.1) * f a =
      ∑ u : V, ∑ v : V, ∑ h : G.Hom u v, (φ v * f ⟨u, v, h⟩ - φ u * f ⟨u, v, h⟩) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    ring
  rw [h1]
  have hsub :
      (∑ u : V, ∑ v : V, ∑ h : G.Hom u v, (φ v * f ⟨u, v, h⟩ - φ u * f ⟨u, v, h⟩)) =
      (∑ v : V, φ v * ∑ u : V, ∑ h : G.Hom u v, f ⟨u, v, h⟩) -
      (∑ u : V, φ u * ∑ v : V, ∑ h : G.Hom u v, f ⟨u, v, h⟩) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [Finset.mul_sum]
  rw [hsub, ← Finset.sum_sub_distrib]
  have hex : ∑ v : V, (φ v * ∑ u : V, ∑ h : G.Hom u v, f ⟨u, v, h⟩ -
        φ v * ∑ w : V, ∑ h : G.Hom v w, f ⟨v, w, h⟩) =
      ∑ v : V, φ v * ((if v = t then d else 0) - (if v = s then d else 0)) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← mul_sub]
    congr 1
    have hc := hf_cons v
    rw [excessAt_def] at hc
    exact hc
  rw [hex]
  have hterm : ∀ v : V, φ v * ((if v = t then d else 0) - (if v = s then d else 0)) =
      (if v = t then φ t * d else 0) - (if v = s then φ s * d else 0) := by
    intro v
    rw [mul_sub]
    congr 1
    · by_cases hvt : v = t
      · subst hvt; simp
      · simp [hvt]
    · by_cases hvs : v = s
      · subst hvs; simp
      · simp [hvs]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Potential-based LP duality and complementary slackness for LP (1): given non-negative
multipliers `lam : G.Edge → K` and per-commodity vertex potentials `φ : G.Edge → V → K` with
`φ c a.2.1 - φ c a.1 ≤ (G.ecap a)⁻¹ + lam a`, every LP-feasible `s = (x, f)` satisfies the dual
lower bound; moreover, at equality, capacity constraints are tight and both upper-bound and
reduced-cost complementary slackness hold. -/
theorem lp_potential_duality (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α : K} (lam : G.Edge → K) (hlam : ∀ e, 0 ≤ lam e)
    (φ : G.Edge → V → K)
    (hpot : ∀ c a : G.Edge, φ c a.2.1 - φ c a.1 ≤ (G.ecap a)⁻¹ + lam a)
    {s : G.LPState} (hfeas : G.LPFeasible α s) :
    ∑ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) - ∑ e : G.Edge, lam e * G.ecap e ≤
      G.lpObj s.1 ∧
    (G.lpObj s.1 =
      ∑ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) - ∑ e : G.Edge, lam e * G.ecap e →
      (∀ e : G.Edge, ∑ c : G.Edge, s.2 c e = s.1 e * G.ecap e) ∧
      (∀ e : G.Edge, lam e * (1 - s.1 e) = 0) ∧
      (∀ c a : G.Edge, ((G.ecap a)⁻¹ + lam a - (φ c a.2.1 - φ c a.1)) * s.2 c a = 0)) := by
  rcases hfeas with ⟨_, hx1, hf0, hfcons, hfcap⟩
  let w : G.Edge → K := fun e ↦ (G.ecap e)⁻¹ + lam e
  have hw_pos : ∀ e, 0 < w e := fun e ↦
    add_pos_of_pos_of_nonneg (inv_pos.2 (G.ecap_pos e)) (hlam e)
  let T1 : K := ∑ c : G.Edge, ∑ a : G.Edge, (w a - (φ c a.2.1 - φ c a.1)) * s.2 c a
  let T2 : K := ∑ e : G.Edge, w e * (s.1 e * G.ecap e - ∑ c : G.Edge, s.2 c e)
  let T3 : K := ∑ e : G.Edge, lam e * G.ecap e * (1 - s.1 e)
  have hT1_nn : 0 ≤ T1 := Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg (sub_nonneg.2 (hpot c a)) (hf0 c a)
  have hT2_nn : 0 ≤ T2 := Finset.sum_nonneg fun e _ ↦
    mul_nonneg (hw_pos e).le (sub_nonneg.2 (hfcap e))
  have hT3_nn : 0 ≤ T3 := Finset.sum_nonneg fun e _ ↦
    mul_nonneg (mul_nonneg (hlam e) (G.ecap_pos e).le) (sub_nonneg.2 (hx1 e))
  have hT1_eq : T1 = (∑ e : G.Edge, w e * ∑ c : G.Edge, s.2 c e) -
      ∑ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) := by
    have h1 : T1 = (∑ c : G.Edge, ∑ a : G.Edge, w a * s.2 c a) -
        ∑ c : G.Edge, ∑ a : G.Edge, (φ c a.2.1 - φ c a.1) * s.2 c a := by
      simp_rw [T1, sub_mul, Finset.sum_sub_distrib]
    rw [h1]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
    · exact Finset.sum_congr rfl fun c _ ↦ G.sum_potential_diff_mul_flow (hfcons c) (φ c)
  have hT23_eq : T2 + T3 = G.lpObj s.1 + (∑ e : G.Edge, lam e * G.ecap e) -
      ∑ e : G.Edge, w e * ∑ c : G.Edge, s.2 c e := by
    have h2 : T2 = (∑ e : G.Edge, w e * (s.1 e * G.ecap e)) -
        ∑ e : G.Edge, w e * ∑ c : G.Edge, s.2 c e := by
      simp_rw [T2, mul_sub, Finset.sum_sub_distrib]
    have hsum : (∑ e : G.Edge, w e * (s.1 e * G.ecap e)) + T3 =
        G.lpObj s.1 + ∑ e : G.Edge, lam e * G.ecap e := by
      rw [← Finset.sum_add_distrib, lpObj_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [w]
      have hne : G.ecap e ≠ 0 := (G.ecap_pos e).ne'
      field_simp [hne]; ring
    linarith
  have hgap : T1 + T2 + T3 = G.lpObj s.1 -
      (∑ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) -
        ∑ e : G.Edge, lam e * G.ecap e) := by
    linarith
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hT1_0 : T1 = 0 := by linarith
  have hT2_0 : T2 = 0 := by linarith
  have hT3_0 : T3 = 0 := by linarith
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun c a ↦ ?_⟩
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
      mul_nonneg (hw_pos e').le (sub_nonneg.2 (hfcap e'))).1 hT2_0 e (Finset.mem_univ e)
    rcases mul_eq_zero.1 hterm with hw0 | hsub0
    · exact absurd hw0 (hw_pos e).ne'
    · linarith
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
      mul_nonneg (mul_nonneg (hlam e') (G.ecap_pos e').le) (sub_nonneg.2 (hx1 e'))).1
      hT3_0 e (Finset.mem_univ e)
    have hre : G.ecap e * (lam e * (1 - s.1 e)) = 0 := by linarith
    rcases mul_eq_zero.1 hre with hc0 | h0
    · exact absurd hc0 (G.ecap_pos e).ne'
    · exact h0
  · have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦
      Finset.sum_nonneg fun a' _ ↦ mul_nonneg (sub_nonneg.2 (hpot c' a')) (hf0 c' a')).1
      hT1_0 c (Finset.mem_univ c)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
      mul_nonneg (sub_nonneg.2 (hpot c a')) (hf0 c a')).1 hinner a (Finset.mem_univ a)

end CapacitatedDigraph

/-! ### Lemma 2 (`th:mcfs_approx_tightness_low`): Exact Ratio `1 / α` for `α = 1 / q` -/

/-- Cyclic distance along the Hamiltonian cycle `0 → 1 → ⋯ → q → 0` on `Fin (q + 1)`. -/
private def cyclicEta (q : ℕ) (u v : Fin (q + 1)) : ℕ :=
  (v.1 + (q + 1) - u.1) % (q + 1)

private theorem cyclicEta_self (q : ℕ) (u : Fin (q + 1)) : cyclicEta q u u = 0 := by
  dsimp only [cyclicEta]
  have : u.1 + (q + 1) - u.1 = q + 1 := by omega
  rw [this, Nat.mod_self]

private theorem cyclicEta_lt (q : ℕ) (u v : Fin (q + 1)) : cyclicEta q u v < q + 1 :=
  Nat.mod_lt _ (Nat.succ_pos q)

private theorem cyclicEta_le (q : ℕ) (u v : Fin (q + 1)) : cyclicEta q u v ≤ q :=
  Nat.lt_succ_iff.1 (cyclicEta_lt q u v)

private theorem cyclicEta_eq_zero_iff (q : ℕ) (u v : Fin (q + 1)) :
    cyclicEta q u v = 0 ↔ u = v := by
  constructor
  · intro h
    dsimp only [cyclicEta] at h
    have hu := u.isLt; have hv := v.isLt
    by_cases hle : u.1 ≤ v.1
    · have h1 : v.1 + (q + 1) - u.1 = (v.1 - u.1) + (q + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rintro rfl; exact cyclicEta_self q u

private theorem cyclicEta_pos {q : ℕ} {u v : Fin (q + 1)} (h : u ≠ v) :
    0 < cyclicEta q u v :=
  Nat.pos_of_ne_zero fun h0 ↦ h ((cyclicEta_eq_zero_iff q u v).1 h0)

private theorem cyclicEta_add_mod (q : ℕ) (u w v : Fin (q + 1)) :
    (cyclicEta q u w + cyclicEta q w v) % (q + 1) = cyclicEta q u v := by
  dsimp only [cyclicEta]
  rw [Nat.mod_add_mod, Nat.add_mod_mod]
  have hu := u.isLt; have hw := w.isLt; have hv := v.isLt
  have heq : w.1 + (q + 1) - u.1 + (v.1 + (q + 1) - w.1) =
      (v.1 + (q + 1) - u.1) + (q + 1) := by omega
  rw [heq, Nat.add_mod_right]

private theorem cyclicEta_add_eq_of_le {q : ℕ} {s u w : Fin (q + 1)}
    (h : cyclicEta q s u + cyclicEta q u w ≤ q) :
    cyclicEta q s w = cyclicEta q s u + cyclicEta q u w := by
  rw [← cyclicEta_add_mod q s u w, Nat.mod_eq_of_lt (by omega)]

private theorem cyclicEta_eq_left_of_eq {q : ℕ} {s u v : Fin (q + 1)}
    (h : cyclicEta q s u = cyclicEta q s v) : u = v := by
  have hm := cyclicEta_add_mod q s u v
  rw [h] at hm
  have h1 := cyclicEta_lt q s v
  have h2 := cyclicEta_lt q u v
  have h0 : cyclicEta q u v = 0 := by
    by_cases hsum : cyclicEta q s v + cyclicEta q u v < q + 1
    · rw [Nat.mod_eq_of_lt hsum] at hm; omega
    · have hsub : cyclicEta q s v + cyclicEta q u v =
          (cyclicEta q s v + cyclicEta q u v - (q + 1)) + (q + 1) := by omega
      have hmod : (cyclicEta q s v + cyclicEta q u v - (q + 1)) % (q + 1) =
          cyclicEta q s v + cyclicEta q u v - (q + 1) := Nat.mod_eq_of_lt (by omega)
      rw [hsub, Nat.add_mod_right, hmod] at hm; omega
  exact (cyclicEta_eq_zero_iff q u v).1 h0

private theorem cyclicEta_eq_right_of_eq {q : ℕ} {u v t : Fin (q + 1)}
    (h : cyclicEta q u t = cyclicEta q v t) : u = v := by
  have hm := cyclicEta_add_mod q u v t
  rw [← h] at hm
  have h1 := cyclicEta_lt q u v
  have h2 := cyclicEta_lt q u t
  have h0 : cyclicEta q u v = 0 := by
    by_cases hsum : cyclicEta q u v + cyclicEta q u t < q + 1
    · rw [Nat.mod_eq_of_lt hsum] at hm; omega
    · have hsub : cyclicEta q u v + cyclicEta q u t =
          (cyclicEta q u v + cyclicEta q u t - (q + 1)) + (q + 1) := by omega
      have hmod : (cyclicEta q u v + cyclicEta q u t - (q + 1)) % (q + 1) =
          cyclicEta q u v + cyclicEta q u t - (q + 1) := Nat.mod_eq_of_lt (by omega)
      rw [hsub, Nat.add_mod_right, hmod] at hm; omega
  exact (cyclicEta_eq_zero_iff q u v).1 h0

private def cyclicNext (q : ℕ) (u : Fin (q + 1)) : Fin (q + 1) :=
  ⟨(u.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩

private def cyclicPrev (q : ℕ) (u : Fin (q + 1)) : Fin (q + 1) :=
  ⟨(u.1 + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩

private theorem cyclicEta_eq_one_iff_right {q : ℕ} (hq : 1 ≤ q) (u v : Fin (q + 1)) :
    cyclicEta q u v = 1 ↔ v = cyclicNext q u := by
  constructor
  · intro h
    dsimp only [cyclicEta] at h
    have hu := u.isLt; have hv := v.isLt
    apply Fin.ext; dsimp only [cyclicNext]
    by_cases hle : u.1 ≤ v.1
    · have h1 : v.1 + (q + 1) - u.1 = (v.1 - u.1) + (q + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      rw [show u.1 + 1 = v.1 by omega, Nat.mod_eq_of_lt hv]
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      have huq : u.1 = q := by omega
      have hv0 : v.1 = 0 := by omega
      rw [huq, hv0, Nat.mod_self]
  · rintro rfl
    dsimp only [cyclicEta, cyclicNext]
    have hu := u.isLt
    by_cases hlt : u.1 + 1 < q + 1
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 : u.1 + 1 + (q + 1) - u.1 = 1 + (q + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have huq : u.1 = q := by omega
      rw [huq, Nat.mod_self]
      have h1 : 0 + (q + 1) - q = 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem cyclicEta_eq_one_iff_left {q : ℕ} (hq : 1 ≤ q) (u v : Fin (q + 1)) :
    cyclicEta q u v = 1 ↔ u = cyclicPrev q v := by
  rw [cyclicEta_eq_one_iff_right hq]
  constructor
  · intro h
    have hval := congrArg Fin.val h
    dsimp only [cyclicNext] at hval
    apply Fin.ext; dsimp only [cyclicPrev]
    have hu := u.isLt; have hv := v.isLt
    by_cases hlt : u.1 + 1 < q + 1
    · rw [Nat.mod_eq_of_lt hlt] at hval
      have h1 : v.1 + q = u.1 + (q + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    · have huq : u.1 = q := by omega
      rw [huq, Nat.mod_self] at hval
      rw [hval, zero_add, Nat.mod_eq_of_lt (by omega), huq]
  · rintro rfl
    apply Fin.ext; dsimp only [cyclicNext, cyclicPrev]
    have hv := v.isLt
    by_cases hv0 : v.1 = 0
    · rw [hv0, zero_add]
      have hmq : q % (q + 1) = q := Nat.mod_eq_of_lt (Nat.lt_succ_self q)
      rw [hmq, Nat.mod_self]
    · have h1 : v.1 + q = (v.1 - 1) + (q + 1) := by omega
      have hmv : (v.1 - 1) % (q + 1) = v.1 - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.add_mod_right, hmv, show v.1 - 1 + 1 = v.1 by omega, Nat.mod_eq_of_lt hv]

private theorem cyclicEta_prev {q : ℕ} (hq : 1 ≤ q) (s v : Fin (q + 1)) :
    cyclicEta q s (cyclicPrev q v) =
      if s = v then q else cyclicEta q s v - 1 := by
  have h1 : cyclicEta q (cyclicPrev q v) v = 1 := (cyclicEta_eq_one_iff_left hq _ _).2 rfl
  have hmod := cyclicEta_add_mod q s (cyclicPrev q v) v
  rw [h1] at hmod
  have hlt := cyclicEta_lt q s (cyclicPrev q v)
  by_cases hsv : s = v
  · subst hsv
    simp only [↓reduceIte]
    rw [cyclicEta_self] at hmod
    by_cases hq' : cyclicEta q s (cyclicPrev q s) = q
    · exact hq'
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · simp only [hsv, ↓reduceIte]
    have hpos := cyclicEta_pos hsv
    by_cases hq' : cyclicEta q s (cyclicPrev q v) = q
    · rw [hq', Nat.mod_self] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Complete simple bidirected graph on `Fin (q + 1)` with capacities `ecap (u, v) = 1 / η(u, v)`
from Lemma 2 (`th:mcfs_approx_tightness_low`, `main.tex:1239-1245`). -/
private def cyclicGraph (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : ℕ) : CapacitatedDigraph.{_, 0, 0} K (Fin (q + 1)) where
  Hom u v := PLift (u ≠ v)
  loopless u := ⟨fun h ↦ h.down rfl⟩
  cap {u v} _ := ((cyclicEta q u v : K))⁻¹
  cap_pos {u v} h := inv_pos.2 (by exact_mod_cast cyclicEta_pos h.down)

private instance instFintypeCyclicHom (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : ℕ) (u v : Fin (q + 1)) : Fintype ((cyclicGraph K q).Hom u v) := by
  dsimp only [cyclicGraph]; infer_instance

/-- Feasibility of the Hamiltonian cycle `H = {e | η(e) = 1}` in `cyclicGraph K q` at
`α = 1 / q`. -/
private theorem cyclicGraph_H_feasible {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : ℕ} (hq : 1 < q) :
    let G := cyclicGraph K q
    let H : Finset G.Edge := Finset.univ.filter fun e : G.Edge ↦ cyclicEta q e.1 e.2.1 = 1
    G.IsMMCFSFeasible (div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < q) : (0 : K) < q)).le
      (H : Set G.Edge) := by
  classical
  let α : K := (1 : K) / (q : K)
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : K) < (q : K) := by exact_mod_cast (by omega : 0 < q)
  have hα0 : 0 < α := div_pos zero_lt_one hq_pos
  let G := cyclicGraph K q
  have hsimp : G.IsSimple := fun _ _ ↦ ⟨fun a b ↦ by cases a; cases b; rfl⟩
  have hcap_inv : ∀ e : G.Edge, (G.ecap e)⁻¹ = (cyclicEta q e.1 e.2.1 : K) := fun e ↦
    inv_inv (cyclicEta q e.1 e.2.1 : K)
  have hEdge_ext : ∀ {u v : Fin (q + 1)} (h₁ h₂ : G.Hom u v),
      (⟨u, v, h₁⟩ : G.Edge) = ⟨u, v, h₂⟩ :=
    fun h₁ h₂ ↦ congrArg (fun h ↦ (⟨_, _, h⟩ : G.Edge)) ((hsimp _ _).elim h₁ h₂)
  let H : Finset G.Edge := Finset.univ.filter fun e : G.Edge ↦ cyclicEta q e.1 e.2.1 = 1
  rw [G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le (H : Set G.Edge)]
  let fH : G.Edge → G.Edge → K := fun c a ↦
    if cyclicEta q a.1 a.2.1 = 1 ∧ cyclicEta q c.1 a.1 < cyclicEta q c.1 c.2.1 then
      α * G.ecap c
    else 0
  refine ⟨fH,
    fun c a ↦ by
      dsimp only [fH]; split_ifs
      · exact mul_nonneg hα0.le (G.ecap_pos c).le
      · exact le_rfl,
    fun c v ↦ ?_, fun a ↦ ?_, fun a ha c ↦ by
      dsimp only [fH]
      have hnot1 : cyclicEta q a.1 a.2.1 ≠ 1 := fun h1 ↦
        ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, h1⟩)
      simp [hnot1]⟩
  · -- Flow conservation of `fH c` at vertex `v`.
    rw [excessAt_def]
    have hne_prev : cyclicPrev q v ≠ v := fun h ↦ by
      have h1 : cyclicEta q (cyclicPrev q v) v = 1 := (cyclicEta_eq_one_iff_left hq1 _ _).2 rfl
      rw [h, cyclicEta_self] at h1; omega
    have hne_next : v ≠ cyclicNext q v := fun h ↦ by
      have h1 : cyclicEta q v (cyclicNext q v) = 1 := (cyclicEta_eq_one_iff_right hq1 _ _).2 rfl
      rw [← h, cyclicEta_self] at h1; omega
    have hin : ∑ w : Fin (q + 1), ∑ h : G.Hom w v, fH c ⟨w, v, h⟩ =
        if cyclicEta q c.1 (cyclicPrev q v) < cyclicEta q c.1 c.2.1 then α * G.ecap c else 0 := by
      rw [Finset.sum_eq_single (cyclicPrev q v)]
      · let h0 : G.Hom (cyclicPrev q v) v := ⟨hne_prev⟩
        have hun : (Finset.univ : Finset (G.Hom (cyclicPrev q v) v)) = {h0} := by
          ext h; simp [(hsimp _ _).elim h h0]
        rw [hun, Finset.sum_singleton]
        simp [fH, (cyclicEta_eq_one_iff_left hq1 _ _).2 rfl]
      · intro w _ hne
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        have hnot1 : cyclicEta q w v ≠ 1 := fun h1 ↦ hne ((cyclicEta_eq_one_iff_left hq1 w v).1 h1)
        simp [fH, hnot1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hout : ∑ w : Fin (q + 1), ∑ h : G.Hom v w, fH c ⟨v, w, h⟩ =
        if cyclicEta q c.1 v < cyclicEta q c.1 c.2.1 then α * G.ecap c else 0 := by
      rw [Finset.sum_eq_single (cyclicNext q v)]
      · let h0 : G.Hom v (cyclicNext q v) := ⟨hne_next⟩
        have hun : (Finset.univ : Finset (G.Hom v (cyclicNext q v))) = {h0} := by
          ext h; simp [(hsimp _ _).elim h h0]
        rw [hun, Finset.sum_singleton]
        simp [fH, (cyclicEta_eq_one_iff_right hq1 _ _).2 rfl]
      · intro w _ hne
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        have hnot1 : cyclicEta q v w ≠ 1 := fun h1 ↦ hne ((cyclicEta_eq_one_iff_right hq1 v w).1 h1)
        simp [fH, hnot1]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ w : Fin (q + 1), ∑ h : G.Hom w v, fH c ⟨w, v, h⟩) -
        (∑ w : Fin (q + 1), ∑ h : G.Hom v w, fH c ⟨v, w, h⟩) =
        (if v = c.2.1 then α * G.ecap c else 0) - (if v = c.1 then α * G.ecap c else 0)
    rw [hin, hout, cyclicEta_prev hq1 c.1 v]
    have hc_pos : 0 < cyclicEta q c.1 c.2.1 := cyclicEta_pos c.2.2.down
    have hc_le : cyclicEta q c.1 c.2.1 ≤ q := cyclicEta_le q c.1 c.2.1
    by_cases hvs : v = c.1
    · subst hvs
      simp only [cyclicEta_self, hc_pos, ↓reduceIte, not_lt.2 hc_le, c.2.2.down]
    · have hsv : c.1 ≠ v := Ne.symm hvs
      simp only [hvs, hsv, ↓reduceIte]
      by_cases hvt : v = c.2.1
      · subst hvt
        have hlt1 : cyclicEta q c.1 c.2.1 - 1 < cyclicEta q c.1 c.2.1 := by omega
        simp [hlt1]
      · simp only [hvt, ↓reduceIte]
        have hpos_v : 0 < cyclicEta q c.1 v := cyclicEta_pos hsv
        have hne_eta : cyclicEta q c.1 v ≠ cyclicEta q c.1 c.2.1 := fun heq ↦
          hvt (cyclicEta_eq_left_of_eq heq)
        have hiff : cyclicEta q c.1 v - 1 < cyclicEta q c.1 c.2.1 ↔
            cyclicEta q c.1 v < cyclicEta q c.1 c.2.1 := by omega
        by_cases h2 : cyclicEta q c.1 v < cyclicEta q c.1 c.2.1
        · simp only [h2, hiff.2 h2, ↓reduceIte, sub_self]
        · simp only [h2, mt hiff.1 h2, ↓reduceIte, sub_self]
  · -- Capacity check on edge `a`: `∑ c, fH c a ≤ G.ecap a`.
    by_cases ha1 : cyclicEta q a.1 a.2.1 = 1
    · have hcap_a : G.ecap a = 1 := by
        have := hcap_inv a; rw [ha1] at this; exact inv_eq_one.1 (by simpa using this)
      rw [hcap_a]
      let S : Finset G.Edge := Finset.univ.filter fun c : G.Edge ↦
        cyclicEta q c.1 a.1 < cyclicEta q c.1 c.2.1
      have hsum_eq : ∑ c : G.Edge, fH c a = ∑ c ∈ S, α * G.ecap c := by
        simp only [fH, ha1, true_and, ← Finset.sum_filter, S]
      rw [hsum_eq]
      have hmaps : ∀ c ∈ S, cyclicEta q c.1 c.2.1 ∈ Finset.Icc 1 q := fun c _ ↦
        Finset.mem_Icc.2 ⟨cyclicEta_pos c.2.2.down, cyclicEta_le q c.1 c.2.1⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfiber : ∀ d ∈ Finset.Icc 1 q,
          ∑ c ∈ S.filter (fun c ↦ cyclicEta q c.1 c.2.1 = d), α * G.ecap c = α := by
        intro d hd
        rcases Finset.mem_Icc.1 hd with ⟨hd1, hdq⟩
        have hval : ∀ c ∈ S.filter (fun c ↦ cyclicEta q c.1 c.2.1 = d),
            α * G.ecap c = α * (d : K)⁻¹ := fun c hc ↦ by
          have hcd := (Finset.mem_filter.1 hc).2
          congr 1
          have := hcap_inv c; rw [hcd] at this; exact (inv_eq_iff_eq_inv.2 this.symm).symm
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        have hcard_fiber : (S.filter (fun c ↦ cyclicEta q c.1 c.2.1 = d)).card = d := by
          let mkEdge : ℕ → G.Edge := fun r ↦
            let s : Fin (q + 1) := ⟨(a.1.1 + (q + 1) - r % (q + 1)) % (q + 1),
              Nat.mod_lt _ (Nat.succ_pos q)⟩
            let t : Fin (q + 1) := ⟨(s.1 + d) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
            have hst : s ≠ t := fun h ↦ by
              have hval := congrArg Fin.val h
              dsimp only [t] at hval; have hs := s.isLt
              by_cases hlt : s.1 + d < q + 1
              · rw [Nat.mod_eq_of_lt hlt] at hval; omega
              · have h1 : s.1 + d = (s.1 + d - (q + 1)) + (q + 1) := by omega
                have hmod : (s.1 + d - (q + 1)) % (q + 1) = s.1 + d - (q + 1) :=
                  Nat.mod_eq_of_lt (by omega)
                rw [h1, Nat.add_mod_right, hmod] at hval; omega
            ⟨s, t, ⟨hst⟩⟩
          have hmk_eta_st : ∀ r < d, cyclicEta q (mkEdge r).1 (mkEdge r).2.1 = d := by
            intro r _
            dsimp only [mkEdge, cyclicEta]
            set sv := (a.1.1 + (q + 1) - r % (q + 1)) % (q + 1)
            have hs : sv < q + 1 := Nat.mod_lt _ (Nat.succ_pos q)
            by_cases hlt : sv + d < q + 1
            · rw [Nat.mod_eq_of_lt hlt]
              have h1 : sv + d + (q + 1) - sv = d + (q + 1) := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have h1 : sv + d = (sv + d - (q + 1)) + (q + 1) := by omega
              have hmod1 : (sv + d - (q + 1)) % (q + 1) = sv + d - (q + 1) :=
                Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.add_mod_right, hmod1]
              have h2 : sv + d - (q + 1) + (q + 1) - sv = d := by omega
              rw [h2, Nat.mod_eq_of_lt (by omega)]
          have hmk_eta_sa : ∀ r < d, cyclicEta q (mkEdge r).1 a.1 = r := by
            intro r hr
            dsimp only [mkEdge, cyclicEta]
            rw [Nat.mod_eq_of_lt (by omega : r < q + 1)]
            have ha' := a.1.isLt
            by_cases hle : r ≤ a.1.1
            · have h1 : a.1.1 + (q + 1) - r = (a.1.1 - r) + (q + 1) := by omega
              have hmod1 : (a.1.1 - r) % (q + 1) = a.1.1 - r := Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.add_mod_right, hmod1]
              have h2 : a.1.1 + (q + 1) - (a.1.1 - r) = r + (q + 1) := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hmod1 : (a.1.1 + (q + 1) - r) % (q + 1) = a.1.1 + (q + 1) - r :=
                Nat.mod_eq_of_lt (by omega)
              rw [hmod1]
              have h2 : a.1.1 + (q + 1) - (a.1.1 + (q + 1) - r) = r := by omega
              rw [h2, Nat.mod_eq_of_lt (by omega)]
          have hbi : S.filter (fun c ↦ cyclicEta q c.1 c.2.1 = d) =
              (Finset.range d).image mkEdge := by
            ext c
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_range]
            constructor
            · rintro ⟨hlt, hcd⟩
              refine ⟨cyclicEta q c.1 a.1, hcd ▸ hlt, ?_⟩
              have hr := hmk_eta_sa (cyclicEta q c.1 a.1) (hcd ▸ hlt)
              have hst1 := hmk_eta_st (cyclicEta q c.1 a.1) (hcd ▸ hlt)
              rcases c with ⟨cs, ct, ch⟩
              cases heq_mk : mkEdge (cyclicEta q cs a.1) with
              | mk ms mrest =>
                rcases mrest with ⟨mt, mh⟩
                rw [heq_mk] at hr hst1
                dsimp only at hr hst1
                have hs_eq : ms = cs := cyclicEta_eq_right_of_eq hr
                subst hs_eq
                have ht_eq : mt = ct := cyclicEta_eq_left_of_eq (hst1.trans hcd.symm)
                subst ht_eq
                exact hEdge_ext mh ch
            · rintro ⟨r, hr, rfl⟩
              rw [hmk_eta_st r hr, hmk_eta_sa r hr]; exact ⟨hr, rfl⟩
          rw [hbi, Finset.card_image_of_injOn, Finset.card_range]
          intro r₁ hr₁ r₂ hr₂ heq
          have h1 := hmk_eta_sa r₁ (Finset.mem_range.1 hr₁)
          have h2 := hmk_eta_sa r₂ (Finset.mem_range.1 hr₂)
          rw [heq] at h1; exact h1.symm.trans h2
        rw [hcard_fiber]
        have hd_ne : (d : K) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        field_simp [hd_ne]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
      dsimp only [α]
      field_simp [hq_pos.ne']
      exact le_rfl
    · have h0 : ∑ c : G.Edge, fH c a = 0 := Finset.sum_eq_zero fun c _ ↦ by simp [fH, ha1]
      rw [h0]; exact (G.ecap_pos a).le

/-- **Lemma 2 (`th:mcfs_approx_tightness_low`, `main.tex:1233-1282`)**: For every integer `q > 1`
and `α = 1 / q`, there exists a simple graph `G` (complete bidirected on `q + 1` vertices) with an
optimal integral MMCFS solution `H` (a Hamiltonian cycle of size `q + 1`) and an LP solution
`(x, f)` that is both an optimal extreme point of the projected polytope $P_x$ and an `(x, f)`-space
basic optimal solution with direct flow on every edge, such that `|roundedEdges x| = (1 / α) * |H|`.
-/
theorem approx_ratio_tight_inv_alpha {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : ℕ} (hq : 1 < q) :
    let α : K := (1 : K) / (q : K)
    ∃ (hα0 : 0 < α) (_ : α < 1)
      (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : CapacitatedDigraph.{_, 0, 0} K V) (_ : ∀ u v, Fintype (G.Hom u v))
      (x : G.Edge → K) (f : G.Edge → G.Edge → K) (H : Finset G.Edge),
      G.IsSimple ∧
      G.IsProjectedBasicLPOptimal α x ∧
      G.IsBasicLPOptimal α (x, f) ∧
      (∀ e ∈ G.lowEdges α x, 0 < f e e) ∧
      G.IsMMCFSOptimal hα0.le H ∧
      0 < H.card ∧
      ((G.roundedEdges x).card : K) = (1 / α) * (H.card : K) := by
  classical
  let α : K := (1 : K) / (q : K)
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : K) < (q : K) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : K) < (q : K) := by exact_mod_cast hq
  have hα0 : 0 < α := div_pos zero_lt_one hq_pos
  have hα1 : α < 1 := (div_lt_one hq_pos).2 hq_gt1
  let G : CapacitatedDigraph.{_, 0, 0} K (Fin (q + 1)) := cyclicGraph K q
  have hsimp : G.IsSimple := fun _ _ ↦ ⟨fun a b ↦ by cases a; cases b; rfl⟩
  have hcap_inv : ∀ e : G.Edge, (G.ecap e)⁻¹ = (cyclicEta q e.1 e.2.1 : K) := fun e ↦
    inv_inv (cyclicEta q e.1 e.2.1 : K)
  have hEdge_ext : ∀ {u v : Fin (q + 1)} (h₁ h₂ : G.Hom u v),
      (⟨u, v, h₁⟩ : G.Edge) = ⟨u, v, h₂⟩ :=
    fun h₁ h₂ ↦ congrArg (fun h ↦ (⟨_, _, h⟩ : G.Edge)) ((hsimp _ _).elim h₁ h₂)
  let H : Finset G.Edge := Finset.univ.filter fun e : G.Edge ↦ cyclicEta q e.1 e.2.1 = 1
  have hH_card : H.card = q + 1 := by
    let g : Fin (q + 1) → G.Edge := fun u ↦
      ⟨u, cyclicNext q u, ⟨fun heq ↦ by
        have h1 : cyclicEta q u (cyclicNext q u) = 1 := (cyclicEta_eq_one_iff_right hq1 _ _).2 rfl
        rw [← heq, cyclicEta_self] at h1; omega⟩⟩
    have hg_inj : Function.Injective g := fun _ _ h ↦ congrArg Sigma.fst h
    have hH_eq : H = Finset.univ.image g := by
      ext ⟨u, v, huv⟩
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1
        have hv : v = cyclicNext q u := (cyclicEta_eq_one_iff_right hq1 u v).1 h1
        refine ⟨u, ?_⟩; subst hv; exact hEdge_ext _ _
      · rintro ⟨w, hw⟩
        have huw : w = u := congrArg Sigma.fst hw; subst huw
        have hvw : cyclicNext q w = v := congrArg (fun e : G.Edge ↦ e.2.1) hw; subst hvw
        exact (cyclicEta_eq_one_iff_right hq1 _ _).2 rfl
    rw [hH_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hE_card : Fintype.card G.Edge = q * (q + 1) := by
    have hbij : G.Edge ≃ { p : Fin (q + 1) × Fin (q + 1) // p.1 ≠ p.2 } :=
      { toFun := fun e ↦ ⟨(e.1, e.2.1), e.2.2.down⟩
        invFun := fun p ↦ ⟨p.1.1, p.1.2, ⟨p.2⟩⟩
        left_inv := fun ⟨_, _, ⟨_⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr hbij, Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
    have hdiag : Fintype.card { p : Fin (q + 1) × Fin (q + 1) // p.1 = p.2 } = q + 1 := by
      have heq : { p : Fin (q + 1) × Fin (q + 1) // p.1 = p.2 } ≃ Fin (q + 1) :=
        { toFun := fun p ↦ p.1.1
          invFun := fun u ↦ ⟨(u, u), rfl⟩
          left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h)
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr heq, Fintype.card_fin]
    rw [hdiag]
    have : (q + 1) * (q + 1) = q * (q + 1) + (q + 1) := by ring
    omega
  have hH_feas : G.IsMMCFSFeasible hα0.le (H : Set G.Edge) := cyclicGraph_H_feasible hq
  have hH_opt : G.IsMMCFSOptimal hα0.le H := by
    refine ⟨hH_feas, fun A hA ↦ ?_⟩
    rw [hH_card]
    obtain ⟨fA, hfA_nn, hfA_cons, _, hfA_supp⟩ :=
      (G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le (A : Set G.Edge)).1 hA
    have hsurj : (Finset.univ : Finset (Fin (q + 1))) ⊆ A.image Sigma.fst := by
      intro u _
      let v := cyclicNext q u
      have huv : u ≠ v := fun h ↦ by
        have h1 : cyclicEta q u v = 1 := (cyclicEta_eq_one_iff_right hq1 _ _).2 rfl
        rw [← h, cyclicEta_self] at h1; omega
      let c : G.Edge := ⟨u, v, ⟨huv⟩⟩
      have hreach := G.reachableIn_of_flowConserves_pos (mul_pos hα0 (G.ecap_pos c))
        (hfA_nn c) (hfA_cons c) (fun a ha ↦ hfA_supp a ha c)
      rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨w, ⟨h, hmem⟩, _⟩
      · exact absurd heq huv
      · exact Finset.mem_image.2 ⟨⟨u, w, h⟩, hmem, rfl⟩
    calc q + 1 = Fintype.card (Fin (q + 1)) := (Fintype.card_fin (q + 1)).symm
      _ ≤ (A.image Sigma.fst).card := Finset.card_le_card hsurj
      _ ≤ A.card := Finset.card_image_le
  -- LP solution `x ≡ α`, `f c = singleEdgeFlow c (α * ecap c)` and capped potentials `φ`.
  let x : G.Edge → K := fun _ ↦ α
  let f : G.Edge → G.Edge → K := fun c ↦ CapacitatedDigraph.singleEdgeFlow c (α * G.ecap c)
  have hxf_feas : G.LPFeasible α (x, f) :=
    ⟨fun _ ↦ hα0.le, fun _ ↦ hα1.le,
     fun c a ↦ CapacitatedDigraph.singleEdgeFlow_nonneg (mul_nonneg hα0.le (G.ecap_pos c).le) a,
     fun c ↦ G.flowConserves_singleEdgeFlow c (α * G.ecap c),
     fun a ↦ by dsimp only [x, f]; rw [CapacitatedDigraph.sum_singleEdgeFlow]⟩
  have hobj_x : G.lpObj x = α * (Fintype.card G.Edge : K) := by
    dsimp only [x]; rw [G.lpObj_const, mul_comm]
  let φ : G.Edge → Fin (q + 1) → K := fun c v ↦
    ((min (cyclicEta q c.1 v) (cyclicEta q c.1 c.2.1) : ℕ) : K)
  have hφ_diff : ∀ c : G.Edge, φ c c.2.1 - φ c c.1 = (cyclicEta q c.1 c.2.1 : K) := fun c ↦ by
    simp [φ, cyclicEta_self]
  have hφ_dual_val :
      ∑ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) - ∑ _e : G.Edge, (0 : K) * G.ecap _e =
        α * (Fintype.card G.Edge : K) := by
    simp only [zero_mul, Finset.sum_const_zero, sub_zero]
    have hterm : ∀ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) = α := fun c ↦ by
      rw [hφ_diff c, ← hcap_inv c]
      have hne : G.ecap c ≠ 0 := (G.ecap_pos c).ne'
      field_simp [hne]
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm]
  have hφ_pot : ∀ c a : G.Edge, φ c a.2.1 - φ c a.1 ≤ (G.ecap a)⁻¹ + 0 := by
    intro c a
    rw [add_zero, hcap_inv a]
    dsimp only [φ]
    have hle : ((min (cyclicEta q c.1 a.2.1) (cyclicEta q c.1 c.2.1) : ℕ) : K) ≤
        (cyclicEta q c.1 c.2.1 : K) := Nat.cast_le.2 (min_le_right _ _)
    by_cases hlt : cyclicEta q c.1 a.1 < cyclicEta q c.1 c.2.1
    · rw [min_eq_left hlt.le]
      by_cases hsum : cyclicEta q c.1 a.1 + cyclicEta q a.1 a.2.1 ≤ cyclicEta q c.1 c.2.1
      · rw [cyclicEta_add_eq_of_le (hsum.trans (cyclicEta_le q c.1 c.2.1)), min_eq_left hsum]
        push_cast; linarith
      · have hgt : (cyclicEta q c.1 c.2.1 : K) <
            (cyclicEta q c.1 a.1 : K) + (cyclicEta q a.1 a.2.1 : K) := by
          exact_mod_cast (not_le.1 hsum)
        linarith
    · rw [min_eq_right (not_lt.1 hlt)]
      have hpos : (0 : K) < (cyclicEta q a.1 a.2.1 : K) := by
        exact_mod_cast cyclicEta_pos a.2.2.down
      linarith
  have hφ_strict : ∀ c a : G.Edge, a ≠ c → cyclicEta q c.1 c.2.1 ≤ cyclicEta q a.1 a.2.1 →
      φ c a.2.1 - φ c a.1 < (G.ecap a)⁻¹ := by
    intro c a hne hge
    rw [hcap_inv a]
    dsimp only [φ]
    have hle : ((min (cyclicEta q c.1 a.2.1) (cyclicEta q c.1 c.2.1) : ℕ) : K) ≤
        (cyclicEta q c.1 c.2.1 : K) := Nat.cast_le.2 (min_le_right _ _)
    by_cases hlt : cyclicEta q c.1 a.1 < cyclicEta q c.1 c.2.1
    · rw [min_eq_left hlt.le]
      have hgt : cyclicEta q c.1 c.2.1 < cyclicEta q c.1 a.1 + cyclicEta q a.1 a.2.1 := by
        by_contra hle'
        push Not at hle'
        have h0 : cyclicEta q c.1 a.1 = 0 := by omega
        have ha1 : c.1 = a.1 := (cyclicEta_eq_zero_iff q c.1 a.1).1 h0
        have heq_eta : cyclicEta q c.1 a.2.1 = cyclicEta q c.1 c.2.1 := by
          rw [cyclicEta_add_eq_of_le (hle'.trans (cyclicEta_le q c.1 c.2.1))]; omega
        have ha2 : a.2.1 = c.2.1 := cyclicEta_eq_left_of_eq heq_eta
        apply hne
        rcases a with ⟨a1, a2, ah⟩; rcases c with ⟨c1, c2, ch⟩
        dsimp only at ha1 ha2; subst ha1; subst ha2; exact hEdge_ext ah ch
      have hgtK : (cyclicEta q c.1 c.2.1 : K) <
          (cyclicEta q c.1 a.1 : K) + (cyclicEta q a.1 a.2.1 : K) := by exact_mod_cast hgt
      linarith
    · rw [min_eq_right (not_lt.1 hlt)]
      have hpos : (0 : K) < (cyclicEta q a.1 a.2.1 : K) := by
        exact_mod_cast cyclicEta_pos a.2.2.down
      linarith
  have hopt_val : ∀ s : G.LPState, G.LPFeasible α s → G.lpObj x ≤ G.lpObj s.1 := fun s hs ↦ by
    rw [hobj_x, ← hφ_dual_val]
    exact (G.lp_potential_duality (fun _ ↦ 0) (fun _ ↦ le_rfl) φ hφ_pot hs).1
  -- Key extremality engine using strong descending induction on `q - η(c)`.
  have hext_core : ∀ (x₁ x₂ : G.Edge → K) (f₁ f₂ : G.Edge → G.Edge → K) {a b : K},
      0 < a → 0 < b → a + b = 1 →
      G.LPFeasible α (x₁, f₁) → G.LPFeasible α (x₂, f₂) →
      (∀ e, a * x₁ e + b * x₂ e = α) →
      x₁ = x ∧ x₂ = x ∧ f₁ = f ∧ f₂ = f := by
    intro x₁ x₂ f₁ f₂ a b ha hb hab h1 h2 hcomb
    have hlin : a * G.lpObj x₁ + b * G.lpObj x₂ = α * (Fintype.card G.Edge : K) := by
      rw [← hobj_x, G.lpObj_eq_sum, G.lpObj_eq_sum, G.lpObj_eq_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ hcomb e
    have hge1 : α * (Fintype.card G.Edge : K) ≤ G.lpObj x₁ := hobj_x ▸ hopt_val (x₁, f₁) h1
    have hge2 : α * (Fintype.card G.Edge : K) ≤ G.lpObj x₂ := hobj_x ▸ hopt_val (x₂, f₂) h2
    have hopt1 : G.lpObj x₁ = α * (Fintype.card G.Edge : K) := by
      have hm2 := mul_le_mul_of_nonneg_left hge2 hb.le
      have habv : a * (α * (Fintype.card G.Edge : K)) + b * (α * (Fintype.card G.Edge : K)) =
          α * (Fintype.card G.Edge : K) := by rw [← add_mul, hab, one_mul]
      exact le_antisymm (le_of_mul_le_mul_left (by linarith) ha) hge1
    have hopt2 : G.lpObj x₂ = α * (Fintype.card G.Edge : K) := by
      have habv : a * (α * (Fintype.card G.Edge : K)) + b * (α * (Fintype.card G.Edge : K)) =
          α * (Fintype.card G.Edge : K) := by rw [← add_mul, hab, one_mul]
      rw [hopt1] at hlin
      exact mul_left_cancel₀ hb.ne' (by linarith)
    have hcs1 := (G.lp_potential_duality (fun _ ↦ 0) (fun _ ↦ le_rfl) φ hφ_pot h1).2
      (hopt1.trans hφ_dual_val.symm)
    have hcs2 := (G.lp_potential_duality (fun _ ↦ 0) (fun _ ↦ le_rfl) φ hφ_pot h2).2
      (hopt2.trans hφ_dual_val.symm)
    have hcomm_cost : ∀ (f' : G.Edge → G.Edge → K),
        (∀ c, G.FlowConserves c.1 c.2.1 (α * G.ecap c) (f' c)) →
        (∀ c e, ((G.ecap e)⁻¹ + 0 - (φ c e.2.1 - φ c e.1)) * f' c e = 0) →
        ∀ c : G.Edge, ∑ e : G.Edge, (G.ecap e)⁻¹ * f' c e = α := fun f' hf'c hcs c ↦ by
      have hterm : ∀ e : G.Edge, (G.ecap e)⁻¹ * f' c e = (φ c e.2.1 - φ c e.1) * f' c e :=
        fun e ↦ by have := hcs c e; linarith
      rw [Finset.sum_congr rfl fun e _ ↦ hterm e, G.sum_potential_diff_mul_flow (hf'c c) (φ c),
        hφ_diff c, ← hcap_inv c]
      have hne : G.ecap c ≠ 0 := (G.ecap_pos c).ne'
      field_simp [hne]
    have hc1 := hcomm_cost f₁ h1.2.2.2.1 hcs1.2.2
    have hc2 := hcomm_cost f₂ h2.2.2.2.1 hcs2.2.2
    have hstep_single : ∀ (x' : G.Edge → K) (f' : G.Edge → G.Edge → K),
        G.LPFeasible α (x', f') →
        (∀ c, ∑ e : G.Edge, (G.ecap e)⁻¹ * f' c e = α) →
        (∀ c, ∑ c' : G.Edge, f' c' c = x' c * G.ecap c) →
        ∀ c : G.Edge, (∀ c' : G.Edge, c' ≠ c → f' c' c = 0) →
        x' c ≤ α ∧ (x' c = α → f' c = f c) := by
      intro x' f' hf' hcost htight c hzero
      have hx_eq : x' c = (G.ecap c)⁻¹ * f' c c := by
        have ht := htight c
        rw [Finset.sum_eq_single c (fun c' _ hne ↦ hzero c' hne)
          (fun h ↦ absurd (Finset.mem_univ c) h)] at ht
        have hne : G.ecap c ≠ 0 := (G.ecap_pos c).ne'
        field_simp [hne]; linarith
      have hx_le : x' c ≤ α := by
        rw [hx_eq, ← hcost c]
        exact Finset.single_le_sum (fun e _ ↦
          mul_nonneg (inv_nonneg.2 (G.ecap_pos e).le) (hf'.2.2.1 c e)) (Finset.mem_univ c)
      refine ⟨hx_le, fun hx_α ↦ ?_⟩
      ext e
      dsimp only [f]
      by_cases hec : e = c
      · subst hec; simp only [CapacitatedDigraph.singleEdgeFlow_self]
        have hne : G.ecap e ≠ 0 := (G.ecap_pos e).ne'
        rw [hx_α] at hx_eq; field_simp [hne] at hx_eq; linarith
      · simp only [CapacitatedDigraph.singleEdgeFlow_of_ne _ hec]
        have hsum0 : ∑ e' ∈ Finset.univ.erase c, (G.ecap e')⁻¹ * f' c e' = 0 := by
          have hsp := Finset.add_sum_erase Finset.univ
            (fun e' ↦ (G.ecap e')⁻¹ * f' c e') (Finset.mem_univ c)
          rw [hcost c, ← hx_eq, hx_α] at hsp; linarith
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
          mul_nonneg (inv_nonneg.2 (G.ecap_pos e').le) (hf'.2.2.1 c e')).1
          hsum0 e (Finset.mem_erase.2 ⟨hec, Finset.mem_univ e⟩)
        exact (mul_eq_zero.1 h0).resolve_left (inv_pos.2 (G.ecap_pos e)).ne'
    have hind : ∀ k : ℕ, ∀ c : G.Edge, q - cyclicEta q c.1 c.2.1 = k →
        x₁ c = α ∧ x₂ c = α ∧ f₁ c = f c ∧ f₂ c = f c := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro c hk
        have hzero1 : ∀ c' : G.Edge, c' ≠ c → f₁ c' c = 0 := fun c' hne ↦ by
          by_cases hgt : cyclicEta q c.1 c.2.1 < cyclicEta q c'.1 c'.2.1
          · have hlt_c := cyclicEta_lt q c.1 c.2.1
            have hlt_c' := cyclicEta_lt q c'.1 c'.2.1
            have hih := (ih (q - cyclicEta q c'.1 c'.2.1) (by omega) c' rfl).2.2.1
            rw [hih]; simp [f, hne.symm]
          · have hst := hφ_strict c' c hne.symm (not_lt.1 hgt)
            rcases mul_eq_zero.1 (hcs1.2.2 c' c) with hdif | hf0
            · linarith
            · exact hf0
        have hzero2 : ∀ c' : G.Edge, c' ≠ c → f₂ c' c = 0 := fun c' hne ↦ by
          by_cases hgt : cyclicEta q c.1 c.2.1 < cyclicEta q c'.1 c'.2.1
          · have hlt_c := cyclicEta_lt q c.1 c.2.1
            have hlt_c' := cyclicEta_lt q c'.1 c'.2.1
            have hih := (ih (q - cyclicEta q c'.1 c'.2.1) (by omega) c' rfl).2.2.2
            rw [hih]; simp [f, hne.symm]
          · have hst := hφ_strict c' c hne.symm (not_lt.1 hgt)
            rcases mul_eq_zero.1 (hcs2.2.2 c' c) with hdif | hf0
            · linarith
            · exact hf0
        have hs1 := hstep_single x₁ f₁ h1 hc1 hcs1.1 c hzero1
        have hs2 := hstep_single x₂ f₂ h2 hc2 hcs2.1 c hzero2
        have hx1_α : x₁ c = α := by nlinarith [hcomb c, hs1.1, hs2.1]
        have hx2_α : x₂ c = α := by nlinarith [hcomb c, hs1.1, hs2.1]
        exact ⟨hx1_α, hx2_α, hs1.2 hx1_α, hs2.2 hx2_α⟩
    refine ⟨funext fun c ↦ (hind _ c rfl).1, funext fun c ↦ (hind _ c rfl).2.1,
      funext fun c ↦ (hind _ c rfl).2.2.1, funext fun c ↦ (hind _ c rfl).2.2.2⟩
  have hproj_basic : G.IsProjectedBasicLPOptimal α x := by
    refine ⟨⟨⟨f, hxf_feas⟩, ?_⟩, fun x' ⟨f', hf'⟩ ↦ hopt_val (x', f') hf'⟩
    rintro x₁ ⟨f₁, hf₁⟩ x₂ ⟨f₂, hf₂⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have hc := hext_core x₁ x₂ f₁ f₂ ha hb hab hf₁ hf₂ fun e ↦ by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x] using congrFun hcomb e
    exact hc.1
  have hfull_basic : G.IsBasicLPOptimal α (x, f) := by
    refine ⟨⟨hxf_feas, fun s' hs' ↦ hopt_val s' hs'⟩, ⟨hxf_feas, ?_⟩⟩
    rintro ⟨x₁, f₁⟩ h1 ⟨x₂, f₂⟩ h2 ⟨a, b, ha, hb, hab, hcomb⟩
    have hc := hext_core x₁ x₂ f₁ f₂ ha hb hab h1 h2 fun e ↦ by
      have hfst := congrFun (congrArg Prod.fst hcomb) e
      simpa [Prod.fst_add, Prod.fst_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x] using hfst
    exact Prod.ext hc.1 hc.2.2.1
  have hdir_low : ∀ e ∈ G.lowEdges α x, 0 < f e e := fun e he ↦
    absurd (CapacitatedDigraph.mem_lowEdges.1 he).2 (lt_irrefl α)
  have hround_card : (G.roundedEdges x).card = q * (q + 1) := by
    have huniv : G.roundedEdges x = Finset.univ := by
      ext e; simp [CapacitatedDigraph.mem_roundedEdges, x, hα0]
    rw [huniv, Finset.card_univ, hE_card]
  have hratio : ((G.roundedEdges x).card : K) = (1 / α) * (H.card : K) := by
    rw [hround_card, hH_card]; dsimp only [α]; push_cast; field_simp [hq_pos.ne']
  exact ⟨hα0, hα1, Fin (q + 1), inferInstance, inferInstance, G, inferInstance, x, f, H,
    hsimp, hproj_basic, hfull_basic, hdir_low, hH_opt, by omega, hratio⟩

/-! ### Remark 2 (`main.tex:1500-1510`): Integrality Gap `1 / α` on Trees / Full-MED DAGs -/

/-- **Remark 2 (general full-MED DAG theorem, `main.tex:1500-1510`)**: On any finite simple DAG `G`
whose MED is the entire edge set (in particular, every directed tree/forest), for any `α ∈ (0, 1)`:
1. `Finset.univ` is the unique feasible (hence unique optimal) integral MMCFS solution;
2. `(fun _ ↦ α, fun c ↦ singleEdgeFlow c (α * G.ecap c))` is the unique LP-optimal solution;
3. `G.roundedEdges (fun _ ↦ α) = Finset.univ` (the LP-rounding algorithm finds the exact optimum);
4. if `Nonempty G.Edge`, the integrality gap `|E| / lpObj (fun _ ↦ α)` equals `1 / α`. -/
theorem integrality_gap_med_eq_univ {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype V] [DecidableEq V]
    (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    (hsimp : G.IsSimple) (hdag : G.IsDAG)
    (hmed : G.medFinset = Finset.univ)
    {α : K} (hα0 : 0 < α) (hα1 : α < 1) :
    let _ : DecidableEq G.Edge := Classical.decEq G.Edge
    let x : G.Edge → K := fun _ ↦ α
    let f : G.Edge → G.Edge → K := fun c ↦ CapacitatedDigraph.singleEdgeFlow c (α * G.ecap c)
    (G.IsMMCFSOptimal hα0.le Finset.univ ∧
      ∀ A : Finset G.Edge, G.IsMMCFSFeasible hα0.le (A : Set G.Edge) → A = Finset.univ) ∧
    (G.IsProjectedBasicLPOptimal α x ∧ G.IsBasicLPOptimal α (x, f) ∧
      ∀ s : G.LPState, G.IsLPOptimal α s → s = (x, f)) ∧
    G.roundedEdges x = Finset.univ ∧
    (Nonempty G.Edge →
      ((Finset.univ : Finset G.Edge).card : K) / G.lpObj x = 1 / α) := by
  classical
  let _ : DecidableEq G.Edge := Classical.decEq G.Edge
  let x : G.Edge → K := fun _ ↦ α
  let f : G.Edge → G.Edge → K := fun c ↦ CapacitatedDigraph.singleEdgeFlow c (α * G.ecap c)
  have hxf_feas : G.LPFeasible α (x, f) :=
    ⟨fun _ ↦ hα0.le, fun _ ↦ hα1.le,
     fun c a ↦ CapacitatedDigraph.singleEdgeFlow_nonneg (mul_nonneg hα0.le (G.ecap_pos c).le) a,
     fun c ↦ G.flowConserves_singleEdgeFlow c (α * G.ecap c),
     fun a ↦ by dsimp only [x, f]; rw [CapacitatedDigraph.sum_singleEdgeFlow]⟩
  have hflow_unique : ∀ (s : G.LPState), G.LPFeasible α s →
      (∀ c : G.Edge, s.2 c c = α * G.ecap c) ∧ (∀ c : G.Edge, α ≤ s.1 c) := by
    intro s hs
    have hdir : ∀ c : G.Edge, s.2 c c = α * G.ecap c := fun c ↦ by
      have hc_med : c ∈ G.medFinset := hmed.symm ▸ Finset.mem_univ c
      have hnot_alt : ¬ G.ReachableIn (Set.univ \ {c}) c.1 c.2.1 := by
        rw [G.mem_medFinset] at hc_med; exact hc_med
      have hge : α * G.ecap c ≤ s.2 c c := by
        by_contra hlt
        push Not at hlt
        obtain ⟨p, _, hp_not, _⟩ := G.exists_alt_path_of_direct_lt
          (hs.2.2.1 c) (hs.2.2.2.1 c) hlt
        have hwalk : ∀ {a b : V} (q : ArrowWalk G.Hom a b),
            c ∉ q.arrows → G.ReachableIn (Set.univ \ {c}) a b := by
          intro a b q hq
          induction q with
          | nil => exact Relation.ReflTransGen.refl
          | cons r e ih =>
            refine Relation.ReflTransGen.tail (ih fun hm ↦ hq ?_) ⟨e, Set.mem_univ _, fun heq ↦
              hq ?_⟩
            · rw [ArrowWalk.arrows_cons, List.mem_append]; exact Or.inl hm
            · rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
              exact Or.inr heq.symm
        exact hnot_alt (hwalk p hp_not)
      have hle : s.2 c c ≤ α * G.ecap c := by
        by_contra hgt
        push Not at hgt
        have hf'_cons : G.FlowConserves c.2.1 c.1 (s.2 c c - α * G.ecap c)
            (fun a ↦ if a = c then 0 else s.2 c a) := by
          intro v
          have hc_orig := hs.2.2.2.1 c v
          have hsc := G.flowConserves_singleEdgeFlow c (s.2 c c) v
          rw [excessAt_def] at hc_orig hsc ⊢
          simp only [CapacitatedDigraph.toAssignment_apply] at hc_orig hsc
          have hsub_in : (∑ w : V, ∑ h : G.Hom w v,
              if (⟨w, v, h⟩ : G.Edge) = c then (0 : K) else s.2 c ⟨w, v, h⟩) =
              (∑ w : V, ∑ h : G.Hom w v, s.2 c ⟨w, v, h⟩) -
              (∑ w : V, ∑ h : G.Hom w v,
                CapacitatedDigraph.singleEdgeFlow c (s.2 c c) ⟨w, v, h⟩) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            by_cases heq : (⟨w, v, h⟩ : G.Edge) = c
            · subst heq; simp
            · simp [heq]
          have hsub_out : (∑ w : V, ∑ h : G.Hom v w,
              if (⟨v, w, h⟩ : G.Edge) = c then (0 : K) else s.2 c ⟨v, w, h⟩) =
              (∑ w : V, ∑ h : G.Hom v w, s.2 c ⟨v, w, h⟩) -
              (∑ w : V, ∑ h : G.Hom v w,
                CapacitatedDigraph.singleEdgeFlow c (s.2 c c) ⟨v, w, h⟩) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            by_cases heq : (⟨v, w, h⟩ : G.Edge) = c
            · subst heq; simp
            · simp [heq]
          change (∑ w : V, ∑ h : G.Hom w v,
                if (⟨w, v, h⟩ : G.Edge) = c then (0 : K) else s.2 c ⟨w, v, h⟩) -
              (∑ w : V, ∑ h : G.Hom v w,
                if (⟨v, w, h⟩ : G.Edge) = c then (0 : K) else s.2 c ⟨v, w, h⟩) = _
          rw [hsub_in, hsub_out]
          have hne : c.1 ≠ c.2.1 := G.src_ne_tgt c
          by_cases hv1 : v = c.1
          · subst hv1; simp only [hne, ↓reduceIte] at hc_orig hsc ⊢; linarith
          · by_cases hv2 : v = c.2.1
            · subst hv2; simp only [hne.symm, ↓reduceIte] at hc_orig hsc ⊢; linarith
            · simp only [hv1, hv2, ↓reduceIte] at hc_orig hsc ⊢; linarith
        have hreach_back : G.ReachableIn Set.univ c.2.1 c.1 :=
          G.reachableIn_of_flowConserves_pos (sub_pos.2 hgt)
            (fun a ↦ by split_ifs; exacts [le_rfl, hs.2.2.1 c a])
            hf'_cons (fun _ h ↦ absurd (Set.mem_univ _) h)
        exact hdag c.1 (Relation.TransGen.head' ⟨c.2.2, Set.mem_univ _⟩ hreach_back)
      exact le_antisymm hle hge
    refine ⟨hdir, fun c ↦ ?_⟩
    have hcap := hs.2.2.2.2 c
    have hge : α * G.ecap c ≤ s.1 c * G.ecap c := by
      calc α * G.ecap c = s.2 c c := (hdir c).symm
        _ ≤ ∑ c' : G.Edge, s.2 c' c :=
            Finset.single_le_sum (fun c' _ ↦ hs.2.2.1 c' c) (Finset.mem_univ c)
        _ ≤ s.1 c * G.ecap c := hcap
    exact le_of_mul_le_mul_right hge (G.ecap_pos c)
  have hopt_unique : ∀ s : G.LPState, G.IsLPOptimal α s → s = (x, f) := by
    intro s hs
    obtain ⟨hdir, hx_ge⟩ := hflow_unique s hs.1
    have hle : G.lpObj s.1 ≤ G.lpObj x := hs.2 (x, f) hxf_feas
    have hx_eq : s.1 = x := by
      ext c
      have hsum0 : ∑ a : G.Edge, (s.1 a - α) = 0 := by
        have h1 : ∑ a : G.Edge, α ≤ ∑ a : G.Edge, s.1 a := Finset.sum_le_sum fun a _ ↦ hx_ge a
        rw [Finset.sum_sub_distrib]
        exact le_antisymm (sub_nonpos.2 hle) (sub_nonneg.2 h1)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sub_nonneg.2 (hx_ge a)).1
        hsum0 c (Finset.mem_univ c)
      linarith
    have hf_eq : s.2 = f := by
      ext c a
      dsimp only [f]
      by_cases hac : a = c
      · subst hac; simp [hdir a]
      · simp only [CapacitatedDigraph.singleEdgeFlow_of_ne _ hac]
        have hcap := hs.1.2.2.2.2 a
        rw [hx_eq] at hcap
        have hsum_le : ∑ c' ∈ Finset.univ.erase a, s.2 c' a ≤ 0 := by
          have hsplit := Finset.add_sum_erase Finset.univ (fun c' ↦ s.2 c' a) (Finset.mem_univ a)
          rw [hdir a] at hsplit; dsimp only [x] at hcap; linarith
        have hsum0 : ∑ c' ∈ Finset.univ.erase a, s.2 c' a = 0 :=
          le_antisymm hsum_le (Finset.sum_nonneg fun c' _ ↦ hs.1.2.2.1 c' a)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ hs.1.2.2.1 c' a).1
          hsum0 c (Finset.mem_erase.2 ⟨Ne.symm hac, Finset.mem_univ c⟩)
    exact Prod.ext hx_eq hf_eq
  have hxf_opt : G.IsLPOptimal α (x, f) :=
    ⟨hxf_feas, fun s hs ↦ Finset.sum_le_sum fun c _ ↦ (hflow_unique s hs).2 c⟩
  have hproj_basic : G.IsProjectedBasicLPOptimal α x := by
    refine ⟨⟨⟨f, hxf_feas⟩, ?_⟩, fun x' ⟨f', hf'⟩ ↦ hxf_opt.2 (x', f') hf'⟩
    rintro x₁ ⟨f₁, hf₁⟩ x₂ ⟨f₂, hf₂⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have hge1 := (hflow_unique (x₁, f₁) hf₁).2
    have hge2 := (hflow_unique (x₂, f₂) hf₂).2
    have h1 : x₁ = x := funext fun c ↦ by
      have hc := congrFun hcomb c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x] at hc
      nlinarith [hge1 c, hge2 c]
    exact h1
  have hfull_basic : G.IsBasicLPOptimal α (x, f) := by
    refine ⟨hxf_opt, ⟨hxf_feas, ?_⟩⟩
    rintro ⟨x₁, f₁⟩ h1 ⟨x₂, f₂⟩ h2 ⟨a, b, ha, hb, hab, hcomb⟩
    have hge1 := (hflow_unique (x₁, f₁) h1).2
    have hge2 := (hflow_unique (x₂, f₂) h2).2
    have h1x : x₁ = x := funext fun c ↦ by
      have hc : a * x₁ c + b * x₂ c = α := by
        simpa [Prod.fst_add, Pi.add_apply, smul_eq_mul] using
          congrFun (congrArg Prod.fst hcomb) c
      nlinarith [hge1 c, hge2 c]
    have hopt1 : G.IsLPOptimal α (x₁, f₁) := ⟨h1, fun s' hs' ↦ h1x ▸ hxf_opt.2 s' hs'⟩
    exact hopt_unique _ hopt1
  have huniv_feas : G.IsMMCFSFeasible hα0.le (Finset.univ : Finset G.Edge) := by
    rw [Finset.coe_univ, G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le Set.univ]
    exact ⟨f, hxf_feas.2.2.1, hxf_feas.2.2.2.1,
      fun e ↦ (hxf_feas.2.2.2.2 e).trans (mul_le_of_le_one_left (G.ecap_pos e).le hα1.le),
      fun _ h _ ↦ absurd (Set.mem_univ _) h⟩
  have hA_unique : ∀ A : Finset G.Edge, G.IsMMCFSFeasible hα0.le (A : Set G.Edge) →
      A = Finset.univ := fun A hA ↦ by
    have hsub : G.medFinset ⊆ A :=
      med_subset_of_isMMCFSFeasible G hsimp hdag hα0
        ((G.isMED_iff_eq_medFinset hsimp hdag G.medFinset).2 rfl) hA
    rw [hmed] at hsub
    exact Finset.eq_univ_iff_forall.2 fun e ↦ hsub (Finset.mem_univ e)
  have hround : G.roundedEdges x = Finset.univ := by
    ext e; simp [CapacitatedDigraph.mem_roundedEdges, x, hα0]
  refine ⟨⟨⟨huniv_feas, fun A hA ↦ by rw [hA_unique A hA]⟩, hA_unique⟩,
    ⟨hproj_basic, hfull_basic, hopt_unique⟩, hround, fun hne ↦ ?_⟩
  have hcard_pos : (0 : K) < ((Finset.univ : Finset G.Edge).card : K) := by
    rw [Finset.card_univ]
    exact_mod_cast Fintype.card_pos_iff.2 hne
  have hobj : G.lpObj x = α * ((Finset.univ : Finset G.Edge).card : K) := by
    dsimp only [x]; rw [G.lpObj_const, Finset.card_univ, mul_comm]
  rw [hobj]
  field_simp [hα0.ne', hcard_pos.ne']

/-- **Remark 2 concrete witness**: a non-degenerate 3-vertex directed out-tree (`0 → 1`, `0 → 2`)
satisfies all hypotheses of `integrality_gap_med_eq_univ` (`IsSimple`, `IsDAG`,
`medFinset = Finset.univ`, `Nonempty G.Edge`), witnessing integrality gap `1 / α` with exact
LP-rounding optimum. -/
theorem integrality_gap_tree_example {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : K} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (G : CapacitatedDigraph.{_, 0, 0} K (Fin 3)) (_ : ∀ u v, Fintype (G.Hom u v)),
      G.IsSimple ∧ G.IsDAG ∧ G.medFinset = Finset.univ ∧ Nonempty G.Edge ∧
      ((Finset.univ : Finset G.Edge).card : K) / G.lpObj (fun _ ↦ α) = 1 / α ∧
      G.roundedEdges (fun _ ↦ α) = Finset.univ := by
  classical
  let G : CapacitatedDigraph.{_, 0, 0} K (Fin 3) :=
    { Hom u v := PLift (u = 0 ∧ (v = 1 ∨ v = 2))
      loopless u := ⟨fun h ↦ by rcases h.down with ⟨rfl, h1 | h1⟩ <;> simp at h1⟩
      cap _ := 1
      cap_pos _ := zero_lt_one }
  have : ∀ u v, Fintype (G.Hom u v) := fun _ _ ↦ by dsimp only [G]; infer_instance
  have hsimp : G.IsSimple := fun _ _ ↦ ⟨fun a b ↦ by cases a; cases b; rfl⟩
  have hdag : G.IsDAG := fun v hv ↦ by
    have hlt : ∀ {a b : Fin 3}, G.StrictReachableIn Set.univ a b → a.1 < b.1 := by
      intro a b hab
      induction hab with
      | single h =>
        rcases h with ⟨e, -⟩
        rcases e.down with ⟨rfl, rfl | rfl⟩ <;> decide
      | tail _ h ih =>
        rcases h with ⟨e, -⟩
        rcases e.down with ⟨rfl, rfl | rfl⟩ <;> omega
    exact lt_irrefl _ (hlt hv)
  have hmed : G.medFinset = Finset.univ := by
    ext e
    simp only [Finset.mem_univ, iff_true, G.mem_medFinset, G.mem_medEdgeSet]
    intro hreach
    rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨w, ⟨h1, _, hne⟩, hr2⟩
    · exact G.src_ne_tgt e heq
    · rcases Relation.ReflTransGen.cases_head hr2 with rfl | ⟨w', ⟨h2, -⟩, _⟩
      · exact hne (congrArg (fun x ↦ (⟨_, _, x⟩ : G.Edge)) ((hsimp _ _).elim h1 e.2.2))
      · rcases h1.down with ⟨_, rfl | rfl⟩ <;> rcases h2.down with ⟨h0, _⟩ <;> simp at h0
  have hne : Nonempty G.Edge := ⟨⟨0, 1, ⟨⟨rfl, Or.inl rfl⟩⟩⟩⟩
  have hres := integrality_gap_med_eq_univ G hsimp hdag hmed hα0 hα1
  exact ⟨G, inferInstance, hsimp, hdag, hmed, hne, hres.2.2.2 hne, hres.2.2.1⟩

end Papers.arxiv_2504_16744
