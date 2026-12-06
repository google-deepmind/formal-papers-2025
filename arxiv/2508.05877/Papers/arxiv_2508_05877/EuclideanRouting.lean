module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_05877.ContinuousOR
public import Papers.arxiv_2508_05877.Defs

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Euclidean Routing: Strip TSP, CVRP, and SDVRP Bounds

Deterministic Euclidean routing constructions and Haimovich--Rinnooy Kan bounds in
$\mathbb{R}^2$ (`Euc2`) needed for the asymptotic analysis in Section 8.2 of the paper.

## Main declarations
- **Euclidean route-length helpers**: `Papers.arxiv_2508_05877.euc2_norm_le_abs_add_abs`,
  `Papers.arxiv_2508_05877.abs_apply_le_euc2_norm`,
  `Papers.arxiv_2508_05877.routeLen_nonneg`,
  `Papers.arxiv_2508_05877.routeLen_singleton`,
  `Papers.arxiv_2508_05877.two_mul_norm_le_routeLen`,
  `Papers.arxiv_2508_05877.routeLen_add_le_routeLen_append`.
- **Deterministic strip TSP tour**: `Papers.arxiv_2508_05877.exists_strip_tour_le_sqrt`.
- **CVRP formulation & bounds**: `Papers.arxiv_2508_05877.IsCVRPFeasible`,
  `Papers.arxiv_2508_05877.cvrpOptValue`, `Papers.arxiv_2508_05877.cvrpOptValue_nonneg`,
  `Papers.arxiv_2508_05877.cvrpOptValue_le_of_isCVRPFeasible`,
  `Papers.arxiv_2508_05877.exists_isCVRPFeasible_eq_cvrpOptValue`,
  `Papers.arxiv_2508_05877.cvrpOptValue_ge_radial`,
  `Papers.arxiv_2508_05877.cvrpOptValue_le_of_tour`.
- **SDVRP formulation & bounds**: `Papers.arxiv_2508_05877.IsSDVRPSolution`,
  `Papers.arxiv_2508_05877.sdvrpOptValue`, `Papers.arxiv_2508_05877.sdvrpOptValue_nonneg`,
  `Papers.arxiv_2508_05877.sdvrpOptValue_le_of_isSDVRPSolution`,
  `Papers.arxiv_2508_05877.sdvrpOptValue_ge_radial`,
  `Papers.arxiv_2508_05877.sdvrpOptValue_le_of_tour`.

## Source correspondence
- `main_v2.tex`, Section 8.2:
  - Capacitated Vehicle Routing Problem (CVRP) formulation and deterministic Haimovich--Rinnooy
    Kan radial lower and tour-splitting upper bounds.
  - Split-Delivery Vehicle Routing Problem (SDVRP) demand and capacity constraints and
    deterministic radial lower and tour-splitting upper bounds.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

/-! ### 1. Euclidean plane norms and route-length bounds -/

section RouteLenHelpers

/-- In $\mathbb{R}^2$, the Euclidean norm is bounded by the $\ell^1$ coordinate sum. -/
theorem euc2_norm_le_abs_add_abs (v : Euc2) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsq : (v 0) ^ 2 + (v 1) ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [← sq_abs (v 0), ← sq_abs (v 1)]; nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Each coordinate magnitude of a point in $\mathbb{R}^2$ is bounded by its Euclidean norm. -/
theorem abs_apply_le_euc2_norm (v : Euc2) (k : Fin 2) : |v k| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k

/-- `pathFlow` of a `MetricCost` is always nonnegative. -/
theorem pathFlow_nonneg {ι : Type*} (c : MetricCost ι) (p : List ι) : 0 ≤ pathFlow c.cost p := by
  induction p with
  | nil => simp
  | cons _ t ih =>
    cases t with
    | nil => simp
    | cons _ _ => rw [pathFlow_cons_cons]; exact add_nonneg (c.nonneg _) ih

/-- The Euclidean route length `routeLen x p` is always nonnegative. -/
theorem routeLen_nonneg {n : ℕ} (x : Fin n → Euc2) (p : List (Fin n)) : 0 ≤ routeLen x p := by
  cases p with
  | nil => simp
  | cons _ _ =>
    rw [routeLen_cons]
    exact add_nonneg (add_nonneg (norm_nonneg _) (pathFlow_nonneg _ _)) (norm_nonneg _)

/-- A singleton route `[i]` has length `2 * ‖x i‖`. -/
@[simp]
theorem routeLen_singleton {n : ℕ} (x : Fin n → Euc2) (i : Fin n) :
    routeLen x [i] = 2 * ‖x i‖ := by
  simp [routeLen_cons]; ring

private lemma euc2_tri_left (u v : Euc2) : ‖u‖ ≤ ‖v‖ + ‖v - u‖ := by
  simpa [sub_sub_cancel] using norm_sub_le v (v - u)

private lemma euc2_tri_right (u v : Euc2) : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by
  simpa [add_sub_cancel] using norm_add_le v (u - v)

private lemma norm_sub_add_norm_sub_getLast_le_pathFlow {n : ℕ} (x : Fin n → Euc2) :
    ∀ (a : Fin n) (rest : List (Fin n)) {i : Fin n}, i ∈ a :: rest →
      ‖x a - x i‖ + ‖x i - x ((a :: rest).getLast (List.cons_ne_nil a rest))‖ ≤
        pathFlow (eucMetricCost x).cost (a :: rest) := by
  intro a rest; induction rest generalizing a with
  | nil => intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp
  | cons b bs ih =>
    intro i hi; have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    rw [List.getLast_cons hne, pathFlow_cons_cons, eucMetricCost_cost]; simp only [eucPt_some]
    rcases List.mem_cons.mp hi with hia | hib
    · subst hia; have hih := ih b List.mem_cons_self
      rw [sub_self, norm_zero, zero_add] at hih ⊢
      linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (x b) (x ((b :: bs).getLast hne))]
    · linarith [ih b hib, norm_sub_le_norm_sub_add_norm_sub (x a) (x b) (x i)]

/-- For any customer `i` on route `p`, the round-trip distance `2 * ‖x i‖` is at most
`routeLen x p`. -/
theorem two_mul_norm_le_routeLen {n : ℕ} (x : Fin n → Euc2) {p : List (Fin n)} {i : Fin n}
    (hi : i ∈ p) : 2 * ‖x i‖ ≤ routeLen x p := by
  cases p with
  | nil => simp at hi
  | cons a rest =>
    rw [routeLen_cons]; set last := (a :: rest).getLast (List.cons_ne_nil a rest)
    have hmid := norm_sub_add_norm_sub_getLast_le_pathFlow x a rest hi
    linarith [euc2_tri_left (x i) (x a), euc2_tri_right (x i) (x last)]

private lemma pathFlow_append_eq {ι : Type*} (c : MetricCost ι) :
    ∀ {q₁ q₂ : List ι} (hq₁ : q₁ ≠ []) (hq₂ : q₂ ≠ []),
      pathFlow c.cost (q₁ ++ q₂) =
        pathFlow c.cost q₁ + c.cost s(some (q₁.getLast hq₁), some (q₂.head hq₂)) +
          pathFlow c.cost q₂ := by
  intro q₁ q₂ hq₁ hq₂; induction q₁ with
  | nil => exact absurd rfl hq₁
  | cons a tail ih =>
    cases tail with
    | nil => cases q₂ with | nil => exact absurd rfl hq₂ | cons b _ => simp
    | cons b rest =>
      have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
      change c.cost s(some a, some b) + pathFlow c.cost ((b :: rest) ++ q₂) = _
      rw [ih hne, pathFlow_cons_cons, List.getLast_cons hne]; ring

/-- Splitting a nonempty route `c₁ ++ q` increases total route length by at most `2 * ‖x q.head‖`.
-/
theorem routeLen_add_le_routeLen_append {n : ℕ} (x : Fin n → Euc2) {c₁ q : List (Fin n)}
    (hc₁ : c₁ ≠ []) (hq : q ≠ []) :
    routeLen x c₁ + routeLen x q ≤ routeLen x (c₁ ++ q) + 2 * ‖x (q.head hq)‖ := by
  cases c₁ with
  | nil => exact absurd rfl hc₁
  | cons a₁ rest₁ =>
    cases q with
    | nil => exact absurd rfl hq
    | cons a₂ rest₂ =>
      have hpf := pathFlow_append_eq (eucMetricCost x) hc₁ hq
      rw [List.cons_append] at hpf
      have hgl : (a₁ :: (rest₁ ++ a₂ :: rest₂)).getLast (List.cons_ne_nil _ _) =
          (a₂ :: rest₂).getLast hq :=
        List.getLast_append_of_right_ne_nil (a₁ :: rest₁) (a₂ :: rest₂) hq
      rw [List.cons_append, routeLen_cons, routeLen_cons, routeLen_cons, hpf, hgl,
        eucMetricCost_cost]
      simp only [eucPt_some, List.head_cons]
      linarith [euc2_tri_right (x ((a₁ :: rest₁).getLast hc₁)) (x a₂)]

private def listAt {α : Type*} (p : List α) (d : α) (j : ℕ) : α :=
  if _h : j < p.length then p[j] else d

private lemma listAt_eq {α : Type*} {p : List α} {d : α} {j : ℕ} (h : j < p.length) :
    listAt p d j = p[j] := by simp [listAt, h]

private lemma pathFlow_take_add_slice {ι : Type*} (c : MetricCost ι) :
    ∀ (p : List ι) {a b : ℕ}, a ≤ b → b < p.length →
      pathFlow c.cost (p.take (a + 1)) + pathFlow c.cost ((p.drop a).take (b + 1 - a)) =
        pathFlow c.cost (p.take (b + 1)) := by
  intro p; induction p with
  | nil => intro a b _ hb; simp at hb
  | cons u tail ih =>
    intro a b hab hb; cases tail with
    | nil =>
      simp only [List.length_singleton] at hb
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp
    | cons v rest =>
      cases a with
      | zero => cases b <;> simp
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          have hslice : ((u :: v :: rest).drop (a' + 1)).take (b' + 1 + 1 - (a' + 1)) =
              ((v :: rest).drop a').take (b' + 1 - a') := by simp [Nat.succ_sub_succ]
          obtain ⟨ysa, hysa⟩ : ∃ ys, (v :: rest).take (a' + 1) = v :: ys := ⟨_, rfl⟩
          obtain ⟨ysb, hysb⟩ : ∃ ys, (v :: rest).take (b' + 1) = v :: ys := ⟨_, rfl⟩
          have hta : (u :: v :: rest).take (a' + 1 + 1) = u :: v :: ysa := by
            rw [List.take_succ_cons, hysa]
          have htb : (u :: v :: rest).take (b' + 1 + 1) = u :: v :: ysb := by
            rw [List.take_succ_cons, hysb]
          rw [hslice, hta, htb, pathFlow_cons_cons, pathFlow_cons_cons, ← hysa, ← hysb]
          have hlen_lt : b' < (v :: rest).length := by simp only [List.length_cons] at hb ⊢; omega
          linarith [ih (by omega : a' ≤ b') hlen_lt]

private lemma slice_ne_nil {α : Type*} {p : List α} {a b : ℕ} (hab : a ≤ b)
    (hb : b < p.length) : (p.drop a).take (b + 1 - a) ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, List.length_take, List.length_drop]; omega

private lemma slice_head_listAt {α : Type*} {p : List α} {d : α} {a b : ℕ} (hab : a ≤ b)
    (hb : b < p.length) :
    ((p.drop a).take (b + 1 - a)).head (slice_ne_nil hab hb) = listAt p d a := by
  rw [listAt_eq (lt_of_le_of_lt hab hb)]
  simp [List.head_eq_getElem_zero, List.getElem_take, List.getElem_drop]

private lemma slice_getLast_listAt {α : Type*} {p : List α} {d : α} {a b : ℕ} (hab : a ≤ b)
    (hb : b < p.length) :
    ((p.drop a).take (b + 1 - a)).getLast (slice_ne_nil hab hb) = listAt p d b := by
  rw [listAt_eq hb, List.getLast_eq_getElem, List.getElem_take, List.getElem_drop]
  congr 1; simp only [List.length_take, List.length_drop]; omega

private lemma slice_eq_cons {α : Type*} {p : List α} {d : α} {a b : ℕ} (hab : a ≤ b)
    (hb : b < p.length) :
    ∃ u us, (p.drop a).take (b + 1 - a) = u :: us ∧ u = listAt p d a ∧
      (u :: us).getLast (List.cons_ne_nil u us) = listAt p d b := by
  set s := (p.drop a).take (b + 1 - a)
  cases h : s with
  | nil => exact absurd h (slice_ne_nil hab hb)
  | cons u us =>
    refine ⟨u, us, rfl, by simpa [s, h] using slice_head_listAt (d := d) hab hb,
      by simpa [s, h] using slice_getLast_listAt (d := d) hab hb⟩

private lemma routeLen_slice_eq {n : ℕ} (x : Fin n → Euc2) {p : List (Fin n)} {d : Fin n}
    {a b : ℕ} (hab : a ≤ b) (hb : b < p.length) :
    routeLen x ((p.drop a).take (b + 1 - a)) =
      ‖x (listAt p d a)‖ + pathFlow (eucMetricCost x).cost ((p.drop a).take (b + 1 - a)) +
        ‖x (listAt p d b)‖ := by
  obtain ⟨u, us, hs, hu, hl⟩ := slice_eq_cons (d := d) hab hb
  rw [hs, routeLen_cons, hl, hu]

private lemma norm_listAt_sub_listAt_le_pathFlow_slice {n : ℕ} (x : Fin n → Euc2)
    {p : List (Fin n)} {d : Fin n} {a b : ℕ} (hab : a ≤ b) (hb : b < p.length) :
    ‖x (listAt p d a) - x (listAt p d b)‖ ≤
      pathFlow (eucMetricCost x).cost ((p.drop a).take (b + 1 - a)) := by
  obtain ⟨u, us, hs, hu, hl⟩ := slice_eq_cons (d := d) hab hb
  have hmid := norm_sub_add_norm_sub_getLast_le_pathFlow x u us (i := u) List.mem_cons_self
  rw [sub_self, norm_zero, zero_add] at hmid
  rw [hs, ← hu, ← hl]; exact hmid

end RouteLenHelpers

/-! ### 2. Deterministic $O(\sqrt{n})$ Euclidean strip TSP tour -/

section StripTSP

private lemma pathFlow_strip_chain_le {n : ℕ} (x : Fin n → Euc2) (R : ℝ) (hR : 0 < R)
    (m : ℕ) (hm : 0 < m) (strip : Fin n → ℕ)
    (hstrip : ∀ a b : Fin n, strip a = strip b → |x a 1 - x b 1| ≤ 2 * R / (m : ℝ))
    (hx : ∀ i : Fin n, ‖x i‖ ≤ R) :
    ∀ (a : Fin n) (rest : List (Fin n)),
      List.Pairwise (fun u v ↦ strip u < strip v ∨ (strip u = strip v ∧ x u 0 ≤ x v 0))
        (a :: rest) →
      pathFlow (eucMetricCost x).cost (a :: rest) ≤
        (x ((a :: rest).getLast (List.cons_ne_nil a rest)) 0 - x a 0) +
          4 * R * ((strip ((a :: rest).getLast (List.cons_ne_nil a rest)) : ℝ) - (strip a : ℝ)) +
          (rest.length : ℝ) * (2 * R / (m : ℝ)) := by
  intro a rest; induction rest generalizing a with
  | nil => intro _; simp
  | cons b bs ih =>
    intro hpair; have hcons := List.pairwise_cons.mp hpair; have hih := ih b hcons.2
    have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    rw [List.getLast_cons hne, pathFlow_cons_cons, eucMetricCost_cost]
    simp only [eucPt_some, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hedge : ‖x a - x b‖ ≤ (x b 0 - x a 0) +
        4 * R * ((strip b : ℝ) - (strip a : ℝ)) + 2 * R / (m : ℝ) := by
      rcases hcons.1 b List.mem_cons_self with hlt | ⟨heq, hx0⟩
      · have hnorm : ‖x a - x b‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hx a, hx b])
        have ha0 := abs_le.mp ((abs_apply_le_euc2_norm (x a) 0).trans (hx a))
        have hb0 := abs_le.mp ((abs_apply_le_euc2_norm (x b) 0).trans (hx b))
        have hs : (1 : ℝ) ≤ (strip b : ℝ) - (strip a : ℝ) := by
          have : (strip a : ℝ) + 1 ≤ (strip b : ℝ) := by exact_mod_cast hlt
          linarith
        nlinarith [show (0 : ℝ) ≤ 2 * R / (m : ℝ) by positivity]
      · have h1 := euc2_norm_le_abs_add_abs (x a - x b); simp only [PiLp.sub_apply] at h1
        have h0eq : |x a 0 - x b 0| = x b 0 - x a 0 := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx0)]
        have h1le := hstrip a b heq
        rw [show (strip b : ℝ) - (strip a : ℝ) = 0 from by rw [heq, sub_self], mul_zero, add_zero]
        change ‖x a - x b‖ ≤ (x b 0 - x a 0) + 2 * R / (m : ℝ)
        change ‖x a - x b‖ ≤ |x a 0 - x b 0| + |x a 1 - x b 1| at h1; linarith
    linarith

/-- For any `n` customers inside a Euclidean disk of radius `R ≥ 0`, there exists a Hamiltonian
path visiting all customers with route length at most `8 * R * √n + 8 * R`. -/
theorem exists_strip_tour_le_sqrt {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : Fin n → Euc2)
    (hx : ∀ i : Fin n, ‖x i‖ ≤ R) :
    ∃ p : List (Fin n), p.Nodup ∧ pathNodes p = Finset.univ ∧
      routeLen x p ≤ 8 * R * Real.sqrt (n : ℝ) + 8 * R := by
  by_cases hn : n = 0
  · subst hn; refine ⟨[], List.nodup_nil, by ext i; exact Fin.elim0 i, ?_⟩
    simp only [routeLen_nil, CharP.cast_eq_zero, Real.sqrt_zero, mul_zero, zero_add]; linarith
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · refine ⟨List.finRange n, List.nodup_finRange n, by ext i; simp [mem_pathNodes_iff], ?_⟩
    have hzero : ∀ i : Fin n, x i = 0 := fun i ↦ norm_le_zero_iff.mp (hx i)
    have hflow : ∀ q : List (Fin n), pathFlow (eucMetricCost x).cost q = 0 := fun q ↦ by
      induction q with
      | nil => simp
      | cons a t ih => cases t with
        | nil => simp
        | cons b _ => simp [pathFlow_cons_cons, hzero a, hzero b, ih]
    cases hfr : List.finRange n with
    | nil => have hlen := List.length_finRange (n := n); rw [hfr, List.length_nil] at hlen; omega
    | cons a rest =>
      rw [routeLen_cons, hflow (a :: rest), hzero a, hzero ((a :: rest).getLast _)]; simp
  classical
  let m : ℕ := Nat.sqrt n + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let u : Fin n → ℝ := fun i ↦ ((x i 1 + R) / (2 * R)) * (m : ℝ)
  let strip : Fin n → ℕ := fun i ↦ min (m - 1) (Nat.floor (u i))
  have hstrip_interval : ∀ i : Fin n, (strip i : ℝ) ≤ u i ∧ u i ≤ (strip i : ℝ) + 1 := fun i ↦ by
    have h1 := abs_le.mp ((abs_apply_le_euc2_norm (x i) 1).trans (hx i))
    have hu0 : 0 ≤ u i := mul_nonneg (div_nonneg (by linarith) (by positivity)) hm_real_pos.le
    have hum : u i ≤ (m : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity)).mpr (by linarith) : (x i 1 + R) / (2 * R) ≤ 1) hm_real_pos.le
    refine ⟨le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le hu0), ?_⟩
    by_cases hlt : Nat.floor (u i) < m - 1
    · rw [show strip i = Nat.floor (u i) from min_eq_right hlt.le]
      exact (Nat.lt_floor_add_one (u i)).le
    · rw [show strip i = m - 1 from min_eq_left (Nat.le_of_not_lt hlt)]
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
      linarith
  have hstrip_diff : ∀ a b : Fin n, strip a = strip b → |x a 1 - x b 1| ≤ 2 * R / (m : ℝ) := by
    intro a b heq; obtain ⟨ha0, ha1⟩ := hstrip_interval a; obtain ⟨hb0, hb1⟩ := hstrip_interval b
    rw [heq] at ha0 ha1
    have hu_diff : |u a - u b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show u a - u b = ((m : ℝ) / (2 * R)) * (x a 1 - x b 1) from by
        dsimp [u]; field_simp [hR_pos.ne']; ring,
      abs_mul, abs_of_pos (div_pos hm_real_pos (by positivity)),
      div_mul_eq_mul_div, div_le_one (by positivity)] at hu_diff
    exact (le_div_iff₀ hm_real_pos).mpr (by linarith)
  let le : Fin n → Fin n → Bool := fun a b ↦ decide (strip a < strip b ∨
    (strip a = strip b ∧ (x a 0 < x b 0 ∨ (x a 0 = x b 0 ∧ a.1 ≤ b.1))))
  have hle_trans : ∀ a b c : Fin n, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc; simp only [le, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with hab_s | ⟨hab_s, hab_x⟩
    · rcases hbc with hbc_s | ⟨hbc_s, _⟩
      · exact Or.inl (lt_trans hab_s hbc_s)
      · exact Or.inl (by omega)
    · rcases hbc with hbc_s | ⟨hbc_s, hbc_x⟩
      · exact Or.inl (by omega)
      · refine Or.inr ⟨by omega, ?_⟩
        rcases hab_x with hlt | ⟨heq, hi⟩ <;> rcases hbc_x with hlt' | ⟨heq', hi'⟩
        · exact Or.inl (lt_trans hlt hlt')
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, le_trans hi hi'⟩
  have hle_total : ∀ a b : Fin n, (le a b || le b a) = true := by
    intro a b; simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy (strip a) (strip b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lt_trichotomy (x a 0) (x b 0) with hxlt | hxeq | hxgt
      · exact Or.inl (Or.inr ⟨heq, Or.inl hxlt⟩)
      · rcases le_total a.1 b.1 with hi | hi
        · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨hxeq, hi⟩⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨hxeq.symm, hi⟩⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, Or.inl hxgt⟩)
    · exact Or.inr (Or.inl hgt)
  let p := (List.finRange n).mergeSort le
  have hperm := List.mergeSort_perm (List.finRange n) le
  have hnodup : p.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hnodes : pathNodes p = Finset.univ := by
    ext i; simp only [mem_pathNodes_iff, Finset.mem_univ, iff_true]
    exact hperm.mem_iff.mpr (List.mem_finRange i)
  have hlen : p.length = n := hperm.length_eq.trans List.length_finRange
  have hpair :
      List.Pairwise (fun u v ↦ strip u < strip v ∨ (strip u = strip v ∧ x u 0 ≤ x v 0)) p := by
    refine (List.pairwise_mergeSort hle_trans hle_total (List.finRange n)).imp fun {u v} huv ↦ ?_
    simp only [le, decide_eq_true_eq] at huv
    rcases huv with hlt | ⟨heq, hxlt | ⟨hxeq, _⟩⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hxlt.le⟩
    · exact Or.inr ⟨heq, hxeq.le⟩
  refine ⟨p, hnodup, hnodes, ?_⟩
  cases hp : p with
  | nil => exfalso; rw [hp, List.length_nil] at hlen; omega
  | cons a rest =>
    rw [hp] at hpair hlen
    have hflow := pathFlow_strip_chain_le x R hR_pos m hm_pos strip hstrip_diff hx a rest hpair
    set last := (a :: rest).getLast (List.cons_ne_nil a rest)
    have ha0 := abs_le.mp ((abs_apply_le_euc2_norm (x a) 0).trans (hx a))
    have hlast0 := abs_le.mp ((abs_apply_le_euc2_norm (x last) 0).trans (hx last))
    have hdx : x last 0 - x a 0 ≤ 2 * R := by linarith
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Real.sqrt_sq (Nat.cast_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le n))
    have hds : ((strip last : ℝ) - (strip a : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      have hm1 : (strip last : ℝ) ≤ (Nat.sqrt n : ℝ) := by
        exact_mod_cast (min_le_left _ _ : strip last ≤ m - 1).trans (by omega)
      linarith [Nat.cast_nonneg (α := ℝ) (strip a)]
    have h4R_ds := mul_le_mul_of_nonneg_left hds (show 0 ≤ 4 * R by positivity)
    have hrest_le_mm : (rest.length : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
      exact_mod_cast le_trans (by simp only [List.length_cons] at hlen; omega : rest.length ≤ n)
        (Nat.lt_succ_sqrt n).le
    have hrest_div_m : (rest.length : ℝ) / (m : ℝ) ≤ Real.sqrt (n : ℝ) + 1 :=
      ((div_le_iff₀ hm_real_pos).mpr hrest_le_mm).trans
        (by rw [show (m : ℝ) = (Nat.sqrt n : ℝ) + 1 from by simp [m]]; linarith)
    have hrest_term : (rest.length : ℝ) * (2 * R / (m : ℝ)) ≤
        2 * R * Real.sqrt (n : ℝ) + 2 * R := by
      rw [show (rest.length : ℝ) * (2 * R / (m : ℝ)) = 2 * R * ((rest.length : ℝ) / (m : ℝ))
        by ring]
      nlinarith [mul_le_mul_of_nonneg_left hrest_div_m (show 0 ≤ 2 * R by positivity)]
    rw [routeLen_cons]; linarith [hx a, hx last, mul_nonneg hR_pos.le (Real.sqrt_nonneg (n : ℝ))]

end StripTSP

/-! ### 3. CVRP formulation and deterministic Haimovich--Rinnooy Kan bounds -/

section CVRP

/-- A finite collection `π` of routes on `Fin n` is CVRP-feasible with per-route customer count
cap `κ` if it is a path partition with unit customer weights and capacity `κ`. -/
@[expose] def IsCVRPFeasible {n : ℕ} (κ : ℕ) (π : Finset (List (Fin n))) : Prop :=
  IsPathPartition (fun _ ↦ (1 : ℝ)) 1 (κ : ℝ) Finset.univ π.card π

lemma isCVRPFeasible_iff {n : ℕ} (κ : ℕ) (π : Finset (List (Fin n))) :
    IsCVRPFeasible κ π ↔
      IsPathPartition (fun _ ↦ (1 : ℝ)) 1 (κ : ℝ) Finset.univ π.card π := Iff.rfl

/-- Optimal objective value of the CVRP on Euclidean locations `x : Fin n → Euc2` with
per-route customer count cap `κ`. -/
@[expose] noncomputable def cvrpOptValue {n : ℕ} (x : Fin n → Euc2) (κ : ℕ) : ℝ :=
  sInf ((fun π ↦ ∑ p ∈ π, routeLen x p) '' {π | IsCVRPFeasible κ π})

lemma cvrpOptValue_def {n : ℕ} (x : Fin n → Euc2) (κ : ℕ) :
    cvrpOptValue x κ = sInf ((fun π ↦ ∑ p ∈ π, routeLen x p) '' {π | IsCVRPFeasible κ π}) :=
  rfl

/-- The CVRP optimal value is always nonnegative. -/
theorem cvrpOptValue_nonneg {n : ℕ} (x : Fin n → Euc2) (κ : ℕ) : 0 ≤ cvrpOptValue x κ := by
  refine Real.sInf_nonneg ?_; rintro _ ⟨π, _, rfl⟩
  exact Finset.sum_nonneg fun p _ ↦ routeLen_nonneg x p

/-- Any CVRP-feasible route partition gives an upper bound on `cvrpOptValue`. -/
theorem cvrpOptValue_le_of_isCVRPFeasible {n : ℕ} (x : Fin n → Euc2) {κ : ℕ}
    {π : Finset (List (Fin n))} (hπ : IsCVRPFeasible κ π) :
    cvrpOptValue x κ ≤ ∑ p ∈ π, routeLen x p := by
  refine csInf_le ⟨0, ?_⟩ ⟨π, hπ, rfl⟩
  rintro _ ⟨π', _, rfl⟩; exact Finset.sum_nonneg fun p _ ↦ routeLen_nonneg x p

/-- For `1 ≤ κ`, singleton routes form a CVRP-feasible partition. -/
theorem exists_singleton_isCVRPFeasible {n : ℕ} {κ : ℕ} (hκ : 1 ≤ κ) :
    ∃ π : Finset (List (Fin n)), IsCVRPFeasible κ π := by
  have hS : ∀ i ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) ≤ 1 * (κ : ℝ) := fun _ _ ↦ by
    simpa using (show (1 : ℝ) ≤ (κ : ℝ) from by exact_mod_cast hκ)
  obtain ⟨π, hπ⟩ := exists_singleton_isPathPartition hS
  exact ⟨π, by simpa [IsCVRPFeasible, hπ.1] using hπ⟩

/-- For `1 ≤ κ`, `cvrpOptValue x κ` is attained by some CVRP-feasible partition. -/
theorem exists_isCVRPFeasible_eq_cvrpOptValue {n : ℕ} (x : Fin n → Euc2) {κ : ℕ} (hκ : 1 ≤ κ) :
    ∃ π : Finset (List (Fin n)), IsCVRPFeasible κ π ∧
      cvrpOptValue x κ = ∑ p ∈ π, routeLen x p := by
  classical
  have hfin_paths := finite_isFeasiblePath (ι := Fin n) (fun _ ↦ (1 : ℝ)) 1 (κ : ℝ)
  have hfin_all : {π : Finset (List (Fin n)) | IsCVRPFeasible κ π}.Finite :=
    Set.Finite.subset (Finset.finite_toSet hfin_paths.toFinset.powerset) fun π hπ ↦
      Finset.mem_powerset.mpr fun p hp ↦ (Set.Finite.mem_toFinset _).mpr (hπ.2.1 p hp)
  obtain ⟨π₀, hπ₀⟩ := exists_singleton_isCVRPFeasible (n := n) hκ
  obtain ⟨π, hπ, hmin⟩ :=
    Set.exists_min_image _ (fun π' ↦ ∑ p ∈ π', routeLen x p) hfin_all ⟨π₀, hπ₀⟩
  refine ⟨π, hπ, le_antisymm (cvrpOptValue_le_of_isCVRPFeasible x hπ) ?_⟩
  refine le_csInf ⟨_, π, hπ, rfl⟩ ?_; rintro _ ⟨π', hπ', rfl⟩; exact hmin π' hπ'

/-- Haimovich--Rinnooy Kan radial lower bound for the CVRP. -/
theorem cvrpOptValue_ge_radial {n : ℕ} (x : Fin n → Euc2) {κ : ℕ} (hκ : 1 ≤ κ) :
    (2 / (κ : ℝ)) * ∑ i : Fin n, ‖x i‖ ≤ cvrpOptValue x κ := by
  obtain ⟨π₀, hπ₀⟩ := exists_singleton_isCVRPFeasible (n := n) hκ
  refine le_csInf ⟨_, π₀, hπ₀, rfl⟩ ?_; rintro _ ⟨π, hπ, rfl⟩
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  have hroute : ∀ p ∈ π, (2 / (κ : ℝ)) * ∑ i ∈ pathNodes p, ‖x i‖ ≤ routeLen x p := fun p hp ↦ by
    have hcard : ((pathNodes p).card : ℝ) ≤ (κ : ℝ) := by simpa using (hπ.2.1 p hp).2.2
    have hsum : 2 * ∑ i ∈ pathNodes p, ‖x i‖ ≤ (κ : ℝ) * routeLen x p := by
      calc 2 * ∑ i ∈ pathNodes p, ‖x i‖ = ∑ i ∈ pathNodes p, 2 * ‖x i‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ _i ∈ pathNodes p, routeLen x p :=
          Finset.sum_le_sum fun i hi ↦ two_mul_norm_le_routeLen x (mem_pathNodes_iff.mp hi)
        _ = ((pathNodes p).card : ℝ) * routeLen x p := by simp
        _ ≤ (κ : ℝ) * routeLen x p := mul_le_mul_of_nonneg_right hcard (routeLen_nonneg x p)
    rw [show (2 / (κ : ℝ)) * ∑ i ∈ pathNodes p, ‖x i‖ =
        (2 * ∑ i ∈ pathNodes p, ‖x i‖) / (κ : ℝ) by ring, div_le_iff₀ hκ_pos]
    linarith
  rw [← biUnion_eq_of_isPathPartition hπ, Finset.sum_biUnion hπ.2.2.1, Finset.mul_sum]
  exact Finset.sum_le_sum hroute

private def splitEvery {α : Type*} (κ : ℕ) (hκ : 1 ≤ κ) : List α → List (List α)
  | [] => []
  | a :: as => (a :: as).take κ :: splitEvery κ hκ ((a :: as).drop κ)
termination_by l => l.length
decreasing_by rw [List.length_drop, List.length_cons]; omega

private lemma splitEvery_flatten {α : Type*} (κ : ℕ) (hκ : 1 ≤ κ) (l : List α) :
    (splitEvery κ hκ l).flatten = l := by
  induction l using splitEvery.induct κ hκ with
  | case1 => simp [splitEvery]
  | case2 a as ih => rw [splitEvery, List.flatten_cons, ih, List.take_append_drop]

private lemma splitEvery_mem_ne_nil {α : Type*} (κ : ℕ) (hκ : 1 ≤ κ) (l : List α) :
    ∀ c ∈ splitEvery κ hκ l, c ≠ [] := by
  induction l using splitEvery.induct κ hκ with
  | case1 => simp [splitEvery]
  | case2 a as ih =>
    intro c hc; rw [splitEvery, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · rw [← List.length_pos_iff_ne_nil, List.length_take]; exact lt_min hκ (by simp)
    · exact ih c hc'

private lemma splitEvery_mem_length_le {α : Type*} (κ : ℕ) (hκ : 1 ≤ κ) (l : List α) :
    ∀ c ∈ splitEvery κ hκ l, c.length ≤ κ := by
  induction l using splitEvery.induct κ hκ with
  | case1 => simp [splitEvery]
  | case2 a as ih =>
    intro c hc; rw [splitEvery, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · exact List.length_take_le κ (a :: as)
    · exact ih c hc'

private lemma splitEvery_tail_eq {α : Type*} (κ : ℕ) (hκ : 1 ≤ κ) {l : List α} (hl : l ≠ []) :
    (splitEvery κ hκ l).tail = splitEvery κ hκ (l.drop κ) := by
  cases l with | nil => exact absurd rfl hl | cons _ _ => rw [splitEvery, List.tail_cons]

private lemma splitEvery_mem_head_idxOf_mod {α : Type*} [BEq α] [LawfulBEq α] (κ : ℕ) (hκ : 1 ≤ κ)
    (p : List α) (hp : p.Nodup) :
    ∀ (s : ℕ) (c : List α), c ∈ splitEvery κ hκ (p.drop s) → ∀ hc_ne : c ≠ [],
      c.head hc_ne ∈ p ∧ p.idxOf (c.head hc_ne) % κ = s % κ := by
  have hrec : ∀ (n_len s : ℕ), (p.drop s).length ≤ n_len →
      ∀ c ∈ splitEvery κ hκ (p.drop s), ∀ hc_ne : c ≠ [],
        c.head hc_ne ∈ p ∧ p.idxOf (c.head hc_ne) % κ = s % κ := by
    intro n_len; induction n_len with
    | zero =>
      intro s hlen c hc
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen), splitEvery] at hc; simp at hc
    | succ m ih =>
      intro s hlen c hc hc_ne
      cases hdrop : p.drop s with
      | nil => rw [hdrop, splitEvery] at hc; simp at hc
      | cons a as =>
        rw [hdrop, splitEvery, List.mem_cons] at hc
        have hs_lt : s < p.length := by
          have hpos : 0 < (p.drop s).length := by rw [hdrop]; simp
          rw [List.length_drop] at hpos; omega
        rcases hc with rfl | hc'
        · have hh : ((p.drop s).take κ).head (by rw [hdrop]; exact hc_ne) = p[s] := by
            simp [List.head_eq_getElem_zero, List.getElem_take, List.getElem_drop]
          have hhead : ((a :: as).take κ).head hc_ne = p[s] := by simpa [hdrop] using hh
          rw [hhead, hp.idxOf_getElem s hs_lt]; exact ⟨List.getElem_mem hs_lt, rfl⟩
        · have hdrop2 : (a :: as).drop κ = p.drop (s + κ) := by
            rw [← hdrop, List.drop_drop, Nat.add_comm]
          rw [hdrop2] at hc'
          have hlen' : (p.drop (s + κ)).length ≤ m := by rw [List.length_drop] at hlen ⊢; omega
          obtain ⟨hmem, hmod⟩ := ih (s + κ) hlen' c hc' hc_ne
          exact ⟨hmem, by simpa [Nat.add_mod_right] using hmod⟩
  intro s c hc hc_ne; exact hrec (p.drop s).length s le_rfl c hc hc_ne

private lemma nodup_of_flatten_nodup {α : Type*} :
    ∀ (cs : List (List α)), (∀ c ∈ cs, c ≠ []) → cs.flatten.Nodup → cs.Nodup := by
  intro cs hne hflat; induction cs with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    rw [List.flatten_cons, List.nodup_append] at hflat
    refine List.nodup_cons.mpr ⟨?_, ih (fun x hx ↦ hne x (List.mem_cons_of_mem c hx)) hflat.2.1⟩
    intro hc_mem; obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil c (hne c List.mem_cons_self)
    exact hflat.2.2 a ha a (List.mem_flatten.mpr ⟨c, hc_mem, ha⟩) rfl

private lemma nodup_heads_of_flatten_nodup {α : Type*} :
    ∀ (cs : List (List α)) (hne : ∀ c ∈ cs, c ≠ []), cs.flatten.Nodup →
      (cs.attach.map fun ⟨c, hc⟩ ↦ c.head (hne c hc)).Nodup := by
  intro cs hne hflat; induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons, List.nodup_append] at hflat
    simp only [List.attach_cons, List.map_cons, List.map_map]
    refine List.nodup_cons.mpr ⟨?_, ih (fun x hx ↦ hne x (List.mem_cons_of_mem c hx)) hflat.2.1⟩
    intro hmem; simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
    rcases hmem with ⟨d, hd, heq⟩
    have hhead_c : c.head (hne c List.mem_cons_self) ∈ c := List.head_mem _
    rw [← heq] at hhead_c
    exact hflat.2.2 _ hhead_c _ (List.mem_flatten.mpr ⟨d, hd, List.head_mem _⟩) rfl

private lemma sum_routeLen_chunks_le {n : ℕ} (x : Fin n → Euc2) :
    ∀ (c₀ : List (Fin n)) (rest : List (List (Fin n))),
      c₀ ≠ [] → (hrest : ∀ c ∈ rest, c ≠ []) →
      routeLen x c₀ + ((rest.map (routeLen x)).sum) ≤
        routeLen x ((c₀ :: rest).flatten) +
          2 * ((rest.attach.map fun ⟨c, hc⟩ ↦ ‖x (c.head (hrest c hc))‖).sum) := by
  intro c₀ rest; induction rest generalizing c₀ with
  | nil => intro _ _; simp
  | cons c₁ cs ih =>
    intro hc₀ hrest; have hc₁ := hrest c₁ List.mem_cons_self
    have hq_ne : (c₁ :: cs).flatten ≠ [] :=
      List.ne_nil_of_mem (List.mem_flatten.mpr ⟨c₁, List.mem_cons_self, List.head_mem hc₁⟩)
    have hcat := routeLen_add_le_routeLen_append x hc₀ hq_ne
    rw [show ((c₁ :: cs).flatten).head hq_ne = c₁.head hc₁ from by
      simp only [List.flatten_cons]; exact List.head_append_of_ne_nil hc₁] at hcat
    have hih := ih c₁ hc₁ (fun c hc ↦ hrest c (List.mem_cons_of_mem c₁ hc))
    simp only [List.map_cons, List.sum_cons, List.attach_cons, List.map_map,
      Function.comp_def] at hih ⊢
    rw [List.flatten_cons]; linarith

/-- For `1 ≤ κ` and a Hamiltonian tour `p`, there exists a CVRP-feasible partition of cost at most
`(2 / κ) * ∑ i, ‖x i‖ + routeLen x p`. -/
theorem exists_isCVRPFeasible_le_of_tour {n : ℕ} (x : Fin n → Euc2) {κ : ℕ} (hκ : 1 ≤ κ)
    {p : List (Fin n)} (hp_nodup : p.Nodup) (hp_nodes : pathNodes p = Finset.univ) :
    ∃ π : Finset (List (Fin n)), IsCVRPFeasible κ π ∧
      ∑ q ∈ π, routeLen x q ≤ (2 / (κ : ℝ)) * ∑ i : Fin n, ‖x i‖ + routeLen x p := by
  by_cases hn : n = 0
  · subst hn; refine ⟨∅, ⟨rfl, fun _ h ↦ by simp at h, by simp, fun i ↦ Fin.elim0 i⟩, ?_⟩
    simp only [Finset.sum_empty, Finset.univ_eq_empty, mul_zero, zero_add]
    exact routeLen_nonneg x p
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hp_ne : p ≠ [] := fun h ↦ by
    have hmem : (⟨0, hn_pos⟩ : Fin n) ∈ pathNodes p := by rw [hp_nodes]; exact Finset.mem_univ _
    rw [h, pathNodes_nil] at hmem; simp at hmem
  let chunks : Fin κ → List (List (Fin n)) := fun j ↦
    if j.1 = 0 then splitEvery κ hκ p else (p.take j.1) :: splitEvery κ hκ (p.drop j.1)
  have hchunks_flat : ∀ j : Fin κ, (chunks j).flatten = p := fun j ↦ by
    dsimp [chunks]; split_ifs
    · exact splitEvery_flatten κ hκ p
    · rw [List.flatten_cons, splitEvery_flatten κ hκ (p.drop j.1), List.take_append_drop]
  have hchunks_ne : ∀ j : Fin κ, ∀ c ∈ chunks j, c ≠ [] := fun j c hc ↦ by
    dsimp [chunks] at hc; split_ifs at hc with hj
    · exact splitEvery_mem_ne_nil κ hκ p c hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · rw [← List.length_pos_iff_ne_nil, List.length_take]
        exact lt_min (Nat.pos_of_ne_zero hj) (List.length_pos_iff_ne_nil.mpr hp_ne)
      · exact splitEvery_mem_ne_nil κ hκ (p.drop j.1) c hc'
  have hchunks_len : ∀ j : Fin κ, ∀ c ∈ chunks j, c.length ≤ κ := fun j c hc ↦ by
    dsimp [chunks] at hc; split_ifs at hc
    · exact splitEvery_mem_length_le κ hκ p c hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.length_take_le j.1 p).trans j.2.le
      · exact splitEvery_mem_length_le κ hκ (p.drop j.1) c hc'
  have hchunks_nodup : ∀ j : Fin κ, (chunks j).Nodup := fun j ↦
    nodup_of_flatten_nodup (chunks j) (hchunks_ne j) (by rw [hchunks_flat j]; exact hp_nodup)
  have hchunks_feas : ∀ j : Fin κ, IsCVRPFeasible κ (chunks j).toFinset := by
    intro j
    classical
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro c hc; rw [List.mem_toFinset] at hc
      have hsub : c.Sublist p := by rw [← hchunks_flat j]; exact List.sublist_flatten_of_mem hc
      refine ⟨hchunks_ne j c hc, hp_nodup.sublist hsub, ?_⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        pathNodes_card_eq_length (hp_nodup.sublist hsub), one_mul]
      exact_mod_cast hchunks_len j c hc
    · intro c₁ hc₁ c₂ hc₂ hne; simp only [Finset.mem_coe, List.mem_toFinset] at hc₁ hc₂
      rw [Finset.disjoint_left]; intro i hi₁ hi₂; rw [mem_pathNodes_iff] at hi₁ hi₂
      have hpair := (List.nodup_flatten.mp (by rw [hchunks_flat j]; exact hp_nodup)).2
      obtain ⟨k₁, hk₁, hc₁_eq⟩ := List.mem_iff_getElem.mp hc₁
      obtain ⟨k₂, hk₂, hc₂_eq⟩ := List.mem_iff_getElem.mp hc₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hd := List.pairwise_iff_getElem.mp hpair k₁ k₂ hk₁ hk₂ hlt
        rw [hc₁_eq, hc₂_eq] at hd; exact hd hi₁ hi₂
      · exact hne (hc₁_eq.symm.trans hc₂_eq)
      · have hd := List.pairwise_iff_getElem.mp hpair k₂ k₁ hk₂ hk₁ hgt
        rw [hc₁_eq, hc₂_eq] at hd; exact hd hi₂ hi₁
    · intro i; simp only [Finset.mem_univ, List.mem_toFinset, mem_pathNodes_iff, true_iff]
      have hi_p : i ∈ p := mem_pathNodes_iff.mp (by rw [hp_nodes]; exact Finset.mem_univ i)
      rw [← hchunks_flat j, List.mem_flatten] at hi_p; exact hi_p
  let tailStart : Fin κ → ℕ := fun j ↦ if j.1 = 0 then κ else j.1
  have hchunks_nonempty : ∀ j : Fin κ, chunks j ≠ [] := fun j h ↦
    hp_ne (by simpa [h] using (hchunks_flat j).symm)
  have htail_eq : ∀ j : Fin κ, (chunks j).tail = splitEvery κ hκ (p.drop (tailStart j)) :=
    fun j ↦ by
    dsimp [chunks, tailStart]; split_ifs
    · exact splitEvery_tail_eq κ hκ hp_ne
    · simp
  have hbound_j : ∀ j : Fin κ, ∑ c ∈ (chunks j).toFinset, routeLen x c ≤
      routeLen x p + 2 * ∑ i : Fin n with p.idxOf i % κ = j.1, ‖x i‖ := by
    intro j; rw [List.sum_toFinset _ (hchunks_nodup j)]
    cases hcj : chunks j with
    | nil => exact absurd hcj (hchunks_nonempty j)
    | cons c₀ rest =>
      have hrest_ne : ∀ c ∈ rest, c ≠ [] := fun c hc ↦
        hchunks_ne j c (by rw [hcj]; exact List.mem_cons_of_mem c₀ hc)
      have hsum_le := sum_routeLen_chunks_le x c₀ rest
        (hchunks_ne j c₀ (by rw [hcj]; exact List.mem_cons_self)) hrest_ne
      rw [← hcj, hchunks_flat j] at hsum_le
      have hrest_eq : rest = splitEvery κ hκ (p.drop (tailStart j)) := by
        have := htail_eq j; rw [hcj, List.tail_cons] at this; exact this
      let headsList := rest.attach.map fun ⟨c, hc⟩ ↦ c.head (hrest_ne c hc)
      have hheads_nodup : headsList.Nodup := nodup_heads_of_flatten_nodup rest hrest_ne (by
        have hflat := hchunks_flat j; rw [hcj, List.flatten_cons] at hflat
        exact (List.nodup_append.mp (by rw [hflat]; exact hp_nodup)).2.1)
      have hheads_sum : (headsList.map fun i ↦ ‖x i‖).sum = ∑ i ∈ headsList.toFinset, ‖x i‖ :=
        (List.sum_toFinset _ hheads_nodup).symm
      have hheads_sub : headsList.toFinset ⊆
          Finset.univ.filter (fun i : Fin n ↦ p.idxOf i % κ = j.1) := by
        intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; rcases hi with ⟨⟨c, hc⟩, _, rfl⟩
        have hmod := (splitEvery_mem_head_idxOf_mod κ hκ p hp_nodup (tailStart j) c
          (hrest_eq ▸ hc) (hrest_ne c hc)).2
        have hts_mod : tailStart j % κ = j.1 := by
          dsimp [tailStart]; split_ifs
          · simp [*]
          · exact Nat.mod_eq_of_lt j.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod.trans hts_mod⟩
      have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hheads_sub
        (fun _ _ _ ↦ norm_nonneg _) (f := fun i ↦ ‖x i‖)
      have hmap_sum : (rest.attach.map fun ⟨c, hc⟩ ↦ ‖x (c.head (hrest_ne c hc))‖).sum =
          (headsList.map fun i ↦ ‖x i‖).sum := by dsimp [headsList]; rw [List.map_map]; rfl
      have hcons_sum : ((c₀ :: rest).map (routeLen x)).sum =
          routeLen x c₀ + (rest.map (routeLen x)).sum := List.sum_cons
      linarith
  have hsum_avg : ∑ j : Fin κ, ∑ c ∈ (chunks j).toFinset, routeLen x c ≤
      (κ : ℝ) * routeLen x p + 2 * ∑ i : Fin n, ‖x i‖ := by
    calc ∑ j : Fin κ, ∑ c ∈ (chunks j).toFinset, routeLen x c ≤
          ∑ j : Fin κ, (routeLen x p + 2 * ∑ i : Fin n with p.idxOf i % κ = j.1, ‖x i‖) :=
        Finset.sum_le_sum fun j _ ↦ hbound_j j
      _ = (κ : ℝ) * routeLen x p +
          2 * ∑ j : Fin κ, ∑ i : Fin n with p.idxOf i % κ = j.1, ‖x i‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
      _ = (κ : ℝ) * routeLen x p + 2 * ∑ i : Fin n, ‖x i‖ := by
        congr 2
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin κ)))
          (g := fun i : Fin n ↦ (⟨p.idxOf i % κ, Nat.mod_lt _ hκ⟩ : Fin κ))
          (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ ‖x i‖)
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl) hfib
        ext i; simp [Fin.ext_iff]
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin κ))
    (fun j ↦ ∑ c ∈ (chunks j).toFinset, routeLen x c) ⟨⟨0, hκ⟩, Finset.mem_univ _⟩
  have hj₀_bound : (κ : ℝ) * ∑ c ∈ (chunks j₀).toFinset, routeLen x c ≤
      ∑ j : Fin κ, ∑ c ∈ (chunks j).toFinset, routeLen x c := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin κ))) fun j hj ↦ hj₀ j hj
  have hle_tight : ∑ c ∈ (chunks j₀).toFinset, routeLen x c ≤
      (2 / (κ : ℝ)) * ∑ i : Fin n, ‖x i‖ + routeLen x p := by
    rw [← mul_le_mul_iff_right₀ hκ_pos, show (κ : ℝ) * ((2 / (κ : ℝ)) * ∑ i : Fin n, ‖x i‖ +
        routeLen x p) = (κ : ℝ) * routeLen x p + 2 * ∑ i : Fin n, ‖x i‖ from by
      field_simp [hκ_pos.ne']; ring]
    exact hj₀_bound.trans hsum_avg
  exact ⟨(chunks j₀).toFinset, hchunks_feas j₀, hle_tight⟩

/-- Haimovich--Rinnooy Kan tour-splitting upper bound for the CVRP. -/
theorem cvrpOptValue_le_of_tour {n : ℕ} (x : Fin n → Euc2) {κ : ℕ} (hκ : 1 ≤ κ)
    {p : List (Fin n)} (hp_nodup : p.Nodup) (hp_nodes : pathNodes p = Finset.univ) :
    cvrpOptValue x κ ≤ (2 / (κ : ℝ)) * ∑ i : Fin n, ‖x i‖ + routeLen x p := by
  obtain ⟨π, hπ, hbound⟩ := exists_isCVRPFeasible_le_of_tour x hκ hp_nodup hp_nodes
  exact (cvrpOptValue_le_of_isCVRPFeasible x hπ).trans hbound

end CVRP

/-! ### 4. SDVRP formulation and deterministic Haimovich--Rinnooy Kan bounds -/

section SDVRP

/-- A list of routes `routes : List (List (Fin n))` together with delivery quantities `y` is a
feasible SDVRP solution for demands `dem` and capacity `Q` if every route is nonempty and `Nodup`,
every customer is visited by at least one route, deliveries are nonnegative, supported on route
members, fulfill each customer's demand, and respect capacity `Q` on each route. -/
@[expose] def IsSDVRPSolution (n : ℕ) (dem : Fin n → ℝ) (Q : ℝ)
    (routes : List (List (Fin n))) (y : Fin routes.length → Fin n → ℝ) : Prop :=
  (∀ p ∈ routes, p ≠ [] ∧ p.Nodup) ∧ (∀ i : Fin n, ∃ k : Fin routes.length, i ∈ routes[k]) ∧
  (∀ k i, 0 ≤ y k i) ∧ (∀ k i, i ∉ routes[k] → y k i = 0) ∧
  (∀ i, ∑ k : Fin routes.length, y k i = dem i) ∧ (∀ k : Fin routes.length, ∑ i : Fin n, y k i ≤ Q)

lemma isSDVRPSolution_iff (n : ℕ) (dem : Fin n → ℝ) (Q : ℝ) (routes : List (List (Fin n)))
    (y : Fin routes.length → Fin n → ℝ) :
    IsSDVRPSolution n dem Q routes y ↔
      (∀ p ∈ routes, p ≠ [] ∧ p.Nodup) ∧ (∀ i : Fin n, ∃ k : Fin routes.length, i ∈ routes[k]) ∧
      (∀ k i, 0 ≤ y k i) ∧ (∀ k i, i ∉ routes[k] → y k i = 0) ∧
      (∀ i, ∑ k : Fin routes.length, y k i = dem i) ∧
      (∀ k : Fin routes.length, ∑ i : Fin n, y k i ≤ Q) := Iff.rfl

/-- Optimal objective value of the SDVRP on Euclidean locations `x : Fin n → Euc2`, demands
`dem : Fin n → ℝ`, and capacity `Q : ℝ`. -/
@[expose] noncomputable def sdvrpOptValue {n : ℕ} (x : Fin n → Euc2) (dem : Fin n → ℝ) (Q : ℝ) :
    ℝ :=
  sInf {cost : ℝ | ∃ routes y, IsSDVRPSolution n dem Q routes y ∧
    cost = (routes.map (routeLen x)).sum}

lemma sdvrpOptValue_def {n : ℕ} (x : Fin n → Euc2) (dem : Fin n → ℝ) (Q : ℝ) :
    sdvrpOptValue x dem Q =
      sInf {cost : ℝ | ∃ routes y, IsSDVRPSolution n dem Q routes y ∧
        cost = (routes.map (routeLen x)).sum} := rfl

/-- The SDVRP optimal value is always nonnegative. -/
theorem sdvrpOptValue_nonneg {n : ℕ} (x : Fin n → Euc2) (dem : Fin n → ℝ) (Q : ℝ) :
    0 ≤ sdvrpOptValue x dem Q := by
  refine Real.sInf_nonneg ?_; rintro _ ⟨routes, _, _, rfl⟩
  exact List.sum_nonneg fun _ hr ↦ by
    rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; exact routeLen_nonneg x q

/-- Any feasible SDVRP solution gives an upper bound on `sdvrpOptValue`. -/
theorem sdvrpOptValue_le_of_isSDVRPSolution {n : ℕ} (x : Fin n → Euc2) {dem : Fin n → ℝ} {Q : ℝ}
    {routes : List (List (Fin n))} {y : Fin routes.length → Fin n → ℝ}
    (h : IsSDVRPSolution n dem Q routes y) :
    sdvrpOptValue x dem Q ≤ (routes.map (routeLen x)).sum := by
  refine csInf_le ⟨0, ?_⟩ ⟨routes, y, h, rfl⟩
  rintro _ ⟨routes', _, _, rfl⟩; exact List.sum_nonneg fun _ hr ↦ by
    rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; exact routeLen_nonneg x q

private lemma sum_getElem_eq_sum_map {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ k : Fin l.length, f l[k.1]) = (l.map f).sum := by
  induction l with | nil => simp | cons a as ih => simp [Fin.sum_univ_succ, ih]

private lemma sum_listAt_fin {n : ℕ} {p : List (Fin n)} (hp_nodup : p.Nodup) (hp_len : p.length = n)
    (hp_mem : ∀ i : Fin n, i ∈ p) (d₀ : Fin n) (g : Fin n → ℝ) :
    ∑ j : Fin n, g (listAt p d₀ j.1) = ∑ i : Fin n, g i := by
  refine Finset.sum_bij (fun j _ ↦ listAt p d₀ j.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ j₂ _ _ heq ↦ by
      rw [listAt_eq (by omega), listAt_eq (by omega)] at heq
      exact Fin.ext (hp_nodup.getElem_inj_iff.mp heq))
    (fun i _ ↦ ⟨⟨p.idxOf i, by have := List.idxOf_lt_length_of_mem (hp_mem i); omega⟩,
      Finset.mem_univ _, by
        rw [listAt_eq (List.idxOf_lt_length_of_mem (hp_mem i))]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hp_mem i))⟩) (fun _ _ ↦ rfl)

private lemma sum_map_flatMap_eq {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction l with | nil => simp | cons a as ih => simp [List.flatMap_cons, ih]

private lemma sum_map_finRange {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange n), List.toFinset_finRange]

private lemma singletonRep_count {n : ℕ} (mult : Fin n → ℕ) (i : Fin n) (c : ℝ) :
    (((List.finRange n).flatMap (fun j ↦ List.replicate (mult j) [j])).map
      (fun r ↦ if r = [i] then c else 0)).sum = (mult i : ℝ) * c := by
  rw [sum_map_flatMap_eq]
  have hrep : ∀ j : Fin n,
      ((List.replicate (mult j) [j]).map (fun r ↦ if r = [i] then c else 0)).sum =
        if j = i then (mult i : ℝ) * c else 0 := fun j ↦ by
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, show [j] ≠ [i] from fun h ↦ hij (by simpa using h)]
  rw [List.map_congr_left (f := fun j ↦ ((List.replicate (mult j) [j]).map
      (fun r ↦ if r = [i] then c else 0)).sum) fun j _ ↦ hrep j, sum_map_finRange]; simp

private lemma singletonRep_cost {n : ℕ} (x : Fin n → Euc2) (mult : Fin n → ℕ) :
    (((List.finRange n).flatMap (fun j ↦ List.replicate (mult j) [j])).map (routeLen x)).sum =
      ∑ i : Fin n, (mult i : ℝ) * (2 * ‖x i‖) := by
  rw [sum_map_flatMap_eq, List.map_congr_left
      (f := fun j ↦ ((List.replicate (mult j) [j]).map (routeLen x)).sum) fun j _ ↦ by
      rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, routeLen_singleton],
    sum_map_finRange]

/-- For `0 < Q` and nonnegative demands, there always exists a feasible SDVRP solution (built
from singleton routes). -/
theorem exists_isSDVRPSolution {n : ℕ} {dem : Fin n → ℝ} {Q : ℝ} (hQ : 0 < Q)
    (hdem : ∀ i : Fin n, 0 ≤ dem i) :
    ∃ routes y, IsSDVRPSolution n dem Q routes y := by
  let mult : Fin n → ℕ := fun i ↦ max 1 (Nat.ceil (dem i / Q))
  let routes := (List.finRange n).flatMap (fun i ↦ List.replicate (mult i) [i])
  let y : Fin routes.length → Fin n → ℝ := fun k i ↦
    if routes[k.1] = [i] then dem i / (mult i : ℝ) else 0
  have hmult_pos : ∀ i : Fin n, (0 : ℝ) < (mult i : ℝ) := fun i ↦ by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hy_sum_i : ∀ i : Fin n, ∑ k : Fin routes.length, y k i = dem i := fun i ↦ by
    have h1 : ∑ k : Fin routes.length, y k i = (dem i / (mult i : ℝ)) *
        ∑ k : Fin routes.length, if routes[k.1] = [i] then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [y]; split_ifs <;> ring
    rw [h1, sum_getElem_eq_sum_map routes (fun r ↦ if r = [i] then (1 : ℝ) else 0),
      singletonRep_count mult i 1, mul_one]; field_simp [(hmult_pos i).ne']
  have hy_cap : ∀ k : Fin routes.length, ∑ i : Fin n, y k i ≤ Q := fun k ↦ by
    have hmem := List.getElem_mem k.2
    simp only [routes, List.mem_flatMap, List.mem_replicate] at hmem
    rcases hmem with ⟨i₀, _, _, hi₀⟩
    have hi₀' : routes[k.1] = [i₀] := hi₀
    have hsum : ∑ i : Fin n, y k i = dem i₀ / (mult i₀ : ℝ) := by
      rw [Finset.sum_eq_single i₀]
      · simp [y, hi₀']
      · intro i _ hne
        have hne' : routes[k.1] ≠ [i] := by rw [hi₀']; intro h; exact hne (by simpa using h.symm)
        simp [y, hne']
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum, div_le_iff₀ (hmult_pos i₀)]
    have hceil : dem i₀ / Q ≤ (mult i₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    linarith [(div_le_iff₀ hQ).mp hceil]
  refine ⟨routes, y, fun r hr ↦ by
      simp only [routes, List.mem_flatMap, List.mem_replicate] at hr
      rcases hr with ⟨i, _, _, rfl⟩; exact ⟨List.cons_ne_nil i [], List.nodup_singleton i⟩,
    fun i ↦ by
      have hmem_r : [i] ∈ routes := List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_replicate.mpr ⟨by positivity, rfl⟩⟩
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem_r
      exact ⟨⟨k, hk⟩, by change i ∈ routes[k]; rw [hkeq]; exact List.mem_cons_self⟩,
    fun k i ↦ by by_cases h : routes[k.1] =
      [i] <;> simp [y, h, div_nonneg (hdem i) (hmult_pos i).le],
    fun k i hnot ↦ by
      dsimp [y]; split_ifs with h <;> [exact absurd (h ▸ List.mem_cons_self) hnot; rfl],
    hy_sum_i, hy_cap⟩

/-- Haimovich--Rinnooy Kan radial lower bound for the SDVRP. -/
theorem sdvrpOptValue_ge_radial {n : ℕ} (x : Fin n → Euc2) {dem : Fin n → ℝ} {Q : ℝ}
    (hQ : 0 < Q) (hdem : ∀ i : Fin n, 0 ≤ dem i) :
    (2 / Q) * ∑ i : Fin n, dem i * ‖x i‖ ≤ sdvrpOptValue x dem Q := by
  obtain ⟨routes₀, y₀, h₀⟩ := exists_isSDVRPSolution hQ hdem
  refine le_csInf ⟨_, routes₀, y₀, h₀, rfl⟩ ?_; rintro _ ⟨routes, y, hsol, rfl⟩
  rcases hsol with ⟨_, _, hy_nonneg, hy_not_mem, hy_sum, hy_cap⟩
  have hroute : ∀ k : Fin routes.length,
      2 * ∑ i : Fin n, y k i * ‖x i‖ ≤ Q * routeLen x routes[k.1] := fun k ↦ by
    have hterm : ∀ i : Fin n, 2 * (y k i * ‖x i‖) ≤ y k i * routeLen x routes[k.1] := fun i ↦ by
      by_cases hi : i ∈ routes[k.1]
      · rw [show 2 * (y k i * ‖x i‖) = y k i * (2 * ‖x i‖) by ring]
        exact mul_le_mul_of_nonneg_left (two_mul_norm_le_routeLen x hi) (hy_nonneg k i)
      · rw [hy_not_mem k i hi]; simp
    calc 2 * ∑ i : Fin n, y k i * ‖x i‖ = ∑ i : Fin n, 2 * (y k i * ‖x i‖) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, y k i * routeLen x routes[k.1] := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin n, y k i) * routeLen x routes[k.1] := (Finset.sum_mul _ _ _).symm
      _ ≤ Q * routeLen x routes[k.1] := mul_le_mul_of_nonneg_right (hy_cap k) (routeLen_nonneg x _)
  have hcomm :
      ∑ i : Fin n, dem i * ‖x i‖ = ∑ k : Fin routes.length, ∑ i : Fin n, y k i * ‖x i‖ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hy_sum i]
  have hsum_all : 2 * ∑ i : Fin n, dem i * ‖x i‖ ≤ Q * (routes.map (routeLen x)).sum := by
    rw [hcomm, ← sum_getElem_eq_sum_map routes (routeLen x), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hroute k
  rw [show (2 / Q) * ∑ i : Fin n, dem i * ‖x i‖ = (2 * ∑ i : Fin n, dem i * ‖x i‖) / Q by ring,
    div_le_iff₀ hQ]; linarith

private noncomputable def intervalOverlap (a b c d : ℝ) : ℝ :=
  max 0 (min b d - max a c)

private lemma intervalOverlap_symm (a b c d : ℝ) :
    intervalOverlap a b c d = intervalOverlap c d a b := by
  simp only [intervalOverlap, min_comm b d, max_comm a c]

private lemma intervalOverlap_eq_clamp_sub {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    intervalOverlap a b c d = max c (min d b) - max c (min d a) := by
  simp only [intervalOverlap, min_def, max_def]; split_ifs <;> linarith

private lemma sdvrpSplit_route_bound {n : ℕ} (x : Fin n → Euc2) {p : List (Fin n)} {d : Fin n}
    (hp_len : 0 < p.length) (K : ℕ) (hK : 1 ≤ K) (f l : ℕ → ℕ)
    (hfl : ∀ r < K, f r ≤ l r ∧ l r < p.length)
    (hstep : ∀ r, r + 1 < K → l r ≤ f (r + 1)) :
    ∑ r ∈ Finset.range K, routeLen x ((p.drop (f r)).take (l r + 1 - f r)) ≤
      routeLen x p + ∑ r ∈ Finset.Ico 1 K, 2 * ‖x (listAt p d (f r))‖ := by
  have hp_ne : p ≠ [] := List.length_pos_iff_ne_nil.mp hp_len
  have hpref : ∀ m : ℕ, 1 ≤ m → m ≤ K →
      ∑ r ∈ Finset.range m, routeLen x ((p.drop (f r)).take (l r + 1 - f r)) ≤
        ‖x (listAt p d 0)‖ + pathFlow (eucMetricCost x).cost (p.take (l (m - 1) + 1)) +
          ‖x (listAt p d (l (m - 1)))‖ + ∑ r ∈ Finset.Ico 1 m, 2 * ‖x (listAt p d (f r))‖ := by
    intro m hm1 hmK; induction m with
    | zero => omega
    | succ m' ih =>
      rcases eq_or_lt_of_le hm1 with hm_eq | hm_lt
      · have hm0 : m' = 0 := by omega
        subst hm0; simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Nat.sub_self]
        rw [Finset.range_one, Finset.sum_singleton]
        have hfl0 := hfl 0 hK; have hrl0 := routeLen_slice_eq x (d := d) hfl0.1 hfl0.2
        have hsub := norm_listAt_sub_listAt_le_pathFlow_slice x (d := d) (Nat.zero_le (f 0))
          (lt_of_le_of_lt hfl0.1 hfl0.2)
        have htri := euc2_tri_left (x (listAt p d (f 0))) (x (listAt p d 0))
        have htake := pathFlow_take_add_slice (eucMetricCost x) p hfl0.1 hfl0.2
        rw [show (p.drop 0).take (f 0 + 1 - 0) = p.take (f 0 + 1) from by simp] at hsub; linarith
      · have hm'1 : 1 ≤ m' := by omega
        have hih := ih hm'1 (by omega)
        have hstep_m' : l (m' - 1) ≤ f m' := by
          simpa [Nat.sub_add_cancel hm'1] using hstep (m' - 1) (by omega)
        have hfl_m' := hfl m' (by omega)
        have hq_len := routeLen_slice_eq x (d := d) hfl_m'.1 hfl_m'.2
        have hf_lt : f m' < p.length := lt_of_le_of_lt hfl_m'.1 hfl_m'.2
        have hgap := norm_listAt_sub_listAt_le_pathFlow_slice x (d := d) hstep_m' hf_lt
        have htri_gap := euc2_tri_right (x (listAt p d (l (m' - 1)))) (x (listAt p d (f m')))
        have hflow1 := pathFlow_take_add_slice (eucMetricCost x) p hstep_m' hf_lt
        have hflow2 := pathFlow_take_add_slice (eucMetricCost x) p hfl_m'.1 hfl_m'.2
        rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top hm'1, Nat.add_sub_cancel]; linarith
  have hmain := hpref K hK le_rfl; have hfl_last := hfl (K - 1) (by omega)
  have hl_le_end : l (K - 1) ≤ p.length - 1 := by omega
  have hend_lt : p.length - 1 < p.length := by omega
  have htail_norm := norm_listAt_sub_listAt_le_pathFlow_slice x (d := d) hl_le_end hend_lt
  rw [Nat.sub_add_cancel hp_len] at htail_norm
  have htail_flow := pathFlow_take_add_slice (eucMetricCost x) p hl_le_end hend_lt
  rw [Nat.sub_add_cancel hp_len, List.take_length] at htail_flow
  have htri_end := euc2_tri_right (x (listAt p d (l (K - 1)))) (x (listAt p d (p.length - 1)))
  have hroute_p : routeLen x p =
      ‖x (listAt p d 0)‖ + pathFlow (eucMetricCost x).cost p + ‖x (listAt p d (p.length - 1))‖ := by
    cases hp : p with
    | nil => exact absurd hp hp_ne
    | cons a as =>
      have hl : listAt (a :: as) d ((a :: as).length - 1) =
          (a :: as).getLast (List.cons_ne_nil a as) := by
        rw [listAt_eq (by simp), List.getLast_eq_getElem]
      rw [show listAt (a :: as) d 0 = a from by simp [listAt], hl]; rfl
  linarith

private lemma sdvrp_shift_bound {n : ℕ} (x : Fin n → Euc2) (rem : Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (hrem0 : ∀ i, 0 ≤ rem i) {p : List (Fin n)} (hp_nodup : p.Nodup) (hp_len : p.length = n)
    (hp_mem : ∀ i : Fin n, i ∈ p) (hD_pos : 0 < ∑ i : Fin n, rem i) (hn_pos : 0 < n)
    (d₀ : Fin n) (t : ℝ) (ht0 : 0 < t) (htQ : t ≤ Q) :
    ∃ (remRoutes : List (List (Fin n))) (remY : Fin remRoutes.length → Fin n → ℝ)
      (K : ℕ) (f : ℕ → ℕ),
      (∀ q ∈ remRoutes, q ≠ [] ∧ q.Nodup) ∧
      (∀ i : Fin n, ∃ k : Fin remRoutes.length, i ∈ remRoutes[k.1]) ∧
      (∀ k i, 0 ≤ remY k i) ∧
      (∀ k i, i ∉ remRoutes[k.1] → remY k i = 0) ∧
      (∀ i, ∑ k : Fin remRoutes.length, remY k i = rem i) ∧
      (∀ k : Fin remRoutes.length, ∑ i : Fin n, remY k i ≤ Q) ∧
      (∀ r ∈ Finset.Ico 1 K, f r < n ∧
        (∑ j ∈ Finset.range (f r), rem (listAt p d₀ j)) ≤ t + ((r - 1 : ℕ) : ℝ) * Q ∧
        t + ((r - 1 : ℕ) : ℝ) * Q < ∑ j ∈ Finset.range (f r + 1), rem (listAt p d₀ j)) ∧
      ((remRoutes.map (routeLen x)).sum ≤
        2 * routeLen x p + ∑ r ∈ Finset.Ico 1 K, 2 * ‖x (listAt p d₀ (f r))‖) := by
  let d : ℕ → ℝ := fun j ↦ if j < n then rem (listAt p d₀ j) else 0
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, d j
  have hd0 : ∀ j, 0 ≤ d j := fun j ↦ by dsimp [d]; split_ifs <;> [exact hrem0 _; exact le_rfl]
  have hS_mono : Monotone S := fun _ _ hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ hd0 _
  have hS_zero : S 0 = 0 := by simp [S]
  have hS_n : S n = ∑ i : Fin n, rem i := by
    calc S n = ∑ j : Fin n, d j.1 := (Fin.sum_univ_eq_sum_range d n).symm
      _ = ∑ j : Fin n, rem (listAt p d₀ j.1) := Finset.sum_congr rfl fun j _ ↦ by simp [d, j.2]
      _ = ∑ i : Fin n, rem i := sum_listAt_fin hp_nodup hp_len hp_mem d₀ rem
  set D : ℝ := ∑ i : Fin n, rem i; set K : ℕ := Nat.ceil ((D - t) / Q) + 1
  have hK : 1 ≤ K := Nat.le_add_left 1 _
  let pt : ℕ → ℝ := fun r ↦ if r = 0 then 0 else min D (t + ((r - 1 : ℕ) : ℝ) * Q)
  have hpt0 : pt 0 = 0 := rfl
  have hptK : pt K = D := by
    rw [show pt K = min D (t + ((K - 1 : ℕ) : ℝ) * Q) by simp [pt], min_eq_left_iff]
    by_cases hDt : D ≤ t
    · have hc0 : Nat.ceil ((D - t) / Q) = 0 :=
        Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hQ.le)
      simp [K, hc0, hDt]
    · have hmul : D - t ≤ (Nat.ceil ((D - t) / Q) : ℝ) * Q := (div_le_iff₀ hQ).mp (Nat.le_ceil _)
      rw [show K - 1 = Nat.ceil ((D - t) / Q) from by omega]; linarith
  have hpt_exact : ∀ r : ℕ, 1 ≤ r → r < K → pt r = t + ((r - 1 : ℕ) : ℝ) * Q ∧ pt r < D := by
    intro r hr1 hrK
    have hlt_div : ((r - 1 : ℕ) : ℝ) < (D - t) / Q := by
      by_contra hge
      exact absurd (Nat.ceil_le.mpr (not_lt.mp hge)) (not_le.mpr (by omega : r - 1 < _))
    have hltD : t + ((r - 1 : ℕ) : ℝ) * Q < D := by linarith [(lt_div_iff₀ hQ).mp hlt_div]
    have hpt_eq : pt r = t + ((r - 1 : ℕ) : ℝ) * Q := by
      have hr0 : r ≠ 0 := by omega
      simp only [pt, hr0, ↓reduceIte, min_eq_right hltD.le]
    exact ⟨hpt_eq, hpt_eq ▸ hltD⟩
  have hpt_lt : ∀ r : ℕ, r < K → pt r < pt (r + 1) := fun r hr ↦ by
    cases r with
    | zero => simp [pt, hD_pos, ht0]
    | succ r' =>
      obtain ⟨h1, h2⟩ := hpt_exact (r' + 1) (Nat.succ_pos _) hr
      have hpt2 : pt (r' + 1 + 1) = min D (t + ((r' + 1 : ℕ) : ℝ) * Q) := by simp [pt]
      rw [h1] at h2; rw [h1, hpt2]; refine lt_min h2 ?_
      have hcast : ((r' + 1 - 1 : ℕ) : ℝ) < ((r' + 1 : ℕ) : ℝ) := by
        rw [show ((r' + 1 - 1 : ℕ) : ℝ) = (r' : ℝ) by simp]; exact_mod_cast Nat.lt_succ_self r'
      nlinarith
  have hpt_step_le : ∀ r : ℕ, r < K → pt (r + 1) - pt r ≤ Q := fun r hr ↦ by
    cases r with
    | zero => simp [pt, htQ]
    | succ r' =>
      obtain ⟨h1, _⟩ := hpt_exact (r' + 1) (Nat.succ_pos _) hr
      have hle : pt (r' + 1 + 1) ≤ t + ((r' + 1 : ℕ) : ℝ) * Q := by simp [pt]
      have hcast : ((r' + 1 : ℕ) : ℝ) - ((r' + 1 - 1 : ℕ) : ℝ) = 1 := by simp
      rw [h1]; nlinarith
  have hpt_nonneg : ∀ r : ℕ, 0 ≤ pt r := fun r ↦ by
    have hr_nonneg : 0 ≤ t + ((r - 1 : ℕ) : ℝ) * Q := by positivity
    by_cases hr : r = 0 <;> simp [pt, hr, hD_pos.le, hr_nonneg]
  have hpt_le_D : ∀ r : ℕ, pt r ≤ D := fun r ↦ by by_cases hr : r = 0 <;> simp [pt, hr, hD_pos.le]
  let ov : ℕ → ℕ → ℝ := fun r j ↦ intervalOverlap (pt r) (pt (r + 1)) (S j) (S (j + 1))
  have hov_nonneg : ∀ r j, 0 ≤ ov r j := fun _ _ ↦ le_max_left 0 _
  have hov_sum_r : ∀ j < n, ∑ r ∈ Finset.range K, ov r j = d j := fun j hjn ↦ by
    rw [Finset.sum_congr rfl fun r hr ↦ intervalOverlap_eq_clamp_sub
        (hpt_lt r (Finset.mem_range.mp hr)).le (hS_mono (Nat.le_succ j)),
      Finset.sum_range_sub (fun r ↦ max (S j) (min (S (j + 1)) (pt r))), hpt0, hptK,
      min_eq_left (by rw [← hS_n]; exact hS_mono (by omega)),
      max_eq_right (hS_mono (Nat.le_succ j)),
      min_eq_right (by rw [← hS_zero]; exact hS_mono (Nat.zero_le _)),
      max_eq_left (by rw [← hS_zero]; exact hS_mono (Nat.zero_le _))]
    simp only [S, Finset.sum_range_succ, add_sub_cancel_left]
  have hov_sum_j : ∀ r < K, ∑ j ∈ Finset.range n, ov r j = pt (r + 1) - pt r := fun r hr ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ (intervalOverlap_symm (pt r) (pt (r + 1)) (S j)
        (S (j + 1))).trans
        (intervalOverlap_eq_clamp_sub (hS_mono (Nat.le_succ j)) (hpt_lt r hr).le),
      Finset.sum_range_sub (fun j ↦ max (pt r) (min (pt (r + 1)) (S j))), hS_zero, hS_n,
      min_eq_left (hpt_le_D (r + 1)), max_eq_right (hpt_lt r hr).le,
      min_eq_right (hpt_nonneg (r + 1)), max_eq_left (hpt_nonneg r)]
  let act : ℕ → Finset ℕ := fun r ↦ (Finset.range n).filter (fun j ↦ 0 < ov r j)
  have hact_ne : ∀ r < K, (act r).Nonempty := fun r hr ↦ by
    by_contra hno
    have hzero : ∑ j ∈ Finset.range n, ov r j = 0 := Finset.sum_eq_zero fun j hj ↦
      le_antisymm (not_lt.mp fun hp ↦ hno ⟨j, Finset.mem_filter.mpr ⟨hj, hp⟩⟩) (hov_nonneg r j)
    rw [hov_sum_j r hr] at hzero; linarith [hpt_lt r hr]
  let f : ℕ → ℕ := fun r ↦ if hr : r < K then (act r).min' (hact_ne r hr) else 0
  let l : ℕ → ℕ := fun r ↦ if hr : r < K then (act r).max' (hact_ne r hr) else 0
  have hf_mem : ∀ r, (hr : r < K) → f r ∈ act r := fun r hr ↦ by
    simp only [f, hr, ↓reduceDIte]; exact Finset.min'_mem _ (hact_ne r hr)
  have hl_mem : ∀ r, (hr : r < K) → l r ∈ act r := fun r hr ↦ by
    simp only [l, hr, ↓reduceDIte]; exact Finset.max'_mem _ (hact_ne r hr)
  have hfl : ∀ r < K, f r ≤ l r ∧ l r < p.length := fun r hr ↦ by
    have hl_lt : l r < n := Finset.mem_range.mp (Finset.mem_filter.mp (hl_mem r hr)).1
    refine ⟨?_, by omega⟩
    simpa only [f, l, hr, ↓reduceDIte] using
      Finset.min'_le (act r) ((act r).max' (hact_ne r hr)) (Finset.max'_mem _ (hact_ne r hr))
  have hf_bounds : ∀ r < K, f r < n ∧ S (f r) ≤ pt r ∧ pt r < S (f r + 1) := fun r hr ↦ by
    have hmem := Finset.mem_filter.mp (hf_mem r hr)
    have hdiff : 0 < min (pt (r + 1)) (S (f r + 1)) - max (pt r) (S (f r)) :=
      (lt_max_iff.mp hmem.2).resolve_left (lt_irrefl 0)
    refine ⟨Finset.mem_range.mp hmem.1, ?_, by
      linarith [min_le_right (pt (r + 1)) (S (f r + 1)), le_max_left (pt r) (S (f r))]⟩
    by_contra hgt; push Not at hgt
    have hf_pos : 0 < f r := Nat.pos_of_ne_zero fun h0 ↦ by
      have := hS_zero ▸ hpt_nonneg r; rw [h0] at hgt; linarith
    let cand := (Finset.range (f r)).filter (fun k ↦ S k ≤ pt r)
    have hcand_ne : cand.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf_pos, hS_zero ▸ hpt_nonneg r⟩⟩
    let j₀ := cand.max' hcand_ne
    have hj₀_mem := Finset.mem_filter.mp (Finset.max'_mem cand hcand_ne)
    have hj₀_lt : j₀ < f r := Finset.mem_range.mp hj₀_mem.1
    have hj₀_gt : pt r < S (j₀ + 1) := by
      by_cases hlt' : j₀ + 1 < f r
      · by_contra hle'; exact absurd (Finset.le_max' cand (j₀ + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', not_lt.mp hle'⟩)) (by omega)
      · rw [show j₀ + 1 = f r from by omega]; exact hgt
    have hj₀_ov : 0 < ov r j₀ := by
      dsimp [ov, intervalOverlap]; rw [lt_max_iff]; refine Or.inr ?_
      rw [max_eq_left hj₀_mem.2]; linarith [lt_min (hpt_lt r hr) hj₀_gt]
    have hmin_le : (act r).min' (hact_ne r hr) ≤ j₀ := Finset.min'_le (act r) j₀
      (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_trans hj₀_lt (Finset.mem_range.mp hmem.1)), hj₀_ov⟩)
    have hfr_eq : f r = (act r).min' (hact_ne r hr) := by simp [f, hr]
    omega
  have hl_bounds : ∀ r < K, S (l r) < pt (r + 1) ∧ pt (r + 1) ≤ S (l r + 1) := fun r hr ↦ by
    have hmem := Finset.mem_filter.mp (hl_mem r hr)
    have hdiff : 0 < min (pt (r + 1)) (S (l r + 1)) - max (pt r) (S (l r)) :=
      (lt_max_iff.mp hmem.2).resolve_left (lt_irrefl 0)
    refine ⟨by linarith [min_le_left (pt (r + 1)) (S (l r + 1)), le_max_right (pt r) (S (l r))], ?_⟩
    by_contra hlt; push Not at hlt
    have hl_lt : l r < n := Finset.mem_range.mp hmem.1
    have hlt_n : l r + 1 < n := by
      by_contra hge; have heq : l r + 1 = n := by omega
      rw [heq, hS_n] at hlt; linarith [hpt_le_D (r + 1)]
    let cand := (Finset.Ico (l r + 1) n).filter (fun k ↦ pt (r + 1) ≤ S (k + 1))
    have hcand_ne : cand.Nonempty := ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨by omega, by omega⟩, by rw [Nat.sub_add_cancel hn_pos, hS_n]; exact hpt_le_D (r + 1)⟩⟩
    let j₀ := cand.min' hcand_ne
    have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem cand hcand_ne)
    have hj₀_ico := Finset.mem_Ico.mp hj₀_mem.1
    have hj₀_S : S j₀ < pt (r + 1) := by
      by_cases heq : j₀ = l r + 1
      · rw [heq]; exact hlt
      · by_contra hge; exact absurd (Finset.min'_le cand (j₀ - 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
            rw [Nat.sub_add_cancel (by omega)]; exact not_lt.mp hge⟩)) (by omega)
    have hj₀_ov : 0 < ov r j₀ := by
      dsimp [ov, intervalOverlap]; rw [lt_max_iff]; refine Or.inr ?_
      have h3 := max_lt (hpt_lt r hr) hj₀_S
      have h5 := max_lt (lt_of_lt_of_le (hpt_lt r hr) hj₀_mem.2) (lt_of_lt_of_le hj₀_S hj₀_mem.2)
      linarith [lt_min h3 h5]
    have hle_max : j₀ ≤ (act r).max' (hact_ne r hr) := Finset.le_max' (act r) j₀
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀_ico.2, hj₀_ov⟩)
    have hlr_eq : l r = (act r).max' (hact_ne r hr) := by simp [l, hr]
    omega
  have hstep : ∀ r, r + 1 < K → l r ≤ f (r + 1) := fun r hr ↦ by
    have hlt_S := lt_trans (hl_bounds r (by omega)).1 (hf_bounds (r + 1) hr).2.2
    by_contra hgt; push Not at hgt; exact absurd (hS_mono hgt) (not_le.mpr hlt_S)
  let splitRoutes := (List.range K).map (fun r ↦ (p.drop (f r)).take (l r + 1 - f r))
  let remRoutes : List (List (Fin n)) := p :: splitRoutes
  have hremRoutes_len : remRoutes.length = 1 + K := by
    rw [List.length_cons, List.length_map, List.length_range, Nat.add_comm]
  have hrem_ne_nodup : ∀ q ∈ remRoutes, q ≠ [] ∧ q.Nodup := fun q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨List.length_pos_iff_ne_nil.mp (by omega), hp_nodup⟩
    · rcases List.mem_map.mp hq' with ⟨r, hr, rfl⟩; rw [List.mem_range] at hr
      exact ⟨slice_ne_nil (hfl r hr).1 (hfl r hr).2,
        hp_nodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))⟩
  let remY : Fin remRoutes.length → Fin n → ℝ := fun k i ↦
    if k.1 = 0 then 0 else ov (k.1 - 1) (p.idxOf i)
  have hremY_not_mem : ∀ k i, i ∉ remRoutes[k.1] → remY k i = 0 := fun k i hnot ↦ by
    dsimp [remY]; split_ifs with hk0
    · rfl
    · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      have hrK : k.1 - 1 < K := by rw [hremRoutes_len] at k; omega
      have hroute_eq : remRoutes[k.1] =
          (p.drop (f (k.1 - 1))).take (l (k.1 - 1) + 1 - f (k.1 - 1)) := by
        have hk1 := Nat.sub_add_cancel hk_pos
        have h2 := List.getElem_cons_succ p splitRoutes (k.1 - 1) (hk1.symm ▸ k.2)
        simp only [hk1] at h2; rw [h2]; simp [splitRoutes]
      rw [hroute_eq] at hnot; by_contra hne0
      have hidx_lt : p.idxOf i < n := by have := List.idxOf_lt_length_of_mem (hp_mem i); omega
      have hidx_act : p.idxOf i ∈ act (k.1 - 1) := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hidx_lt, lt_of_le_of_ne (hov_nonneg _ _) (Ne.symm hne0)⟩
      have hf_le : f (k.1 - 1) ≤ p.idxOf i := by
        simpa only [f, hrK, ↓reduceDIte] using Finset.min'_le (act (k.1 - 1)) _ hidx_act
      have hl_ge : p.idxOf i ≤ l (k.1 - 1) := by
        simpa only [l, hrK, ↓reduceDIte] using Finset.le_max' (act (k.1 - 1)) _ hidx_act
      refine hnot (List.mem_iff_getElem.mpr ⟨p.idxOf i - f (k.1 - 1), ?_, ?_⟩)
      · rw [List.length_take, List.length_drop]; have := (hfl (k.1 - 1) hrK).2; omega
      · rw [List.getElem_take, List.getElem_drop]; simp_rw [Nat.add_sub_cancel' hf_le]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hp_mem i))
  have hremY_sum_i : ∀ i : Fin n, ∑ k : Fin remRoutes.length, remY k i = rem i := fun i ↦ by
    have hsplit :
        ∑ k : Fin remRoutes.length, remY k i = ∑ r ∈ Finset.range K, ov r (p.idxOf i) := by
      have h1 : ∑ k : Fin remRoutes.length, remY k i = ∑ k ∈ Finset.range (1 + K),
          if hk : k < remRoutes.length then remY ⟨k, hk⟩ i else 0 := by
        rw [← Fin.sum_univ_eq_sum_range, ← hremRoutes_len]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
      rw [h1, Finset.sum_range_add, Finset.sum_range_one, show (if hk : 0 < remRoutes.length
          then remY ⟨0, hk⟩ i else 0) = 0 from by split_ifs <;> simp [remY], zero_add]
      exact Finset.sum_congr rfl fun r hr ↦ by
        simp [remY, show 1 + r < remRoutes.length by
          rw [hremRoutes_len]; exact Nat.add_lt_add_left (Finset.mem_range.mp hr) 1]
    have hidx_lt : p.idxOf i < n := by have := List.idxOf_lt_length_of_mem (hp_mem i); omega
    rw [hsplit, hov_sum_r (p.idxOf i) hidx_lt]
    dsimp [d]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hidx_lt h),
      listAt_eq (List.idxOf_lt_length_of_mem (hp_mem i)),
      List.getElem_idxOf (List.idxOf_lt_length_of_mem (hp_mem i))]
  have hremY_cap : ∀ k : Fin remRoutes.length, ∑ i : Fin n, remY k i ≤ Q := fun k ↦ by
    dsimp [remY]; split_ifs with hk0
    · simp [hQ.le]
    · have hrK : k.1 - 1 < K := by rw [hremRoutes_len] at k; omega
      have hbij : ∑ i : Fin n, ov (k.1 - 1) (p.idxOf i) = ∑ j ∈ Finset.range n, ov (k.1 - 1) j := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine (sum_listAt_fin hp_nodup hp_len hp_mem d₀
          (fun i ↦ ov (k.1 - 1) (p.idxOf i))).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [listAt_eq (by omega), hp_nodup.idxOf_getElem j.1 (by omega)]
      rw [hbij, hov_sum_j (k.1 - 1) hrK]; exact hpt_step_le (k.1 - 1) hrK
  have hcost_bound : (remRoutes.map (routeLen x)).sum ≤
      2 * routeLen x p + ∑ r ∈ Finset.Ico 1 K, 2 * ‖x (listAt p d₀ (f r))‖ := by
    have hsum_rng : (splitRoutes.map (routeLen x)).sum =
        ∑ r ∈ Finset.range K, routeLen x ((p.drop (f r)).take (l r + 1 - f r)) := by
      rw [show splitRoutes.map (routeLen x) =
          (List.range K).map (fun r ↦ routeLen x ((p.drop (f r)).take (l r + 1 - f r))) from by
            simp [splitRoutes, List.map_map, Function.comp_def],
        ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    have hmap_cons : (remRoutes.map (routeLen x)).sum =
        routeLen x p + (splitRoutes.map (routeLen x)).sum := List.sum_cons
    rw [hmap_cons, hsum_rng]
    linarith [sdvrpSplit_route_bound x (d := d₀) (by omega) K hK f l hfl hstep]
  have hf_cond : ∀ r ∈ Finset.Ico 1 K, f r < n ∧
      (∑ j ∈ Finset.range (f r), rem (listAt p d₀ j)) ≤ t + ((r - 1 : ℕ) : ℝ) * Q ∧
      t + ((r - 1 : ℕ) : ℝ) * Q < ∑ j ∈ Finset.range (f r + 1), rem (listAt p d₀ j) := by
    intro r hr; rw [Finset.mem_Ico] at hr; have hfb := hf_bounds r hr.2
    have hS_eq : ∀ k ≤ n, S k = ∑ j ∈ Finset.range k, rem (listAt p d₀ j) := fun k hk ↦
      Finset.sum_congr rfl fun j hj ↦ by simp [d, lt_of_lt_of_le (Finset.mem_range.mp hj) hk]
    rw [(hpt_exact r hr.1 hr.2).1, hS_eq (f r) hfb.1.le, hS_eq (f r + 1) hfb.1] at hfb; exact hfb
  refine ⟨remRoutes, remY, K, f, hrem_ne_nodup,
    fun i ↦ ⟨⟨0, by simp [remRoutes]⟩, by simpa [remRoutes] using hp_mem i⟩,
    fun k i ↦ by dsimp [remY]; split_ifs <;> first | exact le_rfl | exact hov_nonneg _ _,
    hremY_not_mem, hremY_sum_i, hremY_cap, hf_cond, hcost_bound⟩

private lemma sdvrp_combine_full_and_rem {n : ℕ} (x : Fin n → Euc2) {dem : Fin n → ℝ} {Q : ℝ}
    (hQ : 0 < Q) (qFull : Fin n → ℕ) (rem : Fin n → ℝ)
    (hdem_eq : ∀ i : Fin n, (qFull i : ℝ) * Q + rem i = dem i)
    (remRoutes : List (List (Fin n))) (remY : Fin remRoutes.length → Fin n → ℝ)
    (hne_nodup : ∀ r ∈ remRoutes, r ≠ [] ∧ r.Nodup)
    (hcov : ∀ i : Fin n, ∃ k : Fin remRoutes.length, i ∈ remRoutes[k.1])
    (hy0 : ∀ k i, 0 ≤ remY k i) (hynot : ∀ k i, i ∉ remRoutes[k.1] → remY k i = 0)
    (hysum : ∀ i, ∑ k : Fin remRoutes.length, remY k i = rem i)
    (hycap : ∀ k : Fin remRoutes.length, ∑ i : Fin n, remY k i ≤ Q) :
    sdvrpOptValue x dem Q ≤
      (2 / Q) * ∑ i : Fin n, ((qFull i : ℝ) * Q) * ‖x i‖ + (remRoutes.map (routeLen x)).sum := by
  let fullRoutes := (List.finRange n).flatMap (fun i ↦ List.replicate (qFull i) [i])
  let routes := fullRoutes ++ remRoutes
  have hlen_r : routes.length = fullRoutes.length + remRoutes.length := List.length_append
  let y : Fin routes.length → Fin n → ℝ := fun k i ↦
    if hk : k.1 < fullRoutes.length then if fullRoutes[k.1] = [i] then Q else 0
    else remY ⟨k.1 - fullRoutes.length, by
      have hklen : k.1 < fullRoutes.length + remRoutes.length := hlen_r ▸ k.2; omega⟩ i
  have hsol : IsSDVRPSolution n dem Q routes y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; rcases List.mem_append.mp hr with hr1 | hr2
      · simp only [fullRoutes, List.mem_flatMap, List.mem_replicate] at hr1
        rcases hr1 with ⟨i, _, _, rfl⟩; exact ⟨List.cons_ne_nil i [], List.nodup_singleton i⟩
      · exact hne_nodup r hr2
    · intro i; obtain ⟨k, hk⟩ := hcov i
      refine ⟨⟨fullRoutes.length + k.1, by rw [List.length_append]; omega⟩, ?_⟩
      simpa [routes, List.getElem_append_right] using hk
    · intro k i; dsimp [y]; split_ifs <;> first | exact hQ.le | exact le_rfl | exact hy0 _ _
    · intro k i hnot; dsimp [y]; split_ifs with hk heq
      · exact absurd (by simp [routes, List.getElem_append_left hk, heq]) hnot
      · rfl
      · refine hynot _ _ fun hmem ↦ hnot ?_
        simpa [routes, List.getElem_append_right (not_lt.mp hk)] using hmem
    · intro i
      have h1 : ∑ k : Fin routes.length, y k i =
          ∑ k ∈ Finset.range (fullRoutes.length + remRoutes.length),
            if hk : k < routes.length then y ⟨k, hk⟩ i else 0 := by
        rw [← Fin.sum_univ_eq_sum_range, ← hlen_r]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
      have hsplit : ∑ k : Fin routes.length, y k i =
          (∑ k : Fin fullRoutes.length, if fullRoutes[k.1] = [i] then Q else 0) +
            ∑ k : Fin remRoutes.length, remY k i := by
        rw [h1, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by simp [y, show k.1 < routes.length by omega, k.2]
        · exact Finset.sum_congr rfl fun k _ ↦ by
            simp [y, show fullRoutes.length + k.1 < routes.length by rw [hlen_r]; omega]
      rw [hsplit, sum_getElem_eq_sum_map fullRoutes (fun r ↦ if r = [i] then Q else 0),
        singletonRep_count qFull i Q, hysum i, hdem_eq i]
    · intro k; dsimp [y]; split_ifs with hk
      · have hmem := List.getElem_mem hk
        simp only [fullRoutes, List.mem_flatMap, List.mem_replicate] at hmem
        rcases hmem with ⟨i₀, _, _, hi₀⟩; have hi₀' : fullRoutes[k.1] = [i₀] := hi₀
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀']
        · intro i _ hne; simp [show fullRoutes[k.1] ≠ [i] by rw [hi₀']; simpa using hne.symm]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · exact hycap _
  have hle := sdvrpOptValue_le_of_isSDVRPSolution x hsol
  rw [List.map_append, List.sum_append, singletonRep_cost x qFull] at hle
  have hfull_eq : ∑ i : Fin n, (qFull i : ℝ) * (2 * ‖x i‖) =
      (2 / Q) * ∑ i : Fin n, ((qFull i : ℝ) * Q) * ‖x i‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hQ.ne']
  linarith

/-- Haimovich--Rinnooy Kan tour-splitting upper bound for the SDVRP. -/
theorem sdvrpOptValue_le_of_tour {n : ℕ} {R : ℝ} (x : Fin n → Euc2) {dem : Fin n → ℝ} {Q : ℝ}
    (hQ : 0 < Q) (hdem : ∀ i : Fin n, 0 ≤ dem i) (hR : 0 ≤ R) (hx : ∀ i : Fin n, ‖x i‖ ≤ R)
    {p : List (Fin n)} (hp_nodup : p.Nodup) (hp_nodes : pathNodes p = Finset.univ) :
    sdvrpOptValue x dem Q ≤ (2 / Q) * ∑ i : Fin n, dem i * ‖x i‖ + 2 * routeLen x p + 6 * R := by
  by_cases hn : n = 0
  · subst hn
    have h0 : IsSDVRPSolution 0 dem Q [] (fun k _ ↦ Fin.elim0 k) :=
      ⟨fun _ h ↦ by simp at h, fun i ↦ Fin.elim0 i, fun k ↦ Fin.elim0 k,
        fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i, fun k ↦ Fin.elim0 k⟩
    have hle := sdvrpOptValue_le_of_isSDVRPSolution x h0
    simp only [List.map_nil, List.sum_nil, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero, zero_add] at hle ⊢; linarith [routeLen_nonneg x p]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn; let d₀ : Fin n := ⟨0, hn_pos⟩
  have hp_len : p.length = n := by
    rw [← pathNodes_card_eq_length hp_nodup, hp_nodes, Finset.card_univ, Fintype.card_fin]
  have hp_mem : ∀ i : Fin n, i ∈ p := fun i ↦
    mem_pathNodes_iff.mp (by rw [hp_nodes]; exact Finset.mem_univ i)
  let qFull : Fin n → ℕ := fun i ↦ Nat.floor (dem i / Q)
  let rem : Fin n → ℝ := fun i ↦ dem i - (qFull i : ℝ) * Q
  have hdem_eq : ∀ i : Fin n, (qFull i : ℝ) * Q + rem i = dem i := fun i ↦ by dsimp [rem]; ring
  have hrem0 : ∀ i : Fin n, 0 ≤ rem i := fun i ↦ by
    have h2 := (le_div_iff₀ hQ).mp (Nat.floor_le (div_nonneg (hdem i) hQ.le))
    dsimp [rem]; linarith
  by_cases hD0 : ∑ i : Fin n, rem i = 0
  · have hrem_zero : ∀ i : Fin n, rem i = 0 := fun i ↦
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hrem0 j) |>.mp hD0 i (Finset.mem_univ i)
    have h0_bound := sdvrp_combine_full_and_rem x hQ qFull rem hdem_eq [p] (fun _ _ ↦ 0)
      (fun q hq ↦ by
        rw [List.mem_singleton] at hq; subst hq
        exact ⟨List.length_pos_iff_ne_nil.mp (by omega), hp_nodup⟩)
      (fun i ↦ ⟨⟨0, by simp⟩, by simpa using hp_mem i⟩) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ rfl)
      (fun i ↦ by simp [hrem_zero i]) (fun _ ↦ by simp [hQ.le])
    have hsum_dem : ∑ i : Fin n, dem i * ‖x i‖ = ∑ i : Fin n, ((qFull i : ℝ) * Q) * ‖x i‖ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← hdem_eq i, hrem_zero i, add_zero]
    rw [hsum_dem]; simp only [List.map_singleton, List.sum_singleton] at h0_bound
    linarith [routeLen_nonneg x p]
  have hD_pos : 0 < ∑ i : Fin n, rem i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hrem0 i) (Ne.symm hD0)
  have hshift_each : ∀ s : Fin n, ∃ (K : ℕ) (f : ℕ → ℕ),
      (∀ r ∈ Finset.Ico 1 K, f r < n ∧
        (∑ j ∈ Finset.range (f r), rem (listAt p d₀ j)) ≤
          ((s.1 : ℝ) + 1) * Q / (n : ℝ) + ((r - 1 : ℕ) : ℝ) * Q ∧
        ((s.1 : ℝ) + 1) * Q / (n : ℝ) + ((r - 1 : ℕ) : ℝ) * Q <
          ∑ j ∈ Finset.range (f r + 1), rem (listAt p d₀ j)) ∧
      sdvrpOptValue x dem Q ≤ (2 / Q) * ∑ i : Fin n, ((qFull i : ℝ) * Q) * ‖x i‖ +
        2 * routeLen x p + ∑ r ∈ Finset.Ico 1 K, 2 * ‖x (listAt p d₀ (f r))‖ := by
    intro s; have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have htQ : ((s.1 : ℝ) + 1) * Q / (n : ℝ) ≤ Q := (div_le_iff₀ hn_real_pos).mpr
      (by nlinarith [(by exact_mod_cast s.2 : (s.1 : ℝ) + 1 ≤ n)])
    obtain ⟨remRoutes, remY, K, f, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      sdvrp_shift_bound x rem hQ hrem0 hp_nodup hp_len hp_mem hD_pos hn_pos d₀
        (((s.1 : ℝ) + 1) * Q / (n : ℝ)) (by positivity) htQ
    have hcomb :=
      sdvrp_combine_full_and_rem x hQ qFull rem hdem_eq remRoutes remY h1 h2 h3 h4 h5 h6
    exact ⟨K, f, h7, by linarith⟩
  choose K_fn f_fn hf_cond hbound_s using hshift_each
  let S_p : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, rem (listAt p d₀ j)
  let hits : Fin n → Finset (Σ s : Fin n, ℕ) := fun j ↦
    Finset.univ.sigma (fun s ↦ (Finset.Ico 1 (K_fn s)).filter (fun r ↦ f_fn s r = j.1))
  have hhits_card : ∀ j : Fin n, ((hits j).card : ℝ) ≤ (n : ℝ) * rem (listAt p d₀ j.1) / Q + 1 := by
    intro j; let a : ℝ := (n : ℝ) * S_p j.1 / Q; let b : ℝ := (n : ℝ) * S_p (j.1 + 1) / Q
    have ha0 : 0 ≤ a :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ ↦ hrem0 _)) hQ.le
    have hab : a ≤ b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by dsimp [S_p]; rw [Finset.sum_range_succ]; linarith [hrem0 (listAt p d₀ j.1)])
      (Nat.cast_nonneg _)) hQ.le
    let g : (Σ s : Fin n, ℕ) → ℕ := fun ⟨s, r⟩ ↦ (r - 1) * n + s.1 + 1
    have hinj : Set.InjOn g (hits j : Set (Σ s : Fin n, ℕ)) := by
      rintro ⟨s₁, r₁⟩ h₁ ⟨s₂, r₂⟩ h₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico] at h₁ h₂
      have heq0 : (r₁ - 1) * n + s₁.1 = (r₂ - 1) * n + s₂.1 := by dsimp [g] at heq; omega
      have hs_eq : s₁.1 = s₂.1 := by
        simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt s₁.2,
          Nat.mod_eq_of_lt s₂.2] using congrArg (· % n) heq0
      have hdiv := congrArg (· / n) heq0
      have hdiv_fn : ∀ r s : ℕ, s < n → ((r - 1) * n + s) / n = r - 1 := fun r s hs ↦ by
        rw [Nat.add_div hn_pos, Nat.mul_div_cancel _ hn_pos, Nat.div_eq_of_lt hs]
        simp [Nat.mul_mod_left, Nat.mod_eq_of_lt hs, hs]
      rw [hdiv_fn r₁ s₁.1 s₁.2, hdiv_fn r₂ s₂.1 s₂.2] at hdiv
      have hr1 : 1 ≤ r₁ := h₁.2.1.1; have hr2 : 1 ≤ r₂ := h₂.2.1.1
      have hr_eq : r₁ = r₂ := by rw [← Nat.sub_add_cancel hr1, hdiv, Nat.sub_add_cancel hr2]
      have hs_fin : s₁ = s₂ := Fin.ext hs_eq; subst hs_fin hr_eq; rfl
    have hmaps : ∀ p_sr ∈ hits j, g p_sr ∈ Finset.Ico (Nat.ceil a) (Nat.ceil b) := by
      rintro ⟨s, r⟩ hsr; rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico] at hsr
      have hcond := hf_cond s r (Finset.mem_Ico.mpr hsr.2.1); rw [hsr.2.2] at hcond
      have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hu_eq : (g ⟨s, r⟩ : ℝ) * (Q / (n : ℝ)) =
          ((s.1 : ℝ) + 1) * Q / (n : ℝ) + ((r - 1 : ℕ) : ℝ) * Q := by
        rw [show (g ⟨s, r⟩ : ℝ) = ((r - 1 : ℕ) : ℝ) * (n : ℝ) + (s.1 : ℝ) + 1 from by
          dsimp [g]; push_cast; ring]
        field_simp [hn_real_pos.ne']; ring
      have hS_lo : S_p j.1 ≤ (g ⟨s, r⟩ : ℝ) * (Q / (n : ℝ)) := by rw [hu_eq]; exact hcond.2.1
      have hS_hi : (g ⟨s, r⟩ : ℝ) * (Q / (n : ℝ)) < S_p (j.1 + 1) := by rw [hu_eq]; exact hcond.2.2
      have ha_le : a ≤ (g ⟨s, r⟩ : ℝ) := by
        dsimp [a]; rw [div_le_iff₀ hQ]
        nlinarith [(mul_le_mul_iff_right₀ hn_real_pos).mpr hS_lo,
          mul_div_cancel₀ Q hn_real_pos.ne']
      have hb_gt : (g ⟨s, r⟩ : ℝ) < b := by
        dsimp [b]; rw [lt_div_iff₀ hQ]
        nlinarith [(mul_lt_mul_iff_right₀ hn_real_pos).mpr hS_hi,
          mul_div_cancel₀ Q hn_real_pos.ne']
      rw [Finset.mem_Ico]; refine ⟨Nat.ceil_le.mpr ha_le, ?_⟩
      by_contra hge; linarith [le_trans (Nat.le_ceil b) (Nat.cast_le.mpr (not_lt.mp hge))]
    have hcard_le := Finset.card_le_card_of_injOn g hmaps hinj; rw [Nat.card_Ico] at hcard_le
    have hcard_real : ((hits j).card : ℝ) ≤ (Nat.ceil b : ℝ) - (Nat.ceil a : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hcard_le; rwa [Nat.cast_sub (Nat.ceil_mono hab)] at this
    have hba_eq : b - a = (n : ℝ) * rem (listAt p d₀ j.1) / Q := by
      dsimp [a, b, S_p]; rw [Finset.sum_range_succ]; ring
    linarith [Nat.ceil_lt_add_one (ha0.trans hab), Nat.le_ceil a]
  have hsum_s_bound : (n : ℝ) * sdvrpOptValue x dem Q ≤
      (n : ℝ) * ((2 / Q) * ∑ i : Fin n, ((qFull i : ℝ) * Q) * ‖x i‖ + 2 * routeLen x p) +
        2 * ∑ s : Fin n, ∑ r ∈ Finset.Ico 1 (K_fn s), ‖x (listAt p d₀ (f_fn s r))‖ := by
    calc (n : ℝ) * sdvrpOptValue x dem Q
        = ∑ _s : Fin n, sdvrpOptValue x dem Q := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s : Fin n, ((2 / Q) * ∑ i : Fin n, ((qFull i : ℝ) * Q) * ‖x i‖ + 2 * routeLen x p +
          ∑ r ∈ Finset.Ico 1 (K_fn s), 2 * ‖x (listAt p d₀ (f_fn s r))‖) :=
        Finset.sum_le_sum fun s _ ↦ hbound_s s
      _ = (n : ℝ) * ((2 / Q) * ∑ i : Fin n, ((qFull i : ℝ) * Q) * ‖x i‖ + 2 * routeLen x p) +
          2 * ∑ s : Fin n, ∑ r ∈ Finset.Ico 1 (K_fn s), ‖x (listAt p d₀ (f_fn s r))‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
  have hsum_hits : ∑ s : Fin n, ∑ r ∈ Finset.Ico 1 (K_fn s), ‖x (listAt p d₀ (f_fn s r))‖ =
      ∑ j : Fin n, ((hits j).card : ℝ) * ‖x (listAt p d₀ j.1)‖ := by
    have hs_fib : ∀ s : Fin n, ∑ r ∈ Finset.Ico 1 (K_fn s), ‖x (listAt p d₀ (f_fn s r))‖ =
        ∑ j : Fin n, (((Finset.Ico 1 (K_fn s)).filter (fun r ↦ f_fn s r = j.1)).card : ℝ) *
          ‖x (listAt p d₀ j.1)‖ := fun s ↦ by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Ico 1 (K_fn s))
        (t := (Finset.univ : Finset (Fin n))) (g := fun r ↦ if hr : r ∈ Finset.Ico 1 (K_fn s)
          then ⟨f_fn s r, (hf_cond s r hr).1⟩ else d₀)
        (fun _ _ ↦ Finset.mem_univ _) (fun r ↦ ‖x (listAt p d₀ (f_fn s r))‖)
      rw [← hfib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfilt : (Finset.Ico 1 (K_fn s)).filter (fun r ↦ (if hr : r ∈ Finset.Ico 1 (K_fn s)
          then ⟨f_fn s r, (hf_cond s r hr).1⟩ else d₀) = j) =
          (Finset.Ico 1 (K_fn s)).filter (fun r ↦ f_fn s r = j.1) := by
        ext r; simp only [Finset.mem_filter]
        exact and_congr_right fun hr ↦ by simp only [hr, ↓reduceDIte, Fin.ext_iff]
      rw [hfilt, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    simp_rw [hs_fib]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]; dsimp [hits]; rw [Finset.card_sigma, Nat.cast_sum]
  have hsum_hits_bound : ∑ j : Fin n, ((hits j).card : ℝ) * ‖x (listAt p d₀ j.1)‖ ≤
      (n : ℝ) / Q * ∑ i : Fin n, rem i * ‖x i‖ + (n : ℝ) * R := by
    calc ∑ j : Fin n, ((hits j).card : ℝ) * ‖x (listAt p d₀ j.1)‖
        ≤ ∑ j : Fin n, ((n : ℝ) * rem (listAt p d₀ j.1) / Q + 1) * ‖x (listAt p d₀ j.1)‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hhits_card j) (norm_nonneg _)
      _ = (n : ℝ) / Q * ∑ j : Fin n, rem (listAt p d₀ j.1) * ‖x (listAt p d₀ j.1)‖ +
          ∑ j : Fin n, ‖x (listAt p d₀ j.1)‖ := by
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (n : ℝ) / Q * ∑ i : Fin n, rem i * ‖x i‖ + ∑ j : Fin n, ‖x (listAt p d₀ j.1)‖ := by
        congr 2; exact sum_listAt_fin hp_nodup hp_len hp_mem d₀ (fun i ↦ rem i * ‖x i‖)
      _ ≤ (n : ℝ) / Q * ∑ i : Fin n, rem i * ‖x i‖ + (n : ℝ) * R := add_le_add le_rfl (by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ ↦ hx (listAt p d₀ j.1))
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hcomb_dem : (2 / Q) * ∑ i : Fin n, ((qFull i : ℝ) * Q) * ‖x i‖ +
      (2 / Q) * ∑ i : Fin n, rem i * ‖x i‖ = (2 / Q) * ∑ i : Fin n, dem i * ‖x i‖ := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg ((2 / Q) * ·) (Finset.sum_congr rfl fun i _ ↦ by dsimp [rem]; ring)
  rw [hsum_hits] at hsum_s_bound
  have hfinal_mul : (n : ℝ) * sdvrpOptValue x dem Q ≤
      (n : ℝ) * ((2 / Q) * ∑ i : Fin n, dem i * ‖x i‖ + 2 * routeLen x p + 2 * R) := by
    calc (n : ℝ) * sdvrpOptValue x dem Q
        ≤ (n : ℝ) * ((2 / Q) * ∑ i : Fin n, ((qFull i : ℝ) * Q) * ‖x i‖ + 2 * routeLen x p) +
            2 * ((n : ℝ) / Q * ∑ i : Fin n, rem i * ‖x i‖ + (n : ℝ) * R) := by
          linarith [hsum_s_bound, hsum_hits_bound]
      _ = (n : ℝ) * ((2 / Q) * ∑ i : Fin n, dem i * ‖x i‖ + 2 * routeLen x p + 2 * R) := by
          rw [← hcomb_dem]; ring
  linarith [(mul_le_mul_iff_right₀ hn_real_pos).mp hfinal_mul]

end SDVRP

attribute [nolint defsWithUnderscore] IsCVRPFeasible cvrpOptValue IsSDVRPSolution sdvrpOptValue

end Papers.arxiv_2508_05877
