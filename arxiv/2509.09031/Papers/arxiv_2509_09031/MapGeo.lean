module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Asymptotic structure. II. Path-width and additive quasi-isometry", arXiv:2509.09031 (v3),
   https://arxiv.org/abs/2509.09031v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09031.Defs
public import Papers.arxiv_2509_09031.GetWeights
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Order.Int.LeastGreatest

/-!
# Path-Shadowing Map Along a Geodesic (`as2.tex` Section 2.4)

Formalizes Lemma `2.4` (`\label{mapgeo}`, `as2.tex:369-464`) of Nguyen, Scott, and Seymour
(*Asymptotic structure. II. Path-width and additive quasi-isometry*, `arXiv:2509.09031v3`),
constructing a path `Q` in `H` shadowing the image `φ(P)` of a geodesic `P` in `G`.
-/

public section

namespace Papers.arxiv_2509_09031

open SimpleGraph

/-! ### 3. `mapgeo` (`2.4`), `K_1` disproof, and repairs -/

private lemma walk_edist_getVert_le {W : Type*} {H : SimpleGraph W} {x y : W}
    (p : H.Walk x y) {i : ℕ} (hi : i ≤ p.length) :
    H.edist x (p.getVert i) ≤ i ∧ H.edist (p.getVert i) y ≤ ((p.length - i : ℕ) : ℕ∞) := by
  induction p generalizing i with
  | nil => cases i with | zero => simp | succ => simp at hi
  | @cons a b c hab q ih =>
    rcases i with _ | j
    · exact ⟨by simp, by simpa using H.edist_le (Walk.cons hab q)⟩
    · obtain ⟨h1, h2⟩ := ih (i := j) (by simp only [Walk.length_cons] at hi; omega)
      simp only [Walk.getVert, Walk.length_cons, Nat.add_sub_add_right]
      exact ⟨(H.edist_triangle (v := b)).trans
        ((add_le_add (edist_eq_one_of_adj hab).le h1).trans_eq
          (by rw [Nat.cast_add, Nat.cast_one, add_comm])), h2⟩

private lemma walk_geodesic_getVert_edist {W : Type*} {H : SimpleGraph W} {x y : W}
    {p : H.Walk x y} (hgeo : (p.length : ℕ∞) = H.edist x y) {i : ℕ} (hi : i ≤ p.length) :
    H.edist x (p.getVert i) = i ∧ H.edist (p.getVert i) y = ((p.length - i : ℕ) : ℕ∞) := by
  obtain ⟨h1, h2⟩ := walk_edist_getVert_le p hi
  have hsum : (p.length : ℕ∞) ≤ H.edist x (p.getVert i) + H.edist (p.getVert i) y :=
    hgeo ▸ H.edist_triangle
  have ha := edist_eq_toNat h1; have hb := edist_eq_toNat h2
  rw [ha] at h1 hsum; rw [hb] at h2 hsum; norm_cast at h1 h2 hsum
  exact ⟨ha.trans (congrArg Nat.cast (by omega)), hb.trans (congrArg Nat.cast (by omega))⟩

private lemma walk_geodesic_mem_edist_sum {W : Type*} {H : SimpleGraph W} {x y v : W}
    {p : H.Walk x y} (hgeo : (p.length : ℕ∞) = H.edist x y) (hv : v ∈ p.support) :
    H.edist x v + H.edist v y = p.length := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨h1, h2⟩ := walk_geodesic_getVert_edist hgeo hi; rw [h1, h2]; norm_cast; omega

private lemma exists_geodesic_isPath {W : Type*} {H : SimpleGraph W} {x y : W} {d : ℕ}
    (hle : H.edist x y ≤ d) :
    ∃ p : H.Walk x y, p.IsPath ∧ (p.length : ℕ∞) = H.edist x y ∧ p.length ≤ d := by
  classical
  have hr : H.Reachable x y := not_not.mp fun h ↦
    (edist_eq_top_of_not_reachable h ▸ hle).not_gt (WithTop.coe_lt_top d)
  obtain ⟨p₀, hp₀⟩ := hr.exists_walk_length_eq_edist
  exact ⟨p₀.bypass, p₀.bypass_isPath,
    le_antisymm (hp₀ ▸ Nat.cast_le.mpr p₀.length_bypass_le_length) (H.edist_le _),
    Nat.cast_le.mp ((Nat.cast_le.mpr p₀.length_bypass_le_length).trans (hp₀ ▸ hle))⟩

private lemma splicePaths {W : Type*} {H : SimpleGraph W} (C : ℕ)
    {S : Set ℤ} (hS : IsIntInterval S)
    (a : ℤ → W) (T : ∀ n : S, H.Walk (a n.1) (a (n.1 + 1)))
    (hT_path : ∀ n : S, (T n).IsPath)
    (hT_geo : ∀ n : S, ((T n).length : ℕ∞) = H.edist (a n.1) (a (n.1 + 1)))
    (hT_len : ∀ n : S, (T n).length ≤ 2 * C) (hT_pos : ∀ n : S, 1 ≤ (T n).length)
    (hno_short : ∀ h k : S, h.1 + 1 ≤ k.1 → ((2 * C : ℕ) : ℕ∞) < H.edist (a h.1) (a (k.1 + 1))) :
    ∃ (K : Set ℤ) (Q : IndexedPath H K) (r : {n : ℤ | n ∈ S ∨ n - 1 ∈ S} → K),
      IsIntInterval K ∧ StrictMono (fun n : {n : ℤ | n ∈ S ∨ n - 1 ∈ S} ↦ (r n).1) ∧
      (∀ t : K, ∃ n : S,
        (r ⟨n.1, Or.inl n.2⟩).1 ≤ t.1 ∧ t.1 ≤ (r ⟨n.1 + 1, Or.inr (by simp [n.2])⟩).1) ∧
      (∀ n : S,
        (r ⟨n.1 + 1, Or.inr (by simp [n.2])⟩).1 - (r ⟨n.1, Or.inl n.2⟩).1 ≤ (T n).length) ∧
      (∀ n : S, Q.vert (r ⟨n.1, Or.inl n.2⟩) ∈ (T n).support ∧
        Q.vert (r ⟨n.1 + 1, Or.inr (by simp [n.2])⟩) ∈ (T n).support) ∧
      (∀ t : K, ∃ n : S, Q.vert t ∈ (T n).support) := by
  classical
  have hsupp_eq : ∀ {x y : S}, x = y → (T x).support = (T y).support := by rintro x y rfl; rfl
  have hdisj : ∀ (h k : S), h.1 + 2 ≤ k.1 → ∀ v : W, v ∈ (T h).support → v ∉ (T k).support := by
    intro h k hhk v hvh hvk
    have hs1 := (walk_geodesic_mem_edist_sum (hT_geo h) hvh).symm ▸ Nat.cast_le.mpr (hT_len h)
    have hs2 := (walk_geodesic_mem_edist_sum (hT_geo k) hvk).symm ▸ Nat.cast_le.mpr (hT_len k)
    have ht1 := H.edist_triangle (u := a h.1) (v := v) (w := a k.1)
    have ht2 := H.edist_triangle (u := a (h.1 + 1)) (v := v) (w := a (k.1 + 1))
    rw [H.edist_comm (u := v) (v := a k.1)] at ht1
    rw [H.edist_comm (u := a (h.1 + 1)) (v := v)] at ht2
    have hlt1 := hno_short h ⟨k.1 - 1, hS.mem_of_le h.2 k.2 (by omega) (by omega)⟩ (by dsimp; omega)
    have hlt2 := hno_short ⟨h.1 + 1, hS.mem_of_le h.2 k.2 (by omega) (by omega)⟩ k (by dsimp; omega)
    simp only [sub_add_cancel] at hlt1
    have hge1 : ((2 * C + 1 : ℕ) : ℕ∞) ≤ H.edist (a h.1) (a k.1) := by
      simpa [Nat.cast_add] using Order.add_one_le_of_lt hlt1
    have hge2 : ((2 * C + 1 : ℕ) : ℕ∞) ≤ H.edist (a (h.1 + 1)) (a (k.1 + 1)) := by
      simpa [Nat.cast_add] using Order.add_one_le_of_lt hlt2
    have hle : (2 * C + 1) + (2 * C + 1) ≤ 4 * C := Nat.cast_le.mp <|
      (add_le_add hge1 hge2).trans (((add_le_add ht1 ht2).trans_eq (by ac_rfl)).trans
        ((add_le_add hs1 hs2).trans_eq (by norm_cast; omega)))
    omega
  have henter_lt : ∀ {n : ℤ} (hn0 : n - 1 ∈ S) (hn : n ∈ S) (hn1 : n + 1 ∈ S)
      {i₁ i₂ : ℕ}, i₁ ≤ (T ⟨n, hn⟩).length → i₂ ≤ (T ⟨n, hn⟩).length →
      (T ⟨n, hn⟩).getVert i₁ ∈ (T ⟨n - 1, hn0⟩).support →
      (T ⟨n, hn⟩).getVert i₂ ∈ (T ⟨n + 1, hn1⟩).support → i₁ < i₂ := by
    intro n hn0 hn hn1 i₁ i₂ hi₁ hi₂ hv1 hv2; by_contra hle; push Not at hle
    obtain ⟨ed1, hed1⟩ := walk_geodesic_getVert_edist (hT_geo ⟨n, hn⟩) hi₁
    obtain ⟨ed2, hed2⟩ := walk_geodesic_getVert_edist (hT_geo ⟨n, hn⟩) hi₂
    have hs1 := walk_geodesic_mem_edist_sum (hT_geo ⟨n - 1, hn0⟩) hv1
    have hs2 := walk_geodesic_mem_edist_sum (hT_geo ⟨n + 1, hn1⟩) hv2
    simp only [sub_add_cancel] at hs1
    rw [H.edist_comm (u := (T ⟨n, hn⟩).getVert i₁) (v := a n), ed1] at hs1
    rw [H.edist_comm (u := a (n + 1)) (v := (T ⟨n, hn⟩).getVert i₂), hed2] at hs2
    have h1n : H.edist (a (n - 1)) ((T ⟨n, hn⟩).getVert i₁) + i₁ ≤ (2 * C : ℕ) :=
      hs1 ▸ Nat.cast_le.mpr (hT_len ⟨n - 1, hn0⟩)
    have h2n : (((T ⟨n, hn⟩).length - i₂ : ℕ) : ℕ∞) +
        H.edist ((T ⟨n, hn⟩).getVert i₂) (a (n + 2)) ≤ (2 * C : ℕ) :=
      (by simpa [add_assoc] using hs2) ▸ Nat.cast_le.mpr (hT_len ⟨n + 1, hn1⟩)
    have hd1 := edist_eq_toNat (le_trans le_self_add h1n)
    have hd2 := edist_eq_toNat (le_trans le_add_self h2n)
    rw [hd1] at h1n; norm_cast at h1n; rw [hd2] at h2n; norm_cast at h2n
    have hb1 : H.edist (a (n - 1)) (a (n + 1)) ≤
        (((H.edist (a (n - 1)) ((T ⟨n, hn⟩).getVert i₁)).toNat +
          ((T ⟨n, hn⟩).length - i₁) : ℕ) : ℕ∞) :=
      H.edist_triangle.trans_eq (by rw [hd1, hed1]; norm_cast)
    have hb2 : H.edist (a n) (a (n + 2)) ≤
        ((i₂ + (H.edist ((T ⟨n, hn⟩).getVert i₂) (a (n + 2))).toNat : ℕ) : ℕ∞) :=
      H.edist_triangle.trans_eq (by rw [ed2, hd2]; norm_cast)
    have hc1 := Nat.cast_lt.mp ((hno_short ⟨n - 1, hn0⟩ ⟨n, hn⟩ (by dsimp; omega)).trans_le hb1)
    have hgt2 : ((2 * C : ℕ) : ℕ∞) < H.edist (a n) (a (n + 2)) := by
      simpa [add_assoc] using hno_short ⟨n, hn⟩ ⟨n + 1, hn1⟩ (by dsimp; omega)
    have hc2 := Nat.cast_lt.mp (hgt2.trans_le hb2); omega
  have hi_exists : ∀ (n : S) (hn1 : n.1 + 1 ∈ S),
      ∃ i ≤ (T n).length, (T n).getVert i ∈ (T ⟨n.1 + 1, hn1⟩).support := fun n hn1 ↦
    ⟨(T n).length, le_rfl, by rw [(T n).getVert_length]; exact Walk.start_mem_support _⟩
  let hi (n : S) : ℕ := if h : n.1 + 1 ∈ S then Nat.find (hi_exists n h) else (T n).length
  have hi_le : ∀ n : S, hi n ≤ (T n).length := fun n ↦ by
    dsimp [hi]; split_ifs with h
    · exact (Nat.find_spec (hi_exists n h)).1
    · exact le_rfl
  have hi_mem : ∀ (n : S) (hn1 : n.1 + 1 ∈ S),
      (T n).getVert (hi n) ∈ (T ⟨n.1 + 1, hn1⟩).support := fun n hn1 ↦ by
    simp only [hi, hn1, ↓reduceDIte]; exact (Nat.find_spec (hi_exists n hn1)).2
  have hi_min : ∀ (n : S) (hn1 : n.1 + 1 ∈ S) (j : ℕ), j < hi n →
      (T n).getVert j ∉ (T ⟨n.1 + 1, hn1⟩).support := fun n hn1 j hj hm ↦ by
    simp only [hi, hn1, ↓reduceDIte] at hj
    exact Nat.find_min (hi_exists n hn1) hj ⟨hj.le.trans (Nat.find_spec (hi_exists n hn1)).1, hm⟩
  have lo_exists : ∀ (n : S) (hn0 : n.1 - 1 ∈ S), ∃ j : ℕ,
      (T n).getVert j = (T ⟨n.1 - 1, hn0⟩).getVert (hi ⟨n.1 - 1, hn0⟩) ∧ j ≤ (T n).length :=
    fun n hn0 ↦ by
      have hm := hi_mem ⟨n.1 - 1, hn0⟩ (by simp [n.2])
      rw [hsupp_eq (Subtype.ext (by dsimp; omega) : (⟨(⟨n.1 - 1, hn0⟩ : S).1 + 1, _⟩ : S) = n)]
        at hm
      exact Walk.mem_support_iff_exists_getVert.mp hm
  let lo (n : S) : ℕ := if h : n.1 - 1 ∈ S then Classical.choose (lo_exists n h) else 0
  have lo_le : ∀ n : S, lo n ≤ (T n).length := fun n ↦ by
    dsimp [lo]; split_ifs with h
    · exact (Classical.choose_spec (lo_exists n h)).2
    · exact Nat.zero_le _
  have lo_eq : ∀ (n : S) (hn0 : n.1 - 1 ∈ S),
      (T n).getVert (lo n) = (T ⟨n.1 - 1, hn0⟩).getVert (hi ⟨n.1 - 1, hn0⟩) := fun n hn0 ↦ by
    simp only [lo, hn0, ↓reduceDIte]; exact (Classical.choose_spec (lo_exists n hn0)).1
  have hlo_lt_hi : ∀ n : S, lo n < hi n := fun n ↦ by
    by_cases hn0 : n.1 - 1 ∈ S <;> by_cases hn1 : n.1 + 1 ∈ S
    · exact henter_lt hn0 n.2 hn1 (lo_le n) (hi_le n)
        (by rw [lo_eq n hn0]; exact (T _).getVert_mem_support _) (hi_mem n hn1)
    · by_contra hge
      have hhi_eq : hi n = (T n).length := by simp only [hi, hn1, ↓reduceDIte]
      have hlo_eq : lo n = (T n).length := le_antisymm (lo_le n) (by omega)
      have hmem : a (n.1 + 1) ∈ (T ⟨n.1 - 1, hn0⟩).support := by
        rw [← (T n).getVert_length, ← hlo_eq, lo_eq n hn0]; exact (T _).getVert_mem_support _
      have hs := walk_geodesic_mem_edist_sum (hT_geo ⟨n.1 - 1, hn0⟩) hmem
      simp only [sub_add_cancel] at hs
      have hle2 : H.edist (a (n.1 - 1)) (a (n.1 + 1)) ≤ (2 * C : ℕ) :=
        (hs ▸ le_self_add).trans (Nat.cast_le.mpr (hT_len ⟨n.1 - 1, hn0⟩))
      exact (hle2.trans_lt (hno_short ⟨n.1 - 1, hn0⟩ n (by dsimp; omega))).false
    · by_contra hle
      have hlo_eq : lo n = 0 := by simp only [lo, hn0, ↓reduceDIte]
      have hhi_eq : hi n = 0 := by omega
      have hmem : a n.1 ∈ (T ⟨n.1 + 1, hn1⟩).support := by
        rw [← (T n).getVert_zero, ← hhi_eq]; exact hi_mem n hn1
      have hs := walk_geodesic_mem_edist_sum (hT_geo ⟨n.1 + 1, hn1⟩) hmem; dsimp at hs
      have hle2 : H.edist (a n.1) (a (n.1 + 1 + 1)) ≤ (2 * C : ℕ) :=
        le_add_self.trans (hs.symm ▸ Nat.cast_le.mpr (hT_len ⟨n.1 + 1, hn1⟩))
      exact (hle2.trans_lt (hno_short n ⟨n.1 + 1, hn1⟩ (by dsimp; omega))).false
    · have : lo n = 0 := by simp only [lo, hn0, ↓reduceDIte]
      have : hi n = (T n).length := by simp only [hi, hn1, ↓reduceDIte]
      have := hT_pos n; omega
  let stepLen (n : ℤ) : ℕ := if hn : n ∈ S then hi ⟨n, hn⟩ - lo ⟨n, hn⟩ else 0
  have hstep_val : ∀ n : S, stepLen n.1 = hi n - lo n := fun n ↦ by simp [stepLen, n.2]
  let offset (n : ℤ) : ℤ :=
    if 0 ≤ n then ∑ m ∈ Finset.Ico 0 n, (stepLen m : ℤ)
    else - ∑ m ∈ Finset.Ico n 0, (stepLen m : ℤ)
  have hoffset_succ : ∀ n : ℤ, offset (n + 1) - offset n = stepLen n := fun n ↦ by
    rcases le_or_gt 0 n with hn | hn
    · simp only [offset, hn, show (0 : ℤ) ≤ n + 1 by omega, ↓reduceIte]
      rw [show Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) by
        ext x; simp [Finset.mem_Ico]; omega, Finset.sum_insert (by simp)]; omega
    · have h0 : offset (n + 1) = - ∑ m ∈ Finset.Ico (n + 1) 0, (stepLen m : ℤ) := by
        by_cases h1 : n + 1 = 0
        · simp [offset, h1]
        · simp [offset, show ¬ (0 : ℤ) ≤ n + 1 by omega]
      simp only [h0, offset, show ¬ (0 : ℤ) ≤ n by omega, ↓reduceIte]
      rw [show Finset.Ico n 0 = insert n (Finset.Ico (n + 1) 0) by
        ext x; simp [Finset.mem_Ico]; omega, Finset.sum_insert (by simp)]; omega
  have hoffset_mono : ∀ ⦃x y : ℤ⦄, x ≤ y → offset x ≤ offset y := fun x y hxy ↦ by
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
    induction d generalizing y with
    | zero =>
      obtain rfl : x = y := by omega
      exact le_rfl
    | succ d ih =>
      have h1 := hoffset_succ (y - 1); simp only [sub_add_cancel] at h1
      have h2 := ih (y - 1) (by omega) (by omega)
      omega
  have hoffset_succ_lt : ∀ n : S, offset n.1 < offset (n.1 + 1) := fun n ↦ by
    have := hoffset_succ n.1; have := hstep_val n; have := hlo_lt_hi n; omega
  have hoffset_strict : ∀ ⦃x y : ℤ⦄, x ∈ S ∨ x - 1 ∈ S → y ∈ S ∨ y - 1 ∈ S → x < y →
      offset x < offset y := fun x y hx hy hxy ↦ by
    have hxS : x ∈ S := by
      rcases hx with h | h; · exact h
      · rcases hy with hy' | hy' <;> exact hS.mem_of_le h hy' (by omega) (by omega)
    exact (hoffset_succ_lt ⟨x, hxS⟩).trans_le (hoffset_mono (by omega : x + 1 ≤ y))
  let K : Set ℤ := { t : ℤ | ∃ n : S, offset n.1 ≤ t ∧ t ≤ offset (n.1 + 1) }
  have hK : IsIntInterval K := (isIntInterval_iff K).mpr
      fun i j k ⟨n₁, h1a, _⟩ ⟨n₂, _, h2b⟩ hij hjk ↦ by
    rcases le_or_gt j (offset (n₁.1 + 1)) with hj1 | hj1; · exact ⟨n₁, h1a.trans hij.le, hj1⟩
    rcases le_or_gt (offset n₂.1) j with hj2 | hj2; · exact ⟨n₂, hj2, hjk.le.trans h2b⟩
    obtain ⟨m, ⟨hmS, hmj⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun m ↦ m ∈ S ∧ offset m ≤ j)
      ⟨n₂.1, fun m ⟨_, hm⟩ ↦ not_lt.mp fun hgt ↦ (hoffset_mono hgt.le).not_gt (hm.trans_lt hj2)⟩
      ⟨n₁.1, n₁.2, h1a.trans hij.le⟩
    refine ⟨⟨m, hmS⟩, hmj, not_lt.mp fun hgt ↦ ?_⟩
    have hm1_lt : m + 1 < n₂.1 := not_le.mp fun hle ↦ (hoffset_mono hle).not_gt (hgt.trans hj2)
    have hnm := hmax n₁.1 ⟨n₁.2, h1a.trans hij.le⟩
    have := hmax (m + 1) ⟨hS.mem_of_le n₁.2 n₂.2 (by omega) (by omega), hgt.le⟩; omega
  have hoffset_mem : ∀ n : {n : ℤ | n ∈ S ∨ n - 1 ∈ S}, offset n.1 ∈ K := by
    rintro ⟨n, hn | hn⟩
    · exact ⟨⟨n, hn⟩, le_rfl, hoffset_mono (by omega)⟩
    · exact ⟨⟨n - 1, hn⟩, hoffset_mono (by dsimp; omega),
        by change _ ≤ offset ((n - 1) + 1); rw [sub_add_cancel]⟩
  have hseg_ex : ∀ t : K, ∃ n : S, offset n.1 ≤ t.1 ∧ t.1 ≤ offset (n.1 + 1) ∧
      (n.1 + 1 ∈ S → t.1 < offset (n.1 + 1)) := fun t ↦ by
    obtain ⟨n, h1, h2⟩ := t.2
    by_cases hlt : t.1 < offset (n.1 + 1); · exact ⟨n, h1, h2, fun _ ↦ hlt⟩
    by_cases hn1 : n.1 + 1 ∈ S
    · have heq : t.1 = offset (n.1 + 1) := by omega
      have hpos := hoffset_succ_lt ⟨n.1 + 1, hn1⟩
      exact ⟨⟨n.1 + 1, hn1⟩, heq.symm.le, heq ▸ hpos.le, fun _ ↦ heq ▸ hpos⟩
    · exact ⟨n, h1, h2, fun h ↦ absurd h hn1⟩
  let seg (t : K) : S := Classical.choose (hseg_ex t)
  have hseg_spec : ∀ t : K, offset (seg t).1 ≤ t.1 ∧ t.1 ≤ offset ((seg t).1 + 1) ∧
      ((seg t).1 + 1 ∈ S → t.1 < offset ((seg t).1 + 1)) :=
    fun t ↦ Classical.choose_spec (hseg_ex t)
  have hseg_eq : ∀ (t : K) (n : S), offset n.1 ≤ t.1 → t.1 ≤ offset (n.1 + 1) →
      (n.1 + 1 ∈ S → t.1 < offset (n.1 + 1)) → seg t = n := by
    intro t n h1 h2 h3; obtain ⟨hs1, hs2, hs3⟩ := hseg_spec t
    apply Subtype.ext; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hs3 (hS.mem_of_le (seg t).2 n.2 (by omega) (by omega))
      have := hoffset_mono (by omega : (seg t).1 + 1 ≤ n.1); omega
    · have := h3 (hS.mem_of_le n.2 (seg t).2 (by omega) (by omega))
      have := hoffset_mono (by omega : n.1 + 1 ≤ (seg t).1); omega
  let idxIn (t : K) : ℕ := lo (seg t) + (t.1 - offset (seg t).1).toNat
  have hidxIn_range : ∀ t : K, lo (seg t) ≤ idxIn t ∧ idxIn t ≤ hi (seg t) := fun t ↦ by
    have := hseg_spec t; have := hoffset_succ (seg t).1; have := hstep_val (seg t)
    have := hlo_lt_hi (seg t); dsimp [idxIn]; omega
  have hidxIn_lt : ∀ t : K, t.1 < offset ((seg t).1 + 1) → idxIn t < hi (seg t) := fun t h2 ↦ by
    have := hseg_spec t; have := hoffset_succ (seg t).1; have := hstep_val (seg t)
    dsimp [idxIn]; omega
  let qVert (t : K) : W := (T (seg t)).getVert (idxIn t)
  have hqVert_eq : ∀ (t : K) (m : S), seg t = m → qVert t = (T m).getVert (idxIn t) := by
    rintro t m rfl; rfl
  have hqVert_off_in : ∀ (n : S) (ht : offset n.1 ∈ K),
      qVert ⟨offset n.1, ht⟩ = (T n).getVert (lo n) := fun n ht ↦ by
    have hpos := hoffset_succ_lt n
    have hseg := hseg_eq ⟨offset n.1, ht⟩ n le_rfl hpos.le (fun _ ↦ hpos)
    rw [hqVert_eq _ n hseg, show idxIn ⟨offset n.1, ht⟩ = lo n by dsimp [idxIn]; rw [hseg]; simp]
  have hqVert_off_succ : ∀ (n : S) (ht : offset (n.1 + 1) ∈ K),
      qVert ⟨offset (n.1 + 1), ht⟩ = (T n).getVert (hi n) := fun n ht ↦ by
    by_cases hn1 : n.1 + 1 ∈ S
    · rw [hqVert_off_in ⟨n.1 + 1, hn1⟩ ht, lo_eq ⟨n.1 + 1, hn1⟩ (by simp [n.2])]
      exact (fun {x y : S} (h : x = y) ↦
        (by subst h; rfl : (T x).getVert (hi x) = (T y).getVert (hi y)))
        (Subtype.ext (by dsimp; omega))
    · have hseg := hseg_eq ⟨offset (n.1 + 1), ht⟩ n (hoffset_mono (by omega)) le_rfl
        (fun h ↦ absurd h hn1)
      have := hoffset_succ n.1; have := hstep_val n; have := hlo_lt_hi n
      rw [hqVert_eq _ n hseg, show idxIn ⟨offset (n.1 + 1), ht⟩ = hi n by
        simp only [idxIn, hseg]; omega]
  have hQ_inj : Function.Injective qVert := by
    have haux : ∀ t₁ t₂ : K, t₁.1 < t₂.1 → qVert t₁ = qVert t₂ → False := fun t₁ t₂ hlt heq ↦ by
      have hsp1 := hseg_spec t₁; have hsp2 := hseg_spec t₂
      have hn12 : (seg t₁).1 ≤ (seg t₂).1 :=
        not_lt.mp fun hgt ↦ (hoffset_mono (by omega : (seg t₂).1 + 1 ≤ (seg t₁).1)).not_gt
          (lt_of_le_of_lt hsp1.1 (lt_of_lt_of_le hlt hsp2.2.1))
      rcases eq_or_lt_of_le hn12 with heqn | hltn
      · have hseq : seg t₁ = seg t₂ := Subtype.ext heqn
        have hsp1' : offset (seg t₂).1 ≤ t₁.1 := hseq ▸ hsp1.1
        have hidx_lt : idxIn t₁ < idxIn t₂ := by dsimp [idxIn]; rw [hseq]; omega
        have := (hT_path (seg t₂)).getVert_injOn
          ((hseq ▸ (hidxIn_range t₁).2).trans (hi_le _)) ((hidxIn_range t₂).2.trans (hi_le _))
          (by dsimp [qVert] at heq; rw [hseq] at heq; exact heq)
        omega
      · rcases (by omega : (seg t₁).1 + 2 ≤ (seg t₂).1 ∨ (seg t₂).1 = (seg t₁).1 + 1) with
          hfar | hadj
        · exact hdisj (seg t₁) (seg t₂) hfar (qVert t₁)
            ((T _).getVert_mem_support _) (heq ▸ (T _).getVert_mem_support _)
        · have hn1_mem : (seg t₁).1 + 1 ∈ S := hadj ▸ (seg t₂).2
          have hmem2 : qVert t₁ ∈ (T ⟨(seg t₁).1 + 1, hn1_mem⟩).support := by
            rw [heq, hqVert_eq t₂ ⟨(seg t₁).1 + 1, hn1_mem⟩ (Subtype.ext hadj)]
            exact (T _).getVert_mem_support _
          exact hi_min (seg t₁) hn1_mem (idxIn t₁) (hidxIn_lt t₁ (hsp1.2.2 hn1_mem)) hmem2
    intro t₁ t₂ heq; rcases lt_trichotomy t₁.1 t₂.1 with h | h | h
    · exact absurd heq (fun h' ↦ haux t₁ t₂ h h')
    · exact Subtype.ext h
    · exact absurd heq.symm (fun h' ↦ haux t₂ t₁ h h')
  have hQ_adj : ∀ ⦃t : ℤ⦄ (ht : t ∈ K) (ht1 : t + 1 ∈ K),
      H.Adj (qVert ⟨t, ht⟩) (qVert ⟨t + 1, ht1⟩) := by
    intro t ht ht1; let n := seg ⟨t, ht⟩; have hn_sp := hseg_spec ⟨t, ht⟩
    have hn_le : offset n.1 ≤ t := hn_sp.1
    have ht_lt : t < offset (n.1 + 1) := lt_of_le_of_ne hn_sp.2.1 fun heq ↦ by
      have hn1_no : n.1 + 1 ∉ S := fun hn1 ↦ (hn_sp.2.2 hn1).ne heq
      rcases ht1 with ⟨m, _, hm2⟩
      have hmn : m.1 ≤ n.1 :=
        not_lt.mp fun hgt ↦ hn1_no (hS.mem_of_le n.2 m.2 (by omega) (by omega))
      have := hoffset_mono (by omega : m.1 + 1 ≤ n.1 + 1); omega
    have hadj_walk := (T n).adj_getVert_succ (lt_of_lt_of_le (hidxIn_lt ⟨t, ht⟩ ht_lt) (hi_le n))
    rw [hqVert_eq ⟨t, ht⟩ n rfl]
    rcases lt_or_eq_of_le (by omega : t + 1 ≤ offset (n.1 + 1)) with hlt | heq
    · have hseg_t1 :=
        hseg_eq ⟨t + 1, ht1⟩ n (by change offset n.1 ≤ t + 1; omega) hlt.le (fun _ ↦ hlt)
      rw [hqVert_eq _ n hseg_t1, show idxIn ⟨t + 1, ht1⟩ = idxIn ⟨t, ht⟩ + 1 by
        dsimp only [idxIn]; rw [hseg_t1, show seg ⟨t, ht⟩ = n from rfl]; omega]
      exact hadj_walk
    · rw [(Subtype.ext heq : (⟨t + 1, ht1⟩ : K) = ⟨offset (n.1 + 1), heq ▸ ht1⟩),
        hqVert_off_succ n (heq ▸ ht1)]
      have := hoffset_succ n.1; have := hstep_val n; have := hlo_lt_hi n
      rwa [← (show idxIn ⟨t, ht⟩ + 1 = hi n by
        dsimp only [idxIn]; rw [show seg ⟨t, ht⟩ = n from rfl]; omega)]
  let Q : IndexedPath H K := { vert := qVert, injective := hQ_inj, adj_succ := hQ_adj }
  let r : {n : ℤ | n ∈ S ∨ n - 1 ∈ S} → K := fun n ↦ ⟨offset n.1, hoffset_mem n⟩
  refine ⟨K, Q, r, hK, fun a b hab ↦ hoffset_strict a.2 b.2 hab,
    fun t ↦ ⟨seg t, (hseg_spec t).1, (hseg_spec t).2.1⟩, fun n ↦ ?_, fun n ↦ ?_,
    fun t ↦ ⟨seg t, (T (seg t)).getVert_mem_support (idxIn t)⟩⟩
  · have := hoffset_succ n.1; have := hstep_val n; have := hlo_lt_hi n; have := hi_le n
    change offset (n.1 + 1) - offset n.1 ≤ (T n).length; omega
  · refine ⟨?_, ?_⟩
    · change qVert _ ∈ _; rw [hqVert_off_in n (hoffset_mem ⟨n.1, Or.inl n.2⟩)]
      exact (T n).getVert_mem_support _
    · change qVert _ ∈ _
      rw [hqVert_off_succ n (hoffset_mem ⟨n.1 + 1, Or.inr (by simp [n.2])⟩)]
      exact (T n).getVert_mem_support _

/-- Geodesic image distance bound under a `(C - 1, C)`-quasi-isometry. -/
lemma geodesic_qi_dist_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P)
    {x y : ℤ} (hx : x ∈ I) (hy : y ∈ I) :
    H.edist (φ (P.vert ⟨x, hx⟩)) (φ (P.vert ⟨y, hy⟩)) ≤
      (((C - 1) * (y - x).natAbs + C : ℕ) : ℕ∞) := by
  have h1 := (isNatGraphQuasiIsometry_iff.mp hφ).1 (P.vert ⟨x, hx⟩) (P.vert ⟨y, hy⟩)
    (by rw [(isIndexedGeodesic_iff.mp hP).2 ⟨x, hx⟩ ⟨y, hy⟩]; exact WithTop.coe_lt_top _)
  rw [(isIndexedGeodesic_iff.mp hP).2 ⟨x, hx⟩ ⟨y, hy⟩] at h1
  simpa [Nat.cast_add, Nat.cast_mul] using h1

private lemma geodesic_qi_succ_edist_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 1 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P)
    {x y : ℤ} (hx : x ∈ I) (hy : y ∈ I) (hxy : (y - x).natAbs ≤ 1) :
    H.edist (φ (P.vert ⟨x, hx⟩)) (φ (P.vert ⟨y, hy⟩)) ≤ ((2 * C : ℕ) : ℕ∞) := by
  have hle : (C - 1) * (y - x).natAbs + C ≤ 2 * C := by
    calc (C - 1) * (y - x).natAbs + C ≤ (C - 1) * 1 + C := by gcongr
      _ = 2 * C - 1 := by omega
      _ ≤ 2 * C := Nat.sub_le _ _
  exact (geodesic_qi_dist_le hφ hP hx hy).trans (Nat.cast_le.mpr hle)

private lemma geodesic_qi_bound_diff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 1 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P) {x y : ℤ} (hx : x ∈ I)
    (hy : y ∈ I) (hed : H.edist (φ (P.vert ⟨x, hx⟩)) (φ (P.vert ⟨y, hy⟩)) ≤ ((2 * C : ℕ) : ℕ∞)) :
    (y - x).natAbs ≤ 2 * C ^ 2 - C := by
  have h2 := (isNatGraphQuasiIsometry_iff.mp hφ).2.1 (P.vert ⟨x, hx⟩) (P.vert ⟨y, hy⟩)
    (lt_of_le_of_lt hed (WithTop.coe_lt_top _))
  rw [(isIndexedGeodesic_iff.mp hP).2 ⟨x, hx⟩ ⟨y, hy⟩] at h2
  have hmul : ((C - 1 : ℕ) : ℕ∞) * H.edist (φ (P.vert ⟨x, hx⟩)) (φ (P.vert ⟨y, hy⟩)) + C ≤
      ((C - 1 : ℕ) : ℕ∞) * ((2 * C : ℕ) : ℕ∞) + C := by gcongr
  have hnat : (y - x).natAbs ≤ (C - 1) * (2 * C) + C :=
    Nat.cast_le.mp ((h2.trans hmul).trans_eq (by norm_cast))
  have hid : (C - 1) * (2 * C) + C = 2 * C ^ 2 - C := by
    zify [hC, show C ≤ 2 * C ^ 2 by nlinarith]; ring
  omega

private def IndexedPath.rev {V : Type*} {G : SimpleGraph V} {I : Set ℤ}
    (P : IndexedPath G I) : IndexedPath G (Neg.neg ⁻¹' I) where
  vert i := P.vert ⟨-i.1, i.2⟩
  injective a b hab := Subtype.ext (by
    have := congrArg Subtype.val (P.injective hab); dsimp at this; omega)
  adj_succ i hi hi1 := by
    have h1 : -i - 1 ∈ I := by change -(i + 1) ∈ I at hi1; convert hi1 using 1; ring
    have h2 : -i - 1 + 1 ∈ I := by change -i ∈ I at hi; convert hi using 1; ring
    convert G.adj_symm (P.adj_succ h1 h2) using 2 <;> exact Subtype.ext (by dsimp; omega)

private lemma isIndexedGeodesic_rev {V : Type*} {G : SimpleGraph V} {I : Set ℤ}
    {P : IndexedPath G I} (hP : IsIndexedGeodesic P) : IsIndexedGeodesic P.rev :=
  (isIndexedGeodesic_iff).mpr ⟨isIntInterval_neg (isIndexedGeodesic_iff.mp hP).1, fun a b ↦ by
    dsimp [IndexedPath.rev]
    rw [(isIndexedGeodesic_iff.mp hP).2 ⟨-a.1, a.2⟩ ⟨-b.1, b.2⟩]
    exact congrArg (fun n : ℕ ↦ (n : ℕ∞)) (by dsimp; omega)⟩

private lemma exists_greedy_right {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 1 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P) {x : ℤ} (hx : x ∈ I) :
    ∃ (y : ℤ) (hy : y ∈ I), x ≤ y ∧ (y - x).natAbs ≤ 2 * C ^ 2 - C ∧
      H.edist (φ (P.vert ⟨x, hx⟩)) (φ (P.vert ⟨y, hy⟩)) ≤ ((2 * C : ℕ) : ℕ∞) ∧
      (∀ z : ℤ, ∀ hz : z ∈ I,
        H.edist (φ (P.vert ⟨x, hx⟩)) (φ (P.vert ⟨z, hz⟩)) ≤ ((2 * C : ℕ) : ℕ∞) → z ≤ y) ∧
      (x + 1 ∈ I → x < y) := by
  let Qset : Set ℤ := { z : ℤ | ∃ hz : z ∈ I, x ≤ z ∧
    H.edist (φ (P.vert ⟨x, hx⟩)) (φ (P.vert ⟨z, hz⟩)) ≤ ((2 * C : ℕ) : ℕ∞) }
  obtain ⟨y, ⟨hy, hxy, hed⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z ↦ z ∈ Qset)
    ⟨x + (2 * C ^ 2 - C : ℕ), fun z ⟨hz, _, hed⟩ ↦ by
      have := geodesic_qi_bound_diff hC hφ hP hx hz hed; omega⟩ ⟨x, hx, le_rfl, by simp⟩
  refine ⟨y, hy, hxy, geodesic_qi_bound_diff hC hφ hP hx hy hed, hed,
    fun z hz hzd ↦ (le_or_gt z x).elim (fun hzx ↦ hzx.trans hxy) fun hxz ↦ hmax z ⟨hz, hxz.le, hzd⟩,
    fun hx1 ↦ by
      have := hmax (x + 1) ⟨hx1, by omega, geodesic_qi_succ_edist_le hC hφ hP hx hx1 (by omega)⟩
      omega⟩

private lemma exists_greedy_left {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 1 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P) {x : ℤ} (hx : x ∈ I) :
    ∃ (y : ℤ) (hy : y ∈ I), y ≤ x ∧ (x - y).natAbs ≤ 2 * C ^ 2 - C ∧
      H.edist (φ (P.vert ⟨x, hx⟩)) (φ (P.vert ⟨y, hy⟩)) ≤ ((2 * C : ℕ) : ℕ∞) ∧
      (∀ z : ℤ, ∀ hz : z ∈ I,
        H.edist (φ (P.vert ⟨x, hx⟩)) (φ (P.vert ⟨z, hz⟩)) ≤ ((2 * C : ℕ) : ℕ∞) → y ≤ z) ∧
      (x - 1 ∈ I → y < x) := by
  obtain ⟨y', hy', hxy', hd, hed, hmax, hlt⟩ :=
    exists_greedy_right hC hφ (isIndexedGeodesic_rev hP) (show -x ∈ Neg.neg ⁻¹' I by simpa)
  have hrev_x : P.rev.vert ⟨-x, by simpa⟩ = P.vert ⟨x, hx⟩ :=
    vert_congr P (show -(-x) = x by omega)
  have hrev_y : P.rev.vert ⟨y', hy'⟩ = P.vert ⟨-y', hy'⟩ := rfl
  refine ⟨-y', hy', by omega, (by omega : (x - -y').natAbs = (y' - -x).natAbs) ▸ hd,
    by simpa [hrev_x, hrev_y] using hed, fun z hz hzd ↦ ?_,
    fun hx1 ↦ by
      have := hlt (show -x + 1 ∈ Neg.neg ⁻¹' I by simpa [sub_eq_add_neg, add_comm] using hx1)
      omega⟩
  have hrev_z : P.rev.vert ⟨-z, by simpa using hz⟩ = P.vert ⟨z, hz⟩ :=
    vert_congr P (show -(-z) = z by omega)
  have hzd' : H.edist (φ (P.rev.vert ⟨-x, by simpa⟩))
      (φ (P.rev.vert ⟨-z, by simpa using hz⟩)) ≤ ((2 * C : ℕ) : ℕ∞) := by
    rw [hrev_x, hrev_z]; exact hzd
  have := hmax (-z) (by simpa using hz) hzd'; omega

private lemma exists_max_pair_univ {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 2 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {P : IndexedPath G Set.univ} (hP : IsIndexedGeodesic P) :
    ∃ i₀ i₁ : ℤ, i₀ < i₁ ∧ (i₁ - i₀).natAbs ≤ 2 * C ^ 2 - C ∧
      H.edist (φ (P.vert ⟨i₀, Set.mem_univ _⟩)) (φ (P.vert ⟨i₁, Set.mem_univ _⟩)) ≤
        ((2 * C : ℕ) : ℕ∞) ∧
      ∀ x y : ℤ, H.edist (φ (P.vert ⟨x, Set.mem_univ _⟩)) (φ (P.vert ⟨y, Set.mem_univ _⟩)) ≤
        ((2 * C : ℕ) : ℕ∞) → y - x ≤ i₁ - i₀ := by
  classical
  let Dset : Finset ℕ := (Finset.range (2 * C ^ 2 - C + 1)).filter fun d : ℕ ↦
    ∃ x y : ℤ, x ≤ y ∧ y - x = d ∧
      H.edist (φ (P.vert ⟨x, Set.mem_univ _⟩)) (φ (P.vert ⟨y, Set.mem_univ _⟩)) ≤
        ((2 * C : ℕ) : ℕ∞)
  have hC2 : 1 ≤ 2 * C ^ 2 - C := by zify [show C ≤ 2 * C ^ 2 by nlinarith]; nlinarith
  have h1mem : 1 ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    0, 1, by omega, by omega, geodesic_qi_succ_edist_le (by omega) hφ hP
      (Set.mem_univ 0) (Set.mem_univ 1) (by omega)⟩
  have hmem := Finset.mem_filter.mp (Dset.max'_mem ⟨1, h1mem⟩)
  obtain ⟨i₀, i₁, hle, hdiff, hed⟩ := hmem.2
  have h1le : 1 ≤ Dset.max' ⟨1, h1mem⟩ := Finset.le_max' Dset 1 h1mem
  have hd_le : Dset.max' ⟨1, h1mem⟩ ≤ 2 * C ^ 2 - C :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
  refine ⟨i₀, i₁, by omega, by rw [hdiff, Int.natAbs_natCast]; exact hd_le, hed, fun x y hxy ↦ ?_⟩
  rcases le_or_gt y x with hyx | hxy_lt; · omega
  have hbd := geodesic_qi_bound_diff (by omega) hφ hP (Set.mem_univ x) (Set.mem_univ y) hxy
  have hle_max : ((y - x).natAbs : ℤ) ≤ Dset.max' ⟨1, h1mem⟩ := Int.ofNat_le.mpr
    (Finset.le_max' Dset _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), x, y, hxy_lt.le, by omega, hxy⟩))
  rw [← hdiff] at hle_max; omega

/-- Output specification for the path-shadowing construction `mapgeo_strong`. -/
abbrev MapGeoOut {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (C : ℕ) (φ : V → W) {I : Set ℤ} (P : IndexedPath G I)
    (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ I) (k : J → K) : Prop :=
  IsIntInterval K ∧ StrictMono (fun j : J ↦ (k j).1) ∧
  (∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) ∧
  (∀ ⦃i j : J⦄, i.1 < j.1 → (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) →
    (j.1 - i.1).natAbs ≤ 2 * C ^ 2 - C ∧ (k j).1 - (k i).1 ≤ 2 * C ∧
    H.edist (φ (P.vert ⟨i.1, hJI i.2⟩)) (Q.vert (k i)) +
      H.edist (Q.vert (k i)) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ 2 * C ∧
    H.edist (φ (P.vert ⟨i.1, hJI i.2⟩)) (Q.vert (k j)) +
      H.edist (Q.vert (k j)) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ 2 * C) ∧
  (∀ ⦃i j : J⦄, i.1 < j.1 →
    ((j.1 - i.1).natAbs : ℕ∞) ≤ (4 * C ^ 2 - 1) * H.edist (Q.vert (k i)) (Q.vert (k j))) ∧
  (∀ ⦃i j : J⦄, i.1 < j.1 → (k j).1 - (k i).1 ≤ 2 * C * (j.1 - i.1)) ∧
  (∀ j : J, H.edist (φ (P.vert ⟨j.1, hJI j.2⟩)) (Q.vert (k j)) ≤ 2 * C) ∧
  (∀ v : K, ∃ j : J, H.edist (Q.vert v) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ C)

private lemma mapgeo_out_rev {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} {φ : V → W} {I : Set ℤ} {P : IndexedPath G I}
    {K' : Set ℤ} {Q' : IndexedPath H K'} {J' : Set ℤ} (hJ'I' : J' ⊆ Neg.neg ⁻¹' I)
    (k' : J' → K') (hout : MapGeoOut C φ P.rev K' Q' J' hJ'I' k')
    (hcof' : IsIntCofinal J' (Neg.neg ⁻¹' I)) :
    ∃ (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ I) (k : J → K),
      IsIntCofinal J I ∧ MapGeoOut C φ P K Q J hJI k := by
  obtain ⟨hK', hk'_mono, hk'_cov, hcons', h6', h7', h8', h9'⟩ := hout
  let K : Set ℤ := Neg.neg ⁻¹' K'; let Q : IndexedPath H K := Q'.rev
  let J : Set ℤ := Neg.neg ⁻¹' J'; have hJI : J ⊆ I := fun _ hx ↦ by simpa using hJ'I' hx
  have hcof : IsIntCofinal J I := by
    have hc := isIntCofinal_neg hcof'
    rwa [show Neg.neg ⁻¹' (Neg.neg ⁻¹' I) = I by ext x; simp] at hc
  let k : J → K := fun j ↦ ⟨-(k' ⟨-j.1, j.2⟩).1, by change -(-(k' ⟨-j.1, j.2⟩).1) ∈ K'; simp⟩
  have hQ_eq : ∀ j : J, Q.vert (k j) = Q'.vert (k' ⟨-j.1, j.2⟩) := fun j ↦ by
    dsimp [Q, IndexedPath.rev, k]; congr 1; exact Subtype.ext (by dsimp; omega)
  refine ⟨K, Q, J, hJI, k, hcof, isIntInterval_neg hK',
    fun a b hab ↦ neg_lt_neg (hk'_mono (by change -b.1 < -a.1; exact neg_lt_neg hab)), ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro t; obtain ⟨a', b', ha', hb'⟩ := hk'_cov ⟨-t.1, t.2⟩; dsimp at ha' hb'
    refine ⟨⟨-b'.1, by simp [J, b'.2]⟩, ⟨-a'.1, by simp [J, a'.2]⟩, ?_⟩
    have h1 : (k ⟨-b'.1, by simp [J, b'.2]⟩).1 = -(k' b').1 :=
      congrArg (fun j ↦ -(k' j).1) (Subtype.ext (by simp))
    have h2 : (k ⟨-a'.1, by simp [J, a'.2]⟩).1 = -(k' a').1 :=
      congrArg (fun j ↦ -(k' j).1) (Subtype.ext (by simp))
    rw [h1, h2]; omega
  · intro i j hij hno
    have hcr := hcons' (i := ⟨-j.1, j.2⟩) (j := ⟨-i.1, i.2⟩)
      (by change -j.1 < -i.1; exact neg_lt_neg hij)
      fun m hm1 hm2 hmJ ↦ by
        change -j.1 < m at hm1; change m < -i.1 at hm2
        exact hno (-m) (by omega) (by omega) (by simp [J, hmJ])
    rw [hQ_eq i, hQ_eq j]; dsimp [IndexedPath.rev] at hcr
    rw [vert_congr P (show -(-i.1) = i.1 by omega) (hy := hJI i.2),
      vert_congr P (show -(-j.1) = j.1 by omega) (hy := hJI j.2)] at hcr
    refine ⟨(by omega : (j.1 - i.1).natAbs = (-i.1 - -j.1).natAbs) ▸ hcr.1,
      by have := hcr.2.1; dsimp only [k]; omega, ?_, ?_⟩ <;>
    · rw [add_comm, H.edist_comm (u := φ _), H.edist_comm (u := Q'.vert _)]
      first | exact hcr.2.2.2 | exact hcr.2.2.1
  · intro i j hij
    have h6r := h6' (i := ⟨-j.1, j.2⟩) (j := ⟨-i.1, i.2⟩)
      (by change -j.1 < -i.1; exact neg_lt_neg hij)
    rw [hQ_eq i, hQ_eq j, H.edist_comm (u := Q'.vert _)]
    rwa [show (-i.1 - -j.1).natAbs = (j.1 - i.1).natAbs by omega] at h6r
  · intro i j hij
    have h7r := h7' (i := ⟨-j.1, j.2⟩) (j := ⟨-i.1, i.2⟩)
      (by change -j.1 < -i.1; exact neg_lt_neg hij)
    change -(k' ⟨-j.1, j.2⟩).1 - -(k' ⟨-i.1, i.2⟩).1 ≤ _
    dsimp at h7r; linarith
  · intro j; rw [hQ_eq j]
    have := h8' ⟨-j.1, j.2⟩; dsimp [IndexedPath.rev] at this
    rwa [vert_congr P (show -(-j.1) = j.1 by omega) (hy := hJI j.2)] at this
  · intro v; obtain ⟨j', hj'⟩ := h9' ⟨-v.1, v.2⟩
    refine ⟨⟨-j'.1, by simp [J, j'.2]⟩, ?_⟩
    dsimp [IndexedPath.rev, Q] at hj' ⊢; rwa [vert_congr P (rfl : -j'.1 = -j'.1)]

private lemma mapgeo_from_splice {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 2 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P)
    {S : Set ℤ} (hS : IsIntInterval S) (idx : ℤ → ℤ) (hidx_mem : ∀ n : ℤ, idx n ∈ I)
    (hidx_succ : ∀ n : S, idx n.1 < idx (n.1 + 1) ∧
      (idx (n.1 + 1) - idx n.1).natAbs ≤ 2 * C ^ 2 - C)
    (hed_succ : ∀ n : S, H.edist (φ (P.vert ⟨idx n.1, hidx_mem n.1⟩))
      (φ (P.vert ⟨idx (n.1 + 1), hidx_mem (n.1 + 1)⟩)) ≤ ((2 * C : ℕ) : ℕ∞))
    (ha_ne : ∀ n : S,
      φ (P.vert ⟨idx n.1, hidx_mem n.1⟩) ≠ φ (P.vert ⟨idx (n.1 + 1), hidx_mem (n.1 + 1)⟩))
    (hno_short : ∀ h k : S, h.1 + 1 ≤ k.1 →
      ((2 * C : ℕ) : ℕ∞) < H.edist (φ (P.vert ⟨idx h.1, hidx_mem h.1⟩))
        (φ (P.vert ⟨idx (k.1 + 1), hidx_mem (k.1 + 1)⟩)))
    (J : Set ℤ) (hJI : J ⊆ I) (hJ : J = idx '' {n : ℤ | n ∈ S ∨ n - 1 ∈ S}) :
    ∃ (K : Set ℤ) (Q : IndexedPath H K) (k : J → K), MapGeoOut C φ P K Q J hJI k := by
  classical
  let a : ℤ → W := fun n ↦ φ (P.vert ⟨idx n, hidx_mem n⟩)
  let hT_ex := fun n : S ↦ exists_geodesic_isPath (hed_succ n)
  let T : ∀ n : S, H.Walk (a n.1) (a (n.1 + 1)) := fun n ↦ Classical.choose (hT_ex n)
  have hT_spec : ∀ n : S, (T n).IsPath ∧ ((T n).length : ℕ∞) = H.edist (a n.1) (a (n.1 + 1)) ∧
      (T n).length ≤ 2 * C := fun n ↦ Classical.choose_spec (hT_ex n)
  have hT_pos : ∀ n : S, 1 ≤ (T n).length := fun n ↦ Nat.one_le_iff_ne_zero.mpr fun hz ↦ by
    have hg := (hT_spec n).2.1; rw [hz, Nat.cast_zero] at hg
    exact ha_ne n (H.edist_eq_zero_iff.mp hg.symm)
  let Nset : Set ℤ := {n : ℤ | n ∈ S ∨ n - 1 ∈ S}
  have hN_between : ∀ ⦃x y z : ℤ⦄, x ∈ Nset → z ∈ Nset → x ≤ y → y < z → y ∈ S := by
    rintro x y z (hx | hx) (hz | hz) hxy hyz <;> exact hS.mem_of_le hx hz (by omega) (by omega)
  have hidx_diff : ∀ d : ℕ, ∀ x : ℤ, x ∈ Nset → x + d ∈ Nset →
      (d : ℤ) ≤ idx (x + d) - idx x := fun d ↦ by
    induction d with
    | zero => intro x _ _; simp
    | succ d ih =>
      intro x hx hxd
      have hxS : x + d ∈ S := hN_between hx hxd (by omega) (by omega)
      have h2 := (hidx_succ ⟨x + d, hxS⟩).1; have h3 := ih x hx (Or.inl hxS)
      dsimp only at h2; rw [show x + ↑(d + 1) = x + d + 1 by omega]; omega
  have hidx_strict : ∀ ⦃x y : ℤ⦄, x ∈ Nset → y ∈ Nset → x < y → idx x < idx y := fun x y hx hy hxy ↦
    by have h1 := hidx_diff (y - x).toNat x hx (by convert hy using 1; omega)
       rw [show x + ((y - x).toNat : ℤ) = y by omega] at h1; omega
  obtain ⟨K, Q, r, hK, hr_mono, hr_cov, hr_len, hr_supp, hQ_supp⟩ :=
    splicePaths C hS a T (fun n ↦ (hT_spec n).1) (fun n ↦ (hT_spec n).2.1)
      (fun n ↦ (hT_spec n).2.2) hT_pos hno_short
  have hr_congr : ∀ {x y : Nset}, x.1 = y.1 → r x = r y := fun h ↦ by congr 1; exact Subtype.ext h
  have hJ' : ∀ j : J, ∃ n ∈ Nset, idx n = j.1 := fun j ↦ show j.1 ∈ idx '' Nset from hJ ▸ j.2
  let toN (j : J) : Nset := ⟨Classical.choose (hJ' j), (Classical.choose_spec (hJ' j)).1⟩
  have htoN_eq : ∀ j : J, idx (toN j).1 = j.1 := fun j ↦ (Classical.choose_spec (hJ' j)).2
  have htoN_eq_val : ∀ (n : Nset) (hn : idx n.1 ∈ J), (toN ⟨idx n.1, hn⟩).1 = n.1 := fun n hn ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;>
      [have hlt := hidx_strict (toN ⟨idx n.1, hn⟩).2 n.2 h;
       have hlt := hidx_strict n.2 (toN ⟨idx n.1, hn⟩).2 h] <;>
      { rw [htoN_eq] at hlt; exact lt_irrefl _ hlt }
  have htoN_mono : StrictMono toN := fun j₁ j₂ hij ↦ lt_of_not_ge fun hle ↦ hle.eq_or_lt.elim
    (fun h ↦ hij.ne (Subtype.ext ((htoN_eq j₁).symm.trans (h ▸ htoN_eq j₂))))
    fun hlt ↦ hij.not_gt (by
      have := hidx_strict (toN j₂).2 (toN j₁).2 hlt; rwa [htoN_eq, htoN_eq] at this)
  let k : J → K := fun j ↦ r (toN j)
  have hk_mono : StrictMono (fun j : J ↦ (k j).1) := fun _ _ hij ↦ hr_mono (htoN_mono hij)
  have hk_cov : ∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1 := fun t ↦ by
    obtain ⟨n, h1, h2⟩ := hr_cov t
    have hiJ : idx n.1 ∈ J := hJ ▸ ⟨n.1, Or.inl n.2, rfl⟩
    have hjJ : idx (n.1 + 1) ∈ J := hJ ▸ ⟨n.1 + 1, Or.inr (by simp [n.2]), rfl⟩
    exact ⟨⟨idx n.1, hiJ⟩, ⟨idx (n.1 + 1), hjJ⟩,
      by dsimp [k]
         have hc := congrArg Subtype.val (hr_congr (htoN_eq_val ⟨n.1, Or.inl n.2⟩ hiJ))
         exact hc.trans_le h1,
      by dsimp [k]
         have hc := congrArg Subtype.val
           (hr_congr (htoN_eq_val ⟨n.1 + 1, Or.inr (by simp [n.2])⟩ hjJ))
         exact h2.trans_eq hc.symm⟩
  have hbullet8 : ∀ j : J, H.edist (φ (P.vert ⟨j.1, hJI j.2⟩)) (Q.vert (k j)) ≤
      ((2 * C : ℕ) : ℕ∞) := fun j ↦ by
    rcases (toN j).2 with hnS | hn1S
    · have h1 := ((walk_geodesic_mem_edist_sum (hT_spec ⟨_, hnS⟩).2.1
        (hr_supp ⟨_, hnS⟩).1) ▸ le_self_add).trans (Nat.cast_le.mpr (hT_spec ⟨_, hnS⟩).2.2)
      dsimp only [a] at h1; rwa [vert_congr P (htoN_eq j) (hy := hJI j.2)] at h1
    · have hsub : (⟨(toN j).1 - 1, hn1S⟩ : S).1 + 1 = (toN j).1 := by dsimp; omega
      have h1 := ((walk_geodesic_mem_edist_sum (hT_spec ⟨_, hn1S⟩).2.1
        (hr_supp ⟨_, hn1S⟩).2) ▸ le_add_self).trans (Nat.cast_le.mpr (hT_spec ⟨_, hn1S⟩).2.2)
      rw [H.edist_comm]; dsimp only [a] at h1
      simpa [hsub, vert_congr P (htoN_eq j) (hy := hJI j.2)] using h1
  have hcons : ∀ ⦃i j : J⦄, i.1 < j.1 → (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) →
      (j.1 - i.1).natAbs ≤ 2 * C ^ 2 - C ∧ (k j).1 - (k i).1 ≤ 2 * C ∧
      H.edist (φ (P.vert ⟨i.1, hJI i.2⟩)) (Q.vert (k i)) +
        H.edist (Q.vert (k i)) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ ((2 * C : ℕ) : ℕ∞) ∧
      H.edist (φ (P.vert ⟨i.1, hJI i.2⟩)) (Q.vert (k j)) +
        H.edist (Q.vert (k j)) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ ((2 * C : ℕ) : ℕ∞) := by
    intro i j hij hno
    have hlt_ij : (toN i).1 < (toN j).1 := htoN_mono hij
    have hiS : (toN i).1 ∈ S := hN_between (toN i).2 (toN j).2 le_rfl hlt_ij
    have hsucc : (toN j).1 = (toN i).1 + 1 := by
      by_contra hne
      have hm1 : i.1 < idx ((toN i).1 + 1) := by
        rw [← htoN_eq i]; exact (hidx_succ ⟨(toN i).1, hiS⟩).1
      have hm2 : idx ((toN i).1 + 1) < j.1 := by
        rw [← htoN_eq j]; exact hidx_strict (Or.inr (by simp [hiS])) (toN j).2 (by omega)
      exact hno _ hm1 hm2 (hJ ▸ ⟨(toN i).1 + 1, Or.inr (by simp [hiS]), rfl⟩)
    have hk_i : k i = r ⟨(toN i).1, Or.inl hiS⟩ := hr_congr rfl
    have hk_j : k j = r ⟨(toN i).1 + 1, Or.inr (by simp [hiS])⟩ := hr_congr hsucc
    have hsum_i := (walk_geodesic_mem_edist_sum (hT_spec ⟨(toN i).1, hiS⟩).2.1
      (hk_i ▸ (hr_supp ⟨(toN i).1, hiS⟩).1)).symm ▸ Nat.cast_le.mpr (hT_spec _).2.2
    have hsum_j := (walk_geodesic_mem_edist_sum (hT_spec ⟨(toN i).1, hiS⟩).2.1
      (hk_j ▸ (hr_supp ⟨(toN i).1, hiS⟩).2)).symm ▸ Nat.cast_le.mpr (hT_spec _).2.2
    dsimp only [a] at hsum_i hsum_j
    rw [vert_congr P (htoN_eq i) (hy := hJI i.2),
      vert_congr P ((congrArg idx hsucc).symm.trans (htoN_eq j)) (hy := hJI j.2)]
      at hsum_i hsum_j
    exact ⟨by rw [← htoN_eq i, ← htoN_eq j, hsucc]; exact (hidx_succ ⟨(toN i).1, hiS⟩).2,
      by rw [hk_i, hk_j]; exact (hr_len ⟨(toN i).1, hiS⟩).trans (Int.ofNat_le.mpr (hT_spec _).2.2),
      hsum_i, hsum_j⟩
  have hbullet7 : ∀ ⦃i j : J⦄, i.1 < j.1 → (k j).1 - (k i).1 ≤ 2 * C * (j.1 - i.1) := by
    intro i j hij; have hn_lt : (toN i).1 < (toN j).1 := htoN_mono hij
    have hk_steps : ∀ d : ℕ, ∀ x : ℤ, ∀ (hx : x ∈ Nset) (hxd : x + d ∈ Nset),
        (r ⟨x + d, hxd⟩).1 - (r ⟨x, hx⟩).1 ≤ 2 * C * d := fun d ↦ by
      induction d with
      | zero =>
        intro x hx hxd; rw [hr_congr (x := ⟨x + (0 : ℕ), hxd⟩) (y := ⟨x, hx⟩) (by simp)]; simp
      | succ d ih =>
        intro x hx hxd; have hxS : x + d ∈ S := hN_between hx hxd (by omega) (by omega)
        have hstep := (hr_len ⟨x + d, hxS⟩).trans (Int.ofNat_le.mpr (hT_spec ⟨x + d, hxS⟩).2.2)
        dsimp only at hstep; push_cast at hstep
        have hprev := ih x hx (Or.inl hxS)
        have hcon : (r ⟨x + ↑(d + 1), hxd⟩).1 = (r ⟨x + d + 1, Or.inr (by simp [hxS])⟩).1 :=
          congrArg (fun p : K ↦ p.1) (hr_congr (by push_cast; ring))
        rw [hcon]; push_cast; linarith
    have h1 := hk_steps ((toN j).1 - (toN i).1).toNat (toN i).1 (toN i).2
      (by convert (toN j).2 using 2; omega)
    have hcon : r ⟨(toN i).1 + (((toN j).1 - (toN i).1).toNat : ℤ),
        by convert (toN j).2 using 2; omega⟩ = r (toN j) := hr_congr (by dsimp; omega)
    have h2 := hidx_diff ((toN j).1 - (toN i).1).toNat (toN i).1 (toN i).2
      (by convert (toN j).2 using 2; omega)
    rw [hcon] at h1
    rw [show (toN i).1 + (((toN j).1 - (toN i).1).toNat : ℤ) = (toN j).1 by omega,
      htoN_eq i, htoN_eq j] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))
  have hbullet6 : ∀ ⦃i j : J⦄, i.1 < j.1 →
      ((j.1 - i.1).natAbs : ℕ∞) ≤ (4 * C ^ 2 - 1) * H.edist (Q.vert (k i)) (Q.vert (k j)) := by
    intro i j hij
    have hpos_ed : (0 : ℕ∞) < H.edist (Q.vert (k i)) (Q.vert (k j)) := pos_iff_ne_zero.mpr fun hz ↦
      (hk_mono hij).ne (congrArg Subtype.val (Q.injective (H.edist_eq_zero_iff.mp hz)))
    set D : ℕ := (H.edist (Q.vert (k i)) (Q.vert (k j))).toNat
    have hD_eq : H.edist (Q.vert (k i)) (Q.vert (k j)) = D :=
      edist_eq_toNat (indexedPath_edist_le hK Q (hk_mono hij).le (k i).2 (k j).2)
    have hD_pos : 1 ≤ D := by rw [hD_eq] at hpos_ed; exact Nat.cast_pos.mp hpos_ed
    have htri : H.edist (φ (P.vert ⟨i.1, hJI i.2⟩)) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤
        ((D + 4 * C : ℕ) : ℕ∞) := calc
      _ ≤ H.edist (φ (P.vert ⟨i.1, hJI i.2⟩)) (Q.vert (k i)) +
          (H.edist (Q.vert (k i)) (Q.vert (k j)) +
            H.edist (Q.vert (k j)) (φ (P.vert ⟨j.1, hJI j.2⟩))) :=
          H.edist_triangle.trans (add_le_add_right H.edist_triangle _)
      _ ≤ (2 * C : ℕ) + (D + (2 * C : ℕ)) := by
          rw [H.edist_comm (u := Q.vert (k j)), hD_eq]
          exact add_le_add (hbullet8 i) (add_le_add_right (hbullet8 j) _)
      _ = ((D + 4 * C : ℕ) : ℕ∞) := by norm_cast; omega
    have hG := (isNatGraphQuasiIsometry_iff.mp hφ).2.1 (P.vert ⟨i.1, hJI i.2⟩)
      (P.vert ⟨j.1, hJI j.2⟩) (lt_of_le_of_lt htri (WithTop.coe_lt_top _))
    rw [(isIndexedGeodesic_iff.mp hP).2 ⟨i.1, hJI i.2⟩ ⟨j.1, hJI j.2⟩] at hG
    have hmul : ((C - 1 : ℕ) : ℕ∞) *
          H.edist (φ (P.vert ⟨i.1, hJI i.2⟩)) (φ (P.vert ⟨j.1, hJI j.2⟩)) + C ≤
        (((C - 1) * (D + 4 * C) + C : ℕ) : ℕ∞) :=
      (add_le_add (mul_le_mul_of_nonneg_left htri bot_le)
        le_rfl).trans_eq (by norm_cast)
    have hG_nat : (j.1 - i.1).natAbs ≤ (C - 1) * (D + 4 * C) + C := Nat.cast_le.mp (hG.trans hmul)
    have hmul_nat : (C - 1) * (D + 4 * C) + C ≤ (4 * C ^ 2 - 1) * D := by
      zify [show 1 ≤ C by omega, show 1 ≤ 4 * C ^ 2 by nlinarith]
      have h1 : (4 * (C : ℤ) ^ 2 - C) * 1 ≤ (4 * C ^ 2 - C) * D := mul_le_mul_of_nonneg_left
        (by exact_mod_cast hD_pos) (by nlinarith [show (2 : ℤ) ≤ C by exact_mod_cast hC])
      linarith
    rw [hD_eq]; exact_mod_cast hG_nat.trans hmul_nat
  have hbullet9 : ∀ v : K, ∃ j : J, H.edist (Q.vert v) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ C := fun v ↦ by
    obtain ⟨n, hv⟩ := hQ_supp v
    have hle_sum : H.edist (a n.1) (Q.vert v) + H.edist (Q.vert v) (a (n.1 + 1)) ≤
        ((2 * C : ℕ) : ℕ∞) :=
      (walk_geodesic_mem_edist_sum (hT_spec n).2.1 hv).symm ▸ Nat.cast_le.mpr (hT_spec n).2.2
    have h1 := edist_eq_toNat (le_trans le_self_add hle_sum)
    have h2 := edist_eq_toNat (le_trans le_add_self hle_sum)
    set d₁ := (H.edist (a n.1) (Q.vert v)).toNat
    set d₂ := (H.edist (Q.vert v) (a (n.1 + 1))).toNat
    rw [h1, h2] at hle_sum; have hsum_nat : d₁ + d₂ ≤ 2 * C := by exact_mod_cast hle_sum
    dsimp only [a] at h1 h2
    rcases le_or_gt d₁ C with hd1C | hd1gt
    · refine ⟨⟨idx n.1, hJ ▸ ⟨n.1, Or.inl n.2, rfl⟩⟩, ?_⟩
      rw [H.edist_comm, h1]; exact Nat.cast_le.mpr hd1C
    · refine ⟨⟨idx (n.1 + 1), hJ ▸ ⟨n.1 + 1, Or.inr (by simp [n.2]), rfl⟩⟩, ?_⟩
      rw [h2]; exact Nat.cast_le.mpr (by omega)
  exact ⟨K, Q, k, hK, hk_mono, hk_cov, hcons, hbullet6, hbullet7, hbullet8, hbullet9⟩

private lemma mapgeo_two_pts {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 2 ≤ C) {I : Set ℤ} (P : IndexedPath G I) {m M : ℤ} (hmm : m < M)
    (hm : IsLeast I m) (hM : IsGreatest I M) (hdiff : (M - m).natAbs ≤ C)
    {φ : V → W} (hphi : φ (P.vert ⟨m, hm.1⟩) = φ (P.vert ⟨M, hM.1⟩))
    {x : W} (hx : H.Adj (φ (P.vert ⟨m, hm.1⟩)) x) :
    ∃ (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ I) (k : J → K),
      IsIntCofinal J I ∧ MapGeoOut C φ P K Q J hJI k := by
  have hx_ne : φ (P.vert ⟨m, hm.1⟩) ≠ x := H.ne_of_adj hx
  have hed1 : H.edist (φ (P.vert ⟨m, hm.1⟩)) x = 1 := edist_eq_one_of_adj hx
  let K : Set ℤ := Set.Icc 0 1
  let Q : IndexedPath H K :=
    { vert := fun t ↦ if t.1 = 0 then φ (P.vert ⟨m, hm.1⟩) else x
      injective := fun a b hab ↦ Subtype.ext (by
        have ha := a.2; have hb := b.2; simp only [K, Set.mem_Icc] at ha hb
        dsimp at hab; split_ifs at hab <;> [omega; exact absurd hab hx_ne;
          exact absurd hab.symm hx_ne; omega])
      adj_succ := fun i hi hi1 ↦ by
        simp only [K, Set.mem_Icc] at hi hi1; have : i = 0 := by omega
        subst this; simp [hx] }
  let J : Set ℤ := {m, M}
  have hJI : J ⊆ I := by rintro z (rfl | rfl) <;> [exact hm.1; exact hM.1]
  have hmJ : IsLeast J m := ⟨Or.inl rfl, by rintro z (rfl | rfl) <;> omega⟩
  have hMJ : IsGreatest J M := ⟨Or.inr rfl, by rintro z (rfl | rfl) <;> omega⟩
  have hcof : IsIntCofinal J I := (isIntCofinal_iff J I).mpr ⟨hJI, ⟨m, Or.inl rfl⟩,
    fun _ ↦ ⟨fun h ↦ (le_antisymm (h.2 hm.1) (hm.2 h.1)) ▸ hmJ,
      fun h ↦ (le_antisymm (h.2 hmJ.1) (hmJ.2 h.1)) ▸ hm⟩,
    fun _ ↦ ⟨fun h ↦ (le_antisymm (hM.2 h.1) (h.2 hM.1)) ▸ hMJ,
      fun h ↦ (le_antisymm (hMJ.2 h.1) (h.2 hMJ.1)) ▸ hM⟩⟩
  let k : J → K := fun j ↦ if j.1 = m then ⟨0, by simp [K]⟩ else ⟨1, by simp [K]⟩
  have hij_eq : ∀ {i j : J}, i.1 < j.1 → i.1 = m ∧ j.1 = M := fun {i j} hij ↦ by
    have hi : i.1 = m ∨ i.1 = M := i.2; have hj : j.1 = m ∨ j.1 = M := j.2; omega
  have hC2 : C ≤ 2 * C ^ 2 - C := by zify [show C ≤ 2 * C ^ 2 by nlinarith]; nlinarith
  have hC4 : C ≤ 4 * C ^ 2 - 1 := by zify [show 1 ≤ 4 * C ^ 2 by nlinarith]; nlinarith
  have hq0 : Q.vert ⟨0, by simp [K]⟩ = φ (P.vert ⟨m, hm.1⟩) := by simp [Q]
  have hq1 : Q.vert ⟨1, by simp [K]⟩ = x := by simp [Q]
  have hk_0 : ∀ {i : J}, i.1 = m → k i = ⟨0, by simp [K]⟩ := fun hi ↦ by simp [k, hi]
  have hk_1 : ∀ {j : J}, j.1 = M → k j = ⟨1, by simp [K]⟩ := fun hj ↦ by simp [k, hj, hmm.ne']
  refine ⟨K, Q, J, hJI, k, hcof, isIntInterval_Icc 0 1,
    fun _ _ hab ↦ by obtain ⟨ha, hb⟩ := hij_eq hab; simp [hk_0 ha, hk_1 hb],
    fun t ↦ ⟨⟨m, Or.inl rfl⟩, ⟨M, Or.inr rfl⟩, by
      have ht := t.2; simp only [K, Set.mem_Icc] at ht; simp only [k, ↓reduceIte, hmm.ne']; omega⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij _; obtain ⟨hi, hj⟩ := hij_eq hij
    rw [hk_0 hi, hk_1 hj, vert_congr P hi (hy := hm.1), vert_congr P hj (hy := hM.1),
      ← hphi, hq0, hq1, H.edist_self, zero_add, H.edist_comm (u := x), hed1]
    exact ⟨(by rw [hi, hj]; exact hdiff.trans hC2), by dsimp; omega, by simp,
      by exact_mod_cast (by omega : 1 + 1 ≤ 2 * C)⟩
  · intro i j hij; obtain ⟨hi, hj⟩ := hij_eq hij
    rw [hk_0 hi, hk_1 hj, hq0, hq1, hed1, mul_one]
    exact Nat.cast_le.mpr ((by rw [hi, hj]; exact hdiff : (j.1 - i.1).natAbs ≤ C).trans hC4)
  · intro i j hij; obtain ⟨hi, hj⟩ := hij_eq hij
    rw [hk_0 hi, hk_1 hj]; dsimp; nlinarith
  · intro j; rcases j.2 with hj | hj
    · rw [hk_0 hj, vert_congr P hj (hy := hm.1), hq0]; simp
    · rw [Set.mem_singleton_iff] at hj
      rw [hk_1 hj, vert_congr P hj (hy := hM.1), ← hphi, hq1, hed1]
      exact_mod_cast (by omega : 1 ≤ 2 * C)
  · intro v; refine ⟨⟨m, Or.inl rfl⟩, ?_⟩
    by_cases hv0 : v.1 = 0
    · rw [show Q.vert v = φ (P.vert ⟨m, hm.1⟩) by simp [Q, hv0], H.edist_self]; exact bot_le
    · rw [show Q.vert v = x by simp [Q, hv0], H.edist_comm, hed1]; exact_mod_cast (by omega : 1 ≤ C)

private lemma mapgeo_of_isLeast {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 2 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P)
    {m : ℤ} (hm : IsLeast I m) (hneSub : ¬ I.Subsingleton)
    (hguard : ∀ (i : ℤ) (hi : i ∈ I), ∃ x : W, H.Adj (φ (P.vert ⟨i, hi⟩)) x) :
    ∃ (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ I) (k : J → K),
      IsIntCofinal J I ∧ MapGeoOut C φ P K Q J hJI k := by
  classical
  have hI := (isIndexedGeodesic_iff.mp hP).1
  have hm1 : m + 1 ∈ I := by
    rcases Set.not_subsingleton_iff.mp hneSub with ⟨a, ha, b, hb, hab⟩
    have := hm.2 ha; have := hm.2 hb
    exact (lt_or_gt_of_ne hab).elim
      (fun h ↦ hI.mem_of_le hm.1 hb (by omega) (by omega))
      fun h ↦ hI.mem_of_le hm.1 ha (by omega) (by omega)
  let stepR (x : ℤ) : ℤ :=
    if hx : x ∈ I then Classical.choose (exists_greedy_right (by omega) hφ hP hx) else x
  let seq : ℕ → ℤ := Nat.rec m (fun _ x ↦ stepR x)
  have seq_mem : ∀ n : ℕ, seq n ∈ I := fun n ↦ by
    induction n with
    | zero => exact hm.1
    | succ n ih =>
      change stepR (seq n) ∈ I; simp only [stepR, ih, ↓reduceDIte]
      exact Classical.choose (Classical.choose_spec (exists_greedy_right (by omega) hφ hP ih))
  have seq_spec : ∀ n : ℕ, seq n ≤ seq (n + 1) ∧ (seq (n + 1) - seq n).natAbs ≤ 2 * C ^ 2 - C ∧
      H.edist (φ (P.vert ⟨seq n, seq_mem n⟩)) (φ (P.vert ⟨seq (n + 1), seq_mem (n + 1)⟩)) ≤
        ((2 * C : ℕ) : ℕ∞) ∧
      (∀ z : ℤ, ∀ hz : z ∈ I,
        H.edist (φ (P.vert ⟨seq n, seq_mem n⟩)) (φ (P.vert ⟨z, hz⟩)) ≤ ((2 * C : ℕ) : ℕ∞) →
          z ≤ seq (n + 1)) ∧ (seq n + 1 ∈ I → seq n < seq (n + 1)) := fun n ↦ by
    have hsp := Classical.choose_spec
      (Classical.choose_spec (exists_greedy_right (by omega) hφ hP (seq_mem n)))
    have hst : seq (n + 1) =
        Classical.choose (exists_greedy_right (by omega) hφ hP (seq_mem n)) := by
      change stepR (seq n) = _; simp only [stepR, seq_mem n, ↓reduceDIte]
    simpa [hst] using hsp
  have seq_mono : Monotone seq := monotone_nat_of_le_succ fun n ↦ (seq_spec n).1
  have seq_freeze : ∀ n : ℕ, seq n = seq (n + 1) → ∀ k : ℕ, n ≤ k → seq k = seq n := by
    intro n heq k hnk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      have hno : seq n + 1 ∉ I := fun h ↦ absurd ((seq_spec n).2.2.2.2 h) (by omega)
      have h2 := (seq_spec (n + d)).1
      have h3 : seq (n + d + 1) ≤ seq n := le_of_not_gt fun hgt ↦
        hno (hI.mem_of_le (seq_mem n) (seq_mem (n + d + 1)) (by omega) (by omega))
      change seq (n + d + 1) = seq n; omega
  have hseq0 : seq 0 = m := rfl
  by_cases h1edge : seq 1 + 1 ∉ I ∧
      φ (P.vert ⟨seq 0, seq_mem 0⟩) = φ (P.vert ⟨seq 1, seq_mem 1⟩)
  · obtain ⟨hs1_no, hphi_eq⟩ := h1edge
    have hlt01 : m < seq 1 := (seq_spec 0).2.2.2.2 (by simpa [hseq0] using hm1)
    have hM : IsGreatest I (seq 1) := ⟨seq_mem 1, fun z hz ↦ le_of_not_gt fun hgt ↦
      hs1_no (hI.mem_of_le (seq_mem 1) hz (by omega) (by omega))⟩
    have hdiff_le : (seq 1 - m).natAbs ≤ C := by
      have h2 := (isNatGraphQuasiIsometry_iff.mp hφ).2.1
        (P.vert ⟨seq 0, seq_mem 0⟩) (P.vert ⟨seq 1, seq_mem 1⟩) (by rw [hphi_eq]; simp)
      rw [hphi_eq, H.edist_self, mul_zero, zero_add,
        (isIndexedGeodesic_iff.mp hP).2 ⟨seq 0, seq_mem 0⟩ ⟨seq 1, seq_mem 1⟩] at h2
      have hnat : (seq 1 - seq 0).natAbs ≤ C := by exact_mod_cast h2
      simpa [hseq0] using hnat
    obtain ⟨x, hx⟩ := hguard m hm.1
    exact mapgeo_two_pts hC P hlt01 hm hM hdiff_le
      (by rwa [vert_congr P hseq0.symm]) (by rwa [vert_congr P hseq0.symm])
  · let S : Set ℤ := { n : ℤ | 0 ≤ n ∧ seq n.toNat < seq (n.toNat + 1) }
    have h0S : (0 : ℤ) ∈ S := ⟨le_rfl, (seq_spec 0).2.2.2.2 (by simpa [hseq0] using hm1)⟩
    have hS : IsIntInterval S := (isIntInterval_iff S).mpr fun a b c ha hc hab hbc ↦ by
      refine ⟨by have := ha.1; omega, not_le.mp fun hle ↦ ?_⟩
      have heq := le_antisymm (seq_mono (Nat.le_succ b.toNat)) hle
      have := seq_freeze b.toNat heq (c.toNat + 1) (by omega)
      have := seq_freeze b.toNat heq c.toNat (by omega); have := hc.2; omega
    let idx : ℤ → ℤ := fun n ↦ seq n.toNat
    have hidx_mem : ∀ n : ℤ, idx n ∈ I := fun n ↦ seq_mem n.toNat
    have hidx_succ : ∀ n : S, idx n.1 < idx (n.1 + 1) ∧
        (idx (n.1 + 1) - idx n.1).natAbs ≤ 2 * C ^ 2 - C := fun n ↦ by
      have h0 : 0 ≤ n.1 := n.2.1; have hto : (n.1 + 1).toNat = n.1.toNat + 1 := by omega
      change seq n.1.toNat < seq (n.1 + 1).toNat ∧
        (seq (n.1 + 1).toNat - seq n.1.toNat).natAbs ≤ 2 * C ^ 2 - C
      rw [hto]; exact ⟨n.2.2, (seq_spec n.1.toNat).2.1⟩
    have hed_succ : ∀ n : S, H.edist (φ (P.vert ⟨idx n.1, hidx_mem n.1⟩))
        (φ (P.vert ⟨idx (n.1 + 1), hidx_mem (n.1 + 1)⟩)) ≤ ((2 * C : ℕ) : ℕ∞) := fun n ↦ by
      have h0 : 0 ≤ n.1 := n.2.1; have hto : (n.1 + 1).toNat = n.1.toNat + 1 := by omega
      rw [vert_congr P (congrArg seq hto : idx (n.1 + 1) = seq (n.1.toNat + 1))
        (hy := seq_mem (n.1.toNat + 1))]
      exact (seq_spec n.1.toNat).2.2.1
    have ha_ne : ∀ n : S, φ (P.vert ⟨idx n.1, hidx_mem n.1⟩) ≠
        φ (P.vert ⟨idx (n.1 + 1), hidx_mem (n.1 + 1)⟩) := fun n heq_a ↦ by
      have h0 : 0 ≤ n.1 := n.2.1; have hto : (n.1 + 1).toNat = n.1.toNat + 1 := by omega
      rw [vert_congr P (rfl : idx n.1 = seq n.1.toNat) (hy := seq_mem n.1.toNat),
        vert_congr P (congrArg seq hto : idx (n.1 + 1) = seq (n.1.toNat + 1))
          (hy := seq_mem (n.1.toNat + 1))] at heq_a
      rcases Nat.eq_zero_or_pos n.1.toNat with hn0 | hnpos
      · have hs1 : seq 1 + 1 ∈ I := not_not.mp fun h ↦ h1edge ⟨h, by simpa [hn0] using heq_a⟩
        have he0 : H.edist (φ (P.vert ⟨seq 0, seq_mem 0⟩))
            (φ (P.vert ⟨seq 1 + 1, hs1⟩)) ≤ ((2 * C : ℕ) : ℕ∞) := by
          rw [show φ (P.vert ⟨seq 0, seq_mem 0⟩) = φ (P.vert ⟨seq 1, seq_mem 1⟩) from by
            simpa [hn0] using heq_a]
          exact geodesic_qi_succ_edist_le (by omega) hφ hP (seq_mem 1) hs1 (by omega)
        have hle := (seq_spec 0).2.2.2.1 (seq 1 + 1) hs1 he0; rw [Nat.zero_add] at hle; omega
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
        have hed := (seq_spec k).2.2.1
        rw [show φ (P.vert ⟨seq (k + 1), seq_mem (k + 1)⟩) =
          φ (P.vert ⟨seq (k + 2), seq_mem (k + 2)⟩) from by simpa [hk] using heq_a] at hed
        have hle := (seq_spec k).2.2.2.1 (seq (k + 2)) (seq_mem (k + 2)) hed
        have hlt_n := n.2.2; rw [hk] at hlt_n; change seq (k + 1) < seq (k + 2) at hlt_n; omega
    have hno_short : ∀ h k : S, h.1 + 1 ≤ k.1 →
        ((2 * C : ℕ) : ℕ∞) < H.edist (φ (P.vert ⟨idx h.1, hidx_mem h.1⟩))
          (φ (P.vert ⟨idx (k.1 + 1), hidx_mem (k.1 + 1)⟩)) := fun h k hhk ↦ by
      have hh0 : 0 ≤ h.1 := h.2.1; have hk0 : 0 ≤ k.1 := k.2.1
      have hto_k : (k.1 + 1).toNat = k.1.toNat + 1 := by omega
      by_contra hle; push Not at hle
      rw [vert_congr P (congrArg seq hto_k : idx (k.1 + 1) = seq (k.1.toNat + 1))
        (hy := seq_mem (k.1.toNat + 1))] at hle
      have hmax := (seq_spec h.1.toNat).2.2.2.1 (seq (k.1.toNat + 1)) (seq_mem (k.1.toNat + 1)) hle
      have hm1' := seq_mono (show h.1.toNat + 1 ≤ k.1.toNat by omega)
      have hk_lt := k.2.2; omega
    let J : Set ℤ := idx '' {n : ℤ | n ∈ S ∨ n - 1 ∈ S}
    have hJI : J ⊆ I := fun _ ⟨n, _, heq⟩ ↦ heq ▸ hidx_mem n
    obtain ⟨K, Q, k, hout⟩ :=
      mapgeo_from_splice hC hφ hP hS idx hidx_mem hidx_succ hed_succ ha_ne hno_short J hJI rfl
    have hJ_cof : IsIntCofinal J I := by
      refine (isIntCofinal_iff J I).mpr ⟨hJI, ⟨m, 0, Or.inl h0S, rfl⟩, ?_, ?_⟩
      · have hmJ : IsLeast J m := ⟨⟨0, Or.inl h0S, rfl⟩, fun z ⟨n, _, heq⟩ ↦
          heq ▸ hm.2 (seq_mem n.toNat)⟩
        exact fun b ↦ ⟨fun hb ↦ (le_antisymm (hb.2 hm.1) (hm.2 hb.1)) ▸ hmJ,
          fun hb ↦ (le_antisymm (hb.2 hmJ.1) (hmJ.2 hb.1)) ▸ hm⟩
      · intro M
        by_cases hmaxI : ∃ M₀ : ℤ, IsGreatest I M₀
        · obtain ⟨M₀, hM₀⟩ := hmaxI
          have hreach : ∀ d : ℕ, ∀ n : ℕ, (M₀ - seq n).toNat ≤ d → seq n < M₀ →
              ∃ t : ℕ, seq t < seq (t + 1) ∧ seq (t + 1) = M₀ := by
            intro d; induction d with
            | zero => intro n hd hlt; omega
            | succ d ih =>
              intro n hd hlt
              have hn1 : seq n + 1 ∈ I := hI.mem_of_le (seq_mem n) hM₀.1 (by omega) (by omega)
              have hstep := (seq_spec n).2.2.2.2 hn1
              rcases eq_or_lt_of_le (hM₀.2 (seq_mem (n + 1))) with heq | hlt'
              · exact ⟨n, hstep, heq⟩
              · exact ih (n + 1) (by omega) hlt'
          obtain ⟨t, ht_lt, ht_eq⟩ :=
            hreach (M₀ - m).toNat 0 (by simp [hseq0]) (by have := hM₀.2 hm1; omega)
          have htS : (t : ℤ) ∈ S := ⟨by omega, by simpa using ht_lt⟩
          have hMJ : IsGreatest J M₀ := ⟨⟨(t : ℤ) + 1, Or.inr (by simpa using htS), by
              change seq ((t : ℤ) + 1).toNat = M₀
              rw [show ((t : ℤ) + 1).toNat = t + 1 by omega]; exact ht_eq⟩,
            fun z ⟨n, _, heq⟩ ↦ heq ▸ hM₀.2 (seq_mem n.toNat)⟩
          exact ⟨fun hM ↦ (le_antisymm (hM.2 hM₀.1) (hM₀.2 hM.1)) ▸ hMJ,
            fun hM ↦ (le_antisymm (hM.2 hMJ.1) (hMJ.2 hM.1)) ▸ hM₀⟩
        · have hall_succ : ∀ x ∈ I, x + 1 ∈ I := fun x hx ↦ not_not.mp fun hx1 ↦
            hmaxI ⟨x, hx, fun z hz ↦ le_of_not_gt fun hlt ↦
              hx1 (hI.mem_of_le hx hz (by omega) (by omega))⟩
          have hallS : ∀ n : ℕ, (n : ℤ) ∈ S := fun n ↦
            ⟨by omega, by simpa using (seq_spec n).2.2.2.2 (hall_succ (seq n) (seq_mem n))⟩
          refine ⟨fun hM ↦ absurd ⟨M, hM⟩ hmaxI, fun ⟨⟨n, _, heq⟩, hMub⟩ ↦ ?_⟩
          have hgt : M < idx ((n.toNat : ℤ) + 1) := by
            have := (seq_spec n.toNat).2.2.2.2 (hall_succ _ (seq_mem n.toNat))
            change M < seq ((n.toNat : ℤ) + 1).toNat
            rw [show ((n.toNat : ℤ) + 1).toNat = n.toNat + 1 by omega, ← heq]; exact this
          have hmem : idx ((n.toNat : ℤ) + 1) ∈ J :=
            ⟨(n.toNat : ℤ) + 1, Or.inr (by simpa using hallS n.toNat), rfl⟩
          exact absurd hgt (hMub hmem).not_gt
    exact ⟨K, Q, J, hJI, k, hJ_cof, hout⟩

private lemma mapgeo_univ {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 2 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {P : IndexedPath G Set.univ} (hP : IsIndexedGeodesic P) :
    ∃ (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ Set.univ) (k : J → K),
      IsIntCofinal J Set.univ ∧ MapGeoOut C φ P K Q J hJI k := by
  classical
  obtain ⟨i₀, i₁, hlt01, hdiff01, hed01, hmax_diff⟩ := exists_max_pair_univ hC hφ hP
  let stepR (x : ℤ) : ℤ :=
    Classical.choose (exists_greedy_right (by omega) hφ hP (Set.mem_univ x))
  let stepL (x : ℤ) : ℤ :=
    Classical.choose (exists_greedy_left (by omega) hφ hP (Set.mem_univ x))
  let seqR : ℕ → ℤ := Nat.rec i₁ (fun _ x ↦ stepR x)
  let seqL : ℕ → ℤ := Nat.rec i₀ (fun _ x ↦ stepL x)
  have hR_spec : ∀ n : ℕ, seqR n < seqR (n + 1) ∧
      (seqR (n + 1) - seqR n).natAbs ≤ 2 * C ^ 2 - C ∧
      H.edist (φ (P.vert ⟨seqR n, Set.mem_univ _⟩))
        (φ (P.vert ⟨seqR (n + 1), Set.mem_univ _⟩)) ≤ ((2 * C : ℕ) : ℕ∞) ∧
      (∀ z : ℤ, H.edist (φ (P.vert ⟨seqR n, Set.mem_univ _⟩))
        (φ (P.vert ⟨z, Set.mem_univ _⟩)) ≤ ((2 * C : ℕ) : ℕ∞) → z ≤ seqR (n + 1)) := fun n ↦ by
    have hsp := Classical.choose_spec (Classical.choose_spec
      (exists_greedy_right (by omega) hφ hP (Set.mem_univ (seqR n))))
    change seqR n < stepR (seqR n) ∧ _
    exact ⟨hsp.2.2.2.2 (Set.mem_univ _), hsp.2.1, hsp.2.2.1, fun z hz ↦ hsp.2.2.2.1 z _ hz⟩
  have hL_spec : ∀ n : ℕ, seqL (n + 1) < seqL n ∧
      (seqL n - seqL (n + 1)).natAbs ≤ 2 * C ^ 2 - C ∧
      H.edist (φ (P.vert ⟨seqL n, Set.mem_univ _⟩))
        (φ (P.vert ⟨seqL (n + 1), Set.mem_univ _⟩)) ≤ ((2 * C : ℕ) : ℕ∞) ∧
      (∀ z : ℤ, H.edist (φ (P.vert ⟨seqL n, Set.mem_univ _⟩))
        (φ (P.vert ⟨z, Set.mem_univ _⟩)) ≤ ((2 * C : ℕ) : ℕ∞) → seqL (n + 1) ≤ z) := fun n ↦ by
    have hsp := Classical.choose_spec (Classical.choose_spec
      (exists_greedy_left (by omega) hφ hP (Set.mem_univ (seqL n))))
    change stepL (seqL n) < seqL n ∧ _
    exact ⟨hsp.2.2.2.2 (Set.mem_univ _), hsp.2.1, hsp.2.2.1, fun z hz ↦ hsp.2.2.2.1 z _ hz⟩
  have hR_mono : StrictMono seqR := strictMono_nat_of_lt_succ fun n ↦ (hR_spec n).1
  have hL_anti : StrictAnti seqL := strictAnti_nat_of_succ_lt fun n ↦ (hL_spec n).1
  let idx : ℤ → ℤ := fun n ↦ if 0 < n then seqR (n - 1).toNat else seqL (-n).toNat
  have hidx0 : idx 0 = i₀ := by simp [idx, seqL]
  have hidx1 : idx 1 = i₁ := by simp [idx, seqR]
  have hidx_pos : ∀ n : ℤ, 1 ≤ n → idx n = seqR (n - 1).toNat :=
    fun n hn ↦ by simp [idx, show 0 < n by omega]
  have hidx_neg : ∀ n : ℤ, n ≤ 0 → idx n = seqL (-n).toNat :=
    fun n hn ↦ by simp [idx, show ¬ (0 < n) by omega]
  have hidx_succ : ∀ n : (Set.univ : Set ℤ), idx n.1 < idx (n.1 + 1) ∧
      (idx (n.1 + 1) - idx n.1).natAbs ≤ 2 * C ^ 2 - C := by
    rintro ⟨n, _⟩
    rcases lt_trichotomy n 0 with hn_lt | rfl | hn_gt
    · rw [hidx_neg n hn_lt.le, hidx_neg (n + 1) (by omega),
        show (-n).toNat = (-(n + 1)).toNat + 1 by omega]
      exact ⟨(hL_spec _).1,
        (by omega : (seqL (-(n + 1)).toNat - seqL ((-(n + 1)).toNat + 1)).natAbs =
          (seqL ((-(n + 1)).toNat + 1) - seqL (-(n + 1)).toNat).natAbs) ▸
            (hL_spec (-(n + 1)).toNat).2.1⟩
    · dsimp only; rw [show (0 + 1 : ℤ) = 1 from rfl, hidx0, hidx1]; exact ⟨hlt01, hdiff01⟩
    · rw [hidx_pos n (by omega), hidx_pos (n + 1) (by omega),
        show (n + 1 - 1).toNat = (n - 1).toNat + 1 by omega]
      exact ⟨(hR_spec _).1, (hR_spec _).2.1⟩
  have hidx_le : ∀ d : ℕ, ∀ x : ℤ, idx x ≤ idx (x + d) := fun d ↦ by
    induction d with
    | zero => intro x; simp
    | succ d ih =>
      intro x; have h1 := (hidx_succ ⟨x + d, Set.mem_univ _⟩).1; dsimp only at h1
      rw [show x + ↑(d + 1) = x + d + 1 by push_cast; ring]; exact (ih x).trans h1.le
  have hidx_strict : ∀ ⦃x y : ℤ⦄, x < y → idx x < idx y := fun x y hxy ↦ by
    have h1 := (hidx_succ ⟨x, Set.mem_univ _⟩).1; dsimp only at h1
    have h2 := hidx_le (y - (x + 1)).toNat (x + 1)
    rw [show x + 1 + ((y - (x + 1)).toNat : ℤ) = y by omega] at h2; exact h1.trans_le h2
  have hed_succ : ∀ n : (Set.univ : Set ℤ),
      H.edist (φ (P.vert ⟨idx n.1, Set.mem_univ _⟩))
        (φ (P.vert ⟨idx (n.1 + 1), Set.mem_univ _⟩)) ≤ ((2 * C : ℕ) : ℕ∞) := by
    rintro ⟨n, _⟩; rcases lt_trichotomy n 0 with hn_lt | rfl | hn_gt
    · rw [vert_congr P (hidx_neg n hn_lt.le) (hy := Set.mem_univ _),
        vert_congr P (hidx_neg (n + 1) (by omega)) (hy := Set.mem_univ _),
        vert_congr P (congrArg seqL (by omega : (-n).toNat = ((-(n + 1)).toNat + 1)))
          (hy := Set.mem_univ _), H.edist_comm]
      exact (hL_spec _).2.2.1
    · rw [vert_congr P hidx0 (hy := Set.mem_univ _),
        vert_congr P (show idx (0 + 1) = i₁ from hidx1) (hy := Set.mem_univ _)]; exact hed01
    · rw [vert_congr P (hidx_pos n (by omega)) (hy := Set.mem_univ _),
        vert_congr P (hidx_pos (n + 1) (by omega)) (hy := Set.mem_univ _),
        vert_congr P (congrArg seqR (by omega : (n + 1 - 1).toNat = (n - 1).toNat + 1))
          (hy := Set.mem_univ _)]
      exact (hR_spec _).2.2.1
  have ha_ne : ∀ n : (Set.univ : Set ℤ),
      φ (P.vert ⟨idx n.1, Set.mem_univ _⟩) ≠ φ (P.vert ⟨idx (n.1 + 1), Set.mem_univ _⟩) := by
    rintro ⟨n, _⟩ heq_a; dsimp only at heq_a; rcases lt_trichotomy n 0 with hn_lt | rfl | hn_gt
    · have h1 := geodesic_qi_succ_edist_le (by omega) hφ hP
        (Set.mem_univ (idx n)) (Set.mem_univ (idx n - 1)) (by omega)
      rw [heq_a, vert_congr P (hidx_neg (n + 1) (by omega)) (hy := Set.mem_univ _)] at h1
      have hmin := (hL_spec (-(n + 1)).toNat).2.2.2 (idx n - 1) h1
      have hcon : seqL ((-(n + 1)).toNat + 1) = idx n := by
        rw [hidx_neg n hn_lt.le]; exact congrArg seqL (by omega : (-(n + 1)).toNat + 1 = (-n).toNat)
      omega
    · have h1 := geodesic_qi_succ_edist_le (by omega) hφ hP
        (Set.mem_univ i₁) (Set.mem_univ (i₁ + 1)) (by omega)
      have h01 : φ (P.vert ⟨i₀, Set.mem_univ _⟩) = φ (P.vert ⟨i₁, Set.mem_univ _⟩) := by
        simpa [hidx0, hidx1] using heq_a
      rw [← h01] at h1; have := hmax_diff i₀ (i₁ + 1) h1; omega
    · have h1 := geodesic_qi_succ_edist_le (by omega) hφ hP
        (Set.mem_univ (idx (n + 1))) (Set.mem_univ (idx (n + 1) + 1)) (by omega)
      rw [← heq_a, vert_congr P (hidx_pos n (by omega)) (hy := Set.mem_univ _)] at h1
      have hmax := (hR_spec (n - 1).toNat).2.2.2 (idx (n + 1) + 1) h1
      have hcon : seqR ((n - 1).toNat + 1) = idx (n + 1) := by
        rw [hidx_pos (n + 1) (by omega)]
        exact congrArg seqR (by omega : (n - 1).toNat + 1 = (n + 1 - 1).toNat)
      omega
  have hno_short : ∀ h k : (Set.univ : Set ℤ), h.1 + 1 ≤ k.1 →
      ((2 * C : ℕ) : ℕ∞) < H.edist (φ (P.vert ⟨idx h.1, Set.mem_univ _⟩))
        (φ (P.vert ⟨idx (k.1 + 1), Set.mem_univ _⟩)) := by
    rintro ⟨h, _⟩ ⟨k, _⟩ hhk; dsimp at hhk; by_contra hle; push Not at hle
    rcases lt_or_ge 0 h with hh_pos | hh_nonpos
    · have h1 : idx (h + 1) < idx (k + 1) := hidx_strict (by omega)
      rw [vert_congr P (hidx_pos h hh_pos) (hy := Set.mem_univ _)] at hle
      have hmax := (hR_spec (h - 1).toNat).2.2.2 (idx (k + 1)) hle
      have hcon : seqR ((h - 1).toNat + 1) = idx (h + 1) := by
        rw [hidx_pos (h + 1) (by omega)]
        exact congrArg seqR (by omega : (h - 1).toNat + 1 = (h + 1 - 1).toNat)
      omega
    · rcases le_or_gt (k + 1) 0 with hk_nonpos | hk_pos
      · have h_lt : idx h < idx k := hidx_strict (by omega)
        rw [H.edist_comm, vert_congr P (hidx_neg (k + 1) hk_nonpos) (hy := Set.mem_univ _)] at hle
        have hmin := (hL_spec (-(k + 1)).toNat).2.2.2 (idx h) hle
        have hcon : seqL ((-(k + 1)).toNat + 1) = idx k := by
          rw [hidx_neg k (by omega)]
          exact congrArg seqL (by omega : (-(k + 1)).toNat + 1 = (-k).toNat)
        omega
      · have hle_h : idx h ≤ i₀ := by
          rw [hidx_neg h hh_nonpos, ← hidx0, hidx_neg 0 le_rfl]
          exact hL_anti.antitone (Nat.zero_le _)
        have hge_k : i₁ ≤ idx (k + 1) := by
          rw [hidx_pos (k + 1) hk_pos, ← hidx1, hidx_pos 1 le_rfl]
          exact hR_mono.monotone (Nat.zero_le _)
        have hlt_strict : idx h < i₀ ∨ i₁ < idx (k + 1) := by
          by_cases hh0 : h = 0
          · right; rw [hidx_pos (k + 1) hk_pos, ← hidx1, hidx_pos 1 le_rfl]
            exact hR_mono (by omega : 0 < (k + 1 - 1).toNat)
          · left; rw [hidx_neg h hh_nonpos, ← hidx0, hidx_neg 0 le_rfl]
            exact hL_anti (by omega : 0 < (-h).toNat)
        have := hmax_diff (idx h) (idx (k + 1)) hle; rcases hlt_strict with h1 | h2 <;> omega
  let J : Set ℤ := idx '' {n : ℤ | n ∈ (Set.univ : Set ℤ) ∨ n - 1 ∈ (Set.univ : Set ℤ)}
  obtain ⟨K, Q, k, hout⟩ :=
    mapgeo_from_splice hC hφ hP ((isIntInterval_iff _).mpr fun _ _ _ _ _ _ _ ↦ trivial)
      idx (fun _ ↦ Set.mem_univ _) hidx_succ hed_succ ha_ne hno_short J (Set.subset_univ _) rfl
  have hJ_eq : J = Set.range idx := by ext z; simp [J]
  have hJ_cof : IsIntCofinal J Set.univ := by
    refine (isIntCofinal_iff J Set.univ).mpr
      ⟨Set.subset_univ J, ⟨idx 0, ⟨0, Or.inl trivial, rfl⟩⟩, ?_, ?_⟩
    · intro m; refine ⟨fun hm ↦ absurd (hm.2 (Set.mem_univ (m - 1))) (by omega), fun hm ↦ ?_⟩
      obtain ⟨n, rfl⟩ := (hJ_eq ▸ hm.1 : m ∈ Set.range idx)
      exact absurd (hm.2 ⟨n - 1, Or.inl trivial, rfl⟩)
        (not_le_of_gt (hidx_strict (show n - 1 < n by omega)))
    · intro M; refine ⟨fun hM ↦ absurd (hM.2 (Set.mem_univ (M + 1))) (by omega), fun hM ↦ ?_⟩
      obtain ⟨n, rfl⟩ := (hJ_eq ▸ hM.1 : M ∈ Set.range idx)
      exact absurd (hM.2 ⟨n + 1, Or.inl trivial, rfl⟩)
        (not_le_of_gt (hidx_strict (show n < n + 1 by omega)))
  exact ⟨K, Q, J, Set.subset_univ J, k, hJ_cof, hout⟩

/-- Strong form of `2.4` (`mapgeo`) yielding sharp consecutive-gap bounds `2 * C ^ 2 - C`. -/
theorem mapgeo_strong {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 2 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P)
    (hguard : I = ∅ ∨ I.Subsingleton ∨
      ∀ (i : ℤ) (hi : i ∈ I), ∃ x : W, H.Adj (φ (P.vert ⟨i, hi⟩)) x) :
    ∃ (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ I) (k : J → K),
      (I.Nonempty → IsIntCofinal J I) ∧ MapGeoOut C φ P K Q J hJI k := by
  by_cases hsub : I.Subsingleton
  · rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · refine ⟨∅, emptyIndexedPath H, ∅, Set.Subset.rfl, fun j ↦ False.elim j.2,
        fun ⟨_, hx⟩ ↦ False.elim hx, isIntInterval_empty, fun a ↦ False.elim a.2,
        fun t ↦ False.elim t.2, fun a ↦ False.elim a.2, fun a ↦ False.elim a.2,
        fun a ↦ False.elim a.2, fun j ↦ False.elim j.2, fun v ↦ False.elim v.2⟩
    · have hIeq : I = {i₀} := hsub.eq_singleton_of_mem hi₀; subst hIeq
      let Q := singletonIndexedPath H (φ (P.vert ⟨i₀, rfl⟩))
      let k : ({i₀} : Set ℤ) → ({0} : Set ℤ) := fun _ ↦ ⟨0, rfl⟩
      have hcof : IsIntCofinal {i₀} {i₀} := (isIntCofinal_iff _ _).mpr
        ⟨Set.Subset.rfl, ⟨i₀, rfl⟩, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
      have hsing : ∀ {a b : ({i₀} : Set ℤ)}, a.1 < b.1 → False := fun {a b} hab ↦ by
        have ha : a.1 = i₀ := a.2; have hb : b.1 = i₀ := b.2; omega
      refine ⟨{0}, Q, {i₀}, Set.Subset.rfl, k, fun _ ↦ hcof, isIntInterval_singleton 0,
        fun _ _ h ↦ (hsing h).elim,
        fun t ↦ ⟨⟨i₀, rfl⟩, ⟨i₀, rfl⟩, by have ht : t.1 = 0 := t.2; simp [k, ht]⟩,
        fun _ _ h ↦ (hsing h).elim, fun _ _ h ↦ (hsing h).elim, fun _ _ h ↦ (hsing h).elim,
        fun j ↦ by obtain rfl : j = ⟨i₀, rfl⟩ := Subtype.ext j.2; simp [Q],
        fun _ ↦ ⟨⟨i₀, rfl⟩, by simp [Q]⟩⟩
  · have hne : I.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hem ↦ hsub (hem ▸ Set.subsingleton_empty)
    have hnbr : ∀ (i : ℤ) (hi : i ∈ I), ∃ x : W, H.Adj (φ (P.vert ⟨i, hi⟩)) x := by
      rcases hguard with rfl | h1 | h2
      · exact absurd hne (by simp)
      · exact absurd h1 hsub
      · exact h2
    by_cases hmin : ∃ m : ℤ, IsLeast I m
    · obtain ⟨m, hm⟩ := hmin
      obtain ⟨K, Q, J, hJI, k, hcof, hout⟩ := mapgeo_of_isLeast hC hφ hP hm hsub hnbr
      exact ⟨K, Q, J, hJI, k, fun _ ↦ hcof, hout⟩
    · by_cases hmax : ∃ M : ℤ, IsGreatest I M
      · obtain ⟨M, hM⟩ := hmax
        have hm' : IsLeast (Neg.neg ⁻¹' I) (-M) :=
          ⟨by simpa using hM.1, fun z hz ↦ by have := hM.2 hz; omega⟩
        have hsub' : ¬ (Neg.neg ⁻¹' I).Subsingleton := fun hs ↦ hsub fun a ha b hb ↦ by
          have := hs (show -a ∈ Neg.neg ⁻¹' I by simpa) (show -b ∈ Neg.neg ⁻¹' I by simpa); omega
        obtain ⟨K', Q', J', hJ'I', k', hcof', hout'⟩ :=
          mapgeo_of_isLeast hC hφ (isIndexedGeodesic_rev hP) hm' hsub' (fun i hi ↦ hnbr (-i) hi)
        obtain ⟨K, Q, J, hJI, k, hcof, hout⟩ := mapgeo_out_rev hJ'I' k' hout' hcof'
        exact ⟨K, Q, J, hJI, k, fun _ ↦ hcof, hout⟩
      · have hIeq : I = Set.univ :=
          isIntInterval_eq_univ_of_no_extremum (isIndexedGeodesic_iff.mp hP).1 hne hmin hmax
        subst hIeq
        obtain ⟨K, Q, J, hJI, k, hcof, hout⟩ := mapgeo_univ hC hφ hP
        exact ⟨K, Q, J, hJI, k, fun _ ↦ hcof, hout⟩

/-- Repaired `2.4` (`as2.tex:369-464`): maps a geodesic `P` under a `(C - 1, C)`-quasi-isometry
`φ` (`2 ≤ C`) to a path `Q` in `H` with cofinal sub-index `J ⊆ I` whenever `I` is empty,
subsingleton, or `φ(P)` stays in components of size at least `2`. -/
theorem mapgeo {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : ℕ} (hC : 2 ≤ C) {φ : V → W} (hφ : G.IsNatGraphQuasiIsometry H (C - 1) C φ)
    {I : Set ℤ} {P : IndexedPath G I} (hP : IsIndexedGeodesic P)
    (hguard : I = ∅ ∨ I.Subsingleton ∨
      ∀ (i : ℤ) (hi : i ∈ I), ∃ x : W, H.Adj (φ (P.vert ⟨i, hi⟩)) x) :
    ∃ (K : Set ℤ) (Q : IndexedPath H K) (J : Set ℤ) (hJI : J ⊆ I) (k : J → K),
      IsIntInterval K ∧ (I.Nonempty → IsIntCofinal J I) ∧
      StrictMono (fun j : J ↦ (k j).1) ∧
      (∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) ∧
      (∀ ⦃i j : J⦄, i.1 ≤ j.1 → (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) →
        j.1 - i.1 ≤ 2 * C ^ 2 ∧ (k j).1 - (k i).1 ≤ 2 * C) ∧
      (∀ ⦃i j : J⦄, i.1 < j.1 →
        ((j.1 - i.1).natAbs : ℕ∞) ≤ (4 * C ^ 2 - 1) * H.edist (Q.vert (k i)) (Q.vert (k j))) ∧
      (∀ ⦃i j : J⦄, i.1 < j.1 → (k j).1 - (k i).1 ≤ 2 * C * (j.1 - i.1)) ∧
      (∀ j : J, H.edist (φ (P.vert ⟨j.1, hJI j.2⟩)) (Q.vert (k j)) ≤ 2 * C) ∧
      (∀ v : K, ∃ j : J, H.edist (Q.vert v) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ C) := by
  obtain ⟨K, Q, J, hJI, k, hcof, hK, hmono, hcov, hcons, h6, h7, h8, h9⟩ :=
    mapgeo_strong hC hφ hP hguard
  refine ⟨K, Q, J, hJI, k, hK, hcof, hmono, hcov, fun i j hij hno ↦ ?_, h6, h7, h8, h9⟩
  rcases eq_or_lt_of_le hij with heq | hlt
  · have : k j = k i := by congr 1; exact Subtype.ext heq.symm
    rw [heq, this]; simp
  · have hc := hcons hlt hno
    have hle : (j.1 - i.1).natAbs ≤ 2 * C ^ 2 := hc.1.trans (Nat.sub_le _ _)
    exact ⟨le_trans (by omega : j.1 - i.1 ≤ ((2 * C ^ 2 : ℕ) : ℤ)) (by push_cast; rfl), hc.2.1⟩


end Papers.arxiv_2509_09031
