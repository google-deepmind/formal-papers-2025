module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12723.BarTableaux
public import Papers.arxiv_2510_12723.HEPStackSlash
public import Papers.arxiv_2510_12723.HInP
public import Papers.arxiv_2510_12723.EInP

/-!
# Recursions and Algebraic Expansions of `E^+` in `E`, `H`, and `P`

Formalizes Sections 4.1 and 4.2 (`psymTM_draft7.tex`, lines 886-965) of `arXiv:2510.12723v1`
inside `namespace Papers.arxiv_2510_12723` under standard Lean axioms:

- `wbtPairSplit`: greedy identical-pair bijection
  `WBT d ≃ Σ k : {k : ℕ // 2 * k ≤ d}, WBT k.1 × SBT (d - 2 * k.1)` preserving monomial weights
  and detecting strictness via `(wbtPairSplit d T).1.1 = 0 ↔ T.IsStrict`.
- Proposition `prop:HU-rec` (`HGen_eq_sum_EPlusGen_mul_adams_HGen`):
  `H_d = ∑_{k=0}^{⌊d/2⌋} H_{k^2} E^+_{d-2k}` over any commutative ring `R`.
- Proposition (Section 4.2, `EPlusGen_eq_sum_HGen_mul_adams_EGen`):
  `E^+_d = ∑_{k=0}^{⌊d/2⌋} H_{d-2k} E_{k^2}` via the sign-reversing involution `F'` on
  `Σ k : {k : ℕ // 2 * k ≤ d}, WBT (d - 2 * k.1) × SBT k.1`.
- Proposition `prop:E+-HEP`: algebraic expansions of `E^+_d`, `adamsHom r (EPlusGen R d)`, and
  `evalBlock (EPlusGen R) b` in the `E`, `H`, and `P` bases (`EPlusGen_eq_sum_typeE_EGen`,
  `EPlusGen_eq_sum_typeH_HGen`, `EPlusGen_eq_sum_typeP_PGen`, and Adams-scaled counterparts).

## Source correspondence

Source file: `psymTM_draft7.tex`:
- Section 4.1 (`prop:HU-rec`, lines 888-908): `wbtPairSplit`,
  `HGen_eq_sum_EPlusGen_mul_adams_HGen`.
- Section 4.2 (lines 910-965, `prop:E+-HEP`): `EPlusGen_eq_sum_HGen_mul_adams_EGen`,
  `EPlusGen_eq_sum_typeE_EGen`, `EPlusGen_eq_sum_typeH_HGen`, `EPlusGen_eq_sum_typeP_PGen`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset MvPowerSeries

/-! ### Private Fiber and Sorting Helpers -/

private noncomputable def scaleFiber {α : Type*} (r : ℕ+) (fib : MonoExp → Finset α)
    (e : MonoExp) : Finset α :=
  if ∀ p ∈ e.support, (r : ℕ) ∣ e p then fib (e.mapRange (· / (r : ℕ)) (Nat.zero_div _))
  else ∅

private theorem mem_scaleTwoFiber_iff {α : Type*} {m : α → MonoExp}
    (fib : MonoExp → Finset α) (hfib : ∀ a e, a ∈ fib e ↔ m a = e) (a : α) (e : MonoExp) :
    a ∈ scaleFiber 2 fib e ↔ 2 • m a = e := by
  dsimp only [scaleFiber]; split_ifs with hdvd
  · rw [hfib]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h]; ext p
      exact if hp : p ∈ e.support then Nat.mul_div_cancel' (hdvd p hp)
        else by simp [Finsupp.notMem_support_iff.mp hp]
    · rw [← h]; ext p; simp [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · simp only [Finset.notMem_empty, false_iff]
    exact fun h ↦ hdvd fun p _ ↦ h ▸ dvd_mul_right 2 (m a p)

private theorem coeff_adamsHom_eq_sum_scaleFiber {R α : Type*} [CommRing R] (r : ℕ+) {g : PSym R}
    (fib : MonoExp → Finset α) (w : α → R) (hg : ∀ e, g.1.coeff e = ∑ a ∈ fib e, w a)
    (e : MonoExp) : (adamsHom r g).1.coeff e = ∑ a ∈ scaleFiber r fib e, w a := by
  classical
  change (expand (r : ℕ) r.ne_zero g.1).coeff e = _; dsimp only [scaleFiber]
  by_cases hdvd : ∀ p ∈ e.support, (r : ℕ) ∣ e p
  · rw [ite_eq_left hdvd]
    have hm : (r : ℕ) • e.mapRange (· / (r : ℕ)) (Nat.zero_div _) = e := Finsupp.ext fun p ↦
      Nat.mul_div_cancel' (if hp : p ∈ e.support then hdvd p hp else
        (Finsupp.notMem_support_iff.mp hp).symm ▸ dvd_zero _)
    conv_lhs => rw [← hm]
    rw [coeff_expand_smul, hg]
  · rw [ite_eq_right hdvd, Finset.sum_empty]; push Not at hdvd
    rcases hdvd with ⟨_, _, hp⟩; exact coeff_expand_of_not_dvd _ r.ne_zero g.1 hp

private theorem prodFiber_pairwiseDisjoint {α β : Type*} {m₁ : α → MonoExp} {m₂ : β → MonoExp}
    {fib₁ : MonoExp → Finset α} {fib₂ : MonoExp → Finset β}
    (h₁ : ∀ a e, a ∈ fib₁ e ↔ m₁ a = e) (h₂ : ∀ b e, b ∈ fib₂ e ↔ m₂ b = e) (e : MonoExp) :
    (Finset.antidiagonal e : Set (MonoExp × MonoExp)).PairwiseDisjoint
      fun x ↦ fib₁ x.1 ×ˢ fib₂ x.2 :=
  fun _ _ _ _ hxy ↦ Finset.disjoint_left.mpr fun _ hx hy ↦ by
    rw [Finset.mem_product, h₁, h₂] at hx hy
    exact hxy (Prod.ext (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2))

private noncomputable def prodFiber {ι : Type*} (s : Finset ι) {α β : ι → Type*}
    (fib₁ : (i : ι) → MonoExp → Finset (α i)) (fib₂ : (i : ι) → MonoExp → Finset (β i))
    (m₁ : (i : ι) → α i → MonoExp) (m₂ : (i : ι) → β i → MonoExp)
    (h₁ : ∀ i a e, a ∈ fib₁ i e ↔ m₁ i a = e) (h₂ : ∀ i b e, b ∈ fib₂ i e ↔ m₂ i b = e)
    (e : MonoExp) : Finset (Σ i : ι, α i × β i) :=
  s.sigma fun i ↦ (Finset.antidiagonal e).disjiUnion
    (fun x ↦ fib₁ i x.1 ×ˢ fib₂ i x.2) (prodFiber_pairwiseDisjoint (h₁ i) (h₂ i) e)

private theorem mem_prodFiber_iff {ι : Type*} (s : Finset ι) {α β : ι → Type*}
    (fib₁ : (i : ι) → MonoExp → Finset (α i)) (fib₂ : (i : ι) → MonoExp → Finset (β i))
    (m₁ : (i : ι) → α i → MonoExp) (m₂ : (i : ι) → β i → MonoExp)
    (h₁ : ∀ i a e, a ∈ fib₁ i e ↔ m₁ i a = e) (h₂ : ∀ i b e, b ∈ fib₂ i e ↔ m₂ i b = e)
    {e : MonoExp} {p : Σ i : ι, α i × β i} :
    p ∈ prodFiber s fib₁ fib₂ m₁ m₂ h₁ h₂ e ↔ p.1 ∈ s ∧ m₁ p.1 p.2.1 + m₂ p.1 p.2.2 = e := by
  classical
  rw [prodFiber, Finset.mem_sigma]; refine and_congr_right fun _ ↦ ?_
  rw [Finset.mem_disjiUnion]; simp only [mem_antidiagonal, mem_product, h₁, h₂, Prod.exists]
  exact ⟨fun ⟨_, _, he, ha, hb⟩ ↦ by rw [← he, ← ha, ← hb], fun h ↦ ⟨_, _, h, rfl, rfl⟩⟩

private theorem coeff_sum_mul_eq_sum_prodFiber {R ι : Type*} [CommRing R]
    (s : Finset ι) (F G : ι → PSym R) {α β : ι → Type*}
    (fib₁ : (i : ι) → MonoExp → Finset (α i)) (fib₂ : (i : ι) → MonoExp → Finset (β i))
    (m₁ : (i : ι) → α i → MonoExp) (m₂ : (i : ι) → β i → MonoExp)
    (h₁ : ∀ i a e, a ∈ fib₁ i e ↔ m₁ i a = e) (h₂ : ∀ i b e, b ∈ fib₂ i e ↔ m₂ i b = e)
    (w₁ : (i : ι) → α i → R) (w₂ : (i : ι) → β i → R)
    (hF : ∀ i e, (F i).1.coeff e = ∑ a ∈ fib₁ i e, w₁ i a)
    (hG : ∀ i e, (G i).1.coeff e = ∑ b ∈ fib₂ i e, w₂ i b) (e : MonoExp) :
    (∑ i ∈ s, F i * G i).1.coeff e =
      ∑ p ∈ prodFiber s fib₁ fib₂ m₁ m₂ h₁ h₂ e, w₁ p.1 p.2.1 * w₂ p.1 p.2.2 := by
  classical
  rw [show (∑ i ∈ s, F i * G i).1 = ∑ i ∈ s, (F i * G i).1 from map_sum (PSym R).val _ s,
    map_sum (MvPowerSeries.coeff e), prodFiber, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Subalgebra.coe_mul, MvPowerSeries.coeff_mul, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show MvPowerSeries.coeff x.1 (F i : MvPowerSeries (ℕ+ × ℕ+) R) =
      ∑ a ∈ fib₁ i x.1, w₁ i a from hF i x.1,
    show MvPowerSeries.coeff x.2 (G i : MvPowerSeries (ℕ+ × ℕ+) R) =
      ∑ b ∈ fib₂ i x.2, w₂ i b from hG i x.2, Finset.sum_mul_sum, ← Finset.sum_product']

private def finHalfEquiv (d : ℕ) : Fin (d / 2 + 1) ≃ {k : ℕ // 2 * k ≤ d} where
  toFun k := ⟨k.1, by omega⟩
  invFun k := ⟨k.1, by have := k.2; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_range_half_eq_sum_range_ite {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : ℕ → M) :
    (∑ k ∈ Finset.range (d / 2 + 1), f k) =
      ∑ k ∈ Finset.range (d + 1), if 2 * k ≤ d then f k else 0 := by
  rw [← Finset.sum_filter]
  have hflt : (Finset.range (d + 1)).filter (fun k ↦ 2 * k ≤ d) = Finset.range (d / 2 + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hflt]

private def sortBars (bs : List Bar) : List Bar := (bs : Multiset Bar).sort (· ≤ ·)

private theorem sortBars_sorted (bs : List Bar) : (sortBars bs).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

private theorem sortBars_perm (bs : List Bar) : (sortBars bs).Perm bs :=
  Multiset.coe_eq_coe.mp (Multiset.sort_eq (bs : Multiset Bar) (· ≤ ·))

/-! ### Section 4.1: Greedy Pair-Split Bijection `wbtPairSplit` and `prop:HU-rec` -/

private def pairSplitBars : List Bar → List Bar × List Bar
  | [] => ([], [])
  | [b] => ([], [b])
  | a :: b :: rest =>
    if a = b then
      let res := pairSplitBars rest
      (a :: res.1, res.2)
    else
      let res := pairSplitBars (b :: rest)
      (res.1, a :: res.2)

private theorem pairSplitBars_sublist :
    ∀ bs : List Bar, List.Sublist (pairSplitBars bs).1 bs ∧ List.Sublist (pairSplitBars bs).2 bs
  | [] => ⟨List.Sublist.refl [], List.Sublist.refl []⟩
  | [b] => ⟨List.nil_sublist [b], List.Sublist.refl [b]⟩
  | a :: b :: rest => by
    dsimp only [pairSplitBars]; split_ifs
    · have ih := pairSplitBars_sublist rest
      exact ⟨List.Sublist.cons_cons a (List.Sublist.cons b ih.1),
        List.Sublist.cons a (List.Sublist.cons b ih.2)⟩
    · have ih := pairSplitBars_sublist (b :: rest)
      exact ⟨List.Sublist.cons a ih.1, List.Sublist.cons_cons a ih.2⟩

private theorem pairSplitBars_perm :
    ∀ bs : List Bar, ((pairSplitBars bs).1 ++ (pairSplitBars bs).1 ++ (pairSplitBars bs).2).Perm bs
  | [] => List.Perm.refl []
  | [b] => List.Perm.refl [b]
  | a :: b :: rest => by
    dsimp only [pairSplitBars]; split_ifs with hab
    · subst hab; have ih := pairSplitBars_perm rest
      have hp : ((a :: (pairSplitBars rest).1) ++ (a :: (pairSplitBars rest).1) ++
          (pairSplitBars rest).2).Perm (a :: a ::
            ((pairSplitBars rest).1 ++ (pairSplitBars rest).1 ++ (pairSplitBars rest).2)) := by
        simp [List.append_assoc]
      exact hp.trans ((ih.cons a).cons a)
    · have ih := pairSplitBars_perm (b :: rest)
      exact List.perm_middle.trans (ih.cons a)

private theorem pairSplitBars_snd_strict :
    ∀ {bs : List Bar}, bs.Pairwise (· ≤ ·) → (pairSplitBars bs).2.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [b], _ => List.pairwise_singleton _ _
  | a :: b :: rest, hs => by
    have hpa := List.pairwise_cons.mp hs
    have hpb := List.pairwise_cons.mp hpa.2
    dsimp only [pairSplitBars]; split_ifs with hab
    · exact pairSplitBars_snd_strict hpb.2
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, pairSplitBars_snd_strict hpa.2⟩
      rcases List.mem_cons.mp ((pairSplitBars_sublist (b :: rest)).2.subset hx) with rfl | hrest
      · exact lt_of_le_of_ne (hpa.1 x List.mem_cons_self) hab
      · exact lt_of_lt_of_le (lt_of_le_of_ne (hpa.1 b List.mem_cons_self) hab) (hpb.1 x hrest)

private theorem pairSplitBars_fst_nil_iff :
    ∀ {bs : List Bar}, bs.Pairwise (· ≤ ·) → ((pairSplitBars bs).1 = [] ↔ bs.Pairwise (· < ·))
  | [], _ => by simp [pairSplitBars]
  | [b], _ => by simp [pairSplitBars]
  | a :: b :: rest, hs => by
    have hpa := List.pairwise_cons.mp hs
    have hpb := List.pairwise_cons.mp hpa.2
    dsimp only [pairSplitBars]; split_ifs with hab
    · subst hab; simp [List.pairwise_cons]
    · rw [pairSplitBars_fst_nil_iff hpa.2]; conv_rhs => rw [List.pairwise_cons]
      refine ⟨fun hstr ↦ ⟨fun x hx ↦ ?_, hstr⟩, fun h ↦ h.2⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact lt_of_le_of_ne (hpa.1 x List.mem_cons_self) hab
      · exact lt_of_lt_of_le (lt_of_le_of_ne (hpa.1 b List.mem_cons_self) hab) (hpb.1 x hrest)

private theorem pairSplitBars_count :
    ∀ {bs : List Bar}, bs.Pairwise (· ≤ ·) → ∀ x : Bar,
      (pairSplitBars bs).1.count x = bs.count x / 2 ∧
        (pairSplitBars bs).2.count x = bs.count x % 2
  | [], _, x => by simp [pairSplitBars]
  | [b], _, x => by by_cases h : b = x <;> simp [pairSplitBars, h]
  | a :: b :: rest, hs, x => by
    have hpa := List.pairwise_cons.mp hs
    have hpb := List.pairwise_cons.mp hpa.2
    dsimp only [pairSplitBars]; split_ifs with hab
    · subst hab; obtain ⟨ih1, ih2⟩ := pairSplitBars_count hpb.2 x
      by_cases hxa : a = x
      · subst hxa; simp only [List.count_cons_self, ih1, ih2]; exact ⟨by omega, by omega⟩
      · simp only [List.count_cons_of_ne hxa]; exact ⟨ih1, ih2⟩
    · obtain ⟨ih1, ih2⟩ := pairSplitBars_count hpa.2 x
      have ha_lt : ∀ y ∈ b :: rest, a < y := fun y hy ↦
        (List.mem_cons.mp hy).elim (· ▸ lt_of_le_of_ne (hpa.1 b List.mem_cons_self) hab)
          fun hyr ↦ lt_of_lt_of_le (lt_of_le_of_ne (hpa.1 b List.mem_cons_self) hab) (hpb.1 y hyr)
      have ha_not : a ∉ b :: rest := fun hmem ↦ lt_irrefl a (ha_lt a hmem)
      by_cases hxa : a = x
      · subst hxa
        have h1 : (pairSplitBars (b :: rest)).1.count a = 0 :=
          List.count_eq_zero.mpr fun hm ↦ ha_not ((pairSplitBars_sublist _).1.subset hm)
        have h2 : (pairSplitBars (b :: rest)).2.count a = 0 :=
          List.count_eq_zero.mpr fun hm ↦ ha_not ((pairSplitBars_sublist _).2.subset hm)
        simp only [List.count_cons_self, List.count_eq_zero.mpr ha_not, h1, h2]
        decide
      · simp only [List.count_cons_of_ne hxa]; exact ⟨ih1, ih2⟩

private theorem wsPair_ext {d : ℕ}
    {p q : Σ k : {k : ℕ // 2 * k ≤ d}, WBT k.1 × SBT (d - 2 * k.1)}
    (h1 : p.2.1.bars = q.2.1.bars) (h2 : p.2.2.toWBT.bars = q.2.2.toWBT.bars) : p = q := by
  rcases p with ⟨⟨k₁, hk₁⟩, U₁, V₁⟩; rcases q with ⟨⟨k₂, hk₂⟩, U₂, V₂⟩
  dsimp only at h1 h2
  have hk : k₁ = k₂ := by
    have hs := congrArg (fun l : List Bar ↦ (l.map Bar.lenNat).sum) h1
    rwa [U₁.sum_len, U₂.sum_len] at hs
  subst hk; congr 1; exact Prod.ext (WBT.ext h1) (SBT.ext (WBT.ext h2))

private def wbtPairSplitToFun (d : ℕ) (T : WBT d) :
    Σ k : {k : ℕ // 2 * k ≤ d}, WBT k.1 × SBT (d - 2 * k.1) :=
  have hsum : 2 * ((pairSplitBars T.bars).1.map Bar.lenNat).sum +
      ((pairSplitBars T.bars).2.map Bar.lenNat).sum = d := by
    have hp := ((pairSplitBars_perm T.bars).map Bar.lenNat).sum_eq
    simp only [List.map_append, List.sum_append] at hp
    have hT := T.sum_len
    omega
  have hsum2 : ((pairSplitBars T.bars).2.map Bar.lenNat).sum =
      d - 2 * ((pairSplitBars T.bars).1.map Bar.lenNat).sum := by omega
  ⟨⟨((pairSplitBars T.bars).1.map Bar.lenNat).sum, by omega⟩,
    ⟨(pairSplitBars T.bars).1, T.sorted.sublist (pairSplitBars_sublist T.bars).1, rfl⟩,
    ⟨⟨(pairSplitBars T.bars).2, T.sorted.sublist (pairSplitBars_sublist T.bars).2, hsum2⟩,
      (WBT.isStrict_iff _).mpr (pairSplitBars_snd_strict T.sorted)⟩⟩

private def wbtPairSplitInvFun (d : ℕ)
    (p : Σ k : {k : ℕ // 2 * k ≤ d}, WBT k.1 × SBT (d - 2 * k.1)) : WBT d :=
  let bars := sortBars (p.2.1.bars ++ p.2.1.bars ++ p.2.2.toWBT.bars)
  have hsum : (bars.map Bar.lenNat).sum = d := by
    rw [((sortBars_perm _).map Bar.lenNat).sum_eq]
    simp only [List.map_append, List.sum_append, p.2.1.sum_len, p.2.2.toWBT.sum_len]
    have := p.1.2; omega
  ⟨bars, sortBars_sorted _, hsum⟩

/-- Greedy identical-pair splitting bijection
`WBT d ≃ Σ k : {k : ℕ // 2 * k ≤ d}, WBT k.1 × SBT (d - 2 * k.1)` from Section 4.1
(`prop:HU-rec`) of `arXiv:2510.12723v1`. Scans down `T` to form disjoint pairs of consecutive
identical bars (`F(T)`) and leaves unpaired bars in `G(T)`. -/
def wbtPairSplit (d : ℕ) :
    WBT d ≃ Σ k : {k : ℕ // 2 * k ≤ d}, WBT k.1 × SBT (d - 2 * k.1) where
  toFun := wbtPairSplitToFun d
  invFun := wbtPairSplitInvFun d
  left_inv T := WBT.ext <|
    ((sortBars_perm _).trans (pairSplitBars_perm T.bars)).eq_of_pairwise'
      (wbtPairSplitInvFun d (wbtPairSplitToFun d T)).sorted T.sorted
  right_inv p := wsPair_ext
    (by
      let T := wbtPairSplitInvFun d p
      refine (List.perm_iff_count.mpr fun x ↦ ?_).eq_of_pairwise'
        (T.sorted.sublist (pairSplitBars_sublist T.bars).1) p.2.1.sorted
      change (pairSplitBars T.bars).1.count x = p.2.1.bars.count x
      rw [(pairSplitBars_count T.sorted x).1]
      change (sortBars (p.2.1.bars ++ p.2.1.bars ++ p.2.2.toWBT.bars)).count x / 2 =
        p.2.1.bars.count x
      rw [(sortBars_perm _).count_eq]
      have hc : p.2.2.toWBT.bars.count x ≤ 1 :=
        List.nodup_iff_count_le_one.mp ((WBT.isStrict_iff_nodup _).mp p.2.2.strict) x
      simp only [List.count_append]; omega)
    (by
      let T := wbtPairSplitInvFun d p
      refine (List.perm_iff_count.mpr fun x ↦ ?_).eq_of_pairwise'
        (T.sorted.sublist (pairSplitBars_sublist T.bars).2) p.2.2.toWBT.sorted
      change (pairSplitBars T.bars).2.count x = p.2.2.toWBT.bars.count x
      rw [(pairSplitBars_count T.sorted x).2]
      change (sortBars (p.2.1.bars ++ p.2.1.bars ++ p.2.2.toWBT.bars)).count x % 2 =
        p.2.2.toWBT.bars.count x
      rw [(sortBars_perm _).count_eq]
      have hc : p.2.2.toWBT.bars.count x ≤ 1 :=
        List.nodup_iff_count_le_one.mp ((WBT.isStrict_iff_nodup _).mp p.2.2.strict) x
      simp only [List.count_append]; omega)

theorem wbtPairSplit_bars_perm (d : ℕ) (T : WBT d) :
    ((wbtPairSplit d T).2.1.bars ++ (wbtPairSplit d T).2.1.bars ++
      (wbtPairSplit d T).2.2.toWBT.bars).Perm T.bars :=
  pairSplitBars_perm T.bars

@[simp]
theorem wbtPairSplit_monom (d : ℕ) (T : WBT d) :
    2 • (wbtPairSplit d T).2.1.monom + (wbtPairSplit d T).2.2.monom = T.monom := by
  rw [SBT.monom_def, WBT.monom_def, WBT.monom_def, WBT.monom_def, two_smul]
  have hp := ((wbtPairSplit_bars_perm d T).map Bar.monom).sum_eq
  simpa only [List.map_append, List.sum_append, add_assoc] using hp

@[simp]
theorem wbtPairSplit_symm_monom (d : ℕ)
    (p : Σ k : {k : ℕ // 2 * k ≤ d}, WBT k.1 × SBT (d - 2 * k.1)) :
    ((wbtPairSplit d).symm p).monom = 2 • p.2.1.monom + p.2.2.monom :=
  (wbtPairSplit_monom d ((wbtPairSplit d).symm p)).symm.trans (by
    rw [(wbtPairSplit d).apply_symm_apply])

theorem wbtPairSplit_empty_fst_iff (d : ℕ) (T : WBT d) :
    (wbtPairSplit d T).1.1 = 0 ↔ T.IsStrict := by
  have hnil : ((pairSplitBars T.bars).1.map Bar.lenNat).sum = 0 ↔
      (pairSplitBars T.bars).1 = [] := by
    cases h : (pairSplitBars T.bars).1 with
    | nil => simp
    | cons b _ =>
      have hb := b.lenNat_pos
      simp only [List.map_cons, List.sum_cons, List.cons_ne_nil, iff_false]; omega
  change ((pairSplitBars T.bars).1.map Bar.lenNat).sum = 0 ↔ T.IsStrict
  rw [hnil, pairSplitBars_fst_nil_iff T.sorted, WBT.isStrict_iff]

theorem wbtPairSplit_pos_fst_iff (d : ℕ) (T : WBT d) :
    0 < (wbtPairSplit d T).1.1 ↔ ¬ T.IsStrict := by
  rw [Nat.pos_iff_ne_zero, ne_eq, wbtPairSplit_empty_fst_iff d T]

theorem wbtPairSplit_symm_isStrict_iff (d : ℕ)
    (p : Σ k : {k : ℕ // 2 * k ≤ d}, WBT k.1 × SBT (d - 2 * k.1)) :
    ((wbtPairSplit d).symm p).IsStrict ↔ p.1.1 = 0 := by
  rw [← wbtPairSplit_empty_fst_iff, (wbtPairSplit d).apply_symm_apply]

theorem wbtPairSplit_snd_bars_of_isStrict {d : ℕ} {T : WBT d} (hT : T.IsStrict) :
    (wbtPairSplit d T).2.2.toWBT.bars = T.bars := by
  have hk0 : (wbtPairSplit d T).1.1 = 0 := (wbtPairSplit_empty_fst_iff d T).mpr hT
  have hF : (wbtPairSplit d T).2.1.bars = [] := by
    cases hf : (wbtPairSplit d T).2.1.bars with
    | nil => rfl
    | cons b _ =>
      have hs := (wbtPairSplit d T).2.1.sum_len
      rw [hf, List.map_cons, List.sum_cons, hk0] at hs
      have := b.lenNat_pos; omega
  have hp := wbtPairSplit_bars_perm d T
  rw [hF, List.nil_append, List.nil_append] at hp
  exact hp.eq_of_pairwise' (wbtPairSplit d T).2.2.toWBT.sorted T.sorted

theorem wbtPairSplit_symm_bars_of_zero {d : ℕ}
    (p : Σ k : {k : ℕ // 2 * k ≤ d}, WBT k.1 × SBT (d - 2 * k.1)) (h0 : p.1.1 = 0) :
    ((wbtPairSplit d).symm p).bars = p.2.2.toWBT.bars := by
  have hF : p.2.1.bars = [] := by
    cases hf : p.2.1.bars with
    | nil => rfl
    | cons b _ =>
      have hs := p.2.1.sum_len
      rw [hf, List.map_cons, List.sum_cons, h0] at hs
      have := b.lenNat_pos; omega
  change sortBars (p.2.1.bars ++ p.2.1.bars ++ p.2.2.toWBT.bars) = p.2.2.toWBT.bars
  have hp : (sortBars (p.2.1.bars ++ p.2.1.bars ++ p.2.2.toWBT.bars)).Perm p.2.2.toWBT.bars := by
    simpa [hF] using sortBars_perm (p.2.1.bars ++ p.2.1.bars ++ p.2.2.toWBT.bars)
  exact hp.eq_of_pairwise' (sortBars_sorted _) p.2.2.toWBT.sorted

private abbrev WSPair (d : ℕ) : Type :=
  Σ k : Fin (d / 2 + 1), WBT k.1 × SBT (d - 2 * k.1)
private noncomputable def wsMonom {d : ℕ} (p : WSPair d) : MonoExp :=
  2 • p.2.1.monom + p.2.2.monom
private theorem mem_scaleTwoWbt_iff (d : ℕ) (k : Fin (d / 2 + 1)) (U : WBT k.1) (e : MonoExp) :
    U ∈ scaleFiber 2 (wbtFiber k.1) e ↔ 2 • U.monom = e :=
  mem_scaleTwoFiber_iff _ (fun _ _ ↦ mem_wbtFiber_iff) U e
private noncomputable def wsFiber (d : ℕ) (e : MonoExp) : Finset (WSPair d) :=
  prodFiber (Finset.univ : Finset (Fin (d / 2 + 1)))
    (fun k ↦ scaleFiber 2 (wbtFiber k.1)) (fun k ↦ sbtFiber (d - 2 * k.1))
    (fun _ U ↦ 2 • U.monom) (fun _ ↦ SBT.monom)
    (mem_scaleTwoWbt_iff d) (fun _ _ _ ↦ mem_sbtFiber_iff) e
private theorem mem_wsFiber_iff {d : ℕ} {p : WSPair d} {e : MonoExp} :
    p ∈ wsFiber d e ↔ wsMonom p = e := by
  rw [wsFiber, mem_prodFiber_iff]; exact ⟨(·.2), fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private def wbtPairSplitFin (d : ℕ) : WBT d ≃ WSPair d :=
  (wbtPairSplit d).trans (Equiv.sigmaCongrLeft' (finHalfEquiv d).symm)

private theorem wbtPairSplitFin_monom (d : ℕ) (T : WBT d) :
    wsMonom (wbtPairSplitFin d T) = T.monom := by
  have hm := wbtPairSplit_monom d T
  change wsMonom ((Equiv.sigmaCongrLeft' (finHalfEquiv d).symm) (wbtPairSplit d T)) = T.monom
  rcases hw : wbtPairSplit d T with ⟨⟨k, hk⟩, U, V⟩
  rw [hw] at hm
  dsimp only [Equiv.sigmaCongrLeft', Equiv.coe_fn_mk, finHalfEquiv, Equiv.coe_fn_symm_mk]
  exact hm

/-- **Proposition (`prop:HU-rec`)**:
`H_d = ∑_{k=0}^{⌊d/2⌋} H_{k^2} E^+_{d-2k}` over any commutative ring `R`. -/
theorem HGen_eq_sum_EPlusGen_mul_adams_HGen (R : Type*) [CommRing R] (d : ℕ) :
    HGen R d = ∑ k ∈ Finset.range (d / 2 + 1),
      adamsHom 2 (HGen R k) * EPlusGen R (d - 2 * k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ adamsHom 2 (HGen R k) * EPlusGen R (d - 2 * k))]
  refine PSym.eq_of_fiber_equiv (wbtFiber d) (wsFiber d) (fun _ _ ↦ mem_wbtFiber_iff)
    (fun _ _ ↦ mem_wsFiber_iff) (fun _ ↦ (1 : R)) (fun _ ↦ (1 : R))
    (coeff_HGen_eq_sum_wbtFiber d) (fun e ↦ ?_) (wbtPairSplitFin d) (wbtPairSplitFin_monom d)
    (fun _ ↦ rfl)
  rw [wsFiber, coeff_sum_mul_eq_sum_prodFiber Finset.univ
    (fun k : Fin (d / 2 + 1) ↦ adamsHom 2 (HGen R k.1))
    (fun k : Fin (d / 2 + 1) ↦ EPlusGen R (d - 2 * k.1))
    (fun k ↦ scaleFiber 2 (wbtFiber k.1)) (fun k ↦ sbtFiber (d - 2 * k.1))
    (fun _ U ↦ 2 • U.monom) (fun _ ↦ SBT.monom)
    (mem_scaleTwoWbt_iff d) (fun _ _ _ ↦ mem_sbtFiber_iff)
    (fun _ _ ↦ (1 : R)) (fun _ _ ↦ (1 : R))
    (fun k e' ↦ coeff_adamsHom_eq_sum_scaleFiber 2 (wbtFiber k.1) (fun _ ↦ (1 : R))
      (coeff_HGen_eq_sum_wbtFiber k.1) e')
    (fun k e' ↦ coeff_EPlusGen_eq_sum_sbtFiber (d - 2 * k.1) e') e]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_one (1 : R)

/-- Equivalent form of `prop:HU-rec` summed over `0 ≤ k ≤ d` with zero out-of-range terms. -/
theorem HGen_eq_sum_range_EPlusGen_mul_adams_HGen (R : Type*) [CommRing R] (d : ℕ) :
    HGen R d = ∑ k ∈ Finset.range (d + 1),
      if 2 * k ≤ d then adamsHom 2 (HGen R k) * EPlusGen R (d - 2 * k) else 0 := by
  rw [HGen_eq_sum_EPlusGen_mul_adams_HGen, sum_range_half_eq_sum_range_ite]

/-! ### Section 4.2: Sign-Reversing Involution `F'` and `E^+_d = ∑ H_{d-2k} E_{k^2}` -/

private def firstAdjPair? : List Bar → Option Bar
  | [] | [_] => none
  | a :: b :: rest => if a = b then some a else firstAdjPair? (b :: rest)

private theorem firstAdjPair_none_iff_nodup :
    ∀ bs : List Bar, bs.Pairwise (· ≤ ·) → (firstAdjPair? bs = none ↔ bs.Nodup)
  | [], _ => by simp [firstAdjPair?]
  | [_], _ => by simp [firstAdjPair?]
  | a :: b :: rest, hs => by
    have hpa := List.pairwise_cons.mp hs
    dsimp only [firstAdjPair?]
    by_cases hab : a = b
    · subst hab; simp [List.nodup_cons]
    · simp only [hab, ↓reduceIte, firstAdjPair_none_iff_nodup (b :: rest) hpa.2]
      conv_rhs => rw [List.nodup_cons]
      refine ⟨fun hnd ↦ ⟨fun hmem ↦ ?_, hnd⟩, fun ⟨_, hnd⟩ ↦ hnd⟩
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hab rfl
      · exact hab (le_antisymm (hpa.1 b List.mem_cons_self)
          ((List.pairwise_cons.mp hpa.2).1 a htail))

private theorem firstAdjPair_some_count_ge_two :
    ∀ {bs : List Bar} {U : Bar}, firstAdjPair? bs = some U → 2 ≤ bs.count U
  | [], _, h | [_], _, h => by simp [firstAdjPair?] at h
  | a :: b :: rest, U, h => by
    dsimp only [firstAdjPair?] at h; split_ifs at h with hab
    · subst hab; obtain rfl := Option.some.inj h; simp
    · have ih := firstAdjPair_some_count_ge_two h; rw [List.count_cons]; omega

private theorem firstAdjPair_some_min_dup :
    ∀ {bs : List Bar} {U : Bar}, bs.Pairwise (· ≤ ·) → firstAdjPair? bs = some U →
      ∀ x, 2 ≤ bs.count x → U ≤ x
  | [], _, _, h | [_], _, _, h => by simp [firstAdjPair?] at h
  | a :: b :: rest, U, hs, h => by
    have hpa := List.pairwise_cons.mp hs
    dsimp only [firstAdjPair?] at h; split_ifs at h with hab
    · subst hab; obtain rfl := Option.some.inj h; intro x hx
      have hxin : x ∈ a :: a :: rest := List.count_pos_iff.mp (by omega)
      rcases List.mem_cons.mp hxin with rfl | hx'
      · exact le_rfl
      · exact hpa.1 x hx'
    · intro x hx
      have hne : a ≠ x := by
        rintro rfl
        have h1 : 1 ≤ (b :: rest).count a := by rw [List.count_cons_self] at hx; omega
        rcases List.mem_cons.mp (List.count_pos_iff.mp h1) with rfl | htail
        · exact hab rfl
        · exact hab (le_antisymm (hpa.1 b List.mem_cons_self)
            ((List.pairwise_cons.mp hpa.2).1 a htail))
      rw [List.count_cons_of_ne hne] at hx
      exact firstAdjPair_some_min_dup hpa.2 h x hx

private theorem firstAdjPair_eq_of_pairwise {bs : List Bar} (hs : bs.Pairwise (· ≤ ·))
    {U : Bar} (hc : 2 ≤ bs.count U) (hmin : ∀ x, 2 ≤ bs.count x → U ≤ x) :
    firstAdjPair? bs = some U := by
  cases h : firstAdjPair? bs with
  | none =>
    have hle := List.nodup_iff_count_le_one.mp ((firstAdjPair_none_iff_nodup bs hs).mp h) U
    omega
  | some V =>
    have hUV : U = V := le_antisymm (hmin V (firstAdjPair_some_count_ge_two h))
      (firstAdjPair_some_min_dup hs h U hc)
    rw [hUV]

private def erasePairOnce (U : Bar) (bs : List Bar) : List Bar := (bs.erase U).erase U

private theorem erasePairOnce_pairwise {U : Bar} {bs : List Bar} (hs : bs.Pairwise (· ≤ ·)) :
    (erasePairOnce U bs).Pairwise (· ≤ ·) :=
  (hs.sublist List.erase_sublist).sublist List.erase_sublist

private theorem erasePairOnce_sublist (U : Bar) (bs : List Bar) :
    List.Sublist (erasePairOnce U bs) bs :=
  List.erase_sublist.trans List.erase_sublist

private theorem sortBars_twice_erasePairOnce {B : Bar} {bs : List Bar}
    (hs : bs.Pairwise (· ≤ ·)) (hc : 2 ≤ bs.count B) :
    sortBars (B :: B :: erasePairOnce B bs) = bs := by
  have h1 : B ∈ bs := List.count_pos_iff.mp (by omega)
  have h2 : B ∈ bs.erase B := by rw [← List.count_pos_iff, List.count_erase_self]; omega
  have hp : (sortBars (B :: B :: erasePairOnce B bs)).Perm bs :=
    (sortBars_perm _).trans (((List.perm_cons_erase h2).symm.cons B).trans
      (List.perm_cons_erase h1).symm)
  exact hp.eq_of_pairwise' (sortBars_sorted _) hs

private theorem erasePairOnce_sortBars_twice {A : Bar} {bs : List Bar} (hs : bs.Pairwise (· ≤ ·)) :
    erasePairOnce A (sortBars (A :: A :: bs)) = bs := by
  refine (List.perm_iff_count.mpr fun x ↦ ?_).eq_of_pairwise'
    (erasePairOnce_pairwise (sortBars_sorted _)) hs
  change (((sortBars (A :: A :: bs)).erase A).erase A).count x = bs.count x
  by_cases hx : x = A
  · subst hx; simp [List.count_erase_self, (sortBars_perm _).count_eq]
  · simp [List.count_erase_of_ne hx, (sortBars_perm _).count_eq,
      List.count_cons_of_ne (Ne.symm hx)]

private theorem erasePairOnce_sum {M : Type*} [AddCommMonoid M] (f : Bar → M) {U : Bar}
    {bs : List Bar} (hc : 2 ≤ bs.count U) :
    ((erasePairOnce U bs).map f).sum + f U + f U = (bs.map f).sum := by
  have h1 : U ∈ bs := List.count_pos_iff.mp (by omega)
  have h2 : U ∈ bs.erase U := by rw [← List.count_pos_iff, List.count_erase_self]; omega
  have hsum1 := ((List.perm_cons_erase h1).symm.map f).sum_eq
  have hsum2 := ((List.perm_cons_erase h2).symm.map f).sum_eq
  rw [List.map_cons, List.sum_cons] at hsum1 hsum2
  rw [erasePairOnce, ← hsum1, ← hsum2]; abel

private theorem wbt_len_twice_le_of_count {m : ℕ} (W : WBT m) {U : Bar}
    (hc : 2 ≤ W.bars.count U) : 2 * U.lenNat ≤ m := by
  have hs := erasePairOnce_sum Bar.lenNat hc
  rw [W.sum_len] at hs; omega

private abbrev WSPair' (d : ℕ) : Type :=
  Σ k : Fin (d / 2 + 1), WBT (d - 2 * k.1) × SBT k.1
private noncomputable def wsPair'Monom {d : ℕ} (p : WSPair' d) : MonoExp :=
  p.2.1.monom + 2 • p.2.2.monom
private theorem mem_scaleTwoSbt_iff (d : ℕ) (k : Fin (d / 2 + 1)) (V : SBT k.1) (e : MonoExp) :
    V ∈ scaleFiber 2 (sbtFiber k.1) e ↔ 2 • V.monom = e :=
  mem_scaleTwoFiber_iff _ (fun _ _ ↦ mem_sbtFiber_iff) V e
private noncomputable def wsPair'Fiber (d : ℕ) (e : MonoExp) : Finset (WSPair' d) :=
  prodFiber (Finset.univ : Finset (Fin (d / 2 + 1)))
    (fun k ↦ wbtFiber (d - 2 * k.1)) (fun k ↦ scaleFiber 2 (sbtFiber k.1))
    (fun _ ↦ WBT.monom) (fun _ V ↦ 2 • V.monom)
    (fun _ _ _ ↦ mem_wbtFiber_iff) (mem_scaleTwoSbt_iff d) e
private theorem mem_wsPair'Fiber_iff {d : ℕ} {p : WSPair' d} {e : MonoExp} :
    p ∈ wsPair'Fiber d e ↔ wsPair'Monom p = e := by
  rw [wsPair'Fiber, mem_prodFiber_iff]; exact ⟨(·.2), fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private theorem wsPair'_ext {d : ℕ} {p q : WSPair' d}
    (h1 : p.2.1.bars = q.2.1.bars) (h2 : p.2.2.toWBT.bars = q.2.2.toWBT.bars) : p = q := by
  rcases p with ⟨k₁, U₁, V₁⟩; rcases q with ⟨k₂, U₂, V₂⟩
  dsimp only at h1 h2
  have hk : k₁ = k₂ := Fin.ext <| by
    have hs := congrArg (fun l : List Bar ↦ (l.map Bar.lenNat).sum) h2
    rwa [V₁.toWBT.sum_len, V₂.toWBT.sum_len] at hs
  subst hk; congr 1; exact Prod.ext (WBT.ext h1) (SBT.ext (WBT.ext h2))

private def movePairUtoV {d : ℕ} (p : WSPair' d) (B : Bar) (hB : 2 ≤ p.2.1.bars.count B)
    (hlt : ∀ x ∈ p.2.2.toWBT.bars, B < x) : WSPair' d :=
  have h2B : 2 * B.lenNat ≤ d - 2 * p.1.1 := wbt_len_twice_le_of_count p.2.1 hB
  let k' := p.1.1 + B.lenNat
  have hk' : k' < d / 2 + 1 := by omega
  have hsumU : ((erasePairOnce B p.2.1.bars).map Bar.lenNat).sum = d - 2 * k' := by
    have hs := erasePairOnce_sum Bar.lenNat hB
    rw [p.2.1.sum_len] at hs; omega
  have hsumV : ((B :: p.2.2.toWBT.bars).map Bar.lenNat).sum = k' := by
    rw [List.map_cons, List.sum_cons, p.2.2.toWBT.sum_len, Nat.add_comm]
  ⟨⟨k', hk'⟩,
    ⟨erasePairOnce B p.2.1.bars, erasePairOnce_pairwise p.2.1.sorted, hsumU⟩,
    ⟨⟨B :: p.2.2.toWBT.bars, List.pairwise_cons.mpr ⟨fun x hx ↦ (hlt x hx).le, p.2.2.toWBT.sorted⟩,
      hsumV⟩, (WBT.isStrict_iff _).mpr (List.pairwise_cons.mpr
        ⟨hlt, (WBT.isStrict_iff _).mp p.2.2.strict⟩)⟩⟩

private def moveHeadVtoU {d : ℕ} (p : WSPair' d) (hV : p.2.2.toWBT.bars ≠ []) : WSPair' d :=
  let A := p.2.2.toWBT.bars.head hV; let rest := p.2.2.toWBT.bars.tail
  let k' := p.1.1 - A.lenNat
  have hAV : A.lenNat + (rest.map Bar.lenNat).sum = p.1.1 := by
    have hs := p.2.2.toWBT.sum_len
    rwa [← List.cons_head_tail hV, List.map_cons, List.sum_cons] at hs
  have hk' : k' < d / 2 + 1 := by have := p.1.isLt; omega
  have hsumU : ((sortBars (A :: A :: p.2.1.bars)).map Bar.lenNat).sum = d - 2 * k' := by
    rw [((sortBars_perm _).map Bar.lenNat).sum_eq, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, p.2.1.sum_len]
    have := p.1.isLt; omega
  ⟨⟨k', hk'⟩, ⟨sortBars (A :: A :: p.2.1.bars), sortBars_sorted _, hsumU⟩,
    ⟨⟨rest, p.2.2.toWBT.sorted.sublist (List.tail_sublist _), by dsimp only [k']; omega⟩,
      (WBT.isStrict_iff _).mpr
        (((WBT.isStrict_iff _).mp p.2.2.strict).sublist (List.tail_sublist _))⟩⟩

private def ePlusSplitInv {d : ℕ} (p : WSPair' d) : WSPair' d :=
  match hB : firstAdjPair? p.2.1.bars with
  | none => if hV : p.2.2.toWBT.bars = [] then p else moveHeadVtoU p hV
  | some B =>
    match hV : p.2.2.toWBT.bars with
    | [] => movePairUtoV p B (firstAdjPair_some_count_ge_two hB)
        (fun _ hx ↦ absurd (hV ▸ hx) List.not_mem_nil)
    | A :: rest =>
      if hBA : B < A then
        movePairUtoV p B (firstAdjPair_some_count_ge_two hB) fun x hx ↦ by
          rw [hV] at hx
          have hstr : (A :: rest).Pairwise (· < ·) :=
            hV ▸ (WBT.isStrict_iff _).mp p.2.2.strict
          exact (List.mem_cons.mp hx).elim (· ▸ hBA) fun hxr ↦
            lt_trans hBA ((List.pairwise_cons.mp hstr).1 x hxr)
      else moveHeadVtoU p (by rw [hV]; exact List.cons_ne_nil _ _)

private theorem ePlusSplitInv_of_none {d : ℕ} (p : WSPair' d) (hB : firstAdjPair? p.2.1.bars = none)
    (hV : p.2.2.toWBT.bars = []) : ePlusSplitInv p = p := by
  dsimp only [ePlusSplitInv]; split
  · exact dite_eq_left hV
  · rename_i h'; rw [hB] at h'; cases h'

private theorem ePlusSplitInv_of_pair {d : ℕ} (p : WSPair' d) {B : Bar}
    (hB : firstAdjPair? p.2.1.bars = some B) (hV : ∀ x ∈ p.2.2.toWBT.bars, B < x) :
    ePlusSplitInv p = movePairUtoV p B (firstAdjPair_some_count_ge_two hB) hV := by
  dsimp only [ePlusSplitInv]; split
  · rename_i h'; rw [hB] at h'; cases h'
  · rename_i B' h'; obtain rfl := Option.some.inj (h'.symm.trans hB)
    split
    · rfl
    · rename_i A _ hV'; rw [dite_eq_left (hV A (hV' ▸ List.mem_cons_self))]

private theorem ePlusSplitInv_of_head {d : ℕ} (p : WSPair' d) (hV : p.2.2.toWBT.bars ≠ [])
    (hle : ∀ B, firstAdjPair? p.2.1.bars = some B → p.2.2.toWBT.bars.head hV ≤ B) :
    ePlusSplitInv p = moveHeadVtoU p hV := by
  dsimp only [ePlusSplitInv]; split
  · rw [dite_eq_right hV]
  · rename_i B hB; split
    · rename_i hnil; exact absurd hnil hV
    · rename_i A _ hV'
      have hA : A = p.2.2.toWBT.bars.head hV := by
        rw [← List.cons_head_tail hV] at hV'; cases hV'; rfl
      rw [dite_eq_right (not_lt.mpr (hA ▸ hle B hB))]

private theorem ePlusSplitInv_cases {d : ℕ} (p : WSPair' d) :
    (firstAdjPair? p.2.1.bars = none ∧ p.2.2.toWBT.bars = [] ∧ ePlusSplitInv p = p) ∨
    (∃ (B : Bar) (hB : 2 ≤ p.2.1.bars.count B) (hlt : ∀ x ∈ p.2.2.toWBT.bars, B < x),
      firstAdjPair? p.2.1.bars = some B ∧ ePlusSplitInv p = movePairUtoV p B hB hlt) ∨
    (∃ hV : p.2.2.toWBT.bars ≠ [],
      (∀ B, firstAdjPair? p.2.1.bars = some B → p.2.2.toWBT.bars.head hV ≤ B) ∧
      ePlusSplitInv p = moveHeadVtoU p hV) := by
  have hopt : firstAdjPair? p.2.1.bars = none ∨ ∃ B, firstAdjPair? p.2.1.bars = some B := by
    cases firstAdjPair? p.2.1.bars <;> simp
  rcases hopt with hB | ⟨B, hB⟩
  · by_cases hV : p.2.2.toWBT.bars = []
    · exact Or.inl ⟨hB, hV, ePlusSplitInv_of_none p hB hV⟩
    · exact Or.inr (Or.inr ⟨hV, fun _ h ↦ by simp [hB] at h,
        ePlusSplitInv_of_head p hV fun _ h ↦ by simp [hB] at h⟩)
  · by_cases hV : p.2.2.toWBT.bars = []
    · exact Or.inr (Or.inl ⟨B, firstAdjPair_some_count_ge_two hB,
        fun _ hx ↦ absurd (hV ▸ hx) List.not_mem_nil, hB, ePlusSplitInv_of_pair p hB _⟩)
    · set A := p.2.2.toWBT.bars.head hV
      by_cases hBA : B < A
      · have hlt : ∀ x ∈ p.2.2.toWBT.bars, B < x := fun x hx ↦ by
          have hstr : (A :: p.2.2.toWBT.bars.tail).Pairwise (· < ·) := by
            rw [List.cons_head_tail hV]; exact (WBT.isStrict_iff _).mp p.2.2.strict
          rw [← List.cons_head_tail hV] at hx
          exact (List.mem_cons.mp hx).elim (· ▸ hBA) fun hxr ↦
            lt_trans hBA ((List.pairwise_cons.mp hstr).1 x hxr)
        exact Or.inr (Or.inl ⟨B, firstAdjPair_some_count_ge_two hB, hlt, hB,
          ePlusSplitInv_of_pair p hB hlt⟩)
      · have hle : ∀ B', firstAdjPair? p.2.1.bars = some B' →
            p.2.2.toWBT.bars.head hV ≤ B' := fun B' hB' ↦ by
          obtain rfl := Option.some.inj (hB'.symm.trans hB)
          exact not_lt.mp hBA
        exact Or.inr (Or.inr ⟨hV, hle, ePlusSplitInv_of_head p hV hle⟩)

private theorem ePlusSplitInv_invol {d : ℕ} (p : WSPair' d) :
    ePlusSplitInv (ePlusSplitInv p) = p := by
  rcases ePlusSplitInv_cases p with ⟨_, _, hfix⟩ | ⟨B, hBcnt, _, hB, heq⟩ | ⟨hV, hle, heq⟩
  · rw [hfix, hfix]
  · rw [heq]; set q := movePairUtoV p B hBcnt _
    have hq_le : ∀ B', firstAdjPair? q.2.1.bars = some B' →
        q.2.2.toWBT.bars.head (List.cons_ne_nil _ _) ≤ B' := fun B' hB' ↦ by
      have hc : 2 ≤ p.2.1.bars.count B' :=
        (firstAdjPair_some_count_ge_two hB').trans ((erasePairOnce_sublist _ _).count_le B')
      exact firstAdjPair_some_min_dup p.2.1.sorted hB B' hc
    rw [ePlusSplitInv_of_head q (List.cons_ne_nil _ _) hq_le]
    exact wsPair'_ext (sortBars_twice_erasePairOnce p.2.1.sorted hBcnt) rfl
  · rw [heq]; set q := moveHeadVtoU p hV; set A := p.2.2.toWBT.bars.head hV
    have hq_pair : firstAdjPair? q.2.1.bars = some A := by
      refine firstAdjPair_eq_of_pairwise q.2.1.sorted ?_ fun x hx ↦ ?_
      · change 2 ≤ (sortBars (A :: A :: p.2.1.bars)).count A
        rw [(sortBars_perm _).count_eq]; simp only [List.count_cons_self]; omega
      · by_cases hxA : x = A
        · subst hxA; exact le_rfl
        · change 2 ≤ (sortBars (A :: A :: p.2.1.bars)).count x at hx
          rw [(sortBars_perm _).count_eq, List.count_cons_of_ne (Ne.symm hxA),
            List.count_cons_of_ne (Ne.symm hxA)] at hx
          cases hB : firstAdjPair? p.2.1.bars with
          | none =>
            have hle1 := List.nodup_iff_count_le_one.mp
              ((firstAdjPair_none_iff_nodup _ p.2.1.sorted).mp hB) x
            omega
          | some B => exact le_trans (hle B hB) (firstAdjPair_some_min_dup p.2.1.sorted hB x hx)
    have hq_lt : ∀ x ∈ q.2.2.toWBT.bars, A < x := fun x hx ↦ by
      have hstr : (A :: p.2.2.toWBT.bars.tail).Pairwise (· < ·) := by
        rw [List.cons_head_tail hV]; exact (WBT.isStrict_iff _).mp p.2.2.strict
      exact (List.pairwise_cons.mp hstr).1 x hx
    rw [ePlusSplitInv_of_pair q hq_pair hq_lt]
    exact wsPair'_ext (erasePairOnce_sortBars_twice p.2.1.sorted) (List.cons_head_tail hV)

private theorem ePlusSplitInv_monom {d : ℕ} (p : WSPair' d) :
    wsPair'Monom (ePlusSplitInv p) = wsPair'Monom p := by
  simp only [wsPair'Monom, WBT.monom_def, SBT.monom_def]
  rcases ePlusSplitInv_cases p with ⟨_, _, hfix⟩ | ⟨B, hBcnt, _, _, heq⟩ | ⟨hV, _, heq⟩
  · rw [hfix]
  · rw [heq]; change ((erasePairOnce B p.2.1.bars).map Bar.monom).sum +
        2 • ((B :: p.2.2.toWBT.bars).map Bar.monom).sum = _
    have hU := erasePairOnce_sum Bar.monom hBcnt
    rw [← hU, List.map_cons, List.sum_cons, smul_add, two_smul]; abel
  · rw [heq]
    set A := p.2.2.toWBT.bars.head hV
    change ((sortBars (A :: A :: p.2.1.bars)).map Bar.monom).sum +
        2 • (p.2.2.toWBT.bars.tail.map Bar.monom).sum = _
    rw [((sortBars_perm _).map Bar.monom).sum_eq, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons]
    conv_rhs => rw [← List.cons_head_tail hV, List.map_cons, List.sum_cons, smul_add, two_smul]
    abel

private theorem ePlusSplitInv_sgn (R : Type*) [CommRing R] {d : ℕ} (p : WSPair' d)
    (hne : ePlusSplitInv p ≠ p) : (ePlusSplitInv p).2.2.sgn R = -p.2.2.sgn R := by
  simp only [SBT.sgn_def]
  rcases ePlusSplitInv_cases p with ⟨_, _, hfix⟩ | ⟨_, _, _, _, heq⟩ | ⟨hV, _, heq⟩
  · exact absurd hfix hne
  · rw [heq]; change (-1 : R) ^ (_ :: p.2.2.toWBT.bars).length = _
    rw [List.length_cons, pow_succ, mul_neg_one]
  · rw [heq]; change (-1 : R) ^ p.2.2.toWBT.bars.tail.length = _
    conv_rhs => rw [← List.cons_head_tail hV]
    rw [List.length_cons, pow_succ, mul_neg_one, neg_neg]

private theorem ePlusSplitInv_fixed_iff {d : ℕ} (p : WSPair' d) :
    ePlusSplitInv p = p ↔ p.2.1.IsStrict ∧ p.1.1 = 0 := by
  constructor
  · intro hfix
    rcases ePlusSplitInv_cases p with ⟨hB, hV, _⟩ | ⟨_, _, _, _, heq⟩ | ⟨hV, _, heq⟩
    · refine ⟨(WBT.isStrict_iff_nodup _).mpr
        ((firstAdjPair_none_iff_nodup _ p.2.1.sorted).mp hB), ?_⟩
      have hs := p.2.2.toWBT.sum_len; rw [hV, List.map_nil, List.sum_nil] at hs; exact hs.symm
    · have hlen := congrArg (fun q : WSPair' d ↦ q.2.2.toWBT.bars.length) (heq.symm.trans hfix)
      change (_ :: p.2.2.toWBT.bars).length = _ at hlen; rw [List.length_cons] at hlen; omega
    · have hlen := congrArg (fun q : WSPair' d ↦ q.2.2.toWBT.bars.length) (heq.symm.trans hfix)
      change p.2.2.toWBT.bars.tail.length = _ at hlen; rw [List.length_tail] at hlen
      have := List.length_pos_of_ne_nil hV; omega
  · rintro ⟨hstr, hk0⟩
    have hB : firstAdjPair? p.2.1.bars = none :=
      (firstAdjPair_none_iff_nodup _ p.2.1.sorted).mpr ((WBT.isStrict_iff_nodup _).mp hstr)
    have hV : p.2.2.toWBT.bars = [] := by
      cases hv : p.2.2.toWBT.bars with
      | nil => rfl
      | cons b _ =>
        have hs := p.2.2.toWBT.sum_len; rw [hv, List.map_cons, List.sum_cons, hk0] at hs
        have := b.lenNat_pos; omega
    exact ePlusSplitInv_of_none p hB hV

private def ePlusSplitInvFixedEquiv (d : ℕ) :
    {p : WSPair' d // ePlusSplitInv p = p} ≃ SBT d where
  toFun p :=
    have h := (ePlusSplitInv_fixed_iff p.1).mp p.2
    ⟨⟨p.1.2.1.bars, p.1.2.1.sorted, by rw [p.1.2.1.sum_len, h.2, mul_zero, Nat.sub_zero]⟩,
      (WBT.isStrict_iff _).mpr ((WBT.isStrict_iff p.1.2.1).mp h.1)⟩
  invFun T := ⟨⟨⟨0, Nat.succ_pos _⟩, ⟨T.toWBT.bars, T.toWBT.sorted, by simp [T.toWBT.sum_len]⟩,
      SBT.empty⟩,
    (ePlusSplitInv_fixed_iff _).mpr
      ⟨(WBT.isStrict_iff _).mpr ((WBT.isStrict_iff T.toWBT).mp T.strict), rfl⟩⟩
  left_inv p := Subtype.ext (wsPair'_ext rfl (by
    have h := (ePlusSplitInv_fixed_iff p.1).mp p.2
    cases hv : p.1.2.2.toWBT.bars with
    | nil => simp [SBT.empty_toWBT, WBT.empty_bars]
    | cons b _ =>
      have hs := p.1.2.2.toWBT.sum_len; rw [hv, List.map_cons, List.sum_cons, h.2] at hs
      have := b.lenNat_pos; omega))
  right_inv T := SBT.ext (WBT.ext rfl)

/-- **Proposition (Section 4.2)**:
`E^+_d = ∑_{k=0}^{⌊d/2⌋} H_{d-2k} E_{k^2}` over any commutative ring `R`, proved via the
sign-reversing involution `F'` (`ePlusSplitInv`). -/
theorem EPlusGen_eq_sum_HGen_mul_adams_EGen (R : Type*) [CommRing R] (d : ℕ) :
    EPlusGen R d = ∑ k ∈ Finset.range (d / 2 + 1),
      HGen R (d - 2 * k) * adamsHom 2 (EGen R k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ HGen R (d - 2 * k) * adamsHom 2 (EGen R k))]
  refine (PSym.eq_of_fiber_involution_equiv (wsPair'Fiber d) (sbtFiber d)
    (fun _ _ ↦ mem_wsPair'Fiber_iff) (fun _ _ ↦ mem_sbtFiber_iff)
    (fun p ↦ p.2.2.sgn R) (fun _ ↦ (1 : R)) (fun e ↦ ?_) (coeff_EPlusGen_eq_sum_sbtFiber d)
    ePlusSplitInv ePlusSplitInv_invol ePlusSplitInv_monom (ePlusSplitInv_sgn R)
    (ePlusSplitInvFixedEquiv d)
    (fun p ↦ by
      have h := ((ePlusSplitInv_fixed_iff p.1).mp p.2).2
      have hv : p.1.2.2.toWBT.bars = [] := by
        cases hvb : p.1.2.2.toWBT.bars with
        | nil => rfl
        | cons b _ =>
          have hs := p.1.2.2.toWBT.sum_len; rw [hvb, List.map_cons, List.sum_cons, h] at hs
          have := b.lenNat_pos; omega
      rw [SBT.monom_def, WBT.monom_def, wsPair'Monom, WBT.monom_def, SBT.monom_def, WBT.monom_def,
        hv]
      simp [ePlusSplitInvFixedEquiv])
    (fun p ↦ by
      have h := ((ePlusSplitInv_fixed_iff p.1).mp p.2).2
      rw [SBT.sgn_def]
      cases hv : p.1.2.2.toWBT.bars with
      | nil => simp
      | cons b _ =>
        have hs := p.1.2.2.toWBT.sum_len; rw [hv, List.map_cons, List.sum_cons, h] at hs
        have := b.lenNat_pos; omega)).symm
  rw [wsPair'Fiber, coeff_sum_mul_eq_sum_prodFiber Finset.univ
    (fun k : Fin (d / 2 + 1) ↦ HGen R (d - 2 * k.1))
    (fun k : Fin (d / 2 + 1) ↦ adamsHom 2 (EGen R k.1))
    (fun k ↦ wbtFiber (d - 2 * k.1)) (fun k ↦ scaleFiber 2 (sbtFiber k.1))
    (fun _ ↦ WBT.monom) (fun _ V ↦ 2 • V.monom)
    (fun _ _ _ ↦ mem_wbtFiber_iff) (mem_scaleTwoSbt_iff d)
    (fun _ _ ↦ (1 : R)) (fun _ V ↦ V.sgn R)
    (fun k e' ↦ coeff_HGen_eq_sum_wbtFiber (d - 2 * k.1) e')
    (fun k e' ↦ coeff_adamsHom_eq_sum_scaleFiber 2 (sbtFiber k.1) (fun V ↦ V.sgn R)
      (coeff_EGen_eq_sum_sbtFiber k.1) e') e]
  exact Finset.sum_congr rfl fun p _ ↦ one_mul (p.2.2.sgn R)

/-- Equivalent form of the Section 4.2 recursion summed over `0 ≤ k ≤ d` with zero out-of-range
terms. -/
theorem EPlusGen_eq_sum_range_HGen_mul_adams_EGen (R : Type*) [CommRing R] (d : ℕ) :
    EPlusGen R d = ∑ k ∈ Finset.range (d + 1),
      if 2 * k ≤ d then HGen R (d - 2 * k) * adamsHom 2 (EGen R k) else 0 := by
  rw [EPlusGen_eq_sum_HGen_mul_adams_EGen, sum_range_half_eq_sum_range_ite]

/-! ### Section 4.2: Algebraic Deductions for `prop:E+-HEP` -/

private theorem layerList_typeP_sum :
    ∀ l : List PolyBlock, (∀ b ∈ l, b.mult = 1 ∨ b.mult = 2) →
      ((l.filter (·.mult == 1)).map fun b ↦ (b.deg : ℕ)).sum +
        2 * ((l.filter (·.mult == 2)).map fun b ↦ (b.deg : ℕ)).sum =
        (l.map PolyBlock.size).sum
  | [], _ => rfl
  | b :: bs, h => by
    have hb := h b List.mem_cons_self
    have ih := layerList_typeP_sum bs fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons, List.filter_cons, List.map_cons, List.sum_cons, PolyBlock.size_def]
    rcases hb with h1 | h2
    · have hb1 : (b.mult == 1) = true := beq_iff_eq.mpr h1
      have hb2 : (b.mult == 2) = false := beq_false_of_ne (by rw [h1]; decide)
      rw [hb1, hb2, ite_eq_left rfl, ite_eq_right (by decide), List.map_cons, List.sum_cons, h1,
        PNat.one_coe, mul_one]; omega
    · have hb1 : (b.mult == 1) = false := beq_false_of_ne (by rw [h2]; decide)
      have hb2 : (b.mult == 2) = true := beq_iff_eq.mpr h2
      rw [hb1, hb2, ite_eq_right (by decide), ite_eq_left rfl, List.map_cons, List.sum_cons, h2,
        PNat.val_ofNat]; omega

/-- For a type-`P` polycomposition `δ` of `d`, `|δ|^1| + 2 |δ|^2| = d`. -/
theorem isTypeP_layerSum_eq {d : ℕ} {δ : PolyComp d} (h : δ.IsTypeP) :
    δ.layerSum 1 + 2 * δ.layerSum 2 = d := by
  rw [PolyComp.layerSum_def, PolyComp.layerSum_def, PolyComp.layerList_def, PolyComp.layerList_def]
  exact (layerList_typeP_sum δ.blocks h).trans δ.sum_size

/-- For a type-`P` polycomposition `δ`, `Z_δ = Z_{δ|^1} Z_{δ|^2}`. -/
theorem polyCompProdZ_of_isTypeP {d : ℕ} {δ : PolyComp d} (h : δ.IsTypeP) :
    polyCompProdZ δ = compProdZ (δ.layer 1) * compProdZ (δ.layer 2) := by
  rw [polyCompProdZ_eq_prod_of_subset δ (s := {1, 2})]
  · exact Finset.prod_pair (by decide : (1 : ℕ+) ≠ 2)
  · intro r hr; simp only [List.mem_toFinset, List.mem_map] at hr
    rcases hr with ⟨b, hb, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact h b hb

private theorem filter_one_append_two_eq :
    ∀ l : List PolyBlock, (l.map PolyBlock.mult).Pairwise (· ≤ ·) →
      (∀ b ∈ l, b.mult = 1 ∨ b.mult = 2) →
      l.filter (·.mult == 1) ++ l.filter (·.mult == 2) = l
  | [], _, _ => rfl
  | b :: bs, hs, h => by
    have hps := List.pairwise_cons.mp (by simpa only [List.map_cons] using hs)
    have ih := filter_one_append_two_eq bs hps.2 fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons, List.filter_cons]
    rcases h b List.mem_cons_self with h1 | h2
    · have hb1 : (b.mult == 1) = true := beq_iff_eq.mpr h1
      have hb2 : (b.mult == 2) = false := beq_false_of_ne (by rw [h1]; decide)
      rw [hb1, hb2, ite_eq_left rfl, ite_eq_right (by decide), List.cons_append, ih]
    · have hbs2 : ∀ x ∈ bs, x.mult = 2 := fun x hx ↦ by
        have hle : (2 : ℕ+) ≤ x.mult := h2 ▸ hps.1 x.mult (List.mem_map_of_mem hx)
        rcases h x (List.mem_cons_of_mem _ hx) with hx1 | hx2
        · exact absurd (hx1 ▸ hle) (by decide)
        · exact hx2
      have hf1 : bs.filter (·.mult == 1) = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
        simp [hbs2 x hx]
      have hf2 : bs.filter (·.mult == 2) = bs := List.filter_eq_self.mpr fun x hx ↦ by
        simp [hbs2 x hx]
      have hb1 : (b.mult == 1) = false := beq_false_of_ne (by rw [h2]; decide)
      have hb2 : (b.mult == 2) = true := beq_iff_eq.mpr h2
      rw [hb1, hb2, ite_eq_right (by decide), ite_eq_left rfl, hf1, hf2, List.nil_append]

private def compOfUnit (m : ℕ) : Composition m :=
  if hm : 0 < m then Composition.single m hm else (Composition.ones 0).cast (by omega)

private theorem compOfUnit_length_le_one (m : ℕ) : (compOfUnit m).length ≤ 1 := by
  by_cases hm : 0 < m
  · simp [compOfUnit, hm, Composition.single, Composition.length]
  · simp [compOfUnit, hm, Composition.length]

private theorem eq_compOfUnit_of_length_le_one {m : ℕ} (α : Composition m)
    (h : α.length ≤ 1) : α = compOfUnit m := by
  by_cases hm : 0 < m
  · have hpos : 0 < α.length := (Composition.length_pos_iff α).mpr hm
    have h1 : α.blocks.length = 1 := by rw [α.blocks_length]; omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
    have hsum : a = m := by have hs := α.blocks_sum; rw [ha, List.sum_singleton] at hs; exact hs
    ext1; simp [compOfUnit, hm, Composition.single, ha, hsum]
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0; ext1
    rw [(Composition.blocks_eq_nil (c := α)).mpr rfl]; simp [compOfUnit, Composition.ones_blocks]

private theorem evalComp_ofComposition_compOfUnit {R : Type*} [CommRing R] (F : ℕ → PSym R)
    (hF0 : F 0 = 1) (m : ℕ) :
    evalComp F (PolyComp.ofComposition (compOfUnit m)) = F m := by
  by_cases hm : 0 < m
  · let m' : ℕ+ := ⟨m, hm⟩
    have hpc : PolyComp.ofComposition (compOfUnit m) =
        (PolyComp.single m' 1).cast (by simp [m']) := by
      ext1; rw [PolyComp.cast_blocks, PolyComp.single_blocks]
      simp [compOfUnit, hm, PolyComp.ofComposition_blocks, Composition.single, m']
    rw [hpc, evalComp_cast, evalComp_single, evalBlock_def, adamsHom_one]; rfl
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    have hpc : PolyComp.ofComposition (compOfUnit 0) = PolyComp.empty := by
      ext1; simp [compOfUnit, PolyComp.ofComposition_blocks, Composition.ones_blocks]
    rw [hpc, evalComp_empty, hF0]

/-- Concatenate `α^1` and `β^2` into a type-`P` polycomposition of `d` when `2 * k ≤ d`. -/
def polyCompOfTypeP (d : ℕ) (k : {k : ℕ // 2 * k ≤ d})
    (α : Composition (d - 2 * k.1)) (β : Composition k.1) : PolyComp d :=
  have hk : d - 2 * k.1 + ((2 : ℕ+) : ℕ) * k.1 = d := by have := k.2; simp; omega
  ((PolyComp.ofComposition α).append ((PolyComp.ofComposition β).adams 2) fun a ha b _ ↦ by
    rw [PolyComp.ofComposition_isSquarefree α a ha]; exact Nat.succ_le_of_lt b.mult.pos).cast hk

theorem polyCompOfTypeP_blocks (d : ℕ) (k : {k : ℕ // 2 * k ≤ d})
    (α : Composition (d - 2 * k.1)) (β : Composition k.1) :
    (polyCompOfTypeP d k α β).blocks =
      (PolyComp.ofComposition α).blocks ++ ((PolyComp.ofComposition β).adams 2).blocks := by
  rw [polyCompOfTypeP, PolyComp.cast_blocks, PolyComp.append_blocks]

theorem polyCompOfTypeP_isTypeP (d : ℕ) (k : {k : ℕ // 2 * k ≤ d})
    (α : Composition (d - 2 * k.1)) (β : Composition k.1) :
    (polyCompOfTypeP d k α β).IsTypeP := by
  intro b hb; rw [polyCompOfTypeP_blocks, List.mem_append] at hb
  rcases hb with ha | hb'
  · exact Or.inl (PolyComp.ofComposition_isSquarefree α b ha)
  · rw [PolyComp.adams_blocks, List.mem_map] at hb'
    rcases hb' with ⟨b', hb'', rfl⟩
    exact Or.inr (by simp [PolyComp.ofComposition_isSquarefree β b' hb''])

@[simp]
theorem polyCompOfTypeP_layerList_one (d : ℕ) (k : {k : ℕ // 2 * k ≤ d})
    (α : Composition (d - 2 * k.1)) (β : Composition k.1) :
    (polyCompOfTypeP d k α β).layerList 1 = α.blocks := by
  rw [PolyComp.layerList_def, polyCompOfTypeP_blocks, List.filter_append]
  have hf1 : (PolyComp.ofComposition α).blocks.filter (·.mult == 1) =
      (PolyComp.ofComposition α).blocks := List.filter_eq_self.mpr fun b hb ↦ by
    simp [PolyComp.ofComposition_isSquarefree α b hb]
  have hf2 : ((PolyComp.ofComposition β).adams 2).blocks.filter (·.mult == 1) = [] :=
    List.filter_eq_nil_iff.mpr fun b hb ↦ by
      rw [PolyComp.adams_blocks, List.mem_map] at hb; rcases hb with ⟨b', hb', rfl⟩
      simp [PolyComp.ofComposition_isSquarefree β b' hb']
  rw [hf1, hf2, List.append_nil]
  have h1 := PolyComp.ofComposition_layerList_one α
  rwa [PolyComp.layerList_def, List.filter_eq_self.mpr fun b hb ↦ by
    simp [PolyComp.ofComposition_isSquarefree α b hb]] at h1

@[simp]
theorem polyCompOfTypeP_layerList_two (d : ℕ) (k : {k : ℕ // 2 * k ≤ d})
    (α : Composition (d - 2 * k.1)) (β : Composition k.1) :
    (polyCompOfTypeP d k α β).layerList 2 = β.blocks := by
  rw [PolyComp.layerList_def, polyCompOfTypeP_blocks, List.filter_append]
  have hf1 : (PolyComp.ofComposition α).blocks.filter (·.mult == 2) = [] :=
    List.filter_eq_nil_iff.mpr fun b hb ↦ by
      simp [PolyComp.ofComposition_isSquarefree α b hb]
  have hf2 : ((PolyComp.ofComposition β).adams 2).blocks.filter (·.mult == 2) =
      ((PolyComp.ofComposition β).adams 2).blocks := List.filter_eq_self.mpr fun b hb ↦ by
    rw [PolyComp.adams_blocks, List.mem_map] at hb; rcases hb with ⟨b', hb', rfl⟩
    simp [PolyComp.ofComposition_isSquarefree β b' hb']
  rw [hf1, hf2, List.nil_append, PolyComp.adams_blocks, List.map_map]
  simpa [PolyComp.ofComposition_blocks] using List.ext_getElem (by simp) fun i _ _ ↦ by simp

@[simp]
theorem polyCompOfTypeP_layer_one_length (d : ℕ) (k : {k : ℕ // 2 * k ≤ d})
    (α : Composition (d - 2 * k.1)) (β : Composition k.1) :
    ((polyCompOfTypeP d k α β).layer 1).length = α.length := by
  rw [Composition.length, PolyComp.layer_blocks, polyCompOfTypeP_layerList_one, Composition.length]

@[simp]
theorem polyCompOfTypeP_layer_two_length (d : ℕ) (k : {k : ℕ // 2 * k ≤ d})
    (α : Composition (d - 2 * k.1)) (β : Composition k.1) :
    ((polyCompOfTypeP d k α β).layer 2).length = β.length := by
  rw [Composition.length, PolyComp.layer_blocks, polyCompOfTypeP_layerList_two, Composition.length]

theorem evalComp_polyCompOfTypeP {R : Type*} [CommRing R] (F : ℕ → PSym R) (d : ℕ)
    (k : {k : ℕ // 2 * k ≤ d}) (α : Composition (d - 2 * k.1)) (β : Composition k.1) :
    evalComp F (polyCompOfTypeP d k α β) =
      evalComp F (PolyComp.ofComposition α) *
        adamsHom 2 (evalComp F (PolyComp.ofComposition β)) := by
  rw [polyCompOfTypeP, evalComp_cast, evalComp_append, evalComp_adams]

private theorem polyCompOfTypeP_reconstruct {d : ℕ} {δ : PolyComp d} (h : δ.IsTypeP)
    {k : {k : ℕ // 2 * k ≤ d}}
    {α : Composition (d - 2 * k.1)} (hα : α.blocks = δ.layerList 1)
    {β : Composition k.1} (hβ : β.blocks = δ.layerList 2) :
    polyCompOfTypeP d k α β = δ := by
  ext1; rw [polyCompOfTypeP_blocks]
  have h1 : (PolyComp.ofComposition α).blocks = δ.blocks.filter (·.mult == 1) := by
    refine List.ext_getElem (by simp [PolyComp.ofComposition_blocks, hα, PolyComp.layerList_def])
      fun i hi1 hi2 ↦ ?_
    have hm : ((δ.blocks.filter (·.mult == 1))[i]'hi2).mult = 1 :=
      beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem hi2)).2
    have hdeg : α.blocks[i]'(by simpa [PolyComp.ofComposition_blocks] using hi1) =
        (((δ.blocks.filter (·.mult == 1))[i]'hi2).deg : ℕ) := by
      have hg := congrArg (fun l : List ℕ ↦ l[i]?) hα
      have hiα : i < α.blocks.length := by simpa [PolyComp.ofComposition_blocks] using hi1
      rw [List.getElem?_eq_getElem hiα, PolyComp.layerList_def, List.getElem?_map,
        List.getElem?_eq_getElem hi2, Option.map_some] at hg
      exact Option.some.inj hg
    simp only [PolyComp.ofComposition_blocks, List.getElem_pmap]
    exact PolyBlock.ext (PNat.eq hdeg) hm.symm
  have h2 : ((PolyComp.ofComposition β).adams 2).blocks = δ.blocks.filter (·.mult == 2) := by
    refine List.ext_getElem (by
        simp [PolyComp.adams_blocks, PolyComp.ofComposition_blocks, hβ, PolyComp.layerList_def])
      fun i hi1 hi2 ↦ ?_
    have hm : ((δ.blocks.filter (·.mult == 2))[i]'hi2).mult = 2 :=
      beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem hi2)).2
    have hdeg : β.blocks[i]'(by
        simpa [PolyComp.adams_blocks, PolyComp.ofComposition_blocks] using hi1) =
        (((δ.blocks.filter (·.mult == 2))[i]'hi2).deg : ℕ) := by
      have hg := congrArg (fun l : List ℕ ↦ l[i]?) hβ
      have hiβ : i < β.blocks.length := by
        simpa [PolyComp.adams_blocks, PolyComp.ofComposition_blocks] using hi1
      rw [List.getElem?_eq_getElem hiβ, PolyComp.layerList_def, List.getElem?_map,
        List.getElem?_eq_getElem hi2, Option.map_some] at hg
      exact Option.some.inj hg
    simp only [PolyComp.adams_blocks, PolyComp.ofComposition_blocks, List.getElem_map,
      List.getElem_pmap]
    exact PolyBlock.ext (PNat.eq hdeg) (by simp [hm])
  rw [h1, h2]; exact filter_one_append_two_eq δ.blocks δ.mult_sorted h

private theorem typePEquiv_aux_sum {d : ℕ} {δ : PolyComp d} (h : δ.IsTypeP) :
    2 * δ.layerSum 2 ≤ d ∧ δ.layerSum 1 = d - 2 * δ.layerSum 2 := by
  have hs := isTypeP_layerSum_eq h; omega

private theorem sigma_comp_ext {d : ℕ}
    {p q : Σ k : Fin (d / 2 + 1), Composition (d - 2 * k.1)}
    (hk : p.1.1 = q.1.1) (hb : p.2.blocks = q.2.blocks) : p = q := by
  rcases p with ⟨⟨k₁, hk₁⟩, α₁⟩; rcases q with ⟨⟨k₂, hk₂⟩, α₂⟩
  dsimp only at hk hb; subst hk; rw [Composition.ext hb]

private theorem sigma_comp2_ext {d : ℕ}
    {p q : Σ k : Fin (d / 2 + 1), Composition k.1}
    (hk : p.1.1 = q.1.1) (hb : p.2.blocks = q.2.blocks) : p = q := by
  rcases p with ⟨⟨k₁, hk₁⟩, β₁⟩; rcases q with ⟨⟨k₂, hk₂⟩, β₂⟩
  dsimp only at hk hb; subst hk; rw [Composition.ext hb]

private theorem sigma_compProd_ext {d : ℕ}
    {p q : Σ k : Fin (d / 2 + 1), Composition (d - 2 * k.1) × Composition k.1}
    (hk : p.1.1 = q.1.1) (hα : p.2.1.blocks = q.2.1.blocks)
    (hβ : p.2.2.blocks = q.2.2.blocks) : p = q := by
  rcases p with ⟨⟨k₁, hk₁⟩, α₁, β₁⟩; rcases q with ⟨⟨k₂, hk₂⟩, α₂, β₂⟩
  dsimp only at hk hα hβ; subst hk; rw [Composition.ext hα, Composition.ext hβ]

private def typePEquivFin (d : ℕ) :
    {δ : PolyComp d // δ.IsTypeP} ≃
      Σ k : Fin (d / 2 + 1), Composition (d - 2 * k.1) × Composition k.1 where
  toFun δ :=
    let hs := typePEquiv_aux_sum δ.2
    ⟨⟨δ.1.layerSum 2, by omega⟩, (δ.1.layer 1).cast hs.2, δ.1.layer 2⟩
  invFun p :=
    let k : {k : ℕ // 2 * k ≤ d} := ⟨p.1.1, by have := p.1.isLt; omega⟩
    ⟨polyCompOfTypeP d k p.2.1 p.2.2, polyCompOfTypeP_isTypeP d k p.2.1 p.2.2⟩
  left_inv δ := Subtype.ext <| by
    have hs := typePEquiv_aux_sum δ.2
    exact @polyCompOfTypeP_reconstruct d δ.1 δ.2 ⟨δ.1.layerSum 2, hs.1⟩
      ((δ.1.layer 1).cast hs.2) (Composition.cast_blocks _ _) (δ.1.layer 2) rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, α, β⟩
    dsimp only
    refine sigma_compProd_ext ?_ ?_ ?_
    · dsimp only; rw [PolyComp.layerSum_def, polyCompOfTypeP_layerList_two]; exact β.blocks_sum
    · dsimp only; rw [Composition.cast_blocks, PolyComp.layer_blocks, polyCompOfTypeP_layerList_one]
    · dsimp only; rw [PolyComp.layer_blocks, polyCompOfTypeP_layerList_two]

private def typeEEquivFin (d : ℕ) :
    {δ : PolyComp d // δ.IsTypeE} ≃ Σ k : Fin (d / 2 + 1), Composition (d - 2 * k.1) where
  toFun δ :=
    let hs := typePEquiv_aux_sum δ.2.1
    ⟨⟨δ.1.layerSum 2, by omega⟩, (δ.1.layer 1).cast hs.2⟩
  invFun p :=
    let k : {k : ℕ // 2 * k ≤ d} := ⟨p.1.1, by have := p.1.isLt; omega⟩
    ⟨polyCompOfTypeP d k p.2 (compOfUnit p.1.1),
      polyCompOfTypeP_isTypeP d k p.2 (compOfUnit p.1.1), by
        have h2 := congrArg List.length (polyCompOfTypeP_layerList_two d k p.2 (compOfUnit p.1.1))
        rw [PolyComp.layerList_def, List.length_map] at h2
        rw [h2]; exact compOfUnit_length_le_one p.1.1⟩
  left_inv δ := Subtype.ext <| by
    have hs := typePEquiv_aux_sum δ.2.1
    refine @polyCompOfTypeP_reconstruct d δ.1 δ.2.1 ⟨δ.1.layerSum 2, hs.1⟩
      ((δ.1.layer 1).cast hs.2) (Composition.cast_blocks _ _) (compOfUnit (δ.1.layerSum 2)) ?_
    have hβ : δ.1.layer 2 = compOfUnit (δ.1.layerSum 2) := by
      refine eq_compOfUnit_of_length_le_one _ ?_
      rw [Composition.length, PolyComp.layer_blocks, PolyComp.layerList_def, List.length_map]
      exact δ.2.2
    exact congrArg Composition.blocks hβ.symm
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, α⟩
    dsimp only
    refine sigma_comp_ext ?_ ?_
    · dsimp only; rw [PolyComp.layerSum_def, polyCompOfTypeP_layerList_two]
      exact (compOfUnit k).blocks_sum
    · dsimp only; rw [Composition.cast_blocks, PolyComp.layer_blocks, polyCompOfTypeP_layerList_one]

private def typeHEquivFin (d : ℕ) :
    {δ : PolyComp d // δ.IsTypeH} ≃ Σ k : Fin (d / 2 + 1), Composition k.1 where
  toFun δ :=
    let hs := typePEquiv_aux_sum δ.2.1
    ⟨⟨δ.1.layerSum 2, by omega⟩, δ.1.layer 2⟩
  invFun p :=
    let k : {k : ℕ // 2 * k ≤ d} := ⟨p.1.1, by have := p.1.isLt; omega⟩
    ⟨polyCompOfTypeP d k (compOfUnit (d - 2 * p.1.1)) p.2,
      polyCompOfTypeP_isTypeP d k (compOfUnit (d - 2 * p.1.1)) p.2, by
        have h1 := congrArg List.length
          (polyCompOfTypeP_layerList_one d k (compOfUnit (d - 2 * p.1.1)) p.2)
        rw [PolyComp.layerList_def, List.length_map] at h1
        rw [h1]; exact compOfUnit_length_le_one (d - 2 * p.1.1)⟩
  left_inv δ := Subtype.ext <| by
    have hs := typePEquiv_aux_sum δ.2.1
    refine @polyCompOfTypeP_reconstruct d δ.1 δ.2.1 ⟨δ.1.layerSum 2, hs.1⟩
      (compOfUnit (d - 2 * δ.1.layerSum 2)) ?_ (δ.1.layer 2) rfl
    have hα : (δ.1.layer 1).cast hs.2 = compOfUnit (d - 2 * δ.1.layerSum 2) := by
      refine eq_compOfUnit_of_length_le_one _ ?_
      rw [Composition.length, Composition.cast_blocks, PolyComp.layer_blocks,
        PolyComp.layerList_def, List.length_map]
      exact δ.2.2
    exact congrArg Composition.blocks hα.symm
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, β⟩
    dsimp only
    refine sigma_comp2_ext ?_ ?_
    · dsimp only; rw [PolyComp.layerSum_def, polyCompOfTypeP_layerList_two]; exact β.blocks_sum
    · dsimp only; rw [PolyComp.layer_blocks, polyCompOfTypeP_layerList_two]

/-- **Proposition (`prop:E+-HEP` (1))**:
`E^+_d = ∑_{δ = α^1 (b)^2 ∈ PCom_E(d)} (-1)^{ℓ(α)} E_δ`. -/
theorem EPlusGen_eq_sum_typeE_EGen (R : Type*) [CommRing R] (d : ℕ) :
    EPlusGen R d = ∑ δ : {δ : PolyComp d // δ.IsTypeE},
      (-1 : R) ^ (δ.1.layer 1).length • evalComp (EGen R) δ.1 := by
  symm
  refine (Fintype.sum_equiv (typeEEquivFin d) _ (fun p ↦ (-1 : R) ^ p.2.length •
      (evalComp (EGen R) (PolyComp.ofComposition p.2) * adamsHom 2 (EGen R p.1.1)))
      fun δ ↦ ?_).trans ((Fintype.sum_sigma _).trans ?_)
  · dsimp only [typeEEquivFin, Equiv.coe_fn_mk]
    have hsm := congrArg (fun (q : {δ' : PolyComp d // δ'.IsTypeE}) ↦
      (-1 : R) ^ (q.1.layer 1).length • evalComp (EGen R) q.1) ((typeEEquivFin d).left_inv δ)
    dsimp only [typeEEquivFin, Equiv.coe_fn_mk] at hsm
    rw [← hsm, polyCompOfTypeP_layer_one_length, evalComp_polyCompOfTypeP,
      evalComp_ofComposition_compOfUnit (EGen R) EGen_zero]
  · rw [EPlusGen_eq_sum_HGen_mul_adams_EGen,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ HGen R (d - 2 * k) * adamsHom 2 (EGen R k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [HGen_eq_sum_composition_EGen R (d - 2 * k.1), Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ (smul_mul_assoc _ _ _).symm

/-- **Proposition (`prop:E+-HEP` (2))**:
`E^+_d = ∑_{δ = (a)^1 β^2 ∈ PCom_H(d)} (-1)^{ℓ(β)} H_δ`. -/
theorem EPlusGen_eq_sum_typeH_HGen (R : Type*) [CommRing R] (d : ℕ) :
    EPlusGen R d = ∑ δ : {δ : PolyComp d // δ.IsTypeH},
      (-1 : R) ^ (δ.1.layer 2).length • evalComp (HGen R) δ.1 := by
  symm
  refine (Fintype.sum_equiv (typeHEquivFin d) _ (fun p ↦ (-1 : R) ^ p.2.length •
      (HGen R (d - 2 * p.1.1) * evalComp (HGen R) ((PolyComp.ofComposition p.2).adams 2)))
      fun δ ↦ ?_).trans ((Fintype.sum_sigma _).trans ?_)
  · dsimp only [typeHEquivFin, Equiv.coe_fn_mk]
    have hsm := congrArg (fun (q : {δ' : PolyComp d // δ'.IsTypeH}) ↦
      (-1 : R) ^ (q.1.layer 2).length • evalComp (HGen R) q.1) ((typeHEquivFin d).left_inv δ)
    dsimp only [typeHEquivFin, Equiv.coe_fn_mk] at hsm
    rw [← hsm, polyCompOfTypeP_layer_two_length, evalComp_polyCompOfTypeP,
      evalComp_ofComposition_compOfUnit (HGen R) HGen_zero, evalComp_adams]
  · rw [EPlusGen_eq_sum_HGen_mul_adams_EGen,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ HGen R (d - 2 * k) * adamsHom 2 (EGen R k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EGen_eq_sum_composition_HGen R k.1, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [map_smul, evalComp_adams, mul_smul_comm]

/-- **Proposition (`prop:E+-HEP` (3))**:
`E^+_d = ∑_{δ = α^1 β^2 ∈ PCom_P(d)} (-1)^{ℓ(β)} P_δ / Z_δ`. -/
theorem EPlusGen_eq_sum_typeP_PGen (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    EPlusGen R d = ∑ δ : {δ : PolyComp d // δ.IsTypeP},
      ((-1 : R) ^ (δ.1.layer 2).length * algebraMap ℚ R ((polyCompProdZ δ.1 : ℚ)⁻¹)) •
        evalComp (PGen R) δ.1 := by
  symm
  refine (Fintype.sum_equiv (typePEquivFin d) _ (fun p ↦
      ((-1 : R) ^ p.2.2.length * algebraMap ℚ R ((compProdZ p.2.1 : ℚ)⁻¹) *
        algebraMap ℚ R ((compProdZ p.2.2 : ℚ)⁻¹)) •
        (evalComp (PGen R) (PolyComp.ofComposition p.2.1) *
          evalComp (PGen R) ((PolyComp.ofComposition p.2.2).adams 2)))
      fun δ ↦ ?_).trans ((Fintype.sum_sigma _).trans ?_)
  · dsimp only [typePEquivFin, Equiv.coe_fn_mk]
    have hsm := congrArg (fun (q : {δ' : PolyComp d // δ'.IsTypeP}) ↦
      ((-1 : R) ^ (q.1.layer 2).length * algebraMap ℚ R ((polyCompProdZ q.1 : ℚ)⁻¹)) •
        evalComp (PGen R) q.1) ((typePEquivFin d).left_inv δ)
    dsimp only [typePEquivFin, Equiv.coe_fn_mk] at hsm
    set δ' := polyCompOfTypeP d ⟨δ.1.layerSum 2, (typePEquiv_aux_sum δ.2).1⟩
      ((δ.1.layer 1).cast (typePEquiv_aux_sum δ.2).2) (δ.1.layer 2)
    have hz1 : compProdZ (δ'.layer 1) = compProdZ ((δ.1.layer 1).cast (typePEquiv_aux_sum δ.2).2) :=
      compProdZ_congr (by rw [PolyComp.layer_blocks, polyCompOfTypeP_layerList_one])
    have hz2 : compProdZ (δ'.layer 2) = compProdZ (δ.1.layer 2) :=
      compProdZ_congr (by rw [PolyComp.layer_blocks, polyCompOfTypeP_layerList_two])
    rw [← hsm, polyCompOfTypeP_layer_two_length, evalComp_polyCompOfTypeP, evalComp_adams,
      polyCompProdZ_of_isTypeP (polyCompOfTypeP_isTypeP d _ _ _), hz1, hz2]
    congr 1
    rw [mul_assoc, ← map_mul, ← mul_inv, ← Nat.cast_mul]
  · rw [EPlusGen_eq_sum_HGen_mul_adams_EGen,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ HGen R (d - 2 * k) * adamsHom 2 (EGen R k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, HGen_eq_sum_comp_PGen R (d - 2 * k.1),
      EGen_eq_sum_comp_PGen R k.1, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, evalComp_adams, smul_mul_smul_comm]
    congr 1; ring

/-- Adams-scaled form of `prop:E+-HEP` (1) for `adamsHom r (EPlusGen R d)`. -/
theorem adamsHom_EPlusGen_eq_sum_typeE_EGen (R : Type*) [CommRing R] (r : ℕ+) (d : ℕ) :
    adamsHom r (EPlusGen R d) = ∑ δ : {δ : PolyComp d // δ.IsTypeE},
      (-1 : R) ^ (δ.1.layer 1).length • evalComp (EGen R) (δ.1.adams r) := by
  rw [EPlusGen_eq_sum_typeE_EGen, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]

/-- Adams-scaled form of `prop:E+-HEP` (2) for `adamsHom r (EPlusGen R d)`. -/
theorem adamsHom_EPlusGen_eq_sum_typeH_HGen (R : Type*) [CommRing R] (r : ℕ+) (d : ℕ) :
    adamsHom r (EPlusGen R d) = ∑ δ : {δ : PolyComp d // δ.IsTypeH},
      (-1 : R) ^ (δ.1.layer 2).length • evalComp (HGen R) (δ.1.adams r) := by
  rw [EPlusGen_eq_sum_typeH_HGen, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]

/-- Adams-scaled form of `prop:E+-HEP` (3) for `adamsHom r (EPlusGen R d)`. -/
theorem adamsHom_EPlusGen_eq_sum_typeP_PGen (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ+) (d : ℕ) :
    adamsHom r (EPlusGen R d) = ∑ δ : {δ : PolyComp d // δ.IsTypeP},
      ((-1 : R) ^ (δ.1.layer 2).length * algebraMap ℚ R ((polyCompProdZ δ.1 : ℚ)⁻¹)) •
        evalComp (PGen R) (δ.1.adams r) := by
  rw [EPlusGen_eq_sum_typeP_PGen, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]

/-- Adams-scaled block form of `prop:E+-HEP` (1) for `evalBlock (EPlusGen R) b`. -/
theorem evalBlock_EPlusGen_eq_sum_typeE_EGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (EPlusGen R) b = ∑ δ : {δ : PolyComp (b.deg : ℕ) // δ.IsTypeE},
      (-1 : R) ^ (δ.1.layer 1).length • evalComp (EGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def]; exact adamsHom_EPlusGen_eq_sum_typeE_EGen R b.mult b.deg

/-- Adams-scaled block form of `prop:E+-HEP` (2) for `evalBlock (EPlusGen R) b`. -/
theorem evalBlock_EPlusGen_eq_sum_typeH_HGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (EPlusGen R) b = ∑ δ : {δ : PolyComp (b.deg : ℕ) // δ.IsTypeH},
      (-1 : R) ^ (δ.1.layer 2).length • evalComp (HGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def]; exact adamsHom_EPlusGen_eq_sum_typeH_HGen R b.mult b.deg

/-- Adams-scaled block form of `prop:E+-HEP` (3) for `evalBlock (EPlusGen R) b`. -/
theorem evalBlock_EPlusGen_eq_sum_typeP_PGen (R : Type*) [CommRing R] [Algebra ℚ R]
    (b : PolyBlock) :
    evalBlock (EPlusGen R) b = ∑ δ : {δ : PolyComp (b.deg : ℕ) // δ.IsTypeP},
      ((-1 : R) ^ (δ.1.layer 2).length * algebraMap ℚ R ((polyCompProdZ δ.1 : ℚ)⁻¹)) •
        evalComp (PGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def]; exact adamsHom_EPlusGen_eq_sum_typeP_PGen R b.mult b.deg

end Papers.arxiv_2510_12723
