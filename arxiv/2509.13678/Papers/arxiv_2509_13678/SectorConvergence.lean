module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13678.CircuitMetropolis
public import Papers.arxiv_2509_13678.GeneralRotatedCircuits
public import Papers.arxiv_2509_13678.SurfaceCodeCircuits

/-!
# Orthogonal `X`/`Z`-Sector Irreducibility for Non-Monotone Decoder Failure Sets

Formalizes the structural irreducibility engine (`circuits.tex:12-37`) for circuit-noise Metropolis
chains running directly on (non-monotone) CSS decoder failure sets `failureEvents (fun E ↦
xFails E ∨ zFails E)` via symplectic `(optXBit, optZBit)` sector factorization, together with
sector-invariance and joint `X/Z` failing witnesses for the 1-round `40`-gate (`RotatedSC3Gate`),
`2d = 6`-round `240`-gate (`RotatedSC3SpacetimeGate`), and general odd-distance `2d`-round
(`RotatedSCSpacetimeGate k`) rotated surface code syndrome-extraction circuits.
-/

public section

open scoped BigOperators
open Finset QuantumCoding QuantumInformation PaperLib.QuantumInformation

namespace Papers.arxiv_2509_13678

section XZSectorIrreducibility

/-- Decidability-encapsulated finset of circuit fault events satisfying predicate `P`. -/
@[irreducible] noncomputable def failureEvents {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] (P : CircuitEvent G F → Prop) :
    Finset (CircuitEvent G F) := by
  classical
  exact Finset.univ.filter P

@[simp]
theorem mem_failureEvents_iff {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)]
    (P : CircuitEvent G F → Prop) (E : CircuitEvent G F) :
    E ∈ failureEvents P ↔ P E := by
  classical
  have h : E ∈ Finset.univ.filter P ↔ E ∈ Finset.univ ∧ P E := Finset.mem_filter
  rw [failureEvents]; exact h.trans (and_iff_right (Finset.mem_univ E))

/-- Construct a `SinglePauli` from its symplectic `(xBit, zBit)` pair. -/
@[expose] def singlePauliOfXZ (x z : ZMod 2) : SinglePauli :=
  if x = 0 then (if z = 0 then .I else .Z) else (if z = 0 then .X else .Y)

private lemma singlePauliOfXZ_self (p : SinglePauli) :
    singlePauliOfXZ p.xBit p.zBit = p := by
  cases p <;> decide

/-- Symplectic coordinate type for one CSS sector (`X` or `Z`) at a gate of kind `k`. -/
abbrev GateXZBit (k : CircuitGateKind) : Type :=
  match k with
  | .prepPlus | .prepZero | .measX | .measZ => ZMod 2
  | .cnot => ZMod 2 × ZMod 2

/-- Project an optional gate fault onto its `X`-sector symplectic bits. -/
@[expose] def optXBit {k : CircuitGateKind} : Option (CircuitGateFault k) → GateXZBit k :=
  match k with
  | .prepPlus | .prepZero | .measX | .measZ =>
    fun o ↦ match o with | none => 0 | some ⟨p, _⟩ => p.xBit
  | .cnot =>
    fun o ↦ match o with | none => (0, 0) | some ⟨pq, _⟩ => (pq.1.xBit, pq.2.xBit)

/-- Project an optional gate fault onto its `Z`-sector symplectic bits. -/
@[expose] def optZBit {k : CircuitGateKind} : Option (CircuitGateFault k) → GateXZBit k :=
  match k with
  | .prepPlus | .prepZero | .measX | .measZ =>
    fun o ↦ match o with | none => 0 | some ⟨p, _⟩ => p.zBit
  | .cnot =>
    fun o ↦ match o with | none => (0, 0) | some ⟨pq, _⟩ => (pq.1.zBit, pq.2.zBit)

/-- Reassemble an optional gate fault from its `(X, Z)` symplectic coordinates. -/
@[expose] def mkGateOption (k : CircuitGateKind) :
    GateXZBit k → GateXZBit k → Option (CircuitGateFault k) :=
  match k with
  | .prepPlus | .prepZero | .measX | .measZ => fun x z ↦
    let p := singlePauliOfXZ x z
    if h : p = .I then none else some ⟨p, h⟩
  | .cnot => fun x z ↦
    let pq := (singlePauliOfXZ x.1 z.1, singlePauliOfXZ x.2 z.2)
    if h : pq = (.I, .I) then none else some ⟨pq, h⟩

private lemma mkGateOption_optXBit_optZBit (k : CircuitGateKind)
    (o : Option (CircuitGateFault k)) :
    mkGateOption k (optXBit o) (optZBit o) = o := by
  cases k with
  | prepPlus | prepZero | measX | measZ =>
    rcases o with _ | ⟨p, hp⟩
    · decide
    · simp [optXBit, optZBit, mkGateOption, singlePauliOfXZ_self p, hp]
  | cnot =>
    rcases o with _ | ⟨⟨p₁, p₂⟩, hp⟩
    · decide
    · simp [optXBit, optZBit, mkGateOption, singlePauliOfXZ_self p₁,
        singlePauliOfXZ_self p₂, hp]

private lemma optXBit_mkGateOption (k : CircuitGateKind) (x z : GateXZBit k) :
    optXBit (mkGateOption k x z) = x := by
  cases k with
  | prepPlus => exact (by decide : ∀ a b : ZMod 2, optXBit (mkGateOption .prepPlus a b) = a) x z
  | prepZero => exact (by decide : ∀ a b : ZMod 2, optXBit (mkGateOption .prepZero a b) = a) x z
  | measX => exact (by decide : ∀ a b : ZMod 2, optXBit (mkGateOption .measX a b) = a) x z
  | measZ => exact (by decide : ∀ a b : ZMod 2, optXBit (mkGateOption .measZ a b) = a) x z
  | cnot =>
    rcases x with ⟨x₁, x₂⟩; rcases z with ⟨z₁, z₂⟩
    exact (by decide : ∀ a₁ a₂ b₁ b₂ : ZMod 2,
      optXBit (mkGateOption .cnot (a₁, a₂) (b₁, b₂)) = (a₁, a₂)) x₁ x₂ z₁ z₂

private lemma optZBit_mkGateOption (k : CircuitGateKind) (x z : GateXZBit k) :
    optZBit (mkGateOption k x z) = z := by
  cases k with
  | prepPlus => exact (by decide : ∀ a b : ZMod 2, optZBit (mkGateOption .prepPlus a b) = b) x z
  | prepZero => exact (by decide : ∀ a b : ZMod 2, optZBit (mkGateOption .prepZero a b) = b) x z
  | measX => exact (by decide : ∀ a b : ZMod 2, optZBit (mkGateOption .measX a b) = b) x z
  | measZ => exact (by decide : ∀ a b : ZMod 2, optZBit (mkGateOption .measZ a b) = b) x z
  | cnot =>
    rcases x with ⟨x₁, x₂⟩; rcases z with ⟨z₁, z₂⟩
    exact (by decide : ∀ a₁ a₂ b₁ b₂ : ZMod 2,
      optZBit (mkGateOption .cnot (a₁, a₂) (b₁, b₂)) = (b₁, b₂)) x₁ x₂ z₁ z₂

private lemma circuitEventToOption_optionToCircuitEvent {G : Type*} {F : G → Type*}
    [Fintype G] [∀ g, Fintype (F g)] (φ : (g : G) → Option (F g)) (g : G) :
    circuitEventToOption (optionToCircuitEvent φ) g = φ g := by
  classical
  exact congrFun (circuitEventEquivPiOption.right_inv φ) g

private lemma step_reachable_update {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    (ℱ : Finset (CircuitEvent G F)) (A : ℱ) (g : G) (v : Option (F g))
    (hmem : optionToCircuitEvent (Function.update (circuitEventToOption A.1) g v) ∈ ℱ) :
    Relation.ReflTransGen (fun X Y : ℱ ↦ ∃ e : Σ x, F x, circuitStep X.1 e = Y.1)
      A ⟨optionToCircuitEvent (Function.update (circuitEventToOption A.1) g v), hmem⟩ := by
  suffices ∀ B : ℱ, B.1 = optionToCircuitEvent (Function.update (circuitEventToOption A.1) g v) →
      Relation.ReflTransGen (fun X Y : ℱ ↦ ∃ e : Σ x, F x, circuitStep X.1 e = Y.1) A B from
    this ⟨optionToCircuitEvent (Function.update (circuitEventToOption A.1) g v), hmem⟩ rfl
  intro B hB
  by_cases hcur : circuitEventToOption A.1 g = v
  · have hupd : Function.update (circuitEventToOption A.1) g v = circuitEventToOption A.1 := by
      funext x; by_cases hx : x = g
      · subst hx; simp [hcur]
      · simp [hx]
    have hAB : A.1 = B.1 := by
      rw [hB]
      apply circuitEventEquivPiOption.injective
      funext x
      rw [circuitEventEquivPiOption_apply, circuitEventEquivPiOption_apply]
      rw [circuitEventToOption_optionToCircuitEvent, hupd]
    rw [Subtype.ext hAB]
  · cases v with
    | none =>
      rcases hopt : circuitEventToOption A.1 g with _ | f
      · exact absurd hopt hcur
      · have hstep : circuitStep A.1 ⟨g, f⟩ = B.1 := by
          rw [hB]
          apply circuitEventEquivPiOption.injective
          funext x
          rw [circuitEventEquivPiOption_apply, circuitEventEquivPiOption_apply,
            circuitEventToOption_circuitStep]
          dsimp only
          change Function.update (circuitEventToOption A.1) g
              (if circuitEventToOption A.1 g = some f then none else some f) x =
            circuitEventToOption (optionToCircuitEvent
              (Function.update (circuitEventToOption A.1) g none)) x
          rw [circuitEventToOption_optionToCircuitEvent, hopt]
          simp only [↓reduceIte]
        exact Relation.ReflTransGen.single ⟨⟨g, f⟩, hstep⟩
    | some f =>
      have hne : circuitEventToOption A.1 g ≠ some f := hcur
      have hstep : circuitStep A.1 ⟨g, f⟩ = B.1 := by
        rw [hB]
        apply circuitEventEquivPiOption.injective
        funext x
        rw [circuitEventEquivPiOption_apply, circuitEventEquivPiOption_apply,
          circuitEventToOption_circuitStep]
        dsimp only
        change Function.update (circuitEventToOption A.1) g
            (if circuitEventToOption A.1 g = some f then none else some f) x =
          circuitEventToOption (optionToCircuitEvent
            (Function.update (circuitEventToOption A.1) g (some f))) x
        rw [circuitEventToOption_optionToCircuitEvent]
        simp only [hne, ↓reduceIte]
      exact Relation.ReflTransGen.single ⟨⟨g, f⟩, hstep⟩

private noncomputable def overrideAssign {G : Type*} {F : G → Type*} [DecidableEq G]
    (l : List G) (base target : (g : G) → Option (F g)) (g : G) : Option (F g) :=
  if g ∈ l then target g else base g

private lemma overrideAssign_nil {G : Type*} {F : G → Type*} [DecidableEq G]
    (base target : (g : G) → Option (F g)) :
    overrideAssign ([] : List G) base target = base := rfl

private lemma step_reachable_override {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    (ℱ : Finset (CircuitEvent G F))
    (base target : (g : G) → Option (F g)) (l : List G)
    (hinv : ∀ l' : List G, (∀ g ∈ l', g ∈ l) →
      optionToCircuitEvent (overrideAssign l' base target) ∈ ℱ) :
    Relation.ReflTransGen (fun X Y : ℱ ↦ ∃ e : Σ x, F x, circuitStep X.1 e = Y.1)
      ⟨optionToCircuitEvent base, by
        simpa only [overrideAssign_nil] using hinv [] (fun _ h ↦ nomatch h)⟩
      ⟨optionToCircuitEvent (overrideAssign l base target),
        hinv l (fun _ h ↦ h)⟩ := by
  induction l with
  | nil =>
    have hnil : overrideAssign ([] : List G) base target = base := rfl
    simp only [hnil]
    exact Relation.ReflTransGen.refl
  | cons g gs ih =>
    have hinv_gs : ∀ l' : List G, (∀ x ∈ l', x ∈ gs) →
        optionToCircuitEvent (overrideAssign l' base target) ∈ ℱ := fun l' hl' ↦
      hinv l' fun x hx ↦ List.mem_cons_of_mem g (hl' x hx)
    have hprev := ih hinv_gs
    let E_gs : ℱ := ⟨optionToCircuitEvent (overrideAssign gs base target),
      hinv_gs gs (fun _ h ↦ h)⟩
    have hupd_eq : Function.update (circuitEventToOption E_gs.1) g (target g) =
        overrideAssign (g :: gs) base target := by
      funext x
      have hright : circuitEventToOption E_gs.1 x = overrideAssign gs base target x :=
        circuitEventToOption_optionToCircuitEvent (overrideAssign gs base target) x
      by_cases hx : x = g
      · subst hx; simp [Function.update, overrideAssign]
      · simp [Function.update, overrideAssign, hx, hright]
    have hmem_next :
        optionToCircuitEvent (Function.update (circuitEventToOption E_gs.1) g (target g)) ∈ ℱ := by
      rw [hupd_eq]
      exact hinv (g :: gs) (fun _ h ↦ h)
    have hstep := step_reachable_update ℱ E_gs g (target g) hmem_next
    have hsub_eq :
        (⟨optionToCircuitEvent (Function.update (circuitEventToOption E_gs.1) g (target g)),
          hmem_next⟩ : ℱ) =
        ⟨optionToCircuitEvent (overrideAssign (g :: gs) base target),
          hinv (g :: gs) (fun _ h ↦ h)⟩ :=
      Subtype.ext (by dsimp; rw [hupd_eq])
    rw [hsub_eq] at hstep
    exact hprev.trans hstep

private lemma step_reachable_reverse {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    {ℱ : Finset (CircuitEvent G F)} {A B : ℱ}
    (hpath : Relation.ReflTransGen (fun X Y : ℱ ↦ ∃ e : Σ x, F x, circuitStep X.1 e = Y.1) A B) :
    Relation.ReflTransGen (fun X Y : ℱ ↦ ∃ e : Σ x, F x, circuitStep X.1 e = Y.1) B A := by
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail B' C' _ hstep ih =>
    obtain ⟨e, he⟩ := hstep
    obtain ⟨e', _, he'⟩ := circuitStep_reverse B'.1 e
    rw [he] at he'
    exact (Relation.ReflTransGen.single ⟨e', he'⟩).trans ih

/-- **General orthogonal `X`/`Z`-sector irreducibility theorem (`circuits.tex:12-37`)**:
for any circuit whose CSS `X`-failure predicate `xFails` depends only on `optXBit` and `Z`-failure
predicate `zFails` depends only on `optZBit`, and which admits a joint failing event `Estar`
failing both sectors, the circuit-noise Metropolis chain directly on the (possibly non-monotone)
decoder failure set `failureEvents (fun E ↦ xFails E ∨ zFails E)` is irreducible. -/
theorem isIrreducible_circuitMatrix_of_xzSector {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (gKind : G → CircuitGateKind) {p : G → ℝ} {q : (g : G) → CircuitGateFault (gKind g) → ℝ}
    (xFails zFails : CircuitEvent G (fun g ↦ CircuitGateFault (gKind g)) → Prop)
    (hx_inv : ∀ A B,
      (∀ g, optXBit (circuitEventToOption A g) = optXBit (circuitEventToOption B g)) →
      (xFails A ↔ xFails B))
    (hz_inv : ∀ A B,
      (∀ g, optZBit (circuitEventToOption A g) = optZBit (circuitEventToOption B g)) →
      (zFails A ↔ zFails B))
    (Estar : CircuitEvent G (fun g ↦ CircuitGateFault (gKind g)))
    (hxStar : xFails Estar) (hzStar : zFails Estar)
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1) :
    let ℱ := failureEvents (fun E ↦ xFails E ∨ zFails E)
    (circuitMatrix p q ℱ).IsIrreducible := by
  intro ℱ
  have hEstar_mem : Estar ∈ ℱ := (mem_failureEvents_iff _ _).mpr (Or.inl hxStar)
  let Estar' : ℱ := ⟨Estar, hEstar_mem⟩
  have hreach_star : ∀ A : ℱ,
      Relation.ReflTransGen (fun X Y : ℱ ↦ ∃ e : Σ x, CircuitGateFault (gKind x),
        circuitStep X.1 e = Y.1) A Estar' := by
    intro A
    have hA : xFails A.1 ∨ zFails A.1 := (mem_failureEvents_iff _ _).mp A.2
    let l : List G := (Finset.univ : Finset G).toList
    have hbase_eq : optionToCircuitEvent (circuitEventToOption A.1) = A.1 :=
      circuitEventEquivPiOption.left_inv A.1
    have hstar_eq : optionToCircuitEvent (circuitEventToOption Estar) = Estar :=
      circuitEventEquivPiOption.left_inv Estar
    rcases hA with hAx | hAz
    · let target₁ : (g : G) → Option (CircuitGateFault (gKind g)) := fun g ↦
        mkGateOption (gKind g) (optXBit (circuitEventToOption A.1 g))
          (optZBit (circuitEventToOption Estar g))
      have hinv₁ : ∀ l' : List G, (∀ g ∈ l', g ∈ l) →
          optionToCircuitEvent (overrideAssign l' (circuitEventToOption A.1) target₁) ∈ ℱ := by
        intro l' _
        rw [mem_failureEvents_iff]
        left
        refine (hx_inv _ A.1 fun g ↦ ?_).mpr hAx
        rw [circuitEventToOption_optionToCircuitEvent, overrideAssign]
        split_ifs
        · exact optXBit_mkGateOption (gKind g) _ _
        · rfl
      have hpath₁ := step_reachable_override ℱ (circuitEventToOption A.1) target₁ l hinv₁
      have hAeq : (⟨optionToCircuitEvent (circuitEventToOption A.1), by
          simpa only [overrideAssign_nil] using hinv₁ [] (fun _ h ↦ nomatch h)⟩ : ℱ) = A :=
        Subtype.ext hbase_eq
      rw [hAeq] at hpath₁
      let M_assign := overrideAssign l (circuitEventToOption A.1) target₁
      have hM_eq_t : M_assign = target₁ := by
        funext g
        simp [M_assign, overrideAssign, l, Finset.mem_toList]
      let M : ℱ := ⟨optionToCircuitEvent M_assign, hinv₁ l (fun _ h ↦ h)⟩
      have hinv₂ : ∀ l' : List G, (∀ g ∈ l', g ∈ l) →
          optionToCircuitEvent (overrideAssign l' (circuitEventToOption M.1)
            (circuitEventToOption Estar)) ∈ ℱ := by
        intro l' _
        rw [mem_failureEvents_iff]
        right
        refine (hz_inv _ Estar fun g ↦ ?_).mpr hzStar
        have hMright := circuitEventToOption_optionToCircuitEvent M_assign g
        rw [circuitEventToOption_optionToCircuitEvent, overrideAssign]
        split_ifs
        · rfl
        · change optZBit (circuitEventToOption (optionToCircuitEvent M_assign) g) = _
          rw [hMright, hM_eq_t]
          exact optZBit_mkGateOption (gKind g) _ _
      have hpath₂ := step_reachable_override ℱ (circuitEventToOption M.1)
        (circuitEventToOption Estar) l hinv₂
      have hMeq : (⟨optionToCircuitEvent (circuitEventToOption M.1), by
          simpa only [overrideAssign_nil] using hinv₂ [] (fun _ h ↦ nomatch h)⟩ : ℱ) = M :=
        Subtype.ext (circuitEventEquivPiOption.left_inv M.1)
      have hEeq : (⟨optionToCircuitEvent (overrideAssign l (circuitEventToOption M.1)
            (circuitEventToOption Estar)), hinv₂ l (fun _ h ↦ h)⟩ : ℱ) = Estar' := by
        apply Subtype.ext
        dsimp
        have hfull : overrideAssign l (circuitEventToOption M.1) (circuitEventToOption Estar) =
            circuitEventToOption Estar := by
          funext g; simp [overrideAssign, l, Finset.mem_toList]
        rw [hfull, hstar_eq]
      rw [hMeq, hEeq] at hpath₂
      exact hpath₁.trans hpath₂
    · let target₁ : (g : G) → Option (CircuitGateFault (gKind g)) := fun g ↦
        mkGateOption (gKind g) (optXBit (circuitEventToOption Estar g))
          (optZBit (circuitEventToOption A.1 g))
      have hinv₁ : ∀ l' : List G, (∀ g ∈ l', g ∈ l) →
          optionToCircuitEvent (overrideAssign l' (circuitEventToOption A.1) target₁) ∈ ℱ := by
        intro l' _
        rw [mem_failureEvents_iff]
        right
        refine (hz_inv _ A.1 fun g ↦ ?_).mpr hAz
        rw [circuitEventToOption_optionToCircuitEvent, overrideAssign]
        split_ifs
        · exact optZBit_mkGateOption (gKind g) _ _
        · rfl
      have hpath₁ := step_reachable_override ℱ (circuitEventToOption A.1) target₁ l hinv₁
      have hAeq : (⟨optionToCircuitEvent (circuitEventToOption A.1), by
          simpa only [overrideAssign_nil] using hinv₁ [] (fun _ h ↦ nomatch h)⟩ : ℱ) = A :=
        Subtype.ext hbase_eq
      rw [hAeq] at hpath₁
      let M_assign := overrideAssign l (circuitEventToOption A.1) target₁
      have hM_eq_t : M_assign = target₁ := by
        funext g
        simp [M_assign, overrideAssign, l, Finset.mem_toList]
      let M : ℱ := ⟨optionToCircuitEvent M_assign, hinv₁ l (fun _ h ↦ h)⟩
      have hinv₂ : ∀ l' : List G, (∀ g ∈ l', g ∈ l) →
          optionToCircuitEvent (overrideAssign l' (circuitEventToOption M.1)
            (circuitEventToOption Estar)) ∈ ℱ := by
        intro l' _
        rw [mem_failureEvents_iff]
        left
        refine (hx_inv _ Estar fun g ↦ ?_).mpr hxStar
        have hMright := circuitEventToOption_optionToCircuitEvent M_assign g
        rw [circuitEventToOption_optionToCircuitEvent, overrideAssign]
        split_ifs
        · rfl
        · change optXBit (circuitEventToOption (optionToCircuitEvent M_assign) g) = _
          rw [hMright, hM_eq_t]
          exact optXBit_mkGateOption (gKind g) _ _
      have hpath₂ := step_reachable_override ℱ (circuitEventToOption M.1)
        (circuitEventToOption Estar) l hinv₂
      have hMeq : (⟨optionToCircuitEvent (circuitEventToOption M.1), by
          simpa only [overrideAssign_nil] using hinv₂ [] (fun _ h ↦ nomatch h)⟩ : ℱ) = M :=
        Subtype.ext (circuitEventEquivPiOption.left_inv M.1)
      have hEeq : (⟨optionToCircuitEvent (overrideAssign l (circuitEventToOption M.1)
            (circuitEventToOption Estar)), hinv₂ l (fun _ h ↦ h)⟩ : ℱ) = Estar' := by
        apply Subtype.ext
        dsimp
        have hfull : overrideAssign l (circuitEventToOption M.1) (circuitEventToOption Estar) =
            circuitEventToOption Estar := by
          funext g; simp [overrideAssign, l, Finset.mem_toList]
        rw [hfull, hstar_eq]
      rw [hMeq, hEeq] at hpath₂
      exact hpath₁.trans hpath₂
  exact isIrreducible_circuitMatrix_of_stepConnected ℱ hp0 hp1 hq0 hq1 hcase1 fun A B ↦
    (hreach_star A).trans (step_reachable_reverse (hreach_star B))

end XZSectorIrreducibility

section SectorInvariance

/-- Pair-uniqueness helper for lists of `(gate, fault)` pairs with duplicate-free gate heads. -/
theorem unique_fault_of_list {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (l : List (Σ g : G, F g)) (hnodup : (l.map Sigma.fst).Nodup) :
    ∀ g f₁ f₂, (⟨g, f₁⟩ : Σ x, F x) ∈ l.toFinset →
      (⟨g, f₂⟩ : Σ x, F x) ∈ l.toFinset → f₁ = f₂ := by
  intro g f₁ f₂ h₁ h₂
  rw [List.mem_toFinset] at h₁ h₂
  induction l with
  | nil => simp at h₁
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup h₁ h₂
    rcases h₁ with h₁h | h₁t <;> rcases h₂ with h₂h | h₂t
    · exact eq_of_heq (Sigma.mk.inj_iff.mp (h₁h.trans h₂h.symm)).2
    · have hga : g = a.1 := congrArg Sigma.fst h₁h
      exact absurd (List.mem_map.mpr ⟨⟨g, f₂⟩, h₂t, hga⟩) hnodup.1
    · have hga : g = a.1 := congrArg Sigma.fst h₂h
      exact absurd (List.mem_map.mpr ⟨⟨g, f₁⟩, h₁t, hga⟩) hnodup.1
    · exact ih hnodup.2 h₁t h₂t

private lemma sum_pairs_eq_sum_option {G : Type*} {F : G → Type*} {M : Type*}
    [Fintype G] [∀ g, Finite (F g)] [AddCommMonoid M]
    (E : CircuitEvent G F) (h : (g : G) → F g → M) :
    ∑ x ∈ E.pairs, h x.1 x.2 =
      ∑ g : G, Option.elim (circuitEventToOption E g) 0 (fun f ↦ h g f) := by
  classical
  let _ : ∀ g, Fintype (F g) := fun g ↦ Fintype.ofFinite (F g)
  have heq : optionToCircuitEvent (circuitEventToOption E) = E :=
    circuitEventEquivPiOption.left_inv E
  conv_lhs => rw [← heq, sum_optionToCircuitEvent_pairs]
  exact Finset.sum_congr rfl fun g _ ↦ by cases circuitEventToOption E g <;> rfl

private lemma sum_pairs_filter_round_eq_sum_option {R : ℕ} {G₀ : Type*}
    {F : Fin R × G₀ → Type*} {M : Type*}
    [Fintype G₀] [∀ rg, Finite (F rg)] [AddCommMonoid M]
    (E : CircuitEvent (Fin R × G₀) F) (r : Fin R) (h : (rg : Fin R × G₀) → F rg → M) :
    ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), h x.1 x.2 =
      ∑ g : G₀, Option.elim (circuitEventToOption E (r, g)) 0 (fun f ↦ h (r, g) f) := by
  rw [Finset.sum_filter,
    sum_pairs_eq_sum_option E (fun rg f ↦ if rg.1 = r then h rg f else 0),
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · exact Finset.sum_congr rfl fun g _ ↦ by
      cases circuitEventToOption E (r, g) <;> simp
  · intro r' _ hr'
    exact Finset.sum_eq_zero fun g _ ↦ by
      cases circuitEventToOption E (r', g) <;> simp [hr']
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma pi_single_eq_zero_of {α M : Type*} [DecidableEq α] [Zero M]
    (a : α) {x : M} (hx : x = 0) : (Pi.single a x : α → M) = 0 := by simp [hx]

private lemma zero_eq_pi_single_of {α M : Type*} [DecidableEq α] [Zero M]
    (a : α) {x : M} (hx : 0 = x) : (0 : α → M) = Pi.single a x := by simp [← hx]

private lemma pi_single_congr_val {α M : Type*} [DecidableEq α] [Zero M]
    (a : α) {x y : M} (h : x = y) : (Pi.single a x : α → M) = Pi.single a y :=
  congrArg (Pi.single a) h

private lemma optXBit_propagateRotatedSC3 (g : RotatedSC3Gate)
    (o₁ o₂ : Option (CircuitGateFault g.kind)) : optXBit o₁ = optXBit o₂ →
    Option.elim o₁ 0 (fun f ↦ (propagateRotatedSC3Fault g f).1) =
      Option.elim o₂ 0 (fun f ↦ (propagateRotatedSC3Fault g f).1) ∧
    Option.elim o₁ 0 (fun f ↦ (propagateRotatedSC3MeasFault g f).2) =
      Option.elim o₂ 0 (fun f ↦ (propagateRotatedSC3MeasFault g f).2) := by
  intro h
  cases g <;> rcases o₁ with _ | ⟨f₁, hf₁⟩ <;> rcases o₂ with _ | ⟨f₂, hf₂⟩ <;>
    simp only [optXBit, Prod.mk.injEq,
      RotatedSC3Gate.kind_xPlaqPrep, RotatedSC3Gate.kind_xPlaqCnot, RotatedSC3Gate.kind_xPlaqMeas,
      RotatedSC3Gate.kind_xBdyPrep, RotatedSC3Gate.kind_xBdyCnot, RotatedSC3Gate.kind_xBdyMeas,
      RotatedSC3Gate.kind_zPlaqPrep, RotatedSC3Gate.kind_zPlaqCnot, RotatedSC3Gate.kind_zPlaqMeas,
      RotatedSC3Gate.kind_zBdyPrep, RotatedSC3Gate.kind_zBdyCnot,
      RotatedSC3Gate.kind_zBdyMeas] at h <;>
    dsimp only [Option.elim] <;>
    simp only [propagateRotatedSC3Fault_xPlaqPrep, propagateRotatedSC3Fault_xPlaqCnot,
      propagateRotatedSC3Fault_xBdyPrep, propagateRotatedSC3Fault_xBdyCnot,
      propagateRotatedSC3Fault_zPlaqPrep, propagateRotatedSC3Fault_zPlaqCnot,
      propagateRotatedSC3Fault_zBdyPrep, propagateRotatedSC3Fault_zBdyCnot,
      propagateRotatedSC3MeasFault_xPlaqPrep, propagateRotatedSC3MeasFault_xPlaqCnot,
      propagateRotatedSC3MeasFault_xPlaqMeas, propagateRotatedSC3MeasFault_xBdyPrep,
      propagateRotatedSC3MeasFault_xBdyCnot, propagateRotatedSC3MeasFault_xBdyMeas,
      propagateRotatedSC3MeasFault_zPlaqPrep, propagateRotatedSC3MeasFault_zPlaqCnot,
      propagateRotatedSC3MeasFault_zPlaqMeas, propagateRotatedSC3MeasFault_zBdyPrep,
      propagateRotatedSC3MeasFault_zBdyCnot, propagateRotatedSC3MeasFault_zBdyMeas] <;>
    constructor
  all_goals first
    | trivial
    | exact (propagateXCheckPrep_fst_eq (by simpa [SinglePauli.xBit] using h.symm)).symm.trans
        (propagateXCheckPrep_fst_I _)
    | exact (propagateXCheckPrep_fst_I _).symm.trans
        (propagateXCheckPrep_fst_eq (by simpa [SinglePauli.xBit] using h))
    | exact propagateXCheckPrep_fst_eq h
    | exact (propagateXCheckCnot_fst_eq (pq₁ := (.I, .I))
        (by simpa [SinglePauli.xBit] using h.1.symm)
        (by simpa [SinglePauli.xBit] using h.2.symm)).symm.trans (propagateXCheckCnot_fst_I _ _)
    | exact (propagateXCheckCnot_fst_I _ _).symm.trans
        (propagateXCheckCnot_fst_eq (pq₁ := (.I, .I))
          (by simpa [SinglePauli.xBit] using h.1)
          (by simpa [SinglePauli.xBit] using h.2))
    | exact propagateXCheckCnot_fst_eq h.1 h.2
    | exact (propagateZCheckCnot_fst_eq (pq₁ := (.I, .I))
        (by simpa [SinglePauli.xBit] using h.1.symm)).symm.trans (propagateZCheckCnot_fst_I _ _)
    | exact (propagateZCheckCnot_fst_I _ _).symm.trans
        (propagateZCheckCnot_fst_eq (pq₁ := (.I, .I))
          (by simpa [SinglePauli.xBit] using h.1))
    | exact propagateZCheckCnot_fst_eq h.1
    | exact zero_eq_pi_single_of _ h
    | exact pi_single_eq_zero_of _ h
    | exact pi_single_congr_val _ h
    | exact zero_eq_pi_single_of _ h.2
    | exact pi_single_eq_zero_of _ h.2
    | exact pi_single_congr_val _ h.2

private lemma optZBit_propagateRotatedSC3 (g : RotatedSC3Gate)
    (o₁ o₂ : Option (CircuitGateFault g.kind)) : optZBit o₁ = optZBit o₂ →
    Option.elim o₁ 0 (fun f ↦ (propagateRotatedSC3Fault g f).2) =
      Option.elim o₂ 0 (fun f ↦ (propagateRotatedSC3Fault g f).2) ∧
    Option.elim o₁ 0 (fun f ↦ (propagateRotatedSC3MeasFault g f).1) =
      Option.elim o₂ 0 (fun f ↦ (propagateRotatedSC3MeasFault g f).1) := by
  intro h
  cases g <;> rcases o₁ with _ | ⟨f₁, hf₁⟩ <;> rcases o₂ with _ | ⟨f₂, hf₂⟩ <;>
    simp only [optZBit, Prod.mk.injEq,
      RotatedSC3Gate.kind_xPlaqPrep, RotatedSC3Gate.kind_xPlaqCnot, RotatedSC3Gate.kind_xPlaqMeas,
      RotatedSC3Gate.kind_xBdyPrep, RotatedSC3Gate.kind_xBdyCnot, RotatedSC3Gate.kind_xBdyMeas,
      RotatedSC3Gate.kind_zPlaqPrep, RotatedSC3Gate.kind_zPlaqCnot, RotatedSC3Gate.kind_zPlaqMeas,
      RotatedSC3Gate.kind_zBdyPrep, RotatedSC3Gate.kind_zBdyCnot,
      RotatedSC3Gate.kind_zBdyMeas] at h <;>
    dsimp only [Option.elim] <;>
    simp only [propagateRotatedSC3Fault_xPlaqPrep, propagateRotatedSC3Fault_xPlaqCnot,
      propagateRotatedSC3Fault_xBdyPrep, propagateRotatedSC3Fault_xBdyCnot,
      propagateRotatedSC3Fault_zPlaqPrep, propagateRotatedSC3Fault_zPlaqCnot,
      propagateRotatedSC3Fault_zBdyPrep, propagateRotatedSC3Fault_zBdyCnot,
      propagateRotatedSC3MeasFault_xPlaqPrep, propagateRotatedSC3MeasFault_xPlaqCnot,
      propagateRotatedSC3MeasFault_xPlaqMeas, propagateRotatedSC3MeasFault_xBdyPrep,
      propagateRotatedSC3MeasFault_xBdyCnot, propagateRotatedSC3MeasFault_xBdyMeas,
      propagateRotatedSC3MeasFault_zPlaqPrep, propagateRotatedSC3MeasFault_zPlaqCnot,
      propagateRotatedSC3MeasFault_zPlaqMeas, propagateRotatedSC3MeasFault_zBdyPrep,
      propagateRotatedSC3MeasFault_zBdyCnot, propagateRotatedSC3MeasFault_zBdyMeas] <;>
    constructor
  all_goals first
    | trivial
    | exact (propagateZCheckPrep_snd_eq (by simpa [SinglePauli.zBit] using h.symm)).symm.trans
        (propagateZCheckPrep_snd_I _)
    | exact (propagateZCheckPrep_snd_I _).symm.trans
        (propagateZCheckPrep_snd_eq (by simpa [SinglePauli.zBit] using h))
    | exact propagateZCheckPrep_snd_eq h
    | exact (propagateXCheckCnot_snd_eq (pq₁ := (.I, .I))
        (by simpa [SinglePauli.zBit] using h.2.symm)).symm.trans (propagateXCheckCnot_snd_I _ _)
    | exact (propagateXCheckCnot_snd_I _ _).symm.trans
        (propagateXCheckCnot_snd_eq (pq₁ := (.I, .I))
          (by simpa [SinglePauli.zBit] using h.2))
    | exact propagateXCheckCnot_snd_eq h.2
    | exact (propagateZCheckCnot_snd_eq (pq₁ := (.I, .I))
        (by simpa [SinglePauli.zBit] using h.1.symm)
        (by simpa [SinglePauli.zBit] using h.2.symm)).symm.trans (propagateZCheckCnot_snd_I _ _)
    | exact (propagateZCheckCnot_snd_I _ _).symm.trans
        (propagateZCheckCnot_snd_eq (pq₁ := (.I, .I))
          (by simpa [SinglePauli.zBit] using h.1)
          (by simpa [SinglePauli.zBit] using h.2))
    | exact propagateZCheckCnot_snd_eq h.1 h.2
    | exact zero_eq_pi_single_of _ h
    | exact pi_single_eq_zero_of _ h
    | exact pi_single_congr_val _ h
    | exact zero_eq_pi_single_of _ h.1
    | exact pi_single_eq_zero_of _ h.1
    | exact pi_single_congr_val _ h.1

/-- Residual `X` logical failure predicate on the 1-round `40`-gate `RotatedSC3Gate` circuit. -/
@[expose] def rotatedSC3CausesXFailure
    (E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)) : Prop :=
  ∃ cX, IsMinWeightXCorrection rotatedSurfaceCode3 (propagateRotatedSC3Event E).1 cX ∧
    (propagateRotatedSC3Event E).1 + cX ∉ rotatedSurfaceCode3.xStabilizerCode

/-- Residual `Z` logical failure predicate on the 1-round `40`-gate `RotatedSC3Gate` circuit. -/
@[expose] def rotatedSC3CausesZFailure
    (E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)) : Prop :=
  ∃ cZ, IsMinWeightZCorrection rotatedSurfaceCode3 (propagateRotatedSC3Event E).2 cZ ∧
    (propagateRotatedSC3Event E).2 + cZ ∉ rotatedSurfaceCode3.zStabilizerCode

theorem rotatedSC3CausesXFailure_iff_of_optXBit
    (A B : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind))
    (h : ∀ g, optXBit (circuitEventToOption A g) = optXBit (circuitEventToOption B g)) :
    rotatedSC3CausesXFailure A ↔ rotatedSC3CausesXFailure B := by
  have heq : (propagateRotatedSC3Event A).1 = (propagateRotatedSC3Event B).1 := by
    change ∑ x ∈ A.pairs, (propagateRotatedSC3Fault x.1 x.2).1 =
      ∑ x ∈ B.pairs, (propagateRotatedSC3Fault x.1 x.2).1
    rw [sum_pairs_eq_sum_option A (fun g f ↦ (propagateRotatedSC3Fault g f).1),
      sum_pairs_eq_sum_option B (fun g f ↦ (propagateRotatedSC3Fault g f).1)]
    exact Finset.sum_congr rfl fun g _ ↦ (optXBit_propagateRotatedSC3 g _ _ (h g)).1
  simp only [rotatedSC3CausesXFailure, heq]

theorem rotatedSC3CausesZFailure_iff_of_optZBit
    (A B : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind))
    (h : ∀ g, optZBit (circuitEventToOption A g) = optZBit (circuitEventToOption B g)) :
    rotatedSC3CausesZFailure A ↔ rotatedSC3CausesZFailure B := by
  have heq : (propagateRotatedSC3Event A).2 = (propagateRotatedSC3Event B).2 := by
    change ∑ x ∈ A.pairs, (propagateRotatedSC3Fault x.1 x.2).2 =
      ∑ x ∈ B.pairs, (propagateRotatedSC3Fault x.1 x.2).2
    rw [sum_pairs_eq_sum_option A (fun g f ↦ (propagateRotatedSC3Fault g f).2),
      sum_pairs_eq_sum_option B (fun g f ↦ (propagateRotatedSC3Fault g f).2)]
    exact Finset.sum_congr rfl fun g _ ↦ (optZBit_propagateRotatedSC3 g _ _ (h g)).1
  simp only [rotatedSC3CausesZFailure, heq]

theorem exists_rotatedSC3CausesFailure_joint :
    ∃ Estar : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind),
      rotatedSC3CausesXFailure Estar ∧ rotatedSC3CausesZFailure Estar := by
  let e₁ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.xBdyCnot 0 0, ⟨(.I, .X), by decide⟩⟩
  let e₂ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.xPlaqCnot 1 0, ⟨(.I, .X), by decide⟩⟩
  let e₃ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.xPlaqCnot 1 2, ⟨(.I, .X), by decide⟩⟩
  let e₄ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.zPlaqCnot 0 0, ⟨(.Z, .I), by decide⟩⟩
  let e₅ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.zPlaqCnot 0 2, ⟨(.Z, .I), by decide⟩⟩
  let e₆ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.zBdyCnot 0 0, ⟨(.Z, .I), by decide⟩⟩
  let l : List (Σ g : RotatedSC3Gate, CircuitGateFault g.kind) := [e₁, e₂, e₃, e₄, e₅, e₆]
  have hnodup : (l.map Sigma.fst).Nodup := by simp [l, e₁, e₂, e₃, e₄, e₅, e₆]
  let E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind) :=
    ⟨l.toFinset, unique_fault_of_list l hnodup⟩
  have hEX : (propagateRotatedSC3Event E).1 = rotatedSurfaceCode3LogicalX := by
    change ∑ x ∈ l.toFinset, (propagateRotatedSC3Fault x.1 x.2).1 = rotatedSurfaceCode3LogicalX
    rw [List.sum_toFinset _ (List.Nodup.of_map Sigma.fst hnodup)]
    simp only [l, e₁, e₂, e₃, e₄, e₅, e₆, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    ext q; fin_cases q <;> decide
  have hEZ : (propagateRotatedSC3Event E).2 = rotatedSurfaceCode3LogicalZ := by
    change ∑ x ∈ l.toFinset, (propagateRotatedSC3Fault x.1 x.2).2 = rotatedSurfaceCode3LogicalZ
    rw [List.sum_toFinset _ (List.Nodup.of_map Sigma.fst hnodup)]
    simp only [l, e₁, e₂, e₃, e₄, e₅, e₆, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    ext q; fin_cases q <;> decide
  refine ⟨E, ⟨0, ⟨?_, ?_⟩, ?_⟩, ⟨0, ⟨?_, ?_⟩, ?_⟩⟩
  · rw [hEX]; ext k; fin_cases k <;> decide
  · intro c' _; rw [show hammingNorm (0 : Fin 9 → ZMod 2) = 0 by decide]; exact Nat.zero_le _
  · rw [hEX, add_zero]; exact rotatedSurfaceCode3LogicalX_notMem_xStabilizerCode
  · rw [hEZ]; ext k; fin_cases k <;> decide
  · intro c' _; rw [show hammingNorm (0 : Fin 9 → ZMod 2) = 0 by decide]; exact Nat.zero_le _
  · rw [hEZ, add_zero]; exact rotatedSurfaceCode3LogicalZ_notMem_zStabilizerCode

theorem rotatedSC3SpacetimeCausesXFailure_iff_of_optXBit
    (A B : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (h : ∀ rg, optXBit (circuitEventToOption A rg) = optXBit (circuitEventToOption B rg)) :
    rotatedSC3SpacetimeCausesXFailure A ↔ rotatedSC3SpacetimeCausesXFailure B := by
  have hrData : ∀ r, roundDataX A r = roundDataX B r := fun r ↦ by
    rw [roundDataX_def, roundDataX_def,
      sum_pairs_filter_round_eq_sum_option A r (fun rg f ↦ (propagateRotatedSC3Fault rg.2 f).1),
      sum_pairs_filter_round_eq_sum_option B r (fun rg f ↦ (propagateRotatedSC3Fault rg.2 f).1)]
    exact Finset.sum_congr rfl fun g _ ↦ by
      dsimp only; exact (optXBit_propagateRotatedSC3 g _ _ (h (r, g))).1
  have hrMeas : ∀ r, roundMeasZ A r = roundMeasZ B r := fun r ↦ by
    rw [roundMeasZ_def, roundMeasZ_def,
      sum_pairs_filter_round_eq_sum_option A r
        (fun rg f ↦ (propagateRotatedSC3MeasFault rg.2 f).2),
      sum_pairs_filter_round_eq_sum_option B r
        (fun rg f ↦ (propagateRotatedSC3MeasFault rg.2 f).2)]
    exact Finset.sum_congr rfl fun g _ ↦ by
      dsimp only; exact (optXBit_propagateRotatedSC3 g _ _ (h (r, g))).2
  have hsyn : spacetimeXSyndrome A = spacetimeXSyndrome B := by
    funext r; simp only [spacetimeXSyndrome_def, cumDataX_def, hrData, hrMeas]
  have hf : firstDRoundsDataX A = firstDRoundsDataX B := by
    simp only [firstDRoundsDataX_def, hrData]
  simp only [rotatedSC3SpacetimeCausesXFailure_def, IsMinWeightSpacetimeXCorrection_def, hsyn, hf]

theorem rotatedSC3SpacetimeCausesZFailure_iff_of_optZBit
    (A B : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (h : ∀ rg, optZBit (circuitEventToOption A rg) = optZBit (circuitEventToOption B rg)) :
    rotatedSC3SpacetimeCausesZFailure A ↔ rotatedSC3SpacetimeCausesZFailure B := by
  have hrData : ∀ r, roundDataZ A r = roundDataZ B r := fun r ↦ by
    rw [roundDataZ_def, roundDataZ_def,
      sum_pairs_filter_round_eq_sum_option A r (fun rg f ↦ (propagateRotatedSC3Fault rg.2 f).2),
      sum_pairs_filter_round_eq_sum_option B r (fun rg f ↦ (propagateRotatedSC3Fault rg.2 f).2)]
    exact Finset.sum_congr rfl fun g _ ↦ by
      dsimp only; exact (optZBit_propagateRotatedSC3 g _ _ (h (r, g))).1
  have hrMeas : ∀ r, roundMeasX A r = roundMeasX B r := fun r ↦ by
    rw [roundMeasX_def, roundMeasX_def,
      sum_pairs_filter_round_eq_sum_option A r
        (fun rg f ↦ (propagateRotatedSC3MeasFault rg.2 f).1),
      sum_pairs_filter_round_eq_sum_option B r
        (fun rg f ↦ (propagateRotatedSC3MeasFault rg.2 f).1)]
    exact Finset.sum_congr rfl fun g _ ↦ by
      dsimp only; exact (optZBit_propagateRotatedSC3 g _ _ (h (r, g))).2
  have hsyn : spacetimeZSyndrome A = spacetimeZSyndrome B := by
    funext r; simp only [spacetimeZSyndrome_def, cumDataZ_def, hrData, hrMeas]
  have hf : firstDRoundsDataZ A = firstDRoundsDataZ B := by
    simp only [firstDRoundsDataZ_def, hrData]
  simp only [rotatedSC3SpacetimeCausesZFailure_def, IsMinWeightSpacetimeZCorrection_def, hsyn, hf]

theorem exists_rotatedSC3SpacetimeCausesFailure_joint :
    ∃ Estar : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind),
      rotatedSC3SpacetimeCausesXFailure Estar ∧ rotatedSC3SpacetimeCausesZFailure Estar := by
  let r₀ : Fin (syndromeExtractionRounds 3) := ⟨0, by rw [syndromeExtractionRounds_def]; decide⟩
  let e₁ : Σ rg : RotatedSC3SpacetimeGate, CircuitGateFault rg.kind :=
    ⟨(r₀, .xBdyCnot 0 0), ⟨(.I, .X), by decide⟩⟩
  let e₂ : Σ rg : RotatedSC3SpacetimeGate, CircuitGateFault rg.kind :=
    ⟨(r₀, .xPlaqCnot 1 0), ⟨(.I, .X), by decide⟩⟩
  let e₃ : Σ rg : RotatedSC3SpacetimeGate, CircuitGateFault rg.kind :=
    ⟨(r₀, .xPlaqCnot 1 2), ⟨(.I, .X), by decide⟩⟩
  let e₄ : Σ rg : RotatedSC3SpacetimeGate, CircuitGateFault rg.kind :=
    ⟨(r₀, .zPlaqCnot 0 0), ⟨(.Z, .I), by decide⟩⟩
  let e₅ : Σ rg : RotatedSC3SpacetimeGate, CircuitGateFault rg.kind :=
    ⟨(r₀, .zPlaqCnot 0 2), ⟨(.Z, .I), by decide⟩⟩
  let e₆ : Σ rg : RotatedSC3SpacetimeGate, CircuitGateFault rg.kind :=
    ⟨(r₀, .zBdyCnot 0 0), ⟨(.Z, .I), by decide⟩⟩
  let l : List (Σ rg : RotatedSC3SpacetimeGate, CircuitGateFault rg.kind) :=
    [e₁, e₂, e₃, e₄, e₅, e₆]
  have hnodup : (l.map Sigma.fst).Nodup := by
    simp [l, e₁, e₂, e₃, e₄, e₅, e₆]
  let E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind) :=
    ⟨l.toFinset, unique_fault_of_list l hnodup⟩
  have hrX : ∀ r, roundDataX E r = if r = r₀ then rotatedSurfaceCode3LogicalX else 0 := fun r ↦ by
    rw [roundDataX_def, Finset.sum_filter, List.sum_toFinset _ (List.Nodup.of_map Sigma.fst hnodup)]
    simp only [l, e₁, e₂, e₃, e₄, e₅, e₆, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    by_cases hr : r = r₀
    · subst hr; simp only [↓reduceIte]; ext q; fin_cases q <;> decide
    · simp only [Ne.symm hr, hr, ↓reduceIte]; simp
  have hrZ : ∀ r, roundDataZ E r = if r = r₀ then rotatedSurfaceCode3LogicalZ else 0 := fun r ↦ by
    rw [roundDataZ_def, Finset.sum_filter, List.sum_toFinset _ (List.Nodup.of_map Sigma.fst hnodup)]
    simp only [l, e₁, e₂, e₃, e₄, e₅, e₆, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    by_cases hr : r = r₀
    · subst hr; simp only [↓reduceIte]; ext q; fin_cases q <;> decide
    · simp only [Ne.symm hr, hr, ↓reduceIte]; simp
  have hmX : ∀ r, roundMeasX E r = 0 := fun r ↦ by
    rw [roundMeasX_def, Finset.sum_filter, List.sum_toFinset _ (List.Nodup.of_map Sigma.fst hnodup)]
    simp only [l, e₁, e₂, e₃, e₄, e₅, e₆, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    split_ifs <;> simp [propagateRotatedSC3MeasFault_xPlaqCnot,
      propagateRotatedSC3MeasFault_xBdyCnot, propagateRotatedSC3MeasFault_zPlaqCnot,
      propagateRotatedSC3MeasFault_zBdyCnot, SinglePauli.zBit]
  have hmZ : ∀ r, roundMeasZ E r = 0 := fun r ↦ by
    rw [roundMeasZ_def, Finset.sum_filter, List.sum_toFinset _ (List.Nodup.of_map Sigma.fst hnodup)]
    simp only [l, e₁, e₂, e₃, e₄, e₅, e₆, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    split_ifs <;> simp [propagateRotatedSC3MeasFault_xPlaqCnot,
      propagateRotatedSC3MeasFault_xBdyCnot, propagateRotatedSC3MeasFault_zPlaqCnot,
      propagateRotatedSC3MeasFault_zBdyCnot, SinglePauli.xBit]
  have hfX : firstDRoundsDataX E = rotatedSurfaceCode3LogicalX := by
    rw [firstDRoundsDataX_def, Finset.sum_eq_single r₀]
    · simp [hrX]
    · intro r _ hr; simp [hrX, hr]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, by decide⟩) h
  have hfZ : firstDRoundsDataZ E = rotatedSurfaceCode3LogicalZ := by
    rw [firstDRoundsDataZ_def, Finset.sum_eq_single r₀]
    · simp [hrZ]
    · intro r _ hr; simp [hrZ, hr]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, by decide⟩) h
  have hsynX : spacetimeXSyndrome E = 0 := by
    funext r
    have hcum : cumDataX E r = rotatedSurfaceCode3LogicalX := by
      rw [cumDataX_def, Finset.sum_eq_single r₀]
      · simp [hrX]
      · intro r' _ hr'; simp [hrX, hr']
      · intro h
        have hle : r₀ ≤ r := Nat.zero_le r.1
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hle⟩) h
    rw [spacetimeXSyndrome_def, hmZ r, add_zero, hcum]
    change rotatedSurfaceCode3.xSyndrome rotatedSurfaceCode3LogicalX = 0
    ext k; fin_cases k <;> decide
  have hsynZ : spacetimeZSyndrome E = 0 := by
    funext r
    have hcum : cumDataZ E r = rotatedSurfaceCode3LogicalZ := by
      rw [cumDataZ_def, Finset.sum_eq_single r₀]
      · simp [hrZ]
      · intro r' _ hr'; simp [hrZ, hr']
      · intro h
        have hle : r₀ ≤ r := Nat.zero_le r.1
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hle⟩) h
    rw [spacetimeZSyndrome_def, hmX r, add_zero, hcum]
    change rotatedSurfaceCode3.zSyndrome rotatedSurfaceCode3LogicalZ = 0
    ext k; fin_cases k <;> decide
  have hsynX_emp : spacetimeXSyndrome emptyCircuitEvent = 0 := by
    have hx0 : rotatedSurfaceCode3.xSyndrome 0 = 0 := by ext k; fin_cases k <;> decide
    funext r
    have hdx : ∀ r', roundDataX emptyCircuitEvent r' = 0 := fun r' ↦ by
      rw [roundDataX_def]
      exact Finset.sum_eq_zero fun x hx ↦ by cases (Finset.mem_filter.mp hx).1
    have hmz : roundMeasZ emptyCircuitEvent r = 0 := by
      rw [roundMeasZ_def]
      exact Finset.sum_eq_zero fun x hx ↦ by cases (Finset.mem_filter.mp hx).1
    rw [spacetimeXSyndrome_def, cumDataX_def]
    simp only [hdx, hmz, Finset.sum_const_zero, add_zero]
    exact hx0
  have hsynZ_emp : spacetimeZSyndrome emptyCircuitEvent = 0 := by
    have hz0 : rotatedSurfaceCode3.zSyndrome 0 = 0 := by ext k; fin_cases k <;> decide
    funext r
    have hdz : ∀ r', roundDataZ emptyCircuitEvent r' = 0 := fun r' ↦ by
      rw [roundDataZ_def]
      exact Finset.sum_eq_zero fun x hx ↦ by cases (Finset.mem_filter.mp hx).1
    have hmx : roundMeasX emptyCircuitEvent r = 0 := by
      rw [roundMeasX_def]
      exact Finset.sum_eq_zero fun x hx ↦ by cases (Finset.mem_filter.mp hx).1
    rw [spacetimeZSyndrome_def, cumDataZ_def]
    simp only [hdz, hmx, Finset.sum_const_zero, add_zero]
    exact hz0
  have hfX_emp : firstDRoundsDataX emptyCircuitEvent = 0 := by
    simp [firstDRoundsDataX_def, roundDataX_def]
  have hfZ_emp : firstDRoundsDataZ emptyCircuitEvent = 0 := by
    simp [firstDRoundsDataZ_def, roundDataZ_def]
  refine ⟨E, ⟨emptyCircuitEvent, ⟨by simp [hsynX, hsynX_emp], fun _ _ ↦ by simp⟩,
      0, ⟨?_, ?_⟩, ?_⟩,
      ⟨emptyCircuitEvent, ⟨by simp [hsynZ, hsynZ_emp], fun _ _ ↦ by simp⟩, 0, ⟨?_, ?_⟩, ?_⟩⟩
  · rw [hfX, hfX_emp, add_zero]; ext k; fin_cases k <;> decide
  · intro c' _; rw [show hammingNorm (0 : Fin 9 → ZMod 2) = 0 by decide]; exact Nat.zero_le _
  · rw [hfX, hfX_emp, add_zero, add_zero]; exact rotatedSurfaceCode3LogicalX_notMem_xStabilizerCode
  · rw [hfZ, hfZ_emp, add_zero]; ext k; fin_cases k <;> decide
  · intro c' _; rw [show hammingNorm (0 : Fin 9 → ZMod 2) = 0 by decide]; exact Nat.zero_le _
  · rw [hfZ, hfZ_emp, add_zero, add_zero]; exact rotatedSurfaceCode3LogicalZ_notMem_zStabilizerCode

private lemma optXBit_propagateRotatedSC {k : ℕ} (g : RotatedSCRoundGate k)
    (o₁ o₂ : Option (CircuitGateFault g.kind)) : optXBit o₁ = optXBit o₂ →
    Option.elim o₁ 0 (fun f ↦ (propagateRotatedSCFault g f).1) =
      Option.elim o₂ 0 (fun f ↦ (propagateRotatedSCFault g f).1) ∧
    Option.elim o₁ 0 (fun f ↦ (propagateRotatedSCMeasFault g f).2) =
      Option.elim o₂ 0 (fun f ↦ (propagateRotatedSCMeasFault g f).2) := by
  intro h
  cases g <;> rcases o₁ with _ | ⟨f₁, hf₁⟩ <;> rcases o₂ with _ | ⟨f₂, hf₂⟩ <;>
    simp only [optXBit, Prod.mk.injEq,
      RotatedSCRoundGate.kind_xPlaqPrep, RotatedSCRoundGate.kind_xPlaqCnot,
      RotatedSCRoundGate.kind_xPlaqMeas, RotatedSCRoundGate.kind_xBdyPrep,
      RotatedSCRoundGate.kind_xBdyCnot, RotatedSCRoundGate.kind_xBdyMeas,
      RotatedSCRoundGate.kind_zPlaqPrep, RotatedSCRoundGate.kind_zPlaqCnot,
      RotatedSCRoundGate.kind_zPlaqMeas, RotatedSCRoundGate.kind_zBdyPrep,
      RotatedSCRoundGate.kind_zBdyCnot, RotatedSCRoundGate.kind_zBdyMeas] at h <;>
    dsimp only [Option.elim] <;>
    simp only [propagateRotatedSCFault_xPlaqPrep, propagateRotatedSCFault_xPlaqCnot,
      propagateRotatedSCFault_xBdyPrep, propagateRotatedSCFault_xBdyCnot,
      propagateRotatedSCFault_zPlaqPrep, propagateRotatedSCFault_zPlaqCnot,
      propagateRotatedSCFault_zBdyPrep, propagateRotatedSCFault_zBdyCnot,
      propagateRotatedSCMeasFault_xPlaqPrep, propagateRotatedSCMeasFault_xPlaqCnot,
      propagateRotatedSCMeasFault_xPlaqMeas, propagateRotatedSCMeasFault_xBdyPrep,
      propagateRotatedSCMeasFault_xBdyCnot, propagateRotatedSCMeasFault_xBdyMeas,
      propagateRotatedSCMeasFault_zPlaqPrep, propagateRotatedSCMeasFault_zPlaqCnot,
      propagateRotatedSCMeasFault_zPlaqMeas, propagateRotatedSCMeasFault_zBdyPrep,
      propagateRotatedSCMeasFault_zBdyCnot, propagateRotatedSCMeasFault_zBdyMeas] <;>
    constructor
  all_goals first
    | trivial
    | exact (propagateXCheckPrepGen_fst_eq (by simpa [SinglePauli.xBit] using h.symm)).symm.trans
        (propagateXCheckPrepGen_fst_I _)
    | exact (propagateXCheckPrepGen_fst_I _).symm.trans
        (propagateXCheckPrepGen_fst_eq (by simpa [SinglePauli.xBit] using h))
    | exact propagateXCheckPrepGen_fst_eq h
    | exact (propagateXCheckCnotGen_fst_eq (pq₁ := (.I, .I))
        (by simpa [SinglePauli.xBit] using h.1.symm)
        (by simpa [SinglePauli.xBit] using h.2.symm)).symm.trans (propagateXCheckCnotGen_fst_I _ _)
    | exact (propagateXCheckCnotGen_fst_I _ _).symm.trans
        (propagateXCheckCnotGen_fst_eq (pq₁ := (.I, .I))
          (by simpa [SinglePauli.xBit] using h.1)
          (by simpa [SinglePauli.xBit] using h.2))
    | exact propagateXCheckCnotGen_fst_eq h.1 h.2
    | exact (propagateZCheckCnotGen_fst_eq (pq₁ := (.I, .I))
        (by simpa [SinglePauli.xBit] using h.1.symm)).symm.trans (propagateZCheckCnotGen_fst_I _ _)
    | exact (propagateZCheckCnotGen_fst_I _ _).symm.trans
        (propagateZCheckCnotGen_fst_eq (pq₁ := (.I, .I))
          (by simpa [SinglePauli.xBit] using h.1))
    | exact propagateZCheckCnotGen_fst_eq h.1
    | exact zero_eq_pi_single_of _ h
    | exact pi_single_eq_zero_of _ h
    | exact pi_single_congr_val _ h
    | exact zero_eq_pi_single_of _ h.2
    | exact pi_single_eq_zero_of _ h.2
    | exact pi_single_congr_val _ h.2

private lemma optZBit_propagateRotatedSC {k : ℕ} (g : RotatedSCRoundGate k)
    (o₁ o₂ : Option (CircuitGateFault g.kind)) : optZBit o₁ = optZBit o₂ →
    Option.elim o₁ 0 (fun f ↦ (propagateRotatedSCFault g f).2) =
      Option.elim o₂ 0 (fun f ↦ (propagateRotatedSCFault g f).2) ∧
    Option.elim o₁ 0 (fun f ↦ (propagateRotatedSCMeasFault g f).1) =
      Option.elim o₂ 0 (fun f ↦ (propagateRotatedSCMeasFault g f).1) := by
  intro h
  cases g <;> rcases o₁ with _ | ⟨f₁, hf₁⟩ <;> rcases o₂ with _ | ⟨f₂, hf₂⟩ <;>
    simp only [optZBit, Prod.mk.injEq,
      RotatedSCRoundGate.kind_xPlaqPrep, RotatedSCRoundGate.kind_xPlaqCnot,
      RotatedSCRoundGate.kind_xPlaqMeas, RotatedSCRoundGate.kind_xBdyPrep,
      RotatedSCRoundGate.kind_xBdyCnot, RotatedSCRoundGate.kind_xBdyMeas,
      RotatedSCRoundGate.kind_zPlaqPrep, RotatedSCRoundGate.kind_zPlaqCnot,
      RotatedSCRoundGate.kind_zPlaqMeas, RotatedSCRoundGate.kind_zBdyPrep,
      RotatedSCRoundGate.kind_zBdyCnot, RotatedSCRoundGate.kind_zBdyMeas] at h <;>
    dsimp only [Option.elim] <;>
    simp only [propagateRotatedSCFault_xPlaqPrep, propagateRotatedSCFault_xPlaqCnot,
      propagateRotatedSCFault_xBdyPrep, propagateRotatedSCFault_xBdyCnot,
      propagateRotatedSCFault_zPlaqPrep, propagateRotatedSCFault_zPlaqCnot,
      propagateRotatedSCFault_zBdyPrep, propagateRotatedSCFault_zBdyCnot,
      propagateRotatedSCMeasFault_xPlaqPrep, propagateRotatedSCMeasFault_xPlaqCnot,
      propagateRotatedSCMeasFault_xPlaqMeas, propagateRotatedSCMeasFault_xBdyPrep,
      propagateRotatedSCMeasFault_xBdyCnot, propagateRotatedSCMeasFault_xBdyMeas,
      propagateRotatedSCMeasFault_zPlaqPrep, propagateRotatedSCMeasFault_zPlaqCnot,
      propagateRotatedSCMeasFault_zPlaqMeas, propagateRotatedSCMeasFault_zBdyPrep,
      propagateRotatedSCMeasFault_zBdyCnot, propagateRotatedSCMeasFault_zBdyMeas] <;>
    constructor
  all_goals first
    | trivial
    | exact (propagateZCheckPrepGen_snd_eq (by simpa [SinglePauli.zBit] using h.symm)).symm.trans
        (propagateZCheckPrepGen_snd_I _)
    | exact (propagateZCheckPrepGen_snd_I _).symm.trans
        (propagateZCheckPrepGen_snd_eq (by simpa [SinglePauli.zBit] using h))
    | exact propagateZCheckPrepGen_snd_eq h
    | exact (propagateXCheckCnotGen_snd_eq (pq₁ := (.I, .I))
        (by simpa [SinglePauli.zBit] using h.2.symm)).symm.trans (propagateXCheckCnotGen_snd_I _ _)
    | exact (propagateXCheckCnotGen_snd_I _ _).symm.trans
        (propagateXCheckCnotGen_snd_eq (pq₁ := (.I, .I))
          (by simpa [SinglePauli.zBit] using h.2))
    | exact propagateXCheckCnotGen_snd_eq h.2
    | exact (propagateZCheckCnotGen_snd_eq (pq₁ := (.I, .I))
        (by simpa [SinglePauli.zBit] using h.1.symm)
        (by simpa [SinglePauli.zBit] using h.2.symm)).symm.trans (propagateZCheckCnotGen_snd_I _ _)
    | exact (propagateZCheckCnotGen_snd_I _ _).symm.trans
        (propagateZCheckCnotGen_snd_eq (pq₁ := (.I, .I))
          (by simpa [SinglePauli.zBit] using h.1)
          (by simpa [SinglePauli.zBit] using h.2))
    | exact propagateZCheckCnotGen_snd_eq h.1 h.2
    | exact zero_eq_pi_single_of _ h
    | exact pi_single_eq_zero_of _ h
    | exact pi_single_congr_val _ h
    | exact zero_eq_pi_single_of _ h.1
    | exact pi_single_eq_zero_of _ h.1
    | exact pi_single_congr_val _ h.1

theorem rotatedSCSpacetimeCausesXFailure_iff_of_optXBit {k : ℕ}
    (A B : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (h : ∀ rg, optXBit (circuitEventToOption A rg) = optXBit (circuitEventToOption B rg)) :
    rotatedSCSpacetimeCausesXFailure k A ↔ rotatedSCSpacetimeCausesXFailure k B := by
  have hrData : ∀ r, roundDataXK A r = roundDataXK B r := fun r ↦ by
    rw [roundDataXK_def, roundDataXK_def,
      sum_pairs_filter_round_eq_sum_option A r (fun rg f ↦ (propagateRotatedSCFault rg.2 f).1),
      sum_pairs_filter_round_eq_sum_option B r (fun rg f ↦ (propagateRotatedSCFault rg.2 f).1)]
    exact Finset.sum_congr rfl fun g _ ↦ by
      dsimp only; exact (optXBit_propagateRotatedSC g _ _ (h (r, g))).1
  have hrMeas : ∀ r, roundMeasZK A r = roundMeasZK B r := fun r ↦ by
    rw [roundMeasZK_def, roundMeasZK_def,
      sum_pairs_filter_round_eq_sum_option A r
        (fun rg f ↦ (propagateRotatedSCMeasFault rg.2 f).2),
      sum_pairs_filter_round_eq_sum_option B r
        (fun rg f ↦ (propagateRotatedSCMeasFault rg.2 f).2)]
    exact Finset.sum_congr rfl fun g _ ↦ by
      dsimp only; exact (optXBit_propagateRotatedSC g _ _ (h (r, g))).2
  have hsyn : spacetimeXSyndromeK A = spacetimeXSyndromeK B := by
    funext r; simp only [spacetimeXSyndromeK_def, cumDataXK_def, hrData, hrMeas]
  have hf : firstDRoundsDataXK A = firstDRoundsDataXK B := by
    simp only [firstDRoundsDataXK_def, hrData]
  simp only [rotatedSCSpacetimeCausesXFailure_def, IsMinWeightSpacetimeXCorrectionK_def, hsyn, hf]

theorem rotatedSCSpacetimeCausesZFailure_iff_of_optZBit {k : ℕ}
    (A B : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (h : ∀ rg, optZBit (circuitEventToOption A rg) = optZBit (circuitEventToOption B rg)) :
    rotatedSCSpacetimeCausesZFailure k A ↔ rotatedSCSpacetimeCausesZFailure k B := by
  have hrData : ∀ r, roundDataZK A r = roundDataZK B r := fun r ↦ by
    rw [roundDataZK_def, roundDataZK_def,
      sum_pairs_filter_round_eq_sum_option A r (fun rg f ↦ (propagateRotatedSCFault rg.2 f).2),
      sum_pairs_filter_round_eq_sum_option B r (fun rg f ↦ (propagateRotatedSCFault rg.2 f).2)]
    exact Finset.sum_congr rfl fun g _ ↦ by
      dsimp only; exact (optZBit_propagateRotatedSC g _ _ (h (r, g))).1
  have hrMeas : ∀ r, roundMeasXK A r = roundMeasXK B r := fun r ↦ by
    rw [roundMeasXK_def, roundMeasXK_def,
      sum_pairs_filter_round_eq_sum_option A r
        (fun rg f ↦ (propagateRotatedSCMeasFault rg.2 f).1),
      sum_pairs_filter_round_eq_sum_option B r
        (fun rg f ↦ (propagateRotatedSCMeasFault rg.2 f).1)]
    exact Finset.sum_congr rfl fun g _ ↦ by
      dsimp only; exact (optZBit_propagateRotatedSC g _ _ (h (r, g))).2
  have hsyn : spacetimeZSyndromeK A = spacetimeZSyndromeK B := by
    funext r; simp only [spacetimeZSyndromeK_def, cumDataZK_def, hrData, hrMeas]
  have hf : firstDRoundsDataZK A = firstDRoundsDataZK B := by
    simp only [firstDRoundsDataZK_def, hrData]
  simp only [rotatedSCSpacetimeCausesZFailure_def, IsMinWeightSpacetimeZCorrectionK_def, hsyn, hf]

end SectorInvariance

attribute [nolint defsWithUnderscore]
  failureEvents singlePauliOfXZ GateXZBit optXBit optZBit mkGateOption
  rotatedSC3CausesXFailure rotatedSC3CausesZFailure

end Papers.arxiv_2509_13678
