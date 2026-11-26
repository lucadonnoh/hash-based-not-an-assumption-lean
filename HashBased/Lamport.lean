/-
# Lamport signatures and the `1 / (2L)` reduction to one-wayness

This file formalizes the article's section "Lamport signatures":

* the scheme (`keyGen`, `sign`, `verify`) for `L`-bit messages over any `f : α → β`,
  and its correctness (`lamport_correct`);
* the one-time chosen-message unforgeability game (`forgerWins`, `advLamport`);
* the explicit black-box inverter `lamportInverter` that plants its challenge `y*` in a
  uniformly random public-key slot;
* the exact bound `Adv_Lamport(F) ≤ 2L · Adv_OWF(lamportInverter F)`
  (`lamport_reduction`), for every forger `F` with any finite space of random coins.
-/
import HashBased.OneWay

set_option autoImplicit false

namespace HashBased

namespace Lamport

/-! ## The scheme -/

/-- A secret key: for each bit position `i`, the pair of secrets `(x_i[0], x_i[1])`. -/
abbrev SK (α : Type) (L : Nat) := Fin L → α × α

/-- A public key: for each bit position `i`, the pair of hashes `(f(x_i[0]), f(x_i[1]))`.
The `2L` entries are the article's **slots**, indexed by `(i, b)`. -/
abbrev PK (β : Type) (L : Nat) := Fin L → β × β

/-- An `L`-bit message. -/
abbrev Msg (L : Nat) := Fin L → Bool

/-- A signature: one revealed secret per bit position. -/
abbrev Sig (α : Type) (L : Nat) := Fin L → α

/-- Entry `b` of a pair, so that `sel (sk i) b` is the article's `x_i[b]`. -/
def sel {γ : Type} (p : γ × γ) (b : Bool) : γ := if b then p.2 else p.1

/-- Overwrite slot `(i, b)` of a table of pairs with the value `v`. -/
def setSlot {γ : Type} {L : Nat} (t : Fin L → γ × γ) (i : Fin L) (b : Bool) (v : γ) :
    Fin L → γ × γ :=
  fun i' => if i' = i then (if b then ((t i').1, v) else (v, (t i').2)) else t i'

section Scheme
variable {α β : Type} {L : Nat}

/-- `KeyGen`: the public key of a secret key.  (The randomness of `KeyGen` is the uniform
choice of `sk : SK α L`, which is the sample space of the security game below.) -/
def keyGen (f : α → β) (sk : SK α L) : PK β L := fun i => (f (sk i).1, f (sk i).2)

/-- `Sign`: for each position `i`, reveal `x_i[m_i]`. -/
def sign (sk : SK α L) (m : Msg L) : Sig α L := fun i => sel (sk i) (m i)

/-- `Verify`: hash each revealed value and compare it with slot `(i, m_i)`. -/
def verify [DecidableEq β] (f : α → β) (pk : PK β L) (m : Msg L) (σ : Sig α L) : Bool :=
  decide (∀ i, f (σ i) = sel (pk i) (m i))

theorem sel_keyGen (f : α → β) (sk : SK α L) (i : Fin L) (b : Bool) :
    sel (keyGen f sk i) b = f (sel (sk i) b) := by
  cases b <;> rfl

/-- **Correctness of Lamport signatures.** -/
theorem lamport_correct [DecidableEq β] (f : α → β) (sk : SK α L) (m : Msg L) :
    verify f (keyGen f sk) m (sign sk m) = true := by
  simp [verify, sign, sel_keyGen]

end Scheme

/-! ## A Lamport key can only sign once -/

section TwoTime
variable {α β : Type} {L : Nat}

/-- Mix and match: take entry `i` from `b` and every other entry from `a`. -/
def mixAt {γ : Type} (i : Fin L) (a b : Fin L → γ) : Fin L → γ :=
  fun l => if l = i then b l else a l

/-- **A Lamport key can only sign once.**  From signatures on two messages `m₁`, `m₂` that
differ in (at least) two bit positions `i ≠ j`, anyone can mix and match a valid signature
on a third message, different from both, without inverting anything. -/
theorem lamport_two_time_forgery [DecidableEq β] (f : α → β) (sk : SK α L) (m₁ m₂ : Msg L)
    (i j : Fin L) (hij : i ≠ j) (hi : m₁ i ≠ m₂ i) (hj : m₁ j ≠ m₂ j) :
    mixAt i m₁ m₂ ≠ m₁ ∧ mixAt i m₁ m₂ ≠ m₂ ∧
      verify f (keyGen f sk) (mixAt i m₁ m₂) (mixAt i (sign sk m₁) (sign sk m₂)) = true := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have h' := congrFun h i
    simp only [mixAt, ↓reduceIte] at h'
    exact hi h'.symm
  · have h' := congrFun h j
    simp only [mixAt, hij.symm, ↓reduceIte] at h'
    exact hj h'
  · refine decide_eq_true (fun l => ?_)
    by_cases hl : l = i <;> simp [mixAt, hl, sign, sel_keyGen]

end TwoTime

/-! ## Slot bookkeeping -/

section Slots
variable {γ δ : Type} {L : Nat}

theorem sel_setSlot_same (t : Fin L → γ × γ) (i : Fin L) (b : Bool) (v : γ) :
    sel (setSlot t i b v i) b = v := by
  cases b <;> simp [sel, setSlot]

theorem sel_setSlot_of_ne (t : Fin L → γ × γ) (i : Fin L) (b : Bool) (v : γ)
    (i' : Fin L) (b' : Bool) (h : i' ≠ i ∨ b' ≠ b) :
    sel (setSlot t i b v i') b' = sel (t i') b' := by
  by_cases hi : i' = i
  · subst hi
    have hb : b' ≠ b := by
      rcases h with h | h
      · exact absurd rfl h
      · exact h
    cases b <;> cases b' <;> simp_all [sel, setSlot]
  · simp [setSlot, hi]

theorem setSlot_setSlot (t : Fin L → γ × γ) (i : Fin L) (b : Bool) (v v' : γ) :
    setSlot (setSlot t i b v) i b v' = setSlot t i b v' := by
  funext i'
  by_cases hi : i' = i <;> cases b <;> simp [setSlot, hi]

theorem setSlot_sel_self (t : Fin L → γ × γ) (i : Fin L) (b : Bool) :
    setSlot t i b (sel (t i) b) = t := by
  funext i'
  by_cases hi : i' = i
  · subst hi
    cases b <;> simp [setSlot, sel]
  · simp [setSlot, hi]

theorem keyGen_setSlot (f : γ → δ) (sk : SK γ L) (i : Fin L) (b : Bool) (x : γ) :
    keyGen f (setSlot sk i b x) = setSlot (keyGen f sk) i b (f x) := by
  funext i'
  by_cases hi : i' = i <;> cases b <;> simp [keyGen, setSlot, hi]

/-- Signing `m` never touches slot `(i, b)` when `m i ≠ b`. -/
theorem sign_setSlot (sk : SK γ L) (i : Fin L) (b : Bool) (x : γ) (m : Msg L) (h : m i ≠ b) :
    sign (setSlot sk i b x) m = sign sk m := by
  funext i'
  by_cases hi : i' = i
  · subst hi
    exact sel_setSlot_of_ne sk i' b x i' (m i') (Or.inr h)
  · exact sel_setSlot_of_ne sk i b x i' (m i') (Or.inl hi)

end Slots

/-! ## One-time unforgeability under chosen-message attack -/

/-- A forger with random coins in `R`.  It first sees the public key and chooses the
message `m` to be signed (`query`); then it sees the signature on `m` and outputs a
forgery `(m*, σ*)` (`forge`).  Both stages receive the same coins and the public key, so
the second stage can recompute any state of the first stage.  Deterministic forgers are
the special case `R = Unit`. -/
structure Forger (R α β : Type) (L : Nat) where
  /-- Stage 1: choose the message to be signed. -/
  query : R → PK β L → Msg L
  /-- Stage 2: given the signature on the queried message, output a forgery. -/
  forge : R → PK β L → Sig α L → Msg L × Sig α L

section Game
variable {R α β : Type} {L : Nat}

/-- The message the forger asks to be signed in the real game with key `sk`. -/
def queryOf (f : α → β) (F : Forger R α β L) (r : R) (sk : SK α L) : Msg L :=
  F.query r (keyGen f sk)

/-- The forgery `(m*, σ*)` the forger outputs in the real game with key `sk`. -/
def forgeryOf (f : α → β) (F : Forger R α β L) (r : R) (sk : SK α L) : Msg L × Sig α L :=
  F.forge r (keyGen f sk) (sign sk (queryOf f F r sk))

variable [DecidableEq β]

/-- The forger wins: `m* ≠ m` and `Verify(pk, m*, σ*)` accepts. -/
def forgerWins (f : α → β) (F : Forger R α β L) (r : R) (sk : SK α L) : Prop :=
  (forgeryOf f F r sk).1 ≠ queryOf f F r sk ∧
    verify f (keyGen f sk) (forgeryOf f F r sk).1 (forgeryOf f F r sk).2 = true

instance (f : α → β) (F : Forger R α β L) (r : R) (sk : SK α L) :
    Decidable (forgerWins f F r sk) := by
  unfold forgerWins; infer_instance

variable [FinEnum R] [FinEnum α]

/-- Number of sample points (coins `r`, key `sk`) on which the forger wins. -/
def lamportWins (f : α → β) (F : Forger R α β L) : Nat :=
  count (fun s : R × SK α L => forgerWins f F s.1 s.2)

/-- The forger's exact winning probability `Adv_Lamport(F)` over uniformly random coins
and a uniformly random key. -/
def advLamport (f : α → β) (F : Forger R α β L) : Rat :=
  prob (fun s : R × SK α L => forgerWins f F s.1 s.2)

end Game

/-! ## The reduction -/

section Reduction
variable {R α β : Type} {L : Nat}

/-- The first bit position where two messages differ, if any. -/
def firstDiff (m' m : Msg L) : Option (Fin L) :=
  (List.finRange L).find? (fun j => m' j != m j)

theorem firstDiff_some {m' m : Msg L} {j : Fin L} (h : firstDiff m' m = some j) :
    m' j ≠ m j := by
  simpa using List.find?_some h

/-- `firstDiff` really returns the *first* differing position: the messages agree on all
earlier bits. -/
theorem firstDiff_first {m' m : Msg L} {j : Fin L} (h : firstDiff m' m = some j)
    (j' : Fin L) (hlt : j' < j) : m' j' = m j' := by
  obtain ⟨_, as, bs, hl, has⟩ := List.find?_eq_some_iff_append.mp h
  have hsorted := List.pairwise_lt_finRange L
  rw [hl, List.pairwise_append] at hsorted
  have hmem : j' ∈ as ++ j :: bs := hl ▸ List.mem_finRange j'
  rcases List.mem_append.mp hmem with hin | hin
  · simpa using has j' hin
  · exfalso
    rcases List.mem_cons.mp hin with heq | hin'
    · exact absurd (heq ▸ hlt) (Fin.lt_irrefl _)
    · exact absurd (Fin.lt_trans hlt ((List.pairwise_cons.mp hsorted.2.1).1 j' hin'))
        (Fin.lt_irrefl _)

theorem firstDiff_of_ne {m' m : Msg L} (h : m' ≠ m) : ∃ j, firstDiff m' m = some j := by
  cases hfd : firstDiff m' m with
  | some j => exact ⟨j, rfl⟩
  | none =>
    exfalso
    apply h
    funext j
    have := List.find?_eq_none.mp hfd j (List.mem_finRange j)
    simpa using this

/-- **The inverter of the article**, as an explicit black-box wrapper around a forger.

Its coins are the forger's coins `r`, a uniformly random slot `(i, b)`, and a table `sk`
of honest secrets.  On input the challenge `y`:

1. it plants `y` in slot `(i, b)` of the public key; all other slots are hashes of the
   honest secrets (the table entry at slot `(i, b)` itself is never read, see
   `lamportInverter_ignores_planted_secret`, so the inverter really uses `2L - 1` honest
   secrets);
2. it hands `pk` to the forger and receives the message `m` to be signed;
3. if `m` uses the planted slot (`m i = b`), it gives up, outputting some known secret;
4. otherwise it signs `m` honestly, receives the forgery `(m*, σ*)`, finds the first bit
   `j` where `m*` differs from `m`, and outputs `σ*`'s component at position `j`. -/
def lamportInverter (f : α → β) (F : Forger R α β L) :
    R × (Fin L × Bool) × SK α L → β → α :=
  fun coins y =>
    let r := coins.1
    let i := coins.2.1.1
    let b := coins.2.1.2
    let sk := coins.2.2
    let pk := setSlot (keyGen f sk) i b y
    let m := F.query r pk
    if m i = b then sel (sk i) (!b)
    else
      let out := F.forge r pk (sign sk m)
      match firstDiff out.1 m with
      | some j => out.2 j
      | none => sel (sk i) (!b)

/-- The inverter never reads the table entry at the planted slot: its output does not
depend on that entry.  So it uses exactly `2L - 1` honest secrets. -/
theorem lamportInverter_ignores_planted_secret (f : α → β) (F : Forger R α β L)
    (r : R) (i : Fin L) (b : Bool) (sk : SK α L) (x : α) (y : β) :
    lamportInverter f F (r, (i, b), setSlot sk i b x) y =
      lamportInverter f F (r, (i, b), sk) y := by
  have hjunk : sel (setSlot sk i b x i) (!b) = sel (sk i) (!b) :=
    sel_setSlot_of_ne sk i b x i (!b) (Or.inr (by cases b <;> simp))
  simp only [lamportInverter, keyGen_setSlot, setSlot_setSlot, hjunk]
  split
  · rfl
  · rename_i hm
    rw [sign_setSlot sk i b x _ hm]

variable [DecidableEq β]

/-- **Core of the reduction.**  Take any real game `(r, sk)` that the forger wins, let `j`
be the first bit where the forgery `m*` differs from the queried `m`, and let
`b = m*_j`.  Then the inverter wins the one-wayness game whenever its planted slot is
`(j, b)`, its challenge preimage is the real secret `x_j[b]`, and its honest secrets are
the real ones (`xd` is the arbitrary, never-read table entry at the planted slot). -/
theorem lamportInverter_wins (f : α → β) (F : Forger R α β L) (r : R) (sk : SK α L)
    (xd : α) (hwin : forgerWins f F r sk) :
    ∃ j : Fin L, ∃ b : Bool,
      owfWin f (lamportInverter f F) ((r, (j, b), setSlot sk j b xd), sel (sk j) b) := by
  obtain ⟨hne, hver⟩ := hwin
  obtain ⟨j, hj⟩ := firstDiff_of_ne hne
  have hjne : (forgeryOf f F r sk).1 j ≠ queryOf f F r sk j := firstDiff_some hj
  refine ⟨j, (forgeryOf f F r sk).1 j, ?_⟩
  -- the simulated public key is the real public key
  have hpk : setSlot (keyGen f (setSlot sk j ((forgeryOf f F r sk).1 j) xd)) j
      ((forgeryOf f F r sk).1 j) (f (sel (sk j) ((forgeryOf f F r sk).1 j))) = keyGen f sk := by
    rw [keyGen_setSlot, setSlot_setSlot, ← sel_keyGen f sk j, setSlot_sel_self]
  -- the forgery verifies, so its `j`-th component is a preimage of slot `(j, m*_j)`
  have hverj : f ((forgeryOf f F r sk).2 j) = f (sel (sk j) ((forgeryOf f F r sk).1 j)) := by
    have h := of_decide_eq_true hver j
    rwa [sel_keyGen] at h
  have hq : F.query r (keyGen f sk) = queryOf f F r sk := rfl
  have hne' : ¬ queryOf f F r sk j = (forgeryOf f F r sk).1 j := fun h => hjne h.symm
  have hf : F.forge r (keyGen f sk) (sign sk (queryOf f F r sk)) = forgeryOf f F r sk := rfl
  show f (lamportInverter f F (r, (j, (forgeryOf f F r sk).1 j),
      setSlot sk j ((forgeryOf f F r sk).1 j) xd) (f (sel (sk j) ((forgeryOf f F r sk).1 j)))) =
    f (sel (sk j) ((forgeryOf f F r sk).1 j))
  simp only [lamportInverter, hpk, hq, hne', ↓reduceIte, sign_setSlot sk j _ xd _ hne', hf, hj]
  exact hverj

variable [FinEnum R] [FinEnum α]

/-- **The reduction as exact counting.**  The map
`((r, (i, b), sk'), x) ↦ ((r, sk'[(i, b) := x]), sk'[(i, b)])` sends the inverter's sample
space onto (real game) × `α`, and every real game won by the forger has a preimage that
the inverter wins.  Hence
`#{forger wins} · |α| ≤ #{inverter wins}`. -/
theorem lamport_reduction_count (f : α → β) (F : Forger R α β L) :
    lamportWins f F * card α ≤ owfWins f (lamportInverter f F) := by
  unfold lamportWins owfWins
  rw [← count_fst (β := α)]
  apply count_le_of_surj
    (fun s : (R × (Fin L × Bool) × SK α L) × α =>
      ((s.1.1, setSlot s.1.2.2 s.1.2.1.1 s.1.2.1.2 s.2), sel (s.1.2.2 s.1.2.1.1) s.1.2.1.2))
  rintro ⟨⟨r, sk⟩, xd⟩ hwin
  obtain ⟨j, b, hj⟩ := lamportInverter_wins f F r sk xd hwin
  refine ⟨((r, (j, b), setSlot sk j b xd), sel (sk j) b), hj, ?_⟩
  simp only [setSlot_setSlot, setSlot_sel_self, sel_setSlot_same]

/-- With no bit positions there are no two distinct messages, so no forger ever wins. -/
theorem lamportWins_eq_zero_of_L_eq_zero (f : α → β) (F : Forger R α β 0) :
    lamportWins f F = 0 :=
  count_eq_zero (fun _ h => h.1 (funext fun i => i.elim0))

/-- **Lamport signatures are one-time unforgeable if `f` is one-way** (exact form):
for every forger `F`,

  `Adv_Lamport(F) ≤ 2L · Adv_OWF(lamportInverter F)`.

Equivalently, the inverter breaks one-wayness with probability at least `p / (2L)` when
the forger wins with probability `p`. -/
theorem lamport_reduction (f : α → β) (F : Forger R α β L) :
    advLamport f F ≤ 2 * (L : Rat) * advOWF f (lamportInverter f F) := by
  have hcount := lamport_reduction_count f F
  have hcast : (2 : Rat) * (L : Rat) = ((2 * L : Nat) : Rat) := by
    simp [Rat.natCast_mul]
  rw [hcast]
  show (lamportWins f F : Rat) / (card (R × SK α L) : Rat) ≤
    ((2 * L : Nat) : Rat) * ((owfWins f (lamportInverter f F) : Rat) /
      (card ((R × (Fin L × Bool) × SK α L) × α) : Rat))
  have hd : card ((R × (Fin L × Bool) × SK α L) × α) =
      card R * (L * 2 * card (SK α L)) * card α := by
    simp only [card_prod, card_fin, card_bool]
  apply ratio_le_mul_ratio
  · exact count_le_card _
  · -- if the forger ever wins, all the sample spaces are non-empty
    intro hpos
    obtain ⟨⟨r, sk⟩, hw⟩ := exists_of_count_pos hpos
    have hL : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · subst h0
        exact absurd (funext fun i => i.elim0) hw.1
      · exact h0
    have x : α := (sk ⟨0, hL⟩).1
    exact card_pos_of (((r, ((⟨0, hL⟩ : Fin L), true), sk), x) :
      (R × (Fin L × Bool) × SK α L) × α)
  · rw [hd, card_prod]
    calc lamportWins f F * (card R * (L * 2 * card (SK α L)) * card α)
        = 2 * L * (card R * card (SK α L)) * (lamportWins f F * card α) := by ac_rfl
      _ ≤ 2 * L * (card R * card (SK α L)) * owfWins f (lamportInverter f F) :=
          Nat.mul_le_mul_left _ hcount
      _ = 2 * L * owfWins f (lamportInverter f F) * (card R * card (SK α L)) := by ac_rfl

end Reduction

end Lamport

end HashBased
