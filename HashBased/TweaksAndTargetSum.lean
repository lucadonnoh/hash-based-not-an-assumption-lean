/-
# Tweaks and target-sum encodings

This file formalizes the article's subsection "Tweaks and target-sum encodings":

> Tweaks let proofs drop full collision resistance in favor of tweaked second-preimage
> resistance, yet tweaks fed in as hash inputs, as in SPHINCS+ and the lean specs, still
> fall to the same 2-tag shortcut, though random XOR bitmasks, as in RFC 8391, scramble the
> tag.  Target-sum encoding turns the single-shot forgery into a search, yet free backward
> steps still sharply degrade security.

**Part 1, tweaks fed in as hash inputs** (`TweakedWinternitz`, `TweakedCounterexample`).
A tweakable hash is a function `Th : τ → X → X`; step `s` of a chain applies `Th (t s)`
(`tweakedIter`).  The counterexample is

  `fTweaked tw (tag, x) = (STEP2, x)`                    if `tag = STEP1`
  `fTweaked tw (tag, x) = (STEP1, H (tw, (tag, x)))`     if `tag ≠ STEP1`

for *any* base hash `H` that takes the tweak as an input.

* `fTweaked_collision_resistant`, `fTweaked_second_preimage_resistant`,
  `fTweaked_tweaked_second_preimage_resistant`, `fTweaked_one_way`,
  `fTweaked_tweaked_one_way`: for every tweak, and for a uniformly random tweak,
  `fTweaked` is as collision-resistant, second-preimage resistant and one-way as `H`.
* `tweaked_winternitz_over_fTweaked_forgeable`: for *every* tweak schedule and every
  `w ≥ 3`, an explicit one-query forger wins with probability at least `1 - 1 / T`.

**Part 2, random XOR bitmasks** (`Bitmask`).  Tags are `n`-bit strings (`T = 2 ^ n`) and
every chain step is `v ↦ f (v ⊕ bm)` for a bitmask `bm`.

* `mask_hits_shortcut_iff`: at step 1 the masked value lies in the shortcut lane iff the
  tag half of the bitmask is all-zero.
* `bitmask_scrambles_tag`: over a uniformly random bitmask this has probability *exactly*
  `1 / 2 ^ n`, against exactly `1 - 1 / T` without bitmasks (`unmasked_hits_shortcut`).

**Part 3, target-sum encodings** (`TargetSum`).  There are no checksum chains; a codeword
is a digit vector whose digits sum to a fixed target `S`.

* `targetSum_lemma`: two distinct codewords each have a digit below the other's, so
  hashing forward alone reaches no second codeword (`forward_reachable_count`).
* `targetSum_forgery_verifies`: with the 2-tag shortcut, an explicit signature transformer
  forges *every* codeword that is reachable by hashing forward and stepping `2 → 1`.
* `shortcut_reachable_count`: `p` disjoint pairs of chains give at least `2 ^ p` such
  codewords (`3 ^ p` if both chains of every pair sit at digit `2` and `w ≥ 4`).
* `search_forward_only`, `search_with_shortcut`, `search_forgery_probability`: of the `N`
  codewords, a uniformly random one can be signed with probability exactly `1 / N` by
  hashing forward (only the signed codeword itself, so a *new* codeword with probability
  `0`), and with probability at least `2 ^ p / N` with the shortcut (a new codeword, with
  a signature that `Verify` accepts, with probability at least `(2 ^ p - 1) / N`).

The file starts with a few generic counting facts in the style of `Counting.lean`
(counting fibre by fibre, finite subtypes, sums of indicators).
-/
import HashBased.Counterexample

set_option autoImplicit false

namespace HashBased

open FinEnum (elems)

/-! ## Counting toolbox: additions

A few more generic facts in the style of `Counting.lean`: counting in a product fibre by
fibre, the finite type of all elements satisfying a predicate, tuples all of whose entries
satisfy a predicate, sums of indicators, and exact ratios. -/

section CountingAdditions

/-- Counting over a list of pairs, fibre by fibre. -/
theorem countP_flatMap_map_fiber {α β γ : Type} (mk : α → β → γ) (R : γ → Bool)
    (l : List α) (l' : List β) (c : Nat) (h : ∀ a, l'.countP (fun b => R (mk a b)) = c) :
    (l.flatMap fun a => l'.map (mk a)).countP R = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : List.countP (R ∘ mk a) l' = c := h a
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_map, ha, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-- **Fibrewise counting in a product.**  If for every `a` exactly `c` values of `b`
satisfy `p (a, b)`, then exactly `|α| · c` pairs satisfy `p`: the second coordinate may be
counted *after* fixing the first. -/
theorem count_fiber {α β : Type} [FinEnum α] [FinEnum β] (p : α × β → Prop) [DecidablePred p]
    (c : Nat) (h : ∀ a, count (fun b : β => p (a, b)) = c) : count p = card α * c :=
  countP_flatMap_map_fiber Prod.mk _ _ _ c h

/-! ### Subtypes -/

section Subtype
variable {α : Type} [FinEnum α] (p : α → Prop) [DecidablePred p]

/-- The elements of a finite type that satisfy a decidable predicate form a finite type:
keep the listed elements that satisfy it. -/
instance instFinEnumSubtype : FinEnum {a : α // p a} where
  elems := (elems (α := α)).filterMap (fun a => if h : p a then some ⟨a, h⟩ else none)
  nodup := by
    refine List.Pairwise.filterMap _ ?_ (FinEnum.nodup (α := α))
    intro a a' hne b hb b' hb' hbb
    by_cases h : p a <;> by_cases h' : p a' <;> simp [h, h'] at hb hb'
    subst hb hb'
    exact hne (congrArg Subtype.val hbb)
  complete := fun ⟨a, ha⟩ => List.mem_filterMap.mpr ⟨a, FinEnum.complete a, by simp [ha]⟩

/-- Counting inside a subtype is counting with the extra condition. -/
theorem count_subtype (q : α → Prop) [DecidablePred q] :
    count (fun x : {a : α // p a} => q x.1) = count (fun a : α => p a ∧ q a) := by
  show ((elems (α := α)).filterMap _).countP _ = (elems (α := α)).countP _
  generalize (elems (α := α)) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hp : p a <;> by_cases hq : q a <;>
      simp [hp, hq] at ih ⊢ <;> exact ih

/-- The subtype `{a // p a}` has `count p` elements. -/
theorem card_subtype : card {a : α // p a} = count p := by
  rw [← count_true (α := {a : α // p a})]
  have h := count_subtype p (fun _ => True)
  rw [h]
  exact count_congr (fun _ => by simp)

end Subtype

/-! ### Tuples -/

/-- Number of tuples all of whose entries satisfy `p`. -/
theorem count_tuple_all {α : Type} [FinEnum α] (p : α → Prop) [DecidablePred p] :
    ∀ n : Nat, count (fun g : Fin n → α => ∀ i, p (g i)) = count p ^ n
  | 0 => by
    rw [Nat.pow_zero, ← card_tuple_zero (α := α), ← count_true (α := Fin 0 → α)]
    exact count_congr (fun _ => ⟨fun _ => trivial, fun _ i => i.elim0⟩)
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm, ← count_tuple_all p n,
      ← count_tuple_succ p (fun g : Fin n → α => ∀ i, p (g i))]
    exact count_congr (fun g => ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun h i => by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact h.1
      · exact h.2 j⟩)

/-! ### Finite sums -/

theorem finSum_add : ∀ {n : Nat} (g h : Fin n → Nat),
    finSum n (fun i => g i + h i) = finSum n g + finSum n h
  | 0, _, _ => by simp [finSum_zero]
  | n + 1, g, h => by
    rw [finSum_succ, finSum_succ, finSum_succ, finSum_add (fun i => g i.succ) (fun i => h i.succ)]
    omega

/-- A sum with a single non-zero term. -/
theorem finSum_single : ∀ {n : Nat} (j : Fin n) (x : Nat),
    finSum n (fun i => if i = j then x else 0) = x
  | 0, j, _ => j.elim0
  | n + 1, j, x => by
    rw [finSum_succ]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rw [finSum_eq_zero (fun i => ite_eq_right (Fin.succ_ne_zero i))]
      simp
    · have h := finSum_single j' x
      simp only [Fin.succ_inj] at h ⊢
      rw [h, ite_eq_right (Fin.succ_ne_zero j').symm]
      omega

/-- **Counting the active entries of a one-to-one selection.**  If `a : Fin p → Fin k` is
one-to-one, then the number of positions `i` hit by an active `r` (`act r = true`) is the
number of active `r`. -/
theorem finSum_image_indicator : ∀ {p k : Nat} (a : Fin p → Fin k),
    (∀ r s, a r = a s → r = s) → ∀ act : Fin p → Bool,
    finSum k (fun i => if ∃ r, act r = true ∧ a r = i then 1 else 0) =
      finSum p (fun r => if act r = true then 1 else 0)
  | 0, k, a, _, act => by
    rw [finSum_zero, finSum_eq_zero (fun i => ite_eq_right (fun ⟨r, _⟩ => r.elim0))]
  | p + 1, k, a, ha, act => by
    -- split off the entry `r = 0`
    have hpt : ∀ i : Fin k, (if ∃ r, act r = true ∧ a r = i then 1 else 0) =
        (if a 0 = i then (if act 0 = true then 1 else 0) else 0) +
          (if ∃ r : Fin p, act r.succ = true ∧ a r.succ = i then 1 else 0) := by
      intro i
      by_cases h0 : a 0 = i
      · have hs : ¬ ∃ r : Fin p, act r.succ = true ∧ a r.succ = i := by
          rintro ⟨r, _, hr⟩
          exact Fin.succ_ne_zero r (ha _ _ (hr.trans h0.symm))
        rw [ite_eq_left h0, ite_eq_right hs]
        by_cases hact : act 0 = true
        · rw [ite_eq_left ⟨0, hact, h0⟩, ite_eq_left hact]
        · rw [ite_eq_right hact, ite_eq_right]
          rintro ⟨r, hr, hri⟩
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · exact hact hr
          · exact hs ⟨r', hr, hri⟩
      · rw [ite_eq_right h0, Nat.zero_add]
        by_cases hs : ∃ r : Fin p, act r.succ = true ∧ a r.succ = i
        · obtain ⟨r, hr, hri⟩ := hs
          rw [ite_eq_left ⟨r.succ, hr, hri⟩, ite_eq_left ⟨r, hr, hri⟩]
        · rw [ite_eq_right hs, ite_eq_right]
          rintro ⟨r, hr, hri⟩
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · exact h0 hri
          · exact hs ⟨r', hr, hri⟩
    have hrest := finSum_image_indicator (fun r : Fin p => a r.succ)
      (fun r s h => Fin.succ_inj.mp (ha _ _ h)) (fun r => act r.succ)
    have hhead : finSum k (fun i => if a 0 = i then (if act 0 = true then 1 else 0) else 0) =
        if act 0 = true then 1 else 0 := by
      have h := finSum_single (a 0) (if act 0 = true then 1 else 0)
      simp only [eq_comm (b := a 0)] at h
      exact h
    rw [funext hpt, finSum_add, hhead, hrest, finSum_succ]

/-! ### Exact ratios -/

/-- `e / d = 1 / T` from `e · T = d`. -/
theorem ratio_eq_one_div (e d T : Nat) (hd : 0 < d) (h : e * T = d) :
    (e : Rat) / d = 1 / T := by
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · subst h0; omega
    · exact h0
  have hd' : (0 : Rat) < d := Rat.natCast_pos.mpr hd
  have hT' : (0 : Rat) < T := Rat.natCast_pos.mpr hT
  have h' : (e : Rat) * T = d := by
    have := congrArg (Nat.cast (R := Rat)) h
    simpa [Rat.natCast_mul] using this
  grind

/-- `a / d = 1 - 1 / T` from `a + e = d` where `e / d = 1 / T`. -/
theorem ratio_eq_one_sub (a e d T : Nat) (hd : 0 < d) (h : a + e = d) (he : e * T = d) :
    (a : Rat) / d = 1 - 1 / T := by
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · subst h0; omega
    · exact h0
  have hd' : (0 : Rat) < d := Rat.natCast_pos.mpr hd
  have hT' : (0 : Rat) < T := Rat.natCast_pos.mpr hT
  have h' : (a : Rat) + e = d := by
    have := congrArg (Nat.cast (R := Rat)) h
    simpa [Rat.natCast_add] using this
  have he' : (e : Rat) * T = d := by
    have := congrArg (Nat.cast (R := Rat)) he
    simpa [Rat.natCast_mul] using this
  grind

/-- `a / d ≤ b / d` from `a ≤ b`. -/
theorem ratio_le_ratio (a b d : Nat) (h : a ≤ b) : (a : Rat) / d ≤ (b : Rat) / d := by
  rw [Rat.div_def, Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [hd]; simp
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hd))

/-- An event that never happens has probability `0`. -/
theorem prob_eq_zero {Ω : Type} [FinEnum Ω] {p : Ω → Prop} [DecidablePred p]
    (h : ∀ ω, ¬ p ω) : prob p = 0 := by
  rw [prob_eq, count_eq_zero h]
  simp [Rat.div_def]

end CountingAdditions

/-! ## Part 1. Tweaks fed in as hash inputs

### Tweaked hash chains -/

/-- A **tweaked hash chain**.  `F : τ → X → X` is a tweakable hash and `t : Nat → τ` is the
chain's tweak schedule: step `j`, from position `j` to position `j + 1`, applies `F (t j)`.

`tweakedIter F t s n x` starts at position `s` with the value `x` and takes `n` steps, the
steps `s, s + 1, …, s + n - 1`.  (`tweakedIter F t 0 n x` is the chain value at position
`n` of the chain that starts with the secret `x`.) -/
def tweakedIter {τ X : Type} (F : τ → X → X) (t : Nat → τ) (s : Nat) : Nat → X → X
  | 0, x => x
  | n + 1, x => F (t (s + n)) (tweakedIter F t s n x)

section TweakedIter
variable {τ X : Type} (F : τ → X → X) (t : Nat → τ)

@[simp] theorem tweakedIter_zero (s : Nat) (x : X) : tweakedIter F t s 0 x = x := rfl

theorem tweakedIter_succ (s n : Nat) (x : X) :
    tweakedIter F t s (n + 1) x = F (t (s + n)) (tweakedIter F t s n x) := rfl

/-- Taking `b` steps and then `a` more is taking `a + b` steps. -/
theorem tweakedIter_add (s a b : Nat) (x : X) :
    tweakedIter F t s (a + b) x = tweakedIter F t (s + b) a (tweakedIter F t s b x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : s + (a + b) = s + b + a := by omega
    rw [Nat.succ_add, tweakedIter_succ, tweakedIter_succ, ih, e]

/-- From position `d ≤ n` of a chain, `n - d` more steps reach position `n`. -/
theorem tweakedIter_sub_iter {d n : Nat} (h : d ≤ n) (x : X) :
    tweakedIter F t d (n - d) (tweakedIter F t 0 d x) = tweakedIter F t 0 n x := by
  have e := tweakedIter_add F t 0 (n - d) d x
  rw [Nat.sub_add_cancel h, Nat.zero_add] at e
  exact e.symm

/-- A hash that ignores its tweak gives the plain hash chain `iter f`. -/
theorem tweakedIter_const (f : X → X) (s n : Nat) (x : X) :
    tweakedIter (fun _ : τ => f) t s n x = iter f n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tweakedIter_succ, ih, iter_succ]

end TweakedIter

/-! ### Security games for tweakable hashes

The one-wayness and second-preimage games of `OneWay.lean` for a tweakable hash
`Th : τ → α → β`: the tweak is chosen uniformly at random and handed to the attacker, and
the attacker has to succeed *under that tweak*. -/

section TweakedGames
variable {R τ α β : Type} [DecidableEq β]

/-- The event "inverter `A` wins the **tweaked one-wayness game** for `Th`" at the sample
point `s = (r, (tw, x))`: given the tweak `tw` and `y = Th tw x`, it outputs some `x'` with
`Th tw x' = y`. -/
def tweakedOwfWin (Th : τ → α → β) (A : R → τ → β → α) (s : R × (τ × α)) : Prop :=
  Th s.2.1 (A s.1 s.2.1 (Th s.2.1 s.2.2)) = Th s.2.1 s.2.2

instance (Th : τ → α → β) (A : R → τ → β → α) : DecidablePred (tweakedOwfWin Th A) :=
  fun s => inferInstanceAs (Decidable (Th s.2.1 (A s.1 s.2.1 (Th s.2.1 s.2.2)) = Th s.2.1 s.2.2))

omit [DecidableEq β] in
/-- For each tweak `tw`, the tweaked game is the plain one-wayness game for `Th tw`. -/
theorem tweakedOwfWin_iff (Th : τ → α → β) (A : R → τ → β → α) (r : R) (tw : τ) (x : α) :
    tweakedOwfWin Th A (r, (tw, x)) ↔ owfWin (Th tw) (fun r => A r tw) (r, x) := Iff.rfl

/-- The inverter's exact winning probability over uniformly random coins, tweak and
input. -/
def advTweakedOWF [FinEnum R] [FinEnum τ] [FinEnum α] (Th : τ → α → β) (A : R → τ → β → α) :
    Rat :=
  prob (tweakedOwfWin Th A)

variable [DecidableEq α]

/-- The event "attacker `A` wins the **tweaked second-preimage game** for `Th`" at the
sample point `s = (r, (tw, x))`: given the tweak `tw` and the random input `x`, it outputs
a *different* `x' ≠ x` with `Th tw x' = Th tw x`. -/
def tweakedSprWin (Th : τ → α → β) (A : R → τ → α → α) (s : R × (τ × α)) : Prop :=
  A s.1 s.2.1 s.2.2 ≠ s.2.2 ∧ Th s.2.1 (A s.1 s.2.1 s.2.2) = Th s.2.1 s.2.2

instance (Th : τ → α → β) (A : R → τ → α → α) : DecidablePred (tweakedSprWin Th A) :=
  fun s => inferInstanceAs
    (Decidable (A s.1 s.2.1 s.2.2 ≠ s.2.2 ∧ Th s.2.1 (A s.1 s.2.1 s.2.2) = Th s.2.1 s.2.2))

omit [DecidableEq β] [DecidableEq α] in
/-- For each tweak `tw`, the tweaked game is the plain second-preimage game for `Th tw`. -/
theorem tweakedSprWin_iff (Th : τ → α → β) (A : R → τ → α → α) (r : R) (tw : τ) (x : α) :
    tweakedSprWin Th A (r, (tw, x)) ↔ sprWin (Th tw) (fun r => A r tw) (r, x) := Iff.rfl

/-- The attacker's exact winning probability in the tweaked second-preimage game. -/
def advTweakedSPR [FinEnum R] [FinEnum τ] [FinEnum α] (Th : τ → α → β) (A : R → τ → α → α) :
    Rat :=
  prob (tweakedSprWin Th A)

end TweakedGames

/-! ### Winternitz with tweaked chains -/

namespace TweakedWinternitz

open Winternitz (Msg Chains ChainIx chkDigit chkDigit_lt)

section Scheme
variable {τ X : Type} {w k c : Nat}

/-- `KeyGen` with tweaks.  `t ι s` is the tweak of step `s` on chain `ι` (in SPHINCS+ and
the lean specs: the public seed together with the address "chain `ι`, step `s`").  The
public key is the end of every tweaked chain. -/
def keyGen (Th : τ → X → X) (t : ChainIx k c → Nat → τ) (w : Nat) (sk : Chains X k c) :
    Chains X k c :=
  (fun i => tweakedIter Th (t (Sum.inl i)) 0 (w - 1) (sk.1 i),
   fun j => tweakedIter Th (t (Sum.inr j)) 0 (w - 1) (sk.2 j))

/-- `Sign` with tweaks: on every chain, reveal the position given by the digit. -/
def sign (Th : τ → X → X) (t : ChainIx k c → Nat → τ) (sk : Chains X k c) (m : Msg w k) :
    Chains X k c :=
  (fun i => tweakedIter Th (t (Sum.inl i)) 0 (m i).val (sk.1 i),
   fun j => tweakedIter Th (t (Sum.inr j)) 0 (chkDigit m j) (sk.2 j))

/-- `Verify` with tweaks: on every chain, continue from position `d` with the remaining
steps `d, …, w - 2` (each under its own tweak) and compare with the public key. -/
def verify [DecidableEq X] (Th : τ → X → X) (t : ChainIx k c → Nat → τ) (pk : Chains X k c)
    (m : Msg w k) (σ : Chains X k c) : Bool :=
  decide ((∀ i, tweakedIter Th (t (Sum.inl i)) (m i).val (w - 1 - (m i).val) (σ.1 i) = pk.1 i) ∧
    (∀ j, tweakedIter Th (t (Sum.inr j)) (chkDigit m j) (w - 1 - chkDigit m j) (σ.2 j) = pk.2 j))

/-- **Correctness of Winternitz signatures with tweaked chains.** -/
theorem tweaked_winternitz_correct [DecidableEq X] (hw : 2 ≤ w) (Th : τ → X → X)
    (t : ChainIx k c → Nat → τ) (sk : Chains X k c) (m : Msg w k) :
    verify Th t (keyGen Th t w sk) m (sign Th t sk m) = true := by
  refine decide_eq_true ⟨fun i => ?_, fun j => ?_⟩
  · exact tweakedIter_sub_iter Th _ (by have := (m i).isLt; omega) _
  · exact tweakedIter_sub_iter Th _ (by have := chkDigit_lt (c := c) hw m j; omega) _

/-! A hash that ignores its tweak gives back the plain scheme of `Winternitz.lean`. -/

theorem keyGen_const (f : X → X) (t : ChainIx k c → Nat → τ) (sk : Chains X k c) :
    keyGen (fun _ : τ => f) t w sk = Winternitz.keyGen f w sk := by
  simp [keyGen, Winternitz.keyGen, tweakedIter_const]

theorem sign_const (f : X → X) (t : ChainIx k c → Nat → τ) (sk : Chains X k c) (m : Msg w k) :
    sign (fun _ : τ => f) t sk m = Winternitz.sign f sk m := by
  simp [sign, Winternitz.sign, tweakedIter_const]

theorem verify_const [DecidableEq X] (f : X → X) (t : ChainIx k c → Nat → τ)
    (pk : Chains X k c) (m : Msg w k) (σ : Chains X k c) :
    verify (fun _ : τ => f) t pk m σ = Winternitz.verify f pk m σ := by
  simp [verify, Winternitz.verify, tweakedIter_const]

end Scheme

/-! ### One-time unforgeability with tweaked chains -/

/-- A forger against tweaked Winternitz has the same interface as a forger against plain
Winternitz: it sees the public key and chooses the message to be signed, then sees the
signature and outputs a forgery.  The tweak schedule is public and fixed before the game,
so a forger may depend on it. -/
abbrev Forger (R X : Type) (w k c : Nat) := Winternitz.Forger R X w k c

section Game
variable {R τ X : Type} {w k c : Nat}

/-- The message the forger asks to be signed in the real game with key `sk`. -/
def queryOf (Th : τ → X → X) (t : ChainIx k c → Nat → τ) (F : Forger R X w k c) (r : R)
    (sk : Chains X k c) : Msg w k :=
  F.query r (keyGen Th t w sk)

/-- The forgery `(m*, σ*)` the forger outputs in the real game with key `sk`. -/
def forgeryOf (Th : τ → X → X) (t : ChainIx k c → Nat → τ) (F : Forger R X w k c) (r : R)
    (sk : Chains X k c) : Msg w k × Chains X k c :=
  F.forge r (keyGen Th t w sk) (sign Th t sk (queryOf Th t F r sk))

variable [DecidableEq X]

/-- The forger wins: `m* ≠ m` and `Verify(pk, m*, σ*)` accepts. -/
def forgerWins (Th : τ → X → X) (t : ChainIx k c → Nat → τ) (F : Forger R X w k c) (r : R)
    (sk : Chains X k c) : Prop :=
  (forgeryOf Th t F r sk).1 ≠ queryOf Th t F r sk ∧
    verify Th t (keyGen Th t w sk) (forgeryOf Th t F r sk).1 (forgeryOf Th t F r sk).2 = true

instance (Th : τ → X → X) (t : ChainIx k c → Nat → τ) (F : Forger R X w k c) (r : R)
    (sk : Chains X k c) : Decidable (forgerWins Th t F r sk) := by
  unfold forgerWins; infer_instance

variable [FinEnum R] [FinEnum X]

/-- Number of sample points (coins `r`, key `sk`) on which the forger wins. -/
def tweakedWinternitzWins (Th : τ → X → X) (t : ChainIx k c → Nat → τ)
    (F : Forger R X w k c) : Nat :=
  count (fun s : R × Chains X k c => forgerWins Th t F s.1 s.2)

/-- The forger's exact winning probability over uniformly random coins and a uniformly
random key. -/
def advTweakedWinternitz (Th : τ → X → X) (t : ChainIx k c → Nat → τ)
    (F : Forger R X w k c) : Rat :=
  prob (fun s : R × Chains X k c => forgerWins Th t F s.1 s.2)

end Game

end TweakedWinternitz

/-! ### The 2-tag counterexample with the tweak as a hash input -/

namespace TweakedCounterexample

open Counterexample (f f_normal f_shortcut f_collision_resistant f_second_preimage_resistant
  f_one_way f_one_way_pointwise reduceToH)

section Def
variable {τ : Type} {T M : Nat}

/-- **The tweaked counterexample.**  `H` is *any* base hash that takes the tweak as part of
its input (think `SHA-256(tw ‖ tag ‖ x)`).  The shortcut lane ignores the tweak; the normal
lane feeds it to `H`. -/
def fTweaked (STEP1 STEP2 : Fin T) (H : τ × (Fin T × Fin M) → Fin M) (tw : τ)
    (v : Fin T × Fin M) : Fin T × Fin M :=
  if v.1 = STEP1 then (STEP2, v.2) else (STEP1, H (tw, v))

variable (STEP1 STEP2 : Fin T) (H : τ × (Fin T × Fin M) → Fin M)

/-- Under every fixed tweak, `fTweaked` *is* the article's `f`, built from the base hash
`H (tw, ·)`. -/
theorem fTweaked_eq_f (tw : τ) :
    fTweaked STEP1 STEP2 H tw = f STEP1 STEP2 (fun v => H (tw, v)) := rfl

/-- Shortcut lane: under every tweak, tag `STEP1` is swapped to `STEP2`. -/
theorem fTweaked_shortcut (tw : τ) (x : Fin M) :
    fTweaked STEP1 STEP2 H tw (STEP1, x) = (STEP2, x) := by
  simp [fTweaked]

/-- Normal lane: any other tag outputs tag `STEP1` and hashes tweak and input with `H`. -/
theorem fTweaked_normal (tw : τ) (v : Fin T × Fin M) (h : v.1 ≠ STEP1) :
    fTweaked STEP1 STEP2 H tw v = (STEP1, H (tw, v)) := by
  simp [fTweaked, h]

/-- **The free step back survives tweaking.**  Whatever the tweaks `t 0`, `t 1` of the
first two steps are: `v₀ ↦ v₁ = (STEP1, z) ↦ v₂ = (STEP2, z)` with `z = H (t 0, v₀)`. -/
theorem tweaked_chain_first_two_steps (t : Nat → τ) (v₀ : Fin T × Fin M) (h : v₀.1 ≠ STEP1) :
    tweakedIter (fTweaked STEP1 STEP2 H) t 0 1 v₀ = (STEP1, H (t 0, v₀)) ∧
      tweakedIter (fTweaked STEP1 STEP2 H) t 0 2 v₀ = (STEP2, H (t 0, v₀)) := by
  have h1 : tweakedIter (fTweaked STEP1 STEP2 H) t 0 1 v₀ = (STEP1, H (t 0, v₀)) :=
    fTweaked_normal STEP1 STEP2 H (t 0) v₀ h
  refine ⟨h1, ?_⟩
  rw [tweakedIter_succ, h1, fTweaked_shortcut]

end Def

/-! ### Claim 1 with tweaks: `fTweaked` is as secure as `H`, tweak by tweak -/

section Claim1
variable {τ : Type} {T M : Nat} {STEP1 STEP2 : Fin T}

/-- **Collision resistance under every tweak.**  For every tweak `tw`, any collision
`a ≠ b` of `fTweaked … tw` is a collision of `H` on the inputs `(tw, a)` and `(tw, b)`
(and both inputs lie in the normal lane). -/
theorem fTweaked_collision_resistant (hne : STEP1 ≠ STEP2)
    (H : τ × (Fin T × Fin M) → Fin M) (tw : τ) (a b : Fin T × Fin M)
    (hcol : IsCollision (fTweaked STEP1 STEP2 H tw) a b) :
    IsCollision H (tw, a) (tw, b) ∧ a.1 ≠ STEP1 ∧ b.1 ≠ STEP1 := by
  obtain ⟨⟨hab, hH⟩, ha, hb⟩ := f_collision_resistant hne (fun v => H (tw, v)) a b hcol
  exact ⟨⟨fun h => hab (Prod.mk.inj h).2, hH⟩, ha, hb⟩

/-- The same across tweaks: two *different* inputs `a ≠ b` that collide under two tweaks
`tw`, `tw'` (equal or not) give a collision of `H`. -/
theorem fTweaked_cross_tweak_collision (hne : STEP1 ≠ STEP2)
    (H : τ × (Fin T × Fin M) → Fin M) (tw tw' : τ) (a b : Fin T × Fin M) (hab : a ≠ b)
    (h : fTweaked STEP1 STEP2 H tw a = fTweaked STEP1 STEP2 H tw' b) :
    IsCollision H (tw, a) (tw', b) ∧ a.1 ≠ STEP1 ∧ b.1 ≠ STEP1 := by
  by_cases ha : a.1 = STEP1 <;> by_cases hb : b.1 = STEP1
  · exfalso
    apply hab
    simp [fTweaked, ha, hb] at h
    exact Prod.ext (ha.trans hb.symm) h
  · exfalso
    simp [fTweaked, ha, hb] at h
    exact hne h.1.symm
  · exfalso
    simp [fTweaked, ha, hb] at h
    exact hne h.1
  · simp [fTweaked, ha, hb] at h
    exact ⟨⟨fun e => hab (Prod.mk.inj e).2, h⟩, ha, hb⟩

variable {R : Type}

/-- **Second-preimage resistance under every fixed tweak**: the same attacker wins against
`H (tw, ·)` at every sample point where it wins against `fTweaked … tw`. -/
theorem fTweaked_second_preimage_resistant [FinEnum R] (hne : STEP1 ≠ STEP2)
    (H : τ × (Fin T × Fin M) → Fin M) (tw : τ) (A : R → Fin T × Fin M → Fin T × Fin M) :
    advSPR (fTweaked STEP1 STEP2 H tw) A ≤ advSPR (fun v => H (tw, v)) A :=
  f_second_preimage_resistant hne (fun v => H (tw, v)) A

/-- **Tweaked second-preimage resistance** (uniformly random tweak): the same attacker
wins the tweaked game against `H` at every sample point where it wins against `fTweaked`. -/
theorem fTweaked_tweaked_second_preimage_resistant [FinEnum R] [FinEnum τ]
    (hne : STEP1 ≠ STEP2) (H : τ × (Fin T × Fin M) → Fin M)
    (A : R → τ → Fin T × Fin M → Fin T × Fin M) :
    advTweakedSPR (fTweaked STEP1 STEP2 H) A ≤ advTweakedSPR (fun tw v => H (tw, v)) A :=
  prob_mono (fun s hs =>
    ⟨hs.1, (fTweaked_collision_resistant hne H s.2.1 _ _ ⟨hs.1, hs.2⟩).1.2⟩)

/-- **One-wayness under every fixed tweak**: for every tweak `tw` and every inverter `A`,

  `Adv_OWF(fTweaked tw, A) ≤ Adv_OWF(H (tw, ·), reduceToH A) + 1 / T`. -/
theorem fTweaked_one_way [FinEnum R] (hne : STEP1 ≠ STEP2) (H : τ × (Fin T × Fin M) → Fin M)
    (tw : τ) (A : R → Fin T × Fin M → Fin T × Fin M) :
    advOWF (fTweaked STEP1 STEP2 H tw) A ≤
      advOWF (fun v => H (tw, v)) (reduceToH STEP1 A) + 1 / (T : Rat) :=
  f_one_way hne (fun v => H (tw, v)) A

/-- The reduction of Claim 1b with tweaks: given the tweak and an `H`-challenge `z`, feed
the tweak and `(STEP1, z)` to the inverter for `fTweaked`. -/
def reduceToHTweaked (STEP1 : Fin T) (A : R → τ → Fin T × Fin M → Fin T × Fin M) :
    R → τ → Fin M → Fin T × Fin M :=
  fun r tw z => A r tw (STEP1, z)

/-- Pointwise core: on the same coins, tweak and input `(tag, x)`, if the inverter for
`fTweaked` wins then the reduction wins against `H`, or `tag = STEP1`. -/
theorem fTweaked_tweaked_one_way_pointwise (hne : STEP1 ≠ STEP2)
    (H : τ × (Fin T × Fin M) → Fin M) (A : R → τ → Fin T × Fin M → Fin T × Fin M)
    (s : R × (τ × (Fin T × Fin M))) (hwin : tweakedOwfWin (fTweaked STEP1 STEP2 H) A s) :
    tweakedOwfWin (fun tw v => H (tw, v)) (reduceToHTweaked STEP1 A) s ∨ s.2.2.1 = STEP1 :=
  f_one_way_pointwise hne (fun v => H (s.2.1, v)) (fun r => A r s.2.1) (s.1, s.2.2) hwin

variable [FinEnum R] [FinEnum τ]

/-- Tweaked one-wayness as exact counting: `#{tag = STEP1} = |R| · |τ| · M`. -/
theorem fTweaked_tweaked_one_way_count (hne : STEP1 ≠ STEP2)
    (H : τ × (Fin T × Fin M) → Fin M) (A : R → τ → Fin T × Fin M → Fin T × Fin M) :
    count (tweakedOwfWin (fTweaked STEP1 STEP2 H) A) ≤
      count (tweakedOwfWin (fun tw v => H (tw, v)) (reduceToHTweaked STEP1 A)) +
        card R * (card τ * M) := by
  have h1 : count (tweakedOwfWin (fTweaked STEP1 STEP2 H) A) ≤
      count (fun s : R × (τ × (Fin T × Fin M)) =>
        tweakedOwfWin (fun tw v => H (tw, v)) (reduceToHTweaked STEP1 A) s ∨ s.2.2.1 = STEP1) :=
    count_mono (fTweaked_tweaked_one_way_pointwise hne H A)
  have h2 := count_or_le (tweakedOwfWin (fun tw v => H (tw, v)) (reduceToHTweaked STEP1 A))
    (fun s : R × (τ × (Fin T × Fin M)) => s.2.2.1 = STEP1)
  have h3 : count (fun s : R × (τ × (Fin T × Fin M)) => s.2.2.1 = STEP1) =
      card R * (card τ * M) := by
    have e1 : count (fun s : R × (τ × (Fin T × Fin M)) => s.2.2.1 = STEP1) =
        card R * count (fun u : τ × (Fin T × Fin M) => u.2.1 = STEP1) :=
      count_snd (fun u : τ × (Fin T × Fin M) => u.2.1 = STEP1)
    have e2 : count (fun u : τ × (Fin T × Fin M) => u.2.1 = STEP1) =
        card τ * count (fun v : Fin T × Fin M => v.1 = STEP1) :=
      count_snd (fun v : Fin T × Fin M => v.1 = STEP1)
    have e3 : count (fun v : Fin T × Fin M => v.1 = STEP1) =
        count (fun t : Fin T => t = STEP1) * card (Fin M) :=
      count_fst (fun t : Fin T => t = STEP1)
    rw [e1, e2, e3, count_eq, card_fin, Nat.one_mul]
  omega

/-- **Tweaked one-wayness** (uniformly random tweak, exact form).  For every inverter `A`
that is given the tweak,

  `Adv_TOWF(fTweaked, A) ≤ Adv_TOWF(H, reduceToHTweaked A) + 1 / T`. -/
theorem fTweaked_tweaked_one_way (hne : STEP1 ≠ STEP2) (H : τ × (Fin T × Fin M) → Fin M)
    (A : R → τ → Fin T × Fin M → Fin T × Fin M) :
    advTweakedOWF (fTweaked STEP1 STEP2 H) A ≤
      advTweakedOWF (fun tw v => H (tw, v)) (reduceToHTweaked STEP1 A) + 1 / (T : Rat) := by
  apply ratio_le_ratio_add _ _ (card R * (card τ * M)) _ T STEP1.pos
    (fTweaked_tweaked_one_way_count hne H A)
  simp only [card_prod, card_fin]
  ac_rfl

end Claim1

/-! ### Claim 2 with tweaks: tweaked Winternitz over `fTweaked` is forgeable -/

section Claim2
open Winternitz (Msg Chains ChainIx chkDigit)
open TweakedWinternitz
open Counterexample (mQuery mForge mForge_ne_mQuery checksum_mQuery checksum_mForge
  chkDigit_of_checksum_lt count_good_keys)
variable {τ : Type} {T M : Nat} {w k c : Nat}

/-- The forged signature, computed from the signature `σ` on `mQuery`.  It is the forged
signature of `Counterexample.forgeSig`, with the tweak in the one place where it is needed:

* on chain 1, swap the tag back: output `(STEP1, z)` where `(STEP2, z)` was revealed;
* hash the lowest checksum component forward once, with the public tweak of its step
  `w - 3`;
* keep every other component unchanged. -/
def tweakedForgeSig (STEP1 STEP2 : Fin T) (H : τ × (Fin T × Fin M) → Fin M)
    (t : ChainIx k c → Nat → τ) (w : Nat) (σ : Chains (Fin T × Fin M) k c) :
    Chains (Fin T × Fin M) k c :=
  (fun i => if i.val = 0 then (STEP1, (σ.1 i).2) else σ.1 i,
   fun j => if j.val = 0 then fTweaked STEP1 STEP2 H (t (Sum.inr j) (w - 3)) (σ.2 j) else σ.2 j)

/-- **The explicit one-query forger against tweaked Winternitz.**  It is deterministic,
ignores the public key, asks for a signature on `mQuery = (2, w-1, …, w-1)`, and outputs
`mForge = (1, w-1, …, w-1)` with `tweakedForgeSig σ`. -/
def tweakedForger (STEP1 STEP2 : Fin T) (H : τ × (Fin T × Fin M) → Fin M)
    (t : ChainIx k c → Nat → τ) (hw : 3 ≤ w) : Forger Unit (Fin T × Fin M) w k c where
  query := fun _ _ => mQuery hw
  forge := fun _ _ σ => (mForge hw, tweakedForgeSig STEP1 STEP2 H t w σ)

variable {STEP1 STEP2 : Fin T}

/-- **Heart of the tweaked attack.**  Whenever the first chain's secret does not carry tag
`STEP1`, the forged signature is *exactly* the honest signature on the forged message, for
every tweak schedule `t`. -/
theorem tweakedForgeSig_sign (H : τ × (Fin T × Fin M) → Fin M) (t : ChainIx k c → Nat → τ)
    (hw : 3 ≤ w) (hk : 0 < k) (sk : Chains (Fin T × Fin M) k c)
    (hgood : (sk.1 ⟨0, hk⟩).1 ≠ STEP1) :
    tweakedForgeSig STEP1 STEP2 H t w (sign (fTweaked STEP1 STEP2 H) t sk (mQuery hw)) =
      sign (fTweaked STEP1 STEP2 H) t sk (mForge hw) := by
  apply Prod.ext
  · funext i
    by_cases hi : i.val = 0
    · -- chain 1: `(STEP2, z)` is revealed at position 2; output `(STEP1, z)`, position 1
      obtain rfl : i = ⟨0, hk⟩ := Fin.ext hi
      have h12 := tweaked_chain_first_two_steps STEP1 STEP2 H (t (Sum.inl ⟨0, hk⟩)) _ hgood
      show (STEP1, (tweakedIter (fTweaked STEP1 STEP2 H) (t (Sum.inl ⟨0, hk⟩)) 0 2
          (sk.1 ⟨0, hk⟩)).2) =
        tweakedIter (fTweaked STEP1 STEP2 H) (t (Sum.inl ⟨0, hk⟩)) 0 1 (sk.1 ⟨0, hk⟩)
      rw [h12.1, h12.2]
    · -- every other message chain: digit `w - 1` in both messages, component unchanged
      simp [tweakedForgeSig, sign, mQuery, mForge, hi]
  · funext j
    have hq : chkDigit (mQuery (k := k) hw) j = if j.val = 0 then w - 3 else 0 := by
      rw [chkDigit_of_checksum_lt _ (by rw [checksum_mQuery hw hk]; omega), checksum_mQuery hw hk]
    have hf : chkDigit (mForge (k := k) hw) j = if j.val = 0 then w - 2 else 0 := by
      rw [chkDigit_of_checksum_lt _ (by rw [checksum_mForge hw hk]; omega), checksum_mForge hw hk]
    by_cases hj : j.val = 0
    · -- lowest checksum chain: digit goes from `w - 3` to `w - 2`, step `w - 3` forward
      simp only [tweakedForgeSig, sign, hq, hf, hj, ↓reduceIte]
      have e : w - 2 = (w - 3) + 1 := by omega
      rw [e, tweakedIter_succ, Nat.zero_add]
    · -- higher checksum chains: digit `0` in both messages, component unchanged
      simp [tweakedForgeSig, sign, hq, hf, hj]

/-- For every key whose chain-1 secret has `tag₀ ≠ STEP1`, `Verify` accepts the forgery. -/
theorem tweaked_forgery_verifies (H : τ × (Fin T × Fin M) → Fin M)
    (t : ChainIx k c → Nat → τ) (hw : 3 ≤ w) (hk : 0 < k) (sk : Chains (Fin T × Fin M) k c)
    (hgood : (sk.1 ⟨0, hk⟩).1 ≠ STEP1) :
    verify (fTweaked STEP1 STEP2 H) t (keyGen (fTweaked STEP1 STEP2 H) t w sk) (mForge hw)
      (tweakedForgeSig STEP1 STEP2 H t w
        (sign (fTweaked STEP1 STEP2 H) t sk (mQuery hw))) = true := by
  rw [tweakedForgeSig_sign H t hw hk sk hgood]
  exact tweaked_winternitz_correct (by omega) _ _ _ _

/-- For every such key the forger wins the one-time unforgeability game. -/
theorem tweakedForger_wins (H : τ × (Fin T × Fin M) → Fin M) (t : ChainIx k c → Nat → τ)
    (hw : 3 ≤ w) (hk : 0 < k) (sk : Chains (Fin T × Fin M) k c)
    (hgood : (sk.1 ⟨0, hk⟩).1 ≠ STEP1) :
    forgerWins (fTweaked STEP1 STEP2 H) t (tweakedForger STEP1 STEP2 H t hw) () sk :=
  ⟨mForge_ne_mQuery hw hk, tweaked_forgery_verifies H t hw hk sk hgood⟩

variable (STEP1 STEP2)

/-- The tweaked attack as exact counting: the forger wins on at least a `(T - 1) / T`
fraction of all keys. -/
theorem tweaked_forgery_count (H : τ × (Fin T × Fin M) → Fin M) (t : ChainIx k c → Nat → τ)
    (hw : 3 ≤ w) (hk : 0 < k) :
    (T - 1) * card (Unit × Chains (Fin T × Fin M) k c) ≤
      T * tweakedWinternitzWins (fTweaked STEP1 STEP2 H) t
        (tweakedForger STEP1 STEP2 H t hw) := by
  rw [← count_good_keys STEP1 hk]
  exact Nat.mul_le_mul_left T (count_mono (fun s hs => tweakedForger_wins H t hw hk s.2 hs))

/-- **Tweaks fed in as hash inputs still fall to the same 2-tag shortcut.**  For *every*
tweak schedule `t` (any tweak for every chain and every step), every base `w ≥ 3`, every
`k ≥ 1`, every number `c` of checksum digits and every base hash `H`:

1. the forged message differs from the signed one, `m* ≠ m`;
2. for EVERY key whose chain-1 secret has `tag₀ ≠ STEP1`, `Verify` accepts the forged
   signature on `m*`;
3. hence the explicit one-query forger wins with probability at least `1 - 1 / T` over a
   uniformly random key. -/
theorem tweaked_winternitz_over_fTweaked_forgeable (H : τ × (Fin T × Fin M) → Fin M)
    (t : ChainIx k c → Nat → τ) (hw : 3 ≤ w) (hk : 0 < k) (hM : 0 < M) :
    mForge (k := k) hw ≠ mQuery hw ∧
    (∀ sk : Chains (Fin T × Fin M) k c, (sk.1 ⟨0, hk⟩).1 ≠ STEP1 →
      verify (fTweaked STEP1 STEP2 H) t (keyGen (fTweaked STEP1 STEP2 H) t w sk) (mForge hw)
        (tweakedForgeSig STEP1 STEP2 H t w
          (sign (fTweaked STEP1 STEP2 H) t sk (mQuery hw))) = true) ∧
    1 - 1 / (T : Rat) ≤
      advTweakedWinternitz (fTweaked STEP1 STEP2 H) t (tweakedForger STEP1 STEP2 H t hw) := by
  refine ⟨mForge_ne_mQuery hw hk, fun sk hgood => tweaked_forgery_verifies H t hw hk sk hgood, ?_⟩
  apply one_sub_le_ratio _ _ T STEP1.pos _ (tweaked_forgery_count STEP1 STEP2 H t hw hk)
  exact card_pos_of (((), (fun _ => (STEP1, ⟨0, hM⟩), fun _ => (STEP1, ⟨0, hM⟩))) :
    Unit × Chains (Fin T × Fin M) k c)

end Claim2

end TweakedCounterexample

/-! ## Part 2. Random XOR bitmasks (RFC 8391, WOTS+)

In WOTS+ every chain step XORs a public, pseudorandom bitmask into the value before
hashing it: `v ↦ F(v ⊕ bm)`.  Here bit strings are, as everywhere in this repository, the
types `Fin (2 ^ n)`, and `⊕` is Lean's XOR `^^^` on them. -/

namespace Bitmask

open Counterexample (f f_normal f_shortcut)

/-! ### XOR of `n`-bit strings -/

section Xor
variable {n : Nat}

/-- XOR on `Fin (2 ^ n)` is the bitwise XOR of the two numbers (it never leaves the
range, so the reduction mod `2 ^ n` in Lean's definition does nothing). -/
theorem xor_val (a b : Fin (2 ^ n)) : (a ^^^ b).val = a.val ^^^ b.val := by
  rw [Fin.xor_val]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt)

/-- It is the XOR of Lean's bit-vector type `BitVec n`, whose underlying type is
`Fin (2 ^ n)`. -/
theorem xor_eq_bitVec_xor (a b : Fin (2 ^ n)) :
    a ^^^ b = (BitVec.ofFin a ^^^ BitVec.ofFin b).toFin :=
  (BitVec.toFin_xor _ _).symm

theorem xor_self (a : Fin (2 ^ n)) : a ^^^ a = 0 :=
  Fin.ext (by rw [xor_val, Nat.xor_self]; rfl)

theorem xor_xor_cancel (a b : Fin (2 ^ n)) : a ^^^ (a ^^^ b) = b :=
  Fin.ext (by rw [xor_val, xor_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])

/-- XOR with `a` is its own inverse: `a ⊕ b = c` iff `b = a ⊕ c`. -/
theorem xor_eq_iff (a b c : Fin (2 ^ n)) : a ^^^ b = c ↔ b = a ^^^ c := by
  constructor
  · rintro rfl; exact (xor_xor_cancel a b).symm
  · rintro rfl; exact xor_xor_cancel a c

end Xor

/-! ### Masked chain steps -/

section Mask
variable {n m : Nat}

/-- A chain value, or a bitmask: an `n`-bit tag followed by an `m`-bit payload
(`T = 2 ^ n` tags and `M = 2 ^ m` payloads). -/
abbrev Val (n m : Nat) := Fin (2 ^ n) × Fin (2 ^ m)

/-- `v ⊕ bm`: XOR the bitmask `bm = (bm_tag, bm_payload)` into the value, bit by bit. -/
def mask (bm v : Val n m) : Val n m := (v.1 ^^^ bm.1, v.2 ^^^ bm.2)

/-- One chain step in the style of RFC 8391: XOR the step's bitmask in, then hash with the
article's `f` (with `T = 2 ^ n`).  As a tweakable hash whose tweak is the bitmask, its
chains are `tweakedIter (maskedF STEP1 STEP2 H) bm`, with one bitmask `bm s` per step. -/
def maskedF (STEP1 STEP2 : Fin (2 ^ n)) (H : Val n m → Fin (2 ^ m)) (bm v : Val n m) :
    Val n m :=
  f STEP1 STEP2 H (mask bm v)

/-- The masked tag equals `tag` for exactly one value of the tag half of the bitmask. -/
theorem mask_tag_eq_iff (bm v : Val n m) (tag : Fin (2 ^ n)) :
    (mask bm v).1 = tag ↔ bm.1 = v.1 ^^^ tag :=
  xor_eq_iff _ _ _

/-- **The shortcut lane needs an all-zero tag mask.**  At step 1 the incoming value is
`v₁ = (STEP1, z)`.  Its masked version lies in the shortcut lane if and only if the tag
half of the bitmask is `0`. -/
theorem mask_hits_shortcut_iff (STEP1 : Fin (2 ^ n)) (z : Fin (2 ^ m)) (bm₁ : Val n m) :
    (mask bm₁ (STEP1, z)).1 = STEP1 ↔ bm₁.1 = 0 := by
  rw [mask_tag_eq_iff]
  show bm₁.1 = STEP1 ^^^ STEP1 ↔ bm₁.1 = 0
  rw [xor_self]

variable (STEP1 STEP2 : Fin (2 ^ n)) (H : Val n m → Fin (2 ^ m))

/-- Normal lane: if the masked tag is not `STEP1`, the step outputs tag `STEP1` and hashes
the masked value with `H`. -/
theorem masked_step_normal (bm v : Val n m) (h : (mask bm v).1 ≠ STEP1) :
    maskedF STEP1 STEP2 H bm v = (STEP1, H (mask bm v)) :=
  f_normal STEP1 STEP2 H _ h

/-- Shortcut lane: only if the masked tag is `STEP1` does the step skip `H`. -/
theorem masked_step_shortcut (bm v : Val n m) (h : (mask bm v).1 = STEP1) :
    maskedF STEP1 STEP2 H bm v = (STEP2, v.2 ^^^ bm.2) := by
  unfold maskedF f
  rw [ite_eq_left h]
  rfl

/-- **Bitmasks close the free step back.**  Take a chain with bitmasks `bm 0`, `bm 1`, …
whose masked secret is in the normal lane, and suppose the tag half of `bm 1` is not `0`.
Then position 1 is `v₁ = (STEP1, z)` as before, but position 2 is *not* `(STEP2, z)`: step
1 takes the normal lane too, and the payload at position 2 is a fresh `H`-output.
(Compare `Counterexample.chain_first_two_steps`.) -/
theorem masked_chain_first_two_steps (bm : Nat → Val n m) (v₀ : Val n m)
    (h0 : (mask (bm 0) v₀).1 ≠ STEP1) (h1 : (bm 1).1 ≠ 0) :
    tweakedIter (maskedF STEP1 STEP2 H) bm 0 1 v₀ = (STEP1, H (mask (bm 0) v₀)) ∧
      tweakedIter (maskedF STEP1 STEP2 H) bm 0 2 v₀ =
        (STEP1, H (mask (bm 1) (STEP1, H (mask (bm 0) v₀)))) := by
  have e1 : tweakedIter (maskedF STEP1 STEP2 H) bm 0 1 v₀ = (STEP1, H (mask (bm 0) v₀)) :=
    masked_step_normal STEP1 STEP2 H (bm 0) v₀ h0
  refine ⟨e1, ?_⟩
  rw [tweakedIter_succ, e1]
  exact masked_step_normal STEP1 STEP2 H (bm 1) _
    (fun h => h1 ((mask_hits_shortcut_iff STEP1 _ (bm 1)).mp h))

/-! ### Exact probabilities over a uniformly random bitmask -/

/-- Of the `2 ^ n · 2 ^ m` bitmasks, exactly `2 ^ m` send the tag of `v` to `tag`. -/
theorem count_mask_tag (v : Val n m) (tag : Fin (2 ^ n)) :
    count (fun bm : Val n m => (mask bm v).1 = tag) = 2 ^ m := by
  have e : count (fun bm : Val n m => (mask bm v).1 = tag) =
      count (fun b : Fin (2 ^ n) => b = v.1 ^^^ tag) * card (Fin (2 ^ m)) := by
    rw [← count_fst (β := Fin (2 ^ m)) (fun b : Fin (2 ^ n) => b = v.1 ^^^ tag)]
    exact count_congr (fun bm => mask_tag_eq_iff bm v tag)
  rw [e, count_eq, card_fin, Nat.one_mul]

/-- **A uniformly random bitmask makes the masked tag uniform.**  For every incoming value
`v` and every target `tag`, the masked tag equals `tag` with probability exactly
`1 / 2 ^ n`. -/
theorem prob_mask_tag (v : Val n m) (tag : Fin (2 ^ n)) :
    prob (fun bm : Val n m => (mask bm v).1 = tag) = 1 / ((2 ^ n : Nat) : Rat) := by
  rw [prob_eq, count_mask_tag]
  apply ratio_eq_one_div _ _ _ (card_pos_of v)
  rw [card_prod, card_fin, card_fin, Nat.mul_comm]

/-- **Random XOR bitmasks scramble the tag.**  At step 1 of a chain the incoming value is
`v₁ = (STEP1, z)`, and the step's bitmask `bm₁` is uniformly random.  Then:

1. the masked value lies in the shortcut lane iff the tag half of `bm₁` is `0`;
2. whenever it is not `0`, step 1 takes the normal lane: it applies `H` instead of
   revealing `z` under a swapped tag;
3. the shortcut lane is hit with probability *exactly* `1 / 2 ^ n = 1 / T`
   (`2^-128` for the article's 128-bit tags), instead of `1 - 1 / T` without bitmasks
   (`unmasked_hits_shortcut`). -/
theorem bitmask_scrambles_tag (z : Fin (2 ^ m)) :
    (∀ bm₁ : Val n m, (mask bm₁ (STEP1, z)).1 = STEP1 ↔ bm₁.1 = 0) ∧
    (∀ bm₁ : Val n m, bm₁.1 ≠ 0 →
      maskedF STEP1 STEP2 H bm₁ (STEP1, z) = (STEP1, H (mask bm₁ (STEP1, z)))) ∧
    prob (fun bm₁ : Val n m => (mask bm₁ (STEP1, z)).1 = STEP1) =
      1 / ((2 ^ n : Nat) : Rat) :=
  ⟨mask_hits_shortcut_iff STEP1 z,
   fun bm₁ h => masked_step_normal STEP1 STEP2 H bm₁ _
     (fun e => h ((mask_hits_shortcut_iff STEP1 z bm₁).mp e)),
   prob_mask_tag _ _⟩

/-- The same over the whole experiment: pick the secret `v₀` and the bitmasks `bm₀`, `bm₁`
of steps 0 and 1 uniformly at random (sample point `((v₀, bm₀), bm₁)`).  The input of step
1 lies in the shortcut lane with probability exactly `1 / 2 ^ n`. -/
theorem prob_shortcut_at_step_one :
    prob (fun s : (Val n m × Val n m) × Val n m =>
      (mask s.2 (maskedF STEP1 STEP2 H s.1.2 s.1.1)).1 = STEP1) =
      1 / ((2 ^ n : Nat) : Rat) := by
  have hc : count (fun s : (Val n m × Val n m) × Val n m =>
      (mask s.2 (maskedF STEP1 STEP2 H s.1.2 s.1.1)).1 = STEP1) =
      card (Val n m × Val n m) * 2 ^ m :=
    count_fiber _ _ (fun a => count_mask_tag (maskedF STEP1 STEP2 H a.2 a.1) STEP1)
  rw [prob_eq, hc]
  apply ratio_eq_one_div _ _ _
    (card_pos_of ((((STEP1, 0), (STEP1, 0)), (STEP1, 0)) : (Val n m × Val n m) × Val n m))
  simp only [card_prod, card_fin]
  ac_rfl

end Mask

/-- **Without bitmasks the shortcut lane is the rule.**  For the plain chain of the
article, the input of step 1 is `f v₀`; it lies in the shortcut lane iff the secret's tag
is not `STEP1`, i.e. with probability exactly `1 - 1 / T` over a uniformly random
secret. -/
theorem unmasked_hits_shortcut {T M : Nat} {STEP1 STEP2 : Fin T} (hne : STEP1 ≠ STEP2)
    (H : Fin T × Fin M → Fin M) (hM : 0 < M) :
    (∀ v₀ : Fin T × Fin M, (f STEP1 STEP2 H v₀).1 = STEP1 ↔ v₀.1 ≠ STEP1) ∧
    prob (fun v₀ : Fin T × Fin M => (f STEP1 STEP2 H v₀).1 = STEP1) = 1 - 1 / (T : Rat) := by
  have hiff : ∀ v₀ : Fin T × Fin M, (f STEP1 STEP2 H v₀).1 = STEP1 ↔ v₀.1 ≠ STEP1 := by
    intro v₀
    by_cases h : v₀.1 = STEP1
    · simp [f, h, hne.symm]
    · simp [f, h]
  refine ⟨hiff, ?_⟩
  have h1 : count (fun v₀ : Fin T × Fin M => (f STEP1 STEP2 H v₀).1 = STEP1) =
      count (fun v₀ : Fin T × Fin M => ¬ v₀.1 = STEP1) := count_congr hiff
  have h2 := count_add_count_not (fun v₀ : Fin T × Fin M => v₀.1 = STEP1)
  have h3 : count (fun v₀ : Fin T × Fin M => v₀.1 = STEP1) = M := by
    have e : count (fun v₀ : Fin T × Fin M => v₀.1 = STEP1) =
        count (fun t : Fin T => t = STEP1) * card (Fin M) :=
      count_fst (fun t : Fin T => t = STEP1)
    rw [e, count_eq, card_fin, Nat.one_mul]
  rw [prob_eq, h1]
  apply ratio_eq_one_sub _ M _ T (card_pos_of ((STEP1, ⟨0, hM⟩) : Fin T × Fin M))
  · rw [h3] at h2; omega
  · rw [card_prod, card_fin, card_fin, Nat.mul_comm]

end Bitmask

/-! ## Part 3. Target-sum encodings

`leanXMSS` and `leanSPHINCS` drop the checksum chains.  Instead, a hash of the message
(and of fresh randomness) fixes all `k` digits, and the signer retries until the digits
sum to a fixed target `S`.  The signer no longer chooses the digits, and neither does a
forger: a forgery now takes a *search* for a message whose digit vector can be signed. -/

namespace TargetSum

open Winternitz (Msg)
open Counterexample (f)
open TweakedCounterexample (fTweaked tweaked_chain_first_two_steps)

/-! ### Codewords and the Target-Sum Lemma -/

section Encoding
variable {w k : Nat}

/-- The sum of the digits of a digit vector. -/
def digitSum (d : Msg w k) : Nat := finSum k (fun i => (d i).val)

/-- A **target-sum codeword** for the target `S`: `k` base-`w` digits that sum to exactly
`S`.  The codewords form a finite type, so "a uniformly random codeword" makes sense. -/
abbrev Codeword (w k S : Nat) := {d : Msg w k // digitSum d = S}

/-- Two different digit vectors with the same digit sum: some digit of the first is
strictly below the corresponding digit of the second. -/
theorem exists_lt_of_digitSum_eq (d d' : Msg w k) (hsum : digitSum d' = digitSum d)
    (hne : d' ≠ d) : ∃ i, (d' i).val < (d i).val := by
  apply Classical.byContradiction
  intro hno
  -- otherwise every digit stayed the same or went up …
  have hle : ∀ i, (d i).val ≤ (d' i).val := fun i =>
    Nat.le_of_not_lt (fun hi => hno ⟨i, hi⟩)
  -- … and at least one went strictly up …
  have hlt : ∃ i, (d i).val < (d' i).val := by
    apply Classical.byContradiction
    intro hno2
    apply hne
    funext i
    apply Fin.ext
    have h1 := hle i
    have h2 : ¬ (d i).val < (d' i).val := fun hi => hno2 ⟨i, hi⟩
    omega
  -- … so the digit sum went strictly up.
  have hS := finSum_lt_finSum hle hlt
  unfold digitSum at hsum
  omega

/-- **Target-Sum Lemma** (the analogue of the Checksum Lemma).  For two distinct digit
vectors `d* ≠ d` with the same digit sum, some digit of `d*` is strictly smaller than the
corresponding digit of `d`, and some digit of `d*` is strictly larger.

(`d'` plays the role of `d*`.) -/
theorem targetSum_lemma (d d' : Msg w k) (hsum : digitSum d' = digitSum d) (hne : d' ≠ d) :
    (∃ i, (d' i).val < (d i).val) ∧ (∃ j, (d j).val < (d' j).val) :=
  ⟨exists_lt_of_digitSum_eq d d' hsum hne, exists_lt_of_digitSum_eq d' d hsum.symm (Ne.symm hne)⟩

/-- `d'` is **forward-reachable** from `d`: no digit of `d'` is below the digit of `d`.
These are the digit vectors for which a signature on `d` can be turned into a signature
on `d'` by hashing forward ("hashing forward is free"). -/
def forwardReachable (d d' : Msg w k) : Prop := ∀ i, (d i).val ≤ (d' i).val

instance (d d' : Msg w k) : Decidable (forwardReachable d d') := by
  unfold forwardReachable; infer_instance

/-- **Hashing forward reaches no other codeword.**  A forward-reachable digit vector with
the same digit sum is the same digit vector. -/
theorem forward_only_no_new_codeword (d d' : Msg w k) (hsum : digitSum d' = digitSum d)
    (hfwd : forwardReachable d d') : d' = d := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨i, hi⟩ := (targetSum_lemma d d' hsum hne).1
  have := hfwd i
  omega

/-- Exact counting form: of all codewords for the target `S`, exactly one is
forward-reachable from the codeword `d` (namely `d` itself), and no *other* one is. -/
theorem forward_reachable_count (d : Msg w k) (S : Nat) (hd : digitSum d = S) :
    count (fun d' : Msg w k => digitSum d' = S ∧ forwardReachable d d') = 1 ∧
    count (fun d' : Msg w k => digitSum d' = S ∧ d' ≠ d ∧ forwardReachable d d') = 0 := by
  constructor
  · rw [← count_eq d]
    exact count_congr (fun d' =>
      ⟨fun h => forward_only_no_new_codeword d d' (h.1.trans hd.symm) h.2,
       fun h => by subst h; exact ⟨hd, fun _ => Nat.le_refl _⟩⟩)
  · exact count_eq_zero (fun d' h =>
      h.2.1 (forward_only_no_new_codeword d d' (h.1.trans hd.symm) h.2.2))

end Encoding

/-! ### The scheme -/

section Scheme
variable {τ X : Type} {w k : Nat}

/-- `KeyGen`: `k` chains and no checksum chains.  `t i s` is the tweak of step `s` on
chain `i`; a hash that ignores its tweak gives plain chains (`keyGen_const`). -/
def keyGen (Th : τ → X → X) (t : Fin k → Nat → τ) (w : Nat) (sk : Fin k → X) : Fin k → X :=
  fun i => tweakedIter Th (t i) 0 (w - 1) (sk i)

/-- `Sign`: on every chain, reveal the position given by the digit. -/
def sign (Th : τ → X → X) (t : Fin k → Nat → τ) (sk : Fin k → X) (d : Msg w k) : Fin k → X :=
  fun i => tweakedIter Th (t i) 0 (d i).val (sk i)

/-- `Verify`: check that the digits sum to the target `S`, and on every chain continue from
position `d_i` to the end and compare with the public key.  (`d` is the digit vector that
the message hash assigns to the message; the hash itself is modelled in the search
experiment at the end of this file.) -/
def verify [DecidableEq X] (Th : τ → X → X) (t : Fin k → Nat → τ) (S : Nat) (pk : Fin k → X)
    (d : Msg w k) (σ : Fin k → X) : Bool :=
  decide (digitSum d = S ∧
    ∀ i, tweakedIter Th (t i) (d i).val (w - 1 - (d i).val) (σ i) = pk i)

/-- **Correctness of target-sum signatures.** -/
theorem targetSum_correct [DecidableEq X] (Th : τ → X → X) (t : Fin k → Nat → τ) (S : Nat)
    (sk : Fin k → X) (d : Msg w k) (hd : digitSum d = S) :
    verify Th t S (keyGen Th t w sk) d (sign Th t sk d) = true := by
  refine decide_eq_true ⟨hd, fun i => ?_⟩
  exact tweakedIter_sub_iter Th _ (by have := (d i).isLt; omega) _

/-! With a hash that ignores its tweak these are plain hash chains `iter f`. -/

theorem keyGen_const (f : X → X) (t : Fin k → Nat → τ) (sk : Fin k → X) :
    keyGen (fun _ : τ => f) t w sk = fun i => iter f (w - 1) (sk i) := by
  funext i
  exact tweakedIter_const _ f _ _ _

theorem sign_const (f : X → X) (t : Fin k → Nat → τ) (sk : Fin k → X) (d : Msg w k) :
    sign (fun _ : τ => f) t sk d = fun i => iter f (d i).val (sk i) := by
  funext i
  exact tweakedIter_const _ f _ _ _

theorem verify_const [DecidableEq X] (f : X → X) (t : Fin k → Nat → τ) (S : Nat)
    (pk : Fin k → X) (d : Msg w k) (σ : Fin k → X) :
    verify (fun _ : τ => f) t S pk d σ =
      decide (digitSum d = S ∧ ∀ i, iter f (w - 1 - (d i).val) (σ i) = pk i) := by
  simp [verify, tweakedIter_const]

/-- Target-sum verification is the Winternitz verification of `Winternitz.lean` with no
checksum chains (`c = 0`), plus the check that the digits sum to the target. -/
theorem verify_const_eq_winternitz_verify [DecidableEq X] (f : X → X) (t : Fin k → Nat → τ)
    (S : Nat) (pk : Fin k → X) (d : Msg w k) (σ : Fin k → X) :
    verify (fun _ : τ => f) t S pk d σ =
      (decide (digitSum d = S) &&
        Winternitz.verify (c := 0) f (pk, fun j => j.elim0) d (σ, fun j => j.elim0)) := by
  simp [verify, Winternitz.verify, tweakedIter_const]

/-- **Forging forces the attacker to go backwards on at least one chain.**  If `(d*, σ*)`
verifies and `d* ≠ d` for a signed codeword `d`, then on some chain the forged digit is
strictly below the signed digit, and the forgery's component reaches the same chain end as
the honestly revealed value, from further back. -/
theorem forgery_goes_backwards [DecidableEq X] (Th : τ → X → X) (t : Fin k → Nat → τ)
    (S : Nat) (sk : Fin k → X) (d d' : Msg w k) (σ' : Fin k → X) (hd : digitSum d = S)
    (hne : d' ≠ d) (hver : verify Th t S (keyGen Th t w sk) d' σ' = true) :
    ∃ i, (d' i).val < (d i).val ∧
      tweakedIter Th (t i) (d' i).val (w - 1 - (d' i).val) (σ' i) =
        tweakedIter Th (t i) (d i).val (w - 1 - (d i).val) (sign Th t sk d i) := by
  have hv := of_decide_eq_true hver
  have hc := of_decide_eq_true (targetSum_correct Th t S sk d hd)
  obtain ⟨i, hi⟩ := (targetSum_lemma d d' (hv.1.trans hd.symm) hne).1
  exact ⟨i, hi, (hv.2 i).trans (hc.2 i).symm⟩

end Scheme

/-! ### Forging with the 2-tag shortcut -/

section Shortcut
variable {τ : Type} {T M : Nat} {w k : Nat}

/-- `d'` is **shortcut-reachable** from `d`: on every chain the digit either does not
decrease (hash forward), or it steps back from `2` to `1` (the free step back of the
counterexample). -/
def shortcutReachable (d d' : Msg w k) : Prop :=
  ∀ i, (d i).val ≤ (d' i).val ∨ ((d i).val = 2 ∧ (d' i).val = 1)

instance (d d' : Msg w k) : Decidable (shortcutReachable d d') := by
  unfold shortcutReachable; infer_instance

theorem shortcutReachable_of_forwardReachable (d d' : Msg w k) (h : forwardReachable d d') :
    shortcutReachable d d' := fun i => Or.inl (h i)

/-- **The explicit signature transformer.**  From a signature `σ` on `d`, compute a
signature on `d'`, chain by chain:

* if the digit does not decrease, hash forward `d'_i - d_i` steps (with the public tweaks
  of those steps);
* otherwise swap the tag back: output `(STEP1, z)` where `(STEP2, z)` was revealed. -/
def forgeTargetSumSig (STEP1 : Fin T) (Th : τ → Fin T × Fin M → Fin T × Fin M)
    (t : Fin k → Nat → τ) (d d' : Msg w k) (σ : Fin k → Fin T × Fin M) :
    Fin k → Fin T × Fin M :=
  fun i =>
    if (d i).val ≤ (d' i).val then tweakedIter Th (t i) (d i).val ((d' i).val - (d i).val) (σ i)
    else (STEP1, (σ i).2)

variable {STEP1 STEP2 : Fin T}

/-- For every shortcut-reachable `d'`, the transformed signature is *exactly* the honest
signature on `d'`, provided the secrets of the chains that step back do not carry tag
`STEP1`. -/
theorem forgeTargetSumSig_sign (H : τ × (Fin T × Fin M) → Fin M) (t : Fin k → Nat → τ)
    (sk : Fin k → Fin T × Fin M) (d d' : Msg w k) (hreach : shortcutReachable d d')
    (hgood : ∀ i, (d' i).val < (d i).val → (sk i).1 ≠ STEP1) :
    forgeTargetSumSig STEP1 (fTweaked STEP1 STEP2 H) t d d'
        (sign (fTweaked STEP1 STEP2 H) t sk d) =
      sign (fTweaked STEP1 STEP2 H) t sk d' := by
  funext i
  unfold forgeTargetSumSig sign
  by_cases hle : (d i).val ≤ (d' i).val
  · -- hash forward
    rw [ite_eq_left hle]
    exact tweakedIter_sub_iter _ _ hle _
  · -- step back from position 2 to position 1
    have h21 : (d i).val = 2 ∧ (d' i).val = 1 := (hreach i).resolve_left hle
    have h12 := tweaked_chain_first_two_steps STEP1 STEP2 H (t i) (sk i) (hgood i (by omega))
    rw [ite_eq_right hle, h21.1, h21.2, h12.1, h12.2]

/-- **Every shortcut-reachable codeword is forgeable.**  Let `d` be the signed digit vector
and `d'` any codeword (`digitSum d' = S`) that is shortcut-reachable from `d`.  For every
tweak schedule and every key whose secrets on the stepped-back chains have
`tag₀ ≠ STEP1`, `Verify` accepts the transformed signature on `d'`. -/
theorem targetSum_forgery_verifies (H : τ × (Fin T × Fin M) → Fin M) (t : Fin k → Nat → τ)
    (S : Nat) (sk : Fin k → Fin T × Fin M) (d d' : Msg w k) (hS : digitSum d' = S)
    (hreach : shortcutReachable d d')
    (hgood : ∀ i, (d' i).val < (d i).val → (sk i).1 ≠ STEP1) :
    verify (fTweaked STEP1 STEP2 H) t S (keyGen (fTweaked STEP1 STEP2 H) t w sk) d'
      (forgeTargetSumSig STEP1 (fTweaked STEP1 STEP2 H) t d d'
        (sign (fTweaked STEP1 STEP2 H) t sk d)) = true := by
  rw [forgeTargetSumSig_sign H t sk d d' hreach hgood]
  exact targetSum_correct _ t S sk d' hS

/-- The same for the article's plain `f` (no tweaks: the hash ignores them). -/
theorem targetSum_forgery_verifies_plain (H : Fin T × Fin M → Fin M) (t : Fin k → Nat → τ)
    (S : Nat) (sk : Fin k → Fin T × Fin M) (d d' : Msg w k) (hS : digitSum d' = S)
    (hreach : shortcutReachable d d')
    (hgood : ∀ i, (d' i).val < (d i).val → (sk i).1 ≠ STEP1) :
    verify (fun _ : τ => f STEP1 STEP2 H) t S (keyGen (fun _ : τ => f STEP1 STEP2 H) t w sk) d'
      (forgeTargetSumSig STEP1 (fun _ : τ => f STEP1 STEP2 H) t d d'
        (sign (fun _ : τ => f STEP1 STEP2 H) t sk d)) = true :=
  targetSum_forgery_verifies (fun u : τ × (Fin T × Fin M) => H u.2) t S sk d d' hS hreach hgood

/-- Exactly a `((T - 1) / T) ^ k` fraction of all keys has `tag₀ ≠ STEP1` on *every* chain
(these keys satisfy the side condition of the theorem above for every `d` and `d'`):
`T ^ k · #{good keys} = (T - 1) ^ k · #keys`. -/
theorem count_all_good_keys (STEP1 : Fin T) (k : Nat) :
    T ^ k * count (fun sk : Fin k → Fin T × Fin M => ∀ i, (sk i).1 ≠ STEP1) =
      (T - 1) ^ k * card (Fin k → Fin T × Fin M) := by
  have h1 := count_tuple_all (fun v : Fin T × Fin M => v.1 ≠ STEP1) k
  have h2 : count (fun v : Fin T × Fin M => v.1 ≠ STEP1) = (T - 1) * M := by
    have e : count (fun v : Fin T × Fin M => v.1 ≠ STEP1) =
        count (fun t : Fin T => t ≠ STEP1) * card (Fin M) :=
      count_fst (fun t : Fin T => t ≠ STEP1)
    have h : count (fun t : Fin T => t = STEP1) + count (fun t : Fin T => t ≠ STEP1) =
        card (Fin T) := count_add_count_not (fun t : Fin T => t = STEP1)
    rw [count_eq, card_fin] at h
    rw [e, card_fin]
    congr 1
    omega
  rw [h1, h2, card_tuple, card_prod, card_fin, card_fin, ← Nat.mul_pow, ← Nat.mul_pow]
  congr 1
  ac_rfl

end Shortcut

/-! ### How many codewords become forgeable -/

section Degradation
variable {w k p : Nat}

/-- **`p` disjoint pairs of chains** `(a r, b r)` in the signed digit vector `d`: on chain
`a r` the digit is `2` (so the shortcut allows a free step back to `1`), and on chain
`b r` the digit is below the top position `w - 1` (so there is room for one step
forward).  All `2p` chains are different. -/
structure SwapPairs (d : Msg w k) (p : Nat) where
  /-- The chain of pair `r` that can step back. -/
  a : Fin p → Fin k
  /-- The chain of pair `r` that can step forward. -/
  b : Fin p → Fin k
  a_inj : ∀ r s, a r = a s → r = s
  b_inj : ∀ r s, b r = b s → r = s
  disjoint : ∀ r s, a r ≠ b s
  back : ∀ r, (d (a r)).val = 2
  fwd : ∀ r, (d (b r)).val + 1 < w

/-- Move one unit along every active pair: the digit of chain `a r` goes down by one and
the digit of chain `b r` goes up by one (if there is room); every other digit stays. -/
def pairMove (d : Msg w k) (a b : Fin p → Fin k) (act : Fin p → Bool) : Msg w k := fun i =>
  if ∃ r, act r = true ∧ a r = i then ⟨(d i).val - 1, by have := (d i).isLt; omega⟩
  else if h : (∃ r, act r = true ∧ b r = i) ∧ (d i).val + 1 < w then ⟨(d i).val + 1, h.2⟩
  else d i

section PairMove
variable (d : Msg w k) (a b : Fin p → Fin k) (act : Fin p → Bool)

theorem pairMove_down (i : Fin k) (hA : ∃ r, act r = true ∧ a r = i) :
    (pairMove d a b act i).val = (d i).val - 1 := by
  unfold pairMove
  rw [ite_eq_left hA]

theorem pairMove_up (i : Fin k) (hA : ¬ ∃ r, act r = true ∧ a r = i)
    (hB : ∃ r, act r = true ∧ b r = i) (hlt : (d i).val + 1 < w) :
    (pairMove d a b act i).val = (d i).val + 1 := by
  unfold pairMove
  rw [ite_eq_right hA, dite_eq_left ⟨hB, hlt⟩]

theorem pairMove_same (i : Fin k) (hA : ¬ ∃ r, act r = true ∧ a r = i)
    (hB : ¬ ∃ r, act r = true ∧ b r = i) : pairMove d a b act i = d i := by
  unfold pairMove
  rw [ite_eq_right hA, dite_eq_right (fun h => hB h.1)]

/-- A digit that is not stepped back does not decrease. -/
theorem le_pairMove (i : Fin k) (hA : ¬ ∃ r, act r = true ∧ a r = i) :
    (d i).val ≤ (pairMove d a b act i).val := by
  unfold pairMove
  rw [ite_eq_right hA]
  by_cases h : (∃ r, act r = true ∧ b r = i) ∧ (d i).val + 1 < w
  · rw [dite_eq_left h]
    exact Nat.le_succ _
  · rw [dite_eq_right h]
    exact Nat.le_refl _

/-- **Moving along disjoint pairs preserves the digit sum.** -/
theorem digitSum_pairMove (ha : ∀ r s, a r = a s → r = s) (hb : ∀ r s, b r = b s → r = s)
    (hab : ∀ r s, a r ≠ b s) (hdown : ∀ r, act r = true → 1 ≤ (d (a r)).val)
    (hup : ∀ r, act r = true → (d (b r)).val + 1 < w) :
    digitSum (pairMove d a b act) = digitSum d := by
  -- digit by digit: `new + [stepped back] = old + [stepped forward]`
  have hpt : ∀ i, (pairMove d a b act i).val + (if ∃ r, act r = true ∧ a r = i then 1 else 0) =
      (d i).val + (if ∃ r, act r = true ∧ b r = i then 1 else 0) := by
    intro i
    by_cases hA : ∃ r, act r = true ∧ a r = i
    · have hB : ¬ ∃ r, act r = true ∧ b r = i := by
        rintro ⟨s, _, hs⟩
        obtain ⟨r, _, hr⟩ := hA
        exact hab r s (hr.trans hs.symm)
      have h1 : 1 ≤ (d i).val := by
        obtain ⟨r, hr, hri⟩ := hA
        have := hdown r hr
        rwa [hri] at this
      rw [pairMove_down d a b act i hA, ite_eq_left hA, ite_eq_right hB]
      omega
    · by_cases hB : ∃ r, act r = true ∧ b r = i
      · have hlt : (d i).val + 1 < w := by
          obtain ⟨r, hr, hri⟩ := hB
          have := hup r hr
          rwa [hri] at this
        rw [pairMove_up d a b act i hA hB hlt, ite_eq_right hA, ite_eq_left hB]
      · rw [pairMove_same d a b act i hA hB, ite_eq_right hA, ite_eq_right hB]
  -- sum over all digits; as many digits step back as step forward
  have hsum := congrArg (finSum k) (funext hpt)
  rw [finSum_add, finSum_add, finSum_image_indicator a ha act,
    finSum_image_indicator b hb act] at hsum
  unfold digitSum
  omega

/-- If every active pair steps back from digit `2`, the result is shortcut-reachable. -/
theorem shortcutReachable_pairMove (h2 : ∀ r, act r = true → (d (a r)).val = 2) :
    shortcutReachable d (pairMove d a b act) := by
  intro i
  by_cases hA : ∃ r, act r = true ∧ a r = i
  · right
    have h := pairMove_down d a b act i hA
    obtain ⟨r, hr, rfl⟩ := hA
    rw [h2 r hr] at h
    exact ⟨h2 r hr, h⟩
  · exact Or.inl (le_pairMove d a b act i hA)

end PairMove

/-- **Free backward steps multiply the forgeable codewords.**  If the signed codeword `d`
has `p` disjoint pairs of chains, one at digit `2` and one below the top, then at least
`2 ^ p` codewords for the *same* target `S` are shortcut-reachable from `d`: on every
subset of the pairs, step back `2 → 1` on one chain and forward on the other.

Without the shortcut exactly one codeword is reachable (`forward_reachable_count`). -/
theorem shortcut_reachable_count (d : Msg w k) (S : Nat) (hd : digitSum d = S)
    (P : SwapPairs d p) :
    2 ^ p ≤ count (fun d' : Msg w k => digitSum d' = S ∧ shortcutReachable d d') := by
  have hcard : count (fun _ : Fin p → Bool => True) = 2 ^ p := by
    rw [count_true, card_tuple, card_bool]
  rw [← hcard]
  -- every subset `act` of the pairs is recovered from its codeword `pairMove d a b act`
  apply count_le_of_surj (fun (d' : Msg w k) (r : Fin p) => decide ((d' (P.a r)).val = 1))
  intro act _
  refine ⟨pairMove d P.a P.b act, ⟨?_, ?_⟩, ?_⟩
  · rw [digitSum_pairMove d P.a P.b act P.a_inj P.b_inj P.disjoint
      (fun r _ => by rw [P.back r]; omega) (fun r _ => P.fwd r), hd]
  · exact shortcutReachable_pairMove d P.a P.b act (fun r _ => P.back r)
  · funext r
    by_cases hr : act r = true
    · rw [hr, decide_eq_true_iff, pairMove_down d P.a P.b act _ ⟨r, hr, rfl⟩, P.back r]
    · have hA : ¬ ∃ s, act s = true ∧ P.a s = P.a r := by
        rintro ⟨s, hs, hsr⟩
        exact hr (P.a_inj s r hsr ▸ hs)
      have hle := le_pairMove d P.a P.b act _ hA
      rw [P.back r] at hle
      rw [Bool.not_eq_true] at hr
      rw [hr, decide_eq_false_iff_not]
      omega

/-- … of which at least `2 ^ p - 1` are *new* codewords `d* ≠ d`: non-trivial forgeries.
Without the shortcut there is none. -/
theorem shortcut_forgeries_count (d : Msg w k) (S : Nat) (hd : digitSum d = S)
    (P : SwapPairs d p) :
    2 ^ p - 1 ≤
      count (fun d' : Msg w k => digitSum d' = S ∧ d' ≠ d ∧ shortcutReachable d d') := by
  have h := shortcut_reachable_count d S hd P
  have hsplit : count (fun d' : Msg w k => digitSum d' = S ∧ shortcutReachable d d') ≤
      count (fun d' : Msg w k =>
        (digitSum d' = S ∧ d' ≠ d ∧ shortcutReachable d d') ∨ d' = d) :=
    count_mono (fun d' h => by
      by_cases e : d' = d
      · exact Or.inr e
      · exact Or.inl ⟨h.1, e, h.2⟩)
  have hor := count_or_le
    (fun d' : Msg w k => digitSum d' = S ∧ d' ≠ d ∧ shortcutReachable d d')
    (fun d' : Msg w k => d' = d)
  rw [count_eq] at hor
  omega

/-! #### Bonus: three choices per pair

If *both* chains of a pair sit at digit `2` and `w ≥ 4`, each pair has three options: leave
it, step back on the first chain and forward on the second, or the other way round. -/

/-- The chain of pair `r` that steps back under the three-way choice `c`
(`c r = 1`: chain `a r`; `c r = 2`: chain `b r`). -/
def backChain (a b : Fin p → Fin k) (c : Fin p → Fin 3) (r : Fin p) : Fin k :=
  if (c r).val = 2 then b r else a r

/-- The chain of pair `r` that steps forward under the three-way choice `c`. -/
def fwdChain (a b : Fin p → Fin k) (c : Fin p → Fin 3) (r : Fin p) : Fin k :=
  if (c r).val = 2 then a r else b r

section ThreeWay
variable {a b : Fin p → Fin k} (ha : ∀ r s, a r = a s → r = s) (hb : ∀ r s, b r = b s → r = s)
  (hab : ∀ r s, a r ≠ b s) (c : Fin p → Fin 3)
include ha hb hab

theorem backChain_inj : ∀ r s, backChain a b c r = backChain a b c s → r = s := by
  intro r s h
  unfold backChain at h
  by_cases hr : (c r).val = 2 <;> by_cases hs : (c s).val = 2
  · rw [ite_eq_left hr, ite_eq_left hs] at h; exact hb r s h
  · rw [ite_eq_left hr, ite_eq_right hs] at h; exact absurd h.symm (hab s r)
  · rw [ite_eq_right hr, ite_eq_left hs] at h; exact absurd h (hab r s)
  · rw [ite_eq_right hr, ite_eq_right hs] at h; exact ha r s h

theorem fwdChain_inj : ∀ r s, fwdChain a b c r = fwdChain a b c s → r = s := by
  intro r s h
  unfold fwdChain at h
  by_cases hr : (c r).val = 2 <;> by_cases hs : (c s).val = 2
  · rw [ite_eq_left hr, ite_eq_left hs] at h; exact ha r s h
  · rw [ite_eq_left hr, ite_eq_right hs] at h; exact absurd h (hab r s)
  · rw [ite_eq_right hr, ite_eq_left hs] at h; exact absurd h.symm (hab s r)
  · rw [ite_eq_right hr, ite_eq_right hs] at h; exact hb r s h

theorem backChain_ne_fwdChain : ∀ r s, backChain a b c r ≠ fwdChain a b c s := by
  intro r s h
  unfold backChain fwdChain at h
  by_cases hr : (c r).val = 2 <;> by_cases hs : (c s).val = 2
  · rw [ite_eq_left hr, ite_eq_left hs] at h; exact hab s r h.symm
  · rw [ite_eq_left hr, ite_eq_right hs] at h; exact hs (hb r s h ▸ hr)
  · rw [ite_eq_right hr, ite_eq_left hs] at h; exact hr (ha r s h ▸ hs)
  · rw [ite_eq_right hr, ite_eq_right hs] at h; exact hab r s h

omit hb in
/-- Chain `a r` steps back for some active pair iff the choice for pair `r` is `1`. -/
theorem backChain_eq_a_iff (r : Fin p) :
    (∃ s, decide ((c s).val ≠ 0) = true ∧ backChain a b c s = a r) ↔ (c r).val = 1 := by
  constructor
  · rintro ⟨s, hs, h⟩
    unfold backChain at h
    by_cases h2 : (c s).val = 2
    · rw [ite_eq_left h2] at h; exact absurd h.symm (hab r s)
    · rw [ite_eq_right h2] at h
      have e := ha s r h
      subst e
      have h0 := of_decide_eq_true hs
      have := (c s).isLt
      omega
  · intro h1
    refine ⟨r, decide_eq_true (by omega), ?_⟩
    unfold backChain
    rw [ite_eq_right (by omega)]

omit ha in
/-- Chain `b r` steps back for some active pair iff the choice for pair `r` is `2`. -/
theorem backChain_eq_b_iff (r : Fin p) :
    (∃ s, decide ((c s).val ≠ 0) = true ∧ backChain a b c s = b r) ↔ (c r).val = 2 := by
  constructor
  · rintro ⟨s, _, h⟩
    unfold backChain at h
    by_cases h2 : (c s).val = 2
    · rw [ite_eq_left h2] at h
      exact hb s r h ▸ h2
    · rw [ite_eq_right h2] at h; exact absurd h (hab s r)
  · intro h2
    refine ⟨r, decide_eq_true (by omega), ?_⟩
    unfold backChain
    rw [ite_eq_left h2]

end ThreeWay

/-- **Bonus: `3 ^ p` reachable codewords.**  If `w ≥ 4` and both chains of each of the `p`
disjoint pairs sit at digit `2`, then at least `3 ^ p` codewords for the same target are
shortcut-reachable from `d`. -/
theorem shortcut_reachable_count_three (hw : 4 ≤ w) (d : Msg w k) (S : Nat)
    (hd : digitSum d = S) (P : SwapPairs d p) (h2b : ∀ r, (d (P.b r)).val = 2) :
    3 ^ p ≤ count (fun d' : Msg w k => digitSum d' = S ∧ shortcutReachable d d') := by
  have hcard : count (fun _ : Fin p → Fin 3 => True) = 3 ^ p := by
    rw [count_true, card_tuple, card_fin]
  rw [← hcard]
  -- every three-way choice `c` is recovered from its codeword
  apply count_le_of_surj (fun (d' : Msg w k) (r : Fin p) =>
    if (d' (P.a r)).val = 1 then (1 : Fin 3) else if (d' (P.b r)).val = 1 then 2 else 0)
  intro c _
  have hback : ∀ r, (d (backChain P.a P.b c r)).val = 2 := by
    intro r
    unfold backChain
    by_cases h : (c r).val = 2
    · rw [ite_eq_left h]; exact h2b r
    · rw [ite_eq_right h]; exact P.back r
  have hfwd : ∀ r, (d (fwdChain P.a P.b c r)).val + 1 < w := by
    intro r
    unfold fwdChain
    by_cases h : (c r).val = 2
    · rw [ite_eq_left h, P.back r]; omega
    · rw [ite_eq_right h, h2b r]; omega
  refine ⟨pairMove d (backChain P.a P.b c) (fwdChain P.a P.b c) (fun r => decide ((c r).val ≠ 0)),
    ⟨?_, ?_⟩, ?_⟩
  · rw [digitSum_pairMove d _ _ _ (backChain_inj P.a_inj P.b_inj P.disjoint c)
      (fwdChain_inj P.a_inj P.b_inj P.disjoint c)
      (backChain_ne_fwdChain P.a_inj P.b_inj P.disjoint c)
      (fun r _ => by rw [hback r]; omega) (fun r _ => hfwd r), hd]
  · exact shortcutReachable_pairMove d _ _ _ (fun r _ => hback r)
  · funext r
    -- the new digit of chain `a r` is `1` iff `c r = 1`, that of chain `b r` iff `c r = 2`
    have hA : (pairMove d (backChain P.a P.b c) (fwdChain P.a P.b c)
        (fun r => decide ((c r).val ≠ 0)) (P.a r)).val = 1 ↔ (c r).val = 1 := by
      rw [← backChain_eq_a_iff P.a_inj P.disjoint c r]
      constructor
      · intro h1
        apply Classical.byContradiction
        intro hno
        have hle := le_pairMove d _ (fwdChain P.a P.b c) _ _ hno
        rw [P.back r] at hle
        omega
      · intro hex
        rw [pairMove_down d _ _ _ _ hex, P.back r]
    have hB : (pairMove d (backChain P.a P.b c) (fwdChain P.a P.b c)
        (fun r => decide ((c r).val ≠ 0)) (P.b r)).val = 1 ↔ (c r).val = 2 := by
      rw [← backChain_eq_b_iff P.b_inj P.disjoint c r]
      constructor
      · intro h1
        apply Classical.byContradiction
        intro hno
        have hle := le_pairMove d _ (fwdChain P.a P.b c) _ _ hno
        rw [h2b r] at hle
        omega
      · intro hex
        rw [pairMove_down d _ _ _ _ hex, h2b r]
    apply Fin.ext
    have hlt := (c r).isLt
    by_cases h1 : (c r).val = 1
    · rw [ite_eq_left (hA.mpr h1)]; exact h1.symm
    · rw [ite_eq_right (fun h => h1 (hA.mp h))]
      by_cases h2 : (c r).val = 2
      · rw [ite_eq_left (hB.mpr h2)]; exact h2.symm
      · rw [ite_eq_right (fun h => h2 (hB.mp h))]
        show 0 = (c r).val
        omega

end Degradation

/-! ### The search: one random codeword at a time

The digits of a forgery are fixed by a hash of the forged message, so a forger cannot pick
them.  Model the message hash as an ideal encoder: every fresh message (or fresh
randomness) yields a *uniformly random codeword* for the target `S`.  A trial succeeds if
the signature on the signed codeword `d` can be turned into a signature on the new
codeword.  `N = card (Codeword w k S)` is the number of codewords. -/

section Search
variable {τ : Type} {T M : Nat} {w k p : Nat}

/-- **Without the shortcut, a trial succeeds only by hitting the signed codeword itself.**
Hashing forward reaches the uniformly random codeword `d'` with probability exactly
`1 / N` (only if `d' = d`), and it reaches a *new* codeword `d' ≠ d` with probability
exactly `0`. -/
theorem search_forward_only (d : Msg w k) (S : Nat) (hd : digitSum d = S) :
    prob (fun d' : Codeword w k S => forwardReachable d d'.1) =
      1 / (card (Codeword w k S) : Rat) ∧
    prob (fun d' : Codeword w k S => d'.1 ≠ d ∧ forwardReachable d d'.1) = 0 := by
  obtain ⟨h1, h0⟩ := forward_reachable_count d S hd
  constructor
  · have hc : count (fun d' : Codeword w k S => forwardReachable d d'.1) = 1 :=
      (count_subtype (fun d' : Msg w k => digitSum d' = S)
        (fun d' : Msg w k => forwardReachable d d')).trans h1
    rw [prob_eq, hc]
    rfl
  · exact prob_eq_zero (fun d' h =>
      h.1 (forward_only_no_new_codeword d d'.1 (d'.2.trans hd.symm) h.2))

/-- **With the shortcut, a trial succeeds at least `2 ^ p` times as often.**  If the signed
codeword has `p` disjoint pairs of chains (`SwapPairs`), the uniformly random codeword `d'`
is shortcut-reachable with probability at least `2 ^ p / N`, and it is a shortcut-reachable
*new* codeword with probability at least `(2 ^ p - 1) / N`.

Compare `search_forward_only`: `1 / N` and `0`. -/
theorem search_with_shortcut (d : Msg w k) (S : Nat) (hd : digitSum d = S)
    (P : SwapPairs d p) :
    ((2 ^ p : Nat) : Rat) / (card (Codeword w k S) : Rat) ≤
      prob (fun d' : Codeword w k S => shortcutReachable d d'.1) ∧
    ((2 ^ p - 1 : Nat) : Rat) / (card (Codeword w k S) : Rat) ≤
      prob (fun d' : Codeword w k S => d'.1 ≠ d ∧ shortcutReachable d d'.1) := by
  constructor
  · apply ratio_le_ratio
    rw [count_subtype (fun d' : Msg w k => digitSum d' = S)
      (fun d' : Msg w k => shortcutReachable d d')]
    exact shortcut_reachable_count d S hd P
  · apply ratio_le_ratio
    rw [count_subtype (fun d' : Msg w k => digitSum d' = S)
      (fun d' : Msg w k => d' ≠ d ∧ shortcutReachable d d')]
    exact shortcut_forgeries_count d S hd P

/-- **Target-sum encoding turns the forgery into a search, and free backward steps still
sharply degrade security.**  Fix any base hash `H`, any tweak schedule, a key whose
secrets on the digit-`2` chains have `tag₀ ≠ STEP1`, and a signed codeword `d` with `p`
disjoint pairs of chains.  Draw one uniformly random codeword `d'`.  With probability at
least `(2 ^ p - 1) / N` it is a new codeword on which the explicit signature transformer
produces a signature that `Verify` accepts.

Hashing forward alone never produces one (`search_forward_only`: probability `0`). -/
theorem search_forgery_probability {STEP1 STEP2 : Fin T} (H : τ × (Fin T × Fin M) → Fin M)
    (t : Fin k → Nat → τ) (sk : Fin k → Fin T × Fin M) (d : Msg w k) (S : Nat)
    (hd : digitSum d = S) (P : SwapPairs d p)
    (hgood : ∀ i, (d i).val = 2 → (sk i).1 ≠ STEP1) :
    ((2 ^ p - 1 : Nat) : Rat) / (card (Codeword w k S) : Rat) ≤
      prob (fun d' : Codeword w k S => d'.1 ≠ d ∧
        verify (fTweaked STEP1 STEP2 H) t S (keyGen (fTweaked STEP1 STEP2 H) t w sk) d'.1
          (forgeTargetSumSig STEP1 (fTweaked STEP1 STEP2 H) t d d'.1
            (sign (fTweaked STEP1 STEP2 H) t sk d)) = true) := by
  apply Rat.le_trans (search_with_shortcut d S hd P).2
  apply prob_mono
  intro d' h
  refine ⟨h.1, targetSum_forgery_verifies H t S sk d d'.1 d'.2 h.2 (fun i hi => hgood i ?_)⟩
  have := h.2 i
  omega

end Search

end TargetSum

end HashBased
