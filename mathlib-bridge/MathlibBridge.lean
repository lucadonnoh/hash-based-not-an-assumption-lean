/-
# Bridge to Mathlib

The core package `HashBased` is dependency-free: it defines its own finite types
(`FinEnum`), cardinalities (`card`), counts (`count`), uniform probabilities (`prob`),
function iteration (`iter`) and finite sums (`finSum`).

This optional package proves that each of those hand-written notions **coincides with the
established Mathlib notion**, and then restates the headline theorems purely in Mathlib's
vocabulary (`Fintype`, `Finset.card`, `Fintype.card`, `f^[n]`, `∑`, `Equiv.Perm`,
`PMF.uniformOfFintype`).  So nothing in the core depends on a non-standard way of
counting or of measuring probability.

Mathlib contains no cryptographic definitions, so the schemes and security games
(`Lamport.*`, `Winternitz.*`, `owfWin`, …) are necessarily the core's own; they are
transcribed line by line from the article.
-/
import Mathlib
import HashBased

open HashBased

namespace HashBased.Bridge

/-! ## 1. Finite types, cardinality and counting -/

section Counting
variable {α : Type}

/-- Every `HashBased.FinEnum` is a Mathlib `Fintype`, with the same list of elements. -/
@[reducible] def toFintype (α : Type) [FinEnum α] : Fintype α where
  elems := ⟨(FinEnum.elems : List α), FinEnum.nodup⟩
  complete := fun a => Finset.mem_mk.mpr (Multiset.mem_coe.mpr (FinEnum.complete a))

/-- Conversely, every Mathlib `Fintype` can be enumerated as a `HashBased.FinEnum`. -/
@[reducible] noncomputable def ofFintype (α : Type) [Fintype α] : FinEnum α where
  elems := Finset.univ.toList
  nodup := Finset.nodup_toList _
  complete := fun a => by simp

/-- `HashBased.card` is Mathlib's `Fintype.card` (for any `Fintype` instance). -/
theorem card_eq [FinEnum α] [Fintype α] : HashBased.card α = Fintype.card α := by
  have h : Fintype.card α = @Fintype.card α (toFintype α) := by
    congr
    apply Subsingleton.elim
  rw [h]
  rfl

/-- `HashBased.count p` is the cardinality of Mathlib's `Finset.univ.filter p`. -/
theorem count_eq [FinEnum α] [Fintype α] (p : α → Prop) [DecidablePred p] :
    HashBased.count p = (Finset.univ.filter p).card := by
  have h : (Finset.univ : Finset α) = @Finset.univ α (toFintype α) := by
    congr
    apply Subsingleton.elim
  rw [h]
  show _ = Multiset.card (Multiset.filter p ((FinEnum.elems : List α) : Multiset α))
  rw [Multiset.filter_coe, Multiset.coe_card, HashBased.count, List.countP_eq_length_filter]

/-- `HashBased.count p` is Mathlib's cardinality of the subtype `{a // p a}`. -/
theorem count_eq_card_subtype [FinEnum α] [Fintype α] (p : α → Prop) [DecidablePred p] :
    HashBased.count p = Fintype.card {a // p a} := by
  rw [count_eq, Fintype.card_subtype]

/-- The uniform probability of an event on a finite type, written with Mathlib notions
only: `#{ω | p ω} / #Ω`. -/
noncomputable abbrev uniformProb {Ω : Type} [Fintype Ω] (p : Ω → Prop) [DecidablePred p] : ℚ :=
  ((Finset.univ.filter p).card : ℚ) / (Fintype.card Ω : ℚ)

/-- `HashBased.prob` is the uniform probability in Mathlib's terms. -/
theorem prob_eq {Ω : Type} [FinEnum Ω] [Fintype Ω] (p : Ω → Prop) [DecidablePred p] :
    HashBased.prob p = uniformProb p := by
  rw [HashBased.prob, count_eq, card_eq]

/-- `HashBased.prob p` is the measure of the event `{ω | p ω}` under Mathlib's uniform
probability measure on the whole type, `MeasureTheory.Measure.uniformOfFinset Finset.univ`
(formerly `PMF.uniformOfFintype`). -/
theorem prob_eq_uniformOfFinset {Ω : Type} [FinEnum Ω] [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : Ω → Prop) [DecidablePred p] :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Ω) {ω | p ω} =
      (HashBased.count p : ENNReal) / (HashBased.card Ω : ENNReal) := by
  rw [MeasureTheory.Measure.uniformOfFinset_apply, count_eq, card_eq, Finset.card_univ]
  congr!

end Counting

/-! ## 2. Iteration, sums and digits -/

section Arithmetic

/-- `HashBased.iter f n` is Mathlib's `f^[n]`. -/
theorem iter_eq_iterate {X : Type} (f : X → X) (n : ℕ) (x : X) :
    HashBased.iter f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- `HashBased.finSum` is Mathlib's `∑ i : Fin n, g i`. -/
theorem finSum_eq_sum (n : ℕ) (g : Fin n → ℕ) : HashBased.finSum n g = ∑ i, g i := by
  rw [HashBased.finSum, List.sum_ofFn]

variable {w k c : ℕ}

/-- The Winternitz checksum is `C(m) = ∑ i, (w - 1 - d_i)`. -/
theorem checksum_eq_sum (m : Winternitz.Msg w k) :
    Winternitz.checksum m = ∑ i, (w - 1 - (m i : ℕ)) :=
  finSum_eq_sum _ _

/-- The checksum digits are Mathlib's base-`w` digits `Nat.digits w (C m)`
(least significant first, padded with zeros). -/
theorem chkDigit_eq_digits (hw : 2 ≤ w) (m : Winternitz.Msg w k) (j : Fin c) :
    Winternitz.chkDigit m j = (Nat.digits w (Winternitz.checksum m)).getD j 0 :=
  (Nat.getD_digits _ _ hw).symm

/-- A Winternitz public key is `f^[w - 1]` applied to every secret chain start. -/
theorem keyGen_eq_iterate {X : Type} (f : X → X) (sk : Winternitz.Chains X k c) :
    Winternitz.keyGen f w sk = (fun i => f^[w - 1] (sk.1 i), fun j => f^[w - 1] (sk.2 j)) := by
  simp [Winternitz.keyGen, iter_eq_iterate]

end Arithmetic

/-! ## 3. The headline theorems in Mathlib's vocabulary

Sample spaces are arbitrary Mathlib `Fintype`s and probabilities are `uniformProb`, i.e.
`(Finset.univ.filter p).card / Fintype.card Ω`. -/

section Headline
variable {R α β : Type} [Fintype R] [Fintype α] [DecidableEq β]

/-- **Lamport is secure if `f` is one-way**: `Pr[forger wins] ≤ 2L · Pr[inverter wins]`. -/
theorem lamport_reduction {L : ℕ} (f : α → β) (F : Lamport.Forger R α β L) :
    uniformProb (fun s : R × Lamport.SK α L => Lamport.forgerWins f F s.1 s.2) ≤
      2 * (L : ℚ) * uniformProb (owfWin f (Lamport.lamportInverter f F)) := by
  have : FinEnum R := ofFintype R
  have : FinEnum α := ofFintype α
  have h := Lamport.lamport_reduction f F
  rwa [Lamport.advLamport, advOWF, prob_eq, prob_eq] at h

end Headline

section Counterexample
open HashBased.Counterexample
variable {R : Type} [Fintype R] {T M : ℕ} {STEP1 STEP2 : Fin T}

/-- **Claim 1a**: every collision of `f` is a collision of `H`. -/
theorem f_collision_resistant (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (a b : Fin T × Fin M) (hab : a ≠ b) (hf : f STEP1 STEP2 H a = f STEP1 STEP2 H b) :
    H a = H b :=
  (Counterexample.f_collision_resistant hne H a b ⟨hab, hf⟩).1.2

/-- **Claim 1b**: `Pr[A inverts f] ≤ Pr[reduceToH A inverts H] + 1 / T`. -/
theorem f_one_way (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (A : R → Fin T × Fin M → Fin T × Fin M) :
    uniformProb (owfWin (f STEP1 STEP2 H) A) ≤
      uniformProb (owfWin H (reduceToH STEP1 A)) + 1 / (T : ℚ) := by
  have : FinEnum R := ofFintype R
  have h := Counterexample.f_one_way hne H A
  rwa [advOWF, advOWF, prob_eq, prob_eq] at h

/-- **Corollary**: Lamport over `f` is secure,
`Pr[forger wins] ≤ 2L · (Pr[inverter for H wins] + 1 / T)`. -/
theorem lamport_over_f_secure {L : ℕ} (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (F : Lamport.Forger R (Fin T × Fin M) (Fin T × Fin M) L) :
    uniformProb (fun s : R × Lamport.SK (Fin T × Fin M) L =>
        Lamport.forgerWins (f STEP1 STEP2 H) F s.1 s.2) ≤
      2 * (L : ℚ) *
        (uniformProb (owfWin H
            (reduceToH STEP1 (Lamport.lamportInverter (f STEP1 STEP2 H) F))) +
          1 / (T : ℚ)) := by
  have : FinEnum R := ofFintype R
  have h := Counterexample.lamport_over_f_secure hne H F
  rwa [Lamport.advLamport, advOWF, prob_eq, prob_eq] at h

/-- **Claim 2**: the explicit forger breaks Winternitz over `f` with probability at least
`1 - 1 / T`, for every `w ≥ 3`. -/
theorem winternitz_over_f_forgeable {w k c : ℕ} (STEP1 STEP2 : Fin T)
    (H : Fin T × Fin M → Fin M) (hw : 3 ≤ w) (hk : 0 < k) (hM : 0 < M) :
    1 - 1 / (T : ℚ) ≤
      uniformProb (fun s : Unit × Winternitz.Chains (Fin T × Fin M) k c =>
        Winternitz.forgerWins (f STEP1 STEP2 H) (forger STEP1 STEP2 H hw) s.1 s.2) := by
  have h := (Counterexample.winternitz_over_f_forgeable (c := c) STEP1 STEP2 H hw hk hM).2.2
  rwa [Winternitz.advWinternitz, prob_eq] at h

end Counterexample

section Padded
open HashBased.Padded
variable {R : Type} [Fintype R] {M w k c : ℕ}

/-- **Bonus**: for a permutation `P` (a Mathlib `Equiv.Perm`), Winternitz over the padded
function `(b, x) ↦ (0, P x)` is unforgeable from the one-wayness of `P`:
`Pr[forger wins] ≤ (k + c)(w - 1) · Pr[inverter for P wins]`. -/
theorem winternitz_over_padded_secure (P : Equiv.Perm (Fin M)) (hw : 2 ≤ w)
    (hkc : k * (w - 1) < w ^ c) (F : Winternitz.Forger R (Bool × Fin M) w k c) :
    uniformProb (fun s : R × Winternitz.Chains (Bool × Fin M) k c =>
        Winternitz.forgerWins (padded P) F s.1 s.2) ≤
      (((k + c) * (w - 1) : ℕ) : ℚ) * uniformProb (owfWin P (paddedInverter P F)) := by
  have : FinEnum R := ofFintype R
  have h := Padded.winternitz_over_padded_secure (P := P) (Pinv := P.symm)
    P.symm_apply_apply hw hkc F
  rwa [Winternitz.advWinternitz, advOWF, prob_eq, prob_eq] at h

end Padded

/-! ## 4. Tweaks, bitmasks and target sums in Mathlib's vocabulary -/

section Tweaks
open HashBased.TweakedCounterexample
variable {R τ : Type} [Fintype R] [Fintype τ] {T M : ℕ} {STEP1 STEP2 : Fin T}

/-- A tweaked chain over a hash that ignores its tweak is Mathlib's `f^[n]`. -/
theorem tweakedIter_const_eq_iterate {τ X : Type} (f : X → X) (t : ℕ → τ) (s n : ℕ) (x : X) :
    tweakedIter (fun _ : τ => f) t s n x = f^[n] x := by
  rw [tweakedIter_const, iter_eq_iterate]

/-- **Tweaked second-preimage resistance** of `fTweaked`, for a uniformly random tweak. -/
theorem fTweaked_tweaked_second_preimage_resistant (hne : STEP1 ≠ STEP2)
    (H : τ × (Fin T × Fin M) → Fin M) (A : R → τ → Fin T × Fin M → Fin T × Fin M) :
    uniformProb (tweakedSprWin (fTweaked STEP1 STEP2 H) A) ≤
      uniformProb (tweakedSprWin (fun tw v => H (tw, v)) A) := by
  have : FinEnum R := ofFintype R
  have : FinEnum τ := ofFintype τ
  have h := TweakedCounterexample.fTweaked_tweaked_second_preimage_resistant hne H A
  rwa [advTweakedSPR, advTweakedSPR, prob_eq, prob_eq] at h

/-- **Tweaked one-wayness** of `fTweaked`, for a uniformly random tweak:
`Pr[A inverts fTweaked] ≤ Pr[reduceToHTweaked A inverts H] + 1 / T`. -/
theorem fTweaked_tweaked_one_way (hne : STEP1 ≠ STEP2) (H : τ × (Fin T × Fin M) → Fin M)
    (A : R → τ → Fin T × Fin M → Fin T × Fin M) :
    uniformProb (tweakedOwfWin (fTweaked STEP1 STEP2 H) A) ≤
      uniformProb (tweakedOwfWin (fun tw v => H (tw, v)) (reduceToHTweaked STEP1 A)) +
        1 / (T : ℚ) := by
  have : FinEnum R := ofFintype R
  have : FinEnum τ := ofFintype τ
  have h := TweakedCounterexample.fTweaked_tweaked_one_way hne H A
  rwa [advTweakedOWF, advTweakedOWF, prob_eq, prob_eq] at h

/-- **Tweaks fed in as hash inputs still fall to the 2-tag shortcut**: for every tweak
schedule `t` the explicit forger breaks tweaked Winternitz over `fTweaked` with probability
at least `1 - 1 / T`, for every `w ≥ 3`. -/
theorem tweaked_winternitz_over_fTweaked_forgeable {τ : Type} {w k c : ℕ} (STEP1 STEP2 : Fin T)
    (H : τ × (Fin T × Fin M) → Fin M) (t : Winternitz.ChainIx k c → ℕ → τ) (hw : 3 ≤ w)
    (hk : 0 < k) (hM : 0 < M) :
    1 - 1 / (T : ℚ) ≤
      uniformProb (fun s : Unit × Winternitz.Chains (Fin T × Fin M) k c =>
        TweakedWinternitz.forgerWins (fTweaked STEP1 STEP2 H) t
          (tweakedForger STEP1 STEP2 H t hw) s.1 s.2) := by
  have h := (TweakedCounterexample.tweaked_winternitz_over_fTweaked_forgeable
    (c := c) STEP1 STEP2 H t hw hk hM).2.2
  rwa [TweakedWinternitz.advTweakedWinternitz, prob_eq] at h

end Tweaks

section Bitmask
open HashBased.Bitmask
variable {n m : ℕ}

/-- **Random XOR bitmasks scramble the tag**: over a uniformly random bitmask, the value
`(STEP1, z)` entering step 1 lands in the shortcut lane with probability exactly
`1 / 2 ^ n`. -/
theorem bitmask_scrambles_tag (STEP1 : Fin (2 ^ n)) (z : Fin (2 ^ m)) :
    uniformProb (fun bm₁ : Val n m => (mask bm₁ (STEP1, z)).1 = STEP1) = 1 / (2 : ℚ) ^ n := by
  have h := Bitmask.prob_mask_tag (m := m) (STEP1, z) STEP1
  rw [prob_eq] at h
  rw [h]
  push_cast
  rfl

end Bitmask

section TargetSum
open HashBased.TargetSum
variable {w k : ℕ}

/-- The digit sum is `∑ i, d i`. -/
theorem digitSum_eq_sum (d : Winternitz.Msg w k) : digitSum d = ∑ i, (d i : ℕ) :=
  finSum_eq_sum _ _

/-- The number `N` of codewords is the Mathlib cardinality of
`{d // ∑ i, d i = S}`. -/
theorem card_codeword (S : ℕ) :
    HashBased.card (Codeword w k S) =
      Fintype.card {d : Fin k → Fin w // ∑ i, (d i : ℕ) = S} := by
  rw [card_eq]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun d => by rw [digitSum_eq_sum]))

/-- **The search without the shortcut**: a uniformly random codeword is a *new* codeword
that hashing forward can sign with probability `0`. -/
theorem search_forward_only (d : Winternitz.Msg w k) (S : ℕ) (hd : digitSum d = S) :
    uniformProb (fun d' : Codeword w k S => d'.1 ≠ d ∧ forwardReachable d d'.1) = 0 := by
  have h := (TargetSum.search_forward_only d S hd).2
  rwa [prob_eq] at h

/-- **The search with the shortcut**: a uniformly random codeword is a new codeword on
which the explicit signature transformer produces a signature that `Verify` accepts, with
probability at least `(2 ^ p - 1) / N`. -/
theorem search_forgery_probability {τ : Type} {T M p : ℕ} {STEP1 STEP2 : Fin T}
    (H : τ × (Fin T × Fin M) → Fin M) (t : Fin k → ℕ → τ) (sk : Fin k → Fin T × Fin M)
    (d : Winternitz.Msg w k) (S : ℕ) (hd : digitSum d = S) (P : SwapPairs d p)
    (hgood : ∀ i, (d i).val = 2 → (sk i).1 ≠ STEP1) :
    ((2 ^ p - 1 : ℕ) : ℚ) / (Fintype.card (Codeword w k S) : ℚ) ≤
      uniformProb (fun d' : Codeword w k S => d'.1 ≠ d ∧
        TargetSum.verify (TweakedCounterexample.fTweaked STEP1 STEP2 H) t S
          (TargetSum.keyGen (TweakedCounterexample.fTweaked STEP1 STEP2 H) t w sk) d'.1
          (forgeTargetSumSig STEP1 (TweakedCounterexample.fTweaked STEP1 STEP2 H) t d d'.1
            (TargetSum.sign (TweakedCounterexample.fTweaked STEP1 STEP2 H) t sk d)) = true) := by
  have h := TargetSum.search_forgery_probability (STEP2 := STEP2) H t sk d S hd P hgood
  rwa [prob_eq, card_eq] at h

end TargetSum

end HashBased.Bridge

/-! ## 5. Axiom audit of the bridge -/

#print axioms HashBased.Bridge.card_eq
#print axioms HashBased.Bridge.count_eq
#print axioms HashBased.Bridge.prob_eq
#print axioms HashBased.Bridge.prob_eq_uniformOfFinset
#print axioms HashBased.Bridge.iter_eq_iterate
#print axioms HashBased.Bridge.finSum_eq_sum
#print axioms HashBased.Bridge.chkDigit_eq_digits
#print axioms HashBased.Bridge.lamport_reduction
#print axioms HashBased.Bridge.f_collision_resistant
#print axioms HashBased.Bridge.f_one_way
#print axioms HashBased.Bridge.lamport_over_f_secure
#print axioms HashBased.Bridge.winternitz_over_f_forgeable
#print axioms HashBased.Bridge.winternitz_over_padded_secure
#print axioms HashBased.Bridge.fTweaked_tweaked_second_preimage_resistant
#print axioms HashBased.Bridge.fTweaked_tweaked_one_way
#print axioms HashBased.Bridge.tweaked_winternitz_over_fTweaked_forgeable
#print axioms HashBased.Bridge.bitmask_scrambles_tag
#print axioms HashBased.Bridge.digitSum_eq_sum
#print axioms HashBased.Bridge.card_codeword
#print axioms HashBased.Bridge.search_forward_only
#print axioms HashBased.Bridge.search_forgery_probability
