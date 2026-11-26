/-
# Executable sanity checks

The theorems in `HashBased/` are only as meaningful as the definitions they talk about.
This file *runs* those definitions on toy instances that are small enough to enumerate
completely, and compares the results with what the article says should happen.

Each `#guard` evaluates a closed Boolean expression and **fails the build** if it is not
`true`.  These are tests, not proofs: they are evaluated by Lean's interpreter and are not
part of the trusted argument.  Their purpose is to show that the definitions are not
vacuous, e.g. that `advOWF` really is the winning probability, that the forgery game can
be won and lost, and that the hypotheses of the lemmas are needed.
-/
import HashBased

set_option autoImplicit false

open HashBased

namespace HashBased.Sanity

/-! ## One-wayness -/

/-- A permutation of `Fin 4`. -/
def rot : Fin 4 → Fin 4 := fun x => x + 1

-- The identity is not one-way: the inverter "output `y`" always wins.
#guard advOWF (R := Unit) (fun x : Fin 4 => x) (fun _ y => y) == 1
-- Against a permutation of 4 elements, always answering `0` wins with probability 1/4 …
#guard advOWF (R := Unit) rot (fun _ _ => 0) == 1 / 4
-- … and so does guessing uniformly at random (coins `r : Fin 4`).
#guard advOWF (R := Fin 4) rot (fun r _ => r) == 1 / 4
-- Inverting the permutation correctly wins always.
#guard advOWF (R := Unit) rot (fun _ y => y - 1) == 1

/-! ## Lamport -/

/-- Lamport over the identity function is trivially broken: the public key *is* the
secret key, so the forger reads the missing secret off slot `(0, 1)`. -/
def idForger : Lamport.Forger Unit (Fin 2) (Fin 2) 2 where
  query := fun _ _ => fun _ => false
  forge := fun _ pk σ => (fun i => decide (i = 0), fun i => if i = 0 then (pk 0).2 else σ i)

-- This forger always wins …
#guard Lamport.advLamport (fun x : Fin 2 => x) idForger == 1
-- … so by `lamport_reduction` the inverter must win with probability ≥ 1/(2L) = 1/4.
#guard advOWF (fun x : Fin 2 => x) (Lamport.lamportInverter (fun x : Fin 2 => x) idForger)
  == 5 / 8
#guard Lamport.advLamport (fun x : Fin 2 => x) idForger ≤
  2 * 2 * advOWF (fun x : Fin 2 => x) (Lamport.lamportInverter (fun x : Fin 2 => x) idForger)

/-- A forger that replays the signature it was given never wins (`m* = m`). -/
def replayForger : Lamport.Forger Unit (Fin 2) (Fin 2) 2 where
  query := fun _ _ => fun _ => false
  forge := fun _ _ σ => (fun _ => false, σ)

#guard Lamport.advLamport (fun x : Fin 2 => x) replayForger == 0

/-- The parity function `Fin 4 → Fin 2` and a forger that blindly guesses the preimage
`0` for the slot it needs: it wins exactly when the unseen secret is even. -/
def par : Fin 4 → Fin 2 := fun x => ⟨x.val % 2, by omega⟩

def guessForger : Lamport.Forger Unit (Fin 4) (Fin 2) 2 where
  query := fun _ _ => fun _ => false
  forge := fun _ _ σ => (fun i => decide (i = 0), fun i => if i = 0 then 0 else σ i)

#guard Lamport.advLamport par guessForger == 1 / 2
#guard Lamport.advLamport par guessForger ≤
  2 * 2 * advOWF par (Lamport.lamportInverter par guessForger)

/-! ## Winternitz: the article's concrete example (`w = 4`, two message digits) -/

/-- `m = (1, 2)`. -/
def mEx : Winternitz.Msg 4 2 := fun i => if i = 0 then 1 else 2

/-- `m* = (2, 2)`. -/
def mEx' : Winternitz.Msg 4 2 := fun _ => 2

-- `C(m) = (3 - 1) + (3 - 2) = 3`, written `(0, 3)` (most significant digit first).
#guard Winternitz.checksum mEx == 3
#guard (Winternitz.chkDigit mEx (1 : Fin 2), Winternitz.chkDigit mEx (0 : Fin 2)) == (0, 3)
-- `C(m*) = 2`, written `(0, 2)`: the lowest checksum digit goes *backwards* from 3 to 2.
#guard Winternitz.checksum mEx' == 2
#guard (Winternitz.chkDigit mEx' (1 : Fin 2), Winternitz.chkDigit mEx' (0 : Fin 2)) == (0, 2)

/-- Brute-force statement of the Checksum Lemma for `w = 4`, `k = 2` and checksum width
`c`: for all `256` pairs `(m, m')`. -/
def checksumLemmaHolds (c : Nat) : Bool :=
  (FinEnum.elems (α := Winternitz.Msg 4 2 × Winternitz.Msg 4 2)).all fun (m, m') =>
    m' == m || decide (∃ i, m' i < m i) ||
      decide (∃ j : Fin c, Winternitz.chkDigit m' j < Winternitz.chkDigit m j)

-- With the proper width `c = 2` (`k (w - 1) = 6 < 4^2`) the lemma holds for every pair …
#guard checksumLemmaHolds 2
-- … and it FAILS with a too-narrow checksum (`c = 1`, `6 ≥ 4^1`) or with no checksum at
-- all, so the hypothesis `k * (w - 1) < w ^ c` of `checksum_lemma` is really needed.
#guard !checksumLemmaHolds 1
#guard !checksumLemmaHolds 0

/-! ## The `STEP1` / `STEP2` counterexample with `T = 3` tags and `M = 2` payloads -/

open Counterexample

/-- A toy base hash `H : Fin 3 × Fin 2 → Fin 2`. -/
def H : Fin 3 × Fin 2 → Fin 2 := fun v => ⟨(v.1.val + v.2.val) % 2, by omega⟩

/-- Number of ordered collisions of a function on `Fin 3 × Fin 2`. -/
def collisions {β : Type} [DecidableEq β] (g : Fin 3 × Fin 2 → β) : Nat :=
  count (fun p : (Fin 3 × Fin 2) × (Fin 3 × Fin 2) => p.1 ≠ p.2 ∧ g p.1 = g p.2)

-- Claim 1a: `f` has no more collisions than `H`.
#guard collisions (f (0 : Fin 3) 1 H) ≤ collisions H

/-- An inverter for `f` that only knows the shortcut lane: on `(STEP2, z)` it answers
`(STEP1, z)`.  It wins exactly on the rare case `tag = STEP1`, i.e. with probability
`1 / T = 1/3`.  So the `+ 1 / T` term of Claim 1b cannot be dropped. -/
def shortcutInverter : Unit → Fin 3 × Fin 2 → Fin 3 × Fin 2 := fun _ y => (0, y.2)

#guard advOWF (f (0 : Fin 3) 1 H) shortcutInverter == 1 / 3
#guard advOWF (f (0 : Fin 3) 1 H) shortcutInverter ≤
  advOWF H (reduceToH (0 : Fin 3) shortcutInverter) + 1 / 3

-- Claim 2: the explicit forger wins on exactly `(T - 1) / T = 2/3` of all keys, for
-- several parameter sets (all keys are enumerated: 36, 1296 and 36 of them).
#guard Winternitz.advWinternitz (f (0 : Fin 3) 1 H)
  (forger (w := 3) (k := 1) (c := 1) 0 1 H (by decide)) == 2 / 3
#guard Winternitz.advWinternitz (f (0 : Fin 3) 1 H)
  (forger (w := 4) (k := 2) (c := 2) 0 1 H (by decide)) == 2 / 3
#guard Winternitz.advWinternitz (f (0 : Fin 3) 1 H)
  (forger (w := 5) (k := 1) (c := 1) 0 1 H (by decide)) == 2 / 3

/-! ## Bonus: the padded permutation -/

open Padded

-- The first-bit distinguisher has advantage exactly 1/2.
#guard prob (fun v : Bool × Fin 4 => (padded rot v).1 = false) -
  prob (fun v : Bool × Fin 4 => v.1 = false) == 1 / 2

/-- `rot` is a permutation but certainly not one-way, so Winternitz over `padded rot` can
be forged by stepping back with the inverse `y ↦ y - 1`.  The reduction then turns this
forger into an inverter for `rot`. -/
def stepBackForger : Winternitz.Forger Unit (Bool × Fin 4) 3 1 1 where
  query := fun _ _ => fun _ => 2
  forge := fun _ _ σ =>
    (fun _ => 1, (fun i => (false, (σ.1 i).2 - 1), fun j => padded rot (σ.2 j)))

#guard Winternitz.advWinternitz (padded rot) stepBackForger == 1
-- `winternitz_over_padded_secure` with `(k + c) (w - 1) = 4`:
#guard Winternitz.advWinternitz (padded rot) stepBackForger ≤
  4 * advOWF rot (paddedInverter rot stepBackForger)

/-! ## Tweaks fed in as hash inputs (`T = 3` tags, `M = 2` payloads, 4 tweaks) -/

open TweakedCounterexample

/-- A toy base hash that takes the tweak as an input; its output depends on the tweak. -/
def Ht : Fin 4 × (Fin 3 × Fin 2) → Fin 2 :=
  fun u => ⟨(u.1.val + u.2.1.val + u.2.2.val) % 2, by omega⟩

/-- A tweak schedule in which the tweak changes with the chain and with the step. -/
def sched {k c : Nat} : Winternitz.ChainIx k c → Nat → Fin 4
  | .inl i, s => ⟨(i.val + s) % 4, by omega⟩
  | .inr j, s => ⟨(2 * j.val + s + 1) % 4, by omega⟩

-- Under every tweak, `fTweaked` has no more collisions than `H (tw, ·)`.
#guard (FinEnum.elems (α := Fin 4)).all fun tw =>
  collisions (fTweaked (0 : Fin 3) 1 Ht tw) ≤ collisions (fun v => Ht (tw, v))

/-- The inverter that only knows the shortcut lane, in the tweaked game: it wins exactly
on `tag = STEP1`, i.e. with probability `1 / T = 1/3`, whatever the tweak. -/
def tweakedShortcutInverter : Unit → Fin 4 → Fin 3 × Fin 2 → Fin 3 × Fin 2 :=
  fun _ _ y => (0, y.2)

#guard advTweakedOWF (fTweaked (0 : Fin 3) 1 Ht) tweakedShortcutInverter == 1 / 3
#guard advTweakedOWF (fTweaked (0 : Fin 3) 1 Ht) tweakedShortcutInverter ≤
  advTweakedOWF (fun tw v => Ht (tw, v))
    (reduceToHTweaked (0 : Fin 3) tweakedShortcutInverter) + 1 / 3

-- The explicit forger wins on exactly `(T - 1) / T = 2/3` of all keys against *tweaked*
-- Winternitz, for the same parameter sets as in the untweaked test above.
#guard TweakedWinternitz.advTweakedWinternitz (fTweaked (0 : Fin 3) 1 Ht) sched
  (tweakedForger (w := 3) (k := 1) (c := 1) 0 1 Ht sched (by decide)) == 2 / 3
#guard TweakedWinternitz.advTweakedWinternitz (fTweaked (0 : Fin 3) 1 Ht) sched
  (tweakedForger (w := 4) (k := 2) (c := 2) 0 1 Ht sched (by decide)) == 2 / 3
#guard TweakedWinternitz.advTweakedWinternitz (fTweaked (0 : Fin 3) 1 Ht) sched
  (tweakedForger (w := 5) (k := 1) (c := 1) 0 1 Ht sched (by decide)) == 2 / 3

-- The tweaks really are bound into the chains: a forger that hashes the checksum chain
-- forward under the WRONG tweak (a constant schedule) wins only on `2/9` of all keys.
-- The step back on chain 1, however, needs no tweak at all.
#guard TweakedWinternitz.advTweakedWinternitz (fTweaked (0 : Fin 3) 1 Ht) sched
  (tweakedForger (w := 3) (k := 1) (c := 1) 0 1 Ht (fun _ _ => 0) (by decide)) == 2 / 9

-- A hash that ignores its tweak gives back plain Winternitz: same forgery rate.
#guard TweakedWinternitz.advTweakedWinternitz (fun _ : Fin 4 => f (0 : Fin 3) 1 H) sched
    (forger (w := 3) (k := 1) (c := 1) 0 1 H (by decide)) ==
  Winternitz.advWinternitz (f (0 : Fin 3) 1 H)
    (forger (w := 3) (k := 1) (c := 1) 0 1 H (by decide))

/-! ## Random XOR bitmasks (`n = 2` tag bits, `m = 1` payload bit: `T = 4`, `M = 2`) -/

open Bitmask

/-- A toy base hash on 2-bit tags and 1-bit payloads. -/
def Hb : Val 2 1 → Fin (2 ^ 1) := fun v => Fin.ofNat _ (v.1.val + v.2.val)

-- XOR on `Fin (2 ^ n)` is bitwise XOR: `11 ⊕ 01 = 10`.
#guard ((3 : Fin (2 ^ 2)) ^^^ 1) == 2

-- Over a uniformly random bitmask, the value `(STEP1, z)` entering step 1 lands in the
-- shortcut lane with probability exactly `1 / T = 1/4` …
#guard prob (fun bm₁ : Val 2 1 => (mask bm₁ ((1 : Fin (2 ^ 2)), (0 : Fin (2 ^ 1)))).1 = 1)
  == 1 / 4
-- … and so it does over a random secret and random bitmasks for steps 0 and 1
-- (all 512 sample points `((v₀, bm₀), bm₁)`) …
#guard prob (fun s : (Val 2 1 × Val 2 1) × Val 2 1 =>
  (mask s.2 (maskedF 1 2 Hb s.1.2 s.1.1)).1 = 1) == 1 / 4
-- … whereas without bitmasks the shortcut lane is hit with probability `1 - 1 / T = 3/4`.
#guard prob (fun v₀ : Val 2 1 => (f 1 2 Hb v₀).1 = 1) == 3 / 4

/-! ## Target-sum encodings (`w = 4`, `k = 4` chains, target `S = 8`) -/

open TargetSum

/-- The signed codeword `d = (2, 2, 2, 2)`. -/
def dEx : Winternitz.Msg 4 4 := fun _ => 2

#guard digitSum dEx == 8
-- There are `N = 31` codewords: digit vectors in `{0, …, 3}^4` with digit sum 8.
#guard card (Codeword 4 4 8) == 31

-- The Target-Sum Lemma, by brute force over all `31 · 31` pairs of codewords …
#guard (FinEnum.elems (α := Codeword 4 4 8 × Codeword 4 4 8)).all fun (d, d') =>
  d'.1 == d.1 || (decide (∃ i, (d'.1 i).val < (d.1 i).val) &&
    decide (∃ j, (d.1 j).val < (d'.1 j).val))
-- … and it FAILS for digit vectors with different digit sums, so the hypothesis
-- `digitSum d' = digitSum d` of `targetSum_lemma` is really needed.
#guard !(FinEnum.elems (α := Winternitz.Msg 4 2 × Winternitz.Msg 4 2)).all fun (d, d') =>
  d' == d || decide (∃ i, (d' i).val < (d i).val)

-- Hashing forward reaches exactly 1 of the 31 codewords (the signed one) …
#guard count (fun d' : Codeword 4 4 8 => forwardReachable dEx d'.1) == 1
-- … whereas the 2-tag shortcut reaches 19 of them.
#guard count (fun d' : Codeword 4 4 8 => shortcutReachable dEx d'.1) == 19

/-- `p = 2` disjoint pairs of chains in `dEx`: `(0, 2)` and `(1, 3)`.  So the hypotheses of
`shortcut_reachable_count` and `shortcut_reachable_count_three` can be met. -/
def pairsEx : SwapPairs dEx 2 where
  a := fun r => ⟨r.val, by omega⟩
  b := fun r => ⟨r.val + 2, by omega⟩
  a_inj := by decide
  b_inj := by decide
  disjoint := by decide
  back := by decide
  fwd := by decide

-- The lower bounds `2 ^ p = 4` and (as `w ≥ 4` and all digits are 2) `3 ^ p = 9`.
#guard 2 ^ 2 ≤ count (fun d' : Codeword 4 4 8 => shortcutReachable dEx d'.1)
#guard 3 ^ 2 ≤ count (fun d' : Codeword 4 4 8 => shortcutReachable dEx d'.1)

-- The search: a uniformly random codeword is a forgeable NEW codeword with probability
-- `0` by hashing forward, and `18/31 ≥ (2 ^ p - 1) / N = 3/31` with the shortcut.
#guard prob (fun d' : Codeword 4 4 8 => d'.1 ≠ dEx ∧ forwardReachable dEx d'.1) == 0
#guard prob (fun d' : Codeword 4 4 8 => d'.1 ≠ dEx ∧ shortcutReachable dEx d'.1) == 18 / 31

/-- For base `w = 3` (only `2 ^ p` applies): `d = (2, 1, 2, 1)`, target `S = 6`. -/
def dEx3 : Winternitz.Msg 3 4 := fun i => if i.val % 2 = 0 then 2 else 1

#guard count (fun d' : Codeword 3 4 6 => forwardReachable dEx3 d'.1) == 1
#guard count (fun d' : Codeword 3 4 6 => shortcutReachable dEx3 d'.1) == 6

/-- A tweak schedule for the four chains. -/
def tsSched : Fin 4 → Nat → Fin 4 := fun i s => ⟨(i.val + s) % 4, by omega⟩

/-- Does the explicit signature transformer turn the signature on `dEx` under the key `sk`
into a signature on `d'` that `Verify` accepts?  (Tweaked chains over `fTweaked`.) -/
def forged (sk : Fin 4 → Fin 3 × Fin 2) (d' : Winternitz.Msg 4 4) : Bool :=
  TargetSum.verify (fTweaked (0 : Fin 3) 1 Ht) tsSched 8
    (TargetSum.keyGen (fTweaked 0 1 Ht) tsSched 4 sk) d'
    (forgeTargetSumSig 0 (fTweaked 0 1 Ht) tsSched dEx d'
      (TargetSum.sign (fTweaked 0 1 Ht) tsSched sk dEx))

/-- A key none of whose secrets carries the tag `STEP1 = 0`. -/
def skGood : Fin 4 → Fin 3 × Fin 2 :=
  fun i => (if i.val % 2 = 0 then 1 else 2, ⟨i.val % 2, by omega⟩)

-- For this key the transformed signature verifies on every shortcut-reachable codeword:
-- one uniformly random codeword is a valid forgery on a NEW codeword with probability
-- `18/31`, against `0` by hashing forward.
#guard (FinEnum.elems (α := Codeword 4 4 8)).all fun d' =>
  !decide (shortcutReachable dEx d'.1) || forged skGood d'.1
#guard prob (fun d' : Codeword 4 4 8 => d'.1 ≠ dEx ∧ forged skGood d'.1 = true) == 18 / 31

-- Exactly `((T - 1) / T) ^ k = 16/81` of all 1296 keys have no tag `STEP1` at all …
#guard prob (fun sk : Fin 4 → Fin 3 × Fin 2 => ∀ i, (sk i).1 ≠ 0) == 16 / 81
-- … so over a uniformly random key AND a uniformly random codeword, a single trial
-- yields a valid forgery on a new codeword with probability at least `16/81 · 18/31`.
#guard 16 / 81 * (18 / 31) ≤
  prob (fun s : (Fin 4 → Fin 3 × Fin 2) × Codeword 4 4 8 =>
    s.2.1 ≠ dEx ∧ forged s.1 s.2.1 = true)

end HashBased.Sanity
