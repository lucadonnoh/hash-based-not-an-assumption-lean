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

end HashBased.Sanity
