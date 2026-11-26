/-
# Axiom audit

`#print axioms thm` lists every axiom a theorem ultimately depends on.  An unfinished
proof depends on `sorryAx`; a proof that uses a user-declared axiom lists it by name; a
proof that trusts the compiler's native evaluation lists `Lean.ofReduceBool` or
`Lean.trustCompiler`.

Lean has exactly three standard axioms, all of which Mathlib uses throughout:
`propext` (propositional extensionality), `Quot.sound` (quotients) and `Classical.choice`
(classical logic).  This file

1. prints the axioms of every main theorem, and
2. **fails the build** (`#assert_standard_axioms`) if any listed theorem depends on
   anything other than those three.
-/
import HashBased
import Lean

open Lean Elab Command in
/-- `#assert_standard_axioms thm₁ thm₂ …` fails unless every listed theorem depends only
on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#assert_standard_axioms " ids:ident+ : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axioms ← collectAxioms name
    let bad := axioms.toList.filter (fun a => !allowed.contains a)
    unless bad.isEmpty do
      throwErrorAt id "{name} depends on non-standard axioms: {bad}"
  logInfo m!"OK: all {ids.size} theorems depend only on Lean's standard axioms {allowed}"

open HashBased

/-! ## 1. `#print axioms` for every main theorem -/

-- Lamport signatures
#print axioms Lamport.lamport_correct
#print axioms Lamport.lamport_reduction
-- Winternitz signatures
#print axioms Winternitz.winternitz_correct
#print axioms Winternitz.checksum_lemma
-- The STEP1 / STEP2 counterexample
#print axioms Counterexample.f_collision_resistant
#print axioms Counterexample.f_one_way
#print axioms Counterexample.lamport_over_f_secure
#print axioms Counterexample.winternitz_over_f_forgeable
-- Bonus: undetectability is not necessary
#print axioms Padded.padded_not_undetectable
#print axioms Padded.forgery_inverts_P
#print axioms Padded.winternitz_over_padded_secure

/-! ## 2. Enforced: the build fails on `sorryAx` or any non-standard axiom -/

#assert_standard_axioms
  -- main theorems
  Lamport.lamport_correct
  Lamport.lamport_reduction
  Winternitz.winternitz_correct
  Winternitz.checksum_lemma
  Counterexample.f_collision_resistant
  Counterexample.f_one_way
  Counterexample.lamport_over_f_secure
  Counterexample.winternitz_over_f_forgeable
  Padded.padded_not_undetectable
  Padded.forgery_inverts_P
  Padded.winternitz_over_padded_secure
  -- supporting theorems that are quoted in the README
  Lamport.lamport_reduction_count
  Lamport.lamportInverter_wins
  Lamport.lamportInverter_ignores_planted_secret
  Lamport.firstDiff_first
  Lamport.lamport_two_time_forgery
  Winternitz.forge_without_checksum
  Winternitz.forge_top_without_checksum
  Winternitz.sign_topMsg_reveals_checksum_secrets
  Winternitz.article_example
  Winternitz.article_parameters
  Winternitz.forgery_goes_backwards
  Winternitz.exists_digit_lt
  Counterexample.chain_first_two_steps
  Counterexample.f_second_preimage_resistant
  Counterexample.f_one_way_count
  Counterexample.forgeSig_sign
  Counterexample.forger_wins
  Counterexample.forgery_count
  Padded.padded_reduction_count
