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
-- Tweaks fed in as hash inputs
#print axioms TweakedWinternitz.tweaked_winternitz_correct
#print axioms TweakedCounterexample.fTweaked_collision_resistant
#print axioms TweakedCounterexample.fTweaked_tweaked_second_preimage_resistant
#print axioms TweakedCounterexample.fTweaked_tweaked_one_way
#print axioms TweakedCounterexample.tweaked_winternitz_over_fTweaked_forgeable
-- Random XOR bitmasks
#print axioms Bitmask.bitmask_scrambles_tag
#print axioms Bitmask.prob_shortcut_at_step_one
#print axioms Bitmask.unmasked_hits_shortcut
-- Target-sum encodings
#print axioms TargetSum.targetSum_correct
#print axioms TargetSum.targetSum_lemma
#print axioms TargetSum.forward_reachable_count
#print axioms TargetSum.targetSum_forgery_verifies
#print axioms TargetSum.shortcut_reachable_count
#print axioms TargetSum.shortcut_reachable_count_three
#print axioms TargetSum.search_forward_only
#print axioms TargetSum.search_with_shortcut
#print axioms TargetSum.search_forgery_probability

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
  TweakedWinternitz.tweaked_winternitz_correct
  TweakedCounterexample.fTweaked_collision_resistant
  TweakedCounterexample.fTweaked_tweaked_second_preimage_resistant
  TweakedCounterexample.fTweaked_tweaked_one_way
  TweakedCounterexample.tweaked_winternitz_over_fTweaked_forgeable
  Bitmask.bitmask_scrambles_tag
  Bitmask.prob_shortcut_at_step_one
  Bitmask.unmasked_hits_shortcut
  TargetSum.targetSum_correct
  TargetSum.targetSum_lemma
  TargetSum.forward_reachable_count
  TargetSum.targetSum_forgery_verifies
  TargetSum.shortcut_reachable_count
  TargetSum.shortcut_reachable_count_three
  TargetSum.search_forward_only
  TargetSum.search_with_shortcut
  TargetSum.search_forgery_probability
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
  -- tweaks, bitmasks and target sums: supporting theorems
  count_fiber
  count_subtype
  card_subtype
  count_tuple_all
  finSum_image_indicator
  tweakedIter_add
  tweakedIter_sub_iter
  tweakedIter_const
  tweakedOwfWin_iff
  tweakedSprWin_iff
  TweakedWinternitz.keyGen_const
  TweakedWinternitz.sign_const
  TweakedWinternitz.verify_const
  TweakedCounterexample.fTweaked_eq_f
  TweakedCounterexample.tweaked_chain_first_two_steps
  TweakedCounterexample.fTweaked_cross_tweak_collision
  TweakedCounterexample.fTweaked_second_preimage_resistant
  TweakedCounterexample.fTweaked_one_way
  TweakedCounterexample.fTweaked_tweaked_one_way_count
  TweakedCounterexample.tweakedForgeSig_sign
  TweakedCounterexample.tweaked_forgery_verifies
  TweakedCounterexample.tweakedForger_wins
  TweakedCounterexample.tweaked_forgery_count
  Bitmask.xor_val
  Bitmask.xor_eq_bitVec_xor
  Bitmask.xor_eq_iff
  Bitmask.mask_tag_eq_iff
  Bitmask.mask_hits_shortcut_iff
  Bitmask.masked_step_normal
  Bitmask.masked_step_shortcut
  Bitmask.masked_chain_first_two_steps
  Bitmask.count_mask_tag
  Bitmask.prob_mask_tag
  TargetSum.forward_only_no_new_codeword
  TargetSum.keyGen_const
  TargetSum.sign_const
  TargetSum.verify_const
  TargetSum.verify_const_eq_winternitz_verify
  TargetSum.forgery_goes_backwards
  TargetSum.forgeTargetSumSig_sign
  TargetSum.targetSum_forgery_verifies_plain
  TargetSum.count_all_good_keys
  TargetSum.digitSum_pairMove
  TargetSum.shortcutReachable_pairMove
  TargetSum.shortcut_forgeries_count
