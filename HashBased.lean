/-
# Hash-based is not an assumption — formal proofs

Machine-checked proofs of every mathematical statement in the L2BEAT research article
"Hash-based is not an assumption".  Zero dependencies: plain Lean 4, no Mathlib.

* `HashBased.Counting`  — finite types, exact counting, exact rational probabilities
* `HashBased.OneWay`    — the one-wayness game
* `HashBased.Lamport`   — Lamport signatures and the `1 / (2L)` reduction to one-wayness
* `HashBased.Winternitz` — Winternitz signatures and the Checksum Lemma
* `HashBased.Counterexample` — the `STEP1` / `STEP2` hash: collision-resistant and
  one-way, Lamport over it is secure, Winternitz over it is forgeable
* `HashBased.UndetectabilityNotNecessary` — bonus: Winternitz over a padded one-way
  permutation is secure although undetectability fails
-/
import HashBased.Counting
import HashBased.OneWay
import HashBased.Lamport
import HashBased.Winternitz
import HashBased.Counterexample
import HashBased.UndetectabilityNotNecessary
