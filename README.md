# Hash-based is not an assumption — Lean 4 proofs

Machine-checked proofs of every theorem and proof in the L2BEAT research article
[**"Hash-based is not an assumption"**](https://l2beat.com/publications/hash-based-is-not-an-assumption).

- **Zero dependencies.** Plain Lean 4, no Mathlib. `lake build` takes a few seconds.
- **No holes.** No `sorry`, no `admit`, no custom axioms, no `native_decide`. The build
  itself fails if any main theorem depends on anything but Lean's three standard axioms.
- **Exact.** Probabilities are exact rational numbers obtained by counting over finite
  sample spaces. No floating point, no asymptotics, no hidden constants.
- **Bridged to Mathlib.** An optional second package proves that the hand-written counting
  definitions equal Mathlib's, and restates the headline theorems in Mathlib's vocabulary.

## Check it yourself

```sh
# 1. Install Lean's toolchain manager (skip if you have `elan`)
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y
source ~/.elan/env

# 2. Build. The pinned toolchain (Lean 4.36.0) is downloaded automatically.
lake build
```

Expected output (0 errors, 0 warnings; the `info:` lines are the axiom audit):

```
ℹ [22/24] Built CheckAxioms
info: CheckAxioms.lean:38:0: 'HashBased.Lamport.lamport_correct' depends on axioms: [propext, Quot.sound]
info: CheckAxioms.lean:39:0: 'HashBased.Lamport.lamport_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:41:0: 'HashBased.Winternitz.winternitz_correct' depends on axioms: [propext, Quot.sound]
info: CheckAxioms.lean:42:0: 'HashBased.Winternitz.checksum_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:44:0: 'HashBased.Counterexample.f_collision_resistant' depends on axioms: [propext]
info: CheckAxioms.lean:45:0: 'HashBased.Counterexample.f_one_way' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:46:0: 'HashBased.Counterexample.lamport_over_f_secure' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:47:0: 'HashBased.Counterexample.winternitz_over_f_forgeable' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:49:0: 'HashBased.Padded.padded_not_undetectable' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:50:0: 'HashBased.Padded.forgery_inverts_P' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:51:0: 'HashBased.Padded.winternitz_over_padded_secure' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:53:0: 'HashBased.TweakedWinternitz.tweaked_winternitz_correct' depends on axioms: [propext, Quot.sound]
info: CheckAxioms.lean:54:0: 'HashBased.TweakedCounterexample.fTweaked_collision_resistant' depends on axioms: [propext]
info: CheckAxioms.lean:55:0: 'HashBased.TweakedCounterexample.fTweaked_tweaked_second_preimage_resistant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: CheckAxioms.lean:56:0: 'HashBased.TweakedCounterexample.fTweaked_tweaked_one_way' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:57:0: 'HashBased.TweakedCounterexample.tweaked_winternitz_over_fTweaked_forgeable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: CheckAxioms.lean:59:0: 'HashBased.Bitmask.bitmask_scrambles_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:60:0: 'HashBased.Bitmask.prob_shortcut_at_step_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:61:0: 'HashBased.Bitmask.unmasked_hits_shortcut' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:63:0: 'HashBased.TargetSum.targetSum_correct' depends on axioms: [propext, Quot.sound]
info: CheckAxioms.lean:64:0: 'HashBased.TargetSum.targetSum_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:65:0: 'HashBased.TargetSum.forward_reachable_count' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:66:0: 'HashBased.TargetSum.targetSum_forgery_verifies' depends on axioms: [propext, Quot.sound]
info: CheckAxioms.lean:67:0: 'HashBased.TargetSum.shortcut_reachable_count' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:68:0: 'HashBased.TargetSum.shortcut_reachable_count_three' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:69:0: 'HashBased.TargetSum.search_forward_only' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:70:0: 'HashBased.TargetSum.search_with_shortcut' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:71:0: 'HashBased.TargetSum.search_forgery_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CheckAxioms.lean:75:0: OK: all 92 theorems depend only on Lean's standard axioms [propext, Classical.choice, Quot.sound]
Build completed successfully (24 jobs).
```

`propext`, `Quot.sound` and `Classical.choice` are Lean's three standard axioms, used
throughout Mathlib. An unfinished proof would show `sorryAx`.

Lake only prints the `info:` lines when it actually compiles `CheckAxioms.lean`. To see
them again at any time, run `lake env lean CheckAxioms.lean`.

Independent text-level checks, each of which prints nothing:

```sh
grep -rnwE 'sorry|admit|native_decide' --include='*.lean' --exclude-dir=.lake .
grep -rnE  '^\s*(private |protected |noncomputable )*axiom\b' --include='*.lean' --exclude-dir=.lake .
```

## Article → Lean

All names live in the namespace `HashBased`. Files are in `HashBased/`.

### One-wayness (`OneWay.lean`)

| Article | Lean |
|---|---|
| The one-wayness game (pick `x`, give `y = f x`, attacker wins if `f x' = y`) | `owfWin` |
| Winning probability of an attacker | `advOWF` (count: `owfWins`) |
| Collision, second-preimage game | `IsCollision`, `sprWin`, `advSPR` |

### Lamport signatures (`Lamport.lean`)

| Article | Lean |
|---|---|
| `KeyGen`, `Sign`, `Verify` for `L`-bit messages | `Lamport.keyGen`, `Lamport.sign`, `Lamport.verify` |
| Honest signatures verify | **`Lamport.lamport_correct`** |
| "A Lamport key can only sign once" (mix and match two signatures) | `Lamport.lamport_two_time_forgery` |
| One-time unforgeability game (forger picks `m`, sees `σ`, outputs `m* ≠ m`) | `Lamport.Forger`, `Lamport.forgerWins`, `Lamport.advLamport` |
| The inverter, steps 1–5 (plant `y*` in a random slot, give up or sign, output `σ*` at the first differing bit) | `Lamport.lamportInverter` |
| The inverter uses `2L - 1` honest secrets | `Lamport.lamportInverter_ignores_planted_secret` |
| "`j` is the first bit where `m*` differs from `m`" | `Lamport.firstDiff`, `Lamport.firstDiff_first` |
| **Success probability `p / (2L)`** | **`Lamport.lamport_reduction`** (counting form: `Lamport.lamport_reduction_count`) |

### Winternitz signatures (`Winternitz.lean`)

| Article | Lean |
|---|---|
| `f^j(x)` | `iter` (`iter_add`, `iter_sub_iter`) |
| Checksum `C(m) = Σ (w - 1 - d_i)` in a fixed number of base-`w` digits | `Winternitz.checksum`, `Winternitz.chkDigit` |
| `KeyGen`, `Sign`, `Verify` | `Winternitz.keyGen`, `Winternitz.sign`, `Winternitz.verify` |
| Honest signatures verify | **`Winternitz.winternitz_correct`** |
| "Hashing forward is free" (no checksum ⇒ forge any message with larger digits) | `Winternitz.forge_without_checksum` |
| "Anyone could forge the all-3s message without seeing a signature at all" | `Winternitz.forge_top_without_checksum` |
| "For the all-3s message, `C(m) = 0`, so a valid signature must include the raw secret … of every checksum chain" | `Winternitz.checksum_topMsg`, `Winternitz.sign_topMsg_reveals_checksum_secrets` |
| Concrete example (`w = 4`, `m = (1, 2)`, `C = 3 = (0, 3)`, forgery `(2, 2)` needs `(0, 2)`) | `Winternitz.article_example` |
| 128 digits + 5 checksum digits = 133 chains; 64 + 3 = 67 chains | `Winternitz.article_parameters` |
| **Checksum Lemma** | **`Winternitz.checksum_lemma`** (uniform form: `Winternitz.exists_digit_lt`) |
| "Forging forces the attacker to go backwards on at least one chain" | `Winternitz.forgery_goes_backwards` |
| One-time unforgeability game for Winternitz | `Winternitz.Forger`, `Winternitz.forgerWins`, `Winternitz.advWinternitz` |

### The `STEP1` / `STEP2` counterexample (`Counterexample.lean`)

| Article | Lean |
|---|---|
| The function `f` built from any base hash `H` | `Counterexample.f` |
| Disjoint output tags (shortcut lane, normal lane) | `Counterexample.f_shortcut`, `Counterexample.f_normal` |
| "A free step back at position 2": `v₀ → (STEP1, z) → (STEP2, z)` | `Counterexample.chain_first_two_steps` |
| **Claim 1, collision resistance** | **`Counterexample.f_collision_resistant`** |
| (second-preimage resistance, used in "Scope of the proof") | `Counterexample.f_second_preimage_resistant` |
| **Claim 1, one-wayness: `ε + 2^-128`** | **`Counterexample.f_one_way`** (reduction: `reduceToH`; counting form: `f_one_way_count`) |
| **"Lamport built from `f` is secure": `2L · (ε + 2^-128)`** | **`Counterexample.lamport_over_f_secure`** |
| Attack step 1: `m = (2, w-1, …, w-1)`, `C(m) = w - 3` | `Counterexample.mQuery`, `Counterexample.checksum_mQuery` |
| Attack step 3: `m* = (1, w-1, …, w-1)`, `σ₁* = (STEP1, z)`, lowest checksum component hashed forward once | `Counterexample.mForge`, `Counterexample.forgeSig`, `Counterexample.forger` |
| Verification of the forgery | `Counterexample.forgeSig_sign`, `Counterexample.forgery_verifies` |
| **Claim 2: forgery with probability `1 - 2^-128` for every `w ≥ 3`** | **`Counterexample.winternitz_over_f_forgeable`** (counting form: `forgery_count`) |

### Bonus: "Scope of the proof" (`UndetectabilityNotNecessary.lean`)

"A one-way permutation padded with a fixed `0` bit fails undetectability, yet still
prevents forging a new Winternitz message."

| Article | Lean |
|---|---|
| The padded permutation `(b, x) ↦ (0, P x)` | `Padded.padded` |
| It fails undetectability (first-bit distinguisher, advantage exactly `1/2`) | **`Padded.padded_not_undetectable`** |
| Any forgery on a new message contains an iterated `P`-preimage of a revealed chain value | **`Padded.forgery_inverts_P`** |
| It still prevents forging: `Adv ≤ (k + c)(w - 1) · Adv_OWF(P)` | **`Padded.winternitz_over_padded_secure`** (inverter: `Padded.paddedInverter`) |

### Tweaks and target-sum encodings (`TweaksAndTargetSum.lean`)

"Tweaks let proofs drop full collision resistance in favor of tweaked second-preimage
resistance, yet tweaks fed in as hash inputs, as in SPHINCS+ and the lean specs, still fall
to the same 2-tag shortcut, though random XOR bitmasks, as in RFC 8391, scramble the tag.
Target-sum encoding turns the single-shot forgery into a search, yet free backward steps
still sharply degrade security."

**Tweaks fed in as hash inputs** (namespaces `TweakedWinternitz`, `TweakedCounterexample`)

| Article | Lean |
|---|---|
| A tweakable hash `Th : τ → X → X` and a chain whose step `s` uses the tweak `t s` | `tweakedIter` (`tweakedIter_add`, `tweakedIter_sub_iter`; `tweakedIter_const`: a hash that ignores its tweak gives `iter f`) |
| Winternitz with a tweak for every chain and every step | `TweakedWinternitz.keyGen`, `sign`, `verify`, **`TweakedWinternitz.tweaked_winternitz_correct`** (`keyGen_const`, `sign_const`, `verify_const`: a hash that ignores its tweak gives `Winternitz.*`) |
| One-time unforgeability game with tweaks | `TweakedWinternitz.Forger`, `forgerWins`, `advTweakedWinternitz` |
| Tweaked one-wayness and second-preimage games (uniformly random tweak, given to the attacker) | `tweakedOwfWin`, `advTweakedOWF`, `tweakedSprWin`, `advTweakedSPR` (`tweakedOwfWin_iff`, `tweakedSprWin_iff`: tweak by tweak they are the plain games) |
| The 2-tag hash with the tweak fed into the base hash `H` | `TweakedCounterexample.fTweaked` (`fTweaked_eq_f`: under each tweak it is `f` over `H (tw, ·)`) |
| It is collision-resistant under every tweak | **`fTweaked_collision_resistant`** (across tweaks: `fTweaked_cross_tweak_collision`) |
| "tweaked second-preimage resistance" | `fTweaked_second_preimage_resistant` (every fixed tweak), **`fTweaked_tweaked_second_preimage_resistant`** (random tweak) |
| Tweaked one-wayness, `ε + 2^-128` | `fTweaked_one_way` (every fixed tweak), **`fTweaked_tweaked_one_way`** (random tweak; reduction: `reduceToHTweaked`; counting form: `fTweaked_tweaked_one_way_count`) |
| The free step back survives any tweaks | `tweaked_chain_first_two_steps` |
| The attack: same messages, tag swapped back, checksum hashed forward under its public tweak | `tweakedForgeSig`, `tweakedForger`, `tweakedForgeSig_sign`, `tweaked_forgery_verifies` |
| **"still fall to the same 2-tag shortcut": forgery with probability `1 - 2^-128` for every tweak schedule and every `w ≥ 3`** | **`tweaked_winternitz_over_fTweaked_forgeable`** (counting form: `tweaked_forgery_count`) |

**Random XOR bitmasks** (namespace `Bitmask`)

| Article | Lean |
|---|---|
| XOR of `n`-bit strings | Lean's `^^^` on `Fin (2 ^ n)` (`Bitmask.xor_val`: bitwise XOR of the numbers; `xor_eq_bitVec_xor`: the XOR of `BitVec n`; `xor_eq_iff`) |
| A chain step `v ↦ f (v ⊕ bm)` with its own bitmask | `Bitmask.mask`, `Bitmask.maskedF` (chains: `tweakedIter (maskedF …) bm`) |
| Step 0 from a secret in the normal lane still outputs `v₁ = (STEP1, z)` | `masked_step_normal`, `masked_chain_first_two_steps` |
| At step 1 the shortcut lane is hit iff the tag half of the bitmask is `0` | `mask_hits_shortcut_iff` |
| Otherwise step 1 applies `H`: position 2 is not `(STEP2, z)` | `masked_step_normal`, `masked_step_shortcut`, `masked_chain_first_two_steps` |
| **"random XOR bitmasks … scramble the tag": the shortcut lane is hit with probability exactly `1 / 2^n`** | **`bitmask_scrambles_tag`**, `prob_mask_tag` (any value, any target tag), **`prob_shortcut_at_step_one`** (random secret and bitmasks) |
| Without bitmasks: exactly `1 - 1 / T` | `unmasked_hits_shortcut` |

**Target-sum encodings** (namespace `TargetSum`)

| Article | Lean |
|---|---|
| A codeword: `k` base-`w` digits that sum to the target `S`; no checksum chains | `TargetSum.digitSum`, `TargetSum.Codeword` |
| `KeyGen`, `Sign`, `Verify` | `TargetSum.keyGen`, `sign`, `verify`, **`targetSum_correct`** (`verify_const_eq_winternitz_verify`: it is `Winternitz.verify` with `c = 0` plus the sum check) |
| **Target-Sum Lemma** (analogue of the Checksum Lemma) | **`targetSum_lemma`** |
| Hashing forward reaches no other codeword | `forwardReachable`, `forward_only_no_new_codeword`, **`forward_reachable_count`** (exactly 1 codeword, 0 new ones), `forgery_goes_backwards` |
| Reachable with the free step back `2 → 1` | `shortcutReachable` |
| The explicit signature transformer; every shortcut-reachable codeword is forgeable | `forgeTargetSumSig`, `forgeTargetSumSig_sign`, **`targetSum_forgery_verifies`** (tweaked `fTweaked`), `targetSum_forgery_verifies_plain` (plain `f`), `count_all_good_keys` |
| `p` disjoint pairs of chains, one at digit `2` and one below the top | `SwapPairs` |
| **"free backward steps still sharply degrade security": at least `2^p` forgeable codewords instead of 1** | **`shortcut_reachable_count`**, `shortcut_forgeries_count` (`2^p - 1` new ones), **`shortcut_reachable_count_three`** (`3^p` if both chains sit at digit `2` and `w ≥ 4`) |
| **"turns the single-shot forgery into a search"**: one uniformly random codeword per trial | **`search_forward_only`** (`1 / N`, and `0` for a new codeword), **`search_with_shortcut`** (`≥ 2^p / N`), **`search_forgery_probability`** (`≥ (2^p - 1) / N` for a new codeword with a signature that verifies) |

## The main statements

As they appear in the source, with implicit variables omitted and namespaces spelled out.

```lean
-- Lamport is one-time unforgeable if f is one-way, with loss exactly 2L.
theorem Lamport.lamport_reduction (f : α → β) (F : Lamport.Forger R α β L) :
    advLamport f F ≤ 2 * (L : Rat) * advOWF f (lamportInverter f F)

-- Checksum Lemma.
theorem Winternitz.checksum_lemma (hkc : k * (w - 1) < w ^ c) (m m' : Msg w k) (hne : m' ≠ m) :
    (∃ i, m' i < m i) ∨ (∃ j : Fin c, chkDigit m' j < chkDigit m j)

-- Claim 1a: every collision of f is a collision of H.
theorem Counterexample.f_collision_resistant (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (a b : Fin T × Fin M) (hcol : IsCollision (f STEP1 STEP2 H) a b) :
    IsCollision H a b ∧ a.1 ≠ STEP1 ∧ b.1 ≠ STEP1

-- Claim 1b: f is one-way if H is, up to 1/T.
theorem Counterexample.f_one_way (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (A : R → Fin T × Fin M → Fin T × Fin M) :
    advOWF (f STEP1 STEP2 H) A ≤ advOWF H (reduceToH STEP1 A) + 1 / (T : Rat)

-- Corollary: Lamport over f is secure.
theorem Counterexample.lamport_over_f_secure (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (F : Lamport.Forger R (Fin T × Fin M) (Fin T × Fin M) L) :
    Lamport.advLamport (f STEP1 STEP2 H) F ≤
      2 * (L : Rat) *
        (advOWF H (reduceToH STEP1 (Lamport.lamportInverter (f STEP1 STEP2 H) F)) + 1 / (T : Rat))

-- Claim 2: Winternitz over f is forgeable for every w ≥ 3, for every base hash H.
theorem Counterexample.winternitz_over_f_forgeable (H : Fin T × Fin M → Fin M) (hw : 3 ≤ w)
    (hk : 0 < k) (hM : 0 < M) :
    mForge (k := k) hw ≠ mQuery hw ∧
    (∀ sk : Chains (Fin T × Fin M) k c, (sk.1 ⟨0, hk⟩).1 ≠ STEP1 →
      verify (f STEP1 STEP2 H) (keyGen (f STEP1 STEP2 H) w sk) (mForge hw)
        (forgeSig STEP1 STEP2 H (sign (f STEP1 STEP2 H) sk (mQuery hw))) = true) ∧
    1 - 1 / (T : Rat) ≤
      advWinternitz (f STEP1 STEP2 H) (forger (k := k) (c := c) STEP1 STEP2 H hw)
```

Tweaks and target-sum encodings:

```lean
-- The 2-tag hash with the tweak fed into the base hash H.
def TweakedCounterexample.fTweaked (STEP1 STEP2 : Fin T) (H : τ × (Fin T × Fin M) → Fin M)
    (tw : τ) (v : Fin T × Fin M) : Fin T × Fin M :=
  if v.1 = STEP1 then (STEP2, v.2) else (STEP1, H (tw, v))

-- Under every tweak, every collision of fTweaked is a collision of H.
theorem TweakedCounterexample.fTweaked_collision_resistant (hne : STEP1 ≠ STEP2)
    (H : τ × (Fin T × Fin M) → Fin M) (tw : τ) (a b : Fin T × Fin M)
    (hcol : IsCollision (fTweaked STEP1 STEP2 H tw) a b) :
    IsCollision H (tw, a) (tw, b) ∧ a.1 ≠ STEP1 ∧ b.1 ≠ STEP1

-- Tweaked second-preimage resistance and tweaked one-wayness (uniformly random tweak).
theorem TweakedCounterexample.fTweaked_tweaked_second_preimage_resistant (hne : STEP1 ≠ STEP2)
    (H : τ × (Fin T × Fin M) → Fin M) (A : R → τ → Fin T × Fin M → Fin T × Fin M) :
    advTweakedSPR (fTweaked STEP1 STEP2 H) A ≤ advTweakedSPR (fun tw v => H (tw, v)) A

theorem TweakedCounterexample.fTweaked_tweaked_one_way (hne : STEP1 ≠ STEP2)
    (H : τ × (Fin T × Fin M) → Fin M) (A : R → τ → Fin T × Fin M → Fin T × Fin M) :
    advTweakedOWF (fTweaked STEP1 STEP2 H) A ≤
      advTweakedOWF (fun tw v => H (tw, v)) (reduceToHTweaked STEP1 A) + 1 / (T : Rat)

-- Tweaked Winternitz over fTweaked is forgeable, for every tweak schedule t and every w ≥ 3.
theorem TweakedCounterexample.tweaked_winternitz_over_fTweaked_forgeable
    (H : τ × (Fin T × Fin M) → Fin M) (t : ChainIx k c → Nat → τ) (hw : 3 ≤ w) (hk : 0 < k)
    (hM : 0 < M) :
    mForge (k := k) hw ≠ mQuery hw ∧
    (∀ sk : Chains (Fin T × Fin M) k c, (sk.1 ⟨0, hk⟩).1 ≠ STEP1 →
      verify (fTweaked STEP1 STEP2 H) t (keyGen (fTweaked STEP1 STEP2 H) t w sk) (mForge hw)
        (tweakedForgeSig STEP1 STEP2 H t w
          (sign (fTweaked STEP1 STEP2 H) t sk (mQuery hw))) = true) ∧
    1 - 1 / (T : Rat) ≤
      advTweakedWinternitz (fTweaked STEP1 STEP2 H) t (tweakedForger STEP1 STEP2 H t hw)

-- Random XOR bitmasks scramble the tag.  Val n m = Fin (2 ^ n) × Fin (2 ^ m),
-- mask bm v = (v.1 ^^^ bm.1, v.2 ^^^ bm.2), maskedF STEP1 STEP2 H bm v = f STEP1 STEP2 H (mask bm v).
theorem Bitmask.bitmask_scrambles_tag (STEP1 STEP2 : Fin (2 ^ n)) (H : Val n m → Fin (2 ^ m))
    (z : Fin (2 ^ m)) :
    (∀ bm₁ : Val n m, (mask bm₁ (STEP1, z)).1 = STEP1 ↔ bm₁.1 = 0) ∧
    (∀ bm₁ : Val n m, bm₁.1 ≠ 0 →
      maskedF STEP1 STEP2 H bm₁ (STEP1, z) = (STEP1, H (mask bm₁ (STEP1, z)))) ∧
    prob (fun bm₁ : Val n m => (mask bm₁ (STEP1, z)).1 = STEP1) = 1 / ((2 ^ n : Nat) : Rat)

-- Target-Sum Lemma.
theorem TargetSum.targetSum_lemma (d d' : Msg w k) (hsum : digitSum d' = digitSum d)
    (hne : d' ≠ d) :
    (∃ i, (d' i).val < (d i).val) ∧ (∃ j, (d j).val < (d' j).val)

-- Hashing forward reaches exactly one codeword, the signed one.
theorem TargetSum.forward_reachable_count (d : Msg w k) (S : Nat) (hd : digitSum d = S) :
    count (fun d' : Msg w k => digitSum d' = S ∧ forwardReachable d d') = 1 ∧
    count (fun d' : Msg w k => digitSum d' = S ∧ d' ≠ d ∧ forwardReachable d d') = 0

-- With the 2-tag shortcut every shortcut-reachable codeword is forgeable.
-- shortcutReachable d d' = ∀ i, (d i).val ≤ (d' i).val ∨ ((d i).val = 2 ∧ (d' i).val = 1)
theorem TargetSum.targetSum_forgery_verifies (H : τ × (Fin T × Fin M) → Fin M)
    (t : Fin k → Nat → τ) (S : Nat) (sk : Fin k → Fin T × Fin M) (d d' : Msg w k)
    (hS : digitSum d' = S) (hreach : shortcutReachable d d')
    (hgood : ∀ i, (d' i).val < (d i).val → (sk i).1 ≠ STEP1) :
    verify (fTweaked STEP1 STEP2 H) t S (keyGen (fTweaked STEP1 STEP2 H) t w sk) d'
      (forgeTargetSumSig STEP1 (fTweaked STEP1 STEP2 H) t d d'
        (sign (fTweaked STEP1 STEP2 H) t sk d)) = true

-- p disjoint pairs of chains give at least 2 ^ p shortcut-reachable codewords.
theorem TargetSum.shortcut_reachable_count (d : Msg w k) (S : Nat) (hd : digitSum d = S)
    (P : SwapPairs d p) :
    2 ^ p ≤ count (fun d' : Msg w k => digitSum d' = S ∧ shortcutReachable d d')

-- The search: one uniformly random codeword.  Hashing forward: 1 / N, and 0 for a new one.
theorem TargetSum.search_forward_only (d : Msg w k) (S : Nat) (hd : digitSum d = S) :
    prob (fun d' : Codeword w k S => forwardReachable d d'.1) = 1 / (card (Codeword w k S) : Rat) ∧
    prob (fun d' : Codeword w k S => d'.1 ≠ d ∧ forwardReachable d d'.1) = 0

-- With the shortcut: a new codeword with a signature that verifies, at least (2 ^ p - 1) / N.
theorem TargetSum.search_forgery_probability (H : τ × (Fin T × Fin M) → Fin M)
    (t : Fin k → Nat → τ) (sk : Fin k → Fin T × Fin M) (d : Msg w k) (S : Nat)
    (hd : digitSum d = S) (P : SwapPairs d p) (hgood : ∀ i, (d i).val = 2 → (sk i).1 ≠ STEP1) :
    ((2 ^ p - 1 : Nat) : Rat) / (card (Codeword w k S) : Rat) ≤
      prob (fun d' : Codeword w k S => d'.1 ≠ d ∧
        verify (fTweaked STEP1 STEP2 H) t S (keyGen (fTweaked STEP1 STEP2 H) t w sk) d'.1
          (forgeTargetSumSig STEP1 (fTweaked STEP1 STEP2 H) t d d'.1
            (sign (fTweaked STEP1 STEP2 H) t sk d)) = true)
```

With the article's `T = 2^128` and `M = 2^256`, `1 / T` is `2^-128`. Nothing in the proofs
depends on these sizes: every statement holds for all `T`, `M`, `L`, `w`, `k`, `c`.

## Why trust the definitions

A proof is only as meaningful as the definitions in its statement. Here is what a reader
has to trust, and what backs it up.

1. **The cryptographic definitions are the article's, and there is no library to borrow
   them from.** Mathlib contains no cryptography. The schemes and games are transcribed
   line by line from the article and are short: `owfWin` (1 line), `Lamport.keyGen` /
   `sign` / `verify` (1 line each), `Lamport.forgerWins` (2 lines), `Winternitz.checksum` /
   `chkDigit` / `keyGen` / `sign` / `verify` (1–3 lines each), `Counterexample.f`
   (1 line). The tweak and target-sum file adds `tweakedIter` (2 lines),
   `tweakedOwfWin` / `tweakedSprWin` (1 line each), `TweakedWinternitz.keyGen` / `sign` /
   `verify` (2–3 lines each), `fTweaked` (1 line), `Bitmask.mask` / `maskedF` (1 line
   each), `TargetSum.digitSum` / `keyGen` / `sign` / `verify` (1–2 lines each),
   `forwardReachable` / `shortcutReachable` (1 line each), `forgeTargetSumSig` (3 lines)
   and `SwapPairs` (7 fields). To audit the result, read these and the theorem statements
   above. The proofs need not be read: Lean checks them.

   The new definitions are tied back to the old ones by theorems, so they are not a
   second, independent model: a hash that ignores its tweak gives the plain chains and
   the plain Winternitz scheme (`tweakedIter_const`, `TweakedWinternitz.keyGen_const` /
   `sign_const` / `verify_const`); the tweaked games are the plain games tweak by tweak
   (`tweakedOwfWin_iff`, `tweakedSprWin_iff`); under each tweak `fTweaked` is the
   article's `f` (`fTweaked_eq_f`); target-sum verification is `Winternitz.verify` with
   no checksum chains plus the sum check (`TargetSum.verify_const_eq_winternitz_verify`);
   and the bitmask XOR is Lean's own `^^^` on `Fin (2 ^ n)`, equal to the XOR of `BitVec n`
   (`Bitmask.xor_eq_bitVec_xor`).

2. **The counting layer equals Mathlib's.** The core defines its own finite types and
   uniform probability (`Counting.lean`) so that it has no dependencies. The optional
   package [`mathlib-bridge/`](mathlib-bridge/MathlibBridge.lean) proves that each of these
   is the established Mathlib notion:

   | Core definition | Mathlib notion | Bridge theorem |
   |---|---|---|
   | `card α` | `Fintype.card α` | `Bridge.card_eq` |
   | `count p` | `(Finset.univ.filter p).card`, `Fintype.card {a // p a}` | `Bridge.count_eq`, `Bridge.count_eq_card_subtype` |
   | `prob p` | `#{ω \| p ω} / #Ω`; measure of `{ω \| p ω}` under `Measure.uniformOfFinset Finset.univ` | `Bridge.prob_eq`, `Bridge.prob_eq_uniformOfFinset` |
   | `iter f n` | `f^[n]` | `Bridge.iter_eq_iterate` |
   | `finSum n g` | `∑ i : Fin n, g i` | `Bridge.finSum_eq_sum` |
   | `chkDigit m j` | `(Nat.digits w (C m)).getD j 0` | `Bridge.chkDigit_eq_digits` |
   | `tweakedIter (fun _ => f) t s n` | `f^[n]` | `Bridge.tweakedIter_const_eq_iterate` |
   | `TargetSum.digitSum d` | `∑ i, (d i : ℕ)` | `Bridge.digitSum_eq_sum` |
   | `card (TargetSum.Codeword w k S)` | `Fintype.card {d // ∑ i, (d i : ℕ) = S}` | `Bridge.card_codeword` |

   It then restates the headline theorems for arbitrary Mathlib `Fintype`s
   (`Bridge.lamport_reduction`, `Bridge.f_one_way`, `Bridge.lamport_over_f_secure`,
   `Bridge.winternitz_over_f_forgeable`, `Bridge.winternitz_over_padded_secure` with
   `P : Equiv.Perm (Fin M)`).

   `TweaksAndTargetSum.lean` uses the same `card`, `count`, `prob` and `finSum`. Its one
   new finite type is the subtype `{a // p a}` behind `TargetSum.Codeword`, with
   `card {a // p a} = count p` (`card_subtype`). Its headline theorems are restated too
   (`Bridge.fTweaked_tweaked_second_preimage_resistant`, `Bridge.fTweaked_tweaked_one_way`,
   `Bridge.tweaked_winternitz_over_fTweaked_forgeable`, `Bridge.bitmask_scrambles_tag`,
   `Bridge.search_forward_only`, `Bridge.search_forgery_probability`).

   ```sh
   cd mathlib-bridge
   lake exe cache get    # downloads prebuilt Mathlib (several GB)
   lake build            # 0 errors, 0 warnings; prints its own axiom audit
   ```

3. **The definitions are executable and tested.** [`SanityChecks.lean`](SanityChecks.lean)
   runs them on toy instances small enough to enumerate completely, and the build fails
   if a check is false. Examples: the identity function has `advOWF = 1` and a 4-element
   permutation has `advOWF = 1/4` against a blind guess; the explicit Winternitz forger
   wins on exactly `2/3 = (T - 1)/T` of all keys for `T = 3`; the Checksum Lemma holds for
   all 256 message pairs with the proper width and fails when the width hypothesis is
   violated. For tweaks, bitmasks and target sums: the tweaked forger wins on exactly
   `2/3` of all keys under a schedule that changes the tweak at every step, and on only
   `2/9` if it hashes forward under the wrong tweak; a random bitmask sends step 1 to the
   shortcut lane with probability exactly `1/4 = 1/T` (for `T = 4`), against `3/4`
   without bitmasks; and for `w = 4`, four chains and the signed codeword `(2, 2, 2, 2)`,
   hashing forward reaches 1 of the `N = 31` codewords while the shortcut reaches 19, so
   a random codeword is a valid forgery on a new codeword with probability `18/31`
   instead of `0`. These are tests run by Lean's interpreter, not proofs.

4. **The axiom audit is enforced.** `CheckAxioms.lean` fails the build if a listed theorem
   depends on `sorryAx`, a custom axiom, or the compiler.

## Modelling choices

- **Bit strings are finite types.** `{0,1}^128` is `Fin T` and `{0,1}^256` is `Fin M`.
  The secret/payload domains of Lamport and of the one-wayness game are arbitrary finite
  types.
- **Probability is exact counting.** A game's sample space is a finite type with the
  uniform distribution, and `prob p = count p / card Ω` is a rational number. Each
  quantitative theorem also has a division-free counting form (e.g.
  `lamportWins f F * card α ≤ owfWins f (lamportInverter f F)`).
- **Adversaries are arbitrary functions with random coins.** A forger or inverter takes
  coins `r : R` from any finite type `R`; deterministic adversaries are `R = Unit`. The
  theorems hold for every adversary, with no restriction on its computation.
- **Running time is not modelled.** "`(t, ε)`-one-way" quantifies over attackers of
  running time `t`, and Lean functions carry no running time. Instead each reduction is
  an explicit black-box program (`lamportInverter`, `reduceToH`, `paddedInverter`) and the
  theorem relates its advantage to the adversary's. That the reduction costs about one
  run of the adversary is read off its definition.
- **The Lamport inverter's coins** are a slot `(i, b)` and a full table of `2L` secrets, of
  which the entry at the planted slot is provably never read
  (`lamportInverter_ignores_planted_secret`). This keeps the sample space a plain product
  and does not change any probability.
- **Checksum digits** are indexed least significant first (`chkDigit m 0` is the lowest
  digit). The article writes the most significant digit first.
- **Claim 2 is proven under weaker hypotheses than stated in the article.** It needs
  `w ≥ 3`, `k ≥ 1` and a non-empty payload space, and no assumption on the number `c` of
  checksum digits. It therefore covers every proper parameter set
  (`c ≥ 1`, `k (w - 1) < w ^ c`).
- **Tweaks.** A tweakable hash is any `Th : τ → X → X` for an arbitrary type `τ` of
  tweaks (in SPHINCS+ and the lean specs: the public seed and the address of the hash
  call). A tweak schedule `t` assigns a tweak to every chain and every step. It is
  arbitrary and public, and `tweaked_winternitz_over_fTweaked_forgeable` holds for every
  schedule, including one that never repeats a tweak. The collision, second-preimage and
  one-wayness statements about `fTweaked` are single-target, and each is proven twice: for
  every fixed tweak (so also for a tweak the attacker chooses) and for a uniformly random
  tweak. Collisions *across* tweaks are covered for distinct inputs
  (`fTweaked_cross_tweak_collision`). The same input under two different tweaks does
  collide in the shortcut lane; the tweaked notions above all fix one tweak.
- **Bitmasks.** Bit strings stay `Fin (2 ^ n)`, with `T = 2 ^ n` tags and `M = 2 ^ m`
  payloads, and XOR is Lean's `^^^`. A bitmask covers the whole value, tag and payload.
  Bitmasks are uniformly random and independent, as in the original WOTS+ paper; RFC 8391
  derives them from a public seed with a PRF, and also keys each hash call, which is
  omitted here. The result is about the shortcut lane only: over a random bitmask, step
  1 skips `H` with probability exactly `1 / 2 ^ n` instead of `1 - 1 / T`. It is not a
  security proof for WOTS+ over `f`.
- **Target sums.** `TargetSum.verify` takes the digit vector `d` and checks that its
  digits sum to `S`. The message hash that produces `d` is not part of the scheme's
  definition; it appears only in the search experiment, as an ideal encoder that returns
  a uniformly random codeword on every fresh message (`prob` over the finite type
  `Codeword w k S`). "Probability `0` by hashing forward" is a statement about the
  generic attack that only hashes forward, not about every attacker; the structural
  fact for every attacker is `forgery_goes_backwards`. The bound `2 ^ p` counts only the
  moves "one step back `2 → 1` on one chain, one step forward on another" along `p`
  disjoint pairs, so it is a lower bound: in the toy instance above it gives 4 (and
  `3 ^ p = 9`) where the true count is 19. The forgery theorems are stated for one key at
  a time, under the condition that the secrets of the stepped-back chains do not carry
  tag `STEP1`; exactly a `((T - 1) / T) ^ k` fraction of all keys satisfies it on every
  chain (`count_all_good_keys`).

## Not formalized

The article's statements that are not mathematical claims proven in the article:

- the cited results that signatures exist iff one-way functions exist (Rompel) and the
  remarks on `P ≠ NP`;
- bit-security arithmetic ("9 bits of security", "~119 bits");
- the standard-model Winternitz proof from undetectability (cited, not proven in the
  article); the bonus proves only the article's remark that undetectability is not
  necessary;
- the security proofs of WOTS+, SPHINCS+, `leanXMSS` and `leanSPHINCS` for honest hashes,
  and the multi-target tweakable-hash notions they use (the repository proves the
  single-target tweaked notions for `fTweaked`, and the attacks);
- the message hash of the target-sum schemes (modelled as a uniformly random codeword per
  trial) and the concrete parameter sets of `leanXMSS` and `leanSPHINCS`;
- the section on Ethereum's PQ stack.

## Layout

```
HashBased/Counting.lean                     finite types, exact counting, exact probability
HashBased/OneWay.lean                       the one-wayness game
HashBased/Lamport.lean                      Lamport signatures, the 1/(2L) reduction
HashBased/Winternitz.lean                   Winternitz signatures, the Checksum Lemma
HashBased/Counterexample.lean               the STEP1/STEP2 hash: Claims 1 and 2
HashBased/UndetectabilityNotNecessary.lean  bonus: the padded permutation
HashBased/TweaksAndTargetSum.lean           tweaks, XOR bitmasks, target-sum encodings
CheckAxioms.lean                            #print axioms + enforced axiom audit
SanityChecks.lean                           executable tests on toy instances
mathlib-bridge/                             optional: equivalence with Mathlib's definitions
```
