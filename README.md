# Hash-based is not an assumption — Lean 4 proofs

Machine-checked proofs of every theorem and proof in the L2BEAT research article
**"Hash-based is not an assumption"**
(`packages/frontend/src/content/other-publications/hash-based-is-not-an-assumption.md`).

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
ℹ [20/22] Built CheckAxioms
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
info: CheckAxioms.lean:55:0: OK: all 30 theorems depend only on Lean's standard axioms [propext, Classical.choice, Quot.sound]
Build completed successfully (22 jobs).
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
   (1 line). To audit the result, read these and the theorem statements above. The proofs
   need not be read: Lean checks them.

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

   It then restates the headline theorems for arbitrary Mathlib `Fintype`s
   (`Bridge.lamport_reduction`, `Bridge.f_one_way`, `Bridge.lamport_over_f_secure`,
   `Bridge.winternitz_over_f_forgeable`, `Bridge.winternitz_over_padded_secure` with
   `P : Equiv.Perm (Fin M)`).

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
   violated. These are tests run by Lean's interpreter, not proofs.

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

## Not formalized

The article's statements that are not mathematical claims proven in the article:

- the cited results that signatures exist iff one-way functions exist (Rompel) and the
  remarks on `P ≠ NP`;
- bit-security arithmetic ("9 bits of security", "~119 bits");
- the standard-model Winternitz proof from undetectability (cited, not proven in the
  article); the bonus proves only the article's remark that undetectability is not
  necessary;
- the remarks on tweaks and target-sum encodings, and the section on Ethereum's PQ stack.

## Layout

```
HashBased/Counting.lean                     finite types, exact counting, exact probability
HashBased/OneWay.lean                       the one-wayness game
HashBased/Lamport.lean                      Lamport signatures, the 1/(2L) reduction
HashBased/Winternitz.lean                   Winternitz signatures, the Checksum Lemma
HashBased/Counterexample.lean               the STEP1/STEP2 hash: Claims 1 and 2
HashBased/UndetectabilityNotNecessary.lean  bonus: the padded permutation
CheckAxioms.lean                            #print axioms + enforced axiom audit
SanityChecks.lean                           executable tests on toy instances
mathlib-bridge/                             optional: equivalence with Mathlib's definitions
```
