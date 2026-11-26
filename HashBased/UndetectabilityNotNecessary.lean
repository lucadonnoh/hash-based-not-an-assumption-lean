/-
# Bonus: undetectability is sufficient, not necessary

The article's "Scope of the proof" remarks that the standard assumption behind Winternitz
proofs, *undetectability* (`f(random)` is indistinguishable from uniform), is sufficient
but not strictly required:

> a one-way permutation padded with a fixed `0` bit fails undetectability, yet still
> prevents forging a new Winternitz message.

Here `P : Fin M → Fin M` is a permutation (it has a left inverse `Pinv`) and the padded
function is `padded P (b, x) = (false, P x)` on `Bool × Fin M`.

* `padded_not_undetectable`: the distinguisher "is the first bit `0`?" tells
  `padded P (random)` from uniform with advantage exactly `1/2`.
* `forgery_inverts_P`: any valid Winternitz forgery on a new message contains an iterated
  `P`-preimage of a chain value that the honest signature revealed.
* `winternitz_over_padded_secure`: the full quantitative reduction.  For every forger `F`,

    `Adv_Winternitz(padded P, F) ≤ (k + c) · (w - 1) · Adv_OWF(P, paddedInverter F)`,

  so Winternitz over `padded P` is unforgeable from the one-wayness of `P` alone.

Contrast with `Counterexample.winternitz_over_f_forgeable`: there the chain values
`f^d(random)` are easy to step back from, here they are exactly as hard to invert as `P`.
-/
import HashBased.OneWay
import HashBased.Winternitz

set_option autoImplicit false

namespace HashBased

namespace Padded

open Winternitz

/-- A permutation `P` padded with a fixed `0` bit: `(b, x) ↦ (0, P x)`. -/
def padded {M : Nat} (P : Fin M → Fin M) (v : Bool × Fin M) : Bool × Fin M :=
  (false, P v.2)

section Basic
variable {M : Nat} (P : Fin M → Fin M)

/-- From position `1` on, every chain value is `(0, P^n(x))`. -/
theorem iter_padded_succ (n : Nat) (v : Bool × Fin M) :
    iter (padded P) (n + 1) v = (false, iter P (n + 1) v.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ, ih]; rfl

/-- The payload of a chain value is the `P`-chain of the payload. -/
theorem iter_padded_snd (n : Nat) (v : Bool × Fin M) :
    (iter (padded P) n v).2 = iter P n v.2 := by
  cases n with
  | zero => rfl
  | succ n => rw [iter_padded_succ]

variable {P}

theorem iter_leftInverse {Pinv : Fin M → Fin M} (hP : ∀ x, Pinv (P x) = x) (n : Nat)
    (x : Fin M) : iter Pinv n (iter P n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iter_succ', iter_succ, hP, ih]

theorem iter_injective {Pinv : Fin M → Fin M} (hP : ∀ x, Pinv (P x) = x) (n : Nat)
    {a b : Fin M} (h : iter P n a = iter P n b) : a = b := by
  rw [← iter_leftInverse hP n a, h, iter_leftInverse hP n b]

end Basic

/-! ## `padded P` fails undetectability -/

/-- **`padded P` is not undetectable.**  The distinguisher `D(y) = "the first bit of `y`
is `0`"` accepts `padded P (v)` for *every* input `v`, but accepts a uniformly random
value only half of the time: its distinguishing advantage is exactly `1/2`. -/
theorem padded_not_undetectable {M : Nat} (P : Fin M → Fin M) (hM : 0 < M) :
    (∀ v, (padded P v).1 = false) ∧
    prob (fun v : Bool × Fin M => (padded P v).1 = false) -
      prob (fun v : Bool × Fin M => v.1 = false) = 1 / 2 := by
  refine ⟨fun _ => rfl, ?_⟩
  have h1 : count (fun v : Bool × Fin M => (padded P v).1 = false) = 2 * M := by
    have e := count_congr (p := fun v : Bool × Fin M => (padded P v).1 = false)
      (q := fun _ => True) (fun _ => ⟨fun _ => trivial, fun _ => rfl⟩)
    rw [e, count_true, card_prod, card_bool, card_fin]
  have h2 : count (fun v : Bool × Fin M => v.1 = false) = M := by
    have e : count (fun v : Bool × Fin M => v.1 = false) =
        count (fun b : Bool => b = false) * card (Fin M) :=
      count_fst (fun b : Bool => b = false)
    rw [e, count_eq, card_fin, Nat.one_mul]
  have hM' : (M : Rat) ≠ 0 := by
    intro h
    exact absurd (Rat.natCast_eq_zero_iff.mp h) (Nat.ne_of_gt hM)
  simp only [prob_eq, h1, h2, card_prod, card_bool, card_fin, Rat.natCast_mul]
  have e2 : ((2 : Nat) : Rat) = 2 := rfl
  rw [e2]
  grind

/-! ## Any forgery inverts `P` -/

section Extraction
variable {M : Nat} {w k c : Nat} {P Pinv : Fin M → Fin M}

/-- A valid signature component below the top position carries the true chain payload:
if `Verify` accepts `(m', σ')` and the digit `d'` on chain `ι` is below `w - 1`, then the
payload of `σ'` on that chain is `P^{d'}(x)`, where `x` is the secret payload. -/
theorem valid_component_is_chain_value (hP : ∀ x, Pinv (P x) = x)
    (sk : Chains (Bool × Fin M) k c) (m' : Msg w k) (σ' : Chains (Bool × Fin M) k c)
    (hver : verify (padded P) (keyGen (padded P) w sk) m' σ' = true) (ι : ChainIx k c)
    (hd : digit m' ι < w - 1) :
    (getChain σ' ι).2 = iter P (digit m' ι) (getChain sk ι).2 := by
  have h := (verify_iff _ _ _ _).mp hver ι
  rw [getChain_keyGen] at h
  have h2 := congrArg Prod.snd h
  rw [iter_padded_snd, iter_padded_snd] at h2
  apply iter_injective hP (w - 1 - digit m' ι)
  rw [h2, ← iter_add]
  congr 1
  omega

/-- **Any Winternitz forgery on a new message inverts `P`.**  If `(m', σ')` verifies and
`m' ≠ m`, then on some chain the forged digit `d'` is strictly below the signed digit
`d`, and the forgery's payload on that chain is a `(d - d')`-fold `P`-preimage of the
payload `P^d(x)` that the honest signature on `m` revealed (with `x` the uniformly random
secret payload of that chain).  Since `d - d' ≥ 1`, applying `P` to it `d - d' - 1` times
yields a genuine `P`-preimage of a revealed value. -/
theorem forgery_inverts_P (hP : ∀ x, Pinv (P x) = x) (hw : 2 ≤ w)
    (hkc : k * (w - 1) < w ^ c) (sk : Chains (Bool × Fin M) k c) (m m' : Msg w k)
    (σ' : Chains (Bool × Fin M) k c) (hne : m' ≠ m)
    (hver : verify (padded P) (keyGen (padded P) w sk) m' σ' = true) :
    ∃ ι : ChainIx k c, digit m' ι < digit m ι ∧
      iter P (digit m ι - digit m' ι) (getChain σ' ι).2 =
        (getChain (sign (padded P) sk m) ι).2 := by
  obtain ⟨ι, hι⟩ := exists_digit_lt hkc m m' hne
  have hdw := digit_lt hw m ι
  refine ⟨ι, hι, ?_⟩
  rw [valid_component_is_chain_value hP sk m' σ' hver ι (by omega), getChain_sign,
    iter_padded_snd, ← iter_add]
  congr 1
  omega

end Extraction

/-! ## The quantitative reduction to the one-wayness of `P` -/

section Reduction
variable {R : Type} {M : Nat} {w k c : Nat}

/-- **The inverter for `P`**, an explicit black-box wrapper around a Winternitz forger for
`padded P`.  It only ever applies `P` in the forward direction.

Its coins are the forger's coins `r`, a uniformly random chain `ι`, a uniformly random
position `e + 1 ∈ {1, …, w - 1}`, and a table `sk` of honest secrets.  On input the
challenge `y = P(u)`:

1. it plants `(0, y)` at position `e + 1` of chain `ι`: the public key of that chain is
   `(0, P^{w-2-e}(y))`, all other chains are honest;
2. it asks the forger for the message `m`; if the digit `d` of `m` on chain `ι` is below
   the planted position, it gives up (it cannot reveal a value before the plant);
3. otherwise it answers with the honest signature, except that chain `ι` reveals
   `(0, P^{d-(e+1)}(y))`;
4. from the forgery `(m*, σ*)` with digit `d*` on chain `ι` it outputs
   `P^{e-d*}` applied to the payload of `σ*` on chain `ι`.  If `d* ≤ e` and the forgery is
   valid, that payload is the chain value at position `d*`, so the output is the chain
   value at position `e`, i.e. the preimage `u` of `y`. -/
def paddedInverter (P : Fin M → Fin M) (F : Forger R (Bool × Fin M) w k c) :
    R × (ChainIx k c × Fin (w - 1)) × Chains (Bool × Fin M) k c → Fin M → Fin M :=
  fun coins y =>
    let r := coins.1
    let ι := coins.2.1.1
    let e := coins.2.1.2.val
    let sk := coins.2.2
    let pk := setChain (keyGen (padded P) w sk) ι (false, iter P (w - 2 - e) y)
    let m := F.query r pk
    if digit m ι < e + 1 then y
    else
      let σ := setChain (sign (padded P) sk m) ι (false, iter P (digit m ι - (e + 1)) y)
      let out := F.forge r pk σ
      iter P (e - digit out.1 ι) (getChain out.2 ι).2

variable {P Pinv : Fin M → Fin M}

/-- **Core of the reduction.**  Take any real game `(r, sk)` that the forger wins.  By the
Checksum Lemma some chain `ι` has forged digit `d*` below the signed digit `d`.  Then the
inverter wins the one-wayness game for `P` whenever it plants at position `d` of chain
`ι`, its challenge preimage is the real chain payload at position `d - 1`, and its honest
secrets are the real ones (`xd` is an arbitrary replacement for the unknown payload of
chain `ι`, which the simulation overwrites). -/
theorem paddedInverter_wins (hP : ∀ x, Pinv (P x) = x) (hw : 2 ≤ w)
    (hkc : k * (w - 1) < w ^ c) (F : Forger R (Bool × Fin M) w k c) (r : R)
    (sk : Chains (Bool × Fin M) k c) (xd : Fin M) (hwin : forgerWins (padded P) F r sk) :
    ∃ (ι : ChainIx k c) (e : Fin (w - 1)),
      e.val + 1 = digit (queryOf (padded P) F r sk) ι ∧
      owfWin P (paddedInverter P F)
        ((r, (ι, e), setChain sk ι ((getChain sk ι).1, xd)),
          iter P e.val (getChain sk ι).2) := by
  obtain ⟨hne, hver⟩ := hwin
  obtain ⟨ι, hι⟩ := exists_digit_lt hkc _ _ hne
  have hdw := digit_lt hw (queryOf (padded P) F r sk) ι
  -- `d` is the digit the honest signature reveals on chain `ι`
  obtain ⟨d, hd⟩ : ∃ d, digit (queryOf (padded P) F r sk) ι = d := ⟨_, rfl⟩
  rw [hd] at hι hdw
  have hd1 : 1 ≤ d := by omega
  refine ⟨ι, ⟨d - 1, by omega⟩, by rw [hd]; show d - 1 + 1 = d; omega, ?_⟩
  -- the planted value is the real chain value at position `d`
  have hy : P (iter P (d - 1) (getChain sk ι).2) = iter P d (getChain sk ι).2 := by
    rw [← iter_succ P]; congr 1; omega
  -- the simulated public key is the real public key
  have hpk : setChain (keyGen (padded P) w (setChain sk ι ((getChain sk ι).1, xd))) ι
      (false, iter P (w - 2 - (d - 1)) (P (iter P (d - 1) (getChain sk ι).2))) =
      keyGen (padded P) w sk := by
    rw [keyGen_setChain, setChain_setChain, hy, ← iter_add]
    have e1 : w - 2 - (d - 1) + d = (w - 2) + 1 := by omega
    have e2 : w - 1 = (w - 2) + 1 := by omega
    rw [e1, ← iter_padded_succ, ← e2, ← getChain_keyGen, setChain_getChain_self]
  have hq : F.query r (keyGen (padded P) w sk) = queryOf (padded P) F r sk := rfl
  -- the simulated signature is the real signature
  have hsig : setChain (sign (padded P) (setChain sk ι ((getChain sk ι).1, xd))
        (queryOf (padded P) F r sk)) ι
      (false, iter P (d - (d - 1 + 1)) (P (iter P (d - 1) (getChain sk ι).2))) =
      sign (padded P) sk (queryOf (padded P) F r sk) := by
    rw [sign_setChain, setChain_setChain, hy]
    have e1 : d - (d - 1 + 1) = 0 := by omega
    have e2 : d = (d - 1) + 1 := by omega
    rw [e1, iter_zero, e2, ← iter_padded_succ, ← e2, ← hd, ← getChain_sign,
      setChain_getChain_self]
  have hf : F.forge r (keyGen (padded P) w sk) (sign (padded P) sk (queryOf (padded P) F r sk)) =
      forgeryOf (padded P) F r sk := rfl
  -- the forgery's payload on chain `ι` is the real chain value at position `d*`
  have hval := valid_component_is_chain_value hP sk _ _ hver ι (by omega)
  have hnlt : ¬ d < d - 1 + 1 := by omega
  show P (paddedInverter P F ((r, (ι, ⟨d - 1, _⟩), setChain sk ι ((getChain sk ι).1, xd)))
      (P (iter P (d - 1) (getChain sk ι).2))) = P (iter P (d - 1) (getChain sk ι).2)
  simp only [paddedInverter, hpk, hq, hd, hnlt, ↓reduceIte, hsig, hf, hval]
  rw [← iter_add]
  congr 2
  omega

variable [FinEnum R]

/-- **The reduction as exact counting**: `#{forger wins} · M ≤ #{inverter wins}`. -/
theorem padded_reduction_count (hP : ∀ x, Pinv (P x) = x) (hw : 2 ≤ w)
    (hkc : k * (w - 1) < w ^ c) (F : Forger R (Bool × Fin M) w k c) :
    winternitzWins (padded P) F * M ≤ owfWins P (paddedInverter P F) := by
  unfold winternitzWins owfWins
  have e : count (fun s : R × Chains (Bool × Fin M) k c => forgerWins (padded P) F s.1 s.2) * M =
      count (fun s : (R × Chains (Bool × Fin M) k c) × Fin M =>
        forgerWins (padded P) F s.1.1 s.1.2) := by
    rw [count_fst (β := Fin M)
      (fun s : R × Chains (Bool × Fin M) k c => forgerWins (padded P) F s.1 s.2), card_fin]
  rw [e]
  apply count_le_of_surj
    (fun s : (R × (ChainIx k c × Fin (w - 1)) × Chains (Bool × Fin M) k c) × Fin M =>
      ((s.1.1, setChain s.1.2.2 s.1.2.1.1
          ((getChain s.1.2.2 s.1.2.1.1).1, iter Pinv s.1.2.1.2.val s.2)),
        (getChain s.1.2.2 s.1.2.1.1).2))
  rintro ⟨⟨r, sk⟩, xd⟩ hwin
  obtain ⟨ι, e, _, hwins⟩ := paddedInverter_wins hP hw hkc F r sk xd hwin
  refine ⟨((r, (ι, e), setChain sk ι ((getChain sk ι).1, xd)),
    iter P e.val (getChain sk ι).2), hwins, ?_⟩
  simp only [getChain_setChain_same, setChain_setChain, iter_leftInverse hP, Prod.eta,
    setChain_getChain_self]

/-- **Winternitz over a padded one-way permutation is unforgeable** (exact form): for
every forger `F`,

  `Adv_Winternitz(padded P, F) ≤ (k + c) · (w - 1) · Adv_OWF(P, paddedInverter F)`.

So one-wayness of the permutation `P` suffices, although `padded P` is not undetectable
(`padded_not_undetectable`).  Undetectability is sufficient, not necessary. -/
theorem winternitz_over_padded_secure (hP : ∀ x, Pinv (P x) = x) (hw : 2 ≤ w)
    (hkc : k * (w - 1) < w ^ c) (F : Forger R (Bool × Fin M) w k c) :
    advWinternitz (padded P) F ≤
      (((k + c) * (w - 1) : Nat) : Rat) * advOWF P (paddedInverter P F) := by
  have hcount := padded_reduction_count hP hw hkc F
  show (winternitzWins (padded P) F : Rat) / (card (R × Chains (Bool × Fin M) k c) : Rat) ≤
    (((k + c) * (w - 1) : Nat) : Rat) * ((owfWins P (paddedInverter P F) : Rat) /
      (card ((R × (ChainIx k c × Fin (w - 1)) × Chains (Bool × Fin M) k c) × Fin M) : Rat))
  have hd : card ((R × (ChainIx k c × Fin (w - 1)) × Chains (Bool × Fin M) k c) × Fin M) =
      card R * ((k + c) * (w - 1) * card (Chains (Bool × Fin M) k c)) * M := by
    simp only [card_prod, card_sum, card_fin]
  apply ratio_le_mul_ratio
  · exact count_le_card _
  · -- if the forger ever wins, all the sample spaces are non-empty
    intro hpos
    obtain ⟨⟨r, sk⟩, hwin⟩ := exists_of_count_pos hpos
    obtain ⟨ι₀, _⟩ := exists_digit_lt (c := c) hkc _ _ hwin.1
    obtain ⟨ι, e, _, _⟩ := paddedInverter_wins hP hw hkc F r sk (getChain sk ι₀).2 hwin
    exact card_pos_of (((r, (ι, e), sk), (getChain sk ι).2) :
      (R × (ChainIx k c × Fin (w - 1)) × Chains (Bool × Fin M) k c) × Fin M)
  · have hb : card (R × Chains (Bool × Fin M) k c) =
        card R * card (Chains (Bool × Fin M) k c) := card_prod
    rw [hd, hb]
    calc winternitzWins (padded P) F *
          (card R * ((k + c) * (w - 1) * card (Chains (Bool × Fin M) k c)) * M)
        = (k + c) * (w - 1) * (card R * card (Chains (Bool × Fin M) k c)) *
            (winternitzWins (padded P) F * M) := by ac_rfl
      _ ≤ (k + c) * (w - 1) * (card R * card (Chains (Bool × Fin M) k c)) *
            owfWins P (paddedInverter P F) := Nat.mul_le_mul_left _ hcount
      _ = (k + c) * (w - 1) * owfWins P (paddedInverter P F) *
            (card R * card (Chains (Bool × Fin M) k c)) := by ac_rfl

end Reduction

end Padded

end HashBased
