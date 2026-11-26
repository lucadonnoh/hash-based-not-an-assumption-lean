/-
# Winternitz signatures and the Checksum Lemma

This file formalizes the article's section "Winternitz signatures":

* hash chains `iter f j x = f^j(x)`;
* the textbook base-`w` Winternitz one-time signature with a checksum
  `C(m) = Σ_i (w - 1 - d_i)` written in `c` base-`w` digits
  (`keyGen`, `sign`, `verify`) and its correctness (`winternitz_correct`);
* the **Checksum Lemma** (`checksum_lemma`): for `m* ≠ m`, at least one digit of `m*`,
  message or checksum, is strictly smaller than the corresponding digit of `m`;
* its consequence that every forgery must "go backwards" on some chain
  (`forgery_goes_backwards`);
* the one-time unforgeability game for Winternitz (`forgerWins`, `advWinternitz`).

Parameters: `w` is the base (digits are `0 … w-1`, chains have `w` positions), `k` is the
number of message digits, and `c` is the number of checksum digits.  A proper parameter
set has `2 ≤ w` and `k * (w - 1) < w ^ c` (the largest possible checksum fits in `c`
digits).
-/
import HashBased.Counting

set_option autoImplicit false

namespace HashBased

/-! ## Hash chains -/

/-- `iter f j x = f^j(x)`: apply `f` to `x`, `j` times (`f^0(x) = x`). -/
def iter {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | j + 1, x => f (iter f j x)

section Iter
variable {X : Type} (f : X → X)

@[simp] theorem iter_zero (x : X) : iter f 0 x = x := rfl

theorem iter_succ (j : Nat) (x : X) : iter f (j + 1) x = f (iter f j x) := rfl

/-- `f^(a+b)(x) = f^a(f^b(x))`: hashing forward along a chain. -/
theorem iter_add (a b : Nat) (x : X) : iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, iter_succ, iter_succ, ih]

theorem iter_succ' (j : Nat) (x : X) : iter f (j + 1) x = iter f j (f x) :=
  iter_add f j 1 x

/-- From position `d ≤ n` of a chain, `n - d` more steps reach position `n`. -/
theorem iter_sub_iter {d n : Nat} (h : d ≤ n) (x : X) :
    iter f (n - d) (iter f d x) = iter f n x := by
  rw [← iter_add, Nat.sub_add_cancel h]

end Iter

namespace Winternitz

/-! ## The scheme -/

/-- A message: `k` base-`w` digits `d_1, …, d_k`. -/
abbrev Msg (w k : Nat) := Fin k → Fin w

/-- One value per chain: `k` message chains and `c` checksum chains.  Secret keys, public
keys and signatures all have this shape. -/
abbrev Chains (X : Type) (k c : Nat) := (Fin k → X) × (Fin c → X)

section Scheme
variable {X : Type} {w k c : Nat}

/-- The checksum `C(m) = Σ_i (w - 1 - d_i)`: how many steps *remain* above the message
digits. -/
def checksum (m : Msg w k) : Nat := finSum k (fun i => w - 1 - (m i).val)

/-- The `j`-th base-`w` digit of the checksum, in a fixed width of `c` digits
(`j = 0` is the lowest, i.e. least significant, digit). -/
def chkDigit (m : Msg w k) (j : Fin c) : Nat := checksum m / w ^ j.val % w

/-- `KeyGen`: the public key is the end `f^(w-1)(x)` of every chain.  (The randomness of
`KeyGen` is the uniform choice of the secret chain starts `sk`.) -/
def keyGen (f : X → X) (w : Nat) (sk : Chains X k c) : Chains X k c :=
  (fun i => iter f (w - 1) (sk.1 i), fun j => iter f (w - 1) (sk.2 j))

/-- `Sign`: on every chain, reveal the position given by the digit: `f^d(x)`. -/
def sign (f : X → X) (sk : Chains X k c) (m : Msg w k) : Chains X k c :=
  (fun i => iter f (m i).val (sk.1 i), fun j => iter f (chkDigit m j) (sk.2 j))

/-- `Verify`: on every chain, hash the revealed value `w - 1 - d` more times and compare
with the public key. -/
def verify [DecidableEq X] (f : X → X) (pk : Chains X k c) (m : Msg w k)
    (σ : Chains X k c) : Bool :=
  decide ((∀ i, iter f (w - 1 - (m i).val) (σ.1 i) = pk.1 i) ∧
    (∀ j, iter f (w - 1 - chkDigit m j) (σ.2 j) = pk.2 j))

theorem chkDigit_lt (hw : 2 ≤ w) (m : Msg w k) (j : Fin c) : chkDigit m j < w :=
  Nat.mod_lt _ (by omega)

/-- **Correctness of Winternitz signatures.** -/
theorem winternitz_correct [DecidableEq X] (hw : 2 ≤ w) (f : X → X) (sk : Chains X k c)
    (m : Msg w k) : verify f (keyGen f w sk) m (sign f sk m) = true := by
  refine decide_eq_true ⟨fun i => ?_, fun j => ?_⟩
  · exact iter_sub_iter f (by have := (m i).isLt; omega) _
  · exact iter_sub_iter f (by have := chkDigit_lt (c := c) hw m j; omega) _

end Scheme

/-! ## Hashing forward is free: why the checksum is needed -/

section WhyChecksum
variable {X : Type} {w k c : Nat}

/-- The message whose digits are all `w - 1` (the article's "all-3s message" for `w = 4`). -/
def topMsg (hw : 1 ≤ w) : Msg w k := fun _ => ⟨w - 1, by omega⟩

/-- **Hashing forward is free.**  Without a checksum (`c = 0`), a signature on `m` turns
into a valid signature on any `m'` whose digits are all at least those of `m`: hash every
component forward `d' - d` times.  (E.g. reveal `f(x)` for digit `1`, and anyone can apply
`f` once more to forge digit `2`.) -/
theorem forge_without_checksum [DecidableEq X] (f : X → X) (sk : Chains X k 0)
    (m m' : Msg w k) (h : ∀ i, (m i).val ≤ (m' i).val) :
    verify f (keyGen f w sk) m'
      (fun i => iter f ((m' i).val - (m i).val) ((sign f sk m).1 i), fun j => j.elim0) = true := by
  refine decide_eq_true ⟨fun i => ?_, fun j => j.elim0⟩
  show iter f (w - 1 - (m' i).val)
      (iter f ((m' i).val - (m i).val) (iter f (m i).val (sk.1 i))) = iter f (w - 1) (sk.1 i)
  rw [iter_sub_iter f (h i), iter_sub_iter f (by have := (m' i).isLt; omega)]

/-- Without a checksum, the public key itself is a valid signature on the all-`(w - 1)`
message: it can be forged without seeing a signature at all. -/
theorem forge_top_without_checksum [DecidableEq X] (hw : 1 ≤ w) (f : X → X)
    (sk : Chains X k 0) : verify f (keyGen f w sk) (topMsg hw) (keyGen f w sk) = true := by
  refine decide_eq_true ⟨fun i => ?_, fun j => j.elim0⟩
  show iter f (w - 1 - (w - 1)) (iter f (w - 1) (sk.1 i)) = iter f (w - 1) (sk.1 i)
  rw [Nat.sub_self, iter_zero]

/-- With the checksum, the all-`(w - 1)` message has `C(m) = 0` … -/
theorem checksum_topMsg (hw : 1 ≤ w) : checksum (topMsg (k := k) hw) = 0 :=
  finSum_eq_zero (fun _ => Nat.sub_self _)

/-- … so a valid signature on it must include the raw secret at position `0` of every
checksum chain. -/
theorem sign_topMsg_reveals_checksum_secrets (hw : 1 ≤ w) (f : X → X) (sk : Chains X k c) :
    (sign f sk (topMsg hw)).2 = sk.2 := by
  funext j
  show iter f (chkDigit (topMsg hw) j) (sk.2 j) = sk.2 j
  rw [chkDigit, checksum_topMsg]
  simp

end WhyChecksum

/-! ## The article's concrete numbers -/

/-- **The article's worked example** (`w = 4`, digits `0 … 3`, two message digits, two
checksum digits).  For `m = (1, 2)` the checksum is `C(m) = 3`, written `(0, 3)`.  For the
attempted forgery `m* = (2, 2)` it is `C(m*) = 2`, written `(0, 2)`: the lowest checksum
digit has to go *backwards* from `3` to `2`.  (Digit `0` is the lowest digit; the article
writes the highest digit first.) -/
theorem article_example :
    checksum (w := 4) (k := 2) (fun i => if i.val = 0 then 1 else 2) = 3 ∧
    chkDigit (w := 4) (k := 2) (fun i => if i.val = 0 then 1 else 2) (1 : Fin 2) = 0 ∧
    chkDigit (w := 4) (k := 2) (fun i => if i.val = 0 then 1 else 2) (0 : Fin 2) = 3 ∧
    checksum (w := 4) (k := 2) (fun _ => 2) = 2 ∧
    chkDigit (w := 4) (k := 2) (fun _ => 2) (1 : Fin 2) = 0 ∧
    chkDigit (w := 4) (k := 2) (fun _ => 2) (0 : Fin 2) = 2 := by
  decide

/-- **The article's parameter sets** for 256-bit messages.  `w = 4`: 128 base-4 digits need
exactly 5 checksum digits, 133 chains in total.  `w = 16` (classic XMSS): 64 digits need
exactly 3 checksum digits, 67 chains in total. -/
theorem article_parameters :
    (4 ^ 128 = 2 ^ 256 ∧ 128 * (4 - 1) < 4 ^ 5 ∧ ¬ 128 * (4 - 1) < 4 ^ 4 ∧ 128 + 5 = 133) ∧
    (16 ^ 64 = 2 ^ 256 ∧ 64 * (16 - 1) < 16 ^ 3 ∧ ¬ 64 * (16 - 1) < 16 ^ 2 ∧ 64 + 3 = 67) := by
  decide

/-! ## The Checksum Lemma -/

section Checksum
variable {X : Type} {w k c : Nat}

/-- If `a < b < w^c`, then some base-`w` digit of `a` (among the lowest `c`) is strictly
smaller than the corresponding digit of `b`.  The proof finds the *first digit from the
left* (most significant) where the two numbers differ. -/
theorem digit_lt_of_lt (w : Nat) : ∀ (c a b : Nat), a < b → b < w ^ c →
    ∃ j, j < c ∧ a / w ^ j % w < b / w ^ j % w
  | 0, a, b, hab, hb => by
    simp at hb
    omega
  | c + 1, a, b, hab, hb => by
    have hw : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h | h
      · subst h; simp at hb
      · exact h
    have hdiv : a / w ≤ b / w := Nat.div_le_div_right (Nat.le_of_lt hab)
    rcases Nat.lt_or_eq_of_le hdiv with hlt | heq
    · -- the higher digits already differ: recurse on them
      have hb' : b / w < w ^ c := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ'])
      obtain ⟨j, hj, hd⟩ := digit_lt_of_lt w c (a / w) (b / w) hlt hb'
      refine ⟨j + 1, by omega, ?_⟩
      rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    · -- the higher digits agree, so the lowest digit decides
      refine ⟨0, by omega, ?_⟩
      have ha := Nat.div_add_mod a w
      have hb2 := Nat.div_add_mod b w
      rw [heq] at ha
      simp only [Nat.pow_zero, Nat.div_one]
      omega

theorem checksum_le (m : Msg w k) : checksum m ≤ k * (w - 1) :=
  finSum_le_mul (fun _ => Nat.sub_le _ _)

/-- **Checksum Lemma.**  For any forged message `m* ≠ m`, at least one digit of `m*`,
message or checksum, is strictly smaller than the corresponding digit of `m`.

(`m'` plays the role of `m*`.  The only hypothesis is that the largest possible checksum
`k (w - 1)` fits in `c` base-`w` digits.) -/
theorem checksum_lemma (hkc : k * (w - 1) < w ^ c) (m m' : Msg w k) (hne : m' ≠ m) :
    (∃ i, m' i < m i) ∨ (∃ j : Fin c, chkDigit m' j < chkDigit m j) := by
  by_cases h : ∃ i, m' i < m i
  · -- some message digit went down
    exact Or.inl h
  · -- otherwise every message digit stayed the same or went up …
    right
    have hle : ∀ i, (m i).val ≤ (m' i).val := fun i =>
      Nat.le_of_not_lt (fun hi => h ⟨i, hi⟩)
    -- … and at least one went strictly up …
    have hlt : ∃ i, (m i).val < (m' i).val := by
      apply Classical.byContradiction
      intro hno
      apply hne
      funext i
      apply Fin.ext
      have h1 := hle i
      have h2 : ¬ (m i).val < (m' i).val := fun hi => hno ⟨i, hi⟩
      omega
    -- … so `C(m*) < C(m)` …
    have hC : checksum m' < checksum m := by
      apply finSum_lt_finSum
      · intro i
        have := hle i
        omega
      · obtain ⟨i, hi⟩ := hlt
        have := (m' i).isLt
        exact ⟨i, by omega⟩
    -- … and a checksum digit of `m*` is strictly smaller.
    obtain ⟨j, hj, hd⟩ :=
      digit_lt_of_lt w c _ _ hC (Nat.lt_of_le_of_lt (checksum_le m) hkc)
    exact ⟨⟨j, hj⟩, hd⟩

/-- **Forging forces the attacker to go backwards on at least one chain.**  If
`(m*, σ*)` verifies and `m* ≠ m`, then on some chain the forgery's digit `d*` is strictly
below the signed digit `d`, and the forgery's component reaches the same chain end as the
honestly revealed value `f^d(x)` — but from `d - d*` positions further back. -/
theorem forgery_goes_backwards [DecidableEq X] (hw : 2 ≤ w) (hkc : k * (w - 1) < w ^ c)
    (f : X → X) (sk : Chains X k c) (m m' : Msg w k) (σ' : Chains X k c) (hne : m' ≠ m)
    (hver : verify f (keyGen f w sk) m' σ' = true) :
    (∃ i, (m' i).val < (m i).val ∧
      iter f (w - 1 - (m' i).val) (σ'.1 i) =
        iter f (w - 1 - (m i).val) ((sign f sk m).1 i)) ∨
    (∃ j : Fin c, chkDigit m' j < chkDigit m j ∧
      iter f (w - 1 - chkDigit m' j) (σ'.2 j) =
        iter f (w - 1 - chkDigit m j) ((sign f sk m).2 j)) := by
  have hv := of_decide_eq_true hver
  have hc := of_decide_eq_true (winternitz_correct hw f sk m)
  rcases checksum_lemma hkc m m' hne with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨i, hi, (hv.1 i).trans (hc.1 i).symm⟩
  · exact Or.inr ⟨j, hj, (hv.2 j).trans (hc.2 j).symm⟩

end Checksum

/-! ## A uniform view of all `k + c` chains

Message chains and checksum chains are treated alike by the scheme.  The definitions
below index all chains by `ChainIx k c = Fin k ⊕ Fin c` and restate signing, verification
and the Checksum Lemma in that uniform language. -/

/-- Index of a chain: message chain `i` (`Sum.inl i`) or checksum chain `j`
(`Sum.inr j`). -/
abbrev ChainIx (k c : Nat) := Fin k ⊕ Fin c

section ChainView
variable {X : Type} {w k c : Nat}

/-- The value stored for a chain. -/
def getChain (t : Chains X k c) : ChainIx k c → X
  | .inl i => t.1 i
  | .inr j => t.2 j

/-- Overwrite the value stored for a chain. -/
def setChain (t : Chains X k c) (ι : ChainIx k c) (v : X) : Chains X k c :=
  match ι with
  | .inl i => (fun i' => if i' = i then v else t.1 i', t.2)
  | .inr j => (t.1, fun j' => if j' = j then v else t.2 j')

/-- The digit signed on a chain: a message digit or a checksum digit. -/
def digit (m : Msg w k) : ChainIx k c → Nat
  | .inl i => (m i).val
  | .inr j => chkDigit m j

theorem digit_lt (hw : 2 ≤ w) (m : Msg w k) (ι : ChainIx k c) : digit m ι < w := by
  cases ι with
  | inl i => exact (m i).isLt
  | inr j => exact chkDigit_lt hw m j

theorem getChain_setChain_same (t : Chains X k c) (ι : ChainIx k c) (v : X) :
    getChain (setChain t ι v) ι = v := by
  cases ι <;> simp [getChain, setChain]

theorem setChain_setChain (t : Chains X k c) (ι : ChainIx k c) (v v' : X) :
    setChain (setChain t ι v) ι v' = setChain t ι v' := by
  cases ι with
  | inl i =>
    apply Prod.ext
    · funext i'; by_cases h : i' = i <;> simp [setChain, h]
    · rfl
  | inr j =>
    apply Prod.ext
    · rfl
    · funext j'; by_cases h : j' = j <;> simp [setChain, h]

theorem setChain_getChain_self (t : Chains X k c) (ι : ChainIx k c) :
    setChain t ι (getChain t ι) = t := by
  cases ι with
  | inl i =>
    apply Prod.ext
    · funext i'; by_cases h : i' = i <;> simp [setChain, getChain, h]
    · rfl
  | inr j =>
    apply Prod.ext
    · rfl
    · funext j'; by_cases h : j' = j <;> simp [setChain, getChain, h]

theorem getChain_keyGen (f : X → X) (sk : Chains X k c) (ι : ChainIx k c) :
    getChain (keyGen f w sk) ι = iter f (w - 1) (getChain sk ι) := by
  cases ι <;> rfl

theorem getChain_sign (f : X → X) (sk : Chains X k c) (m : Msg w k) (ι : ChainIx k c) :
    getChain (sign f sk m) ι = iter f (digit m ι) (getChain sk ι) := by
  cases ι <;> rfl

theorem keyGen_setChain (f : X → X) (sk : Chains X k c) (ι : ChainIx k c) (v : X) :
    keyGen f w (setChain sk ι v) = setChain (keyGen f w sk) ι (iter f (w - 1) v) := by
  cases ι with
  | inl i =>
    apply Prod.ext
    · funext i'; by_cases h : i' = i <;> simp [keyGen, setChain, h]
    · rfl
  | inr j =>
    apply Prod.ext
    · rfl
    · funext j'; by_cases h : j' = j <;> simp [keyGen, setChain, h]

theorem sign_setChain (f : X → X) (sk : Chains X k c) (m : Msg w k) (ι : ChainIx k c)
    (v : X) :
    sign f (setChain sk ι v) m = setChain (sign f sk m) ι (iter f (digit m ι) v) := by
  cases ι with
  | inl i =>
    apply Prod.ext
    · funext i'
      by_cases h : i' = i
      · subst h; simp [sign, setChain, digit]
      · simp [sign, setChain, h]
    · rfl
  | inr j =>
    apply Prod.ext
    · rfl
    · funext j'
      by_cases h : j' = j
      · subst h; simp [sign, setChain, digit]
      · simp [sign, setChain, h]

/-- `Verify` accepts iff every chain, hashed forward `w - 1 - d` times, reaches the public
key. -/
theorem verify_iff [DecidableEq X] (f : X → X) (pk : Chains X k c) (m : Msg w k)
    (σ : Chains X k c) :
    verify f pk m σ = true ↔
      ∀ ι : ChainIx k c, iter f (w - 1 - digit m ι) (getChain σ ι) = getChain pk ι := by
  unfold verify
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩ ι
    cases ι with
    | inl i => exact h1 i
    | inr j => exact h2 j
  · intro h
    exact ⟨fun i => h (.inl i), fun j => h (.inr j)⟩

/-- The Checksum Lemma in uniform language: for `m* ≠ m`, on some chain the digit of `m*`
is strictly smaller than the digit of `m`. -/
theorem exists_digit_lt (hkc : k * (w - 1) < w ^ c) (m m' : Msg w k) (hne : m' ≠ m) :
    ∃ ι : ChainIx k c, digit m' ι < digit m ι := by
  rcases checksum_lemma hkc m m' hne with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact ⟨.inl i, hi⟩
  · exact ⟨.inr j, hj⟩

end ChainView

/-! ## One-time unforgeability under chosen-message attack -/

/-- A Winternitz forger with random coins in `R`: it sees the public key and chooses the
message `m` to be signed, then sees the signature and outputs a forgery `(m*, σ*)`. -/
structure Forger (R X : Type) (w k c : Nat) where
  /-- Stage 1: choose the message to be signed. -/
  query : R → Chains X k c → Msg w k
  /-- Stage 2: given the signature on the queried message, output a forgery. -/
  forge : R → Chains X k c → Chains X k c → Msg w k × Chains X k c

section Game
variable {R X : Type} {w k c : Nat}

/-- The message the forger asks to be signed in the real game with key `sk`. -/
def queryOf (f : X → X) (F : Forger R X w k c) (r : R) (sk : Chains X k c) : Msg w k :=
  F.query r (keyGen f w sk)

/-- The forgery `(m*, σ*)` the forger outputs in the real game with key `sk`. -/
def forgeryOf (f : X → X) (F : Forger R X w k c) (r : R) (sk : Chains X k c) :
    Msg w k × Chains X k c :=
  F.forge r (keyGen f w sk) (sign f sk (queryOf f F r sk))

variable [DecidableEq X]

/-- The forger wins: `m* ≠ m` and `Verify(pk, m*, σ*)` accepts. -/
def forgerWins (f : X → X) (F : Forger R X w k c) (r : R) (sk : Chains X k c) : Prop :=
  (forgeryOf f F r sk).1 ≠ queryOf f F r sk ∧
    verify f (keyGen f w sk) (forgeryOf f F r sk).1 (forgeryOf f F r sk).2 = true

instance (f : X → X) (F : Forger R X w k c) (r : R) (sk : Chains X k c) :
    Decidable (forgerWins f F r sk) := by
  unfold forgerWins; infer_instance

variable [FinEnum R] [FinEnum X]

/-- Number of sample points (coins `r`, key `sk`) on which the forger wins. -/
def winternitzWins (f : X → X) (F : Forger R X w k c) : Nat :=
  count (fun s : R × Chains X k c => forgerWins f F s.1 s.2)

/-- The forger's exact winning probability over uniformly random coins and a uniformly
random key. -/
def advWinternitz (f : X → X) (F : Forger R X w k c) : Rat :=
  prob (fun s : R × Chains X k c => forgerWins f F s.1 s.2)

end Game

end Winternitz

end HashBased
