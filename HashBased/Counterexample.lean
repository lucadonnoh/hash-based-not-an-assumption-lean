/-
# A collision-resistant one-way hash that breaks Winternitz

This file formalizes the article's section "A collision-resistant one-way hash that
breaks Winternitz".

Fix a tag space `Fin T` (the article uses `T = 2^128`), a payload space `Fin M`
(`M = 2^256`), two tags `STEP1 STEP2 : Fin T`, and *any* base hash
`H : Fin T × Fin M → Fin M` (think SHA-256 on the 384-bit input `tag ‖ x`).  Define

  `f (tag, x) = (STEP2, x)`             if `tag = STEP1`   (the "shortcut lane")
  `f (tag, x) = (STEP1, H (tag, x))`    if `tag ≠ STEP1`   (the "normal lane")

* **Claim 1a** (`f_collision_resistant`): every collision of `f` is a collision of `H`.
* **Claim 1b** (`f_one_way`): `Adv_OWF(f, A) ≤ Adv_OWF(H, reduceToH A) + 1 / T`.
* **Corollary** (`lamport_over_f_secure`): Lamport over `f` is secure,
  `Adv_Lamport(f, F) ≤ 2L · (Adv_OWF(H, …) + 1 / T)`.
* **Claim 2** (`winternitz_over_f_forgeable`): for every `w ≥ 3`, an explicit one-query
  forger breaks Winternitz over `f` for every key whose first chain does not start with
  tag `STEP1`, hence with probability at least `1 - 1 / T`.
-/
import HashBased.Lamport
import HashBased.Winternitz

set_option autoImplicit false

namespace HashBased

namespace Counterexample

/-! ## The function `f` -/

section Def
variable {T M : Nat}

/-- The article's length-preserving function `f`, built from the base hash `H`. -/
def f (STEP1 STEP2 : Fin T) (H : Fin T × Fin M → Fin M) (v : Fin T × Fin M) :
    Fin T × Fin M :=
  if v.1 = STEP1 then (STEP2, v.2) else (STEP1, H v)

variable (STEP1 STEP2 : Fin T) (H : Fin T × Fin M → Fin M)

/-- Shortcut lane: tag `STEP1` is swapped to `STEP2` without touching the payload. -/
theorem f_shortcut (x : Fin M) : f STEP1 STEP2 H (STEP1, x) = (STEP2, x) := by
  simp [f]

/-- Normal lane: any other tag outputs tag `STEP1` and hashes the whole input with `H`. -/
theorem f_normal (v : Fin T × Fin M) (h : v.1 ≠ STEP1) :
    f STEP1 STEP2 H v = (STEP1, H v) := by
  simp [f, h]

/-- **A free step back at position 2.**  Hashing a normal-lane secret `v₀` once lands on
tag `STEP1`; hashing it a second time hits the shortcut lane and only swaps the tag:
`v₀ ↦ v₁ = (STEP1, z) ↦ v₂ = (STEP2, z)` with `z = H v₀`. -/
theorem chain_first_two_steps (v₀ : Fin T × Fin M) (h : v₀.1 ≠ STEP1) :
    iter (f STEP1 STEP2 H) 1 v₀ = (STEP1, H v₀) ∧
      iter (f STEP1 STEP2 H) 2 v₀ = (STEP2, H v₀) := by
  have h1 : iter (f STEP1 STEP2 H) 1 v₀ = (STEP1, H v₀) := f_normal STEP1 STEP2 H v₀ h
  refine ⟨h1, ?_⟩
  rw [iter_succ, h1, f_shortcut]

end Def

/-! ## Claim 1: `f` is collision-resistant and one-way -/

section Claim1
variable {T M : Nat} {STEP1 STEP2 : Fin T}

/-- **Claim 1a: `f` is collision-resistant whenever `H` is.**  Any collision `a ≠ b` of `f`
is itself a collision of `H` (and both inputs lie in the normal lane).  So `f` has no
collisions beyond those of `H`, and a collision finder for `f` is a collision finder for
`H` with zero loss. -/
theorem f_collision_resistant (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (a b : Fin T × Fin M) (hcol : IsCollision (f STEP1 STEP2 H) a b) :
    IsCollision H a b ∧ a.1 ≠ STEP1 ∧ b.1 ≠ STEP1 := by
  obtain ⟨hab, hfab⟩ := hcol
  by_cases ha : a.1 = STEP1 <;> by_cases hb : b.1 = STEP1
  · -- both in the shortcut lane: `(STEP1, x) ↦ (STEP2, x)` is one-to-one
    exfalso
    apply hab
    simp [f, ha, hb] at hfab
    exact Prod.ext (ha.trans hb.symm) hfab
  · -- different lanes: the output tags `STEP2` and `STEP1` differ
    exfalso
    simp [f, ha, hb] at hfab
    exact hne hfab.1.symm
  · exfalso
    simp [f, ha, hb] at hfab
    exact hne hfab.1
  · -- both in the normal lane: a collision in `H`
    simp [f, ha, hb] at hfab
    exact ⟨⟨hab, hfab⟩, ha, hb⟩

variable {R : Type}

/-- `f` is second-preimage resistant whenever `H` is: the *same* attacker wins the
second-preimage game against `H` at every sample point where it wins against `f`. -/
theorem f_second_preimage_resistant [FinEnum R] (hne : STEP1 ≠ STEP2)
    (H : Fin T × Fin M → Fin M) (A : R → Fin T × Fin M → Fin T × Fin M) :
    advSPR (f STEP1 STEP2 H) A ≤ advSPR H A :=
  prob_mono (fun _ hs => (f_collision_resistant hne H _ _ ⟨hs.1, hs.2⟩).1)

/-- **The reduction of Claim 1b.**  Given an `H`-challenge `z`, feed `(STEP1, z)` to the
inverter for `f` and output whatever it returns (read as the `H`-input `tag' ‖ x'`). -/
def reduceToH (STEP1 : Fin T) (A : R → Fin T × Fin M → Fin T × Fin M) :
    R → Fin M → Fin T × Fin M :=
  fun r z => A r (STEP1, z)

/-- Pointwise core of Claim 1b: on the *same* random input `(tag, x)` and the same coins,
if the inverter for `f` wins, then either the reduction wins against `H`, or we are in
the rare case `tag = STEP1`. -/
theorem f_one_way_pointwise (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (A : R → Fin T × Fin M → Fin T × Fin M) (s : R × (Fin T × Fin M))
    (hwin : owfWin (f STEP1 STEP2 H) A s) :
    owfWin H (reduceToH STEP1 A) s ∨ s.2.1 = STEP1 := by
  by_cases ht : s.2.1 = STEP1
  · exact Or.inr ht
  · left
    -- normal case: the challenge is `y = (STEP1, H (tag, x))`
    unfold owfWin at hwin
    rw [f_normal STEP1 STEP2 H s.2 ht] at hwin
    show H (A s.1 (STEP1, H s.2)) = H s.2
    by_cases hp : (A s.1 (STEP1, H s.2)).1 = STEP1
    · -- the shortcut lane never outputs tag `STEP1`
      exfalso
      simp [f, hp] at hwin
      exact hne hwin.1.symm
    · -- so the returned preimage lies in the normal lane and inverts `H`
      rw [f_normal STEP1 STEP2 H _ hp] at hwin
      exact (Prod.mk.inj hwin).2

variable [FinEnum R]

/-- Claim 1b as exact counting: the inverter for `f` wins on at most
`#{reduction wins} + #{tag = STEP1}` sample points, and `#{tag = STEP1} = |R| · M`. -/
theorem f_one_way_count (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (A : R → Fin T × Fin M → Fin T × Fin M) :
    owfWins (f STEP1 STEP2 H) A ≤ owfWins H (reduceToH STEP1 A) + card R * M := by
  have h1 : owfWins (f STEP1 STEP2 H) A ≤
      count (fun s : R × (Fin T × Fin M) =>
        owfWin H (reduceToH STEP1 A) s ∨ s.2.1 = STEP1) :=
    count_mono (f_one_way_pointwise hne H A)
  have h2 := count_or_le (owfWin H (reduceToH STEP1 A))
    (fun s : R × (Fin T × Fin M) => s.2.1 = STEP1)
  have h3 : count (fun s : R × (Fin T × Fin M) => s.2.1 = STEP1) = card R * M := by
    have e1 : count (fun s : R × (Fin T × Fin M) => s.2.1 = STEP1) =
        card R * count (fun v : Fin T × Fin M => v.1 = STEP1) :=
      count_snd (fun v : Fin T × Fin M => v.1 = STEP1)
    have e2 : count (fun v : Fin T × Fin M => v.1 = STEP1) =
        count (fun t : Fin T => t = STEP1) * card (Fin M) :=
      count_fst (fun t : Fin T => t = STEP1)
    rw [e1, e2, count_eq, card_fin, Nat.one_mul]
  unfold owfWins at *
  omega

/-- **Claim 1b: `f` is one-way whenever `H` is** (exact form).  For every inverter `A`
against `f`,

  `Adv_OWF(f, A) ≤ Adv_OWF(H, reduceToH A) + 1 / T`.

With `T = 2^128`: if `H` is `(t, ε)`-one-way then `f` is `(≈ t, ε + 2^-128)`-one-way. -/
theorem f_one_way (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (A : R → Fin T × Fin M → Fin T × Fin M) :
    advOWF (f STEP1 STEP2 H) A ≤ advOWF H (reduceToH STEP1 A) + 1 / (T : Rat) := by
  apply ratio_le_ratio_add _ _ (card R * M) _ T STEP1.pos (f_one_way_count hne H A)
  simp only [card_prod, card_fin]
  ac_rfl

/-- **Corollary: Lamport built from `f` is secure.**  Combining the Lamport reduction with
Claim 1b: for every Lamport forger `F` against `f`,

  `Adv_Lamport(f, F) ≤ 2L · (Adv_OWF(H, B) + 1 / T)`,

where `B = reduceToH (lamportInverter F)` is an explicit inverter for the base hash `H`. -/
theorem lamport_over_f_secure {L : Nat} (hne : STEP1 ≠ STEP2) (H : Fin T × Fin M → Fin M)
    (F : Lamport.Forger R (Fin T × Fin M) (Fin T × Fin M) L) :
    Lamport.advLamport (f STEP1 STEP2 H) F ≤
      2 * (L : Rat) *
        (advOWF H (reduceToH STEP1 (Lamport.lamportInverter (f STEP1 STEP2 H) F)) +
          1 / (T : Rat)) := by
  apply Rat.le_trans (Lamport.lamport_reduction (f STEP1 STEP2 H) F)
  apply Rat.mul_le_mul_of_nonneg_left (f_one_way hne H _)
  exact Rat.mul_nonneg (by decide) Rat.natCast_nonneg

end Claim1

/-! ## Claim 2: Winternitz with `f` is forgeable for any `w ≥ 3` -/

section Claim2
open Winternitz
variable {T M : Nat} {w k c : Nat}

/-- Step 1 of the attack, the message to be signed: `d_1 = 2` and every other digit
`w - 1`. -/
def mQuery (hw : 3 ≤ w) : Msg w k :=
  fun i => if i.val = 0 then ⟨2, by omega⟩ else ⟨w - 1, by omega⟩

/-- Step 3 of the attack, the forged message: identical to `mQuery` except that `d_1`
drops from `2` to `1`. -/
def mForge (hw : 3 ≤ w) : Msg w k :=
  fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨w - 1, by omega⟩

/-- Step 3 of the attack, the forged signature, computed from the signature `σ` on
`mQuery`:

* on chain 1, swap the tag back: output `(STEP1, z)` where `(STEP2, z)` was revealed;
* hash the lowest checksum component forward once with `f`;
* keep every other component unchanged. -/
def forgeSig (STEP1 STEP2 : Fin T) (H : Fin T × Fin M → Fin M)
    (σ : Chains (Fin T × Fin M) k c) : Chains (Fin T × Fin M) k c :=
  (fun i => if i.val = 0 then (STEP1, (σ.1 i).2) else σ.1 i,
   fun j => if j.val = 0 then f STEP1 STEP2 H (σ.2 j) else σ.2 j)

/-- **The explicit one-query Winternitz forger.**  It is deterministic (`R = Unit`),
ignores the public key, asks for a signature on `mQuery`, and outputs
`(mForge, forgeSig σ)`. -/
def forger (STEP1 STEP2 : Fin T) (H : Fin T × Fin M → Fin M) (hw : 3 ≤ w) :
    Forger Unit (Fin T × Fin M) w k c where
  query := fun _ _ => mQuery hw
  forge := fun _ _ σ => (mForge hw, forgeSig STEP1 STEP2 H σ)

/-- The forged message is new. -/
theorem mForge_ne_mQuery (hw : 3 ≤ w) (hk : 0 < k) : mForge (k := k) hw ≠ mQuery hw := by
  intro h
  have h0 := congrArg Fin.val (congrFun h ⟨0, hk⟩)
  simp [mForge, mQuery] at h0

/-- `C(m) = w - 3` for the queried message. -/
theorem checksum_mQuery (hw : 3 ≤ w) (hk : 0 < k) :
    checksum (mQuery (k := k) hw) = w - 3 := by
  unfold checksum
  rw [finSum_head hk _ (fun i hi => by simp [mQuery, hi])]
  simp only [mQuery, ↓reduceIte]
  omega

/-- `C(m*) = w - 2` for the forged message. -/
theorem checksum_mForge (hw : 3 ≤ w) (hk : 0 < k) :
    checksum (mForge (k := k) hw) = w - 2 := by
  unfold checksum
  rw [finSum_head hk _ (fun i hi => by simp [mForge, hi])]
  simp only [mForge, ↓reduceIte]
  omega

/-- A checksum below `w` occupies only the lowest checksum digit: every other checksum
digit is `0`. -/
theorem chkDigit_of_checksum_lt (m : Msg w k) (hlt : checksum m < w) (j : Fin c) :
    chkDigit m j = if j.val = 0 then checksum m else 0 := by
  unfold chkDigit
  by_cases hj : j.val = 0
  · simp [hj, Nat.mod_eq_of_lt hlt]
  · have hpow : w ≤ w ^ j.val := Nat.le_self_pow hj w
    simp [hj, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]

variable {STEP1 STEP2 : Fin T}

/-- **Heart of Claim 2.**  Whenever the first chain's secret does not carry tag `STEP1`,
the forged signature is *exactly* the honest signature on the forged message `m*`: the
attacker has stepped backwards from `v_2 = (STEP2, z)` to `v_1 = (STEP1, z)` on chain 1. -/
theorem forgeSig_sign (H : Fin T × Fin M → Fin M) (hw : 3 ≤ w) (hk : 0 < k)
    (sk : Chains (Fin T × Fin M) k c) (hgood : (sk.1 ⟨0, hk⟩).1 ≠ STEP1) :
    forgeSig STEP1 STEP2 H (sign (f STEP1 STEP2 H) sk (mQuery hw)) =
      sign (f STEP1 STEP2 H) sk (mForge hw) := by
  apply Prod.ext
  · funext i
    by_cases hi : i.val = 0
    · -- chain 1: `v_2 = f (f v_0) = (STEP2, z)` is revealed; output `(STEP1, z) = f v_0 = v_1`
      obtain rfl : i = ⟨0, hk⟩ := Fin.ext hi
      show (STEP1, (iter (f STEP1 STEP2 H) 2 (sk.1 ⟨0, hk⟩)).2) =
        iter (f STEP1 STEP2 H) 1 (sk.1 ⟨0, hk⟩)
      show (STEP1, (f STEP1 STEP2 H (f STEP1 STEP2 H (sk.1 ⟨0, hk⟩))).2) =
        f STEP1 STEP2 H (sk.1 ⟨0, hk⟩)
      rw [f_normal STEP1 STEP2 H _ hgood, f_shortcut]
    · -- every other message chain: digit `w - 1` in both messages, component unchanged
      simp [forgeSig, sign, mQuery, mForge, hi]
  · funext j
    have hq : chkDigit (mQuery (k := k) hw) j = if j.val = 0 then w - 3 else 0 := by
      rw [chkDigit_of_checksum_lt _ (by rw [checksum_mQuery hw hk]; omega), checksum_mQuery hw hk]
    have hf : chkDigit (mForge (k := k) hw) j = if j.val = 0 then w - 2 else 0 := by
      rw [chkDigit_of_checksum_lt _ (by rw [checksum_mForge hw hk]; omega), checksum_mForge hw hk]
    by_cases hj : j.val = 0
    · -- lowest checksum chain: digit goes from `w - 3` to `w - 2`, one hash forward
      simp only [forgeSig, sign, hq, hf, hj, ↓reduceIte]
      rw [← iter_succ (f STEP1 STEP2 H)]
      congr 1
      omega
    · -- higher checksum chains: digit `0` in both messages, component unchanged
      simp [forgeSig, sign, hq, hf, hj]

/-- For every key whose chain-1 secret has `tag₀ ≠ STEP1`, `Verify` accepts the forgery. -/
theorem forgery_verifies (H : Fin T × Fin M → Fin M) (hw : 3 ≤ w) (hk : 0 < k)
    (sk : Chains (Fin T × Fin M) k c) (hgood : (sk.1 ⟨0, hk⟩).1 ≠ STEP1) :
    verify (f STEP1 STEP2 H) (keyGen (f STEP1 STEP2 H) w sk) (mForge hw)
      (forgeSig STEP1 STEP2 H (sign (f STEP1 STEP2 H) sk (mQuery hw))) = true := by
  rw [forgeSig_sign H hw hk sk hgood]
  exact winternitz_correct (by omega) _ _ _

/-- For every such key the forger wins the one-time unforgeability game. -/
theorem forger_wins (H : Fin T × Fin M → Fin M) (hw : 3 ≤ w) (hk : 0 < k)
    (sk : Chains (Fin T × Fin M) k c) (hgood : (sk.1 ⟨0, hk⟩).1 ≠ STEP1) :
    forgerWins (f STEP1 STEP2 H) (forger STEP1 STEP2 H hw) () sk :=
  ⟨mForge_ne_mQuery hw hk, forgery_verifies H hw hk sk hgood⟩

/-- Exactly a `(T - 1) / T` fraction of all keys has `tag₀ ≠ STEP1` on chain 1. -/
theorem count_good_keys (STEP1 : Fin T) (hk : 0 < k) :
    T * count (fun s : Unit × Chains (Fin T × Fin M) k c => (s.2.1 ⟨0, hk⟩).1 ≠ STEP1) =
      (T - 1) * card (Unit × Chains (Fin T × Fin M) k c) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h1 : count (fun s : Unit × Chains (Fin T × Fin M) (k' + 1) c =>
        (s.2.1 ⟨0, hk⟩).1 ≠ STEP1) =
      card Unit * count (fun sk : Chains (Fin T × Fin M) (k' + 1) c =>
        (sk.1 ⟨0, hk⟩).1 ≠ STEP1) :=
    count_snd (fun sk : Chains (Fin T × Fin M) (k' + 1) c => (sk.1 ⟨0, hk⟩).1 ≠ STEP1)
  have h2 : count (fun sk : Chains (Fin T × Fin M) (k' + 1) c => (sk.1 ⟨0, hk⟩).1 ≠ STEP1) =
      count (fun g : Fin (k' + 1) → Fin T × Fin M => (g ⟨0, hk⟩).1 ≠ STEP1) *
        card (Fin c → Fin T × Fin M) :=
    count_fst (fun g : Fin (k' + 1) → Fin T × Fin M => (g ⟨0, hk⟩).1 ≠ STEP1)
  have h3 : count (fun g : Fin (k' + 1) → Fin T × Fin M => (g ⟨0, hk⟩).1 ≠ STEP1) =
      count (fun v : Fin T × Fin M => v.1 ≠ STEP1) * card (Fin k' → Fin T × Fin M) :=
    count_tuple_head (fun v : Fin T × Fin M => v.1 ≠ STEP1)
  have h4 : count (fun v : Fin T × Fin M => v.1 ≠ STEP1) =
      count (fun t : Fin T => t ≠ STEP1) * card (Fin M) :=
    count_fst (fun t : Fin T => t ≠ STEP1)
  have h5 : count (fun t : Fin T => t ≠ STEP1) = T - 1 := by
    have h : count (fun t : Fin T => t = STEP1) + count (fun t : Fin T => t ≠ STEP1) =
        card (Fin T) := count_add_count_not (fun t : Fin T => t = STEP1)
    rw [count_eq, card_fin] at h
    omega
  rw [h1, h2, h3, h4, h5]
  simp only [card_prod, card_unit, card_tuple_succ, card_fin, Nat.one_mul]
  ac_rfl

variable (STEP1 STEP2)

/-- Claim 2 as exact counting: the forger wins on at least a `(T - 1) / T` fraction of all
keys, `(T - 1) · #keys ≤ T · #{forger wins}`. -/
theorem forgery_count (H : Fin T × Fin M → Fin M) (hw : 3 ≤ w) (hk : 0 < k) :
    (T - 1) * card (Unit × Chains (Fin T × Fin M) k c) ≤
      T * winternitzWins (f STEP1 STEP2 H) (forger (k := k) (c := c) STEP1 STEP2 H hw) := by
  rw [← count_good_keys STEP1 hk]
  exact Nat.mul_le_mul_left T (count_mono (fun s hs => forger_wins H hw hk s.2 hs))

/-- **Claim 2: Winternitz with `f` is forgeable for any `w ≥ 3`.**  For every base
`w ≥ 3`, every number `k ≥ 1` of message digits, every number `c` of checksum digits, and
*every* base hash `H`:

1. the forged message differs from the signed one, `m* ≠ m`;
2. for EVERY key whose chain-1 secret has `tag₀ ≠ STEP1`, `Verify` accepts the forged
   signature on `m*`;
3. hence the explicit one-query forger wins with probability at least `1 - 1 / T` over a
   uniformly random key (`1 - 2^-128` for the article's `T = 2^128`).

Nothing is assumed about the checksum width, so this covers in particular every proper
parameter set (`c ≥ 1` and `k (w - 1) < w ^ c`).  `0 < M` only says that the payload
space is non-empty. -/
theorem winternitz_over_f_forgeable (H : Fin T × Fin M → Fin M) (hw : 3 ≤ w) (hk : 0 < k)
    (hM : 0 < M) :
    mForge (k := k) hw ≠ mQuery hw ∧
    (∀ sk : Chains (Fin T × Fin M) k c, (sk.1 ⟨0, hk⟩).1 ≠ STEP1 →
      verify (f STEP1 STEP2 H) (keyGen (f STEP1 STEP2 H) w sk) (mForge hw)
        (forgeSig STEP1 STEP2 H (sign (f STEP1 STEP2 H) sk (mQuery hw))) = true) ∧
    1 - 1 / (T : Rat) ≤
      advWinternitz (f STEP1 STEP2 H) (forger (k := k) (c := c) STEP1 STEP2 H hw) := by
  refine ⟨mForge_ne_mQuery hw hk, fun sk hgood => forgery_verifies H hw hk sk hgood, ?_⟩
  apply one_sub_le_ratio _ _ T STEP1.pos _ (forgery_count STEP1 STEP2 H hw hk)
  exact card_pos_of (((), (fun _ => (STEP1, ⟨0, hM⟩), fun _ => (STEP1, ⟨0, hM⟩))) :
    Unit × Chains (Fin T × Fin M) k c)

end Claim2

end Counterexample

end HashBased
