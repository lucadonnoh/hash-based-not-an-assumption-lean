/-
# One-wayness

The article's one-wayness game for `f : α → β`:

1. pick `x` uniformly at random;
2. compute `y = f x` and give `y` to the attacker;
3. the attacker outputs some `x'`;
4. the attacker wins if `f x' = y`.

Attackers ("inverters") are arbitrary functions `A : R → β → α`, where `R` is a finite
type of random coins (take `R = Unit` for a deterministic attacker).  The sample space of
the game is `R × α`, with the uniform distribution, and the advantage is the *exact*
rational number `#{(r, x) | f (A r (f x)) = f x} / (|R| · |α|)`.

"`f` is `(t, ε)`-one-way" means: every attacker with running time at most `t` has
advantage at most `ε`.  Running time is not modelled here.  Instead, every reduction in
this repository is an explicit black-box program whose advantage is related to the
advantage of the attacker it wraps by an exact inequality (the standard
"concrete security" formulation).
-/
import HashBased.Counting

set_option autoImplicit false

namespace HashBased

section
variable {R α β : Type} [DecidableEq β]

/-- The event "inverter `A` wins the one-wayness game for `f`" at the sample point
`s = (r, x)`: `r` are the inverter's coins and `x` is the secret input. -/
def owfWin (f : α → β) (A : R → β → α) (s : R × α) : Prop :=
  f (A s.1 (f s.2)) = f s.2

instance (f : α → β) (A : R → β → α) : DecidablePred (owfWin f A) :=
  fun s => inferInstanceAs (Decidable (f (A s.1 (f s.2)) = f s.2))

variable [FinEnum R] [FinEnum α]

/-- Number of sample points `(r, x)` on which the inverter wins. -/
def owfWins (f : α → β) (A : R → β → α) : Nat := count (owfWin f A)

/-- The inverter's exact winning probability `Adv_OWF(f, A)`. -/
def advOWF (f : α → β) (A : R → β → α) : Rat := prob (owfWin f A)

theorem advOWF_eq (f : α → β) (A : R → β → α) :
    advOWF f A = (owfWins f A : Rat) / (card (R × α) : Rat) := rfl

theorem advOWF_nonneg (f : α → β) (A : R → β → α) : 0 ≤ advOWF f A := prob_nonneg _

end

/-! ## Collisions and second preimages

The other two classic properties from the article.  They are only used to state that the
counterexample `f` inherits them from `H`. -/

/-- **Collision:** a pair of distinct inputs `a ≠ b` with `g a = g b`. -/
def IsCollision {α β : Type} (g : α → β) (a b : α) : Prop := a ≠ b ∧ g a = g b

section
variable {R α β : Type} [DecidableEq α] [DecidableEq β]

/-- The event "attacker `A` wins the second-preimage game for `g`" at the sample point
`s = (r, x)`: given the random input `x`, it outputs a *different* `x' ≠ x` with
`g x' = g x`. -/
def sprWin (g : α → β) (A : R → α → α) (s : R × α) : Prop :=
  A s.1 s.2 ≠ s.2 ∧ g (A s.1 s.2) = g s.2

instance (g : α → β) (A : R → α → α) : DecidablePred (sprWin g A) :=
  fun s => inferInstanceAs (Decidable (A s.1 s.2 ≠ s.2 ∧ g (A s.1 s.2) = g s.2))

/-- The attacker's exact winning probability in the second-preimage game. -/
def advSPR [FinEnum R] [FinEnum α] (g : α → β) (A : R → α → α) : Rat := prob (sprWin g A)

end

end HashBased
