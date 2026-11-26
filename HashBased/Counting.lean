/-
# Exact counting over finite types

A tiny, dependency-free replacement for the fragment of Mathlib's `Fintype` /
`Finset.card` that the article needs.  Everything in this repository is stated as
*exact counting* over finite sample spaces:

* `FinEnum α`  : `α` is finite, witnessed by a duplicate-free list of all its elements
                 (the same data as Mathlib's `Fintype`, with a list instead of a `Finset`);
* `card α`     : the number of elements of `α`;
* `count p`    : the number of elements of `α` satisfying the decidable predicate `p`;
* `prob p`     : the exact rational probability `count p / card α` that a uniformly
                 random element of `α` satisfies `p`.

No floating point, no real numbers, no axioms beyond Lean's standard three.

The optional package in `mathlib-bridge/` proves that these notions coincide with
Mathlib's: `card α = Fintype.card α`, `count p = (Finset.univ.filter p).card`, and
`prob p` is the measure of `{ω | p ω}` under Mathlib's uniform distribution.
-/
set_option autoImplicit false

namespace HashBased

/-- A finite type, presented by a duplicate-free list containing every element. -/
class FinEnum (α : Type) where
  /-- The list of all elements. -/
  elems : List α
  /-- No element is listed twice. -/
  nodup : elems.Nodup
  /-- Every element is listed. -/
  complete : ∀ a : α, a ∈ elems

open FinEnum (elems)

/-- Number of elements of a finite type. -/
def card (α : Type) [FinEnum α] : Nat := (elems (α := α)).length

/-- Number of elements of a finite type satisfying `p`. -/
def count {α : Type} [FinEnum α] (p : α → Prop) [DecidablePred p] : Nat :=
  (elems (α := α)).countP (fun a => decide (p a))

/-- Equality of tuples is decidable (check every entry). -/
instance instDecidableEqTuple {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun g h => decidable_of_iff (∀ i, g i = h i) ⟨funext, fun e _ => e ▸ rfl⟩

/-! ## Generic list lemmas -/

section ListLemmas
variable {α β γ : Type}

/-- A duplicate-free list contained in another list is no longer than it. -/
theorem length_le_of_nodup_of_subset {l₁ l₂ : List α} (hn : l₁.Nodup)
    (hs : ∀ a ∈ l₁, a ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ l₂ := hs a (by simp)
    obtain ⟨s, u, rfl⟩ := List.append_of_mem ha
    have hn' := List.nodup_cons.mp hn
    have hle : t.length ≤ (s ++ u).length := ih hn'.2 (fun x hx => by
      have hx2 := hs x (List.mem_cons_of_mem _ hx)
      have hxa : x ≠ a := fun h => hn'.1 (h ▸ hx)
      simp only [List.mem_append, List.mem_cons] at hx2 ⊢
      rcases hx2 with h | h | h
      · exact Or.inl h
      · exact absurd h hxa
      · exact Or.inr h)
    simp only [List.length_append, List.length_cons] at hle ⊢
    omega

/-- Lists of "pairs" `mk a b` built from two duplicate-free lists are duplicate-free. -/
theorem nodup_flatMap_map {l : List α} {l' : List β} (mk : α → β → γ)
    (inj : ∀ a b a' b', mk a b = mk a' b' → a = a' ∧ b = b')
    (hl : l.Nodup) (hl' : l'.Nodup) : (l.flatMap fun a => l'.map (mk a)).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hl'.imp (fun h e => h (inj _ _ _ _ e).2)
  · refine hl.imp (fun hne x hx y hy e => ?_)
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b', _, rfl⟩ := List.mem_map.mp hy
    exact hne (inj _ _ _ _ e).1

theorem mem_flatMap_map {l : List α} {l' : List β} (mk : α → β → γ) {a : α} {b : β}
    (ha : a ∈ l) (hb : b ∈ l') : mk a b ∈ l.flatMap fun a => l'.map (mk a) :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

/-- Counting a "rectangle" predicate over a list of pairs. -/
theorem countP_flatMap_map (mk : α → β → γ) (P : α → Bool) (Q : β → Bool) (R : γ → Bool)
    (h : ∀ a b, R (mk a b) = (P a && Q b)) (l : List α) (l' : List β) :
    (l.flatMap fun a => l'.map (mk a)).countP R = l.countP P * l'.countP Q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_map, List.countP_cons]
    have hRa : List.countP (R ∘ mk a) l' = if P a then l'.countP Q else 0 := by
      cases hP : P a <;> simp [Function.comp_def, h, hP]
    rw [hRa]
    cases P a <;> simp [Nat.add_mul, Nat.add_comm]

end ListLemmas

/-! ## Basic facts about `count` -/

section Count
variable {α β : Type} [FinEnum α] [FinEnum β]

theorem count_mono {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a → q a) : count p ≤ count q :=
  List.countP_mono_left (fun a _ hp => by simpa using h a (by simpa using hp))

theorem count_congr {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a ↔ q a) : count p = count q :=
  Nat.le_antisymm (count_mono fun a => (h a).1) (count_mono fun a => (h a).2)

theorem count_le_card (p : α → Prop) [DecidablePred p] : count p ≤ card α :=
  List.countP_le_length

theorem count_true : count (fun _ : α => True) = card α := by
  simp [count, card]

theorem count_false : count (fun _ : α => False) = 0 := by
  simp [count]

/-- If no element satisfies `p`, the count is zero. -/
theorem count_eq_zero {p : α → Prop} [DecidablePred p] (h : ∀ a, ¬ p a) : count p = 0 := by
  rw [← count_false (α := α)]
  exact count_congr (fun a => ⟨fun hp => h a hp, False.elim⟩)

/-- A positive count exhibits a witness. -/
theorem exists_of_count_pos {p : α → Prop} [DecidablePred p] (h : 0 < count p) : ∃ a, p a := by
  obtain ⟨a, _, ha⟩ := List.countP_pos_iff.mp h
  exact ⟨a, by simpa using ha⟩

/-- A type with an element has positive cardinality. -/
theorem card_pos_of (a : α) : 0 < card α :=
  List.length_pos_of_mem (FinEnum.complete a)

/-- Union bound. -/
theorem count_or_le (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    count (fun a => p a ∨ q a) ≤ count p + count q := by
  unfold count
  generalize (elems (α := α)) = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons] at ih ⊢
    by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq] at ih ⊢ <;> omega

/-- A predicate and its complement partition the type. -/
theorem count_add_count_not (p : α → Prop) [DecidablePred p] :
    count p + count (fun a => ¬ p a) = card α := by
  unfold count card
  generalize (elems (α := α)) = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons] at ih ⊢
    by_cases hp : p a <;> simp [hp] at ih ⊢ <;> omega

/-- Exactly one element equals a given one. -/
theorem count_eq [DecidableEq α] (a : α) : count (fun x : α => x = a) = 1 := by
  have h := (FinEnum.nodup (α := α)).count_of_mem (FinEnum.complete a)
  unfold count
  rw [← h, List.count_eq_countP]
  rfl

/-- **Counting through a covering map.**  If every `p`-element is the `g`-image of
some `q`-element, then there are at most as many `p`-elements as `q`-elements. -/
theorem count_le_of_surj {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (g : β → α) (h : ∀ a, p a → ∃ b, q b ∧ g b = a) : count p ≤ count q := by
  unfold count
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have h1 : ((elems (α := α)).filter (fun a => decide (p a))).length ≤
      (((elems (α := β)).filter (fun b => decide (q b))).map g).length := by
    apply length_le_of_nodup_of_subset
    · exact List.Pairwise.filter _ FinEnum.nodup
    · intro a ha
      have hp : p a := by simpa using (List.mem_filter.mp ha).2
      obtain ⟨b, hq, rfl⟩ := h a hp
      exact List.mem_map.mpr
        ⟨b, List.mem_filter.mpr ⟨FinEnum.complete b, by simpa using hq⟩, rfl⟩
  simpa using h1

end Count

/-! ## Instances: `Fin n`, `Bool`, `Unit`, products, sums, and tuples `Fin n → α` -/

instance (n : Nat) : FinEnum (Fin n) where
  elems := List.finRange n
  nodup := List.nodup_finRange n
  complete := List.mem_finRange

instance : FinEnum Bool where
  elems := [false, true]
  nodup := by decide
  complete := by intro b; cases b <;> simp

instance : FinEnum Unit where
  elems := [()]
  nodup := by simp
  complete := by intro u; simp

@[simp] theorem card_fin (n : Nat) : card (Fin n) = n := by
  simp [card, elems]

@[simp] theorem card_bool : card Bool = 2 := rfl

@[simp] theorem card_unit : card Unit = 1 := rfl

section Prod
variable {α β : Type} [FinEnum α] [FinEnum β]

instance : FinEnum (α × β) where
  elems := (elems (α := α)).flatMap fun a => (elems (α := β)).map (Prod.mk a)
  nodup := nodup_flatMap_map Prod.mk (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩)
    FinEnum.nodup FinEnum.nodup
  complete := fun (a, b) => mem_flatMap_map Prod.mk (FinEnum.complete a) (FinEnum.complete b)

/-- Counting a "rectangle" in a product: the two coordinates are independent. -/
theorem count_prod (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q] :
    count (fun c : α × β => p c.1 ∧ q c.2) = count p * count q :=
  countP_flatMap_map Prod.mk _ _ _ (fun a b => by simp) _ _

theorem card_prod : card (α × β) = card α * card β := by
  rw [← count_true (α := α × β), ← count_true (α := α), ← count_true (α := β),
    ← count_prod]
  exact count_congr (fun _ => by simp)

theorem count_fst (p : α → Prop) [DecidablePred p] :
    count (fun c : α × β => p c.1) = count p * card β := by
  rw [← count_true (α := β), ← count_prod]
  exact count_congr (fun _ => by simp)

theorem count_snd (q : β → Prop) [DecidablePred q] :
    count (fun c : α × β => q c.2) = card α * count q := by
  rw [← count_true (α := α), ← count_prod]
  exact count_congr (fun _ => by simp)

end Prod

section Sum
variable {α β : Type} [FinEnum α] [FinEnum β]

instance : FinEnum (α ⊕ β) where
  elems := (elems (α := α)).map Sum.inl ++ (elems (α := β)).map Sum.inr
  nodup := by
    unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (FinEnum.nodup (α := α)).imp (fun h e => h (Sum.inl.inj e))
    · rw [List.pairwise_map]
      exact (FinEnum.nodup (α := β)).imp (fun h e => h (Sum.inr.inj e))
    · intro x hx y hy e
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      cases e
  complete := by
    intro s
    cases s with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, FinEnum.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, FinEnum.complete b, rfl⟩)

theorem card_sum : card (α ⊕ β) = card α + card β := by
  simp [card, elems]

end Sum

/-! ### Tuples -/

section Tuple
variable {α : Type}

/-- Prepend an entry to a tuple. -/
def vcons {n : Nat} (a : α) (g : Fin n → α) : Fin (n + 1) → α :=
  fun i => Fin.cases (motive := fun _ => α) a g i

@[simp] theorem vcons_zero {n : Nat} (a : α) (g : Fin n → α) : vcons a g 0 = a := rfl

@[simp] theorem vcons_succ {n : Nat} (a : α) (g : Fin n → α) (i : Fin n) :
    vcons a g i.succ = g i := by
  simp [vcons]

theorem vcons_eta {n : Nat} (g : Fin (n + 1) → α) : vcons (g 0) (fun i => g i.succ) = g := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp

theorem vcons_inj {n : Nat} {a a' : α} {g g' : Fin n → α} (h : vcons a g = vcons a' g') :
    a = a' ∧ g = g' := by
  refine ⟨?_, funext fun i => ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h i.succ

variable [FinEnum α]

/-- All tuples of length `n`. -/
def tupleElems (α : Type) [FinEnum α] : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => i.elim0]
  | n + 1 => (elems (α := α)).flatMap fun a => (tupleElems α n).map (vcons a)

theorem tupleElems_nodup : ∀ n : Nat, (tupleElems α n).Nodup
  | 0 => by simp [tupleElems]
  | n + 1 => nodup_flatMap_map vcons (fun _ _ _ _ h => vcons_inj h) FinEnum.nodup
      (tupleElems_nodup n)

theorem tupleElems_complete : ∀ (n : Nat) (g : Fin n → α), g ∈ tupleElems α n
  | 0, g => by
    have : g = fun i => i.elim0 := funext fun i => i.elim0
    simp [tupleElems, this]
  | n + 1, g => by
    rw [← vcons_eta g]
    exact mem_flatMap_map vcons (FinEnum.complete _) (tupleElems_complete n _)

instance (n : Nat) : FinEnum (Fin n → α) where
  elems := tupleElems α n
  nodup := tupleElems_nodup n
  complete := tupleElems_complete n

/-- Counting a "rectangle" in a tuple space: the first entry is independent of the rest. -/
theorem count_tuple_succ {n : Nat} (p : α → Prop) (q : (Fin n → α) → Prop)
    [DecidablePred p] [DecidablePred q] :
    count (fun g : Fin (n + 1) → α => p (g 0) ∧ q (fun i => g i.succ)) = count p * count q :=
  countP_flatMap_map vcons _ _ _ (fun a g => by simp) _ _

theorem card_tuple_zero : card (Fin 0 → α) = 1 := rfl

theorem card_tuple_succ (n : Nat) : card (Fin (n + 1) → α) = card α * card (Fin n → α) := by
  rw [← count_true (α := Fin (n + 1) → α), ← count_true (α := α),
    ← count_true (α := Fin n → α), ← count_tuple_succ]
  exact count_congr (fun _ => by simp)

theorem card_tuple (n : Nat) : card (Fin n → α) = card α ^ n := by
  induction n with
  | zero => simp [card_tuple_zero]
  | succ n ih => rw [card_tuple_succ, ih, Nat.pow_succ, Nat.mul_comm]

/-- Number of tuples whose first entry satisfies `p`. -/
theorem count_tuple_head {n : Nat} (p : α → Prop) [DecidablePred p] :
    count (fun g : Fin (n + 1) → α => p (g 0)) = count p * card (Fin n → α) := by
  rw [← count_true (α := Fin n → α), ← count_tuple_succ]
  exact count_congr (fun _ => by simp)

end Tuple

/-! ## Finite sums over `Fin n` -/

/-- `finSum n g = g 0 + g 1 + ⋯ + g (n-1)`, i.e. the sum of the list `[g 0, …, g (n-1)]`
(built from the core functions `List.ofFn` and `List.sum`). -/
def finSum (n : Nat) (g : Fin n → Nat) : Nat := (List.ofFn g).sum

theorem finSum_zero (g : Fin 0 → Nat) : finSum 0 g = 0 := by
  simp [finSum]

theorem finSum_succ {n : Nat} (g : Fin (n + 1) → Nat) :
    finSum (n + 1) g = g 0 + finSum n (fun i => g i.succ) := by
  simp [finSum, List.ofFn_succ]

theorem finSum_le_finSum : ∀ {n : Nat} {g g' : Fin n → Nat}, (∀ i, g i ≤ g' i) →
    finSum n g ≤ finSum n g'
  | 0, _, _, _ => by simp [finSum_zero]
  | _ + 1, _, _, h => by
    rw [finSum_succ, finSum_succ]
    exact Nat.add_le_add (h 0) (finSum_le_finSum fun i => h i.succ)

/-- A sum strictly increases if no term decreases and some term strictly increases. -/
theorem finSum_lt_finSum : ∀ {n : Nat} {g g' : Fin n → Nat}, (∀ i, g i ≤ g' i) →
    (∃ i, g i < g' i) → finSum n g < finSum n g'
  | 0, _, _, _, ⟨i, _⟩ => i.elim0
  | n + 1, g, g', h, ⟨i, hi⟩ => by
    have h0 := h 0
    have hrest : finSum n (fun i => g i.succ) ≤ finSum n (fun i => g' i.succ) :=
      finSum_le_finSum fun i => h i.succ
    rw [finSum_succ, finSum_succ]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · omega
    · have : finSum n (fun i => g i.succ) < finSum n (fun i => g' i.succ) :=
        finSum_lt_finSum (fun i => h i.succ) ⟨j, hi⟩
      omega

theorem finSum_le_mul : ∀ {n : Nat} {g : Fin n → Nat} {b : Nat}, (∀ i, g i ≤ b) →
    finSum n g ≤ n * b
  | 0, _, _, _ => by simp [finSum_zero]
  | n + 1, g, b, h => by
    have h0 := h 0
    have hrest : finSum n (fun i => g i.succ) ≤ n * b := finSum_le_mul fun i => h i.succ
    rw [finSum_succ, Nat.add_mul]
    omega

theorem finSum_eq_zero : ∀ {n : Nat} {g : Fin n → Nat}, (∀ i, g i = 0) → finSum n g = 0
  | 0, _, _ => finSum_zero _
  | n + 1, g, h => by
    rw [finSum_succ, h 0, finSum_eq_zero fun i => h i.succ]

/-- A sum whose terms all vanish except possibly the first equals its first term. -/
theorem finSum_head {n : Nat} (hn : 0 < n) (g : Fin n → Nat)
    (h : ∀ i : Fin n, i.val ≠ 0 → g i = 0) : finSum n g = g ⟨0, hn⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    rw [finSum_succ, finSum_eq_zero fun i => h i.succ (by simp)]
    rfl

/-! ## Exact rational probabilities -/

/-- The probability that a uniformly random element of the finite type `Ω` satisfies `p`,
as an exact rational number. -/
def prob {Ω : Type} [FinEnum Ω] (p : Ω → Prop) [DecidablePred p] : Rat :=
  (count p : Rat) / (card Ω : Rat)

theorem prob_eq {Ω : Type} [FinEnum Ω] (p : Ω → Prop) [DecidablePred p] :
    prob p = (count p : Rat) / (card Ω : Rat) := rfl

theorem ratio_nonneg (a b : Nat) : (0 : Rat) ≤ (a : Rat) / b := by
  rw [Rat.div_def]
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  · exact Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hb)))

theorem prob_nonneg {Ω : Type} [FinEnum Ω] (p : Ω → Prop) [DecidablePred p] : 0 ≤ prob p :=
  ratio_nonneg _ _

/-! The three lemmas below turn *cross-multiplied* inequalities between natural-number
counts into the corresponding inequalities between exact rational probabilities.  They are
the only place where division appears, and they take care of empty sample spaces
(`x / 0 = 0` in Lean). -/

/-- `a / b ≤ K · (c / d)` from the cross-multiplied `a · d ≤ K · c · b`. -/
theorem ratio_le_mul_ratio (a b c d K : Nat) (hab : a ≤ b) (hd : 0 < a → 0 < d)
    (h : a * d ≤ K * c * b) : (a : Rat) / b ≤ K * ((c : Rat) / d) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have h0 : ((0 : Nat) : Rat) / b = 0 := by simp [Rat.div_def]
    rw [h0]
    exact Rat.mul_nonneg Rat.natCast_nonneg (ratio_nonneg c d)
  · have hb' : (0 : Rat) < b := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le ha hab)
    have hd' : (0 : Rat) < d := Rat.natCast_pos.mpr (hd ha)
    have h' : (a : Rat) * d ≤ K * c * b := by
      have := Rat.natCast_le_natCast.mpr h
      simpa [Rat.natCast_mul] using this
    apply Rat.le_of_mul_le_mul_right (c := (b : Rat) * d) _ (Rat.mul_pos hb' hd')
    have e1 : (a : Rat) / b * (b * d) = a * d := by grind
    have e2 : (K : Rat) * (c / d) * (b * d) = K * c * b := by grind
    rw [e1, e2]
    exact h'

/-- `a / d ≤ b / d + 1 / T` from `a ≤ b + e` where `e / d = 1 / T`. -/
theorem ratio_le_ratio_add (a b e d T : Nat) (hT : 0 < T) (h : a ≤ b + e) (he : e * T = d) :
    (a : Rat) / d ≤ (b : Rat) / d + 1 / T := by
  have hT' : (0 : Rat) < T := Rat.natCast_pos.mpr hT
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : ∀ x : Rat, x / ((0 : Nat) : Rat) = 0 := fun x => by simp [Rat.div_def]
    rw [h0, h0, Rat.zero_add, Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr hT')
  · have hd' : (0 : Rat) < d := Rat.natCast_pos.mpr hd
    have h' : (a : Rat) ≤ b + e := by
      have := Rat.natCast_le_natCast.mpr h
      simpa [Rat.natCast_add] using this
    have he' : (e : Rat) * T = d := by
      have := congrArg (Nat.cast (R := Rat)) he
      simpa [Rat.natCast_mul] using this
    apply Rat.le_of_mul_le_mul_right (c := (d : Rat)) _ hd'
    have e1 : (a : Rat) / d * d = a := by grind
    have e2 : ((b : Rat) / d + 1 / T) * d = b + e := by grind
    rw [e1, e2]
    exact h'

/-- Probabilities are monotone in the event. -/
theorem prob_mono {Ω : Type} [FinEnum Ω] {p q : Ω → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ ω, p ω → q ω) : prob p ≤ prob q := by
  unfold prob
  rw [Rat.div_def, Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (count_mono h))
  rcases Nat.eq_zero_or_pos (card Ω) with hb | hb
  · rw [hb]; simp
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hb))

/-- `1 - 1 / T ≤ wins / tot` from the cross-multiplied `(T - 1) · tot ≤ T · wins`. -/
theorem one_sub_le_ratio (wins tot T : Nat) (hT : 0 < T) (htot : 0 < tot)
    (h : (T - 1) * tot ≤ T * wins) : (1 : Rat) - 1 / T ≤ (wins : Rat) / tot := by
  have hT' : (0 : Rat) < T := Rat.natCast_pos.mpr hT
  have ht' : (0 : Rat) < tot := Rat.natCast_pos.mpr htot
  have h' : ((T : Rat) - 1) * tot ≤ T * wins := by
    have h2 : T * tot ≤ T * wins + tot := by
      have : T * tot = (T - 1) * tot + tot := by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
        simp [Nat.succ_mul]
      omega
    have := Rat.natCast_le_natCast.mpr h2
    simp only [Rat.natCast_mul, Rat.natCast_add] at this
    grind
  apply Rat.le_of_mul_le_mul_right (c := (T : Rat) * tot) _ (Rat.mul_pos hT' ht')
  have e1 : ((1 : Rat) - 1 / T) * (T * tot) = (T - 1) * tot := by grind
  have e2 : (wins : Rat) / tot * (T * tot) = T * wins := by grind
  rw [e1, e2]
  exact h'

end HashBased
