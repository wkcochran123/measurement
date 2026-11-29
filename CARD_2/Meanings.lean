/-
Meanings, the first part: the naturals, the integers and the ratios.

Meanings holds what a reading is taken to mean, as interfaces, in Lean's core and nothing else.  This file is the first
part and it is all Episode 13 imports.  It names nothing of the device.  It has no imports.

  1. Correspondence.  A way there and a way back that undo each other.
  2. Counted as the naturals.  `looks_like_ℕ_to_lean`.
  3. Balanced as the integers.  `looks_like_ℤ_to_lean`.
  4. Ratioed as the rationals.  Pairs from anything balanced.
  5. The least, the largest, and no largest: the bill is the click.
  6. The least place found by looking, and a modulus with the click and without it.

The second part is `Meanings/Device.lean`.  It imports Episode 13 and the theory with no choice (the files under
`Meanings/`: the reals as brackets, their laws, the circle, the half turn, the baker, the diagonal) and sets the pieces
of the device in that theory.  `lake build Meanings` builds this file; `lake build Meanings.Device` builds the second
part and everything under it.
-/

-- ======== 1. CORRESPONDENCE ========

/-
What it is for two kinds of thing to correspond.

Meanings holds what a reading is taken to mean, as interfaces, in Lean's core and nothing else.  It names nothing of the
device.  Episode 13 imports it and meets the interfaces with what it has already proved; where a proof is missing, Episode
13 does not compile.  So that it compiles is that the interface is met.

Lean's core has the naturals, the integers and the ratios, and no word for two kinds being the same.  The word is here: a
way there and a way back, each undoing the other.
-/

namespace Meanings
universe u v

--| Two kinds correspond when a way there and a way back undo each other, whichever end you start from.
structure Correspondence (α : Type u) (β : Type v) where
  there : α → β
  back  : β → α
  there_then_back : ∀ a, back (there a) = a
  back_then_there : ∀ b, there (back b) = b

end Meanings

-- ======== 2. COUNTED AS THE NATURALS ========

/-
Counted as the naturals.

A kind is counted as the naturals when a reader takes each thing to a natural, set beside is added, each for each is
multiplied, taken away is taken away and stops at nothing, less is less, and every natural can be dealt.  Then the kind,
taken up to its count, corresponds to the naturals, and the four operations go across.

Nothing here says the things are numbers.  Two things with one count are different things.  Only what the reader keeps is
the naturals.
-/

namespace Meanings
universe u

--| THE INTERFACE.  A count, a deal that the count undoes, and the four operations read as the naturals' own.
class looks_like_ℕ_to_lean (α : Type u) [Add α] [Mul α] [Sub α] [LT α] where
  count : α → Nat
  deal : Nat → α
  count_deal : ∀ n, count (deal n) = n
  adds : ∀ a b, count (a + b) = count a + count b
  multiplies : ∀ a b, count (a * b) = count a * count b
  subtracts : ∀ a b, count (a - b) = count a - count b
  less : ∀ a b, a < b ↔ count a < count b

namespace looks_like_ℕ_to_lean
variable (α : Type u) [Add α] [Mul α] [Sub α] [LT α] [looks_like_ℕ_to_lean α]

--| Two things are read alike when they have one count.
def byCount : Setoid α := ⟨fun a b => count a = count b, ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩⟩

--| The kind as the reader keeps it.
def ReadAsNat : Type u := Quotient (byCount α)

variable {α}

--| The reading of a thing kept.
def keep (a : α) : ReadAsNat α := Quotient.mk (byCount α) a

instance : Add (ReadAsNat α) :=
  ⟨Quotient.lift₂ (s₁ := byCount α) (s₂ := byCount α) (fun a b => keep (a + b))
    (fun a b a' b' (ha : count a = count a') (hb : count b = count b') =>
      Quotient.sound (s := byCount α) (show count (a + b) = count (a' + b') by rw [adds, adds, ha, hb]))⟩
instance : Mul (ReadAsNat α) :=
  ⟨Quotient.lift₂ (s₁ := byCount α) (s₂ := byCount α) (fun a b => keep (a * b))
    (fun a b a' b' (ha : count a = count a') (hb : count b = count b') =>
      Quotient.sound (s := byCount α) (show count (a * b) = count (a' * b') by rw [multiplies, multiplies, ha, hb]))⟩
instance : Sub (ReadAsNat α) :=
  ⟨Quotient.lift₂ (s₁ := byCount α) (s₂ := byCount α) (fun a b => keep (a - b))
    (fun a b a' b' (ha : count a = count a') (hb : count b = count b') =>
      Quotient.sound (s := byCount α) (show count (a - b) = count (a' - b') by rw [subtracts, subtracts, ha, hb]))⟩
instance : LT (ReadAsNat α) :=
  ⟨fun x y => Quotient.lift₂ (s₁ := byCount α) (s₂ := byCount α) (fun a b => a < b)
    (fun a b a' b' (ha : count a = count a') (hb : count b = count b') =>
      propext ((less a b).trans (by rw [ha, hb]; exact (less a' b').symm))) x y⟩

--| THE CORRESPONDENCE.  There is the count; back is the deal.
def toNat : ReadAsNat α → Nat := Quotient.lift (s := byCount α) count (fun _ _ h => h)

def correspondence : Correspondence (ReadAsNat α) Nat where
  there := toNat
  back n := keep (deal n)
  there_then_back := fun x => Quotient.inductionOn x (fun a => Quotient.sound (s := byCount α) (count_deal (count a)))
  back_then_there := count_deal

--| And the four operations go across.
theorem there_adds (x y : ReadAsNat α) : toNat (x + y) = toNat x + toNat y :=
  Quotient.inductionOn₂ x y (fun a b => adds a b)
theorem there_multiplies (x y : ReadAsNat α) : toNat (x * y) = toNat x * toNat y :=
  Quotient.inductionOn₂ x y (fun a b => multiplies a b)
theorem there_subtracts (x y : ReadAsNat α) : toNat (x - y) = toNat x - toNat y :=
  Quotient.inductionOn₂ x y (fun a b => subtracts a b)
theorem there_less (x y : ReadAsNat α) : x < y ↔ toNat x < toNat y :=
  Quotient.inductionOn₂ x y (fun a b => less a b)

end looks_like_ℕ_to_lean
end Meanings

-- ======== 3. BALANCED AS THE INTEGERS ========

/-
Balanced as the integers.

A kind is balanced as the integers when a reader takes each thing to an integer, set beside is added, turned over is
negated, less is less, each for each is multiplied, and every integer can be dealt.  Then the kind, taken up to its
balance, corresponds to the integers, and the operations go across.
-/

namespace Meanings
universe u

--| THE INTERFACE.  A balance, a deal that the balance undoes, and the operations read as the integers' own.
class looks_like_ℤ_to_lean (α : Type u) [Add α] [Neg α] [Sub α] [Mul α] where
  balance : α → Int
  deal : Int → α
  balance_deal : ∀ z, balance (deal z) = z
  adds : ∀ a b, balance (a + b) = balance a + balance b
  negates : ∀ a, balance (-a) = - balance a
  subtracts : ∀ a b, balance (a - b) = balance a - balance b
  multiplies : ∀ a b, balance (a * b) = balance a * balance b

namespace looks_like_ℤ_to_lean
variable (α : Type u) [Add α] [Neg α] [Sub α] [Mul α] [looks_like_ℤ_to_lean α]

--| Two things are read alike when they have one balance.
def byBalance : Setoid α := ⟨fun a b => balance a = balance b, ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩⟩

--| The kind as the reader keeps it.
def ReadAsInt : Type u := Quotient (byBalance α)

variable {α}

def keep (a : α) : ReadAsInt α := Quotient.mk (byBalance α) a

instance : Add (ReadAsInt α) :=
  ⟨Quotient.lift₂ (s₁ := byBalance α) (s₂ := byBalance α) (fun a b => keep (a + b))
    (fun a b a' b' (ha : balance a = balance a') (hb : balance b = balance b') =>
      Quotient.sound (s := byBalance α) (show balance (a + b) = balance (a' + b') by rw [adds, adds, ha, hb]))⟩
instance : Neg (ReadAsInt α) :=
  ⟨Quotient.lift (s := byBalance α) (fun a => keep (-a))
    (fun a a' (ha : balance a = balance a') =>
      Quotient.sound (s := byBalance α) (show balance (-a) = balance (-a') by rw [negates, negates, ha]))⟩
instance : Sub (ReadAsInt α) :=
  ⟨Quotient.lift₂ (s₁ := byBalance α) (s₂ := byBalance α) (fun a b => keep (a - b))
    (fun a b a' b' (ha : balance a = balance a') (hb : balance b = balance b') =>
      Quotient.sound (s := byBalance α) (show balance (a - b) = balance (a' - b') by rw [subtracts, subtracts, ha, hb]))⟩
instance : Mul (ReadAsInt α) :=
  ⟨Quotient.lift₂ (s₁ := byBalance α) (s₂ := byBalance α) (fun a b => keep (a * b))
    (fun a b a' b' (ha : balance a = balance a') (hb : balance b = balance b') =>
      Quotient.sound (s := byBalance α) (show balance (a * b) = balance (a' * b') by rw [multiplies, multiplies, ha, hb]))⟩

--| THE CORRESPONDENCE.  There is the balance; back is the deal.
def toInt : ReadAsInt α → Int := Quotient.lift (s := byBalance α) balance (fun _ _ h => h)

def correspondence : Correspondence (ReadAsInt α) Int where
  there := toInt
  back z := keep (deal z)
  there_then_back := fun x => Quotient.inductionOn x (fun a => Quotient.sound (s := byBalance α) (balance_deal (balance a)))
  back_then_there := balance_deal

theorem there_adds (x y : ReadAsInt α) : toInt (x + y) = toInt x + toInt y :=
  Quotient.inductionOn₂ x y (fun a b => adds a b)
theorem there_negates (x : ReadAsInt α) : toInt (-x) = - toInt x :=
  Quotient.inductionOn x (fun a => negates a)
theorem there_subtracts (x y : ReadAsInt α) : toInt (x - y) = toInt x - toInt y :=
  Quotient.inductionOn₂ x y (fun a b => subtracts a b)
theorem there_multiplies (x y : ReadAsInt α) : toInt (x * y) = toInt x * toInt y :=
  Quotient.inductionOn₂ x y (fun a b => multiplies a b)

end looks_like_ℤ_to_lean
end Meanings

-- ======== 4. RATIOED AS THE RATIONALS ========

/-
Ratioed as the rationals.

Nothing more is asked.  Whatever is balanced as the integers gives ratios for free: a pair of things, the second with a
balance that is not nothing, and two pairs read alike when their balances cross-multiply to one integer.  Taken up to
that, the pairs correspond to the rationals, and beside and each for each go across.

The crossing is an equality.  Read with less-or-equal instead, every pair is alike every other, because one of the two
ways round always holds, and the reading has one point.
-/

namespace Meanings
namespace looks_like_ℤ_to_lean
universe u
variable {α : Type u} [Add α] [Neg α] [Sub α] [Mul α] [looks_like_ℤ_to_lean α]

--| A ratio: a thing over a thing whose balance is not nothing.
structure Ratio (α : Type u) [Add α] [Neg α] [Sub α] [Mul α] [looks_like_ℤ_to_lean α] where
  over  : α
  under : α
  under_is_something : balance under ≠ 0

--| What the reader makes of a ratio.
def Ratio.read (r : Ratio α) : Rat := Rat.divInt (balance r.over) (balance r.under)

--| Two ratios are alike when they cross-multiply to one integer.  That is the same as being read as one rational.
def Ratio.crossed (r s : Ratio α) : Prop := balance r.over * balance s.under = balance s.over * balance r.under

theorem Ratio.crossed_is_read_alike (r s : Ratio α) : r.crossed s ↔ r.read = s.read :=
  (Rat.divInt_eq_divInt_iff r.under_is_something s.under_is_something).symm

variable (α) in
def byCrossing : Setoid (Ratio α) :=
  ⟨Ratio.crossed, ⟨fun r => (Ratio.crossed_is_read_alike r r).2 rfl,
    fun h => (Ratio.crossed_is_read_alike _ _).2 ((Ratio.crossed_is_read_alike _ _).1 h).symm,
    fun h k => (Ratio.crossed_is_read_alike _ _).2 (((Ratio.crossed_is_read_alike _ _).1 h).trans
      ((Ratio.crossed_is_read_alike _ _).1 k))⟩⟩

variable (α) in
--| The ratios as the reader keeps them.
def ReadAsRat : Type u := Quotient (byCrossing α)

def Ratio.keep (r : Ratio α) : ReadAsRat α := Quotient.mk (byCrossing α) r

--| Beside: over by under and over by under, under by under.  Each for each: over by over, under by under.
def Ratio.add (r s : Ratio α) : Ratio α :=
  ⟨r.over * s.under + s.over * r.under, r.under * s.under,
    by rw [multiplies]; exact Int.mul_ne_zero r.under_is_something s.under_is_something⟩
def Ratio.mul (r s : Ratio α) : Ratio α :=
  ⟨r.over * s.over, r.under * s.under,
    by rw [multiplies]; exact Int.mul_ne_zero r.under_is_something s.under_is_something⟩

theorem Ratio.read_add (r s : Ratio α) : (r.add s).read = r.read + s.read := by
  simp only [Ratio.read, Ratio.add, adds, multiplies]
  rw [Rat.divInt_add_divInt _ _ r.under_is_something s.under_is_something]
theorem Ratio.read_mul (r s : Ratio α) : (r.mul s).read = r.read * s.read := by
  simp only [Ratio.read, Ratio.mul, multiplies]
  rw [Rat.divInt_mul_divInt]

instance : Add (ReadAsRat α) :=
  ⟨Quotient.lift₂ (s₁ := byCrossing α) (s₂ := byCrossing α) (fun r s => Ratio.keep (r.add s))
    (fun r s r' s' hr hs => Quotient.sound (s := byCrossing α) ((Ratio.crossed_is_read_alike _ _).2 (by
      rw [Ratio.read_add, Ratio.read_add, (Ratio.crossed_is_read_alike r r').1 hr,
        (Ratio.crossed_is_read_alike s s').1 hs])))⟩
instance : Mul (ReadAsRat α) :=
  ⟨Quotient.lift₂ (s₁ := byCrossing α) (s₂ := byCrossing α) (fun r s => Ratio.keep (r.mul s))
    (fun r s r' s' hr hs => Quotient.sound (s := byCrossing α) ((Ratio.crossed_is_read_alike _ _).2 (by
      rw [Ratio.read_mul, Ratio.read_mul, (Ratio.crossed_is_read_alike r r').1 hr,
        (Ratio.crossed_is_read_alike s s').1 hs])))⟩

--| THE CORRESPONDENCE.  There is the reading; back deals the numerator over the denominator.
def toRat : ReadAsRat α → Rat :=
  Quotient.lift (s := byCrossing α) Ratio.read (fun _ _ h => (Ratio.crossed_is_read_alike _ _).1 h)

def dealRatio (q : Rat) : Ratio α :=
  ⟨deal q.num, deal (q.den : Int), by rw [balance_deal]; exact Int.natCast_ne_zero.mpr q.den_nz⟩

theorem dealRatio_read (q : Rat) : (dealRatio (α := α) q).read = q := by
  simp only [Ratio.read, dealRatio, balance_deal]
  exact Rat.num_divInt_den q

def ratioCorrespondence : Correspondence (ReadAsRat α) Rat where
  there := toRat
  back q := Ratio.keep (dealRatio q)
  there_then_back := fun x => Quotient.inductionOn x (fun r =>
    Quotient.sound (s := byCrossing α) ((Ratio.crossed_is_read_alike _ _).2 (dealRatio_read r.read)))
  back_then_there := dealRatio_read

theorem there_adds_ratios (x y : ReadAsRat α) : toRat (x + y) = toRat x + toRat y :=
  Quotient.inductionOn₂ x y (fun r s => Ratio.read_add r s)
theorem there_multiplies_ratios (x y : ReadAsRat α) : toRat (x * y) = toRat x * toRat y :=
  Quotient.inductionOn₂ x y (fun r s => Ratio.read_mul r s)

end looks_like_ℤ_to_lean
end Meanings

-- ======== 5. THE LEAST, THE LARGEST, AND NO LARGEST ========

/-
The least, the largest, and no largest at all.

A zero is not the naturals.  Every ordinal is well ordered and has a least element.  The naturals are the well order in
which every place has one after it and every place but the first has one before it.  The one after is free: it is the
successor.  The first place where a statement holds is not free.  It is found by looking, one place at a time, and looking
needs the statement to click at every place.  A statement that comes with its click is found with nothing more.  A bare
statement has to be handed a click from outside, and the only place Lean keeps one is `Classical.choice`.

So the bill is the click.  Each theorem below is written once with the click and once without, and the one without is the
one with, handed a click made by choice.
-/

namespace Meanings

--| THE SEARCH.  The first place up to n where P clicks, or n and one if it never does: found by looking.
def firstUpTo (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0     => if P 0 then 0 else 1
  | n + 1 => if firstUpTo P n ≤ n then firstUpTo P n else if P (n + 1) then n + 1 else n + 2

theorem firstUpTo_finds (P : Nat → Prop) [DecidablePred P] (n : Nat) :
    firstUpTo P n ≤ n + 1
      ∧ (firstUpTo P n ≤ n → P (firstUpTo P n))
      ∧ (∀ k, k < firstUpTo P n → ¬ P k) := by
  induction n with
  | zero =>
    simp only [firstUpTo]
    split
    · exact ⟨Nat.zero_le _, fun _ => by assumption, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · refine ⟨Nat.le_refl _, fun h => absurd h (by decide), fun k hk => ?_⟩
      have : k = 0 := Nat.lt_one_iff.mp hk
      subst this; assumption
  | succ n ih =>
    obtain ⟨b, found, before⟩ := ih
    simp only [firstUpTo]
    split
    · rename_i h
      exact ⟨Nat.le_succ_of_le (Nat.le_succ_of_le h), fun _ => found h, before⟩
    · rename_i h
      have eq : firstUpTo P n = n + 1 := Nat.le_antisymm b (Nat.lt_of_not_le h)
      split
      · exact ⟨Nat.le_succ _, fun _ => by assumption, fun k hk => before k (eq ▸ hk)⟩
      · refine ⟨Nat.le_refl _, fun h' => absurd h' (Nat.not_succ_le_self _), fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | e
        · exact before k (eq ▸ lt)
        · subst e; assumption

--| THE LEAST, WITH THE CLICK.  Where P clicks and holds somewhere, there is a first place it holds.
theorem the_least_with_the_click (P : Nat → Prop) [DecidablePred P] (n : Nat) (h : P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  obtain ⟨_, found, before⟩ := firstUpTo_finds P n
  exact ⟨firstUpTo P n, found (Nat.le_of_not_lt (fun lt => before n lt h)), before⟩

--| THE LEAST, WITHOUT IT.  The same for any statement at all, with the click handed in.
theorem the_least_without_the_click (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k :=
  @the_least_with_the_click P (fun k => Classical.propDecidable (P k)) n h

--| THE LARGEST, WITH THE CLICK.  Below a bound, where P holds somewhere, there is a last place it holds.
theorem the_largest_with_the_click (P : Nat → Prop) [DecidablePred P] (bound n : Nat) (below : n ≤ bound) (h : P n) :
    ∃ m, m ≤ bound ∧ P m ∧ ∀ k, m < k → k ≤ bound → ¬ P k := by
  obtain ⟨j, hj, before⟩ := the_least_with_the_click (fun j => P (bound - j)) (bound - n)
    (by show P (bound - (bound - n)); rw [Nat.sub_sub_self below]; exact h)
  refine ⟨bound - j, Nat.sub_le _ _, hj, fun k gt le hk => before (bound - k) ?_ ?_⟩
  · omega
  · show P (bound - (bound - k)); rw [Nat.sub_sub_self le]; exact hk

--| THE LARGEST, WITHOUT IT.
theorem the_largest_without_the_click (P : Nat → Prop) (bound n : Nat) (below : n ≤ bound) (h : P n) :
    ∃ m, m ≤ bound ∧ P m ∧ ∀ k, m < k → k ≤ bound → ¬ P k :=
  @the_largest_with_the_click P (fun k => Classical.propDecidable (P k)) bound n below h

--| AND NO LARGEST AT ALL.  Every place has one after it.  This costs nothing.
theorem there_is_always_one_more : ∀ n : Nat, ∃ m, n < m := fun n => ⟨n + 1, Nat.lt_succ_self n⟩

namespace looks_like_ℕ_to_lean
universe u
variable {α : Type u} [Add α] [Mul α] [Sub α] [LT α] [looks_like_ℕ_to_lean α]

--| On anything counted as the naturals: nothing is largest, for the deal of one more is always more.
theorem nothing_counted_is_largest (a : α) : ∃ b, a < b :=
  ⟨deal (count a + 1), (less _ _).2 (by rw [count_deal]; exact Nat.lt_succ_self _)⟩

--| Less is well founded: there is no walk down forever.
theorem less_is_well_founded : WellFounded (fun a b : α => a < b) :=
  Subrelation.wf (fun h => (less _ _).1 h) (InvImage.wf count Nat.lt_wfRel.wf)

--| A statement the reader cannot tell apart on two things of one count.
def by_this_isomorphic_map (P : α → Prop) : Prop := ∀ a b, count a = count b → (P a ↔ P b)

--| THE LEAST COUNTED, WITH THE CLICK.  A statement read alike, that clicks and holds of something, holds of something with
--| nothing less holding it.
theorem the_least_counted_with_the_click (P : α → Prop) [DecidablePred P] (alike : by_this_isomorphic_map P) (a : α) (h : P a) :
    ∃ b, P b ∧ ∀ c, c < b → ¬ P c := by
  have dealt : ∀ c : α, P c ↔ P (deal (count c)) := fun c => alike _ _ (count_deal (count c)).symm
  obtain ⟨m, hm, before⟩ := the_least_with_the_click (fun n => P (deal n)) (count a) ((dealt a).1 h)
  refine ⟨deal m, hm, fun c lt hc => before (count c) ?_ ((dealt c).1 hc)⟩
  have := (less _ _).1 lt
  rwa [count_deal] at this

--| THE LEAST COUNTED, WITHOUT IT.
theorem the_least_counted_without_the_click (P : α → Prop) (alike : by_this_isomorphic_map P) (a : α) (h : P a) :
    ∃ b, P b ∧ ∀ c, c < b → ¬ P c :=
  @the_least_counted_with_the_click α _ _ _ _ _ P (fun c => Classical.propDecidable (P c)) alike a h

end looks_like_ℕ_to_lean
end Meanings

-- ======== 6. FOUND BY LOOKING, AND THE MODULUS ========

/-
A function is continuous when for every closeness of the answers there is a closeness of the questions that buys it:
for every k, some m.  That is a statement.  A modulus is a function: for every k, this m.  Going from the one to the
other is choosing, for every k at once, one m, and that is choice itself, the countable kind.

Unless every question "does this m serve this k?" clicks.  Then the least m is found by looking, from nothing upward,
and the looking stops because the statement says something is there.  The proof of existence is not opened; it is only
leaned on to say the looking ends.  So with the click the modulus is found and no choice is billed; without it the same
theorem must be handed a click, and the only one Lean keeps is choice.
-/

namespace Meanings

section search
variable (P : Nat → Prop) [DecidablePred P]

--| Not yet: the next place, when nothing up to here has held.
def notYet (m n : Nat) : Prop := m = n + 1 ∧ ∀ k, k ≤ n → ¬ P k

--| The looking ends, because something holds.
omit [DecidablePred P] in
theorem the_looking_ends (H : ∃ n, P n) : WellFounded (notYet P) :=
  ⟨let ⟨n, pn⟩ := H
    suffices ∀ m k, n ≤ k + m → Acc (notYet P) k from fun _ => this _ _ (Nat.le_add_left _ _)
    fun m =>
      Nat.recOn m
        (fun _ kn => ⟨_, fun y r => match y, r with
          | _, ⟨rfl, a⟩ => absurd pn (a _ kn)⟩)
        fun m IH k kn => ⟨_, fun y r => match y, r with
          | _, ⟨rfl, _⟩ => IH _ (by rw [Nat.add_right_comm]; exact kn)⟩⟩

--| THE LEAST PLACE, FOUND BY LOOKING.  With the click, and a proof that something holds, the least place that holds.
def findByLooking (H : ∃ n, P n) : { n // P n ∧ ∀ m, m < n → ¬ P m } :=
  @WellFounded.fix _ (fun k => (∀ n, n < k → ¬ P n) → { n // P n ∧ ∀ m, m < n → ¬ P m }) (notYet P)
    (the_looking_ends P H)
    (fun m IH before => if pm : P m then ⟨m, pm, before⟩ else
        have upTo : ∀ n, n ≤ m → ¬ P n := fun n h =>
          Or.elim (Nat.lt_or_eq_of_le h) (before n) fun e => by rw [e]; exact pm
        IH _ ⟨rfl, upTo⟩ fun n h => upTo n (Nat.le_of_succ_le_succ h))
    0 fun _ h => absurd h (Nat.not_lt_zero _)

end search

--| A MODULUS, WITH THE CLICK.  For every k some m serves, and serving clicks: then a modulus, the least m for every k.
theorem a_modulus_with_the_click (serves : Nat → Nat → Prop) [∀ k, DecidablePred (serves k)]
    (continuous : ∀ k, ∃ m, serves k m) :
    ∃ modulus : Nat → Nat, ∀ k, serves k (modulus k) ∧ ∀ m, m < modulus k → ¬ serves k m :=
  ⟨fun k => (findByLooking (serves k) (continuous k)).1, fun k => (findByLooking (serves k) (continuous k)).2⟩

--| A MODULUS, WITHOUT IT.  The same theorem, for any statement, handed a click by choice.
theorem a_modulus_without_the_click (serves : Nat → Nat → Prop) (continuous : ∀ k, ∃ m, serves k m) :
    ∃ modulus : Nat → Nat, ∀ k, serves k (modulus k) ∧ ∀ m, m < modulus k → ¬ serves k m :=
  @a_modulus_with_the_click serves (fun k m => Classical.propDecidable (serves k m)) continuous

end Meanings
