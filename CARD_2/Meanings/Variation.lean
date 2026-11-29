/-
Variation, with no choice.

A reading is a whole number at every place.  Its variation is the reading a step on less the reading.  The variation forgets
one thing, where the reading began; handed that, the reading comes back by summing.  So a reading corresponds, there and
back exactly, to its first value and its variation, and to its variation alone it does not.  Nothing is taken to a limit.

What a slope leaves.  For a cubic, what the slope leaves over a step is half the bend by the step squared, with the bend
taken a third of the way along: the place between is written down, not said to exist.

A third and the halvings.  A power of two over three leaves one or two; it turns over every halving, and two halvings on it
is what it was.  So a third is never a fencepost, one bit is always owed, and the bit two halvings on is the bit there was.
-/
import Meanings

set_option autoImplicit false

namespace Meanings

--| THE VARIATION OF A READING, AND A VARIATION SUMMED.
def variation (reading : Nat → Int) : Nat → Int := fun place => reading (place + 1) - reading place

def summed (steps : Nat → Int) : Nat → Int
  | 0 => 0
  | place + 1 => summed steps place + steps place

--| A variation summed is the end less the first.
theorem a_variation_summed_is_the_end_less_the_first (reading : Nat → Int) (place : Nat) :
    summed (variation reading) place = reading place - reading 0 := by
  induction place with
  | zero => simp only [summed]; omega
  | succ place so_far => simp only [summed, variation, so_far]; omega

--| What was summed, varied, is what was summed.
theorem a_sum_varied_is_what_was_summed (steps : Nat → Int) (place : Nat) :
    variation (summed steps) place = steps place := by
  simp only [variation, summed]; omega

--| THE CORRESPONDENCE.  A reading, against where it began and how it steps.
def a_reading_is_where_it_began_and_how_it_steps : Correspondence (Nat → Int) (Int × (Nat → Int)) where
  there := fun reading => (reading 0, variation reading)
  back := fun began_and_steps => fun place => began_and_steps.1 + summed began_and_steps.2 place
  there_then_back := by
    intro reading
    funext place
    show reading 0 + summed (variation reading) place = reading place
    rw [a_variation_summed_is_the_end_less_the_first]; omega
  back_then_there := by
    intro began_and_steps
    obtain ⟨began, steps⟩ := began_and_steps
    show ((began + summed steps 0), variation (fun place => began + summed steps place)) = (began, steps)
    have the_first : began + summed steps 0 = began := by simp only [summed]; omega
    have the_steps : variation (fun place => began + summed steps place) = steps := by
      funext place
      simp only [variation, summed]; omega
    rw [the_first, the_steps]

--| WHERE IT BEGAN IS NOT IN THE VARIATION.  A reading and the same reading begun elsewhere step alike.
theorem begun_elsewhere_it_steps_alike (reading : Nat → Int) (elsewhere : Int) :
    variation (fun place => reading place + elsewhere) = variation reading := by
  funext place
  simp only [variation]; omega

theorem no_reader_of_the_variation_returns_where_it_began {anything : Sort _} (some_reader : (Nat → Int) → anything)
    (reading : Nat → Int) (elsewhere : Int) :
    some_reader (variation (fun place => reading place + elsewhere)) = some_reader (variation reading) := by
  rw [begun_elsewhere_it_steps_alike]

theorem so_where_it_began_is_handed_in :
    ¬ ∃ some_reader : (Nat → Int) → Int, ∀ reading, some_reader (variation reading) = reading 0 := by
  intro ⟨some_reader, it_returns⟩
  have at_nothing := it_returns (fun _ => 0)
  have at_one := it_returns (fun _ => 0 + 1)
  rw [begun_elsewhere_it_steps_alike (fun _ => 0) 1] at at_one
  simp only at at_nothing at_one
  omega

--| WHAT THE SLOPE LEAVES.  A cubic, its slope, and half its bend.
def a_cubic (a b c d x : Int) : Int := a * (x * x * x) + b * (x * x) + c * x + d
def its_slope (a b c x : Int) : Int := (a + a + a) * (x * x) + (b + b) * x + c
def half_its_bend (a b x : Int) : Int := (a + a + a) * x + b

--| With a step of three parts: half the bend, a third of the way along, by the step squared.
theorem what_the_slope_leaves_is_the_bend_a_third_of_the_way_along (a b c d x part : Int) :
    a_cubic a b c d (x + (part + part + part)) - a_cubic a b c d x - its_slope a b c x * (part + part + part)
      = half_its_bend a b (x + part) * ((part + part + part) * (part + part + part)) := by
  simp only [a_cubic, its_slope, half_its_bend, Int.mul_add, Int.add_mul]
  ac_nf
  generalize a * (x * (x * x)) = t1
  generalize a * (part * (x * x)) = t2
  generalize a * (part * (part * x)) = t3
  generalize a * (part * (part * part)) = t4
  generalize b * (x * x) = t5
  generalize b * (part * x) = t6
  generalize b * (part * part) = t7
  generalize c * x = t8
  generalize c * part = t9
  omega

--| With no cube the bend is the same everywhere, and any place between will do.
theorem with_no_cube_the_bend_is_the_same_everywhere (b x elsewhere : Int) :
    half_its_bend 0 b x = half_its_bend 0 b elsewhere := by
  simp only [half_its_bend, Int.add_zero, Int.zero_mul, Int.zero_add]

--| A THIRD AND THE HALVINGS.
theorem what_a_third_leaves_is_one_or_two (halvings : Nat) : 2 ^ halvings % 3 = 1 ∨ 2 ^ halvings % 3 = 2 := by
  induction halvings with
  | zero => left; rfl
  | succ halvings so_far => rw [Nat.pow_succ]; omega

theorem what_a_third_leaves_turns_over_every_halving (halvings : Nat) : 2 ^ (halvings + 1) % 3 = 3 - 2 ^ halvings % 3 := by
  have := what_a_third_leaves_is_one_or_two halvings
  rw [Nat.pow_succ]; omega

theorem the_next_bit_of_a_third_is_what_was_left (halvings : Nat) :
    2 ^ (halvings + 1) / 3 = 2 * (2 ^ halvings / 3) + (2 ^ halvings % 3 - 1) := by
  have := what_a_third_leaves_is_one_or_two halvings
  rw [Nat.pow_succ]; omega

theorem two_halvings_on_a_third_is_where_it_was (halvings : Nat) :
    2 ^ (halvings + 2) / 3 = 4 * (2 ^ halvings / 3) + 2 ^ halvings % 3 ∧ 2 ^ (halvings + 2) % 3 = 2 ^ halvings % 3 := by
  have := what_a_third_leaves_is_one_or_two halvings
  rw [Nat.pow_succ, Nat.pow_succ]
  generalize 2 ^ halvings = so_many at *
  constructor
  · omega
  · omega

theorem the_thirty_eighth_is_the_thirty_sixth :
    2 ^ 38 / 3 = 4 * (2 ^ 36 / 3) + 1 ∧ 2 ^ 36 % 3 = 1 ∧ 2 ^ 37 % 3 = 2 ∧ 2 ^ 38 % 3 = 1 := by decide

--| THE TAPES OF A LENGTH.  Every way of writing so many bits; there are two to the so many of them.
def the_tapes_of_length : Nat → List (List Bool)
  | 0 => [[]]
  | so_many + 1 => (the_tapes_of_length so_many).flatMap fun tape => [false :: tape, true :: tape]

theorem there_are_two_to_the_length_of_them (so_many : Nat) : (the_tapes_of_length so_many).length = 2 ^ so_many := by
  induction so_many with
  | zero => rfl
  | succ so_many so_far =>
    have doubled : ∀ tapes : List (List Bool), (tapes.flatMap fun tape => [false :: tape, true :: tape]).length = 2 * tapes.length := by
      intro tapes
      induction tapes with
      | nil => rfl
      | cons tape rest the_rest => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, the_rest]; omega
    simp only [the_tapes_of_length, doubled, so_far, Nat.pow_succ]; omega

--| What a tape spells, the first bit the highest; it is under two to the length.
def what_a_tape_spells : List Bool → Nat
  | [] => 0
  | bit :: rest => (if bit then 2 ^ rest.length else 0) + what_a_tape_spells rest

theorem what_a_tape_spells_is_under_two_to_its_length (tape : List Bool) : what_a_tape_spells tape < 2 ^ tape.length := by
  induction tape with
  | nil => decide
  | cons bit rest so_far =>
    simp only [what_a_tape_spells, List.length_cons, Nat.pow_succ]
    cases bit <;> simp <;> omega

end Meanings
