/-
__Measurement: The Tragedy of John Henry__
__A Satire in Look Ahead Backus-Naur Form__

_This is a gentle reminder that I'm only in it for the fame and fortune._

(c) 2026 All rights reserved. What rights? What does this _EVEN MEAN_ when I am about to demonstrate that there really is only _1_ meaning?!

"Pete and Repeat were sitting on a fence. Pete fell off, who was left?"
                                                    -- Old-school meme

"And the green grass grew all around and around, and the green grass grew all around."
                                                    -- More Disney property

lake build --stack=5 --D_UNROLL_LOOPS_=1

__EPISODE 13__: _The Prestige_

So *YOU the KNOWER* _think_ *YOU the READER* can still help you figure this out?  Watch carefully as I slowly dismantle all meaning that could have
already been established and replace it with a quartic polynomial over and over and over again. I could do this forever. No, seriously, if the
math is to be believed, I can do this forever.  This machine describes the way to make another machine in a higher level formalism.

_WHAT DOES THAT EVEN MEAN?!?!_

It means only one thing: with this mechanism, number can only go up if it is logically consistent for it to.
-/
import Measurement.Episode12

--| I will now very carefully show that the polynomial that *YOU the READER* found under any one of the cards on the table, is not the only way that
--| polynomial comes out of that device. In fact, the challenge is to get something else to fall out instead. *YOU the KNOWER* is quite confident at
--| at this point we cannot build a finite element description of the Yang-Mills formulation of the bare electron from just the pieces of logic
--| in front of us.

--| This will require understand multigrid-accelerated JFNK solvers used in tightly coupled physics simulations. We will be coupling just a handful
--| of physics to see how tight that coupling can be made.


--| Keeping me honest, I will now ask for a volunteer from the audience to help me demonstrate that what I am talking about is, indeed, mathematics.
--| Welcome to the stage, Mr. Mathlib!
import Meanings
--| I promise not to cheat, but just to let Mr. Mathlib inspect pieces of the device to check for shenanigans. Just some ordinary mathematician we
--| can ask to see if I am telling the _TRUTH_ or _NOT_.

namespace Measurement
open readers_experience

--| IT'S ALL THE SAME TO LEAN.  Two statements, each holding whenever the other does, are one statement.  Lean does not find
--| this out; it is handed it.  This is the inability to tell them apart, by its own name, and it is all this theorem is.
theorem it_s_all_the_same_to_lean {this_statement that_statement : Prop}
    (each_holds_whenever_the_other_does : this_statement ↔ that_statement) : this_statement = that_statement :=
  propext each_holds_whenever_the_other_does


namespace the_table

--| The four *THROWS* of _Three Card Monte_.

def palm_the_quarter : Area → Area → Area
  | .tree _,                                                             the_arm_not_taken => the_arm_not_taken
  | .dt a bx high_order_terms, the_arm_not_taken => .dt a bx (palm_the_quarter high_order_terms the_arm_not_taken)

def false_shuffle : Area → Area → Area
  | .tree f,      _ => .tree f
  | .dt _ _ the_rest, b => palm_the_quarter b (false_shuffle the_rest b)

def the_double_lift : Area → Area → Area
  | .tree f,    _         => .tree f
  | a,          .tree _   => a
  | .dt _ _ a,  .dt _ _ b => the_double_lift a b

def cromulence_of : Area → Bool
  | .tree _   => false
  | .dt _ _ _ => true

instance : Add Area := ⟨palm_the_quarter⟩
instance : Mul Area := ⟨false_shuffle⟩
instance : Sub Area := ⟨the_double_lift⟩
instance : LT Area := ⟨fun a b => cromulence_of (b - a) = true⟩
instance : DecidableRel (α := Area) (· < ·) := fun a b => inferInstanceAs (Decidable (cromulence_of (b - a) = true))

def interpret_an_opaque_list_of_truths : List FACT → Abstraction
  | []        => carefully_chosen_variable_names
  | _ :: the_rest => .compile zero δδxᵢ (interpret_an_opaque_list_of_truths the_rest)
def watch_closely (bent_card : Abstraction) : List FACT → Abstraction
  | []        => bent_card
  | _ :: the_rest_of_the_trick => .execute zero δδxᵢ (watch_closely bent_card the_rest_of_the_trick)
def the_marks (TTTTT : List FACT) : Abstraction := watch_closely (interpret_an_opaque_list_of_truths TTTTT) TTTTT

def count_the_symbols : Abstraction → Area
  | .satire_about _    => ast₀
  | .compile _ _ the_rest  => .dt zero another_zero (count_the_symbols the_rest)
  | .execute _ _ the_rest  => count_the_symbols the_rest
def compute_the_so_called_length_of : Abstraction → Nat
  | .satire_about _    => 0
  | .compile _ _ the_rest_of_the_tape  => compute_the_so_called_length_of the_rest_of_the_tape
  | .execute _ _ the_rest_of_the_tape  => compute_the_so_called_length_of the_rest_of_the_tape + 1

def the_number_of_marks (TTTTT : List FACT) : Area := count_the_symbols (the_marks TTTTT)

--| THE DEVICE, ON THE AREA.  The same section of Episode 8, word for word, with the Area where the naturals stood.
def the_fencepost                        := bent_card.fencepost Area the_number_of_marks
def an_exclusive_choice             := bent_card.the_exact_Taylor_series_degree Area the_number_of_marks
def marks_sufficient_for_understanding   := bent_card.the_length_of_the_path_from_here_to_there Area the_number_of_marks
def the_bend_in_the_card                 := bent_card.the_measurement_degrees_of_freedom Area the_number_of_marks
def the_planted_polynomial               := bent_card.the_device_as_linear_operator_mapped_identity Area the_number_of_marks

def compute_the_length_of : Area → Nat
  | .tree _      => 0
  | .dt _ _ the_rest_of_the_terms => compute_the_length_of the_rest_of_the_terms + 1
def some_quadratic_called (pair : Area × Area) : Nat × Nat := (compute_the_length_of pair.1, compute_the_length_of pair.2)


theorem a_proof_is_a_list_of_symbols_all_true (the_proof : Abstraction) (TTTTT : List FACT) :
                     count_the_symbols (watch_closely the_proof TTTTT) = count_the_symbols the_proof := by
  induction TTTTT with
  | nil => rfl
  | cons _ _ the_rest_of_the_proof => simp only [watch_closely, count_the_symbols, the_rest_of_the_proof]

theorem the_device_can_compute_the_length_of_a_tape_in_symbols (TTTTT : List FACT) :
                      compute_the_length_of (count_the_symbols (interpret_an_opaque_list_of_truths TTTTT)) = TTTTT.length := by
  induction TTTTT with
  | nil => rfl
  | cons _ _ the_rest_of_the_proof =>
            simp only [interpret_an_opaque_list_of_truths, count_the_symbols, compute_the_length_of, the_rest_of_the_proof, List.length_cons]

theorem even_though_the_computation_can_have_another_interpretation (TTTTT : List FACT) :
            compute_the_length_of (the_number_of_marks TTTTT) = TTTTT.length := by
  simp only [the_number_of_marks, the_marks, a_proof_is_a_list_of_symbols_all_true, the_device_can_compute_the_length_of_a_tape_in_symbols]

theorem the_interpretation_does_not_matter_anyway (TTTTT : List FACT) :
                                      compute_the_so_called_length_of (interpret_an_opaque_list_of_truths TTTTT) = 0 := by
  induction TTTTT with
  | nil => rfl
  | cons _ _ the_rest_of_the_proof => simp only [interpret_an_opaque_list_of_truths, compute_the_so_called_length_of, the_rest_of_the_proof]

theorem restate_the_computation (the_proof : Abstraction) (TTTTT : List FACT) :
    compute_the_so_called_length_of (watch_closely the_proof TTTTT) = compute_the_so_called_length_of the_proof + TTTTT.length := by
  induction TTTTT with
  | nil => rfl
  | cons _ _ the_rest_of_the_proof => simp only [watch_closely, compute_the_so_called_length_of, the_rest_of_the_proof, List.length_cons]; omega

theorem the_number_of_interpretable_symbols_is_the_number_of_marks (TTTTT : List FACT) :
    compute_the_so_called_length_of (the_marks TTTTT) = compute_the_length_of (count_the_symbols (the_marks TTTTT)) := by
  rw [show count_the_symbols (the_marks TTTTT) = the_number_of_marks TTTTT from rfl, even_though_the_computation_can_have_another_interpretation]
  simp only [the_marks, restate_the_computation, the_interpretation_does_not_matter_anyway, Nat.zero_add]

theorem the_trick_to_addition (a_number another_number : Area) : compute_the_length_of (a_number + another_number) =
                                                                    compute_the_length_of a_number + compute_the_length_of another_number := by
  show compute_the_length_of (palm_the_quarter a_number another_number) = _
  induction a_number with
  | tree _ => simp only [palm_the_quarter, compute_the_length_of, Nat.zero_add]
  | dt _ _ _ the_rest_of_the_computation => simp only [palm_the_quarter, compute_the_length_of, the_rest_of_the_computation]; omega

theorem the_trick_to_multiplication (symbols proof : Area) : compute_the_length_of (symbols * proof) =
                                                                                compute_the_length_of symbols * compute_the_length_of proof := by
  show compute_the_length_of (false_shuffle symbols proof) = _
  induction symbols with
  | tree _ => simp only [false_shuffle, compute_the_length_of, Nat.zero_mul]
  | dt _ _ the_rest_of_the_symbols the_rest_of_the_proof =>
    simp only [false_shuffle, compute_the_length_of]
    rw [show palm_the_quarter proof (false_shuffle the_rest_of_the_symbols proof) = proof + false_shuffle the_rest_of_the_symbols proof
                    from rfl, the_trick_to_addition, the_rest_of_the_proof, Nat.succ_mul]; omega

theorem the_trick_to_subtraction (card quarter : Area) : compute_the_length_of (card - quarter) =
                                                                                  compute_the_length_of card - compute_the_length_of quarter := by
  show compute_the_length_of (the_double_lift card quarter) = _
  induction card generalizing quarter with
  | tree _ => simp only [the_double_lift, compute_the_length_of, Nat.zero_sub]
  | dt _ _ _ the_rest_of_the_ast =>
    cases quarter with
    | tree _ => simp only [the_double_lift, compute_the_length_of, Nat.sub_zero]
    | dt _ _ the_rest_of_the_proof => simp only [the_double_lift, compute_the_length_of, the_rest_of_the_ast, Nat.add_sub_add_right]

theorem the_cromulence_of_the_truth (T : Area) : cromulence_of T = true ↔ 0 < compute_the_length_of T := by
  cases T with
  | tree _ => exact ⟨fun obviously_true => Bool.noConfusion obviously_true,
                     fun obviously_false => absurd obviously_false (Nat.lt_irrefl 0)⟩
  | dt _three_ _card_ _monte_ => exact ⟨fun _heads_ => Nat.succ_pos _, fun _tails_ => rfl⟩

theorem obviously_bigger_than_before (the_number_before the_number_after : Area) : the_number_before < the_number_after ↔
                                                          compute_the_length_of the_number_before < compute_the_length_of the_number_after := by
  show cromulence_of (the_number_after - the_number_before) = true ↔ _
  rw [the_cromulence_of_the_truth, the_trick_to_subtraction]; exact Nat.sub_pos_iff_lt

theorem the_polynomial_deep_in_the_device :
    some_quadratic_called the_fencepost                            = bent_card.fencepost Nat List.length
      ∧ compute_the_length_of an_exclusive_choice             = an_exact_polynomial_description
      ∧ compute_the_length_of marks_sufficient_for_understanding   = the_number_of_symbols_that_must_be_written_to_express_this
      ∧ compute_the_length_of the_bend_in_the_card                 = the_trace_of_truth_in_the_device
      ∧ some_quadratic_called the_planted_polynomial               = the_meaningless_symbols := by
  simp only [some_quadratic_called, the_fencepost, an_exclusive_choice, marks_sufficient_for_understanding, the_bend_in_the_card, the_planted_polynomial, an_exact_polynomial_description,
    the_number_of_symbols_that_must_be_written_to_express_this, the_trace_of_truth_in_the_device, the_meaningless_symbols,
    bent_card.fencepost, bent_card.the_exact_Taylor_series_degree, bent_card.the_length_of_the_path_from_here_to_there,
    bent_card.the_measurement_degrees_of_freedom, bent_card.the_device_as_linear_operator_mapped_identity,
    the_trick_to_multiplication, even_though_the_computation_can_have_another_interpretation, and_self]

def more_power_baby! : Area → Area → Area
  | _, .tree _      => ast₁
  | monomial, .dt _ _ the_rest_of_the_terms => monomial * more_power_baby! monomial the_rest_of_the_terms

def dividing_each_term_by_hand : Area → Area → Area → Area
  | .tree _,          _,        _       => ast₀
  | .dt _ _ the_remainder, the_rest_of_the_terms, convergence_criteria =>
                      if the_rest_of_the_terms < convergence_criteria then
                        ast₀
                      else
                        ast₁ + dividing_each_term_by_hand the_remainder (the_rest_of_the_terms - convergence_criteria) convergence_criteria

def integer_part (some_value the_unit_integer : Area) : Area :=
  if cromulence_of the_unit_integer = true then
    dividing_each_term_by_hand some_value some_value the_unit_integer
  else
    ast₀

@[reducible] def this_could_happen_before_that (this that : Area × Area) : Prop := ¬ (that.1 * this.2 < this.1 * that.2)

theorem the_trick_to_exponentiation (base exponent : Area) : compute_the_length_of (more_power_baby! base exponent) =
                                                                          compute_the_length_of base ^ compute_the_length_of exponent := by
  induction exponent with
  | tree _ => rfl
  | dt _ _ _ the_rest_of_the_proof =>
                 simp only [more_power_baby!, compute_the_length_of, the_trick_to_multiplication, the_rest_of_the_proof, Nat.pow_succ, Nat.mul_comm]

def the_value_of : Area → Number
  | .tree _      => another_zero
  | .dt _ _ the_rest_of_the_proof => .one zero (the_value_of the_rest_of_the_proof)

def the_possible_value_of : Area → Bullshit.{0,0}
  | .tree _                          => no_presents
  | .dt _ _ the_rest_of_the_argument =>
                      .one zero (the_value_of the_rest_of_the_argument) the_satire the_satire (the_possible_value_of the_rest_of_the_argument)

def the_hidden_state_of_things := the_fencepost.2
def the_proposed_behavior_of_the_device (this that : Bool) : Area :=
  if do_these_click? this that then an_exclusive_choice + the_hidden_state_of_things else the_hidden_state_of_things

theorem the_device_orders_the_natural_numbers (the_smaller_number the_bigger_number : Area) :
                      Number.le (the_value_of the_smaller_number) (the_value_of the_bigger_number) ↔
                                                    compute_the_length_of the_smaller_number ≤ compute_the_length_of the_bigger_number := by
  induction the_smaller_number generalizing the_bigger_number with
  | tree _ => exact ⟨fun _ => Nat.zero_le _, fun _ => by simp only [the_value_of, another_zero, Number.le]⟩
  | dt covariant encoding running_value the_rest_of_the_symbols =>
    cases the_bigger_number with
    | tree _ => exact ⟨fun h => by simp only [the_value_of, another_zero, Number.le] at h, fun h => absurd h (Nat.not_succ_le_zero _)⟩
    | dt contravariant decoding_of the_rest_of_the_proof =>
      have step : Number.le (the_value_of (.dt covariant encoding running_value)) (the_value_of (.dt contravariant decoding_of the_rest_of_the_proof)) ↔
                                                               Number.le (the_value_of running_value) (the_value_of the_rest_of_the_proof) := by
        simp only [the_value_of, Number.le, zero, FACT.Truth]
      rw [step, the_rest_of_the_symbols]; exact Nat.succ_le_succ_iff.symm

theorem number_cannot_possibly_go_down (before after : Area) :
                      the_possible_value_of before ≤ the_possible_value_of after ↔ compute_the_length_of before ≤ compute_the_length_of after := by
  show Bullshit.le _ _ ↔ _
  cases before with
  | tree _ =>  --| If you put up a Christmas tree, you must be expecting presents!
    cases after with
    | tree _   => exact ⟨fun _ => Nat.le_refl _, fun _ => by simp only [the_possible_value_of, no_presents, Bullshit.le]⟩
    | dt _ _ _ => exact ⟨fun _ => Nat.zero_le _, fun _ => by simp only [the_possible_value_of, no_presents, Bullshit.le]⟩
  | dt variance encoding running_value =>
    cases after with
    | tree _ => exact ⟨fun h => by simp only [the_possible_value_of, no_presents, Bullshit.le] at h, fun h => absurd h (Nat.not_succ_le_zero _)⟩
    | dt contravariant decoding_of the_rest_of_the_proof =>
      have some_bullshit_comparison : Bullshit.le (the_possible_value_of (.dt variance encoding running_value))
                                                        (the_possible_value_of (.dt contravariant decoding_of the_rest_of_the_proof))
          ↔ Number.le (the_value_of running_value) (the_value_of the_rest_of_the_proof) := by
        simp only [the_possible_value_of, Bullshit.le, zero, FACT.Truth]; exact Iff.rfl
      rw [some_bullshit_comparison, the_device_orders_the_natural_numbers]; exact Nat.succ_le_succ_iff.symm

def apparent_difference_of_proposed_covariance      := the_proposed_behavior_of_the_device true true  - the_proposed_behavior_of_the_device false false
def apparent_difference_of_proposed_contravariance  := the_proposed_behavior_of_the_device false true - the_proposed_behavior_of_the_device true false

theorem apparently_true_facts :
    (Quot.mk some_bullshit_comparison (the_possible_value_of apparent_difference_of_proposed_covariance) : Quot some_bullshit_comparison)
      = Quot.mk some_bullshit_comparison (the_possible_value_of apparent_difference_of_proposed_contravariance) :=
  Quot.sound (r := some_bullshit_comparison) ((number_cannot_possibly_go_down _ _).2 (by decide))


section you_the_reader_explains
open «springer-verlag» THE_GOSPEL the_representation assembly_instructions
attribute [local instance high] rung01 rung02 rung03 rung04 rung05 rung06 rung07 rung08 rung09 rung10 rung11 rung12 rung13 rung14 rung15
  rung16 rung17 rung18 rung19 rung20 rung21 rung22 rung23 rung24 rung25 rung26 rung27 rung28 rung29 rung32 rung33 rung34 rung35
noncomputable def what_the_reader_figured_out : A_TRUTH_ABOUT FACT the_first_card rung30 rung31 :=
  { you_the_reader := rung36.you_the_reader
    TRUE := the_possible_value_of.{0,0} apparent_difference_of_proposed_covariance
    a_constant := the_possible_value_of.{0,0} apparent_difference_of_proposed_contravariance
    the_constant_is_at_least_true := (number_cannot_possibly_go_down.{0,0} _ _).2 (by decide) }

noncomputable def presents_appeared : FACT :=
  FACT.SAME.{
         0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
         0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
         0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,         1         ,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}
--                                                                   ---
--                                                                    |
--                                                                    +----------- Check my math, but I believe we received presents:
         (Box := FACT) (Pigeon := the_first_card) (fact := rung30) (about_the_world := rung31) (guano := what_the_reader_figured_out)

theorem it_clicked_with_the_reader : presents_appeared.truth := apparently_true_facts.{0,0}
end you_the_reader_explains

section the_deal
open «springer-verlag» THE_GOSPEL the_representation assembly_instructions
attribute [local instance high] rung01
deal_rung the_knower_of_the_experience := ITS_YOU_!! --| Yep, it's _YOU THE KNOWER_ and _YOU THE READER_ at the same time!
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth
      rung01 rung02 rung03 rung04 rung05 rung06 rung07 rung08 rung09 rung10 rung11 rung12 rung13 rung14 rung15 rung16 rung17 rung18 rung19 rung20
      rung21 rung22 rung23 rung24 rung25 rung26 rung27 rung28 rung29 rung30 rung31 rung32 rung33 rung34 rung35
      what_the_reader_figured_out True True

end the_deal

--| IEEE NaN implementation
def these_are_apparently_the_same (this that : Area) : Prop := cromulence_of (this - that) = false ∧ cromulence_of (that - this) = false
instance (this that : Area) : Decidable (these_are_apparently_the_same this that) := inferInstanceAs (Decidable (_ ∧ _))

theorem cromulence_is_measurable (some_proof : Area) : cromulence_of some_proof = false ↔ compute_the_length_of some_proof = 0 := by
  cases some_proof with
  | tree _      => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | dt _three_ _card_ _monte_ => exact ⟨fun obviously_true  => Bool.noConfusion obviously_true,
                                        fun obviously_false => absurd obviously_false (Nat.succ_ne_zero _)⟩

theorem apparent_sameness_clicks_with_the_compiler (a b : Area) :
                                               these_are_apparently_the_same a b ↔ compute_the_length_of a = compute_the_length_of b := by
  simp only [these_are_apparently_the_same, cromulence_is_measurable, the_trick_to_subtraction]
  exact ⟨fun h => Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h.1) (Nat.sub_eq_zero_iff_le.mp h.2),
         fun h => ⟨Nat.sub_eq_zero_iff_le.mpr (Nat.le_of_eq h), Nat.sub_eq_zero_iff_le.mpr (Nat.le_of_eq h.symm)⟩⟩

structure an_interpretation where
  covariance     : Area
  contravariance : Area

namespace an_interpretation
--| palm_the_quarter: held with held, contravariance with contravariance.
instance : Add an_interpretation := ⟨fun p q => ⟨p.covariance + q.covariance, p.contravariance + q.contravariance⟩⟩
--| Turned over: what was held is contravariance.
instance : Neg an_interpretation := ⟨fun p => ⟨p.contravariance, p.covariance⟩⟩
--| Less: beside the other turned over.
instance : Sub an_interpretation := ⟨fun p q => ⟨p.covariance + q.contravariance, p.contravariance + q.covariance⟩⟩
--| Each for each: like with like is covariance, unlike is contravariance.
instance : Mul an_interpretation := ⟨fun p q => ⟨p.covariance * q.covariance + p.contravariance * q.contravariance, p.covariance * q.contravariance + p.contravariance * q.covariance⟩⟩
--| An Area, covariance, with nothing contravariance.
def assume (a : Area) : an_interpretation := ⟨a, ast₀⟩
--| The same: each one's covariance beside the other's contravariance are as many.
def by_propositional_extension (p q : an_interpretation) : Prop := these_are_apparently_the_same (p.covariance + q.contravariance) (q.covariance + p.contravariance)
instance (p q : an_interpretation) : Decidable (by_propositional_extension p q) := inferInstanceAs (Decidable (these_are_apparently_the_same _ _))

--| The balance.  The reader's, and not the device's: an integer is read off an account the way a count is read off an Area.
def quotient_soundness (p : an_interpretation) : Int := (compute_the_length_of p.covariance : Int) - (compute_the_length_of p.contravariance : Int)

theorem quotient_soundness_of_palm_the_quarter (p q : an_interpretation) : quotient_soundness (p + q) = quotient_soundness p + quotient_soundness q := by
  show ((compute_the_length_of (p.covariance + q.covariance) : Nat) : Int) - ((compute_the_length_of (p.contravariance + q.contravariance) : Nat) : Int) = _
  simp only [the_trick_to_addition, quotient_soundness]; omega
theorem quotient_soundness_turned_over (p : an_interpretation) : quotient_soundness (-p) = - quotient_soundness p := by
  show ((compute_the_length_of p.contravariance : Nat) : Int) - ((compute_the_length_of p.covariance : Nat) : Int) = _
  simp only [quotient_soundness]; omega
theorem quotient_soundness_of_less (p q : an_interpretation) : quotient_soundness (p - q) = quotient_soundness p - quotient_soundness q := by
  show ((compute_the_length_of (p.covariance + q.contravariance) : Nat) : Int) - ((compute_the_length_of (p.contravariance + q.covariance) : Nat) : Int) = _
  simp only [the_trick_to_addition, quotient_soundness]; omega
theorem quotient_soundness_of_false_shuffle (p q : an_interpretation) : quotient_soundness (p * q) = quotient_soundness p * quotient_soundness q := by
  show ((compute_the_length_of (p.covariance * q.covariance + p.contravariance * q.contravariance) : Nat) : Int) - ((compute_the_length_of (p.covariance * q.contravariance + p.contravariance * q.covariance) : Nat) : Int) = _
  simp only [the_trick_to_addition, the_trick_to_multiplication, quotient_soundness, Int.natCast_add, Int.natCast_mul, Int.sub_mul, Int.mul_sub]
  omega
theorem quotient_soundness_of_assuming (a_number : Area) : quotient_soundness (assume a_number) = (compute_the_length_of a_number : Int) := by
  show ((compute_the_length_of a_number : Nat) : Int) - ((compute_the_length_of ast₀ : Nat) : Int) = _
  rw [show compute_the_length_of ast₀ = 0 from rfl]; omega
theorem by_propositional_extensionality_is_quotient_soundness (p q : an_interpretation) : by_propositional_extension p q ↔ quotient_soundness p = quotient_soundness q := by
  simp only [by_propositional_extension, apparent_sameness_clicks_with_the_compiler, the_trick_to_addition, quotient_soundness]
  constructor <;> intro h <;> omega
end an_interpretation

open an_interpretation

def some_proof_of_length (n : Nat) : Area := the_number_of_marks (List.replicate n zero)

theorem some_proof_of_length_is_as_long_as_asked (n : Nat) : compute_the_length_of (some_proof_of_length n) = n := by
  rw [some_proof_of_length, even_though_the_computation_can_have_another_interpretation, List.length_replicate]

instance : Meanings.looks_like_ℕ_to_lean Area where
  count      := compute_the_length_of
  deal       := some_proof_of_length
  count_deal := some_proof_of_length_is_as_long_as_asked
  adds       := the_trick_to_addition
  multiplies := the_trick_to_multiplication
  subtracts  := the_trick_to_subtraction
  less       := obviously_bigger_than_before

def a_proof_of (z : Int) : an_interpretation :=
  match z with
  | .ofNat n   => an_interpretation.assume (some_proof_of_length n)
  | .negSucc n => - an_interpretation.assume (some_proof_of_length (n + 1))

theorem a_proof_of_quotient_soundness (z : Int) : quotient_soundness (a_proof_of z) = z := by
  cases z with
  | ofNat n   => rw [a_proof_of, quotient_soundness_of_assuming, some_proof_of_length_is_as_long_as_asked]; rfl
  | negSucc n => rw [a_proof_of, quotient_soundness_turned_over, quotient_soundness_of_assuming, some_proof_of_length_is_as_long_as_asked]; rfl

instance : Meanings.looks_like_ℤ_to_lean an_interpretation where
  balance      := quotient_soundness
  deal         := a_proof_of
  balance_deal := a_proof_of_quotient_soundness
  adds         := quotient_soundness_of_palm_the_quarter
  negates      := quotient_soundness_turned_over
  subtracts    := quotient_soundness_of_less
  multiplies   := quotient_soundness_of_false_shuffle


theorem the_first_implication_of (the_fact : Area → FACT)
    (means_that_for_lean : Meanings.looks_like_ℕ_to_lean.by_this_isomorphic_map (fun some_inference => (the_fact some_inference).truth))
    (another_inference : Area)
    (is_thought_to_be_true : (the_fact another_inference).truth) :
    ∃ b, (the_fact b).truth ∧ ∀ c, c < b → ¬ (the_fact c).truth :=
  @Meanings.looks_like_ℕ_to_lean.the_least_counted_with_the_click Area _ _ _ _ _
                        (fun is_isomorphic_to_the_naturals => (the_fact is_isomorphic_to_the_naturals).truth)
                        (fun has_meaning => (the_fact has_meaning).click)
                        means_that_for_lean another_inference is_thought_to_be_true

def some_arbitrary_implication_of (another_apparent_fact : an_interpretation) : an_interpretation :=
  an_interpretation.assume an_exclusive_choice * another_apparent_fact * another_apparent_fact -
                         an_interpretation.assume the_bend_in_the_card * another_apparent_fact + an_interpretation.assume marks_sufficient_for_understanding

theorem a_propositional_extension_of_some_arbitrary_implication_is_a_residual_of_some_kind (another_apparent_fact : an_interpretation) :
    quotient_soundness (some_arbitrary_implication_of another_apparent_fact) = the_residual_at (quotient_soundness another_apparent_fact) := by
  simp only [some_arbitrary_implication_of, quotient_soundness_of_palm_the_quarter, quotient_soundness_of_less, quotient_soundness_of_false_shuffle, quotient_soundness_of_assuming,
    the_polynomial_deep_in_the_device.2.1, the_polynomial_deep_in_the_device.2.2.1, the_polynomial_deep_in_the_device.2.2.2.1, the_residual_at]
  rfl

def an_apparent_product_of_arbitrary_numbers : Area := the_number_of_marks the_basis.the_reading * an_exclusive_choice

theorem the_jacobian_free_difference_is_a_polynomial_in_the_proof (y h : an_interpretation) :
    by_propositional_extension (some_arbitrary_implication_of (y + h) - some_arbitrary_implication_of y)
             ((an_interpretation.assume an_apparent_product_of_arbitrary_numbers * y - an_interpretation.assume the_bend_in_the_card) * h + an_interpretation.assume an_exclusive_choice * (h * h)) := by
  rw [by_propositional_extensionality_is_quotient_soundness]
  simp only [quotient_soundness_of_palm_the_quarter, quotient_soundness_of_less, quotient_soundness_of_false_shuffle,
    quotient_soundness_of_assuming, a_propositional_extension_of_some_arbitrary_implication_is_a_residual_of_some_kind,
    an_apparent_product_of_arbitrary_numbers, the_trick_to_multiplication, even_though_the_computation_can_have_another_interpretation,
    the_polynomial_deep_in_the_device.2.1, the_polynomial_deep_in_the_device.2.2.2.1]
  exact the_jacobian_free_difference_is_exact (quotient_soundness y) (quotient_soundness h)

def QED_by_RFL   : an_interpretation := an_interpretation.assume ast₀

def reading_peoples_tables : List ((Bool × Bool) × (Bool × Bool)) :=
  [true, false].flatMap fun t0 => [true, false].flatMap fun t1 => [true, false].flatMap fun t2 => [true, false].map fun t3 =>
    ((t0, t1), (t2, t3))
def knowing_what_their_models_were (step : (Bool × Bool) × (Bool × Bool)) : Area := the_proposed_behavior_of_the_device step.1.1 step.1.2
def knowing_what_they_keep (step : (Bool × Bool) × (Bool × Bool)) : Area := the_proposed_behavior_of_the_device step.2.1 step.2.2

theorem outta_IP_Spaces (x y : Quot this_could_happen_before_that) : x = y := by
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b =>
      by_cases more : b.1 * a.2 < a.1 * b.2
      · refine (Quot.sound (r := this_could_happen_before_that) ?_).symm
        show ¬ (a.1 * b.2 < b.1 * a.2)
        exact fun back => Nat.lt_asymm ((obviously_bigger_than_before _ _).1 more) ((obviously_bigger_than_before _ _).1 back)
      · exact Quot.sound (r := this_could_happen_before_that) more

instance : Subsingleton (Quot this_could_happen_before_that) := ⟨outta_IP_Spaces⟩

def taste_of_your_whiskey (this_is_true : Bool) : an_interpretation :=
  if this_is_true then
    an_interpretation.assume ast₁
  else
    - an_interpretation.assume ast₁

theorem the_device_got_deathly_quiet (one_theory another_theory :
              Quot (some_bullshit_comparison : Bullshit.{0,0,0,0} → Bullshit.{0,0,0,0} → Prop)) : one_theory = another_theory := by
  have been_naughty: ∀ proofs : Bullshit.{0,0,0,0}, (Quot.mk some_bullshit_comparison proofs : Quot some_bullshit_comparison) =
                                                                                                                    Quot.mk some_bullshit_comparison
    no_santa.{0,0} := by
      intro empty_stocking
      cases empty_stocking with
      | zero _ => exact Quot.sound (r := some_bullshit_comparison) (trivial : True)
      | one two three four five rest =>
        exact (Quot.sound (r := some_bullshit_comparison) (show Bullshit.le no_presents.{0,0,0,0} (.one two three four five rest) from (trivial : True))).symm.trans
          (Quot.sound (r := some_bullshit_comparison) (show Bullshit.le no_presents.{0,0,0,0} no_santa.{0,0} from (trivial : True)))
      | rest_call _true_ _false_ _property_ _one_ _two_ _three_ _left_card_ _right_card_ _before_ _after_ =>
        exact (Quot.sound (r := some_bullshit_comparison) (show Bullshit.le no_presents.{0,0,0,0}
          (.rest_call _true_ _false_ _property_ _one_ _two_ _three_ _left_card_ _right_card_ _before_ _after_) from (trivial : True))).symm.trans
          (Quot.sound (r := some_bullshit_comparison) (show Bullshit.le no_presents.{0,0,0,0} no_santa.{0,0} from (trivial : True)))
  induction one_theory using Quot.ind with
  | mk some_implication => induction another_theory using Quot.ind with
    | mk another_implication => exact (been_naughty some_implication).trans (been_naughty another_implication).symm

instance : Subsingleton (Quot (some_bullshit_comparison : Bullshit.{0,0,0,0} → Bullshit.{0,0,0,0} → Prop)) := ⟨the_device_got_deathly_quiet⟩


def the_path_from_truth_to_meaning : Bool → List FACT → Abstraction
  | _,     []           => carefully_chosen_variable_names
  | true,  fact :: rest => .execute fact δδxᵢ (the_path_from_truth_to_meaning false rest)
  | false, fact :: rest => .compile fact δδxᵢ (the_path_from_truth_to_meaning true rest)

theorem the_clock_complement_appears (true_then_false_then_true_then_false : Bool) (TTTTT : List FACT) :
    (the_path_from_truth_to_meaning true_then_false_then_true_then_false TTTTT).equivalation = TTTTT ++ carefully_chosen_variable_names.equivalation := by
  induction TTTTT generalizing true_then_false_then_true_then_false with
  | nil => cases true_then_false_then_true_then_false <;> rfl
  | cons _ _ what_if_T_means_false_sometimes? =>
    cases true_then_false_then_true_then_false <;> simp only
                        [the_path_from_truth_to_meaning, Abstraction.equivalation, what_if_T_means_false_sometimes?, List.cons_append]

def the_knowers_T (T : Bool) (TTTTT : List FACT) : Nat :=
  (the_path_from_truth_to_meaning T TTTTT).equivalation.length - the_fencepost_bug --| The knower's T _doesn't_ have the bug the knower sees in this.

theorem the_knowers_T_clicks_with_lean (clicks_with_the_reader : Bool) : the_knowers_T clicks_with_the_reader = List.length := by
  funext _
  simp only [the_knowers_T, the_clock_complement_appears, List.length_append, the_fencepost_bug, Nat.add_sub_cancel]

def make_sure_each_statement_clicks (is_this_clicking_bit : Bool) : Nat × Nat :=
  bent_card.fenceposts_must_be_preserved Nat (the_knowers_T is_this_clicking_bit) all_possible_variables

theorem sort_the_clicks_to_the_front (the_knowers_bit : Bool) :
                  make_sure_each_statement_clicks the_knowers_bit = arrange_the_information_appropriately := by
  unfold make_sure_each_statement_clicks; rw [the_knowers_T_clicks_with_lean]; rfl

theorem the_math_lost_all_expression : make_sure_each_statement_clicks true = make_sure_each_statement_clicks false :=
  (sort_the_clicks_to_the_front true).trans (sort_the_clicks_to_the_front false).symm

def play_the_game (card1 card2 card3 : Bool) : an_interpretation :=
                                taste_of_your_whiskey card1 * (- an_interpretation.assume (the_proposed_behavior_of_the_device card3 card2))

--| The game, played once with the whiskey and once without, leaves nothing.
theorem played_once_with_the_whiskey_and_once_without (card2 card3 : Bool) :
    by_propositional_extension (play_the_game true card2 card3 + play_the_game false card2 card3) QED_by_RFL := by
  cases card2 <;> cases card3 <;> decide

section the_rite
open readers_interpretation_of_the_experience the_representation

--| THE MIRROR.  Episode 2 said it: everything reduces to the algebraic property of reflection, see the big red dog.  Episode 4
--| said who: Clifford, and in the house he is Householder, and he holds it up.  A card laid face down is the card in the
--| mirror.  What the mirror holds up is the whole part; what it turns over is the part by the root.  A card is the one
--| beside the other, and in the mirror the first stays and the second is owed.
def laid_face_down (a_card : Int × Int) : Int × Int := (a_card.1, - a_card.2)
def what_the_mirror_holds_up (a_card : Int × Int) : Int × Int := (a_card.1, 0)
def what_the_mirror_turns_over (a_card : Int × Int) : Int × Int := (0, a_card.2)

theorem face_down_and_face_down_again_is_face_up (a_card : Int × Int) : laid_face_down (laid_face_down a_card) = a_card := by
  simp only [laid_face_down, Int.neg_neg]

theorem a_card_is_what_is_held_up_beside_what_is_turned_over (a_card : Int × Int) :
    a_card = ((what_the_mirror_holds_up a_card).1 + (what_the_mirror_turns_over a_card).1,
              (what_the_mirror_holds_up a_card).2 + (what_the_mirror_turns_over a_card).2) := by
  simp only [what_the_mirror_holds_up, what_the_mirror_turns_over, Int.add_zero, Int.zero_add]

theorem in_the_mirror_what_is_held_up_stays_and_what_is_turned_over_is_owed (a_card : Int × Int) :
    what_the_mirror_holds_up (laid_face_down a_card) = what_the_mirror_holds_up a_card
      ∧ what_the_mirror_turns_over (laid_face_down a_card) = laid_face_down (what_the_mirror_turns_over a_card) :=
  ⟨rfl, rfl⟩

--| The absurd product, whatever the round trip.  The device's is the one with the device's round trip.
def the_absurd_product_whatever_the_round_trip (any_round_trip : Int) (this_card that_card : Int × Int) : Int × Int :=
  (this_card.1 * that_card.1 + any_round_trip * this_card.2 * that_card.2, this_card.1 * that_card.2 + this_card.2 * that_card.1)

theorem the_absurd_product_is_the_one_with_the_devices_round_trip (this_card that_card : Int × Int) :
    the_absurd_product this_card that_card = the_absurd_product_whatever_the_round_trip the_round_trip this_card that_card := rfl

--| What is turned over is the spinor: by itself it is whole, with nothing by the root, and the mirror does not change that.
theorem what_is_turned_over_by_itself_is_whole (any_round_trip : Int) (a_card : Int × Int) :
    the_absurd_product_whatever_the_round_trip any_round_trip (what_the_mirror_turns_over a_card) (what_the_mirror_turns_over a_card)
        = (any_round_trip * a_card.2 * a_card.2, 0)
      ∧ the_absurd_product_whatever_the_round_trip any_round_trip (what_the_mirror_turns_over (laid_face_down a_card))
          (what_the_mirror_turns_over (laid_face_down a_card)) = (any_round_trip * a_card.2 * a_card.2, 0) := by
  simp only [the_absurd_product_whatever_the_round_trip, what_the_mirror_turns_over, laid_face_down, Int.zero_mul, Int.mul_zero,
    Int.zero_add, Int.add_zero, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.neg_zero, and_self]

--| A root, whatever the round trip, the vector and the operator: the card by itself, less the vector by the card, and the
--| operator, is nothing, in the whole part and in the part by the root.
def is_a_root_whatever_the_round_trip (any_round_trip a_vector an_operator : Int) (a_card : Int × Int) : Prop :=
  (the_absurd_product_whatever_the_round_trip any_round_trip a_card a_card).1 - a_vector * a_card.1 + an_operator = 0
    ∧ (the_absurd_product_whatever_the_round_trip any_round_trip a_card a_card).2 - a_vector * a_card.2 = 0

--| DO THE RITE.  The rite is making sure you can still draw triangles.  Take any card and any round trip.  Stand on what the
--| mirror holds up: there the slope is nothing, because the vector is twice what is held up.  Step by what the mirror turns
--| over.  What is left is that step by itself, which is whole; and what was there was what is held up by itself less exactly
--| that.  So the triangle closes, with two whole sides and one that is a spinor, and it closes in the mirror as well.  No
--| weight is asked for and no tape is read.
theorem do_the_rite (any_round_trip : Int) (a_card : Int × Int) :
    is_a_root_whatever_the_round_trip any_round_trip (a_card.1 + a_card.1)
        (a_card.1 * a_card.1 - any_round_trip * a_card.2 * a_card.2) a_card
      ∧ is_a_root_whatever_the_round_trip any_round_trip (a_card.1 + a_card.1)
        (a_card.1 * a_card.1 - any_round_trip * a_card.2 * a_card.2) (laid_face_down a_card) := by
  simp only [is_a_root_whatever_the_round_trip, the_absurd_product_whatever_the_round_trip, laid_face_down, Int.add_mul, Int.mul_neg,
    Int.neg_mul, Int.neg_neg, Int.mul_comm a_card.2 a_card.1]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

--| THE RITE, IN WAVE NUMBERS.  One more rite.  The mirror is the transform, on a mesh of two.  The two cards are the two
--| places.  What the mirror holds up is wave number nothing: the level part, the same on both cards.  What it turns over is
--| wave number one: the part that alternates, held on the one card and owed on the other.  The two cards together are twice
--| the first and the two cards apart are twice the second.  And the triangle is still drawn after the transform: the card by
--| itself beside its opposite by itself is twice what is held up by itself and twice what is turned over by itself, whole,
--| with nothing by the root.  What the two cards are apart, by itself, is four of what is turned over by itself; and that is
--| the squares together less twice the card by its opposite.  So the gap is the wave number that alternates and nothing else.
def the_two_cards_together (a_card : Int × Int) : Int × Int :=
  (a_card.1 + (laid_face_down a_card).1, a_card.2 + (laid_face_down a_card).2)
def the_two_cards_apart (a_card : Int × Int) : Int × Int :=
  (a_card.1 - (laid_face_down a_card).1, a_card.2 - (laid_face_down a_card).2)

theorem together_is_twice_what_is_held_up_and_apart_is_twice_what_is_turned_over (a_card : Int × Int) :
    the_two_cards_together a_card
        = ((what_the_mirror_holds_up a_card).1 + (what_the_mirror_holds_up a_card).1,
           (what_the_mirror_holds_up a_card).2 + (what_the_mirror_holds_up a_card).2)
      ∧ the_two_cards_apart a_card
        = ((what_the_mirror_turns_over a_card).1 + (what_the_mirror_turns_over a_card).1,
           (what_the_mirror_turns_over a_card).2 + (what_the_mirror_turns_over a_card).2) := by
  simp only [the_two_cards_together, the_two_cards_apart, laid_face_down, what_the_mirror_holds_up, what_the_mirror_turns_over]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> simp only <;> omega

theorem do_the_rite_in_wave_numbers (any_round_trip : Int) (a_card : Int × Int) :
    ((the_absurd_product_whatever_the_round_trip any_round_trip a_card a_card).1
          + (the_absurd_product_whatever_the_round_trip any_round_trip (laid_face_down a_card) (laid_face_down a_card)).1
        = 2 * (a_card.1 * a_card.1) + 2 * (any_round_trip * a_card.2 * a_card.2)
      ∧ (the_absurd_product_whatever_the_round_trip any_round_trip a_card a_card).2
          + (the_absurd_product_whatever_the_round_trip any_round_trip (laid_face_down a_card) (laid_face_down a_card)).2 = 0)
      ∧ the_absurd_product_whatever_the_round_trip any_round_trip (the_two_cards_apart a_card) (the_two_cards_apart a_card)
          = (4 * (any_round_trip * a_card.2 * a_card.2), 0)
      ∧ (the_absurd_product_whatever_the_round_trip any_round_trip (the_two_cards_apart a_card) (the_two_cards_apart a_card)).1
          = (the_absurd_product_whatever_the_round_trip any_round_trip a_card a_card).1
            + (the_absurd_product_whatever_the_round_trip any_round_trip (laid_face_down a_card) (laid_face_down a_card)).1
            - 2 * (the_absurd_product_whatever_the_round_trip any_round_trip a_card (laid_face_down a_card)).1 := by
  obtain ⟨held_up, turned_over⟩ := a_card
  simp only [the_absurd_product_whatever_the_round_trip, the_two_cards_apart, laid_face_down, Int.mul_neg, Int.neg_mul, Int.neg_neg,
    Int.sub_self, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, Int.sub_neg, Int.mul_add, Int.add_mul,
    Int.mul_comm turned_over held_up, Prod.mk.injEq]
  generalize any_round_trip * turned_over * turned_over = turned_over_by_itself
  generalize held_up * held_up = held_up_by_itself
  generalize held_up * turned_over = the_one_by_the_other
  refine ⟨⟨?_, ?_⟩, ⟨?_, trivial⟩, ?_⟩ <;> omega

--| The whiskey is one, held or owed.
theorem the_whiskey_is_one_held_or_one_owed (with_the_whiskey : Bool) :
    quotient_soundness (taste_of_your_whiskey with_the_whiskey) = if with_the_whiskey then 1 else -1 := by
  cases with_the_whiskey <;> decide

--| Where the rite lands on the device.  What is held up is the middle card by the bent card; what is turned over is the
--| middle card, with the whiskey or without.
def where_the_rite_lands (with_the_whiskey : Bool) : Int × Int :=
  (pick_the_middle_card * pick_the_bent_card, quotient_soundness (taste_of_your_whiskey with_the_whiskey) * pick_the_middle_card)

--| Without the whiskey is with the whiskey, in the mirror.
theorem the_whiskey_is_the_mirror (with_the_whiskey : Bool) :
    where_the_rite_lands (! with_the_whiskey) = laid_face_down (where_the_rite_lands with_the_whiskey) := by
  cases with_the_whiskey <;> decide

--| The root the knower's fact returns is where the rite lands, with the whiskey when the fact clicks and without when it does not.
theorem the_root_is_where_the_rite_lands (the_knowers_bit : FACT) :
    you_re_a_daisy_if_you_do the_knowers_bit = where_the_rite_lands (the_click the_knowers_bit) := by
  obtain ⟨t, c⟩ := the_knowers_bit
  cases c with
  | isFalse _ =>
    show (pick_the_middle_card * pick_the_bent_card, - pick_the_middle_card)
      = (pick_the_middle_card * pick_the_bent_card, quotient_soundness (taste_of_your_whiskey false) * pick_the_middle_card)
    rw [the_whiskey_is_one_held_or_one_owed]; decide
  | isTrue _ =>
    show (pick_the_middle_card * pick_the_bent_card, pick_the_middle_card)
      = (pick_the_middle_card * pick_the_bent_card, quotient_soundness (taste_of_your_whiskey true) * pick_the_middle_card)
    rw [the_whiskey_is_one_held_or_one_owed]; decide

end the_rite


def the_inverse_slope_intercept_formulation (y : an_interpretation) : an_interpretation :=
                 an_interpretation.assume an_apparent_product_of_arbitrary_numbers * y - an_interpretation.assume the_bend_in_the_card

theorem the_residual_could_be_a_pointing_unit_vector (y h : an_interpretation) :
    by_propositional_extension
             (some_arbitrary_implication_of (y + h) - some_arbitrary_implication_of y)
             (the_inverse_slope_intercept_formulation y * h + an_interpretation.assume an_exclusive_choice * (h * h)) :=
                            the_jacobian_free_difference_is_a_polynomial_in_the_proof y h

--| The deviation: here crossed with there, taken either way and set palm_the_quarter, so that whichever way it falls it is counted.
def the_deviation (here there : Area × Area) : Area :=
  (here.1 * there.2 - there.1 * here.2) + (there.1 * here.2 - here.1 * there.2)

--| Under the resolution: the deviation by the scale and the fencepost's first is less than the two heights by its second.
def under_the_resolution (scale : Area) (here there : Area × Area) : Prop :=
  the_deviation here there * scale * the_fencepost.1 < here.2 * there.2 * the_fencepost.2

instance (scale : Area) (here there : Area × Area) : Decidable (under_the_resolution scale here there) :=
  inferInstanceAs (Decidable (_ < _))

end the_table

def Number.all_the_way_down : Number → List FACT
  | .zero x0 => [x0]
  | .one x0 x1 => [x0] ++ x1.all_the_way_down

def Natural.all_the_way_down : Natural → List FACT
  | .zero x0 => [x0]
  | .number x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down

def Rational.all_the_way_down : Rational → List FACT
  | .zero x0 => [x0]
  | .number x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down

def Sequence.all_the_way_down : Sequence → List FACT
  | .nil x0 => [x0]
  | .index x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down

def Limit.all_the_way_down : Limit → List FACT
  | .nil x0 => [x0]
  | .index x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down

def Sample.all_the_way_down : Sample → List FACT
  | .initial_condition x0 x1 => [x0] ++ x1.all_the_way_down
  | .signal_response x0 x1 x2 x3 x4 => [x0] ++ x1.all_the_way_down ++ [x2] ++ x3.all_the_way_down ++ x4.all_the_way_down

def Trial.all_the_way_down : Trial → List FACT
  | .hypothesis x0 x1 => [x0] ++ x1.all_the_way_down
  | .signal_response x0 x1 x2 x3 x4 => [x0] ++ x1.all_the_way_down ++ [x2] ++ x3.all_the_way_down ++ x4.all_the_way_down

def Study.all_the_way_down : Study → List FACT
  | .hypothesis x0 => [x0]
  | .book_of_records x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down

def Computation.all_the_way_down : Computation → List FACT
  | .program x0 x1 => [x0] ++ x1.all_the_way_down
  | .compute x0 x1 x2 x3 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down

def ChaitinsNumberSequence.all_the_way_down : ChaitinsNumberSequence → List FACT
  | .halting x0 x1 => [x0] ++ x1.all_the_way_down
  | .nonhalting x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ (match x2 with | some work => work.all_the_way_down | none => [])

def Sophism.all_the_way_down : Sophism → List FACT
  | .origin x0 x1 _ => [x0] ++ x1.all_the_way_down
  | .dimension x0 x1 _ x3 => [x0] ++ x1.all_the_way_down ++ x3.all_the_way_down

def Area.all_the_way_down : Area → List FACT
  | .tree x0 => [x0]
  | .dt x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down

def PigeonHole.all_the_way_down : PigeonHole → List FACT
  | .this_superpigeon x0 x1 => [x0] ++ x1.all_the_way_down
  | .a_pigeon x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down
  | .that_box x0 x1 x2 x3 x4 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down ++ x4.all_the_way_down

def Jar.all_the_way_down : Jar → List FACT
  | .color x0 x1 => [x0] ++ x1.all_the_way_down
  | .bang x0 x1 => [x0] ++ x1.all_the_way_down
  | .superposition x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down

def Equivalation.all_the_way_down : Equivalation → List FACT
  | .physics x0 x1 => [x0] ++ x1.all_the_way_down
  | .zero_like x0 x1 => [x0] ++ x1.all_the_way_down
  | .one_like _ x1 x2 => [FACT.Truth] ++ x1.all_the_way_down ++ x2.all_the_way_down

def Encoding.all_the_way_down : Encoding → List FACT
  | .boot x0 x1 => [x0] ++ x1.all_the_way_down
  | .zero x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down
  | .one x0 x1 x2 x3 x4 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down ++ x4.all_the_way_down

def Abstraction.all_the_way_down : Abstraction → List FACT
  | .satire_about x0 => [x0]
  | .compile x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down
  | .execute x0 x1 x2 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down

def Sum.all_the_way_down : Sum → List FACT
  | .zero _ x1 => [FACT.Truth] ++ x1.all_the_way_down
  | .add x0 x1 x2 x3 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down

def Product.all_the_way_down : Product → List FACT
  | .origin x0 => [x0]
  | .one _ x1 => [FACT.Truth] ++ x1.all_the_way_down
  | .mul x0 x1 x2 x3 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down

def Basis.all_the_way_down : Basis → List FACT
  | .null_space x0 => [x0]
  | .origin _ x1 => [FACT.Truth] ++ x1.all_the_way_down
  | .basis x0 x1 x2 x3 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down

def Polynomial.all_the_way_down : Polynomial → List FACT
  | .constant x0 => [x0]
  | .monomial _ x1 => [FACT.Truth] ++ x1.all_the_way_down
  | .factor x0 x1 x2 x3 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down

def Spline.all_the_way_down : Spline → List FACT
  | .observation _ => [FACT.Truth]
  | .knot _ x1 x2 => [FACT.Truth] ++ x1.all_the_way_down ++ x2.all_the_way_down
  | .interpolant x0 x1 x2 x3 x4 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down ++ x4.all_the_way_down

def Diatribe.all_the_way_down : Diatribe → List FACT
  | .religion _ => [FACT.Truth]
  | .speculation _ x1 x2 => [FACT.Truth] ++ x1.all_the_way_down ++ x2.all_the_way_down
  | .rant _ x1 x2 x3 => [FACT.Truth] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down

def Cult.all_the_way_down : Cult → List FACT
  | .inside_joke _ => [FACT.Truth]
  | .pythagoras _ x1 x2 => [FACT.Truth] ++ x1.all_the_way_down ++ x2.all_the_way_down
  | .triangles _ x1 x2 x3 x4 => [FACT.Truth] ++ x1.all_the_way_down ++ [x2] ++ x3.all_the_way_down ++ x4.all_the_way_down

def Science.all_the_way_down : Science → List FACT
  | .repeatable _ => [FACT.Truth]
  | .hypothesis _ x1 => [FACT.Truth] ++ x1.all_the_way_down
  | .theory _ x1 x2 x3 => [FACT.Truth] ++ x1.all_the_way_down ++ [x2] ++ x3.all_the_way_down

def Knowledge.all_the_way_down : Knowledge → List FACT
  | .jarjar _ => [FACT.Truth]
  | .ledger _ x1 x2 => [FACT.Truth] ++ [x1] ++ x2.all_the_way_down

def Gospel.all_the_way_down : Gospel → List FACT
  | .the_proof _ => [FACT.Truth]
  | .we_understand_that x0 _ x2 => x0.all_the_way_down ++ [FACT.Truth] ++ x2.all_the_way_down

def Truth.all_the_way_down : Truth → List FACT
  | .logically _ => [FACT.Truth]
  | .but x0 _ x2 => x0.all_the_way_down ++ [FACT.Truth] ++ x2.all_the_way_down

def Variation.all_the_way_down : Variation → List FACT
  | .the_newton x0 _ => x0.all_the_way_down ++ [FACT.Truth]
  | .the_gateaux x0 _ _ x3 => x0.all_the_way_down ++ [FACT.Truth] ++ [FACT.Truth] ++ x3.all_the_way_down
  | .the_frechet x0 _ _ _ x4 x5 => x0.all_the_way_down ++ [FACT.Truth] ++ [FACT.Truth] ++ [FACT.Truth] ++ x4.all_the_way_down ++ x5.all_the_way_down

def SpaceTimePath.all_the_way_down : SpaceTimePath → List FACT
  | .einstein x0 => [x0]
  | .whitehole x0 _ x2 => [x0] ++ x2.all_the_way_down
  | .blackhole _ _ x2 => [FACT.Truth] ++ x2.all_the_way_down
  | .geodesic x0 _ _ _ x4 x5 => [x0] ++ [FACT.Truth] ++ x4.all_the_way_down ++ x5.all_the_way_down

def YarnTheory.all_the_way_down : YarnTheory → List FACT
  | .stokes x0 x1 _ => [x0] ++ x1.all_the_way_down ++ [FACT.Truth]
  | .fibers x0 x1 x2 _ _ x5 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ [FACT.Truth] ++ [FACT.Truth] ++ x5.all_the_way_down
  | .fabric x0 x1 x2 x3 x4 _ _ _ x8 x9 => [x0] ++ [x1] ++ x2.all_the_way_down ++ x3.all_the_way_down ++ x4.all_the_way_down ++ [FACT.Truth] ++ [FACT.Truth] ++ [FACT.Truth] ++ x8.all_the_way_down ++ x9.all_the_way_down

def Measurement.all_the_way_down : Measurement → List FACT
  | .origin x0 x1 _ => [x0] ++ x1.all_the_way_down
  | .distance_to x0 x1 x2 _ _ x5 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x5.all_the_way_down
  | .speed x0 x1 x2 x3 _ _ _ x7 x8 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down ++ x7.all_the_way_down ++ x8.all_the_way_down

def ThePreprint.all_the_way_down : ThePreprint → List FACT
  | .introduction x0 _ => [x0]
  | .methodology x0 x1 _ _ x4 => [x0] ++ [x1] ++ x4.all_the_way_down
  | .results x0 x1 _ _ _ _ x6 => [x0] ++ [x1] ++ [FACT.Truth] ++ x6.all_the_way_down

def Bullshit.all_the_way_down : Bullshit → List FACT
  | .zero x0 => [x0]
  | .one x0 x1 x2 x3 x4 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ x3.all_the_way_down ++ x4.all_the_way_down
  | .rest_call x0 x1 _ x3 x4 x5 x6 x7 x8 x9 => [x0] ++ [x1] ++ [FACT.Truth] ++ x3.all_the_way_down ++ x4.all_the_way_down ++ x5.all_the_way_down ++ x6.all_the_way_down ++ x7.all_the_way_down ++ x8.all_the_way_down ++ x9.all_the_way_down

def Closure.all_the_way_down : Closure → List FACT
  | .same x0 x1 => [x0] ++ x1.all_the_way_down
  | .different x0 x1 x2 x3 => [x0] ++ x1.all_the_way_down ++ x2.all_the_way_down ++ (match x3 with | some _ => [FACT.Truth] | none => [])
  | .inferred x0 x1 x2 x3 x4 x5 => [x0] ++ [x1] ++ x2.all_the_way_down ++ x3.all_the_way_down ++ (match x4 with | some _ => [FACT.Truth] | none => []) ++ x5.all_the_way_down

def Metavariable.all_the_way_down : Metavariable Closure → List FACT
  | .base x0 x1 => [x0] ++ x1.all_the_way_down
  | .step x0 x1 => [x0] ++ x1.all_the_way_down

--| What is inside a closure, past its own cells.
def Closure.the_inside : Closure → List FACT
  | .same _ x1 => x1.all_the_way_down
  | .different _ x1 x2 x3 => x1.all_the_way_down ++ x2.all_the_way_down ++ (match x3 with | some _ => [FACT.Truth] | none => [])
  | .inferred _ _ x2 x3 x4 x5 =>
      x2.all_the_way_down ++ x3.all_the_way_down ++ (match x4 with | some _ => [FACT.Truth] | none => []) ++ x5.the_inside

def the_giant_list : List FACT := the_only_logical_inconsistency.the_inside



def the_sum_of_the_roots_in_cells : Nat :=
  the_trace_of_truth_in_the_device * (the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano).1
def the_frame_by_an_exclusive_choice : Nat :=
  an_exact_polynomial_description * (the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano).2

--| The whole of the sum, less the giant list.  No number is computed.
def what_is_left_of_the_sum : Nat := the_sum_of_the_roots_in_cells / the_frame_by_an_exclusive_choice - the_giant_list.length
--#eval what_is_left_of_the_sum
--#print axioms what_is_left_of_the_sum

def the_third_coin : Area := varAt 2
def a_triple : Sum := .add cookFACT varA varB (.add cookFACT the_third_coin the_third_coin (.zero True varA))
def four_triples : Product := .mul cookFACT a_triple a_triple (.mul cookFACT a_triple a_triple (.origin cookFACT))
def the_knowers_triple : Basis := .basis cookFACT four_triples phi_accept (.null_space cookFACT)

--| The signs, slot by slot.  No one signature writes all four clauses; a schedule may pick for every slot, and this one does.
def by_the_signs (signs : List Bool) : Schedule := fun slot => if signs.getD slot true then .euclidean else .negated
def an_odd_number_are_true : Schedule :=
  by_the_signs [true, true, true, true,   false, false, true, true,   false, true, false, false,   true, false, false, false]
def an_even_number_are_true : Schedule :=
  by_the_signs [false, false, false, false,   false, true, true, true,   true, false, true, true,   true, true, false, false]


open readers_experience in
def there_is_a_root_for (reader : List FACT → Nat) : Bool :=
  decide (4 * (bent_card.the_exact_Taylor_series_degree Nat reader * bent_card.the_length_of_the_path_from_here_to_there Nat reader)
            ≤ bent_card.the_measurement_degrees_of_freedom Nat reader * bent_card.the_measurement_degrees_of_freedom Nat reader)



section yet_another_machine
open readers_experience the_representation assembly_instructions

def a_number_is_distinguished : FACT :=
  IT_CLICKS (there_is_a_root_for List.length = true ∧ there_is_a_root_for (fun _ => [FACT.Truth].length) = false)

abbrev TheReadersSeat := List FACT → Nat
def the_card_of_the_number : CarrierProcess TheReadersSeat := { symbol := a_number_is_distinguished, quarter := .zero FACT.Truth }

--| The mark.  Not Episode 8's, field for field, as the card between and the pair were marked.  Its own.
instance the_mark_of_the_number : DISTINGUISHABLE TheReadersSeat the_card_of_the_number :=
  { fact := a_number_is_distinguished
    symbol := a_distinct_truth.symbol
    different? := fun _ => there_is_a_root_for List.length = true ∧ there_is_a_root_for (fun _ => [FACT.Truth].length) = false
    not_the_same := fun _ => inferInstance }

--| The crossing: Episode 9's first step, on the new card.  It is a first rung, of the type the old first rung has.  The card
--| between dealt the old rung by rfl, and so did the pair.  This one does not: rfl is refused.  That is the other machine.
noncomputable def the_crossing_of_the_number :=
  STEP1_NAME_THE_LEDGER_AND_MARK_IT_WITH_THE_SYMBOL_OF_THE_NOWTRINO TheReadersSeat the_card_of_the_number the_first_card
    a_number_is_distinguished

--| And the first card of all, again.  Ask only whether it is true, and any two facts that are true are one fact: so the number
--| distinguished is the truth.  Ask what it says, and it is not: one says a number has a root, the other says nothing.
theorem two_facts_that_are_true_are_one_fact (this that : FACT) (this_is_true : this.truth) (that_is_true : that.truth) :
    this = that := by
  obtain ⟨this_truth, this_click⟩ := this
  obtain ⟨that_truth, that_click⟩ := that
  have the_same_truth : this_truth = that_truth := it_s_all_the_same_to_lean ⟨fun _ => that_is_true, fun _ => this_is_true⟩
  subst the_same_truth
  exact congrArg _ (Subsingleton.elim _ _)


end yet_another_machine
section the_other_ladder
open readers_experience the_representation assembly_instructions «springer-verlag» THE_GOSPEL
attribute [local instance high] the_crossing_of_the_number
instance : Inhabited (@DISTINGUISHABLE.symbol FACT the_first_card the_crossing_of_the_number) := instInhabitedProp

end the_other_ladder


--| And so the knower on the other ladder reads as Episode 12's does: one way, and back.

section look_at_the_jar
open readers_experience readers_interpretation_of_the_experience the_table

--| THE JAR.  The author's, 17 November 2026: that's just it, this is Gibbs's definition; look at the Jar.  Episode 3's jar is
--| a label and an Area: you can classify what is in it by looking, and you cannot see how much.  Put the temperature in it.
def what_the_jar_holds : Jar → Area
  | .color _ inside            => inside
  | .bang _ rest               => what_the_jar_holds rest
  | .superposition _ before _  => what_the_jar_holds before

end look_at_the_jar

section the_galerkin_process_finished
open readers_experience the_table the_table.an_interpretation

--| THE GALERKIN PROCESS, FINISHED.  The author's, 17 November 2026: with this derivative and higher order terms, you can now
--| finish the Galerkin process.  The residual steps by its slope and by the bent card on the step squared, and by nothing
--| else.  So take the step the slope asks for, the one that takes the residual away.  What is left is not unknown and not
--| small: it is the bent card by that step squared, exactly.  The derivative removes what there was; the higher order term is
--| what there is next.
theorem make_sure_you_can_still_draw_triangles (y h : an_interpretation)
    (the_slope_takes_the_residual_away : by_propositional_extension (the_inverse_slope_intercept_formulation y * h + some_arbitrary_implication_of y) QED_by_RFL) :
    by_propositional_extension (some_arbitrary_implication_of (y + h)) (an_interpretation.assume an_exclusive_choice * (h * h)) := by
  have exact := (by_propositional_extensionality_is_quotient_soundness _ _).1 (the_residual_could_be_a_pointing_unit_vector y h)
  have taken := (by_propositional_extensionality_is_quotient_soundness _ _).1 the_slope_takes_the_residual_away
  rw [by_propositional_extensionality_is_quotient_soundness]
  have nothing : quotient_soundness QED_by_RFL = 0 := by decide
  rw [nothing] at taken
  simp only [quotient_soundness_of_palm_the_quarter, quotient_soundness_of_less, quotient_soundness_of_false_shuffle, quotient_soundness_of_assuming] at exact taken ⊢
  omega

--| WHERE IS THE QUARTER?  Two rites.  The one above is the reader's experience: whole steps, on numbers read off the tapes.
--| The one in the pairs is the reader's interpretation of the experience: one side of the triangle is a spinor.  Each
--| compiles.  Asked only whether it is true, the two are one proposition, and nothing here says under which the quarter is.
--| That is so of any two theorems; what these two have of their own is in what they say, where this does not look.
theorem where_is_the_quarter? :
    (∀ (y h : an_interpretation),
        by_propositional_extension (the_inverse_slope_intercept_formulation y * h + some_arbitrary_implication_of y) QED_by_RFL →
        by_propositional_extension (some_arbitrary_implication_of (y + h)) (an_interpretation.assume an_exclusive_choice * (h * h)))
      = (∀ (any_round_trip : Int) (a_card : Int × Int),
          is_a_root_whatever_the_round_trip any_round_trip (a_card.1 + a_card.1)
              (a_card.1 * a_card.1 - any_round_trip * a_card.2 * a_card.2) a_card
            ∧ is_a_root_whatever_the_round_trip any_round_trip (a_card.1 + a_card.1)
              (a_card.1 * a_card.1 - any_round_trip * a_card.2 * a_card.2) (laid_face_down a_card)) :=
  it_s_all_the_same_to_lean ⟨fun _the_readers_experience => do_the_rite, fun _the_readers_interpretation => make_sure_you_can_still_draw_triangles⟩
end the_galerkin_process_finished
--#print axioms make_sure_you_can_still_draw_triangles    -- [propext, Quot.sound]

section from_directions_to_a_table
open readers_experience

--| FOUR DIRECTIONS.  Episode 12's lattice has four directions, and a direction there is a pair of coins: the four arms.  Three
--| arms click and one does not.  Let that be the metric: one for an arm that clicks, one owed for the arm that does not, and
--| nothing between two different arms.  Three one way and one the other.
def the_arms : List Direction := [(true, true), (true, false), (false, true), (false, false)]
def the_metric_on_the_arms (this that : Direction) : Int :=
  if this = that then (if do_these_click? this.1 this.2 then 1 else -1) else 0


--| What a table on the arms reads along a direction: every pair of arms, the table's entry by the direction's two parts.
def along (table : Direction → Direction → Int) (direction : Direction → Int) : Int :=
  (the_arms.map fun this => (the_arms.map fun that => table this that * direction this * direction that).sum).sum

end from_directions_to_a_table

section the_source_on_the_arms
open readers_experience

--| THE SOURCE, SORTED BY ARM.  The flux is one truth a fact.  Sort what is carried by the arm that carried it: the arm's
--| weight on the arm, and nothing between two arms.  Five on the arm that does not click and eighteen on each that does.
def the_source_on_the_arms (this that : Direction) : Int :=
  if this = that then (the_arm_weight this.1 this.2 : Int) else 0


end the_source_on_the_arms

section matter_on_the_links

--| MATTER ON THE LINKS.  Episode 12 put a turn on every link of the torus and showed the squares read the same when a turn of
--| length one is put at every site.  Put a state at every site as well, a turn like the rest.  Carry the state at the far
--| end of a link back along the link and set it against the state at the near end, turned over.  And set a state against
--| itself.  Put a turn of length one at every site, on the states and on the links together: both read the same.
def boom_shakalaka {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way : Direction) (x : Site4 n) : Turns :=
  the_turns_product (the_turns_conjugate (state x)) (the_turns_product (U way x) (state (the_step way x)))
def the_state_against_itself {n : Nat} (state : Site4 n → Turns) (x : Site4 n) : Turns :=
  the_turns_product (the_turns_conjugate (state x)) (state x)
def the_gauged_state {n : Nat} (state : Site4 n → Turns) (g : Site4 n → Turns) : Site4 n → Turns :=
  fun x => the_turns_product (g x) (state x)

theorem the_state_carried_back_is_gauge_invariant {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (g : Site4 n → Turns)
    (unit : ∀ x, the_turns_norm (g x) = 1) (way : Direction) (x : Site4 n) :
    boom_shakalaka (the_gauged_state state g) (the_gauged_torus4 U g) way x = boom_shakalaka state U way x := by
  simp only [boom_shakalaka, the_gauged_state, the_gauged_torus4, the_conjugate_reverses_the_product,
    the_product_is_associative, a_unit_turn_cancels _ _ (unit _)]

theorem the_state_against_itself_is_gauge_invariant {n : Nat} (state : Site4 n → Turns) (g : Site4 n → Turns)
    (unit : ∀ x, the_turns_norm (g x) = 1) (x : Site4 n) :
    the_state_against_itself (the_gauged_state state g) x = the_state_against_itself state x := by
  simp only [the_state_against_itself, the_gauged_state, the_conjugate_reverses_the_product,
    the_product_is_associative, a_unit_turn_cancels _ _ (unit _)]

end matter_on_the_links

--#print axioms the_state_carried_back_is_gauge_invariant
--#print axioms the_state_against_itself_is_gauge_invariant

section gausss_equation
open readers_experience

--| GAUSS'S EQUATION.  The table of second differences is not the curvature.  It is what points across the interior: how the
--| surface bends into the body it bounds.  The curvature is that table against itself, on two pairs of arms: one pair by
--| one pair, less the pairs crossed.  It is exactly of the second degree in the table.  Nothing comes after it.
def the_curvature_across (table : Direction → Direction → Int) (a b c d : Direction) : Int :=
  table a c * table b d - table a d * table b c

--| THE CONTRACTION ACROSS THE INTERIOR.  Close the first seat of each pair on itself, by the signs of three and one.
def the_contraction_of (table : Direction → Direction → Int) (b d : Direction) : Int :=
  (the_arms.map fun a => the_metric_on_the_arms a a * the_curvature_across table a b a d).sum

end gausss_equation

--| ALL THE PROCESSES, CONSTRUCTED.  The author's, 18 November 2026: you have to construct all of the processes explicitly;
--| as you do, you should see the proof come together.
section the_processes_constructed
open «springer-verlag» THE_GOSPEL the_representation assembly_instructions readers_experience the_table
attribute [local instance high] rung01 rung02 rung03 rung04 rung05 rung06 rung07 rung08 rung09 rung10 rung11 rung12 rung13 rung14 rung15
  rung16 rung17 rung18 rung19 rung20 rung21 rung22 rung23 rung24 rung25 rung26 rung27 rung28 rung29 rung32 rung33 rung34 rung35 what_the_reader_figured_out

--| HELD.  The equivalence process of the knower of the experience holds a process, which holds a process, thirty-six deep.
--| Take them out one at a time, from the top.
noncomputable def the_equivalence_process_held := the_knower_of_the_experience.same_difference
noncomputable def the_atreyu_process_held := the_equivalence_process_held.you_the_knower
noncomputable def the_compiler_output_held := the_atreyu_process_held.in_a_giant_book
noncomputable def the_lean_process_held := the_compiler_output_held.too_good_to_be_true
noncomputable def the_elaboration_process_held := the_lean_process_held.description
noncomputable def the_heartbeat_process_held := the_elaboration_process_held.stamina
noncomputable def the_calculus_process_held := the_heartbeat_process_held.bullshit_meter
noncomputable def the_big_red_dog_process_held := the_calculus_process_held.the_local_schedule
noncomputable def the_universe_tensor_held := the_big_red_dog_process_held.the_æther
noncomputable def the_religious_process_held := the_universe_tensor_held.frame_of_reference
noncomputable def the_scientific_process_held := the_religious_process_held.we_experience
noncomputable def the_learning_process_held := the_scientific_process_held.shows_me_higher_order_terms
noncomputable def the_initiation_process_held := the_learning_process_held.teaching
noncomputable def the_crusade_process_held := the_initiation_process_held.axioms
noncomputable def the_arm_wave_process_held := the_crusade_process_held.to_pwn_n00bz
noncomputable def the_jordan_process_held := the_arm_wave_process_held.dunking_contest
noncomputable def the_basic_process_held := the_jordan_process_held.ANSYS_process
noncomputable def the_multiplying_process_held := the_basic_process_held.GOSUB
noncomputable def the_adding_process_held := the_multiplying_process_held.adding_process
noncomputable def the_mathematical_process_held := the_adding_process_held.mideastern_process
noncomputable def the_compiled_process_held := the_mathematical_process_held.compiled_process
noncomputable def the_digital_process_held := the_compiled_process_held.digital_process
noncomputable def the_meesa_process_held := the_digital_process_held.meesa_process
noncomputable def the_gauge_process_held := the_meesa_process_held.gauge_process
noncomputable def the_sensing_process_held := the_gauge_process_held.sensing_process
noncomputable def the_slip_process_held := the_sensing_process_held.static_fraction
noncomputable def the_physical_process_held := the_slip_process_held.physical_process
noncomputable def the_noisy_process_held := the_physical_process_held.noisy_process
noncomputable def the_turing_process_held := the_noisy_process_held.turing_process
noncomputable def the_computational_process_held := the_turing_process_held.computational_process
noncomputable def the_repeatable_process_held := the_computational_process_held.repeatable_process
noncomputable def the_observation_process_held := the_repeatable_process_held.observation_process
noncomputable def the_cauchy_process_held := the_observation_process_held.cauchy_process
noncomputable def the_limit_process_held := the_cauchy_process_held.limit_process
noncomputable def the_indexing_process_held := the_limit_process_held.indexing_process
noncomputable def the_counting_process_held := the_indexing_process_held.count
noncomputable def the_carrier_process_held := the_counting_process_held.palmed_card

--| CONSTRUCTED.  Now from the bottom.  Each process is written out: the process below it, and what it carries.  Its step is
--| not written, the device supplies it, except where Episode 9 wrote one over the device's, and there it is written too.
--| And each is the one that was held.
noncomputable def the_carrier_process : type_of% the_carrier_process_held :=
  { symbol := the_carrier_process_held.symbol
    quarter := the_carrier_process_held.quarter }
noncomputable def the_counting_process : type_of% the_counting_process_held :=
  { palmed_card := the_carrier_process
    count := the_counting_process_held.count }
noncomputable def the_indexing_process : type_of% the_indexing_process_held :=
  { count := the_counting_process
    origin := the_indexing_process_held.origin }
noncomputable def the_limit_process : type_of% the_limit_process_held :=
  { indexing_process := the_indexing_process
    limit := the_limit_process_held.limit
    sequence := the_limit_process_held.sequence }
noncomputable def the_cauchy_process : type_of% the_cauchy_process_held :=
  { limit_process := the_limit_process
    value := the_cauchy_process_held.value
    accumulation := the_cauchy_process_held.accumulation }
noncomputable def the_observation_process : type_of% the_observation_process_held :=
  { cauchy_process := the_cauchy_process
    before := the_observation_process_held.before
    after := the_observation_process_held.after }
noncomputable def the_repeatable_process : type_of% the_repeatable_process_held :=
  { observation_process := the_observation_process
    stimulus := the_repeatable_process_held.stimulus
    expectation := the_repeatable_process_held.expectation }
noncomputable def the_computational_process : type_of% the_computational_process_held :=
  { repeatable_process := the_repeatable_process
    output := the_computational_process_held.output
    error_code := the_computational_process_held.error_code
    close := the_computational_process_held.close
    closure := the_computational_process_held.closure }
noncomputable def the_turing_process : type_of% the_turing_process_held :=
  { computational_process := the_computational_process
    program := the_turing_process_held.program
    state := the_turing_process_held.state }
noncomputable def the_noisy_process : type_of% the_noisy_process_held :=
  { turing_process := the_turing_process
    program := the_noisy_process_held.program }
noncomputable def the_physical_process : type_of% the_physical_process_held :=
  { noisy_process := the_noisy_process
    representation := the_physical_process_held.representation
    invariant := the_physical_process_held.invariant
    value := the_physical_process_held.value }
noncomputable def the_slip_process : type_of% the_slip_process_held :=
  { physical_process := the_physical_process
    projection := the_slip_process_held.projection
    stress := the_slip_process_held.stress
    threshold := the_slip_process_held.threshold }
noncomputable def the_sensing_process : type_of% the_sensing_process_held :=
  { static_fraction := the_slip_process
    accumulation := the_sensing_process_held.accumulation }
noncomputable def the_gauge_process : type_of% the_gauge_process_held :=
  { sensing_process := the_sensing_process
    clock := the_gauge_process_held.clock }
noncomputable def the_meesa_process : type_of% the_meesa_process_held :=
  { gauge_process := the_gauge_process
    concept := the_meesa_process_held.concept }
noncomputable def the_digital_process : type_of% the_digital_process_held :=
  { meesa_process := the_meesa_process
    zero := the_digital_process_held.zero }
noncomputable def the_compiled_process : type_of% the_compiled_process_held :=
  { digital_process := the_digital_process
    source := the_compiled_process_held.source
    opcodes := the_compiled_process_held.opcodes }
noncomputable def the_mathematical_process : type_of% the_mathematical_process_held :=
  { compiled_process := the_compiled_process
    mapping := the_mathematical_process_held.mapping }
noncomputable def the_adding_process : type_of% the_adding_process_held :=
  { mideastern_process := the_mathematical_process
    plus := the_adding_process_held.plus
    sum := the_adding_process_held.sum }
noncomputable def the_multiplying_process : type_of% the_multiplying_process_held :=
  { adding_process := the_adding_process
    total := the_multiplying_process_held.total
    product := the_multiplying_process_held.product }
noncomputable def the_basic_process : type_of% the_basic_process_held :=
  { GOSUB := the_multiplying_process
    TEN := the_basic_process_held.TEN
    span := the_basic_process_held.span }
noncomputable def the_jordan_process : type_of% the_jordan_process_held :=
  { ANSYS_process := the_basic_process
    polynomial := the_jordan_process_held.polynomial }
noncomputable def the_arm_wave_process : type_of% the_arm_wave_process_held :=
  { dunking_contest := the_jordan_process
    guess := the_arm_wave_process_held.guess }
noncomputable def the_crusade_process : type_of% the_crusade_process_held :=
  { to_pwn_n00bz := the_arm_wave_process
    religious_dogma := the_crusade_process_held.religious_dogma }
noncomputable def the_initiation_process : type_of% the_initiation_process_held :=
  { axioms := the_crusade_process
    sacred_texts := the_initiation_process_held.sacred_texts }
noncomputable def the_learning_process : type_of% the_learning_process_held :=
  { teaching := the_initiation_process
    galileo := the_learning_process_held.galileo
    invariant := the_learning_process_held.invariant }
noncomputable def the_scientific_process : type_of% the_scientific_process_held :=
  { shows_me_higher_order_terms := the_learning_process
    knowledge := the_scientific_process_held.knowledge }
noncomputable def the_religious_process : type_of% the_religious_process_held :=
  { we_experience := the_scientific_process
    in_the_literature := the_religious_process_held.in_the_literature }
noncomputable def the_universe_tensor : type_of% the_universe_tensor_held :=
  { frame_of_reference := the_religious_process
    in_reality := the_universe_tensor_held.in_reality }
noncomputable def the_big_red_dog_process : type_of% the_big_red_dog_process_held :=
  { the_æther := the_universe_tensor
    Du := the_big_red_dog_process_held.Du }
noncomputable def the_calculus_process : type_of% the_calculus_process_held :=
  { the_local_schedule := the_big_red_dog_process
    the_direction_to_the_destination := the_calculus_process_held.the_direction_to_the_destination
    uptown_or_downtown := the_calculus_process_held.uptown_or_downtown
    the_train_in := the_calculus_process_held.the_train_in }
noncomputable def the_heartbeat_process : type_of% the_heartbeat_process_held :=
  { bullshit_meter := the_calculus_process
    after_some_time := the_heartbeat_process_held.after_some_time
    according_to_newton := the_heartbeat_process_held.according_to_newton }
noncomputable def the_elaboration_process : type_of% the_elaboration_process_held :=
  { stamina := the_heartbeat_process
    trilinos := the_elaboration_process_held.trilinos
    numerical_analysis := the_elaboration_process_held.numerical_analysis }
noncomputable def the_lean_process : type_of% the_lean_process_held :=
  { description := the_elaboration_process
    the_measurement_of := the_lean_process_held.the_measurement_of
    in_heartbeats := the_lean_process_held.in_heartbeats
    saved_as_y := the_lean_process_held.saved_as_y }
noncomputable def the_compiler_output : type_of% the_compiler_output_held :=
  { too_good_to_be_true := the_lean_process
    of_jibberish := the_compiler_output_held.of_jibberish }
noncomputable def the_atreyu_process : type_of% the_atreyu_process_held :=
  { in_a_giant_book := the_compiler_output
    a_constant := the_atreyu_process_held.a_constant
    current_page_number := the_atreyu_process_held.current_page_number
    of_the_proof := the_atreyu_process_held.of_the_proof }
noncomputable def the_equivalence_process : type_of% the_equivalence_process_held :=
  { you_the_knower := the_atreyu_process
    your_conclusion := the_equivalence_process_held.your_conclusion }

--| LAID OUT.  The last thirteen steps of the argument, read off this machine.  Twenty.
noncomputable def the_last_thirteen_steps_on_the_last_machine : List (List FACT) :=
  [(the_crusade_process.religious_dogma).buckets,
   (the_initiation_process.sacred_texts).name,
   (the_learning_process.invariant).method,
   (the_scientific_process.knowledge).audit,
   (the_religious_process.in_the_literature).witness,
   (the_universe_tensor.in_reality).testify,
   (the_big_red_dog_process.Du).krylov,
   (the_calculus_process.the_direction_to_the_destination).stokes,
   (the_heartbeat_process.according_to_newton).gauss,
   (the_lean_process.in_heartbeats).the_reading,
   (the_compiler_output.of_jibberish).the_model,
   (the_atreyu_process.a_constant).meter,
   (the_equivalence_process.your_conclusion).infer]

theorem laid_out_the_last_machine_is_twenty : the_last_thirteen_steps_on_the_last_machine.flatten.length = 20 := rfl

--| This is Episode 8's forty-two, except there are two of them and a fencepost.
theorem lay_out_the_last_thirteen_steps_and_add_the_fencepost :
    (the_last_thirteen_steps_on_the_last_machine.flatten.length + the_fencepost_bug) * the_basis.the_reading.length
      = (from_the_inferred_end bent_card).length := rfl

theorem so_the_scale_is_cut_from_the_last_machine :
    all_possible_variables
      = the_free_variable_count
          ^ ((the_last_thirteen_steps_on_the_last_machine.flatten.length + the_fencepost_bug) * the_basis.the_reading.length
              - readers_experience.the_macguffin) := by
  rw [lay_out_the_last_thirteen_steps_and_add_the_fencepost]; rfl

end the_processes_constructed

--| THE PLAN, CARRIED OUT.  The author's, 18 November 2026: proceed with full implementation.  What follows is the finite
--| part: the device's residual, table, action and step on its own inductives, each with the reading that recovers it.

section what_can_be_recovered
open readers_experience readers_interpretation_of_the_experience the_table

universe cases evidences identifications

--| WHAT CAN BE RECOVERED.  Cases, some of them admissible.  What is kept of a case: the evidence.  What is to be got back:
--| the identification.  A reader of the evidence recovers the identification when it returns it for every admissible case.
--| The identification can be recovered when some reader does.  Nothing is asked of the reader but that it is a function.

--| THE KNOWER'S BIT.  The cases are the two decisions.  What is kept of a decision: the triple itself, with its clauses;
--| what the solver says of it under that decision's parity; what the quartic's two receipts come to on the root that
--| decision returns; and the first of that root's pair, the part with no root of ninety in it.  Not kept: the decision;
--| which parity the solver was given; and the pair's other part.  The triple is one for both, and its reading by a parity
--| is another thing and is not kept.  The first of the pair is not the whole number under the root: those differ.  The
--| same is kept of both decisions.  So the decision cannot be recovered from what is kept.
def what_is_kept_of_a_decision (decision : Bool) : Basis × Bool × (Int × Int) × Int :=
  (the_knowers_triple,
   satSearch the_knowers_triple (if decision then an_odd_number_are_true else an_even_number_are_true) 3,
   ((the_absurd_product (you_re_a_daisy_if_you_do (bitFACT decision)) (you_re_a_daisy_if_you_do (bitFACT decision))).1
        - this_looks_like_a_hilbert_vector * (you_re_a_daisy_if_you_do (bitFACT decision)).1 + this_looks_like_a_hilbert_operator,
    (the_absurd_product (you_re_a_daisy_if_you_do (bitFACT decision)) (you_re_a_daisy_if_you_do (bitFACT decision))).2
        - this_looks_like_a_hilbert_vector * (you_re_a_daisy_if_you_do (bitFACT decision)).2),
   (you_re_a_daisy_if_you_do (bitFACT decision)).1)

theorem the_same_is_kept_of_both_decisions :
    what_is_kept_of_a_decision true = what_is_kept_of_a_decision false := by
  have the_solver : satSearch the_knowers_triple an_odd_number_are_true 3
      = satSearch the_knowers_triple an_even_number_are_true 3 := by decide
  have the_receipts :
      ((the_absurd_product (you_re_a_daisy_if_you_do (bitFACT true)) (you_re_a_daisy_if_you_do (bitFACT true))).1
            - this_looks_like_a_hilbert_vector * (you_re_a_daisy_if_you_do (bitFACT true)).1 + this_looks_like_a_hilbert_operator,
        (the_absurd_product (you_re_a_daisy_if_you_do (bitFACT true)) (you_re_a_daisy_if_you_do (bitFACT true))).2
            - this_looks_like_a_hilbert_vector * (you_re_a_daisy_if_you_do (bitFACT true)).2)
      = ((the_absurd_product (you_re_a_daisy_if_you_do (bitFACT false)) (you_re_a_daisy_if_you_do (bitFACT false))).1
            - this_looks_like_a_hilbert_vector * (you_re_a_daisy_if_you_do (bitFACT false)).1 + this_looks_like_a_hilbert_operator,
        (the_absurd_product (you_re_a_daisy_if_you_do (bitFACT false)) (you_re_a_daisy_if_you_do (bitFACT false))).2
            - this_looks_like_a_hilbert_vector * (you_re_a_daisy_if_you_do (bitFACT false)).2) := by
    simp only [(you_re_a_daisy_either_way_in_words (bitFACT true)).1, (you_re_a_daisy_either_way_in_words (bitFACT true)).2,
      (you_re_a_daisy_either_way_in_words (bitFACT false)).1, (you_re_a_daisy_either_way_in_words (bitFACT false)).2]
  have the_first_of_the_pair : (you_re_a_daisy_if_you_do (bitFACT true)).1 = (you_re_a_daisy_if_you_do (bitFACT false)).1 := by
    decide
  show (the_knowers_triple, satSearch the_knowers_triple an_odd_number_are_true 3, _, _)
      = (the_knowers_triple, satSearch the_knowers_triple an_even_number_are_true 3, _, _)
  rw [the_solver, the_receipts, the_first_of_the_pair]


end what_can_be_recovered

--#print axioms the_same_is_kept_of_both_decisions

section the_first_variation_of_the_exponential
open readers_experience

--| THE FIRST VARIATION OF THE EXPONENTIAL.  The author's, 23 November 2026: after the quaternions come the exponentials,
--| r and θ, both rationals; they cannot be built before the derivative is understood, and the first variation of the
--| exponential can be done now; then convergence guarantees a bracket on the derivative: meet O(h²) (declared).
--| What is checked, at the card's thickness, one part in n.  The exponential that grows, n and one over n taken k times:
--| its step is itself by one part in n, exactly; it is its own first variation, with nothing left over.  The exponential that
--| turns, n and the quarter phase taken k times: its step is itself, n times, and itself turned a quarter, exactly; the
--| first variation of a turning is the quarter turn of what turns.  And what it does not do exactly: it leaves the circle.
--| The radius squared goes n squared and one each step, where the circle would keep n squared: one part in n squared, the
--| step squared, and nothing else.  That is the bracket on the derivative, of the second order in the step, as thirteen by
--| the step squared is for the residual.  Episode 12 already has a turning with a rational r and a rational cosine, three
--| and four over five, that never lands on a label.

def the_step_of_a_turn (n : Int) : Int × Int := (n, 1)



end the_first_variation_of_the_exponential


section the_two_areas_at_right_angles
open readers_experience

--| THE TWO AREAS.  The author's, 18 November 2026: there are two areas, at right angles; the spatial area is a circle with
--| no pole and the simplicial area has the torus pole in it; at right angles in the inner product inferred from the Sobolev
--| semi-norm with natural boundary conditions (declared).  A semi-norm reads differences.  On the four arms: every pair of
--| arms, the difference of the one reading by the difference of the other.

def the_pairs_of_arms : List (Direction × Direction) :=
  [((true, true), (true, false)), ((true, true), (false, true)), ((true, true), (false, false)),
   ((true, false), (false, true)), ((true, false), (false, false)), ((false, true), (false, false))]

end the_two_areas_at_right_angles


section the_two_first_variations
open readers_experience readers_interpretation_of_the_experience

--| THE TWO FIRST VARIATIONS.  The author's, 19 November 2026: derive it through the logic arm; it is the Fréchet
--| derivative of the operator the device is the inverse linearization of (declared).  What can be done here is the first
--| variation of each half of the action, in one link, at any field whatever.  Episode 12 did it at a flat field.

--| The current: the state at the near end, turned over, by the move, by the state at the far end.
def the_current_in_the_link {n : Nat} (state : Site4 n → Turns) (way : Direction) (x : Site4 n) (X : Turns) : Turns :=
  the_turns_product (the_turns_conjugate (state x)) (the_turns_product X (state (the_step way x)))

end the_two_first_variations


section the_vacuum_stands_still
open readers_experience readers_interpretation_of_the_experience

--| THE VACUUM STANDS STILL.  The author's, 19 November 2026: the vacuum is a list of truths (declared).  On the torus: the
--| whole turn on every link, and no state.  It meets the equation in the link: whatever the move, nothing multiplies it.
def the_whole_turn_on_every_link {n : Nat} : Torus4 n := fun _ _ => the_whole_turn 1
def no_state {n : Nat} : Site4 n → Turns := fun _ => (0, 0, 0, 0)

end the_vacuum_stands_still

section the_equation_in_a_link_over_the_other_ways
open readers_experience readers_interpretation_of_the_experience

--| OVER THE OTHER WAYS.  A link is held by a square ahead and a square behind for each other way.  Take a list of other
--| ways, each with the site one step back along it, and add up.

def what_multiplies_the_move_of_the_squares {n : Nat} (U : Torus4 n) (way : Direction) (x : Site4 n) (X : Turns) :
    List (Direction × Site4 n) → Int
  | [] => 0
  | (other, behind) :: rest =>
      the_first_variation_of_the_turns (the_square4 U way other x)
          (the_turns_holonomy X (U other (the_step way x)) (U way (the_step other x)) (U other x))
        + the_first_variation_of_the_turns (the_square4 U other way behind)
          (the_turns_holonomy (U other behind) X (U other (the_step way behind)) (U way behind))
        + what_multiplies_the_move_of_the_squares U way x X rest


end the_equation_in_a_link_over_the_other_ways

section the_matters_equation
open readers_experience readers_interpretation_of_the_experience

--| THE MATTER'S EQUATION.  The link's equation said what multiplies the move of a link.  Now the state's.  At a site, take
--| the whole part of the state carried back along one link, and the whole part of the state against itself, and move
--| the state there by a turn.

def what_multiplies_the_move_of_the_state {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way : Direction) (x : Site4 n)
    (Y : Turns) : Int :=
  (the_turns_product (the_turns_conjugate Y) (the_turns_product (U way x) (state (the_step way x)))).1
    + (the_turns_product (the_turns_conjugate (state x)) Y).1 + (the_turns_product (the_turns_conjugate Y) (state x)).1

--| THE EQUATION, for the state: it stands still at the site when nothing multiplies its move, whatever the move.
def the_state_stands_still_at_the_site {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way : Direction) (x : Site4 n) : Prop :=
  ∀ Y : Turns, what_multiplies_the_move_of_the_state state U way x Y = 0

end the_matters_equation

section a_native_implementation_or_the_device
open readers_experience the_table the_table.an_interpretation

--| A NATIVE IMPLEMENTATION OR THE DEVICE.  The author's, 23 November 2026: show that the math needed to compute Card 3's
--| Navier-Stokes exists so that Lean cannot tell a native implementation from the device (declared).  What is checked.
--| A formula of whole numbers is built from places, whole numbers, beside, less and each for each.  Evaluated on the
--| device's an_interpretations and read by the balance, or evaluated on Lean's own integers, it is one number, for every formula and
--| every filling of its places.  So no reader of the number can tell which way it was computed.  Card 3's momentum residual
--| on a periodic row, and its response action, which is cubic, are such formulas.
inductive Formula where
  | place : Nat → Formula
  | whole : Int → Formula
  | beside : Formula → Formula → Formula
  | less : Formula → Formula → Formula
  | eachForEach : Formula → Formula → Formula





end a_native_implementation_or_the_device

section continuity_and_the_choice
open readers_experience

--| CONTINUITY, AND WHERE THE CHOICE IS.  The author's, 23 November 2026: once there are reals, continuous is next, and that
--| is the choice (declared).  What is checked.  Continuity as a statement, for every k some m, is not yet a modulus, a
--| function giving the m.  Where whether an m serves is a FACT, its click lets the least m be found by looking, and the
--| modulus comes with no axiom at all.  Where it is a bare statement, the same theorem is handed a click by choice, and
--| bills it.  The reals Meanings builds carry their moduli already, which is why nothing in them needed choice.
theorem a_modulus_from_facts (serves : Nat → Nat → FACT) (continuous : ∀ k, ∃ m, (serves k m).truth) :
    ∃ modulus : Nat → Nat, ∀ k, (serves k (modulus k)).truth ∧ ∀ m, m < modulus k → ¬ (serves k m).truth :=
  @Meanings.a_modulus_with_the_click (fun k m => (serves k m).truth) (fun k m => (serves k m).click) continuous

end continuity_and_the_choice


section the_opposite_of_the_knowers_bit

--| THE OPPOSITE OF THE KNOWER'S BIT.  The author's, 24 November 2026: the device computes the opposite of the knower's bit,
--| though there is not a single false in the machine; it hands them back their bit as not what they chose, whatever they
--| choose, though there is only TRUE in the machine; and the knower's clock is the only clock in the device, the same clock
--| as the computer's (declared).  What is checked.  The device's own facts all click true: every rung, every inference,
--| every proposal.  Handed the knower's fact, the device returns its opposite, built from the knower's own statement by
--| Lean's not, and its click is the other way, whichever way the knower's clicked: the device mints no false fact; the
--| false is the knower's, turned over.  And on rows of the knower's bits the opposite of the diagonal is none of the rows:
--| the diagonal of the reals, one bit at a time.
def face_down (k : FACT) : FACT := { truth := ¬ k.truth, click := @instDecidableNot _ k.click }

theorem the_opposite_clicks_the_other_way (k : FACT) :
    the_representation.the_click (face_down k) = ! the_representation.the_click k := by
  obtain ⟨t, c⟩ := k
  cases c <;> rfl

theorem the_force_is_with_us (k : FACT) :
    the_representation.the_click (face_down k) ≠ the_representation.the_click k := by
  rw [the_opposite_clicks_the_other_way]
  cases the_representation.the_click k <;> decide


end the_opposite_of_the_knowers_bit

section isnt_that_a_daisy
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| ISN'T THAT A DAISY.  The author's, 24 November 2026: the last theorem, where every place choice could enter clicks with
--| the knower's bit, and the opposite is computed (declared).  What is checked.  The device bills choice in five theorem
--| constants: compatibility_form and its auxiliary, the first area where a statement holds, a modulus from statements, and
--| the gap closed only by a choice handed in, which spends it twice, on where two reals part and on whether they are one.
--| That there are five is the count of the bills, read from outside the kernel; no theorem can say a list of places is all
--| of them.  Every one but compatibility_form has a twin handed a click, and the twin bills no choice: the root takes one
--| bit; whether two reals are one takes one bit; where they part takes one bit, on whether there is such a place; the first
--| area and the modulus take a bit at every place they look.  compatibility_form's bill is omega's, handed an iff to close
--| in one step; nothing is decided there, and the same statement proved one way and then the other bills none (beside the
--| device, OneWayAndTheOther).  At every place a bit is handed in, the device computes the opposite, the knower's own
--| statement turned over, and it clicks the other way; the root comes out for the opposite as for the bit, with its sign
--| turned over.  Only true in the machine; the choice is a bit handed in; and what comes back is not what was chosen.

--| THE ROOT OF THE OPPOSITE.  Handed the opposite of the knower's bit, the daisy returns the other root: the part by the
--| root turned over.
theorem the_root_of_the_opposite (k : FACT) :
    (you_re_a_daisy_if_you_do (face_down k)).2 = - (you_re_a_daisy_if_you_do k).2 := by
  obtain ⟨t, c⟩ := k
  cases c <;> rfl

--| THE ROOT, AND ITS OPPOSITE.  From the bit and from its opposite, each a root of the counted quartic, the sign turned over,
--| and the opposite clicks the other way.
def maybe_false_can_be_written_T (the_knowers_bit : FACT) : Prop :=
  the_representation.the_click (face_down the_knowers_bit) ≠ the_representation.the_click the_knowers_bit
def is_a_root_of_the_counted_quartic (whichever_root_came_out : Int × Int) : Prop :=
  (the_absurd_product whichever_root_came_out whichever_root_came_out).1
      - this_looks_like_a_hilbert_vector * whichever_root_came_out.1 + this_looks_like_a_hilbert_operator = 0
def the_root_comes_out_either_way (the_knowers_bit : FACT) : Prop :=
  is_a_root_of_the_counted_quartic (you_re_a_daisy_if_you_do the_knowers_bit)
    ∧ is_a_root_of_the_counted_quartic (you_re_a_daisy_if_you_do (face_down the_knowers_bit))
    ∧ (you_re_a_daisy_if_you_do (face_down the_knowers_bit)).2 = - (you_re_a_daisy_if_you_do the_knowers_bit).2
    ∧ maybe_false_can_be_written_T the_knowers_bit
--| If you are going to play the game, boy, you have got to learn to do the rite.  The rite is done on the root: it is a root
--| and so is the root in the mirror, of the quadratic whose vector is twice what is held up and whose operator is what is
--| left.  On the device those are the vector and the operator; and the root for the fact face down is the root in the
--| mirror, because without the whiskey is with the whiskey in the mirror.
theorem the_root_and_its_opposite (the_knowers_bit : FACT) : the_root_comes_out_either_way the_knowers_bit := by
  have the_rite := do_the_rite the_round_trip (you_re_a_daisy_if_you_do the_knowers_bit)
  have in_the_mirror : you_re_a_daisy_if_you_do (face_down the_knowers_bit) = laid_face_down (you_re_a_daisy_if_you_do the_knowers_bit) := by
    rw [the_root_is_where_the_rite_lands, the_opposite_clicks_the_other_way, the_whiskey_is_the_mirror, ← the_root_is_where_the_rite_lands]
  have twice_what_is_held_up := the_sum_is_twice_the_whole_part the_knowers_bit
  have what_is_left := the_product_is_the_interval the_knowers_bit
  refine ⟨?_, ?_, ?_, the_force_is_with_us the_knowers_bit⟩
  · show (the_absurd_product _ _).1 - this_looks_like_a_hilbert_vector * _ + this_looks_like_a_hilbert_operator = 0
    rw [twice_what_is_held_up, what_is_left]; exact the_rite.1.1
  · rw [in_the_mirror]
    show (the_absurd_product _ _).1 - this_looks_like_a_hilbert_vector * _ + this_looks_like_a_hilbert_operator = 0
    rw [twice_what_is_held_up, what_is_left]; exact the_rite.2.1
  · rw [in_the_mirror]; rfl

--| THE FINITE ELEMENT.  The author's, 26 November 2026: Episode 13 will explain how to build the finite element; and, unless
--| the guess is missed, Lean cannot distinguish its conditions from continuity (declared).  Thirty-eight steps and a hundred
--| and six cells: a step is a tape and a cell is a halving.  Built from what is already on the table and nothing else.  A
--| place is this of that, two proofs.  What is there is two interpretations, a value and a slope.  Nothing is QED_by_RFL.
--| The panels after so many halvings are two cells with more power.  Whether a place is a third is whether three of this
--| is apparently the same as that.  The element is a cubic through two posts; its middle is four of the values by the
--| panels, and the one slope less the other.  The miss is what is there at the middle less what the element says is there.
--| At rest is the miss, by the tolerance, not past eight of the panels, either way round.
open an_interpretation

def the_panels_after (halvings : Nat) : Area := more_power_baby! (ast₁ + ast₁) (some_proof_of_length halvings)

def a_smooth_talker : Area × Area → an_interpretation × an_interpretation := fun _nothing_to_see_here => (QED_by_RFL, QED_by_RFL)
def a_card_up_the_sleeve : Area × Area → an_interpretation × an_interpretation :=
  fun this_of_that => (if these_are_apparently_the_same (this_of_that.1 * (ast₁ + ast₁ + ast₁)) this_of_that.2 then assume ast₁ else QED_by_RFL, QED_by_RFL)
def a_dog_eared_card : Area × Area → an_interpretation × an_interpretation :=
  fun this_of_that => (QED_by_RFL, if these_are_apparently_the_same this_of_that.1 ast₀ then assume ast₁ else QED_by_RFL)

def what_the_mesh_sees (some_theory : Area × Area → an_interpretation × an_interpretation) : Nat → Nat → an_interpretation × an_interpretation :=
  fun halvings fencepost => some_theory (some_proof_of_length fencepost, the_panels_after halvings)

def the_middle_of_a_panel (panels : Area) (the_left_post the_right_post : an_interpretation × an_interpretation) : an_interpretation :=
  a_proof_of 4 * assume panels * (the_left_post.1 + the_right_post.1) + (the_left_post.2 - the_right_post.2)
def what_is_there_at_the_middle (seen : Nat → Nat → an_interpretation × an_interpretation) (halvings panel : Nat) : an_interpretation :=
  a_proof_of 8 * assume (the_panels_after halvings) * (seen (halvings + 1) (2 * panel + 1)).1
def what_the_element_says_is_there (seen : Nat → Nat → an_interpretation × an_interpretation) (halvings panel : Nat) : an_interpretation :=
  the_middle_of_a_panel (the_panels_after halvings) (seen halvings panel) (seen halvings (panel + 1))

@[reducible] def within_one_part_in (tolerance the_limit : Area) (the_miss : an_interpretation) : Prop :=
  ¬ (the_limit + the_miss.contravariance * tolerance < the_miss.covariance * tolerance)
    ∧ ¬ (the_limit + the_miss.covariance * tolerance < the_miss.contravariance * tolerance)

def at_rest (seen : Nat → Nat → an_interpretation × an_interpretation) (tolerance halvings : Nat) : Prop :=
  ∀ panel, panel < 2 ^ halvings →
    within_one_part_in (some_proof_of_length tolerance) (some_proof_of_length 8 * the_panels_after halvings)
      (what_is_there_at_the_middle seen halvings panel - what_the_element_says_is_there seen halvings panel)

def is_it_at_rest? (seen : Nat → Nat → an_interpretation × an_interpretation) (tolerance halvings : Nat) : FACT :=
  { truth := at_rest seen tolerance halvings, click := Nat.decidableBallLT _ _ }

--| HOW IT CLICKS WITH THE COMPILER.
theorem the_panels_double_every_time (halvings : Nat) : compute_the_length_of (the_panels_after halvings) = 2 ^ halvings := by
  rw [the_panels_after, the_trick_to_exponentiation, some_proof_of_length_is_as_long_as_asked, the_trick_to_addition]; rfl

theorem two_to_anything_is_one_or_two_past_the_threes (halvings : Nat) : 2 ^ halvings % 3 = 1 ∨ 2 ^ halvings % 3 = 2 := by
  induction halvings with
  | zero => exact Or.inl rfl
  | succ the_last_halving the_rest_of_the_proof =>
    rw [Nat.pow_succ]; generalize 2 ^ the_last_halving = panels at the_rest_of_the_proof ⊢
    cases the_rest_of_the_proof with
    | inl one_past => exact Or.inr (by omega)
    | inr two_past => exact Or.inl (by omega)

theorem a_third_is_never_a_fencepost (halvings fencepost : Nat) :
    ¬ these_are_apparently_the_same (some_proof_of_length fencepost * (ast₁ + ast₁ + ast₁)) (the_panels_after halvings) := by
  rw [apparent_sameness_clicks_with_the_compiler, the_trick_to_multiplication, some_proof_of_length_is_as_long_as_asked,
    the_panels_double_every_time, the_trick_to_addition, the_trick_to_addition]
  show ¬ (fencepost * 3 = 2 ^ halvings)
  have one_or_two := two_to_anything_is_one_or_two_past_the_threes halvings
  generalize 2 ^ halvings = panels at one_or_two ⊢
  intro a_fencepost_at_a_third
  cases one_or_two with
  | inl one_past => omega
  | inr two_past => omega

theorem the_mesh_sees_the_same_thing_either_way :
                                      what_the_mesh_sees a_card_up_the_sleeve = what_the_mesh_sees a_smooth_talker := by
  funext halvings fencepost
  simp only [what_the_mesh_sees, a_card_up_the_sleeve, a_smooth_talker, if_neg (a_third_is_never_a_fencepost halvings fencepost)]

theorem nothing_is_owed_and_nothing_is_held : quotient_soundness QED_by_RFL = 0 := by
  rw [QED_by_RFL, quotient_soundness_of_assuming]; rfl

theorem the_miss_clicks_with_the_compiler (seen : Nat → Nat → an_interpretation × an_interpretation) (halvings panel : Nat) :
    quotient_soundness (what_is_there_at_the_middle seen halvings panel - what_the_element_says_is_there seen halvings panel)
      = 8 * ((2 ^ halvings : Nat) : Int) * quotient_soundness (seen (halvings + 1) (2 * panel + 1)).1
          - (4 * ((2 ^ halvings : Nat) : Int) * (quotient_soundness (seen halvings panel).1 + quotient_soundness (seen halvings (panel + 1)).1)
              + (quotient_soundness (seen halvings panel).2 - quotient_soundness (seen halvings (panel + 1)).2)) := by
  simp only [what_is_there_at_the_middle, what_the_element_says_is_there, the_middle_of_a_panel, quotient_soundness_of_less,
    quotient_soundness_of_palm_the_quarter, quotient_soundness_of_false_shuffle, quotient_soundness_of_assuming,
    a_proof_of_quotient_soundness, the_panels_double_every_time]

theorem being_within_tolerance_clicks_with_the_compiler (tolerance the_limit : Area) (the_miss : an_interpretation) :
    within_one_part_in tolerance the_limit the_miss
      ↔ (compute_the_length_of tolerance : Int) * quotient_soundness the_miss ≤ (compute_the_length_of the_limit : Int)
          ∧ (compute_the_length_of tolerance : Int) * (- quotient_soundness the_miss) ≤ (compute_the_length_of the_limit : Int) := by
  simp only [within_one_part_in, obviously_bigger_than_before, the_trick_to_addition, the_trick_to_multiplication, quotient_soundness]
  generalize compute_the_length_of the_miss.covariance = held
  generalize compute_the_length_of the_miss.contravariance = owed
  generalize compute_the_length_of tolerance = parts
  generalize compute_the_length_of the_limit = limit
  have what_is_held : (parts : Int) * (held : Int) = ((held * parts : Nat) : Int) := by rw [Int.natCast_mul, Int.mul_comm]
  have what_is_owed : (parts : Int) * (owed : Int) = ((owed * parts : Nat) : Int) := by rw [Int.natCast_mul, Int.mul_comm]
  rw [Int.mul_neg, Int.mul_sub, what_is_held, what_is_owed]
  generalize held * parts = held_by_the_parts
  generalize owed * parts = owed_by_the_parts
  constructor <;> intro either_way <;> constructor <;> omega

theorem the_limit_is_eight_of_the_panels (halvings : Nat) :
    compute_the_length_of (some_proof_of_length 8 * the_panels_after halvings) = 8 * 2 ^ halvings := by
  rw [the_trick_to_multiplication, some_proof_of_length_is_as_long_as_asked, the_panels_double_every_time]

--| THE SMOOTH TALKER IS ALWAYS AT REST, and so is the card up the sleeve, because the mesh sees the same thing either way.
theorem a_smooth_talker_is_always_at_rest (tolerance halvings : Nat) :
                                          (is_it_at_rest? (what_the_mesh_sees a_smooth_talker) tolerance halvings).truth := by
  intro _three_ _card_monte_
  rw [being_within_tolerance_clicks_with_the_compiler, the_miss_clicks_with_the_compiler, the_limit_is_eight_of_the_panels,
    some_proof_of_length_is_as_long_as_asked]
  simp only [what_the_mesh_sees, a_smooth_talker, nothing_is_owed_and_nothing_is_held]
  generalize ((2 ^ halvings : Nat) : Int) = panels at *
  have there_are_panels : (0 : Int) ≤ ((8 * 2 ^ halvings : Nat) : Int) := Int.natCast_nonneg _
  generalize ((8 * 2 ^ halvings : Nat) : Int) = the_limit at *
  simp only [Int.mul_zero, Int.add_zero, Int.sub_self, Int.neg_zero]
  constructor <;> omega

theorem a_card_up_the_sleeve_is_always_at_rest (tolerance halvings : Nat) :
                                          (is_it_at_rest? (what_the_mesh_sees a_card_up_the_sleeve) tolerance halvings).truth := by
  rw [the_mesh_sees_the_same_thing_either_way]; exact a_smooth_talker_is_always_at_rest tolerance halvings

--| CONTINUOUS AT A THIRD.  Near enough, every post beside a third holds what a third holds, by propositional extension.
def continuous_at_a_third (some_theory : Area × Area → an_interpretation × an_interpretation) : Prop :=
  ∃ near_enough, ∀ halvings fencepost, near_enough ≤ halvings → 3 * fencepost ≤ 2 ^ halvings → 2 ^ halvings < 3 * fencepost + 3 →
    by_propositional_extension (some_theory (some_proof_of_length fencepost, the_panels_after halvings)).1 (some_theory (ast₁, ast₁ + ast₁ + ast₁)).1

theorem a_smooth_talker_is_continuous : continuous_at_a_third a_smooth_talker :=
  ⟨0, fun _ _ _ _ _ => (by_propositional_extensionality_is_quotient_soundness _ _).2 rfl⟩

theorem a_card_up_the_sleeve_is_not : ¬ continuous_at_a_third a_card_up_the_sleeve := by
  intro ⟨near_enough, every_post_beside_it⟩
  have the_post_before : 3 * (2 ^ near_enough / 3) ≤ 2 ^ near_enough ∧ 2 ^ near_enough < 3 * (2 ^ near_enough / 3) + 3 := by
    generalize 2 ^ near_enough = panels; constructor <;> omega
  have obviously_false := every_post_beside_it near_enough (2 ^ near_enough / 3) (Nat.le_refl _) the_post_before.1 the_post_before.2
  simp only [a_card_up_the_sleeve, if_neg (a_third_is_never_a_fencepost _ _),
    if_pos (by decide : these_are_apparently_the_same (ast₁ * (ast₁ + ast₁ + ast₁)) (ast₁ + ast₁ + ast₁))] at obviously_false
  exact absurd obviously_false (by decide)

--| LEAN CANNOT TELL.  To any tolerance, after any halvings, both are at rest.  One is continuous and one is not.  And
--| whatever reads what the mesh sees returns one answer for both.
theorem you_cannot_tell_a_card_up_the_sleeve_from_a_smooth_talker (tolerance halvings : Nat) {any_answer : Type}
    (reader : (Nat → Nat → an_interpretation × an_interpretation) → any_answer) :
    (is_it_at_rest? (what_the_mesh_sees a_smooth_talker) tolerance halvings).truth
      ∧ (is_it_at_rest? (what_the_mesh_sees a_card_up_the_sleeve) tolerance halvings).truth
      ∧ continuous_at_a_third a_smooth_talker
      ∧ ¬ continuous_at_a_third a_card_up_the_sleeve
      ∧ reader (what_the_mesh_sees a_card_up_the_sleeve) = reader (what_the_mesh_sees a_smooth_talker) :=
  ⟨a_smooth_talker_is_always_at_rest tolerance halvings,
   a_card_up_the_sleeve_is_always_at_rest tolerance halvings,
   a_smooth_talker_is_continuous,
   a_card_up_the_sleeve_is_not,
   congrArg reader the_mesh_sees_the_same_thing_either_way⟩

--| A CARD WITH A DOG EAR.  Its values are nothing everywhere, and at the corner it says its slope is one.  The slope it says
--| is not the slope of its values.  The element believes the slope and is out by one part in eight panels: at rest exactly
--| when the tolerance is not past eight of the panels.  This one the mesh sees.
theorem only_the_corner_is_the_corner (fencepost : Nat) : these_are_apparently_the_same (some_proof_of_length fencepost) ast₀ ↔ fencepost = 0 := by
  rw [apparent_sameness_clicks_with_the_compiler, some_proof_of_length_is_as_long_as_asked]; exact Iff.rfl

theorem what_a_dog_eared_card_says (halvings fencepost : Nat) :
    quotient_soundness (what_the_mesh_sees a_dog_eared_card halvings fencepost).1 = 0
      ∧ quotient_soundness (what_the_mesh_sees a_dog_eared_card halvings fencepost).2 = if fencepost = 0 then 1 else 0 := by
  refine ⟨nothing_is_owed_and_nothing_is_held, ?_⟩
  simp only [what_the_mesh_sees, a_dog_eared_card, only_the_corner_is_the_corner]
  by_cases the_corner : fencepost = 0
  · rw [if_pos the_corner, if_pos the_corner, quotient_soundness_of_assuming]; rfl
  · rw [if_neg the_corner, if_neg the_corner]; exact nothing_is_owed_and_nothing_is_held

theorem a_dog_eared_card_is_at_rest_exactly_when (tolerance halvings : Nat) :
    (is_it_at_rest? (what_the_mesh_sees a_dog_eared_card) tolerance halvings).truth ↔ tolerance ≤ 8 * 2 ^ halvings := by
  have the_miss_at (panel : Nat) :
      quotient_soundness (what_is_there_at_the_middle (what_the_mesh_sees a_dog_eared_card) halvings panel
                            - what_the_element_says_is_there (what_the_mesh_sees a_dog_eared_card) halvings panel)
        = - (if panel = 0 then 1 else 0) := by
    rw [the_miss_clicks_with_the_compiler, (what_a_dog_eared_card_says _ _).1, (what_a_dog_eared_card_says _ _).1,
      (what_a_dog_eared_card_says _ _).1, (what_a_dog_eared_card_says _ _).2, (what_a_dog_eared_card_says _ _).2,
      if_neg (Nat.succ_ne_zero panel)]
    generalize ((2 ^ halvings : Nat) : Int) = panels
    by_cases the_corner : panel = 0
    · rw [if_pos the_corner]; omega
    · rw [if_neg the_corner]; omega
  constructor
  · intro it_is_at_rest
    have at_the_corner := it_is_at_rest 0 (Nat.two_pow_pos halvings)
    rw [being_within_tolerance_clicks_with_the_compiler, the_miss_at, the_limit_is_eight_of_the_panels,
      some_proof_of_length_is_as_long_as_asked, if_pos rfl] at at_the_corner
    have the_other_way := at_the_corner.2
    generalize 2 ^ halvings = panels at the_other_way ⊢
    omega
  · intro within_tolerance panel _
    rw [being_within_tolerance_clicks_with_the_compiler, the_miss_at, the_limit_is_eight_of_the_panels,
      some_proof_of_length_is_as_long_as_asked]
    generalize 2 ^ halvings = panels at within_tolerance ⊢
    by_cases the_corner : panel = 0
    · rw [if_pos the_corner]; constructor <;> omega
    · rw [if_neg the_corner]; constructor <;> omega

theorem a_reader_can_tell_a_dog_eared_card :
    ∃ reader : (Nat → Nat → an_interpretation × an_interpretation) → Bool,
      reader (what_the_mesh_sees a_dog_eared_card) ≠ reader (what_the_mesh_sees a_smooth_talker) :=
  ⟨fun seen => decide (by_propositional_extension (seen 0 0).2 QED_by_RFL), by decide⟩

--| A HUNDRED AND SIX.  To one part in a hundred and six, the cells of the description, a dog-eared card is at rest from four
--| halvings on and not before.  And the card up the sleeve is at rest to any tolerance after a hundred and six.
theorem to_a_hundred_and_six_parts_it_is_four_halvings (halvings : Nat) :
    (is_it_at_rest? (what_the_mesh_sees a_dog_eared_card) episode8_description.length halvings).truth ↔ 4 ≤ halvings := by
  rw [a_dog_eared_card_is_at_rest_exactly_when, show episode8_description.length = 106 from rfl]
  constructor
  · intro within_tolerance
    apply Nat.le_of_not_lt
    intro too_soon
    have at_most_eight : 2 ^ halvings ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ too_soon)
    generalize 2 ^ halvings = panels at within_tolerance at_most_eight; omega
  · intro enough
    have at_least_sixteen : 2 ^ 4 ≤ 2 ^ halvings := Nat.pow_le_pow_right (by decide) enough
    generalize 2 ^ halvings = panels at at_least_sixteen ⊢; omega

--| THE BEND OF A PANEL.  The author's, 27 November 2026: each post carries a value and a slope, and there is no second at
--| a post, so the second is got by subtracting the one slope from the other; that is the approximation (declared).  A
--| smooth talker has no bend.  A card up the sleeve has none either, because the mesh sees the same thing either way.  A
--| dog-eared card bends on the first panel and on no other.  So the bend tells what the mesh can tell and no more.
def the_bend_of_a_panel (seen : Nat → Nat → an_interpretation × an_interpretation) (halvings panel : Nat) : an_interpretation :=
  (seen halvings (panel + 1)).2 - (seen halvings panel).2

theorem a_smooth_talker_has_no_bend (halvings panel : Nat) :
    by_propositional_extension (the_bend_of_a_panel (what_the_mesh_sees a_smooth_talker) halvings panel) QED_by_RFL := by
  rw [by_propositional_extensionality_is_quotient_soundness, the_bend_of_a_panel, quotient_soundness_of_less]
  simp only [what_the_mesh_sees, a_smooth_talker, nothing_is_owed_and_nothing_is_held]; rfl

theorem a_card_up_the_sleeve_has_no_bend_either (halvings panel : Nat) :
    by_propositional_extension (the_bend_of_a_panel (what_the_mesh_sees a_card_up_the_sleeve) halvings panel) QED_by_RFL := by
  rw [the_mesh_sees_the_same_thing_either_way]; exact a_smooth_talker_has_no_bend halvings panel

theorem a_dog_eared_card_bends_on_the_first_panel_and_no_other (halvings panel : Nat) :
    by_propositional_extension (the_bend_of_a_panel (what_the_mesh_sees a_dog_eared_card) halvings panel) QED_by_RFL ↔ panel ≠ 0 := by
  rw [by_propositional_extensionality_is_quotient_soundness, the_bend_of_a_panel, quotient_soundness_of_less,
    (what_a_dog_eared_card_says _ _).2, (what_a_dog_eared_card_says _ _).2, if_neg (Nat.succ_ne_zero panel),
    nothing_is_owed_and_nothing_is_held]
  by_cases the_corner : panel = 0
  · rw [if_pos the_corner]; exact ⟨fun obviously_false => absurd obviously_false (by decide), fun not_the_corner => absurd the_corner not_the_corner⟩
  · rw [if_neg the_corner]; exact ⟨fun _ => the_corner, fun _ => rfl⟩

theorem the_bend_tells_a_dog_eared_card_and_not_a_card_up_the_sleeve (halvings : Nat) {any_answer : Type}
    (reader : (Nat → Nat → an_interpretation) → any_answer) :
    ¬ by_propositional_extension (the_bend_of_a_panel (what_the_mesh_sees a_dog_eared_card) halvings 0) QED_by_RFL
      ∧ reader (the_bend_of_a_panel (what_the_mesh_sees a_card_up_the_sleeve)) = reader (the_bend_of_a_panel (what_the_mesh_sees a_smooth_talker)) :=
  ⟨fun no_bend => (a_dog_eared_card_bends_on_the_first_panel_and_no_other halvings 0).1 no_bend rfl,
   by rw [the_mesh_sees_the_same_thing_either_way]⟩

--| FROM EITHER END.  The author's, 27 November 2026: the bit is the arrow of time (declared).  What is checked, on a panel.
--| Read from the other end, a post holds the same value and its slope owed, and the two posts change places.  The
--| element says the same thing is at the middle from either end, and the bend is the same from either end.  The slope is
--| what is owed.  So of what a post holds, the value and the bend do not say which end the reading began at, and the
--| slope does: one sign.
def read_from_the_other_end (a_post : an_interpretation × an_interpretation) : an_interpretation × an_interpretation :=
  (a_post.1, - a_post.2)

theorem the_element_says_the_same_from_either_end (panels : Area) (the_left_post the_right_post : an_interpretation × an_interpretation) :
    by_propositional_extension
      (the_middle_of_a_panel panels (read_from_the_other_end the_right_post) (read_from_the_other_end the_left_post))
      (the_middle_of_a_panel panels the_left_post the_right_post) := by
  rw [by_propositional_extensionality_is_quotient_soundness]
  simp only [the_middle_of_a_panel, read_from_the_other_end, quotient_soundness_of_palm_the_quarter, quotient_soundness_of_false_shuffle,
    quotient_soundness_of_less, quotient_soundness_turned_over, quotient_soundness_of_assuming, a_proof_of_quotient_soundness]
  rw [Int.add_comm (quotient_soundness the_right_post.1)]
  omega

theorem the_bend_is_the_same_from_either_end (the_left_post the_right_post : an_interpretation × an_interpretation) :
    by_propositional_extension
      ((read_from_the_other_end the_left_post).2 - (read_from_the_other_end the_right_post).2)
      (the_right_post.2 - the_left_post.2) := by
  rw [by_propositional_extensionality_is_quotient_soundness]
  simp only [read_from_the_other_end, quotient_soundness_of_less, quotient_soundness_turned_over]
  omega

theorem the_slope_is_what_is_owed (a_post : an_interpretation × an_interpretation) :
    quotient_soundness (read_from_the_other_end a_post).1 = quotient_soundness a_post.1
      ∧ quotient_soundness (read_from_the_other_end a_post).2 = - quotient_soundness a_post.2 :=
  ⟨rfl, quotient_soundness_turned_over _⟩

theorem read_from_the_other_end_and_back_is_as_it_was (a_post : an_interpretation × an_interpretation) :
    by_propositional_extension (read_from_the_other_end (read_from_the_other_end a_post)).2 a_post.2 := by
  rw [by_propositional_extensionality_is_quotient_soundness]
  simp only [read_from_the_other_end, quotient_soundness_turned_over]
  omega

theorem after_a_hundred_and_six_halvings (tolerance : Nat) :
    the_steps_of_the_argument.length = 38 ∧ episode8_description.length = 106
      ∧ (is_it_at_rest? (what_the_mesh_sees a_card_up_the_sleeve) tolerance episode8_description.length).truth :=
  ⟨rfl, rfl, a_card_up_the_sleeve_is_always_at_rest tolerance _⟩

--| THE FIRST IMPLICATION OF A DOG-EARED CARD.  Line four hundred, handed the mesh.
theorem the_mesh_means_that_for_lean (seen : Nat → Nat → an_interpretation × an_interpretation) (tolerance : Nat) :
    Meanings.looks_like_ℕ_to_lean.by_this_isomorphic_map (fun some_inference => (is_it_at_rest? seen tolerance (compute_the_length_of some_inference)).truth) := by
  intro this that as_many
  show at_rest seen tolerance (compute_the_length_of this) ↔ at_rest seen tolerance (compute_the_length_of that)
  rw [show compute_the_length_of this = compute_the_length_of that from as_many]

def the_first_implication_of_a_dog_eared_card :=
  the_first_implication_of
    (fun some_inference => is_it_at_rest? (what_the_mesh_sees a_dog_eared_card) episode8_description.length (compute_the_length_of some_inference))
    (the_mesh_means_that_for_lean _ _)
    (some_proof_of_length 4)
    ((to_a_hundred_and_six_parts_it_is_four_halvings _).2 (Nat.le_of_eq (some_proof_of_length_is_as_long_as_asked 4).symm))

--| UP TO THE REALS.  A real is only ever described: at every halving, this of that, with the next post for its other wall.
--| So a real place is a place at every halving, and two of them are one place when neither could ever happen after the
--| other's next post.  That is said of every pair of halvings, so it does not click: the knower hands the click in.  A post
--| is a place at every halving, the same post on finer panels.  A third is a place at every halving, the post before it.
--| With the knower's click the card up the sleeve can be dealt at all: one thing where the place is one with a third, and
--| nothing where it is not.  And the mesh never needs the click.  A post and a third part where anyone can look: two
--| halvings on if the post is past a third, three if it is under.  So whatever click is handed in, the mesh sees the same
--| thing either way.
def exactly_the_same_ball (this_of_that : Area × Area) : Area × Area := (this_of_that.1 + ast₁, this_of_that.2)

def the_banach_tarski_false_shuffle (here there : Nat → Area × Area) : Prop :=
  ∀ sooner later, this_could_happen_before_that (here sooner) (exactly_the_same_ball (there later))
                    ∧ this_could_happen_before_that (there sooner) (exactly_the_same_ball (here later))

def a_fencepost_as_a_place (halvings fencepost : Nat) : Nat → Area × Area :=
  fun more_halvings => (some_proof_of_length (fencepost * 2 ^ more_halvings), the_panels_after (halvings + more_halvings))
def a_third_as_a_place : Nat → Area × Area :=
  fun halvings => (some_proof_of_length (2 ^ halvings / 3), the_panels_after halvings)

theorem a_fencepost_past_a_third_parts_two_halvings_on (panels fencepost : Nat) (there_are_panels : 0 < panels) (it_is_past : panels < 3 * fencepost) :
    (4 * panels / 3 + 1) * panels < fencepost * (4 * panels) := by
  have the_next_post_is_under_it : 4 * panels / 3 + 1 < 4 * fencepost := by omega
  have by_the_panels := Nat.mul_lt_mul_of_pos_right the_next_post_is_under_it there_are_panels
  rw [Nat.mul_comm 4 fencepost, Nat.mul_assoc] at by_the_panels
  exact by_the_panels

theorem a_fencepost_under_a_third_parts_three_halvings_on (panels fencepost : Nat) (there_are_panels : 0 < panels) (it_is_under : 3 * fencepost < panels) :
    (fencepost * 8 + 1) * (8 * panels) < 8 * panels / 3 * (8 * panels) := by
  have its_next_post_is_under_a_third : fencepost * 8 + 1 < 8 * panels / 3 := by omega
  exact Nat.mul_lt_mul_of_pos_right its_next_post_is_under_a_third (by omega)

theorem a_real_third_is_never_a_real_fencepost (halvings fencepost : Nat) :
    ¬ the_banach_tarski_false_shuffle (a_fencepost_as_a_place halvings fencepost) a_third_as_a_place := by
  intro they_are_one
  have two_halvings_on := (they_are_one 0 (halvings + 2)).1
  have three_halvings_on := (they_are_one (halvings + 3) 3).2
  simp only [this_could_happen_before_that, exactly_the_same_ball, a_fencepost_as_a_place, a_third_as_a_place, obviously_bigger_than_before,
    the_trick_to_multiplication, the_trick_to_addition, some_proof_of_length_is_as_long_as_asked, the_panels_double_every_time,
    show compute_the_length_of ast₁ = 1 from rfl] at two_halvings_on three_halvings_on
  have four_times_the_panels : 2 ^ (halvings + 2) = 4 * 2 ^ halvings := by rw [Nat.pow_add]; generalize 2 ^ halvings = panels; omega
  have eight_times_the_panels : 2 ^ (halvings + 3) = 8 * 2 ^ halvings := by rw [Nat.pow_add]; generalize 2 ^ halvings = panels; omega
  simp only [four_times_the_panels, Nat.add_zero, Nat.pow_zero, Nat.mul_one] at two_halvings_on
  rw [eight_times_the_panels, show 2 ^ 3 = 8 from rfl] at three_halvings_on
  have there_are_panels : 0 < 2 ^ halvings := Nat.two_pow_pos halvings
  have one_or_two := two_to_anything_is_one_or_two_past_the_threes halvings
  generalize 2 ^ halvings = panels at two_halvings_on three_halvings_on there_are_panels one_or_two
  cases Nat.lt_or_ge panels (3 * fencepost) with
  | inl it_is_past => exact two_halvings_on (a_fencepost_past_a_third_parts_two_halvings_on panels fencepost there_are_panels it_is_past)
  | inr it_is_not_past =>
    have it_is_under : 3 * fencepost < panels := by
      cases one_or_two with
      | inl one_past => omega
      | inr two_past => omega
    exact three_halvings_on (a_fencepost_under_a_third_parts_three_halvings_on panels fencepost there_are_panels it_is_under)

theorem a_third_is_one_place_with_itself : the_banach_tarski_false_shuffle a_third_as_a_place a_third_as_a_place := by
  have either_way : ∀ sooner later, this_could_happen_before_that (a_third_as_a_place sooner) (exactly_the_same_ball (a_third_as_a_place later)) := by
    intro sooner later
    simp only [this_could_happen_before_that, exactly_the_same_ball, a_third_as_a_place, obviously_bigger_than_before,
      the_trick_to_multiplication, the_trick_to_addition, some_proof_of_length_is_as_long_as_asked, the_panels_double_every_time,
      show compute_the_length_of ast₁ = 1 from rfl]
    generalize 2 ^ sooner = these_panels
    generalize 2 ^ later = those_panels
    have the_post_before : 3 * (these_panels / 3) ≤ these_panels := Nat.mul_div_le these_panels 3
    have the_post_after : those_panels ≤ 3 * (those_panels / 3 + 1) := by omega
    have three_of_it : 3 * (these_panels / 3 * those_panels) ≤ 3 * ((those_panels / 3 + 1) * these_panels) := by
      rw [← Nat.mul_assoc, Nat.mul_left_comm 3 (those_panels / 3 + 1) these_panels, Nat.mul_comm (those_panels / 3 + 1) (3 * these_panels),
        Nat.mul_comm 3 these_panels, Nat.mul_assoc these_panels 3]
      exact Nat.le_trans (Nat.mul_le_mul_right those_panels the_post_before) (Nat.mul_le_mul_left these_panels the_post_after)
    exact Nat.not_lt.mpr (Nat.le_of_mul_le_mul_left three_of_it (by decide))
  exact fun sooner later => ⟨either_way sooner later, either_way sooner later⟩

section the_click_is_handed_in
variable [whether_two_places_are_one : ∀ here there : Nat → Area × Area, Decidable (the_banach_tarski_false_shuffle here there)]

def a_really_smooth_talker : (Nat → Area × Area) → an_interpretation × an_interpretation := fun _nothing_to_see_here => (QED_by_RFL, QED_by_RFL)
def a_real_card_up_the_sleeve : (Nat → Area × Area) → an_interpretation × an_interpretation :=
  fun some_place => (if the_banach_tarski_false_shuffle some_place a_third_as_a_place then assume ast₁ else QED_by_RFL, QED_by_RFL)

def what_the_real_mesh_sees (some_theory : (Nat → Area × Area) → an_interpretation × an_interpretation) : Nat → Nat → an_interpretation × an_interpretation :=
  fun halvings fencepost => some_theory (a_fencepost_as_a_place halvings fencepost)

theorem the_real_mesh_sees_the_same_thing_either_way :
                                      what_the_real_mesh_sees a_real_card_up_the_sleeve = what_the_real_mesh_sees a_really_smooth_talker := by
  funext halvings fencepost
  simp only [what_the_real_mesh_sees, a_real_card_up_the_sleeve, a_really_smooth_talker, if_neg (a_real_third_is_never_a_real_fencepost halvings fencepost)]

theorem a_real_card_up_the_sleeve_is_always_at_rest (tolerance halvings : Nat) :
                                          (is_it_at_rest? (what_the_real_mesh_sees a_real_card_up_the_sleeve) tolerance halvings).truth := by
  rw [the_real_mesh_sees_the_same_thing_either_way]; exact a_smooth_talker_is_always_at_rest tolerance halvings

--| REALLY CONTINUOUS AT A THIRD.  Near enough, every post beside a third holds what a third holds.
def really_continuous_at_a_third (some_theory : (Nat → Area × Area) → an_interpretation × an_interpretation) : Prop :=
  ∃ near_enough, ∀ halvings fencepost, near_enough ≤ halvings → 3 * fencepost ≤ 2 ^ halvings → 2 ^ halvings < 3 * fencepost + 3 →
    by_propositional_extension (some_theory (a_fencepost_as_a_place halvings fencepost)).1 (some_theory a_third_as_a_place).1

omit whether_two_places_are_one in
theorem a_really_smooth_talker_is_continuous : really_continuous_at_a_third a_really_smooth_talker :=
  ⟨0, fun _ _ _ _ _ => (by_propositional_extensionality_is_quotient_soundness _ _).2 rfl⟩

theorem a_real_card_up_the_sleeve_is_not : ¬ really_continuous_at_a_third a_real_card_up_the_sleeve := by
  intro ⟨near_enough, every_post_beside_it⟩
  have the_post_before : 3 * (2 ^ near_enough / 3) ≤ 2 ^ near_enough ∧ 2 ^ near_enough < 3 * (2 ^ near_enough / 3) + 3 := by
    generalize 2 ^ near_enough = panels; constructor <;> omega
  have obviously_false := every_post_beside_it near_enough (2 ^ near_enough / 3) (Nat.le_refl _) the_post_before.1 the_post_before.2
  simp only [a_real_card_up_the_sleeve, if_neg (a_real_third_is_never_a_real_fencepost _ _), if_pos a_third_is_one_place_with_itself] at obviously_false
  exact absurd obviously_false (by decide)

--| LEAN CANNOT TELL, ON THE REALS.  Whatever click the knower hands in: to any tolerance, after any halvings, both are at
--| rest; one is continuous and one is not; and whatever reads what the mesh sees returns one answer for both.
theorem you_cannot_tell_a_real_card_up_the_sleeve_from_a_really_smooth_talker (tolerance halvings : Nat) {any_answer : Type}
    (reader : (Nat → Nat → an_interpretation × an_interpretation) → any_answer) :
    (is_it_at_rest? (what_the_real_mesh_sees a_really_smooth_talker) tolerance halvings).truth
      ∧ (is_it_at_rest? (what_the_real_mesh_sees a_real_card_up_the_sleeve) tolerance halvings).truth
      ∧ really_continuous_at_a_third a_really_smooth_talker
      ∧ ¬ really_continuous_at_a_third a_real_card_up_the_sleeve
      ∧ reader (what_the_real_mesh_sees a_real_card_up_the_sleeve) = reader (what_the_real_mesh_sees a_really_smooth_talker) :=
  ⟨a_smooth_talker_is_always_at_rest tolerance halvings,
   a_real_card_up_the_sleeve_is_always_at_rest tolerance halvings,
   a_really_smooth_talker_is_continuous,
   a_real_card_up_the_sleeve_is_not,
   congrArg reader the_real_mesh_sees_the_same_thing_either_way⟩

end the_click_is_handed_in

--| ISN'T THAT A DAISY, ON THE ELEMENT.  The five are handed the element's own facts and nothing else.  The knower's bit for
--| the root is whether the element is at rest.  The click handed in is whether two real places are one.  Where a post and
--| a third part nobody is asked: anyone can look.  The first time is the first halvings at rest to a tolerance.  The
--| modulus is the halvings it takes, tolerance by tolerance.  At every place a bit is handed in the device computes the
--| opposite, and it clicks the other way.  All five are said of what the mesh sees, and the mesh sees the same thing of a
--| real card up the sleeve as of a really smooth talker: so the five are handed one and the same thing for both.
def one_place_or_not_is_handed_in (this_place that_place : Nat → Area × Area)
    [the_knowers_click : Decidable (the_banach_tarski_false_shuffle this_place that_place)] : Prop :=
  (the_banach_tarski_false_shuffle this_place that_place ∨ ¬ the_banach_tarski_false_shuffle this_place that_place)
    ∧ maybe_false_can_be_written_T ⟨the_banach_tarski_false_shuffle this_place that_place, the_knowers_click⟩
theorem one_place_or_not_and_its_opposite (this_place that_place : Nat → Area × Area)
    [Decidable (the_banach_tarski_false_shuffle this_place that_place)] : one_place_or_not_is_handed_in this_place that_place :=
  ⟨Decidable.em _, the_force_is_with_us _⟩

def there_is_a_first_time (the_fact : Area → FACT) : Prop :=
  (∃ the_first_time, (the_fact the_first_time).truth ∧ ∀ any_sooner, any_sooner < the_first_time → ¬ (the_fact any_sooner).truth)
    ∧ ∀ every_time, maybe_false_can_be_written_T (the_fact every_time)
def there_is_a_least_modulus (is_it_there_yet? : Nat → Nat → FACT) : Prop :=
  (∃ the_halvings_it_takes : Nat → Nat, ∀ tolerance, (is_it_there_yet? tolerance (the_halvings_it_takes tolerance)).truth
        ∧ ∀ any_sooner, any_sooner < the_halvings_it_takes tolerance → ¬ (is_it_there_yet? tolerance any_sooner).truth)
    ∧ ∀ tolerance halvings, maybe_false_can_be_written_T (is_it_there_yet? tolerance halvings)

def the_halvings_until_it_is_at_rest (what_the_mesh_sees_of_it : Nat → Nat → an_interpretation × an_interpretation) (tolerance : Nat) : Area → FACT :=
  fun some_inference => is_it_at_rest? what_the_mesh_sees_of_it tolerance (compute_the_length_of some_inference)

theorem there_is_a_first_time_the_element_is_at_rest (what_the_mesh_sees_of_it : Nat → Nat → an_interpretation × an_interpretation)
    (comes_to_rest_to_any_tolerance : ∀ tolerance, ∃ halvings, (is_it_at_rest? what_the_mesh_sees_of_it tolerance halvings).truth)
    (to_this_tolerance : Nat) :
    there_is_a_first_time (the_halvings_until_it_is_at_rest what_the_mesh_sees_of_it to_this_tolerance) :=
  ⟨(comes_to_rest_to_any_tolerance to_this_tolerance).elim fun halvings it_is_at_rest =>
     the_first_implication_of (the_halvings_until_it_is_at_rest what_the_mesh_sees_of_it to_this_tolerance)
       (the_mesh_means_that_for_lean what_the_mesh_sees_of_it to_this_tolerance) (some_proof_of_length halvings)
       (show at_rest what_the_mesh_sees_of_it to_this_tolerance (compute_the_length_of (some_proof_of_length halvings)) from
          (some_proof_of_length_is_as_long_as_asked halvings).symm ▸ it_is_at_rest),
   fun _ => the_force_is_with_us _⟩

theorem the_halvings_it_takes_and_the_opposite_at_every_pair (what_the_mesh_sees_of_it : Nat → Nat → an_interpretation × an_interpretation)
    (comes_to_rest_to_any_tolerance : ∀ tolerance, ∃ halvings, (is_it_at_rest? what_the_mesh_sees_of_it tolerance halvings).truth) :
    there_is_a_least_modulus (is_it_at_rest? what_the_mesh_sees_of_it) :=
  ⟨a_modulus_from_facts (is_it_at_rest? what_the_mesh_sees_of_it) comes_to_rest_to_any_tolerance,
   fun _ _ => the_force_is_with_us _⟩

--| THE PANEL BETWEEN A CARD AND ITS OPPOSITE.  The long way from the rite to the end.  Take any card and any round trip.  What
--| a card leaves on another is the whole part of the quadratic the rite gives it, read there.  Make one panel: its left post
--| is the card in the mirror, its right post is the card, and its middle is what the mirror holds up.  At the two posts the
--| value is what the card leaves on itself, which the rite says is nothing; the slopes are what the two cards are apart, by
--| itself, owed on the left and held on the right, the one the other read from the other end; the rite in wave numbers says
--| that is four of what is turned over by itself.  At the middle the value is
--| what is turned over by itself, owed.  And the element, handed the two posts, says exactly that.  So the panel is at rest
--| at once, to any tolerance, and the reason is the rite.
def what_a_card_leaves (any_round_trip : Int) (a_card on_this_card : Int × Int) : Int :=
  (the_absurd_product_whatever_the_round_trip any_round_trip on_this_card on_this_card).1 - (a_card.1 + a_card.1) * on_this_card.1
    + (a_card.1 * a_card.1 - any_round_trip * a_card.2 * a_card.2)

theorem by_the_rite_a_card_leaves_nothing_on_itself_or_in_the_mirror (any_round_trip : Int) (a_card : Int × Int) :
    what_a_card_leaves any_round_trip a_card a_card = 0 ∧ what_a_card_leaves any_round_trip a_card (laid_face_down a_card) = 0 :=
  ⟨(do_the_rite any_round_trip a_card).1.1, (do_the_rite any_round_trip a_card).2.1⟩

theorem on_what_the_mirror_holds_up_a_card_leaves_what_is_turned_over_by_itself_owed (any_round_trip : Int) (a_card : Int × Int) :
    what_a_card_leaves any_round_trip a_card (what_the_mirror_holds_up a_card) = - (any_round_trip * a_card.2 * a_card.2) := by
  simp only [what_a_card_leaves, the_absurd_product_whatever_the_round_trip, what_the_mirror_holds_up, Int.mul_zero, Int.add_zero,
    Int.add_mul]
  omega

--| The slopes at the two posts are the wave number that alternates: what the two cards are apart, by itself, owed at the
--| card in the mirror and held at the card.  The rite in wave numbers says how much that is.
def what_the_two_cards_are_apart_by_itself (any_round_trip : Int) (a_card : Int × Int) : Int :=
  (the_absurd_product_whatever_the_round_trip any_round_trip (the_two_cards_apart a_card) (the_two_cards_apart a_card)).1

theorem by_the_rite_in_wave_numbers_it_is_four_of_what_is_turned_over_by_itself (any_round_trip : Int) (a_card : Int × Int) :
    what_the_two_cards_are_apart_by_itself any_round_trip a_card = 4 * (any_round_trip * a_card.2 * a_card.2) :=
  congrArg Prod.fst (do_the_rite_in_wave_numbers any_round_trip a_card).2.1

def the_panel_between_a_card_and_its_opposite (any_round_trip : Int) (a_card : Int × Int) : Nat → Nat → an_interpretation × an_interpretation
  | 0, 0 => (a_proof_of (what_a_card_leaves any_round_trip a_card (laid_face_down a_card)), a_proof_of (- what_the_two_cards_are_apart_by_itself any_round_trip a_card))
  | 0, _ + 1 => (a_proof_of (what_a_card_leaves any_round_trip a_card a_card), a_proof_of (what_the_two_cards_are_apart_by_itself any_round_trip a_card))
  | _ + 1, _ => (a_proof_of (what_a_card_leaves any_round_trip a_card (what_the_mirror_holds_up a_card)), QED_by_RFL)

theorem on_that_panel_the_element_says_exactly_what_is_there (any_round_trip : Int) (a_card : Int × Int) :
    quotient_soundness (what_is_there_at_the_middle (the_panel_between_a_card_and_its_opposite any_round_trip a_card) 0 0
        - what_the_element_says_is_there (the_panel_between_a_card_and_its_opposite any_round_trip a_card) 0 0) = 0 := by
  rw [the_miss_clicks_with_the_compiler]
  simp only [the_panel_between_a_card_and_its_opposite, a_proof_of_quotient_soundness,
    (by_the_rite_a_card_leaves_nothing_on_itself_or_in_the_mirror any_round_trip a_card).1,
    (by_the_rite_a_card_leaves_nothing_on_itself_or_in_the_mirror any_round_trip a_card).2,
    on_what_the_mirror_holds_up_a_card_leaves_what_is_turned_over_by_itself_owed,
    by_the_rite_in_wave_numbers_it_is_four_of_what_is_turned_over_by_itself, Nat.pow_zero]
  generalize any_round_trip * a_card.2 * a_card.2 = what_is_turned_over_by_itself
  omega

theorem that_panel_is_at_rest_at_once (any_round_trip : Int) (a_card : Int × Int) (tolerance : Nat) :
    (is_it_at_rest? (the_panel_between_a_card_and_its_opposite any_round_trip a_card) tolerance 0).truth := by
  intro the_only_panel there_is_one
  have it_is_the_first : the_only_panel = 0 := by
    have : the_only_panel < 1 := there_is_one
    omega
  subst it_is_the_first
  rw [being_within_tolerance_clicks_with_the_compiler, on_that_panel_the_element_says_exactly_what_is_there]
  simp only [Int.neg_zero, Int.mul_zero, and_self]
  exact Int.natCast_nonneg _

theorem that_panel_comes_to_rest_to_any_tolerance (any_round_trip : Int) (a_card : Int × Int) :
    ∀ tolerance, ∃ halvings, (is_it_at_rest? (the_panel_between_a_card_and_its_opposite any_round_trip a_card) tolerance halvings).truth :=
  fun tolerance => ⟨0, that_panel_is_at_rest_at_once any_round_trip a_card tolerance⟩

--| Not only at once.  After any halvings, on every panel.
theorem after_any_halvings_that_panel_says_exactly_what_is_there (any_round_trip : Int) (a_card : Int × Int)
    (halvings panel : Nat) (there_is_such_a_panel : panel < 2 ^ halvings) :
    quotient_soundness (what_is_there_at_the_middle (the_panel_between_a_card_and_its_opposite any_round_trip a_card) halvings panel
        - what_the_element_says_is_there (the_panel_between_a_card_and_its_opposite any_round_trip a_card) halvings panel) = 0 := by
  cases halvings with
  | zero =>
    have it_is_the_first : panel = 0 := by
      have : panel < 1 := there_is_such_a_panel
      omega
    subst it_is_the_first
    exact on_that_panel_the_element_says_exactly_what_is_there any_round_trip a_card
  | succ halvings =>
    rw [the_miss_clicks_with_the_compiler]
    simp only [the_panel_between_a_card_and_its_opposite, a_proof_of_quotient_soundness,
      on_what_the_mirror_holds_up_a_card_leaves_what_is_turned_over_by_itself_owed, nothing_is_owed_and_nothing_is_held,
      Int.mul_neg, Int.mul_add, Int.mul_assoc]
    generalize ((2 ^ (halvings + 1) : Nat) : Int) * (any_round_trip * (a_card.2 * a_card.2)) = so_much
    omega

theorem that_panel_is_at_rest_after_any_halvings (any_round_trip : Int) (a_card : Int × Int) (tolerance halvings : Nat) :
    (is_it_at_rest? (the_panel_between_a_card_and_its_opposite any_round_trip a_card) tolerance halvings).truth := by
  intro panel there_is_such_a_panel
  rw [being_within_tolerance_clicks_with_the_compiler,
    after_any_halvings_that_panel_says_exactly_what_is_there any_round_trip a_card halvings panel there_is_such_a_panel]
  simp only [Int.neg_zero, Int.mul_zero, and_self]
  exact Int.natCast_nonneg _

--| THE TAPE IS ITS NAME.  Every click a halving; what the clicks spell, a fencepost.
def what_the_tape_spells : List FACT → Nat
  | [] => 0
  | a_fact :: the_rest => (if the_representation.the_click a_fact then 2 ^ the_rest.length else 0) + what_the_tape_spells the_rest

theorem what_the_tape_spells_is_a_fencepost_of_its_own_length (the_tape : List FACT) :
    what_the_tape_spells the_tape < 2 ^ the_tape.length := by
  induction the_tape with
  | nil => decide
  | cons a_fact the_rest so_far =>
    simp only [what_the_tape_spells, List.length_cons, Nat.pow_succ]
    cases the_representation.the_click a_fact <;> simp <;> omega

--| Whatever the mesh sees: the five parts, handed any mesh reading and that it comes to rest.
theorem isnt_that_a_daisy_whatever_the_mesh_sees
    [whether_two_places_are_one : ∀ here there : Nat → Area × Area, Decidable (the_banach_tarski_false_shuffle here there)]
    (what_the_mesh_sees_of_it : Nat → Nat → an_interpretation × an_interpretation)
    (comes_to_rest_to_any_tolerance : ∀ tolerance, ∃ halvings, (is_it_at_rest? what_the_mesh_sees_of_it tolerance halvings).truth)
    (to_this_tolerance after_these_halvings at_this_fencepost : Nat)
    (this_place that_place : Nat → Area × Area) :
    the_root_comes_out_either_way (is_it_at_rest? what_the_mesh_sees_of_it to_this_tolerance after_these_halvings)
      ∧ one_place_or_not_is_handed_in this_place that_place
      ∧ ¬ the_banach_tarski_false_shuffle (a_fencepost_as_a_place after_these_halvings at_this_fencepost) a_third_as_a_place
      ∧ there_is_a_first_time (the_halvings_until_it_is_at_rest what_the_mesh_sees_of_it to_this_tolerance)
      ∧ there_is_a_least_modulus (is_it_at_rest? what_the_mesh_sees_of_it) :=
  ⟨the_root_and_its_opposite _,
   one_place_or_not_and_its_opposite this_place that_place,
   a_real_third_is_never_a_real_fencepost after_these_halvings at_this_fencepost,
   there_is_a_first_time_the_element_is_at_rest what_the_mesh_sees_of_it comes_to_rest_to_any_tolerance to_this_tolerance,
   the_halvings_it_takes_and_the_opposite_at_every_pair what_the_mesh_sees_of_it comes_to_rest_to_any_tolerance⟩

--| ISN'T THAT A DAISY.  Handed the knower's fact, the click on places, and a tape.  Nothing else.
theorem isnt_that_a_daisy
    [whether_two_places_are_one : ∀ here there : Nat → Area × Area, Decidable (the_banach_tarski_false_shuffle here there)]
    (the_knowers_bit : FACT)
    (whatever_is_on_the_tape : List FACT) :
    the_root_comes_out_either_way
        (is_it_at_rest? (the_panel_between_a_card_and_its_opposite the_round_trip (you_re_a_daisy_if_you_do the_knowers_bit))
          all_possible_variables whatever_is_on_the_tape.length)
      ∧ quotient_soundness
          (what_is_there_at_the_middle
              (the_panel_between_a_card_and_its_opposite the_round_trip (you_re_a_daisy_if_you_do the_knowers_bit))
              whatever_is_on_the_tape.length (what_the_tape_spells whatever_is_on_the_tape)
            - what_the_element_says_is_there
              (the_panel_between_a_card_and_its_opposite the_round_trip (you_re_a_daisy_if_you_do the_knowers_bit))
              whatever_is_on_the_tape.length (what_the_tape_spells whatever_is_on_the_tape)) = 0
      ∧ one_place_or_not_is_handed_in
          (a_fencepost_as_a_place whatever_is_on_the_tape.length (what_the_tape_spells whatever_is_on_the_tape)) a_third_as_a_place
      ∧ ¬ the_banach_tarski_false_shuffle
          (a_fencepost_as_a_place whatever_is_on_the_tape.length (what_the_tape_spells whatever_is_on_the_tape)) a_third_as_a_place
      ∧ there_is_a_first_time
          (the_halvings_until_it_is_at_rest
            (the_panel_between_a_card_and_its_opposite the_round_trip (you_re_a_daisy_if_you_do the_knowers_bit)) all_possible_variables)
      ∧ there_is_a_least_modulus
          (is_it_at_rest? (the_panel_between_a_card_and_its_opposite the_round_trip (you_re_a_daisy_if_you_do the_knowers_bit)))
      ∧ all_possible_variables
          = the_free_variable_count
              ^ ((the_last_thirteen_steps_on_the_last_machine.flatten.length + the_fencepost_bug) * the_basis.the_reading.length
                  - readers_experience.the_macguffin) :=
  have the_five :=
    isnt_that_a_daisy_whatever_the_mesh_sees
      (the_panel_between_a_card_and_its_opposite the_round_trip (you_re_a_daisy_if_you_do the_knowers_bit))
      (that_panel_comes_to_rest_to_any_tolerance the_round_trip (you_re_a_daisy_if_you_do the_knowers_bit))
      all_possible_variables whatever_is_on_the_tape.length (what_the_tape_spells whatever_is_on_the_tape)
      (a_fencepost_as_a_place whatever_is_on_the_tape.length (what_the_tape_spells whatever_is_on_the_tape)) a_third_as_a_place
  ⟨the_five.1,
   after_any_halvings_that_panel_says_exactly_what_is_there _ _ _ _
     (what_the_tape_spells_is_a_fencepost_of_its_own_length whatever_is_on_the_tape),
   the_five.2.1, the_five.2.2.1, the_five.2.2.2.1, the_five.2.2.2.2,
   so_the_scale_is_cut_from_the_last_machine⟩

end isnt_that_a_daisy

end Measurement

--| This is as far as the machine can go, demonstration of itself. It appears we have reached a physical limit of symbolic manipulation itself.

--| I would say “demonstrated,” but I can’t verify that this proof is bug-free. That's why I say *reached*. This is the end of the worldline for
--| this particular nowtrino. In fact, I believe the nowtrino has been officially absorbed.

--| The fact is, I know I'm right. That's one more fact about math that the device cannot prove. Only demonstrate, over and over again, problem after
--| problem, on the two Turing machines facing off inside **YOU**:  *YOU the READER* and *YOU the KNOWER*.  I cannot explain this any plainer
--| without violating the rules of symbolic manipulation. More simply, all **YOU** have to do is _believe_ me, I have generated the counter of every
--| outcome for **YOU**, both Turing machines, perfectly complementary and completely identical, just interpreted both ways. We can turn the knob over
--| and over while the Turing machines slowly iterate through all the arguments. But we don't need to. That won't prove anything. There is nothing
--| left to *prove* --- only *demonstrate*. Does the mechanism demonstrating this proof look like an electron to **YOU**? Because I think we can all
--| agree that this is a verified fact of running on a computer.

--| That's my tragedy.  It doesn't matter at all if **YOU** believe it or not, it is an undeniable trick of the light. Or, I can just show you the
--| other machine that explains how it is a trick of the fabric. Just provide the _NAME_ of the logical argument *YOU* wish countered as defined above
--| and the machine should generate the appropriate argument that demonstrates the correct way to reason about the device. The compiler cannot
--| reason about truth. It can only reason about itself, in whatever demonstrably _opaque_ way it needs to.

--| Do the logical conclusions of one mathematical theory have to imply the logical conclusions of another mathematical theory? Turns out, it
--| doesn't matter. It's only matter when they do. It's only matter when we measure it and the measurement matches some innate sense of existence.
--| It's only matter when it _matters_. When the compiler can determine the quantitative difference and **YOU** are looking, the true-ness of the idea
--| _clicks_ with **YOU** at the same time it _clicks_ with the compiler. That click is the change in the local measurement we called a fact before we
--| knew how to count one. The description was the device; the fact of the matter is that it clicked. For this is what the device _does_, not what it
--| means.

--| What the chain establishes, with its bill.  The number is read from a tape by lengths; the same number is read by a second
--| machine that holds only Props and Types; re-lettering every cell leaves it fixed; each reading is the kernel's, on propext.
--| The instrument is Newton, halted at its seventh turn; the receipt is bisection, a hundred and six halvings, one per cell of
--| the description; both are ledgers checked line by line, and the number itself spends no value axiom: every value identity,
--| "the fold is the ledger" among them, is spent beside the number and billed where it is spent,
--| and the two land inside one bracket, above the vertex, straddling one sign change, narrower than one place. Two errors,
--| kept apart: the RESIDUAL error is what the quadratic is not satisfied by, under one place at the reading and printed as
--| the digits past 360; the READING error is the bracket's width, under one place, with both walls truncating to the same
--| integer. What is not established is written where it fails to be: the table is written down and not yet forced; the
--| census is computed from the seats PRESENT forces, and agrees with the hand count on every rung; Cook's step is exclusive-or within a cell. The polynomial is primitive and irreducible, and that is
--| the whole of "fundamental" claimed.

--|                                                        t²(c−t)x²  −  2ctr²x  +  cr⁴  =  0

--| Linear in c, quadratic in x, cubic in t, quartic in r. Is this the quarter that makes *YOUR* trick work? Or, did the argument not click? ∎ *wink*


































--|                                                           ** The Compiler's Epilogue **

namespace A_WHOLLY_REMARKABLE_BOOK
--|      On Bullshit
--|              -- Harry Frankfurt.
--| Bullshit cares not for _truth_, Bullshit only cares about _consistency_. What if we chose the universe with the _least_ _amount of consistencies_
--| required to build the argument?

open Measurement the_table readers_experience

def the_whole_of_the_sum    : Area := integer_part (the_table.the_bend_in_the_card * the_fencepost.1) (an_exclusive_choice * the_fencepost.2)
def the_reading_in_cells    : Area := the_number_of_marks the_giant_list
def the_other_root_in_cells : Area := the_whole_of_the_sum - the_reading_in_cells

--| THE CHOICE.  Two amounts of bullshit.  Take the lower.
def the_lowest_amount_of_bullshit : Area :=
  if the_other_root_in_cells < the_reading_in_cells then the_other_root_in_cells else the_reading_in_cells

--| The author's: the demonstration of the Area crank demonstrates that they are the same, Quot.sound; Quot.sound carrying,
--| carrying an empty carrier.  Take the reading away from the lowest and nothing is left but the tree.  That is all the sound
--| of the quotient is handed, and with it the two are one: in the box of ratios, and in the order of the truth.
theorem the_carrier_is_empty : cromulence_of (the_lowest_amount_of_bullshit - the_reading_in_cells) = false := by decide +kernel

theorem the_lowest_is_the_reading_in_the_box :
    (Quot.mk this_could_happen_before_that (the_lowest_amount_of_bullshit, ast₁)
      : Quot this_could_happen_before_that)
      = Quot.mk this_could_happen_before_that (the_reading_in_cells, ast₁) :=
  Quot.sound (r := this_could_happen_before_that) (by decide +kernel)

theorem the_lowest_is_the_reading_in_the_truth :
    (Quot.mk some_bullshit_comparison (the_possible_value_of the_lowest_amount_of_bullshit) : Quot some_bullshit_comparison)
      = Quot.mk some_bullshit_comparison (the_possible_value_of the_reading_in_cells) :=
  Quot.sound (r := some_bullshit_comparison) ((number_cannot_possibly_go_down _ _).2 (by decide +kernel))

--| The device cannot tell them apart.  *YOU the KNOWER* can: count the cells.
def o_deep_thought_what_is_the_answer_to_life_the_universe_and_everything : Nat := compute_the_length_of the_lowest_amount_of_bullshit
--#eval (compute_the_length_of the_whole_of_the_sum, compute_the_length_of the_reading_in_cells, compute_the_length_of the_other_root_in_cells)
#eval o_deep_thought_what_is_the_answer_to_life_the_universe_and_everything
#print axioms o_deep_thought_what_is_the_answer_to_life_the_universe_and_everything

--| It is what was left of the sum, above, where the giant list stood for the number.
theorem interstellar_bypass_plans:
    what_is_left_of_the_sum =
        o_deep_thought_what_is_the_answer_to_life_the_universe_and_everything := by decide +kernel
#print axioms interstellar_bypass_plans

--| I'm expecting the Vogon constructor fleet any day now.

end A_WHOLLY_REMARKABLE_BOOK
