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

--| We are going to rely on _ABSTRACTION_ for the argument to work.  In this case, we are _abstracting_ the _Area_ inductive. It will have five
--| meanings.
abbrev Card   := Area --| Our playing cards are _FLAT_.  I mean, _REALLY FLAT_.  FLATTER than THAT!  Like _dt_ thick kind of flat.
                      --| No continuum hypothesis up my sleeve.
abbrev Length := Card --| If you stack enough of the cards together, you can get a length. The cards are sorted so that the face of the card can tell
                      --| how many cards are stacked together. Therefore, the value of the Card can be injective into distance.
abbrev PhysicalValue  := Length --| Haven't you ever seen cards stacked up?
abbrev PolynomialEvaluation := PhysicalValue --| The image you saw on the screen certainly looked real didn't it?
abbrev QEDEquationDescription := PolynomialEvaluation --| Yep, QED = QED starts here. I already have (T=F) = (F=T), not much left to do.


abbrev the_secret_to_monte  := (Card × Card) --| I recommend actually looking up how to throw 3 card monte.
abbrev throw_the_first  (a_single_face_down_card: the_secret_to_monte) := a_single_face_down_card.1
abbrev throw_the_second (a_single_face_down_card: the_secret_to_monte) := a_single_face_down_card.2

namespace the_table


--| The three *THROWS* of _Three Card Monte_.
def palm_the_quarter : Card → Card → Card
  | .tree _,                                     the_bent_card => the_bent_card
  | .dt the_quarter some_value high_order_terms, the_bent_card => .dt the_quarter some_value (palm_the_quarter high_order_terms the_bent_card)

def false_shuffle : Card → Card → Card
  | .tree bent_card,         _         => .tree bent_card
  | .dt _ _ the_other_cards, bent_card => palm_the_quarter bent_card (false_shuffle the_other_cards bent_card)

def the_double_lift : Card → Card → Card
  | .tree bent_card,    _       => .tree bent_card
  | bent_card        ,    .tree _   => bent_card
  | .dt _ _ first_card,  .dt _ _ second_card  => the_double_lift first_card second_card

def does_the_compiler_know? : Card → Bool
  | .tree _bent_card_          => false
  | .dt _three_ _card_ _monte_ => true

--| *YOU the KNOWER* may recognize them as simple arithmetic.
instance : Add Card := ⟨palm_the_quarter⟩
instance : Mul Card := ⟨false_shuffle⟩
instance : Sub Card := ⟨the_double_lift⟩
instance : LT Card := ⟨fun a b => does_the_compiler_know? (b - a) = true⟩
instance : DecidableRel (α := Card) (· < ·) := fun a b => inferInstanceAs (Decidable (does_the_compiler_know? (b - a) = true))
--| Basic arithmetic!
--| (wait for applause)
--| The trick gets better...

def write_this_down : List FACT → Abstraction
  | []        => carefully_chosen_variable_names
  | _ :: the_rest_of_the_list  => .compile zero δδxᵢ (write_this_down the_rest_of_the_list)
def watch_that_closely (bent_card : Abstraction) : List FACT → Abstraction
  | []        => bent_card
  | _ :: the_rest_of_the_trick => .execute zero δδxᵢ (watch_that_closely bent_card the_rest_of_the_trick)

def what_this_could_mean_about (marks_on_a_page : List FACT) : Abstraction := watch_that_closely (write_this_down marks_on_a_page) marks_on_a_page

def count_the_symbols_in : Abstraction → Length
  | .satire_about _    => ast₀
  | .compile _ _ the_rest_of_the_tape  => .dt zero another_zero (count_the_symbols_in the_rest_of_the_tape)
  | .execute _ _ the_rest_of_the_tape  => count_the_symbols_in the_rest_of_the_tape
def compute_the_so_called_execution_time_of : Abstraction → Nat
  | .satire_about _    => 0
  | .compile _ _ the_rest_of_the_tape  => compute_the_so_called_execution_time_of the_rest_of_the_tape
  | .execute _ _ the_rest_of_the_tape  => compute_the_so_called_execution_time_of the_rest_of_the_tape + 1

def the_length_of_the_argument (five_simple_truths : List FACT) : Length := count_the_symbols_in (what_this_could_mean_about five_simple_truths)

def an_obviously_bent_card    := bent_card.fencepost                                       Card                        the_length_of_the_argument
def an_exclusive_choice       := bent_card.the_exact_Taylor_series_degree                  PolynomialEvaluation        the_length_of_the_argument
def descriptive_marks         := bent_card.the_length_of_the_path_from_here_to_there       Length                      the_length_of_the_argument
def the_bend_in_the_card      := bent_card.the_measurement_degrees_of_freedom              PhysicalValue               the_length_of_the_argument
def the_planted_values        := bent_card.the_device_as_linear_operator_mapped_identity   QEDEquationDescription      the_length_of_the_argument

def compute_the_length_of : Length → Nat
  | .tree _      => 0
  | .dt _ _ the_rest_of_the_terms => compute_the_length_of the_rest_of_the_terms + 1
def some_2d_object_called (a_card : Length × Length) : Nat × Nat := (compute_the_length_of a_card.1, compute_the_length_of a_card.2)


theorem the_proof_is_a_list_of_symbols_all_true (the_proof : Abstraction) (TTTTT : List FACT) :
                     count_the_symbols_in (watch_that_closely the_proof TTTTT) = count_the_symbols_in the_proof := by
  induction TTTTT with
  | nil => rfl
  | cons _ _ the_rest_of_the_proof => simp only [watch_that_closely, count_the_symbols_in, the_rest_of_the_proof]

theorem the_device_can_compute_the_length_of_a_tape_in_symbols (TTTTT : List FACT) :
                      compute_the_length_of (count_the_symbols_in (write_this_down TTTTT)) = TTTTT.length := by
  induction TTTTT with
  | nil => rfl
  | cons _ _ the_rest_of_the_proof =>
            simp only [write_this_down, count_the_symbols_in, compute_the_length_of, the_rest_of_the_proof, List.length_cons]

theorem describes_a_natural_number (TTTTT : List FACT) :
            compute_the_length_of (the_length_of_the_argument TTTTT) = TTTTT.length := by
  simp only [the_length_of_the_argument, what_this_could_mean_about, the_proof_is_a_list_of_symbols_all_true,
                                                                            the_device_can_compute_the_length_of_a_tape_in_symbols]

theorem assuming_it_takes_no_time_to_write_something_down (TTTTT : List FACT) :
                                      compute_the_so_called_execution_time_of (write_this_down TTTTT) = 0 := by
  induction TTTTT with
  | nil => rfl
  | cons _ _ the_rest_of_the_proof => simp only [write_this_down, compute_the_so_called_execution_time_of, the_rest_of_the_proof]

--| receipt elsewhere
theorem varying_execution_time_with_logic (the_proof : Abstraction) (TTTTT : List FACT) :
    compute_the_so_called_execution_time_of (watch_that_closely the_proof TTTTT) = compute_the_so_called_execution_time_of the_proof + TTTTT.length := by
  induction TTTTT with
  | nil => rfl
  | cons _ _ the_rest_of_the_proof => simp only [watch_that_closely, compute_the_so_called_execution_time_of, the_rest_of_the_proof, List.length_cons]; omega

--| receipt elsewhere
theorem the_number_of_interpretable_symbols_is_the_number_of_marks (TTTTT : List FACT) :
    compute_the_so_called_execution_time_of (what_this_could_mean_about TTTTT) = compute_the_length_of (count_the_symbols_in (what_this_could_mean_about TTTTT)) := by
  rw [show count_the_symbols_in (what_this_could_mean_about TTTTT) = the_length_of_the_argument TTTTT from rfl, describes_a_natural_number]
  simp only [what_this_could_mean_about, varying_execution_time_with_logic, assuming_it_takes_no_time_to_write_something_down, Nat.zero_add]

theorem the_trick_to_addition (a_number another_number : Length) : compute_the_length_of (a_number + another_number) =
                                                                    compute_the_length_of a_number + compute_the_length_of another_number := by
  show compute_the_length_of (palm_the_quarter a_number another_number) = _
  induction a_number with
  | tree _ => simp only [palm_the_quarter, compute_the_length_of, Nat.zero_add]
  | dt _three_ _card_ _monte_ the_rest_of_the_computation => simp only [palm_the_quarter, compute_the_length_of, the_rest_of_the_computation]; omega

theorem the_trick_to_multiplication (a_number another_number : Length) : compute_the_length_of (a_number * another_number) =
                                                                      compute_the_length_of a_number * compute_the_length_of another_number := by
  show compute_the_length_of (false_shuffle a_number another_number) = _
  induction a_number with
  | tree _ => simp only [false_shuffle, compute_the_length_of, Nat.zero_mul]
  | dt _ _ the_rest_of_the_symbols the_rest_of_the_proof =>
    simp only [false_shuffle, compute_the_length_of]
    rw [show palm_the_quarter another_number (false_shuffle the_rest_of_the_symbols another_number) =
                                                                        another_number + false_shuffle the_rest_of_the_symbols another_number
                    from rfl, the_trick_to_addition, the_rest_of_the_proof, Nat.succ_mul]; omega

theorem the_trick_to_subtraction (a_number another_number : Length) : compute_the_length_of (a_number - another_number) =
                                                                    compute_the_length_of a_number - compute_the_length_of another_number := by
  show compute_the_length_of (the_double_lift a_number another_number) = _
  induction a_number generalizing another_number with
  | tree _ => simp only [the_double_lift, compute_the_length_of, Nat.zero_sub]
  | dt _ _ _ the_rest_of_the_ast =>
    cases another_number with
    | tree _ => simp only [the_double_lift, compute_the_length_of, Nat.sub_zero]
    | dt _ _ the_rest_of_the_proof => simp only [the_double_lift, compute_the_length_of, the_rest_of_the_ast, Nat.add_sub_add_right]

theorem reveal (T : Card) : (does_the_compiler_know? T) = true ↔ 0 < compute_the_length_of T := by
  cases T with
  | tree _ => exact ⟨fun obviously_true  => Bool.noConfusion obviously_true,
                     fun obviously_false => absurd obviously_false (Nat.lt_irrefl 0)⟩
  | dt _three_ _card_ _monte_ => exact ⟨fun _heads_ => Nat.succ_pos _, fun _tails_ => rfl⟩

theorem obviously_bigger_than_before (the_number_before the_number_after : Length) : the_number_before < the_number_after ↔
                                                          compute_the_length_of the_number_before < compute_the_length_of the_number_after := by
  show does_the_compiler_know? (the_number_after - the_number_before) = true ↔ _
  rw [reveal, the_trick_to_subtraction]; exact Nat.sub_pos_iff_lt

theorem the_polynomial_deep_in_the_device :
    some_2d_object_called an_obviously_bent_card        = bent_card.fencepost Nat List.length
      ∧ compute_the_length_of an_exclusive_choice       = an_exact_polynomial_description
      ∧ compute_the_length_of descriptive_marks         = the_number_of_symbols_that_must_be_written_to_express_this
      ∧ compute_the_length_of the_bend_in_the_card      = the_trace_of_truth_in_the_device
      ∧ some_2d_object_called the_planted_values        = the_meaningless_symbols := by
  simp only [some_2d_object_called, an_obviously_bent_card, an_exclusive_choice, descriptive_marks, the_bend_in_the_card, the_planted_values,
    an_exact_polynomial_description, the_number_of_symbols_that_must_be_written_to_express_this, the_trace_of_truth_in_the_device,
    the_meaningless_symbols, bent_card.fencepost, bent_card.the_exact_Taylor_series_degree, bent_card.the_length_of_the_path_from_here_to_there,
    bent_card.the_measurement_degrees_of_freedom, bent_card.the_device_as_linear_operator_mapped_identity,
    the_trick_to_multiplication, describes_a_natural_number, and_self]

def grow_the_metaphor: Length → PhysicalValue → PolynomialEvaluation
  | _, .tree _      => ast₁
  | some_interpretation, .dt _ _ the_rest_of_the_proof => some_interpretation * grow_the_metaphor some_interpretation the_rest_of_the_proof

def draw_the_conclusion : Length → PhysicalValue → PolynomialEvaluation → QEDEquationDescription
  | .tree _,          _,        _       => ast₀
  | .dt _ _ the_remainder, the_rest_of_the_terms, convergence_criteria =>
                      if the_rest_of_the_terms < convergence_criteria then
                        ast₀
                      else
                        ast₁ + draw_the_conclusion the_remainder (the_rest_of_the_terms - convergence_criteria) convergence_criteria

def integer_part (some_value the_unit_integer : Area) : Area :=
  if does_the_compiler_know? the_unit_integer = true then
    draw_the_conclusion some_value some_value the_unit_integer
  else
    ast₀

theorem exponentiating (length dimension : PhysicalValue) : compute_the_length_of (grow_the_metaphor length dimension) =
                                                             compute_the_length_of length ^ compute_the_length_of dimension := by
  induction dimension with
  | tree _ => rfl
  | dt _ _ _ the_rest_of_the_proof =>
                 simp only [grow_the_metaphor, compute_the_length_of, the_trick_to_multiplication, the_rest_of_the_proof, Nat.pow_succ, Nat.mul_comm]

def the_value_of : Area → Number
  | .tree _      => another_zero
  | .dt _ _ the_rest_of_the_proof => .one zero (the_value_of the_rest_of_the_proof)

def the_total_bullshit_of : Area → Bullshit.{0,0}
  | .tree _                          => no_presents
  | .dt _ _ the_rest_of_the_argument =>
            .one zero (the_value_of the_rest_of_the_argument) the_satire the_satire (the_total_bullshit_of the_rest_of_the_argument)


def the_proposed_behavior_of_the_device (this that : Bool) : Area :=
  if do_these_click? this that then an_exclusive_choice + throw_the_second an_obviously_bent_card else throw_the_second an_obviously_bent_card

theorem relying_on_combinatorics (the_smaller_number the_bigger_number : Area) :
                      Number.le (the_value_of the_smaller_number) (the_value_of the_bigger_number) ↔
                                                    compute_the_length_of the_smaller_number ≤ compute_the_length_of the_bigger_number := by
  induction the_smaller_number generalizing the_bigger_number with
  | tree _ => exact ⟨fun _ => Nat.zero_le _, fun _ => by simp only [the_value_of, another_zero, Number.le]⟩
  | dt covariant encoding running_value the_rest_of_the_computation =>
    cases the_bigger_number with
    | tree _ => exact ⟨fun h => by simp only [the_value_of, another_zero, Number.le] at h, fun h => absurd h (Nat.not_succ_le_zero _)⟩
    | dt contravariant decoding_of the_rest_of_the_proof =>
      have monotonically_increasing :
              Number.le (the_value_of (.dt covariant encoding running_value)) (the_value_of (.dt contravariant decoding_of the_rest_of_the_proof)) ↔
                                                               Number.le (the_value_of running_value) (the_value_of the_rest_of_the_proof) := by
        simp only [the_value_of, Number.le, zero, FACT.Truth]
      rw [monotonically_increasing, the_rest_of_the_computation]; exact Nat.succ_le_succ_iff.symm

theorem using_a_bullshit_ruler (before after : Area) :
               the_total_bullshit_of before ≤ the_total_bullshit_of after ↔ compute_the_length_of before ≤ compute_the_length_of after := by
  show Bullshit.le _ _ ↔ _
  cases before with
  | tree _ =>  --| If you put up a Christmas tree, you must be expecting presents!
    cases after with
    | tree _   => exact ⟨fun _ => Nat.le_refl _, fun _ => by simp only [the_total_bullshit_of, no_presents, Bullshit.le]⟩
    | dt _ _ _ => exact ⟨fun _ => Nat.zero_le _, fun _ => by simp only [the_total_bullshit_of, no_presents, Bullshit.le]⟩
  | dt variance encoding running_value =>
    cases after with
    | tree _ => exact ⟨fun empty_stocking => by simp only [the_total_bullshit_of, no_presents, Bullshit.le] at empty_stocking,
                       fun presents_from_our_parents => absurd presents_from_our_parents (Nat.not_succ_le_zero _)⟩
    | dt contravariant decoding_of the_rest_of_the_proof =>
      have some_bullshit_comparison : Bullshit.le (the_total_bullshit_of (.dt variance encoding running_value))
                                                        (the_total_bullshit_of (.dt contravariant decoding_of the_rest_of_the_proof))
          ↔ Number.le (the_value_of running_value) (the_value_of the_rest_of_the_proof) := by
        simp only [the_total_bullshit_of, Bullshit.le, zero, FACT.Truth]; exact Iff.rfl
      rw [some_bullshit_comparison, relying_on_combinatorics]; exact Nat.succ_le_succ_iff.symm

def the_apparent_difference_of_proposed_covariance      := the_proposed_behavior_of_the_device true true  - the_proposed_behavior_of_the_device false false
def the_apparent_difference_of_proposed_contravariance  := the_proposed_behavior_of_the_device false true - the_proposed_behavior_of_the_device true false

theorem apparently_true_facts :
    (Quot.mk some_bullshit_comparison (the_total_bullshit_of the_apparent_difference_of_proposed_covariance) : Quot some_bullshit_comparison)
      = Quot.mk some_bullshit_comparison (the_total_bullshit_of the_apparent_difference_of_proposed_contravariance) :=
  Quot.sound (r := some_bullshit_comparison) ((using_a_bullshit_ruler _ _).2 (by decide))

section you_the_reader_figures_out_the_key
open «springer-verlag» published the_representation assembly_instructions
attribute [local instance high]
               argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10
               argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20
               argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument32
               argument33 argument34 argument35
noncomputable def what_the_reader_figured_out : A_TRUTH_ABOUT FACT the_first_card argument30 argument31 :=
  { you_the_reader := argument36.you_the_reader
    TRUE := the_total_bullshit_of.{0,0} the_apparent_difference_of_proposed_covariance
    a_constant := the_total_bullshit_of.{0,0} the_apparent_difference_of_proposed_contravariance
    the_constant_is_at_least_true := (using_a_bullshit_ruler.{0,0} _ _).2 (by decide) }

noncomputable def presents_appeared : FACT :=
  FACT.SAME.{
         0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
         0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
         0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,         1         ,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}
--                                                                   ---
--                                                                    |
--                                                                    +----------- Check my math, but I believe we received presents:
         (Box := FACT) (Pigeon := the_first_card) (fact := argument30) (about_the_world := argument31) (guano := what_the_reader_figured_out)

theorem it_clicked_with_the_reader : presents_appeared.truth := apparently_true_facts.{0,0}
end you_the_reader_figures_out_the_key

section the_reader_supplies_the_two_trues_for_true_equals_true
open «springer-verlag» published the_representation assembly_instructions
attribute [local instance high] argument01
monkey_patch _YOU_THE_READER_ := ITS_YOU_!!
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth
               argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10
               argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20
               argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30
               argument31 argument32 argument33 argument34 argument35
      what_the_reader_figured_out True True
end the_reader_supplies_the_two_trues_for_true_equals_true

section the_trick_to_monte
open «springer-verlag» published the_representation assembly_instructions
attribute [local instance high] argument01 --| Give just a _DISTINGUISHABLE FACT_

--| Since the machine has no false defined anywhere, _YOU the KNOWER_ can provide our two _SUBJUNCTIVE_ cases for the indirect proof!
variable (trues_are_false falses_are_true : Prop)
monkey_patch _YOU_THE_KNOWERS_understanding := ITS_YOU_!!
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth
      argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20
      argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35
      what_the_reader_figured_out trues_are_false falses_are_true

attribute [local instance high]
                            argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10
                 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20
                 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30
                 argument31 argument32 argument33 argument34 argument35 what_the_reader_figured_out
--| See? the two true values are now gone!

--| And are completely in the control of the knower
theorem handed_the_truth_twice_it_is_the_knower_you_met : _YOU_THE_KNOWERS_understanding True True = _YOU_THE_READER_ := rfl
--| (wait for applause)


--| The work the compiler may or may not have done.
def the_compiler_can_figure_out : Closure → Option Prop
  | .same _ _                                 => none
  | .different _ _ _ T_eq_F        => T_eq_F
  | .inferred _ _ _ _ F_eq_T _     => F_eq_T

--| You hand in two.  Two come back.  Your two.
theorem some_trues_just_might_equal_some_falses :
      the_compiler_can_figure_out (_YOU_THE_KNOWERS_understanding trues_are_false falses_are_true).same_difference.your_conclusion =
                        some trues_are_false

    ∧ the_compiler_can_figure_out (_YOU_THE_KNOWERS_understanding trues_are_false falses_are_true).α = some falses_are_true := ⟨rfl, rfl⟩

def the_knower_logically_infers_b_from_a : Prop := Closure.implying_implication
              (the_compiler_can_figure_out (_YOU_THE_KNOWERS_understanding trues_are_false falses_are_true).same_difference.your_conclusion)
              (the_compiler_can_figure_out (_YOU_THE_KNOWERS_understanding trues_are_false falses_are_true).α)

--| To believe it is for this to imply that.
theorem yo_dawg_we_put_a_theorem_prover_in_your_theorem_prover :
    the_knower_logically_infers_b_from_a trues_are_false falses_are_true ↔ (trues_are_false → falses_are_true) := Iff.rfl

theorem the_xzibit_construction_theorem :
    the_knower_logically_infers_b_from_a True  True ∧
    the_knower_logically_infers_b_from_a False True ∧
    the_knower_logically_infers_b_from_a False False ∧
  ¬ the_knower_logically_infers_b_from_a True False := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (yo_dawg_we_put_a_theorem_prover_in_your_theorem_prover True True).mpr (fun obviously => obviously)
  · exact (yo_dawg_we_put_a_theorem_prover_in_your_theorem_prover False True).mpr (fun _ => trivial)
  · exact (yo_dawg_we_put_a_theorem_prover_in_your_theorem_prover False False).mpr (fun obviously => obviously)
  · exact fun believed => (yo_dawg_we_put_a_theorem_prover_in_your_theorem_prover True False).mp believed trivial
--| Modus Ponens, eveyone!
--| (wait for applause)


--| A argument a pair.  The odd one out gets the truth for a partner.
noncomputable def pimp_my_proof : List Prop → List (INFERRED FACT the_first_card argument30 argument31)
  | []                                         => []
  | [could_be_either]        => [_YOU_THE_KNOWERS_understanding could_be_either True]
  | could_be_true :: could_be_false :: the_rest_of_the_proof =>
                       _YOU_THE_KNOWERS_understanding could_be_true could_be_false :: pimp_my_proof the_rest_of_the_proof

def pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here : List Prop → List Prop
  | []                       => []
  | [always_true_could_mean_anything]        => [always_true_could_mean_anything, True]
  | this :: that :: who_s_counting? => this :: that :: pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here who_s_counting?

def let_the_compiler_cook : List (INFERRED FACT the_first_card argument30 argument31) → List (Option Prop)
  | []                   => []
  | a_logical_argument :: the_rest   => the_compiler_can_figure_out a_logical_argument.same_difference.your_conclusion
                                                       :: the_compiler_can_figure_out a_logical_argument.α :: let_the_compiler_cook the_rest

def the_knower_can_logically_infer : List (INFERRED FACT the_first_card argument30 argument31) → List Prop
  | []                   => []
  | any_argument :: the_rest_of_the_proof   => Closure.implying_implication (the_compiler_can_figure_out any_argument.same_difference.your_conclusion)
                                                         (the_compiler_can_figure_out any_argument.α) :: the_knower_can_logically_infer the_rest_of_the_proof

def by_the_xzibit_construction_theorem : List Prop → List Prop
  | []                       => []
  | [TRUE_BY_RFL]        => [TRUE_BY_RFL → True]
  | this :: that :: the_rest => (this → that) :: by_the_xzibit_construction_theorem the_rest

theorem watch_the_bent_card : ∀ an_ordinary_proof : List Prop,
    let_the_compiler_cook (pimp_my_proof an_ordinary_proof) =
                    (pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here an_ordinary_proof).map some
  | []                       => rfl
  | [_]                      => rfl
  | this :: that :: the_rest_of_the_trick => congrArg (fun the_rest_of_it => some this :: some that :: the_rest_of_it) (watch_the_bent_card the_rest_of_the_trick)

theorem the_compiler_trivially_agrees_with_the_knower_on_orindary_proofs (an_ordinary_proof : List Prop) :
    let_the_compiler_cook (pimp_my_proof (an_ordinary_proof.map Not)) =
                    (pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here (an_ordinary_proof.map Not)).map some :=
  watch_the_bent_card _

theorem the_compiler_trivially_agrees_with_FACTs_implied_in_ordinary_proofs (an_ordinary_proof : List FACT) :
    let_the_compiler_cook (pimp_my_proof (an_ordinary_proof.map (·.truth)))
      = (pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here (an_ordinary_proof.map (·.truth))).map some :=
  watch_the_bent_card _

/-
theorem an_even_tape_needs_no_fencepost : ∀ pairs : List (Prop × Prop),
    pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here (pairs.flatMap fun a_pair => [a_pair.1, a_pair.2]) =
                      pairs.flatMap fun a_pair => [a_pair.1, a_pair.2]
  | []                   => rfl
  | a_pair :: the_rest   => congrArg (fun the_rest_of_it => a_pair.1 :: a_pair.2 :: the_rest_of_it) (an_even_tape_needs_no_fencepost the_rest)
-/

--| And every pair clicks as this implies that.
theorem every_pair_clicks_as_this_implies_that : ∀ an_ordinary_proof : List Prop,
    the_knower_can_logically_infer (pimp_my_proof an_ordinary_proof) =
                                                      by_the_xzibit_construction_theorem an_ordinary_proof
  | []                       => rfl
  | [_]                      => rfl
  | this :: that :: the_rest => congrArg (fun the_rest_of_it => (this → that) :: the_rest_of_it) (every_pair_clicks_as_this_implies_that the_rest)

end the_trick_to_monte

def no_computable_difference_between (this that : PhysicalValue) : Prop := does_the_compiler_know? (this - that) = false ∧ does_the_compiler_know? (that - this) = false
instance (this that : Card) : Decidable (no_computable_difference_between this that) := inferInstanceAs (Decidable (_ ∧ _))

theorem unknown_proofs_have_no_length (some_proof : QEDEquationDescription) : (does_the_compiler_know? some_proof) = false ↔
                                                                                                compute_the_length_of some_proof = 0 := by
  cases some_proof with
  | tree _      => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | dt _three_ _card_ _monte_ => exact ⟨fun obviously_true  => Bool.noConfusion obviously_true,
                                        fun obviously_false => absurd obviously_false (Nat.succ_ne_zero _)⟩

theorem apparent_sameness_clicks_with_the_compiler (a b : Length) :
                                               no_computable_difference_between a b ↔ compute_the_length_of a = compute_the_length_of b := by
  simp only [no_computable_difference_between, unknown_proofs_have_no_length, the_trick_to_subtraction]
  exact ⟨fun h => Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h.1) (Nat.sub_eq_zero_iff_le.mp h.2),
         fun h => ⟨Nat.sub_eq_zero_iff_le.mpr (Nat.le_of_eq h), Nat.sub_eq_zero_iff_le.mpr (Nat.le_of_eq h.symm)⟩⟩

structure an_interpretation where
  covariance     : PolynomialEvaluation
  contravariance : QEDEquationDescription

namespace an_interpretation
instance : Add an_interpretation := ⟨fun p q => ⟨p.covariance + q.covariance, p.contravariance + q.contravariance⟩⟩
instance : Neg an_interpretation := ⟨fun p => ⟨p.contravariance, p.covariance⟩⟩
instance : Sub an_interpretation := ⟨fun p q => ⟨p.covariance + q.contravariance, p.contravariance + q.covariance⟩⟩
instance : Mul an_interpretation := ⟨fun p q => ⟨p.covariance * q.covariance + p.contravariance * q.contravariance, p.covariance * q.contravariance + p.contravariance * q.covariance⟩⟩
def assume (α : PhysicalValue) : an_interpretation := ⟨α, ast₀⟩
def by_propositional_extension (p q : an_interpretation) : Prop := no_computable_difference_between (p.covariance + q.contravariance) (q.covariance + p.contravariance)
instance (p q : an_interpretation) : Decidable (by_propositional_extension p q) := inferInstanceAs (Decidable (no_computable_difference_between _ _))

def pick_some_meaning (p : an_interpretation) : Int := (compute_the_length_of p.covariance : Int) - (compute_the_length_of p.contravariance : Int)

theorem the_meaning_of_addition (p q : an_interpretation) : pick_some_meaning (p + q) = pick_some_meaning p + pick_some_meaning q := by
  show ((compute_the_length_of (p.covariance + q.covariance) : Nat) : Int) - ((compute_the_length_of (p.contravariance + q.contravariance) : Nat) : Int) = _
  simp only [the_trick_to_addition, pick_some_meaning]; omega
theorem the_meaning_of_negation (p : an_interpretation) : pick_some_meaning (-p) = - pick_some_meaning p := by
  show ((compute_the_length_of p.contravariance : Nat) : Int) - ((compute_the_length_of p.covariance : Nat) : Int) = _
  simp only [pick_some_meaning]; omega
theorem the_meaning_of_subtraction (p q : an_interpretation) : pick_some_meaning (p - q) = pick_some_meaning p - pick_some_meaning q := by
  show ((compute_the_length_of (p.covariance + q.contravariance) : Nat) : Int) - ((compute_the_length_of (p.contravariance + q.covariance) : Nat) : Int) = _
  simp only [the_trick_to_addition, pick_some_meaning]; omega
theorem the_meaning_of_multiplication (p q : an_interpretation) : pick_some_meaning (p * q) = pick_some_meaning p * pick_some_meaning q := by
  show ((compute_the_length_of (p.covariance * q.covariance + p.contravariance * q.contravariance) : Nat) : Int) - ((compute_the_length_of (p.covariance * q.contravariance + p.contravariance * q.covariance) : Nat) : Int) = _
  simp only [the_trick_to_addition, the_trick_to_multiplication, pick_some_meaning, Int.natCast_add, Int.natCast_mul, Int.sub_mul, Int.mul_sub]
  omega
theorem the_integral_meaning_of_a_number (a_number : Area) : pick_some_meaning (assume a_number) = (compute_the_length_of a_number : Int) := by
  show ((compute_the_length_of a_number : Nat) : Int) - ((compute_the_length_of ast₀ : Nat) : Int) = _
  rw [show compute_the_length_of ast₀ = 0 from rfl]; omega
theorem metaphorically_speaking_of_course (p q : an_interpretation) : by_propositional_extension p q ↔ pick_some_meaning p = pick_some_meaning q := by
  simp only [by_propositional_extension, apparent_sameness_clicks_with_the_compiler, the_trick_to_addition, pick_some_meaning]
  constructor <;> intro h <;> omega
end an_interpretation

open an_interpretation

def some_proof_of_length (russells_paradox : Nat) : Length := the_length_of_the_argument (List.replicate russells_paradox zero)

theorem some_proof_of_length_is_as_long_as_asked (russels_paradox : Nat) :
                                                compute_the_length_of (some_proof_of_length russels_paradox) = russels_paradox := by
  rw [some_proof_of_length, describes_a_natural_number, List.length_replicate]

instance : Meanings.looks_like_ℕ_to_lean Length where
  count      := compute_the_length_of
  deal       := some_proof_of_length
  count_deal := some_proof_of_length_is_as_long_as_asked
  adds       := the_trick_to_addition
  multiplies := the_trick_to_multiplication
  subtracts  := the_trick_to_subtraction
  less       := obviously_bigger_than_before
--| Ladies and gentlemen, the ℕatural numbers (tm)!
--| (wait for applause)

def a_proof_of (the_existence_of_this_integer : Int) : an_interpretation :=
  match the_existence_of_this_integer with
  | .ofNat n   => assume (some_proof_of_length n)
  | .negSucc n => - assume (some_proof_of_length (n + 1))

theorem is_obviously_an_integer (some_number : Int) :
               pick_some_meaning (a_proof_of some_number) = some_number := by
  cases some_number with
  | ofNat n   => rw [a_proof_of, the_integral_meaning_of_a_number, some_proof_of_length_is_as_long_as_asked]; rfl
  | negSucc n => rw [a_proof_of, the_meaning_of_negation, the_integral_meaning_of_a_number, some_proof_of_length_is_as_long_as_asked]; rfl

instance : Meanings.looks_like_ℤ_to_lean an_interpretation where
  balance      := pick_some_meaning
  deal         := a_proof_of
  balance_deal := is_obviously_an_integer
  adds         := the_meaning_of_addition
  negates      := the_meaning_of_negation
  subtracts    := the_meaning_of_subtraction
  multiplies   := the_meaning_of_multiplication
--| And their friends, the Integers (tm)!
--| (wait for applause)

def an_arbitrary_logical_term (this_could_be_true : Bool) : an_interpretation :=
  if this_could_be_true then
    an_interpretation.assume ast₁
  else
    - an_interpretation.assume ast₁

abbrev xzibit_a_rational_argument := (Int × Int)
abbrev if_the_following_holds (some_argument: xzibit_a_rational_argument)    := some_argument.1
abbrev then_the_previous_is_true (some_argument: xzibit_a_rational_argument) := some_argument.2
theorem it_is_simply_the_case_that (some_argument : xzibit_a_rational_argument) :
    if_the_following_holds some_argument = some_argument.1 ∧ then_the_previous_is_true some_argument = some_argument.2 := ⟨rfl, rfl⟩

section the_rite
open readers_interpretation_of_the_experience the_representation

def godel_got_dunked_on (an_argument : xzibit_a_rational_argument) : xzibit_a_rational_argument :=
                                                            (if_the_following_holds an_argument, - then_the_previous_is_true an_argument)
def what_if_zero_exists_because (an_argument : xzibit_a_rational_argument) : xzibit_a_rational_argument := (if_the_following_holds an_argument, 0)
def because_zero_exists_then (an_argument : xzibit_a_rational_argument) : xzibit_a_rational_argument := (0, then_the_previous_is_true an_argument)

theorem the_first_rule_of_tautology_club (a_tautology : xzibit_a_rational_argument) :
    a_tautology = ((what_if_zero_exists_because a_tautology).1 + (because_zero_exists_then a_tautology).1,
                    (what_if_zero_exists_because a_tautology).2 + (because_zero_exists_then a_tautology).2) := by
  simp only [what_if_zero_exists_because, because_zero_exists_then, Int.add_zero, Int.zero_add]

theorem in_the_mirror_what_is_held_up_stays_and_what_is_turned_over_is_owed (a_card : xzibit_a_rational_argument) :
    what_if_zero_exists_because (godel_got_dunked_on a_card) = what_if_zero_exists_because a_card
      ∧ because_zero_exists_then (godel_got_dunked_on a_card) = godel_got_dunked_on (because_zero_exists_then a_card) :=
  ⟨rfl, rfl⟩

def brahmagupta_s_interpretation (x_squared : Int) (this_card that_card : xzibit_a_rational_argument) : xzibit_a_rational_argument :=
  (this_card.1 * that_card.1 + x_squared * this_card.2 * that_card.2, this_card.1 * that_card.2 + this_card.2 * that_card.1)

theorem the_absurd_product_is_the_one_with_the_devices_round_trip (this_card that_card : Int × Int) :
    the_absurd_product this_card that_card = brahmagupta_s_interpretation the_round_trip this_card that_card := rfl


--| What is turned over is the spinor: by itself it is whole, with nothing by the root, and the mirror does not change that.
theorem what_is_turned_over_by_itself_is_whole (any_round_trip : Int) (a_card : Int × Int) :
    a_radical_computation any_round_trip (because_zero_exists_then a_card) (because_zero_exists_then a_card)
        = (any_round_trip * a_card.2 * a_card.2, 0)
      ∧ a_radical_computation any_round_trip (because_zero_exists_then (godel_got_dunked_on a_card))
          (because_zero_exists_then (godel_got_dunked_on a_card)) = (any_round_trip * a_card.2 * a_card.2, 0) := by
  simp only [it_is_simply_the_case_that, a_radical_computation, because_zero_exists_then, godel_got_dunked_on, Int.zero_mul, Int.mul_zero,
    Int.zero_add, Int.add_zero, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.neg_zero, and_self]

--| A root, whatever the round trip, the vector and the operator: the card by itself, less the vector by the card, and the
--| operator, is nothing, in the whole part and in the part by the root.
def is_a_root_whatever_the_round_trip (any_round_trip a_vector an_operator : Int) (a_card : Int × Int) : Prop :=
  (the_absurd_product_whatever_the_round_trip any_round_trip a_card a_card).1 - a_vector * a_card.1 + an_operator = 0
    ∧ (the_absurd_product_whatever_the_round_trip any_round_trip a_card a_card).2 - a_vector * a_card.2 = 0

theorem if_we_addition_follows_logically (a_card b_card: xzibit_a_rational_argument) :
   if_the_following_holds (a_card.1 + b_card.1,a_card.2 + b_card.2) = (if_the_following_holds (a_card) + if_the_following_holds (b_card)) := rfl

theorem if_we_multiplication_follows_logically (a_card b_card: xzibit_a_rational_argument) :
   if_the_following_holds (a_card.1 * b_card.1,a_card.2 * b_card.2) = (if_the_following_holds (a_card) * if_the_following_holds (b_card)) := rfl

theorem if_we_assume_addition (a_card b_card: xzibit_a_rational_argument) :
   then_the_previous_is_true (a_card.1 + b_card.1,a_card.2 + b_card.2) = (then_the_previous_is_true (a_card) + then_the_previous_is_true (b_card)) := rfl

theorem if_we_assume_multiplication (a_card b_card: xzibit_a_rational_argument) :
   then_the_previous_is_true (a_card.1 * b_card.1,a_card.2 * b_card.2) = (then_the_previous_is_true (a_card) * then_the_previous_is_true (b_card)) := rfl

--| Two numbers come out of any argument.  Remember them.
def the_vector_of (an_argument : xzibit_a_rational_argument) : Int :=
  if_the_following_holds an_argument + if_the_following_holds an_argument
def the_operator_of (any_round_trip : Int) (an_argument : xzibit_a_rational_argument) : Int :=
  if_the_following_holds an_argument * if_the_following_holds an_argument
    - any_round_trip * then_the_previous_is_true an_argument * then_the_previous_is_true an_argument

theorem do_the_rite (any_round_trip : Int) (an_argument : xzibit_a_rational_argument) :
    is_a_root_whatever_the_round_trip any_round_trip (the_vector_of an_argument) (the_operator_of any_round_trip an_argument) an_argument
      ∧ is_a_root_whatever_the_round_trip any_round_trip (the_vector_of an_argument) (the_operator_of any_round_trip an_argument)
          (godel_got_dunked_on an_argument) := by
  simp only [it_is_simply_the_case_that, the_vector_of, the_operator_of, is_a_root_whatever_the_round_trip,
    the_absurd_product_whatever_the_round_trip, godel_got_dunked_on, Int.add_mul, Int.mul_neg,
    Int.neg_mul, Int.neg_neg, Int.mul_comm an_argument.2 an_argument.1]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

--| Where the two numbers came from.  The argument and its dunk, added.  The argument by its dunk.  Nothing in the second seat of either.
theorem the_vector_is_their_sum_and_the_operator_is_their_product (any_round_trip : Int) (an_argument : xzibit_a_rational_argument) :
    (the_vector_of an_argument
        = if_the_following_holds (an_argument.1 + (godel_got_dunked_on an_argument).1, an_argument.2 + (godel_got_dunked_on an_argument).2)
      ∧ then_the_previous_is_true (an_argument.1 + (godel_got_dunked_on an_argument).1, an_argument.2 + (godel_got_dunked_on an_argument).2) = 0)
    ∧ the_operator_of any_round_trip an_argument
        = if_the_following_holds (the_absurd_product_whatever_the_round_trip any_round_trip an_argument (godel_got_dunked_on an_argument))
      ∧ then_the_previous_is_true (the_absurd_product_whatever_the_round_trip any_round_trip an_argument (godel_got_dunked_on an_argument)) = 0 := by
  refine ⟨⟨(if_we_addition_follows_logically an_argument (godel_got_dunked_on an_argument)).symm, ?_⟩, ?_, ?_⟩
  · simp only [it_is_simply_the_case_that, godel_got_dunked_on]; omega
  · simp only [it_is_simply_the_case_that, the_operator_of, the_absurd_product_whatever_the_round_trip, godel_got_dunked_on, Int.mul_neg]; omega
  · simp only [it_is_simply_the_case_that, the_absurd_product_whatever_the_round_trip, godel_got_dunked_on, Int.mul_neg,
      Int.mul_comm an_argument.2 an_argument.1]; omega

--| An argument is a table.  You have seen the table.  The round trip sits in one corner.
def the_table_an_argument_is (any_round_trip : Int) (an_argument : xzibit_a_rational_argument) : Table :=
  the_table_of (if_the_following_holds an_argument) (any_round_trip * then_the_previous_is_true an_argument) (then_the_previous_is_true an_argument)

--| One and one.  One and the round trip, over one and one.
theorem one_and_one_is_one_and_the_round_trip_over_one_and_one (any_round_trip : Int) :
    the_table_an_argument_is any_round_trip (1, 1) = the_table_of 1 any_round_trip 1 := by
  simp only [the_table_an_argument_is, it_is_simply_the_case_that, Int.mul_one]

--| Multiply the arguments.  Or multiply the tables.  Same table.
theorem multiply_the_arguments_or_multiply_the_tables (any_round_trip : Int) (this_argument that_argument : xzibit_a_rational_argument)
    (a b : Bool) :
    the_table_an_argument_is any_round_trip (the_absurd_product_whatever_the_round_trip any_round_trip this_argument that_argument) a b
      = the_table_product (the_table_an_argument_is any_round_trip this_argument) (the_table_an_argument_is any_round_trip that_argument) a b := by
  cases a <;> cases b <;>
  simp only [the_table_an_argument_is, the_table_of, the_table_product, the_absurd_product_whatever_the_round_trip, it_is_simply_the_case_that,
    ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, Int.mul_add] <;> ac_nf

--| The vector was the trace.  The operator was the determinant.  They always were.
theorem the_vector_is_the_trace_and_the_operator_is_the_determinant (any_round_trip : Int) (an_argument : xzibit_a_rational_argument) :
    the_table_trace (the_table_an_argument_is any_round_trip an_argument) = the_vector_of an_argument
      ∧ the_table_determinant (the_table_an_argument_is any_round_trip an_argument) = the_operator_of any_round_trip an_argument :=
  ⟨rfl, rfl⟩

--| And the dunk is the table turned inside out.
theorem the_dunk_is_the_adjugate (any_round_trip : Int) (an_argument : xzibit_a_rational_argument) (a b : Bool) :
    the_table_an_argument_is any_round_trip (godel_got_dunked_on an_argument) a b
      = the_adjugate (the_table_an_argument_is any_round_trip an_argument) a b := by
  cases a <;> cases b <;>
  simp only [the_table_an_argument_is, the_table_of, the_adjugate, godel_got_dunked_on, it_is_simply_the_case_that,
    ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Int.mul_neg]

--| Nothing and one.  By itself, the round trip.  That is its root, and nobody took one.
theorem nothing_and_one_by_itself_is_the_round_trip (any_round_trip : Int) :
    the_absurd_product_whatever_the_round_trip any_round_trip (0, 1) (0, 1) = (any_round_trip, 0) := by
  simp only [the_absurd_product_whatever_the_round_trip, Int.mul_one, Int.mul_zero, Int.zero_add, Int.add_zero]

--| So the second seat is how much of the root.  One number.  Two seats to write it in.
theorem the_second_seat_is_how_much_of_the_root (any_round_trip : Int) (an_argument : xzibit_a_rational_argument) :
    because_zero_exists_then an_argument
      = the_absurd_product_whatever_the_round_trip any_round_trip (then_the_previous_is_true an_argument, 0) (0, 1) := by
  simp only [because_zero_exists_then, the_absurd_product_whatever_the_round_trip, it_is_simply_the_case_that,
    Int.mul_one, Int.mul_zero, Int.add_zero]

--| The same product.  This time nothing of Lean's is multiplied.  The device does it.
def the_absurd_product_on_the_device (any_round_trip : an_interpretation) (this_card that_card : an_interpretation × an_interpretation) :
    an_interpretation × an_interpretation :=
  (this_card.1 * that_card.1 + any_round_trip * this_card.2 * that_card.2, this_card.1 * that_card.2 + this_card.2 * that_card.1)
def godel_got_dunked_on_by_the_device (a_card : an_interpretation × an_interpretation) : an_interpretation × an_interpretation :=
  (a_card.1, - a_card.2)

--| What the card means.  A rational argument.
def what_the_card_means (a_card : an_interpretation × an_interpretation) : xzibit_a_rational_argument :=
  (pick_some_meaning a_card.1, pick_some_meaning a_card.2)

--| Multiply, then ask what it means.  Or ask, then multiply.  Same card.
theorem the_meaning_of_the_absurd_product (any_round_trip : an_interpretation) (this_card that_card : an_interpretation × an_interpretation) :
    what_the_card_means (the_absurd_product_on_the_device any_round_trip this_card that_card)
      = the_absurd_product_whatever_the_round_trip (pick_some_meaning any_round_trip)
          (what_the_card_means this_card) (what_the_card_means that_card) := by
  simp only [what_the_card_means, the_absurd_product_on_the_device, the_absurd_product_whatever_the_round_trip,
    the_meaning_of_addition, the_meaning_of_multiplication]

theorem the_meaning_of_the_dunk (a_card : an_interpretation × an_interpretation) :
    what_the_card_means (godel_got_dunked_on_by_the_device a_card) = godel_got_dunked_on (what_the_card_means a_card) := by
  simp only [what_the_card_means, godel_got_dunked_on_by_the_device, godel_got_dunked_on, it_is_simply_the_case_that, the_meaning_of_negation]

--| Name any rational argument.  Some card means it.
theorem every_rational_argument_is_what_some_card_means (an_argument : xzibit_a_rational_argument) :
    what_the_card_means (a_proof_of an_argument.1, a_proof_of an_argument.2) = an_argument := by
  simp only [what_the_card_means, is_obviously_an_integer]

--| The rite again, and the device did the multiplying.  A card by its dunk has nothing in the second seat.
theorem do_the_rite_on_the_device (any_round_trip : an_interpretation) (a_card : an_interpretation × an_interpretation) :
    is_a_root_whatever_the_round_trip (pick_some_meaning any_round_trip)
        ((what_the_card_means a_card).1 + (what_the_card_means a_card).1)
        ((what_the_card_means (the_absurd_product_on_the_device any_round_trip a_card (godel_got_dunked_on_by_the_device a_card))).1)
        (what_the_card_means a_card)
      ∧ (what_the_card_means (the_absurd_product_on_the_device any_round_trip a_card (godel_got_dunked_on_by_the_device a_card))).2 = 0 := by
  rw [the_meaning_of_the_absurd_product, the_meaning_of_the_dunk]
  generalize what_the_card_means a_card = what_it_means
  simp only [it_is_simply_the_case_that, is_a_root_whatever_the_round_trip, the_absurd_product_whatever_the_round_trip, godel_got_dunked_on,
    Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_comm what_it_means.2 what_it_means.1]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

--| One and two, by three and four, the round trip one owed.  Count it yourself.
theorem one_and_two_by_three_and_four :
    what_the_card_means (the_absurd_product_on_the_device (a_proof_of (-1)) (a_proof_of 1, a_proof_of 2) (a_proof_of 3, a_proof_of 4))
      = (-5, 10) := by decide

--| THE RITE, IN WAVE NUMBERS.  One more rite.  The mirror is the transform, on a mesh of two.  The two cards are the two
--| places.  What the mirror holds up is wave number nothing: the level part, the same on both cards.  What it turns over is
--| wave number one: the part that alternates, held on the one card and owed on the other.  The two cards together are twice
--| the first and the two cards apart are twice the second.  And the triangle is still drawn after the transform: the card by
--| itself beside its opposite by itself is twice what is held up by itself and twice what is turned over by itself, whole,
--| with nothing by the root.  What the two cards are apart, by itself, is four of what is turned over by itself; and that is
--| the squares together less twice the card by its opposite.  So the gap is the wave number that alternates and nothing else.
def the_two_cards_together (a_card : Int × Int) : Int × Int :=
  (a_card.1 + (godel_got_dunked_on a_card).1, a_card.2 + (godel_got_dunked_on a_card).2)
def the_two_cards_apart (a_card : Int × Int) : Int × Int :=
  (a_card.1 - (godel_got_dunked_on a_card).1, a_card.2 - (godel_got_dunked_on a_card).2)

theorem together_is_twice_what_is_held_up_and_apart_is_twice_what_is_turned_over (a_card : Int × Int) :
    the_two_cards_together a_card
        = ((what_if_zero_exists_because a_card).1 + (what_if_zero_exists_because a_card).1,
           (what_if_zero_exists_because a_card).2 + (what_if_zero_exists_because a_card).2)
      ∧ the_two_cards_apart a_card
        = ((because_zero_exists_then a_card).1 + (because_zero_exists_then a_card).1,
           (because_zero_exists_then a_card).2 + (because_zero_exists_then a_card).2) := by
  simp only [it_is_simply_the_case_that, the_two_cards_together, the_two_cards_apart, godel_got_dunked_on, what_if_zero_exists_because, because_zero_exists_then]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> simp only <;> omega

theorem do_the_rite_in_wave_numbers (any_round_trip : Int) (a_card : Int × Int) :
    ((the_absurd_product_whatever_the_round_trip any_round_trip a_card a_card).1
          + (the_absurd_product_whatever_the_round_trip any_round_trip (godel_got_dunked_on a_card) (godel_got_dunked_on a_card)).1
        = 2 * (a_card.1 * a_card.1) + 2 * (any_round_trip * a_card.2 * a_card.2)
      ∧ (the_absurd_product_whatever_the_round_trip any_round_trip a_card a_card).2
          + (the_absurd_product_whatever_the_round_trip any_round_trip (godel_got_dunked_on a_card) (godel_got_dunked_on a_card)).2 = 0)
      ∧ the_absurd_product_whatever_the_round_trip any_round_trip (the_two_cards_apart a_card) (the_two_cards_apart a_card)
          = (4 * (any_round_trip * a_card.2 * a_card.2), 0)
      ∧ (the_absurd_product_whatever_the_round_trip any_round_trip (the_two_cards_apart a_card) (the_two_cards_apart a_card)).1
          = (the_absurd_product_whatever_the_round_trip any_round_trip a_card a_card).1
            + (the_absurd_product_whatever_the_round_trip any_round_trip (godel_got_dunked_on a_card) (godel_got_dunked_on a_card)).1
            - 2 * (the_absurd_product_whatever_the_round_trip any_round_trip a_card (godel_got_dunked_on a_card)).1 := by
  obtain ⟨held_up, turned_over⟩ := a_card
  simp only [the_absurd_product_whatever_the_round_trip, the_two_cards_apart, godel_got_dunked_on, Int.mul_neg, Int.neg_mul, Int.neg_neg,
    Int.sub_self, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, Int.sub_neg, Int.mul_add, Int.add_mul,
    Int.mul_comm turned_over held_up, Prod.mk.injEq]
  generalize any_round_trip * turned_over * turned_over = turned_over_by_itself
  generalize held_up * held_up = held_up_by_itself
  generalize held_up * turned_over = the_one_by_the_other
  refine ⟨⟨?_, ?_⟩, ⟨?_, trivial⟩, ?_⟩ <;> omega

--| The whiskey is one, held or owed.
theorem the_whiskey_is_one_held_or_one_owed (with_the_whiskey : Bool) :
    pick_some_meaning (an_arbitrary_logical_term with_the_whiskey) = if with_the_whiskey then 1 else -1 := by
  cases with_the_whiskey <;> decide

--| Where the rite lands on the device.  What is held up is the middle card by the bent card; what is turned over is the
--| middle card, with the whiskey or without.
def where_the_rite_lands (with_the_whiskey : Bool) : Int × Int :=
  (pick_the_middle_card * pick_the_bent_card, pick_some_meaning (an_arbitrary_logical_term with_the_whiskey) * pick_the_middle_card)

--| Without the whiskey is with the whiskey, in the mirror.
theorem the_whiskey_is_the_mirror (with_the_whiskey : Bool) :
    where_the_rite_lands (! with_the_whiskey) = godel_got_dunked_on (where_the_rite_lands with_the_whiskey) := by
  cases with_the_whiskey <;> decide

--| The root the knower's fact returns is where the rite lands, with the whiskey when the fact clicks and without when it does not.
theorem the_root_is_where_the_rite_lands (the_knowers_bit : FACT) :
    you_re_a_daisy_if_you_do the_knowers_bit = where_the_rite_lands (the_click the_knowers_bit) := by
  obtain ⟨t, c⟩ := the_knowers_bit
  cases c with
  | isFalse _ =>
    show (pick_the_middle_card * pick_the_bent_card, - pick_the_middle_card)
      = (pick_the_middle_card * pick_the_bent_card, pick_some_meaning (an_arbitrary_logical_term false) * pick_the_middle_card)
    rw [the_whiskey_is_one_held_or_one_owed]; decide
  | isTrue _ =>
    show (pick_the_middle_card * pick_the_bent_card, pick_the_middle_card)
      = (pick_the_middle_card * pick_the_bent_card, pick_some_meaning (an_arbitrary_logical_term true) * pick_the_middle_card)
    rw [the_whiskey_is_one_held_or_one_owed]; decide

end the_rite

--| Distance.  Velocity.  Where you stood.  Where you stood, again.  Four terms.  You have seen them as the basis.
def the_first_relative_position : Measurement.{0} := .origin zero another_zero Prop
def the_second_relative_position : Measurement.{0} := .origin zero another_zero Prop
def the_distance : Measurement.{0} := .distance_to zero another_zero another_zero Prop Type the_first_relative_position
def the_velocity : Measurement.{0} :=
  .speed zero another_zero another_zero another_zero Prop Type Prop the_distance the_second_relative_position
def a_spinor_appears : Measurement.{0} × Measurement.{0} × Measurement.{0} × Measurement.{0} :=
  (the_distance, the_velocity, the_first_relative_position, the_second_relative_position)

--| Put the four back together.  This is that basis.
theorem the_four_put_back_together_are_the_basis : a_spinor_appears.2.1 = the_basis := rfl

end the_table

def face_down (k : FACT) : FACT := { truth := ¬ k.truth, click := @instDecidableNot _ k.click }

theorem the_opposite_clicks_the_other_way (k : FACT) :
    the_representation.the_click (face_down k) = ! the_representation.the_click k := by
  obtain ⟨t, c⟩ := k
  cases c <;> rfl

section the_natural_and_the_rational_decoded
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| How tall is it?  That is all the reader asks of a Natural.
def how_tall : Natural → Nat
  | .zero _ => 0
  | .number _ _ what_is_under => how_tall what_is_under + 1

--| Deal one back.  Nothing on it but the truth.
def a_natural_this_tall : Nat → Natural
  | 0 => .zero zero
  | this_tall + 1 => .number zero another_zero (a_natural_this_tall this_tall)

theorem dealt_and_read_it_is_as_tall_as_asked : ∀ this_tall : Nat, how_tall (a_natural_this_tall this_tall) = this_tall
  | 0 => rfl
  | this_tall + 1 => by show how_tall (a_natural_this_tall this_tall) + 1 = _; rw [dealt_and_read_it_is_as_tall_as_asked this_tall]

def as_tall_as (this that : Natural) : Prop := how_tall this = how_tall that

--| A Natural, as the reader keeps it, is a natural number.  There and back.  The facts on it are what the reader forgot.
def the_natural_as_read_is_ℕ : Meanings.Correspondence (Quot as_tall_as) Nat where
  there := Quot.lift how_tall (fun _ _ they_are_as_tall => they_are_as_tall)
  back := fun this_tall => Quot.mk as_tall_as (a_natural_this_tall this_tall)
  there_then_back := fun a_natural => Quot.inductionOn a_natural
    (fun a_tape => Quot.sound (dealt_and_read_it_is_as_tall_as_asked (how_tall a_tape)))
  back_then_there := dealt_and_read_it_is_as_tall_as_asked

--| Two Naturals as tall as each other.  One reading.  Not one Natural.
theorem as_tall_and_not_the_same :
    as_tall_as (.zero zero) (.zero (face_down zero)) ∧ Natural.zero zero ≠ Natural.zero (face_down zero) :=
  ⟨rfl, fun they_are_one => by
    have the_facts_are_one : zero = face_down zero := Natural.zero.inj they_are_one
    have the_clicks_are_one := congrArg the_representation.the_click the_facts_are_one
    exact Bool.noConfusion the_clicks_are_one⟩

--| The decoding of the map: write a tape, carry it to a Natural, read it.  The length of the tape.
def as_a_natural : Abstraction → Natural
  | .satire_about a_fact => .zero a_fact
  | .compile a_fact _ the_rest => .number a_fact another_zero (as_a_natural the_rest)
  | .execute _ _ the_rest => as_a_natural the_rest

theorem the_natural_decodes_the_count : ∀ an_abstraction : Abstraction,
    how_tall (as_a_natural an_abstraction) = compute_the_length_of (count_the_symbols_in an_abstraction)
  | .satire_about _ => rfl
  | .compile _ _ the_rest => by
      show how_tall (as_a_natural the_rest) + 1 = compute_the_length_of (count_the_symbols_in the_rest) + 1
      rw [the_natural_decodes_the_count the_rest]
  | .execute _ _ the_rest => the_natural_decodes_the_count the_rest

--| The Number holds the sign.  Ask the fact on top of it.
def the_sign_on : Number → Bool
  | .zero a_fact => the_representation.the_click a_fact
  | .one a_fact _ => the_representation.the_click a_fact

--| The Natural holds the Number, and one bit of its own: is this one taken?
def the_sign_in : Natural → Bool
  | .zero _ => true
  | .number _ a_number _ => the_sign_on a_number
def is_it_taken? : Natural → Bool
  | .zero a_fact => the_representation.the_click a_fact
  | .number a_fact _ _ => the_representation.the_click a_fact

--| One ratio beside another.  Whole numbers over whole numbers, and nothing divided.
def one_ratio_beside_another (this that : Int × Int) : Int × Int := (this.1 * that.2 + that.1 * this.2, this.2 * that.2)
def are_one_ratio (this that : Int × Int) : Prop := this.1 * that.2 = that.1 * this.2

--| What one layer is worth.  Before the slip, its index.  After the slip, one over its index.  Signed.  If it is taken.
def what_a_layer_is_worth (the_slip : FACT) (the_index : Natural) : Int × Int :=
  if is_it_taken? the_index = true then
    (if the_representation.the_click the_slip = true
     then ((if the_sign_in the_index = true then 1 else -1) * (how_tall the_index : Int), 1)
     else ((if the_sign_in the_index = true then 1 else -1), (how_tall the_index : Int)))
  else (0, 1)

--| 1 + 2 + 3 … to the slip.  Then 1/n + 1/(n+1) + …
def decoded : Rational → Int × Int
  | .zero _ => (0, 1)
  | .number the_slip the_index what_is_under => one_ratio_beside_another (what_a_layer_is_worth the_slip the_index) (decoded what_is_under)

--| The sign is where Episode 1 put it.  Two that click false: the order is turned over.  And no such number is under itself.
theorem the_number_holds_the_sign : ∀ (this that : Number),
      (Number.le (.one zero this) (.one zero that) ↔ Number.le this that)
    ∧ (Number.le (.one (face_down zero) this) (.one (face_down zero) that) ↔ ¬ Number.le this that)
    ∧ Number.le (.one (face_down zero) this) (.one zero that)
    ∧ ¬ Number.le (.one zero this) (.one (face_down zero) that) :=
  fun _ _ => ⟨Iff.rfl, Iff.rfl, trivial, fun it_is_under => it_is_under⟩

--| A layer of index q, slipped, taken, held.  Lay it p times.
def so_many_of_one_over (the_index : Nat) : Nat → Rational
  | 0 => .zero zero
  | so_many + 1 => .number (face_down zero) (.number zero another_zero (a_natural_this_tall the_index)) (so_many_of_one_over the_index so_many)

--| Every ratio is found.  p over q, for any p, and any q past nothing.
theorem every_ratio_is_found (the_index : Nat) : ∀ so_many : Nat,
    are_one_ratio (decoded (so_many_of_one_over the_index so_many)) ((so_many : Int), ((the_index + 1 : Nat) : Int))
  | 0 => by show (0 : Int) * _ = _ * 1; simp only [Int.zero_mul, Int.mul_one, Int.natCast_zero]
  | so_many + 1 => by
      have so_far := every_ratio_is_found the_index so_many
      have the_layer : what_a_layer_is_worth (face_down zero) (.number zero another_zero (a_natural_this_tall the_index))
          = (1, ((the_index + 1 : Nat) : Int)) := by
        show (1, ((how_tall (a_natural_this_tall the_index) + 1 : Nat) : Int)) = _
        rw [dealt_and_read_it_is_as_tall_as_asked]
      show are_one_ratio (one_ratio_beside_another (what_a_layer_is_worth _ _) (decoded (so_many_of_one_over the_index so_many))) _
      rw [the_layer]
      unfold are_one_ratio at so_far ⊢
      unfold one_ratio_beside_another
      generalize decoded (so_many_of_one_over the_index so_many) = what_is_under at so_far ⊢
      obtain ⟨over, under⟩ := what_is_under
      show (1 * under + over * ((the_index + 1 : Nat) : Int)) * ((the_index + 1 : Nat) : Int)
            = ((so_many + 1 : Nat) : Int) * (((the_index + 1 : Nat) : Int) * under)
      have so_far' : over * ((the_index + 1 : Nat) : Int) = (so_many : Int) * under := so_far
      rw [so_far', Int.one_mul, Int.natCast_succ so_many, Int.add_mul, Int.add_mul, Int.one_mul,
          Int.mul_assoc, Int.mul_comm under]
      exact Int.add_comm _ _

--| And owed.  Turn the sign over on the Number and the same ratio comes out owed.
theorem one_over_owed : ∀ the_index : Nat,
    decoded (.number (face_down zero) (.number zero (.zero (face_down zero)) (a_natural_this_tall the_index)) (.zero zero))
      = (-1 * 1 + 0 * ((how_tall (a_natural_this_tall the_index) + 1 : Nat) : Int), ((how_tall (a_natural_this_tall the_index) + 1 : Nat) : Int) * 1) :=
  fun _ => rfl

--| Before the slip it counts.  One and two and three is six.
theorem one_and_two_and_three :
    decoded (.number zero (a_natural_this_tall 3) (.number zero (a_natural_this_tall 2) (.number zero (a_natural_this_tall 1) (.zero zero))))
      = (6, 1) := by decide

--| After it, a half and a third: five sixths.
theorem a_half_and_a_third :
    are_one_ratio
      (decoded (.number (face_down zero) (a_natural_this_tall 2) (.number (face_down zero) (a_natural_this_tall 3) (.zero zero))))
      (5, 6) := by
  show (decoded _).1 * 6 = 5 * (decoded _).2
  decide

end the_natural_and_the_rational_decoded

section every_ratio_by_one_over_this_and_one_over_that
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| Take the biggest one-over that fits.  Then the biggest that fits in what is left.  Until nothing is left.
def the_ones_over (patience : Nat) (this_many that_many : Nat) : List Nat :=
  match patience with
  | 0 => []
  | patience + 1 =>
      if this_many = 0 then []
      else ((that_many + this_many - 1) / this_many)
            :: the_ones_over patience (this_many * ((that_many + this_many - 1) / this_many) - that_many)
                                      (that_many * ((that_many + this_many - 1) / this_many))

--| One over this, and one over that, and so on, added up.  Nothing divided.
def added_up : List Nat → Nat × Nat
  | [] => (0, 1)
  | one_over :: the_rest => (1 * (added_up the_rest).2 + (added_up the_rest).1 * one_over, one_over * (added_up the_rest).2)

--| Each one over a bigger number than the last.  No one-over used twice.
def each_bigger_than_the_last : Nat → List Nat → Prop
  | _, [] => True
  | the_last, one_over :: the_rest => the_last < one_over ∧ each_bigger_than_the_last one_over the_rest

theorem the_biggest_that_fits (this_many that_many : Nat) (something : this_many ≠ 0) :
    that_many ≤ this_many * ((that_many + this_many - 1) / this_many)
    ∧ this_many * ((that_many + this_many - 1) / this_many) < that_many + this_many := by
  have it_is_past_nothing : 0 < this_many := Nat.pos_of_ne_zero something
  have not_too_big := Nat.mul_div_le (that_many + this_many - 1) this_many
  have big_enough := Nat.lt_mul_div_succ (that_many + this_many - 1) it_is_past_nothing
  rw [Nat.mul_succ] at big_enough
  generalize this_many * ((that_many + this_many - 1) / this_many) = what_fits at not_too_big big_enough ⊢
  constructor
  · omega
  · omega

--| Added up, they are the ratio.
theorem added_up_they_are_the_ratio : ∀ (patience this_many that_many : Nat), this_many ≤ patience →
    (added_up (the_ones_over patience this_many that_many)).1 * that_many
      = this_many * (added_up (the_ones_over patience this_many that_many)).2
  | 0, this_many, that_many, enough => by
      have nothing : this_many = 0 := by omega
      subst nothing
      show 0 * that_many = 0 * 1
      rw [Nat.zero_mul, Nat.zero_mul]
  | patience + 1, this_many, that_many, enough => by
      unfold the_ones_over
      by_cases nothing : this_many = 0
      · rw [if_pos nothing]; subst nothing
        show 0 * that_many = 0 * 1
        rw [Nat.zero_mul, Nat.zero_mul]
      · rw [if_neg nothing]
        have it_fits := the_biggest_that_fits this_many that_many nothing
        generalize (that_many + this_many - 1) / this_many = one_over at it_fits ⊢
        have fewer_left : this_many * one_over - that_many ≤ patience := by omega
        have so_far := added_up_they_are_the_ratio patience (this_many * one_over - that_many) (that_many * one_over) fewer_left
        show (1 * (added_up (the_ones_over patience (this_many * one_over - that_many) (that_many * one_over))).2
                + (added_up (the_ones_over patience (this_many * one_over - that_many) (that_many * one_over))).1 * one_over) * that_many
              = this_many * (one_over * (added_up (the_ones_over patience (this_many * one_over - that_many) (that_many * one_over))).2)
        generalize added_up (the_ones_over patience (this_many * one_over - that_many) (that_many * one_over)) = what_is_left at so_far ⊢
        obtain ⟨over, under⟩ := what_is_left
        show (1 * under + over * one_over) * that_many = this_many * (one_over * under)
        have so_far' : over * (that_many * one_over) = (this_many * one_over - that_many) * under := so_far
        have the_rest_of_it : over * one_over * that_many = (this_many * one_over - that_many) * under := by
          rw [Nat.mul_assoc, Nat.mul_comm one_over that_many]; exact so_far'
        have back_together : this_many * one_over - that_many + that_many = this_many * one_over := Nat.sub_add_cancel it_fits.1
        calc (1 * under + over * one_over) * that_many
            = under * that_many + over * one_over * that_many := by rw [Nat.one_mul, Nat.add_mul]
          _ = under * that_many + (this_many * one_over - that_many) * under := by rw [the_rest_of_it]
          _ = (this_many * one_over - that_many + that_many) * under := by
                rw [Nat.add_mul, Nat.mul_comm under that_many, Nat.add_comm]
          _ = this_many * one_over * under := by rw [back_together]
          _ = this_many * (one_over * under) := Nat.mul_assoc _ _ _

--| And each is over a bigger number than the last.
theorem each_one_over_is_bigger_than_the_last : ∀ (patience this_many that_many the_last : Nat),
    0 < that_many → this_many ≤ that_many → this_many * the_last < that_many →
    each_bigger_than_the_last the_last (the_ones_over patience this_many that_many)
  | 0, _, _, _, _, _, _ => trivial
  | patience + 1, this_many, that_many, the_last, something_under, a_proper_ratio, past_the_last => by
      unfold the_ones_over
      by_cases nothing : this_many = 0
      · rw [if_pos nothing]; trivial
      · rw [if_neg nothing]
        have it_fits := the_biggest_that_fits this_many that_many nothing
        generalize (that_many + this_many - 1) / this_many = one_over at it_fits ⊢
        have it_is_bigger : the_last < one_over := Nat.lt_of_not_le (fun not_bigger => by
          have := Nat.mul_le_mul_left this_many not_bigger
          omega)
        have one_over_is_something : 0 < one_over := by omega
        refine ⟨it_is_bigger, each_one_over_is_bigger_than_the_last patience _ _ one_over ?_ ?_ ?_⟩
        · exact Nat.mul_pos something_under one_over_is_something
        · have : that_many * 1 ≤ that_many * one_over := Nat.mul_le_mul_left that_many one_over_is_something
          omega
        · have less_is_left : this_many * one_over - that_many < that_many := by omega
          exact Nat.mul_lt_mul_of_lt_of_le less_is_left (Nat.le_refl one_over) one_over_is_something

--| Lay them as layers, past the slip.
def laid_as_layers : List Nat → Rational
  | [] => .zero zero
  | one_over :: the_rest => .number (face_down zero) (a_natural_this_tall one_over) (laid_as_layers the_rest)

theorem a_layer_past_the_slip_is_one_over : ∀ one_over : Nat,
    what_a_layer_is_worth (face_down zero) (a_natural_this_tall one_over) = (1, (one_over : Int))
  | 0 => rfl
  | one_over + 1 => by
      show ((1 : Int), ((how_tall (a_natural_this_tall one_over) + 1 : Nat) : Int)) = _
      rw [dealt_and_read_it_is_as_tall_as_asked]

theorem decoded_the_layers_are_what_was_added_up : ∀ the_ones : List Nat,
    decoded (laid_as_layers the_ones) = (((added_up the_ones).1 : Int), ((added_up the_ones).2 : Int))
  | [] => rfl
  | one_over :: the_rest => by
      show one_ratio_beside_another (what_a_layer_is_worth (face_down zero) (a_natural_this_tall one_over)) (decoded (laid_as_layers the_rest)) = _
      rw [a_layer_past_the_slip_is_one_over, decoded_the_layers_are_what_was_added_up the_rest]
      show ((1 : Int) * ((added_up the_rest).2 : Int) + ((added_up the_rest).1 : Int) * (one_over : Int), (one_over : Int) * ((added_up the_rest).2 : Int))
          = (((1 * (added_up the_rest).2 + (added_up the_rest).1 * one_over : Nat) : Int), ((one_over * (added_up the_rest).2 : Nat) : Int))
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_one]

--| EVERY RATIO UNDER ONE.  One over this and one over that, each over a bigger number than the last, never the same one twice.
theorem every_ratio_under_one_is_found_without_using_one_twice (this_many that_many : Nat)
    (something_under : 0 < that_many) (a_proper_ratio : this_many ≤ that_many) :
    ∃ the_ones : List Nat,
      each_bigger_than_the_last 0 the_ones
      ∧ are_one_ratio (decoded (laid_as_layers the_ones)) ((this_many : Int), (that_many : Int)) := by
  refine ⟨the_ones_over this_many this_many that_many,
    each_one_over_is_bigger_than_the_last this_many this_many that_many 0 something_under a_proper_ratio (by omega), ?_⟩
  rw [decoded_the_layers_are_what_was_added_up]
  show ((added_up (the_ones_over this_many this_many that_many)).1 : Int) * (that_many : Int)
      = (this_many : Int) * ((added_up (the_ones_over this_many this_many that_many)).2 : Int)
  rw [← Int.natCast_mul, ← Int.natCast_mul, added_up_they_are_the_ratio this_many this_many that_many (Nat.le_refl _)]

--| Three quarters is a half and a quarter.  Five sixths, a half and a third.
theorem three_quarters_and_five_sixths :
    the_ones_over 3 3 4 = [2, 4] ∧ the_ones_over 5 5 6 = [2, 3] ∧ the_ones_over 4 4 13 = [4, 18, 468] := by decide

end every_ratio_by_one_over_this_and_one_over_that

namespace the_table
open an_interpretation

theorem the_first_implication_of (the_fact : PhysicalValue → FACT)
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
                         an_interpretation.assume the_bend_in_the_card * another_apparent_fact + an_interpretation.assume descriptive_marks

theorem the_meaning_of_some_arbitrary_implication_is_a_residual_of_some_kind (another_apparent_meaning : an_interpretation) :
    pick_some_meaning (some_arbitrary_implication_of another_apparent_meaning) =
                                                       the_residual_at (pick_some_meaning another_apparent_meaning) := by
  simp only [some_arbitrary_implication_of, the_meaning_of_addition, the_meaning_of_subtraction, the_meaning_of_multiplication,
    the_integral_meaning_of_a_number, the_polynomial_deep_in_the_device.2.1, the_polynomial_deep_in_the_device.2.2.1,
    the_polynomial_deep_in_the_device.2.2.2.1, the_residual_at]
  rfl


--| Assume we are talking about this very program.
def QED_by_RFL   : an_interpretation := an_interpretation.assume ast₀

def reading_peoples_tables : List ((Bool × Bool) × (Bool × Bool)) :=
  [true, false].flatMap fun t0 => [true, false].flatMap fun t1 => [true, false].flatMap fun t2 => [true, false].map fun t3 =>
    ((t0, t1), (t2, t3))
def knowing_what_their_models_were (step : (Bool × Bool) × (Bool × Bool)) : Area := the_proposed_behavior_of_the_device step.1.1 step.1.2
def knowing_what_they_keep (step : (Bool × Bool) × (Bool × Bool)) : Area := the_proposed_behavior_of_the_device step.2.1 step.2.2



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
                                an_arbitrary_logical_term card1 * (- an_interpretation.assume (the_proposed_behavior_of_the_device card3 card2))

--| The game, played once with the whiskey and once without, leaves nothing.
theorem played_once_with_the_whiskey_and_once_without (card2 card3 : Bool) :
    by_propositional_extension (play_the_game true card2 card3 + play_the_game false card2 card3) QED_by_RFL := by
  cases card2 <;> cases card3 <;> decide



def an_apparent_product_of_arbitrary_numbers : Area := the_length_of_the_argument a_spinor_appears.2.1.the_reading * an_exclusive_choice

theorem the_jacobian_free_difference_is_a_polynomial_in_the_proof (y h : an_interpretation) :
    by_propositional_extension (some_arbitrary_implication_of (y + h) - some_arbitrary_implication_of y)
             ((an_interpretation.assume an_apparent_product_of_arbitrary_numbers * y - an_interpretation.assume the_bend_in_the_card) * h + an_interpretation.assume an_exclusive_choice * (h * h)) := by
  rw [metaphorically_speaking_of_course]
  simp only [the_meaning_of_addition, the_meaning_of_subtraction, the_meaning_of_multiplication, the_integral_meaning_of_a_number,
    the_meaning_of_some_arbitrary_implication_is_a_residual_of_some_kind,
    an_apparent_product_of_arbitrary_numbers, the_trick_to_multiplication, describes_a_natural_number,
    the_polynomial_deep_in_the_device.2.1, the_polynomial_deep_in_the_device.2.2.2.1]
  exact the_jacobian_free_difference_is_exact (pick_some_meaning y) (pick_some_meaning h)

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
  the_deviation here there * scale * an_obviously_bent_card.1 < here.2 * there.2 * an_obviously_bent_card.2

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

--| The crossing: Episode 9's first step, on the new card.  It is a first argument, of the type the old first argument has.  The card
--| between dealt the old argument by rfl, and so did the pair.  This one does not: rfl is refused.  That is the other machine.
noncomputable def the_crossing_of_the_number :=
  STEP1_NAME_THE_LEDGER_AND_MARK_IT_WITH_THE_SYMBOL_OF_THE_NOWTRINO TheReadersSeat the_card_of_the_number the_first_card
    a_number_is_distinguished

--| IT'S ALL THE SAME TO LEAN.  Two statements, each holding whenever the other does, are one statement.  Lean does not find
--| this out; it is handed it.  This is the inability to tell them apart, by its own name, and it is all this theorem is.
theorem it_s_all_the_same_to_lean {this_statement that_statement : Prop}
    (a_proof_of_some_kind : this_statement ↔ that_statement) : this_statement = that_statement :=
  propext a_proof_of_some_kind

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
open readers_experience the_representation assembly_instructions «springer-verlag» published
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
    (go_that_way : by_propositional_extension (the_inverse_slope_intercept_formulation y * h + some_arbitrary_implication_of y) QED_by_RFL) :
    by_propositional_extension (some_arbitrary_implication_of (y + h)) (an_interpretation.assume an_exclusive_choice * (h * h)) := by
  have somewhere:= (metaphorically_speaking_of_course _ _).1 (the_residual_could_be_a_pointing_unit_vector y h)
  have somewhere_else := (metaphorically_speaking_of_course _ _).1 go_that_way
  rw [metaphorically_speaking_of_course]
  have nowhere : pick_some_meaning QED_by_RFL = 0 := by decide
  rw [nowhere] at somewhere_else
  simp only [the_meaning_of_addition, the_meaning_of_subtraction, the_meaning_of_multiplication, the_integral_meaning_of_a_number]
       at somewhere somewhere_else ⊢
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
              (a_card.1 * a_card.1 - any_round_trip * a_card.2 * a_card.2) (godel_got_dunked_on a_card)) :=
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
open «springer-verlag» published the_representation assembly_instructions readers_experience the_table
attribute [local instance high] argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15
  argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument32 argument33 argument34 argument35 what_the_reader_figured_out

--| HELD.  The equivalence process of the knower of the experience holds a process, which holds a process, thirty-six deep.
--| Take them out one at a time, from the top.
noncomputable def the_equivalence_process_held := _YOU_THE_READER_.same_difference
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
    (the_last_thirteen_steps_on_the_last_machine.flatten.length + the_fencepost_bug) * a_spinor_appears.2.1.the_reading.length
      = (from_the_inferred_end bent_card).length := rfl

theorem so_the_scale_is_cut_from_the_last_machine :
    all_possible_variables
      = the_free_variable_count
          ^ ((the_last_thirteen_steps_on_the_last_machine.flatten.length + the_fencepost_bug) * a_spinor_appears.2.1.the_reading.length
              - readers_experience.the_macguffin) := by
  rw [lay_out_the_last_thirteen_steps_and_add_the_fencepost]; rfl

--| Lay the last thirteen arguments down.  From the end.  So many of them.
noncomputable def laid_down_from_the_end (so_many : Nat) : List FACT :=
  (the_last_thirteen_steps_on_the_last_machine.reverse.take so_many).flatten

--| How many arguments?  That is the bent card.  Not four tapes that add up.  How many.
theorem the_bent_card_is_how_many_arguments_were_laid_down :
    the_last_thirteen_steps_on_the_last_machine.length = bent_card := rfl

--| Cut where Episode 8 cuts.  What comes off the end is the frame.
theorem the_frame_is_what_the_orbital_data_points_cut_off :
    (laid_down_from_the_end the_orbital_data_points).length = the_dimensions_of_universe := rfl

--| How many, and the frame.  That is the macguffin.  And it is all of them but the fencepost.  Two ways.  One eighteen.
theorem the_macguffin_is_the_arguments_and_the_frame :
      the_last_thirteen_steps_on_the_last_machine.length + (laid_down_from_the_end the_orbital_data_points).length
        = readers_experience.the_macguffin
    ∧ (laid_down_from_the_end (the_last_thirteen_steps_on_the_last_machine.length - the_fencepost_bug)).length
        = readers_experience.the_macguffin
    ∧ (laid_down_from_the_end (the_last_thirteen_steps_on_the_last_machine.length - the_orbital_data_points)).length
        = bent_card := ⟨rfl, rfl, rfl⟩

--| Lay them all down.  Then a fencepost.  By the basis.  Take away the eighteen.  Twenty-four places.
theorem lay_them_down_then_a_fencepost_and_the_scale_is_what_is_left :
    ((laid_down_from_the_end the_last_thirteen_steps_on_the_last_machine.length).length + the_fencepost_bug)
          * a_spinor_appears.2.1.the_reading.length
        - (the_last_thirteen_steps_on_the_last_machine.length + (laid_down_from_the_end the_orbital_data_points).length)
      = the_express_route_station_count := rfl

--| One more at a time, from the end.  Count along.  Five.  Thirteen.  Eighteen.  They are all in there.
theorem laid_down_one_more_at_a_time :
    (List.range 14).map (fun so_many => (laid_down_from_the_end so_many).length)
      = [0, 1, 3, 5, 5, 7, 9, 11, 12, 13, 15, 16, 18, 20] := rfl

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
--| as the computer's (declared).  What is checked.  The device's own facts all click true: every argument, every inference,
--| every proposal.  Handed the knower's fact, the device returns its opposite, built from the knower's own statement by
--| Lean's not, and its click is the other way, whichever way the knower's clicked: the device mints no false fact; the
--| false is the knower's, turned over.  And on rows of the knower's bits the opposite of the diagonal is none of the rows:
--| the diagonal of the reals, one bit at a time.

theorem the_force_is_with_us (k : FACT) :
    the_representation.the_click (face_down k) ≠ the_representation.the_click k := by
  rw [the_opposite_clicks_the_other_way]
  cases the_representation.the_click k <;> decide


end the_opposite_of_the_knowers_bit

section the_bit_and_the_tape
open readers_experience

--| Episode 8 set the argument on a zero.  You hand in yours.  Same slot.
def handed_in (the_knowers_bit : FACT) : Metavariable Closure := .base the_knowers_bit the_only_logical_inconsistency

--| Is yours under ours?  Only if yours says what ours says.
theorem your_bit_against_the_zeroed_out_reading (the_knowers_bit : FACT) :
    (handed_in the_knowers_bit ≤ the_argument_is_consistent) = (the_knowers_bit.truth = zero.truth) := by
  show Metavariable.le _ _ = _
  simp only [handed_in, the_argument_is_consistent, Metavariable.le]

--| One step and you are under it for good.  It is never under you.
theorem under_the_metaphor_and_never_over_it (the_knowers_bit : FACT) :
    handed_in the_knowers_bit ≤ the_metaphor ∧ ¬ (the_metaphor ≤ handed_in the_knowers_bit) := by
  constructor
  · show Metavariable.le _ _
    simp only [handed_in, the_metaphor, Metavariable.le]
  · show ¬ Metavariable.le _ _
    simp only [handed_in, the_metaphor, Metavariable.le]
    exact fun h => h

--| A tape laid on your bit.  This is the last theorem's two arguments, except it is one thing.
def laid_on (the_knowers_bit : FACT) : List FACT → Metavariable Closure
  | [] => handed_in the_knowers_bit
  | a_fact :: the_rest => .step a_fact (laid_on the_knowers_bit the_rest)

--| Read it back: the tape, and then you.
theorem the_tape_and_then_the_bit (the_knowers_bit : FACT) (whatever_is_on_the_tape : List FACT) :
    (laid_on the_knowers_bit whatever_is_on_the_tape).closure = whatever_is_on_the_tape ++ [the_knowers_bit] := by
  induction whatever_is_on_the_tape with
  | nil => rfl
  | cons a_fact the_rest so_far => simp only [laid_on, Metavariable.closure, so_far, List.cons_append]

--| The fencepost.  Count the tape and there is one more.  It is you.
theorem there_is_always_one_more_and_it_is_the_bit (the_knowers_bit : FACT) (whatever_is_on_the_tape : List FACT) :
    (laid_on the_knowers_bit whatever_is_on_the_tape).closure.length = whatever_is_on_the_tape.length + the_fencepost_bug := by
  rw [the_tape_and_then_the_bit]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rfl

--| Two tapes, two bits, one thing each.  Nothing else is in there to tell them apart.
theorem the_tape_and_the_bit_are_all_there_is (this_bit that_bit : FACT) (this_tape that_tape : List FACT)
    (they_read_alike : (laid_on this_bit this_tape).closure = (laid_on that_bit that_tape).closure) :
    laid_on this_bit this_tape = laid_on that_bit that_tape := by
  rw [the_tape_and_then_the_bit, the_tape_and_then_the_bit] at they_read_alike
  have the_same_length : this_tape.length = that_tape.length := by
    have := congrArg List.length they_read_alike
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have apart := List.append_inj they_read_alike the_same_length
  have the_bits : this_bit = that_bit := by
    have := apart.2
    simp only [List.cons.injEq, and_true] at this
    exact this
  rw [apart.1, the_bits]

--| Lean ran something.  You cannot see it.  You can see whether anything came back.
def istrue (the_knowers_bit : FACT) : FACT :=
  { truth := zero.truth ∧ the_knowers_bit.truth, click := @instDecidableAnd _ _ zero.click the_knowers_bit.click }

def isfalse (the_readers_bit the_knowers_bit : FACT) : FACT :=
  { truth := (¬ the_readers_bit.truth) = (¬ the_knowers_bit.truth),
    click := @decidable_of_iff _ (¬ the_readers_bit.truth ↔ ¬ the_knowers_bit.truth) ⟨propext, fun they_are_one => they_are_one ▸ Iff.rfl⟩
               (@instDecidableIff _ _ (@instDecidableNot _ the_readers_bit.click) (@instDecidableNot _ the_knowers_bit.click)) }

def what_lean_is_doing (work_underway : Option ChaitinsNumberSequence) : ChaitinsNumberSequence :=
  .nonhalting zero absence_of_evidence work_underway

def the_one_argument (the_knowers_bit : FACT) : ChaitinsNumberSequence :=
  what_lean_is_doing (some (.halting (istrue the_knowers_bit) absence_of_evidence))

def the_other_argument (the_readers_bit the_knowers_bit : FACT) : ChaitinsNumberSequence :=
  what_lean_is_doing (some (.halting (isfalse the_readers_bit the_knowers_bit) absence_of_evidence))

--| womp womp, still waiting.
def the_logical_argument : ChaitinsNumberSequence := what_lean_is_doing none

--| Two get something back.  One gets nothing.  Count them.
theorem two_get_something_back_and_one_gets_none (the_readers_bit the_knowers_bit : FACT) :
    (the_one_argument the_knowers_bit).unknown = [zero, istrue the_knowers_bit]
    ∧ (the_other_argument the_readers_bit the_knowers_bit).unknown = [zero, isfalse the_readers_bit the_knowers_bit]
    ∧ the_logical_argument.unknown = [zero] := ⟨rfl, rfl, rfl⟩

--| What came back clicks the way you do.  Or the way you and the reader agree.
theorem what_came_back_clicks_as_the_bits_do (the_readers_bit the_knowers_bit : FACT) :
    the_representation.the_click (istrue the_knowers_bit) = the_representation.the_click the_knowers_bit
    ∧ the_representation.the_click (isfalse the_readers_bit the_knowers_bit)
        = (the_representation.the_click the_readers_bit == the_representation.the_click the_knowers_bit) := by
  obtain ⟨_, the_readers_click⟩ := the_readers_bit
  obtain ⟨_, the_knowers_click⟩ := the_knowers_bit
  cases the_readers_click <;> cases the_knowers_click <;> exact ⟨rfl, rfl⟩

--| The reader was given true.  So these are the same click, except there are two.
theorem given_that_it_compiles_the_two_click_alike (the_knowers_bit : FACT) :
    the_representation.the_click (isfalse zero the_knowers_bit) = the_representation.the_click (istrue the_knowers_bit) := by
  obtain ⟨_, the_knowers_click⟩ := the_knowers_bit
  cases the_knowers_click <;> rfl

end the_bit_and_the_tape

section two_circles

--| The quartic is a form on two circles.  The one is t by x.  The other is r by r.
def the_form_on_two_circles (c t this_circle that_circle : Int) : Int :=
  (c - t) * (this_circle * this_circle) - (c + c) * (this_circle * that_circle) + c * (that_circle * that_circle)

--| Hold that one, move this one.  Past the slope: the bent card by the step squared.
theorem fix_that_circle_and_vary_this (c t this_circle that_circle a_step : Int) :
    the_form_on_two_circles c t (this_circle + a_step) that_circle - the_form_on_two_circles c t this_circle that_circle
      = ((c - t) * (this_circle + this_circle) - (c + c) * that_circle) * a_step + (c - t) * (a_step * a_step) := by
  simp only [the_form_on_two_circles, Int.mul_add, Int.add_mul, Int.sub_mul]
  ac_nf
  generalize c * (this_circle * this_circle) = t1
  generalize t * (this_circle * this_circle) = t2
  generalize c * (a_step * this_circle) = t3
  generalize t * (a_step * this_circle) = t4
  generalize c * (a_step * a_step) = t5
  generalize t * (a_step * a_step) = t6
  generalize c * (that_circle * this_circle) = t7
  generalize c * (a_step * that_circle) = t8
  omega

--| Hold this one, move that one.  Past the slope: the weight that clicks by the step squared.
theorem fix_this_circle_and_vary_that (c t this_circle that_circle a_step : Int) :
    the_form_on_two_circles c t this_circle (that_circle + a_step) - the_form_on_two_circles c t this_circle that_circle
      = (c * (that_circle + that_circle) - (c + c) * this_circle) * a_step + c * (a_step * a_step) := by
  simp only [the_form_on_two_circles, Int.mul_add, Int.add_mul, Int.sub_mul]
  ac_nf
  generalize c * (that_circle * that_circle) = t1
  generalize c * (a_step * that_circle) = t3
  generalize c * (a_step * a_step) = t5
  generalize c * (that_circle * this_circle) = t7
  generalize c * (a_step * this_circle) = t8
  omega

--| Move both.  What neither accounts for alone: the two steps, by twice the weight that clicks, owed.
theorem vary_both (c t this_circle that_circle this_step that_step : Int) :
    the_form_on_two_circles c t (this_circle + this_step) (that_circle + that_step)
        - the_form_on_two_circles c t (this_circle + this_step) that_circle
        - the_form_on_two_circles c t this_circle (that_circle + that_step) + the_form_on_two_circles c t this_circle that_circle
      = - ((c + c) * (this_step * that_step)) := by
  simp only [the_form_on_two_circles, Int.mul_add, Int.add_mul, Int.sub_mul]
  ac_nf
  generalize c * (this_circle * this_circle) = a1
  generalize t * (this_circle * this_circle) = a2
  generalize c * (this_circle * this_step) = a3
  generalize t * (this_circle * this_step) = a4
  generalize c * (this_step * this_step) = a5
  generalize t * (this_step * this_step) = a6
  generalize c * (that_circle * that_circle) = b1
  generalize c * (that_circle * that_step) = b2
  generalize c * (that_step * that_step) = b3
  generalize c * (that_circle * this_circle) = m1
  generalize c * (that_circle * this_step) = m2
  generalize c * (that_step * this_circle) = m3
  generalize c * (that_step * this_step) = m4
  omega

--| Where this one stands still, the form by the bent card is the round trip, owed.
theorem where_this_circle_stands_still (c t that_circle : Int) :
    (c - t) * the_form_on_two_circles c t (c * that_circle) ((c - t) * that_circle)
      = - ((c * t) * ((c - t) * that_circle * ((c - t) * that_circle))) := by
  simp only [the_form_on_two_circles, Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  ac_nf
  generalize c * (c * (c * (that_circle * that_circle))) = a
  generalize c * (c * (t * (that_circle * that_circle))) = b
  generalize c * (t * (t * (that_circle * that_circle))) = d
  generalize c * (c * (c * (c * (that_circle * that_circle)))) = e
  generalize c * (c * (c * (t * (that_circle * that_circle)))) = f
  generalize c * (c * (t * (t * (that_circle * that_circle)))) = g
  generalize c * (t * (t * (t * (that_circle * that_circle)))) = h
  omega

--| Where that one stands still the two are one, and the form is the weight that does not click, owed.
theorem where_that_circle_stands_still (c t this_circle : Int) :
    the_form_on_two_circles c t this_circle this_circle = - (t * (this_circle * this_circle)) := by
  simp only [the_form_on_two_circles, Int.add_mul, Int.sub_mul]
  generalize c * (this_circle * this_circle) = a
  generalize t * (this_circle * this_circle) = b
  omega

--| On the device's weights.  Each circle alone; the two together; the two apart.
theorem the_two_circles_on_the_devices_weights :
    the_form_on_two_circles 18 5 1 0 = 13 ∧ the_form_on_two_circles 18 5 0 1 = 18
    ∧ the_form_on_two_circles 18 5 1 1 = -5 ∧ the_form_on_two_circles 18 5 1 (-1) = 67
    ∧ the_form_on_two_circles 18 5 2 2 = -20 := by decide

end two_circles

section what_the_number_means
open readers_experience the_table

--| Five marks.  Each one points at a kind.
def it_is_a_number                  : FACT := IT_COMPILES Sequence (.nil zero)
def it_is_an_index                  : FACT := IT_COMPILES Limit (.nil zero)
def it_is_two_numbers               : FACT := IT_COMPILES Sample (.initial_condition zero (.nil zero))
def it_is_two_different_numbers     : FACT := IT_COMPILES Trial (.hypothesis zero (.initial_condition zero (.nil zero)))
def it_is_two_limits_of_computation : FACT := IT_COMPILES Study (.hypothesis zero)

--| One mark.  This is the coordinate system, except the five say something.
def what_the_number_means : YarnTheory :=
  .fabric it_is_a_number it_is_an_index zero_distance zero_distance zero_distance True True True
    (.fibers it_is_two_numbers zero_distance zero_distance True True (.stokes it_is_two_different_numbers zero_distance True))
    (.stokes it_is_two_limits_of_computation zero_distance True)

--| Read them.  Each says which.
theorem five_marks_and_each_says_which :
    what_the_number_means.gauss
        = [it_is_a_number, it_is_an_index, it_is_two_numbers, it_is_two_different_numbers, it_is_two_limits_of_computation]
    ∧ it_is_a_number.truth = Nonempty Sequence ∧ it_is_an_index.truth = Nonempty Limit ∧ it_is_two_numbers.truth = Nonempty Sample
    ∧ it_is_two_different_numbers.truth = Nonempty Trial ∧ it_is_two_limits_of_computation.truth = Nonempty Study :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

--| Count them.  The fencepost.
theorem counted_it_is_the_fencepost :
    what_the_number_means.gauss.length = the_coordinate_system.gauss.length
    ∧ the_length_of_the_argument what_the_number_means.gauss = throw_the_second an_obviously_bent_card := ⟨rfl, rfl⟩

--| Ask if it is true.  Five of the one truth.  What each said is gone.
theorem asked_only_whether_it_is_true_the_five_are_the_one : what_the_number_means.gauss = the_coordinate_system.gauss := by
  have the_one_truth : ∀ a_fact : FACT, a_fact.truth → a_fact = zero :=
    fun a_fact it_holds => two_facts_that_are_true_are_one_fact a_fact zero it_holds (@of_decide_eq_true _ zero.click rfl)
  show [it_is_a_number, it_is_an_index, it_is_two_numbers, it_is_two_different_numbers, it_is_two_limits_of_computation]
        = [zero, zero, zero, zero, zero]
  rw [the_one_truth it_is_a_number ⟨.nil zero⟩, the_one_truth it_is_an_index ⟨.nil zero⟩,
    the_one_truth it_is_two_numbers ⟨.initial_condition zero (.nil zero)⟩,
    the_one_truth it_is_two_different_numbers ⟨.hypothesis zero (.initial_condition zero (.nil zero))⟩,
    the_one_truth it_is_two_limits_of_computation ⟨.hypothesis zero⟩]

end what_the_number_means

section think_about_it_like_this
open readers_experience the_table

--| What you compiled, you ran.  What you ran, you compiled.
def consider_a_metaphor_about : Abstraction → Abstraction
  | .satire_about a_fact                 => .satire_about a_fact
  | .compile a_fact from_an_encoding_of the_rest_of_the_argument =>
                                                .execute a_fact from_an_encoding_of (consider_a_metaphor_about the_rest_of_the_argument)
  | .execute a_fact demonstrating_the_consistency_of the_rest_of_the_argument =>
                                                .compile a_fact demonstrating_the_consistency_of (consider_a_metaphor_about the_rest_of_the_argument)

--| Think about it like this.  Now like that.  Nothing moved.
theorem correctly_reinterpret_the_metaphor_to_understand_the_meaning_of : ∀ possible_interpretation,
    consider_a_metaphor_about (consider_a_metaphor_about possible_interpretation) = possible_interpretation
  | .satire_about _ => rfl
  | .compile _ _ the_rest_of_the_argument => by simp only [consider_a_metaphor_about, correctly_reinterpret_the_metaphor_to_understand_the_meaning_of]
  | .execute _ _ the_rest_of_the_argument => by simp only [consider_a_metaphor_about, correctly_reinterpret_the_metaphor_to_understand_the_meaning_of]

--| The time it took is now the length of it.
theorem how_much_longer_do_we_wait_for: ∀ arguments,
    compute_the_length_of (count_the_symbols_in (consider_a_metaphor_about arguments))
      = compute_the_so_called_execution_time_of arguments
  | .satire_about _ => rfl
  | .compile _ _ the_rest_of_the_argument => by
    show compute_the_length_of (count_the_symbols_in (consider_a_metaphor_about the_rest_of_the_argument)) =
                                                                           compute_the_so_called_execution_time_of the_rest_of_the_argument
    exact how_much_longer_do_we_wait_for the_rest_of_the_argument
  | .execute _ _ the_rest_of_the_logic => by
    show compute_the_length_of (count_the_symbols_in (consider_a_metaphor_about the_rest_of_the_logic)) + 1
          = compute_the_so_called_execution_time_of the_rest_of_the_logic + 1
    rw [how_much_longer_do_we_wait_for the_rest_of_the_logic]

--| What you watched happen is a mark on the page.  The same mark.  Two zeros in it.
theorem the_abstraction_of_an_abstraction_of : ∀ a_fact an_encoding the_rest_of_the_argument,
    count_the_symbols_in (consider_a_metaphor_about (.execute a_fact an_encoding the_rest_of_the_argument))
      = Area.dt zero another_zero (count_the_symbols_in (consider_a_metaphor_about the_rest_of_the_argument)) :=
  fun _ _ _ => rfl --| The throw

def the_maximum_amount_of_bullshit_in_the_device (truth_itself : List FACT) : Area :=
  count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about truth_itself))

abbrev absolutely_nothing : List FACT := []

--| Does the mere act of writing symbols down in order automagically imply the Yang-Mills interpretation of the electron?
theorem pure_bullshit :
    the_maximum_amount_of_bullshit_in_the_device = the_length_of_the_argument := by
  have rapt_attention : ∀ (the_middle_card : Abstraction) (the_knowers_observations : List FACT),
      count_the_symbols_in (watch_that_closely the_middle_card the_knowers_observations) = count_the_symbols_in the_middle_card := by
    intro _ as_the_bent_card
    induction as_the_bent_card with
    | nil => rfl
    | cons _ _ the_rest_of_the_argument => exact the_rest_of_the_argument
  have whackjob_theory_about : ∀ ordered_sets_of_detections_of_presents : List FACT,
      count_the_symbols_in (consider_a_metaphor_about (write_this_down ordered_sets_of_detections_of_presents)) =
                                                                           count_the_symbols_in (write_this_down absolutely_nothing) := by
    intro ordered_sets_of_detection_of_presents
    induction ordered_sets_of_detection_of_presents with
    | nil => rfl
    | cons _ _ the_rest_of_the_data => exact the_rest_of_the_data --| Flourish!

  have another_whackjob_theory : ∀ (ordered_sets_of detections_of_presents : List FACT),
      count_the_symbols_in (consider_a_metaphor_about (watch_that_closely (write_this_down ordered_sets_of) detections_of_presents))
                                                                       = count_the_symbols_in (write_this_down detections_of_presents) := by
    intro ordered_lists of_what_happened
    induction of_what_happened with
    | nil => exact whackjob_theory_about ordered_lists
    | cons _ the_rest so_far =>
      exact (the_abstraction_of_an_abstraction_of zero δδxᵢ _).trans (congrArg (Area.dt zero another_zero) so_far)

  funext another_implication_of_FACT_Truth
  show count_the_symbols_in (consider_a_metaphor_about (watch_that_closely (write_this_down another_implication_of_FACT_Truth) another_implication_of_FACT_Truth))
        = count_the_symbols_in (watch_that_closely (write_this_down another_implication_of_FACT_Truth) another_implication_of_FACT_Truth)
  rw [another_whackjob_theory, rapt_attention]


theorem the_five_are_the_same_thought_about_like_this :
      bent_card.fencepost                                     Area the_maximum_amount_of_bullshit_in_the_device = an_obviously_bent_card
    ∧ bent_card.the_exact_Taylor_series_degree                Area the_maximum_amount_of_bullshit_in_the_device = an_exclusive_choice
    ∧ bent_card.the_length_of_the_path_from_here_to_there     Area the_maximum_amount_of_bullshit_in_the_device = descriptive_marks
    ∧ bent_card.the_measurement_degrees_of_freedom            Area the_maximum_amount_of_bullshit_in_the_device = the_bend_in_the_card
    ∧ bent_card.the_device_as_linear_operator_mapped_identity Area the_maximum_amount_of_bullshit_in_the_device = the_planted_values := by
  rw [pure_bullshit]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩ --| Ta Da!

end think_about_it_like_this

section the_click_of_one_abstraction_on_another
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| Written down, it says true.  Watched, it says false.  At the bottom, ask the fact.
def what_the_top_card_says : Abstraction → Bool
  | .satire_about a_fact => the_representation.the_click a_fact
  | .compile _ _ _ => true
  | .execute _ _ _ => false

--| The knower's bit xor the reader's bit.  Three ways you get the question back.  One way you get nothing.
def does_this_click_with_that? (the_readers the_knowers : Abstraction) : Option Prop :=
  if do_these_click? (what_the_top_card_says the_readers) (what_the_top_card_says the_knowers)
  then some ((what_the_top_card_says the_knowers ^^ what_the_top_card_says the_readers) = true) else none

--| Three click and one does not.  You have seen this table.  This is that table.
theorem three_come_back_and_one_gets_none : ∀ this_fact this_encoding the_rest_of_this that_fact that_encoding the_rest_of_that,
      does_this_click_with_that? (.compile this_fact this_encoding the_rest_of_this) (.compile that_fact that_encoding the_rest_of_that)
        = some ((true ^^ true) = true)
    ∧ does_this_click_with_that? (.execute this_fact this_encoding the_rest_of_this) (.execute that_fact that_encoding the_rest_of_that)
        = some ((false ^^ false) = true)
    ∧ does_this_click_with_that? (.execute this_fact this_encoding the_rest_of_this) (.compile that_fact that_encoding the_rest_of_that)
        = some ((true ^^ false) = true)
    ∧ does_this_click_with_that? (.compile this_fact this_encoding the_rest_of_this) (.execute that_fact that_encoding the_rest_of_that)
        = none :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

--| Of the three that come back, two agree and one does not.  The one that does not is the only one that holds.
theorem what_came_back_holds_once :
    ¬ ((true ^^ true) = true) ∧ ¬ ((false ^^ false) = true) ∧ ((true ^^ false) = true) := by decide

--| It costs less to disagree one way of writing it.  That way gets nothing back.
theorem it_costs_less_to_disagree_one_way :
    the_arm_weight true false < the_arm_weight false true
      ∧ do_these_click? true false = false ∧ do_these_click? false true = true := by decide

--| The whackjob theory against QED.  Same Area.  Ask one way and it clicks.  Ask the other way.  Nothing.
theorem the_whackjob_theory_is_qed_mod_representation : ∀ (a_fact : FACT) (the_rest_of_the_tape : List FACT),
      count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest_of_the_tape)))
        = count_the_symbols_in (what_this_could_mean_about (a_fact :: the_rest_of_the_tape))
    ∧ does_this_click_with_that? (what_this_could_mean_about (a_fact :: the_rest_of_the_tape))
          (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest_of_the_tape)))
        = some ((true ^^ false) = true)
    ∧ does_this_click_with_that? (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest_of_the_tape)))
          (what_this_could_mean_about (a_fact :: the_rest_of_the_tape))
        = none :=
  fun a_fact the_rest_of_the_tape => ⟨congrFun pure_bullshit (a_fact :: the_rest_of_the_tape), rfl, rfl⟩

--| Ask anything of itself.  Something always comes back.  It never holds.
theorem asked_of_itself_something_comes_back_and_it_never_holds : ∀ an_abstraction : Abstraction,
    does_this_click_with_that? an_abstraction an_abstraction
        = some ((what_the_top_card_says an_abstraction ^^ what_the_top_card_says an_abstraction) = true)
      ∧ ¬ ((what_the_top_card_says an_abstraction ^^ what_the_top_card_says an_abstraction) = true) := by
  intro an_abstraction
  have the_same_card_clicks : ∀ a_bit : Bool, do_these_click? a_bit a_bit = true ∧ (a_bit ^^ a_bit) = false := by decide
  have this_one := the_same_card_clicks (what_the_top_card_says an_abstraction)
  constructor
  · show (if do_these_click? _ _ = true then _ else none) = _
    rw [this_one.1]; rfl
  · rw [this_one.2]; exact Bool.noConfusion

--| Consider both as metaphors and you have only changed seats.
theorem considered_as_metaphors_they_have_changed_seats :
    ∀ this_fact this_encoding the_rest_of_this that_fact that_encoding the_rest_of_that,
      does_this_click_with_that? (consider_a_metaphor_about (.compile this_fact this_encoding the_rest_of_this))
                                  (consider_a_metaphor_about (.execute that_fact that_encoding the_rest_of_that))
        = does_this_click_with_that? (.execute that_fact that_encoding the_rest_of_that) (.compile this_fact this_encoding the_rest_of_this)
    ∧ does_this_click_with_that? (consider_a_metaphor_about (.execute this_fact this_encoding the_rest_of_this))
                                  (consider_a_metaphor_about (.compile that_fact that_encoding the_rest_of_that))
        = does_this_click_with_that? (.compile that_fact that_encoding the_rest_of_that) (.execute this_fact this_encoding the_rest_of_this) :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl⟩

--| Walk down the tape.  At every card, ask it of the card under it.  Count the times nothing comes back.
def the_times_nothing_came_back_walking_down : Abstraction → Nat
  | .satire_about _ => 0
  | .compile a_fact an_encoding the_rest =>
      the_times_nothing_came_back_walking_down the_rest
        + (if (does_this_click_with_that? (.compile a_fact an_encoding the_rest) the_rest).isNone then 1 else 0)
  | .execute a_fact an_encoding the_rest =>
      the_times_nothing_came_back_walking_down the_rest
        + (if (does_this_click_with_that? (.execute a_fact an_encoding the_rest) the_rest).isNone then 1 else 0)

--| What you watched always gets an answer.
theorem what_is_watched_always_gets_something_back : ∀ a_fact an_encoding (the_rest : Abstraction),
    (does_this_click_with_that? (.execute a_fact an_encoding the_rest) the_rest).isNone = false := by
  intro _ _ the_rest
  show (if do_these_click? false (what_the_top_card_says the_rest) = true then _ else none : Option Prop).isNone = false
  cases what_the_top_card_says the_rest <;> rfl

--| Walk down what was written.  Every card answers.
theorem walking_down_what_was_written : ∀ the_tape : List FACT,
    the_times_nothing_came_back_walking_down (write_this_down the_tape) = 0
  | [] => rfl
  | [_] => rfl
  | _ :: a_fact :: the_rest => by
      show the_times_nothing_came_back_walking_down (write_this_down (a_fact :: the_rest)) + 0 = 0
      rw [walking_down_what_was_written (a_fact :: the_rest)]

--| Watching adds no silence.
theorem watching_adds_no_silence : ∀ (the_middle_card : Abstraction) (the_tape : List FACT),
    the_times_nothing_came_back_walking_down (watch_that_closely the_middle_card the_tape)
      = the_times_nothing_came_back_walking_down the_middle_card
  | _, [] => rfl
  | the_middle_card, _ :: the_rest => by
      show the_times_nothing_came_back_walking_down (watch_that_closely the_middle_card the_rest)
            + (if (does_this_click_with_that? (.execute zero δδxᵢ (watch_that_closely the_middle_card the_rest)) (watch_that_closely the_middle_card the_rest)).isNone then 1 else 0)
          = _
      rw [what_is_watched_always_gets_something_back, watching_adds_no_silence the_middle_card the_rest]; rfl

--| So walk down the hand you were dealt.  Every card answers.  The seam too.
theorem walking_down_the_readers_hand (the_tape : List FACT) :
    the_times_nothing_came_back_walking_down (what_this_could_mean_about the_tape) = 0 := by
  show the_times_nothing_came_back_walking_down (watch_that_closely (write_this_down the_tape) the_tape) = 0
  rw [watching_adds_no_silence, walking_down_what_was_written]

--| The whackjob theory, by itself.  Every card answers.
theorem walking_down_what_was_written_considered : ∀ the_tape : List FACT,
    the_times_nothing_came_back_walking_down (consider_a_metaphor_about (write_this_down the_tape)) = 0
  | [] => rfl
  | _ :: the_rest => by
      show the_times_nothing_came_back_walking_down (consider_a_metaphor_about (write_this_down the_rest))
            + (if (does_this_click_with_that? (.execute zero δδxᵢ (consider_a_metaphor_about (write_this_down the_rest))) (consider_a_metaphor_about (write_this_down the_rest))).isNone then 1 else 0) = 0
      rw [what_is_watched_always_gets_something_back, walking_down_what_was_written_considered the_rest]; rfl

--| Now walk down the metaphor.  Nothing comes back exactly once.  At the seam.  However long the tape.
theorem walking_down_the_metaphor : ∀ (a_fact another_fact : FACT) (written the_tape : List FACT),
    the_times_nothing_came_back_walking_down
        (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: written)) (another_fact :: the_tape))) = 1
  | a_fact, _, written, [] => by
      show the_times_nothing_came_back_walking_down (consider_a_metaphor_about (write_this_down (a_fact :: written))) + 1 = 1
      rw [walking_down_what_was_written_considered]
  | a_fact, _, written, yet_another :: the_rest => by
      show the_times_nothing_came_back_walking_down
              (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: written)) (yet_another :: the_rest))) + 0 = 1
      exact walking_down_the_metaphor a_fact yet_another written the_rest

end the_click_of_one_abstraction_on_another

section sounds_like_a_theory_of_orbital_dynamics
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table
universe orbit

--| A card.  A path.  Maybe a question comes back.
def sounds_like_a_theory_of_orbital_dynamics := Abstraction → SpaceTimePath.{orbit} → Option Prop

--| What you wrote down came out of somewhere.  What you watched went in.  This is that tape, except it is a path.
def what_the_tape_looks_like_from_orbit : Abstraction → SpaceTimePath.{orbit}
  | .satire_about a_fact       => .einstein a_fact
  | .compile a_fact _ the_rest => .whitehole a_fact (ULift.{orbit} Sum) (what_the_tape_looks_like_from_orbit the_rest)
  | .execute a_fact _ the_rest =>
      .blackhole a_fact.truth (ULift.{orbit+1} (Abstraction → Abstraction)) (what_the_tape_looks_like_from_orbit the_rest)

--| A white hole says true.  A black hole says false.  Anything holding a fact, ask the fact.
def what_the_path_begins_with : SpaceTimePath.{orbit} → Bool
  | .einstein a_fact           => the_representation.the_click a_fact
  | .whitehole _ _ _           => true
  | .blackhole _ _ _           => false
  | .geodesic a_fact _ _ _ _ _ => the_representation.the_click a_fact

--| Where the path forks, ask both ways.  Anywhere else it is the same four arms.  Three click.
def a_theory_of_orbital_dynamics : sounds_like_a_theory_of_orbital_dynamics.{orbit}
  | a_card, .geodesic _ _ _ _ now after =>
      match a_theory_of_orbital_dynamics a_card now, a_theory_of_orbital_dynamics a_card after with
      | some this, some that => some (this ∧ that)
      | _, _ => none
  | a_card, a_path =>
      if do_these_click? (what_the_top_card_says a_card) (what_the_path_begins_with a_path)
      then some (what_the_tape_looks_like_from_orbit a_card ≤ a_path) else none

--| Written on a white hole.  Watched on a black hole.  Watched on a white hole.  Written on a black hole: nothing.
theorem three_orbits_close_and_one_does_not : ∀ this_fact that_fact an_encoding the_rest_of_this the_rest_of_that,
      a_theory_of_orbital_dynamics.{orbit} (.compile this_fact an_encoding the_rest_of_this)
          (what_the_tape_looks_like_from_orbit (.compile that_fact an_encoding the_rest_of_that))
        = some (what_the_tape_looks_like_from_orbit.{orbit} (.compile this_fact an_encoding the_rest_of_this)
                  ≤ what_the_tape_looks_like_from_orbit (.compile that_fact an_encoding the_rest_of_that))
    ∧ a_theory_of_orbital_dynamics.{orbit} (.execute this_fact an_encoding the_rest_of_this)
          (what_the_tape_looks_like_from_orbit (.execute that_fact an_encoding the_rest_of_that))
        = some (what_the_tape_looks_like_from_orbit.{orbit} (.execute this_fact an_encoding the_rest_of_this)
                  ≤ what_the_tape_looks_like_from_orbit (.execute that_fact an_encoding the_rest_of_that))
    ∧ a_theory_of_orbital_dynamics.{orbit} (.execute this_fact an_encoding the_rest_of_this)
          (what_the_tape_looks_like_from_orbit (.compile that_fact an_encoding the_rest_of_that))
        = some (what_the_tape_looks_like_from_orbit.{orbit} (.execute this_fact an_encoding the_rest_of_this)
                  ≤ what_the_tape_looks_like_from_orbit (.compile that_fact an_encoding the_rest_of_that))
    ∧ a_theory_of_orbital_dynamics.{orbit} (.compile this_fact an_encoding the_rest_of_this)
          (what_the_tape_looks_like_from_orbit (.execute that_fact an_encoding the_rest_of_that))
        = none :=
  fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

--| The nowtrino's own path forks: a white hole one way, a black hole the other.  Written gets nothing.  Watched gets both.
theorem on_the_nowtrinos_own_path : ∀ a_fact an_encoding the_rest,
      a_theory_of_orbital_dynamics.{0} (.compile a_fact an_encoding the_rest) the_nowtrino_path = none
    ∧ (a_theory_of_orbital_dynamics.{0} (.execute a_fact an_encoding the_rest) the_nowtrino_path).isSome = true :=
  fun _ _ _ => ⟨rfl, rfl⟩

end sounds_like_a_theory_of_orbital_dynamics

section three_questions_and_a_variation
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

def what_the_top_card_holds : Abstraction → FACT
  | .satire_about a_fact => a_fact
  | .compile a_fact _ _  => a_fact
  | .execute a_fact _ _  => a_fact

--| One path.  Two paths.  Three paths.  This is that tape, except it is yarn.
def what_the_tape_looks_like_as_yarn : Abstraction → YarnTheory.{0,0,0,0,0,0}
  | .satire_about a_fact => .stokes a_fact (.einstein a_fact) a_fact.truth
  | .compile a_fact an_encoding the_rest =>
      .fibers a_fact (what_the_tape_looks_like_from_orbit (.compile a_fact an_encoding the_rest))
                     (what_the_tape_looks_like_from_orbit the_rest)
              a_fact.truth a_fact.truth (what_the_tape_looks_like_as_yarn the_rest)
  | .execute a_fact an_encoding the_rest =>
      .fabric a_fact a_fact (what_the_tape_looks_like_from_orbit (.execute a_fact an_encoding the_rest))
                            (what_the_tape_looks_like_from_orbit the_rest)
                            (what_the_tape_looks_like_from_orbit (consider_a_metaphor_about the_rest))
              a_fact.truth a_fact.truth a_fact.truth
              (what_the_tape_looks_like_as_yarn the_rest) (what_the_tape_looks_like_as_yarn the_rest)

--| A yarn begins on a fact.  Ask the fact.
def what_the_yarn_begins_with : YarnTheory.{0,0,0,0,0,0} → Bool
  | .stokes a_fact _ _               => the_representation.the_click a_fact
  | .fibers a_fact _ _ _ _ _         => the_representation.the_click a_fact
  | .fabric a_fact _ _ _ _ _ _ _ _ _ => the_representation.the_click a_fact

--| A card.  A yarn.  Maybe a question comes back.
def sounds_like_a_yarn : Abstraction → YarnTheory.{0,0,0,0,0,0} → Option Prop :=
  fun a_card a_yarn =>
    if do_these_click? (what_the_top_card_says a_card) (what_the_yarn_begins_with a_yarn)
    then some (what_the_tape_looks_like_as_yarn a_card ≤ a_yarn) else none

--| Three questions.  Count what comes back.  One is Newton's.  Two is Gateaux's.  Three is Frechet's.  None is none.
def the_variation_of (a_card an_abstraction : Abstraction) (a_yarn : YarnTheory.{0,0,0,0,0,0}) (a_path : SpaceTimePath.{0}) :
    Option Variation :=
  let the_gospel := Gospel.the_proof (what_the_top_card_holds a_card).truth
  match does_this_click_with_that? a_card an_abstraction, sounds_like_a_yarn a_card a_yarn,
        a_theory_of_orbital_dynamics.{0} a_card a_path with
  | some this, some that, some the_other =>
      some (.the_frechet the_gospel this that the_other
              (.the_gateaux the_gospel this that (.the_newton the_gospel this)) (.the_newton the_gospel this))
  | some this, some that, none | some this, none, some that | none, some this, some that =>
      some (.the_gateaux the_gospel this that (.the_newton the_gospel this))
  | some this, none, none | none, some this, none | none, none, some this => some (.the_newton the_gospel this)
  | none, none, none => none

--| The reader's card against the knower's tape, three ways at once.
def this_against_that (the_readers the_knowers : Abstraction) : Option Variation :=
  the_variation_of the_readers the_knowers
    (what_the_tape_looks_like_as_yarn the_knowers) (what_the_tape_looks_like_from_orbit the_knowers)

def how_many_questions_came_back : Option Variation → Nat
  | some a_variation => a_variation.newton.length
  | none             => 0

--| Three.  Three.  Three.  One.  You have seen this table.
theorem three_come_back_whole_and_one_comes_back_newtons : ∀ (a_fact : FACT) (the_rest : List FACT),
      how_many_questions_came_back
          (this_against_that (what_this_could_mean_about (a_fact :: the_rest)) (what_this_could_mean_about (a_fact :: the_rest))) = 3
    ∧ how_many_questions_came_back
          (this_against_that (what_this_could_mean_about (a_fact :: the_rest))
            (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))) = 3
    ∧ how_many_questions_came_back
          (this_against_that (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))
            (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))) = 3
    ∧ how_many_questions_came_back
          (this_against_that (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))
            (what_this_could_mean_about (a_fact :: the_rest))) = 1 :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

--| And if the yarn starts on a card face down, the written card gets no variation at all.
theorem with_the_yarn_face_down_there_is_no_variation : ∀ (a_fact : FACT) (the_rest : List FACT),
    (the_variation_of (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))
        (what_this_could_mean_about (a_fact :: the_rest))
        (.stokes (face_down zero) zero_distance True)
        (what_the_tape_looks_like_from_orbit (what_this_could_mean_about (a_fact :: the_rest)))).isNone = true :=
  fun _ _ => rfl

end three_questions_and_a_variation

section the_path_is_a_computation
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table
universe orbit

--| One computation and then another.
def and_then : Computation → Computation → Computation
  | .program a_fact a_study, what_comes_next => .compute a_fact a_study a_study what_comes_next
  | .compute a_fact an_input an_output the_rest, what_comes_next => .compute a_fact an_input an_output (and_then the_rest what_comes_next)

--| One after the other.
theorem and_then_elaborates_one_after_the_other : ∀ this that : Computation,
    (and_then this that).elaborate = this.elaborate ++ that.elaborate
  | .program _ _, _ => rfl
  | .compute a_fact _ _ the_rest, that => by
      show a_fact :: (and_then the_rest that).elaborate = a_fact :: (the_rest.elaborate ++ that.elaborate)
      rw [and_then_elaborates_one_after_the_other the_rest that]

--| The path is a computation.  A black hole has no fact to give it.  So it gives it nothing.
def the_path_is_a_computation : SpaceTimePath.{orbit} → Computation
  | .einstein a_fact => .program a_fact (.hypothesis a_fact)
  | .whitehole a_fact _ the_rest => .compute a_fact (.hypothesis a_fact) (.hypothesis a_fact) (the_path_is_a_computation the_rest)
  | .blackhole _ _ the_rest => the_path_is_a_computation the_rest
  | .geodesic a_fact _ _ _ now after =>
      .compute a_fact (.hypothesis a_fact) (.hypothesis a_fact) (and_then (the_path_is_a_computation now) (the_path_is_a_computation after))

--| Read it as a computation.  Read it as a path.  The same facts.  The same order.
theorem elaborated_the_computation_is_the_path : ∀ a_path : SpaceTimePath.{orbit},
    (the_path_is_a_computation a_path).elaborate = a_path.stokes
  | .einstein _ => rfl
  | .whitehole a_fact _ the_rest => by
      show a_fact :: (the_path_is_a_computation the_rest).elaborate = a_fact :: the_rest.stokes
      rw [elaborated_the_computation_is_the_path the_rest]
  | .blackhole _ _ the_rest => elaborated_the_computation_is_the_path the_rest
  | .geodesic a_fact _ _ _ now after => by
      show a_fact :: (and_then (the_path_is_a_computation now) (the_path_is_a_computation after)).elaborate = a_fact :: (now.stokes ++ after.stokes)
      rw [and_then_elaborates_one_after_the_other, elaborated_the_computation_is_the_path now, elaborated_the_computation_is_the_path after]

--| So the tape computes.  By way of the path.
def what_the_tape_computes (an_abstraction : Abstraction) : Computation :=
  the_path_is_a_computation.{0} (what_the_tape_looks_like_from_orbit an_abstraction)

--| Only what was written computes.  And the bottom.
theorem the_computation_is_as_long_as_what_was_written_and_one : ∀ an_abstraction : Abstraction,
    (what_the_tape_computes an_abstraction).elaborate.length = compute_the_length_of (count_the_symbols_in an_abstraction) + 1
  | .satire_about _ => rfl
  | .compile a_fact _ the_rest => by
      show (a_fact :: (what_the_tape_computes the_rest).elaborate).length = compute_the_length_of (count_the_symbols_in the_rest) + 1 + 1
      rw [List.length_cons, the_computation_is_as_long_as_what_was_written_and_one the_rest]
  | .execute _ _ the_rest => the_computation_is_as_long_as_what_was_written_and_one the_rest

--| The hand and its metaphor compute just as long.  It was pure bullshit.
theorem the_hand_and_its_metaphor_compute_as_long (the_tape : List FACT) :
      (what_the_tape_computes (what_this_could_mean_about the_tape)).elaborate.length = the_tape.length + 1
    ∧ (what_the_tape_computes (consider_a_metaphor_about (what_this_could_mean_about the_tape))).elaborate.length = the_tape.length + 1 := by
  have it_was_pure_bullshit : count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about the_tape))
      = the_length_of_the_argument the_tape := congrFun pure_bullshit the_tape
  constructor
  · rw [the_computation_is_as_long_as_what_was_written_and_one]
    show compute_the_length_of (the_length_of_the_argument the_tape) + 1 = _
    rw [describes_a_natural_number]
  · rw [the_computation_is_as_long_as_what_was_written_and_one, it_was_pure_bullshit,
        describes_a_natural_number]
--| The nowtrino's own path, forks and all.
theorem the_nowtrinos_path_is_a_computation :
    (the_path_is_a_computation.{0} the_nowtrino_path).elaborate = the_nowtrino_path.stokes :=
  elaborated_the_computation_is_the_path _

end the_path_is_a_computation

section a_sophism_of_four_turns
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| An arm is the reader's bit and the knower's.  Change them over.  Turn one over.
def a_quarter_turn_of_the_arm (the_arm : Bool × Bool) : Bool × Bool := (!the_arm.2, the_arm.1)

def the_arm_turned : Nat → Bool × Bool → Bool × Bool
  | 0, the_arm => the_arm
  | quarters + 1, the_arm => a_quarter_turn_of_the_arm (the_arm_turned quarters the_arm)

--| Round in four.  Three places click.  The three quarter place does not.
theorem round_in_four_and_three_quarters_does_not_click :
      the_arm_turned 1 (true, true) = (false, true) ∧ the_arm_turned 2 (true, true) = (false, false)
    ∧ the_arm_turned 3 (true, true) = (true, false) ∧ the_arm_turned 4 (true, true) = (true, true)
    ∧ do_these_click? false true = true ∧ do_these_click? false false = true
    ∧ do_these_click? true true = true ∧ do_these_click? true false = false := by decide

theorem four_quarters_is_where_you_started : ∀ (whole_turns : Nat) (the_arm : Bool × Bool),
    the_arm_turned (4 * whole_turns) the_arm = the_arm
  | 0, _ => rfl
  | whole_turns + 1, the_arm => by
      show a_quarter_turn_of_the_arm (a_quarter_turn_of_the_arm (a_quarter_turn_of_the_arm (a_quarter_turn_of_the_arm
              (the_arm_turned (4 * whole_turns) the_arm)))) = the_arm
      rw [four_quarters_is_where_you_started whole_turns the_arm]
      cases the_arm with
      | mk this that => cases this <;> cases that <;> rfl

--| A quarter.  A half.  One.  Two.  Keep doubling.  You never land on the one that does not click.
theorem doubling_never_lands_on_three_quarters : ∀ (doublings : Nat) (the_arm : Bool × Bool),
    the_arm_turned (2 ^ (doublings + 2)) the_arm = the_arm := by
  intro doublings the_arm
  have four_of_them : 2 ^ (doublings + 2) = 4 * 2 ^ doublings := by rw [Nat.pow_add, Nat.mul_comm]
  rw [four_of_them]; exact four_quarters_is_where_you_started _ _

def what_the_study_is_of : Study → FACT
  | .hypothesis a_fact => a_fact
  | .book_of_records a_fact _ _ => a_fact

def the_study_turned_over : Study → Study
  | .hypothesis a_fact => .hypothesis (face_down a_fact)
  | .book_of_records a_fact a_trial the_rest => .book_of_records (face_down a_fact) a_trial the_rest

--| Change them over.  Turn one over.  That is a quarter turn.
def a_quarter_turn_of (this_and_that : Study × Study) : Study × Study := (the_study_turned_over this_and_that.2, this_and_that.1)

def turned_by : Nat → Study × Study → Study × Study
  | 0, this_and_that => this_and_that
  | quarters + 1, this_and_that => a_quarter_turn_of (turned_by quarters this_and_that)

--| Where it clicks, the computation halted on a fact.  Where it does not, womp womp.
def what_came_back_from (this_and_that : Study × Study) : ChaitinsNumberSequence :=
  if do_these_click? (the_representation.the_click (what_the_study_is_of this_and_that.1))
                     (the_representation.the_click (what_the_study_is_of this_and_that.2))
  then what_lean_is_doing (some (.halting (what_the_study_is_of this_and_that.1) absence_of_evidence))
  else the_logical_argument

--| a + (turn) b.  A quarter.  A half.  One.  And the one you have to infer.
def a_sophism_about (this that : Study) : Sophism.{0} :=
  .dimension (what_the_study_is_of this) (what_came_back_from (turned_by 3 (this, that))) Computation
    (.dimension (what_the_study_is_of this) (what_came_back_from (turned_by 4 (this, that))) Computation
      (.dimension (what_the_study_is_of this) (what_came_back_from (turned_by 2 (this, that))) Computation
        (.dimension (what_the_study_is_of this) (what_came_back_from (turned_by 1 (this, that))) Computation
          (.origin (what_the_study_is_of this) (what_came_back_from (this, that)) Computation))))

--| Computation → Sophism: off the step on top.
def the_turns_out_of : Computation → Sophism.{0}
  | .program _ a_study => a_sophism_about a_study a_study
  | .compute _ an_input an_output _ => a_sophism_about an_input an_output

def what_each_term_holds : Sophism.{0} → List Nat
  | .origin _ what_came_back _ => [what_came_back.unknown.length]
  | .dimension _ what_came_back _ the_rest => what_came_back.unknown.length :: what_each_term_holds the_rest

--| Three turns halt on a fact.  The one you infer is still waiting.  Off any tape you wrote.
theorem three_turns_halt_and_one_is_still_waiting : ∀ (a_fact : FACT) (the_rest : List FACT),
    what_each_term_holds (the_turns_out_of (what_the_tape_computes (write_this_down (a_fact :: the_rest)))) = [1, 2, 2, 2, 2] :=
  fun _ _ => rfl

--| Five terms.  Count them.
theorem a_sophism_is_five_terms : ∀ (a_fact : FACT) (the_rest : List FACT),
    (the_turns_out_of (what_the_tape_computes (write_this_down (a_fact :: the_rest)))).taylor_expansion.length = 5 :=
  fun _ _ => rfl

--| Turn it all the way round.  It clicks as it did.  It says not not.
theorem after_a_whole_turn_it_clicks_as_it_did_and_says_not_not : ∀ a_fact : FACT,
      the_representation.the_click (what_the_study_is_of (turned_by 4 (Study.hypothesis a_fact, Study.hypothesis a_fact)).1)
        = the_representation.the_click a_fact
    ∧ what_the_study_is_of (turned_by 4 (Study.hypothesis a_fact, Study.hypothesis a_fact)).1 = face_down (face_down a_fact) := by
  intro a_fact
  refine ⟨?_, rfl⟩
  show the_representation.the_click (face_down (face_down a_fact)) = _
  rw [the_opposite_clicks_the_other_way, the_opposite_clicks_the_other_way, Bool.not_not]

--| The same four turns, laid on whatever is under them.
def the_four_turns_laid_on (this that : Study) (what_is_under : Sophism.{0}) : Sophism.{0} :=
  .dimension (what_the_study_is_of this) (what_came_back_from (turned_by 3 (this, that))) Computation
    (.dimension (what_the_study_is_of this) (what_came_back_from (turned_by 4 (this, that))) Computation
      (.dimension (what_the_study_is_of this) (what_came_back_from (turned_by 2 (this, that))) Computation
        (.dimension (what_the_study_is_of this) (what_came_back_from (turned_by 1 (this, that))) Computation what_is_under)))

--| Every step of the computation, turned.  Not only the one on top.
def the_turns_out_of_all_of : Computation → Sophism.{0}
  | .program _ a_study => a_sophism_about a_study a_study
  | .compute _ an_input an_output the_rest => the_four_turns_laid_on an_input an_output (the_turns_out_of_all_of the_rest)

--| A computation exactly this long, with nothing on it but the truth.
def a_computation_this_long : Area → Computation
  | .tree _ => .program zero (.hypothesis zero)
  | .dt _ _ the_rest => .compute zero (.hypothesis zero) (.hypothesis zero) (a_computation_this_long the_rest)

--| What you wrote computes as long as you wrote.
theorem what_was_written_computes_as_long_as_it_is : ∀ the_tape : List FACT,
    what_the_tape_computes (write_this_down the_tape) = a_computation_this_long (count_the_symbols_in (write_this_down the_tape))
  | [] => rfl
  | _ :: the_rest => by
      show Computation.compute zero (.hypothesis zero) (.hypothesis zero) (what_the_tape_computes (write_this_down the_rest))
            = .compute zero (.hypothesis zero) (.hypothesis zero) (a_computation_this_long (count_the_symbols_in (write_this_down the_rest)))
      rw [what_was_written_computes_as_long_as_it_is the_rest]

--| Watching computes nothing.
theorem watching_computes_nothing : ∀ (the_middle_card : Abstraction) (the_tape : List FACT),
    what_the_tape_computes (watch_that_closely the_middle_card the_tape) = what_the_tape_computes the_middle_card
  | _, [] => rfl
  | the_middle_card, _ :: the_rest => watching_computes_nothing the_middle_card the_rest

--| So the hand computes as long as its count.
theorem the_hand_computes_as_long_as_its_count (the_tape : List FACT) :
    what_the_tape_computes (what_this_could_mean_about the_tape) = a_computation_this_long (the_length_of_the_argument the_tape) := by
  show what_the_tape_computes (watch_that_closely (write_this_down the_tape) the_tape)
        = a_computation_this_long (count_the_symbols_in (watch_that_closely (write_this_down the_tape) the_tape))
  rw [watching_computes_nothing, the_proof_is_a_list_of_symbols_all_true, what_was_written_computes_as_long_as_it_is]

--| The whackjob theory computes nothing either.  As long as its count.  Which is nothing.
theorem the_whackjob_theory_computes_as_long_as_its_count : ∀ the_tape : List FACT,
    what_the_tape_computes (consider_a_metaphor_about (write_this_down the_tape))
      = a_computation_this_long (count_the_symbols_in (consider_a_metaphor_about (write_this_down the_tape)))
  | [] => rfl
  | _ :: the_rest => the_whackjob_theory_computes_as_long_as_its_count the_rest

--| And the metaphor computes as long as its count.
theorem the_metaphor_computes_as_long_as_its_count : ∀ written the_tape : List FACT,
    what_the_tape_computes (consider_a_metaphor_about (watch_that_closely (write_this_down written) the_tape))
      = a_computation_this_long (count_the_symbols_in (consider_a_metaphor_about (watch_that_closely (write_this_down written) the_tape)))
  | written, [] => the_whackjob_theory_computes_as_long_as_its_count written
  | written, _ :: the_rest => by
      show Computation.compute zero (.hypothesis zero) (.hypothesis zero)
              (what_the_tape_computes (consider_a_metaphor_about (watch_that_closely (write_this_down written) the_rest)))
            = .compute zero (.hypothesis zero) (.hypothesis zero)
              (a_computation_this_long (count_the_symbols_in (consider_a_metaphor_about (watch_that_closely (write_this_down written) the_rest))))
      rw [the_metaphor_computes_as_long_as_its_count written the_rest]

--| The hand and its metaphor are one computation.  Not as long as each other.  The same one.  It was pure bullshit.
theorem the_hand_and_its_metaphor_are_one_computation (the_tape : List FACT) :
    what_the_tape_computes (consider_a_metaphor_about (what_this_could_mean_about the_tape))
      = what_the_tape_computes (what_this_could_mean_about the_tape) := by
  rw [the_hand_computes_as_long_as_its_count]
  show what_the_tape_computes (consider_a_metaphor_about (watch_that_closely (write_this_down the_tape) the_tape)) = _
  rw [the_metaphor_computes_as_long_as_its_count]
  show a_computation_this_long (the_maximum_amount_of_bullshit_in_the_device the_tape) = _
  rw [pure_bullshit]

--| So they are one sophism.  Every turn of every step.
theorem the_hand_and_its_metaphor_are_one_sophism (the_tape : List FACT) :
    the_turns_out_of_all_of (what_the_tape_computes (consider_a_metaphor_about (what_this_could_mean_about the_tape)))
      = the_turns_out_of_all_of (what_the_tape_computes (what_this_could_mean_about the_tape)) := by
  rw [the_hand_and_its_metaphor_are_one_computation]

--| Four turns a step, and five at the bottom.
theorem four_terms_a_cell_and_five : ∀ an_area : Area,
    (the_turns_out_of_all_of (a_computation_this_long an_area)).taylor_expansion.length = 4 * compute_the_length_of an_area + 5
  | .tree _ => rfl
  | .dt _ _ the_rest => by
      show ((the_turns_out_of_all_of (a_computation_this_long the_rest)).taylor_expansion.length + 1 + 1 + 1 + 1) = 4 * (compute_the_length_of the_rest + 1) + 5
      rw [four_terms_a_cell_and_five the_rest]; omega

--| Off the reader's hand: four turns for every fact on the tape, and five.
theorem the_hands_sophism_is_four_a_fact_and_five (the_tape : List FACT) :
    (the_turns_out_of_all_of (what_the_tape_computes (what_this_could_mean_about the_tape))).taylor_expansion.length
      = 4 * the_tape.length + 5 := by
  rw [the_hand_computes_as_long_as_its_count, four_terms_a_cell_and_five, describes_a_natural_number]

end a_sophism_of_four_turns

section the_metaphor_put_into_the_machine
open «springer-verlag» published the_representation assembly_instructions readers_experience the_table
attribute [local instance high] argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15
  argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument32 argument33 argument34 argument35 what_the_reader_figured_out

--| The machine has a slot that says Abstraction → Abstraction.  Literally.  The ladder left it empty.
theorem the_machines_own_mapping_does_nothing : ∀ an_abstraction : Abstraction,
    the_mathematical_process.mapping an_abstraction = an_abstraction := fun _ => rfl

--| So put the metaphor in it.
noncomputable def the_mathematical_process_considered : type_of% the_mathematical_process_held :=
  { compiled_process := the_compiled_process
    mapping := consider_a_metaphor_about }

--| Um.  Yeah.  Do the thing that makes PRESENTs.
theorem to_calculate_is_to_consider_a_metaphor : ∀ an_abstraction : Abstraction,
    the_mathematical_process_considered.calculate? an_abstraction = consider_a_metaphor_about an_abstraction := fun _ => rfl

--| Map it.  Then calculate.  That is two.  And two is the mapping the ladder wrote: nothing.
theorem the_two_is_the_mapping_the_ladder_wrote : ∀ an_abstraction : Abstraction,
    the_mathematical_process_considered.calculate? (the_mathematical_process_considered.mapping an_abstraction)
      = the_mathematical_process.mapping an_abstraction := by
  intro an_abstraction
  show consider_a_metaphor_about (consider_a_metaphor_about an_abstraction) = an_abstraction
  exact correctly_reinterpret_the_metaphor_to_understand_the_meaning_of an_abstraction

--| Once is not nothing.  Ask what the machine made of the hand, of the hand.  Nothing comes back.  On the tape or from orbit.
theorem once_is_the_one_that_does_not_click : ∀ (a_fact : FACT) (the_rest : List FACT),
      does_this_click_with_that? (the_mathematical_process_considered.mapping (what_this_could_mean_about (a_fact :: the_rest)))
          (what_this_could_mean_about (a_fact :: the_rest)) = none
    ∧ a_theory_of_orbital_dynamics.{0} (the_mathematical_process_considered.mapping (what_this_could_mean_about (a_fact :: the_rest)))
          (what_the_tape_looks_like_from_orbit (what_this_could_mean_about (a_fact :: the_rest))) = none
    ∧ the_mathematical_process_considered.mapping (what_this_could_mean_about (a_fact :: the_rest))
          ≠ the_mathematical_process.mapping (what_this_could_mean_about (a_fact :: the_rest)) :=
  fun _ _ => ⟨rfl, rfl, fun they_are_one => Abstraction.noConfusion they_are_one⟩

--| And the count cannot tell the machine you made from the machine you were dealt.  It was pure bullshit.
theorem the_count_cannot_tell_the_two_machines_apart (the_tape : List FACT) :
    count_the_symbols_in (the_mathematical_process_considered.mapping (what_this_could_mean_about the_tape))
      = count_the_symbols_in (the_mathematical_process.mapping (what_this_could_mean_about the_tape)) :=
  congrFun pure_bullshit the_tape

--| What each machine makes of a tape.  The one you made.  The one you were dealt.
noncomputable def what_the_machine_you_made_makes_of : Abstraction → Abstraction := the_mathematical_process_considered.mapping
noncomputable def what_the_machine_you_were_dealt_makes_of : Abstraction → Abstraction := the_mathematical_process.mapping

--| Twice through the machine you made is once through the machine you were dealt.
theorem twice_through_yours_is_once_through_theirs : ∀ an_abstraction : Abstraction,
    what_the_machine_you_made_makes_of (what_the_machine_you_made_makes_of an_abstraction)
      = what_the_machine_you_were_dealt_makes_of an_abstraction :=
  the_two_is_the_mapping_the_ladder_wrote

end the_metaphor_put_into_the_machine

section three_mappings_and_a_quarter_turn
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| Episode 7 wrote this one in the slot.  The top card.  Only the top card.
def the_mapping_episode_seven_wrote : Abstraction → Abstraction
  | .satire_about finite_element_analysis => .satire_about finite_element_analysis
  | .compile a_fact an_encoding the_rest => .execute a_fact an_encoding the_rest
  | .execute a_fact an_encoding the_rest => .compile a_fact an_encoding the_rest

--| Twice and nothing moved.
theorem episode_sevens_mapping_twice_is_nothing : ∀ an_abstraction : Abstraction,
    the_mapping_episode_seven_wrote (the_mapping_episode_seven_wrote an_abstraction) = an_abstraction
  | .satire_about _ => rfl
  | .compile _ _ _ => rfl
  | .execute _ _ _ => rfl

--| This one the count can see.  One cell more on the hand.  One cell fewer on its metaphor.  There is your fencepost.
theorem the_count_sees_episode_sevens_mapping_by_one_cell : ∀ (a_fact : FACT) (the_rest : List FACT),
      count_the_symbols_in (the_mapping_episode_seven_wrote (what_this_could_mean_about (a_fact :: the_rest)))
        = .dt zero another_zero (the_length_of_the_argument (a_fact :: the_rest))
    ∧ Area.dt zero another_zero
          (count_the_symbols_in (the_mapping_episode_seven_wrote (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))))
        = count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))) :=
  fun _ _ => ⟨rfl, rfl⟩

--| One card on the bottom, and Episode 7's is the metaphor.
theorem on_one_card_episode_sevens_mapping_is_the_metaphor : ∀ (this_fact that_fact : FACT) (an_encoding : Encoding),
    the_mapping_episode_seven_wrote (.compile this_fact an_encoding (.satire_about that_fact))
      = consider_a_metaphor_about (.compile this_fact an_encoding (.satire_about that_fact)) := fun _ _ _ => rfl

--| Abstraction → Abstraction first.  Change them over.  Consider one as a metaphor.  That is the quarter turn.
def a_quarter_turn_of_the_two (this_and_that : Abstraction × Abstraction) : Abstraction × Abstraction :=
  (consider_a_metaphor_about this_and_that.2, this_and_that.1)

def the_two_turned : Nat → Abstraction × Abstraction → Abstraction × Abstraction
  | 0, this_and_that => this_and_that
  | quarters + 1, this_and_that => a_quarter_turn_of_the_two (the_two_turned quarters this_and_that)

--| Four of them and nothing moved.  Not "clicks as it did".  Nothing moved.
theorem four_quarter_turns_of_the_two_and_nothing_moved (this_and_that : Abstraction × Abstraction) :
    the_two_turned 4 this_and_that = this_and_that := by
  show ((consider_a_metaphor_about (consider_a_metaphor_about this_and_that.1)),
        (consider_a_metaphor_about (consider_a_metaphor_about this_and_that.2))) = this_and_that
  rw [correctly_reinterpret_the_metaphor_to_understand_the_meaning_of, correctly_reinterpret_the_metaphor_to_understand_the_meaning_of]

--| Start with QED against QED.  A quarter: the hand against QED.  A half: the hand against the hand.
--| Three quarters: QED against the hand.  Nothing comes back.
theorem round_the_two_go_and_at_three_quarters_nothing_comes_back : ∀ (a_fact : FACT) (the_rest : List FACT),
      (does_this_click_with_that?
          (the_two_turned 0 (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)),
                             consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))).1
          (the_two_turned 0 (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)),
                             consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))).2).isSome = true
    ∧ (does_this_click_with_that?
          (the_two_turned 1 (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)),
                             consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))).1
          (the_two_turned 1 (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)),
                             consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))).2).isSome = true
    ∧ (does_this_click_with_that?
          (the_two_turned 2 (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)),
                             consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))).1
          (the_two_turned 2 (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)),
                             consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))).2).isSome = true
    ∧ (does_this_click_with_that?
          (the_two_turned 3 (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)),
                             consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))).1
          (the_two_turned 3 (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)),
                             consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))).2) = none :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

--| And the count never saw any of it.  Every one of the eight is the length of the argument.  It was pure bullshit.
theorem the_count_does_not_see_the_turn (the_tape : List FACT) : ∀ quarters : Nat, quarters < 4 →
      count_the_symbols_in (the_two_turned quarters (consider_a_metaphor_about (what_this_could_mean_about the_tape),
                                                     consider_a_metaphor_about (what_this_could_mean_about the_tape))).1
        = the_length_of_the_argument the_tape
    ∧ count_the_symbols_in (the_two_turned quarters (consider_a_metaphor_about (what_this_could_mean_about the_tape),
                                                     consider_a_metaphor_about (what_this_could_mean_about the_tape))).2
        = the_length_of_the_argument the_tape := by
  have it_was_pure_bullshit : count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about the_tape))
      = the_length_of_the_argument the_tape := congrFun pure_bullshit the_tape
  have and_back : count_the_symbols_in (consider_a_metaphor_about (consider_a_metaphor_about (what_this_could_mean_about the_tape)))
      = the_length_of_the_argument the_tape := by
    rw [correctly_reinterpret_the_metaphor_to_understand_the_meaning_of]; rfl
  intro quarters fewer_than_four
  match quarters, fewer_than_four with
  | 0, _ => exact ⟨it_was_pure_bullshit, it_was_pure_bullshit⟩
  | 1, _ => exact ⟨and_back, it_was_pure_bullshit⟩
  | 2, _ => exact ⟨and_back, and_back⟩
  | 3, _ => refine ⟨?_, and_back⟩
            show count_the_symbols_in (consider_a_metaphor_about (consider_a_metaphor_about (consider_a_metaphor_about (what_this_could_mean_about the_tape)))) = _
            rw [correctly_reinterpret_the_metaphor_to_understand_the_meaning_of]; exact it_was_pure_bullshit

end three_mappings_and_a_quarter_turn

section the_comparison_of_two_products
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| a × b.  What was written by what was watched.
def as_a_product (an_abstraction : Abstraction) : Product :=
  .mul (what_the_top_card_holds an_abstraction)
       (.zero True (count_the_symbols_in an_abstraction))
       (.zero True (count_the_symbols_in (consider_a_metaphor_about an_abstraction)))
       (.origin (what_the_top_card_holds an_abstraction))

--| What you wrote is not past itself.
theorem what_was_written_is_under_itself : ∀ the_tape : List FACT,
    Area.le (count_the_symbols_in (write_this_down the_tape)) (count_the_symbols_in (write_this_down the_tape))
  | [] => by simp [write_this_down, count_the_symbols_in, carefully_chosen_variable_names, ast₀, Area.le]
  | _ :: the_rest => by
      have under := what_was_written_is_under_itself the_rest
      show Area.le (.dt zero another_zero (count_the_symbols_in (write_this_down the_rest))) (.dt zero another_zero (count_the_symbols_in (write_this_down the_rest)))
      unfold Area.le
      exact ⟨by simp [another_zero, LE.le, Number.le], under⟩

--| Nor is the hand.
theorem the_hands_count_is_under_itself (the_tape : List FACT) :
    Area.le (the_length_of_the_argument the_tape) (the_length_of_the_argument the_tape) := by
  show Area.le (count_the_symbols_in (watch_that_closely (write_this_down the_tape) the_tape)) (count_the_symbols_in (watch_that_closely (write_this_down the_tape) the_tape))
  rw [the_proof_is_a_list_of_symbols_all_true]; exact what_was_written_is_under_itself the_tape

--| (a × b) ≤ (c × d).  And (c × d) ≤ (a × b).  The facts agree, so it DOESN'T MATTER.  It was pure bullshit.
theorem the_hand_and_its_metaphor_compare_both_ways (a_fact : FACT) (the_rest : List FACT) :
    Product.le (as_a_product (what_this_could_mean_about (a_fact :: the_rest)))
               (as_a_product (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))))
  ∧ Product.le (as_a_product (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))))
               (as_a_product (what_this_could_mean_about (a_fact :: the_rest))) := by
  have it_was_pure_bullshit : count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))
      = the_length_of_the_argument (a_fact :: the_rest) := congrFun pure_bullshit (a_fact :: the_rest)
  have under := the_hands_count_is_under_itself (a_fact :: the_rest)
  constructor
  · refine Or.inl ⟨rfl, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · show Area.le (the_length_of_the_argument (a_fact :: the_rest)) (count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))))
      rw [it_was_pure_bullshit]; exact under
    · show Area.le (count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))))
                   (count_the_symbols_in (consider_a_metaphor_about (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))))
      rw [correctly_reinterpret_the_metaphor_to_understand_the_meaning_of, it_was_pure_bullshit]; exact under
  · refine Or.inl ⟨rfl, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · show Area.le (count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))) (the_length_of_the_argument (a_fact :: the_rest))
      rw [it_was_pure_bullshit]; exact under
    · show Area.le (count_the_symbols_in (consider_a_metaphor_about (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))))
                   (count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))))
      rw [correctly_reinterpret_the_metaphor_to_understand_the_meaning_of, it_was_pure_bullshit]; exact under

end the_comparison_of_two_products

section as_far_as_the_tape_answers
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| Each card asks the tape under it.  Where nothing comes back, the work underway is none.
def as_far_as_it_answers : Abstraction → ChaitinsNumberSequence
  | .satire_about a_fact => .halting a_fact absence_of_evidence
  | .compile a_fact an_encoding the_rest =>
      .nonhalting a_fact absence_of_evidence
        (if (does_this_click_with_that? (.compile a_fact an_encoding the_rest) the_rest).isSome
         then some (as_far_as_it_answers the_rest) else none)
  | .execute a_fact an_encoding the_rest =>
      .nonhalting a_fact absence_of_evidence
        (if (does_this_click_with_that? (.execute a_fact an_encoding the_rest) the_rest).isSome
         then some (as_far_as_it_answers the_rest) else none)

--| What you watched always answers.
theorem watched_answers : ∀ a_fact an_encoding (the_rest : Abstraction),
    (does_this_click_with_that? (.execute a_fact an_encoding the_rest) the_rest).isSome = true := by
  intro _ _ the_rest
  show (if do_these_click? false (what_the_top_card_says the_rest) = true then _ else none : Option Prop).isSome = true
  cases what_the_top_card_says the_rest <;> rfl

--| What you wrote reads back, and the bottom.
theorem written_reads_back : ∀ the_tape : List FACT,
    (as_far_as_it_answers (write_this_down the_tape)).unknown.length = the_tape.length + 1
  | [] => rfl
  | [_] => rfl
  | _ :: a_fact :: the_rest => by
      show (zero :: (as_far_as_it_answers (write_this_down (a_fact :: the_rest))).unknown).length = _
      rw [List.length_cons, written_reads_back (a_fact :: the_rest)]; rfl

--| Watching reads back too.
theorem watching_reads_back : ∀ (the_middle_card : Abstraction) (the_tape : List FACT),
    (as_far_as_it_answers (watch_that_closely the_middle_card the_tape)).unknown.length
      = (as_far_as_it_answers the_middle_card).unknown.length + the_tape.length
  | _, [] => rfl
  | the_middle_card, _ :: the_rest => by
      have answered := watched_answers zero δδxᵢ (watch_that_closely the_middle_card the_rest)
      show (ChaitinsNumberSequence.nonhalting zero absence_of_evidence
              (if (does_this_click_with_that? (.execute zero δδxᵢ (watch_that_closely the_middle_card the_rest)) (watch_that_closely the_middle_card the_rest)).isSome
               then some (as_far_as_it_answers (watch_that_closely the_middle_card the_rest)) else none)).unknown.length = _
      rw [answered]
      show (zero :: (as_far_as_it_answers (watch_that_closely the_middle_card the_rest)).unknown).length = _
      rw [List.length_cons, watching_reads_back the_middle_card the_rest, List.length_cons]; rfl

--| The hand reads back all the way down.  Twice the tape and the fencepost.
theorem the_hand_reads_back_everything (the_tape : List FACT) :
    (as_far_as_it_answers (what_this_could_mean_about the_tape)).unknown.length = the_tape.length + the_tape.length + 1 := by
  show (as_far_as_it_answers (watch_that_closely (write_this_down the_tape) the_tape)).unknown.length = _
  rw [watching_reads_back, written_reads_back]; omega

--| The metaphor reads back the tape and stops.  Womp womp.
theorem the_metaphor_reads_back_the_tape_and_no_more : ∀ (a_fact another_fact : FACT) (written the_tape : List FACT),
    (as_far_as_it_answers
        (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: written)) (another_fact :: the_tape)))).unknown.length
      = (another_fact :: the_tape).length
  | _, _, _, [] => rfl
  | a_fact, _, written, yet_another :: the_rest => by
      show (zero :: (as_far_as_it_answers
              (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: written)) (yet_another :: the_rest)))).unknown).length = _
      rw [List.length_cons, the_metaphor_reads_back_the_tape_and_no_more a_fact yet_another written the_rest]; rfl


end as_far_as_the_tape_answers

section knowledge_and_truth_are_the_matrix
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| Knowledge.  Two kinds of it.  So four ways to set one against another.  Three can hold.  One is False.  Written that way.
theorem knowledge_has_three_arms_and_a_dead_one : ∀ (this that : Prop) (a_fact : FACT) (the_rest : Knowledge),
      (Knowledge.le (.jarjar this) (.jarjar that) ↔ this = that)
    ∧ (Knowledge.le (.jarjar this) (.ledger that a_fact the_rest) ↔ True)
    ∧ (Knowledge.le (.ledger this a_fact the_rest) (.jarjar that) ↔ False) := by
  intro this that a_fact the_rest
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Knowledge.le]

--| Gospel.  The same four ways.  Three ask that they agree.  One asks that they do not.
theorem gospel_has_three_arms_and_one_turned_over : ∀ (this that : Prop) (what_we_know : Knowledge) (the_rest : Gospel),
      (Gospel.le (.the_proof this) (.the_proof that) ↔ this = that)
    ∧ (Gospel.le (.the_proof this) (.we_understand_that what_we_know that the_rest) ↔ this = that)
    ∧ (Gospel.le (.we_understand_that what_we_know this the_rest) (.the_proof that) ↔ this ≠ that) := by
  intro this that what_we_know the_rest
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Gospel.le]

--| Truth.  The same again.
theorem truth_has_three_arms_and_one_turned_over : ∀ (this that : Prop) (the_good_news : Gospel) (the_rest : Truth),
      (Truth.le (.logically this) (.logically that) ↔ this = that)
    ∧ (Truth.le (.logically this) (.but the_good_news that the_rest) ↔ this = that)
    ∧ (Truth.le (.but the_good_news this the_rest) (.logically that) ↔ this ≠ that) := by
  intro this that the_good_news the_rest
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Truth.le]

--| Which kind of Knowledge is it?  The kind with a fact in it says true.
def is_there_a_fact_in_it? : Knowledge → Bool
  | .jarjar _ => false
  | .ledger _ _ _ => true

--| This is the table of clicks.  Not like it.  This is it.  Where the table does not click, Knowledge is False.
theorem knowledge_is_the_table_of_clicks : ∀ this that : Knowledge,
    do_these_click? (is_there_a_fact_in_it? this) (is_there_a_fact_in_it? that) = false → ¬ Knowledge.le this that
  | .jarjar _, .jarjar _ => fun it_clicks => Bool.noConfusion it_clicks
  | .jarjar _, .ledger _ _ _ => fun it_clicks => Bool.noConfusion it_clicks
  | .ledger _ _ _, .ledger _ _ _ => fun it_clicks => Bool.noConfusion it_clicks
  | .ledger this a_fact the_rest, .jarjar that => fun _ => (knowledge_has_three_arms_and_a_dead_one this that a_fact the_rest).2.2.mp

--| The dead arm in Knowledge.  The same arm in Truth, turned over: say true and false, and it holds.
theorem the_dead_arm_and_the_arm_turned_over : ∀ (a_fact : FACT) (what_we_know : Knowledge) (the_good_news : Gospel) (the_rest : Truth),
      ¬ Knowledge.le (.ledger True a_fact what_we_know) (.jarjar False)
    ∧ Truth.le (.but the_good_news True the_rest) (.logically False)
    ∧ ¬ Truth.le (.but the_good_news True the_rest) (.logically True) := by
  intro a_fact what_we_know the_good_news the_rest
  refine ⟨(knowledge_has_three_arms_and_a_dead_one True False a_fact what_we_know).2.2.mp,
          (truth_has_three_arms_and_one_turned_over True False the_good_news the_rest).2.2.mpr ?_,
          fun it_holds => (truth_has_three_arms_and_one_turned_over True True the_good_news the_rest).2.2.mp it_holds rfl⟩
  intro they_are_one
  exact they_are_one ▸ trivial

end knowledge_and_truth_are_the_matrix

section a_sum_is_one_list_after_another
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| Walk up the tape.  Every card adds its fact, the count with it and the count without it.
def as_a_sum : Abstraction → Sum
  | .satire_about a_fact => .zero a_fact.truth ast₀
  | .compile a_fact an_encoding the_rest =>
      .add a_fact (count_the_symbols_in (.compile a_fact an_encoding the_rest)) (count_the_symbols_in the_rest) (as_a_sum the_rest)
  | .execute a_fact an_encoding the_rest =>
      .add a_fact (count_the_symbols_in (.execute a_fact an_encoding the_rest)) (count_the_symbols_in the_rest) (as_a_sum the_rest)

--| What you wrote, added up: a truth for every mark, and one for the bottom.
theorem what_was_written_adds_up_to_its_marks : ∀ the_tape : List FACT,
    (as_a_sum (write_this_down the_tape)).euclid = List.replicate the_tape.length zero ++ [FACT.Truth]
  | [] => rfl
  | _ :: the_rest => by
      show zero :: (as_a_sum (write_this_down the_rest)).euclid = zero :: (List.replicate the_rest.length zero ++ [FACT.Truth])
      rw [what_was_written_adds_up_to_its_marks the_rest]

--| Watch a tape on top of anything.  The sum is the one list and then the other.  That is all adding is.
theorem a_sum_is_one_list_after_another : ∀ (the_middle_card : Abstraction) (the_tape : List FACT),
    (as_a_sum (watch_that_closely the_middle_card the_tape)).euclid
      = List.replicate the_tape.length zero ++ (as_a_sum the_middle_card).euclid
  | _, [] => rfl
  | the_middle_card, _ :: the_rest => by
      show zero :: (as_a_sum (watch_that_closely the_middle_card the_rest)).euclid
            = zero :: (List.replicate the_rest.length zero ++ (as_a_sum the_middle_card).euclid)
      rw [a_sum_is_one_list_after_another the_middle_card the_rest]

--| The hand, added up: what you watched, then what you wrote, then the bottom.
theorem the_hand_adds_up_to_two_tapes_and_the_bottom (the_tape : List FACT) :
    (as_a_sum (what_this_could_mean_about the_tape)).euclid
      = List.replicate the_tape.length zero ++ (List.replicate the_tape.length zero ++ [FACT.Truth]) := by
  show (as_a_sum (watch_that_closely (write_this_down the_tape) the_tape)).euclid = _
  rw [a_sum_is_one_list_after_another, what_was_written_adds_up_to_its_marks]

--| Consider it as a metaphor.  The sum does not notice.  Adding never asked which was written and which was watched.
theorem the_sum_does_not_notice_the_metaphor : ∀ an_abstraction : Abstraction,
    (as_a_sum (consider_a_metaphor_about an_abstraction)).euclid = (as_a_sum an_abstraction).euclid
  | .satire_about _ => rfl
  | .compile a_fact _ the_rest => by
      show a_fact :: (as_a_sum (consider_a_metaphor_about the_rest)).euclid = a_fact :: (as_a_sum the_rest).euclid
      rw [the_sum_does_not_notice_the_metaphor the_rest]
  | .execute a_fact _ the_rest => by
      show a_fact :: (as_a_sum (consider_a_metaphor_about the_rest)).euclid = a_fact :: (as_a_sum the_rest).euclid
      rw [the_sum_does_not_notice_the_metaphor the_rest]

--| But the Areas in it do.  On the hand the top card adds nothing: with it and without it, the length of the argument.
--| On the metaphor the top card adds one cell.  And gets to the same length.  It was pure bullshit.
theorem the_areas_in_the_sum_notice : ∀ (a_fact : FACT) (the_rest : List FACT),
      as_a_sum (what_this_could_mean_about (a_fact :: the_rest))
        = .add zero (the_length_of_the_argument (a_fact :: the_rest)) (the_length_of_the_argument (a_fact :: the_rest))
            (as_a_sum (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest))
    ∧ ∃ what_is_under,
        as_a_sum (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))
          = .add zero (.dt zero another_zero what_is_under) what_is_under
              (as_a_sum (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest)))
        ∧ Area.dt zero another_zero what_is_under = the_length_of_the_argument (a_fact :: the_rest) :=
  fun a_fact the_rest => ⟨rfl, _, rfl, congrFun pure_bullshit (a_fact :: the_rest)⟩

end a_sum_is_one_list_after_another

section built_up_and_read_down
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| A pigeon for every card.  The count rides with it.
def as_a_pigeonhole : Abstraction → PigeonHole
  | .satire_about a_fact => .this_superpigeon a_fact ast₀
  | .compile a_fact an_encoding the_rest => .a_pigeon a_fact (count_the_symbols_in (.compile a_fact an_encoding the_rest)) (as_a_pigeonhole the_rest)
  | .execute a_fact an_encoding the_rest =>
      .that_box a_fact (count_the_symbols_in (.execute a_fact an_encoding the_rest)) (count_the_symbols_in the_rest)
        (as_a_pigeonhole the_rest) (as_a_pigeonhole the_rest)

--| BINKS.  A bang for every card you wrote.  Two of what is under every card you watched.
def as_a_jar : Abstraction → Jar
  | .satire_about a_fact => .color a_fact ast₀
  | .compile a_fact _ the_rest => .bang a_fact (as_a_jar the_rest)
  | .execute a_fact _ the_rest => .superposition a_fact (as_a_jar the_rest) (as_a_jar the_rest)

--| At the bottom, physics: a fact on the jar.
def as_an_equivalation : Abstraction → Equivalation
  | .satire_about a_fact => .physics a_fact (as_a_jar (.satire_about a_fact))
  | .compile a_fact _ the_rest => .zero_like a_fact (as_an_equivalation the_rest)
  | .execute a_fact _ the_rest => .one_like a_fact.truth (as_an_equivalation the_rest) (as_an_equivalation the_rest)

--| What you wrote is a factor.  What you only watched is a monomial, and there it stops.
def as_a_polynomial : Abstraction → Polynomial
  | .satire_about a_fact => .constant a_fact
  | .compile a_fact _ the_rest => .factor a_fact (.null_space a_fact) (.null_space a_fact) (as_a_polynomial the_rest)
  | .execute a_fact _ _ => .monomial a_fact.truth (.null_space a_fact)

--| A knot for every card, and the polynomial of the whole tape tied into it.
def as_a_spline : Abstraction → Spline
  | .satire_about a_fact => .observation a_fact.truth
  | .compile a_fact an_encoding the_rest =>
      .knot a_fact.truth (as_a_polynomial (.compile a_fact an_encoding the_rest)) (as_a_spline the_rest)
  | .execute a_fact an_encoding the_rest =>
      .interpolant a_fact (as_a_polynomial (.execute a_fact an_encoding the_rest)) (as_a_polynomial the_rest)
        (as_a_spline the_rest) (as_a_spline the_rest)

--| We see something, and describe it.  Then we interpolate it.  Then we hide in three degrees of freedom.
def as_a_diatribe : Abstraction → Diatribe
  | .satire_about a_fact => .religion a_fact.truth
  | .compile a_fact an_encoding the_rest =>
      .speculation a_fact.truth (as_a_spline (.compile a_fact an_encoding the_rest)) (as_a_diatribe the_rest)
  | .execute a_fact an_encoding the_rest =>
      .rant a_fact.truth (as_a_spline (.execute a_fact an_encoding the_rest)) (as_a_diatribe the_rest) (as_a_diatribe the_rest)

--| The diatribe goes in.  A cult comes out.
def as_a_cult : Abstraction → Cult
  | .satire_about a_fact => .inside_joke a_fact.truth
  | .compile a_fact an_encoding the_rest =>
      .pythagoras a_fact.truth (as_a_diatribe (.compile a_fact an_encoding the_rest)) (as_a_cult the_rest)
  | .execute a_fact an_encoding the_rest =>
      .triangles a_fact.truth (as_a_diatribe (.execute a_fact an_encoding the_rest)) a_fact (as_a_cult the_rest) (as_a_cult the_rest)

--| The cult goes in.  What you wrote is a theory.  What you only watched is a hypothesis, and there it stops.
def as_a_science : Abstraction → Science
  | .satire_about a_fact => .repeatable a_fact.truth
  | .compile a_fact an_encoding the_rest =>
      .theory a_fact.truth (as_a_cult (.compile a_fact an_encoding the_rest)) a_fact (as_a_science the_rest)
  | .execute a_fact an_encoding the_rest => .hypothesis a_fact.truth (as_a_cult (.execute a_fact an_encoding the_rest))

--| Built up.  Every one of the eight, read where it stands, reads the tape you wrote and the bottom.  No more.
theorem read_where_it_stands_each_of_the_eight_is_the_tape : ∀ the_tape : List FACT,
      (as_a_pigeonhole (write_this_down the_tape)).solve.length = the_tape.length + 1
    ∧ (as_a_jar (write_this_down the_tape)).classify.length = the_tape.length + 1
    ∧ (as_an_equivalation (write_this_down the_tape)).vanish.length = the_tape.length + 1
    ∧ (as_a_polynomial (write_this_down the_tape)).terms.length = the_tape.length + 1
    ∧ (as_a_spline (write_this_down the_tape)).approx.length = the_tape.length + 1
    ∧ (as_a_diatribe (write_this_down the_tape)).buckets.length = the_tape.length + 1
    ∧ (as_a_cult (write_this_down the_tape)).name.length = the_tape.length + 1
    ∧ (as_a_science (write_this_down the_tape)).method.length = the_tape.length + 1
  | [] => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ :: the_rest => by
      have so_far := read_where_it_stands_each_of_the_eight_is_the_tape the_rest
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show ((as_a_pigeonhole (write_this_down the_rest)).solve.length + 1) = _; rw [so_far.1]; rfl
      · show ((as_a_jar (write_this_down the_rest)).classify.length + 1) = _; rw [so_far.2.1]; rfl
      · show ((as_an_equivalation (write_this_down the_rest)).vanish.length + 1) = _; rw [so_far.2.2.1]; rfl
      · show ((as_a_polynomial (write_this_down the_rest)).terms.length + 1) = _; rw [so_far.2.2.2.1]; rfl
      · show ((as_a_spline (write_this_down the_rest)).approx.length + 1) = _; rw [so_far.2.2.2.2.1]; rfl
      · show ((as_a_diatribe (write_this_down the_rest)).buckets.length + 1) = _; rw [so_far.2.2.2.2.2.1]; rfl
      · show ((as_a_cult (write_this_down the_rest)).name.length + 1) = _; rw [so_far.2.2.2.2.2.2.1]; rfl
      · show ((as_a_science (write_this_down the_rest)).method.length + 1) = _; rw [so_far.2.2.2.2.2.2.2]; rfl

--| Read down.  Inside the science is the cult.  Inside the cult, the diatribe.  Then the spline.  Then the polynomial.
theorem read_down_each_holds_the_one_before : ∀ (a_fact : FACT) (an_encoding : Encoding) (the_rest : Abstraction),
      (as_a_science (.compile a_fact an_encoding the_rest)).all_the_way_down
        = [FACT.Truth] ++ (as_a_cult (.compile a_fact an_encoding the_rest)).all_the_way_down ++ [a_fact]
            ++ (as_a_science the_rest).all_the_way_down
    ∧ (as_a_cult (.compile a_fact an_encoding the_rest)).all_the_way_down
        = [FACT.Truth] ++ (as_a_diatribe (.compile a_fact an_encoding the_rest)).all_the_way_down ++ (as_a_cult the_rest).all_the_way_down
    ∧ (as_a_diatribe (.compile a_fact an_encoding the_rest)).all_the_way_down
        = [FACT.Truth] ++ (as_a_spline (.compile a_fact an_encoding the_rest)).all_the_way_down ++ (as_a_diatribe the_rest).all_the_way_down
    ∧ (as_a_spline (.compile a_fact an_encoding the_rest)).all_the_way_down
        = [FACT.Truth] ++ (as_a_polynomial (.compile a_fact an_encoding the_rest)).all_the_way_down ++ (as_a_spline the_rest).all_the_way_down :=
  fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

--| One card written.  Read where each stands: two.  Read all the way down: count them.
theorem one_card_read_where_it_stands_and_read_down : ∀ a_fact : FACT,
      (as_a_science (write_this_down [a_fact])).method.length = 2
    ∧ ((as_a_polynomial (write_this_down [a_fact])).all_the_way_down.length, (as_a_spline (write_this_down [a_fact])).all_the_way_down.length,
       (as_a_diatribe (write_this_down [a_fact])).all_the_way_down.length, (as_a_cult (write_this_down [a_fact])).all_the_way_down.length,
       (as_a_science (write_this_down [a_fact])).all_the_way_down.length) = (4, 6, 8, 10, 13) :=
  fun _ => ⟨rfl, rfl⟩

--| The hand is only a hypothesis.  Its metaphor is a theory for every fact on the tape.
theorem the_hand_is_a_hypothesis_and_its_metaphor_a_theory : ∀ (a_fact : FACT) (the_rest : List FACT),
      (as_a_science (what_this_could_mean_about (a_fact :: the_rest))).method.length = 1
    ∧ (as_a_science (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))).method.length
        = (a_fact :: the_rest).length + 1 := by
  intro a_fact the_rest
  refine ⟨rfl, ?_⟩
  have climbing : ∀ (written the_tape : List FACT),
      (as_a_science (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: written)) the_tape))).method.length
        = the_tape.length + 1 := by
    intro written the_tape
    induction the_tape with
    | nil => rfl
    | cons _ _ so_far =>
      show ((as_a_science (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: written)) _))).method.length + 1) = _
      rw [so_far]; rfl
  exact climbing the_rest (a_fact :: the_rest)

--| A card you watched holds what is under it twice.  One list after the other.
theorem a_watched_card_holds_what_is_under_it_twice : ∀ (a_fact : FACT) (an_encoding : Encoding) (the_rest : Abstraction),
      (as_a_jar (.execute a_fact an_encoding the_rest)).classify
        = a_fact :: ((as_a_jar the_rest).classify ++ (as_a_jar the_rest).classify)
    ∧ (as_a_pigeonhole (.execute a_fact an_encoding the_rest)).solve
        = a_fact :: ((as_a_pigeonhole the_rest).solve ++ (as_a_pigeonhole the_rest).solve)
    ∧ (as_an_equivalation (.execute a_fact an_encoding the_rest)).vanish
        = FACT.Truth :: ((as_an_equivalation the_rest).vanish ++ (as_an_equivalation the_rest).vanish) :=
  fun _ _ _ => ⟨rfl, rfl, rfl⟩

end built_up_and_read_down

section the_hand_and_its_metaphor
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| So the hand and its metaphor decode to one number.  It was pure bullshit.
theorem the_hand_and_its_metaphor_decode_alike (the_tape : List FACT) :
    how_tall (as_a_natural (consider_a_metaphor_about (what_this_could_mean_about the_tape)))
      = how_tall (as_a_natural (what_this_could_mean_about the_tape)) := by
  rw [the_natural_decodes_the_count, the_natural_decodes_the_count]
  exact congrArg compute_the_length_of (congrFun pure_bullshit the_tape)

end the_hand_and_its_metaphor

section the_number_built_this_way
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| The machine you made has a reader in it.  Deal the hand, put it through the machine, count what comes out.
noncomputable def the_reader_the_machine_infers (truth_itself : List FACT) : Area :=
  count_the_symbols_in (what_the_machine_you_made_makes_of (what_this_could_mean_about truth_itself))

--| It is the length of the argument.  The machine's reader is the reader.  It was pure bullshit.
theorem the_reader_the_machine_infers_is_the_reader : the_reader_the_machine_infers = the_length_of_the_argument :=
  pure_bullshit

--| Hand the bent card the machine's reader.  The same five.  On the Area, where nothing is a number yet.
theorem the_five_by_the_machines_reader :
      bent_card.fencepost                                     Area the_reader_the_machine_infers = an_obviously_bent_card
    ∧ bent_card.the_exact_Taylor_series_degree                Area the_reader_the_machine_infers = an_exclusive_choice
    ∧ bent_card.the_length_of_the_path_from_here_to_there     Area the_reader_the_machine_infers = descriptive_marks
    ∧ bent_card.the_measurement_degrees_of_freedom            Area the_reader_the_machine_infers = the_bend_in_the_card
    ∧ bent_card.the_device_as_linear_operator_mapped_identity Area the_reader_the_machine_infers = the_planted_values := by
  rw [the_reader_the_machine_infers_is_the_reader]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

--| And decoded: carry what the machine made to a Natural and ask how tall.
noncomputable def the_decoding_of_the_map (truth_itself : List FACT) : Nat :=
  how_tall (as_a_natural (what_the_machine_you_made_makes_of (what_this_could_mean_about truth_itself)))

--| The length of the tape.
theorem the_decoding_of_the_map_is_the_length_of_the_tape : the_decoding_of_the_map = List.length := by
  funext truth_itself
  show how_tall (as_a_natural (consider_a_metaphor_about (what_this_could_mean_about truth_itself))) = _
  rw [the_hand_and_its_metaphor_decode_alike, the_natural_decodes_the_count]
  exact describes_a_natural_number truth_itself

--| Episode 8's bent card, on the machine's reader decoded.  The same polynomial.
theorem the_polynomial_built_this_way :
      bent_card.fencepost Nat the_decoding_of_the_map = the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano
    ∧ bent_card.the_exact_Taylor_series_degree Nat the_decoding_of_the_map = an_exact_polynomial_description
    ∧ bent_card.the_length_of_the_path_from_here_to_there Nat the_decoding_of_the_map
        = the_number_of_symbols_that_must_be_written_to_express_this
    ∧ bent_card.the_measurement_degrees_of_freedom Nat the_decoding_of_the_map = the_trace_of_truth_in_the_device
    ∧ bent_card.the_device_as_linear_operator_mapped_identity Nat the_decoding_of_the_map = the_meaningless_symbols := by
  rw [the_decoding_of_the_map_is_the_length_of_the_tape]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

--| The crank does not know which reader it was handed.
theorem the_crank_built_this_way_is_the_crank :
    bent_card.fenceposts_must_be_preserved Nat the_decoding_of_the_map = make_sure_there_is_a_delimiter_between :=
  congrArg (bent_card.fenceposts_must_be_preserved Nat) the_decoding_of_the_map_is_the_length_of_the_tape

--| So where it stops is where it stopped.
theorem where_the_crank_stops_built_this_way :
    bent_card.fenceposts_must_be_preserved Nat the_decoding_of_the_map all_possible_variables = arrange_the_information_appropriately :=
  congrFun the_crank_built_this_way_is_the_crank all_possible_variables

--| Turn the crank on it.
noncomputable def the_number_built_this_way : Nat :=
  (bent_card.fenceposts_must_be_preserved Nat the_decoding_of_the_map all_possible_variables).1 * all_possible_variables
    / (bent_card.fenceposts_must_be_preserved Nat the_decoding_of_the_map all_possible_variables).2

--| The number.  To the last place.  And nobody turned the crank to find out.
theorem the_number_built_this_way_is_the_number :
    the_number_built_this_way = the_constant_factor_of_scaling_bullshit :=
  congrArg (fun where_it_stopped : Nat × Nat => where_it_stopped.1 * all_possible_variables / where_it_stopped.2)
    where_the_crank_stops_built_this_way

end the_number_built_this_way

section the_reader_is_inferred_from_the_mapping
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| Hand it whatever is in the machine's slot.  It hands back a reader.
def the_reader_inferred_by (a_mapping : Abstraction → Abstraction) : List FACT → Nat :=
  fun truth_itself => compute_the_length_of (count_the_symbols_in (a_mapping (what_this_could_mean_about truth_itself)))

--| The ladder left the slot empty.  The reader is the length of the tape.
theorem by_the_mapping_the_ladder_wrote_it_is_the_length : the_reader_inferred_by (fun an_abstraction => an_abstraction) = List.length :=
  funext describes_a_natural_number

--| Put the metaphor in.  The reader is the length of the tape.  It was pure bullshit.
theorem by_the_metaphor_it_is_the_length : the_reader_inferred_by consider_a_metaphor_about = List.length := by
  funext truth_itself
  show compute_the_length_of (the_maximum_amount_of_bullshit_in_the_device truth_itself) = _
  rw [pure_bullshit]; exact describes_a_natural_number truth_itself

--| Put in the one Episode 7 wrote.  The reader is one more.  There is your fencepost.
theorem by_the_mapping_episode_seven_wrote_it_is_one_more : ∀ (a_fact : FACT) (the_rest : List FACT),
    the_reader_inferred_by the_mapping_episode_seven_wrote (a_fact :: the_rest) = (a_fact :: the_rest).length + 1 := by
  intro a_fact the_rest
  show compute_the_length_of (Area.dt zero another_zero (count_the_symbols_in (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest))) = _
  show compute_the_length_of (count_the_symbols_in (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest)) + 1 = _
  rw [the_proof_is_a_list_of_symbols_all_true, the_device_can_compute_the_length_of_a_tape_in_symbols]

--| Two of the three mappings: the same five.  The same polynomial.
theorem the_same_polynomial_by_two_of_the_three (a_mapping : Abstraction → Abstraction)
    (it_reads_the_length : the_reader_inferred_by a_mapping = List.length) :
      bent_card.the_exact_Taylor_series_degree Nat (the_reader_inferred_by a_mapping) = an_exact_polynomial_description
    ∧ bent_card.the_measurement_degrees_of_freedom Nat (the_reader_inferred_by a_mapping) = the_trace_of_truth_in_the_device
    ∧ bent_card.the_length_of_the_path_from_here_to_there Nat (the_reader_inferred_by a_mapping)
        = the_number_of_symbols_that_must_be_written_to_express_this
    ∧ (bent_card.fenceposts_must_be_preserved Nat (the_reader_inferred_by a_mapping) all_possible_variables).1 * all_possible_variables
          / (bent_card.fenceposts_must_be_preserved Nat (the_reader_inferred_by a_mapping) all_possible_variables).2
        = the_constant_factor_of_scaling_bullshit := by
  rw [it_reads_the_length]
  exact ⟨rfl, rfl, rfl,
    congrArg (fun where_it_stopped : Nat × Nat => where_it_stopped.1 * all_possible_variables / where_it_stopped.2)
      (rfl : bent_card.fenceposts_must_be_preserved Nat List.length all_possible_variables = arrange_the_information_appropriately)⟩

--| The third: Episode 7's.  A different polynomial.  Fourteen, fifty-seven, nineteen.  Change what is in the slot and the polynomial changes.
theorem a_different_polynomial_by_the_third :
      bent_card.fencepost Nat (the_reader_inferred_by the_mapping_episode_seven_wrote) = (361, 6)
    ∧ bent_card.the_exact_Taylor_series_degree Nat (the_reader_inferred_by the_mapping_episode_seven_wrote) = 14
    ∧ bent_card.the_length_of_the_path_from_here_to_there Nat (the_reader_inferred_by the_mapping_episode_seven_wrote) = 19
    ∧ bent_card.the_measurement_degrees_of_freedom Nat (the_reader_inferred_by the_mapping_episode_seven_wrote) = 57
    ∧ bent_card.the_device_as_linear_operator_mapped_identity Nat (the_reader_inferred_by the_mapping_episode_seven_wrote) = (642, 361) := by
  decide

--| Ta Da.  Five of them.  That line is a tape: TTTTT
def ta_da : List FACT :=
  [IT_COMPILES (bent_card.fencepost Area the_length_of_the_argument = an_obviously_bent_card) rfl,
   IT_COMPILES (bent_card.the_exact_Taylor_series_degree Area the_length_of_the_argument = an_exclusive_choice) rfl,
   IT_COMPILES (bent_card.the_length_of_the_path_from_here_to_there Area the_length_of_the_argument = descriptive_marks) rfl,
   IT_COMPILES (bent_card.the_measurement_degrees_of_freedom Area the_length_of_the_argument = the_bend_in_the_card) rfl,
   IT_COMPILES (bent_card.the_device_as_linear_operator_mapped_identity Area the_length_of_the_argument = the_planted_values) rfl]

--| Read that tape.  By the ladder's mapping, five.  By Episode 7's, six.  The five is the frame.  The six is the frame Episode 7's reader sees.
theorem the_tape_that_says_ta_da_is_the_frame :
      the_reader_inferred_by (fun an_abstraction => an_abstraction) ta_da
        = (the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano).2
    ∧ the_reader_inferred_by the_mapping_episode_seven_wrote ta_da
        = (bent_card.fencepost Nat (the_reader_inferred_by the_mapping_episode_seven_wrote)).2 := by
  decide

end the_reader_is_inferred_from_the_mapping

section the_counter_of_counters
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| The count, where it can be owed.
def the_count_of (an_abstraction : Abstraction) : Int :=
  ((compute_the_length_of (count_the_symbols_in an_abstraction) : Nat) : Int)

--| Three counts in a row.  The first and the last, less the middle twice.  That is the bend.
def the_bend_in_the_counts (a_mapping : Abstraction → Abstraction) (an_abstraction : Abstraction) : Int :=
  the_count_of an_abstraction - 2 * the_count_of (a_mapping an_abstraction)
    + the_count_of (a_mapping (a_mapping an_abstraction))

--| Any mapping that comes back in two.  The bend is twice what one step moved the count.  A counter of counters.
theorem the_bend_is_twice_the_step (a_mapping : Abstraction → Abstraction)
    (twice_is_as_it_was : ∀ an_abstraction, a_mapping (a_mapping an_abstraction) = an_abstraction) (an_abstraction : Abstraction) :
    the_bend_in_the_counts a_mapping an_abstraction
      = 2 * (the_count_of an_abstraction - the_count_of (a_mapping an_abstraction)) := by
  unfold the_bend_in_the_counts
  rw [twice_is_as_it_was]
  omega

--| The mapping the ladder wrote.  Flat.  It never moved.
theorem by_the_ladders_mapping_the_counts_do_not_bend : ∀ an_abstraction : Abstraction,
    the_bend_in_the_counts (fun as_it_is => as_it_is) an_abstraction = 0 := by
  intro an_abstraction
  show the_count_of an_abstraction - 2 * the_count_of an_abstraction + the_count_of an_abstraction = 0
  omega

--| The metaphor.  Every card moved.  Flat.  It was pure bullshit.
theorem by_the_metaphor_the_counts_do_not_bend (the_tape : List FACT) :
    the_bend_in_the_counts consider_a_metaphor_about (what_this_could_mean_about the_tape) = 0 := by
  rw [the_bend_is_twice_the_step _ correctly_reinterpret_the_metaphor_to_understand_the_meaning_of]
  have it_was_pure_bullshit : count_the_symbols_in (consider_a_metaphor_about (what_this_could_mean_about the_tape))
      = count_the_symbols_in (what_this_could_mean_about the_tape) := congrFun pure_bullshit the_tape
  unfold the_count_of
  rw [it_was_pure_bullshit]
  omega

--| The mapping Episode 7 wrote.  One card moved.  Bent.  Two owed on the hand.
theorem by_episode_sevens_mapping_the_hand_bends_two_owed (a_fact : FACT) (the_rest : List FACT) :
    the_bend_in_the_counts the_mapping_episode_seven_wrote (what_this_could_mean_about (a_fact :: the_rest)) = -2 := by
  rw [the_bend_is_twice_the_step _ episode_sevens_mapping_twice_is_nothing]
  have one_more := (the_count_sees_episode_sevens_mapping_by_one_cell a_fact the_rest).1
  unfold the_count_of
  rw [one_more]
  show 2 * (((compute_the_length_of (the_length_of_the_argument (a_fact :: the_rest)) : Nat) : Int)
        - ((compute_the_length_of (the_length_of_the_argument (a_fact :: the_rest)) + 1 : Nat) : Int)) = -2
  omega

--| And two held on its metaphor.  One down and one up.
theorem by_episode_sevens_mapping_the_metaphor_bends_two_held (a_fact : FACT) (the_rest : List FACT) :
    the_bend_in_the_counts the_mapping_episode_seven_wrote
      (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))) = 2 := by
  rw [the_bend_is_twice_the_step _ episode_sevens_mapping_twice_is_nothing]
  have one_fewer := (the_count_sees_episode_sevens_mapping_by_one_cell a_fact the_rest).2
  unfold the_count_of
  rw [← one_fewer]
  show 2 * (((compute_the_length_of (count_the_symbols_in (the_mapping_episode_seven_wrote
          (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))))) + 1 : Nat) : Int)
        - ((compute_the_length_of (count_the_symbols_in (the_mapping_episode_seven_wrote
          (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))))) : Nat) : Int)) = 2
  omega

--| Three mappings.  Nothing, nothing, and two either way.  The bend is the fencepost, there and back.
theorem the_counter_of_counters (a_fact : FACT) (the_rest : List FACT) :
      the_bend_in_the_counts (fun as_it_is => as_it_is) (what_this_could_mean_about (a_fact :: the_rest)) = 0
    ∧ the_bend_in_the_counts consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)) = 0
    ∧ the_bend_in_the_counts the_mapping_episode_seven_wrote (what_this_could_mean_about (a_fact :: the_rest)) = -2
    ∧ the_bend_in_the_counts the_mapping_episode_seven_wrote
        (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))) = 2 :=
  ⟨by_the_ladders_mapping_the_counts_do_not_bend _, by_the_metaphor_the_counts_do_not_bend _,
   by_episode_sevens_mapping_the_hand_bends_two_owed a_fact the_rest,
   by_episode_sevens_mapping_the_metaphor_bends_two_held a_fact the_rest⟩

end the_counter_of_counters

section the_final_crank
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| Three things to do to a mapping.  Leave it.  Do it twice.  Do it to every card.
def left_as_it_is (a_mapping : Abstraction → Abstraction) : Abstraction → Abstraction := a_mapping
def done_twice (a_mapping : Abstraction → Abstraction) : Abstraction → Abstraction :=
  fun an_abstraction => a_mapping (a_mapping an_abstraction)
def done_to_every_card (a_mapping : Abstraction → Abstraction) : Abstraction → Abstraction
  | .satire_about a_fact => a_mapping (.satire_about a_fact)
  | .compile a_fact an_encoding the_rest => a_mapping (.compile a_fact an_encoding (done_to_every_card a_mapping the_rest))
  | .execute a_fact an_encoding the_rest => a_mapping (.execute a_fact an_encoding (done_to_every_card a_mapping the_rest))

--| Episode 7's mapping, done to every card, is the metaphor.  Done twice, it is what the ladder wrote.
theorem episode_sevens_done_to_every_card_is_the_metaphor : ∀ an_abstraction : Abstraction,
    done_to_every_card the_mapping_episode_seven_wrote an_abstraction = consider_a_metaphor_about an_abstraction
  | .satire_about _ => rfl
  | .compile a_fact an_encoding the_rest => by
      show the_mapping_episode_seven_wrote (.compile a_fact an_encoding (done_to_every_card the_mapping_episode_seven_wrote the_rest)) = _
      rw [episode_sevens_done_to_every_card_is_the_metaphor the_rest]; rfl
  | .execute a_fact an_encoding the_rest => by
      show the_mapping_episode_seven_wrote (.execute a_fact an_encoding (done_to_every_card the_mapping_episode_seven_wrote the_rest)) = _
      rw [episode_sevens_done_to_every_card_is_the_metaphor the_rest]; rfl

theorem episode_sevens_done_twice_is_what_the_ladder_wrote : ∀ an_abstraction : Abstraction,
    done_twice the_mapping_episode_seven_wrote an_abstraction = an_abstraction :=
  episode_sevens_mapping_twice_is_nothing

--| The filter.  A fact gets through if it clicks.
def what_gets_through (truth_itself : List FACT) : List FACT := truth_itself.filter the_representation.the_click

--| THE FINAL CRANK.  Hand it what to do to the mapping Episode 7 wrote.  It hands back a counter of what gets through.
def the_final_crank (what_to_do_to_the_mapping : (Abstraction → Abstraction) → (Abstraction → Abstraction)) : List FACT → Nat :=
  fun truth_itself => the_reader_inferred_by (what_to_do_to_the_mapping the_mapping_episode_seven_wrote) (what_gets_through truth_itself)

--| Done twice, or done to every card: it counts what gets through.  No more.  No less.
theorem done_twice_it_counts_what_gets_through (truth_itself : List FACT) :
    the_final_crank done_twice truth_itself = (what_gets_through truth_itself).length := by
  show the_reader_inferred_by (done_twice the_mapping_episode_seven_wrote) _ = _
  have it_is_what_the_ladder_wrote : done_twice the_mapping_episode_seven_wrote = (fun an_abstraction => an_abstraction) :=
    funext episode_sevens_done_twice_is_what_the_ladder_wrote
  rw [it_is_what_the_ladder_wrote, by_the_mapping_the_ladder_wrote_it_is_the_length]

theorem done_to_every_card_it_counts_what_gets_through (truth_itself : List FACT) :
    the_final_crank done_to_every_card truth_itself = (what_gets_through truth_itself).length := by
  show the_reader_inferred_by (done_to_every_card the_mapping_episode_seven_wrote) _ = _
  have it_is_the_metaphor : done_to_every_card the_mapping_episode_seven_wrote = consider_a_metaphor_about :=
    funext episode_sevens_done_to_every_card_is_the_metaphor
  rw [it_is_the_metaphor, by_the_metaphor_it_is_the_length]

--| Lay your bit on the tape.  If it clicks it is counted.  If it does not, the filter never saw it.  There is your fencepost.
theorem your_bit_is_the_one_the_filter_can_refuse (the_knowers_bit : FACT) (the_rest_of_the_tape : List FACT) :
      the_final_crank done_to_every_card (the_knowers_bit :: the_rest_of_the_tape)
        = the_final_crank done_to_every_card the_rest_of_the_tape
            + (if the_representation.the_click the_knowers_bit = true then 1 else 0) := by
  rw [done_to_every_card_it_counts_what_gets_through, done_to_every_card_it_counts_what_gets_through]
  show (List.filter the_representation.the_click (the_knowers_bit :: the_rest_of_the_tape)).length = _
  rw [List.filter_cons]
  cases the_representation.the_click the_knowers_bit <;> rfl

--| Leave the mapping as Episode 7 wrote it: one more than gets through.  Whenever anything does.
theorem left_as_it_is_it_counts_one_more (a_fact : FACT) (the_rest : List FACT)
    (something_gets_through : what_gets_through (a_fact :: the_rest) ≠ []) :
    the_final_crank left_as_it_is (a_fact :: the_rest) = (what_gets_through (a_fact :: the_rest)).length + 1 := by
  show the_reader_inferred_by the_mapping_episode_seven_wrote (what_gets_through (a_fact :: the_rest)) = _
  generalize what_gets_through (a_fact :: the_rest) = got_through at something_gets_through ⊢
  cases got_through with
  | nil => exact absurd rfl something_gets_through
  | cons first_through the_others => exact by_the_mapping_episode_seven_wrote_it_is_one_more first_through the_others

--| Turn Episode 8's bent card with it.  Done twice, done to every card: thirteen, thirty-six, eighteen.  Left alone: fourteen, fifty-seven, nineteen.
theorem the_polynomial_by_the_final_crank :
      (bent_card.the_exact_Taylor_series_degree Nat (the_final_crank done_twice),
       bent_card.the_measurement_degrees_of_freedom Nat (the_final_crank done_twice),
       bent_card.the_length_of_the_path_from_here_to_there Nat (the_final_crank done_twice)) = (13, 36, 18)
    ∧ (bent_card.the_exact_Taylor_series_degree Nat (the_final_crank done_to_every_card),
       bent_card.the_measurement_degrees_of_freedom Nat (the_final_crank done_to_every_card),
       bent_card.the_length_of_the_path_from_here_to_there Nat (the_final_crank done_to_every_card)) = (13, 36, 18)
    ∧ (bent_card.the_exact_Taylor_series_degree Nat (the_final_crank left_as_it_is),
       bent_card.the_measurement_degrees_of_freedom Nat (the_final_crank left_as_it_is),
       bent_card.the_length_of_the_path_from_here_to_there Nat (the_final_crank left_as_it_is)) = (14, 57, 19) := by
  decide

end the_final_crank

section the_rest_of_the_refactor
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| A crank and its click.  Turn it.  Ask the click.  Count the turns until nothing comes back.
def the_turns_before_nothing_comes_back {a_kind : Type} (the_crank : a_kind → a_kind)
    (the_click : a_kind → a_kind → Option Prop) : Nat → a_kind → Nat
  | 0, _ => 0
  | patience + 1, where_it_stands =>
      if (the_click where_it_stands (the_crank where_it_stands)).isSome
      then the_turns_before_nothing_comes_back the_crank the_click patience (the_crank where_it_stands) + 1
      else 0

--| The metaphor, from the hand: one turn.  Then nothing.  Episode 7's: one turn.  Then nothing.
theorem one_turn_and_then_nothing_comes_back : ∀ (a_fact : FACT) (the_rest : List FACT) (patience : Nat),
      the_turns_before_nothing_comes_back consider_a_metaphor_about does_this_click_with_that? (patience + 2)
          (what_this_could_mean_about (a_fact :: the_rest)) = 1
    ∧ the_turns_before_nothing_comes_back the_mapping_episode_seven_wrote does_this_click_with_that? (patience + 2)
          (what_this_could_mean_about (a_fact :: the_rest)) = 1 :=
  fun _ _ _ => ⟨rfl, rfl⟩

--| The crank the ladder wrote never runs out of answers.  It only runs out of patience.
theorem the_ladders_crank_never_gets_nothing_back : ∀ (patience : Nat) (an_abstraction : Abstraction),
    the_turns_before_nothing_comes_back (fun as_it_is => as_it_is) does_this_click_with_that? patience an_abstraction = patience
  | 0, _ => rfl
  | patience + 1, an_abstraction => by
      have something_comes_back := (asked_of_itself_something_comes_back_and_it_never_holds an_abstraction).1
      show (if (does_this_click_with_that? an_abstraction an_abstraction).isSome
            then the_turns_before_nothing_comes_back (fun as_it_is => as_it_is) does_this_click_with_that? patience an_abstraction + 1
            else 0) = patience + 1
      rw [something_comes_back, the_ladders_crank_never_gets_nothing_back patience an_abstraction]; rfl

--| Sort the thirteen arguments by how much each says.  One says nothing.  Four say one thing.  Eight say two.
--| The bug.  Once around.  Twice around.  A counter of counters.
theorem the_thirteen_sorted_by_how_much_each_says :
      (the_last_thirteen_steps_on_the_last_machine.filter (fun an_argument => an_argument.length == 0)).length = the_fencepost_bug
    ∧ (the_last_thirteen_steps_on_the_last_machine.filter (fun an_argument => an_argument.length == 1)).length = once_around_the_integral
    ∧ (the_last_thirteen_steps_on_the_last_machine.filter (fun an_argument => an_argument.length == 2)).length = twice_around_the_integral
    ∧ (the_last_thirteen_steps_on_the_last_machine.filter (fun an_argument => an_argument.length == 1)).length = the_orbital_data_points
    ∧ the_fencepost_bug + once_around_the_integral + twice_around_the_integral = bent_card := ⟨rfl, rfl, rfl, rfl, rfl⟩

--| The bug is the last argument, alone.  The basis is the first, the one the eighteen leaves out.
theorem the_bug_is_the_last_argument_and_the_basis_the_first :
      (laid_down_from_the_end 1).length = the_fencepost_bug
    ∧ ((the_last_thirteen_steps_on_the_last_machine.take 1).flatten).length = a_spinor_appears.2.1.the_reading.length
    ∧ (laid_down_from_the_end 13).length
        = (laid_down_from_the_end 12).length + ((the_last_thirteen_steps_on_the_last_machine.take 1).flatten).length :=
  ⟨rfl, rfl, rfl⟩

--| The five, with no bent card.  Only tapes laid down from the last machine, and a reader.
noncomputable def the_fencepost_laid_down (a_reader : List FACT → Nat) : Nat × Nat :=
  (a_reader (laid_down_from_the_end 12) * a_reader (laid_down_from_the_end 12), a_reader (laid_down_from_the_end 4))
noncomputable def the_exclusive_choice_laid_down (a_reader : List FACT → Nat) : Nat := a_reader (laid_down_from_the_end 9)
noncomputable def the_marks_sufficient_laid_down (a_reader : List FACT → Nat) : Nat := a_reader (laid_down_from_the_end 12)
noncomputable def the_bend_laid_down (a_reader : List FACT → Nat) : Nat :=
  a_reader ((the_last_thirteen_steps_on_the_last_machine.take 1).flatten) * a_reader (laid_down_from_the_end 12)

--| Four of Episode 8's five, and its bent card nowhere in them.
theorem four_of_the_five_with_no_bent_card :
      the_fencepost_laid_down List.length = the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano
    ∧ the_exclusive_choice_laid_down List.length = an_exact_polynomial_description
    ∧ the_marks_sufficient_laid_down List.length = the_number_of_symbols_that_must_be_written_to_express_this
    ∧ the_bend_laid_down List.length = the_trace_of_truth_in_the_device := ⟨rfl, rfl, rfl, rfl⟩

--| And by the final crank, the same four.  Every fact on those tapes gets through.
theorem four_of_the_five_by_the_final_crank :
      the_fencepost_laid_down (the_final_crank done_to_every_card) = (324, 5)
    ∧ the_exclusive_choice_laid_down (the_final_crank done_to_every_card) = 13
    ∧ the_marks_sufficient_laid_down (the_final_crank done_to_every_card) = 18
    ∧ the_bend_laid_down (the_final_crank done_to_every_card) = 36 := by
  simp only [the_fencepost_laid_down, the_exclusive_choice_laid_down, the_marks_sufficient_laid_down, the_bend_laid_down,
    done_to_every_card_it_counts_what_gets_through]
  exact ⟨rfl, rfl, rfl, rfl⟩

--| A count is not past itself.  It is not past itself and a cell.  Itself and a cell is past it.
theorem a_count_is_not_past_itself : ∀ an_abstraction : Abstraction,
    Area.le (count_the_symbols_in an_abstraction) (count_the_symbols_in an_abstraction)
  | .satire_about _ => by simp [count_the_symbols_in, ast₀, Area.le]
  | .compile _ _ the_rest => by
      have under := a_count_is_not_past_itself the_rest
      show Area.le (.dt zero another_zero (count_the_symbols_in the_rest)) (.dt zero another_zero (count_the_symbols_in the_rest))
      unfold Area.le
      exact ⟨by simp [another_zero, LE.le, Number.le], under⟩
  | .execute _ _ the_rest => a_count_is_not_past_itself the_rest

theorem a_count_is_not_past_itself_and_a_cell : ∀ an_abstraction : Abstraction,
    Area.le (count_the_symbols_in an_abstraction) (.dt zero another_zero (count_the_symbols_in an_abstraction))
  | .satire_about _ => by simp [count_the_symbols_in, ast₀, Area.le]
  | .compile _ _ the_rest => by
      have under := a_count_is_not_past_itself_and_a_cell the_rest
      show Area.le (.dt zero another_zero (count_the_symbols_in the_rest))
            (.dt zero another_zero (.dt zero another_zero (count_the_symbols_in the_rest)))
      unfold Area.le
      exact ⟨by simp [another_zero, LE.le, Number.le], under⟩
  | .execute _ _ the_rest => a_count_is_not_past_itself_and_a_cell the_rest

theorem a_count_and_a_cell_is_past_it : ∀ an_abstraction : Abstraction,
    ¬ Area.le (.dt zero another_zero (count_the_symbols_in an_abstraction)) (count_the_symbols_in an_abstraction)
  | .satire_about _ => by simp [count_the_symbols_in, ast₀, Area.le]
  | .compile _ _ the_rest => by
      have under := a_count_and_a_cell_is_past_it the_rest
      show ¬ Area.le (.dt zero another_zero (.dt zero another_zero (count_the_symbols_in the_rest)))
            (.dt zero another_zero (count_the_symbols_in the_rest))
      intro it_is_under
      unfold Area.le at it_is_under
      exact under it_is_under.2
  | .execute _ _ the_rest => a_count_and_a_cell_is_past_it the_rest

--| Sum's own order.  The metaphor is under the hand.  The hand is not under the metaphor.  Adding goes one way.
theorem by_sums_own_order_it_goes_one_way (a_fact : FACT) (the_rest : List FACT) :
      Sum.le (as_a_sum (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest))))
             (as_a_sum (what_this_could_mean_about (a_fact :: the_rest)))
    ∧ ¬ Sum.le (as_a_sum (what_this_could_mean_about (a_fact :: the_rest)))
               (as_a_sum (consider_a_metaphor_about (what_this_could_mean_about (a_fact :: the_rest)))) := by
  have it_was_pure_bullshit :
      Area.dt zero another_zero (count_the_symbols_in (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest)))
        = count_the_symbols_in (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest) := congrFun pure_bullshit (a_fact :: the_rest)
  constructor
  · refine Or.inl ⟨rfl, ?_, ?_⟩
    · show Area.le (.dt zero another_zero (count_the_symbols_in (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest))))
            (count_the_symbols_in (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest))
      rw [← it_was_pure_bullshit]
      exact a_count_is_not_past_itself (.compile zero δδxᵢ (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest)))
    · show Area.le (count_the_symbols_in (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest)))
            (count_the_symbols_in (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest))
      rw [← it_was_pure_bullshit]
      exact a_count_is_not_past_itself_and_a_cell _
  · intro it_is_under
    cases it_is_under with
    | inl covariantly =>
        have the_second : Area.le (count_the_symbols_in (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest))
            (count_the_symbols_in (consider_a_metaphor_about (watch_that_closely (write_this_down (a_fact :: the_rest)) the_rest))) := covariantly.2.2
        rw [← it_was_pure_bullshit] at the_second
        exact a_count_and_a_cell_is_past_it _ the_second
    | inr contravariantly => exact contravariantly.1 rfl

--| Product's other arm.  Turn the fact over and leave the counts.  It MATTERS A LOT, and it holds both ways.
theorem with_the_fact_turned_over_it_is_the_other_arm (an_abstraction : Abstraction) :
      Product.le (.mul zero (.zero True (count_the_symbols_in an_abstraction)) (.zero True (count_the_symbols_in an_abstraction)) (.origin zero))
                 (.mul (face_down zero) (.zero True (count_the_symbols_in an_abstraction)) (.zero True (count_the_symbols_in an_abstraction)) (.origin zero))
    ∧ Product.le (.mul (face_down zero) (.zero True (count_the_symbols_in an_abstraction)) (.zero True (count_the_symbols_in an_abstraction)) (.origin zero))
                 (.mul zero (.zero True (count_the_symbols_in an_abstraction)) (.zero True (count_the_symbols_in an_abstraction)) (.origin zero)) := by
  have they_are_two : zero ≠ face_down zero := fun they_are_one =>
    Bool.noConfusion (congrArg the_representation.the_click they_are_one)
  have the_sums_are_level : Sum.le (.zero True (count_the_symbols_in an_abstraction)) (.zero True (count_the_symbols_in an_abstraction)) :=
    ⟨rfl, a_count_is_not_past_itself an_abstraction⟩
  exact ⟨Or.inr ⟨they_are_two, the_sums_are_level, the_sums_are_level⟩,
         Or.inr ⟨fun they_are_one => they_are_two they_are_one.symm, the_sums_are_level, the_sums_are_level⟩⟩

--| From orbit it is the same click.  Nothing comes back from orbit exactly where nothing comes back on the tape.
theorem from_orbit_it_is_the_same_click : ∀ a_card the_other : Abstraction,
    (a_theory_of_orbital_dynamics.{0} a_card (what_the_tape_looks_like_from_orbit the_other)).isNone
      = (does_this_click_with_that? a_card the_other).isNone := by
  have whatever_comes_back : ∀ (it_clicks : Bool) (this that : Prop),
      (if it_clicks = true then some this else (none : Option Prop)).isNone
        = (if it_clicks = true then some that else (none : Option Prop)).isNone := by
    intro it_clicks _ _
    cases it_clicks <;> rfl
  intro a_card the_other
  cases the_other <;> exact whatever_comes_back _ _ _

--| Lay the thirteen down.  Then a fencepost.
noncomputable def the_thirteen_and_a_fencepost : List FACT :=
  laid_down_from_the_end 13 ++ carefully_chosen_variable_names.equivalation

--| Now count to five.  And the fencepost.
noncomputable def counted_to_five : List FACT :=
  (List.replicate the_dimensions_of_universe the_thirteen_and_a_fencepost).flatten ++ carefully_chosen_variable_names.equivalation

--| It is as long as everything Episode 8 had to say.  A hundred and six.
theorem counted_to_five_it_is_as_long_as_the_whole_description :
      the_thirteen_and_a_fencepost.length = (laid_down_from_the_end 13).length + the_fencepost_bug
    ∧ counted_to_five.length = the_thirteen_and_a_fencepost.length * the_dimensions_of_universe + the_fencepost_bug
    ∧ counted_to_five.length = episode8_description.length := ⟨rfl, rfl, rfl⟩

--| Episode 8 counts too.  One.  Two.  Then three and every kind after it.  One and two are five marks.
theorem episode_eight_counts_to_three_and_the_first_two_are_five :
      one.peano.length + two.peano.length = the_dimensions_of_universe
    ∧ episode8_description.length = one.peano.length + two.peano.length + 101 := ⟨rfl, rfl⟩

--| The fifth of the five.  The house.  No bent card.
noncomputable def the_planted_polynomial_laid_down (a_reader : List FACT → Nat) : Nat × Nat :=
  (a_reader counted_to_five * (the_fencepost_laid_down a_reader).2, (the_fencepost_laid_down a_reader).1)

--| All five.  Episode 8's own numbers, off the last machine, and its bent card nowhere in them.
theorem all_five_with_no_bent_card :
      the_fencepost_laid_down List.length = the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano
    ∧ the_exclusive_choice_laid_down List.length = an_exact_polynomial_description
    ∧ the_marks_sufficient_laid_down List.length = the_number_of_symbols_that_must_be_written_to_express_this
    ∧ the_bend_laid_down List.length = the_trace_of_truth_in_the_device
    ∧ the_planted_polynomial_laid_down List.length = the_meaningless_symbols := ⟨rfl, rfl, rfl, rfl, rfl⟩

--| And by the final crank: five hundred and thirty over three hundred and twenty-four.  The house.
theorem the_house_by_the_final_crank :
    the_planted_polynomial_laid_down (the_final_crank done_to_every_card) = (530, 324) := by
  simp only [the_planted_polynomial_laid_down, the_fencepost_laid_down, done_to_every_card_it_counts_what_gets_through]
  rfl

end the_rest_of_the_refactor


section three_products_and_the_one_inferred
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| Three ways to make one tape of two.  You have seen them on the Area.  Beside.  Each for each.  Taken away.
def laid_on_top_of : Abstraction → Abstraction → Abstraction
  | .satire_about _, what_is_under => what_is_under
  | .compile a_fact an_encoding the_rest, what_is_under => .compile a_fact an_encoding (laid_on_top_of the_rest what_is_under)
  | .execute a_fact an_encoding the_rest, what_is_under => .execute a_fact an_encoding (laid_on_top_of the_rest what_is_under)
def each_for_each_card : Abstraction → Abstraction → Abstraction
  | .satire_about a_fact, _ => .satire_about a_fact
  | .compile _ _ the_rest, the_other => laid_on_top_of the_other (each_for_each_card the_rest the_other)
  | .execute _ _ the_rest, the_other => laid_on_top_of the_other (each_for_each_card the_rest the_other)
def taken_off : Abstraction → Abstraction → Abstraction
  | .satire_about a_fact, _ => .satire_about a_fact
  | what_is_left, .satire_about _ => what_is_left
  | .compile _ _ this, .compile _ _ that => taken_off this that
  | .compile _ _ this, .execute _ _ that => taken_off this that
  | .execute _ _ this, .compile _ _ that => taken_off this that
  | .execute _ _ this, .execute _ _ that => taken_off this that

--| One card written.  One card watched.  Three of them in a row, every way there is.  Eight.
def one_card_written : Abstraction := .compile zero δδxᵢ carefully_chosen_variable_names
def one_card_watched : Abstraction := .execute zero δδxᵢ carefully_chosen_variable_names
def three_cards_every_way : List (Abstraction × Abstraction × Abstraction) :=
  [(one_card_written, one_card_written, one_card_written), (one_card_written, one_card_written, one_card_watched),
   (one_card_written, one_card_watched, one_card_written), (one_card_written, one_card_watched, one_card_watched),
   (one_card_watched, one_card_written, one_card_written), (one_card_watched, one_card_written, one_card_watched),
   (one_card_watched, one_card_watched, one_card_written), (one_card_watched, one_card_watched, one_card_watched)]

--| a × (b × c).  (a × b) × c.  Does each one click?
def bracketed_both_ways (a_product : Abstraction → Abstraction → Abstraction) : List (Bool × Bool) :=
  three_cards_every_way.map (fun three_cards =>
    ((does_this_click_with_that? three_cards.1 (a_product three_cards.2.1 three_cards.2.2)).isSome,
     (does_this_click_with_that? (a_product three_cards.1 three_cards.2.1) three_cards.2.2).isSome))

--| Both.  Only the one.  Only the other.  Neither.
def sorted_four_ways (what_clicked : List (Bool × Bool)) : Nat × Nat × Nat × Nat :=
  ((what_clicked.filter (fun both_ways => both_ways.1 && both_ways.2)).length,
   (what_clicked.filter (fun both_ways => both_ways.1 && !both_ways.2)).length,
   (what_clicked.filter (fun both_ways => !both_ways.1 && both_ways.2)).length,
   (what_clicked.filter (fun both_ways => !both_ways.1 && !both_ways.2)).length)

--| Five and one and one and one.  Twice.  And four and four.  The five are one answer: there is your five to one.
theorem three_products_bracketed_both_ways :
      sorted_four_ways (bracketed_both_ways laid_on_top_of) = (5, 1, 1, 1)
    ∧ sorted_four_ways (bracketed_both_ways each_for_each_card) = (5, 1, 1, 1)
    ∧ sorted_four_ways (bracketed_both_ways taken_off) = (4, 4, 0, 0) := by decide

--| Two of them count alike.  They are not alike.  Which three cards get nothing is not the same three cards.
theorem two_products_count_alike_and_are_not_alike :
      sorted_four_ways (bracketed_both_ways laid_on_top_of) = sorted_four_ways (bracketed_both_ways each_for_each_card)
    ∧ bracketed_both_ways laid_on_top_of ≠ bracketed_both_ways each_for_each_card := by decide

--| So it takes the third to tell the first two apart.  And the fourth is the click you asked all three with.
theorem it_takes_three_to_infer_the_last_one :
      bracketed_both_ways taken_off ≠ bracketed_both_ways laid_on_top_of
    ∧ bracketed_both_ways taken_off ≠ bracketed_both_ways each_for_each_card
    ∧ (bracketed_both_ways taken_off).all (fun both_ways => both_ways.1) = true := by decide

--| THE ATOM.  Take a way of making one tape of two.  Does the order matter?  That is a statement.  Its click is the atom.
def the_order_does_not_matter (a_product : Abstraction → Abstraction → Abstraction) : Prop :=
  ∀ this that : Abstraction, a_product this that = a_product that this

def the_atom_of (a_product : Abstraction → Abstraction → Abstraction)
    (the_knowers_click : Decidable (the_order_does_not_matter a_product)) : FACT :=
  { truth := the_order_does_not_matter a_product, click := the_knowers_click }

--| A reader is whoever cannot see the swap.
def cannot_see_the_swap {what_is_read : Type} (a_reader : Abstraction → what_is_read)
    (a_product : Abstraction → Abstraction → Abstraction) : Prop :=
  ∀ this that : Abstraction, a_reader (a_product this that) = a_reader (a_product that this)

def how_much_was_written (an_abstraction : Abstraction) : Nat := compute_the_length_of (count_the_symbols_in an_abstraction)

--| Lay one on the other: what was written is what was written on each.
theorem laid_on_top_what_was_written_adds_up : ∀ this that : Abstraction,
    how_much_was_written (laid_on_top_of this that) = how_much_was_written this + how_much_was_written that
  | .satire_about _, that => by
      show how_much_was_written that = 0 + how_much_was_written that
      omega
  | .compile _ _ the_rest, that => by
      show how_much_was_written (laid_on_top_of the_rest that) + 1 = how_much_was_written the_rest + 1 + how_much_was_written that
      rw [laid_on_top_what_was_written_adds_up the_rest that]; omega
  | .execute _ _ the_rest, that => by
      show how_much_was_written (laid_on_top_of the_rest that) = how_much_was_written the_rest + how_much_was_written that
      exact laid_on_top_what_was_written_adds_up the_rest that

--| On the tape the order matters.  The top card is not the same card.
theorem on_the_tape_the_order_matters : ¬ the_order_does_not_matter laid_on_top_of := fun it_does_not =>
  Abstraction.noConfusion (it_does_not one_card_written one_card_watched)

--| The count cannot see it.  The top card can.
theorem the_count_cannot_see_the_swap_and_the_top_card_can :
      cannot_see_the_swap how_much_was_written laid_on_top_of
    ∧ ¬ cannot_see_the_swap what_the_top_card_says laid_on_top_of := by
  refine ⟨fun this that => ?_, fun it_cannot => Bool.noConfusion (it_cannot one_card_written one_card_watched)⟩
  rw [laid_on_top_what_was_written_adds_up, laid_on_top_what_was_written_adds_up]; omega

--| Each for each, and taken off: even the count can see those.  There is the other variation.
theorem the_count_can_see_the_other_two_swapped :
      ¬ cannot_see_the_swap how_much_was_written each_for_each_card
    ∧ ¬ cannot_see_the_swap how_much_was_written taken_off :=
  ⟨fun it_cannot => absurd (it_cannot one_card_watched one_card_written) (by decide),
   fun it_cannot => absurd (it_cannot (laid_on_top_of one_card_written one_card_written) one_card_written) (by decide)⟩

--| So the atom, as it is on the tape, clicks false.  You hand that click in.  Lean will not look at every tape for you.
def the_atom_on_the_tape : FACT := the_atom_of laid_on_top_of (.isFalse on_the_tape_the_order_matters)

--| And the atom as a reader has it is the zero.  The same zero.  It was the zero all along.
def the_atom_as_a_reader_has_it : FACT :=
  { truth := cannot_see_the_swap how_much_was_written laid_on_top_of
    click := .isTrue the_count_cannot_see_the_swap_and_the_top_card_can.1 }

theorem the_atom_is_the_zero_to_a_reader_and_not_on_the_tape :
      the_atom_as_a_reader_has_it = zero
    ∧ the_representation.the_click the_atom_on_the_tape = false
    ∧ the_atom_on_the_tape ≠ zero :=
  ⟨two_facts_that_are_true_are_one_fact _ _ the_count_cannot_see_the_swap_and_the_top_card_can.1 (@of_decide_eq_true _ zero.click rfl),
   rfl,
   fun they_are_one => Bool.noConfusion (congrArg the_representation.the_click they_are_one)⟩

--| The reader just sees T T T T.  Eight times.
theorem the_reader_just_sees_the_truth :
    three_cards_every_way.map (fun three_cards =>
        (laid_on_top_of three_cards.1 (laid_on_top_of three_cards.2.1 three_cards.2.2)).equivalation)
      = List.replicate 8 [zero, zero, zero, zero] := rfl

--| Laid on top, the brackets do not matter to the tape.  Four tapes are three are two are one.
theorem laid_on_top_the_brackets_do_not_matter : ∀ this that the_other : Abstraction,
    laid_on_top_of (laid_on_top_of this that) the_other = laid_on_top_of this (laid_on_top_of that the_other)
  | .satire_about _, _, _ => rfl
  | .compile a_fact an_encoding the_rest, that, the_other => by
      show Abstraction.compile a_fact an_encoding (laid_on_top_of (laid_on_top_of the_rest that) the_other) = _
      rw [laid_on_top_the_brackets_do_not_matter the_rest that the_other]; rfl
  | .execute a_fact an_encoding the_rest, that, the_other => by
      show Abstraction.execute a_fact an_encoding (laid_on_top_of (laid_on_top_of the_rest that) the_other) = _
      rw [laid_on_top_the_brackets_do_not_matter the_rest that the_other]; rfl

--| Four cards, every way.  Sixteen.
def four_cards_every_way : List (Abstraction × Abstraction × Abstraction × Abstraction) :=
  ([one_card_written, one_card_watched].map (fun this => three_cards_every_way.map (fun the_rest => (this, the_rest)))).flatten

--| (a × b) × (c × d).  a × ((b × c) × d).  (a × (b × c)) × d.  Three questions.  How many come back?
def how_many_bracketings_click (four_cards : Abstraction × Abstraction × Abstraction × Abstraction) : Nat :=
  ([does_this_click_with_that? (laid_on_top_of four_cards.1 four_cards.2.1) (laid_on_top_of four_cards.2.2.1 four_cards.2.2.2),
    does_this_click_with_that? four_cards.1 (laid_on_top_of (laid_on_top_of four_cards.2.1 four_cards.2.2.1) four_cards.2.2.2),
    does_this_click_with_that? (laid_on_top_of four_cards.1 (laid_on_top_of four_cards.2.1 four_cards.2.2.1)) four_cards.2.2.2].filter
      Option.isSome).length

--| Nine, three, three, one.  Three and one, by three and one.  The transition matrix, on four cards.
theorem four_cards_three_brackets_nine_three_three_one :
    ((four_cards_every_way.filter (fun four_cards => how_many_bracketings_click four_cards == 3)).length,
     (four_cards_every_way.filter (fun four_cards => how_many_bracketings_click four_cards == 2)).length,
     (four_cards_every_way.filter (fun four_cards => how_many_bracketings_click four_cards == 1)).length,
     (four_cards_every_way.filter (fun four_cards => how_many_bracketings_click four_cards == 0)).length) = (9, 3, 3, 1) := by
  decide

--| EPISODE 6.  T=T => T=(F=F) => T=(F=F)=T => (T=F)=(F=T).  Four cards.  Move the brackets.  It is one tape.
--| Asked one way, nothing comes back.  Asked the other, it clicks.  Those looked like proofs.  They were brackets.
theorem true_is_true_is_true_on_false_is_false_on_true :
      does_this_click_with_that? (laid_on_top_of one_card_written one_card_watched)
          (laid_on_top_of one_card_watched one_card_written) = none
    ∧ (does_this_click_with_that? (laid_on_top_of one_card_written (laid_on_top_of one_card_watched one_card_watched))
          one_card_written).isSome = true
    ∧ (does_this_click_with_that? one_card_written one_card_written).isSome = true
    ∧ laid_on_top_of (laid_on_top_of one_card_written one_card_watched) (laid_on_top_of one_card_watched one_card_written)
        = laid_on_top_of (laid_on_top_of one_card_written (laid_on_top_of one_card_watched one_card_watched)) one_card_written
    ∧ (does_this_click_with_that? (laid_on_top_of one_card_watched one_card_written)
          (laid_on_top_of one_card_written one_card_watched)).isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end three_products_and_the_one_inferred

section two_on_the_tape_and_two_in_the_machine
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| One symbol on the tape.  One symbol in the machine.  That is one card.
def a_card_that_says (on_the_tape in_the_machine : Bool) : Abstraction :=
  if in_the_machine then .compile (bitFACT on_the_tape) δδxᵢ carefully_chosen_variable_names
  else .execute (bitFACT on_the_tape) δδxᵢ carefully_chosen_variable_names
def what_the_tape_says (a_card : Abstraction) : Bool := the_representation.the_click (what_the_top_card_holds a_card)

--| T=T.  T=F.  F=T.  F=F.  You have seen the arms.  This is those arms, except each one is a card.
theorem a_card_is_an_arm :
    [a_card_that_says true true, a_card_that_says true false, a_card_that_says false true, a_card_that_says false false].map
      (fun a_card => (what_the_tape_says a_card, what_the_top_card_says a_card))
      = [(true, true), (true, false), (false, true), (false, false)] := by decide

--| (A × B) × (C × D).  A and B are on the tape.  C and D are in the machine.  Sixteen.
def two_on_the_tape_and_two_in_the_machine : List (Abstraction × Abstraction) :=
  [true, false].flatMap fun a => [true, false].flatMap fun b => [true, false].flatMap fun c => [true, false].map fun d =>
    (a_card_that_says a c, a_card_that_says b d)
def does_the_tape_click (two_cards : Abstraction × Abstraction) : Bool :=
  do_these_click? (what_the_tape_says two_cards.1) (what_the_tape_says two_cards.2)
def does_the_machine_click (two_cards : Abstraction × Abstraction) : Bool :=
  (does_this_click_with_that? two_cards.1 two_cards.2).isSome

--| Nine, three, three, one.  You have seen this on four cards.  This is that, except two of the four are on the tape.
theorem two_and_two_are_nine_three_three_one :
      two_on_the_tape_and_two_in_the_machine.length = 16
    ∧ sorted_four_ways (two_on_the_tape_and_two_in_the_machine.map
        (fun two_cards => (does_the_tape_click two_cards, does_the_machine_click two_cards))) = (9, 3, 3, 1) := by decide

--| Two sixteens.  Four in the machine.  Two and two.  They sort alike.
theorem the_two_sixteens_sort_alike :
    sorted_four_ways (two_on_the_tape_and_two_in_the_machine.map
        (fun two_cards => (does_the_tape_click two_cards, does_the_machine_click two_cards)))
    = ((four_cards_every_way.filter (fun four_cards => how_many_bracketings_click four_cards == 3)).length,
       (four_cards_every_way.filter (fun four_cards => how_many_bracketings_click four_cards == 2)).length,
       (four_cards_every_way.filter (fun four_cards => how_many_bracketings_click four_cards == 1)).length,
       (four_cards_every_way.filter (fun four_cards => how_many_bracketings_click four_cards == 0)).length) := by decide

--| Ask the machine and twelve come back.  Ask the tape and twelve come back.  Neither one heard the other.
theorem the_machine_does_not_read_the_tape :
      (two_on_the_tape_and_two_in_the_machine.filter does_the_machine_click).length = 12
    ∧ (two_on_the_tape_and_two_in_the_machine.filter does_the_tape_click).length = 12 := by decide

--| What an arm weighs on the tape, by what an arm weighs in the machine.
def what_the_step_weighs (two_cards : Abstraction × Abstraction) : Nat :=
  the_arm_weight (what_the_tape_says two_cards.1) (what_the_tape_says two_cards.2)
    * the_arm_weight (what_the_top_card_says two_cards.1) (what_the_top_card_says two_cards.2)

--| Nine weigh the arm that clicks, squared.  Six weigh the round trip.  One weighs the arm that does not, squared.
theorem nine_squares_six_round_trips_and_one :
    ((two_on_the_tape_and_two_in_the_machine.filter
        (fun two_cards => what_the_step_weighs two_cards == the_arm_weight false true * the_arm_weight false true)).length,
     (two_on_the_tape_and_two_in_the_machine.filter
        (fun two_cards => what_the_step_weighs two_cards == the_arm_weight false true * the_arm_weight true false)).length,
     (two_on_the_tape_and_two_in_the_machine.filter
        (fun two_cards => what_the_step_weighs two_cards == the_arm_weight true false * the_arm_weight true false)).length)
      = (9, 6, 1) := by decide

end two_on_the_tape_and_two_in_the_machine

section a_spinor_appears
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| One.  Two.  Nothing.  Nothing.  The two is the two you have been halving by.
theorem distance_and_velocity_read_and_the_positions_read_nothing :
      (a_spinor_appears.1.the_reading.length, a_spinor_appears.2.1.the_reading.length,
        a_spinor_appears.2.2.1.the_reading.length, a_spinor_appears.2.2.2.the_reading.length) = (1, 2, 0, 0)
    ∧ a_spinor_appears.2.1.the_reading.length = the_basis.the_reading.length := ⟨rfl, rfl⟩

--| Velocity is one more mark on distance.  Forward.
theorem the_velocity_reads_one_mark_on_the_distance :
    a_spinor_appears.2.1.the_reading = zero :: a_spinor_appears.1.the_reading := rfl

--| The two positions are one and the same.  The reader passes through the first.  It never looks back at the second.
theorem the_reader_never_looks_back :
      the_first_relative_position = the_second_relative_position
    ∧ (∀ anything_at_all : Measurement.{0},
        (Measurement.speed zero another_zero another_zero another_zero Prop Type Prop the_distance anything_at_all).the_reading
          = the_velocity.the_reading)
    ∧ (Measurement.speed zero another_zero another_zero another_zero Prop Type Prop the_velocity the_second_relative_position).the_reading
          ≠ the_velocity.the_reading :=
  ⟨rfl, fun _ => rfl, fun they_read_alike => by cases they_read_alike⟩

end a_spinor_appears

section the_cards_are_the_knowers
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

--| A mapping.  A card.  Another card.  One line.
def throw_three_cards (a_mapping : Abstraction → Abstraction) (this : Abstraction) : Abstraction → Abstraction :=
  fun that => laid_on_top_of (a_mapping this) that

def thrown (a_bit : Bool) : Abstraction := a_card_that_says a_bit a_bit

--| The cards click exactly when the knower believes it.  Same three.  Same one.
theorem proving_theorems_about_proving_theorems : ∀ trues falses : Bool,
    (does_this_click_with_that? (thrown trues) (thrown falses)).isSome = true
      ↔ the_knower_logically_infers_b_from_a (trues = true) (falses = true) := by
  intro frictive_slip predictive_slip
  rw [yo_dawg_we_put_a_theorem_prover_in_your_theorem_prover]
  cases frictive_slip <;> cases predictive_slip <;> decide

--| Two cards and three ways to throw them.  Five.
def five_by_laying_one_on_another (this that : Bool) : List Abstraction :=
  [thrown this, thrown that, throw_three_cards id (thrown this) (thrown that),
   throw_three_cards consider_a_metaphor_about (thrown this) (thrown that),
   throw_three_cards the_mapping_episode_seven_wrote (thrown this) (thrown that)]

--| Thrown as dealt, the count is the two counts.
theorem thrown_as_dealt_the_count_is_the_two_counts (this that : Bool) :
    compute_the_length_of (count_the_symbols_in (throw_three_cards id (thrown this) (thrown that)))
      = compute_the_length_of (count_the_symbols_in (thrown this)) + compute_the_length_of (count_the_symbols_in (thrown that)) := by
  cases this <;> cases that <;> rfl

end the_cards_are_the_knowers

section two_readings_and_no_step_at_all
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

theorem the_number_goes_in_front (some_symbols : Int) (a_number : Nat) :
    some_symbols * (OfNat.ofNat a_number : Int) = OfNat.ofNat a_number * some_symbols := Int.mul_comm _ _
--| Spread it out.  Sort it.  Numbers in front.  Count.
macro "count_it_up" : tactic => `(tactic| (
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.reduceMul]
  try simp only [← Int.mul_assoc]
  try simp only [the_number_goes_in_front]
  omega))

--| Read it once.  Read it again twice as far.  The thirteen is gone.
theorem two_readings_and_the_bent_card_is_gone (here a_step : Int) :
    4 * (the_residual_at (here + a_step) - the_residual_at here) - (the_residual_at (here + 2 * a_step) - the_residual_at here)
      = (26 * here - 36) * (2 * a_step) := by
  simp only [the_jacobian_free_difference_is_exact]
  count_it_up

--| Three and one will not do it.  Four and one.
theorem three_of_the_one_reading_will_not_do :
    3 * (the_residual_at (0 + 1) - the_residual_at 0) - (the_residual_at (0 + 2 * 1) - the_residual_at 0) ≠ (26 * 0 - 36) * (2 * 1) := by
  decide

def a_quartic (a₀ a₁ a₂ a₃ a₄ here : Int) : Int :=
  a₀ + a₁ * here + a₂ * (here * here) + a₃ * (here * here * here) + a₄ * (here * here * here * here)
def how_it_slopes (a₁ a₂ a₃ a₄ here : Int) : Int :=
  a₁ + 2 * (a₂ * here) + 3 * (a₃ * (here * here)) + 4 * (a₄ * (here * here * here))
--| Two posts.  A value and a slope at each.  Four of what the element says is in the middle.
def four_of_what_the_element_says (a₀ a₁ a₂ a₃ a₄ half_a_panel : Int) : Int :=
  2 * (a_quartic a₀ a₁ a₂ a₃ a₄ (-half_a_panel) + a_quartic a₀ a₁ a₂ a₃ a₄ half_a_panel)
    + half_a_panel * (how_it_slopes a₁ a₂ a₃ a₄ (-half_a_panel) - how_it_slopes a₁ a₂ a₃ a₄ half_a_panel)

--| It misses.  By the fourth term and nothing else.
theorem the_element_misses_by_the_fourth_term (a₀ a₁ a₂ a₃ a₄ half_a_panel : Int) :
    four_of_what_the_element_says a₀ a₁ a₂ a₃ a₄ half_a_panel
      = 4 * a₀ - 4 * (a₄ * (half_a_panel * half_a_panel * half_a_panel * half_a_panel)) := by
  simp only [four_of_what_the_element_says, a_quartic, how_it_slopes]
  count_it_up

--| Two panels, one twice the other.  Sixteen and one.  It does not miss.
theorem two_panels_and_the_element_does_not_miss (a₀ a₁ a₂ a₃ a₄ half_a_panel : Int) :
    16 * four_of_what_the_element_says a₀ a₁ a₂ a₃ a₄ half_a_panel - four_of_what_the_element_says a₀ a₁ a₂ a₃ a₄ (2 * half_a_panel)
      = 15 * (4 * a₀) := by
  simp only [the_element_misses_by_the_fourth_term]
  count_it_up

--| Four and one will not do it here.  Sixteen and one.
theorem four_and_one_will_not_do_here :
    4 * four_of_what_the_element_says 0 0 0 0 1 1 - four_of_what_the_element_says 0 0 0 0 1 2 ≠ 3 * (4 * 0) := by decide

end two_readings_and_no_step_at_all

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
  have in_the_mirror : you_re_a_daisy_if_you_do (face_down the_knowers_bit) = godel_got_dunked_on (you_re_a_daisy_if_you_do the_knowers_bit) := by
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

def the_panels_after (halvings : Nat) : Area := grow_the_metaphor (ast₁ + ast₁) (some_proof_of_length halvings)

def a_smooth_talker : Area × Area → an_interpretation × an_interpretation := fun _nothing_to_see_here => (QED_by_RFL, QED_by_RFL)
def a_card_up_the_sleeve : Area × Area → an_interpretation × an_interpretation :=
  fun this_of_that => (if no_computable_difference_between (throw_the_first this_of_that * (ast₁ + ast₁ + ast₁)) (throw_the_second this_of_that) then assume ast₁ else QED_by_RFL, QED_by_RFL)
def a_dog_eared_card : Area × Area → an_interpretation × an_interpretation :=
  fun this_of_that => (QED_by_RFL, if no_computable_difference_between this_of_that.1 ast₀ then assume ast₁ else QED_by_RFL)

def what_the_mesh_sees (some_theory : Area × Area → an_interpretation × an_interpretation) : Nat → Nat → an_interpretation × an_interpretation :=
  fun halvings fencepost => some_theory (some_proof_of_length fencepost, the_panels_after halvings)

def the_middle_of_a_panel (panels : Area) (the_left_post the_right_post : an_interpretation × an_interpretation) : an_interpretation :=
  a_proof_of once_around_the_integral * assume panels * (the_left_post.1 + the_right_post.1) + (the_left_post.2 - the_right_post.2)
def what_is_there_at_the_middle (seen : Nat → Nat → an_interpretation × an_interpretation) (halvings panel : Nat) : an_interpretation :=
  a_proof_of twice_around_the_integral * assume (the_panels_after halvings)
    * (seen (halvings + the_fencepost_bug) (a_spinor_appears.2.1.the_reading.length * panel + the_fencepost_bug)).1
def what_the_element_says_is_there (seen : Nat → Nat → an_interpretation × an_interpretation) (halvings panel : Nat) : an_interpretation :=
  the_middle_of_a_panel (the_panels_after halvings) (seen halvings panel) (seen halvings (panel + 1))

@[reducible] def within_one_part_in (tolerance the_limit : Area) (the_miss : an_interpretation) : Prop :=
  ¬ (the_limit + the_miss.contravariance * tolerance < the_miss.covariance * tolerance)
    ∧ ¬ (the_limit + the_miss.covariance * tolerance < the_miss.contravariance * tolerance)

def at_rest (seen : Nat → Nat → an_interpretation × an_interpretation) (tolerance halvings : Nat) : Prop :=
  ∀ panel, panel < a_spinor_appears.2.1.the_reading.length ^ halvings →
    within_one_part_in (some_proof_of_length tolerance) (some_proof_of_length twice_around_the_integral * the_panels_after halvings)
      (what_is_there_at_the_middle seen halvings panel - what_the_element_says_is_there seen halvings panel)

def is_it_at_rest? (seen : Nat → Nat → an_interpretation × an_interpretation) (tolerance halvings : Nat) : FACT :=
  { truth := at_rest seen tolerance halvings, click := Nat.decidableBallLT _ _ }

--| HOW IT CLICKS WITH THE COMPILER.  Once around is four, twice around is eight, the basis is two and the bug is one.
theorem the_middle_of_a_panel_as_the_compiler_has_it (panels : Area) (the_left_post the_right_post : an_interpretation × an_interpretation) :
    the_middle_of_a_panel panels the_left_post the_right_post
      = a_proof_of 4 * assume panels * (the_left_post.1 + the_right_post.1) + (the_left_post.2 - the_right_post.2) := rfl
theorem what_is_there_at_the_middle_as_the_compiler_has_it (seen : Nat → Nat → an_interpretation × an_interpretation) (halvings panel : Nat) :
    what_is_there_at_the_middle seen halvings panel
      = a_proof_of 8 * assume (the_panels_after halvings) * (seen (halvings + 1) (2 * panel + 1)).1 := rfl
theorem the_panels_double_every_time (halvings : Nat) : compute_the_length_of (the_panels_after halvings) = 2 ^ halvings := by
  rw [the_panels_after, exponentiating, some_proof_of_length_is_as_long_as_asked, the_trick_to_addition]; rfl

theorem two_to_anything_is_one_or_two_past_the_threes (halvings : Nat) : 2 ^ halvings % 3 = 1 ∨ 2 ^ halvings % 3 = 2 := by
  induction halvings with
  | zero => exact Or.inl rfl
  | succ the_last_halving the_rest_of_the_proof =>
    rw [Nat.pow_succ]; generalize 2 ^ the_last_halving = panels at the_rest_of_the_proof ⊢
    cases the_rest_of_the_proof with
    | inl one_past => exact Or.inr (by omega)
    | inr two_past => exact Or.inl (by omega)

theorem a_third_is_never_a_fencepost (halvings fencepost : Nat) :
    ¬ no_computable_difference_between (some_proof_of_length fencepost * (ast₁ + ast₁ + ast₁)) (the_panels_after halvings) := by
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

theorem nothing_is_owed_and_nothing_is_held : pick_some_meaning QED_by_RFL = 0 := by
  rw [QED_by_RFL, the_integral_meaning_of_a_number]; rfl

theorem the_miss_clicks_with_the_compiler (seen : Nat → Nat → an_interpretation × an_interpretation) (halvings panel : Nat) :
    pick_some_meaning (what_is_there_at_the_middle seen halvings panel - what_the_element_says_is_there seen halvings panel)
      = 8 * ((2 ^ halvings : Nat) : Int) * pick_some_meaning (seen (halvings + 1) (2 * panel + 1)).1
          - (4 * ((2 ^ halvings : Nat) : Int) * (pick_some_meaning (seen halvings panel).1 + pick_some_meaning (seen halvings (panel + 1)).1)
              + (pick_some_meaning (seen halvings panel).2 - pick_some_meaning (seen halvings (panel + 1)).2)) := by
  simp only [what_is_there_at_the_middle_as_the_compiler_has_it, what_the_element_says_is_there,
              the_middle_of_a_panel_as_the_compiler_has_it, the_meaning_of_subtraction, the_meaning_of_addition, the_meaning_of_multiplication,
              the_integral_meaning_of_a_number, is_obviously_an_integer, the_panels_double_every_time]

theorem being_within_tolerance_clicks_with_the_compiler (tolerance the_limit : Area) (the_miss : an_interpretation) :
    within_one_part_in tolerance the_limit the_miss
      ↔ (compute_the_length_of tolerance : Int) * pick_some_meaning the_miss ≤ (compute_the_length_of the_limit : Int)
          ∧ (compute_the_length_of tolerance : Int) * (- pick_some_meaning the_miss) ≤ (compute_the_length_of the_limit : Int) := by
  simp only [within_one_part_in, obviously_bigger_than_before, the_trick_to_addition, the_trick_to_multiplication, pick_some_meaning]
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
    compute_the_length_of (some_proof_of_length twice_around_the_integral * the_panels_after halvings) = 8 * 2 ^ halvings := by
  show compute_the_length_of (some_proof_of_length 8 * the_panels_after halvings) = 8 * 2 ^ halvings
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
  ⟨0, fun _T_ _T_ _T_ _T_ _T_ => (metaphorically_speaking_of_course _ _).2 rfl⟩

theorem a_card_up_the_sleeve_is_not : ¬ continuous_at_a_third a_card_up_the_sleeve := by
  intro ⟨near_enough, every_post_beside_it⟩
  have the_post_before : 3 * (2 ^ near_enough / 3) ≤ 2 ^ near_enough ∧ 2 ^ near_enough < 3 * (2 ^ near_enough / 3) + 3 := by
    generalize 2 ^ near_enough = panels; constructor <;> omega
  have obviously_false := every_post_beside_it near_enough (2 ^ near_enough / 3) (Nat.le_refl _) the_post_before.1 the_post_before.2
  simp only [a_card_up_the_sleeve, if_neg (a_third_is_never_a_fencepost _ _),
    if_pos (by decide : no_computable_difference_between (ast₁ * (ast₁ + ast₁ + ast₁)) (ast₁ + ast₁ + ast₁))] at obviously_false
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
theorem only_the_corner_is_the_corner (fencepost : Nat) : no_computable_difference_between (some_proof_of_length fencepost) ast₀ ↔ fencepost = 0 := by
  rw [apparent_sameness_clicks_with_the_compiler, some_proof_of_length_is_as_long_as_asked]; exact Iff.rfl

theorem what_a_dog_eared_card_says (halvings fencepost : Nat) :
    pick_some_meaning (what_the_mesh_sees a_dog_eared_card halvings fencepost).1 = 0
      ∧ pick_some_meaning (what_the_mesh_sees a_dog_eared_card halvings fencepost).2 = if fencepost = 0 then 1 else 0 := by
  refine ⟨nothing_is_owed_and_nothing_is_held, ?_⟩
  simp only [what_the_mesh_sees, a_dog_eared_card, only_the_corner_is_the_corner]
  by_cases the_corner : fencepost = 0
  · rw [if_pos the_corner, if_pos the_corner, the_integral_meaning_of_a_number]; rfl
  · rw [if_neg the_corner, if_neg the_corner]; exact nothing_is_owed_and_nothing_is_held

theorem a_dog_eared_card_is_at_rest_exactly_when (tolerance halvings : Nat) :
    (is_it_at_rest? (what_the_mesh_sees a_dog_eared_card) tolerance halvings).truth ↔ tolerance ≤ 8 * 2 ^ halvings := by
  have the_miss_at (panel : Nat) :
      pick_some_meaning (what_is_there_at_the_middle (what_the_mesh_sees a_dog_eared_card) halvings panel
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
    (is_it_at_rest? (what_the_mesh_sees a_dog_eared_card) episode8_description.length halvings).truth
      ↔ once_around_the_integral ≤ halvings := by
  show _ ↔ 4 ≤ halvings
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
  rw [metaphorically_speaking_of_course, the_bend_of_a_panel, the_meaning_of_subtraction]
  simp only [what_the_mesh_sees, a_smooth_talker, nothing_is_owed_and_nothing_is_held]; rfl

theorem a_card_up_the_sleeve_has_no_bend_either (halvings panel : Nat) :
    by_propositional_extension (the_bend_of_a_panel (what_the_mesh_sees a_card_up_the_sleeve) halvings panel) QED_by_RFL := by
  rw [the_mesh_sees_the_same_thing_either_way]; exact a_smooth_talker_has_no_bend halvings panel

theorem a_dog_eared_card_bends_on_the_first_panel_and_no_other (halvings panel : Nat) :
    by_propositional_extension (the_bend_of_a_panel (what_the_mesh_sees a_dog_eared_card) halvings panel) QED_by_RFL ↔ panel ≠ 0 := by
  rw [metaphorically_speaking_of_course, the_bend_of_a_panel, the_meaning_of_subtraction,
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
  rw [metaphorically_speaking_of_course]
  simp only [the_middle_of_a_panel_as_the_compiler_has_it, read_from_the_other_end, the_meaning_of_addition, the_meaning_of_multiplication,
    the_meaning_of_subtraction, the_meaning_of_negation, the_integral_meaning_of_a_number, is_obviously_an_integer]
  rw [Int.add_comm (pick_some_meaning the_right_post.1)]
  omega

theorem the_bend_is_the_same_from_either_end (the_left_post the_right_post : an_interpretation × an_interpretation) :
    by_propositional_extension
      ((read_from_the_other_end the_left_post).2 - (read_from_the_other_end the_right_post).2)
      (the_right_post.2 - the_left_post.2) := by
  rw [metaphorically_speaking_of_course]
  simp only [read_from_the_other_end, the_meaning_of_subtraction, the_meaning_of_negation]
  omega

theorem the_slope_is_what_is_owed (a_post : an_interpretation × an_interpretation) :
    pick_some_meaning (read_from_the_other_end a_post).1 = pick_some_meaning a_post.1
      ∧ pick_some_meaning (read_from_the_other_end a_post).2 = - pick_some_meaning a_post.2 :=
  ⟨rfl, the_meaning_of_negation _⟩

theorem read_from_the_other_end_and_back_is_as_it_was (a_post : an_interpretation × an_interpretation) :
    by_propositional_extension (read_from_the_other_end (read_from_the_other_end a_post)).2 a_post.2 := by
  rw [metaphorically_speaking_of_course]
  simp only [read_from_the_other_end, the_meaning_of_negation]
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
    (some_proof_of_length once_around_the_integral)
    ((to_a_hundred_and_six_parts_it_is_four_halvings _).2 (Nat.le_of_eq (some_proof_of_length_is_as_long_as_asked once_around_the_integral).symm))

--| UP TO THE REALS.  A real is only ever described: at every halving, this of that, with the next post for its other wall.
--| So a real place is a place at every halving, and two of them are one place when neither could ever happen after the
--| other's next post.  That is said of every pair of halvings, so it does not click: the knower hands the click in.  A post
--| is a place at every halving, the same post on finer panels.  A third is a place at every halving, the post before it.
--| With the knower's click the card up the sleeve can be dealt at all: one thing where the place is one with a third, and
--| nothing where it is not.  And the mesh never needs the click.  A post and a third part where anyone can look: two
--| halvings on if the post is past a third, three if it is under.  So whatever click is handed in, the mesh sees the same
--| thing either way.
def exactly_the_same_ball (this_of_that : Area × Area) : Area × Area := (this_of_that.1 + ast₁, this_of_that.2)

--| The Causal Law:
@[reducible] def this_must_happen_before_that (this that : Area × Area) : Prop := ¬ (that.1 * this.2 < this.1 * that.2)

theorem outta_IP_Spaces (x y : Quot this_must_happen_before_that) : x = y := by
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b =>
      by_cases more : b.1 * a.2 < a.1 * b.2
      · refine (Quot.sound (r := this_must_happen_before_that) ?_).symm
        show ¬ (a.1 * b.2 < b.1 * a.2)
        exact fun back => Nat.lt_asymm ((obviously_bigger_than_before _ _).1 more) ((obviously_bigger_than_before _ _).1 back)
      · exact Quot.sound (r := this_must_happen_before_that) more

instance : Subsingleton (Quot this_must_happen_before_that) := ⟨outta_IP_Spaces⟩

def the_banach_tarski_false_shuffle (here there : Nat → Area × Area) : Prop :=
  ∀ sooner later, this_must_happen_before_that (here sooner) (exactly_the_same_ball (there later))
                    ∧ this_must_happen_before_that (there sooner) (exactly_the_same_ball (here later))

def a_fencepost_as_a_place (halvings fencepost : Nat) : Nat → Area × Area :=
  fun more_halvings => (some_proof_of_length (fencepost * a_spinor_appears.2.1.the_reading.length ^ more_halvings), the_panels_after (halvings + more_halvings))
def a_third_as_a_place : Nat → Area × Area :=
  fun halvings => (some_proof_of_length (a_spinor_appears.2.1.the_reading.length ^ halvings / the_only_logical_inconsistency.infer.length), the_panels_after halvings)
theorem a_fencepost_as_a_place_as_the_compiler_has_it (halvings fencepost more_halvings : Nat) :
    a_fencepost_as_a_place halvings fencepost more_halvings
      = (some_proof_of_length (fencepost * 2 ^ more_halvings), the_panels_after (halvings + more_halvings)) := rfl
theorem a_third_as_a_place_as_the_compiler_has_it (halvings : Nat) :
    a_third_as_a_place halvings = (some_proof_of_length (2 ^ halvings / 3), the_panels_after halvings) := rfl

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
  simp only [this_must_happen_before_that, exactly_the_same_ball, a_fencepost_as_a_place_as_the_compiler_has_it, a_third_as_a_place_as_the_compiler_has_it, obviously_bigger_than_before,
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
  have either_way : ∀ sooner later, this_must_happen_before_that (a_third_as_a_place sooner) (exactly_the_same_ball (a_third_as_a_place later)) := by
    intro sooner later
    simp only [this_must_happen_before_that, exactly_the_same_ball, a_third_as_a_place_as_the_compiler_has_it, obviously_bigger_than_before,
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
  ⟨0, fun _ _ _ _ _ => (metaphorically_speaking_of_course _ _).2 rfl⟩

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
    what_a_card_leaves any_round_trip a_card a_card = 0 ∧ what_a_card_leaves any_round_trip a_card (godel_got_dunked_on a_card) = 0 :=
  ⟨(do_the_rite any_round_trip a_card).1.1, (do_the_rite any_round_trip a_card).2.1⟩

theorem on_what_the_mirror_holds_up_a_card_leaves_what_is_turned_over_by_itself_owed (any_round_trip : Int) (a_card : Int × Int) :
    what_a_card_leaves any_round_trip a_card (what_if_zero_exists_because a_card) = - (any_round_trip * a_card.2 * a_card.2) := by
  simp only [it_is_simply_the_case_that, what_a_card_leaves, the_absurd_product_whatever_the_round_trip, what_if_zero_exists_because, Int.mul_zero, Int.add_zero,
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
  | 0, 0 => (a_proof_of (what_a_card_leaves any_round_trip a_card (godel_got_dunked_on a_card)), a_proof_of (- what_the_two_cards_are_apart_by_itself any_round_trip a_card))
  | 0, _ + 1 => (a_proof_of (what_a_card_leaves any_round_trip a_card a_card), a_proof_of (what_the_two_cards_are_apart_by_itself any_round_trip a_card))
  | _ + 1, _ => (a_proof_of (what_a_card_leaves any_round_trip a_card (what_if_zero_exists_because a_card)), QED_by_RFL)

theorem on_that_panel_the_element_says_exactly_what_is_there (any_round_trip : Int) (a_card : Int × Int) :
    pick_some_meaning (what_is_there_at_the_middle (the_panel_between_a_card_and_its_opposite any_round_trip a_card) 0 0
        - what_the_element_says_is_there (the_panel_between_a_card_and_its_opposite any_round_trip a_card) 0 0) = 0 := by
  rw [the_miss_clicks_with_the_compiler]
  simp only [the_panel_between_a_card_and_its_opposite, is_obviously_an_integer,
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
    pick_some_meaning (what_is_there_at_the_middle (the_panel_between_a_card_and_its_opposite any_round_trip a_card) halvings panel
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
    simp only [the_panel_between_a_card_and_its_opposite, is_obviously_an_integer,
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

--| And back.  Name a number; here is the tape.
def the_tape_that_spells : Nat → Nat → List FACT
  | 0, _ => []
  | so_many + 1, a_number =>
    if 2 ^ so_many ≤ a_number then bitFACT true :: the_tape_that_spells so_many (a_number - 2 ^ so_many)
    else bitFACT false :: the_tape_that_spells so_many a_number

theorem the_tape_that_spells_is_as_long_as_asked : ∀ so_many a_number, (the_tape_that_spells so_many a_number).length = so_many
  | 0, _ => rfl
  | so_many + 1, a_number => by
    unfold the_tape_that_spells
    by_cases not_under : 2 ^ so_many ≤ a_number
    · rw [if_pos not_under, List.length_cons, the_tape_that_spells_is_as_long_as_asked]
    · rw [if_neg not_under, List.length_cons, the_tape_that_spells_is_as_long_as_asked]

--| It spells it.
theorem the_tape_that_spells_it_spells_it : ∀ so_many a_number, a_number < 2 ^ so_many →
    what_the_tape_spells (the_tape_that_spells so_many a_number) = a_number
  | 0, a_number, it_is_under => by
    have : a_number < 1 := it_is_under
    show 0 = a_number
    omega
  | so_many + 1, a_number, it_is_under => by
    have twice : 2 ^ (so_many + 1) = 2 ^ so_many + 2 ^ so_many := by rw [Nat.pow_succ]; omega
    rw [twice] at it_is_under
    have it_clicks : the_representation.the_click (bitFACT true) = true := rfl
    have it_does_not : the_representation.the_click (bitFACT false) = false := rfl
    unfold the_tape_that_spells
    by_cases not_under : 2 ^ so_many ≤ a_number
    · rw [if_pos not_under]
      show (if the_representation.the_click (bitFACT true) = true then 2 ^ (the_tape_that_spells so_many (a_number - 2 ^ so_many)).length else 0)
            + what_the_tape_spells (the_tape_that_spells so_many (a_number - 2 ^ so_many)) = a_number
      rw [it_clicks, if_pos rfl, the_tape_that_spells_is_as_long_as_asked,
        the_tape_that_spells_it_spells_it so_many (a_number - 2 ^ so_many) (by omega)]
      omega
    · rw [if_neg not_under]
      show (if the_representation.the_click (bitFACT false) = true then 2 ^ (the_tape_that_spells so_many a_number).length else 0)
            + what_the_tape_spells (the_tape_that_spells so_many a_number) = a_number
      rw [it_does_not, if_neg (by decide), the_tape_that_spells_it_spells_it so_many a_number (by omega)]
      omega

--| Every number has a tape.  It is under two to itself, so a tape that long will do.
theorem a_number_is_under_two_to_itself : ∀ a_number : Nat, a_number < 2 ^ a_number
  | 0 => by decide
  | a_number + 1 => by
    have so_far := a_number_is_under_two_to_itself a_number
    rw [Nat.pow_succ]; omega

theorem every_number_is_spelled (a_number : Nat) : ∃ the_tape : List FACT, what_the_tape_spells the_tape = a_number :=
  ⟨the_tape_that_spells a_number a_number, the_tape_that_spells_it_spells_it a_number a_number (a_number_is_under_two_to_itself a_number)⟩

--| Spell a tape, write it again: not the same facts.  The same clicks.
theorem written_again_the_tape_clicks_as_it_did : ∀ the_tape : List FACT,
    (the_tape_that_spells the_tape.length (what_the_tape_spells the_tape)).map the_representation.the_click
      = the_tape.map the_representation.the_click
  | [] => rfl
  | a_fact :: the_rest => by
    have it_is_under := what_the_tape_spells_is_a_fencepost_of_its_own_length the_rest
    have so_far := written_again_the_tape_clicks_as_it_did the_rest
    have it_clicks : the_representation.the_click (bitFACT true) = true := rfl
    have it_does_not : the_representation.the_click (bitFACT false) = false := rfl
    cases how_it_clicks : the_representation.the_click a_fact
    · have spelled : what_the_tape_spells (a_fact :: the_rest) = what_the_tape_spells the_rest := by
        show (if the_representation.the_click a_fact = true then 2 ^ the_rest.length else 0) + what_the_tape_spells the_rest = _
        rw [how_it_clicks, if_neg (by decide), Nat.zero_add]
      rw [spelled]
      show (the_tape_that_spells (the_rest.length + 1) (what_the_tape_spells the_rest)).map _ = _
      unfold the_tape_that_spells
      rw [if_neg (Nat.not_le_of_lt it_is_under), List.map_cons, List.map_cons, so_far, it_does_not, how_it_clicks]
    · have spelled : what_the_tape_spells (a_fact :: the_rest) = 2 ^ the_rest.length + what_the_tape_spells the_rest := by
        show (if the_representation.the_click a_fact = true then 2 ^ the_rest.length else 0) + what_the_tape_spells the_rest = _
        rw [how_it_clicks, if_pos rfl]
      rw [spelled]
      show (the_tape_that_spells (the_rest.length + 1) (2 ^ the_rest.length + what_the_tape_spells the_rest)).map _ = _
      unfold the_tape_that_spells
      rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.map_cons, List.map_cons, so_far, it_clicks, how_it_clicks]

--| Two tapes as long as each other that spell one number click alike.  The number is the tape, up to the click.
theorem tapes_of_one_length_that_spell_alike_click_alike (this_tape that_tape : List FACT)
    (as_long : this_tape.length = that_tape.length) (spelled_alike : what_the_tape_spells this_tape = what_the_tape_spells that_tape) :
    this_tape.map the_representation.the_click = that_tape.map the_representation.the_click := by
  rw [← written_again_the_tape_clicks_as_it_did this_tape, ← written_again_the_tape_clicks_as_it_did that_tape, as_long, spelled_alike]

--| One more truth on the end: twice, and one more.
theorem one_more_truth_on_the_end_is_twice_and_one_more : ∀ the_tape : List FACT,
    what_the_tape_spells (the_tape ++ [bitFACT true]) = 2 * what_the_tape_spells the_tape + 1
  | [] => rfl
  | a_fact :: the_rest => by
    have so_far := one_more_truth_on_the_end_is_twice_and_one_more the_rest
    show (if the_representation.the_click a_fact = true then 2 ^ (the_rest ++ [bitFACT true]).length else 0)
          + what_the_tape_spells (the_rest ++ [bitFACT true])
        = 2 * ((if the_representation.the_click a_fact = true then 2 ^ the_rest.length else 0) + what_the_tape_spells the_rest) + 1
    rw [so_far, List.length_append, List.length_cons, List.length_nil, Nat.pow_succ]
    cases the_representation.the_click a_fact
    · rw [if_neg (by decide), if_neg (by decide)]; omega
    · rw [if_pos rfl, if_pos rfl]; omega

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

--| The root for the fact face down is the root in the mirror.
theorem the_root_face_down_is_the_root_in_the_mirror (the_knowers_bit : FACT) :
    you_re_a_daisy_if_you_do (face_down the_knowers_bit) = godel_got_dunked_on (you_re_a_daisy_if_you_do the_knowers_bit) := by
  rw [the_root_is_where_the_rite_lands, the_opposite_clicks_the_other_way, the_whiskey_is_the_mirror, ← the_root_is_where_the_rite_lands]

--| THREE ROUND TRIPS.  With the rule, no whole number squares to it.  With the arm struck, nothing: the two cards are one.
--| With no rule, every arm weighed as the arm that clicks: a square, and the root is whole.
theorem with_the_rule_struck_and_with_no_rule (a_card : Int × Int) :
    (∀ whole : Int, whole * whole ≠ the_round_trip)
      ∧ what_the_two_cards_are_apart_by_itself 0 a_card = 0
      ∧ what_the_two_cards_are_apart_by_itself ((the_arm_weight false true : Int) * (the_arm_weight false true : Int)) a_card
          = ((the_arm_weight false true : Int) * a_card.2 + (the_arm_weight false true : Int) * a_card.2)
              * ((the_arm_weight false true : Int) * a_card.2 + (the_arm_weight false true : Int) * a_card.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro whole squares
    have ninety : the_round_trip = 90 := by decide
    rw [ninety] at squares
    have : whole.natAbs * whole.natAbs = 90 := by
      have as_a_count : ((whole.natAbs * whole.natAbs : Nat) : Int) = whole * whole := by
        rw [Int.natCast_mul]; exact Int.natAbs_mul_self' whole
      exact Int.ofNat.inj (show Int.ofNat (whole.natAbs * whole.natAbs) = Int.ofNat 90 from as_a_count.trans squares)
    by_cases small : whole.natAbs ≤ 9
    · have := Nat.mul_le_mul small small; omega
    · have big : 10 ≤ whole.natAbs := by omega
      have := Nat.mul_le_mul big big; omega
  · rw [by_the_rite_in_wave_numbers_it_is_four_of_what_is_turned_over_by_itself]; simp only [Int.zero_mul, Int.mul_zero]
  · rw [by_the_rite_in_wave_numbers_it_is_four_of_what_is_turned_over_by_itself]
    generalize ((the_arm_weight false true : Nat) : Int) = the_weight
    generalize a_card.2 = by_the_root
    have the_same : the_weight * by_the_root * (the_weight * by_the_root) = the_weight * the_weight * by_the_root * by_the_root := by
      rw [Int.mul_assoc the_weight by_the_root, Int.mul_left_comm by_the_root the_weight by_the_root, ← Int.mul_assoc, ← Int.mul_assoc]
    simp only [Int.add_mul, Int.mul_add, the_same]
    generalize the_weight * the_weight * by_the_root * by_the_root = squared
    omega

--| The hand and its metaphor.  One computation.  One sophism.  Twice through your machine is once through theirs.
abbrev it_was_one_computation_all_along (the_tape : List FACT) : Prop :=
    what_the_tape_computes (consider_a_metaphor_about (what_this_could_mean_about the_tape))
      = what_the_tape_computes (what_this_could_mean_about the_tape)
  ∧ the_turns_out_of_all_of (what_the_tape_computes (consider_a_metaphor_about (what_this_could_mean_about the_tape)))
      = the_turns_out_of_all_of (what_the_tape_computes (what_this_could_mean_about the_tape))
  ∧ what_the_machine_you_made_makes_of (what_the_machine_you_made_makes_of (what_this_could_mean_about the_tape))
      = what_the_machine_you_were_dealt_makes_of (what_this_could_mean_about the_tape)

--| Ask QED of the hand.  On the tape, from orbit, three ways at once.  Nothing.  Nothing.  One, and it is Newton's.
abbrev asked_the_wrong_way_round_nothing_comes_back (the_tape : List FACT) : Prop :=
    does_this_click_with_that? (consider_a_metaphor_about (what_this_could_mean_about the_tape)) (what_this_could_mean_about the_tape) = none
  ∧ a_theory_of_orbital_dynamics.{0} (consider_a_metaphor_about (what_this_could_mean_about the_tape))
      (what_the_tape_looks_like_from_orbit (what_this_could_mean_about the_tape)) = none
  ∧ how_many_questions_came_back
      (this_against_that (consider_a_metaphor_about (what_this_could_mean_about the_tape)) (what_this_could_mean_about the_tape)) = 1

--| Ask the hand of QED.  All three come back.
abbrev asked_the_right_way_round_it_all_comes_back (the_tape : List FACT) : Prop :=
    how_many_questions_came_back
      (this_against_that (what_this_could_mean_about the_tape) (consider_a_metaphor_about (what_this_could_mean_about the_tape))) = 3

--| A quarter, a half, one: halted.  The one you infer: still waiting.
abbrev three_turns_halted_and_one_is_still_waiting (the_tape : List FACT) : Prop :=
    what_each_term_holds (the_turns_out_of (what_the_tape_computes (write_this_down the_tape))) = [1, 2, 2, 2, 2]

--| Add it up or multiply it out.  Neither notices which was written and which was watched.
abbrev adding_and_multiplying_do_not_notice (the_tape : List FACT) : Prop :=
    (as_a_sum (consider_a_metaphor_about (what_this_could_mean_about the_tape))).euclid = (as_a_sum (what_this_could_mean_about the_tape)).euclid
  ∧ Product.le (as_a_product (what_this_could_mean_about the_tape)) (as_a_product (consider_a_metaphor_about (what_this_could_mean_about the_tape)))
  ∧ Product.le (as_a_product (consider_a_metaphor_about (what_this_could_mean_about the_tape))) (as_a_product (what_this_could_mean_about the_tape))

--| The hand is a hypothesis and reads back all the way.  Its metaphor is a theory and stops at the seam.
abbrev the_hand_is_only_a_hypothesis (the_tape : List FACT) : Prop :=
    (as_a_science (what_this_could_mean_about the_tape)).method.length = 1
  ∧ (as_a_science (consider_a_metaphor_about (what_this_could_mean_about the_tape))).method.length = the_tape.length + 1
  ∧ (as_far_as_it_answers (what_this_could_mean_about the_tape)).unknown.length = the_tape.length + the_tape.length + 1
  ∧ (as_far_as_it_answers (consider_a_metaphor_about (what_this_could_mean_about the_tape))).unknown.length = the_tape.length

--| Knowledge has a dead arm.  Truth has the same arm, turned over.
abbrev knowledge_has_a_dead_arm_and_truth_turns_it_over (the_knowers_bit : FACT) : Prop :=
    ¬ Knowledge.le (.ledger True the_knowers_bit (.jarjar True)) (.jarjar False)
  ∧ Truth.le (.but (.the_proof True) True (.logically True)) (.logically False)
  ∧ ¬ Truth.le (.but (.the_proof True) True (.logically True)) (.logically True)

--| Every layer, on the knower's bit laid on the tape.
theorem every_layer_says_so (the_knowers_bit : FACT) (the_rest_of_the_tape : List FACT) :
      it_was_one_computation_all_along (the_knowers_bit :: the_rest_of_the_tape)
    ∧ asked_the_wrong_way_round_nothing_comes_back (the_knowers_bit :: the_rest_of_the_tape)
    ∧ asked_the_right_way_round_it_all_comes_back (the_knowers_bit :: the_rest_of_the_tape)
    ∧ three_turns_halted_and_one_is_still_waiting (the_knowers_bit :: the_rest_of_the_tape)
    ∧ adding_and_multiplying_do_not_notice (the_knowers_bit :: the_rest_of_the_tape)
    ∧ the_hand_is_only_a_hypothesis (the_knowers_bit :: the_rest_of_the_tape)
    ∧ knowledge_has_a_dead_arm_and_truth_turns_it_over the_knowers_bit :=
  have the_variation := three_come_back_whole_and_one_comes_back_newtons the_knowers_bit the_rest_of_the_tape
  have the_products := the_hand_and_its_metaphor_compare_both_ways the_knowers_bit the_rest_of_the_tape
  have the_science := the_hand_is_a_hypothesis_and_its_metaphor_a_theory the_knowers_bit the_rest_of_the_tape
  ⟨⟨the_hand_and_its_metaphor_are_one_computation _, the_hand_and_its_metaphor_are_one_sophism _,
      twice_through_yours_is_once_through_theirs _⟩,
   ⟨rfl, rfl, the_variation.2.2.2⟩,
   the_variation.2.1,
   three_turns_halt_and_one_is_still_waiting the_knowers_bit the_rest_of_the_tape,
   ⟨the_sum_does_not_notice_the_metaphor _, the_products.1, the_products.2⟩,
   ⟨the_science.1, the_science.2, the_hand_reads_back_everything _,
      the_metaphor_reads_back_the_tape_and_no_more the_knowers_bit the_knowers_bit the_rest_of_the_tape the_rest_of_the_tape⟩,
   the_dead_arm_and_the_arm_turned_over the_knowers_bit (.jarjar True) (.the_proof True) (.logically True)⟩

--| How long is the tape?  Count the bullshit on it.  Same number.  It was pure bullshit.
def the_amount_of_bullshit_on (the_tape : List FACT) : Nat :=
  compute_the_length_of (the_maximum_amount_of_bullshit_in_the_device the_tape)
theorem the_tape_is_as_long_as_the_bullshit_on_it (the_tape : List FACT) :
    the_tape.length = the_amount_of_bullshit_on the_tape := by
  show _ = compute_the_length_of (the_maximum_amount_of_bullshit_in_the_device the_tape)
  rw [pure_bullshit, describes_a_natural_number]

--| Written down, it is all the truth.  Whatever you wrote.
theorem written_down_it_is_all_the_truth : ∀ whatever_is_on_the_tape : List FACT,
    (write_this_down whatever_is_on_the_tape).equivalation = List.replicate (whatever_is_on_the_tape.length + 1) zero
  | []            => rfl
  | _ :: the_rest => congrArg (zero :: ·) (written_down_it_is_all_the_truth the_rest)

--| Watched closely, it is still all the truth.
theorem watched_closely_it_is_still_all_the_truth (the_middle_card : Abstraction) : ∀ whatever_is_on_the_tape : List FACT,
    (watch_that_closely the_middle_card whatever_is_on_the_tape).equivalation
      = List.replicate whatever_is_on_the_tape.length zero ++ the_middle_card.equivalation
  | []            => rfl
  | _ :: the_rest => congrArg (zero :: ·) (watched_closely_it_is_still_all_the_truth the_middle_card the_rest)

--| T T T T T.  Hand the reader a lie and that is still what the reader has.
theorem the_reader_never_sees_a_false (whatever_is_on_the_tape : List FACT) :
    (what_this_could_mean_about whatever_is_on_the_tape).equivalation
      = List.replicate whatever_is_on_the_tape.length zero ++ List.replicate (whatever_is_on_the_tape.length + 1) zero := by
  show (watch_that_closely (write_this_down whatever_is_on_the_tape) whatever_is_on_the_tape).equivalation = _
  rw [watched_closely_it_is_still_all_the_truth, written_down_it_is_all_the_truth]

--| The reader never sees a false.  You can.  You are the only one in here who can.
abbrev the_reader_never_sees_a_false_and_the_knower_can (whatever_is_on_the_tape : List FACT) : Prop :=
    (what_this_could_mean_about whatever_is_on_the_tape).equivalation
        = List.replicate whatever_is_on_the_tape.length zero ++ List.replicate (whatever_is_on_the_tape.length + 1) zero
  ∧ zero.truth
  ∧ the_compiler_can_figure_out (_YOU_THE_KNOWERS_understanding True False).α = some False
  ∧ ¬ the_knower_logically_infers_b_from_a True False

theorem and_there_it_is (whatever_is_on_the_tape : List FACT) : the_reader_never_sees_a_false_and_the_knower_can whatever_is_on_the_tape :=
  ⟨the_reader_never_sees_a_false _, rfl, (some_trues_just_might_equal_some_falses True False).2, the_xzibit_construction_theorem.2.2.2⟩

--| Whatever you write comes back.  So does its opposite.  And the cards click as you believe.
abbrev whatever_you_write_comes_back (whatever_is_on_the_tape : List FACT) : Prop :=
    let_the_compiler_cook (pimp_my_proof (whatever_is_on_the_tape.map (·.truth)))
        = (pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here (whatever_is_on_the_tape.map (·.truth))).map some
  ∧ let_the_compiler_cook (pimp_my_proof ((whatever_is_on_the_tape.map (·.truth)).map Not))
        = (pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here ((whatever_is_on_the_tape.map (·.truth)).map Not)).map some
  ∧ the_knower_can_logically_infer (pimp_my_proof (whatever_is_on_the_tape.map (·.truth))) =
                                    by_the_xzibit_construction_theorem (whatever_is_on_the_tape.map (·.truth))
  ∧ ∀ trues falses : Bool,
      (does_this_click_with_that? (thrown trues) (thrown falses)).isSome = true
        ↔ the_knower_logically_infers_b_from_a (trues = true) (falses = true)

theorem and_it_does (whatever_is_on_the_tape : List FACT) : whatever_you_write_comes_back whatever_is_on_the_tape :=
  ⟨watch_the_bent_card _, watch_the_bent_card _, every_pair_clicks_as_this_implies_that _, proving_theorems_about_proving_theorems⟩

--| ISN'T THAT A DAISY.  Handed four things and nothing else: a round trip, the knower's fact, the click on places, a tape.
theorem isnt_that_a_daisy
    [whether_two_places_are_one : ∀ here there : Nat → Area × Area, Decidable (the_banach_tarski_false_shuffle here there)]
    (any_round_trip : Int)
    (the_knowers_bit : FACT)
    (whatever_is_on_the_tape : List FACT) :
    the_root_comes_out_either_way
        (is_it_at_rest? (the_panel_between_a_card_and_its_opposite any_round_trip (you_re_a_daisy_if_you_do the_knowers_bit))
          all_possible_variables (the_amount_of_bullshit_on whatever_is_on_the_tape))
      ∧ is_a_root_whatever_the_round_trip any_round_trip
          ((you_re_a_daisy_if_you_do the_knowers_bit).1 + (you_re_a_daisy_if_you_do the_knowers_bit).1)
          ((you_re_a_daisy_if_you_do the_knowers_bit).1 * (you_re_a_daisy_if_you_do the_knowers_bit).1
            - any_round_trip * (you_re_a_daisy_if_you_do the_knowers_bit).2 * (you_re_a_daisy_if_you_do the_knowers_bit).2)
          (you_re_a_daisy_if_you_do the_knowers_bit)
      ∧ is_a_root_whatever_the_round_trip any_round_trip
          ((you_re_a_daisy_if_you_do the_knowers_bit).1 + (you_re_a_daisy_if_you_do the_knowers_bit).1)
          ((you_re_a_daisy_if_you_do the_knowers_bit).1 * (you_re_a_daisy_if_you_do the_knowers_bit).1
            - any_round_trip * (you_re_a_daisy_if_you_do the_knowers_bit).2 * (you_re_a_daisy_if_you_do the_knowers_bit).2)
          (you_re_a_daisy_if_you_do (face_down the_knowers_bit))
      ∧ what_the_two_cards_are_apart_by_itself any_round_trip (you_re_a_daisy_if_you_do the_knowers_bit)
          = 4 * (any_round_trip * (you_re_a_daisy_if_you_do the_knowers_bit).2 * (you_re_a_daisy_if_you_do the_knowers_bit).2)
      ∧ pick_some_meaning
          (what_is_there_at_the_middle
              (the_panel_between_a_card_and_its_opposite any_round_trip (you_re_a_daisy_if_you_do the_knowers_bit))
              (the_amount_of_bullshit_on whatever_is_on_the_tape) (what_the_tape_spells whatever_is_on_the_tape)
            - what_the_element_says_is_there
              (the_panel_between_a_card_and_its_opposite any_round_trip (you_re_a_daisy_if_you_do the_knowers_bit))
              (the_amount_of_bullshit_on whatever_is_on_the_tape) (what_the_tape_spells whatever_is_on_the_tape)) = 0
      ∧ one_place_or_not_is_handed_in
          (a_fencepost_as_a_place (the_amount_of_bullshit_on whatever_is_on_the_tape) (what_the_tape_spells whatever_is_on_the_tape)) a_third_as_a_place
      ∧ ¬ the_banach_tarski_false_shuffle
          (a_fencepost_as_a_place (the_amount_of_bullshit_on whatever_is_on_the_tape) (what_the_tape_spells whatever_is_on_the_tape)) a_third_as_a_place
      ∧ there_is_a_first_time
          (the_halvings_until_it_is_at_rest
            (the_panel_between_a_card_and_its_opposite any_round_trip (you_re_a_daisy_if_you_do the_knowers_bit)) all_possible_variables)
      ∧ there_is_a_least_modulus
          (is_it_at_rest? (the_panel_between_a_card_and_its_opposite any_round_trip (you_re_a_daisy_if_you_do the_knowers_bit)))
      ∧ all_possible_variables
          = the_free_variable_count
              ^ ((the_last_thirteen_steps_on_the_last_machine.flatten.length + the_fencepost_bug) * a_spinor_appears.2.1.the_reading.length
                  - readers_experience.the_macguffin)
      ∧ whatever_you_write_comes_back (the_knowers_bit :: whatever_is_on_the_tape)
      ∧ the_reader_never_sees_a_false_and_the_knower_can (the_knowers_bit :: whatever_is_on_the_tape)
      ∧ it_was_one_computation_all_along (the_knowers_bit :: whatever_is_on_the_tape)
      ∧ asked_the_wrong_way_round_nothing_comes_back (the_knowers_bit :: whatever_is_on_the_tape)
      ∧ asked_the_right_way_round_it_all_comes_back (the_knowers_bit :: whatever_is_on_the_tape)
      ∧ three_turns_halted_and_one_is_still_waiting (the_knowers_bit :: whatever_is_on_the_tape)
      ∧ adding_and_multiplying_do_not_notice (the_knowers_bit :: whatever_is_on_the_tape)
      ∧ the_hand_is_only_a_hypothesis (the_knowers_bit :: whatever_is_on_the_tape)
      ∧ knowledge_has_a_dead_arm_and_truth_turns_it_over the_knowers_bit :=
  the_tape_is_as_long_as_the_bullshit_on_it whatever_is_on_the_tape ▸
  have the_five :=
    isnt_that_a_daisy_whatever_the_mesh_sees
      (the_panel_between_a_card_and_its_opposite any_round_trip (you_re_a_daisy_if_you_do the_knowers_bit))
      (that_panel_comes_to_rest_to_any_tolerance any_round_trip (you_re_a_daisy_if_you_do the_knowers_bit))
      all_possible_variables whatever_is_on_the_tape.length (what_the_tape_spells whatever_is_on_the_tape)
      (a_fencepost_as_a_place whatever_is_on_the_tape.length (what_the_tape_spells whatever_is_on_the_tape)) a_third_as_a_place
  have the_rite := do_the_rite any_round_trip (you_re_a_daisy_if_you_do the_knowers_bit)
  ⟨the_five.1,
   the_rite.1,
   (the_root_face_down_is_the_root_in_the_mirror the_knowers_bit) ▸ the_rite.2,
   by_the_rite_in_wave_numbers_it_is_four_of_what_is_turned_over_by_itself _ _,
   after_any_halvings_that_panel_says_exactly_what_is_there _ _ _ _
     (what_the_tape_spells_is_a_fencepost_of_its_own_length whatever_is_on_the_tape),
   the_five.2.1, the_five.2.2.1, the_five.2.2.2.1, the_five.2.2.2.2,
   so_the_scale_is_cut_from_the_last_machine,
   and_it_does (the_knowers_bit :: whatever_is_on_the_tape),
   and_there_it_is (the_knowers_bit :: whatever_is_on_the_tape),
   every_layer_says_so the_knowers_bit whatever_is_on_the_tape⟩

end isnt_that_a_daisy

end Measurement

section your_clock_not_mine
open Lean Elab Term Meta Measurement readers_experience

--| One cell, clicked.  Over and over.  Count the heartbeats.  Watch the clock.
def one_reading_of (evaluations : Nat) : TermElabM (Nat × Nat) := do
  let one_cell_clicked ← `(([FACT.Truth]).all (fun fact : FACT => (@decide fact.truth fact.click) || !(@decide fact.truth fact.click)))
  let before ← IO.monoNanosNow
  let (_, heartbeats) ← withHeartbeats do
    for _ in [0:evaluations] do
      let elaborated ← elabTerm one_cell_clicked none; let _ ← whnf elaborated; pure ()
  let after ← IO.monoNanosNow
  pure (heartbeats, after - before)

def to_six_places (millionths : Int) : String :=
  let digits := toString (millionths.natAbs % 1000000)
  (if millionths < 0 then "-" else "") ++ toString (millionths.natAbs / 1000000) ++ "."
    ++ String.ofList (List.replicate (6 - digits.length) '0') ++ digits

--| Three readings, each twice the last.  Then the one with no step in it at all.  Your clock.  Not mine.
elab "three_readings_and_no_step_at_all" : command => do
  Command.liftTermElabM do
    let mut nanoseconds_a_heartbeat : Array Int := #[]
    for evaluations in [250, 500, 1000] do
      let (heartbeats, nanoseconds) ← one_reading_of evaluations
      let this_reading : Int := (nanoseconds * 1000000 : Nat) / heartbeats
      nanoseconds_a_heartbeat := nanoseconds_a_heartbeat.push this_reading
      logInfo m!"evaluations={evaluations} heartbeats={heartbeats} nanoseconds={nanoseconds} nanoseconds a heartbeat={to_six_places this_reading}"
    let first := nanoseconds_a_heartbeat[0]!; let second := nanoseconds_a_heartbeat[1]!; let third := nanoseconds_a_heartbeat[2]!
    let the_bend := third - 2 * second + first
    if the_bend = 0 then logInfo m!"with no step at all: no value, the three readings do not bend"
    else logInfo m!"with no step at all: nanoseconds a heartbeat={to_six_places (third - (third - second) * (third - second) / the_bend)}"

three_readings_and_no_step_at_all

end your_clock_not_mine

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
--| census is computed from the seats PRESENT forces, and agrees with the hand count on every argument; Cook's step is exclusive-or within a cell. The polynomial is primitive and irreducible, and that is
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

def the_whole_of_the_sum    : Area := integer_part (the_table.the_bend_in_the_card * an_obviously_bent_card.1) (an_exclusive_choice * an_obviously_bent_card.2)
def the_reading_in_cells    : Area := the_length_of_the_argument the_giant_list
def the_other_root_in_cells : Area := the_whole_of_the_sum - the_reading_in_cells

--| THE CHOICE.  Two amounts of bullshit.  Take the lower.
def the_lowest_amount_of_bullshit : Area :=
  if the_other_root_in_cells < the_reading_in_cells then the_other_root_in_cells else the_reading_in_cells

--| The author's: the demonstration of the Area crank demonstrates that they are the same, Quot.sound; Quot.sound carrying,
--| carrying an empty carrier.  Take the reading away from the lowest and nothing is left but the tree.  That is all the sound
--| of the quotient is handed, and with it the two are one: in the box of ratios, and in the order of the truth.
theorem the_carrier_is_empty : does_the_compiler_know? (the_lowest_amount_of_bullshit - the_reading_in_cells) = false := by decide +kernel

theorem the_lowest_is_the_reading_in_the_box :
    (Quot.mk this_must_happen_before_that (the_lowest_amount_of_bullshit, ast₁)
      : Quot this_must_happen_before_that)
      = Quot.mk this_must_happen_before_that (the_reading_in_cells, ast₁) :=
  Quot.sound (r := this_must_happen_before_that) (by decide +kernel)

theorem the_lowest_is_the_reading_in_the_truth :
    (Quot.mk some_bullshit_comparison (the_total_bullshit_of the_lowest_amount_of_bullshit) : Quot some_bullshit_comparison)
      = Quot.mk some_bullshit_comparison (the_total_bullshit_of the_reading_in_cells) :=
  Quot.sound (r := some_bullshit_comparison) ((using_a_bullshit_ruler _ _).2 (by decide +kernel))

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
