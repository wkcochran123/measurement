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

def the_logical_sleight_of_hand_called_scaling (this_card_is_bent : Card) : Card × Card :=
  bent_card.proportional_laws_accumulate_commutation_projections_called_TERM_LAMBDAS Card the_length_of_the_argument this_card_is_bent

def the_pair_on_the_card (the_scale : Card) : Card × Card :=
  bent_card.perform_the_rite Card the_length_of_the_argument the_scale

theorem the_step_counted_is_the_step_on_the_count (the_scale : Card) (a_pair : Card × Card) :
    some_2d_object_called (bent_card.the_device_computing_the_next_configuration Card the_length_of_the_argument the_scale a_pair)
      = bent_card.the_device_computing_the_next_configuration Nat List.length (compute_the_length_of the_scale) (some_2d_object_called a_pair) := by
  unfold bent_card.the_device_computing_the_next_configuration
  simp only [bent_card.the_exact_Taylor_series_degree, bent_card.the_length_of_the_path_from_here_to_there,
             bent_card.the_measurement_degrees_of_freedom, bent_card.fencepost]
  split <;> split
  · rfl
  · exfalso; rename_i the_guard not_on_the_count; apply not_on_the_count
    have on_the_count := (obviously_bigger_than_before _ _).1 the_guard
    simpa only [some_2d_object_called, the_trick_to_addition, the_trick_to_multiplication, the_trick_to_subtraction, describes_a_natural_number] using on_the_count
  · exfalso; rename_i the_guard on_the_count; apply the_guard; rw [obviously_bigger_than_before]
    simpa only [some_2d_object_called, the_trick_to_addition, the_trick_to_multiplication, the_trick_to_subtraction, describes_a_natural_number] using on_the_count
  · simp only [some_2d_object_called, the_trick_to_multiplication, the_trick_to_subtraction, describes_a_natural_number]

theorem turning_the_crank_counted : ∀ (so_many_turns : List Unit) (the_scale : Card) (a_pair : Card × Card),
    some_2d_object_called (so_many_turns.foldl (fun turned _ => bent_card.the_device_computing_the_next_configuration Card the_length_of_the_argument the_scale turned) a_pair)
      = so_many_turns.foldl (fun turned _ => bent_card.the_device_computing_the_next_configuration Nat List.length (compute_the_length_of the_scale) turned)
          (some_2d_object_called a_pair)
  | [], _, _ => rfl
  | _ :: the_rest, the_scale, a_pair => by
      simp only [List.foldl]; rw [turning_the_crank_counted the_rest, the_step_counted_is_the_step_on_the_count]

theorem the_crank_counted_is_the_crank_on_the_count (the_scale : Card) :
    some_2d_object_called (the_logical_sleight_of_hand_called_scaling the_scale)
      = bent_card.proportional_laws_accumulate_commutation_projections_called_TERM_LAMBDAS Nat List.length (compute_the_length_of the_scale) := by
  have the_start : some_2d_object_called (bent_card.the_device_as_linear_operator_mapped_identity Card the_length_of_the_argument)
      = bent_card.the_device_as_linear_operator_mapped_identity Nat List.length := the_polynomial_deep_in_the_device.2.2.2.2
  unfold the_logical_sleight_of_hand_called_scaling
                             bent_card.proportional_laws_accumulate_commutation_projections_called_TERM_LAMBDAS
  rw [turning_the_crank_counted, the_start]

theorem the_pair_counted_is_the_pair_on_the_count (the_scale : Card) :
    some_2d_object_called (the_pair_on_the_card the_scale) = bent_card.perform_the_rite Nat List.length (compute_the_length_of the_scale) := by
  show some_2d_object_called ((the_logical_sleight_of_hand_called_scaling the_scale).1 * (bent_card.fencepost Card the_length_of_the_argument).1,
                              (the_logical_sleight_of_hand_called_scaling the_scale).2 * (bent_card.fencepost Card the_length_of_the_argument).2) = _
  obtain ⟨the_first, the_second⟩ := Prod.ext_iff.1 (the_crank_counted_is_the_crank_on_the_count the_scale)
  simp only [some_2d_object_called] at the_first the_second
  simp only [some_2d_object_called, bent_card.perform_the_rite, bent_card.fencepost, the_trick_to_multiplication, describes_a_natural_number, the_first, the_second]

--| At any scale that counts to the device's, the pair counted is the pair Episode 8 arranged.  No scale is dealt.
theorem at_the_devices_scale_it_is_the_same_pair : ∀ the_scale : Card, compute_the_length_of the_scale = all_possible_variables →
    some_2d_object_called (the_pair_on_the_card the_scale) = arrange_the_information_appropriately :=
  fun the_scale at_the_scale => by rw [the_pair_counted_is_the_pair_on_the_count, at_the_scale]; rfl

--| The bracket in the guard, on the card: this less that, and that less this, added.  On the counts it is the distance, and it is not nothing.
theorem the_bracket_on_the_card_is_the_distance (this that : Card) :
    compute_the_length_of ((this - that) + (that - this)) = (compute_the_length_of this - compute_the_length_of that) + (compute_the_length_of that - compute_the_length_of this) := by
  rw [the_trick_to_addition, the_trick_to_subtraction, the_trick_to_subtraction]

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

--| Without the quotient: the one way is a truth, and it is True.  The way back, the ruler refuses.  Nothing and thirteen.
theorem one_way_said_as_a_truth :
    (the_total_bullshit_of.{0,0} the_apparent_difference_of_proposed_covariance ≤ the_total_bullshit_of.{0,0} the_apparent_difference_of_proposed_contravariance) = True :=
  propext ⟨fun _ => trivial, fun _ => (using_a_bullshit_ruler _ _).2 (by decide)⟩

theorem the_way_back_is_refused :
    ¬ (the_total_bullshit_of.{0,0} the_apparent_difference_of_proposed_contravariance ≤ the_total_bullshit_of.{0,0} the_apparent_difference_of_proposed_covariance) :=
  fun the_way_back => absurd ((using_a_bullshit_ruler _ _).1 the_way_back) (by decide)


section you_the_reader_figures_out_the_key
open «springer-verlag» published the_representation assembly_instructions
--| The one way, as a fact: its truth is the order, its click the ruler's.  Deal it as a card with its own zero.  It is the first card.
def the_one_way_as_a_fact : FACT :=
  { truth := the_total_bullshit_of.{0,0} the_apparent_difference_of_proposed_covariance ≤ the_total_bullshit_of.{0,0} the_apparent_difference_of_proposed_contravariance
    click := Decidable.isTrue ((using_a_bullshit_ruler _ _).2 (by decide)) }

def the_one_way_dealt_as_a_card : CarrierProcess FACT :=
  { symbol := the_one_way_as_a_fact, quarter := .zero the_one_way_as_a_fact }

theorem two_facts_with_one_truth_are_one_fact : ∀ this that : FACT, this.truth = that.truth → this = that := by
  intro this that one_truth
  cases this with | mk this_truth this_click =>
  cases that with | mk that_truth that_click =>
  cases one_truth
  rw [Subsingleton.elim this_click that_click]

theorem the_one_way_is_the_truth : the_one_way_as_a_fact = FACT.Truth :=
  two_facts_with_one_truth_are_one_fact _ _
    (propext ⟨fun _ => rfl, fun _ => (using_a_bullshit_ruler _ _).2 (by decide)⟩)

theorem it_is_its_own_carrier : the_one_way_dealt_as_a_card = the_first_card :=
  congrArg (fun a_fact : FACT => ({ symbol := a_fact, quarter := .zero a_fact } : CarrierProcess FACT)) the_one_way_is_the_truth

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
  · exact fun lean_thinks_is => (yo_dawg_we_put_a_theorem_prover_in_your_theorem_prover True False).mp lean_thinks_is trivial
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

theorem ask_lean_to_figure_out : ∀ a_lean_checked_proof : List Prop,
    the_knower_can_logically_infer (pimp_my_proof a_lean_checked_proof) = by_the_xzibit_construction_theorem a_lean_checked_proof
  | []                       => rfl
  | [_]                      => rfl
  | if_a :: then_b :: the_rest => congrArg (fun the_implication_holds => (if_a → then_b) :: the_implication_holds) (ask_lean_to_figure_out the_rest)

--| Every rung gives back the two it was handed.  The odd one out gets the truth.
theorem every_rung_gives_back_two : ∀ the_argument : List Prop,
    let_the_compiler_cook (pimp_my_proof the_argument)
      = (pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here the_argument).map some
  | []                    => rfl
  | [_]                   => rfl
  | this :: that :: the_rest => congrArg (fun the_rest_cooked => some this :: some that :: the_rest_cooked)
                                         (every_rung_gives_back_two the_rest)

--| Half as many rungs.
theorem half_as_many_rungs : ∀ the_argument : List Prop,
    2 * (pimp_my_proof the_argument).length
      = (pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here the_argument).length
  | []                    => rfl
  | [_]                   => rfl
  | _ :: _ :: the_rest => by
      have so_far := half_as_many_rungs the_rest
      simp only [pimp_my_proof, pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here, List.length_cons]
      omega

--| What is left over is the truth, or nothing.
theorem the_remainder_is_the_truth : ∀ the_argument : List Prop,
    pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here the_argument = the_argument
      ∨ pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here the_argument = the_argument ++ [True]
  | []                    => Or.inl rfl
  | [_]                   => Or.inr rfl
  | this :: that :: the_rest => (the_remainder_is_the_truth the_rest).elim
      (fun nothing_left => Or.inl (congrArg (fun the_rest_padded => this :: that :: the_rest_padded) nothing_left))
      (fun the_truth_left => Or.inr (congrArg (fun the_rest_padded => this :: that :: the_rest_padded) the_truth_left))

--| A list is a proof of a number.  Half as many, twice as much in each, and the truth left over.
theorem a_list_is_a_proof_of_a_number :
      (∀ the_argument : List Prop, let_the_compiler_cook (pimp_my_proof the_argument)
          = (pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here the_argument).map some)
    ∧ (∀ the_argument : List Prop, 2 * (pimp_my_proof the_argument).length
          = (pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here the_argument).length)
    ∧ (∀ the_argument : List Prop,
          pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here the_argument = the_argument
        ∨ pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here the_argument = the_argument ++ [True])
    ∧ (∀ a b c d : Prop,
          let_the_compiler_cook (pimp_my_proof (the_knower_can_logically_infer (pimp_my_proof [a, b, c, d])))
        = [some (a → b), some (c → d)])
    ∧ (∀ a b c d e f g h : Prop,
          let_the_compiler_cook (pimp_my_proof (the_knower_can_logically_infer (pimp_my_proof
            (the_knower_can_logically_infer (pimp_my_proof [a, b, c, d, e, f, g, h])))))
        = [some ((a → b) → (c → d)), some ((e → f) → (g → h))]) :=
  ⟨every_rung_gives_back_two, half_as_many_rungs, the_remainder_is_the_truth,
   fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

--| The page, read out a statement a cell.  And the card, one cell short of it.
abbrev the_page_as_statements : List Prop := (Number.peano the_quartic).map (fun (a_fact : FACT) => @FACT.truth a_fact)
abbrev the_card_as_statements : List Prop := the_coefficient_tape.map (fun (a_fact : FACT) => @FACT.truth a_fact)

--| Cut the tape to the right length and count the rungs.  With the card in, it holds.  One more, and it slips.
theorem the_tape_at_the_right_length :
      (pimp_my_proof the_page_as_statements).length = through_the_bent_card
    ∧ 2 * (pimp_my_proof the_page_as_statements).length = bent_card + the_fencepost_bug
    ∧ let_the_compiler_cook (pimp_my_proof the_page_as_statements) = the_page_as_statements.map some
    ∧ (pimp_my_proof the_card_as_statements).length = through_the_bent_card
    ∧ let_the_compiler_cook (pimp_my_proof the_card_as_statements) = (the_card_as_statements ++ [True]).map some
    ∧ Int.ofNat Nat.zero < the_slack (pimp_my_proof the_page_as_statements).length
    ∧ (pimp_my_proof (the_page_as_statements ++ [True])).length = twice_around_the_integral
    ∧ (pimp_my_proof the_page_as_statements).length + the_fencepost_bug = (pimp_my_proof (the_page_as_statements ++ [True])).length
    ∧ the_slack (pimp_my_proof (the_page_as_statements ++ [True])).length < Int.ofNat Nat.zero := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · exact the_bent_card_never_counts_photons
  · exact the_second_time_around_is_enough_calculus_to_emit_a_photon
--| (the fencepost is read.  it adds nothing.)

--| One pass: pimp the tape, and read off what was inferred.  Turn it as the crank is turned, a unit a pass.
noncomputable abbrev a_pass (the_argument : List Prop) : List Prop := the_knower_can_logically_infer (pimp_my_proof the_argument)
noncomputable abbrev halved_so_many_times (so_many_turns : List Unit) (the_argument : List Prop) : List Prop :=
  so_many_turns.foldl (fun what_is_left _ => a_pass what_is_left) the_argument

--| A pass leaves half.  The odd one out counts.
theorem a_pass_leaves_half : ∀ the_argument : List Prop,
    (a_pass the_argument).length + (a_pass the_argument).length = the_argument.length
      ∨ (a_pass the_argument).length + (a_pass the_argument).length = the_argument.length + 1
  | []                 => Or.inl rfl
  | [_]                => Or.inr rfl
  | _ :: _ :: the_rest => by
      have so_far := a_pass_leaves_half the_rest
      simp only [a_pass, pimp_my_proof, the_knower_can_logically_infer, List.length_cons] at so_far ⊢
      omega

--| The longer tape never comes out the shorter.  Number go up.
theorem number_go_up : ∀ (so_many_turns : List Unit) (the_argument a_longer_argument : List Prop),
    the_argument.length ≤ a_longer_argument.length →
      (halved_so_many_times so_many_turns the_argument).length ≤ (halved_so_many_times so_many_turns a_longer_argument).length
  | [],            _,            _,                 no_shorter => no_shorter
  | _ :: the_rest, the_argument, a_longer_argument, no_shorter => by
      apply number_go_up the_rest (a_pass the_argument) (a_pass a_longer_argument)
      have this_half := a_pass_leaves_half the_argument
      have that_half := a_pass_leaves_half a_longer_argument
      omega

--| -p lg p.  One of so many; so many halvings to get down to the one.  Twice as many, and it is one halving more.
theorem minus_p_lg_p :
      (∀ a_statement : Prop, halved_so_many_times [] [a_statement] = [a_statement])
    ∧ (∀ (so_many_turns : List Unit) (the_argument twice_the_argument : List Prop),
          (halved_so_many_times so_many_turns the_argument).length = 1 →
          twice_the_argument.length = the_argument.length + the_argument.length →
            (halved_so_many_times (() :: so_many_turns) twice_the_argument).length = 1)
    ∧ (∀ (so_many_turns : List Unit) (the_argument a_longer_argument : List Prop),
          the_argument.length ≤ a_longer_argument.length →
            (halved_so_many_times so_many_turns the_argument).length ≤ (halved_so_many_times so_many_turns a_longer_argument).length)
    ∧ (∀ a b c d e f g h : Prop, (halved_so_many_times [(), (), ()] [a, b, c, d, e, f, g, h]).length = 1
                               ∧ (halved_so_many_times [(), ()] [a, b, c, d, e, f, g, h]).length = 2) := by
  refine ⟨fun _ => rfl, ?_, number_go_up, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  intro so_many_turns the_argument twice_the_argument it_comes_to_one twice_as_long
  have the_half := a_pass_leaves_half twice_the_argument
  have as_long : (a_pass twice_the_argument).length = the_argument.length := by omega
  have no_more := number_go_up so_many_turns (a_pass twice_the_argument) the_argument (Nat.le_of_eq as_long)
  have no_less := number_go_up so_many_turns the_argument (a_pass twice_the_argument) (Nat.le_of_eq as_long.symm)
  show (halved_so_many_times so_many_turns (a_pass twice_the_argument)).length = 1
  omega

--| Three things believed.  Two cannot move.  One is yours.
theorem only_the_knowers_bit_can_vary :
      (∀ (whatever_it_means : FACT → FACT) (a_tape : List FACT), (a_tape.map whatever_it_means).length = a_tape.length)
    ∧ readers_interpretation_of_the_experience.naotrino_detector = readers_experience.the_constant_factor_of_scaling_bullshit
    ∧ (∀ trues_are_false falses_are_true : Prop,
          the_compiler_can_figure_out (_YOU_THE_KNOWERS_understanding trues_are_false falses_are_true).same_difference.your_conclusion
              = some trues_are_false
        ∧ the_compiler_can_figure_out (_YOU_THE_KNOWERS_understanding trues_are_false falses_are_true).α = some falses_are_true)
    ∧ the_knower_logically_infers_b_from_a True True
    ∧ ¬ the_knower_logically_infers_b_from_a True False :=
  ⟨fun _ _ => List.length_map .., readers_interpretation_of_the_experience.the_reader_adds_no_digit, fun _ _ => ⟨rfl, rfl⟩,
   the_xzibit_construction_theorem.1, the_xzibit_construction_theorem.2.2.2⟩

end the_trick_to_monte

section the_goal_of_the_argument
open readers_experience «springer-verlag» published the_representation assembly_instructions

--| One turn of the crank, on the card.
abbrev a_turn_of_the_crank (the_scale : Card) (a_pair : Card × Card) : Card × Card :=
  bent_card.the_device_computing_the_next_configuration Card the_length_of_the_argument the_scale a_pair

--| Nothing tells it to stop.  It runs out of description.
theorem bounded_and_not_ruled :
      (∀ the_scale : Card, the_logical_sleight_of_hand_called_scaling the_scale
          = (List.replicate episode8_description.length ()).foldl (fun turned _ => a_turn_of_the_crank the_scale turned)
              (bent_card.the_device_as_linear_operator_mapped_identity Card the_length_of_the_argument))
    ∧ (List.replicate episode8_description.length ()).length = episode8_description.length
    ∧ (∀ (so_many_turns and_more : List Unit) (the_scale : Card) (a_pair : Card × Card),
          (so_many_turns ++ and_more).foldl (fun turned _ => a_turn_of_the_crank the_scale turned) a_pair
            = and_more.foldl (fun turned _ => a_turn_of_the_crank the_scale turned)
                (so_many_turns.foldl (fun turned _ => a_turn_of_the_crank the_scale turned) a_pair))
    ∧ (∀ (the_scale : Card) (a_pair : Card × Card), a_turn_of_the_crank the_scale a_pair = a_pair →
          ∀ so_many_turns : List Unit, so_many_turns.foldl (fun turned _ => a_turn_of_the_crank the_scale turned) a_pair = a_pair) := by
  refine ⟨fun _ => rfl, List.length_replicate .., fun _ _ _ _ => List.foldl_append .., ?_⟩
  intro the_scale a_pair it_stands so_many_turns
  induction so_many_turns with
  | nil => rfl
  | cons _ the_rest and_so_on => rw [List.foldl_cons, it_stands]; exact and_so_on

--| The turn is Newton's.  The two is the two of the slope.
theorem a_turn_is_newtons_step (this that : Int) :
      (the_trace_of_truth_in_the_device : Int)
          = (the_basis.the_reading.length : Int) * (the_number_of_symbols_that_must_be_written_to_express_this : Int)
    ∧ this * ((the_basis.the_reading.length : Int) * (an_exact_polynomial_description : Int) * this - (the_trace_of_truth_in_the_device : Int) * that)
          - ((an_exact_polynomial_description : Int) * this * this - (the_trace_of_truth_in_the_device : Int) * this * that
              + (the_number_of_symbols_that_must_be_written_to_express_this : Int) * that * that)
        = (an_exact_polynomial_description : Int) * this * this - (the_number_of_symbols_that_must_be_written_to_express_this : Int) * that * that
    ∧ that * ((the_basis.the_reading.length : Int) * (an_exact_polynomial_description : Int) * this - (the_trace_of_truth_in_the_device : Int) * that)
        = (the_basis.the_reading.length : Int) * (an_exact_polynomial_description : Int) * this * that
            - (the_trace_of_truth_in_the_device : Int) * that * that := by
  have a : (an_exact_polynomial_description : Int) = 13 := rfl
  have t : (the_trace_of_truth_in_the_device : Int) = 36 := rfl
  have c : (the_number_of_symbols_that_must_be_written_to_express_this : Int) = 18 := rfl
  have r : (the_basis.the_reading.length : Int) = 2 := rfl
  refine ⟨rfl, ?_, ?_⟩
  · simp only [a, t, c, r, Int.mul_sub]; ac_nf; simp only [← Int.mul_assoc]; omega
  · simp only [a, t, r, Int.mul_sub]; ac_nf

--| Two variances of one table.  Between them: the bent card, a quarter turn.
theorem the_two_variances_differ_by_the_bent_card_a_quarter_turn :
      (compute_the_length_of the_apparent_difference_of_proposed_covariance : Int)
          = the_full_table true true - the_full_table false false
    ∧ (compute_the_length_of the_apparent_difference_of_proposed_contravariance : Int)
          = the_full_table false true - the_full_table true false
    ∧ compute_the_length_of the_apparent_difference_of_proposed_covariance = 0
    ∧ compute_the_length_of the_apparent_difference_of_proposed_contravariance = bent_card
    ∧ (∀ this that : Bool, the_full_table this that - the_full_table that this
          = (compute_the_length_of the_apparent_difference_of_proposed_contravariance : Int) * the_quarter_turn this that) := by
  have nothing : compute_the_length_of the_apparent_difference_of_proposed_covariance = 0 := by decide
  have the_card : compute_the_length_of the_apparent_difference_of_proposed_contravariance = bent_card := by decide
  refine ⟨?_, ?_, nothing, the_card, ?_⟩
  · rw [nothing]; rfl
  · rw [the_card]; rfl
  · intro this that; rw [the_card]; cases this <;> cases that <;> rfl

--| Weak to strong: the difference moves off the test field, and turns over.
theorem the_difference_moves_off_the_test_field (the_field the_test : Ring4) :
    the_ring_dot (the_central_difference the_field) the_test = - the_ring_dot the_field (the_central_difference the_test) := by
  obtain ⟨f1, f2, f3, f4⟩ := the_field
  obtain ⟨g1, g2, g3, g4⟩ := the_test
  simp only [the_ring_dot, the_central_difference, Int.mul_sub, Int.sub_mul]
  ac_nf; omega

theorem the_semi_norm_is_the_field_against_its_second_difference (the_field : Ring4) :
    the_semi_norm the_field = - the_ring_dot the_field (the_central_difference (the_central_difference the_field)) :=
  the_difference_moves_off_the_test_field the_field (the_central_difference the_field)

--| A pair, a table, and the pair after.
def the_pair_against (a_table : Table) (a_pair the_next : Int × Int) : Int :=
  a_pair.1 * a_table true true * the_next.1 + a_pair.1 * a_table true false * the_next.2
    + a_pair.2 * a_table false true * the_next.1 + a_pair.2 * a_table false false * the_next.2

--| The guard is a cross product.  The cross product is the quarter turn.  The quarter turn is what the two variances disagree by.
theorem the_guards_bracket_is_the_residue (a_pair the_next : Int × Int) :
      the_pair_against the_quarter_turn a_pair the_next = the_next.1 * a_pair.2 - a_pair.1 * the_next.2
    ∧ the_pair_against (fun this that => the_full_table this that - the_full_table that this) a_pair the_next
        = (bent_card : Int) * the_pair_against the_quarter_turn a_pair the_next := by
  obtain ⟨x, y⟩ := a_pair
  obtain ⟨x', y'⟩ := the_next
  constructor
  · show x * (0 : Int) * x' + x * (-1) * y' + y * 1 * x' + y * 0 * y' = x' * y - x * y'
    simp only [Int.mul_zero, Int.zero_mul, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.zero_add, Int.add_zero]; ac_nf; omega
  · show x * ((18 : Int) - 18) * x' + x * (5 - 18) * y' + y * (18 - 5) * x' + y * (18 - 18) * y'
        = 13 * (x * (0 : Int) * x' + x * (-1) * y' + y * 1 * x' + y * 0 * y')
    simp only [Int.mul_zero, Int.zero_mul, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.zero_add, Int.add_zero, Int.sub_self,
               show (5 : Int) - 18 = -13 from rfl, show (18 : Int) - 5 = 13 from rfl, Int.mul_add]
    ac_nf

--| Take the step, and the cross product is the residual.  That is all the guard ever weighed.
theorem after_a_turn_the_residue_is_the_residual (this that : Int) :
    this * ((the_basis.the_reading.length : Int) * (an_exact_polynomial_description : Int) * this * that - (the_trace_of_truth_in_the_device : Int) * that * that)
        - ((an_exact_polynomial_description : Int) * this * this - (the_number_of_symbols_that_must_be_written_to_express_this : Int) * that * that) * that
      = that * ((an_exact_polynomial_description : Int) * this * this - (the_trace_of_truth_in_the_device : Int) * this * that
                  + (the_number_of_symbols_that_must_be_written_to_express_this : Int) * that * that) := by
  have a : (an_exact_polynomial_description : Int) = 13 := rfl
  have t : (the_trace_of_truth_in_the_device : Int) = 36 := rfl
  have c : (the_number_of_symbols_that_must_be_written_to_express_this : Int) = 18 := rfl
  have r : (the_basis.the_reading.length : Int) = 2 := rfl
  simp only [a, t, c, r, Int.mul_sub, Int.sub_mul, Int.mul_add]; ac_nf; simp only [← Int.mul_assoc]; omega

--| The strong form.  Where the table's own line holds, the residual is the rate; and nowhere else.
theorem the_residual_is_the_rate_exactly_where_the_line_holds (the_value its_slope its_bend : Int) :
      (an_exact_polynomial_description : Int) * (- its_slope) * (- its_slope)
          - (the_trace_of_truth_in_the_device : Int) * (- its_slope) * ((bent_card : Int) * the_value)
          + (the_number_of_symbols_that_must_be_written_to_express_this : Int) * ((bent_card : Int) * the_value) * ((bent_card : Int) * the_value)
        = (bent_card : Int) * (its_slope * its_slope - its_bend * the_value)
    ↔ the_value * (its_bend + the_table_trace the_full_table * its_slope + the_table_determinant the_full_table * the_value) = 0 := by
  have a : (an_exact_polynomial_description : Int) = 13 := rfl
  have t : (the_trace_of_truth_in_the_device : Int) = 36 := rfl
  have c : (the_number_of_symbols_that_must_be_written_to_express_this : Int) = 18 := rfl
  have b : (bent_card : Int) = 13 := rfl
  have the_trace : the_table_trace the_full_table = 36 := the_line_has_the_tables_own_numbers.1
  have the_determinant : the_table_determinant the_full_table = 234 := the_line_has_the_tables_own_numbers.2.1
  have the_line := the_residual_as_a_rate_is_the_table_as_a_line the_value its_slope its_bend
  simp only [a, t, c, b, the_trace, the_determinant, Int.mul_sub, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_neg] at the_line ⊢
  constructor
  · intro the_residual_is_the_rate; ac_nf at the_line the_residual_is_the_rate ⊢; simp only [← Int.mul_assoc] at the_line the_residual_is_the_rate ⊢; omega
  · intro the_line_holds; ac_nf at the_line the_line_holds ⊢; simp only [← Int.mul_assoc] at the_line the_line_holds ⊢; omega

--| Under here, over there: somewhere between, one step goes across.  The intermediate value, on a tape.
theorem between_under_and_over_one_step_goes_across (the_reading : List Unit → Int) :
    ∀ so_many_turns : List Unit, the_reading [] < 0 → 0 ≤ the_reading so_many_turns →
      ∃ just_before : List Unit, the_reading just_before < 0 ∧ 0 ≤ the_reading (() :: just_before)
  | [],            under, over => absurd under (Int.not_lt.mpr over)
  | () :: the_rest, under, over =>
      if still_under : the_reading the_rest < 0 then ⟨the_rest, still_under, over⟩
      else between_under_and_over_one_step_goes_across the_reading the_rest under (Int.not_lt.mp still_under)

--| It goes across.  It is never nothing.  There is no zero.
theorem it_goes_across_and_there_is_no_zero :
      the_mirror_residual 2 < 0
    ∧ 0 < the_mirror_residual 3
    ∧ (∀ anywhere : Int, the_mirror_residual anywhere ≠ 0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro anywhere it_is_nothing
  have a : (an_exact_polynomial_description : Int) = 13 := rfl
  have t : (the_trace_of_truth_in_the_device : Int) = 36 := rfl
  have c : (the_number_of_symbols_that_must_be_written_to_express_this : Int) = 18 := rfl
  simp only [the_mirror_residual, a, t, c, Int.mul_assoc] at it_is_nothing
  have never_negative := a_square_is_never_negative anywhere
  by_cases far_enough : 3 ≤ anywhere
  · have more_than_three_of_it : 3 * anywhere ≤ anywhere * anywhere :=
      Int.mul_le_mul_of_nonneg_right far_enough (by omega)
    omega
  · by_cases at_two : anywhere = 2
    · subst at_two; omega
    · by_cases at_one : anywhere = 1
      · subst at_one; omega
      · omega

--| Across a panel the action moves by the step times the residual, tested at both ends and four times in the middle.
theorem across_a_panel_the_action_is_the_step_by_the_residual_tested (here half_a_step : Int) :
    the_cubic_action (here + 2 * half_a_step) - the_cubic_action here
      = 2 * half_a_step * (the_mirror_residual here + 4 * the_mirror_residual (here + half_a_step)
                            + the_mirror_residual (here + 2 * half_a_step)) := by
  have a : (an_exact_polynomial_description : Int) = 13 := rfl
  have t : (the_trace_of_truth_in_the_device : Int) = 36 := rfl
  have c : (the_number_of_symbols_that_must_be_written_to_express_this : Int) = 18 := rfl
  simp only [the_cubic_action, the_mirror_residual, a, t, c, Int.add_mul, Int.mul_add, Int.mul_sub]
  ac_nf; simp only [← Int.mul_assoc]; omega

--| Panel after panel: where you end up, and the residual tested all the way along.
def where_the_panels_end (here : Int) (the_half_steps : List Int) : Int :=
  the_half_steps.foldl (fun so_far half_a_step => so_far + 2 * half_a_step) here
def the_residual_tested_along : Int → List Int → Int
  | _,    []                         => 0
  | here, half_a_step :: the_rest    =>
      2 * half_a_step * (the_mirror_residual here + 4 * the_mirror_residual (here + half_a_step)
                          + the_mirror_residual (here + 2 * half_a_step))
        + the_residual_tested_along (here + 2 * half_a_step) the_rest

--| The chain rule.  However the path is cut, the action at the end less the action at the start is the residual tested along it.
theorem the_chain_rule_along_the_tape : ∀ (the_half_steps : List Int) (here : Int),
    the_cubic_action (where_the_panels_end here the_half_steps) - the_cubic_action here
      = the_residual_tested_along here the_half_steps
  | [],                      here => by simp only [where_the_panels_end, the_residual_tested_along, List.foldl_nil, Int.sub_self]
  | half_a_step :: the_rest, here => by
      have the_rest_of_the_way := the_chain_rule_along_the_tape the_rest (here + 2 * half_a_step)
      have this_panel := across_a_panel_the_action_is_the_step_by_the_residual_tested here half_a_step
      simp only [where_the_panels_end, the_residual_tested_along, List.foldl_cons] at the_rest_of_the_way ⊢
      omega

--| Galerkin says the residual tested is nothing.  Then it is under somewhere and over somewhere, and nowhere nothing.
theorem tested_to_nothing_it_goes_across_inside_the_panel (here half_a_step : Int)
    (galerkin : the_mirror_residual here + 4 * the_mirror_residual (here + half_a_step)
                  + the_mirror_residual (here + 2 * half_a_step) = 0) :
      (the_mirror_residual here < 0 ∨ the_mirror_residual (here + half_a_step) < 0 ∨ the_mirror_residual (here + 2 * half_a_step) < 0)
    ∧ (0 < the_mirror_residual here ∨ 0 < the_mirror_residual (here + half_a_step) ∨ 0 < the_mirror_residual (here + 2 * half_a_step)) := by
  have never_here := it_goes_across_and_there_is_no_zero.2.2 here
  have never_in_the_middle := it_goes_across_and_there_is_no_zero.2.2 (here + half_a_step)
  have never_there := it_goes_across_and_there_is_no_zero.2.2 (here + 2 * half_a_step)
  constructor <;> omega

end the_goal_of_the_argument

abbrev no_obvious_difference_between (this that : Length) : Prop := does_the_compiler_know? (this - that) = false
def no_reflexive_difference_between (this that : PhysicalValue) : Prop :=
                                                   no_obvious_difference_between this that ∧ (no_obvious_difference_between that this)
instance (this that : Card) : Decidable (no_reflexive_difference_between this that) := inferInstanceAs (Decidable (_ ∧ _))

theorem false_proofs_have_no_length (some_proof : QEDEquationDescription) : (does_the_compiler_know? some_proof) = false ↔
                                                                                                compute_the_length_of some_proof = 0 := by
  cases some_proof with
  | tree _      => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | dt _three_ _card_ _monte_ => exact ⟨fun obviously_true  => Bool.noConfusion obviously_true,
                                        fun obviously_false => absurd obviously_false (Nat.succ_ne_zero _)⟩

theorem apparent_sameness_clicks_with_the_compiler (a b : Length) :
                                               no_reflexive_difference_between a b ↔ compute_the_length_of a = compute_the_length_of b := by
  simp only [no_reflexive_difference_between, false_proofs_have_no_length, the_trick_to_subtraction]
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
def by_propositional_extension (p q : an_interpretation) : Prop := no_reflexive_difference_between (p.covariance + q.contravariance) (q.covariance + p.contravariance)
instance (p q : an_interpretation) : Decidable (by_propositional_extension p q) := inferInstanceAs (Decidable (no_reflexive_difference_between _ _))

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


section the_rite
open readers_interpretation_of_the_experience the_representation

def interpreted_by_the_device : Nat → Number
  | 0 => .zero FACT.Truth
  | (n+1) => Number.one FACT.Truth (interpreted_by_the_device n)

def a_demonstration_of_a_natural_number : Number → Natural
  | .zero is_a_fact => .zero is_a_fact
  | .one means_that the_next_number => .number means_that the_next_number (a_demonstration_of_a_natural_number the_next_number)

def a_place_holder_for_value : Natural → Number
  | .zero is_a_fact => .zero is_a_fact
  | .number has_the_value value _ => .one has_the_value value

def count_the_ones : Number → Nat
  | .zero _ => 0
  | .one _ what_is_under => count_the_ones what_is_under + 1

theorem ARGUMENT02_THE_ℕatural_numbers_everybody! : ∀ n : Nat , ∃ a_tape_representing : Natural,
                                                        count_the_ones (a_place_holder_for_value a_tape_representing) = n
  | 0 => ⟨.zero FACT.Truth, rfl⟩
  | n + 1 =>
      match ARGUMENT02_THE_ℕatural_numbers_everybody! n with
      | ⟨the_one_before, it_counts_that_many⟩ =>
          ⟨.number FACT.Truth (a_place_holder_for_value the_one_before) the_one_before, congrArg (· + 1) it_counts_that_many⟩

def read_as_a_fraction : Rational → (Natural × Natural)
--| A single rational zero requites 5 True statements.
  | .zero is_a_rational_number => (.zero is_a_rational_number , (Natural.number is_a_rational_number
                                        (Number.one is_a_rational_number (Number.zero is_a_rational_number))) (Natural.zero is_a_rational_number))
  | .number is_computed_from a_whole_number running_computation =>
                                               (.number is_computed_from (a_place_holder_for_value a_whole_number) a_whole_number,
                  match running_computation with
                  | .zero probably_exists => .number probably_exists (a_place_holder_for_value a_whole_number) a_whole_number
                  | .number _ the_nth_rational _  => the_nth_rational
                  )

def lean_computes_a_proof_index_for : List FACT → Natural
  | [] => .zero FACT.Truth
  | is_a_base_case :: the_rest_of_them => .number is_a_base_case (.zero is_a_base_case)
                                                  (lean_computes_a_proof_index_for the_rest_of_them)

def lean_counts_the_facts : Natural → Nat
  | .zero _ => 0
  | .number _ _ one_less => lean_counts_the_facts one_less + 1

--| The number, on the card.  The pair's first seat by the scale, over its second, by the rite's integer part.  Count it: the natural Episode 8 inferred.  Lay it as a ratio: two layers, this over that.
def the_number_on_the_card (the_scale : Card) : Card :=
  integer_part ((the_pair_on_the_card the_scale).1 * the_scale) (the_pair_on_the_card the_scale).2

def the_ratio_on_the_card (the_scale : Card) : Rational :=
  .number zero (a_demonstration_of_a_natural_number (the_value_of ((the_pair_on_the_card the_scale).1 * the_scale)))
    (.number zero (a_demonstration_of_a_natural_number (the_value_of (the_pair_on_the_card the_scale).2)) (.zero zero))

theorem the_conclusion_drawn_is_as_often_as_it_goes : ∀ (patience so_much the_unit : Card),
    0 < compute_the_length_of the_unit → compute_the_length_of so_much / compute_the_length_of the_unit ≤ compute_the_length_of patience →
    compute_the_length_of (draw_the_conclusion patience so_much the_unit) = compute_the_length_of so_much / compute_the_length_of the_unit
  | .tree _, _, _, _, enough => by show 0 = _; exact (Nat.eq_zero_of_le_zero enough).symm
  | .dt _ _ the_remainder, so_much, the_unit, unit_pos, enough => by
      simp only [draw_the_conclusion]
      split
      · rename_i less; rw [obviously_bigger_than_before] at less
        rw [Nat.div_eq_of_lt less]; rfl
      · rename_i not_less; rw [obviously_bigger_than_before] at not_less
        have unit_le : compute_the_length_of the_unit ≤ compute_the_length_of so_much := Nat.le_of_not_lt not_less
        have the_rest := Nat.div_eq_sub_div unit_pos unit_le
        simp only [compute_the_length_of] at enough
        rw [the_trick_to_addition, the_conclusion_drawn_is_as_often_as_it_goes the_remainder (so_much - the_unit) the_unit unit_pos
              (by rw [the_trick_to_subtraction]; omega), the_trick_to_subtraction, the_rest]
        simp only [ast₁, ast₀, compute_the_length_of]; omega

theorem the_integer_part_counted_is_the_one_lean_keeps (some_value the_unit : Card) :
    compute_the_length_of (integer_part some_value the_unit) = compute_the_length_of some_value / compute_the_length_of the_unit := by
  unfold integer_part; split
  · rename_i known; exact the_conclusion_drawn_is_as_often_as_it_goes some_value some_value the_unit ((reveal _).1 known) (Nat.div_le_self _ _)
  · rename_i unknown
    rw [Nat.eq_zero_of_not_pos (fun pos => unknown ((reveal _).2 pos)), Nat.div_zero]; rfl

theorem the_number_counted_is_the_natural_inferred (the_scale : Card) :
    compute_the_length_of (the_number_on_the_card the_scale)
      = (bent_card.perform_the_rite Nat List.length (compute_the_length_of the_scale)).1 * compute_the_length_of the_scale
          / (bent_card.perform_the_rite Nat List.length (compute_the_length_of the_scale)).2 := by
  unfold the_number_on_the_card
  rw [the_integer_part_counted_is_the_one_lean_keeps, the_trick_to_multiplication]
  obtain ⟨the_first, the_second⟩ := Prod.ext_iff.1 (the_pair_counted_is_the_pair_on_the_count the_scale)
  simp only [some_2d_object_called] at the_first the_second
  rw [the_first, the_second]

--| At any scale that counts to the device's, the number on the card counts to the constant.  No scale is dealt.
--| At any scale that counts to the device's, the number on the card counts to the natural Episode 12 prints.  No scale is dealt.
theorem at_the_devices_scale_it_is_the_number_printed : ∀ the_scale : Card, compute_the_length_of the_scale = all_possible_variables →
    compute_the_length_of (the_number_on_the_card the_scale) = the_other_natural :=
  fun the_scale at_the_scale => by
    have arranged : bent_card.perform_the_rite Nat List.length all_possible_variables = arrange_the_information_appropriately := rfl
    rw [the_number_counted_is_the_natural_inferred, at_the_scale, arranged]; unfold the_other_natural; rw [the_other_machine_agrees]

theorem a_layer_for_every_cell : ∀ a_card : Card, lean_counts_the_facts (a_demonstration_of_a_natural_number (the_value_of a_card)) = compute_the_length_of a_card
  | .tree _ => rfl
  | .dt _ _ the_rest => congrArg (· + 1) (a_layer_for_every_cell the_rest)

theorem the_ratio_on_the_card_is_the_pair (the_scale : Card) :
    ∃ this that : Natural, the_ratio_on_the_card the_scale = .number zero this (.number zero that (.zero zero))
      ∧ lean_counts_the_facts this = (bent_card.perform_the_rite Nat List.length (compute_the_length_of the_scale)).1 * compute_the_length_of the_scale
      ∧ lean_counts_the_facts that = (bent_card.perform_the_rite Nat List.length (compute_the_length_of the_scale)).2 := by
  obtain ⟨the_first, the_second⟩ := Prod.ext_iff.1 (the_pair_counted_is_the_pair_on_the_count the_scale)
  simp only [some_2d_object_called] at the_first the_second
  exact ⟨_, _, rfl, by rw [a_layer_for_every_cell, the_trick_to_multiplication, the_first], by rw [a_layer_for_every_cell, the_second]⟩

def lean_demonstrates : Natural → FACT
  | .zero is_a_fact => is_a_fact
  | .number is_a_fact _ _ => is_a_fact

def a_rational_proof_of : List FACT → List FACT → Rational
  | [], _ => .zero FACT.Truth
  | is_a_fact :: the_rest_of_this, that => .number is_a_fact
                                                   (lean_computes_a_proof_index_for the_rest_of_this)
                                                   (.number is_a_fact (lean_computes_a_proof_index_for that) (.zero is_a_fact))

def read_as_a_number : Rational → Number
  | .zero is_a_fact => .zero is_a_fact
  | .number _ the_nth_rational_number _ => a_place_holder_for_value the_nth_rational_number

def a_fractional_representation : Number → Rational
  | .zero is_a_fact => .zero is_a_fact
  | .one holds a_value => Rational.number holds (a_demonstration_of_a_natural_number a_value)
        (Rational.number holds (a_demonstration_of_a_natural_number (interpreted_by_the_device 1)) (Rational.zero holds))

def with_the_fact_put_back : Rational → Number
  | .zero is_a_fact => .zero is_a_fact
  | .number is_a_fact its_natural _ => .one is_a_fact (a_place_holder_for_value its_natural)


theorem THE_TRICK!_equal_under_propositional_extensionality : ∀ the_tape : List FACT,
                                                        lean_counts_the_facts (lean_computes_a_proof_index_for the_tape) = the_tape.length
  | [] => rfl
  | _ :: the_rest_of_them => congrArg (· + 1) (THE_TRICK!_equal_under_propositional_extensionality the_rest_of_them)

theorem ARGUMENT03_ℚ_is_never_far_behind : ∀ q : Rat, ∃ a_tape : Rational,
      count_the_ones (a_place_holder_for_value (read_as_a_fraction a_tape).1) * q.den
        = q.num.natAbs * count_the_ones (a_place_holder_for_value (read_as_a_fraction a_tape).2)
    ∧ ((lean_demonstrates (read_as_a_fraction a_tape).1).truth ↔ 0 ≤ q.num) := by
  intro q
  cases how_much : q.num.natAbs with
  | zero =>
      have nothing_on_top : q.num = 0 := Int.natAbs_eq_zero.mp how_much
      refine ⟨.zero FACT.Truth, ?_, ?_⟩
      · show 0 * q.den = 0 * _
        rw [Nat.zero_mul, Nat.zero_mul]
      · rw [nothing_on_top]; exact ⟨fun _ => Int.le_refl 0, fun _ => rfl⟩
  | succ one_less =>
      match ARGUMENT02_THE_ℕatural_numbers_everybody! one_less, ARGUMENT02_THE_ℕatural_numbers_everybody! q.den with
      | ⟨this, this_counts_one_less⟩, ⟨that, that_counts_what_is_below⟩ =>
          refine ⟨.number { truth := 0 ≤ q.num, click := inferInstance } this (.number FACT.Truth that (.zero FACT.Truth)), ?_, Iff.rfl⟩
          show (count_the_ones (a_place_holder_for_value this) + 1) * q.den = (one_less + 1) * count_the_ones (a_place_holder_for_value that)
          rw [this_counts_one_less, that_counts_what_is_below]

theorem the_rational_numbers_ladies_and_gentlemen : ∀ q : Rat, ∃ a_proof : List FACT × List FACT,
      lean_counts_the_facts (read_as_a_fraction (a_rational_proof_of a_proof.1 a_proof.2)).1 = q.num.natAbs
    ∧ lean_counts_the_facts (read_as_a_fraction (a_rational_proof_of a_proof.1 a_proof.2)).2 = q.den
    ∧ ((lean_demonstrates (read_as_a_fraction (a_rational_proof_of a_proof.1 a_proof.2)).1).truth ↔ 0 ≤ q.num) := by
  intro q
  cases how_much : q.num.natAbs with
  | zero =>
      have nothing_on_top : q.num = 0 := Int.natAbs_eq_zero.mp how_much
      have one_below : q.den = 1 := by
        have in_lowest_terms := q.reduced
        rw [how_much] at in_lowest_terms
        exact (Nat.gcd_zero_left q.den).symm.trans in_lowest_terms
      refine ⟨([], []), rfl, ?_, ?_⟩
      · rw [one_below]; rfl
      · rw [nothing_on_top]; exact ⟨fun _ => Int.le_refl 0, fun _ => rfl⟩
  | succ one_less =>
      refine ⟨({ truth := 0 ≤ q.num, click := inferInstance } :: List.replicate one_less FACT.Truth, List.replicate q.den FACT.Truth), ?_, ?_, ?_⟩
      · show lean_counts_the_facts (lean_computes_a_proof_index_for (List.replicate one_less FACT.Truth)) + 1 = one_less + 1
        rw [THE_TRICK!_equal_under_propositional_extensionality, List.length_replicate]
      · show lean_counts_the_facts (lean_computes_a_proof_index_for (List.replicate q.den FACT.Truth)) = q.den
        rw [THE_TRICK!_equal_under_propositional_extensionality, List.length_replicate]
      · exact Iff.rfl
--| wait for applause
------------------------------------------------------------------------------------------------------------------------------------------




def a_continuation : Sequence → (Natural × Rational)
--| T => TTTT
  | .nil is_a_fact  => (.zero is_a_fact , Rational.zero is_a_fact)
  | .index _ a_rational_number _ => ((read_as_a_fraction a_rational_number).1 , a_rational_number)

theorem ARGUMENT04_the_continued_fraction : ∀ q : Rat, ∃ a_tape : Sequence,
      count_the_ones (a_place_holder_for_value (read_as_a_fraction (a_continuation a_tape).2).1) * q.den
        = q.num.natAbs * count_the_ones (a_place_holder_for_value (read_as_a_fraction (a_continuation a_tape).2).2)
    ∧ ((lean_demonstrates (a_continuation a_tape).1).truth ↔ 0 ≤ q.num) :=
  fun q =>
    match ARGUMENT03_ℚ_is_never_far_behind q with
    | ⟨the_ratio, it_reads_as_asked⟩ => ⟨.index FACT.Truth the_ratio (.nil FACT.Truth), it_reads_as_asked⟩

def the_fact_so_deep : Sequence → Nat → FACT
  | .nil is_a_fact, _ => is_a_fact
  | .index is_a_fact _ _, 0 => is_a_fact
  | .index _ _ the_rest_of_it, deeper + 1 => the_fact_so_deep the_rest_of_it deeper

def an_integer_for (it_holds : Prop) : Decidable it_holds → an_interpretation
  | isTrue _ => assume ast₁
  | isFalse _ => - assume ast₁

def read_as_an_integer (a_fact : FACT) : an_interpretation := an_integer_for a_fact.truth a_fact.click

def the_fact_of_the_integer (an_integer : an_interpretation) : FACT :=
  { truth := an_integer.contravariance < an_integer.covariance, click := inferInstance }

def the_opposite_of (a_fact : FACT) : FACT := the_fact_of_the_integer (- read_as_an_integer a_fact)

theorem negated_it_holds_just_when_it_did_not : ∀ (it_holds : Prop) (the_click : Decidable it_holds),
    (the_fact_of_the_integer (- an_integer_for it_holds the_click)).truth ↔ ¬ it_holds
  | _, isTrue it_does => ⟨fun the_opposite_holds => Bool.noConfusion ((rfl : does_the_compiler_know? (ast₀ - ast₁) = false).symm.trans the_opposite_holds),
                          fun it_does_not => absurd it_does it_does_not⟩
  | _, isFalse it_does_not => ⟨fun _ => it_does_not, fun _ => (rfl : does_the_compiler_know? (ast₁ - ast₀) = true)⟩

theorem the_opposite_holds_just_when_the_fact_does_not (a_fact : FACT) : (the_opposite_of a_fact).truth ↔ ¬ a_fact.truth :=
  negated_it_holds_just_when_it_did_not a_fact.truth a_fact.click

def the_diagonal_from : Nat → Limit → Sequence
  | _, .nil is_a_fact => .nil is_a_fact
  | so_deep, .index is_a_fact a_sequence the_rest_of_them =>
      .index (the_opposite_of (the_fact_so_deep a_sequence so_deep)) (.zero is_a_fact) (the_diagonal_from (so_deep + 1) the_rest_of_them)

def is_one_of : Sequence → Limit → Prop
  | _, .nil _ => False
  | this, .index _ a_sequence the_rest_of_them => a_sequence = this ∨ is_one_of this the_rest_of_them

theorem somewhere_down_the_diagonal_it_says_the_opposite : ∀ (every_sequence_listed : Limit) (so_deep : Nat) (any_one_of_them : Sequence),
    is_one_of any_one_of_them every_sequence_listed →
      ∃ this_far_down, ((the_fact_so_deep (the_diagonal_from so_deep every_sequence_listed) this_far_down).truth
                          ↔ ¬ (the_fact_so_deep any_one_of_them (so_deep + this_far_down)).truth)
  | .nil _, _, _, it_is_listed => it_is_listed.elim
  | .index _ _ the_rest_of_them, so_deep, any_one_of_them, it_is_listed =>
      it_is_listed.elim
        (fun it_is_this_one => ⟨0, it_is_this_one ▸ the_opposite_holds_just_when_the_fact_does_not _⟩)
        (fun it_is_further_down =>
          match somewhere_down_the_diagonal_it_says_the_opposite the_rest_of_them (so_deep + 1) any_one_of_them it_is_further_down with
          | ⟨this_far_down, it_says_the_opposite⟩ => ⟨this_far_down + 1, (Nat.add_right_comm so_deep 1 this_far_down) ▸ it_says_the_opposite⟩)

theorem ARGUMENT05_the_diagonal : ∀ (every_sequence_listed : Limit) (any_one_of_them : Sequence),
    is_one_of any_one_of_them every_sequence_listed → the_diagonal_from 0 every_sequence_listed ≠ any_one_of_them :=
  fun every_sequence_listed any_one_of_them it_is_listed they_are_the_same =>
    match somewhere_down_the_diagonal_it_says_the_opposite every_sequence_listed 0 any_one_of_them it_is_listed with
    | ⟨this_far_down, it_says_the_opposite⟩ => by
        rw [they_are_the_same, Nat.zero_add] at it_says_the_opposite
        exact (fun it_does_not => it_does_not (it_says_the_opposite.2 it_does_not)) (fun it_does => it_says_the_opposite.1 it_does it_does)

def some_binary_operator : Natural → Natural → Natural
  | .zero _, that => that
  | .number is_a_fact its_number what_is_under, that => .number is_a_fact its_number (some_binary_operator what_is_under that)

theorem the_binary_operation_of_addition : ∀ this that : Natural,
    lean_counts_the_facts (some_binary_operator this that) = lean_counts_the_facts this + lean_counts_the_facts that
  | .zero _, that => (Nat.zero_add _).symm
  | .number _ _ one_less_than, that => by
      show lean_counts_the_facts (some_binary_operator one_less_than that) + 1 = lean_counts_the_facts one_less_than + 1 + lean_counts_the_facts that
      rw [the_binary_operation_of_addition one_less_than that, Nat.add_right_comm]

def integer_division : Natural → Natural → Rational
  | .zero is_a_fact, _ => .zero is_a_fact
  | .number is_a_fact _ what_is_under, that => .number is_a_fact what_is_under (.number is_a_fact that (.zero is_a_fact))

theorem by_integer_division : ∀ this that : Natural,
    lean_counts_the_facts (read_as_a_fraction (integer_division this that)).1 = lean_counts_the_facts this
  | .zero _, _ => rfl
  | .number _ _ _, _ => rfl

def continue_generation : Sequence → Sequence
  | .nil is_given => .index is_given (integer_division (lean_computes_a_proof_index_for [is_given])
                                                       (lean_computes_a_proof_index_for [is_given])) (.nil is_given)
  | .index is_shown_to_be the_last_ratio_of the_ones_before =>
      .index is_shown_to_be
        (integer_division
          (some_binary_operator (read_as_a_fraction the_last_ratio_of).1 (read_as_a_fraction the_last_ratio_of).2)
          (read_as_a_fraction the_last_ratio_of).1)
        (.index is_shown_to_be the_last_ratio_of the_ones_before)

def elaborate_the_next_computation : List FACT → Sequence
  | [] => .nil FACT.Truth
  | _ :: more => continue_generation (elaborate_the_next_computation more)

def current_index (a_sequence : Sequence) : Nat := lean_counts_the_facts (a_continuation a_sequence).1
def previous_value (a_sequence : Sequence) : Nat := lean_counts_the_facts (read_as_a_fraction (a_continuation a_sequence).2).2

theorem the_fibonacci_numbers_ladies_and_gentlemen! :
    [[zero], [zero, zero], [zero, zero, zero], [zero, zero, zero, zero], [zero, zero, zero, zero, zero], [zero, zero, zero, zero, zero, zero]].map
        (fun the_tape => (previous_value (elaborate_the_next_computation the_tape), current_index (elaborate_the_next_computation the_tape)))
      = [(1, 1), (1, 2), (2, 3), (3, 5), (5, 8), (8, 13)] := rfl

def a_running_computation : Sequence → Number
  | .nil is_a_fact => .zero is_a_fact
  | .index value _ in_the_sequence => .one value (read_as_a_number (a_continuation in_the_sequence).2)

def a_range_of_convergence: Limit → (Rational × Rational)
  | .nil is_a_fact => (Rational.zero is_a_fact, (a_continuation (Sequence.nil is_a_fact)).2)
  | .index _ of_a_partial_sum approaches_a_limit => (a_fractional_representation (a_running_computation of_a_partial_sum),
                                                              match (approaches_a_limit) with
                                                              | .nil _ => (a_continuation of_a_partial_sum).2
                                                              | .index _ of_the_previous_sum _ => (a_continuation of_the_previous_sum).2
                                                              )

def a_limit_point_represented_by_a_number: Limit → Number
  | .nil is_a_fact => .zero is_a_fact
  | .index points_to a_partial_sum _ => .one points_to (a_running_computation a_partial_sum)
def a_rational_interpretation : Number → Rational
  | .zero is_a_fact => .zero is_a_fact
  | .one is_a_fact what_is_under => .number is_a_fact (.number is_a_fact what_is_under (.zero is_a_fact)) (.zero is_a_fact)
--| One layer for every fact on the tape but the last.
theorem a_natural_is_one_short_of_its_tape : ∀ a_number : Number,
    lean_counts_the_facts (a_demonstration_of_a_natural_number a_number) + 1 = (Number.peano a_number).length
  | .zero _ => rfl
  | .one _ the_rest => congrArg (· + 1) (a_natural_is_one_short_of_its_tape the_rest)

--| Read as a fraction: the number, over one.
theorem a_number_is_itself_over_one : ∀ a_number : Number,
    lean_counts_the_facts (read_as_a_fraction (a_fractional_representation a_number)).1 + 1 = (Number.peano a_number).length
    ∧ lean_counts_the_facts (read_as_a_fraction (a_fractional_representation a_number)).2 = 1
  | .zero _ => ⟨rfl, rfl⟩
  | .one _ the_rest => ⟨congrArg (· + 1) (a_natural_is_one_short_of_its_tape the_rest), rfl⟩

--| Pimped, the tape is half as many inferred facts.  Twice them is the number and one, or the number and the truth.
theorem twice_the_inferred_facts_is_the_number_and_one_more : ∀ a_number : Number,
    2 * (pimp_my_proof ((Number.peano a_number).map (fun (a_fact : FACT) => @FACT.truth a_fact))).length
        = lean_counts_the_facts (read_as_a_fraction (a_fractional_representation a_number)).1 + 1
    ∨ 2 * (pimp_my_proof ((Number.peano a_number).map (fun (a_fact : FACT) => @FACT.truth a_fact))).length
        = lean_counts_the_facts (read_as_a_fraction (a_fractional_representation a_number)).1 + 2 := by
  intro a_number
  have one_short := (a_number_is_itself_over_one a_number).1
  rw [half_as_many_rungs]
  rcases the_remainder_is_the_truth ((Number.peano a_number).map (fun (a_fact : FACT) => @FACT.truth a_fact)) with even | odd
  · left; rw [even, List.length_map]; omega
  · right; rw [odd, List.length_append, List.length_map, List.length_singleton]; omega

def a_sequence_that_runs_to : Number → Sequence
  | .zero is_a_fact => .nil is_a_fact
  | .one is_a_fact what_is_under => .index is_a_fact (.zero is_a_fact) (.index is_a_fact (a_rational_interpretation what_is_under) (.nil is_a_fact))
def a_limit_that_points_to : Number → Limit
  | .zero is_a_fact => .nil is_a_fact
  | .one is_a_fact what_is_under => .index is_a_fact (a_sequence_that_runs_to what_is_under) (.nil is_a_fact)


def a_sample_calculation: Sample → Number
  | .initial_condition _ may_exist => a_limit_point_represented_by_a_number may_exist
  | .signal_response incoming _ outgoing computation _ => .one incoming (.one outgoing (a_limit_point_represented_by_a_number computation))

def a_sample_result: Sample → (Number × (Rational × Rational))
  | .initial_condition is_assumed to_exist => (.zero is_assumed, a_range_of_convergence to_exist)
  | .signal_response _ some_value _ another_value more_samples => (a_sample_calculation more_samples ,
                       (a_fractional_representation (a_limit_point_represented_by_a_number some_value), a_fractional_representation (a_limit_point_represented_by_a_number another_value)))


theorem ARGUMENT06_cant_catch_me_slippin :
      (∀ (the_FACT_dot_TRUTH : FACT) (glued_to_the_table : Limit),
          a_sample_calculation (.initial_condition the_FACT_dot_TRUTH glued_to_the_table) = a_limit_point_represented_by_a_number glued_to_the_table)

    ∧ (∀ (a_force_applied μN : FACT) (enough not_enough pressure: Limit) (along_a_path standing_still  : Sample),
          a_sample_calculation (.signal_response a_force_applied enough μN pressure along_a_path)
        = a_sample_calculation (.signal_response a_force_applied not_enough μN pressure standing_still)) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

abbrev xzibit := Prop
theorem THEOREM07_yo_mtv!_pimp_my_proof :
    ∀ (X Z : xzibit),
      ∀ to_the ∈ the_knower_can_logically_infer (pimp_my_proof [X, Z]),
        X → to_the → Z :=
  fun theorem_prover your_theorem_prover officially_been_pimped a_proof_about_proving_theorems_while_proving_theorems inferred_by_lean about_the_device =>
    match officially_been_pimped, (show officially_been_pimped ∈ [(theorem_prover → your_theorem_prover)]
                              from a_proof_about_proving_theorems_while_proving_theorems), about_the_device with
    | _, .head _, perform_the_rite => perform_the_rite inferred_by_lean

abbrev the_numerator_is_a_proof (a_ratio : Rational) : Prop := (lean_demonstrates (read_as_a_fraction a_ratio).1).truth
abbrev the_denominator_is_a_proof (a_ratio : Rational) : Prop := (lean_demonstrates (read_as_a_fraction a_ratio).2).truth

def the_knower_must_conclude : Sequence → Prop
  | .nil _ => True
  | .index _ a_ratio (.nil _) => the_knower_logically_infers_b_from_a (the_numerator_is_a_proof a_ratio) (the_denominator_is_a_proof a_ratio)
  | .index _ a_ratio (.index argument number path) =>
        the_knower_logically_infers_b_from_a (the_numerator_is_a_proof a_ratio) (the_denominator_is_a_proof a_ratio)
      ∧ the_knower_logically_infers_b_from_a (the_denominator_is_a_proof a_ratio) (the_numerator_is_a_proof number)
      ∧ the_knower_must_conclude (.index argument number path)

def lean_believes : Sequence → Prop
  | .nil _ => True
  | .index _ a_ratio (.nil _) => the_denominator_is_a_proof a_ratio
  | .index _ _ (.index it_is_true the_next_ratio is_encoded_here) => lean_believes (.index it_is_true the_next_ratio is_encoded_here)

noncomputable abbrev a_repetitive_argument:=
  @REPEATABLE.repeatable_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07
noncomputable abbrev interpret_some_bits_as_facts :=
  @ObservationProcess.iterate FACT the_first_card argument01 argument02 argument03 argument04 argument05
    (@BINARY.observation_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06)
    (@BINARY.bit FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06)
noncomputable abbrev is_the_computation_of_a_value :=
  @RepeatableProcess.stimulus FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 a_repetitive_argument
noncomputable abbrev the_explanation_of_the_computation_of_a_value :=
  @RepeatableProcess.expectation FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 a_repetitive_argument
noncomputable abbrev repeat_the_process :=
  @RepeatableProcess.iterate FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 a_repetitive_argument
noncomputable abbrev another_symbol_for_RFL_is := @DISTINGUISHABLE.fact FACT the_first_card argument01

theorem ARGUMENT07_the_pimped_rational_argument_AKA_modus_ponens :
      (is_the_computation_of_a_value = interpret_some_bits_as_facts)
    ∧ (the_explanation_of_the_computation_of_a_value = Trial.hypothesis FACT.Truth interpret_some_bits_as_facts)
    ∧ (∀ (X : FACT) (x : Sample) (Z : FACT) (z : Sample) («X x → Z z» : Trial),
          repeat_the_process (Trial.signal_response X x Z z «X x → Z z»)
        = Trial.signal_response Z is_the_computation_of_a_value another_symbol_for_RFL_is z the_explanation_of_the_computation_of_a_value)
    ∧ (repeat_the_process the_explanation_of_the_computation_of_a_value
        = Trial.signal_response FACT.Truth interpret_some_bits_as_facts FACT.Truth interpret_some_bits_as_facts
                                                                                  the_explanation_of_the_computation_of_a_value) :=
  ⟨rfl, rfl, fun _ _ _ _ _ => rfl, rfl⟩


def a_memoized_table: Trial → (Natural × (Rational × Rational))
  | .hypothesis could_be_true for_some_sample => (.zero could_be_true, (a_sample_result for_some_sample).2)
  | .signal_response before some_sample after another_sample the_trials_before =>
      (Natural.number before (a_sample_result some_sample).1
         (Natural.number after (a_sample_result another_sample).1 (a_memoized_table the_trials_before).1),
       ((a_sample_result some_sample).2.1, (a_sample_result another_sample).2.2))


def the_reading_on_the_dial: Trial → Number
  | .hypothesis could_be_true for_some_sample => Number.one could_be_true (a_sample_calculation for_some_sample)
  | .signal_response before some_sample after another_sample _ =>
      match before.click, after.click with
      | isTrue _, isFalse _ => a_sample_calculation another_sample
      | _, _                => a_sample_calculation some_sample

def might_be_a_pattern? : Trial → Prop
  | .hypothesis _ _ => True
  | .signal_response X _ Z _ the_trials_before =>
      the_knower_logically_infers_b_from_a X.truth Z.truth ∧ might_be_a_pattern? the_trials_before

theorem i_assume_YOU_the_READER_too_can_rfl_this__ROFL :
    ∀ (X : FACT) (x : Sample) (Z : FACT) (z : Sample) («X x → Z z» : Trial),
        (might_be_a_pattern? (Trial.signal_response X x Z z «X x → Z z») → X.truth → Z.truth)
      ∧ might_be_a_pattern? (repeat_the_process (Trial.signal_response X x Z z «X x → Z z»)) :=
  fun X _ Z _ _ =>
    ⟨fun ⟨does_true_equal_true?, _⟩ could_this_be_true? =>
        THEOREM07_yo_mtv!_pimp_my_proof
          X.truth Z.truth _ (.head _) could_this_be_true? does_true_equal_true?,
     ⟨fun _ => rfl, trivial⟩⟩

noncomputable abbrev some_expression_of_a_computation :=
  @NUMERIC.computational_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08
noncomputable abbrev the_representation_of_a_number :=
  @ComputationalProcess.output FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 some_expression_of_a_computation
noncomputable abbrev some_conclusion_can_be_drawn :=
  @ComputationalProcess.closure FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 some_expression_of_a_computation
noncomputable abbrev reason_lean_agrees_with : Study :=
  Study.book_of_records FACT.Truth the_explanation_of_the_computation_of_a_value (Study.hypothesis another_symbol_for_RFL_is)

theorem ARGUMENT08_the_argument_makes_sense_for_some_computable_reason :
      (@ComputationalProcess.repeatable_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 some_expression_of_a_computation
        = a_repetitive_argument)
    ∧ (the_representation_of_a_number = some reason_lean_agrees_with)
    ∧ (∀ (possible_fact : FACT),
          some_conclusion_can_be_drawn (Study.hypothesis possible_fact)
        = Study.book_of_records possible_fact the_explanation_of_the_computation_of_a_value reason_lean_agrees_with)
    ∧ (∀ (possible_fact : FACT) (as_understood_by_lean : Trial) (as_three_rational_numbers : Study),
          some_conclusion_can_be_drawn (Study.book_of_records possible_fact as_understood_by_lean as_three_rational_numbers)
        = Study.book_of_records possible_fact (repeat_the_process as_understood_by_lean) reason_lean_agrees_with)
    ∧ (∀ (possible_fact : FACT) (as_understood_by_lean : Trial) (as_three_rational_numbers : Study),
          some_conclusion_can_be_drawn (some_conclusion_can_be_drawn (Study.book_of_records possible_fact as_understood_by_lean as_three_rational_numbers))
        = Study.book_of_records possible_fact (repeat_the_process (repeat_the_process as_understood_by_lean)) reason_lean_agrees_with) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def study_the_machine: Study → (Rational × (Rational × Rational))
  | .hypothesis could_be_true => (Rational.zero could_be_true , (.zero could_be_true , .zero could_be_true))
  | .book_of_records f t _ =>
           match (a_memoized_table t) with
           | (a, b, c) => (Rational.number f a b, (b,c))

def a_conclusion: Study → Number
  | .hypothesis could_be_true => .zero could_be_true
  | .book_of_records is_recorded a_trial _ => .one is_recorded (the_reading_on_the_dial a_trial)


def an_elaborate_definition: Computation → (Number × (Rational × (Rational × Rational)))
  | .program is_a_fact about_a_study => (.zero is_a_fact, study_the_machine about_a_study)
  | .compute is_computed from_the_input to_the_output the_computation_before =>
      (.one is_computed (an_elaborate_definition the_computation_before).1,
       ((study_the_machine from_the_input).1, (study_the_machine to_the_output).2))

def a_study_on (the_tape : List FACT) : Study :=
  .book_of_records zero (.hypothesis zero (.initial_condition zero (.index zero (elaborate_the_next_computation the_tape) (.nil zero)))) (.hypothesis zero)

def a_computation_from_one_tape_to_the_next (the_tape : List FACT) : Computation :=
  .compute zero (a_study_on the_tape) (a_study_on (zero :: the_tape)) (.program zero (a_study_on the_tape))


noncomputable abbrev a_representable_argument :=
  @REPRESENTABLE.calculation_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09
noncomputable abbrev the_book_stays_open :=
  @ComputationalProcess.closure FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07
    (@TuringProcess.computational_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 a_representable_argument)
noncomputable abbrev what_is_on_the_screen :=
  @TuringProcess.state FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 a_representable_argument
noncomputable abbrev what_the_machine_computes :=
  @TuringProcess.compute? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 a_representable_argument
noncomputable abbrev one_turing_step :=
  @TuringProcess.turing_step? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 a_representable_argument

def the_binary_operator (this_tape that_tape : List FACT) : Computation :=
  .compute zero (a_study_on this_tape) (a_study_on that_tape) (.program zero (a_study_on this_tape))

theorem ARGUMENT09_the_binary_operator :
      (∀ (any_study : Study), the_book_stays_open any_study = any_study)
    ∧ (what_is_on_the_screen
        = Computation.compute another_symbol_for_RFL_is reason_lean_agrees_with (some_conclusion_can_be_drawn reason_lean_agrees_with)
            (Computation.program FACT.Truth (Study.hypothesis another_symbol_for_RFL_is)))
    ∧ (∀ (this_tape that_tape : List FACT),
          what_the_machine_computes (the_binary_operator this_tape that_tape) = some (a_study_on that_tape))
    ∧ (∀ (this_tape that_tape : List FACT),
          one_turing_step (the_binary_operator this_tape that_tape)
        = Computation.compute zero (a_study_on this_tape) (a_study_on that_tape) what_is_on_the_screen)
    ∧ (∀ (the_tape : List FACT),
          a_computation_from_one_tape_to_the_next the_tape = the_binary_operator the_tape (zero :: the_tape)) :=
  ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

noncomputable abbrev a_physical_metaphor :=
  @PHYSICAL.noisy_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10
noncomputable abbrev an_idealized_theorem_prover :=
  @TuringProcess.program FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 a_representable_argument
noncomputable abbrev a_running_time_metaphor :=
  @NoisyProcess.program FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 a_physical_metaphor
noncomputable abbrev now_in_fact :=
  @PHYSICAL.threshold FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10
noncomputable abbrev the_next_tick :=
  @NoisyProcess.next_recursive_step? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 a_physical_metaphor
noncomputable abbrev the_next_tock :=
  @NoisyProcess.next_representation? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 a_physical_metaphor

theorem ARGUMENT10_lean_exhausts_all_arguments :
      (an_idealized_theorem_prover = reason_lean_agrees_with)
    ∧ (a_running_time_metaphor
        = ChaitinsNumberSequence.halting FACT.Truth (Computation.program another_symbol_for_RFL_is reason_lean_agrees_with))
    ∧ (now_in_fact
        = ChaitinsNumberSequence.nonhalting FACT.Truth (Computation.program another_symbol_for_RFL_is reason_lean_agrees_with)
            (some (ChaitinsNumberSequence.halting FACT.Truth (Computation.program FACT.Truth reason_lean_agrees_with))))
    ∧ (the_next_tock a_running_time_metaphor = a_running_time_metaphor)
    ∧ (the_next_tock now_in_fact
        = ChaitinsNumberSequence.nonhalting FACT.Truth (Computation.program another_symbol_for_RFL_is reason_lean_agrees_with) none)
    ∧ (∀ (possible_fact : FACT) (as_three_rational_numbers : Study),
          the_next_tick (Computation.program possible_fact as_three_rational_numbers) = none)
    ∧ (∀ (this_tape that_tape : List FACT),
          the_next_tick (the_binary_operator this_tape that_tape)
        = some (Computation.compute zero (a_study_on this_tape) (a_study_on that_tape) (the_binary_operator this_tape that_tape))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

noncomputable abbrev a_cannot_fail_comparison :=
  @COMPARABLE.physical_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11
noncomputable abbrev the_symbol :=
  @PhysicalProcess.representation FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 a_cannot_fail_comparison
noncomputable abbrev the_invariant :=
  @PhysicalProcess.invariant FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 a_cannot_fail_comparison
noncomputable abbrev the_value :=
  @PhysicalProcess.value FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 a_cannot_fail_comparison
noncomputable abbrev embiggen_the_frinkahedron :=
  @PhysicalProcess.embiggen? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 a_cannot_fail_comparison
noncomputable abbrev is_smaller_than :=
  @COMPARABLE.smaller_than FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11

theorem ARGUMENT11_if_you_know_you_know :
      (the_symbol = True)
    ∧ (the_invariant = Metavariable.base another_symbol_for_RFL_is True)
    ∧ (the_value = Metavariable.base FACT.Truth (ULift.up True))
    ∧ (embiggen_the_frinkahedron the_invariant = the_value)
    ∧ (∀ (possible_fact : FACT) (whatever_it_was : Metavariable _),
          embiggen_the_frinkahedron (Metavariable.step possible_fact whatever_it_was) = Metavariable.step possible_fact the_value)
    ∧ (∀ (or not : Metavariable _), is_smaller_than or not ↔ or = not) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

noncomputable abbrev an_observed_argument :=
  @OBSERVED.slip_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12
noncomputable abbrev the_projection :=
  @SlipProcess.projection FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 an_observed_argument
noncomputable abbrev the_stress :=
  @SlipProcess.stress FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 an_observed_argument
noncomputable abbrev the_breaking_point_of_credulity :=
  @SlipProcess.threshold FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 an_observed_argument
noncomputable abbrev what_was_observed :=
  @OBSERVED.observation FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12
noncomputable abbrev it_happened :=
  @SlipProcess.happened FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 an_observed_argument

theorem ARGUMENT12_an_apparent_coincidence :
      (the_projection = Sophism.origin FACT.Truth now_in_fact Number)
    ∧ (the_stress = a_running_time_metaphor)
    ∧ (the_breaking_point_of_credulity = Prop)
    ∧ (what_was_observed = FACT)
    ∧ (∀ (possible_fact : FACT) (so_far : ChaitinsNumberSequence) (some_type : Type),
          it_happened (Sophism.origin possible_fact so_far some_type)
        = Sophism.origin another_symbol_for_RFL_is a_running_time_metaphor Prop)
    ∧ (∀ (possible_fact : FACT) (so_far : ChaitinsNumberSequence) (some_type : Type) (whatever_was_under_it : Sophism.{0}),
          it_happened (Sophism.dimension possible_fact so_far some_type whatever_was_under_it)
        = Sophism.dimension possible_fact so_far (Metavariable some_type) the_projection) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

noncomputable abbrev a_present_argument :=
  @PRESENT.santa_claus FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13
noncomputable abbrev a_failure_to_stay_put :=
  @SensingProcess.static_fraction FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 a_present_argument
noncomputable abbrev what_has_accumulated :=
  @SensingProcess.accumulation FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 a_present_argument
noncomputable abbrev use_force :=
  @SensingProcess.use_force FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 a_present_argument
noncomputable abbrev the_slot_for_the_upness :=
  @PRESENT.quantum FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13

theorem ARGUMENT13_typesetting_a_page_is_a_computational_process :
      (a_failure_to_stay_put = an_observed_argument)
    ∧ (what_has_accumulated = Area.tree FACT.Truth)
    ∧ (∀ (possible_fact : FACT), use_force (Area.tree possible_fact) = Area.tree another_symbol_for_RFL_is)
    ∧ (∀ (possible_fact : FACT) (the_number : Number) (whatever_was_under_it : Area),
          use_force (Area.dt possible_fact the_number whatever_was_under_it) = Area.dt possible_fact the_number (Area.tree FACT.Truth))
    ∧ (∀ (an_area : Area), use_force (use_force an_area) = use_force an_area)
    ∧ (the_slot_for_the_upness = ULift.{1,0} FACT) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun an_area => match an_area with | .tree _ => rfl | .dt _ _ _ => rfl, rfl⟩

def an_elaborate_hoax: Computation → Number
  | .program is_a_fact about_a_study => .one is_a_fact (a_conclusion about_a_study)
  | .compute is_computed from_the_input to_the_output _ =>
      match is_computed.click with
      | isTrue _  => .one is_computed (a_conclusion to_the_output)
      | isFalse _ => .one is_computed (a_conclusion from_the_input)

def noncomputable_claptrap: ChaitinsNumberSequence → (Natural × (Rational × (Rational × Rational)))
  | .halting it_halts on_a_computation => (.zero it_halts, (an_elaborate_definition on_a_computation).2)
  | .nonhalting is_still_running a_computation the_work_underway =>
      (Natural.number is_still_running (an_elaborate_definition a_computation).1
         (match the_work_underway with
          | none => .zero is_still_running
          | some more_work => (noncomputable_claptrap more_work).1),
       (an_elaborate_definition a_computation).2)

def exit_0: ChaitinsNumberSequence → Number
  | .halting it_halts on_a_computation => .one it_halts (an_elaborate_hoax on_a_computation)
  | .nonhalting is_still_running a_computation _ => .one is_still_running (an_elaborate_hoax a_computation)

section ARGUMENT12_the_computational_mesh_card
open readers_experience

def a_sophisticated_definition: Sophism → (Rational × (Rational × (Rational × Rational)))
  | .origin is_a_fact about_a_sequence _ => (Rational.zero is_a_fact, (noncomputable_claptrap about_a_sequence).2)
  | .dimension is_a_fact about_a_sequence _ the_sophism_before =>
      (Rational.number is_a_fact (noncomputable_claptrap about_a_sequence).1 (a_sophisticated_definition the_sophism_before).1,
       (noncomputable_claptrap about_a_sequence).2)

def a_halting_sequence_on (the_tape : List FACT) : ChaitinsNumberSequence :=
  .halting zero (a_computation_from_one_tape_to_the_next the_tape)

def a_mesh_with_a_point_for_every_fact : List FACT → List FACT → Sophism.{0}
  | [], the_tape => .origin zero (a_halting_sequence_on the_tape) Number
  | a_fact :: more_facts, the_tape =>
      .dimension zero (a_halting_sequence_on (a_fact :: more_facts ++ the_tape)) Number (a_mesh_with_a_point_for_every_fact more_facts the_tape)

abbrev what_the_mesh_resolves (the_mesh : Sophism.{0}) :=
  ((lean_counts_the_facts (read_as_a_fraction (a_sophisticated_definition the_mesh).1).2, lean_counts_the_facts (read_as_a_fraction (a_sophisticated_definition the_mesh).1).1),
   (lean_counts_the_facts (read_as_a_fraction (a_sophisticated_definition the_mesh).2.1).2, lean_counts_the_facts (read_as_a_fraction (a_sophisticated_definition the_mesh).2.1).1),
   (lean_counts_the_facts (read_as_a_fraction (a_sophisticated_definition the_mesh).2.2.1).2, lean_counts_the_facts (read_as_a_fraction (a_sophisticated_definition the_mesh).2.2.1).1),
   (lean_counts_the_facts (read_as_a_fraction (a_sophisticated_definition the_mesh).2.2.2).2, lean_counts_the_facts (read_as_a_fraction (a_sophisticated_definition the_mesh).2.2.2).1))

theorem the_computational_mesh_ladies_and_gentlemen! :
    [[], [zero], [zero, zero], [zero, zero, zero]].map
        (fun a_fact_for_every_point => what_the_mesh_resolves (a_mesh_with_a_point_for_every_fact a_fact_for_every_point [zero]))
      = [((1, 0), (0, 1), (1, 1), (1, 2)), ((1, 1), (0, 1), (1, 2), (2, 3)), ((0, 1), (1, 1), (1, 2), (3, 5)),
         ((0, 1), (1, 1), (1, 2), (5, 8))] := rfl

end ARGUMENT12_the_computational_mesh_card

def a_sophisticated_number: Sophism → Number
  | .origin is_a_fact about_a_sequence _ => .one is_a_fact (exit_0 about_a_sequence)
  | .dimension is_a_fact about_a_sequence _ _ => .one is_a_fact (exit_0 about_a_sequence)

def a_mesh_that_resolves_to : Number → Sophism.{0}
  | .zero is_a_fact =>
      .origin is_a_fact (.halting is_a_fact (.program is_a_fact (.book_of_records is_a_fact
        (.hypothesis is_a_fact (.initial_condition is_a_fact (a_limit_that_points_to (.zero is_a_fact)))) (.hypothesis is_a_fact)))) Number
  | .one is_a_fact what_is_under =>
      .origin is_a_fact (.halting is_a_fact (.program is_a_fact (.book_of_records is_a_fact
        (.hypothesis is_a_fact (.initial_condition is_a_fact (a_limit_that_points_to (.one is_a_fact what_is_under)))) (.hypothesis is_a_fact)))) Number

section ARGUMENT13_the_map_card
open readers_experience

def the_number_on_the_area: Area → Number
  | .tree is_a_fact => .zero is_a_fact
  | .dt is_a_fact a_number _ => .one is_a_fact (a_sophisticated_number (a_mesh_that_resolves_to a_number))

def through_the_machine_and_back : List FACT → FACT → List FACT :=
  fun the_tape a_fact => (the_number_on_the_area (.dt a_fact (tapeNumber the_tape) (.tree a_fact))).peano

def as_it_clicks (the_tape : List FACT) : List Bool := the_tape.map (fun a_fact => @decide _ a_fact.click)

theorem the_map_ladies_and_gentlemen! :
    [([true, true], true), ([true, true], false), ([false, true], true), ([true, false], true), ([true, false, true], false)].map
        (fun what_goes_in => as_it_clicks (through_the_machine_and_back (what_goes_in.1.map dealt) (dealt what_goes_in.2)))
      = [[true, true, true, true, true, true, true, true],
         [false, true, true, true, true, true, true, true],
         [true, false, false, false, false, false, false, true],
         [true, true, true, true, true, true, true, false],
         [false, true, true, true, true, true, true, false, true]] := rfl

end ARGUMENT13_the_map_card

noncomputable abbrev a_measured_argument :=
  @MEASURABLE.gauge_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14
noncomputable abbrev the_clock :=
  @GaugeProcess.clock FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 a_measured_argument
noncomputable abbrev the_count :=
  @GaugeProcess.count FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 a_measured_argument
noncomputable abbrev tick :=
  @GaugeProcess.event? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 a_measured_argument
noncomputable abbrev was_observed_before :=
  @MEASURABLE.observed FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14

--| The clock does not tick.  The count ticks into a box, the box ticks once more, and then it is time.
theorem ARGUMENT14_it_takes_time_to_perform_computations :
      (the_clock = PigeonHole.this_superpigeon FACT.Truth (Area.tree FACT.Truth))
    ∧ (the_count = PigeonHole.a_pigeon another_symbol_for_RFL_is (Area.tree another_symbol_for_RFL_is) the_clock)
    ∧ (tick the_clock = the_clock)
    ∧ (tick the_count = PigeonHole.that_box another_symbol_for_RFL_is (Area.tree another_symbol_for_RFL_is) (Area.tree FACT.Truth) the_count the_clock)
    ∧ (tick (tick the_count) ≠ tick the_count)
    ∧ (tick (tick (tick the_count)) = tick (tick the_count))
    ∧ (was_observed_before the_clock the_count)
    ∧ (was_observed_before the_count (tick the_count))
    ∧ (¬ was_observed_before (tick the_count) the_count) :=
  ⟨rfl, rfl, rfl, rfl, (by intro same; cases same), rfl, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, (fun before => before.1)⟩

noncomputable abbrev a_gungan_argument :=
  @GUNGAN.meesa_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15
noncomputable abbrev the_gauge_again :=
  @MeesaProcess.gauge_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 a_gungan_argument
noncomputable abbrev the_concept :=
  @MeesaProcess.concept FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 a_gungan_argument
noncomputable abbrev the_life_debt :=
  @MeesaProcess.life_debt? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 a_gungan_argument
noncomputable abbrev is_a_mere_coincidence :=
  @GUNGAN.correllant? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15

--| One bang on the lid.  Under it, the count.  Lift the lid of any two jars with lids and they are the same jar.
theorem ARGUMENT15_Hamlets_soliloquy_2b_or_not_2b? :
      (the_gauge_again = a_measured_argument)
    ∧ (the_concept = Jar.bang FACT.Truth (Jar.color another_symbol_for_RFL_is (Area.tree FACT.Truth)))
    ∧ (∀ (possible_fact : FACT) (an_area : Area), the_life_debt (Jar.color possible_fact an_area) = Jar.color possible_fact an_area)
    ∧ (∀ (possible_fact : FACT) (whatever_was_in_it : Jar), the_life_debt (Jar.bang possible_fact whatever_was_in_it) = Jar.bang possible_fact the_concept)
    ∧ (∀ (possible_fact : FACT) (to_be or_not_to_be : Jar),
          the_life_debt (Jar.superposition possible_fact to_be or_not_to_be) = Jar.superposition possible_fact the_concept or_not_to_be)
    ∧ (∀ (a_jar : Jar), the_life_debt (the_life_debt a_jar) = the_life_debt a_jar)
    ∧ (is_a_mere_coincidence the_concept the_concept)
    ∧ (∀ (to_be or_not_to_be : Jar),
          is_a_mere_coincidence (Jar.superposition FACT.Truth to_be or_not_to_be) (Jar.superposition FACT.Truth or_not_to_be to_be))
    ∧ (¬ is_a_mere_coincidence the_concept (Jar.color another_symbol_for_RFL_is (Area.tree FACT.Truth)))
    ∧ (∀ (possible_fact : FACT) (an_area : Area), ¬ is_a_mere_coincidence (Jar.color possible_fact an_area) (Jar.color possible_fact an_area)) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
   fun a_jar => match a_jar with | .color _ _ => rfl | .bang _ _ => rfl | .superposition _ _ _ => rfl,
   ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun not_so => not_so.1, fun _ _ not_so => not_so.1⟩


noncomputable abbrev a_source_argument :=
  @SOURCE.cd_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16
noncomputable abbrev the_meesa_again :=
  @DigitalProcess.meesa_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 a_source_argument
noncomputable abbrev the_zero :=
  @DigitalProcess.zero FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 a_source_argument
noncomputable abbrev tock :=
  @DigitalProcess.tick FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 a_source_argument
noncomputable abbrev the_one :=
  @SOURCE.one FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16

--| Zero.  One, on a false lid, with the zero in both hands.  Zero again, but not the same zero.  One.
theorem ARGUMENT16_is_it_a_question_of_opposites? :
      (the_meesa_again = a_gungan_argument)
    ∧ (the_zero = Equivalation.zero_like FACT.Truth (Equivalation.physics FACT.Truth (Jar.bang FACT.Truth the_concept)))
    ∧ (the_one = tock the_zero)
    ∧ (the_one = Equivalation.one_like False the_zero the_zero)
    ∧ (∀ (possible_fact : FACT) (a_jar : Jar), tock (Equivalation.physics possible_fact a_jar) = Equivalation.physics possible_fact a_jar)
    ∧ (tock the_one = Equivalation.zero_like FACT.Truth the_zero)
    ∧ (tock (tock the_one) = the_one)
    ∧ (the_one ≠ the_zero)
    ∧ (tock (tock the_zero) ≠ the_zero) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, (by intro same; cases same), (by intro same; cases same)⟩

--| What the tick left on top, if it is a fact.
abbrev the_fact_on_top : Equivalation → Option FACT
  | .physics is_a_fact _ => some is_a_fact
  | .zero_like is_a_fact _ => some is_a_fact
  | .one_like _ _ _ => none
--| Whether what is on top clicks.  A statement with no fact has nothing to click.
abbrev what_is_on_top_clicks (a_relation : Equivalation) : Bool :=
  match the_fact_on_top a_relation with
  | some is_a_fact => @decide is_a_fact.truth is_a_fact.click
  | none => false
--| The thirteen when what the tick wrote clicks.  The five either way.
noncomputable abbrev what_the_tick_weighs (a_relation : Equivalation) : Nat :=
  (if what_is_on_top_clicks (tock a_relation) then readers_experience.bent_card else 0) + the_posts_in_the_fence

--| From zero the tick writes False and no fact.  From one it writes the truth.  Those are the two arms that cross, and the first one loses the thirteen.
theorem the_tick_is_the_two_arms_that_cross :
      (∀ (is_a_fact : FACT) (what_is_under : Equivalation), tock (Equivalation.zero_like is_a_fact what_is_under) = the_one)
    ∧ (the_one = Equivalation.one_like False the_zero the_zero)
    ∧ (∀ (it_is_said : Prop) (on_this_side on_that_side : Equivalation),
        tock (Equivalation.one_like it_is_said on_this_side on_that_side) = Equivalation.zero_like FACT.Truth the_zero)
    ∧ (∀ (is_a_fact : FACT) (what_is_under : Equivalation),
        the_fact_on_top (tock (Equivalation.zero_like is_a_fact what_is_under)) = none)
    ∧ (∀ (it_is_said : Prop) (on_this_side on_that_side : Equivalation),
        the_fact_on_top (tock (Equivalation.one_like it_is_said on_this_side on_that_side)) = some FACT.Truth)
    ∧ (∀ (is_a_fact : FACT) (what_is_under : Equivalation),
        what_is_on_top_clicks (tock (Equivalation.zero_like is_a_fact what_is_under)) = do_these_click? true false)
    ∧ (∀ (it_is_said : Prop) (on_this_side on_that_side : Equivalation),
        what_is_on_top_clicks (tock (Equivalation.one_like it_is_said on_this_side on_that_side)) = do_these_click? false true)
    ∧ (∀ (is_a_fact : FACT) (what_is_under : Equivalation),
        what_the_tick_weighs (Equivalation.zero_like is_a_fact what_is_under) = the_arm_weight true false)
    ∧ (∀ (it_is_said : Prop) (on_this_side on_that_side : Equivalation),
        what_the_tick_weighs (Equivalation.one_like it_is_said on_this_side on_that_side) = the_arm_weight false true)
    ∧ (∀ (is_a_fact : FACT) (what_is_under : Equivalation),
        what_the_tick_weighs (Equivalation.zero_like is_a_fact what_is_under) = the_posts_in_the_fence)
    ∧ (∀ (it_is_said : Prop) (on_this_side on_that_side : Equivalation),
        what_the_tick_weighs (Equivalation.one_like it_is_said on_this_side on_that_side)
          = readers_experience.bent_card + the_posts_in_the_fence) :=
  ⟨fun _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
   fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

--| What the tick from one weighs.  What the tick from zero weighs.
noncomputable abbrev the_arm_that_clicks : Int := what_the_tick_weighs the_one
noncomputable abbrev the_arm_that_does_not : Int := what_the_tick_weighs the_zero

--| Ask the polynomial at nothing: the arm that clicks.  Ask it at one: the arm that does not, owed.  Its middle is the first arm twice.  Its front is the bent card.
theorem the_polynomial_reads_back_both_arms :
      (the_residual_at 0 = the_arm_that_clicks)
    ∧ (the_residual_at 1 = - the_arm_that_does_not)
    ∧ (∀ y : Int, the_residual_at y
          = the_arm_that_clicks * ((y - 1) * (y - 1)) - the_arm_that_does_not * (y * y))
    ∧ (∀ y : Int, the_residual_at y
          = (the_arm_that_clicks - the_arm_that_does_not) * (y * y)
              - (the_arm_that_clicks + the_arm_that_clicks) * y + the_arm_that_clicks)
    ∧ (the_arm_that_clicks - the_arm_that_does_not = (readers_experience.bent_card : Int))
    ∧ (the_arm_that_clicks + the_arm_that_clicks = the_table_trace the_full_table)
    ∧ (the_arm_that_clicks * (the_arm_that_clicks - the_arm_that_does_not) = the_table_determinant the_full_table)
    ∧ (0 < the_residual_at 0 ∧ the_residual_at 1 < 0) := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · intro y
    show 13 * y * y - 36 * y + 18 = 18 * ((y - 1) * (y - 1)) - 5 * (y * y)
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
    omega
  · intro y
    show 13 * y * y - 36 * y + 18 = (18 - 5) * (y * y) - (18 + 18) * y + 18
    simp only [Int.mul_assoc]
    omega
  · decide
  · decide

--| Try any two arms.  They make this polynomial only if they are these two.
theorem no_other_two_arms_make_the_polynomial : ∀ (this_arm that_arm : Int),
    (∀ y : Int, this_arm * ((y - 1) * (y - 1)) - that_arm * (y * y) = the_residual_at y)
      ↔ (this_arm = the_arm_that_clicks ∧ that_arm = the_arm_that_does_not) := by
  intro this_arm that_arm
  constructor
  · intro they_make_it
    have at_nothing := they_make_it 0
    have at_one := they_make_it 1
    change this_arm * 1 - that_arm * 0 = 18 at at_nothing
    change this_arm * 0 - that_arm * 1 = -5 at at_one
    show this_arm = 18 ∧ that_arm = 5
    constructor
    · omega
    · omega
  · intro these_two y
    rw [these_two.1, these_two.2]
    exact (the_polynomial_reads_back_both_arms.2.2.1 y).symm

noncomputable abbrev a_compiled_argument :=
  @EXECUTED.compiled_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17
noncomputable abbrev the_digital_again :=
  @CompiledProcess.digital_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 a_compiled_argument
noncomputable abbrev the_source :=
  @CompiledProcess.source FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 a_compiled_argument
noncomputable abbrev the_opcodes :=
  @CompiledProcess.opcodes FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 a_compiled_argument
noncomputable abbrev run :=
  @CompiledProcess.execute? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 a_compiled_argument
noncomputable abbrev reads_the_same_as :=
  @EXECUTED.output? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17

--| Two cells, the one over the zero.  Run them on themselves and you get one cell with everything in it.  Run that and you get the two back.  Now compare.
theorem ARGUMENT17_the_equivalation_of_a_partition? :
      (the_digital_again = a_source_argument)
    ∧ (the_source = argument16)
    ∧ (the_opcodes = Encoding.zero FACT.Truth the_one (Encoding.boot another_symbol_for_RFL_is the_zero))
    ∧ (run the_opcodes
        = Encoding.one FACT.Truth the_one the_one (Encoding.boot another_symbol_for_RFL_is the_zero) (Encoding.boot another_symbol_for_RFL_is the_zero))
    ∧ (run (run the_opcodes) = the_opcodes)
    ∧ (∀ (possible_fact : FACT) (an_equivalation : Equivalation), run (Encoding.boot possible_fact an_equivalation) = the_opcodes)
    ∧ (reads_the_same_as the_opcodes the_opcodes)
    ∧ (¬ reads_the_same_as the_opcodes (Encoding.boot FACT.Truth the_zero))
    ∧ (¬ reads_the_same_as (run the_opcodes) (run the_opcodes)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, (fun not_so => by cases not_so.1), (fun not_so => not_so.1.2.2.1)⟩

noncomputable abbrev a_valued_argument :=
  @VALUE.mathematical_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18
noncomputable abbrev the_compiled_again :=
  @MathematicalProcess.compiled_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 a_valued_argument
noncomputable abbrev stands_for :=
  @MathematicalProcess.mapping FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 a_valued_argument
noncomputable abbrev calculate :=
  @MathematicalProcess.calculate? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 a_valued_argument
noncomputable abbrev the_monad :=
  @VALUE.monad FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18
noncomputable abbrev is_less_than :=
  @VALUE.lt? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18

--| This stands for this.  The value is a satire about a true fact.  Nothing is less than it and it is less than nothing.
theorem ARGUMENT18_this_stands_for_that :
      (the_compiled_again = a_compiled_argument)
    ∧ (∀ this : Abstraction, stands_for this = this)
    ∧ (∀ this : Abstraction, calculate this = this)
    ∧ (the_monad = Abstraction.satire_about FACT.Truth)
    ∧ (∀ that : Abstraction, ¬ is_less_than the_monad that)
    ∧ (∀ this : Abstraction, ¬ is_less_than this the_monad)
    ∧ (∀ (f g : FACT) (e e' : Encoding) (this that : Abstraction),
        is_less_than (Abstraction.compile f e this) (Abstraction.execute g e' that))
    ∧ (∀ (f g : FACT) (e e' : Encoding) (this that : Abstraction),
        ¬ is_less_than (Abstraction.execute f e this) (Abstraction.compile g e' that))
    ∧ (∀ (f g : FACT) (e e' : Encoding) (this that : Abstraction),
        is_less_than (Abstraction.execute f e this) (Abstraction.execute g e' that) ↔ this < that) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, rfl,
   (fun _ not_so => by cases not_so.1),
   (fun this => by cases this <;> exact fun not_so => by cases not_so.1),
   fun _ _ _ _ _ _ => ⟨rfl, rfl⟩,
   (fun _ _ _ _ _ _ not_so => by cases not_so.1),
   fun _ _ _ _ _ _ => ⟨fun both => both.1, fun one => ⟨one, one⟩⟩⟩

noncomputable abbrev a_magnified_argument :=
  @MAGNITUDE.adding_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19
noncomputable abbrev the_mathematics_again :=
  @AddingProcess.mideastern_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 a_magnified_argument
noncomputable abbrev plus :=
  @AddingProcess.plus FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 a_magnified_argument
noncomputable abbrev the_sum :=
  @AddingProcess.sum FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 a_magnified_argument
noncomputable abbrev add :=
  @AddingProcess.add? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 a_magnified_argument
noncomputable abbrev whelms :=
  @MAGNITUDE.whelmed? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19

--| An origin on the tree.  Add, and the same gift is in a new box.  Three boxes and it is the same box.  The box whelms the origin.  The origin whelms only itself.
theorem ARGUMENT19_the_universal_cromulence_of_addition :
      (the_mathematics_again = a_valued_argument)
    ∧ (plus = argument18)
    ∧ (the_sum = Sum.zero another_symbol_for_RFL_is.truth (Area.tree FACT.Truth))
    ∧ (add the_sum
        = Sum.add FACT.Truth (Area.tree another_symbol_for_RFL_is)
            (Area.dt another_symbol_for_RFL_is (Number.zero another_symbol_for_RFL_is) (Area.tree FACT.Truth)) the_sum)
    ∧ (add (add the_sum)
        = Sum.add FACT.Truth
            (Area.dt another_symbol_for_RFL_is (Number.zero another_symbol_for_RFL_is) (Area.tree FACT.Truth)) (Area.tree FACT.Truth) the_sum)
    ∧ (add (add (add the_sum)) = Sum.add FACT.Truth (Area.tree FACT.Truth) (Area.tree FACT.Truth) the_sum)
    ∧ (add (add (add (add the_sum))) = add (add (add the_sum)))
    ∧ (whelms the_sum the_sum)
    ∧ (whelms (add the_sum) the_sum)
    ∧ (¬ whelms the_sum (add the_sum)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, (fun not_so => not_so.1)⟩

noncomputable abbrev a_scaled_argument :=
  @SCALED.multiplying_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20
noncomputable abbrev the_adding_again :=
  @MultiplyingProcess.adding_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 a_scaled_argument
noncomputable abbrev the_total :=
  @MultiplyingProcess.total FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 a_scaled_argument
noncomputable abbrev the_product :=
  @MultiplyingProcess.product FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 a_scaled_argument
noncomputable abbrev multiply :=
  @MultiplyingProcess.multiply? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 a_scaled_argument
noncomputable abbrev is_orthogonal_to :=
  @SCALED.orthogonal? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20

--| The product is a seed.  Nothing has been multiplied.  Turn it yourself: one, then the sum injected, then one more add a turn.  The seed is orthogonal to everything.
theorem ARGUMENT20_the_high_dimensional_𝔽₁_operator :
      (the_adding_again = a_magnified_argument)
    ∧ (the_total = add the_sum)
    ∧ (the_product = Product.origin another_symbol_for_RFL_is)
    ∧ (multiply the_product
        = Product.one another_symbol_for_RFL_is.truth (Sum.zero another_symbol_for_RFL_is.truth (Area.tree another_symbol_for_RFL_is)))
    ∧ (multiply (multiply the_product)
        = Product.mul FACT.Truth (Sum.zero another_symbol_for_RFL_is.truth (Area.tree another_symbol_for_RFL_is)) the_sum (multiply the_product))
    ∧ (multiply (multiply (multiply the_product))
        = Product.mul FACT.Truth (Sum.zero another_symbol_for_RFL_is.truth (Area.tree another_symbol_for_RFL_is)) (add the_sum)
            (multiply (multiply the_product)))
    ∧ (∀ anything : Product, is_orthogonal_to the_product anything)
    ∧ (¬ is_orthogonal_to (multiply the_product) (multiply the_product))
    ∧ (is_orthogonal_to (multiply (multiply the_product)) (multiply (multiply (multiply the_product))))
    ∧ (¬ is_orthogonal_to (multiply the_product) (multiply (multiply the_product)))
    ∧ (multiply (multiply (multiply (multiply the_product))) ≠ multiply (multiply (multiply the_product))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨trivial, trivial⟩, (fun not_so => not_so.1 rfl),
   ⟨Or.inl (fun same => by cases same), Or.inl (fun same => by cases same)⟩,
   (fun not_so => not_so.1 rfl), (by intro same; cases same)⟩

noncomputable abbrev a_loaded_argument :=
  @LOAD.basic_operation FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21
noncomputable abbrev the_subroutine :=
  @BASICProcess.GOSUB FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 a_loaded_argument
noncomputable abbrev the_ten :=
  @BASICProcess.TEN FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 a_loaded_argument
noncomputable abbrev the_span :=
  @BASICProcess.span FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 a_loaded_argument
noncomputable abbrev jump :=
  @BASICProcess.jmp? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 a_loaded_argument
noncomputable abbrev is_decoded_by :=
  @LOAD.decoded? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21

--| The span is the void.  Jump and you are still in the void.  Nothing decodes the void, the void is under everything, and a false origin lands in it.
theorem ARGUMENT21_the_null_space_of_truth :
      (the_subroutine = a_scaled_argument)
    ∧ (the_ten = Area.tree another_symbol_for_RFL_is)
    ∧ (the_ten = Area.tree FACT.Truth)
    ∧ (the_span = Basis.null_space another_symbol_for_RFL_is)
    ∧ (jump the_span = the_span)
    ∧ (∀ (holds : Prop) (a_product : Product),
        jump (Basis.origin holds a_product) = Basis.basis FACT.Truth a_product the_product (Basis.null_space FACT.Truth))
    ∧ (∀ (possible_fact : FACT) (this_product that_product : Product) (the_tail : Basis),
        jump (Basis.basis possible_fact this_product that_product the_tail) = the_tail)
    ∧ (∀ anything : Basis, ¬ is_decoded_by the_span anything)
    ∧ (the_span ≤ the_span)
    ∧ (∀ (holds : Prop) (a_product : Product), the_span ≤ Basis.origin holds a_product)
    ∧ (∀ (possible_fact : FACT) (this_product that_product : Product) (the_tail : Basis),
        the_span ≤ Basis.basis possible_fact this_product that_product the_tail)
    ∧ (is_decoded_by (Basis.origin False the_product) the_span) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
   (fun anything => by cases anything <;> exact fun not_so => not_so.1),
   rfl, fun _ _ => trivial, fun _ _ _ _ => trivial,
   ⟨fun same => Eq.mp same.symm rfl, fun same => Eq.mp same.symm rfl⟩⟩

noncomputable abbrev a_galerkin_argument :=
  @OF.galerkin_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22
noncomputable abbrev the_basic_again :=
  @JordanProcess.ANSYS_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument16 argument17 argument18 argument19 argument20 argument21 a_galerkin_argument
noncomputable abbrev the_label :=
  @JordanProcess.polynomial FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument16 argument17 argument18 argument19 argument20 argument21 a_galerkin_argument
noncomputable abbrev shift :=
  @JordanProcess.scale_and_shift? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument16 argument17 argument18 argument19 argument20 argument21 a_galerkin_argument
noncomputable abbrev is_finite_against :=
  @OF.finite? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22

--| A label on the void.  Shift: the void, the void one jump on, the label underneath.  Shift again: the same.  Two factors are finite against each other whatever is in their seats.
theorem ARGUMENT22_the_label_on_the_jar :
      (the_basic_again = a_loaded_argument)
    ∧ (the_label = Polynomial.monomial another_symbol_for_RFL_is.truth the_span)
    ∧ (shift the_label = Polynomial.factor FACT.Truth the_span the_span the_label)
    ∧ (shift (shift the_label) = shift the_label)
    ∧ (∀ possible_fact : FACT, shift (Polynomial.constant possible_fact)
        = Polynomial.monomial possible_fact.truth (Basis.null_space possible_fact))
    ∧ (∀ (possible_fact : FACT) (this_basis one_jump_on : Basis) (the_tail : Polynomial),
        shift (Polynomial.factor possible_fact this_basis one_jump_on the_tail)
          = Polynomial.factor possible_fact one_jump_on (jump one_jump_on) the_tail)
    ∧ (is_finite_against the_label the_label)
    ∧ (is_finite_against the_label (shift the_label))
    ∧ (the_label ≤ the_label)
    ∧ (the_label ≤ shift the_label)
    ∧ (∀ (possible_fact : FACT) (anything : Polynomial), is_finite_against anything (Polynomial.constant possible_fact))
    ∧ (¬ is_finite_against (Polynomial.constant FACT.Truth) the_label)
    ∧ (∀ (possible_fact : FACT) (this_basis one_jump_on that_basis another_jump_on : Basis) (this_tail that_tail : Polynomial),
        is_finite_against (Polynomial.factor possible_fact this_basis one_jump_on this_tail)
                          (Polynomial.factor possible_fact that_basis another_jump_on that_tail)) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ _ => rfl,
   ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl,
   (fun _ anything => by cases anything <;> exact ⟨trivial, trivial⟩),
   (fun not_so => not_so.1),
   fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩

noncomputable abbrev an_arm_waving_argument :=
  @BULLSHIT.arm_wave_process FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23
noncomputable abbrev the_jordan_again :=
  @ArmWaveProcess.dunking_contest FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 an_arm_waving_argument
noncomputable abbrev the_guess :=
  @ArmWaveProcess.guess FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 an_arm_waving_argument
noncomputable abbrev reticulate :=
  @ArmWaveProcess.reticulate? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 an_arm_waving_argument
noncomputable abbrev interpolates :=
  @BULLSHIT.interpolate? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23

--| A guess, and nothing under it.  Reticulate: a knot on the label, the guess underneath.  Again: the same.  The guess interpolates its knot; the knot does not interpolate the guess.
theorem ARGUMENT23_the_galerkin_method :
      (the_jordan_again = a_galerkin_argument)
    ∧ (the_guess = Spline.observation another_symbol_for_RFL_is.truth)
    ∧ (reticulate the_guess = Spline.knot another_symbol_for_RFL_is.truth the_label the_guess)
    ∧ (reticulate (reticulate the_guess) = reticulate the_guess)
    ∧ (∀ (a_bug : Prop) (a_polynomial : Polynomial) (whatever_was_under : Spline),
        reticulate (Spline.knot a_bug a_polynomial whatever_was_under) = Spline.knot a_bug a_polynomial the_guess)
    ∧ (∀ (a_bug : FACT) (was_in is_out : Polynomial) (prior whatever_was_under : Spline),
        reticulate (Spline.interpolant a_bug was_in is_out prior whatever_was_under)
          = Spline.interpolant a_bug is_out the_label prior the_guess)
    ∧ (interpolates the_guess the_guess)
    ∧ (interpolates the_guess (reticulate the_guess))
    ∧ (¬ interpolates (reticulate the_guess) the_guess)
    ∧ (interpolates (reticulate the_guess) (reticulate the_guess))
    ∧ (the_guess ≤ reticulate the_guess)
    ∧ (¬ reticulate the_guess ≤ the_guess) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
   (fun not_so => not_so.1 rfl),
   ⟨Or.inl ⟨rfl, ⟨rfl, rfl⟩, rfl⟩, Or.inl ⟨rfl, ⟨rfl, rfl⟩, rfl⟩⟩,
   trivial, id⟩

noncomputable abbrev a_crusading_argument :=
  @PROPAGANDA.questions FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24
noncomputable abbrev the_arm_wave_again :=
  @CrusadeProcess.to_pwn_n00bz FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 a_crusading_argument
noncomputable abbrev the_dogma :=
  @CrusadeProcess.religious_dogma FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 a_crusading_argument
noncomputable abbrev gate_keep :=
  @CrusadeProcess.gate_keep? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 a_crusading_argument
noncomputable abbrev is_red_pilled :=
  @PROPAGANDA.red_pilled? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24

--| A speculation on the truth, the guess for its spline, a religion underneath.  Gate-keep: the dogma puts itself underneath.  Again: the same.  Red-pilled reads the lid and nothing else.
theorem ARGUMENT24_the_stationary_assumption :
      (the_arm_wave_again = an_arm_waving_argument)
    ∧ (the_dogma = Diatribe.speculation another_symbol_for_RFL_is.truth the_guess
                     (Diatribe.religion the_first_card.symbol.truth))
    ∧ (gate_keep the_dogma = Diatribe.speculation another_symbol_for_RFL_is.truth the_guess the_dogma)
    ∧ (gate_keep (gate_keep the_dogma) = gate_keep the_dogma)
    ∧ (gate_keep the_dogma ≠ the_dogma)
    ∧ (∀ a_card : Prop, gate_keep (Diatribe.religion a_card) = Diatribe.religion a_card)
    ∧ (∀ (a_card : Prop) (a_spline : Spline) (whatever_was_under : Diatribe),
        gate_keep (Diatribe.speculation a_card a_spline whatever_was_under)
          = Diatribe.speculation a_card a_spline the_dogma)
    ∧ (∀ (a_card : Prop) (a_spline : Spline) (kept whatever_was_under : Diatribe),
        gate_keep (Diatribe.rant a_card a_spline kept whatever_was_under)
          = Diatribe.rant a_card a_spline kept the_dogma)
    ∧ (is_red_pilled the_dogma)
    ∧ (¬ is_red_pilled (Diatribe.religion False))
    ∧ (∀ (a_card : Prop) (a_spline : Spline) (whatever_was_under : Diatribe),
        is_red_pilled (Diatribe.speculation a_card a_spline whatever_was_under) ↔ a_card) :=
  ⟨rfl, rfl, rfl, rfl,
   (fun not_so => by injection not_so with _ _ under; exact Diatribe.noConfusion under),
   fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
   ⟨rfl, rfl⟩,
   (fun not_so => not_so.1),
   fun _ _ _ => ⟨fun it => it.1, fun it => ⟨it, it⟩⟩⟩

noncomputable abbrev an_initiated_argument :=
  @ACOLYTE.euclid FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25
noncomputable abbrev the_axioms :=
  @InitiationProcess.axioms FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 an_initiated_argument
noncomputable abbrev the_sacred_texts :=
  @InitiationProcess.sacred_texts FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 an_initiated_argument
noncomputable abbrev initiate :=
  @InitiationProcess.initiate FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 an_initiated_argument
noncomputable abbrev passes_judgement_day :=
  @ACOLYTE.judgement_day? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25

--| Pythagoras on the truth, the dogma in hand, an inside joke underneath.  Initiate: triangles, and the lid is the nowtrino's.  Again: there is only one triangle.  Judgement day reads the lid.
theorem ARGUMENT25_the_rite_of_the_inferred_norm :
      (the_axioms = a_crusading_argument)
    ∧ (the_sacred_texts = Cult.pythagoras another_symbol_for_RFL_is.truth the_dogma
                            (Cult.inside_joke the_first_card.symbol.truth))
    ∧ (initiate the_sacred_texts
        = Cult.triangles another_symbol_for_RFL_is.truth the_dogma another_symbol_for_RFL_is
            (Cult.inside_joke the_first_card.symbol.truth) (Cult.inside_joke another_symbol_for_RFL_is.truth))
    ∧ (initiate (initiate the_sacred_texts) = initiate the_sacred_texts)
    ∧ (initiate the_sacred_texts ≠ the_sacred_texts)
    ∧ (∀ a_card : Prop, initiate (Cult.inside_joke a_card) = Cult.pythagoras a_card the_dogma the_sacred_texts)
    ∧ (∀ (a_card : Prop) (a_crusade : Diatribe) (a_witness : Cult),
        initiate (Cult.pythagoras a_card a_crusade a_witness)
          = Cult.triangles another_symbol_for_RFL_is.truth a_crusade another_symbol_for_RFL_is a_witness (Cult.inside_joke a_card))
    ∧ (∀ (a_card : Prop) (a_crusade : Diatribe) (a_fact : FACT) (before after : Cult),
        initiate (Cult.triangles a_card a_crusade a_fact before after) = Cult.triangles a_card a_crusade a_fact before after)
    ∧ (passes_judgement_day the_sacred_texts)
    ∧ (passes_judgement_day (initiate the_sacred_texts))
    ∧ (¬ passes_judgement_day (Cult.inside_joke False))
    ∧ (∀ (a_card : Prop) (a_crusade : Diatribe) (a_fact : FACT) (before after : Cult),
        passes_judgement_day (Cult.triangles a_card a_crusade a_fact before after) ↔ a_card) :=
  ⟨rfl, rfl, rfl, rfl,
   (fun not_so => Cult.noConfusion not_so),
   fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
   (fun not_so => not_so.1),
   fun _ _ _ _ _ => ⟨fun it => it.1, fun it => ⟨it, it⟩⟩⟩

noncomputable abbrev a_discovering_argument :=
  @SCIENTIFIC.discovering FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26
noncomputable abbrev the_teaching :=
  @LearningProcess.teaching FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 a_discovering_argument
noncomputable abbrev galileo :=
  @LearningProcess.galileo FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 a_discovering_argument
noncomputable abbrev the_learning_invariant :=
  @LearningProcess.invariant FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 a_discovering_argument
noncomputable abbrev touch_the_stove :=
  @LearningProcess.touch_stove? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 a_discovering_argument
noncomputable abbrev the_scientific_invariant :=
  @SCIENTIFIC.invariant FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26
noncomputable abbrev is_predictable_from :=
  @SCIENTIFIC.predictable? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26

--| Galileo is the one triangle.  A hypothesis on it; a theory on it over a repeatable.  Touch the stove: the theory puts the hypothesis underneath.  Again: the same.  Predictable reads the lid.
theorem ARGUMENT26_rational_roots_of_cyclic_processes :
      (the_teaching = an_initiated_argument)
    ∧ (galileo = initiate the_sacred_texts)
    ∧ (the_learning_invariant = Science.hypothesis another_symbol_for_RFL_is.truth galileo)
    ∧ (the_scientific_invariant
        = Science.theory another_symbol_for_RFL_is.truth galileo FACT.Truth (Science.repeatable the_first_card.symbol.truth))
    ∧ (touch_the_stove the_learning_invariant
        = Science.theory another_symbol_for_RFL_is.truth galileo another_symbol_for_RFL_is the_learning_invariant)
    ∧ (touch_the_stove (touch_the_stove the_learning_invariant) = touch_the_stove the_learning_invariant)
    ∧ (touch_the_stove the_scientific_invariant
        = Science.theory another_symbol_for_RFL_is.truth galileo FACT.Truth the_learning_invariant)
    ∧ (∀ a_card : Prop, touch_the_stove (Science.repeatable a_card) = Science.hypothesis a_card galileo)
    ∧ (∀ (a_card : Prop) (an_experiment : Cult),
        touch_the_stove (Science.hypothesis a_card an_experiment)
          = Science.theory a_card an_experiment another_symbol_for_RFL_is (Science.hypothesis a_card galileo))
    ∧ (∀ (a_card : Prop) (prior : Cult) (a_fact : FACT) (whatever_was_under : Science),
        touch_the_stove (Science.theory a_card prior a_fact whatever_was_under)
          = Science.theory a_card prior a_fact the_learning_invariant)
    ∧ (∀ anything : Science, is_predictable_from anything the_scientific_invariant)
    ∧ (∀ anything : Science, ¬ is_predictable_from anything (Science.repeatable False))
    ∧ (∀ (anything : Science) (a_card : Prop) (prior : Cult) (a_fact : FACT) (whatever_was_under : Science),
        is_predictable_from anything (Science.theory a_card prior a_fact whatever_was_under) ↔ a_card) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
   fun _ => ⟨rfl, rfl⟩,
   fun _ not_so => not_so.1,
   fun _ _ _ _ _ => ⟨fun it => it.1, fun it => ⟨it, it⟩⟩⟩

noncomputable abbrev a_truthful_argument :=
  @TRUTH.becomes FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27
noncomputable abbrev the_higher_order_terms :=
  @ScientificProcess.shows_me_higher_order_terms FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 a_truthful_argument
noncomputable abbrev the_knowledge :=
  @ScientificProcess.knowledge FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 a_truthful_argument
noncomputable abbrev learn :=
  @ScientificProcess.learn? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 a_truthful_argument
noncomputable abbrev matters_in_the_long_run :=
  @TRUTH.does_it_matter_in_the_long_run? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27

--| A ledger on the truth, the ledger's fact, Jar Jar underneath.  Learn: the ledger puts itself underneath.  Again: the same.  The ledger is under what it learns and not back.
theorem ARGUMENT27_polynomial_construction :
      (the_higher_order_terms = a_discovering_argument)
    ∧ (the_knowledge = Knowledge.ledger another_symbol_for_RFL_is.truth FACT.Truth (Knowledge.jarjar the_first_card.symbol.truth))
    ∧ (learn the_knowledge = Knowledge.ledger another_symbol_for_RFL_is.truth FACT.Truth the_knowledge)
    ∧ (learn (learn the_knowledge) = learn the_knowledge)
    ∧ (learn the_knowledge ≠ the_knowledge)
    ∧ (∀ a_card : Prop, learn (Knowledge.jarjar a_card) = Knowledge.ledger a_card another_symbol_for_RFL_is the_knowledge)
    ∧ (∀ (a_card : Prop) (a_fact : FACT) (whatever_was_under : Knowledge),
        learn (Knowledge.ledger a_card a_fact whatever_was_under) = Knowledge.ledger a_card a_fact the_knowledge)
    ∧ (the_knowledge ≤ the_knowledge)
    ∧ (the_knowledge ≤ learn the_knowledge)
    ∧ (¬ learn the_knowledge ≤ the_knowledge)
    ∧ (matters_in_the_long_run the_knowledge the_knowledge)
    ∧ (matters_in_the_long_run (learn the_knowledge) the_knowledge)
    ∧ (¬ matters_in_the_long_run the_knowledge (learn the_knowledge))
    ∧ (∀ a_card : Prop, matters_in_the_long_run (Knowledge.jarjar a_card) (Knowledge.jarjar a_card)) :=
  ⟨rfl, rfl, rfl, rfl,
   (fun not_so => by injection not_so with _ _ under; exact Knowledge.noConfusion under),
   fun _ => rfl, fun _ _ _ => rfl,
   (by show Knowledge.le _ _; unfold Knowledge.le; exact Or.inl ⟨rfl, rfl, by unfold Knowledge.le; rfl⟩),
   (by show Knowledge.le _ _; unfold Knowledge.le; exact Or.inl ⟨rfl, rfl, by unfold Knowledge.le; trivial⟩),
   (by show ¬ Knowledge.le _ _; unfold Knowledge.le; intro not_so
       rcases not_so with ⟨_, _, not_so⟩ | not_so <;> (unfold Knowledge.le at not_so; exact not_so)),
   ⟨fun _ => by show Knowledge.le _ _; unfold Knowledge.le; exact Or.inl ⟨rfl, rfl, by unfold Knowledge.le; rfl⟩,
    fun _ => by show Knowledge.le _ _; unfold Knowledge.le; exact Or.inl ⟨rfl, rfl, by unfold Knowledge.le; rfl⟩⟩,
   ⟨fun not_so => by unfold Knowledge.le at not_so
                     rcases not_so with ⟨_, _, not_so⟩ | not_so <;> (unfold Knowledge.le at not_so; exact not_so.elim),
    fun not_so => by unfold Knowledge.le at not_so
                     rcases not_so with ⟨_, _, not_so⟩ | not_so <;> (unfold Knowledge.le at not_so; exact not_so.elim)⟩,
   (fun not_so => by
      have under : Knowledge.le the_knowledge (learn the_knowledge) := by
        unfold Knowledge.le; exact Or.inl ⟨rfl, rfl, by unfold Knowledge.le; trivial⟩
      have back := not_so.1 under
      unfold Knowledge.le at back
      rcases back with ⟨_, _, back⟩ | back <;> (unfold Knowledge.le at back; exact back)),
   fun _ => ⟨fun it => by unfold Knowledge.le at it ⊢; exact it, fun it => by unfold Knowledge.le at it ⊢; exact it⟩⟩

noncomputable abbrev a_witnessed_argument :=
  @WITNESSED.we_saw FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28
noncomputable abbrev the_experience :=
  @ReligiousProcess.we_experience FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 a_witnessed_argument
noncomputable abbrev the_literature :=
  @ReligiousProcess.in_the_literature FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 a_witnessed_argument
noncomputable abbrev pray :=
  @ReligiousProcess.pray? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 a_witnessed_argument
noncomputable abbrev the_experiment :=
  @WITNESSED.the_experiment FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28
noncomputable abbrev mean_the_same :=
  @WITNESSED.these_words_mean_the_same? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28

--| A proof on the truth.  Pray: we understand the knowledge, the truth, the proof underneath.  Again: the same.  The proof is under the understanding and not back; the two words mean the same only one way.
theorem ARGUMENT28_lipschitz_continuity :
      (the_experience = a_truthful_argument)
    ∧ (the_literature = Gospel.the_proof another_symbol_for_RFL_is.truth)
    ∧ (the_experiment = pray the_literature)
    ∧ (pray the_literature = Gospel.we_understand_that the_knowledge another_symbol_for_RFL_is.truth the_literature)
    ∧ (pray (pray the_literature) = pray the_literature)
    ∧ (pray the_literature ≠ the_literature)
    ∧ (∀ a_card : Prop, pray (Gospel.the_proof a_card) = Gospel.we_understand_that the_knowledge a_card the_literature)
    ∧ (∀ (some_knowledge : Knowledge) (a_card : Prop) (whatever_was_under : Gospel),
        pray (Gospel.we_understand_that some_knowledge a_card whatever_was_under)
          = Gospel.we_understand_that the_knowledge a_card whatever_was_under)
    ∧ (the_literature ≤ the_literature)
    ∧ (the_literature ≤ the_experiment)
    ∧ (¬ the_experiment ≤ the_literature)
    ∧ (mean_the_same the_literature the_literature)
    ∧ (mean_the_same the_experiment the_literature)
    ∧ (¬ mean_the_same the_literature the_experiment) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   (fun not_so => Gospel.noConfusion not_so),
   fun _ => rfl, fun _ _ _ => rfl,
   (by show Gospel.le (Gospel.the_proof _) (Gospel.the_proof _); unfold Gospel.le; exact rfl),
   (by show Gospel.le (Gospel.the_proof _) (Gospel.we_understand_that _ _ _); unfold Gospel.le; exact rfl),
   (by show ¬ Gospel.le (Gospel.we_understand_that _ _ _) (Gospel.the_proof _); unfold Gospel.le; exact fun not_so => not_so rfl),
   ⟨fun _ => by show Gospel.le (Gospel.the_proof _) (Gospel.the_proof _); unfold Gospel.le; exact rfl,
    fun _ => by show Gospel.le (Gospel.the_proof _) (Gospel.the_proof _); unfold Gospel.le; exact rfl⟩,
   ⟨fun not_so => by
      change Gospel.le (Gospel.we_understand_that _ _ _) (Gospel.the_proof _) at not_so; unfold Gospel.le at not_so; exact (not_so rfl).elim,
    fun not_so => by
      change Gospel.le (Gospel.we_understand_that _ _ _) (Gospel.the_proof _) at not_so; unfold Gospel.le at not_so; exact (not_so rfl).elim⟩,
   (fun not_so => by
      have under : the_literature ≤ the_experiment := by
        show Gospel.le (Gospel.the_proof _) (Gospel.we_understand_that _ _ _); unfold Gospel.le; exact rfl
      have back := not_so.1 under
      change Gospel.le (Gospel.we_understand_that _ _ _) (Gospel.the_proof _) at back; unfold Gospel.le at back
      exact back rfl)⟩

noncomputable abbrev a_real_argument :=
  @REAL.by_His_noodly_appendage FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29
noncomputable abbrev the_frame_of_reference :=
  @UniverseTensor.frame_of_reference FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 a_real_argument
noncomputable abbrev in_reality :=
  @UniverseTensor.in_reality FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 a_real_argument
noncomputable abbrev observe :=
  @UniverseTensor.observe? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 a_real_argument
noncomputable abbrev the_nagging_doubt :=
  @REAL.nagging_doubt FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29
noncomputable abbrev is_metaphysical :=
  @REAL.metaphysical? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29

--| Logically, the truth.  Observe: but the literature, the truth, and reality underneath.  Observe anything twice and it is observed once.  Reality is under the doubt and not back.
theorem ARGUMENT29_hilbert_spaces_are_a_circular_logic :
      (the_frame_of_reference = a_witnessed_argument)
    ∧ (in_reality = Truth.logically another_symbol_for_RFL_is.truth)
    ∧ (the_nagging_doubt = observe in_reality)
    ∧ (observe in_reality = Truth.but the_literature another_symbol_for_RFL_is.truth in_reality)
    ∧ (observe (observe in_reality) = observe in_reality)
    ∧ (observe in_reality ≠ in_reality)
    ∧ (∀ a_card : Prop, observe (Truth.logically a_card) = Truth.but the_literature a_card in_reality)
    ∧ (∀ (a_gospel : Gospel) (a_card : Prop) (whatever_was_under : Truth),
        observe (Truth.but a_gospel a_card whatever_was_under) = Truth.but a_gospel a_card in_reality)
    ∧ (∀ any_truth : Truth, observe (observe any_truth) = observe any_truth)
    ∧ (Truth.le in_reality in_reality)
    ∧ (Truth.le in_reality the_nagging_doubt)
    ∧ (¬ Truth.le the_nagging_doubt in_reality)
    ∧ (is_metaphysical in_reality in_reality)
    ∧ (is_metaphysical the_nagging_doubt in_reality)
    ∧ (¬ is_metaphysical in_reality the_nagging_doubt) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   (fun not_so => Truth.noConfusion not_so),
   fun _ => rfl, fun _ _ _ => rfl,
   (fun any_truth => by cases any_truth <;> rfl),
   (by show Truth.le (Truth.logically _) (Truth.logically _); unfold Truth.le; exact rfl),
   (by show Truth.le (Truth.logically _) (Truth.but _ _ _); unfold Truth.le; exact rfl),
   (by show ¬ Truth.le (Truth.but _ _ _) (Truth.logically _); unfold Truth.le; exact fun not_so => not_so rfl),
   ⟨fun _ => by show Truth.le (Truth.logically _) (Truth.logically _); unfold Truth.le; exact rfl,
    fun _ => by show Truth.le (Truth.logically _) (Truth.logically _); unfold Truth.le; exact rfl⟩,
   ⟨fun not_so => by
      change Truth.le (Truth.but _ _ _) (Truth.logically _) at not_so; unfold Truth.le at not_so; exact (not_so rfl).elim,
    fun not_so => by
      change Truth.le (Truth.but _ _ _) (Truth.logically _) at not_so; unfold Truth.le at not_so; exact (not_so rfl).elim⟩,
   (fun not_so => by
      have under : Truth.le in_reality the_nagging_doubt := by
        show Truth.le (Truth.logically _) (Truth.but _ _ _); unfold Truth.le; exact rfl
      have back := not_so.1 under
      change Truth.le (Truth.but _ _ _) (Truth.logically _) at back; unfold Truth.le at back
      exact back rfl)⟩

noncomputable abbrev a_local_argument :=
  @LOCAL.the_continuum FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30
noncomputable abbrev the_aether :=
  @BigRedDogProcess.the_æther FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 a_local_argument
noncomputable abbrev Du :=
  @BigRedDogProcess.Du FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 a_local_argument
noncomputable abbrev transmute :=
  @BigRedDogProcess.transmute FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 a_local_argument
noncomputable abbrev the_ball :=
  @LOCAL.the_ball FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30
noncomputable abbrev experience :=
  @LOCAL.experience FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30
noncomputable abbrev the_newton := Variation.the_newton the_experiment FACT.Truth.truth

--| The ball is the doubt back under reality, and it does not hold.  Du is a Gateaux on the experiment, the ball for its direction, the Newton underneath.  Transmute: a Fréchet.  Again: a Gateaux.  Nothing is where it was.
theorem ARGUMENT30_going_the_distance :
      (the_aether = a_real_argument)
    ∧ (the_ball = is_metaphysical in_reality the_nagging_doubt)
    ∧ (¬ the_ball)
    ∧ (Du = Variation.the_gateaux the_experiment the_first_card.symbol.truth the_ball the_newton)
    ∧ (transmute Du = Variation.the_frechet the_experiment the_first_card.symbol.truth the_ball
                        (the_first_card.symbol.truth ∧ ¬ the_ball) the_newton Du)
    ∧ (transmute (transmute Du)
        = Variation.the_gateaux the_experiment (another_symbol_for_RFL_is.truth ∧ the_first_card.symbol.truth)
            (the_ball = (the_first_card.symbol.truth ∧ ¬ the_ball)) the_newton)
    ∧ (transmute (transmute Du) ≠ transmute Du)
    ∧ (transmute the_newton = Variation.the_gateaux the_experiment another_symbol_for_RFL_is.truth FACT.Truth.truth Du)
    ∧ (∀ (a_gospel : Gospel) (a_card : Prop),
        transmute (Variation.the_newton a_gospel a_card) = Variation.the_gateaux a_gospel another_symbol_for_RFL_is.truth a_card Du)
    ∧ (∀ (a_gospel : Gospel) (from_a to_b : Prop) (a_path : Variation),
        transmute (Variation.the_gateaux a_gospel from_a to_b a_path)
          = Variation.the_frechet a_gospel from_a to_b (from_a ∧ ¬ to_b) a_path Du)
    ∧ (∀ (a_variation : Variation), transmute a_variation ≠ a_variation)
    ∧ (experience the_newton the_newton)
    ∧ (experience Du the_newton)
    ∧ (¬ experience the_newton Du) := by
  have no_ball : ¬ the_ball := fun both_seats => by
    have under : Truth.le in_reality the_nagging_doubt := by
      show Truth.le (Truth.logically _) (Truth.but _ _ _); unfold Truth.le; exact rfl
    have back := both_seats.1 under
    change Truth.le (Truth.but _ _ _) (Truth.logically _) at back; unfold Truth.le at back
    exact back rfl
  have newton_under_itself : the_newton ≤ the_newton := by
    show Variation.le (Variation.the_newton _ _) (Variation.the_newton _ _); unfold Variation.le
    refine ⟨?_, rfl⟩
    show Gospel.le (Gospel.we_understand_that _ _ _) (Gospel.we_understand_that _ _ _); unfold Gospel.le
    left; refine ⟨?_, rfl, ?_⟩
    · show Knowledge.le (Knowledge.ledger _ _ _) (Knowledge.ledger _ _ _); unfold Knowledge.le
      left; exact ⟨rfl, rfl, by unfold Knowledge.le; rfl⟩
    · show Gospel.le (Gospel.the_proof _) (Gospel.the_proof _); unfold Gospel.le; exact rfl
  have Du_under_newton : Du ≤ the_newton := by
    show Variation.le (Variation.the_gateaux _ _ _ _) (Variation.the_newton _ _); unfold Variation.le
    exact fun the_ball_holds => no_ball (the_ball_holds.mpr (by trivial))
  have newton_not_under_Du : ¬ the_newton ≤ Du := by
    show ¬ Variation.le (Variation.the_newton _ _) (Variation.the_gateaux _ _ _ _); unfold Variation.le
    exact fun not_so => no_ball (not_so.2.mp (by trivial))
  exact ⟨rfl, rfl, no_ball, rfl, rfl, rfl,
    (fun not_so => Variation.noConfusion not_so),
    rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
    (fun a_variation => by cases a_variation <;> exact fun not_so => nomatch not_so),
    ⟨newton_under_itself, newton_under_itself⟩,
    ⟨Du_under_newton, Du_under_newton⟩,
    (fun not_so => newton_not_under_Du not_so.1)⟩

noncomputable abbrev a_universal_argument :=
  @UNIVERSAL.the_train_of_thought FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31
noncomputable abbrev the_local_schedule :=
  @CalculusProcess.the_local_schedule FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 a_universal_argument
noncomputable abbrev the_quarter_in_the_fare :=
  @CalculusProcess.the_quarter FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 a_universal_argument
noncomputable abbrev uptown_or_downtown :=
  @CalculusProcess.uptown_or_downtown FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 a_universal_argument
noncomputable abbrev the_train_in :=
  @CalculusProcess.the_train_in FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 a_universal_argument
noncomputable abbrev the_direction_to_the_destination :=
  @CalculusProcess.the_direction_to_the_destination FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 a_universal_argument
noncomputable abbrev the_stop_after :=
  @CalculusProcess.the_stop_after FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 a_universal_argument
noncomputable abbrev once_around :=
  @UNIVERSAL.once_around FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31
noncomputable abbrev twice_around :=
  @UNIVERSAL.twice_around FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31
noncomputable abbrev lake_build :=
  @UNIVERSAL.lake_build FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31

--| Once around: a white hole on the ledger, Einstein underneath.  The stop after is twice around: a geodesic, pointed at the destination.  The stop after that: the geodesic looks back at itself.  Then it stays.  A false fact falls in the black hole.  The build is the ledger twice.
theorem ARGUMENT31_the_first_time_variation :
      (the_local_schedule = a_local_argument)
    ∧ (the_quarter_in_the_fare = argument30)
    ∧ (uptown_or_downtown = FACT.Truth)
    ∧ (the_train_in = the_slot_for_the_upness)
    ∧ (the_direction_to_the_destination
        = SpaceTimePath.blackhole the_first_card.symbol.truth the_slot_for_the_upness
            (SpaceTimePath.whitehole FACT.Truth FACT (SpaceTimePath.einstein another_symbol_for_RFL_is)))
    ∧ (once_around = SpaceTimePath.whitehole FACT.Truth FACT (SpaceTimePath.einstein another_symbol_for_RFL_is))
    ∧ (twice_around = the_stop_after once_around)
    ∧ (twice_around
        = SpaceTimePath.geodesic another_symbol_for_RFL_is FACT another_symbol_for_RFL_is.truth (ULift.{1} FACT)
            (SpaceTimePath.einstein another_symbol_for_RFL_is) the_direction_to_the_destination)
    ∧ (the_stop_after twice_around
        = SpaceTimePath.geodesic another_symbol_for_RFL_is FACT another_symbol_for_RFL_is.truth (ULift.{1} FACT)
            (SpaceTimePath.whitehole another_symbol_for_RFL_is (ULift.{0} FACT) (SpaceTimePath.einstein another_symbol_for_RFL_is)) (SpaceTimePath.einstein another_symbol_for_RFL_is))
    ∧ (the_stop_after (the_stop_after twice_around) = the_stop_after twice_around)
    ∧ (twice_around ≠ once_around)
    ∧ (the_stop_after twice_around ≠ twice_around)
    ∧ (∀ a_fact : FACT, the_stop_after (SpaceTimePath.einstein a_fact) = SpaceTimePath.whitehole a_fact FACT (SpaceTimePath.einstein a_fact))
    ∧ (∀ (a_card : Prop) (a_train : Type 1) (a_path : SpaceTimePath),
        the_stop_after (SpaceTimePath.blackhole a_card a_train a_path) = SpaceTimePath.blackhole a_card a_train a_path)
    ∧ (∀ (a_box : Type) (a_path : SpaceTimePath),
        the_stop_after (SpaceTimePath.whitehole { truth := False, click := isFalse id } a_box a_path)
          = SpaceTimePath.blackhole False (ULift.{1} a_box) the_direction_to_the_destination)
    ∧ (∀ this that : SpaceTimePath, lake_build this that) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   (fun not_so => SpaceTimePath.noConfusion not_so),
   (fun not_so => by injection not_so with _ _ _ _ a_path; exact SpaceTimePath.noConfusion a_path),
   fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
   fun _ _ => ⟨rfl, rfl⟩⟩

noncomputable abbrev a_logical_argument :=
  @LOGICAL.feelings FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32
noncomputable abbrev the_bullshit_meter :=
  @HeartbeatProcess.bullshit_meter FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 a_logical_argument
noncomputable abbrev after_some_time :=
  @HeartbeatProcess.after_some_time FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 a_logical_argument
noncomputable abbrev according_to_newton :=
  @HeartbeatProcess.according_to_newton FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 a_logical_argument
noncomputable abbrev the_readout :=
  @HeartbeatProcess.readout FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 a_logical_argument
noncomputable abbrev weave :=
  @HeartbeatProcess.weave? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 a_logical_argument
noncomputable abbrev microsoft_basic :=
  @LOGICAL.microsoft_basic FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32
noncomputable abbrev is_logical :=
  @LOGICAL.logical? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32
noncomputable abbrev the_main_line := YarnTheory.stokes FACT.Truth once_around another_symbol_for_RFL_is.truth

--| The meter is the train of thought; after some time is twice around.  Newton's yarn: fibers on the first card, once and twice around, the build between, the main line underneath.  Weave: twice around in both seats.  Again: the truth in both.  Then it stays.  The main line is logical with the yarn and not back.
theorem ARGUMENT32_the_bullshit_meter :
      (the_bullshit_meter = a_universal_argument)
    ∧ (after_some_time = twice_around)
    ∧ (the_readout = argument31)
    ∧ (microsoft_basic = Calibration.EKG.executed)
    ∧ (according_to_newton
        = YarnTheory.fibers the_first_card.symbol once_around twice_around another_symbol_for_RFL_is.truth
            (lake_build once_around twice_around) the_main_line)
    ∧ (weave according_to_newton
        = YarnTheory.fibers the_first_card.symbol twice_around twice_around
            (lake_build once_around twice_around) the_first_card.symbol.truth the_main_line)
    ∧ (weave (weave according_to_newton)
        = YarnTheory.fibers the_first_card.symbol twice_around twice_around
            the_first_card.symbol.truth the_first_card.symbol.truth the_main_line)
    ∧ (weave (weave (weave according_to_newton)) = weave (weave according_to_newton))
    ∧ (weave according_to_newton ≠ according_to_newton)
    ∧ (weave the_main_line
        = YarnTheory.fibers FACT.Truth once_around twice_around another_symbol_for_RFL_is.truth FACT.Truth.truth according_to_newton)
    ∧ (∀ (a_path : SpaceTimePath) (a_card : Prop),
        weave (YarnTheory.stokes FACT.Truth a_path a_card)
          = YarnTheory.fibers FACT.Truth a_path twice_around a_card FACT.Truth.truth according_to_newton)
    ∧ (∀ (now later : SpaceTimePath) (here there : Prop) (whatever_was_under : YarnTheory),
        weave (YarnTheory.fibers { truth := False, click := isFalse id } now later here there whatever_was_under)
          = YarnTheory.fabric { truth := False, click := isFalse id } another_symbol_for_RFL_is now later twice_around here there
              (¬ False) whatever_was_under according_to_newton)
    ∧ (∀ this that : YarnTheory, is_logical this that ↔ (this ≤ that ∧ this ≤ that))
    ∧ (is_logical the_main_line the_main_line)
    ∧ (is_logical the_main_line according_to_newton)
    ∧ (¬ is_logical according_to_newton the_main_line) := by
  have once_under_itself : once_around ≤ once_around := by
    show SpaceTimePath.le (SpaceTimePath.whitehole _ _ _) (SpaceTimePath.whitehole _ _ _); unfold SpaceTimePath.le
    left; exact ⟨rfl, by unfold SpaceTimePath.le; exact rfl⟩
  have main_line_under_itself : the_main_line ≤ the_main_line := by
    show YarnTheory.le (YarnTheory.stokes _ _ _) (YarnTheory.stokes _ _ _); unfold YarnTheory.le
    exact ⟨rfl, once_under_itself, rfl⟩
  have main_line_under_the_yarn : the_main_line ≤ according_to_newton := by
    show YarnTheory.le (YarnTheory.stokes _ _ _) (YarnTheory.fibers _ _ _ _ _ _); unfold YarnTheory.le
    exact ⟨rfl, Or.inl once_under_itself, Or.inl rfl⟩
  have the_yarn_not_under_the_main_line : ¬ according_to_newton ≤ the_main_line := by
    show ¬ YarnTheory.le (YarnTheory.fibers _ _ _ _ _ _) (YarnTheory.stokes _ _ _); unfold YarnTheory.le
    exact fun not_so => not_so.elim (fun it => it rfl) (fun both => both.1 rfl)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (fun not_so => by injection not_so with _ a_path; exact SpaceTimePath.noConfusion a_path),
    rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ => Iff.rfl,
    ⟨main_line_under_itself, main_line_under_itself⟩,
    ⟨main_line_under_the_yarn, main_line_under_the_yarn⟩,
    (fun not_so => the_yarn_not_under_the_main_line not_so.1)⟩

noncomputable abbrev a_halted_argument :=
  @HALTED.scientific_paper FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33
noncomputable abbrev the_stamina :=
  @ElaborationProcess.stamina FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 a_halted_argument
noncomputable abbrev trilinos :=
  @ElaborationProcess.trilinos FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 a_halted_argument
noncomputable abbrev the_numerical_analysis :=
  @ElaborationProcess.numerical_analysis FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 a_halted_argument
noncomputable abbrev teraFLOPs :=
  @ElaborationProcess.teraFLOPs FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 a_halted_argument
noncomputable abbrev has_halted :=
  @HALTED.halted? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33

--| The stamina is the feelings; Trilinos is the EKG that executed.  The analysis: transform the truth by whether the yarn is logical with its weave, an Area lifted, a load of the truth underneath.  One turn: a boolean, the truth written in.  Halted reads the first card of the program and nothing else.
theorem ARGUMENT33_the_convergence_criteria :
      (the_stamina = a_logical_argument)
    ∧ (trilinos = microsoft_basic)
    ∧ (trilinos = Calibration.EKG.executed)
    ∧ (the_numerical_analysis
        = ComputerProgram.transform another_symbol_for_RFL_is.truth (is_logical according_to_newton (weave according_to_newton))
            Area (ULift.{1} Area) (ComputerProgram.load FACT.Truth.truth Prop))
    ∧ (teraFLOPs the_numerical_analysis
        = ComputerProgram.boolean another_symbol_for_RFL_is.truth (is_logical according_to_newton (weave according_to_newton)) another_symbol_for_RFL_is.truth
            Area (ULift.{1} Area) (ULift.{1} (ULift.{1} Area)) (ComputerProgram.load FACT.Truth.truth Prop))
    ∧ (teraFLOPs the_numerical_analysis ≠ the_numerical_analysis)
    ∧ (∀ (a_card : Prop) (a_type : Type),
        teraFLOPs (ComputerProgram.load a_card a_type)
          = ComputerProgram.transform a_card (¬ a_card) a_type (ULift.{1} FACT) (ComputerProgram.load a_card a_type))
    ∧ (∀ (detect value : Prop) (recursively : Type) (apply_operator : Type 1) (a_program : ComputerProgram),
        teraFLOPs (ComputerProgram.transform detect value recursively apply_operator a_program)
          = ComputerProgram.boolean detect value another_symbol_for_RFL_is.truth recursively apply_operator (ULift.{1} apply_operator) a_program)
    ∧ (∀ (anything : ComputerProgram) (a_card : Prop) (a_type : Type),
        has_halted anything (ComputerProgram.load a_card a_type) ↔ a_card)
    ∧ (∀ (anything : ComputerProgram) (a_card value : Prop) (recursively : Type) (apply_operator : Type 1) (a_program : ComputerProgram),
        has_halted anything (ComputerProgram.transform a_card value recursively apply_operator a_program) ↔ a_card)
    ∧ (∀ (anything : ComputerProgram) (a_card value bent : Prop) (recursively : Type) (left right : Type 1) (a_program : ComputerProgram),
        has_halted anything (ComputerProgram.boolean a_card value bent recursively left right a_program) ↔ a_card)
    ∧ (has_halted the_numerical_analysis the_numerical_analysis)
    ∧ (has_halted the_numerical_analysis (teraFLOPs the_numerical_analysis))
    ∧ (¬ has_halted the_numerical_analysis (ComputerProgram.load False Prop)) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   (fun not_so => ComputerProgram.noConfusion not_so),
   fun _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ => Iff.rfl,
   rfl, rfl, id⟩

noncomputable abbrev a_bounded_argument :=
  @MEASURED.a_distance FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34
noncomputable abbrev the_description :=
  @LeanProcess.description FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 a_bounded_argument
noncomputable abbrev the_measurement_of :=
  @LeanProcess.the_measurement_of FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 a_bounded_argument
noncomputable abbrev in_heartbeats :=
  @LeanProcess.in_heartbeats FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 a_bounded_argument
noncomputable abbrev saved_as_y :=
  @LeanProcess.saved_as_y FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 a_bounded_argument
noncomputable abbrev superconverge :=
  @LeanProcess.superconverge? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 a_bounded_argument
noncomputable abbrev is_bounded :=
  @MEASURED.bounded? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34

--| The description is the paper; the measurement is a zero on the first card; the heartbeats start at the origin, on the ledger, with nothing counted.  Superconverge: a distance.  Again: a speed.  Then it stays.  The origin is bounded by anything; a speed by nothing before it.
theorem ARGUMENT34_up_and_to_the_right :
      (the_description = a_halted_argument)
    ∧ (the_measurement_of = Number.zero the_first_card.symbol)
    ∧ (in_heartbeats = Measurement.origin FACT.Truth (Number.zero another_symbol_for_RFL_is) FACT)
    ∧ (saved_as_y = FACT)
    ∧ (superconverge in_heartbeats
        = Measurement.distance_to FACT.Truth (Number.zero another_symbol_for_RFL_is) the_measurement_of FACT (ULift.{1} FACT) in_heartbeats)
    ∧ (superconverge (superconverge in_heartbeats)
        = Measurement.speed FACT.Truth (Number.zero another_symbol_for_RFL_is) the_measurement_of the_measurement_of FACT (ULift.{1} FACT) FACT
            in_heartbeats in_heartbeats)
    ∧ (superconverge (superconverge (superconverge in_heartbeats)) = superconverge (superconverge in_heartbeats))
    ∧ (superconverge in_heartbeats ≠ in_heartbeats)
    ∧ (superconverge (superconverge in_heartbeats) ≠ superconverge in_heartbeats)
    ∧ (∀ (a_fact : FACT) (a_count : Number) (a_type : Type),
        superconverge (Measurement.origin a_fact a_count a_type)
          = Measurement.distance_to a_fact a_count the_measurement_of FACT (ULift.{1} FACT) in_heartbeats)
    ∧ (∀ this that : Measurement, is_bounded this that ↔ (this ≤ that ∧ this ≤ that ∧ this ≤ that))
    ∧ (∀ anything : Measurement, is_bounded in_heartbeats anything ↔ (in_heartbeats ≤ anything))
    ∧ (is_bounded in_heartbeats (superconverge in_heartbeats))
    ∧ (is_bounded (superconverge in_heartbeats) in_heartbeats)
    ∧ (is_bounded (superconverge in_heartbeats) (superconverge (superconverge in_heartbeats)))
    ∧ (¬ is_bounded (superconverge (superconverge in_heartbeats)) in_heartbeats)
    ∧ (¬ is_bounded (superconverge (superconverge in_heartbeats)) (superconverge in_heartbeats)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   (fun not_so => Measurement.noConfusion not_so),
   (fun not_so => Measurement.noConfusion not_so),
   fun _ _ _ => rfl,
   fun _ _ => Iff.rfl,
   fun _ => ⟨fun it => it.1, fun it => ⟨it, it, it⟩⟩,
   ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩,
   fun not_so => not_so.1, fun not_so => not_so.1⟩

noncomputable abbrev a_truth_about_the_world :=
  @COMPILED.a_truth_about_the_world FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35
noncomputable abbrev too_good_to_be_true :=
  @CompilerOutput.too_good_to_be_true FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 a_truth_about_the_world
noncomputable abbrev the_jibberish :=
  @CompilerOutput.of_jibberish FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 a_truth_about_the_world
noncomputable abbrev emit :=
  @CompilerOutput.emit? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 a_truth_about_the_world
noncomputable abbrev a_demonstration_of_a_constant :=
  @COMPILED.a_demonstration_of_a_constant FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35
noncomputable abbrev found_a_bug :=
  @COMPILED.found_a_bug? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35
noncomputable abbrev the_tape_in_the_jar :=
  ThePreprint.methodology FACT.Truth another_symbol_for_RFL_is FACT (ULift.{1} FACT) (ThePreprint.introduction the_first_card.symbol FACT)

--| Methodology on the ledger, the nowtrino's fact, an introduction on the first card underneath.  Emit: results, the truth written in.  Again: an introduction on the ledger.  Again: methodology with the whole tape underneath.  The dragon eats its tail.
theorem ARGUMENT35_the_dragon_eats_its_tail :
      (too_good_to_be_true = a_bounded_argument)
    ∧ (the_jibberish = the_tape_in_the_jar)
    ∧ (a_demonstration_of_a_constant = emit the_jibberish)
    ∧ (emit the_jibberish
        = ThePreprint.results FACT.Truth another_symbol_for_RFL_is another_symbol_for_RFL_is.truth FACT (ULift.{1} FACT) (ULift.{1} (ULift.{1} FACT))
            (ThePreprint.introduction the_first_card.symbol FACT))
    ∧ (emit (emit the_jibberish) = ThePreprint.introduction FACT.Truth FACT)
    ∧ (emit (emit (emit the_jibberish)) = ThePreprint.methodology FACT.Truth another_symbol_for_RFL_is FACT (ULift.{1} FACT) the_jibberish)
    ∧ (emit (emit (emit the_jibberish)) ≠ the_jibberish)
    ∧ (∀ (an_abstract : FACT) (a_literature_review : Type),
        emit (ThePreprint.introduction an_abstract a_literature_review)
          = ThePreprint.methodology an_abstract another_symbol_for_RFL_is a_literature_review (ULift.{1} a_literature_review) the_jibberish)
    ∧ (∀ (write sample : FACT) (in_lean : Type) (in_meta_lean : Type 1) (a_notebook : ThePreprint),
        emit (ThePreprint.methodology write sample in_lean in_meta_lean a_notebook)
          = ThePreprint.results write sample another_symbol_for_RFL_is.truth in_lean in_meta_lean (ULift.{1} in_meta_lean) a_notebook)
    ∧ (∀ this that : ThePreprint, found_a_bug this that ↔ (this ≤ that ∧ this ≤ that))
    ∧ (found_a_bug the_jibberish the_jibberish)
    ∧ (found_a_bug the_jibberish (emit the_jibberish))
    ∧ (¬ found_a_bug (emit the_jibberish) the_jibberish)
    ∧ (∀ anything : ThePreprint, found_a_bug (emit (emit the_jibberish)) anything)
    ∧ (¬ found_a_bug the_jibberish (emit (emit the_jibberish))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   (fun not_so => by injection not_so with _ _ _ _ under; exact ThePreprint.noConfusion under),
   fun _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun _ _ => Iff.rfl,
   ⟨rfl, rfl⟩, ⟨trivial, trivial⟩, fun not_so => not_so.1, fun _ => ⟨trivial, trivial⟩, fun not_so => not_so.1⟩

noncomputable abbrev you_the_reader :=
  @A_TRUTH_ABOUT.you_the_reader FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument36
noncomputable abbrev in_a_giant_book :=
  @AtreyuProcess.in_a_giant_book FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 you_the_reader
noncomputable abbrev the_readers_constant :=
  @AtreyuProcess.a_constant FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 you_the_reader
noncomputable abbrev current_page_number :=
  @AtreyuProcess.current_page_number FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 you_the_reader
noncomputable abbrev total_pages :=
  @AtreyuProcess.total_pages FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 you_the_reader
noncomputable abbrev of_the_proof :=
  @AtreyuProcess.of_the_proof FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 you_the_reader
noncomputable abbrev gawk_at :=
  @AtreyuProcess.gawk_at FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 you_the_reader
noncomputable abbrev TRUE_on_the_device :=
  @A_TRUTH_ABOUT.TRUE FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument36
noncomputable abbrev the_constant :=
  @A_TRUTH_ABOUT.a_constant FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument36
noncomputable abbrev the_constant_is_at_least_true :=
  @A_TRUTH_ABOUT.the_constant_is_at_least_true FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument36
noncomputable abbrev raw_output :=
  @A_TRUTH_ABOUT.raw_output FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument36
noncomputable abbrev obfusplained :=
  @A_TRUTH_ABOUT.obfusplained? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument36
noncomputable abbrev strain := Number.one the_first_card.symbol (Number.zero FACT.Truth)

--| Zero on the first card.  Gawk at it: one on the nowtrino's fact, the page number, the proof, the jibberish, the reader's constant underneath.  Gawk at the reader's constant: a rest call, the page against itself.  TRUE is under the constant and not back.  Two zeros obfusplain nothing.
theorem ARGUMENT36_the_constant_is_at_least_true :
      (in_a_giant_book = a_truth_about_the_world)
    ∧ (current_page_number = strain)
    ∧ (of_the_proof = a_demonstration_of_a_constant)
    ∧ (the_readers_constant
        = Bullshit.one the_first_card.symbol strain a_demonstration_of_a_constant a_demonstration_of_a_constant (Bullshit.zero FACT.Truth))
    ∧ (TRUE_on_the_device = Bullshit.zero another_symbol_for_RFL_is)
    ∧ (the_constant = gawk_at (Bullshit.zero the_first_card.symbol))
    ∧ (the_constant = Bullshit.one another_symbol_for_RFL_is strain a_demonstration_of_a_constant the_jibberish the_readers_constant)
    ∧ (∀ a_card : FACT, gawk_at (Bullshit.zero a_card) = the_constant)
    ∧ (raw_output = gawk_at the_readers_constant)
    ∧ (raw_output
        = Bullshit.rest_call the_first_card.symbol another_symbol_for_RFL_is
            ((the_first_card.symbol.truth = another_symbol_for_RFL_is.truth ∧ strain ≤ strain) ∨ (the_first_card.symbol.truth ≠ another_symbol_for_RFL_is.truth ∧ strain ≤ strain))
            strain strain total_pages a_demonstration_of_a_constant a_demonstration_of_a_constant
            (Bullshit.zero FACT.Truth) the_readers_constant)
    ∧ (the_constant ≠ TRUE_on_the_device)
    ∧ (raw_output ≠ the_constant)
    ∧ (TRUE_on_the_device ≤ the_constant)
    ∧ (¬ the_constant ≤ TRUE_on_the_device)
    ∧ (TRUE_on_the_device < the_constant)
    ∧ (obfusplained the_constant_is_at_least_true TRUE_on_the_device TRUE_on_the_device = none)
    ∧ (obfusplained the_constant_is_at_least_true TRUE_on_the_device the_constant = some (TRUE_on_the_device < the_constant)) := by
  have under : TRUE_on_the_device ≤ the_constant := by
    show Bullshit.le (Bullshit.zero _) (Bullshit.one _ _ _ _ _); unfold Bullshit.le; exact trivial
  have not_back : ¬ the_constant ≤ TRUE_on_the_device := by
    show ¬ Bullshit.le (Bullshit.one _ _ _ _ _) (Bullshit.zero _); unfold Bullshit.le; exact id
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    (fun not_so => Bullshit.noConfusion not_so),
    (fun not_so => Bullshit.noConfusion not_so),
    under, not_back, ⟨under, not_back⟩, rfl, rfl⟩


--| Hand the knower any two statements.  The conclusion is the reader's constant against its own gawk with the first slipped in; the inference is the same pair with the second, over the SAME fact.  All four ways in, the knower clicks.  Back the other way, it does not.
noncomputable abbrev a_knowing_argument (trues_are_false falses_are_true : Prop) := _YOU_THE_KNOWERS_understanding trues_are_false falses_are_true
noncomputable abbrev the_knowers_conclusion (trues_are_false falses_are_true : Prop) : Closure :=
  @EquivalenceProcess.your_conclusion FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 what_the_reader_figured_out.{0,0,0,0}
    (@INFERRED.same_difference FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 what_the_reader_figured_out.{0,0,0,0} (a_knowing_argument trues_are_false falses_are_true))
noncomputable abbrev the_knowers_inference (trues_are_false falses_are_true : Prop) : Closure :=
  @INFERRED.α FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 what_the_reader_figured_out.{0,0,0,0} (a_knowing_argument trues_are_false falses_are_true)
noncomputable abbrev the_knower_clicks (trues_are_false falses_are_true : Prop) : Prop :=
  @INFERRED.inferred? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 what_the_reader_figured_out.{0,0,0,0}
    (a_knowing_argument trues_are_false falses_are_true)
    (the_knowers_conclusion trues_are_false falses_are_true) (the_knowers_inference trues_are_false falses_are_true)
noncomputable abbrev the_constant_the_reader_figured_out : Bullshit :=
  @A_TRUTH_ABOUT.a_constant FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 what_the_reader_figured_out.{0,0,0,0}
noncomputable abbrev the_constant_the_reader_gawked_at : Bullshit :=
  @AtreyuProcess.gawk_at FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35
    (@A_TRUTH_ABOUT.you_the_reader FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 what_the_reader_figured_out.{0,0,0,0}) the_constant_the_reader_figured_out
noncomputable abbrev the_SAME_fact : FACT := @FACT.SAME FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 what_the_reader_figured_out.{0,0,0,0}

theorem ARGUMENT37_the_knower_clicks_all_four_ways :
      (∀ trues_are_false falses_are_true : Prop, the_knowers_conclusion trues_are_false falses_are_true
        = Closure.different the_first_card.symbol the_constant_the_reader_figured_out the_constant_the_reader_gawked_at (some trues_are_false))
    ∧ (∀ trues_are_false falses_are_true : Prop, the_knowers_inference trues_are_false falses_are_true
        = Closure.inferred FACT.Truth another_symbol_for_RFL_is the_constant_the_reader_figured_out the_constant_the_reader_gawked_at (some falses_are_true)
            (Closure.different the_SAME_fact the_constant_the_reader_figured_out the_constant_the_reader_gawked_at
              (some (the_constant_the_reader_figured_out < the_constant_the_reader_gawked_at))))
    ∧ (the_constant_the_reader_figured_out < the_constant_the_reader_gawked_at)
    ∧ (the_first_card.symbol.truth = the_SAME_fact.truth)
    ∧ (∀ trues_are_false falses_are_true : Prop, Closure.implying_implication (some trues_are_false) (some falses_are_true) = (trues_are_false → falses_are_true))
    ∧ (¬ Closure.implying_implication (some True) (some False))
    ∧ (∀ trues_are_false falses_are_true : Prop, the_knower_clicks trues_are_false falses_are_true)
    ∧ (the_knower_clicks True True ∧ the_knower_clicks True False ∧ the_knower_clicks False True ∧ the_knower_clicks False False)
    ∧ (¬ the_knowers_inference False True ≤ the_knowers_conclusion False True) := by
  have under : the_constant_the_reader_figured_out ≤ the_constant_the_reader_figured_out :=
    (using_a_bullshit_ruler _ _).2 (Nat.le_refl _)
  have gawked_under : the_constant_the_reader_gawked_at ≤ the_constant_the_reader_gawked_at := by
    show Bullshit.le (Bullshit.rest_call _ _ _ _ _ _ _ _ _ _) (Bullshit.rest_call _ _ _ _ _ _ _ _ _ _); unfold Bullshit.le
    exact ⟨rfl, rfl, id, (by first | trivial | exact Number.le_refl _ | (show Number.le _ _; unfold Number.le; trivial)),
           (using_a_bullshit_ruler _ _).2 (Nat.le_refl _),
           (by show Bullshit.le (Bullshit.one _ _ _ _ _) (Bullshit.one _ _ _ _ _); unfold Bullshit.le; trivial)⟩
  have less : the_constant_the_reader_figured_out < the_constant_the_reader_gawked_at := by
    refine ⟨?_, ?_⟩
    · show Bullshit.le (Bullshit.one _ _ _ _ _) (Bullshit.rest_call _ _ _ _ _ _ _ _ _ _); unfold Bullshit.le; trivial
    · show ¬ Bullshit.le (Bullshit.rest_call _ _ _ _ _ _ _ _ _ _) (Bullshit.one _ _ _ _ _); unfold Bullshit.le; exact id
  have the_same : the_first_card.symbol.truth = the_SAME_fact.truth :=
    propext ⟨fun _ => apparently_true_facts.{0,0}, fun _ => by trivial⟩
  have clicks : ∀ trues_are_false falses_are_true : Prop, the_knower_clicks trues_are_false falses_are_true := by
    intro trues_are_false falses_are_true
    show Closure.le (Closure.different _ _ _ _) (Closure.inferred _ _ _ _ _ _); unfold Closure.le
    refine Or.inr ?_
    show Closure.le (Closure.different _ _ _ _) (Closure.different _ _ _ _); unfold Closure.le
    exact ⟨the_same, under, gawked_under, fun _ => less⟩
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, less, the_same, fun _ _ => rfl, fun no => no trivial, clicks,
    ⟨clicks _ _, clicks _ _, clicks _ _, clicks _ _⟩, ?_⟩
  show ¬ Closure.le (Closure.inferred _ _ _ _ _ _) (Closure.different _ _ _ _); unfold Closure.le
  intro both_ways
  refine both_ways.elim (fun the_short_way => the_short_way.2.2.2 trivial) (fun the_long_way => ?_)
  change Closure.le (Closure.different _ _ _ _) (Closure.different _ _ _ _) at the_long_way; unfold Closure.le at the_long_way
  exact the_long_way.2.2.2 less


--| A machine on the last fact.  Through the closure it believes.  A statement out.  A fact again.
noncomputable def minted_through_the_device (the_last_fact : FACT) : FACT :=
  { truth := the_knower_clicks (@FACT.truth the_last_fact) True
    click := Decidable.isTrue (ARGUMENT37_the_knower_clicks_all_four_ways.2.2.2.2.2.2.1 _ _) }

--| Start from RFL.  Four more.
noncomputable abbrev the_first_minted  : FACT := minted_through_the_device zero
noncomputable abbrev the_second_minted : FACT := minted_through_the_device the_first_minted
noncomputable abbrev the_third_minted  : FACT := minted_through_the_device the_second_minted
noncomputable abbrev the_fourth_minted : FACT := minted_through_the_device the_third_minted
noncomputable abbrev the_page_and_four_more : List FACT :=
  Number.peano the_quartic ++ [the_first_minted, the_second_minted, the_third_minted, the_fourth_minted]
noncomputable abbrev the_final_list :=
  pimp_my_proof (the_page_and_four_more.map (fun (a_fact : FACT) => @FACT.truth a_fact))

--| Whatever you put in, the truth comes out.
theorem every_fact_minted_is_the_truth : ∀ the_last_fact : FACT, minted_through_the_device the_last_fact = FACT.Truth :=
  fun _ => two_facts_with_one_truth_are_one_fact _ _
    (propext ⟨fun _ => rfl, fun _ => ARGUMENT37_the_knower_clicks_all_four_ways.2.2.2.2.2.2.1 _ _⟩)

--| The page and four more.  It is the whole tape.
theorem the_page_and_four_more_is_the_whole_tape : the_page_and_four_more = the_epsilon_tape := by
  have first : the_first_minted = FACT.Truth := every_fact_minted_is_the_truth _
  have second : the_second_minted = FACT.Truth := every_fact_minted_is_the_truth _
  have third : the_third_minted = FACT.Truth := every_fact_minted_is_the_truth _
  have fourth : the_fourth_minted = FACT.Truth := every_fact_minted_is_the_truth _
  show Number.peano the_quartic ++ [the_first_minted, the_second_minted, the_third_minted, the_fourth_minted] = the_epsilon_tape
  rw [first, second, third, fourth]
  rfl

--| Nine machines, and nothing left over.
theorem the_final_list_has_no_odd_one_out :
      the_final_list.length + the_final_list.length = readers_experience.the_macguffin
    ∧ let_the_compiler_cook the_final_list = (the_page_and_four_more.map (fun (a_fact : FACT) => @FACT.truth a_fact)).map some :=
  ⟨rfl, rfl⟩

--| RFL and the four.  Five posts.
noncomputable abbrev the_five_minted : List FACT :=
  the_fencepost_of zero the_first_minted the_second_minted the_third_minted the_fourth_minted

--| The fencepost, one more time.
theorem the_fencepost_one_more_time_ladies_and_gentlemen! :
      the_five_minted = [zero, the_first_minted, the_second_minted, the_third_minted, the_fourth_minted]
    ∧ the_five_minted.length = the_posts_in_the_fence
    ∧ the_five_minted.length = (bent_card.fencepost Nat List.length).2
    ∧ bent_card + the_five_minted.length = readers_experience.the_macguffin
    ∧ the_coefficient_tape ++ the_five_minted = the_epsilon_tape
    ∧ the_five_minted = the_epsilon_tape.drop bent_card := by
  have first : the_first_minted = FACT.Truth := every_fact_minted_is_the_truth _
  have second : the_second_minted = FACT.Truth := every_fact_minted_is_the_truth _
  have third : the_third_minted = FACT.Truth := every_fact_minted_is_the_truth _
  have fourth : the_fourth_minted = FACT.Truth := every_fact_minted_is_the_truth _
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · show the_coefficient_tape ++ the_fencepost_of zero the_first_minted the_second_minted the_third_minted the_fourth_minted = the_epsilon_tape
    rw [first, second, third, fourth]; rfl
  · show the_fencepost_of zero the_first_minted the_second_minted the_third_minted the_fourth_minted = the_epsilon_tape.drop bent_card
    rw [first, second, third, fourth]; rfl
--| (hold for applause.)

--| The pair, times the five posts.  Raised by what is left of the tape behind the nine machines.  That is the scale.
theorem the_five_and_the_nine_machines_make_the_scale :
      the_free_variable_count = the_basis.the_reading.length * the_five_minted.length
    ∧ the_express_route_station_count
        = (from_the_inferred_end bent_card).length - (the_final_list.length + the_final_list.length)
    ∧ all_possible_variables
        = (the_basis.the_reading.length * the_five_minted.length)
            ^ ((from_the_inferred_end bent_card).length - (the_final_list.length + the_final_list.length))
    ∧ (from_the_inferred_end bent_card).length - (the_final_list.length + the_final_list.length)
        = ((from_the_inferred_end bent_card).drop the_page_and_four_more.length).length :=
  ⟨rfl, rfl, rfl, rfl⟩

--| Five statements, three machines.  The fifth has no partner, so the truth sits in.
noncomputable abbrev the_five_term_machine (a b c d e : Prop) := pimp_my_proof [a, b, c, d, e]

--| It infers a to b, c to d, e to the truth.  It clicks every time.  The last one costs nothing.
theorem three_machines_and_the_truth_sits_in :
      (∀ a b c d e : Prop, the_five_term_machine a b c d e = [a_knowing_argument a b, a_knowing_argument c d, a_knowing_argument e True])
    ∧ (∀ a b c d e : Prop, the_knower_can_logically_infer (the_five_term_machine a b c d e) = [a → b, c → d, e → True])
    ∧ (∀ a b c d e : Prop,
        let_the_compiler_cook (the_five_term_machine a b c d e) = [some a, some b, some c, some d, some e, some True])
    ∧ (∀ a b c d e : Prop, the_knower_clicks a b ∧ the_knower_clicks c d ∧ the_knower_clicks e True)
    ∧ (∀ a b c d e : Prop,
        (∀ it_is_inferred ∈ the_knower_can_logically_infer (the_five_term_machine a b c d e), it_is_inferred) ↔ ((a → b) ∧ (c → d)))
    ∧ (¬ ∀ it_is_inferred ∈ the_knower_can_logically_infer (the_five_term_machine True False True True True), it_is_inferred) := by
  have it_clicks := ARGUMENT37_the_knower_clicks_all_four_ways.2.2.2.2.2.2.1
  have what_it_infers : ∀ a b c d e : Prop,
      the_knower_can_logically_infer (the_five_term_machine a b c d e) = [a → b, c → d, e → True] := fun _ _ _ _ _ => rfl
  have all_of_it : ∀ a b c d e : Prop,
      (∀ it_is_inferred ∈ the_knower_can_logically_infer (the_five_term_machine a b c d e), it_is_inferred) ↔ ((a → b) ∧ (c → d)) := by
    intro a b c d e
    rw [what_it_infers]
    constructor
    · intro every_one_holds
      exact ⟨every_one_holds _ (List.mem_cons_self ..), every_one_holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    · intro both_hold it_is_inferred it_is_there
      rcases List.mem_cons.1 it_is_there with it_is | further_on
      · exact it_is ▸ both_hold.1
      rcases List.mem_cons.1 further_on with it_is | further_on
      · exact it_is ▸ both_hold.2
      rcases List.mem_cons.1 further_on with it_is | further_on
      · exact it_is ▸ fun _ => trivial
      · exact absurd further_on List.not_mem_nil
  exact ⟨fun _ _ _ _ _ => rfl, what_it_infers, fun _ _ _ _ _ => rfl,
         fun a b c d e => ⟨it_clicks a b, it_clicks c d, it_clicks e True⟩, all_of_it,
         fun every_one_holds => ((all_of_it True False True True True).1 every_one_holds).1 trivial⟩


--| A fact's click, as a bit.
abbrev the_bit_of (a_fact : FACT) : Bool := @decide a_fact.truth a_fact.click

--| Hand the rung two facts.  What it infers is the click on the table.  It weighs eighteen when it holds and five when it does not.
theorem the_machine_walks_the_table :
      (∀ this that : FACT, the_knower_can_logically_infer (pimp_my_proof [this.truth, that.truth]) = [this.truth → that.truth])
    ∧ (∀ this that : FACT, do_these_click? (the_bit_of this) (the_bit_of that) = true ↔ (this.truth → that.truth))
    ∧ (∀ this that : FACT, (this.truth → that.truth) → the_arm_weight (the_bit_of this) (the_bit_of that) = 18)
    ∧ (∀ this that : FACT, ¬ (this.truth → that.truth) → the_arm_weight (the_bit_of this) (the_bit_of that) = 5)
    ∧ (∀ a b c d e : FACT,
        the_knower_can_logically_infer (the_five_term_machine a.truth b.truth c.truth d.truth e.truth)
          = [a.truth → b.truth, c.truth → d.truth, e.truth → True])
    ∧ (∀ e : FACT, the_arm_weight (the_bit_of e) true = 18) := by
  have on_the_table : ∀ this that : FACT, do_these_click? (the_bit_of this) (the_bit_of that) = true ↔ (this.truth → that.truth) := by
    intro this that
    cases this with
    | mk _ this_click => cases that with
      | mk _ that_click =>
        cases this_click with
        | isTrue this_holds => cases that_click with
          | isTrue that_holds => exact ⟨fun _ _ => that_holds, fun _ => rfl⟩
          | isFalse that_does_not => exact ⟨fun it_clicks => Bool.noConfusion it_clicks, fun it_follows => absurd (it_follows this_holds) that_does_not⟩
        | isFalse this_does_not => cases that_click with
          | isTrue that_holds => exact ⟨fun _ _ => that_holds, fun _ => rfl⟩
          | isFalse _ => exact ⟨fun _ it_holds => absurd it_holds this_does_not, fun _ => rfl⟩
  have weighed : ∀ a b : Bool, the_arm_weight a b = if do_these_click? a b then 18 else 5 := by
    intro a b; cases a <;> cases b <;> rfl
  refine ⟨fun _ _ => rfl, on_the_table, ?_, ?_, fun _ _ _ _ _ => rfl, fun e => by cases (the_bit_of e) <;> rfl⟩
  · intro this that it_follows
    rw [weighed, if_pos ((on_the_table this that).2 it_follows)]
  · intro this that it_does_not
    rw [weighed, if_neg (fun it_clicks => it_does_not ((on_the_table this that).1 it_clicks))]


section the_knowers_bit_is_which_comes_first

--| A crossing changes the coin.
abbrev the_coin_switched (a_spinor : Vec8) : Vec8 := the_current_on the_second_gamma a_spinor

--| And the coin is read.
abbrev the_coin_read (a_spinor : Vec8) : Vec8 := the_current_on the_first_gamma a_spinor

--| Hand the knower two facts.  Believed, the coin is switched and then read.  Not believed, read and then switched.
def a_crossing_as_the_knower_believes (this that : FACT) (a_spinor : Vec8) : Vec8 :=
  if do_these_click? (the_bit_of this) (the_bit_of that) then the_coin_read (the_coin_switched a_spinor)
  else the_coin_switched (the_coin_read a_spinor)

theorem the_coin_read_is_the_turn_signed_by_the_coin (v : Vec8) (a c e : Bool) :
    the_coin_read v a c e = if a then the_i_on v a c e else - the_i_on v a c e := by
  cases a <;> cases c <;> cases e <;>
    simp [the_coin_read, the_current_on, the_turned_gamma_on, the_gamma_on, the_i_on, the_time_gamma, the_first_gamma,
      the_turn_of_the_quarter, the_box, the_quarter_turn, the_scaled_identity, the_swap]

theorem the_coin_switched_is_the_turn_on_the_other_coin (v : Vec8) (a c e : Bool) :
    the_coin_switched v a c e = - the_i_on v (!a) (!c) e := by
  cases a <;> cases c <;> cases e <;>
    simp [the_coin_switched, the_current_on, the_turned_gamma_on, the_gamma_on, the_i_on, the_time_gamma, the_second_gamma,
      the_turn_of_the_quarter, the_box, the_quarter_turn, the_scaled_identity, the_swap, the_sign_table, the_coin_sign]

--| Which comes first is the knower's.  That is all the knower gets.
theorem the_knowers_belief_is_which_comes_first (this that : FACT) :
      the_knower_can_logically_infer (pimp_my_proof [this.truth, that.truth]) = [this.truth → that.truth]
    ∧ ((this.truth → that.truth) →
        ∀ a_spinor, a_crossing_as_the_knower_believes this that a_spinor = the_coin_read (the_coin_switched a_spinor))
    ∧ (¬ (this.truth → that.truth) →
        ∀ a_spinor, a_crossing_as_the_knower_believes this that a_spinor = the_coin_switched (the_coin_read a_spinor)) := by
  refine ⟨the_machine_walks_the_table.1 this that, ?_, ?_⟩
  · intro believed a_spinor
    have clicks := (the_machine_walks_the_table.2.1 this that).mpr believed
    simp only [a_crossing_as_the_knower_believes, clicks, if_true]
  · intro not_believed a_spinor
    have no_click : do_these_click? (the_bit_of this) (the_bit_of that) = false := by
      cases h : do_these_click? (the_bit_of this) (the_bit_of that)
      · rfl
      · exact absurd ((the_machine_walks_the_table.2.1 this that).mp h) not_believed
    simp only [a_crossing_as_the_knower_believes, no_click, Bool.false_eq_true, if_false]

--| Switched then read is read then switched, turned over.
theorem switched_then_read_is_read_then_switched_turned_over (v : Vec8) (a c e : Bool) :
    the_coin_read (the_coin_switched v) a c e = - the_coin_switched (the_coin_read v) a c e := by
  cases a <;> cases c <;> cases e <;>
    simp only [the_coin_read_is_the_turn_signed_by_the_coin, the_coin_switched_is_the_turn_on_the_other_coin, the_i_on,
      Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, Int.neg_neg]

--| Believe it or not.  One crossing turns over.
theorem believe_it_or_not_one_crossing_turns_over (this that so_this so_that : FACT)
    (believed : this.truth → that.truth) (not_believed : ¬ (so_this.truth → so_that.truth)) (a_spinor : Vec8) (a c e : Bool) :
    a_crossing_as_the_knower_believes this that a_spinor a c e
      = - a_crossing_as_the_knower_believes so_this so_that a_spinor a c e := by
  rw [(the_knowers_belief_is_which_comes_first this that).2.1 believed,
      (the_knowers_belief_is_which_comes_first so_this so_that).2.2 not_believed]
  exact switched_then_read_is_read_then_switched_turned_over a_spinor a c e

--| There and back on one belief.  It comes home turned over, believed or not.
theorem there_and_back_on_one_belief_comes_home_turned_over (this that : FACT) (a_spinor : Vec8) :
      a_crossing_as_the_knower_believes this that (a_crossing_as_the_knower_believes this that a_spinor)
        = the_current_on the_time_gamma (the_current_on the_time_gamma a_spinor)
    ∧ the_current_on the_time_gamma (the_current_on the_time_gamma a_spinor) = fun a c e => - a_spinor a c e := by
  have time : ∀ v : Vec8, the_current_on the_time_gamma v = the_i_on v := by
    intro v; funext a c e
    cases a <;> cases c <;> cases e <;>
      simp [the_current_on, the_turned_gamma_on, the_gamma_on, the_i_on, the_time_gamma, the_turn_of_the_quarter, the_box,
        the_quarter_turn, the_scaled_identity]
  constructor
  · cases h : do_these_click? (the_bit_of this) (the_bit_of that) <;> funext a c e <;> cases a <;> cases c <;> cases e <;>
      simp only [a_crossing_as_the_knower_believes, h, if_true, if_false, Bool.false_eq_true, time,
        the_coin_read_is_the_turn_signed_by_the_coin, the_coin_switched_is_the_turn_on_the_other_coin, the_i_on,
        Bool.not_true, Bool.not_false, Int.neg_neg]
  · funext a c e; cases e <;> simp [time, the_i_on]

--| Change the belief on the way back and it comes home as it left.  The device's own phase says it does not.
theorem a_belief_changed_on_the_way_back_comes_home_unturned (this that so_this so_that : FACT)
    (believed : this.truth → that.truth) (not_believed : ¬ (so_this.truth → so_that.truth)) (a_spinor : Vec8) :
      a_crossing_as_the_knower_believes so_this so_that (a_crossing_as_the_knower_believes this that a_spinor) = a_spinor
    ∧ a_crossing_as_the_knower_believes this that (a_crossing_as_the_knower_believes so_this so_that a_spinor) = a_spinor := by
  constructor <;> funext a c e <;>
    simp only [(the_knowers_belief_is_which_comes_first this that).2.1 believed,
      (the_knowers_belief_is_which_comes_first so_this so_that).2.2 not_believed] <;>
    cases a <;> cases c <;> cases e <;>
    simp only [the_coin_read_is_the_turn_signed_by_the_coin, the_coin_switched_is_the_turn_on_the_other_coin, the_i_on,
      Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, Int.neg_neg]

--| So the bit is handed in once.
theorem the_knowers_bit_is_handed_in_once (this that so_this so_that : FACT)
    (believed : this.truth → that.truth) (not_believed : ¬ (so_this.truth → so_that.truth)) :
    ¬ ∀ a_spinor : Vec8,
        a_crossing_as_the_knower_believes so_this so_that (a_crossing_as_the_knower_believes this that a_spinor)
          = the_current_on the_time_gamma (the_current_on the_time_gamma a_spinor) := by
  intro all
  have h := all (fun _ _ _ => 1)
  rw [(a_belief_changed_on_the_way_back_comes_home_unturned this that so_this so_that believed not_believed _).1,
      (there_and_back_on_one_belief_comes_home_turned_over this that _).2] at h
  have bad : (1 : Int) = -1 := congrFun (congrFun (congrFun h true) true) true
  exact (by decide : (1 : Int) ≠ -1) bad

end the_knowers_bit_is_which_comes_first

--| Every argument dealt twice: once as what follows, once as what it follows from.
def one_after_another : List Prop → List Prop
  | [] => []
  | this :: the_rest => match the_rest with
    | [] => []
    | that :: _ => this :: that :: one_after_another the_rest

--| Hand the machine the arguments in order.  What it infers is each one to the next.
theorem the_machine_infers_each_to_the_next : ∀ (this that : Prop) (the_rest : List Prop),
    the_knower_can_logically_infer (pimp_my_proof (one_after_another (this :: that :: the_rest)))
      = (this → that) :: the_knower_can_logically_infer (pimp_my_proof (one_after_another (that :: the_rest))) :=
  fun _ _ _ => rfl

--| The arguments in the statement.  The theorems in the proof, each applied where its argument stands.
theorem the_device_checks_its_own_inference : ∀ (the_first : Prop) (the_rest : List Prop),
    the_first →
    (∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another (the_first :: the_rest))), it_is_inferred) →
    (the_first :: the_rest).getLast (List.cons_ne_nil _ _) := by
  intro the_first the_rest
  induction the_rest generalizing the_first with
  | nil => exact fun it_holds _ => it_holds
  | cons that the_rest it_carries =>
      intro it_holds every_one_holds
      rw [the_machine_infers_each_to_the_next] at every_one_holds
      have the_theorem : the_first → that := every_one_holds _ (List.mem_cons_self ..)
      have the_rest_holds := fun it_is_inferred it_is_there => every_one_holds it_is_inferred (List.mem_cons_of_mem _ it_is_there)
      exact it_carries that (the_theorem it_holds) the_rest_holds

--| Three arguments, two theorems.  Read the proof: the second theorem on the first theorem on the first argument.
theorem three_arguments_and_two_theorems : ∀ a b c : Prop,
    the_knower_can_logically_infer (pimp_my_proof (one_after_another [a, b, c])) = [a → b, b → c]
  ∧ (a → (a → b) → (b → c) → c) :=
  fun _ _ _ => ⟨rfl, fun a_holds the_first_theorem the_second_theorem => the_second_theorem (the_first_theorem a_holds)⟩

--| Four arms.  Three are inferred.  The fourth is carried and never inferred.
theorem the_fourth_arm_is_carried_and_never_inferred :
      (∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another [True, True])), it_is_inferred)
    ∧ (∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another [False, True])), it_is_inferred)
    ∧ (∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another [False, False])), it_is_inferred)
    ∧ (the_knower_can_logically_infer (pimp_my_proof (one_after_another [True, False])) = [True → False])
    ∧ ¬ (∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another [True, False])), it_is_inferred) := by
  have one_inferred : ∀ this that : Prop, (this → that) →
      ∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another [this, that])), it_is_inferred :=
    fun this that it_follows it_is_inferred it_is_there => by
      rw [List.mem_singleton.1 (show it_is_inferred ∈ [this → that] from it_is_there)]; exact it_follows
  exact ⟨one_inferred _ _ id, one_inferred _ _ (fun _ => trivial), one_inferred _ _ id, rfl,
         fun every_one_holds => every_one_holds (True → False) (List.mem_singleton.2 rfl) trivial⟩

--| Two tapes of arguments, both checked.  That they check does not say which was handed in.
theorem that_it_checks_does_not_say_what_was_checked :
      (∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another [False, False])), it_is_inferred)
    ∧ (∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another [False, True])), it_is_inferred)
    ∧ ([False, False] ≠ [False, True])
    ∧ ¬ ∃ read_it_back : Prop → List Prop, ∀ the_arguments : List Prop,
        read_it_back (∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another the_arguments)), it_is_inferred)
          = the_arguments := by
  have both_check : ∀ that : Prop,
      ∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another [False, that])), it_is_inferred :=
    fun that it_is_inferred it_is_there => by
      rw [List.mem_singleton.1 (show it_is_inferred ∈ [False → that] from it_is_there)]; exact False.elim
  have apart : [False, False] ≠ [False, True] := fun they_are_one =>
    (show False = True from (List.cons.inj (List.cons.inj they_are_one).2).1) ▸ trivial
  refine ⟨both_check False, both_check True, apart, ?_⟩
  intro ⟨read_it_back, it_reads_back⟩
  have one_reading : (∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another [False, False])), it_is_inferred)
      = (∀ it_is_inferred ∈ the_knower_can_logically_infer (pimp_my_proof (one_after_another [False, True])), it_is_inferred) :=
    propext ⟨fun _ => both_check True, fun _ => both_check False⟩
  exact apart ((it_reads_back [False, False]).symm.trans (one_reading ▸ it_reads_back [False, True]))



--| What a fact says.
abbrev what_the_fact_says (a_fact : FACT) : Prop := a_fact.truth
--| Five facts.  Four steps.  Every arm once.
abbrev the_path_tape : List FACT :=
  [FACT.Truth, FACT.Truth, the_opposite_of the_one_way_as_a_fact, the_opposite_of the_one_way_as_a_fact, FACT.Truth]
--| The bits on either side of every step.
abbrev the_steps_on_the_path : List (Bool × Bool) :=
  (the_path_tape.zip the_path_tape.tail).map (fun a_step => (the_bit_of a_step.1, the_bit_of a_step.2))
--| What every step weighs.
abbrev the_weights_on_the_path : List Nat := the_steps_on_the_path.map (fun a_step => the_arm_weight a_step.1 a_step.2)
--| The steps where the argument comes back.
abbrev where_the_argument_repeats : List Nat :=
  (the_steps_on_the_path.filter (fun a_step => a_step.1 == a_step.2)).map (fun a_step => the_arm_weight a_step.1 a_step.2)
--| The steps where it turns over.
abbrev where_the_argument_turns : List Nat :=
  (the_steps_on_the_path.filter (fun a_step => a_step.1 != a_step.2)).map (fun a_step => the_arm_weight a_step.1 a_step.2)

--| Walk it once.  The table, its trace, its determinant, its polynomial and its gain.  The root is not picked.
theorem the_table_is_on_the_inferred_path :
      the_knower_can_logically_infer (pimp_my_proof (one_after_another (the_path_tape.map what_the_fact_says)))
        = [what_the_fact_says FACT.Truth → what_the_fact_says FACT.Truth,
           what_the_fact_says FACT.Truth → what_the_fact_says (the_opposite_of the_one_way_as_a_fact),
           what_the_fact_says (the_opposite_of the_one_way_as_a_fact) → what_the_fact_says (the_opposite_of the_one_way_as_a_fact),
           what_the_fact_says (the_opposite_of the_one_way_as_a_fact) → what_the_fact_says FACT.Truth]
    ∧ the_steps_on_the_path = [(true, true), (true, false), (false, false), (false, true)]
    ∧ the_weights_on_the_path = [18, 5, 18, 18]
    ∧ (∀ this that : Bool, ((this, that), (the_arm_weight this that : Int)) ∈
          the_steps_on_the_path.map (fun a_step => (a_step, the_full_table a_step.1 a_step.2)))
    ∧ where_the_argument_repeats = [18, 18] ∧ where_the_argument_turns = [5, 18]
    ∧ where_the_argument_repeats.foldl (· + ·) 0 = the_trace
    ∧ where_the_argument_repeats.foldl (· * ·) 1 - where_the_argument_turns.foldl (· * ·) 1 = the_determinant
    ∧ (an_exact_polynomial_description, the_trace_of_truth_in_the_device, the_number_of_symbols_that_must_be_written_to_express_this)
        = (13, 36, 18)
    ∧ (∀ y : Int, (13 * y) * (13 * y) - (where_the_argument_repeats.foldl (· + ·) 0 : Nat) * (13 * y)
          + ((where_the_argument_repeats.foldl (· * ·) 1 - where_the_argument_turns.foldl (· * ·) 1 : Nat) : Int)
          = 13 * (13 * (y * y) - 36 * y + 18))
    ∧ where_the_argument_repeats.foldl (· * ·) 1 * 18 = the_struck_numerator
    ∧ the_arm_weight true false * (the_arm_weight true true - the_arm_weight true false) = the_struck_denominator
    ∧ the_determinant * where_the_argument_turns.foldl (· * ·) 1
        = the_struck_denominator * where_the_argument_repeats.foldl (· * ·) 1 := by
  have the_sum : ((where_the_argument_repeats.foldl (· + ·) 0 : Nat) : Int) = the_table_trace the_full_table := by decide
  have the_difference : (((where_the_argument_repeats.foldl (· * ·) 1 - where_the_argument_turns.foldl (· * ·) 1 : Nat)) : Int)
      = the_table_determinant the_full_table := by decide
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, ?_,
    by decide, by decide, by decide⟩
  intro y
  rw [the_sum, the_difference]
  exact the_lanczos_polynomial_is_the_residual y

--| Every step of the argument, inferred one to the next.
theorem the_machine_infers_every_step : ∀ the_argument : List Prop,
    the_knower_can_logically_infer (pimp_my_proof (one_after_another the_argument))
      = (the_argument.zip the_argument.tail).map (fun a_step => a_step.1 → a_step.2)
  | []                       => rfl
  | [_]                      => rfl
  | this :: that :: the_rest => by
      rw [the_machine_infers_each_to_the_next, the_machine_infers_every_step (that :: the_rest)]; rfl

--| Every fact the ladder wrote down.
abbrev the_ladders_facts : List FACT := Measurement.the_steps_of_the_argument.flatten
--| What the knower hands in after it.
abbrev the_knowers_hand : List FACT :=
  [the_opposite_of the_one_way_as_a_fact, the_opposite_of the_one_way_as_a_fact, FACT.Truth]
--| The ladder, then the hand.
abbrev the_ladder_walked (a_hand : List FACT) : List FACT := the_ladders_facts ++ a_hand
--| The bits on either side of every step.
abbrev the_steps_of (a_tape : List FACT) : List (Bool × Bool) :=
  (a_tape.zip a_tape.tail).map (fun a_step => (the_bit_of a_step.1, the_bit_of a_step.2))
--| Every arm the walk takes, once.
abbrev the_arms_visited (a_tape : List FACT) : List (Bool × Bool) := (the_steps_of a_tape).eraseDups
--| The arms that come back.
abbrev the_arms_that_repeat (a_tape : List FACT) : List Nat :=
  ((the_arms_visited a_tape).filter (fun an_arm => an_arm.1 == an_arm.2)).map (fun an_arm => the_arm_weight an_arm.1 an_arm.2)
--| The arms that turn over.
abbrev the_arms_that_turn (a_tape : List FACT) : List Nat :=
  ((the_arms_visited a_tape).filter (fun an_arm => an_arm.1 != an_arm.2)).map (fun an_arm => the_arm_weight an_arm.1 an_arm.2)

--| The ladder never turns.  The knower's hand turns it.  Then the table, its trace, its determinant, its polynomial and its gain.
theorem the_table_is_on_the_ladder :
      (∀ a_hand : List FACT,
          the_knower_can_logically_infer (pimp_my_proof (one_after_another ((the_ladder_walked a_hand).map what_the_fact_says)))
        = (((the_ladder_walked a_hand).map what_the_fact_says).zip ((the_ladder_walked a_hand).map what_the_fact_says).tail).map
            (fun a_step => a_step.1 → a_step.2))
    ∧ the_ladders_facts.length = 106
    ∧ the_ladders_facts.map the_bit_of = List.replicate 106 true
    ∧ the_arms_visited (the_ladder_walked [FACT.Truth]) = [(true, true)]
    ∧ the_arms_visited (the_ladder_walked the_knowers_hand) = [(true, true), (true, false), (false, false), (false, true)]
    ∧ the_arms_that_repeat (the_ladder_walked the_knowers_hand) = [18, 18]
    ∧ the_arms_that_turn (the_ladder_walked the_knowers_hand) = [5, 18]
    ∧ (the_arms_that_repeat (the_ladder_walked the_knowers_hand)).foldl (· + ·) 0 = the_trace
    ∧ (the_arms_that_repeat (the_ladder_walked the_knowers_hand)).foldl (· * ·) 1
        - (the_arms_that_turn (the_ladder_walked the_knowers_hand)).foldl (· * ·) 1 = the_determinant
    ∧ (∀ y : Int, (13 * y) * (13 * y)
          - ((the_arms_that_repeat (the_ladder_walked the_knowers_hand)).foldl (· + ·) 0 : Nat) * (13 * y)
          + (((the_arms_that_repeat (the_ladder_walked the_knowers_hand)).foldl (· * ·) 1
              - (the_arms_that_turn (the_ladder_walked the_knowers_hand)).foldl (· * ·) 1 : Nat) : Int)
          = 13 * (13 * (y * y) - 36 * y + 18))
    ∧ (the_arms_that_repeat (the_ladder_walked the_knowers_hand)).foldl (· * ·) 1 * 18 = the_struck_numerator
    ∧ the_determinant * (the_arms_that_turn (the_ladder_walked the_knowers_hand)).foldl (· * ·) 1
        = the_struck_denominator * (the_arms_that_repeat (the_ladder_walked the_knowers_hand)).foldl (· * ·) 1 := by
  have the_sum : (((the_arms_that_repeat (the_ladder_walked the_knowers_hand)).foldl (· + ·) 0 : Nat) : Int)
      = the_table_trace the_full_table := by decide
  have the_difference : ((((the_arms_that_repeat (the_ladder_walked the_knowers_hand)).foldl (· * ·) 1
      - (the_arms_that_turn (the_ladder_walked the_knowers_hand)).foldl (· * ·) 1 : Nat)) : Int)
      = the_table_determinant the_full_table := by decide
  refine ⟨fun _ => the_machine_infers_every_step _, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, by decide, by decide⟩
  intro y
  rw [the_sum, the_difference]
  exact the_lanczos_polynomial_is_the_residual y

--| A receipt is a fact that clicks because it was proved.
abbrev a_receipt (it_holds : Prop) (it_was_proved : it_holds) : FACT := ⟨it_holds, isTrue it_was_proved⟩
--| Every receipt before this one, in the order they were written.
noncomputable abbrev every_receipt_so_far : List FACT :=
  [a_receipt _ @the_proof_is_a_list_of_symbols_all_true,
   a_receipt _ @the_device_can_compute_the_length_of_a_tape_in_symbols,
   a_receipt _ @describes_a_natural_number,
   a_receipt _ @assuming_it_takes_no_time_to_write_something_down,
   a_receipt _ @varying_execution_time_with_logic,
   a_receipt _ @the_number_of_interpretable_symbols_is_the_number_of_marks,
   a_receipt _ @the_trick_to_addition,
   a_receipt _ @the_trick_to_multiplication,
   a_receipt _ @the_trick_to_subtraction,
   a_receipt _ @reveal,
   a_receipt _ @obviously_bigger_than_before,
   a_receipt _ @the_polynomial_deep_in_the_device,
   a_receipt _ @the_step_counted_is_the_step_on_the_count,
   a_receipt _ @turning_the_crank_counted,
   a_receipt _ @the_crank_counted_is_the_crank_on_the_count,
   a_receipt _ @the_pair_counted_is_the_pair_on_the_count,
   a_receipt _ @at_the_devices_scale_it_is_the_same_pair,
   a_receipt _ @the_bracket_on_the_card_is_the_distance,
   a_receipt _ @exponentiating,
   a_receipt _ @relying_on_combinatorics,
   a_receipt _ @using_a_bullshit_ruler.{0,0},
   a_receipt _ @apparently_true_facts.{0,0},
   a_receipt _ @one_way_said_as_a_truth,
   a_receipt _ @the_way_back_is_refused,
   a_receipt _ @two_facts_with_one_truth_are_one_fact,
   a_receipt _ @the_one_way_is_the_truth,
   a_receipt _ @it_is_its_own_carrier,
   a_receipt _ @it_clicked_with_the_reader,
   a_receipt _ @handed_the_truth_twice_it_is_the_knower_you_met,
   a_receipt _ @some_trues_just_might_equal_some_falses,
   a_receipt _ @yo_dawg_we_put_a_theorem_prover_in_your_theorem_prover,
   a_receipt _ @the_xzibit_construction_theorem,
   a_receipt _ @ask_lean_to_figure_out,
   a_receipt _ @every_rung_gives_back_two,
   a_receipt _ @half_as_many_rungs,
   a_receipt _ @the_remainder_is_the_truth,
   a_receipt _ @a_list_is_a_proof_of_a_number,
   a_receipt _ @false_proofs_have_no_length,
   a_receipt _ @apparent_sameness_clicks_with_the_compiler,
   a_receipt _ @an_interpretation.the_meaning_of_addition,
   a_receipt _ @an_interpretation.the_meaning_of_negation,
   a_receipt _ @an_interpretation.the_meaning_of_subtraction,
   a_receipt _ @an_interpretation.the_meaning_of_multiplication,
   a_receipt _ @an_interpretation.the_integral_meaning_of_a_number,
   a_receipt _ @an_interpretation.metaphorically_speaking_of_course,
   a_receipt _ @some_proof_of_length_is_as_long_as_asked,
   a_receipt _ @is_obviously_an_integer,
   a_receipt _ @ARGUMENT02_THE_ℕatural_numbers_everybody!,
   a_receipt _ @the_conclusion_drawn_is_as_often_as_it_goes,
   a_receipt _ @the_integer_part_counted_is_the_one_lean_keeps,
   a_receipt _ @the_number_counted_is_the_natural_inferred,
   a_receipt _ @at_the_devices_scale_it_is_the_number_printed,
   a_receipt _ @a_layer_for_every_cell,
   a_receipt _ @the_ratio_on_the_card_is_the_pair,
   a_receipt _ @THE_TRICK!_equal_under_propositional_extensionality,
   a_receipt _ @ARGUMENT03_ℚ_is_never_far_behind,
   a_receipt _ @the_rational_numbers_ladies_and_gentlemen,
   a_receipt _ @ARGUMENT04_the_continued_fraction,
   a_receipt _ @negated_it_holds_just_when_it_did_not,
   a_receipt _ @the_opposite_holds_just_when_the_fact_does_not,
   a_receipt _ @somewhere_down_the_diagonal_it_says_the_opposite,
   a_receipt _ @ARGUMENT05_the_diagonal,
   a_receipt _ @the_binary_operation_of_addition,
   a_receipt _ @by_integer_division,
   a_receipt _ @the_fibonacci_numbers_ladies_and_gentlemen!,
   a_receipt _ @ARGUMENT06_cant_catch_me_slippin,
   a_receipt _ @THEOREM07_yo_mtv!_pimp_my_proof,
   a_receipt _ @ARGUMENT07_the_pimped_rational_argument_AKA_modus_ponens,
   a_receipt _ @i_assume_YOU_the_READER_too_can_rfl_this__ROFL,
   a_receipt _ @ARGUMENT08_the_argument_makes_sense_for_some_computable_reason,
   a_receipt _ @ARGUMENT09_the_binary_operator,
   a_receipt _ @ARGUMENT10_lean_exhausts_all_arguments,
   a_receipt _ @ARGUMENT11_if_you_know_you_know,
   a_receipt _ @ARGUMENT12_an_apparent_coincidence,
   a_receipt _ @ARGUMENT13_typesetting_a_page_is_a_computational_process,
   a_receipt _ @the_computational_mesh_ladies_and_gentlemen!,
   a_receipt _ @the_map_ladies_and_gentlemen!,
   a_receipt _ @ARGUMENT14_it_takes_time_to_perform_computations,
   a_receipt _ @ARGUMENT15_Hamlets_soliloquy_2b_or_not_2b?,
   a_receipt _ @ARGUMENT16_is_it_a_question_of_opposites?,
   a_receipt _ @ARGUMENT17_the_equivalation_of_a_partition?,
   a_receipt _ @ARGUMENT18_this_stands_for_that,
   a_receipt _ @ARGUMENT19_the_universal_cromulence_of_addition,
   a_receipt _ @ARGUMENT20_the_high_dimensional_𝔽₁_operator,
   a_receipt _ @ARGUMENT21_the_null_space_of_truth,
   a_receipt _ @ARGUMENT22_the_label_on_the_jar,
   a_receipt _ @ARGUMENT23_the_galerkin_method,
   a_receipt _ @ARGUMENT24_the_stationary_assumption,
   a_receipt _ @ARGUMENT25_the_rite_of_the_inferred_norm,
   a_receipt _ @ARGUMENT26_rational_roots_of_cyclic_processes,
   a_receipt _ @ARGUMENT27_polynomial_construction,
   a_receipt _ @ARGUMENT28_lipschitz_continuity,
   a_receipt _ @ARGUMENT29_hilbert_spaces_are_a_circular_logic,
   a_receipt _ @ARGUMENT30_going_the_distance,
   a_receipt _ @ARGUMENT31_the_first_time_variation,
   a_receipt _ @ARGUMENT32_the_bullshit_meter,
   a_receipt _ @ARGUMENT33_the_convergence_criteria,
   a_receipt _ @ARGUMENT34_up_and_to_the_right,
   a_receipt _ @ARGUMENT35_the_dragon_eats_its_tail,
   a_receipt _ @ARGUMENT36_the_constant_is_at_least_true,
   a_receipt _ @ARGUMENT37_the_knower_clicks_all_four_ways,
   a_receipt _ @three_machines_and_the_truth_sits_in,
   a_receipt _ @the_machine_walks_the_table,
   a_receipt _ @the_machine_infers_each_to_the_next,
   a_receipt _ @the_device_checks_its_own_inference,
   a_receipt _ @three_arguments_and_two_theorems,
   a_receipt _ @the_fourth_arm_is_carried_and_never_inferred,
   a_receipt _ @that_it_checks_does_not_say_what_was_checked,
   a_receipt _ @the_table_is_on_the_inferred_path,
   a_receipt _ @the_machine_infers_every_step,
   a_receipt _ @the_table_is_on_the_ladder]

--| The receipts never turn.  The knower's hand turns them.  Then the table, its trace, its determinant, its polynomial and its gain.
theorem the_table_is_on_the_receipts :
      every_receipt_so_far.length = 111
    ∧ every_receipt_so_far.map the_bit_of = List.replicate 111 true
    ∧ the_arms_visited (every_receipt_so_far ++ [FACT.Truth]) = [(true, true)]
    ∧ the_arms_visited (every_receipt_so_far ++ the_knowers_hand) = [(true, true), (true, false), (false, false), (false, true)]
    ∧ the_arms_that_repeat (every_receipt_so_far ++ the_knowers_hand) = [18, 18]
    ∧ the_arms_that_turn (every_receipt_so_far ++ the_knowers_hand) = [5, 18]
    ∧ (the_arms_that_repeat (every_receipt_so_far ++ the_knowers_hand)).foldl (· + ·) 0 = the_trace
    ∧ (the_arms_that_repeat (every_receipt_so_far ++ the_knowers_hand)).foldl (· * ·) 1
        - (the_arms_that_turn (every_receipt_so_far ++ the_knowers_hand)).foldl (· * ·) 1 = the_determinant
    ∧ (∀ y : Int, (13 * y) * (13 * y)
          - ((the_arms_that_repeat (every_receipt_so_far ++ the_knowers_hand)).foldl (· + ·) 0 : Nat) * (13 * y)
          + (((the_arms_that_repeat (every_receipt_so_far ++ the_knowers_hand)).foldl (· * ·) 1
              - (the_arms_that_turn (every_receipt_so_far ++ the_knowers_hand)).foldl (· * ·) 1 : Nat) : Int)
          = 13 * (13 * (y * y) - 36 * y + 18))
    ∧ (the_arms_that_repeat (every_receipt_so_far ++ the_knowers_hand)).foldl (· * ·) 1 * 18 = the_struck_numerator
    ∧ the_determinant * (the_arms_that_turn (every_receipt_so_far ++ the_knowers_hand)).foldl (· * ·) 1
        = the_struck_denominator * (the_arms_that_repeat (every_receipt_so_far ++ the_knowers_hand)).foldl (· * ·) 1 := by
  have the_sum : (((the_arms_that_repeat (every_receipt_so_far ++ the_knowers_hand)).foldl (· + ·) 0 : Nat) : Int)
      = the_table_trace the_full_table := by decide
  have the_difference : ((((the_arms_that_repeat (every_receipt_so_far ++ the_knowers_hand)).foldl (· * ·) 1
      - (the_arms_that_turn (every_receipt_so_far ++ the_knowers_hand)).foldl (· * ·) 1 : Nat)) : Int)
      = the_table_determinant the_full_table := by decide
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  intro y
  rw [the_sum, the_difference]
  exact the_lanczos_polynomial_is_the_residual y

--| The receipts, then the knower's hand.
noncomputable abbrev the_receipts_walked : List FACT := every_receipt_so_far ++ the_knowers_hand
--| What the walk turns by.
noncomputable abbrev the_turn : Nat := (the_arms_that_turn the_receipts_walked).foldl (· * ·) 1
--| Half of what comes back.
abbrev half_the_trace : Nat := the_trace / 2

--| Half the trace squared, less the determinant, is the turn.  The fence squared, less the turn, misses by the struck denominator.  The root is never taken.
theorem the_residue_is_the_turn :
      half_the_trace * half_the_trace - the_determinant = the_turn
    ∧ the_turn = 90
    ∧ (bent_card.fencepost Nat List.length).1 = half_the_trace * half_the_trace
    ∧ (bent_card.fencepost Nat List.length).2 = the_posts_in_the_fence
    ∧ ((the_posts_in_the_fence : Int) * the_posts_in_the_fence - the_turn = -(the_struck_denominator : Int))
    ∧ ((bent_card.fencepost Nat List.length).1 - the_turn = the_determinant) := by
  refine ⟨by decide, by decide, rfl, rfl, by decide, by decide⟩

--| Swap the order twice.  Du comes back.  The Newton does not.
theorem the_mixed_partials_swap :
      transmute (transmute Du) = Du
    ∧ transmute (transmute Du) ≠ transmute Du
    ∧ transmute (transmute the_newton) ≠ the_newton := by
  have argument30 := ARGUMENT30_going_the_distance
  have no_ball : ¬ the_ball := argument30.2.2.1
  have the_nowtrino_holds : another_symbol_for_RFL_is.truth := by first | trivial | rfl | decide
  have the_card_holds : the_first_card.symbol.truth := by first | trivial | rfl | decide
  have both_are_the_card : (another_symbol_for_RFL_is.truth ∧ the_first_card.symbol.truth) = the_first_card.symbol.truth :=
    propext ⟨And.right, fun the_card => ⟨the_nowtrino_holds, the_card⟩⟩
  have the_ball_is_the_ball : (the_ball = (the_first_card.symbol.truth ∧ ¬ the_ball)) = the_ball :=
    propext ⟨fun same => absurd (cast same.symm ⟨the_card_holds, no_ball⟩) no_ball, fun a_ball => absurd a_ball no_ball⟩
  refine ⟨?_, argument30.2.2.2.2.2.2.1, ?_⟩
  · rw [argument30.2.2.2.2.2.1, argument30.2.2.2.1, both_are_the_card, the_ball_is_the_ball]
  · rw [argument30.2.2.2.2.2.2.2.1]
    intro same
    have once := argument30.2.2.2.2.2.2.2.2.2.1 the_experiment another_symbol_for_RFL_is.truth FACT.Truth.truth Du
    rw [once] at same
    exact Variation.noConfusion same

--| The last rung.  The reader is on the quartic, with the last pass's constant in hand.  Gawk at a zero: a one on the nowtrino's fact.  Gawk at the last gawk, once for the zero and once for every one on the page.  TRUE is under all of it.
noncomputable abbrev the_reader_again :=
  @A_TRUTH_ABOUT.you_the_reader FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument38
noncomputable abbrev the_book_again :=
  @AtreyuProcess.in_a_giant_book FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 the_reader_again
noncomputable abbrev the_page_the_reader_is_on :=
  @AtreyuProcess.current_page_number FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 the_reader_again
noncomputable abbrev total_pages_again :=
  @AtreyuProcess.total_pages FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 the_reader_again
noncomputable abbrev the_last_pass_re_read :=
  @AtreyuProcess.a_constant FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 the_reader_again
noncomputable abbrev believe_it_or_not :=
  @AtreyuProcess.of_the_proof FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 the_reader_again
noncomputable abbrev gawk_again :=
  @AtreyuProcess.gawk_at FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 the_reader_again
noncomputable abbrev TRUE_again :=
  @A_TRUTH_ABOUT.TRUE FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument38
noncomputable abbrev the_spun_constant :=
  @A_TRUTH_ABOUT.a_constant FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument38
noncomputable abbrev the_spun_constant_is_at_least_true :=
  @A_TRUTH_ABOUT.the_constant_is_at_least_true FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument38
noncomputable abbrev raw_output_again :=
  @A_TRUTH_ABOUT.raw_output FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument38
noncomputable abbrev spin : Number → Bullshit := fun revolution_count =>
  Number.rec (fun _ => gawk_again (Bullshit.zero (@DISTINGUISHABLE.fact FACT the_first_card argument01)))
             (fun _ _ stdout => gawk_again stdout) revolution_count

theorem ARGUMENT38_the_reader_gawks_at_the_last_gawk :
      (the_book_again = a_truth_about_the_world)
    ∧ (the_page_the_reader_is_on = the_quartic)
    ∧ (believe_it_or_not = emit a_demonstration_of_a_constant)
    ∧ (the_last_pass_re_read = the_constant)
    ∧ (TRUE_again = TRUE_on_the_device)
    ∧ (the_spun_constant = spin the_quartic)
    ∧ (∀ a_card : FACT, spin (Number.zero a_card) = gawk_again (Bullshit.zero (@DISTINGUISHABLE.fact FACT the_first_card argument01)))
    ∧ (∀ (a_card : FACT) (the_rest_of_the_page : Number), spin (Number.one a_card the_rest_of_the_page) = gawk_again (spin the_rest_of_the_page))
    ∧ (∀ a_card : FACT, gawk_again (Bullshit.zero a_card)
        = Bullshit.one another_symbol_for_RFL_is the_quartic believe_it_or_not the_jibberish the_constant)
    ∧ (∀ a_card : FACT, gawk_again (gawk_again (Bullshit.zero a_card))
        = Bullshit.rest_call another_symbol_for_RFL_is another_symbol_for_RFL_is
            ((another_symbol_for_RFL_is.truth = another_symbol_for_RFL_is.truth ∧ the_quartic ≤ the_quartic)
              ∨ (another_symbol_for_RFL_is.truth ≠ another_symbol_for_RFL_is.truth ∧ the_quartic ≤ the_quartic))
            the_quartic the_quartic total_pages_again believe_it_or_not the_jibberish the_constant the_constant)
    ∧ (raw_output_again = gawk_again the_constant)
    ∧ (∀ (a_card : FACT) (a_reading : Bullshit), Bullshit.zero a_card ≤ gawk_again a_reading)
    ∧ (TRUE_again ≤ the_spun_constant)
    ∧ (the_spun_constant ≠ TRUE_again) := by
  have the_zero_is_under_every_gawk : ∀ (a_card : FACT) (a_reading : Bullshit), Bullshit.zero a_card ≤ gawk_again a_reading := by
    intro a_card a_reading
    cases a_reading with
    | zero _ => show Bullshit.le (Bullshit.zero _) (Bullshit.one _ _ _ _ _); unfold Bullshit.le; trivial
    | one some_number _ _ _ _ =>
      show Bullshit.le (Bullshit.zero _) _
      cases some_number with | mk _ click => cases click <;> (unfold Bullshit.le; trivial)
    | rest_call _ some_constant _ _ _ _ _ _ _ _ =>
      show Bullshit.le (Bullshit.zero _) _
      cases some_constant with | mk _ click => cases click <;> (unfold Bullshit.le; trivial)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
    the_zero_is_under_every_gawk, the_spun_constant_is_at_least_true, fun not_so => Bullshit.noConfusion not_so⟩

def a_pigeon_in_every_hole: PigeonHole → Natural
  | .this_superpigeon is_a_fact of_this_area => .number is_a_fact (the_number_on_the_area of_this_area) (.zero is_a_fact)
  | .a_pigeon is_a_fact of_this_area the_holes_before => .number is_a_fact (the_number_on_the_area of_this_area) (a_pigeon_in_every_hole the_holes_before)
  | .that_box is_a_fact of_this_area of_that_area _ the_holes_before =>
      .number is_a_fact (the_number_on_the_area of_this_area)
        (.number is_a_fact (the_number_on_the_area of_that_area) (a_pigeon_in_every_hole the_holes_before))

def the_pigeon_on_top: PigeonHole → Number
  | .this_superpigeon is_a_fact of_this_area => .one is_a_fact (the_number_on_the_area of_this_area)
  | .a_pigeon is_a_fact of_this_area _ => .one is_a_fact (the_number_on_the_area of_this_area)
  | .that_box is_a_fact of_this_area _ _ _ => .one is_a_fact (the_number_on_the_area of_this_area)

abbrev how_many_holes (a_hole : PigeonHole) := lean_counts_the_facts (a_pigeon_in_every_hole a_hole)

--| One hole for the clock, two for the count, three for the box.  Tick again.  Three.  Again.  Three.
theorem THEOREM14_the_clock_ladies_and_gentlemen! :
    [the_clock, the_count, tick the_count, tick (tick the_count), tick (tick (tick the_count))].map how_many_holes
      = [1, 2, 3, 3, 3] := rfl

--| Two jars, each colored with the truth: one over nothing, one over thirteen.  The first is under the second.  Not back.  And the one way is a color.
theorem THEOREM15_the_argument_is_consistent_with_rfl :
      (Jar.color FACT.Truth the_apparent_difference_of_proposed_covariance ≤ Jar.color FACT.Truth the_apparent_difference_of_proposed_contravariance)
    ∧ (¬ Jar.color FACT.Truth the_apparent_difference_of_proposed_contravariance ≤ Jar.color FACT.Truth the_apparent_difference_of_proposed_covariance)
    ∧ (Jar.color the_one_way_as_a_fact the_apparent_difference_of_proposed_contravariance
        = Jar.color FACT.Truth the_apparent_difference_of_proposed_contravariance)
    ∧ (Jar.color the_one_way_as_a_fact the_apparent_difference_of_proposed_covariance
        ≤ Jar.color the_one_way_as_a_fact the_apparent_difference_of_proposed_contravariance) := by
  have the_one_way_on_the_areas : the_apparent_difference_of_proposed_covariance ≤ the_apparent_difference_of_proposed_contravariance := by
    show Area.le (Area.tree _) _; unfold Area.le; trivial
  have not_back_on_the_areas : ¬ the_apparent_difference_of_proposed_contravariance ≤ the_apparent_difference_of_proposed_covariance := by
    show ¬ Area.le (Area.dt _ _ _) (Area.tree _); unfold Area.le; exact id
  have colored : Jar.color the_one_way_as_a_fact the_apparent_difference_of_proposed_contravariance
      = Jar.color FACT.Truth the_apparent_difference_of_proposed_contravariance :=
    congrArg (fun a_fact => Jar.color a_fact the_apparent_difference_of_proposed_contravariance) the_one_way_is_the_truth
  refine ⟨⟨⟨rfl, rfl⟩, the_one_way_on_the_areas⟩, fun back => not_back_on_the_areas back.2, colored, ?_⟩
  exact ⟨⟨(using_a_bullshit_ruler _ _).2 (by decide), (using_a_bullshit_ruler _ _).2 (by decide)⟩, the_one_way_on_the_areas⟩

--| One fact for the color, two for the concept, three for the life debt.  Owe it again.  Three.  Again.  Three.
abbrev how_many_facts_in_the_jar (a_jar : Jar) := a_jar.classify.length

theorem THEOREM15_the_jars_ladies_and_gentlemen! :
    [Jar.color another_symbol_for_RFL_is (Area.tree FACT.Truth), the_concept, the_life_debt the_concept,
      the_life_debt (the_life_debt the_concept), the_life_debt (the_life_debt (the_life_debt the_concept))].map how_many_facts_in_the_jar
      = [1, 2, 3, 3, 3] := rfl

def what_is_in_the_jar: Jar → Rational
  | .color is_a_fact of_this_area => .number is_a_fact (a_demonstration_of_a_natural_number (the_number_on_the_area of_this_area)) (.zero is_a_fact)
  | .bang is_a_fact the_jar_before => .number is_a_fact (.zero is_a_fact) (what_is_in_the_jar the_jar_before)
  | .superposition is_a_fact this_jar that_jar =>
      .number is_a_fact (read_as_a_fraction (what_is_in_the_jar this_jar)).1 (what_is_in_the_jar that_jar)

def the_number_on_the_jar: Jar → Number
  | .color is_a_fact of_this_area => .one is_a_fact (the_number_on_the_area of_this_area)
  | .bang is_a_fact the_jar_before => .one is_a_fact (the_number_on_the_jar the_jar_before)
  | .superposition is_a_fact this_jar that_jar =>
      match is_a_fact.click with
      | isTrue _  => .one is_a_fact (the_number_on_the_jar this_jar)
      | isFalse _ => .one is_a_fact (the_number_on_the_jar that_jar)

--| What is in the jar, read as pairs: at every layer, the fraction.  Then Lean counts each pair.
def read_as_pairs : Rational → List (Natural × Natural)
  | .zero _ => []
  | .number is_a_fact a_fraction the_rest => read_as_a_fraction (.number is_a_fact a_fraction the_rest) :: read_as_pairs the_rest

abbrev lean_counts_the_pairs (a_jar : Jar) : List (Nat × Nat) :=
  (read_as_pairs (what_is_in_the_jar a_jar)).map (fun (this, that) => (lean_counts_the_facts this, lean_counts_the_facts that))

--| One pair for the color.  Two for the concept.  Three for the life debt, and three again, and again.  The two colored jars: one over one, seven over seven.
theorem THEOREM15_the_pairs_in_the_jars_ladies_and_gentlemen! :
      ([Jar.color another_symbol_for_RFL_is (Area.tree FACT.Truth), the_concept, the_life_debt the_concept,
          the_life_debt (the_life_debt the_concept), the_life_debt (the_life_debt (the_life_debt the_concept))].map lean_counts_the_pairs
        = [[(1, 1)], [(1, 0), (1, 1)], [(1, 0), (1, 0), (1, 1)], [(1, 0), (1, 0), (1, 1)], [(1, 0), (1, 0), (1, 1)]])
    ∧ ([Jar.color FACT.Truth the_apparent_difference_of_proposed_covariance,
          Jar.color FACT.Truth the_apparent_difference_of_proposed_contravariance].map lean_counts_the_pairs
        = [[(1, 1)], [(7, 7)]]) :=
  ⟨rfl, rfl⟩

def the_two_sides_of_it: Equivalation → (Number × Number)
  | .physics is_a_fact in_a_jar => (.zero is_a_fact, the_number_on_the_jar in_a_jar)
  | .zero_like is_a_fact what_is_under => (.one is_a_fact (the_two_sides_of_it what_is_under).1, (the_two_sides_of_it what_is_under).2)
  | .one_like _ on_this_side on_that_side => ((the_two_sides_of_it on_this_side).2, (the_two_sides_of_it on_that_side).2)

--| The two sides, counted.  The zero: two against four.  The one: four against four.  Tock: three against four.  Tock: four.  Tock: three.  It never settles; it swings.
abbrev lean_counts_the_sides (a_relation : Equivalation) : Nat × Nat :=
  ((the_two_sides_of_it a_relation).1.peano.length, (the_two_sides_of_it a_relation).2.peano.length)

theorem THEOREM16_mapping_the_relation :
    [the_zero, the_one, tock the_one, tock (tock the_one), tock (tock (tock the_one))].map lean_counts_the_sides
      = [(2, 4), (4, 4), (3, 4), (4, 4), (3, 4)] := rfl

def what_the_encoding_does_to_it: Encoding → (Number × Number) → (Number × Number)
  | .boot is_a_fact about_this, handed_in => (.one is_a_fact handed_in.1, (the_two_sides_of_it about_this).2)
  | .zero is_a_fact about_this and_then, handed_in =>
      what_the_encoding_does_to_it and_then (.one is_a_fact handed_in.1, (the_two_sides_of_it about_this).2)
  | .one is_a_fact about_this about_that on_this_side on_that_side, handed_in =>
      ((what_the_encoding_does_to_it on_this_side (.one is_a_fact handed_in.1, (the_two_sides_of_it about_this).2)).1,
       (what_the_encoding_does_to_it on_that_side (.one is_a_fact handed_in.1, (the_two_sides_of_it about_that).2)).2)

--| Hand the encoding the two sides of a relation and count what comes back.  The boot cell adds one on the left.  The opcodes add two, and running them adds nothing more.
abbrev lean_counts_the_encoding (handed_in : Equivalation) (an_encoding : Encoding) : Nat × Nat :=
  ((what_the_encoding_does_to_it an_encoding (the_two_sides_of_it handed_in)).1.peano.length,
   (what_the_encoding_does_to_it an_encoding (the_two_sides_of_it handed_in)).2.peano.length)

theorem THEOREM17_mapping_the_encoding :
      ([Encoding.boot another_symbol_for_RFL_is the_zero, the_opcodes, run the_opcodes, run (run the_opcodes), run (run (run the_opcodes))].map
          (lean_counts_the_encoding the_zero)
        = [(3, 4), (4, 4), (4, 4), (4, 4), (4, 4)])
    ∧ ([Encoding.boot another_symbol_for_RFL_is the_zero, the_opcodes, run the_opcodes, run (run the_opcodes), run (run (run the_opcodes))].map
          (lean_counts_the_encoding the_one)
        = [(5, 4), (6, 4), (6, 4), (6, 4), (6, 4)]) :=
  ⟨rfl, rfl⟩

def compiled_on_the_one_way (is_a_fact : FACT) : FACT :=
  { truth := is_a_fact.truth ∧ the_one_way_as_a_fact.truth, click := @instDecidableAnd _ _ is_a_fact.click the_one_way_as_a_fact.click }

def executed_against_the_one_way (is_a_fact : FACT) : FACT :=
  { truth := is_a_fact.truth ∧ (the_opposite_of the_one_way_as_a_fact).truth
    click := @instDecidableAnd _ _ is_a_fact.click (the_opposite_of the_one_way_as_a_fact).click }

def this_means_that : Abstraction → Number
  | .satire_about is_a_fact => .zero is_a_fact
  | .compile is_a_fact _ and_then => .one (compiled_on_the_one_way is_a_fact) (this_means_that and_then)
  | .execute is_a_fact _ and_then => .one (executed_against_the_one_way is_a_fact) (this_means_that and_then)

def this_doesnt_mean_that : Abstraction → Number
  | .satire_about is_a_fact => .zero is_a_fact
  | .compile is_a_fact _ and_then => .one (executed_against_the_one_way is_a_fact) (this_means_that and_then)
  | .execute is_a_fact _ and_then => .one (compiled_on_the_one_way is_a_fact) (this_means_that and_then)


abbrev lean_counts_the_abstraction (an_abstraction : Abstraction) : Nat := (this_means_that an_abstraction).peano.length

--| This means that: a compile is its fact, an execute is false.  This doesn't mean that: the other way round.  Read the chain both ways.
theorem THEOREM18_the_device_means_that :
      (∀ is_a_fact : FACT, compiled_on_the_one_way is_a_fact = is_a_fact)
    ∧ (∀ is_a_fact : FACT, executed_against_the_one_way is_a_fact ≠ FACT.Truth)
    ∧ (∀ (is_a_fact : FACT) (an_encoding : Encoding) (and_then : Abstraction),
        this_means_that (Abstraction.compile is_a_fact an_encoding and_then) = Number.one is_a_fact (this_means_that and_then))
    ∧ (∀ (is_a_fact : FACT) (an_encoding : Encoding) (and_then : Abstraction),
        this_means_that (Abstraction.execute is_a_fact an_encoding and_then) = Number.one (executed_against_the_one_way is_a_fact) (this_means_that and_then))
    ∧ (∀ (is_a_fact : FACT) (an_encoding : Encoding) (and_then : Abstraction),
        this_doesnt_mean_that (Abstraction.compile is_a_fact an_encoding and_then) = this_means_that (Abstraction.execute is_a_fact an_encoding and_then))
    ∧ (∀ (is_a_fact : FACT) (an_encoding : Encoding) (and_then : Abstraction),
        this_doesnt_mean_that (Abstraction.execute is_a_fact an_encoding and_then) = this_means_that (Abstraction.compile is_a_fact an_encoding and_then))
    ∧ (∀ an_abstraction : Abstraction, lean_counts_the_abstraction an_abstraction = lean_counts_the_abstraction (stands_for an_abstraction))
    ∧ ([the_monad,
        Abstraction.compile FACT.Truth the_opcodes the_monad,
        Abstraction.execute FACT.Truth the_opcodes (Abstraction.compile FACT.Truth the_opcodes the_monad),
        Abstraction.compile FACT.Truth the_opcodes (Abstraction.execute FACT.Truth the_opcodes (Abstraction.compile FACT.Truth the_opcodes the_monad)),
        Abstraction.execute FACT.Truth the_opcodes
          (Abstraction.compile FACT.Truth the_opcodes (Abstraction.execute FACT.Truth the_opcodes (Abstraction.compile FACT.Truth the_opcodes the_monad)))
       ].map lean_counts_the_abstraction = [1, 2, 3, 4, 5])
    ∧ ((this_means_that (Abstraction.execute FACT.Truth the_opcodes (Abstraction.compile FACT.Truth the_opcodes the_monad))).peano
        = [executed_against_the_one_way FACT.Truth, FACT.Truth, FACT.Truth])
    ∧ ((this_doesnt_mean_that (Abstraction.execute FACT.Truth the_opcodes (Abstraction.compile FACT.Truth the_opcodes the_monad))).peano
        = [FACT.Truth, FACT.Truth, FACT.Truth]) := by
  have the_one_way_holds : the_one_way_as_a_fact.truth := (using_a_bullshit_ruler _ _).2 (by decide)
  have not_the_other_way : ¬ (the_opposite_of the_one_way_as_a_fact).truth :=
    fun the_other_way => (the_opposite_holds_just_when_the_fact_does_not _).1 the_other_way the_one_way_holds
  have compiled_is_the_fact : ∀ is_a_fact : FACT, compiled_on_the_one_way is_a_fact = is_a_fact := fun is_a_fact =>
    two_facts_with_one_truth_are_one_fact _ _ (propext ⟨fun both => both.1, fun it_holds => ⟨it_holds, the_one_way_holds⟩⟩)
  refine ⟨compiled_is_the_fact,
    fun is_a_fact it_is_the_truth => not_the_other_way (show (executed_against_the_one_way is_a_fact).truth by rw [it_is_the_truth]; trivial).2,
    ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, rfl, ?_, ?_⟩
  · intro is_a_fact _ _; show Number.one (compiled_on_the_one_way is_a_fact) _ = _; rw [compiled_is_the_fact]
  · intro _ _ _; rfl
  · show executed_against_the_one_way FACT.Truth :: compiled_on_the_one_way FACT.Truth :: [FACT.Truth] = _
    rw [compiled_is_the_fact]
  · show compiled_on_the_one_way FACT.Truth :: compiled_on_the_one_way FACT.Truth :: [FACT.Truth] = _
    rw [compiled_is_the_fact]

def this_also_means_that : Abstraction → List FACT
  | .satire_about is_a_fact => [is_a_fact]
  | .compile is_a_fact _ and_then => is_a_fact :: this_also_means_that and_then
  | .execute is_a_fact _ and_then => is_a_fact :: this_also_means_that and_then

--| A fact is a proposition with its click.  Read the click and there are two facts: the truth, and the way back.
def the_proposition_of (a_fact : FACT) : Prop := a_fact.truth

theorem there_are_two_facts : ∀ a_fact : FACT,
    a_fact = FACT.Truth ∨ a_fact = the_opposite_of the_one_way_as_a_fact := by
  intro a_fact
  have the_one_way_holds : the_one_way_as_a_fact.truth := (using_a_bullshit_ruler _ _).2 (by decide)
  have not_the_other_way : ¬ (the_opposite_of the_one_way_as_a_fact).truth :=
    fun the_other_way => (the_opposite_holds_just_when_the_fact_does_not _).1 the_other_way the_one_way_holds
  cases the_click : a_fact.click with
  | isTrue it_holds => exact Or.inl (two_facts_with_one_truth_are_one_fact _ _ (propext ⟨fun _ => by trivial, fun _ => it_holds⟩))
  | isFalse it_does_not => exact Or.inr (two_facts_with_one_truth_are_one_fact _ _ (propext ⟨fun h => absurd h it_does_not, fun h => absurd h not_the_other_way⟩))

theorem the_proposition_of_the_two : the_proposition_of FACT.Truth ∧ ¬ the_proposition_of (the_opposite_of the_one_way_as_a_fact) :=
  ⟨by trivial, fun the_other_way => (the_opposite_holds_just_when_the_fact_does_not _).1 the_other_way ((using_a_bullshit_ruler _ _).2 (by decide))⟩

theorem a_fact_is_its_proposition_with_a_click : ∀ a_fact : FACT, (the_proposition_of a_fact ∧ a_fact = FACT.Truth) ∨ (¬ the_proposition_of a_fact ∧ a_fact = the_opposite_of the_one_way_as_a_fact) := by
  intro a_fact
  rcases there_are_two_facts a_fact with the_truth | the_way_back
  · exact Or.inl ⟨the_truth ▸ (by trivial), the_truth⟩
  · exact Or.inr ⟨the_way_back ▸ the_proposition_of_the_two.2, the_way_back⟩

def that_means_this : Number → Abstraction
  | .zero is_a_fact => .satire_about is_a_fact
  | .one is_a_fact what_is_under => .compile is_a_fact δδxᵢ (that_means_this what_is_under)

def pc_load_ltr : List FACT → Abstraction
  | [] => carefully_chosen_variable_names
  | [the_last_fact] => .satire_about the_last_fact
  | the_first :: the_next :: the_rest_of_them => .compile the_first δδxᵢ (pc_load_ltr (the_next :: the_rest_of_them))

def the_addition_subroutine_pointer : Sum → Number
  | .zero _ of_this_area => the_number_on_the_area of_this_area
  | .add is_a_fact of_this_area _ _ => .one is_a_fact (the_number_on_the_area of_this_area)

def the_addition_subroutine : Sum → (Number × Number) → Number
  | .zero _ _, (this, _) => this
  | .add _ _ _ _, (this, .zero _) => this
  | .add _ _ _ and_then, (this, .one is_a_fact that) => .one is_a_fact (the_addition_subroutine and_then (this, that))

abbrev lean_counts_the_ones (a_number : Number) : Nat := lean_counts_the_facts (a_demonstration_of_a_natural_number a_number)
abbrev laid_in_truth (the_tape : List FACT) : Number := this_means_that (pc_load_ltr the_tape)

theorem with_enough_beneath_it_adds : ∀ that : Number, ∃ a_sum : Sum, ∀ this : Number,
    lean_counts_the_ones (the_addition_subroutine a_sum (this, that)) = lean_counts_the_ones this + lean_counts_the_ones that
  | .zero _ => ⟨.zero True (Area.tree FACT.Truth), fun _ => rfl⟩
  | .one _ that =>
      match with_enough_beneath_it_adds that with
      | ⟨a_sum, it_adds⟩ => ⟨.add FACT.Truth (Area.tree FACT.Truth) (Area.tree FACT.Truth) a_sum, fun this => congrArg (· + 1) (it_adds this)⟩

--| On the seed it goes up by one.  Every add puts the seed back underneath.  Lay enough beneath it and it adds.
theorem THEOREM19_the_addition_subroutine :
      ([the_sum, add the_sum, add (add the_sum), add (add (add the_sum))].map fun a_sum =>
          lean_counts_the_ones (the_addition_subroutine a_sum
            (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth], laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth])))
        = [2, 3, 3, 3]
    ∧ (∀ (a_sum : Sum) (this : Number) (is_a_fact : FACT), the_addition_subroutine a_sum (this, .zero is_a_fact) = this)
    ∧ (∀ (is_a_fact : FACT) (an_area another_area : Area) (and_then : Sum) (this that : Number) (another_fact : FACT),
        the_addition_subroutine (.add is_a_fact an_area another_area and_then) (this, .one another_fact that)
          = .one another_fact (the_addition_subroutine and_then (this, that)))
    ∧ (∀ that : Number, ∃ a_sum : Sum, ∀ this : Number,
        lean_counts_the_ones (the_addition_subroutine a_sum (this, that)) = lean_counts_the_ones this + lean_counts_the_ones that) :=
  ⟨rfl, fun a_sum _ _ => by cases a_sum <;> rfl, fun _ _ _ _ _ _ _ => rfl, with_enough_beneath_it_adds⟩

def the_multiplication_subroutine_pointer : Product → Number
  | .origin is_a_fact => .zero is_a_fact
  | .one _ of_this_sum => the_addition_subroutine_pointer of_this_sum
  | .mul is_a_fact of_this_sum _ _ => .one is_a_fact (the_addition_subroutine_pointer of_this_sum)

def the_multiplication_subroutine : Product → (Number × Number) → Number
  | .origin is_a_fact, _ => .zero is_a_fact
  | .one _ _, (this, _) => this
  | .mul _ _ _ _, (_, .zero is_a_fact) => .zero is_a_fact
  | .mul _ of_this_sum _ and_then, (this, .one _ that) =>
      the_addition_subroutine of_this_sum (the_multiplication_subroutine and_then (this, that), this)

theorem with_enough_beneath_it_multiplies : ∀ this that : Number, ∃ a_product : Product,
    lean_counts_the_ones (the_multiplication_subroutine a_product (this, that)) = lean_counts_the_ones this * lean_counts_the_ones that := by
  intro this that
  obtain ⟨a_sum, it_adds⟩ := with_enough_beneath_it_adds this
  induction that with
  | zero _ => exact ⟨.mul FACT.Truth a_sum a_sum (Product.origin FACT.Truth), rfl⟩
  | one _ that it_multiplies =>
      obtain ⟨a_product, it_multiplies⟩ := it_multiplies
      exact ⟨.mul FACT.Truth a_sum a_sum a_product, by
        show lean_counts_the_ones (the_addition_subroutine a_sum (the_multiplication_subroutine a_product (this, that), this)) = _
        rw [it_adds, it_multiplies]; rfl⟩

--| Times nothing is nothing.  Times one more is the addition subroutine once more.  Lay enough beneath it and it multiplies.
theorem THEOREM20_the_multiplication_subroutine :
      ([the_product, multiply the_product, multiply (multiply the_product), multiply (multiply (multiply the_product))].map fun a_product =>
          lean_counts_the_ones (the_multiplication_subroutine a_product
            (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth], laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth])))
        = [0, 2, 2, 2]
    ∧ (∀ (is_a_fact : FACT) (this_sum that_sum : Sum) (and_then : Product) (this : Number) (another_fact : FACT),
        the_multiplication_subroutine (.mul is_a_fact this_sum that_sum and_then) (this, .zero another_fact) = .zero another_fact)
    ∧ (∀ (is_a_fact : FACT) (this_sum that_sum : Sum) (and_then : Product) (this that : Number) (another_fact : FACT),
        the_multiplication_subroutine (.mul is_a_fact this_sum that_sum and_then) (this, .one another_fact that)
          = the_addition_subroutine this_sum (the_multiplication_subroutine and_then (this, that), this))
    ∧ (∀ this that : Number, ∃ a_product : Product,
        lean_counts_the_ones (the_multiplication_subroutine a_product (this, that)) = lean_counts_the_ones this * lean_counts_the_ones that) :=
  ⟨rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, with_enough_beneath_it_multiplies⟩

def the_orthogonalization_subroutine_pointer : Basis → Number
  | .null_space is_a_fact => .zero is_a_fact
  | .origin _ of_this_product => the_multiplication_subroutine_pointer of_this_product
  | .basis is_a_fact of_this_product _ _ => .one is_a_fact (the_multiplication_subroutine_pointer of_this_product)

def the_orthogonalization_subroutine : Basis → (Number × Number) → (Number × Number)
  | .basis _ _ _ and_then, (.one _ this, .one _ that) => the_orthogonalization_subroutine and_then (this, that)
  | _, handed_in => handed_in

theorem with_enough_beneath_it_peels : ∀ that : Number, ∃ a_basis : Basis, ∀ this : Number,
      lean_counts_the_ones (the_orthogonalization_subroutine a_basis (this, that)).1 = lean_counts_the_ones this - lean_counts_the_ones that
    ∧ lean_counts_the_ones (the_orthogonalization_subroutine a_basis (this, that)).2 = lean_counts_the_ones that - lean_counts_the_ones this
  | .zero _ => ⟨.null_space FACT.Truth, fun _ => ⟨rfl, (Nat.zero_sub _).symm⟩⟩
  | .one _ that =>
      match with_enough_beneath_it_peels that with
      | ⟨a_basis, it_peels⟩ =>
          ⟨.basis FACT.Truth (Product.origin FACT.Truth) (Product.origin FACT.Truth) a_basis, fun this =>
            match this with
            | .zero _ => ⟨(Nat.zero_sub _).symm, rfl⟩
            | .one _ this => ⟨(it_peels this).1.trans (Nat.add_sub_add_right _ 1 _).symm, (it_peels this).2.trans (Nat.add_sub_add_right _ 1 _).symm⟩⟩

--| Nothing is peeled off the null space.  A one comes off each side together, and the facts on them go with it.  Lay enough beneath it and it takes the less from the more, both ways.
theorem THEOREM21_the_orthogonalization_subroutine :
      ([the_span, jump the_span, jump (jump the_span)].map fun a_basis =>
          ((lean_counts_the_ones (the_orthogonalization_subroutine a_basis
              (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth], laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])).1),
           (lean_counts_the_ones (the_orthogonalization_subroutine a_basis
              (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth], laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])).2)))
        = [(3, 2), (3, 2), (3, 2)]
    ∧ (∀ (a_basis : Basis) (this : Number) (is_a_fact : FACT),
        the_orthogonalization_subroutine a_basis (this, .zero is_a_fact) = (this, .zero is_a_fact))
    ∧ (∀ (a_basis : Basis) (is_a_fact : FACT) (that : Number),
        the_orthogonalization_subroutine a_basis (.zero is_a_fact, that) = (.zero is_a_fact, that))
    ∧ (∀ (is_a_fact : FACT) (this_product that_product : Product) (and_then : Basis) (this_fact that_fact : FACT) (this that : Number),
        the_orthogonalization_subroutine (.basis is_a_fact this_product that_product and_then) (.one this_fact this, .one that_fact that)
          = the_orthogonalization_subroutine and_then (this, that))
    ∧ (∀ that : Number, ∃ a_basis : Basis, ∀ this : Number,
          lean_counts_the_ones (the_orthogonalization_subroutine a_basis (this, that)).1 = lean_counts_the_ones this - lean_counts_the_ones that
        ∧ lean_counts_the_ones (the_orthogonalization_subroutine a_basis (this, that)).2 = lean_counts_the_ones that - lean_counts_the_ones this) :=
  ⟨rfl, fun a_basis this _ => by cases a_basis <;> cases this <;> rfl, fun a_basis _ that => by cases a_basis <;> cases that <;> rfl,
   fun _ _ _ _ _ _ _ _ => rfl, with_enough_beneath_it_peels⟩

def the_decomposition_subroutine_pointer : Polynomial → Number
  | .constant is_a_fact => .zero is_a_fact
  | .monomial _ of_this_basis => the_orthogonalization_subroutine_pointer of_this_basis
  | .factor is_a_fact of_this_basis _ _ => .one is_a_fact (the_orthogonalization_subroutine_pointer of_this_basis)

def the_decomposition_subroutine : Polynomial → (Number × Number) → (Number × Number)
  | .constant is_a_fact, (this, _) => (.zero is_a_fact, this)
  | .monomial _ of_this_basis, handed_in => the_orthogonalization_subroutine of_this_basis handed_in
  | .factor is_a_fact of_this_basis _ and_then, (this, that) =>
      match the_orthogonalization_subroutine of_this_basis (this, that) with
      | (what_is_left, .zero _) =>
          (.one is_a_fact (the_decomposition_subroutine and_then (what_is_left, that)).1,
           (the_decomposition_subroutine and_then (what_is_left, that)).2)
      | (_, .one _ _) => (.zero is_a_fact, this)

theorem no_ones_is_a_zero : ∀ a_number : Number, lean_counts_the_ones a_number = 0 → ∃ is_a_fact : FACT, a_number = .zero is_a_fact
  | .zero is_a_fact, _ => ⟨is_a_fact, rfl⟩
  | .one _ _, it_has_some => absurd it_has_some (Nat.succ_ne_zero _)

theorem with_enough_beneath_it_divides : ∀ that : Number, 0 < lean_counts_the_ones that → ∀ this : Number,
    ∃ a_polynomial : Polynomial, ∀ what_is_left : Number, lean_counts_the_ones what_is_left ≤ lean_counts_the_ones this →
        lean_counts_the_ones (the_decomposition_subroutine a_polynomial (what_is_left, that)).1
          = lean_counts_the_ones what_is_left / lean_counts_the_ones that
      ∧ lean_counts_the_ones (the_decomposition_subroutine a_polynomial (what_is_left, that)).2
          = lean_counts_the_ones what_is_left % lean_counts_the_ones that := by
  intro that some_of_that this
  obtain ⟨a_basis, it_peels⟩ := with_enough_beneath_it_peels that
  induction this with
  | zero _ =>
      refine ⟨.constant FACT.Truth, fun what_is_left no_more => ?_⟩
      have none_of_it : lean_counts_the_ones what_is_left = 0 := Nat.eq_zero_of_le_zero no_more
      refine ⟨?_, ?_⟩
      · show 0 = _; rw [none_of_it, Nat.zero_div]
      · show lean_counts_the_ones what_is_left = _; rw [none_of_it, Nat.zero_mod]
  | one _ this it_divides =>
      obtain ⟨a_polynomial, it_divides⟩ := it_divides
      refine ⟨.factor FACT.Truth a_basis a_basis a_polynomial, fun what_is_left no_more => ?_⟩
      obtain ⟨peeled, unpeeled⟩ := it_peels what_is_left
      unfold the_decomposition_subroutine
      rcases on_the_two_sides : the_orthogonalization_subroutine a_basis (what_is_left, that) with ⟨less, rest⟩
      rw [on_the_two_sides] at peeled unpeeled
      cases Nat.lt_or_ge (lean_counts_the_ones what_is_left) (lean_counts_the_ones that) with
      | inl it_does_not_go =>
          cases rest with
          | zero _ => exact absurd unpeeled.symm (by show ¬ (_ = 0); omega)
          | one _ _ =>
              refine ⟨?_, ?_⟩
              · show 0 = _; rw [Nat.div_eq_of_lt it_does_not_go]
              · show lean_counts_the_ones what_is_left = _; rw [Nat.mod_eq_of_lt it_does_not_go]
      | inr it_goes =>
          cases rest with
          | one _ _ => exact absurd unpeeled (by show ¬ (_ + 1 = _); omega)
          | zero _ =>
              have less_is_enough : lean_counts_the_ones less ≤ lean_counts_the_ones this := by
                have peeled_off : lean_counts_the_ones less = lean_counts_the_ones what_is_left - lean_counts_the_ones that := peeled
                have no_more_than : lean_counts_the_ones what_is_left ≤ lean_counts_the_ones this + 1 := no_more
                omega
              have peeled_off : lean_counts_the_ones less = lean_counts_the_ones what_is_left - lean_counts_the_ones that := peeled
              obtain ⟨as_often, what_remains⟩ := it_divides less less_is_enough
              refine ⟨?_, ?_⟩
              · show lean_counts_the_ones (the_decomposition_subroutine a_polynomial (less, that)).1 + 1 = _
                rw [as_often, Nat.div_eq_sub_div some_of_that it_goes, ← peeled_off]
              · show lean_counts_the_ones (the_decomposition_subroutine a_polynomial (less, that)).2 = _
                rw [what_remains, Nat.mod_eq_sub_mod it_goes, ← peeled_off]

--| On the seed the divisor never goes in: the span is the null space and nothing is peeled.  Lay enough beneath it and it divides, with less than the divisor left.
theorem THEOREM22_the_decomposition_subroutine :
      ([the_label, shift the_label, shift (shift the_label)].map fun a_polynomial =>
          ((lean_counts_the_ones (the_decomposition_subroutine a_polynomial
              (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth],
               laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])).1),
           (lean_counts_the_ones (the_decomposition_subroutine a_polynomial
              (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth],
               laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])).2)))
        = [(7, 2), (0, 7), (0, 7)]
    ∧ (∀ (is_a_fact : FACT) (this that : Number), the_decomposition_subroutine (.constant is_a_fact) (this, that) = (.zero is_a_fact, this))
    ∧ (∀ that : Number, 0 < lean_counts_the_ones that → ∀ this : Number, ∃ a_polynomial : Polynomial,
          lean_counts_the_ones (the_decomposition_subroutine a_polynomial (this, that)).1 = lean_counts_the_ones this / lean_counts_the_ones that
        ∧ lean_counts_the_ones (the_decomposition_subroutine a_polynomial (this, that)).2 = lean_counts_the_ones this % lean_counts_the_ones that
        ∧ lean_counts_the_ones (the_decomposition_subroutine a_polynomial (this, that)).2 < lean_counts_the_ones that) := by
  refine ⟨rfl, fun _ _ _ => rfl, fun that some_of_that this => ?_⟩
  obtain ⟨a_polynomial, it_divides⟩ := with_enough_beneath_it_divides that some_of_that this
  obtain ⟨as_often, what_remains⟩ := it_divides this (Nat.le_refl _)
  exact ⟨a_polynomial, as_often, what_remains, what_remains ▸ Nat.mod_lt _ some_of_that⟩

def the_evaluation_subroutine_pointer : Spline → Number
  | .observation _ => .zero FACT.Truth
  | .knot _ of_this_polynomial _ => the_decomposition_subroutine_pointer of_this_polynomial
  | .interpolant is_a_fact of_this_polynomial _ _ _ => .one is_a_fact (the_decomposition_subroutine_pointer of_this_polynomial)

def the_evaluation_subroutine : Spline → (Number × Number) → (Number × Number) → Number
  | .observation _, _, (the_value_so_far, _) => the_value_so_far
  | .knot _ of_this_polynomial and_then, here, the_value =>
      the_evaluation_subroutine and_then here (the_decomposition_subroutine of_this_polynomial the_value)
  | .interpolant _ of_this_polynomial of_that_polynomial on_this_side on_that_side, here, the_value =>
      match (the_decomposition_subroutine of_this_polynomial here).2 with
      | .zero _  => the_evaluation_subroutine on_this_side (the_decomposition_subroutine of_this_polynomial here) the_value
      | .one _ _ => the_evaluation_subroutine on_that_side (the_decomposition_subroutine of_that_polynomial here) the_value

--| An observation is the value so far.  A knot divides the value.  An interpolant asks whether here divides, and goes this side if it does, that side if not.
theorem THEOREM23_the_evaluation_subroutine :
      ([the_guess, reticulate the_guess, reticulate (reticulate the_guess)].map fun a_spline =>
          lean_counts_the_ones (the_evaluation_subroutine a_spline
            (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth],
             laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])
            (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth],
             laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])))
        = [7, 7, 7]
    ∧ (∀ (it_is_said : Prop) (here the_value : Number × Number), the_evaluation_subroutine (.observation it_is_said) here the_value = the_value.1)
    ∧ (∀ (it_is_said : Prop) (a_polynomial : Polynomial) (and_then : Spline) (here the_value : Number × Number),
        the_evaluation_subroutine (.knot it_is_said a_polynomial and_then) here the_value
          = the_evaluation_subroutine and_then here (the_decomposition_subroutine a_polynomial the_value))
    ∧ (∀ (is_a_fact : FACT) (this_polynomial that_polynomial : Polynomial) (on_this_side on_that_side : Spline) (here the_value : Number × Number)
          (another_fact : FACT),
        (the_decomposition_subroutine this_polynomial here).2 = .zero another_fact →
        the_evaluation_subroutine (.interpolant is_a_fact this_polynomial that_polynomial on_this_side on_that_side) here the_value
          = the_evaluation_subroutine on_this_side (the_decomposition_subroutine this_polynomial here) the_value)
    ∧ (∀ (is_a_fact : FACT) (this_polynomial that_polynomial : Polynomial) (on_this_side on_that_side : Spline) (here the_value : Number × Number)
          (another_fact : FACT) (what_remains : Number),
        (the_decomposition_subroutine this_polynomial here).2 = .one another_fact what_remains →
        the_evaluation_subroutine (.interpolant is_a_fact this_polynomial that_polynomial on_this_side on_that_side) here the_value
          = the_evaluation_subroutine on_that_side (the_decomposition_subroutine that_polynomial here) the_value) :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ it_divides => by simp only [the_evaluation_subroutine, it_divides],
   fun _ _ _ _ _ _ _ _ _ it_does_not => by simp only [the_evaluation_subroutine, it_does_not]⟩

def the_scanner_pointer : Diatribe → Number
  | .religion _ => .zero FACT.Truth
  | .speculation _ of_this_spline _ => the_evaluation_subroutine_pointer of_this_spline
  | .rant _ of_this_spline _ _ => the_evaluation_subroutine_pointer of_this_spline

def the_scanner : Diatribe → List FACT → (Number × Number) → (Number × Number) → Number
  | .religion _, _, _, (the_value_so_far, _) => the_value_so_far
  | .speculation _ of_this_spline and_then, the_tape, here, the_value =>
      the_scanner and_then the_tape here (the_evaluation_subroutine of_this_spline here the_value, the_value.2)
  | .rant _ of_this_spline _ _, [], here, the_value => the_evaluation_subroutine of_this_spline here the_value
  | .rant _ of_this_spline on_this_side on_that_side, is_read :: the_rest_of_the_tape, here, the_value =>
      match is_read.click with
      | isTrue _  => the_scanner on_this_side the_rest_of_the_tape here (the_evaluation_subroutine of_this_spline here the_value, the_value.2)
      | isFalse _ => the_scanner on_that_side the_rest_of_the_tape here (the_evaluation_subroutine of_this_spline here the_value, the_value.2)

--| A religion reads nothing.  A rant reads a fact off the tape, and the fact's own click picks the side.
theorem THEOREM24_the_scanner :
      ([the_dogma, gate_keep the_dogma, gate_keep (gate_keep the_dogma)].map fun a_diatribe =>
          lean_counts_the_ones (the_scanner a_diatribe [FACT.Truth]
            (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth],
             laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])
            (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth],
             laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])))
        = [7, 7, 7]
    ∧ (∀ (it_is_said : Prop) (the_tape : List FACT) (here the_value : Number × Number),
        the_scanner (.religion it_is_said) the_tape here the_value = the_value.1)
    ∧ (∀ (it_is_said : Prop) (a_spline : Spline) (on_this_side on_that_side : Diatribe) (is_read : FACT) (the_rest_of_the_tape : List FACT)
          (here the_value : Number × Number),
        is_read.truth →
        the_scanner (.rant it_is_said a_spline on_this_side on_that_side) (is_read :: the_rest_of_the_tape) here the_value
          = the_scanner on_this_side the_rest_of_the_tape here (the_evaluation_subroutine a_spline here the_value, the_value.2))
    ∧ (∀ (it_is_said : Prop) (a_spline : Spline) (on_this_side on_that_side : Diatribe) (is_read : FACT) (the_rest_of_the_tape : List FACT)
          (here the_value : Number × Number),
        ¬ is_read.truth →
        the_scanner (.rant it_is_said a_spline on_this_side on_that_side) (is_read :: the_rest_of_the_tape) here the_value
          = the_scanner on_that_side the_rest_of_the_tape here (the_evaluation_subroutine a_spline here the_value, the_value.2)) := by
  refine ⟨rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro _ _ _ _ is_read _ _ _ it_holds
    cases is_read with
    | mk _ the_click =>
        cases the_click with
        | isTrue _ => rfl
        | isFalse it_does_not => exact absurd it_holds it_does_not
  · intro _ _ _ _ is_read _ _ _ it_does_not
    cases is_read with
    | mk _ the_click =>
        cases the_click with
        | isTrue it_holds => exact absurd it_holds it_does_not
        | isFalse _ => rfl

def the_parser_pointer : Cult → Number
  | .inside_joke _ => .zero FACT.Truth
  | .pythagoras _ of_this_diatribe _ => the_scanner_pointer of_this_diatribe
  | .triangles _ of_this_diatribe is_a_fact _ _ => .one is_a_fact (the_scanner_pointer of_this_diatribe)

def the_parser : Cult → List FACT → (Number × Number) → (Number × Number) → Number
  | .inside_joke _, _, _, (the_value_so_far, _) => the_value_so_far
  | .pythagoras _ of_this_diatribe and_then, the_tape, here, the_value =>
      the_parser and_then the_tape here (the_scanner of_this_diatribe the_tape here the_value, the_value.2)
  | .triangles _ of_this_diatribe is_a_fact on_this_side on_that_side, the_tape, here, the_value =>
      match is_a_fact.click with
      | isTrue _  => .one is_a_fact (the_parser on_this_side the_tape here (the_scanner of_this_diatribe the_tape here the_value, the_value.2))
      | isFalse _ => .one is_a_fact (the_parser on_that_side the_tape here (the_scanner of_this_diatribe the_tape here the_value, the_value.2))

--| An inside joke reads nothing.  A triangle lays a one, whichever way its fact clicks.
theorem THEOREM25_the_parser :
      ([the_sacred_texts, initiate the_sacred_texts, initiate (initiate the_sacred_texts)].map fun a_cult =>
          lean_counts_the_ones (the_parser a_cult [FACT.Truth]
            (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth],
             laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])
            (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth],
             laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])))
        = [7, 8, 8]
    ∧ (∀ (it_is_said : Prop) (the_tape : List FACT) (here the_value : Number × Number),
        the_parser (.inside_joke it_is_said) the_tape here the_value = the_value.1)
    ∧ (∀ (it_is_said : Prop) (a_diatribe : Diatribe) (is_a_fact : FACT) (on_this_side on_that_side : Cult) (the_tape : List FACT)
          (here the_value : Number × Number),
        ∃ what_is_under : Number,
          the_parser (.triangles it_is_said a_diatribe is_a_fact on_this_side on_that_side) the_tape here the_value = .one is_a_fact what_is_under) := by
  refine ⟨rfl, fun _ _ _ _ => rfl, ?_⟩
  intro _ _ is_a_fact _ _ _ _ _
  cases is_a_fact with
  | mk _ the_click => cases the_click <;> exact ⟨_, rfl⟩

def the_grammar_pointer : Science → Number
  | .repeatable _ => .zero FACT.Truth
  | .hypothesis _ of_this_cult => the_parser_pointer of_this_cult
  | .theory _ of_this_cult is_a_fact _ => .one is_a_fact (the_parser_pointer of_this_cult)

def the_grammar : Science → List FACT → (Number × Number) → (Number × Number) → Number
  | .repeatable _, _, _, (the_value_so_far, _) => the_value_so_far
  | .hypothesis _ of_this_cult, the_tape, here, the_value => the_parser of_this_cult the_tape here the_value
  | .theory _ of_this_cult is_a_fact and_then, the_tape, here, the_value =>
      match is_a_fact.click with
      | isTrue _  => .one is_a_fact (the_parser of_this_cult the_tape here the_value)
      | isFalse _ => the_grammar and_then the_tape here the_value

--| A repeatable reads nothing.  A hypothesis is parsed.  A theory whose fact clicks is parsed with a one on top; one that does not is passed over.
theorem THEOREM26_the_grammar :
      ([the_learning_invariant, the_scientific_invariant, touch_the_stove the_learning_invariant, touch_the_stove the_scientific_invariant].map
          fun a_science => lean_counts_the_ones (the_grammar a_science [FACT.Truth]
            (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth],
             laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])
            (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth, FACT.Truth],
             laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])))
        = [8, 9, 9, 9]
    ∧ (∀ (it_is_said : Prop) (the_tape : List FACT) (here the_value : Number × Number),
        the_grammar (.repeatable it_is_said) the_tape here the_value = the_value.1)
    ∧ (∀ (it_is_said : Prop) (a_cult : Cult) (the_tape : List FACT) (here the_value : Number × Number),
        the_grammar (.hypothesis it_is_said a_cult) the_tape here the_value = the_parser a_cult the_tape here the_value)
    ∧ (∀ (it_is_said : Prop) (a_cult : Cult) (is_a_fact : FACT) (and_then : Science) (the_tape : List FACT) (here the_value : Number × Number),
        is_a_fact.truth →
        the_grammar (.theory it_is_said a_cult is_a_fact and_then) the_tape here the_value = .one is_a_fact (the_parser a_cult the_tape here the_value))
    ∧ (∀ (it_is_said : Prop) (a_cult : Cult) (is_a_fact : FACT) (and_then : Science) (the_tape : List FACT) (here the_value : Number × Number),
        ¬ is_a_fact.truth →
        the_grammar (.theory it_is_said a_cult is_a_fact and_then) the_tape here the_value = the_grammar and_then the_tape here the_value) := by
  refine ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro _ _ is_a_fact _ _ _ _ it_holds
    cases is_a_fact with
    | mk _ the_click =>
        cases the_click with
        | isTrue _ => rfl
        | isFalse it_does_not => exact absurd it_holds it_does_not
  · intro _ _ is_a_fact _ _ _ _ it_does_not
    cases is_a_fact with
    | mk _ the_click =>
        cases the_click with
        | isTrue it_holds => exact absurd it_holds it_does_not
        | isFalse _ => rfl

def the_generator_pointer : Knowledge → Number
  | .jarjar _ => .zero FACT.Truth
  | .ledger _ is_a_fact _ => .one is_a_fact (.zero is_a_fact)

def the_generator : Knowledge → Number → Number
  | .jarjar _, what_was_parsed => what_was_parsed
  | .ledger _ is_a_fact and_then, what_was_parsed => .one is_a_fact (the_generator and_then what_was_parsed)

--| Jar Jar hands back what was parsed.  Every ledger lays one more fact on it.  It never takes one off.
theorem THEOREM27_the_generator :
      ([the_knowledge, learn the_knowledge, learn (learn the_knowledge)].map fun some_knowledge =>
          lean_counts_the_ones (the_generator some_knowledge (laid_in_truth [FACT.Truth, FACT.Truth, FACT.Truth])))
        = [3, 4, 4]
    ∧ (∀ (it_is_said : Prop) (what_was_parsed : Number), the_generator (.jarjar it_is_said) what_was_parsed = what_was_parsed)
    ∧ (∀ (it_is_said : Prop) (is_a_fact : FACT) (and_then : Knowledge) (what_was_parsed : Number),
        the_generator (.ledger it_is_said is_a_fact and_then) what_was_parsed = .one is_a_fact (the_generator and_then what_was_parsed))
    ∧ (∀ (some_knowledge : Knowledge) (what_was_parsed : Number),
        lean_counts_the_ones what_was_parsed ≤ lean_counts_the_ones (the_generator some_knowledge what_was_parsed)) := by
  refine ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  intro some_knowledge what_was_parsed
  induction some_knowledge with
  | jarjar _ => exact Nat.le_refl _
  | ledger _ _ _ no_less => exact Nat.le_succ_of_le no_less

def the_causal_law_pointer : Gospel → Number
  | .the_proof _ => .zero FACT.Truth
  | .we_understand_that of_this_knowledge _ _ => the_generator_pointer of_this_knowledge

def the_causal_law : Gospel → Number → Number → Prop
  | .the_proof it_holds, before, after => it_holds ∧ Number.le before after
  | .we_understand_that of_this_knowledge it_holds and_then, before, after =>
      it_holds ∧ the_causal_law and_then (the_generator of_this_knowledge before) after

--| The proof is its statement and before no more than after.  Understanding writes the knowledge on before, and asks again.
theorem THEOREM28_the_causal_law :
      (∀ before after : Number, the_causal_law the_literature before after = (another_symbol_for_RFL_is.truth ∧ Number.le before after))
    ∧ (∀ before after : Number,
        the_causal_law the_experiment before after
          = (another_symbol_for_RFL_is.truth ∧ the_causal_law the_literature (the_generator the_knowledge before) after))
    ∧ (pray the_literature = the_experiment)
    ∧ (∀ (it_holds : Prop) (before after : Number), the_causal_law (.the_proof it_holds) before after = (it_holds ∧ Number.le before after))
    ∧ (∀ (some_knowledge : Knowledge) (it_holds : Prop) (and_then : Gospel) (before after : Number),
        the_causal_law (.we_understand_that some_knowledge it_holds and_then) before after
          = (it_holds ∧ the_causal_law and_then (the_generator some_knowledge before) after)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

def the_decidable_click_pointer : Truth → Number
  | .logically _ => .zero FACT.Truth
  | .but of_this_gospel _ _ => the_causal_law_pointer of_this_gospel

def what_the_truth_says : Truth → Number → Number → Prop
  | .logically it_holds, before, after => it_holds ∧ Number.le before after
  | .but of_this_gospel it_holds and_then, before, after =>
      it_holds ∧ the_causal_law of_this_gospel before after ∧ what_the_truth_says and_then before after

def the_decidable_click (a_truth : Truth) (before after : Number)
    (the_click_is_handed_in : Decidable (what_the_truth_says a_truth before after)) : FACT :=
  { truth := what_the_truth_says a_truth before after, click := the_click_is_handed_in }

--| The truth says what the gospel says and what comes after.  Its click is handed in.  The fact it makes is the truth or the way back.
theorem THEOREM29_what_the_truth_says :
      (∀ before after : Number, what_the_truth_says in_reality before after = (another_symbol_for_RFL_is.truth ∧ Number.le before after))
    ∧ (∀ before after : Number,
        what_the_truth_says the_nagging_doubt before after
          = (another_symbol_for_RFL_is.truth ∧ the_causal_law the_literature before after ∧ what_the_truth_says in_reality before after))
    ∧ (∀ (a_truth : Truth) (before after : Number) (the_click_is_handed_in : Decidable (what_the_truth_says a_truth before after)),
        (the_decidable_click a_truth before after the_click_is_handed_in).truth = what_the_truth_says a_truth before after)
    ∧ (∀ (a_truth : Truth) (before after : Number) (the_click_is_handed_in : Decidable (what_the_truth_says a_truth before after)),
          the_decidable_click a_truth before after the_click_is_handed_in = FACT.Truth
        ∨ the_decidable_click a_truth before after the_click_is_handed_in = the_opposite_of the_one_way_as_a_fact) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => there_are_two_facts _⟩

abbrev a_successfully_compiled_proof := List Prop

def what_the_variation_states : Variation → a_successfully_compiled_proof
  | .the_newton _ this => [this]
  | .the_gateaux _ this that and_then => this :: that :: what_the_variation_states and_then
  | .the_frechet _ this that the_other on_this_side on_that_side =>
      this :: that :: the_other :: (what_the_variation_states on_this_side ++ what_the_variation_states on_that_side)

--| Newton states one thing.  Gateaux two more.  Fréchet three more and both sides.  None states nothing.
theorem THEOREM30_what_the_variation_states :
      ([the_newton, Du, transmute Du].map fun a_variation => (what_the_variation_states a_variation).length) = [1, 3, 7]
    ∧ (∀ (a_gospel : Gospel) (this : Prop), what_the_variation_states (.the_newton a_gospel this) = [this])
    ∧ (∀ (a_gospel : Gospel) (this that : Prop) (and_then : Variation),
        what_the_variation_states (.the_gateaux a_gospel this that and_then) = this :: that :: what_the_variation_states and_then)
    ∧ (∀ a_variation : Variation, what_the_variation_states a_variation ≠ []) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun a_variation => by cases a_variation <;> exact List.cons_ne_nil _ _⟩

def what_clicks_and_what_does_not : SpaceTimePath → (a_successfully_compiled_proof × a_successfully_compiled_proof)
  | .einstein is_a_fact => ([is_a_fact.truth], [])
  | .whitehole is_a_fact _ and_then =>
      (is_a_fact.truth :: (what_clicks_and_what_does_not and_then).1, (what_clicks_and_what_does_not and_then).2)
  | .blackhole it_is_said _ and_then =>
      ((what_clicks_and_what_does_not and_then).1, it_is_said :: (what_clicks_and_what_does_not and_then).2)
  | .geodesic is_a_fact _ it_is_said _ now after =>
      (is_a_fact.truth :: ((what_clicks_and_what_does_not now).1 ++ (what_clicks_and_what_does_not after).1),
       it_is_said :: ((what_clicks_and_what_does_not now).2 ++ (what_clicks_and_what_does_not after).2))

--| Einstein and the white hole click.  The black hole is only said.  Everything on the clicking side is some fact's truth.
theorem THEOREM31_what_clicks_and_what_does_not :
      ([once_around, twice_around, the_stop_after twice_around].map fun a_path =>
          ((what_clicks_and_what_does_not a_path).1.length, (what_clicks_and_what_does_not a_path).2.length))
        = [(2, 0), (4, 2), (4, 1)]
    ∧ (∀ is_a_fact : FACT, what_clicks_and_what_does_not (.einstein is_a_fact) = ([is_a_fact.truth], []))
    ∧ (∀ (it_is_said : Prop) (a_type : Type 1) (and_then : SpaceTimePath),
        what_clicks_and_what_does_not (.blackhole it_is_said a_type and_then)
          = ((what_clicks_and_what_does_not and_then).1, it_is_said :: (what_clicks_and_what_does_not and_then).2))
    ∧ (∀ (a_path : SpaceTimePath), ∀ it_clicks ∈ (what_clicks_and_what_does_not a_path).1, ∃ is_a_fact : FACT, it_clicks = is_a_fact.truth) := by
  refine ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro a_path
  induction a_path with
  | einstein is_a_fact => exact fun _ it_is_there => ⟨is_a_fact, List.mem_singleton.1 it_is_there⟩
  | whitehole is_a_fact _ _ further_on =>
      exact fun it_clicks it_is_there => (List.mem_cons.1 it_is_there).elim (fun it_is => ⟨is_a_fact, it_is⟩) (further_on it_clicks)
  | blackhole _ _ _ further_on => exact further_on
  | geodesic is_a_fact _ _ _ _ _ now after =>
      exact fun it_clicks it_is_there => (List.mem_cons.1 it_is_there).elim (fun it_is => ⟨is_a_fact, it_is⟩)
        (fun further => (List.mem_append.1 further).elim (now it_clicks) (after it_clicks))

def what_the_yarn_says : YarnTheory →
    a_successfully_compiled_proof × (a_successfully_compiled_proof × a_successfully_compiled_proof)
  | .stokes is_a_fact a_path it_is_said =>
      ([it_is_said], (is_a_fact.truth :: (what_clicks_and_what_does_not a_path).1, (what_clicks_and_what_does_not a_path).2))
  | .fibers is_a_fact this_path that_path this that and_then =>
      (this :: that :: (what_the_yarn_says and_then).1,
       (is_a_fact.truth :: ((what_clicks_and_what_does_not this_path).1 ++ (what_clicks_and_what_does_not that_path).1
          ++ (what_the_yarn_says and_then).2.1),
        (what_clicks_and_what_does_not this_path).2 ++ (what_clicks_and_what_does_not that_path).2 ++ (what_the_yarn_says and_then).2.2))
  | .fabric is_a_fact is_another_fact this_path that_path the_other_path this that the_other on_this_side on_that_side =>
      (this :: that :: the_other :: ((what_the_yarn_says on_this_side).1 ++ (what_the_yarn_says on_that_side).1),
       (is_a_fact.truth :: is_another_fact.truth ::
          ((what_clicks_and_what_does_not this_path).1 ++ (what_clicks_and_what_does_not that_path).1
            ++ (what_clicks_and_what_does_not the_other_path).1
            ++ (what_the_yarn_says on_this_side).2.1 ++ (what_the_yarn_says on_that_side).2.1),
        (what_clicks_and_what_does_not this_path).2 ++ (what_clicks_and_what_does_not that_path).2
          ++ (what_clicks_and_what_does_not the_other_path).2
          ++ (what_the_yarn_says on_this_side).2.2 ++ (what_the_yarn_says on_that_side).2.2))

--| Stokes says one thing and hands the path's clicks to the reader.  The yarn says, the fact clicks, the path is read.
theorem THEOREM32_what_the_yarn_says :
      ([the_main_line, according_to_newton, weave according_to_newton].map fun some_yarn =>
          ((what_the_yarn_says some_yarn).1.length, (what_the_yarn_says some_yarn).2.1.length, (what_the_yarn_says some_yarn).2.2.length))
        = [(1, 3, 0), (3, 10, 2), (3, 12, 4)]
    ∧ (∀ (is_a_fact : FACT) (a_path : SpaceTimePath) (it_is_said : Prop),
        what_the_yarn_says (.stokes is_a_fact a_path it_is_said)
          = ([it_is_said], (is_a_fact.truth :: (what_clicks_and_what_does_not a_path).1, (what_clicks_and_what_does_not a_path).2))) :=
  ⟨rfl, fun _ _ _ => rfl⟩

--| The program reads a truth for every cell.  Laid from a tape, it reads as long as the tape.  It never reads a false.
theorem THEOREM33_what_the_program_reads :
      ([the_numerical_analysis, teraFLOPs the_numerical_analysis].map fun a_program => (ComputerProgram.read a_program).length) = [1, 1]
    ∧ (∀ the_tape : List FACT, (ComputerProgram.ofTape the_tape).read.length = the_tape.length)
    ∧ (∀ (a_program : ComputerProgram), ∀ is_read ∈ a_program.read, is_read = FACT.Truth) := by
  refine ⟨rfl, ComputerProgram.read_ofTape, ?_⟩
  intro a_program
  induction a_program with
  | load _ _ => exact fun _ it_is_there => absurd it_is_there List.not_mem_nil
  | transform _ _ _ _ _ further_on =>
      exact fun is_read it_is_there => (List.mem_cons.1 it_is_there).elim id (further_on is_read)
  | boolean _ _ _ _ _ _ _ further_on =>
      exact fun is_read it_is_there => (List.mem_cons.1 it_is_there).elim id (further_on is_read)

def what_the_measurement_adds : Measurement → (a_successfully_compiled_proof × a_successfully_compiled_proof)
    → (a_successfully_compiled_proof × a_successfully_compiled_proof)
  | .origin _ _ _, handed_in => handed_in
  | .distance_to _ from_here to_there _ _ and_then, handed_in =>
      what_the_measurement_adds and_then (Number.le from_here to_there :: handed_in.1, handed_in.2)
  | .speed _ from_here to_there and_on _ _ _ on_this_side on_that_side, handed_in =>
      what_the_measurement_adds on_that_side
        (what_the_measurement_adds on_this_side (Number.le from_here to_there :: handed_in.1, Number.le to_there and_on :: handed_in.2))

--| The origin adds nothing.  A distance adds one order to what is checked.  A speed adds one to each side.
theorem THEOREM34_what_the_measurement_adds :
      ([in_heartbeats, superconverge in_heartbeats, superconverge (superconverge in_heartbeats)].map fun a_measurement =>
          ((what_the_measurement_adds a_measurement ([], [])).1.length, (what_the_measurement_adds a_measurement ([], [])).2.length))
        = [(0, 0), (1, 0), (1, 1)]
    ∧ (∀ (is_a_fact : FACT) (a_number : Number) (a_type : Type) (handed_in : a_successfully_compiled_proof × a_successfully_compiled_proof),
        what_the_measurement_adds (.origin is_a_fact a_number a_type) handed_in = handed_in)
    ∧ (∀ (is_a_fact : FACT) (from_here to_there : Number) (a_type : Type) (another_type : Type 1) (and_then : Measurement)
          (handed_in : a_successfully_compiled_proof × a_successfully_compiled_proof),
        what_the_measurement_adds (.distance_to is_a_fact from_here to_there a_type another_type and_then) handed_in
          = what_the_measurement_adds and_then (Number.le from_here to_there :: handed_in.1, handed_in.2)) :=
  ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

def what_the_preprint_claims : ThePreprint → (a_successfully_compiled_proof × a_successfully_compiled_proof)
    → a_successfully_compiled_proof → (a_successfully_compiled_proof × a_successfully_compiled_proof)
  | .introduction is_a_fact _, handed_in, what_is_claimed => (is_a_fact.truth :: handed_in.1, handed_in.2 ++ what_is_claimed)
  | .methodology is_a_fact is_another_fact _ _ and_then, handed_in, what_is_claimed =>
      what_the_preprint_claims and_then (is_a_fact.truth :: is_another_fact.truth :: handed_in.1, handed_in.2) what_is_claimed
  | .results is_a_fact is_another_fact it_is_said _ _ _ and_then, handed_in, what_is_claimed =>
      what_the_preprint_claims and_then (is_a_fact.truth :: is_another_fact.truth :: handed_in.1, handed_in.2) (it_is_said :: what_is_claimed)

--| The introduction clicks.  The methodology clicks twice.  The results click twice and claim one thing more.
theorem THEOREM35_what_the_preprint_claims :
      ([the_jibberish, emit the_jibberish, emit (emit the_jibberish)].map fun a_preprint =>
          ((what_the_preprint_claims a_preprint ([], []) []).1.length, (what_the_preprint_claims a_preprint ([], []) []).2.length))
        = [(3, 0), (3, 1), (1, 0)]
    ∧ (∀ (is_a_fact : FACT) (a_type : Type) (handed_in : a_successfully_compiled_proof × a_successfully_compiled_proof)
          (what_is_claimed : a_successfully_compiled_proof),
        what_the_preprint_claims (.introduction is_a_fact a_type) handed_in what_is_claimed
          = (is_a_fact.truth :: handed_in.1, handed_in.2 ++ what_is_claimed))
    ∧ (∀ (is_a_fact is_another_fact : FACT) (it_is_said : Prop) (a_type : Type) (another_type third_type : Type 1) (and_then : ThePreprint)
          (handed_in : a_successfully_compiled_proof × a_successfully_compiled_proof) (what_is_claimed : a_successfully_compiled_proof),
        what_the_preprint_claims (.results is_a_fact is_another_fact it_is_said a_type another_type third_type and_then) handed_in what_is_claimed
          = what_the_preprint_claims and_then (is_a_fact.truth :: is_another_fact.truth :: handed_in.1, handed_in.2) (it_is_said :: what_is_claimed)) :=
  ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩

def you_ve_officially_been_pimped : Bullshit → (a_successfully_compiled_proof × a_successfully_compiled_proof) → Prop
    → (a_successfully_compiled_proof × a_successfully_compiled_proof)
  | .zero is_a_fact, handed_in, it_is_said => (is_a_fact.truth :: handed_in.1, it_is_said :: handed_in.2)
  | .one is_a_fact _ this_preprint that_preprint and_then, handed_in, it_is_said =>
      you_ve_officially_been_pimped and_then
        (what_the_preprint_claims that_preprint (what_the_preprint_claims this_preprint handed_in [is_a_fact.truth]) [it_is_said]) it_is_said
  | .rest_call is_a_fact is_another_fact its_own_statement from_here to_there and_on this_preprint that_preprint on_this_side on_that_side,
      handed_in, it_is_said =>
      you_ve_officially_been_pimped on_that_side
        (you_ve_officially_been_pimped on_this_side
          (what_the_preprint_claims that_preprint
            (what_the_preprint_claims this_preprint
              (Number.le from_here to_there :: handed_in.1, Number.le to_there and_on :: handed_in.2)
              [is_a_fact.truth, is_another_fact.truth])
            [its_own_statement])
          it_is_said)
        it_is_said

theorem whatever_is_said_is_filed_with_the_claims : ∀ (some_bullshit : Bullshit)
    (handed_in : a_successfully_compiled_proof × a_successfully_compiled_proof) (it_is_said : Prop),
    it_is_said ∈ (you_ve_officially_been_pimped some_bullshit handed_in it_is_said).2 := by
  intro some_bullshit
  induction some_bullshit with
  | zero _ => exact fun _ _ => List.mem_cons.2 (Or.inl rfl)
  | one _ _ _ _ _ further_on => exact fun _ it_is_said => further_on _ it_is_said
  | rest_call _ _ _ _ _ _ _ _ _ _ _ further_on => exact fun _ it_is_said => further_on _ it_is_said

--| A zero clicks once and files what is said.  Whatever the bullshit, what is said ends up with the claims.
theorem THEOREM36_you_ve_officially_been_pimped :
      ([TRUE_on_the_device, the_constant, raw_output].map fun some_bullshit =>
          ((you_ve_officially_been_pimped some_bullshit ([], []) True).1.length, (you_ve_officially_been_pimped some_bullshit ([], []) True).2.length))
        = [(1, 1), (13, 8), (15, 12)]
    ∧ (∀ (is_a_fact : FACT) (handed_in : a_successfully_compiled_proof × a_successfully_compiled_proof) (it_is_said : Prop),
        you_ve_officially_been_pimped (.zero is_a_fact) handed_in it_is_said = (is_a_fact.truth :: handed_in.1, it_is_said :: handed_in.2))
    ∧ (∀ (some_bullshit : Bullshit) (handed_in : a_successfully_compiled_proof × a_successfully_compiled_proof) (it_is_said : Prop),
        it_is_said ∈ (you_ve_officially_been_pimped some_bullshit handed_in it_is_said).2) :=
  ⟨rfl, fun _ _ _ => rfl, whatever_is_said_is_filed_with_the_claims⟩

def what_the_closure_compiles_to : Closure → List (a_successfully_compiled_proof × a_successfully_compiled_proof)
  | .same is_a_fact of_this_bullshit => [you_ve_officially_been_pimped of_this_bullshit ([is_a_fact.truth], []) True]
  | .different is_a_fact of_this_bullshit of_that_bullshit it_may_be_said =>
      [you_ve_officially_been_pimped of_that_bullshit
        (you_ve_officially_been_pimped of_this_bullshit ([is_a_fact.truth], [])
          (match it_may_be_said with | some it_is_said => it_is_said | none => True))
        (match it_may_be_said with | some it_is_said => it_is_said | none => True)]
  | .inferred is_a_fact is_another_fact of_this_bullshit of_that_bullshit it_may_be_said and_then =>
      you_ve_officially_been_pimped of_that_bullshit
        (you_ve_officially_been_pimped of_this_bullshit ([is_a_fact.truth, is_another_fact.truth], [])
          (match it_may_be_said with | some it_is_said => it_is_said | none => True))
        (match it_may_be_said with | some it_is_said => it_is_said | none => True)
      :: what_the_closure_compiles_to and_then

--| The conclusion compiles once, the inference twice.  Each of the knower's two statements is filed with the claims, where nothing clicks it.
theorem THEOREM37_what_the_closure_compiles_to :
      (∀ trues_are_false falses_are_true : Prop,
        (what_the_closure_compiles_to (the_knowers_conclusion trues_are_false falses_are_true)).length = 1
      ∧ (what_the_closure_compiles_to (the_knowers_inference trues_are_false falses_are_true)).length = 2)
    ∧ (∀ (is_a_fact : FACT) (some_bullshit : Bullshit),
        what_the_closure_compiles_to (.same is_a_fact some_bullshit) = [you_ve_officially_been_pimped some_bullshit ([is_a_fact.truth], []) True])
    ∧ (∀ trues_are_false falses_are_true : Prop,
        (∃ compiled ∈ what_the_closure_compiles_to (the_knowers_conclusion trues_are_false falses_are_true), trues_are_false ∈ compiled.2)
      ∧ (∃ compiled ∈ what_the_closure_compiles_to (the_knowers_inference trues_are_false falses_are_true), falses_are_true ∈ compiled.2)) :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
   fun _ _ => ⟨⟨_, List.mem_cons.2 (Or.inl rfl), whatever_is_said_is_filed_with_the_claims _ _ _⟩,
               ⟨_, List.mem_cons.2 (Or.inl rfl), whatever_is_said_is_filed_with_the_claims _ _ _⟩⟩⟩

def can_the_device_tell_which_comes_first? : (before after : Number) → Decidable (Number.le before after)
  | .zero _, _ => isTrue trivial
  | .one _ _, .zero _ => isFalse (fun it_is => it_is)
  | .one this_fact this, .one that_fact that => by
      show Decidable (match this_fact.click, that_fact.click with
        | isTrue _,  isTrue _  => Number.le this that
        | isTrue _,  isFalse _ => False
        | isFalse _, isTrue _  => True
        | isFalse _, isFalse _ => ¬ Number.le this that)
      have so_far := can_the_device_tell_which_comes_first? this that
      cases this_fact.click <;> cases that_fact.click <;> simp only <;> infer_instance

def the_law_the_device_can_decide : Gospel → Number → Number → Prop
  | .the_proof _, before, after => Number.le before after
  | .we_understand_that of_this_knowledge _ and_then, before, after =>
      the_law_the_device_can_decide and_then (the_generator of_this_knowledge before) after

def and_it_does_decide_it : (a_gospel : Gospel) → (before after : Number) → Decidable (the_law_the_device_can_decide a_gospel before after)
  | .the_proof _, before, after => can_the_device_tell_which_comes_first? before after
  | .we_understand_that of_this_knowledge _ and_then, before, after =>
      and_it_does_decide_it and_then (the_generator of_this_knowledge before) after

section the_click_is_made_and_goes_one_way
open «springer-verlag» published the_representation assembly_instructions

def the_ledger_loaded : List FACT → Knowledge
  | [] => .jarjar True
  | is_a_fact :: the_rest_of_them => .ledger is_a_fact.truth is_a_fact (the_ledger_loaded the_rest_of_them)

def the_gospel_according_to (this that : Prop) (the_tape : List FACT) : Gospel :=
  .we_understand_that (the_ledger_loaded the_tape) this (.the_proof that)

def a_click_the_device_makes (a_gospel : Gospel) (before after : Number) : FACT :=
  { truth := the_law_the_device_can_decide a_gospel before after, click := and_it_does_decide_it a_gospel before after }

noncomputable def an_apparent_click (a_gospel : Gospel) (before after : Number) : DISTINGUISHABLE FACT the_first_card :=
  STEP1_NAME_THE_LEDGER_AND_MARK_IT_WITH_THE_SYMBOL_OF_THE_NOWTRINO Prop elaborated_by_lean the_first_card
    (a_click_the_device_makes a_gospel before after)

noncomputable def a_meaningful_click (a_gospel : Gospel) (before after : Number) :
    @ADMISSIBLE FACT the_first_card (an_apparent_click a_gospel before after) :=
  letI := an_apparent_click a_gospel before after
  { counting_process :=
      { palmed_card := { symbol := a_click_the_device_makes a_gospel before after
                         quarter := .one (a_click_the_device_makes a_gospel before after) before }
        count := .number (a_click_the_device_makes a_gospel before after) after (.zero FACT.Truth) }
    admissible? := the_law_the_device_can_decide a_gospel }

end the_click_is_made_and_goes_one_way

section the_last_machine
open «springer-verlag» published the_representation assembly_instructions

abbrev an_admissible_distinguishable_fact :=
  (an_apparent_click : DISTINGUISHABLE FACT the_first_card) × @ADMISSIBLE FACT the_first_card an_apparent_click

noncomputable def what_is_said_made_distinct (the_tape : List FACT) (before after : Number) (it_is_said : Prop) :
    DISTINGUISHABLE FACT the_first_card :=
  { an_apparent_click (the_gospel_according_to it_is_said True the_tape) before after with distinct? := it_is_said }

noncomputable def a_statement_made_to_click (the_tape : List FACT) (before after : Number) (it_is_said : Prop) :
    an_admissible_distinguishable_fact :=
  letI := what_is_said_made_distinct the_tape before after it_is_said
  ⟨what_is_said_made_distinct the_tape before after it_is_said,
   { counting_process :=
       { palmed_card := { symbol := a_click_the_device_makes (the_gospel_according_to it_is_said True the_tape) before after
                          quarter := .one (a_click_the_device_makes (the_gospel_according_to it_is_said True the_tape) before after) before }
         count := .number (a_click_the_device_makes (the_gospel_according_to it_is_said True the_tape) before after) after (.zero FACT.Truth) }
     admissible? := the_law_the_device_can_decide (the_gospel_according_to it_is_said True the_tape) }⟩

def what_it_says (a_click : an_admissible_distinguishable_fact) : Prop :=
  @DISTINGUISHABLE.distinct? FACT the_first_card a_click.1

def the_tape_as_statements : List an_admissible_distinguishable_fact → a_successfully_compiled_proof
  | [] => []
  | a_click :: the_rest_of_them => what_it_says a_click :: the_tape_as_statements the_rest_of_them

noncomputable def the_statements_as_a_tape (the_tape : List FACT) (before after : Number) :
    a_successfully_compiled_proof → List an_admissible_distinguishable_fact
  | [] => []
  | it_is_said :: the_rest_of_them =>
      a_statement_made_to_click the_tape before after it_is_said :: the_statements_as_a_tape the_tape before after the_rest_of_them

theorem reformatted_and_read_back_it_is_what_was_said (the_tape : List FACT) (before after : Number) :
    ∀ a_proof : a_successfully_compiled_proof,
      the_tape_as_statements (the_statements_as_a_tape the_tape before after a_proof) = a_proof
  | [] => rfl
  | it_is_said :: the_rest_of_them => by
      show it_is_said :: the_tape_as_statements (the_statements_as_a_tape the_tape before after the_rest_of_them) = _
      rw [reformatted_and_read_back_it_is_what_was_said the_tape before after the_rest_of_them]

end the_last_machine

section five_abstractions_off_one_tape
open «springer-verlag» published the_representation assembly_instructions

def the_palmed_card_of (a_click : an_admissible_distinguishable_fact) : CarrierProcess FACT :=
  @CountingProcess.palmed_card FACT the_first_card a_click.1 (@ADMISSIBLE.counting_process FACT the_first_card a_click.1 a_click.2)

def the_fact_on (a_click : an_admissible_distinguishable_fact) : FACT := (the_palmed_card_of a_click).symbol
def the_statement_on (a_click : an_admissible_distinguishable_fact) : Prop := (the_fact_on a_click).truth
def the_bit_on (a_click : an_admissible_distinguishable_fact) : Bool := @decide _ (the_fact_on a_click).click
def the_number_on (a_click : an_admissible_distinguishable_fact) : Number := (the_palmed_card_of a_click).quarter
def the_natural_on (a_click : an_admissible_distinguishable_fact) : Natural :=
  @CountingProcess.count FACT the_first_card a_click.1 (@ADMISSIBLE.counting_process FACT the_first_card a_click.1 a_click.2)

def read_as_facts    (the_tape : List an_admissible_distinguishable_fact) : List FACT    := the_tape.map the_fact_on
def read_as_statements (the_tape : List an_admissible_distinguishable_fact) : List Prop  := the_tape.map the_statement_on
def read_as_bits     (the_tape : List an_admissible_distinguishable_fact) : List Bool    := the_tape.map the_bit_on
def read_as_numbers  (the_tape : List an_admissible_distinguishable_fact) : List Number  := the_tape.map the_number_on
def read_as_naturals (the_tape : List an_admissible_distinguishable_fact) : List Natural := the_tape.map the_natural_on

def the_bit_triangulated (a_click : an_admissible_distinguishable_fact) : Bool :=
  @decide _ (can_the_device_tell_which_comes_first? (the_number_on a_click) (a_place_holder_for_value (the_natural_on a_click)))

theorem the_triangulated_bit_is_whether_the_two_bits_are_the_same (the_tape : List FACT) (before after : Number) (it_is_said : Prop) :
    the_bit_triangulated (a_statement_made_to_click the_tape before after it_is_said)
      = (the_bit_on (a_statement_made_to_click the_tape before after it_is_said)
          == @decide _ (can_the_device_tell_which_comes_first? before after)) := by
  show @decide _ (can_the_device_tell_which_comes_first?
          (.one (a_click_the_device_makes (the_gospel_according_to it_is_said True the_tape) before after) before)
          (.one (a_click_the_device_makes (the_gospel_according_to it_is_said True the_tape) before after) after))
      = (@decide _ (a_click_the_device_makes (the_gospel_according_to it_is_said True the_tape) before after).click
          == @decide _ (can_the_device_tell_which_comes_first? before after))
  generalize a_click_the_device_makes (the_gospel_according_to it_is_said True the_tape) before after = the_click
  cases the_click with
  | mk truth click =>
    cases click <;> cases h : can_the_device_tell_which_comes_first? before after <;>
      simp [Number.le, *]

def does_this_come_before_that? (this that : an_admissible_distinguishable_fact) : Bool :=
  @decide _ (can_the_device_tell_which_comes_first? (the_number_on this) (the_number_on that))

noncomputable def true_is_false : an_admissible_distinguishable_fact :=
  a_statement_made_to_click [FACT.Truth] (.zero FACT.Truth) (.zero FACT.Truth) (True = False)
noncomputable def false_is_true : an_admissible_distinguishable_fact :=
  a_statement_made_to_click [{ truth := False, click := isFalse id }] (.one FACT.Truth (.one FACT.Truth (.zero FACT.Truth))) (.one FACT.Truth (.zero FACT.Truth)) (False = True)

theorem they_say_what_they_say : what_it_says true_is_false = (True = False) ∧ what_it_says false_is_true = (False = True) := ⟨rfl, rfl⟩

theorem the_knower_and_the_reader_on_each :
      (@decide _ (can_the_device_tell_which_comes_first? (.zero FACT.Truth) (.zero FACT.Truth)), the_bit_on true_is_false) = (true, false)
    ∧ (@decide _ (can_the_device_tell_which_comes_first? (.one FACT.Truth (.one FACT.Truth (.zero FACT.Truth))) (.one FACT.Truth (.zero FACT.Truth))),
       the_bit_on false_is_true) = (false, true) := ⟨rfl, rfl⟩

theorem the_triangulated_bit_cannot_tell_them_apart :
    the_bit_triangulated true_is_false = false ∧ the_bit_triangulated false_is_true = false := ⟨rfl, rfl⟩

theorem true_is_false_then_false_is_true_clicks_and_the_other_way_round_does_not :
      does_this_come_before_that? true_is_false false_is_true = true
    ∧ does_this_come_before_that? false_is_true true_is_false = false := ⟨rfl, rfl⟩

theorem xzibit_shows_up :
      the_knower_can_logically_infer (pimp_my_proof (read_as_statements [true_is_false, false_is_true]))
        = [the_statement_on true_is_false → the_statement_on false_is_true]
    ∧ the_knower_can_logically_infer (pimp_my_proof (read_as_statements [false_is_true, true_is_false]))
        = [the_statement_on false_is_true → the_statement_on true_is_false] :=
  ⟨ask_lean_to_figure_out _, ask_lean_to_figure_out _⟩

theorem one_way_round_the_knower_infers_it_and_the_other_way_round_not :
      (the_statement_on true_is_false → the_statement_on false_is_true)
    ∧ ¬ (the_statement_on false_is_true → the_statement_on true_is_false) := by
  have it_did_not_happen : ¬ the_statement_on true_is_false := @of_decide_eq_false _ (the_fact_on true_is_false).click rfl
  have it_happened : the_statement_on false_is_true := @of_decide_eq_true _ (the_fact_on false_is_true).click rfl
  exact ⟨fun _ => it_happened, fun it_follows => it_did_not_happen (it_follows it_happened)⟩

theorem on_what_was_said_he_infers_it_both_ways :
      (what_it_says true_is_false → what_it_says false_is_true)
    ∧ (what_it_says false_is_true → what_it_says true_is_false) :=
  ⟨fun they_are_one => (they_are_one ▸ trivial : False).elim, fun they_are_one => (they_are_one.symm ▸ trivial : False).elim⟩

end five_abstractions_off_one_tape

section a_second_pass
open «springer-verlag» published the_representation assembly_instructions

theorem written_from_a_number_and_read_it_is_the_number : ∀ a_number : Number, this_means_that (that_means_this a_number) = a_number
  | .zero _ => rfl
  | .one is_a_fact what_is_under => by
      show Number.one (compiled_on_the_one_way is_a_fact) (this_means_that (that_means_this what_is_under)) = _
      rw [written_from_a_number_and_read_it_is_the_number what_is_under,
          two_facts_with_one_truth_are_one_fact (compiled_on_the_one_way is_a_fact) is_a_fact
            (propext ⟨fun both => both.1, fun it_holds => ⟨it_holds, (using_a_bullshit_ruler _ _).2 (by decide)⟩⟩)]

theorem written_from_what_was_read_twice_is_once : ∀ an_abstraction : Abstraction,
    that_means_this (this_means_that (that_means_this (this_means_that an_abstraction)))
      = that_means_this (this_means_that an_abstraction) :=
  fun an_abstraction => congrArg that_means_this (written_from_a_number_and_read_it_is_the_number (this_means_that an_abstraction))

noncomputable def read_and_written_again (a_click : an_admissible_distinguishable_fact) : an_admissible_distinguishable_fact :=
  a_statement_made_to_click [the_fact_on a_click] (the_number_on a_click) (a_place_holder_for_value (the_natural_on a_click)) (what_it_says a_click)

noncomputable def so_many_passes : Nat → an_admissible_distinguishable_fact → an_admissible_distinguishable_fact
  | 0, a_click => a_click
  | passes + 1, a_click => read_and_written_again (so_many_passes passes a_click)

theorem the_click_is_not_what_it_was_a_pass_ago :
      the_bit_on (read_and_written_again true_is_false) ≠ the_bit_on true_is_false
    ∧ the_bit_on (read_and_written_again false_is_true) ≠ the_bit_on false_is_true := by decide

theorem the_click_goes_round_in_three :
      [0, 1, 2, 3, 4, 5].map (fun passes => the_bit_on (so_many_passes passes true_is_false)) = [false, true, false, false, true, false]
    ∧ [0, 1, 2, 3, 4, 5].map (fun passes => the_bit_on (so_many_passes passes false_is_true)) = [true, false, false, true, false, false]
    ∧ [0, 1, 2, 3, 4, 5].map (fun passes => the_bit_triangulated (so_many_passes passes true_is_false)) = [false, false, true, false, false, true] :=
  ⟨rfl, rfl, rfl⟩

theorem what_was_said_rides_through_every_pass :
    what_it_says (so_many_passes 3 true_is_false) = (True = False) ∧ what_it_says (so_many_passes 3 false_is_true) = (False = True) := ⟨rfl, rfl⟩

end a_second_pass

section is_anything_lost
open «springer-verlag» published the_representation assembly_instructions

--| Written, the cell reads its fact.  Watched, it reads the way back.  On a true fact the two readings differ, and the two cells were never one.
theorem written_or_watched_it_does_not_read_the_same : ∀ (is_a_fact : FACT) (an_encoding : Encoding) (the_rest : Abstraction),
      this_means_that (.compile is_a_fact an_encoding the_rest) = Number.one is_a_fact (this_means_that the_rest)
    ∧ this_means_that (.execute is_a_fact an_encoding the_rest) = Number.one (executed_against_the_one_way is_a_fact) (this_means_that the_rest)
    ∧ (is_a_fact.truth → this_means_that (.compile is_a_fact an_encoding the_rest) ≠ this_means_that (.execute is_a_fact an_encoding the_rest))
    ∧ Abstraction.compile is_a_fact an_encoding the_rest ≠ Abstraction.execute is_a_fact an_encoding the_rest := by
  intro is_a_fact an_encoding the_rest
  have compiled_is_the_fact : compiled_on_the_one_way is_a_fact = is_a_fact :=
    two_facts_with_one_truth_are_one_fact _ _ (propext ⟨fun both => both.1, fun it_holds => ⟨it_holds, (using_a_bullshit_ruler _ _).2 (by decide)⟩⟩)
  have not_the_other_way : ¬ (the_opposite_of the_one_way_as_a_fact).truth :=
    fun the_other_way => (the_opposite_holds_just_when_the_fact_does_not _).1 the_other_way ((using_a_bullshit_ruler _ _).2 (by decide))
  refine ⟨by show Number.one (compiled_on_the_one_way is_a_fact) _ = _; rw [compiled_is_the_fact], rfl, ?_, fun they_are_one => Abstraction.noConfusion they_are_one⟩
  intro it_holds they_read_the_same
  have : compiled_on_the_one_way is_a_fact = executed_against_the_one_way is_a_fact := by injection they_read_the_same
  have it_clicks : (compiled_on_the_one_way is_a_fact).truth := ⟨it_holds, (using_a_bullshit_ruler _ _).2 (by decide)⟩
  rw [this] at it_clicks
  exact not_the_other_way it_clicks.2

theorem what_was_written_comes_back_whole : ∀ a_number : Number,
    that_means_this (this_means_that (that_means_this a_number)) = that_means_this a_number :=
  fun a_number => congrArg that_means_this (written_from_a_number_and_read_it_is_the_number a_number)

theorem what_was_watched_does_not_come_back : ∀ (is_a_fact : FACT) (a_number : Number),
    that_means_this (this_means_that (.execute is_a_fact δδxᵢ (that_means_this a_number)))
      ≠ .execute is_a_fact δδxᵢ (that_means_this a_number) :=
  fun _ _ it_came_back => Abstraction.noConfusion it_came_back

--| Read the first fact's click.  Written, it clicks.  Watched, it does not.  One test tells what was lost.
def the_first_click : Number → Bool
  | .zero is_a_fact => @decide _ is_a_fact.click
  | .one is_a_fact _ => @decide _ is_a_fact.click

theorem one_test_of_the_reading_tells_what_was_lost :
    ∀ (is_a_fact : FACT) (a_number : Number),
      that_means_this (this_means_that (that_means_this (.one is_a_fact a_number))) = that_means_this (.one is_a_fact a_number)
    ∧ that_means_this (this_means_that (.execute is_a_fact δδxᵢ (that_means_this a_number)))
        ≠ .execute is_a_fact δδxᵢ (that_means_this a_number)
    ∧ (is_a_fact.truth → the_first_click (this_means_that (that_means_this (.one is_a_fact a_number))) = true)
    ∧ the_first_click (this_means_that (.execute is_a_fact δδxᵢ (that_means_this a_number))) = false := by
  intro is_a_fact a_number
  have not_the_other_way : ¬ (the_opposite_of the_one_way_as_a_fact).truth :=
    fun the_other_way => (the_opposite_holds_just_when_the_fact_does_not _).1 the_other_way ((using_a_bullshit_ruler _ _).2 (by decide))
  refine ⟨what_was_written_comes_back_whole (.one is_a_fact a_number), what_was_watched_does_not_come_back is_a_fact a_number, ?_, ?_⟩
  · intro it_holds
    show @decide _ (compiled_on_the_one_way is_a_fact).click = true
    exact @decide_eq_true _ (compiled_on_the_one_way is_a_fact).click ⟨it_holds, (using_a_bullshit_ruler _ _).2 (by decide)⟩
  · show @decide _ (executed_against_the_one_way is_a_fact).click = false
    exact @decide_eq_false _ (executed_against_the_one_way is_a_fact).click fun both => not_the_other_way both.2

end is_anything_lost

section the_number_again
open «springer-verlag» published the_representation assembly_instructions readers_experience

def counted_as_a_natural (the_tape : List FACT) : Nat := lean_counts_the_facts (lean_computes_a_proof_index_for the_tape)

theorem a_natural_has_a_layer_for_every_fact : ∀ the_tape : List FACT, counted_as_a_natural the_tape = the_tape.length
  | [] => rfl
  | _ :: the_rest_of_them => congrArg (· + 1) (a_natural_has_a_layer_for_every_fact the_rest_of_them)

--| The right answer, laid as two Naturals.  Never built.  Only counted.
def the_pair_counted_as_naturals : Natural × Natural :=
  (lean_computes_a_proof_index_for (List.replicate arrange_the_information_appropriately.1 FACT.Truth),
   lean_computes_a_proof_index_for (List.replicate arrange_the_information_appropriately.2 FACT.Truth))

def the_number_counted_as_naturals : Nat :=
  arrange_the_information_appropriately.1 * all_possible_variables / arrange_the_information_appropriately.2
def and_there_it_is_again : String :=
  let the_digits := (toString the_number_counted_as_naturals).toList
  String.ofList (the_digits.take (the_digits.length - the_express_route_station_count)) ++ "."
    ++ String.ofList (the_digits.drop (the_digits.length - the_express_route_station_count))

--| Count the two Naturals.  The right answer comes back.
theorem counted_as_naturals_it_is_the_same_pair :
    (lean_counts_the_facts the_pair_counted_as_naturals.1, lean_counts_the_facts the_pair_counted_as_naturals.2)
      = arrange_the_information_appropriately := by
  have counted : ∀ the_count : Nat,
      lean_counts_the_facts (lean_computes_a_proof_index_for (List.replicate the_count FACT.Truth)) = the_count :=
    fun the_count => (a_natural_has_a_layer_for_every_fact _).trans (List.length_replicate ..)
  unfold the_pair_counted_as_naturals
  apply Prod.ext
  · dsimp only; exact counted _
  · dsimp only; exact counted _

theorem counted_as_naturals_it_is_the_same_number : the_number_counted_as_naturals = the_constant_factor_of_scaling_bullshit := by
  unfold the_number_counted_as_naturals
  exact Eq.refl the_constant_can_be_inferred.val

#eval and_there_it_is_again
end the_number_again

end the_rite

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

section think_about_it_like_this
open readers_experience the_table

--| What you compiled, you ran.  What you ran, you compiled.
def consider_a_metaphor_about : Abstraction → Abstraction
  | .satire_about a_fact                 => .satire_about a_fact
  | .compile a_fact from_an_encoding_of the_rest_of_the_argument =>
                                                .execute a_fact from_an_encoding_of (consider_a_metaphor_about the_rest_of_the_argument)
  | .execute a_fact demonstrating_the_consistency_of the_rest_of_the_argument =>
                                                .compile a_fact demonstrating_the_consistency_of (consider_a_metaphor_about the_rest_of_the_argument)

end think_about_it_like_this

section the_other_time_direction
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

def cards_for : List Bool → Abstraction
  | [] => carefully_chosen_variable_names
  | true :: the_rest => .compile zero δδxᵢ (cards_for the_rest)
  | false :: the_rest => .execute zero δδxᵢ (cards_for the_rest)
def what_the_cards_say : Abstraction → List Bool
  | .satire_about _ => []
  | .compile _ _ the_rest => true :: what_the_cards_say the_rest
  | .execute _ _ the_rest => false :: what_the_cards_say the_rest
def two_at_a_time : List Bool → List (Bool × Bool)
  | this :: that :: the_rest => (this, that) :: two_at_a_time the_rest
  | _ => []

--| Five lists and an abstraction between every two.  Lay the propositions down with the click handed in; read the facts; read the clicks; read the numbers; read the naturals.
def with_the_click_handed_in (it_holds : Prop) (the_click : Decidable it_holds) : FACT := { truth := it_holds, click := the_click }

def write_the_propositions_down (a_proof : List Prop) (the_knower_decides : ∀ it_holds : Prop, Decidable it_holds) : Abstraction :=
  pc_load_ltr (a_proof.map fun it_holds => with_the_click_handed_in it_holds (the_knower_decides it_holds))

def laid_by_their_clicks : List FACT → Abstraction
  | [] => carefully_chosen_variable_names
  | a_fact :: the_rest =>
      match a_fact.click with
      | isTrue _ => .compile a_fact δδxᵢ (laid_by_their_clicks the_rest)
      | isFalse _ => .execute a_fact δδxᵢ (laid_by_their_clicks the_rest)

def read_as_numbers (the_tape : List FACT) : List Number := the_tape.map fun a_fact => this_means_that (.satire_about a_fact)

def read_as_naturals (the_numbers : List Number) : List Natural :=
  the_numbers.map fun a_number => a_demonstration_of_a_natural_number (this_means_that (that_means_this a_number))

theorem what_is_written_is_read_back : ∀ (a_proof : List Prop) (the_knower_decides : ∀ it_holds : Prop, Decidable it_holds),
    a_proof ≠ [] →
    this_also_means_that (write_the_propositions_down a_proof the_knower_decides)
      = a_proof.map fun it_holds => with_the_click_handed_in it_holds (the_knower_decides it_holds)
  | [], _, not_empty => absurd rfl not_empty
  | [_], _, _ => rfl
  | _ :: next :: rest, the_knower_decides, _ =>
      congrArg (_ :: ·) (what_is_written_is_read_back (next :: rest) the_knower_decides (List.cons_ne_nil _ _))

theorem the_cards_say_how_the_facts_click : ∀ the_tape : List FACT, what_the_cards_say (laid_by_their_clicks the_tape) = as_it_clicks the_tape
  | [] => rfl
  | a_fact :: the_rest => by
      cases a_fact with
      | mk _ the_click => cases the_click <;> exact congrArg (_ :: ·) (the_cards_say_how_the_facts_click the_rest)

theorem the_five_lists : ∀ (a_proof : List Prop) (the_knower_decides : ∀ it_holds : Prop, Decidable it_holds),
    a_proof ≠ [] →
    let the_facts := this_also_means_that (write_the_propositions_down a_proof the_knower_decides);
      (the_facts.map the_proposition_of = a_proof)
    ∧ (what_the_cards_say (laid_by_their_clicks the_facts) = a_proof.map fun it_holds => @decide it_holds (the_knower_decides it_holds))
    ∧ (read_as_numbers the_facts = the_facts.map Number.zero)
    ∧ (read_as_naturals (read_as_numbers the_facts) = the_facts.map Natural.zero) := by
  intro a_proof the_knower_decides not_empty
  rw [what_is_written_is_read_back a_proof the_knower_decides not_empty]
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [List.map_map]; exact List.map_id'' (fun _ => rfl) a_proof
  · rw [the_cards_say_how_the_facts_click]; unfold as_it_clicks; rw [List.map_map]; rfl
  · unfold read_as_naturals read_as_numbers; simp only [List.map_map]; rfl

--| The knower decides once.  The bits are dealt as cards, read as a number, and the number's facts click for themselves.  Every pass after the first is the device's, and each is one card longer.
def the_knowers_pass (a_proof : List Prop) (the_knower_decides : ∀ it_holds : Prop, Decidable it_holds) : List Bool :=
  what_the_cards_say (laid_by_their_clicks (this_also_means_that (write_the_propositions_down a_proof the_knower_decides)))

def the_devices_pass (the_bits : List Bool) : List Bool :=
  what_the_cards_say (laid_by_their_clicks (this_means_that (cards_for the_bits)).peano)

theorem the_knower_decides_once : ∀ (a_proof : List Prop) (the_knower_decides : ∀ it_holds : Prop, Decidable it_holds),
    a_proof ≠ [] → the_knowers_pass a_proof the_knower_decides = a_proof.map fun it_holds => @decide it_holds (the_knower_decides it_holds) :=
  fun a_proof the_knower_decides not_empty => (the_five_lists a_proof the_knower_decides not_empty).2.1

theorem the_device_deals_the_same_hand_one_card_longer : ∀ the_bits : List Bool, the_devices_pass the_bits = the_bits ++ [true] := by
  have compiled_is_the_fact : compiled_on_the_one_way zero = zero :=
    two_facts_with_one_truth_are_one_fact _ _ (propext ⟨fun both => both.1, fun it_holds => ⟨it_holds, (using_a_bullshit_ruler _ _).2 (by decide)⟩⟩)
  have not_the_other_way : ¬ (the_opposite_of the_one_way_as_a_fact).truth :=
    fun the_other_way => (the_opposite_holds_just_when_the_fact_does_not _).1 the_other_way ((using_a_bullshit_ruler _ _).2 (by decide))
  intro the_bits
  induction the_bits with
  | nil => rfl
  | cons a_bit the_rest the_same =>
      cases a_bit
      · show what_the_cards_say (laid_by_their_clicks (executed_against_the_one_way zero :: (this_means_that (cards_for the_rest)).peano)) = _
        unfold laid_by_their_clicks
        rw [show (executed_against_the_one_way zero).click = isFalse (fun both => not_the_other_way both.2) from Subsingleton.elim _ _]
        exact congrArg (false :: ·) the_same
      · show what_the_cards_say (laid_by_their_clicks (compiled_on_the_one_way zero :: (this_means_that (cards_for the_rest)).peano)) = _
        rw [compiled_is_the_fact]
        exact congrArg (true :: ·) the_same

theorem every_pass_after_the_first_is_the_devices : ∀ (a_proof : List Prop) (the_knower_decides : ∀ it_holds : Prop, Decidable it_holds),
    a_proof ≠ [] →
      the_devices_pass (the_knowers_pass a_proof the_knower_decides)
        = (a_proof.map fun it_holds => @decide it_holds (the_knower_decides it_holds)) ++ [true]
    ∧ the_devices_pass (the_devices_pass (the_knowers_pass a_proof the_knower_decides))
        = (a_proof.map fun it_holds => @decide it_holds (the_knower_decides it_holds)) ++ [true, true] := by
  intro a_proof the_knower_decides not_empty
  rw [the_device_deals_the_same_hand_one_card_longer, the_device_deals_the_same_hand_one_card_longer,
      the_knower_decides_once a_proof the_knower_decides not_empty, List.append_assoc]
  exact ⟨rfl, rfl⟩

theorem the_three_passes_two_at_a_time :
    ([0, 1, 2].map (fun passes => [the_bit_on (so_many_passes passes false_is_true), the_bit_on (so_many_passes passes true_is_false)])).flatten
      = [true, false, false, true, false, false] := rfl

theorem the_metaphor_of_the_three_passes_is_the_frinkahedron :
    two_at_a_time (what_the_cards_say (consider_a_metaphor_about (cards_for [true, false, false, true, false, false])))
      = the_four_places.filter (fun a_place => a_place.1 || a_place.2) := by decide
theorem and_as_they_stand_they_are_not :
    two_at_a_time (what_the_cards_say (cards_for [true, false, false, true, false, false]))
      ≠ the_four_places.filter (fun a_place => a_place.1 || a_place.2) := by decide
--| A false written and a truth watched read the same.  The card says which was laid.  Nothing says what was watched.
theorem THEOREM38_the_dudes_theorem :
      (∀ (an_encoding : Encoding) (and_then : Abstraction),
        this_means_that (.compile (the_opposite_of the_one_way_as_a_fact) an_encoding and_then)
          = this_means_that (.execute FACT.Truth an_encoding and_then))
    ∧ (∀ (an_encoding : Encoding) (and_then : Abstraction),
        Abstraction.compile (the_opposite_of the_one_way_as_a_fact) an_encoding and_then ≠ .execute FACT.Truth an_encoding and_then)
    ∧ (¬ ∃ read_it_back : Number → Abstraction, ∀ an_abstraction : Abstraction, read_it_back (this_means_that an_abstraction) = an_abstraction)
    ∧ (∀ (is_a_fact : FACT) (an_encoding : Encoding) (and_then : Abstraction),
        what_the_cards_say (.compile is_a_fact an_encoding and_then) = true :: what_the_cards_say and_then
      ∧ what_the_cards_say (.execute is_a_fact an_encoding and_then) = false :: what_the_cards_say and_then)
    ∧ (∀ (an_encoding : Encoding) (and_then : Abstraction),
        this_means_that (.execute FACT.Truth an_encoding and_then)
          = this_means_that (.execute (the_opposite_of the_one_way_as_a_fact) an_encoding and_then))
    ∧ (¬ ∃ read_it_back : Number → List Bool → FACT, ∀ (is_a_fact : FACT) (an_encoding : Encoding) (and_then : Abstraction),
        read_it_back (this_means_that (.execute is_a_fact an_encoding and_then)) (what_the_cards_say (.execute is_a_fact an_encoding and_then)) = is_a_fact) := by
  have the_truth_holds : FACT.Truth.truth := rfl
  have the_one_way_holds : the_one_way_as_a_fact.truth := (using_a_bullshit_ruler _ _).2 (by decide)
  have not_the_other_way : ¬ (the_opposite_of the_one_way_as_a_fact).truth :=
    fun the_other_way => (the_opposite_holds_just_when_the_fact_does_not _).1 the_other_way the_one_way_holds
  have written_false_is_watched_true :
      compiled_on_the_one_way (the_opposite_of the_one_way_as_a_fact) = executed_against_the_one_way FACT.Truth :=
    two_facts_with_one_truth_are_one_fact _ _ (propext ⟨fun both => ⟨the_truth_holds, both.1⟩, fun both => ⟨both.2, the_one_way_holds⟩⟩)
  have watched_true_is_watched_false :
      executed_against_the_one_way FACT.Truth = executed_against_the_one_way (the_opposite_of the_one_way_as_a_fact) :=
    two_facts_with_one_truth_are_one_fact _ _ (propext ⟨fun both => ⟨both.2, both.2⟩, fun both => ⟨the_truth_holds, both.2⟩⟩)
  have read_the_same : ∀ (an_encoding : Encoding) (and_then : Abstraction),
      this_means_that (.compile (the_opposite_of the_one_way_as_a_fact) an_encoding and_then)
        = this_means_that (.execute FACT.Truth an_encoding and_then) := by
    intro _ _; show Number.one _ _ = Number.one _ _; rw [written_false_is_watched_true]
  refine ⟨read_the_same, fun _ _ the_same => Abstraction.noConfusion the_same, ?_, fun _ _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro ⟨read_it_back, it_comes_back⟩
    have written := it_comes_back (.compile (the_opposite_of the_one_way_as_a_fact) δδxᵢ carefully_chosen_variable_names)
    rw [read_the_same, it_comes_back] at written
    exact Abstraction.noConfusion written
  · intro _ _; show Number.one _ _ = Number.one _ _; rw [watched_true_is_watched_false]
  · intro ⟨read_it_back, it_comes_back⟩
    have the_truth := it_comes_back FACT.Truth δδxᵢ carefully_chosen_variable_names
    have the_way_back := it_comes_back (the_opposite_of the_one_way_as_a_fact) δδxᵢ carefully_chosen_variable_names
    have one_reading : this_means_that (.execute FACT.Truth δδxᵢ carefully_chosen_variable_names)
        = this_means_that (.execute (the_opposite_of the_one_way_as_a_fact) δδxᵢ carefully_chosen_variable_names) := by
      show Number.one _ _ = Number.one _ _; rw [watched_true_is_watched_false]
    rw [one_reading] at the_truth
    have they_are_one : FACT.Truth = the_opposite_of the_one_way_as_a_fact := the_truth.symm.trans the_way_back
    exact not_the_other_way (they_are_one ▸ the_truth_holds)

end the_other_time_direction

section isnt_that_a_daisy
open readers_experience readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_table

open an_interpretation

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
--| census is computed from the seats PRESENT forces, and agrees with the hand count on every argument; Cook's step is exclusive-or within a cell. The polynomial is primitive and irreducible, and that is
--| the whole of "fundamental" claimed.

--|                                                        t²(c−t)x²  −  2ctr²x  +  cr⁴  =  0

--| Linear in c, quadratic in x, cubic in t, quartic in r. Is this the quarter that makes *YOUR* trick work? Or, did the argument not click? ∎ *wink*


--| Also dibs on:
--|      no choice free blow-up of Navier-Stokes
--|      countably infinite krylov polynomial time class of decisions
--|      the interpretation of the Riemann-Hypothesis proof.



--| Sorry.  "Future work."



--| Book me for your next corporate retreat!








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
