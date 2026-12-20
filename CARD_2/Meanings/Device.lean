/-
Meanings, the second part: the pieces of the device in the theory with no choice.

The first part, `Meanings.lean`, is the naturals, the integers and the ratios as interfaces; Episode 13 imports it and
meets them.  This file stands on the other side of Episode 13.  It imports the device and the theory with no choice (a
real is a bracket of two fractions at every stage; nothing under `Meanings/` bills `Classical.choice` but what is written
to show where choice enters) and sets the one in the other.  Nothing in `Measurement` imports it.

Built apart: `lake build Meanings.Device`.
-/
import Measurement.Episode13
import Meanings.Norm             -- a bound on a weighed square: the walls of an operator norm
import Meanings.Real             -- the reals, with no choice: a bracket at every stage
import Meanings.Arithmetic       -- the sum and the product of two reals, with no choice
import Meanings.Signed           -- negatives: what is held and what is owed
import Meanings.Complex          -- the complex numbers: along and across
import Meanings.Quaternion       -- the quaternions: the order of a product is seen
import Meanings.Continuity       -- the moduli the sum and the product already carry
import Meanings.Trigonometry     -- cosine and sine at a rational angle: alternating series as reals
import Meanings.Laws             -- the laws: reals a commutative semiring; signed and complex commutative rings; quaternions a ring, up to being one
import Meanings.Reciprocal       -- one over a real past nothing at a stage handed in, and over; found by looking
import Meanings.Difference       -- the difference of two reals, and one over a signed real apart from nothing
import Meanings.Quarters         -- the four quarters of the exponential, by k counted in fours
import Meanings.Order            -- not past: reflexive, transitive, one both ways; beside keeps it; not total without a click
import Meanings.Pi               -- the arctangent, a real by a whole number, the half turn by Machin
import Meanings.Turns            -- a turn read through its norm: the root of a whole number, cosine and sine, on the circle
import Meanings.Circle           -- the circle at every stage: cosine squared beside sine squared is one, for θ not past one
import Meanings.Baker            -- the baker's transform on records: doubling forgets a bit, the baker keeps it
import Meanings.TheEighthTurn    -- the eighth turn by the series: where cosine and sine cross, and the error past nothing
import Meanings.Gap              -- the gap: parted shows at a finite stage for free; where they part, from not one, is choice
import Meanings.Diagonal         -- the diagonal, with no choice: from any list of reals, one that is none of them
import Meanings.Exponential      -- e to the θ by e to the θ owed is one at every stage; the tangent

namespace Measurement

section what_the_device_dealt_once_and_took_back
open readers_experience the_table an_interpretation readers_interpretation_of_the_experience the_representation assembly_instructions
--| WHAT THE DEVICE DEALT ONCE AND TOOK BACK.  Episode 13 had these on 1 December 2026 and has not now: the fencepost, a card
--| face down, the one proposition of two truths, the arms and the metric on them, matter on the links, the vacuum, the
--| knower's triple, the number distinguished, and the product with any round trip.  Kept here under their old names so the
--| receipts beside them still read.  `marks_sufficient_for_understanding` and `the_planted_polynomial` are the device's
--| `descriptive_marks` and `the_planted_values` renamed; the length lemma is its `describes_a_natural_number`.
def the_fencepost                := bent_card.fencepost Length the_length_of_the_argument
def the_hidden_state_of_things   := the_fencepost.2
abbrev marks_sufficient_for_understanding := descriptive_marks
abbrev the_planted_polynomial    := the_planted_values
theorem even_though_the_computation_can_have_another_interpretation (TTTTT : List FACT) :
    compute_the_length_of (the_length_of_the_argument TTTTT) = TTTTT.length := describes_a_natural_number TTTTT

theorem two_facts_that_are_true_are_one_fact (this that : FACT) (this_is_true : this.truth) (that_is_true : that.truth) :
    this = that := by
  obtain ⟨this_truth, this_click⟩ := this
  obtain ⟨that_truth, that_click⟩ := that
  have the_same_truth : this_truth = that_truth := propext ⟨fun _ => that_is_true, fun _ => this_is_true⟩
  subst the_same_truth
  exact congrArg _ (Subsingleton.elim _ _)

def face_down (k : FACT) : FACT := { truth := ¬ k.truth, click := @instDecidableNot _ k.click }
theorem the_opposite_clicks_the_other_way (k : FACT) :
    the_representation.the_click (face_down k) = ! the_representation.the_click k := by
  obtain ⟨t, c⟩ := k
  cases c <;> rfl
theorem the_force_is_with_us (k : FACT) :
    the_representation.the_click (face_down k) ≠ the_representation.the_click k := by
  rw [the_opposite_clicks_the_other_way]
  cases the_representation.the_click k <;> decide
def maybe_false_can_be_written_T (the_knowers_bit : FACT) : Prop :=
  the_representation.the_click (face_down the_knowers_bit) ≠ the_representation.the_click the_knowers_bit

def laid_face_down (a_card : Int × Int) : Int × Int := (a_card.1, - a_card.2)
def the_two_cards_apart (a_card : Int × Int) : Int × Int :=
  (a_card.1 - (laid_face_down a_card).1, a_card.2 - (laid_face_down a_card).2)
def the_step_of_a_turn (n : Int) : Int × Int := (n, 1)
def QED_by_RFL : an_interpretation := an_interpretation.assume ast₀

def the_absurd_product_whatever_the_round_trip (any_round_trip : Int) (this_card that_card : Int × Int) : Int × Int :=
  (this_card.1 * that_card.1 + any_round_trip * this_card.2 * that_card.2, this_card.1 * that_card.2 + this_card.2 * that_card.1)
theorem the_absurd_product_is_the_one_with_the_devices_round_trip (this_card that_card : Int × Int) :
    the_absurd_product this_card that_card = the_absurd_product_whatever_the_round_trip the_round_trip this_card that_card := rfl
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

--| A formula of places and whole numbers: what a native run and the device both compute.
inductive Formula where
  | place : Nat → Formula
  | whole : Int → Formula
  | beside : Formula → Formula → Formula
  | less : Formula → Formula → Formula
  | eachForEach : Formula → Formula → Formula

def what_the_jar_holds : Jar → Area
  | .color _ inside            => inside
  | .bang _ rest               => what_the_jar_holds rest
  | .superposition _ before _  => what_the_jar_holds before

def the_arms : List Direction := [(true, true), (true, false), (false, true), (false, false)]
def along (table : Direction → Direction → Int) (direction : Direction → Int) : Int :=
  (the_arms.map fun this => (the_arms.map fun that => table this that * direction this * direction that).sum).sum
def the_metric_on_the_arms (this that : Direction) : Int :=
  if this = that then (if do_these_click? this.1 this.2 then 1 else -1) else 0
def the_source_on_the_arms (this that : Direction) : Int :=
  if this = that then (the_arm_weight this.1 this.2 : Int) else 0
def the_pairs_of_arms : List (Direction × Direction) :=
  [((true, true), (true, false)), ((true, true), (false, true)), ((true, true), (false, false)),
   ((true, false), (false, true)), ((true, false), (false, false)), ((false, true), (false, false))]

--| Matter on the links: a state at every site, carried back along a link and set against the near state, or against itself.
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
def the_current_in_the_link {n : Nat} (state : Site4 n → Turns) (way : Direction) (x : Site4 n) (X : Turns) : Turns :=
  the_turns_product (the_turns_conjugate (state x)) (the_turns_product X (state (the_step way x)))
def the_whole_turn_on_every_link {n : Nat} : Torus4 n := fun _ _ => the_whole_turn 1
def no_state {n : Nat} : Site4 n → Turns := fun _ => (0, 0, 0, 0)
def what_multiplies_the_move_of_the_squares {n : Nat} (U : Torus4 n) (way : Direction) (x : Site4 n) (X : Turns) :
    List (Direction × Site4 n) → Int
  | [] => 0
  | (other, behind) :: rest =>
      the_first_variation_of_the_turns (the_square4 U way other x)
          (the_turns_holonomy X (U other (the_step way x)) (U way (the_step other x)) (U other x))
        + the_first_variation_of_the_turns (the_square4 U other way behind)
          (the_turns_holonomy (U other behind) X (U other (the_step way behind)) (U way behind))
        + what_multiplies_the_move_of_the_squares U way x X rest
def what_multiplies_the_move_of_the_state {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way : Direction) (x : Site4 n)
    (Y : Turns) : Int :=
  (the_turns_product (the_turns_conjugate Y) (the_turns_product (U way x) (state (the_step way x)))).1
    + (the_turns_product (the_turns_conjugate (state x)) Y).1 + (the_turns_product (the_turns_conjugate Y) (state x)).1
def the_state_stands_still_at_the_site {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way : Direction) (x : Site4 n) : Prop :=
  ∀ Y : Turns, what_multiplies_the_move_of_the_state state U way x Y = 0

--| The knower's triple: three coins in four clauses, and the two schedules of signs.
def the_third_coin : Area := varAt 2
def a_triple : Sum := .add cookFACT varA varB (.add cookFACT the_third_coin the_third_coin (.zero True varA))
def four_triples : Product := .mul cookFACT a_triple a_triple (.mul cookFACT a_triple a_triple (.origin cookFACT))
def the_knowers_triple : Basis := .basis cookFACT four_triples phi_accept (.null_space cookFACT)
def by_the_signs (signs : List Bool) : Schedule := fun slot => if signs.getD slot true then .euclidean else .negated
def an_odd_number_are_true : Schedule :=
  by_the_signs [true, true, true, true,   false, false, true, true,   false, true, false, false,   true, false, false, false]
def an_even_number_are_true : Schedule :=
  by_the_signs [false, false, false, false,   false, true, true, true,   true, false, true, true,   true, true, false, false]

--| A number is distinguished: the polynomial has a root when the reader is the count, and none when it reads one cell everywhere.
def there_is_a_root_for (reader : List FACT → Nat) : Bool :=
  decide (4 * (bent_card.the_exact_Taylor_series_degree Nat reader * bent_card.the_length_of_the_path_from_here_to_there Nat reader)
            ≤ bent_card.the_measurement_degrees_of_freedom Nat reader * bent_card.the_measurement_degrees_of_freedom Nat reader)
def a_number_is_distinguished : FACT :=
  IT_CLICKS (there_is_a_root_for List.length = true ∧ there_is_a_root_for (fun _ => [FACT.Truth].length) = false)

--| What is kept of a decision, and that the same is kept of both.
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

--| Raising, the sixteen tables, the deviation, and the first step on the number distinguished.
def more_power_baby! : Area → Area → Area
  | _, .tree _      => ast₁
  | monomial, .dt _ _ the_rest_of_the_terms => monomial * more_power_baby! monomial the_rest_of_the_terms
theorem the_cromulence_of_the_truth (T : Area) : does_the_compiler_know? T = true ↔ 0 < compute_the_length_of T := by
  cases T with
  | tree _ => exact ⟨fun obviously_true => Bool.noConfusion obviously_true,
                     fun obviously_false => absurd obviously_false (Nat.lt_irrefl 0)⟩
  | dt _three_ _card_ _monte_ => exact ⟨fun _heads_ => Nat.succ_pos _, fun _tails_ => rfl⟩
def reading_peoples_tables : List ((Bool × Bool) × (Bool × Bool)) :=
  [true, false].flatMap fun t0 => [true, false].flatMap fun t1 => [true, false].flatMap fun t2 => [true, false].map fun t3 =>
    ((t0, t1), (t2, t3))
def knowing_what_their_models_were (step : (Bool × Bool) × (Bool × Bool)) : Area := the_proposed_behavior_of_the_device step.1.1 step.1.2
def knowing_what_they_keep (step : (Bool × Bool) × (Bool × Bool)) : Area := the_proposed_behavior_of_the_device step.2.1 step.2.2
def the_deviation (here there : Area × Area) : Area :=
  (here.1 * there.2 - there.1 * here.2) + (there.1 * here.2 - here.1 * there.2)
def under_the_resolution (scale : Area) (here there : Area × Area) : Prop :=
  the_deviation here there * scale * the_fencepost.1 < here.2 * there.2 * the_fencepost.2
instance (scale : Area) (here there : Area × Area) : Decidable (under_the_resolution scale here there) :=
  inferInstanceAs (Decidable (_ < _))
def an_apparent_product_of_arbitrary_numbers : Area := the_length_of_the_argument the_basis.the_reading * an_exclusive_choice

abbrev TheReadersSeat := List FACT → Nat
def the_card_of_the_number : CarrierProcess TheReadersSeat := { symbol := a_number_is_distinguished, quarter := .zero FACT.Truth }
instance the_mark_of_the_number : DISTINGUISHABLE TheReadersSeat the_card_of_the_number :=
  { fact := a_number_is_distinguished
    symbol := a_distinct_truth.symbol
    different? := fun _ => there_is_a_root_for List.length = true ∧ there_is_a_root_for (fun _ => [FACT.Truth].length) = false
    not_the_same := fun _ => inferInstance }
noncomputable def the_crossing_of_the_number :=
  STEP1_NAME_THE_LEDGER_AND_MARK_IT_WITH_THE_SYMBOL_OF_THE_NOWTRINO TheReadersSeat the_card_of_the_number the_first_card
    a_number_is_distinguished
instance : Inhabited (@DISTINGUISHABLE.symbol FACT the_first_card the_crossing_of_the_number) := instInhabitedProp

--| Gauss's equation: the table against itself on two pairs of arms, and its contraction by the signs of three and one.
def the_curvature_across (table : Direction → Direction → Int) (a b c d : Direction) : Int :=
  table a c * table b d - table a d * table b c
def the_contraction_of (table : Direction → Direction → Int) (b d : Direction) : Int :=
  (the_arms.map fun a => the_metric_on_the_arms a a * the_curvature_across table a b a d).sum
end what_the_device_dealt_once_and_took_back

section the_walls_of_the_jar
--| THE WALLS OF THE JAR, as fractions over sixty-five.  The printed number's: the natural read, and that and the twenty-nine.
--| The other root's: the natural inferred, and that and the twenty-nine.
def the_jars_low_wall : Meanings.Fraction := ⟨8905, 65, by decide⟩
def the_jars_high_wall : Meanings.Fraction := ⟨8934, 65, by decide⟩
def the_other_jars_low_wall : Meanings.Fraction := ⟨2730, 65, by decide⟩
def the_other_jars_high_wall : Meanings.Fraction := ⟨2759, 65, by decide⟩
end the_walls_of_the_jar

section where_they_part
--| WHERE THEY PART, WITH THE CLICK.  Handed a decision of whether there is a stage where they part, the stage comes from
--| that they are not one, with no choice: Markov's principle is the click on the existence, not the search.
theorem where_they_part_with_the_click (x y : Meanings.Bracketed) [parted : Decidable (∃ n m, x.PartedAt y n m)]
    (not_one : ¬ x.Same y) : ∃ n m, x.PartedAt y n m :=
  match parted with
  | isTrue h => h
  | isFalse nowhere => absurd (fun n m =>
      ⟨Nat.not_lt.mp fun lt => nowhere ⟨n, m, Or.inl (Nat.not_le.mpr lt)⟩,
       Nat.not_lt.mp fun lt => nowhere ⟨n, m, Or.inr (Nat.not_le.mpr lt)⟩⟩) not_one
end where_they_part

section the_pieces_of_the_device
--| THE PIECES OF THE DEVICE.  These stood in Episode 13 until it was cut to what it uses (24 November 2026) and were kept
--| in Measurement/the_receipts.lean.  They are set here in the order they stood, against Episode 13 as it now is: the
--| readings as the naturals, the integers and the ratios; the norm, the roots and the printed number as reals; the crank,
--| the halving and the table's powers as one root; the turns, the half turn and the branch never taken; the baker, the
--| gap and the diagonal.  Their margins are in the_receipts.lean and in AGENTS.md.
open readers_experience the_table
set_option autoImplicit false
local infix:50 " ≐ " => Meanings.Bracketed.Same

def the_area_read_as_the_naturals := Meanings.looks_like_ℕ_to_lean.correspondence (α := Area)
def the_account_read_as_the_integers := Meanings.looks_like_ℤ_to_lean.correspondence (α := an_interpretation)
def two_accounts_read_as_the_ratios := Meanings.looks_like_ℤ_to_lean.ratioCorrespondence (α := an_interpretation)

theorem there_is_always_one_more_area (a : Area) : ∃ b, a < b :=
  Meanings.looks_like_ℕ_to_lean.nothing_counted_is_largest a

theorem no_walk_down_the_areas_goes_on_forever : WellFounded (fun a b : Area => a < b) :=
  Meanings.looks_like_ℕ_to_lean.less_is_well_founded

theorem the_first_area_where_a_statement_holds (the_statement : Area → Prop)
    (read_alike : Meanings.looks_like_ℕ_to_lean.by_this_isomorphic_map the_statement) (a : Area) (holds : the_statement a) :
    ∃ b, the_statement b ∧ ∀ c, c < b → ¬ the_statement c :=
  Meanings.looks_like_ℕ_to_lean.the_least_counted_without_the_click the_statement read_alike a holds

def the_table_taken_from_the_same (N D : Int) : Table :=
  fun a b => the_scaled_identity (13 * N) a b - D * the_full_table a b
def the_residual_of_the_pair (N D : Int) : Int := 13 * (N * N) - 36 * (N * D) + 18 * (D * D)

def weighed_by_its_coin (table : Table) : Table := fun a b => (the_coin_weight a : Int) * table a b

def the_weighed_square (v : Bool → Int) : Int := 18 * (v true * v true) + 5 * (v false * v false)

theorem the_table_refines_as_written (v : Bool → Int) :
    the_refine the_full_table v true = 18 * v true + 5 * v false
      ∧ the_refine the_full_table v false = 18 * v true + 18 * v false := ⟨rfl, rfl⟩

theorem the_table_is_never_past_seven_hundred_and_fifty_six (v : Bool → Int) :
    the_weighed_square (the_refine the_full_table v) ≤ 756 * the_weighed_square v := by
  simp only [the_weighed_square, (the_table_refines_as_written v).1, (the_table_refines_as_written v).2]
  exact Meanings.a_bound_on_the_weighed_square 18 5 18 5 18 18 756 _ _ (by decide) (by decide)

def the_norm_as_a_real := Meanings.theNorm.bracketed
def the_base_the_derivative_leaves_alone := Meanings.theBaseTheDerivativeLeavesAlone

theorem the_printed_digits_are_in_the_norms_bracket :
    324 * Meanings.theNorm.cut 20 * 10 ^ 24 ≤ 137011290548979457087737300 * (65 * 2 ^ 20)
      ∧ 137011290548979457087737300 * (65 * 2 ^ 20) ≤ 324 * (Meanings.theNorm.cut 20 + 1) * 10 ^ 24 := by decide

theorem the_tables_polynomial_holds_nothing_at_both_roots :
    (Meanings.theTablesPolynomialAt Meanings.theUpperRoot).HoldsNothingAt 0
      ∧ (Meanings.theTablesPolynomialAt Meanings.theLowerRoot).HoldsNothingAt 0
      ∧ ¬ (Meanings.theTablesPolynomialAt (Meanings.SignedReal.ofNat 10)).HoldsNothingAt 0 := by decide +kernel

theorem the_quarter_turn_as_a_number_twice_is_one_owed :
    (Meanings.ComplexReal.quarterTurn * Meanings.ComplexReal.quarterTurn).Same (-Meanings.ComplexReal.ofNat 1) :=
  Meanings.the_quarter_turn_twice_is_one_owed

theorem the_turned_tables_polynomial_holds_nothing_at_its_two_roots_and_not_at_eighteen :
    (Meanings.theTurnedPolynomialAt Meanings.theTurnedRoot).HoldsNothingAt 0
      ∧ (Meanings.theTurnedPolynomialAt Meanings.theOtherTurnedRoot).HoldsNothingAt 0
      ∧ ¬ (Meanings.theTurnedPolynomialAt (Meanings.ComplexReal.ofNat 18)).HoldsNothingAt 0 := by decide +kernel

theorem the_turns_as_numbers :
    (Meanings.QuaternionReal.i * Meanings.QuaternionReal.j).Same Meanings.QuaternionReal.k
      ∧ (Meanings.QuaternionReal.j * Meanings.QuaternionReal.i).Same (-Meanings.QuaternionReal.k)
      ∧ (Meanings.QuaternionReal.k * Meanings.QuaternionReal.k).Same (-Meanings.QuaternionReal.ofNat 1)
      ∧ ¬ (Meanings.QuaternionReal.i * Meanings.QuaternionReal.j).Same (Meanings.QuaternionReal.j * Meanings.QuaternionReal.i) :=
  ⟨Meanings.i_by_j_is_k, Meanings.j_by_i_is_k_owed, Meanings.k_twice_is_one_owed, Meanings.i_by_j_is_not_j_by_i⟩

def the_action_of_the_weighed_table (h : Bool → Int) : Int := the_action_of (weighed_by_its_coin the_full_table) h

theorem the_action_of_the_weighed_table_written (h : Bool → Int) :
    the_action_of_the_weighed_table h = 324 * (h true * h true) + 90 * (h true * h false) + 90 * (h true * h false) + 90 * (h false * h false) := by
  show h true * (18 * 18 * h true + 18 * 5 * h false) + h false * (5 * 18 * h true + 5 * 18 * h false) = _
  simp only [Int.mul_add]; ac_nf

theorem the_remainder_is_never_negative (h : Bool → Int) : 0 ≤ the_action_of_the_weighed_table h := by
  rw [the_action_of_the_weighed_table_written]
  exact Meanings.the_form_is_never_negative 324 90 90 _ _ (by decide) (by decide)

theorem the_remainder_is_bounded_by_the_norm_in_every_direction (h : Bool → Int) :
    the_action_of_the_weighed_table h ≤ 28 * the_weighed_square h := by
  have f := Meanings.the_form_is_never_negative 180 (-90) 50 (h true) (h false) (by decide) (by decide)
  rw [the_action_of_the_weighed_table_written]; unfold the_weighed_square
  omega

def a_turn_of_the_crank_for (c t m : Int) (p : Int × Int) : Int × Int :=
  (c * (p.1 * p.1) - m * (p.2 * p.2), (c + c) * (p.1 * p.2) - (t + t) * (p.2 * p.2))

def the_distance_up_for (c t : Int) (p : Int × Int) : Int × Int := (c * p.1 - t * p.2, - p.2)
def the_distance_down_for (c t : Int) (p : Int × Int) : Int × Int := (c * p.1 - t * p.2, p.2)

theorem a_turn_squares_the_distance_for (c t m ρ : Int) (round_trip : ρ = t * t - c * m) (p : Int × Int) :
    the_distance_up_for c t (a_turn_of_the_crank_for c t m p)
        = ((the_distance_up_for c t p).1 * (the_distance_up_for c t p).1 + ρ * (the_distance_up_for c t p).2 * (the_distance_up_for c t p).2,
           (the_distance_up_for c t p).1 * (the_distance_up_for c t p).2 + (the_distance_up_for c t p).2 * (the_distance_up_for c t p).1)
      ∧ the_distance_down_for c t (a_turn_of_the_crank_for c t m p)
        = ((the_distance_down_for c t p).1 * (the_distance_down_for c t p).1 + ρ * (the_distance_down_for c t p).2 * (the_distance_down_for c t p).2,
           (the_distance_down_for c t p).1 * (the_distance_down_for c t p).2 + (the_distance_down_for c t p).2 * (the_distance_down_for c t p).1) := by
  obtain ⟨N, D⟩ := p
  subst round_trip
  simp only [the_distance_up_for, the_distance_down_for, a_turn_of_the_crank_for]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> dsimp only <;>
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> ac_nf <;> omega

theorem the_round_trip_is_the_trace_half_squared_less_the_coefficient_by_the_memory : the_round_trip = 18 * 18 - 13 * 18 := by decide

def a_turn_of_the_crank : Int × Int → Int × Int := a_turn_of_the_crank_for 13 18 18
def the_distance_to_the_upper_root : Int × Int → Int × Int := the_distance_up_for 13 18
def the_distance_to_the_lower_root : Int × Int → Int × Int := the_distance_down_for 13 18

theorem a_turn_squares_the_distance (p : Int × Int) :
    the_distance_to_the_upper_root (a_turn_of_the_crank p)
        = the_absurd_product (the_distance_to_the_upper_root p) (the_distance_to_the_upper_root p)
      ∧ the_distance_to_the_lower_root (a_turn_of_the_crank p)
        = the_absurd_product (the_distance_to_the_lower_root p) (the_distance_to_the_lower_root p) := by
  have h := a_turn_squares_the_distance_for 13 18 18 the_round_trip the_round_trip_is_the_trace_half_squared_less_the_coefficient_by_the_memory p
  rw [Int.mul_assoc, Int.mul_assoc] at h
  simp only [the_absurd_product, Int.mul_assoc]
  exact h

theorem a_modulus_from_statements (serves : Nat → Nat → Prop) (continuous : ∀ k, ∃ m, serves k m) :
    ∃ modulus : Nat → Nat, ∀ k, serves k (modulus k) ∧ ∀ m, m < modulus k → ¬ serves k m :=
  Meanings.a_modulus_without_the_click serves continuous

def the_residual_for (c t m N D : Int) : Int := c * (N * N) - (t + t) * (N * D) + m * (D * D)

theorem a_turn_squares_the_residual_for (c t m : Int) (p : Int × Int) :
    the_residual_for c t m (a_turn_of_the_crank_for c t m p).1 (a_turn_of_the_crank_for c t m p).2
      = c * (the_residual_for c t m p.1 p.2 * the_residual_for c t m p.1 p.2) := by
  obtain ⟨N, D⟩ := p
  simp only [the_residual_for, a_turn_of_the_crank_for]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]; ac_nf; omega

theorem a_turns_second_is_twice_the_second_by_the_distance_for (c t m : Int) (p : Int × Int) :
    (a_turn_of_the_crank_for c t m p).2 = (p.2 + p.2) * (c * p.1 - t * p.2) := by
  obtain ⟨N, D⟩ := p
  simp only [a_turn_of_the_crank_for]
  simp only [Int.add_mul, Int.mul_sub]; ac_nf

def on_the_upper_side (p : Int × Int) : Prop := 0 < p.2 ∧ 18 * p.2 < 13 * p.1

theorem the_residual_of_the_pair_is_the_residual_for (N D : Int) :
    the_residual_of_the_pair N D = the_residual_for 13 18 18 N D := by
  unfold the_residual_of_the_pair the_residual_for; omega

theorem a_turn_keeps_the_upper_side (p : Int × Int) (side : on_the_upper_side p) :
    on_the_upper_side (a_turn_of_the_crank p) := by
  obtain ⟨d, a⟩ := side
  have second := a_turns_second_is_twice_the_second_by_the_distance_for 13 18 18 p
  have sq := congrArg Prod.fst (a_turn_squares_the_distance p).1
  simp only [the_distance_to_the_upper_root, the_distance_up_for, the_absurd_product] at sq
  have rt : the_round_trip = 90 := by decide
  rw [rt] at sq
  have nn := Meanings.a_square_is_never_negative (13 * p.1 - 18 * p.2)
  have dd : 0 < p.2 * p.2 := Int.mul_pos d d
  have negneg : 90 * -p.2 * -p.2 = 90 * (p.2 * p.2) := by rw [Int.mul_assoc, Int.neg_mul_neg]
  rw [negneg] at sq
  refine ⟨?_, ?_⟩
  · show 0 < (a_turn_of_the_crank_for 13 18 18 p).2
    rw [second]; exact Int.mul_pos (by omega) (by omega)
  · show 18 * (a_turn_of_the_crank_for 13 18 18 p).2 < 13 * (a_turn_of_the_crank_for 13 18 18 p).1
    have : 13 * (a_turn_of_the_crank_for 13 18 18 p).1 - 18 * (a_turn_of_the_crank_for 13 18 18 p).2
        = (13 * p.1 - 18 * p.2) * (13 * p.1 - 18 * p.2) + 90 * (p.2 * p.2) := sq
    omega

theorem after_a_turn_never_below_the_upper_root (p : Int × Int) :
    0 ≤ the_residual_of_the_pair (a_turn_of_the_crank p).1 (a_turn_of_the_crank p).2 := by
  rw [the_residual_of_the_pair_is_the_residual_for]
  show 0 ≤ the_residual_for 13 18 18 (a_turn_of_the_crank_for 13 18 18 p).1 (a_turn_of_the_crank_for 13 18 18 p).2
  rw [a_turn_squares_the_residual_for]
  exact Int.mul_nonneg (by decide) (Meanings.a_square_is_never_negative _)

def the_crank_distance : Nat → Nat × Nat
  | 0 => (10567204, 685584)
  | k + 1 => ((the_crank_distance k).1 * (the_crank_distance k).1 + 90 * ((the_crank_distance k).2 * (the_crank_distance k).2),
             2 * ((the_crank_distance k).1 * (the_crank_distance k).2))

theorem two_products_under_two_squares (X Y : Nat) : X * Y + X * Y ≤ X * X + Y * Y := by
  rcases Nat.le_total X Y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d X]; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d Y]; omega

theorem a_turn_stays_above (ρ a D : Nat) :
    ρ * ((2 * (a * D)) * (2 * (a * D))) ≤ (a * a + ρ * (D * D)) * (a * a + ρ * (D * D)) := by
  have h := two_products_under_two_squares (a * a) (ρ * (D * D))
  simp only [Nat.two_mul, Nat.mul_add, Nat.add_mul] at h ⊢
  simp only [Nat.mul_comm, Nat.mul_left_comm] at h ⊢
  omega

theorem the_gap_squares (ρ a D g : Nat) (h : a * a = ρ * (D * D) + g) :
    (a * a + ρ * (D * D)) * (a * a + ρ * (D * D)) = ρ * ((2 * (a * D)) * (2 * (a * D))) + g * g := by
  have e : ρ * ((2 * (a * D)) * (2 * (a * D))) = (a * a) * (ρ * (D * D)) + (a * a) * (ρ * (D * D))
      + ((a * a) * (ρ * (D * D)) + (a * a) * (ρ * (D * D))) := by
    simp only [Nat.two_mul, Nat.mul_add, Nat.add_mul]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e, h]
  simp only [Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem the_gap_halves (ρ a D g : Nat) (h : a * a = ρ * (D * D) + g) :
    2 * (g * g) * (D * a) ≤ g * ((2 * (a * D)) * (a * a + ρ * (D * D))) := by
  have le : g ≤ a * a + ρ * (D * D) := by omega
  have := Nat.mul_le_mul_left (2 * g * (D * a)) le
  have e1 : 2 * (g * g) * (D * a) = 2 * g * (D * a) * g := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have e2 : g * ((2 * (a * D)) * (a * a + ρ * (D * D))) = 2 * g * (D * a) * (a * a + ρ * (D * D)) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  rw [e1, e2]; exact this

def the_whole_part_at (k : Nat) : Nat := (the_crank_distance k).1
def the_part_by_the_root_at (k : Nat) : Nat := (the_crank_distance k).2
def the_gap (k : Nat) : Nat := the_whole_part_at k * the_whole_part_at k - 90 * (the_part_by_the_root_at k * the_part_by_the_root_at k)

theorem the_crank_distance_stays_above (k : Nat) : 0 < the_whole_part_at k ∧ 0 < the_part_by_the_root_at k ∧ 90 * (the_part_by_the_root_at k * the_part_by_the_root_at k) ≤ the_whole_part_at k * the_whole_part_at k := by
  induction k with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨ha, hd, h⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · show 0 < the_whole_part_at k * the_whole_part_at k + 90 * (the_part_by_the_root_at k * the_part_by_the_root_at k); have := Nat.mul_pos ha ha; omega
    · show 0 < 2 * (the_whole_part_at k * the_part_by_the_root_at k); have := Nat.mul_pos ha hd; omega
    · exact a_turn_stays_above 90 (the_whole_part_at k) (the_part_by_the_root_at k)

theorem the_gap_of_the_next (k : Nat) : the_gap (k + 1) = the_gap k * the_gap k := by
  have h : the_whole_part_at k * the_whole_part_at k = 90 * (the_part_by_the_root_at k * the_part_by_the_root_at k) + the_gap k := by
    have := (the_crank_distance_stays_above k).2.2; unfold the_gap; omega
  have sq := the_gap_squares 90 (the_whole_part_at k) (the_part_by_the_root_at k) (the_gap k) h
  show (the_whole_part_at k * the_whole_part_at k + 90 * (the_part_by_the_root_at k * the_part_by_the_root_at k)) * (the_whole_part_at k * the_whole_part_at k + 90 * (the_part_by_the_root_at k * the_part_by_the_root_at k)) - 90 * ((2 * (the_whole_part_at k * the_part_by_the_root_at k)) * (2 * (the_whole_part_at k * the_part_by_the_root_at k))) = _
  omega

theorem the_gap_of_the_next_halves (k : Nat) :
    2 * the_gap (k + 1) * (the_part_by_the_root_at k * the_whole_part_at k) ≤ the_gap k * (the_part_by_the_root_at (k + 1) * the_whole_part_at (k + 1)) := by
  have h : the_whole_part_at k * the_whole_part_at k = 90 * (the_part_by_the_root_at k * the_part_by_the_root_at k) + the_gap k := by
    have := (the_crank_distance_stays_above k).2.2; unfold the_gap; omega
  rw [the_gap_of_the_next]
  exact the_gap_halves 90 (the_whole_part_at k) (the_part_by_the_root_at k) (the_gap k) h

theorem a_telescope_step (g g' g0 Yk Yk1 P X0 : Nat) (half : 2 * g' * Yk ≤ g * Yk1) (ih : g * P * X0 ≤ g0 * Yk)
    (pos : 0 < Yk) : g' * (P * 2) * X0 ≤ g0 * Yk1 := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc g' * (P * 2) * X0 * Yk = (2 * g' * Yk) * (P * X0) := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ (g * Yk1) * (P * X0) := Nat.mul_le_mul_right _ half
    _ = (g * P * X0) * Yk1 := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (g0 * Yk) * Yk1 := Nat.mul_le_mul_right _ ih
    _ = g0 * Yk1 * Yk := by simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem the_gap_falls_by_halves (k : Nat) :
    the_gap k * 2 ^ k * (the_part_by_the_root_at 0 * the_whole_part_at 0) ≤ the_gap 0 * (the_part_by_the_root_at k * the_whole_part_at k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    obtain ⟨ha, hd, _⟩ := the_crank_distance_stays_above k
    exact a_telescope_step _ _ _ _ _ _ _ (the_gap_of_the_next_halves k) ih (Nat.mul_pos hd ha)

theorem the_first_gap_is_under_sixteen : the_gap 0 ≤ 16 * (the_part_by_the_root_at 0 * the_whole_part_at 0) := by decide

theorem the_gap_narrows (n : Nat) : the_gap (n + 4) * (n + 1) ≤ the_part_by_the_root_at (n + 4) * the_whole_part_at (n + 4) := by
  have tel := the_gap_falls_by_halves (n + 4)
  have first := the_first_gap_is_under_sixteen
  have two := (Nat.lt_two_pow_self : n < 2 ^ n)
  have pos : 0 < 16 * (the_part_by_the_root_at 0 * the_whole_part_at 0) := by decide
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.pow_add, show (2 : Nat) ^ 4 = 16 by rfl] at tel
  calc the_gap (n + 4) * (n + 1) * (16 * (the_part_by_the_root_at 0 * the_whole_part_at 0))
        ≤ the_gap (n + 4) * 2 ^ n * (16 * (the_part_by_the_root_at 0 * the_whole_part_at 0)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ two)
    _ = the_gap (n + 4) * (2 ^ n * 16) * (the_part_by_the_root_at 0 * the_whole_part_at 0) := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ the_gap 0 * (the_part_by_the_root_at (n + 4) * the_whole_part_at (n + 4)) := tel
    _ ≤ 16 * (the_part_by_the_root_at 0 * the_whole_part_at 0) * (the_part_by_the_root_at (n + 4) * the_whole_part_at (n + 4)) := Nat.mul_le_mul_right _ first
    _ = the_part_by_the_root_at (n + 4) * the_whole_part_at (n + 4) * (16 * (the_part_by_the_root_at 0 * the_whole_part_at 0)) := Nat.mul_comm _ _

theorem the_low_wall_rises_by_the_crank (ρ a D : Nat) (above : ρ * (D * D) ≤ a * a) :
    ρ * D * (a * a + ρ * (D * D)) ≤ ρ * (2 * (a * D)) * a := by
  have := Nat.mul_le_mul_left (ρ * D) above
  simp only [Nat.two_mul, Nat.mul_add, Nat.add_mul] at this ⊢
  simp only [Nat.mul_comm, Nat.mul_left_comm] at this ⊢
  omega

theorem the_high_wall_falls_by_the_crank (ρ a D : Nat) (above : ρ * (D * D) ≤ a * a) :
    (a * a + ρ * (D * D)) * D ≤ a * (2 * (a * D)) := by
  have := Nat.mul_le_mul_right D above
  simp only [Nat.two_mul, Nat.mul_add, Nat.add_mul] at this ⊢
  simp only [Nat.mul_comm, Nat.mul_left_comm] at this ⊢
  omega

def the_root_by_the_crank : Meanings.Bracketed where
  low n := ⟨90 * the_part_by_the_root_at (n + 4), the_whole_part_at (n + 4), (the_crank_distance_stays_above _).1⟩
  high n := ⟨the_whole_part_at (n + 4), the_part_by_the_root_at (n + 4), (the_crank_distance_stays_above _).2.1⟩
  ordered n := by
    show 90 * the_part_by_the_root_at (n + 4) * the_part_by_the_root_at (n + 4) ≤ the_whole_part_at (n + 4) * the_whole_part_at (n + 4)
    rw [Nat.mul_assoc]; exact (the_crank_distance_stays_above _).2.2
  low_rises n := by
    show 90 * the_part_by_the_root_at (n + 4) * the_whole_part_at (n + 1 + 4) ≤ 90 * the_part_by_the_root_at (n + 1 + 4) * the_whole_part_at (n + 4)
    rw [show n + 1 + 4 = n + 4 + 1 by omega]
    exact the_low_wall_rises_by_the_crank 90 (the_whole_part_at (n + 4)) (the_part_by_the_root_at (n + 4)) (the_crank_distance_stays_above _).2.2
  high_falls n := by
    show the_whole_part_at (n + 1 + 4) * the_part_by_the_root_at (n + 4) ≤ the_whole_part_at (n + 4) * the_part_by_the_root_at (n + 1 + 4)
    rw [show n + 1 + 4 = n + 4 + 1 by omega]
    exact the_high_wall_falls_by_the_crank 90 (the_whole_part_at (n + 4)) (the_part_by_the_root_at (n + 4)) (the_crank_distance_stays_above _).2.2
  narrows n := by
    show the_whole_part_at (n + 4) * the_whole_part_at (n + 4) * (n + 1) ≤ 90 * the_part_by_the_root_at (n + 4) * the_part_by_the_root_at (n + 4) * (n + 1) + the_part_by_the_root_at (n + 4) * the_whole_part_at (n + 4)
    have h : the_whole_part_at (n + 4) * the_whole_part_at (n + 4) = 90 * (the_part_by_the_root_at (n + 4) * the_part_by_the_root_at (n + 4)) + the_gap (n + 4) := by
      have := (the_crank_distance_stays_above (n + 4)).2.2; unfold the_gap; omega
    have g := the_gap_narrows n
    rw [h, Nat.add_mul, Nat.mul_assoc 90 (the_part_by_the_root_at (n + 4))]
    omega

theorem the_crank_and_the_halving_are_one_root :
    the_root_by_the_crank.Same Meanings.theRootOfNinety.bracketed := by
  intro n m
  have above_n := (the_crank_distance_stays_above (n + 4)).2.2
  have above_m := (the_crank_distance_stays_above (m + 4)).2.2
  have four : ∀ j : Nat, 4 ^ j = 2 ^ j * 2 ^ j := fun j => by rw [← Nat.mul_pow]
  have holds_m := Meanings.theRootOfNinety_holds_the_root m
  have holds_n := Meanings.theRootOfNinety_holds_the_root n
  rw [four] at holds_m holds_n
  constructor
  · show 90 * the_part_by_the_root_at (n + 4) * 2 ^ m ≤ (Meanings.theRootOfNinety.cut m + 1) * the_whole_part_at (n + 4)
    apply Nat.mul_self_le_mul_self_iff.1
    have big := Nat.mul_le_mul above_n (Nat.le_of_lt holds_m.2)
    calc 90 * the_part_by_the_root_at (n + 4) * 2 ^ m * (90 * the_part_by_the_root_at (n + 4) * 2 ^ m)
          = 90 * (the_part_by_the_root_at (n + 4) * the_part_by_the_root_at (n + 4)) * (90 * (2 ^ m * 2 ^ m)) := by
            simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ the_whole_part_at (n + 4) * the_whole_part_at (n + 4) * ((Meanings.theRootOfNinety.cut m + 1) * (Meanings.theRootOfNinety.cut m + 1)) := big
      _ = (Meanings.theRootOfNinety.cut m + 1) * the_whole_part_at (n + 4) * ((Meanings.theRootOfNinety.cut m + 1) * the_whole_part_at (n + 4)) := by
            simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  · show Meanings.theRootOfNinety.cut n * the_part_by_the_root_at (m + 4) ≤ the_whole_part_at (m + 4) * 2 ^ n
    apply Nat.mul_self_le_mul_self_iff.1
    have big := Nat.mul_le_mul holds_n.1 (Nat.le_refl (the_part_by_the_root_at (m + 4) * the_part_by_the_root_at (m + 4)))
    have big2 := Nat.mul_le_mul_left (2 ^ n * 2 ^ n) above_m
    calc Meanings.theRootOfNinety.cut n * the_part_by_the_root_at (m + 4) * (Meanings.theRootOfNinety.cut n * the_part_by_the_root_at (m + 4))
          = Meanings.theRootOfNinety.cut n * Meanings.theRootOfNinety.cut n * (the_part_by_the_root_at (m + 4) * the_part_by_the_root_at (m + 4)) := by
            simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ 90 * (2 ^ n * 2 ^ n) * (the_part_by_the_root_at (m + 4) * the_part_by_the_root_at (m + 4)) := big
      _ = 2 ^ n * 2 ^ n * (90 * (the_part_by_the_root_at (m + 4) * the_part_by_the_root_at (m + 4))) := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ 2 ^ n * 2 ^ n * (the_whole_part_at (m + 4) * the_whole_part_at (m + 4)) := big2
      _ = the_whole_part_at (m + 4) * 2 ^ n * (the_whole_part_at (m + 4) * 2 ^ n) := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

def the_printed_number_as_a_real : Meanings.Bracketed :=
  (Meanings.Bracketed.ofFraction ⟨324, 65, by decide⟩).mul ((Meanings.Bracketed.ofNat 18).add the_root_by_the_crank)

theorem the_cranks_low_wall_is_past_its_first (j : Nat) : (the_root_by_the_crank.low 0).le (the_root_by_the_crank.low j) := by
  have h := the_root_by_the_crank.low_rises_by 0 j
  rwa [Nat.zero_add] at h

theorem the_cranks_high_wall_is_under_its_first (j : Nat) : (the_root_by_the_crank.high j).le (the_root_by_the_crank.high 0) := by
  have h := the_root_by_the_crank.high_falls_by 0 j
  rwa [Nat.zero_add] at h

theorem at_the_cranks_first_stage_the_walls_are_in_the_jar :
    the_jars_low_wall.le ((⟨324, 65, by decide⟩ : Meanings.Fraction).mul ((⟨18, 1, Nat.one_pos⟩ : Meanings.Fraction).add (the_root_by_the_crank.low 0)))
      ∧ ((⟨324, 65, by decide⟩ : Meanings.Fraction).mul ((⟨18, 1, Nat.one_pos⟩ : Meanings.Fraction).add (the_root_by_the_crank.high 0))).le the_jars_high_wall := by
  decide +kernel

theorem the_low_wall_is_never_under_the_jar (n : Nat) : the_jars_low_wall.le (the_printed_number_as_a_real.low n) :=
  Meanings.Fraction.le_trans at_the_cranks_first_stage_the_walls_are_in_the_jar.1
    (Meanings.Fraction.mul_le_mul (Meanings.Fraction.le_refl _)
      (Meanings.Fraction.add_le_add (Meanings.Fraction.le_refl _) (the_cranks_low_wall_is_past_its_first _)))

theorem the_high_wall_is_never_over_the_jar (n : Nat) : (the_printed_number_as_a_real.high n).le the_jars_high_wall :=
  Meanings.Fraction.le_trans
    (Meanings.Fraction.mul_le_mul (Meanings.Fraction.le_refl _)
      (Meanings.Fraction.add_le_add (Meanings.Fraction.le_refl _) (the_cranks_high_wall_is_under_its_first _)))
    at_the_cranks_first_stage_the_walls_are_in_the_jar.2

theorem eighteen_beside_the_root_is_the_norm :
    ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed).Same Meanings.theNorm.bracketed := by
  intro n m
  constructor
  · have hr := Meanings.theRootOfNinety.bracketed.low_under_high (2 * n + 1) m
    unfold Meanings.Fraction.le at hr ⊢
    show (18 * 2 ^ (2 * n + 1) + Meanings.theRootOfNinety.cut (2 * n + 1) * 1) * 2 ^ m
      ≤ (18 * 2 ^ m + Meanings.theRootOfNinety.cut m + 1) * (1 * 2 ^ (2 * n + 1))
    change Meanings.theRootOfNinety.cut (2 * n + 1) * 2 ^ m ≤ (Meanings.theRootOfNinety.cut m + 1) * 2 ^ (2 * n + 1) at hr
    generalize 2 ^ (2 * n + 1) = A at *
    generalize 2 ^ m = B at *
    simp only [Nat.add_mul, Nat.mul_one, Nat.one_mul] at hr ⊢
    simp only [Nat.mul_comm, Nat.mul_left_comm] at hr ⊢
    omega
  · have hr := Meanings.theRootOfNinety.bracketed.low_under_high n (2 * m + 1)
    unfold Meanings.Fraction.le at hr ⊢
    show (18 * 2 ^ n + Meanings.theRootOfNinety.cut n) * (1 * 2 ^ (2 * m + 1))
      ≤ (18 * 2 ^ (2 * m + 1) + (Meanings.theRootOfNinety.cut (2 * m + 1) + 1) * 1) * 2 ^ n
    change Meanings.theRootOfNinety.cut n * 2 ^ (2 * m + 1) ≤ (Meanings.theRootOfNinety.cut (2 * m + 1) + 1) * 2 ^ n at hr
    generalize 2 ^ (2 * m + 1) = A at *
    generalize 2 ^ n = B at *
    simp only [Nat.add_mul, Nat.mul_one, Nat.one_mul] at hr ⊢
    simp only [Nat.mul_comm, Nat.mul_left_comm] at hr ⊢
    omega

theorem the_printed_number_is_one_with_the_halvings :
    the_printed_number_as_a_real.Same ((Meanings.Bracketed.ofFraction ⟨324, 65, by decide⟩).mul Meanings.theNorm.bracketed) :=
  Meanings.Bracketed.mul_same (Meanings.Bracketed.same_refl _)
    (Meanings.Bracketed.same_trans
      (Meanings.Bracketed.add_same (Meanings.Bracketed.same_refl _) the_crank_and_the_halving_are_one_root)
      eighteen_beside_the_root_is_the_norm)

theorem the_cranks_low_wall_is_under_any_square_past_ninety (V : Meanings.Fraction)
    (hV : 90 * (V.under * V.under) ≤ V.over * V.over) (j : Nat) : (the_root_by_the_crank.low j).le V := by
  show 90 * the_part_by_the_root_at (j + 4) * V.under ≤ V.over * the_whole_part_at (j + 4)
  apply Nat.mul_self_le_mul_self_iff.1
  have s := (the_crank_distance_stays_above (j + 4)).2.2
  generalize the_part_by_the_root_at (j + 4) = D at *
  generalize the_whole_part_at (j + 4) = a at *
  have m1 := Nat.mul_le_mul_right (90 * (V.under * V.under)) s
  have m2 := Nat.mul_le_mul_left (a * a) hV
  calc 90 * D * V.under * (90 * D * V.under) = 90 * (D * D) * (90 * (V.under * V.under)) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ a * a * (90 * (V.under * V.under)) := m1
    _ ≤ a * a * (V.over * V.over) := m2
    _ = V.over * a * (V.over * a) := by ac_rfl

theorem the_cranks_high_wall_is_past_any_square_under_ninety (W : Meanings.Fraction)
    (hW : W.over * W.over ≤ 90 * (W.under * W.under)) (j : Nat) : W.le (the_root_by_the_crank.high j) := by
  show W.over * the_part_by_the_root_at (j + 4) ≤ the_whole_part_at (j + 4) * W.under
  apply Nat.mul_self_le_mul_self_iff.1
  have s := (the_crank_distance_stays_above (j + 4)).2.2
  generalize the_part_by_the_root_at (j + 4) = D at *
  generalize the_whole_part_at (j + 4) = a at *
  have m1 := Nat.mul_le_mul_right (D * D) hW
  have m2 := Nat.mul_le_mul_left (W.under * W.under) s
  calc W.over * D * (W.over * D) = W.over * W.over * (D * D) := by ac_rfl
    _ ≤ 90 * (W.under * W.under) * (D * D) := m1
    _ = W.under * W.under * (90 * (D * D)) := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ W.under * W.under * (a * a) := m2
    _ = a * W.under * (a * W.under) := by ac_rfl

def the_printed_digits : Meanings.Fraction := ⟨137011290548979457087737300, 10 ^ 24, by decide⟩
def the_printed_digits_and_one : Meanings.Fraction :=
  ⟨137011290548979457087737301, 10 ^ 24, by decide⟩

def the_root_the_digits_and_one_ask : Meanings.Fraction :=
  ⟨65 * 137011290548979457087737301 - 18 * 324 * 10 ^ 24, 324 * 10 ^ 24, by decide⟩
def the_root_the_digits_ask : Meanings.Fraction :=
  ⟨65 * 137011290548979457087737300 - 18 * 324 * 10 ^ 24, 324 * 10 ^ 24, by decide⟩

theorem the_digits_ask_a_root_past_and_under_ninety :
    90 * (the_root_the_digits_and_one_ask.under * the_root_the_digits_and_one_ask.under)
        ≤ the_root_the_digits_and_one_ask.over * the_root_the_digits_and_one_ask.over
      ∧ the_root_the_digits_ask.over * the_root_the_digits_ask.over
        ≤ 90 * (the_root_the_digits_ask.under * the_root_the_digits_ask.under) := by
  decide

theorem the_fraction_by_eighteen_and_what_the_digits_ask_is_the_digits :
    ((⟨324, 65, by decide⟩ : Meanings.Fraction).mul
        ((⟨18, 1, Nat.one_pos⟩ : Meanings.Fraction).add the_root_the_digits_and_one_ask)).le the_printed_digits_and_one
      ∧ the_printed_digits.le ((⟨324, 65, by decide⟩ : Meanings.Fraction).mul
        ((⟨18, 1, Nat.one_pos⟩ : Meanings.Fraction).add the_root_the_digits_ask)) := by
  decide

theorem the_printed_digits_are_the_reals_floor (n : Nat) :
    the_printed_digits.le (the_printed_number_as_a_real.high n)
      ∧ (the_printed_number_as_a_real.low n).le the_printed_digits_and_one :=
  ⟨Meanings.Fraction.le_trans the_fraction_by_eighteen_and_what_the_digits_ask_is_the_digits.2
    (Meanings.Fraction.mul_le_mul (Meanings.Fraction.le_refl _)
      (Meanings.Fraction.add_le_add (Meanings.Fraction.le_refl _)
        (the_cranks_high_wall_is_past_any_square_under_ninety _ the_digits_ask_a_root_past_and_under_ninety.2 _))),
   Meanings.Fraction.le_trans
    (Meanings.Fraction.mul_le_mul (Meanings.Fraction.le_refl _)
      (Meanings.Fraction.add_le_add (Meanings.Fraction.le_refl _)
        (the_cranks_low_wall_is_under_any_square_past_ninety _ the_digits_ask_a_root_past_and_under_ninety.1 _)))
    the_fraction_by_eighteen_and_what_the_digits_ask_is_the_digits.1⟩

theorem the_norm_is_past_nothing_at_the_tenth_stage : 0 < (Meanings.theNorm.bracketed.low 10).over := by decide

def the_lower_root_as_a_real : Meanings.Bracketed :=
  (Meanings.Bracketed.ofNat 234).mul (Meanings.theNorm.bracketed.reciprocal 10 the_norm_is_past_nothing_at_the_tenth_stage)

theorem the_two_roots_multiply_to_the_determinant :
    (Meanings.theNorm.bracketed.mul the_lower_root_as_a_real).Same (Meanings.Bracketed.ofNat 234) :=
  Meanings.Bracketed.same_trans (Meanings.Bracketed.same_symm (Meanings.Bracketed.mul_assoc _ _ _))
    (Meanings.Bracketed.same_trans
      (Meanings.Bracketed.mul_same (Meanings.Bracketed.mul_comm _ _) (Meanings.Bracketed.same_refl _))
      (Meanings.Bracketed.same_trans (Meanings.Bracketed.mul_assoc _ _ _)
        (Meanings.Bracketed.same_trans
          (Meanings.Bracketed.mul_same (Meanings.Bracketed.same_refl _) (Meanings.Bracketed.mul_reciprocal _ _ _))
          (Meanings.Bracketed.mul_one _))))

def the_other_printed_root_as_a_real : Meanings.Bracketed :=
  (Meanings.Bracketed.ofFraction ⟨324, 65, by decide⟩).mul the_lower_root_as_a_real

theorem at_the_tenth_stage_the_other_walls_are_in_the_jar :
    the_other_jars_low_wall.le ((⟨324, 65, by decide⟩ : Meanings.Fraction).mul ((⟨234, 1, Nat.one_pos⟩ : Meanings.Fraction).mul
        ((Meanings.theNorm.bracketed.high 10).recip
          (Meanings.theNorm.bracketed.high_pos 10 the_norm_is_past_nothing_at_the_tenth_stage (Nat.le_refl 10)))))
      ∧ ((⟨324, 65, by decide⟩ : Meanings.Fraction).mul ((⟨234, 1, Nat.one_pos⟩ : Meanings.Fraction).mul
          ((Meanings.theNorm.bracketed.low 10).recip the_norm_is_past_nothing_at_the_tenth_stage))).le
          the_other_jars_high_wall := by
  decide +kernel

theorem the_other_low_wall_is_never_under_its_jar (n : Nat) :
    the_other_jars_low_wall.le (the_other_printed_root_as_a_real.low n) :=
  Meanings.Fraction.le_trans at_the_tenth_stage_the_other_walls_are_in_the_jar.1
    (Meanings.Fraction.mul_le_mul (Meanings.Fraction.le_refl _)
      (Meanings.Fraction.mul_le_mul (Meanings.Fraction.le_refl _) (Meanings.Bracketed.reciprocal_low_is_past _ _ _ _)))

theorem the_other_high_wall_is_never_over_its_jar (n : Nat) :
    (the_other_printed_root_as_a_real.high n).le the_other_jars_high_wall :=
  Meanings.Fraction.le_trans
    (Meanings.Fraction.mul_le_mul (Meanings.Fraction.le_refl _)
      (Meanings.Fraction.mul_le_mul (Meanings.Fraction.le_refl _) (Meanings.Bracketed.reciprocal_high_is_under _ _ _ _)))
    at_the_tenth_stage_the_other_walls_are_in_the_jar.2

theorem the_root_is_not_past_eighteen :
    (Meanings.theRootOfNinety.bracketed.high 0).le ((Meanings.Bracketed.ofNat 18).low 0) := by decide

def eighteen_less_the_root : Meanings.Bracketed :=
  (Meanings.Bracketed.ofNat 18).difference Meanings.theRootOfNinety.bracketed 0 the_root_is_not_past_eighteen



theorem eighteen_less_the_root_by_eighteen_and_the_root_is_the_determinant :
    eighteen_less_the_root.mul ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed)
      ≐ Meanings.Bracketed.ofNat 234 := by
  have rM : Meanings.theRootOfNinety.bracketed.mul ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed)
      ≐ ((Meanings.Bracketed.ofNat 18).mul Meanings.theRootOfNinety.bracketed).add (Meanings.Bracketed.ofNat 90) :=
    Meanings.Bracketed.same_trans (Meanings.Bracketed.mul_add _ _ _)
      (Meanings.Bracketed.add_same (Meanings.Bracketed.mul_comm _ _) Meanings.the_root_by_itself_is_ninety)
  have eM : (Meanings.Bracketed.ofNat 18).mul ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed)
      ≐ (Meanings.Bracketed.ofNat 234).add
          (((Meanings.Bracketed.ofNat 18).mul Meanings.theRootOfNinety.bracketed).add (Meanings.Bracketed.ofNat 90)) :=
    calc (Meanings.Bracketed.ofNat 18).mul ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed)
        ≐ ((Meanings.Bracketed.ofNat 18).mul (Meanings.Bracketed.ofNat 18)).add
            ((Meanings.Bracketed.ofNat 18).mul Meanings.theRootOfNinety.bracketed) := Meanings.Bracketed.mul_add _ _ _
      _ ≐ (Meanings.Bracketed.ofNat 324).add ((Meanings.Bracketed.ofNat 18).mul Meanings.theRootOfNinety.bracketed) :=
          Meanings.Bracketed.add_same (Meanings.Bracketed.ofNat_mul 18 18) (Meanings.Bracketed.same_refl _)
      _ ≐ ((Meanings.Bracketed.ofNat 234).add (Meanings.Bracketed.ofNat 90)).add
            ((Meanings.Bracketed.ofNat 18).mul Meanings.theRootOfNinety.bracketed) :=
          Meanings.Bracketed.add_same (Meanings.Bracketed.same_symm (Meanings.Bracketed.ofNat_add 234 90))
            (Meanings.Bracketed.same_refl _)
      _ ≐ (Meanings.Bracketed.ofNat 234).add
            ((Meanings.Bracketed.ofNat 90).add ((Meanings.Bracketed.ofNat 18).mul Meanings.theRootOfNinety.bracketed)) :=
          Meanings.Bracketed.add_assoc _ _ _
      _ ≐ (Meanings.Bracketed.ofNat 234).add
            (((Meanings.Bracketed.ofNat 18).mul Meanings.theRootOfNinety.bracketed).add (Meanings.Bracketed.ofNat 90)) :=
          Meanings.Bracketed.add_same (Meanings.Bracketed.same_refl _) (Meanings.Bracketed.add_comm _ _)
  apply Meanings.Bracketed.add_cancel
    (c := ((Meanings.Bracketed.ofNat 18).mul Meanings.theRootOfNinety.bracketed).add (Meanings.Bracketed.ofNat 90))
  calc (eighteen_less_the_root.mul ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed)).add
          (((Meanings.Bracketed.ofNat 18).mul Meanings.theRootOfNinety.bracketed).add (Meanings.Bracketed.ofNat 90))
      ≐ (eighteen_less_the_root.mul ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed)).add
          (Meanings.theRootOfNinety.bracketed.mul ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed)) :=
        Meanings.Bracketed.add_same (Meanings.Bracketed.same_refl _) (Meanings.Bracketed.same_symm rM)
    _ ≐ (eighteen_less_the_root.add Meanings.theRootOfNinety.bracketed).mul
          ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed) :=
        Meanings.Bracketed.same_symm (Meanings.Bracketed.add_mul _ _ _)
    _ ≐ (Meanings.Bracketed.ofNat 18).mul ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed) :=
        Meanings.Bracketed.mul_same (Meanings.Bracketed.difference_add _ _ _ _) (Meanings.Bracketed.same_refl _)
    _ ≐ _ := eM

theorem eighteen_less_the_root_is_the_lower_root : eighteen_less_the_root ≐ the_lower_root_as_a_real :=
  calc eighteen_less_the_root
      ≐ eighteen_less_the_root.mul (Meanings.Bracketed.ofNat 1) := Meanings.Bracketed.same_symm (Meanings.Bracketed.mul_one _)
    _ ≐ eighteen_less_the_root.mul (Meanings.theNorm.bracketed.mul
          (Meanings.theNorm.bracketed.reciprocal 10 the_norm_is_past_nothing_at_the_tenth_stage)) :=
        Meanings.Bracketed.mul_same (Meanings.Bracketed.same_refl _)
          (Meanings.Bracketed.same_symm (Meanings.Bracketed.mul_reciprocal _ _ _))
    _ ≐ (eighteen_less_the_root.mul Meanings.theNorm.bracketed).mul
          (Meanings.theNorm.bracketed.reciprocal 10 the_norm_is_past_nothing_at_the_tenth_stage) :=
        Meanings.Bracketed.same_symm (Meanings.Bracketed.mul_assoc _ _ _)
    _ ≐ (eighteen_less_the_root.mul ((Meanings.Bracketed.ofNat 18).add Meanings.theRootOfNinety.bracketed)).mul
          (Meanings.theNorm.bracketed.reciprocal 10 the_norm_is_past_nothing_at_the_tenth_stage) :=
        Meanings.Bracketed.mul_same
          (Meanings.Bracketed.mul_same (Meanings.Bracketed.same_refl _)
            (Meanings.Bracketed.same_symm eighteen_beside_the_root_is_the_norm))
          (Meanings.Bracketed.same_refl _)
    _ ≐ the_lower_root_as_a_real :=
        Meanings.Bracketed.mul_same eighteen_less_the_root_by_eighteen_and_the_root_is_the_determinant
          (Meanings.Bracketed.same_refl _)

theorem the_lower_root_owed_and_over_are_one :
    Meanings.theLowerRoot.Same (Meanings.SignedReal.ofReal the_lower_root_as_a_real) :=
  Meanings.SignedReal.same_trans (Meanings.theLowerRoot.is_its_difference_held 0 the_root_is_not_past_eighteen)
    (Meanings.SignedReal.ofReal_same eighteen_less_the_root_is_the_lower_root)

theorem the_turned_roots_norm_squared_is_the_determinant :
    Meanings.theTurnedRoot.normSquared.Same (Meanings.SignedReal.ofNat 414) := by
  show (Meanings.SignedReal.ofReal (Meanings.Bracketed.ofNat 18) * Meanings.SignedReal.ofReal (Meanings.Bracketed.ofNat 18)
      + Meanings.SignedReal.ofReal Meanings.theRootOfNinety.bracketed
        * Meanings.SignedReal.ofReal Meanings.theRootOfNinety.bracketed).Same
    (Meanings.SignedReal.ofReal (Meanings.Bracketed.ofNat 414))
  exact Meanings.SignedReal.same_trans
    (Meanings.SignedReal.add_same (Meanings.SignedReal.ofReal_mul _ _) (Meanings.SignedReal.ofReal_mul _ _))
    (Meanings.SignedReal.same_trans
      (Meanings.SignedReal.add_same (Meanings.SignedReal.ofReal_same (Meanings.Bracketed.ofNat_mul 18 18))
        (Meanings.SignedReal.ofReal_same Meanings.the_root_by_itself_is_ninety))
      (Meanings.SignedReal.same_trans (Meanings.SignedReal.ofReal_add _ _)
        (Meanings.SignedReal.ofReal_same (Meanings.Bracketed.ofNat_add 324 90))))

theorem the_turned_roots_multiply_to_the_determinant :
    (Meanings.theTurnedRoot * Meanings.theOtherTurnedRoot).Same (Meanings.ComplexReal.ofNat 414) :=
  Meanings.ComplexReal.same_trans (Meanings.ComplexReal.mul_conjugate _)
    (Meanings.ComplexReal.ofSigned_same the_turned_roots_norm_squared_is_the_determinant)

theorem the_turned_roots_norm_squared_is_past_nothing :
    (Meanings.theTurnedRoot.normSquared.owed.high 0).lt (Meanings.theTurnedRoot.normSquared.held.low 0) := by
  decide +kernel

def one_over_the_turned_root : Meanings.ComplexReal :=
  Meanings.theTurnedRoot.reciprocal 0 the_turned_roots_norm_squared_is_past_nothing

theorem four_hundred_and_fourteen_over_itself :
    ((Meanings.Bracketed.ofNat 414).mul (Meanings.Bracketed.ofFraction ⟨1, 414, by decide⟩)).Same (Meanings.Bracketed.ofNat 1) :=
  fun _ _ => ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem one_over_the_turned_root_is_the_other_over_the_determinant :
    one_over_the_turned_root.Same (Meanings.theOtherTurnedRoot
      * Meanings.ComplexReal.ofSigned (Meanings.SignedReal.ofReal (Meanings.Bracketed.ofFraction ⟨1, 414, by decide⟩))) :=
  Meanings.ComplexReal.reciprocal_unique (Meanings.ComplexReal.mul_reciprocal _ _ _)
    (Meanings.ComplexReal.same_trans (Meanings.ComplexReal.same_symm (Meanings.ComplexReal.mul_assoc _ _ _))
      (Meanings.ComplexReal.same_trans
        (Meanings.ComplexReal.mul_same the_turned_roots_multiply_to_the_determinant (Meanings.ComplexReal.same_refl _))
        (Meanings.ComplexReal.same_trans (Meanings.ComplexReal.ofSigned_mul (Meanings.SignedReal.ofNat 414) _)
          (Meanings.ComplexReal.ofSigned_same (Meanings.SignedReal.same_trans (Meanings.SignedReal.ofReal_mul _ _)
            (Meanings.SignedReal.ofReal_same four_hundred_and_fourteen_over_itself))))))

theorem i_is_past_nothing : (Meanings.QuaternionReal.i.normSquared.owed.high 0).lt (Meanings.QuaternionReal.i.normSquared.held.low 0) := by
  decide +kernel
theorem j_is_past_nothing : (Meanings.QuaternionReal.j.normSquared.owed.high 0).lt (Meanings.QuaternionReal.j.normSquared.held.low 0) := by
  decide +kernel
theorem k_is_past_nothing : (Meanings.QuaternionReal.k.normSquared.owed.high 0).lt (Meanings.QuaternionReal.k.normSquared.held.low 0) := by
  decide +kernel

theorem one_over_i_is_i_owed : (-Meanings.QuaternionReal.i).Same (Meanings.QuaternionReal.i.reciprocal 0 i_is_past_nothing) := by
  have h := Meanings.QuaternionReal.neg_same Meanings.i_twice_is_one_owed
  rw [Meanings.QuaternionReal.neg_neg] at h
  exact Meanings.QuaternionReal.reciprocal_unique _ _ _
    (Meanings.QuaternionReal.same_trans (Meanings.QuaternionReal.mul_neg Meanings.QuaternionReal.i Meanings.QuaternionReal.i) h)

theorem one_over_j_is_j_owed : (-Meanings.QuaternionReal.j).Same (Meanings.QuaternionReal.j.reciprocal 0 j_is_past_nothing) := by
  have h := Meanings.QuaternionReal.neg_same Meanings.j_twice_is_one_owed
  rw [Meanings.QuaternionReal.neg_neg] at h
  exact Meanings.QuaternionReal.reciprocal_unique _ _ _
    (Meanings.QuaternionReal.same_trans (Meanings.QuaternionReal.mul_neg Meanings.QuaternionReal.j Meanings.QuaternionReal.j) h)

theorem one_over_k_is_k_owed : (-Meanings.QuaternionReal.k).Same (Meanings.QuaternionReal.k.reciprocal 0 k_is_past_nothing) := by
  have h := Meanings.QuaternionReal.neg_same Meanings.k_twice_is_one_owed
  rw [Meanings.QuaternionReal.neg_neg] at h
  exact Meanings.QuaternionReal.reciprocal_unique _ _ _
    (Meanings.QuaternionReal.same_trans (Meanings.QuaternionReal.mul_neg Meanings.QuaternionReal.k Meanings.QuaternionReal.k) h)

def the_step_angle (n : Nat) (hn : 0 < n) : Meanings.Bracketed := Meanings.arctan 1 n hn (by omega)

theorem the_step_angle_is_between (n : Nat) (hn : 0 < n) (k : Nat) :
    ((Meanings.arctanTerm 1 n hn 0).sub (Meanings.arctanTerm 1 n hn 1)).le ((the_step_angle n hn).low k)
      ∧ ((the_step_angle n hn).high k).le (Meanings.arctanTerm 1 n hn 0) :=
  ⟨(the_step_angle n hn).low_le_of_le (Nat.zero_le k),
   Meanings.Fraction.le_trans ((the_step_angle n hn).high_le_of_le (Nat.zero_le k))
     (Meanings.Fraction.sub_then_add_is_not_past _ _ _ (Meanings.arctanTerm_falls 1 n hn (by omega) 1)
       (Meanings.arctanTerm_falls 1 n hn (by omega) 0))⟩

theorem the_step_and_a_third_of_its_cube (n : Nat) (hn : 0 < n) :
    (Meanings.arctanTerm 1 n hn 0).over = 1 ∧ (Meanings.arctanTerm 1 n hn 0).under = n
      ∧ (Meanings.arctanTerm 1 n hn 1).over = 1 ∧ (Meanings.arctanTerm 1 n hn 1).under = 3 * (n * n * n) := by
  refine ⟨Nat.one_pow _, ?_, Nat.one_pow _, ?_⟩
  · show n ^ 1 * 1 = n; simp
  · show n ^ 3 * 3 = 3 * (n * n * n); rw [Nat.mul_comm]; simp [Nat.pow_succ]

theorem the_step_angle_of_five_is_between (k : Nat) :
    ((the_step_angle 5 (by decide)).high k).le ⟨19740, 100000, by decide⟩
      ∧ (1 ≤ k → (⟨19739, 100000, by decide⟩ : Meanings.Fraction).le ((the_step_angle 5 (by decide)).low k)) := by
  have at0 : ((the_step_angle 5 (by decide)).high 0).le ⟨19740, 100000, by decide⟩ := by decide +kernel
  have at1 : (⟨19739, 100000, by decide⟩ : Meanings.Fraction).le ((the_step_angle 5 (by decide)).low 1) := by
    decide +kernel
  exact ⟨Meanings.Fraction.le_trans ((the_step_angle 5 _).high_le_of_le (Nat.zero_le k)) at0,
    fun h => Meanings.Fraction.le_trans at1 ((the_step_angle 5 _).low_le_of_le h)⟩

theorem the_half_turn_is_written_with_the_two_step_angles :
    Meanings.sixteenArctanFifth = (the_step_angle 5 (by decide)).scale 16
      ∧ Meanings.fourArctan239th = (the_step_angle 239 (by decide)).scale 4 := ⟨rfl, rfl⟩

def the_linear_half_turn : Meanings.Fraction := (⟨16, 5, by decide⟩ : Meanings.Fraction).sub ⟨4, 239, by decide⟩

def the_linear_miss_low : Meanings.Fraction := ⟨4167, 100000, by decide⟩
def the_linear_miss_high : Meanings.Fraction := ⟨4168, 100000, by decide⟩

theorem the_linear_half_turn_misses (n : Nat) :
    ((Meanings.theHalfTurn.high n).add the_linear_miss_low).le the_linear_half_turn
      ∧ the_linear_half_turn.le ((Meanings.theHalfTurn.low n).add the_linear_miss_high) :=
  ⟨Meanings.Fraction.le_trans
    (Meanings.Fraction.add_le_add (Meanings.the_half_turn_is_between n).2 (Meanings.Fraction.le_refl _))
    (by decide : (Meanings.theHalfTurnsHighWall.add the_linear_miss_low).le the_linear_half_turn),
   Meanings.Fraction.le_trans
    (by decide : the_linear_half_turn.le (Meanings.theHalfTurnsLowWall.add the_linear_miss_high))
    (Meanings.Fraction.add_le_add (Meanings.the_half_turn_is_between n).1 (Meanings.Fraction.le_refl _))⟩

theorem the_eighth_turn_read_linearly_is_four_steps_and_one_back :
    the_gaussian_product (the_phase_walk (5, 1) 4) (239, -1) = (114244, 114244)
      ∧ ((⟨4, 5, by decide⟩ : Meanings.Fraction).sub ⟨1, 239, by decide⟩).over * 4 = the_linear_half_turn.over
      ∧ ((⟨4, 5, by decide⟩ : Meanings.Fraction).sub ⟨1, 239, by decide⟩).under = the_linear_half_turn.under := by
  decide

theorem the_half_turn_is_under_the_linear_half_turn : (Meanings.theHalfTurn.high 0).le
    ((Meanings.Bracketed.ofFraction the_linear_half_turn).low 0) :=
  Meanings.Fraction.le_trans (Meanings.the_half_turn_is_between 0).2
    (by decide : Meanings.theHalfTurnsHighWall.le the_linear_half_turn)

def the_linear_miss : Meanings.Bracketed :=
  (Meanings.Bracketed.ofFraction the_linear_half_turn).difference Meanings.theHalfTurn 0
    the_half_turn_is_under_the_linear_half_turn

def the_miss_squared : Meanings.Bracketed := the_linear_miss.mul the_linear_miss

def the_miss_at_least : Meanings.Fraction := the_linear_half_turn.sub Meanings.theHalfTurnsHighWall
def the_miss_at_most : Meanings.Fraction := the_linear_half_turn.sub Meanings.theHalfTurnsLowWall

theorem the_linear_miss_is_between (n : Nat) :
    the_miss_at_least.le (the_linear_miss.low n) ∧ (the_linear_miss.high n).le the_miss_at_most :=
  ⟨Meanings.Fraction.sub_le_sub (by decide : Meanings.theHalfTurnsHighWall.le the_linear_half_turn)
      (Meanings.Fraction.le_trans (Meanings.the_half_turn_is_between _).2
        (by decide : Meanings.theHalfTurnsHighWall.le the_linear_half_turn))
      (Meanings.Fraction.le_refl _) (Meanings.the_half_turn_is_between _).2,
   Meanings.Fraction.sub_le_sub
      (Meanings.Fraction.le_trans (Meanings.theHalfTurn.ordered _)
        (Meanings.Fraction.le_trans (Meanings.the_half_turn_is_between _).2
          (by decide : Meanings.theHalfTurnsHighWall.le the_linear_half_turn)))
      (by decide : Meanings.theHalfTurnsLowWall.le the_linear_half_turn)
      (Meanings.Fraction.le_refl _) (Meanings.the_half_turn_is_between _).1⟩

def the_square_at_least : Meanings.Fraction := ⟨17364676352, 10 ^ 13, by decide⟩
def the_square_at_most : Meanings.Fraction := ⟨17364676361, 10 ^ 13, by decide⟩
def one_over_576_and_20535_parts : Meanings.Fraction := ⟨100000000 + 20535, 576 * 100000000, by decide⟩
def one_over_576_and_20536_parts : Meanings.Fraction := ⟨100000000 + 20536, 576 * 100000000, by decide⟩

theorem the_walls_of_the_miss_squared :
    the_square_at_least.le (the_miss_at_least.mul the_miss_at_least)
      ∧ (the_miss_at_most.mul the_miss_at_most).le the_square_at_most
      ∧ one_over_576_and_20535_parts.le (the_miss_at_least.mul the_miss_at_least)
      ∧ (the_miss_at_most.mul the_miss_at_most).le one_over_576_and_20536_parts := by decide

theorem the_miss_squared_is_just_past_one_over_twenty_four_squared (n : Nat) :
    the_square_at_least.le (the_miss_squared.low n) ∧ (the_miss_squared.high n).le the_square_at_most
      ∧ one_over_576_and_20535_parts.le (the_miss_squared.low n)
      ∧ (the_miss_squared.high n).le one_over_576_and_20536_parts :=
  have lo : (the_miss_at_least.mul the_miss_at_least).le (the_miss_squared.low n) :=
    Meanings.Fraction.mul_le_mul (the_linear_miss_is_between _).1 (the_linear_miss_is_between _).1
  have hi : (the_miss_squared.high n).le (the_miss_at_most.mul the_miss_at_most) :=
    Meanings.Fraction.mul_le_mul (the_linear_miss_is_between _).2 (the_linear_miss_is_between _).2
  ⟨Meanings.Fraction.le_trans the_walls_of_the_miss_squared.1 lo,
   Meanings.Fraction.le_trans hi the_walls_of_the_miss_squared.2.1,
   Meanings.Fraction.le_trans the_walls_of_the_miss_squared.2.2.1 lo,
   Meanings.Fraction.le_trans hi the_walls_of_the_miss_squared.2.2.2⟩



def the_branch_at_a_fifth : Meanings.Bracketed := Meanings.theBranchNeverTaken 1 5 (by decide) (by decide)
def the_branch_at_239 : Meanings.Bracketed := Meanings.theBranchNeverTaken 1 239 (by decide) (by decide)

theorem the_branches_are_apart : ((the_branch_at_239.scale 4).high 0).le ((the_branch_at_a_fifth.scale 16).low 0) := by
  decide +kernel

def the_branch_of_the_half_turn : Meanings.Bracketed :=
  (the_branch_at_a_fifth.scale 16).difference (the_branch_at_239.scale 4) 0 the_branches_are_apart

def sixteen_fifths : Meanings.Fraction := ⟨16 * 1 ^ 1, 5 ^ 1 * (2 * 0 + 1), by decide⟩
def four_in_239 : Meanings.Fraction := ⟨4 * 1 ^ 1, 239 ^ 1 * (2 * 0 + 1), by decide⟩

theorem the_angle_and_the_branch_at_a_fifth_are_sixteen_fifths :
    (Meanings.sixteenArctanFifth.add (the_branch_at_a_fifth.scale 16)) ≐ Meanings.Bracketed.ofFraction sixteen_fifths :=
  Meanings.Bracketed.same_trans (Meanings.Bracketed.same_symm (Meanings.Bracketed.scale_add 16 _ _))
    (Meanings.Bracketed.same_trans
      (Meanings.Bracketed.scale_same 16 (Meanings.the_angle_beside_the_branch_never_taken_is_the_step 1 5 (by decide) (by decide)))
      (Meanings.Bracketed.scale_ofFraction 16 _))

theorem the_angle_and_the_branch_at_239_are_four_in_239 :
    (Meanings.fourArctan239th.add (the_branch_at_239.scale 4)) ≐ Meanings.Bracketed.ofFraction four_in_239 :=
  Meanings.Bracketed.same_trans (Meanings.Bracketed.same_symm (Meanings.Bracketed.scale_add 4 _ _))
    (Meanings.Bracketed.same_trans
      (Meanings.Bracketed.scale_same 4 (Meanings.the_angle_beside_the_branch_never_taken_is_the_step 1 239 (by decide) (by decide)))
      (Meanings.Bracketed.scale_ofFraction 4 _))

theorem the_linear_half_turn_and_four_in_239_are_sixteen_fifths :
    ((Meanings.Bracketed.ofFraction the_linear_half_turn).add (Meanings.Bracketed.ofFraction four_in_239))
      ≐ Meanings.Bracketed.ofFraction sixteen_fifths :=
  Meanings.Bracketed.same_trans (Meanings.Bracketed.ofFraction_add _ _)
    (Meanings.Bracketed.ofFraction_same (by decide) (by decide))

theorem the_miss_is_the_branch_never_taken : the_linear_miss ≐ the_branch_of_the_half_turn := by
  have hM : (the_linear_miss.add Meanings.theHalfTurn) ≐ Meanings.Bracketed.ofFraction the_linear_half_turn :=
    Meanings.Bracketed.difference_add _ _ _ _
  have hB : (the_branch_of_the_half_turn.add (the_branch_at_239.scale 4)) ≐ (the_branch_at_a_fifth.scale 16) :=
    Meanings.Bracketed.difference_add _ _ _ _
  have hπ : (Meanings.theHalfTurn.add Meanings.fourArctan239th) ≐ Meanings.sixteenArctanFifth :=
    Meanings.Bracketed.difference_add _ _ _ _
  -- the linear half turn beside the branch at 239 is the branch at a fifth beside the half turn
  have both : ((Meanings.Bracketed.ofFraction the_linear_half_turn).add (the_branch_at_239.scale 4))
      ≐ ((the_branch_at_a_fifth.scale 16).add Meanings.theHalfTurn) := by
    apply Meanings.Bracketed.add_cancel (c := Meanings.fourArctan239th)
    calc ((Meanings.Bracketed.ofFraction the_linear_half_turn).add (the_branch_at_239.scale 4)).add Meanings.fourArctan239th
        ≐ (Meanings.Bracketed.ofFraction the_linear_half_turn).add ((the_branch_at_239.scale 4).add Meanings.fourArctan239th) :=
          Meanings.Bracketed.add_assoc _ _ _
      _ ≐ (Meanings.Bracketed.ofFraction the_linear_half_turn).add (Meanings.fourArctan239th.add (the_branch_at_239.scale 4)) :=
          Meanings.Bracketed.add_same (Meanings.Bracketed.same_refl _) (Meanings.Bracketed.add_comm _ _)
      _ ≐ (Meanings.Bracketed.ofFraction the_linear_half_turn).add (Meanings.Bracketed.ofFraction four_in_239) :=
          Meanings.Bracketed.add_same (Meanings.Bracketed.same_refl _) the_angle_and_the_branch_at_239_are_four_in_239
      _ ≐ Meanings.Bracketed.ofFraction sixteen_fifths := the_linear_half_turn_and_four_in_239_are_sixteen_fifths
      _ ≐ Meanings.sixteenArctanFifth.add (the_branch_at_a_fifth.scale 16) :=
          Meanings.Bracketed.same_symm the_angle_and_the_branch_at_a_fifth_are_sixteen_fifths
      _ ≐ (the_branch_at_a_fifth.scale 16).add Meanings.sixteenArctanFifth := Meanings.Bracketed.add_comm _ _
      _ ≐ (the_branch_at_a_fifth.scale 16).add (Meanings.theHalfTurn.add Meanings.fourArctan239th) :=
          Meanings.Bracketed.add_same (Meanings.Bracketed.same_refl _) (Meanings.Bracketed.same_symm hπ)
      _ ≐ ((the_branch_at_a_fifth.scale 16).add Meanings.theHalfTurn).add Meanings.fourArctan239th :=
          Meanings.Bracketed.same_symm (Meanings.Bracketed.add_assoc _ _ _)
  apply Meanings.Bracketed.add_cancel (c := Meanings.theHalfTurn.add (the_branch_at_239.scale 4))
  calc the_linear_miss.add (Meanings.theHalfTurn.add (the_branch_at_239.scale 4))
      ≐ (the_linear_miss.add Meanings.theHalfTurn).add (the_branch_at_239.scale 4) :=
        Meanings.Bracketed.same_symm (Meanings.Bracketed.add_assoc _ _ _)
    _ ≐ (Meanings.Bracketed.ofFraction the_linear_half_turn).add (the_branch_at_239.scale 4) :=
        Meanings.Bracketed.add_same hM (Meanings.Bracketed.same_refl _)
    _ ≐ (the_branch_at_a_fifth.scale 16).add Meanings.theHalfTurn := both
    _ ≐ (the_branch_of_the_half_turn.add (the_branch_at_239.scale 4)).add Meanings.theHalfTurn :=
        Meanings.Bracketed.add_same (Meanings.Bracketed.same_symm hB) (Meanings.Bracketed.same_refl _)
    _ ≐ the_branch_of_the_half_turn.add ((the_branch_at_239.scale 4).add Meanings.theHalfTurn) :=
        Meanings.Bracketed.add_assoc _ _ _
    _ ≐ the_branch_of_the_half_turn.add (Meanings.theHalfTurn.add (the_branch_at_239.scale 4)) :=
        Meanings.Bracketed.add_same (Meanings.Bracketed.same_refl _) (Meanings.Bracketed.add_comm _ _)

theorem the_miss_squared_is_the_branch_squared :
    the_miss_squared ≐ the_branch_of_the_half_turn.mul the_branch_of_the_half_turn :=
  Meanings.Bracketed.mul_same the_miss_is_the_branch_never_taken the_miss_is_the_branch_never_taken

def the_turned_radius : Meanings.Bracketed := Meanings.theRootOf 414 20 (by decide) (by decide)

theorem the_turned_radius_by_itself : (the_turned_radius.mul the_turned_radius).Same (Meanings.Bracketed.ofNat 414) :=
  Meanings.theRootOf_by_itself _ _ _ _

def the_turned_cosine : Meanings.Bracketed :=
  (Meanings.Bracketed.ofNat 18).mul (the_turned_radius.reciprocal 0 (by decide))
def the_turned_sine : Meanings.Bracketed :=
  Meanings.theRootOfNinety.bracketed.mul (the_turned_radius.reciprocal 0 (by decide))

theorem the_turned_parts_squared_are_the_norm_squared :
    (((Meanings.Bracketed.ofNat 18).mul (Meanings.Bracketed.ofNat 18)).add
      (Meanings.theRootOfNinety.bracketed.mul Meanings.theRootOfNinety.bracketed)).Same (Meanings.Bracketed.ofNat 414) :=
  Meanings.Bracketed.same_trans
    (Meanings.Bracketed.add_same (Meanings.Bracketed.ofNat_mul 18 18) Meanings.the_root_by_itself_is_ninety)
    (Meanings.Bracketed.ofNat_add _ _)

theorem the_turned_root_is_on_the_circle :
    ((the_turned_cosine.mul the_turned_cosine).add (the_turned_sine.mul the_turned_sine)).Same (Meanings.Bracketed.ofNat 1) :=
  Meanings.the_turn_through_its_norm_is_on_the_circle _ _ _ 414 0 (by decide)
    the_turned_parts_squared_are_the_norm_squared the_turned_radius_by_itself

theorem the_turned_cosine_squared_is_eighteen_twenty_thirds :
    (the_turned_cosine.mul the_turned_cosine).Same (Meanings.Bracketed.ofFraction ⟨18, 23, by decide⟩) :=
  Meanings.Bracketed.same_trans (Meanings.a_whole_part_over_the_radius_squared 18 the_turned_radius_by_itself (by decide))
    (Meanings.Bracketed.ofFraction_same (by decide) (by decide))

theorem the_turned_sine_squared_is_five_twenty_thirds :
    (the_turned_sine.mul the_turned_sine).Same (Meanings.Bracketed.ofFraction ⟨5, 23, by decide⟩) :=
  Meanings.Bracketed.same_trans
    (Meanings.a_root_part_over_the_radius_squared Meanings.the_root_by_itself_is_ninety the_turned_radius_by_itself (by decide))
    (Meanings.Bracketed.ofFraction_same (by decide) (by decide))

theorem the_turned_root_is_its_radius_by_its_turn :
    (the_turned_radius.mul the_turned_cosine).Same (Meanings.Bracketed.ofNat 18)
      ∧ (the_turned_radius.mul the_turned_sine).Same Meanings.theRootOfNinety.bracketed :=
  ⟨Meanings.the_radius_by_a_part_over_it _ _ _ _, Meanings.the_radius_by_a_part_over_it _ _ _ _⟩

def machins_radius : Meanings.Bracketed :=
  Meanings.theRootOf (114244 * 114244 + 114244 * 114244) 161565 (by decide) (by decide)

def machins_cosine : Meanings.Bracketed := (Meanings.Bracketed.ofNat 114244).mul (machins_radius.reciprocal 0 (by decide))

theorem machins_turn_is_on_the_circle :
    ((machins_cosine.mul machins_cosine).add (machins_cosine.mul machins_cosine)).Same (Meanings.Bracketed.ofNat 1) :=
  Meanings.the_turn_through_its_norm_is_on_the_circle _ _ _ _ 0 (by decide)
    (Meanings.Bracketed.same_trans
      (Meanings.Bracketed.add_same (Meanings.Bracketed.ofNat_mul _ _) (Meanings.Bracketed.ofNat_mul _ _))
      (Meanings.Bracketed.ofNat_add _ _))
    (Meanings.theRootOf_by_itself _ _ _ _)

theorem machins_cosine_squared_is_one_half :
    (machins_cosine.mul machins_cosine).Same (Meanings.Bracketed.ofFraction ⟨1, 2, by decide⟩) :=
  Meanings.Bracketed.same_trans (Meanings.a_whole_part_over_the_radius_squared 114244 (Meanings.theRootOf_by_itself _ _ _ _) (by decide))
    (Meanings.Bracketed.ofFraction_same (by decide) (by decide))

theorem machins_steps_are_on_the_circle :
    (((Meanings.theStepCosine 5 (by decide)).mul (Meanings.theStepCosine 5 (by decide))).add
      ((Meanings.theStepSine 5 (by decide)).mul (Meanings.theStepSine 5 (by decide)))).Same (Meanings.Bracketed.ofNat 1)
    ∧ (((Meanings.theStepCosine 239 (by decide)).mul (Meanings.theStepCosine 239 (by decide))).add
      ((Meanings.theStepSine 239 (by decide)).mul (Meanings.theStepSine 239 (by decide)))).Same (Meanings.Bracketed.ofNat 1) :=
  ⟨Meanings.every_step_is_on_the_circle 5 _, Meanings.every_step_is_on_the_circle 239 _⟩

def the_doubled_steps_radius : Meanings.Bracketed :=
  Meanings.theRootOf ((5 * 5 - 1 * 1) * (5 * 5 - 1 * 1) + (5 * 1 + 1 * 5) * (5 * 1 + 1 * 5)) 26 (by decide) (by decide)

theorem the_step_at_a_fifth_doubled :
    the_doubled_steps_radius.Same ((Meanings.theStepRadius 5 (by decide)).mul (Meanings.theStepRadius 5 (by decide)))
      ∧ (((Meanings.Bracketed.ofNat (5 * 5 - 1 * 1)).mul (the_doubled_steps_radius.reciprocal 0 (by decide))).add
          ((Meanings.theStepSine 5 (by decide)).mul (Meanings.theStepSine 5 (by decide)))).Same
          ((Meanings.theStepCosine 5 (by decide)).mul (Meanings.theStepCosine 5 (by decide)))
      ∧ ((Meanings.Bracketed.ofNat (5 * 1 + 1 * 5)).mul (the_doubled_steps_radius.reciprocal 0 (by decide))).Same
          (((Meanings.theStepCosine 5 (by decide)).mul (Meanings.theStepSine 5 (by decide))).add
            ((Meanings.theStepSine 5 (by decide)).mul (Meanings.theStepCosine 5 (by decide)))) :=
  Meanings.the_turns_add 5 1 5 1 (by decide) _ _ _ 0 0 0 (by decide) (by decide) (by decide)
    (Meanings.theRootOf_by_itself _ _ _ _) (Meanings.theRootOf_by_itself _ _ _ _) (Meanings.theRootOf_by_itself _ _ _ _)

theorem the_doubled_steps_radius_is_twenty_six : the_doubled_steps_radius.Same (Meanings.Bracketed.ofNat 26) :=
  Meanings.Bracketed.same_of_squares_same
    (Meanings.Bracketed.same_trans (Meanings.theRootOf_by_itself _ _ _ _) (Meanings.Bracketed.same_symm (Meanings.Bracketed.ofNat_mul 26 26)))

theorem one_over_the_doubled_steps_radius :
    (the_doubled_steps_radius.reciprocal 0 (by decide)).Same (Meanings.Bracketed.ofFraction ⟨1, 26, by decide⟩) :=
  Meanings.Bracketed.reciprocal_unique (the_doubled_steps_radius.mul_reciprocal 0 (by decide))
    (Meanings.Bracketed.same_trans (Meanings.Bracketed.mul_same the_doubled_steps_radius_is_twenty_six (Meanings.Bracketed.same_refl _))
      (Meanings.Bracketed.ofNat_by_one_over 26 (by decide)))

theorem the_step_doubled_is_five_twelve_thirteen :
    ((Meanings.Bracketed.ofNat (5 * 5 - 1 * 1)).mul (the_doubled_steps_radius.reciprocal 0 (by decide))).Same
        (Meanings.Bracketed.ofFraction ⟨12, 13, by decide⟩)
      ∧ ((Meanings.Bracketed.ofNat (5 * 1 + 1 * 5)).mul (the_doubled_steps_radius.reciprocal 0 (by decide))).Same
        (Meanings.Bracketed.ofFraction ⟨5, 13, by decide⟩) :=
  ⟨Meanings.Bracketed.same_trans (Meanings.Bracketed.mul_same (Meanings.Bracketed.same_refl _) one_over_the_doubled_steps_radius)
      (fun _ _ => ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩),
   Meanings.Bracketed.same_trans (Meanings.Bracketed.mul_same (Meanings.Bracketed.same_refl _) one_over_the_doubled_steps_radius)
      (fun _ _ => ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)⟩

def four_steps_radius : Meanings.Bracketed := Meanings.theRootOf (476 * 476 + 480 * 480) 676 (by decide) (by decide)
def four_steps_over : Meanings.Bracketed := four_steps_radius.reciprocal 0 (by decide)
def the_step_back_over : Meanings.Bracketed := (Meanings.theStepRadius 239 (by decide)).reciprocal 0 (by decide)

def machins_signed_cosine : Meanings.SignedReal :=
  Meanings.SignedReal.ofPair ((476 * 239 + 0 * 0) + (480 * 1 + 0 * 0)) ((476 * 0 + 0 * 239) + (480 * 0 + 0 * 1))
    * Meanings.SignedReal.ofReal (four_steps_over.mul the_step_back_over)
def machins_signed_sine : Meanings.SignedReal :=
  Meanings.SignedReal.ofPair ((476 * 0 + 0 * 1) + (480 * 239 + 0 * 0)) ((476 * 1 + 0 * 0) + (480 * 0 + 0 * 239))
    * Meanings.SignedReal.ofReal (four_steps_over.mul the_step_back_over)

theorem machins_eighth_turn_by_the_signed_law :
    machins_signed_cosine.Same
      ((Meanings.SignedReal.ofPair 476 0 * Meanings.SignedReal.ofReal four_steps_over)
          * (Meanings.SignedReal.ofPair 239 0 * Meanings.SignedReal.ofReal the_step_back_over)
        + -((Meanings.SignedReal.ofPair 480 0 * Meanings.SignedReal.ofReal four_steps_over)
          * (Meanings.SignedReal.ofPair 0 1 * Meanings.SignedReal.ofReal the_step_back_over)))
    ∧ machins_signed_sine.Same
      ((Meanings.SignedReal.ofPair 476 0 * Meanings.SignedReal.ofReal four_steps_over)
          * (Meanings.SignedReal.ofPair 0 1 * Meanings.SignedReal.ofReal the_step_back_over)
        + (Meanings.SignedReal.ofPair 480 0 * Meanings.SignedReal.ofReal four_steps_over)
          * (Meanings.SignedReal.ofPair 239 0 * Meanings.SignedReal.ofReal the_step_back_over)) :=
  Meanings.the_signed_turns_add 476 0 480 0 239 0 0 1 _ _

theorem machins_signed_cosine_is_its_sine : machins_signed_cosine.Same machins_signed_sine :=
  Meanings.SignedReal.mul_same_left (Meanings.SignedReal.ofPair_same (by decide)) _

def the_power_walk : Nat → Nat × Nat
  | 0 => (1, 1)
  | k + 1 => let p := the_power_walk k; (18 * p.1 + 5 * p.2, 18 * p.1 + 18 * p.2)

theorem two_rows_multiplied (a b c d x y : Nat) :
    (a * x + b * y) * (c * x + d * y) = (a * c) * (x * x) + (a * d + b * c) * (x * y) + (b * d) * (y * y) := by
  simp only [Nat.add_mul, Nat.mul_add]
  simp only [Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem the_power_identity (x y : Nat) :
    18 * ((18 * x + 5 * y) * (18 * x + 5 * y)) + 234 * (5 * (y * y))
      = 5 * ((18 * x + 18 * y) * (18 * x + 18 * y)) + 234 * (18 * (x * x)) := by
  rw [two_rows_multiplied, two_rows_multiplied]; omega

theorem the_power_walk_stays (k : Nat) :
    0 < (the_power_walk k).1 ∧ 0 < (the_power_walk k).2
      ∧ 5 * ((the_power_walk k).2 * (the_power_walk k).2) ≤ 18 * ((the_power_walk k).1 * (the_power_walk k).1) := by
  induction k with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨hx, hy, h⟩ := ih
    show 0 < 18 * (the_power_walk k).1 + 5 * (the_power_walk k).2 ∧ 0 < 18 * (the_power_walk k).1 + 18 * (the_power_walk k).2
      ∧ 5 * ((18 * (the_power_walk k).1 + 18 * (the_power_walk k).2) * (18 * (the_power_walk k).1 + 18 * (the_power_walk k).2))
        ≤ 18 * ((18 * (the_power_walk k).1 + 5 * (the_power_walk k).2) * (18 * (the_power_walk k).1 + 5 * (the_power_walk k).2))
    have e := the_power_identity (the_power_walk k).1 (the_power_walk k).2
    refine ⟨by omega, by omega, ?_⟩
    have m := Nat.mul_le_mul_left 234 h
    omega

def the_power_gap (k : Nat) : Nat :=
  18 * ((the_power_walk k).1 * (the_power_walk k).1) - 5 * ((the_power_walk k).2 * (the_power_walk k).2)

theorem the_power_gap_grows (k : Nat) : the_power_gap (k + 1) = 234 * the_power_gap k := by
  have h := (the_power_walk_stays k).2.2
  have e := the_power_identity (the_power_walk k).1 (the_power_walk k).2
  unfold the_power_gap
  show 18 * ((18 * (the_power_walk k).1 + 5 * (the_power_walk k).2) * (18 * (the_power_walk k).1 + 5 * (the_power_walk k).2))
      - 5 * ((18 * (the_power_walk k).1 + 18 * (the_power_walk k).2) * (18 * (the_power_walk k).1 + 18 * (the_power_walk k).2))
    = 234 * (18 * ((the_power_walk k).1 * (the_power_walk k).1) - 5 * ((the_power_walk k).2 * (the_power_walk k).2))
  omega

theorem the_power_gap_is (k : Nat) : the_power_gap k = 13 * 234 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [the_power_gap_grows, ih, Nat.pow_succ]; omega

theorem the_power_walk_grows (k : Nat) :
    414 * ((the_power_walk k).1 * (the_power_walk k).2) ≤ (the_power_walk (k + 1)).1 * (the_power_walk (k + 1)).2 := by
  show 414 * ((the_power_walk k).1 * (the_power_walk k).2)
    ≤ (18 * (the_power_walk k).1 + 5 * (the_power_walk k).2) * (18 * (the_power_walk k).1 + 18 * (the_power_walk k).2)
  rw [two_rows_multiplied]; omega

theorem the_power_walk_is_at_least (k : Nat) : 414 ^ k ≤ (the_power_walk k).1 * (the_power_walk k).2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left 414 ih) (the_power_walk_grows k)

theorem the_gap_falls_behind (n : Nat) : 13 * 234 ^ (5 + 2 * n) * (n + 1) ≤ 414 ^ (5 + 2 * n) := by
  induction n with
  | zero => exact Nat.le_of_ble_eq_true rfl
  | succ n ih =>
    rw [show 5 + 2 * (n + 1) = (5 + 2 * n) + 2 by omega, Nat.pow_add 234 (5 + 2 * n) 2, Nat.pow_add 414 (5 + 2 * n) 2,
      show (234 : Nat) ^ 2 = 54756 from rfl, show (414 : Nat) ^ 2 = 171396 from rfl]
    generalize 234 ^ (5 + 2 * n) = P at ih ⊢
    generalize 414 ^ (5 + 2 * n) = Q at ih ⊢
    have k : 54756 * (n + 1 + 1) ≤ 171396 * (n + 1) := by omega
    calc 13 * (P * 54756) * (n + 1 + 1) = (13 * P) * (54756 * (n + 1 + 1)) := by ac_rfl
      _ ≤ (13 * P) * (171396 * (n + 1)) := Nat.mul_le_mul_left _ k
      _ = 13 * P * (n + 1) * 171396 := by ac_rfl
      _ ≤ Q * 171396 := Nat.mul_le_mul_right _ ih

theorem the_power_walls_turn_one_step (k : Nat) :
    (the_power_walk k).2 * (the_power_walk (k + 1)).1 ≤ (the_power_walk (k + 1)).2 * (the_power_walk k).1 := by
  have h := (the_power_walk_stays k).2.2
  show (the_power_walk k).2 * (18 * (the_power_walk k).1 + 5 * (the_power_walk k).2)
    ≤ (18 * (the_power_walk k).1 + 18 * (the_power_walk k).2) * (the_power_walk k).1
  generalize (the_power_walk k).1 = x at *
  generalize (the_power_walk k).2 = y at *
  have e1 : y * (18 * x + 5 * y) = 18 * (x * y) + 5 * (y * y) := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm y 5, Nat.mul_comm y x]
  have e2 : (18 * x + 18 * y) * x = 18 * (x * x) + 18 * (x * y) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm y x]
  rw [e1, e2]; omega

theorem the_low_step (x y x' y' : Nat) (t : y * x' ≤ y' * x) : (18 * x + 5 * y) * x' ≤ (18 * x' + 5 * y') * x := by
  have e1 : (18 * x + 5 * y) * x' = 18 * (x * x') + 5 * (y * x') := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  have e2 : (18 * x' + 5 * y') * x = 18 * (x * x') + 5 * (y' * x) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm x' x]
  rw [e1, e2]; omega

theorem the_high_step (x y x' y' : Nat) (t : y * x' ≤ y' * x) : (18 * x' + 18 * y') * y ≤ (18 * x + 18 * y) * y' := by
  have e1 : (18 * x' + 18 * y') * y = 18 * (y * x') + 18 * (y * y') := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm x' y, Nat.mul_comm y' y]
  have e2 : (18 * x + 18 * y) * y' = 18 * (y' * x) + 18 * (y * y') := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm x y']
  rw [e1, e2]; omega

theorem the_power_low_rises (k : Nat) : ∀ d, ((⟨18 * (the_power_walk k).1 + 5 * (the_power_walk k).2, (the_power_walk k).1,
      (the_power_walk_stays k).1⟩ : Meanings.Fraction).le ⟨18 * (the_power_walk (k + d)).1 + 5 * (the_power_walk (k + d)).2,
      (the_power_walk (k + d)).1, (the_power_walk_stays _).1⟩)
  | 0 => Meanings.Fraction.le_refl _
  | d + 1 => Meanings.Fraction.le_trans (the_power_low_rises k d)
      (the_low_step _ _ _ _ (the_power_walls_turn_one_step (k + d)))

theorem the_power_high_falls (k : Nat) : ∀ d, ((⟨18 * (the_power_walk (k + d)).1 + 18 * (the_power_walk (k + d)).2,
      (the_power_walk (k + d)).2, (the_power_walk_stays _).2.1⟩ : Meanings.Fraction).le
      ⟨18 * (the_power_walk k).1 + 18 * (the_power_walk k).2, (the_power_walk k).2, (the_power_walk_stays k).2.1⟩)
  | 0 => Meanings.Fraction.le_refl _
  | d + 1 => Meanings.Fraction.le_trans
      (q := ⟨18 * (the_power_walk (k + d)).1 + 18 * (the_power_walk (k + d)).2, (the_power_walk (k + d)).2,
        (the_power_walk_stays _).2.1⟩)
      (the_high_step _ _ _ _ (the_power_walls_turn_one_step (k + d))) (the_power_high_falls k d)

theorem the_power_walls_are_ordered (x y : Nat) (h : 5 * (y * y) ≤ 18 * (x * x)) :
    (18 * x + 5 * y) * y ≤ (18 * x + 18 * y) * x := by
  have e1 : (18 * x + 5 * y) * y = 18 * (x * y) + 5 * (y * y) := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  have e2 : (18 * x + 18 * y) * x = 18 * (x * x) + 18 * (x * y) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm y x]
  rw [e1, e2]; omega

theorem the_power_walls_narrow (x y G N : Nat) (split : 18 * (x * x) = 5 * (y * y) + G) (gn : G * N ≤ y * x) :
    (18 * x + 18 * y) * x * N ≤ (18 * x + 5 * y) * y * N + y * x := by
  have e1 : (18 * x + 18 * y) * x * N = 18 * (x * x) * N + 18 * (x * y) * N := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 18 x x, Nat.mul_assoc 18 y x, Nat.mul_comm y x]
  have e2 : (18 * x + 5 * y) * y * N = 18 * (x * y) * N + 5 * (y * y) * N := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 18 x y, Nat.mul_assoc 5 y y]
  rw [e1, e2, split, Nat.add_mul]
  omega

def the_root_by_the_tables_powers : Meanings.Bracketed where
  low n := ⟨18 * (the_power_walk (5 + 2 * n)).1 + 5 * (the_power_walk (5 + 2 * n)).2, (the_power_walk (5 + 2 * n)).1,
    (the_power_walk_stays _).1⟩
  high n := ⟨18 * (the_power_walk (5 + 2 * n)).1 + 18 * (the_power_walk (5 + 2 * n)).2, (the_power_walk (5 + 2 * n)).2,
    (the_power_walk_stays _).2.1⟩
  ordered n := the_power_walls_are_ordered _ _ (the_power_walk_stays _).2.2
  low_rises n := by
    have := the_power_low_rises (5 + 2 * n) 2
    rwa [show 5 + 2 * n + 2 = 5 + 2 * (n + 1) by omega] at this
  high_falls n := by
    have := the_power_high_falls (5 + 2 * n) 2
    rwa [show 5 + 2 * n + 2 = 5 + 2 * (n + 1) by omega] at this
  narrows n := by
    have g := the_power_gap_is (5 + 2 * n)
    have h := (the_power_walk_stays (5 + 2 * n)).2.2
    have grow := the_power_walk_is_at_least (5 + 2 * n)
    have behind := the_gap_falls_behind n
    unfold the_power_gap at g
    show (18 * (the_power_walk (5 + 2 * n)).1 + 18 * (the_power_walk (5 + 2 * n)).2) * (the_power_walk (5 + 2 * n)).1 * (n + 1)
      ≤ (18 * (the_power_walk (5 + 2 * n)).1 + 5 * (the_power_walk (5 + 2 * n)).2) * (the_power_walk (5 + 2 * n)).2 * (n + 1)
        + (the_power_walk (5 + 2 * n)).2 * (the_power_walk (5 + 2 * n)).1
    generalize (the_power_walk (5 + 2 * n)).1 = x at *
    generalize (the_power_walk (5 + 2 * n)).2 = y at *
    apply the_power_walls_narrow x y (18 * (x * x) - 5 * (y * y)) (n + 1) (by omega)
    rw [g, Nat.mul_comm y x]
    exact Nat.le_trans behind grow

theorem the_tables_powers_and_the_halving_are_one : the_root_by_the_tables_powers.Same Meanings.theNorm.bracketed := by
  intro n m
  have h := (the_power_walk_stays (5 + 2 * n)).2.2
  have h' := (the_power_walk_stays (5 + 2 * m)).2.2
  have four : ∀ j : Nat, 4 ^ j = 2 ^ j * 2 ^ j := fun j => by rw [← Nat.mul_pow]
  have root_m := Meanings.theRootOfNinety_holds_the_root m
  have root_n := Meanings.theRootOfNinety_holds_the_root n
  rw [four] at root_m root_n
  constructor
  · show (18 * (the_power_walk (5 + 2 * n)).1 + 5 * (the_power_walk (5 + 2 * n)).2) * 2 ^ m
      ≤ (18 * 2 ^ m + Meanings.theRootOfNinety.cut m + 1) * (the_power_walk (5 + 2 * n)).1
    generalize (the_power_walk (5 + 2 * n)).1 = x at *
    generalize (the_power_walk (5 + 2 * n)).2 = y at *
    generalize Meanings.theRootOfNinety.cut m = c at *
    generalize 2 ^ m = t at *
    have sq : (5 * y * t) * (5 * y * t) ≤ ((c + 1) * x) * ((c + 1) * x) := by
      have m1 := Nat.mul_le_mul_right (5 * (t * t)) h
      have m2 := Nat.mul_le_mul_left (18 * 5 * (x * x)) (Nat.le_of_lt root_m.2)
      calc (5 * y * t) * (5 * y * t) = 5 * (y * y) * (5 * (t * t)) := by ac_rfl
        _ ≤ 18 * (x * x) * (5 * (t * t)) := m1
        _ = 18 * 5 * (x * x) * (t * t) := by ac_rfl
        _ = 90 * (x * x) * (t * t) := by rw [show 18 * 5 = 90 by rfl]
        _ = x * x * (90 * (t * t)) := by ac_rfl
        _ ≤ x * x * ((c + 1) * (c + 1)) := Nat.mul_le_mul_left _ (Nat.le_of_lt root_m.2)
        _ = ((c + 1) * x) * ((c + 1) * x) := by ac_rfl
    have lin := Nat.mul_self_le_mul_self_iff.1 sq
    simp only [Nat.add_mul] at lin ⊢
    simp only [Nat.mul_comm, Nat.mul_left_comm] at lin ⊢
    omega
  · show (18 * 2 ^ n + Meanings.theRootOfNinety.cut n) * (the_power_walk (5 + 2 * m)).2
      ≤ (18 * (the_power_walk (5 + 2 * m)).1 + 18 * (the_power_walk (5 + 2 * m)).2) * 2 ^ n
    generalize (the_power_walk (5 + 2 * m)).1 = x at *
    generalize (the_power_walk (5 + 2 * m)).2 = y at *
    generalize Meanings.theRootOfNinety.cut n = c at *
    generalize 2 ^ n = t at *
    have sq : (c * y) * (c * y) ≤ (18 * x * t) * (18 * x * t) := by
      calc (c * y) * (c * y) = (c * c) * (y * y) := by ac_rfl
        _ ≤ 90 * (t * t) * (y * y) := Nat.mul_le_mul_right _ root_n.1
        _ = 18 * (5 * (y * y)) * (t * t) := by ac_rfl
        _ ≤ 18 * (18 * (x * x)) * (t * t) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h')
        _ = (18 * x * t) * (18 * x * t) := by ac_rfl
    have lin := Nat.mul_self_le_mul_self_iff.1 sq
    simp only [Nat.add_mul] at lin ⊢
    simp only [Nat.mul_comm, Nat.mul_left_comm] at lin ⊢
    omega

theorem the_three_models_of_one_root :
    the_root_by_the_tables_powers.Same Meanings.theNorm.bracketed
      ∧ ((Meanings.Bracketed.ofNat 18).add the_root_by_the_crank).Same Meanings.theNorm.bracketed
      ∧ the_root_by_the_tables_powers.Same ((Meanings.Bracketed.ofNat 18).add the_root_by_the_crank) :=
  have crank : ((Meanings.Bracketed.ofNat 18).add the_root_by_the_crank).Same Meanings.theNorm.bracketed :=
    Meanings.Bracketed.same_trans
      (Meanings.Bracketed.add_same (Meanings.Bracketed.same_refl _) the_crank_and_the_halving_are_one_root)
      eighteen_beside_the_root_is_the_norm
  ⟨the_tables_powers_and_the_halving_are_one, crank,
   Meanings.Bracketed.same_trans the_tables_powers_and_the_halving_are_one (Meanings.Bracketed.same_symm crank)⟩

def the_turn_by_a_rational_angle (p q : Nat) (hq : 0 < q) (hp : p ≤ q) : Meanings.ComplexReal :=
  ⟨Meanings.SignedReal.ofReal (Meanings.cosine p q hq hp), Meanings.SignedReal.ofReal (Meanings.sine p q hq hp)⟩

theorem the_turn_by_a_rational_angle_stays_on_the_circle :
    ((Meanings.theLowCircle 1 1 (by decide) (by decide) 3).le ⟨1, 1, by decide⟩
      ∧ (⟨1, 1, by decide⟩ : Meanings.Fraction).le (Meanings.theHighCircle 1 1 (by decide) (by decide) 3))
    ∧ ((Meanings.theLowCircle 1 2 (by decide) (by decide) 3).le ⟨1, 1, by decide⟩
      ∧ (⟨1, 1, by decide⟩ : Meanings.Fraction).le (Meanings.theHighCircle 1 2 (by decide) (by decide) 3)) :=
  ⟨Meanings.the_circle_at_one_holds_one, Meanings.the_circle_at_a_half_holds_one⟩

theorem the_turn_by_a_rational_angle_is_on_the_circle_at_every_stage (p q : Nat) (hq : 0 < q) (hp : p ≤ q) :
    (((Meanings.cosine p q hq hp).mul (Meanings.cosine p q hq hp)).add
      ((Meanings.sine p q hq hp).mul (Meanings.sine p q hq hp))).Same (Meanings.Bracketed.ofNat 1) :=
  Meanings.the_circle_holds_at_every_stage p q hq hp

theorem where_the_series_cross_and_what_each_side_misses (n : Nat) :
    ((Meanings.EighthTurn.sineBelow.high 5).lt (Meanings.EighthTurn.cosineBelow.low 5)
      ∧ (Meanings.EighthTurn.cosineAbove.high 5).lt (Meanings.EighthTurn.sineAbove.low 5))
    ∧ (Meanings.EighthTurn.theWindowsLowWall.le (Meanings.theHalfTurn.low n)
      ∧ (Meanings.theHalfTurn.high n).le Meanings.EighthTurn.theWindowsHighWall)
    ∧ (0 < (Meanings.EighthTurn.theErrorBelow.low n).over ∧ 0 < (Meanings.EighthTurn.theErrorAbove.low n).over) :=
  ⟨⟨Meanings.EighthTurn.below_the_crossing_cosine_is_past_sine, Meanings.EighthTurn.above_the_crossing_sine_is_past_cosine⟩,
   Meanings.EighthTurn.machins_half_turn_is_in_the_window n, Meanings.EighthTurn.the_errors_are_past_nothing n⟩

theorem the_slip_and_the_coin_flip_turned_over (n m : Nat) (h : 4 ≤ n) :
    (Meanings.findByLooking Meanings.EighthTurn.partedBelow
        ⟨4, Meanings.EighthTurn.below_nothing_until_the_fourth_stage.2⟩).1 = 4
    ∧ (Meanings.findByLooking Meanings.EighthTurn.partedAbove
        ⟨3, Meanings.EighthTurn.above_nothing_until_the_third_stage.2⟩).1 = 3
    ∧ (0 < ((Meanings.EighthTurn.cosineBelow.low n).sub (Meanings.EighthTurn.sineBelow.high n)).over
      ∧ ((Meanings.EighthTurn.sineBelow.high n).sub (Meanings.EighthTurn.cosineBelow.low n)).over = 0)
    ∧ (0 < ((Meanings.EighthTurn.sineAbove.low n).sub (Meanings.EighthTurn.cosineAbove.high n)).over
      ∧ ((Meanings.EighthTurn.cosineAbove.high n).sub (Meanings.EighthTurn.sineAbove.low n)).over = 0)
    ∧ (Meanings.EighthTurn.theErrorBelow.high n).lt (Meanings.EighthTurn.theErrorAbove.low m)
    ∧ ((Meanings.EighthTurn.borweinSum 6).lt Meanings.EighthTurn.theOne
      ∧ Meanings.EighthTurn.theOne.lt (Meanings.EighthTurn.borweinSum 7)) :=
  ⟨Meanings.EighthTurn.the_least_stage_found_by_looking.1, Meanings.EighthTurn.the_least_stage_found_by_looking.2,
   Meanings.EighthTurn.below_one_way_something_and_the_other_nothing h,
   Meanings.EighthTurn.above_one_way_something_and_the_other_nothing (by omega),
   Meanings.EighthTurn.the_error_below_is_under_the_error_above n m, Meanings.EighthTurn.the_borwein_threshold⟩

theorem halving_and_its_arrow (gap : Meanings.EighthTurn.TheGap) (n c d : Nat) :
    (Meanings.EighthTurn.cutOf gap 12).1 = 3216
    ∧ (Meanings.EighthTurn.cutOf gap (n + 1)).1 / 2 = (Meanings.EighthTurn.cutOf gap n).1
    ∧ (Meanings.EighthTurn.cutOf gap n).1 ≤ (Meanings.EighthTurn.cutOf gap (n + 1)).1
    ∧ ((2 * c) / 2 = c ∧ (2 * c + 1) / 2 = c)
    ∧ (2 * (c + 2 ^ d)) % 2 ^ (d + 1) = (2 * c) % 2 ^ (d + 1) :=
  ⟨Meanings.EighthTurn.the_first_twelve_halvings gap, Meanings.EighthTurn.the_present_halved_is_the_past gap n,
   Meanings.EighthTurn.the_record_never_falls gap n, Meanings.EighthTurn.both_futures_halve_to_one_past c,
   Meanings.EighthTurn.doubling_forgets_the_top_bit c d⟩

theorem the_other_one_the_baker (gap : Meanings.EighthTurn.TheGap) :
    ((Meanings.UnitCut.bake (Meanings.EighthTurn.theEighthTurnsRecord gap, Meanings.UnitCut.nothing)).1.cut 11 = 1168
      ∧ ∀ n, (Meanings.UnitCut.bake (Meanings.EighthTurn.theEighthTurnsRecord gap, Meanings.UnitCut.nothing)).2.cut (n + 1)
        = 2 ^ n)
    ∧ Meanings.UnitCut.unbake (Meanings.UnitCut.bake (Meanings.EighthTurn.theEighthTurnsRecord gap, Meanings.UnitCut.nothing))
      = (Meanings.EighthTurn.theEighthTurnsRecord gap, Meanings.UnitCut.nothing)
    ∧ (Meanings.UnitCut.doubled (Meanings.UnitCut.pushed 0 (by decide)
          (Meanings.UnitCut.doubled (Meanings.EighthTurn.theEighthTurnsRecord gap)))
        = Meanings.UnitCut.doubled (Meanings.EighthTurn.theEighthTurnsRecord gap)
      ∧ Meanings.UnitCut.pushed 0 (by decide) (Meanings.UnitCut.doubled (Meanings.EighthTurn.theEighthTurnsRecord gap))
        ≠ Meanings.EighthTurn.theEighthTurnsRecord gap) :=
  ⟨Meanings.EighthTurn.the_eighth_turn_baked_once gap, Meanings.EighthTurn.the_eighth_turn_baked_and_back gap,
   Meanings.EighthTurn.the_eighth_turn_and_it_less_a_half_double_alike gap⟩

def the_borwein_scale (m : Nat) : Int :=
  2 ^ ((the_rational_explanation m).length - 1) * (Meanings.factorial ((the_rational_explanation m).length - 1) : Int)
    * (the_rational_explanation m).tail.foldl (· * ·) 1

def the_shortfall_ratio : Meanings.Fraction := ⟨1761207029433090695936, 2 * 119758828728402036135746784000000, by decide⟩

theorem the_slip_against_the_half_turn :
    (⟨231005, 10 ^ 16, by decide⟩ : Meanings.Fraction).le (Meanings.theHalfTurnsLowWall.mul the_shortfall_ratio)
    ∧ (Meanings.theHalfTurnsHighWall.mul the_shortfall_ratio).le ⟨231006, 10 ^ 16, by decide⟩ := by decide +kernel

theorem the_gap_is_closed_only_by_a_choice_handed_in (x y : Meanings.Bracketed) :
    ((∃ n m, x.PartedAt y n m) → ¬ x.Same y) ∧ (¬ x.Same y → ∃ n m, x.PartedAt y n m) ∧ (x.Same y ∨ ¬ x.Same y) :=
  ⟨Meanings.Bracketed.parted_is_not_same, Meanings.Bracketed.not_same_is_parted, Meanings.Bracketed.same_or_not_by_choice x y⟩

theorem the_diagonal_lands_on_a_crossing_and_the_crossings_read_alike (f : Nat → Meanings.Bracketed) (n : Nat) :
    (((Meanings.Diagonal.theDiagonal f).high (n + 1)).lt ((f n).low (3 ^ (n + 1)))
      ∨ ((f n).high (3 ^ (n + 1))).lt ((Meanings.Diagonal.theDiagonal f).low (n + 1)))
    ∧ the_representation.middle_table true false = the_representation.middle_table false true
    ∧ ((true = false) = (false = true)) :=
  ⟨Meanings.Diagonal.the_diagonal_crosses f n, the_representation.the_click_diagonal.2.2.2.2,
   true_on_false_is_false_on_true_and_implies_true_on_true.1⟩

def the_diagonal_compiles (f : Nat → Meanings.Bracketed) : FACT :=
  IT_COMPILES _ (fun n => Meanings.Diagonal.the_diagonal_is_none_of_them f n)

theorem the_diagonal_clicks (f : Nat → Meanings.Bracketed) :
    the_representation.the_click (the_diagonal_compiles f) = true := rfl

theorem the_diagonal_clicks_as_same_difference (f : Nat → Meanings.Bracketed) :
    Quot.mk the_representation.same_click (the_diagonal_compiles f)
      = Quot.mk the_representation.same_click the_representation.SAME_DIFFERENCE :=
  Quot.sound ((the_diagonal_clicks f).trans same_difference_is_a_click.symm)

theorem asked_only_whether_it_is_true_the_diagonal_is_same_difference (f : Nat → Meanings.Bracketed) :
    the_diagonal_compiles f = the_representation.SAME_DIFFERENCE :=
  two_facts_that_are_true_are_one_fact _ _ ⟨fun n => Meanings.Diagonal.the_diagonal_is_none_of_them f n⟩
    the_representation.same_difference_clicks

end the_pieces_of_the_device

section for_card_three
--| FOR CARD 3.  The checked statements that the propositions of Card 3 are set beside: the series that stops, the bending
--| energy and its stencil, the two derivatives on two coins, the equation on the arms and on the torus, the equation of
--| state on the count, Card 3's fluid action computed on the device, the three ways of the table, the mirror, the weak
--| form, the shape of the table and the whole part.  They are not about the reals.  They stood in Episode 13 until it was
--| cut to what it uses, and are set here in the order they stood, with the names Episode 13 has since given its opening.
--| Which proposition each stands beside, and whether it shows the same thing or a weaker one, is in Card 3's appendix.
open readers_experience the_table an_interpretation readers_interpretation_of_the_experience
set_option autoImplicit false

def kept (table : Table) : Table := table

theorem the_riemann_sum_is_indistinguisahble_from_the_bent_card_with_an_extra_fencepost_of_blanks (a_card : Area) :
        a_card.riemann_integrate.length = compute_the_length_of a_card + the_fencepost_bug := by
  induction a_card with
  | tree _ => rfl
  | dt _ _ _ the_rest => simp only [Area.riemann_integrate, List.length_cons, compute_the_length_of, the_rest]; omega

theorem counted_an_arm_is_its_weight (this that : Bool) : compute_the_length_of (the_proposed_behavior_of_the_device this that) = the_arm_weight this that := by
  cases this <;> cases that <;> decide

def the_trace_of_the_arms       : Area := the_proposed_behavior_of_the_device true true + the_proposed_behavior_of_the_device false false
def the_determinant_of_the_arms : Area := the_proposed_behavior_of_the_device true true * the_proposed_behavior_of_the_device false false - the_proposed_behavior_of_the_device true false * the_proposed_behavior_of_the_device false true

theorem counted_the_trace_of_the_arms_is_the_trace : compute_the_length_of the_trace_of_the_arms = Measurement.the_trace := by
  simp only [the_trace_of_the_arms, the_trick_to_addition, counted_an_arm_is_its_weight]; rfl
theorem counted_the_determinant_of_the_arms_is_the_determinant : compute_the_length_of the_determinant_of_the_arms = the_determinant := by
  simp only [the_determinant_of_the_arms, the_trick_to_subtraction, the_trick_to_multiplication, counted_an_arm_is_its_weight]; rfl

def the_different_on_the_tape : Area := the_hidden_state_of_things + marks_sufficient_for_understanding
def the_turn_on_the_tape      : Area := marks_sufficient_for_understanding - the_hidden_state_of_things

theorem the_different_squared_less_the_turn_squared_is_the_gap_squared :
    no_reflexive_difference_between (the_different_on_the_tape * the_different_on_the_tape - the_turn_on_the_tape * the_turn_on_the_tape)
            (the_length_of_the_argument the_basis.the_reading * the_length_of_the_argument the_basis.the_reading * the_hidden_state_of_things * marks_sufficient_for_understanding)
      ∧ no_reflexive_difference_between (the_different_on_the_tape * the_different_on_the_tape - the_turn_on_the_tape * the_turn_on_the_tape)
            (the_trace_of_the_arms * the_trace_of_the_arms
               - the_length_of_the_argument the_basis.the_reading * the_length_of_the_argument the_basis.the_reading * the_determinant_of_the_arms) := by
  have different : compute_the_length_of the_different_on_the_tape = 23 := by decide
  have turn : compute_the_length_of the_turn_on_the_tape = 13 := by decide
  have frame : compute_the_length_of the_hidden_state_of_things = 5 := by decide
  have memory : compute_the_length_of marks_sufficient_for_understanding = 18 := by decide
  constructor
  · rw [apparent_sameness_clicks_with_the_compiler]
    simp only [the_trick_to_subtraction, the_trick_to_multiplication, different, turn, frame, memory, even_though_the_computation_can_have_another_interpretation]
    rfl
  · rw [apparent_sameness_clicks_with_the_compiler]
    simp only [the_trick_to_subtraction, the_trick_to_multiplication, different, turn, even_though_the_computation_can_have_another_interpretation,
      counted_the_trace_of_the_arms_is_the_trace, counted_the_determinant_of_the_arms_is_the_determinant]
    rfl

def the_cells_left_over : Nat :=
  the_only_logical_inconsistency.infer.length * the_basis.the_reading.length ^ the_free_variable_count + [FACT.Truth].length

theorem the_cells_left_over_are_the_whole_part_of_the_root :
    the_cells_left_over * the_cells_left_over
        ≤ (the_memory_tape.length * the_memory_tape.length) * (the_memory_tape.length * the_memory_tape.length)
            * (the_coordinate_system.gauss.length * the_memory_tape.length)
      ∧ (the_memory_tape.length * the_memory_tape.length) * (the_memory_tape.length * the_memory_tape.length)
            * (the_coordinate_system.gauss.length * the_memory_tape.length)
          < (the_cells_left_over + [FACT.Truth].length) * (the_cells_left_over + [FACT.Truth].length) := by decide

theorem the_click_is_the_order_on_two_truths (this that : Bool) :
    do_these_click? this that = decide (this = true → that = true) := by
  cases this <;> cases that <;> rfl

theorem three_click_and_one_does_not :
    ([(true, true), (true, false), (false, true), (false, false)].filter
        fun arm => decide (arm.1 = true → arm.2 = true)).length = 3 := by decide

theorem the_shape_has_these_eigenproperties (clicks does_not : Int) :
    (clicks + clicks) * (clicks + clicks) - 4 * (clicks * clicks - does_not * clicks) = 4 * (clicks * does_not) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_comm does_not clicks]; omega

theorem the_roots_of_the_shape (clicks does_not root : Int) (the_root_squared : root * root = clicks * does_not) :
    (clicks + root) * (clicks + root) - (clicks + clicks) * (clicks + root) + (clicks * clicks - does_not * clicks) = 0
      ∧ (clicks - root) * (clicks - root) - (clicks + clicks) * (clicks - root) + (clicks * clicks - does_not * clicks) = 0 := by
  constructor <;>
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm does_not clicks, Int.mul_comm root clicks] <;> omega

def the_mirror : Table := fun a b => if a = b then the_coin_sign a else 1

theorem the_mirror_clears_the_table :
    the_table_product the_mirror the_full_table true true = the_trace_of_truth_in_the_device
      ∧ the_table_product the_mirror the_full_table true false = (the_arm_weight true false + the_arm_weight false true : Nat)
      ∧ the_table_product the_mirror the_full_table false true = 0
      ∧ the_table_product the_mirror the_full_table false false = - (bent_card : Int) := by decide

theorem the_mirror_on_both_sides_leaves_the_bent_card_off_the_diagonal :
    the_table_product (the_table_product the_mirror the_full_table) the_mirror true true
        = the_trace_of_truth_in_the_device + (the_arm_weight true false + the_arm_weight false true : Nat)
      ∧ the_table_product (the_table_product the_mirror the_full_table) the_mirror false false
        = the_trace_of_truth_in_the_device - (the_arm_weight true false + the_arm_weight false true : Nat)
      ∧ the_table_product (the_table_product the_mirror the_full_table) the_mirror true false = (bent_card : Int)
      ∧ the_table_product (the_table_product the_mirror the_full_table) the_mirror false true = - (bent_card : Int) := by decide

theorem the_mirror_carries_the_commutator_onto_the_crossings :
    ∀ a b : Bool,
      the_table_product (the_table_product the_mirror (the_table_bracket the_clock_table the_other_clock)) the_mirror a b
        = if a = b then 0
          else - (2 * ((bent_card : Int) * (the_arm_weight true false + the_arm_weight false true : Nat))) := by decide

def the_upness   : Nat := bent_card
def the_distance : Nat := the_memory_tape.length
def the_time     : Nat := the_trace_of_truth_in_the_device
def the_limit    : Nat := the_dimensions_of_universe

def the_same_table      : Table := fun a b => if a = b then 1 else 0
def the_different_table : Table := fun a b => if a = b then 0 else 1

theorem in_the_mirror_it_is_the_same_the_sign_and_the_turn_owed :
    ∀ a b : Bool,
      the_table_product (the_table_product the_mirror the_full_table) the_mirror a b
        = (the_time : Int) * the_same_table a b
          + ((the_arm_weight true false + the_arm_weight false true : Nat) : Int) * the_sign_table a b
          - (the_upness : Int) * the_quarter_turn a b := by decide

theorem the_universe_id_reads_the_level_and_its_zero : ∀ level : Nat, (the_universe_id level).peano.length = level + 1
  | 0 => rfl
  | level + 1 => by
    rw [the_universe_id_steps]
    show (the_universe_id level).peano.length + 1 = level + 1 + 1
    rw [the_universe_id_reads_the_level_and_its_zero level]

theorem the_entropy_is_the_area (tape : List FACT) :
    (the_universe_id tape.length).peano.length = (the_length_of_the_argument tape).riemann_integrate.length := by
  rw [the_universe_id_reads_the_level_and_its_zero, the_riemann_sum_is_indistinguisahble_from_the_bent_card_with_an_extra_fencepost_of_blanks,
                                  even_though_the_computation_can_have_another_interpretation]; rfl

def the_sum_from_above : Nat → Nat
  | 0         => 0
  | level + 1 => the_sum_from_above level + (the_universe_id level).peano.length
def the_sum_from_below : Nat → Nat
  | 0         => 0
  | level + 1 => the_sum_from_below level + ((the_universe_id level).peano.length - the_fencepost_bug)

def the_flux (tape : List FACT) : List FACT := (ComputerProgram.ofTape tape).read

theorem the_flux_is_one_truth_a_fact : ∀ tape : List FACT, the_flux tape = List.replicate tape.length FACT.Truth
  | [] => rfl
  | fact :: rest => by
    show FACT.Truth :: the_flux rest = List.replicate (rest.length + 1) FACT.Truth
    rw [the_flux_is_one_truth_a_fact rest]; rfl

theorem what_goes_in_comes_out (this that : List FACT) :
    (the_flux (this ++ that)).length = (the_flux this).length + (the_flux that).length := by
  simp only [the_flux_is_one_truth_a_fact, List.length_replicate, List.length_append]

theorem in_cells_the_heat_is_the_entropy (tape : List FACT) :
    (the_flux tape).length + the_fencepost_bug = (the_universe_id tape.length).peano.length
      ∧ (the_flux tape).length + the_fencepost_bug = (the_length_of_the_argument tape).riemann_integrate.length := by
  refine ⟨?_, ?_⟩
  · rw [the_flux_is_one_truth_a_fact, List.length_replicate, the_universe_id_reads_the_level_and_its_zero]; rfl
  · rw [the_flux_is_one_truth_a_fact, List.length_replicate, the_riemann_sum_is_indistinguisahble_from_the_bent_card_with_an_extra_fencepost_of_blanks,
      even_though_the_computation_can_have_another_interpretation]

def the_velocity_with (rise : Nat) : Nat → Nat
  | 0         => 0
  | level + 1 => the_velocity_with rise level + rise
def the_temperature_with (rise : Nat) : Nat → Nat
  | 0         => 0
  | level + 1 => the_temperature_with rise level + the_velocity_with rise (level + 1)

theorem the_velocity_is_the_rise_by_the_level (rise : Nat) : ∀ level : Nat, the_velocity_with rise level = rise * level
  | 0 => rfl
  | level + 1 => by rw [the_velocity_with, the_velocity_is_the_rise_by_the_level rise level, Nat.mul_succ]

theorem the_temperature_is_the_acceleration_by_the_area (rise : Nat) : ∀ level : Nat,
    the_temperature_with rise level = rise * the_sum_from_above level
  | 0 => rfl
  | level + 1 => by
    rw [the_temperature_with, the_temperature_is_the_acceleration_by_the_area rise level,
      the_velocity_is_the_rise_by_the_level, the_sum_from_above, the_universe_id_reads_the_level_and_its_zero]
    exact (Nat.mul_add _ _ _).symm

theorem two_readers_one_proportion (this_rise that_rise level : Nat) :
    the_temperature_with this_rise level * that_rise = the_temperature_with that_rise level * this_rise := by
  rw [the_temperature_is_the_acceleration_by_the_area, the_temperature_is_the_acceleration_by_the_area,
    Nat.mul_right_comm this_rise, Nat.mul_right_comm that_rise, Nat.mul_comm this_rise that_rise]

theorem the_equation_of_state_on_the_count (this_rise that_rise level : Nat) (this that : List FACT) :
    the_temperature_with this_rise level = this_rise * the_sum_from_above level
      ∧ the_temperature_with this_rise level * that_rise = the_temperature_with that_rise level * this_rise
      ∧ (the_flux (this ++ that)).length = (the_flux this).length + (the_flux that).length
      ∧ (the_flux this).length + the_fencepost_bug = (the_universe_id this.length).peano.length
      ∧ (the_universe_id this.length).peano.length = (the_length_of_the_argument this).riemann_integrate.length :=
  ⟨the_temperature_is_the_acceleration_by_the_area this_rise level, two_readers_one_proportion this_rise that_rise level,
   what_goes_in_comes_out this that, (in_cells_the_heat_is_the_entropy this).1, the_entropy_is_the_area this⟩

def out_and (space : Direction) (way : Int) : Direction → Int :=
  fun arm => if arm = (true, false) then 1 else if arm = space then way else 0
def five_three_four (first second : Direction) : Direction → Int :=
  fun arm => if arm = (true, false) then 5 else if arm = first then 3 else if arm = second then 4 else 0
def the_null_directions : List (Direction → Int) :=
  [out_and (true, true) 1, out_and (true, true) (-1), out_and (false, true) 1, out_and (false, true) (-1),
   out_and (false, false) 1, out_and (false, false) (-1),
   five_three_four (true, true) (false, true), five_three_four (true, true) (false, false),
   five_three_four (false, true) (false, false)]

theorem a_table_that_reads_nothing_along_the_null_directions_is_the_metric_by_a_number
    (table : Direction → Direction → Int) (symmetric : ∀ this that, table this that = table that this)
    (nothing : ∀ direction ∈ the_null_directions, along table direction = 0) :
    ∀ this that, table this that = - table (true, false) (true, false) * the_metric_on_the_arms this that := by
  have s1 := symmetric (true, false) (true, true)
  have s2 := symmetric (true, false) (false, true)
  have s3 := symmetric (true, false) (false, false)
  have s4 := symmetric (true, true) (false, true)
  have s5 := symmetric (true, true) (false, false)
  have s6 := symmetric (false, true) (false, false)
  have n1 := nothing (out_and (true, true) 1) (by simp [the_null_directions])
  have n2 := nothing (out_and (true, true) (-1)) (by simp [the_null_directions])
  have n3 := nothing (out_and (false, true) 1) (by simp [the_null_directions])
  have n4 := nothing (out_and (false, true) (-1)) (by simp [the_null_directions])
  have n5 := nothing (out_and (false, false) 1) (by simp [the_null_directions])
  have n6 := nothing (out_and (false, false) (-1)) (by simp [the_null_directions])
  have n7 := nothing (five_three_four (true, true) (false, true)) (by simp [the_null_directions])
  have n8 := nothing (five_three_four (true, true) (false, false)) (by simp [the_null_directions])
  have n9 := nothing (five_three_four (false, true) (false, false)) (by simp [the_null_directions])
  simp [along, the_arms, out_and, five_three_four] at n1 n2 n3 n4 n5 n6 n7 n8 n9
  intro this that
  obtain ⟨a, b⟩ := this; obtain ⟨c, d⟩ := that
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [the_metric_on_the_arms, do_these_click?] <;> omega

theorem along_a_difference (this that : Direction → Direction → Int) (direction : Direction → Int) :
    along (fun a b => this a b - that a b) direction = along this direction - along that direction := by
  simp only [along, the_arms, List.map, List.sum_cons, List.sum_nil, Int.sub_mul]; omega

def the_number_left_free (source curvature : Direction → Direction → Int) : Int :=
  curvature (true, false) (true, false) - source (true, false) (true, false)

theorem the_equation_on_the_arms (source curvature : Direction → Direction → Int)
    (the_source_is_symmetric : ∀ this that, source this that = source that this)
    (the_curvature_is_symmetric : ∀ this that, curvature this that = curvature that this)
    (for_every_observer : ∀ direction ∈ the_null_directions, along source direction = along curvature direction) :
    ∀ this that, source this that
      = curvature this that + the_number_left_free source curvature * the_metric_on_the_arms this that := by
  intro this that
  have h := a_table_that_reads_nothing_along_the_null_directions_is_the_metric_by_a_number
    (fun a b => source a b - curvature a b)
    (fun a b => by show source a b - curvature a b = source b a - curvature b a
                   rw [the_source_is_symmetric a b, the_curvature_is_symmetric a b])
    (fun direction member => by rw [along_a_difference, for_every_observer direction member]; omega) this that
  have e : - (source (true, false) (true, false) - curvature (true, false) (true, false))
      = the_number_left_free source curvature := by simp only [the_number_left_free]; omega
  rw [e] at h; omega

theorem the_equation_on_the_torus {n : Nat} (source curvature : Site4 n → Direction → Direction → Int)
    (the_source_is_symmetric : ∀ x this that, source x this that = source x that this)
    (the_curvature_is_symmetric : ∀ x this that, curvature x this that = curvature x that this)
    (for_every_observer : ∀ x, ∀ direction ∈ the_null_directions, along (source x) direction = along (curvature x) direction) :
    ∀ x this that, source x this that
      = curvature x this that + the_number_left_free (source x) (curvature x) * the_metric_on_the_arms this that :=
  fun x => the_equation_on_the_arms (source x) (curvature x) (the_source_is_symmetric x) (the_curvature_is_symmetric x)
    (for_every_observer x)

def the_curvature_on_the_count (rise : Int) (this that : Direction) : Int := if this = that then rise else 0

theorem any_such_table_is_its_half_sum_and_its_half_difference_by_the_metric (out others : Int) :
    ∀ this ∈ the_arms, ∀ that ∈ the_arms,
      2 * (if this = that then (if this = (true, false) then out else others) else 0)
        = (others + out) * the_curvature_on_the_count 1 this that + (others - out) * the_metric_on_the_arms this that := by
  intro this h1 that h2
  simp only [the_arms, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    simp [the_curvature_on_the_count, the_metric_on_the_arms, do_these_click?] <;> omega

def the_curvature_of {n : Nat} (A : Direction → Site4 n → Int) (this that : Direction) (x : Site4 n) : Int :=
  the_difference this (A that) x

theorem the_table_differs_from_itself_turned_over_by_the_curl {n : Nat} (A : Direction → Site4 n → Int)
    (this that : Direction) (x : Site4 n) :
    the_curvature_of A this that x - the_curvature_of A that this x = the_curl_on A this that x := rfl

theorem the_table_of_a_gradient_is_symmetric {n : Nat} (f : Site4 n → Int) (this that : Direction) (x : Site4 n) :
    the_curvature_of (the_gradient f) this that x = the_curvature_of (the_gradient f) that this x := by
  have h := the_curl_of_a_gradient_is_nothing f this that x
  rw [← the_table_differs_from_itself_turned_over_by_the_curl] at h; omega

theorem the_table_less_itself_turned_over_is_the_bent_card_by_the_quarter_turn (a b : Bool) :
    the_full_table a b - the_full_other_table a b = (bent_card : Int) * the_quarter_turn a b := by
  cases a <;> cases b <;> decide

def the_trace_of {n : Nat} (f : Site4 n → Int) (x : Site4 n) : Int :=
  (the_arms.map fun arm => the_metric_on_the_arms arm arm * the_curvature_of (the_gradient f) arm arm x).sum
def the_divergence_of {n : Nat} (f : Site4 n → Int) (that : Direction) (x : Site4 n) : Int :=
  (the_arms.map fun this => the_metric_on_the_arms this this
    * the_difference this (the_curvature_of (the_gradient f) this that) x).sum

theorem the_divergence_of_the_curvature_is_the_difference_of_its_trace {n : Nat} (f : Site4 n → Int)
    (that : Direction) (x : Site4 n) :
    the_divergence_of f that x = the_difference that (the_trace_of f) x := by
  have g1 : the_metric_on_the_arms (true, true) (true, true) = 1 := by decide
  have g2 : the_metric_on_the_arms (true, false) (true, false) = -1 := by decide
  have g3 : the_metric_on_the_arms (false, true) (false, true) = 1 := by decide
  have g4 : the_metric_on_the_arms (false, false) (false, false) = 1 := by decide
  obtain ⟨p, q⟩ := that
  cases p <;> cases q <;>
    simp only [the_divergence_of, the_trace_of, the_curvature_of, the_gradient, the_difference, the_arms, List.map,
      List.sum_cons, List.sum_nil, g1, g2, g3, g4,
      the_steps_commute (true, true) (true, false), the_steps_commute (true, true) (false, true),
      the_steps_commute (true, true) (false, false), the_steps_commute (true, false) (false, true),
      the_steps_commute (true, false) (false, false), the_steps_commute (false, true) (false, false)] <;>
    omega

theorem the_number_and_the_trace_do_not_step {n : Nat} (f : Site4 n → Int)
    (source : Site4 n → Direction → Direction → Int) (number : Site4 n → Int)
    (the_equation : ∀ x this that, source x this that
      = the_curvature_of (the_gradient f) this that x + number x * the_metric_on_the_arms this that)
    (conserved : ∀ that x, (the_arms.map fun this => the_metric_on_the_arms this this
      * (source (the_step this x) this that - source x this that)).sum = 0)
    (that : Direction) (x : Site4 n) :
    the_difference that (fun y => number y + the_trace_of f y) x = 0 := by
  have h := conserved that x
  have d := the_divergence_of_the_curvature_is_the_difference_of_its_trace f that x
  obtain ⟨p, q⟩ := that
  cases p <;> cases q <;>
    simp [the_equation, the_divergence_of, the_difference, the_arms, the_metric_on_the_arms,
      do_these_click?] at h d ⊢ <;>
    omega

theorem the_equation_with_its_constant {n : Nat} (f : Site4 n → Int)
    (source : Site4 n → Direction → Direction → Int) (number : Site4 n → Int)
    (the_equation : ∀ x this that, source x this that
      = the_curvature_of (the_gradient f) this that x + number x * the_metric_on_the_arms this that)
    (conserved : ∀ that x, (the_arms.map fun this => the_metric_on_the_arms this this
      * (source (the_step this x) this that - source x this that)).sum = 0) :
    (∀ x this that, source x this that
        = the_curvature_of (the_gradient f) this that x - the_trace_of f x * the_metric_on_the_arms this that
          + (number x + the_trace_of f x) * the_metric_on_the_arms this that)
      ∧ (∀ way x, number (the_step way x) + the_trace_of f (the_step way x) = number x + the_trace_of f x) := by
  constructor
  · intro x this that; rw [the_equation, Int.add_mul]; omega
  · intro way x
    have h := the_number_and_the_trace_do_not_step f source number the_equation conserved way x
    simp only [the_difference] at h; omega

theorem the_field_equation_on_the_torus {n : Nat} (f : Site4 n → Int)
    (source : Site4 n → Direction → Direction → Int)
    (the_source_is_symmetric : ∀ x this that, source x this that = source x that this)
    (for_every_observer : ∀ x, ∀ direction ∈ the_null_directions,
      along (source x) direction = along (fun this that => the_curvature_of (the_gradient f) this that x) direction)
    (conserved : ∀ that x, (the_arms.map fun this => the_metric_on_the_arms this this
      * (source (the_step this x) this that - source x this that)).sum = 0) :
    ∃ constant : Site4 n → Int,
      (∀ way x, constant (the_step way x) = constant x)
        ∧ ∀ x this that, source x this that
            = the_curvature_of (the_gradient f) this that x - the_trace_of f x * the_metric_on_the_arms this that
              + constant x * the_metric_on_the_arms this that := by
  have the_equation := the_equation_on_the_torus source (fun x this that => the_curvature_of (the_gradient f) this that x)
    the_source_is_symmetric (fun x this that => the_table_of_a_gradient_is_symmetric f this that x) for_every_observer
  have both := the_equation_with_its_constant f source
    (fun x => the_number_left_free (source x) (fun this that => the_curvature_of (the_gradient f) this that x))
    the_equation conserved
  exact ⟨fun x => the_number_left_free (source x) (fun this that => the_curvature_of (the_gradient f) this that x)
    + the_trace_of f x, both.2, both.1⟩

theorem two_by_two_is_one_by_one_twice (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by ac_nf

theorem the_table_weighed_is_the_same_turned_over :
    weighed_by_its_coin the_full_table true false = weighed_by_its_coin the_full_table false true
      ∧ weighed_by_its_coin the_full_table true false = 90 := ⟨rfl, rfl⟩

def summed_along : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | steps + 1, reading => summed_along steps reading + reading steps

theorem two_readings_summed_are_the_two_sums (steps : Nat) (this that : Nat → Int) :
    summed_along steps (fun place => this place + that place) = summed_along steps this + summed_along steps that := by
  induction steps with
  | zero => rfl
  | succ steps ih => simp only [summed_along, ih]; omega

theorem a_difference_summed_is_the_far_end_less_the_near (steps : Nat) (reading : Nat → Int) :
    summed_along steps (fun place => reading (place + 1) - reading place) = reading steps - reading 0 := by
  induction steps with
  | zero => show (0 : Int) = reading 0 - reading 0; omega
  | succ steps ih => simp only [summed_along, ih]; omega

theorem around_a_closed_walk_a_difference_sums_to_nothing (steps : Nat) (reading : Nat → Int)
    (closed : reading steps = reading 0) :
    summed_along steps (fun place => reading (place + 1) - reading place) = 0 := by
  rw [a_difference_summed_is_the_far_end_less_the_near, closed]; omega

theorem the_difference_of_a_product_with_nothing_over (this that : Nat → Int) (place : Nat) :
    this (place + 1) * that (place + 1) - this place * that place
      = this (place + 1) * (that (place + 1) - that place) + that place * (this (place + 1) - this place) := by
  rw [Int.mul_sub, Int.mul_sub, Int.mul_comm (that place) (this (place + 1)), Int.mul_comm (that place) (this place)]
  omega

theorem summation_by_parts_around_a_closed_walk (steps : Nat) (this that : Nat → Int)
    (this_closes : this steps = this 0) (that_closes : that steps = that 0) :
    summed_along steps (fun place => this (place + 1) * (that (place + 1) - that place))
      = - summed_along steps (fun place => that place * (this (place + 1) - this place)) := by
  have closed : (fun place => this place * that place) steps = (fun place => this place * that place) 0 := by
    show this steps * that steps = this 0 * that 0; rw [this_closes, that_closes]
  have h := around_a_closed_walk_a_difference_sums_to_nothing steps (fun place => this place * that place) closed
  have e : (fun place => this (place + 1) * that (place + 1) - this place * that place)
      = fun place => this (place + 1) * (that (place + 1) - that place) + that place * (this (place + 1) - this place) :=
    funext fun place => the_difference_of_a_product_with_nothing_over this that place
  rw [show (fun place => (fun place => this place * that place) (place + 1) - (fun place => this place * that place) place)
        = fun place => this (place + 1) * that (place + 1) - this place * that place from rfl, e,
      two_readings_summed_are_the_two_sums] at h
  omega

theorem the_gap_squared_is_four_of_the_crossings (stay out back : Int) :
    the_gap_squared (the_refinement_table stay out back) = 4 * (out * back) := by
  show (stay + stay) * (stay + stay) - 4 * (stay * stay - out * back) = 4 * (out * back)
  rw [Int.add_mul, Int.mul_add, Int.mul_sub]; omega

theorem kept_struck_and_turned_over :
    the_gap_squared (the_refinement_table 18 5 18) = 360
      ∧ the_gap_squared (the_refinement_table 18 0 18) = 0
      ∧ the_gap_squared (the_refinement_table 18 5 (-18)) = -360 := by decide

def the_direction_up : Bool → Int × Int := fun coin => if coin then (5, 0) else (0, 1)
def the_direction_down : Bool → Int × Int := fun coin => if coin then (5, 0) else (0, -1)
def refined_in_pairs (table : Table) (v : Bool → Int × Int) (coin : Bool) : Int × Int :=
  (the_refine table (fun c => (v c).1) coin, the_refine table (fun c => (v c).2) coin)

theorem the_table_carries_the_two_directions_exactly :
    (∀ coin, refined_in_pairs the_full_table the_direction_up coin
        = the_absurd_product the_outer_radius (the_direction_up coin))
      ∧ (∀ coin, refined_in_pairs the_full_table the_direction_down coin
        = the_absurd_product the_hole (the_direction_down coin)) := by decide

theorem the_weighed_action_is_two_squares (v : Bool → Int) :
    the_action_of (weighed_by_its_coin the_full_table) v
      = 90 * ((v true + v false) * (v true + v false)) + 234 * (v true * v true) := by
  show v true * (18 * 18 * v true + 18 * 5 * v false) + v false * (5 * 18 * v true + 5 * 18 * v false)
      = 90 * ((v true + v false) * (v true + v false)) + 234 * (v true * v true)
  have e1 : v true * (18 * 18 * v true) = 18 * 18 * (v true * v true) := Int.mul_left_comm _ _ _
  have e2 : v true * (18 * 5 * v false) = 18 * 5 * (v true * v false) := Int.mul_left_comm _ _ _
  have e3 : v false * (5 * 18 * v true) = 5 * 18 * (v true * v false) := by
    rw [Int.mul_left_comm, Int.mul_comm (v false) (v true)]
  have e4 : v false * (5 * 18 * v false) = 5 * 18 * (v false * v false) := Int.mul_left_comm _ _ _
  have left : v true * (18 * 18 * v true + 18 * 5 * v false) + v false * (5 * 18 * v true + 5 * 18 * v false)
      = 324 * (v true * v true) + 180 * (v true * v false) + 90 * (v false * v false) := by
    rw [Int.mul_add (v true), Int.mul_add (v false), e1, e2, e3, e4]; omega
  have right : (v true + v false) * (v true + v false)
      = v true * v true + 2 * (v true * v false) + v false * v false := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (v false) (v true)]; omega
  rw [left, right]; omega

theorem a_square_is_never_under_nothing (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

def struck (table : Table) : Table := fun a b => if a = true ∧ b = false then 0 else table a b
def turned_over (table : Table) : Table := fun a b => if a = false ∧ b = true then - table a b else table a b

theorem the_three_maps_on_a_stay_and_two_crossings (stay out back : Int) (a b : Bool) :
    struck (the_refinement_table stay out back) a b = the_refinement_table stay 0 back a b
      ∧ turned_over (the_refinement_table stay out back) a b = the_refinement_table stay out (- back) a b := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

theorem the_gap_squared_of_the_three_ways (stay out back : Int) :
    the_gap_squared (kept (the_refinement_table stay out back)) = 4 * (out * back)
      ∧ the_gap_squared (struck (the_refinement_table stay out back)) = 0
      ∧ the_gap_squared (turned_over (the_refinement_table stay out back)) = - (4 * (out * back)) := by
  refine ⟨the_gap_squared_is_four_of_the_crossings stay out back, ?_, ?_⟩
  · rw [show struck (the_refinement_table stay out back) = the_refinement_table stay 0 back from
        funext fun a => funext fun b => (the_three_maps_on_a_stay_and_two_crossings stay out back a b).1,
      the_gap_squared_is_four_of_the_crossings, Int.zero_mul]; rfl
  · rw [show turned_over (the_refinement_table stay out back) = the_refinement_table stay out (- back) from
        funext fun a => funext fun b => (the_three_maps_on_a_stay_and_two_crossings stay out back a b).2,
      the_gap_squared_is_four_of_the_crossings, Int.mul_neg, Int.mul_neg]

theorem which_arm_each_map_moves (table : Table) (a b : Bool) :
    (struck table a b ≠ table a b → do_these_click? a b = false)
      ∧ (turned_over table a b ≠ table a b → a = false ∧ b = true) := by
  cases a <;> cases b <;> simp [struck, turned_over, do_these_click?]

def comes_round (steps : Nat) (reading : Nat → Int) : Prop := ∀ place, reading (place + steps) = reading place
def one_place_on (reading : Nat → Int) : Nat → Int := fun place => reading (place + 1)
def the_difference_along (reading : Nat → Int) : Nat → Int := fun place => reading (place + 1) - reading place

theorem one_place_on_comes_round (steps : Nat) (reading : Nat → Int) (round : comes_round steps reading) :
    comes_round steps (one_place_on reading) := fun place => by
  show reading (place + steps + 1) = reading (place + 1)
  rw [show place + steps + 1 = place + 1 + steps by omega]; exact round (place + 1)

theorem the_difference_comes_round (steps : Nat) (reading : Nat → Int) (round : comes_round steps reading) :
    comes_round steps (the_difference_along reading) := fun place => by
  show reading (place + steps + 1) - reading (place + steps) = reading (place + 1) - reading place
  rw [show place + steps + 1 = place + 1 + steps by omega, round (place + 1), round place]

theorem what_comes_round_closes (steps : Nat) (reading : Nat → Int) (round : comes_round steps reading) :
    reading steps = reading 0 := by
  have h := round 0; rwa [Nat.zero_add] at h

theorem by_parts_for_what_comes_round (steps : Nat) (this that : Nat → Int)
    (this_round : comes_round steps this) (that_round : comes_round steps that) :
    summed_along steps (fun place => this place * the_difference_along that place)
      = - summed_along steps (fun place => the_difference_along this place * one_place_on that place) := by
  have h := summation_by_parts_around_a_closed_walk steps that this
    (what_comes_round_closes steps that that_round) (what_comes_round_closes steps this this_round)
  have e1 : (fun place => that (place + 1) * (this (place + 1) - this place))
      = fun place => the_difference_along this place * one_place_on that place :=
    funext fun place => Int.mul_comm _ _
  have e2 : (fun place => this place * (that (place + 1) - that place))
      = fun place => this place * the_difference_along that place := rfl
  rw [e1, e2] at h; omega

theorem the_variation_of_the_bending_is_the_fourth_difference (steps : Nat) (bent other : Nat → Int)
    (bent_round : comes_round steps bent) (other_round : comes_round steps other) :
    summed_along steps (fun place =>
        the_difference_along (the_difference_along bent) place * the_difference_along (the_difference_along other) place)
      = summed_along steps (fun place =>
          the_difference_along (the_difference_along (the_difference_along (the_difference_along bent))) place
            * one_place_on (one_place_on other) place) := by
  have d1 := the_difference_comes_round steps bent bent_round
  have d2 := the_difference_comes_round steps _ d1
  have d3 := the_difference_comes_round steps _ d2
  have o1 := the_difference_comes_round steps other other_round
  have s1 := one_place_on_comes_round steps other other_round
  have first := by_parts_for_what_comes_round steps (the_difference_along (the_difference_along bent))
    (the_difference_along other) d2 o1
  have second := by_parts_for_what_comes_round steps
    (the_difference_along (the_difference_along (the_difference_along bent))) (one_place_on other) d3 s1
  have same : (fun place => the_difference_along (the_difference_along (the_difference_along bent)) place
        * one_place_on (the_difference_along other) place)
      = fun place => the_difference_along (the_difference_along (the_difference_along bent)) place
        * the_difference_along (one_place_on other) place := rfl
  rw [same] at first
  omega

theorem the_fourth_difference_is_the_stencil (reading : Nat → Int) (place : Nat) :
    the_difference_along (the_difference_along (the_difference_along (the_difference_along reading))) place
      = reading (place + 4) - 4 * reading (place + 3) + 6 * reading (place + 2) - 4 * reading (place + 1)
        + reading place := by
  simp only [the_difference_along, Nat.add_assoc, Nat.reduceAdd]; omega

def the_bending_energy (steps : Nat) (bent : Nat → Int) : Int :=
  summed_along steps fun place =>
    the_difference_along (the_difference_along bent) place * the_difference_along (the_difference_along bent) place
def the_bending_of_two (steps : Nat) (bent other : Nat → Int) : Int :=
  summed_along steps fun place =>
    the_difference_along (the_difference_along bent) place * the_difference_along (the_difference_along other) place

theorem a_number_of_a_reading_summed (steps : Nat) (number : Int) (reading : Nat → Int) :
    summed_along steps (fun place => number * reading place) = number * summed_along steps reading := by
  induction steps with
  | zero => show (0 : Int) = number * 0; omega
  | succ steps ih => simp only [summed_along, ih, Int.mul_add]

theorem the_second_difference_of_a_reading_moved (bent other : Nat → Int) (number : Int) (place : Nat) :
    the_difference_along (the_difference_along fun p => bent p + number * other p) place
      = the_difference_along (the_difference_along bent) place
        + number * the_difference_along (the_difference_along other) place := by
  simp only [the_difference_along, Int.mul_sub]; omega

theorem a_sum_squared (a number b : Int) :
    (a + number * b) * (a + number * b) = a * a + 2 * (number * (a * b)) + number * number * (b * b) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have e1 : a * (number * b) = number * (a * b) := Int.mul_left_comm _ _ _
  have e2 : number * b * a = number * (a * b) := by rw [Int.mul_assoc, Int.mul_comm b a]
  have e3 : number * b * (number * b) = number * number * (b * b) := two_by_two_is_one_by_one_twice _ _ _ _
  rw [e1, e2, e3]; omega

theorem the_bending_energy_of_a_reading_moved (steps : Nat) (bent other : Nat → Int) (number : Int) :
    the_bending_energy steps (fun place => bent place + number * other place)
      = the_bending_energy steps bent + 2 * (number * the_bending_of_two steps bent other)
        + number * number * the_bending_energy steps other := by
  simp only [the_bending_energy, the_bending_of_two]
  have pointwise : (fun place =>
        the_difference_along (the_difference_along fun p => bent p + number * other p) place
          * the_difference_along (the_difference_along fun p => bent p + number * other p) place)
      = fun place =>
        (the_difference_along (the_difference_along bent) place * the_difference_along (the_difference_along bent) place
          + 2 * (number * (the_difference_along (the_difference_along bent) place
              * the_difference_along (the_difference_along other) place)))
        + number * number * (the_difference_along (the_difference_along other) place
            * the_difference_along (the_difference_along other) place) :=
    funext fun place => by rw [the_second_difference_of_a_reading_moved, a_sum_squared]
  rw [pointwise, two_readings_summed_are_the_two_sums, two_readings_summed_are_the_two_sums,
    a_number_of_a_reading_summed steps (number * number), a_number_of_a_reading_summed steps 2,
    a_number_of_a_reading_summed steps number]

theorem what_comes_round_comes_round_again (steps : Nat) (reading : Nat → Int) (round : comes_round steps reading) :
    ∀ (times place : Nat), reading (place + times * steps) = reading place
  | 0, place => by rw [Nat.zero_mul, Nat.add_zero]
  | times + 1, place => by
    rw [Nat.succ_mul, ← Nat.add_assoc, round, what_comes_round_comes_round_again steps reading round times place]

theorem squares_summed_are_never_under_nothing (steps : Nat) (reading : Nat → Int) :
    0 ≤ summed_along steps (fun place => reading place * reading place) := by
  induction steps with
  | zero => exact Int.le_refl 0
  | succ steps ih =>
    have sq := a_square_is_never_under_nothing (reading steps)
    simp only [summed_along]; omega

theorem squares_that_sum_to_nothing_are_each_nothing (steps : Nat) (reading : Nat → Int)
    (nothing : summed_along steps (fun place => reading place * reading place) = 0) :
    ∀ place, place < steps → reading place = 0 := by
  induction steps with
  | zero => intro place h; omega
  | succ steps ih =>
    have before := squares_summed_are_never_under_nothing steps reading
    have sq := a_square_is_never_under_nothing (reading steps)
    simp only [summed_along] at nothing
    have last : reading steps * reading steps = 0 := by omega
    have rest : summed_along steps (fun place => reading place * reading place) = 0 := by omega
    intro place h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with below | here
    · exact ih rest place below
    · rw [here]; rcases Int.mul_eq_zero.mp last with z | z <;> exact z

theorem stationary_against_all_that_comes_round_is_the_stencil_nothing (steps : Nat) (positive : 0 < steps)
    (bent : Nat → Int) (bent_round : comes_round steps bent)
    (stationary : ∀ other, comes_round steps other → the_bending_of_two steps bent other = 0) :
    ∀ place, the_difference_along (the_difference_along (the_difference_along (the_difference_along bent))) place = 0 := by
  have d4 := the_difference_comes_round steps _ (the_difference_comes_round steps _
    (the_difference_comes_round steps _ (the_difference_comes_round steps bent bent_round)))
  let fourth := the_difference_along (the_difference_along (the_difference_along (the_difference_along bent)))
  let other : Nat → Int := fun place => fourth (place + (2 * steps - 2))
  have other_round : comes_round steps other := fun place => by
    show fourth (place + steps + (2 * steps - 2)) = fourth (place + (2 * steps - 2))
    rw [show place + steps + (2 * steps - 2) = place + (2 * steps - 2) + steps by omega]; exact d4 _
  have two_on : ∀ place, one_place_on (one_place_on other) place = fourth place := fun place => by
    show fourth (place + 1 + 1 + (2 * steps - 2)) = fourth place
    rw [show place + 1 + 1 + (2 * steps - 2) = place + 2 * steps by omega]
    exact what_comes_round_comes_round_again steps fourth d4 2 place
  have h := stationary other other_round
  rw [the_bending_of_two, the_variation_of_the_bending_is_the_fourth_difference steps bent other bent_round other_round] at h
  have squares : summed_along steps (fun place => fourth place * fourth place) = 0 := by
    have same : (fun place => the_difference_along (the_difference_along (the_difference_along (the_difference_along bent))) place
          * one_place_on (one_place_on other) place) = fun place => fourth place * fourth place :=
      funext fun place => by rw [two_on]
    rw [same] at h; exact h
  have inside := squares_that_sum_to_nothing_are_each_nothing steps fourth squares
  intro place
  have again := what_comes_round_comes_round_again steps fourth d4 (place / steps) (place % steps)
  rw [Nat.mul_comm, Nat.mod_add_div] at again
  rw [show the_difference_along (the_difference_along (the_difference_along (the_difference_along bent))) place
        = fourth place from rfl, again]
  exact inside _ (Nat.mod_lt _ positive)

def the_line_through (v h : Bool → Int) (t : Int) : Bool → Int := fun x => v x + t * h x
def the_gateaux_of_the_action (A : Table) (v h : Bool → Int) : Int :=
  (h true * the_refine A v true + h false * the_refine A v false)
    + (h true * the_refine A v true + h false * the_refine A v false)

theorem the_action_along_a_line (A : Table) (sym : A true false = A false true) (v h : Bool → Int) (t : Int) :
    the_action_of A (the_line_through v h t) = the_action_of A v + t * the_gateaux_of_the_action A v h + t * t * the_action_of A h := by
  simp only [the_action_of, the_refine, the_line_through, the_gateaux_of_the_action, sym, Int.mul_add, Int.add_mul]
  ac_nf

theorem the_gateaux_derivative_is_one_thing (A : Table) (sym : A true false = A false true) (v h : Bool → Int) (D R : Int)
    (line : ∀ t : Int, the_action_of A (the_line_through v h t) = the_action_of A v + t * D + t * t * R) :
    D = the_gateaux_of_the_action A v h := by
  have l1 := line 1
  have l2 := line (-1)
  rw [the_action_along_a_line A sym] at l1 l2
  simp only [Int.one_mul, Int.neg_mul, Int.neg_neg, Int.mul_one] at l1 l2
  omega

theorem the_weak_form_is_the_strong_form (r : Bool → Int) :
    (∀ h : Bool → Int, h true * r true + h false * r false = 0) ↔ (r true = 0 ∧ r false = 0) := by
  constructor
  · intro w
    have a := w (fun c => if c then 1 else 0)
    have b := w (fun c => if c then 0 else 1)
    simp at a b
    exact ⟨a, b⟩
  · intro ⟨a, b⟩ h
    rw [a, b, Int.mul_zero, Int.mul_zero, Int.add_zero]

theorem at_the_root_the_direction_up_meets_the_weak_form :
    ∀ coin, the_absurd_product the_outer_radius (the_direction_up coin) = refined_in_pairs the_full_table the_direction_up coin :=
  fun coin => (the_table_carries_the_two_directions_exactly.1 coin).symm

def Formula.native (env : Nat → Int) : Formula → Int
  | .place i => env i
  | .whole z => z
  | .beside a b => a.native env + b.native env
  | .less a b => a.native env - b.native env
  | .eachForEach a b => a.native env * b.native env

def Formula.onTheDevice (env : Nat → an_interpretation) : Formula → an_interpretation
  | .place i => env i
  | .whole z => a_proof_of z
  | .beside a b => a.onTheDevice env + b.onTheDevice env
  | .less a b => a.onTheDevice env - b.onTheDevice env
  | .eachForEach a b => a.onTheDevice env * b.onTheDevice env

theorem the_device_computes_what_lean_computes (env : Nat → an_interpretation) (f : Formula) :
    pick_some_meaning (f.onTheDevice env) = f.native (fun i => pick_some_meaning (env i)) := by
  induction f with
  | place i => rfl
  | whole z => exact is_obviously_an_integer z
  | beside a b iha ihb => show pick_some_meaning (_ + _) = _; rw [the_meaning_of_addition, iha, ihb]; rfl
  | less a b iha ihb => show pick_some_meaning (_ - _) = _; rw [the_meaning_of_subtraction, iha, ihb]; rfl
  | eachForEach a b iha ihb => show pick_some_meaning (_ * _) = _; rw [the_meaning_of_multiplication, iha, ihb]; rfl

def the_momentum_residual : Formula :=
  .less (.beside (.beside (.less (.less (.place 3) (.place 0))
      (.eachForEach (.place 7) (.beside (.less (.place 1) (.place 0)) (.less (.place 2) (.place 0)))))
      (.eachForEach (.place 0) (.less (.place 1) (.place 2))))
      (.less (.place 4) (.place 5)))
    (.place 6)

def the_response_action : Formula :=
  .beside (.eachForEach (.place 8) the_momentum_residual) (.eachForEach (.place 9) (.less (.place 1) (.place 2)))

theorem cards_three_action_is_computed_alike_on_the_device (env : Nat → an_interpretation) :
    pick_some_meaning (the_response_action.onTheDevice env) = the_response_action.native (fun i => pick_some_meaning (env i)) :=
  the_device_computes_what_lean_computes env the_response_action

theorem the_exact_taylor_series_degree_is_the_bent_card : an_exact_polynomial_description = 13 := by decide

theorem the_taylor_series_of_a_cubic (a b c d y h : Int) :
    a + b * (y + h) + c * ((y + h) * (y + h)) + d * ((y + h) * (y + h) * (y + h))
      = (a + b * y + c * (y * y) + d * (y * y * y))
        + (b + (c * y + c * y) + (d * (y * y) + d * (y * y) + d * (y * y))) * h
        + (c + (d * y + d * y + d * y)) * (h * h)
        + d * (h * h * h) := by
  simp only [Int.mul_add, Int.add_mul]; ac_nf

theorem the_residuals_taylor_series_stops_at_the_bent_card (y h : Int) :
    the_residual_at (y + h) = the_residual_at y + (26 * y - 36) * h + an_exact_polynomial_description * (h * h) := by
  rw [the_exact_taylor_series_degree_is_the_bent_card]
  have := the_jacobian_free_difference_is_exact y h
  omega

theorem the_frechet_derivative_is_linear (A : Table) (v h k : Bool → Int) (t : Int) :
    the_gateaux_of_the_action A v (fun x => h x + k x) = the_gateaux_of_the_action A v h + the_gateaux_of_the_action A v k
      ∧ the_gateaux_of_the_action A v (fun x => t * h x) = t * the_gateaux_of_the_action A v h := by
  unfold the_gateaux_of_the_action
  constructor
  · simp only [Int.add_mul]; omega
  · simp only [Int.mul_assoc, Int.mul_add]

theorem the_weighed_table_is_the_same_turned_over_as_a_table :
    weighed_by_its_coin the_full_table true false = weighed_by_its_coin the_full_table false true :=
  the_table_weighed_is_the_same_turned_over.1

theorem the_frechet_expansion_of_the_action (v h : Bool → Int) :
    the_action_of (weighed_by_its_coin the_full_table) (the_line_through v h 1)
        = the_action_of (weighed_by_its_coin the_full_table) v
          + the_gateaux_of_the_action (weighed_by_its_coin the_full_table) v h + the_action_of_the_weighed_table h
      ∧ 0 ≤ the_action_of_the_weighed_table h ∧ the_action_of_the_weighed_table h ≤ 28 * the_weighed_square h := by
  refine ⟨?_, the_remainder_is_never_negative h, the_remainder_is_bounded_by_the_norm_in_every_direction h⟩
  rw [the_action_along_a_line _ the_weighed_table_is_the_same_turned_over_as_a_table]
  simp only [Int.one_mul]; rfl

theorem the_gateaux_is_the_frechet_in_a_direction (v h : Bool → Int) (t : Int) :
    the_action_of (weighed_by_its_coin the_full_table) (the_line_through v h t)
      = the_action_of (weighed_by_its_coin the_full_table) v
        + the_gateaux_of_the_action (weighed_by_its_coin the_full_table) v (fun x => t * h x)
        + t * t * the_action_of_the_weighed_table h := by
  rw [the_action_along_a_line _ the_weighed_table_is_the_same_turned_over_as_a_table,
    (the_frechet_derivative_is_linear _ v h h t).2]; rfl

--| ABOUT THE SOLUTION.  The author's, 27 November 2026: the error laws are recovered by knowing the first and the second
--| derivative at the solution (declared).  What is checked.  There the residual is nothing, so its series has two terms.
--| The linear step leaves the coefficient by the distance squared, and Halley's the coefficient squared by the distance
--| cubed, over a thing that is the same whichever solution the distance is taken from.  These are for whole-number
--| letters; the device's own distance has a part by the root, and is below.
def about_the_solution (c d e : Int) : Int := c * d * e + c * (e * e)
def its_slope (c d e : Int) : Int := c * d + (c + c) * e

--| THE LINEAR STEP LEAVES THE SQUARE.  The distance by the slope, less the residual, is the coefficient by the distance squared.
theorem newton_about_the_solution (c d e : Int) :
    e * its_slope c d e - about_the_solution c d e = c * (e * e) := by
  simp only [its_slope, about_the_solution, Int.mul_add, Int.add_mul]; ac_nf; omega

--| HALLEY'S STEP LEAVES THE CUBE.  And what it is over is the same whichever solution the distance is taken from.
theorem halley_about_the_solution (c d e : Int) :
    e * (its_slope c d e * its_slope c d e - c * about_the_solution c d e) - about_the_solution c d e * its_slope c d e
        = c * c * (e * e * e)
      ∧ its_slope c d e * its_slope c d e - c * about_the_solution c d e
        = c * c * (e * e + e * e + e * e + (e * d + e * d + e * d) + d * d) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [its_slope, about_the_solution, Int.mul_add, Int.add_mul, Int.mul_sub] <;> ac_nf <;> omega

def thrice (x : Int) : Int := x + x + x

--| HALLEY'S TURN, on a pair.  The series solved to its second term, with one of the two steps in that term taken as the
--| linear step.
def a_halley_turn_for (c t m : Int) (p : Int × Int) : Int × Int :=
  (c * c * (p.1 * p.1 * p.1) - thrice (c * m * (p.1 * p.2 * p.2)) + (t * m * (p.2 * p.2 * p.2) + t * m * (p.2 * p.2 * p.2)),
   thrice (c * c * (p.1 * p.1 * p.2)) - (thrice (c * t * (p.1 * p.2 * p.2)) + thrice (c * t * (p.1 * p.2 * p.2)))
     + (thrice (t * t) + t * t - c * m) * (p.2 * p.2 * p.2))

--| A pair with a part by the root, by itself and by itself again.
def cubed_for (ρ : Int) (d : Int × Int) : Int × Int :=
  (d.1 * d.1 * d.1 + thrice (ρ * (d.1 * d.2 * d.2)), thrice (d.1 * d.1 * d.2) + ρ * (d.2 * d.2 * d.2))

theorem a_halley_turn_cubes_the_distance_for (c t m ρ : Int) (round_trip : ρ = t * t - c * m) (p : Int × Int) :
    the_distance_up_for c t (a_halley_turn_for c t m p) = cubed_for ρ (the_distance_up_for c t p)
      ∧ the_distance_down_for c t (a_halley_turn_for c t m p) = cubed_for ρ (the_distance_down_for c t p) := by
  obtain ⟨N, D⟩ := p
  subst round_trip
  simp only [the_distance_up_for, the_distance_down_for, a_halley_turn_for, cubed_for, thrice]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> dsimp only <;>
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> ac_nf <;> omega

--| IT IS HALLEY'S.  The place, less the residual by its slope over the slope squared less the coefficient by the residual:
--| cross-multiplied.  R is the residual of the pair, S its slope, and the second variation is twice the coefficient.
theorem the_halley_turn_is_halleys (c t m N D : Int) :
    (a_halley_turn_for c t m (N, D)).1
        = N * (((c + c) * N - (t + t) * D) * ((c + c) * N - (t + t) * D) - c * (c * (N * N) - (t + t) * (N * D) + m * (D * D)))
          - (c * (N * N) - (t + t) * (N * D) + m * (D * D)) * ((c + c) * N - (t + t) * D)
      ∧ (a_halley_turn_for c t m (N, D)).2
        = D * (((c + c) * N - (t + t) * D) * ((c + c) * N - (t + t) * D) - c * (c * (N * N) - (t + t) * (N * D) + m * (D * D))) := by
  simp only [a_halley_turn_for, thrice]
  refine ⟨?_, ?_⟩ <;>
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul] <;> ac_nf <;> omega

--| What the linear step leaves and what Halley's leaves: the square and the cube of one pair.
theorem the_linear_turn_squares_and_halleys_cubes (p : Int × Int) :
    the_distance_to_the_upper_root (a_turn_of_the_crank p)
        = the_absurd_product (the_distance_to_the_upper_root p) (the_distance_to_the_upper_root p)
      ∧ the_distance_up_for 13 18 (a_halley_turn_for 13 18 18 p)
        = the_absurd_product (the_distance_to_the_upper_root p)
            (the_absurd_product (the_distance_to_the_upper_root p) (the_distance_to_the_upper_root p)) := by
  refine ⟨(a_turn_squares_the_distance p).1, ?_⟩
  rw [(a_halley_turn_cubes_the_distance_for 13 18 18 90 (by decide) p).1]
  obtain ⟨N, D⟩ := p
  simp only [cubed_for, thrice, the_absurd_product, the_distance_to_the_upper_root, the_distance_up_for,
    show the_round_trip = 90 from by decide]
  refine Prod.ext ?_ ?_ <;> dsimp only <;>
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> ac_nf <;> omega

--| ABOUT THE SOLUTION OF THE BEAM.  Where the reading is stationary against a move, the energy moved is the energy and the
--| number squared by the energy of the move: no first term, and nothing past the second.
theorem about_a_stationary_reading_the_energy_is_the_second_term_alone
    (steps : Nat) (bent other : Nat → Int) (number : Int) (stationary : the_bending_of_two steps bent other = 0) :
    the_bending_energy steps (fun place => bent place + number * other place)
      = the_bending_energy steps bent + number * number * the_bending_energy steps other := by
  rw [the_bending_energy_of_a_reading_moved, stationary]; omega

--| THE TWO ONE-SIDED DIFFERENCES.  The author's, 27 November 2026: where there is no second variation to hand, subtract
--| the two formulations; that is the approximation (declared).  What is checked, on the device's residual.  The step
--| forward and the step back, taken together, are the slope by twice the step, with nothing left over.  Taken apart, they
--| are the second variation by the step squared.  And the slope a step on, less the slope, is the second variation by the
--| step, with nothing left over.  Nothing is differentiated: values are subtracted.
theorem the_step_forward_and_the_step_back (y h : Int) :
    (the_residual_at (y + h) - the_residual_at y) + (the_residual_at y - the_residual_at (y - h)) = (26 * y - 36) * (h + h)
      ∧ (the_residual_at (y + h) - the_residual_at y) - (the_residual_at y - the_residual_at (y - h)) = 26 * (h * h)
      ∧ (26 * (y + h) - 36) - (26 * y - 36) = 26 * h := by
  have forward := the_jacobian_free_difference_is_exact y h
  have back := the_jacobian_free_difference_is_exact (y - h) h
  rw [Int.sub_add_cancel] at back
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc] at forward back ⊢
  refine ⟨?_, ?_, ?_⟩ <;> omega

--| On any row of places: the step from here and the step from the next place, together, are two places on less here, and
--| apart are the second difference.
theorem on_any_row_the_two_steps_together_and_apart (reading : Nat → Int) (place : Nat) :
    the_difference_along reading (place + 1) + the_difference_along reading place = reading (place + 2) - reading place
      ∧ the_difference_along reading (place + 1) - the_difference_along reading place
          = the_difference_along (the_difference_along reading) place := by
  constructor
  · show reading (place + 1 + 1) - reading (place + 1) + (reading (place + 1) - reading place) = reading (place + 1 + 1) - reading place
    omega
  · rfl

--| A RING OF FOUR.  Four places that come round, each with the next.  A reading on them that is stationary for the bending
--| energy against every reading that comes round is level: all four are one.
theorem on_a_ring_of_four_a_stationary_reading_is_level (bent : Nat → Int) (round : comes_round 4 bent)
    (stationary : ∀ other, comes_round 4 other → the_bending_of_two 4 bent other = 0) :
    ∀ place, bent (place + 1) = bent place := by
  intro place
  have stencil := stationary_against_all_that_comes_round_is_the_stencil_nothing 4 (by decide) bent round stationary
  have here := stencil place
  have next := stencil (place + 1)
  have after := stencil (place + 2)
  rw [the_fourth_difference_is_the_stencil] at here next after
  have round_here := round place
  have round_next := round (place + 1)
  have round_after := round (place + 2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at here next after round_here round_next round_after
  omega

end for_card_three

section six_orders_and_two_rings

--| SIX ORDERS AND TWO RINGS.  The author's, 27 November 2026: eight formulations, six given and two inferred; the two rings
--| are the trinary operation, and the six orders are the ways the three physical theories are assigned to it (declared).
--| The readings of the two rings the author calibrates as proposed, and they are not here.  What is checked is a count.
--| Three things, and each of the three pairs settled one way or the other: eight ways.  Six are an order.  Two go round,
--| each before the next and the last before the first, one in each direction.  In an order, two that agree settle the
--| third; in a ring nothing is settled by two.  And three things go into three places six ways, three from each ring cut
--| at each of its places.  Nothing here says which thing is which theory.
def the_eight_ways_to_settle_three_pairs : List (Bool × Bool × Bool) :=
  [true, false].flatMap fun the_first_before_the_second => [true, false].flatMap fun the_second_before_the_third =>
    [true, false].map fun the_first_before_the_third => (the_first_before_the_second, the_second_before_the_third, the_first_before_the_third)

def it_goes_round (way : Bool × Bool × Bool) : Bool := (way.1 && way.2.1 && !way.2.2) || (!way.1 && !way.2.1 && way.2.2)

theorem six_are_an_order_and_two_go_round :
    the_eight_ways_to_settle_three_pairs.length = 8
      ∧ (the_eight_ways_to_settle_three_pairs.filter fun way => !it_goes_round way).length = 6
      ∧ the_eight_ways_to_settle_three_pairs.filter it_goes_round = [(true, true, false), (false, false, true)] := by decide

theorem in_an_order_two_that_agree_settle_the_third :
    ∀ way ∈ the_eight_ways_to_settle_three_pairs, it_goes_round way = false → way.1 = way.2.1 → way.2.2 = way.1 := by decide

theorem in_a_ring_the_two_agree_and_the_third_is_the_other_way :
    ∀ way ∈ the_eight_ways_to_settle_three_pairs, it_goes_round way = true → way.1 = way.2.1 ∧ way.2.2 = !way.1 := by decide

--| The two rings are one ring turned over.
theorem the_one_ring_is_the_other_turned_over :
    ∀ way ∈ the_eight_ways_to_settle_three_pairs, it_goes_round way = it_goes_round (!way.1, !way.2.1, !way.2.2) := by decide

--| THREE THINGS IN THREE PLACES.  Six ways.  How each settles the three pairs, and which ring it is a cut of.
def three_things_in_three_places : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (1, 2, 0), (2, 0, 1), (0, 2, 1), (2, 1, 0), (1, 0, 2)]

def where_it_stands (things : Nat × Nat × Nat) (thing : Nat) : Nat :=
  if things.1 = thing then 0 else if things.2.1 = thing then 1 else 2

def how_it_settles_the_pairs (things : Nat × Nat × Nat) : Bool × Bool × Bool :=
  (decide (where_it_stands things 0 < where_it_stands things 1), decide (where_it_stands things 1 < where_it_stands things 2),
   decide (where_it_stands things 0 < where_it_stands things 2))

def cut_from_the_ring_as_written (things : Nat × Nat × Nat) : Bool := (things.1 + 1) % 3 = things.2.1

theorem the_six_assignments_are_the_six_orders :
    three_things_in_three_places.map how_it_settles_the_pairs
        = [(true, true, true), (false, true, false), (true, false, false), (true, false, true), (false, false, false), (false, true, true)]
      ∧ (three_things_in_three_places.map how_it_settles_the_pairs).all (fun way => !it_goes_round way) = true
      ∧ ((three_things_in_three_places.map how_it_settles_the_pairs).eraseDups).length = 6 := by decide

theorem three_come_of_each_ring :
    (three_things_in_three_places.filter cut_from_the_ring_as_written).length = 3
      ∧ (three_things_in_three_places.filter fun things => !cut_from_the_ring_as_written things).length = 3 := by decide

end six_orders_and_two_rings

section the_step_that_goes_both_ways

--| THE STEP THAT GOES BOTH WAYS.  The author's, 27 November 2026: polynomials in place of Fourier modes generate quantum
--| mechanics under a slightly different metric, one that goes both ways; the bit is the arrow of time; and the quantum
--| model is the fluid formulation of the electron (all declared).  What is checked, on Episode 12's turns in whole
--| numbers, for every step.  The step one way, n along and one across, is not on the circle: it is long by one.  The step
--| forward by the step back is whole, with nothing across.  The step forward over the step back is the step twice over
--| its length squared, and that is on the circle, exactly, with whole parts over a whole radius.  Read back it is undone.
--| And any number of such steps stays on the circle.  No exponential is taken and no root.  This is a turn that keeps its
--| length; it is not Schrödinger's equation, and no density or velocity is here.
theorem the_step_one_way_is_long_by_one (n : Int) : the_gaussian_norm (n, 1) = n * n + 1 := by
  simp only [the_gaussian_norm]; omega

theorem the_step_forward_by_the_step_back_is_whole (n : Int) : the_gaussian_product (n, 1) (n, -1) = (n * n + 1, 0) := by
  simp only [the_gaussian_product]; refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

def the_step_both_ways (n : Int) : Int × Int := the_gaussian_product (n, 1) (n, 1)

theorem the_step_both_ways_is (n : Int) : the_step_both_ways n = (n * n - 1, n + n) := by
  simp only [the_step_both_ways, the_gaussian_product]; refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

theorem the_step_both_ways_is_on_the_circle (n : Int) :
    the_gaussian_norm (the_step_both_ways n) = (n * n + 1) * (n * n + 1) := by
  rw [the_step_both_ways, the_norm_of_a_product, the_step_one_way_is_long_by_one]

theorem read_back_the_step_both_ways_is_undone (n : Int) :
    the_gaussian_product (the_step_both_ways n) ((the_step_both_ways n).1, - (the_step_both_ways n).2)
      = ((n * n + 1) * (n * n + 1), 0) := by
  have on_the_circle := the_step_both_ways_is_on_the_circle n
  generalize the_step_both_ways n = step at on_the_circle ⊢
  obtain ⟨along, across⟩ := step
  simp only [the_gaussian_norm] at on_the_circle
  simp only [the_gaussian_product, Int.mul_neg, Int.sub_neg]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · omega
  · rw [Int.mul_comm across along]; omega

theorem any_number_of_steps_both_ways_stay_on_the_circle (n : Int) (steps : Nat) :
    the_gaussian_norm (the_phase_walk (the_step_both_ways n) steps) = ((n * n + 1) * (n * n + 1)) ^ steps := by
  induction steps with
  | zero => rw [Int.pow_zero]; rfl
  | succ so_far it_holds =>
    show the_gaussian_norm (the_gaussian_product (the_phase_walk (the_step_both_ways n) so_far) (the_step_both_ways n)) = _
    rw [the_norm_of_a_product, it_holds, the_step_both_ways_is_on_the_circle, Int.pow_succ]

--| At a fifth it is twenty-four along and ten across over twenty-six: twelve and five over thirteen.
theorem at_a_fifth_the_step_both_ways_is_twelve_and_five_over_thirteen :
    the_step_both_ways 5 = (2 * 12, 2 * 5) ∧ the_gaussian_norm (the_step_both_ways 5) = (2 * 13) * (2 * 13) := by decide

end the_step_that_goes_both_ways

section light_and_matter_on_the_links
--| LIGHT AND MATTER ON THE LINKS.  The device's two equations on the four-torus, as they stood in Episode 13 until it was cut
--| to what it uses: the field as the curl of the links, a gradient that does not move it, the current kept; one action of
--| light and matter left by a turn at every site; the action at a link with the link moved, exactly, the move and the move
--| squared; the equation in a link over the other ways; the matter's equation at a site; and the vacuum, which meets them.
--| Each moved action is what it was, the move by a multiplier, and the move squared by something written out, with nothing
--| past the second: that remainder is the error of the linear step, exactly.  The author's, of the equation in a link: it
--| looks exactly like the electron's, and is this device's (declared).  Nothing is summed over fields, and the only field
--| shown to meet the equations is the vacuum.
open readers_experience the_table an_interpretation readers_interpretation_of_the_experience
set_option autoImplicit false

theorem the_curl_differenced_around_three_directions_is_nothing {n : Nat} (A : Direction → Site4 n → Int)
    (first second third : Direction) (x : Site4 n) :
    the_difference first (the_curl_on A second third) x + the_difference second (the_curl_on A third first) x
      + the_difference third (the_curl_on A first second) x = 0 := by
  simp only [the_difference, the_curl_on]
  rw [the_steps_commute first second x, the_steps_commute first third x, the_steps_commute second third x]
  omega

def the_field_of {n : Nat} (A : Direction → Site4 n → Int) (this that : Direction) (x : Site4 n) : Int :=
  the_curvature_of A this that x - the_curvature_of A that this x

theorem the_field_is_the_curl {n : Nat} (A : Direction → Site4 n → Int) (this that : Direction) (x : Site4 n) :
    the_field_of A this that x = the_curl_on A this that x := rfl

theorem a_gradient_does_not_move_the_field {n : Nat} (A : Direction → Site4 n → Int) (f : Site4 n → Int)
    (this that : Direction) (x : Site4 n) :
    the_field_of (fun arm site => A arm site + the_gradient f arm site) this that x = the_field_of A this that x := by
  simp only [the_field_of, the_curvature_of, the_gradient, the_difference]
  rw [the_steps_commute this that x]; omega

def the_current_of {n : Nat} (A : Direction → Site4 n → Int) (that : Direction) (x : Site4 n) : Int :=
  (the_arms.map fun this => the_metric_on_the_arms this this * the_metric_on_the_arms that that
    * the_difference this (the_field_of A this that) x).sum

theorem the_current_is_conserved {n : Nat} (A : Direction → Site4 n → Int) (x : Site4 n) :
    (the_arms.map fun that => the_difference that (the_current_of A that) x).sum = 0 := by
  have g1 : the_metric_on_the_arms (true, true) (true, true) = 1 := by decide
  have g2 : the_metric_on_the_arms (true, false) (true, false) = -1 := by decide
  have g3 : the_metric_on_the_arms (false, true) (false, true) = 1 := by decide
  have g4 : the_metric_on_the_arms (false, false) (false, false) = 1 := by decide
  simp only [the_current_of, the_field_of, the_curvature_of, the_difference, the_arms, List.map, List.sum_cons, List.sum_nil,
    g1, g2, g3, g4]
  rw [the_steps_commute (true, true) (true, false) x, the_steps_commute (true, true) (false, true) x,
      the_steps_commute (true, true) (false, false) x, the_steps_commute (true, false) (false, true) x,
      the_steps_commute (true, false) (false, false) x, the_steps_commute (false, true) (false, false) x]
  omega

def the_action_of_light_and_matter_at {n : Nat} (state : Site4 n → Turns) (U : Torus4 n)
    (this that way : Direction) (x : Site4 n) : Int × Turns × Turns :=
  (the_turns_action (the_square4 U this that x), boom_shakalaka state U way x, the_state_against_itself state x)

theorem the_action_of_light_and_matter_is_left_by_a_turn_at_every_site {n : Nat} (state : Site4 n → Turns) (U : Torus4 n)
    (g : Site4 n → Turns) (unit : ∀ x, the_turns_norm (g x) = 1) (this that way : Direction) (x : Site4 n) :
    the_action_of_light_and_matter_at (the_gauged_state state g) (the_gauged_torus4 U g) this that way x
      = the_action_of_light_and_matter_at state U this that way x := by
  simp only [the_action_of_light_and_matter_at, the_gauged_square4 U g unit, a_unit_turn_leaves_the_action _ _ (unit _),
    the_state_carried_back_is_gauge_invariant state U g unit, the_state_against_itself_is_gauge_invariant state g unit]

theorem the_action_of_the_links_varies_by_its_squares (U : TurnsLattice) (d i j : Bool) (X : Turns) (t : Int) :
    ∃ Y₁ Y₂ Y₃ Y₄ : Turns,
      the_turns_lattice_action (the_varied_turns_lattice U d i j X t)
        = the_turns_lattice_action U
          + t * (the_first_variation_of_the_turns (the_turns_square U false false) Y₁
                + the_first_variation_of_the_turns (the_turns_square U false true) Y₂
                + the_first_variation_of_the_turns (the_turns_square U true false) Y₃
                + the_first_variation_of_the_turns (the_turns_square U true true) Y₄)
          + t * t * (the_turns_action Y₁ + the_turns_action Y₂ + the_turns_action Y₃ + the_turns_action Y₄) := by
  obtain ⟨Y₁, h₁⟩ := each_turns_square_holds_a_link_once U d i j X t false false
  obtain ⟨Y₂, h₂⟩ := each_turns_square_holds_a_link_once U d i j X t false true
  obtain ⟨Y₃, h₃⟩ := each_turns_square_holds_a_link_once U d i j X t true false
  obtain ⟨Y₄, h₄⟩ := each_turns_square_holds_a_link_once U d i j X t true true
  refine ⟨Y₁, Y₂, Y₃, Y₄, ?_⟩
  simp only [the_turns_lattice_action, h₁, h₂, h₃, h₄, the_turns_action_stops_at_second_order, Int.mul_add]
  omega

def the_torus_with_one_link_moved {n : Nat} (U : Torus4 n) (way : Direction) (x : Site4 n) (X : Turns) (t : Int) : Torus4 n :=
  fun other y => if other = way ∧ y = x then the_varied_turns (U way x) X t else U other y

theorem the_state_carried_back_varies_by_the_current {n : Nat} (state : Site4 n → Turns) (U : Torus4 n)
    (way : Direction) (x : Site4 n) (X : Turns) (t : Int) :
    boom_shakalaka state (the_torus_with_one_link_moved U way x X t) way x
      = the_varied_turns (boom_shakalaka state U way x) (the_current_in_the_link state way x X) t := by
  simp only [boom_shakalaka, the_torus_with_one_link_moved, the_current_in_the_link, and_self, if_true,
    the_product_is_linear_on_the_left, the_product_is_linear_on_the_right]

theorem the_square_ahead_with_the_link_moved {n : Nat} (U : Torus4 n) (way other : Direction) (x : Site4 n) (X : Turns)
    (t : Int) (another_way : other ≠ way) (the_step_leaves : the_step other x ≠ x) :
    the_square4 (the_torus_with_one_link_moved U way x X t) way other x
      = the_varied_turns (the_square4 U way other x)
          (the_turns_holonomy X (U other (the_step way x)) (U way (the_step other x)) (U other x)) t := by
  have bottom : the_torus_with_one_link_moved U way x X t way x = the_varied_turns (U way x) X t := if_pos ⟨rfl, rfl⟩
  have right : the_torus_with_one_link_moved U way x X t other (the_step way x) = U other (the_step way x) :=
    if_neg (fun both => another_way both.1)
  have top : the_torus_with_one_link_moved U way x X t way (the_step other x) = U way (the_step other x) :=
    if_neg (fun both => the_step_leaves both.2)
  have left : the_torus_with_one_link_moved U way x X t other x = U other x := if_neg (fun both => another_way both.1)
  simp only [the_square4, bottom, right, top, left]
  exact (the_turns_holonomy_is_linear_in_each_link _ _ _ _ _ _).1

theorem the_square_behind_with_the_link_moved {n : Nat} (U : Torus4 n) (way other : Direction) (x behind : Site4 n)
    (X : Turns) (t : Int) (another_way : other ≠ way) (one_step_back : the_step other behind = x)
    (not_the_site : behind ≠ x) :
    the_square4 (the_torus_with_one_link_moved U way x X t) other way behind
      = the_varied_turns (the_square4 U other way behind)
          (the_turns_holonomy (U other behind) X (U other (the_step way behind)) (U way behind)) t := by
  have bottom : the_torus_with_one_link_moved U way x X t other behind = U other behind :=
    if_neg (fun both => another_way both.1)
  have right : the_torus_with_one_link_moved U way x X t way (the_step other behind) = the_varied_turns (U way x) X t := by
    rw [one_step_back]; exact if_pos ⟨rfl, rfl⟩
  have top : the_torus_with_one_link_moved U way x X t other (the_step way behind) = U other (the_step way behind) :=
    if_neg (fun both => another_way both.1)
  have left : the_torus_with_one_link_moved U way x X t way behind = U way behind := if_neg (fun both => not_the_site both.2)
  have the_far_side : U way (the_step other behind) = U way x := by rw [one_step_back]
  simp only [the_square4, bottom, right, top, left, the_far_side]
  exact (the_turns_holonomy_is_linear_in_each_link _ _ _ _ _ _).2.1

def the_action_at_the_link {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way other : Direction) (x behind : Site4 n) : Int :=
  the_turns_action (the_square4 U way other x) + the_turns_action (the_square4 U other way behind)
    + (boom_shakalaka state U way x).1

def what_multiplies_the_move {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way other : Direction) (x behind : Site4 n)
    (X : Turns) : Int :=
  the_first_variation_of_the_turns (the_square4 U way other x)
      (the_turns_holonomy X (U other (the_step way x)) (U way (the_step other x)) (U other x))
    + the_first_variation_of_the_turns (the_square4 U other way behind)
      (the_turns_holonomy (U other behind) X (U other (the_step way behind)) (U way behind))
    + (the_current_in_the_link state way x X).1

theorem the_action_at_the_link_with_the_link_moved {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way other : Direction)
    (x behind : Site4 n) (X : Turns) (t : Int) (another_way : other ≠ way) (the_step_leaves : the_step other x ≠ x)
    (one_step_back : the_step other behind = x) (not_the_site : behind ≠ x) :
    the_action_at_the_link state (the_torus_with_one_link_moved U way x X t) way other x behind
      = the_action_at_the_link state U way other x behind
        + t * what_multiplies_the_move state U way other x behind X
        + t * t * (the_turns_action (the_turns_holonomy X (U other (the_step way x)) (U way (the_step other x)) (U other x))
                  + the_turns_action (the_turns_holonomy (U other behind) X (U other (the_step way behind)) (U way behind))) := by
  have ahead := the_turns_action_stops_at_second_order (the_square4 U way other x)
    (the_turns_holonomy X (U other (the_step way x)) (U way (the_step other x)) (U other x)) t
  have back := the_turns_action_stops_at_second_order (the_square4 U other way behind)
    (the_turns_holonomy (U other behind) X (U other (the_step way behind)) (U way behind)) t
  have carried : (the_varied_turns (boom_shakalaka state U way x) (the_current_in_the_link state way x X) t).1
      = (boom_shakalaka state U way x).1 + t * (the_current_in_the_link state way x X).1 := rfl
  show the_turns_action (the_square4 (the_torus_with_one_link_moved U way x X t) way other x)
      + the_turns_action (the_square4 (the_torus_with_one_link_moved U way x X t) other way behind)
      + (boom_shakalaka state (the_torus_with_one_link_moved U way x X t) way x).1 = _
  rw [the_square_ahead_with_the_link_moved U way other x X t another_way the_step_leaves,
    the_square_behind_with_the_link_moved U way other x behind X t another_way one_step_back not_the_site,
    the_state_carried_back_varies_by_the_current, ahead, back, carried]
  simp only [the_action_at_the_link, what_multiplies_the_move, Int.mul_add]
  omega

def stands_still_in_the_link {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way other : Direction) (x behind : Site4 n) : Prop :=
  ∀ X : Turns, what_multiplies_the_move state U way other x behind X = 0

theorem where_it_stands_still_the_move_enters_only_squared {n : Nat} (state : Site4 n → Turns) (U : Torus4 n)
    (way other : Direction) (x behind : Site4 n) (X : Turns) (t : Int) (another_way : other ≠ way)
    (the_step_leaves : the_step other x ≠ x) (one_step_back : the_step other behind = x) (not_the_site : behind ≠ x)
    (still : stands_still_in_the_link state U way other x behind) :
    ∃ squared : Int, the_action_at_the_link state (the_torus_with_one_link_moved U way x X t) way other x behind
      = the_action_at_the_link state U way other x behind + t * t * squared := by
  refine ⟨the_turns_action (the_turns_holonomy X (U other (the_step way x)) (U way (the_step other x)) (U other x))
      + the_turns_action (the_turns_holonomy (U other behind) X (U other (the_step way behind)) (U way behind)), ?_⟩
  rw [the_action_at_the_link_with_the_link_moved state U way other x behind X t another_way the_step_leaves one_step_back
    not_the_site, still X, Int.mul_zero, Int.add_zero]

theorem the_vacuum_stands_still_in_every_link {n : Nat} (way other : Direction) (x behind : Site4 n) :
    stands_still_in_the_link (no_state (n := n)) the_whole_turn_on_every_link way other x behind := by
  intro X
  have ahead : the_square4 (the_whole_turn_on_every_link (n := n)) way other x = the_whole_turn 1 := rfl
  have back : the_square4 (the_whole_turn_on_every_link (n := n)) other way behind = the_whole_turn 1 := rfl
  simp only [what_multiplies_the_move, ahead, back, a_whole_turn_is_stationary, the_current_in_the_link, no_state,
    the_turns_product, the_turns_conjugate]
  simp

def the_state_with_one_site_moved {n : Nat} (state : Site4 n → Turns) (y : Site4 n) (Y : Turns) (t : Int) : Site4 n → Turns :=
  fun z => if z = y then the_varied_turns (state y) Y t else state z

theorem moved_at_the_near_end {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way : Direction) (x : Site4 n) (Y : Turns)
    (t : Int) (the_step_leaves : the_step way x ≠ x) :
    boom_shakalaka (the_state_with_one_site_moved state x Y t) U way x
      = the_varied_turns (boom_shakalaka state U way x)
          (the_turns_product (the_turns_conjugate Y) (the_turns_product (U way x) (state (the_step way x)))) t := by
  have near : the_state_with_one_site_moved state x Y t x = the_varied_turns (state x) Y t := if_pos rfl
  have far : the_state_with_one_site_moved state x Y t (the_step way x) = state (the_step way x) :=
    if_neg the_step_leaves
  simp only [boom_shakalaka, near, far, the_conjugate_is_linear, the_product_is_linear_on_the_left]

theorem the_state_against_itself_with_the_state_moved {n : Nat} (state : Site4 n → Turns) (x : Site4 n) (Y : Turns) (t : Int) :
    the_state_against_itself (the_state_with_one_site_moved state x Y t) x
      = the_varied_turns
          (the_varied_turns (the_turns_product (the_turns_conjugate (state x)) (state x))
            (the_turns_product (the_turns_conjugate (state x)) Y) t)
          (the_varied_turns (the_turns_product (the_turns_conjugate Y) (state x))
            (the_turns_product (the_turns_conjugate Y) Y) t) t := by
  have here : the_state_with_one_site_moved state x Y t x = the_varied_turns (state x) Y t := if_pos rfl
  show the_turns_product (the_turns_conjugate (the_state_with_one_site_moved state x Y t x))
      (the_state_with_one_site_moved state x Y t x) = _
  rw [here, the_conjugate_is_linear, the_product_is_linear_on_the_left, the_product_is_linear_on_the_right,
    the_product_is_linear_on_the_right]

def the_squares_at_the_link {n : Nat} (U : Torus4 n) (way : Direction) (x : Site4 n) : List (Direction × Site4 n) → Int
  | [] => 0
  | (other, behind) :: rest =>
      the_turns_action (the_square4 U way other x) + the_turns_action (the_square4 U other way behind)
        + the_squares_at_the_link U way x rest

def what_the_squares_hold_of_the_move {n : Nat} (U : Torus4 n) (way : Direction) (x : Site4 n) (X : Turns) :
    List (Direction × Site4 n) → Int
  | [] => 0
  | (other, behind) :: rest =>
      the_turns_action (the_turns_holonomy X (U other (the_step way x)) (U way (the_step other x)) (U other x))
        + the_turns_action (the_turns_holonomy (U other behind) X (U other (the_step way behind)) (U way behind))
        + what_the_squares_hold_of_the_move U way x X rest

def are_other_ways {n : Nat} (way : Direction) (x : Site4 n) (others : List (Direction × Site4 n)) : Prop :=
  ∀ pair ∈ others, pair.1 ≠ way ∧ the_step pair.1 x ≠ x ∧ the_step pair.1 pair.2 = x ∧ pair.2 ≠ x

theorem the_squares_at_the_link_with_the_link_moved {n : Nat} (U : Torus4 n) (way : Direction) (x : Site4 n) (X : Turns)
    (t : Int) : ∀ (others : List (Direction × Site4 n)), are_other_ways way x others →
    the_squares_at_the_link (the_torus_with_one_link_moved U way x X t) way x others
      = the_squares_at_the_link U way x others + t * what_multiplies_the_move_of_the_squares U way x X others
        + t * t * what_the_squares_hold_of_the_move U way x X others
  | [], _ => by simp [the_squares_at_the_link, what_multiplies_the_move_of_the_squares, what_the_squares_hold_of_the_move]
  | (other, behind) :: rest, they_are => by
    have this_one := they_are (other, behind) (List.mem_cons_self ..)
    have the_rest := the_squares_at_the_link_with_the_link_moved U way x X t rest
      (fun pair among => they_are pair (List.mem_cons_of_mem _ among))
    have ahead := the_turns_action_stops_at_second_order (the_square4 U way other x)
      (the_turns_holonomy X (U other (the_step way x)) (U way (the_step other x)) (U other x)) t
    have back := the_turns_action_stops_at_second_order (the_square4 U other way behind)
      (the_turns_holonomy (U other behind) X (U other (the_step way behind)) (U way behind)) t
    show the_turns_action (the_square4 (the_torus_with_one_link_moved U way x X t) way other x)
        + the_turns_action (the_square4 (the_torus_with_one_link_moved U way x X t) other way behind)
        + the_squares_at_the_link (the_torus_with_one_link_moved U way x X t) way x rest = _
    rw [the_square_ahead_with_the_link_moved U way other x X t this_one.1 this_one.2.1,
      the_square_behind_with_the_link_moved U way other x behind X t this_one.1 this_one.2.2.1 this_one.2.2.2,
      ahead, back, the_rest]
    simp only [the_squares_at_the_link, what_multiplies_the_move_of_the_squares, what_the_squares_hold_of_the_move,
      Int.mul_add]
    omega

theorem the_equation_in_a_link_over_the_other_ways {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way : Direction)
    (x : Site4 n) (X : Turns) (t : Int) (others : List (Direction × Site4 n)) (they_are : are_other_ways way x others)
    (still : ∀ X, what_multiplies_the_move_of_the_squares U way x X others + (the_current_in_the_link state way x X).1 = 0) :
    the_squares_at_the_link (the_torus_with_one_link_moved U way x X t) way x others
        + (boom_shakalaka state (the_torus_with_one_link_moved U way x X t) way x).1
      = the_squares_at_the_link U way x others + (boom_shakalaka state U way x).1
        + t * t * what_the_squares_hold_of_the_move U way x X others := by
  have carried : (the_varied_turns (boom_shakalaka state U way x) (the_current_in_the_link state way x X) t).1
      = (boom_shakalaka state U way x).1 + t * (the_current_in_the_link state way x X).1 := rfl
  have nothing := still X
  have by_the_move : t * (what_multiplies_the_move_of_the_squares U way x X others
      + (the_current_in_the_link state way x X).1) = 0 := by rw [nothing, Int.mul_zero]
  rw [the_squares_at_the_link_with_the_link_moved U way x X t others they_are,
    the_state_carried_back_varies_by_the_current, carried]
  rw [Int.mul_add] at by_the_move
  omega

def the_matter_at_the_site {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way : Direction) (x : Site4 n) : Int :=
  (boom_shakalaka state U way x).1 + (the_state_against_itself state x).1

theorem the_matter_at_the_site_with_the_state_moved {n : Nat} (state : Site4 n → Turns) (U : Torus4 n) (way : Direction)
    (x : Site4 n) (Y : Turns) (t : Int) (the_step_leaves : the_step way x ≠ x) :
    the_matter_at_the_site (the_state_with_one_site_moved state x Y t) U way x
      = the_matter_at_the_site state U way x + t * what_multiplies_the_move_of_the_state state U way x Y
        + t * t * (the_turns_product (the_turns_conjugate Y) Y).1 := by
  show (boom_shakalaka (the_state_with_one_site_moved state x Y t) U way x).1
      + (the_state_against_itself (the_state_with_one_site_moved state x Y t) x).1 = _
  rw [moved_at_the_near_end state U way x Y t the_step_leaves, the_state_against_itself_with_the_state_moved]
  simp only [the_matter_at_the_site, what_multiplies_the_move_of_the_state, the_varied_turns, boom_shakalaka,
    the_state_against_itself, Int.mul_add, Int.mul_assoc]
  omega

theorem no_state_stands_still_on_any_links {n : Nat} (U : Torus4 n) (way : Direction) (x : Site4 n) :
    the_state_stands_still_at_the_site (no_state (n := n)) U way x := by
  intro Y
  simp [what_multiplies_the_move_of_the_state, no_state, the_turns_product, the_turns_conjugate]

theorem the_vacuum_meets_the_equation_over_every_other_way {n : Nat} (way : Direction) (x : Site4 n) (X : Turns) :
    ∀ others : List (Direction × Site4 n),
      what_multiplies_the_move_of_the_squares (the_whole_turn_on_every_link (n := n)) way x X others
        + (the_current_in_the_link (no_state (n := n)) way x X).1 = 0
  | [] => by simp [what_multiplies_the_move_of_the_squares, the_current_in_the_link, no_state, the_turns_product,
      the_turns_conjugate]
  | (other, behind) :: rest => by
    have the_rest := the_vacuum_meets_the_equation_over_every_other_way way x X rest
    have ahead : the_square4 (the_whole_turn_on_every_link (n := n)) way other x = the_whole_turn 1 := rfl
    have back : the_square4 (the_whole_turn_on_every_link (n := n)) other way behind = the_whole_turn 1 := rfl
    simp only [what_multiplies_the_move_of_the_squares, ahead, back, a_whole_turn_is_stationary]
    omega

end light_and_matter_on_the_links

section the_error_of_the_element

--| THE ERROR OF THE ELEMENT.  The author's, 27 November 2026: nothing stops the fluid's equations and the electron's being
--| built up to the error bounds of the finite element method (declared).  The bound first, because the rest is stated up to
--| it.  What is checked, in whole numbers.  A quartic is written about the middle of a panel, the posts a step back and a
--| step on.  The element takes the two values and the two slopes and says what is at the middle.  On a cubic it is right.
--| On a quartic it is out by exactly the fourth coefficient by the step to the fourth, and by nothing else: not the
--| value, the slope, the second or the third.  Halve the panel and the miss is a sixteenth.  That is the bound, and it is
--| reached, so it cannot be made smaller.
def four_of (x : Int) : Int := x + x + x + x
def eight_of (x : Int) : Int := four_of x + four_of x

def a_quartic_about_the_middle (a b c d e t : Int) : Int := a + b * t + c * (t * t) + d * (t * t * t) + e * (t * t * t * t)
def the_slope_of_the_quartic (b c d e t : Int) : Int := b + (c + c) * t + (d + d + d) * (t * t) + four_of e * (t * t * t)

--| Eight of what the element says is at the middle: four of the two values, and twice the step by the one slope less the other.
def eight_of_what_the_element_says (a b c d e step : Int) : Int :=
  four_of (a_quartic_about_the_middle a b c d e (- step) + a_quartic_about_the_middle a b c d e step)
    + (step + step) * (the_slope_of_the_quartic b c d e (- step) - the_slope_of_the_quartic b c d e step)

theorem the_element_misses_a_quartic_by_its_fourth_term (a b c d e step : Int) :
    eight_of (a_quartic_about_the_middle a b c d e 0) - eight_of_what_the_element_says a b c d e step
      = eight_of (e * (step * step * step * step)) := by
  simp only [eight_of, four_of, eight_of_what_the_element_says, a_quartic_about_the_middle, the_slope_of_the_quartic,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_zero, Int.add_zero]
  ac_nf; omega

theorem the_element_is_exact_on_a_cubic (a b c d step : Int) :
    eight_of_what_the_element_says a b c d 0 step = eight_of (a_quartic_about_the_middle a b c d 0 0) := by
  have the_miss := the_element_misses_a_quartic_by_its_fourth_term a b c d 0 step
  simp only [Int.zero_mul, eight_of, four_of, Int.add_zero] at the_miss ⊢
  all_goals omega

theorem halve_the_panel_and_the_miss_is_a_sixteenth (e step : Int) :
    eight_of (e * ((step + step) * (step + step) * (step + step) * (step + step)))
      = eight_of (eight_of (e * (step * step * step * step))) + eight_of (eight_of (e * (step * step * step * step))) := by
  simp only [eight_of, four_of, Int.mul_add, Int.add_mul]; ac_nf

end the_error_of_the_element

section the_fluid_up_to_its_remainder

--| THE FLUID, UP TO ITS REMAINDER.  One component of the momentum balance at a place: the rate, the velocity by its own
--| slope, the viscosity by the second, the slope of the pressure, and the force.  The velocity and the pressure are cubics
--| about the place.  On the mesh nothing is differentiated: the step on less the step back stands for the slope, and the
--| second difference for the second.  What is checked: the balance on the mesh is twice the step squared by the balance
--| at the place, and twice the step to the fourth by the velocity by its third and the pressure's third, exactly.  So the
--| mesh has the equation with a remainder two orders of the step down, and the remainder is written out.  Beside it, for
--| two components on a mesh of two ways: a flow dealt from a stream neither gathers nor spreads, and the pressure drops
--| out of the turning.  This is the balance and its error, and the two facts the pressure rests on.  It is not the system
--| solved, there is no sum round the torus here, and Card 3's projection and lift are not stated.
def a_cubic_about_the_place (a b c d t : Int) : Int := a + b * t + c * (t * t) + d * (t * t * t)

theorem the_step_on_less_the_step_back_of_a_cubic (a b c d step : Int) :
    a_cubic_about_the_place a b c d step - a_cubic_about_the_place a b c d (- step) = (b + b) * step + (d + d) * (step * step * step) := by
  simp only [a_cubic_about_the_place, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_nf; omega

theorem the_second_difference_of_a_cubic (a b c d step : Int) :
    a_cubic_about_the_place a b c d step - (a_cubic_about_the_place a b c d 0 + a_cubic_about_the_place a b c d 0)
        + a_cubic_about_the_place a b c d (- step) = (c + c) * (step * step) := by
  simp only [a_cubic_about_the_place, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_zero, Int.add_zero]
  ac_nf; omega

def the_balance_at_the_place (rate viscosity force velocity its_slope half_its_second the_pressures_slope : Int) : Int :=
  rate + velocity * its_slope - viscosity * (half_its_second + half_its_second) + the_pressures_slope - force

def the_balance_on_the_mesh (rate viscosity force a b c d pa pb pc pd step : Int) : Int :=
  (step * step + step * step) * rate
    + a * (step * (a_cubic_about_the_place a b c d step - a_cubic_about_the_place a b c d (- step)))
    - (viscosity + viscosity) * (a_cubic_about_the_place a b c d step - (a_cubic_about_the_place a b c d 0 + a_cubic_about_the_place a b c d 0)
        + a_cubic_about_the_place a b c d (- step))
    + step * (a_cubic_about_the_place pa pb pc pd step - a_cubic_about_the_place pa pb pc pd (- step))
    - (step * step + step * step) * force

theorem the_balance_on_the_mesh_is_the_balance_and_a_remainder (rate viscosity force a b c d pa pb pc pd step : Int) :
    the_balance_on_the_mesh rate viscosity force a b c d pa pb pc pd step
      = (step * step + step * step) * the_balance_at_the_place rate viscosity force a b c pb
        + (step * step * step * step + step * step * step * step) * (a * d + pd) := by
  rw [the_balance_on_the_mesh, the_step_on_less_the_step_back_of_a_cubic, the_second_difference_of_a_cubic,
    the_step_on_less_the_step_back_of_a_cubic, the_balance_at_the_place]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub]; ac_nf; omega

--| TWO COMPONENTS, TWO WAYS.
def the_difference_this_way (field : Nat → Nat → Int) : Nat → Nat → Int := fun here there => field (here + 1) there - field here there
def the_difference_that_way (field : Nat → Nat → Int) : Nat → Nat → Int := fun here there => field here (there + 1) - field here there

theorem a_flow_dealt_from_a_stream_neither_gathers_nor_spreads (stream : Nat → Nat → Int) (here there : Nat) :
    the_difference_this_way (the_difference_that_way stream) here there
      + the_difference_that_way (fun here there => - the_difference_this_way stream here there) here there = 0 := by
  simp only [the_difference_this_way, the_difference_that_way]; omega

theorem the_pressure_drops_out_of_the_turning (pressure : Nat → Nat → Int) (here there : Nat) :
    the_difference_this_way (the_difference_that_way pressure) here there
      - the_difference_that_way (the_difference_this_way pressure) here there = 0 := by
  simp only [the_difference_this_way, the_difference_that_way]; omega

end the_fluid_up_to_its_remainder

section the_fluid_round_the_mesh

--| THE FLUID, ROUND THE MESH.  A mesh of two ways that comes round both ways, and two components of a flow on it, the one
--| standing a half step on this way and the other a half step on that way, the pressure between them.  Summed round the
--| mesh.  What is checked.  The work of the pressure on the flow is the pressure by what the flow gathers, owed: so on a
--| flow that neither gathers nor spreads the pressure does no work, whatever the pressure is.  On a row that comes
--| round, the viscosity only takes away: the velocity by its second difference, summed, is the first difference squared,
--| summed, owed, and that is never past nothing.  And on a row the velocity carrying itself keeps the energy: the
--| carrying term, written the way that goes both ways, sums to nothing.  Nothing is differentiated and no limit is taken.
--| The carrying term is checked for one component on a row, which is Burgers' and not the fabric; the two components'
--| carrying of each other is not here, and nothing is solved.
def summed_round (this_many that_many : Nat) (field : Nat → Nat → Int) : Int :=
  summed_along this_many fun here => summed_along that_many fun there => field here there

def comes_round_both_ways (this_many that_many : Nat) (field : Nat → Nat → Int) : Prop :=
  (∀ here there, field (here + this_many) there = field here there) ∧ (∀ here there, field here (there + that_many) = field here there)

theorem readings_alike_sum_alike (steps : Nat) (this that : Nat → Int) (alike : ∀ place, this place = that place) :
    summed_along steps this = summed_along steps that := by
  rw [show this = that from funext alike]

theorem nothing_summed_is_nothing (steps : Nat) : summed_along steps (fun _ => 0) = 0 := by
  induction steps with
  | zero => rfl
  | succ steps so_far => simp only [summed_along, so_far]; rfl

theorem a_reading_owed_summed_is_the_sum_owed (steps : Nat) (reading : Nat → Int) :
    summed_along steps (fun place => - reading place) = - summed_along steps reading := by
  induction steps with
  | zero => rfl
  | succ steps so_far => simp only [summed_along, so_far]; omega

theorem summed_this_way_first_or_that_way_first (this_many that_many : Nat) (field : Nat → Nat → Int) :
    summed_round this_many that_many field
      = summed_along that_many fun there => summed_along this_many fun here => field here there := by
  induction this_many with
  | zero => show (0 : Int) = summed_along that_many (fun _ => 0); rw [nothing_summed_is_nothing]
  | succ this_many so_far =>
    show summed_round this_many that_many field + summed_along that_many (fun there => field this_many there)
      = summed_along that_many (fun there => summed_along this_many (fun here => field here there) + field this_many there)
    rw [so_far, two_readings_summed_are_the_two_sums]

theorem fields_alike_sum_alike (this_many that_many : Nat) (this that : Nat → Nat → Int)
    (alike : ∀ here there, this here there = that here there) : summed_round this_many that_many this = summed_round this_many that_many that := by
  rw [show this = that from funext fun here => funext fun there => alike here there]

theorem two_fields_summed_are_the_two_sums (this_many that_many : Nat) (this that : Nat → Nat → Int) :
    summed_round this_many that_many (fun here there => this here there + that here there)
      = summed_round this_many that_many this + summed_round this_many that_many that := by
  show summed_along this_many (fun here => summed_along that_many fun there => this here there + that here there) = _
  rw [readings_alike_sum_alike this_many _ _ fun here => two_readings_summed_are_the_two_sums that_many (this here) (that here)]
  exact two_readings_summed_are_the_two_sums this_many _ _

theorem a_field_owed_summed_is_the_sum_owed (this_many that_many : Nat) (field : Nat → Nat → Int) :
    summed_round this_many that_many (fun here there => - field here there) = - summed_round this_many that_many field := by
  show summed_along this_many (fun here => summed_along that_many fun there => - field here there) = _
  rw [readings_alike_sum_alike this_many _ _ fun here => a_reading_owed_summed_is_the_sum_owed that_many (field here)]
  exact a_reading_owed_summed_is_the_sum_owed this_many _

--| BY PARTS, THAT WAY AND THIS WAY.
theorem by_parts_that_way (this_many that_many : Nat) (flow pressure : Nat → Nat → Int)
    (flow_round : comes_round_both_ways this_many that_many flow) (pressure_round : comes_round_both_ways this_many that_many pressure) :
    summed_round this_many that_many (fun here there => flow here (there + 1) * (pressure here (there + 1) - pressure here there))
      = - summed_round this_many that_many (fun here there => pressure here there * (flow here (there + 1) - flow here there)) := by
  rw [← a_field_owed_summed_is_the_sum_owed]
  show summed_along this_many _ = summed_along this_many _
  refine readings_alike_sum_alike this_many _ _ fun here => ?_
  rw [a_reading_owed_summed_is_the_sum_owed]
  exact summation_by_parts_around_a_closed_walk that_many (fun there => flow here there) (fun there => pressure here there)
    (by have h := flow_round.2 here 0; rwa [Nat.zero_add] at h) (by have h := pressure_round.2 here 0; rwa [Nat.zero_add] at h)

theorem by_parts_this_way (this_many that_many : Nat) (flow pressure : Nat → Nat → Int)
    (flow_round : comes_round_both_ways this_many that_many flow) (pressure_round : comes_round_both_ways this_many that_many pressure) :
    summed_round this_many that_many (fun here there => flow (here + 1) there * (pressure (here + 1) there - pressure here there))
      = - summed_round this_many that_many (fun here there => pressure here there * (flow (here + 1) there - flow here there)) := by
  rw [← a_field_owed_summed_is_the_sum_owed, summed_this_way_first_or_that_way_first, summed_this_way_first_or_that_way_first]
  refine readings_alike_sum_alike that_many _ _ fun there => ?_
  rw [a_reading_owed_summed_is_the_sum_owed]
  exact summation_by_parts_around_a_closed_walk this_many (fun here => flow here there) (fun here => pressure here there)
    (by have h := flow_round.1 0 there; rwa [Nat.zero_add] at h) (by have h := pressure_round.1 0 there; rwa [Nat.zero_add] at h)

--| THE WORK OF THE PRESSURE.
def what_the_flow_gathers (this_way that_way : Nat → Nat → Int) : Nat → Nat → Int :=
  fun here there => (this_way (here + 1) there - this_way here there) + (that_way here (there + 1) - that_way here there)

theorem the_work_of_the_pressure_is_the_pressure_by_what_the_flow_gathers_owed (this_many that_many : Nat)
    (this_way that_way pressure : Nat → Nat → Int)
    (this_round : comes_round_both_ways this_many that_many this_way) (that_round : comes_round_both_ways this_many that_many that_way)
    (pressure_round : comes_round_both_ways this_many that_many pressure) :
    summed_round this_many that_many (fun here there =>
        this_way (here + 1) there * (pressure (here + 1) there - pressure here there)
          + that_way here (there + 1) * (pressure here (there + 1) - pressure here there))
      = - summed_round this_many that_many (fun here there => pressure here there * what_the_flow_gathers this_way that_way here there) := by
  rw [two_fields_summed_are_the_two_sums, by_parts_this_way this_many that_many this_way pressure this_round pressure_round,
    by_parts_that_way this_many that_many that_way pressure that_round pressure_round,
    fields_alike_sum_alike this_many that_many (fun here there => pressure here there * what_the_flow_gathers this_way that_way here there)
      (fun here there => pressure here there * (this_way (here + 1) there - this_way here there)
        + pressure here there * (that_way here (there + 1) - that_way here there))
      (fun here there => Int.mul_add _ _ _),
    two_fields_summed_are_the_two_sums]
  omega

theorem on_a_flow_that_neither_gathers_nor_spreads_the_pressure_does_no_work (this_many that_many : Nat)
    (this_way that_way pressure : Nat → Nat → Int)
    (this_round : comes_round_both_ways this_many that_many this_way) (that_round : comes_round_both_ways this_many that_many that_way)
    (pressure_round : comes_round_both_ways this_many that_many pressure)
    (neither_gathers_nor_spreads : ∀ here there, what_the_flow_gathers this_way that_way here there = 0) :
    summed_round this_many that_many (fun here there =>
        this_way (here + 1) there * (pressure (here + 1) there - pressure here there)
          + that_way here (there + 1) * (pressure here (there + 1) - pressure here there)) = 0 := by
  rw [the_work_of_the_pressure_is_the_pressure_by_what_the_flow_gathers_owed this_many that_many this_way that_way pressure
      this_round that_round pressure_round,
    fields_alike_sum_alike this_many that_many _ (fun _ _ => 0) (fun here there => by rw [neither_gathers_nor_spreads, Int.mul_zero])]
  show - summed_along this_many (fun _ => summed_along that_many fun _ => 0) = 0
  rw [readings_alike_sum_alike this_many _ (fun _ => 0) fun _ => nothing_summed_is_nothing that_many, nothing_summed_is_nothing]; rfl

--| THE VISCOSITY ONLY TAKES AWAY.
theorem a_sum_of_squares_is_never_under_nothing (steps : Nat) (reading : Nat → Int) :
    0 ≤ summed_along steps (fun place => reading place * reading place) := by
  induction steps with
  | zero => exact Int.le_refl 0
  | succ steps so_far => have this_one := a_square_is_never_under_nothing (reading steps); simp only [summed_along]; omega

theorem on_a_row_the_viscosity_takes_the_first_difference_squared (steps : Nat) (velocity : Nat → Int) (round : comes_round steps velocity) :
    summed_along steps (fun place => velocity (place + 1) * (the_difference_along velocity (place + 1) - the_difference_along velocity place))
      = - summed_along steps (fun place => the_difference_along velocity place * the_difference_along velocity place) :=
  summation_by_parts_around_a_closed_walk steps velocity (the_difference_along velocity)
    (what_comes_round_closes steps velocity round)
    (what_comes_round_closes steps _ (the_difference_comes_round steps velocity round))

theorem on_a_row_the_viscosity_only_takes_away (steps : Nat) (velocity : Nat → Int) (round : comes_round steps velocity) :
    summed_along steps (fun place => velocity (place + 1) * (the_difference_along velocity (place + 1) - the_difference_along velocity place)) ≤ 0 := by
  rw [on_a_row_the_viscosity_takes_the_first_difference_squared steps velocity round]
  have never_under := a_sum_of_squares_is_never_under_nothing steps (the_difference_along velocity)
  omega

--| THE VELOCITY CARRYING ITSELF KEEPS THE ENERGY.  The carrying term the way that goes both ways: the square a step on less
--| the square a step back, and the velocity by itself a step on less itself a step back.
def what_is_carried (velocity : Nat → Int) (place : Nat) : Int :=
  velocity place * (velocity (place + 1) * velocity (place + 1)) + velocity place * velocity place * velocity (place + 1)

theorem on_a_row_the_velocity_carrying_itself_keeps_the_energy (steps : Nat) (velocity : Nat → Int) (round : comes_round steps velocity) :
    summed_along steps (fun place =>
        velocity (place + 1) * ((velocity (place + 1 + 1) * velocity (place + 1 + 1) - velocity place * velocity place)
          + velocity (place + 1) * (velocity (place + 1 + 1) - velocity place))) = 0 := by
  have it_is_a_difference : (fun place =>
        velocity (place + 1) * ((velocity (place + 1 + 1) * velocity (place + 1 + 1) - velocity place * velocity place)
          + velocity (place + 1) * (velocity (place + 1 + 1) - velocity place)))
      = fun place => what_is_carried velocity (place + 1) - what_is_carried velocity place := by
    funext place
    simp only [what_is_carried, Int.mul_add, Int.mul_sub]; ac_nf; omega
  rw [it_is_a_difference]
  refine around_a_closed_walk_a_difference_sums_to_nothing steps (what_is_carried velocity) ?_
  have here := round 0
  have next := round 1
  rw [Nat.zero_add] at here
  rw [Nat.add_comm 1 steps] at next
  simp only [what_is_carried, here, next, Nat.zero_add]

end the_fluid_round_the_mesh

section a_naked_point_charge_and_the_step_to_nothing

--| A NAKED POINT CHARGE, AND THE STEP TO NOTHING.  The author's, 27 November 2026: the electron's equation should be exact
--| for a naked point charge, and the fluid's should tend to nothing as the step does (declared).  What is checked.  On
--| Episode 12's line of levels, where the potential's second difference is the density at every level: one charge at one
--| level and nothing elsewhere.  Its field is a step, nothing up to the charge and the charge after.  Its potential is a
--| ramp, nothing up to the level after the charge and then the charge by the levels past it.  The second difference of
--| that ramp is the charge at its level and nothing at every other, with nothing left over at any step: the mesh has the
--| answer and not an approximation to it.  And what leaves any stretch of levels is the charge if the stretch holds it
--| and nothing if not.  Say with it: this is a line.  The equation is met exactly for every density on a line, so the
--| point charge is not special in that; what is its own is that its field and potential are written in closed form.  In
--| three ways a charge's potential on a mesh is not one over the distance, and that is not here.
--| For the fluid: the remainder is the step squared by a number that does not depend on the step, beside the balance.
--| Double the step and the remainder is sixteen times and what stands by the balance four times; so each halving takes the
--| remainder to a quarter beside the balance, and for any tolerance and any bound some number of halvings passes it.
def a_naked_point_charge (charge : Int) (its_level : Nat) : Nat → Int := fun level => if level = its_level then charge else 0

theorem the_field_of_a_naked_point_charge_is_a_step (charge : Int) (its_level level : Nat) :
    readers_interpretation_of_the_experience.the_field_of (a_naked_point_charge charge its_level) level
      = if its_level < level then charge else 0 := by
  induction level with
  | zero => rw [if_neg (Nat.not_lt_zero _)]; rfl
  | succ level so_far =>
    show readers_interpretation_of_the_experience.the_field_of (a_naked_point_charge charge its_level) level
        + a_naked_point_charge charge its_level level = _
    rw [so_far, a_naked_point_charge]
    by_cases past : its_level < level
    · rw [if_pos past, if_pos (Nat.lt_succ_of_lt past), if_neg (Nat.ne_of_gt past)]; omega
    · by_cases here : level = its_level
      · rw [if_neg past, if_pos here, if_pos (by omega)]; omega
      · rw [if_neg past, if_neg here, if_neg (by omega)]; omega

theorem the_potential_of_a_naked_point_charge_is_a_ramp (charge : Int) (its_level level : Nat) :
    readers_interpretation_of_the_experience.the_potential_of (a_naked_point_charge charge its_level) level
      = if its_level < level then charge * ((level : Int) - (its_level : Int) - 1) else 0 := by
  induction level with
  | zero => rw [if_neg (Nat.not_lt_zero _)]; rfl
  | succ level so_far =>
    show readers_interpretation_of_the_experience.the_potential_of (a_naked_point_charge charge its_level) level
        + readers_interpretation_of_the_experience.the_field_of (a_naked_point_charge charge its_level) level = _
    rw [so_far, the_field_of_a_naked_point_charge_is_a_step]
    by_cases past : its_level < level
    · rw [if_pos past, if_pos past, if_pos (Nat.lt_succ_of_lt past),
        show ((level + 1 : Nat) : Int) - (its_level : Int) - 1 = ((level : Int) - (its_level : Int) - 1) + 1 by omega,
        Int.mul_add, Int.mul_one]
    · by_cases here : level = its_level
      · rw [if_neg past, if_neg past, if_pos (by omega),
          show ((level + 1 : Nat) : Int) - (its_level : Int) - 1 = 0 by omega, Int.mul_zero]; rfl
      · rw [if_neg past, if_neg past, if_neg (by omega)]; rfl

theorem the_equation_is_met_exactly_by_a_naked_point_charge (charge : Int) (its_level level : Nat) :
    readers_interpretation_of_the_experience.the_potential_of (a_naked_point_charge charge its_level) (level + 2)
        - 2 * readers_interpretation_of_the_experience.the_potential_of (a_naked_point_charge charge its_level) (level + 1)
        + readers_interpretation_of_the_experience.the_potential_of (a_naked_point_charge charge its_level) level
      = if level = its_level then charge else 0 :=
  readers_interpretation_of_the_experience.the_second_difference_of_the_potential_is_the_density _ level

theorem what_leaves_a_stretch_is_the_charge_it_holds (charge : Int) (its_level from_here to_there : Nat) (in_order : from_here ≤ to_there) :
    readers_interpretation_of_the_experience.the_field_of (a_naked_point_charge charge its_level) to_there
        - readers_interpretation_of_the_experience.the_field_of (a_naked_point_charge charge its_level) from_here
      = if from_here ≤ its_level ∧ its_level < to_there then charge else 0 := by
  rw [the_field_of_a_naked_point_charge_is_a_step, the_field_of_a_naked_point_charge_is_a_step]
  by_cases before : its_level < from_here
  · rw [if_pos before, if_pos (by omega), if_neg (by omega)]; omega
  · by_cases inside : its_level < to_there
    · rw [if_neg before, if_pos inside, if_pos ⟨by omega, inside⟩]; omega
    · rw [if_neg before, if_neg inside, if_neg (fun both => inside both.2)]; omega

--| THE FLUID'S REMAINDER, BESIDE THE BALANCE.
theorem the_remainder_is_the_step_squared_beside_the_balance (rate viscosity force a b c d pa pb pc pd step : Int) :
    the_balance_on_the_mesh rate viscosity force a b c d pa pb pc pd step
      = (step * step + step * step) * (the_balance_at_the_place rate viscosity force a b c pb + step * step * (a * d + pd)) := by
  rw [the_balance_on_the_mesh_is_the_balance_and_a_remainder]
  simp only [Int.mul_add, Int.add_mul]; ac_nf

theorem double_the_step_and_the_remainder_is_sixteen_times_beside_four (remainder step : Int) :
    (step + step) * (step + step) * ((step + step) * (step + step)) * remainder = eight_of (step * step * (step * step) * remainder) + eight_of (step * step * (step * step) * remainder)
      ∧ (step + step) * (step + step) = four_of (step * step) := by
  constructor <;> simp only [eight_of, four_of, Int.mul_add, Int.add_mul] <;> ac_nf

theorem some_number_of_halvings_passes_any_tolerance (tolerance bound : Nat) : ∃ halvings, tolerance * bound < 4 ^ halvings := by
  refine ⟨tolerance * bound, ?_⟩
  generalize tolerance * bound = needed
  induction needed with
  | zero => exact Nat.one_pos
  | succ needed so_far => rw [Nat.pow_succ]; omega

end a_naked_point_charge_and_the_step_to_nothing

section what_no_reader_returns
--| WHAT NO READER RETURNS.  The reader's limits, as they stood in Episode 13 until it was cut to what it uses.  Cases, some
--| admissible; what is kept of a case, the evidence; what is to be got back, the identification.  Where two admissible
--| cases keep the same thing and are identified apart, no reader returns the identification: no axiom, and nothing about
--| computing.  Then the instances: the knower's decision from what the device keeps; the name of the first rung; a finite
--| record of a model, and its value and velocity; the native computation from the device's; one across from two out of the
--| middle; the phase from the norm; what was carried from the step.  The form is GPT's; that the evidence named in each
--| instance is all a reader may read is not shown.
open readers_experience the_table an_interpretation readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_representation
universe cases evidences identifications
set_option autoImplicit false

theorem a_place_is_not_past_them_all : ∀ (places : List Nat) (place : Nat), place ∈ places → place ≤ places.foldr Nat.add 0
  | [],        _,     looked => nomatch looked
  | _ :: rest, place, looked => by
    cases looked with
    | head => exact Nat.le_add_right _ _
    | tail _ further => exact Nat.le_trans (a_place_is_not_past_them_all rest place further) (Nat.le_add_left _ _)

theorem a_finite_record_does_not_tell {what_is_read : Type} (otherwise : what_is_read → what_is_read)
    (apart : ∀ reading, otherwise reading ≠ reading) (places : List Nat) (the_model : Nat → what_is_read) :
    ∃ another_model : Nat → what_is_read,
      (∀ place, place ∈ places → another_model place = the_model place) ∧ another_model ≠ the_model := by
  refine ⟨fun place => if place = places.foldr Nat.add 0 + 1 then otherwise (the_model place) else the_model place, ?_, ?_⟩
  · intro place looked
    have not_past : place ≠ places.foldr Nat.add 0 + 1 :=
      fun past => Nat.not_succ_le_self _ (past ▸ a_place_is_not_past_them_all places place looked)
    exact if_neg not_past
  · intro same
    have there : (if places.foldr Nat.add 0 + 1 = places.foldr Nat.add 0 + 1
        then otherwise (the_model (places.foldr Nat.add 0 + 1)) else the_model (places.foldr Nat.add 0 + 1))
          = the_model (places.foldr Nat.add 0 + 1) := congrFun same _
    rw [if_pos rfl] at there
    exact apart _ there

theorem the_value_and_the_velocity_do_not_tell (places : List Nat) (the_model : Nat → Nat × Nat) :
    ∃ another_model : Nat → Nat × Nat,
      (∀ place, place ∈ places → another_model place = the_model place) ∧ another_model ≠ the_model :=
  a_finite_record_does_not_tell (fun reading => (reading.1 + 1, reading.2))
    (fun reading same => Nat.succ_ne_self reading.1 (congrArg Prod.fst same)) places the_model

theorem the_solver_finds_a_witness_either_way :
    satSearch the_knowers_triple an_odd_number_are_true 3 = true ∧ satSearch the_knowers_triple an_even_number_are_true 3 = true := by
  decide

theorem the_number_clicks : the_click a_number_is_distinguished = true := by decide

theorem asked_only_whether_it_is_true_the_number_is_the_truth : a_number_is_distinguished = FACT.Truth :=
  two_facts_that_are_true_are_one_fact _ _
    (@of_decide_eq_true a_number_is_distinguished.truth a_number_is_distinguished.click the_number_clicks)
    (@of_decide_eq_true FACT.Truth.truth FACT.Truth.click rfl)

theorem the_knowers_bit_is_not_fixed_by_what_is_read :
    (satSearch the_knowers_triple an_odd_number_are_true 3 = true
        ∧ satSearch the_knowers_triple an_even_number_are_true 3 = true)
      ∧ (∀ you_do : FACT,
          (the_absurd_product (you_re_a_daisy_if_you_do you_do) (you_re_a_daisy_if_you_do you_do)).1
              - 11664 * (you_re_a_daisy_if_you_do you_do).1 + 24564384 = 0
            ∧ (the_absurd_product (you_re_a_daisy_if_you_do you_do) (you_re_a_daisy_if_you_do you_do)).2
              - 11664 * (you_re_a_daisy_if_you_do you_do).2 = 0)
      ∧ you_re_a_daisy_if_you_do (bitFACT true) ≠ you_re_a_daisy_if_you_do (bitFACT false) :=
  ⟨the_solver_finds_a_witness_either_way,
   fun you_do => ⟨(card_2_or_card_3 you_do).1, (card_2_or_card_3 you_do).2.1⟩,
   by decide⟩

theorem the_record_and_the_tally_do_not_fix_it (places : List Nat) (the_model : Nat → Nat × Nat) :
    (∃ another_model : Nat → Nat × Nat,
        (∀ place, place ∈ places → another_model place = the_model place) ∧ another_model ≠ the_model)
      ∧ (∀ (reader : Nat → Bool) (carriers : TwoCarriers),
          reader (the_tally carriers.swap) = reader (the_tally carriers)) :=
  ⟨the_value_and_the_velocity_do_not_tell places the_model,
   fun reader carriers => no_reader_of_the_tally_sees_which_carrier reader carriers⟩

def recovers {Case : Sort cases} {Evidence : Sort evidences} {Identification : Sort identifications}
    (admissible : Case → Prop) (what_is_kept : Case → Evidence) (identify : Case → Identification)
    (reader : Evidence → Identification) : Prop :=
  ∀ case, admissible case → reader (what_is_kept case) = identify case
def can_be_recovered {Case : Sort cases} {Evidence : Sort evidences} {Identification : Sort identifications}
    (admissible : Case → Prop) (what_is_kept : Case → Evidence) (identify : Case → Identification) : Prop :=
  ∃ reader, recovers admissible what_is_kept identify reader

theorem the_same_kept_and_two_identifications_cannot_be_recovered
    {Case : Sort cases} {Evidence : Sort evidences} {Identification : Sort identifications}
    (admissible : Case → Prop) (what_is_kept : Case → Evidence) (identify : Case → Identification)
    (this that : Case) (this_is_admissible : admissible this) (that_is_admissible : admissible that)
    (the_same_is_kept : what_is_kept this = what_is_kept that) (identified_apart : identify this ≠ identify that) :
    ¬ can_be_recovered admissible what_is_kept identify := by
  intro ⟨reader, it_recovers⟩
  have here := it_recovers this this_is_admissible
  have there := it_recovers that that_is_admissible
  rw [the_same_is_kept] at here
  exact identified_apart (here.symm.trans there)

theorem the_knowers_decision_cannot_be_recovered :
    ¬ can_be_recovered (fun _ : Bool => True) what_is_kept_of_a_decision (fun decision => decision) :=
  the_same_kept_and_two_identifications_cannot_be_recovered _ _ _ true false trivial trivial
    the_same_is_kept_of_both_decisions (by decide)

theorem the_two_decisions_return_two_roots :
    you_re_a_daisy_if_you_do (bitFACT true) ≠ you_re_a_daisy_if_you_do (bitFACT false) := by decide

def the_fact_a_name_names (the_old_rung : Bool) : FACT :=
  if the_old_rung then FACT.Truth else a_number_is_distinguished

theorem the_name_of_the_first_rung_cannot_be_recovered :
    ¬ can_be_recovered (fun _ : Bool => True) the_fact_a_name_names (fun the_old_rung => the_old_rung) :=
  the_same_kept_and_two_identifications_cannot_be_recovered _ _ _ true false trivial trivial
    (show FACT.Truth = a_number_is_distinguished from asked_only_whether_it_is_true_the_number_is_the_truth.symm)
    (by decide)

def what_is_counted (one_half other_half : Area) (from_the_source : Bool) : Nat :=
  if from_the_source then compute_the_length_of (one_half + other_half) else compute_the_length_of one_half + compute_the_length_of other_half

theorem the_same_is_counted_either_way (one_half other_half : Area) :
    what_is_counted one_half other_half true = what_is_counted one_half other_half false :=
  the_trick_to_addition one_half other_half

theorem which_it_was_cannot_be_recovered_from_the_count (one_half other_half : Area) :
    ¬ can_be_recovered (fun _ : Bool => True) (what_is_counted one_half other_half) (fun from_the_source => from_the_source) :=
  the_same_kept_and_two_identifications_cannot_be_recovered _ _ _ true false trivial trivial
    (the_same_is_counted_either_way one_half other_half) (by decide)

def is_a_one : Number → Bool
  | .zero _  => false
  | .one _ _ => true

theorem the_phase_cannot_be_recovered_from_the_norm :
    ¬ can_be_recovered (fun _ : Int × Int => True) the_gaussian_norm id :=
  the_same_kept_and_two_identifications_cannot_be_recovered _ _ _ (0, 1) (0, -1) trivial trivial (by decide) (by decide)

def what_was_carried : Number → Bool
  | .zero _ => false
  | .one _ carried => is_a_one carried

theorem what_was_carried_cannot_be_recovered_after_the_card_betweens_step :
    ¬ can_be_recovered (fun _ : Number => True) the_representation.the_card_between.interact_with_the_universe what_was_carried :=
  the_same_kept_and_two_identifications_cannot_be_recovered _ _ _
    (.one FACT.Truth (.zero FACT.Truth)) (.one FACT.Truth (.one FACT.Truth (.zero FACT.Truth))) trivial trivial rfl (by decide)

theorem no_reader_tells_the_native_from_the_device {α : Sort _} (reader : Int → α) (env : Nat → an_interpretation) (f : Formula) :
    reader (pick_some_meaning (f.onTheDevice env)) = reader (f.native (fun i => pick_some_meaning (env i))) := by
  rw [the_device_computes_what_lean_computes]

--| THE VECTOR AND THE OPERATOR, AND WHICH CARD.  The author's, 28 November 2026: the sum of the roots looks like a Hilbert
--| vector and their product like a Hilbert operator; the root and its opposite is the choice the knower makes, card 2 or
--| card 3 (declared).  What is checked.  A pair laid face down is the pair with its part by the root owed.  The root for the
--| knower's fact face down is the root laid face down.  The root beside its opposite is the vector, with nothing by the
--| root; the root by its opposite is the operator, with nothing by the root: neither belongs to one card.  So no reader of
--| the vector and the operator returns which card.  That much could not have failed.  Then the one that could: a formula of
--| places, whole numbers, beside, less and each for each, read in the pairs with the absurd product, on cards laid face
--| down is the formula laid face down.  So at the root and at its opposite every formula has one whole part and opposite
--| parts by the root, and a formula that answers in whole numbers answers alike for both cards.  Both names are whole
--| numbers on two coins; no space is made here.
theorem a_card_by_itself_face_down_is_its_interval (a_card : Int × Int) :
    the_absurd_product a_card (laid_face_down a_card) = (the_interval a_card, 0) := by
  simp only [the_absurd_product, the_interval, laid_face_down, Int.mul_neg, Int.mul_comm a_card.2 a_card.1, Prod.mk.injEq]
  constructor <;> omega

theorem the_root_for_the_fact_face_down_is_the_root_laid_face_down (the_knowers_bit : FACT) :
    you_re_a_daisy_if_you_do (face_down the_knowers_bit) = laid_face_down (you_re_a_daisy_if_you_do the_knowers_bit) := by
  obtain ⟨t, c⟩ := the_knowers_bit
  cases c
  · show (pick_the_middle_card * pick_the_bent_card, pick_the_middle_card) = (pick_the_middle_card * pick_the_bent_card, - - pick_the_middle_card)
    rw [Int.neg_neg]
  · rfl

theorem the_root_beside_its_opposite_looks_like_a_hilbert_vector (the_knowers_bit : FACT) :
    (you_re_a_daisy_if_you_do the_knowers_bit).1 + (you_re_a_daisy_if_you_do (face_down the_knowers_bit)).1 = this_looks_like_a_hilbert_vector
      ∧ (you_re_a_daisy_if_you_do the_knowers_bit).2 + (you_re_a_daisy_if_you_do (face_down the_knowers_bit)).2 = 0 := by
  rw [the_root_for_the_fact_face_down_is_the_root_laid_face_down, the_sum_is_twice_the_whole_part the_knowers_bit]
  refine ⟨rfl, ?_⟩
  show (you_re_a_daisy_if_you_do the_knowers_bit).2 + - (you_re_a_daisy_if_you_do the_knowers_bit).2 = 0
  omega

theorem the_root_by_its_opposite_looks_like_a_hilbert_operator (the_knowers_bit : FACT) :
    the_absurd_product (you_re_a_daisy_if_you_do the_knowers_bit) (you_re_a_daisy_if_you_do (face_down the_knowers_bit))
      = (this_looks_like_a_hilbert_operator, 0) := by
  rw [the_root_for_the_fact_face_down_is_the_root_laid_face_down, a_card_by_itself_face_down_is_its_interval,
    the_product_is_the_interval the_knowers_bit]

--| WHICH CARD, FROM THE VECTOR AND THE OPERATOR.  What is kept of a decision: the root's whole part twice, and its interval.
def what_the_vector_and_the_operator_keep (card_2_and_not_card_3 : Bool) : Int × Int :=
  ((you_re_a_daisy_if_you_do (bitFACT card_2_and_not_card_3)).1 + (you_re_a_daisy_if_you_do (bitFACT card_2_and_not_card_3)).1,
   the_interval (you_re_a_daisy_if_you_do (bitFACT card_2_and_not_card_3)))

theorem what_is_kept_is_the_vector_and_the_operator (card_2_and_not_card_3 : Bool) :
    what_the_vector_and_the_operator_keep card_2_and_not_card_3 = (this_looks_like_a_hilbert_vector, this_looks_like_a_hilbert_operator) := by
  rw [what_the_vector_and_the_operator_keep, ← the_sum_is_twice_the_whole_part, ← the_product_is_the_interval]

theorem which_card_cannot_be_recovered_from_the_vector_and_the_operator :
    ¬ can_be_recovered (fun _ : Bool => True) what_the_vector_and_the_operator_keep (fun card_2_and_not_card_3 => card_2_and_not_card_3) :=
  the_same_kept_and_two_identifications_cannot_be_recovered _ _ _ true false trivial trivial
    ((what_is_kept_is_the_vector_and_the_operator true).trans (what_is_kept_is_the_vector_and_the_operator false).symm) (by decide)

--| EVERY FORMULA.  A formula read in the pairs: a whole number has nothing by the root, and each for each is the absurd
--| product.
def Formula.in_the_pairs (the_cards : Nat → Int × Int) : Formula → Int × Int
  | .place i => the_cards i
  | .whole z => (z, 0)
  | .beside a b => ((a.in_the_pairs the_cards).1 + (b.in_the_pairs the_cards).1, (a.in_the_pairs the_cards).2 + (b.in_the_pairs the_cards).2)
  | .less a b => ((a.in_the_pairs the_cards).1 - (b.in_the_pairs the_cards).1, (a.in_the_pairs the_cards).2 - (b.in_the_pairs the_cards).2)
  | .eachForEach a b => the_absurd_product (a.in_the_pairs the_cards) (b.in_the_pairs the_cards)

theorem the_absurd_product_of_two_face_down_is_the_product_face_down (this_card that_card : Int × Int) :
    the_absurd_product (laid_face_down this_card) (laid_face_down that_card) = laid_face_down (the_absurd_product this_card that_card) := by
  apply Prod.ext
  · simp only [the_absurd_product, laid_face_down, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  · simp only [the_absurd_product, laid_face_down, Int.mul_neg, Int.neg_mul]; omega

theorem any_formula_of_cards_face_down_is_the_formula_face_down (the_cards : Nat → Int × Int) (some_formula : Formula) :
    some_formula.in_the_pairs (fun i => laid_face_down (the_cards i)) = laid_face_down (some_formula.in_the_pairs the_cards) := by
  induction some_formula with
  | place i => rfl
  | whole z => simp only [Formula.in_the_pairs, laid_face_down, Int.neg_zero]
  | beside a b this_side that_side =>
    simp only [Formula.in_the_pairs, this_side, that_side]
    apply Prod.ext
    · rfl
    · simp only [laid_face_down]; omega
  | less a b this_side that_side =>
    simp only [Formula.in_the_pairs, this_side, that_side]
    apply Prod.ext
    · rfl
    · simp only [laid_face_down]; omega
  | eachForEach a b this_side that_side =>
    simp only [Formula.in_the_pairs, this_side, that_side, the_absurd_product_of_two_face_down_is_the_product_face_down]

--| The root in the first place, and whole numbers in every other.
def the_root_and_the_rest (the_knowers_bit : FACT) (the_rest : Nat → Int) : Nat → Int × Int :=
  fun i => if i = 0 then you_re_a_daisy_if_you_do the_knowers_bit else (the_rest i, 0)

theorem the_opposite_and_the_rest_is_the_root_and_the_rest_face_down (the_knowers_bit : FACT) (the_rest : Nat → Int) :
    the_root_and_the_rest (face_down the_knowers_bit) the_rest = fun i => laid_face_down (the_root_and_the_rest the_knowers_bit the_rest i) := by
  funext i
  simp only [the_root_and_the_rest]
  by_cases first : i = 0
  · rw [if_pos first, if_pos first, the_root_for_the_fact_face_down_is_the_root_laid_face_down]
  · rw [if_neg first, if_neg first]; simp only [laid_face_down, Int.neg_zero]

theorem no_formula_tells_the_root_from_its_opposite (some_formula : Formula) (the_knowers_bit : FACT) (the_rest : Nat → Int) :
    (some_formula.in_the_pairs (the_root_and_the_rest (face_down the_knowers_bit) the_rest)).1
        = (some_formula.in_the_pairs (the_root_and_the_rest the_knowers_bit the_rest)).1
      ∧ (some_formula.in_the_pairs (the_root_and_the_rest (face_down the_knowers_bit) the_rest)).2
        = - (some_formula.in_the_pairs (the_root_and_the_rest the_knowers_bit the_rest)).2 := by
  rw [the_opposite_and_the_rest_is_the_root_and_the_rest_face_down, any_formula_of_cards_face_down_is_the_formula_face_down]
  exact ⟨rfl, rfl⟩

theorem a_formula_that_answers_in_whole_numbers_answers_alike_for_both_cards
    (some_formula : Formula) (the_knowers_bit : FACT) (the_rest : Nat → Int)
    (it_answers_in_whole_numbers : (some_formula.in_the_pairs (the_root_and_the_rest the_knowers_bit the_rest)).2 = 0) :
    some_formula.in_the_pairs (the_root_and_the_rest (face_down the_knowers_bit) the_rest)
      = some_formula.in_the_pairs (the_root_and_the_rest the_knowers_bit the_rest) := by
  have both := no_formula_tells_the_root_from_its_opposite some_formula the_knowers_bit the_rest
  apply Prod.ext
  · exact both.1
  · rw [both.2, it_answers_in_whole_numbers]; rfl

--| The one formula that does tell them: the place itself.  Its part by the root is not nothing, and the two cards differ.
theorem the_place_itself_tells_the_cards_apart :
    (Formula.place 0).in_the_pairs (the_root_and_the_rest (face_down FACT.Truth) (fun _ => 0))
      ≠ (Formula.place 0).in_the_pairs (the_root_and_the_rest FACT.Truth (fun _ => 0)) := by decide

--| AN EXCLUSIVE CHOICE.  The author's, 28 November 2026: the only way you know the two roots are different is that there are
--| two of them, and that is the exclusive choice (declared).  What is checked.  For any two weights and any scale: the root
--| by its opposite is the scale squared by the one weight by the one less the other, and the roots apart, by themselves, are
--| four of the scale squared by the round trip; so both are something exactly when the scale, the weight, the difference and
--| the other weight are each something.  With no difference one root is nothing; with the other weight nothing the two
--| roots are one.  On the device the difference is the exclusive choice, thirteen cells: the operator is the scale squared
--| by the stay by the exclusive choice, and the roots apart by themselves are four of the scale squared by the round trip.
--| So there are two roots, each something and the one not the other, the bit's and its opposite's, and the two never click
--| alike.  What makes there be two is the difference and the round trip; that the difference is thirteen is this device's.
theorem two_weights_make_two_roots_exactly_when (the_scale_of_things clicks does_not_click : Int) :
    (the_scale_of_things * the_scale_of_things * (clicks * (clicks - does_not_click)) ≠ 0
        ∧ 4 * (the_scale_of_things * the_scale_of_things * (clicks * does_not_click)) ≠ 0)
      ↔ (the_scale_of_things ≠ 0 ∧ clicks ≠ 0 ∧ clicks - does_not_click ≠ 0 ∧ does_not_click ≠ 0) := by
  constructor
  · intro ⟨the_operator_is_something, the_roots_are_apart⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro nothing; apply the_operator_is_something; rw [nothing, Int.zero_mul, Int.zero_mul]
    · intro nothing; apply the_operator_is_something; rw [nothing, Int.zero_mul, Int.mul_zero]
    · intro nothing; apply the_operator_is_something; rw [nothing, Int.mul_zero, Int.mul_zero]
    · intro nothing; apply the_roots_are_apart; rw [nothing, Int.mul_zero, Int.mul_zero, Int.mul_zero]
  · intro ⟨a_scale, a_weight, a_difference, another_weight⟩
    have the_scale_squared : the_scale_of_things * the_scale_of_things ≠ 0 := Int.mul_ne_zero a_scale a_scale
    exact ⟨Int.mul_ne_zero the_scale_squared (Int.mul_ne_zero a_weight a_difference),
           Int.mul_ne_zero (by decide) (Int.mul_ne_zero the_scale_squared (Int.mul_ne_zero a_weight another_weight))⟩

theorem with_no_exclusive_choice_one_root_is_nothing (the_scale_of_things the_weight : Int) :
    the_scale_of_things * the_scale_of_things * (the_weight * (the_weight - the_weight)) = 0 := by
  rw [Int.sub_self, Int.mul_zero, Int.mul_zero]

theorem with_the_arm_struck_the_two_roots_are_one (the_scale_of_things the_weight : Int) :
    4 * (the_scale_of_things * the_scale_of_things * (the_weight * 0)) = 0 := by
  rw [Int.mul_zero, Int.mul_zero, Int.mul_zero]

--| On the device.  The roots apart: the bit's root less its opposite's.
def the_necessary_gap_in_logic (the_knowers_bit : FACT) : Int × Int :=
  ((you_re_a_daisy_if_you_do the_knowers_bit).1 - (you_re_a_daisy_if_you_do (face_down the_knowers_bit)).1,
   (you_re_a_daisy_if_you_do the_knowers_bit).2 - (you_re_a_daisy_if_you_do (face_down the_knowers_bit)).2)

theorem the_operator_is_the_stay_by_an_exclusive_choice :
    this_looks_like_a_hilbert_operator = pick_the_middle_card * pick_the_middle_card * (pick_the_bent_card * (compute_the_length_of an_exclusive_choice : Int)) := by
  rw [the_polynomial_deep_in_the_device.2.1]; decide

theorem the_roots_apart_by_themselves_are_four_round_trips (the_knowers_bit : FACT) :
    the_absurd_product (the_necessary_gap_in_logic the_knowers_bit) (the_necessary_gap_in_logic the_knowers_bit)
      = (4 * (pick_the_middle_card * pick_the_middle_card * the_round_trip), 0) := by
  obtain ⟨t, c⟩ := the_knowers_bit
  cases c with
  | isFalse _ =>
    show the_absurd_product (pick_the_middle_card * pick_the_bent_card - pick_the_middle_card * pick_the_bent_card, - pick_the_middle_card - pick_the_middle_card)
        (pick_the_middle_card * pick_the_bent_card - pick_the_middle_card * pick_the_bent_card, - pick_the_middle_card - pick_the_middle_card) = _
    decide
  | isTrue _ =>
    show the_absurd_product (pick_the_middle_card * pick_the_bent_card - pick_the_middle_card * pick_the_bent_card, pick_the_middle_card - - pick_the_middle_card)
        (pick_the_middle_card * pick_the_bent_card - pick_the_middle_card * pick_the_bent_card, pick_the_middle_card - - pick_the_middle_card) = _
    decide

theorem an_exclusive_choice_makes_two_roots (the_knowers_bit : FACT) :
    does_the_compiler_know? an_exclusive_choice = true
      ∧ the_absurd_product (you_re_a_daisy_if_you_do the_knowers_bit) (you_re_a_daisy_if_you_do (face_down the_knowers_bit))
          = (pick_the_middle_card * pick_the_middle_card * (pick_the_bent_card * (compute_the_length_of an_exclusive_choice : Int)), 0)
      ∧ pick_the_middle_card * pick_the_middle_card * (pick_the_bent_card * (compute_the_length_of an_exclusive_choice : Int)) ≠ 0
      ∧ the_absurd_product (the_necessary_gap_in_logic the_knowers_bit) (the_necessary_gap_in_logic the_knowers_bit)
          = (4 * (pick_the_middle_card * pick_the_middle_card * the_round_trip), 0)
      ∧ 4 * (pick_the_middle_card * pick_the_middle_card * the_round_trip) ≠ 0
      ∧ you_re_a_daisy_if_you_do the_knowers_bit ≠ you_re_a_daisy_if_you_do (face_down the_knowers_bit)
      ∧ maybe_false_can_be_written_T the_knowers_bit := by
  refine ⟨by decide, ?_, ?_, the_roots_apart_by_themselves_are_four_round_trips the_knowers_bit, by decide, ?_,
    the_force_is_with_us the_knowers_bit⟩
  · rw [the_root_by_its_opposite_looks_like_a_hilbert_operator, the_operator_is_the_stay_by_an_exclusive_choice]
  · rw [the_polynomial_deep_in_the_device.2.1]; decide
  · obtain ⟨t, c⟩ := the_knowers_bit
    cases c with
    | isFalse _ => show ((pick_the_middle_card * pick_the_bent_card, - pick_the_middle_card) : Int × Int) ≠ (pick_the_middle_card * pick_the_bent_card, pick_the_middle_card); decide
    | isTrue _ => show ((pick_the_middle_card * pick_the_bent_card, pick_the_middle_card) : Int × Int) ≠ (pick_the_middle_card * pick_the_bent_card, - pick_the_middle_card); decide


--| On the device: the necessary gap is the two cards apart, at the root.
theorem the_necessary_gap_in_logic_is_the_two_cards_apart (the_knowers_bit : FACT) :
    the_necessary_gap_in_logic the_knowers_bit = the_two_cards_apart (you_re_a_daisy_if_you_do the_knowers_bit) := by
  rw [the_necessary_gap_in_logic, the_root_for_the_fact_face_down_is_the_root_laid_face_down]; rfl

theorem the_necessary_gap_in_logic_is_the_wave_number_that_alternates (the_knowers_bit : FACT) :
    the_absurd_product (the_necessary_gap_in_logic the_knowers_bit) (the_necessary_gap_in_logic the_knowers_bit)
      = (4 * (the_round_trip * (you_re_a_daisy_if_you_do the_knowers_bit).2 * (you_re_a_daisy_if_you_do the_knowers_bit).2), 0) := by
  rw [the_necessary_gap_in_logic_is_the_two_cards_apart, the_absurd_product_is_the_one_with_the_devices_round_trip]
  exact (do_the_rite_in_wave_numbers the_round_trip _).2.1

end what_no_reader_returns

section whatever_the_exclusive_choice
open readers_experience the_table an_interpretation readers_interpretation_of_the_experience readers_interpretation_of_the_pair the_representation

--| WHATEVER THE EXCLUSIVE CHOICE.  The author's, 28 November 2026: the reading of the coefficient tape is the weak spot; the
--| residue between the two crossings and the two roots of the quadratic are things of which the only thing known is that
--| there are exactly two of them (declared).  What is checked.  A residual written for any choice, any bend and any marks
--| steps by its slope and by the choice on the step squared, and by nothing else; and where the slope takes the residual
--| away, what is left is the choice by the step squared.  Neither statement asks what the choice is.  The device's residual
--| is the one with thirteen, thirty-six and eighteen.  On that one, and it is a fact about those three numbers, no whole
--| step is ever the step the slope asks for: the triangle is never drawn in whole numbers.  And the quadratic in the pairs
--| has the two roots and no third.
def a_residual_for (any_exclusive_choice the_bend enough_marks here : Int) : Int :=
  any_exclusive_choice * (here * here) - the_bend * here + enough_marks

theorem any_residual_could_be_a_pointing_unit_vector (any_exclusive_choice the_bend enough_marks here a_step : Int) :
    a_residual_for any_exclusive_choice the_bend enough_marks (here + a_step) - a_residual_for any_exclusive_choice the_bend enough_marks here
      = (any_exclusive_choice * here + any_exclusive_choice * here - the_bend) * a_step + any_exclusive_choice * (a_step * a_step) := by
  simp only [a_residual_for, Int.mul_add, Int.add_mul, Int.sub_mul]
  ac_nf
  omega

theorem make_sure_you_can_still_draw_triangles_whatever_the_choice (any_exclusive_choice the_bend enough_marks here a_step : Int)
    (the_slope_takes_the_residual_away :
      (any_exclusive_choice * here + any_exclusive_choice * here - the_bend) * a_step
        + a_residual_for any_exclusive_choice the_bend enough_marks here = 0) :
    a_residual_for any_exclusive_choice the_bend enough_marks (here + a_step) = any_exclusive_choice * (a_step * a_step) := by
  have it_steps := any_residual_could_be_a_pointing_unit_vector any_exclusive_choice the_bend enough_marks here a_step
  omega

theorem the_devices_residual_is_the_one_with_thirteen (here : Int) :
    the_residual_at here = a_residual_for 13 36 18 here := by
  simp only [the_residual_at, a_residual_for, Int.mul_assoc]

theorem on_the_device_the_choice_is_what_the_tape_reads :
    (compute_the_length_of an_exclusive_choice : Int) = 13 := by
  rw [the_polynomial_deep_in_the_device.2.1]; decide

--| THE TRIANGLE IS NEVER DRAWN IN WHOLE NUMBERS.  On the device's own three numbers.  The equation makes the place even; put
--| twice something for it and halve, and an odd number is left to be nothing.
theorem on_this_device_no_whole_step_is_the_step_the_slope_asks_for (here a_step : Int) :
    (13 * here + 13 * here - 36) * a_step + a_residual_for 13 36 18 here ≠ 0 := by
  intro taken
  simp only [a_residual_for] at taken
  have even_or_odd : here % 2 = 0 ∨ here % 2 = 1 := by omega
  have split := Int.mul_ediv_add_emod here 2
  generalize here / 2 = half at split
  rcases even_or_odd with even | odd
  · have it_is : here = 2 * half := by omega
    subst it_is
    simp only [Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.mul_left_comm half 2 half] at taken
    generalize half * half = half_by_half at taken
    generalize half * a_step = half_by_the_step at taken
    omega
  · have it_is : here = 2 * half + 1 := by omega
    subst it_is
    simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm half 2 half, Int.one_mul, Int.mul_one] at taken
    generalize half * half = half_by_half at taken
    generalize half * a_step = half_by_the_step at taken
    omega

--| NO THIRD ROOT.  A whole number whose square lies strictly between two neighbouring squares is no whole number.
theorem nothing_squares_to_a_number_between_two_squares (below between : Nat)
    (it_is_past : below * below < between) (it_is_under : between < (below + 1) * (below + 1)) (x : Int) :
    x * x ≠ (between : Int) := by
  intro squares
  have as_a_count : (x.natAbs * x.natAbs : Int) = x * x := Int.natAbs_mul_self'  x
  have counted : x.natAbs * x.natAbs = between := by
    have : ((x.natAbs * x.natAbs : Nat) : Int) = (between : Int) := by rw [Int.natCast_mul, as_a_count, squares]
    exact Int.ofNat.inj this
  by_cases small : x.natAbs ≤ below
  · have := Nat.mul_le_mul small small
    omega
  · have big : below + 1 ≤ x.natAbs := by omega
    have := Nat.mul_le_mul big big
    omega

theorem a_square_that_is_a_square_is_one_of_two (side : Nat) (x : Int) (squares : x * x = (side : Int) * (side : Int)) :
    x = (side : Int) ∨ x = - (side : Int) := by
  have as_a_count : (x.natAbs * x.natAbs : Int) = x * x := Int.natAbs_mul_self' x
  have counted : x.natAbs * x.natAbs = side * side := by
    have : ((x.natAbs * x.natAbs : Nat) : Int) = ((side * side : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, as_a_count, squares]
    exact Int.ofNat.inj this
  have the_same_side : x.natAbs = side := by
    by_cases small : x.natAbs < side
    · have := Nat.mul_lt_mul_of_lt_of_le small (Nat.le_of_lt small) (by omega : 0 < side)
      omega
    · by_cases big : side < x.natAbs
      · have := Nat.mul_lt_mul_of_lt_of_le big (Nat.le_of_lt big) (by omega : 0 < x.natAbs)
        omega
      · omega
  omega

theorem there_is_no_third_root (some_pair : Int × Int)
    (its_whole_part_is_a_root :
      (the_absurd_product some_pair some_pair).1 - this_looks_like_a_hilbert_vector * some_pair.1 + this_looks_like_a_hilbert_operator = 0)
    (and_its_part_by_the_root :
      (the_absurd_product some_pair some_pair).2 - this_looks_like_a_hilbert_vector * some_pair.2 = 0) :
    some_pair = you_re_a_daisy_if_you_do FACT.Truth ∨ some_pair = you_re_a_daisy_if_you_do (face_down FACT.Truth) := by
  obtain ⟨whole, by_the_root⟩ := some_pair
  have the_vector : this_looks_like_a_hilbert_vector = 11664 := by decide
  have the_operator : this_looks_like_a_hilbert_operator = 24564384 := by decide
  have the_trip : the_round_trip = 90 := by decide
  have with_it : you_re_a_daisy_if_you_do FACT.Truth = (5832, 324) := by decide
  have without_it : you_re_a_daisy_if_you_do (face_down FACT.Truth) = (5832, -324) := by decide
  rw [with_it, without_it]
  simp only [the_absurd_product, the_vector, the_operator, the_trip] at its_whole_part_is_a_root and_its_part_by_the_root
  -- the part by the root: whole * by_the_root + by_the_root * whole - 11664 * by_the_root = 0
  have either : by_the_root = 0 ∨ whole = 5832 := by
    have factored : (whole + whole - 11664) * by_the_root = 0 := by
      simp only [Int.sub_mul, Int.add_mul]
      rw [Int.mul_comm by_the_root whole] at and_its_part_by_the_root
      omega
    rcases Int.mul_eq_zero.mp factored with slope | part
    · right; omega
    · left; exact part
  rcases either with nothing_by_the_root | at_the_middle
  · -- then the whole part squared would be a number between two squares
    subst nothing_by_the_root
    exfalso
    have moved : (whole - 5832) * (whole - 5832) = ((9447840 : Nat) : Int) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_zero, Int.add_zero] at its_whole_part_is_a_root ⊢
      generalize whole * whole = whole_by_whole at its_whole_part_is_a_root ⊢
      omega
    exact nothing_squares_to_a_number_between_two_squares 3073 9447840 (by decide) (by decide) _ moved
  · subst at_the_middle
    have squares : by_the_root * by_the_root = ((324 : Nat) : Int) * ((324 : Nat) : Int) := by
      simp only [Int.mul_assoc] at its_whole_part_is_a_root
      generalize by_the_root * by_the_root = part_by_part at its_whole_part_is_a_root ⊢
      omega
    rcases a_square_that_is_a_square_is_one_of_two 324 by_the_root squares with held | owed
    · left; rw [held]; rfl
    · right; rw [owed]; rfl

--| For another choice the triangle is drawn.  With a choice of one, a bend of one and two marks, from nothing the step of two
--| is the step the slope asks for, and what is left is the choice by the step squared.  So that the device's triangle is
--| never drawn in whole numbers is a fact about thirteen, thirty-six and eighteen, and not about residuals.
theorem for_another_choice_the_triangle_is_drawn_in_whole_numbers :
    (1 * 0 + 1 * 0 - 1) * 2 + a_residual_for 1 1 2 0 = 0 ∧ a_residual_for 1 1 2 (0 + 2) = 1 * (2 * 2) := by decide

end whatever_the_exclusive_choice

section the_reader_of_the_compile
open the_representation
universe whatever another

--| THE READER OF THE COMPILE.  The author's: all the reader cares about is that it compiles, not what it says; if it cared
--| what it said, it has brought meaning (declared).  What is checked.  Whatever compiles is minted a fact, and the fact
--| clicks.  A reader of the click returns one answer for any two things that compiled, whatever they were.  Asked only
--| whether it is true, any two are one fact.  And the fact does not keep what compiled: two different things of one kind
--| mint the same fact, so no reader of the fact returns which it was.  So that it compiled is the whole of what this
--| reader holds.  What a thing says is not in its click, and is read by someone else.
theorem whatever_compiles_clicks {α : Sort whatever} (it_compiled : α) : the_click (IT_COMPILES α it_compiled) = true := rfl

theorem a_reader_of_the_click_reads_any_two_compiles_alike {α : Sort whatever} {β : Sort another} (this : α) (that : β)
    {any_answer : Type} (reader : Bool → any_answer) :
    reader (the_click (IT_COMPILES α this)) = reader (the_click (IT_COMPILES β that)) := rfl

theorem asked_only_whether_it_is_true_any_two_compiles_are_one_fact {α : Sort whatever} {β : Sort whatever} (this : α) (that : β) :
    IT_COMPILES α this = IT_COMPILES β that :=
  two_facts_that_are_true_are_one_fact _ _ ⟨this⟩ ⟨that⟩

theorem the_fact_does_not_keep_what_compiled : IT_COMPILES Bool true = IT_COMPILES Bool false := rfl

theorem what_compiled_cannot_be_recovered_from_the_fact :
    ¬ can_be_recovered (fun _ : Bool => True) (fun it_compiled => IT_COMPILES Bool it_compiled) (fun it_compiled => it_compiled) :=
  the_same_kept_and_two_identifications_cannot_be_recovered _ _ _ true false trivial trivial
    the_fact_does_not_keep_what_compiled (by decide)

end the_reader_of_the_compile

section both_models
open readers_experience the_table an_interpretation

--| BOTH MODELS.  The author's, 28 November 2026: you will be able to show indistinguishability with the device, and nothing
--| more; not that the device is doing this, just that Lean cannot tell the difference; build both models (declared).  What is
--| built.  One mesh of four ways, the first of them time, and a spot on it for every field and every step of one either way.
--| On it the fluid's model, written as formulas: twice the balance of momentum along each way of space, and what the flow
--| gathers; and the model of light and the electron: four of light's balance along each way, with the electron's current for
--| its source, and twice the electron's balance in each of its four parts, each part a number and a number by the quarter
--| turn.  And each model's action.  Then the one thing shown: every formula of either model, worked on the device's
--| interpretations and read, is the number Lean's own integers give; so no reader of the numbers tells which worked it.
--| That is true of every formula there is, and these are formulas.  Nothing here says the device computes either model.
def Formula.by_the_whole (so_many : Int) (of_this : Formula) : Formula := .eachForEach (.whole so_many) of_this
def Formula.owed (this : Formula) : Formula := .less (.whole 0) this
def Formula.all_beside : List Formula → Formula
  | [] => .whole 0
  | the_first :: the_rest => .beside the_first (Formula.all_beside the_rest)

--| THE MESH.  A spot is a field and how far along each of the four ways, one step back, none, or one step on.
def no_step : Nat → Int := fun _ => 0
def a_step (along_this_way : Nat) (this_far : Int) : Nat → Int := fun way => if way = along_this_way then this_far else 0
def two_steps (this_way : Nat) (this_far : Int) (that_way : Nat) (that_far : Int) : Nat → Int :=
  fun way => a_step this_way this_far way + a_step that_way that_far way
def the_spot (field : Nat) (so_far : Nat → Int) : Formula :=
  .place (field * 81 + ((so_far 0 + 1) + 3 * (so_far 1 + 1) + 9 * (so_far 2 + 1) + 27 * (so_far 3 + 1)).toNat)
def a_field_on_the_mesh (what_is_there : Nat → Int → Int → Int → Int → Int) : Nat → Int :=
  fun place => what_is_there (place / 81) ((place % 81 % 3 : Nat) - 1) ((place % 81 / 3 % 3 : Nat) - 1)
    ((place % 81 / 9 % 3 : Nat) - 1) ((place % 81 / 27 : Nat) - 1)

def ahead_less_behind (field way : Nat) : Formula := .less (the_spot field (a_step way 1)) (the_spot field (a_step way (-1)))
def ahead_and_behind_less_twice_here (field way : Nat) : Formula :=
  .less (.beside (the_spot field (a_step way 1)) (the_spot field (a_step way (-1)))) ((the_spot field no_step).by_the_whole 2)
def crossed_both_ways (field this_way that_way : Nat) : Formula :=
  .less (.beside (the_spot field (two_steps this_way 1 that_way 1)) (the_spot field (two_steps this_way (-1) that_way (-1))))
        (.beside (the_spot field (two_steps this_way 1 that_way (-1))) (the_spot field (two_steps this_way (-1) that_way 1)))

--| THE FLUID.  Field nothing is the pressure; fields one, two and three the velocity along the three ways of space; four,
--| five and six the force; seven the viscosity; eight, nine and ten the response to the velocity; eleven the response to the
--| pressure.  Twice the balance along a way: twice the step in time; the velocity carrying the velocity, every way; the
--| pressure ahead less behind; less twice the viscosity by the second differences, every way; less twice the force.
def the_ways_of_space : List Nat := [1, 2, 3]
def twice_the_fluids_balance (along : Nat) : Formula :=
  .less (.beside (.beside ((Formula.less (the_spot along (a_step 0 1)) (the_spot along no_step)).by_the_whole 2)
            (Formula.all_beside (the_ways_of_space.map fun across => .eachForEach (the_spot across no_step) (ahead_less_behind along across))))
          (ahead_less_behind 0 along))
        (.beside ((Formula.eachForEach (the_spot 7 no_step)
              (Formula.all_beside (the_ways_of_space.map (ahead_and_behind_less_twice_here along)))).by_the_whole 2)
          ((the_spot (3 + along) no_step).by_the_whole 2))
def what_the_fluid_gathers : Formula := Formula.all_beside (the_ways_of_space.map fun way => ahead_less_behind way way)
def the_model_of_the_fluid : List Formula := the_ways_of_space.map twice_the_fluids_balance ++ [what_the_fluid_gathers]
def the_action_of_the_fluid : Formula :=
  .beside (Formula.all_beside (the_ways_of_space.map fun way => .eachForEach (the_spot (7 + way) no_step) (twice_the_fluids_balance way)))
          (.eachForEach (the_spot 11 no_step) what_the_fluid_gathers)

--| LIGHT AND THE ELECTRON.  Fields nothing to three are the potential along the four ways; four to eleven the electron's four
--| parts, each a number and a number by the quarter turn; twelve the charge; thirteen the mass.  One along time and one owed
--| along each way of space.
def the_four_ways : List Nat := [0, 1, 2, 3]
def one_along_time_and_one_owed_along_space (way : Nat) : Int := if way = 0 then 1 else -1
def the_charge : Formula := the_spot 12 no_step
def the_mass : Formula := the_spot 13 no_step
def the_electron (so_far : Nat → Int) (part : Nat) : Formula × Formula := (the_spot (4 + 2 * part) so_far, the_spot (5 + 2 * part) so_far)

def beside_in_two (this that : Formula × Formula) : Formula × Formula := (.beside this.1 that.1, .beside this.2 that.2)
def less_in_two (this that : Formula × Formula) : Formula × Formula := (.less this.1 that.1, .less this.2 that.2)
def owed_in_two (this : Formula × Formula) : Formula × Formula := (this.1.owed, this.2.owed)
def by_the_quarter_turn (this : Formula × Formula) : Formula × Formula := (this.2.owed, this.1)
def a_number_by_two (a_number : Formula) (this : Formula × Formula) : Formula × Formula := (.eachForEach a_number this.1, .eachForEach a_number this.2)
def all_beside_in_two : List (Formula × Formula) → Formula × Formula
  | [] => (.whole 0, .whole 0)
  | the_first :: the_rest => beside_in_two the_first (all_beside_in_two the_rest)

--| The four tables, as what each does to the four parts.
def the_table_along (way : Nat) (the_parts : Nat → Formula × Formula) : Nat → Formula × Formula :=
  match way with
  | 0 => fun part => match part with | 0 => the_parts 0 | 1 => the_parts 1 | 2 => owed_in_two (the_parts 2) | _ => owed_in_two (the_parts 3)
  | 1 => fun part => match part with | 0 => the_parts 3 | 1 => the_parts 2 | 2 => owed_in_two (the_parts 1) | _ => owed_in_two (the_parts 0)
  | 2 => fun part => match part with
    | 0 => owed_in_two (by_the_quarter_turn (the_parts 3)) | 1 => by_the_quarter_turn (the_parts 2)
    | 2 => by_the_quarter_turn (the_parts 1) | _ => owed_in_two (by_the_quarter_turn (the_parts 0))
  | _ => fun part => match part with | 0 => the_parts 2 | 1 => owed_in_two (the_parts 3) | 2 => owed_in_two (the_parts 0) | _ => the_parts 1

def the_electron_ahead_less_behind (way : Nat) : Nat → Formula × Formula :=
  fun part => less_in_two (the_electron (a_step way 1) part) (the_electron (a_step way (-1)) part)

--| Twice the electron's balance, part by part: the quarter turn of the tables on the steps; less twice the charge by the
--| potential by the tables on the electron; less twice the mass by the electron.
def twice_the_electrons_balance (part : Nat) : Formula × Formula :=
  less_in_two
    (less_in_two
      (by_the_quarter_turn (all_beside_in_two (the_four_ways.map fun way => the_table_along way (the_electron_ahead_less_behind way) part)))
      (a_number_by_two (the_charge.by_the_whole 2)
        (all_beside_in_two (the_four_ways.map fun way =>
          a_number_by_two (the_spot way no_step) (the_table_along way (the_electron no_step) part)))))
    (a_number_by_two (the_mass.by_the_whole 2) (the_electron no_step part))

--| The current along a way: the electron against the table of time on the table of that way on the electron.
def the_current_along (way : Nat) : Formula :=
  Formula.all_beside (the_four_ways.map fun part =>
    .beside (.eachForEach (the_electron no_step part).1 (the_table_along 0 (the_table_along way (the_electron no_step)) part).1)
            (.eachForEach (the_electron no_step part).2 (the_table_along 0 (the_table_along way (the_electron no_step)) part).2))

--| Four of light's balance along a way: every other way, four of the potential's second difference that way less the other
--| way's potential crossed both ways, by that way's sign; less four of the charge by the current, by this way's sign.
def four_of_lights_balance (along : Nat) : Formula :=
  .less (Formula.all_beside ((the_four_ways.filter (· ≠ along)).map fun across =>
            (Formula.less ((ahead_and_behind_less_twice_here along across).by_the_whole 4) (crossed_both_ways across across along)).by_the_whole
              (one_along_time_and_one_owed_along_space across)))
        ((Formula.eachForEach the_charge (the_current_along along)).by_the_whole (4 * one_along_time_and_one_owed_along_space along))

def the_model_of_light_and_the_electron : List Formula :=
  the_four_ways.map four_of_lights_balance
    ++ the_four_ways.map (fun part => (twice_the_electrons_balance part).1)
    ++ the_four_ways.map (fun part => (twice_the_electrons_balance part).2)

--| Sixteen of the action at a spot: the field one way against the other, by itself, by the two signs, every pair, owed; and
--| eight of the electron, through the table of time, against twice its balance.
def twice_the_field (this_way that_way : Nat) : Formula := .less (ahead_less_behind that_way this_way) (ahead_less_behind this_way that_way)
def sixteen_of_the_action_of_light_and_the_electron : Formula :=
  .beside
    (Formula.owed (Formula.all_beside (the_four_ways.flatMap fun this_way => the_four_ways.map fun that_way =>
      (Formula.eachForEach (twice_the_field this_way that_way) (twice_the_field this_way that_way)).by_the_whole
        (one_along_time_and_one_owed_along_space this_way * one_along_time_and_one_owed_along_space that_way))))
    ((Formula.all_beside (the_four_ways.map fun part =>
      .beside (.eachForEach (the_table_along 0 (the_electron no_step) part).1 (twice_the_electrons_balance part).1)
              (.eachForEach (the_table_along 0 (the_electron no_step) part).2 (twice_the_electrons_balance part).2))).by_the_whole 8)

--| LEAN CANNOT TELL.  A whole model worked on the device and read is the model worked on Lean's integers; so no reader of
--| the numbers tells the one from the other.
theorem a_whole_model_is_computed_alike_on_the_device (on_the_device : Nat → an_interpretation) (some_model : List Formula) :
    some_model.map (fun a_formula => pick_some_meaning (a_formula.onTheDevice on_the_device))
      = some_model.map (fun a_formula => a_formula.native (fun place => pick_some_meaning (on_the_device place))) := by
  induction some_model with
  | nil => rfl
  | cons the_first the_rest so_far =>
    show pick_some_meaning (the_first.onTheDevice on_the_device) :: _
      = the_first.native (fun place => pick_some_meaning (on_the_device place)) :: _
    rw [the_device_computes_what_lean_computes, so_far]

theorem no_reader_tells_a_native_model_from_the_device {anything : Sort _} (some_reader : List Int → anything)
    (on_the_device : Nat → an_interpretation) (some_model : List Formula) :
    some_reader (some_model.map (fun a_formula => pick_some_meaning (a_formula.onTheDevice on_the_device)))
      = some_reader (some_model.map (fun a_formula => a_formula.native (fun place => pick_some_meaning (on_the_device place)))) := by
  rw [a_whole_model_is_computed_alike_on_the_device]

theorem lean_cannot_tell_the_fluid_from_the_device {anything : Sort _} (some_reader : List Int → anything) (on_the_device : Nat → an_interpretation) :
    some_reader (the_model_of_the_fluid.map (fun a_formula => pick_some_meaning (a_formula.onTheDevice on_the_device)))
      = some_reader (the_model_of_the_fluid.map (fun a_formula => a_formula.native (fun place => pick_some_meaning (on_the_device place)))) :=
  no_reader_tells_a_native_model_from_the_device some_reader on_the_device the_model_of_the_fluid

theorem lean_cannot_tell_light_and_the_electron_from_the_device {anything : Sort _} (some_reader : List Int → anything)
    (on_the_device : Nat → an_interpretation) :
    some_reader (the_model_of_light_and_the_electron.map (fun a_formula => pick_some_meaning (a_formula.onTheDevice on_the_device)))
      = some_reader (the_model_of_light_and_the_electron.map (fun a_formula => a_formula.native (fun place => pick_some_meaning (on_the_device place)))) :=
  no_reader_tells_a_native_model_from_the_device some_reader on_the_device the_model_of_light_and_the_electron

theorem lean_cannot_tell_either_action_from_the_device {anything : Sort _} (some_reader : Int → anything) (on_the_device : Nat → an_interpretation) :
    some_reader (pick_some_meaning (the_action_of_the_fluid.onTheDevice on_the_device))
        = some_reader (the_action_of_the_fluid.native (fun place => pick_some_meaning (on_the_device place)))
      ∧ some_reader (pick_some_meaning (sixteen_of_the_action_of_light_and_the_electron.onTheDevice on_the_device))
        = some_reader (sixteen_of_the_action_of_light_and_the_electron.native (fun place => pick_some_meaning (on_the_device place))) :=
  ⟨no_reader_tells_the_native_from_the_device some_reader on_the_device _, no_reader_tells_the_native_from_the_device some_reader on_the_device _⟩

--| Handed Lean's own numbers as proofs, the device hands back what Lean computes from them.
theorem handed_leans_numbers_the_device_hands_back_what_lean_computes (leans_numbers : Nat → Int) (some_model : List Formula) :
    some_model.map (fun a_formula => pick_some_meaning (a_formula.onTheDevice (fun place => a_proof_of (leans_numbers place))))
      = some_model.map (fun a_formula => a_formula.native leans_numbers) := by
  rw [a_whole_model_is_computed_alike_on_the_device]
  simp only [is_obviously_an_integer]

--| THE MODELS ARE THE MODELS.  So that what is not told apart is worth not telling apart: fields the models should balance,
--| and do, on Lean's integers.  A flow between plates: the velocity along the first way is the second way squared, the
--| pressure falls twice the first way, the viscosity is one, no force.  Nothing at all.  A potential that is a slope: the
--| third way squared by the first, sloped along each.  A charge at rest in a potential that is the first way of space
--| squared, with the charge one owed.  An electron at rest whose mass the potential along time takes away.
def a_flow_between_plates : Nat → Int :=
  a_field_on_the_mesh fun field _time first second _third =>
    match field with | 0 => 2 * first | 1 => second * second | 7 => 1 | _ => 0
def nothing_at_all : Nat → Int := fun _ => 0
def a_potential_that_is_a_slope : Nat → Int :=
  a_field_on_the_mesh fun field time first _second _third =>
    match field with | 0 => 2 * time * first | 1 => time * time | _ => 0
def a_charge_at_rest : Nat → Int :=
  a_field_on_the_mesh fun field _time first _second _third =>
    match field with | 0 => first * first | 4 => 1 | 6 => 1 | 12 => -1 | _ => 0
def an_electron_whose_mass_the_potential_takes_away : Nat → Int :=
  a_field_on_the_mesh fun field _time _first _second _third =>
    match field with | 0 => -5 | 4 => 1 | 12 => 1 | 13 => 5 | _ => 0

set_option maxRecDepth 100000 in
theorem the_flow_between_plates_balances :
    the_model_of_the_fluid.map (fun a_formula => a_formula.native a_flow_between_plates) = [0, 0, 0, 0] := by decide

set_option maxRecDepth 100000 in
theorem light_and_the_electron_balance_where_they_should :
    the_model_of_light_and_the_electron.map (fun a_formula => a_formula.native nothing_at_all) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      ∧ (the_four_ways.map four_of_lights_balance).map (fun a_formula => a_formula.native a_potential_that_is_a_slope) = [0, 0, 0, 0]
      ∧ (the_four_ways.map four_of_lights_balance).map (fun a_formula => a_formula.native a_charge_at_rest) = [0, 0, 0, 0]
      ∧ (twice_the_electrons_balance 0).1.native an_electron_whose_mass_the_potential_takes_away = 0
      ∧ (the_four_ways.map the_current_along).map (fun a_formula => a_formula.native a_charge_at_rest) = [2, 0, 0, 0] := by decide

--| And on the device, by the theorem and without working it there: the flow between plates balances.
theorem on_the_device_the_flow_between_plates_balances :
    the_model_of_the_fluid.map (fun a_formula => pick_some_meaning (a_formula.onTheDevice (fun place => a_proof_of (a_flow_between_plates place))))
      = [0, 0, 0, 0] := by
  rw [handed_leans_numbers_the_device_hands_back_what_lean_computes, the_flow_between_plates_balances]

end both_models

end Measurement
