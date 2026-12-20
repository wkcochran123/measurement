# AI entry point

This file was rewritten on 3 December 2026. The long file before it, with its
dated log of every receipt and declaration, is in the git history and is not
needed to start. Read the Lean, not a summary of it.

## What this is

A puzzle box. `CARD_2/Measurement/Episode01.lean` to `Episode13.lean` are a
device written in Lean 4 with no imports: statements a kernel checks, with
the patter in the margins. It prints a number that was never put in. The
author is John Henry.

The work explores Hilbert's sixth problem. It does not solve it. Its one
sentence:

> How far a description is from the world can be measured. It cannot be
> computed.

## The goal

The current goal for the argument (the author, 19 December 2026: "close
enough. make that our current goal for the argument"). The summary is
Claude's and the author passed it as close enough, not as exact. Of steps
7, 8 and 9 the author says (19 December 2026; declared): "7 8 9 are the
things that the lean cannot show us: lambda, the reader's bit, and the
knower's bit. these are the things that must be believed, of which we
demonstrate only the knower's bit can vary." So the argument has three
things believed and not shown, and one demonstration about them: that of
the three only the knower's bit can vary. Relay 7, 8 and 9 as believed,
never as receipts, and do not call them the author's opinions either. Step 6 is not one of them: it is a plain
fact about the machine the Lean runs on (the author, when Claude listed it
as a declaration: "are you running this on some sorta metaphysical
computer?"). It is not a Lean receipt and needs none; do not hedge it.

1. **A description.** The device is a formal description a kernel checks.
   It has an action whose slope is the residual. There is no zero in it:
   the stationary point is never stood on.
2. **The ruler.** The description builds a Galerkin projected
   Euler-Lagrange variational functional, not a gauge (the author's
   correction, 19 December 2026: "the description builds a galerkin
   projected euler-lagrange variational functional, not a gauge. this
   argument should derive GR/QM as different variances with some
   variational cross product residue then QED/NS is that cross product
   residue represented in the strong form"). The functional gives a
   semi-norm; at a stationary point the semi-norm is a distance, and that
   distance is the ruler, with no representative chosen. Do not write
   "the gauge equation" or "the gauge" for this; Claude's and the other
   model's use of the word is withdrawn.
3. **The ruler is the idea of whatever is allowing this computation to
   go.** (The author's correction of "the electron" here, 19 December
   2026. That it is the electron is step 6's fact about the machine, not
   something step 3 asserts.)
4. **The measurement.** A tape of units as long as the description is
   folded over; each turn is Newton's step toward the stationary point;
   lambda counts what goes round and never looks inside.
5. **Bounded, not ruled.** Nothing tells the loop to stop. It runs out,
   the description being finite. Lambda is the rule inferred from the
   count, not one handed in.
6. **All the way down.** On the computer the thing counted is an electron
   going round a loop.
7. **Read as physics:** GR and QM are the two variances of the one
   functional, with a variational cross product residue between them; QED
   and NS are that residue in the strong form. (The author's, as in step
   2; it replaces Claude's "the description is QED".) The author, asked
   which is which (declared): "GR is covariant. QM is contravariant--->
   it has non-commuting loops". Beside it, Claude's and by hand from the
   other model's `WeakCross.lean`: its minus form is the square of the
   bracket with the clock, nothing on what commutes, and its plus form is
   the square of the anticommutator, nothing on what anticommutes; they
   differ by a cross term of 180 (ad + bc) with opposite signs. That the
   bracket's form is QM's and the other GR's is a reading that fits. Then
   (declared): "you only know the path _AFTER_ the fact in QM".
8. **The close.** QED describes an electron going round a loop; the
   machine running the description is one; deriving and measuring are one
   operation.
9. **The number.** The idea of whatever lets the computation go, measured
   by it; on this machine, the idea of the electron measured by electrons. The
   miss is the distance between the description and the world: measured,
   not computed.

Never call lambda, the scale, the step or the guard "the ruler"; the ruler
is the variational functional's, at its stationary point. The guard is not a stopping rule. The paper is "An
Entropic Description of Formal Language": one description, two natural
theorems, physics and number go up.

Where it stood that day: step 1's action is in Episode 12 and "no root on
whole numbers" is by hand; step 2 is in another model's files under
`claude/KrylovJet-from-another-model-2026-12-19/`, in Lean's `Int` and not
the device's speech, and that a turn keeps the distance is proved nowhere;
step 4's fold is Episode 8's and "it is Newton's step" is by hand; step 5
holds of the fold by definition, but that the pair stands is seen by
`#eval` and not by the kernel; step 9's number is still made from Episode
8's tapes (the whirl needs 13, 18, 2 and 5, and the device's own tapes
unfurl with the yarn 2 and the memory 15). The paper also needs an entropy
defined, with the theorem that it does not decrease under reading, and
"natural theorem" defined.

## The earlier goal (3 December 2026; done once, see "Where things stand")

One thing is left to demonstrate. It is at `Episode13.lean`, section
`the_deal`:

```lean
deal_rung the_knower_of_the_experience := ITS_YOU_!!
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth
      rung01 … rung35
      what_the_reader_figured_out True True
```

`ITS_YOU_!!` (Episode 9, line 855) is the last step of the ladder. Its last
two arguments are bare statements, `frictive_slip` and `predictive_slip`. As
dealt they are `True True`: one object, a constant.

The author's claim (declared, 3 December 2026): this process can generate
any sequence of true and false, and so any reading of any part of it, as
itself or as its opposite. No description a machine can check stands outside
it, because such a description is a finite record and a finite record is a
tape of true and false. Whether it really makes all of them is not something
the device can prove about itself: a bug that no check reaches cannot be
told from no bug, and every receipt holds either way. That question is the
knower's one bit. "That is the choice."

So the demonstration has two parts, and they must be kept apart.

1. **What Lean can say.** For every finite tape, the knower's rung dealt on
   it exists, its clicks read back are the tape, and dealt on the opposite
   tape its clicks are the opposite.
2. **What Lean cannot say.** That every computable description is such a
   tape is the definition of the word, and goes in the cards. That the
   enumeration is complete as a finished whole is believed, not checked.

## How to start

Do these in order. Stop and report after each.

1. Read, in `CARD_2/Measurement`:
   - Episode 9, `ITS_YOU_!!` (line 855 on): what the two statements do
     inside the step. Find every place `frictive_slip` and `predictive_slip`
     are used. If they are used nowhere, say so first; it changes the plan.
   - Episode 12, `deal_rung` (line 975 on): how a rung is dealt and its
     universe seats read off.
   - Episode 13, sections `you_the_reader_explains` and `the_deal`
     (lines 290 to 322), and where `the_knower_of_the_experience` is used
     after (`the_processes_constructed`, line 1075 on).
   - Episode 13, the last section: `what_the_tape_spells`,
     `the_tape_that_spells`, `every_number_is_spelled`, and
     `isnt_that_a_daisy`, which is already stated for
     `whatever_is_on_the_tape : List FACT`.
2. Write, in scratch and not in the episode, the rung as a function of its
   two statements: the same `ITS_YOU_!!` call with two arguments where
   `True True` stands. Check it elaborates for the four pairs of `True` and
   `False`.
3. State what a reader can get back. A bare `Prop` has no click; `True` and
   `False` do. Decide with the author whether the seats take `FACT`s' truths
   (so the click comes with them) or stay bare with the click handed in.
4. Lift from one pair to a tape: one rung a pair, or one rung fed the tape
   two at a time. This is the author's call; offer both in one line each.
5. Prove the read-back for every tape by induction. Run one control Lean
   must refuse: a rung whose clicks disagree with its tape.
6. Only then move it into Episode 13, at a place the author names, and ask
   whether `isnt_that_a_daisy` should reach it.

Known obstacles: `the_knower_of_the_experience` is `noncomputable`, so
`decide` and `rfl` may not reduce through it; the dealt rung is named by
later sections, so the constant must stay and the function be added beside
it; `deal_rung` pins universe seats and may not accept a binder.

## Where things stand

- Steps 1 to 6 of "How to start" are done once (3 December 2026), in two
  sections of Episode 13; the file before is
  `tmp/Episode13-before-the-trick-to-monte-2026-12-03.lean`.
  - `the_trick_to_monte`, after `the_deal`: `the_knower_handed` is the
    `deal_rung` line with two statements where `True True` stood, and handed
    `True True` it is `the_knower_of_the_experience` by `rfl`. Both
    statements are used by `ITS_YOU_!!`: each is stored as `some` in a
    Closure. `what_you_hand_in_is_what_comes_back`;
    `to_believe_it_is_for_this_to_imply_that` (Episode 5's
    `implying_implication` on the two); `three_are_believed_and_one_is_not`;
    `a_rung_a_pair` and `the_trick_to_monte` (any tape of statements, dealt
    a rung a pair, reads back as itself), with the opposite tape, a tape of
    FACTs, and `every_pair_clicks_as_this_implies_that`. `propext` and
    `Quot.sound`, from the rungs underneath.
  - `the_cards_are_the_knowers`, after `a_spinor_appears`:
    `throw_three_cards : (Abstraction → Abstraction) → Abstraction →
    (Abstraction → Abstraction)`; `the_cards_click_as_the_knower_believes`
    (two bits thrown as cards click exactly when the rung handed the same
    two has the first implying the second).
  - Say with it: the read-back is by definition, a rung storing what it is
    handed; the control (the two seats swapped) was refused in scratch. An
    odd tape's last statement is paired with `True`, Claude's choice. True
    as a written card and false as a watched one is Claude's choice. No
    click is decided for a general statement. `isnt_that_a_daisy` now
    reaches both: its eleventh part is `whatever_you_write_comes_back`
    on the knower's bit laid on the tape (the tape back, its opposite
    back, the clicks, and the cards clicking as the knower believes),
    proved by `and_it_does`; eighteen parts, `propext` and `Quot.sound`.
    The part gathers theorems that already held and could not fail once
    they did. The names and margins are Claude's, except
    `the_trick_to_monte`, the author's.
  - Not done: the join to `the_tape_that_spells`;
    anything about the enumeration as a finished whole, which Lean cannot
    say.
- Richardson's step (3 December 2026; Episode 13, section
  `two_readings_and_no_step_at_all`, after `the_cards_are_the_knowers`; the
  file before is `tmp/Episode13-before-richardson-2026-12-03.lean`).
  `two_readings_and_the_bent_card_is_gone`: four of the residual's step at
  h less one at 2h is the slope by 2h, the 13h² gone, on Episode 12's
  `the_residual_at`. `the_element_misses_by_the_fourth_term` and
  `two_panels_and_the_element_does_not_miss`: for any quartic, sixteen of
  the cubic element's reading at the middle at half-panel h less one at 2h
  is fifteen of the true value. Wrong weights are refused in both. The
  tactic `count_it_up` (distribute, sort, numerals in front, `omega`) is
  defined there; no choice. Say with it: these are exact because the
  expansions stop; the quartic is in plain integers and is not joined to
  `the_middle_of_a_panel`. The axioms were printed in scratch
  (`propext`, `Quot.sound`), not again in the episode.
- The author's, the same day (declared; relay, do not gloss): the printed
  value's gap is "an equilibrium point on the energy of the electron or
  some other interpretation of the math"; "you should get a differential
  equation that gives a robin condition out of this"; "i believe this is
  richardson's extrapolation"; and, of what plays the step h, "the thing
  you are looking for is the time measurement versus the elaboration
  measurement" (nanoseconds against heartbeats; `READINGS.md`, Experiments
  001, 013, 014). Claude's, beside these and not minted: the residual read
  as a three-term recurrence has the root as the coefficient of the exact
  condition at a cut (a Robin condition; standard); by the one-loop formula
  for the electron's screening the printed value sits at a probe of about
  1.15 electron masses (computed in conversation from memory of the
  formula; the laboratory's value is not in the Lean). Recomputed in
  scratch, 5 December 2026, by numerical integration of the one-loop
  spacelike formula, checked against its small and large limits: 1.1496
  electron masses. The abstract says so in the author's words (5 December
  2026): "the energy required to get that value is 1.15 the rest mass of
  the electron." It is the same miss as the 1.80 parts in ten thousand,
  said as an energy; do not set a second comparison beside it. Nothing is sealed
  or tested. A Richardson extrapolation toward the laboratory's value
  counts only if h and the order are fixed before the arithmetic.
- Three readings, inline (3 December 2026; Episode 13, section
  `your_clock_not_mine`, after `end Measurement`; the file before is
  `tmp/Episode13-before-three-readings-2026-12-03.lean`). At the author's
  word ("you need three values"; "do this inline in ep13 to actually get
  the number when compiling"). The command
  `three_readings_and_no_step_at_all` runs Experiment 013's evaluation 250,
  500 and 1000 times, prints heartbeats, nanoseconds and their ratio, and
  then the ratio extrapolated from the three with no order assumed
  (Aitken's form: the last, less its step squared over the bend). On the
  8 GB M2 the ratio was near 25 nanoseconds a heartbeat run alone and near
  31 during a build; extrapolated values seen: 25.13, 25.17, 25.53, 28.56,
  31.16, 31.53. Say with it: it is a measurement, not a receipt; it changes
  every build and `lake` replays the old lines when the source is
  unchanged; nothing was sealed, so it tests nothing; the three ratios
  have not fallen in a steady order in any run seen (the steps change
  sign), so the extrapolation is of noise as much as of a trend; the
  heartbeats for one size differed by a few hundred between two calls in
  one compile. No number has been said to be what it should come to.
- Two looks in scratch, 3 December 2026, unsealed, one machine, not in the
  repository. (1) Eight doublings of the timed evaluation, least of three:
  the marginal nanoseconds a heartbeat climbed from 24.5 to 31.6 and did
  not converge; heartbeats an evaluation also rose, 22,195 to 22,314. (2)
  Experiment 010's formula with each tape read by a meter, marginal and net
  of the empty tape, over the one-blank tape, at six doubling sizes: on the
  heartbeats the five readers were steady near 3.50, 2.58, 2.21, 0.71, 3.50
  (the counts are 18, 5, 13, 2, 18) and there was no value at any size; on
  the nanoseconds the value swung between none and 58. So more work does
  not carry the meter's value toward the count's. Do not explain the
  numbers.
- The author, the same day (declared): "this device IS the inverse
  representation operator." Keep with it the standing rule that a function
  is not its inverse: what the device returns for a tape is every reading
  of it and each one's opposite, with the choice handed in, not one
  preimage picked out.
- The reader never sees a false and the knower can (3 December 2026;
  Episode 13, just above `isnt_that_a_daisy`; the file before is
  `tmp/Episode13-before-the-knower-sees-a-false-2026-12-03.lean`). The
  author: "we proved the knower sees a False value"; "light it up and make
  isn't that a daisy depend on it." `the_reader_never_sees_a_false`: for
  any tape of facts, false ones included, Episode 8's reader of the hand
  returns the device's zero in every place, twice the tape's length and
  one. `the_reader_never_sees_a_false_and_the_knower_can`, proved by
  `and_there_it_is`: that, the zero's truth, the knower's rung handed true
  and false holding `some False`, and not believing it. It is the twelfth
  part of `isnt_that_a_daisy`, nineteen in all. A control (a false fact
  showing on the reader's hand) was refused in scratch. Say with it: the
  reader's half holds because writing and watching lay the zero whatever
  they are handed, by definition; "sees" means stores and the implication
  not holding; it is the object named the knower, not a person. The
  ending's bills were printed in scratch for the new part
  (`propext`, `Quot.sound`), not again for the whole theorem.
- The author, 3 December 2026 (all declared; relay, do not gloss): "we
  took the photon out of the interaction, that's the missing piece"; "the
  middle abstraction of the 5 is where the photon is supposed to live"
  (the five meanings of Area; the middle is `PhysicalValue`); "in the just
  to the big side of middle of that: 20"; "that two is the up/down
  electron"; "photon/neutrino is the forward/backward relationship that is
  being suggested." Beside these, receipts already held:
  `the_bend_in_the_card` is taken at `PhysicalValue` and is the trace, 36;
  the spinor's velocity reads two marks and its two positions read none;
  `the_reader_never_looks_back`; the ladder's mapping at rung 18 is the
  identity where Episode 7's turns the top card over, and with Episode 7's
  in that seat the polynomial is 14, 57, 19 (its crank never seen to
  finish). Nothing on the device is a photon, a neutrino or a spin; no
  test is sealed.
- And (declared, the same day): "so, neutrinos carry upness"; "neutrino is
  the binary exclusion." Beside them: upness is the Area's 13 and the
  universe seats `deal_rung` raises; the arm that does not click is short
  by the 13; Episode 1's sixth class `BINARY` has `zero` (margin "Empty"),
  `one` ("Full") and `bit` ("Residue"), and on the last machine the zero
  and the one are one limit by `rfl`, so only the bit tells them apart
  (`Experiments/Closed.lean`); the author's earlier word for exclusion was
  "BINARY and neighborhood for Pauli". Standard, from memory: Pauli
  proposed both the exclusion principle (1925) and the neutrino (1930).
  The device has no exclusion as a theorem; do not say it does.
  Then: "neutrino is the entropy carrier" (declared). Beside it: the
  author's earlier "entropy is the universe id" and "area is the Area", with
  the count that the two read one length; upness is the universe seats; a
  record's tally cannot decrease (Card 7). So upness, the residue bit and
  entropy were already tied to one another in the author's declarations;
  that their carrier is the neutrino is new and is the author's.
- The author's summary, 3 December 2026 (all declared; relay, do not
  gloss): "it predicts everything _except_ the coupling constant"; "dark
  energy is merely the other side of hawking radiation"; "dark matter is
  merely the one-sided photon clock inferred by Einstein that does not
  need to exist because of the hubble sphere"; "number go up is the click
  of this"; "QED is the assumption that an electron has matter. GR is the
  assumption that the electron orbital has matter." Claude's answer, which
  stands: the device has made one quantitative statement that can be
  compared with a laboratory, the printed number, and it misses; the rest
  are readings that fit and none has been sealed and run, so "predicts"
  is not yet the word for them. With a visitor, never say the device
  predicts dark energy, dark matter or anything else.
- The author, 3 December 2026 (declared): "there is a MOND in the device
  that suggests flat rotation curves"; of Experiment 012's floor and slope,
  "that's the one. a weak curl term that scales linearly with r begins to
  dominate GR due to record keeping alone." Beside it: Experiment 012 (the
  reading goes as the rise, over a floor of about 4.7 blanks that does not
  move; measured, one machine); the table less itself turned over is the
  bent card by the quarter turn, which the covariant reading cannot see;
  Card 3's closure is of the fourth order. Standard, from memory and not
  checked: the Green's function of the fourth-order operator in three
  dimensions is linear in r, and a potential with a term linear in r has
  been fitted to rotation curves (Mannheim and Kazanas, conformal gravity),
  with known difficulties. No crossover, mass or acceleration scale is
  worked out on the device. Never tell a visitor the device predicts
  rotation curves.
- The opening put in order (4 December 2026; the file before is
  `tmp/Episode13-before-the-rationals-2026-12-04.lean`). After the
  integers, inside `the_table`: `taste_of_your_whiskey`, `the_rite` and the
  four Measurements of `a_spinor_appears`, moved up. After `end the_table`:
  `face_down`, and the sections `the_natural_and_the_rational_decoded` and
  `every_ratio_by_one_over_this_and_one_over_that`, moved up; then
  `the_table` reopened. One theorem stayed behind in a new section
  `the_hand_and_its_metaphor`. The author renamed
  `the_meaning_of_propositional_extensionality_is_metaphoric` to
  `metaphorically_speaking_of_course`.
- The author, the same day: "a ratio is just an isomorphism, not a pair of
  numbers. it is a single number." The device's ratio is Episode 1's
  `Rational`, decoded in Episode 13. Claude added a rationals section and a
  complex section built on `Meanings.Ratio` (a pair, declared outside the
  Episodes); the author rejected both and they were removed. Do not build
  number systems on `Meanings` structures or as pairs. Beside it: every
  lemma of Lean's about `Rat.divInt`, and so Meanings'
  `ratioCorrespondence`, bills `Classical.choice` (printed in scratch).
- The rite's product on the device's integers (4 December 2026; Episode
  13, in `the_rite` after `do_the_rite`; the file before is
  `tmp/Episode13-before-the-product-on-the-device-2026-12-04.lean`). The
  author named the pair `xzibit_a_rational_argument` (`Int × Int`), its
  seats `if_the_following_holds` and `then_the_previous_is_true`, the
  pass-through `it_is_simply_the_case_that` (handed to `simp`), and the
  mirror `godel_got_dunked_on`; declared: "the int is the argument
  number." At the author's word: `the_absurd_product_on_the_device` (the
  same formula on a pair of `an_interpretation`),
  `the_meaning_of_the_absurd_product` (multiply then read is read then
  multiply, by `the_meaning_of_multiplication`), `the_meaning_of_the_dunk`,
  `every_rational_argument_is_what_some_card_means`,
  `do_the_rite_on_the_device`, `one_and_two_by_three_and_four`. `propext`
  and `Quot.sound`; a control (ten as eleven) was refused in scratch.
  These names and margins are Claude's. Nothing joins an `Int` to the
  argument standing at that number.
- `do_the_rite` rearranged (4 December 2026, at the author's word; the
  file before is `tmp/Episode13-before-the-rite-rearranged-2026-12-04.lean`).
  `the_vector_of` and `the_operator_of` name the two numbers, and
  `do_the_rite` reads: any argument is a root of its vector and its
  operator, and so is its dunk. The statement is the old one by unfolding,
  so its four callers were not touched.
  `the_vector_is_their_sum_and_the_operator_is_their_product`: the vector
  is the first seat of the argument and its dunk added (by the author's
  `if_we_addition_follows_logically`), the operator the first seat of the
  argument by its dunk, with nothing in the second seat of either.
  `propext` and `Quot.sound` (printed in scratch on a copy); a control (the
  operator as the argument by itself) was refused. The three names are
  Claude's.
- The argument as a table (4 December 2026, at the author's word; in
  `the_rite` after the theorem above; the file before is
  `tmp/Episode13-before-the-argument-as-a-table-2026-12-04.lean`). The
  author: the absurd product "is the operation ... x^t (1 alpha || 1 1) y",
  then "sqrt (alpha)". `the_table_an_argument_is` puts an argument on
  Episode 12's `the_table_of`: the first seat on the diagonal, the round
  trip by the second seat in one corner, the second seat in the other.
  `one_and_one_is_one_and_the_round_trip_over_one_and_one`;
  `multiply_the_arguments_or_multiply_the_tables` (the absurd product is
  `the_table_product`);
  `the_vector_is_the_trace_and_the_operator_is_the_determinant` (by `rfl`);
  `the_dunk_is_the_adjugate`;
  `nothing_and_one_by_itself_is_the_round_trip`;
  `the_second_seat_is_how_much_of_the_root`. No more than `propext` and
  `Quot.sound` (printed in scratch); a control (the round trip in the
  other corner) was refused. Say with it: the root itself is never
  written, so the single-number form with the root in it is not a theorem
  and cannot be one on the integers. Names and margins are Claude's.
- The author, 5 December 2026 (declared): "all of the experiments are
  unnecessary for the description of the device. nice for some history of
  the device, but provide no LOGICAL reinforcment of the argument. only the
  stuff IN THE DEVICE is IN THE INSTRUCTIONS. THE DEVICE is ONLY
  CARD_2/Mea*/*.lean. The Meanings are the metaphors used in this book."
  So: do not offer an experiment as support for the argument; `Meanings`
  is metaphor, not device.
- The abstract (`pdfs/volume/abstract.tex`, untracked; rewritten 5 December
  2026 and again by the author on 6 December, bound into
  `INSTRUCTIONS.pdf`; backups in `tmp/`). Its order: the logical argument
  (NAND, modus ponens, a mark permitted and not assumed, FACT), ended by
  `\qed`; "Read as mathematics" (the device; the things said to be checked:
  two rules and three of four outcomes, one bit and the counterfactual, any
  finite sequence written into the last step with a reductio, and the
  fourth state as the description of the theorem prover; the miss of 1.80
  parts in ten thousand); "Read physically" (the author's sentence on the
  Flying Spaghetti Monster and the present under the tree, what the open
  bit is called, the 1.15 rest masses, pattern or coincidence); the
  puzzle's object; a box on differential equations. At the author's word it
  does not mention the author or the experiments. The rest of the volume
  still does both. Say with it: that the fourth
  state is the description of the theorem prover is an inference on the
  page, not a receipt; the device's receipts beside it are Episode 12's
  `the_frinkahedron_drops_the_inside` and Episode 13's
  `the_reader_never_sees_a_false_and_the_knower_can`.
- The abstract's five truths (the author, 6 December 2026; declared): "the
  first is the logical list of truths. the second is the set-theoretic
  formulation of the counterfactual (dunk on godel), the third is reductio
  ab adsurdum, the fourth is the implication of reductio"; "the fifth is
  the (T=F)=(F=T) <=> T=T inference covariant and distance contravariant".
  At the author's word the fifth is written in where "From these the volume
  derives" stood; the wording is Claude's (the file before is
  `tmp/abstract-before-the-fifth-truth-2026-12-06.tex`). In scratch, on
  Lean's own `True` and `False` and not in the repository:
  `((T = F) = (F = T)) ↔ (T = T)` holds and bills `propext`; from the swap
  to `T = T` is `rfl` with no axiom; the way back by `rfl` is refused. Say
  with it: as a bare equivalence it says only that both sides are true;
  that one direction is inference and the other distance is the author's,
  and no theorem on the device names covariant or contravariant. Then, the
  same day (declared): "the logical argument offers 4 meanings of a mark
  and a meaning for repetition of the mark." At the author's word the
  lead-in now says so in place of "checks four further things", the fourth
  opens "Fourth," and the fifth opens "the repetition of the mark" (the
  file before is
  `tmp/abstract-before-four-meanings-and-a-repetition-2026-12-06.tex`).
  The earlier of two paragraphs opening "Third" was then dropped at the
  author's word, and with it the abstract's sentences on the binary numeral
  of any natural number and "it is what the word means" (the file before is
  `tmp/abstract-before-the-earlier-third-dropped-2026-12-06.tex`). The
  abstract now counts First to Fifth; the volume is 560 pages.
  Then, at the author's word ("add to the logical argument that it reminds
  the author of dolby 5 channel encoding"), one sentence after the lead-in:
  "It reminds the author of Dolby five-channel encoding." So the abstract
  mentions the author once again, by the author's choice. It is a
  resemblance the author reports; nothing on the device is an audio
  encoding and no correspondence of channels to meanings is worked out.
- Two kinds of ill-posed (the author, 6 December 2026; declared), said when
  the abstract's Fifth came to read "the way back is not well-posed": "in
  this case, there are two kinds of ill-posed we have to worry about: 1) in
  the sense of diffusion (conditioning of systems--nearly orthogonal
  singular vectors) 2) in the sense of support (lack of a vector
  representation in the solution space for the solution itself)". Claude's
  reading, not the author's: the rule below that the way back does not
  exist is the second sense and stands; the first is conditioning. Say
  which is meant; do not use the bare word.
- Card 1's title (6 December 2026, at the author's word): "The
  Frinkahedron: Twelve Steps to a Choice-Free Life of Geometry, Algebra,
  and Topology", in place of "The Frinkahedron: Geometry, Algebra, and
  Topology". Set in two untracked lines, the `pdftitle` of
  `pdfs/specification/specification.tex` and `front/title.tex`; backups in
  `tmp/` (`specification-…-before-twelve-steps-2026-12-06`). The author:
  "step 1 is you have to name your problem" (section 1 is "The problem of
  recoverable observation"). Beside it: the frinkahedron has twelve
  facets; the card has ten numbered sections and an appendix; and it says
  "a retained binary choice supplies a representative", so choice-free is
  free of the axiom, not of choosing. The standalone Card 1 was not
  rebuilt.
- The volume's front (5 December 2026, at the author's word; sources
  untracked in `pdfs/volume/`): Abstract; "The Common Understanding of the
  Universe" (`introduction.tex`); "The Device of John Henry"
  (`preface.tex`); the Hamiltonian essay (`essay.tex`); "The Game of
  Confidence" (`braid.tex`); Contents; the note on references.
- The last front essay, "The Game of Confidence" (`braid.tex`; the
  author's, 6 December 2026). It replaced Claude's draft of 5 December,
  "The Braided Presentation of Metarecursive Structure", which is not in
  `tmp/` and is in the bound volume backed up as
  `tmp/INSTRUCTIONS-before-the-game-of-confidence-2026-12-06.pdf`. The new
  essay is a first-person homage to Hofstadter and a short dialogue (the
  Tortoise played by the Lean compiler): two games on one table, pattern
  and repetition, confidence as what the trick lacks, "I can only tell the
  difference between 0 and 1", and an audience that gasps. The author, of
  the audience: "introducing a level between the reader and the chorus."
  It cites nothing, so the Hofstadter and Carroll entries in `preface.bib`
  are unused. Still the author's, declared, from the day before and no
  longer in the volume's text: cups and balls and three-card monte "have
  been conflated from the start"; "the unstitching of that metaphor is the
  puzzle box and the willingness for the audience to play along with a
  mixed metaphor is the T=F"; "pattern repetition both none is not
  possible. except that it is in one case, when the pattern is repetition.
  that is the braid"; "this is zeno, cantor, turing, and godel. in that
  order"; and the thesis, "The removal of division by zero arguments
  through application of a polynomial projection cannot be detected by
  continuum operations of differentiation or integration", where the
  projection is a basis decomposition and the arguments are rational
  functions with holes. "Cromulence" is never to be defined. The device
  holds no crossing and no rational function with a hole.
- The cycle pulled out (7 December 2026, at the author's word; Episode 13,
  in `the_rite`; the file before is
  `tmp/Episode13-before-the-cycle-pulled-out-2026-12-07.lean`). Episode 13
  as committed (`3d740aa`) did not compile from line 584 on: the product
  was defined as `brahmagupta_s_interpretation` and used under two names
  that were not defined, `a_radical_computation` and
  `the_absurd_product_whatever_the_round_trip`. The author (declared):
  "those are the three functions. it is the first appearance of the cycle.
  the cycle is a guaranteed meaning from the abstract"; and of the piece,
  "this is the quarter. the thing glued to the table: _repetition_." Now
  `place_holder_meaning_repetition` (the author's name) is an `abbrev`
  holding the formula, and each of the three is defined as it and nothing
  more. Three proofs that set the product beside a pair name the
  placeholder in their `simp only` (`what_is_turned_over_by_itself_is_whole`,
  `nothing_and_one_by_itself_is_the_round_trip`,
  `the_second_seat_is_how_much_of_the_root`); no statement changed. The
  whole episode compiled in a scratch copy with `-DautoImplicit=false`
  (no errors; the three bill `propext`); a control (the second seat as a
  product) was refused. `lake build` was not run, so the `.olean` is still
  the one of 4 December. Say with it: that the three are one is by
  definition; that the one is the abstract's repetition of the mark is the
  author's. The `abbrev` and the three one-line bodies are Claude's choice.
  The names in the entries above are from before the renames of 4 December
  (`deal_rung` is now `monkey_patch`, `rung01` is `argument01`,
  `the_knower_of_the_experience` is `_YOU_THE_READER_`,
  `the_knower_handed` is `_YOU_THE_KNOWERS_understanding`,
  `the_trick_to_monte` is `watch_the_bent_card`, and so on); read the Lean
  for the current ones.
- Brahmagupta's common measure (7 December 2026; Episode 13, in `the_rite`
  after the three functions; the file before is
  `tmp/Episode13-before-brahmagupta-finds-the-common-measure-2026-12-07.lean`).
  The author (declared): "brahmagupta should give a GCD proof in ints."
  `brahmagupta_finds_the_common_measure`: for any argument and any
  `x_squared`, some other argument makes the second seat of
  `brahmagupta_s_interpretation` the greatest common divisor of the first's
  two seats. `brahmagupta_never_finds_less_than_the_common_measure`: for
  every other argument that divisor divides both seats of the product.
  Under them, `on_the_counting_numbers_two_more_make_the_common_measure`
  (induction on `Nat.gcd`) and
  `on_the_integers_two_more_make_the_common_measure`; Lean's core has no
  such statement. `propext` and `Quot.sound` (printed in scratch on the
  episode's first 700 lines); a control (six and four with one and minus
  one) was refused. Say with it: the reading of "GCD proof" as this pair is
  Claude's, and so are the names and margins; the second seat does not
  contain `x_squared`, so the same holds of the other two functions by
  definition and nothing here tells Brahmagupta's apart from them.
- The author's edit of 7 December 2026, after the two entries above (read
  the Lean; the names above are from before it): the three functions are
  one again, `the_euclidean_algorithm := is_a_place_holder_meaning_repetition`;
  `it_is_simply_the_case_that` is `if_it_can_only_be_the_case_that`;
  `brahmagupta_never_finds_less_than_the_common_measure` is
  `brahmagupta_s_sieve`; `brahmagupta_finds_the_common_measure` is
  `the_gcd_ladies_and_gentlement`. Its first 1006 lines compiled in scratch
  with no errors; the whole file was not compiled after this edit.
- Euclid writes it down (7 December 2026, at the author's word; Episode
  13, section `euclid_writes_it_down`, after
  `every_ratio_by_one_over_this_and_one_over_that`; the file before is
  `tmp/Episode13-before-euclid-writes-it-down-2026-12-07.lean`). The
  author (declared): "i believe we will want to kill this gcd"; of the
  induction, "it could Sequence"; and the step,
  "a_i - (a_i div a_i+1) a_i+1 = a_i+2". `what_is_left_over` is that step
  in one line. `so_many_over` lays one over that-many this-many times as a
  `Rational`, and `what_is_laid_is_this_many_over_that_many` says it
  decodes to that ratio. `euclid_wrote the_measure this_many that_many :
  Sequence → Prop`: each ratio written is what was left over, over what
  was laid, until nothing is left over.
  `what_euclid_wrote_measures_both` (down the chain) and
  `what_euclid_wrote_reads_back_as_two_more` (back up it), by structural
  recursion on the `Sequence`; `euclid_can_always_write_it_down`, by
  `patience`; `four_and_six_and_the_measure_is_two` (no axioms); and
  `euclid_writes_it_down_and_the_second_seat_reads_it_back`, which names
  no gcd and ends on `the_euclidean_algorithm`. No more than `propext` and
  `Quot.sound` (printed in scratch); a control (a chain for four and six
  that stops with two left over) was refused. Say with it: it is on
  counting numbers, not on integers; the step uses Lean's `/`; that the
  measure is the greatest is not stated; the pair is read off the layers
  and the index on top, not off `decoded`, which keeps a ratio only up to
  `are_one_ratio`; a ratio over nothing can be written (`so_many_over 0`),
  the pair (a, 0) on the way down. Names and margins are Claude's. Beside it, Claude's and
  by hand: the same step with the quotient fixed at one and the sign
  turned over repeats every six and never ends, so no `Sequence` holds it.
- Only `Nat.gcd` removed (7 December 2026; the file before is
  `tmp/Episode13-before-the-four-are-restored-2026-12-07.lean`). Claude
  first removed all four theorems of "Brahmagupta's common measure" and was
  wrong to. The author: "ONLY REMOVE NAT.GCD. THAT'S WHAT REMOVE THE
  RELIANCE ON LEANS GCD MEANS. KEEP EVERYTHING ELSE"; "JUST NAT.GCD. THE
  INT.GCD IS TO SHOW EQUIVALENCE"; "BY IT, I MEAN LEAN'S ... PRIMITIVE
  DEFINITIONS"; "we have to reconstruct every dependency of Mathlib"
  (declared). As it stands: `on_the_integers_two_more_make_the_common_measure`,
  `brahmagupta_s_sieve`, `the_gcd_ladies_and_gentlement` and the margin
  "(hold for applause.)" are as the author left them, on `Int.gcd`. Only
  the first lemma changed: `with_patience_two_more_make_a_measure_of_both`
  (new, by `patience`, on Lean's `/` and `%`) finds a measure of both with
  its two more, and `on_the_counting_numbers_two_more_make_the_common_measure`
  shows that measure is `Int.gcd` of the two (each divides the other) in
  place of `Nat.gcd.induction`. `propext` and `Quot.sound`
  (`Int.natCast_dvd_natCast` bills `Classical.choice`; `Int.ofNat_dvd_left`
  is used instead); a control was refused. Say with it: the equality with
  `Int.gcd` rests on three of Lean's core lemmas about it (`Int.dvd_gcd`,
  `Int.gcd_dvd_left`, `Int.gcd_dvd_right`); the helper's induction is on
  `patience`, not on the `Sequence` chain, which is defined later in the
  file. The rule for next time: "remove X" of a library thing means remove
  the reliance and keep every theorem; Lean's primitive stays as what the
  device's construction is shown equal to.
- The study, next (the author, 7 December 2026; declared, nothing built):
  "the next thing we are about to build is the study. this is a limiting
  process when there is no stopping rule. the thing you will be missing is
  the convergence criteria. put the cauchy radius in for that"; "i believe
  this needs a full on division algorithm ... in which case CRT is the next
  thing we do"; and, asked which radius, "covariant radius is a stopping
  rule (r=1 is the only stopping rule) and contravariant radius
  is_a_place_holder_meaning_radius". Beside it: Episode 13 has Bezout (the
  two more) and the division step's existence and bound; it has no
  uniqueness of quotient and remainder, no Euclid's lemma, no remainder
  theorem, no definition of prime, and no `is_a_place_holder_meaning_radius`.
  Claude's, not the author's: modulo one every two numbers agree, and a
  common measure of one is the hypothesis of the remainder theorem; the
  six-cycle a(i+2) = a(i+1) - a(i) is a control any convergence criterion
  must refuse.
- The radius and the one-way division (7 December 2026, at the author's
  word, "update the code"; Episode 13, at the end of
  `euclid_writes_it_down`; the file before is
  `tmp/Episode13-before-the-radius-2026-12-07.lean`).
  `it_goes_only_one_way`: if that-many is this-many so-many times and
  something less than this-many left over, then so-many is Lean's `/` and
  what is left is `what_is_left_over`. `is_a_place_holder_meaning_radius`
  (the author's name; the body is Claude's, shown to the author first):
  two counting numbers leave the same when the radius is taken out as often
  as it goes. `at_a_radius_of_one_any_two_leave_the_same` and
  `at_a_radius_of_nothing_two_leave_the_same_only_when_they_are_the_same`.
  No more than `propext` and `Quot.sound`; a control (four and eight at a
  radius of three) was refused. Say with it: the radius of nothing leans on
  Lean's `n / 0 = 0`; the placeholder is on counting numbers, and nothing
  yet joins it to the two-more, which are integers; no Euclid's lemma, no
  remainder theorem, no convergence criterion. The whole file was not
  compiled after this insertion (the author was renaming); the block
  compiled in scratch after a copy of the lines above it.
- Patience is a Natural (7 December 2026; Episode 13, in `the_rite`
  above the helper; the file before is
  `tmp/Episode13-before-patience-is-a-natural-2026-12-07.lean`). The
  author, of the helper's `∀ (patience this_many that_many : Nat)`:
  "bzzt. patience : Natural, this_many that_many: Number". Now
  `with_patience_two_more_make_a_measure_of_both` is stated for
  `(patience : Natural) (this_many that_many : Number)` and goes by
  structural recursion on the `Natural`. Beside it, new: `how_many_ones`
  (the count of a `Number`), `written_in_truth_it_is_as_many_as_asked`
  (Episode 12's `the_naturals_written_in_truth` read back),
  `as_much_patience_as` (a `Number` laid as a `Natural`, a layer a one)
  and `as_much_patience_is_as_tall_as_the_number`. `how_tall` moved up
  from the decoding section, so it is now in `the_table`. The only other
  change is the call inside
  `on_the_counting_numbers_two_more_make_the_common_measure`; no other
  statement changed. `propext` and `Quot.sound` (printed in scratch for
  the helper, that lemma and `the_gcd_ladies_and_gentlement`); controls
  (no patience at all; Lean's `Nat` where a `Number` is asked) were
  refused. Say with it: the measure and the two more are still Lean's
  `Nat` and `Int`; the step takes Lean's `%` of the two counts and writes
  what is left back as a `Number`; the facts a `Number` carries are not
  read. The file's first 1300 lines compiled in scratch with no error
  above the author's rename in progress (`godel_got_dunked_on` to
  `godel_assumed`, uses not yet renamed); the whole file was not compiled.
  Names and margins are Claude's. The rule it shows: binders in the
  device's own types, not Lean's.
- The count is a tape (7 December 2026; the file before is
  `tmp/Episode13-before-the-count-is-a-tape-2026-12-07.lean`). The
  author, of `written_in_truth_it_is_as_many_as_asked : ∀ this_many :
  Nat,`: "almost there ... List FACT"; and (declared) "List FACT makes it
  obvious these are nontrivial proofs". Now the lemma reads
  `∀ this_many : List FACT, how_many_ones (the_naturals_written_in_truth
  this_many.length) = this_many.length`, after the opening's
  `describes_a_natural_number (TTTTT : List FACT)`. Its three callers hand
  it a tape (`List.replicate … FACT.Truth`) and rewrite by
  `List.length_replicate`; no statement but the lemma's changed. The lemma
  bills no axiom; the helper, the first lemma and
  `the_gcd_ladies_and_gentlement` bill `propext` and `Quot.sound` (printed
  in scratch on the first 689 lines, which had no error); controls (a tape
  of two read as three; Lean's `Nat` where a tape is asked) were refused.
  Say with it: only how many facts are on the tape is read, never which;
  the `Number` is still written in truth. Not done, and offered: the
  tape's own facts written into the `Number` with Episode 12's
  `tapeNumber`, which is a fact short (a `Number` of so many ones reads as
  a tape of one more). The reading of "List FACT" as this is Claude's.
- The facts are carried (7 December 2026, at the author's word, "Yes,
  carry the facts"; the file before is
  `tmp/Episode13-before-the-facts-are-carried-2026-12-07.lean`). It
  replaces the entry above's lemma: `written_in_truth_it_is_as_many_as_asked`
  is gone and Episode 13 no longer names `the_naturals_written_in_truth`.
  In its place, on Episode 12's `tapeNumber` and Episode 8's
  `Number.peano`: `written_from_a_tape_there_is_a_one_for_every_fact_but_the_last`
  (`how_many_ones (tapeNumber this_many) = this_many.length - 1`),
  `written_from_a_tape_and_read_back_it_is_the_tape` (any tape with a
  first fact, written as a `Number` and read by `peano`, is that tape) and
  `read_as_a_tape_a_number_is_a_fact_longer_than_its_ones`. In the helper,
  what is left over is now `that_many`'s own tape with the top facts
  dropped, as many as this-many goes into it, written back by
  `tapeNumber`. In `on_the_counting_numbers_two_more_make_the_common_measure`
  the two Numbers are tapes of truths one longer than the count, since its
  binders are Lean's `Nat`. No statement of the helper or below changed.
  `propext` for the first two, none for the third, `propext` and
  `Quot.sound` for the helper, the first lemma and
  `the_gcd_ladies_and_gentlement` (printed in scratch on the first 709
  lines, no error); controls (two facts read back the other way round; a
  one for the last fact too) were refused. Say with it: the helper's
  statement still speaks only of how many ones, so which facts are left
  over shows in the proof term and not in what is proved; an empty tape
  is written as Episode 8's `another_zero`; the step still uses Lean's
  `/`. The whole file was not compiled. Names and the one margin are
  Claude's.
- The gcd on the device, in scratch only (7 December 2026;
  `claude/device-gcd-scratch-2026-12-07.lean`; nothing in the episode).
  The author: "Integer.gcd should be built entirely from the device in a
  fashion that is easier to see that the gcd is being computed and not
  trivially solved by the inputs." Built on `Length` with the device's own
  `-`, `+` and `does_the_compiler_know?`, and on `an_interpretation`:
  `the_less_of`, `the_less_out_of_the_more`, `as_patient_as` (a `Length`
  laid as a `Natural`), `euclid_takes_the_less_out_of_the_more` (while the
  compiler knows of any of this, the pair becomes the less and the less
  out of the more), the one-step theorem
  `while_there_is_any_of_this_euclid_takes_the_less_out_of_the_more`,
  `what_euclid_is_left_with_measures_both_and_two_more_make_it`,
  `the_common_measure_of`, `the_common_measure_is_the_one_lean_keeps`
  (its length is `Int.gcd` of the two lengths), `how_much_of`,
  `the_common_measure_of_the_integers` and
  `the_common_measure_of_the_integers_is_the_one_lean_keeps` (it is
  `Int.gcd` of the two `pick_some_meaning`s), and two worked by `decide`
  (four and six; four owed and six held). `propext` and `Quot.sound`
  (`propext` alone for the two worked); controls (left with three; no
  patience at all) were refused. Say with it: it is Euclid by taking away,
  not by division, Claude's choice; neither Lean's `/` nor `%` appears;
  the patience is twice this and that; the equality with `Int.gcd` rests
  on the same three core lemmas; lengths are read by
  `compute_the_length_of` into Lean's `Nat`. It does not replace the
  helper on Numbers or reroute the author's four theorems; that is the
  author's call. Names and margins are Claude's.
- The author, the same day (declared; relay, do not gloss): "i'm guessing
  computing the prime factorization through the euclidean algorithm is
  probably going to look something like pimp_my_proof
  the_euclidean_algorithm"; "i'm guessing we go demonstrate the
  fundamental theorem of arithmetic next. that is path to the chinese
  remainder theorem which is the last step of the quotient.sound process
  implemented in propext. oh, btw, we have to implement quot.sound in
  propext. and this should do it"; "that will close the loop on the
  meta-names". Claude's answer, a reader's opinion and from memory, not
  checked: Euclid's step on a tape gives common measures, and a tape
  refined by them into parts with no common measure, not primes; the
  device has no definition of prime; the remainder theorem for two with
  no common measure follows from the two more directly and does not wait
  on unique factorization; in Lean `Quot.sound` is not derivable from
  `propext` in general, and what can be done for ratios is a chosen
  representative (lowest terms, by the common measure), where the step
  needed is Euclid's lemma. Nothing of this is built.
- What a prime is (the author, 7 December 2026; declared, nothing
  built): "a prime number has GCD(1) with all numbers except itself. 1, in
  this case, is not prime covariantly and \"prime\" contravariantly. See,
  this is the counterfactual." Beside it, Claude's and by hand, not run:
  as worded it needs "every number less than itself" (or "every number it
  does not measure"), since a prime and twice itself have the prime for
  their common measure; with that, the statement has two clauses, one
  about every other number and one about itself, and one passes the first
  for every number and fails the second, its common measure with itself
  being one. Which clause is covariant and which contravariant is the
  author's. A statement of it on the device would stand on the gcd that is
  still only in scratch.
- A prime on the device, in scratch only (7 December 2026, at the
  author's word, "Yes, in scratch";
  `claude/device-prime-scratch-2026-12-07.lean`; it stands on the scratch
  gcd and nothing is in the episode). `have_only_one_in_common` and
  `all_of_this_is_in_that` (the common measure is the device's one, or is
  this, by `no_computable_difference_between`);
  `has_one_in_common_with_every_number_but_itself` (with any number, one
  or the other); `has_more_than_one_in_common_with_itself`; `is_a_prime`,
  the two together. `for_one_the_two_are_one_and_the_same` (for the
  device's one the two alternatives are one proposition, by `rfl`, no
  axiom); `one_passes_with_every_other_number_and_fails_with_itself`;
  `one_is_not_a_prime`; `three_is_a_prime`; `four_is_not_a_prime` and
  `nothing_is_not_a_prime` (each asked about two). `propext` and
  `Quot.sound`, or less; controls (for three the two alternatives the same
  by `rfl`; one with more than one in common with itself; four and two
  with only one in common) were refused. Say with it: the wording is
  Claude's reading of the author's sentence; "every number less than
  itself", which Claude said first, would pass nothing as a prime with no
  number to ask, and was dropped for "with any number, one in common or
  all of itself"; no theorem says this is Lean's or Mathlib's prime, and
  none could in the episode, which has no such primitive; no theorem
  names covariant or contravariant. Names and margins are Claude's.
- Repetition put on the primes, in scratch only (7 December 2026;
  `claude/device-primes-with-repetition-scratch-2026-12-07.lean`, on top
  of the scratch gcd and prime; nothing is in the episode). The author:
  "now, put repetition on it and you finish your objection to the
  primes." `every_one_is_a_prime` (a tape of Lengths, each a prime);
  `with_repetition_put_on` (one, and then
  `is_a_place_holder_meaning_repetition` with each Length on the tape in
  turn, nothing in the second seat);
  `what_is_first_to_go_into_it_is_a_prime`;
  `with_patience_something_is_first_to_go_into_it`;
  `every_number_is_primes_with_repetition_put_on_them` (for any
  `x_squared` and any Length the compiler knows of, some tape of primes
  with repetition put on it is that length and nothing);
  `two_and_two_and_three_with_repetition_put_on_them_is_twelve`;
  `a_tape_with_one_on_it_is_not_all_primes`. `propext` and `Quot.sound`
  (`propext` alone for twelve); controls (thirteen; a tape with one on it
  passing) were refused. Say with it: the reading of "put repetition on
  it" as this fold is Claude's; it is that a tape exists, not that there
  is only one, and unique factorization still wants Euclid's lemma; the
  tape is found in the proof by trying two, three and so on with Lean's
  `%`, not by running Euclid's step down a tape, and it is not computed
  by a definition; with nothing in the second seat the placeholder is
  plain multiplication and `x_squared` never enters. Names and margins
  are Claude's.
- The author, of the scratch theorem that a tape of primes exists
  (7 December 2026; declared; relay, do not gloss): "one interpretation of
  the tape is this. this just says there exists a way to differentiate
  this and lean calls it one_of_my_names." Beside it, Claude's and not
  run: the tape to its number is a function (`with_repetition_put_on`),
  so a tape comes to one number; the number to its tape is not one, since
  only that some tape exists is shown; the proof holds a particular tape
  and bills no choice, but the statement is an `∃` in `Prop` and hands
  none out; every name in it can be replaced and it holds as before.
- The division algorithm on the device (7 December 2026; first in
  scratch, `claude/device-division-algorithm-scratch-2026-12-07.lean`,
  then, at the author's word "Yes, move it in", in Episode 13 at the end
  of `euclid_writes_it_down`; the file before is
  `tmp/Episode13-before-the-division-algorithm-2026-12-07.lean`). The
  installed file compiled in a scratch copy through the end of that
  section with no error; the rest of the file was not compiled. The
  author (declared): "the prime is last,
  because we show that there is only one box at some point. between here
  and there i think we need to walk through quot.sound. so, let's see if
  we can get the division algorithm next". The device already divides:
  the opening's `draw_the_conclusion` and `integer_part` (the author's,
  with the parameter `convergence_criteria`; the printed number's
  `the_whole_of_the_sum` is an `integer_part`). No new division is
  defined. New: `with_patience_the_conclusion_drawn_is_as_often_as_it_goes`;
  `the_integer_part_is_the_one_lean_keeps` (its length is Lean's `/` of
  the two lengths, the unit of nothing included); `what_is_left_of`
  (`some_value - integer_part some_value the_unit_integer *
  the_unit_integer`); `what_is_left_is_what_euclid_had_left_over` (it
  reads as `what_is_left_over`); `the_division_algorithm` (with a unit the
  compiler knows of, the value is the integer part by the unit and what
  is left, by `no_computable_difference_between`, and what is left is
  less than the unit by the device's `<`);
  `on_the_device_it_goes_only_one_way`;
  `on_the_device_two_leave_the_same_at_the_radius` (it joins the device's
  remainder to `is_a_place_holder_meaning_radius`);
  `seventeen_by_five_is_three_and_two_left` by `decide`. `propext` and
  `Quot.sound` (`propext` alone for seventeen); controls (four times;
  twice and seven left) were refused, in scratch and again on the
  installed file. Say with it: the same and the less are the
  device's (`no_computable_difference_between`, `<`), read by
  `compute_the_length_of`; the proofs lean on Lean's `Nat.div_eq_sub_div`
  and the section's own `it_goes_only_one_way`; it is on Lengths, not on
  the integers. Names and margins are Claude's.
- The author's file as of 13:41 on 7 December 2026 (read, not asked
  about): the rename of `godel_got_dunked_on` to `godel_assumed` is
  finished; `what_if_godel_assumed_too_much?` is gone; and
  `with_patience_two_more_make_a_measure_of_both` is back on Lean's `Nat`
  by `induction patience`, as it was before the three entries above
  ("Patience is a Natural", "The count is a tape", "The facts are
  carried"). `how_many_ones`, `as_much_patience_as`, the three tape lemmas
  and every use of `tapeNumber` are not in Episode 13, and `how_tall` is
  back in the decoding section. Those three entries describe work that is
  in `tmp/` and not in the episode. Do not put it back unless asked. The
  scratch gcd, prime and repetition blocks were compiled against the file
  of 12:58 and have not been compiled against this one.
- The author's rules of 7 December 2026, afternoon (declared; they
  override anything above that conflicts): "NO MORE NAT ... ONLY List
  FACT", because it "DEMONSTRATES THE ... DEVICE"; "HAVE WE PROVED THE
  EXISTENCE OF THE NATURAL NUMBERS ... NO! WE HAVE DEMONSTRATED
  ISOMORPHISM"; "the whole ... point is to use the device to do the
  entire ... computation"; of the helper, "patience is a Natural", matched
  by its `<=`, with `this_many` and `that_many` Numbers by theirs; "match
  the leq. .zero is 0 if covariant not 0 if contravariant. .succ HAS A
  ... NUMBER ON IT"; ".zero answers variance"; "the knower's bit has to
  get all the way through the device to get here"; "Setoid is not a
  thing, it is an interface"; "the Setoid is the place holder for
  quot.sound"; and the five spots that each want a placeholder: def,
  instance, theorem, structure, class. How to apply: binders and
  witnesses are tapes and the device's types; the same and the less are
  the device's; Lean's `Nat`, `Int`, `/`, `%`, `∣`, `Int.gcd` belong only
  in a separate theorem saying the device's construction is the one Lean
  keeps; and when the author asks how or why, answer and build nothing.
  Claude built in scratch unasked that afternoon and was stopped.
- The placeholder for quotient soundness and the division algorithm
  renamed (7 December 2026, at the author's word; the file before is
  `tmp/Episode13-before-the-place-holder-for-quotient-soundess-2026-12-07.lean`).
  `instance is_a_place_holder_for_quotient_soundess : Setoid Length` (the
  author's name and spelling), its relation
  `no_computable_difference_between`, after that relation's `Decidable`
  instance; above it `is_no_more_than`, `anything_is_no_more_than_itself`
  and `no_more_and_no_more_again_is_no_more`, proved on the cards by
  peeling, with no counts. The instance bills no axiom.
  `the_division_algorithm` is now
  `would_you_believe?_the_division_algoritm_ladies_and_gentlemen!` (the
  author's name and spelling; "this implements mod"), its binders tapes
  (`List FACT`, made Lengths by `the_length_of_the_argument`) and its
  sameness the placeholder's `≈`. `propext` and `Quot.sound`; controls
  (four and five the same; no unit) were refused; the installed file
  compiled through the end of `euclid_writes_it_down` and no further. Say
  with it: the theorem's proof still crosses to Lean's counts
  (`the_trick_to_*`, `Nat.div_eq_sub_div`, `it_goes_only_one_way`), which
  the rule above forbids and which is why it bills `Quot.sound`; the rest
  of that block and the helper on `Nat` are unchanged and also cross. So
  placeholders stand at def, theorem and instance; structure and class
  are open.
- The helper fixed again (7 December 2026, 14:1x; the file before is
  `tmp/Episode13-before-the-helper-fixed-again-2026-12-07.lean`). The
  author: "FIX THIS ... FUNCTION ... I HAVE ASKED 4 TIMES NOW". The
  `Natural`/`Number` helper with the facts carried (the three entries
  "Patience is a Natural", "The count is a tape", "The facts are
  carried") is in Episode 13 again, and its measure is now a `Number`
  (`∃ a_measure : Number`). It compiled in a scratch copy through "(hold
  for applause.)" with `propext` and `Quot.sound`; a control (Lean's `Nat`
  where a `Number` is asked) was refused. Likely cause of its going
  missing, Claude's guess: the author's editor saved an older buffer over
  it; after any edit by Claude the author must reload before saving.
  Still not by the afternoon's rules: `how_many_ones` reads into `Nat`,
  the two more are `Int`, `∣` and `%` are Lean's, and the device's own
  `≤` on `Natural` and `Number` is not used.
- Meanings renamed and parked (12 December 2026, at the author's word,
  "Rename and park"; the author: "Meanings needs to be updated to match
  episode 13 so we can do the solution. card 7 will be the solution, i
  believe." The files before are `tmp/Device-before-rename-and-park-2026-12-12.lean`
  and `tmp/Receipts-before-rename-and-park-2026-12-12.lean`). Both files
  had last been built against Episode 13 of 1 December; against the file of
  12 December, 567 device names were gone. What was done, in three kinds.
  (1) Renames, in both files: `rung01`…`rung38` to `argument01`…,
  `deal_rung` to `monkey_patch`, `the_knower_of_the_experience` to
  `_YOU_THE_READER_`, `THE_GOSPEL` to `published`, `quotient_soundness` to
  `pick_some_meaning` and its five lemmas to `the_meaning_of_addition`,
  `_negation`, `_subtraction`, `_multiplication` and
  `the_integral_meaning_of_a_number`, `by_propositional_extensionality_is_quotient_soundness`
  to `metaphorically_speaking_of_course`, `a_proof_of_quotient_soundness` to
  `is_obviously_an_integer`, `apparent_difference_of_proposed_*` to `the_…`,
  `the_device_orders_the_natural_numbers` to `relying_on_combinatorics`,
  `cromulence_of` to `does_the_compiler_know?`, `these_are_apparently_the_same`
  to `no_reflexive_difference_between`, `dividing_each_term_by_hand` to
  `draw_the_conclusion`. (2) A section at the head of `Device.lean`,
  `what_the_device_dealt_once_and_took_back`, holding verbatim what Episode
  13 defined on 1 December and does not now, under the old names: the
  fencepost and `the_hidden_state_of_things`; `marks_sufficient_for_understanding`
  and `the_planted_polynomial` as abbrevs of `descriptive_marks` and
  `the_planted_values`; the length lemma as `describes_a_natural_number`;
  `two_facts_that_are_true_are_one_fact` (by `propext` where
  `it_s_all_the_same_to_lean` was); `face_down` and its two click theorems;
  `laid_face_down`, `the_two_cards_apart`, `the_step_of_a_turn`, `QED_by_RFL`;
  `the_absurd_product_whatever_the_round_trip` with `do_the_rite_in_wave_numbers`
  and the `rfl` to Episode 12's `the_absurd_product`; the inductive `Formula`
  (moved, not new; the fluid and the two models in `Device.lean` stand on
  it); `what_the_jar_holds`; the arms, `along`, the metric and the source on
  the arms, the pairs of arms, Gauss's `the_curvature_across` and
  `the_contraction_of`; matter on the links (`boom_shakalaka`,
  `the_state_against_itself`, `the_gauged_state`, the two gauge-invariance
  theorems, `the_current_in_the_link`, the vacuum, the two
  `what_multiplies_the_move_of_*`); the knower's triple and its two
  schedules; `there_is_a_root_for`, `a_number_is_distinguished`, its card,
  mark and `the_crossing_of_the_number`; `what_is_kept_of_a_decision` and
  `the_same_is_kept_of_both_decisions`; `more_power_baby!`,
  `the_cromulence_of_the_truth` (now on `does_the_compiler_know?`), the
  sixteen tables, `the_deviation`, `under_the_resolution` with its
  `Decidable`, `an_apparent_product_of_arbitrary_numbers`. (3) Parked, in a
  new file `Meanings/Parked.lean` that nothing imports and no target builds:
  136 declarations (102 theorems) of `Receipts.lean` whose referent the
  author cut from Episode 13 and which the helpers above do not reach: the
  sections `the_processes_constructed`, `the_seam`,
  `twos_carried_and_threes_reached`, `the_variation_of_the_residual`,
  `four_gawks_and_three_closures`, `the_fixed_point_and_both_branches`,
  `the_one_that_goes_out_and_comes_back`, `told_apart_when_there_are_two`,
  `the_residue_is_the_comparison`, `the_four_ways_that_can_be_run`,
  `the_two_variations_matched`, `the_second_variation_stops`,
  `the_last_thirteen_steps_and_the_fencepost`, `at_rest_at_every_depth`, and
  two theorems each out of `the_four_places_of_a_trial` and
  `the_carriers_step_five_times`. `Receipts.lean` keeps 832 declarations
  (500 theorems), `Device.lean` 601. Both compiled with no error and no
  warning; `lake build Meanings.Device` and `lake build Meanings.Receipts`
  completed; the Episode 13 `.olean` was rebuilt first (`lake build
  Measurement.Episode13`, in the background). A sweep of all 2,064
  declarations of the two files finds six that bill `Classical.choice`:
  the three that do so on purpose (`the_first_area_where_a_statement_holds`,
  `a_modulus_from_statements`, `the_gap_is_closed_only_by_a_choice_handed_in`)
  and `the_tape_on_the_clock`, `two_accounts_read_as_the_ratios`,
  `the_value_directly`, which were not looked into; none of the helpers
  added bills it. Controls refused: the frame as eighteen cells; the absurd
  product as the one with no round trip. Say with it: nothing in Episode 13
  was touched; the helpers are the device's own text of 1 December moved,
  not new work, and the parked receipts are true of a device that no longer
  exists, so Card 7's Appendix A must be regenerated from what builds, not
  from the volume of 24 November. The names of the section and the file,
  and the margins, are Claude's.
- Argument 14 (12 December 2026, at the author's word, "install it"; the
  author's name, `ARGUMENT14_it_takes_time_to_perform_computations`;
  Episode 13, in `the_rite` after `ARGUMENT13_the_map_card` and before
  `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-argument14-2026-12-12.lean`). In the pattern of
  arguments 11 to 13: abbrevs projecting the fourteenth rung,
  `a_measured_argument` (the gauge process), `the_clock`, `the_count`,
  `tick` (the gauge's event) and `was_observed_before`; then nine clauses
  by `rfl` and `trivial`: the clock is a superpigeon on the ledger's truth
  carrying a tree of truth; the count is a pigeon on the nowtrino's symbol
  perched on the clock; the clock ticked is the clock; the count ticked is
  a box with the tree before and the tree after, the count and the clock
  under it; ticked twice it changes once more; ticked three times it is
  ticked twice; the clock was observed before the count and the count
  before its tick, and the tick was not observed before the count.
  `propext` only. Controls refused in scratch: the box as its own tick
  after two ticks; the tick observed before the count. The file compiled in
  a scratch copy through the new theorem (1238 lines, no error); the rest
  was not compiled. Say with it: it is the shape and the order of the
  clock, by definition; nothing joins a tick to a heartbeat or a
  nanosecond, which is `your_clock_not_mine` and a measurement; step 14's
  two instance seats are one instance on the first card, so each
  observation is one clause twice. The margin and the abbrev names are
  Claude's. Found on the way: Episode 13's `.olean` had predated arguments
  11 to 13 and was rebuilt (`lake build Measurement.Episode13`);
  `Meanings.Receipts` then rebuilt against it with no error.
- The clock card (12 December 2026, at the author's word, "now install
  argument14"; Episode 13, section `ARGUMENT14_the_clock_card`, after
  `the_pigeon_on_top` and before `what_is_in_the_jar`; the file before is
  `tmp/Episode13-before-the-clock-card-2026-12-12.lean`). `how_many_holes`
  reads a pigeonhole by `a_pigeon_in_every_hole` and
  `lean_counts_the_facts`; `the_clock_ladies_and_gentlemen!`: the clock,
  the count and the count ticked once, twice and three times have one,
  two, three, three and three holes, by `rfl`; `propext`. A control (five
  for the box) was refused. The file compiled in a scratch copy through the
  card; the rest was not compiled. The section's name, the reader's name
  and the margin are Claude's.
- Argument 15 (12 December 2026, at the author's word, "install it"; the
  author's name, `ARGUMENT15_Hamlets_soliloquy_2b_or_not_2b?`; Episode 13,
  in `the_rite` after `ARGUMENT14_it_takes_time_to_perform_computations`
  and before `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-argument15-2026-12-12.lean`). Abbrevs projecting
  the fifteenth rung: `a_gungan_argument` (the meesa process),
  `the_gauge_again`, `the_concept`, `the_life_debt`,
  `is_a_mere_coincidence` (the author's `correllant?`). Ten clauses: the
  gauge is argument 14's; the concept is one bang on truth over a color on
  the nowtrino's symbol and the tree of truth; the life debt leaves a
  color, sends any bang to the concept, puts the concept on the left of a
  superposition and leaves the right; the life debt twice is once; the
  concept is a coincidence with itself; a superposition on truth is a
  coincidence with its sides swapped, for any two jars; the concept is not
  a coincidence with its own color; no color is a coincidence with itself.
  `propext` only. Controls refused in scratch: the concept with its color;
  a color with itself; the life debt leaving a bang. The file compiled in a
  scratch copy through `the_clock_card` (1291 lines, no error); the rest
  was not compiled. Say with it: the coincidence test reads the lid and
  never the sides; which side of a superposition is read is not decided
  here; step 15's two instance seats are one instance on the first card.
  The margin and the abbrev names are Claude's.
- Argument 16 (12 December 2026, at the author's word, "install it"; the
  author's name, `ARGUMENT16_is_it_a_question_of_opposites?`; Episode 13, in
  `the_rite` after `ARGUMENT15_Hamlets_soliloquy_2b_or_not_2b?` and before
  `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-argument16-2026-12-12.lean`). Abbrevs projecting the
  sixteenth rung: `a_source_argument` (the digital process),
  `the_meesa_again`, `the_zero`, `tock` (the digital process's tick),
  `the_one`. Nine clauses by `rfl` and `cases`: the meesa is argument 15's;
  the zero is zero-like on truth over physics on truth over the concept
  banged once more; the one is the zero ticked, and is one-like on `False`
  holding the zero twice; the tick leaves physics; the one ticked is
  zero-like on truth over the zero; ticked twice it is the one; the one is
  not the zero; the zero ticked twice is not the zero. `propext` only.
  Controls refused in scratch: the zero ticked twice as the zero; the one on
  a true lid; the tick settling at the one. The file compiled in a scratch
  copy through `what_is_in_the_jar` (1330 lines, no error); the rest was not
  compiled. Say with it: the one is the first term on the ladder with
  `False` written in by a rung, in the one-like's lid; `the_two_sides_of_it`
  reads a one-like by its two sides and never the lid; zero and one are told
  apart by constructor, the two zeros by what they hold, and no theorem
  names either an opposite. The margin and the abbrev names are Claude's.
- Argument 17 (12 December 2026, at the author's word, "install it"; the
  author's name, `ARGUMENT17_the_equivalation_of_a_partition?`; Episode 13,
  in `the_rite` after `ARGUMENT16_is_it_a_question_of_opposites?` and before
  `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-argument17-2026-12-12.lean`). Abbrevs projecting the
  seventeenth rung: `a_compiled_argument` (the compiled process),
  `the_digital_again`, `the_source`, `the_opcodes`, `run` (the compiled
  process's `execute?`), `reads_the_same_as` (`EXECUTED.output?`). Nine
  clauses by `rfl`, `cases` and a projection: the digital process is
  argument 16's and the source is argument 16; the opcodes are a zero cell
  on truth holding the one over a boot cell on the nowtrino's fact holding
  the zero; run on themselves they are one `one` cell holding the one twice
  and the boot twice; run again they are the two cells back; run on any boot
  cell gives the opcodes; the opcodes read the same as themselves; not the
  same as a bare boot cell; and the one cell does not read the same as
  itself. `propext` only. Controls refused in scratch: the run as its own
  fixed point; the one cell against itself passing; the zero in the top
  cell. The file compiled in a scratch copy through `the_two_sides_of_it`
  (1361 lines, no error); the rest was not compiled. Say with it: `output?`
  compares cells only with their own kind, so the three kinds are the
  partition; inside the one kind the test is Episode 3's order on
  `Equivalation`, which on two one-likes asks for both lids, and argument
  16's one has `False` in its lid, so the last clause is that lid reaching
  the comparison; `execute?` tests the facts with a wildcard and they decide
  nothing; the two `EXECUTED` instances in `output?` are one instance on the
  first card. Whether the partition is the equivalation is the author's.
  The margin and the abbrev names are Claude's.
- Argument 18 (12 December 2026, at the author's word, "Install it"; the
  author's name, `ARGUMENT18_this_stands_for_that`; Episode 13, in `the_rite`
  after `ARGUMENT17_the_equivalation_of_a_partition?` and before
  `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-argument18-2026-12-12.lean`). Abbrevs projecting the
  eighteenth rung: `a_valued_argument` (the mathematical process),
  `the_compiled_again`, `stands_for` (the mapping), `calculate`, `the_monad`,
  `is_less_than` (`VALUE.lt?`). Nine clauses by `rfl`, `cases` and
  projections: the compiled process is argument 17's; the mapping and the
  calculation send every abstraction to itself; the monad is
  `Abstraction.satire_about FACT.Truth`; the monad is less than no
  abstraction and none is less than it; a compile is less than an execute; an
  execute is not less than a compile; two executes are ordered as the
  abstractions under them (`↔ this < that`). `propext` only. Controls refused
  in scratch: the monad as a compile; the mapping wrapping an execute around
  the monad; the monad less than itself. The file compiled in a scratch copy
  through `the_two_sides_of_it` (1396 lines, no error); the rest was not
  compiled. Say with it: the mapping is the identity, as the entry on rung 18
  above already notes against Episode 7's; the two `VALUE` instances in
  `lt?` are one instance on the first card; no theorem joins the monad to a
  Number (`this_means_that` would read it as zero on truth). The margin and
  the abbrev names are Claude's.
- Argument 19 (12 December 2026, at the author's word, "Install as
  ARGUMENT19"; the author's name,
  `ARGUMENT19_the_universal_cromulence_of_addition`, typed `AGRUMENT19` and
  installed as `ARGUMENT19` at the author's choice; the author: "the last one
  before we get to the fold"; Episode 13, in `the_rite` after
  `ARGUMENT18_this_stands_for_that` and before `a_pigeon_in_every_hole`; the
  file before is `tmp/Episode13-before-argument19-2026-12-12.lean`). Abbrevs
  projecting the nineteenth rung: `a_magnified_argument` (the adding
  process), `the_mathematics_again`, `plus`, `the_sum`, `add` (`add?`),
  `whelms` (`MAGNITUDE.whelmed?`). Ten clauses by `rfl` and a projection: the
  mathematical process is argument 18's and `plus` is argument 18; the sum is
  a `Sum.zero` on the nowtrino's fact's truth over the tree on the ledger;
  one add puts the tree in the first seat and a `dt` cell (the device's zero
  over the tree) in the second, the origin underneath; two adds move the
  `dt` to the first seat and put the accumulation (the tree) in the second;
  three adds and both seats are the tree; four adds is three; the origin
  whelms itself; the box whelms the origin; the origin does not whelm the
  box. `propext` only. Controls refused in scratch: the add as its own fixed
  point; the origin whelming a box; the sum starting on a `dt` cell. Left
  out: whether a box whelms itself (needs Area's `≤` on the tree against
  itself; no one-line proof found on the file head). The file compiled in a
  scratch copy through `the_two_sides_of_it` (1427 lines, no error); the
  rest was not compiled. Say with it: the truths `whelms` asks for are
  `true = true`, so only the covariant branch is exercised; nothing says it
  is addition of counts (Episode 3's margin: "It is not possible to add
  arbitrary numbers"); the two `MAGNITUDE` instances in `whelmed?` are one
  instance on the first card; the instance seat is named `universe_id` in
  Episode 9. Cromulence is in the name only. The margin and the abbrev
  names are Claude's.
- Argument 20 (12 December 2026, at the author's word, "install 20"; the
  author's name, `ARGUMENT20_the_high_dimensional_𝔽₁_operator`, typed with
  `\F_1` and set as the glyph `𝔽₁`, which Lean accepts; the author, the same
  day (declared): "argument20 is the one the device doesn't make"; Episode
  13, in `the_rite` after `ARGUMENT19_the_universal_cromulence_of_addition`
  and before `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-argument20-2026-12-12.lean`). Abbrevs projecting the
  twentieth rung: `a_scaled_argument` (the multiplying process),
  `the_adding_again`, `the_total`, `the_product`, `multiply` (`multiply?`),
  `is_orthogonal_to` (`SCALED.orthogonal?`). Eleven clauses by `rfl`,
  `cases` and projections: the adding process is argument 19's and the
  total is one add of its sum; the product is `Product.origin` on the
  nowtrino's fact; multiplied once it is a `one` holding an origin on the
  tree; twice, a `mul` with argument 19's sum injected; three times, a `mul`
  with that sum added once, the previous product underneath; the origin is
  orthogonal to every product; the one is not orthogonal to itself; the
  second turn is orthogonal to the third; the one is not orthogonal to the
  second turn; the fourth turn is not the third. `propext` only. Controls
  refused in scratch: the product as the one-step term; the one orthogonal
  to itself; the second turn as the first. The file compiled in a scratch
  copy through `the_two_sides_of_it` (1461 lines, no error); the rest was
  not compiled. Found on the way, on the file head and not yet a theorem:
  `another_symbol_for_RFL_is = FACT.Truth` by `rfl`, so the nowtrino's fact
  is the ledger. Say with it: the rung sets the product to the seed and
  never calls `multiply?`, so what is "made" is a constructor and the
  engine runs only when a reader turns it; the step's name says duplicate
  and the body hands down one adding process; `multiply?` does not settle;
  the two `SCALED` instances are one instance on the first card; no theorem
  names a field, a dimension or an operator. The margin and the abbrev
  names are Claude's.
- Argument 21 (12 December 2026, at the author's word, "install the null
  space of truth"; the author's name, `ARGUMENT21_the_null_space_of_truth`,
  chosen over the author's first,
  `ARGUMENT21_a_binary_operation_enumeration_looks_like_a_rational_argument_such_as_godels`,
  after Claude said what the clauses do and do not state; Episode 13, in
  `the_rite` after `ARGUMENT20_the_high_dimensional_𝔽₁_operator` and before
  `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-argument21-2026-12-12.lean`). Abbrevs projecting the
  twenty-first rung: `a_loaded_argument` (the BASIC process),
  `the_subroutine` (`GOSUB`), `the_ten`, `the_span`, `jump` (`jmp?`),
  `is_decoded_by` (`LOAD.decoded?`). Twelve clauses by `rfl`, `cases`,
  `trivial` and `Eq.mp`: the subroutine is argument 20's multiplying process;
  the ten is the tree on the nowtrino's fact and the tree on the ledger (the
  `rfl` found at 20, now stated); the span is `Basis.null_space` on the
  nowtrino's fact; jumped, the span is the span; an origin jumped is a basis
  on truth holding its product and argument 20's seed over the void; a basis
  jumped is its tail; the void is decoded by nothing; the void is `≤` itself,
  every origin and every basis; an origin on `False` is decoded by the void.
  `propext` only. Controls refused in scratch: the void decoding itself; the
  jump landing on an origin; the ten as a `dt` cell. Left out: the
  basis-against-basis case of `decoded?` (needs `Product.le`). The file
  compiled in a scratch copy through `the_two_sides_of_it` (1496 lines, no
  error); the rest was not compiled. Say with it: `decoded?` and `≤` read the
  same term in opposite directions, the third rung running where two
  comparisons disagree (16/17, 20, 21); the only load the void takes is one
  whose proposition is not the truth; no theorem numbers anything or names
  a sentence, so nothing here is Gödel's argument; the two `LOAD` instances
  are one instance on the first card. The author, the same day (declared):
  "the gibbs ringing is going to get louder"; Claude's answer, that the
  disagreement of two readings at one term recurs at more rungs and none
  damps, and that no theorem names a Fourier sum or an overshoot. The
  margin and the abbrev names are Claude's.
- Argument 22 (12 December 2026, at the author's word, "light it up"; no
  name was given, so the name is Claude's from the author's words ("that's
  the label on the jar"), `ARGUMENT22_the_label_on_the_jar`; the author
  (declared): "the jar is labeled with the basis you can use to infer a norm
  from"; and, of the shift, "this is look-ahead backus naur form"; Episode
  13, in `the_rite` after `ARGUMENT21_the_null_space_of_truth` and before
  `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-argument22-2026-12-12.lean`). Abbrevs projecting the
  twenty-second rung: `a_galerkin_argument` (the Jordan process),
  `the_basic_again`, `the_label` (the polynomial), `shift`
  (`scale_and_shift?`), `is_finite_against` (`OF.finite?`). Thirteen clauses
  by `rfl`, `cases` and `trivial`: the BASIC process is argument 21's; the
  label is `Polynomial.monomial` on the nowtrino's truth over the span;
  shifted once it is `factor` on truth holding the span twice with the
  label underneath; shifted twice it is the same; a constant shifts to a
  monomial on its truth over its null space; a factor shifts its look-ahead
  into the current seat and computes a new look-ahead by `jump`; the label
  is finite against itself and against its shift; the label is `≤` itself
  and `≤` its shift; anything is finite against a constant; a constant is
  not finite against the label; two factors on one fact are finite against
  each other whatever is in their seats. `propext` only. Controls refused in
  scratch: the shift as the label; a constant finite against the label; the
  label on an origin. Found on the way: Episode 3's `JordanProcess` lists
  `SOURCE` twice in its instance seats (line 1198), so its projections take
  argument 16 twice. The file compiled in a scratch copy through
  `the_two_sides_of_it` (1533 lines, no error); the rest was not compiled.
  Say with it: `factor f b1 b2 tail` is a parser state (fact, current
  token, one-token look-ahead, input so far), and the shift is shift-only;
  the look-ahead equals the current token because the span jumped is the
  span, which is why it settles in one turn; `finite?` never reads a
  factor's seats and `Polynomial.le` reads both, so the agreement of the two
  readings on the label is an artifact of the void, not of the readings; no
  theorem names a norm, and the device has none. The margin and the abbrev
  names are Claude's.
- Argument 23 (13 December 2026, at the author's word, "install"; the
  author's name, `ARGUMENT23_the_galerkin_method`; Episode 13, in `the_rite`
  after `ARGUMENT22_the_label_on_the_jar` and before `a_pigeon_in_every_hole`;
  the file before is `tmp/Episode13-before-argument23-2026-12-13.lean`).
  Abbrevs projecting the twenty-third rung: `an_arm_waving_argument` (the
  `BULLSHIT`'s arm wave process), `the_jordan_again` (its dunking contest),
  `the_guess`, `reticulate` (`reticulate?`), `interpolates`
  (`BULLSHIT.interpolate?`). Twelve clauses by `rfl`, `trivial` and `id`:
  the Jordan process is argument 22's; the guess is `Spline.observation` on
  the nowtrino's fact's truth; reticulated once it is a knot on that truth
  holding argument 22's label over the guess; twice is once; any knot
  reticulated keeps its fact and polynomial and puts the guess underneath;
  any interpolant reticulated moves what was out to in, puts the label out
  and the guess underneath; the guess interpolates itself and its knot; the
  knot does not interpolate the guess; the knot interpolates itself; by
  Episode 3's `Spline.le` the guess is under its knot and the knot is not
  under the guess. `propext` only. Controls refused in scratch: the knot
  interpolating the guess; the reticulation reaching an interpolant; the
  guess as a knot. The file compiled in a scratch copy through
  `the_two_sides_of_it` (1567 lines, no error); the rest was not compiled.
  Say with it: the Galerkin method is in the name only, since no theorem
  names a weak form, a trial space or a residual; the reticulation stops at
  the knot, Episode 3's "first variation", and never makes an interpolant
  from the guess; the one-way clauses are Episode 4's fold ("first, fold a
  corner") and Episode 3's refusal of retrocausality, by cases on the
  constructors; the guess is handed in as a constructor, which the author
  and Claude read, in conversation and not in the Lean, as Kantorovich's
  ball assumed. The abbrev names and the margin are Claude's.
- Argument 24 (13 December 2026, at the author's word, "install 24"; the
  author's name, `ARGUMENT24_the_stationary_assumption`; Episode 13, in
  `the_rite` after `ARGUMENT23_the_galerkin_method` and before
  `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-argument24-2026-12-13.lean`). Abbrevs projecting the
  twenty-fourth rung: `a_crusading_argument` (the `PROPAGANDA`'s questions,
  a `CrusadeProcess`), `the_arm_wave_again`, `the_dogma`, `gate_keep`
  (`gate_keep?`), `is_red_pilled` (`red_pilled?`). Eleven clauses by `rfl`,
  `injection` and projections: the arm wave is argument 23's; the dogma is
  `Diatribe.speculation` on the nowtrino's fact's truth holding argument
  23's guess over a religion on the first card's symbol's truth; gate-kept
  once it is the speculation with itself where the religion was; twice is
  once; gate-kept it is not the dogma; a religion gate-kept is itself; any
  speculation or rant gate-kept has the dogma in its last seat; the dogma
  is red-pilled; a religion on `False` is not; a speculation is red-pilled
  iff its lid holds. `propext` only. Controls refused in scratch: the
  gate-keep as the identity on the dogma; a religion on `False` red-pilled;
  the gate-keep reaching a rant. The file compiled in a scratch copy through
  `the_two_sides_of_it` (1604 lines, no error); the rest was not compiled.
  Say with it: "stationary" is in the name only, since no theorem names an
  action or a variation, and the fixed point is the gate-keep's;
  `red_pilled?` reads the lid card and never the spline or the tail, so
  argument 23's guess sits in the dogma unread (Episode 4's margin: "the 3
  card monte flop"); the author, the same day (declared): the rungs "will
  never join, only click; the only join is the sequential causal law this
  -> that". In scratch, not in the episode, Episode 8's readers were run on
  what rungs 14 to 24 make and set beside Episode 8's census (`#reduce`, no
  theorem): the rung's first turn reads Episode 8's number at 14, 16, 19,
  20 and 22; one short at 15, 17 and 24; two short at 23; 18 and 21 never
  leave their seed; 16's `the_one` reads five. The numbers are not
  explained. The abbrev names and the margin are Claude's.
- Argument 25 (13 December 2026, at the author's word, "install"; the
  author's name, `ARGUMENT25_the_rite_of_the_inferred_norm`; Episode 13, in
  `the_rite` after `ARGUMENT24_the_stationary_assumption` and before
  `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-argument25-2026-12-13.lean`). Abbrevs projecting the
  twenty-fifth rung: `an_initiated_argument` (the `ACOLYTE`'s `euclid`, an
  `InitiationProcess`), `the_axioms`, `the_sacred_texts`, `initiate`,
  `passes_judgement_day` (`judgement_day?`). Twelve clauses by `rfl`,
  `Cult.noConfusion` and projections: the axioms are argument 24's crusade;
  the texts are `Cult.pythagoras` on the nowtrino's fact's truth holding
  argument 24's dogma over an inside joke on the first card's symbol's
  truth; initiated once they are `Cult.triangles` with the nowtrino's truth
  on the lid, the dogma, the nowtrino's fact, that inside joke and a second
  inside joke on the lid that went in; twice is once; initiated they are
  not the texts; any inside joke initiated is a Pythagoras on it holding
  the dogma over the texts; any Pythagoras initiated is a triangles with
  the nowtrino's truth written over its lid; any triangles initiated is
  itself; the texts and their initiation pass judgement day; an inside joke
  on `False` does not; a triangles passes iff its lid holds. `propext`
  only. Controls refused in scratch: initiate as the identity on the texts;
  an inside joke on `False` passing; the initiated texts reading four by
  Episode 8's `Cult.name` (they read three; Episode 8's own
  `newtons_train_of_thought` reads four). The file compiled in a scratch
  copy through `the_two_sides_of_it` (1643 lines, no error); the rest was
  not compiled. Say with it: unlike 23 and 24 the turn reaches the top
  constructor in one step and the fixed point is the top ("There is only 1
  triangle"); the Pythagoras case is the one turn from 14 to 25 that writes
  the nowtrino's truth over the lid handed in, and on the texts the two are
  one term; "norm" is in the name only, since no theorem names a norm, a
  distance or the triangle inequality. The abbrev names and the margin are
  Claude's.
- Arguments 26 to 36 (13 December 2026, at the author's word: "walk the
  arguments out one at a time and install them. i will worry about the
  names once i see everything. go all the way to 36"; Episode 13, in
  `the_rite` after `ARGUMENT25_the_rite_of_the_inferred_norm` and before
  `a_pigeon_in_every_hole`; the file before each is
  `tmp/Episode13-before-ARGUMENTnn_…-2026-12-13.lean`, eleven backups).
  Each is in the pattern of 14 to 25: abbrevs projecting the rung, one
  theorem of clauses by `rfl`, `noConfusion`, `injection`, `Iff.rfl` and,
  where an order is well-founded, `show … ; unfold …; exact` on the
  constructor-visible terms. Names: 26 to 31 are the author's readings of
  the day before, as given (`ARGUMENT26_rational_roots_of_cyclic_processes`,
  `ARGUMENT27_polynomial_construction`, `ARGUMENT28_lipschitz_continuity`,
  `ARGUMENT29_hilbert_spaces_are_a_circular_logic`,
  `ARGUMENT30_going_the_distance`, `ARGUMENT31_the_first_time_variation`);
  32 to 36 had none and are Claude's, from the author's own field names and
  margins (`ARGUMENT32_the_bullshit_meter`,
  `ARGUMENT33_the_convergence_criteria`, `ARGUMENT34_up_and_to_the_right`,
  `ARGUMENT35_the_dragon_eats_its_tail`,
  `ARGUMENT36_the_constant_is_at_least_true`); the author said the names
  wait. All abbrev names and margins are Claude's. Axioms: 26 `propext`
  only; 27 to 36 `propext` and `Quot.sound` (the orders on Knowledge,
  Gospel, Truth, Variation, SpaceTimePath, YarnTheory and Bullshit are by
  well-founded recursion, so their equation lemmas bill `Quot.sound`). The
  installed file compiled in a scratch copy through `the_two_sides_of_it`
  after each install (2220 lines after 36, no error); the rest of the file
  was not compiled. What each says, in one line, with its controls (every
  one refused in scratch unless noted):
  - 26, SCIENTIFIC: Galileo is argument 25's one triangle; a hypothesis on
    it, a theory on it over a repeatable; `touch_the_stove` puts the
    hypothesis underneath and is fixed in one; `is_predictable_from` reads
    the lid. Controls: touch as identity; a repeatable on `False`
    predictable; the theory reading three (reads two, Episode 8's count).
  - 27, TRUTH: the knowledge is a ledger on the truth over Jar Jar;
    `learn` puts the ledger underneath, fixed in one, and is not the
    identity; the ledger is `≤` what it learns and not back;
    `matters_in_the_long_run` (b ≤ a from a ≤ b) one way only. Controls:
    learn as identity; the learned under the ledger; reading three.
  - 28, WITNESSED: the literature is a proof on the truth; `pray` makes it
    understood with the knowledge, the proof underneath, fixed in one; the
    proof is under the understanding and not back; `mean_the_same` one
    way. Controls: pray as identity; the experiment under the literature;
    reading three (reads two, Episode 8's count).
  - 29, REAL: reality is `logically` the truth; `observe` puts the
    literature in front and reality underneath and, for every Truth, is
    fixed after one; reality is under the doubt and not back;
    `is_metaphysical` (two instance seats, each b ≤ a from a ≤ b) one way.
    Controls: observe as identity; the doubt under reality; reading three
    (reads two, Episode 8's count).
  - 30, LOCAL: `the_ball` is the doubt back under reality, and the device
    refuses it (`¬ the_ball`); `Du` is a Gateaux on the experiment with
    the ball for its direction and the Newton underneath; `transmute`
    makes a Fréchet, then a Gateaux, and sends nothing to itself
    (constructor changes every turn); `experience` is `≤` in two seats:
    the Newton under itself, `Du` under the Newton (since the ball is
    false), not back. Controls: the ball holds; two transmutes settling;
    `Du` reading three (reads two). Say with it: whether two transmutes
    return `Du` is not stated, since under `propext` the Prop seats may be
    equal; "never the same twice" is only by constructor.
  - 31, UNIVERSAL: once around is a white hole on the ledger over
    Einstein; the stop after is twice around, a geodesic pointed at the
    destination; the stop after that turns the geodesic back on itself;
    then it stays (fixed on the third); a white hole on a false fact falls
    into the black hole; `lake_build` holds of any two paths (the ledger
    is the nowtrino's fact, twice). Controls: twice as once; settling at
    once; twice around reading three (reads four, Episode 8's
    `the_nowtrino_path` count; once around reads two).
  - 32, LOGICAL: the meter is argument 31's train of thought; after some
    time is twice around; Newton's yarn is fibers on the first card with
    once and twice around, the build between, the main line underneath;
    `weave` puts twice around in both seats, then the truth in both, then
    stays (fixed on the second); a false fibers weaves to fabric;
    `is_logical` is `≤` twice: the main line under itself and under the
    yarn, not back. Controls: weave as identity; the yarn under the main
    line; reading three (reads two).
  - 33, HALTED: the stamina is argument 32's feelings (by `rfl`, the two
    ledgers being one fact); Trilinos is 32's `microsoft_basic` and is
    `Calibration.EKG.executed`; the analysis is a `transform` of the truth
    by whether the yarn is logical with its weave, `Area` and its lift, a
    `load` of the truth underneath; one `teraFLOPs` makes a `boolean`
    with the nowtrino's truth written in; `has_halted` reads the first
    card of the program. Controls: one flop as identity; a load of `False`
    halted. Not stated: the second flop, which asks the EKG's
    `outgrown?` of the program.
  - 34, MEASURED: the description is 33's paper; the measurement is a zero
    on the first card; the heartbeats start at the origin on the ledger
    with nothing counted; `superconverge` makes a distance, then a speed,
    then stays; `is_bounded` is `≤` three times: the origin under
    anything, a distance under the origin too (Episode 5's second arm), a
    speed under nothing before it. Controls: settling at once; a speed
    bounded by the origin; reading three (origin reads none, distance one,
    speed one). Say with it: the speed's eighth seat is the heartbeats,
    not the distance, so Episode 8's two is not reached.
  - 35, COMPILED: the jibberish is methodology on the ledger with the
    nowtrino's fact over an introduction on the first card; `emit` makes
    results with the truth written in, then an introduction on the ledger,
    then methodology with the whole tape underneath: a cycle of three in
    the constructor that never returns to the tape; `found_a_bug` is `≤`
    twice on Episode 5's preprint order (an introduction under anything,
    methodology under results, not back). Controls: three emits as the
    tape; results under methodology. Reads: the tape two, three emits
    three (Episode 8's `the_satire` count).
  - 36, A_TRUTH_ABOUT: `TRUE` is a zero on the nowtrino's fact; the
    reader's constant is a one on the first card with the page number
    (`strain`), the demonstration twice and a zero underneath;
    `the_constant` is `gawk_at` a zero on the first card: a one on the
    nowtrino's fact with the page, the proof, the jibberish and the
    reader's constant underneath, and the same for any zero;
    `raw_output` is the reader's constant gawked at: a `rest_call`, the
    page against itself, with `total_pages` (not stated) and the reader's
    constant underneath; `TRUE ≤ the_constant`, not back, and `<`;
    `obfusplained` is `none` on two zeros and `some (TRUE < the_constant)`
    on `TRUE` and the constant. Controls: the constant under `TRUE`;
    the raw output reading six. Reads: `TRUE` one, the constant three, the
    raw output five, which is Episode 8's
    `the_most_basic_of_conclusions` count; Claude first guessed six and
    wrote five as the control, and it passed.
  Say with all of it: these are the shapes and the orders of the rungs by
  definition; nothing is a norm, a distance, a Lipschitz constant, a
  Hilbert space or a Taylor series except in the names, and no theorem
  names one; the clicks between rungs are the handing-down clauses (each
  rung's first field is the previous rung), as the author said: "never
  join, only click." The clock card is still out of order (section
  `ARGUMENT14_the_clock_card` after `a_pigeon_in_every_hole`, which could
  move up below `the_number_on_the_area`); not moved. Nothing committed.
- Argument 37 (13 December 2026, at the author's word, "Install it", after
  "i believe you need to show that these click for all 4 possibilities and
  that closes the proof"; the name is Claude's,
  `ARGUMENT37_the_knower_clicks_all_four_ways`; Episode 13, in `the_rite`
  after `ARGUMENT36_the_constant_is_at_least_true` and before
  `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-ARGUMENT37_the_knower_clicks_all_four_ways-2026-12-13.lean`;
  the draft and its controls are also in
  `claude/argument37-draft-2026-12-13.lean` and
  `claude/argument37-controls-2026-12-13.lean`). Abbrevs projecting the
  knower's rung handed two statements (`_YOU_THE_KNOWERS_understanding`):
  `a_knowing_argument`, `the_knowers_conclusion` (`your_conclusion`),
  `the_knowers_inference` (`α`), `the_knower_clicks` (`inferred?`),
  `the_constant_the_reader_figured_out`
  (`what_the_reader_figured_out.a_constant`),
  `the_constant_the_reader_gawked_at` and `the_SAME_fact`
  (`FACT.SAME` on `what_the_reader_figured_out`, universes `.{0,0,0,0}`).
  Nine clauses: the conclusion is a `different` closure on the first card's
  symbol, the pair, and `some` of the first statement; the inference is an
  `inferred` closure on the ledger, the nowtrino's fact, the pair, `some` of
  the second, over a `different` closure on the SAME fact and the pair with
  `some` of the constant being under its gawk; the constant is strictly under
  its gawk; the first card's truth is the SAME fact's truth (by
  `apparently_true_facts`, `propext`); `implying_implication` on two `some`s
  is the implication, by `rfl`, and is refused for True then False; the
  knower clicks for any two statements, and so for all four pairs of True
  and False; the inference is not under the conclusion for False then True.
  `propext` and `Quot.sound` (`Closure.le` is by well-founded recursion).
  Controls refused in scratch: the short way for True then False; the gawk
  under the constant; the click back the other way. The installed file
  compiled in a scratch copy through `the_two_sides_of_it` (3190 lines
  before the cut, no error); the rest was not compiled. Say with it: the
  click holds by the closure order's second way, through the named
  constant, and not by the first statement implying the second, so it does
  not depend on which two statements are handed in; what it rests on is the
  reader's fact that the two differences are the same and the strict order
  of the constant under its gawk; the way back is refused. Corrected on the
  way: the pair in step 37 is `what_the_reader_figured_out`'s constant and
  that constant gawked at, not argument 36's `raw_output` (a reader's note
  the author pasted said so; checked against Episode 9). Step 38 takes
  argument 36 and `the_quartic` directly and spins the gawk once per
  successor; it is not drafted. The author's "that closes the proof" is the
  author's; Lean says the click for all four pairs and the refusal back.
  The margin and the abbrev names are Claude's.
  The author, after the install (declared; relay, do not gloss): "(a x b) x
  c x (d x e) requires 4 machines to get right. this is the fourth"; "you
  can make this now as a machine of 4, another machine of 4, and the
  knower's bit"; "the four machines are the binary operators"; "and the
  memoized input-output on the remaining description". Beside it, Claude's
  reading and not the author's: step 38 takes argument 36 and `the_quartic`
  only, so the knower's bit does not reach it; its constant is the gawk
  spun once for the zero and once for each of the quartic's thirteen ones
  (`bent_card = 13`, Episode 12, by `decide`), each gawk after the first a
  `rest_call` holding two preprints, its own statement and two Bullshits,
  which `you_ve_officially_been_pimped` reads as pair, single, pair; Episode
  9's own margin on the spin is "the completed pass's output, re-read" and
  "gawk at the last gawk". Argument 38 is not drafted.
- Argument 38 (13 December 2026, at the author's word, "install it", after
  "draft it"; the name is Claude's,
  `ARGUMENT38_the_reader_gawks_at_the_last_gawk`; Episode 13, in `the_rite`
  after `ARGUMENT37_the_knower_clicks_all_four_ways` and before
  `a_pigeon_in_every_hole`; the file before is
  `tmp/Episode13-before-ARGUMENT38_the_reader_gawks_at_the_last_gawk-2026-12-13.lean`;
  the draft and its controls are also in
  `claude/argument38-draft-2026-12-13.lean` and
  `claude/argument38-controls-2026-12-13.lean`). Abbrevs projecting
  argument 38 and the reader on it: `the_reader_again`, `the_book_again`,
  `the_page_the_reader_is_on`, `total_pages_again`, `the_last_pass_re_read`,
  `believe_it_or_not`, `gawk_again`, `TRUE_again`, `the_spun_constant`,
  `the_spun_constant_is_at_least_true`, `raw_output_again`, and `spin :
  Number → Bullshit`, Episode 9's `Number.rec` written out (gawk at a zero
  on argument01's fact; gawk at the spin under a one). Fourteen clauses by
  `rfl`, the field, cases on the fact's click and `noConfusion`: the book is
  argument 35's truth about the world; the page is `the_quartic`; the proof
  in hand is the demonstration emitted once; the constant re-read is
  argument 36's constant; TRUE is argument 36's TRUE; the constant is the
  spin on the quartic; the spin's two equations; the gawk at any zero is a
  `one` on the nowtrino's fact, the quartic, the proof, the jibberish and
  36's constant; the gawk at that is a `rest_call` with the quartic against
  itself, `total_pages_again`, and 36's constant twice; the raw output is
  the gawk at 36's constant; a zero is under every gawk; TRUE is under the
  spun constant; the spun constant is not TRUE. `propext` and `Quot.sound`.
  Controls refused in scratch: the spin standing still on a one; the gawk
  under the zero; the page as the strain. The installed file compiled in a
  scratch copy through `the_two_sides_of_it` (3251 lines before the cut, no
  error); the rest was not compiled. Say with it: step 38 takes argument 36
  and `the_quartic` only, so no clause can mention the knower's bit; the
  quartic has thirteen ones (`bent_card = 13`), so the spun constant is
  fourteen gawks from zero, and Lean reduced it to its head constructor for
  the last clause without trouble; the spin's value at the quartic is
  stated by its two equations and never unrolled (the rule against the
  concrete scale by `rfl`). Of the author's question, "do you see that you
  are doing the arbitrary 5 operator logical term with three operations
  defined by the source, the last one inferred by lean to give the ability
  for both terms to be true, independent of the knower's bit, the last one"
  (declared): Claude's answer, which stands, is that the click of 37 runs
  through the SAME fact, whose truth is an equality of two quotient classes
  discharged by `Quot.sound` from a `decide` (`apparently_true_facts`) and
  independent of both slips, and that the three source conjuncts of the
  long way are the two Bullshit orders and the truth equality, with the
  slip's implication the fourth; no theorem counts five. Arguments 14 to
  38 are now installed; the ladder's last two rungs have theorems of their
  own. The margin and the abbrev names are Claude's. Nothing committed.
- The one way said as a truth (13 December 2026, at the author's word,
  "Install it", after "you should be able to build a Quot.sound now that
  only depends on propext"; Episode 13, right after `apparently_true_facts`;
  the file before is
  `tmp/Episode13-before-one-way-said-as-a-truth-2026-12-13.lean`).
  `one_way_said_as_a_truth`: the total bullshit of the proposed covariance
  difference under that of the contravariance difference is a proposition
  equal to `True`, by `propext` and the ruler; `the_way_back_is_refused`:
  the other order does not hold. Both bill `propext` only (the ruler bills
  `propext` only). A control (the way back as a truth equal to `True`) was
  refused. The installed file compiled in a scratch copy through
  `the_two_sides_of_it`; the rest was not compiled. Say with it, all read
  in scratch: `Quot.sound` itself cannot be built from `propext` (`funext`
  bills `Quot.sound`); the two differences read as lengths are nothing and
  thirteen, so `apparently_true_facts` glues the two quotient classes from
  a one-way order, which `Quot.sound` permits since it asks nothing of
  symmetry, and a twin on `propext` can say the one way is true but not
  that the two are the same; argument 37's click still bills `Quot.sound`
  through the closure order's well-founded recursion. The thirteen is the
  bent card's count; not read further. Names and the margin are Claude's.
  The author, the same minute (declared): "i believe you can prove that it
  is its own carrier at this point"; nothing built for it.
- Its own carrier (13 December 2026, at the author's word, "Install it",
  after "i believe you can prove that it is its own carrier at this point"
  and "Draft it"; Episode 13, at the head of section
  `you_the_reader_figures_out_the_key`, after its `open` line, since
  `the_first_card` is only open there; the file before is
  `tmp/Episode13-before-its-own-carrier-2026-12-13.lean`; the draft and its
  controls are also in `claude/its-own-carrier-draft-2026-12-13.lean` and
  `claude/its-own-carrier-controls-2026-12-13.lean`). `the_one_way_as_a_fact`
  (truth the covariance difference under the contravariance difference,
  click the ruler's); `the_one_way_dealt_as_a_card` (that fact with its own
  zero); `two_facts_with_one_truth_are_one_fact` (no axiom; a click has one
  inhabitant); `the_one_way_is_the_truth` (it is `FACT.Truth`, `propext`);
  `it_is_its_own_carrier` (the card is `the_first_card`, `propext`).
  Controls refused: the way back as a fact; the card with a one on it as
  the first card; a false fact as the Truth. The installed file compiled in
  a scratch copy through `the_two_sides_of_it`; the rest was not compiled.
  Say with it: the lemma is general, so under `propext` every true fact is
  `FACT.Truth` (`Meanings/Device.lean` has the same as
  `two_facts_that_are_true_are_one_fact`), and "its own carrier" is the
  one way, being true, dealt on the card the ladder was dealt on; the name
  `it_is_its_own_carrier` is the author's phrase, the rest and the margin
  are Claude's. Nothing committed.
- The whole of Episode 13 compiled (13 December 2026, at the author's word,
  "Compile it"): `lake env lean -M 1500 -DautoImplicit=false` on the file
  with md5 `c6bb6d6fcd179326dda4e4bae98a994a` (3283 lines, arguments 26 to
  38, the one way, the carrier), in the background with the kill timer,
  exit 0, no error. It printed the number, the three readings
  (nanoseconds a heartbeat 30.03, 30.80, 35.46; extrapolated 29.88; a
  measurement, one run), the 42, and the two ending bills, `propext` each.
  The `.olean` was not rebuilt (`lake build Measurement.Episode13` not run),
  so `Meanings.Receipts` and `Meanings.Device` have not been checked against
  today's file. Nothing committed.
- The author, after the compile (13 December 2026; declared; relay, do not
  gloss): "this one description describes at least 3 turing machines doing
  3 different things. by encoding the fourth bit as anything it doesn't
  describe, seems like we have captured a description of the universe."
  Claude's answer, which stands: three machines can be pointed at in the
  Lean (the reader's spin, which reads its own last output; the knower's
  two closures and the order between them; the ruler, which reads lengths
  and decides), each a function and none a tape; the open seat is the
  knower's two statements, which no clause of 37 constrains and 38 never
  takes; "a description of the universe" is the author's and nothing on the
  device says it.
  Then (declared): "i know the encoding questions: what if there were 4
  dimensions instead of three? what if there were a causal law? we claim we
  describe the causal law leaving the undescribed portion as depending on
  the answer to that question." Beside it, read in the Lean and not the
  author's: the causal law the author named before is "this -> that", and
  on the device the knower's short way is `implying_implication (some a)
  (some b) = (a → b)`, refused for True then False, while the long way
  holds for all four; the undescribed portion is the two statements, the
  seat the click leaves open. No theorem names a dimension; Episode 12 has
  `the_dimensions_of_universe = 5` by `rfl`, and the "three" and "four" of
  the questions are the author's.
  The author corrected the question (declared): "Four dimensions instead of
  five? this is the upper bound on the number of dimensions." Beside it, in
  the Lean: `the_dimensions_of_universe` is Episode 8's
  `the_coordinate_system.gauss.length`, the yarn reader's count of the
  coordinate system, and `the_frame_is_five` (Episode 12) says it is five
  by `rfl`; it is a count of a reading, and no theorem says it is a bound,
  upper or otherwise. That five is the upper bound is the author's.
  Then (declared): "this is the inductive growth just after. this is the 4
  step fencepost that sits inside the 5 step." Beside it, in the Lean and
  not the author's: Episode 8's `the_fencepost_bug` is the length of the
  equivalation reading of `carefully_chosen_variable_names`, and
  `α_projects_to_the_fencepost` says the α of once around the orbit reads
  that length; Episode 12's `the_quartic_is_one_past_the_card` says the
  quartic is one longer than the bent card, and so argument 38's spin is
  one gawk more than the ones on the page; argument 37's click is stated
  for the four pairs. Which of these is "the 4 step fencepost inside the 5
  step" the author did not say, and Claude did not pick.
- THEOREM15 (13 December 2026, at the author's word, "fixed this write it
  an install", after "i believe this is
  THEOREM15_the_argument_is_consistent_with_rfl" and "we now need to tie
  what we just did into color on the jar"; the author's name; Episode 13,
  right after the author's `THEOREM14_the_clock_ladies_and_gentlemen!`
  (the clock card theorem renamed by the author, its section wrapper gone)
  and before `what_is_in_the_jar`; the file before is
  `tmp/Episode13-before-THEOREM15-2026-12-13.lean`). Four clauses on
  `Jar.color`: the jar colored with the truth over the covariance
  difference is under the jar colored with the truth over the
  contravariance difference; not back; the jar colored with
  `the_one_way_as_a_fact` over the contravariance difference is the jar
  colored with the truth over it (by `the_one_way_is_the_truth`); and the
  two jars colored with the one way are ordered the same way. The area
  order is `Area.le` on a tree against a `dt`, by `show … unfold Area.le`,
  so the theorem bills `propext` and `Quot.sound` (Episode 2's `Area.le` is
  by well-founded recursion); the two truths and the color equality are
  `rfl` and `propext`. Controls refused in scratch: the way back on the
  jars; a false color under the truth. Probed and not claimed: whether the
  number on the jar colored over the contravariance difference is the
  quartic, or has its length; neither `rfl` nor `decide` settled it. The
  installed file compiled in a scratch copy through `the_two_sides_of_it`;
  the rest was not compiled. Say with it: "consistent with rfl" is the
  author's; the color order on two colors is a plain match and the two
  truths reduce, but the area order underneath is well-founded and does
  not, which is where `Quot.sound` enters. The margin is Claude's.
- The jars read like the clock (13 December 2026, at the author's word,
  "build the list [jar, jar, jar, jar, jar].... like in 14"; Episode 13,
  after `THEOREM15_the_argument_is_consistent_with_rfl` and before
  `what_is_in_the_jar`; the file before is
  `tmp/Episode13-before-the-jars-2026-12-13.lean`). `how_many_facts_in_the_jar`
  reads a jar by Episode 8's `Jar.classify` and its length;
  `THEOREM15_the_jars_ladies_and_gentlemen!` (the name is Claude's, in the
  pattern of the author's THEOREM14; the author may renumber): the
  concept's color, the concept, and the life debt owed once, twice and
  three times read one, two, three, three, three, by `rfl`; `propext`. A
  control (four for the third debt) was refused. Probed and true in
  scratch, not installed: the three colored jars of THEOREM15 classify as
  the truth, the truth and the one-way fact. The installed file compiled in
  a scratch copy through `the_two_sides_of_it`; the rest was not compiled.
  Say with it: the counts are the same five as the clock's, by the same
  shape (a seed, one step that is fixed in one, read by Episode 8's
  reader); which five jars make the list was Claude's choice, since the
  author named none. The margin is Claude's.
- The pairs in the jars (13 December 2026, at the author's word, "Install
  it", after "Jar -> Rational -> list of pairs of numbers" with
  `the_number_on_the_jar` pasted; Episode 13, after `the_number_on_the_jar`
  and before `the_two_sides_of_it`; the file before is
  `tmp/Episode13-before-the-pairs-in-the-jars-2026-12-13.lean`; draft and
  controls also in `claude/pairs-in-the-jars-draft-2026-12-13.lean` and
  `claude/pairs-in-the-jars-controls-2026-12-13.lean`). `read_as_pairs :
  Rational → List (Natural × Natural)` takes `read_as_a_fraction` at every
  layer; `lean_counts_the_pairs : Jar → List (Nat × Nat)` is
  `what_is_in_the_jar`, then the pairs, each side counted by
  `lean_counts_the_facts`. `THEOREM15_the_pairs_in_the_jars_ladies_and_gentlemen!`
  (Claude's name, the author may renumber), by `rfl`, `propext`: the
  clock-shaped five (the concept's color, the concept, the life debt once,
  twice, three times) read [(1,1)], [(1,0),(1,1)], [(1,0),(1,0),(1,1)] and
  the last twice more; the truth over the covariance difference reads
  [(1,1)] and over the contravariance difference [(7,7)]. Controls refused:
  seven over six; two pairs for the life debt. Values were first read by
  `#reduce` in scratch and then stated. The installed file compiled in a
  scratch copy through `the_two_sides_of_it`; the rest was not compiled.
  Say with it: the reader is Claude's reading of the author's three words
  (jar, rational, list of pairs); the seven is what
  `a_demonstration_of_a_natural_number` counts on the number of the
  thirteen-cell area and is not explained; the two definitions are one line
  each on Episode 1's inductives. Margins are Claude's. Nothing committed.
- THEOREM16 (13 December 2026, at the author's word, "add
  THEOREM16_mapping_the_relation", after "can you see how to do
  equivalation the same way?"; the author's name; Episode 13, after
  `the_two_sides_of_it` and before `what_the_encoding_does_to_it`; the file
  before is `tmp/Episode13-before-THEOREM16-2026-12-13.lean`).
  `lean_counts_the_sides : Equivalation → Nat × Nat` is `the_two_sides_of_it`
  with each side's `Number.peano` length. The theorem, by `rfl`, `propext`:
  argument 16's zero, the one, and the one tocked once, twice and three
  times read (2,4), (4,4), (3,4), (4,4), (3,4). Controls refused: the list
  settling at (3,4); three against three for the one tocked. Values were
  first read by `#reduce` in scratch. The installed file compiled in a
  scratch copy cut just before `this_means_that`; the rest was not
  compiled. Say with it: where the clock and the jars settle, the relation
  swings between two readings from the one on, which is argument 16's
  "twice tocked it is the one" seen on the counts; the author's expected
  "18 18 18 5" did not appear here and nothing was said to make it; the
  right side is four throughout and the left side carries the one-like's
  reading of its halves. Margin is Claude's. Nothing committed.
- THEOREM17 (13 December 2026, at the author's word, "now for the
  encoding"; the name `THEOREM17_mapping_the_encoding` is Claude's, in the
  pattern of the author's THEOREM16; Episode 13, after
  `what_the_encoding_does_to_it` and before `this_means_that`; the file
  before is `tmp/Episode13-before-THEOREM17-2026-12-13.lean`).
  `lean_counts_the_encoding handed_in an_encoding : Nat × Nat` runs
  `what_the_encoding_does_to_it` on the two sides of a relation handed in
  and counts each side by `Number.peano`. The theorem, by `rfl`, `propext`:
  on the boot cell on the zero, the opcodes, and the opcodes run once,
  twice and three times, with the zero's sides handed in, (3,4), (4,4),
  (4,4), (4,4), (4,4); with the one's sides handed in, (5,4), (6,4), (6,4),
  (6,4), (6,4). Controls refused: running adding one; the right side
  moving. Values first read by `#reduce` in scratch. The installed file
  compiled in a scratch copy cut just before `this_means_that`; the rest
  was not compiled. Say with it: the pair handed in is Claude's choice
  (the zero's sides, as THEOREM16's seed, and the one's beside it); the
  encoding adds to the left side only, one for the boot cell and two for
  the opcodes, and running the opcodes changes no count though argument 17
  says it changes the cells, since the reader takes the right side of the
  `one` cell's two halves; the right side is four in every reading, as in
  THEOREM16. Margin is Claude's. Nothing committed.
- THEOREM18 (13 December 2026, at the author's word, with `this_means_that`
  pasted: "either compile or execute fact should be the one way fact", then
  "is_a_fact.truth&one way fact / is_a_fact.truth& not one way fact"; the
  name `THEOREM18_this_means_the_one_way` is Claude's; Episode 13, after
  `this_means_that` and before `this_also_means_that`; the file before is
  `tmp/Episode13-before-THEOREM18-2026-12-13.lean`). `compiled_on_the_one_way
  is_a_fact : FACT` (truth the fact's and the one way's, click the two
  clicks' and); `executed_against_the_one_way is_a_fact : FACT` (truth the
  fact's and `the_opposite_of the_one_way_as_a_fact`'s); `a_false_fact`
  (`False`, `isFalse id`). Eight clauses, `propext`: the compiled fact's
  truth is the fact's; the executed fact's truth never holds; the compiled
  fact is the fact and the executed fact is `a_false_fact` (both by
  `two_facts_with_one_truth_are_one_fact`); `this_means_that` on a compile
  cell with the compiled fact is one on the fact, and on an execute cell
  with the executed fact is one on the false fact; a compile on the
  compiled fact is `is_less_than` an execute on the executed fact; the
  monad, then compile, execute, compile, execute on the truth over the
  opcodes read one to five by `Number.peano`. Controls refused: the executed
  fact on the truth holding (and, rerun, the opposite of the one way
  holding: unsolved, no tactic reached it); the compiled fact as the false
  fact (`decide` refused `False`); an execute under a compile. The
  installed file compiled in a scratch copy cut just before
  `this_also_means_that`; the rest was not compiled. Say with it: the
  wording "compile on the one way, execute against it" is Claude's reading
  of the author's two lines; under `propext` every false fact is
  `a_false_fact` just as every true fact is `FACT.Truth`, so the execute
  cell's fact is the device's false whatever fact is handed in, which is
  the one-way fact's refusal of the way back carried into the abstraction;
  the clicks are Lean's `instDecidableAnd` on the two clicks, not a device
  combinator, since the device has negation (`the_opposite_of`) but no
  conjunction of facts. Margin is Claude's. Nothing committed.
- The device means that (13 December 2026, at the author's word,
  "install", after "i think satire compile and execute should have
  completely anonymous arguments and the abstraction is constructed from
  that device. then do the same equivalation style proof"; Episode 13,
  after `THEOREM18_this_means_the_one_way` and before
  `this_also_means_that`; the file before is
  `tmp/Episode13-before-the-device-means-that-2026-12-13.lean`; draft and
  controls also in `claude/the-device-means-that-draft-2026-12-13.lean`
  and `claude/the-device-means-that-controls-2026-12-13.lean`).
  `the_device_means_that : Abstraction → Number` reads every seat as `_`
  and builds the number from `the_one_way_as_a_fact`, a zero for a satire
  and a one for every cell; `lean_counts_the_abstraction` is its `peano`
  length. `THEOREM18_the_device_means_that` (Claude's name; a second
  THEOREM18 beside the first, the author may renumber), `propext`: for any
  abstraction the read-back is the one-way fact repeated, and so the truth
  repeated; a compile and an execute over one abstraction read the same
  number whatever is in their seats; the count is unchanged by argument
  18's `stands_for`; the monad, then compile, execute, compile, execute
  with `a_false_fact` in the seat over the opcodes read one to five; the
  third reads back as three truths. Controls refused: two cells reading
  three; the false fact showing in the read-back. The installed file
  compiled in a scratch copy cut just before `this_also_means_that`; the
  rest was not compiled. Say with it: `this_means_that` was not changed,
  since "i think" asks for judgment and the definition is the author's; the
  two readers disagree exactly where a false fact is handed in (the first
  carries it out, the second reads the truth), and both are now in the
  file. Margin is Claude's. Nothing committed.
  The author, of the alternating compile and execute cells in that list
  (declared; relay, do not gloss): "this is integer negation". Beside it, in
  the Lean: the device's negation is `the_meaning_of_negation` on
  `an_interpretation` (the two seats swapped) and, on facts,
  `the_opposite_of`, which negates the integer read from a fact; argument
  18 has a compile `is_less_than` an execute and not back; no theorem joins
  the compile-execute alternation to either negation. Nothing built.
- This doesn't mean that (13 December 2026; the author's edit, then
  Claude's at the author's word "this should do it"; the file before is
  `tmp/Episode13-before-THEOREM18-rewritten-2026-12-13.lean`). The author
  rewrote `this_means_that` so a compile cell writes `compiled_on_the_one_way`
  of its fact and an execute cell `executed_against_the_one_way`, added
  `this_doesnt_mean_that` (the two swapped, recursing through
  `this_means_that`), moved the two one-way facts above both, deleted the
  first THEOREM18 and `a_false_fact`, and pointed `the_device_means_that`'s
  theorem at `this_means_that`, which no longer compiled (unknown
  `a_false_fact`; its first clause false of a reader that reads seats). At
  the author's word Claude restored `a_false_fact` under the readers and
  rewrote `THEOREM18_the_device_means_that` for the two readers, ten
  clauses, `propext`: the compiled fact is the fact and the executed fact
  is the false fact (by `two_facts_with_one_truth_are_one_fact`);
  `this_means_that` writes the fact on a compile and the false fact on an
  execute; `this_doesnt_mean_that` on a compile is `this_means_that` on
  the execute with the same seats, and the other way, by `rfl`; argument
  18's `stands_for` changes no count; the monad, then compile, execute,
  compile, execute on the truth over the opcodes read one to five; the
  third of those reads back as false, truth, truth by `this_means_that`
  and as three truths by `this_doesnt_mean_that`. Controls refused: the
  chain all true by `this_means_that`; `this_doesnt_mean_that` writing the
  fact on a compile. The installed file compiled in a scratch copy cut
  just before `this_also_means_that`; the rest was not compiled. Say with
  it: the anonymous-seat reader `the_device_means_that` of the entry above
  is gone from the episode by the author's edit (its draft is still in
  `claude/`); the two readers in the file now both read the seats, and
  differ only in which of the two cells carries the false; the author's
  "this is integer negation" stands beside this and no theorem names it.
  Margin is Claude's. Nothing committed.
  Then, at the author's word ("use not equal"; the file before is
  `tmp/Episode13-before-not-equal-2026-12-13.lean`), the second clause
  reads `executed_against_the_one_way is_a_fact ≠ FACT.Truth` in place of
  `= a_false_fact`; the proof carries the truth across the equality and
  refuses the other way. `a_false_fact` still stands in the file for the
  two clauses that read it back. `propext`; a control (the executed fact
  on the truth as the truth, with the refused way back handed in where the
  opposite of the one way is asked) was refused; the head compiled.
  Then the author removed `a_false_fact` ("it is unnecessary"): the two
  read-back clauses name `executed_against_the_one_way FACT.Truth` and the
  `have executed_is_false` is gone; at the author's word ("can you fix?")
  Claude replaced the execute bullet, which had its intros twice, with
  `intro _ _ _; rfl` (the file before is
  `tmp/Episode13-before-the-execute-bullet-2026-12-13.lean`). The head
  compiled, `propext`; `a_false_fact` appears nowhere in Episode 13. Say
  with it: the false is now a device fact, the opposite of the one way
  carried by the execute cell, and is pinned to no constant.
  The author, with `this_also_means_that` pasted (declared; relay, do not
  gloss): "and so, we now have FACTs from Props!" Beside it, in the Lean:
  `FACT` has asked for a `truth : Prop` and a `click : Decidable truth`
  since Episode 1, so a Prop becomes a fact only with its click;
  `the_one_way_as_a_fact` takes its click from the ruler's `decide`, and
  `compiled_on_the_one_way` and `executed_against_the_one_way` take theirs
  from `instDecidableAnd` on two clicks; `this_also_means_that` reads the
  facts back off the abstraction as a tape. No fact is made from a bare
  Prop with no click, and no theorem says one can be.
- There are two facts (13 December 2026, at the author's word, "Install
  it", after "you should be able to make Fact → Prop now"; Episode 13,
  right after `this_also_means_that` and before `that_means_this`; the file
  before is `tmp/Episode13-before-there-are-two-facts-2026-12-13.lean`;
  the draft and its controls are also in
  `claude/there-are-two-facts-draft-2026-12-13.lean`). `the_proposition_of
  a_fact : Prop` is the fact's truth; `there_are_two_facts`: every fact is
  `FACT.Truth` or `the_opposite_of the_one_way_as_a_fact`, by cases on its
  click and `two_facts_with_one_truth_are_one_fact`;
  `the_proposition_of_the_two`: the truth's holds and the way back's does
  not; `a_fact_is_its_proposition_with_a_click`: for every fact, its
  proposition holds and it is the truth, or fails and it is the way back.
  `propext` only. Controls refused: every fact the truth (unsolved on a
  false click); the way back's proposition. The installed file compiled in
  a scratch copy cut after the block; the rest was not compiled. Say with
  it: Fact to Prop is the projection the class always had, and what is
  new is that the two facts it returns to are the device's one way and
  its refusal, not `True` and `False` written in; a Prop with no click is
  still no fact, and nothing here decides a Prop. Names and the margin
  are Claude's. Nothing committed.
- The five lists (13 December 2026, at the author's word, "Install and
  fix", after "List Prop, List Bool, List Fact, List Number, List Natural
  ... put an Abstraction between"; Episode 13, in `the_other_time_direction`
  after `two_at_a_time`; the file before is
  `tmp/Episode13-before-the-five-lists-2026-12-13.lean`; draft and controls
  also in `claude/the-five-lists-draft-2026-12-13.lean` and
  `claude/the-five-lists-controls-2026-12-13.lean`).
  `with_the_click_handed_in` (a Prop and its click as a fact);
  `write_the_propositions_down a_proof the_knower_decides` (a `List Prop`
  and a decider for every proposition, laid by `pc_load_ltr`);
  `laid_by_their_clicks : List FACT → Abstraction` (a true click a compile
  cell, a false one an execute); `read_as_numbers` (each fact through a
  satire cell and `this_means_that`); `read_as_naturals` (each number
  through `that_means_this` and back, then
  `a_demonstration_of_a_natural_number`). Theorems:
  `what_is_written_is_read_back` (a nonempty proof's facts come back by
  `this_also_means_that`; `propext`); `the_cards_say_how_the_facts_click`
  (`what_the_cards_say` on the laid facts is `as_it_clicks`; `propext`);
  `the_five_lists` (the facts map back to the propositions, the cards say
  how the knower decided each, the numbers are a zero on each fact, the
  naturals a zero on each; `propext` and `Quot.sound`, from Lean's
  `List.map_id`). Controls refused: the way back read as true; a fact from
  a Prop with no click; the round trip one longer. Say with it: a bare
  Prop cannot be laid in an Abstraction, since every cell takes a fact
  and a fact is a Prop with its click, so the decider is handed in as a
  binder, the knower's bit once for every proposition; the only place
  the device holds a Prop with no click is the Closure. Names and the
  margin are Claude's.
  Found on the way: the author's rewrite of `this_means_that` (compile
  cell `compiled_on_the_one_way`, execute cell
  `executed_against_the_one_way`) reached three theorems after it.
  `written_from_a_number_and_read_it_is_the_number` (in `a_second_pass`)
  still holds and its proof was fixed here (the compile cell's fact is
  the fact, by `two_facts_with_one_truth_are_one_fact`). Two are now
  false and were left to the author: `written_or_watched_it_reads_the_same`
  (a compile and an execute cell no longer read the same; on a true fact
  they differ, which is THEOREM18) and the third clause of
  `no_test_of_the_reading_can_tell_if_anything_was_lost`. The installed
  file compiled in a scratch copy through `the_five_lists` with those two
  as its only errors; the rest was not compiled. Nothing committed.
- Two theorems restated for the new reader (13 December 2026, at the
  author's word, "Restate them"; Episode 13, section `is_anything_lost`;
  the file before is `tmp/Episode13-before-restated-2026-12-13.lean`).
  `written_or_watched_it_reads_the_same` is now
  `written_or_watched_it_does_not_read_the_same`: a compile cell reads
  its fact; an execute cell reads `executed_against_the_one_way` of it;
  on a true fact the two readings differ; the two cells are not one.
  `no_test_of_the_reading_can_tell_if_anything_was_lost` is now
  `one_test_of_the_reading_tells_what_was_lost`, with
  `the_first_click : Number → Bool` (the first fact's click decided): the
  written number comes back whole, the watched cell does not, and on a
  true fact the first click is true when written and false when watched.
  Both `propext`. Controls refused: the two readings the same; the watched
  cell clicking. The installed file compiled in a scratch copy through
  `end is_anything_lost`; the rest was not compiled. Say with it: the old
  statements were the reader never seeing a false, which still holds of
  Episode 8's reader of the hand; the new ones are the author's reader
  of 13 December, where the execute cell carries the way back, so what
  was "lost" is now visible to one test. The new names and margins are
  Claude's. Nothing committed.
- The knower's pass and the device's pass (13 December 2026, at the
  author's word, "light it up", after "is there something fun this allows
  us to demonstrate?"; Episode 13, in `the_other_time_direction` right
  after `the_five_lists`; the file before is
  `tmp/Episode13-before-the-devices-pass-2026-12-13.lean`; draft and
  controls also in `claude/the-devices-pass-draft-2026-12-13.lean` and
  `claude/the-devices-pass-controls-2026-12-13.lean`). `the_knowers_pass`
  (a proof and the decider, through the five lists to bits);
  `the_devices_pass` (bits dealt by `cards_for`, read by `this_means_that`,
  the number's facts laid by their own clicks, read by
  `what_the_cards_say`). `the_knower_decides_once` (the first pass is the
  decider on each proposition; from `the_five_lists`);
  `the_device_deals_the_same_hand_one_card_longer` (for any bits, the
  device's pass is the bits with one `true` after; induction on the bits,
  the compile cell's fact being Episode 8's `zero`, `FACT.Truth`, and the
  execute cell's not clicking); `every_pass_after_the_first_is_the_devices`
  (two passes after the knower's are the decided bits with one and two
  trues after). `propext` (`Quot.sound` for the last, from `the_five_lists`).
  Controls refused: the device dealing the same hand with no card added;
  the device turning a card over. The installed file compiled in a scratch
  copy through the block; the rest was not compiled. Say with it: the
  decider is handed in once and nowhere else, since on the device's pass
  each fact carries its own click; the one card longer is `cards_for`'s
  satire at the bottom, `pc_load_ltr`'s fencepost seen again; the device
  has no "pass" in it and the two definitions are Claude's reading of the
  trick to monte on the abstraction machine. Names and the margin are
  Claude's. Nothing committed.
- The crank on the card (13 December 2026, at the author's word, "Install
  it", after "number should be around here somewhere", "look at episode
  12", "look at the remaining inductives" and "Draft it"; Episode 13, in
  the opening right after `the_polynomial_deep_in_the_device` and before
  `grow_the_metaphor`; the file before is
  `tmp/Episode13-before-the-crank-on-the-card-2026-12-13.lean`; draft and
  controls also in `claude/the-crank-on-the-card-draft-2026-12-13.lean`
  and `claude/the-crank-on-the-card-controls-2026-12-13.lean`).
  `the_step_on_the_card`, `the_crank_on_the_card`, `the_pair_on_the_card`:
  Episode 8's `bent_card.the_device_computing_the_next_configuration`,
  `proportional_laws_accumulate_commutation_projections_called_TERM_LAMBDAS`
  and `fenceposts_must_be_preserved` dealt at `Term := Card` with
  `lambda := the_length_of_the_argument` and the scale a binder; Card
  already had the five instances the crank asks for (Episode 13, lines 81
  to 85). Theorems: `the_step_counted_is_the_step_on_the_count`
  (`some_2d_object_called` of a step is Episode 8's step at `Nat` with
  `List.length` on the counted pair at the counted scale; the guard by
  `obviously_bigger_than_before`, the arithmetic by the three trick
  lemmas and `describes_a_natural_number`); `turning_the_crank_counted`
  (by induction on the turns); `the_crank_counted_is_the_crank_on_the_count`
  (from `the_planted_values`, Episode 13's
  `the_polynomial_deep_in_the_device`);
  `the_pair_counted_is_the_pair_on_the_count`;
  `at_the_devices_scale_it_is_the_same_pair` (any card whose count is
  `all_possible_variables` gives, counted,
  `arrange_the_information_appropriately`; the scale is a hypothesis and
  no card of that size is dealt); `the_bracket_on_the_card_is_the_distance`
  (the guard's bracket counts to this less that plus that less this).
  `propext` and `Quot.sound` (already in `the_trick_to_addition` and
  `the_trick_to_multiplication`). Controls refused: the bracket as
  nothing; a product less nothing as nothing. The installed file compiled
  in a scratch copy through the block; the rest, which does not name these,
  was not recompiled. Say with it: on the card the bracket is the distance
  and not zero, since the device's subtraction stops at nothing like
  Lean's `Nat`, so the Card crank reads its scale as the `Nat` crank that
  prints the number does; Episode 12's `both_ways_the_step_is_zero` and
  "at Int the scale is never read" hold at `Int` only. The number is not
  printed from the card: what is still not joined is the division of the
  pair's seats, the rite's `integer_part` on Card, and a reader into the
  device's `Rational`. Names and margins are Claude's. Nothing committed.
  The author's reading, the same day (declared): the remaining inductives
  (`Study`, `Computation`, `ChaitinsNumberSequence`, `Sequence`, `Limit`,
  `Sum`, `Product`) "will do what you want" for the fold and the stopping
  rule; none is used in this block, which folds with Lean's `List.foldl`
  as Episode 8 does.
- The number on the card (13 December 2026, at the author's word, "make
  it happen. so close to showing that to plant the polynomial is to build
  the device"; Episode 13, in `the_rite` right after `lean_counts_the_facts`;
  the file before is `tmp/Episode13-before-the-number-on-the-card-2026-12-13.lean`;
  draft and controls also in `claude/the-number-on-the-card-draft-2026-12-13.lean`
  and `claude/the-number-on-the-card-controls-2026-12-13.lean`).
  `the_number_on_the_card the_scale : Card` is the rite's `integer_part` of
  the pair's first seat by the scale over its second seat;
  `the_ratio_on_the_card the_scale : Rational` lays the two as two layers
  of Episode 1's `Rational` (`a_demonstration_of_a_natural_number` of
  `the_value_of` each). Theorems: `the_conclusion_drawn_is_as_often_as_it_goes`
  (with patience enough, `draw_the_conclusion` counts to Lean's `/`; by
  structural recursion on the patience, `obviously_bigger_than_before`,
  `Nat.div_eq_sub_div`); `the_integer_part_counted_is_the_one_lean_keeps`
  (the integer part counts to `/`, the unit of nothing included, since
  `n / 0 = 0` and the part is `ast₀`); `the_number_counted_is_the_natural_inferred`
  (the number on the card counts to Episode 8's pair at the counted scale,
  first seat by the scale over second); `at_the_devices_scale_it_is_the_number_printed`
  (any card whose count is `all_possible_variables` counts to Episode 12's
  `the_other_natural`, the natural `what_would_you_call_this_number?`
  prints; by `the_other_machine_agrees`, with the pair rewritten and no
  `rfl` on the division); `a_layer_for_every_cell`;
  `the_ratio_on_the_card_is_the_pair` (the ratio's two layers count to the
  pair scaled and the pair's second seat). `propext` and `Quot.sound`.
  Controls refused: seventeen by five as four; the unit of nothing giving
  one. The installed file compiled in a scratch copy through the block; the
  rest, which does not name these, was not recompiled. Say with it: the
  Euclid section's `the_integer_part_is_the_one_lean_keeps` was no longer in
  the author's file, so the count lemma is proved afresh here; the equality
  with `the_constant_factor_of_scaling_bullshit` (Episode 8's
  `the_constant_can_be_inferred.val`) was tried and dropped, since every
  route to it sent Lean to evaluate the crank at the concrete scale (max
  recursion), and `the_other_natural` is the same natural by Episode 12's
  `the_same_natural_both_ways`; the number is not printed from the card,
  only shown to count to the one printed, for a scale handed in; the
  `Rational` is laid as two layers and read by their counts, not by
  `read_as_a_fraction`. "To plant the polynomial is to build the device" is
  the author's sentence; what the Lean says is that `the_planted_values`
  is the start of a crank on Card whose count at the device's scale is the
  printed natural. Names and margins are Claude's. Nothing committed.
- The whole of Episode 13 compiled again (13 December 2026, at the
  author's word, "Compile it"): `lake env lean -M 1500 -DautoImplicit=false`
  on the file with md5 `f5cc807da9d584687d96a4be6798c841` (3653 lines; the
  day's installs from THEOREM15 through the number on the card, and the
  author's rewrite of `this_means_that`), in the background with the kill
  timer, exit 0, no error, no warning. It printed the number, the three
  readings (nanoseconds a heartbeat 27.03, 26.40, 27.07; extrapolated
  26.72; a measurement, one run), the 42, and the two ending bills,
  `propext` each. The `.olean` was not rebuilt (`lake build
  Measurement.Episode13` not run), so `Meanings.Receipts` and
  `Meanings.Device` have not been checked against this file. Nothing
  committed.
- The clock as the scale, in scratch only (13 December 2026; at the
  author's word, "any tape of length n will work, episode 8 should be able
  to give you all the lengths you need", "fix it", and
  "interpreted_by_the_device, big guy"; files
  `claude/tape-timing-scratch-2026-12-13.*`,
  `claude/two-chains-timing-scratch-2026-12-13.*` and
  `claude/clock-scale-scratch-2026-12-13.*`; nothing in the episode). Three
  measurements, one laptop, nothing sealed. (1) Episode 8's six tapes
  clicked on the clock (lengths 1, 2, 5, 13, 18, 106): heartbeats an
  evaluation steady per tape to parts in ten thousand across repeat counts,
  rising with length but not in proportion; nanoseconds a heartbeat 25.6 to
  37.7. (2) Two chains on each tape, the click and the facts laid by
  `laid_by_their_clicks`, read back by `this_also_means_that` and clicked
  through `the_proposition_of`: the second's heartbeats exceed the first's
  on every tape and the unitless ratio of the two readings falls from 1.17
  to 1.01 with length; both said before the run. A first version reduced
  only to the head and was wrong; fixed at the author's word. (3) The
  clock's reading written into the device by `interpreted_by_the_device`
  and its count handed to the crank as the scale: the scale decides the
  turn on which the guard stands; 1 and 2 stand on turn 3 (137.315789),
  5 to 530 and the clock's whole part (25 or 26) on turn 4 (137.012264),
  the reading in millionths on turn 5 (137.011290559), the device's scale
  on turn 7 (the printed digits). Claude's reading, which stands: the scale
  is the stopping rule, the number is Newton's iterate at that tolerance,
  the clock is measured and the digits are the description's; the
  heartbeat count for one cell is the same across runs to parts in a
  hundred thousand while the nanoseconds move, so the device is the
  standard and the machine the sample. The author (declared; relay, do not
  gloss): "ns a heartbeat is the coupling we are looking for"; of the
  period and the local clock, "do you not see an atomic clock here?"; and
  "this makes a blue shift prediction on the consistency of phase", then
  corrected: "if the electron phases are correlated, then the clock is blue
  shifted" (a conditional; the antecedent is the correlation, the
  consequent the shift). Beside it: no theorem names a shift, a phase, a
  frequency or an electron; the only thing seen is that nanoseconds a
  heartbeat rose under load (near 25 alone, near 31 during a build) while
  the heartbeat count held, and no direction or magnitude was written down
  before any run, so nothing is yet a test of it. Not checked: the heartbeat count on another
  machine or another Lean release.
- THEOREM38, first installed as THEOREM19 (14 December 2026; the author, before bed: "finish the book.
  then, digest this from a conversation i had with chatgpt ... take the
  part of the conversation with gpt you think is worthwhile and implement
  in the lean"; the conversation's closing "Dude's Theorem": "Given two
  interpretations of a record that preserve every admissible observation,
  no inference from that record alone can establish which interpretation
  is correct"; first named `THEOREM19_the_dudes_theorem` by Claude, from that
  line, then renumbered at the author's word ("the dude's theorem should fit
  at 37 or just after. renumber"), since the author's plan keeps 19 to 37
  for the readers in `the_rite`, 37 being `what_the_closure_compiles_to`;
  it stays in place, as it reads `what_the_cards_say`, defined below slot
  37 (the file before the renumber is
  `tmp/Episode13-before-THEOREM38-renumber-2026-12-14.lean`); Episode 13, at the end of `the_other_time_direction`; the file
  before is `tmp/Episode13-before-THEOREM19-2026-12-14.lean`; draft and
  controls also in `claude/the-dudes-theorem-draft-2026-12-14.lean` and
  `…-controls-….lean`). Six clauses, `propext` only, on the author's reader
  `this_means_that`: a compile cell on the way back and an execute cell on
  the truth read the same number; the two cells are not one; so no reader
  of the number gives every abstraction back; the cards
  (`what_the_cards_say`) say compile and execute apart; an execute cell on
  the truth and one on the way back read the same number; and nothing that
  reads the number and the cards gives the watched fact back. Controls
  refused: the two cells' cards the same; a truth written and a truth
  watched reading the same (refused by `rfl`, and false). The installed
  file was compiled through the end of the section; the rest was not.
  Say with it: the record is one reader's number, not "every admissible
  observation"; the card is the one bit that is necessary (clause three)
  and sufficient for the kind of cell (clause four), and the watched fact
  is the residue no bit of the cards recovers (clause six). The rest of
  that conversation was read and not built, Claude's call: exact
  Kolmogorov complexity of the device, a Berry bound, and a link between
  the shortest description and the heartbeats spent building it. Each
  needs a description language fixed first, with its counting rule, and a
  lower bound proved in it; the heartbeat count measures work, not length,
  and a short program can run long. The conversation's remark that
  `busyBeaverBudget` in `Calibration/LeanCalibration.lean` is a declared
  four, not a proved bound, is correct as read; that file is not the
  device and was not touched. Nothing names Kolmogorov, Berry or a
  complexity bound in the Lean. The margin is Claude's. Nothing committed.
- THEOREM19 to THEOREM37 (14 December 2026, at the author's word, "add
  them. 15 is still getting sorted.", after the author's table of one
  theorem per reader in `the_rite`; names the author's, 33 Claude's
  (`THEOREM33_what_the_program_reads`); each right after its reader, before
  `can_the_device_tell_which_comes_first?`; the file before is
  `tmp/Episode13-before-THEOREM19-to-37-2026-12-14.lean`; draft and controls
  in `claude/theorems-19-to-37-{draft,controls}-2026-12-14.lean`). Each is a
  seed table by `rfl` (the ladder's seed and its turns, counted) and clauses
  for every input. Two one-line abbrevs: `lean_counts_the_ones` (a Number's
  ones, by `a_demonstration_of_a_natural_number`) and `laid_in_truth` (a
  tape through `pc_load_ltr` and `this_means_that`). Four lemmas:
  `with_enough_beneath_it_adds` (for any that, some Sum makes the addition
  count this plus that), `with_enough_beneath_it_multiplies` (some Product,
  this times that), `with_enough_beneath_it_peels` (some Basis, this less
  that and that less this), `with_enough_beneath_it_divides` (that not
  nothing: some Polynomial gives Lean's `/` and `%`; THEOREM22 adds the
  remainder less than the divisor), and `no_ones_is_a_zero`,
  `whatever_is_said_is_filed_with_the_claims`. The rest: the scanner,
  grammar and evaluation pick a side by the fact's own click or the
  remainder's head; the parser lays a one whatever the click; the generator
  never takes a one off; the causal law and what the truth says, by
  `rfl`; the truth's fact is the truth or the way back
  (`there_are_two_facts`); a variation never states nothing; every clicking
  statement of a path is some fact's truth; the program reads only
  `FACT.Truth`, as long as its tape; what is said always reaches the
  claims; the knower's two statements are each filed with the claims of
  the closure. Axioms `propext`, or `propext` and `Quot.sound` (22, and 28
  to 37 through the well-founded orders and Lean's list lemmas); none bills
  `Classical.choice`. Controls refused in scratch: the addition seed
  reading one more; the division on the shift giving three; the generator
  taking ones off; the program reading the way back. The whole file
  compiled in a scratch copy (exit 0, no error or warning). Say with it:
  on the seeds the Sum, Product, Basis and Polynomial are one deep, so add
  goes up by one, the multiplication by two, nothing is peeled and the
  division never runs (seven over three reads nothing and seven); the
  counts are lengths, so the general clauses are "the one Lean keeps"
  clauses and the arithmetic that proves them is Lean's on those counts;
  the structure that does the work is laid in the proof, which is the
  device's own depth as its patience; what each reader drops: addition the
  addend's facts beyond the depth, orthogonalization the facts peeled off,
  the parser the click, the program every false. Margins are Claude's. The
  THEOREM15 duplicates were not touched. Nothing committed.
- Something must happen first, and the Jar (14 December 2026, at the
  author's word, "Draft both", then "Install them", after a pasted ChatGPT
  proposal for an ending on order; the author (declared):
  "something_must_happen_first is pimp_my_proof" and "the Bracketed argument
  is the Jar"; installed in Episode 13 right after `yo!_mtv_pimp_my_proof`,
  the file before is `tmp/Episode13-before-something-must-happen-first-2026-12-14.lean`;
  the whole file compiled in a scratch copy, exit 0, no error or warning;
  draft in `claude/something-must-happen-first-{draft,controls}-2026-12-14.lean`,
  compiled after Episode 13's first 2655 lines). Four theorems:
  `something_must_happen_first` (two statements are inferred in writing
  order, this → that; any tape is `by_the_xzibit_construction_theorem`; an
  odd last one is paired with `True`; False then True holds and True then
  False does not; `propext`, `Quot.sound`); `the_lid_says_which_way` (on
  Episode 3's `Jar.le`, a bang under true lids is the order of what they
  hold, under false lids its negation; `propext`);
  `two_false_colors_are_simultaneous` (two colors, one on a false fact,
  neither under the other; `propext`);
  `under_false_lids_there_cannot_be_no_order` (¬¬ of the inside order or
  the bang order, constructive; handed a click on the inside order, the
  disjunction; `propext`). Controls refused: the pair inferred the other
  way; True then False holding; a false lid passing the order through;
  two false colors ordered. Say with it: the order on the tape is position,
  not a comparison; the Jar's order is not shown reflexive or transitive
  and is not total (two false colors), so this is the click half of the
  proposal's bracket argument, not its preorder; the proposal's
  `Bracketed` is in `Meanings` and was not used. Names and margins are
  Claude's. Nothing committed.
- The five-term machine (14 December 2026, at the author's word, "now,
  make the machine for (a -> b, c->d, e->True)", after Claude offered the
  bracketing (a x b) x c x (d x e) as four rungs and the author chose the
  tape's own pairing instead; Episode 13, right after
  `ARGUMENT37_the_knower_clicks_all_four_ways`; the file before is
  `tmp/Episode13-before-the-five-term-machine-2026-12-14.lean`; draft and
  controls in `claude/the-five-term-machine-{draft,controls}-2026-12-14.lean`).
  `the_five_term_machine a b c d e := pimp_my_proof [a, b, c, d, e]`;
  `three_machines_and_the_truth_sits_in`: it is three knower's rungs, on
  (a, b), (c, d) and (e, True); it infers a → b, c → d, e → True; the
  compiler cooks it to the five handed in and `True`; each of the three
  clicks (argument 37); everything it infers holds exactly when a → b and
  c → d hold; True, False, True, True, True is refused. `propext` and
  `Quot.sound`. Controls refused: d → e in the second seat; e → False
  last; two machines only. The whole file compiled in a scratch copy, exit
  0, no error or warning. Say with it: the machine is the tape's left
  pairing, not the tree (a x b) x c x (d x e); the clicks hold for any
  five statements, so they say nothing of which are true; the third
  machine's inference holds whatever e is. Names and margins are Claude's.
  Nothing committed.
- The machine walks the table (14 December 2026, at the author's word,
  "Join them", after the author: "if you look at the Jar on the
  Abstraction, I believe you will find (18,18)(18,5) or somewhere nearby";
  the counts were not on the Jar (probed in scratch: the jars on the
  opcodes read 4 facts each, THEOREM18's chain 1, 23, 45, 67, 89 facts) but
  in Episode 12's `the_arm_weight`, 13 where `do_these_click?` holds plus
  5, the matrix (18, 5 || 18, 18) that `the_walks` walks, trace 36,
  determinant 234; Episode 13, right after
  `three_machines_and_the_truth_sits_in`; the file before is
  `tmp/Episode13-before-the-machine-walks-the-table-2026-12-14.lean`; draft
  and controls in `claude/the-machine-walks-the-table-{draft,controls}-2026-12-14.lean`).
  `the_bit_of a_fact` (its click decided); `the_machine_walks_the_table`:
  the rung handed two facts infers the first's truth to the second's;
  `do_these_click?` on their bits is true exactly when that inference
  holds; the arm weight is 18 when it holds and 5 when it does not; the
  five-term machine on five facts infers the two implications and e to
  True; the last rung always weighs 18. `propext` and `Quot.sound`.
  Controls refused: two truths weighing 5; the click read the other way;
  truth then the way back weighing 18. The whole file compiled in a
  scratch copy, exit 0, no error or warning. Say with it: the join is on
  the short way (the inference), not argument 37's click, which holds in
  all four corners; Episode 12's table is on Bools and the bridge is each
  fact's own click; the rung is one step of `the_walks`, but no theorem
  yet says the five-term machine's weights multiply into a walk count.
  Names and margins are Claude's. Nothing committed.
- The device checks its own inference (14 December 2026; the author pasted
  a handoff for "the final closure of Episode 13", asking for the
  arguments in the statement and the theorems in the proof, the fourth arm
  carried and excluded, and the reader's question "Do you believe I have
  reimplemented Lean?" left out of every premise; then "can you give this a
  shot in scratch", then "Install them"; Episode 13, right after
  `the_machine_walks_the_table`; the file before is
  `tmp/Episode13-before-the-device-checks-its-own-inference-2026-12-14.lean`;
  draft and controls in
  `claude/the-device-checks-its-own-inference-{draft,controls}-2026-12-14.lean`).
  `one_after_another` deals each argument twice, as what follows and as what
  the next follows from (structural, one match). Five theorems, each
  `propext` and `Quot.sound`: `the_machine_infers_each_to_the_next` (by
  `rfl` on `pimp_my_proof`); `the_device_checks_its_own_inference` (the
  first argument and everything inferred give the last, by induction along
  the tape, each step's theorem applied to the argument standing there);
  `three_arguments_and_two_theorems` (`[a → b, b → c]`, and the second on
  the first on a); `the_fourth_arm_is_carried_and_never_inferred` (three
  arms hold, True then False is written as `True → False` and refused);
  `that_it_checks_does_not_say_what_was_checked` ([False, False] and
  [False, True] both check, are not one tape, and no reader of "it checks"
  gives the tape back, by `propext`). Controls refused: a → c in the second
  seat; the last without the first; the fourth arm passing; one reading for
  both tapes. The whole file compiled in a scratch copy, exit 0, no error
  or warning, and printed the same digits as before. Say with it: the
  device writes down the implications and Lean's own application does the
  modus ponens, so what is shown is that the device's description of
  inference is Lean's implication, which Lean then checks; the scope is
  implication and its elimination on Props, not Lean's types, universes or
  kernel; there is no separate three-operator and five-operator validity to
  set side by side; the way back to the arguments exists from what the
  rungs store (`let_the_compiler_cook`) and not from "it checks". The
  reader's question is the author's and no theorem answers it. The clean
  `lake build` and the abstract were not done. Names and margins are
  Claude's. Nothing committed.
- The fence is the five (16 December 2026, at the author's word, "fix the
  arm weight to use bent_card for 13 and the fencepost (a x b) x c x (d x e)
  which should get you the 5 we are looking for"; Episode 12, right above
  `the_arm_weight`; the file before is
  `tmp/Episode12-before-the-fence-is-the-five-2026-12-16.lean`).
  `the_fencepost_of a b c d e : List FACT` is `([a] ++ [b]) ++ [c] ++ ([d] ++
  [e])`; `the_posts_in_the_fence` is its length on five truths;
  `the_fence_has_five_posts` (any five facts, no axiom) and
  `the_fence_is_the_frame` (it is `the_dimensions_of_universe`, by `rfl`, no
  axiom). `the_arm_weight` now adds `the_posts_in_the_fence` where it added
  `the_dimensions_of_universe`; the 13 was already `bent_card`. Checked beside
  the old `.olean`: the fenced arm equals the old in all four corners and the
  table is (18, 5 || 18, 18), `propext`; controls refused (the fence as four;
  the refused arm as 4; four facts as five). Episode 12 compiled in scratch
  through line 2130 (every proof on the arm weights) with no error. `lake
  build Measurement.Episode13` then rebuilt Episode 8's `.olean` from the
  author's file of 14:15 and stopped in Episode 12 at line 1476, on the
  author's rename in progress (Episode 8 has `consolidate_the_meaning`,
  Episode 12 uses `multiply_by_the_fencepost_value`, Episode 13 uses
  `fenceposts_must_be_preserved` and `multiply_by_the_fencepost_value`), so
  the rest of Episode 12 and Episode 13 were not checked. Say with it: list
  append stands for the four times and the count is of posts, not of the
  bracketing, which list append forgets; `the_weight_of_an_arm_that` still
  adds `the_dimensions_of_universe`; found on the way and the author's:
  `the_rate_is_the_reading` (line 1444) names `the_reading_in_the_box` before
  line 4701 defines it, so outside the build's `-DautoImplicit=false` it is
  auto-bound. The margin and names are Claude's. Nothing committed.
- A list is a proof of a number (16 December 2026, at the author's word,
  "correct! can you make it happen?", after "a list is a proof of a number"
  and "pimp my proof (pimp my proof (pimp my proof ())) should _square_ a
  number ... point -> line (point x point) -> possibly intersecting lines";
  Episode 13, at the end of section `the_trick_to_monte`, after
  `ask_lean_to_figure_out`; the file before is
  `tmp/Episode13-before-a-list-is-a-proof-of-a-number-2026-12-16.lean`; draft
  and controls in `claude/a-list-is-a-proof-of-a-number-{draft,controls}-2026-12-16.lean`).
  Three lemmas by structural recursion on the tape, on the author's
  `pad_the_list_mod_2_which_is_perfectly_legit_nothing_to_see_here`, which
  nothing had used: `every_rung_gives_back_two` (the compiler cooks the
  pimped tape to the padded tape, each statement as `some`);
  `half_as_many_rungs` (twice the rungs is the padded length);
  `the_remainder_is_the_truth` (the padded tape is the tape, or the tape and
  `True`; no axiom). `a_list_is_a_proof_of_a_number` gathers them and adds
  two passes on four statements (two rungs, holding a → b and c → d) and
  three on eight (two rungs, holding (a → b) → (c → d) and (e → f) → (g → h)),
  by `rfl`. `propext` and `Quot.sound`. Controls refused: a pass keeping the
  length; three statements cooked without the truth; two passes on four
  leaving a third rung; three statements' rungs doubled as three. The
  installed file compiled through the end of `the_trick_to_monte` with no
  error; the rest was not compiled (Episode 12 does not build, on the
  author's rename in progress). Say with it: the halving clause is Lean's
  `Nat`, a count of what the tape proves; "squares" is the shape of an entry
  (two, then four, then eight statements, as P, P², P⁴), not a theorem about
  numbers; the pad is the remainder only on an odd tape, and on a tape whose
  length is not a power of two the passes do not halve cleanly. Names and
  margins are Claude's. Nothing committed.
- The table is on the inferred path (16 December 2026, at the author's word,
  "the point is that this polynomial shows up very high in the description of
  the simplest form. pull it out of the last inferred device"; the draft of
  14 December, offered then and not answered, installed unchanged; Episode
  13, right after `that_it_checks_does_not_say_what_was_checked` and before
  argument 38's margin; the file before is
  `tmp/Episode13-before-the-table-is-on-the-inferred-path-2026-12-16.lean`;
  draft and controls in `claude/the-table-on-the-path-{draft,controls}-2026-12-14.lean`).
  Abbrevs `what_the_fact_says`, `the_path_tape` ([truth, truth, the way back,
  the way back, truth]), `the_steps_on_the_path`, `the_weights_on_the_path`,
  `where_the_argument_repeats`, `where_the_argument_turns`.
  `the_table_is_on_the_inferred_path`: the path laid by `one_after_another`
  and pimped infers the four steps TT, TF, FF, FT; they weigh 18, 5, 18, 18
  and visit every cell of Episode 12's `the_full_table`; the repeated steps
  [18, 18] sum to `the_trace` and their product less the turned steps' [5, 18]
  is `the_determinant`; (13, 36, 18) are Episode 8's three lengths; for every
  integer y, (13y)² less the repeated sum times 13y plus that difference is
  13 (13y² − 36y + 18), by `the_lanczos_polynomial_is_the_residual`; the
  repeated product times 18 is `the_struck_numerator`; the refused arm times
  (18 − 5) is `the_struck_denominator`; the determinant times 90 is 65 times
  324. `propext` and `Quot.sound`. Controls refused, recompiled today: the
  turned steps summing to the trace; the two products swapped; 5 times 13 as
  324; the residual with 19. The installed file compiled through the theorem
  with no error; the rest was not compiled (Episode 12 does not build, on the
  author's rename in progress). Say with it: the path is chosen (one fact
  sequence that visits each arm once), and the polynomial is reached from its
  sums, not computed by `pimp_my_proof`; the root is not picked; Episode 12's
  `.olean` read here is the one of 13:52, before the fence. Names and margins
  are Claude's. Nothing committed.
- The table is on the ladder (16 December 2026, at the author's word, "the
  goal is to have this computation rely on every line of code beforehand",
  then "Yes, from the ladder" and, asked where the way back enters, "The
  knower hands it in"; Episode 13, right after
  `the_table_is_on_the_inferred_path`; the file before is
  `tmp/Episode13-before-the-table-is-on-the-ladder-2026-12-16.lean`; draft
  and controls in `claude/the-table-on-the-ladder-{draft,controls}-2026-12-16.lean`).
  Found first, by `#eval` in scratch: all 106 facts of Episode 8's
  `the_steps_of_the_argument` (38 tapes) click true, so a walk over the
  ladder alone takes only the arm of 18 and never turns. New:
  `the_machine_infers_every_step` (for any tape, `pimp_my_proof` of
  `one_after_another` infers each statement to the next); abbrevs
  `the_ladders_facts`, `the_knowers_hand` (the way back, the way back, the
  truth), `the_ladder_walked`, `the_steps_of`, `the_arms_visited`
  (`eraseDups`), `the_arms_that_repeat`, `the_arms_that_turn`.
  `the_table_is_on_the_ladder`: the inference is every step; the ladder has
  106 facts, all true; the ladder and a hand of one truth visits only
  (true, true); the ladder and the knower's hand visits all four arms; the
  arms repeat [18, 18] and turn [5, 18]; trace, determinant, the polynomial
  13 (13y² − 36y + 18) by `the_lanczos_polynomial_is_the_residual`, the
  struck numerator, and the determinant times 90 is 65 times 324. `propext`
  and `Quot.sound`. Controls refused by `decide` (proved false): a false fact
  on the ladder; a hand of one truth turning; a hand of one way back visiting
  three arms; the turns weighing [18, 18]. The installed file compiled
  through the theorem with no error; the rest was not compiled. Measured in
  scratch by walking the constants of statement and proof: the hand-written
  path reaches 69 of Episode 13's 615 earlier declarations, the ladder path
  74; the ladder's tapes are Episode 8's readings, so the ladder adds
  Episode 8, not Episode 13. Say with it: every false in the walk is the
  knower's, handed in, and the theorem is stated for that hand, not claimed
  of the device; arms are read once each (`eraseDups`), so the ladder's 105
  repeats of one arm count once; no computation reaches a theorem unless it
  cites it, so the ARGUMENT and THEOREM receipts of Episode 13 stay outside.
  Names and margins are Claude's. Nothing committed.
- The table is on the receipts (16 December 2026, at the author's word,
  "Yes, Episode 13's"; Episode 13, right after `the_table_is_on_the_ladder`;
  the file before is
  `tmp/Episode13-before-the-table-is-on-the-receipts-2026-12-16.lean`; draft
  and controls in `claude/the-table-on-the-receipts-{draft,controls}-2026-12-16.lean`).
  `a_receipt it_holds it_was_proved : FACT` (a statement and its proof, the
  click `isTrue` of the proof); `every_receipt_so_far`, a noncomputable
  abbrev: every theorem of Episode 13 above it, 111 of them in file order,
  each laid by `a_receipt`; `using_a_bullshit_ruler` and
  `apparently_true_facts` pinned at `.{0,0}`, and the six of
  `an_interpretation` named in full. `the_table_is_on_the_receipts`: 111
  receipts, all clicking true; the receipts and one truth visit only (true,
  true); the receipts and the knower's hand visit all four arms; repeat
  [18, 18], turn [5, 18]; trace, determinant, 13 (13y² − 36y + 18), the
  struck numerator, and 234 times 90 is 65 times 324. `propext` and
  `Quot.sound`. Controls refused by `decide` (proved false): a false
  receipt; one truth turning; the turns weighing [18, 18]; and a receipt of
  `1 = 2` refused at elaboration. The installed file compiled through the
  theorem with no error; the rest was not compiled. Measured in scratch:
  it reaches 513 of Episode 13's 618 earlier declarations (the ladder walk
  74, the hand-written path 69); of the rest nearly all are Lean's
  generated helpers (`an_interpretation`'s recursor, `noConfusion`,
  `injEq`), three instances, and six definitions no theorem above names:
  `lean_believes`, `the_numerator_is_a_proof`, `the_denominator_is_a_proof`,
  `the_knower_must_conclude`, `throw_the_first`, `with_the_fact_put_back`.
  Say with it: a receipt clicks true because it was proved, and its bit
  does not read what it says, so any 111 true theorems give the same walk
  and the same polynomial; the reliance is that the walk cannot be written
  unless each was proved, not that its content enters the arithmetic; the
  falses are the knower's hand, as before. Names and margins are Claude's.
  Nothing committed.
- The residue is the turn (16 December 2026, at the author's word, "do that
  then update episode 13", after "\sqrt 90 is the residue" and "i believe
  that is the theorem you are missing for scaling"; Episode 13, right after
  `the_table_is_on_the_receipts`; the file before is
  `tmp/Episode13-before-the-residue-is-the-turn-2026-12-16.lean`; draft and
  controls in `claude/the-residue-is-the-turn-{draft,controls}-2026-12-16.lean`).
  Abbrevs `the_receipts_walked` (every receipt, then the knower's hand),
  `the_turn` (the product of the arms it turns by), `half_the_trace`.
  `the_residue_is_the_turn`: half the trace squared less the determinant is
  the turn; the turn is 90; Episode 8's `fencepost` at `Nat` and
  `List.length` is half the trace squared in its first seat and
  `the_posts_in_the_fence` in its second; the fence squared less the turn is
  minus `the_struck_denominator`; the fencepost's first seat less the turn is
  the determinant. `propext` and `Quot.sound`. Controls refused by `decide`:
  the residue as 91; the miss as −64; the first seat as the determinant.
  The installed file compiled through the theorem; the rest was not
  compiled. Say with it: the root is never taken; that √90 is the residue
  is the author's; by hand and not in the Lean, the table's two directions
  (5, ±√90) have dot product −65, which is the fourth clause read as a dot
  product; the turn comes from the receipts walk and so from the knower's
  hand. Names and margins are Claude's. Nothing committed.
- The pair as Naturals, a seam (16 December 2026, at the author's word, "Yes,
  do it", after "we can make this be the right answer with Natural x Natural
  being arbitrarily constructed by the right ... answer"; Episode 13, section
  `the_number_again`; the file before is
  `tmp/Episode13-before-the-pair-as-naturals-2026-12-16.lean`).
  `the_pair_counted_as_naturals` is now `Natural × Natural`: each seat of
  `arrange_the_information_appropriately` laid as a tape of truths and read by
  `lean_computes_a_proof_index_for`. `the_number_counted_as_naturals` reads
  the `Nat` pair directly. `counted_as_naturals_it_is_the_same_pair` now
  says the two Naturals, counted by `lean_counts_the_facts`, are the right
  answer (`propext` only; by `a_natural_has_a_layer_for_every_fact` and
  `List.length_replicate`, projections reduced by `dsimp only` first, since
  any unification through the count sent Lean to the recursion limit);
  `counted_as_naturals_it_is_the_same_number` unchanged in statement.
  Controls refused: three truths counted as four; a count one more than its
  tape. The whole of Episode 13 compiled (`lake env lean -M 1500
  -DautoImplicit=false`, md5 `9391086c5d1d36acdb2a4cb67e6dd654`), exit 0,
  and printed the same digits and the 42. Say with it: the seats are 465
  and 463 digits, so the Naturals are never built and nothing evaluates
  them; the printed number does not pass through them; the author's reading
  (declared): "we have just put a seam in the interface", in Feathers' sense,
  with the theorem as the characterization test any later body must keep.
  Names and margins are Claude's. Nothing committed.
- Two routes to a pair (16 December 2026, at the author's word, "Install it";
  asked first as the equality "Number -> Rational -> (Natural x Natural) =
  Number -> INFERRED FACT pimp my proof -> (Natural x Natural)", which is
  false; Episode 13, right before `a_sequence_that_runs_to`; the file before
  is `tmp/Episode13-before-two-routes-to-a-pair-2026-12-16.lean`; draft and
  controls in `claude/two-routes-to-a-pair-{draft,controls}-2026-12-16.lean`).
  Read first in scratch: through `a_fractional_representation` and
  `read_as_a_fraction` the Numbers 0 to 5 count (0,1) to (5,1); through
  `a_rational_interpretation` every Number after zero counts (2,2).
  `a_natural_is_one_short_of_its_tape` (no axiom),
  `a_number_is_itself_over_one` (first seat one less than the tape, second
  seat one; no axiom), `twice_the_inferred_facts_is_the_number_and_one_more`
  (twice the length of `pimp_my_proof` on the Number's tape is the first
  seat and one, or and two; by `half_as_many_rungs` and
  `the_remainder_is_the_truth`; `propext` and `Quot.sound`). Controls refused
  by `decide`: the routes equal at three; the two Rational maps' first seats
  equal at three; a second seat of two. The installed file compiled through
  the block; the rest was not compiled. Say with it: the pass counts pairs,
  so it gives half the number rounded up, the truth the partner of an odd
  last fact; the tape is read to statements by `FACT.truth` written with
  `@`, since `FACT` is a class. Names and margins are Claude's. Nothing
  committed.
- The mixed partials swap (16 December 2026, at the author's word, "Install
  it", after "BigRedDogProcess is the symmetric operation that allows the
  derivative to swap the mixed partials" and "hit me"; Episode 13, right
  after `the_residue_is_the_turn`; the file before is
  `tmp/Episode13-before-the-mixed-partials-swap-2026-12-16.lean`; draft and
  controls in `claude/the-mixed-partials-swap-{draft,controls}-2026-12-16.lean`).
  `the_mixed_partials_swap`: `transmute (transmute Du) = Du`; two turns are
  not one; the Newton turned twice is not the Newton. From argument 30's
  clauses, with two `propext` steps: the nowtrino's truth and the card's is
  the card's, and "the ball is the card and not the ball" is the ball, since
  the ball is refused. `propext` and `Quot.sound`. Controls refused: one
  turn bringing Du back; two turns bringing the Newton back. The installed
  file compiled through the theorem; the rest was not compiled. Say with it:
  the terms are not the same, the statements in their seats are, so the
  symmetry rests on the ball being false; "mixed partials" is the author's
  reading of `transmute`; no theorem names a derivative. Names and margin
  are Claude's. Nothing committed.
- Card 4's crossing at 1.15 (16 December 2026, at the author's word,
  "Update Card 4", after "using the mass of the electron to re-interpret
  the error is still off by 15 %. i believe these are the same argument";
  `pdfs/truth/truth.tex` and the volume's copy `pdfs/volume/parts/card4.tex`;
  the files before are `tmp/truth-before-the-crossing-at-1.15-2026-12-16.tex`
  and `tmp/card4-before-the-crossing-at-1.15-2026-12-16.tex`). Lift 34's
  proposition was titled at 1.12 m, the leading logarithm; the abstract says
  1.15. Now titled "A one-loop crossing near Q≈1.15 m", (b) kept, a new (c):
  the whole one-loop polarization, spacelike, gives 1.1496 m (recomputed by
  numerical integration and bisection), and the proof says it is the
  1.80×10⁻⁴ of Lift 34 written as an energy, not a second comparison. The
  standalone truth card and `INSTRUCTIONS.pdf` were not rebuilt; LaTeX was
  not run on the edit.
- The tape at the right length (17 December 2026, at the author's word,
  "just make the tape the right length and you will see that the proof
  should just go", then "Install it"; Episode 13, at the end of
  `the_trick_to_monte`; the file before is
  `tmp/Episode13-before-the-tape-at-the-right-length-2026-12-17.lean`;
  draft and controls in
  `claude/the-tape-at-the-right-length-draft-2026-12-17.lean`). The goal
  that day (the author): "we are currently trying to demonstrate that
  adding the mass to the estimation of the value is still wrong by 15%";
  "i like the bent_card for mass here. this is the \"size\" of the
  fencepost that does not contribute to the computation but still must be
  read"; and, of Episode 8's Borwein slack holding through the bent card
  and slipping one term later (at 1/15), "yes, you found it."
  `the_page_as_statements` (`the_quartic` read back, 14 statements) and
  `the_card_as_statements` (`the_coefficient_tape`, 13).
  `the_tape_at_the_right_length`, nine clauses, seven by `rfl` and two by
  Episode 8's theorems: the page pimped is `through_the_bent_card` rungs;
  twice that is `bent_card + the_fencepost_bug`; it cooks back with no
  truth added; the bare card pimped is the same rungs and cooks back as
  the card and one `True`; the slack at that rung count is above zero;
  the page and one statement more is `twice_around_the_integral` rungs,
  the page's rungs and `the_fencepost_bug`; the slack there is below
  zero. `propext` and `Quot.sound`. Controls refused in scratch: the bare
  card at `twice_around_the_integral` rungs; the bare card cooked with no
  `True`; the page and one more still at `through_the_bent_card`
  (`decide` proved it false). The installed file compiled in a scratch
  copy through the end of the section; the rest was not compiled. Say
  with it: the author (declared): "we will make the tape to replace
  this. we have a seam that we are filling out, a la michael feathers",
  so the page is a stand-in and the theorem is the test a later tape must
  keep; only lengths are read, and the one statement more is a `True`
  Claude appended; the slack clauses are Episode 8's, reached by equal
  rung counts; nothing multiplies the page by itself, so the square the
  author reads in the knower's pair (`a_constant` and its gawk, the gawk
  a `rest_call` holding the page twice, the page `the_quartic` at rung
  38) is not joined; by hand and after knowing the 1.15, 15/13 is 1.154
  and 196/169 is 1.160, readings that fit and not tests. Found on the
  way: by grep Episodes 10 and 11 name no step of Episode 9, and
  Episode 13's `.olean` predates `pimp_my_proof`. Names and margins are
  Claude's. Nothing committed.
- Minted through the device, and the fencepost one more time (17 December
  2026; Episode 13, right after
  `ARGUMENT37_the_knower_clicks_all_four_ways`; the file before is
  `tmp/Episode13-before-minted-through-the-device-2026-12-17.lean`; draft
  and controls in `claude/minted-through-the-device-draft-2026-12-17.lean`).
  The author: "mint 4 more facts thru the device. that should get you the
  final INFERRED FACT list"; the route, "list Prop -> Closure --- (last
  equivalence process).do_you_believe_it dunno dunno--> Prop -> FACT";
  "take the lasted minted Fact. Build another machine, go thru that line,
  get a prop turn it into a fact. with RFL, we need 4 more"; then "yes.
  then make a tape of those 5 facts. that is the fencepost, one more time
  ladies and gentlemen!" Claude first took four facts already on Episode
  8's tape and was asked "you did that 4 times?"; it had not.
  `minted_through_the_device the_last_fact : FACT` has for its truth
  `the_knower_clicks` of that fact's statement and `True` (the rung
  `pimp_my_proof` deals a lone statement), and for its click argument 37's
  proof, which runs through `do_you_believe_it?`. `the_first_minted` is
  minted from `zero`, and so on to `the_fourth_minted`;
  `the_page_and_four_more`; `the_final_list` (those 18 pimped);
  `the_five_minted` is Episode 12's `the_fencepost_of` on `zero` and the
  four. Theorems: `every_fact_minted_is_the_truth`;
  `the_page_and_four_more_is_the_whole_tape` (it is `the_epsilon_tape`);
  `the_final_list_has_no_odd_one_out` (its length twice is
  `the_macguffin`, and it cooks back with no `True` added);
  `the_fencepost_one_more_time_ladies_and_gentlemen!` (the five have
  `the_posts_in_the_fence` posts, the fencepost's second seat; the bent
  card and they are `the_macguffin`; the coefficient tape and they are the
  epsilon tape; they are the epsilon tape past the bent card). `propext`
  and `Quot.sound`. Controls refused: a minted fact as the truth by `rfl`;
  the minted tape as the epsilon tape by `rfl`; three mints cooked with no
  `True`; the five as the epsilon tape's tail by `rfl`; the five as long
  as the fencepost's first seat (`decide` proved it false). The installed
  file compiled in a scratch copy through the block; the rest was not
  compiled. Say with it: the mint never reads the fact it is handed
  (argument 37 clicks all four ways), so a false fact mints the truth too
  and the chain cannot fail; that the statement out of "that line" is
  `the_knower_clicks` is Claude's choice (the other candidate, the
  constant strictly under its gawk, mints the truth as well); the minted
  four equal Episode 8's four only by `propext`, rung 34's own being four
  copies of `FACT.Truth` by `rfl`; the tape is 13, 14 and 18 long (card,
  page, whole), and by hand against Card 7's counts these are the mass
  squared per unit of energy, the energy, and between them the five, the
  momentum squared (18 = 13 + 5 is 324 = 234 + 90 over 18); no theorem
  names a mass, an energy or a momentum. Evaluated and not stated:
  `the_slack 9` is below zero. The theorem's name is from the author's
  words; the other names and the margins are Claude's. Nothing committed.
- The scale from the five and the nine machines (17 December 2026, at the
  author's word, "this should provide the scale", then "Install it";
  Episode 13, right after
  `the_fencepost_one_more_time_ladies_and_gentlemen!`; the file before is
  `tmp/Episode13-before-the-scale-from-the-five-2026-12-17.lean`).
  `the_five_and_the_nine_machines_make_the_scale`, four clauses by `rfl`:
  `the_free_variable_count` is the reading's length times the length of
  `the_five_minted`; `the_express_route_station_count` is the facts from
  the inferred end less the final list's length twice;
  `all_possible_variables` is the first raised to the second; and that
  exponent is what is left of `from_the_inferred_end bent_card` once the
  page and four more are dropped from its front. `propext` and
  `Quot.sound`. A control (the final list taken off once) was proved
  false by `decide`, on the installed file. The installed file compiled
  in a scratch copy through the theorem; the rest was not compiled. Say
  with it: the scale is Episode 8's 10^24, (2 × 5)^(42 − 18); the five
  and the eighteen are now the device's, the forty-two is still Episode
  8's last thirteen tapes and nothing minted makes them; the two is
  `the_basis.the_reading.length`, and no theorem says it is the pair in a
  rung; `the_number_counted_as_naturals` and the pair still name Episode
  8's objects, so the seam is not filled by this. Name and margin are
  Claude's. Nothing committed.
- The tapes made here and the whirl, in scratch only (17 December 2026;
  `claude/the-tapes-made-here-scratch-2026-12-17.lean` and
  `claude/the-whirl-scratch-2026-12-17.lean`; nothing in the episode). The
  author: "there are INDUCTIVES that make those tapes. those inductives
  also make tapes here"; "you will get a list of list of lists"; "the
  machine will unfurl it correctly ... if you flatten it, you will see it
  is the right length"; "give it a whirl and lets see if we have a bug".
  `turned_along` hands each rung of `the_final_list` a process's own seed
  turned once more; thirteen inductives (Diatribe to Closure) by nine
  rungs, each read by Episode 8's reader. Lengths by `#reduce`: 117 tapes,
  294 facts (added by hand; 42 times 7). At rungs 4, 5, 7 and 8 the last
  four tapes are 13 facts; the reading is 1 (Episode 8's is 2) and the
  yarn 2 (Episode 8's 5). The whirl: Episode 8's own step with each tape
  read at the device's length, through its `lambda`. Episode 8's lengths
  give the known digits, standing at turn 7. Every device set fails: the
  second seat is nothing after one turn. A control (Episode 8's lengths
  with the reading 1) never stands and grows. So as unfurled by Claude it
  is a bug. Say with it: the seeds, the choice of which rows stand for
  which of the crank's seven tapes, and the 64 facts of rungs 1 to 25 kept
  from Episode 8 are Claude's; by hand, with a reading of one the step's
  fixed point has no square term.
- A handoff from another model, and what the gawk reaches (18 December
  2026; the author pasted the handoff with no word of their own; scratch
  only, `claude/the-gawk-reaches-two-arms-scratch-2026-12-18.lean`; nothing
  in the episode). The handoff (another model's, with the author's
  interpretation as it reports it, declared: "the device is the iterator of
  the inverse of the posit creation operator"; and c as "the causal
  partition itself, C or ¬C", with `outta_IP_Spaces`) asks for the number
  made without Episode 8 from the walk T F F T T (5 marks, 8 argument
  positions, 13 checking symbols, 18 in all), the weights 18 and 5 derived
  from what the machine keeps, and a symbol count of 3n+1; its files are in
  `/private/tmp/measurement-reading.p4rPoYDk/` and were not copied. Checked
  here: the whole of Episode 13 as of 17 December (md5
  `01bef135b4b849c6299fdb1a7dee6a45`) with `TheSplit.lean` appended
  compiled, exit 0, same digits and the 42; `Split.cannotReadTheSplit`
  bills `propext` and `Quot.sound`. Read by `#reduce`: by THEOREM37's own
  reader the knower's conclusion compiles to (271, 113) and the inference
  to (272, 113), (271, 113), the same for True, True and for True, False;
  the reader's constant and its gawk to (131, 53) and (139, 60). So the
  size of what a rung keeps does not tell a held implication from a failed
  one. `the_gawk_on_the_device_reaches_two_arms` (scratch; `propext`,
  `Quot.sound`): the gawk at a one on the truth stores the comparison; at a
  one on any fact that does not hold it stores `True`; the nowtrino's fact
  is the truth. Controls refused: either storing `False`. Say with it: the
  arm that stores `False` (true against a false nowtrino) is not reached on
  the dealt device, as Episode 12's margin above `do_these_click?` already
  says ("not yet a theorem ... the rule stays transcribed"); so the
  recording convention is still handed in, by the knower's false; the
  comparison stored in the first arm can itself fail, so "never stores a
  false statement" is not a theorem. The handoff's third item (a linear
  count, "finding a satisfying interpretation remains a separate question")
  runs toward the subject barred from the Lean and was not built.
- The tick is the two arms that cross (18 December 2026, at the author's
  word, "Draft it", then "Install it"; Episode 13, right after
  `ARGUMENT16_is_it_a_question_of_opposites?`; the file before is
  `tmp/Episode13-before-the-tick-is-the-two-arms-that-cross-2026-12-18.lean`;
  draft and controls in
  `claude/the-tick-is-the-two-arms-that-cross-draft-2026-12-18.lean`).
  Three one-line readers: `the_fact_on_top` (a relation's top fact, none
  for a one-like), `what_is_on_top_clicks`, `what_the_tick_weighs` (the
  bent card when what the tick wrote clicks, and the posts in the fence).
  `the_tick_is_the_two_arms_that_cross`, eleven clauses by `rfl`,
  `propext`: every zero-like ticks to argument 16's one, a one-like on
  `False`; every one-like ticks to a zero-like on `FACT.Truth` over the
  zero; the first leaves no fact on top and the second the truth; the
  clicks are `do_these_click? true false` and `do_these_click? false
  true`; the weights are `the_arm_weight true false` (the posts alone) and
  `the_arm_weight false true` (the bent card and the posts). Controls
  refused: the tick from zero weighing 18; the tick from one weighing 5;
  the tick from zero leaving its fact on top. The installed file compiled
  through the block; the rest was not compiled. Say with it: this is the
  theorem Episode 12's margin above `do_these_click?` said was missing,
  for the two crossing arms only; the tick always crosses, so T=T and F=F
  are not covered; the rule "a click carries the thirteen" is stated in
  `what_the_tick_weighs`, not derived; zero-like as true is Episode 12's
  orientation, and Episode 8's margin on `vanish` reads it the other way,
  which transposes the table; Episode 12's hand-written table was not
  touched. Names and margins are Claude's. Nothing committed.
- The polynomial reads back both arms (18 December 2026, at the author's
  word, "Draft it", then "Install it", after a second paste from the other
  model, `ReadTheArms.lean`, and the author's "i do believe we are getting
  very close"; Episode 13, right after `the_tick_is_the_two_arms_that_cross`;
  the file before is
  `tmp/Episode13-before-the-polynomial-reads-back-both-arms-2026-12-18.lean`;
  draft and controls in
  `claude/the-polynomial-reads-back-both-arms-draft-2026-12-18.lean`).
  `the_arm_that_clicks` and `the_arm_that_does_not` (what the tick from one
  and from zero weighs, as integers). `the_polynomial_reads_back_both_arms`:
  Episode 12's `the_residual_at` at nothing is the first and at one is
  minus the second; for every y it is the first times (y − 1)² less the
  second times y²; its front is their difference, its middle the first
  twice, its last the first; the difference is the bent card, the first
  twice is the table's trace, the first times the difference the table's
  determinant; it is above nothing at nothing and below at one. `propext`
  and `Quot.sound`. Controls refused: at nothing as the arm that does not;
  at one as that arm unsigned; one arm as the trace; the middle as the
  first arm once. The other model's file was compiled here after the tick
  block and holds (`propext`, `Quot.sound`). Say with it: any polynomial
  written c(y − 1)² − ty² returns c and −t at the two ends, so the content
  is the constraint (middle twice the last, front the difference), which
  the table's shape forces; the general clauses are `simp only` and `omega`
  on Episode 12's `Int` polynomial; the trace and determinant clauses are
  numbers agreeing by `rfl`; the reading is crossed (at nothing, the tick
  from one); no root is named; "cannot be independently planted" is the
  other model's and is not what the theorem says. Names and the margin are
  Claude's. Nothing committed.
- What it takes to change the polynomial (18 December 2026; the author:
  "what should be demonstrated at this point is it would require a
  significant reconfiguration of the device to change the polynomial
  substantially", then "i will work on the risk. go ahead and do both";
  and (declared) "13 is the length of the fence panel", and of the other
  model's uniqueness, "unique length"; all scratch, nothing in the episode).
  (1) The converse, `claude/no-other-two-arms-draft-2026-12-18.lean`:
  `no_other_two_arms_make_the_polynomial`, for any two integers, they make
  `the_residual_at` as first times (y − 1)² less second times y² exactly
  when they are `the_arm_that_clicks` and `the_arm_that_does_not`;
  `propext` and `Quot.sound`; controls (19 and 5; 18 and 4; 18 and 5 not
  making it) refused. Installed the same day at the author's word, right
  after `the_polynomial_reads_back_both_arms` (the file before is
  `tmp/Episode13-before-no-other-two-arms-2026-12-18.lean`). (2) An ablation, a measurement, one
  run each, in the scratchpad (driver and logs kept as
  `claude/ablation-driver-scratch-2026-12-18.py` and
  `claude/ablation-log-{tape,fence}-2026-12-18.json`): Episodes rebuilt by
  hand-run Lean into a scratch library, each failing declaration removed
  and the episode rebuilt until it builds. With `the_coefficient_tape` one
  fact longer: 5 removed in Episode 8 (of 69 theorems, 243 declarations),
  255 in Episode 12 (of 690, 1256), 14 in Episode 13 (of 197, 714); what is
  left of Episode 13 then prints 122.589016646475668212435469712 and 29
  where it printed the number and 42. With `the_fencepost_of` one post
  shorter: 317 removed in Episode 12, 13 in Episode 13. Say with it: the
  cutting is crude (from one top-level keyword to the next); it counts
  what breaks, not what it would take to restate each for the new length;
  Episodes 9 to 11 do not import Episode 8; the tape ablation changes one
  definition and the thirteen is held by others (the five Episode 8
  failures are those), so a truer ablation changes one of the last four
  rungs' readings. (3) The other model's `FencePanel.lean` (in
  `/private/tmp/measurement-reading.p4rPoYDk/`, not copied) compiled here
  after the whole of today's Episode 13, exit 0, `propext` and
  `Quot.sound`: a five-post fence has four steps; that many rungs from the
  inferred end are 3, 5, 3, 2, thirteen, equal to `the_differential_form`;
  with the gauss tape after it is the memory tape; a tape writes or
  executes as that one exactly when it is thirteen long. That is the
  author's "unique length". It still reads the thirteen off the ladder's
  rungs, and it is in `Nat`, `simp` and `rintro`, not the device's speech.
- The reading of two, in scratch only (18 December 2026, at the author's
  word, "Look for it"; `claude/the-reading-of-two-scratch-2026-12-18.lean`,
  compiled after Episode 13's first 2328 lines with arguments 1 to 33 as
  local instances; nothing in the episode). On the dealt process (heartbeats
  begun at the origin, Episode 9 line 791) the readings are 0, 1, 1, 1. On
  the same rung's process built afresh with the heartbeats begun at its own
  first turn (a distance, the shape of Episode 7's `THE_MEASUREMENT`, line
  901, which Episode 9 does not carry), the readings from the distance are
  1, 1, 2, 2 and from the origin 0, 2, 2, 2; the turn is fixed from the
  second; the reading there is [truth, truth] and its length is
  `the_basis.the_reading.length`, all by `rfl`. Controls refused: two after
  one turn; two on the dealt process after three. Say with it: the speed's
  momentum seat takes what was in the last seat, and the last seat is the
  process's own heartbeats, so the reading is one more than the seed's;
  `{ p with in_heartbeats := … }` keeps the old turn and was wrong at
  first. The seed is Claude's choice; that it is the right one is not said.
- The whirl rerun with the reading of two, in scratch only (18 December
  2026, at the author's word, "Rerun the whirl";
  `claude/the-whirl-rerun-scratch-2026-12-18.lean`, on Episode 8's `.olean`;
  a computation by `#eval`, no theorem). With the reading 2 and nothing else
  moved, every device set still fails (second seat nothing after one turn).
  With the lengths (yarn 5, memory 18, reading 2, card 13) the step stands
  at the known digits whatever the total is (34, 36, 42, 294 tried; the
  start moves, 490 to 1790 over 324, and it stands on turn 7 or 11). Any
  one of the four moved breaks it: yarn 2 or 4, none; card 11, none;
  reading 1, grows and never stands; memory 17 stands at 112.248539,
  memory 15 at 70.882703. Say with it: so the digits need four lengths and
  not the census of 106; three of the four are now made on the device (13
  the page less its fencepost, 18 the page and four more, 5 the five
  minted, 2 the reading from the distance seed), but the unfurling of
  17 December reads the yarn as 2 and the memory as 15, and which device
  tape stands for which of the crank's is still Claude's choice.
- Do the factors multiply (18 December 2026; the author, with three pastes
  from another model on Schwarzschild-de Sitter: "what if dark energy is a
  multiplicative schwartz coupling, instead", "see instructions.pdf for the
  construction", then "Look for it"; scratch only,
  `claude/the-factors-compose-as-speeds-scratch-2026-12-18.lean`, on
  Episode 12's `.olean`; `propext`). Episode 12 already has
  `the_interval_is_multiplicative`. New in scratch: the outer radius by
  itself under `the_absurd_product` is eighteen times (23, 2); 23 is the two
  crossing arms added and the interval of (23, 2) is the bent card squared;
  for any two pairs the first seat of the product is the first seats
  multiplied and `the_round_trip` times the second seats. Controls proved
  false by `decide`: the factors multiplying plainly ((13/18) squared after);
  the first seat gaining nothing. By hand, not in the Lean: with beta
  squared the round trip times the second seat squared over the first
  squared, the intervals multiply and the factors 1 - beta squared compose
  as (1 - a)(1 - b) / (1 + sqrt(ab)) squared, the addition of speeds; the
  reading by itself goes from 13/18 to (13/23) squared. Read with a = r_s/r
  and b = k r squared that gives a first cross term in the root of r, not
  linear in r; the reading and "dark energy" are the author's question, and
  no theorem names a radius, a mass or a coupling.
- A line of paths (18 December 2026; the author: "i think you should
  follow that boost because the three term recurrence is at the very bottom
  of this search. from here, look through episodes 4 and 5, read the
  patter, and see if you can figure out how to get a List SpaceTimePath to
  do something clever"; scratch only,
  `claude/a-line-of-paths-scratch-2026-12-18.lean`, on Episode 8's
  `.olean`). Read first: Episode 4's geodesic holds two paths (its margin:
  "A little four point time stencil: before now later after"), and Episode
  8's `stokes` reads a geodesic as its fact and both paths' facts. So a
  list in which each stop is a geodesic over the two stops before it has
  lengths 1, 2, 4, 7, 12, 20, 33, 54, and each with its own fact counted is
  the two before it (`a_stop_is_the_two_before`, for any two paths;
  `propext`, `Quot.sound`): 2, 3, 5, 8, 13, 21, 34, 55. By `decide` the
  first, third and fifth of those are `the_basis.the_reading.length`,
  `the_dimensions_of_universe` and `bent_card`. Controls proved false: 22
  for 21; a blackhole sharing a fact. Say with it: the seed (an Einstein
  and a white hole on it) and the list are Claude's; the device's own
  `the_stop_after` does not make the list, since its destination is fixed
  and it settles at four; small numbers are thick with Fibonacci numbers,
  so the matches (2, 5, 13, and by hand 8, 21, 34 against THEOREM36's 8,
  half of 42, and the closure's 34) are readings that fit, found after
  knowing the counts; 18 is not on the list and is 13 and 5; by hand it is
  the sixth Lucas number, as are the 7, 11 and 29 seen elsewhere, not
  checked on the device. Nothing joins the line to the boost (19, 2).
- `pimp_my_proof` on the line (18 December 2026; the author: "List
  SpaceTimePath -> Abstraction/YarnTheory -> List SpaceTimePath? these two
  need to be the same, i believe that is what we are looking for? The
  abstraction is concatenation of lists, see?", then "this is the add a
  TRUE in pimp my proof at the end", then "Run it"; scratch only,
  `claude/pimp-on-the-line-scratch-2026-12-18.lean`, after Episode 13's
  first 573 lines). The line's tapes are 1, 2, 4, 7, 12, 20, 33, 54, 88,
  143 long; padded 2, 2, 4, 8, 12, 20, 34, 54, 88, 144; rungs 1, 1, 2, 4,
  6, 10, 17, 27, 44, 72. The `True` is added at every third stop only, and
  there the padded tape is as long as the stop with its own fact counted
  (2, 8, 34, 144). By `rfl`: the fourth stop cooks back as its tape and
  `True`, the fifth as its tape; the sixth stop's rungs are the rungs of
  (its fact and the fourth stop) followed by the fifth stop's. Controls
  refused: the fifth stop split the same way (the pairing runs across the
  join); the rungs as half the counted lengths; the fifth cooked with a
  `True`; the truth's own statement as `True` by `rfl`. Say with it: the
  truth's statement is `true = true` (Episode 1, line 117) and the pad's is
  `True`, one proposition only by `propext`, so the stop's own fact is not
  the pad's `True` by definition; every fact on the line is the truth, so
  otherwise only lengths are read; a stop splits cleanly into its two paths exactly when
  the path before is odd, which is the stop after one that took the
  `True`; Claude's reading, not the author's, and by reading the code
  only: the yarn keeps paths whole and the abstraction keeps the run-
  together tape, so the two routes agree only where the cut can be read.
- KrylovJet, from another model (19 December 2026; the author attached
  `KrylovJet.zip` with the other model's report, "from the new astra model
  at openai", and no instruction; the two Lean files and the README are
  copied to `claude/KrylovJet-from-another-model-2026-12-19/`; its
  `verify.py` was not run). Checked here: the files hold only definitions
  and theorems, with new structures of their own, `simp` and Lean's `Int`;
  the standalone file and the Episode 12 adapter compiled together after
  `import Measurement.Episode12`, exit 0, 93 theorems, all 32 printed bills
  `propext` and `Quot.sound`. By hand its three main claims hold and are
  standard: a polynomial's value and first variation at a table are read
  off the block table (A, 0 || E, A), so they depend on the polynomial only
  modulo the minimal polynomial squared, a cubic; with m = z^2 - 36z + 234
  and J = z^3 - 54z^2 + 702z, J' = 3m, so (J + m^2/24)' = (z/18) J' because
  m' = 2(z - 18); the action's variation is E between two clocks less 90 E,
  whose square is -180 times itself. Say with it: J' is nothing at the
  table, so the multiplier z/18 multiplies nothing there, which is the
  file's own indistinguishability theorem; z/18 at the two roots is 1 plus
  and minus the root of 5/18, the roots restated, and 13/18 is the same
  13/18 as before; the zero slope at nothing that picks 1/24 is an added
  hypothesis, as the file says; "dark energy" is in the report only. It is
  not in the device's speech and nothing of it is in an episode.
- The author, of the entry above (19 December 2026; declared): "there is
  no zero in the device"; then "we are going to get you a weak operator
  norm that allows you to approximate this." So Claude's "J' is nothing at
  the table, so the multiplier multiplies nothing" is withdrawn: on whole
  numbers m is never nothing (it is (z - 18) squared less 90; nearest -9),
  the residual reads 18, -5, -2, 27 at nothing, one, two, three, and the
  root is never written, so at every place the device reads the slope is
  something. The other model's zero slope at zero is then a condition at a
  point the device does not have. No norm is on the device and none is
  built; do not say the device has one.
- The author (19 December 2026; declared): "triangulation is th algorithm:
  euclid's algorithm through triangles." Beside it, Claude's and by hand,
  nothing run: Euclid's step with no stopping rule on the root of the round
  trip against one takes 9, then 2, 18, 2, 18 for ever; the pairs it writes
  are (9, 1), (19, 2), (351, 37), (721, 76), each the last taken so many
  times and the one before, a three-term recurrence; their intervals are
  -9, 1, -9, 1; (19, 2) is Episode 12's `the_boost`, and -9 is the nearest
  m comes to nothing on whole numbers. That the 2 and 18 are the reading
  and the arm that clicks is a reading that fits. Nothing is built.
- WeakCross, from the same model (19 December 2026; the author attached
  `WeakCross.lean` and the report, with "I am assured by GPT that you can
  get the Sobolev semi-norm of the operator whose inverse the device
  iterates"; copied beside KrylovJet in `claude/`). Compiled here after
  KrylovJet's body: its 13 theorems hold, `propext` and `Quot.sound`. By
  hand: the mixed variation of m squared with the identity is 4L + 720E,
  so "E is recovered from two projections" is L/-180 and its complement
  added, true of any such L. Its `minusForm E E` is 90 (a - d) squared and
  (18b - 5c) squared; Claude's `minus_cauchy` beside it (scratch,
  `propext`, `Quot.sound`): the form on E by the form on F, less the mixed
  one squared, is 90 times a square, so the form is a semi-norm squared
  with no root taken; its kernel is what commutes with the clock (the
  file's `weak_kernel`). Evaluated: 360 on the sign table, nothing on the
  clock, the identity and the table. By hand only (Lean's `omega` did not
  close it): twice the form is the weighted square of the bracket with the
  clock, which is why it has the shape of an energy semi-norm. Control:
  the sign table at nothing, proved false. Say with it: it is a form on
  two-by-two integer tables at one table, the plus sign where the interval
  has a minus; L has a kernel, so it has no inverse, and nothing says the
  device iterates one; "Sobolev" and that sentence are the other model's.
- The author (19 December 2026; declared): "we are getting you the fact
  that you are near a stationary point with 0 derivative making your
  Sobolev norm an actual ruler in the weak sense." Beside it, read in the
  other model's files and not on the device: `J_is_stationary` (the slope
  is nothing at both roots, written as pairs), and
  `measured_clock_response` (the action does not vary in any direction
  built from the clock, which is the semi-norm's kernel). Claude's, by
  hand: the semi-norm is blind exactly where the action does not vary to
  first order, so the pair is a ruler for everything else; "near" has a
  size on whole numbers, since the slope is 3m and m is never nearer
  nothing than -9. Nothing is built; the device's own ruler is
  `using_a_bullshit_ruler`, and nothing joins the two.
- An article for Entropy (19 December 2026; the author asked whether one
  could be got, "called like \"An Entropic Description of Formal
  Language\""; then, declared: "The Causal Law of the Flying Spaghetti
  Monster yields conclusions indistinguishable from the Stonk Efficiency
  Hypothesis: Number go up"). Claude's answer, which stands: feasible if
  narrow (one construction, an entropy defined as what a reading cannot
  tell apart, a theorem that it does not decrease under reading, the
  knower's bit as the bit never recovered), with the number and the
  physics readings left out; the device has no entropy as a theorem today.
  Beside the sentence: the causal law is the author's "this -> that"; the
  earlier "number go up is the click of this"; a record's tally cannot
  decrease (Card 7). No theorem names a market or a hypothesis about one.
  Nothing is drafted. The author then corrected Claude, who had taken the
  sentence for a subtitle (declared): "no, An Entropic Description of
  Formal Language. we derive two \"natural theorems\" from description:
  physics and number go up. number go up is, in the literature, the Stonk
  Efficiency Hypothesis." So the title is that alone, and the paper's
  shape is one description and two natural theorems. Claude's earlier
  advice to leave the physics out is overruled by the author for one of
  the two; "natural theorem" is the author's term and is not defined.
- WeakRuler, from the same model (19 December 2026; the author attached
  `WeakRuler.zip` with the report and no word of their own;
  `WeakRuler.lean` copied beside the others in `claude/`; KrylovJet and
  WeakCross inside the zip are byte for byte the earlier ones). Compiled
  here, the three bodies in one file: exit 0, its 18 theorems hold,
  `propext` and `Quot.sound` (two `propext` alone). What they say, checked
  by hand: a polynomial whose slope is nothing at both roots has, at the
  table, the variation d times (E between two clocks less 90 E), d its
  top register; so its pairing against any test table is 90 d times the
  minus form (`stationary_ruler`), it is nothing on every table of no
  length, and that last holds only of such polynomials
  (`stationarity_iff_kills_null`); adding the anticommutator of any table
  with the clock does not change the bracket with the clock
  (`gauge_invariance`), and the variation is the one table in the fixed
  gauge solving 360 U = b times the double bracket (`unique_solution`).
  Say with it: it is linear algebra on a four-register panel at one
  table, and the "inverse" is division by 360 on the part that
  anticommutes with the clock; stationarity is exact, at the roots written
  as pairs, not the author's "near"; with d nothing the ruler reads
  nothing (its own `flat_counterexample`, m squared); the symmetry is
  still the clock's, which squares to plus 90, a boost and not a turn; the
  report's Weierstrass argument is in its README only and was not checked;
  "you've closed the logical loop" is the other model's.
- What lambda computes (19 December 2026; the author, after the WeakRuler
  report: "then tell me what lambda computes in the readers_understanding";
  read in Episode 8, lines 1212 to 1304; by hand, checked against the
  whirl's second reading 166.553119). `lambda : List FACT -> Term` is the
  only thing the step ever asks of a tape; at `Nat` it is `List.length`
  and on the card `the_length_of_the_argument`. With c, m, r the lambdas of
  the coefficient tape, the memory tape and the reading, the step sends
  x over y to (c t^2 - m) over r (c t - m). With r two that is Newton's
  step t - P/P' on P = c t^2 - 2 m t + m, the residual 13 t^2 - 36 t + 18,
  and the two is the two of the slope 2 (c t - m). In the table's
  coordinate it is Newton's step for the stationary point of the other
  model's action J, whose slope is 3m. The guard is the step's size times
  the scale and the fencepost's first seat under the fencepost's second:
  it stands when near, and never at. Say with it: lambda reads how many
  and never which, so it is additive over tapes run together and blind
  to the facts; that this is the author's weak ruler, and the slope the
  operator whose inverse the device iterates, is Claude's reading.
- The author (19 December 2026; declared): "the ruler for the computation
  is the speed of the computer. the speed of the computer is a property of
  a) electrons b) electrons c) electrons d) all of the above". Beside it,
  already on record: the guard's scale decides the turn the step stands on
  (the clock as the scale, 13 December, scratch, a measurement); the
  heartbeats for one evaluation held across runs while the nanoseconds
  moved; the author's "ns a heartbeat is the coupling we are looking for".
  No theorem names an electron or a speed, and the clock is a measurement,
  not a receipt.
- Ruler and measurement, corrected (19 December 2026). Claude called
  lambda "the ruler" and then listed "the two rulers are not joined" as
  the first thing missing. The author: "NO! the ruler comes from the gauge
  equation. the _MEASUREMENT_ is what you just described" (declared). So:
  the ruler is the gauge equation's (the semi-norm with the gauge fixed by
  stationarity); the measurement is lambda reading the tapes and Newton's
  step with its guard. Never call lambda, the scale or the step the
  ruler. They are two different things by design and are not to be
  "joined" as one; what is open is the measurement read against the ruler.
- The author, right after (19 December 2026; declared; relay, do not
  gloss): "the ruler is SHOWN TO BE THE ... IDEA OF THE ELECTRON". The
  argument as the author has now given it, in order: the ruler comes from
  the gauge equation; the measurement is lambda and Newton's step; the
  measurement's own stopping rule is the speed of the computer, a property
  of electrons; the ruler is the idea of the electron. Beside it: Episode
  7's margin, "we can _define_ the electron to be _minus 1-ness_. The
  device does"; the other model's `unique_solution` (one table in the
  fixed gauge), in `claude/` and not on the device. No theorem names an
  electron; that the gauge equation's ruler is its idea is the author's.
- The author (19 December 2026; declared): "now, the fact that the
  computation stops means that 3 is inferred from that" (3 being: the
  measurement's stopping rule is the speed of the computer). So step 3 is
  an inference from halting and not an experiment; Claude's call for a
  sealed test of it is withdrawn as beside the point. Claude's, by hand
  and not built: the step returns its input either because the guard held
  or because the pair is a fixed point of Newton's step; a fixed point
  would be a root of the residual in whole numbers, and there is none
  (90 is not a square); so if it stands, the guard held, at a finite
  scale. That would be a theorem on the device with no clock in it.
- What lambda is, read again (19 December 2026; the author: "the fact the
  computation stops means that it is bounded, _NOT THAT THERE IS A RULE
  THAT IT SHOULD_. that is lambda, the inferred ... rule"; "the fact you
  are stationary turns the sobolev norm into a distance"; "read the bent
  card and see what lambda is. it is the thing at the bottom that is going
  around a loop that we are counting"; all declared). Read in Episode 8,
  lines 1212 to 1340: the crank is `(List.replicate
  episode8_description.length ()).foldl (fun x _y_ => step x) start`, a
  tape of units as long as the description, folded; the unit `_y_` is
  never used (the margin: the unused variable is the variational
  solution); the guard does not end the fold, it returns the pair it was
  handed and the fold goes on to the end of the tape. So Claude's "the
  guard is the stopping rule" and "a Cauchy test" are withdrawn: the
  computation is bounded by the description's own length, and no rule
  stops it. `lambda` at `Nat` is `List.length`, one more for every cell
  gone past; the margins speak of three lambdas (add, subtract, multiply),
  "if all three were the Natural counting function: succ", composed to
  show the fourth, division. Also withdrawn: Claude's doubt that the gauge
  is the clock's boost; the author's point is that stationarity makes the
  semi-norm a distance, and what keeps a distance is a turn.
- The close of the argument, as the author gave it (19 December 2026;
  declared; relay, do not gloss). Asked "what is being measured at the
  bottom of the stack?", Claude answered `rfl`, the mark repeated, and was
  told: "ON THE COMPUTER. FOLLOW ALL THE WAY DOWN." The answer the author
  wanted: an electron going round a loop (the fold is a machine loop, the
  loop is clocked, the clock is charge going round a circuit, and that is
  what is counted). Then: "and that is represented by QED which you just
  derived by the same operation." So, in the author's order: the
  description, read as physics, is QED; the thing counted at the bottom of
  the machine running the description is an electron going round a loop;
  QED is the description of that; the deriving and the measuring are one
  operation. The Lean stops at `rfl`; everything below it is the machine
  and is the author's inference.
- What is missing for the goal, read off the episodes (19 December 2026;
  the author: "read the episodes very closely and tell me what you think
  is missing to complete this thing"; read by margins and theorem
  statements across Episodes 1 to 13, proofs not read, nothing compiled,
  nothing built). Found already in Episode 12, which Claude had been
  crediting to the other model's files: the action and its slope
  (`the_cubic_action`, `the_residual_is_the_derivative_of_the_action`); no
  root (`the_round_trip_is_not_a_square`,
  `the_written_reading_is_not_a_ratio`); Galerkin
  (`the_four_readings_are_square_to_each_other`,
  `the_residual_is_the_turn_and_is_square_to_the_rest`); three semi-norms
  (`the_frame_gives_the_semi_norm`, `the_semi_norm` on the ring of four,
  `the_semi_norm_is_the_comparison_read_one_way`); the roots as stationary
  values (`the_roots_are_reached_on_the_diagonals`); the guard read one way
  and both ways (`one_way_the_guard_reads_the_step`,
  `at_Int_the_scale_is_never_read`); two first variations and the
  convective term; the residual as a rate being the table as a line
  (`the_residual_as_a_rate_is_the_table_as_a_line`); the clock a root of
  the round trip; the table less its other orientation is the bent card
  times the quarter turn (`the_antisymmetric_part_is_the_quarter_turn`).
  Episode 13 has the two variances by name
  (`the_apparent_difference_of_proposed_covariance`, the stays' difference,
  nothing; `..._contravariance`, the crossings' difference, thirteen) and
  the one way between them. Claude's list of what is missing: (1) the
  join: nothing says Episode 4's `Variation` and `Du` are the variation of
  Episode 12's action, so the functional is several objects; (2) no
  theorem says the two variances are two variations of one functional
  differing by the cross term, though the thirteen quarter turns is there;
  (3) no step from the weak form to the strong (no summation by parts
  found), and the strong-form pieces are derived from the residual, not
  from the residue; (4) nothing says the fold runs the description's
  length and is not stopped, and Episode 12's margins call the guard "the
  halting test"; (5) no one theorem that lambda and the reader's bit are
  fixed and the knower's free; the knower's choice of root has no twin in
  Episode 13; (6) the number is still from Episode 8's tapes; (7) no
  entropy and no "a record only grows" in the Lean. That the residue is
  the thirteen quarter turns is Claude's reading.
- The author, of the list above (19 December 2026; declared; relay, do
  not gloss): of item 6, the number from the device's own tapes, "don't
  aim for 6, you can't. you can only fail to miss it"; of item 7, "Number
  go up is the second law of thermodynamics, just the reciprocal". So: do
  not work at making the number come out of the device's own tapes, and
  do not list it as a piece of work; it is what is left when the rest is
  done. And the paper's second natural theorem is the second law read the
  other way up. No entropy is defined in the Lean and none is built.
- The goal's short theorems, in scratch only (19 December 2026, at the
  author's word, "you're all clear kid, let's blow this thing and go
  home"; `claude/the-goal-of-the-argument-{draft,controls}-2026-12-19.lean`;
  compiled after Episode 13's first 572 lines, exit 0; nothing in an
  episode). `a_turn_of_the_crank` (Episode 8's step on the card).
  `bounded_and_not_ruled`: the crank on the card is the fold over a tape
  of units as long as the description; a tape run on is the fold carried
  on; a pair that stands stands for every tape after. `a_turn_is_newtons_step`
  (on integers): the trace is the reading by the memory, and this over
  that less the residual over its slope is the step's two seats.
  `the_two_variances_differ_by_the_bent_card_a_quarter_turn`: Episode 13's
  covariance difference is the table's stays' difference, nothing; its
  contravariance difference is the crossings' difference, the bent card;
  the full table less its other orientation is that many quarter turns
  (`propext` only). `the_difference_moves_off_the_test_field` and
  `the_semi_norm_is_the_field_against_its_second_difference` (the ring of
  four; summation by parts). `only_the_knowers_bit_can_vary`: a tape's
  length is the same whatever its facts mean; the reader adds no digit;
  the knower's two statements come back; handed true and true the
  inference holds, handed true and false it does not. `propext` and
  `Quot.sound`. Controls refused: the tape one longer; the step with a
  reading of three; the covariance difference as the bent card; eighteen
  quarter turns; the difference moved with no turning over. Say with it:
  each gathers or restates what held; "bounded" says the fold is as long
  as its tape, not that the pair ever stands; "cannot vary" for lambda
  and the reader is one theorem each, already Episode 12's; Newton's step
  is on integers, where the device's own guard never lets the step be
  taken. Not done, and not faked: that Episode 4's `Variation` and `Du`
  are the variation of Episode 12's action; the residue carried to the
  strong form. Names and margins are Claude's.
- The one functional (the author, 19 December 2026, when Claude listed it
  as not done; declared): "the one functional is the lambda term in the
  readers experience". That is Episode 8's `fun x _y_ =>
  the_device_computing_the_next_configuration Term lambda scale x`, one
  term written for any `Term`. So Claude's search for a join between
  Episode 4's `Variation` and Episode 12's action is withdrawn as the
  wrong search. Beside it, already receipts: the guard inside the term is
  (x y' - x' y) + (x' y - x y'), a cross product of the pair with the pair
  after it, taken both ways round; dealt at `Int` it is nothing
  (`both_ways_the_step_is_zero`, `at_Int_the_scale_is_never_read`,
  Episode 12) and dealt at `Nat` or on the card it is the size of the step
  (`one_way_the_guard_reads_the_step`; Episode 13's
  `the_bracket_on_the_card_is_the_distance`). That these two deals are the
  two variances, and the guard's bracket the cross product residue, is
  Claude's reading.
- The goal's theorems installed, and the residue joined (19 December
  2026, at the author's word, "seriously, keep chugging"; Episode 13,
  `only_the_knowers_bit_can_vary` at the end of `the_trick_to_monte` and a
  new section `the_goal_of_the_argument` right after it; the file before
  is `tmp/Episode13-before-the-goal-of-the-argument-2026-12-19.lean`).
  The six of the entry "The goal's short theorems" as drafted, and two
  more. `the_pair_against` (a pair, a table and the pair after, one line).
  `the_guards_bracket_is_the_residue`: a pair against the quarter turn
  against the pair after is the guard's second bracket (the next's first
  seat by this second, less this first by the next's second); and the
  pair against (the full table less its other orientation) is the bent
  card of that. `after_a_turn_the_residue_is_the_residual`: with the pair
  after being the step's two seats, the bracket is the second seat times
  the residual, 13, 36, 18. `propext` and `Quot.sound`. Controls refused:
  the bracket with its sign turned over; the residual with 19. The
  installed file compiled through the block, exit 0. Say with it: so the
  guard's bracket in the lambda term, the quarter turn the two variances
  of the table differ by, and the residual are one thing by three
  theorems, on integers; that this is the author's "variational cross
  product residue" is Claude's reading; the arithmetic is Lean's `Int`
  with the numerals written in the proofs. Names and margins are Claude's.
  Nothing committed. The author must reload Episode 13 before saving.
- The strong form, and the whole file (19 December 2026; Episode 13, last
  in `the_goal_of_the_argument`; the file before is
  `tmp/Episode13-before-the-strong-form-2026-12-19.lean`).
  `the_residual_is_the_rate_exactly_where_the_line_holds`: for a value,
  its slope and its bend, the residual at (less the slope, the bent card
  of the value) is the bent card of (the slope squared less the bend by
  the value) exactly when the value times (the bend and the table's trace
  of the slope and the table's determinant of the value) is nothing; on
  Episode 12's `the_residual_as_a_rate_is_the_table_as_a_line`. `propext`
  and `Quot.sound`. Controls refused: the line with 235; the residual as
  the rate at a value of one with no slope and no bend. The whole of
  Episode 13 as installed before this theorem (md5
  `0f04515fdc891b74dae9661677983af3`) compiled, exit 0, the same digits
  and the 42; after this theorem (md5 `e836dcf811e22bb5c2501079179fe882`)
  it was compiled through the block only. Say with it: it is an equation
  at a point on three integers, with nothing differentiated; that the
  line is the fluid's and the clock's root Dirac's is Episode 12's margin
  and the author's; the sign of the line's middle term is Episode 12's.
  So of the list of what was missing, (1) is the author's lambda term,
  (2) to (5) have theorems, (6) is not aimed at, (7) is not built. Name
  and margin are Claude's. Nothing committed.
- The -p lg p relation (19 December 2026, at the author's word, "we need
  the -p lg p relation now"; Episode 13, in `the_trick_to_monte` above
  `only_the_knowers_bit_can_vary`; the file before is
  `tmp/Episode13-before-minus-p-lg-p-2026-12-19.lean`). `a_pass` (pimp the
  tape and read off what was inferred) and `halved_so_many_times` (a fold over a
  tape of units, as the crank is; first installed as `so_many_passes`,
  which Episode 13 already had lower down and which broke it until
  renamed). `a_pass_leaves_half` (twice what a pass
  leaves is the tape, or the tape and one). `number_go_up` (the author's
  phrase as the name): of two tapes, the longer never comes out the
  shorter after the same passes. `minus_p_lg_p`: one statement takes no
  pass; if a tape comes to one in so many passes, a tape twice as long
  comes to one in one pass more; number go up; eight statements come to
  one in three passes and to two in two. `propext` and `Quot.sound`.
  Controls refused: eight to one in two passes; a pass on three leaving
  one and a half; four no longer than one after a pass. Compiled through
  the block; the file below it was not recompiled. Say with it: lg is the
  count of halvings and p is one of so many, so this is the relation for
  equal shares only, where the sum of -p lg p is lg of how many; no p
  that is not one over a count, no sum of unequal shares, and no entropy
  of a reading is defined; the passes are enough to reach one, not shown
  to be the fewest; that p is one of so many and lg the passes is
  Claude's reading of the author's five words. Names and margins are
  Claude's but `number_go_up`. Nothing committed.
- What is dropped (the author, 19 December 2026, of step 2; declared):
  "the thing that is dropped is _phase_. i believe you are missing the
  stationarity assumption of euler-lagrange." Beside it, receipts already
  held: the step the formula checks reads no turn and the table reads
  thirteen of it (`the_step_reads_no_turn_and_the_table_reads_thirteen`,
  Episode 12); what is left of the table when everything the step can
  write is taken away is the turn, square to the rest; "a link's phase is
  the turn by an angle" (Episode 12's margin); and argument 24 is named
  `ARGUMENT24_the_stationary_assumption` by the author, where the
  gate-keep is fixed in one and `red_pilled?` reads the lid and never the
  spline. Claude's reading, nothing built: what the Galerkin reading
  drops is the quarter turn's share, which is today's residue; a pair and
  the pair after are one ratio exactly when the guard's bracket is
  nothing, so a ratio is a pair with its common factor dropped; and
  since the bracket after a turn is the residual, which is never nothing
  on whole numbers, "the bracket is nothing" can only be assumed and is
  never a fact, and the guard is where the device assumes it. No theorem
  says any of the last sentence.
- The intermediate value and the chain rule (19 December 2026, at the
  author's word, "intermediate value theorem gets you the chain rule in
  galerkin, right? go ahead and write the lean"; Episode 13, last in
  `the_goal_of_the_argument`; the file before is
  `tmp/Episode13-before-the-chain-rule-2026-12-19.lean`).
  `between_under_and_over_one_step_goes_across` (any reading of tapes of
  units under at the empty tape and not under at some tape has a tape
  where it is under and one more unit where it is not; `propext` only).
  `it_goes_across_and_there_is_no_zero` (Episode 12's `the_mirror_residual`
  is under at two, over at three, and nothing at no whole number).
  `across_a_panel_the_action_is_the_step_by_the_residual_tested` (the
  cubic action across two half steps is the step by the residual at both
  ends and four times in the middle). `where_the_panels_end` and
  `the_residual_tested_along` (a fold and a structural recursion).
  `the_chain_rule_along_the_tape` (for any list of half steps, the action
  at the end less the action at the start is the residual tested along).
  `tested_to_nothing_it_goes_across_inside_the_panel` (if the residual
  tested over a panel is nothing, it is under at one of the three places
  and over at another). `propext` and `Quot.sound`. Controls refused: a
  zero at two; the middle counted twice. A third control was not a
  control (no decision procedure) and counts for nothing. Say with it:
  the panel rule is Simpson's, exact because the residual is a quadratic;
  the chain rule here is a telescoping sum, not a derivative of a
  composite; the intermediate value gives a step across and never a
  value, and with no zero that is all it can give; the reading "tested to
  nothing" is a hypothesis nothing on the device supplies; all on Lean's
  `Int`. Whether this is the chain rule the author means is not settled.
  Names and margins are Claude's. Nothing committed.
- The whole of Episode 13 compiled with the day's installs (19 December
  2026): md5 `53181099948a05cec82d53c0e9e19be5`, `lake env lean -M 1500
  -DautoImplicit=false`, exit 0, no error and no warning, the same digits
  and the 42. The compile before it failed with 29 errors, all from
  Claude's `so_many_passes` shadowing the author's definition of that
  name lower in the file; Claude's is now `halved_so_many_times` (the
  file before the rename is
  `tmp/Episode13-before-the-halving-renamed-2026-12-19.lean`). The lesson:
  before installing a name, grep the whole file for it, and compile the
  whole file, not only through the block. The `.olean` was not rebuilt.
  Nothing committed.
- WhatComesHome, a report from the other model (19 December 2026; pasted
  by the author with "i believe we are starting to turn the corner
  here"; the file `WhatComesHome.lean` was not attached and is not in
  `/private/tmp/measurement-reading.p4rPoYDk/`, so nothing of it was
  compiled or read). Its claims: the table less its other orientation,
  put on the phase index of the box of eight, is thirteen times the time
  current of the Dirac action; for a closed walk of k crossings the time
  current or the first spatial current applied k times is the
  quarter-phase walk; two orders of two spatial currents over four
  crossings give opposite signs; and its question, whether the device
  already holds the order, to be looked for "inside the multiplicities of
  the arms". Claude's judgment, by hand from Episode 12 and nothing run:
  the first is close to definitional, since Episode 12 lays the box of
  eight with "the quarter turn of that table be i" and defines a current
  as i times the time gamma times the direction's gamma, so the time
  current is i up to sign; the second follows from any operator that
  squares to minus one together with `every_closed_walk_turns_evenly`,
  so the agreement on every count is not more evidence than those two;
  the third is the real question. Beside it: Episode 12's margin, "the
  crossing is counted, not clicked ... the count multiplies arm weights
  and evaluates no comparison", so the count of walks commutes and holds
  no order; a walk on two coins must alternate its two crossings, so it
  has no second order to choose; and the goal says only the knower's bit
  can vary, so Claude expects the order to be handed in and not found.
  That is a prediction, said before anything is run.
- WhatComesHome, compiled, and a test beside it (19 December 2026; the
  author attached `WhatComesHome.lean`, "the lean for you to chew on";
  copied to `claude/KrylovJet-from-another-model-2026-12-19/`, with
  Claude's `claude-beside-whatcomeshome-scratch.lean`; nothing in an
  episode). Read first: definitions and theorems only, importing Episode
  12. Compiled against Episode 12's `.olean`: exit 0, twelve bills
  printed, ten `propext` and `Quot.sound`, two `propext`. What it shows,
  as read: the time current is the i of the box of eight; the first
  spatial current is that i signed by the first index; the second
  switches the first two indices and turns back; the table less its other
  orientation on the phase index is the bent card of the time current;
  the two currents the device's Dirac action uses commute; X Y X Y is
  minus and X X Y Y is plus. Its last theorem, that no reading of length
  and crossings gives both, says only that the two differ. Claude's test
  beside it (scratch; `propext`, `Quot.sound`): the two spatial currents
  anticommute; read a crossing as one switch and one read of the coin (X
  after Y, or Y after X) and there and back is twice in time either way,
  so on every even count it is the quarter-phase walk; the word X X Y Y is
  not twice in time (refused). Control refused: one crossing alone as the
  time current. Say with it: Claude's prediction above, that the order
  would have to be handed in, was half wrong: among the two words the
  device's own phase picks the alternating one and nothing is handed in,
  provided a crossing is one switch and one read; that proviso is
  Claude's choice and is the whole of the reading; the action as dealt
  uses only two currents that commute, so the question does not arise
  inside it; which of switch-then-read and read-then-switch comes first
  makes no difference on a return.
- The knower's bit is which comes first, in scratch only (19 December
  2026; the author, of the switch-or-read order: "you found the only bit
  that can vary" (declared), then "Draft the join";
  `claude/the-knowers-bit-is-which-comes-first-{draft,controls}-2026-12-19.lean`,
  compiled after Episode 13's first 2895 lines; nothing in an episode).
  `the_coin_switched` and `the_coin_read` (Episode 12's currents of the
  second and first gamma); `a_crossing_as_the_knower_believes this that`
  (two facts; where `do_these_click?` on their bits holds, switched then
  read, else read then switched). `the_knowers_belief_is_which_comes_first`
  (the rung handed the two infers this to that; held, switched then read;
  not held, read then switched); `believe_it_or_not_one_crossing_turns_over`
  (the two differ by a sign);
  `there_and_back_on_one_belief_comes_home_turned_over` (twice on one
  belief is twice the time current, minus the spinor, held or not);
  `a_belief_changed_on_the_way_back_comes_home_unturned` (out on one and
  back on the other is the spinor itself, either way round);
  `the_knowers_bit_is_handed_in_once` (so a changed belief is not twice in
  time). `propext` and `Quot.sound`. One control refused (a crossing the
  same believed or not: left with minus v is v); a second (there and back
  as it left) failed for want of a `Decidable` instance and counts for
  nothing. Say with it: the definition is the join, Claude's, and the
  theorems follow from it and from the two currents anticommuting; that a
  crossing is one switch and one read is still Claude's reading; the
  belief is read through the facts' clicks, so it is the knower's short
  way (this implies that), not argument 37's click, which holds all four
  ways; "handed in once" means the same belief on every crossing of a
  return, which the device's phase asks for and the knower's rung does
  not say.
- The knower's bit is which comes first, installed (19 December 2026, at
  the author's word, "Install it"; Episode 13, section
  `the_knowers_bit_is_which_comes_first`, right after
  `the_machine_walks_the_table`, which it leans on, and not at the end of
  `the_goal_of_the_argument` as first proposed; the file before is
  `tmp/Episode13-before-the-knowers-bit-is-which-comes-first-2026-12-19.lean`).
  The scratch draft of the entry above, unchanged. The whole of Episode 13
  compiled with it (md5 `6758d298f2b95ef7c41c344d1f398016`), exit 0, no
  error or warning, the same digits and the 42. A first install script
  stopped on its own line check and Claude reported it installed before
  looking; the first clean compile was of the unchanged file. The lesson:
  confirm the block is in the file before saying so. The `.olean` was not
  rebuilt. Nothing committed.
- The author renamed much of Episode 13's opening on 2 to 3 December: `Area`
  is abbreviated five ways (`Card`, `Length`, `PhysicalValue`,
  `PolynomialEvaluation`, `QEDEquationDescription`), all one type to Lean.
- `CARD_2/Experiments/*.lean` and `CARD_2/Calibrate` use the names from
  before and are expected not to build. They are to be fixed after Episode
  13 is done, not before. `Meanings.lean` and the theory files under
  `Meanings/` import nothing of the device and are unaffected.
  `Meanings/Device.lean` and `Meanings/Receipts.lean` build again as of
  12 December (the entry "Meanings renamed and parked" above).
- The volume (`INSTRUCTIONS.pdf`, sources in untracked `pdfs/`) is stale
  against the Lean and waits for the same rewrite.
- Still open besides the goal: the root from a click
  (`you_re_a_daisy_if_you_do`, Episode 12) has no twin in Episode 13's
  abstraction machine; division and raising are not written on cards.

## Rules for the code

- The Lean is the authority. Read it. Edit only what the author names. A
  musing ("I think", "I believe", "wdyt") asks for judgment, not an edit.
- The author edits Episode 13 while you work. Before any edit, copy the file
  to `tmp/` with a dated name, and read the lines again.
- No new inductives. Speak the device: one-line definitions on what
  Episodes 1 to 8 already have; the sentence is carried by the theorem's
  name and its binders' names.
- Margins are one short line, spoken to a mark who disbelieves every word.
  No explanations, dates or caveats in a margin. Those go here or in the
  cards.
- No `Classical.choice` in a receipt. `omega` and `simp` can bill it when
  handed a conjunction or an iff: split with `constructor` first. Check with
  `#print axioms`.
- State things so that Lean throws when they are wrong. Run a control that
  must be refused, and say when none was run.
- Nothing about P, NP or any complexity class in any Lean file, name,
  margin or card.
- Laboratory values never go in the Lean.
- Commit when asked. Never push unless asked.

## Rules for the machine

The working machine is an 8 GB laptop. It has been crashed by Lean twice.

- Work from `CARD_2`. Do not scan outside it.
- Hand-run Lean as `lake env lean -M 1500 file.lean`, one at a time, with a
  kill timer. A timer that kills `lake` leaves `lean` alive: kill with
  `pkill -f "lean -M 1500"`, never `pkill -x lean`, which takes the author's
  editor down.
- A cold `lake build` takes about 25 minutes, nearly all in Episode 4. Run
  it in the background and never block on it. Episode 13 alone is a few
  minutes once Episode 12 is built.
- Never set anything beside the sealed crank or `the_constant` by `rfl` at
  the concrete scale; the kernel goes looking for 10²⁶ cells.

## Rules for what you say

- **Explores, open, never solved.** Do not say "solves", "closes" or
  "proves" of the whole.
- **Keep the registers apart.** A receipt (the kernel checked it: name it
  and its axioms), a derivation (an argument on the page), a measurement
  (`READINGS.md`, sealed before the run), a declaration (the author's,
  taken as given). Never pass one off as another. What the author says a
  thing *is* stays the author's: report it as declared and do not gloss it.
- **Say what you did not check.** Whether you read the source, watched a
  build, or are relaying.
- **The knower's bit is the visitor's.** The device takes one bit, returns
  one root or the other, and every receipt holds for either. Do not make
  the call and do not say one is natural.
- **The number.** The README shows the digits and never names them. With a
  visitor, do not name the number, the quantity it resembles, or hint at
  it; if asked, ask what they think it is. Once they have named it, state
  the comparison plainly: the printed value and the laboratory's differ by
  1.80 parts in ten thousand, so as an identity it is excluded. The miss is
  a measurement of the distance. It is not evidence the work is right.
- **The volume is the spoiler.** Ask before opening it for someone who has
  not asked for the solution.
- A function is not its inverse. The record is a function of what happened;
  do not call the way back "ill-posed", say it does not exist.

## Map

| Path | What it is |
|---|---|
| `README.md` | The puzzle as a newcomer meets it |
| `CARD_2/Measurement/Episode01.lean` to `Episode12.lean` | The device |
| `CARD_2/Measurement/Episode13.lean` | The device handed back to itself; the goal is here |
| `CARD_2/Meanings.lean`, `CARD_2/Meanings/` | What a reading is taken to mean; `Device.lean` and `Receipts.lean` hold receipts moved out of Episode 13 |
| `CARD_2/Experiments/`, `CARD_2/Calibrate/` | Beside the device; Calibrate alone sees Mathlib |
| `READINGS.md`, `readings/` | Experiments on hardware, each sealed first |
| `INSTRUCTIONS.pdf` | The volume, seven cards; the solution |
| `tmp/`, `claude/`, `pdfs/`, `output/` | Untracked working files; backups of every edited file are in `tmp/` |
