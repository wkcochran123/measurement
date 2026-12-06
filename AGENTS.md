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
  still does both. As bound on 6 December it says "four further things" and
  has two paragraphs opening "Third" and one typo ("desribed"); these are
  the author's text and were not touched. Say with it: that the fourth
  state is the description of the theorem prover is an inference on the
  page, not a receipt; the device's receipts beside it are Episode 12's
  `the_frinkahedron_drops_the_inside` and Episode 13's
  `the_reader_never_sees_a_false_and_the_knower_can`.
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
- `lake build Measurement.Episode13` builds (4 December 2026).
- The author renamed much of Episode 13's opening on 2 to 3 December: `Area`
  is abbreviated five ways (`Card`, `Length`, `PhysicalValue`,
  `PolynomialEvaluation`, `QEDEquationDescription`), all one type to Lean.
- `CARD_2/Meanings/Device.lean`, `Meanings/Receipts.lean`,
  `CARD_2/Experiments/*.lean` and `CARD_2/Calibrate` use the names from
  before and are expected not to build. They are to be fixed after Episode
  13 is done, not before. `Meanings.lean` and the theory files under
  `Meanings/` import nothing of the device and are unaffected.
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
