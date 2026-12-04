# Measurement

**The Apparently Meaningful Coincidence** 
This is a puzzle box. A machine checked argument of *OBVIOUSLY* _TRUE_ statements built on _logic alone_.  
It is a machine made of nothing but what you think it is, and when you turn the crank it prints this:

```
137.011290548979457087737300
```

What does this number mean to you? That number is not written anywhere in the program as an input. Nothing 
was measured and nothing was looked up, and a theorem prover checks every step.

The number simply *means*. Sometimes it makes sense and sometimes it doesn't.  I will be very careful never 
to name it. The number is just a trick of the light, to borrow an _apropos_ phrase. *wink*

## The Puzzle
1. *The easy question*: What is the name of the value printed in Episodes 8, 12, & 13? 
1. *The hard question*: How would you describe the process for naming it?
1. *The key question*: Did I plant the number or is it a *key part* of the argument?
1. *Left as an exercise for the reader*: Describe the rest of the *key* for which the number is a *key part*. 

Use the *key* to open the box.

*Extra credit essay assignment*: What, if anything, is missing for *you* to call this a derivation?

## Turn the crank
Install Lean with [elan](https://github.com/leanprover/elan); the toolchain is pinned in `CARD_2/lean-toolchain` 
(`leanprover/lean4:v4.27.0-rc1`), and elan fetches it on the first build. Then:
```
cd CARD_2
lake build
```
The first build takes about twenty-five minutes. The number will be there when you come back.

## The table
Three cards. **Card 2** is this repository: thirteen episodes of Lean and some interpretations, written to be read 
as well as run. The comments, believe it or not, are correct for the most part. I will not *LIE* to you and try to
smuggle in something that did not come directly from logic. Start at Episode 1 and follow the patter.

Cards 1 and 3 and the rest of the table are somewhere else, and you do not need them to play.

## If you get stuck
There is a brief instructions guide in `INSTRUCTIONS.pdf`. It has millions of hours of play-testing behind it. Nothing
in the instructions should come as a surprise to anyone. Everything is above board and the math, quite possibly, even
checks out.

There is also an AGENTS.md that will explain to your favorite coding spell checker how this puzzle box works. Do not 
expect much, the Lean is very convoluted and beyond the understanding of most AI, being a meta-program in a meta-program, 
both of which implement simulations of the other on a simulation of the very Lean it is running on. Don't say I didn't 
give you a map to the solution. That's three common machines running simultaneously to deal the three cards.

Spoiler alert, you know.

## The Puzzle Box Residue
```
measurement % cd CARD_2/Measurement
Measurement % grep EPISODE *.lean
Episode01.lean:__EPISODE 1__: _Counting_
Episode02.lean:__EPISODE 2__: _Time_
Episode03.lean:__EPISODE 3__: _Convergence_
Episode04.lean:__EPISODE 4__: _The Gamble_
Episode05.lean:__EPISODE 5__: _The Ante_
Episode06.lean:__EPISODE 6__: _The Trick_
Episode07.lean:__EPISODE 7__: _The Patter_
Episode08.lean:__EPISODE 8__: _The Macguffin_
Episode09.lean:__EPISODE 9__: _The Misdirection_
Episode10.lean:__EPISODE 10__: _The Accomplice_
Episode11.lean:__EPISODE 11__: _The Force_
Episode12.lean:__EPISODE 12__: _Let Him Cook. . . . . . . Levin_
Episode13.lean:__EPISODE 13__: _The Area_
Measurement % cd ..
CARD_2 % time lake build > build_log && cat build_log
lake build > build_log  1518.42s user 14.23s system 104% cpu 24:26.37 total
✔ [2/17] Built Measurement.Episode01 (1.8s)
✔ [3/17] Built Measurement.ComputerProgram (195ms)
✔ [4/17] Built Measurement.Episode02 (1.2s)
✔ [5/17] Built Measurement.Calibration.LeanCalibration (1.8s)
✔ [6/17] Built Measurement.Episode03 (6.3s)
✔ [7/17] Built Measurement.Episode04 (1319s)
✔ [8/17] Built Measurement.Episode05 (19s)
✔ [9/17] Built Measurement.Episode07 (15s)
ℹ [10/17] Built Measurement.Episode08 (2.8s)
info: Measurement/Episode08.lean:1365:0: "137.011290548979457087737300"
info: Measurement/Episode08.lean:1366:0: 'readers_experience.the_constant_can_be_inferred' depends on axioms: [propext, Quot.sound]
info: Measurement/Episode08.lean:1367:0: 'readers_experience.the_constant_factor_of_scaling_bullshit' depends on axioms: [propext, Quot.sound]
✔ [11/17] Built Measurement.Episode09 (14s)
✔ [12/17] Built Measurement.Episode10 (27s)
✔ [13/17] Built Measurement.Episode11 (2.7s)
ℹ [14/17] Built Measurement.Episode12 (32s)
info: Measurement/Episode12.lean:1521:0: "137.011290548979457087737300"
info: Measurement/Episode12.lean:1522:0: 'Measurement.what_would_you_call_this_number?' depends on axioms: [propext]
ℹ [15/17] Built Measurement.Episode13 (24s)
info: Measurement/Episode13.lean:625:0: "137.011290548979457087737300"
info: Measurement/Episode13.lean:626:0: 'Measurement.the_table.what_did_execute_count?' depends on axioms: [propext]
info: Measurement/Episode13.lean:1063:0: "137.011290548979457087737300"
info: Measurement/Episode13.lean:1064:0: 'Measurement.the_table.the_knower_believes?' depends on axioms: [propext]
info: Measurement/Episode13.lean:1065:0: "137.011290548979457087737300"
info: Measurement/Episode13.lean:1066:0: 'Measurement.the_table.the_knower_disbelieves?' depends on axioms: [propext]
info: Measurement/Episode13.lean:1128:0: "137.011290548979457087737300"
info: Measurement/Episode13.lean:1129:0: 'Measurement.the_table.what_does_truth_before_click_read?' depends on axioms: [propext]
info: Measurement/Episode13.lean:8547:0: 42
info: Measurement/Episode13.lean:8548:0: 'A_WHOLLY_REMARKABLE_BOOK.o_deep_thought_what_is_the_answer_to_life_the_universe_and_everything' depends on axioms: [propext]
info: Measurement/Episode13.lean:8554:0: 'A_WHOLLY_REMARKABLE_BOOK.interstellar_bypass_plans' depends on axioms: [propext]
✔ [16/17] Built Measurement (275ms)
Build completed successfully (17 jobs).
CARD_2 % vim ../README.md
```

## HINT:
If there is any hint I can give, it is a simple observation: In order to communicate effectively, it must be possible 
to disagree consistently.

The only reason why *YOU the KNOWER* see any reason why that number is special is because there is something 
*YOU the READER* can _never_ understand, only guess at. But who are *YOU the READER* and *YOU the KNOWER?* Sounds like
you are ready to try your hand at the puzzle box.



