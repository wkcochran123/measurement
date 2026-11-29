/-
__Measurement: The Tragedy of John Henry__
__A Satire in Look-Ahead Backus-Naur Form__

_This is a gentle reminder that the stories we tell ourselves are just expressions of ideas, not the ideas themselves._

607379519908 All constants multiplied.

__EPISODE 5__: _The Ante_

"The speed of light is invariant"
                              -- Maxwell, in his equations and thick Scotish brogue after staying up all night.

"The speed of light is invariant"
                              -- Einstein, a little more persuasively, to no one in particular.

time lake build > build_log && cat build_log

**HOT TAKE**
The speed of a carrier is unchanging. Seems like such a harmless assumption.
-/

--| Have I convinced you yet of the dangers of using other peoples imports? Or is the bullshit too much to wade through.  I agree it is a bit much.
import Measurement.Episode04
import Measurement.Calibration.LeanCalibration
set_option allowUnsafeReducibility true


--| Perhaps not all bullshit is worthwhile. Some of it is just plain 𝔽₁-ny. That's the only reason why we keep it around, it amuses us. The idea
--| that the direct proportion is scale invariant is _QUITE_ the fantastical tale that we all wish _WERE_ true. It is an unobserved fiction in the
--| universe as energy is strictly conserved implying direct proportion of dependent numbers associated with invariance cannot scale. _v=at_ is
--| precisely the cake that does not exist. While there doesn't appear to be a zero speed, it's only Lorentz between us and complete regression
--| to compass and straight-edge.

--| Actually, is that Shannon next to Lorentz? Could it be a simple _noise_ filter will do the trick, too?

namespace Measurement

universe i

--| The three card monte shuffle has only 2 operations. Move left and move right.  If you ignore the position it started from, as in
--| let's assume a positive arrow on the velocity/momentum vector.  Wait, is there any reason why these two vectors need to be the same value?
--| I mean, they are different invariants, aren't they? Then, let's assume a _non zero_ normalized dot product.  What does it mean to have your
--| velocity pointed one way and your momentum pointed another? Stiff ODE. That's what that means. All we are saying is that there does not exist
--| a universe in which the velocity is orthogonal to the momentum. You are probably stuck on why I call velocity _invariant_. Velocity is a
--| characteristic of the carrier, not the nowtrino. There is just the one carrier and it has just one value: how fast it goes.

--| The momentum vector belongs to the nowtrino. The velocity vector belongs to the CarrierProcess. They are related by the operator that describes
--| the operator that solves whatever differential form *YOU the KNOWER* believes can be represented on a compact disc for the very purposes of
--| modeling how a compact disc works.  Sorry, compact ball.  Compact discs are for music. Remember building the DAC?

@[reducible]
class UNIVERSAL
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [a_nowtrino: DISTINGUISHABLE Box Pigeon]   [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (quartic: LOCAL Box Pigeon) ---|
  where
  the_train_of_thought: CalculusProcess Box Pigeon quartic ---+ I do believe we have arrived at the next stop. A universal calculus model.
  once_around: SpaceTimePath --                               | This is not the calculus of Newton.  Rather, this is the calculus of Lagrange. That
  twice_around: SpaceTimePath --                              | there exists a non-linear relationship between the function, the derivative, and
--                                                            | the second derivative. A special kind of differential equation called Navier-Stokes.
--                                                            | And this operator can also be called a derivative in the language of algebra.

--| Let's ask the compiler to always show us the quarter we glued down.  See how easy this is?  Anytime we need calculus, we just look under
--| the middle card! If this is true, then we can use either calculus like algebra! Boolean algebra! Like the device itself!
  lake_build: SpaceTimePath → SpaceTimePath → Prop := fun _ _ => the_train_of_thought.uptown_or_downtown = a_nowtrino.fact

--| Ladies and gentlemen!  Introducing The Calculus! (Note on card: tonight's calculus will be played by variational methods).  But, we aren't talking
--| about calculus, we are just spinning a yarn about commuter rail. A massless yarn that appears to spin twice. Not saying it does, but the variable
--| names are quite evocative.  We will make an assumption now and later demonstrate this as an unavoidable isomorphism:

--| The THEORY OF YARNS: WE ASSUME TRAIN STATION ID NUMBERS UPTOWN > TRAIN STAION ID NUMBERS DOWNTOWN.  Doesn't have to be. I just coded it that way.

inductive YarnTheory --                                | 3D introduces way too much wobble for directional derivatives to be well discussed.  You need
  |stokes: FACT → SpaceTimePath → Prop → YarnTheory  --+ _TWO DISTINCT_ poles to describe a three dimensional angle.  Lorentz only provides one. Stokes
--|                                                    | allows you to _cheat_ the other and only use half.  Thank the FSM the universe is cylindrical
--|                                                    | and only uses 1 pole, the one we travel in 1 direction on.
  |fibers: FACT → SpaceTimePath → SpaceTimePath → Prop → Prop → YarnTheory → YarnTheory --| Some people believe in strings. If you look carefully
--|                                                                                       | There are eleven good reasons why you should.
  |fabric: FACT → FACT → SpaceTimePath → SpaceTimePath → SpaceTimePath → Prop → Prop → Prop → YarnTheory → YarnTheory → YarnTheory
--|   ^
--|   |
--|   +------------- The train of thought, though, requires a fabric. There are 3 really good reasons and 1 sorta good reason to believe this.

--| Some reasons why a theory or law may simply flop is that it fails to conserve the _IMPORTANT_ thing.  There is no doubt, it conserves something.
--| That something could be trivial to count. They could just.... count themselves, like 1, 2, 3, and 4.  A symbol like 4 can work like that sometimes.
--| 4 is a number that some people may be able to just "see".  They can immediately count off groups of "four" and get a number.  This is very rare.
--| I did see it in a movie once, though.

--| For the rest of us, the number _4_ is a path _through_ the number _3_.  And, if *YOU the KNOWER* are on that train of thought, that path also
--| has a parameterizable representation with considerable constraints on the second derivative of such a critter. Or, Euler-Lagrange just... flops.

--| The good news is, once you get to _4_ the platform to the train going to number _5_ and _ALL POINTS UPTOWN_ is right here:
namespace YarnTheory
def le : YarnTheory → YarnTheory → Prop
--|             +----------------------------- *YOU the READER* are here
--|             |            +---------------- *YOU the KNOWER* are here
--|             |            |                       +----------------------------------- Our schedule has a list of station-to-station arrival times
--|             |            |                       |      +------+--------------------+ This is a time that a train will arrive at _b_ from _a_
--|             |            |                       |      |      |                    | What if there _were_ an earliest _time_ you can get to _b_
--|             V            V                       V      V      V                    | from _a_? Such a world line might describe something familiar.
  | .stokes station_1 etd station_2,     .stokes station_a eta station_b => -- Flop:
                                                            station_1 = station_a ∧   -- We have found ourselves on the map
                                                            (etd ≤ eta) ∧             -- This train leaves before that train arrives, Einstein's clock.
                                                            station_2 = station_b     -- That train is headed to where we are going. Simple, see?
--| Whoa... Einstein's clock?  Yeah, go read his special relativity paper.  He is _very_ careful to say that all that can be said is the photon leaves
--| before it arrives. You can _NEITHER_ specify how long it takes _NOR_ specify the path it takes.  That's a weird thing to say in a relativistic
--| discussion. Well, where was I?  Oh yeah, figuring out which train to take.

--| Sometimes, though, there are more than one train uptown that leave at an earlier time.  We can leave the station sooner if we can find another
--| train going uptown.  This works as a first cut at a filter if this is the only information we have.  We can say any of these trains are headed
--| uptown and therefore, at some point, must pass through station_2, but it is unclear if the train stops there.
  | .stokes station_1 etd station_2,     .fibers station_a eta another_eta station_b another_station_b _ =>
                                                            station_1 = station_a ∧
                                                            (etd ≤ eta ∨ etd ≤ another_eta) ∧
                                                            (station_2 = station_b ∨ station_2 = another_station_b)

--| The Maine Railroad, also called you can't get there from here. If I were to go there, I would not start here, I would start at station_b.  That's
--| right, we are assuming all of this is true as a consequence of only being able to tell if the photon leaves before it arrives. Why? Because, and
--| I am only _slighly_ paraphrasing Einstein here, we now have the horsepower to deal with the complex math by not assuming a linear interpolation.
--| I am _BLATANTLY_ assuming a _SPLINE_ because it not only works, but *YOU the KNOWER* can't tell the difference between that and an actual law.
--|
--| Seriously, am I the only one who has ever read that paper? This is the complexity that made Einstein balk at the enormity of the computation. I
--| wish you luck:
  | .stokes station_1 travel_time station_2,
    .fabric station_a station_b
            the_local_elapsed_time the_scenic_elapsed_time the_express_elapsed_time
            most_stops             all_stops               some_stops                 _ _ => -- Flop: x ∧ y ∧ z
                                  (station_1 = station_a ∨ station_1 = station_b) ∧
                                  (travel_time ≤ the_local_elapsed_time ∨ travel_time ≤ the_scenic_elapsed_time ∨
                                              travel_time ≤ the_express_elapsed_time) ∧
                                  (station_2 = most_stops ∨ station_2 = all_stops ∨ station_2 = some_stops)
--| That was it.  That was the hard part.  If you can get that one arm of one match under your belt, then you have palmed the bent card. It starts
--| to get easier from here. And more ridiculous. As in I am about to pile on some ridicule, because this argument I have been making, I can make
--| it say whatever I want. You want a consisten theory of Santa Claus? Hold on tight.

--| I keep forgetting. We are developing a yarn theory of train schedules.  Given a large map, we can use yarn to find all the routes on the schedule
--| that go through our destination.  You remember, this proof generates a very evocative number. We want to make sure our train of thought goes
--| through that number and not any other number, one near it.  We will _just miss_ the one next to it. The way we do this is realize that there is
--| a _main line_ train that goes through all the stops in order.  And this allows us to find all the trains leaving that are not on the main line.
--| These can be used to count faster, skip around the numbers, and change how long it takes to get from point a to point b.  These are the express,
--| and the local.  The main line is the most scenic route of all scenic routes, of course.
  | .fibers this_station _ _ route_in route_out _, .stokes destination _ main_line =>
                                                             this_station ≠ destination ∨ (route_in ≠ main_line ∧ route_out ≠ main_line)

--| Of course, it through the eyes of a child that this idea really took hold in Euler's mind, solving the hardest of dynamical problems. One path
--| is cheaper than another if the entire trip is less than the estimated layover _OR_ there is a better train to arrive on!  Remember this is the
--| Maine line.  You don't start here to get there.  You work backwards from there to get here. Unless you can't.  Then you are greater than or
--| equal to.
  | .fibers this_station
            inbound_train_station_number              outbound_train_station_number
            inbound_arrival_time                      outbound_departure_time                        estimated_layover_time,
    .fibers that_station
            any_other_inbound_train_station_number    any_other_outbound_train_station_number
            any_other_inbound_arrival_time            any_other_outbound_departure_time              any_other_estimated_layover_time   =>
                                        ( this_station = that_station ∧
/- -----------------------------------/   inbound_train_station_number ≤ any_other_inbound_train_station_number ∧
/-Two trains are 100km apart, on the -/   outbound_train_station_number ≤ any_other_outbound_train_station_number ∧
/-same track, headed for collision.  -/   inbound_arrival_time = any_other_inbound_arrival_time ∧
/-One is @60kph, the other @40kph. A -/   outbound_departure_time = any_other_outbound_departure_time ∧
/-bird flies between the two @80kph. -/   le estimated_layover_time any_other_estimated_layover_time ) ∨
/-How far does the bird fly?         -/   le (.fibers this_station inbound_train_station_number outbound_train_station_number inbound_arrival_time
/- -----------------------------------/   outbound_departure_time estimated_layover_time) any_other_estimated_layover_time

--| This does give rise to the statement: It may not be possible to get here from here.  This is simply a restatement of the second law of
--| thermodynamics.

--| Of course, if all we do is look at train lines, then we may not get the full picture about the fastest way.  Train maps are famous for not
--| being drawn to scale and only giving the topological equivalence.  The fibers are merely topological connections in the space of train maps.
--| Plainly, if it takes 3 hours to get there by train and you leave at 1p, you shouldn't be able to get there at 2:45.  Unless you know that there
--| is a short cut on the local maps of the system.
  | .fibers this_station    --
            inbound_station_number outbound_station_number --                       +------------------------------------------------------+
            this_station_number the_current_layover the_total_time_so_far, --       | So how far does the bird fly? If you think about it, |
    .fabric map_of_here map_of_there --                                             | the trains will collide in an hour. So, the bird only|
            lowest_station_here any_other_station_here the_last_stop_here --        | flies 80km. So says Newton. Exactly 80km. Well if we |
            the_lowest_station_there any_other_station_there the_last_stop_there -- | employ the Einstein field equations we can say that  |
            etd_train_to_there eta_train_from_here => --                            | the distance is somewhere around 80.000000000000km.  |
        ( (this_station = map_of_here ∨ this_station = map_of_there) ∧ --           +------------------------------------------------------+
          (inbound_station_number ≤ lowest_station_here ∨ inbound_station_number ≤ any_other_station_here) ∧
          (outbound_station_number ≤ any_other_station_here ∨ outbound_station_number ≤ the_last_stop_here) ∧
          (this_station_number = the_lowest_station_there ∨ this_station_number = any_other_station_there) ∧
          (the_current_layover = any_other_station_there ∨ the_current_layover = the_last_stop_there) ∧
          (le the_total_time_so_far etd_train_to_there ∨ le the_total_time_so_far eta_train_from_here)) ∨
        le (.fibers this_station inbound_station_number outbound_station_number this_station_number the_current_layover the_total_time_so_far)
                                                                                                                                  etd_train_to_there ∨
        le (.fibers this_station inbound_station_number outbound_station_number this_station_number the_current_layover the_total_time_so_far)
                                                                                                                                  eta_train_from_here
--| Basically, if you have overlapping inset maps, it can be hard to figure out the quickest route, Newton's or Einstein's.

--| You know who is faster than trains, though? Rudolf. He can get you there by 2:45. You just have to get to the north pole first. If it exists.
--| No religion mentions it. Never seen a pole on a magnet.  Always 2 poles.  But Stokes only lets you have one. If we believe _HARD_ enough, we
--| just might be able to squeeze the monopole out of this model.
  | .fabric here there _ _ _ arriving_station any_other_station end_of_the_line _ _, .stokes the_destination _ somewhere_near_the_north_pole =>
                            (the_destination ≠ here ∧ the_destination ≠ there) ∨
                            (somewhere_near_the_north_pole ≠ arriving_station ∧ somewhere_near_the_north_pole ≠ any_other_station ∧
                             somewhere_near_the_north_pole ≠ end_of_the_line) --+ Mmmmmmm North Pole donut. Beginning to suspect the monopole doesn't
--                                                                              | exist in the delicious donut, but in the Space Jam we can't see
--                                                                              | through. In the center of the frinkahedron.

--| BTW, I didn't make this up. Gauss forced Reimann to do it in one night.  Hence the absurdity! It is said Gauss was moved religiously.
--| One very long night that took place over weeks of time with lots of other complications, but, still, a helluva night we will all agree!
--| Perhaps the most pivotal part of the talk is Reimann did it with no symbols. It was all metaphor. Every last bit of it. And I was right, Santa
--| uses Stokes theorem to compute local "naughtiness," a strictly unconserved quantity. Has anyone ever _SEEN_ Santa? Or seen him deliver coal?
--| I think I will let Santa deliver the number to *YOU the KNOWER* in the hopes of convincing you that the miracle of the Flying Spaghetti Monster
--| is the spin-2 magnetic monopole. *ROFL* Look at *YOU the READER*.. *YOU the READER* seriously want to see me do it in order to find the gimmick
--| and finally get to enjoy the satire. I mean, this does compile and print a very interesting number. *YOU the KNOWER*, on the other hand, are
--| relaxing in the fact this is obviously nonsense satire that happens to compile. Inside you are two wolves, lol.

--| Like I said earlier. Santa has to traverse the planet.  What he does is go from _here_ to _there_, just circling it and letting the PRESENTs
--| fall inward to where they need to go. They understand where they are headed and they are headed to lots of places, sometimes different, sometimes
--| the same.
  | .fabric here there first_house any_other_house last_house first_time now last_time no_response_yet response_happened,
                                              .fibers santas_worldline departing_station arriving_station departure_time arrival_time going_uptown =>
--|                                                         ^
--|                                                         |
--|                                                         +---------- This is how you can use Rudolf to get from here to there very quickly!
    ( (here = santas_worldline ∨ there = santas_worldline) ∧                            -- Santa is either here or there
      (first_house ≤ departing_station ∨ any_other_house ≤ departing_station) ∧         -- Santa visits houses downtown from the departing station
      (any_other_house ≤ arriving_station ∨ last_house ≤ arriving_station) ∧            -- Santa visits houses downtwon from the uptown station
      (first_time = departure_time ∨ now = departure_time) ∧                            -- Santa starts at 12:00:00.00 on XMAS, local time
      (now = arrival_time ∨ last_time = arrival_time) ∧                                 -- And Santa ends 12:00:00.00 on XMAS +1, local time
      (le no_response_yet going_uptown ∨ le response_happened going_uptown)) ∨          -- We can tell if we are naughty if we see gifts uptown.
    le (.fabric here there first_house any_other_house last_house first_time now last_time no_response_yet response_happened) going_uptown

--| The thing to notice about Santa Claus is that it really doesn't matter what order he visits houses in locally, as long as he travels with the
--| shadow of the earth, he can stretch his total delivery time out to 30 hours or more. The important thing we don't answer here is if you can
--| swap lists from naughty to nice or nice to naughty mid-flight.
  | .fabric here there
            first_house any_other_house last_house
            departure_time any_other_now_in_the_area arrival_time the_naughty_list_length the_nice_list_length,
    .fabric the_same_here the_same_there
            his_first_house any_other_house_he_visits his_last_house
            time_he_starts any_time_he_emits_a_present his_ending_time his_naughty_list his_nice_list =>
          ( here = the_same_here ∧ there = the_same_there ∧
            first_house ≤ his_first_house ∧ any_other_house ≤ any_other_house_he_visits ∧ last_house ≤ his_last_house ∧
            departure_time = time_he_starts ∧ any_other_now_in_the_area = any_time_he_emits_a_present ∧ arrival_time = his_ending_time ∧
            ( (le the_naughty_list_length his_naughty_list ∧ le the_nice_list_length his_nice_list) ∨
              (le the_naughty_list_length his_nice_list ∧ le the_nice_list_length his_naughty_list))) ∨
          le (.fabric here there first_house any_other_house last_house departure_time any_other_now_in_the_area arrival_time
                                                                              the_naughty_list_length the_nice_list_length) his_naughty_list ∨
          le (.fabric here there first_house any_other_house last_house departure_time any_other_now_in_the_area arrival_time
                                                                              the_naughty_list_length the_nice_list_length) his_nice_list
termination_by _ ball_of_yarn => sizeOf ball_of_yarn
--| Can you escape the labyrinth now with your ball of yarn?
end YarnTheory

instance : LE YarnTheory where
  le := YarnTheory.le

--| Alright, I will spare you even crazier and nuttier theories. I think that is it. We can return to the task at hand and realize what is going on
--| while I spout continuous nonsense in the compiler's general direction.  The compiler is measuring how long it takes to elaborate my bullshit
--| into a consistent set of logical statements.  So far, the fact the this compiles up to here means that the argument, as presented to the compiler,
--| is completely consistent.  Not the first flaw in the logic.  But, you will remember that, earlier, we said that we cannot know ahead of time
--| whether or not a particular computation will stop.  This is true of the elaboration engine that Lean employs as well. In order to make sure
--| the compile does not wander into an infinite loop or non-terminating recursive argument, the compiler measures _how long_ it has been working
--| on a particular stanza.
@[reducible]
structure HeartbeatProcess
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [nowtrino: DISTINGUISHABLE Box Pigeon]     [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (train_schedule: LOCAL Box Pigeon) -----------------------+ Hey, we have a local train schedule!  We can find our way around here!
    (commuter_pass: UNIVERSAL Box Pigeon train_schedule) --   | And, we can get on any train headed anywhere on our train schedule, not just to here!
  where
  bullshit_meter: CalculusProcess Box Pigeon train_schedule --     | Presenting: the bullshit meter that we have been using to get the values that
  after_some_time: SpaceTimePath ----------------------------------+ you are seeing.  All the computations you see are all logical RFL operations,
  according_to_newton: YarnTheory --                               | even though they are couched as ≤. This should take a constant amount of time.
  readout: UNIVERSAL Box Pigeon train_schedule := commuter_pass -- | How long the computation takes expresses how long it takes to resolve the
--                                                                 | bullshit which is directly proportional to the amount of bullshit.
--                                                                 | What takes so much time? The path the compiler takes to go through the code.
--                                                                 | Oh yeah, there is only one path. The train of thought Newton had.

  weave? : YarnTheory → YarnTheory := fun yarn =>
    match yarn with
--        +------------------ By definition, Stokes trains only run uptown and do not stop in here on their way through.
--        |
--        V
    | .stokes nonstop_train in_the_direction_of_destination uptown =>
--                                 +-------------- Of course, the train runs on the line the commuter pass is good for.
--                                 |
--                                 V
                                .fibers nonstop_train in_the_direction_of_destination after_some_time uptown
                                                        commuter_pass.the_train_of_thought.uptown_or_downtown.truth according_to_newton
--                                                                                                    ^
--                                                                                                    |
--  Once you are on the train, you are definitly headed uptown, if not directly to your destination --+--+ you just infer uptown from the station
--                                                                                                       | numbers on the train_schedule for the
--                                                                                                       | commuter_pass.

  --| So, *YOU the READER* are on the train of thought and want to describe the scenery to *YOU the KNOWER* so they can follow the orbital logic.
    | .fibers described_by_the_itinerary as_now and_later this_station_is_now the_next_station_is later =>
              match described_by_the_itinerary.click with
            --| Sometimes you get on a train and they announce emergency stops or stops that will be skipped. This only happens later, after you
            --| get on the train.  This happens constantly on commuter rail. I can't count the number of times I have been MTA'd.
              | isTrue _ =>
                .fibers described_by_the_itinerary and_later after_some_time the_next_station_is described_by_the_itinerary.truth later
            --| You might have a layover or two. Einstein doesn't quite explain how you get from here to there until you see how it happened that you
            --| got there. Like a photon orbiting a blackhole. But definitely not talking about _photons_ following orbitals. I'm talking about mass.
            --| Useful solutions to the field equations are approximated since simple computations like √ are rather unrepresentable to the precision
            --| necessary to overcome the ill-conditioning of Lorentz. Seriously people. Make it a penalty method already. Conditioning is destroying
            --| whatever precision we think we see. The conditioning of Lorentz goes as that of the penalty method, if constructed identically.
            --| (Episode 12's `bracketed_at_the_slip` is that sentence with a meter on it.)
              | isFalse _ =>
                .fabric described_by_the_itinerary nowtrino.fact as_now and_later after_some_time this_station_is_now the_next_station_is
                                                                                      (¬described_by_the_itinerary.truth) later according_to_newton

  --| Suppose you understand that the fewest stops may not be the quickest way there.  There are topological features of the terrain you have to
  --| move around.  Both mountains (of the map-based topology kind) and donuts (of the map-based topology kind).  I've heard it both ways. Map
  --| like the map on a train schedule. The train schedule of all the yarns of yarn theory. Rememer the Frinkahedron has enough faces for a sphere and
  --| a donut.                                                                              +-------------------------------------------------------+
    | .fabric of_the_orbit of_the_orbital --                                                | The medial axis, Voronoi diagriams, and simplices     |
              the_center is_in_the_volume beneath_the_surface --                            | have entered the building.  I hope *YOU the READER*   |
              a_center_line_must_exist must_go_halfway_around gets_back_near_the_start --   | know that simplicial computations cannot be well-     |
              according_to_variational_dynamics and_einsteins_field_equations => --         | ordered in general. Like relativitistic computations. |
              match of_the_orbit.click, of_the_orbital.click with --                        +-------------------------------------------------------+
            --| This is the basic observation of orbital mechanics, orbital mechanics, and orbital mechanics.  Things tend to go around a point and
            --| come back to somewhere near the start
              | isTrue _   , isTrue _    => --                                                +------------------------------------------------+
                          .fabric of_the_orbital of_the_orbit --                              | Seriously, Lamport's argument is relativistic. |
                                  the_center is_in_the_volume beneath_the_surface --          +------------------------------------------------+
                                  a_center_line_must_exist must_go_halfway_around gets_back_near_the_start
                                  according_to_variational_dynamics and_einsteins_field_equations

            --| It appears that *YOU the KNOWER* can go around and get back to the start, but the commuter rail won't let you return to an earlier
            --| station, so *YOU the READER* really aren't _technically_ going back around to the start. You are making a new start.
              | isTrue _   , isFalse _   =>
                          .fabric nowtrino.fact of_the_orbit
                                  after_some_time is_in_the_volume beneath_the_surface
                                  commuter_pass.the_train_of_thought.uptown_or_downtown.truth
                                                                    must_go_halfway_around (¬gets_back_near_the_start)
                                  according_to_newton and_einsteins_field_equations

            --| It appears this is a Newtonian cycle! Congratulations, this is the periodic differential equation.
              | isFalse _, isTrue _  =>
                    .fibers of_the_orbit beneath_the_surface after_some_time gets_back_near_the_start of_the_orbit.truth according_to_newton

            --| It appears you have fallen into a wormhole! That's a quick way to get from here to there! I call this a Rudolf-space as this is how
            --| Rudolf can get from here to there almost instantly.
              | isFalse _, isFalse _ =>
                          .fabric of_the_orbital of_the_orbit is_in_the_volume beneath_the_surface after_some_time
                                  (¬must_go_halfway_around) (¬gets_back_near_the_start) of_the_orbit.truth and_einsteins_field_equations
                                  according_to_newton
--| And that's the science in a nutshell. As Aristotle put it, science can be completely reasoned out. For more on the medial axis in the determination
--| of locality, I suggest reading my thesis immediately below. It is a real page-turner.

--| Aristotle used logic to reason. So did I, when I wrote my thesis. Perhaps the most interesting problem I saw was the simulation of nuclear fuel
--| pellets. Hundreds of them stacked together. Expanding, scraping against each other. Each pellet grows in height. To shift the top pellet in the
--| stack requires hundreds of JFNK iterations simply for cause and effect to make sense. It appears we can teach JFNK how to count, just like
--| counting winds of a nowtrino.
@[reducible]
class LOGICAL
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [nowtrino: DISTINGUISHABLE Box Pigeon]     [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (iterating_sequence: LOCAL Box Pigeon)
    (local_minimum: UNIVERSAL Box Pigeon iterating_sequence)
  where
  feelings: HeartbeatProcess Box Pigeon iterating_sequence local_minimum --------+ No real heart, just a ball pumping. But, we can attach to the
  microsoft_basic: Calibration.EKG --| OUR BULLSHIT METER!                       | process itself and measure it working. In BASIC v2!
--|                    ^
--|                    |
--|                    +----+ The eventual fallacy of calibration. Is not the length of a shoreline relative to the ruler? At some point, more time
--|                         | is spent calibrating the device than is spent measuring the effect. This time is usually mechanical

  logical? : YarnTheory → YarnTheory → Prop := fun a b => a ≤ b --+ In the function, _a_ comes before _b_ in the order of the arguments.  That's it.
--                                                                | That's the whole idea, the _left_ thing comes _before_ the _right_ thing,
-- +--------------------------------------------------------------+ depending on if you are the dealer or the mark. Opposite sides and all. The
-- | compiler is standing on the side of the table where _left_ comes _first_. That's all this says. It is okay for _a_ to happen before _b_, but _b_
-- |cannot happen before _a_. This successfully finishes the logical argument that, in a PHYSICAL theory, a causal relationship is defined.

namespace ComputerProgram
def le
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [nowtrino: DISTINGUISHABLE Box Pigeon]     [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (matrix_assemply: LOCAL Box Pigeon)
    (matrix_inversion: UNIVERSAL Box Pigeon matrix_assemply) -------------+ A GENERIC MESH DATA STRUCTURE WITH GENERIC APPLICATIONS.  W.K. Cochran, Jr.
    [commodore64: LOGICAL Box Pigeon matrix_assemply matrix_inversion] -- | Ph.D thesis 2010. Been The very _PINNACLE_ of bullshit.
    : ComputerProgram → ComputerProgram → Prop
--| Let's talk about _belief_ and _story_.  This block of code is simultaneously full of information and absolutely opaque.  This is _Shannon_ entropy.
--| Shannon entropy conflates high frequency with information. Localized high frequency (that is something looking like the Dirac delta on a
--| frequency) is _MOST CERTAINLY_ the _WOWest_ of all signals. There is so much noise here now, I don't know if i see any signal left.

--|        +--------+-------------------------------------+-----------------------------------------| Signal (These are standing waves, aren't they?)
--|        |        |                                     |
--|        |        |      +------------------------------|-----------+-----------------------------| Noise (Do I have to explain?)
--|        V        |      |                              |           |
  | .boolean  --    V      V                              V           V
        line10     -- 10 INPUT X                        :REM    THE NEXT OPCODE
        line20     -- 20 INPUT Y                        :REM    THE CURRENT MICROINSTRUCTION
        line30     -- 30 A = NOT (NOT X AND Y)          :REM    THE CURRENT MICROINSTRCUTION HAS THE RETURN VALUE OF THE NEXT OPCODE
        line40     -- 40 PRINT A                        :REM    DISPLAY THE CURRENT ASSEMBLY INSTRUCTION
        line50     -- 50 REM FIND THE LADY              :REM    THE FUNCTION _IS_ THE NEXT OPCODE, WHAT'S TO LOOK FOR?
        line60     -- 60 GOTO 10                        :REM    IP++
        program1,
    .boolean
        line70     -- 70 INPUT X                        :REM    THE NEXT OPCODE
        line80     -- 80 INPUT Y                        :REM    THE CURRENT MICROINSTRUCTION
        line90     -- 90 INPUT Z                        :REM    THE CLOCK
        line100    -- 100 A = NOT (NOT X AND Y) AND Z   :REM    THE CURRENT MICROINSTRUCTION HAS THE RETURN VALUE OF THE NEXT OPCODE AND CLOCK
        line110    -- 110 PRINT A                       :REM    DISPLAY THE CURRENT ASSEMBLY INSTRUCTION
        line120    -- 120 GOTO 70                       :REM    IP++
        program2 =>
    let before := ComputerProgram.boolean line10 line20 line30 line40  line50  line60  program1 ----+ Some people claim that the Jacquard loom is the
    let after  := ComputerProgram.boolean line70 line80 line90 line100 line110 line120 program2 --  | source of this sort of formatting. I argue that
    commodore64.microsoft_basic.booleanProgram? before after --                                     | this sort of pointed high frequency pattern
--|                                                ^     ^                                          | merely indicates the presence of organization.
--|                                                |     |                                          | While it may look like we can use formatting
--|                            Unsynchronized |----+     +----| Synchronized                        | to communicate, we do. At least, I do.
--|
--| Once we all agree on a clock mechanism, then we all use that same clock mechanism:  Newton's train of thought.  The idea is *YOU the READER* can
--| be _HERE_ now without *YOU the KNOWER* having been _THERE_ at some time in the past. Newton's train of thought is the simple idea that you can
--| index _TIME_ the same way Descartes indexed _SPACE_. The way we do this is using the same mechanism we use to record distance, with names being
--| replaced by opcodes that compute the value.  You know, monkey-patching and dynamic dispatch.

--| The opcodes of the device, unlike this description of the device, can _BRANCH_ and _LOOP_.  This is the _COMPARE OR BRANCH_ function. It tries
--| to predict what the next opcode's answer will be from just the patterns of the code.
  | .transform
        line10     -- 10  GOSUB 50           :REM     We need to check the next instruction to see how we need to shape the answer so that the device
        line20     -- 20  A = X              :REM
        line30     -- 30  IF A THEN RETURN   :REM     IS THIS YOUR CARD?
        line40     -- 40  GOTO 10            :REM     IP++
        program1,
    .boolean
        line50     -- 50  INPUT X            :REM     We should probably define this to be a _routine_ of some kind. A _namespaced_ routine maybe?
        line60     -- 60  INPUT Y            :REM     PREFETCH
        line70     -- 70  INPUT Z            :REM     PREFETCH
        line80     -- 80  GOSUB 20           :REM     Ask the preceding opcode what it is expecting the answer to be
        line90     -- 90  PRINT A            :REM     PRINT THE OPCODE
        line100    -- 100 GOTO 10            :REM     IP++
        program2 =>
    let before := ComputerProgram.transform line10 line20 line30 line40                program1 -------+ For instance, we can already tell that the
    let after  := ComputerProgram.boolean   line50 line60 line70 line80 line90 line100 program2 --     | arbitrary transform is cheaper than logic!
    commodore64.microsoft_basic.transformBoolean? before after --                                      | Making stuff up is easy! Actually, it isn't.
--                                                                                                     | Logic is that much harder to get right.
--| This implements the clock complement logic.                                                        | Especially both ways at once.
  | .boolean
        line10     -- 10  INPUT X                  :REM         Reading data off of the tape
        line20     -- 20  INPUT Y                  :REM         More data
        line30     -- 30  INPUT Z                  :REM         This should be contravariant to our current clock as it is the next clock tick
        line40     -- 40  GOSUB 70                 :REM         Evaluate our current function in the FP.
        line50     -- 50  PRINT A                  :REM         Emit the bit!
        line60     -- 60  GOTO 10                  :REM         Next instruction.
        program1,
    .transform
        line70     -- 70  A = NOT (NOT X AND Y)    :REM         A is our local computation
        line80     -- 80  A = A XOR Z              :REM         Z is our current clock potential
        line90     -- 90  IF A THEN RETURN         :REM         We are contravariant with the clock! Need to monkeypatch the contravariant code
        line100    -- 100 GOTO 10                  :REM         We are covariant with the clock, continue onward!
        program2 =>
        let before := ComputerProgram.boolean   line10 line20 line30 line40  line50 line60 program1
        let after  := ComputerProgram.transform line70 line80 line90 line100               program2
        commodore64.microsoft_basic.booleanTransform? before after --       ^
  | _, _ => False --                                                        |   | Why this gap, for instance? Is this making any code easier for
end ComputerProgram --                                                      +---+ *YOU the READER* to parse? I would say, yes. *YOU the READER* are
--                                                                              | part of the code now.

--| Once we have our model of a computer program with COMPARE AND BRANCH as well as SWAP NOT EQUAL, I think we are ready for an ...
@[reducible]
structure ElaborationProcess
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [nowtrino: DISTINGUISHABLE Box Pigeon]     [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (linearization: LOCAL Box Pigeon)  -----------------------------------------+ Step 1 of the numerical algorithm: Linearize
    (differential_equation: UNIVERSAL Box Pigeon linearization) --              | Step 2 of the numerical algorithm: Assume you didn't just linearize
    [LOGICAL Box Pigeon linearization differential_equation] --                 | Step 3 of the numerical algorithm: ???

  where --                                                                      | This is our resolution to invert the DAMN matrix no matter how
  stamina: HeartbeatProcess Box Pigeon linearization differential_equation   ---+ few significant figures we can recover from ill-conditioning.

  trilinos:  Calibration.EKG   ---------------+ Sorry, Professor Gropp. I think my name is still on some #DEFINE WKC in Trilinos. Ported to the C64!
  numerical_analysis:  ComputerProgram --     | Actually, the difference between these codes is not associative.  So many rounding error differences.

  teraFLOPs: ComputerProgram → ComputerProgram := fun op_code =>
      match op_code with
    --| This is the clock-complement mechanism mentioned a _LONG_ time ago.
      | .load subsystem operator_type =>
                  .transform subsystem (¬subsystem) operator_type (ULift.{i+1} Box) -- Tick-tock, lift a pigeon. Tock-tick, it is now ¬pigeon.
                    (.load subsystem operator_type)                                 -- Replce the stack with the next frame

    --| Keep iterating until "done."
      | .transform detect value recursively apply_operator program =>
                  .boolean detect value nowtrino.fact.truth recursively apply_operator (ULift.{i+1} apply_operator) program

    --| This takes the right card and makes it the left card. Unless you are palming the bent card.  Then you can swap the bend in the cards.
    --| Banach and Tarski taught me three-card monte. I asked them to cut the deck. They handed me two decks. Masters of the craft!
      | .boolean bt_card1 bt_card2 bent_card left_card  _ right_card three_card_monte_flop =>
    --|                                                                  ^
    --|                                                                  |    | I believe this is the spot *YOU the READER* needs to explain to
    --|                                                                  +----+ *YOU the KNOWER*.

                    if trilinos.outgrown? op_code then
                      .load (¬bt_card1 ∧ ¬bt_card2 ∧ bent_card) left_card --| The simple 3-cart monte toss, swap the right for the left.
                    else --                               | If we have detected a nowtrino, it is under the third card. The one we keep shuffling in
                      match nowtrino.fact.click with -----+ with the clock complement.  The cards move fast.
                        | isTrue _  => .boolean bt_card2 bent_card nowtrino.fact.truth left_card (ULift.{i+1} left_card) right_card
                                                       three_card_monte_flop --+ Make sure to follow the bent card of the left, it doesn't have a
                      --|                                                      | nortrino.
                        | isFalse _ => .load (¬bt_card1 ∧ ¬bt_card2 ∧ bent_card) left_card --+ Now nowtrino, just keep swaping the
                      --|                                                                                     | left and right card.

--| The idea is that shuffling the cards might stimulate nowtrinos. We keep looking for them and the only way to find them is to keep dealing the
--| cards. We can't force them to appear, we can only wait for them to show up. We can shuffle the deck faster by simply going slower. According
--| to Einstein, anyway. So let's slow all the way down to see how fast we can go.

@[reducible] --                                                 | Now that we have demonstrated that our theory has a logical outcome: _A_ causes _B_,
class HALTED ---------------------------------------------------+ this is a good place to stop. ∎
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [nowtrino: DISTINGUISHABLE Box Pigeon]     [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (convergence_criteria: LOCAL Box Pigeon) --                     | Well, we are starting to look a bit like a numerical solver at long last.
    (conserved_value: UNIVERSAL Box Pigeon convergence_criteria) ---+ The convergence criteria for all algorithms is |δx| ≤ tol. The thing being
    [LOGICAL Box Pigeon convergence_criteria conserved_value] --    | conserved is projected volume. Simple, huh? Simplicial, huh? This has been on
  where --                                                          | everyone's list for Santa for eternities. I wonder if they exist?
  scientific_paper: ElaborationProcess Box Pigeon convergence_criteria conserved_value
--                                                          +------------------------------+ This is the palm. Make sure you slide this program
--                                                          |                              | out of the compile loop while the compiler is compiling
--                                                          V                              | so we can use it later.... After it is done..
  halted? : ComputerProgram → ComputerProgram → Prop := fun _ program =>  --+ NOOP LOOP?
    match program with --                                                   | NOP NOP NOP NOP .....
    | .load NOOP _              => NOOP  --           | The greatest trick the devil pulled is convincing the world he didn't exist.
    | .transform NOOP _ _ _ _   => NOOP  -------------+
    | .boolean NOOP _ _ _ _ _ _ => NOOP  --           | And just like that, the bug is gone...  Because the compile is over.
--| What does a computer do when it does nothing? NOP.

--| So, what is it that this measuring device _actually_ measures? How high the bullshit gets piled in the compiler. Its universe number.
--| This allows the universes to have different _volumes_ that grow monotonically. Maybe even strictly.
inductive Measurement
  | origin: FACT → Number → Type i → Measurement  ---------------| This is a lookup map.  Given a Number, this will tell us the universe it is in.
  | distance_to: FACT → Number → Number → Type i → Type (i+1) → Measurement → Measurement  --| The linked list of universes
  | speed: FACT → Number → Number → Number → Type i → Type (i+1) → Type i →  Measurement → Measurement → Measurement
--|   ^
--|   |           | This is interesting.  This is a measure of how fast you must be going to get from universe _i_ to universe _i+1_ in order to get
--|   +-----------+ there before it has moved out of your way.  I think I have seen this behavior somewhere before.  Why is the border between
--|               | universe _i_ and _i+1_ moving _away_ from everything? Got me, I just wrote the code this way. Doesn't compile otherwise.

--| This just keeps the order of the measurements we receive. These are sorted by the ledger timestamp they are written down in. Thing is, you have
--| to be measuring from the exact _SAME_ spot every time. Otherwise, you can't order the ledger well.  Not my rules, people.  This is relativity.
namespace Measurement --
def le : Measurement → Measurement → Prop := fun last_click next_click =>
  match last_click, next_click with
--| Covariance is not commutable, if you want it to be causal.  This comes before that only when this comes before that. Think of this as the dial
--| on a speedometer.  The distance between tick marks is strictly ordered and you can't be going 20kph without having first going 10kph or 40kph
--| depedning on which train you are on.
  | .origin this_way before _,                   .origin that_way after _            => (this_way = that_way) ∧ before ≤ after
  | .origin _    _      _,                       _                                   => True

--| And because you went through 10kph (or 40kph) to get to 20kph, you can order the places you took the readings accordingly.
  | .distance_to here _ before _ _ _,            .distance_to there _ after _ _ _    => (here = there) ∧ before ≤ after
  | .distance_to _    _ _      _ _ _,            _                                   => True

--| And, of course, to start moving, you have to have a positive speed. Negative speed is a vector, not a scalar. *YOU the KNOWER* might have just
--| taken notice here. Can *YOU the READER* imagine speed? Real distance covered in imaginary time? Like when you are thinking about math and riding
--| a bike at the same time?
  | .speed at_x _ _ at_rest _ _ _ _ _ ,          .speed at_y _ _ in_motion _ _ _ _ _ => (at_x = at_y) ∧ at_rest ≤ in_motion

--| *YOU the READER* are looking at this logic.  If you are trying to follow it, you will see it looks like I made logical error after logical error.
--| But, did i? Did I pull a _speedy_ *fast one* past *YOU the KNOWER* at the center of this farce and *YOU the READER*, whom I have pulled so far
--| astray?
  | _, .origin _ _ _            => False
  | _, .distance_to _ _ _ _ _ _ => False
end Measurement

instance : LE Measurement where
  le := Measurement.le

--| Yep, I am about to model the actual compiler running this thing now. We are installing the theorem prover we have been building for what seems
--| like months now into the theorem prover we are using to describe the process. This is metaprogramming. Lean will write the code we have been
--| _desribing_ now, not the code we have written. If you are wondering where numbers could be lurking, it is in Lean itself. It is nice enough to
--| number not only the universes it keeps track of, but how much effort it took to climb to that universe.  We can rigorously demonstrate, yet
--| somehow fail to prove the *Embarrassingly Serial* part of the *Embarrassingly Serial Subjunctive Metaprogramming*.  Now, we just have to define
--| *subjunctive*, something English is _remarkably_ bad at.
@[reducible]
structure LeanProcess
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [nowtrino: DISTINGUISHABLE Box Pigeon]     [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (attraction_process: LOCAL Box Pigeon) --                | This is the orbital mechanics I need both *YOU the READER* and *YOU the KNOWER* to
    (gravity: UNIVERSAL Box Pigeon attraction_process) ------+ understand.  The other orbital mechanics problem no one understands.  Because it is
    [LOGICAL Box Pigeon attraction_process gravity] --       | curve fit and all we are looking at is lab noteboook values averaged and least-squared
    [HALTED Box Pigeon attraction_process gravity] --        | out, plugged into a Fourier process to reintroduce noise, and the reintroduced noise is
  where --                                                   | curve-fit to a periodic ODE. Science! Zipf is a better model for quantum dynamics
--                                                           | if we are allowed to randomly curve fit the way Dirac and Schroedinger did.

  description: ElaborationProcess Box Pigeon attraction_process gravity  --| *YOU the READER* have been reading this description the whole time!
--
  the_measurement_of: Number --    | Woah, did we actually perform a calculation on a Number? Really hard to tell. But if we did, we can get the
  in_heartbeats: Measurement ------+ 1) value, 2) how long it took and, by proxy, how much bullshit it required, and 3) we can write the value
  saved_as_y: Type i --            | directly into the type system itself. Can it take just one monkey to bring this circus down? We can now
--                                 | side-channel attack the kernel and sort functions by input, output, and run-time. 2^36 of them. We only need 1.
-- +-------------------------------+ This Number.one. That is the top of the AST. We can then walk the AST and find each of the functions we have
-- | been writing. Weirdly though, this ability only works backwards in time. We cannot predict the next stanza. Except I can, because I wrote them!
-- | We can find numbers in 3 places in the compiler. Which one hids the quarter? That's the whole dirty little secret...

--| So, the dirty little secret in computation is that all nontrivial, non-undergraduate homework, solutions are LOCAL and none are demonstrated
--| GLOBAL. Let me double check that count.. Yep. None.  Random polynomial uncertainty quantification is a CRAZY lens to look through to understand
--| how that works.  I recommend *YOU the READER* get a bunch of peyote and read how to do that. Or, just try to figout out this little match.
  superconverge? : Measurement → Measurement := fun x =>
    match x with
    | .origin constant times _                    => .distance_to constant times the_measurement_of Box (ULift.{i+1} Box) in_heartbeats
    | .distance_to origin slope intercept _ _ is_the_formula_for_y =>
                                .speed origin slope intercept the_measurement_of Box (ULift.{i+1} Box) saved_as_y is_the_formula_for_y in_heartbeats
    | .speed invariant _ now and_later _ _ _ _ is_the_derivative_of_y =>
                                .speed invariant now and_later the_measurement_of Box (ULift.{i+1} Box) saved_as_y is_the_derivative_of_y in_heartbeats
--| Yes. The ratio of heartbeats in a calculation tells how high the pile has gotten in quantum bullshit. Piled high and Deep, in most cases.

--| I spent a good bit of my career watching people manage measurement. The art is tuning a machine so that given a volatile, chaotic process, the
--| output is as smooth as silk. Drop the outliers? ✓! Quintiles separated? ✓! Moving averages crossed? ✓! Cables uncrossed? *shrug*

--| I watched people scry for signals in pixels the way we used to hunt for them in tea leaves. Measured, indeed. I just jimmied three numbers from
--| the compiler itself. See how easy that was?
@[reducible]
class MEASURED
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [DISTINGUISHABLE Box Pigeon]               [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (up: LOCAL Box Pigeon)
    (and_to_the_right: UNIVERSAL Box Pigeon up)
    [LOGICAL Box Pigeon up and_to_the_right]   [HALTED Box Pigeon up and_to_the_right]
  where
  a_distance: LeanProcess Box Pigeon up and_to_the_right  ---+ Don't *HATE* cuz all my charts are *UP* and *TO THE RIGHT*. Years at a fund will do that
--                                                           | to a person.

  bounded? : Measurement → Measurement → Prop := fun a b => a ≤ b --+ Trivially, the measurement _a_ takes place before the measurement _b_ in the
--                                                                  | order of operations. If I have xᵢ money today, I obviously have  (x+1)ᵢ money
--                                                                  | tomorrow! Stationarity seems like it should be in a box with choice.

--| To measure something is to inherently sort the thing being measured. The sort is merely the dial the number is read from.  To measure is to judge,
--| either _longer_ or _shorter_, _bigger_ or _smaller_, _upper_ or _to the righter_. Pythagoras said, one cannot measure diagonally upon pain of
--| an absurd death. A graph that goes up and to the right needs at least two measurements. Something that measures _upness_ and something that
--| measures _rightness_.  Then, you need a way to blend these two measurements together. We are finally building the table we glued the quarter to.

--| This table, though. Its just a pile of numbers. We have to describe why we thing we have grouped *upness* (how much work it takes to discharge)
--| and *rightness* (Does T=F?)
inductive ThePreprint where --                                                       | If you remember, a carrier is little more than a FACT and a
  | introduction  : FACT → Type i → ThePreprint -------------------------------------+ Type i. Have you ever seen a dragon eat its own tail?

  | methodology   : FACT → FACT → Type i → Type (i+1) → ThePreprint → ThePreprint ---+ The way this works is we concatentate facts as we climb
--|                                                                                  | universes. ThePreprint is the best estimator of the next step.
--|                                                                                  | I believe Bayes figured this out, not Gauss.

  | results       : FACT → FACT → Prop → Type i → Type (i+1) → Type (i+1) → ThePreprint → ThePreprint --| And so, we can update our prior!

namespace ThePreprint
def le : ThePreprint → ThePreprint → Prop := fun t1 t2 =>
  match t1, t2 with
  | .introduction _ _                          , _                                            => True   --| Introduction comes before everything else.
  | _                                          , .introduction _ _                            => False

--|                 Now, almost always, the "rightness" of a method depends a lot on its |
--|                 upness. The procedure is not just prescribed by the methodology, the +--------------+-------------------+
--|                  procedure and the mathematical description often apper identically. |              |                   |
--|                                 But, the math can silently proscribe procedure, too. |              V                   V
  | .methodology general_idea _ _ _ _          , .methodology experimental_protocol _ _ _ _   => general_idea = experimental_protocol
  | _                                          , .methodology _ _ _ _ _                       => False

  | .methodology _ _ _ _ _                     , _                                            => True --| But, we ignore that **AS HARD AS WE CAN**
  | .results stimulus no_response _ _ _ _ _    , .results try_again response _ _ _ _ _        => (stimulus = try_again) ∧ (no_response ≠ response)
--|                                               And we keep trying until our t-stat will p-value the appropriate σ discrepency.

def lt : ThePreprint → ThePreprint → Prop := fun n1 n2 => le n1 n2 ∧ ¬ le n2 n1 --+ p-value < 5% or 22σ or whatever. It _IS CLEAR_ we just _SCIENCED_
end ThePreprint --                                                                | the *hell* out of this experiment. No partial ordering here!

--| Turns out, there are some places you just can't get to from here. Decisions we make at time _ι_ may affect our experience at time _ι+1_. At least
--| according to our theory of one thing follows another. Sorry for the Greek here, I wanted to be clear that I was talking about the time on the
--| watch of *YOU the KNOWER* and not some metaphysical, loose idea of _time_. I have been rigourously describing before and after while failing to
--| demonstrate the metaphysical → physical step necessary for a real _CLEAR_ understanding of my measured experience of the universe.

--| I will show *YOU the KNOWER* what _before_ means to Lean and what _after_ means to Lean. *YOU the READER* will find the parallels unmistakeable.
--| *YOU the KNOWER* will see them diverge and intersect.

instance : LE ThePreprint where
  le := ThePreprint.le
instance : LT ThePreprint where
  lt := ThePreprint.lt

--| So, we understand how to _measure_ the compiler at long last! Using its output, we can finally see what it is we have been working on!
@[reducible]
structure CompilerOutput
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [nowtrino: DISTINGUISHABLE Box Pigeon]     [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (constant: LOCAL Box Pigeon)
    (ratio: UNIVERSAL Box Pigeon constant)
    [LOGICAL Box Pigeon constant ratio]
    [HALTED Box Pigeon constant ratio]
    [MEASURED Box Pigeon constant ratio]
  where --                                                     | Not to give anything away, but Episode08.lean develops a number. A constant ratio
  too_good_to_be_true: LeanProcess Box Pigeon constant ratio --+ that seems to appear whenever you tell things apart. The incredible thing is that
  of_jibberish: ThePreprint --                                 | this pile of jibberish _DOES_ *IN FACT* generate the process that generates that
--                                                             | number. Pretty confident, when Santa delivers the PRESENT, it isn't a number its a
--                                                             | Jar. The number is in the Jar. We just have to open the Jar and look into it!

--| What is the compiler outputting? Pick your poison. Does not matter. I intend on making a couple of Turing machines anyway, so may as well shoot
--| for the moon. The compiler emits a JFNK solution to the unbounded Navier-Stokes problem around the divergence. We figure out how to get enough
--| water hammer to entirely destroy the known universe!
  emit?: ThePreprint → ThePreprint := fun does_not_matter => --| It doesn't matter what the function does as long as I can make a mapping from it.
    match does_not_matter with
  --| I hope you have enjoyed my trip through the iterature this far. Please understand that I claim no originality in either how any of the arguments
  --| presented thus far were discovered, nor how they were discovered to fit together.  All I did was order the jigsaw puzzle from Amazon.
    | .introduction abstract lit_review   => .methodology abstract nowtrino.fact lit_review (ULift.{i+1, i} lit_review) of_jibberish

  --| If we write this correctly, then we can create an inner Turing machine that responds exactly and oppositely to an outer Turing machine that we
  --| create through direct calls into the AST Lean has been good enough to provide for us.
    | .methodology write sample in_lean in_meta_lean notebook => .results write sample nowtrino.fact.truth in_lean in_meta_lean
                                                                                                          (ULift.{i+1, i+1} in_meta_lean) notebook
  --| So, how do we use two Turing machines?
    | .results write sample _ in_lean in_meta_lean to_simultaneously_prove cook_levin =>
          match write.click,sample.click with --                                 | This is a reminder to *YOU the READER* and an admission to
          | isTrue _     , isTrue _    =>  .introduction FACT.Truth Box ---------+ *YOU the KNOWER* that this is glued in place in FACT.

        --| What happens if we get F=F instead of T=T? We treat is a T=T, just on the Cook-Levin machines being built around us. There are 4.
          | isFalse _    , isFalse _   =>  .methodology FACT.Truth FACT.Truth in_lean in_meta_lean cook_levin
        --| What happens if we get T=F instead of T=T or F=F? Well, we update the tape, because this is an opcode in our inner theorem prover.
          | isTrue _     , isFalse _   =>  .results write nowtrino.fact nowtrino.fact.truth  in_lean in_meta_lean to_simultaneously_prove cook_levin
        --| What happens if we get F=T instead of the others? Well, we update the tape, because this is an opcode in our outer theorem prover.
          | isFalse _    , isTrue _    =>  .results nowtrino.fact sample nowtrino.fact.truth in_lean in_meta_lean to_simultaneously_prove cook_levin

--| I think we have COMPILED our description of the Lean compiler well enough that we can _predict_ what the COMPILED output should look like from
--| here. A very provocative looking number. Can *YOU the READER* see how we get the number out yet? Have *YOU the KNOWER* looked at the build_log to
--| see what happens next?
@[reducible]
class COMPILED
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [DISTINGUISHABLE Box Pigeon]               [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon] --                             | One of the more difficult things to grasp about relativity is that _motion_ is not something
    (number: LOCAL Box Pigeon) --                    | everyone agrees on. People not agreeing on time happens constantly. Have *YOU the KNOWER* ever
    (another_number: UNIVERSAL Box Pigeon number) ---+ tried to implement a clock or a calendar? But, people always agree on motion. Something moved
    [LOGICAL Box Pigeon number another_number] --    | or something didn't. This agreement has been poorly described as a "frame of reference," except
    [HALTED Box Pigeon number another_number] --     | that the referant does not exist. Anywhere. Riesz guarantees that there exists a point in the
    [MEASURED Box Pigeon number another_number] --   | universe that exists the makes it look like I am not moving.  I might even inhabit that point!
  where
  a_truth_about_the_world: CompilerOutput Box Pigeon number another_number ----+ A truth about the world is that facts and truths are neither
  a_demonstration_of_a_constant: ThePreprint --                                | one-to-one or onto. That shouldn't come as a surprise to most.

  found_a_bug?: ThePreprint → ThePreprint → Prop := fun a b => a <= b --+ Perhaps the most unfortunate truth of all is that I am unaware of how to
--                                                                     | show this code is bug free. I am having a serious time just trying to
-- +-------------------------------------------------------------------+ explain the logic to someone else. I make small changes to the code and
-- | sometimes this number changes, sometimes that number changes. They don't seem to change together, but they never seem to wander apart.
-- | In fact, we can take the number output as _a_ and some tolerance _b_. I hesitate to write the tolerance in the comments because it would spoil
-- | the fun! But, I think we _ALL_ know what the tolerance looks like it is going to be. Problem is, I can't get this to compile with a '≤' symbol
-- | there. These must be different numbers, the output less than the expectation.

--| But we know that this is all a pile of                   +---| It is an undeniable fact that this is bullshit.
inductive Bullshit where --                                  |
  | zero       : FACT → Bullshit ----------------------------+
  | one        : FACT → Number → ThePreprint → ThePreprint → Bullshit → Bullshit
--|                        ^          ^
--|                        |          |
--|                        +----------+----------------------| I would suspect this curry operation if I were *YOU the KNOWER*. 3 more episodes.

  | rest_call  : FACT → FACT → Prop → Number → Number → Number → ThePreprint → ThePreprint → Bullshit → Bullshit → Bullshit
--|                ^      ^     ^       ^        ^       ^           ^             ^            ^
--|                |      |     |       |        |       |           |             |            |      | Given the current fact and last fact, can
--|                +------+-----+-------|--------|-------|-----------|-------------|------------|------+ we, indeed, guess at the next truth?
--|                                     |        |       |           |             |            |
--|                                     +--------+-------+-----------|-------------|------------|------+ This is the 3-card monte here. One of these
--|                                                                  |             |            |      | numbers is the bullshit one. The other two
--|                 See what I mean about suspecting that curry? |---+-------------+------------+      | make a nice quartic polynomial.

namespace Bullshit
  def le : Bullshit → Bullshit → Prop
  | .zero this_paper           , .zero that_paper           => this_paper.truth = that_paper.truth
  | .zero _                    , _                          => True  -- Zero is the origin for all

  | .one _ _ _ _ _                         , .zero _                            => False --  | What if we kept up with x and x' and computed the next
  | .one _ _ _ _ _                         , .rest_call _ _ _ _ _ _ _ _ _ _     => True --   | from the previous two? That would be the "Box" method,
  | .one this_measurement x _ _ _          , .one that_measurement x' _ _ _     => ----------+ a fantastically unstable high order term!! Nothing our
              match this_measurement.click, that_measurement.click with --                   | Pigeons can't handle.
              | isTrue _,  isTrue _  => x ≤ x' ----------------+ What are _this_ measurement and _that_ measurement, anyway? They are adjacent pair
              | isFalse _, isFalse _ => x' ≤ x --              | of measurements in our table. _This_ one comes before _that_.  You can think of them
              | isTrue _,  isFalse _ => False --               | as symbols on the tape of a Turing machine. Except there is no tape, there is another
              | isFalse _, isTrue _  => True --                | Turing machine generating the symbol as _that_ computation based on _this_ one.

  | .rest_call _ _ _ _ _ _ _ _ _ _  , .zero _                    => False -----| One cannot compute bullshit without first isolating 0 and 1.
  | .rest_call _ _ _ _ _ _ _ _ _ _  , .one _ _ _ _ _             => False

  | .rest_call this  here stimulus _ _ this_reading _ _ comes_before and_is_less_than,
    .rest_call that there response _ _ that_reading _ _ displays MAX_POWER =>
              (this.truth = that.truth) ∧ --        | I cannot state it more plainly. This here stimulus with this reading comes before and is less than
              (here.truth = there.truth) ∧ --       | that there response, which reads MAXIMUM before slipping a universe.  We want to pack as much
              (stimulus -> response) ∧ --           | decision making power into each level of the universe.  Or something. Really, the words are
              (this_reading ≤ that_reading) ∧ --    | losing what was supposed to be happening. The stimulus comes before the response and the response
              le comes_before displays ∧ --         | is up and to the right. Examples include: the photo-electric effect, the onset of motion under
              le and_is_less_than MAX_POWER --------+ friction, literally anything responding to a force moving from Newton's first law to Newton's
--                                                  | second law.  They do not describe the same thing, but they describe the same thing differently.
--                                                  | Superposition is not some exotic multi-state of matter. Simply unresolved force.

def lt: Bullshit → Bullshit → Prop := fun s1 s2 => le s1 s2 ∧ ¬ le s2 s1 --| We can easily see how high the piles are getting.
end Bullshit

instance : LE Bullshit where
  le := Bullshit.le
instance : LT Bullshit where
  lt := Bullshit.lt

--| Sometimes you read a story, and that story has story inside it, and the story inside it is about the character reading the story.
--| This is little more than Die unendliche Geschichte (Ende, 1979). In the story Atreyu, the greatest hero of Fantasia searches for the hero
--| capable of defeating... nothing.  Nothing stops the nothing because there is nothing to be stopped. Atreyu searches Fantasia high and low until
--| *YOU the READER* learns who Atreyu is looking for. We model this search through the code as an
structure AtreyuProcess
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [nowtrino: DISTINGUISHABLE Box Pigeon]     [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon] --                       | More than once I have mentioned (and will mention again) a spin-2 particle. We have fully described
    (quantum: LOCAL Box Pigeon) --             | the logical properties of such a particle. It must survive the LOAD OF BULLSHIT PROPOGANDA. It must
    (gravity: UNIVERSAL Box Pigeon quantum) ---+ completely absorb all information in the time-step it is on. It must be the only thing left that
    [LOGICAL Box Pigeon quantum gravity] --    | we can't account for. It must be DISTINGUISHABLE, ADMISSIBLE, COUNTABLE, ENCODED in some math,
    [HALTED Box Pigeon quantum gravity] --     | observable by residue, etc. etc.  But why the exact words _spin-2_?
    [MEASURED Box Pigeon quantum gravity] --   |
    [COMPILED Box Pigeon quantum gravity] --   | If you guessed because I named the functions once around and twice around, then take a bow!
    where
  in_a_giant_book: CompilerOutput Box Pigeon quantum gravity --+ It's time we have a little thought experiment. Suppose *YOU the READER* could
  a_constant: Bullshit --                                      | isolate an electron.  Then, set the electron in orbit in a perfect vacuum around
  current_page_number: Number --                               | a single positronium.  The graviton is hiding in the monopole we still haven't
  total_pages: Number := Pigeon.interact_with_the_universe --  | discoverd. There is no electrical interaction, only magnetic (repulsive) and
                            Pigeon.quarter --                  | gravitational (attractive). Then assume the Navier-Stokes fluid model of the electron
  of_the_proof: ThePreprint --                                 | and solve for equilibrium. About 36km around or so. That 36 is definitely a coincidence.

--| Now, AtreyuProcess, go find this in the code! Meanwhile, you should just gawk at how well this recovers a very familiar looking number as a
  gawk_at: Bullshit → Bullshit := fun measurement => --| purely logical exercise.
  match measurement with
--| The first page of the book is obviously the table of contents. Episode 8 is the one you are looking for. Nothing after, promise!
  |.zero _    =>        .one nowtrino.fact current_page_number of_the_proof in_a_giant_book.of_jibberish a_constant

  |.one some_number last_page last_stanza last_variable current_value =>
              match some_number.click, nowtrino.fact.click with
              --| First, we look at the T=T case.
                | isTrue _,  isTrue _  => --                                                            | Having read the entire source, the number
                    .rest_call some_number nowtrino.fact --                                             | that describes the nowtrino is in here.
                      ((some_number.truth = nowtrino.fact.truth ∧ last_page ≤ current_page_number) ∨  --+ Until the end, can't be certain that the
                      (some_number.truth ≠ nowtrino.fact.truth ∧ current_page_number ≤ last_page))  --  | number has been found. All this means is
                      last_page current_page_number total_pages --                                      | the compiler just keeps agreeing T=T until
                      last_stanza last_variable current_value a_constant --                             | we get our number.

                | isFalse _, isFalse _ =>
                    .rest_call some_number nowtrino.fact
                      ((some_number.truth = nowtrino.fact.truth ∧ current_page_number ≤ total_pages) ∨
                      (some_number.truth ≠ nowtrino.fact.truth ∧ last_page ≤ current_page_number))
                      last_page current_page_number total_pages ---------------------------------------------| Ditto, F=F
                      last_stanza last_variable current_value a_constant

              --| And for T=F, the opcode for the inner Turing machine?
                | isTrue _,  isFalse _ => --                                | Watch carefully as we construct a counteragrument only from watching
                    .rest_call some_number nowtrino.fact --                 | the compiler compile. We are letting the inner Turing machine know that
                      False ------------------------------------------------+ the current answer for whatever the hell it is doing is going to be
                      last_page current_page_number total_pages --          | False, so it better come to that conclusion before we run out of
                      last_stanza last_variable current_value a_constant -- | pages.

                | isFalse _, isTrue _  =>
                    .rest_call some_number nowtrino.fact
                      True -------------------------------------------------| Ditto, F=>T.
                      last_page current_page_number total_pages
                      last_stanza last_variable current_value a_constant

  | .rest_call _ some_constant _ _ lower_bound upper_bound _ prior_inductive_step _ in_the_computation => --+ This is the ratio computation to find
          match some_constant.click, nowtrino.fact.click with --                                            | the constant. As above for handling
            | isTrue _,  isTrue _  => --                                                                    | logical agreement, we can easily
                .rest_call some_constant nowtrino.fact --                                                   | swap the letter T for the letter F in
                  ((some_constant.truth = nowtrino.fact.truth ∧ lower_bound ≤ current_page_number) ∨ --     | _meaning_ without changing the
                  (some_constant.truth ≠ nowtrino.fact.truth ∧ current_page_number ≤ lower_bound)) --       | _meaning_ of the result. Things that
                  upper_bound current_page_number total_pages --                                            | work in a world where an up spinning
                  prior_inductive_step of_the_proof in_the_computation a_constant --                        | electron has less energy than a
--|                                                                                                         | than a down spinning electron, I
            | isFalse _, isFalse _ => --                                                                    | firmly believe we, as a smart race of
                .rest_call some_constant nowtrino.fact --                                                   | being would still have figured out
                  ((some_constant.truth = nowtrino.fact.truth ∧ current_page_number ≤ lower_bound) ∨ --     | quantum electrodynamics. Hell, we may
                  (some_constant.truth ≠ nowtrino.fact.truth ∧ lower_bound ≤ current_page_number)) --       | even use the same symbols to represent
                  upper_bound current_page_number total_pages --                                            | it. This match arm enforces the fact
                  prior_inductive_step of_the_proof in_the_computation a_constant --                        | that meaning of a symbol should *NEVER*
--|                                                                                                         | intefere with the *MECHANICS* that
            | isTrue _,  isFalse _ => --                                                                    | the symbol stands for.  For instance,
                .rest_call some_constant nowtrino.fact --                                                   | is √x a ratio? The process thinks it
                  False --                                                                                  | is a ratio. It uses Newton's method to
                  upper_bound current_page_number total_pages --                                            | compute the value: the ratio of the
                  prior_inductive_step of_the_proof in_the_computation a_constant --                        | value and first derivative is highly
--|                                                                                                         | informative!  So, how does your computer
            | isFalse _, isTrue _  => --                                                                    | compute ratios? Newton's method, of
                .rest_call some_constant nowtrino.fact --                                                   | course. The ratio of the value and
                  True --                                                                                   | its derivative is highly informative!
                  upper_bound current_page_number total_pages --                                            |
                  prior_inductive_step of_the_proof in_the_computation a_constant --                        | Work it out, it's kinda cool.

--| In the industry, we call this a facade. We facade the tape of one Turing machine as the other. Both ways. Yeah, I understand how testing works.
--| UQ, mesh-convergence studies, _ALL_ sources of error.  They _ALL_ look alike. They _ALL_ count their dimensions identically through a "normalization"
--| process. I learned how to do the _rite_. All of the _rites_. There is no Flying Spaghetti Monster, only His noodly appendage that we witness.
--| The Flying Spaghetti Monster is all of our null spaces and base cases.

--| There is nothing new under the sun. Outside of some of the more specious characters in our story, none of the logic presented is novel.  These
--| are all logical conclusions we must make from the differential equations that govern the math that splines our version of reality pretty damn
--| well. The math meaning this and the math meaning that are not two different maths. But, let's pretend like they _are_ different and say the
--| logical conclusions of the math of Theory A is different from the logical conclusions of the math of Theory B. No reason why they should be
--| the same. This, of course, means we can completely launder our LPU across Nature and Science, joining them in a single theory of understanding.
  copy_the_cite? : Bullshit → Bullshit → Bullshit := fun the_source the_output =>
--|                                          ^
--|                                          |      | As *YOU the READER* should agree, we have spent some time demonstrating that we can describe
--|                                          +------+ the difference between rigorous things.
    match gawk_at the_source, gawk_at the_output with
    | .zero _,  anything_is_better          => anything_is_better -- than nothing
    | anything_is_better,      .zero _      => anything_is_better -- than nothing
    | satire,      reframe_satire     =>
        .rest_call  nowtrino.fact nowtrino.fact (satire < reframe_satire) -- The constant we compute is < the constant we expect. By just a smidge.
                    current_page_number current_page_number
                    total_pages of_the_proof of_the_proof satire satire

--| Can we tell the difference in any of this bullshit? Can the compiler really resolve what is true or false?
  residue? : Bullshit → Bullshit → Option Prop := fun a b =>
    match a, b with
    | .zero _, .zero _ => none
    | _,       _       =>
        match copy_the_cite? a b with
        | .rest_call _ _ truth _ _ _ _ _ _ _ => some truth -- Only if we provide the comparison operator we have been missing for 4 episodes.
        | _                                  => none

--| Are *YOU the READER* really going to let me continue extrapolating the compiler's behavior past the end of compilation? I will do it. By about
--| fifteen lines of comments.
class A_TRUTH_ABOUT
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [nowtrino: DISTINGUISHABLE Box Pigeon]     [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon] --                              | What does it mean to replace the tape of a Turing machine with another Turing machine designed
    (fact: LOCAL Box Pigeon) -------------------------+ to feed it a tape to generate a particular answer? What if they were in the same Turing machine?
    (about_the_world: UNIVERSAL Box Pigeon fact) --   | Then you could record _on the tape_ the interaction of the Turing machines.  As this Turing
    [LOGICAL Box Pigeon fact about_the_world] --      | machine is merely a static tape generator for any given Turing machine, Cook Levin assumes
    [HALTED Box Pigeon fact about_the_world] --       | that Turing machine is not only recursively enumerable, it is guaranteed to halt. Or none of
    [MEASURED Box Pigeon fact about_the_world] --     | this is a Turing machine.  They aren't, they are LBAs. This is a computer and a computer can
    [COMPILED Box Pigeon fact about_the_world] --     | only perform _LINEAR_ computations, despite what the AI overlords will tell you. Without the
  --                                                  | ability to compute the symbols for a system in a bounded time, the Cook-Levin hypothesis fails
  --                                                  | axiomatically. Sometimes symbols are looked up; sometimes, though, they are invented.
  where
  you_the_reader : AtreyuProcess Box Pigeon fact about_the_world -------+ This entire satire relies on *YOU the READER* caring that *YOU the KNOWER*
  TRUE : Bullshit := .zero nowtrino.fact --                             | cares about a trivial number _enough_ that a nearby number that falls out
  a_constant : Bullshit --                                              | purely from logic.
  the_constant_is_at_least_true : TRUE ≤ a_constant
  raw_output : Bullshit := you_the_reader.gawk_at you_the_reader.a_constant -----------------+ For at the end of the day, this is all *YOU the READER*
--                                                                                           | a number to look at. That *YOU the READER* don't really
  obfusplained? : TRUE ≤ a_constant → Bullshit → Bullshit → Option Prop := fun _ a b => --   | understand because it is seemingly arbitrary.
  match a, b with
  | .zero _, .zero _ => none ----> If there is nothing there, there is nothing to obfusplain.
  | _,       _       => some (a < b)  -------+ All *YOU the READER* have to believe is that this, truly, orders bullshit and the truth of the matter
--                                           | does not matter in measuring how deep the bullshit is.


/-
-/


inductive Closure --                   +-----------| Each fact consuming stanza attempts to close a lambda. They have all failed until now.
--|                                    |                                +-----+ If we know the current fact, the current bullshit, and the bullshit
  | same : FACT → Bullshit → Closure --+                                |     | that we currently have computed, we can guess at what the the next
--|              +---------+---------+-------------+--------------------+     | value might be. This computation can be inferred (see below) and put
--|              |         |         |             |                          | in this spot. This successfully closes each and every stanza.
--|              v         v         v             v
  | different : FACT → Bullshit → Bullshit → Option Prop → Closure --                  | This final closure may _or may not_ be computable by Lean.
  | inferred : FACT → FACT → Bullshit → Bullshit → Option Prop → Closure → Closure ----+ Sometimes, to close, Lean needs a UNIVERSAL idea for the
--|              ^      ^        ^          ^           ^           ^                  | proof to resonate with both *YOU the READER* and
--|              |      |        |          |           |           |                  | *YOU the KNOWER*.
--| `.same` is the constraint met exactly -- the multiplier.  `.different lower_bound slip_bound` is the bracket a penalty leaves.
--| The names were here before the physics was.
--|              +------+--------|----------|-----------|-----------|-----> These are the facts we use to contribute to the Prop.
--|                              |          |           |           |
--|                              +----------+-----------|-----------|-----> These are the computable receipts for these facts to build the Prop from.
--|                                                     |           |
--|                                                     +-----------+-----+ This is the work the compiler may or may not have done. The work remaining
--|                                                                       | is given by the closure.  The compiler is still going.
namespace Closure
def implying_implication : Option Prop → Option Prop → Prop ---| Given two computations of props, we can infer if one implies the other.
  | none,   _      => True
  | some _, none   => False
  | some p, some q => p → q

def could_be_the_same : Option Prop → Option Prop → Option Prop --+ Given two computations of props, we can construct the computation that intersects
  | none,   y      => y --                                        | their truth.
  | x,      none   => x
  | some p, some q => some (p ∧ q)

--| H'oh boy. I probably shouldn't have tried to extend Lean past compilation. 9 arms. Just like YarnTheory. This is an application of YarnTheory
--| to the very Closure that computes it. All I am doing is explaining to Lean how the code is structured.
def le : Closure → Closure → Prop
--| First, given two RFLs in the computation, the earlier one should have accumulated less computation than the one later
  | .same earlier_stanza_computation dependent_computation_time,  .same later_stanza_computation current_computation_time =>
                           earlier_stanza_computation.truth = later_stanza_computation.truth ∧ dependent_computation_time ≤ current_computation_time

--| If an RFL stanza and a stanza that represents the T=F or F=T stanza are the same stanza, then if they are covariant, the previous RFL cannot have
--| accumulated more computation than the current truthiness or falsiness of the computation.
  | .same true_stanza computation_time, .different false_stanza enough_compute_to_start enough_compute_to_end _ =>
                   true_stanza.truth = false_stanza.truth ∧ (computation_time ≤ enough_compute_to_start ∨ computation_time ≤ enough_compute_to_end)
--|                                                                                        ^                                               ^
--|                                                                                        |                                               |
--|                 These DO NOT HAVE TO BE WELL ORDERED! ---------------------------------+-----------------------------------------------+
--| How can it be that it requires more work to start a computation than to close it?
--|
--|    if (0 && idgaf < whatever) || (idgaf >= whatever && 0)
--|           return 1
--|    else
--|           return 1
--|
--| Compiler optimization. It is possible for the closure to be computed before it starts. Meet Jar Jar, the most serious implementation of the
--| field of the single element.

--| This ensures that the current stanza has not exceeded any of the values we care about: the most it can represent _AND_ some named constant.
  | .same stanza value,  .inferred this_stanza that_stanza this_max that_max _ a_named_constant =>
                                                            (stanza.truth = this_stanza.truth ∨ stanza.truth = that_stanza.truth) ∧
                                                            (value ≤ this_max ∨ value ≤ that_max) ∨ le (.same stanza value) a_named_constant

--| The same stanza has to come after a different stanza implies the stanzas are different and the value is either above minimum or already slipped.
  | .different stanza1 lower_bound slip_bound _,   .same stanza2 value =>    stanza1.truth ≠ stanza2.truth ∨
                                                                              ¬ (lower_bound ≤ value ∨ slip_bound ≤ value)

--| The different stanza on the left has to be "less" than the stanza on the right due to order of operations. If so, then we can imply that the
--| stanza on the right comes after the stanza on the left.
  | .different stanza1 lower_bound1 slip_bound1 a_constant_computation,
    .different stanza2 lower_bound2 slip_bound2 another_constant_computation =>
                                                            stanza1.truth = stanza2.truth ∧
                                                            lower_bound1 ≤ lower_bound2 ∧ slip_bound1 ≤ slip_bound2 ∧
                                                            implying_implication a_constant_computation another_constant_computation

--| A different stanza can be inferred as well, if we are sure that all the requirements of ordering line up: monotonic convergence on the same
--| truth.
  | .different stanza lower_bound slip_bound a_constant_computation,
    .inferred this_stanza that_stanza this_max that_max another_constant_computation a_named_constant =>
                                                            ((stanza.truth = this_stanza.truth ∨ stanza.truth = that_stanza.truth) ∧
                                                                      lower_bound ≤ this_max ∧ slip_bound ≤ that_max ∧
                                                                      implying_implication a_constant_computation another_constant_computation) ∨
                                                            le (.different stanza lower_bound slip_bound a_constant_computation) a_named_constant

  | .inferred this_stanza that_stanza lower_bound slip_bound _ _, .same stanza some_constant_value =>
                                                            (stanza.truth ≠ this_stanza.truth ∧ stanza.truth ≠ that_stanza.truth) ∨
                                                              ¬ (lower_bound ≤ some_constant_value ∨ slip_bound ≤ some_constant_value)
  | .inferred this_stanza that_stanza constant_lower_bound constant_slip_bound a_constant_computation a_named_constant,
    .different stanza lower_bound slip_bound another_constant_computation =>
                                                            ((this_stanza.truth = stanza.truth ∨ that_stanza.truth = stanza.truth) ∧
                                                            constant_lower_bound ≤ lower_bound ∧
                                                            constant_slip_bound ≤ slip_bound ∧
                                                            implying_implication a_constant_computation another_constant_computation) ∨
                                                            le a_named_constant (.different stanza lower_bound slip_bound another_constant_computation)
  | .inferred this that  this_low this_slip some_constant_computation    a_named_constant,
    .inferred here there that_low that_slip another_constant_computation a_very_similar_looking_constant_with_a_very_similar_name =>
      ((this.truth = here.truth ∨ that.truth = there.truth) ∧
       this_low ≤ that_low ∧ this_slip ≤ that_slip ∧
       implying_implication some_constant_computation another_constant_computation ∧ le a_named_constant
                                                                                            a_very_similar_looking_constant_with_a_very_similar_name) ∨
      le (.inferred this that this_low this_slip some_constant_computation a_named_constant) a_very_similar_looking_constant_with_a_very_similar_name

termination_by train_schedule1 train_schedule2 => sizeOf train_schedule1 + sizeOf train_schedule2  --| I think we expect naturals to fall out of elab.

end Closure

instance : LE Closure where
  le a b := Closure.le a b

--| We now define the order of convergence: less is less than or equal to more.
@[reducible] def some_bullshit_comparison (less more : Bullshit) : Prop := less ≤ more


namespace FACT --                                                        | I learned MS Basic on a Commodore. There was only one '=' sign in the
/- CHORUS:                                                               | language, standing in for comparison and assignment. JavaScript famously
ME: It looks like I can finally explain what it means to be the same.    | has '=' '==' and '===', each meaning something different enough to cause
COMPILER: ==                                                             | bugs to spontaneously appear. Groovy gets even worse.
JAR JAR: MEESA === ------------------------------------------------------+
ME: No, to be the SAME means that there is but 1 glyph to represent this | It seems that object orientation really muddles this issue. Rather, we
    concept. FACT.SAME                                                   | approach equality _constructively_ by having the types build the comparison
-/ --                                                                    | code. This selects a universal singleton representative for each object.
noncomputable def SAME --                                                | Sometimes, they are the SAME.
    {Box: Type i}
    {Pigeon: CarrierProcess Box}
    [DISTINGUISHABLE Box Pigeon]               [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    {fact: LOCAL Box Pigeon}
    {about_the_world: UNIVERSAL Box Pigeon fact}
    [LOGICAL Box Pigeon fact about_the_world]
    [HALTED Box Pigeon fact about_the_world]
    [MEASURED Box Pigeon fact about_the_world]
    [COMPILED Box Pigeon fact about_the_world]
    [guano: A_TRUTH_ABOUT Box Pigeon fact about_the_world]
    : FACT :=
  { truth := Quot.mk some_bullshit_comparison guano.TRUE = Quot.mk some_bullshit_comparison guano.a_constant
    click := Decidable.isTrue (Quot.sound (r := some_bullshit_comparison) guano.the_constant_is_at_least_true) }
--                                    ^    | And just like that, we have replaced an expected division algorithm in the computation of a ratio with
--                                    |    | multiplication in the field of the single element, at least good enough to fool Lean. *YOU the READER*
--                                    +----+ should start to see the beginnings of the monkey patch here. *YOU the KNOWER* already see it. The
--                                         | division _algorithm_ is very different from multiplication _facts_. _Algorithms_ take _time_ to evaluate.
end FACT

--| Now, let's ask a simple question.  Do we get the same result not matter what the cards are doing? As I have demonstrated throughout, the quarter
--| can completely disappear into a sea of Truth never to be found. Still, let's assume this is possible through the process of algebraic equivalence.

@[reducible]
structure EquivalenceProcess
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [DISTINGUISHABLE Box Pigeon]               [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (this_number: LOCAL Box Pigeon)
    (that_number: UNIVERSAL Box Pigeon this_number)
    [LOGICAL Box Pigeon this_number that_number]
    [HALTED Box Pigeon this_number that_number]
    [MEASURED Box Pigeon this_number that_number]
    [COMPILED Box Pigeon this_number that_number]
    [guano: A_TRUTH_ABOUT Box Pigeon this_number that_number]
  where
  you_the_knower : AtreyuProcess Box Pigeon this_number that_number
  your_conclusion : Closure

  do_you_believe_it? : Bullshit → Bullshit → Closure := fun hypothetical_result real_result =>
    .different (FACT.SAME (guano := guano)) hypothetical_result real_result
                                     (guano.obfusplained? guano.the_constant_is_at_least_true hypothetical_result real_result)


@[reducible]
class INFERRED
    (Box: Type i)
    (Pigeon: CarrierProcess Box)
    [DISTINGUISHABLE Box Pigeon]               [ADMISSIBLE Box Pigeon]                  [COUNTABLE Box Pigeon]             [ENCODED Box Pigeon]
    [RESIDUE Box Pigeon]                       [BINARY Box Pigeon]                      [REPEATABLE Box Pigeon]            [NUMERIC Box Pigeon]
    [REPRESENTABLE Box Pigeon]                 [PHYSICAL Box Pigeon]                    [COMPARABLE Box Pigeon]            [OBSERVED Box Pigeon]
    [PRESENT Box Pigeon]                       [MEASURABLE Box Pigeon]                  [GUNGAN Box Pigeon]                [SOURCE Box Pigeon]
    [EXECUTED Box Pigeon]                      [VALUE Box Pigeon]                       [MAGNITUDE Box Pigeon]             [SCALED Box Pigeon]
    [LOAD Box Pigeon]                          [OF Box Pigeon]                          [BULLSHIT Box Pigeon]              [PROPAGANDA Box Pigeon]
    [ACOLYTE Box Pigeon]                       [SCIENTIFIC Box Pigeon]                  [TRUTH Box Pigeon]                 [WITNESSED Box Pigeon]
    [REAL Box Pigeon]
    (same_number: LOCAL Box Pigeon)
    (different_number: UNIVERSAL Box Pigeon same_number)
    [LOGICAL Box Pigeon same_number different_number]
    [HALTED Box Pigeon same_number different_number]
    [MEASURED Box Pigeon same_number different_number]
    [COMPILED Box Pigeon same_number different_number]
    [A_TRUTH_ABOUT Box Pigeon same_number different_number]
  where
  same_difference : EquivalenceProcess Box Pigeon same_number different_number
  α : Closure

  inferred? : Closure → Closure → Prop := fun metaphysical_constant physical_constant => metaphysical_constant ≤ physical_constant

--| So, that's the flop in full. 3 closures: a hypothetical result, a real result, and *YOU the KNOWER's* conclusion. Where would you like to bet
--| *YOU the READER?*

--| Tune in next week for: The *BENT CARD!*

end Measurement
