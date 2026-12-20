/-
__Measurement: The Tragedy of John Henry__
__A Satire in Look Ahead Backus-Naur Form__

_This is a gentle reminder that things can only get so meta and still be consistent._

(c) 2026

"stat rosa pristina nomine, nomina nuda tenemus"

__EPISODE 12__: _Let Him Cook. . . . . . . Levin_

*OF COURSE, I put a theorem prover in a theorem prover _IN A THEOREM PROVER_ just to prove a point. *YOU the READER* don't need a complete third
_theorem prover_, just a finite one.
-/

--| Episode 8 closed the short way with a polynomial: write down a residual whose root is
--| the constant, seed it with the strip, turn the crank.  That is sufficiency, and it is
--| honest as far as it goes, but a formula will always be a formula somebody wrote.
--|
--| This is the practice run for the long way.  Here nobody writes the number down.  The
--| coin is what the elaborator actually spent, and the only move allowed is to read the
--| meter.  The device cannot read its own meter -- probe and tolerance are the same act --
--| so the reading lives out here, in a command, and hands its answer back in as an
--| ordinary def.  That is the one shape that works, and Calibration has been demonstrating
--| it since `register_noise_floor`.
--|
--| And there is one thing the meter may never do, which took me three tries to see.
import Measurement.Episode08
import Measurement.Episode11

open Lean Elab Command Term Meta

namespace Measurement
open «springer-verlag» published
--| The readings are not in the device.  They are reached for, once, here.


private def blank : TermElabM Nat := do
  let stx ← `(FACT.Truth.click)
  let (_, hb) ← withHeartbeats do
    let e ← elabTerm stx none; let _ ← Meta.whnf e; pure ()
  pure hb

private def sample (s : TSyntax `term) : TermElabM Nat := do
  let (_, hb) ← withHeartbeats do
    let e ← elabTerm s none; let _ ← Meta.whnf e; pure ()
  pure hb

private def jarAt (n : Nat) : TermElabM (TSyntax `term) := do
  let mut s ← `(Measurement.the_photon_worldline)
  for _ in [0:n] do
    s ← `(Measurement.Jar.bang Measurement.zero $s)
  pure s

--| ONE argument, RAW.  Blank and sample both kept, unsubtracted and unclipped.  `Nat`
--| subtraction truncates at zero, so doing the arithmetic here silently erases every
--| decrease -- and a decrease is precisely what this experiment exists to detect.  The old
--| `if h > b then h - b else 0` reported three leading zeros and threw away how far below
--| the blank they sat.  Store what was read; derive the differences later, in `Int`.
private def jarPair (n : Nat) : TermElabM (Nat × Nat) := do
  let b ← blank
  let h ← sample (← `(Measurement.Jar.le $(← jarAt n) Measurement.the_photon_worldline))
  pure (b, h)

--| BOTH WALKS, THEN PUBLISH.  Up and down inside ONE command, with nothing emitted in
--| between.  The previous version published two declarations before the descending pass
--| began, so the second walk ran in a larger environment and the two passes differed by
--| more than their order.  Now they differ by their order and by nothing else.
elab "monte_walk " up:ident upb:ident dn:ident dnb:ident : command => do
  let (ub, uh, db, dh) ← liftTermElabM do
    let mut ub : Array Nat := #[]
    let mut uh : Array Nat := #[]
    for n in [0:36] do
      let (b, h) ← jarPair n
      ub := ub.push b
      uh := uh.push h
    let mut db : Array Nat := #[]
    let mut dh : Array Nat := #[]
    for i in [0:36] do
      let (b, h) ← jarPair (35 - i)
      db := db.push b
      dh := dh.push h
    pure (ub, uh, db.reverse, dh.reverse)
  elabCommand (← `(def $up  : List Nat := $(Lean.quote uh.toList)))
  elabCommand (← `(def $upb : List Nat := $(Lean.quote ub.toList)))
  elabCommand (← `(def $dn  : List Nat := $(Lean.quote dh.toList)))
  elabCommand (← `(def $dnb : List Nat := $(Lean.quote db.toList)))

monte_walk theRawUp theBlankUp theRawDown theBlankDown

--| EVERYTHING DERIVED, IN `Int`, WHERE A DECREASE IS ALLOWED TO BE ONE.
def corrected (h b : List Nat) : List Int :=
  (h.zip b).map (fun p => (p.1 : Int) - (p.2 : Int))
def signedSteps (xs : List Int) : List Int :=
  (xs.zip xs.tail).map (fun p => p.2 - p.1)

def theSizesUp   : List Int := corrected theRawUp   theBlankUp
def theSizesDown : List Int := corrected theRawDown theBlankDown

--| THE COLUMN THE NESTING DOES NOT FORCE.  A deeper jar contains a shallower one, so a
--| rising total is forced by the construction and demonstrates nothing at all.  Whether
--| the INCREMENT rises is not forced, and that is the reading.
def theStepsUp   : List Int := signedSteps theSizesUp
def theStepsDown : List Int := signedSteps theSizesDown

--| THE EXPERIMENT -- and it is NOT the totals.  Two different profiles can share a total:
--| [100,200,300] and [110,180,310] both sum to six hundred and disagree at every argument.
--| This is the argument-by-rung disagreement between the two walks, and it is the apparatus.
def thePassGap : List Int :=
  (theSizesUp.zip theSizesDown).map (fun p => p.1 - p.2)


--| ============================================================================
--| THE SECOND LADDER.  The jar walk measured nesting depth on a type whose `le`
--| has a `¬ le` arm -- work on evidence.  This one measures a DERIVATIVE ORDER.
--| `Variation` has three constructors and Episode 4 never says why three.  Write
--| the residual as a quadratic, D(u) = Lu + B(u,u) - f with B bilinear:
--|
--|     D D(u)[h]   = Lh + B(h,u) + B(u,h)    one direction   -- .the_gateaux
--|     D²D(u)[h,k] = B(h,k) + B(k,h)         two directions  -- .the_frechet
--|     D³D         = 0                       nothing left    -- no fourth constructor
--|
--| The hierarchy terminates at three because the operator is quadratic.  That is a
--| claim about COST, so the meter is what adjudicates it.
--| ============================================================================

def theNewtonRung : Variation := .the_newton the_fact_is_true True

--| THE CONTROL.  No second derivative anywhere.  `Variation.newton` and
--| `Variation.krylov` are the SAME function on this ladder -- their `.the_gateaux`
--| arms agree (Episode08) -- so any cost difference between the two readings below
--| is the meter measuring a name, and there should not be one.
def gateauxAt : Nat → Variation
  | 0     => theNewtonRung
  | n + 1 => .the_gateaux the_fact_is_true True True (gateauxAt n)

--| THE EXPERIMENT.  One second derivative per argument, and the two arguments of the
--| bilinear map are made DIFFERENT on purpose: `before` continues the frechet
--| chain, `after` is the gateaux chain of the same depth.  `Variation.newton` takes
--| `before` and drops `after`; `Variation.krylov` takes both.  The gap between the
--| readings is the cost of the second slot of B -- the argument a Jacobian-vector
--| product never supplies and a matrix-free Krylov step does.
def frechetAt : Nat → Variation
  | 0     => theNewtonRung
  | n + 1 => .the_frechet the_fact_is_true True True True (frechetAt n) (gateauxAt n)

--| WHY THE LENGTHS ARE WRITTEN OUT.  `Variation.le` carries `termination_by`
--| (Episode04), so it is well-founded, compiles through `WellFounded.fix`, and does
--| NOT reduce under `whnf` -- sampling it would read the blank.  `newton` and
--| `krylov` are structural and do reduce, but `whnf` on a list stops at the head
--| cons.  So the forcing is Episode 13's: `decide` on a decidable Prop, which must
--| run its instance to a Bool.  `Nat.decEq` bails the moment one spine ends, so the
--| literal has to be the EXACT length or the walk is only partly forced.  Those
--| literals are the ladder's own arithmetic -- spine n+1, branch krylov
--| 1 + n(n+3)/2 -- bookkeeping, not the measurement.  The measurement is heartbeats.
elab "variation_walk " a:ident ab:ident b:ident bb:ident c:ident cb:ident d:ident db:ident
    : command => do
  let (sn, snb, sk, skb, bn, bnb, bk, bkb) ← liftTermElabM do
    let mut sn : Array Nat := #[]; let mut snb : Array Nat := #[]
    let mut sk : Array Nat := #[]; let mut skb : Array Nat := #[]
    let mut bn : Array Nat := #[]; let mut bnb : Array Nat := #[]
    let mut bk : Array Nat := #[]; let mut bkb : Array Nat := #[]
    for n in [0:12] do
      let spine := n + 1
      let branch := 1 + n * (n + 3) / 2
      let b0 ← blank
      let h0 ← sample (← `(decide ((Measurement.Variation.newton
                    (Measurement.gateauxAt $(Lean.quote n))).length = $(Lean.quote spine))))
      snb := snb.push b0; sn := sn.push h0
      let b1 ← blank
      let h1 ← sample (← `(decide ((Measurement.Variation.krylov
                    (Measurement.gateauxAt $(Lean.quote n))).length = $(Lean.quote spine))))
      skb := skb.push b1; sk := sk.push h1
      let b2 ← blank
      let h2 ← sample (← `(decide ((Measurement.Variation.newton
                    (Measurement.frechetAt $(Lean.quote n))).length = $(Lean.quote spine))))
      bnb := bnb.push b2; bn := bn.push h2
      let b3 ← blank
      let h3 ← sample (← `(decide ((Measurement.Variation.krylov
                    (Measurement.frechetAt $(Lean.quote n))).length = $(Lean.quote branch))))
      bkb := bkb.push b3; bk := bk.push h3
    pure (sn, snb, sk, skb, bn, bnb, bk, bkb)
  elabCommand (← `(def $a  : List Nat := $(Lean.quote sn.toList)))
  elabCommand (← `(def $ab : List Nat := $(Lean.quote snb.toList)))
  elabCommand (← `(def $b  : List Nat := $(Lean.quote sk.toList)))
  elabCommand (← `(def $bb : List Nat := $(Lean.quote skb.toList)))
  elabCommand (← `(def $c  : List Nat := $(Lean.quote bn.toList)))
  elabCommand (← `(def $cb : List Nat := $(Lean.quote bnb.toList)))
  elabCommand (← `(def $d  : List Nat := $(Lean.quote bk.toList)))
  elabCommand (← `(def $db : List Nat := $(Lean.quote bkb.toList)))

variation_walk theRawSpineN theBlankSpineN theRawSpineK theBlankSpineK
               theRawBranchN theBlankBranchN theRawBranchK theBlankBranchK

--| DERIVED IN `Int`, WHERE A DECREASE IS ALLOWED TO BE ONE.  `corrected` and
--| `signedSteps` are the jar walk's, unchanged.
def theSpineN  : List Int := corrected theRawSpineN  theBlankSpineN
def theSpineK  : List Int := corrected theRawSpineK  theBlankSpineK
def theBranchN : List Int := corrected theRawBranchN theBlankBranchN
def theBranchK : List Int := corrected theRawBranchK theBlankBranchK

--| THE CONTROL COLUMN.  Same ladder, same walk, two names.  If this is not flat the
--| instrument is reading the identifier and nothing below is worth anything.
def theNameGap : List Int :=
  (theSpineK.zip theSpineN).map (fun p => p.1 - p.2)

--| THE SECOND SLOT OF B, WHICH IS THE CONVECTIVE TERM.  argument by argument, what keeping `after` costs over dropping it.  The
--| second argument of B(u,u) is u·∇u -- the nonlinearity, the slot a Jacobian-vector product never supplies and a matrix-free
--| Krylov step does.  So this column is the cost of the nonlinearity, measured without the meter knowing what it is a
--| nonlinearity OF.  It cannot know: the electron only ever sees the variational form, one derivative and one second
--| derivative along its own worldline, and which field produced the action is upstream of the derivative and does not
--| survive it.  Variationally, QCD is all the same to the electron.
def theConvectiveGap : List Int :=
  (theBranchK.zip theBranchN).map (fun p => p.1 - p.2)

--| THE READING.  Not the totals -- a deeper ladder contains a shallower one, so a
--| rising total is forced by construction and demonstrates nothing.  The INCREMENT
--| is not forced.  If the operator is quadratic the second derivative is constant,
--| so the branch increment should SETTLE rather than climb, and no argument should show
--| a third order of cost arriving.
def theBranchSteps : List Int := signedSteps theBranchK
def theGapSteps    : List Int := signedSteps theConvectiveGap


--| Cook's theorem takes a machine and an input and hands back a FORMULA: satisfiable
--| exactly when the machine accepts.  The construction is a tableau -- time down the page,
--| tape across it -- and four groups of clauses saying that each cell holds one symbol,
--| that the first row is the input, that every row follows from the one above by a local
--| window, and that some row accepts.
--|
--| Every one of those objects is already in this device, and none of them was built for
--| this.  The tableau is Episode 11: thirty-six arguments, each `TYPESET Box Pigeon n Lifted`
--| requiring `[below: TYPESET Box Pigeon (n-1) _]`, carrying a `the_page : ThePreprint`.
--| Row n from row n-1, with a tape.  The window is the argument's own head match.  And the
--| conjunctive normal form is Episode 3's arithmetic, which has been sitting there since
--| the first act wearing the names of areas and lengths:
--|
--|     Sum.add     : FACT → Area → Area → Sum → Sum          two literals, disjoined
--|     Product.mul : FACT → Sum  → Sum  → Product → Product  two clauses, conjoined
--|
--| A Product of Sums is a CNF formula.  Nobody arranged that; multiplication distributing
--| over addition IS conjunction distributing over disjunction, and the device wrote down
--| the first because it was doing geometry.
--|
--| NOTE ON WHAT THIS FILE IMPORTS.  Episode 11 and nothing above it.  Episode 12 is the
--| meter -- it measures what elaboration spent -- and Cook is not a measurement.  The
--| reduction needs the tableau, the transition, and the formula.  It does not need to know
--| what any of them cost.  That question comes back later, and when it does it is the
--| SECOND half of Cook: not that the formula exists, but that it is polynomial.  Episode
--| 12 is the instrument for that, and it is deliberately not in scope here.

/-!
### THE LITERAL, AND WHY IT IS AN AREA

A literal is a variable or its negation, and the only thing a reduction ever does with one
is put it in a clause.  Episode 8 already carded the atom: `ast₁`, built from the origin
fact and the origin page.  A literal here is not a new kind of thing.  It is the smallest
thing the device agreed to hold, which is what a literal is supposed to be.
-/
--| MINTED HERE, NOT BORROWED.  Episode 8 already carries `zero`, `ast₁` and
--| `integration`, and the obvious move is to import Episode 8 and use them.  That would be
--| wrong, and the import graph says why: Episode 9 imports Episode SEVEN.  The long way
--| branches off before the short way exists and never rejoins it -- Episode 12 is the only
--| file that pulls both, and it pulls both because it is comparing them.
--|
--| So Cook takes nothing from the short way.  These four lines rebuild the atoms from the
--| origin fact, which is Episode 1, which everything has.  A reduction that quietly needed
--| the answer would not be a reduction.
def cookFACT : FACT := FACT.Truth
def cookPage : Number := .zero cookFACT
def aLiteral : Area := .dt cookFACT cookPage (.tree cookFACT)

--| THE CLAUSE.  `Sum.add` disjoins two areas onto an accumulator, and terminates in
--| `.zero`, which is the empty disjunction -- false, correctly, since an empty OR is.
def aClause : Sum := .add cookFACT aLiteral aLiteral (.zero True aLiteral)

/-!
### THE FOUR CONJUNCTS

Cook's formula is φ_cell ∧ φ_start ∧ φ_move ∧ φ_accept, and each conjunct is a group of
clauses, which is to say each is a `Product`.  The device gives three ways to be one:

    Product.origin : FACT → Product              the empty conjunction -- vacuously true
    Product.one    : Prop → Sum → Product        a single clause
    Product.mul    : FACT → Sum → Sum → Product → Product

and the four conjuncts want exactly those shapes, in that order of weight.
-/

--| EACH CELL HOLDS ONE SYMBOL.  Two clauses: at least one symbol, and not two.  That is
--| the only conjunct that needs both halves of a `mul`, and it is the one everybody
--| forgets when they write the proof out on a board.
def phi_cell : Product := .mul cookFACT aClause aClause (.one True aClause)

--| THE FIRST ROW IS THE INPUT.  One clause, because the input is given and there is
--| nothing to choose.  `TYPESET_origin` is this conjunct: argument one, `Number` unlifted,
--| the register just the carrier's own value.  Steel starts as a local receipt.
def phi_start : Product := .one True aClause

--| EVERY ROW FOLLOWS FROM THE ONE ABOVE.  This is the whole content of the reduction and
--| it is already an instance signature: `TYPESET_page_n` cannot be built without
--| `[below: TYPESET Box Pigeon (n-1) _]` in hand.  The window is the argument's head match --
--| three tape constructors, three arms, one pair of facts out:
--|
--|     | .introduction f _        => (f, Pigeon.symbol)
--|     | .methodology  c s _ _ _  => (c, s)
--|     | .results      c s _ _ _ _ _ => (c, s)
--|
--| Exactly one arm fires.  That is φ_cell holding for the tape head, proved by the match
--| being exhaustive rather than by a clause anybody wrote.
def phi_move : Product := .mul cookFACT aClause aClause (.one True aClause)

--| SOME ROW ACCEPTS.  Empty, and that is not a shortcut.  Acceptance in this device is not
--| a clause you add; it is whether the last argument can be built at all.  `pressCheck` reads
--| the head and returns `¬(c.truth ↔ s.truth)` -- exclusive or, the one gate that is not
--| monotone -- and the verdict is a reading, not a constraint.  So the conjunct is
--| `.origin`: nothing is asserted, and the acceptance condition lives in whether an
--| instance exists.  Which is the whole point of a reduction, and also its cost.
def phi_accept : Product := .origin cookFACT

/-!
### THE FORMULA

Four conjuncts, terminated by the null space.  `Basis.null_space` is the right ending and
not a convenience: the empty conjunction is true, the unconstrained directions are exactly
the ones no clause touches, and the satisfying assignments of a constraint system ARE its
null space.  The device named that constructor while doing linear algebra and it means the
same thing here.
-/
def phi : Basis :=
  .basis cookFACT phi_cell phi_start
    (.basis cookFACT phi_move phi_accept
      (.null_space cookFACT))

--| THE REDUCTION.  A `Polynomial` over the formula -- which is what a reduction is: the
--| formula, in the size of the input, to a power somebody has to bound.
def theReduction : Polynomial :=
  .factor cookFACT phi phi (.monomial True phi)

/-!
### WHAT IS EXHIBITED HERE, AND WHAT IS NOT

Exhibited: the encoding.  Four conjuncts, each a `Product` of `Sum`s of `Area`s, assembled
into one `Basis` and carried by a `Polynomial`.  Every constructor is Episode 3's and every
atom is Episode 8's.  Nothing was built for this file, which is the only reason it is short.

NOT exhibited, and it should be said plainly rather than left for a reader to notice: the
correspondence itself.  Cook's theorem is

    φ is satisfiable   ⟺   the machine accepts

and the device's version of the right-hand side is `∃ inst, TYPESET (CarrierProcess FACT) the_card_between 36 _`
-- an instance search, and that search does not close ON ITS OWN.  It fails STRUCTURALLY --
-- exhausted in a fifth of a second at twenty times the budget, not timed out -- because
-- Episode 10's reviewers take about thirty-eight EXPLICIT binders apiece and resolution
-- will not invent values for those.
--
-- It closes when one card is supplied by hand.  `REVIEWED` is a single field, so one
-- parametric instance covers all thirty-six arguments, and the ascent -- which was never the
-- obstruction -- then resolves to argument thirty-six in a third of a second.  That is done at
-- the end of this file, deliberately at the end, so that everything above it was built
-- without a base to stand on.
-/

/-!
### THE MISSING HALF: SATISFACTION

Everything above is syntax.  A formula without a satisfaction relation is a tree, and a
tree cannot be satisfiable, so the theorem cannot even be stated.  Here is the relation.

The quantifier order is the whole content, and it is the one thing that cannot be got
wrong quietly:

    ∀ C ∈ Φ, ∃ σ_C, σ_C ⊨ C        each clause satisfiable on its own -- useless
    ∃ σ, ∀ C ∈ Φ, σ ⊨ C            ONE assignment satisfies all of them -- Cook

`a` and `¬a` are separately satisfiable and jointly are not.  Cook is exactly the place
where the shared identities become enforceable: the state written by step t and the state
read by step t+1 must be the same variables, and no clause may quietly re-read a stack
entry with a different value.  So `holds` conjoins over one σ, and `satisfiable` binds that
σ outside everything.
-/

--| THE SIGN CONVENTION.  Four, and the list is complete for four slots with at most one
--| odd one out.  Before they are metrics they are the classification of a principal
--| symbol: two are DEFINITE -- elliptic, the constraint carried exactly, instantaneous,
--| incompressible -- and two are INDEFINITE -- hyperbolic, a finite signal speed,
--| compressible.  The definite pair differ by an overall flip; the indefinite pair are
--| the convention physicists have been arguing about since Minkowski.  And the
--| composition law below is the physics in one `decide`: the definite pair compose to
--| XOR, the indefinite pair to `b ∧ ¬b`, the empty theory.  A constraint can be met or
--| it can be penalized, and two penalties do not compose.
--|
--|     euclidean (++++)      negated (----)      west (+---)      east (-+++)
--|
--| The quaternion carries two of them at once: its basis elements square to (+---) --
--| 1²=+1, i²=j²=k²=-1 -- while its norm is (++++).  Same four slots, two readings.
inductive Signature
  | euclidean | negated | west | east
  deriving DecidableEq

def Signature.sign : Signature → Nat → Bool
  | .euclidean, _ => true
  | .negated,   _ => false
  | .west,      n => n % 4 == 0
  | .east,      n => n % 4 != 0

abbrev Assignment := Area → Bool

--| A SCHEDULE IS A SIGNATURE PER SLOT.  One convention for the whole formula cannot write
--| the step -- the table below shows all four failing -- because XOR needs a positive
--| clause AND a negative one.  So the convention is chosen per slot, and `uniform` recovers
--| the single-signature case for comparison.
abbrev Schedule := Nat → Signature
def uniform (g : Signature) : Schedule := fun _ => g

--| CLAUSE 0 EUCLIDEAN, CLAUSE 1 NEGATED, ALTERNATING.  A clause occupies two adjacent
--| slots, so `k / 2` is its index and `% 2` picks the convention.  OR then NAND.
def alternating : Schedule :=
  fun k => if (k / 2) % 2 == 0 then .euclidean else .negated

--| NEGATION WITHOUT A CONSTRUCTOR.  The literal's polarity is not in the term.  It is the
--| sign its SLOT carries under the chosen signature.  A magnitude has no complement; a
--| magnitude in a signed slot does.
def lit (σ : Assignment) (g : Schedule) (k : Nat) (a : Area) : Bool :=
  if (g k).sign k then σ a else !(σ a)

--| THE INDEX RUNS ACROSS THE WHOLE FORMULA, not per clause.  That is the difference
--| between a signature that decorates and one that constrains: reset it at every clause
--| and each clause gets slot 0, which under both Lorentzian conventions is the odd one out,
--| and every clause ends up with the same escape.  Thread it and different clauses get
--| different patterns -- which is how one formula can hold an all-positive clause and an
--| all-negative one, and stop being satisfiable by looking.
def Sum.holds (σ : Assignment) (g : Schedule) : Nat → Sum → Bool × Nat
  | k, .zero _ _       => (false, k)
  | k, .add _ a b rest =>
      let p := rest.holds σ g (k+2)
      (lit σ g k a || lit σ g (k+1) b || p.1, p.2)

def Product.holds (σ : Assignment) (g : Schedule) : Nat → Product → Bool × Nat
  | k, .origin _    => (true, k)
  | k, .one _ s     => s.holds σ g k
  | k, .mul _ s t r =>
      let x := s.holds σ g k
      let y := t.holds σ g x.2
      let z := r.holds σ g y.2
      (x.1 && y.1 && z.1, z.2)

def Basis.holds (σ : Assignment) (g : Schedule) : Nat → Basis → Bool × Nat
  | k, .null_space _  => (true, k)
  | k, .origin _ p    => p.holds σ g k
  | k, .basis _ p q r =>
      let x := p.holds σ g k
      let y := q.holds σ g x.2
      let z := r.holds σ g y.2
      (x.1 && y.1 && z.1, z.2)

--| ONE σ, OUTSIDE EVERYTHING -- and now one signature too.
def satisfiable (b : Basis) (g : Schedule) : Prop :=
  ∃ σ : Assignment, (b.holds σ g 0).1 = true

--| THE EXPERIMENT.  `phi` mentions exactly one distinct `Area`, so an assignment has two
--| meaningful choices and satisfiability over this formula is decidable by trying both.
--| If some signature makes both fail, the signature is not decoration.
def bothWays (b : Basis) (g : Schedule) : Bool :=
  (b.holds (fun _ => true)  g 0).1 || (b.holds (fun _ => false) g 0).1

/-!
### WHICH MEANS THIS ARITHMETIC ALONE IS NOT COOK

`satisfiable phi` holds, and `bothWays` says it holds under every signature.  Monotone SAT
is in P: no search, scan for the empty clause and answer `true`.

What is missing is one thing -- **negation** -- and the device has it, twice, both times
outside this arithmetic:

    Jar.le      | isFalse _, isFalse _ => ¬ le j1' j2'      the F/F arm
    pressCheck  truth := ¬(c.truth ↔ s.truth)               exclusive or

Both live where decisions are compared, not where areas accumulate, which is the honest
reading of why `Sum` has no sign: areas are magnitudes, and a magnitude has no complement.
It arrives below as the SIGN CONVENTION -- polarity carried by the slot rather than by a
constructor -- and once it does, the step constraint becomes writable.
-/

/-!
### THE WITNESS TRANSFORMATIONS

The existential in `satisfiable` is a promise, and a promise is where a reduction goes
wrong.  Both directions have to be exhibited:

    encodeTrace : accepting bounded trace  ⟶  satisfying assignment
    decodeTrace : satisfying assignment    ⟶  accepting bounded trace

The forward one is bookkeeping.  **The backward one is the whole argument**, because a
satisfying assignment must not be allowed to describe a history that never ran.  If decode
is a total function producing an actual trace whose readings agree with the assignment,
then no assignment can fabricate: whatever σ says, there is a trace that says it.

The trace is `ThePreprint` -- the page Episode 11's arguments carry.  Introduction, then
methodology, then methodology, one cell per step.  It is the only object in the long way
that is a bounded execution and can be written down without asking instance search to
rediscover it, which is why the reduction takes it and not the `TYPESET` chain.
-/

--| A FACT ALREADY DECIDES ITSELF.  That is what `decTruth` is for, and it is why the
--| device has no free variables of its own: every atom arrives with its assignment.
def FACT.bit (f : FACT) : Bool := @decide f.truth f.click

--| AND BACK.  A bit is a FACT you can hand a decision to.  `FACT.Truth` for one, and the
--| empty proposition -- refuted by the identity, since `¬False` IS `id` -- for zero.
def bitFACT : Bool → FACT
  | true  => FACT.Truth
  | false => { truth := False, click := .isFalse id }

--| THE LOCAL INVERSE.  Everything downstream rests on these two lines.
theorem bit_bitFACT : ∀ b : Bool, (bitFACT b).bit = b := by
  intro b; cases b <;> rfl

--| THE TRACE, READ.  Each cell surrenders the facts at its head, in order.  `introduction`
--| is the base step and gives one; the recursive cells give two, which is the before and
--| the after -- the same pair Episode 11's arguments pull out of the tape as `heads`.
def ThePreprint.bits : ThePreprint.{0} → List Bool
  | .introduction f _         => [f.bit]
  | .methodology c s _ _ rest => c.bit :: s.bit :: rest.bits
  | .results c s _ _ _ _ rest => c.bit :: s.bit :: rest.bits

--| DECODE.  Rebuild the execution from the bits, two at a time, bottoming out in the
--| introduction.  Total: every bit list yields a trace, so there is nothing for a
--| satisfying assignment to hide behind.
def decodeBits : List Bool → ThePreprint.{0}
  | []            => .introduction (bitFACT false) Unit
  | [b]           => .introduction (bitFACT b) Unit
  | b :: c :: rest => .methodology (bitFACT b) (bitFACT c) Unit Type (decodeBits rest)

--| A TRACE ALWAYS READS ODD.  `ThePreprint` has no empty constructor: the shortest tape
--| is `.introduction`, which carries one fact, and every recursive cell adds two.  So the
--| readings come in 2k+1 -- one for the row that has no predecessor, two per step after.
--|
--| That is not a quirk of the encoding.  It is φ_start: Cook's tableau has a first row
--| which is the input rather than a transition, and the parity of the trace is the device
--| saying so without being asked.  The roundtrip therefore holds exactly on odd lists, and
--| the attempt to state it for all lists was a claim the tape had already refuted.
theorem decode_bits :
    ∀ bs : List Bool, bs.length % 2 = 1 → (decodeBits bs).bits = bs := by
  intro bs
  induction bs using decodeBits.induct with
  | case1 => intro h; simp at h
  | case2 b => intro _; simp [decodeBits, ThePreprint.bits, bit_bitFACT]
  | case3 b c rest ih =>
      intro h
      have h' : rest.length % 2 = 1 := by simp [List.length] at h; omega
      simp [decodeBits, ThePreprint.bits, bit_bitFACT, ih h']

/-!
### WHAT THIS CLOSES AND WHAT IT DOES NOT

Closed: the backward direction is constructive.  `decodeBits` is total, `decode_bits` says
its reading agrees with what it was handed, and `bit_bitFACT` is the one-line inverse the
whole thing rests on.  No assignment can describe a fabricated history, because every
assignment names a trace that exists.

Not closed: the trace produced is not yet CONSTRAINED to be accepting.  Nothing here says
the decoded tape obeys the transition relation -- `decodeBits` will happily build a cell
sequence the machine would never have visited.  That is the step constraint, it belongs in
`phi_move`, and `phi_move` is currently a `Product` shaped like one and constraining
nothing.

So the honest state of the reduction is: the syntax is CNF, the semantics binds one σ
outside everything, negation arrives as the signature, the variables are addressable, and
both witness maps exist with the local inverse proved.  What is missing is the one thing
Cook is actually about -- that consecutive rows are related by the machine's own step.
-/

/-!
### THE MONTE RESULT IS ALREADY A FORMULA

Episode 8's Monte turn ends in `theProduct`, and a `Product` is a conjunction of clauses.
So the thing the short way COMPUTES and the thing Cook needs to SATISFY are the same
object, and the encode/decode pair should run on it rather than on a separate carrier.

That costs the disjointness I was pleased about two revisions ago.  Episode 13 imported
only the long way, and Cook took nothing from the side of the device that already knows the
number.  It now imports Episode 12, which pulls both -- because the Monte result lives on
the short way and decode lives on the meter, and the reduction genuinely needs both ends.

The trade is worth stating rather than quietly making: the reduction is no longer
independent of the answer.  What it gains is that the formula being satisfied is the
computation's own output instead of something built to look like one.
-/

--| THE FACTS A FORMULA CARRIES.  Not the areas -- those are the literals, and their
--| polarity is the signature's business.  These are the node decisions: what each
--| conjunction and each disjunction already settled on its own way down.
def Sum.bits : Sum → List Bool
  | .zero _ _       => []
  | .add f _ _ rest => f.bit :: rest.bits

def Product.bits : Product → List Bool
  | .origin f       => [f.bit]
  | .one _ s        => s.bits
  | .mul f _ _ rest => f.bit :: rest.bits

--| DECODE, ON THE MONTE'S OWN CARRIER.  One bit per node, ending in `.origin` -- and note
--| the parity is different from the tape's.  A `ThePreprint` cell carries a BEFORE and an
--| AFTER, so traces read 2k+1.  A `Product` node carries one assertion, so formulas read
--| any length.  Transition structures need two facts per cell; conjunctions need one.
def decodeProduct : List Bool → Product
  | []        => .origin (bitFACT false)
  | [b]       => .origin (bitFACT b)
  | b :: rest => .mul (bitFACT b) aClause aClause (decodeProduct rest)

theorem decode_product :
    ∀ bs : List Bool, bs ≠ [] → (decodeProduct bs).bits = bs := by
  intro bs
  induction bs using decodeProduct.induct with
  | case1 => intro h; exact absurd rfl h
  | case2 b => intro _; simp [decodeProduct, Product.bits, bit_bitFACT]
  | case3 b rest hne ih =>
      intro _
      simp [decodeProduct, Product.bits, bit_bitFACT, ih hne]

/-!
### THE STEP CONSTRAINT, AND WHAT IT COSTS

`phi_move` has been a `Product` shaped like a transition and constraining nothing.  The
transition the device actually computes is in Episode 11's argument: pull the heads off the
tape, and `pressCheck` reads

    truth := ¬(c.truth ↔ s.truth)

which is **exclusive or**.  So the step says the two facts in a cell must DIFFER, and a
trace is well-stepped when every cell does.
-/

--| THE RELATION, DIRECTLY.  `.introduction` is the base row and has no predecessor to
--| relate to, which is why it passes: φ_start is not a transition.
--| AN OBLIGATION, NOTED.  This step checks the two facts WITHIN a cell and never connects one cell's output to the next
--| cell's input: two successive T→F cells pass.  And it is exclusive-or, so it admits only the two disagreeing arms, while
--| the click table weights the agreeing arms positively.  The correspondence proved below is bidirectional and exact for
--| THIS relation; the relation the table counts -- consecutive cells, all four arms, weighted -- is not yet the one checked.
def ThePreprint.stepOK : ThePreprint.{0} → Bool
  | .introduction _ _         => true
  | .methodology c s _ _ rest => (c.bit != s.bit) && rest.stepOK
  | .results c s _ _ _ _ rest => (c.bit != s.bit) && rest.stepOK

--| TWO DISTINCT VARIABLES.  Everything above ran on one `Area`, which is why every formula
--| came out satisfiable by inspection.  These are distinct by constructor depth, and
--| `index` is the address the assignment reads them at.
def Area.index : Area → Nat
  | .tree _       => 0
  | .dt _ _ rest  => rest.index + 1

def varA : Area := .tree cookFACT
def varB : Area := .dt cookFACT cookPage (.tree cookFACT)

def assign (x y : Bool) : Assignment := fun a => if a.index == 0 then x else y

--| XOR IN CONJUNCTIVE NORMAL FORM.  Two clauses, and they need OPPOSITE polarity:
--|
--|     a ⊕ b   ≡   (a ∨ b) ∧ (¬a ∨ ¬b)
--|
--| one clause all positive, one all negative.  That is the whole reason the arithmetic
--| needed a sign, and the whole reason the step constraint could not be written before.
def xorClauses : Product :=
  .mul cookFACT
    (.add cookFACT varA varB (.zero True varA))
    (.add cookFACT varA varB (.zero True varA))
    (.origin cookFACT)

--| THE FULL TABLE OVER BOTH VARIABLES.  `bothWays` only tries the two CONSTANT
--| assignments, so a false there says the easy answers fail -- not that there is no
--| answer.  With two variables there are four, and this tries all of them.
def fourWays (b : Basis) (g : Schedule) : List Bool :=
  [ (b.holds (assign true  true ) g 0).1, (b.holds (assign true  false) g 0).1,
    (b.holds (assign false true ) g 0).1, (b.holds (assign false false) g 0).1 ]

def xorRow (g : Schedule) : List Bool :=
  [ (xorClauses.holds (assign true  true ) g 0).1,
    (xorClauses.holds (assign true  false) g 0).1,
    (xorClauses.holds (assign false true ) g 0).1,
    (xorClauses.holds (assign false false) g 0).1 ]

--| WHAT XOR'S ROW MUST BE: false on the agreeing assignments, true on the differing ones.
def xorTarget : List Bool := [false, true, true, false]

--| PHI, WIRED.  `phi_move` was a Product shaped like a step constraint and constraining
--| nothing.  This is the same formula with the real one in its place.
--| THE STEP ALONE.  `phi_cell` and `phi_start` are placeholders over ONE repeated literal,
--| and a per-slot schedule turns a repeated literal into `b ∧ ¬b`.  That contradiction is
--| an artefact of the placeholders, not a property of the reduction, so the step constraint
--| gets tested on its own until the other conjuncts carry real variables.
def phiStep : Basis :=
  .basis cookFACT xorClauses phi_accept (.null_space cookFACT)

def phiWired : Basis :=
  .basis cookFACT phi_cell phi_start
    (.basis cookFACT xorClauses phi_accept (.null_space cookFACT))

/-!
### AND NO SINGLE CONVENTION CAN WRITE IT

The slot signs are four-periodic and a clause occupies two adjacent slots, so a clause sees
the pair (s(2k), s(2k+1)):

    west  (+---)    (+,-)  (-,-)  (+,-)  (-,-)  ...
    east  (-+++)    (-,+)  (+,+)  (-,+)  (+,+)  ...

**West can write `(¬a ∨ ¬b)` and can never write `(a ∨ b)`** -- its plus signs sit four
apart and are never adjacent.  **East can write `(a ∨ b)` and can never write
`(¬a ∨ ¬b)`**, for the mirror reason.  Euclidean has no negative clause at all; negated has
no positive one.

XOR needs one of each, so the step constraint is not expressible in any single signature.
That much the table confirms.  Which PAIR supplies it was predicted wrongly here and the
machine corrected it:

    euclidean (++++)   [T,T,T,F]   =  a ∨ b        OR
    negated   (----)   [F,T,T,T]   =  ¬a ∨ ¬b      NAND
    west      (+---)   [F,T,F,T]   =  ¬b
    east      (-+++)   [T,F,T,F]   =  b

**OR ∧ NAND is XOR**, so the DEFINITE conventions compose.  The Lorentzian pair does not:
west ∧ east is `b ∧ ¬b`, which is the empty theory.

That is the right way round on reflection.  (++++) and (----) are the same metric up to an
overall sign, so using both is coherent and their conjunction is the DIFFERENCE between
them -- which is what exclusive or is.  (+---) and (-+++) are genuinely opposed, and
combining them yields nothing at all.  Which is why the convention has to be chosen rather
than straddled: the argument is not about taste, and a theory written in both is empty.

The table below is the check, not the claim.  If any row matches `xorTarget`, this
paragraph is wrong.
-/

/-!
### THE MACHINE WAS THE BINDER LIST

Read one reviewer's signature as an instruction word and it stops being a telescope:

    [COMPARABLE][SOURCE][REAL]        can compare, has input, is real
    [LOAD][OF][BULLSHIT]              opcode, addressing mode, operand
    [LOGICAL][HALTED][MEASURED]       sound, halted, measured -- the flag register

    (naotrino: LOCAL Box Pigeon)              the instruction pointer
    (_: UNIVERSAL Box Pigeon naotrino)        the instruction, fetched AT the pointer
    (_: CarrierProcess Box)                   the data
    [above: REVIEWED Box Pigeon (n+1)]        the continuation

That is a configuration in Cook's sense -- current instruction, store, continuation -- and
it explains why LOCAL and UNIVERSAL are the only EXPLICIT binders in the whole chain.  The
compiler will find your flags.  It will not find your instruction pointer.

And the two ladders run in opposite directions:

    Ep11   [below: TYPESET … 1 Number] : TYPESET … 2 (ULift Number)    builds UP
    Ep10   [above: REVIEWED … 7]       : REVIEWED … 6                  checks DOWN

TYPESET is encode: you cannot hold argument n without argument n-1, so building the chain is
running the machine forward.  REVIEWED is decode: you cannot hold argument n without argument n+1,
so the reviewer descends from the claim toward its evidence.  A correspondence theorem is
what happens where they meet.

Which means `phi_move` never needed constructing.  The instance signature ALREADY enforces
the transition -- that is what `[below: _]` is.  All that is left is to say in conjunctive
normal form what the elaborator is already refusing to build without.
-/

/-!
### PHI_CELL AND PHI_START ARE JFNK'S FIRST TWO INGREDIENTS

    φ_start   the first row is the input      x₀, the initial guess
    φ_cell    each cell holds one symbol      ε, the minimum step
    φ_move    row n+1 follows from row n      J·v, the step  -- proved below
    φ_accept  some row accepts                the convergence test -- empty, correctly

The placeholders failed for one reason: they repeated a single literal, and a per-slot
schedule turns a repeated literal into `b ∧ ¬b`.  A resolution constraint has to give each
cell its OWN variable -- which is what "each cell holds one symbol" says, and what I wasn't
doing.  The count of cells is the resolution, and the resolution is ε.
-/

--| VARIABLES BY INDEX.  `Area.index (varAt n) = n` by construction: nesting `.dt` is the
--| address, and `.tree` is zero.
def varAt : Nat → Area
  | 0     => .tree cookFACT
  | n + 1 => .dt cookFACT cookPage (varAt n)

def cellClause (k : Nat) : Sum :=
  .add cookFACT (varAt (2 * k)) (varAt (2 * k + 1)) (.zero True (varAt (2 * k)))

--| ε, AS A COUNT OF CELLS.  Each clause gets its own pair, so nothing contradicts by
--| accident and the only contradictions left are the ones the step puts there.
def phi_cellN : Nat → Product
  | 0       => .origin cookFACT
  | 1       => .one True (cellClause 0)
  | n + 2   => .mul cookFACT (cellClause (n + 1)) (cellClause n) (phi_cellN n)

--| x₀, AS ONE UNIT CLAUSE.  The seed asserts one thing and leaves everything else open,
--| which is what an initial guess is entitled to do.
def phi_startN : Product :=
  .one True (.add cookFACT (varAt 0) (varAt 0) (.zero True (varAt 0)))

--| THE FORMULA, WITH ALL FOUR CONJUNCTS REAL.  `the_orbital_data_points` is the Monte's own fold
--| count -- four, the slip -- so the resolution is the device's, not one I picked.
def phiJFNK : Basis :=
  .basis cookFACT (phi_cellN the_orbital_data_points) phi_startN
    (.basis cookFACT xorClauses phi_accept (.null_space cookFACT))

--| SEARCH.  Not `bothWays` and not `fourWays` -- with several variables the constant and
--| the two-variable tables both lie by omission.  This tries every assignment.
def assignFrom (bits : List Bool) : Assignment := fun a => bits.getD a.index false

def allAssignments : Nat → List (List Bool)
  | 0     => [[]]
  | n + 1 => (allAssignments n).flatMap (fun bs => [true :: bs, false :: bs])

--| THE WITNESS ITSELF.  `satSearch` answers whether; this answers WHICH.  A reduction that
--| can only report a Bool has not exhibited anything -- the assignment is the object.
def satWitness (b : Basis) (g : Schedule) (nvars : Nat) : Option (List Bool) :=
  (allAssignments nvars).find? (fun bs => (b.holds (assignFrom bs) g 0).1)

def satSearch (b : Basis) (g : Schedule) (nvars : Nat) : Bool :=
  (allAssignments nvars).any (fun bs => (b.holds (assignFrom bs) g 0).1)

--| THE REPRESENTATION, argument BY argument.  Episode 9 writes its ladder once and lets each step take only the arguments it reads.
--| Here the ladder is handed itself: the first argument crosses from Episode 8's Prop device onto a card with FACT in the box,
--| the two ways are laid over that card, and after that every argument is handed the arguments below it, so the ladder is indexed
--| by its own outputs, not Episode 8's.  What is not handed over is the universe.  The first ten arguments need no pin; from
--| COMPARABLE up each argument is pinned by hand, and from PRESENT up two seats are forced, the quantum lifted into the upness
--| and carried.  INFERRED is a side branch: the spin at the top reads the thirty-six arguments, not the inference.
namespace the_representation
open assembly_instructions

--| THE QUARTIC, FROM THE READER.  The coefficient tape, every cell a successor, folded onto Episode 8's other zero.  The spin
--| at the top turns once per successor, so it turns bent_card times past the freshman reading.  Read back, it is the tape
--| with the zero on the end: one cell longer than the card.  The fencepost again.
def the_quartic : Number := readers_experience.the_coefficient_tape.foldr Number.one another_zero
theorem the_quartic_reads_back_the_tape : the_quartic.peano = readers_experience.the_coefficient_tape ++ [zero] := rfl
theorem the_quartic_is_one_past_the_card : the_quartic.peano.length = readers_experience.bent_card + 1 := rfl

--| THE FIRST CARD.  Episode 8's truth carrier, dealt again with FACT in the box instead of Prop: the same symbol, the same
--| zero under it.  The device is Lean's; the card is the ledger's.
def the_first_card : CarrierProcess FACT := { symbol := FACT.Truth, quarter := .zero FACT.Truth }

--| argument 1, DISTINGUISHABLE: no pin.
noncomputable def argument01 :=
  STEP1_NAME_THE_LEDGER_AND_MARK_IT_WITH_THE_SYMBOL_OF_THE_NOWTRINO Prop elaborated_by_lean the_first_card FACT.Truth

--| THE CARD BETWEEN.  A third card, the same face again, one more index: its carrier is the carrier of the FACT card.  Marked
--| with Episode 8's Prop nowtrino field for field, it deals argument 1 by `rfl` and bills nothing.  The selection is held as an
--| index, not quotiented: Carrier Box, Carrier FACT, and the tape between them, Carrier (Carrier FACT).
def the_card_between : CarrierProcess (CarrierProcess FACT) := { symbol := FACT.Truth, quarter := .zero FACT.Truth }
instance the_mark_between : DISTINGUISHABLE (CarrierProcess FACT) the_card_between :=
  { fact := a_distinct_truth.fact, symbol := a_distinct_truth.symbol, different? := a_distinct_truth.different?, not_the_same := a_distinct_truth.not_the_same }
noncomputable def the_crossing_between :=
  STEP1_NAME_THE_LEDGER_AND_MARK_IT_WITH_THE_SYMBOL_OF_THE_NOWTRINO (CarrierProcess FACT) the_card_between the_first_card FACT.Truth
theorem the_tape_between_deals_rung01 : the_crossing_between = argument01 := rfl
--#print axioms the_tape_between_deals_rung01

--| THE CLICK BETWEEN.  The outer cards read a fact by what it means, and there the three truths stay three: (T=F)=(F=T),
--| T, and (T=T)=(F=F) are not one by `rfl`.  The card between reads an account, and an account records only whether a fact
--| clicked.  Read that way the three click alike by `rfl`, and the chain (T=F)=(F=T) => T => (T=T)=(F=F) closes in one
--| class.  The step costs `Quot.sound`, a value identity; the `propext` on the chain is the minting of the two facts in
--| Episode 8, carried in, not spent here.
def the_click (f : FACT) : Bool := @decide f.truth f.click
def same_click (a b : FACT) : Prop := the_click a = the_click b
theorem same_click_is_same_account (a b : FACT) (h : the_click a = the_click b) :
    Quot.mk same_click a = Quot.mk same_click b := Quot.sound h
theorem reductio_clicks_true : Quot.mk same_click reductio_ad_absurdum = Quot.mk same_click FACT.Truth :=
  Quot.sound rfl
theorem true_clicks_inside_joke : Quot.mk same_click FACT.Truth = Quot.mk same_click the_inside_joke :=
  Quot.sound rfl
theorem the_chain_closes : Quot.mk same_click reductio_ad_absurdum = Quot.mk same_click the_inside_joke :=
  reductio_clicks_true.trans true_clicks_inside_joke
def THE_ACCOUNT_CLICKS : FACT :=
  { truth := Quot.mk same_click reductio_ad_absurdum = Quot.mk same_click the_inside_joke
    click := Decidable.isTrue the_chain_closes }
def the_closure_between : Closure := .same THE_ACCOUNT_CLICKS (.zero THE_ACCOUNT_CLICKS)
--#print axioms same_click_is_same_account
--#print axioms the_chain_closes
--#print axioms the_closure_between

--| SAME DIFFERENCE.  The outer cards compare two truths by what they are; the card between compares two facts by how they
--| click.  Laid out as tables, the two agree cell for cell, and turning either over changes nothing.  All a table carries is
--| its orientation: which diagonal clicks.  T=T and F=F click; T=F and F=T do not, and T=F is F=T.  The fact is proved by its
--| own click, and bills nothing.
def dealt (b : Bool) : FACT := { truth := b = true, click := inferInstance }
def outer_table (a b : Bool) : Bool := a == b
def middle_table (a b : Bool) : Bool := the_click (dealt a) == the_click (dealt b)
def SAME_DIFFERENCE : FACT :=
  { truth := ∀ a b : Bool, outer_table a b = middle_table a b ∧ outer_table a b = outer_table b a
    click := inferInstance }
theorem same_difference_clicks : SAME_DIFFERENCE.truth := @of_decide_eq_true _ SAME_DIFFERENCE.click rfl
theorem the_click_diagonal :
    middle_table true true = true ∧ middle_table false false = true ∧
    middle_table true false = false ∧ middle_table false true = false ∧
    middle_table true false = middle_table false true := by decide
--#print axioms same_difference_clicks

--| THE CROSSING.  argument 1 took its mark from Episode 8's Prop nowtrino and put it on the FACT card.  From here the device
--| infers every argument over FACT from that one mark, as Episode 8 inferred them over Prop: the mark, an inhabitant for its
--| symbol, a model, and the two ways.  Inferring a FACT is a proof.
attribute [local instance high] argument01
instance : Inhabited (DISTINGUISHABLE.symbol the_first_card) := instInhabitedProp
noncomputable instance A_NOWTRINO_MODEL_OF_FACT : REAL FACT the_first_card := A_CAUSAL_THEORY FACT the_first_card
noncomputable def this_way_in_FACT : LOCAL FACT the_first_card := A_SMOOTH_MODEL FACT the_first_card
noncomputable def that_way_in_FACT : UNIVERSAL FACT the_first_card this_way_in_FACT :=
  IS_IT_CONNECTED_BY_A_YARN? FACT the_first_card (nowtrino_model := this_way_in_FACT)

--| argument 2, ADMISSIBLE: no pin.
noncomputable def argument02 :=
  STEP2_DISCOVER_SOMETHING_DIFFERENT FACT the_first_card the_first_card FACT.Truth argument01

--| argument 3, COUNTABLE: no pin.
noncomputable def argument03 :=
  STEP3_COUNT_THE_NUMBER_OF_THE_PHENOMENA FACT the_first_card the_first_card FACT.Truth argument01 argument02

--| argument 4, ENCODED: no pin.
noncomputable def argument04 :=
  STEP4_COMPUTE_THE_RATE_OF_PARTICLES FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03

--| argument 5, RESIDUE: no pin.
noncomputable def argument05 :=
  STEP5_NAME_THE_RESIDUE_TO_COMPUTE_VALUE FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04

--| argument 6, BINARY: no pin.
noncomputable def argument06 :=
  STEP6_MAKE_ANOTHER_COUNTER_OF_CLICKS_NOW FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05

--| argument 7, REPEATABLE: no pin.
noncomputable def argument07 :=
  STEP7_AND_SO_WE_CANT_COUNT_HOW_OFTEN_THE_METAPHOR_GOES_AROUND_JUST_LIKE_PITS_AND_LANDS_ON_A_CD FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06

--| argument 8, NUMERIC: no pin.
noncomputable def argument08 :=
  STEP8_INTERPRET_THE_NEXT_3_SYMBOLS FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07

--| argument 9, REPRESENTABLE: no pin.
noncomputable def argument09 :=
  STEP9_NAME_THE_VARIABLES_CAREFULLY_TO_TELL_A_STORY FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08

--| argument 10, PHYSICAL: no pin.
noncomputable def argument10 :=
  STEP10_A_HALTING_COMPUTATION_IS_GIVEN_AS_INPUT_TO_A_NON_HALTING_FUNCTION FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09

--| THE UPNESS, READ OFF.  From COMPARABLE up the arguments used to be pinned by hand from a census.  The census is not a
--| choice: every forced seat is the universe PRESENT keeps its quantum in -- "where I like to keep my upness" -- lifted
--| once in STEP13, one universe above the box, and carried by every argument that holds a PRESENT.  So the seats are read off
--| the step's own signature, the upness seats get 1, the rest 0, and the argument is dealt.  The pins are inferred from the
--| description, not supplied to it.
partial def presents_in (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.isAppOf ``PRESENT then acc.push e else acc
  match e with
  | .app f a => presents_in a (presents_in f acc)
  | .forallE _ t b _ => presents_in b (presents_in t acc)
  | .lam _ t b _ => presents_in b (presents_in t acc)
  | .mdata _ b => presents_in b acc
  | _ => acc

/-- A step's universe seats, and which of them hold PRESENT's upness: the universe its quantum lives in. -/
def upness_seats (n : Name) : MetaM (Nat × List Nat) := do
  let ci ← getConstInfo n
  let qf ← getConstInfo ``PRESENT.quantum
  let qsort ← forallTelescope qf.type fun _ b => pure b
  let some up := (match qsort with | .sort (.succ (.param p)) => some p | _ => none)
    | throwError "PRESENT.quantum does not live one universe up"
  let some k := qf.levelParams.idxOf? up | throwError "no upness"
  let seats := (presents_in ci.type #[]).toList.filterMap fun e => match e.getAppFn with
    | .const _ ls => match ls[k]? with | some (.param p) => ci.levelParams.idxOf? p | _ => none
    | _ => none
  return (ci.levelParams.length, seats.eraseDups)

syntax "monkey_patch " ident " := " ident (ppSpace colGt (Lean.Parser.Term.namedArgument <|> term:max))* : command
elab_rules : command
  | `(monkey_patch $name:ident := $fn:ident $args*) => do
    let fnName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo fn
    let (count, seats) ← liftTermElabM <| upness_seats fnName
    let lvls : Array Syntax ← (List.range count).toArray.mapM fun k =>
      if seats.contains k then `(level| 1) else `(level| 0)
    let univ := mkNode ``Lean.Parser.Term.explicitUniv
      #[fn, mkAtom ".{", mkNullNode (mkSepArray lvls (mkAtom ",")), mkAtom "}"]
    let app : Term := ⟨mkNode ``Lean.Parser.Term.app #[univ, mkNullNode args]⟩
    elabCommand (← `(noncomputable def $name := $app))

--| argument 11, COMPARABLE: 5 seats, none forced.
monkey_patch argument11 := STEP11_CHECK_FOR_CONVERGENCE_IN_THE_TIMESERIES_MATCHES_THE_MEASUREMENT_HIGH_ORDER_TERMS
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10

--| argument 12, OBSERVED: 12 seats, none forced.
monkey_patch argument12 := STEP12_CHECK_TO_SEE_IF_THE_BORWEIN_PROCESS_HAS_UNCOVERED_A_PROPERTY_OF_ELECTRONS
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11

--| argument 13, PRESENT: 19 seats, forced at 2, 16.
monkey_patch argument13 := STEP13_RECORD_THE_OBSERVATION_AS_A_MODELED_AST_AS_OF_RIGHT_NOW
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12

--| argument 14, MEASURABLE: 23 seats, forced at 13, 20.
monkey_patch argument14 := STEP14_REALIZE_THAT_THIS_PROCESS_TAKES_THE_APPARANT_SAME_AMOUNT_OF_TIME_EACH_TIME
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13

--| argument 15, GUNGAN: 27 seats, forced at 15, 24.
monkey_patch argument15 := STEP15_SO_MODEL_THE_PROCESS_AS_SOMETHING_THAT_JUST_SPEWS_OUT_TRUE
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14

--| argument 16, SOURCE: 29 seats, forced at 15, 26.
monkey_patch argument16 := STEP16_VERIFY_THE_SOURCE_FILE_ONLY_EMITS_TRUE_STATEMENTS
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15

--| argument 17, EXECUTED: 39 seats, forced at 24, 36.
monkey_patch argument17 := STEP17_MAKE_SURE_THIS_COMPILES_AND_DEMONSTRATES_IT_IS_TRUE_IN_GUNGAN
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16

--| argument 18, VALUE: 47 seats, forced at 28, 44.
monkey_patch argument18 := STEP18_GIVEN_AN_INFERRED_DEFINITION_OF_THE_DEVICE_MAKE_THE_DEVICE
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17

--| argument 19, MAGNITUDE: 63 seats, forced at 41, 60.
monkey_patch argument19 := STEP19_GIVEN_THE_ABILITY_TO_COUNT_SOMETHING_LEAN_CAN_NOW_INFER_ADDITION
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18

--| argument 20, SCALED: 79 seats, forced at 50, 67.
monkey_patch argument20 := STEP20_DUPLICATE_THE_PROCESS_TO_DEMONSTRATE_AREA_OF_RECTANGLES_LIKE_EUCLID
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19

--| argument 21, LOAD: 95 seats, forced at 59, 67.
monkey_patch argument21 := STEP21_GIVEN_ADDITION_MULTIPLICATION_AND_NUMBERS_INFER_ALL_OF_MATH
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20

--| argument 22, OF: 111 seats, forced at 78, 79.
monkey_patch argument22 := STEP22_PAY_CLOSE_ATTENTION_TO_WEAK_SOLUTIONS_OF_DIFFERENTIAL_EQUATIONS_WHILE_DERIVING_MATH
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21

--| argument 23, BULLSHIT: 127 seats, forced at 94, 103.
monkey_patch argument23 := STEP23_GET_RID_OF_A_DERIVATIVE_SO_THAT_THE_SECOND_ORDER_MODEL_OF_THE_DEVICE_CAN_BE_WRITTEN_VARIATIONALLY
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22

--| argument 24, PROPAGANDA: 143 seats, forced at 110, 128.
monkey_patch argument24 := STEP24_RESTATE_THE_MODEL_AS_A_PRINCIPLE_OF_LEAST_ACTION
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23

--| argument 25, ACOLYTE: 159 seats, forced at 126, 153.
monkey_patch argument25 := STEP25_BUILD_LOCAL_GEOMETRIES_THAT_SATISFY_THE_TRIANGLE_INEQUALITY
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24

--| argument 26, SCIENTIFIC: 175 seats, forced at 5, 142.
monkey_patch argument26 := STEP26_WRITE_YOUR_PROOF_IN_THE_FORMAL_LANGUAGE_OF_GEOMETRY
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25

--| argument 27, TRUTH: 191 seats, forced at 14, 158.
monkey_patch argument27 := STEP27_REPRESENT_THE_TAYLOR_SERIES_OF_THE_DEVICE
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26

--| argument 28, WITNESSED: 207 seats, forced at 22, 174.
monkey_patch argument28 := STEP28_MAKE_SURE_YOUR_CURVES_ARE_SMOOTH_AS_A_DIFFERENTIALS_BOTTOM
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27

--| argument 29, REAL: 223 seats, forced at 31, 190.
monkey_patch argument29 := STEP29_SUGGEST_A_FALSIFIABLE_EXPERIMENT
    FACT the_first_card the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28

--| argument 30, LOCAL: 239 seats, forced at 40, 206.
monkey_patch argument30 := STEP30_PROVIDE_THE_EQUATIONS_THAT_WILL_PREDICT_THE_MEASUREMENT
    FACT the_first_card this_way_in_FACT the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 (principia := this_way_in_FACT)

--| argument 31, UNIVERSAL: 260 seats, forced at 227.
monkey_patch argument31 := STEP31_GET_ON_THE_NEWTON_EINSTEIN_TRAIN_OF_THOUGHT
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 (the_a_train := that_way_in_FACT)

--| argument 32, LOGICAL: 279 seats, forced at 65, 246.
monkey_patch argument32 := WHAT_HAPPEN_?
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31

--| argument 33, HALTED: 291 seats, forced at 69, 258.
monkey_patch argument33 := SOMEBODY_SET_US_UP_THE_DEVICE
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32

--| argument 34, MEASURED: 328 seats, forced at 92, 295.
monkey_patch argument34 := WE_GET_SIGNAL
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33

--| argument 35, COMPILED: 352 seats, forced at 106, 319.
monkey_patch argument35 := WHAT_!
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34

--| argument 36, A_TRUTH_ABOUT: 374 seats, forced at 115, 341.
monkey_patch argument36 := MAIN_SCREEN_TURN_ON
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35

--| argument 37, INFERRED: 401 seats, forced at 115, 368.
monkey_patch argument37 := ITS_YOU_!!
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument36 True True

--| argument 38, A_TRUTH_ABOUT: 388 seats, forced at 115, 355.
monkey_patch argument38 := HOW_ARE_YOU_GENTLEMEN_!!__ALL_YOUR_BASE_CASE_ARE_BELONG_TO_US
    FACT the_first_card this_way_in_FACT that_way_in_FACT the_first_card FACT.Truth argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument36 the_quartic

--| THE LADDER, RECOGNISED.  Read off argument 38 with the ordinary projections and search hands back Episode 7's instances,
--| which are not the arguments this ladder was built from: the kernel refuses the reading.  Declare the arguments to be the instances
--| and the projections land.  The device recognises its own outputs only after it is told they are its own.
attribute [local instance high] argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 argument36

--| THE PAGE THE READER IS ON.  The spin's page number is the quartic, which is the coefficient tape: Episode 9's last step
--| reads the same tape the number is read from, and it is one cell longer than the card.
theorem the_reader_is_on_the_quartic : argument38.you_the_reader.current_page_number = the_quartic := rfl
theorem the_page_is_one_past_the_card :
    argument38.you_the_reader.current_page_number.peano.length = readers_experience.bent_card + 1 := rfl

end the_representation

--| THE MONTE, AFTER THE FLOP.  Everything above is the assembly: the ladder, handed itself argument by argument, pinned seat by
--| seat.  What is left on the table is three cards, and they are the end of the script.
--|   MAIN SCREEN TURN ON .  The display: the value updated and put on the screen.
--|   IT'S YOU !!            The knower: the reader looks at the screen and recognises who is reading it.
--|   ALL YOUR BASE ...      The knower's counting function: the spin, one gawk per cell of the quartic, which never asks
--|                          the knower.
noncomputable def the_display                   := the_representation.argument36
noncomputable def the_knower                    := the_representation.argument37
noncomputable def the_knowers_counting_function := the_representation.argument38

/-!
### THE MONTE: BUILDING IT BY HAND

Instance search cannot reach `TYPESET (CarrierProcess FACT) the_card_between 1 Number`.  Not because the space
is large -- at twenty times the budget it fails in a fifth of a second, exhausted rather
than timed out -- but because Episode 10's reviewers take **explicit** binders, and search
will not invent a value for an explicit argument.  It unifies implicits and hunts
instance-implicits.  Explicits have to be handed over, and there are about thirteen hundred
of them down the descent from argument 36.

So the chain is unreachable.  And the OBJECT is a tape and two numbers:

    class REVIEWED … where rebuttal : ThePreprint
    class TYPESET  … where register_value : Lifted ; universe_id : Number ; the_page : ThePreprint

One field and three.  The quarter was never under any of the cards.
-/

--| THE MANUSCRIPT.  argument 36's base instance admits a tape unchanged -- "the submitted
--| manuscript is admitted unchanged, so every later response has a record to answer
--| against."  Here it is, built from bits, odd-length so the roundtrip holds.
def theManuscript : ThePreprint.{0} := decodeBits [true, false, true]

--| THE REVIEW, WITHOUT THE REVIEWERS.  Thirty-five arguments of custody, and the thing they
--| were carrying is one tape.
def reviewedByHand : REVIEWED (CarrierProcess FACT) the_representation.the_card_between 1 :=
  { rebuttal := theManuscript }

--| AND THE argument THE SEARCH COULD NOT FIND.
def typesetByHand : TYPESET (CarrierProcess FACT) the_representation.the_card_between 1 Number :=
  { register_value := cookPage
    universe_id    := cookPage
    the_page       := theManuscript }

namespace THEORY

--| ONE STEP.  Episode 5 calls `THEORY.raw_output` the HYPOTHESIS argument -- `.one`, not
--| `.zero`, not a fact -- and that is the right shelf for a correspondence.  This one
--| happens to be decidable, so it is a hypothesis that got paid off.
--|
--| The step relation is `c.bit != s.bit`, which is what `pressCheck` computes as
--| `¬(c.truth ↔ s.truth)`.  The formula is `phiStep` under the alternating schedule.  The
--| theorem is that they agree, and it is settled by trying all four assignments.
theorem step_correspondence (x y : Bool) :
    (phiStep.holds (assign x y) alternating 0).1 = (x != y) := by
  revert x y; decide

--| THE WHOLE TRACE, CELL BY CELL.  `.introduction` is the base row and has nothing to
--| relate to, so it passes -- φ_start is not a transition, and the tape said so earlier by
--| forcing the roundtrip onto odd lists.
def traceSat : ThePreprint.{0} → Bool
  | .introduction _ _         => true
  | .methodology c s _ _ rest => (phiStep.holds (assign c.bit s.bit) alternating 0).1
                                   && traceSat rest
  | .results c s _ _ _ _ rest => (phiStep.holds (assign c.bit s.bit) alternating 0).1
                                   && traceSat rest

--| AND THE CORRESPONDENCE.  A trace is well-stepped exactly when its own bits satisfy the
--| formula built from it.  Not "there exists an assignment" -- the trace SUPPLIES the
--| assignment, which is what makes the backward direction constructive and keeps
--| `Classical.choice` out of a theorem about executions.
theorem trace_correspondence (t : ThePreprint.{0}) : traceSat t = t.stepOK := by
  induction t with
  | introduction _ _ => rfl
  | methodology c s _ _ rest ih =>
      simp [traceSat, ThePreprint.stepOK, step_correspondence, ih]
  | results c s _ _ _ _ rest ih =>
      simp [traceSat, ThePreprint.stepOK, step_correspondence, ih]

end THEORY

/-!
### THE CONSTRUCTION, COMPLETED

The search for `TYPESET (CarrierProcess FACT) the_card_between 1 Number` fails -- and it fails STRUCTURALLY, in
a fifth of a second at twenty times the budget, exhausted rather than timed out.  Not for
want of clock.  Episode 10's reviewers take about thirty-eight EXPLICIT binders apiece, and
instance resolution unifies implicits and hunts instance-implicits.  It will not invent a
value for an explicit argument.  Thirty-five arguments of that is roughly thirteen hundred
arguments nobody is going to supply.

But `REVIEWED` is one field.  The whole custody chain is carrying a tape.

So hand it the tape.  One parametric instance covers all thirty-six arguments and routes around
the entire descent, and then the ascent -- which was never the obstruction -- resolves.
-/

--| THE GIMMICKED CARD.
instance reviewedAny (n : Nat) : REVIEWED (CarrierProcess FACT) the_representation.the_card_between n := { rebuttal := theManuscript }
instance typesetBase : TYPESET (CarrierProcess FACT) the_representation.the_card_between 1 Number := typesetByHand

--| THE ASCENT, RETRIEVED.  argument thirty-six, by search, in a third of a second -- the top of
--| a ladder that has never once resolved in this repository.  `inferInstance` does it now
--| because the thing it was missing was a place to stand, not time to look.
def theTop : TYPESET.{0,0,0} (CarrierProcess FACT) the_representation.the_card_between 36 (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (Number)))))))))))))))))))))))))))))))))))) := inferInstance

--| AND THE TAPE IT CARRIES.  This is the bounded execution: the manuscript admitted at argument
--| thirty-six, handed down through every reviewer, arriving as the page of the top argument.
def theTopTrace : ThePreprint.{0} := theTop.the_page

--| THE LADDER, READ ON Episode 8'S METER.  Ask for each argument of the typeset ladder by search, one through thirty-six, each
--| on a place to stand one universe lower, and read on the meter set in Episode 8 what each search costs, against the blank
--| drawn beside it.  Kept raw and kept blank; the differences are taken in Int, where a decrease may be one.  This is the
--| walk read as the ladder elaborates, argument over argument: a measurement on this machine, not a receipt.
elab "read_the_ladder " raw:ident blanks:ident : command => do
  let (hs, bs) ← liftTermElabM do
    let mut hs : Array Nat := #[]
    let mut bs : Array Nat := #[]
    for k in [1:37] do
      let mut ty ← `(Number)
      for _ in [1:k] do
        ty ← `(ULift $ty)
      let stx ← `((inferInstance : TYPESET.{0,0,0} (CarrierProcess FACT) the_representation.the_card_between $(Lean.quote k) $ty))
      let (h, b) ← the_ekg_reads stx
      hs := hs.push h
      bs := bs.push b
    pure (hs, bs)
  elabCommand (← `(def $raw : List Nat := $(Lean.quote hs.toList)))
  elabCommand (← `(def $blanks : List Nat := $(Lean.quote bs.toList)))

read_the_ladder theLadderRaw theLadderBlank
def theLadderSizes : List Int := corrected theLadderRaw theLadderBlank
def theLadderSteps : List Int := signedSteps theLadderSizes
--#eval theLadderSizes
--#eval theLadderSteps

--| THE REVIEW, WITH THE REVIEWERS.  The gimmicked card above hands every page the manuscript and asks nobody.  Here the
--| reviewers are asked.  Each of Episode 10's thirty-six pages is applied by hand on the first card, its checklist filled
--| from Episode 9's ladder, argument k in slot k; the ledger is the Truth; the two routes of page 32 are the nowtrino's path and
--| zero distance; the base page is handed the same manuscript.  The slots that search fills are filled by the device's own
--| models, the causal theory and this way and that way in FACT.  Two pages carry universe seats that no argument names;
--| they are pinned at zero, as Closure's are.  Then Episode 11 is asked for its top, by search, standing on the
--| reviewers.  No hand-typeset bottom: the first page is set from the first review.  The ascent and the descent meet.
namespace the_review_on_the_ledger
open the_representation
attribute [local instance high] argument01
noncomputable def page36 : REVIEWED FACT the_first_card 36 := REVIEWER_2_ASKS_WHERE_THE_RECORD_BEGINS FACT the_first_card theManuscript
noncomputable def page35 : REVIEWED FACT the_first_card 35 :=
  REVIEWER_2_ASKS_WHAT_THE_ANSWER_WAS_ANSWERING? FACT the_first_card FACT.Truth argument01 (argument := page36)
noncomputable def page34 : REVIEWED FACT the_first_card 34 :=
  REVIEWER_2_ASSERTS_COMPILING_IS_NOT_EVIDENCE_OF_THE_DESCRIPTION_OF_TWO_DIFFERENT_THINGS.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0} FACT the_first_card (flying_spaghetti_monster := A_NOWTRINO_MODEL_OF_FACT) (naotrino := this_way_in_FACT) (commuter_pass := that_way_in_FACT) argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 (argument := page35)
noncomputable def page33 : REVIEWED FACT the_first_card 33 :=
  REVIEWER_2_ASSERTS_THAT_BOTH_SIDES_ARE_IDENTICAL FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 FACT.Truth (argument := page34)
noncomputable def page32 : REVIEWED FACT the_first_card 32 :=
  REVIEWER_2_ASSERTS_THERE_IS_EVIDENCE_OF_DECEPTION FACT the_first_card the_nowtrino_path zero_distance (argument := page33)
noncomputable def page31 : REVIEWED FACT the_first_card 31 :=
  REVIEWER_2_ASSERTS_THE_COMPILER_CANNOT_TELL_THE_SYMBOLS_APART FACT the_first_card  (argument := page32)
noncomputable def page30 : REVIEWED FACT the_first_card 30 :=
  REVIEWER_2_ASSERTS_THE_COMPILER_MEANING_IS_THE_SAME FACT the_first_card  (argument := page31)
noncomputable def page29 : REVIEWED FACT the_first_card 29 :=
  REVIEWER_2_UNDERSTANDS_THEY_DESCRIBE_THE_SAME_DEVICE.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0} FACT the_first_card (flying_spaghetti_monster := A_NOWTRINO_MODEL_OF_FACT) argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 (argument := page30)
noncomputable def page28 : REVIEWED FACT the_first_card 28 :=
  REVIEWER_2_ASSERTS_THERE_ISNT_A_RELATIVISTIC_TRANSFORMATION_OF_VELOCITY_BASED_ON_DISTANCE_FROM_OBSERVER FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument28 (argument := page29)
noncomputable def page27 : REVIEWED FACT the_first_card 27 :=
  REVIEWER_2_DEMANDS_CONSISTENCY_WITH_EVIDENCE FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 FACT.Truth (argument := page28)
noncomputable def page26 : REVIEWED FACT the_first_card 26 :=
  REVIEWER_2_REQUIRES_A_CONSISTENT_LAW_THAT_EXPLAINS_WHAT_WE_SEE FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument26 (argument := page27)
noncomputable def page25 : REVIEWED FACT the_first_card 25 :=
  REVIEWER_2_REQUIRES_THE_LAW_SURVIVE_GEOMETRIC_INTERPRETATION FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 FACT.Truth (argument := page26)
noncomputable def page24 : REVIEWED FACT the_first_card 24 := REVIEWER_2_ASKS_WHAT_IS_THE_MEANING_OF_SYMBOLS_IN_ORDER? FACT the_first_card  (argument := page25)
noncomputable def page23 : REVIEWED FACT the_first_card 23 :=
  REVIEWER_2_SUSPECTS_INADEQUACY_IN_THE_NAMING_OF_OBJECTS FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 FACT.Truth (argument := page24)
noncomputable def page22 : REVIEWED FACT the_first_card 22 :=
  REVIEWER_2_ASKS_TO_DESCRIBE_THE_POLYNOMIAL_OF_THE_DEVICE_OF_THE_POLYNOMIAL FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 FACT.Truth (argument := page23)
noncomputable def page21 : REVIEWED FACT the_first_card 21 :=
  REVIEWER_2_WARNS_OF_EXTRAPOLATION_PITFALLS FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 FACT.Truth (argument := page22)
noncomputable def page20 : REVIEWED FACT the_first_card 20 :=
  REVIEWER_2_REQUIRES_SCALE_FOR_AREA_TO_RECONCILE_MULTIPLICATION FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 FACT.Truth (argument := page21)
noncomputable def page19 : REVIEWED FACT the_first_card 19 :=
  REVIEWER_2_ASKS_WHATS_THE_FOURTH_THING? FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 FACT.Truth (argument := page20)
noncomputable def page18 : REVIEWED FACT the_first_card 18 :=
  REVIEWER_2_POINTS_OUT_THE_OBVIOUS_FACTS FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument18 (argument := page19)
noncomputable def page17 : REVIEWED FACT the_first_card 17 :=
  REVIEWER_2_NOTICES_THE_FENCEPOSTS FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 FACT.Truth (argument := page18)
noncomputable def page16 : REVIEWED FACT the_first_card 16 :=
  REVIEWER_2_REFUSES_TO_ENTERTAIN_ABSURD_SOURCES_OF_NOISE FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 (argument := page17)
noncomputable def page15 : REVIEWED FACT the_first_card 15 :=
  REVIEWER_2_MAKES_THE_JOKE_PAY_ITS_EVIDENTIARY_BILL FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 FACT.Truth (argument := page16)
noncomputable def page14 : REVIEWED FACT the_first_card 14 :=
  REVIEWER_2_ASKS_IF_THE_CLOCK_IS_OBSERVABLE_OR_ASSERTED FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 FACT.Truth (argument := page15)
noncomputable def page13 : REVIEWED FACT the_first_card 13 :=
  REVIEWER_2_ASKS_WHERE_PRESENCE_ACCUMULATES FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 FACT.Truth (argument := page14)
noncomputable def page12 : REVIEWED FACT the_first_card 12 :=
  REVIEWER_2_ASKS_IF_OBSERVATION_HAS_A_RECORDED_DIMENSION FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 FACT.Truth (argument := page13)
noncomputable def page11 : REVIEWED FACT the_first_card 11 :=
  REVIEWER_2_ASKS_WHAT_MAKES_COMPARISON_MORE_THAN_PARALLEL_NAMING FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 FACT.Truth (argument := page12)
noncomputable def page10 : REVIEWED FACT the_first_card 10 :=
  REVIEWER_2_REQUIRES_THE_PHYSICAL_CLAIM_TO_SHOW_ITS_BASE_FACT FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument10 (argument := page11)
noncomputable def page09 : REVIEWED FACT the_first_card 9 :=
  REVIEWER_2_ASKS_IF_REPRESENTATION_HAS_A_CARRIER_OR_A_NOTATION FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 FACT.Truth (argument := page10)
noncomputable def page08 : REVIEWED FACT the_first_card 8 :=
  REVIEWER_2_ASKS_WHERE_THE_NUMBER_ACTUALLY_COUNTS FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument08 (argument := page09)
noncomputable def page07 : REVIEWED FACT the_first_card 7 :=
  REVIEWER_2_ASKS_IF_REPETITION_REPEATS_THE_EXPERIMENT_OR_THE_SENTENCE FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument07 FACT.Truth (argument := page08)
noncomputable def page06 : REVIEWED FACT the_first_card 6 :=
  REVIEWER_2_ASKS_WHERE_THE_MISSING_EXHIBIT_WENT FACT the_first_card argument01 argument02 argument03 argument04 argument05 argument06 argument06 (argument := page07)
noncomputable def page05 : REVIEWED FACT the_first_card 5 :=
  REVIEWER_2_ASKS_IF_RESIDUE_IS_A_RECORD_OR_A_LEFTOVER_STORY FACT the_first_card argument01 argument02 argument03 argument04 argument05 FACT.Truth (argument := page06)
noncomputable def page04 : REVIEWED FACT the_first_card 4 :=
  REVIEWER_2_ASKS_IF_ENCODING_KEEPS_A_READ_PATH_TO_THE_MARK FACT the_first_card argument01 argument02 argument03 argument04 FACT.Truth (argument := page05)
noncomputable def page03 : REVIEWED FACT the_first_card 3 :=
  REVIEWER_2_ASKS_IF_COUNTING_COUNTS_A_CARRIER_OR_NAMES_A_CLASS FACT the_first_card argument01 argument02 argument03 FACT.Truth (argument := page04)
noncomputable def page02 : REVIEWED FACT the_first_card 2 :=
  REVIEWER_2_ASKS_WHO_ADMITTED_THE_MARK FACT the_first_card argument01 argument02 FACT.Truth (argument := page03)
noncomputable def page01 : REVIEWED FACT the_first_card 1 :=
  REVIEWER_2_ASKS_IF_IT_ALL_RESTS_ON_A_MARK_OR_ON_CONFIDENCE FACT the_first_card argument01 (argument := page02)
attribute [local instance] page01 page02 page03 page04 page05 page06 page07 page08 page09 page10 page11 page12 page13 page14 page15
  page16 page17 page18 page19 page20 page21 page22 page23 page24 page25 page26 page27 page28 page29 page30 page31 page32 page33
  page34 page35 page36
--| THE ASCENT, ON THE REVIEWS.  The same thirty-six arguments as `theTop`, found by search, on the first card.
noncomputable def theTopOfTheLedger : TYPESET.{0,0,0} FACT the_first_card 36 (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (ULift (Number)))))))))))))))))))))))))))))))))))) := inferInstance
--| THE SEAT NOBODY SEES.  Pages 29 and 34 were pinned at zero above.  The pin was a frame chosen for something that has
--| none: the seats belong to the device's own models in the search slots, the causal theory on both pages and the naotrino
--| on 34, and no argument fixes their level.  Leave the seats free and ask whether the review can tell.  It cannot: at every
--| level the page is the pinned page, by `rfl`.  A naotrino click.  Haven't seen a naotrino yet.
noncomputable def page29_at.{a,b,c,d} : REVIEWED FACT the_first_card 29 :=
  REVIEWER_2_UNDERSTANDS_THEY_DESCRIBE_THE_SAME_DEVICE.{0,d,c,0,0,0,0,0,0,0,0,0,0,b,0,0,0,0,0,0,0,0,0,0,a,0,0,0,0,0,0,0,0,0,0,1,c,0,0,0,0,0,0,0,0,0,0,d,0,0,0,0,0,0,0,0,0,0,c,0,0,0,0,0,0,0,0,0,0,d,0,0,0,0,0,0,0,0,0,0,c,0,0,0,0,0,0,0,0,0,0,d,0,0,0,0,0,0,0,0,0,0,c,0,0,0,0,0,0,0,0,0,0,d,0,0,0,0,0,0,0,0,0,0} FACT the_first_card (flying_spaghetti_monster := A_NOWTRINO_MODEL_OF_FACT) argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 (argument := page30)
theorem page29_the_seat_is_invisible.{a,b,c,d} : page29_at.{a,b,c,d} = page29 := rfl
--#print axioms page29_the_seat_is_invisible
noncomputable def page34_at.{a,b,c,d,e,f,g,h,j,k,l} : REVIEWED FACT the_first_card 34 :=
  REVIEWER_2_ASSERTS_COMPILING_IS_NOT_EVIDENCE_OF_THE_DESCRIPTION_OF_TWO_DIFFERENT_THINGS.{0,l,k,0,0,0,0,0,0,0,0,0,0,g,0,0,0,0,0,0,0,0,0,0,f,0,0,0,0,0,0,0,0,0,0,l,0,0,0,0,0,0,0,0,0,0,k,0,0,0,0,0,0,0,0,0,0,l,0,0,0,0,0,0,0,0,0,0,k,0,0,0,0,0,0,0,0,0,0,l,0,0,0,0,0,0,0,0,0,0,k,0,0,0,0,0,0,0,0,0,0,l,0,0,0,0,0,0,0,0,0,0,k,k,0,0,0,0,0,0,0,0,0,0,l,0,0,0,0,0,0,0,0,0,0,k,0,0,0,0,0,0,0,0,0,0,l,0,0,0,0,0,0,0,0,0,0,k,0,0,0,0,0,0,0,0,0,0,l,0,0,0,0,k,l,k,0,l,0,j,h,l,k,l,k,l,k,l,k,k,0,e,l,k,l,k,l,k,l,l,k,0,0,d,c,l,k,l,k,l,k,k,l,k,0,0,b,l,k,l,k,l,l,k,l,k,0,0,0,a,0,0,k,0,0,0,0,1,0,0,0,0,0,l,0,0,0,0,0,0,0,0,0,0} FACT the_first_card (flying_spaghetti_monster := A_NOWTRINO_MODEL_OF_FACT) (naotrino := this_way_in_FACT) (commuter_pass := that_way_in_FACT) argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15 argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument30 argument31 argument32 argument33 argument34 argument35 (argument := page35)
theorem page34_the_seat_is_invisible.{a,b,c,d,e,f,g,h,j,k,l} : page34_at.{a,b,c,d,e,f,g,h,j,k,l} = page34 := rfl
--#print axioms page34_the_seat_is_invisible
--#print axioms page01
--#print axioms theTopOfTheLedger
end the_review_on_the_ledger

/-!
### THE CORRESPONDENCE, AND WHICH ∀ IT IS

Two claims live here and only one of them is provable.  Keeping them apart is the whole
point, so they get separate names.  And the reason the line falls where it does is not
logical form for its own sake; it is linear algebra, and the device has already done the
arithmetic.

**THE LINEARIZATION.**  Every representation the device owns is a `≤`: `Number.le`,
`Closure.le`, Episode 5's `TruthOrder`, the `the_rational_idea_of_relativity` below.  A total order is a
linear map from pairs onto one axis.  `the_box_has_one_point`, below, says that map has
no cokernel -- every pair lands on the one point -- so its KERNEL is everything that
ever told two pairs apart: the digits, the seven distinct Newton iterates, which of
137.011 and 42.435 you were holding.  The whole computation lives in the null space of
the representation.  That is why a function out of the quotient can say `TRUE = TRUE`
and nothing else.

**THE NULL SPACE IS FINITE, AND COUNTED.**  The elaborator's universe unification is the
other linearization in this repository, and it is literally linear: constraints u = v
and u = v + 1 over level variables.  Its null space is the seats the constraints never
reach.  The turn carries 245 seats: 25 fixed by argument and answer, 220 phantom, 45
distinct universes appearing nowhere in `Closure → Closure`.  The crank carries 242,
one of them pinned to level one at seat 199.  The fourth card carries 221.  Every one
of those numbers is the dimension of a null space, every one is finite, and the device
cannot fill a single seat of it: each was written down by hand from a census.  The
program lives in exactly that space -- what the linearization cannot see and the
computation cannot run without.

**COMPLEMENTARITY** -- that the two machines never disagree -- IS provable, and is proved:

    ∀ t,  traceSat t = t.stepOK

Universally quantified over traces, by induction, once.  It is a statement MODULO the
null space: two machines agree on the point.  `the_division_was_quot_sound` is its
readout-sized instance, one `Quot.sound` on one `≤`.

**UNIVERSALITY** -- that this ladder runs every program -- is Π₁:

    ∀ p,  U(⌜p⌝, x) ≃ p(x)

and it is a statement ABOUT the null space: that the contents nobody pinned are the
right contents for every input.  Nothing lifts out of the quotient, so nothing proves
it.  It is demonstrated by opening the box -- supply the 245 seats, evaluate the one
`/`, read 137 -- and refuted by one wrong digit, and it is never proved, because
"provable" here means "modulo the kernel" and the claim is a claim about the kernel.
That is the logical form of the claim rather than a weakness of the device.

And it is the half the argument needs: indistinguishability follows from the two never
disagreeing, not from either being universal.

**WHERE THE TWO READOUTS SPLIT.**  Episode 8's `/` opens the box: it picks a
representative, which is choosing a point in the null space, which is the same act as
supplying a phantom seat by hand.  Episode 13's `Quot.lift` refuses to, and gets the one
point.  Opening the box and pinning seats are one gesture, and the device makes it at
exactly the place where it stops computing and starts being told.  That place is the
boundary of computation this file runs into: an arbitrary linearization of
representation has a finite null space, and the number is in it.

ONE THING THIS SECTION USED TO GET WRONG.  It claimed `theTop` existing was the machine
accepting.  It is not.  The top argument is inhabited in the ACCEPTING and the REJECTING runs
alike -- seed the manuscript `[T,F,T]` and the trace is well-stepped; seed `[F,F,F,F,F]`
and it is not, and the ladder resolves either way.  Inhabitation is the tableau being
well-formed.  Acceptance is `stepOK`, a property OF the trace.  Both verdicts being
constructible from one apparatus is not a hole in the claim; it is the claim.
-/
--| THE PROVED ∀.  Every trace, not this one.
theorem cook_levin_the_description : ∀ t : ThePreprint.{0}, THEORY.traceSat t = t.stepOK :=
  THEORY.trace_correspondence

--| AND ITS INSTANCE ON THE LADDER'S OWN TAPE.  An instance of a theorem, named as one.
theorem cook_levin_on_the_mechanism : THEORY.traceSat theTopTrace = theTopTrace.stepOK :=
  cook_levin_the_description theTopTrace

def theSwapBits : List Bool := (theStepsUp.zip theStepsDown).map (fun p => decide (p.1 ≠ p.2))
def theSwappedTrace : ThePreprint.{0} := decodeBits theSwapBits
theorem cook_levin_on_the_meter : THEORY.traceSat theSwappedTrace = theSwappedTrace.stepOK :=
  cook_levin_the_description theSwappedTrace



open readers_experience

theorem the_box_has_one_point (x y : Quot the_rational_idea_of_relativity) : x = y := by
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b =>
      cases Nat.le_total (a.1 * b.2) (b.1 * a.2) with
      | inl h => exact Quot.sound (r := the_rational_idea_of_relativity) h
      | inr h => exact (Quot.sound (r := the_rational_idea_of_relativity) h).symm

def the_box_reads : Quot the_rational_idea_of_relativity → String :=
  Quot.lift (fun _ => "TRUE = TRUE") (fun _ _ _ => rfl)

def the_areal_velocity_in_the_box : Quot the_rational_idea_of_relativity := Quot.mk the_rational_idea_of_relativity the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano
theorem the_rate_is_the_reading : the_areal_velocity_in_the_box = the_reading_in_the_box :=
  the_box_has_one_point _ _
--#print axioms the_box_has_one_point

--| THE OTHER MACHINE.  Episode 1 shipped a tape nobody read: `ComputerProgram`, cells of Props and Types.  Nothing in a cell can
--| be evaluated -- a Prop has no runtime, a Type has no representation -- so the compiler erases every cell's contents and
--| keeps the spine.  That is the whole thesis as a data structure: contents gauge, lengths conserved.  Here it is used as a
--| second Turing machine.  A cell hooks a fact to the cell below it: the fact's truth, the truth below, and both lifted out of
--| Prop into Type, one universe up.  Crossover in the implicit, literally wired.  A tape laid down this way reads back one cell
--| per fact and nothing for the seed under the card.  Then the crank of Episode 8 -- already written over any tally -- is run
--| with every reading routed THROUGH this machine, and the same pair comes out, by `rfl`.  The number did not depend on which
--| machine read the tape.  Only on the lengths.
namespace ComputerProgram
def truth_below : ComputerProgram → Prop
  | .load p _ => p
  | .transform p _ _ _ _ => p
  | .boolean p _ _ _ _ _ _ => p
def hook (f : FACT) (below : ComputerProgram) : ComputerProgram :=
  .transform f.truth below.truth_below (PLift f.truth) (ULift.{1} (PLift below.truth_below)) below
def ofTape (tape : List FACT) : ComputerProgram := tape.foldr hook (.load True PUnit)
def read : ComputerProgram → List FACT
  | .load _ _ => []
  | .transform _ _ _ _ rest => FACT.Truth :: rest.read
  | .boolean _ _ _ _ _ _ rest => FACT.Truth :: rest.read
theorem read_ofTape (tape : List FACT) : (ofTape tape).read.length = tape.length := by
  induction tape with
  | nil => rfl
  | cons f rest ih => exact congrArg (· + 1) ih
end ComputerProgram

--| THE DEVICE, MAPPED ONTO THE OTHER MACHINE, AND CRANKED.
def the_other_count (tape : List FACT) : Nat := (ComputerProgram.ofTape tape).read.length
def the_other_pair : Nat × Nat := bent_card.perform_the_rite Nat the_other_count all_possible_variables
set_option maxRecDepth 100000 in -- the elaborator needs room to unfold both cranks side by side; the kernel needs nothing
theorem the_other_machine_agrees : the_other_pair = arrange_the_information_appropriately := rfl

--| THE NUMBER, FROM THE OTHER MACHINE.  One `Nat.div`, no certificate, no box.  The digits are laid down as a tape of characters
--| (`String.toList` would bill Classical.choice and Quot.sound; `Nat.toDigits` bills nothing) and the point is one more cell,
--| `the_express_route_station_count` from the inferred end.  The bill is propext for the coins and nothing else.
--| THE RAW NATURAL.  Before any digit is placed: the pair the crank left in the box, the scale, and the one integer the `≤`
--| infers from them.  This is everything propext alone computes.
def the_other_natural : Nat := the_other_pair.1 * all_possible_variables / the_other_pair.2
--#eval the_other_pair
--#eval all_possible_variables
--#eval the_other_natural
--#print axioms the_other_natural

--| THE DECOMPOSITION.  Episode 8's readout billed [propext, Quot.sound].  Here the bill is taken apart.  The logic is propext:
--| two coins, each a propositional equality, and nothing else in the device is an axiom.  The division is `Nat.div`, which
--| bills nothing: subtract while the order holds, count, stop when it flips -- a clever algorithm, not a postulate.  What
--| Quot.sound bought in Episode 8 was the RECEIPT for that division, `a_partitioning_of_quotients`: the inferred integer
--| and the ratio declared one point of the box.  Same natural, both ways, by `rfl`.  The axiom was never in the number; it was
--| in the certificate that the number is what the box says it is.
--#print axioms the_constant_factor_of_scaling_bullshit
--#print axioms Nat.div
--#print axioms a_partitioning_of_quotients
set_option maxRecDepth 100000 in
theorem the_same_natural_both_ways : the_other_natural = the_constant_factor_of_scaling_bullshit := rfl
--#print axioms the_same_natural_both_ways

--| THE POST AT ZERO.  Lean declares `n / 0 = 0`; a wheel would make it a point of its own; the fractions leave it out.  The
--| device never has to choose: every denominator it divides by is the length of a tape it wrote, and a written tape is one
--| fence section at least.  Here is the receipt, read off the crank once by the kernel and then carried by the receipts
--| already on the table, not run again.  The naturals the device stands on start at one.  The zero is the fencepost.
set_option maxRecDepth 100000 in
theorem the_post_at_zero_is_never_read : arrange_the_information_appropriately.2 ≠ 0 := by decide +kernel
theorem the_other_machine_never_reads_it : the_other_pair.2 ≠ 0 := by
  rw [the_other_machine_agrees]; exact the_post_at_zero_is_never_read
theorem the_walls_never_read_it :
    the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano.2 ≠ 0 := by decide +kernel
--#print axioms the_post_at_zero_is_never_read
--#print axioms the_other_machine_never_reads_it
--#print axioms the_walls_never_read_it

def what_would_you_call_this_number? : String :=
  let digits := Nat.toDigits the_free_variable_count the_other_natural
  String.ofList (digits.take (digits.length - the_express_route_station_count) ++ '.' :: digits.drop (digits.length - the_express_route_station_count))
#eval what_would_you_call_this_number?
#print axioms what_would_you_call_this_number?
--#print axioms the_other_machine_agrees

--| THE GAUGE.  Noether, in the device's words: the contents of the cells are the symmetry, the count of cells is the charge.
--| Here is the symmetry acted out.  Every cell of every tape is overwritten with the one coin, FACT.Truth -- a different
--| sentence in every slot, the same number of slots -- and the crank is run again.  Same pair, by `rfl`.  Nothing was
--| computed from what the cells said.
def relettered (tape : List FACT) : List FACT := tape.map fun _ => FACT.Truth
def the_relettered_count (tape : List FACT) : Nat := (relettered tape).length
def the_relettered_pair : Nat × Nat := bent_card.perform_the_rite Nat the_relettered_count all_possible_variables
set_option maxRecDepth 100000 in
theorem relettering_is_free : the_relettered_pair = arrange_the_information_appropriately := rfl
--#print axioms relettering_is_free

--| A REPRESENTATIVE IS A CHOICE, IN THE KERNEL.  The Quarter proves it on paper; here is the finite part.  Every reader of
--| the family is some function of a tape's length.  A tape with a false cell and its relettering differ cell by cell, and
--| no reader of the family can tell them apart.  So whatever names one of the two is not a reader of the family: it steps
--| outside.  That is the selection the representation of the number needs and no record makes.
theorem no_length_reader_sees_the_relettering {α : Sort u} (g : Nat → α) (tape : List FACT) :
    g (relettered tape).length = g tape.length := by
  simp only [relettered, List.length_map]
def the_tape_with_a_false_cell : List FACT := [bitFACT false]
theorem the_relettering_changes_the_cells :
    the_tape_with_a_false_cell.map FACT.bit ≠ (relettered the_tape_with_a_false_cell).map FACT.bit := by decide
theorem a_representative_is_a_choice :
    ∃ t u : List FACT, t.map FACT.bit ≠ u.map FACT.bit ∧
      ∀ g : Nat → Bool, ¬ (g t.length = true ∧ g u.length = false) :=
  ⟨the_tape_with_a_false_cell, relettered the_tape_with_a_false_cell, the_relettering_changes_the_cells,
    fun g ⟨ht, hu⟩ => by rw [no_length_reader_sees_the_relettering g, ht] at hu; exact Bool.noConfusion hu⟩
--#print axioms no_length_reader_sees_the_relettering
--#print axioms the_relettering_changes_the_cells
--#print axioms a_representative_is_a_choice

--| FOR ALL.  The particular re-lettering above was free.  The universal statement -- ANY way of counting that agrees with the
--| lengths gives the same pair -- costs exactly one thing: turning "agrees on every tape" into "is the same function," which
--| is `funext`, which is `Quot.sound`.  So here is the fork the device has been pointing at all along.  A symbol identity is
--| propext.  A value identity is Quot.sound.  The number is a symbol fact; "for all readers" is a value fact.  The bill says which.
theorem any_count_of_the_lengths (count : List FACT → Nat) (h : ∀ tape, count tape = tape.length) :
    bent_card.perform_the_rite Nat count all_possible_variables = arrange_the_information_appropriately := by
  have hc : count = List.length := funext h
  subst hc
  rfl
--#print axioms any_count_of_the_lengths

--| WHAT WAS NOT YET DERIVED.  The table below was written down, not forced; `the_click_table_is_derived` now reads it off
--| Episode 5's arms, by one rule transcribed from the source.  A symmetric table [[C, T], [T, C]] has two states,
--| positive weights and equal diagonals too, and determinant C² − T².  What excludes it is Episode 5's constructor: the
--| disagreeing arm is `.different lower_bound slip_bound`, two DISTINCT slots, a bracket and not a point, so the off-diagonal
--| product is lower times slip, T times C, and a symmetric table is the degenerate `.same` case.  That argument lives in the
--| vocabulary three episodes before the polynomial.  The table is now a definition from the arms, with its agreement a theorem
--| by `rfl`.  What stays open is the rule's reason: why storing `False` removes exactly the thirteen.  The rule is transcribed,
--| not derived.  That is the open obligation, and the only-if lives there.  Where to look is Episode 3: see THE ARMS ARE THE
--| TICK, below.
--| THE ZETA PROCESS.  Not a zeta function -- nothing here is evaluated at s.  A zeta PROCESS: the device is a two-symbol shift,
--| the two coins, and the click table is its transition matrix.  Agreeing arms on the diagonal, disagreeing arms off it:
--|
--|            T        F
--|       T [  C        T  ]        the off-diagonal product is C·T, the coupling times the clock,
--|       F [  C        C  ]        and the two readings that multiply to it are the two readings there are.
--|
--| A shift's Artin-Mazur zeta is exp(Σ Nₙ zⁿ/n), Nₙ the closed words of length n, and for a matrix it is 1/det(I − zM): the
--| denominator is 1 − tr(M)·z + det(M)·z², the poles are the reciprocals of the eigenvalues.  Read the trace and determinant
--| off the table and they are the crank's own coefficients: tr = funge·C = the_trace_of_truth_in_the_device, det = (C−T)·C = an_exact_polynomial_description·the_number_of_symbols_that_must_be_written_to_express_this.  So the
--| quadratic the crank solves IS the zeta denominator, in the unit of the thirteen, and the number it converges to is the
--| dominant eigenvalue: the growth rate of admissible words, the entropy of the two-coin shift, in cells, times R²/T.
--| Over 𝔽₁ the Frobenius is the identity -- Episode 7, thirty-six arguments, `rfl` -- so the spectrum cannot come from Frobenius.
--| It comes from the only non-identity map the device has: the click.
def the_click_table : (Nat × Nat) × (Nat × Nat) :=
  ((readers_experience.the_macguffin, the_dimensions_of_universe), (readers_experience.the_macguffin, readers_experience.the_macguffin))
def the_trace : Nat := the_click_table.1.1 + the_click_table.2.2
def the_determinant : Nat := the_click_table.1.1 * the_click_table.2.2 - the_click_table.1.2 * the_click_table.2.1
theorem the_trace_is_the_middle_coefficient : the_trace = the_trace_of_truth_in_the_device := rfl
theorem the_determinant_is_the_outer_coefficients : the_determinant = an_exact_polynomial_description * the_number_of_symbols_that_must_be_written_to_express_this := rfl
theorem the_discriminant_is_the_clock_times_the_coupling :
    the_trace * the_trace - the_basis.the_reading.length * the_basis.the_reading.length * the_determinant
      = the_basis.the_reading.length * the_basis.the_reading.length * readers_experience.the_macguffin * the_dimensions_of_universe := rfl

--| THE TABLE, READ OFF THE ARMS.  The obligation above asks why one disagreeing arm weighs the clock and the other the
--| coupling.  The coupling is not a second length: `the_macguffin` is the coefficient tape plus the coordinates, so every
--| entry is the coordinates, and the question is only which arms also carry the thirteen.  Episode 5's `gawk_at` answers
--| it arm by arm.  T=T and F=F store a comparison, and F=T stores `True`: each can click.  T=F stores `False`: it has
--| declared its answer before running out of pages, it has no coefficients left to run, and it moves through the
--| coordinates alone.  One rule, an arm carries the coefficient tape exactly when its stored fact can click, and the click
--| table is no longer written down.  The rule is transcribed from `gawk_at`, not computed from it: on the device's own
--| cards the mark always clicks, so the arms with a false mark are never reached by a run, only by reading the source.
--| Which disagreeing arm loses the tape is an orientation.  Choose F=T instead and the table is transposed: same trace, same
--| determinant, same reading.  Both tables are one symmetric table, C on the diagonal and √(C·T) off it, with one coin
--| rescaled by β = √(T/C); the orientation is which coin.  Normalized to transition probabilities they are that symmetric
--| chain, reversible, one half on each coin, so no normalized run can see the choice.  Only raw tape does: start on T and
--| one step writes C + T cells one way, 2·C the other.  That step crosses a disagreeing arm, which no run reaches.
--| The source makes the choice: T=F is the arm that answers before the end, so the orientation is the direction of reading.
--| THE ARMS ARE THE TICK.  Episode 3 names the two quanta: `Equivalation.zero_like`, which carries a FACT, and
--| `Equivalation.one_like`, which carries a Prop.  Measure one against the other and there are four ways, 0-0, 0-1, 1-0 and
--| 1-1: T=T, T=F, F=T and F=F.  The terms are identical in all four and only the meaning differs (below, compiled and executed
--| write one tape: `one_fact_compiled_and_executed`).  `DigitalProcess.tick` is the walk between the two quanta: from
--| `zero_like` it writes `.one_like False zero zero`, and from `one_like` it writes `.zero_like FACT.Truth zero`.  Those are the
--| two crossing arms as `gawk_at` stores them, `False` on T=F and `True` on F=T, written two episodes before `gawk_at` and
--| from this and that alone.  So the arm that loses the thirteen is the tick's step from zero to one: a Prop and two zeros,
--| and no FACT to click.  This is read side by side in the source.  It is not yet a theorem, and until it is the rule
--| stays transcribed.
def do_these_click? : Bool → Bool → Bool
  | true,  false => false    -- T=F: `gawk_at` stores `False`
  | _,     _     => true     -- T=T and F=F store a comparison; F=T stores `True`
--| Four times, five posts.
def the_fencepost_of (a b c d e : FACT) : List FACT := ([a] ++ [b]) ++ [c] ++ ([d] ++ [e])
def the_posts_in_the_fence : Nat := (the_fencepost_of FACT.Truth FACT.Truth FACT.Truth FACT.Truth FACT.Truth).length
theorem the_fence_has_five_posts : ∀ (a b c d e : FACT), (the_fencepost_of a b c d e).length = 5 := fun _ _ _ _ _ => rfl
theorem the_fence_is_the_frame : the_posts_in_the_fence = the_dimensions_of_universe := rfl
def the_arm_weight (a b : Bool) : Nat :=
  (if do_these_click? a b then readers_experience.bent_card else 0) + the_posts_in_the_fence
def the_derived_click_table : (Nat × Nat) × (Nat × Nat) :=
  ((the_arm_weight true true, the_arm_weight true false), (the_arm_weight false true, the_arm_weight false false))
theorem the_click_table_is_derived : the_derived_click_table = the_click_table := rfl
--#print axioms the_click_table_is_derived

--| THE PROCESS ITSELF.  Cayley-Hamilton makes the closed-word counts a recurrence, Nₙ₊₂ = tr·Nₙ₊₁ − det·Nₙ, seeded by N₀ = the
--| number of symbols (the funge) and N₁ = the trace.  Run it as the device runs everything: one turn per cell of a tape, the
--| contents ignored.  Both eigenvalues are positive, so the truncated difference never truncates.  Thirteen cells deep -- the
--| coefficient tape -- gives (N₁₃, N₁₄); their ratio is the pole, and the pole over thirteen is the crank's root.
def the_closed_words : List FACT → Nat × Nat
  | [] => (the_basis.the_reading.length, the_trace)
  | _ :: rest => let (before, now) := the_closed_words rest
                 (now, the_trace * now - the_determinant * before)
--#eval the_closed_words the_coefficient_tape
--#print axioms the_closed_words

--| THE CLOSED WORDS ARE CLOSED WALKS.  The recurrence above is Cayley-Hamilton taken on trust.  Here is the graph it counts.
--| Two states, the two coins; from coin a to coin b run `the_arm_weight a b` distinct edges, the arms of `gawk_at` read as
--| multiplicities.  `the_walks n a b` counts the walks of n edges from a to b, built edge by edge, and a closed walk starts and
--| ends on one coin.  Every walk obeys the table -- n+2 edges plus the determinant times n edges is the trace times n+1 edges
--| -- and so the process, one turn per cell, counts closed walks: a tape of n cells reads (closed walks of n, of n+1).
--| Counted with a marked start, so a loop and its rotations are counted apart; periodic points, not primitive orbits.  The
--| walks close.  Nothing here says they wind: a phase on the edges is not yet constructed.
def the_walks : Nat → Bool → Bool → Nat
  | 0,     a, b => if a = b then 1 else 0
  | n + 1, a, b => the_arm_weight a true * the_walks n true b + the_arm_weight a false * the_walks n false b
def the_closed_walks (n : Nat) : Nat := the_walks n true true + the_walks n false false

theorem the_walks_obey_the_table (n : Nat) (a b : Bool) :
    the_walks (n + 2) a b + the_determinant * the_walks n a b = the_trace * the_walks (n + 1) a b := by
  have tt : the_arm_weight true true = 18 := rfl
  have tf : the_arm_weight true false = 5 := rfl
  have ft : the_arm_weight false true = 18 := rfl
  have ff : the_arm_weight false false = 18 := rfl
  rw [show the_determinant = 234 from rfl, show the_trace = 36 from rfl]
  cases a <;> simp only [the_walks, tt, tf, ft, ff] <;> omega

theorem the_closed_walks_obey_the_table (n : Nat) :
    the_closed_walks (n + 2) + the_determinant * the_closed_walks n = the_trace * the_closed_walks (n + 1) := by
  have h1 := the_walks_obey_the_table n true true
  have h2 := the_walks_obey_the_table n false false
  simp only [the_closed_walks, Nat.mul_add]; omega

theorem the_closed_words_are_closed_walks :
    ∀ tape : List FACT, the_closed_words tape = (the_closed_walks tape.length, the_closed_walks (tape.length + 1))
  | [] => rfl
  | _ :: rest => by
    have h : the_closed_walks (rest.length + 1 + 1) + the_determinant * the_closed_walks rest.length
        = the_trace * the_closed_walks (rest.length + 1) := the_closed_walks_obey_the_table rest.length
    simp only [the_closed_words, the_closed_words_are_closed_walks rest, List.length_cons, Prod.mk.injEq, true_and]
    omega
--#print axioms the_closed_words_are_closed_walks

--| ONCE AROUND, IN WHOLE TURNS.  Give every crossing -- every step through a disagreeing arm -- half a turn, and the agreeing
--| arms none.  Before comes before after, so every crossing turns the same way: speeds are positive, and the phase only
--| advances.  `the_crossings n a b k` counts the walks of n edges from a to b that cross exactly k times, edge by edge as
--| `the_walks` does.  A walk that crosses changes coin, so the parity of its crossings is the parity of its change: a closed
--| walk crosses an even number of times, and winds `the_winding k` whole turns, a natural number, the round trips T to F
--| and back.  The same fact as a symmetry: weight each crossing by z, and `the_turning_walks` at z = 1 is `the_walks`;
--| flipping z flips the sign of every open walk between the coins and fixes every closed one.  That flip is σ_z, the
--| matrix the commutator of the two orientations was made of.  And the speed stays below light: the lower eigenvalue
--| C(1 − √(T/C)) is positive exactly when T·C < C·C, so no truncated difference in this file ever truncates.  At T = C it
--| would reach zero, where the commutator vanishes.  The turn per crossing is declared; the parity is counted.
--| And the crossing is counted, not clicked.  The device can tell a disagreeing arm from an agreeing one -- T=F does not
--| click -- but counting walks never asks it to: the count multiplies arm weights and evaluates no comparison.  The arms
--| no run reaches are reached here only by the count, which is why it can cross them.
def the_crossings : Nat → Bool → Bool → Nat → Nat
  | 0,     a, b, k => if a = b ∧ k = 0 then 1 else 0
  | n + 1, a, b, k => the_arm_weight a a * the_crossings n a b k
                      + match k with
                        | 0     => 0
                        | k + 1 => the_arm_weight a (!a) * the_crossings n (!a) b k

theorem the_crossings_keep_parity : ∀ (n : Nat) (a b : Bool) (k : Nat),
    ((a = b) ↔ k % 2 = 1) → the_crossings n a b k = 0
  | 0, a, b, k, h => by
    simp only [the_crossings]
    split
    · rename_i hab; exact absurd (h.mp hab.1) (by omega)
    · rfl
  | n + 1, a, b, k, h => by
    simp only [the_crossings]
    rw [the_crossings_keep_parity n a b k h]
    cases k with
    | zero => rfl
    | succ k =>
      have h' : ((!a) = b) ↔ k % 2 = 1 := by
        cases a <;> cases b <;> simp at h ⊢ <;> omega
      simp only [the_crossings_keep_parity n (!a) b k h', Nat.mul_zero, Nat.add_zero]

theorem every_closed_walk_crosses_evenly (n k : Nat) (a : Bool) (odd : k % 2 = 1) :
    the_crossings n a a k = 0 :=
  the_crossings_keep_parity n a a k (by simp [odd])

def the_winding (crossings : Nat) : Nat := crossings / 2

def the_turning_walks (z : Int) : Nat → Bool → Bool → Int
  | 0,     a, b => if a = b then 1 else 0
  | n + 1, a, b => (the_arm_weight a a : Int) * the_turning_walks z n a b
                   + z * ((the_arm_weight a (!a) : Int) * the_turning_walks z n (!a) b)

theorem the_turning_walks_at_one : ∀ (n : Nat) (a b : Bool), the_turning_walks 1 n a b = the_walks n a b
  | 0, a, b => by cases a <;> cases b <;> rfl
  | n + 1, a, b => by
    have tt : the_arm_weight true true = 18 := rfl
    have tf : the_arm_weight true false = 5 := rfl
    have ft : the_arm_weight false true = 18 := rfl
    have ff : the_arm_weight false false = 18 := rfl
    cases a <;> simp only [the_turning_walks, the_walks, the_turning_walks_at_one n, tt, tf, ft, ff, Bool.not_true, Bool.not_false] <;> omega

theorem the_crossings_pair_up (z : Int) : ∀ (n : Nat) (a b : Bool),
    the_turning_walks (-z) n a b = (if a = b then 1 else -1) * the_turning_walks z n a b
  | 0, a, b => by cases a <;> cases b <;> rfl
  | n + 1, a, b => by
    simp only [the_turning_walks, the_crossings_pair_up z n a b, the_crossings_pair_up z n (!a) b]
    cases a <;> cases b <;> simp [Int.neg_mul, Int.mul_neg, Int.mul_add, Int.mul_left_comm] <;> omega

theorem every_closed_walk_turns_evenly (z : Int) (n : Nat) (a : Bool) :
    the_turning_walks (-z) n a a = the_turning_walks z n a a := by
  rw [the_crossings_pair_up]; simp

theorem the_speed_is_below_light :
    the_dimensions_of_universe * readers_experience.the_macguffin
      < readers_experience.the_macguffin * readers_experience.the_macguffin := by decide
--#print axioms every_closed_walk_crosses_evenly
--#print axioms every_closed_walk_turns_evenly
--#print axioms the_speed_is_below_light

--| THE SIGN AND THE DIRECTION.  Two orders, two jobs.  Episode 1's default comparison of rationals keeps its order when the
--| two heads agree and reverses it when they differ -- on both crossings, T to F and F to T, since each pair differs.  That
--| is the sign.  `Number.le` is the asymmetric one, False one way and the other way round the other, and the arm rule
--| echoes it: that is the direction, which arm keeps the five.  The sign of a step is the product of its coins' signs, so
--| along a walk every coin in the middle is counted twice and cancels, and only the ends remain: the sign of
--| `the_crossings_pair_up`.  There and back crosses the five once and reverses twice.
theorem the_comparison_reverses_on_a_crossing {Box : Type u} {Pigeon : CarrierProcess Box}
    [DISTINGUISHABLE Box Pigeon] (a b : Bool) (m n : Natural) (r s : Rational) :
    COUNTABLE.bounded? Pigeon (self := CAN_YOU_COUNT_THEM? Box Pigeon) (.number (bitFACT a) m r) (.number (bitFACT b) n s)
      ↔ (if a = b then m ≤ n else n ≤ m) := by
  cases a <;> cases b <;> simp [COUNTABLE.bounded?, bitFACT, FACT.Truth]
def the_coin_sign (a : Bool) : Int := if a then 1 else -1
def the_reversal (a b : Bool) : Int := the_coin_sign a * the_coin_sign b
def the_reversals : Bool → List Bool → Int
  | _, [] => 1
  | a, b :: w => the_reversal a b * the_reversals b w
def the_walk_ends : Bool → List Bool → Bool
  | a, [] => a
  | _, b :: w => the_walk_ends b w
theorem the_reversal_is_the_crossing_sign (a b : Bool) : the_reversal a b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> rfl
theorem the_reversals_telescope : ∀ (w : List Bool) (a : Bool), the_reversals a w = the_reversal a (the_walk_ends a w)
  | [], a => by cases a <;> rfl
  | b :: w, a => by
    simp only [the_reversals, the_walk_ends, the_reversals_telescope w b]
    generalize the_walk_ends b w = e
    cases a <;> cases b <;> cases e <;> rfl
theorem the_round_trip_reverses_twice :
    (the_reversal true false, the_reversal false true, the_reversals true [false, true],
      the_arm_weight true false, the_arm_weight false true) = (-1, -1, 1, 5, 18) := rfl
--#print axioms the_comparison_reverses_on_a_crossing
--#print axioms the_reversal_is_the_crossing_sign
--#print axioms the_reversals_telescope
--#print axioms the_round_trip_reverses_twice

--| THE TABLE, NON-ABELIAN.  Read the table's crossing part as a matrix, the clock, and its other orientation as the
--| transpose.  They do not commute, and their bracket lands exactly on the sign of the coin -- the sign that anticommutes
--| with the clock -- scaled by the bent card times the sum of the arms, thirteen times twenty-three.  The sign brackets each
--| clock back into the span of the two, with whole coefficients over two hundred ninety-nine, and the three are traceless
--| and independent: a non-abelian algebra of boosts, read off counted weights.  Lay the full table on the edges of a
--| square: the adjugate undoes a table up to its determinant, the trace of a square's holonomy is gauge invariant up to the
--| determinant of the gauge, a square with every edge the same table is flat, and one edge turned the other way curves it.
abbrev Table := Bool → Bool → Int
def the_table_product (A B : Table) : Table := fun a b => A a true * B true b + A a false * B false b
def the_table_bracket (A B : Table) : Table := fun a b => the_table_product A B a b - the_table_product B A a b
def the_clock_table : Table := fun a b => if a = b then 0 else (the_arm_weight a b : Int)
def the_other_clock : Table := fun a b => the_clock_table b a
def the_sign_table : Table := fun a b => if a = b then the_coin_sign a else 0
def the_table_trace (A : Table) : Int := A true true + A false false
def the_table_determinant (A : Table) : Int := A true true * A false false - A true false * A false true
def the_adjugate (A : Table) : Table := fun a b => if a = b then A (!a) (!a) else - A a b
def the_full_table : Table := fun a b => (the_arm_weight a b : Int)
theorem the_orientations_bracket_onto_the_sign (a b : Bool) :
    the_table_bracket the_clock_table the_other_clock a b
      = - ((readers_experience.bent_card : Int) * (the_arm_weight true true + the_arm_weight true false : Nat)) * the_sign_table a b := by
  cases a <;> cases b <;> rfl
theorem the_sign_brackets_the_clock_back (a b : Bool) :
    299 * the_table_bracket the_sign_table the_clock_table a b = -698 * the_clock_table a b + 360 * the_other_clock a b := by
  cases a <;> cases b <;> rfl
theorem the_sign_brackets_the_other_clock_back (a b : Bool) :
    299 * the_table_bracket the_sign_table the_other_clock a b = -360 * the_clock_table a b + 698 * the_other_clock a b := by
  cases a <;> cases b <;> rfl
theorem the_three_are_traceless :
    (the_table_trace the_clock_table, the_table_trace the_other_clock, the_table_trace the_sign_table) = (0, 0, 0) := rfl
theorem the_three_are_independent (x y z : Int)
    (h : ∀ a b, x * the_clock_table a b + y * the_other_clock a b + z * the_sign_table a b = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 := h true true; have h2 := h true false; have h3 := h false true
  have c1 : the_clock_table true true = 0 := rfl
  have c2 : the_clock_table true false = 5 := rfl
  have c3 : the_clock_table false true = 18 := rfl
  have o1 : the_other_clock true true = 0 := rfl
  have o2 : the_other_clock true false = 18 := rfl
  have o3 : the_other_clock false true = 5 := rfl
  have s1 : the_sign_table true true = 1 := rfl
  have s2 : the_sign_table true false = 0 := rfl
  have s3 : the_sign_table false true = 0 := rfl
  simp only [c1, c2, c3, o1, o2, o3, s1, s2, s3] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> omega
theorem the_adjugate_inverts (A : Table) (a b : Bool) :
    the_table_product A (the_adjugate A) a b = if a = b then the_table_determinant A else 0 := by
  cases a <;> cases b <;>
    simp only [the_table_product, the_adjugate, the_table_determinant, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
      Int.mul_neg] <;> ac_nf <;> omega
theorem the_wilson_loop_is_gauge_invariant (g P : Table) :
    the_table_trace (the_table_product (the_table_product g P) (the_adjugate g))
      = the_table_determinant g * the_table_trace P := by
  simp only [the_table_trace, the_table_product, the_adjugate, the_table_determinant, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
    Int.mul_neg, Int.add_mul, Int.mul_add, Int.sub_mul]
  ac_nf; simp only [← Int.mul_assoc]; omega
def the_holonomy (bottom right top left : Table) : Table :=
  the_table_product (the_table_product (the_table_product bottom right) (the_adjugate top)) (the_adjugate left)
def the_scaled_identity (k : Int) : Table := fun a b => if a = b then k else 0
theorem the_uniform_square_is_flat (a b : Bool) :
    the_holonomy the_full_table the_full_table the_full_table the_full_table a b = the_scaled_identity (234 * 234) a b := by
  cases a <;> cases b <;> rfl
def the_full_other_table : Table := fun a b => the_full_table b a
theorem one_turned_edge_curves_the_square :
    the_holonomy the_full_other_table the_full_table the_full_table the_full_table true false ≠ 0 := by decide
--#print axioms the_adjugate_inverts
--#print axioms the_wilson_loop_is_gauge_invariant
--#print axioms the_uniform_square_is_flat
--#print axioms one_turned_edge_curves_the_square
--#print axioms the_orientations_bracket_onto_the_sign
--#print axioms the_sign_brackets_the_clock_back
--#print axioms the_three_are_independent
--| THE QUARTER TURN IS IN THE TABLE.  Take the clock less its other orientation: what is left is the antisymmetric part,
--| and it is the bent card times a quarter turn, the table that squares to minus the identity.  Its exponential is rotation,
--| the compact U(1), already inside the real algebra of boosts; and the sign of the coin reverses it, as it reverses the
--| clock.  The electron's group is not missing.  It is the part of the table that does not agree with its own transpose.
def the_quarter_turn : Table := fun a b => if a = b then 0 else if a then -1 else 1
theorem the_antisymmetric_part_is_the_quarter_turn (a b : Bool) :
    the_clock_table a b - the_other_clock a b = (readers_experience.bent_card : Int) * the_quarter_turn a b := by
  cases a <;> cases b <;> rfl
theorem the_quarter_turn_squares_to_minus_one (a b : Bool) :
    the_table_product the_quarter_turn the_quarter_turn a b = - the_scaled_identity 1 a b := by
  cases a <;> cases b <;> rfl
theorem the_sign_reverses_the_quarter_turn (a b : Bool) :
    the_table_product (the_table_product the_sign_table the_quarter_turn) the_sign_table a b = - the_quarter_turn a b := by
  cases a <;> cases b <;> rfl
--#print axioms the_antisymmetric_part_is_the_quarter_turn
--#print axioms the_quarter_turn_squares_to_minus_one
--#print axioms the_sign_reverses_the_quarter_turn
--| THE ACTION ON THE SQUARE.  How far is a square's holonomy from flat, without the square root of its determinant?  Read
--| the discriminant: the trace squared less four times the determinant, the squared difference of the two growth rates.  A
--| flat square, any multiple of the identity, reads nothing; a gauge change scales it by the determinant squared; one turned
--| edge reads something.  Along any direction it stops at the second order, so its first variation is exact, and the holonomy
--| is linear in each link, so varying one link is varying the action on the square.  A flat square is stationary for every
--| direction: the uniform square solves the lattice field equation.  The quarter turn reads minus four and the clock reads
--| three hundred sixty: rotation and boost, on opposite sides of nothing.
def the_plaquette_action (H : Table) : Int := the_table_trace H * the_table_trace H - 4 * the_table_determinant H
def the_first_variation_of_the_plaquette (H Y : Table) : Int :=
  2 * the_table_trace H * the_table_trace Y - 4 * the_table_trace (the_table_product (the_adjugate H) Y)
def the_varied_table (H Y : Table) (t : Int) : Table := fun a b => H a b + t * Y a b
theorem the_plaquette_action_stops_at_second_order (H Y : Table) (t : Int) :
    the_plaquette_action (the_varied_table H Y t)
      = the_plaquette_action H + t * the_first_variation_of_the_plaquette H Y + t * t * the_plaquette_action Y := by
  simp only [the_plaquette_action, the_first_variation_of_the_plaquette, the_varied_table, the_table_trace,
    the_table_determinant, the_table_product, the_adjugate, Bool.not_true, Bool.not_false, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem a_scalar_square_is_stationary (c : Int) (Y : Table) :
    the_first_variation_of_the_plaquette (the_scaled_identity c) Y = 0 := by
  simp only [the_first_variation_of_the_plaquette, the_scaled_identity, the_table_trace, the_table_product, the_adjugate,
    Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, Int.zero_mul,
    Int.add_zero, Int.zero_add, Int.neg_zero, Int.mul_add, Int.add_mul]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem a_scalar_square_has_no_action (c : Int) : the_plaquette_action (the_scaled_identity c) = 0 := by
  simp only [the_plaquette_action, the_scaled_identity, the_table_trace, the_table_determinant, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true, Int.zero_mul, Int.sub_zero, Int.add_mul, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_plaquette_action_is_gauge_covariant (g H : Table) :
    the_plaquette_action (the_table_product (the_table_product g H) (the_adjugate g))
      = the_table_determinant g * the_table_determinant g * the_plaquette_action H := by
  simp only [the_plaquette_action, the_table_trace, the_table_determinant, the_table_product, the_adjugate,
    Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul]
  ac_nf; omega
theorem the_holonomy_is_linear_in_its_bottom_link (B X R T L : Table) (t : Int) (a b : Bool) :
    the_holonomy (the_varied_table B X t) R T L a b = the_varied_table (the_holonomy B R T L) (the_holonomy X R T L) t a b := by
  cases a <;> cases b <;>
  simp only [the_holonomy, the_varied_table, the_table_product, the_adjugate, Bool.not_true, Bool.not_false, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul] <;> ac_nf <;> omega
theorem the_bottom_link_varies_the_action (B X R T L : Table) (t : Int) :
    the_plaquette_action (the_holonomy (the_varied_table B X t) R T L)
      = the_plaquette_action (the_holonomy B R T L)
        + t * the_first_variation_of_the_plaquette (the_holonomy B R T L) (the_holonomy X R T L)
        + t * t * the_plaquette_action (the_holonomy X R T L) := by
  rw [show the_holonomy (the_varied_table B X t) R T L = the_varied_table (the_holonomy B R T L) (the_holonomy X R T L) t from
    funext fun a => funext fun b => the_holonomy_is_linear_in_its_bottom_link B X R T L t a b]
  exact the_plaquette_action_stops_at_second_order _ _ _
theorem the_uniform_square_has_no_action :
    the_plaquette_action (the_holonomy the_full_table the_full_table the_full_table the_full_table) = 0 := by
  rw [show the_holonomy the_full_table the_full_table the_full_table the_full_table = the_scaled_identity (234 * 234) from
    funext fun a => funext fun b => the_uniform_square_is_flat a b]
  exact a_scalar_square_has_no_action _
theorem the_turned_square_has_action :
    the_plaquette_action (the_holonomy the_full_other_table the_full_table the_full_table the_full_table) ≠ 0 := by decide
theorem the_uniform_square_is_a_lattice_solution (X : Table) :
    the_first_variation_of_the_plaquette (the_holonomy the_full_table the_full_table the_full_table the_full_table)
      (the_holonomy X the_full_table the_full_table the_full_table) = 0 := by
  rw [show the_holonomy the_full_table the_full_table the_full_table the_full_table = the_scaled_identity (234 * 234) from
    funext fun a => funext fun b => the_uniform_square_is_flat a b]
  exact a_scalar_square_is_stationary _ _
theorem the_rotation_and_the_boost_read_opposite_signs :
    (the_plaquette_action the_quarter_turn, the_plaquette_action the_clock_table) = (-4, 360) := rfl
--#print axioms the_plaquette_action_stops_at_second_order
--#print axioms a_scalar_square_is_stationary
--#print axioms the_plaquette_action_is_gauge_covariant
--#print axioms the_holonomy_is_linear_in_its_bottom_link
--#print axioms the_turned_square_has_action
--#print axioms the_bottom_link_varies_the_action
--#print axioms the_uniform_square_is_a_lattice_solution
--#print axioms the_rotation_and_the_boost_read_opposite_signs
--| THE SQUARES, TILED.  Lay four squares on a two-by-two torus: eight links, each the edge of two squares, read once by each.
--| The holonomy is linear in every link, bottom, right, top and left, so varying one link varies each square that holds it
--| along one direction, and a flat square moves only at the second order.  A lattice whose squares are all flat is stationary
--| on every link: the lattice field equation holds.  The uniform lattice, every link the full table, is flat, has no action,
--| and solves it.  Turn one link the other way and the lattice has action.
theorem the_holonomy_is_linear_in_its_right_link (B X R T L : Table) (t : Int) (a b : Bool) :
    the_holonomy B (the_varied_table R X t) T L a b = the_varied_table (the_holonomy B R T L) (the_holonomy B X T L) t a b := by
  cases a <;> cases b <;>
  simp only [the_holonomy, the_varied_table, the_table_product, the_adjugate, Bool.not_true, Bool.not_false, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul] <;> ac_nf <;> omega
theorem the_holonomy_is_linear_in_its_top_link (B X R T L : Table) (t : Int) (a b : Bool) :
    the_holonomy B R (the_varied_table T X t) L a b = the_varied_table (the_holonomy B R T L) (the_holonomy B R X L) t a b := by
  cases a <;> cases b <;>
  simp only [the_holonomy, the_varied_table, the_table_product, the_adjugate, Bool.not_true, Bool.not_false, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_add] <;> ac_nf <;> omega
theorem the_holonomy_is_linear_in_its_left_link (B X R T L : Table) (t : Int) (a b : Bool) :
    the_holonomy B R T (the_varied_table L X t) a b = the_varied_table (the_holonomy B R T L) (the_holonomy B R T X) t a b := by
  cases a <;> cases b <;>
  simp only [the_holonomy, the_varied_table, the_table_product, the_adjugate, Bool.not_true, Bool.not_false, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_add] <;> ac_nf <;> omega
theorem the_unvaried_table (H : Table) (t : Int) (a b : Bool) : H a b = the_varied_table H (the_scaled_identity 0) t a b := by
  cases a <;> cases b <;> simp [the_varied_table, the_scaled_identity]
abbrev Lattice := Bool → Bool → Bool → Table
def the_square (U : Lattice) (i j : Bool) : Table := the_holonomy (U false i j) (U true (!i) j) (U false i (!j)) (U true i j)
def the_lattice_action (U : Lattice) : Int :=
  the_plaquette_action (the_square U false false) + the_plaquette_action (the_square U false true)
    + the_plaquette_action (the_square U true false) + the_plaquette_action (the_square U true true)
def the_varied_lattice (U : Lattice) (d i j : Bool) (X : Table) (t : Int) : Lattice :=
  fun d' i' j' => if d' = d ∧ i' = i ∧ j' = j then the_varied_table (U d i j) X t else U d' i' j'
theorem the_variation_leaves_the_square (B X R T L : Table) (t : Int) :
    (the_holonomy (the_varied_table B X t) R T L = the_varied_table (the_holonomy B R T L) (the_holonomy X R T L) t) ∧
    (the_holonomy B (the_varied_table R X t) T L = the_varied_table (the_holonomy B R T L) (the_holonomy B X T L) t) ∧
    (the_holonomy B R (the_varied_table T X t) L = the_varied_table (the_holonomy B R T L) (the_holonomy B R X L) t) ∧
    (the_holonomy B R T (the_varied_table L X t) = the_varied_table (the_holonomy B R T L) (the_holonomy B R T X) t) :=
  ⟨funext fun a => funext fun b => the_holonomy_is_linear_in_its_bottom_link B X R T L t a b,
   funext fun a => funext fun b => the_holonomy_is_linear_in_its_right_link B X R T L t a b,
   funext fun a => funext fun b => the_holonomy_is_linear_in_its_top_link B X R T L t a b,
   funext fun a => funext fun b => the_holonomy_is_linear_in_its_left_link B X R T L t a b⟩
theorem each_square_holds_a_link_once (U : Lattice) (d i j : Bool) (X : Table) (t : Int) (i' j' : Bool) :
    ∃ Y, the_square (the_varied_lattice U d i j X t) i' j' = the_varied_table (the_square U i' j') Y t := by
  cases d <;> cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp (config := { decide := true }) only [the_square, the_varied_lattice, if_true, if_false, Bool.not_false, Bool.not_true,
      (the_variation_leaves_the_square _ _ _ _ _ _).1, (the_variation_leaves_the_square _ _ _ _ _ _).2.1,
      (the_variation_leaves_the_square _ _ _ _ _ _).2.2.1, (the_variation_leaves_the_square _ _ _ _ _ _).2.2.2] <;>
    first
    | exact ⟨_, rfl⟩
    | exact ⟨_, funext fun a => funext fun b => the_unvaried_table _ t a b⟩
theorem a_flat_square_moves_at_second_order (H Y : Table) (c t : Int) (h : H = the_scaled_identity c) :
    the_plaquette_action (the_varied_table H Y t) = the_plaquette_action H + t * t * the_plaquette_action Y := by
  rw [the_plaquette_action_stops_at_second_order, h, a_scalar_square_is_stationary, Int.mul_zero, Int.add_zero]
theorem a_flat_lattice_is_stationary (U : Lattice) (flat : ∀ i j, ∃ c, the_square U i j = the_scaled_identity c)
    (d i j : Bool) (X : Table) (t : Int) :
    ∃ q, the_lattice_action (the_varied_lattice U d i j X t) = the_lattice_action U + t * t * q := by
  have each : ∀ i' j', ∃ q, the_plaquette_action (the_square (the_varied_lattice U d i j X t) i' j')
      = the_plaquette_action (the_square U i' j') + t * t * q := by
    intro i' j'
    obtain ⟨Y, hY⟩ := each_square_holds_a_link_once U d i j X t i' j'
    obtain ⟨c, hc⟩ := flat i' j'
    exact ⟨_, hY ▸ a_flat_square_moves_at_second_order _ Y c t hc⟩
  obtain ⟨q1, h1⟩ := each false false
  obtain ⟨q2, h2⟩ := each false true
  obtain ⟨q3, h3⟩ := each true false
  obtain ⟨q4, h4⟩ := each true true
  refine ⟨q1 + q2 + q3 + q4, ?_⟩
  simp only [the_lattice_action, h1, h2, h3, h4, Int.mul_add]
  omega
def the_uniform_lattice : Lattice := fun _ _ _ => the_full_table
theorem the_uniform_lattice_is_flat (i j : Bool) : ∃ c, the_square the_uniform_lattice i j = the_scaled_identity c :=
  ⟨234 * 234, funext fun a => funext fun b => the_uniform_square_is_flat a b⟩
theorem the_uniform_lattice_has_no_action : the_lattice_action the_uniform_lattice = 0 := by
  simp only [the_lattice_action, the_square, the_uniform_lattice, the_uniform_square_has_no_action]; rfl
theorem the_uniform_lattice_solves_the_lattice_equation (d i j : Bool) (X : Table) (t : Int) :
    ∃ q, the_lattice_action (the_varied_lattice the_uniform_lattice d i j X t) = t * t * q := by
  obtain ⟨q, h⟩ := a_flat_lattice_is_stationary _ the_uniform_lattice_is_flat d i j X t
  exact ⟨q, by rw [h, the_uniform_lattice_has_no_action, Int.zero_add]⟩
def the_turned_lattice : Lattice := fun d i j => if d = false ∧ i = false ∧ j = false then the_full_other_table else the_full_table
theorem the_turned_lattice_has_action : the_lattice_action the_turned_lattice ≠ 0 := by decide
--#print axioms each_square_holds_a_link_once
--#print axioms a_flat_lattice_is_stationary
--#print axioms the_uniform_lattice_has_no_action
--#print axioms the_uniform_lattice_solves_the_lattice_equation
--#print axioms the_turned_lattice_has_action
--| THE THREE TURNS.  The quarter turn is i, and the table has two more readings that need it.  The clock's symmetric part is
--| the swap, scaled by the sum of the arms, as its antisymmetric part is the quarter turn scaled by the bent card.  Lay the
--| tables in a box of four, an outer table over an inner one, and read three turns: the swap turned by i, the quarter turn
--| outside, the sign turned by i.  Each squares to minus one; each two compose to the third, around the circle; their
--| brackets are twice the third; and they are independent.  That is the compact algebra su(2), the quaternions' imaginary
--| units, from the sign, the swap and the quarter turn.  The box is the pair's four by four box; whose spin it carries is
--| not written here.
def the_swap : Table := fun a b => if a = b then 0 else 1
theorem the_symmetric_part_is_the_swap (a b : Bool) :
    the_clock_table a b + the_other_clock a b = ((the_arm_weight true false + the_arm_weight false true : Nat) : Int) * the_swap a b := by
  cases a <;> cases b <;> rfl
abbrev Box4 := Bool → Bool → Bool → Bool → Int
def the_box (A B : Table) : Box4 := fun a b c d => A a b * B c d
def the_box_product (X Y : Box4) : Box4 := fun a b c d =>
  X a true c true * Y true b true d + X a true c false * Y true b false d
    + X a false c true * Y false b true d + X a false c false * Y false b false d
def the_box_bracket (X Y : Box4) : Box4 := fun a b c d => the_box_product X Y a b c d - the_box_product Y X a b c d
def the_box_identity : Box4 := the_box (the_scaled_identity 1) (the_scaled_identity 1)
def the_turn_of_the_swap : Box4 := the_box the_swap the_quarter_turn
def the_turn_of_the_quarter : Box4 := the_box the_quarter_turn (the_scaled_identity 1)
def the_turn_of_the_sign : Box4 := the_box the_sign_table the_quarter_turn
theorem the_three_turns_square_to_minus_one (a b c d : Bool) :
    (the_box_product the_turn_of_the_swap the_turn_of_the_swap a b c d,
     the_box_product the_turn_of_the_quarter the_turn_of_the_quarter a b c d,
     the_box_product the_turn_of_the_sign the_turn_of_the_sign a b c d)
      = (- the_box_identity a b c d, - the_box_identity a b c d, - the_box_identity a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem the_turns_compose_around_the_circle (a b c d : Bool) :
    (the_box_product the_turn_of_the_swap the_turn_of_the_quarter a b c d,
     the_box_product the_turn_of_the_quarter the_turn_of_the_sign a b c d,
     the_box_product the_turn_of_the_sign the_turn_of_the_swap a b c d)
      = (the_turn_of_the_sign a b c d, the_turn_of_the_swap a b c d, the_turn_of_the_quarter a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem the_turns_bracket_around_the_circle (a b c d : Bool) :
    (the_box_bracket the_turn_of_the_swap the_turn_of_the_quarter a b c d,
     the_box_bracket the_turn_of_the_quarter the_turn_of_the_sign a b c d,
     the_box_bracket the_turn_of_the_sign the_turn_of_the_swap a b c d)
      = (2 * the_turn_of_the_sign a b c d, 2 * the_turn_of_the_swap a b c d, 2 * the_turn_of_the_quarter a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem the_three_turns_are_independent (x y z : Int)
    (h : ∀ a b c d, x * the_turn_of_the_swap a b c d + y * the_turn_of_the_quarter a b c d + z * the_turn_of_the_sign a b c d = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 := h true false true false; have h2 := h true false true true; have h3 := h true true true false
  have w1 : the_turn_of_the_swap true false true false = -1 := rfl
  have w2 : the_turn_of_the_quarter true false true false = 0 := rfl
  have w3 : the_turn_of_the_sign true false true false = 0 := rfl
  have q1 : the_turn_of_the_swap true false true true = 0 := rfl
  have q2 : the_turn_of_the_quarter true false true true = -1 := rfl
  have q3 : the_turn_of_the_sign true false true true = 0 := rfl
  have s1 : the_turn_of_the_swap true true true false = 0 := rfl
  have s2 : the_turn_of_the_quarter true true true false = 0 := rfl
  have s3 : the_turn_of_the_sign true true true false = -1 := rfl
  simp only [w1, w2, w3, q1, q2, q3, s1, s2, s3] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> omega
--#print axioms the_symmetric_part_is_the_swap
--#print axioms the_three_turns_square_to_minus_one
--#print axioms the_turns_compose_around_the_circle
--#print axioms the_turns_bracket_around_the_circle
--#print axioms the_three_turns_are_independent
--| LANCZOS, NEWTON, BISECTION.  Square the table and it is thirty-six of itself less two hundred thirty-four: its trace and
--| its determinant, nothing more.  So two more steps of any walk are thirty-six of one step less two hundred thirty-four of
--| none, and the closed walks keep a three-term recurrence.  Rescale the coins so the crossing arms match and the table is the
--| tridiagonal Lanczos leaves, eighteen on the diagonal and root ninety off it: the clicks and the clock.  Its recurrence,
--| the step less eighteen squared less the round trip, ends at the table's own polynomial, and at thirteen y that is thirteen
--| times the residual.  Newton on that quadratic is the conjugate gradient; the signs of the recurrence are the bisection.
theorem the_table_satisfies_its_own_polynomial (a b : Bool) :
    the_table_product the_full_table the_full_table a b
      = the_table_trace the_full_table * the_full_table a b - the_table_determinant the_full_table * the_scaled_identity 1 a b := by
  cases a <;> cases b <;> rfl
def the_table_power : Nat → Table
  | 0 => the_scaled_identity 1
  | n + 1 => the_table_product (the_table_power n) the_full_table
theorem two_more_steps (A : Table) (a b : Bool) :
    the_table_product (the_table_product A the_full_table) the_full_table a b
      = 36 * the_table_product A the_full_table a b - 234 * A a b := by
  have h1 : the_full_table true true = 18 := rfl
  have h2 : the_full_table true false = 5 := rfl
  have h3 : the_full_table false true = 18 := rfl
  have h4 : the_full_table false false = 18 := rfl
  cases a <;> cases b <;> simp only [the_table_product, h1, h2, h3, h4] <;> omega
theorem the_walks_keep_a_three_term_recurrence (n : Nat) :
    the_table_trace (the_table_power (n + 2))
      = 36 * the_table_trace (the_table_power (n + 1)) - 234 * the_table_trace (the_table_power n) := by
  simp only [the_table_trace, the_table_power, two_more_steps]
  omega
theorem the_lanczos_recurrence_ends_at_the_table (z : Int) :
    (z - 18) * (z - 18) - (the_arm_weight true false : Int) * (the_arm_weight false true : Int)
      = z * z - the_table_trace the_full_table * z + the_table_determinant the_full_table := by
  have t : the_table_trace the_full_table = 36 := rfl
  have d : the_table_determinant the_full_table = 234 := rfl
  have r : (the_arm_weight true false : Int) * (the_arm_weight false true : Int) = 90 := rfl
  rw [t, d, r]; simp only [Int.sub_mul, Int.mul_sub]; omega
theorem the_lanczos_polynomial_is_the_residual (y : Int) :
    (13 * y) * (13 * y) - the_table_trace the_full_table * (13 * y) + the_table_determinant the_full_table
      = 13 * (13 * (y * y) - 36 * y + 18) := by
  have t : the_table_trace the_full_table = 36 := rfl
  have d : the_table_determinant the_full_table = 234 := rfl
  rw [t, d]; simp only [Int.mul_assoc, Int.mul_left_comm y 13]; omega
--#print axioms the_table_satisfies_its_own_polynomial
--#print axioms the_walks_keep_a_three_term_recurrence
--#print axioms the_lanczos_recurrence_ends_at_the_table
--#print axioms the_lanczos_polynomial_is_the_residual
--| IN LETTERS.  No list is measured here.  Any table squares to its trace times itself less its determinant.  Any table with
--| a on the diagonal and b, f on the crossings is the quarter turn times f less b, and the swap times b plus f, about a.  Its
--| two roots are a plus and a minus the root of the round trip b f, both solving its polynomial, and its trace and
--| determinant are two a and a squared less b f.  The polynomial is carried and never read: only its roots are seen.
theorem every_table_satisfies_its_own_polynomial (A : Table) (a b : Bool) :
    the_table_product A A a b = the_table_trace A * A a b - the_table_determinant A * the_scaled_identity 1 a b := by
  cases a <;> cases b <;>
  simp only [the_table_product, the_table_trace, the_table_determinant, the_scaled_identity, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true, Int.mul_one, Int.mul_zero, Int.sub_zero, Int.add_mul] <;> ac_nf <;> omega
def the_table_of (a b f : Int) : Table := fun x y => if x = y then a else if x then b else f
theorem the_crossings_are_a_quarter_turn_and_a_swap (a b f : Int) (x y : Bool) :
    the_table_of a b f x y - the_table_of a b f y x = (f - b) * the_quarter_turn x y
      ∧ the_table_of a b f x y + the_table_of a b f y x - 2 * the_scaled_identity a x y = (b + f) * the_swap x y := by
  cases x <;> cases y <;>
  simp only [the_table_of, the_quarter_turn, the_swap, the_scaled_identity, ite_true, ite_false, Bool.true_eq_false,
    Bool.false_eq_true] <;> constructor <;> omega
def the_root_ring_product (r : Int) (p q : Int × Int) : Int × Int := (p.1 * q.1 + r * p.2 * q.2, p.1 * q.2 + p.2 * q.1)
theorem both_roots_solve_any_table (a b f : Int) :
    let r := b * f
    let up := ((a : Int), (1 : Int)); let dn := ((a : Int), (-1 : Int))
    (the_root_ring_product r up up).1 - 2 * a * up.1 + (a * a - r) = 0 ∧ (the_root_ring_product r up up).2 - 2 * a * up.2 = 0
      ∧ (the_root_ring_product r dn dn).1 - 2 * a * dn.1 + (a * a - r) = 0 ∧ (the_root_ring_product r dn dn).2 - 2 * a * dn.2 = 0
      ∧ the_table_trace (the_table_of a b f) = 2 * a ∧ the_table_determinant (the_table_of a b f) = a * a - r := by
  simp only [the_root_ring_product, the_table_trace, the_table_determinant, the_table_of, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Int.mul_one, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.one_mul]) <;>
    (try ac_nf) <;> (try simp only [← Int.mul_assoc]) <;> omega
--#print axioms every_table_satisfies_its_own_polynomial
--#print axioms the_crossings_are_a_quarter_turn_and_a_swap
--#print axioms both_roots_solve_any_table
--| THE REFINEMENT OPERATOR, VARIED.  Read the table, matched, as the operator that takes a walk one level up, and ask of a
--| direction p, q how much the operator stretches it: a times the square of its length, plus root r times twice p q.  Twice
--| p q never leaves the band from minus to plus the square of the length, and it touches each edge on a diagonal.  So the
--| stretch runs from a less root r to a plus root r, top and bottom reached on the two diagonals: the two roots, as the
--| stationary values of the operator's own quotient, and no polynomial is written.
theorem a_square_is_never_negative (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this
theorem the_rayleigh_quotient_lies_between_the_roots (p q : Int) :
    - (p * p + q * q) ≤ p * q + p * q ∧ p * q + p * q ≤ p * p + q * q := by
  have h1 := a_square_is_never_negative (p - q)
  have h2 := a_square_is_never_negative (p + q)
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] at h1 h2
  constructor <;> (ac_nf at h1 h2 ⊢; omega)
theorem the_roots_are_reached_on_the_diagonals (p : Int) :
    p * p + p * p = p * p + p * p ∧ p * (-p) + p * (-p) = - (p * p + (-p) * (-p)) := by
  refine ⟨rfl, ?_⟩
  rw [Int.mul_neg, Int.neg_mul_neg]; omega
--#print axioms the_rayleigh_quotient_lies_between_the_roots
--#print axioms the_roots_are_reached_on_the_diagonals
--| THE TURNS ON THE LINKS.  Write a link as four whole numbers, a whole part and one for each turn, and its box is the sum:
--| the box reads the product of two links as the product of their boxes, and the conjugate as the transpose, so every link
--| is a rotation scaled by its length.  The action on a square is the sum of the squares of its holonomy's three turns:
--| never negative, nothing on a whole turn, and exact at the second order.  The holonomy is linear in every link.  Tile the
--| torus again and every flat lattice of turns is stationary on every link.  Every link the turn of the swap: the square goes
--| once around and comes back whole, and solves the equation.  Turn one link to the quarter turn and the lattice reads two.
abbrev Turns := Int × Int × Int × Int
def the_box_of (q : Turns) : Box4 := fun a b c d =>
  q.1 * the_box_identity a b c d + q.2.1 * the_turn_of_the_swap a b c d
    + q.2.2.1 * the_turn_of_the_quarter a b c d + q.2.2.2 * the_turn_of_the_sign a b c d
def the_turns_product (p q : Turns) : Turns :=
  (p.1 * q.1 - p.2.1 * q.2.1 - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 + p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1,
   p.1 * q.2.2.1 + p.2.2.1 * q.1 + p.2.2.2 * q.2.1 - p.2.1 * q.2.2.2,
   p.1 * q.2.2.2 + p.2.2.2 * q.1 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1)
def the_turns_conjugate (q : Turns) : Turns := (q.1, -q.2.1, -q.2.2.1, -q.2.2.2)
theorem the_box_reads_the_product (p q : Turns) (a b c d : Bool) :
    the_box_of (the_turns_product p q) a b c d = the_box_product (the_box_of p) (the_box_of q) a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
  simp only [the_box_of, the_turns_product, the_box_product, the_box_identity, the_turn_of_the_swap, the_turn_of_the_quarter,
    the_turn_of_the_sign, the_box, the_swap, the_quarter_turn, the_sign_table, the_scaled_identity, the_coin_sign,
    ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, Int.mul_zero, Int.zero_mul, Int.mul_one,
    Int.add_zero, Int.zero_add, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_add, Int.add_mul] <;>
  ac_nf <;> omega
theorem the_conjugate_is_the_transpose (q : Turns) (a b c d : Bool) :
    the_box_of (the_turns_conjugate q) a b c d = the_box_of q b a d c := by
  cases a <;> cases b <;> cases c <;> cases d <;>
  simp only [the_box_of, the_turns_conjugate, the_box_identity, the_turn_of_the_swap, the_turn_of_the_quarter,
    the_turn_of_the_sign, the_box, the_swap, the_quarter_turn, the_sign_table, the_scaled_identity, the_coin_sign,
    ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true] <;> omega
def the_varied_turns (q y : Turns) (t : Int) : Turns := (q.1 + t * y.1, q.2.1 + t * y.2.1, q.2.2.1 + t * y.2.2.1, q.2.2.2 + t * y.2.2.2)
def the_turns_action (q : Turns) : Int := q.2.1 * q.2.1 + q.2.2.1 * q.2.2.1 + q.2.2.2 * q.2.2.2
def the_turns_dot (q y : Turns) : Int := q.2.1 * y.2.1 + q.2.2.1 * y.2.2.1 + q.2.2.2 * y.2.2.2
def the_first_variation_of_the_turns (q y : Turns) : Int := the_turns_dot q y + the_turns_dot y q
def the_whole_turn (c : Int) : Turns := (c, 0, 0, 0)
theorem the_turns_action_stops_at_second_order (q y : Turns) (t : Int) :
    the_turns_action (the_varied_turns q y t)
      = the_turns_action q + t * the_first_variation_of_the_turns q y + t * t * the_turns_action y := by
  simp only [the_turns_action, the_varied_turns, the_first_variation_of_the_turns, the_turns_dot, Int.mul_add, Int.add_mul]
  ac_nf
theorem the_turns_action_vanishes_on_a_whole_turn (c : Int) : the_turns_action (the_whole_turn c) = 0 := rfl
theorem a_whole_turn_is_stationary (c : Int) (y : Turns) : the_first_variation_of_the_turns (the_whole_turn c) y = 0 := by
  simp only [the_first_variation_of_the_turns, the_turns_dot, the_whole_turn, Int.zero_mul, Int.add_zero, Int.mul_zero]
theorem the_turns_action_is_never_negative (q : Turns) : 0 ≤ the_turns_action q := by
  simp only [the_turns_action]
  have sq : ∀ x : Int, 0 ≤ x * x := fun x => by
    rcases Int.le_total 0 x with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
      rwa [Int.neg_mul_neg] at this
  have h1 := sq q.2.1; have h2 := sq q.2.2.1; have h3 := sq q.2.2.2
  omega
theorem the_product_is_linear_on_the_left (p y q : Turns) (t : Int) :
    the_turns_product (the_varied_turns p y t) q = the_varied_turns (the_turns_product p q) (the_turns_product y q) t := by
  simp only [the_turns_product, the_varied_turns, Prod.mk.injEq, Int.mul_add, Int.add_mul, Int.mul_sub]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_nf <;> omega
theorem the_product_is_linear_on_the_right (p q y : Turns) (t : Int) :
    the_turns_product p (the_varied_turns q y t) = the_varied_turns (the_turns_product p q) (the_turns_product p y) t := by
  simp only [the_turns_product, the_varied_turns, Prod.mk.injEq, Int.mul_add, Int.mul_sub]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_nf <;> omega
theorem the_conjugate_is_linear (q y : Turns) (t : Int) :
    the_turns_conjugate (the_varied_turns q y t) = the_varied_turns (the_turns_conjugate q) (the_turns_conjugate y) t := by
  simp only [the_turns_conjugate, the_varied_turns, Int.neg_add, Int.mul_neg]
def the_turns_holonomy (bottom right top left : Turns) : Turns :=
  the_turns_product (the_turns_product (the_turns_product bottom right) (the_turns_conjugate top)) (the_turns_conjugate left)
theorem the_turns_holonomy_is_linear_in_each_link (B R T L X : Turns) (t : Int) :
    the_turns_holonomy (the_varied_turns B X t) R T L = the_varied_turns (the_turns_holonomy B R T L) (the_turns_holonomy X R T L) t ∧
    the_turns_holonomy B (the_varied_turns R X t) T L = the_varied_turns (the_turns_holonomy B R T L) (the_turns_holonomy B X T L) t ∧
    the_turns_holonomy B R (the_varied_turns T X t) L = the_varied_turns (the_turns_holonomy B R T L) (the_turns_holonomy B R X L) t ∧
    the_turns_holonomy B R T (the_varied_turns L X t) = the_varied_turns (the_turns_holonomy B R T L) (the_turns_holonomy B R T X) t := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [the_turns_holonomy, the_conjugate_is_linear, the_product_is_linear_on_the_left, the_product_is_linear_on_the_right]
theorem the_unvaried_turns (q : Turns) (t : Int) : q = the_varied_turns q (the_whole_turn 0) t := by
  simp only [the_varied_turns, the_whole_turn, Int.mul_zero, Int.add_zero]
abbrev TurnsLattice := Bool → Bool → Bool → Turns
def the_turns_square (U : TurnsLattice) (i j : Bool) : Turns :=
  the_turns_holonomy (U false i j) (U true (!i) j) (U false i (!j)) (U true i j)
def the_turns_lattice_action (U : TurnsLattice) : Int :=
  the_turns_action (the_turns_square U false false) + the_turns_action (the_turns_square U false true)
    + the_turns_action (the_turns_square U true false) + the_turns_action (the_turns_square U true true)
def the_varied_turns_lattice (U : TurnsLattice) (d i j : Bool) (X : Turns) (t : Int) : TurnsLattice :=
  fun d' i' j' => if d' = d ∧ i' = i ∧ j' = j then the_varied_turns (U d i j) X t else U d' i' j'
theorem each_turns_square_holds_a_link_once (U : TurnsLattice) (d i j : Bool) (X : Turns) (t : Int) (i' j' : Bool) :
    ∃ Y, the_turns_square (the_varied_turns_lattice U d i j X t) i' j' = the_varied_turns (the_turns_square U i' j') Y t := by
  cases d <;> cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp (config := { decide := true }) only [the_turns_square, the_varied_turns_lattice, if_true, if_false, Bool.not_false, Bool.not_true,
      (the_turns_holonomy_is_linear_in_each_link _ _ _ _ _ _).1, (the_turns_holonomy_is_linear_in_each_link _ _ _ _ _ _).2.1,
      (the_turns_holonomy_is_linear_in_each_link _ _ _ _ _ _).2.2.1, (the_turns_holonomy_is_linear_in_each_link _ _ _ _ _ _).2.2.2] <;>
    first
    | with_reducible exact ⟨_, rfl⟩
    | with_reducible exact ⟨_, the_unvaried_turns _ t⟩
theorem a_flat_turns_lattice_is_stationary (U : TurnsLattice) (flat : ∀ i j, ∃ c, the_turns_square U i j = the_whole_turn c)
    (d i j : Bool) (X : Turns) (t : Int) :
    ∃ q, the_turns_lattice_action (the_varied_turns_lattice U d i j X t) = the_turns_lattice_action U + t * t * q := by
  have each : ∀ i' j', ∃ q, the_turns_action (the_turns_square (the_varied_turns_lattice U d i j X t) i' j')
      = the_turns_action (the_turns_square U i' j') + t * t * q := by
    intro i' j'
    obtain ⟨Y, hY⟩ := each_turns_square_holds_a_link_once U d i j X t i' j'
    obtain ⟨c, hc⟩ := flat i' j'
    refine ⟨the_turns_action Y, ?_⟩
    rw [hY, the_turns_action_stops_at_second_order, hc, a_whole_turn_is_stationary, Int.mul_zero, Int.add_zero]
  obtain ⟨q1, h1⟩ := each false false
  obtain ⟨q2, h2⟩ := each false true
  obtain ⟨q3, h3⟩ := each true false
  obtain ⟨q4, h4⟩ := each true true
  refine ⟨q1 + q2 + q3 + q4, ?_⟩
  simp only [the_turns_lattice_action, h1, h2, h3, h4, Int.mul_add]
  omega
def the_swap_turn : Turns := (0, 1, 0, 0)
def the_quarter_turn_turn : Turns := (0, 0, 1, 0)
def the_swap_lattice : TurnsLattice := fun _ _ _ => the_swap_turn
theorem the_swap_lattice_is_flat (i j : Bool) : ∃ c, the_turns_square the_swap_lattice i j = the_whole_turn c := ⟨1, rfl⟩
theorem the_swap_lattice_has_no_action : the_turns_lattice_action the_swap_lattice = 0 := by decide
theorem the_swap_lattice_solves_the_lattice_equation (d i j : Bool) (X : Turns) (t : Int) :
    ∃ q, the_turns_lattice_action (the_varied_turns_lattice the_swap_lattice d i j X t) = t * t * q := by
  obtain ⟨q, h⟩ := a_flat_turns_lattice_is_stationary _ the_swap_lattice_is_flat d i j X t
  exact ⟨q, by rw [h, the_swap_lattice_has_no_action, Int.zero_add]⟩
def the_turned_turns_lattice : TurnsLattice :=
  fun d i j => if d = false ∧ i = false ∧ j = false then the_quarter_turn_turn else the_swap_turn
theorem the_turned_turns_lattice_has_action : the_turns_lattice_action the_turned_turns_lattice = 2 := by decide
--#print axioms the_box_reads_the_product
--#print axioms the_conjugate_is_the_transpose
--#print axioms the_turns_action_stops_at_second_order
--#print axioms the_turns_action_is_never_negative
--#print axioms the_turns_holonomy_is_linear_in_each_link
--#print axioms each_turns_square_holds_a_link_once
--#print axioms a_flat_turns_lattice_is_stationary
--#print axioms the_swap_lattice_solves_the_lattice_equation
--#print axioms the_turned_turns_lattice_has_action
--| THE GAUGE ON THE LINKS.  The length of a link is the sum of its four squares, and the length of a product is the product of the lengths:
--| Euler's four squares.  Turn a holonomy by any link and its whole part is kept, scaled by the length; so its action is
--| scaled by the length twice, and a link of length one leaves it alone.  Put a turn of length one at every site of the
--| torus and carry each link from its start to its end: around every square the turns cancel at three corners and close on
--| the fourth, and the lattice reads the same.  The action is gauge invariant.
def the_turns_norm (q : Turns) : Int := q.1 * q.1 + q.2.1 * q.2.1 + q.2.2.1 * q.2.2.1 + q.2.2.2 * q.2.2.2
theorem the_action_is_the_norm_less_the_whole_part (q : Turns) : the_turns_action q = the_turns_norm q - q.1 * q.1 := by
  simp only [the_turns_action, the_turns_norm]; omega
theorem the_norm_is_multiplicative (p q : Turns) :
    the_turns_norm (the_turns_product p q) = the_turns_norm p * the_turns_norm q := by
  simp only [the_turns_norm, the_turns_product, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  ac_nf; omega
theorem the_conjugate_keeps_the_norm (q : Turns) : the_turns_norm (the_turns_conjugate q) = the_turns_norm q := by
  simp only [the_turns_norm, the_turns_conjugate, Int.neg_mul_neg]
theorem the_whole_part_is_kept (g q : Turns) :
    (the_turns_product (the_turns_product g q) (the_turns_conjugate g)).1 = the_turns_norm g * q.1 := by
  simp only [the_turns_norm, the_turns_product, the_turns_conjugate, Int.add_mul, Int.sub_mul, Int.mul_neg]
  ac_nf; omega
theorem the_turns_action_is_gauge_covariant (g q : Turns) :
    the_turns_action (the_turns_product (the_turns_product g q) (the_turns_conjugate g))
      = the_turns_norm g * the_turns_norm g * the_turns_action q := by
  rw [the_action_is_the_norm_less_the_whole_part, the_action_is_the_norm_less_the_whole_part, the_whole_part_is_kept,
    the_norm_is_multiplicative, the_norm_is_multiplicative, the_conjugate_keeps_the_norm]
  simp only [Int.mul_sub]
  ac_nf
theorem a_unit_turn_leaves_the_action (g q : Turns) (h : the_turns_norm g = 1) :
    the_turns_action (the_turns_product (the_turns_product g q) (the_turns_conjugate g)) = the_turns_action q := by
  rw [the_turns_action_is_gauge_covariant, h, Int.one_mul, Int.one_mul]
theorem the_product_is_associative (p q r : Turns) :
    the_turns_product (the_turns_product p q) r = the_turns_product p (the_turns_product q r) := by
  simp only [the_turns_product, Prod.mk.injEq, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_nf <;> omega
theorem the_conjugate_reverses_the_product (p q : Turns) :
    the_turns_conjugate (the_turns_product p q) = the_turns_product (the_turns_conjugate q) (the_turns_conjugate p) := by
  simp only [the_turns_conjugate, the_turns_product, Prod.mk.injEq, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_nf <;> omega
theorem the_conjugate_returns (q : Turns) : the_turns_conjugate (the_turns_conjugate q) = q := by
  simp only [the_turns_conjugate, Int.neg_neg]
theorem a_unit_turn_cancels (g X : Turns) (h : the_turns_norm g = 1) :
    the_turns_product (the_turns_conjugate g) (the_turns_product g X) = X := by
  rw [← the_product_is_associative]
  have hg : the_turns_product (the_turns_conjugate g) g = the_whole_turn 1 := by
    rw [← h]; simp only [the_turns_product, the_turns_conjugate, the_whole_turn, the_turns_norm, Prod.mk.injEq, Int.neg_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_nf <;> omega
  rw [hg]; simp only [the_turns_product, the_whole_turn, Int.one_mul, Int.zero_mul, Int.sub_zero, Int.add_zero]
theorem the_gauged_holonomy (g0 g1 g2 g3 B R T L : Turns)
    (h1 : the_turns_norm g1 = 1) (h2 : the_turns_norm g2 = 1) (h3 : the_turns_norm g3 = 1) :
    the_turns_holonomy
        (the_turns_product (the_turns_product g0 B) (the_turns_conjugate g1))
        (the_turns_product (the_turns_product g1 R) (the_turns_conjugate g2))
        (the_turns_product (the_turns_product g3 T) (the_turns_conjugate g2))
        (the_turns_product (the_turns_product g0 L) (the_turns_conjugate g3))
      = the_turns_product (the_turns_product g0 (the_turns_holonomy B R T L)) (the_turns_conjugate g0) := by
  simp only [the_turns_holonomy, the_conjugate_reverses_the_product, the_conjugate_returns, the_product_is_associative,
    a_unit_turn_cancels _ _ h1, a_unit_turn_cancels _ _ h2, a_unit_turn_cancels _ _ h3]
def the_end_of_the_link (d i j : Bool) : Bool × Bool := if d then (i, !j) else (!i, j)
def the_gauged_lattice (U : TurnsLattice) (g : Bool → Bool → Turns) : TurnsLattice := fun d i j =>
  the_turns_product (the_turns_product (g i j) (U d i j))
    (the_turns_conjugate (g (the_end_of_the_link d i j).1 (the_end_of_the_link d i j).2))
theorem the_gauged_square (U : TurnsLattice) (g : Bool → Bool → Turns) (unit : ∀ i j, the_turns_norm (g i j) = 1) (i j : Bool) :
    the_turns_square (the_gauged_lattice U g) i j
      = the_turns_product (the_turns_product (g i j) (the_turns_square U i j)) (the_turns_conjugate (g i j)) := by
  simp only [the_turns_square, the_gauged_lattice, the_end_of_the_link, if_true, Bool.not_not]
  exact the_gauged_holonomy _ _ _ _ _ _ _ _ (unit _ _) (unit _ _) (unit _ _)
theorem the_lattice_action_is_gauge_invariant (U : TurnsLattice) (g : Bool → Bool → Turns)
    (unit : ∀ i j, the_turns_norm (g i j) = 1) :
    the_turns_lattice_action (the_gauged_lattice U g) = the_turns_lattice_action U := by
  simp only [the_turns_lattice_action, the_gauged_square U g unit, a_unit_turn_leaves_the_action _ _ (unit _ _)]
--#print axioms the_norm_is_multiplicative
--#print axioms the_whole_part_is_kept
--#print axioms the_turns_action_is_gauge_covariant
--#print axioms a_unit_turn_leaves_the_action
--#print axioms the_product_is_associative
--#print axioms the_gauged_holonomy
--#print axioms the_lattice_action_is_gauge_invariant
--| THE GAMMAS.  Four tables on the box, each two of them anticommuting: the quarter turn outside, which squares to minus one,
--| and the swap, the sign over the swap, the sign over the sign, which square to one.  That is the Clifford algebra of a
--| metric with one minus and three plus, real, on the pair's four by four box.  Their product, the fifth, squares to minus
--| one and anticommutes with all four.  The products of two space gammas square to minus one and compose around the circle,
--| the other way: a second set of turns, the spin, and every one of them commutes with the three turns of the links.  The
--| time gamma is the quarter turn of the links, the same table.  Whose spin, and which way time runs, is not written here.
def the_box_anticommutator (X Y : Box4) : Box4 := fun a b c d => the_box_product X Y a b c d + the_box_product Y X a b c d
def the_zero_box : Box4 := fun _ _ _ _ => 0
def the_time_gamma : Box4 := the_turn_of_the_quarter
def the_first_gamma : Box4 := the_box the_swap (the_scaled_identity 1)
def the_second_gamma : Box4 := the_box the_sign_table the_swap
def the_third_gamma : Box4 := the_box the_sign_table the_sign_table
theorem the_gammas_square_to_the_metric (a b c d : Bool) :
    (the_box_product the_time_gamma the_time_gamma a b c d, the_box_product the_first_gamma the_first_gamma a b c d,
     the_box_product the_second_gamma the_second_gamma a b c d, the_box_product the_third_gamma the_third_gamma a b c d)
      = (- the_box_identity a b c d, the_box_identity a b c d, the_box_identity a b c d, the_box_identity a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem the_gammas_anticommute (a b c d : Bool) :
    (the_box_anticommutator the_time_gamma the_first_gamma a b c d, the_box_anticommutator the_time_gamma the_second_gamma a b c d,
     the_box_anticommutator the_time_gamma the_third_gamma a b c d, the_box_anticommutator the_first_gamma the_second_gamma a b c d,
     the_box_anticommutator the_first_gamma the_third_gamma a b c d, the_box_anticommutator the_second_gamma the_third_gamma a b c d)
      = (0, 0, 0, 0, 0, 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
def the_fifth_gamma : Box4 :=
  the_box_product (the_box_product (the_box_product the_time_gamma the_first_gamma) the_second_gamma) the_third_gamma
theorem the_fifth_gamma_squares_to_minus_one_and_anticommutes (a b c d : Bool) :
    (the_box_product the_fifth_gamma the_fifth_gamma a b c d,
     the_box_anticommutator the_fifth_gamma the_time_gamma a b c d, the_box_anticommutator the_fifth_gamma the_first_gamma a b c d,
     the_box_anticommutator the_fifth_gamma the_second_gamma a b c d, the_box_anticommutator the_fifth_gamma the_third_gamma a b c d)
      = (- the_box_identity a b c d, 0, 0, 0, 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
def the_spin_one : Box4 := the_box_product the_second_gamma the_third_gamma
def the_spin_two : Box4 := the_box_product the_third_gamma the_first_gamma
def the_spin_three : Box4 := the_box_product the_first_gamma the_second_gamma
theorem the_spin_is_a_second_set_of_turns (a b c d : Bool) :
    (the_box_product the_spin_one the_spin_one a b c d, the_box_product the_spin_two the_spin_two a b c d,
     the_box_product the_spin_three the_spin_three a b c d,
     the_box_product the_spin_one the_spin_two a b c d, the_box_product the_spin_two the_spin_three a b c d,
     the_box_product the_spin_three the_spin_one a b c d)
      = (- the_box_identity a b c d, - the_box_identity a b c d, - the_box_identity a b c d,
         - the_spin_three a b c d, - the_spin_one a b c d, - the_spin_two a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem the_spin_commutes_with_the_turns (a b c d : Bool) :
    (the_box_bracket the_spin_one the_turn_of_the_swap a b c d, the_box_bracket the_spin_one the_turn_of_the_quarter a b c d,
     the_box_bracket the_spin_one the_turn_of_the_sign a b c d,
     the_box_bracket the_spin_two the_turn_of_the_swap a b c d, the_box_bracket the_spin_two the_turn_of_the_quarter a b c d,
     the_box_bracket the_spin_two the_turn_of_the_sign a b c d,
     the_box_bracket the_spin_three the_turn_of_the_swap a b c d, the_box_bracket the_spin_three the_turn_of_the_quarter a b c d,
     the_box_bracket the_spin_three the_turn_of_the_sign a b c d) = (0, 0, 0, 0, 0, 0, 0, 0, 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
--#print axioms the_gammas_square_to_the_metric
--#print axioms the_gammas_anticommute
--#print axioms the_fifth_gamma_squares_to_minus_one_and_anticommutes
--#print axioms the_spin_is_a_second_set_of_turns
--#print axioms the_spin_commutes_with_the_turns
--| EVERY TORUS.  Not two by two: any number of sites around, one included, where a square's bottom and top are one link.
--| Vary one link and each square moves along one direction, however many of its edges that link is, because the variations
--| add.  So every flat torus is stationary on every link, at every size, and every torus is gauge invariant under turns of
--| length one at its sites.  The torus whose every link is the turn of the swap is flat at every size and solves the equation.
--| A family, not a limit: the continuum is not written here.
theorem the_variations_add (H Y Z : Turns) (t : Int) :
    the_varied_turns (the_varied_turns H Y t) Z t = the_varied_turns H (the_varied_turns Y Z 1) t := by
  simp only [the_varied_turns, Int.one_mul, Int.mul_add, Int.add_assoc]
theorem a_square_varies_along_one_direction (B R T L X : Turns) (t : Int) (cB cR cT cL : Bool) :
    ∃ W, the_turns_holonomy (if cB then the_varied_turns B X t else B) (if cR then the_varied_turns R X t else R)
                            (if cT then the_varied_turns T X t else T) (if cL then the_varied_turns L X t else L)
      = the_varied_turns (the_turns_holonomy B R T L) W t := by
  cases cB <;> cases cR <;> cases cT <;> cases cL <;>
    simp only [if_true, if_false, Bool.false_eq_true,
      (the_turns_holonomy_is_linear_in_each_link _ _ _ _ _ _).1, (the_turns_holonomy_is_linear_in_each_link _ _ _ _ _ _).2.1,
      (the_turns_holonomy_is_linear_in_each_link _ _ _ _ _ _).2.2.1, (the_turns_holonomy_is_linear_in_each_link _ _ _ _ _ _).2.2.2,
      the_variations_add] <;>
    first
    | exact ⟨_, rfl⟩
    | exact ⟨_, the_unvaried_turns _ t⟩
abbrev Torus (n : Nat) := Bool → Fin (n+1) → Fin (n+1) → Turns
def the_torus_square {n : Nat} (U : Torus n) (i j : Fin (n+1)) : Turns :=
  the_turns_holonomy (U false i j) (U true (i+1) j) (U false i (j+1)) (U true i j)
def the_sum : List Int → Int
  | [] => 0
  | a :: l => a + the_sum l
def the_torus_action {n : Nat} (U : Torus n) : Int :=
  the_sum ((List.finRange (n+1)).map fun i => the_sum ((List.finRange (n+1)).map fun j =>
    the_turns_action (the_torus_square U i j)))
def the_varied_torus {n : Nat} (U : Torus n) (d : Bool) (i j : Fin (n+1)) (X : Turns) (t : Int) : Torus n :=
  fun d' i' j' => if d' = d ∧ i' = i ∧ j' = j then the_varied_turns (U d i j) X t else U d' i' j'
theorem the_torus_square_varies_along_one_direction {n : Nat} (U : Torus n) (d : Bool) (i j : Fin (n+1)) (X : Turns) (t : Int)
    (i' j' : Fin (n+1)) :
    ∃ W, the_torus_square (the_varied_torus U d i j X t) i' j' = the_varied_turns (the_torus_square U i' j') W t := by
  have e : ∀ d'' i'' j'', the_varied_torus U d i j X t d'' i'' j''
      = if decide (d'' = d ∧ i'' = i ∧ j'' = j) then the_varied_turns (U d'' i'' j'') X t else U d'' i'' j'' := by
    intro d'' i'' j''
    simp only [the_varied_torus]
    by_cases h : d'' = d ∧ i'' = i ∧ j'' = j
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · simp [h]
  simp only [the_torus_square, e]
  exact a_square_varies_along_one_direction _ _ _ _ _ _ _ _ _ _
theorem the_sums_move_at_second_order {α : Type} (l : List α) (f f' : α → Int) (t : Int)
    (h : ∀ x, ∃ q, f' x = f x + t * t * q) :
    ∃ Q, the_sum (l.map f') = the_sum (l.map f) + t * t * Q := by
  induction l with
  | nil => exact ⟨0, by simp [the_sum]⟩
  | cons a l ih =>
    obtain ⟨q, hq⟩ := h a
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨q + Q, ?_⟩
    simp only [List.map_cons, the_sum, hq, hQ, Int.mul_add]
    omega
theorem a_flat_torus_is_stationary {n : Nat} (U : Torus n) (flat : ∀ i j, ∃ c, the_torus_square U i j = the_whole_turn c)
    (d : Bool) (i j : Fin (n+1)) (X : Turns) (t : Int) :
    ∃ q, the_torus_action (the_varied_torus U d i j X t) = the_torus_action U + t * t * q := by
  apply the_sums_move_at_second_order
  intro i'
  apply the_sums_move_at_second_order
  intro j'
  obtain ⟨W, hW⟩ := the_torus_square_varies_along_one_direction U d i j X t i' j'
  obtain ⟨c, hc⟩ := flat i' j'
  refine ⟨the_turns_action W, ?_⟩
  rw [hW, the_turns_action_stops_at_second_order, hc, a_whole_turn_is_stationary, Int.mul_zero, Int.add_zero]
def the_gauged_torus {n : Nat} (U : Torus n) (g : Fin (n+1) → Fin (n+1) → Turns) : Torus n := fun d i j =>
  the_turns_product (the_turns_product (g i j) (U d i j)) (the_turns_conjugate (if d then g i (j+1) else g (i+1) j))
theorem the_gauged_torus_square {n : Nat} (U : Torus n) (g : Fin (n+1) → Fin (n+1) → Turns)
    (unit : ∀ i j, the_turns_norm (g i j) = 1) (i j : Fin (n+1)) :
    the_torus_square (the_gauged_torus U g) i j
      = the_turns_product (the_turns_product (g i j) (the_torus_square U i j)) (the_turns_conjugate (g i j)) := by
  simp only [the_torus_square, the_gauged_torus, if_true, if_false, Bool.false_eq_true]
  exact the_gauged_holonomy _ _ _ _ _ _ _ _ (unit _ _) (unit _ _) (unit _ _)
theorem every_torus_is_gauge_invariant {n : Nat} (U : Torus n) (g : Fin (n+1) → Fin (n+1) → Turns)
    (unit : ∀ i j, the_turns_norm (g i j) = 1) :
    the_torus_action (the_gauged_torus U g) = the_torus_action U := by
  simp only [the_torus_action, the_gauged_torus_square U g unit, a_unit_turn_leaves_the_action _ _ (unit _ _)]
def the_swap_torus (n : Nat) : Torus n := fun _ _ _ => the_swap_turn
theorem the_swap_torus_is_flat (n : Nat) (i j : Fin (n+1)) : ∃ c, the_torus_square (the_swap_torus n) i j = the_whole_turn c :=
  ⟨1, rfl⟩
theorem the_sum_of_nothing {α : Type} (l : List α) : the_sum (l.map fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, the_sum, ih, Int.add_zero]
theorem the_swap_torus_has_no_action (n : Nat) : the_torus_action (the_swap_torus n) = 0 := by
  have h : ∀ i j : Fin (n+1), the_turns_action (the_torus_square (the_swap_torus n) i j) = 0 := fun _ _ => rfl
  simp only [the_torus_action, h, the_sum_of_nothing]
theorem every_swap_torus_solves_the_lattice_equation (n : Nat) (d : Bool) (i j : Fin (n+1)) (X : Turns) (t : Int) :
    ∃ q, the_torus_action (the_varied_torus (the_swap_torus n) d i j X t) = t * t * q := by
  obtain ⟨q, h⟩ := a_flat_torus_is_stationary _ (the_swap_torus_is_flat n) d i j X t
  exact ⟨q, by rw [h, the_swap_torus_has_no_action, Int.zero_add]⟩
--#print axioms a_square_varies_along_one_direction
--#print axioms the_torus_square_varies_along_one_direction
--#print axioms a_flat_torus_is_stationary
--#print axioms every_torus_is_gauge_invariant
--#print axioms every_swap_torus_solves_the_lattice_equation
--| FOUR DIRECTIONS.  Sites with four coordinates, four directions, and a square for every pair of them, six at each site and
--| the same square counted both ways.  The steps commute.  Turn every site by a turn of length one: the action is unchanged,
--| at every size.  Vary one link: a torus whose squares are all whole moves only at the second order.  Four is counted here.
abbrev Site4 (n : Nat) := (Fin (n+1) × Fin (n+1)) × (Fin (n+1) × Fin (n+1))
abbrev Direction := Bool × Bool
def the_step {n : Nat} (μ : Direction) (x : Site4 n) : Site4 n :=
  if μ.1 then (if μ.2 then (x.1, (x.2.1, x.2.2 + 1)) else (x.1, (x.2.1 + 1, x.2.2)))
  else (if μ.2 then ((x.1.1, x.1.2 + 1), x.2) else ((x.1.1 + 1, x.1.2), x.2))
theorem the_steps_commute {n : Nat} (μ ν : Direction) (x : Site4 n) : the_step ν (the_step μ x) = the_step μ (the_step ν x) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x; obtain ⟨m1, m2⟩ := μ; obtain ⟨n1, n2⟩ := ν
  cases m1 <;> cases m2 <;> cases n1 <;> cases n2 <;> rfl
abbrev Torus4 (n : Nat) := Direction → Site4 n → Turns
def the_square4 {n : Nat} (U : Torus4 n) (μ ν : Direction) (x : Site4 n) : Turns :=
  the_turns_holonomy (U μ x) (U ν (the_step μ x)) (U μ (the_step ν x)) (U ν x)
def the_directions : List Direction := [(false, false), (false, true), (true, false), (true, true)]
def the_sites4 (n : Nat) : List (Site4 n) :=
  (List.finRange (n+1)).flatMap fun a => (List.finRange (n+1)).flatMap fun b =>
    (List.finRange (n+1)).flatMap fun c => (List.finRange (n+1)).map fun d => ((a, b), (c, d))
def the_action4 {n : Nat} (U : Torus4 n) : Int :=
  the_sum (the_directions.map fun μ => the_sum (the_directions.map fun ν =>
    the_sum ((the_sites4 n).map fun x => the_turns_action (the_square4 U μ ν x))))
def the_gauged_torus4 {n : Nat} (U : Torus4 n) (g : Site4 n → Turns) : Torus4 n := fun μ x =>
  the_turns_product (the_turns_product (g x) (U μ x)) (the_turns_conjugate (g (the_step μ x)))
theorem the_gauged_square4 {n : Nat} (U : Torus4 n) (g : Site4 n → Turns) (unit : ∀ x, the_turns_norm (g x) = 1)
    (μ ν : Direction) (x : Site4 n) :
    the_square4 (the_gauged_torus4 U g) μ ν x
      = the_turns_product (the_turns_product (g x) (the_square4 U μ ν x)) (the_turns_conjugate (g x)) := by
  simp only [the_square4, the_gauged_torus4, the_steps_commute ν μ x]
  exact the_gauged_holonomy _ _ _ _ _ _ _ _ (unit _) (unit _) (unit _)
theorem every_four_torus_is_gauge_invariant {n : Nat} (U : Torus4 n) (g : Site4 n → Turns) (unit : ∀ x, the_turns_norm (g x) = 1) :
    the_action4 (the_gauged_torus4 U g) = the_action4 U := by
  simp only [the_action4, the_gauged_square4 U g unit, a_unit_turn_leaves_the_action _ _ (unit _)]
def the_varied_torus4 {n : Nat} (U : Torus4 n) (μ₀ : Direction) (x₀ : Site4 n) (X : Turns) (t : Int) : Torus4 n :=
  fun μ x => if μ = μ₀ ∧ x = x₀ then the_varied_turns (U μ₀ x₀) X t else U μ x
theorem the_square4_varies_along_one_direction {n : Nat} (U : Torus4 n) (μ₀ : Direction) (x₀ : Site4 n) (X : Turns) (t : Int)
    (μ ν : Direction) (x : Site4 n) :
    ∃ W, the_square4 (the_varied_torus4 U μ₀ x₀ X t) μ ν x = the_varied_turns (the_square4 U μ ν x) W t := by
  have e : ∀ μ' x', the_varied_torus4 U μ₀ x₀ X t μ' x'
      = if decide (μ' = μ₀ ∧ x' = x₀) then the_varied_turns (U μ' x') X t else U μ' x' := by
    intro μ' x'
    simp only [the_varied_torus4]
    by_cases h : μ' = μ₀ ∧ x' = x₀
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp [h]
  simp only [the_square4, e]
  exact a_square_varies_along_one_direction _ _ _ _ _ _ _ _ _ _
theorem a_flat_four_torus_is_stationary {n : Nat} (U : Torus4 n)
    (flat : ∀ μ ν x, ∃ c, the_square4 U μ ν x = the_whole_turn c) (μ₀ : Direction) (x₀ : Site4 n) (X : Turns) (t : Int) :
    ∃ q, the_action4 (the_varied_torus4 U μ₀ x₀ X t) = the_action4 U + t * t * q := by
  apply the_sums_move_at_second_order; intro μ
  apply the_sums_move_at_second_order; intro ν
  apply the_sums_move_at_second_order; intro x
  obtain ⟨W, hW⟩ := the_square4_varies_along_one_direction U μ₀ x₀ X t μ ν x
  obtain ⟨c, hc⟩ := flat μ ν x
  refine ⟨the_turns_action W, ?_⟩
  rw [hW, the_turns_action_stops_at_second_order, hc, a_whole_turn_is_stationary, Int.mul_zero, Int.add_zero]
def the_swap_torus4 (n : Nat) : Torus4 n := fun _ _ => the_swap_turn
theorem the_swap_torus4_is_flat (n : Nat) (μ ν : Direction) (x : Site4 n) :
    ∃ c, the_square4 (the_swap_torus4 n) μ ν x = the_whole_turn c := ⟨1, rfl⟩
theorem the_four_directions_are_four : the_directions.length = 4 := rfl
--#print axioms the_steps_commute
--#print axioms every_four_torus_is_gauge_invariant
--#print axioms a_flat_four_torus_is_stationary
--#print axioms the_swap_torus4_is_flat
--| THE BOX OF EIGHT.  Lay the box of four over one more table, and let the quarter turn of that table be i.  It squares to
--| minus one and commutes with every gamma, so the phase it turns is inside the Dirac algebra and is not the time gamma.
--| Multiply each gamma by it and the metric turns over: one plus and three minus, the convention of the complex Dirac
--| matrices, each two still anticommuting, and i commutes with these too.  The i comes from the quaternions' quarter turn,
--| written on its own factor.  That this phase is the electron's charge is not written here.
abbrev Box8 := Bool → Bool → Bool → Bool → Bool → Bool → Int
def the_big_box (X : Box4) (A : Table) : Box8 := fun a b c d e f => X a b c d * A e f
def the_big_product (X Y : Box8) : Box8 := fun a b c d e f =>
  X a true c true e true * Y true b true d true f + X a true c true e false * Y true b true d false f
  + X a true c false e true * Y true b false d true f + X a true c false e false * Y true b false d false f
  + X a false c true e true * Y false b true d true f + X a false c true e false * Y false b true d false f
  + X a false c false e true * Y false b false d true f + X a false c false e false * Y false b false d false f
def the_big_anticommutator (X Y : Box8) : Box8 := fun a b c d e f => the_big_product X Y a b c d e f + the_big_product Y X a b c d e f
def the_big_bracket (X Y : Box8) : Box8 := fun a b c d e f => the_big_product X Y a b c d e f - the_big_product Y X a b c d e f
def the_big_identity : Box8 := the_big_box the_box_identity (the_scaled_identity 1)
def the_i : Box8 := the_big_box the_box_identity the_quarter_turn
def the_real_gamma (g : Box4) : Box8 := the_big_box g (the_scaled_identity 1)
def the_complex_gamma (g : Box4) : Box8 := the_big_box g the_quarter_turn
theorem the_i_squares_to_minus_one (a b c d e f : Bool) :
    the_big_product the_i the_i a b c d e f = - the_big_identity a b c d e f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem the_i_commutes_with_every_gamma (a b c d e f : Bool) :
    (the_big_bracket the_i (the_real_gamma the_time_gamma) a b c d e f,
     the_big_bracket the_i (the_real_gamma the_first_gamma) a b c d e f,
     the_big_bracket the_i (the_real_gamma the_second_gamma) a b c d e f,
     the_big_bracket the_i (the_real_gamma the_third_gamma) a b c d e f) = (0, 0, 0, 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem the_i_turns_the_metric_over (a b c d e f : Bool) :
    (the_big_product (the_complex_gamma the_time_gamma) (the_complex_gamma the_time_gamma) a b c d e f,
     the_big_product (the_complex_gamma the_first_gamma) (the_complex_gamma the_first_gamma) a b c d e f,
     the_big_product (the_complex_gamma the_second_gamma) (the_complex_gamma the_second_gamma) a b c d e f,
     the_big_product (the_complex_gamma the_third_gamma) (the_complex_gamma the_third_gamma) a b c d e f)
      = (the_big_identity a b c d e f, - the_big_identity a b c d e f, - the_big_identity a b c d e f,
         - the_big_identity a b c d e f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem the_turned_gammas_anticommute (a b c d e f : Bool) :
    (the_big_anticommutator (the_complex_gamma the_time_gamma) (the_complex_gamma the_first_gamma) a b c d e f,
     the_big_anticommutator (the_complex_gamma the_time_gamma) (the_complex_gamma the_second_gamma) a b c d e f,
     the_big_anticommutator (the_complex_gamma the_time_gamma) (the_complex_gamma the_third_gamma) a b c d e f,
     the_big_anticommutator (the_complex_gamma the_first_gamma) (the_complex_gamma the_second_gamma) a b c d e f,
     the_big_anticommutator (the_complex_gamma the_first_gamma) (the_complex_gamma the_third_gamma) a b c d e f,
     the_big_anticommutator (the_complex_gamma the_second_gamma) (the_complex_gamma the_third_gamma) a b c d e f)
      = (0, 0, 0, 0, 0, 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem the_i_commutes_with_the_turned_gammas (a b c d e f : Bool) :
    (the_big_bracket the_i (the_complex_gamma the_time_gamma) a b c d e f,
     the_big_bracket the_i (the_complex_gamma the_first_gamma) a b c d e f,
     the_big_bracket the_i (the_complex_gamma the_second_gamma) a b c d e f,
     the_big_bracket the_i (the_complex_gamma the_third_gamma) a b c d e f) = (0, 0, 0, 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem the_i_is_not_the_time_gamma : the_i true true true true true false ≠ the_complex_gamma the_time_gamma true true true true true false := by decide
--#print axioms the_i_squares_to_minus_one
--#print axioms the_i_commutes_with_every_gamma
--#print axioms the_i_turns_the_metric_over
--#print axioms the_turned_gammas_anticommute
--#print axioms the_i_commutes_with_the_turned_gammas
--#print axioms the_i_is_not_the_time_gamma
--| THE TRAIN LINE.  Put a spinor at every station, eight whole numbers on the box of eight, and a phase on every link, two
--| whole numbers read as x + y·i.  Read the spinor through the time gamma and turn it by i: the current of a direction is i
--| times the time gamma times that direction's gamma, and it is antisymmetric, so riding a link forward less riding it back
--| is the derivative.  Ride each link once, uptown: the spinor here against the current of the phase times the spinor there.
--| Read backward, downtown, with the conjugate phase, the link turns over: the line runs one way.  No station needs its
--| predecessor.  Turn every station by a phase of length one and carry each link from its start to its end: the phases
--| cancel at the far station, the current commutes with them, and the dot of two turned spinors is the length times the
--| dot.  The Dirac action, mass and hops, is gauge invariant on every torus.  The coupling that scales the phase is not
--| written here.  (An earlier line read each link both ways with the gamma alone; the dot kept only the gamma's symmetric
--| part, and the space hop was nothing.  The current is the repair.)
abbrev Vec8 := Bool → Bool → Bool → Int
def the_i_on (v : Vec8) : Vec8 := fun a c e => if e then - v a c false else v a c true
def the_phase_on (z : Int × Int) (v : Vec8) : Vec8 := fun a c e => z.1 * v a c e + z.2 * the_i_on v a c e
def the_gamma_on (g : Box4) (v : Vec8) : Vec8 := fun a c e =>
  g a true c true * v true true e + g a true c false * v true false e + g a false c true * v false true e + g a false c false * v false false e
def the_turned_gamma_on (g : Box4) (v : Vec8) : Vec8 := the_gamma_on g (the_i_on v)
def the_dot (v w : Vec8) : Int :=
  v true true true * w true true true + v true true false * w true true false + v true false true * w true false true
  + v true false false * w true false false + v false true true * w false true true + v false true false * w false true false
  + v false false true * w false false true + v false false false * w false false false
def the_phase_product (z w : Int × Int) : Int × Int := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def the_phase_conjugate (z : Int × Int) : Int × Int := (z.1, -z.2)
def the_phase_norm (z : Int × Int) : Int := z.1 * z.1 + z.2 * z.2
theorem the_turned_gamma_is_the_complex_gamma (g : Box4) (v : Vec8) (a c e : Bool) :
    the_turned_gamma_on g v a c e
      = the_complex_gamma g a true c true e true * v true true true + the_complex_gamma g a true c true e false * v true true false
        + the_complex_gamma g a true c false e true * v true false true + the_complex_gamma g a true c false e false * v true false false
        + the_complex_gamma g a false c true e true * v false true true + the_complex_gamma g a false c true e false * v false true false
        + the_complex_gamma g a false c false e true * v false false true + the_complex_gamma g a false c false e false * v false false false := by
  cases e <;> simp only [the_turned_gamma_on, the_gamma_on, the_i_on, the_complex_gamma, the_big_box, the_quarter_turn,
    ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, Int.mul_zero, Int.mul_one, Int.mul_neg,
    Int.neg_mul] <;> omega
theorem the_phases_compose (z w : Int × Int) (v : Vec8) :
    the_phase_on z (the_phase_on w v) = the_phase_on (the_phase_product z w) v := by
  funext a c e
  cases e <;> simp only [the_phase_on, the_i_on, the_phase_product, ite_true, ite_false, Bool.false_eq_true,
    Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_add, Int.sub_mul] <;> ac_nf <;> omega
theorem the_gamma_commutes_with_the_phase (g : Box4) (z : Int × Int) (v : Vec8) :
    the_turned_gamma_on g (the_phase_on z v) = the_phase_on z (the_turned_gamma_on g v) := by
  funext a c e
  cases e <;> simp only [the_turned_gamma_on, the_gamma_on, the_phase_on, the_i_on, ite_true, ite_false,
    Bool.false_eq_true, Int.mul_add, Int.mul_neg, Int.neg_add] <;> ac_nf <;> omega
theorem the_dot_of_two_phases (z : Int × Int) (v w : Vec8) :
    the_dot (the_phase_on z v) (the_phase_on z w) = the_phase_norm z * the_dot v w := by
  simp only [the_dot, the_phase_on, the_i_on, the_phase_norm, ite_true, ite_false, Bool.false_eq_true,
    Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul]
  ac_nf; omega
theorem the_conjugate_cancels (x b : Int × Int) :
    the_phase_product (the_phase_product x (the_phase_conjugate b)) b = (x.1 * the_phase_norm b, x.2 * the_phase_norm b) := by
  simp only [the_phase_product, the_phase_conjugate, the_phase_norm, Prod.mk.injEq, Int.mul_add, Int.add_mul, Int.sub_mul,
    Int.mul_neg, Int.neg_mul]
  constructor <;> ac_nf <;> omega
theorem the_carried_phase (a U b : Int × Int) (w : Vec8) (hb : the_phase_norm b = 1) :
    the_phase_on (the_phase_product (the_phase_product a U) (the_phase_conjugate b)) (the_phase_on b w)
      = the_phase_on a (the_phase_on U w) := by
  rw [the_phases_compose, the_phases_compose, the_conjugate_cancels, hb, Int.mul_one, Int.mul_one]
theorem the_conjugate_of_a_carried_link (a U b : Int × Int) :
    the_phase_conjugate (the_phase_product (the_phase_product a U) (the_phase_conjugate b))
      = the_phase_product (the_phase_product b (the_phase_conjugate U)) (the_phase_conjugate a) := by
  simp only [the_phase_product, the_phase_conjugate, Prod.mk.injEq, Int.add_mul, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.neg_add, Int.neg_sub]
  constructor <;> ac_nf <;> omega
def the_current_on (g : Box4) (v : Vec8) : Vec8 := the_i_on (the_turned_gamma_on the_time_gamma (the_turned_gamma_on g v))
def the_hop (v : Vec8) (U : Int × Int) (w : Vec8) (g : Box4) : Int := the_dot v (the_current_on g (the_phase_on U w))
theorem the_i_is_a_phase (v : Vec8) : the_i_on v = the_phase_on (0, 1) v := by
  funext a c e; cases e <;> simp only [the_phase_on, the_i_on, ite_true, ite_false, Bool.false_eq_true] <;> omega
theorem the_current_commutes_with_the_phase (g : Box4) (z : Int × Int) (v : Vec8) :
    the_current_on g (the_phase_on z v) = the_phase_on z (the_current_on g v) := by
  simp only [the_current_on, the_gamma_commutes_with_the_phase, the_i_is_a_phase, the_phases_compose]
  congr 1; simp only [the_phase_product, Int.zero_mul, Int.one_mul, Int.mul_zero, Int.mul_one, Int.zero_sub,
    Int.zero_add, Int.add_zero]
theorem the_phase_moves_across_the_dot (U : Int × Int) (x y : Vec8) :
    the_dot x (the_phase_on (the_phase_conjugate U) y) = the_dot (the_phase_on U x) y := by
  simp only [the_dot, the_phase_on, the_phase_conjugate, the_i_on, ite_true, ite_false, Bool.false_eq_true,
    Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul]
  ac_nf; omega
theorem the_time_current_is_antisymmetric (v w : Vec8) :
    the_dot v (the_current_on the_time_gamma w) = - the_dot w (the_current_on the_time_gamma v) := by
  simp only [the_dot, the_current_on, the_turned_gamma_on, the_gamma_on, the_i_on, the_time_gamma, the_turn_of_the_quarter,
    the_box, the_quarter_turn, the_scaled_identity, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
  simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.add_zero,
    Int.zero_add, Int.neg_zero, Int.neg_add]
  ac_nf
theorem the_space_current_is_antisymmetric (v w : Vec8) :
    the_dot v (the_current_on the_first_gamma w) = - the_dot w (the_current_on the_first_gamma v) := by
  simp only [the_dot, the_current_on, the_turned_gamma_on, the_gamma_on, the_i_on, the_time_gamma, the_first_gamma,
    the_turn_of_the_quarter, the_box, the_quarter_turn, the_swap, the_scaled_identity, ite_true, ite_false, Bool.false_eq_true,
    Bool.true_eq_false]
  simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.add_zero,
    Int.zero_add, Int.neg_zero, Int.neg_add]
  ac_nf
theorem the_link_read_backward_turns_over (v w : Vec8) (U : Int × Int) (g : Box4)
    (anti : ∀ x y, the_dot x (the_current_on g y) = - the_dot y (the_current_on g x)) :
    the_hop w (the_phase_conjugate U) v g = - the_hop v U w g := by
  simp only [the_hop]
  rw [the_current_commutes_with_the_phase, the_phase_moves_across_the_dot, anti]
theorem the_gauged_hop (v w : Vec8) (U gs gn : Int × Int) (g : Box4)
    (hs : the_phase_norm gs = 1) (hn : the_phase_norm gn = 1) :
    the_hop (the_phase_on gs v) (the_phase_product (the_phase_product gs U) (the_phase_conjugate gn)) (the_phase_on gn w) g
      = the_hop v U w g := by
  simp only [the_hop]
  rw [the_carried_phase _ _ _ _ hn, the_current_commutes_with_the_phase, the_dot_of_two_phases, hs, Int.one_mul]
def the_dirac_action {n : Nat} (U : Bool → Fin (n+1) → Fin (n+1) → Int × Int) (ψ : Fin (n+1) → Fin (n+1) → Vec8) (m : Int) : Int :=
  the_sum ((List.finRange (n+1)).map fun i => the_sum ((List.finRange (n+1)).map fun j =>
    m * the_dot (ψ i j) (ψ i j) + the_hop (ψ i j) (U false i j) (ψ (i+1) j) the_time_gamma
      + the_hop (ψ i j) (U true i j) (ψ i (j+1)) the_first_gamma))
def the_gauged_links {n : Nat} (U : Bool → Fin (n+1) → Fin (n+1) → Int × Int) (g : Fin (n+1) → Fin (n+1) → Int × Int) :
    Bool → Fin (n+1) → Fin (n+1) → Int × Int := fun d i j =>
  the_phase_product (the_phase_product (g i j) (U d i j)) (the_phase_conjugate (if d then g i (j+1) else g (i+1) j))
def the_gauged_spinors {n : Nat} (ψ : Fin (n+1) → Fin (n+1) → Vec8) (g : Fin (n+1) → Fin (n+1) → Int × Int) :
    Fin (n+1) → Fin (n+1) → Vec8 := fun i j => the_phase_on (g i j) (ψ i j)
theorem the_dirac_action_is_gauge_invariant {n : Nat} (U : Bool → Fin (n+1) → Fin (n+1) → Int × Int)
    (ψ : Fin (n+1) → Fin (n+1) → Vec8) (m : Int) (g : Fin (n+1) → Fin (n+1) → Int × Int) (unit : ∀ i j, the_phase_norm (g i j) = 1) :
    the_dirac_action (the_gauged_links U g) (the_gauged_spinors ψ g) m = the_dirac_action U ψ m := by
  simp only [the_dirac_action, the_gauged_links, the_gauged_spinors, if_true, if_false, Bool.false_eq_true,
    the_gauged_hop _ _ _ _ _ _ (unit _ _) (unit _ _), the_dot_of_two_phases, unit, Int.one_mul]
--#print axioms the_turned_gamma_is_the_complex_gamma
--#print axioms the_phases_compose
--#print axioms the_gamma_commutes_with_the_phase
--#print axioms the_dot_of_two_phases
--#print axioms the_gauged_hop
--#print axioms the_current_commutes_with_the_phase
--#print axioms the_time_current_is_antisymmetric
--#print axioms the_space_current_is_antisymmetric
--#print axioms the_link_read_backward_turns_over
--#print axioms the_dirac_action_is_gauge_invariant
--| THE WHOLE ACTION.  A phase is a turn with one imaginary part: written as a turn, its products and conjugates are the turns'
--| own, and its length is the turn's length.  So the phases on the links are a torus of turns, and a square of phases reads
--| the square of its turned part.  Weigh the squares by a whole number β and add the train line: the whole action of light and
--| matter on the torus, and it is gauge invariant under a phase of length one at every station, at every size.  β is left
--| free.  What it is, one over the square of the coupling, and that the device's reading fixes it, is not written here.
def the_phase_as_turns (z : Int × Int) : Turns := (z.1, 0, z.2, 0)
theorem the_phase_product_is_the_turns_product (z w : Int × Int) :
    the_phase_as_turns (the_phase_product z w) = the_turns_product (the_phase_as_turns z) (the_phase_as_turns w) := by
  simp only [the_phase_as_turns, the_phase_product, the_turns_product, Int.mul_zero, Int.zero_mul, Int.sub_zero,
    Int.add_zero]
theorem the_phase_conjugate_is_the_turns_conjugate (z : Int × Int) :
    the_phase_as_turns (the_phase_conjugate z) = the_turns_conjugate (the_phase_as_turns z) := by
  simp only [the_phase_as_turns, the_phase_conjugate, the_turns_conjugate, Int.neg_zero]
theorem the_phase_norm_is_the_turns_norm (z : Int × Int) :
    the_turns_norm (the_phase_as_turns z) = the_phase_norm z := by
  simp only [the_turns_norm, the_phase_as_turns, the_phase_norm, Int.mul_zero, Int.add_zero]
def the_phase_torus {n : Nat} (U : Bool → Fin (n+1) → Fin (n+1) → Int × Int) : Torus n :=
  fun d i j => the_phase_as_turns (U d i j)
theorem the_phase_torus_of_the_gauged_links {n : Nat} (U : Bool → Fin (n+1) → Fin (n+1) → Int × Int)
    (g : Fin (n+1) → Fin (n+1) → Int × Int) :
    the_phase_torus (the_gauged_links U g) = the_gauged_torus (the_phase_torus U) (fun i j => the_phase_as_turns (g i j)) := by
  funext d i j
  cases d <;> simp only [the_phase_torus, the_gauged_links, the_gauged_torus, the_phase_product_is_the_turns_product,
    the_phase_conjugate_is_the_turns_conjugate, if_true, if_false, Bool.false_eq_true]
def the_whole_action {n : Nat} (β : Int) (U : Bool → Fin (n+1) → Fin (n+1) → Int × Int) (ψ : Fin (n+1) → Fin (n+1) → Vec8)
    (m : Int) : Int :=
  β * the_torus_action (the_phase_torus U) + the_dirac_action U ψ m
theorem the_whole_action_is_gauge_invariant {n : Nat} (β : Int) (U : Bool → Fin (n+1) → Fin (n+1) → Int × Int)
    (ψ : Fin (n+1) → Fin (n+1) → Vec8) (m : Int) (g : Fin (n+1) → Fin (n+1) → Int × Int)
    (unit : ∀ i j, the_phase_norm (g i j) = 1) :
    the_whole_action β (the_gauged_links U g) (the_gauged_spinors ψ g) m = the_whole_action β U ψ m := by
  have unit' : ∀ i j, the_turns_norm (the_phase_as_turns (g i j)) = 1 := fun i j => by
    rw [the_phase_norm_is_the_turns_norm]; exact unit i j
  simp only [the_whole_action, the_phase_torus_of_the_gauged_links, every_torus_is_gauge_invariant _ _ unit',
    the_dirac_action_is_gauge_invariant U ψ m g unit]
theorem the_square_of_a_phase_reads_its_turned_part (z : Int × Int) :
    the_turns_action (the_phase_as_turns z) = z.2 * z.2 := by
  simp only [the_turns_action, the_phase_as_turns, Int.mul_zero, Int.zero_add, Int.add_zero]
--#print axioms the_phase_product_is_the_turns_product
--#print axioms the_phase_torus_of_the_gauged_links
--#print axioms the_whole_action_is_gauge_invariant
--#print axioms the_square_of_a_phase_reads_its_turned_part
--| THE DOUBLERS.  Ride a circle of stations with every phase one.  On two stations the line cannot tell uptown from downtown:
--| each link is ridden both ways and turns over, and the line reads nothing for every spinor.  On four, the line's response
--| to any probe is blind to two fields: the field that is the same at every station, and the field that alternates, plus,
--| minus, plus, minus, at every step.  A field that turns a quarter per station is seen.  Two tastes for one line, the one
--| that keeps still and the one that keeps time.  Which taste is the electron's is not written here.
theorem the_phase_one_is_nothing (v : Vec8) : the_phase_on (1, 0) v = v := by
  funext a c e; simp only [the_phase_on, Int.one_mul, Int.zero_mul, Int.add_zero]
def the_line {n : Nat} (ψ : Fin (n+1) → Vec8) (g : Box4) : Int :=
  the_sum ((List.finRange (n+1)).map fun s => the_hop (ψ s) (1, 0) (ψ (s+1)) g)
def the_line_response {n : Nat} (ψ φ : Fin (n+1) → Vec8) (g : Box4) : Int :=
  the_sum ((List.finRange (n+1)).map fun s => the_hop (ψ s) (1, 0) (φ (s+1)) g + the_hop (φ s) (1, 0) (ψ (s+1)) g)
def the_neg (v : Vec8) : Vec8 := fun a c e => - v a c e
theorem two_stations_cannot_tell_uptown_from_downtown (ψ : Fin 2 → Vec8) (g : Box4)
    (anti : ∀ x y, the_dot x (the_current_on g y) = - the_dot y (the_current_on g x)) :
    the_line ψ g = 0 := by
  have h := anti (ψ 0) (ψ 1)
  simp only [the_line]
  rw [show List.finRange 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, the_sum, the_hop, the_phase_one_is_nothing]
  have e0 : (0 : Fin 2) + 1 = 1 := rfl
  have e1 : (1 : Fin 2) + 1 = 0 := rfl
  rw [e0, e1]; omega
theorem the_constant_field_is_a_doubler (χ : Vec8) (φ : Fin 4 → Vec8) (g : Box4)
    (anti : ∀ x y, the_dot x (the_current_on g y) = - the_dot y (the_current_on g x)) :
    the_line_response (fun _ => χ) φ g = 0 := by
  simp only [the_line_response]
  rw [show List.finRange 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, the_sum, the_hop, the_phase_one_is_nothing]
  have e0 : (0 : Fin 4) + 1 = 1 := rfl
  have e1 : (1 : Fin 4) + 1 = 2 := rfl
  have e2 : (2 : Fin 4) + 1 = 3 := rfl
  have e3 : (3 : Fin 4) + 1 = 0 := rfl
  rw [e0, e1, e2, e3, anti (φ 0) χ, anti (φ 1) χ, anti (φ 2) χ, anti (φ 3) χ]
  omega
theorem the_neg_is_a_phase (v : Vec8) : the_neg v = the_phase_on (-1, 0) v := by
  funext a c e; simp only [the_neg, the_phase_on, Int.zero_mul, Int.add_zero]; omega
theorem the_dot_of_a_neg (x y : Vec8) : the_dot (the_neg x) y = - the_dot x y := by
  simp only [the_dot, the_neg, Int.neg_mul]; omega
theorem the_dot_against_a_neg (x y : Vec8) : the_dot x (the_neg y) = - the_dot x y := by
  simp only [the_dot, the_neg, Int.mul_neg]; omega
theorem the_current_of_a_neg (g : Box4) (v : Vec8) : the_current_on g (the_neg v) = the_neg (the_current_on g v) := by
  rw [the_neg_is_a_phase, the_neg_is_a_phase, the_current_commutes_with_the_phase]
def the_alternating_field (χ : Vec8) : Fin 4 → Vec8 := fun s => if s.val % 2 = 0 then χ else the_neg χ
theorem the_alternating_field_is_a_doubler (χ : Vec8) (φ : Fin 4 → Vec8) (g : Box4)
    (anti : ∀ x y, the_dot x (the_current_on g y) = - the_dot y (the_current_on g x)) :
    the_line_response (the_alternating_field χ) φ g = 0 := by
  simp only [the_line_response]
  rw [show List.finRange 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, the_sum, the_hop, the_phase_one_is_nothing]
  have e0 : (0 : Fin 4) + 1 = 1 := rfl
  have e1 : (1 : Fin 4) + 1 = 2 := rfl
  have e2 : (2 : Fin 4) + 1 = 3 := rfl
  have e3 : (3 : Fin 4) + 1 = 0 := rfl
  have a0 : the_alternating_field χ 0 = χ := rfl
  have a1 : the_alternating_field χ 1 = the_neg χ := rfl
  have a2 : the_alternating_field χ 2 = χ := rfl
  have a3 : the_alternating_field χ 3 = the_neg χ := rfl
  rw [e0, e1, e2, e3, a0, a1, a2, a3]
  simp only [the_dot_of_a_neg, the_current_of_a_neg, the_dot_against_a_neg]
  rw [anti (φ 0) χ, anti (φ 1) χ, anti (φ 2) χ, anti (φ 3) χ]
  omega
def the_probe_here : Vec8 := fun a c e => (if a then 3 else 1) + (if c then 5 else 2) * (if e then 7 else -1)
def the_probe_there : Vec8 := fun a c e => (if a then -2 else 4) + (if c then 1 else 6) * (if e then 2 else 3)
def the_quarter_field : Fin 4 → Vec8 := fun s =>
  if s.val = 0 then the_probe_here else if s.val = 1 then the_probe_there else if s.val = 2 then the_neg the_probe_here
  else the_neg the_probe_there
theorem the_quarter_field_is_seen : the_line the_quarter_field the_first_gamma ≠ 0 := by decide
--#print axioms two_stations_cannot_tell_uptown_from_downtown
--#print axioms the_constant_field_is_a_doubler
--#print axioms the_alternating_field_is_a_doubler
--#print axioms the_quarter_field_is_seen
--| WHAT IS LEFT, CLOSED.  The torus with one link turned is not a second solution: vary that link along the quarter turn and
--| the action reads eight one way and nothing the other, so it leans, and no whole number makes it stand still at three.  The
--| gauge needs links of length one, and the device has them: the three turns are each of length one, and turning every site
--| of any torus by the turn of the swap leaves its action alone.  No normalization is handed in.
theorem the_turned_lattice_is_not_stationary :
    ¬ (∀ t : Int, ∃ q, the_turns_lattice_action (the_varied_turns_lattice the_turned_turns_lattice false false false (0, 0, 1, 0) t)
        = the_turns_lattice_action the_turned_turns_lattice + t * t * q) := by
  intro h
  obtain ⟨q, hq⟩ := h 3
  have h3 : the_turns_lattice_action (the_varied_turns_lattice the_turned_turns_lattice false false false (0, 0, 1, 0) 3) = 32 := by decide
  rw [h3, the_turned_turns_lattice_has_action] at hq
  omega
theorem the_turned_lattice_leans_one_way :
    (the_turns_lattice_action (the_varied_turns_lattice the_turned_turns_lattice false false false (0, 0, 1, 0) 1),
     the_turns_lattice_action (the_varied_turns_lattice the_turned_turns_lattice false false false (0, 0, 1, 0) (-1))) = (8, 0) := by decide
theorem the_three_turns_have_length_one :
    (the_turns_norm (0, 1, 0, 0), the_turns_norm (0, 0, 1, 0), the_turns_norm (0, 0, 0, 1)) = (1, 1, 1) := rfl
theorem the_device_supplies_its_own_gauge {n : Nat} (U : Torus n) :
    the_torus_action (the_gauged_torus U (fun _ _ => the_swap_turn)) = the_torus_action U :=
  every_torus_is_gauge_invariant U _ (fun _ _ => rfl)
--#print axioms the_turned_lattice_is_not_stationary
--#print axioms the_turned_lattice_leans_one_way
--#print axioms the_three_turns_have_length_one
--#print axioms the_device_supplies_its_own_gauge
--| TWO WAYS THE CLOCK CANCELS.  The clock's irrational part is the square root of its round trip, ninety.  Any table whose
--| round trip is ninety has the same clock squared, so against the device's table the two clocks cancel and the difference
--| of the growth rates is the difference of the clicks, whole -- the swapped table, clicks five and outlier eighteen, among
--| them.  And the table cancels its own clock against its other root: the two roots add to the trace and multiply to the
--| determinant, thirty-six and two hundred thirty-four, both whole.  The second is the doubler.  Both, of course.
def the_clock_of (b f : Int) : Table := fun x y => if x = y then 0 else if x then f else b
theorem the_device_clock_is_the_clock_of : ∀ x y, the_clock_table x y = the_clock_of 18 5 x y := by
  intro x y; cases x <;> cases y <;> rfl
theorem the_same_round_trip_is_the_same_clock (b f : Int) (h : b * f = 90) (x y : Bool) :
    the_table_product (the_clock_of b f) (the_clock_of b f) x y = the_table_product the_clock_table the_clock_table x y := by
  have e : f * b = 90 := by rw [Int.mul_comm]; exact h
  cases x <;> cases y <;> simp only [the_table_product, the_clock_of, the_clock_table, Bool.true_eq_false, Bool.false_eq_true,
    ite_true, ite_false, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, h, e] <;> rfl
theorem the_swapped_table_shares_the_clock (x y : Bool) :
    the_table_product (the_clock_of 5 18) (the_clock_of 5 18) x y = the_table_product the_clock_table the_clock_table x y :=
  the_same_round_trip_is_the_same_clock 5 18 rfl x y
theorem the_conjugate_roots_are_rational :
    (the_table_trace the_full_table, the_table_determinant the_full_table) = (36, 234) := rfl
--#print axioms the_same_round_trip_is_the_same_clock
--#print axioms the_swapped_table_shares_the_clock
--#print axioms the_conjugate_roots_are_rational
--| THE TORUS AND THE BOOST.  Read the table as a torus: the major radius is the clicks, eighteen; the tube's radius is the
--| clock, the square root of the round trip.  The outer equator is the larger root and the hole is the smaller; they add to
--| the trace and multiply to the determinant, which is the interval, eighteen squared less the round trip.  Fatten the tube to
--| the major radius and the hole closes at the origin -- the speed of light, which the clock never reaches.  A boost keeps
--| away from it: nineteen and two, whose interval is one, multiplies the torus without changing its interval, so the hole
--| shrinks and never shuts.  Written with the round trip as the square of the surd, in whole numbers, no root taken.
def the_round_trip : Int := (the_arm_weight true false : Int) * (the_arm_weight false true : Int)
def the_absurd_product (p q : Int × Int) : Int × Int :=
  (p.1 * q.1 + the_round_trip * p.2 * q.2, p.1 * q.2 + p.2 * q.1)
def the_interval (p : Int × Int) : Int := p.1 * p.1 - the_round_trip * p.2 * p.2
def the_outer_radius : Int × Int := (18, 1)
def the_hole : Int × Int := (18, -1)
def the_boost : Int × Int := (19, 2)
theorem the_round_trip_is_ninety : the_round_trip = 90 := rfl
theorem the_outer_and_the_hole :
    (the_outer_radius.1 + the_hole.1, the_outer_radius.2 + the_hole.2) = (36, 0)
      ∧ the_absurd_product the_outer_radius the_hole = (234, 0) := by decide
theorem the_interval_is_the_determinant :
    the_interval the_outer_radius = the_table_determinant the_full_table := rfl
theorem the_boost_has_unit_interval : the_interval the_boost = 1 := by decide
theorem the_boost_preserves_the_interval (p : Int × Int) :
    the_interval (the_absurd_product p the_boost) = the_interval p := by
  have r : the_round_trip = 90 := rfl
  simp only [the_interval, the_absurd_product, the_boost, r, Int.add_mul, Int.mul_add]
  ac_nf; omega
theorem the_hole_stays_open (p : Int × Int) (h : the_interval p = 234) :
    the_round_trip * p.2 * p.2 < p.1 * p.1 := by
  unfold the_interval at h; omega
theorem the_boosted_torus :
    the_absurd_product the_outer_radius the_boost = (522, 55) ∧ the_interval (522, 55) = 234 := by decide
--#print axioms the_outer_and_the_hole
--#print axioms the_boost_preserves_the_interval
--#print axioms the_hole_stays_open
--#print axioms the_boosted_torus
--| THE SECOND VARIATION ON THE SEAM.  Put a phase on each of the thirty-six cells.  Its first variation is the step across
--| each edge, taken after the cell and before it; its second variation, the seam's thirty-six by thirty-six Laplacian, is the
--| step before less the step after, in each direction -- two first variations, one before and one after, fix the second.  And
--| its frequencies are whole: the plane waves of sixths of a turn, written in whole numbers, are thirty-six independent
--| eigenvectors, and each one's frequency is a whole number from nought to eight.  The FFT of the seam, no cosine taken.
def the_step_after (f : Nat → Nat → Int) (x y : Nat) : Int × Int :=
  (f ((x + 1) % 6) y - f x y, f x ((y + 1) % 6) - f x y)
def the_step_before (f : Nat → Nat → Int) (x y : Nat) : Int × Int :=
  (f x y - f ((x + 5) % 6) y, f x y - f x ((y + 5) % 6))
def the_seam_laplacian (f : Nat → Nat → Int) (x y : Nat) : Int :=
  4 * f x y - f ((x + 1) % 6) y - f ((x + 5) % 6) y - f x ((y + 1) % 6) - f x ((y + 5) % 6)
theorem the_second_variation_is_before_less_after (f : Nat → Nat → Int) (x y : Nat) :
    the_seam_laplacian f x y
      = ((the_step_before f x y).1 - (the_step_after f x y).1) + ((the_step_before f x y).2 - (the_step_after f x y).2) := by
  simp only [the_seam_laplacian, the_step_before, the_step_after]; omega
def the_sixths : List (List Int) :=
  [[2, 2, 2, 2, 2, 2], [2, 1, -1, -2, -1, 1], [0, 1, 1, 0, -1, -1],
   [2, -1, -1, 2, -1, -1], [0, 1, -1, 0, 1, -1], [2, -2, 2, -2, 2, -2]]
def the_frequency : List Int := [0, 1, 1, 3, 3, 4]
def the_mode (a : Nat) (x : Nat) : Int := (the_sixths.getD a []).getD (x % 6) 0
def the_plane_wave (a b : Nat) : Nat → Nat → Int := fun x y => the_mode a x * the_mode b y
theorem the_plane_waves_are_the_frequencies :
    ∀ a < 6, ∀ b < 6, ∀ x < 6, ∀ y < 6,
      the_seam_laplacian (the_plane_wave a b) x y
        = (the_frequency.getD a 0 + the_frequency.getD b 0) * the_plane_wave a b x y := by decide
def the_overlap (a b c d : Nat) : Int :=
  ((List.range 36).map fun i => the_plane_wave a b (i % 6) (i / 6) * the_plane_wave c d (i % 6) (i / 6)).foldl (· + ·) 0
theorem the_plane_waves_are_independent :
    ∀ a < 6, ∀ b < 6, ∀ c < 6, ∀ d < 6, (a = c ∧ b = d) ∨ the_overlap a b c d = 0 := by decide
--#print axioms the_plane_waves_are_independent
--#print axioms the_second_variation_is_before_less_after
--#print axioms the_plane_waves_are_the_frequencies
--| WHERE THE UNDESCRIBABLE DIGITS COME IN.  Strike the arm and the reading is the clicks alone, eighteen times the gain: a
--| fraction, and its digits after the first settle into six that repeat forever, two three oh seven six nine -- a finite
--| record describes every one of them.  Write the arm and the clock comes in as the square root of five times eighteen, and
--| five times eighteen is no square, so the reading is no fraction and its digits never settle into any pattern.  Every digit
--| no finite pattern writes comes in with the five.
def the_struck_numerator : Nat := 18 * 324
def the_struck_denominator : Nat := 5 * 13
def the_struck_remainder (k : Nat) : Nat := the_struck_numerator * 10 ^ k % the_struck_denominator
def the_struck_digit (k : Nat) : Nat := the_struck_numerator * 10 ^ k / the_struck_denominator % 10
theorem the_struck_reading_is_a_fraction :
    (the_struck_numerator, the_struck_denominator) = (5832, 65) := rfl
theorem the_struck_digits_repeat_every_six :
    ∀ k < 36, the_struck_remainder (k + 7) = the_struck_remainder (k + 1)
      ∧ the_struck_digit (k + 8) = the_struck_digit (k + 2) := by decide
theorem the_struck_digits_are_two_three_oh_seven_six_nine :
    (List.range 6).map (fun k => the_struck_digit (k + 2)) = [2, 3, 0, 7, 6, 9] := by decide
theorem the_round_trip_is_not_a_square (n : Nat) : n * n ≠ 5 * 18 := by
  rcases Nat.lt_or_ge n 10 with h | h
  · have : ∀ m < 10, m * m ≠ 90 := by decide
    exact this n h
  · have := Nat.mul_le_mul h h; omega
--#print axioms the_struck_digits_repeat_every_six
--#print axioms the_struck_digits_are_two_three_oh_seven_six_nine
--#print axioms the_round_trip_is_not_a_square
--| THE ZERO, MOVED INTO THE LIMIT.  The slope of a table's polynomial, squared, less four of the polynomial, is four times the
--| round trip: at a root the slope is twice the clock.  Strike the arm and the round trip is nothing: the polynomial is a
--| square, the slope is nothing exactly at the root, and Newton's step there is nothing over nothing.  Off the root the step
--| is half the distance, so the walk arrives only in the limit, though the root is a fraction any record writes.  Write the
--| arm and the slope at the root squares to three hundred sixty: never nothing, and no fraction.  The five takes the nothing
--| out from under the division and puts it at the end of the digits.  The floor this device divides with gives nothing over
--| nothing as nothing: neither a pole nor a refusal, a declaration.
def the_table_polynomial (a r z : Int) : Int := z * z - 2 * a * z + (a * a - r)
def the_table_slope (a z : Int) : Int := 2 * z - 2 * a
theorem the_slope_squared_less_four_of_the_polynomial_is_the_round_trip (a r z : Int) :
    the_table_slope a z * the_table_slope a z - 4 * the_table_polynomial a r z = 4 * r := by
  simp only [the_table_slope, the_table_polynomial, Int.sub_mul, Int.mul_sub, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem struck_the_polynomial_is_a_square (z : Int) :
    the_table_polynomial 18 (0 * 18) z = (z - 18) * (z - 18) ∧ the_table_slope 18 18 = 0 := by
  refine ⟨?_, rfl⟩
  simp only [the_table_polynomial, Int.sub_mul, Int.mul_sub]; omega
theorem struck_the_step_is_half_the_distance (z : Int) :
    2 * the_table_polynomial 18 (0 * 18) z = (z - 18) * the_table_slope 18 z := by
  simp only [the_table_polynomial, the_table_slope, Int.sub_mul, Int.mul_sub]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_slope_at_the_roots_is_twice_the_clock (r : Int) :
    the_root_ring_product r (0, 2) (0, 2) = (4 * r, 0) ∧ the_root_ring_product r (0, -2) (0, -2) = (4 * r, 0) := by
  simp only [the_root_ring_product, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
theorem struck_the_slope_squares_to_nothing_and_written_to_three_hundred_sixty :
    the_root_ring_product (0 * 18) (0, 2) (0, 2) = (0, 0) ∧ the_root_ring_product (5 * 18) (0, 2) (0, 2) = (360, 0) := by decide
theorem the_floor_of_a_division_by_nothing_is_nothing (n : Nat) : n / 0 = 0 ∧ 0 * (n / 0) ≤ n := by
  refine ⟨Nat.div_zero n, ?_⟩; omega
--#print axioms the_slope_squared_less_four_of_the_polynomial_is_the_round_trip
--#print axioms struck_the_polynomial_is_a_square
--#print axioms struck_the_step_is_half_the_distance
--#print axioms the_slope_at_the_roots_is_twice_the_clock
--#print axioms struck_the_slope_squares_to_nothing_and_written_to_three_hundred_sixty
--#print axioms the_floor_of_a_division_by_nothing_is_nothing
--| THE GAP, IN FOUR ARMS.  Give each arm its own weight: true on true, true on false, false on true, false on false.  The
--| square of the distance between the table's two roots is the two stays' difference squared, plus four times the round
--| trip.  Every arm moves it.  It reads the two crossings only through their product, and it scales with the table, so four
--| arms carry it through two numbers.  With no arm negative it closes only when the stays are level and a crossing is
--| struck.  On the counts it is three hundred sixty: the slope at the root, squared.  The gap is what Newton divides by.
def the_table_of_four_arms (tt tf ft ff : Int) : Table := fun x y => if x then (if y then tt else tf) else (if y then ft else ff)
def the_gap_squared (A : Table) : Int := the_table_trace A * the_table_trace A - 4 * the_table_determinant A
theorem the_four_arms_are_the_table (x y : Bool) : the_table_of_four_arms 18 5 18 18 x y = the_full_table x y := by
  cases x <;> cases y <;> rfl
theorem the_gap_squared_in_four_arms (tt tf ft ff : Int) :
    the_gap_squared (the_table_of_four_arms tt tf ft ff) = (tt - ff) * (tt - ff) + 4 * (tf * ft) := by
  simp only [the_gap_squared, the_table_trace, the_table_determinant, the_table_of_four_arms, ite_true, ite_false,
    Bool.false_eq_true, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_counted_gap_squared : the_gap_squared the_full_table = 360 := rfl
theorem each_arm_moves_the_gap :
    the_gap_squared (the_table_of_four_arms 19 5 18 18) = 361 ∧ the_gap_squared (the_table_of_four_arms 18 6 18 18) = 432
      ∧ the_gap_squared (the_table_of_four_arms 18 5 19 18) = 380 ∧ the_gap_squared (the_table_of_four_arms 18 5 18 19) = 361 := by
  decide
theorem the_gap_closes_only_level_and_struck (tt tf ft ff : Int) (hb : 0 ≤ tf) (hf : 0 ≤ ft)
    (h : the_gap_squared (the_table_of_four_arms tt tf ft ff) = 0) : tt = ff ∧ tf * ft = 0 := by
  rw [the_gap_squared_in_four_arms] at h
  have h1 := a_square_is_never_negative (tt - ff)
  have h2 := Int.mul_nonneg hb hf
  have h3 : (tt - ff) * (tt - ff) = 0 := by omega
  have h4 : tt - ff = 0 := by
    rcases Int.mul_eq_zero.mp h3 with h | h <;> exact h
  constructor <;> omega
theorem the_gap_reads_the_crossings_through_the_round_trip (tt ff b f b' f' : Int) (h : b * f = b' * f') :
    the_gap_squared (the_table_of_four_arms tt b f ff) = the_gap_squared (the_table_of_four_arms tt b' f' ff) := by
  rw [the_gap_squared_in_four_arms, the_gap_squared_in_four_arms, h]
theorem the_gap_scales_with_the_table (t tt tf ft ff : Int) :
    the_gap_squared (the_table_of_four_arms (t * tt) (t * tf) (t * ft) (t * ff))
      = (t * t) * the_gap_squared (the_table_of_four_arms tt tf ft ff) := by
  rw [the_gap_squared_in_four_arms, the_gap_squared_in_four_arms]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  ac_nf
--#print axioms the_four_arms_are_the_table
--#print axioms the_gap_squared_in_four_arms
--#print axioms the_counted_gap_squared
--#print axioms each_arm_moves_the_gap
--#print axioms the_gap_closes_only_level_and_struck
--#print axioms the_gap_reads_the_crossings_through_the_round_trip
--#print axioms the_gap_scales_with_the_table
--| THE GAP, AS A CONE.  The gap squared is two squares less one: the stays' difference, the crossings' sum, less the
--| crossings' difference.  So where it is nothing is a cone, and with no crossing negative only the cone's tip is reached.
--| The stays cannot narrow the gap below the round trip: the device, level, sits at the least.  And there the gap squared
--| over the trace squared is five over eighteen: the same five over eighteen the closing quartic factors by.
theorem the_gap_is_two_squares_less_one (tt tf ft ff : Int) :
    the_gap_squared (the_table_of_four_arms tt tf ft ff)
      = (tt - ff) * (tt - ff) + (tf + ft) * (tf + ft) - (tf - ft) * (tf - ft) := by
  rw [the_gap_squared_in_four_arms]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_stays_cannot_narrow_the_gap (tt tf ft ff : Int) :
    4 * (tf * ft) ≤ the_gap_squared (the_table_of_four_arms tt tf ft ff) := by
  rw [the_gap_squared_in_four_arms]
  have h := a_square_is_never_negative (tt - ff)
  omega
theorem the_device_sits_at_five_eighteenths :
    18 * the_gap_squared the_full_table = 5 * (the_table_trace the_full_table * the_table_trace the_full_table) := rfl
--#print axioms the_gap_is_two_squares_less_one
--#print axioms the_stays_cannot_narrow_the_gap
--#print axioms the_device_sits_at_five_eighteenths
--| SIXTEEN READINGS OF THE ARMS.  Four arms, and each clicks or does not: sixteen ways to read them, each weighed by the one rule,
--| thirteen for a click and the frame of five.  The device is one of the sixteen, the arm true on false unclicked.  Five have
--| a gap: the device and its converse, equality, and, and neither.  Six have none, and they are exactly the six that
--| ignore a coin: always, never, the first coin, the second, and their noes.  Five go under, a root below nothing.  The
--| converse always has the same gap.  Read as equality the roots are twenty-three and thirteen.
def the_weight_of_an_arm_that (clicks : Bool) : Int :=
  ((if clicks then readers_experience.bent_card else 0) + the_dimensions_of_universe : Nat)
def the_table_read_as (tt tf ft ff : Bool) : Table :=
  the_table_of_four_arms (the_weight_of_an_arm_that tt) (the_weight_of_an_arm_that tf)
    (the_weight_of_an_arm_that ft) (the_weight_of_an_arm_that ff)
def the_sixteen : List (Bool × Bool × Bool × Bool) :=
  [true, false].flatMap fun tt => [true, false].flatMap fun tf => [true, false].flatMap fun ft =>
    [true, false].map fun ff => (tt, tf, ft, ff)
def the_arms_read_as (i : Bool × Bool × Bool × Bool) : Table := the_table_read_as i.1 i.2.1 i.2.2.1 i.2.2.2
theorem the_device_is_one_of_the_sixteen (x y : Bool) :
    the_table_read_as true false true true x y = the_full_table x y := by
  cases x <;> cases y <;> rfl
theorem there_are_sixteen : the_sixteen.length = 16 := rfl
theorem five_have_a_gap_six_have_none_five_go_under :
    (the_sixteen.filter fun i => decide (0 < the_table_determinant (the_arms_read_as i))).length = 5
      ∧ (the_sixteen.filter fun i => decide (the_table_determinant (the_arms_read_as i) = 0)).length = 6
      ∧ (the_sixteen.filter fun i => decide (the_table_determinant (the_arms_read_as i) < 0)).length = 5 := by decide
theorem no_gap_exactly_when_a_coin_is_ignored :
    ∀ tt tf ft ff : Bool, the_table_determinant (the_table_read_as tt tf ft ff) = 0
      ↔ ((tt = tf ∧ ft = ff) ∨ (tt = ft ∧ tf = ff)) := by decide
theorem the_five_with_a_gap :
    (the_sixteen.filter fun i => decide (0 < the_table_determinant (the_arms_read_as i)))
      = [(true, true, false, true), (true, false, true, true), (true, false, false, true),
         (true, false, false, false), (false, false, false, true)] := by decide
theorem the_converse_has_the_same_gap :
    ∀ tt tf ft ff : Bool, the_gap_squared (the_table_read_as tt tf ft ff) = the_gap_squared (the_table_read_as tt ft tf ff) := by
  decide
theorem equality_reads_twenty_three_and_thirteen :
    the_table_trace (the_table_read_as true false false true) = 23 + 13
      ∧ the_table_determinant (the_table_read_as true false false true) = 23 * 13
      ∧ the_table_determinant (the_table_read_as true false false false) = 5 * 13
      ∧ the_table_determinant (the_table_read_as false false false true) = 5 * 13 := by decide
theorem the_sixteen_gaps :
    (the_sixteen.map fun i => the_gap_squared (the_arms_read_as i))
      = [1296, 1465, 360, 529, 360, 529, 100, 269, 1465, 1296, 529, 360, 529, 360, 269, 100] := by decide
--#print axioms the_device_is_one_of_the_sixteen
--#print axioms there_are_sixteen
--#print axioms five_have_a_gap_six_have_none_five_go_under
--#print axioms no_gap_exactly_when_a_coin_is_ignored
--#print axioms the_five_with_a_gap
--#print axioms the_converse_has_the_same_gap
--#print axioms equality_reads_twenty_three_and_thirteen
--#print axioms the_sixteen_gaps
--| SIXTEEN INTERPRETATIONS, EIGHT READINGS.  Those sixteen are every way the arms can click.  The device's own sixteen are
--| Cook's: the step is two clauses, and each clause is read under one of the four signatures.  Four times four.  But west and
--| east turn only at every fourth slot, and the second clause sits in slots two and three, where west reads as negated and
--| east as euclidean.  So the sixteen are eight, each twice.  The eight read: either, different, different, not both, the
--| first, not the second, the second, not the first.  Seven, since different comes both ways round.  Four ignore a coin and
--| four go under: none of the eight has a gap, and neither the click table's reading nor equality is among them.  The step
--| the formula checks and the table the walks count are not yet one relation.  The obligation noted above, made exact.
def the_signatures : List Signature := [.euclidean, .negated, .west, .east]
def a_signature_for_each_clause (first second : Signature) : Schedule := fun k => if k / 2 == 0 then first else second
def the_sixteen_schedules : List (Signature × Signature) :=
  the_signatures.flatMap fun first => the_signatures.map fun second => (first, second)
def the_row_under (s : Signature × Signature) : List Bool := xorRow (a_signature_for_each_clause s.1 s.2)
def the_eight_schedules : List (Signature × Signature) :=
  the_signatures.flatMap fun first => [Signature.euclidean, Signature.negated].map fun second => (first, second)
theorem there_are_sixteen_schedules : the_sixteen_schedules.length = 16 := rfl
theorem on_the_second_clause_west_is_negated_and_east_is_euclidean :
    the_signatures.all (fun first =>
      the_row_under (first, .west) == the_row_under (first, .negated)
        && the_row_under (first, .east) == the_row_under (first, .euclidean)) = true := by decide
theorem the_eight_readings :
    the_eight_schedules.map the_row_under
      = [[true, true, true, false], [false, true, true, false], [false, true, true, false], [false, true, true, true],
         [true, true, false, false], [false, true, false, true], [true, false, true, false], [false, false, true, true]] := by
  decide
theorem the_difference_is_reached_both_ways :
    the_row_under (.euclidean, .negated) = xorTarget ∧ the_row_under (.negated, .euclidean) = xorTarget := by decide
theorem the_eight_are_seven : ((the_eight_schedules.map the_row_under).eraseDups).length = 7 := by decide
def the_table_of_a_row (r : List Bool) : Table :=
  the_table_read_as (r.getD 0 false) (r.getD 1 false) (r.getD 2 false) (r.getD 3 false)
theorem none_of_the_eight_has_a_gap :
    (the_eight_schedules.map the_row_under).all (fun r => decide (the_table_determinant (the_table_of_a_row r) ≤ 0)) = true
      ∧ ((the_eight_schedules.map the_row_under).filter fun r => decide (the_table_determinant (the_table_of_a_row r) = 0)).length = 4 := by
  decide
theorem the_click_table_is_not_among_the_eight :
    (the_eight_schedules.map the_row_under).contains [true, false, true, true] = false
      ∧ (the_eight_schedules.map the_row_under).contains [true, false, false, true] = false := by decide
--#print axioms there_are_sixteen_schedules
--#print axioms on_the_second_clause_west_is_negated_and_east_is_euclidean
--#print axioms the_eight_readings
--#print axioms the_difference_is_reached_both_ways
--#print axioms the_eight_are_seven
--#print axioms none_of_the_eight_has_a_gap
--#print axioms the_click_table_is_not_among_the_eight
--| THE COMPARISON, READ BY GALERKIN.  Four arms, four readings square to one another: the same, the sign, the different, and
--| the quarter turn.  Twice any table is so much of each: the stays' sum of the same, their difference of the sign, the
--| crossings' sum of the different, their difference of the turn.  Twice the device's table is thirty-six of the same,
--| twenty-three of the different and thirteen of the turn.  The step the formula checks is the different: it reads no turn
--| at all.  The table reads thirteen of it, the bent card.  Take from the table everything the step can write and what is
--| left is the turn, thirteen of it, square to all the rest.  That is Galerkin: the residual is square to the test space.
--| The comparison between the machine's step and the table is the one-way part.  And the gap squared is the different
--| squared less the turn squared.  The obligation above is not closed by this; it is measured.
def the_table_dot (A B : Table) : Int :=
  A true true * B true true + A true false * B true false + A false true * B false true + A false false * B false false
def the_four_readings : List Table := [the_scaled_identity 1, the_sign_table, the_swap, the_quarter_turn]
theorem the_four_readings_are_square_to_each_other :
    (the_four_readings.map fun A => the_four_readings.map fun B => the_table_dot A B)
      = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]] := by decide
theorem twice_any_table_in_the_four_readings (tt tf ft ff : Int) (x y : Bool) :
    2 * the_table_of_four_arms tt tf ft ff x y
      = (tt + ff) * the_scaled_identity 1 x y + (tt - ff) * the_sign_table x y
        + (tf + ft) * the_swap x y + (ft - tf) * the_quarter_turn x y := by
  cases x <;> cases y <;>
    simp only [the_table_of_four_arms, the_scaled_identity, the_sign_table, the_coin_sign, the_swap, the_quarter_turn,
      ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true] <;> omega
theorem twice_the_table_is_the_same_the_different_and_the_turn (x y : Bool) :
    2 * the_full_table x y
      = 36 * the_scaled_identity 1 x y + 23 * the_swap x y + 13 * the_quarter_turn x y := by
  cases x <;> cases y <;> rfl
def the_step_table : Table := the_table_of_a_row xorTarget
theorem the_step_reads_no_turn_and_the_table_reads_thirteen :
    the_table_dot the_step_table the_quarter_turn = 0
      ∧ the_table_dot the_full_table the_quarter_turn = (readers_experience.bent_card : Int)
      ∧ the_table_dot the_full_table the_swap = 23 ∧ the_table_dot the_step_table the_swap = 36 := by decide
def the_table_less_what_the_step_can_write : Table :=
  fun x y => 2 * the_full_table x y - (36 * the_scaled_identity 1 x y + 23 * the_swap x y)
theorem the_residual_is_the_turn_and_is_square_to_the_rest :
    (∀ x y, the_table_less_what_the_step_can_write x y = 13 * the_quarter_turn x y)
      ∧ the_table_dot the_table_less_what_the_step_can_write (the_scaled_identity 1) = 0
      ∧ the_table_dot the_table_less_what_the_step_can_write the_swap = 0
      ∧ the_table_dot the_table_less_what_the_step_can_write the_sign_table = 0 := by decide
theorem the_gap_is_the_different_squared_less_the_turn_squared :
    the_gap_squared the_full_table = 23 * 23 - 13 * 13 := rfl
--#print axioms the_four_readings_are_square_to_each_other
--#print axioms twice_any_table_in_the_four_readings
--#print axioms twice_the_table_is_the_same_the_different_and_the_turn
--#print axioms the_step_reads_no_turn_and_the_table_reads_thirteen
--#print axioms the_residual_is_the_turn_and_is_square_to_the_rest
--#print axioms the_gap_is_the_different_squared_less_the_turn_squared
--| THE PROCESS.  What the step can write has a gap of its own, the crossings' sum: twenty-three.  The table's gap, the turn
--| and that one close a triangle: twenty-three squared is the gap squared and thirteen squared.  The trial space takes the
--| crossings' middle by adding; the table takes it by multiplying; the turn is the difference between the two middles.
--| The crank's quadratic has the gap squared for its discriminant, so the crank is taking the root of the gap.  Start that
--| step at the trial gap and what is left is the turn squared; one turn of the crank squares what is left, and again, and
--| again: thirteen squared, thirteen to the fourth.  Never nothing.  The crank the device runs starts elsewhere.
theorem the_trial_gap_the_gap_and_the_turn_close_a_triangle (tt tf ft : Int) :
    (tf + ft) * (tf + ft) = the_gap_squared (the_table_of_four_arms tt tf ft tt) + (ft - tf) * (ft - tf) := by
  rw [the_gap_squared_in_four_arms]
  simp only [Int.sub_self, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.zero_mul]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem twenty_three_squared_is_the_gap_and_thirteen_squared :
    (23 : Int) * 23 = the_gap_squared the_full_table + 13 * 13 := rfl
theorem the_cranks_discriminant_is_the_gap :
    ((the_trace_of_truth_in_the_device * the_trace_of_truth_in_the_device
        - 4 * an_exact_polynomial_description * the_number_of_symbols_that_must_be_written_to_express_this : Nat) : Int)
      = the_gap_squared the_full_table := by decide
theorem one_turn_of_the_crank_squares_what_is_left (x c : Int) :
    (x * x + c) * (x * x + c) - c * ((2 * x) * (2 * x)) = (x * x - c) * (x * x - c) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem from_the_trial_gap_the_turn_is_squared :
    (889 : Int) = 23 * 23 + 360 ∧ (46 : Int) = 2 * 23
      ∧ (889 : Int) * 889 - 360 * (46 * 46) = (13 * 13) * (13 * 13) := by decide
theorem the_turn_is_never_spent (n : Nat) : 0 < 13 ^ n := Nat.pow_pos (by decide)
theorem the_crank_starts_elsewhere : the_meaningless_symbols = (530, 324) ∧ 530 * 26 ≠ 59 * 324 := by decide
--#print axioms the_trial_gap_the_gap_and_the_turn_close_a_triangle
--#print axioms twenty_three_squared_is_the_gap_and_thirteen_squared
--#print axioms the_cranks_discriminant_is_the_gap
--#print axioms one_turn_of_the_crank_squares_what_is_left
--#print axioms from_the_trial_gap_the_turn_is_squared
--#print axioms the_turn_is_never_spent
--#print axioms the_crank_starts_elsewhere
--| THE REVERSAL, AND TWO CLOCKS.  The author's, 16 November 2026: the reversal is that the reading has no meaning, T = F.
--| Every number is every other exactly when true is false.  No axiom of the continuum stands behind the reading: only
--| that true is not false.  And: one step is one click is the clock of T T T T T, a one-spin interpretation, the nowtrino
--| detector; the naotrino detector is the clock T F T F T F.  The still clock clicks at every step.  The alternating clock
--| clicks at every other step, for the arm true on false is the one that cannot click.  Two steps to the click: two spins.
theorem the_reading_has_no_meaning_exactly_when_true_is_false :
    (∀ a b : Nat, a = b) ↔ true = false := by
  constructor
  · intro h; exact absurd (h 0 1) (by decide)
  · intro h; exact absurd h (by decide)
def the_clicks_after (a : Bool) : List Bool → Nat
  | [] => 0
  | b :: rest => (if do_these_click? a b then 1 else 0) + the_clicks_after b rest
def the_still_steps : Nat → List Bool
  | 0 => []
  | n + 1 => true :: the_still_steps n
def the_alternating_steps : Nat → List Bool
  | 0 => []
  | n + 1 => false :: true :: the_alternating_steps n
theorem the_still_clock_clicks_at_every_step (n : Nat) :
    the_clicks_after true (the_still_steps n) = n ∧ (the_still_steps n).length = n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h : do_these_click? true true = true := rfl
    refine ⟨?_, ?_⟩
    · simp only [the_still_steps, the_clicks_after, h, ↓reduceIte, ih1]; omega
    · simp only [the_still_steps, List.length_cons, ih2]
theorem the_alternating_clock_clicks_at_every_other_step (n : Nat) :
    the_clicks_after true (the_alternating_steps n) = n ∧ (the_alternating_steps n).length = 2 * n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h1 : do_these_click? true false = false := rfl
    have h2 : do_these_click? false true = true := rfl
    refine ⟨?_, ?_⟩
    · simp only [the_alternating_steps, the_clicks_after, h1, h2, Bool.false_eq_true, ↓reduceIte, ih1]; omega
    · simp only [the_alternating_steps, List.length_cons, ih2]; omega
--#print axioms the_reading_has_no_meaning_exactly_when_true_is_false
--#print axioms the_still_clock_clicks_at_every_step
--#print axioms the_alternating_clock_clicks_at_every_other_step
--| THE ARMS ARE THE FOUR MODELS.  The author's, 16 November 2026: true on true is gravity, true on false is Schroedinger,
--| false on true is Maxwell and Dirac, false on false is Navier and Stokes.  As the device has it: Schroedinger is the one
--| arm that does not click, the false implied by the other three, and it is hiding entropy.  The other three each carry
--| thirteen it does not.  The stays are gravity and the fluid, and they are level: the sign's share is nothing.  The
--| crossings are the two quantum models, and the gap is theirs alone: four times the one by the other.  Their sum is the
--| different, twenty-three; their difference is the turn, thirteen.  On the alternating clock every other mark is written
--| and not clicked, and those are Schroedinger's: a record that lengthens with no click to show for it.
theorem schrodinger_is_the_one_arm_that_does_not_click :
    ∀ a b : Bool, do_these_click? a b = false ↔ (a = true ∧ b = false) := by decide
theorem the_false_is_implied_by_the_other_three :
    do_these_click? true true = true ∧ do_these_click? false true = true
      ∧ do_these_click? false false = true
      ∧ (the_arm_weight true true + the_arm_weight false true + the_arm_weight false false
          - (the_arm_weight true false + the_arm_weight true false + the_arm_weight true false)
            = 3 * readers_experience.bent_card) := by decide
theorem gravity_and_the_fluid_are_level :
    the_arm_weight true true = the_arm_weight false false
      ∧ the_table_dot the_full_table the_sign_table = 0 := by decide
theorem the_gap_is_carried_by_schrodinger_and_maxwell_dirac :
    the_gap_squared the_full_table = 4 * ((the_arm_weight true false : Int) * (the_arm_weight false true : Int))
      ∧ (the_arm_weight true false + the_arm_weight false true : Nat) = 23
      ∧ (the_arm_weight false true : Int) - (the_arm_weight true false : Int) = (readers_experience.bent_card : Int) := by
  decide
theorem the_marks_without_a_click_are_schrodingers (n : Nat) :
    (the_alternating_steps n).length - the_clicks_after true (the_alternating_steps n) = n := by
  have h := the_alternating_clock_clicks_at_every_other_step n
  omega
--#print axioms schrodinger_is_the_one_arm_that_does_not_click
--#print axioms the_false_is_implied_by_the_other_three
--#print axioms gravity_and_the_fluid_are_level
--#print axioms the_gap_is_carried_by_schrodinger_and_maxwell_dirac
--#print axioms the_marks_without_a_click_are_schrodingers
--| THE COMMUTATORS AND THE ARMS, PLANE FOR PLANE.  Four pairs do not commute, and the author paired them with the four
--| models days before the arms were.  The orientations, which are gravity, bracket onto the stays, where gravity's arm is.
--| The sign and the clock, which are Schroedinger, bracket onto the crossings, where Schroedinger's arm is.  The two orders,
--| which are the flow, bracket onto the stays, where the fluid's arm is.  The fourth is no table: it is the comparison with
--| the world.  So the two pairings choose the same halves, one way in three.  But no bracket singles out an arm: each lies
--| on both arms of its half, so which model has which arm within a half is the author's word and nothing more.
def the_order_that_goes_one_way : Table := fun a b => if a = false ∧ b = true then 1 else 0
theorem the_orientations_bracket_onto_the_stays :
    ∀ a b : Bool, the_table_bracket the_clock_table the_other_clock a b = -299 * the_sign_table a b := by decide
theorem the_sign_and_the_clock_bracket_onto_the_crossings :
    (∀ a : Bool, the_table_bracket the_sign_table the_clock_table a a = 0)
      ∧ the_table_bracket the_sign_table the_clock_table true false = 2 * (the_arm_weight true false : Int)
      ∧ the_table_bracket the_sign_table the_clock_table false true = -(2 * (the_arm_weight false true : Int)) := by decide
theorem the_two_orders_bracket_onto_the_stays :
    ∀ a b : Bool, the_table_bracket the_quarter_turn the_order_that_goes_one_way a b = - the_sign_table a b := by decide
theorem the_commutators_and_the_arms_agree_plane_for_plane :
    (∀ a : Bool, the_table_bracket the_clock_table the_other_clock a (!a) = 0)
      ∧ (∀ a : Bool, the_table_bracket the_sign_table the_clock_table a a = 0)
      ∧ (∀ a : Bool, the_table_bracket the_quarter_turn the_order_that_goes_one_way a (!a) = 0) := by decide
theorem no_commutator_singles_out_an_arm :
    the_table_bracket the_clock_table the_other_clock true true = - the_table_bracket the_clock_table the_other_clock false false
      ∧ the_table_bracket the_clock_table the_other_clock true true ≠ 0
      ∧ the_table_bracket the_quarter_turn the_order_that_goes_one_way true true
          = - the_table_bracket the_quarter_turn the_order_that_goes_one_way false false
      ∧ the_table_bracket the_quarter_turn the_order_that_goes_one_way true true ≠ 0
      ∧ the_table_bracket the_sign_table the_clock_table true false ≠ 0
      ∧ the_table_bracket the_sign_table the_clock_table false true ≠ 0 := by decide
--#print axioms the_orientations_bracket_onto_the_stays
--#print axioms the_sign_and_the_clock_bracket_onto_the_crossings
--#print axioms the_two_orders_bracket_onto_the_stays
--#print axioms the_commutators_and_the_arms_agree_plane_for_plane
--#print axioms no_commutator_singles_out_an_arm
--| THE TWO ROUTES AGREE.  The crank on the device's quadratic is the crank on the root of the gap, the same step in other
--| clothes.  A turn of it, written as one whole number over another, squares what is left over: so it never goes below
--| the root; it comes down; and what is left, measured against its own square, is a quarter of what was, or less.  The
--| halving keeps the root between its walls and halves its width.  And the crank is never below the halving's low wall.
--| So the two routes close on one number: one from above, by quarters; one from both sides, by halves.
--| DENSITY, AND WHICH WAY UP.  The author's: the density is the definition of the ratios, and variance is which is the top
--| and which the bottom.  Between two marks there is a third; between two ratios there is a third, their tops added over
--| their bottoms added.  Turn a ratio over and the comparison turns over, on the very same cross product.
theorem the_cranks_quadratic_is_the_root_of_the_gap (x : Int) :
    13 * ((36 + x) * (36 + x)) - 36 * 26 * (36 + x) + 18 * (26 * 26) = 13 * (x * x - 360) := by
  simp only [Int.mul_sub, Int.add_mul, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem a_turn_of_the_crank_squares_what_is_left_over (c P Q : Int) :
    (P * P + c * (Q * Q)) * (P * P + c * (Q * Q)) - c * ((2 * P * Q) * (2 * P * Q))
      = (P * P - c * (Q * Q)) * (P * P - c * (Q * Q)) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem a_turn_of_the_crank_stays_above (c P Q : Int) :
    0 ≤ (P * P + c * (Q * Q)) * (P * P + c * (Q * Q)) - c * ((2 * P * Q) * (2 * P * Q)) := by
  rw [a_turn_of_the_crank_squares_what_is_left_over]; exact a_square_is_never_negative _
theorem a_turn_of_the_crank_comes_down (c P Q : Nat) (h : c * (Q * Q) ≤ P * P) :
    (P * P + c * (Q * Q)) * Q ≤ P * (2 * P * Q) := by
  have h2 := Nat.mul_le_mul_right Q h
  simp only [Nat.add_mul] at *
  have e : P * (2 * P * Q) = P * P * Q + P * P * Q := by
    simp only [Nat.mul_assoc, Nat.two_mul, Nat.mul_add, Nat.add_mul]
  omega
theorem a_turn_of_the_crank_quarters_what_is_left (c P Q : Nat) :
    (P * P - c * (Q * Q)) * (P * P - c * (Q * Q)) * (4 * (Q * Q))
      ≤ (P * P - c * (Q * Q)) * ((2 * P * Q) * (2 * P * Q)) := by
  have e1 : (2 * P * Q) * (2 * P * Q) = (2 * 2) * ((P * P) * (Q * Q)) := by ac_rfl
  have e2 : (P * P) * (4 * (Q * Q)) = 4 * ((P * P) * (Q * Q)) := by ac_rfl
  have h : (P * P - c * (Q * Q)) * (P * P - c * (Q * Q)) ≤ (P * P - c * (Q * Q)) * (P * P) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 := Nat.mul_le_mul_right (4 * (Q * Q)) h
  rw [Nat.mul_assoc (P * P - c * (Q * Q)) (P * P) (4 * (Q * Q)), e2] at h2
  rw [e1]
  exact h2
theorem the_halving_keeps_the_root_and_halves_the_width (c lo hi D : Nat)
    (h1 : lo * lo ≤ c * (D * D)) (h2 : c * (D * D) ≤ hi * hi) :
    (2 * lo) * (2 * lo) ≤ c * ((2 * D) * (2 * D)) ∧ c * ((2 * D) * (2 * D)) ≤ (2 * hi) * (2 * hi)
      ∧ (lo + hi) - 2 * lo = hi - lo ∧ 2 * hi - (lo + hi) = hi - lo := by
  have e1 : (2 * lo) * (2 * lo) = 4 * (lo * lo) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm lo 2]; omega
  have e2 : (2 * hi) * (2 * hi) = 4 * (hi * hi) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm hi 2]; omega
  have e3 : c * ((2 * D) * (2 * D)) = 4 * (c * (D * D)) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm D 2, Nat.mul_left_comm c 2]; omega
  rw [e1, e2, e3]
  refine ⟨by omega, by omega, by omega, by omega⟩
theorem the_crank_is_never_below_the_low_wall (c lo D P Q : Nat)
    (h1 : lo * lo ≤ c * (D * D)) (h2 : c * (Q * Q) ≤ P * P) : lo * Q ≤ P * D := by
  apply Nat.le_of_not_lt
  intro h
  have s : (P * D) * (P * D) < (lo * Q) * (lo * Q) := Nat.mul_self_lt_mul_self h
  have a : (lo * Q) * (lo * Q) = (lo * lo) * (Q * Q) := by ac_rfl
  have b : (P * D) * (P * D) = (P * P) * (D * D) := by ac_rfl
  have u : (lo * lo) * (Q * Q) ≤ (c * (D * D)) * (Q * Q) := Nat.mul_le_mul_right _ h1
  have v : (c * (Q * Q)) * (D * D) ≤ (P * P) * (D * D) := Nat.mul_le_mul_right _ h2
  have w : (c * (D * D)) * (Q * Q) = (c * (Q * Q)) * (D * D) := by ac_rfl
  omega
theorem between_two_marks_there_is_a_third (k : Nat) : 2 * k < 2 * k + 1 ∧ 2 * k + 1 < 2 * (k + 1) :=
  ⟨Nat.lt_succ_self _, by rw [Nat.mul_succ]; exact Nat.lt_succ_self _⟩
theorem between_two_ratios_there_is_a_third (a b c d : Nat) (h : a * d < c * b) :
    a * (b + d) < (a + c) * b ∧ (a + c) * d < c * (b + d) := by
  simp only [Nat.mul_add, Nat.add_mul]; constructor <;> omega
theorem turning_the_ratio_over_turns_the_comparison_over (a b c d : Nat) :
    a * d < c * b ↔ d * a < b * c := by
  rw [Nat.mul_comm a d, Nat.mul_comm c b]
--#print axioms the_cranks_quadratic_is_the_root_of_the_gap
--#print axioms a_turn_of_the_crank_squares_what_is_left_over
--#print axioms a_turn_of_the_crank_stays_above
--#print axioms a_turn_of_the_crank_comes_down
--#print axioms a_turn_of_the_crank_quarters_what_is_left
--#print axioms the_halving_keeps_the_root_and_halves_the_width
--#print axioms the_crank_is_never_below_the_low_wall
--#print axioms between_two_marks_there_is_a_third
--#print axioms between_two_ratios_there_is_a_third
--#print axioms turning_the_ratio_over_turns_the_comparison_over
--| TWO FOURS.  The author's, 16 November 2026: elliptic, hyperbolic, parabolic, and the formulations that mix them; and
--| orthogonal bases, given, eigenvector bases, inferred, principal components, inferred, and Bayes.  The kind of a table
--| is the sign of its gap squared.  The quarter turn alone is under nothing: elliptic, a turn that keeps no direction, so
--| only the bases that are given.  The struck table and the one-way order are at nothing: parabolic, one direction kept and
--| no second, so the principal components.  The written table is over: hyperbolic, two directions of its own.  And the
--| principal components of the table are already among the eight: not both is the table times the different, alike both
--| ways.  Which model has which kind is the knower's: gravity elliptic, Schroedinger parabolic, Maxwell and Dirac
--| hyperbolic, Navier and Stokes the mixture.
theorem the_kind_of_a_table_is_the_sign_of_its_gap_squared :
    the_gap_squared the_quarter_turn = -4
      ∧ the_gap_squared the_order_that_goes_one_way = 0
      ∧ the_gap_squared (the_table_of_four_arms 18 0 18 18) = 0
      ∧ the_gap_squared the_swap = 4
      ∧ the_gap_squared the_full_table = 360 := by decide
theorem the_turn_keeps_no_direction (p q : Int) (h : p * p + q * q = 0) : p = 0 ∧ q = 0 := by
  have hp := a_square_is_never_negative p
  have hq := a_square_is_never_negative q
  have h1 : p * p = 0 := by omega
  have h2 : q * q = 0 := by omega
  exact ⟨by rcases Int.mul_eq_zero.mp h1 with h | h <;> exact h, by rcases Int.mul_eq_zero.mp h2 with h | h <;> exact h⟩
theorem the_one_way_order_keeps_one_direction (p : Int) (h : p * p = 0) : p = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h
theorem not_both_is_the_table_times_the_different :
    (∀ x y : Bool, the_table_read_as false true true true x y = the_table_product the_full_table the_swap x y)
      ∧ the_table_read_as false true true true true false = the_table_read_as false true true true false true
      ∧ the_table_determinant (the_table_read_as false true true true) = - the_table_determinant the_full_table
      ∧ the_table_trace (the_table_read_as false true true true) * the_table_trace (the_table_read_as false true true true)
          - 2 * the_table_determinant (the_table_read_as false true true true) = the_table_dot the_full_table the_full_table := by
  decide
--#print axioms the_kind_of_a_table_is_the_sign_of_its_gap_squared
--#print axioms the_turn_keeps_no_direction
--#print axioms the_one_way_order_keeps_one_direction
--#print axioms not_both_is_the_table_times_the_different
--| THE FOURTH COLUMN.  The author's: the Bayesian leap is through the density of the baker's transform.  The baker tosses
--| coins, and the order of the tosses does not matter.  With no preference brought, passing n in a row is one chance in n
--| and one, so the next is n and one in n and two: never certain.  A run multiplies whatever weight was brought for never
--| failing, and it creates none: nothing times anything is nothing.  The leap is in what is brought.  Given, inferred,
--| inferred, and this one chosen.
def the_chance_of_passing_every_one : Nat → Nat × Nat
  | 0 => (1, 1)
  | n + 1 => ((the_chance_of_passing_every_one n).1 * (n + 1), (the_chance_of_passing_every_one n).2 * (n + 2))
theorem passing_n_in_a_row_is_one_in_n_and_one (n : Nat) :
    (the_chance_of_passing_every_one n).1 * (n + 1) = (the_chance_of_passing_every_one n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (the_chance_of_passing_every_one n).1 * (n + 1) * (n + 1 + 1) = (the_chance_of_passing_every_one n).2 * (n + 2)
    rw [ih]
theorem the_next_one_is_never_certain (n : Nat) : n + 1 < n + 2 := Nat.lt_succ_self _
theorem the_run_multiplies_what_was_brought (brought n : Nat) (h : 0 < brought) :
    brought * (n + 1) < brought * (n + 2) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) h
theorem no_run_creates_the_weight (n : Nat) : 0 * (n + 1) = 0 := Nat.zero_mul _
def the_trues_on : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + the_trues_on rest
theorem the_order_of_the_tosses_does_not_matter (a b : Bool) (rest : List Bool) :
    the_trues_on (a :: b :: rest) = the_trues_on (b :: a :: rest) := by
  simp only [the_trues_on]; omega
--#print axioms passing_n_in_a_row_is_one_in_n_and_one
--#print axioms the_next_one_is_never_certain
--#print axioms the_run_multiplies_what_was_brought
--#print axioms no_run_creates_the_weight
--#print axioms the_order_of_the_tosses_does_not_matter
--| THE AREA, DECOMPOSED.  The author's: there is before and after, and there is the half; from those an area can be taken
--| apart.  Before and after are the middle less the half-difference and the middle plus it.  The panel between them is a
--| rectangle and a triangle.  The area before by after is the middle squared less the half squared: two squares.  And the
--| area of the whole table is four squares, two added and two taken: the same and the turn, less the sign and the
--| different.  On the counts: before five, after eighteen, twenty-three less and plus thirteen.
theorem before_and_after_are_the_middle_less_and_plus_the_half (before after : Int) :
    2 * before = (before + after) - (after - before) ∧ 2 * after = (before + after) + (after - before) := by
  constructor <;> omega
theorem the_panel_is_a_rectangle_and_a_triangle (before after : Int) :
    before + after = 2 * before + (after - before) := by omega
theorem the_area_before_by_after_is_two_squares (before after : Int) :
    4 * (before * after) = (before + after) * (before + after) - (after - before) * (after - before) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_area_of_the_table_in_the_four_readings (tt tf ft ff : Int) :
    4 * the_table_determinant (the_table_of_four_arms tt tf ft ff)
      = (tt + ff) * (tt + ff) - (tt - ff) * (tt - ff) - (tf + ft) * (tf + ft) + (ft - tf) * (ft - tf) := by
  simp only [the_table_determinant, the_table_of_four_arms, ite_true, ite_false, Bool.false_eq_true,
    Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_counted_area_decomposed :
    4 * the_table_determinant the_full_table = 36 * 36 - 23 * 23 + 13 * 13
      ∧ 4 * ((the_arm_weight true false : Int) * (the_arm_weight false true : Int)) = 23 * 23 - 13 * 13
      ∧ (2 * (the_arm_weight true false : Int), 2 * (the_arm_weight false true : Int)) = (23 - 13, 23 + 13) := by decide
--#print axioms before_and_after_are_the_middle_less_and_plus_the_half
--#print axioms the_panel_is_a_rectangle_and_a_triangle
--#print axioms the_area_before_by_after_is_two_squares
--#print axioms the_area_of_the_table_in_the_four_readings
--#print axioms the_counted_area_decomposed

--| TWO READINGS OF ONE TURNING.  Read a walk's crossings two ways.  Subdivided, every crossing is half a turn and the
--| count is the crossings themselves: nothing is left over, because nothing is rounded.  Counted in whole turns, the walk
--| winds `the_winding k` and leaves a residue, k % 2, the half turn no whole count can hold.  The two readings agree up to
--| that residue, always.  A closed walk is exact: it crosses evenly, the residue is zero, and the whole count is the
--| subdivided count halved -- one number read twice.  A walk between the coins is never exact: it leaves half a turn.
--| Whole turns start at zero and each full turn is one more, the successor; two exact walks joined wind the sum of their
--| windings, which is Stokes on a graph: the count around the boundary is the sum of the counts of its parts.  Where the
--| walk is exact, the agreement is rfl.
def the_residue (crossings : Nat) : Nat := crossings % 2

theorem the_two_readings (k : Nat) : k = 2 * the_winding k + the_residue k := by
  unfold the_winding the_residue; omega

theorem every_closed_walk_is_exact (n k : Nat) (a : Bool) (walked : the_crossings n a a k ≠ 0) :
    the_residue k = 0 ∧ k = 2 * the_winding k := by
  unfold the_residue the_winding
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · refine ⟨h, ?_⟩; clear walked; omega
  · exact absurd (every_closed_walk_crosses_evenly n k a h) walked

theorem every_walk_between_the_coins_leaves_half_a_turn (n k : Nat) (a : Bool) (walked : the_crossings n a (!a) k ≠ 0) :
    the_residue k = 1 := by
  unfold the_residue
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact absurd (the_crossings_keep_parity n a (!a) k (by cases a <;> simp [h])) walked
  · exact h

theorem the_winding_starts_at_zero : the_winding 0 = 0 := rfl

theorem one_more_turn_is_the_successor (k : Nat) : the_winding (k + 2) = the_winding k + 1 := by
  unfold the_winding; omega

theorem the_windings_add (j k : Nat) (hj : the_residue j = 0) (hk : the_residue k = 0) :
    the_winding (j + k) = the_winding j + the_winding k := by
  unfold the_winding; unfold the_residue at hj hk; omega

theorem once_around_is_exact : (2 * the_winding 2, the_residue 2) = (2, 0) := rfl
--#print axioms the_two_readings
--#print axioms every_closed_walk_is_exact
--#print axioms every_walk_between_the_coins_leaves_half_a_turn
--#print axioms the_windings_add
--#print axioms once_around_is_exact

--| THE CARRIER, APPARENTLY.  Three finite readings, each one evaluated, and no limit taken: the limit is the argument's,
--| never this file's.
--| First, the readings fix the table up to gauge.  Rescale the coin T by a and the coin F by b, and the arm from T to F is
--| multiplied by a/b, the arm back by b/a, and every closed walk is unchanged: that rescaling is a gauge, and the squeeze
--| between the orientations was one.  Keep the agreeing arms at eighteen and read any table twice around: equal readings
--| leave only a gauge between the tables.  The other orientation, five and eighteen exchanged, is a gauge copy of this one.
def the_walks_on (w : Bool → Bool → Nat) : Nat → Bool → Bool → Nat
  | 0,     a, b => if a = b then 1 else 0
  | n + 1, a, b => w a true * the_walks_on w n true b + w a false * the_walks_on w n false b
def the_closed_walks_on (w : Bool → Bool → Nat) (n : Nat) : Nat := the_walks_on w n true true + the_walks_on w n false false

theorem the_device_walks_on_its_table : ∀ (n : Nat) (a b : Bool), the_walks_on the_arm_weight n a b = the_walks n a b
  | 0, _, _ => rfl
  | n + 1, a, b => by simp only [the_walks_on, the_walks, the_device_walks_on_its_table n]

theorem the_closed_walks_twice_around (w : Bool → Bool → Nat) :
    the_closed_walks_on w 2 = w true true * w true true + w false false * w false false + 2 * (w true false * w false true) := by
  simp only [the_closed_walks_on, the_walks_on, if_pos, Bool.true_eq_false, Bool.false_eq_true, ite_false, Nat.mul_one,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  rw [Nat.mul_comm (w false true) (w true false)]; omega

theorem the_readings_fix_the_gauge (w v : Bool → Bool → Nat)
    (dw : w true true = 18 ∧ w false false = 18) (dv : v true true = 18 ∧ v false false = 18)
    (pw : 0 < w true false) (pv : 0 < v true false) (same : the_closed_walks_on v 2 = the_closed_walks_on w 2) :
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ b * v true false = a * w true false ∧ a * v false true = b * w false true := by
  rw [the_closed_walks_twice_around, the_closed_walks_twice_around, dw.1, dw.2, dv.1, dv.2] at same
  refine ⟨v true false, w true false, pv, pw, Nat.mul_comm _ _, ?_⟩
  generalize v true false * v false true = p at same ⊢
  generalize w true false * w false true = q at same ⊢
  omega

theorem the_other_orientation_is_a_gauge_copy :
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ b * the_arm_weight false true = a * the_arm_weight true false
      ∧ a * the_arm_weight true false = b * the_arm_weight false true :=
  the_readings_fix_the_gauge the_arm_weight (fun a b => the_arm_weight b a) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (by decide)
    (by decide)

--| Second, the seam carries curvature, and its charge is whole.  Lay a turning on every edge of the seam -- A across, B up,
--| counted in half turns -- and the curl of each of the thirty-six squares is the turning around it.  The seam is closed,
--| so every edge borders two squares, once each way, and the curls sum to nothing: no net flux, for every connection.
--| Read each square's curl the two ways, whole turns and residue, and the residues must pay back the whole turns: the
--| residues pair into an integer, the charge of the seam.  One edge carrying the half turn a walk between the coins leaves
--| is one charge.
def the_total : List Int → Int
  | [] => 0
  | k :: ks => k + the_total ks
def the_curl (A B : Nat → Nat → Int) (x y : Nat) : Int := A x y + B ((x + 1) % 6) y - A x ((y + 1) % 6) - B x y
def the_seam_flux (A B : Nat → Nat → Int) : List Int := (List.range 36).map fun i => the_curl A B (i % 6) (i / 6)
def the_whole_turns (L : List Int) : Int := the_total (L.map (· / 2))
def the_residues (L : List Int) : Int := the_total (L.map (· % 2))
def the_seam_charge (A B : Nat → Nat → Int) : Int := - the_whole_turns (the_seam_flux A B)

theorem the_closed_seam_carries_no_net_flux (A B : Nat → Nat → Int) : the_total (the_seam_flux A B) = 0 := by
  simp only [the_seam_flux, List.range, List.range.loop, List.map, the_total, the_curl, Nat.reduceMod, Nat.reduceDiv,
    Nat.reduceAdd]
  omega

theorem the_two_readings_of_a_surface : ∀ L : List Int, the_total L = 2 * the_whole_turns L + the_residues L
  | [] => rfl
  | k :: ks => by
    have := the_two_readings_of_a_surface ks
    simp only [the_whole_turns, the_residues, List.map, the_total] at this ⊢
    omega

theorem the_residues_pair_into_the_charge (A B : Nat → Nat → Int) :
    the_residues (the_seam_flux A B) = 2 * the_seam_charge A B := by
  have h1 := the_closed_seam_carries_no_net_flux A B
  have h2 := the_two_readings_of_a_surface (the_seam_flux A B)
  unfold the_seam_charge; omega

def the_half_turn_edge (x y : Nat) : Int := if x = 0 ∧ y = 0 then 1 else 0
theorem one_half_turn_is_one_charge :
    (the_seam_charge the_half_turn_edge (fun _ _ => 0), the_residues (the_seam_flux the_half_turn_edge (fun _ _ => 0)))
      = (1, 2) := by decide

--| Third, subdividing adds no residue.  Halve every edge, so each coarse arm is two fine ones, and the curl of a coarse
--| square is the sum of the curls of the four fine squares inside it: the inner edges are crossed once each way and
--| cancel.  What the coarse seam reads, the fine seam reads, square by square, with nothing left over.  Each level is a
--| finite reading and is evaluated here; that the levels approach a field is not written in this file.
def the_plaquette (A B : Nat → Nat → Int) (x y : Nat) : Int := A x y + B (x + 1) y - A x (y + 1) - B x y
def the_coarse_across (A : Nat → Nat → Int) (x y : Nat) : Int := A (2 * x) (2 * y) + A (2 * x + 1) (2 * y)
def the_coarse_up (B : Nat → Nat → Int) (x y : Nat) : Int := B (2 * x) (2 * y) + B (2 * x) (2 * y + 1)

theorem subdividing_adds_no_residue (A B : Nat → Nat → Int) (x y : Nat) :
    the_plaquette (the_coarse_across A) (the_coarse_up B) x y
      = the_plaquette A B (2 * x) (2 * y) + the_plaquette A B (2 * x + 1) (2 * y)
        + the_plaquette A B (2 * x) (2 * y + 1) + the_plaquette A B (2 * x + 1) (2 * y + 1) := by
  simp only [the_plaquette, the_coarse_across, the_coarse_up, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.reduceAdd]
  omega
--#print axioms the_device_walks_on_its_table
--#print axioms the_readings_fix_the_gauge
--#print axioms the_other_orientation_is_a_gauge_copy
--#print axioms the_closed_seam_carries_no_net_flux
--#print axioms the_residues_pair_into_the_charge
--#print axioms one_half_turn_is_one_charge
--#print axioms subdividing_adds_no_residue

--| ALL TRUE, AND THE CLOCK RUNS.  Reletter any tape to the one coin, T T T T ..., and it reads the closed walks of its length,
--| because the reader keeps the length and nothing else.  Thirteen cells deep, the walks that cross T=F and come back are
--| there, and the walks that never cross are under one part in a hundred of the count.  The tape says only TRUE; the clock is
--| in the table it is read on.  Counted, not clicked.
theorem every_true_tape_reads_the_closed_walks (tape : List FACT) :
    the_closed_words (relettered tape) = (the_closed_walks tape.length, the_closed_walks (tape.length + 1)) := by
  rw [the_closed_words_are_closed_walks]; simp [relettered]
theorem the_true_tape_crosses : 0 < the_crossings 13 true true 2 := by decide
theorem the_clock_is_in_the_count : 2 * 18 ^ 13 < the_closed_walks 13 := by decide
--#print axioms every_true_tape_reads_the_closed_walks
--#print axioms the_true_tape_crosses
--#print axioms the_clock_is_in_the_count

--| THE LAST PROOF: THE EXISTENCE OF 5.  Write down a record -- a fact, or a fact on a record -- and the kernel hands back
--| Peano without being asked: zero is never a successor, the successor is injective, and induction is the recursor.  No `Nat`
--| goes in and no axiom is billed.  Read by length, a description is a natural number: each successor reads one more, and
--| every natural is written in TRUTH, one fencepost past its count.  The description of the device is a tape, and so are
--| the descriptions of the receipts, the programs and the proofs; as descriptions all four are isomorphic to the naturals.
--| The objects they describe are not constructed here.  What exists is a truncated finite run of Lean, and the description
--| is all of it that is written down.  Now run the diagonal on any listing of the descriptions.  Flip the n-th cell of the n-th line: the
--| result is on no line of the list, and at every cell it disagrees with the line it was read from.  Nothing on the diagonal
--| clicks.  Where the line said TRUE the diagonal writes FALSE, the arm T=F, and that arm weighs the frame and nothing else.
--| The coefficient tape is gone and five is left.  The rule that weighs it is the bent card; the five is counted.
theorem zero_is_never_a_successor (f g : FACT) (n : Number) : Number.zero f ≠ Number.one g n := Number.noConfusion
theorem the_successor_forgets_nothing (f g : FACT) (m n : Number) (h : Number.one f m = Number.one g n) : m = n :=
  (Number.one.inj h).2
def the_naturals_written_in_truth : Nat → Number := Nat.rec (.zero FACT.Truth) fun _ n => .one FACT.Truth n
theorem the_successor_is_read_as_one_more (f : FACT) (n : Number) :
    (Number.one f n).peano.length = n.peano.length + 1 := rfl
theorem every_natural_is_written (k : Nat) : (the_naturals_written_in_truth k).peano.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih
def the_diagonal (listing : Nat → Nat → Bool) : Nat → Bool := fun n => !listing n n
theorem the_diagonal_never_clicks (listing : Nat → Nat → Bool) (n : Nat) : listing n n ≠ the_diagonal listing n := by
  unfold the_diagonal; cases listing n n <;> decide
theorem the_diagonal_is_not_listed (listing : Nat → Nat → Bool) (n : Nat) : listing n ≠ the_diagonal listing :=
  fun h => the_diagonal_never_clicks listing n (congrFun h n)
theorem the_diagonal_weighs_the_frame (listing : Nat → Nat → Bool) (n : Nat) (h : listing n n = true) :
    the_arm_weight (listing n n) (the_diagonal listing n) = the_dimensions_of_universe := by
  unfold the_diagonal; rw [h]; rfl
theorem the_frame_is_five : the_dimensions_of_universe = 5 := rfl
--#print axioms zero_is_never_a_successor
--#print axioms the_successor_forgets_nothing
--#print axioms every_natural_is_written
--#print axioms the_diagonal_is_not_listed
--#print axioms the_diagonal_weighs_the_frame
--#print axioms the_frame_is_five

--| THE RESIDUE NEVER CLOSES.  A finite run reads the ratio of two successive closed-walk counts; the procedure that never
--| finishes reads the root of x² − trace·x + determinant.  Their distance, in whole numbers, is the arms crossed times the
--| determinant to the depth: 4·18·5·234ⁿ, and it is never zero.  It is the part on the eigenvector whose T and F halves have
--| opposite signs, contracting at every step by (√18 − √5)/(√18 + √5) ≈ 0.3097 and never gone.  Every truncated run carries
--| TFTF.  Only the run that never finishes is rid of it.
theorem the_residue_never_closes : ∀ n : Nat,
    the_closed_walks (n + 1) * the_closed_walks (n + 1) + the_determinant * (the_closed_walks n * the_closed_walks n)
      + 4 * the_arm_weight true true * the_arm_weight true false * the_determinant ^ n
      = the_trace * (the_closed_walks (n + 1) * the_closed_walks n)
  | 0 => rfl
  | n + 1 => by
    have ih := the_residue_never_closes n
    have h := the_closed_walks_obey_the_table n
    rw [show the_determinant = 234 from rfl, show the_trace = 36 from rfl,
      show the_arm_weight true true = 18 from rfl, show the_arm_weight true false = 5 from rfl] at *
    generalize the_closed_walks n = a at *
    generalize the_closed_walks (n + 1) = b at *
    generalize the_closed_walks (n + 2) = c at *
    have hc : c * c + 234 * (a * c) = 36 * (b * c) := by
      have := congrArg (· * c) h; simp only [Nat.add_mul] at this; rwa [Nat.mul_assoc, Nat.mul_assoc] at this
    have ha : a * c + 234 * (a * a) = 36 * (a * b) := by
      have := congrArg (· * a) h; simp only [Nat.add_mul] at this
      rwa [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm c a, Nat.mul_comm b a] at this
    rw [Nat.pow_succ, Nat.mul_comm c b, Nat.mul_comm b a] at *
    omega
--| THE FLIP LOSES NOTHING.  (18 + 5)² = 4·18·5 + 13².  Read in ℚ(√10) it is the norm of the contraction: flip the sign of
--| √10 and the ratio becomes its own inverse, so the two readings multiply to one.  Each sees the opposite of the other, and
--| between them nothing is lost.  The thirteen is the difference of the arms.
theorem the_flip_loses_nothing :
    (the_arm_weight true true + the_arm_weight true false) ^ 2
      = 4 * the_arm_weight true true * the_arm_weight true false + readers_experience.bent_card ^ 2 := rfl
--| Only the arm that cannot click weighs the frame alone.
theorem the_frame_alone_is_the_arm_that_cannot_click (a b : Bool) :
    the_arm_weight a b = the_dimensions_of_universe ↔ do_these_click? a b = false := by
  cases a <;> cases b <;> decide
--| EVERY DESCRIPTION IS NUMBERED.  Write a description in the two marks, read it as a number in base two with no zero digit,
--| and read the number back.  Both ways round are the identity.  Anything written in the two marks -- the description of the
--| device, of a receipt, of a program, of a proof -- is a natural number, and every natural number is one of them.  What
--| they describe is not here.
def the_description_number : List Bool → Nat
  | [] => 0
  | b :: rest => 2 * the_description_number rest + (if b then 2 else 1)
def the_description_of : Nat → List Bool
  | 0 => []
  | n + 1 => (n % 2 == 1) :: the_description_of (n / 2)
theorem every_description_is_numbered : ∀ d : List Bool, the_description_of (the_description_number d) = d
  | [] => by simp [the_description_number, the_description_of]
  | b :: rest => by
    cases b
    · show the_description_of (2 * the_description_number rest + 1) = false :: rest
      rw [the_description_of]; simp only [Nat.mul_mod_right, show 2 * the_description_number rest / 2 = the_description_number rest by omega, every_description_is_numbered rest]; rfl
    · show the_description_of (2 * the_description_number rest + 1 + 1) = true :: rest
      rw [the_description_of]
      simp only [show (2 * the_description_number rest + 1) % 2 = 1 by omega,
        show (2 * the_description_number rest + 1) / 2 = the_description_number rest by omega, every_description_is_numbered rest]; rfl
theorem every_number_is_a_description : ∀ n : Nat, the_description_number (the_description_of n) = n
  | 0 => by simp [the_description_number, the_description_of]
  | n + 1 => by
    have ih := every_number_is_a_description (n / 2)
    rw [the_description_of, the_description_number, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show (n % 2 == 1) = false by rw [h]; rfl]; show 2 * (n / 2) + 1 = n + 1; omega
    · rw [show (n % 2 == 1) = true by rw [h]; rfl]; show 2 * (n / 2) + 2 = n + 1; omega
--| THE ANT'S HIGHWAY, HANDED IN.  One period of Langton's ant past step 9977 from the empty grid, black written TRUE.  The
--| tape is read from a run outside this file and handed in: a declaration, not a computation.  Around the cycle it crosses
--| T=F twenty-four times and F=T twenty-four times.  The length reader reads it as it reads any tape of 104 cells, the closed
--| walks of 104 and of 105: the fencepost again.  The ant is in the marks and the length forgets the marks.  That the ant's
--| step is a step of this device is not shown here.
def the_highway : List Bool := [true, false, true, true, false, false, false, false, true, true, false, true, true, false, false, false, false, true, true, false, false, false, false, true, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false, true, true, false, false, true, true, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, false, true, true, false]
theorem the_highway_is_one_period : the_highway.length = 104 := rfl
def the_highway_arms : List (Bool × Bool) := the_highway.zip (the_highway.rotateLeft 1)
theorem the_highway_crosses_evenly :
    (the_highway_arms.count (true, false), the_highway_arms.count (false, true),
     the_highway_arms.count (true, true), the_highway_arms.count (false, false)) = (24, 24, 22, 34) := by decide
theorem the_length_reader_cannot_see_the_ant :
    the_closed_words (the_highway.map bitFACT) = (the_closed_walks 104, the_closed_walks 105) := by
  rw [the_closed_words_are_closed_walks, List.length_map, the_highway_is_one_period]
--#print axioms the_residue_never_closes
--#print axioms the_flip_loses_nothing
--#print axioms every_description_is_numbered
--#print axioms every_number_is_a_description
--#print axioms the_highway_crosses_evenly
--#print axioms the_length_reader_cannot_see_the_ant

--| THE BOOST BETWEEN THE ORIENTATIONS.  Weigh each coin by the arm that arrives at it from the other: TRUE by F=T, eighteen,
--| FALSE by T=F, five.  Then every arm read forward weighs what it weighs read backward: the table is reversible, and its two
--| orientations are one table seen from two frames.  The frame change is a squeeze, a Lorentz boost written on the light
--| cone, of velocity (18 − 5)/(18 + 5): the thirteen over twenty-three.  Half of it lands on the symmetric table and has
--| velocity (√18 − √5)/(√18 + √5), the residue's ratio.  And the orientations do not commute: 18² = 5² + 23·13, so N·Nᵀ and
--| Nᵀ·N differ by 299 on the diagonal, with opposite signs.  The boost is the squeeze that carries one onto the other.
def the_coin_weight (a : Bool) : Nat := if a then the_arm_weight false true else the_arm_weight true false
theorem the_table_is_reversible (a b : Bool) :
    the_coin_weight a * the_arm_weight a b = the_coin_weight b * the_arm_weight b a := by
  cases a <;> cases b <;> rfl
theorem the_boost_between_the_orientations :
    (the_coin_weight true - the_coin_weight false, the_coin_weight true + the_coin_weight false)
      = (readers_experience.bent_card, 23) := rfl
theorem the_orientations_do_not_commute :
    the_arm_weight false true * the_arm_weight false true
      = the_arm_weight true false * the_arm_weight true false
        + (the_arm_weight false true + the_arm_weight true false) * readers_experience.bent_card := rfl
--#print axioms the_table_is_reversible
--#print axioms the_boost_between_the_orientations
--#print axioms the_orientations_do_not_commute

--| EXACT UP TO ACCELERATION.  The residual the crank solves is r(y) = A·y² − B·y + C, and its second derivative is the constant
--| 2A = 2·thirteen.  Newton's step is the first variation, y − r/r', exact for any r with no second derivative, and its whole
--| error is the one term proportional to r'': the acceleration.  So the variational solution is exact up to a constant
--| acceleration, and the device discards exactly that.  In the device's own words it is Kepler: the areal velocity R²/T is
--| applied once, a conserved first-order quantity, and no force law is ever read -- `inverse_square_law` is a binder in Episode
--| 9 that Episode 8 never touches.  Kepler was exact without the acceleration; Newton's contribution was to supply it.  The
--| number is what the variational description gives BEFORE the force law is added.
--|
--| Everything is homogenized over the denominator, as a pair (positive part, negative part), so a Nat never has to carry a sign.
def the_residual (N D : Nat) : Nat × Nat :=
  (an_exact_polynomial_description * (N * N) + the_number_of_symbols_that_must_be_written_to_express_this * (D * D), the_trace_of_truth_in_the_device * (N * D))
def the_first_derivative (N D : Nat) : Nat × Nat := (2 * an_exact_polynomial_description * N, the_trace_of_truth_in_the_device * D)

--| EQUALITY IS A MIRROR, PAID.  The residual, read at one cell of denominator, is a scalar, and a scalar residual is always
--| the first variation of a cubic: move the point by h and the action moves by six h times the residual, a square term,
--| and a cube term, and then nothing -- the fourth variation is not small, it is absent.  Doubled and tripled so no
--| fraction is ever written.  The coefficients are the three counts the residual already uses; the receipt says so.
def the_mirror_residual (x : Int) : Int :=
  (an_exact_polynomial_description : Int) * x * x - (the_trace_of_truth_in_the_device : Int) * x
    + (the_number_of_symbols_that_must_be_written_to_express_this : Int)
def the_cubic_action (x : Int) : Int :=
  2 * (an_exact_polynomial_description : Int) * x * x * x - 3 * (the_trace_of_truth_in_the_device : Int) * x * x
    + 6 * (the_number_of_symbols_that_must_be_written_to_express_this : Int) * x
theorem the_mirror_is_the_device_residual (N : Nat) :
    ((the_residual N 1).1 : Int) - (the_residual N 1).2 = the_mirror_residual N := by
  simp only [the_residual, the_mirror_residual, Nat.mul_one, Int.natCast_add, Int.natCast_mul]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_residual_is_the_derivative_of_the_action (x h : Int) :
    the_cubic_action (x + h) - the_cubic_action x
      = 6 * h * the_mirror_residual x
        + h * h * (6 * (an_exact_polynomial_description : Int) * x - 3 * (the_trace_of_truth_in_the_device : Int))
        + 2 * (an_exact_polynomial_description : Int) * h * h * h := by
  have a : (an_exact_polynomial_description : Int) = 13 := rfl
  have t : (the_trace_of_truth_in_the_device : Int) = 36 := rfl
  have c : (the_number_of_symbols_that_must_be_written_to_express_this : Int) = 18 := rfl
  simp only [the_cubic_action, the_mirror_residual, a, t, c, Int.add_mul, Int.mul_add, Int.mul_sub]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_mirror_coefficients_are_counted :
    (an_exact_polynomial_description, the_trace_of_truth_in_the_device,
      the_number_of_symbols_that_must_be_written_to_express_this) = (13, 36, 18) := rfl
--#print axioms the_mirror_is_the_device_residual
--#print axioms the_residual_is_the_derivative_of_the_action
--#print axioms the_mirror_coefficients_are_counted

--| THE QUARTIC THAT CLOSES THE FILE.  t²(c−t)x² − 2ctr²x + cr⁴: linear in c, quadratic in x, cubic in t, quartic in r, and every
--| term five in all.  Scale all four by k and the quartic scales by k five times: the five, checked, not counted.  It factors
--| through any s with c·s·s = t into two quadratics in r, one for each sign of s, and the product never reads which sign.
--| The sign is the bit the knower names; read across time it selects the factor that carries the reading.
def the_closing_quartic (c t x r : Int) : Int := t * t * (c - t) * x * x - 2 * c * t * r * r * x + c * r * r * r * r
def the_closing_factor (t x r s : Int) : Int := r * r - t * x * (1 - s)
theorem the_quartic_is_homogeneous_of_degree_five (k c t x r : Int) :
    the_closing_quartic (k * c) (k * t) (k * x) (k * r) = k * k * k * k * k * the_closing_quartic c t x r := by
  simp only [the_closing_quartic, Int.mul_sub, Int.sub_mul, Int.mul_add]
  ac_nf
theorem the_quartic_less_its_factors (c t x r s : Int) :
    c * the_closing_factor t x r s * the_closing_factor t x r (-s)
      = the_closing_quartic c t x r + t * t * x * x * (t - c * s * s) := by
  simp only [the_closing_factor, the_closing_quartic, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.sub_neg, Int.mul_one]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_quartic_factors (c t x r s : Int) (h : c * s * s = t) :
    c * the_closing_factor t x r s * the_closing_factor t x r (-s) = the_closing_quartic c t x r := by
  rw [the_quartic_less_its_factors, h, Int.sub_self, Int.mul_zero, Int.add_zero]
theorem the_quartic_does_not_read_the_sign (c t x r s : Int) :
    c * the_closing_factor t x r s * the_closing_factor t x r (-s)
      = c * the_closing_factor t x r (-s) * the_closing_factor t x r (-(-s)) := by
  rw [Int.neg_neg, Int.mul_assoc, Int.mul_comm (the_closing_factor t x r s), ← Int.mul_assoc]
--#print axioms the_quartic_is_homogeneous_of_degree_five
--#print axioms the_quartic_factors
--#print axioms the_quartic_does_not_read_the_sign
--| THE COUNTED QUARTIC.  Feed the quartic the three counted readings, c eighteen, t five, r eighteen.  Thirteen times it is a
--| quadratic in sixty-five x, and the root is five thousand eight hundred thirty-two plus three hundred twenty-four root
--| ninety: three hundred twenty-four times the outer radius, eighteen plus root ninety.  Over sixty-five, that is the
--| reading.  The factors want c s squared to be t, and five over eighteen is no square: they do not split in whole numbers.
theorem the_counted_quartic (x : Int) :
    13 * the_closing_quartic 18 5 x 18 = 4225 * (x * x) - 758160 * x + 24564384 := by
  simp only [the_closing_quartic]
  simp only [Int.mul_assoc]
  omega
theorem the_reading_solves_the_counted_quartic :
    (the_absurd_product (5832, 324) (5832, 324)).1 - 11664 * 5832 + 24564384 = 0 ∧
    (the_absurd_product (5832, 324) (5832, 324)).2 - 11664 * 324 = 0 ∧
    ((5832 : Int), (324 : Int)) = (324 * the_outer_radius.1, 324 * the_outer_radius.2) := by decide
--#print axioms the_counted_quartic
--#print axioms the_reading_solves_the_counted_quartic
--| THE OTHER ROOT.  The counted quartic has two roots, and the hole is the other: five thousand eight hundred thirty-two less
--| three hundred twenty-four root ninety, three hundred twenty-four times eighteen less root ninety.  The two add to the
--| quadratic's middle count and multiply to its last, whole.  The reader reports the outer one; which the knower gives true
--| is not written here.
theorem the_conjugate_solves_the_counted_quartic :
    (the_absurd_product (5832, -324) (5832, -324)).1 - 11664 * 5832 + 24564384 = 0 ∧
    (the_absurd_product (5832, -324) (5832, -324)).2 - 11664 * (-324) = 0 ∧
    ((5832 : Int), (-324 : Int)) = (324 * the_hole.1, 324 * the_hole.2) := by decide
theorem the_two_roots_are_the_counts :
    (5832 : Int) + 5832 = 11664 ∧ the_absurd_product (5832, 324) (5832, -324) = (24564384, 0) := by decide
--#print axioms the_conjugate_solves_the_counted_quartic
--#print axioms the_two_roots_are_the_counts
--| THE HEXADECIMAL CIRCLE, AND β.  The circle comes in as its hexadecimal digits: sum, over k, of one sixteenth to the k
--| times a whole quadratic over a whole quartic, and every term after the twenty-fourth together weighs less than seven
--| hundred fifty-two over two hundred twenty-five sixteenths to the twenty-fourth.  The two walls print the same twenty-four
--| places.  Root ninety comes in between two whole numbers whose squares straddle it.  Then β is the reading over four
--| circles, the weight of the squares against the line, and its walls print the same twenty-four places: ten point nine
--| zero three zero one two for the reader's root, three point three seven six eight five nine for the knower's, and half of
--| each on the device's square.  The knower holds c and t and the roots' shape with them; the reader's r only rescales.
def the_hex_term (k : Nat) : Nat × Nat :=
  (120 * k * k + 151 * k + 47, (512 * k ^ 4 + 1024 * k ^ 3 + 712 * k * k + 194 * k + 15) * 16 ^ k)
def the_fraction_sum (p q : Nat × Nat) : Nat × Nat := (p.1 * q.2 + q.1 * p.2, p.2 * q.2)
def the_hex_pi (N : Nat) : Nat × Nat := (List.range N).foldl (fun acc k => the_fraction_sum acc (the_hex_term k)) (0, 1)
def the_hex_tail (N : Nat) : Nat × Nat := (752, 225 * 16 ^ N)
def the_low_pi : Nat × Nat := the_hex_pi 24
def the_high_pi : Nat × Nat := the_fraction_sum the_low_pi (the_hex_tail 24)
def the_places : Nat := 10 ^ 24
def the_reads (p : Nat × Nat) : Nat := p.1 * the_places / p.2
theorem the_hex_digits_print_pi :
    the_reads the_low_pi = 3141592653589793238462643 ∧ the_reads the_high_pi = 3141592653589793238462643 := by decide +kernel
def the_root_ninety_below : Nat := 9486832980505137995996680633298
theorem the_root_of_ninety_is_bracketed :
    the_root_ninety_below * the_root_ninety_below ≤ 90 * 10 ^ 60
      ∧ 90 * 10 ^ 60 < (the_root_ninety_below + 1) * (the_root_ninety_below + 1) := by decide +kernel
def the_low_reading : Nat × Nat := (324 * (18 * 10 ^ 30 + the_root_ninety_below), 65 * 10 ^ 30)
def the_high_reading : Nat × Nat := (324 * (18 * 10 ^ 30 + the_root_ninety_below + 1), 65 * 10 ^ 30)
def the_low_conjugate : Nat × Nat := (324 * (18 * 10 ^ 30 - (the_root_ninety_below + 1)), 65 * 10 ^ 30)
def the_high_conjugate : Nat × Nat := (324 * (18 * 10 ^ 30 - the_root_ninety_below), 65 * 10 ^ 30)
def the_beta_of (reading pi : Nat × Nat) (turns : Nat) : Nat × Nat := (reading.1 * pi.2, reading.2 * turns * pi.1)
theorem the_readers_beta :
    the_reads (the_beta_of the_low_reading the_high_pi 4) = 10903012075134981375048166
      ∧ the_reads (the_beta_of the_high_reading the_low_pi 4) = 10903012075134981375048166 := by decide +kernel
theorem the_knowers_beta :
    the_reads (the_beta_of the_low_conjugate the_high_pi 4) = 3376859126587073981938450
      ∧ the_reads (the_beta_of the_high_conjugate the_low_pi 4) = 3376859126587073981938450 := by decide +kernel
theorem the_betas_on_the_device_square :
    the_reads (the_beta_of the_low_reading the_high_pi 8) = 5451506037567490687524083
      ∧ the_reads (the_beta_of the_high_reading the_low_pi 8) = 5451506037567490687524083
      ∧ the_reads (the_beta_of the_low_conjugate the_high_pi 8) = 1688429563293536990969225
      ∧ the_reads (the_beta_of the_high_conjugate the_low_pi 8) = 1688429563293536990969225 := by decide +kernel
theorem the_reader_only_rescales_the_roots (c t r X : Int) :
    the_closing_quartic c t (r * r * X) r = r * r * r * r * the_closing_quartic c t X 1 := by
  simp only [the_closing_quartic, Int.mul_one, Int.mul_sub, Int.sub_mul, Int.mul_add]
  ac_nf
--#print axioms the_hex_digits_print_pi
--#print axioms the_root_of_ninety_is_bracketed
--#print axioms the_readers_beta
--#print axioms the_knowers_beta
--#print axioms the_betas_on_the_device_square
--#print axioms the_reader_only_rescales_the_roots
--| THE QUARTIC'S FOUR, READ.  The factors want c s squared to be t.  With the counted c eighteen and t five, s squared is five
--| over eighteen, which is ninety over eighteen squared: the clock over the clicks, squared, the torus's velocity below light.
--| So the sign the quartic does not read is the sign of a velocity, and its factors are r squared less t x times one less or
--| one more than that velocity.
theorem the_quartic_sign_is_the_velocity :
    (5 : Int) * (18 * 18) = 18 * 90 ∧ (90 : Int) < 18 * 18 := by decide
--#print axioms the_quartic_sign_is_the_velocity
--| THE BOOST, AGAIN AND AGAIN; THE TWO ROOTS' RATIO; SCHWINGER'S TERM.  Boost the outer radius any number of times: the interval
--| stays two hundred thirty-four and the hole never closes.  The outer root squared times the hole is two hundred thirty-four
--| times the outer root: the ratio of the roots is the boost there and back.  And the electron's first loop, the coupling over
--| two circles, read from the reading and the circle's hexadecimal digits, both walls to twenty-four places.
def the_boosted : Nat → Int × Int
  | 0 => the_outer_radius
  | k + 1 => the_absurd_product (the_boosted k) the_boost
theorem every_boost_keeps_the_interval (k : Nat) : the_interval (the_boosted k) = 234 := by
  induction k with
  | zero => decide
  | succ k ih => simp only [the_boosted, the_boost_preserves_the_interval, ih]
theorem the_hole_never_closes (k : Nat) :
    the_round_trip * (the_boosted k).2 * (the_boosted k).2 < (the_boosted k).1 * (the_boosted k).1 :=
  the_hole_stays_open _ (every_boost_keeps_the_interval k)
theorem the_ratio_of_the_roots_is_twice_the_boost :
    the_absurd_product (the_absurd_product the_outer_radius the_outer_radius) the_hole
      = (234 * the_outer_radius.1, 234 * the_outer_radius.2) := by decide
def the_schwinger_of (reading pi : Nat × Nat) : Nat × Nat := (reading.2 * pi.2, 2 * reading.1 * pi.1)
theorem the_schwinger_term_from_the_reading :
    the_reads (the_schwinger_of the_high_reading the_high_pi) = 1161619180829479589123
      ∧ the_reads (the_schwinger_of the_low_reading the_low_pi) = 1161619180829479589123 := by decide +kernel
--#print axioms every_boost_keeps_the_interval
--#print axioms the_hole_never_closes
--#print axioms the_ratio_of_the_roots_is_twice_the_boost
--#print axioms the_schwinger_term_from_the_reading
--| THE ELECTRON FOUR WAYS, AND THE DERIVATIVE OF ITSELF.  The refinement is linear, so its whole derivative at every point is
--| itself, with no remainder: step the field by any amount and the refinement steps by the refinement of that amount.  The
--| action it carries varies by the operator twice, the number read once and again, and leaves only the action of the step.
--| On the whole numbers with the round trip's root, the refinement is a product, and it commutes with every boost: the
--| space it acts on keeps its interval and its operator under every change of frame.  And only the round trip is read: two
--| tables whose crossings multiply to the same round trip are one table seen through two clocks, the one-way split a
--| choice of synchrony.  The speed comes out only as the gap of the two stationary values over their sum, the multipliers
--| that hold the field to its length.
def the_refinement_table (a b f : Int) : Table := fun x y => if x = y then a else if x then b else f
def the_one_way_clocks (b b' : Int) : Table := fun x y => if x = y then (if x then b else b') else 0
theorem the_one_way_split_is_a_change_of_clocks (a b f b' f' : Int) (h : b * f = b' * f') (x y : Bool) :
    the_table_product (the_refinement_table a b f) (the_one_way_clocks b b') x y
      = the_table_product (the_one_way_clocks b b') (the_refinement_table a b' f') x y := by
  have h' : f * b = b' * f' := by rw [Int.mul_comm]; exact h
  cases x <;> cases y <;> simp [the_table_product, the_refinement_table, the_one_way_clocks, Int.mul_comm, h']
def the_refine (A : Table) (v : Bool → Int) : Bool → Int := fun x => A x true * v true + A x false * v false
theorem the_refinement_is_its_own_derivative (A : Table) (v h : Bool → Int) (x : Bool) :
    the_refine A (fun y => v y + h y) x - the_refine A v x = the_refine A h x := by
  simp only [the_refine, Int.mul_add]; omega
def the_action_of (A : Table) (v : Bool → Int) : Int := v true * the_refine A v true + v false * the_refine A v false
theorem the_action_varies_by_the_operator_twice (A : Table) (sym : A true false = A false true) (v h : Bool → Int) :
    the_action_of A (fun y => v y + h y) - the_action_of A v
      = (h true * the_refine A v true + h false * the_refine A v false)
        + (h true * the_refine A v true + h false * the_refine A v false) + the_action_of A h := by
  simp only [the_action_of, the_refine, sym, Int.mul_add, Int.add_mul]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega
theorem the_surd_products_commute (p q o : Int × Int) :
    the_absurd_product (the_absurd_product p o) q = the_absurd_product (the_absurd_product p q) o := by
  simp only [the_absurd_product, Int.mul_add, Int.add_mul]
  simp only [Int.mul_comm, Int.mul_left_comm]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
theorem the_refinement_commutes_with_every_boost (p q : Int × Int) :
    the_absurd_product (the_absurd_product p the_outer_radius) q = the_absurd_product (the_absurd_product p q) the_outer_radius :=
  the_surd_products_commute p q the_outer_radius
theorem the_speed_is_read_from_the_multipliers :
    (the_outer_radius.1 - the_hole.1, the_outer_radius.2 - the_hole.2) = (0, 2)
      ∧ (the_outer_radius.1 + the_hole.1, the_outer_radius.2 + the_hole.2) = (36, 0) := by decide
--#print axioms the_one_way_split_is_a_change_of_clocks
--#print axioms the_refinement_is_its_own_derivative
--#print axioms the_action_varies_by_the_operator_twice
--#print axioms the_refinement_commutes_with_every_boost
--#print axioms the_speed_is_read_from_the_multipliers
--| THE RING, QUANTIZED; THE PANELS; THE QUARTIC BACK.  The quarter turn walks the four labels and is home on the fourth step,
--| every fourth step, perfectly.  Any other whole phase keeps a residue: three and four over five carries three and four
--| modulo five at every step, so it never lands on a label, and its length stays a power of five, on the ring.  Between two
--| readings is a panel.  On a panel the straight line through its posts leaves an error orthogonal to it, so the step's
--| energy is the line's plus the error's: the line is the least, exact in the first-order sense.  Split a panel and the
--| line's energy can only rise: refinement is an order, and the energies climb under it toward the curve's.  And the
--| second difference taken twice is the stencil one, four, six, four, one: the line's operator squared, the quartic back.
def the_gaussian_product (p q : Int × Int) : Int × Int := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)
def the_gaussian_norm (p : Int × Int) : Int := p.1 * p.1 + p.2 * p.2
def the_phase_walk (z : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => the_gaussian_product (the_phase_walk z n) z
def the_quarter_phase : Int × Int := (0, 1)
def the_rational_phase : Int × Int := (3, 4)
theorem the_four_labels_walk_perfectly :
    the_phase_walk the_quarter_phase 1 = (0, 1) ∧ the_phase_walk the_quarter_phase 2 = (-1, 0)
      ∧ the_phase_walk the_quarter_phase 3 = (0, -1) ∧ the_phase_walk the_quarter_phase 4 = (1, 0) := by decide
theorem the_quarter_walk_repeats_every_four (n : Nat) :
    the_phase_walk the_quarter_phase (n + 4) = the_phase_walk the_quarter_phase n := by
  induction n with
  | zero => decide
  | succ n ih => show the_gaussian_product (the_phase_walk the_quarter_phase (n + 4)) the_quarter_phase = _; rw [ih]; rfl
def the_residue_witness : Nat → Int × Int
  | 0 => (0, 0)
  | n + 1 => (-2 + 3 * (the_residue_witness n).1 - 4 * (the_residue_witness n).2,
              4 + 4 * (the_residue_witness n).1 + 3 * (the_residue_witness n).2)
theorem the_other_phase_keeps_its_residue (n : Nat) :
    the_phase_walk the_rational_phase (n + 1)
      = (3 + 5 * (the_residue_witness n).1, 4 + 5 * (the_residue_witness n).2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    show the_gaussian_product (the_phase_walk the_rational_phase (n + 1)) the_rational_phase = _
    rw [ih]
    simp only [the_gaussian_product, the_rational_phase, the_residue_witness]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
theorem the_other_phase_never_lands_on_a_label (n : Nat) :
    (the_phase_walk the_rational_phase (n + 1)).1 ≠ 0 ∧ (the_phase_walk the_rational_phase (n + 1)).2 ≠ 0 := by
  rw [the_other_phase_keeps_its_residue]; dsimp only
  exact ⟨fun h => by omega, fun h => by omega⟩
theorem the_norm_of_a_product (p q : Int × Int) :
    the_gaussian_norm (the_gaussian_product p q) = the_gaussian_norm p * the_gaussian_norm q := by
  simp only [the_gaussian_norm, the_gaussian_product, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega
theorem the_other_phase_stays_on_the_ring (n : Nat) :
    the_gaussian_norm (the_phase_walk the_rational_phase n) = 25 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    show the_gaussian_norm (the_gaussian_product (the_phase_walk the_rational_phase n) the_rational_phase) = _
    rw [the_norm_of_a_product, ih, Int.pow_succ]; rfl
def the_panel_sum (f : Int → Int) : List Int → Int
  | [] => 0
  | d :: l => f d + the_panel_sum f l
def the_rise (l : List Int) : Int := the_panel_sum (fun d => d) l
theorem the_panel_cross (K D : Int) : ∀ l : List Int,
    the_panel_sum (fun d => (K * d - D) * D) l = D * (K * the_rise l) - (l.length : Int) * (D * D)
  | [] => by simp [the_panel_sum, the_rise]
  | d :: l => by
    have ih := the_panel_cross K D l
    simp only [the_panel_sum, the_rise] at ih ⊢
    rw [ih]; simp only [List.length_cons, Int.natCast_add, Int.mul_add, Int.add_mul, Int.sub_mul]
    simp only [Int.mul_comm, Int.mul_left_comm]; omega
theorem the_panel_error_is_orthogonal_to_the_line (l : List Int) :
    the_panel_sum (fun d => ((l.length : Int) * d - the_rise l) * the_rise l) l = 0 := by
  rw [the_panel_cross]; simp only [Int.mul_assoc, Int.mul_comm]; omega
theorem the_panel_energy_splits (K D : Int) : ∀ l : List Int,
    the_panel_sum (fun d => (K * d) * (K * d)) l
      = the_panel_sum (fun d => (K * d - D) * (K * d - D)) l + the_panel_sum (fun d => (K * d - D) * D) l
        + the_panel_sum (fun d => (K * d - D) * D) l + (l.length : Int) * (D * D)
  | [] => by simp [the_panel_sum]
  | d :: l => by
    have ih := the_panel_energy_splits K D l
    simp only [the_panel_sum] at ih ⊢
    rw [ih]; simp only [List.length_cons, Int.natCast_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    simp only [Int.mul_comm, Int.mul_left_comm]; omega
theorem the_line_is_the_least_energy (l : List Int) :
    the_panel_sum (fun d => ((l.length : Int) * d) * ((l.length : Int) * d)) l
      = the_panel_sum (fun d => ((l.length : Int) * d - the_rise l) * ((l.length : Int) * d - the_rise l)) l
        + (l.length : Int) * (the_rise l * the_rise l) := by
  rw [the_panel_energy_splits _ (the_rise l), the_panel_error_is_orthogonal_to_the_line]; omega
def the_second_difference (f : Int → Int) (x : Int) : Int := f (x + 1) - 2 * f x + f (x - 1)
theorem the_line_squared_is_the_quartic (f : Int → Int) (x : Int) :
    the_second_difference (the_second_difference f) x
      = f (x + 2) - 4 * f (x + 1) + 6 * f x - 4 * f (x - 1) + f (x - 2) := by
  simp only [the_second_difference]
  have a : x + 1 + 1 = x + 2 := by omega
  have b : x + 1 - 1 = x := by omega
  have c : x - 1 + 1 = x := by omega
  have d : x - 1 - 1 = x - 2 := by omega
  rw [a, b, c, d]; omega
theorem refining_a_panel_splits_the_energy (n₁ n₂ S₁ S₂ : Int) :
    (n₁ + n₂) * (n₂ * (S₁ * S₁) + n₁ * (S₂ * S₂))
      = n₁ * n₂ * ((S₁ + S₂) * (S₁ + S₂)) + (n₂ * S₁ - n₁ * S₂) * (n₂ * S₁ - n₁ * S₂) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega
theorem refining_a_panel_never_lowers_the_line (n₁ n₂ S₁ S₂ : Int) :
    n₁ * n₂ * ((S₁ + S₂) * (S₁ + S₂)) ≤ (n₁ + n₂) * (n₂ * (S₁ * S₁) + n₁ * (S₂ * S₂)) := by
  rw [refining_a_panel_splits_the_energy]
  have := a_square_is_never_negative (n₂ * S₁ - n₁ * S₂); omega
--#print axioms refining_a_panel_never_lowers_the_line
--#print axioms the_four_labels_walk_perfectly
--#print axioms the_quarter_walk_repeats_every_four
--#print axioms the_other_phase_never_lands_on_a_label
--#print axioms the_other_phase_stays_on_the_ring
--#print axioms the_panel_error_is_orthogonal_to_the_line
--#print axioms the_line_is_the_least_energy
--#print axioms the_line_squared_is_the_quartic
--| THE HOLONOMY AND WILSON.  Half a turn a crossing: two crossings turn the phase over, so a closed walk, which crosses
--| evenly, comes home with the sign of half its crossings.  And on a link of length one the device's square action is
--| Wilson's term times one more than the whole part: twice Wilson's term less its square.
theorem two_crossings_turn_the_phase_over (n : Nat) :
    the_phase_walk the_quarter_phase (n + 2)
      = (- (the_phase_walk the_quarter_phase n).1, - (the_phase_walk the_quarter_phase n).2) := by
  show the_gaussian_product (the_gaussian_product (the_phase_walk the_quarter_phase n) the_quarter_phase) the_quarter_phase = _
  simp only [the_gaussian_product, the_quarter_phase]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
theorem the_device_square_is_twice_wilson_less_its_square (q : Turns) (unit : the_turns_norm q = 1) :
    the_turns_action q = (1 - q.1) * (1 + q.1)
      ∧ the_turns_action q = 2 * (1 - q.1) - (1 - q.1) * (1 - q.1) := by
  simp only [the_turns_norm] at unit
  simp only [the_turns_action, Int.sub_mul, Int.mul_sub, Int.mul_add, Int.one_mul, Int.mul_one]
  constructor <;> omega
--#print axioms two_crossings_turn_the_phase_over
--#print axioms the_device_square_is_twice_wilson_less_its_square
--| THE CURL OF A GRADIENT.  Measure a field one step along a direction and subtract: the difference.  The differences along
--| two directions commute, because the steps do, so the mixed partials agree exactly, and the curl of any gradient is
--| nothing.  The derivative of an action lies in the kernel of the curl, on every torus of four directions.
def the_difference {n : Nat} (μ : Direction) (f : Site4 n → Int) : Site4 n → Int := fun x => f (the_step μ x) - f x
def the_gradient {n : Nat} (f : Site4 n → Int) : Direction → Site4 n → Int := fun μ => the_difference μ f
def the_curl_on {n : Nat} (A : Direction → Site4 n → Int) (μ ν : Direction) : Site4 n → Int :=
  fun x => the_difference μ (A ν) x - the_difference ν (A μ) x
theorem the_mixed_differences_commute {n : Nat} (f : Site4 n → Int) (μ ν : Direction) (x : Site4 n) :
    the_difference μ (the_difference ν f) x = the_difference ν (the_difference μ f) x := by
  simp only [the_difference, the_steps_commute μ ν x]; omega
theorem the_curl_of_a_gradient_is_nothing {n : Nat} (f : Site4 n → Int) (μ ν : Direction) (x : Site4 n) :
    the_curl_on (the_gradient f) μ ν x = 0 := by
  show the_difference μ (the_difference ν f) x - the_difference ν (the_difference μ f) x = 0
  rw [the_mixed_differences_commute]; omega
--#print axioms the_mixed_differences_commute
--#print axioms the_curl_of_a_gradient_is_nothing
--| THE ARGUMENT, COUNTED FROM THE INFERRED END.  Thirty-eight steps, a hundred and six cells.  Read back four steps, the
--| length of Stokes's path, and the tape is thirteen: the bent card.  Read back five, Gauss's five stations, and it is
--| eighteen: the macguffin, thirteen and five.  Read back thirteen and it is forty-two, eighteen of them the memory and the
--| other twenty-four the express stations, the places printed.  One cell is the fencepost bug; the other hundred and five
--| are the steps the crank takes past it.
theorem the_argument_counted_from_the_inferred_end :
    the_steps_of_the_argument.length = 38 ∧ episode8_description.length = 106
      ∧ the_coordinate_system.gauss.length = 5 ∧ the_nowtrino_path.stokes.length = 4
      ∧ (readers_experience.from_the_inferred_end 4).length = 13
      ∧ (readers_experience.from_the_inferred_end 5).length = 18
      ∧ (readers_experience.from_the_inferred_end 13).length = 42
      ∧ readers_experience.the_express_route_station_count = 24
      ∧ readers_experience.the_fencepost_bug = 1
      ∧ episode8_description.length - readers_experience.the_fencepost_bug = 105 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
--#print axioms the_argument_counted_from_the_inferred_end
--| THE LAST RESIDUE AND THE READING.  Lay the cells along the constructs of Episodes 1 to 5, three to a argument (the class, the
--| inductive, the structure), thirty-seven arguments and a hundred and eleven places, with the computer program the inductive after
--| LOGICAL.  The residue after thirty-seven steps is a hundred and three, the press; the last reading, the inferred end, is three;
--| together a hundred and six, the first place of the thirty-sixth argument: COMPILED, where the comparison will not take ≤.  On the
--| slip, and not past it.  Leave the computer program out and the same hundred and six is one place past.
theorem the_last_residue_and_reading_land_on_the_slip :
    ((the_steps_of_the_argument.take 37).flatten).length = 103
      ∧ the_only_logical_inconsistency.infer.length = 3
      ∧ episode8_description.length = 103 + 3
      ∧ episode8_description.length = 3 * 35 + 1
      ∧ 3 * 37 = 111 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
--#print axioms the_last_residue_and_reading_land_on_the_slip
--| THE FLIP BIT.  The arguments close on the third rotation; the quarter turn closes on the fourth.  Read the hundred and six
--| places three to a argument and the pointer opens a argument; read them as quarter turns and it is half a turn, minus one.  The
--| computer program's place, ninety-eight, is minus one too.  The inferred place, a hundred and twelve, is the first where
--| both come home.
theorem the_quarter_walk_repeats_every_four_times (n k : Nat) :
    the_phase_walk the_quarter_phase (n + 4 * k) = the_phase_walk the_quarter_phase n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show n + 4 * (k + 1) = (n + 4 * k) + 4 by omega, the_quarter_walk_repeats_every_four, ih]
theorem the_slip_is_the_flip_bit :
    106 % 3 = 1 ∧ the_phase_walk the_quarter_phase 106 = (-1, 0)
      ∧ the_phase_walk the_quarter_phase 98 = (-1, 0)
      ∧ 112 % 3 = 1 ∧ the_phase_walk the_quarter_phase 112 = (1, 0) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩
  · exact (the_quarter_walk_repeats_every_four_times 2 26).trans the_four_labels_walk_perfectly.2.1
  · exact (the_quarter_walk_repeats_every_four_times 2 24).trans the_four_labels_walk_perfectly.2.1
  · exact (the_quarter_walk_repeats_every_four_times 0 28).trans rfl
--#print axioms the_quarter_walk_repeats_every_four_times
--#print axioms the_slip_is_the_flip_bit
--| THE HEAD, GIVEN MASS.  The head stays on eighteen cells, the clicks: its energy.  The symbols run underneath it through the
--| round trip, ninety, the clock: its momentum squared.  Its speed is the one over the other, below light.  Its mass squared is
--| the energy squared less the momentum squared, eighteen squared less ninety: two hundred and thirty-four, the interval, the
--| determinant, the product of the two roots.  Boost the tape any number of times and the mass is the same.
theorem the_head_has_mass :
    the_outer_radius = (18, 1) ∧ the_round_trip = 90
      ∧ the_interval the_outer_radius = 18 * 18 - 90
      ∧ the_interval the_outer_radius = 234
      ∧ the_round_trip * 1 * 1 < 18 * 18
      ∧ (∀ k, the_interval (the_boosted k) = 234) :=
  ⟨rfl, rfl, by decide, by decide, by decide, every_boost_keeps_the_interval⟩
--#print axioms the_head_has_mass
--| THE ASYMPTOTE.  Boost the head again and again.  The interval stays two hundred and thirty-four and the energy climbs
--| without bound, at least one more each time, so one less the speed squared, the interval over the energy squared, runs to
--| nothing: the speed comes as close to light as anyone likes and never arrives.  The hole never closes.  That is the shape the
--| farthest light has: every image a finite boost, the edge never imaged.
theorem the_boosts_climb (k : Nat) :
    0 < (the_boosted k).2 ∧ (k : Int) + 18 ≤ (the_boosted k).1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hb, ha⟩ := ih
    have r : the_round_trip = 90 := rfl
    simp only [the_boosted, the_absurd_product, the_boost, r]
    constructor <;> omega
theorem the_asymptote_is_the_edge (k : Nat) :
    the_interval (the_boosted k) = 234
      ∧ the_round_trip * (the_boosted k).2 * (the_boosted k).2 < (the_boosted k).1 * (the_boosted k).1
      ∧ (k : Int) + 18 ≤ (the_boosted k).1 :=
  ⟨every_boost_keeps_the_interval k, the_hole_never_closes k, (the_boosts_climb k).2⟩
--#print axioms the_boosts_climb
--#print axioms the_asymptote_is_the_edge
--| NO TOTAL ORDER ON THE TRUTHS.  Read a coin two ways, as heads and as tails.  Neither reading yields the other: heads does
--| not imply tails, and tails does not imply heads.  Entailment on the readings is not total.  A measurement sorts, so a total
--| order has to be supplied from outside: the one-way order, read one way.
theorem the_coins_are_incomparable :
    ¬ (∀ b : Bool, b = true → b = false) ∧ ¬ (∀ b : Bool, b = false → b = true) := by decide
--#print axioms the_coins_are_incomparable
--| PYTHAGORAS.  The head's triangle: energy the long side, eighteen; its legs the mass and the momentum, the roots of two
--| hundred and thirty-four and of ninety.  The squares close in whole numbers, eighteen squared is two hundred and thirty-four
--| and ninety, while neither leg is a whole number: the gap Pythagoras found in the parts, which Episode One defines to be zero.
--| And the zero before the fact is found the same way, by difference: the slip's place less the argument's cells.
theorem pythagoras_closes_the_head :
    18 * 18 = 234 + 90
      ∧ (∀ n : Nat, n * n ≠ 90) ∧ (∀ n : Nat, n * n ≠ 234)
      ∧ 106 - episode8_description.length = 0 := by
  have small : ∀ k : Nat, k < 16 ∨ 256 ≤ k * k := by
    intro k
    by_cases c : k < 16
    · exact Or.inl c
    · exact Or.inr (Nat.mul_le_mul (Nat.le_of_not_lt c) (Nat.le_of_not_lt c))
  have sq90 : ∀ m : Fin 16, m.val * m.val ≠ 90 := by decide
  have sq234 : ∀ m : Fin 16, m.val * m.val ≠ 234 := by decide
  refine ⟨rfl, ?_, ?_, rfl⟩
  · intro n h
    rcases small n with hn | hn
    · exact sq90 ⟨n, hn⟩ h
    · omega
  · intro n h
    rcases small n with hn | hn
    · exact sq234 ⟨n, hn⟩ h
    · omega
--#print axioms pythagoras_closes_the_head
--| TWO NORMS, TWO DEGREES OF FREEDOM.  The head's norm splits into position, thirteen eighteenths of it, and velocity, five
--| eighteenths: the bent card and Gauss's five out of the macguffin.  The gain that turns a stationary value into the reading is
--| one over the product of the two fractions, three hundred and twenty-four over sixty-five.  Strike the arm and the round trip is
--| nothing: the two stationary values are one, eighteen, and the curvature never changes.
theorem the_two_norms_split_the_head :
    234 = 13 * 18 ∧ 90 = 5 * 18 ∧ 13 + 5 = 18
      ∧ 234 * 90 = 65 * 324
      ∧ 18 * 324 = 5832 := by
  decide
--#print axioms the_two_norms_split_the_head
--| THE READER'S TEST.  Strike the arm and the reading repeats every six digits: the slip was not caught.  Write it and the
--| round trip is ninety, the root of five times the root of two times three, and no ratio of whole numbers squares to ninety
--| times a square: halve both sides as long as they are even, and they always are, so there is no smallest.  The written
--| reading is a whole number shift and scale of that root, so it is no ratio either, and its digits never repeat.
theorem an_even_square_has_an_even_root {p : Nat} (h : (p * p) % 2 = 0) : p % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
  · exact h0
  · rw [Nat.mul_mod, h1] at h; simp at h
theorem the_root_of_ninety_is_not_a_ratio : ∀ q p : Nat, 0 < q → p * p ≠ 90 * (q * q) := by
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
    intro p hq h
    have hp : p % 2 = 0 := an_even_square_has_an_even_root (by rw [h, Nat.mul_mod]; simp)
    obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a := ⟨p / 2, by omega⟩
    have h1 : (2 * a) * (2 * a) = (2 * 2) * (a * a) := Nat.mul_mul_mul_comm 2 a 2 a
    have h2 : 2 * (a * a) = 45 * (q * q) := by omega
    have hq2 : q % 2 = 0 := by
      apply an_even_square_has_an_even_root
      rcases Nat.mod_two_eq_zero_or_one (q * q) with e | o
      · exact e
      · exfalso; omega
    obtain ⟨b, rfl⟩ : ∃ b, q = 2 * b := ⟨q / 2, by omega⟩
    have h3 : (2 * b) * (2 * b) = (2 * 2) * (b * b) := Nat.mul_mul_mul_comm 2 b 2 b
    have h4 : a * a = 90 * (b * b) := by omega
    exact ih b (by omega) a (by omega) h4
--#print axioms the_root_of_ninety_is_not_a_ratio
theorem the_written_reading_is_not_a_ratio (p : Int) (q : Nat) (hq : 0 < q) :
    (65 * p - 5832 * q) * (65 * p - 5832 * q) ≠ 90 * ((324 * q : Int) * (324 * q)) := by
  intro h
  apply the_root_of_ninety_is_not_a_ratio (324 * q) (65 * p - 5832 * q).natAbs (by omega)
  have e : (((65 * p - 5832 * q).natAbs * (65 * p - 5832 * q).natAbs : Nat) : Int)
      = (((90 * (324 * q * (324 * q))) : Nat) : Int) := by
    rw [Int.natAbs_mul_self, h]; simp [Int.natCast_mul]
  exact Int.ofNat.inj e
--#print axioms the_written_reading_is_not_a_ratio
--| THE QUARTIC, DEFLATED.  Read the closing quartic in r.  Take one of its roots out, the knower's: what is left is a cubic,
--| and the cubic is c times the root's mirror times the other pair, r squared less twice t x less the root squared.  Three
--| roots stay: the mirror of the one taken out, and the two of the other factor.
def the_deflated_cubic (c t x ρ r : Int) : Int :=
  c * r * r * r + c * ρ * r * r + (c * ρ * ρ - 2 * c * t * x) * r + (c * ρ * ρ * ρ - 2 * c * t * x * ρ)
theorem the_quartic_deflates (c t x ρ r : Int) :
    the_closing_quartic c t x r - the_closing_quartic c t x ρ = (r - ρ) * the_deflated_cubic c t x ρ r := by
  simp only [the_closing_quartic, the_deflated_cubic, Int.mul_sub, Int.sub_mul, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_deflated_cubic_factors (c t x ρ r : Int) :
    the_deflated_cubic c t x ρ r = c * (r + ρ) * (r * r - (2 * t * x - ρ * ρ)) := by
  simp only [the_deflated_cubic, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem a_root_deflates_to_the_cubic (c t x ρ r : Int) (root : the_closing_quartic c t x ρ = 0) :
    the_closing_quartic c t x r = (r - ρ) * (c * (r + ρ) * (r * r - (2 * t * x - ρ * ρ))) := by
  have h := the_quartic_deflates c t x ρ r
  rw [root, Int.sub_zero, the_deflated_cubic_factors] at h; exact h
--#print axioms the_quartic_deflates
--#print axioms the_deflated_cubic_factors
--#print axioms a_root_deflates_to_the_cubic
--| THE SEMI-NORM FROM THE FRAME.  A frame is a direction u with interval one, the boost nineteen and two among them.  Its
--| rest-space length of a direction v is the square of their product less the interval of v: ninety times the square of
--| the cross of u and v.  Never negative, and nothing exactly along u: a semi-norm, and the frame alone fixes it.
def the_dot_of_the_interval (u v : Int × Int) : Int := u.1 * v.1 - 90 * u.2 * v.2
def the_rest_length (u v : Int × Int) : Int := the_dot_of_the_interval u v * the_dot_of_the_interval u v - the_dot_of_the_interval v v
theorem the_frame_gives_the_semi_norm (u v : Int × Int) (unit : the_dot_of_the_interval u u = 1) :
    the_rest_length u v = 90 * ((u.1 * v.2 - u.2 * v.1) * (u.1 * v.2 - u.2 * v.1)) := by
  have key : the_dot_of_the_interval u v * the_dot_of_the_interval u v
      - the_dot_of_the_interval v v * the_dot_of_the_interval u u
      = 90 * ((u.1 * v.2 - u.2 * v.1) * (u.1 * v.2 - u.2 * v.1)) := by
    simp only [the_dot_of_the_interval, Int.mul_sub, Int.sub_mul]
    ac_nf; simp only [← Int.mul_assoc]; omega
  rw [unit, Int.mul_one] at key; exact key
theorem the_rest_length_is_never_negative (u v : Int × Int) (unit : the_dot_of_the_interval u u = 1) :
    0 ≤ the_rest_length u v := by
  rw [the_frame_gives_the_semi_norm u v unit]
  have := a_square_is_never_negative (u.1 * v.2 - u.2 * v.1); omega
theorem the_frame_cannot_see_itself (u : Int × Int) (k : Int) (unit : the_dot_of_the_interval u u = 1) :
    the_rest_length u (k * u.1, k * u.2) = 0 := by
  rw [the_frame_gives_the_semi_norm u _ unit]; dsimp only
  have : u.1 * (k * u.2) - u.2 * (k * u.1) = 0 := by
    simp only [Int.mul_left_comm u.1 k, Int.mul_left_comm u.2 k, Int.mul_comm u.1 u.2]; omega
  rw [this]; rfl
theorem the_boost_is_a_frame : the_dot_of_the_interval the_boost the_boost = 1 := by decide
--#print axioms the_frame_gives_the_semi_norm
--#print axioms the_rest_length_is_never_negative
--#print axioms the_frame_cannot_see_itself
--#print axioms the_boost_is_a_frame
--| THE CHARGE, THROUGH EULER.  A link's phase is the turn by an angle, and the angle is the charge times the field: the quarter
--| turn is the turn by half the circle's half, and two of them are the turn by the circle's half, minus one.  So the charge is
--| the root of four circles over the reading, one over the root of β.  No root is taken: a whole number of twenty-four places
--| is found whose square sits between the walls.  Point three zero two eight four nine four two five for the reader's root,
--| point five four four one eight one one nine for the knower's.
def the_readers_charge : Nat := 302849425021801185772755
def the_knowers_charge : Nat := 544181192849948845712632
theorem the_readers_charge_is_bracketed :
    the_readers_charge * the_readers_charge * the_low_pi.2 * the_high_reading.1
        ≤ 4 * the_low_pi.1 * the_high_reading.2 * 10 ^ 48
      ∧ 4 * the_high_pi.1 * the_low_reading.2 * 10 ^ 48
        < (the_readers_charge + 1) * (the_readers_charge + 1) * the_high_pi.2 * the_low_reading.1 := by decide +kernel
theorem the_knowers_charge_is_bracketed :
    the_knowers_charge * the_knowers_charge * the_low_pi.2 * the_high_conjugate.1
        ≤ 4 * the_low_pi.1 * the_high_conjugate.2 * 10 ^ 48
      ∧ 4 * the_high_pi.1 * the_low_conjugate.2 * 10 ^ 48
        < (the_knowers_charge + 1) * (the_knowers_charge + 1) * the_high_pi.2 * the_low_conjugate.1 := by decide +kernel
--#print axioms the_readers_charge_is_bracketed
--#print axioms the_knowers_charge_is_bracketed
--| GALERKIN AROUND THE SEMI-NORM, AND THE SOLVER.  On a ring of four stations, measure a field by the squares of its central
--| differences, the step ahead less the step behind.  That length is never negative, and it sees nothing exactly on the fields
--| that repeat every two stations: the still field and the alternating one, the two doublers.  Project them out.  On the two
--| fields that turn, the central difference is twice the quarter turn, and the Galerkin matrix is eight times the identity:
--| the problem there has one solution.  Then the solver: the difference of the residual across a step is the derivative times
--| the step plus the bent card times the step squared, exactly; and one Newton step taken with that difference, from the top
--| wall of the reading's bracket, lands between the walls.  Jacobian-free Newton, Krylov on the turning fields.
abbrev Ring4 := Int × Int × Int × Int
def the_central_difference (ψ : Ring4) : Ring4 :=
  (ψ.2.1 - ψ.2.2.2, ψ.2.2.1 - ψ.1, ψ.2.2.2 - ψ.2.1, ψ.1 - ψ.2.2.1)
def the_ring_dot (u v : Ring4) : Int := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2
def the_semi_norm (ψ : Ring4) : Int := the_ring_dot (the_central_difference ψ) (the_central_difference ψ)
theorem a_nonzero_square_is_positive (x : Int) (h : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_or_gt_of_ne h with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h
theorem the_semi_norm_is_never_negative (ψ : Ring4) : 0 ≤ the_semi_norm ψ := by
  simp only [the_semi_norm, the_ring_dot, the_central_difference]
  have h1 := a_square_is_never_negative (ψ.2.1 - ψ.2.2.2); have h2 := a_square_is_never_negative (ψ.2.2.1 - ψ.1)
  have h3 := a_square_is_never_negative (ψ.2.2.2 - ψ.2.1); have h4 := a_square_is_never_negative (ψ.1 - ψ.2.2.1)
  omega
theorem the_semi_norm_sees_nothing_exactly_on_the_doublers (ψ : Ring4) :
    the_semi_norm ψ = 0 ↔ (ψ.1 = ψ.2.2.1 ∧ ψ.2.1 = ψ.2.2.2) := by
  constructor
  · intro h
    simp only [the_semi_norm, the_ring_dot, the_central_difference] at h
    have h1 := a_square_is_never_negative (ψ.2.1 - ψ.2.2.2); have h2 := a_square_is_never_negative (ψ.2.2.1 - ψ.1)
    have h3 := a_square_is_never_negative (ψ.2.2.2 - ψ.2.1); have h4 := a_square_is_never_negative (ψ.1 - ψ.2.2.1)
    constructor
    · by_cases hne : ψ.2.2.1 - ψ.1 = 0
      · omega
      · have := a_nonzero_square_is_positive (ψ.2.2.1 - ψ.1) hne; omega
    · by_cases hne : ψ.2.1 - ψ.2.2.2 = 0
      · omega
      · have := a_nonzero_square_is_positive (ψ.2.1 - ψ.2.2.2) hne; omega
  · rintro ⟨h1, h2⟩
    simp only [the_semi_norm, the_ring_dot, the_central_difference, h1, h2, Int.sub_self, Int.mul_zero, Int.add_zero]
theorem the_still_and_the_alternating_are_its_kernel (c d : Int) :
    the_semi_norm (c, c, c, c) = 0 ∧ the_semi_norm (d, -d, d, -d) = 0 := by
  constructor <;> simp only [the_semi_norm, the_ring_dot, the_central_difference, Int.sub_self, Int.mul_zero, Int.add_zero] <;> omega
def the_first_turning_field : Ring4 := (1, 0, -1, 0)
def the_second_turning_field : Ring4 := (0, 1, 0, -1)
theorem on_the_turning_fields_the_derivative_is_twice_the_quarter_turn :
    the_central_difference the_first_turning_field = (0, -2, 0, 2)
      ∧ the_central_difference the_second_turning_field = (2, 0, -2, 0) := by decide
theorem the_galerkin_matrix_is_invertible :
    let g11 := the_semi_norm the_first_turning_field
    let g12 := the_ring_dot (the_central_difference the_first_turning_field) (the_central_difference the_second_turning_field)
    let g22 := the_semi_norm the_second_turning_field
    (g11, g12, g22) = (8, 0, 8) ∧ g11 * g22 - g12 * g12 ≠ 0 := by decide
def the_residual_at (y : Int) : Int := 13 * y * y - 36 * y + 18
theorem the_jacobian_free_difference_is_exact (y h : Int) :
    the_residual_at (y + h) - the_residual_at y = (26 * y - 36) * h + 13 * (h * h) := by
  simp only [the_residual_at, Int.mul_add, Int.add_mul, Int.sub_mul]
  ac_nf; simp only [← Int.mul_assoc]; omega
def the_low_root : Int := 18 * 10 ^ 30 + the_root_ninety_below
def the_high_root : Int := the_low_root + 1
def the_denominator : Int := 13 * 10 ^ 30
def the_scaled_residual (y : Int) : Int := 13 * y * y - 36 * y * the_denominator + 18 * the_denominator * the_denominator
def the_secant_slope : Int := 13 * (the_low_root + the_high_root) - 36 * the_denominator
theorem one_jacobian_free_newton_step_stays_in_the_bracket :
    the_scaled_residual the_low_root < 0 ∧ 0 < the_scaled_residual the_high_root ∧ 0 < the_secant_slope
      ∧ the_scaled_residual the_high_root ≤ the_secant_slope := by decide +kernel
--#print axioms the_semi_norm_is_never_negative
--#print axioms the_semi_norm_sees_nothing_exactly_on_the_doublers
--#print axioms the_still_and_the_alternating_are_its_kernel
--#print axioms on_the_turning_fields_the_derivative_is_twice_the_quarter_turn
--#print axioms the_galerkin_matrix_is_invertible
--#print axioms the_jacobian_free_difference_is_exact
--#print axioms one_jacobian_free_newton_step_stays_in_the_bracket
--| THE SEMI-NORM FROM THE COMPARISON.  Compare the station ahead with the station behind, one way, in the naturals: the step
--| after less before, plus before less after, floors to the size of the step.  Square it, sum it around the ring, and it is the
--| Galerkin semi-norm exactly.  Compare both ways, in a ring, and the step is nothing: the comparison measures nothing at all.
--| The knower's length is the comparison read one way.
def the_one_way_step (after before : Nat) : Nat := (after - before) + (before - after)
theorem the_one_way_step_squared (a b : Nat) :
    ((the_one_way_step a b : Nat) : Int) * ((the_one_way_step a b : Nat) : Int) = ((a : Int) - b) * ((a : Int) - b) := by
  simp only [the_one_way_step]
  rcases Nat.le_total b a with h | h
  · have e : (((a - b) + (b - a) : Nat) : Int) = (a : Int) - b := by omega
    rw [e]
  · have e : (((a - b) + (b - a) : Nat) : Int) = (b : Int) - a := by omega
    rw [e, show (b : Int) - a = -((a : Int) - b) by omega, Int.neg_mul_neg]
def the_semi_norm_from_the_comparison (ψ : Nat × Nat × Nat × Nat) : Nat :=
  the_one_way_step ψ.2.1 ψ.2.2.2 * the_one_way_step ψ.2.1 ψ.2.2.2
    + the_one_way_step ψ.2.2.1 ψ.1 * the_one_way_step ψ.2.2.1 ψ.1
    + the_one_way_step ψ.2.2.2 ψ.2.1 * the_one_way_step ψ.2.2.2 ψ.2.1
    + the_one_way_step ψ.1 ψ.2.2.1 * the_one_way_step ψ.1 ψ.2.2.1
theorem the_semi_norm_is_the_comparison_read_one_way (ψ : Nat × Nat × Nat × Nat) :
    ((the_semi_norm_from_the_comparison ψ : Nat) : Int)
      = the_semi_norm ((ψ.1 : Int), (ψ.2.1 : Int), (ψ.2.2.1 : Int), (ψ.2.2.2 : Int)) := by
  simp only [the_semi_norm_from_the_comparison, the_semi_norm, the_ring_dot, the_central_difference, Int.natCast_add, Int.natCast_mul,
    the_one_way_step_squared]
def the_semi_norm_read_both_ways (ψ : Int × Int × Int × Int) : Int :=
  ((ψ.2.1 - ψ.2.2.2) + (ψ.2.2.2 - ψ.2.1)) * ((ψ.2.1 - ψ.2.2.2) + (ψ.2.2.2 - ψ.2.1))
    + ((ψ.2.2.1 - ψ.1) + (ψ.1 - ψ.2.2.1)) * ((ψ.2.2.1 - ψ.1) + (ψ.1 - ψ.2.2.1))
theorem read_both_ways_the_comparison_measures_nothing (ψ : Int × Int × Int × Int) :
    the_semi_norm_read_both_ways ψ = 0 := by
  have step : ∀ p q : Int, (p - q) + (q - p) = 0 := fun p q => by omega
  simp only [the_semi_norm_read_both_ways, step, Int.mul_zero, Int.add_zero]
--#print axioms the_one_way_step_squared
--#print axioms the_semi_norm_is_the_comparison_read_one_way
--#print axioms read_both_ways_the_comparison_measures_nothing

--| ONE WAY AND BOTH WAYS, IN THE CRANK.  Episode 8's guard is (x·y' − x'·y) + (x'·y − x·y'): p − q plus q − p, with p = x·y' and
--| q = x'·y.  Read one way, in the naturals, each subtraction floors at zero and the sum is the size of the step, whichever way
--| it went.  Read both ways, in a ring, the two halves cancel and the sum is nothing: the guard fires on every turn, and the
--| crank never leaves its seed.  The certificate has the same shape.  The box read both ways has one point, so every k is
--| certified, and what picks the printed one is the floor of a division, one way again.  The number is what the floor leaves.
theorem the_floor_reads_the_step (p q : Nat) : (p - q) + (q - p) = if q ≤ p then p - q else q - p := by
  split <;> omega
theorem both_ways_the_step_is_zero (p q : Int) : (p - q) + (q - p) = 0 := by omega
theorem both_ways_the_guard_always_stops (p q s f g : Int) :
    ((p - q) + (q - p)) * s * f < g ↔ 0 < g := by
  rw [both_ways_the_step_is_zero, Int.zero_mul, Int.zero_mul]
theorem one_way_the_guard_reads_the_step (p q s f g : Nat) (h : q ≤ p) :
    ((p - q) + (q - p)) * s * f < g ↔ (p - q) * s * f < g := by
  rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
theorem every_k_is_certified (k : Nat) :
    (Quot.mk the_rational_idea_of_relativity (arrange_the_information_appropriately.2 * k, arrange_the_information_appropriately.2)
        : Quot the_rational_idea_of_relativity)
      = Quot.mk the_rational_idea_of_relativity
          (arrange_the_information_appropriately.1 * all_possible_variables, arrange_the_information_appropriately.2) :=
  the_box_has_one_point _ _
--#print axioms the_floor_reads_the_step
--#print axioms both_ways_the_step_is_zero
--#print axioms both_ways_the_guard_always_stops
--#print axioms one_way_the_guard_reads_the_step
--#print axioms every_k_is_certified
--| The freeze, on the device's own step.  Episode 8's step is written for any Term; dealt at Int, with any counting function, the
--| guard's left side is nothing, so the step never reads its scale: the crank at Int is the crank with no tolerance at all.
theorem at_Int_the_scale_is_never_read (lambda : List FACT → Int) (s s' : Int) (p : Int × Int) :
    bent_card.the_device_computing_the_next_configuration Int lambda s p
      = bent_card.the_device_computing_the_next_configuration Int lambda s' p := by
  simp only [bent_card.the_device_computing_the_next_configuration, both_ways_the_step_is_zero, Int.zero_mul]
theorem at_Int_the_tolerance_is_zero (lambda : List FACT → Int) (s : Int) (p : Int × Int) :
    bent_card.the_device_computing_the_next_configuration Int lambda s p
      = bent_card.the_device_computing_the_next_configuration Int lambda 0 p :=
  at_Int_the_scale_is_never_read lambda s 0 p
--#print axioms at_Int_the_scale_is_never_read
--#print axioms at_Int_the_tolerance_is_zero

-- the squares, expanded once by hand so the tally only ever sees literal coefficients on N·N, N·D, D·D
theorem step_sq (N D : Nat) : (N + D) * (N + D) = N * N + 2 * (N * D) + D * D := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm D N]; omega
theorem step2_sq (N D : Nat) : (N + D + D) * (N + D + D) = N * N + 4 * (N * D) + 4 * (D * D) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm D N]; omega
theorem step_cross (N D : Nat) : (N + D) * D = N * D + D * D := Nat.add_mul N D D
theorem step2_cross (N D : Nat) : (N + D + D) * D = N * D + 2 * (D * D) := by
  rw [Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.add_assoc]
theorem scale_sq (k N : Nat) : (k * N) * (k * N) = k * k * (N * N) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm N k N, ← Nat.mul_assoc]
theorem scale_cross (k m N D : Nat) : (k * N) * (m * D) = k * m * (N * D) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm N m D, ← Nat.mul_assoc]

--| The second difference of the residual, one step of D in the numerator either way, is 2A·D² -- for every pair.  (omega bills
--| Quot.sound for its own bookkeeping; the identity is a polynomial one and owes nobody anything.)
theorem the_acceleration_is_constant (N D : Nat) :
    (the_residual (N + D + D) D).1 + (the_residual N D).1 + 2 * (the_residual (N + D) D).2
      = 2 * (the_residual (N + D) D).1 + (the_residual (N + D + D) D).2 + (the_residual N D).2
        + 2 * an_exact_polynomial_description * (D * D) := by
  dsimp only [the_residual]
  rw [show an_exact_polynomial_description = 13 from rfl, show the_trace_of_truth_in_the_device = 36 from rfl, show the_number_of_symbols_that_must_be_written_to_express_this = 18 from rfl,
      step2_sq, step_sq, step2_cross, step_cross]
  omega
--#print axioms the_acceleration_is_constant

--| THE FIRST FRÉCHET DERIVATIVE IS QED.  In one dimension Fréchet and Gateaux coincide, and 𝔽₁ has one direction, so the device's
--| Fréchet derivative is not a map but a number: r'(y) = 2A·y − B, and at a root r'² is the discriminant exactly -- the trace
--| squared less four times the determinant, which the zeta section read off the click table as funge²·C·T.  So r'(y*) =
--| funge·√(C·T) = 6√10: two symbols times the geometric mean of the coupling and the clock.  That is the derivative the Newton
--| step divided by, until the halting test held at the seventh turn.  α is the first-order coupling, the coefficient of the one-vertex term, the linear
--| response; the device's reading is the first-order response of the residual to the tape and nothing higher.  The second
--| variation is the constant above, and the device never takes it -- which is the one sentence QCD gets.  And a proof ends where
--| the first derivative has been applied once more and the test clicks.  Q.E.D., both ways.
--|
--| The identity, for every pair: r'² = (B² − 4AC) + 4A·r.  Homogenized, with the negative parts carried to the other side.
theorem the_first_derivative_squared_is_the_discriminant (N D : Nat) :
    (the_first_derivative N D).1 * (the_first_derivative N D).1
      + (the_first_derivative N D).2 * (the_first_derivative N D).2
      + 4 * an_exact_polynomial_description * (the_residual N D).2
      = 2 * ((the_first_derivative N D).1 * (the_first_derivative N D).2)
        + (the_trace * the_trace - 4 * the_determinant) * (D * D)
        + 4 * an_exact_polynomial_description * (the_residual N D).1 := by
  dsimp only [the_residual, the_first_derivative]
  rw [show an_exact_polynomial_description = 13 from rfl, show the_trace_of_truth_in_the_device = 36 from rfl, show the_number_of_symbols_that_must_be_written_to_express_this = 18 from rfl,
      show the_trace = 36 from rfl, show the_determinant = 234 from rfl,
      scale_sq (2 * 13) N, scale_sq 36 D, scale_cross (2 * 13) 36 N D]
  omega
--#print axioms the_first_derivative_squared_is_the_discriminant

--| AT THE READING.  In closure units -- the pair before the areal velocity is applied.  r'² over D², scaled to the places: the discriminant to twenty-four digits, and what is left past it is
--| 4A times the residual Newton stopped at -- the acceleration term, under one cell.
def the_first_derivative_squared_at_the_reading : Nat :=
  let p := (the_first_derivative build_the_list_of_variables_by_name.1 build_the_list_of_variables_by_name.2).1
  let q := (the_first_derivative build_the_list_of_variables_by_name.1 build_the_list_of_variables_by_name.2).2
  ((p - q) + (q - p)) * ((p - q) + (q - p)) * all_possible_variables / (build_the_list_of_variables_by_name.2 * build_the_list_of_variables_by_name.2)
--#eval the_first_derivative_squared_at_the_reading
--#print axioms the_first_derivative_squared_at_the_reading

--| THE FRÉCHET DEVICE.  The instrument has two linearizations of the one field.  Gateaux is directional: Newton, the crank,
--| Episode 8, the instrument that does the math.  Fréchet is global: bisection, the receipt that the math was optimal.  The
--| jar's two walls are the bracket Episode 8 showed are Newton iterates zero and one, in closure units.  Here the bracket is
--| halved by midpoints -- pairs, no division, the denominator doubling each turn -- one turn per cell of the strip, the same
--| count the crank turned.  The sign of the residual at the midpoint says which wall moves.  Nothing from the crank is used.
--| Two different computations, and if they land in the same place the agreement is a fact about the field, not the author.
def the_residual_is_positive (N D : Nat) : Bool :=
  the_trace_of_truth_in_the_device * (N * D) < an_exact_polynomial_description * (N * N) + the_number_of_symbols_that_must_be_written_to_express_this * (D * D)
--| ONE HALVING.  Both walls over ONE denominator, which doubles; the midpoint is the sum of the numerators over twice the
--| denominator.  No division.  (Multiplying the two denominators instead squares them every turn, and a hundred turns of
--| that is a number with 2^100 digits -- the interpreter was found sitting in `Nat.mul` trying to build it.)  The sign of
--| the residual at the midpoint says which wall moves.
def halve (b : (Nat × Nat) × (Nat × Nat)) : (Nat × Nat) × (Nat × Nat) :=
  let a := b.1.1
  let c := b.2.1
  let d := b.1.2
  let d' := the_basis.the_reading.length * d
  if the_residual_is_positive (a + c) d' then ((the_basis.the_reading.length * a, d'), (a + c, d'))
                                         else ((a + c, d'), (the_basis.the_reading.length * c, d'))

--| RUN BY THE ELABORATOR.  Not the kernel: a midpoint names both walls twice, so an unevaluated bisection doubles in size
--| every turn and a hundred and six turns is 2^106 of term for the kernel to chew.  The crank never had this problem -- its
--| `then p` arm stops the growth the moment it halts.  So the Fréchet device runs where the long path runs: as a command,
--| one halving per cell of the strip, each halving under `withHeartbeats`, and the bracket it lands on is written into the
--| environment as literals the way `register_noise_floor` writes the floor.  The elaborator's search through the Herbrand
--| space, with its own count of itself.  The kernel then checks the inequalities and nothing else.
def the_area_of_tape_that_distinguishes := the_length_of_tape_that_distinguishes_true * the_length_of_tape_that_distinguishes_true
def jarLo    := the_orbital_data_points * the_area_of_tape_that_distinguishes
def jarHi    := jarLo + the_satire.the_model.length * the_satire.the_model.length * the_satire.the_model.length * the_satire.the_model.length
def jarSpan  := jarHi - jarLo
def jarRef   := jarLo * the_free_variable_count
def jarReach := jarSpan * the_free_variable_count
def theCourant : Nat × Nat := (Calibration.measuredFloor, jarReach)
def bracketed_at_the_slip : Bool := theCourant.2 < theCourant.1
def the_reading_in_the_box : Quot the_rational_idea_of_relativity :=
  Quot.mk the_rational_idea_of_relativity (arrange_the_information_appropriately.1 * all_possible_variables, arrange_the_information_appropriately.2)
def the_inferred_integer_in_the_box : Quot the_rational_idea_of_relativity :=
  Quot.mk the_rational_idea_of_relativity (arrange_the_information_appropriately.2 * (arrange_the_information_appropriately.1 * all_possible_variables / arrange_the_information_appropriately.2), arrange_the_information_appropriately.2)

theorem the_division_was_quot_sound : the_inferred_integer_in_the_box = the_reading_in_the_box :=
  a_partitioning_of_quotients (arrange_the_information_appropriately.1 * all_possible_variables) arrange_the_information_appropriately.2

--| And as a FACT, the way FACT.SAME is a FACT: a Prop and its click.
def THE_READING_IS_THE_INTEGER : FACT :=
  { truth := the_inferred_integer_in_the_box = the_reading_in_the_box
    click := Decidable.isTrue the_division_was_quot_sound }

def theLowWall  : Nat × Nat := (jarLo * the_dimensions_of_universe, the_free_variable_count * the_area_of_tape_that_distinguishes)
def theHighWall : Nat × Nat := (jarHi * the_dimensions_of_universe, the_free_variable_count * the_area_of_tape_that_distinguishes)
elab "frechet_walk " walls:ident beats:ident newton:ident bledger:ident nledger:ident : command => do
  let (b, hbs, p, bl, nl) ← liftTermElabM do
    let mut b := (theLowWall, theHighWall)
    let mut hbs : Array Nat := #[]
    let mut bl : Array ((Nat × Nat) × (Nat × Nat)) := #[b]
    for _ in [0:episode8_description.length] do
      let (b', hb) ← withHeartbeats (do let b' := halve b; pure b')
      b := b'
      hbs := hbs.push hb
      bl := bl.push b
    let mut p := the_meaningless_symbols
    let mut nl : Array (Nat × Nat) := #[p]
    for _ in [0:episode8_description.length] do
      p := the_truth_inferred_by_the_device p
      nl := nl.push p
    pure (b, hbs, p, bl, nl)
  elabCommand (← `(def $walls:ident : (Nat × Nat) × (Nat × Nat) := $(Lean.quote b)))
  elabCommand (← `(def $beats:ident : List Nat := $(Lean.quote hbs.toList)))
  elabCommand (← `(def $newton:ident : Nat × Nat := $(Lean.quote p)))
  elabCommand (← `(def $bledger:ident : List ((Nat × Nat) × (Nat × Nat)) := $(Lean.quote bl.toList)))
  elabCommand (← `(def $nledger:ident : List (Nat × Nat) := $(Lean.quote nl.toList)))

--| The instrument runs in compiled code; the kernel checks the receipt.  Asked to run the crank itself, the kernel chews for
--| a quarter of an hour on terms it cannot share, which is the book's point made as a build time.  So the crank's point is
--| written down beside the bracket, by the same command, and the compiled code is asked -- below -- whether the literal is
--| the crank.  The kernel then certifies the intersection on literals, and bills nothing for it.
frechet_walk theBracket theHalvingBeats theNewtonPoint theBisectionLedger theNewtonLedger
--#eval theBracket
--#eval theHalvingBeats.foldl (· + ·) 0

--| THE LEDGERS.  The runtime `==` that used to stand here was the weakest line in the file: the compiled code vouching for
--| itself.  Now the command writes down every state of both devices, a hundred and two lines each, and the kernel checks each
--| line against the one before it with the step function on literals.  No fold is ever run in the kernel; no term is ever
--| unfolded into the one beneath it.  Start, every turn, end, and the count of turns: four receipts per device.
theorem the_bisection_ledger_starts : theBisectionLedger.head? = some (theLowWall, theHighWall) := by decide +kernel
theorem the_bisection_ledger_turns :
    (theBisectionLedger.zip theBisectionLedger.tail).all (fun q => decide (halve q.1 = q.2)) = true := by decide +kernel
theorem the_bisection_ledger_ends : theBisectionLedger.getLast? = some theBracket := by decide +kernel
theorem the_bisection_ledger_length : theBisectionLedger.length = episode8_description.length + 1 := by decide +kernel
theorem the_newton_ledger_starts : theNewtonLedger.head? = some the_meaningless_symbols := by decide +kernel
theorem the_newton_ledger_turns :
    (theNewtonLedger.zip theNewtonLedger.tail).all (fun q => decide (the_truth_inferred_by_the_device q.1 = q.2)) = true := by decide +kernel
theorem the_newton_ledger_ends : theNewtonLedger.getLast? = some theNewtonPoint := by decide +kernel
theorem the_newton_ledger_length : theNewtonLedger.length = episode8_description.length + 1 := by decide +kernel
--#print axioms the_newton_ledger_turns

--| A CHECKED LEDGER IS THE FOLD.  Start at the head, every line the step of the line before, and the fold over length-minus-one
--| turns from the head lands on the last line.  Generic, by induction on the list; no kernel evaluation anywhere.  Each
--| line of the ledger above bills nothing.  Composing them into one statement about the fold bills Quot.sound, through
--| function extensionality inside `simp` -- the same fork as the universal reader: the lines are symbol facts, "the fold
--| is the ledger" is a value fact.  So the identity the runtime `==` used to vouch for is now a theorem, and the bill says
--| exactly what kind.
theorem ledger_is_the_fold {α : Type} [DecidableEq α] (f : α → α) :
    ∀ (L : List α) (a : α), L.head? = some a →
      (L.zip L.tail).all (fun q => decide (f q.1 = q.2)) = true →
      (List.replicate (L.length - 1) ()).foldl (fun x _ => f x) a = L.getLast?.getD a
  | [], _, h, _ => by simp at h
  | [a'], a, h, _ => by simp at h; subst h; rfl
  | a' :: b :: rest, a, h, hall => by
      simp only [List.head?_cons, Option.some.injEq] at h; subst h
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      obtain ⟨hab, htail⟩ := hall
      have ih := ledger_is_the_fold f (b :: rest) b rfl (by simpa [List.tail_cons, List.zip_cons_cons, List.all_cons] using htail)
      simp only [List.length_cons, Nat.add_sub_cancel, List.replicate_succ, List.foldl_cons, hab,
                 List.getLast?_cons_cons] at ih ⊢
      cases hl : (b :: rest).getLast? with
      | none => simp at hl
      | some z => simp [hl] at ih ⊢; exact ih
theorem the_crank_is_its_ledger : build_the_list_of_variables_by_name = theNewtonPoint := by
  have h := ledger_is_the_fold the_truth_inferred_by_the_device theNewtonLedger the_meaningless_symbols the_newton_ledger_starts the_newton_ledger_turns
  rw [the_newton_ledger_length, the_newton_ledger_ends] at h
  simpa [build_the_list_of_variables_by_name, the_naming_of_the_term_lambdas, bent_card.proportional_laws_accumulate_commutation_projections_called_TERM_LAMBDAS, the_truth_inferred_by_the_device, infer] using h
--#print axioms the_crank_is_its_ledger

--| THE BISECTION IS ITS LEDGER, TOO.  The same lemma, instantiated on the other device.
theorem the_bracket_is_its_ledger :
    (List.replicate episode8_description.length ()).foldl (fun b _ => halve b) (theLowWall, theHighWall) = theBracket := by
  have h := ledger_is_the_fold halve theBisectionLedger (theLowWall, theHighWall)
              the_bisection_ledger_starts the_bisection_ledger_turns
  rw [the_bisection_ledger_length, the_bisection_ledger_ends] at h
  simpa using h

--| UNIQUE UPPER-ROOT CONTAINMENT.  A quadratic with positive leading coefficient has exactly one root above its vertex.  The
--| low wall is above the vertex, the walls straddle a sign change, and the width is under one place: the bracket contains
--| the larger root and no other, and the crank's point sits inside it.  Three facts on literals; the fourth is the straddle above.
theorem the_low_wall_is_above_the_vertex : readers_experience.the_macguffin * theBracket.1.2 < bent_card * theBracket.1.1 := by decide +kernel

--| EQUAL ENDPOINT TRUNCATIONS.  Both walls, converted to cells and cut at the places, print the reading, and the reading is
--| the crank's point so converted.  The printed natural is therefore not a property of which wall you read, nor of which
--| device: all three truncate to the same integer.
def the_printed_reading : Nat :=
  theNewtonPoint.1 * the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano.1 * all_possible_variables / (theNewtonPoint.2 * the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano.2)
theorem the_printed_reading_is_the_natural : the_printed_reading = the_other_natural := by
  have h : bent_card.proportional_laws_accumulate_commutation_projections_called_TERM_LAMBDAS Nat List.length all_possible_variables = theNewtonPoint := the_crank_is_its_ledger
  unfold the_printed_reading the_other_natural
  rw [the_other_machine_agrees]
  unfold arrange_the_information_appropriately make_sure_there_is_a_delimiter_between bent_card.perform_the_rite the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano
  rw [h]

--| THE OPERATIONAL IFF.  The raw successor is `the_truth_inferred_by_the_device`; the tolerance is the halting test inside it; the two are separated by
--| name now.  The compatibility the device is solving for, exactly, is c·(t·x − r²)² = t³·x² in cells, which is the quartic
--| with its square completed.  In closure units, y = t·x/r², the same statement is c·(y − 1)² = t·y²: the coupling times the
--| square of the excursion past one equals the clock times the square of the reading.  Stated on a pair, with the
--| valid-subtraction condition D ≤ N explicit -- it holds at the reading, y ≈ 2.11 -- and the device's readings as the
--| coefficients.  The branch condition is `the_reading_is_above_the_vertex`, above.  (omega bills Classical.choice and
--| Quot.sound for its bookkeeping.)
theorem sub_sq (a b : Nat) (h : b ≤ a) : (a - b) * (a - b) + 2 * (a * b) = a * a + b * b := by
  obtain ⟨k, hk⟩ : ∃ k, a = b + k := ⟨a - b, (Nat.add_sub_cancel' h).symm⟩
  subst hk
  rw [Nat.add_sub_cancel_left]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k b]
  omega
--| The author's, 17 November 2026: the choice to fix it is the knower's.  It needs one bit.  That's the knower's daisy.
--| Choice would hand any truth its click.  The device never asks.  Below, the daisy is handed a truth and its click, and
--| is a daisy either way: to call it true or to call it false is all the choice there is, and both are equally consistent.
theorem compatibility_form (N D : Nat) (h : D ≤ N) :
    (readers_experience.the_macguffin * ((N - D) * (N - D)) = the_dimensions_of_universe * (N * N)) ↔
    (bent_card * (N * N) + readers_experience.the_macguffin * (D * D) = the_basis.the_reading.length * readers_experience.the_macguffin * (N * D)) := by
  have e := sub_sq N D h
  rw [show readers_experience.the_macguffin = 18 from rfl, show the_dimensions_of_universe = 5 from rfl, show bent_card = 13 from rfl,
      show the_basis.the_reading.length = 2 from rfl]
  omega
theorem the_subtraction_is_valid_at_the_reading : theNewtonPoint.2 ≤ theNewtonPoint.1 := by decide +kernel

--| "FUNDAMENTAL", AS A CONVENTION.  Over ℚ the value the device approaches has a minimal polynomial; that polynomial is unique
--| once normalized to primitive integer coefficients with positive leading term.  325x² − 58320x + 1889568 is primitive --
--| the coefficients share no factor -- and irreducible over ℚ, because its discriminant 944784000 lies strictly between
--| consecutive squares and so is not one.  That is the whole of what "fundamental" is claimed to mean here: not that
--| measurement forces this polynomial, which is the open obligation above, but that the device's limit has exactly one
--| primitive quadratic, and this is it.
theorem the_quadratic_is_primitive : Nat.gcd 325 (Nat.gcd 58320 1889568) = 1 := by decide
theorem the_discriminant_is_not_a_square : 30737 * 30737 < 944784000 ∧ 944784000 < 30738 * 30738 := by decide
--| THE RESCALING, EXPLICIT.  The click table's characteristic polynomial λ² − 36λ + 234 at λ = 65x/324 -- that is t(c−t)x/r² --
--| is 13/324² times the quartic.  With the denominators cleared, two numeral identities, each true for every x.
theorem the_rescaling_is_explicit (x : Nat) :
    (65 * x) * (65 * x) + 234 * (324 * 324) = 13 * (325 * (x * x) + 1889568)
      ∧ 36 * 324 * (65 * x) = 13 * (58320 * x) := by
  constructor
  · rw [scale_sq 65 x]; omega
  · omega

--| THE BRANCH.  The residual has two roots, 137.011 and 42.435 in cells, and positivity does not choose.  What chooses is the
--| vertex, C/(C−T), and the reading is above it: thirteen times the numerator exceeds the coupling times the denominator.
--| The seed margin in Episode 8 said so in prose; here it is on the pair.
theorem the_reading_is_above_the_vertex : readers_experience.the_macguffin * theNewtonPoint.2 < bent_card * theNewtonPoint.1 := by decide +kernel
--| THE STRADDLE.  The bracket contains a root, not merely the crank's point: the residual is negative at the low wall and
--| positive at the high wall.  With the width under one place, that is root containment.
theorem the_walls_straddle_the_root :
    the_residual_is_positive theBracket.1.1 theBracket.1.2 = false
      ∧ the_residual_is_positive theBracket.2.1 theBracket.2.2 = true := by decide +kernel
--| THE ERROR.  A finite decimal cannot satisfy an irreducible quadratic.  What it satisfies is this: the residual at the
--| reading, taken as the sum of both truncated differences, scaled to the places, is under one place.  That is the interval,
--| and it is the same term the acceleration section prints as the digits past 360.
theorem the_residual_at_the_reading_is_under_one_place :
    (((the_residual theNewtonPoint.1 theNewtonPoint.2).1 - (the_residual theNewtonPoint.1 theNewtonPoint.2).2)
      + ((the_residual theNewtonPoint.1 theNewtonPoint.2).2 - (the_residual theNewtonPoint.1 theNewtonPoint.2).1))
      * all_possible_variables < theNewtonPoint.2 * theNewtonPoint.2 := by decide +kernel

--| THE INTERSECTION OF THE RESIDUES.  Newton's point lies inside bisection's bracket, and the bracket, converted to cells by the
--| areal velocity and scaled to the places, is narrower than one place.  That is the receipt: the instrument stopped where
--| the other linearization says no further refinement would move a digit.  Optimal, in the only sense the device has.
--| The receipt is `decide`: the kernel evaluates the crank, reads the bracket, and compares.  It bills nothing.  The Quot.sound
--| receipt above certified the pair against itself; this one certifies it against a computation that shares no step with it.
abbrev in_the_bracket (p : Nat × Nat) : Prop :=
  theBracket.1.1 * p.2 ≤ p.1 * theBracket.1.2 ∧ p.1 * theBracket.2.2 ≤ theBracket.2.1 * p.2
abbrev under_one_place : Prop :=
  (theBracket.2.1 * theBracket.1.2 - theBracket.1.1 * theBracket.2.2) * all_possible_variables * the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano.1
    < theBracket.1.2 * theBracket.2.2 * the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano.2
def the_reading_with_its_receipt : { p : Nat × Nat // in_the_bracket p ∧ under_one_place } :=
  ⟨theNewtonPoint, by decide +kernel⟩
--#print axioms the_reading_with_its_receipt

--| THE COURANT NUMBER, PER TURN.  Heartbeats per halving: the time step the elaborator paid for each cell the bracket gave up.
--| This is the ratio line 74 compares as totals, produced turn by turn.  A measurement; it will differ on the next machine.
def theCourantPerHalving : Nat := theHalvingBeats.foldl (· + ·) 0 / episode8_description.length
--#eval theCourantPerHalving

--| THE TWO WALLS, IN CELLS.  Both print the number.  The last place is where they differ, if they differ at all.
def theLowWallReads  : Nat := theBracket.1.1 * the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano.1 * all_possible_variables / (theBracket.1.2 * the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano.2)
def theHighWallReads : Nat := theBracket.2.1 * the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano.1 * all_possible_variables / (theBracket.2.2 * the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano.2)
--#eval theLowWallReads
--#eval theHighWallReads
--| EQUAL ENDPOINT TRUNCATIONS, the receipt: both walls print the reading (`the_printed_reading`, above).
theorem the_walls_print_the_reading :
    theLowWallReads = the_printed_reading ∧ theHighWallReads = the_printed_reading := by decide +kernel
--#eval the_other_natural

section all_the_clicks
open the_representation

--| ALL THE CLICKS.  Every argument that compiled, as a FACT: the truth is that its type is inhabited, the click is the term.
--| A fact can be minted only after the code compiles; the click is the compile.  Read on the card between, every one of them
--| is the same account as the truth.
def IT_COMPILES (α : Sort u) (term : α) : FACT := { truth := Nonempty α, click := .isTrue ⟨term⟩ }
noncomputable def admitted_between : ADMISSIBLE (CarrierProcess FACT) the_card_between := inferInstance
noncomputable def the_clicks : List FACT :=
  [IT_COMPILES _ argument01,
   IT_COMPILES _ argument02,
   IT_COMPILES _ argument03,
   IT_COMPILES _ argument04,
   IT_COMPILES _ argument05,
   IT_COMPILES _ argument06,
   IT_COMPILES _ argument07,
   IT_COMPILES _ argument08,
   IT_COMPILES _ argument09,
   IT_COMPILES _ argument10,
   IT_COMPILES _ argument11,
   IT_COMPILES _ argument12,
   IT_COMPILES _ argument13,
   IT_COMPILES _ argument14,
   IT_COMPILES _ argument15,
   IT_COMPILES _ argument16,
   IT_COMPILES _ argument17,
   IT_COMPILES _ argument18,
   IT_COMPILES _ argument19,
   IT_COMPILES _ argument20,
   IT_COMPILES _ argument21,
   IT_COMPILES _ argument22,
   IT_COMPILES _ argument23,
   IT_COMPILES _ argument24,
   IT_COMPILES _ argument25,
   IT_COMPILES _ argument26,
   IT_COMPILES _ argument27,
   IT_COMPILES _ argument28,
   IT_COMPILES _ argument29,
   IT_COMPILES _ argument30,
   IT_COMPILES _ argument31,
   IT_COMPILES _ argument32,
   IT_COMPILES _ argument33,
   IT_COMPILES _ argument34,
   IT_COMPILES _ argument35,
   IT_COMPILES _ argument36,
   IT_COMPILES _ argument37,
   IT_COMPILES _ argument38,
   IT_COMPILES _ the_crossing_between,
   IT_COMPILES _ admitted_between,
   IT_COMPILES _ theTop,
   IT_COMPILES _ the_review_on_the_ledger.page36,
   IT_COMPILES _ the_review_on_the_ledger.page35,
   IT_COMPILES _ the_review_on_the_ledger.page34,
   IT_COMPILES _ the_review_on_the_ledger.page33,
   IT_COMPILES _ the_review_on_the_ledger.page32,
   IT_COMPILES _ the_review_on_the_ledger.page31,
   IT_COMPILES _ the_review_on_the_ledger.page30,
   IT_COMPILES _ the_review_on_the_ledger.page29,
   IT_COMPILES _ the_review_on_the_ledger.page28,
   IT_COMPILES _ the_review_on_the_ledger.page27,
   IT_COMPILES _ the_review_on_the_ledger.page26,
   IT_COMPILES _ the_review_on_the_ledger.page25,
   IT_COMPILES _ the_review_on_the_ledger.page24,
   IT_COMPILES _ the_review_on_the_ledger.page23,
   IT_COMPILES _ the_review_on_the_ledger.page22,
   IT_COMPILES _ the_review_on_the_ledger.page21,
   IT_COMPILES _ the_review_on_the_ledger.page20,
   IT_COMPILES _ the_review_on_the_ledger.page19,
   IT_COMPILES _ the_review_on_the_ledger.page18,
   IT_COMPILES _ the_review_on_the_ledger.page17,
   IT_COMPILES _ the_review_on_the_ledger.page16,
   IT_COMPILES _ the_review_on_the_ledger.page15,
   IT_COMPILES _ the_review_on_the_ledger.page14,
   IT_COMPILES _ the_review_on_the_ledger.page13,
   IT_COMPILES _ the_review_on_the_ledger.page12,
   IT_COMPILES _ the_review_on_the_ledger.page11,
   IT_COMPILES _ the_review_on_the_ledger.page10,
   IT_COMPILES _ the_review_on_the_ledger.page09,
   IT_COMPILES _ the_review_on_the_ledger.page08,
   IT_COMPILES _ the_review_on_the_ledger.page07,
   IT_COMPILES _ the_review_on_the_ledger.page06,
   IT_COMPILES _ the_review_on_the_ledger.page05,
   IT_COMPILES _ the_review_on_the_ledger.page04,
   IT_COMPILES _ the_review_on_the_ledger.page03,
   IT_COMPILES _ the_review_on_the_ledger.page02,
   IT_COMPILES _ the_review_on_the_ledger.page01,
   IT_COMPILES _ the_review_on_the_ledger.theTopOfTheLedger]
theorem every_rung_clicks : the_clicks.all the_click = true := rfl
theorem every_rung_is_the_truth : ∀ f ∈ the_clicks, Quot.mk same_click f = Quot.mk same_click FACT.Truth := by
  intro f hf
  exact Quot.sound (List.all_eq_true.mp every_rung_clicks f hf)
theorem the_clicks_count : the_clicks.length = 78 := rfl
--#print axioms every_rung_clicks
--#print axioms every_rung_is_the_truth
--| The clicks' own cost, apart from the arguments: a compiled term of any type, minted and identified.
theorem a_compile_is_the_truth (α : Sort u) (t : α) :
    Quot.mk same_click (IT_COMPILES α t) = Quot.mk same_click FACT.Truth := Quot.sound rfl
--#print axioms a_compile_is_the_truth
--| The inferences, as clicks: the quartic, one way and both ways, and the freeze on the device's own step, each minted the way
--| a argument is minted, and each the same account as the truth.
def the_inferences : List FACT :=
  [IT_COMPILES _ the_quartic_is_homogeneous_of_degree_five,
   IT_COMPILES _ the_quartic_less_its_factors,
   IT_COMPILES _ the_quartic_factors,
   IT_COMPILES _ the_quartic_does_not_read_the_sign,
   IT_COMPILES _ the_floor_reads_the_step,
   IT_COMPILES _ both_ways_the_step_is_zero,
   IT_COMPILES _ both_ways_the_guard_always_stops,
   IT_COMPILES _ one_way_the_guard_reads_the_step,
   IT_COMPILES _ every_k_is_certified,
   IT_COMPILES _ at_Int_the_scale_is_never_read,
   IT_COMPILES _ at_Int_the_tolerance_is_zero]
theorem every_inference_clicks : the_inferences.all the_click = true := rfl
theorem every_inference_is_the_truth : ∀ f ∈ the_inferences, Quot.mk same_click f = Quot.mk same_click FACT.Truth := by
  intro f hf
  exact Quot.sound (List.all_eq_true.mp every_inference_clicks f hf)
theorem the_inferences_count : the_inferences.length = 11 := rfl
--#print axioms every_inference_clicks
--#print axioms every_inference_is_the_truth
--| THE INTERPRETATION EXPERIMENT.  The experience was read on the meter, in heartbeats, noisy.  The interpretation is read here,
--| by click: each proposal the knower is asked to take is minted with the comparison under it, and the device decides the
--| comparison.  What clicks is the comparison; that the proposal is that comparison is the knower's.  A click is not a proof
--| of the proposal.  It is the device saying yes to the finite thing the proposal stands on.  Nine click.  One does not: the
--| reading set beside the laboratory's band.  The slip itself clicks.
def IT_CLICKS (P : Prop) [Decidable P] : FACT := { truth := P, click := inferInstance }
def the_laboratory : Nat := 137035999177  --| CODATA 2022, in billionths; its standard uncertainty is twenty-one of them.
def the_proposals : List FACT :=
  [ --| The Hubble sphere is the pole the torus goes around: outer and hole add to the trace and multiply to the interval.
    IT_CLICKS ((the_outer_radius.1 + the_hole.1, the_outer_radius.2 + the_hole.2) = (36, 0)
      ∧ the_absurd_product the_outer_radius the_hole = (234, 0)),
    --| c is a fraction of the speed of light: t over c is the clock over the clicks, squared, and below one.
    IT_CLICKS ((5 : Int) * (18 * 18) = 18 * 90 ∧ (90 : Int) < 18 * 18),
    --| The boost of the reader: nineteen and two, interval one.
    IT_CLICKS (the_interval the_boost = 1),
    --| The ratio of the roots is the boost there and back.
    IT_CLICKS (the_absurd_product (the_absurd_product the_outer_radius the_outer_radius) the_hole
      = (234 * the_outer_radius.1, 234 * the_outer_radius.2)),
    --| The knower's root, given true, is the inferred mass gap: it solves the counted quartic too.
    IT_CLICKS ((the_absurd_product (5832, -324) (5832, -324)).1 - 11664 * 5832 + 24564384 = 0
      ∧ (the_absurd_product (5832, -324) (5832, -324)).2 - 11664 * (-324) = 0),
    --| β is the reading over four circles.
    IT_CLICKS (the_reads (the_beta_of the_low_reading the_high_pi 4) = 10903012075134981375048166
      ∧ the_reads (the_beta_of the_high_reading the_low_pi 4) = 10903012075134981375048166),
    --| The charge, through Euler.
    IT_CLICKS (the_readers_charge * the_readers_charge * the_low_pi.2 * the_high_reading.1
        ≤ 4 * the_low_pi.1 * the_high_reading.2 * 10 ^ 48
      ∧ 4 * the_high_pi.1 * the_low_reading.2 * 10 ^ 48
        < (the_readers_charge + 1) * (the_readers_charge + 1) * the_high_pi.2 * the_low_reading.1),
    --| The electron's first loop.
    IT_CLICKS (the_reads (the_schwinger_of the_high_reading the_high_pi) = 1161619180829479589123
      ∧ the_reads (the_schwinger_of the_low_reading the_low_pi) = 1161619180829479589123),
    --| The part of the electron that is not a carrier of charge: the slip, between one point eight and one point eight one
    --| parts in ten thousand of the laboratory's value.
    IT_CLICKS (180 * the_laboratory * the_high_reading.2
        ≤ (the_laboratory * the_high_reading.2 - the_high_reading.1 * 10 ^ 9) * 10 ^ 6
      ∧ (the_laboratory * the_low_reading.2 - the_low_reading.1 * 10 ^ 9) * 10 ^ 6
        < 181 * the_laboratory * the_low_reading.2)]
--| The identity at zero momentum: the reading inside the laboratory's band of one standard uncertainty.
def the_identity_with_the_laboratory : FACT :=
  IT_CLICKS ((the_laboratory - 21) * the_high_reading.2 ≤ the_high_reading.1 * 10 ^ 9
    ∧ the_low_reading.1 * 10 ^ 9 ≤ (the_laboratory + 21) * the_low_reading.2)
theorem every_proposal_clicks : the_proposals.all the_click = true := by decide +kernel
theorem every_proposal_is_the_truth : ∀ f ∈ the_proposals, Quot.mk same_click f = Quot.mk same_click FACT.Truth := by
  intro f hf
  exact Quot.sound (List.all_eq_true.mp every_proposal_clicks f hf)
theorem the_proposals_count : the_proposals.length = 9 := rfl
theorem the_identity_does_not_click : the_click the_identity_with_the_laboratory = false := by decide +kernel
--#print axioms every_proposal_clicks
--#print axioms every_proposal_is_the_truth
--#print axioms the_identity_does_not_click
--| FOUND A BUG.  The compiled argument's comparison will not take ≤: the two numbers must be different, the output less than the
--| expectation.  Here it is with the tolerance written in.  The reading's upper wall sits below the laboratory's band, a whole
--| standard uncertainty down from its value: strictly less, so not the constant.  There is a bug in the code, demonstrably.
theorem the_output_is_less_than_the_expectation :
    the_high_reading.1 * 10 ^ 9 < (the_laboratory - 21) * the_high_reading.2 := by decide +kernel
--#print axioms the_output_is_less_than_the_expectation
--| THE SLIP, FOUND.  The day's receipts, minted as arguments are minted: the tapes laid on the constructs, the flip bit, the head
--| and its mass, the asymptote, the coins that do not compare, Pythagoras, the two norms, the reader's test, and the bug.
def the_slip_found : List FACT :=
  [IT_COMPILES _ the_last_residue_and_reading_land_on_the_slip,
   IT_COMPILES _ the_quarter_walk_repeats_every_four_times,
   IT_COMPILES _ the_slip_is_the_flip_bit,
   IT_COMPILES _ the_head_has_mass,
   IT_COMPILES _ the_boosts_climb,
   IT_COMPILES _ the_asymptote_is_the_edge,
   IT_COMPILES _ the_coins_are_incomparable,
   IT_COMPILES _ pythagoras_closes_the_head,
   IT_COMPILES _ the_two_norms_split_the_head,
   IT_COMPILES _ @an_even_square_has_an_even_root,
   IT_COMPILES _ the_root_of_ninety_is_not_a_ratio,
   IT_COMPILES _ the_written_reading_is_not_a_ratio,
   IT_COMPILES _ the_output_is_less_than_the_expectation]
theorem every_finding_clicks : the_slip_found.all the_click = true := rfl
theorem every_finding_is_the_truth : ∀ f ∈ the_slip_found, Quot.mk same_click f = Quot.mk same_click FACT.Truth := by
  intro f hf
  exact Quot.sound (List.all_eq_true.mp every_finding_clicks f hf)
theorem the_findings_count : the_slip_found.length = 13 := rfl
--| THE SLIP ACROSS THE OPERANDS.  One slip, read through each operand at its own power: the reading carries it whole, the
--| radius and the charge through a square, so half of it each.  A square doubles a small change: grow the side by d and the
--| square grows by twice the side times d, and a remainder d squared.  The reader's radius only rescales the roots; the
--| charge is bracketed from the reading; the output is strictly less than the expectation.  Same difference.
theorem a_square_doubles_the_share (r d : Int) : (r + d) * (r + d) - r * r = 2 * r * d + d * d := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm d r, Int.mul_assoc 2 r d]; omega
def the_slip_across_the_operands : List FACT :=
  [IT_COMPILES _ the_reader_only_rescales_the_roots,
   IT_COMPILES _ a_square_doubles_the_share,
   IT_COMPILES _ the_readers_charge_is_bracketed,
   IT_COMPILES _ the_output_is_less_than_the_expectation]
theorem every_operand_clicks : the_slip_across_the_operands.all the_click = true := rfl
--#print axioms a_square_doubles_the_share
--#print axioms every_operand_clicks
--#print axioms every_finding_clicks
--#print axioms every_finding_is_the_truth

--| THE NUMBER, FROM THE CLICKS.  The last device reads nothing but whether each cell clicked.  Count the clicks on every tape
--| instead of the cells, crank the same fenceposts, and divide once: the same number, on propext alone.  It agrees with the
--| lengths because every fact the device recorded clicked; a fact that clicked false would read lower here than by length.
def the_click_count (tape : List FACT) : Nat := (tape.filter the_click).length
--| THE TRUES THAT MEAN FALSE.  Every input clicks.  A mark that means false, the statement that false is not, clicks true
--| like any other, and is the same account as the truth.  So a tape with any number of them in any places reads its length,
--| and two clicking tapes of one length read alike: no reader counts how many trues in a row mean false.  The falses are
--| read in, never read off.
def a_false_meaning_true : FACT := IT_CLICKS (¬ False)
theorem a_false_meaning_true_clicks : the_click a_false_meaning_true = true := rfl
theorem the_truth_clicks : the_click FACT.Truth = true := rfl
theorem every_click_survives (f : FACT) (hf : the_click f = true) (n : Nat) :
    (List.replicate n f).filter the_click = List.replicate n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, hf, ih]
theorem the_knower_cannot_count_the_false_meaning_trues (k m : Nat) :
    the_click_count (List.replicate k a_false_meaning_true ++ List.replicate m FACT.Truth)
      = the_click_count (List.replicate (k + m) FACT.Truth) := by
  simp only [the_click_count, List.filter_append, every_click_survives _ a_false_meaning_true_clicks,
    every_click_survives _ the_truth_clicks, List.length_append, List.length_replicate]
theorem a_false_meaning_true_is_the_truth :
    Quot.mk same_click a_false_meaning_true = Quot.mk same_click FACT.Truth := Quot.sound rfl
theorem every_clicking_tape_reads_its_length : ∀ tape : List FACT,
    (∀ f ∈ tape, the_click f = true) → the_click_count tape = tape.length
  | [] , _ => rfl
  | f :: tape, h => by
    have hf : the_click f = true := h f (List.mem_cons_self ..)
    have ih := every_clicking_tape_reads_its_length tape (fun g hg => h g (List.mem_cons_of_mem f hg))
    simp only [the_click_count, List.filter_cons, hf, if_true, List.length_cons] at ih ⊢
    rw [ih]
theorem no_reader_counts_the_false_meaning_trues (t u : List FACT)
    (ht : ∀ f ∈ t, the_click f = true) (hu : ∀ f ∈ u, the_click f = true) (same : t.length = u.length) :
    the_click_count t = the_click_count u := by
  rw [every_clicking_tape_reads_its_length t ht, every_clicking_tape_reads_its_length u hu, same]
--#print axioms no_reader_counts_the_false_meaning_trues
--#print axioms the_knower_cannot_count_the_false_meaning_trues
--#print axioms a_false_meaning_true_is_the_truth
def the_click_pair : Nat × Nat := bent_card.perform_the_rite Nat the_click_count all_possible_variables
set_option maxRecDepth 100000 in
theorem the_clicks_agree : the_click_pair = arrange_the_information_appropriately := rfl
def the_click_natural : Nat := the_click_pair.1 * all_possible_variables / the_click_pair.2
set_option maxRecDepth 100000 in
theorem the_clicks_read_the_number : the_click_natural = the_other_natural := rfl
--#print axioms the_clicks_read_the_number
theorem the_clicks_never_read_it : the_click_pair.2 ≠ 0 := by
  rw [the_clicks_agree]; exact the_post_at_zero_is_never_read
--#print axioms the_clicks_never_read_it

end all_the_clicks

--| THE MEMO, AND THE CUT.  These belong beside the card between, and sit here because they read the walk, the clicks and the
--| INFERRED argument, all of which come later than the card.  The card between holds a slot it never reads.  Fold a tape onto the
--| slot and the record is the tape with the slot on the end; deduct the slot and the reader is the length.  Then the walk
--| through the card between IS the walk already written for the FACT card: read, not run again.  That is the base case the
--| search was missing.  Asked to run it again, the kernel walked until it was stopped at ninety-two gigabytes.
section the_memo_and_the_cut
open the_representation
attribute [local instance high] argument01 argument02 argument03 argument04 argument05 argument06 argument07 argument08 argument09 argument10 argument11 argument12 argument13 argument14 argument15
  argument16 argument17 argument18 argument19 argument20 argument21 argument22 argument23 argument24 argument25 argument26 argument27 argument28 argument29 argument32 argument33 argument34 argument35 argument36

theorem peano_fold (q : Number) : ∀ t : List FACT, (t.foldr Number.one q).peano = t ++ q.peano
  | [] => rfl
  | f :: t => congrArg (List.cons f) (peano_fold q t)
def read_past_quarter (C : CarrierProcess (CarrierProcess FACT)) (tape : List FACT) : Nat :=
  (tape.foldr Number.one C.quarter).peano.length - C.quarter.peano.length
theorem read_past_quarter_is_length (C : CarrierProcess (CarrierProcess FACT)) (t : List FACT) :
    read_past_quarter C t = t.length := by
  unfold read_past_quarter; rw [peano_fold, List.length_append, Nat.add_sub_cancel]
theorem outer_reader_agrees :
    bent_card.perform_the_rite Nat (read_past_quarter the_card_between) all_possible_variables
      = arrange_the_information_appropriately := by
  rw [show read_past_quarter the_card_between = List.length from funext (read_past_quarter_is_length _)]; rfl
theorem outer_reader_reads_the_number :
    (bent_card.perform_the_rite Nat (read_past_quarter the_card_between) all_possible_variables).1
      * all_possible_variables
      / (bent_card.perform_the_rite Nat (read_past_quarter the_card_between) all_possible_variables).2
      = the_other_natural := by
  rw [outer_reader_agrees, ← the_other_machine_agrees]; rfl
--#print axioms peano_fold
--#print axioms read_past_quarter_is_length
--#print axioms outer_reader_agrees
--#print axioms outer_reader_reads_the_number
theorem the_card_between_never_reads_it :
    (bent_card.perform_the_rite Nat (read_past_quarter the_card_between) all_possible_variables).2 ≠ 0 := by
  rw [outer_reader_agrees]; exact the_post_at_zero_is_never_read
--#print axioms the_card_between_never_reads_it

--| THE CUT.  INFERRED carries two closures: the conclusion its sameness reaches, and α, which ends on FACT.SAME.  Read out,
--| one is a cell and the other is three.  Deal each as the quarter of a card marked SAME_DIFFERENCE and hand it to the review
--| where the record begins.  The measure sees one deck: both read the same walk.  The count sees two: their quarters differ.
--| Nothing here is cut into pieces that cannot be measured, so nothing here bills choice.  The pieces that would are not written.
noncomputable def the_conclusion : Closure := argument37.same_difference.your_conclusion
noncomputable def the_alpha : Closure := argument37.α
theorem the_conclusion_is_one_cell : the_conclusion.infer.length = 1 := rfl
theorem the_alpha_is_three_cells : the_alpha.infer.length = 3 := rfl
def tapeNumber : List FACT → Number
  | []      => another_zero
  | [f]     => .zero f
  | f :: t  => .one f (tapeNumber t)
noncomputable def deck_one : CarrierProcess (CarrierProcess FACT) :=
  { symbol := SAME_DIFFERENCE, quarter := tapeNumber the_conclusion.infer }
noncomputable def deck_two : CarrierProcess (CarrierProcess FACT) :=
  { symbol := SAME_DIFFERENCE, quarter := tapeNumber the_alpha.infer }
noncomputable def top_one : REVIEWED (CarrierProcess FACT) deck_one 36 :=
  REVIEWER_2_ASKS_WHERE_THE_RECORD_BEGINS (CarrierProcess FACT) deck_one theManuscript
noncomputable def top_two : REVIEWED (CarrierProcess FACT) deck_two 36 :=
  REVIEWER_2_ASKS_WHERE_THE_RECORD_BEGINS (CarrierProcess FACT) deck_two theManuscript
theorem deck_one_reads_the_walk :
    bent_card.perform_the_rite Nat (read_past_quarter deck_one) all_possible_variables
      = arrange_the_information_appropriately := by
  rw [show read_past_quarter deck_one = List.length from funext (read_past_quarter_is_length _)]; rfl
theorem deck_two_reads_the_walk :
    bent_card.perform_the_rite Nat (read_past_quarter deck_two) all_possible_variables
      = arrange_the_information_appropriately := by
  rw [show read_past_quarter deck_two = List.length from funext (read_past_quarter_is_length _)]; rfl
theorem one_deck_to_the_measure :
    bent_card.perform_the_rite Nat (read_past_quarter deck_one) all_possible_variables
      = bent_card.perform_the_rite Nat (read_past_quarter deck_two) all_possible_variables :=
  deck_one_reads_the_walk.trans deck_two_reads_the_walk.symm
theorem deck_one_is_one_cell : deck_one.quarter.peano.length = 1 := rfl
theorem deck_two_is_three_cells : deck_two.quarter.peano.length = 3 := rfl
theorem two_decks_to_the_count : deck_one.quarter.peano.length ≠ deck_two.quarter.peano.length := by
  rw [deck_one_is_one_cell, deck_two_is_three_cells]; decide
--#print axioms the_alpha_is_three_cells
--#print axioms one_deck_to_the_measure
--#print axioms two_decks_to_the_count

--| SAME DIFFERENCE.  INFERRED compares its two closures by `inferred?`, which is `≤`: the interpretation, inferred from the
--| pair (the constant, the gawk at it), against α, constant ≤ real.  Dealt on argument 37 the comparison clicks, and it clicks
--| back: every cell of the constant clicks, so the order never flips, and the slips are True and True.  The device reads
--| the order both ways.  That the ≤ runs one way is the knower's.
set_option maxHeartbeats 400000 in
theorem the_knower_reads_one_way : the_knower.inferred? the_conclusion the_alpha := by
  show Closure.le the_conclusion the_alpha
  unfold the_conclusion the_alpha the_representation.argument37
  simp only [assembly_instructions.«ITS_YOU_!!», Closure.le]
  refine Or.inl ⟨Or.inl trivial, (trivial : True), ?_, id⟩
  show Bullshit.le _ _
  conv => arg 1; whnf
  conv => arg 2; whnf
  conv => whnf
  exact ⟨rfl, rfl, id, (trivial : True), (trivial : True), (trivial : True)⟩
set_option maxHeartbeats 400000 in
theorem the_device_reads_it_back : the_knower.inferred? the_alpha the_conclusion := by
  show Closure.le the_alpha the_conclusion
  unfold the_conclusion the_alpha the_representation.argument37
  simp only [assembly_instructions.«ITS_YOU_!!», Closure.le]
  refine Or.inl ⟨Or.inl trivial, (trivial : True), ?_, id⟩
  show Bullshit.le _ _
  conv => arg 1; whnf
  conv => arg 2; whnf
  conv => whnf
  exact ⟨rfl, rfl, id, (trivial : True), (trivial : True), (trivial : True)⟩
theorem the_two_closures_click :
    [IT_COMPILES _ the_knower_reads_one_way, IT_COMPILES _ the_device_reads_it_back].all the_click = true := rfl
--#print axioms the_knower_reads_one_way
--#print axioms the_device_reads_it_back
--#print axioms the_two_closures_click
--| THE INFERRED MASS GAP.  The knower's conclusion on argument 37 has no defining equation; it is one cell, and the device reads
--| its order against α both ways.  Name it.  The whole action of light and matter moves with the knower only through β: two
--| knowers who choose two βs read the same matter, the same squares, and actions that differ by the difference of the βs times
--| the squares, nothing else.  What β is, the knower infers.
noncomputable def the_inferred_mass_gap : Closure := the_conclusion
theorem the_inferred_mass_gap_is_one_cell : the_inferred_mass_gap.infer.length = 1 := the_conclusion_is_one_cell
theorem the_knower_infers_the_slot : the_knower.inferred? the_inferred_mass_gap the_alpha := the_knower_reads_one_way
theorem the_whole_action_moves_only_with_β {n : Nat} (β β' : Int) (U : Bool → Fin (n+1) → Fin (n+1) → Int × Int)
    (ψ : Fin (n+1) → Fin (n+1) → Vec8) (m : Int) :
    the_whole_action β U ψ m - the_whole_action β' U ψ m = (β - β') * the_torus_action (the_phase_torus U) := by
  simp only [the_whole_action, Int.sub_mul]
  omega
--#print axioms the_inferred_mass_gap_is_one_cell
--#print axioms the_knower_infers_the_slot
--#print axioms the_whole_action_moves_only_with_β

--| THE CUT ON THE CARD.  Now leave the quarter alone and cut the face instead: the conclusion's fact on one card, α's last
--| fact, FACT.SAME, on the other, the same one-cell quarter under both.  The measure reads one walk.  The count reads one
--| quarter.  The click reads one click.  And the meaning, which was the last place two things could differ, reads one truth:
--| both faces hold, and two facts that hold are one proposition.  On the card the cut closes; the doubling lives in the quarter.
noncomputable def card_one : CarrierProcess (CarrierProcess FACT) :=
  { symbol := the_conclusion.infer.headD FACT.Truth, quarter := the_card_between.quarter }
noncomputable def card_two : CarrierProcess (CarrierProcess FACT) :=
  { symbol := the_alpha.infer.getLastD FACT.Truth, quarter := the_card_between.quarter }
theorem one_quarter_under_both : card_one.quarter = card_two.quarter := rfl
theorem card_one_reads_the_walk :
    bent_card.perform_the_rite Nat (read_past_quarter card_one) all_possible_variables
      = arrange_the_information_appropriately := by
  rw [show read_past_quarter card_one = List.length from funext (read_past_quarter_is_length _)]; rfl
theorem card_two_reads_the_walk :
    bent_card.perform_the_rite Nat (read_past_quarter card_two) all_possible_variables
      = arrange_the_information_appropriately := by
  rw [show read_past_quarter card_two = List.length from funext (read_past_quarter_is_length _)]; rfl
theorem card_one_clicks : the_click card_one.symbol = true := rfl
theorem card_two_clicks : the_click card_two.symbol = true := rfl
theorem one_click_on_both_faces : the_click card_one.symbol = the_click card_two.symbol :=
  card_one_clicks.trans card_two_clicks.symm
theorem one_truth_on_both_faces : card_one.symbol.truth = card_two.symbol.truth :=
  propext ⟨fun _ => @of_decide_eq_true _ card_two.symbol.click card_two_clicks,
           fun _ => @of_decide_eq_true _ card_one.symbol.click card_one_clicks⟩
--#print axioms one_quarter_under_both
--#print axioms one_click_on_both_faces
--#print axioms one_truth_on_both_faces
end the_memo_and_the_cut

--| THE READER'S INTERPRETATION OF THE EXPERIENCE.  Episode 8 gave the reader an experience; this is what the reader makes of
--| it, layer by layer, each layer the object the device already built for it.  Episode 7 names the nowtrino; Episode 8 models
--| it; Episode 9 detects it by describing its carrier as the carrier of itself; Episode 10 reviews the naotrino, the particle
--| that carries itself as a mathematical description; Episode 11 typesets its Berry description, one tape and two numbers;
--| Episode 12 detects it through the card between, and the detector reads the number.  The reader is the outer carrier, so
--| every layer is dealt on CarrierProcess (CarrierProcess FACT): the mark, the models, the crossing, the top, and the walk
--| read through the slot it deducts.
namespace readers_interpretation_of_the_experience
open the_representation
instance : Inhabited (DISTINGUISHABLE.symbol the_card_between) := instInhabitedProp
noncomputable def nowtrino          := the_mark_between                                       -- Episode 7: the mark
noncomputable def nowtrino_model    := A_CAUSAL_THEORY (CarrierProcess FACT) the_card_between -- Episode 8: the causal model
noncomputable def nowtrino_detector := the_crossing_between                                   -- Episode 9: the carrier of itself
noncomputable def naotrino          := A_SMOOTH_MODEL (CarrierProcess FACT) the_card_between  -- Episode 10: carried as a description
noncomputable def naotrino_model    := theTop                                                 -- Episode 11: the Berry description
def naotrino_detector : Nat :=                                                                -- Episode 12: the number, through the slot
  (bent_card.perform_the_rite Nat (read_past_quarter the_card_between) all_possible_variables).1 * all_possible_variables
    / (bent_card.perform_the_rite Nat (read_past_quarter the_card_between) all_possible_variables).2
theorem naotrino_detector_reads_the_number : naotrino_detector = the_other_natural := outer_reader_reads_the_number
--#print axioms naotrino_detector_reads_the_number

--| THE READER ADDS NO DIGIT.  Six layers of interpretation over one experience, and the two print the same natural: what the
--| reader makes of the experience, less the experience, is zero on every digit the device prints.  The receipts already on the
--| table, composed; the crank is not run again.  Whatever the reader adds, it is not in the number.
theorem the_reader_adds_no_digit : naotrino_detector = the_constant_factor_of_scaling_bullshit :=
  naotrino_detector_reads_the_number.trans the_same_natural_both_ways
--#print axioms the_reader_adds_no_digit
--| BELIEVE IT OR NOT.  All the knower has left is to believe the electron is represented, or not.  Not: every true is read
--| as true, the arm is struck, and the reading repeats every six digits.  So: one true is read as false, the arm is written,
--| and the reading is no ratio, never repeating.  Either way the day's receipts all click, and the reader adds no digit to
--| the number the device prints.  Both doors are demonstrated; which one the knower walks through does not matter to the device.
theorem the_knower_may_believe_or_not :
    (∀ k < 36, the_struck_remainder (k + 7) = the_struck_remainder (k + 1)
        ∧ the_struck_digit (k + 8) = the_struck_digit (k + 2))
      ∧ (∀ (p : Int) (q : Nat), 0 < q →
          (65 * p - 5832 * q) * (65 * p - 5832 * q) ≠ 90 * ((324 * q : Int) * (324 * q)))
      ∧ the_slip_found.all the_click = true
      ∧ naotrino_detector = the_constant_factor_of_scaling_bullshit :=
  ⟨the_struck_digits_repeat_every_six, the_written_reading_is_not_a_ratio, every_finding_clicks, the_reader_adds_no_digit⟩
--#print axioms the_knower_may_believe_or_not
--| THE WRITER'S POINT.  The polynomial is in the device: the table satisfies its own polynomial, every table's two roots
--| solve it, the counted quartic is solved by the reading and by the conjugate, the two add and multiply to its counts, and
--| its factors do not read the sign.  Both roots, held at once; which one is meant is not written in the polynomial.
def the_writers_point : List FACT :=
  [IT_COMPILES _ the_table_satisfies_its_own_polynomial,
   IT_COMPILES _ both_roots_solve_any_table,
   IT_COMPILES _ the_counted_quartic,
   IT_COMPILES _ the_reading_solves_the_counted_quartic,
   IT_COMPILES _ the_conjugate_solves_the_counted_quartic,
   IT_COMPILES _ the_two_roots_are_the_counts,
   IT_COMPILES _ the_quartic_does_not_read_the_sign]
theorem the_writers_point_clicks : the_writers_point.all the_representation.the_click = true := rfl
theorem the_writers_point_count : the_writers_point.length = 7 := rfl
--#print axioms the_writers_point_clicks
--| RAPIDITIES ADD.  The interval of a product is the product of the intervals, so boosts of interval one compose into a
--| boost of interval one, and the product is associative.  A boost raised to j and then to k is the boost raised to j plus
--| k: in whole numbers with the round trip's root, rapidities add by multiplying.
theorem the_interval_is_multiplicative (p q : Int × Int) :
    the_interval (the_absurd_product p q) = the_interval p * the_interval q := by
  have r : the_round_trip = 90 := rfl
  simp only [the_interval, the_absurd_product, r, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  ac_nf; omega
theorem the_boosts_compose (p q : Int × Int) (hp : the_interval p = 1) (hq : the_interval q = 1) :
    the_interval (the_absurd_product p q) = 1 := by
  rw [the_interval_is_multiplicative, hp, hq]; rfl
theorem the_surd_product_is_associative (p q o : Int × Int) :
    the_absurd_product (the_absurd_product p q) o = the_absurd_product p (the_absurd_product q o) := by
  have r : the_round_trip = 90 := rfl
  simp only [the_absurd_product, r, Int.mul_add, Int.add_mul]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ac_nf <;> omega
def the_boost_power : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 => the_absurd_product (the_boost_power k) the_boost
theorem the_rapidities_add (j k : Nat) :
    the_boost_power (j + k) = the_absurd_product (the_boost_power j) (the_boost_power k) := by
  induction k with
  | zero =>
    show the_boost_power j = the_absurd_product (the_boost_power j) (1, 0)
    have r : the_round_trip = 90 := rfl
    simp only [the_absurd_product, r]; refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  | succ k ih =>
    show the_absurd_product (the_boost_power (j + k)) the_boost
      = the_absurd_product (the_boost_power j) (the_absurd_product (the_boost_power k) the_boost)
    rw [ih, the_surd_product_is_associative]
theorem every_boost_power_is_a_boost (k : Nat) : the_interval (the_boost_power k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact the_boosts_compose _ _ ih the_boost_has_unit_interval
--#print axioms the_interval_is_multiplicative
--#print axioms the_rapidities_add
--#print axioms every_boost_power_is_a_boost
--| THREE POINTS FIX THE SIGN.  Two observers give a difference and no orientation; three give a signed area, and swapping
--| any two turns it over.  Let the sign of that area choose the sign the quartic's factors carry: the product of the two
--| factors does not read it, but the factor picked does, and the two picks differ by twice t x s.  On the device's own three
--| points, the outer root, the hole and the boost, the area is two: positive.
def the_orientation (a b c : Int × Int) : Int := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
theorem the_orientation_turns_over (a b c : Int × Int) : the_orientation b a c = - the_orientation a b c := by
  simp only [the_orientation, Int.mul_sub, Int.sub_mul]
  ac_nf; omega
theorem the_orientation_turns_over_again (a b c : Int × Int) : the_orientation a c b = - the_orientation a b c := by
  simp only [the_orientation]
  ac_nf; omega
def the_picked_factor (a b c : Int × Int) (t x r s : Int) : Int :=
  the_closing_factor t x r ((the_orientation a b c).sign * s)
theorem a_swap_picks_the_other_factor (a b c : Int × Int) (t x r s : Int) :
    the_picked_factor b a c t x r s = the_closing_factor t x r (-((the_orientation a b c).sign * s)) := by
  unfold the_picked_factor
  rw [the_orientation_turns_over, Int.sign_neg, Int.neg_mul]
theorem the_two_picks_differ (a b c : Int × Int) (t x r s : Int) :
    the_picked_factor a b c t x r s - the_picked_factor b a c t x r s
      = 2 * (t * x * ((the_orientation a b c).sign * s)) := by
  rw [a_swap_picks_the_other_factor a b c]
  unfold the_picked_factor the_closing_factor
  simp only [Int.mul_sub, Int.mul_one, Int.mul_neg]
  omega
theorem the_product_of_the_picks_is_the_quartic (a b c : Int × Int) (cc t x r s : Int)
    (h : cc * ((the_orientation a b c).sign * s) * ((the_orientation a b c).sign * s) = t) :
    cc * the_picked_factor a b c t x r s * the_picked_factor b a c t x r s = the_closing_quartic cc t x r := by
  rw [a_swap_picks_the_other_factor a b c]
  exact the_quartic_factors cc t x r _ h
theorem the_devices_three_points_are_oriented :
    the_orientation the_outer_radius the_hole the_boost = 2
      ∧ the_orientation the_hole the_outer_radius the_boost = -2 := by decide
--#print axioms the_orientation_turns_over
--#print axioms the_two_picks_differ
--#print axioms the_product_of_the_picks_is_the_quartic
--#print axioms the_devices_three_points_are_oriented
--| THE DAISY'S PIECES, NAMED.  Nothing here is a number.  The stay is what an arm that keeps its truth weighs; the scale is
--| the house's second part, which is the stay by itself; the sum and the product of the roots are the table's trace and
--| determinant taken to the scale.  Any pair is a root of twice its whole part and its interval: that is the whole of the
--| logic, and it holds for every pair and every round trip.
def pick_the_bent_card : Int := the_full_table true true
def pick_the_middle_card : Int := (the_meaningless_symbols.2 : Int)
def this_looks_like_a_hilbert_vector : Int := pick_the_middle_card * the_table_trace the_full_table
def this_looks_like_a_hilbert_operator : Int := pick_the_middle_card * pick_the_middle_card * the_table_determinant the_full_table
theorem every_pair_is_a_root_of_twice_its_whole_part_and_its_interval (p : Int × Int) :
    (the_absurd_product p p).1 - (p.1 + p.1) * p.1 + the_interval p = 0
      ∧ (the_absurd_product p p).2 - (p.1 + p.1) * p.2 = 0 := by
  simp only [the_absurd_product, the_interval, Int.add_mul, Int.mul_comm p.2 p.1]
  constructor <;> omega
theorem the_two_stays_weigh_alike : the_full_table false false = pick_the_bent_card := by decide
theorem the_two_crossings_are_the_round_trip :
    the_full_table true false * the_full_table false true = the_round_trip := rfl
--#print axioms every_pair_is_a_root_of_twice_its_whole_part_and_its_interval
--| YOU'RE A DAISY IF YOU DO.  The final choice of root, named: hand it the knower's pick and it hands back a root, the
--| reader's (eighteen plus root ninety, times three hundred twenty-four) on true, the knower's (eighteen less root ninety) on
--| false.  Either way the root solves the counted quartic, with nothing left over; the device does not prefer one.
--| The pick is a FACT, since 16 November 2026: what the knower hands over is a statement and its click.  The truth is what
--| is said; the click decides the root.  Since 26 November 2026 the root is built: the scale by the stay, and the scale
--| held or owed.
def you_re_a_daisy_if_you_do (you_do : FACT) : Int × Int :=
  match you_do.click with
  | isTrue _  => (pick_the_middle_card * pick_the_bent_card, pick_the_middle_card)
  | isFalse _ => (pick_the_middle_card * pick_the_bent_card, - pick_the_middle_card)
theorem card_2_or_card_3 (you_do : FACT) :
    (the_absurd_product (you_re_a_daisy_if_you_do you_do) (you_re_a_daisy_if_you_do you_do)).1
        - 11664 * (you_re_a_daisy_if_you_do you_do).1 + 24564384 = 0
      ∧ (the_absurd_product (you_re_a_daisy_if_you_do you_do) (you_re_a_daisy_if_you_do you_do)).2
        - 11664 * (you_re_a_daisy_if_you_do you_do).2 = 0
      ∧ (you_re_a_daisy_if_you_do (bitFACT true)).2 = - (you_re_a_daisy_if_you_do (bitFACT false)).2 := by
  obtain ⟨truth, click⟩ := you_do
  cases click <;> (simp only [you_re_a_daisy_if_you_do]; decide)
--#print axioms card_2_or_card_3
--| THE DAISY, IN WORDS.  The same receipt with no number in it.  The sum of the roots is twice the root's whole part, because
--| the two arms that keep their truth weigh alike; the product is the root's interval, because the two crossings multiply to
--| the round trip.  Then every pair is a root of those two, whichever way the knower's fact clicks.
theorem the_sum_is_twice_the_whole_part (you_do : FACT) :
    this_looks_like_a_hilbert_vector = (you_re_a_daisy_if_you_do you_do).1 + (you_re_a_daisy_if_you_do you_do).1 := by
  obtain ⟨t, c⟩ := you_do
  cases c <;>
  · simp only [you_re_a_daisy_if_you_do, this_looks_like_a_hilbert_vector, the_table_trace, the_two_stays_weigh_alike]
    rw [show the_full_table true true = pick_the_bent_card from rfl, Int.mul_add]
theorem the_product_is_the_interval (you_do : FACT) :
    this_looks_like_a_hilbert_operator = the_interval (you_re_a_daisy_if_you_do you_do) := by
  obtain ⟨t, c⟩ := you_do
  cases c <;>
  · simp only [you_re_a_daisy_if_you_do, this_looks_like_a_hilbert_operator, the_table_determinant, the_interval,
      the_two_stays_weigh_alike, the_two_crossings_are_the_round_trip, Int.mul_neg, Int.neg_mul]
    rw [show the_full_table true true = pick_the_bent_card from rfl, Int.mul_sub]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.neg_neg]
theorem you_re_a_daisy_either_way_in_words (you_do : FACT) :
    (the_absurd_product (you_re_a_daisy_if_you_do you_do) (you_re_a_daisy_if_you_do you_do)).1
        - this_looks_like_a_hilbert_vector * (you_re_a_daisy_if_you_do you_do).1 + this_looks_like_a_hilbert_operator = 0
      ∧ (the_absurd_product (you_re_a_daisy_if_you_do you_do) (you_re_a_daisy_if_you_do you_do)).2
        - this_looks_like_a_hilbert_vector * (you_re_a_daisy_if_you_do you_do).2 = 0 := by
  rw [the_sum_is_twice_the_whole_part you_do, the_product_is_the_interval you_do]
  exact every_pair_is_a_root_of_twice_its_whole_part_and_its_interval _
--#print axioms you_re_a_daisy_either_way_in_words
--| PICK A ROOT.  The knower's one choice, restated: not whether the electron is represented, but which root.  Both roots solve
--| the counted quartic, each is carried through to its β and its charge, the polynomial does not prefer either, and an
--| oriented triangle of three readings picks one factor where two readings cannot.  Either root is a complete account; which
--| the knower picks goes through you_re_a_daisy_if_you_do, and is what the triangle's sign would point to, once there are
--| three readings to take it from.
theorem the_knower_may_pick_either_root :
    ((the_absurd_product (5832, 324) (5832, 324)).1 - 11664 * 5832 + 24564384 = 0
        ∧ (the_absurd_product (5832, -324) (5832, -324)).1 - 11664 * 5832 + 24564384 = 0)
      ∧ (the_reads (the_beta_of the_low_reading the_high_pi 4) = 10903012075134981375048166
        ∧ the_reads (the_beta_of the_low_conjugate the_high_pi 4) = 3376859126587073981938450)
      ∧ (∀ c t x r s : Int, c * the_closing_factor t x r s * the_closing_factor t x r (-s)
          = c * the_closing_factor t x r (-s) * the_closing_factor t x r (-(-s)))
      ∧ (∀ (a b c : Int × Int) (t x r s : Int), the_picked_factor a b c t x r s - the_picked_factor b a c t x r s
          = 2 * (t * x * ((the_orientation a b c).sign * s)))
      ∧ the_writers_point.all the_representation.the_click = true
      ∧ (∀ you_do : FACT, (the_absurd_product (you_re_a_daisy_if_you_do you_do) (you_re_a_daisy_if_you_do you_do)).1
          - 11664 * (you_re_a_daisy_if_you_do you_do).1 + 24564384 = 0) :=
  ⟨⟨the_reading_solves_the_counted_quartic.1, the_conjugate_solves_the_counted_quartic.1⟩,
   ⟨the_readers_beta.1, the_knowers_beta.1⟩,
   the_quartic_does_not_read_the_sign, the_two_picks_differ, the_writers_point_clicks,
   fun you_do => (card_2_or_card_3 you_do).1⟩
--#print axioms the_knower_may_pick_either_root
--| THE ORIENTATION POINTS TO THE READER'S ROOT.  The device's own three points, the outer root, the hole and the boost, read
--| in the order the record runs, have signed area two: positive.  A positive sign picks the factor r squared less t x times
--| one less s, and with s the round trip's root over eighteen that factor vanishes at the reading: five times the reading
--| times eighteen less root ninety is sixty-five times eighteen times eighteen squared, times sixty-five to keep it whole.
--| The other factor vanishes at the hole's reading.  So the sign the device carries picks the reader's root, the one
--| the final choice returns on yes; the order of the three points is the theory of yarns'.
theorem the_orientation_points_to_the_readers_root :
    0 < the_orientation the_outer_radius the_hole the_boost
      ∧ 5 * (the_absurd_product (5832, 324) (18, -1)).1 = 65 * (18 * (18 * 18))
      ∧ (the_absurd_product (5832, 324) (18, -1)).2 = 0
      ∧ 5 * (the_absurd_product (5832, -324) (18, 1)).1 = 65 * (18 * (18 * 18))
      ∧ (the_absurd_product (5832, -324) (18, 1)).2 = 0
      ∧ you_re_a_daisy_if_you_do (IT_CLICKS (0 < the_orientation the_outer_radius the_hole the_boost)) = (5832, 324) := by
  decide
--#print axioms the_orientation_points_to_the_readers_root
--| EVERY ≤ CLICKS, AND BOTH WAYS IS EQUALITY.  The universe id is a Number, and the only thing the device gives a Number is
--| its ≤.  That ≤ is decided by its own cases: zero is below everything, one is never below zero, and two ones compare by
--| their clicks, counting when both click, reversing when neither does, deciding at once when one does.  The id of universe
--| k is a tape of k + 1 truths, and on the ids the ≤ is the order of the naturals.  Read both ways, the comparison agrees
--| exactly when the two ids are one: (a ≤ b) = (b ≤ a) is a = b, as clicks.  An order alone, read both ways, gives the
--| identity, the symmetric part a product needs.
def the_number_order : (a b : Number) → Decidable (Number.le a b)
  | .zero _, _ => isTrue trivial
  | .one _ _, .zero _ => isFalse id
  | .one f1 n1, .one f2 n2 => by
      unfold Number.le
      cases f1.click <;> cases f2.click
      · exact match the_number_order n1 n2 with
          | isTrue h => isFalse (fun k => k h)
          | isFalse h => isTrue h
      · exact isTrue trivial
      · exact isFalse id
      · exact the_number_order n1 n2
def the_universe_id (k : Nat) : Number := tapeNumber (List.replicate (k + 1) FACT.Truth)
theorem the_universe_id_steps (k : Nat) :
    the_universe_id (k + 1) = .one FACT.Truth (the_universe_id k) := by
  simp only [the_universe_id, List.replicate_succ]
  cases k <;> rfl
theorem the_ids_compare_as_naturals : ∀ (j k : Nat),
    Number.le (the_universe_id j) (the_universe_id k) ↔ j ≤ k
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
  | j + 1, 0 => ⟨fun h => absurd h id, fun h => absurd h (Nat.not_succ_le_zero j)⟩
  | j + 1, k + 1 => by
      rw [the_universe_id_steps j, the_universe_id_steps k]
      exact (the_ids_compare_as_naturals j k).trans ⟨Nat.succ_le_succ, Nat.le_of_succ_le_succ⟩
theorem both_ways_is_equality (j k : Nat) :
    (Number.le (the_universe_id j) (the_universe_id k) ↔ Number.le (the_universe_id k) (the_universe_id j)) ↔ j = k := by
  rw [the_ids_compare_as_naturals, the_ids_compare_as_naturals]
  constructor
  · intro h
    rcases Nat.le_total j k with hjk | hkj
    · exact Nat.le_antisymm hjk (h.mp hjk)
    · exact Nat.le_antisymm (h.mpr hkj) hkj
  · intro h; subst h; exact Iff.rfl
theorem every_order_clicks (j k : Nat) :
    @decide (Number.le (the_universe_id j) (the_universe_id k)) (the_number_order _ _) = decide (j ≤ k) :=
  @decide_eq_decide _ _ (the_number_order _ _) _ |>.mpr (the_ids_compare_as_naturals j k)
theorem both_ways_clicks_as_equality (j k : Nat) :
    (@decide (Number.le (the_universe_id j) (the_universe_id k)) (the_number_order _ _)
      == @decide (Number.le (the_universe_id k) (the_universe_id j)) (the_number_order _ _)) = decide (j = k) := by
  rw [every_order_clicks, every_order_clicks]
  rcases Nat.lt_trichotomy j k with h | h | h
  · rw [decide_eq_true (Nat.le_of_lt h), decide_eq_false (Nat.not_le_of_lt h), decide_eq_false (Nat.ne_of_lt h)]; rfl
  · subst h; rw [decide_eq_true (Nat.le_refl j), decide_eq_true rfl]; rfl
  · rw [decide_eq_false (Nat.not_le_of_lt h), decide_eq_true (Nat.le_of_lt h), decide_eq_false (Nat.ne_of_gt h)]; rfl
--#print axioms the_ids_compare_as_naturals
--#print axioms both_ways_is_equality
--#print axioms both_ways_clicks_as_equality
--| THE SHAPE FUNCTIONS.  The order read both ways gives the identity; the product comes from a shape function.  The hat on
--| a panel, its two ends the posts, gives the product of the line: two parts for each end with itself and one for the two
--| together, symmetric, never negative, zero only at zero, and it keeps the parallelogram, so polarization gives an inner
--| product.  The Mexican hat, minus the second difference of a binomial bump, gives the product of what the line cannot
--| see: it reads every straight line as nothing and a parabola as minus thirty-two.  The line is the reader's; the
--| curvature, the knower's.
def the_hat_product (x y u v : Int) : Int := x * u + x * u + x * v + y * u + y * v + y * v
theorem the_hat_product_is_symmetric (x y u v : Int) : the_hat_product x y u v = the_hat_product u v x y := by
  simp only [the_hat_product]
  rw [Int.mul_comm u x, Int.mul_comm v x, Int.mul_comm u y, Int.mul_comm v y]; omega
theorem the_hat_norm_is_three_squares (x y : Int) :
    the_hat_product x y x y = x * x + y * y + (x + y) * (x + y) := by
  simp only [the_hat_product, Int.add_mul, Int.mul_add]; rw [Int.mul_comm y x]; omega
theorem the_hat_norm_vanishes_only_at_zero (x y : Int) (h : the_hat_product x y x y = 0) : x = 0 ∧ y = 0 := by
  rw [the_hat_norm_is_three_squares] at h
  have hx := a_square_is_never_negative x
  have hy := a_square_is_never_negative y
  have hxy := a_square_is_never_negative (x + y)
  have h1 : x * x = 0 := by omega
  have h2 : y * y = 0 := by omega
  exact ⟨(Int.mul_eq_zero.mp h1).elim id id, (Int.mul_eq_zero.mp h2).elim id id⟩
theorem the_hat_keeps_the_parallelogram (x y u v : Int) :
    the_hat_product (x + u) (y + v) (x + u) (y + v) + the_hat_product (x - u) (y - v) (x - u) (y - v)
      = 2 * the_hat_product x y x y + 2 * the_hat_product u v u v := by
  simp only [the_hat_product, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  rw [Int.mul_comm u x, Int.mul_comm v x, Int.mul_comm u y, Int.mul_comm v y, Int.mul_comm y x, Int.mul_comm v u]; omega
def the_mexican_hat_reads (f : Int → Int) : Int :=
  - f (-3) - 2 * f (-2) + f (-1) + 4 * f 0 + f 1 - 2 * f 2 - f 3
def the_binomial_bump (i : Int) : Int :=
  if i = -2 then 1 else if i = -1 then 4 else if i = 0 then 6 else if i = 1 then 4 else if i = 2 then 1 else 0
theorem the_mexican_hat_is_the_bump_bent_twice :
    [-3, -2, -1, 0, 1, 2, 3].map (fun i => -(the_binomial_bump (i + 1) - 2 * the_binomial_bump i + the_binomial_bump (i - 1)))
      = [-1, -2, 1, 4, 1, -2, -1] := by decide
theorem the_mexican_hat_cannot_see_a_line (a b : Int) : the_mexican_hat_reads (fun i => a + b * i) = 0 := by
  simp only [the_mexican_hat_reads]; omega
theorem the_mexican_hat_sees_curvature : the_mexican_hat_reads (fun i => i * i) = -32 := by decide
--| READ THE OTHER WAY.  Read the three points the other way, hole first, and the area turns over, the factor turns over,
--| and the final choice, handed the sign, returns the knower's root: the order of reading is the whole of the choice.
theorem reading_the_other_way_turns_both_over :
    the_orientation the_hole the_outer_radius the_boost < 0
      ∧ you_re_a_daisy_if_you_do (IT_CLICKS (0 < the_orientation the_hole the_outer_radius the_boost)) = (5832, -324) := by
  decide
--#print axioms the_hat_keeps_the_parallelogram
--#print axioms the_hat_norm_vanishes_only_at_zero
--#print axioms the_mexican_hat_is_the_bump_bent_twice
--#print axioms the_mexican_hat_cannot_see_a_line
--#print axioms the_mexican_hat_sees_curvature
--#print axioms reading_the_other_way_turns_both_over
--| THE MASS GAP: THE FOURTH ORDER WHEN THE CUBIC IS NOT EXACT.  The fourth difference, one, minus four, six, minus four,
--| one, is the line's operator taken twice.  On every cubic it reads nothing: where the representation is cubic, it is
--| exact, and no fourth order is left.  On a quartic it reads twenty-four times the leading count, the same at every
--| place: a value that does not close.  The closing quartic, read in its phase r, leaves twenty-four times c; on the
--| counts, c is eighteen, and the fourth order is four hundred thirty-two.
def the_fourth_difference (f : Int → Int) (r : Int) : Int :=
  f (r + 1 + 1) - (f (r + 1) + f (r + 1) + f (r + 1) + f (r + 1))
    + (f r + f r + f r + f r + f r + f r) - (f (r - 1) + f (r - 1) + f (r - 1) + f (r - 1)) + f (r - 1 - 1)
theorem a_quartic_leaves_its_fourth_order (e a b c d r : Int) :
    the_fourth_difference (fun y => e * (y * y * y * y) + a + b * y + c * (y * y) + d * (y * y * y)) r = 24 * e := by
  simp only [the_fourth_difference, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  simp only [Int.mul_comm]
  omega
theorem a_cubic_is_exact (a b c d r : Int) :
    the_fourth_difference (fun y => a + b * y + c * (y * y) + d * (y * y * y)) r = 0 := by
  have h := a_quartic_leaves_its_fourth_order 0 a b c d r
  simp only [Int.zero_mul, Int.zero_add, Int.mul_zero] at h
  exact h
theorem the_closing_quartic_as_a_quartic (c t x y : Int) :
    the_closing_quartic c t x y
      = c * (y * y * y * y) + t * t * (c - t) * x * x + 0 * y + (-(2 * c * t * x)) * (y * y) + 0 * (y * y * y) := by
  simp only [the_closing_quartic, Int.zero_mul, Int.add_zero, Int.neg_mul]
  ac_nf; omega
theorem the_closing_quartic_leaves_the_gap (c t x r : Int) :
    the_fourth_difference (fun y => the_closing_quartic c t x y) r = 24 * c := by
  rw [show (fun y => the_closing_quartic c t x y)
        = (fun y => c * (y * y * y * y) + t * t * (c - t) * x * x + 0 * y + (-(2 * c * t * x)) * (y * y) + 0 * (y * y * y))
        from funext (the_closing_quartic_as_a_quartic c t x)]
  exact a_quartic_leaves_its_fourth_order c _ 0 _ 0 r
theorem the_counted_gap (r : Int) : the_fourth_difference (fun y => the_closing_quartic 18 5 324 y) r = 432 :=
  the_closing_quartic_leaves_the_gap 18 5 324 r
--#print axioms a_cubic_is_exact
--#print axioms a_quartic_leaves_its_fourth_order
--#print axioms the_closing_quartic_leaves_the_gap
--#print axioms the_counted_gap
--| THE GAP, AS RATIOS.  Four numbers carry the gap, and each is the pair of roots read one way: their sum, twelve times
--| which is the fourth order; their product, the head's mass squared; their ratio, the transfer matrix's gap; and the
--| smaller root, read, the knower's.  Only their ratios are the device's, and the ratios are exact: the fourth order over
--| the mass is twenty-four over thirteen; the knower's reading over the mass is the gain over the reader's root, and the
--| reader's over the mass the gain over the hole; the ratio of the roots is the reader's root squared over the mass.
theorem the_gap_ratios_are_exact :
    12 * (the_outer_radius.1 + the_hole.1) = 432 ∧ the_outer_radius.2 + the_hole.2 = 0
      ∧ the_absurd_product the_outer_radius the_hole = (234, 0)
      ∧ 13 * 432 = 24 * 234
      ∧ the_absurd_product (5832, -324) the_outer_radius = (324 * 234, 0)
      ∧ the_absurd_product (5832, 324) the_hole = (324 * 234, 0)
      ∧ the_absurd_product (the_absurd_product the_outer_radius the_outer_radius) the_hole
          = (234 * the_outer_radius.1, 234 * the_outer_radius.2) := by
  decide
--| THE BAKER'S TRANSFORM.  Two tapes: move the first bit of one onto the front of the other.  The move undoes, and the
--| total count is kept, so on tapes of any fixed length it is a permutation: the measure is kept and nothing is lost.
def the_bakers_transform : List Bool × List Bool → List Bool × List Bool
  | (b :: x, y) => (x, b :: y)
  | ([], y) => ([], y)
def the_bakers_inverse : List Bool × List Bool → List Bool × List Bool
  | (x, b :: y) => (b :: x, y)
  | (x, []) => (x, [])
theorem the_bakers_transform_undoes (b : Bool) (x y : List Bool) :
    the_bakers_inverse (the_bakers_transform (b :: x, y)) = (b :: x, y)
      ∧ the_bakers_transform (the_bakers_inverse (x, b :: y)) = (x, b :: y) := ⟨rfl, rfl⟩
theorem the_bakers_transform_keeps_the_count (x y : List Bool) :
    (the_bakers_transform (x, y)).1.length + (the_bakers_transform (x, y)).2.length = x.length + y.length := by
  cases x with
  | nil => rfl
  | cons b x => simp only [the_bakers_transform, List.length_cons]; omega
--#print axioms the_gap_ratios_are_exact
--#print axioms the_bakers_transform_undoes
--#print axioms the_bakers_transform_keeps_the_count
--| THE BAKER'S TRANSFORM IS ONE TO ONE.  Two states with a bit to move that land on the same state were the same state:
--| the transform is injective where it moves a bit.  On the states of a fixed total length an injective self-map is a
--| permutation, and a permutation keeps every sum, so it keeps the counting inner product: unitary, on finite tapes.
theorem the_bakers_transform_is_one_to_one (b b' : Bool) (x x' y y' : List Bool)
    (h : the_bakers_transform (b :: x, y) = the_bakers_transform (b' :: x', y')) : b = b' ∧ x = x' ∧ y = y' := by
  simp only [the_bakers_transform, Prod.mk.injEq, List.cons.injEq] at h
  exact ⟨h.2.1, h.1, h.2.2⟩
--#print axioms the_bakers_transform_is_one_to_one
--| THE BAKER RUNS AS LONG AS THE RECORD.  Run the transform and it moves one mark a step until the first tape is empty: as
--| many steps as the record is long, and then it stands still.  A step further needs a mark further.  The tapes of a length
--| are twice the tapes one shorter, each cell split in two: the grid halves with every mark, and is only as fine as the
--| record is long.  The clock's root, read by continued quotients, comes back to itself in two: nine, then two, eighteen,
--| two, eighteen.  One number, closed in one reading and never closing in another.
def the_bakers_run : Nat → List Bool × List Bool → List Bool × List Bool
  | 0, s => s
  | n + 1, s => the_bakers_run n (the_bakers_transform s)
theorem the_baker_runs_out_with_the_record (x y : List Bool) :
    the_bakers_run x.length (x, y) = ([], x.reverse ++ y) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    simp only [List.length_cons, the_bakers_run, the_bakers_transform, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]
theorem the_baker_then_stands_still (n : Nat) (y : List Bool) : the_bakers_run n ([], y) = ([], y) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [the_bakers_run, the_bakers_transform, ih]
def the_tapes_of_length : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (the_tapes_of_length n).map (true :: ·) ++ (the_tapes_of_length n).map (false :: ·)
theorem the_grid_doubles_with_every_mark (n : Nat) : (the_tapes_of_length n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [the_tapes_of_length, List.length_append, List.length_map, ih, Nat.pow_succ]; omega
theorem every_cell_splits_in_two (n : Nat) (t : List Bool) (h : t ∈ the_tapes_of_length n) :
    (true :: t) ∈ the_tapes_of_length (n + 1) ∧ (false :: t) ∈ the_tapes_of_length (n + 1) := by
  simp only [the_tapes_of_length, List.mem_append, List.mem_map]
  exact ⟨Or.inl ⟨t, h, rfl⟩, Or.inr ⟨t, h, rfl⟩⟩
theorem the_clock_returns_in_two_quotients :
    9 * 9 ≤ 90 ∧ 90 < 10 * 10
      ∧ the_root_ring_product 90 (-9, 1) (9, 1) = (9, 0)
      ∧ (9, 1) = ((2 * 9 + -9 : Int), (1 : Int))
      ∧ (9, 1) = ((18 + -9 : Int), (1 : Int)) := by decide
--| THE SAMPLED TEST.  Draw pairs inside the ball and ask of each whether the values differ by less than the allowance.  One
--| pair that fails refutes, and no pair drawn before or after can take it back.  Pairs that pass prove nothing: a step passes
--| five and fails the sixth.  The test can say no and can never say yes.
def the_sampled_test (f : Int → Int) (ε : Int) (pairs : List (Int × Int)) : Bool :=
  pairs.all fun p => decide ((f p.1 - f p.2) * (f p.1 - f p.2) < ε * ε)
theorem one_failing_pair_refutes_for_good (f : Int → Int) (ε : Int) (before after : List (Int × Int)) (p : Int × Int)
    (h : the_sampled_test f ε [p] = false) : the_sampled_test f ε (before ++ p :: after) = false := by
  simp only [the_sampled_test, List.all_append, List.all_cons, List.all_nil, Bool.and_true] at h ⊢
  simp only [h, Bool.false_and, Bool.and_false]
def the_step_at_eight (x : Int) : Int := if x < 8 then 0 else 100
theorem passing_pairs_prove_nothing :
    the_sampled_test the_step_at_eight 1 [(0, 1), (2, 3), (5, 6), (10, 11), (40, 41)] = true
      ∧ the_sampled_test the_step_at_eight 1 [(7, 8)] = false := by decide
--#print axioms the_baker_runs_out_with_the_record
--#print axioms the_baker_then_stands_still
--#print axioms the_grid_doubles_with_every_mark
--#print axioms every_cell_splits_in_two
--#print axioms the_clock_returns_in_two_quotients
--#print axioms one_failing_pair_refutes_for_good
--#print axioms passing_pairs_prove_nothing
--| THE FIELD EQUATIONS ON A LINE OF LEVELS.  In the weak field the potential is sourced by the energy density, and on a line
--| of universe levels that is a double sum: the field at a level is the density summed below it, and the potential is the
--| field summed below that.  Its second difference is the density again, exactly, at every level: the field equations'
--| Newtonian limit, with no coupling written.  A density never negative bends the potential only upward, and two densities
--| give the sum of their potentials.  Which density is the device's, the heartbeats spent at each level, is read on machines.
def the_field_of (ρ : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => the_field_of ρ n + ρ n
def the_potential_of (ρ : Nat → Int) : Nat → Int := the_field_of (the_field_of ρ)
theorem the_second_difference_of_the_potential_is_the_density (ρ : Nat → Int) (n : Nat) :
    the_potential_of ρ (n + 2) - 2 * the_potential_of ρ (n + 1) + the_potential_of ρ n = ρ n := by
  simp only [the_potential_of, the_field_of]; omega
theorem a_nonnegative_density_bends_the_potential_up (ρ : Nat → Int) (h : ∀ n, 0 ≤ ρ n) (n : Nat) :
    0 ≤ the_potential_of ρ (n + 2) - 2 * the_potential_of ρ (n + 1) + the_potential_of ρ n := by
  rw [the_second_difference_of_the_potential_is_the_density]; exact h n
theorem the_fields_superpose (ρ σ : Nat → Int) (n : Nat) :
    the_field_of (fun k => ρ k + σ k) n = the_field_of ρ n + the_field_of σ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [the_field_of, ih]; omega
theorem the_potentials_superpose (ρ σ : Nat → Int) (n : Nat) :
    the_potential_of (fun k => ρ k + σ k) n = the_potential_of ρ n + the_potential_of σ n := by
  simp only [the_potential_of]
  rw [show the_field_of (fun k => ρ k + σ k) = fun k => the_field_of ρ k + the_field_of σ k from
        funext (the_fields_superpose ρ σ)]
  exact the_fields_superpose _ _ n
--#print axioms the_second_difference_of_the_potential_is_the_density
--#print axioms a_nonnegative_density_bends_the_potential_up
--#print axioms the_potentials_superpose
--| TWO FIRST VARIATIONS, AND THE CONVECTIVE TERM.  A step is time-like when its interval is positive and space-like when
--| negative, and a boost of interval one keeps the kind: what is time-like in one frame is time-like in every frame.  On a
--| field over ticks and levels, one first variation has two representations, along the clock at a level and across the
--| levels at a tick; along a step that moves one tick and one level, either order gives the whole, and the two orders
--| meet in the mixed difference.  Where they are joined is the convective term: twice the velocity times its own
--| difference is the difference of its square less the square of its difference.
theorem a_boost_keeps_the_kind (p b : Int × Int) (hb : the_interval b = 1) :
    the_interval (the_absurd_product p b) = the_interval p := by
  rw [the_interval_is_multiplicative, hb, Int.mul_one]
theorem time_like_stays_time_like (p b : Int × Int) (hb : the_interval b = 1) (h : 0 < the_interval p) :
    0 < the_interval (the_absurd_product p b) := by
  rw [a_boost_keeps_the_kind p b hb]; exact h
theorem space_like_stays_space_like (p b : Int × Int) (hb : the_interval b = 1) (h : the_interval p < 0) :
    the_interval (the_absurd_product p b) < 0 := by
  rw [a_boost_keeps_the_kind p b hb]; exact h
def the_time_like_variation (u : Nat → Nat → Int) (n k : Nat) : Int := u (n + 1) k - u n k
def the_space_like_variation (u : Nat → Nat → Int) (n k : Nat) : Int := u n (k + 1) - u n k
theorem one_variation_two_representations (u : Nat → Nat → Int) (n k : Nat) :
    the_time_like_variation u n (k + 1) + the_space_like_variation u n k = u (n + 1) (k + 1) - u n k
      ∧ the_space_like_variation u (n + 1) k + the_time_like_variation u n k = u (n + 1) (k + 1) - u n k
      ∧ the_time_like_variation u n (k + 1) - the_time_like_variation u n k
          = the_space_like_variation u (n + 1) k - the_space_like_variation u n k := by
  simp only [the_time_like_variation, the_space_like_variation]
  refine ⟨?_, ?_, ?_⟩ <;> omega
theorem the_convective_term (u d : Int) :
    2 * (u * d) = ((u + d) * (u + d) - u * u) - d * d := by
  simp only [Int.add_mul, Int.mul_add]; rw [Int.mul_comm d u]; omega
--#print axioms time_like_stays_time_like
--#print axioms one_variation_two_representations
--#print axioms the_convective_term

--| THE ANT, INFERRED.  The two Bullshits of a closure are the tape on either side of the head, each a stack written only
--| by pushing; the facts are the mark under the head and the heading.  Each step appends one `.inferred` closure on top of
--| the last, so the record only grows, and the mark that changes is changed by appending a configuration in which it
--| differs.  On a line the ant turns back on white and keeps on black, flips the mark, and moves.  Read the closure as two
--| lists and two bits and the step commutes with the ant run on the lists: the square closes on every configuration.
--| From the empty line it settles, after one step, into a highway of period three.
def push (f : FACT) (stack : Bullshit) : Bullshit := .one f another_zero the_satire the_satire stack
def pop : Bullshit → FACT × Bullshit
  | .one f _ _ _ rest => (f, rest)
  | stack => (bitFACT false, stack)
def the_ant_steps : Closure → Closure
  | c@(.inferred here heading behind ahead _ _) =>
    let going := if here.bit then heading.bit else !heading.bit
    let written := bitFACT (!here.bit)
    if going then
      let (next, ahead') := pop ahead
      .inferred next (bitFACT going) (push written behind) ahead' (some next.truth) c
    else
      let (next, behind') := pop behind
      .inferred next (bitFACT going) behind' (push written ahead) (some next.truth) c
  | c => c
def the_stack_read : Bullshit → List Bool
  | .one f _ _ _ rest => f.bit :: the_stack_read rest
  | _ => []
def the_ant_read : Closure → Bool × Bool × List Bool × List Bool
  | .inferred here heading behind ahead _ _ => (here.bit, heading.bit, the_stack_read behind, the_stack_read ahead)
  | _ => (false, true, [], [])
def the_list_pop : List Bool → Bool × List Bool
  | [] => (false, [])
  | b :: rest => (b, rest)
def the_ant_on_a_line : Bool × Bool × List Bool × List Bool → Bool × Bool × List Bool × List Bool
  | (here, heading, behind, ahead) =>
    let going := if here then heading else !heading
    if going then ((the_list_pop ahead).1, going, (!here) :: behind, (the_list_pop ahead).2)
    else ((the_list_pop behind).1, going, (the_list_pop behind).2, (!here) :: ahead)
theorem the_stack_pops_what_it_reads (s : Bullshit) :
    ((pop s).1.bit, the_stack_read (pop s).2) = the_list_pop (the_stack_read s) := by
  cases s <;> rfl
theorem the_ant_commutes (here heading : FACT) (behind ahead : Bullshit) (p : Option Prop) (c : Closure) :
    the_ant_read (the_ant_steps (.inferred here heading behind ahead p c))
      = the_ant_on_a_line (the_ant_read (.inferred here heading behind ahead p c)) := by
  have hb := the_stack_pops_what_it_reads behind
  have ha := the_stack_pops_what_it_reads ahead
  simp only [the_ant_steps, the_ant_read, the_ant_on_a_line, push]
  cases here.bit <;> cases heading.bit <;> simp_all [Prod.ext_iff, bit_bitFACT, the_stack_read]
--#print axioms the_ant_commutes
def the_start : Closure.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0} := .inferred (bitFACT false) (bitFACT true) (.zero (bitFACT false)) (.zero (bitFACT false)) none the_only_logical_inconsistency
def the_run : Nat → Closure.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}
  | 0 => the_start
  | n + 1 => the_ant_steps (the_run n)
--#eval (List.range 12).map fun n => let (h, g, b, a) := the_ant_read (the_run n); (h, g, b, a)

--| THE ANT ON THE SEAM.  The plane is too big for two stacks, so lay the ant on the frinkahedron's seam: thirty-six cells,
--| two six-position clocks.  The closure keeps the heading in its two facts, a quarter-turn clock of two bits; the two
--| clocks in one Bullshit, each a Number written in TRUTH; and the thirty-six marks in the other, one stack read and
--| rewritten by walking down it.  Each step appends a closure.  Read the closure as a heading, two clock hands and a list
--| of thirty-six bits, and the step commutes with the ant run on that list: the square closes on every configuration.
--| From the blank seam it comes back to the blank seam at the origin, facing where it started, after 4592 steps: no
--| transient, because a reversible step on a finite set is a permutation.  The commutation is a receipt; the 4592 is a run.
def the_stack_get : Bullshit → Nat → FACT
  | .one f _ _ _ _, 0 => f
  | .one _ _ _ _ rest, i + 1 => the_stack_get rest i
  | _, _ => bitFACT false
def the_stack_set : Bullshit → Nat → FACT → Bullshit
  | .one _ n p q rest, 0, g => .one g n p q rest
  | .one f n p q rest, i + 1, g => .one f n p q (the_stack_set rest i g)
  | s, _, _ => s
theorem the_stack_get_reads : ∀ (s : Bullshit) (i : Nat), (the_stack_get s i).bit = (the_stack_read s).getD i false
  | .zero _, _ => rfl
  | .rest_call .., _ => rfl
  | .one _ _ _ _ _, 0 => rfl
  | .one _ _ _ _ rest, i + 1 => the_stack_get_reads rest i
theorem the_stack_set_reads : ∀ (s : Bullshit) (i : Nat) (g : FACT),
    the_stack_read (the_stack_set s i g) = (the_stack_read s).set i g.bit
  | .zero _, _, _ => rfl
  | .rest_call .., _, _ => rfl
  | .one _ _ _ _ _, 0, _ => rfl
  | .one f _ _ _ rest, i + 1, g => by
    simp only [the_stack_set, the_stack_read, List.set_cons_succ, the_stack_set_reads rest i g]
def the_heading (a b : FACT) : Nat := 2 * (if a.bit then 1 else 0) + (if b.bit then 1 else 0)
def the_move : Nat → Nat → Nat → Nat × Nat
  | 0, x, y => (x, (y + 1) % 6)
  | 1, x, y => ((x + 1) % 6, y)
  | 2, x, y => (x, (y + 5) % 6)
  | _, x, y => ((x + 5) % 6, y)
def the_ant_on_the_torus : Nat × Nat × Nat × List Bool → Nat × Nat × Nat × List Bool
  | (h, x, y, cells) =>
    let here := cells.getD (6 * x + y) false
    let turned := if here then (h + 3) % 4 else (h + 1) % 4
    ( turned, (the_move turned x y).1, (the_move turned x y).2, cells.set (6 * x + y) (!here))
def the_clocks (x y : Nat) : Bullshit :=
  .rest_call (bitFACT false) (bitFACT false) True (the_naturals_written_in_truth x) (the_naturals_written_in_truth y)
    another_zero the_satire the_satire (.zero (bitFACT false)) (.zero (bitFACT false))
def the_clock_read : Bullshit → Nat × Nat
  | .rest_call _ _ _ x y _ _ _ _ _ => (x.peano.length - 1, y.peano.length - 1)
  | _ => (0, 0)
def the_torus_ant_steps : Closure → Closure
  | c@(.inferred a b clocks grid _ _) =>
    let x := (the_clock_read clocks).1
    let y := (the_clock_read clocks).2
    let here := the_stack_get grid (6 * x + y)
    let turned := if here.bit then (the_heading a b + 3) % 4 else (the_heading a b + 1) % 4
    .inferred (bitFACT (turned / 2 == 1)) (bitFACT (turned % 2 == 1))
      (the_clocks (the_move turned x y).1 (the_move turned x y).2)
      (the_stack_set grid (6 * x + y) (bitFACT (!here.bit))) (some here.truth) c
  | c => c
def the_torus_read : Closure → Nat × Nat × Nat × List Bool
  | .inferred a b clocks grid _ _ => (the_heading a b, (the_clock_read clocks).1, (the_clock_read clocks).2, the_stack_read grid)
  | _ => (0, 0, 0, [])
theorem the_heading_is_written : ∀ k, k < 4 → the_heading (bitFACT (k / 2 == 1)) (bitFACT (k % 2 == 1)) = k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => absurd h (by omega)
theorem the_clocks_are_read (x y : Nat) : the_clock_read (the_clocks x y) = (x, y) := by
  simp only [the_clocks, the_clock_read, every_natural_is_written, Nat.add_sub_cancel]
theorem the_torus_ant_commutes (a b : FACT) (clocks grid : Bullshit) (p : Option Prop) (c : Closure) :
    the_torus_read (the_torus_ant_steps (.inferred a b clocks grid p c))
      = the_ant_on_the_torus (the_torus_read (.inferred a b clocks grid p c)) := by
  simp only [the_torus_ant_steps, the_torus_read, the_ant_on_the_torus, the_clocks_are_read, the_stack_set_reads,
    the_stack_get_reads, bit_bitFACT]
  split <;> rw [the_heading_is_written _ (by omega)]
--#print axioms the_torus_ant_commutes
def the_blank_torus : Bullshit := (List.replicate 36 (bitFACT false)).foldr push (.zero (bitFACT false))
def the_torus_start : Closure.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0} :=
  .inferred (bitFACT false) (bitFACT false) (the_clocks 0 0) the_blank_torus none the_only_logical_inconsistency
def the_first_return : Nat → Closure.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0} → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, c, k =>
    let next := the_torus_ant_steps c
    if the_torus_read next == the_torus_read the_torus_start then some (k + 1) else the_first_return fuel next (k + 1)
--#eval the_first_return 10000 the_torus_start 0
--#eval (the_torus_read the_torus_start).2.2.2.length
--| COOK AND LEVIN, IN THE EXPERIENCE.  The reader's model of the naotrino is the top of the typeset record, and its page is
--| a trace: a tableau with time down the pages and the facts across them.  Cook's theorem for this device is already proved
--| for every trace; here it is dealt on the reader's own.  And it is demonstrated, not only stated: seed the manuscript
--| true, false, true and the formula built from the trace is satisfied; seed five falses and it is not; and the verdicts are
--| the steps.  The proof of the general theorem, for any machine, is on the card.
theorem cook_levin_on_the_readers_interpretation :
    THEORY.traceSat naotrino_model.the_page = naotrino_model.the_page.stepOK :=
  cook_levin_the_description _
def the_accepting_seed : ThePreprint.{0} := decodeBits [true, false, true]
def the_rejecting_seed : ThePreprint.{0} := decodeBits [false, false, false, false, false]
theorem the_formula_accepts_and_rejects :
    (THEORY.traceSat the_accepting_seed, THEORY.traceSat the_rejecting_seed) = (true, false) := by decide
theorem the_verdicts_are_the_steps :
    (the_accepting_seed.stepOK, the_rejecting_seed.stepOK) = (true, false) := by
  rw [← cook_levin_the_description, ← cook_levin_the_description]; exact the_formula_accepts_and_rejects
--#print axioms cook_levin_on_the_readers_interpretation
--#print axioms the_formula_accepts_and_rejects
--#print axioms the_verdicts_are_the_steps
end readers_interpretation_of_the_experience

--| THE READER'S INTERPRETATION, CARRYING A PAIR.  The same experience dealt on a box that holds two carriers at once, the
--| Cartesian product of two FACT cards.  The card is the same face, the mark is marked field for field, and the crossing
--| deals argument 1 by `rfl`: nothing in the record cares how many carriers the box holds.  Read through the slot it deducts,
--| the pair prints the one number, the same natural as the single card -- two carriers, one number, read not run again.
--| And the tally the pair carries can sit in either carrier: swap them and every reader of the tally reads the same.  Which
--| carrier holds the count is a choice no reader of the count can make.
namespace readers_interpretation_of_the_pair
open the_representation assembly_instructions readers_experience
abbrev TwoCarriers := CarrierProcess FACT × CarrierProcess FACT
def the_pair_between : CarrierProcess TwoCarriers := { symbol := FACT.Truth, quarter := .zero FACT.Truth }
instance the_mark_on_the_pair : DISTINGUISHABLE TwoCarriers the_pair_between :=
  { fact := a_distinct_truth.fact, symbol := a_distinct_truth.symbol, different? := a_distinct_truth.different?, not_the_same := a_distinct_truth.not_the_same }
instance : Inhabited (DISTINGUISHABLE.symbol the_pair_between) := instInhabitedProp
noncomputable def the_crossing_on_the_pair :=
  STEP1_NAME_THE_LEDGER_AND_MARK_IT_WITH_THE_SYMBOL_OF_THE_NOWTRINO TwoCarriers the_pair_between the_first_card FACT.Truth
theorem the_pair_deals_rung01 : the_crossing_on_the_pair = argument01 := rfl
noncomputable def nowtrino          := the_mark_on_the_pair
noncomputable def nowtrino_model    := A_CAUSAL_THEORY TwoCarriers the_pair_between
noncomputable def nowtrino_detector := the_crossing_on_the_pair
noncomputable def naotrino          := A_SMOOTH_MODEL TwoCarriers the_pair_between
def read_past_the_pair (C : CarrierProcess TwoCarriers) (tape : List FACT) : Nat :=
  (tape.foldr Number.one C.quarter).peano.length - C.quarter.peano.length
theorem read_past_the_pair_is_length (C : CarrierProcess TwoCarriers) (t : List FACT) :
    read_past_the_pair C t = t.length := by
  unfold read_past_the_pair; rw [peano_fold, List.length_append, Nat.add_sub_cancel]
def naotrino_detector : Nat :=
  (bent_card.perform_the_rite Nat (read_past_the_pair the_pair_between) all_possible_variables).1 * all_possible_variables
    / (bent_card.perform_the_rite Nat (read_past_the_pair the_pair_between) all_possible_variables).2
theorem two_carriers_print_one_number :
    naotrino_detector = readers_interpretation_of_the_experience.naotrino_detector := by
  unfold naotrino_detector readers_interpretation_of_the_experience.naotrino_detector
  rw [show read_past_the_pair the_pair_between = List.length from funext (read_past_the_pair_is_length _),
    show read_past_quarter the_card_between = List.length from funext (read_past_quarter_is_length _)]
theorem the_pair_reads_the_number : naotrino_detector = the_other_natural :=
  two_carriers_print_one_number.trans readers_interpretation_of_the_experience.naotrino_detector_reads_the_number
def the_tally (p : TwoCarriers) : Nat := p.1.quarter.peano.length + p.2.quarter.peano.length
def the_tally_on_the_left : TwoCarriers := ({ symbol := FACT.Truth, quarter := .one FACT.Truth (.zero FACT.Truth) }, the_first_card)
def the_tally_on_the_right : TwoCarriers := the_tally_on_the_left.swap
theorem the_tally_moved_sides :
    the_tally_on_the_left.1.quarter.peano.length ≠ the_tally_on_the_right.1.quarter.peano.length := by decide
theorem no_reader_of_the_tally_sees_which_carrier {α : Sort u} (g : Nat → α) (p : TwoCarriers) :
    g (the_tally p.swap) = g (the_tally p) := by
  unfold the_tally; rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm]
theorem which_carrier_is_a_choice :
    the_tally_on_the_left.1.quarter.peano.length ≠ the_tally_on_the_right.1.quarter.peano.length ∧
      ∀ g : Nat → Bool, ¬ (g (the_tally the_tally_on_the_left) = true ∧ g (the_tally the_tally_on_the_right) = false) :=
  ⟨the_tally_moved_sides, fun g ⟨hl, hr⟩ => by
    rw [show the_tally_on_the_right = the_tally_on_the_left.swap from rfl, no_reader_of_the_tally_sees_which_carrier g, hl] at hr
    exact Bool.noConfusion hr⟩
--#print axioms the_pair_deals_rung01
--#print axioms the_pair_reads_the_number
--#print axioms two_carriers_print_one_number
--#print axioms which_carrier_is_a_choice
--| (CLICK, CLICK), THROUGH THE CARRIERS.  Each carrier in the pair is a card the experience can be read through: deduct its
--| quarter, whatever it holds, and read the number.  Read through the left carrier and through the right, the pair clicks
--| twice, and the two clicks are the two other machines: the click machine's natural and the other machine's natural.  For
--| every pair of carriers, the tally carried or not.  Read, not run again: each side is rewritten to the card between.
def read_past_the_carrier (c : CarrierProcess FACT) (tape : List FACT) : Nat :=
  (tape.foldr Number.one c.quarter).peano.length - c.quarter.peano.length
theorem read_past_the_carrier_is_length (c : CarrierProcess FACT) (t : List FACT) :
    read_past_the_carrier c t = t.length := by
  unfold read_past_the_carrier; rw [peano_fold, List.length_append, Nat.add_sub_cancel]
def the_click_through (c : CarrierProcess FACT) : Nat :=
  (bent_card.perform_the_rite Nat (read_past_the_carrier c) all_possible_variables).1 * all_possible_variables
    / (bent_card.perform_the_rite Nat (read_past_the_carrier c) all_possible_variables).2
theorem each_carrier_reads_the_card_between (c : CarrierProcess FACT) :
    the_click_through c = readers_interpretation_of_the_experience.naotrino_detector := by
  unfold the_click_through readers_interpretation_of_the_experience.naotrino_detector
  rw [show read_past_the_carrier c = List.length from funext (read_past_the_carrier_is_length c),
    show read_past_quarter the_card_between = List.length from funext (read_past_quarter_is_length _)]
theorem click_click_through_the_carriers (p : TwoCarriers) :
    (the_click_through p.1, the_click_through p.2) = (the_click_natural, the_other_natural) := by
  rw [each_carrier_reads_the_card_between, each_carrier_reads_the_card_between,
    readers_interpretation_of_the_experience.naotrino_detector_reads_the_number, the_clicks_read_the_number]
theorem click_click_on_the_tally : (the_click_through the_tally_on_the_left.1, the_click_through the_tally_on_the_left.2)
    = (the_click_through the_tally_on_the_right.1, the_click_through the_tally_on_the_right.2) := by
  rw [click_click_through_the_carriers, click_click_through_the_carriers]
--#print axioms click_click_through_the_carriers
--#print axioms click_click_on_the_tally
--| THE ISOMORPHISM TO THE NATURALS.  Call two tapes the same tally when they are the same length, and take the quotient.
--| Going one way is reading the tally; going back is writing the numeral, the one truth n times.  Read the numeral and you
--| get n back; write the tally and you get the class back.  So the tallies are the naturals, and the numeral of a tape is its
--| relettering: the canonical card in each fibre.  Every carrier reads a tape as its tally, and the number is computed from
--| tallies alone.  That is the sense of "proposed": the numbering exists, and the machine computes with it.
--| What the tally counts are naotrinos.  Every cell of a tape is a FACT carried as its own description, the particle that
--| carries itself; the tally counts them and no reader looks at one.  That is why relettering is free: swap every naotrino
--| for the one truth and the count is the same.  The naturals are how many naotrinos; which naotrinos is the choice.
--| And what a naotrino is, the record says by name: every typeset page of Episode 11 takes `the_naotrino_theory`, a
--| REVIEWED page, one of thirty-six arguments, each a rebuttal about the page beside it; lifted and lowered it comes back
--| exactly, the lift its own inverse undone.  A bit of code arguing about one of thirty-six arguments, and the cell is the
--| fact it carries.
def the_same_tally (t u : List FACT) : Prop := t.length = u.length
def the_tallies : Type := Quot the_same_tally
def the_tally_of : the_tallies → Nat := Quot.lift List.length (fun _ _ h => h)
def the_numeral (n : Nat) : the_tallies := Quot.mk _ (List.replicate n FACT.Truth)
theorem the_tally_of_the_numeral (n : Nat) : the_tally_of (the_numeral n) = n := List.length_replicate
theorem the_numeral_of_the_tally (q : the_tallies) : the_numeral (the_tally_of q) = q := by
  induction q using Quot.ind with
  | mk t => exact Quot.sound (List.length_replicate)
theorem the_numeral_is_the_relettering (t : List FACT) : relettered t = List.replicate t.length FACT.Truth := by
  induction t with
  | nil => rfl
  | cons _ t ih => simp only [relettered, List.map_cons, List.length_cons, List.replicate_succ] at ih ⊢; rw [ih]
theorem every_carrier_reads_a_natural (c : CarrierProcess FACT) (t : List FACT) :
    read_past_the_carrier c t = the_tally_of (Quot.mk _ t) := read_past_the_carrier_is_length c t
theorem the_number_is_computed_from_naturals (c : CarrierProcess FACT) :
    the_click_through c
      = (bent_card.perform_the_rite Nat (fun t => the_tally_of (Quot.mk the_same_tally t)) all_possible_variables).1
          * all_possible_variables
        / (bent_card.perform_the_rite Nat (fun t => the_tally_of (Quot.mk the_same_tally t)) all_possible_variables).2 := by
  unfold the_click_through
  rw [show read_past_the_carrier c = (fun t => the_tally_of (Quot.mk the_same_tally t)) from funext (every_carrier_reads_a_natural c)]
--#print axioms the_tally_of_the_numeral
--#print axioms the_numeral_of_the_tally
--#print axioms the_numeral_is_the_relettering
--#print axioms every_carrier_reads_a_natural
--#print axioms the_number_is_computed_from_naturals
end readers_interpretation_of_the_pair
--| THE CONSTRUCTS, AS DATA.  The hundred and twelve constructs of Episodes One to Five, three to a argument, the computer program the
--| logical argument's data type, the inferred argument last.  Each name below is resolved against the declaration it names when this
--| file is read, so a name that does not exist cannot be written here.  The places are then checked: the fact first, the computer
--| program ninety-eighth, the press a hundred and third, the compiled argument a hundred and sixth, the inferred argument last.
def the_constructs : List Lean.Name :=
  [``Measurement.FACT,
   ``Measurement.Number,
   ``Measurement.CarrierProcess,
   ``Measurement.DISTINGUISHABLE,
   ``Measurement.Natural,
   ``Measurement.CountingProcess,
   ``Measurement.ADMISSIBLE,
   ``Measurement.Rational,
   ``Measurement.IndexingProcess,
   ``Measurement.COUNTABLE,
   ``Measurement.Sequence,
   ``Measurement.LimitProcess,
   ``Measurement.ENCODED,
   ``Measurement.Limit,
   ``Measurement.CauchyProcess,
   ``Measurement.RESIDUE,
   ``Measurement.Sample,
   ``Measurement.ObservationProcess,
   ``Measurement.BINARY,
   ``Measurement.Trial,
   ``Measurement.RepeatableProcess,
   ``Measurement.REPEATABLE,
   ``Measurement.Study,
   ``Measurement.ComputationalProcess,
   ``Measurement.NUMERIC,
   ``Measurement.Computation,
   ``Measurement.TuringProcess,
   ``Measurement.REPRESENTABLE,
   ``Measurement.ChaitinsNumberSequence,
   ``Measurement.NoisyProcess,
   ``Measurement.PHYSICAL,
   ``Measurement.Metavariable,
   ``Measurement.PhysicalProcess,
   ``Measurement.COMPARABLE,
   ``Measurement.Sophism,
   ``Measurement.SlipProcess,
   ``Measurement.OBSERVED,
   ``Measurement.Area,
   ``Measurement.SensingProcess,
   ``Measurement.PRESENT,
   ``Measurement.PigeonHole,
   ``Measurement.GaugeProcess,
   ``Measurement.MEASURABLE,
   ``Measurement.Jar,
   ``Measurement.MeesaProcess,
   ``Measurement.GUNGAN,
   ``Measurement.Equivalation,
   ``Measurement.DigitalProcess,
   ``Measurement.SOURCE,
   ``Measurement.Encoding,
   ``Measurement.CompiledProcess,
   ``Measurement.EXECUTED,
   ``Measurement.Abstraction,
   ``Measurement.MathematicalProcess,
   ``Measurement.VALUE,
   ``Measurement.Sum,
   ``Measurement.AddingProcess,
   ``Measurement.MAGNITUDE,
   ``Measurement.Product,
   ``Measurement.MultiplyingProcess,
   ``Measurement.SCALED,
   ``Measurement.Basis,
   ``Measurement.BASICProcess,
   ``Measurement.LOAD,
   ``Measurement.Polynomial,
   ``Measurement.JordanProcess,
   ``Measurement.OF,
   ``Measurement.Spline,
   ``Measurement.ArmWaveProcess,
   ``Measurement.BULLSHIT,
   ``Measurement.Diatribe,
   ``Measurement.CrusadeProcess,
   ``Measurement.PROPAGANDA,
   ``Measurement.Cult,
   ``Measurement.InitiationProcess,
   ``Measurement.ACOLYTE,
   ``Measurement.Science,
   ``Measurement.LearningProcess,
   ``Measurement.SCIENTIFIC,
   ``Measurement.Knowledge,
   ``Measurement.ScientificProcess,
   ``Measurement.TRUTH,
   ``Measurement.Gospel,
   ``Measurement.ReligiousProcess,
   ``Measurement.WITNESSED,
   ``Measurement.Truth,
   ``Measurement.UniverseTensor,
   ``Measurement.REAL,
   ``Measurement.Variation,
   ``Measurement.BigRedDogProcess,
   ``Measurement.LOCAL,
   ``Measurement.SpaceTimePath,
   ``Measurement.CalculusProcess,
   ``Measurement.UNIVERSAL,
   ``Measurement.YarnTheory,
   ``Measurement.HeartbeatProcess,
   ``Measurement.LOGICAL,
   ``Measurement.ComputerProgram,
   ``Measurement.ElaborationProcess,
   ``Measurement.HALTED,
   ``Measurement.Measurement,
   ``Measurement.LeanProcess,
   ``Measurement.MEASURED,
   ``Measurement.ThePreprint,
   ``Measurement.CompilerOutput,
   ``Measurement.COMPILED,
   ``Measurement.Bullshit,
   ``Measurement.AtreyuProcess,
   ``Measurement.A_TRUTH_ABOUT,
   ``Measurement.Closure,
   ``Measurement.EquivalenceProcess,
   ``Measurement.INFERRED]
theorem the_constructs_are_laid_three_to_a_rung :
    the_constructs.length = 112
      ∧ the_constructs[0]? = some ``Measurement.FACT
      ∧ the_constructs[97]? = some ``Measurement.ComputerProgram
      ∧ the_constructs[102]? = some ``Measurement.MEASURED
      ∧ the_constructs[105]? = some ``Measurement.COMPILED
      ∧ the_constructs[111]? = some ``Measurement.INFERRED := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
--| ROW AND CELL.  The hundred and five rows laid on the hundred and five cells past the fencepost, in order: row k on place k + 1.
--| The first row meets the number, the last the compiled argument.  A count, written down; what a row says about its cell is not checked.
def the_rows_on_the_cells : List (Nat × Lean.Name) :=
  (List.range 105).map fun k => (k + 1, the_constructs.getD (k + 1) .anonymous)
theorem the_rows_meet_the_cells :
    the_rows_on_the_cells.length = 105
      ∧ the_rows_on_the_cells[0]? = some (1, ``Measurement.Number)
      ∧ the_rows_on_the_cells[104]? = some (105, ``Measurement.COMPILED) := by
  refine ⟨rfl, rfl, rfl⟩
--| THE LADDER, READ DOWN.  The author's, 16 November 2026:
--|   the knower can choose to be a daisy because
--|   the reader says the continuous and discrete models return the same thing because
--|   INFERRED THE_CH_VERSION = THE_NON_CH_VERSION (clicks) because
--|   A_TRUTH_ABOUT THE_CH_VERSION = A_TRUTH_ABOUT THE_NON_CH_VERSION because
--|   COMPILED CODE = COMPILED CODE because
--|   MEASURED OUTPUT = MEASURED OUTPUT because
--|   HALTED PROGRAMS = HALTED PROGRAMS because
--|   LOGICAL CONCLUSIONS = LOGICAL CONCLUSIONS because
--|   UNIVERSAL FACTS = UNIVERSAL FACTS because
--|   LOCAL OBSERVATIONS = LOCAL OBSERVATIONS because
--|   REAL RESULTS = REAL RESULTS because
--|   WITNESSED PHENOMENA = WITNESSED PHENOMENA because
--|   TRUTH = TRUTH AND SCIENTIFIC RIGOR because
--|   ACOLYTE TRUTH = ACOLYTE SCIENCE because
--|   PROPAGANDA of TRUTH = PROPAGANDA of SCIENCE but!
--|   BULLSHIT IS STRICTLY CONSERVED because
--|   OF LOAD and SCALE we can measure the
--|   MAGNITUDE OF BULLSHIT to get the VALUE OF the EXECUTED COMPILED CODE by the WITNESSED SOURCE of the MEASURABLE GUNGAN,
--|   OBSERVED and PRESENT, make it
--|   PHYSICALLY COMPARABLE to a REPRESENTABLE NUMERIC REPEATABLE BINARY RESIDUE ENCODED with COUNTABLE ADMISSIBLE symbols
--|   that are DISTINGUISHABLE.
--| Thirty-seven arguments, every one, from the inferred end down to the first, and the fact beneath them unspoken.  Fourteen
--| arguments of the same, then the turn at the fifteenth, then twenty-two of the meter.  Spoken, three pairs are turned for the
--| grammar.  The first line is the reader's inference, and its first twenty-four places are paid: the crank's point lies
--| in the halving's bracket, under one place.  A thing is the
--| same as itself by rfl.  Where the two sides part, at truth and science, nothing here is claimed.
def the_ladder_read_down : List Lean.Name :=
  [``Measurement.INFERRED, ``Measurement.A_TRUTH_ABOUT, ``Measurement.COMPILED, ``Measurement.MEASURED, ``Measurement.HALTED,
   ``Measurement.LOGICAL, ``Measurement.UNIVERSAL, ``Measurement.LOCAL, ``Measurement.REAL, ``Measurement.WITNESSED,
   ``Measurement.TRUTH, ``Measurement.SCIENTIFIC, ``Measurement.ACOLYTE, ``Measurement.PROPAGANDA, ``Measurement.BULLSHIT,
   ``Measurement.OF, ``Measurement.LOAD, ``Measurement.SCALED, ``Measurement.MAGNITUDE, ``Measurement.VALUE,
   ``Measurement.EXECUTED, ``Measurement.SOURCE, ``Measurement.GUNGAN, ``Measurement.MEASURABLE, ``Measurement.PRESENT,
   ``Measurement.OBSERVED, ``Measurement.COMPARABLE, ``Measurement.PHYSICAL, ``Measurement.REPRESENTABLE, ``Measurement.NUMERIC,
   ``Measurement.REPEATABLE, ``Measurement.BINARY, ``Measurement.RESIDUE, ``Measurement.ENCODED, ``Measurement.COUNTABLE,
   ``Measurement.ADMISSIBLE, ``Measurement.DISTINGUISHABLE]
def the_ladder_as_spoken : List Lean.Name :=
  [``Measurement.INFERRED, ``Measurement.A_TRUTH_ABOUT, ``Measurement.COMPILED, ``Measurement.MEASURED, ``Measurement.HALTED,
   ``Measurement.LOGICAL, ``Measurement.UNIVERSAL, ``Measurement.LOCAL, ``Measurement.REAL, ``Measurement.WITNESSED,
   ``Measurement.TRUTH, ``Measurement.SCIENTIFIC, ``Measurement.ACOLYTE, ``Measurement.PROPAGANDA, ``Measurement.BULLSHIT,
   ``Measurement.OF, ``Measurement.LOAD, ``Measurement.SCALED, ``Measurement.MAGNITUDE, ``Measurement.VALUE,
   ``Measurement.EXECUTED, ``Measurement.SOURCE, ``Measurement.MEASURABLE, ``Measurement.GUNGAN, ``Measurement.OBSERVED,
   ``Measurement.PRESENT, ``Measurement.PHYSICAL, ``Measurement.COMPARABLE, ``Measurement.REPRESENTABLE, ``Measurement.NUMERIC,
   ``Measurement.REPEATABLE, ``Measurement.BINARY, ``Measurement.RESIDUE, ``Measurement.ENCODED, ``Measurement.COUNTABLE,
   ``Measurement.ADMISSIBLE, ``Measurement.DISTINGUISHABLE]
def the_rungs_of_the_constructs : List Lean.Name := (List.range 38).filterMap fun k => the_constructs[3 * k]?
theorem the_ladder_read_down_is_the_rungs_reversed :
    the_ladder_read_down ++ [``Measurement.FACT] = the_rungs_of_the_constructs.reverse := by decide
theorem the_turn_is_at_bullshit :
    the_ladder_read_down.length = 37 ∧ the_ladder_read_down[14]? = some ``Measurement.BULLSHIT
      ∧ (the_ladder_read_down.drop 15).length = 22 := ⟨rfl, rfl, rfl⟩
theorem the_ladder_is_spoken_with_three_pairs_turned :
    the_ladder_as_spoken.length = 37
      ∧ the_ladder_as_spoken.all (the_ladder_read_down.contains ·) = true
      ∧ the_ladder_read_down.all (the_ladder_as_spoken.contains ·) = true
      ∧ ((the_ladder_as_spoken.zip the_ladder_read_down).filter fun p => p.1 != p.2).length = 6 := by decide
def THE_CH_VERSION_IS_THE_NON_CH_VERSION : FACT :=
  { truth := in_the_bracket theNewtonPoint ∧ under_one_place
    click := Decidable.isTrue the_reading_with_its_receipt.property }
theorem the_two_versions_click : the_representation.the_click THE_CH_VERSION_IS_THE_NON_CH_VERSION = true := rfl
theorem the_same_is_the_same {α : Sort u} (x : α) : the_representation.the_click (IT_COMPILES (x = x) rfl) = true := rfl
--#print axioms the_ladder_read_down_is_the_rungs_reversed
--#print axioms the_turn_is_at_bullshit
--#print axioms the_ladder_is_spoken_with_three_pairs_turned
--#print axioms the_two_versions_click
--#print axioms the_same_is_the_same
--| ONE WAY.  The meter counts marks written and never marks erased: number go up, joined with the arrow of time.  A turn
--| run in place writes no mark, and the meter reads nothing for it.  A turn kept is one mark more.  So the two routes are
--| weighed by their ledgers.  The ledgers are one length: the reader infers no difference between the version with the limit
--| and the version without.  Inferred, not proved and not declared: nothing in the record separates them.  Inside the
--| ledgers the halving writes a new state at every turn and the crank writes seven and then repeats itself ninety-nine
--| times.  The same number of entries; not the same marks.  What does separate them is a clock, and no tape holds a clock.
theorem the_two_ledgers_are_one_length : theBisectionLedger.length = theNewtonLedger.length := by
  rw [the_bisection_ledger_length, the_newton_ledger_length]
theorem the_halving_writes_a_new_state_every_turn :
    (theBisectionLedger.zip theBisectionLedger.tail).all (fun q => decide (q.1 ≠ q.2)) = true := by decide +kernel
theorem the_crank_writes_seven_and_then_repeats :
    ((theNewtonLedger.zip theNewtonLedger.tail).take 7).all (fun q => decide (q.1 ≠ q.2)) = true
      ∧ ((theNewtonLedger.zip theNewtonLedger.tail).drop 7).all (fun q => decide (q.1 = q.2)) = true
      ∧ ((theNewtonLedger.zip theNewtonLedger.tail).drop 7).length = 99 := by decide +kernel
theorem a_turn_kept_is_a_mark_written {α : Type} (ledger : List α) (state : α) :
    (ledger ++ [state]).length = ledger.length + 1 := by
  simp only [List.length_append, List.length_cons, List.length_nil]
theorem a_turn_in_place_writes_no_mark {α : Type} (ledger : List α) (i : Nat) (state : α) :
    (ledger.set i state).length = ledger.length := by
  simp only [List.length_set]
theorem the_reader_infers_no_difference :
    the_representation.the_click THE_CH_VERSION_IS_THE_NON_CH_VERSION = true
      ∧ theBisectionLedger.length = theNewtonLedger.length :=
  ⟨the_two_versions_click, the_two_ledgers_are_one_length⟩
--#print axioms the_two_ledgers_are_one_length
--#print axioms the_halving_writes_a_new_state_every_turn
--#print axioms the_crank_writes_seven_and_then_repeats
--#print axioms a_turn_kept_is_a_mark_written
--#print axioms a_turn_in_place_writes_no_mark
--#print axioms the_reader_infers_no_difference
--| THE DOUBLER IS THE KNOWER'S DIAGONAL.  The alternating field steps from a value to its negative: the diagonal p = -q, where the
--| quotient is least, the knower's root; and the train line cannot see it.
theorem the_doubler_is_the_knowers_diagonal (χ : Vec8) (φ : Fin 4 → Vec8) (g : Box4)
    (anti : ∀ x y, the_dot x (the_current_on g y) = - the_dot y (the_current_on g x)) (p : Int) :
    the_alternating_field χ 0 = χ ∧ the_alternating_field χ 1 = the_neg χ
      ∧ the_line_response (the_alternating_field χ) φ g = 0
      ∧ p * (-p) + p * (-p) = - (p * p + (-p) * (-p)) :=
  ⟨by simp [the_alternating_field], by simp [the_alternating_field],
   the_alternating_field_is_a_doubler χ φ g anti, (the_roots_are_reached_on_the_diagonals p).2⟩
--| ON THE DEVICE'S OWN LINKS.  The three turns the device supplies have length one, and on each the square action is Wilson's twice
--| less its square, exactly.
theorem on_the_devices_links_the_square_is_wilsons :
    ∀ q ∈ ([(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)] : List Turns),
      the_turns_action q = 2 * (1 - q.1) - (1 - q.1) * (1 - q.1) := by
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact (the_device_square_is_twice_wilson_less_its_square _ rfl).2
--#print axioms the_constructs_are_laid_three_to_a_rung
--#print axioms the_rows_meet_the_cells
--#print axioms the_doubler_is_the_knowers_diagonal
--#print axioms on_the_devices_links_the_square_is_wilsons
--| THE SLIP, PLACED.  The argument's cells, a hundred and six, land on the place of that number in the list: the compiled argument.
theorem the_slip_is_placed_by_receipt :
    episode8_description.length = 106
      ∧ the_constructs[episode8_description.length - 1]? = some ``Measurement.COMPILED := by
  refine ⟨rfl, rfl⟩
--#print axioms the_slip_is_placed_by_receipt
--| ONE FACT, COMPILED AND EXECUTED.  The same fact read as a satire, compiled, and executed.  Compiled and executed, it writes the
--| same tape; the order between them runs one way, compile before execute, strictly.  The stack at the bottom of the proof is the
--| satire about zero, one cell: the fencepost.  Same tape, different value, strict order: same difference in one data type.
theorem one_fact_compiled_and_executed :
    (Abstraction.compile zero δδxᵢ carefully_chosen_variable_names).equivalation
        = (Abstraction.execute zero δδxᵢ carefully_chosen_variable_names).equivalation
      ∧ Abstraction.lt opaque_wall_of_math (Abstraction.execute zero δδxᵢ carefully_chosen_variable_names)
      ∧ ¬ Abstraction.le (Abstraction.execute zero δδxᵢ carefully_chosen_variable_names) opaque_wall_of_math
      ∧ the_proof.equivalation = [zero, zero, zero]
      ∧ carefully_chosen_variable_names.equivalation.length = 1 := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · simp [Abstraction.lt, opaque_wall_of_math]
  · simp [Abstraction.le, opaque_wall_of_math]
--| THE FRAME IS FREE OF THE SLIP.  The reader's radius rescales both roots by its square, so their ratio, the frame between the
--| reader and the knower, does not move.
theorem the_frame_is_slip_free (r x y : Int) : (r * r * x) * y = (r * r * y) * x := by
  rw [Int.mul_assoc (r * r) x y, Int.mul_assoc (r * r) y x, Int.mul_comm x y]
--#print axioms one_fact_compiled_and_executed
--#print axioms the_frame_is_slip_free
--| THE TRIAL OF JARS.  The argument that compares jars by their colors only is dealt and clicks with the rest (every_rung_clicks,
--| argument 15); the jars sorted by it:
--| one fact compiled and executed, the frame unmoved, the square that halves the slip.
def the_trial_of_jars : List FACT :=
  [IT_COMPILES _ one_fact_compiled_and_executed,
   IT_COMPILES _ the_frame_is_slip_free,
   IT_COMPILES _ a_square_doubles_the_share]
theorem the_jar_of_the_jars_clicks : the_trial_of_jars.all the_representation.the_click = true := rfl
--#print axioms the_jar_of_the_jars_clicks
--| OUT TO SAME DIFFERENCE, BY CLICKS.  Same difference is itself a fact, and it clicks.  Every jar of the trial clicks.  Two facts
--| that click alike are one account.  So every jar of the trial is the same account as same difference: the way out is a click.
theorem same_difference_is_a_click : the_representation.the_click the_representation.SAME_DIFFERENCE = true := rfl
theorem the_trial_of_jars_reaches_same_difference :
    ∀ f ∈ the_trial_of_jars,
      Quot.mk the_representation.same_click f = Quot.mk the_representation.same_click the_representation.SAME_DIFFERENCE := by
  intro f hf
  exact Quot.sound ((List.all_eq_true.mp the_jar_of_the_jars_clicks f hf).trans same_difference_is_a_click.symm)
--#print axioms the_trial_of_jars_reaches_same_difference
--| FOUND A BUG, CALLED.  The compiled argument's comparison is the order on preprints, and nothing called it.  Call it.  The device's
--| preprint is the satire: a result whose stimulus and response are both the fact zero.  The laboratory's preprint is a result
--| whose response is the identity with the laboratory, the one fact that clicks false, and whose proposition is the output less
--| than the expectation.  Read through the order on preprints: the satire comes before the laboratory, and the laboratory
--| before the satire, so the order holds both ways and the strict order fails; with ≤ the bug is found, with < it is not.  And
--| against itself the satire finds nothing: every true response is the same fact.
def the_laboratorys_preprint : ThePreprint.{0} :=
  .results zero the_identity_with_the_laboratory
    (the_high_reading.1 * 10 ^ 9 < (the_laboratory - 21) * the_high_reading.2) Prop Type Type
    (.methodology zero zero Prop Type (.introduction zero Prop))
theorem zero_is_not_the_identity : zero ≠ the_identity_with_the_laboratory := by
  intro h
  have h1 : the_representation.the_click zero = true := rfl
  rw [h, the_identity_does_not_click] at h1
  exact Bool.false_ne_true h1
theorem the_bug_is_found :
    ThePreprint.le the_satire the_laboratorys_preprint
      ∧ ThePreprint.le the_laboratorys_preprint the_satire
      ∧ ¬ ThePreprint.lt the_satire the_laboratorys_preprint := by
  refine ⟨⟨rfl, zero_is_not_the_identity⟩, ⟨rfl, fun h => zero_is_not_the_identity h.symm⟩, ?_⟩
  intro ⟨_, h⟩
  exact h ⟨rfl, fun e => zero_is_not_the_identity e.symm⟩
theorem no_bug_against_the_satire : ¬ ThePreprint.le the_satire the_satire := by
  intro ⟨_, h⟩; exact h rfl
--#print axioms the_bug_is_found
--#print axioms no_bug_against_the_satire
def the_bug_called : List FACT :=
  [IT_COMPILES _ the_bug_is_found, IT_COMPILES _ no_bug_against_the_satire]
theorem the_bug_clicks : the_bug_called.all the_representation.the_click = true := rfl
--#print axioms the_bug_clicks
--| THE ONE DISAGREEMENT, READ BY THE MACHINE.  Of all the clicks, one disagrees: the identity with the laboratory clicks false.
--| Lay it on the computer program and read it back: the machine hooks each fact's truth to the cell below, erases the contents,
--| and reads every cell as the truth.  The zero and the identity read back the same, and both click.  The knower's click says
--| they cannot be the same; the machine's says they are.
theorem the_machine_clicks_both :
    (ComputerProgram.ofTape [zero]).read = (ComputerProgram.ofTape [the_identity_with_the_laboratory]).read
      ∧ (ComputerProgram.ofTape [the_identity_with_the_laboratory]).read.all the_representation.the_click = true
      ∧ (ComputerProgram.ofTape [zero]).read.all the_representation.the_click = true
      ∧ the_representation.the_click the_identity_with_the_laboratory = false := by
  refine ⟨rfl, rfl, rfl, the_identity_does_not_click⟩
--#print axioms the_machine_clicks_both
--| EVERY DISAGREEMENT IS ONE DISAGREEMENT.  The computer program reads every fact as the truth, so its reading and the direct
--| reading part exactly where a fact clicks false.  The identity with the laboratory, the arm T = F, the rejected seed: one false
--| fact read two ways.  And static friction: lay any number of true cells before the identity, more and more of the same, and the
--| machine still reads every cell as true while the identity alone still clicks false.  Below the threshold nothing moves; the
--| reader adds more of the same until it slips, and only the comparison with the threshold no record writes shows it.
open the_representation in
theorem the_machine_reads_every_fact_as_true (f : FACT) :
    (ComputerProgram.ofTape [f]).read = [FACT.Truth] := rfl
open the_representation in
theorem the_readings_disagree_exactly_on_a_false_click (f : FACT) :
    ((ComputerProgram.ofTape [f]).read.all the_click ≠ [f].all the_click) ↔ the_click f = false := by
  rw [the_machine_reads_every_fact_as_true]
  have t : the_click FACT.Truth = true := rfl
  cases h : the_click f <;> simp [List.all_cons, List.all_nil, h, t]
theorem the_machine_reads_a_tape_as_truths (tape : List FACT) :
    (ComputerProgram.ofTape tape).read = List.replicate tape.length FACT.Truth := by
  induction tape with
  | nil => rfl
  | cons f rest ih => exact congrArg (FACT.Truth :: ·) ih
open the_representation in
theorem adding_bullshit_moves_nothing (n : Nat) :
    (ComputerProgram.ofTape (List.replicate n zero ++ [the_identity_with_the_laboratory])).read.all the_click = true
      ∧ the_click the_identity_with_the_laboratory = false := by
  refine ⟨?_, the_identity_does_not_click⟩
  rw [the_machine_reads_a_tape_as_truths]
  have t : the_click FACT.Truth = true := rfl
  simp [t]
--#print axioms the_readings_disagree_exactly_on_a_false_click
--#print axioms adding_bullshit_moves_nothing
def the_static_friction : List FACT :=
  [IT_COMPILES _ the_machine_reads_every_fact_as_true,
   IT_COMPILES _ the_readings_disagree_exactly_on_a_false_click,
   IT_COMPILES _ the_machine_reads_a_tape_as_truths,
   IT_COMPILES _ adding_bullshit_moves_nothing]
theorem the_friction_clicks : the_static_friction.all the_representation.the_click = true := rfl
--#print axioms the_friction_clicks
--| THE THRESHOLD MUST EXIST.  No laboratory is needed.  The device writes its own false: the arm T = F, a coin dealt false, which
--| does not click.  On it, as on every false fact, the machine's reading and the direct reading part.  So there is a threshold:
--| proved, from the device alone.  What it is, the laboratory's constant, the electron's, Leonardo's friction, is the suggestion.
theorem the_threshold_must_exist :
    ∃ f : FACT, (ComputerProgram.ofTape [f]).read.all the_representation.the_click
      ≠ [f].all the_representation.the_click :=
  ⟨the_representation.dealt false, (the_readings_disagree_exactly_on_a_false_click _).mpr rfl⟩
theorem the_device_writes_its_own_false :
    the_representation.the_click (the_representation.dealt false) = false
      ∧ the_representation.middle_table true false = false := ⟨rfl, rfl⟩
--#print axioms the_threshold_must_exist
--#print axioms the_device_writes_its_own_false
def light_it_up : List FACT :=
  [IT_COMPILES _ the_threshold_must_exist, IT_COMPILES _ the_device_writes_its_own_false]
theorem how_is_that_for_a_daisy : light_it_up.all the_representation.the_click = true := rfl
--#print axioms how_is_that_for_a_daisy

--| AT EVERY TURN.  The agreement of the two routes, by induction and not one step at a time.  The square on a sum is at
--| least four of the rectangle, so after any turn at all the crank is above the root, wherever it began.  The halving, turned
--| any number of times, still holds the root between its walls.  So at every turn of the one and every turn of the other
--| the crank is not below the low wall.  And of the step's eight readings six click on true on false, the checked step
--| among them, where the device's own table does not.
theorem six_of_the_eight_click_on_true_on_false :
    ((the_eight_schedules.map the_row_under).filter fun r => r.getD 1 false).length = 6
      ∧ xorTarget.getD 1 false = true
      ∧ do_these_click? true false = false := by decide
theorem the_square_on_the_sum_is_at_least_four_rectangles (x y : Nat) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul]
    have : d * x = x * d := Nat.mul_comm d x
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul]
    have : d * y = y * d := Nat.mul_comm d y
    omega
def the_crank_turned (c : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | n + 1, s => let t := the_crank_turned c n s; (t.1 * t.1 + c * (t.2 * t.2), 2 * t.1 * t.2)
theorem after_any_turn_the_crank_is_above (c n : Nat) (s : Nat × Nat) :
    c * ((the_crank_turned c (n + 1) s).2 * (the_crank_turned c (n + 1) s).2)
      ≤ (the_crank_turned c (n + 1) s).1 * (the_crank_turned c (n + 1) s).1 := by
  show c * ((2 * (the_crank_turned c n s).1 * (the_crank_turned c n s).2) * (2 * (the_crank_turned c n s).1 * (the_crank_turned c n s).2))
      ≤ ((the_crank_turned c n s).1 * (the_crank_turned c n s).1 + c * ((the_crank_turned c n s).2 * (the_crank_turned c n s).2))
        * ((the_crank_turned c n s).1 * (the_crank_turned c n s).1 + c * ((the_crank_turned c n s).2 * (the_crank_turned c n s).2))
  generalize (the_crank_turned c n s).1 = P
  generalize (the_crank_turned c n s).2 = Q
  have h := the_square_on_the_sum_is_at_least_four_rectangles (P * P) (c * (Q * Q))
  have e : c * ((2 * P * Q) * (2 * P * Q)) = 4 * ((P * P) * (c * (Q * Q))) := by
    have e1 : c * ((2 * P * Q) * (2 * P * Q)) = (2 * 2) * ((P * P) * (c * (Q * Q))) := by ac_rfl
    rw [e1]
  rw [e]; exact h
def the_halving_turned (c : Nat) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, s => s
  | n + 1, s =>
    let t := the_halving_turned c n s
    if (t.1 + t.2.1) * (t.1 + t.2.1) ≤ c * ((2 * t.2.2) * (2 * t.2.2))
      then (t.1 + t.2.1, 2 * t.2.1, 2 * t.2.2) else (2 * t.1, t.1 + t.2.1, 2 * t.2.2)
theorem after_any_turn_the_halving_holds_the_root (c n : Nat) (s : Nat × Nat × Nat)
    (h1 : s.1 * s.1 ≤ c * (s.2.2 * s.2.2)) (h2 : c * (s.2.2 * s.2.2) ≤ s.2.1 * s.2.1) :
    (the_halving_turned c n s).1 * (the_halving_turned c n s).1
        ≤ c * ((the_halving_turned c n s).2.2 * (the_halving_turned c n s).2.2)
      ∧ c * ((the_halving_turned c n s).2.2 * (the_halving_turned c n s).2.2)
        ≤ (the_halving_turned c n s).2.1 * (the_halving_turned c n s).2.1 := by
  induction n with
  | zero => exact ⟨h1, h2⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    have k := the_halving_keeps_the_root_and_halves_the_width c _ _ _ i1 i2
    simp only [the_halving_turned]
    split
    · next hc => exact ⟨hc, k.2.1⟩
    · next hc => exact ⟨k.1, Nat.le_of_lt (Nat.lt_of_not_le hc)⟩
theorem at_every_turn_the_crank_is_not_below_the_low_wall (c m n : Nat) (s : Nat × Nat) (w : Nat × Nat × Nat)
    (h1 : w.1 * w.1 ≤ c * (w.2.2 * w.2.2)) (h2 : c * (w.2.2 * w.2.2) ≤ w.2.1 * w.2.1) :
    (the_halving_turned c n w).1 * (the_crank_turned c (m + 1) s).2
      ≤ (the_crank_turned c (m + 1) s).1 * (the_halving_turned c n w).2.2 :=
  the_crank_is_never_below_the_low_wall c _ _ _ _
    (after_any_turn_the_halving_holds_the_root c n w h1 h2).1 (after_any_turn_the_crank_is_above c m s)
--#print axioms six_of_the_eight_click_on_true_on_false
--#print axioms the_square_on_the_sum_is_at_least_four_rectangles
--#print axioms after_any_turn_the_crank_is_above
--#print axioms after_any_turn_the_halving_holds_the_root
--#print axioms at_every_turn_the_crank_is_not_below_the_low_wall
--| THE FOURTH COMMUTATOR.  The author's, 16 November 2026: the fourth commutator is the order of the interpretation, the
--| inferred argument's same difference, the knower's constant compared to the experience.  The order of the two coins is the
--| click table itself.  It is the same and one way: the stays, and the arm false on true.  Read both ways it is the same
--| and nothing else.  One way and not back is false on true alone: the arm of Maxwell and Dirac.  Back and not one way is
--| true on false alone: the arm of Schroedinger, the one that is false.  In the device the order reads both ways, so the
--| fourth commutator is nothing there.  Against the world it runs one way, and that is where the reading is less than
--| the laboratory's.  The slip is on the arm false on true.  Of the four, this is the one that names an arm.
def the_order_of_the_coins (a b : Bool) : Bool := !a || b
theorem the_click_table_is_the_order_of_the_coins :
    ∀ a b : Bool, do_these_click? a b = the_order_of_the_coins a b := by decide
theorem the_order_is_the_same_and_one_way :
    ∀ a b : Bool, (if the_order_of_the_coins a b then (1 : Int) else 0)
      = the_scaled_identity 1 a b + the_order_that_goes_one_way a b := by decide
theorem read_both_ways_the_order_is_the_same :
    ∀ a b : Bool, (the_order_of_the_coins a b && the_order_of_the_coins b a) = (a == b) := by decide
theorem one_way_and_not_back_is_false_on_true :
    ∀ a b : Bool, (the_order_of_the_coins a b && !the_order_of_the_coins b a) = true ↔ (a = false ∧ b = true) := by decide
theorem back_and_not_one_way_is_true_on_false :
    ∀ a b : Bool, (the_order_of_the_coins b a && !the_order_of_the_coins a b) = true ↔ (a = true ∧ b = false) := by decide
theorem in_the_device_the_order_reads_both_ways :
    the_knower.inferred? the_conclusion the_alpha ∧ the_knower.inferred? the_alpha the_conclusion :=
  ⟨the_knower_reads_one_way, the_device_reads_it_back⟩
theorem against_the_world_the_order_runs_one_way :
    the_high_reading.fst * 10 ^ 9 < (the_laboratory - 21) * the_high_reading.snd := the_output_is_less_than_the_expectation
--#print axioms the_click_table_is_the_order_of_the_coins
--#print axioms the_order_is_the_same_and_one_way
--#print axioms read_both_ways_the_order_is_the_same
--#print axioms one_way_and_not_back_is_false_on_true
--#print axioms back_and_not_one_way_is_true_on_false
--#print axioms in_the_device_the_order_reads_both_ways
--#print axioms against_the_world_the_order_runs_one_way
--| GRAVITY AGAINST THE FLOW.  The author's, 16 November 2026: false on false is closed by rfl, so the device cannot detect
--| it, and it is excluded by not being included in the trick; this is the piece of information the knower brings.  Both
--| stays are closed by rfl, and neither crossing is.  The device cannot tell the stays apart: one weight, one click, no
--| share of the sign, one place in the order.  The trick deals true on true and the two crossings; false on false is not
--| dealt.  Which stay is gravity and which the flow is not in the device.  The knower brings it.
theorem both_stays_are_closed_by_rfl : (true = true) ∧ (false = false) := ⟨rfl, rfl⟩
theorem the_device_cannot_tell_the_stays_apart :
    the_arm_weight true true = the_arm_weight false false
      ∧ do_these_click? true true = do_these_click? false false
      ∧ the_table_dot the_full_table the_sign_table = 0
      ∧ the_order_of_the_coins true true = the_order_of_the_coins false false := by decide
theorem neither_crossing_is_closed_by_rfl : ¬ (true = false) ∧ ¬ (false = true) := by decide
--#print axioms both_stays_are_closed_by_rfl
--#print axioms the_device_cannot_tell_the_stays_apart
--#print axioms neither_crossing_is_closed_by_rfl
--| THE DERIVATION THAT WAS MISSING.  The author's, 16 November 2026: the device is implementing something that shares a
--| description with Navier and Stokes and with the electron.  The action is a cube, and its slope is the residual.  Take
--| the residual as a rate and write y as less u-prime over thirteen u: what is left is a line, u-double-prime and thirty-six
--| u-prime and two hundred thirty-four u, the table's own trace and determinant.  The residual and the table are one
--| equation.  That change is the one that makes a flow into heat.  The clock is a root of the round trip: an operator of the
--| first order whose square is a number, as Dirac asked.  And the arm without the thirteen is the action without the cube.
--| The form is shared.  The numbers are counted here and not derived from a flow or an electron.
theorem the_action_is_cubic_and_its_slope_is_the_residual (y h : Int) :
    (13 * ((y + h) * (y + h) * (y + h)) - 54 * ((y + h) * (y + h)) + 54 * (y + h)) - (13 * (y * y * y) - 54 * (y * y) + 54 * y)
      = 3 * h * (13 * (y * y) - 36 * y + 18) + h * h * (39 * y - 54) + 13 * (h * h * h) := by
  simp only [Int.mul_sub, Int.add_mul, Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_residual_as_a_rate_is_the_table_as_a_line (u v w : Int) :
    (v * v - w * u) - (v * v + 36 * (u * v) + 234 * (u * u)) = - (u * (w + 36 * v + 234 * u)) := by
  simp only [Int.mul_add]
  ac_nf; simp only [← Int.mul_assoc]; omega
theorem the_line_has_the_tables_own_numbers :
    the_table_trace the_full_table = 36 ∧ the_table_determinant the_full_table = 234
      ∧ (readers_experience.bent_card : Int) * 18 = 234 := by decide
theorem the_clock_is_a_root_of_the_round_trip :
    ∀ a b : Bool, the_table_product the_clock_table the_clock_table a b = the_scaled_identity 90 a b := by decide
theorem the_arm_without_the_thirteen_is_the_action_without_the_cube :
    (the_arm_weight true false = the_dimensions_of_universe)
      ∧ (the_arm_weight true true = readers_experience.bent_card + the_dimensions_of_universe)
      ∧ (the_arm_weight false true = readers_experience.bent_card + the_dimensions_of_universe)
      ∧ (the_arm_weight false false = readers_experience.bent_card + the_dimensions_of_universe)
      ∧ (readers_experience.bent_card = an_exact_polynomial_description) := by decide
--#print axioms the_action_is_cubic_and_its_slope_is_the_residual
--#print axioms the_residual_as_a_rate_is_the_table_as_a_line
--#print axioms the_line_has_the_tables_own_numbers
--#print axioms the_clock_is_a_root_of_the_round_trip
--#print axioms the_arm_without_the_thirteen_is_the_action_without_the_cube
--| THE DETECTOR, AND THE BOOT.  The author's: the blanks are the nowtrinos, closed by rfl whatever they mean, and the length
--| of the list is their detector; and the crank starts where it does because of the boot.  The length does not read the
--| meaning.  The crank starts at five for each cell of the description, over eighteen squared.
theorem the_length_does_not_read_the_meaning {α β : Type} (meaning : α → β) (tape : List α) :
    (tape.map meaning).length = tape.length := List.length_map ..
theorem the_crank_starts_at_the_boot :
    the_meaningless_symbols = (the_dimensions_of_universe * episode8_description.length, the_arm_weight true true * the_arm_weight true true)
      ∧ the_meaningless_symbols = (530, 324) ∧ episode8_description.length = 106 := by decide
--#print axioms the_length_does_not_read_the_meaning
--#print axioms the_crank_starts_at_the_boot
--| THE DESCENT.  Sixteen, eight, four, two, one.  The step is two clauses, a before and an after.  The after reads two
--| ways and not four, and that is the first halving: given.  The author's, 16 November 2026: what halves eight is before
--| and after, the frinkahedron again, just bigger; it is the separation of true on false from false on true, side by
--| side.  The before clause under its four signatures forbids one arm each, and tells the two crossings apart; the after
--| clause cannot.  Keep the before and the eight are four.  The before clause under east is the click table.  And what
--| halves four is the frinkahedron: the spatial decomposition, true on true, what is in the machine.  Two coins, each
--| inside or on the edge; the boundary drops the inside and leaves the before, one in and one on the edge, and the after,
--| both on the edge.  And two are one by the second variation, before less after.  The clicks and the clock again.
def the_one_clause : Sum := .add cookFACT varA varB (.zero True varA)
def the_clause_at (slot : Nat) (g : Signature) : List Bool :=
  [ (the_one_clause.holds (assign true true) (uniform g) slot).1, (the_one_clause.holds (assign true false) (uniform g) slot).1,
    (the_one_clause.holds (assign false true) (uniform g) slot).1, (the_one_clause.holds (assign false false) (uniform g) slot).1 ]
theorem the_before_clause_under_the_four_signatures :
    the_signatures.map (the_clause_at 0)
      = [[true, true, true, false], [false, true, true, true], [true, true, false, true], [true, false, true, true]] := by decide
theorem each_reading_of_the_before_clause_forbids_one_arm :
    (the_signatures.map (the_clause_at 0)).all (fun r => (r.filter fun b => !b).length == 1) = true := by decide
theorem the_after_clause_reads_two_ways :
    the_signatures.map (the_clause_at 2)
      = [[true, true, true, false], [false, true, true, true], [false, true, true, true], [true, true, true, false]] := by decide
theorem every_interpretation_is_a_before_and_an_after :
    the_sixteen_schedules.all (fun s =>
      the_row_under s == List.zipWith (· && ·) (the_clause_at 0 s.1) (the_clause_at 2 s.2)) = true := by decide
theorem the_click_table_is_the_before_clause_under_east :
    the_clause_at 0 .east
      = [do_these_click? true true, do_these_click? true false,
         do_these_click? false true, do_these_click? false false] := by decide
theorem sixteen_eight_four_two :
    the_sixteen_schedules.length = 16
      ∧ ((the_sixteen_schedules.map fun s => (the_clause_at 0 s.1, the_clause_at 2 s.2)).eraseDups).length = 8
      ∧ ((the_signatures.map (the_clause_at 0)).eraseDups).length = 4
      ∧ ((the_signatures.map (the_clause_at 2)).eraseDups).length = 2 := by decide
theorem the_after_clause_cannot_tell_the_crossings_apart :
    (the_signatures.map (the_clause_at 2)).all (fun r => r.getD 1 false == r.getD 2 false) = true := by decide
theorem the_before_clause_tells_the_crossings_apart :
    (the_clause_at 0 .west).getD 1 false ≠ (the_clause_at 0 .west).getD 2 false
      ∧ (the_clause_at 0 .east).getD 1 false ≠ (the_clause_at 0 .east).getD 2 false
      ∧ (the_clause_at 0 .west).getD 1 false = (the_clause_at 0 .east).getD 2 false := by decide
def the_four_places : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
theorem the_frinkahedron_drops_the_inside :
    (the_four_places.filter fun p => p.1 || p.2).length = 3
      ∧ (the_four_places.filter fun p => p.1 != p.2).length = 2
      ∧ (the_four_places.filter fun p => p.1 && p.2).length = 1
      ∧ (the_four_places.filter fun p => !(p.1 || p.2)) = [(false, false)] := by decide
--#print axioms the_before_clause_under_the_four_signatures
--#print axioms each_reading_of_the_before_clause_forbids_one_arm
--#print axioms the_after_clause_reads_two_ways
--#print axioms every_interpretation_is_a_before_and_an_after
--#print axioms the_click_table_is_the_before_clause_under_east
--#print axioms sixteen_eight_four_two
--#print axioms the_after_clause_cannot_tell_the_crossings_apart
--#print axioms the_before_clause_tells_the_crossings_apart
--#print axioms the_frinkahedron_drops_the_inside
--| EVERY BRACKET.  What is left after a turn of the crank is the square of what was left, and against its own width it
--| falls by quarters, turn after turn, link by link.  So take any wall that stands above the root, however close.  There
--| is a turn after which the crank is at or under it.  With the halving holding the root from both sides and the crank
--| never under the low wall, the two routes close on one place, for every bracket, by receipt.
def what_is_left (c : Nat) (t : Nat × Nat) : Nat := t.1 * t.1 - c * (t.2 * t.2)
theorem the_crank_keeps_its_feet (c : Nat) (s : Nat × Nat) (hP : 0 < s.1) (hQ : 0 < s.2) (n : Nat) :
    0 < (the_crank_turned c n s).1 ∧ 0 < (the_crank_turned c n s).2 := by
  induction n with
  | zero => exact ⟨hP, hQ⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    show 0 < (the_crank_turned c n s).1 * (the_crank_turned c n s).1 + c * ((the_crank_turned c n s).2 * (the_crank_turned c n s).2)
        ∧ 0 < 2 * (the_crank_turned c n s).1 * (the_crank_turned c n s).2
    exact ⟨Nat.lt_of_lt_of_le (Nat.mul_pos i1 i1) (Nat.le_add_right _ _), Nat.mul_pos (Nat.mul_pos (by decide) i1) i2⟩
theorem what_is_left_is_squared (c P Q : Nat) (h : c * (Q * Q) ≤ P * P) :
    (P * P + c * (Q * Q)) * (P * P + c * (Q * Q)) - c * ((2 * P * Q) * (2 * P * Q))
      = (P * P - c * (Q * Q)) * (P * P - c * (Q * Q)) := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
  have e1 : c * ((2 * P * Q) * (2 * P * Q)) = (2 * 2) * ((P * P) * (c * (Q * Q))) := by ac_rfl
  rw [e1, he, Nat.add_sub_cancel_left]
  generalize c * (Q * Q) = x
  have e2 : (x + e + x) * (x + e + x) = 2 * 2 * ((x + e) * x) + e * e := by
    simp only [Nat.mul_add, Nat.add_mul]
    have : e * x = x * e := Nat.mul_comm e x
    omega
  rw [e2, Nat.add_sub_cancel_left]
theorem one_link_of_the_chain (a B d F g H k : Nat) (hB : 0 < B) (q : a * (4 * B) ≤ g * H) (ih : g * d * F ≤ k * B) :
    a * (d * 4) * F ≤ k * H := by
  have h1 := Nat.mul_le_mul_right (d * F) q
  have h2 := Nat.mul_le_mul_right H ih
  have e1 : a * (4 * B) * (d * F) = (a * (d * 4) * F) * B := by ac_rfl
  have e2 : g * H * (d * F) = g * d * F * H := by ac_rfl
  have e3 : k * B * H = (k * H) * B := by ac_rfl
  rw [e1, e2] at h1
  rw [e3] at h2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) hB
theorem one_turn_quarters_what_is_left (c P Q : Nat) (h : c * (Q * Q) ≤ P * P) :
    what_is_left c (P * P + c * (Q * Q), 2 * P * Q) * (4 * (Q * Q))
      ≤ what_is_left c (P, Q) * ((2 * P * Q) * (2 * P * Q)) := by
  show ((P * P + c * (Q * Q)) * (P * P + c * (Q * Q)) - c * ((2 * P * Q) * (2 * P * Q))) * (4 * (Q * Q))
      ≤ (P * P - c * (Q * Q)) * ((2 * P * Q) * (2 * P * Q))
  rw [what_is_left_is_squared c P Q h]
  exact a_turn_of_the_crank_quarters_what_is_left c P Q
theorem what_is_left_falls_by_quarters (c : Nat) (s : Nat × Nat) (hP : 0 < s.1) (hQ : 0 < s.2) (m : Nat) :
    what_is_left c (the_crank_turned c (m + 1) s) * 4 ^ m * ((the_crank_turned c 1 s).2 * (the_crank_turned c 1 s).2)
      ≤ what_is_left c (the_crank_turned c 1 s) * ((the_crank_turned c (m + 1) s).2 * (the_crank_turned c (m + 1) s).2) := by
  induction m with
  | zero => simp only [Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _
  | succ m ih =>
    have above := after_any_turn_the_crank_is_above c m s
    have feet := (the_crank_keeps_its_feet c s hP hQ (m + 1)).2
    have q := one_turn_quarters_what_is_left c (the_crank_turned c (m + 1) s).1 (the_crank_turned c (m + 1) s).2 above
    rw [Nat.pow_succ]
    exact one_link_of_the_chain _ _ _ _ _ _ _ (Nat.mul_pos feet feet) q ih
theorem the_last_step_into_the_bracket (c P Q E E1 D hi F N : Nat)
    (hPP : P * P = c * (Q * Q) + E) (hg : c * (D * D) < hi * hi)
    (chain : E * N * F ≤ E1 * (Q * Q)) (hN : E1 * (D * D) < N) (hF : 0 < F) (hQ : 0 < Q) :
    P * D ≤ hi * Q := by
  apply Nat.le_of_not_lt
  intro h
  have s : (hi * Q) * (hi * Q) < (P * D) * (P * D) := Nat.mul_self_lt_mul_self h
  have a : (hi * Q) * (hi * Q) = (hi * hi) * (Q * Q) := by ac_rfl
  have b : (P * D) * (P * D) = (P * P) * (D * D) := by ac_rfl
  rw [a, b, hPP, Nat.add_mul] at s
  have g1 : (c * (D * D) + 1) * (Q * Q) ≤ (hi * hi) * (Q * Q) := Nat.mul_le_mul_right _ hg
  rw [Nat.add_mul, Nat.one_mul] at g1
  have e1 : c * (D * D) * (Q * Q) = c * (Q * Q) * (D * D) := by ac_rfl
  have lt1 : Q * Q < E * (D * D) := by omega
  have QQpos : 0 < Q * Q := Nat.mul_pos hQ hQ
  have Npos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hN
  have c1 := Nat.mul_le_mul_right (D * D) chain
  have c2 : (Q * Q) * (N * F) < (E * (D * D)) * (N * F) := Nat.mul_lt_mul_of_pos_right lt1 (Nat.mul_pos Npos hF)
  have c3 : E1 * (D * D) * (Q * Q) < N * (Q * Q) := Nat.mul_lt_mul_of_pos_right hN QQpos
  have c4 : N * (Q * Q) ≤ N * (Q * Q) * F := Nat.le_mul_of_pos_right _ hF
  have r1 : E * N * F * (D * D) = (E * (D * D)) * (N * F) := by ac_rfl
  have r2 : E1 * (Q * Q) * (D * D) = E1 * (D * D) * (Q * Q) := by ac_rfl
  have r3 : N * (Q * Q) * F = (Q * Q) * (N * F) := by ac_rfl
  rw [r1, r2] at c1
  rw [r3] at c4
  omega
theorem for_every_bracket_there_is_a_turn (c : Nat) (s : Nat × Nat) (hP : 0 < s.1) (hQ : 0 < s.2) (hi D : Nat)
    (hg : c * (D * D) < hi * hi) :
    ∃ m, (the_crank_turned c m s).1 * D ≤ hi * (the_crank_turned c m s).2 := by
  refine ⟨what_is_left c (the_crank_turned c 1 s) * (D * D) + 1, ?_⟩
  have chain := what_is_left_falls_by_quarters c s hP hQ (what_is_left c (the_crank_turned c 1 s) * (D * D))
  have above := after_any_turn_the_crank_is_above c (what_is_left c (the_crank_turned c 1 s) * (D * D)) s
  have feet := the_crank_keeps_its_feet c s hP hQ
  have hN : what_is_left c (the_crank_turned c 1 s) * (D * D) < 4 ^ (what_is_left c (the_crank_turned c 1 s) * (D * D)) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  exact the_last_step_into_the_bracket c _ _ _ _ D hi _ _ (Nat.add_sub_of_le above).symm hg chain hN
    (Nat.mul_pos (feet 1).2 (feet 1).2) (feet _).2
theorem the_crank_enters_every_bracket_above_the_gap (hi D : Nat) (hg : 360 * (D * D) < hi * hi) :
    ∃ m, (the_crank_turned 360 m (23, 1)).1 * D ≤ hi * (the_crank_turned 360 m (23, 1)).2 :=
  for_every_bracket_there_is_a_turn 360 (23, 1) (by decide) (by decide) hi D hg
--#print axioms the_crank_keeps_its_feet
--#print axioms what_is_left_is_squared
--#print axioms one_link_of_the_chain
--#print axioms one_turn_quarters_what_is_left
--#print axioms what_is_left_falls_by_quarters
--#print axioms the_last_step_into_the_bracket
--#print axioms for_every_bracket_there_is_a_turn
--#print axioms the_crank_enters_every_bracket_above_the_gap
--| THE SLIP, TRACKED DOWN AND MEASURED.  The slip is in the comparison, not the computation.  It runs one way: the reading
--| is the lesser.  One way and not back is the arm false on true.  So hold the gain and the stays and the frame, and ask
--| what round trip would print the laboratory's number.  Its root is a ratio of whole numbers, and its square is over
--| ninety: ninety and ninety-four thousandths.  Put all of it on the arm false on true and that arm would weigh eighteen
--| and nineteen thousandths: more than a fifty-fourth of a mark over, and less than a fifty-third.  That is the slip, in
--| marks, on the arm where it is.
def the_root_the_laboratory_asks_for : Nat × Nat := (65 * the_laboratory - 18 * 324 * 10 ^ 9, 324 * 10 ^ 9)
theorem the_laboratory_asks_for_a_longer_round_trip :
    the_root_the_laboratory_asks_for = (3075339946505, 324000000000)
      ∧ 90 * (the_root_the_laboratory_asks_for.2 * the_root_the_laboratory_asks_for.2)
          < the_root_the_laboratory_asks_for.1 * the_root_the_laboratory_asks_for.1 := by decide +kernel
theorem the_round_trip_the_laboratory_asks_for_is_bracketed :
    900940 * (the_root_the_laboratory_asks_for.2 * the_root_the_laboratory_asks_for.2)
        < 10000 * (the_root_the_laboratory_asks_for.1 * the_root_the_laboratory_asks_for.1)
      ∧ 10000 * (the_root_the_laboratory_asks_for.1 * the_root_the_laboratory_asks_for.1)
        < 900941 * (the_root_the_laboratory_asks_for.2 * the_root_the_laboratory_asks_for.2) := by decide +kernel
theorem the_arm_false_on_true_would_weigh_this_much_more :
    5 * 18018815 * (the_root_the_laboratory_asks_for.2 * the_root_the_laboratory_asks_for.2)
        < 1000000 * (the_root_the_laboratory_asks_for.1 * the_root_the_laboratory_asks_for.1)
      ∧ 1000000 * (the_root_the_laboratory_asks_for.1 * the_root_the_laboratory_asks_for.1)
        < 5 * 18018816 * (the_root_the_laboratory_asks_for.2 * the_root_the_laboratory_asks_for.2) := by decide +kernel
theorem the_slip_is_between_a_fifty_fourth_and_a_fifty_third_of_a_mark :
    5 * (the_root_the_laboratory_asks_for.2 * the_root_the_laboratory_asks_for.2)
        < 54 * (the_root_the_laboratory_asks_for.1 * the_root_the_laboratory_asks_for.1
                - 90 * (the_root_the_laboratory_asks_for.2 * the_root_the_laboratory_asks_for.2))
      ∧ 53 * (the_root_the_laboratory_asks_for.1 * the_root_the_laboratory_asks_for.1
                - 90 * (the_root_the_laboratory_asks_for.2 * the_root_the_laboratory_asks_for.2))
        < 5 * (the_root_the_laboratory_asks_for.2 * the_root_the_laboratory_asks_for.2) := by decide +kernel
--#print axioms the_laboratory_asks_for_a_longer_round_trip
--#print axioms the_round_trip_the_laboratory_asks_for_is_bracketed
--#print axioms the_arm_false_on_true_would_weigh_this_much_more
--#print axioms the_slip_is_between_a_fifty_fourth_and_a_fifty_third_of_a_mark
--| THREE ZEROS HELD.  The author's, 16 November 2026: there are three zeros to hold constant to find the fourth, which is one
--| of the inferred constant's representations: nothing, one, the reading and the other root.  Hold nothing, one and the
--| other root, and let the fourth go to the laboratory's number.  Then the slip is the fourth zero's alone, and it splits in
--| two equal parts: half on the middle of the two roots, which is the clicks, and half on their half-distance, which is the
--| clock.  With the gain held, the stays would weigh eighteen and two and a half thousandths, and the arm false on true
--| eighteen and nine thousandths: more than a hundred-and-seventh of a mark over, and less than a hundred-and-sixth.  Half
--| of what it was with only the round trip let go.
theorem with_three_zeros_held_the_slip_splits_in_half (the_reading the_other_root the_asked : Int) :
    (the_asked + the_other_root) - (the_reading + the_other_root) = the_asked - the_reading
      ∧ (the_asked - the_other_root) - (the_reading - the_other_root) = the_asked - the_reading := by
  constructor <;> omega
def the_clock_low : Nat := the_root_the_laboratory_asks_for.1 * 10 ^ 30 + the_root_the_laboratory_asks_for.2 * the_root_ninety_below
def the_clock_high : Nat := the_root_the_laboratory_asks_for.1 * 10 ^ 30 + the_root_the_laboratory_asks_for.2 * (the_root_ninety_below + 1)
def the_clock_scale : Nat := the_root_the_laboratory_asks_for.2 * 10 ^ 30
theorem with_three_zeros_held_the_arm_false_on_true_would_weigh :
    20 * 18009406 * (the_clock_scale * the_clock_scale) < 1000000 * (the_clock_low * the_clock_low)
      ∧ 1000000 * (the_clock_high * the_clock_high) < 20 * 18009407 * (the_clock_scale * the_clock_scale) := by decide +kernel
theorem with_three_zeros_held_the_slip_is_one_mark_in_a_hundred_and_six :
    106 * (the_clock_high * the_clock_high - 360 * (the_clock_scale * the_clock_scale)) < 20 * (the_clock_scale * the_clock_scale)
      ∧ 20 * (the_clock_scale * the_clock_scale) < 107 * (the_clock_low * the_clock_low - 360 * (the_clock_scale * the_clock_scale)) := by
  decide +kernel
theorem with_three_zeros_held_the_stays_would_weigh :
    2478 * (2 * the_clock_scale)
        < 1000000 * (the_root_the_laboratory_asks_for.1 * 10 ^ 30 - the_root_the_laboratory_asks_for.2 * (the_root_ninety_below + 1))
      ∧ 1000000 * (the_root_the_laboratory_asks_for.1 * 10 ^ 30 - the_root_the_laboratory_asks_for.2 * the_root_ninety_below)
        < 2479 * (2 * the_clock_scale) := by decide +kernel
--#print axioms with_three_zeros_held_the_slip_splits_in_half
--#print axioms with_three_zeros_held_the_arm_false_on_true_would_weigh
--#print axioms with_three_zeros_held_the_slip_is_one_mark_in_a_hundred_and_six
--#print axioms with_three_zeros_held_the_stays_would_weigh
--| THE ONE THAT IS A NOTHING.  The author's, 16 November 2026: the uncomputable one that is a nothing that is always
--| approached is the limit you are looking for.  From the trial gap, what is left after any number of turns is thirteen to
--| a power of two: a whole number, and never less than one.  Against its own width it falls by quarters and goes to
--| nothing.  One, always; nothing, in the limit; and no turn at which the one becomes the nothing.
theorem what_is_left_is_a_power_of_thirteen (m : Nat) :
    what_is_left 360 (the_crank_turned 360 m (23, 1)) = 13 ^ (2 ^ (m + 1)) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have above : 360 * ((the_crank_turned 360 m (23, 1)).2 * (the_crank_turned 360 m (23, 1)).2)
        ≤ (the_crank_turned 360 m (23, 1)).1 * (the_crank_turned 360 m (23, 1)).1 := by
      cases m with
      | zero => decide
      | succ k => exact after_any_turn_the_crank_is_above 360 k (23, 1)
    have sq := what_is_left_is_squared 360 (the_crank_turned 360 m (23, 1)).1 (the_crank_turned 360 m (23, 1)).2 above
    have ih' : (the_crank_turned 360 m (23, 1)).1 * (the_crank_turned 360 m (23, 1)).1
        - 360 * ((the_crank_turned 360 m (23, 1)).2 * (the_crank_turned 360 m (23, 1)).2) = 13 ^ (2 ^ (m + 1)) := ih
    rw [ih', ← Nat.pow_add] at sq
    have e : 2 ^ (m + 1) + 2 ^ (m + 1) = 2 ^ (m + 1 + 1) := by rw [Nat.pow_succ 2 (m + 1)]; omega
    rw [e] at sq
    exact sq
theorem the_one_that_is_always_left (m : Nat) : 1 ≤ what_is_left 360 (the_crank_turned 360 m (23, 1)) := by
  rw [what_is_left_is_a_power_of_thirteen]; exact Nat.pow_pos (by decide)
--#print axioms what_is_left_is_a_power_of_thirteen
--#print axioms the_one_that_is_always_left
--| AREA, TRACKED DOWN.  The author's, 16 November 2026: the three numbers of the residual are inductives of the device;
--| thirty-six is Closure, and thirteen and eighteen are Area and Abstraction; Area is just a count of counts.  Of the
--| thirty-six inductives of the five episodes, in the order of the arguments, Area stands thirteenth, Abstraction eighteenth
--| and Closure last.  And the thirteen is a count of counts.  Take as many tapes from the inferred end as Stokes's tape is
--| long, four; their lengths are three, five, three and two; a tape of tapes is as long as its lengths summed; thirteen.
--| An area: so many panels, each so high.  Area's own reading, the Riemann sum, counts its cells the same way.
def the_inductives_of_the_five_episodes : List Lean.Name :=
  ((List.range 37).filterMap fun k => the_constructs[3 * k + 1]?).filter (· != ``Measurement.ComputerProgram)
theorem area_abstraction_and_closure_stand_thirteenth_eighteenth_and_thirty_sixth :
    the_inductives_of_the_five_episodes.length = 36
      ∧ the_inductives_of_the_five_episodes[12]? = some ``Measurement.Area
      ∧ the_inductives_of_the_five_episodes[17]? = some ``Measurement.Abstraction
      ∧ the_inductives_of_the_five_episodes[35]? = some ``Measurement.Closure := by decide
theorem a_tape_of_tapes_is_as_long_as_its_lengths_summed (tapes : List (List FACT)) :
    tapes.flatten.length = (tapes.map List.length).sum := List.length_flatten ..
theorem the_thirteen_is_a_count_of_counts :
    (the_steps_of_the_argument.reverse.take the_orbital_data_points).map List.length = [3, 5, 3, 2]
      ∧ the_orbital_data_points = the_nowtrino_path.stokes.length
      ∧ bent_card = ((the_steps_of_the_argument.reverse.take the_orbital_data_points).map List.length).sum
      ∧ bent_card = 13 := by decide
theorem areas_reading_is_a_count_of_its_cells : ast₁.riemann_integrate.length = 2 ∧ ast₀.riemann_integrate.length = 1 := by decide
--#print axioms area_abstraction_and_closure_stand_thirteenth_eighteenth_and_thirty_sixth
--#print axioms a_tape_of_tapes_is_as_long_as_its_lengths_summed
--#print axioms the_thirteen_is_a_count_of_counts
--#print axioms areas_reading_is_a_count_of_its_cells
--| THE WALK OUT.  The author's, 16 November 2026: now Area is List.length, see?  We can walk the device out from here.  The
--| bent card is written for any reader of a tape, and the device hands it one: the length.  From that one reader, all of it.
--| The tapes: Stokes's four, Gauss's five, the basis's two, the coefficient's thirteen, the memory's eighteen, the
--| description's hundred and six.  The numbers: thirteen is the coefficient tape; eighteen the memory tape; thirty-six the
--| basis by the memory, two eighteens.  The fencepost: the memory squared, and Gauss's five.  The start: the description by
--| Gauss's, over the memory squared, which is the boot.  One turn: thirteen x squared less eighteen y squared, over twenty-six
--| x y less thirty-six y squared, which is Newton's.  As many turns as the description is long.  Then the fencepost again.
theorem the_walk_out_from_the_length :
    an_exact_polynomial_description = the_coefficient_tape.length
      ∧ the_number_of_symbols_that_must_be_written_to_express_this = the_memory_tape.length
      ∧ the_trace_of_truth_in_the_device = the_basis.the_reading.length * the_memory_tape.length
      ∧ the_first_step_of_the_proof_is_to_eschew_the_naturals_unless_proven_to_exist_without_peano
          = (the_epsilon_tape.length * the_epsilon_tape.length, the_coordinate_system.gauss.length)
      ∧ the_meaningless_symbols = (episode8_description.length * the_coordinate_system.gauss.length,
                          the_epsilon_tape.length * the_epsilon_tape.length) := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem the_lengths_on_the_walk :
    (the_nowtrino_path.stokes.length, the_coordinate_system.gauss.length, the_basis.the_reading.length,
      the_coefficient_tape.length, the_memory_tape.length, episode8_description.length) = (4, 5, 2, 13, 18, 106) := by decide
theorem one_turn_of_the_devices_own_crank (scale x y : Nat) :
    let next := bent_card.the_device_computing_the_next_configuration Nat List.length scale (x, y)
    next = (x, y) ∨ next = (13 * x * x - 18 * y * y, 2 * 13 * x * y - 36 * y * y) := by
  simp only [bent_card.the_device_computing_the_next_configuration]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl
--#print axioms the_walk_out_from_the_length
--#print axioms the_lengths_on_the_walk
--#print axioms one_turn_of_the_devices_own_crank
--| ABSTRACTION, TRACKED DOWN.  The author's, 16 November 2026: abstraction is the idea that you can have two things next to
--| each other on the tape that do a similar process and get the same answer.  It is the cross product, with compile before
--| execute.  The two can be next to each other or doubly encoded, depending on variance: adjacent, or indistinct.  Adjacent:
--| before comes before after in a total order; the first is the compile and the second the execute.  Indistinct: compile and
--| execute run the same code, the first element covariant and the second contravariant.  The device has both.  Adjacent: the
--| memory tape is the coefficient tape with Gauss's next to it, thirteen and five, eighteen.  The cross: Abstraction has two
--| arms of one signature, and of their four pairs three hold and one fails, execute before compile.  Read execute as true
--| and compile as false and those are the arms: three weigh the memory, and true on false weighs Gauss's alone.  Indistinct:
--| Gauss's tape is on the memory twice, once as the count of tapes taken and once as the last tape taken.
theorem the_memory_is_the_coefficient_with_gauss_next_to_it :
    the_memory_tape = the_coefficient_tape ++ the_coordinate_system.gauss := rfl
theorem compile_comes_before_execute_and_not_back (f g : FACT) (e d : Encoding) (a b : Abstraction) :
    (Abstraction.compile f e a ≤ Abstraction.compile g d b)
      ∧ (Abstraction.compile f e a ≤ Abstraction.execute g d b)
      ∧ (Abstraction.execute f e a ≤ Abstraction.execute g d b)
      ∧ ¬ (Abstraction.execute f e a ≤ Abstraction.compile g d b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [LE.le, Abstraction.le]
theorem the_order_of_abstraction_is_the_click_table :
    (the_arm_weight false false, the_arm_weight false true, the_arm_weight true true, the_arm_weight true false)
      = (the_memory_tape.length, the_memory_tape.length, the_memory_tape.length, the_coordinate_system.gauss.length) := by decide
theorem gauss_is_on_the_memory_twice_as_the_count_and_as_the_tape :
    the_memory_tape = from_the_inferred_end the_coordinate_system.gauss.length
      ∧ (the_steps_of_the_argument.reverse.take the_coordinate_system.gauss.length).getLast? = some the_coordinate_system.gauss :=
  ⟨rfl, rfl⟩
--#print axioms the_memory_is_the_coefficient_with_gauss_next_to_it
--#print axioms compile_comes_before_execute_and_not_back
--#print axioms the_order_of_abstraction_is_the_click_table
--#print axioms gauss_is_on_the_memory_twice_as_the_count_and_as_the_tape
--| The author's, the same day: the patter around Abstraction should show you the models on the arms.  Read it, Episode 3.
--| Compile on compile, false on false, the fluid: the margin on that very line is the water hammer, hitting the sign
--| convention.  Execute on execute, true on true, gravity: the margin above says source code has a property very much like
--| upness.  Compile then execute, false on true, the electron: the patter opens on electrons from the wall, and this is the
--| one pair that is strictly in order.  Execute then compile, true on false, the wave equation: it doesn't have to compile,
--| it always seems to execute; in theory it could be false; and the compile line models a likelihood.  The strict order has
--| the arms of the number's: nothing on the first, yes on the third, go on to the tails on true on true, no on true on false.
theorem strictly_only_compile_then_execute_and_execute_goes_on (f g : FACT) (e d : Encoding) (a b : Abstraction) :
    ¬ (Abstraction.compile f e a < Abstraction.compile g d b)
      ∧ (Abstraction.compile f e a < Abstraction.execute g d b)
      ∧ ((Abstraction.execute f e a < Abstraction.execute g d b) = (a < b))
      ∧ ¬ (Abstraction.execute f e a < Abstraction.compile g d b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [LT.lt, Abstraction.lt]
--#print axioms strictly_only_compile_then_execute_and_execute_goes_on
--| CLOSURE, TRACKED DOWN.  The author's, 16 November 2026: the closure is that (T=F) = (F=T) ≤ (T=T) = (T=T).  Three times
--| over.  As statements: true on false is false on true, both being false; true on true is true on true, by rfl; and the
--| first implies the second.  That is the first deal of the game.  As weights: the two different arms weigh five and
--| eighteen, twenty-three; the same arm twice weighs thirty-six, the trace; and what is to spare is the bent card, thirteen.
--| As Closure's own order: one arm, different, stands for the T=F or F=T stanza, and it carries two bounds where same
--| carries one.  A different stanza on a false fact closes under a same stanza on a true one, whatever the bounds, and not
--| back.  So thirty-six is the same written twice, and it closes over the different with an Area left.
theorem true_on_false_is_false_on_true_and_implies_true_on_true :
    ((true = false) = (false = true)) ∧ ((true = true) = (true = true)) ∧ ((true = false) = (false = true) → (true = true) = (true = true)) :=
  ⟨by decide, rfl, fun _ => rfl⟩
theorem the_two_different_arms_weigh_no_more_than_the_same_arm_twice :
    the_arm_weight true false + the_arm_weight false true ≤ the_arm_weight true true + the_arm_weight true true
      ∧ the_arm_weight true true + the_arm_weight true true = the_trace_of_truth_in_the_device
      ∧ the_arm_weight true true + the_arm_weight true true
          = the_arm_weight true false + the_arm_weight false true + bent_card := by decide
theorem a_different_stanza_closes_under_a_same_one_and_not_back (lower slip value : Bullshit) (p : Option Prop) :
    (Closure.different (bitFACT false) lower slip p ≤ Closure.same (bitFACT true) value)
      ∧ ¬ (Closure.same (bitFACT true) value ≤ Closure.different (bitFACT false) lower slip p) := by
  have truth_is_not_false : (bitFACT false).truth ≠ (bitFACT true).truth := fun h => cast h.symm (rfl : true = true)
  constructor
  · show Closure.le _ _
    unfold Closure.le
    exact Or.inl truth_is_not_false
  · show ¬ Closure.le _ _
    unfold Closure.le
    exact fun h => truth_is_not_false h.1.symm
--#print axioms true_on_false_is_false_on_true_and_implies_true_on_true
--#print axioms the_two_different_arms_weigh_no_more_than_the_same_arm_twice
--#print axioms a_different_stanza_closes_under_a_same_one_and_not_back

end Measurement
