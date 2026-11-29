/-
Continuity, and where the choice is.

A function is continuous when for every closeness of the answers there is a closeness of the questions that buys it:
for every k, some m.  That is a statement.  A modulus is a function: for every k, this m.  The statement says something
is there; the modulus says where.  Going from the one to the other is choosing, for every k at once, one m, and that is
choice itself, the countable kind.

Unless every question "does this m serve this k?" clicks.  Then the least m is found by looking, from nothing upward,
and the looking stops because the statement says something is there.  The proof of existence is not opened; it is only
leaned on to say the looking ends.  So with the click, the modulus is found and no choice is billed; without it, the
same theorem must be handed a click, and the only one Lean keeps is choice.

The reals here already carry their moduli: a sum reads each real at stage two n and one, and a product as far on as the
walls are high.  That is why nothing built so far needed choice: every operation said where, not only that.
-/
import Meanings
import Meanings.Arithmetic

namespace Meanings

--| THE MODULI ALREADY CARRIED.  A sum reads each real at stage two n and one; a product as far on as the walls are high.
theorem the_sum_carries_its_modulus (x y : Bracketed) (n : Nat) :
    (x.add y).low n = (x.low (2 * n + 1)).add (y.low (2 * n + 1))
      ∧ (x.add y).high n = (x.high (2 * n + 1)).add (y.high (2 * n + 1)) := ⟨rfl, rfl⟩

theorem the_product_carries_its_modulus (x y : Bracketed) (n : Nat) :
    (x.mul y).low n = (x.low (x.stageForProduct y n)).mul (y.low (x.stageForProduct y n))
      ∧ (x.mul y).high n = (x.high (x.stageForProduct y n)).mul (y.high (x.stageForProduct y n)) := ⟨rfl, rfl⟩

end Meanings
