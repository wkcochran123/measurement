/-
The readings, as Mathlib reads them.

Meanings says a kind, up to its reader, corresponds to the naturals, the integers or the ratios: a way there and a way back,
and the operations carried across.  Mathlib has a name for exactly that, `≃+*`: an equivalence that carries sums and
products.  Here each correspondence is handed to Mathlib under that name.  Nothing is proved about the device here that
Episode 13 had not already proved; Mathlib only checks the name fits.
-/
import Mathlib.Algebra.Ring.Equiv
import Meanings

namespace Calibrate
open Meanings

universe u

section counted
variable {α : Type u} [Add α] [Mul α] [Sub α] [LT α] [looks_like_ℕ_to_lean α]

--| Counted as the naturals, read as Mathlib's: the reading up to the count is the naturals, as a ring.
def countedRingEquiv : looks_like_ℕ_to_lean.ReadAsNat α ≃+* ℕ where
  toFun     := looks_like_ℕ_to_lean.correspondence.there
  invFun    := looks_like_ℕ_to_lean.correspondence.back
  left_inv  := looks_like_ℕ_to_lean.correspondence.there_then_back
  right_inv := looks_like_ℕ_to_lean.correspondence.back_then_there
  map_mul'  := looks_like_ℕ_to_lean.there_multiplies
  map_add'  := looks_like_ℕ_to_lean.there_adds

--| And the order goes across: less is less.
theorem counted_less (x y : looks_like_ℕ_to_lean.ReadAsNat α) : x < y ↔ countedRingEquiv x < countedRingEquiv y :=
  looks_like_ℕ_to_lean.there_less x y
end counted

section balanced
variable {α : Type u} [Add α] [Neg α] [Sub α] [Mul α] [looks_like_ℤ_to_lean α]

--| Balanced as the integers, read as Mathlib's.
def balancedRingEquiv : looks_like_ℤ_to_lean.ReadAsInt α ≃+* ℤ where
  toFun     := looks_like_ℤ_to_lean.correspondence.there
  invFun    := looks_like_ℤ_to_lean.correspondence.back
  left_inv  := looks_like_ℤ_to_lean.correspondence.there_then_back
  right_inv := looks_like_ℤ_to_lean.correspondence.back_then_there
  map_mul'  := looks_like_ℤ_to_lean.there_multiplies
  map_add'  := looks_like_ℤ_to_lean.there_adds

--| Ratioed as the rationals, read as Mathlib's.  This one bills choice: Lean's rationals bring it.
def ratioedRingEquiv : looks_like_ℤ_to_lean.ReadAsRat α ≃+* Rat where
  toFun     := looks_like_ℤ_to_lean.ratioCorrespondence.there
  invFun    := looks_like_ℤ_to_lean.ratioCorrespondence.back
  left_inv  := looks_like_ℤ_to_lean.ratioCorrespondence.there_then_back
  right_inv := looks_like_ℤ_to_lean.ratioCorrespondence.back_then_there
  map_mul'  := looks_like_ℤ_to_lean.there_multiplies_ratios
  map_add'  := looks_like_ℤ_to_lean.there_adds_ratios
end balanced

end Calibrate
