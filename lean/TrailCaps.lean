import TrailProfiles
import Mathlib.Data.Fintype.Basic
open Finset
open scoped BigOperators
namespace TrailRank

abbrev Three := Fin 3

def cost3 (a b c d : Three) :=
  updateCost (updateCost (updateCost (initial a) a b) b c) c d

def ok3 (A B C : ℕ) (a b c d : Three) : Bool :=
  decide (a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ cost3 a b c d 0 ≤ A ∧
    cost3 a b c d 1 ≤ B ∧ cost3 a b c d 2 ≤ C)

def fits4 (A B C : ℕ) (a b c d e : Three) : Bool :=
  (ok3 A B C a b c d) && decide (d ≠ e ∧
    updateCost (cost3 a b c d) d e 0 ≤ A ∧ updateCost (cost3 a b c d) d e 1 ≤ B ∧
    updateCost (cost3 a b c d) d e 2 ≤ C)

theorem shape245 : ∀ a b c d : Three, ok3 2 4 5 a b c d → b = d := by decide
theorem shape344 : ∀ a b c d : Three, ok3 3 4 4 a b c d → a = c ∨ a = d := by decide
theorem long245 : ∀ a b c d e : Three, fits4 2 4 5 a b c d e = false := by decide
theorem long344 : ∀ a b c d e : Three, fits4 3 4 4 a b c d e = false := by decide

theorem allowed245 : ok3 2 4 5 0 2 1 2 := by decide
theorem allowed344 : ok3 3 4 4 0 1 2 0 := by decide

theorem obstruction245 (a b c d : Three) (h : ok3 3 4 4 a b c d)
    (j : a = c → (0:Three) = 1) (k : a = d → (0:Three) = 2) : False := by
  rcases shape344 _ _ _ _ h with v|v
  · exact (by decide : (0:Three) ≠ 1) (j v)
  · exact (by decide : (0:Three) ≠ 2) (k v)

theorem obstruction344 (a b c d : Three) (h : ok3 2 4 5 a b c d)
    (j : b = d → (1:Three) = 0) : False :=
  (by decide : (1:Three) ≠ 0) (j (shape245 _ _ _ _ h))

end TrailRank

#print axioms TrailRank.shape245
#print axioms TrailRank.shape344
#print axioms TrailRank.long245
#print axioms TrailRank.long344
#print axioms TrailRank.allowed245
#print axioms TrailRank.allowed344
#print axioms TrailRank.obstruction245
#print axioms TrailRank.obstruction344
