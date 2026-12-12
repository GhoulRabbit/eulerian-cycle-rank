import TrailRoots
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

abbrev Flags (V : Type*) := Finset V → V → Bool

def side (D : Flags V) (E : Edges V) (v : V) (c : Bool) : ℕ :=
  ∑ e ∈ E, if v ∈ e ∧ D e v = c then (1:ℕ) else 0

variable {D : Flags V} {c d : Bool} {w : V}

theorem sum_sides (D : Flags V) (E : Edges V) (v : V) :
    side D E v true + side D E v false = touch E v := by
  unfold side touch
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  cases h : D e v <;> by_cases u : v ∈ e <;> simp [u]

theorem side_le (D : Flags V) (g : E ⊆ F) (v : V) (c : Bool) :
    side D E v c ≤ side D F v c :=
  sum_le_sum_of_subset_of_nonneg g (fun _ _ _ => Nat.zero_le _)

def Sign (D : Flags V) (E : Edges V) (v : V) (c : Bool) :=
  side D E v c = side D E v (!c) + 1

theorem flip (s : Sign D E v c) (t : Sign D F v d) (g : E ⊆ F) (u : c ≠ d) :
    tickets (touch E v) < tickets (touch F v) := by
  have p := side_le D g v true
  have q := side_le D g v false
  rw [← sum_sides D E,← sum_sides D F]
  unfold tickets
  cases c <;> cases d <;> simp [Sign] at s t u <;> omega

/-- A change of the chosen canonical orientation costs a ticket,
including the case of two successive guesses at the same root. -/
theorem sign_revision (a : Witness A E x z) (b : Witness A F y w)
    (s : Sign D E x c) (t : Sign D F y d) (g : E ⊆ F) (u : c ≠ d) :
    bill A E < bill A F := by
  by_cases e : x = y
  · subst y
    exact bill_strict g x a.mem (flip s t g u)
  exact revision a b g e

end TrailRank

#print axioms TrailRank.sum_sides
#print axioms TrailRank.side_le
#print axioms TrailRank.flip
#print axioms TrailRank.sign_revision
