import TrailTracks
import TrailChain
open Finset
open scoped BigOperators
namespace TrailRank

variable {m k n l : ℕ}

theorem revision_bound (r : Reduction (colour m k) (colour n l)) (h : 2 ≤ m) :
    k ≤ l := by
  let f := fun i : ℕ => i % 2
  have u : ∀ i, f i < m := fun i => (Nat.mod_lt i (by decide : 0 < 2)).trans_le h
  let a := traceMap r _ (ordered_path f u k)
  have d : ∀ i, f i ≠ f (i+1) := by intro i; unfold f;omega
  exact (depth_bound f u a d k le_rfl).trans (a.node k).byTime

theorem palette_bound (r : Reduction (colour m k) (colour n l)) (h : 0 < m) :
    min m (k+1) ≤ n := by
  let f := fun i : ℕ => i % m
  have u : ∀ i, f i < m := fun i => Nat.mod_lt i h
  let a := traceMap r _ (ordered_path f u k)
  exact width_bound f u a (fun _ g => Nat.mod_eq_of_lt g)

/-- Exact order for change-bounded discrete limits in the finite-prefix
model of a single oracle call. Both obstructions are attained. -/
theorem hierarchy (h : 2 ≤ m) :
    Nonempty (Reduction (colour m k) (colour n l)) ↔
      k ≤ l ∧ min m (k+1) ≤ min n (l+1) := by
  constructor
  · rintro ⟨r⟩
    have g := revision_bound r h
    exact ⟨g,le_min (palette_bound r (by omega))
      ((min_le_right m _).trans (Nat.succ_le_succ g))⟩
  · rintro ⟨g,u⟩
    exact layers_upper (u.trans (min_le_left n _)) g

end TrailRank

#print axioms TrailRank.revision_bound
#print axioms TrailRank.palette_bound
#print axioms TrailRank.hierarchy
