import TrailExhaust
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

def BoundedTrails (G : Local V) (k : ℕ) :=
  ∀ E, OpenPart G E → E.card + 1 ≤ k + (ends E).card

def BoundedVisits (G : Local V) (k : ℕ) :=
  ∀ A : Finset V, (∑ v ∈ A, tickets (countAt G v)) ≤ k

theorem bill_union (A : Finset V) (E : Edges V) : bill A E ≤ bill (ends E) E := by
  have j : bill (ends E) E = bill (ends E ∪ A) E := by
    apply sum_subset subset_union_left
    intro v _ e
    simp [touch_zero e,tickets]
  rw [j]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => Nat.zero_le _)

/-- No finiteness bound on G or its cycle rank is needed for the
comparison of upper bounds, only cofinal open finite trails. -/
theorem equality_of_bounds {G : Local V} (g : Cofinal G) (k : ℕ) :
    BoundedTrails G k ↔ BoundedVisits G k := by
  constructor
  · intro h A
    obtain ⟨F,j,c⟩ := sees_all g A
    have t := h F j
    obtain ⟨x,z,b,u⟩ := j.2
    have l : (∑ v ∈ A, tickets (countAt G v)) = bill A F :=
      sum_congr rfl fun v hv => congrArg tickets (touch_full j.1 (c v hv)).symm
    rw [l]
    have d := bill_rank b u
    exact (bill_union A F).trans (by omega)
  · intro h E p
    have a : bill (ends E) E ≤ k :=
      (sum_le_sum (s:=ends E) fun v _ => mono_ticket (touch_bound p.1 v)).trans (h _)
    obtain ⟨x,z,b,u⟩ := p.2
    rw [← bill_rank b u]
    exact Nat.add_le_add_right a _

end TrailRank

#print axioms TrailRank.bill_union
#print axioms TrailRank.equality_of_bounds
