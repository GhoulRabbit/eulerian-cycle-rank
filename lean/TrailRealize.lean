import TrailProfiles
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

structure Fits (A : Finset V) (E : Edges V) (x z : V) (d : V → ℕ) (n : ℕ) : Prop where
  witness : Witness A E x z
  counts : ∀ v ∈ A, touch E v = d v
  rank : bill (ends E) E = n

variable {d : V → ℕ} {n : ℕ}

theorem fits_step (f : Fits A E x z d n) (m : y ∈ A) (u : x ≠ y)
    {w : V} (p : w ∉ ends E) : Fits A (link E x y w) y z (updateCost d x y) (n+1) where
  witness := reroot f.witness m p u
  counts v h := by
    rw [reroot_count f.witness m p u h,f.counts _ h]; rfl
  rank := by rw [link_step f.witness m p u,f.rank]

/-- A path through the given candidates and a supply of fresh vertices
suffice to realize the whole list of revisions, with the exact rank. -/
theorem realize (fresh : ∀ s : Finset V, ∃ w, w ∉ s)
    (init : ∀ a ∈ A, ∃ G, Fits A G a z (initial a) 0)
    (p : Demand A x d n) : ∃ G, Fits A G x z d n := by
  induction p with
  | start m => exact init _ m
  | @change x y _ _ _ m u ih =>
    obtain ⟨G,f⟩ := ih
    obtain ⟨w,h⟩ := fresh (ends G)
    exact ⟨_,fits_step f m u h⟩

inductive Observed (A : Finset V) :
    Edges V → V → V → (V → ℕ) → ℕ → Prop
  | start {x z E} (a : Witness A E x z) : Observed A E x z (initial x) 0
  | change {x y z w E F d n} (p : Observed A E x z d n)
    (g : E ⊆ F) (u : x ≠ y) (a : Witness A F y w) :
    Observed A F y w (updateCost d x y) (n+1)

theorem observed_bound (p : Observed A E x z d n) :
    Witness A E x z ∧ Demand A x d n ∧ ∀ v ∈ A, d v ≤ touch E v := by
  induction p with
  | start a => exact ⟨a,.start a.mem,fun _ h => first_degree a h⟩
  | @change x y z w E F d n _ g u a ih =>
    refine ⟨a,.change ih.2.1 a.mem u,fun v hv => ?_⟩
    have e := degree_jump ih.1 a g u v
    unfold updateCost
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (ih.2.2 v hv) _) _) e

theorem observed_cost (p : Observed A E x z d n) :
    n ≤ bill A E ∧ n + (ends E).card ≤ E.card + 1 := by
  obtain ⟨a,b,c⟩ := observed_bound p
  have h : n ≤ bill A E := by
    rw [← profile_sum b]
    exact sum_le_sum fun v hv => mono_ticket (c v hv)
  exact ⟨h,(Nat.add_le_add_right h _).trans (full_bound a)⟩

end TrailRank

#print axioms TrailRank.fits_step
#print axioms TrailRank.realize
#print axioms TrailRank.observed_bound
#print axioms TrailRank.observed_cost
