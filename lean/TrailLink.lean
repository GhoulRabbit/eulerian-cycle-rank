import TrailRoots
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

def link (E : Edges V) (x y u : V) := insert {y,u} (insert {u,x} E)

theorem fresh_edge {u : V} (p : u ∉ ends E) (x : V) :
    ({u,x}:Finset V) ∉ E := fun h => p (mem_biUnion.2 ⟨_,h,by simp⟩)

theorem unequal {u : V} (p : u ∉ ends E) (h : x ∈ ends E) : u ≠ x :=
  fun e => p (e.symm ▸ h)

theorem fresh_link {u : V} (p : u ∉ ends E) (q : x ≠ y) :
    ({y,u}:Finset V) ∉ insert {u,x} E := by
  rw [mem_insert]
  rintro (e|e)
  · have k : x ∈ ({y,u}:Finset V) := by rw [e];simp
    have h : x = u := mem_singleton.mp ((mem_insert.mp k).resolve_left q)
    have k' : y ∈ ({u,x}:Finset V) := by rw [← e];simp
    simp [← h,Ne.symm q] at k'
  · exact p (mem_biUnion.2 ⟨_,e,by simp⟩)

variable {u : V}

theorem old_ends (E : Edges V) (x y u : V) : ends E ⊆ ends (link E x y u) := by
  simp only [link,ends_step]
  exact fun v hv => by simp [hv]

theorem reroot (a : Witness A E x z) (hy : y ∈ A) (p : u ∉ ends E)
    (q : x ≠ y) : Witness A (link E x y u) y z where
  trail := Trail.step (Ne.symm (unequal p (a.seen hy))) (fresh_link p q)
    (Trail.step (unequal p (a.seen a.mem)) (fresh_edge p x) a.trail)
  mem := hy
  out := a.out
  seen := a.seen.trans (old_ends _ _ _ _)

theorem reroot_count (a : Witness A E x z) (hy : y ∈ A) (p : u ∉ ends E)
    (q : x ≠ y) (hv : v ∈ A) :
    touch (link E x y u) v = touch E v + tag x v + tag y v := by
  have n := unequal p (a.seen hv)
  have t : tag u v = 0 := if_neg n
  rw [link,add_edge (Ne.symm (unequal p (a.seen hy))) (fresh_link p q),
    add_edge (unequal p (a.seen a.mem)) (fresh_edge p x), t]
  omega

end TrailRank

#print axioms TrailRank.fresh_edge
#print axioms TrailRank.unequal
#print axioms TrailRank.fresh_link
#print axioms TrailRank.old_ends
#print axioms TrailRank.reroot
#print axioms TrailRank.reroot_count
