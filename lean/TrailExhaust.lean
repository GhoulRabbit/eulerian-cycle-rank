import TrailBudget
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

/-- The graph is an arbitrary set of undirected edge codes. Local
finiteness is presented by finite sets of exactly the incident edges. -/
structure Local (V : Type*) [DecidableEq V] where
  edge : Finset V → Prop
  star : V → Edges V
  spec : ∀ v e, e ∈ star v ↔ edge e ∧ v ∈ e

def Inside (G : Local V) (E : Edges V) := ∀ e ∈ E, G.edge e

def countAt (G : Local V) (v : V) := (G.star v).card

def OpenPart (G : Local V) (E : Edges V) :=
  Inside G E ∧ ∃ x z, Trail x z E ∧ x ≠ z

def Cofinal (G : Local V) := ∀ E, Inside G E → ∃ F, OpenPart G F ∧ E ⊆ F

variable {G : Local V}

theorem touch_filter (E : Edges V) (v : V) :
    touch E v = (E.filter fun e => v ∈ e).card := by
  unfold touch
  rw [← Finset.sum_filter]
  simp

theorem substar (a : Inside G E) (v : V) :
    E.filter (fun e => v ∈ e) ⊆ G.star v := by
  intro e h
  obtain ⟨u,b⟩ := mem_filter.1 h
  exact (G.spec v e).mpr ⟨a _ u,b⟩

theorem touch_bound (a : Inside G E) (v : V) : touch E v ≤ countAt G v := by
  rw [touch_filter]
  exact card_le_card (substar a v)

theorem touch_full (a : Inside G E) (h : G.star v ⊆ E) : touch E v = countAt G v := by
  rw [touch_filter]
  have b : G.star v ⊆ E.filter (fun e => v ∈ e) :=
    fun e l => mem_filter.mpr ⟨h l,((G.spec _ _).mp l).2⟩
  rw [Subset.antisymm (substar a v) b]; rfl

theorem sees_all (g : Cofinal G) (A : Finset V) :
    ∃ F, OpenPart G F ∧ ∀ v ∈ A, G.star v ⊆ F := by
  let B := A.biUnion G.star
  have h : Inside G B := by
    intro e l
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp l
    exact ((G.spec _ _).mp hv).1
  obtain ⟨F,w,s⟩ := g B h
  exact ⟨F,w,fun v hv e he => s (mem_biUnion.mpr ⟨v,hv,he⟩)⟩

end TrailRank

#print axioms TrailRank.touch_filter
#print axioms TrailRank.substar
#print axioms TrailRank.touch_bound
#print axioms TrailRank.touch_full
#print axioms TrailRank.sees_all
