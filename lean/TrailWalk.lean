import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Chain
import Mathlib.Data.List.TakeDrop
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]

abbrev Edges (V : Type*) := Finset (Finset V)

def tag (x v : V) := if x = v then 1 else 0

def touch (E : Edges V) (v : V) : ℕ := ∑ e ∈ E, if v ∈ e then (1:ℕ) else 0

def ends (E : Edges V) : Finset V := E.biUnion id

inductive Trail : V → V → Edges V → Prop
  | single (x : V) : Trail x x ∅
  | step {x y z : V} {E : Edges V} (hne : x ≠ y) (hf : ({x,y}:Finset V) ∉ E)
      (h : Trail y z E) : Trail x z (insert {x,y} E)

variable {E F : Edges V} {x y z v : V}

theorem add_edge (h : x ≠ y) (f : ({x,y}:Finset V) ∉ E) (v : V) :
    touch (insert {x,y} E) v = touch E v + tag x v + tag y v := by
  unfold touch tag
  rw [sum_insert f]
  simp only [mem_insert,mem_singleton]
  by_cases xv : x = v
  · subst v; simp [h.symm]; omega
  by_cases yv : y = v
  · subst v; simp [xv]; omega
  simp [xv,yv,Ne.symm xv,Ne.symm yv]

theorem grows (a : E ⊆ F) (v : V) : touch E v ≤ touch F v :=
  sum_le_sum_of_subset_of_nonneg a (fun _ _ _ => Nat.zero_le _)

theorem touch_zero (h : v ∉ ends E) : touch E v = 0 := by
  apply sum_eq_zero
  intro e he
  exact if_neg fun hv => h (mem_biUnion.2 ⟨e,he,hv⟩)

theorem touch_pos (h : v ∈ ends E) : 0 < touch E v := by
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp h
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨e,he,by simp [show v ∈ e from hv]⟩

theorem parity (a : Trail x z E) (v : V) :
    touch E v % 2 = (tag x v + tag z v) % 2 := by
  induction a with
  | single x => simp [touch,tag]; split <;> decide
  | @step x y z E h f _ ih =>
    rw [add_edge h f]
    unfold tag at *
    split_ifs at * <;> omega

theorem ends_step (x y : V) (E : Edges V) :
    ends (insert {x,y} E) = insert x (insert y (ends E)) := by
  ext
  simp [ends,or_assoc]

theorem start_end (a : Trail x z E) (u : x ≠ z) :
    x ∈ ends E ∧ z ∈ ends E := by
  have b : ∀ v, touch E v % 2 = 1 → v ∈ ends E := by
    intro v e
    by_contra hn
    rw [touch_zero hn] at e
    contradiction
  exact ⟨b x (by simp [parity a,tag,u.symm]),b z (by simp [parity a,tag,u])⟩

end TrailRank

#print axioms TrailRank.add_edge
#print axioms TrailRank.grows
#print axioms TrailRank.touch_zero
#print axioms TrailRank.touch_pos
#print axioms TrailRank.parity
#print axioms TrailRank.ends_step
#print axioms TrailRank.start_end
