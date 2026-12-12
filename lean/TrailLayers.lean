import TrailForest
open Finset
open scoped BigOperators
namespace TrailRank


structure Layer (m k : ℕ) where
  time : ℕ
  mark : ℕ
  byTime : time ≤ k
  byMark : mark < m

variable {m k n l : ℕ}

instance : Preorder (Layer m k) where
  le a b := a.time < b.time ∨ a = b
  le_refl := fun _ => Or.inr rfl
  le_trans := by
    intro a b c w v
    rcases w with e | rfl
    · rcases v with f|rfl
      · exact Or.inl (e.trans f)
      · exact Or.inl e
    · exact v

def colour (m k : ℕ) (a : Layer m k) := a.mark

theorem time_strict {x y : Layer m k} (e : x ≤ y)
    (h : colour m k x ≠ colour m k y) : x.time < y.time := by
  rcases e with l|rfl
  · exact l
  · exact (h rfl).elim

def palette (h : m ≤ n) (g : k ≤ l) : ColourMap (colour m k) (colour n l) where
  node x := ⟨x.time,x.mark,x.byTime.trans g,x.byMark.trans_le h⟩
  mono := by
    intro a b u
    rcases u with o|rfl
    · exact Or.inl o
    · exact le_rfl
  separate := fun _ _ _ z => z

def by_time (h : k+1 ≤ n) (g : k ≤ l) : ColourMap (colour m k) (colour n l) where
  node x := ⟨x.time,x.time,x.byTime.trans g,(Nat.lt_succ_of_le x.byTime).trans_le h⟩
  mono := by
    intro a b u
    rcases u with o|rfl
    · exact Or.inl o
    · exact le_rfl
  separate := by
    intro a b u p
    change a.time = b.time at p
    rcases u with o|rfl
    · exact (o.ne p).elim
    · rfl

theorem layers_upper (h : min m (k+1) ≤ n) (g : k ≤ l) :
    Nonempty (Reduction (colour m k) (colour n l)) := by
  rcases min_le_iff.mp h with c|c
  · exact ⟨decode (palette c g)⟩
  · exact ⟨decode (by_time c g)⟩

end TrailRank

#print axioms TrailRank.time_strict
#print axioms TrailRank.layers_upper
