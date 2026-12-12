import TrailLimit
open Finset
open scoped BigOperators
namespace TrailRank

variable {X Y : Type*} [Preorder X] [Preorder Y] {A B : Type*}
variable {α : X → A} {β : Y → B}

def Fixed (r : Reduction α β) (s : Run X) (n : ℕ) :=
  ∀ u, agree s u n →
    (r.forward s).last ≤ (r.forward u).last ∧
    r.reports u (β (r.forward s).last) (α s.last)

theorem fix_prefix (r : Reduction α β) (s : Run X) (m : ℕ) :
    ∃ n ≥ m, Fixed r s n := by
  obtain ⟨t,h⟩ := (r.forward s).stable
  obtain ⟨k,l⟩ := r.first s t
  obtain ⟨j,v⟩ := r.second _ _ _ (r.solves s)
  refine ⟨m+k+j,by omega,fun u e => ⟨?_,v u (fun i hi => e i (by omega))⟩⟩
  have f := l u (fun i hi => e i (by omega))
  rw [← h t le_rfl,f t le_rfl]
  exact stays_below _ t

structure Record (r : Reduction α β) (u : X) where
  run : Run X
  atEnd : run.last = u
  n : ℕ
  locked : Fixed r run n

noncomputable def record (r : Reduction α β) (s : Run X) (m : ℕ) :
    Record r s.last :=
  ⟨s,rfl,Classical.choose (fix_prefix r s m),(Classical.choose_spec (fix_prefix r s m)).2⟩

variable {r : Reduction α β} {u v w : X}

def Preserves (i : Record r u) (j : Record r v) := i.n ≤ j.n ∧ agree i.run j.run i.n

noncomputable def advance (i : Record r u) (h : u ≤ v) : Record r v :=
  record r (move i.run i.n v (i.atEnd.le.trans h)) i.n

theorem advance_keeps (i : Record r u) (h : u ≤ v) :
    Preserves i (advance i h) :=
  ⟨(Classical.choose_spec (fix_prefix r (move i.run i.n v (i.atEnd.le.trans h)) i.n)).1,
   kept i.run i.n v (i.atEnd.le.trans h)⟩

theorem keeps_trans {i : Record r u} {j : Record r v} {k : Record r w}
    (f : Preserves i j) (g : Preserves j k) : Preserves i k :=
  ⟨f.1.trans g.1,agree_chain f.2 g.2 f.1⟩

def target (i : Record r u) := (r.forward i.run).last

theorem ordered {i : Record r u} {j : Record r v} (h : Preserves i j) :
    target i ≤ target j := (i.locked j.run h.2).1

theorem separates {i : Record r u} {j : Record r v} (h : Preserves i j)
    (e : β (target i) = β (target j)) : α u = α v := by
  have f : r.reports j.run (β (target i)) (α i.run.last) := (i.locked j.run h.2).2
  rw [e] at f
  rw [← i.atEnd, ← j.atEnd]
  exact r.unique _ _ _ _ f (r.solves j.run)

end TrailRank

#print axioms TrailRank.fix_prefix
#print axioms TrailRank.advance_keeps
#print axioms TrailRank.keeps_trans
#print axioms TrailRank.ordered
#print axioms TrailRank.separates
