import TrailLock
import TrailDecode
open Finset
open scoped BigOperators
namespace TrailRank

variable {X Y : Type*} [Preorder X] [Preorder Y] {A B : Type*}
variable {α : X → A} {β : Y → B}

variable (r : Reduction α β) (c : ℕ → X) (h : Monotone c)

noncomputable def forceAlong : (n : ℕ) → Record r (c n)
  | 0 => record r (still (c 0)) 0
  | n+1 => advance (forceAlong n) (h (Nat.le_succ n))

theorem visit_keeps (i j : ℕ) (e : i ≤ j) :
    Preserves (forceAlong r c h i) (forceAlong r c h j) := by
  induction j, e using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ j _ ih =>
    rw [forceAlong]
    exact keeps_trans ih (advance_keeps _ _)

noncomputable def traceMap : ColourMap (α ∘ c) β where
  node n := target (forceAlong r c h n)
  mono := fun _ _ e => ordered (visit_keeps r c h _ _ e)
  separate := fun _ _ e => separates (visit_keeps r c h _ _ e)

end TrailRank

#print axioms TrailRank.visit_keeps
