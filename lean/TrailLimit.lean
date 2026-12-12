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

/-- Semantic inputs to a limit problem. Only the stream is observed.
The endpoint field is unique and does not form part of the observation. -/
structure Run (X : Type*) [Preorder X] where
  item : ℕ → X
  last : X
  inc : Monotone item
  stable : ∃ n, ∀ m ≥ n, item m = last

variable {X Y : Type*} [Preorder X] [Preorder Y]

def agree (x y : Run X) (n : ℕ) := ∀ i ≤ n, x.item i = y.item i

def still (x : X) : Run X where
  item _ := x
  last := x
  inc := monotone_const
  stable := ⟨0,fun _ _ => rfl⟩

theorem stays_below (x : Run X) (i : ℕ) : x.item i ≤ x.last := by
  obtain ⟨N,v⟩ := x.stable
  exact (x.inc (le_max_left i N)).trans (v _ (le_max_right i N)).le

def move (x : Run X) (n : ℕ) (u : X) (h : x.last ≤ u) : Run X where
  item i := if i ≤ n then x.item i else u
  last := u
  stable := ⟨n+1,fun i hi => if_neg (by omega)⟩
  inc := by
    intro i j e
    dsimp only
    split_ifs <;> first | exact x.inc e | exact (stays_below x i).trans h | exact le_rfl | omega

theorem kept (x : Run X) (n : ℕ) (u : X) (h : x.last ≤ u) : agree x (move x n u h) n :=
  fun _ hi => (if_pos hi).symm

theorem agree_chain {x y z : Run X} {n m : ℕ} (h : agree x y n) (g : agree y z m)
    (q : n ≤ m) : agree x z n := fun i hi => (h i hi).trans (g i (hi.trans q))

variable {A B : Type*}

/-- The backward procedure may be partial on wrong advice.
Each completed call is visible on a finite input prefix. -/
structure Reduction (α : X → A) (β : Y → B) where
  forward : Run X → Run Y
  reports : Run X → B → A → Prop
  first : ∀ x n, ∃ r, ∀ y, agree x y r → agree (forward x) (forward y) n
  second : ∀ x b a, reports x b a → ∃ r, ∀ y, agree x y r → reports y b a
  unique : ∀ x b a c, reports x b a → reports x b c → a = c
  solves : ∀ x, reports x (β (forward x).last) (α x.last)

end TrailRank

#print axioms TrailRank.stays_below
#print axioms TrailRank.kept
#print axioms TrailRank.agree_chain
