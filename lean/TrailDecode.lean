import TrailLimit
open Finset
open scoped BigOperators
namespace TrailRank

variable {X Y : Type*} [Preorder X] [Preorder Y] {A B : Type*}
variable {α : X → A} {β : Y → B}

structure ColourMap (α : X → A) (β : Y → B) where
  node : X → Y
  mono : Monotone node
  separate : ∀ x y, x ≤ y → β (node x) = β (node y) → α x = α y

variable (m : ColourMap α β)

def image_run (s : Run X) : Run Y where
  item n := m.node (s.item n)
  last := m.node s.last
  inc := m.mono.comp s.inc
  stable := by
    obtain ⟨k,h⟩ := s.stable
    exact ⟨k, fun n t => congrArg m.node (h n t)⟩

def read_colour (s : Run X) (b : B) (a : A) :=
  ∃ n, β (m.node (s.item n)) = b ∧ α (s.item n) = a

theorem colour_unique (s : Run X) (b : B) (a c : A) (i : read_colour m s b a)
    (j : read_colour m s b c) : a = c := by
  obtain ⟨i,l,rfl⟩ := i
  obtain ⟨j,r,rfl⟩ := j
  rcases le_total i j with v|v
  · exact m.separate _ _ (s.inc v) (l.trans r.symm)
  · exact (m.separate _ _ (s.inc v) (r.trans l.symm)).symm

/-- Observe the first occurrence of the reported target colour.
Along the same history all such occurrences agree on the source label. -/
def decode : Reduction α β where
  forward := image_run m
  reports := read_colour m
  first _ n := ⟨n,fun _ h i e => congrArg m.node (h i e)⟩
  second _ _ _ h := by
    obtain ⟨n,l,r⟩ := h
    refine ⟨n,fun y p => ⟨n,?_⟩⟩
    rw [← p n le_rfl];exact ⟨l,r⟩
  unique := colour_unique m
  solves s := by
    obtain ⟨n,h⟩ := s.stable
    refine ⟨n,?_⟩
    rw [h n le_rfl]; exact ⟨rfl,rfl⟩

end TrailRank

#print axioms TrailRank.colour_unique
