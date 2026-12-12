import TrailLock
import TrailDecode
open Finset
open scoped BigOperators
namespace TrailRank

variable {X Y : Type*} [Preorder X] [Preorder Y] {A B : Type*}
variable {α : X → A} {β : Y → B}

inductive History (root : X → Prop) (edge : X → X → Prop) : X → Type _
  | start (x : X) (h : root x) : History root edge x
  | next {x y : X} (u : History root edge x) (e : edge x y) : History root edge y

inductive Path (edge : X → X → Prop) (x : X) : X → Prop
  | here : Path edge x x
  | next {y z : X} (p : Path edge x y) (e : edge y z) : Path edge x z

structure Forest (X : Type*) [Preorder X] where
  root : X → Prop
  edge : X → X → Prop
  up : ∀ {x y}, edge x y → x ≤ y
  history : ∀ x, History root edge x
  unique : ∀ x (i j : History root edge x), i = j
  path : ∀ {x y}, x ≤ y → Path edge x y

variable (t : Forest X) (r : Reduction α β)

noncomputable def witness : {x : X} → History t.root t.edge x → Record r x
  | _, .start x _ => record r (still x) 0
  | _, .next h e => advance (witness h) (t.up e)

noncomputable def pick (x : X) : Record r x := witness t r (t.history x)

theorem edge_keeps {x y : X} (h : t.edge x y) :
    Preserves (pick t r x) (pick t r y) := by
  unfold pick
  rw [t.unique y (t.history y) (.next (t.history x) h), witness]
  exact advance_keeps _ _

theorem path_keeps {x y : X} (h : x ≤ y) :
    Preserves (pick t r x) (pick t r y) := by
  have a := t.path h
  clear h
  induction a with
  | here => exact ⟨le_rfl,fun _ _ => rfl⟩
  | next _ g ih => exact keeps_trans ih (edge_keeps t r g)

noncomputable def extract : ColourMap α β where
  node x := target (pick t r x)
  mono := fun _ _ h => ordered (path_keeps t r h)
  separate := fun _ _ h => separates (path_keeps t r h)

theorem criterion (t : Forest X) (α : X → A) (β : Y → B) :
    Nonempty (Reduction α β) ↔ Nonempty (ColourMap α β) :=
  ⟨fun ⟨a⟩ => ⟨extract t a⟩,fun ⟨b⟩ => ⟨decode b⟩⟩

end TrailRank

#print axioms TrailRank.edge_keeps
#print axioms TrailRank.path_keeps
#print axioms TrailRank.criterion
