import TrailLayers
open Finset
open scoped BigOperators
namespace TrailRank

variable {m k n l : ℕ}

def follow (f : ℕ → ℕ) (u : ∀ i, f i < m) (k : ℕ) (i : ℕ) : Layer m k :=
  ⟨min i k, f (min i k),min_le_right _ _,u _⟩

theorem ordered_path (f : ℕ → ℕ) (u : ∀ i, f i < m) (k : ℕ) :
    Monotone (follow f u k) := by
  intro i j h
  rcases (min_le_min_right k h).lt_or_eq with a|a
  · exact Or.inl a
  · right
    unfold follow
    simp [a]

theorem follow_value (f : ℕ → ℕ) (u : ∀ i, f i < m) (h : n ≤ k) :
    (colour m k ∘ follow f u k) n = f n := by
  simp [follow,colour,min_eq_left h]

theorem depth_bound (f : ℕ → ℕ) (u : ∀ i, f i < m)
    (a : ColourMap (colour m k ∘ follow f u k) (colour n l))
    (e : ∀ i, f i ≠ f (i+1)) :
    ∀ i ≤ k, i ≤ (a.node i).time := by
  intro i
  induction i with
  | zero => exact fun _ => Nat.zero_le _
  | succ i ih =>
    intro h
    have b : i ≤ k := le_trans (Nat.le_succ _) h
    have p : colour n l (a.node i) ≠ colour n l (a.node (i+1)) := by
      intro r
      have g := a.separate i (i+1) (Nat.le_succ _) r
      rw [follow_value _ _ b,follow_value _ _ h] at g
      exact e i g
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih b) (time_strict (a.mono (Nat.le_succ _)) p))

theorem width_bound (f : ℕ → ℕ) (u : ∀ i, f i < m)
    (a : ColourMap (colour m k ∘ follow f u k) (colour n l))
    (e : ∀ i < m, f i = i) : min m (k+1) ≤ n := by
  let I := range (min m (k+1))
  let g := fun i => colour n l (a.node i)
  have sep : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → g i = g j → i = j := by
    intro i hi j hj v s
    obtain ⟨r,t⟩ := lt_min_iff.mp (mem_range.mp hi)
    obtain ⟨q,w⟩ := lt_min_iff.mp (mem_range.mp hj)
    have b := a.separate i j v s
    rw [follow_value _ _ (Nat.le_of_lt_succ t),follow_value _ _ (Nat.le_of_lt_succ w),
      e i r,e j q] at b
    exact b
  have inj : Set.InjOn g I := by
    intro i hi j hj s
    rcases le_total i j with v|v
    · exact sep i hi j hj v s
    · exact (sep j hj i hi v s.symm).symm
  have r : I.image g ⊆ range n := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.1 hv
    exact mem_range.2 (a.node i).byMark
  have s := card_le_card r
  rw [card_image_of_injOn inj,card_range] at s
  simpa [I] using s

end TrailRank

#print axioms TrailRank.ordered_path
#print axioms TrailRank.follow_value
#print axioms TrailRank.depth_bound
#print axioms TrailRank.width_bound
