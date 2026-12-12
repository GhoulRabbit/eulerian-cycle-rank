import TrailBudget
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

structure Witness (A : Finset V) (E : Edges V) (x z : V) : Prop where
  trail : Trail x z E
  mem : x ∈ A
  out : z ∉ A
  seen : A ⊆ ends E

variable {w : V}

theorem odd_start (a : Witness A E x z) : touch E x % 2 = 1 := by
  have u : z ≠ x := fun h => a.out (h.symm ▸ a.mem)
  simp [parity a.trail,tag,u]

theorem even_other (a : Witness A E x z) (h : y ∈ A) (e : x ≠ y) :
    touch E y % 2 = 0 := by
  have u : z ≠ y := fun f => a.out (f.symm ▸ h)
  simp [parity a.trail,tag,e,u]

theorem new_root (a : Witness A E x z) (b : Witness A F y w)
    (g : E ⊆ F) (u : x ≠ y) : tickets (touch E y) + 1 ≤ tickets (touch F y) :=
  extra_ticket (grows g _) (touch_pos (a.seen b.mem)) (even_other a b.mem u) (odd_start b)

theorem bill_strict (g : E ⊆ F) (v : V) (h : v ∈ A)
    (u : tickets (touch E v) < tickets (touch F v)) : bill A E < bill A F :=
  sum_lt_sum (fun i _ => mono_ticket (grows g i)) ⟨v,h,u⟩

theorem revision (a : Witness A E x z) (b : Witness A F y w)
    (g : E ⊆ F) (u : x ≠ y) : bill A E < bill A F :=
  bill_strict g y b.mem (new_root a b g u)

theorem degree_jump (a : Witness A E x z) (b : Witness A F y w)
    (g : E ⊆ F) (u : x ≠ y) (v : V) :
    touch E v + tag x v + tag y v ≤ touch F v := by
  have j := grows g v
  unfold tag
  by_cases e : x = v
  · subst v; simp [Ne.symm u]
    have a₁ := odd_start a
    have b₁ := even_other b a.mem (Ne.symm u)
    omega
  by_cases e' : y = v
  · subst v; simp [u]
    have a₁ := even_other a b.mem u
    have b₁ := odd_start b
    omega
  simp [e,e',j]

theorem first_degree (a : Witness A E x z) (h : v ∈ A) :
    2 - tag x v ≤ touch E v := by
  have p := touch_pos (a.seen h)
  unfold tag
  split
  · omega
  · rename_i u;have w := even_other a h u;omega

theorem full_bound (a : Witness A E x z) :
    bill A E + (ends E).card ≤ E.card + 1 := by
  have u : x ≠ z := fun h => a.out (h ▸ a.mem)
  rw [← bill_rank a.trail u]
  exact Nat.add_le_add_right (subbill a.seen) _

end TrailRank

#print axioms TrailRank.odd_start
#print axioms TrailRank.even_other
#print axioms TrailRank.new_root
#print axioms TrailRank.bill_strict
#print axioms TrailRank.revision
#print axioms TrailRank.degree_jump
#print axioms TrailRank.first_degree
#print axioms TrailRank.full_bound
