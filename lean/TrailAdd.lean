import TrailLink
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

variable {u : V}

theorem link_size (p : u ∉ ends E) (q : x ≠ y) :
    (link E x y u).card = E.card + 2 := by
  rw [link,card_insert_of_not_mem (fresh_link p q),card_insert_of_not_mem (fresh_edge p x)]

theorem link_support (h : x ∈ ends E) (l : y ∈ ends E) (u : V) :
    ends (link E x y u) = insert u (ends E) := by
  ext v
  simp only [link,ends_step,mem_insert]
  by_cases a : v = x
  · subst v;simp [h]
  by_cases b : v = y
  · subst v;simp [l]
  simp [a,b]

theorem link_step (a : Witness A E x z) (hy : y ∈ A) (p : u ∉ ends E)
    (q : x ≠ y) :
    bill (ends (link E x y u)) (link E x y u) = bill (ends E) E + 1 := by
  have b := reroot a hy p q
  have d := bill_rank a.trail (show x ≠ z from fun h => b.out (h ▸ a.mem))
  have t := bill_rank b.trail (show y ≠ z from fun h => a.out (h ▸ hy))
  have v : (ends (link E x y u)).card = (ends E).card + 1 := by
    rw [link_support (a.seen a.mem) (a.seen hy),card_insert_of_not_mem p]
  rw [v,link_size p q] at t
  omega

theorem reroot_bills (a : Witness A E x z) (hy : y ∈ A) (p : u ∉ ends E)
    (q : x ≠ y) :
    bill A (link E x y u) = bill A E + 1 := by
  have eq : ∀ v ∈ A, tickets (touch (link E x y u) v) =
      tickets (touch E v) + tag y v := by
    intro v h
    rw [reroot_count a hy p q h]
    have pos := touch_pos (a.seen h)
    unfold tickets tag
    by_cases l : x = v
    · subst v
      have t := odd_start a
      simp [Ne.symm q]
      omega
    by_cases r : y = v
    · subst v
      have t := even_other a h q
      simp [q]
      omega
    simp [l,r]
  unfold bill
  rw [sum_congr rfl eq,sum_add_distrib,tag_sum hy]

end TrailRank

#print axioms TrailRank.link_size
#print axioms TrailRank.link_support
#print axioms TrailRank.link_step
#print axioms TrailRank.reroot_bills
