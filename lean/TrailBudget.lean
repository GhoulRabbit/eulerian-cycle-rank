import TrailWalk
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

def tickets (d : ℕ) := (d-1)/2

def bill (A : Finset V) (E : Edges V) := ∑ v ∈ A, tickets (touch E v)

theorem mono_ticket {a b : ℕ} (h : a ≤ b) : tickets a ≤ tickets b := by
  unfold tickets
  omega

theorem extra_ticket {a b : ℕ} (h : a ≤ b) (p : 0 < a)
    (ev : a%2 = 0) (od : b%2 = 1) : tickets a + 1 ≤ tickets b := by
  unfold tickets
  omega

theorem bills_mono (h : E ⊆ F) (A : Finset V) : bill A E ≤ bill A F :=
  sum_le_sum fun v _ => mono_ticket (grows h v)

theorem subbill (g : A ⊆ ends E) : bill A E ≤ bill (ends E) E :=
  sum_le_sum_of_subset_of_nonneg g (fun _ _ _ => Nat.zero_le _)

theorem tag_sum (h : x ∈ A) : (∑ v ∈ A, tag x v) = 1 := by
  unfold tag
  rw [Finset.sum_eq_single_of_mem x h]
  · simp
  · intro y _ hy;simp [Ne.symm hy]

theorem degree_sum (a : Trail x z E) (h : ends E ⊆ A) :
    (∑ v ∈ A, touch E v) = 2 * E.card := by
  induction a with
  | single x => simp [touch]
  | @step x y z E xy f _ ih =>
    rw [ends_step, insert_subset_iff,insert_subset_iff] at h
    simp_rw [add_edge xy f]
    rw [sum_add_distrib,sum_add_distrib,tag_sum h.1,tag_sum h.2.1,ih h.2.2,card_insert_of_not_mem f]
    omega

theorem ticket_formula {d : ℕ} (h : 0 < d) : 2 * tickets d + 2 = d + d%2 := by
  unfold tickets
  omega

theorem cost_at (a : Trail x z E) (u : x ≠ z) (hv : v ∈ ends E) :
    2 * tickets (touch E v) + 2 = touch E v + tag x v + tag z v := by
  rw [ticket_formula (touch_pos hv), parity a]
  unfold tag
  by_cases l : x = v
  · subst v; simp [u.symm]
  by_cases r : z = v
  · subst v; simp [l]
  simp [l,r]

/-- In an open finite trail the ticket count is edge count plus one
minus the number of visited vertices. -/
theorem bill_rank (a : Trail x z E) (u : x ≠ z) :
    bill (ends E) E + (ends E).card = E.card + 1 := by
  obtain ⟨l,r⟩ := start_end a u
  have c := Finset.sum_congr (s₁:=ends E) rfl (fun _ h => cost_at a u h)
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,sum_add_distrib,tag_sum l,
      tag_sum r,degree_sum a (Finset.Subset.refl _),sum_const,nsmul_eq_mul,Nat.cast_id] at c
  unfold bill
  omega

end TrailRank

#print axioms TrailRank.mono_ticket
#print axioms TrailRank.extra_ticket
#print axioms TrailRank.bills_mono
#print axioms TrailRank.subbill
#print axioms TrailRank.tag_sum
#print axioms TrailRank.degree_sum
#print axioms TrailRank.ticket_formula
#print axioms TrailRank.cost_at
#print axioms TrailRank.bill_rank
