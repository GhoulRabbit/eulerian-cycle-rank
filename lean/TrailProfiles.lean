import TrailAdd
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

def initial (x : V) : V → ℕ := fun v => 2 - tag x v

def updateCost (d : V → ℕ) (x y : V) : V → ℕ :=
  fun v => d v + tag x v + tag y v

inductive Demand (A : Finset V) : V → (V → ℕ) → ℕ → Prop
  | start {x : V} (m : x ∈ A) : Demand A x (initial x) 0
  | change {x y : V} {d : V → ℕ} {n : ℕ} (e : Demand A x d n)
    (m : y ∈ A) (u : x ≠ y) : Demand A y (updateCost d x y) (n+1)

variable {d : V → ℕ} {n : ℕ}

theorem demand_mem (a : Demand A x d n) : x ∈ A := by
  cases a with
  | start m => exact m
  | change _ m _ => exact m

theorem demand_parity (a : Demand A x d n) (p : v ∈ A) :
    0 < d v ∧ d v % 2 = tag x v := by
  induction a with
  | start _ =>
    unfold initial tag
    split <;> decide
  | @change x y b n a m u ih =>
    unfold updateCost tag
    unfold tag at ih
    by_cases l : x = v
    · subst v; simp [Ne.symm u] at *;omega
    by_cases r : y = v
    · subst v;simp [u] at *;omega
    simp [l,r] at *
    exact ih

theorem demand_equality (a : Demand A x d n) (h : v ∈ A) :
    2 * tickets (d v) + 2 = d v + tag x v := by
  obtain ⟨p,e⟩ := demand_parity a h
  rw [ticket_formula p,e]

theorem profile_sum (a : Demand A x d n) :
    (∑ v ∈ A, tickets (d v)) = n := by
  induction a with
  | start _ =>
    apply sum_eq_zero
    intro v _
    unfold tickets initial tag
    split <;> decide
  | @change x y b n a m u ih =>
    have s : ∀ v ∈ A, tickets (updateCost b x y v) = tickets (b v) + tag y v := by
      intro v hv
      have f := demand_equality a hv
      have g := demand_equality (Demand.change a m u) hv
      unfold updateCost at *
      omega
    rw [sum_congr rfl s,sum_add_distrib,ih,tag_sum m]

end TrailRank

#print axioms TrailRank.demand_mem
#print axioms TrailRank.demand_parity
#print axioms TrailRank.demand_equality
#print axioms TrailRank.profile_sum
