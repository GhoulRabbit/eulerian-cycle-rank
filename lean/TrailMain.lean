import TrailCaps
import TrailOrder
import TrailRealize
import TrailChanges
import TrailRank
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

variable {G : Local V}

theorem hit_finite (P : ℕ → Edges V) (inc : ∀ i j, i ≤ j → P i ⊆ P j)
    (hit : ∀ e, G.edge e → ∃ n, e ∈ P n) (a : Inside G E) :
    ∃ n, ∀ j ≥ n, E ⊆ P j := by
  induction E using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ => empty_subset _⟩
  | @insert e E _ ih =>
    obtain ⟨m,h⟩ := hit e (a _ (mem_insert_self _ _))
    obtain ⟨n,t⟩ := ih (fun f g => a _ (mem_insert_of_mem g))
    exact ⟨max m n,fun i u => insert_subset_iff.mpr
      ⟨inc m i ((le_max_left _ _).trans u) h,t i ((le_max_right _ _).trans u)⟩⟩

theorem full_side (D : Flags V) (c : Bool) (a : Inside G E) (h : G.star v ⊆ E) :
    side D E v c = side D (G.star v) v c := by
  symm
  apply sum_subset h
  intro e he hn
  have p : v ∉ e := fun b => hn ((G.spec v e).2 ⟨a _ he,b⟩)
  simp [p]

/-- For any increasing exhaustive list of the indicated directed
certificates, both guesses stay within budget and eventually agree with
the actual odd vertex and its sign in the whole orientation. -/
theorem certification (P : ℕ → Edges V) (a b : ℕ → V) (D : Flags V) (s : ℕ → Bool)
    (inc : ∀ i j, i ≤ j → P i ⊆ P j) (inside : ∀ i, Inside G (P i))
    (hit : ∀ e, G.edge e → ∃ n, e ∈ P n)
    (c : ∀ i, Witness A (P i) (a i) (b i)) (t : ∀ i, Sign D (P i) (a i) (s i))
    (r : x ∈ A) (o : countAt G x % 2 = 1) (k : ℕ)
    (bound : (∑ v ∈ A, tickets (countAt G v)) ≤ k) :
    (∀ i, changes a i ≤ k ∧ changes s i ≤ k) ∧
    ∃ n, ∀ j ≥ n, a j = x ∧ Sign D (G.star x) x (s j) := by
  constructor
  · intro i
    have step := fun j => inc j (j+1) (Nat.le_succ j)
    have cost : bill A (P i) ≤ k := (sum_le_sum (s:=A) fun v _ =>
      mono_ticket (touch_bound (inside i) v)).trans bound
    have j := start_count c step i
    have f := sign_count D c t step i
    omega
  · have g : Inside G (A.biUnion G.star) := by
      intro e he
      obtain ⟨v,_,h⟩ := mem_biUnion.1 he
      exact ((G.spec _ _).1 h).1
    obtain ⟨n,u⟩ := hit_finite P inc hit g
    refine ⟨n,fun j h => ?_⟩
    have f : ∀ v ∈ A, G.star v ⊆ P j := fun v hv e he =>
      u j h (mem_biUnion.2 ⟨v,hv,he⟩)
    have y := genuine_root (inside j) f r o (c j)
    refine ⟨y,?_⟩
    have z := t j
    unfold Sign at *
    rw [y,full_side D _ (inside j) (f x r),full_side D _ (inside j) (f x r)] at z
    exact z

end TrailRank

#print axioms TrailRank.hit_finite
#print axioms TrailRank.full_side
#print axioms TrailRank.certification
