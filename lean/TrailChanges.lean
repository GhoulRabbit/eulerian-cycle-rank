import TrailSigns
import TrailExhaust
open Finset
open scoped BigOperators
namespace TrailRank

variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {x y z v : V} {A : Finset V}

/-- Count strict revisions among successive entries, from index 0 to n. -/
def changes {B : Type*} [DecidableEq B] (s : ℕ → B) : ℕ → ℕ
  | 0 => 0
  | n+1 => changes s n + if s n = s (n+1) then 0 else 1

theorem charge_changes {B : Type*} [DecidableEq B] (s : ℕ → B) (f : ℕ → ℕ)
    (m : ∀ n, f n ≤ f (n+1)) (e : ∀ n, s n ≠ s (n+1) → f n < f (n+1)) (n : ℕ) :
    f 0 + changes s n ≤ f n := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    rw [changes]
    split
    · rw [Nat.add_zero];exact ih.trans (m n)
    · rename_i p;have lt := e n p;omega

variable {P : ℕ → Edges V} {a b : ℕ → V} {s : ℕ → Bool}

theorem start_count (w : ∀ i, Witness A (P i) (a i) (b i))
    (g : ∀ i, P i ⊆ P (i+1)) (n : ℕ) :
    bill A (P 0) + changes a n ≤ bill A (P n) :=
  charge_changes a (fun i => bill A (P i)) (fun i => bills_mono (g i) A)
    (fun i => revision (w i) (w _) (g i)) n

theorem sign_count (D : Flags V) (w : ∀ i, Witness A (P i) (a i) (b i))
    (t : ∀ i, Sign D (P i) (a i) (s i)) (g : ∀ i, P i ⊆ P (i+1)) (n : ℕ) :
    bill A (P 0) + changes s n ≤ bill A (P n) :=
  charge_changes s (fun i => bill A (P i)) (fun i => bills_mono (g i) A)
    (fun i => sign_revision (w i) (w _) (t i) (t _) (g i)) n

theorem genuine_root {G : Local V} (h : Inside G E)
    (f : ∀ v ∈ A, G.star v ⊆ E) (u : v ∈ A) (o : countAt G v % 2 = 1)
    (w : Witness A E x z) : x = v := by
  by_contra e
  have b := even_other w u e
  rw [touch_full h (f _ u),o] at b
  contradiction

end TrailRank

#print axioms TrailRank.charge_changes
#print axioms TrailRank.start_count
#print axioms TrailRank.sign_count
#print axioms TrailRank.genuine_root
