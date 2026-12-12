import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Mixed variation on a finite cyclic matrix. No choices of vertex
ordering can defeat the bound for a rectangle-free zero-one matrix. -/

namespace Inci

abbrev Grid (V : Type) := V → V → ℤ

variable {V : Type}

def Binary (A : Grid V) : Prop := ∀ x y, A x y = 0 ∨ A x y = 1

def NoBox (A : Grid V) : Prop :=
  ∀ ⦃x z y w⦄, x ≠ z → A x y = 1 → A z y = 1 → A x w = 1 → A z w = 1 → y = w

theorem NoBox.flip {A : Grid V} (q : NoBox A) :
    NoBox (fun i j => A j i) := by
  intro a b c d h p r s t
  exact of_not_not (fun hcd => h (q hcd p s r t))

def jump (s : Equiv.Perm V) (A : Grid V) (i j : V) : ℤ :=
  A i j - A (s i) j - A i (s j) + A (s i) (s j)

variable [Fintype V]

def mass (A : Grid V) : ℤ := ∑ i, ∑ j, A i j

def variation (s : Equiv.Perm V) (A : Grid V) : ℤ :=
  ∑ i, ∑ j, |jump s A i j|

theorem shift_rows (s : Equiv.Perm V) (A : Grid V) :
    (∑ i, ∑ j, A (s i) j) = mass A :=
  Equiv.sum_comp s (fun i => ∑ j, A i j)

theorem shift_cols (s : Equiv.Perm V) (A : Grid V) :
    (∑ i, ∑ j, A i (s j)) = mass A :=
  Finset.sum_congr rfl fun i _ => Equiv.sum_comp s (A i)

theorem shift_both (s : Equiv.Perm V) (A : Grid V) :
    (∑ i, ∑ j, A (s i) (s j)) = mass A := by
  rw [show (∑ i, ∑ j, A (s i) (s j)) = ∑ i, ∑ j, A (s i) j from
       shift_cols s (fun i j => A (s i) j)]
  exact shift_rows s A

theorem common_one {A : Grid V} (b : Binary A) (q : NoBox A) {i r : V} (h : i ≠ r) :
    (∑ j, A i j * A r j) ≤ 1 := by
  classical
  by_cases t : ∃ j, A i j = 1 ∧ A r j = 1
  · obtain ⟨j,u,v⟩ := t
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [u,v]; omega
    · intro w _ g
      rcases b i w with a|a <;> rcases b r w with d|d
      all_goals first | exact (g (q h u v a d).symm).elim | simp [a,d]
  · have z (j : V) (_ : j ∈ Finset.univ) : A i j * A r j = 0 := by
      rcases b i j with a|a <;> rcases b r j with d|d
      all_goals first | exact (t ⟨j,a,d⟩).elim | simp [a,d]
    rw [Finset.sum_eq_zero z]
    omega

theorem along {A : Grid V} (b : Binary A) (q : NoBox A)
    {s : Equiv.Perm V} (h : ∀ i, i ≠ s i) :
    (∑ i, ∑ j, A i j * A (s i) j) ≤ (Fintype.card V : ℤ) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => common_one b q (h i))

theorem local_bound {a b c d : ℤ} (pa : a = 0 ∨ a = 1) (pb : b = 0 ∨ b = 1)
    (pc : c = 0 ∨ c = 1) (pd : d = 0 ∨ d = 1) :
    a + b + c + d ≤ |a-b-c+d| + 2 * (a*b+a*c+b*d+c*d) := by
  rcases pa with rfl|rfl <;> rcases pb with rfl|rfl <;> rcases pc with rfl|rfl <;>
    rcases pd with rfl|rfl <;> decide

theorem obstruction {A : Grid V} (b : Binary A) (q : NoBox A)
    {s : Equiv.Perm V} (h : ∀ i, i ≠ s i) :
    4 * mass A ≤ variation s A + 8 * Fintype.card V := by
  have ac := along b q h
  have ab : (∑ i, ∑ j, A i j * A i (s j)) ≤ (Fintype.card V : ℤ) := by
    rw [Finset.sum_comm]
    exact along (A := fun x y => A y x) (fun x y => b _ _) q.flip h
  have bd : (∑ i, ∑ j, A (s i) j * A (s i) (s j)) ≤ (Fintype.card V : ℤ) :=
    (shift_rows s (fun x y => A x y * A x (s y))).trans_le ab
  have cd : (∑ i, ∑ j, A i (s j) * A (s i) (s j)) ≤ (Fintype.card V : ℤ) :=
    (shift_cols s (fun x y => A x y * A (s x) y)).trans_le ac
  have g := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      local_bound (b i j) (b (s i) j) (b i (s j)) (b (s i) (s j))
  simp only [Finset.sum_add_distrib, two_mul] at g
  have e := shift_rows s A
  have f := shift_cols s A
  have l := shift_both s A
  unfold variation jump mass at *
  omega

end Inci
