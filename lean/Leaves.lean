import Rectangles
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The cyclic wrap of any linear ordering sees each nonempty
interval leave at most once, including an interval ending at the wrap. -/
namespace Inci
open scoped Classical

variable {V : Type} {n : ℕ}

def step (e : V ≃ Fin n) : Equiv.Perm V := e.trans ((finRotate n).trans e.symm)

theorem advance (e : V ≃ Fin n) (x : V) :
    (e (step e x)).val = if (e x).val + 1 = n then 0 else (e x).val+1 := by
  simp only [step,Equiv.trans_apply,Equiv.apply_symm_apply]
  cases n with
  | zero => exact (Fin.elim0 (e x))
  | succ k =>
    rw [coe_finRotate]
    have f : e x = Fin.last k ↔ (e x).val + 1 = k+1 := by
      simp [Fin.ext_iff]
    simp only [f]

theorem deranged (e : V ≃ Fin n) (h : 2 ≤ n) (x : V) : x ≠ step e x := by
  intro z
  have a := advance e x
  rw [←z] at a
  split at a <;> omega

def Interval (e : V ≃ Fin n) (S : Finset V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ S → z ∈ S → (e x).val ≤ (e y).val →
    (e y).val ≤ (e z).val → y ∈ S

noncomputable def bit (S : Finset V) (x : V) : ℤ := if x ∈ S then 1 else 0

theorem bit_binary (S : Finset V) (x : V) : bit S x = 0 ∨ bit S x = 1 := by
  unfold bit
  split <;> simp

theorem exits [Fintype V] {e : V ≃ Fin n} {S : Finset V} (h : Interval e S) :
    movement (step e) (bit S) ≤ 2 := by
  by_cases a : S.Nonempty
  · obtain ⟨z,hz,m⟩ := S.exists_max_image (fun x => (e x).val) a
    have keep (x : V) (hx : x ∈ S) (ne : x ≠ z) : step e x ∈ S := by
      have u : (e x).val < (e z).val :=
        (m x hx).lt_of_ne (fun q => ne (e.injective (Fin.ext q)))
      have b := (e z).isLt
      have v : (e (step e x)).val = (e x).val+1 := by
        rw [advance, if_neg (by omega)]
      exact h hx hz (by omega) (by omega)
    have pointwise (x : V) :
        |bit S x - bit S (step e x)| ≤ bit S (step e x) - bit S x + if x = z then 2 else 0 := by
      by_cases b : x = z
      · rw [if_pos b]
        rcases bit_binary S x with p|p <;> rcases bit_binary S (step e x) with q|q <;>
          rw [p,q] <;> decide
      rw [if_neg b]
      by_cases w : x ∈ S
      · simp [bit, w, keep x w b]
      · rcases bit_binary S (step e x) with p|p <;>
          rw [p,bit,if_neg w] <;> decide
    have v := Finset.sum_le_sum (s := Finset.univ) fun x _ => pointwise x
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp (step e) (bit S),
      sub_self,zero_add] at v
    unfold movement
    simpa using v
  · have eq := Finset.not_nonempty_iff_eq_empty.mp a
    simp [eq,movement,bit]

end Inci
