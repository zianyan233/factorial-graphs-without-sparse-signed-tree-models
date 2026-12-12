import Patterns
import Mathlib.Algebra.MvPolynomial.CommRing
import Variation
import Mathlib.Tactic.LinearCombination

/-! The same field is used to recognize every finite member of the
incidence class. A role identifies a point (false) or line (true). -/
namespace Inci

open scoped Classical

structure Chart (K V : Type) where
  role : V → Bool
  u : V → K
  v : V → K
  uniq : ∀ ⦃i j⦄, role i = role j → u i = u j → v i = v j → i = j

variable {K V W : Type} [Field K]

namespace Chart

variable (g : Chart K V)

def hits (i j : V) : Prop := g.u i * g.u j + g.v i = g.v j

def edge (i j : V) : Prop :=
  g.role i ≠ g.role j ∧ (if g.role i then g.hits i j else g.hits j i)

noncomputable def grid : Grid V := fun i j => if g.edge i j then 1 else 0

theorem binary : Binary g.grid := by
  intro i j
  simp [grid]
  exact or_comm.mp (Classical.em _)

theorem one (i j : V) : g.grid i j = 1 ↔ g.edge i j := by
  simp [grid]

theorem simple (i : V) : g.grid i i = 0 := by simp [grid,edge]

theorem symm (i j : V) : g.grid i j = g.grid j i := by
  cases a : g.role i <;> cases b : g.role j <;> simp [grid, edge, a, b]

theorem separate {i z y w : V} (ri : g.role i = g.role z) (ry : g.role y = g.role w)
    (a : g.hits i y) (b : g.hits z y) (c : g.hits i w) (d : g.hits z w) :
    i = z ∨ y = w := by
  unfold hits at a b c d
  have m : (g.u i - g.u z) * (g.u y - g.u w) = 0 := by
    linear_combination a - b - c + d
  rcases mul_eq_zero.mp m with r|r
  · have e := sub_eq_zero.mp r
    rw [e] at a
    exact Or.inl (g.uniq ri e (add_left_cancel (a.trans b.symm)))
  · have e := sub_eq_zero.mp r
    rw [e] at a
    exact Or.inr (g.uniq ry e (a.symm.trans c))

theorem nobox : NoBox g.grid := by
  intro i z y w iz iy zy iw zw
  rw [one,edge] at iy zy iw zw
  have ri : g.role i = g.role z := by
    have t := iy.1
    have u := zy.1
    grind
  have ry : g.role y = g.role w := by
    have t := iy.1
    have u := iw.1
    grind
  cases t : g.role i
  · simp only [← ri,t,Bool.false_eq_true,if_false] at iy zy iw zw
    exact (g.separate ry ri iy.2 iw.2 zy.2 zw.2).resolve_right iz
  · simp only [← ri,t,if_true] at iy zy iw zw
    exact (g.separate ri ry iy.2 zy.2 iw.2 zw.2).resolve_left iz

def induce (e : W ↪ V) : Chart K W where
  role i := g.role (e i)
  u i := g.u (e i)
  v i := g.v (e i)
  uniq _ _ a b c := e.injective (g.uniq a b c)

theorem induced (e : W ↪ V) (i j : W) :
    (g.induce e).grid i j = g.grid (e i) (e j) := by
  simp only [grid,edge,hits,induce]
  split <;> simp_all

end Chart

def InClass (K : Type) [Field K] (A : Grid V) := ∃ g : Chart K V, g.grid = A

theorem hereditary {A : Grid V} (h : InClass K A) (e : W ↪ V) :
    InClass K (fun i j => A (e i) (e j)) := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g.induce e, funext fun i => funext fun j => g.induced e i j⟩

namespace Chart

open MvPolynomial
variable (K V) in
noncomputable def form (p : V × V) : MvPolynomial (Bool × V) K :=
  X (false,p.1) * X (false,p.2) + X (true,p.1) - X (true,p.2)

variable (K V) in
theorem quadratic (p : V × V) (j : Bool × V) : degreeOf j (form K V p) ≤ 2 := by
  have u (z : Bool × V) : degreeOf j (X z : MvPolynomial (Bool × V) K) ≤ 1 := by
    rw [degreeOf_X]
    split <;> decide
  exact (degreeOf_sub_le _ _ _).trans (max_le
    ((degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add (u _) (u _)))
      ((u _).trans (by decide)))) ((u _).trans (by decide)))

variable (g : Chart K V)

def coordinates (p : Bool × V) := if p.1 then g.v p.2 else g.u p.2

theorem test (p : V × V) :
    eval g.coordinates (form K V p) ≠ 0 ↔ ¬ g.hits p.1 p.2 := by
  simp [form, coordinates, hits, sub_eq_zero]

variable [Fintype V]

noncomputable def pattern : Pattern (form K V) :=
  ⟨Finset.univ.filter (fun p => ¬ g.hits p.1 p.2),
    g.coordinates, fun p => by simp only [Finset.mem_filter, Finset.mem_univ,
      true_and, test]⟩

theorem seen (i j : V) : (i,j) ∈ g.pattern.val ↔ ¬ g.hits i j := by
  simp [pattern]

theorem reconstruct {g h : Chart K V} (r : g.role = h.role) (e : g.pattern = h.pattern) :
    g.grid = h.grid := by
  have z (i j : V) : g.hits i j ↔ h.hits i j := by
    have q := g.seen i j
    rw [e, h.seen] at q
    exact not_iff_not.mp q.symm
  funext i j
  simp only [grid,edge,r,z]
  split <;> simp_all

end Chart

abbrev Members (K V : Type) [Field K] := {A : Grid V // InClass K A}

variable (K V) [Fintype V]

noncomputable def chartOf (a : Members K V) := Classical.choose a.property

noncomputable def record (a : Members K V) :=
  ((chartOf K V a).role,(chartOf K V a).pattern)

theorem record_inj : Function.Injective (record K V) := by
  intro a b h
  have u : (chartOf K V a).grid = a.val := Classical.choose_spec a.property
  have v : (chartOf K V b).grid = b.val := Classical.choose_spec b.property
  exact Subtype.ext (u.symm.trans ((Chart.reconstruct (congrArg Prod.fst h)
    (congrArg Prod.snd h)).trans v))

noncomputable instance membersFintype : Fintype (Members K V) :=
  Fintype.ofInjective _ (record_inj K V)

theorem speed :
    Fintype.card (Members K V) ≤
      2^Fintype.card V * (Fintype.card V ^ 2 * 2 + 1)^(2*Fintype.card V) := by
  have r := Fintype.card_le_of_injective _ (record_inj K V)
  have p := pattern_bound (Chart.form K V) 2 (Chart.quadratic K V)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool] at r
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool] at p
  rw [sq]
  exact r.trans (Nat.mul_le_mul_left _ p)

end Inci
