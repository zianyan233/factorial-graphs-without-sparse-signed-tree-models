import Class
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring

/-! Full affine charts inside a single fixed field, with every labelled
entry counted. The line of parameters (a,b) denotes y = ax+b. -/
namespace Inci

open scoped Classical

abbrev Vertex (F : Type) := Bool × F × F

variable {F K : Type} [Field F] [Field K]

def plane (f : F →+* K) : Chart K (Vertex F) where
  role := Prod.fst
  u i := f i.2.1
  v i := f i.2.2
  uniq _ _ r u v := Prod.ext r (Prod.ext (f.injective u) (f.injective v))

namespace plane

variable (f : F →+* K)

theorem same (t : Bool) (x y u v : F) :
    (plane f).grid (t,x,y) (t,u,v) = 0 := by
  simp [Chart.grid, Chart.edge,plane]

theorem opposite (a b x y : F) : (plane f).grid (true,a,b) (false,x,y) =
    if a*x + b = y then 1 else 0 := by
  simp only [Chart.grid, Chart.edge, Chart.hits, plane, ne_eq, Bool.true_eq_false,
    not_false_eq_true, true_and, if_true, ← map_mul, ← map_add, f.injective.eq_iff]

variable [Fintype F]

theorem count (i : Vertex F) :
    ∑ j, (plane f).grid i j = (Fintype.card F:ℤ) := by
  obtain ⟨t,x,y⟩ := i
  cases t
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, same, Finset.sum_const_zero, add_zero]
    have eq (a b : F) : (plane f).grid (false,x,y) (true,a,b) =
        if b = y - a*x then 1 else 0 := by
      rw [Chart.symm, opposite]
      simp [eq_sub_iff_add_eq, add_comm]
    simp [eq]
  · simp [Fintype.sum_prod_type, same, opposite]

theorem total :
    mass (plane f).grid = 2 * (Fintype.card F:ℤ)^3 := by
  unfold mass
  simp [count, Vertex]
  ring

omit [Field F] in
theorem vertices : Fintype.card (Vertex F) = 2*(Fintype.card F)^2 := by
  simp [Vertex,sq]

end plane

theorem mass_rename {V W : Type} [Fintype V] [Fintype W] (g : Chart K V) (e : W ≃ V) :
    mass (g.induce e.toEmbedding).grid = mass g.grid := by
  simp only [mass,Chart.induced,Equiv.coe_toEmbedding]
  simp_rw [Equiv.sum_comp e]
  exact Equiv.sum_comp e (fun i => ∑ j, g.grid i j)

abbrev OmegaField := AlgebraicClosure (ZMod 2)

theorem dense (d : ℕ) (hd : d ≠ 0) :
    ∃ g : Chart OmegaField (Fin (2 * (2^d)^2)), mass g.grid = 2 * (2^d:ℤ)^3 := by
  let F := GaloisField 2 d
  let _ : Fintype F := Fintype.ofFinite _
  let f : F →+* OmegaField := (IsAlgClosed.lift (R:=ZMod 2) (S:=F) (M:=OmegaField)).toRingHom
  have card : Fintype.card F = 2^d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 d hd
  have n : Fintype.card (Vertex F) = 2*(2^d)^2 := by rw [plane.vertices,card]
  let e := (Fintype.equivFinOfCardEq n).symm
  refine ⟨(plane f).induce e.toEmbedding, ?_⟩
  rw [mass_rename, plane.total, card]
  norm_num

end Inci
