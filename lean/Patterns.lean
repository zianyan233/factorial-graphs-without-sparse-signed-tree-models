import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A coefficient-box form of the zero-pattern bound.
Products are indexed by nonvanishing sets, not by their realizations. -/

namespace Inci

open MvPolynomial
open scoped Classical

variable {K I J : Type} [Field K]

abbrev Pattern (F : I → MvPolynomial J K) :=
  {S : Finset I // ∃ a : J → K, ∀ i, i ∈ S ↔ eval a (F i) ≠ 0}

variable (F : I → MvPolynomial J K)

noncomputable def testProd (S : Pattern F) : MvPolynomial J K := ∏ i ∈ S.val, F i

theorem ev_prod (T : Pattern F) {a : J → K} (S : Pattern F)
    (h : ∀ i, i ∈ S.val ↔ eval a (F i) ≠ 0) :
    eval a (testProd F T) ≠ 0 ↔ T.val ⊆ S.val := by
  rw [testProd, eval_prod, Finset.prod_ne_zero_iff]
  exact ⟨fun t i hi => (h i).mpr (t i hi), fun t i hi => (h i).mp (t hi)⟩

variable [Fintype I]

theorem products_independent : LinearIndependent K (testProd F) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g h i
  by_contra ne
  let U := Finset.univ.filter (fun S => g S ≠ 0)
  have nz : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
  obtain ⟨S,hs,minim⟩ := Finset.exists_min_image U (fun T => T.val.card) nz
  obtain ⟨a,ha⟩ := S.property
  have e := congrArg (eval a) h
  rw [map_sum, map_zero] at e
  simp only [smul_eq_C_mul, map_mul, eval_C] at e
  rw [Finset.sum_eq_single_of_mem S (Finset.mem_univ _)] at e
  · exact (mul_ne_zero (Finset.mem_filter.mp hs).2
      ((ev_prod F S S ha).mpr (Finset.Subset.refl _))) e
  · intro T _ neq
    by_cases z : g T = 0
    · rw [z,zero_mul]
    have bad : ¬ T.val ⊆ S.val := by
      intro sub
      have r := minim T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z⟩)
      exact neq (Subtype.ext (Finset.eq_of_subset_of_card_le sub r))
    have t : eval a (testProd F T) = 0 := by
      by_contra q
      exact bad ((ev_prod F T S ha).mp q)
    rw [t,mul_zero]

theorem box_degree (d : ℕ) (h : ∀ i j, degreeOf j (F i) ≤ d) (S : Pattern F) :
    testProd F S ∈ restrictDegree J K (Fintype.card I * d) := by
  rw [mem_restrictDegree]
  intro v hv j
  suffices dw : degreeOf j (testProd F S) ≤ Fintype.card I * d by
    exact degreeOf_le_iff.mp dw v hv
  refine (degreeOf_prod_le j S.val F).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h i j)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)

theorem box_bound [Fintype J] (b : ℕ)
    (v : Pattern F → (restrictDegree J K b)) (hv : LinearIndependent K v) :
    Fintype.card (Pattern F) ≤ (b+1)^Fintype.card J := by
  classical
  let B : Set (J →₀ ℕ) := {u | ∀ j, u j ≤ b}
  let code : B → J → Fin (b+1) := fun u j => ⟨u.val j, Nat.lt_succ_of_le (u.property j)⟩
  have inj : Function.Injective code := by
    intro u w h
    exact Subtype.ext (Finsupp.ext (fun j => congrArg Fin.val (congrFun h j)))
  let _ := Fintype.ofInjective code inj
  let e : Module.Basis B K (restrictDegree J K b) := basisRestrictSupport K B
  let _ := Module.Finite.of_basis e
  refine hv.fintype_card_le_finrank.trans ?_
  rw [Module.finrank_eq_card_basis e]
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective code inj

theorem pattern_bound [Fintype J] (d : ℕ) (h : ∀ i j, degreeOf j (F i) ≤ d) :
    Fintype.card (Pattern F) ≤ (Fintype.card I * d + 1)^Fintype.card J := by
  let M := restrictDegree J K (Fintype.card I * d)
  let v : Pattern F → M := fun S => ⟨testProd F S, box_degree F d h S⟩
  apply box_bound F _ v
  exact LinearIndependent.of_comp M.subtype (products_independent F)

end Inci
