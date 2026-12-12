import Orders
import Mathlib.Data.Finset.Sort

/-! No leaf order or traversal is supplied by the model. Construct a
simultaneous interval order by stable splits in increasing shore size.
This covers arbitrary laminar families, including nonbinary hierarchies. -/
namespace Inci
open scoped Classical
variable {V : Type}

def Run (f : V → ℕ) (T : Finset V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ T → z ∈ T → f x ≤ f y → f y ≤ f z → y ∈ T

theorem stable_split {f : V → ℕ} {B : ℕ} (inj : Function.Injective f)
    (lim : ∀ x, f x < B) (S : Finset V) :
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x < B+B) ∧ Run g S ∧
      ∀ T, Run f T → Branched S T → T.card ≤ S.card → Run g T := by
  let g (x : V) := if x ∈ S then f x else f x+B
  refine ⟨g,?_,?_,?_,?_⟩
  · intro x y e
    have u := lim x
    have v := lim y
    apply inj
    unfold g at e
    split_ifs at e <;> omega
  · intro x
    have u := lim x
    unfold g
    split <;> omega
  · intro x y z _ hz _ v
    by_contra ny
    have b := lim z
    simp only [g,if_neg ny,if_pos hz] at v
    omega
  intro T rt ok size x y z hx hz u v
  have same (i : V) (q : i ∈ T) (h : i ∈ S) : T ⊆ S := by
    rcases ok h q with a|a
    · exact (Finset.eq_of_subset_of_card_le a size).symm.subset
    exact a
  have b := lim z
  have a := lim y
  apply rt hx hz
  · by_cases t : x ∈ S
    · have r := same x hx t hz
      simp only [g,if_pos t,if_pos r] at u v
      split_ifs at u v <;> omega
    · simp only [g,if_neg t] at u
      split_ifs at u <;> omega
  · by_cases t : z ∈ S
    · simp only [g,if_pos t] at v
      split_ifs at v <;> omega
    · have r : x ∉ S := fun e => t (same x hx e hz)
      simp only [g,if_neg r,if_neg t] at u v
      split_ifs at u v <;> omega

variable [Fintype V]

theorem split_family (L : List (Finset V))
    (lam : ∀ S ∈ L, ∀ T ∈ L, Branched S T)
    (o : L.Pairwise (fun S T => T.card ≤ S.card)) :
    ∃ (B : ℕ) (f : V → ℕ), Function.Injective f ∧ (∀ x, f x < B) ∧ ∀ T ∈ L, Run f T := by
  induction L with
  | nil =>
    exact ⟨Fintype.card V, fun x => (Fintype.equivFin V x).val,
      fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h),
      fun x => (Fintype.equivFin V x).isLt, by simp⟩
  | cons S L ih =>
    obtain ⟨b,u⟩ := List.pairwise_cons.mp o
    obtain ⟨B,f,inj,lim,a⟩ := ih (fun X x Y y =>
      lam X (List.mem_cons_of_mem _ x) Y (List.mem_cons_of_mem _ y)) u
    obtain ⟨g,j,v,p,q⟩ := stable_split inj lim S
    refine ⟨B+B,g,j,v,?_⟩
    intro T h
    rcases List.mem_cons.mp h with rfl|h
    · exact p
    exact q T (a T h) (lam S (List.mem_cons_self ..) T (List.mem_cons_of_mem _ h)) (b T h)

theorem enumerate (f : V → ℕ) (inj : Function.Injective f) :
    ∃ (n : ℕ) (e : V ≃ Fin n), ∀ x y, (e x).val ≤ (e y).val → f x ≤ f y := by
  let U := Finset.univ.image f
  let t (x : V) : U := ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _,rfl⟩⟩
  have j : Function.Bijective t := by
    constructor
    · exact fun _ _ h => inj (congrArg Subtype.val h)
    rintro ⟨y,h⟩
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp h
    exact ⟨x, Subtype.ext e⟩
  let o := (U.orderIsoOfFin rfl).symm
  refine ⟨U.card, (Equiv.ofBijective t j).trans o.toEquiv, ?_⟩
  intro x y h
  exact o.le_iff_le.mp (show o (t x) ≤ o (t y) from h)

theorem simultaneous (L : List (Finset V)) (lam : ∀ S ∈ L, ∀ T ∈ L, Branched S T) :
    ∃ (n : ℕ) (e : V ≃ Fin n), ∀ S ∈ L, Interval e S := by
  let M := L.mergeSort (fun S T => decide (T.card ≤ S.card))
  have m (a : Finset V) : a ∈ M ↔ a ∈ L := List.mem_mergeSort
  have o : M.Pairwise (fun S T => T.card ≤ S.card) := by
    have s := List.pairwise_mergeSort (le:=fun a b : Finset V => decide (b.card ≤ a.card))
      (by simp; exact fun _ _ _ x y => le_trans y x)
      (by simp; exact fun _ _ => le_total _ _) L
    simpa only [M,decide_eq_true_eq] using s
  obtain ⟨_,f,inj,_,run⟩ := split_family M
    (fun x hx y hy => lam x ((m x).mp hx) y ((m y).mp hy)) o
  obtain ⟨n,e,t⟩ := enumerate f inj
  refine ⟨n,e,?_⟩
  intro S h x y z a b u v
  exact run S ((m S).mpr h) a b (t x y u) (t y z v)

end Inci
