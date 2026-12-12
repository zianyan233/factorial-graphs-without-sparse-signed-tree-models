import Leaves
import Mathlib.Data.List.Sort

/-! Oriented supports of model pairs. No simultaneity assumption on
disjoint sides, no binary branching hypothesis, and no prescribed
orientation are needed for the obstruction. -/
namespace Inci
open scoped Classical

structure Label (V : Type) where
  row : Finset V
  col : Finset V
  ink : ℤ
  sign : ink = 0 ∨ ink = 1

variable {V : Type}

def Branched (S T : Finset V) : Prop :=
  ∀ ⦃i⦄, i ∈ S → i ∈ T → S ⊆ T ∨ T ⊆ S

namespace Label

def inside (a b : Label V) : Prop := a.row ⊆ b.row ∧ a.col ⊆ b.col

def hit (a : Label V) (i j : V) : Prop := i ∈ a.row ∧ j ∈ a.col

def size (a : Label V) := a.row.card + a.col.card

def Compatible (a b : Label V) : Prop :=
  Branched a.row b.row ∧ Branched a.col b.col ∧
    ¬ (a.row ⊂ b.row ∧ b.col ⊂ a.col) ∧ ¬ (b.row ⊂ a.row ∧ a.col ⊂ b.col)

noncomputable def tile (a : Label V) : Tile V :=
  ⟨bit a.row, bit a.col, a.ink, bit_binary _, bit_binary _, a.sign⟩

theorem match_tile (a : Label V) (i j : V) :
    a.tile.row i * a.tile.col j = 1 ↔ a.hit i j := by
  by_cases u : i ∈ a.row <;> by_cases v : j ∈ a.col <;>
    simp [tile, bit, u, v, hit]

theorem nesting {a b : Label V} (ok : a.Compatible b)
    {i j : V} (p : a.hit i j) (q : b.hit i j) : a.inside b ∨ b.inside a := by
  obtain ⟨r,c,u,v⟩ := ok
  rcases r p.1 q.1 with h|h <;> rcases c p.2 q.2 with g|g
  · exact Or.inl ⟨h,g⟩
  · by_cases s : b.row ⊆ a.row
    · exact Or.inr ⟨s,g⟩
    exact Or.inl ⟨h,Classical.byContradiction fun e => u ⟨⟨h,s⟩,⟨g,e⟩⟩⟩
  · by_cases s : a.row ⊆ b.row
    · exact Or.inl ⟨s,g⟩
    exact Or.inr ⟨h,Classical.byContradiction fun e => v ⟨⟨h,s⟩,⟨g,e⟩⟩⟩
  · exact Or.inr ⟨h,g⟩

theorem reverse_of_le {a b : Label V} (w : a.size ≤ b.size) (h : b.inside a) :
    a.inside b := by
  have x := Finset.card_le_card h.1
  have y := Finset.card_le_card h.2
  unfold size at w
  exact ⟨(Finset.eq_of_subset_of_card_le h.1 (by omega)).symm.subset,
    (Finset.eq_of_subset_of_card_le h.2 (by omega)).symm.subset⟩

theorem first_subset {a b : Label V} (ok : a.Compatible b)
    (w : a.size ≤ b.size) : a.tile.Before b.tile := by
  intro i j p q u v h
  rw [match_tile] at p q h ⊢
  have e := (nesting ok p q).elim id (reverse_of_le w)
  exact ⟨e.1 h.1, e.2 h.2⟩

end Label

def displays (L : List (Label V)) (i j : V) (z : ℤ) : Prop :=
  ((∀ a ∈ L, ¬a.hit i j) → z = 0) ∧
  ∀ a ∈ L, a.hit i j → (∀ b ∈ L, b.hit i j → b.inside a → a.inside b) → z = a.ink

def ordered (L : List (Label V)) : Prop :=
  L.Pairwise (fun a b => a.size ≤ b.size)

theorem decode_label {L : List (Label V)} (o : ordered L)
    {i j : V} {z : ℤ} (a : displays L i j z) :
    z = paint (L.map Label.tile) i j := by
  induction L with
  | nil => exact a.1 (by simp)
  | cons r L ih =>
    obtain ⟨b,u⟩ := List.pairwise_cons.mp o
    simp only [List.map_cons, paint]
    by_cases h : r.hit i j
    · rw [if_pos ((r.match_tile i j).mpr h)]
      refine a.2 r (List.mem_cons_self ..) h ?_
      intro t m _ v
      rcases List.mem_cons.mp m with rfl|m
      · exact v
      exact Label.reverse_of_le (b _ m) v
    rw [if_neg (mt (r.match_tile i j).mp h)]
    apply ih u
    refine ⟨fun no => a.1 ?_, ?_⟩
    · intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact h
      exact no _ m
    · intro t m q v
      apply a.2 t (List.mem_cons_of_mem _ m) q
      intro w e g
      rcases List.mem_cons.mp e with rfl|e
      · exact (h g).elim
      exact v w e g

theorem compatible_of_order {L : List (Label V)}
    (ok : ∀ a ∈ L, ∀ b ∈ L, a.Compatible b) (o : ordered L) :
    (L.map Label.tile).Pairwise Tile.Before := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨b,u⟩ := List.pairwise_cons.mp o
    rw [List.map_cons,List.pairwise_cons]
    constructor
    · intro x mx
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp mx
      exact Label.first_subset (ok a (List.mem_cons_self ..) y (List.mem_cons_of_mem _ m)) (b y m)
    · exact ih (fun x hx y hy => ok x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) u

def arrange (L : List (Label V)) :=
  L.mergeSort (fun a b => decide (a.size ≤ b.size))

theorem arrange_ordered (L : List (Label V)) : ordered (arrange L) := by
  have s := List.pairwise_mergeSort (le:=fun a b : Label V => decide (a.size ≤ b.size))
    (by simp; exact fun _ _ _ => le_trans)
    (by simp; exact fun _ _ => le_total _ _) L
  simpa only [ordered, arrange, decide_eq_true_eq] using s

/-- A relaxed support model; covers have the innermost-pair semantics.
Each ordinary signed pair contributes its two possible orientations. -/
def Signed (A : Grid V) (p : ℕ) : Prop :=
  ∃ (n : ℕ) (e : V ≃ Fin n) (L : List (Label V)),
    L.length ≤ 2*p ∧ (∀ a ∈ L, Interval e a.row ∧ Interval e a.col) ∧
    (∀ a ∈ L, ∀ b ∈ L, a.Compatible b) ∧ ∀ i j, displays L i j (A i j)

variable [Fintype V]

theorem signed_panels {A : Grid V} {p : ℕ} (h : 2 ≤ Fintype.card V) (g : Signed A p) :
    Panels A p := by
  obtain ⟨n,e,L,b,iv,ok,read⟩ := g
  rw [Fintype.card_congr e, Fintype.card_fin] at h
  have m (a : Label V) : a ∈ arrange L ↔ a ∈ L := List.mem_mergeSort
  refine ⟨step e,deranged e h,(arrange L).map Label.tile,?_,?_,?_,?_⟩
  · simpa only [List.length_map,arrange,List.length_mergeSort] using b
  · exact compatible_of_order (fun x hx y hy => ok x ((m x).mp hx) y ((m y).mp hy))
      (arrange_ordered L)
  · intro x hx
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,c⟩ := iv y ((m y).mp my)
    exact ⟨exits r, exits c⟩
  · funext i j
    apply decode_label (arrange_ordered L)
    simpa only [displays, m] using read i j

theorem signed_bound {A : Grid V} {p : ℕ} (h : 2 ≤ Fintype.card V) (b : Binary A)
    (q : NoBox A) (g : Signed A p) :
    mass A ≤ 2 * (p : ℤ) + 2 * Fintype.card V :=
  panels_bound b q (signed_panels h g)

end Inci
