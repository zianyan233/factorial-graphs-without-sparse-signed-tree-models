import Hierarchy

/-! From unordered node pairs to rectangular variation, in terms of
node supports alone. We need neither a leaf order nor a prescribed
binary representation of the hierarchy. -/
namespace Inci

variable {V : Type}

def Label.swap (a : Label V) : Label V := ⟨a.col,a.row,a.ink,a.sign⟩

def orient (L : List (Label V)) : List (Label V) := L.flatMap fun a => [a,a.swap]

theorem orient_count (L : List (Label V)) : (orient L).length = 2*L.length := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    unfold orient at *
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    omega

def shores (L : List (Label V)) := (orient L).flatMap fun a => [a.row,a.col]

theorem mem_shores {L : List (Label V)} {a : Label V} (h : a ∈ orient L) :
    a.row ∈ shores L ∧ a.col ∈ shores L :=
  ⟨List.mem_flatMap.mpr ⟨a,h,by simp⟩,List.mem_flatMap.mpr ⟨a,h,by simp⟩⟩

/-- Each record counts once, regardless of its orientation. We even
permit laminar supports that have not been assembled into a full
binary tree. No-cross is required in both orientations. -/
def PairModel (A : Grid V) (p : ℕ) : Prop :=
  ∃ L : List (Label V), L.length ≤ p ∧
    (∀ a ∈ L, Disjoint a.row a.col) ∧
    (∀ S ∈ shores L, ∀ T ∈ shores L, Branched S T) ∧
    (∀ a ∈ orient L, ∀ b ∈ orient L, ¬(a.row ⊂ b.row ∧ b.col ⊂ a.col)) ∧
    ∀ i j, displays (orient L) i j (A i j)

variable [Fintype V]

theorem to_signed {A : Grid V} {p : ℕ} (x : PairModel A p) : Signed A p := by
  obtain ⟨L,m,_,lam,no,dec⟩ := x
  obtain ⟨n,e,v⟩ := simultaneous (shores L) lam
  refine ⟨n,e,orient L,by rw [orient_count]; omega,?_,?_,dec⟩
  · intro a h
    exact ⟨v a.row (mem_shores h).1, v a.col (mem_shores h).2⟩
  intro a u b w
  obtain ⟨a1,a2⟩ := mem_shores u
  obtain ⟨b1,b2⟩ := mem_shores w
  exact ⟨lam _ a1 _ b1, lam _ a2 _ b2, no _ u _ w, no _ w _ u⟩

theorem pair_bound {A : Grid V} {p : ℕ} (h : 2 ≤ Fintype.card V)
    (b : Binary A) (q : NoBox A) (g : PairModel A p) :
    mass A ≤ 2 * (p : ℤ) + 2 * Fintype.card V :=
  signed_bound h b q (to_signed g)

end Inci
