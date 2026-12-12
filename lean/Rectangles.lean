import Variation
import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.Order.Ring.Abs

/-!
An inner-first family of rectangular overwrites. The statement permits
more general labels than tree pairs: only the two-transition budget of
each shore and the containment condition upon overlap will be used.
-/
namespace Inci

variable {V : Type}

structure Tile (V : Type) where
  row : V → ℤ
  col : V → ℤ
  ink : ℤ
  rbit : ∀ i, row i = 0 ∨ row i = 1
  cbit : ∀ i, col i = 0 ∨ col i = 1
  ibit : ink = 0 ∨ ink = 1

def Tile.Before (r t : Tile V) : Prop :=
  ∀ ⦃i j⦄, r.row i * r.col j = 1 → t.row i * t.col j = 1 →
    ∀ ⦃u v⦄, r.row u * r.col v = 1 → t.row u * t.col v = 1

def paint : List (Tile V) → Grid V
  | [] => fun _ _ => 0
  | r::L => fun i j => if r.row i * r.col j = 1 then r.ink else paint L i j

theorem solid (r : Tile V) (L : List (Tile V)) (h : ∀ t ∈ L, r.Before t) :
    ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ ∀ i j, r.row i * r.col j = 1 → paint L i j = c := by
  induction L with
  | nil => exact ⟨0, Or.inl rfl, fun _ _ _ => rfl⟩
  | cons t L ih =>
    by_cases hit : ∃ i j, r.row i * r.col j = 1 ∧ t.row i * t.col j = 1
    · obtain ⟨i,j,hi,hj⟩ := hit
      refine ⟨t.ink, t.ibit, ?_⟩
      intro u v a
      exact if_pos (h t (List.mem_cons_self ..) hi hj a)
    · obtain ⟨c,p,b⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨c,p,?_⟩
      intro u v a
      simp only [paint,if_neg (fun w => hit ⟨u,v,a,w⟩)]
      exact b u v a

theorem increment (r : Tile V) (L : List (Tile V)) (h : ∀ t ∈ L, r.Before t) :
    ∃ d : ℤ, |d| ≤ 1 ∧ ∀ i j, paint (r::L) i j = paint L i j + d * (r.row i * r.col j) := by
  obtain ⟨c,b,u⟩ := solid r L h
  refine ⟨r.ink-c, ?_, ?_⟩
  · rcases b with rfl|rfl <;> rcases r.ibit with e|e <;> rw [e] <;> decide
  intro i j
  simp only [paint]
  split
  · next g => rw [g,u i j g]; ring
  · next g =>
      have a : r.row i * r.col j = 0 := by
        rcases r.rbit i with k|k <;> rcases r.cbit j with l|l
        all_goals simp [k,l] at g ⊢
      rw [a,mul_zero,add_zero]

theorem local_cost (s : Equiv.Perm V) (r : Tile V) (L : List (Tile V))
    (h : ∀ t ∈ L, r.Before t) (i j : V) :
    |jump s (paint (r::L)) i j| ≤ |jump s (paint L) i j| +
      |r.row i - r.row (s i)| * |r.col j - r.col (s j)| := by
  obtain ⟨d,b,g⟩ := increment r L h
  have t : jump s (paint (r::L)) i j = jump s (paint L) i j +
      d * ((r.row i - r.row (s i)) * (r.col j - r.col (s j))) := by
    unfold jump
    rw [g,g,g,g]
    ring
  rw [t]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul,abs_mul]
  exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) b

variable [Fintype V]

def movement (s : Equiv.Perm V) (f : V → ℤ) := ∑ i, |f i - f (s i)|

def Tile.Short (s : Equiv.Perm V) (r : Tile V) :=
  movement s r.row ≤ 2 ∧ movement s r.col ≤ 2

theorem panel_cost (s : Equiv.Perm V) (r : Tile V) (L : List (Tile V))
    (h : ∀ t ∈ L, r.Before t) (u : r.Short s) :
    variation s (paint (r::L)) ≤ variation s (paint L) + 4 := by
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => local_cost s r L h i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at a
  refine a.trans (add_le_add_right ?_ _)
  have c : 0 ≤ movement s r.col := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact (mul_le_mul u.1 u.2 c (by decide : (0:ℤ) ≤ 2)).trans (by decide)

theorem paint_cost (s : Equiv.Perm V) (L : List (Tile V)) (h : L.Pairwise Tile.Before)
    (u : ∀ r ∈ L, r.Short s) : variation s (paint L) ≤ 4 * L.length := by
  induction L with
  | nil => simp [variation, jump, paint]
  | cons r L ih =>
    rw [List.pairwise_cons] at h
    have b := ih h.2 (fun t e => u t (List.mem_cons_of_mem _ e))
    have p := panel_cost s r L h.1 (u r (List.mem_cons_self ..))
    rw [List.length_cons]
    omega

/-- The relaxed rectangle model. Each unordered pair is permitted two
oriented tiles. The permutation need not even consist of one cycle. -/
def Panels (A : Grid V) (p : ℕ) : Prop :=
  ∃ s : Equiv.Perm V, (∀ i, i ≠ s i) ∧ ∃ L : List (Tile V),
    L.length ≤ 2*p ∧ L.Pairwise Tile.Before ∧ (∀ r ∈ L, r.Short s) ∧ A = paint L

theorem panels_bound {A : Grid V} {p : ℕ} (b : Binary A) (q : NoBox A) (g : Panels A p) :
    mass A ≤ 2 * (p : ℤ) + 2 * Fintype.card V := by
  obtain ⟨s,u,L,len,o,a,rfl⟩ := g
  have v := paint_cost s L o a
  have w := obstruction b q u
  omega

end Inci
