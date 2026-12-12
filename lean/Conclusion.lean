import Plane
import Pairs
import Mathlib.Tactic.Linarith

/-! The factors q^3 and q^2 are exact. Both a proposed linear
coefficient and an eventual order cutoff may be chosen arbitrarily. -/
namespace Inci

theorem witnesses (d : ℕ) (hd : d ≠ 0) :
    ∃ A : Grid (Fin (2*(2^d)^2)),
      InClass OmegaField A ∧ Binary A ∧ (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧
      NoBox A ∧ mass A = 2*(2^d:ℤ)^3 ∧
      ∀ p : ℕ, PairModel A p → (2^d)^3 ≤ p + 2*(2^d)^2 := by
  obtain ⟨g,m⟩ := dense d hd
  refine ⟨g.grid, ⟨g,rfl⟩, g.binary, g.simple, g.symm, g.nobox, m, ?_⟩
  intro p s
  have h : 2 ≤ Fintype.card (Fin (2*(2^d)^2)) := by
    rw [Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have a := pair_bound h g.binary g.nobox s
  rw [m,Fintype.card_fin] at a
  have b : (2^d:ℤ)^3 ≤ (p : ℤ) + ↑(2*(2^d)^2 : ℕ) := by omega
  exact_mod_cast b

theorem defeat (C N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ A : Grid (Fin n), InClass OmegaField A ∧
      ∀ p : ℕ, PairModel A p → C*n < p := by
  let d := 2*C + N + 3
  let q := 2^d
  have ql : 2*C + N + 3 < q := Nat.lt_two_pow_self
  have a : q ≤ q^2 := by nlinarith
  obtain ⟨A,g,_,_,_,_,_,w⟩ := witnesses d (by unfold d; omega)
  refine ⟨2*q^2,by omega,A,g,?_⟩
  intro p s
  have k : q^3 ≤ p + 2*q^2 := w p s
  have z : (2*C+2)*q^2 < q*q^2 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  nlinarith only [z,k]

/-- An explicit hereditary graph class, its labelled speed and its
failure to have any eventual linear-size signed support models. -/
theorem negative_answer :
    (∀ {V W : Type} {A : Grid V}, InClass OmegaField A → ∀ e : W ↪ V,
      InClass OmegaField (fun i j => A (e i) (e j))) ∧
    (∀ n : ℕ, Fintype.card (Members OmegaField (Fin n)) ≤ 2^n * (2*n^2+1)^(2*n)) ∧
    ¬ ∃ C N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Grid (Fin n), InClass OmegaField A →
      ∃ p, p ≤ C*n ∧ PairModel A p := by
  refine ⟨fun h e => hereditary h e, ?_, ?_⟩
  · intro n
    simpa only [Fintype.card_fin, mul_comm (n^2) 2] using speed OmegaField (Fin n)
  · rintro ⟨C,N,h⟩
    obtain ⟨n,b,A,g,f⟩ := defeat C N
    obtain ⟨p,z,s⟩ := h n b A g
    exact (Nat.not_lt_of_ge z) (f p s)

end Inci
