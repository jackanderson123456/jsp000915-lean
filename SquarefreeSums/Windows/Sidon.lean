import SquarefreeSums.Windows.Theorem

/-! A structured instance of the adaptive exclusions. Every unordered pair,
including a repeated index, will have a different sum. -/

open Finset Real SignedSieve

namespace SignedSieve.Windows

def conflicts (D : Finset ℕ) : Finset ℕ :=
  (D ×ˢ (D ×ˢ D)).image (fun t => t.1 + t.2.1 - t.2.2)

theorem conflicts_size (D : Finset ℕ) : (conflicts D).card ≤ D.card^3 := by
  apply card_image_le.trans
  rw [card_product,card_product]
  exact le_of_eq (by ring)

theorem sidon_of_avoids {a : ℕ → ℕ} (inc : StrictMono a)
    (avoid : ∀ n, a n ∉ conflicts ((range n).image a)) :
    ∀ i j k l : ℕ, i ≤ j → k ≤ l → a i + a j = a k + a l → i = k ∧ j = l := by
  have impossible (i j k l : ℕ) (ij : i ≤ j) (kl : k ≤ l) (jl : j < l)
      (h : a i + a j = a k + a l) : False := by
    rcases kl.eq_or_lt with e|lt
    · have hi := inc (ij.trans_lt jl)
      have hj := inc jl
      rw [e] at h
      omega
    have mem (u : ℕ) (ul : u < l) : a u ∈ (range l).image a :=
      mem_image_of_mem _ (mem_range.mpr ul)
    apply avoid l
    apply mem_image.mpr
    exact ⟨(a i,a j,a k),mem_product.mpr ⟨mem _ (ij.trans_lt jl),
      mem_product.mpr ⟨mem _ jl,mem _ lt⟩⟩,show a i + a j - a k = a l by omega⟩
  intro i j k l ij kl e
  rcases lt_trichotomy j l with lt|eq|gt
  · exact (impossible i j k l ij kl lt e).elim
  · subst l
    exact ⟨inc.injective (Nat.add_right_cancel e),rfl⟩
  · exact (impossible k l i j kl ij gt e.symm).elim

end SignedSieve.Windows

open SignedSieve.Windows

/-- One may simultaneously require the Sidon property. -/
theorem squarefree_sums_sidon_windows (z x : ℕ → ℕ) (start : ∀ n, sizeZ 64 ≤ z n)
    (rate : ∀ n : ℕ, 2^146 ≤ n → exp (2^19 * √((n:ℝ) / log n)) ≤ (z n : ℝ))
    (dis : ∀ n, x n+(z n)^128 ≤ x (n+1))
    (high : ∀ n, x n+(z n)^128 ≤ (z n)^367) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ n, 0 < a n ∧ a n % 4 = 1 ∧ Squarefree (a n)) ∧
      (∀ i j, Squarefree (a i + a j)) ∧
      (∀ n, x n ≤ a n ∧ a n < x n+(z n)^128) ∧
      (∀ i j k l : ℕ, i ≤ j → k ≤ l → a i + a j = a k + a l → i = k ∧ j = l) := by
  have room (n : ℕ) : n + n^3 ≤ (z n)^125 := by
    obtain ⟨j,hj,ht,hz⟩ := room_of_bound start rate n
    have hn := enough hj ht hz
    have two : 2 ≤ z n := by omega
    have le : n ≤ z n := by omega
    calc
      _ ≤ z n + (z n)^3 := Nat.add_le_add le (Nat.pow_le_pow_left le 3)
      _ ≤ (z n)^3 + (z n)^3 := Nat.add_le_add_right (Nat.le_self_pow (by decide) _) _
      _ = 2*(z n)^3 := (two_mul _).symm
      _ ≤ (z n)^4 := by rw [pow_succ' (z n) 3]; exact Nat.mul_le_mul_right _ two
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨a,ha,hp,hs,hw,havoid⟩ := squarefree_sums_windows z x start rate dis high
    (fun _ D => conflicts D) (fun n D h =>
      (Nat.add_le_add_left ((conflicts_size D).trans (Nat.pow_le_pow_left h 3)) n).trans (room n))
  exact ⟨a,ha,hp,hs,hw,sidon_of_avoids ha havoid⟩
