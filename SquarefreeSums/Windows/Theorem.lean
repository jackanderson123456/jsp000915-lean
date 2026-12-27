import SquarefreeSums.Windows.Path

/-! The growth assumption only involves the prescribed sequence of locations. -/

noncomputable section
open Finset
namespace SignedSieve.Windows

open Real

theorem root_bound {j n : ℕ} (hj : 64 ≤ j) (ht : target j ≤ n)
    (ht' : n < target (j+1)) :
    (sizeZ (j+1) : ℝ) ≤ exp (2^19 * √((n:ℝ) / log n)) := by
  have pos : 0 < (sizeZ (j+1) : ℝ) := by unfold sizeZ; positivity
  apply (log_le_iff_le_exp pos).mp
  rw [sizeZ, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hl : (L (j+1) : ℝ) ≤ 4 * (L j : ℝ) := by
    exact_mod_cast L_step (show 0 < j by omega)
  have hh : (L (j+1) : ℝ) * log 2 ≤ (L (j+1) : ℝ) :=
    (mul_le_mul_of_nonneg_left (log_two_lt_d9.le.trans (by norm_num : (0.6931471808:ℝ) ≤ 1))
      (Nat.cast_nonneg _)).trans (mul_one _).le
  linarith only [hl,hh,L_index hj ht ht']

theorem room_of_bound {z : ℕ → ℕ} (start : ∀ n, sizeZ 64 ≤ z n)
    (rate : ∀ n : ℕ, 2^146 ≤ n → exp (2^19 * √((n:ℝ) / log n)) ≤ (z n : ℝ)) :
    ∀ n, Room n (z n) := by
  intro n
  rcases lt_or_ge n (target 64) with h|h
  · exact ⟨64,le_rfl,h,start n⟩
  obtain ⟨j,hj,ht,ht'⟩ := cut_at target_mono le_target h
  have h64 : target 64 = 2^146 := by norm_num [target,L]
  exact ⟨j+1,by omega,ht',Nat.cast_le.mp ((root_bound hj ht ht').trans (rate n (h64 ▸ h)))⟩

end SignedSieve.Windows

open SignedSieve SignedSieve.Windows Real

/-- Prescribe all windows first. Forbidden values at index n may depend on the
entire previous set. Pairwise sums include every diagonal sum. -/
theorem squarefree_sums_windows (z x : ℕ → ℕ) (start : ∀ n, sizeZ 64 ≤ z n)
    (rate : ∀ n : ℕ, 2^146 ≤ n → exp (2^19 * √((n:ℝ) / log n)) ≤ (z n : ℝ))
    (dis : ∀ n, x n+(z n)^128 ≤ x (n+1))
    (high : ∀ n, x n+(z n)^128 ≤ (z n)^367)
    (F : ℕ → Finset ℕ → Finset ℕ)
    (few : ∀ n, ∀ D : Finset ℕ, D.card ≤ n → n + (F n D).card ≤ (z n)^125) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ n, 0 < a n ∧ a n % 4 = 1 ∧ Squarefree (a n)) ∧
      (∀ i j, Squarefree (a i + a j)) ∧
      (∀ n, x n ≤ a n ∧ a n < x n+(z n)^128) ∧
      (∀ n, a n ∉ F n ((range n).image a)) := by
  obtain ⟨a,h⟩ := pick (room_of_bound start rate) dis high F few
  refine ⟨a,h.strict,?_,h.sums,h.hits,h.avoids⟩
  intro n
  have m := h.parity n
  exact ⟨by omega,m,fun x hx => h.sums n n x (dvd_add hx hx)⟩
