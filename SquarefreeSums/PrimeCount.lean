import SquarefreeSums.Bounds
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Interval.Finset.Nat

/-! An elementary dyadic estimate using the standard primorial bound. -/

noncomputable section
open Finset
namespace SignedSieve

theorem count_band {S : Finset ℕ} {j N : ℕ} (hs : Primes S)
    (hl : ∀ p ∈ S, 2^j ≤ p) (hr : ∀ p ∈ S, p ≤ N) :
    j * S.card ≤ 2 * N := by
  have hi : S ⊆ N.primesLE := fun p hp => Nat.mem_primesLE.mpr ⟨hr p hp,hs p hp⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^(j*S.card) = ∏ _ ∈ S, (2:ℕ)^j := by rw [prod_const, pow_mul]
    _ ≤ ∏ p ∈ S, p := prod_le_prod (fun _ _ => Nat.zero_le _) hl
    _ ≤ ∏ p ∈ N.primesLE, p :=
      prod_le_prod_of_subset_of_one_le hi (fun _ _ => Nat.zero_le _)
        (fun _ hp _ => (Nat.mem_primesLE.mp hp).2.pos)
    _ ≤ 4^N := primorial_le_four_pow N
    _ = 2^(2*N) := by rw [pow_mul]; rfl

theorem prime_band_sum {S : Finset ℕ} {j Y : ℕ} (hs : Primes S)
    (hy : 2^j ≤ Y) (hl : ∀ p ∈ S, Y < p) (hr : ∀ p ∈ S, p ≤ 2*Y) :
    (j:ℝ) * Y * (∑ p ∈ S, 1 / (p:ℝ)^2) ≤ 4 := by
  have hY : 0 < (Y:ℝ) := by
    exact_mod_cast (pow_pos (by decide : 0 < (2:ℕ)) j).trans_le hy
  have hc := count_band hs (fun p hp => hy.trans (hl p hp).le) hr
  have hc' : (j:ℝ) * S.card ≤ 2 * (2 * (Y:ℝ)) := by exact_mod_cast hc
  calc
    _ ≤ (j:ℝ) * Y * (∑ _ ∈ S, 1 / (Y:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro p hp
      have : (Y:ℝ) ≤ p := by exact_mod_cast (hl p hp).le
      gcongr
    _ ≤ 4 := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
      linarith only [hc']

theorem prime_sum_dyadic {j : ℕ} (n : ℕ) (Y : ℕ) (hy : 2^j ≤ Y)
    (S : Finset ℕ) (hs : Primes S) (hl : ∀ p ∈ S, Y < p)
    (hr : ∀ p ∈ S, p ≤ 2^n * Y) :
    (j:ℝ) * Y * (∑ p ∈ S, 1 / (p:ℝ)^2) ≤ 8 := by
  induction n generalizing Y S with
  | zero =>
    have he : S = ∅ := eq_empty_of_forall_notMem fun p hp =>
      (hl p hp).not_ge (by simpa using hr p hp)
    simp [he]
  | succ n ih =>
    let A := S.filter fun p => p ≤ 2 * Y
    let B := S.filter fun p => ¬ p ≤ 2 * Y
    have ha : A ⊆ S := filter_subset _ _
    have hb : B ⊆ S := filter_subset _ _
    have h1 := prime_band_sum (hs.subset ha) hy (fun p hp => hl p (ha hp))
      (fun p hp => (mem_filter.mp hp).2)
    have h2 := ih (2*Y) (by omega) B (hs.subset hb)
      (fun p hp => lt_of_not_ge (mem_filter.mp hp).2)
      (fun p hp => by simpa only [pow_succ, mul_assoc] using hr p (hb hp))
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ 2*Y)]
    change (j:ℝ) * Y * ((∑ p ∈ A, 1 / (p:ℝ)^2) + ∑ p ∈ B, 1 / (p:ℝ)^2) ≤ 8
    linarith only [h1,h2]

theorem prime_sum {j Y : ℕ} (hy : 2^j ≤ Y)
    (S : Finset ℕ) (hs : Primes S) (hl : ∀ p ∈ S, Y < p) :
    (j:ℝ) * Y * (∑ p ∈ S, 1 / (p:ℝ)^2) ≤ 8 := by
  obtain ⟨n,hn⟩ := exists_nat_subset_range S
  apply prime_sum_dyadic n Y hy S hs hl
  intro p hp
  have hY := (pow_pos (by decide : 0 < (2:ℕ)) j).trans_le hy
  exact (mem_range.mp (hn hp)).le.trans (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ hY))

end SignedSieve
