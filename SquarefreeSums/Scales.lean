import SquarefreeSums.PrimeCount

noncomputable section
open Finset
namespace SignedSieve

/-! At stage j the requested cardinality is j (j 2^j)^2. Active primes
extend up to j² 2^j. The scale X is exponential in j 2^j. -/

def L (j : ℕ) := j * 2^j
def Y (j : ℕ) := j * L j
def target (j : ℕ) := j * (L j)^2
def horizon (j : ℕ) := 2^(8*j)
def depth (j : ℕ) := 2048 * 2^j
def sizeZ (j : ℕ) := 2^(32768 * L j)
def sizeX (j : ℕ) := (sizeZ j)^128
def active (j : ℕ) := odds (Y j)

theorem L_mono : Monotone L := by
  intro i j h
  exact Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) h)

theorem target_mono : Monotone target := by
  intro i j h
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (L_mono h) 2)

theorem sizeX_mono : Monotone sizeX := by
  intro i j h
  exact Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (L_mono h))) _

theorem j_le_L (j : ℕ) : j ≤ L j := Nat.le_mul_of_pos_right _ (by positivity)

theorem pow_le_L {j : ℕ} (hj : 0 < j) : 2^j ≤ L j := Nat.le_mul_of_pos_left _ hj

theorem pow_le_Y {j : ℕ} (hj : 0 < j) : 2^j ≤ Y j :=
  (pow_le_L hj).trans (Nat.le_mul_of_pos_left _ hj)

theorem L_le (j : ℕ) : L j ≤ 2^(2*j) := by
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

theorem Y_le (j : ℕ) : Y j ≤ 2^(3*j) := by
  rw [show 3*j = j+2*j by omega, pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (L_le j)

theorem target_le (j : ℕ) : target j ≤ 2^(5*j) := by
  calc
    _ ≤ 2^j * (2^(2*j))^2 := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (L_le j) 2)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

theorem target_succ_le {j : ℕ} (hj : 0 < j) : target j + 1 ≤ 2^(6*j) := by
  apply Nat.succ_le_of_lt
  exact lt_of_le_of_lt (target_le j) (Nat.pow_lt_pow_right (by decide) (by omega))

theorem target_pos {j : ℕ} (hj : 0 < j) : 0 < target j := by
  unfold target L
  positivity

theorem Y_sq (j : ℕ) : (Y j)^2 = j * target j := by
  unfold Y target
  ring

theorem active_subset (j : ℕ) : active j ⊆ odds (horizon j) :=
  odds_mono ((Y_le j).trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem active_primes (j : ℕ) : Primes (active j) := primes_odds _

theorem small_card {S : Finset ℕ} (j : ℕ) :
    (S.filter (fun p => p < 2^j)).card ≤ 2^j := by
  apply le_trans _ (card_range (2^j)).le
  exact card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)

theorem active_card {j : ℕ} (hj : 0 < j) : (active j).card ≤ 3 * L j := by
  let S := (active j).filter (fun p => ¬ p < 2^j)
  have hs : S ⊆ active j := filter_subset _ _
  have h1 := count_band ((active_primes j).subset hs) (j := j) (N := Y j)
    (fun p hp => le_of_not_gt (mem_filter.mp hp).2) (fun p hp => (mem_odds.mp (hs hp)).1)
  have h2 : S.card ≤ 2 * L j := by
    apply Nat.le_of_mul_le_mul_left _ hj
    simpa only [Y, mul_left_comm j 2] using h1
  rw [← card_filter_add_card_filter_not (s := active j) (fun p => p < 2^j)]
  change _ + S.card ≤ _
  have h3 := (small_card (S := active j) j).trans (pow_le_L hj)
  omega

theorem Z_large {j : ℕ} (hj : 64 ≤ j) : 256 ≤ sizeZ j := by
  have hv := j_le_L j
  exact Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega : 8 ≤ 32768 * L j)

theorem Z_grows {j : ℕ} (hj : 0 < j) : 2^(j+1) ≤ sizeZ j := by
  apply Nat.pow_le_pow_right (by decide)
  have := j_le_L j
  omega

theorem Z_count {j : ℕ} (hj : 0 < j) : 2^(active j).card ≤ sizeZ j := by
  apply Nat.pow_le_pow_right (by decide)
  have := active_card hj
  omega

theorem Z_target {j : ℕ} (hj : 0 < j) : target j + 1 ≤ sizeZ j := by
  apply (target_succ_le hj).trans
  apply Nat.pow_le_pow_right (by decide)
  have := j_le_L j
  omega

theorem target_far {j : ℕ} (hj : 64 ≤ j) : 16 * (target j + 1) ≤ horizon j := by
  apply (Nat.mul_le_mul_left 16 (target_succ_le (show 0 < j by omega))).trans
  change 2^4 * 2^(6*j) ≤ 2^(8*j)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem depth_identity (j : ℕ) : (horizon j ^ 2)^depth j = sizeZ j := by
  unfold horizon depth sizeZ L
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

theorem cost_small {j : ℕ} (hj : 64 ≤ j) {b : Bans}
    (hb : ∀ p, (b p).card ≤ target j+1) :
    workload b (odds (horizon j)) ^ depth j ≤ (sizeZ j : ℝ) := by
  have h0 : 0 < j := by omega
  have hv : 0 < horizon j := pow_pos (by decide) _
  have hc : (odds (horizon j)).card ≤ 2 * horizon j := by
    have hh : (odds (horizon j)).card ≤ horizon j + 1 := by
      simpa [odds] using card_filter_le (range (horizon j+1)) (fun p => Nat.Prime p ∧ p ≠ 2)
    omega
  have he : 1 + 2 * (∑ p ∈ odds (horizon j), (b p).card) ≤ (horizon j)^2 := by
    have hs : (∑ p ∈ odds (horizon j), (b p).card) ≤ (2 * horizon j) * (target j+1) := by
      apply (sum_le_sum (s := odds (horizon j)) (fun p _ => hb p)).trans
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc
    have ha := target_far hj
    have ht := Nat.mul_le_mul_left (horizon j) ha
    rw [sq]
    nlinarith
  rw [← depth_identity j, Nat.cast_pow]
  apply pow_le_pow_left₀ (workload_pos _ _).le
  unfold workload
  exact_mod_cast he

end SignedSieve
