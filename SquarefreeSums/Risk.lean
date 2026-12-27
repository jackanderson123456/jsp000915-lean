import SquarefreeSums.History

noncomputable section
open Finset
namespace SignedSieve

/-! At every stage the total mass of the excluded residue classes is
O(2^j), even though there are j (j 2^j)^2 chosen terms. -/

def rate (ω : Coins) (D : Finset ℕ) (j p : ℕ) :=
  share ω (active j) (banned ω D j) p

variable {ω : Coins} {D : Finset ℕ} {j p : ℕ}

theorem rate_nn (ω : Coins) (D : Finset ℕ) (j p : ℕ) : 0 ≤ rate ω D j p :=
  share_nonneg _ _ _ _

theorem rate_small (h : History ω D) (hj : 64 ≤ j) (hd : D.card ≤ target j)
    (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    rate ω D j p ≤ 1/2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h9 : 9 ≤ p^2 := Nat.pow_le_pow_left hp3 2
  have hh : 4 * (banned ω D j p).card ≤ p^2 := by
    by_cases hy : p ≤ Y j
    · have he := h.fraction hp hp2
      have hc := banned_active hy ω D
      omega
    · have ht : 64 * target j ≤ p^2 :=
        (Nat.mul_le_mul_right _ hj).trans
          ((Y_sq j).symm.le.trans (Nat.pow_le_pow_left (le_of_not_ge hy) 2))
      have he := banned_size ω D j p
      omega
  have hcast : 4 * ((banned ω D j p).card : ℝ) ≤ (p:ℝ)^2 := by exact_mod_cast hh
  apply (share_bound ω (active j) (banned ω D j) p).trans
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hp.pos) 2)]
  linarith

theorem rate_mid (h : History ω D) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hj : 2^j ≤ p) (hy : p ≤ Y j) :
    (j:ℝ) * rate ω D j p ≤ 12 := by
  have h1 := h.log_fraction hp hp2 hj
  have hjp : j ≤ p^2 :=
    (Nat.lt_two_pow_self.le.trans hj).trans (Nat.le_self_pow (by decide) p)
  have h2 : j * (banned ω D j p).card ≤ 6 * p^2 := by
    have hc := Nat.mul_le_mul_left j (banned_active hy ω D)
    rw [mul_add, mul_one] at hc
    omega
  have hc : (j:ℝ) * (banned ω D j p).card ≤ 6 * (p:ℝ)^2 := by exact_mod_cast h2
  apply (mul_le_mul_of_nonneg_left (share_bound ω (active j) (banned ω D j) p)
    (Nat.cast_nonneg j)).trans
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hp.pos) 2)]
  linarith

theorem rate_high (hj : 0 < j) (hd : D.card ≤ target j) (p : ℕ) :
    rate ω D j p ≤ 4 * (target j : ℝ) * (1 / (p:ℝ)^2) := by
  have hc : (banned ω D j p).card ≤ 2 * target j := by
    have := banned_size ω D j p
    have := target_pos hj
    omega
  have hq : ((banned ω D j p).card : ℝ) ≤ 2 * (target j : ℝ) := by exact_mod_cast hc
  apply (share_bound ω (active j) (banned ω D j) p).trans
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by linarith only [hq]) (sq_nonneg _)

theorem cost_active (h : History ω D) (hj : 64 ≤ j) (hd : D.card ≤ target j)
    (S : Finset ℕ) (hs : S ⊆ active j) :
    ∑ p ∈ S, rate ω D j p ≤ 37 * (2:ℝ)^j := by
  let A := S.filter (fun p => p < 2^j)
  let B := S.filter (fun p => ¬ p < 2^j)
  have hj0 : 0 < j := by omega
  have h1 : ∑ p ∈ A, rate ω D j p ≤ (2:ℝ)^j := by
    calc
      _ ≤ ∑ _ ∈ A, (1:ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,hpr,hne⟩ := mem_odds.mp (hs (mem_filter.mp hp).1)
        exact (rate_small h hj hd hpr hne).trans (by norm_num)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast small_card (S := S) j
  have h2 : ∑ p ∈ B, rate ω D j p ≤ 36 * (2:ℝ)^j := by
    have hi : B ⊆ active j := (filter_subset _ _).trans hs
    have hc : B.card ≤ 3 * (j * 2^j) := (card_le_card hi).trans (active_card hj0)
    have hc' : (B.card : ℝ) ≤ 3 * ((j:ℝ) * 2^j) := by exact_mod_cast hc
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hj0 : 0 < (j:ℝ))
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ B, (12:ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hl,hpr,hne⟩ := mem_odds.mp (hi hp)
        exact rate_mid h hpr hne (le_of_not_gt (mem_filter.mp hp).2) hl
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; linarith only [hc']
  rw [← sum_filter_add_sum_filter_not S (fun p => p < 2^j)]
  change (∑ p ∈ A, rate ω D j p) + (∑ p ∈ B, rate ω D j p) ≤ _
  linarith only [h1,h2]

theorem cost_inactive (hj : 0 < j) (hd : D.card ≤ target j)
    (S : Finset ℕ) (hs : Primes S) (hl : ∀ p ∈ S, Y j < p) :
    ∑ p ∈ S, rate ω D j p ≤ 32 * (2:ℝ)^j := by
  have h1 := prime_sum (pow_le_Y hj) S hs hl
  have he : (target j : ℝ) = (j:ℝ) * Y j * (2:ℝ)^j := by
    simp only [target, Y, L, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  apply (sum_le_sum (s := S) (fun p _ => rate_high (ω := ω) hj hd p)).trans
  rw [← mul_sum, he]
  linarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2:ℝ)^j)]

theorem cost_all (h : History ω D) (hj : 64 ≤ j) (hd : D.card ≤ target j) :
    ∑ p ∈ odds (horizon j), rate ω D j p ≤ 128 * (2:ℝ)^j := by
  let F := odds (horizon j)
  have ha : F.filter (fun p => p ≤ Y j) ⊆ active j := by
    intro p hp
    exact mem_odds.mpr ⟨(mem_filter.mp hp).2, (mem_odds.mp (mem_filter.mp hp).1).2⟩
  have he := cost_active h hj hd _ ha
  have ht := cost_inactive (ω := ω) (show 0 < j by omega) hd
    (F.filter (fun p => ¬p ≤ Y j)) ((primes_odds _).subset (filter_subset _ _))
    (fun p hp => lt_of_not_ge (mem_filter.mp hp).2)
  rw [← sum_filter_add_sum_filter_not F (fun p => p ≤ Y j)]
  linarith only [he,ht,show 0 ≤ (2:ℝ)^j by positivity]

end SignedSieve
