import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import SquarefreeSums.Risk

noncomputable section
open Finset
namespace SignedSieve

/-- The local factors compare pointwise. This also accounts for residues
for which the sign is zero. -/
theorem compare_products {ω : Coins} {s F : Finset ℕ} {b : Bans}
    (hb : ∀ p ∈ F, share ω s b p ≤ 1/2) :
    1 ≤ survival ω s b F * stretch ω s b F := by
  rw [survival, stretch, ← prod_mul_distrib]
  apply one_le_prod
  intro p hp
  have hn := share_nonneg ω s b p
  have he := mul_nonneg hn (sub_nonneg.mpr (hb p hp))
  linarith only [he]

theorem product_upper {ω : Coins} {s F : Finset ℕ} {b : Bans} {n : ℕ}
    (hs : ∑ p ∈ F, share ω s b p ≤ 128 * (n:ℝ)) :
    stretch ω s b F ≤ (2:ℝ)^(512*n) := by
  calc
    _ ≤ ∏ p ∈ F, Real.exp (2 * share ω s b p) := by
      apply prod_le_prod
      · intro p _
        linarith [share_nonneg ω s b p]
      · intro p _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ ≤ Real.exp (↑(256*n) * (1:ℝ)) := by
      rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hs]
    _ ≤ (4:ℝ)^(256*n) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = _ := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, show 2*(256*n) = 512*n by omega]

theorem margin_and_cut {z a c : ℝ} {k n : ℕ} (hz : 0 < z) (ha : 0 ≤ a)
    (hc : 1 ≤ c) (hp : 1 ≤ a*c) (h1 : c ≤ (2:ℝ)^(512*n))
    (h2 : (2:ℝ)^(512*n) ≤ z) (hk : 2 + 512*n + 512*n ≤ k) :
    1/z ≤ a ∧ (1/2:ℝ)^k * c ≤ a/4 := by
  have hc' : 0 < c := by linarith
  constructor
  · rw [div_le_iff₀ hz]
    exact hp.trans (mul_le_mul_of_nonneg_left (h1.trans h2) ha)
  · apply le_of_mul_le_mul_right _ hc'
    rw [div_pow, one_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply le_trans _ (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 4))
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4), one_mul, one_mul]
    calc
      _ = 4 * c * c := by ring
      _ ≤ 4 * (2:ℝ)^(512*n) * 2^(512*n) := by gcongr
      _ ≤ _ := by
        rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hk

/-- The hypotheses needed by the weighted sieve follow from the
size and history invariants alone, with the same sign table at every step. -/
theorem ready_at {j : ℕ} {ω : Coins} {D : Finset ℕ} (hj : 64 ≤ j)
    (hg : Good (active j) (sizeZ j) ω) (hh : History ω D) (hd : D.card ≤ target j) :
    Ready ω (active j) (banned ω D j) (sizeZ j) (horizon j) (target j+1) (depth j) := by
  have hj0 : 0 < j := by omega
  let F := odds (horizon j)
  let b := banned ω D j
  have hhalf : ∀ p ∈ F, share ω (active j) b p ≤ 1/2 :=
    fun p hp => rate_small hh hj hd (mem_odds.mp hp).2.1 (mem_odds.mp hp).2.2
  have hone : ∀ p ∈ F, share ω (active j) b p ≤ 1 :=
    fun p hp => (hhalf p hp).trans (by norm_num)
  have hu : stretch ω (active j) b F ≤ (2:ℝ)^(512*2^j) := by
    apply product_upper
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact cost_all hh hj hd
  have hZ : (2:ℝ)^(512 * 2^j) ≤ (sizeZ j : ℝ) := by
    have he : 512 * 2^j ≤ 32768 * L j := by have := pow_le_L hj0; omega
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hd' : 2 + 512*2^j + 512*2^j ≤ depth j := by
    unfold depth
    have hp : 0 < (2:ℕ)^j := by positivity
    omega
  have hz : 0 < (sizeZ j : ℝ) := by
    exact_mod_cast (show 0 < sizeZ j by have := Z_large hj; omega)
  have H := margin_and_cut hz (survival_bounds hone).1 (stretch_ge_one _ _ _ _)
    (compare_products hhalf) hu hZ hd'
  have hc : ∀ p, (b p).card ≤ target j+1 :=
    fun p => (banned_size ω D j p).trans (Nat.add_le_add_right hd 1)
  exact ⟨Z_large hj, Z_count hj0, active_subset j, hg, (show 0 < horizon j by unfold horizon; positivity),
    target_far hj, Z_target hj0, hc, fun _ hp _ hr => banned_range hp hr,
    hone, H.1, H.2, (depth_identity j).le, cost_small hj hc⟩

end SignedSieve
