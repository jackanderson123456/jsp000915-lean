import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SquarefreeSums.Infinite

noncomputable section
open Finset
namespace SignedSieve

/-! Conversion from the discrete stages to the uniform index and
counting estimates. We index from zero and count strictly below X. -/

open Real

theorem cut_at {f : ℕ → ℕ} (hf : Monotone f) (hbig : ∀ n, n ≤ f n)
    {x : ℕ} (hx : f 64 ≤ x) :
    ∃ j : ℕ, 64 ≤ j ∧ f j ≤ x ∧ x < f (j+1) := by
  have he : ∃ n, x < f n := ⟨x+1, lt_of_lt_of_le (by omega) (hbig (x+1))⟩
  have hv := Nat.find_spec he
  have h0 : 64 < Nat.find he := by
    by_contra! h
    exact hv.not_ge ((hf h).trans hx)
  refine ⟨Nat.find he - 1,by omega,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min he (by omega))
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)]

theorem le_sizeX (n : ℕ) : n ≤ sizeX n := by
  by_cases h : n = 0
  · rw [h]; exact Nat.zero_le _
  have hh := (Nat.lt_two_pow_self (n := n+1)).le.trans (Z_grows (Nat.pos_of_ne_zero h))
  exact ((Nat.le_succ n).trans hh).trans (Nat.le_self_pow (by decide) _)

theorem L_step {j : ℕ} (hj : 0 < j) : L (j+1) ≤ 4 * L j := by
  unfold L
  rw [pow_succ]
  have he := Nat.mul_le_mul_right (2^j) (show j+1 ≤ 2*j by omega)
  nlinarith only [he]

theorem log_scale {j x : ℕ} (hj : 0 < j) (hx : 0 < x) (hs : x < sizeX (j+1)) :
    log (x:ℝ) < 2^24 * (L j : ℝ) := by
  have hcast : (x:ℝ) < (sizeX (j+1) : ℝ) := Nat.cast_lt.mpr hs
  have he := log_lt_log (Nat.cast_pos.mpr hx : (0:ℝ) < x) hcast
  apply he.trans_le
  rw [sizeX, sizeZ, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_pow,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  have hl : (L (j+1) : ℝ) ≤ 4 * (L j : ℝ) := by exact_mod_cast L_step hj
  have hh : (L (j+1) : ℝ) * log 2 ≤ (L (j+1) : ℝ) :=
    (mul_le_mul_of_nonneg_left (log_two_lt_d9.le.trans (by norm_num : (0.6931471808:ℝ) ≤ 1))
      (Nat.cast_nonneg _)).trans (mul_one _).le
  linarith only [hl,hh]

theorem log_target {j n : ℕ} (hj : 0 < j) (hn : 0 < n) (ht : n < target (j+1)) :
    log (n:ℝ) ≤ 10 * (j:ℝ) := by
  have he : (n:ℝ) < (2:ℝ)^(5*(j+1)) := by exact_mod_cast ht.trans_le (target_le _)
  apply (log_lt_log (Nat.cast_pos.mpr hn) he).le.trans
  rw [log_pow]
  have hl : (↑(5 * (j+1)) : ℝ) ≤ 10 * (j:ℝ) := by
    exact_mod_cast (show 5*(j+1) ≤ 10*j by omega)
  have h1 : log 2 ≤ 1 := log_two_lt_d9.le.trans (by norm_num)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h1).trans hl

theorem L_index {j n : ℕ} (hj : 64 ≤ j) (ht : target j ≤ n) (ht' : n < target (j+1)) :
    (L j : ℝ) ≤ 4 * √((n:ℝ) / log n) := by
  have hn : 1 < n := by have := le_target j; omega
  have hl := log_target (by omega : 0 < j) (Nat.zero_lt_of_lt hn) ht'
  have hp : 0 < log (n:ℝ) := log_pos (by exact_mod_cast hn)
  have hc : (j:ℝ) * (L j : ℝ)^2 ≤ n := by exact_mod_cast ht
  have hb := mul_le_mul_of_nonneg_left hl (sq_nonneg (L j : ℝ))
  rw [mul_comm 4, ← div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  apply le_sqrt_of_sq_le
  rw [le_div_iff₀ hp]
  linarith only [hc,hb,show (0:ℝ) ≤ n from Nat.cast_nonneg n]

theorem Blocks.growth {a : ℕ → ℕ} (h : Blocks a) {n : ℕ} (hn : target 64 ≤ n) :
    (a n : ℝ) < exp (2^26 * √((n:ℝ) / log n)) := by
  obtain ⟨j,hj,hlo,hhi⟩ := cut_at target_mono le_target hn
  apply (log_lt_iff_lt_exp (Nat.cast_pos.mpr (h.positive n))).mp
  have he := log_scale (show 0 < j by omega) (h.positive n) (h.counts (j+1) (by omega) n hhi)
  linarith only [he, L_index hj hlo hhi]

theorem loglog_scale {j x : ℕ} (hj : 64 ≤ j) (hx : 1 < x) (hs : x < sizeX (j+1)) :
    log (log (x:ℝ)) ≤ 3 * (j:ℝ) := by
  have hp : 0 < log (x:ℝ) := log_pos (by exact_mod_cast hx)
  have h1 := log_scale (show 0 < j by omega) (Nat.zero_lt_of_lt hx) hs
  have h2 : (2:ℝ)^24 * (L j : ℝ) ≤ (2:ℝ)^(3*j) := by
    apply (mul_le_mul_of_nonneg_left
      (show (L j : ℝ) ≤ 2^(2*j) by exact_mod_cast L_le j) (by positivity : (0:ℝ) ≤ 2^24)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (log_le_log hp (h1.le.trans h2)).trans
  rw [log_pow, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) (log_two_lt_d9.le.trans (by norm_num))

open scoped Classical in
def below (a : ℕ → ℕ) (x : ℕ) : ℕ :=
  ((range x).filter fun t => t ∈ Set.range a).card

theorem Blocks.count_at {a : ℕ → ℕ} (h : Blocks a) {j x : ℕ}
    (hj : 64 ≤ j) (hx : sizeX j ≤ x) : target j ≤ below a x := by
  classical
  let A := (range (target j)).image a
  have hc : A.card = target j :=
    (card_image_of_injective _ h.strict.injective).trans (card_range _)
  rw [← hc, below]
  refine card_le_card fun y hy => ?_
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_range.mpr ((h.counts j hj n (mem_range.mp hn)).trans_le hx),n,rfl⟩

theorem Blocks.uniform {a : ℕ → ℕ} (h : Blocks a) {x : ℕ} (hx : sizeX 64 ≤ x) :
    (log (x:ℝ))^2 * log (log x) ≤ 2^50 * (below a x : ℝ) := by
  obtain ⟨j,hj,hlo,hhi⟩ := cut_at sizeX_mono le_sizeX hx
  have ht : 1 < x := lt_of_lt_of_le (by decide : 1 < 64) ((le_sizeX 64).trans hx)
  have hlog : 0 < log (x:ℝ) := log_pos (by exact_mod_cast ht)
  have h1 := log_scale (show 0 < j by omega) (Nat.zero_lt_of_lt ht) hhi
  have h2 := loglog_scale hj ht hhi
  have hc : (j:ℝ) * (L j : ℝ)^2 ≤ below a x := by exact_mod_cast h.count_at hj hlo
  apply (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog.le h1.le 2)
    (by positivity : (0:ℝ) ≤ 3 * j)).trans
  linarith only [hc, show (0:ℝ) ≤ below a x from Nat.cast_nonneg _]

theorem Blocks.subexponential {a : ℕ → ℕ} (h : Blocks a) (c : ℝ) (hc : 1 < c) :
    ∃ N : ℕ, ∀ n ≥ N, (a n : ℝ) < c^n := by
  have hl := log_pos hc
  obtain ⟨N,hN⟩ := exists_nat_gt (((2:ℝ)^26 / log c)^2)
  refine ⟨max (target 64) (max N 3), ?_⟩
  intro n hn
  obtain ⟨hn0,hn1⟩ := max_le_iff.mp hn
  obtain ⟨hn2,hn3⟩ := max_le_iff.mp hn1
  have hn3' : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hn' : (0:ℝ) < n := by linarith
  have hnl : 1 ≤ log (n:ℝ) := by
    rw [← Real.exp_le_exp, Real.exp_log hn']
    exact exp_one_lt_three.le.trans hn3'
  have hs : √((n:ℝ)/log n) ≤ √(n:ℝ) :=
    Real.sqrt_le_sqrt (div_le_self hn'.le hnl)
  have hnc : (2:ℝ)^26 / log c ≤ √(n:ℝ) :=
    Real.le_sqrt_of_sq_le (hN.le.trans (Nat.cast_le.mpr hn2))
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp hnc)
    (Real.sqrt_nonneg (n:ℝ))
  rw [mul_right_comm (√(n:ℝ)) (log c), Real.mul_self_sqrt hn'.le] at hh
  apply (h.growth hn0).trans_le
  rw [← Real.exp_log (pow_pos (zero_lt_one.trans hc) n), log_pow]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^26)).trans hh)

end SignedSieve
