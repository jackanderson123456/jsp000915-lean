import SquarefreeSums.Windows.Many

/-! An unconditional quantitative realization of all the orders simultaneously.
Use disjoint windows at each scale and keep the original explicit constants. -/

noncomputable section
open Finset Real
namespace SignedSieve.Windows

def spanAt (j : ℕ) := (sizeZ j)^129

theorem sizeZ_mono : Monotone sizeZ := fun _ _ h =>
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _ (L_mono h))

theorem spanAt_mono : Monotone spanAt := fun _ _ h => Nat.pow_le_pow_left (sizeZ_mono h) _

theorem le_spanAt (j : ℕ) : j ≤ spanAt j :=
  (le_sizeX j).trans (Nat.pow_le_pow_right (by unfold sizeZ; positivity) (by decide : 128 ≤ 129))

structure Dense (a : ℕ → ℕ) : Prop where
  strict : StrictMono a
  positive : ∀ i, 0 < a i
  counts : ∀ j, 64 ≤ j → ∀ n, n < target j → a n < spanAt j

theorem log_span {j x : ℕ} (hj : 0 < j) (hx : 0 < x) (hs : x < spanAt (j+1)) :
    log (x:ℝ) < 2^24 * (L j : ℝ) := by
  have hcast : (x:ℝ) < (spanAt (j+1) : ℝ) := Nat.cast_lt.mpr hs
  have he := log_lt_log (Nat.cast_pos.mpr hx : (0:ℝ) < x) hcast
  apply he.trans_le
  rw [spanAt, sizeZ, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_pow,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  have hl : (L (j+1) : ℝ) ≤ 4 * (L j : ℝ) := by exact_mod_cast L_step hj
  have hh : (L (j+1) : ℝ) * log 2 ≤ (L (j+1) : ℝ) * (3/4) :=
    (mul_le_mul_of_nonneg_left (log_two_lt_d9.le.trans (by norm_num : (0.6931471808:ℝ) ≤ 3/4))
      (Nat.cast_nonneg _))
  linarith only [hl,hh]

theorem Dense.growth {a : ℕ → ℕ} (h : Dense a) {n : ℕ} (hn : target 64 ≤ n) :
    (a n : ℝ) < exp (2^26 * √((n:ℝ) / log n)) := by
  obtain ⟨j,hj,hlo,hhi⟩ := cut_at target_mono le_target hn
  apply (log_lt_iff_lt_exp (Nat.cast_pos.mpr (h.positive n))).mp
  have he := log_span (show 0 < j by omega) (h.positive n) (h.counts (j+1) (by omega) n hhi)
  linarith only [he, L_index hj hlo hhi]

theorem loglog_span {j x : ℕ} (hj : 64 ≤ j) (hx : 1 < x) (hs : x < spanAt (j+1)) :
    log (log (x:ℝ)) ≤ 3 * (j:ℝ) := by
  have hp : 0 < log (x:ℝ) := log_pos (by exact_mod_cast hx)
  have h1 := log_span (show 0 < j by omega) (Nat.zero_lt_of_lt hx) hs
  have h2 : (2:ℝ)^24 * (L j : ℝ) ≤ (2:ℝ)^(3*j) := by
    apply (mul_le_mul_of_nonneg_left
      (show (L j : ℝ) ≤ 2^(2*j) by exact_mod_cast L_le j) (by positivity : (0:ℝ) ≤ 2^24)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (log_le_log hp (h1.le.trans h2)).trans
  rw [log_pow, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) (log_two_lt_d9.le.trans (by norm_num))

theorem Dense.count_at {a : ℕ → ℕ} (h : Dense a) {j x : ℕ}
    (hj : 64 ≤ j) (hx : spanAt j ≤ x) : target j ≤ below a x := by
  classical
  let A := (range (target j)).image a
  have hc : A.card = target j :=
    (card_image_of_injective _ h.strict.injective).trans (card_range _)
  rw [← hc, below]
  refine card_le_card fun y hy => ?_
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_range.mpr ((h.counts j hj n (mem_range.mp hn)).trans_le hx),n,rfl⟩

theorem Dense.uniform {a : ℕ → ℕ} (h : Dense a) {x : ℕ} (hx : spanAt 64 ≤ x) :
    (log (x:ℝ))^2 * log (log x) ≤ 2^50 * (below a x : ℝ) := by
  obtain ⟨j,hj,hlo,hhi⟩ := cut_at spanAt_mono le_spanAt hx
  have ht : 1 < x := lt_of_lt_of_le (by decide : 1 < 64) ((le_spanAt 64).trans hx)
  have hlog : 0 < log (x:ℝ) := log_pos (by exact_mod_cast ht)
  have h1 := log_span (show 0 < j by omega) (Nat.zero_lt_of_lt ht) hhi
  have h2 := loglog_span hj ht hhi
  have hc : (j:ℝ) * (L j : ℝ)^2 ≤ below a x := by exact_mod_cast h.count_at hj hlo
  apply (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog.le h1.le 2)
    (by positivity : (0:ℝ) ≤ 3 * j)).trans
  linarith only [hc, show (0:ℝ) ≤ below a x from Nat.cast_nonneg _]

theorem Dense.subexponential {a : ℕ → ℕ} (h : Dense a) (c : ℝ) (hc : 1 < c) :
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

theorem stage_exists (n : ℕ) : ∃ j : ℕ, 64 ≤ j ∧ n < target j :=
  ⟨n+64,by omega,lt_of_lt_of_le (by omega) (le_target (n+64))⟩

def stage (n : ℕ) := Nat.find (stage_exists n)

theorem stage_spec (n : ℕ) : 64 ≤ stage n ∧ n < target (stage n) :=
  Nat.find_spec (stage_exists n)

theorem stage_mono : Monotone stage := by
  intro n m h
  exact Nat.find_min' (stage_exists n) ⟨(stage_spec m).1,h.trans_lt (stage_spec m).2⟩

end SignedSieve.Windows

open SignedSieve SignedSieve.Windows

set_option exponentiation.threshold 512 in
/-- Uniform density, growth, all pair sums squarefree and uniqueness of
bounded multiset sums on explicit tails, all for the same sequence. -/
theorem squarefree_sums_quantitative_all_orders :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ i, 0 < a i ∧ a i % 4 = 1 ∧ Squarefree (a i)) ∧
      (∀ i j, Squarefree (a i + a j)) ∧
      (∀ n : ℕ, 2^146 ≤ n →
        (a n : ℝ) < exp (2^26 * √((n:ℝ) / log n))) ∧
      (∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
        (log (x:ℝ))^2 * log (log x) ≤ 2^50 * (below a x : ℝ)) ∧
      (∀ c : ℝ, 1 < c → ∃ N : ℕ, ∀ n ≥ N, (a n : ℝ) < c^n) ∧
      (∀ i N : ℕ, (i ≤ 64 ∨ target i ≤ N) → ∀ s t : Multiset ℕ,
        s.card ≤ 2^i → t.card ≤ 2^i → (∀ r ∈ s, N ≤ r) → (∀ r ∈ t, N ≤ r) →
        (s.map a).sum = (t.map a).sum → s = t) := by
  let z (n : ℕ) := sizeZ (stage n)
  let x (n : ℕ) := n*(z n)^128
  have hz (n : ℕ) : Room n (z n) :=
    ⟨stage n,(stage_spec n).1,(stage_spec n).2,le_rfl⟩
  have hdis (n : ℕ) : x n + (z n)^128 ≤ x (n+1) := by
    unfold x
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (sizeZ_mono (stage_mono (Nat.le_succ _))) _)
  have hbound (n : ℕ) : x n + (z n)^128 ≤ spanAt (stage n) := by
    have h := enough (stage_spec n).1 (stage_spec n).2 (le_refl (z n))
    unfold x spanAt
    rw [← Nat.succ_mul,pow_succ' _ 128]
    exact Nat.mul_le_mul_right _ (show n+1 ≤ z n by omega)
  have hhigh (n : ℕ) : x n + (z n)^128 ≤ (z n)^367 :=
    (hbound n).trans (Nat.pow_le_pow_right (by unfold sizeZ; positivity) (by decide : 129 ≤ 367))
  obtain ⟨a,h⟩ := pick hz hdis hhigh (fun n D => dangers D (2^(stage n)))
    (fun n _ hd => danger_budget (stage_spec n).1 (stage_spec n).2 le_rfl hd)
  have pos (n : ℕ) : 0 < a n := by have := h.parity n; omega
  have dense : Dense a := by
    refine ⟨h.strict,pos,?_⟩
    intro j hj n hn
    have le : stage n ≤ j := Nat.find_min' (stage_exists n) ⟨hj,hn⟩
    exact (h.hits n).2.trans_le ((hbound n).trans (spanAt_mono le))
  have h64 : target 64 = 2^146 := by norm_num [target,L]
  refine ⟨a,h.strict,?_,h.sums,?_,⟨spanAt 64,?_⟩,dense.subexponential,?_⟩
  · exact fun i => ⟨pos i,h.parity i,fun q hq => h.sums i i q (dvd_add hq hq)⟩
  · exact fun _ hn => dense.growth (h64.symm ▸ hn)
  · exact fun _ hx => dense.uniform hx
  intro i N hN
  apply unique_tail (b := fun n => 2^(stage n)) h.avoids
  intro n hn
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rcases hN with hN|hN
  · exact hN.trans (stage_spec n).1
  · exact le_of_not_ge (fun e => (stage_spec n).2.not_ge ((target_mono e).trans (hN.trans hn)))
