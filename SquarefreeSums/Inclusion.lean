import SquarefreeSums.Residues

noncomputable section
open Finset
namespace SignedSieve

/-! A truncated inclusion-exclusion argument. Descending through an
intersection consumes one unit of k. The error estimate is a generating
function bound, avoiding alternating binomial sums. -/

def survival (ω : Coins) (s : Finset ℕ) (b : Bans) (F : Finset ℕ) : ℝ :=
  ∏ p ∈ F, (1 - share ω s b p)

def stretch (ω : Coins) (s : Finset ℕ) (b : Bans) (F : Finset ℕ) : ℝ :=
  ∏ p ∈ F, (1 + 2 * share ω s b p)

def workload (b : Bans) (F : Finset ℕ) : ℝ :=
  1 + 2 * ∑ p ∈ F, ((b p).card : ℝ)

theorem workload_pos (b : Bans) (F : Finset ℕ) : 0 < workload b F := by
  unfold workload
  positivity

theorem survival_bounds {ω : Coins} {s : Finset ℕ} {b : Bans} {F : Finset ℕ}
    (hb : ∀ p ∈ F, share ω s b p ≤ 1) :
    0 ≤ survival ω s b F ∧ survival ω s b F ≤ 1 := by
  have hp (p : ℕ) (h : p ∈ F) := sub_nonneg.mpr (hb p h)
  exact ⟨prod_nonneg hp, prod_le_one hp (fun p _ => sub_le_self _ (share_nonneg _ _ _ _))⟩

theorem stretch_ge_one (ω : Coins) (s : Finset ℕ) (b : Bans) (F : Finset ℕ) :
    1 ≤ stretch ω s b F :=
  one_le_prod (fun p _ => by linarith [share_nonneg ω s b p])

theorem survival_erase {ω : Coins} {s F : Finset ℕ} {b : Bans} {p : ℕ} (hn : p ∉ F) :
    survival ω (s.erase p) b F = survival ω s b F := by
  refine prod_congr rfl fun q hq => ?_
  rw [share_erase (show q ≠ p from fun h => hn (h ▸ hq))]

theorem stretch_erase {ω : Coins} {s F : Finset ℕ} {b : Bans} {p : ℕ} (hn : p ∉ F) :
    stretch ω (s.erase p) b F = stretch ω s b F := by
  refine prod_congr rfl fun q hq => ?_
  rw [share_erase (show q ≠ p from fun h => hn (h ▸ hq))]

theorem workload_insert (b : Bans) {F : Finset ℕ} {p : ℕ} (hn : p ∉ F) :
    workload b (insert p F) = workload b F + 2 * (b p).card := by
  rw [workload, sum_insert hn, workload]
  ring

/-- Propagate the error bounds across a single excluded prime. -/
theorem sub_error {f m X H E U q : ℝ} {v w : ℕ → ℝ} (t : Finset ℕ)
    (k : ℕ) (he : 0 ≤ E) (hu : 0 ≤ U)
    (hw : ∀ i ∈ t, 0 ≤ w i ∧ w i ≤ 2)
    (hf : |f - X * m| ≤ X * ((1/2:ℝ)^(k+1) * H) + U^(k+1) * E)
    (hv : ∀ i ∈ t, |v i - X / q * m| ≤ X / q * ((1/2:ℝ)^k * H) + U^k * E) :
    |(f - ∑ i ∈ t, w i * v i) - X * ((1 - (∑ i ∈ t, w i) / q) * m)| ≤
    X * ((1/2:ℝ)^(k+1) * ((1 + 2 * ((∑ i ∈ t, w i) / q)) * H)) +
    (U + 2 * t.card)^(k+1) * E := by
  let W := ∑ i ∈ t, w i
  have hW : W ≤ 2 * (t.card : ℝ) := by
    have h := sum_le_sum (s := t) (fun i hi => (hw i hi).2)
    simpa [W, mul_comm] using h
  have hE : U^(k+1) * E + W * (U^k * E) ≤ (U + 2 * t.card)^(k+1) * E := by
    calc
      _ = (U+W) * U^k * E := by rw [pow_succ]; ring
      _ ≤ (U + 2 * t.card) * U^k * E := by gcongr
      _ ≤ (U + 2 * t.card) * (U + 2 * t.card)^k * E := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hsum : |∑ i ∈ t, w i * (v i - X / q * m)| ≤
      W * (X / q * ((1/2:ℝ)^k * H) + U^k * E) := by
    unfold W
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [abs_mul, abs_of_nonneg (hw i hi).1]
    exact mul_le_mul_of_nonneg_left (hv i hi) (hw i hi).1
  have heq : (f - ∑ i ∈ t, w i * v i) - X * ((1 - (∑ i ∈ t, w i) / q) * m) =
      (f - X * m) - ∑ i ∈ t, w i * (v i - X / q * m) := by
    simp_rw [mul_sub (w _) (v _) (X / q * m), sum_sub_distrib, ← sum_mul]
    ring
  rw [heq]
  apply (abs_sub _ _).trans
  apply (add_le_add hf hsum).trans
  have main : X * ((1/2:ℝ)^(k+1) * H) + W * (X / q * ((1/2:ℝ)^k * H)) =
      X * ((1/2:ℝ)^(k+1) * ((1 + 2 * ((∑ i ∈ t, w i) / q)) * H)) := by
    unfold W
    rw [pow_succ]
    ring
  linarith only [main, hE]

theorem period_erase_coprime {d p : ℕ} {s : Finset ℕ}
    (hs : Primes s) (hp : p.Prime) (co : d.Coprime (period s)) :
    (d * p^2).Coprime (period (s.erase p)) := by
  apply Nat.Coprime.mul_left
  · apply Nat.coprime_prod_right_iff.mpr
    exact fun q hq => Nat.coprime_prod_right_iff.mp co q (mem_of_mem_erase hq)
  · exact period_coprime (hs.subset (erase_subset _ _)) hp (notMem_erase _ _)

theorem sieve_zero {P s F : Finset ℕ} {ω : Coins} {b : Bans} {Z d a : ℕ}
    (hg : Good P Z ω) (hz : 2^P.card ≤ Z) (hs : s ⊆ P)
    (hb : ∀ p ∈ F, share ω s b p ≤ 1)
    (ha : a < d) (hD : d < Z^12) (co : d.Coprime (period s)) :
    |mass ω s b F (Z^128) d a - (Z:ℝ)^128 / d * survival ω s b F| ≤
    (Z:ℝ)^128 / d * stretch ω s b F + (Z:ℝ)^81 := by
  have h1 := abs_le.mp (hg.row_bound hz hs (Nat.zero_lt_of_lt ha) hD co ha)
  have hl := mass_nonneg ω s b F (Z^128) d a
  have hu := mass_le_total ω s b F (Z^128) d a
  have hq : 0 ≤ (Z:ℝ)^128 / d := by positivity
  have he := mul_le_mul_of_nonneg_left (stretch_ge_one ω s b F) hq
  obtain ⟨hn,hv⟩ := survival_bounds hb
  have hx := mul_le_mul_of_nonneg_left hv hq
  have hy := mul_nonneg hq hn
  have hZ : 0 ≤ (Z:ℝ)^81 := pow_nonneg (Nat.cast_nonneg Z) 81
  rw [abs_le]
  constructor <;> linarith

/-- A two-sided sieve estimate. Only rows of modulus at most d V^k
enter the calculation. The primes allowed in F satisfy p² ≤ V. -/
theorem sieve {P : Finset ℕ} {ω : Coins} {b : Bans} {Z V : ℕ} (hP : Primes P)
    (hg : Good P Z ω) (hz : 2^P.card ≤ Z) (hv : 1 ≤ V)
    (F : Finset ℕ) (hF : Primes F) (hsize : ∀ p ∈ F, p^2 ≤ V)
    (hres : ∀ p ∈ F, ∀ r ∈ b p, r < p^2)
    (s : Finset ℕ) (hs : s ⊆ P) (hb : ∀ p ∈ F, share ω s b p ≤ 1)
    (d a k : ℕ) (ha : a < d) (hD : d * V^k < Z^12)
    (co : d.Coprime (period s)) (cf : d.Coprime (period F)) :
    |mass ω s b F (Z^128) d a - (Z:ℝ)^128 / d * survival ω s b F| ≤
      (Z:ℝ)^128 / d * ((1/2:ℝ)^k * stretch ω s b F) + workload b F ^ k * (Z:ℝ)^81 := by
  induction F using Finset.induction_on generalizing s d a k with
  | empty =>
    have hD' := (Nat.le_mul_of_pos_right d (pow_pos hv k)).trans_lt hD
    have hh := hg.row_bound hz hs (Nat.zero_lt_of_lt ha) hD' co ha
    simp only [mass, slice, notMem_empty, false_implies, implies_true, filter_true,
      survival, stretch, workload, prod_empty, sum_empty, mul_zero, add_zero,
      one_pow, one_mul, mul_one]
    exact hh.trans (le_add_of_nonneg_left (mul_nonneg
      (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) k)))
  | @insert p F hn ih =>
    cases k with
    | zero =>
      rw [pow_zero, mul_one] at hD
      rw [pow_zero, pow_zero, one_mul, one_mul]
      exact sieve_zero hg hz hs hb ha hD co
    | succ k =>
      have h0 := Nat.zero_lt_of_lt ha
      have hp := hF p (mem_insert_self p F)
      have hF' := hF.subset (subset_insert p F)
      have hV (q : ℕ) (hq : q ∈ F) := hsize q (mem_insert_of_mem hq)
      have hR (q : ℕ) (hq : q ∈ F) := hres q (mem_insert_of_mem hq)
      have hB (q : ℕ) (hq : q ∈ F) := hb q (mem_insert_of_mem hq)
      rw [period, prod_insert hn] at cf
      obtain ⟨cp,cf'⟩ := Nat.coprime_mul_iff_right.mp cf
      have hmain := ih hF' hV hR s hs hB d a (k+1) ha hD co cf'
      have hd' : (d * p^2) * V^k < Z^12 := by
        rw [mul_assoc]
        rw [pow_succ', ← mul_assoc] at hD
        exact lt_of_le_of_lt (by rw [← mul_assoc]; gcongr; exact hsize p (mem_insert_self p F)) hD
      have hB' (q : ℕ) (hq : q ∈ F) : share ω (s.erase p) b q ≤ 1 := by
        rw [share_erase (show q ≠ p from fun h => hn (h ▸ hq))]
        exact hB q hq
      let v := fun r => mass ω (s.erase p) b F (Z^128) (d * p^2) (joinRow cp a r)
      have hint (r : ℕ) (_ : r ∈ b p) :
          |v r - ((Z:ℝ)^128 / d) / (p:ℝ)^2 * survival ω s b F| ≤
          ((Z:ℝ)^128 / d) / (p:ℝ)^2 * ((1/2:ℝ)^k * stretch ω s b F) +
            workload b F ^ k * (Z:ℝ)^81 := by
        have hh := ih hF' hV hR (s.erase p) ((erase_subset p s).trans hs) hB'
          (d*p^2) (joinRow cp a r) k (joinRow_lt cp h0 hp.pos a r) hd'
          (period_erase_coprime (hP.subset hs) hp co)
          (Nat.Coprime.mul_left cf' (period_coprime hF' hp hn))
        rw [survival_erase hn, stretch_erase hn, Nat.cast_mul, Nat.cast_pow,
          show (Z:ℝ)^128 / (d * (p:ℝ)^2) = ((Z:ℝ)^128 / d) / (p:ℝ)^2 by ring] at hh
        exact hh
      rw [mass_split ω s b F (Z^128) cp ha (hres p (mem_insert_self p F)),
        workload_insert b hn, survival, stretch, prod_insert hn, prod_insert hn]
      exact sub_error (b p) k (pow_nonneg (Nat.cast_nonneg Z) 81) (workload_pos b F).le
        (fun i _ => localWeight_bounds ω s p i) hmain hint

end SignedSieve
