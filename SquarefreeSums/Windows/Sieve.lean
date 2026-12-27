import SquarefreeSums.Windows.Weights
import SquarefreeSums.Bounds

/-! The sieve in a window of length Z^128 at an arbitrary location. -/

noncomputable section
open Finset
namespace SignedSieve.Windows

theorem sieve_zero {P s F : Finset ℕ} {ω : Coins} {b : Bans} {Z X d a : ℕ}
    (hg : Good P Z X ω) (h4 : 4 ≤ Z) (hz : 2^P.card ≤ Z) (hs : s ⊆ P)
    (hb : ∀ p ∈ F, share ω s b p ≤ 1)
    (ha : a < d) (hD : d < Z^12) (co : d.Coprime (period s)) :
    |mass ω s b F Z X d a - (Z:ℝ)^128 / d * survival ω s b F| ≤
    (Z:ℝ)^128 / d * stretch ω s b F + (Z:ℝ)^81 := by
  have h1 := abs_le.mp (hg.row_bound h4 hz hs (Nat.zero_lt_of_lt ha) hD co ha)
  have hl := mass_nonneg ω s b F Z X d a
  have hu := mass_le_total ω s b F Z X d a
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
theorem sieve {P : Finset ℕ} {ω : Coins} {b : Bans} {Z X V : ℕ} (hP : Primes P)
    (hg : Good P Z X ω) (h4 : 4 ≤ Z) (hz : 2^P.card ≤ Z) (hv : 1 ≤ V)
    (F : Finset ℕ) (hF : Primes F) (hsize : ∀ p ∈ F, p^2 ≤ V)
    (hres : ∀ p ∈ F, ∀ r ∈ b p, r < p^2)
    (s : Finset ℕ) (hs : s ⊆ P) (hb : ∀ p ∈ F, share ω s b p ≤ 1)
    (d a k : ℕ) (ha : a < d) (hD : d * V^k < Z^12)
    (co : d.Coprime (period s)) (cf : d.Coprime (period F)) :
    |mass ω s b F Z X d a - (Z:ℝ)^128 / d * survival ω s b F| ≤
      (Z:ℝ)^128 / d * ((1/2:ℝ)^k * stretch ω s b F) + workload b F ^ k * (Z:ℝ)^81 := by
  induction F using Finset.induction_on generalizing s d a k with
  | empty =>
    have hD' := (Nat.le_mul_of_pos_right d (pow_pos hv k)).trans_lt hD
    have hh := hg.row_bound h4 hz hs (Nat.zero_lt_of_lt ha) hD' co ha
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
      exact sieve_zero hg h4 hz hs hb ha hD co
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
      let v := fun r => mass ω (s.erase p) b F Z X (d * p^2) (joinRow cp a r)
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
      rw [mass_split ω s b F Z X cp ha (hres p (mem_insert_self p F)),
        workload_insert b hn, survival, stretch, prod_insert hn, prod_insert hn]
      exact sub_error (b p) k (pow_nonneg (Nat.cast_nonneg Z) 81) (workload_pos b F).le
        (fun i _ => localWeight_bounds ω s p i) hmain hint

structure Ready (ω : Coins) (P : Finset ℕ) (b : Bans) (Z X U T k : ℕ) : Prop where
  large : 256 ≤ Z
  count : 2^P.card ≤ Z
  active : P ⊆ odds U
  good : Good P Z X ω
  small : 1 ≤ U
  far : 16*T ≤ U
  total : T ≤ Z
  sizes : ∀ p, (b p).card ≤ T
  reps : ∀ p, 0 < p → ∀ r ∈ b p, r < p^2
  localOk : ∀ p ∈ odds U, share ω P b p ≤ 1
  margin : 1 / (Z:ℝ) ≤ survival ω P b (odds U)
  cut : (1/2:ℝ)^k * stretch ω P b (odds U) ≤ survival ω P b (odds U) / 4
  depth : (U^2)^k ≤ Z
  budget : workload b (odds U) ^ k ≤ (Z:ℝ)

variable {ω : Coins} {P : Finset ℕ} {b : Bans} {Z X U T k : ℕ}

/-- Uniform two-sided bounds also hold on an extra prime-square fiber. -/
theorem Ready.estimate (h : Ready ω P b Z X U T k) {d a : ℕ}
    (ha : a < d) (hd : d ≤ Z^9) (co : d.Coprime (period (odds U))) :
    ((Z:ℝ)^128 / d * survival ω P b (odds U)) / 2 ≤
      mass ω P b (odds U) Z X d a ∧
    mass ω P b (odds U) Z X d a ≤
      2 * ((Z:ℝ)^128 / d * survival ω P b (odds U)) := by
  have hZ : 256 ≤ (Z:ℝ) := by exact_mod_cast h.large
  have h0 : (0:ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt ha
  have hd' : (d:ℝ) ≤ (Z:ℝ)^9 := by exact_mod_cast hd
  have hc : d * (U^2)^k < Z^12 := by
    calc
      _ ≤ Z^9 * Z := Nat.mul_le_mul hd h.depth
      _ = Z^10 := (pow_succ Z 9).symm
      _ < _ := Nat.pow_lt_pow_right (by have := h.large; omega) (by decide)
  have hi := sieve ((primes_odds U).subset h.active) h.good (by have := h.large; omega) h.count
    (one_le_pow₀ h.small (n := 2)) (odds U) (primes_odds U)
    (fun p hp => Nat.pow_le_pow_left (mem_odds.mp hp).1 2)
    (fun p hp => h.reps p (primes_odds U p hp).pos) P (Subset.refl _) h.localOk d a k ha hc
    (co_period_subset co h.active) co
  have hs := main_scale hZ h0 hd' h.margin
  have he := mul_le_mul_of_nonneg_right h.budget (pow_nonneg (Nat.cast_nonneg Z) 81)
  rw [← pow_succ', show 81+1 = (82:ℕ) from rfl] at he
  have hr := mul_le_mul_of_nonneg_left h.cut
    (div_nonneg (pow_nonneg (Nat.cast_nonneg Z) 128) h0.le)
  have hz82 := pow_nonneg (Nat.cast_nonneg (α := ℝ) Z) 82
  obtain ⟨h1,h2⟩ := abs_le.mp hi
  rw [← mul_div_assoc] at hr
  generalize (Z:ℝ)^128 / d = y at *
  constructor <;> linarith only [he, hr, hs, hz82, h1, h2]

theorem Ready.lower (h : Ready ω P b Z X U T k) :
    scaleMass ω P b Z U / 2 ≤ mass ω P b (odds U) Z X 4 1 := by
  have h4 : 4 ≤ Z^9 :=
    (show 4 ≤ Z by have := h.large; omega).trans
      (le_self_pow₀ (by have := h.large; omega) (by decide))
  simpa only [scaleMass, Nat.cast_ofNat] using
    (h.estimate (a := 1) (by decide) h4 (four_co_odds U)).1

theorem Ready.benchmark (h : Ready ω P b Z X U T k) :
    (Z:ℝ)^127 / 4 ≤ scaleMass ω P b Z U := by
  have hz : (0:ℝ) < Z := by exact_mod_cast (show (0:ℕ) < Z by have := h.large; omega)
  unfold scaleMass
  calc
    _ = (Z:ℝ)^128 / 4 * (1 / Z) := by rw [pow_succ (Z:ℝ) 127]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h.margin (div_nonneg (pow_nonneg hz.le _) (by norm_num))

end SignedSieve.Windows
