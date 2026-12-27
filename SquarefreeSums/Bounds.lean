import SquarefreeSums.Inclusion

noncomputable section
open Finset
namespace SignedSieve

/-- Only odd primes need be tested, since we take the row 1 modulo 4. -/
def odds (U : ℕ) := (range (U+1)).filter (fun p => Nat.Prime p ∧ p ≠ 2)

@[simp] theorem mem_odds {U p : ℕ} : p ∈ odds U ↔ p ≤ U ∧ Nat.Prime p ∧ p ≠ 2 := by
  simp [odds]

theorem odds_mono {U V : ℕ} (h : U ≤ V) : odds U ⊆ odds V := by
  intro p hp
  obtain ⟨h1,h2⟩ := mem_odds.mp hp
  exact mem_odds.mpr ⟨h1.trans h,h2⟩

theorem primes_odds (U : ℕ) : Primes (odds U) := fun _ hp => (mem_odds.mp hp).2.1

theorem four_co {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) : Nat.Coprime 4 (p^2) :=
  ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)).pow 2 2

theorem four_co_odds (U : ℕ) : Nat.Coprime 4 (period (odds U)) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  exact four_co ((mem_odds.mp hp).2.1) ((mem_odds.mp hp).2.2)

theorem co_period_subset {d : ℕ} {S T : Finset ℕ} (h : d.Coprime (period T))
    (hs : S ⊆ T) : d.Coprime (period S) := by
  apply Nat.coprime_prod_right_iff.mpr
  exact fun p hp => Nat.coprime_prod_right_iff.mp h p (hs hp)

structure Ready (ω : Coins) (P : Finset ℕ) (b : Bans) (Z U T k : ℕ) : Prop where
  large : 256 ≤ Z
  count : 2^P.card ≤ Z
  active : P ⊆ odds U
  good : Good P Z ω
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

variable {ω : Coins} {P : Finset ℕ} {b : Bans} {Z U T k : ℕ}

theorem main_scale {z d s : ℝ} (hz : 256 ≤ z) (hd : 0 < d) (hd' : d ≤ z^9)
    (hs : 1/z ≤ s) :
    z^82 ≤ (z^128 / d * s) / 4 := by
  have hz1 : 1 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hz4 : 4 ≤ z^36 :=
    (show (4:ℝ) ≤ z by linarith).trans (le_self_pow₀ hz1 (by decide))
  have hmul := mul_le_mul_of_nonneg_right hz4 (pow_nonneg hz0.le 82)
  calc
    z^82 ≤ (z^128 / z^9 * (1 / z)) / 4 := by
      rw [show z^128 / z^9 * (1 / z) = z^36 * z^82 by field_simp]
      linarith only [hmul]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg hz0.le _) hd hd') hs
        (by positivity) (by positivity)

/-- Uniform two-sided bounds also hold on an extra prime-square fiber. -/
theorem Ready.estimate (h : Ready ω P b Z U T k) {d a : ℕ}
    (ha : a < d) (hd : d ≤ Z^9) (co : d.Coprime (period (odds U))) :
    ((Z:ℝ)^128 / d * survival ω P b (odds U)) / 2 ≤
      mass ω P b (odds U) (Z^128) d a ∧
    mass ω P b (odds U) (Z^128) d a ≤
      2 * ((Z:ℝ)^128 / d * survival ω P b (odds U)) := by
  have hZ : 256 ≤ (Z:ℝ) := by exact_mod_cast h.large
  have h0 : (0:ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt ha
  have hd' : (d:ℝ) ≤ (Z:ℝ)^9 := by exact_mod_cast hd
  have hc : d * (U^2)^k < Z^12 := by
    calc
      _ ≤ Z^9 * Z := Nat.mul_le_mul hd h.depth
      _ = Z^10 := (pow_succ Z 9).symm
      _ < _ := Nat.pow_lt_pow_right (by have := h.large; omega) (by decide)
  have hi := sieve ((primes_odds U).subset h.active) h.good h.count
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

def scaleMass (ω : Coins) (P : Finset ℕ) (b : Bans) (Z U : ℕ) :=
  (Z:ℝ)^128 / 4 * survival ω P b (odds U)

theorem Ready.lower (h : Ready ω P b Z U T k) :
    scaleMass ω P b Z U / 2 ≤ mass ω P b (odds U) (Z^128) 4 1 := by
  have h4 : 4 ≤ Z^9 :=
    (show 4 ≤ Z by have := h.large; omega).trans
      (le_self_pow₀ (by have := h.large; omega) (by decide))
  simpa only [scaleMass, Nat.cast_ofNat] using
    (h.estimate (a := 1) (by decide) h4 (four_co_odds U)).1

theorem Ready.benchmark (h : Ready ω P b Z U T k) :
    (Z:ℝ)^127 / 4 ≤ scaleMass ω P b Z U := by
  have hz : (0:ℝ) < Z := by exact_mod_cast (show (0:ℕ) < Z by have := h.large; omega)
  unfold scaleMass
  calc
    _ = (Z:ℝ)^128 / 4 * (1 / Z) := by rw [pow_succ (Z:ℝ) 127]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h.margin (div_nonneg (pow_nonneg hz.le _) (by norm_num))

end SignedSieve
