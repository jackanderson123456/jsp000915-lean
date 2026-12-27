import SquarefreeSums.Windows.Sieve
import SquarefreeSums.Avoid

/-! Small and large prime squares outside the truncated sieve. The largest tested prime square has base at most Z^124. -/

noncomputable section
open Finset
namespace SignedSieve.Windows

variable {ω : Coins} {P : Finset ℕ} {b : Bans} {Z X U T k : ℕ}

def base (b : Bans) (Z X U : ℕ) := slice b (odds U) Z X 4 1

theorem Ready.middle (h : Ready ω P b Z X U T k) {q : ℕ}
    (hp : q.Prime) (hp2 : q ≠ 2) (hq : U < q) (hq' : q ≤ Z^4) :
    charge ω P (base b Z X U) b q ≤
      (T:ℝ) * (2 * scaleMass ω P b Z U / (q:ℝ)^2) := by
  have hn : q ∉ odds U := fun he => hq.not_ge (mem_odds.mp he).1
  have hn' : q ∉ P := fun he => hn (h.active he)
  have hD : 4 * q^2 ≤ Z^9 := by
    calc
      _ ≤ Z * (Z^4)^2 := Nat.mul_le_mul (by have := h.large; omega)
        (Nat.pow_le_pow_left hq' 2)
      _ = Z^9 := by rw [← pow_mul, ← pow_succ']
  have co := four_co hp hp2
  have cf := Nat.Coprime.mul_left (four_co_odds U) (period_coprime (primes_odds U) hp hn)
  have hs : 0 ≤ scaleMass ω P b Z U := (by positivity : 0 ≤ (Z:ℝ)^127/4).trans h.benchmark
  rw [charge_fibers]
  calc
    _ ≤ ∑ _ ∈ b q, 2 * scaleMass ω P b Z U / (q:ℝ)^2 := by
      apply sum_le_sum
      intro r hr
      have hlt := joinRow_lt co (by decide) hp.pos 1 r
      have he := (h.estimate hlt hD cf).2
      rw [base, fiber_mass ω P b (odds U) Z X co (by decide) (h.reps q hp.pos r hr),
        localWeight, if_neg hn', one_mul, erase_eq_of_notMem hn']
      apply he.trans
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, scaleMass]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.sizes q)) (by positivity)

theorem Ready.high (h : Ready ω P b Z X U T k) {q : ℕ} (hq : 0 < q) :
    charge ω P (base b Z X U) b q ≤
      (Z:ℝ) * (Z:ℝ) * ((Z:ℝ)^128 / (q:ℝ)^2 + 2) := by
  have hc : (2:ℝ)^P.card ≤ Z := by exact_mod_cast h.count
  rw [charge_fibers]
  calc
    _ ≤ ∑ _ ∈ b q, ((Z:ℝ)^128 / (q:ℝ)^2 + 2) * Z := by
      apply sum_le_sum
      intro r hr
      have hs : (base b Z X U).filter (fun x => x % (q^2) = r) ⊆ row Z X (q^2) r := by
        intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        exact mem_row.mpr ⟨(mem_row.mp (mem_slice.mp hx).1).1,he⟩
      have hr' := (abs_le.mp (card_row_bounds (Z := Z) (X := X) (pow_pos hq 2) (h.reps q hq r hr))).2
      rw [Nat.cast_pow] at hr'
      apply (sum_le_sum (s := (base b Z X U).filter (fun x => x % (q^2) = r))
        (fun x _ => (weight_bound ω P x).trans hc)).trans
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (Nat.cast_le.mpr (card_le_card hs)).trans
      linarith only [hr']
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ (Z:ℝ) * (((Z:ℝ)^128 / (q:ℝ)^2 + 2) * Z) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((h.sizes _).trans h.total))
            (mul_nonneg (add_nonneg
              (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)) (by norm_num))
              (Nat.cast_nonneg _))
        _ = _ := by ring

theorem Ready.middle_cost (h : Ready ω P b Z X U T k) :
    (∑ q ∈ middlePrimes U Z, charge ω P (base b Z X U) b q) ≤ scaleMass ω P b Z U / 8 := by
  have hu : 0 < (U:ℝ) := by exact_mod_cast h.small
  have ht : (16:ℝ) * T ≤ U := by exact_mod_cast h.far
  have hs : 0 ≤ scaleMass ω P b Z U :=
    (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num)).trans h.benchmark
  have hsum := reciprocal_tail h.small (middlePrimes U Z) (fun q hq => (mem_filter.mp hq).2)
  calc
    _ ≤ ∑ q ∈ middlePrimes U Z, ((T:ℝ) * (2 * scaleMass ω P b Z U)) * (1 / (q:ℝ)^2) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq',hgt⟩ := mem_filter.mp hq
      obtain ⟨hle,hp,h2⟩ := mem_odds.mp hq'
      apply (h.middle hp h2 hgt hle).trans
      exact le_of_eq (by ring)
    _ ≤ (T:ℝ) * (2 * scaleMass ω P b Z U) * (1 / (U:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right ht hs]

def upperRange (Z : ℕ) := Ioc (Z^4) (Z^124)

theorem Ready.high_cost (h : Ready ω P b Z X U T k) :
    (∑ q ∈ upperRange Z, charge ω P (base b Z X U) b q) ≤
    (Z:ℝ)^126 + 2 * (Z:ℝ)^126 := by
  have hz : 0 < Z := by have := h.large; omega
  have hz' : 0 < (Z:ℝ) := by exact_mod_cast hz
  have hr := reciprocal_tail (pow_pos hz 4) (upperRange Z) (fun q hq => (mem_Ioc.mp hq).1)
  rw [Nat.cast_pow] at hr
  have hc : ((upperRange Z).card : ℝ) ≤ (Z:ℝ)^124 := by
    exact_mod_cast (show (upperRange Z).card ≤ Z^124 by simp [upperRange, Nat.card_Ioc])
  calc
    _ ≤ (∑ q ∈ upperRange Z,
        (Z:ℝ)^130 * (1/(q:ℝ)^2)) + (2*(Z:ℝ)^2) * (upperRange Z).card := by
      rw [mul_comm (2*(Z:ℝ)^2), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      apply sum_le_sum
      intro q hq
      have hq' := lt_trans (pow_pos hz 4) (mem_Ioc.mp hq).1
      exact (h.high hq').trans (le_of_eq (by ring))
    _ ≤ (Z:ℝ)^130 * (1/(Z:ℝ)^4) + (2*(Z:ℝ)^2) * (Z:ℝ)^124 := by
      rw [← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hr (pow_nonneg hz'.le _))
        (mul_le_mul_of_nonneg_left hc (by positivity))
    _ = _ := by field_simp

theorem exclusion_cost {ω : Coins} {P A D : Finset ℕ} {Z : ℕ}
    (hc : 2^P.card ≤ Z) (hD : D.card ≤ 2*Z^125) :
    (∑ x ∈ A, if x ∈ D then weight ω P x else 0) ≤ 2*(Z:ℝ)^126 := by
  rw [← sum_filter]
  have hm : (2:ℝ)^P.card ≤ Z := by exact_mod_cast hc
  apply (sum_le_sum (s := A.filter (· ∈ D)) (fun x _ => (weight_bound ω P x).trans hm)).trans
  rw [sum_const, nsmul_eq_mul]
  have hl : A.filter (· ∈ D) ⊆ D := fun x hx => (mem_filter.mp hx).2
  have g : ((A.filter (· ∈ D)).card:ℝ) ≤ 2*(Z:ℝ)^125 := by
    exact_mod_cast (card_le_card hl).trans hD
  exact (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg Z)).trans_eq (by ring)

private theorem room {z M : ℝ} (hz : 256 ≤ z) (hm : z^127 / 4 ≤ M) :
    2*z^126 + M/8 + (z^126 + 2*z^126) < M/2 := by
  have h0 : 0 < z := by linarith
  have hp := pow_pos h0 126
  have h4 := mul_le_mul_of_nonneg_right hz hp.le
  rw [pow_succ z 126] at hm
  linarith only [h4,hp,hm]

/-- Exclude squares up to the cutoff and allow a separate set of forbidden values.
The exceptional primality test at two is replaced by a residue modulo four. -/
theorem Ready.choose {ω : Coins} {P : Finset ℕ} {b : Bans} {Z X U T k : ℕ}
    (h : Ready ω P b Z X U T k) (D : Finset ℕ) (hD : D.card ≤ 2*Z^125) :
    ∃ x : ℕ, (X ≤ x ∧ x < X+Z^128) ∧ x % 4 = 1 ∧ x ∉ D ∧ 0 < weight ω P x ∧
      ∀ q ∈ odds (Z^124), x % (q^2) ∉ b q := by
  by_contra hbad
  let A := base b Z X U
  have hpoint (x : ℕ) (hx : x ∈ A) :
      weight ω P x ≤ (if x ∈ D then weight ω P x else 0) +
        (∑ i ∈ middlePrimes U Z, marked ω P b x i) +
          ∑ i ∈ upperRange Z, marked ω P b x i := by
    have hn (Q : Finset ℕ) : 0 ≤ ∑ i ∈ Q, marked ω P b x i :=
      sum_nonneg fun _ _ => marked_nonneg _ _ _ _ _
    by_cases hdx : x ∈ D
    · rw [if_pos hdx]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hn _)) (hn _)
    rw [if_neg hdx, zero_add]
    by_cases hw : 0 < weight ω P x
    · obtain ⟨hr,ht⟩ := mem_slice.mp hx
      obtain ⟨hlt,h4⟩ := mem_row.mp hr
      have hno : ¬ ∀ q ∈ odds (Z^124), x % (q^2) ∉ b q :=
        fun hv => hbad ⟨x,hlt,h4,hdx,hw,hv⟩
      push Not at hno
      obtain ⟨q,hq,hb⟩ := hno
      obtain ⟨hqz,hp,hp2⟩ := mem_odds.mp hq
      have hqu : U < q :=
        lt_of_not_ge (fun he => ht _ (mem_odds.mpr ⟨he,hp,hp2⟩) hb)
      by_cases hi : q ≤ Z^4
      · have hi' : q ∈ middlePrimes U Z :=
          mem_filter.mpr ⟨mem_odds.mpr ⟨hi,hp,hp2⟩,hqu⟩
        exact le_add_of_le_of_nonneg (marked_cost hi' hb) (hn _)
      · have hi' : q ∈ upperRange Z := mem_Ioc.mpr ⟨lt_of_not_ge hi,hqz⟩
        exact le_add_of_nonneg_of_le (hn _) (marked_cost hi' hb)
    · exact (le_of_not_gt hw).trans (add_nonneg (hn _) (hn _))
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib, sum_add_distrib, marked_sum, marked_sum] at hsum
  have hlt := room (show (256:ℝ) ≤ Z by exact_mod_cast h.large) h.benchmark
  exact (not_le.mpr hlt) (h.lower.trans
    (hsum.trans (add_le_add (add_le_add (exclusion_cost h.count hD) h.middle_cost) h.high_cost)))

end SignedSieve.Windows
