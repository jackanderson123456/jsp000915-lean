import Mathlib.Order.Interval.Finset.Nat
import SquarefreeSums.Bounds

noncomputable section
open Finset
namespace SignedSieve

variable {ω : Coins} {P : Finset ℕ} {b : Bans} {Z U T k : ℕ}

def charge (ω : Coins) (P A : Finset ℕ) (b : Bans) (q : ℕ) : ℝ :=
  ∑ x ∈ A with x % (q^2) ∈ b q, weight ω P x

theorem charge_nonneg (ω : Coins) (P A : Finset ℕ) (b : Bans) (q : ℕ) :
    0 ≤ charge ω P A b q := sum_nonneg fun _ _ => weight_nonneg _ _ _

theorem charge_fibers (ω : Coins) (P A : Finset ℕ) (b : Bans) (q : ℕ) :
    charge ω P A b q =
      ∑ r ∈ b q, ∑ x ∈ A with x % (q^2) = r, weight ω P x := by
  simp only [charge, sum_filter]
  rw [sum_comm (s := b q)]
  simp

def base (b : Bans) (Z U : ℕ) := slice b (odds U) (Z^128) 4 1

theorem Ready.middle (h : Ready ω P b Z U T k) {q : ℕ}
    (hp : q.Prime) (hp2 : q ≠ 2) (hq : U < q) (hq' : q ≤ Z^4) :
    charge ω P (base b Z U) b q ≤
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
      rw [base, fiber_mass ω P b (odds U) (Z^128) co (by decide) (h.reps q hp.pos r hr),
        localWeight, if_neg hn', one_mul, erase_eq_of_notMem hn']
      apply he.trans
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, scaleMass]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.sizes q)) (by positivity)

theorem Ready.high (h : Ready ω P b Z U T k) {q : ℕ} (hq : 0 < q) :
    charge ω P (base b Z U) b q ≤
      (Z:ℝ) * (Z:ℝ) * ((Z:ℝ)^128 / (q:ℝ)^2 + 1) := by
  have hc : (2:ℝ)^P.card ≤ Z := by exact_mod_cast h.count
  rw [charge_fibers]
  calc
    _ ≤ ∑ _ ∈ b q, ((Z:ℝ)^128 / (q:ℝ)^2 + 1) * Z := by
      apply sum_le_sum
      intro r hr
      have hs : (base b Z U).filter (fun x => x % (q^2) = r) ⊆ row (Z^128) (q^2) r := by
        intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        exact mem_row.mpr ⟨(mem_row.mp (mem_slice.mp hx).1).1,he⟩
      have hr' := (abs_le.mp (card_row_bounds (X := Z^128) (pow_pos hq 2) (h.reps q hq r hr))).2
      rw [Nat.cast_pow, Nat.cast_pow] at hr'
      apply (sum_le_sum (s := (base b Z U).filter (fun x => x % (q^2) = r))
        (fun x _ => (weight_bound ω P x).trans hc)).trans
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (Nat.cast_le.mpr (card_le_card hs)).trans
      linarith only [hr']
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ (Z:ℝ) * (((Z:ℝ)^128 / (q:ℝ)^2 + 1) * Z) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((h.sizes _).trans h.total))
            (mul_nonneg (add_nonneg
              (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)) zero_le_one)
              (Nat.cast_nonneg _))
        _ = _ := by ring

theorem reciprocal_tail {v : ℕ} (hv : 0 < v) (A : Finset ℕ) (ha : ∀ q ∈ A, v < q) :
    ∑ q ∈ A, 1 / (q:ℝ)^2 ≤ 1 / (v:ℝ) := by
  have hie (u : ℕ) : ∑ q ∈ Ioc v (v+u), 1/(q:ℝ)^2 ≤
      1 / (v:ℝ) - 1 / ((v:ℝ)+u) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [← add_assoc, ← insert_Ioc_right_eq_Ioc_add_one (by omega : v ≤ v+u),
        sum_insert (by simp), Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
      have hh : 0 < (v:ℝ)+u := by positivity
      have hb : 1 / ((v:ℝ) + u + 1)^2 ≤
          1 / ((v:ℝ)+u) - 1 / ((v:ℝ)+u+1) := by
        field_simp
        linarith
      rw [← add_assoc (v:ℝ) (u:ℝ) 1]
      linarith only [ih,hb]
  obtain ⟨u,hu⟩ := exists_nat_subset_range A
  have hs : A ⊆ Ioc v (v+u) :=
    fun q hq => mem_Ioc.mpr ⟨ha q hq, by have := mem_range.mp (hu hq); omega⟩
  apply (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => 1 / (q:ℝ)^2) hs (fun _ _ _ => by positivity)).trans
  exact (hie u).trans (sub_le_self _ (by positivity))

def middlePrimes (U Z : ℕ) := (odds (Z^4)).filter (fun p => U < p)
def highRange (Z : ℕ) := Ioc (Z^4) (Z^65)

theorem Ready.middle_cost (h : Ready ω P b Z U T k) :
    (∑ q ∈ middlePrimes U Z, charge ω P (base b Z U) b q) ≤ scaleMass ω P b Z U / 8 := by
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

theorem Ready.high_cost (h : Ready ω P b Z U T k) :
    (∑ q ∈ highRange Z, charge ω P (base b Z U) b q) ≤
    (Z:ℝ)^126 + (Z:ℝ)^67 := by
  have hz : 0 < Z := by have := h.large; omega
  have hz' : 0 < (Z:ℝ) := by exact_mod_cast hz
  have hr := reciprocal_tail (pow_pos hz 4) (highRange Z) (fun q hq => (mem_Ioc.mp hq).1)
  rw [Nat.cast_pow] at hr
  have hc : ((highRange Z).card : ℝ) ≤ (Z:ℝ)^65 := by
    exact_mod_cast (show (highRange Z).card ≤ Z^65 by simp [highRange, Nat.card_Ioc])
  calc
    _ ≤ (∑ q ∈ highRange Z,
        (Z:ℝ)^130 * (1/(q:ℝ)^2)) + (Z:ℝ)^2 * (highRange Z).card := by
      rw [mul_comm ((Z:ℝ)^2), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      apply sum_le_sum
      intro q hq
      have hq' := lt_trans (pow_pos hz 4) (mem_Ioc.mp hq).1
      exact (h.high hq').trans (le_of_eq (by ring))
    _ ≤ (Z:ℝ)^130 * (1/(Z:ℝ)^4) + (Z:ℝ)^2 * (Z:ℝ)^65 := by
      rw [← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hr (pow_nonneg hz'.le _))
        (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    _ = _ := by field_simp

end SignedSieve
