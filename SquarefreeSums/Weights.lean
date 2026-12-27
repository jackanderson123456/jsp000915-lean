import SquarefreeSums.Moment

noncomputable section
open Finset
namespace SignedSieve

/-! Local nonnegative weights kill opposite residues once both points are active. -/

def weight (ω : Coins) (s : Finset ℕ) (x : ℕ) : ℝ :=
  ∏ p ∈ s, (1 + bitSign ω p x)

def localWeight (ω : Coins) (s : Finset ℕ) (p x : ℕ) : ℝ :=
  if p ∈ s then 1 + bitSign ω p x else 1

theorem localWeight_bounds (ω : Coins) (s : Finset ℕ) (p x : ℕ) :
    0 ≤ localWeight ω s p x ∧ localWeight ω s p x ≤ 2 := by
  have hv := abs_le.mp (bitSign_abs ω p x)
  unfold localWeight
  split <;> constructor <;> linarith

theorem weight_nonneg (ω : Coins) (s : Finset ℕ) (x : ℕ) : 0 ≤ weight ω s x :=
  prod_nonneg fun p _ => by linarith [(abs_le.mp (bitSign_abs ω p x)).1]

theorem weight_bound (ω : Coins) (s : Finset ℕ) (x : ℕ) : weight ω s x ≤ (2:ℝ)^s.card := by
  rw [← prod_const]
  apply prod_le_prod
  · intro p _
    linarith [(abs_le.mp (bitSign_abs ω p x)).1]
  · intro p _
    linarith [(abs_le.mp (bitSign_abs ω p x)).2]

theorem weight_erase (ω : Coins) (s : Finset ℕ) (p x : ℕ) :
    weight ω s x = localWeight ω s p x * weight ω (s.erase p) x := by
  by_cases hp : p ∈ s
  · rw [localWeight, if_pos hp]
    exact (mul_prod_erase s (fun p => 1 + bitSign ω p x) hp).symm
  · rw [localWeight, if_neg hp, one_mul, erase_eq_of_notMem hp]

theorem aligned {ω : Coins} {s : Finset ℕ} {x p : ℕ} (hw : 0 < weight ω s x)
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : p ∈ s) (hx : ¬p^2 ∣ x) :
    bitSign ω p x = 1 := by
  have hl := (localWeight_bounds ω s p x).1
  apply bitSign_full hp hp2 hx
  rw [weight_erase ω s p] at hw
  rw [localWeight, if_pos hm] at hw hl
  exact lt_of_le_of_ne hl fun he => by rw [← he, zero_mul] at hw; exact lt_irrefl _ hw

theorem compatible {ω : Coins} {x y p : ℕ} (hp : p.Prime)
    (hx : bitSign ω p x = 1) (hy : bitSign ω p y = 1) :
    ¬ p^2 ∣ x + y := by
  intro h
  have he := (dvd_add_iff (pow_pos hp.pos 2) x y).mp h
  have hc := congrArg (bitSign ω p) he
  rw [bitSign_mod, bitSign_neg ω hp.pos, hx, hy] at hc
  norm_num at hc

theorem weight_expansion (ω : Coins) (s : Finset ℕ) (X d a : ℕ) :
    ∑ x ∈ row X d a, weight ω s x = ∑ t ∈ s.powerset, bias ω t X d a := by
  simp only [weight, prod_one_add, bias, character]
  exact sum_comm

theorem Good.row_bound {P : Finset ℕ} {Z : ℕ} {ω : Coins}
    (h : Good P Z ω) (hz : 2^P.card ≤ Z) {s : Finset ℕ} (hs : s ⊆ P)
    {d a : ℕ} (hd : 0 < d) (hD : d < Z^12) (co : d.Coprime (period s))
    (ha : a < d) :
    |(∑ x ∈ row (Z^128) d a, weight ω s x) - (Z:ℝ)^128/d| ≤ (Z:ℝ)^81 := by
  have hZ : (1:ℝ) ≤ Z := by
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := P.card)).trans hz
  have he : |bias ω ∅ (Z^128) d a - (Z:ℝ)^128/d| ≤ 1 := by
    have hv := card_row_bounds (X := Z^128) hd ha
    rw [Nat.cast_pow] at hv
    simpa only [bias, character, prod_empty, sum_const, nsmul_eq_mul, mul_one] using hv
  have hmem : (∅ : Finset ℕ) ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  let g (t : Finset ℕ) := if t = ∅ then (Z:ℝ)^128/d else 0
  have hg : ∑ t ∈ s.powerset, g t = (Z:ℝ)^128/d := by simp [g, hmem]
  rw [weight_expansion, ← hg, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ s.powerset, (Z:ℝ)^80 := by
      refine sum_le_sum fun t ht => ?_
      by_cases hn : t = ∅
      · subst t
        simp only [g, if_true]
        exact he.trans (one_le_pow₀ hZ)
      · have hts := mem_powerset.mp ht
        have hc : d.Coprime (period t) := by
          apply Nat.coprime_prod_right_iff.mpr
          exact fun p hp => Nat.coprime_prod_right_iff.mp co p (hts hp)
        simp only [g, if_neg hn, sub_zero]
        exact h t (hts.trans hs) (nonempty_iff_ne_empty.mpr hn) d hd hD hc a ha
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, pow_succ (Z:ℝ) 80, mul_comm ((Z:ℝ)^80)]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card hs)).trans hz)
        (by positivity)

end SignedSieve
