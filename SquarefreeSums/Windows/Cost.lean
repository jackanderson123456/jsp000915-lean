import SquarefreeSums.Windows.Row

/-! Simultaneous control of the biases in a single prescribed window. -/

noncomputable section
open Finset
namespace SignedSieve.Windows

def Good (P : Finset ℕ) (Z X : ℕ) (ω : Coins) : Prop :=
  ∀ s ⊆ P, s.Nonempty → ∀ d, 0 < d → d < Z^12 → d.Coprime (period s) →
    ∀ a < d, |bias ω s Z X d a| ≤ (Z:ℝ)^80

open scoped Classical in
def loss (Z X : ℕ) (s : Finset ℕ) (d a : ℕ) (ω : Coins) : ℝ :=
  if s.Nonempty ∧ 0 < d ∧ d.Coprime (period s) then
    bias ω s Z X d a ^ 2 else 0

theorem loss_nonneg (Z X : ℕ) (s : Finset ℕ) (d a : ℕ) (ω : Coins) :
    0 ≤ loss Z X s d a ω := by
  unfold loss
  split <;> positivity

def totalLoss (P : Finset ℕ) (Z X : ℕ) (ω : Coins) : ℝ :=
  ∑ s ∈ P.powerset, ∑ d ∈ range (Z^12), ∑ a ∈ range (Z^12), loss Z X s d a ω

theorem totalLoss_nonneg (P : Finset ℕ) (Z X : ℕ) (ω : Coins) :
    0 ≤ totalLoss P Z X ω :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => loss_nonneg _ _ _ _ _ _

theorem good_of_loss {P : Finset ℕ} {Z X : ℕ} {ω : Coins}
    (h : totalLoss P Z X ω ≤ (Z : ℝ)^160) : Good P Z X ω := by
  intro s hs hn d hd hD co a ha
  have he : loss Z X s d a ω ≤ totalLoss P Z X ω := by
    apply le_trans _ (single_le_sum
      (fun t _ => sum_nonneg fun d _ => sum_nonneg fun a _ => loss_nonneg Z X t d a ω)
      (mem_powerset.mpr hs))
    apply le_trans _ (single_le_sum
      (fun d _ => sum_nonneg fun a _ => loss_nonneg Z X s d a ω) (mem_range.mpr hD))
    exact single_le_sum (fun a _ => loss_nonneg Z X s d a ω) (mem_range.mpr (ha.trans hD))
  rw [loss, if_pos ⟨hn,hd,co⟩] at he
  refine le_of_sq_le_sq ?_ (pow_nonneg (Nat.cast_nonneg Z) 80)
  rw [sq_abs, ← pow_mul]
  exact he.trans h

theorem totalLoss_bound {B : Finset (ℕ × ℕ)} {P : Finset ℕ} {Z X : ℕ}
    (hP : Primes P) (hb : box P ⊆ B) (hz : 2^P.card ≤ Z) (h4 : 4 ≤ Z) :
    (∑ σ : Sample B, totalLoss P Z X (readCoins σ)) ≤
    (Z : ℝ)^156 * Fintype.card (Sample B) := by
  let M := Fintype.card (Sample B)
  have hz' : (2:ℝ)^P.card ≤ Z := by exact_mod_cast hz
  have h1 (s : Finset ℕ) (hs : s ⊆ P) (d a : ℕ) :
      (∑ σ : Sample B, loss Z X s d a (readCoins σ)) ≤ (Z : ℝ)^131 * M := by
    by_cases hh : s.Nonempty ∧ 0 < d ∧ d.Coprime (period s)
    · simp only [loss, if_pos hh]
      apply (second_moment (hP.subset hs) hh.1 ((box_mono hs).trans hb)
        Z X d a hh.2.1 hh.2.2 h4).trans
      rw [show (Z:ℝ)^131 = (Z:ℝ)^130 * Z from pow_succ _ _]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card hs)).trans hz')
        (by positivity)) (by positivity)
    · simp only [loss, if_neg hh, sum_const_zero]
      positivity
  unfold totalLoss
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ P.powerset, ∑ _ ∈ range (Z^12), ∑ _ ∈ range (Z^12), (Z:ℝ)^131 * M := by
      refine sum_le_sum fun s hs => ?_
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun a _ => h1 s (mem_powerset.mp hs) d a
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, card_range, card_powerset, Nat.cast_pow,
        Nat.cast_ofNat]
      calc
        _ ≤ (Z:ℝ) * (Z^12 * (Z^12 * ((Z:ℝ)^131 * M))) :=
          mul_le_mul_of_nonneg_right hz' (by positivity)
        _ = _ := by unfold M; ring

end SignedSieve.Windows
