import SquarefreeSums.Coins

noncomputable section
open Finset
namespace SignedSieve

def bias (ω : Coins) (s : Finset ℕ) (X d a : ℕ) : ℝ :=
  ∑ x ∈ row X d a, character ω s x

/-- Only a pair agreeing up to sign at every prime can correlate. -/
theorem summed_covariance {B : Finset (ℕ × ℕ)} {s : Finset ℕ} (hs : Primes s)
    (hb : box s ⊆ B) {d : ℕ} (co : d.Coprime (period s)) (R a x : ℕ)
    (hR : R < d * period s) :
    (∑ y ∈ row R d a, ∑ σ : Sample B,
      character (readCoins σ) s x * character (readCoins σ) s y) ≤
      (2:ℝ)^s.card * Fintype.card (Sample B) := by
  classical
  let f (y : ℕ) (σ : Sample B) := character (readCoins σ) s x * character (readCoins σ) s y
  calc
    _ = ∑ y ∈ (row R d a).filter (PairAgrees s x), ∑ σ : Sample B, f y σ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      split
      · rfl
      · exact covariance_zero hs hb (by assumption)
    _ ≤ ∑ _ ∈ (row R d a).filter (PairAgrees s x), ∑ _ : Sample B, (1 : ℝ) := by
      refine sum_le_sum fun y _ => sum_le_sum fun σ _ => ?_
      calc
        f y σ ≤ |f y σ| := le_abs_self _
        _ ≤ 1 := by
          unfold f
          rw [abs_mul]
          exact mul_le_one₀ (character_abs _ _ _) (abs_nonneg _) (character_abs _ _ _)
    _ ≤ _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast close_card hs co R a x hR

theorem second_moment {B : Finset (ℕ × ℕ)} {s : Finset ℕ} (hs : Primes s)
    (hne : s.Nonempty) (hb : box s ⊆ B) (X d a : ℕ)
    (hd : 0 < d) (co : d.Coprime (period s)) :
    (∑ σ : Sample B, bias (readCoins σ) s X d a ^ 2) ≤
    (X : ℝ) * 2 ^ s.card * Fintype.card (Sample B) := by
  let R := X % (d * period s)
  have hR : R < d * period s := Nat.mod_lt _ (mul_pos hd (period_pos hs))
  have he (σ : Sample B) : bias (readCoins σ) s X d a ^ 2 =
      ∑ x ∈ row R d a, ∑ y ∈ row R d a,
        character (readCoins σ) s x * character (readCoins σ) s y := by
    rw [bias, row_character_remainder _ hs hne X d a hd co, sq, sum_mul]
    simp_rw [mul_sum]
    rfl
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ row R d a, (2:ℝ)^s.card * Fintype.card (Sample B) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact summed_covariance hs hb co R a x hR
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_row_le R d a).trans (Nat.mod_le _ _)

def Good (P : Finset ℕ) (Z : ℕ) (ω : Coins) : Prop :=
  ∀ s ⊆ P, s.Nonempty → ∀ d, 0 < d → d < Z^12 → d.Coprime (period s) →
    ∀ a < d, |bias ω s (Z^128) d a| ≤ (Z:ℝ)^80

open scoped Classical in
def loss (Z : ℕ) (s : Finset ℕ) (d a : ℕ) (ω : Coins) : ℝ :=
  if s.Nonempty ∧ 0 < d ∧ d.Coprime (period s) then
    bias ω s (Z^128) d a ^ 2 else 0

theorem loss_nonneg (Z : ℕ) (s : Finset ℕ) (d a : ℕ) (ω : Coins) :
    0 ≤ loss Z s d a ω := by
  unfold loss
  split <;> positivity

def totalLoss (P : Finset ℕ) (Z : ℕ) (ω : Coins) : ℝ :=
  ∑ s ∈ P.powerset, ∑ d ∈ range (Z^12), ∑ a ∈ range (Z^12), loss Z s d a ω

theorem totalLoss_nonneg (P : Finset ℕ) (Z : ℕ) (ω : Coins) :
    0 ≤ totalLoss P Z ω :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => loss_nonneg _ _ _ _ _

theorem good_of_loss {P : Finset ℕ} {Z : ℕ} {ω : Coins}
    (h : totalLoss P Z ω ≤ (Z : ℝ)^160) : Good P Z ω := by
  intro s hs hn d hd hD co a ha
  have he : loss Z s d a ω ≤ totalLoss P Z ω := by
    apply le_trans _ (single_le_sum
      (fun t _ => sum_nonneg fun d _ => sum_nonneg fun a _ => loss_nonneg Z t d a ω)
      (mem_powerset.mpr hs))
    apply le_trans _ (single_le_sum
      (fun d _ => sum_nonneg fun a _ => loss_nonneg Z s d a ω) (mem_range.mpr hD))
    exact single_le_sum (fun a _ => loss_nonneg Z s d a ω) (mem_range.mpr (ha.trans hD))
  rw [loss, if_pos ⟨hn,hd,co⟩] at he
  refine le_of_sq_le_sq ?_ (pow_nonneg (Nat.cast_nonneg Z) 80)
  rw [sq_abs, ← pow_mul]
  exact he.trans h

theorem box_mono {s P : Finset ℕ} (hs : s ⊆ P) : box s ⊆ box P := by
  intro x hx
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨p,hs hp,h⟩

theorem totalLoss_bound {B : Finset (ℕ × ℕ)} {P : Finset ℕ} {Z : ℕ}
    (hP : Primes P) (hb : box P ⊆ B) (hz : 2^P.card ≤ Z) :
    (∑ σ : Sample B, totalLoss P Z (readCoins σ)) ≤
    (Z : ℝ)^154 * Fintype.card (Sample B) := by
  let M := Fintype.card (Sample B)
  have hz' : (2:ℝ)^P.card ≤ Z := by exact_mod_cast hz
  have h1 (s : Finset ℕ) (hs : s ⊆ P) (d a : ℕ) :
      (∑ σ : Sample B, loss Z s d a (readCoins σ)) ≤ (Z : ℝ)^129 * M := by
    by_cases hh : s.Nonempty ∧ 0 < d ∧ d.Coprime (period s)
    · simp only [loss, if_pos hh]
      apply (second_moment (hP.subset hs) hh.1 ((box_mono hs).trans hb)
        (Z^128) d a hh.2.1 hh.2.2).trans
      rw [Nat.cast_pow, show (Z:ℝ)^129 = (Z:ℝ)^128 * Z from pow_succ _ _]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card hs)).trans hz')
        (by positivity)) (by positivity)
    · simp only [loss, if_neg hh, sum_const_zero]
      positivity
  unfold totalLoss
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ P.powerset, ∑ _ ∈ range (Z^12), ∑ _ ∈ range (Z^12), (Z:ℝ)^129 * M := by
      refine sum_le_sum fun s hs => ?_
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun a _ => h1 s (mem_powerset.mp hs) d a
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, card_range, card_powerset, Nat.cast_pow,
        Nat.cast_ofNat]
      calc
        _ ≤ (Z:ℝ) * (Z^12 * (Z^12 * ((Z:ℝ)^129 * M))) :=
          mul_le_mul_of_nonneg_right hz' (by positivity)
        _ = _ := by unfold M; ring

end SignedSieve
