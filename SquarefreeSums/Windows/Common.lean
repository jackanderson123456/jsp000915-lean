import SquarefreeSums.Windows.Cost
import SquarefreeSums.Selection

/-! A common sign table for an arbitrary list of windows. The summable cost depends only on the window index. -/

noncomputable section
open Finset
namespace SignedSieve.Windows

def toll (j : ℕ) : ℝ := 1 / ((j:ℝ)+1) - 1 / ((j:ℝ)+2)

theorem toll_id (j : ℕ) : toll j = 1 / (((j:ℝ)+1)*((j:ℝ)+2)) := by
  unfold toll
  field_simp
  ring

theorem cost_bound {B : Finset (ℕ × ℕ)} {P : Finset ℕ} {Z X j : ℕ}
    (hP : Primes P) (hb : box P ⊆ B) (hz : 2^P.card ≤ Z)
    (hj : j+4 ≤ Z) :
    (∑ σ : Sample B, totalLoss P Z X (readCoins σ) / (Z:ℝ)^160) ≤
      toll j * Fintype.card (Sample B) := by
  have z : 4 ≤ Z := by omega
  have hZ : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have h1 : (j:ℝ)+1 ≤ Z := by exact_mod_cast (show j+1 ≤ Z by omega)
  have h2 : (j:ℝ)+2 ≤ Z := by exact_mod_cast (show j+2 ≤ Z by omega)
  have lim : ((j:ℝ)+1)*((j:ℝ)+2) ≤ (Z:ℝ)^4 := by
    exact (mul_le_mul h1 h2 (by positivity) hZ.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Z by omega)) (by decide))
  rw [← sum_div, div_le_iff₀ (pow_pos hZ _)]
  refine (totalLoss_bound (X := X) hP hb hz z).trans ?_
  rw [toll_id]
  calc
    _ = (1 / (((j:ℝ)+1)*((j:ℝ)+2)) * Fintype.card (Sample B)) *
        (Z^156 * (((j:ℝ)+1)*((j:ℝ)+2))) := by field_simp
    _ ≤ _ := by
      rw [show (Z:ℝ)^160 = Z^156 * (Z:ℝ)^4 by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lim (by positivity)) (by positivity)

theorem cost_budget (s : Finset ℕ) : (∑ j ∈ s, toll j) ≤ 1 := by
  have he (k : ℕ) : ∑ j ∈ range k, toll j = 1 - 1 / ((k:ℝ)+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, toll, Nat.cast_succ]
      rw [show (k:ℝ)+1+1 = k+2 by ring]
      ring
  let k := s.sup id + 1
  have hs : s ⊆ range k := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply (sum_le_sum_of_subset_of_nonneg (f := toll) hs (fun i _ _ => by rw [toll_id]; positivity)).trans
  rw [he]
  exact sub_le_self _ (by positivity)

theorem good_closed {P : Finset ℕ} (hP : Primes P) (Z X : ℕ) :
    IsClosed {ω : Coins | Good P Z X ω} := by
  let B := box P
  let r : Coins → Sample B := fun ω k => ω k.val
  have hr : Continuous r := continuous_pi fun k => continuous_apply k.val
  have he (ω : Coins) (s : Finset ℕ) (hs : s ⊆ P) (d a : ℕ) :
      bias (readCoins (r ω)) s Z X d a = bias ω s Z X d a := by
    refine sum_congr rfl fun x _ => prod_congr rfl fun p hp => ?_
    have hk : key p x ∈ B := key_mem_box (hP p (hs hp)).pos (hs hp) x
    simp only [bitSign, readCoins, dif_pos hk, r]
  have hs : {ω : Coins | Good P Z X ω} = r ⁻¹' {σ : Sample B | Good P Z X (readCoins σ)} := by
    ext ω
    change Good P Z X ω ↔ Good P Z X (readCoins (r ω))
    constructor
    · intro h s hm hn d hd hD hco a ha
      rw [he ω s hm]
      exact h s hm hn d hd hD hco a ha
    · intro h s hm hn d hd hD hco a ha
      rw [← he ω s hm]
      exact h s hm hn d hd hD hco a ha
  rw [hs]
  exact (isClosed_discrete _).preimage hr

theorem simultaneous_signs (P : ℕ → Finset ℕ) (Z X : ℕ → ℕ)
    (hp : ∀ j, Primes (P j)) (hz : ∀ j, 2^(P j).card ≤ Z j)
    (hj : ∀ j, j+4 ≤ Z j) : ∃ ω : Coins, ∀ j, Good (P j) (Z j) (X j) ω := by
  let T := fun j => {ω : Coins | Good (P j) (Z j) (X j) ω}
  suffices (⋂ j, T j).Nonempty by
    obtain ⟨ω,h⟩ := this
    exact ⟨ω,Set.mem_iInter.mp h⟩
  refine CompactSpace.iInter_nonempty (fun j => good_closed (hp j) (Z j) (X j)) ?_
  intro s
  let B := s.biUnion (fun j => box (P j))
  let g := fun j (σ : Sample B) =>
    totalLoss (P j) (Z j) (X j) (readCoins σ) / (Z j : ℝ)^160
  have hs : (∑ σ : Sample B, ∑ j ∈ s, g j σ) ≤ ∑ _ : Sample B, (1 : ℝ) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ s, toll j * Fintype.card (Sample B) := by
        refine sum_le_sum fun j hm => cost_bound (hp j) ?_ (hz j) (hj j)
        exact fun _ hx => mem_biUnion.mpr ⟨j,hm,hx⟩
      _ ≤ _ := by
        rw [← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one]
        exact (mul_le_mul_of_nonneg_right (cost_budget s) (Nat.cast_nonneg _)).trans
          (le_of_eq (one_mul _))
  obtain ⟨σ,_,hσ⟩ := exists_le_of_sum_le univ_nonempty hs
  refine ⟨readCoins σ, Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hjs => ?_⟩
  have hpz : 0 < (Z j : ℝ) := by
    exact_mod_cast (show 0 < Z j by have := hj j; omega)
  have hg (i : ℕ) (_ : i ∈ s) : 0 ≤ g i σ :=
    div_nonneg (totalLoss_nonneg _ _ _ _) (by positivity)
  apply good_of_loss
  have hle := (single_le_sum hg hjs).trans hσ
  exact (div_le_one (pow_pos hpz _)).mp hle

end SignedSieve.Windows
