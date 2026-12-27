import SquarefreeSums.Moment
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! We choose a single table of signs for all scales. Compactness is used
only to unify finite experiments, each on a finite uniform sample space. -/

noncomputable section
open Finset
namespace SignedSieve

theorem cost_bound {B : Finset (ℕ × ℕ)} {P : Finset ℕ} {Z j : ℕ}
    (hP : Primes P) (hb : box P ⊆ B) (hz : 2^P.card ≤ Z)
    (hj : 2^(j+1) ≤ Z) :
    (∑ σ : Sample B, totalLoss P Z (readCoins σ) / (Z:ℝ)^160) ≤
      (1 / 2 : ℝ)^(j+1) * Fintype.card (Sample B) := by
  have hZ : 0 < (Z:ℝ) := by exact_mod_cast (pow_pos (by decide : (0:ℕ) < 2) (j+1)).trans_le hj
  have h1 : (2:ℝ)^(j+1) ≤ Z := by exact_mod_cast hj
  have h2 : (2:ℝ)^(j+1) ≤ (Z:ℝ)^6 :=
    h1.trans (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) |>.trans h1)
      (by decide : (6:ℕ) ≠ 0))
  rw [← sum_div, div_le_iff₀ (pow_pos hZ _)]
  refine (totalLoss_bound hP hb hz).trans ?_
  have he : (Z:ℝ)^160 = Z^154 * (Z:ℝ)^6 := by ring
  rw [he]
  calc
    _ = ((1/2:ℝ)^(j+1) * Fintype.card (Sample B)) * (Z^154 * (2:ℝ)^(j+1)) := by
      rw [div_pow, one_pow]
      field_simp
    _ ≤ _ := by gcongr

theorem cost_budget (s : Finset ℕ) : (∑ j ∈ s, (1/2:ℝ)^(j+1)) ≤ 1 := by
  have he (k : ℕ) : (∑ j ∈ range k, (1/2:ℝ)^(j+1)) = 1 - (1/2:ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  let k := s.sup id + 1
  have hs : s ⊆ range k := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
  rw [he]
  exact sub_le_self _ (by positivity)

theorem good_closed {P : Finset ℕ} (hP : Primes P) (Z : ℕ) :
    IsClosed {ω : Coins | Good P Z ω} := by
  let B := box P
  let r : Coins → Sample B := fun ω k => ω k.val
  have hr : Continuous r := continuous_pi fun k => continuous_apply k.val
  have he (ω : Coins) (s : Finset ℕ) (hs : s ⊆ P) (X d a : ℕ) :
      bias (readCoins (r ω)) s X d a = bias ω s X d a := by
    refine sum_congr rfl fun x _ => prod_congr rfl fun p hp => ?_
    have hk : key p x ∈ B := key_mem_box (hP p (hs hp)).pos (hs hp) x
    simp only [bitSign, readCoins, dif_pos hk, r]
  have hs : {ω : Coins | Good P Z ω} = r ⁻¹' {σ : Sample B | Good P Z (readCoins σ)} := by
    ext ω
    change Good P Z ω ↔ Good P Z (readCoins (r ω))
    constructor
    · intro h s hm hn d hd hD hco a ha
      rw [he ω s hm]
      exact h s hm hn d hd hD hco a ha
    · intro h s hm hn d hd hD hco a ha
      rw [← he ω s hm]
      exact h s hm hn d hd hD hco a ha
  rw [hs]
  exact (isClosed_discrete _).preimage hr

theorem simultaneous_signs (P : ℕ → Finset ℕ) (Z : ℕ → ℕ)
    (hp : ∀ j, Primes (P j)) (hz : ∀ j, 2^(P j).card ≤ Z j)
    (hj : ∀ j, 2^(j+1) ≤ Z j) : ∃ ω : Coins, ∀ j, Good (P j) (Z j) ω := by
  let T := fun j => {ω : Coins | Good (P j) (Z j) ω}
  suffices (⋂ j, T j).Nonempty by
    obtain ⟨ω,h⟩ := this
    exact ⟨ω,Set.mem_iInter.mp h⟩
  refine CompactSpace.iInter_nonempty (fun j => good_closed (hp j) (Z j)) ?_
  intro s
  let B := s.biUnion (fun j => box (P j))
  let g := fun j (σ : Sample B) =>
    totalLoss (P j) (Z j) (readCoins σ) / (Z j : ℝ)^160
  have hs : (∑ σ : Sample B, ∑ j ∈ s, g j σ) ≤ ∑ _ : Sample B, (1 : ℝ) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ s, (1/2:ℝ)^(j+1) * Fintype.card (Sample B) := by
        refine sum_le_sum fun j hm => cost_bound (hp j) ?_ (hz j) (hj j)
        exact fun _ hx => mem_biUnion.mpr ⟨j,hm,hx⟩
      _ ≤ _ := by
        rw [← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one]
        exact (mul_le_mul_of_nonneg_right (cost_budget s) (Nat.cast_nonneg _)).trans
          (le_of_eq (one_mul _))
  obtain ⟨σ,_,hσ⟩ := exists_le_of_sum_le univ_nonempty hs
  refine ⟨readCoins σ, Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hjs => ?_⟩
  have hpz : 0 < (Z j : ℝ) := by
    exact_mod_cast (pow_pos (by decide : (0:ℕ) < 2) (j+1)).trans_le (hj j)
  have hg (i : ℕ) (_ : i ∈ s) : 0 ≤ g i σ :=
    div_nonneg (totalLoss_nonneg _ _ _) (by positivity)
  apply good_of_loss
  have hle := (single_le_sum hg hjs).trans hσ
  exact (div_le_one (pow_pos hpz _)).mp hle

end SignedSieve
