import Mathlib.Data.Nat.Nth
import SquarefreeSums.Selection
import SquarefreeSums.Extension

noncomputable section
open Finset
namespace SignedSieve

/-! Neither the sign table nor the prefixes are chosen again for a larger
scale. The limit set is enumerated in increasing order only at the end. -/

structure Blocks (a : ℕ → ℕ) : Prop where
  strict : StrictMono a
  positive : ∀ i, 0 < a i
  congr : ∀ i, a i % 4 = 1
  sums : ∀ i k, Squarefree (a i + a k)
  counts : ∀ j, 64 ≤ j → ∀ n, n < target j → a n < sizeX j

theorem table_exists : ∃ ω : Coins, ∀ n : ℕ, Good (active (n+64)) (sizeZ (n+64)) ω := by
  apply simultaneous_signs
  · exact fun n => active_primes (n+64)
  · exact fun _ => Z_count (by omega)
  · intro n
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ n+64+1 by omega)).trans
      (Z_grows (by omega))

theorem chain_exists :
    ∃ ω : Coins, ∃ D : ℕ → Finset ℕ, Monotone D ∧
      ∀ n, Valid ω (n+64) (D n) ∧ (D n).card = target (n+64) := by
  obtain ⟨ω,hω⟩ := table_exists
  let X := fun n : ℕ => {D : Finset ℕ // Valid ω (n+64) D ∧ D.card = target (n+64)}
  obtain ⟨E,_,hv,hc⟩ := (valid_empty ω (0+64)).fill (by decide) (hω 0) (by simp)
  let x0 : X 0 := ⟨E,hv,hc⟩
  have hg (n : ℕ) (u : X n) : ∃ v : X (n+1), u.val ⊆ v.val := by
    have hle : n+64 ≤ n+1+64 := by omega
    obtain ⟨F,hu,hv',hc'⟩ := (u.property.1.mono hle).fill (by omega) (hω (n+1))
      (u.property.2.le.trans (target_mono hle))
    exact ⟨⟨F,hv',hc'⟩,hu⟩
  let step : ∀ n : ℕ, X n → X (n+1) := fun n u => Classical.choose (hg n u)
  let y : ∀ n : ℕ, X n := Nat.rec (motive := X) x0 step
  let D := fun n => (y n).val
  have hd (n : ℕ) : D n ≤ D (n+1) := Classical.choose_spec (hg n (y n))
  exact ⟨ω,D,monotone_nat_of_le_succ hd, fun n => (y n).property⟩

theorem le_target (n : ℕ) : n ≤ target n := by
  by_cases hn : n = 0
  · rw [hn]; exact Nat.zero_le _
  exact Nat.le_mul_of_pos_right _ (pow_pos ((Nat.pos_of_ne_zero hn).trans_le (j_le_L n)) _)

theorem blocks_exist : ∃ a : ℕ → ℕ, Blocks a := by
  classical
  obtain ⟨ω,D,hmono,h⟩ := chain_exists
  let A : ℕ → Prop := fun x => ∃ n, x ∈ D n
  have hi : (setOf A).Infinite := by
    intro hf
    let n := hf.toFinset.card
    have hle : D n ⊆ hf.toFinset := fun x hx => hf.mem_toFinset.mpr ⟨n,hx⟩
    have hcard : (D n).card ≤ n := card_le_card hle
    rw [(h n).2] at hcard
    have := le_target (n+64)
    omega
  have hm (i : ℕ) : ∃ n, Nat.nth A i ∈ D n := Nat.nth_mem_of_infinite hi i
  have h4 (i : ℕ) : Nat.nth A i % 4 = 1 := by
    obtain ⟨n,hn⟩ := hm i
    exact (h n).1.parity _ hn
  refine ⟨Nat.nth A,Nat.nth_strictMono hi,?_,h4,?_,?_⟩
  · intro i
    have := h4 i
    omega
  · intro i k
    obtain ⟨m,hi'⟩ := hm i
    obtain ⟨n,hk'⟩ := hm k
    exact (h (max m n)).1.sums _ (hmono (le_max_left m n) hi')
      _ (hmono (le_max_right m n) hk')
  · intro j hj n hn
    let m := j-64
    have he : j = m+64 := by unfold m; omega
    have hd : D m ⊆ (range (sizeX j)).filter A := by
      intro x hx
      exact mem_filter.mpr ⟨mem_range.mpr (he.symm ▸ (h m).1.below _ hx),⟨m,hx⟩⟩
    apply Nat.nth_lt_of_lt_count
    rw [Nat.count_eq_card_filter_range]
    apply lt_of_lt_of_le _ (card_le_card hd)
    rw [(h m).2, ← he]
    exact hn

end SignedSieve
