import SquarefreeSums.Tail

noncomputable section
open Finset
namespace SignedSieve

def marked (ω : Coins) (P : Finset ℕ) (b : Bans) (x q : ℕ) : ℝ :=
  if x % (q^2) ∈ b q then weight ω P x else 0

theorem marked_nonneg (ω : Coins) (P : Finset ℕ) (b : Bans) (x q : ℕ) :
    0 ≤ marked ω P b x q := by
  unfold marked
  split
  · exact weight_nonneg _ _ _
  · exact le_rfl

theorem marked_sum (ω : Coins) (P A : Finset ℕ) (b : Bans) (Q : Finset ℕ) :
    ∑ x ∈ A, ∑ q ∈ Q, marked ω P b x q = ∑ q ∈ Q, charge ω P A b q := by
  rw [sum_comm]
  simp only [charge, sum_filter, marked]

theorem marked_cost {ω : Coins} {P : Finset ℕ} {b : Bans} {x q : ℕ}
    {Q : Finset ℕ} (hq : q ∈ Q) (hx : x % (q^2) ∈ b q) :
    weight ω P x ≤ ∑ i ∈ Q, marked ω P b x i := by
  simpa only [marked, if_pos hx] using (single_le_sum
    (s := Q) (fun i _ => marked_nonneg ω P b x i) hq)

theorem old_cost {ω : Coins} {P A D : Finset ℕ} {Z : ℕ}
    (hc : 2^P.card ≤ Z) (hD : D.card ≤ Z) :
    (∑ x ∈ A, if x ∈ D then weight ω P x else 0) ≤ (Z:ℝ)^2 := by
  rw [← sum_filter]
  have hm : (2:ℝ)^P.card ≤ Z := by exact_mod_cast hc
  apply (sum_le_sum (s := A.filter (· ∈ D)) (fun x _ => (weight_bound ω P x).trans hm)).trans
  rw [sum_const, nsmul_eq_mul, sq]
  have hl : A.filter (· ∈ D) ⊆ D := fun x hx => (mem_filter.mp hx).2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hl).trans hD))
    (Nat.cast_nonneg _)

private theorem room {z M : ℝ} (hz : 256 ≤ z) (hm : z^127 / 4 ≤ M) :
    z^2 + M/8 + (z^126 + z^67) < M/2 := by
  have h0 : 0 < z := by linarith
  have h1 : 1 ≤ z := by linarith
  have h2 : z^2 ≤ z^126 := pow_le_pow_right₀ h1 (by decide)
  have h3 : z^67 ≤ z^126 := pow_le_pow_right₀ h1 (by decide)
  have hp := pow_pos h0 126
  have h4 := mul_le_mul_of_nonneg_right hz hp.le
  rw [pow_succ z 126] at hm
  linarith only [h2,h3,h4,hp,hm]

/-- Exclude every prime that could possibly divide a candidate sum twice.
The exceptional primality test at two is replaced by a residue modulo four. -/
theorem Ready.choose {ω : Coins} {P : Finset ℕ} {b : Bans} {Z U T k : ℕ}
    (h : Ready ω P b Z U T k) (D : Finset ℕ) (hD : D.card ≤ Z) :
    ∃ x : ℕ, x < Z^128 ∧ x % 4 = 1 ∧ x ∉ D ∧ 0 < weight ω P x ∧
      ∀ q ∈ odds (Z^65), x % (q^2) ∉ b q := by
  by_contra hbad
  let A := base b Z U
  have hpoint (x : ℕ) (hx : x ∈ A) :
      weight ω P x ≤ (if x ∈ D then weight ω P x else 0) +
        (∑ i ∈ middlePrimes U Z, marked ω P b x i) +
          ∑ i ∈ highRange Z, marked ω P b x i := by
    have hn (Q : Finset ℕ) : 0 ≤ ∑ i ∈ Q, marked ω P b x i :=
      sum_nonneg fun _ _ => marked_nonneg _ _ _ _ _
    by_cases hdx : x ∈ D
    · rw [if_pos hdx]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hn _)) (hn _)
    rw [if_neg hdx, zero_add]
    by_cases hw : 0 < weight ω P x
    · obtain ⟨hr,ht⟩ := mem_slice.mp hx
      obtain ⟨hlt,h4⟩ := mem_row.mp hr
      have hno : ¬ ∀ q ∈ odds (Z^65), x % (q^2) ∉ b q :=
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
      · have hi' : q ∈ highRange Z := mem_Ioc.mpr ⟨lt_of_not_ge hi,hqz⟩
        exact le_add_of_nonneg_of_le (hn _) (marked_cost hi' hb)
    · exact (le_of_not_gt hw).trans (add_nonneg (hn _) (hn _))
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib, sum_add_distrib, marked_sum, marked_sum] at hsum
  have hlt := room (show (256:ℝ) ≤ Z by exact_mod_cast h.large) h.benchmark
  exact (not_le.mpr hlt) (h.lower.trans
    (hsum.trans (add_le_add (add_le_add (old_cost h.count hD) h.middle_cost) h.high_cost)))

end SignedSieve
