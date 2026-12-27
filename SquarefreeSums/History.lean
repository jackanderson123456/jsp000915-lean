import SquarefreeSums.Scales

noncomputable section
open Finset
namespace SignedSieve

/-! A prime can acquire new misaligned points only before activation.
The witness i records a stage at which the prime was still inactive. -/

open scoped Classical in
def exceptions (ω : Coins) (D : Finset ℕ) (p : ℕ) :=
  D.filter fun x => bitSign ω p x ≠ 1

theorem exceptions_mem {ω : Coins} {D : Finset ℕ} {p x : ℕ} :
    x ∈ exceptions ω D p ↔ x ∈ D ∧ bitSign ω p x ≠ 1 := mem_filter

def History (ω : Coins) (D : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (exceptions ω D p).card = 0 ∨
      ∃ i : ℕ, 64 ≤ i ∧ Y i < p ∧ (exceptions ω D p).card ≤ target i

def banned (ω : Coins) (D : Finset ℕ) (j : ℕ) : Bans :=
  fun p => insert 0 ((if p ≤ Y j then exceptions ω D p else D).image (negRes (p^2)))

theorem banned_zero (ω : Coins) (D : Finset ℕ) (j p : ℕ) : 0 ∈ banned ω D j p :=
  mem_insert_self _ _

theorem banned_range {ω : Coins} {D : Finset ℕ} {j p r : ℕ} (hp : 0 < p)
    (hr : r ∈ banned ω D j p) : r < p^2 := by
  rw [banned, mem_insert] at hr
  rcases hr with rfl | h
  · exact pow_pos hp _
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact negRes_lt (pow_pos hp _) _

theorem banned_size (ω : Coins) (D : Finset ℕ) (j p : ℕ) :
    (banned ω D j p).card ≤ D.card + 1 := by
  unfold banned
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply card_image_le.trans
  split
  · exact card_filter_le _ _
  · exact le_rfl

theorem banned_active {j p : ℕ} (hp : p ≤ Y j) (ω : Coins) (D : Finset ℕ) :
    (banned ω D j p).card ≤ (exceptions ω D p).card + 1 := by
  rw [banned, if_pos hp]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

theorem banned_conflict {j p x y : ℕ} {ω : Coins} {D : Finset ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hy : y ∈ D) (hw : 0 < weight ω (active j) x)
    (hx : x % (p^2) ∉ banned ω D j p) : ¬ p^2 ∣ x + y := by
  have hx' : ¬ p^2 ∣ x := fun hd => hx
    ((Nat.dvd_iff_mod_eq_zero.mp hd).symm ▸ banned_zero ω D j p)
  by_cases h : p ≤ Y j ∧ bitSign ω p y = 1
  · exact compatible hp
      (aligned hw hp hp2 (mem_odds.mpr ⟨h.1,hp,hp2⟩) hx') h.2
  · have hm : y ∈ (if p ≤ Y j then exceptions ω D p else D) := by
      split
      · exact exceptions_mem.mpr ⟨hy,fun e => h ⟨by assumption,e⟩⟩
      · exact hy
    intro hd
    apply hx
    rw [(dvd_add_iff (pow_pos hp.pos _) x y).mp hd]
    exact mem_insert_of_mem (mem_image_of_mem _ hm)

theorem History.extend {ω : Coins} {D : Finset ℕ} {j x : ℕ}
    (h : History ω D) (hj : 64 ≤ j) (hc : (insert x D).card ≤ target j)
    (hx : ∀ p ∈ active j, bitSign ω p x = 1) :
    History ω (insert x D) := by
  intro p hp hp2
  by_cases hle : p ≤ Y j
  · have he : exceptions ω (insert x D) p = exceptions ω D p := by
      ext y
      rw [exceptions_mem, exceptions_mem, mem_insert]
      constructor
      · rintro ⟨rfl | hy,hne⟩
        · exact (hne (hx p (mem_odds.mpr ⟨hle,hp,hp2⟩))).elim
        · exact ⟨hy,hne⟩
      · exact fun hh => ⟨Or.inr hh.1,hh.2⟩
    rw [he]
    exact h p hp hp2
  · exact Or.inr ⟨j,hj,lt_of_not_ge hle,(card_filter_le _ _).trans hc⟩

theorem History.fraction {ω : Coins} {D : Finset ℕ} (h : History ω D)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    64 * (exceptions ω D p).card ≤ p^2 := by
  rcases h p hp h2 with hz | ⟨i,hi,hy,hc⟩
  · simp [hz]
  · exact (Nat.mul_le_mul hi hc).trans
      ((Y_sq i).symm.le.trans (Nat.pow_le_pow_left hy.le 2))

theorem History.log_fraction {ω : Coins} {D : Finset ℕ} (h : History ω D)
    {p j : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hj : 2^j ≤ p) :
    j * (exceptions ω D p).card ≤ 5 * p^2 := by
  rcases h p hp h2 with hz | ⟨i,_,hy,hc⟩
  · simp [hz]
  by_cases hl : j ≤ 5*i
  · calc
      _ ≤ 5*i * target i := Nat.mul_le_mul hl hc
      _ = 5 * Y i ^ 2 := by rw [Y_sq, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy.le _)
  · have hl' := (target_le i).trans
      ((Nat.pow_le_pow_right (by decide) (le_of_not_ge hl)).trans hj)
    exact (Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans hj) (hc.trans hl')).trans
      (by rw [← sq]; omega)

end SignedSieve
