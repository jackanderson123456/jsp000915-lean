import SquarefreeSums.Avoid
import SquarefreeSums.Budget

noncomputable section
open Finset
namespace SignedSieve

/-! The extension step checks all prime squares, including the diagonal. -/

structure Valid (ω : Coins) (j : ℕ) (D : Finset ℕ) : Prop where
  hist : History ω D
  below : ∀ y ∈ D, y < sizeX j
  parity : ∀ y ∈ D, y % 4 = 1
  sums : ∀ x ∈ D, ∀ y ∈ D, Squarefree (x+y)

variable {ω : Coins} {D : Finset ℕ} {j : ℕ}

theorem Valid.mono {i : ℕ} (h : Valid ω i D) (hij : i ≤ j) : Valid ω j D :=
  ⟨h.hist, fun y hy => (h.below y hy).trans_le (sizeX_mono hij), h.parity, h.sums⟩

theorem valid_empty (ω : Coins) (j : ℕ) : Valid ω j ∅ := by
  constructor
  · intro p _ _
    left
    simp [exceptions]
  · simp
  · simp
  · simp

theorem squarefree_test {Z x y : ℕ} (hZ : 256 ≤ Z)
    (hx : x < Z^128) (hy : y < Z^128) (h4 : x % 4 = 1) (h4' : y % 4 = 1)
    (hb : ∀ p ∈ odds (Z^65), ¬p^2 ∣ x + y) : Squarefree (x+y) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  by_cases hp2 : p = 2
  · subst p
    have : 4 ∣ x + y := hd
    omega
  have hd' : p^2 ∣ x + y := by rwa [sq]
  have hsum : x+y ≤ (Z^65)^2 := by
    calc
      _ ≤ Z^128 * 2 := by omega
      _ ≤ Z^128 * Z^2 := Nat.mul_le_mul_left _ ((show 2 ≤ Z by omega).trans
        (Nat.le_self_pow (by decide) Z))
      _ = _ := by rw [← pow_add, ← pow_mul]
  have hs : 0 < x+y := by omega
  have hle : p ≤ Z^65 := by
    by_contra! h
    have hgt := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
    exact (Nat.le_of_dvd hs hd').not_gt (hsum.trans_lt hgt)
  exact hb p (mem_odds.mpr ⟨hle,hp,hp2⟩) hd'

theorem active_range {j : ℕ} (_hj : 0 < j) :
    active j ⊆ odds (sizeZ j ^ 65) := by
  apply odds_mono
  have hh := j_le_L j
  exact (Y_le j).trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3*j ≤ 32768 * L j by omega)).trans (Nat.le_self_pow (by decide) _))

theorem Valid.add_one (h : Valid ω j D) (hj : 64 ≤ j)
    (hg : Good (active j) (sizeZ j) ω) (hc : D.card < target j) :
    ∃ x : ℕ, x ∉ D ∧ Valid ω j (insert x D) := by
  have hj0 : 0 < j := by omega
  have hr := ready_at hj hg h.hist hc.le
  have hD : D.card ≤ sizeZ j := (hc.le.trans (Nat.le_succ _)).trans (Z_target hj0)
  obtain ⟨x,hx,h4,hout,hw,hb⟩ := hr.choose D hD
  have hxnd (p : ℕ) (hp : p ∈ odds (sizeZ j ^ 65)) : ¬p^2 ∣ x := by
    intro he
    apply hb p hp
    rw [Nat.dvd_iff_mod_eq_zero.mp he]
    exact banned_zero _ _ _ _
  have hxalign (p : ℕ) (hp : p ∈ active j) : bitSign ω p x = 1 :=
    aligned hw (mem_odds.mp hp).2.1 (mem_odds.mp hp).2.2 hp
      (hxnd p (active_range hj0 hp))
  have hself : Squarefree (x+x) := by
    apply squarefree_test hr.large hx hx h4 h4
    intro p hp hd
    obtain ⟨_,hpr,hp2⟩ := mem_odds.mp hp
    rw [← two_mul] at hd
    exact hxnd p hp (((Nat.coprime_primes hpr Nat.prime_two).mpr hp2).pow_left 2
      |>.dvd_of_dvd_mul_left hd)
  have hother (y : ℕ) (hy : y ∈ D) : Squarefree (x+y) := by
    apply squarefree_test hr.large hx (h.below y hy) h4 (h.parity y hy)
    intro p hp
    exact banned_conflict (mem_odds.mp hp).2.1 (mem_odds.mp hp).2.2 hy hw (hb p hp)
  refine ⟨x,hout,h.hist.extend hj ((card_insert_le _ _).trans hc) hxalign,?_,?_,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    · exact h.below y hy
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact h4
    · exact h.parity y hy
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl | hmu <;> rcases mem_insert.mp hv with rfl | hmv
    · exact hself
    · exact hother _ hmv
    · rw [add_comm]
      exact hother _ hmu
    · exact h.sums _ hmu _ hmv

theorem Valid.fill (h : Valid ω j D) (hj : 64 ≤ j)
    (hg : Good (active j) (sizeZ j) ω) (hc : D.card ≤ target j) :
    ∃ E : Finset ℕ, D ⊆ E ∧ Valid ω j E ∧ E.card = target j := by
  suffices ∀ n, D.card ≤ n → n ≤ target j →
      ∃ E : Finset ℕ, D ⊆ E ∧ Valid ω j E ∧ E.card = n from
    this _ hc le_rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => ⟨D,Subset.refl _,h,rfl⟩
  | succ n _ ih =>
    intro hl
    obtain ⟨E,hd,he,hs⟩ := ih (Nat.le_of_succ_le hl)
    obtain ⟨x,hout,hx⟩ := he.add_one hj hg (by omega)
    exact ⟨insert x E,hd.trans (subset_insert x E), hx, by rw [card_insert_of_notMem hout,hs]⟩

end SignedSieve
