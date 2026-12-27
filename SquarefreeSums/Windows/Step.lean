import SquarefreeSums.Windows.Avoid
import SquarefreeSums.Extension
import SquarefreeSums.Windows.Large

/-! The number of previous choices determines j. The requested window can be placed much farther out. -/

noncomputable section
open Finset
namespace SignedSieve.Windows

theorem ready_at {j Z X : ℕ} {ω : Coins} {D : Finset ℕ} (hj : 64 ≤ j)
    (hs : sizeZ j ≤ Z) (hg : Good (active j) Z X ω) (hh : History ω D) (hd : D.card ≤ target j) :
    Ready ω (active j) (banned ω D j) Z X (horizon j) (target j+1) (depth j) := by
  have hj0 : 0 < j := by omega
  let F := odds (horizon j)
  let b := banned ω D j
  have hhalf : ∀ p ∈ F, share ω (active j) b p ≤ 1/2 :=
    fun p hp => rate_small hh hj hd (mem_odds.mp hp).2.1 (mem_odds.mp hp).2.2
  have hone : ∀ p ∈ F, share ω (active j) b p ≤ 1 :=
    fun p hp => (hhalf p hp).trans (by norm_num)
  have hu : stretch ω (active j) b F ≤ (2:ℝ)^(512*2^j) := by
    apply product_upper
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact cost_all hh hj hd
  have hZ : (2:ℝ)^(512 * 2^j) ≤ (Z : ℝ) := by
    have he : 512 * 2^j ≤ 32768 * L j := by have := pow_le_L hj0; omega
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hs
  have hd' : 2 + 512*2^j + 512*2^j ≤ depth j := by
    unfold depth
    have hp : 0 < (2:ℕ)^j := by positivity
    omega
  have hz : 0 < (Z : ℝ) := by
    exact_mod_cast (show 0 < Z by have := Z_large hj; omega)
  have H := margin_and_cut hz (survival_bounds hone).1 (stretch_ge_one _ _ _ _)
    (compare_products hhalf) hu hZ hd'
  have hc : ∀ p, (b p).card ≤ target j+1 :=
    fun p => (banned_size ω D j p).trans (Nat.add_le_add_right hd 1)
  exact ⟨(Z_large hj).trans hs, (Z_count hj0).trans hs, active_subset j, hg, (show 0 < horizon j by unfold horizon; positivity),
    target_far hj, (Z_target hj0).trans hs, hc, fun _ hp _ hr => banned_range hp hr,
    hone, H.1, H.2, (depth_identity j).le.trans hs, (cost_small hj hc).trans (Nat.cast_le.mpr hs)⟩

theorem squarefree_test {Z x y : ℕ} (h4 : x % 4 = 1) (h4' : y % 4 = 1)
    (large : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → Z^124 < p → ¬p^2 ∣ x+y)
    (hb : ∀ p ∈ odds (Z^124), ¬p^2 ∣ x + y) : Squarefree (x+y) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  by_cases hp2 : p = 2
  · subst p
    have : 4 ∣ x + y := hd
    omega
  have hd' : p^2 ∣ x + y := by rwa [sq]
  rcases le_or_gt p (Z^124) with l|l
  · exact hb p (mem_odds.mpr ⟨l,hp,hp2⟩) hd'
  · exact large p hp hp2 l hd'

structure Sound (ω : Coins) (D : Finset ℕ) : Prop where
  hist : History ω D
  parity : ∀ y ∈ D, y % 4 = 1
  sums : ∀ x ∈ D, ∀ y ∈ D, Squarefree (x+y)

theorem sound_empty (ω : Coins) : Sound ω ∅ :=
  ⟨(valid_empty ω 0).hist,(valid_empty ω 0).parity,(valid_empty ω 0).sums⟩

variable {ω : Coins} {D : Finset ℕ} {j Z X : ℕ}

theorem Sound.add_one (h : Sound ω D) (hj : 64 ≤ j) (hz : sizeZ j ≤ Z)
    (hg : Good (active j) Z X ω) (hc : D.card < target j) (hy : ∀ y ∈ D, y < X+Z^128)
    (bound : X+Z^128 ≤ Z^367)
    (F : Finset ℕ) (few : D.card + F.card ≤ Z^125) :
    ∃ x : ℕ, (X ≤ x ∧ x < X+Z^128) ∧ x ∉ D ∧ x ∉ F ∧ Sound ω (insert x D) := by
  have hj0 : 0 < j := by omega
  have hr := ready_at hj hz hg h.hist hc.le
  have h2 : 2 ≤ Z := by have := hr.large; omega
  have sm : D.card+1 ≤ Z := (Nat.succ_le_of_lt hc).trans ((Nat.le_succ _).trans ((Z_target hj0).trans hz))
  obtain ⟨x,⟨hl,hx⟩,h4,exc,hw,hb⟩ := hr.choose (exclusions Z X D F)
    (exclusions_small h2 bound hy few sm)
  have hout : x ∉ D ∪ F := fun m => exc (mem_union_left _ m)
  have big := large_avoided (Z := Z) (X := X) (x := x) ⟨hl,hx⟩ (by omega) exc
  have hxnd (p : ℕ) (hp : p ∈ odds (Z ^ 124)) : ¬p^2 ∣ x := by
    intro he
    apply hb p hp
    rw [Nat.dvd_iff_mod_eq_zero.mp he]
    exact banned_zero _ _ _ _
  have hxalign (p : ℕ) (hp : p ∈ active j) : bitSign ω p x = 1 :=
    aligned hw (mem_odds.mp hp).2.1 (mem_odds.mp hp).2.2 hp
      (hxnd p (odds_mono ((Nat.pow_le_pow_left hz 65).trans (Nat.pow_le_pow_right (by omega) (by decide : 65 ≤ 124))) (active_range hj0 hp)))
  have hself : Squarefree (x+x) := by
    apply squarefree_test (Z := Z) h4 h4
    · intro p hpr hp2 l hd
      have e : ¬p^2 ∣ x := by simpa using big 0 (mem_insert_self _ _) p l
      rw [← two_mul] at hd
      exact e (((Nat.coprime_primes hpr Nat.prime_two).mpr hp2).pow_left 2
        |>.dvd_of_dvd_mul_left hd)
    intro p hp hd
    obtain ⟨_,hpr,hp2⟩ := mem_odds.mp hp
    rw [← two_mul] at hd
    exact hxnd p hp (((Nat.coprime_primes hpr Nat.prime_two).mpr hp2).pow_left 2
      |>.dvd_of_dvd_mul_left hd)
  have hother (y : ℕ) (hyD : y ∈ D) : Squarefree (x+y) := by
    apply squarefree_test (Z := Z) h4 (h.parity y hyD)
    · exact fun q _ _ l => big y (mem_insert_of_mem hyD) q l
    intro p hp
    exact banned_conflict (mem_odds.mp hp).2.1 (mem_odds.mp hp).2.2 hyD hw (hb p hp)
  refine ⟨x,⟨hl,hx⟩,(fun b => hout (mem_union_left F b)),
    (fun b => hout (mem_union_right D b)),h.hist.extend hj ((card_insert_le _ _).trans hc) hxalign,?_,?_⟩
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

end SignedSieve.Windows
