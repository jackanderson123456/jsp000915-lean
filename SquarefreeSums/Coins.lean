import SquarefreeSums.Periods

noncomputable section
open Finset
namespace SignedSieve

/-! The probability space is only the finite set of choices in a box B. -/

abbrev Sample (B : Finset (ℕ × ℕ)) := ↥B → Bool

def readCoins {B : Finset (ℕ × ℕ)} (σ : Sample B) : Coins :=
  fun k => if h : k ∈ B then σ ⟨k,h⟩ else false

def toggle {B : Finset (ℕ × ℕ)} (k : ℕ × ℕ) (σ : Sample B) : Sample B :=
  fun i => if i.val = k then !(σ i) else σ i

@[simp] theorem toggle_twice {B : Finset (ℕ × ℕ)} (k : ℕ × ℕ) (σ : Sample B) :
    toggle k (toggle k σ) = σ := by
  funext i
  unfold toggle
  split <;> simp

theorem read_toggle {B : Finset (ℕ × ℕ)} (σ : Sample B) {k : ℕ × ℕ} (h : k ∈ B) :
    readCoins (toggle k σ) k = !(readCoins σ k) := by
  simp [readCoins, toggle, h]

theorem read_toggle_ne {B : Finset (ℕ × ℕ)} (σ : Sample B) {k l : ℕ × ℕ} (h : l ≠ k) :
    readCoins (toggle k σ) l = readCoins σ l := by
  simp [readCoins, toggle, h]

def box (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  P.biUnion fun p => (range (p^2)).image fun r => (p,r)

theorem key_mem_box {P : Finset ℕ} {p : ℕ} (hp : 0 < p) (hm : p ∈ P) (x : ℕ) :
    key p x ∈ box P := by
  refine mem_biUnion.mpr ⟨p,hm,mem_image.mpr ⟨(key p x).2,mem_range.mpr ?_,rfl⟩⟩
  exact lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ (pow_pos hp 2))

theorem bitSign_toggle {B : Finset (ℕ × ℕ)} (σ : Sample B) {p x : ℕ}
    (hk : key p x ∈ B) :
    bitSign (readCoins (toggle (key p x) σ)) p x = -bitSign (readCoins σ) p x := by
  unfold bitSign
  rw [read_toggle σ hk]
  cases readCoins σ (key p x) <;> simp

theorem bitSign_toggle_ne {B : Finset (ℕ × ℕ)} (σ : Sample B) {p x : ℕ}
    {k : ℕ × ℕ} (hk : key p x ≠ k) :
    bitSign (readCoins (toggle k σ)) p x = bitSign (readCoins σ) p x := by
  unfold bitSign
  rw [read_toggle_ne σ hk]

theorem character_toggle {B : Finset (ℕ × ℕ)} (σ : Sample B) {p x : ℕ}
    {s : Finset ℕ} (hp : p ∈ s) (hk : key p x ∈ B) :
    character (readCoins (toggle (key p x) σ)) s x = -character (readCoins σ) s x := by
  unfold character
  rw [← mul_prod_erase s _ hp, ← mul_prod_erase s (fun q => bitSign (readCoins σ) q x) hp,
    bitSign_toggle σ hk, neg_mul]
  have he : ∏ q ∈ s.erase p, bitSign (readCoins (toggle (key p x) σ)) q x =
      ∏ q ∈ s.erase p, bitSign (readCoins σ) q x := by
    apply prod_congr rfl
    intro q hq
    exact bitSign_toggle_ne σ (fun e => (mem_erase.mp hq).1 (congrArg Prod.fst e))
  rw [he]

theorem character_toggle_ne {B : Finset (ℕ × ℕ)} (σ : Sample B) {p x y : ℕ}
    (s : Finset ℕ) (h : key p x ≠ key p y) :
    character (readCoins (toggle (key p x) σ)) s y = character (readCoins σ) s y := by
  apply prod_congr rfl
  intro q _
  apply bitSign_toggle_ne
  intro e
  have hq : q = p := congrArg Prod.fst e
  exact h (hq ▸ e.symm)

def PairAgrees (s : Finset ℕ) (x y : ℕ) : Prop :=
  ∀ p ∈ s, key p x = key p y

theorem covariance_zero {B : Finset (ℕ × ℕ)} {x y : ℕ} {s : Finset ℕ}
    (hs : Primes s) (hb : box s ⊆ B) (hxy : ¬PairAgrees s x y) :
    ∑ σ : Sample B, character (readCoins σ) s x * character (readCoins σ) s y = 0 := by
  unfold PairAgrees at hxy
  push Not at hxy
  obtain ⟨p,hp,hne⟩ := hxy
  let f : Sample B → ℝ :=
    fun σ => character (readCoins σ) s x * character (readCoins σ) s y
  have hn (σ : Sample B) : f (toggle (key p x) σ) = - f σ := by
    unfold f
    rw [character_toggle σ hp (hb (key_mem_box (hs p hp).pos hp x)),
      character_toggle_ne σ s hne, neg_mul]
  have hi : Set.InjOn (toggle (B := B) (key p x)) ↑(univ : Finset (Sample B)) := by
    intro σ _ τ _ e
    simpa using congrArg (toggle (key p x)) e
  have he := sum_permute (T := univ) (toggle (key p x)) (fun _ _ => mem_univ _) hi le_rfl f
  simp_rw [hn, sum_neg_distrib] at he
  change ∑ σ, f σ = 0
  linarith

theorem residue_of_key {p x y : ℕ} (hp : 0 < p) (he : key p x = key p y)
    (hc : x % (p^2) ≤ negRes (p^2) x ↔ y % (p^2) ≤ negRes (p^2) y) :
    x ≡ y [MOD p^2] := by
  have he' : min (x % (p^2)) (negRes (p^2) x) =
      min (y % (p^2)) (negRes (p^2) y) := congrArg Prod.snd he
  by_cases h : x % (p^2) ≤ negRes (p^2) x
  · rw [min_eq_left h, min_eq_left (hc.mp h)] at he'
    exact he'
  · rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge (mt hc.mpr h))] at he'
    have hn := congrArg (negRes (p^2)) he'
    rw [negRes_negRes (pow_pos hp 2), negRes_negRes (pow_pos hp 2)] at hn
    exact hn

theorem close_card {s : Finset ℕ} (hs : Primes s)
    {d : ℕ} (co : d.Coprime (period s)) (X a x : ℕ)
    (hX : X < d * period s) [DecidablePred (PairAgrees s x)] :
    ((row X d a).filter (PairAgrees s x)).card ≤ 2 ^ s.card := by
  let f := fun z : ℕ => s.filter (fun p => z % (p^2) ≤ negRes (p^2) z)
  rw [← card_powerset]
  apply card_le_card_of_injOn f
  · intro i _
    exact mem_powerset.mpr (filter_subset _ _)
  · intro i hi j hj he
    obtain ⟨hi, ha⟩ := mem_filter.mp hi
    obtain ⟨hj, hb⟩ := mem_filter.mp hj
    obtain ⟨hix,hir⟩ := mem_row.mp hi
    obtain ⟨hjx,hjr⟩ := mem_row.mp hj
    apply Nat.ModEq.eq_of_lt_of_lt _ (hix.trans hX) (hjx.trans hX)
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    refine ⟨hir.trans hjr.symm, modEq_period hs ?_⟩
    intro p hp
    refine residue_of_key (hs p hp).pos ((ha p hp).symm.trans (hb p hp)) ?_
    have hh : p ∈ f i ↔ p ∈ f j := by rw [he]
    simpa [f, hp] using hh

end SignedSieve
