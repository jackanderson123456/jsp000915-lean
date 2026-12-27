import SquarefreeSums.Moment
import Mathlib.Order.Interval.Finset.Nat

/-! For a translated window of length H, the variance estimate depends on H alone. -/

noncomputable section
open Finset
namespace SignedSieve.Windows

def row (Z X d a : ℕ) :=
  SignedSieve.row (X+Z^128) d a \ SignedSieve.row X d a

theorem subset (Z X d a : ℕ) :
    SignedSieve.row X d a ⊆ SignedSieve.row (X+Z^128) d a := by
  intro x e
  obtain ⟨h,m⟩ := SignedSieve.mem_row.mp e
  exact SignedSieve.mem_row.mpr ⟨h.trans_le (Nat.le_add_right _ _),m⟩

theorem mem_row {Z X d a x : ℕ} :
    x ∈ row Z X d a ↔ (X ≤ x ∧ x < X+Z^128) ∧ x % d = a := by
  simp only [row, mem_sdiff, SignedSieve.mem_row]
  omega

theorem card_row_bounds {Z X d a : ℕ} (hd : 0 < d) (ha : a < d) :
    |((row Z X d a).card : ℝ) - (Z : ℝ)^128/d| ≤ 2 := by
  have h := abs_le.mp (SignedSieve.card_row_bounds (X := X+Z^128) hd ha)
  have k := abs_le.mp (SignedSieve.card_row_bounds (X := X) hd ha)
  rw [Nat.cast_add,Nat.cast_pow,add_div] at h
  rw [row,card_sdiff_of_subset (subset Z X d a),Nat.cast_sub (card_le_card (subset Z X d a))]
  rw [abs_le]
  constructor <;> linarith only [h,k]

theorem card_le_width (Z X d a : ℕ) : (row Z X d a).card ≤ Z^128 := by
  have sub : row Z X d a ⊆ Ico X (X+Z^128) := by
    intro x hx
    exact mem_Ico.mpr (mem_row.mp hx).1
  exact (card_le_card sub).trans (by simp [Nat.card_Ico])

theorem row_eq_crt {d m a b c : ℕ} (Z X : ℕ) (co : d.Coprime m)
    (h1 : c % d = a) (h2 : c % m = b) (hc : c < d*m) :
    (row Z X d a).filter (fun x => x % m = b) = row Z X (d*m) c := by
  ext x
  simp only [mem_filter, mem_row]
  rw [← h1, ← h2]
  constructor
  · rintro ⟨⟨hx,hd⟩,hm⟩
    have h := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      (show x ≡ c [MOD d] ∧ x ≡ c [MOD m] from ⟨hd,hm⟩)
    exact ⟨hx, Eq.trans h (Nat.mod_eq_of_lt hc)⟩
  · rintro ⟨hx,he⟩
    have h : x ≡ c [MOD d*m] := he.trans (Nat.mod_eq_of_lt hc).symm
    exact ⟨⟨hx,h.of_dvd (dvd_mul_right _ _)⟩,h.of_dvd (dvd_mul_left _ _)⟩

def bias (ω : Coins) (s : Finset ℕ) (Z X d a : ℕ) : ℝ :=
  ∑ x ∈ row Z X d a, character ω s x

theorem close_card {s : Finset ℕ} (hs : Primes s)
    {d : ℕ} (co : d.Coprime (period s)) (Z X a x : ℕ)
    (hX : Z^128 < d * period s) [DecidablePred (PairAgrees s x)] :
    ((row Z X d a).filter (PairAgrees s x)).card ≤ 2 ^ s.card := by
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
    have inj : i ≡ j [MOD d * period s] → i = j := by
      intro e
      have e' : (i-X) ≡ (j-X) [MOD d * period s] := by
        apply Nat.ModEq.add_left_cancel' X
        rwa [Nat.add_sub_of_le hix.1, Nat.add_sub_of_le hjx.1]
      have hh := Nat.ModEq.eq_of_lt_of_lt e' (by omega) (by omega)
      omega
    apply inj
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    refine ⟨hir.trans hjr.symm, modEq_period hs ?_⟩
    intro p hp
    refine residue_of_key (hs p hp).pos ((ha p hp).symm.trans (hb p hp)) ?_
    have hh : p ∈ f i ↔ p ∈ f j := by rw [he]
    simpa [f, hp] using hh

theorem summed_covariance {B : Finset (ℕ × ℕ)} {s : Finset ℕ} (hs : Primes s)
    (hb : box s ⊆ B) {d : ℕ} (co : d.Coprime (period s)) (Z X a x : ℕ)
    (hR : Z^128 < d * period s) :
    (∑ y ∈ row Z X d a, ∑ σ : Sample B,
      character (readCoins σ) s x * character (readCoins σ) s y) ≤
      (2:ℝ)^s.card * Fintype.card (Sample B) := by
  classical
  let f (y : ℕ) (σ : Sample B) := character (readCoins σ) s x * character (readCoins σ) s y
  calc
    _ = ∑ y ∈ (row Z X d a).filter (PairAgrees s x), ∑ σ : Sample B, f y σ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      split
      · rfl
      · exact covariance_zero hs hb (by assumption)
    _ ≤ ∑ _ ∈ (row Z X d a).filter (PairAgrees s x), ∑ _ : Sample B, (1 : ℝ) := by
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
      exact_mod_cast close_card hs co Z X a x hR

theorem inside {B : Finset (ℕ × ℕ)} {s : Finset ℕ} (hs : Primes s)
    (hb : box s ⊆ B) (Z X d a : ℕ)
    (co : d.Coprime (period s)) (short : Z^128 < d*period s) :
    (∑ σ : Sample B, bias (readCoins σ) s Z X d a ^ 2) ≤
    (Z : ℝ)^128 * 2 ^ s.card * Fintype.card (Sample B) := by
  have he (σ : Sample B) : bias (readCoins σ) s Z X d a ^ 2 =
      ∑ x ∈ row Z X d a, ∑ y ∈ row Z X d a,
        character (readCoins σ) s x * character (readCoins σ) s y := by
    rw [bias, sq, sum_mul]
    simp_rw [mul_sum]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ row Z X d a, (2:ℝ)^s.card * Fintype.card (Sample B) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact summed_covariance hs hb co Z X a x short
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_le_width Z X d a

theorem second_moment {B : Finset (ℕ × ℕ)} {s : Finset ℕ} (hs : Primes s)
    (hne : s.Nonempty) (hb : box s ⊆ B) (Z X d a : ℕ)
    (hd : 0 < d) (co : d.Coprime (period s)) (hz : 4 ≤ Z) :
    (∑ σ : Sample B, bias (readCoins σ) s Z X d a ^ 2) ≤
    (Z : ℝ)^130 * 2 ^ s.card * Fintype.card (Sample B) := by
  have h1 : (1:ℝ) ≤ Z := by exact_mod_cast (show (1:ℕ) ≤ Z by omega)
  rcases lt_or_ge (Z^128) (d*period s) with short | long
  · exact (inside hs hb Z X d a co short).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h1 (by decide)) (by positivity)) (by positivity))
  have bound (Y : ℕ) :
      (∑ σ : Sample B, SignedSieve.bias (readCoins σ) s Y d a ^ 2) ≤
        (Z:ℝ)^128 * 2 ^ s.card * Fintype.card (Sample B) := by
    have e (σ : Sample B) : SignedSieve.bias (readCoins σ) s Y d a =
        SignedSieve.bias (readCoins σ) s (Y % (d*period s)) d a :=
      row_character_remainder _ hs hne Y d a hd co
    simp_rw [e]
    apply (SignedSieve.second_moment hs hne hb _ d a hd co).trans
    have l : Y % (d*period s) ≤ Z^128 :=
      (Nat.mod_lt _ (mul_pos hd (period_pos hs))).le.trans long
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast l) (by positivity)) (by positivity)
  have e (σ : Sample B) : bias (readCoins σ) s Z X d a =
      SignedSieve.bias (readCoins σ) s (X+Z^128) d a -
      SignedSieve.bias (readCoins σ) s X d a := by
    unfold bias row SignedSieve.bias
    exact eq_sub_of_add_eq (sum_sdiff (subset Z X d a))
  have f (x y : ℝ) : (x-y)^2 ≤ 2*x^2 + 2*y^2 := by nlinarith [sq_nonneg (x+y)]
  simp_rw [e]
  apply (sum_le_sum (s := (univ : Finset (Sample B))) (fun σ _ => f
    (SignedSieve.bias (readCoins σ) s (X+Z^128) d a)
    (SignedSieve.bias (readCoins σ) s X d a))).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hz' : (4:ℝ) ≤ (Z:ℝ)^2 :=
    (show (4:ℝ) ≤ Z by exact_mod_cast hz).trans (le_self_pow₀ h1 (by decide))
  have big := mul_le_mul_of_nonneg_right hz'
    (by positivity : (0:ℝ) ≤ (Z:ℝ)^128 * 2 ^ s.card * Fintype.card (Sample B))
  rw [show (Z:ℝ)^130 = (Z:ℝ)^128 * (Z:ℝ)^2 by ring]
  linarith only [bound (X+Z^128),bound X,big]

end SignedSieve.Windows
