import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
Each nonzero pair of opposite residues carries one fair bit. The two members
receive opposite signs. Products have mean zero on their full period, also
on a progression with coprime step. The argument only uses finite sums.
-/

noncomputable section
open Finset
namespace SignedSieve

abbrev Coins := ℕ × ℕ → Bool

def negRes (m x : ℕ) : ℕ := (m - x % m) % m

theorem negRes_lt {m : ℕ} (hm : 0 < m) (x : ℕ) : negRes m x < m :=
  Nat.mod_lt _ hm

theorem negRes_zero (m : ℕ) : negRes m 0 = 0 := by simp [negRes]

@[simp] theorem negRes_mod (m x : ℕ) : negRes m (x % m) = negRes m x := by
  simp [negRes]

theorem negRes_pos_form {m x : ℕ} (hx : x < m) (hx0 : x ≠ 0) :
    negRes m x = m - x := by
  unfold negRes
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : m - x < m)]

@[simp] theorem negRes_negRes {m : ℕ} (hm : 0 < m) (x : ℕ) :
    negRes m (negRes m x) = x % m := by
  have h := Nat.mod_lt x hm
  by_cases hz : x % m = 0
  · simp only [negRes, hz, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
  have hu : negRes m x = m - x % m := by
    unfold negRes
    exact Nat.mod_eq_of_lt (by omega)
  rw [hu, negRes_pos_form (by omega) (by omega)]
  omega

theorem dvd_add_iff {m : ℕ} (hm : 0 < m) (x y : ℕ) :
    m ∣ x + y ↔ x % m = negRes m y := by
  have hx := Nat.mod_lt x hm
  have hy := Nat.mod_lt y hm
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  unfold negRes
  by_cases h : y % m = 0
  · simp [h]
  rw [Nat.mod_eq_of_lt (by omega : m - y % m < m)]
  constructor
  · intro he
    by_cases hh : x % m + y % m < m
    · rw [Nat.mod_eq_of_lt hh] at he
      omega
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ x % m + y % m),
      Nat.mod_eq_of_lt (by omega : x % m + y % m - m < m)] at he
    omega
  · intro he
    rw [show x % m + y % m = m by omega, Nat.mod_self]

def key (p x : ℕ) : ℕ × ℕ := (p, min (x % (p^2)) (negRes (p^2) x))

def polarity (m x : ℕ) : ℝ :=
  if x % m < negRes m x then 1 else if negRes m x < x % m then -1 else 0

def bitSign (ω : Coins) (p x : ℕ) : ℝ :=
  polarity (p^2) x * if ω (key p x) then 1 else -1

theorem bitSign_congr {p x y : ℕ} (ω : Coins) (h : x ≡ y [MOD p^2]) :
    bitSign ω p x = bitSign ω p y := by
  change x % (p^2) = y % (p^2) at h
  unfold bitSign key polarity negRes
  rw [h]

@[simp] theorem bitSign_mod (ω : Coins) (p x : ℕ) :
    bitSign ω p (x % (p^2)) = bitSign ω p x :=
  bitSign_congr ω (Nat.mod_modEq x _)

theorem bitSign_neg (ω : Coins) {p : ℕ} (hp : 0 < p) (x : ℕ) :
    bitSign ω p (negRes (p^2) x) = -bitSign ω p x := by
  have hp' : 0 < p^2 := pow_pos hp _
  simp only [bitSign, key, polarity, Nat.mod_eq_of_lt (negRes_lt hp' x),
    negRes_negRes hp', min_comm (negRes (p^2) x)]
  split_ifs <;> first | omega | ring

theorem bitSign_abs (ω : Coins) (p x : ℕ) : |bitSign ω p x| ≤ 1 := by
  unfold bitSign polarity
  split_ifs <;> norm_num

theorem bitSign_full {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : ℕ}
    (hx : ¬ p^2 ∣ x) (ω : Coins) (hw : 0 < 1 + bitSign ω p x) :
    bitSign ω p x = 1 := by
  have hne : x % (p^2) ≠ negRes (p^2) x := by
    intro h
    have h2 := (dvd_add_iff (pow_pos hp.pos 2) x x).mpr h
    rw [← two_mul] at h2
    exact hx (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
      |>.dvd_of_dvd_mul_left h2)
  unfold bitSign polarity at hw ⊢
  split_ifs at hw ⊢ <;> first | omega | norm_num at *

def period (s : Finset ℕ) : ℕ := ∏ p ∈ s, p^2

def character (ω : Coins) (s : Finset ℕ) (x : ℕ) : ℝ :=
  ∏ p ∈ s, bitSign ω p x

def Primes (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

theorem Primes.subset {s t : Finset ℕ} (h : Primes s) (ht : t ⊆ s) :
    Primes t := fun p hp => h p (ht hp)

theorem period_pos {s : Finset ℕ} (hs : Primes s) : 0 < period s :=
  prod_pos fun p hp => pow_pos (hs p hp).pos _

theorem dvd_period {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) : p^2 ∣ period s :=
  dvd_prod_of_mem _ hp

theorem period_coprime {s : Finset ℕ} {p : ℕ} (hs : Primes s)
    (hp : Nat.Prime p) (hn : p ∉ s) : Nat.Coprime (p^2) (period s) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact ((Nat.coprime_primes hp (hs q hq)).mpr
    (fun h => hn (h.symm ▸ hq))).pow 2 2

theorem modEq_period {s : Finset ℕ} {x y : ℕ} (hs : Primes s)
    (h : ∀ p ∈ s, x ≡ y [MOD p^2]) : x ≡ y [MOD period s] := by
  induction s using Finset.induction_on with
  | empty => simp [period, Nat.ModEq, Nat.mod_one]
  | @insert p s hp ih =>
    have hs' := hs.subset (subset_insert p s)
    rw [period, prod_insert hp]
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (period_coprime hs' (hs _ (mem_insert_self p s)) hp)).mp
    exact ⟨h _ (mem_insert_self p s), ih hs' (fun q hq => h q (mem_insert_of_mem hq))⟩

theorem character_congr {s : Finset ℕ} {x y : ℕ} (ω : Coins)
    (h : x ≡ y [MOD period s]) : character ω s x = character ω s y :=
  prod_congr rfl fun _ hp => bitSign_congr ω (h.of_dvd (dvd_period hp))

theorem character_abs (ω : Coins) (s : Finset ℕ) (x : ℕ) :
    |character ω s x| ≤ 1 := by
  rw [character, Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun p _ => bitSign_abs ω p x

end SignedSieve
