import SquarefreeSums.Signs

noncomputable section
open Finset
namespace SignedSieve

/-- Representatives of one residue inside the half-open interval [0,X). -/
def row (X d a : ℕ) := (range X).filter fun x => x % d = a

@[simp] theorem mem_row {X d a x : ℕ} :
    x ∈ row X d a ↔ x < X ∧ x % d = a := by simp [row]

theorem card_row_le (X d a : ℕ) : (row X d a).card ≤ X := by
  simpa [row] using card_filter_le (range X) (fun x => x % d = a)

theorem sum_permute {α β : Type*} {S : Finset α} {T : Finset β}
    (g : α → β) (hg : ∀ x ∈ S, g x ∈ T)
    (hi : Set.InjOn g ↑S) (hc : T.card ≤ S.card)
    (f : β → ℝ) : ∑ x ∈ S, f (g x) = ∑ y ∈ T, f y :=
  sum_nbij g hg hi (surjOn_of_injOn_of_card_le g hg hi hc) (by intros; rfl)

theorem sum_crt {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (co : d.Coprime m)
    (f g : ℕ → ℝ) :
    ∑ x ∈ range (d*m), f (x % d) * g (x % m) =
    (∑ y ∈ range d, f y) * ∑ z ∈ range m, g z := by
  let h := fun x : ℕ => (x % d, x % m)
  have hh : ∀ x ∈ range (d*m), h x ∈ range d ×ˢ range m := by
    intro x _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), mem_range.mpr (Nat.mod_lt _ hm)⟩
  have hi : Set.InjOn h ↑(range (d*m)) := by
    intro x hx y hy he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have hc : (range d ×ˢ range m).card ≤ (range (d*m)).card := by simp
  refine (sum_permute h hh hi hc (fun t => f t.1 * g t.2)).trans ?_
  simp only [sum_product, sum_mul, mul_sum]
  exact sum_comm

theorem sum_sign_zero (ω : Coins) {p : ℕ} (hp : 0 < p) :
    ∑ x ∈ range (p^2), bitSign ω p x = 0 := by
  have h := pow_pos hp 2
  have hinj : Set.InjOn (negRes (p^2)) ↑(range (p^2)) := by
    intro x hx y hy he
    have he' := congrArg (negRes (p^2)) he
    simpa only [negRes_negRes h, Nat.mod_eq_of_lt (mem_range.mp hx),
      Nat.mod_eq_of_lt (mem_range.mp hy)] using he'
  have he := sum_permute (negRes (p^2)) (fun x _ => mem_range.mpr (negRes_lt h x))
    hinj le_rfl (bitSign ω p)
  simp only [bitSign_neg ω hp, sum_neg_distrib] at he
  linarith

theorem sum_character_zero (ω : Coins) {s : Finset ℕ} (hs : Primes s) (hne : s.Nonempty) :
    ∑ x ∈ range (period s), character ω s x = 0 := by
  obtain ⟨p,hp⟩ := hne
  let t := s.erase p
  have ht := hs.subset (erase_subset p s)
  have hr : period s = p^2 * period t := (mul_prod_erase s (fun p => p^2) hp).symm
  have he (x : ℕ) : character ω s x = bitSign ω p (x % (p^2)) *
      character ω t (x % period t) := by
    rw [bitSign_mod, character_congr ω (Nat.mod_modEq x (period t))]
    exact (mul_prod_erase s (fun p => bitSign ω p x) hp).symm
  simp_rw [he]
  rw [hr, sum_crt (pow_pos (hs p hp).pos 2) (period_pos ht)
    (period_coprime ht (hs p hp) (notMem_erase p s)), sum_sign_zero ω (hs p hp).pos, zero_mul]

theorem sum_period_split (f : ℕ → ℝ) {m : ℕ} (_hm : 0 < m)
    (h : ∀ i, f (m+i) = f i) (X : ℕ) :
    ∑ i ∈ range X, f i = ↑(X / m) * (∑ i ∈ range m, f i) +
      ∑ i ∈ range (X % m), f i := by
  suffices ∀ k n : ℕ, ∑ i ∈ range (m*k+n), f i =
      (k : ℝ) * (∑ i ∈ range m, f i) + ∑ i ∈ range n, f i by
    convert this (X/m) (X%m) using 2
    rw [add_comm, Nat.mod_add_div]
  intro k n
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m * (k+1) + n = m + (m*k+n) by ring, sum_range_add]
    simp_rw [h]
    rw [ih, Nat.cast_succ]
    ring

theorem row_character_remainder (ω : Coins) {s : Finset ℕ}
    (hs : Primes s) (hne : s.Nonempty) (X d a : ℕ)
    (hd : 0 < d) (co : d.Coprime (period s)) :
    ∑ x ∈ row X d a, character ω s x =
    ∑ x ∈ row (X % (d * period s)) d a, character ω s x := by
  let f := fun x => if x % d = a then character ω s x else 0
  have hf (i : ℕ) : f (d * period s + i) = f i := by
    have h1 : d * period s + i ≡ i [MOD d] := by simp [Nat.ModEq, Nat.add_mod]
    have h2 : d * period s + i ≡ i [MOD period s] := by simp [Nat.ModEq, Nat.add_mod]
    unfold f
    rw [character_congr ω h2, show (d * period s + i) % d = i % d from h1]
  have hz : ∑ x ∈ range (d * period s), f x = 0 := by
    have he (x : ℕ) : f x = (if x % d = a then (1:ℝ) else 0) *
        character ω s (x % period s) := by
      rw [character_congr ω (Nat.mod_modEq x (period s))]
      unfold f
      split <;> simp
    simp_rw [he]
    have hc := sum_crt hd (period_pos hs) co (fun y => if y = a then 1 else 0)
      (character ω s)
    rw [sum_character_zero ω hs hne, mul_zero] at hc
    exact hc
  have hh := sum_period_split f (mul_pos hd (period_pos hs)) hf X
  rw [hz, mul_zero, zero_add] at hh
  simpa only [row, sum_filter] using hh

theorem card_row_bounds {X d a : ℕ} (hd : 0 < d) (ha : a < d) :
    |((row X d a).card : ℝ) - (X : ℝ)/d| ≤ 1 := by
  let f : ℕ → ℝ := fun x => if x % d = a then 1 else 0
  have hf (i : ℕ) : f (d+i) = f i := by simp [f]
  have he (n : ℕ) (hn : n ≤ d) : ∑ i ∈ range n, f i = if a < n then 1 else 0 := by
    have hh : ∑ i ∈ range n, f i =
        ∑ i ∈ range n, if a = i then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      unfold f
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hi) hn)]
      split_ifs <;> first | rfl | omega
    rw [hh]
    simp
  have hs := sum_period_split f hd hf X
  rw [he d le_rfl, if_pos ha, mul_one, he _ (Nat.mod_lt X hd).le] at hs
  have ht : (↑(row X d a).card : ℝ) = ∑ i ∈ range X, f i := by
    simp [row, f, sum_boole]
  rw [ht, hs]
  have hh : (↑(X % d) : ℝ) + d * (↑(X / d) : ℝ) = X := by
    exact_mod_cast Nat.mod_add_div X d
  have hh' : (↑(X % d) : ℝ) < d := by exact_mod_cast Nat.mod_lt X hd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hb : 0 ≤ (↑(X % d) : ℝ) := by positivity
  rw [abs_le]
  split <;> constructor <;> field_simp <;> linarith

theorem row_eq_crt {d m a b c : ℕ} (X : ℕ) (co : d.Coprime m)
    (h1 : c % d = a) (h2 : c % m = b) (hc : c < d*m) :
    (row X d a).filter (fun x => x % m = b) = row X (d*m) c := by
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

end SignedSieve
