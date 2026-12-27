import SquarefreeSums.Avoid

/-! For squares larger than the sieve range, count the cofactor and the root modulo Z^4. -/

noncomputable section
open Finset
namespace SignedSieve.Windows

open scoped Classical

def dangerous (Z X y : ℕ) :=
  (Ico X (X+Z^128)).filter fun x => 0 < x ∧ ∃ q : ℕ, Z^124 < q ∧ q^2 ∣ x+y

theorem large_spacing {q t r Z : ℕ} (lo : Z^124 < q) (pos : 0 < r)
    (con : q ≡ t [MOD Z^4]) (lt : q < t) :
    q^2*r + Z^128 ≤ t^2*r := by
  have l : q + Z^4 ≤ t := con.add_le_of_lt lt
  have p : Z^128 ≤ q * Z^4 := by
    rw [show Z^128 = Z^124 * Z^4 by rw [← pow_add]]
    exact Nat.mul_le_mul_right _ lo.le
  have g : q^2 + Z^128 ≤ t^2 := by
    apply le_trans _ (Nat.pow_le_pow_left l 2)
    calc
      _ ≤ q^2 + q*Z^4 := Nat.add_le_add_left p _
      _ = q * (q+Z^4) := by rw [Nat.mul_add,sq]
      _ ≤ (q+Z^4)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  calc
    _ ≤ q^2*r + Z^128*r := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _
    _ = (q^2+Z^128)*r := (Nat.add_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ g

set_option exponentiation.threshold 512 in
theorem dangerous_small {Z X y : ℕ} (hz : 2 ≤ Z) (bound : X+Z^128 ≤ Z^367)
    (hy : y < X+Z^128) : (dangerous Z X y).card ≤ Z^124 := by
  let A := dangerous Z X y
  have pos : 0 < Z := by omega
  have repr (x : ℕ) (hx : x ∈ A) :
      ∃ q r : ℕ, Z^124 < q ∧ 0 < r ∧ r < Z^120 ∧ x+y = q^2*r := by
    obtain ⟨i,p,q,l,r,e⟩ := mem_filter.mp hx
    have k := (mem_Ico.mp i).2
    have rpos : 0 < r := by
      by_contra! h
      rw [show r = 0 by omega, mul_zero] at e
      omega
    have b : x+y < Z^368 := calc
      _ < Z^367 * 2 := by omega
      _ ≤ Z^367 * Z := Nat.mul_le_mul_left _ hz
      _ = _ := (pow_succ _ _).symm
    refine ⟨q,r,l,rpos,?_,e⟩
    by_contra! hr
    have a : Z^368 ≤ q^2*r := by
      have t : (Z^124)^2*Z^120 = Z^368 := by rw [← pow_mul,← pow_add]
      exact t.symm.le.trans (Nat.mul_le_mul (Nat.pow_le_pow_left l.le 2) hr)
    omega
  choose! q r rep using repr
  have inj : A.card ≤ ((range (Z^120)) ×ˢ (range (Z^4))).card := by
    apply card_le_card_of_injOn (fun i => (r i, q i % Z^4))
    · intro i hi
      have t := rep i hi
      exact mem_product.mpr ⟨mem_range.mpr t.2.2.1,mem_range.mpr (Nat.mod_lt _ (pow_pos pos _))⟩
    · intro i hi j hj h
      obtain ⟨li,_,_,ei⟩ := rep i hi
      obtain ⟨lj,rj,_,ej⟩ := rep j hj
      have e : r i = r j := congrArg Prod.fst h
      have c : q i ≡ q j [MOD Z^4] := congrArg Prod.snd h
      have a := mem_Ico.mp (mem_filter.mp hi).1
      have b := mem_Ico.mp (mem_filter.mp hj).1
      rw [e] at ei
      rcases lt_trichotomy (q i) (q j) with u|u|u
      · have g := large_spacing li rj c u
        omega
      · rw [u] at ei
        omega
      · have g := large_spacing lj rj c.symm u
        omega
  rw [card_product,card_range,card_range,← pow_add] at inj
  exact inj

def exclusions (Z X : ℕ) (D F : Finset ℕ) : Finset ℕ :=
  (D ∪ F) ∪ (insert 0 D).biUnion (dangerous Z X)

theorem exclusions_small {Z X : ℕ} {D F : Finset ℕ} (hz : 2 ≤ Z)
    (bound : X+Z^128 ≤ Z^367) (hy : ∀ y ∈ D, y < X+Z^128)
    (few : D.card + F.card ≤ Z^125) (small : D.card + 1 ≤ Z) :
    (exclusions Z X D F).card ≤ 2*Z^125 := by
  have n : 0 < Z := by omega
  have h (y : ℕ) (m : y ∈ insert 0 D) : (dangerous Z X y).card ≤ Z^124 := by
    apply dangerous_small hz bound
    rcases mem_insert.mp m with rfl|a
    · have := pow_pos n 128; omega
    · exact hy y a
  have cost : ((insert 0 D).biUnion (dangerous Z X)).card ≤ Z^125 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum h).trans
    rw [sum_const,smul_eq_mul,pow_succ' Z 124]
    exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans small)
  have lower : (D ∪ F).card ≤ Z^125 :=
    (card_union_le _ _).trans few
  unfold exclusions
  exact (card_union_le _ _).trans ((Nat.add_le_add lower cost).trans_eq (two_mul _).symm)

theorem large_avoided {Z X x : ℕ} {D F : Finset ℕ} (hx : X ≤ x ∧ x < X+Z^128)
    (hp : 0 < x) (h : x ∉ exclusions Z X D F) (y) (hy : y ∈ insert 0 D)
    (q : ℕ) (big : Z^124 < q) : ¬q^2 ∣ x+y := by
  intro e
  exact h (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,
    mem_filter.mpr ⟨mem_Ico.mpr hx,hp,q,big,e⟩⟩))

end SignedSieve.Windows
