import SquarefreeSums.Windows.Step
import SquarefreeSums.Windows.Common
import SquarefreeSums.Growth

/-! Pick one integer in each requested window. Even exclusions depending on the entire finite prefix are permitted. -/

noncomputable section
open Finset
namespace SignedSieve.Windows

theorem enough {n j Z : ℕ} (hj : 64 ≤ j) (hn : n < target j) (hz : sizeZ j ≤ Z) :
    n+4 ≤ Z := by
  have h : horizon j ≤ sizeZ j := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 8*j ≤ 32768*L j by have := j_le_L j; omega)
  exact le_trans (by omega : n+4 ≤ 16*(target j+1)) ((target_far hj).trans (h.trans hz))

def Room (n Z : ℕ) : Prop := ∃ j : ℕ, 64 ≤ j ∧ n < target j ∧ sizeZ j ≤ Z

def Small (z : ℕ → ℕ) (F : ℕ → Finset ℕ → Finset ℕ) : Prop :=
  ∀ n : ℕ, ∀ D : Finset ℕ, D.card ≤ n → n + (F n D).card ≤ (z n)^125

structure Picks (z x : ℕ → ℕ) (F : ℕ → Finset ℕ → Finset ℕ) (a : ℕ → ℕ) : Prop where
  strict : StrictMono a
  parity : ∀ n, a n % 4 = 1
  sums : ∀ i j, Squarefree (a i + a j)
  hits : ∀ n, x n ≤ a n ∧ a n < x n+(z n)^128
  avoids : ∀ n, a n ∉ F n ((range n).image a)

theorem pick {z x : ℕ → ℕ} (hz : ∀ n, Room n (z n))
    (dis : ∀ n, x n+(z n)^128 ≤ x (n+1))
    (high : ∀ n, x n+(z n)^128 ≤ (z n)^367)
    (F : ℕ → Finset ℕ → Finset ℕ) (few : Small z F) :
    ∃ a : ℕ → ℕ, Picks z x F a := by
  choose j hj ht hs using (show ∀ n, ∃ k : ℕ, 64 ≤ k ∧ n < target k ∧ sizeZ k ≤ z n from hz)
  obtain ⟨ω,table⟩ := simultaneous_signs (fun n => active (j n)) z x
    (fun n => active_primes _) (fun n => (Z_count (by have := hj n; omega)).trans (hs n))
    (fun n => enough (hj n) (ht n) (hs n))
  let X := fun n : ℕ => {D : Finset ℕ // Sound ω D ∧ D.card ≤ n ∧ ∀ y ∈ D, y < x n+(z n)^128}
  let beginX : X 0 := ⟨∅,sound_empty ω,by simp,by simp⟩
  have nextX (n : ℕ) (u : X n) :
      ∃ v, (x n ≤ v ∧ v < x n+(z n)^128) ∧ v ∉ u.val ∧ v ∉ F n u.val ∧
        Sound ω (insert v u.val) := by
    have c := u.property.2.1
    exact u.property.1.add_one (hj n) (hs n) (table n) (c.trans_lt (ht n))
      u.property.2.2 (high n) (F n u.val) ((Nat.add_le_add_right c _).trans (few n _ c))
  choose val win _fresh skip ok using nextX
  have advance (n : ℕ) (u : X n) :
      insert (val n u) u.val ∈ {D : Finset ℕ | Sound ω D ∧ D.card ≤ n+1 ∧
        ∀ y ∈ D, y < x (n+1)+(z (n+1))^128} := by
    refine ⟨ok n u,(card_insert_le _ _).trans (Nat.add_le_add_right u.property.2.1 _),?_⟩
    intro y hy
    have l : y < x n+(z n)^128 := by
      rcases mem_insert.mp hy with rfl|b
      · exact (win n u).2
      · exact u.property.2.2 _ b
    exact l.trans_le ((dis n).trans (Nat.le_add_right _ _))
  let step : ∀ n, X n → X (n+1) := fun n u => ⟨_,advance n u⟩
  let path : ∀ n, X n := Nat.rec (motive := X) beginX step
  let a : ℕ → ℕ := fun n => val n (path n)
  let D : ℕ → Finset ℕ := fun n => (path n).val
  have ds (n : ℕ) : D (n+1) = insert (a n) (D n) := rfl
  have exactD (n : ℕ) : D n = (range n).image a := by
    induction n with
    | zero => simp [D,path,beginX]
    | succ n ih => rw [ds,ih,range_add_one,image_insert]
  have mem (i n : ℕ) (hi : i < n) : a i ∈ D n := by
    rw [exactD]
    exact mem_image_of_mem _ (mem_range.mpr hi)
  have hD (n : ℕ) : Sound ω (D n) := (path n).property.1
  have hw (n : ℕ) : x n ≤ a n ∧ a n < x n+(z n)^128 := win n (path n)
  refine ⟨a,strictMono_nat_of_lt_succ (fun n =>
    (hw n).2.trans_le ((dis n).trans (hw (n+1)).1)),
    fun n => (hD (n+1)).parity _ (mem n _ (Nat.lt_succ_self n)),?_,hw,?_⟩
  · intro i j
    exact (hD (i+j+1)).sums _ (mem i _ (by omega)) _ (mem j _ (by omega))
  · intro n
    rw [← exactD]
    exact skip n (path n)

end SignedSieve.Windows
