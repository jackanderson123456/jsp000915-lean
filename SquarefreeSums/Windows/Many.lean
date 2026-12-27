import SquarefreeSums.Windows.Theorem

/-! The number of summands for which we enforce uniqueness can grow with the index. -/

open Finset Real
namespace SignedSieve.Windows

def totals (D : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => ((insert 0 D) ×ˢ totals D k).image (fun t => t.1 + t.2)

theorem totals_size (D : Finset ℕ) (k : ℕ) : (totals D k).card ≤ (D.card+1)^k := by
  induction k with
  | zero => simp [totals]
  | succ k ih =>
    rw [totals,pow_succ']
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (card_insert_le _ _) ih

theorem total_zero (D : Finset ℕ) (k : ℕ) : 0 ∈ totals D k := by
  induction k with
  | zero => simp [totals]
  | succ k ih =>
    exact mem_image.mpr ⟨(0,0),mem_product.mpr ⟨mem_insert_self _ _,ih⟩,rfl⟩

def dangers (D : Finset ℕ) (k : ℕ) : Finset ℕ :=
  ((range k) ×ˢ (totals D k ×ˢ totals D k)).image
    (fun t => (t.2.1 - t.2.2) / (t.1 + 1))

theorem dangers_size (D : Finset ℕ) (k : ℕ) :
    (dangers D k).card ≤ k * (D.card+1)^(2*k) := by
  apply card_image_le.trans
  rw [card_product,card_range,card_product,two_mul,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (totals_size D k) (totals_size D k))

theorem danger_budget {n j Z : ℕ} {D : Finset ℕ} (hj : 64 ≤ j)
    (ht : n < target j) (hz : sizeZ j ≤ Z) (hd : D.card ≤ n) :
    n + (dangers D (2^j)).card ≤ Z^125 := by
  have h : D.card+1 ≤ 2^(5*j) := (show D.card+1 ≤ target j by omega).trans (target_le _)
  have small : (dangers D (2^j)).card ≤ Z := by
    apply (dangers_size D _).trans
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans
    rw [← pow_mul,← pow_add]
    apply le_trans _ hz
    unfold sizeZ
    apply Nat.pow_le_pow_right (by decide)
    rw [show 5*j*(2*2^j) = 10*L j by unfold L; ring]
    have := j_le_L j
    omega
  have hZ := enough hj ht hz
  calc
    _ ≤ Z+Z := Nat.add_le_add (by omega) small
    _ = 2*Z := (two_mul _).symm
    _ ≤ Z^2 := by rw [sq]; exact Nat.mul_le_mul_right Z (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem separate (a : ℕ → ℕ) (n : ℕ) (s : Multiset ℕ) (k : ℕ)
    (len : s.card ≤ k) (le : ∀ i ∈ s, i ≤ n) :
    ∃ r u : ℕ, r ≤ k ∧ (0 < r ↔ n ∈ s) ∧ u ∈ totals ((range n).image a) k ∧
      (s.map a).sum = r * a n + u := by
  induction s using Multiset.induction_on generalizing k with
  | empty => exact ⟨0,0,Nat.zero_le _,by simp,total_zero _ _,by simp⟩
  | cons i s ih =>
    rw [Multiset.card_cons] at len
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨r,u,hr,hp,hu,he⟩ := ih k (by omega)
        (fun j hj => le j (Multiset.mem_cons_of_mem hj))
      have hi := le i (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons,Multiset.sum_cons,he,Multiset.mem_cons]
      rcases hi.eq_or_lt with h|h
      · subst i
        refine ⟨r+1,u,by omega,by simp,?_,?_⟩
        · exact mem_image.mpr ⟨(0,u),mem_product.mpr ⟨mem_insert_self _ _,hu⟩,Nat.zero_add u⟩
        · rw [Nat.succ_mul]; omega
      · have him : a i ∈ (range n).image a := mem_image_of_mem _ (mem_range.mpr h)
        refine ⟨r,a i + u,by omega,?_,?_,by omega⟩
        · simp [h.ne',hp]
        · exact mem_image.mpr ⟨(a i,u),mem_product.mpr ⟨mem_insert_of_mem him,hu⟩,rfl⟩

theorem impossible {a : ℕ → ℕ} {n k : ℕ} {s t : Multiset ℕ}
    (skip : a n ∉ dangers ((range n).image a) k)
    (ls : s.card ≤ k) (lt : t.card ≤ k)
    (hs : ∀ i ∈ s, i ≤ n) (ht : ∀ i ∈ t, i ≤ n)
    (mem : n ∈ s) (out : n ∉ t) (eq : (s.map a).sum = (t.map a).sum) : False := by
  obtain ⟨r,u,hr,hp,hu,he⟩ := separate a n s k ls hs
  obtain ⟨v,w,_,hv,hw,ht'⟩ := separate a n t k lt ht
  have rpos := hp.mpr mem
  have vz : v = 0 := by have e : ¬0 < v := fun h => out (hv.mp h); omega
  rw [vz,zero_mul,zero_add] at ht'
  apply skip
  apply mem_image.mpr
  refine ⟨(r-1,w,u),mem_product.mpr ⟨mem_range.mpr (by omega),mem_product.mpr ⟨hw,hu⟩⟩,?_⟩
  change (w-u) / (r-1+1) = a n
  rw [show w-u = r*a n by omega,show r-1+1 = r by omega]
  exact Nat.mul_div_cancel_left _ rpos

theorem unique_tail {a b : ℕ → ℕ}
    (skip : ∀ n, a n ∉ dangers ((range n).image a) (b n)) (m N : ℕ)
    (large : ∀ n, N ≤ n → m ≤ b n) (s t : Multiset ℕ)
    (ls : s.card ≤ m) (lt : t.card ≤ m)
    (hs : ∀ i ∈ s, N ≤ i) (ht : ∀ i ∈ t, N ≤ i)
    (eq : (s.map a).sum = (t.map a).sum) : s = t := by
  induction m generalizing s t with
  | zero =>
    rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ls),
        Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero lt)]
  | succ m ih =>
    by_cases h : ∃ i, i ∈ s ∧ i ∈ t
    · obtain ⟨i,h1,h2⟩ := h
      obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem h1
      obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem h2
      rw [Multiset.card_cons] at ls lt
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons] at eq
      have he := ih (fun n hn => (Nat.le_succ _).trans (large n hn))
        u v (by omega) (by omega) (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
        (fun i hi => ht i (Multiset.mem_cons_of_mem hi)) (Nat.add_left_cancel eq)
      rw [he]
    let S := s.toFinset ∪ t.toFinset
    have memS (i : ℕ) : i ∈ S ↔ i ∈ s ∨ i ∈ t := by simp [S]
    by_cases ne : S.Nonempty
    · let n := S.max' ne
      have bel := (memS n).mp (max'_mem S ne)
      have lim := large n (bel.elim (hs n) (ht n))
      have us (i : ℕ) (hi : i ∈ s) : i ≤ n := le_max' S i ((memS i).mpr (Or.inl hi))
      have ut (i : ℕ) (hi : i ∈ t) : i ≤ n := le_max' S i ((memS i).mpr (Or.inr hi))
      rcases bel with ns|nt
      · exact (impossible (skip n) (ls.trans lim) (lt.trans lim) us ut ns
          (fun nt => h ⟨n,ns,nt⟩) eq).elim
      · exact (impossible (skip n) (lt.trans lim) (ls.trans lim) ut us nt
          (fun ns => h ⟨n,ns,nt⟩) eq.symm).elim
    have he : s = 0 := Multiset.eq_zero_of_forall_notMem
      (fun i hi => ne ⟨i,(memS i).mpr (Or.inl hi)⟩)
    have hf : t = 0 := Multiset.eq_zero_of_forall_notMem
      (fun i hi => ne ⟨i,(memS i).mpr (Or.inr hi)⟩)
    exact he.trans hf.symm

end SignedSieve.Windows

open SignedSieve SignedSieve.Windows

/-- A single sequence with unique multiset sums of every fixed order on a tail.
For all i ≤ 64 one may start at the very first term. -/
theorem squarefree_sums_all_orders (z x : ℕ → ℕ) (start : ∀ n, sizeZ 64 ≤ z n)
    (rate : ∀ n : ℕ, 2^146 ≤ n → exp (2^19 * √((n:ℝ) / log n)) ≤ (z n : ℝ))
    (dis : ∀ n, x n+(z n)^128 ≤ x (n+1))
    (high : ∀ n, x n+(z n)^128 ≤ (z n)^367) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ n, 0 < a n ∧ a n % 4 = 1 ∧ Squarefree (a n)) ∧
      (∀ i j, Squarefree (a i + a j)) ∧
      (∀ n, x n ≤ a n ∧ a n < x n+(z n)^128) ∧
      (∀ i N : ℕ, (i ≤ 64 ∨ target i ≤ N) → ∀ s t : Multiset ℕ,
        s.card ≤ 2^i → t.card ≤ 2^i → (∀ r ∈ s, N ≤ r) → (∀ r ∈ t, N ≤ r) →
        (s.map a).sum = (t.map a).sum → s = t) := by
  choose j hj ht hz using (show ∀ n, ∃ k : ℕ, 64 ≤ k ∧ n < target k ∧ sizeZ k ≤ z n
    from room_of_bound start rate)
  obtain ⟨a,ha,hp,hs,hw,hskip⟩ := squarefree_sums_windows z x start rate dis high
    (fun n D => dangers D (2^(j n))) (fun n _ hd => danger_budget (hj n) (ht n) (hz n) hd)
  refine ⟨a,ha,hp,hs,hw,?_⟩
  intro i N h
  apply unique_tail (b := fun n => 2^(j n)) hskip
  intro n hn
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rcases h with h|h
  · exact h.trans (hj n)
  · exact le_of_not_ge (fun e => (ht n).not_ge ((target_mono e).trans (h.trans hn)))
