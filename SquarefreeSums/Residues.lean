import SquarefreeSums.Weights

noncomputable section
open Finset
namespace SignedSieve

/-! Exact deletion of one prime from a weighted sieve. -/

abbrev Bans := ℕ → Finset ℕ

def slice (b : Bans) (F : Finset ℕ) (X d a : ℕ) : Finset ℕ :=
  (row X d a).filter fun x => ∀ p ∈ F, x % (p^2) ∉ b p

@[simp] theorem mem_slice {b : Bans} {F : Finset ℕ} {X d a x : ℕ} :
    x ∈ slice b F X d a ↔ x ∈ row X d a ∧ ∀ p ∈ F, x % (p^2) ∉ b p :=
  mem_filter

def mass (ω : Coins) (s : Finset ℕ) (b : Bans) (F : Finset ℕ) (X d a : ℕ) : ℝ :=
  ∑ x ∈ slice b F X d a, weight ω s x

theorem mass_nonneg (ω : Coins) (s : Finset ℕ) (b : Bans) (F : Finset ℕ) (X d a : ℕ) :
    0 ≤ mass ω s b F X d a := sum_nonneg fun _ _ => weight_nonneg _ _ _

theorem mass_le_total (ω : Coins) (s : Finset ℕ) (b : Bans) (F : Finset ℕ) (X d a : ℕ) :
    mass ω s b F X d a ≤ ∑ x ∈ row X d a, weight ω s x :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => weight_nonneg _ _ _)

def share (ω : Coins) (s : Finset ℕ) (b : Bans) (p : ℕ) : ℝ :=
  (∑ r ∈ b p, localWeight ω s p r) / (p:ℝ)^2

theorem share_nonneg (ω : Coins) (s : Finset ℕ) (b : Bans) (p : ℕ) :
    0 ≤ share ω s b p :=
  div_nonneg (sum_nonneg fun _ _ => (localWeight_bounds _ _ _ _).1) (sq_nonneg _)

theorem share_bound (ω : Coins) (s : Finset ℕ) (b : Bans) (p : ℕ) :
    share ω s b p ≤ (2:ℝ) * (b p).card / (p:ℝ)^2 := by
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  apply (sum_le_sum (s := b p) (fun r _ => (localWeight_bounds ω s p r).2)).trans
  simp [mul_comm]

theorem share_erase {ω : Coins} {s : Finset ℕ} {b : Bans} {p q : ℕ} (hn : q ≠ p) :
    share ω (s.erase p) b q = share ω s b q := by simp [share, localWeight, hn]

def joinRow {d p : ℕ} (co : d.Coprime (p^2)) (a r : ℕ) : ℕ :=
  (Nat.chineseRemainder co a r).val % (d * p^2)

theorem joinRow_lt {d p : ℕ} (co : d.Coprime (p^2)) (hd : 0 < d) (hp : 0 < p)
    (a r : ℕ) : joinRow co a r < d * p^2 :=
  Nat.mod_lt _ (mul_pos hd (pow_pos hp 2))

theorem joinRow_eq {d p a r : ℕ} (co : d.Coprime (p^2)) (ha : a < d) (hr : r < p^2) :
    joinRow co a r % d = a ∧ joinRow co a r % (p^2) = r := by
  obtain ⟨h1,h2⟩ := (Nat.chineseRemainder co a r).property
  unfold joinRow
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  exact ⟨Eq.trans h1 (Nat.mod_eq_of_lt ha), Eq.trans h2 (Nat.mod_eq_of_lt hr)⟩

theorem slice_join {d p a r : ℕ} (b : Bans) (F : Finset ℕ) (X : ℕ)
    (co : d.Coprime (p^2)) (ha : a < d) (hr : r < p^2) :
    (slice b F X d a).filter (fun x => x % (p^2) = r) =
      slice b F X (d * p^2) (joinRow co a r) := by
  obtain ⟨h1,h2⟩ := joinRow_eq co ha hr
  have hlt : joinRow co a r < d * p^2 :=
    Nat.mod_lt _ (mul_pos (Nat.zero_lt_of_lt ha) (Nat.zero_lt_of_lt hr))
  unfold slice
  rw [filter_comm, row_eq_crt X co h1 h2 hlt]

theorem fiber_mass {d p a r : ℕ} (ω : Coins) (s : Finset ℕ) (b : Bans)
    (F : Finset ℕ) (X : ℕ) (co : d.Coprime (p^2)) (ha : a < d) (hr : r < p^2) :
    ∑ x ∈ (slice b F X d a).filter (fun x => x % (p^2) = r), weight ω s x =
      localWeight ω s p r * mass ω (s.erase p) b F X (d * p^2) (joinRow co a r) := by
  rw [mass, ← slice_join b F X co ha hr, mul_sum]
  apply sum_congr rfl
  intro x hx
  have hc := (mem_filter.mp hx).2
  have he : localWeight ω s p x = localWeight ω s p r := by
    simp only [localWeight, ← hc, bitSign_mod]
  rw [weight_erase ω s p x, he]

theorem mass_split {d p a : ℕ} (ω : Coins) (s : Finset ℕ) (b : Bans)
    (F : Finset ℕ) (X : ℕ) (co : d.Coprime (p^2)) (ha : a < d)
    (hb : ∀ r ∈ b p, r < p^2) :
    mass ω s b (insert p F) X d a = mass ω s b F X d a -
      ∑ r ∈ b p, localWeight ω s p r *
        mass ω (s.erase p) b F X (d * p^2) (joinRow co a r) := by
  have h1 : slice b (insert p F) X d a =
      (slice b F X d a).filter (fun x => x % (p^2) ∉ b p) := by
    ext x
    simp only [mem_slice, mem_filter, forall_mem_insert]
    tauto
  have h2 : ∑ r ∈ b p, localWeight ω s p r *
        mass ω (s.erase p) b F X (d * p^2) (joinRow co a r) =
      ∑ x ∈ slice b F X d a, if x % (p^2) ∈ b p then weight ω s x else 0 := by
    calc
      _ = ∑ r ∈ b p, ∑ x ∈ slice b F X d a,
          if x % (p^2) = r then weight ω s x else 0 := by
        refine sum_congr rfl fun r hr => ?_
        rw [← sum_filter, fiber_mass ω s b F X co ha (hb r hr)]
      _ = _ := by rw [sum_comm]; simp
  rw [h2, mass, mass, h1, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x % (p^2) ∈ b p <;> simp [hx]

end SignedSieve
