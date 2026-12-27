import SquarefreeSums.Windows.Cost
import SquarefreeSums.Inclusion

/-! Weighted exclusion on the prescribed window. The error in its unweighted count is at most two. -/

noncomputable section
open Finset
namespace SignedSieve.Windows

theorem weight_expansion (ω : Coins) (s : Finset ℕ) (Z X d a : ℕ) :
    ∑ x ∈ row Z X d a, weight ω s x = ∑ t ∈ s.powerset, bias ω t Z X d a := by
  simp only [weight, prod_one_add, bias, character]
  exact sum_comm

theorem Good.row_bound {P : Finset ℕ} {Z X : ℕ} {ω : Coins}
    (h : Good P Z X ω) (h4 : 4 ≤ Z) (hz : 2^P.card ≤ Z) {s : Finset ℕ} (hs : s ⊆ P)
    {d a : ℕ} (hd : 0 < d) (hD : d < Z^12) (co : d.Coprime (period s))
    (ha : a < d) :
    |(∑ x ∈ row Z X d a, weight ω s x) - (Z:ℝ)^128/d| ≤ (Z:ℝ)^81 := by
  have hZ : (1:ℝ) ≤ Z := by
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := P.card)).trans hz
  have he : |bias ω ∅ Z X d a - (Z:ℝ)^128/d| ≤ 2 := by
    have hv := card_row_bounds (Z := Z) (X := X) hd ha
    simpa only [bias, character, prod_empty, sum_const, nsmul_eq_mul, mul_one] using hv
  have hmem : (∅ : Finset ℕ) ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  let g (t : Finset ℕ) := if t = ∅ then (Z:ℝ)^128/d else 0
  have hg : ∑ t ∈ s.powerset, g t = (Z:ℝ)^128/d := by simp [g, hmem]
  rw [weight_expansion, ← hg, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ s.powerset, (Z:ℝ)^80 := by
      refine sum_le_sum fun t ht => ?_
      by_cases hn : t = ∅
      · subst t
        simp only [g, if_true]
        exact he.trans ((show (2:ℝ) ≤ Z by exact_mod_cast (show 2 ≤ Z by omega)).trans
          (le_self_pow₀ hZ (by decide)))
      · have hts := mem_powerset.mp ht
        have hc : d.Coprime (period t) := by
          apply Nat.coprime_prod_right_iff.mpr
          exact fun p hp => Nat.coprime_prod_right_iff.mp co p (hts hp)
        simp only [g, if_neg hn, sub_zero]
        exact h t (hts.trans hs) (nonempty_iff_ne_empty.mpr hn) d hd hD hc a ha
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, pow_succ (Z:ℝ) 80, mul_comm ((Z:ℝ)^80)]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card hs)).trans hz)
        (by positivity)

def slice (b : Bans) (F : Finset ℕ) (Z X d a : ℕ) : Finset ℕ :=
  (row Z X d a).filter fun x => ∀ p ∈ F, x % (p^2) ∉ b p

@[simp] theorem mem_slice {b : Bans} {F : Finset ℕ} {Z X d a x : ℕ} :
    x ∈ slice b F Z X d a ↔ x ∈ row Z X d a ∧ ∀ p ∈ F, x % (p^2) ∉ b p :=
  mem_filter

def mass (ω : Coins) (s : Finset ℕ) (b : Bans) (F : Finset ℕ) (Z X d a : ℕ) : ℝ :=
  ∑ x ∈ slice b F Z X d a, weight ω s x

theorem mass_nonneg (ω : Coins) (s : Finset ℕ) (b : Bans) (F : Finset ℕ) (Z X d a : ℕ) :
    0 ≤ mass ω s b F Z X d a := sum_nonneg fun _ _ => weight_nonneg _ _ _

theorem mass_le_total (ω : Coins) (s : Finset ℕ) (b : Bans) (F : Finset ℕ) (Z X d a : ℕ) :
    mass ω s b F Z X d a ≤ ∑ x ∈ row Z X d a, weight ω s x :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => weight_nonneg _ _ _)

theorem slice_join {d p a r : ℕ} (b : Bans) (F : Finset ℕ) (Z X : ℕ)
    (co : d.Coprime (p^2)) (ha : a < d) (hr : r < p^2) :
    (slice b F Z X d a).filter (fun x => x % (p^2) = r) =
      slice b F Z X (d * p^2) (joinRow co a r) := by
  obtain ⟨h1,h2⟩ := joinRow_eq co ha hr
  have hlt : joinRow co a r < d * p^2 :=
    Nat.mod_lt _ (mul_pos (Nat.zero_lt_of_lt ha) (Nat.zero_lt_of_lt hr))
  unfold slice
  rw [filter_comm, row_eq_crt Z X co h1 h2 hlt]

theorem fiber_mass {d p a r : ℕ} (ω : Coins) (s : Finset ℕ) (b : Bans)
    (F : Finset ℕ) (Z X : ℕ) (co : d.Coprime (p^2)) (ha : a < d) (hr : r < p^2) :
    ∑ x ∈ (slice b F Z X d a).filter (fun x => x % (p^2) = r), weight ω s x =
      localWeight ω s p r * mass ω (s.erase p) b F Z X (d * p^2) (joinRow co a r) := by
  rw [mass, ← slice_join b F Z X co ha hr, mul_sum]
  apply sum_congr rfl
  intro x hx
  have hc := (mem_filter.mp hx).2
  have he : localWeight ω s p x = localWeight ω s p r := by
    simp only [localWeight, ← hc, bitSign_mod]
  rw [weight_erase ω s p x, he]

theorem mass_split {d p a : ℕ} (ω : Coins) (s : Finset ℕ) (b : Bans)
    (F : Finset ℕ) (Z X : ℕ) (co : d.Coprime (p^2)) (ha : a < d)
    (hb : ∀ r ∈ b p, r < p^2) :
    mass ω s b (insert p F) Z X d a = mass ω s b F Z X d a -
      ∑ r ∈ b p, localWeight ω s p r *
        mass ω (s.erase p) b F Z X (d * p^2) (joinRow co a r) := by
  have h1 : slice b (insert p F) Z X d a =
      (slice b F Z X d a).filter (fun x => x % (p^2) ∉ b p) := by
    ext x
    simp only [mem_slice, mem_filter, forall_mem_insert]
    tauto
  have h2 : ∑ r ∈ b p, localWeight ω s p r *
        mass ω (s.erase p) b F Z X (d * p^2) (joinRow co a r) =
      ∑ x ∈ slice b F Z X d a, if x % (p^2) ∈ b p then weight ω s x else 0 := by
    calc
      _ = ∑ r ∈ b p, ∑ x ∈ slice b F Z X d a,
          if x % (p^2) = r then weight ω s x else 0 := by
        refine sum_congr rfl fun r hr => ?_
        rw [← sum_filter, fiber_mass ω s b F Z X co ha (hb r hr)]
      _ = _ := by rw [sum_comm]; simp
  rw [h2, mass, mass, h1, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x % (p^2) ∈ b p <;> simp [hx]

end SignedSieve.Windows
