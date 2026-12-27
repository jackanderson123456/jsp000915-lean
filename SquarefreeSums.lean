import SquarefreeSums.Growth

/-!
# An infinite sequence with squarefree pairwise sums

The index starts at 0. The sum condition includes equal indices. The estimate
is uniform on the tail and holds for the same increasing sequence at every
scale. The statement leaves the question of polynomial growth open.
-/

open Real
open SignedSieve

/-- The proposed infinite-sequence rate in van Doorn and Tao, §1.3.
The function `below a x` counts values of a strictly below x. -/
theorem squarefree_sums_quantitative :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ i, 0 < a i ∧ a i % 4 = 1 ∧ Squarefree (a i)) ∧
      (∀ i j, Squarefree (a i + a j)) ∧
      (∀ n : ℕ, 2^146 ≤ n →
        (a n : ℝ) < exp (2^26 * √((n:ℝ) / log n))) ∧
      (∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
        (log (x:ℝ))^2 * log (log x) ≤ 2^50 * (below a x : ℝ)) ∧
      (∀ c : ℝ, 1 < c → ∃ N : ℕ, ∀ n ≥ N, (a n : ℝ) < c^n) := by
  obtain ⟨a,h⟩ := blocks_exist
  have h64 : target 64 = 2^146 := by norm_num [target,L]
  refine ⟨a,h.strict,?_,h.sums,?_,⟨sizeX 64,?_⟩,?_⟩
  · intro i
    exact ⟨h.positive i,h.congr i,fun x hx => h.sums i i x (dvd_add hx hx)⟩
  · exact fun _ hn => h.growth (h64.symm ▸ hn)
  · exact fun _ hx => h.uniform hx
  · exact h.subexponential

/-- The direct answer to the exponential-growth question on p. 179:
one sequence beats every fixed geometric rate. -/
theorem erdos_1103_subexponential :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
      (∀ i j, Squarefree (a i + a j)) ∧
      ∀ c : ℝ, 1 < c → ∃ N : ℕ, ∀ n ≥ N, (a n : ℝ) < c^n := by
  obtain ⟨a,h⟩ := blocks_exist
  exact ⟨a,h.strict,h.positive,h.sums,h.subexponential⟩
