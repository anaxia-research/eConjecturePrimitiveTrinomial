import Mathlib

/-!
# Caged subsequences in cycles of full length

For a map `f : ℕ → ℕ` and positions `i ≤ j`, `cnt f i j` is the number of positions `k` with
`i ≤ k ≤ j` and `f k` between `f i` and `f j` (both ends included). When `f` is a permutation of
`{1, …, n}` in one-line notation, `c(f)` is the maximum of `cnt f i j` over `1 ≤ i < j ≤ n`
(the length of a longest caged subsequence of Balachandran, Ramdas and Shankar).

Main results:
* `five_term`: the five-term inequality, which gives `c(f) ≥ ⌊n/5⌋ + 2` for every permutation
  (`caged_lower`);
* `piKm_cycle`, `cnt_piKm_le`: for `K ≥ 2` and `m ≤ K - 2` the permutation `piKm K m` of
  `{1, …, 4K+m}` is a single cycle of length `4K+m` and has `c ≤ K + 1`;
* `cyc_exact`: for `n ≥ 5` with `n % 5 ≠ 4` the minimum of `c` over the `n`-cycles of
  `{1, …, n}` is `⌊n/5⌋ + 2`.
-/

set_option linter.unusedVariables false

namespace LatticePaths.Caged

open Finset

/-- the number of positions `k ∈ [i, j]` whose value lies between `f i` and `f j` -/
def cnt (f : ℕ → ℕ) (i j : ℕ) : ℕ :=
  ((Icc i j).filter (fun k => min (f i) (f j) ≤ f k ∧ f k ≤ max (f i) (f j))).card

/-- a finite union of integer intervals -/
def ivs : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | p :: l => Icc p.1 p.2 ∪ ivs l

/-- the total length of a list of intervals -/
def len : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: l => (p.2 + 1 - p.1) + len l

theorem card_ivs_le : ∀ l : List (ℕ × ℕ), (ivs l).card ≤ len l
  | [] => by simp [ivs, len]
  | p :: l => by
      simp only [ivs, len]
      calc (Icc p.1 p.2 ∪ ivs l).card ≤ (Icc p.1 p.2).card + (ivs l).card := card_union_le _ _
        _ ≤ (p.2 + 1 - p.1) + len l := by
          rw [Nat.card_Icc]; exact Nat.add_le_add_left (card_ivs_le l) _

/-- if every counted position lies in a union of intervals, `cnt` is at most their length -/
theorem cnt_le_len (f : ℕ → ℕ) (i j : ℕ) (l : List (ℕ × ℕ))
    (h : ∀ k, i ≤ k → k ≤ j → min (f i) (f j) ≤ f k → f k ≤ max (f i) (f j) → k ∈ ivs l) :
    cnt f i j ≤ len l := by
  refine le_trans (card_le_card ?_) (card_ivs_le l)
  intro k hk
  simp only [mem_filter, mem_Icc] at hk
  exact h k hk.1.1 hk.1.2 hk.2.1 hk.2.2

theorem cnt_le_width (f : ℕ → ℕ) (i j : ℕ) : cnt f i j ≤ j + 1 - i := by
  unfold cnt
  exact (card_filter_le _ _).trans (by rw [Nat.card_Icc])

/-! ## The cycles `piKm K m`

Positions `1, …, 4K+m` are cut into seven pieces. In one-line notation `piKm K m` is
`2K+m+1, …, 3K+m-1, 2K+m, 3K+m | K-1, …, 1 | 2K, …, 2K+m-1 | 4K+m, …, 3K+m+1 | K, …, 2K-1`. -/

/-- the cycle `π_{K,m}` of the paper, as a map on `ℕ` (only `1 ≤ k ≤ 4K+m` matters) -/
def piKm (K m k : ℕ) : ℕ :=
  if k + 1 ≤ K then 2 * K + m + k
  else if k = K then 2 * K + m
  else if k = K + 1 then 3 * K + m
  else if k ≤ 2 * K then 2 * K + 1 - k
  else if k ≤ 2 * K + m then k - 1
  else if k ≤ 3 * K + m then 6 * K + 2 * m + 1 - k
  else k - 2 * K - m - 1

theorem val_cases (K m k : ℕ) (hK : 2 ≤ K) (hk1 : 1 ≤ k) (hk2 : k ≤ 4 * K + m) :
    (1 ≤ k ∧ k + 1 ≤ K ∧ piKm K m k = 2 * K + m + k) ∨
    (k = K ∧ piKm K m k = 2 * K + m) ∨
    (k = K + 1 ∧ piKm K m k = 3 * K + m) ∨
    (K + 2 ≤ k ∧ k ≤ 2 * K ∧ piKm K m k = 2 * K + 1 - k) ∨
    (2 * K + 1 ≤ k ∧ k ≤ 2 * K + m ∧ piKm K m k = k - 1) ∨
    (2 * K + m + 1 ≤ k ∧ k ≤ 3 * K + m ∧ piKm K m k = 6 * K + 2 * m + 1 - k) ∨
    (3 * K + m + 1 ≤ k ∧ k ≤ 4 * K + m ∧ piKm K m k = k - 2 * K - m - 1) := by
  unfold piKm; split_ifs <;> omega

theorem cnt_le_L1_P2 (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : 1 ≤ i ∧ i + 1 ≤ K) (hj : j = K)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m + i := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 2 * K + m := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_L1_P3 (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : 1 ≤ i ∧ i + 1 ≤ K) (hj : j = K + 1)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m + i := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 3 * K + m := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, K - 1), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_L1_D (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : 1 ≤ i ∧ i + 1 ≤ K) (hj : K + 2 ≤ j ∧ j ≤ 2 * K)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m + i := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 2 * K + 1 - j := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (K, K), (K + 2, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_L1_M (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : 1 ≤ i ∧ i + 1 ≤ K) (hj : 2 * K + 1 ≤ j ∧ j ≤ 2 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m + i := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = j - 1 := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (K, K), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_L1_U (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : 1 ≤ i ∧ i + 1 ≤ K) (hj : 2 * K + m + 1 ≤ j ∧ j ≤ 3 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m + i := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 6 * K + 2 * m + 1 - j := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, K - 1), (K + 1, K + 1), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_L1_R (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : 1 ≤ i ∧ i + 1 ≤ K) (hj : 3 * K + m + 1 ≤ j ∧ j ≤ 4 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m + i := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = j - 2 * K - m - 1 := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (K, K), (2 * K + 1, 2 * K + m), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_P2_P3 (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : i = K) (hj : j = K + 1)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 3 * K + m := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_P2_D (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : i = K) (hj : K + 2 ≤ j ∧ j ≤ 2 * K)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 2 * K + 1 - j := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (K + 2, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_P2_M (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : i = K) (hj : 2 * K + 1 ≤ j ∧ j ≤ 2 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = j - 1 := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_P2_U (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : i = K) (hj : 2 * K + m + 1 ≤ j ∧ j ≤ 3 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 6 * K + 2 * m + 1 - j := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (K + 1, K + 1), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_P2_R (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : i = K) (hj : 3 * K + m + 1 ≤ j ∧ j ≤ 4 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + m := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = j - 2 * K - m - 1 := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (2 * K + 1, 2 * K + m), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_P3_D (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : i = K + 1) (hj : K + 2 ≤ j ∧ j ≤ 2 * K)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 3 * K + m := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 2 * K + 1 - j := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (K + 2, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_P3_M (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : i = K + 1) (hj : 2 * K + 1 ≤ j ∧ j ≤ 2 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 3 * K + m := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = j - 1 := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_P3_U (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : i = K + 1) (hj : 2 * K + m + 1 ≤ j ∧ j ≤ 3 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 3 * K + m := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 6 * K + 2 * m + 1 - j := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_P3_R (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : i = K + 1) (hj : 3 * K + m + 1 ≤ j ∧ j ≤ 4 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 3 * K + m := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = j - 2 * K - m - 1 := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (2 * K + 1, 2 * K + m), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_D_M (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : K + 2 ≤ i ∧ i ≤ 2 * K) (hj : 2 * K + 1 ≤ j ∧ j ≤ 2 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + 1 - i := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = j - 1 := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (2 * K + 1, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_D_U (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : K + 2 ≤ i ∧ i ≤ 2 * K) (hj : 2 * K + m + 1 ≤ j ∧ j ≤ 3 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + 1 - i := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 6 * K + 2 * m + 1 - j := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (2 * K + 1, 2 * K + m), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_D_R (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : K + 2 ≤ i ∧ i ≤ 2 * K) (hj : 3 * K + m + 1 ≤ j ∧ j ≤ 4 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 2 * K + 1 - i := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = j - 2 * K - m - 1 := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (3 * K + m + 1, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_M_U (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : 2 * K + 1 ≤ i ∧ i ≤ 2 * K + m) (hj : 2 * K + m + 1 ≤ j ∧ j ≤ 3 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = i - 1 := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = 6 * K + 2 * m + 1 - j := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, 2 * K + m), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_M_R (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : 2 * K + 1 ≤ i ∧ i ≤ 2 * K + m) (hj : 3 * K + m + 1 ≤ j ∧ j ≤ 4 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = i - 1 := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = j - 2 * K - m - 1 := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, i), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_le_U_R (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : 2 * K + m + 1 ≤ i ∧ i ≤ 3 * K + m) (hj : 3 * K + m + 1 ≤ j ∧ j ≤ 4 * K + m)
    (hij : i < j) : cnt (piKm K m) i j ≤ K + 1 := by
  have hfi : piKm K m i = 6 * K + 2 * m + 1 - i := by
    rcases val_cases K m i hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have hfj : piKm K m j = j - 2 * K - m - 1 := by
    rcases val_cases K m j hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  refine (cnt_le_len (piKm K m) i j [(i, 3 * K + m), (j, j)] ?_).trans ?_
  · intro k hik hkj hlo hhi
    simp only [ivs, Finset.mem_union, Finset.mem_Icc, Finset.notMem_empty, or_false]
    rcases val_cases K m k hK (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  · simp only [len]; omega

theorem cnt_piKm_le (K m i j : ℕ) (hK : 2 ≤ K) (hm : m + 2 ≤ K) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ 4 * K + m) : cnt (piKm K m) i j ≤ K + 1 := by
  have pi : (1 ≤ i ∧ i + 1 ≤ K) ∨ (i = K) ∨ (i = K + 1) ∨ (K + 2 ≤ i ∧ i ≤ 2 * K) ∨ (2 * K + 1 ≤ i ∧ i ≤ 2 * K + m) ∨ (2 * K + m + 1 ≤ i ∧ i ≤ 3 * K + m) ∨ (3 * K + m + 1 ≤ i ∧ i ≤ 4 * K + m) := by omega
  have pj : (1 ≤ j ∧ j + 1 ≤ K) ∨ (j = K) ∨ (j = K + 1) ∨ (K + 2 ≤ j ∧ j ≤ 2 * K) ∨ (2 * K + 1 ≤ j ∧ j ≤ 2 * K + m) ∨ (2 * K + m + 1 ≤ j ∧ j ≤ 3 * K + m) ∨ (3 * K + m + 1 ≤ j ∧ j ≤ 4 * K + m) := by omega
  rcases pi with hpi | hpi | hpi | hpi | hpi | hpi | hpi <;>
    rcases pj with hpj | hpj | hpj | hpj | hpj | hpj | hpj
  · exact (cnt_le_width _ _ _).trans (by omega)
  · exact cnt_le_L1_P2 K m i j hK hm hpi hpj hij
  · exact cnt_le_L1_P3 K m i j hK hm hpi hpj hij
  · exact cnt_le_L1_D K m i j hK hm hpi hpj hij
  · exact cnt_le_L1_M K m i j hK hm hpi hpj hij
  · exact cnt_le_L1_U K m i j hK hm hpi hpj hij
  · exact cnt_le_L1_R K m i j hK hm hpi hpj hij
  · omega
  · exact (cnt_le_width _ _ _).trans (by omega)
  · exact cnt_le_P2_P3 K m i j hK hm hpi hpj hij
  · exact cnt_le_P2_D K m i j hK hm hpi hpj hij
  · exact cnt_le_P2_M K m i j hK hm hpi hpj hij
  · exact cnt_le_P2_U K m i j hK hm hpi hpj hij
  · exact cnt_le_P2_R K m i j hK hm hpi hpj hij
  · omega
  · omega
  · exact (cnt_le_width _ _ _).trans (by omega)
  · exact cnt_le_P3_D K m i j hK hm hpi hpj hij
  · exact cnt_le_P3_M K m i j hK hm hpi hpj hij
  · exact cnt_le_P3_U K m i j hK hm hpi hpj hij
  · exact cnt_le_P3_R K m i j hK hm hpi hpj hij
  · omega
  · omega
  · omega
  · exact (cnt_le_width _ _ _).trans (by omega)
  · exact cnt_le_D_M K m i j hK hm hpi hpj hij
  · exact cnt_le_D_U K m i j hK hm hpi hpj hij
  · exact cnt_le_D_R K m i j hK hm hpi hpj hij
  · omega
  · omega
  · omega
  · omega
  · exact (cnt_le_width _ _ _).trans (by omega)
  · exact cnt_le_M_U K m i j hK hm hpi hpj hij
  · exact cnt_le_M_R K m i j hK hm hpi hpj hij
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact (cnt_le_width _ _ _).trans (by omega)
  · exact cnt_le_U_R K m i j hK hm hpi hpj hij
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact (cnt_le_width _ _ _).trans (by omega)

/-! ## `piKm K m` is a permutation of `{1, …, 4K+m}` and a single cycle -/

theorem piKm_maps (K m k : ℕ) (hK : 2 ≤ K) (hk1 : 1 ≤ k) (hk2 : k ≤ 4 * K + m) :
    1 ≤ piKm K m k ∧ piKm K m k ≤ 4 * K + m := by
  rcases val_cases K m k hK hk1 hk2 with h | h | h | h | h | h | h <;> omega

theorem piKm_inj (K m a b : ℕ) (hK : 2 ≤ K) (ha1 : 1 ≤ a) (ha2 : a ≤ 4 * K + m) (hb1 : 1 ≤ b)
    (hb2 : b ≤ 4 * K + m) (h : piKm K m a = piKm K m b) : a = b := by
  rcases val_cases K m a hK ha1 ha2 with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases val_cases K m b hK hb1 hb2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega

/-- the orbit of `1` under `piKm K m`, listed in order: `orb K m s = (piKm K m)^[s] 1` -/
def orb (K m s : ℕ) : ℕ :=
  if s < 4 * (K - 2) then
    (if s % 4 = 0 then s / 4 + 1
     else if s % 4 = 1 then 2 * K + m + (s / 4 + 1)
     else if s % 4 = 2 then 4 * K + m - s / 4
     else 2 * K - (s / 4 + 1))
  else if s = 4 * K - 8 then K - 1
  else if s = 4 * K - 7 then 3 * K + m - 1
  else if s = 4 * K - 6 then 3 * K + m + 2
  else if s = 4 * K - 5 then K + 1
  else if s = 4 * K - 4 then 3 * K + m
  else if s = 4 * K - 3 then 3 * K + m + 1
  else if s = 4 * K - 2 then K
  else 6 * K + m - 1 - s

theorem orb_spec (K m s : ℕ) (hK : 2 ≤ K) (hs : s < 4 * K + m) :
    (s < 4 * (K - 2) ∧ s % 4 = 0 ∧ orb K m s = s / 4 + 1) ∨
    (s < 4 * (K - 2) ∧ s % 4 = 1 ∧ orb K m s = 2 * K + m + (s / 4 + 1)) ∨
    (s < 4 * (K - 2) ∧ s % 4 = 2 ∧ orb K m s = 4 * K + m - s / 4) ∨
    (s < 4 * (K - 2) ∧ s % 4 = 3 ∧ orb K m s = 2 * K - (s / 4 + 1)) ∨
    (s = 4 * K - 8 ∧ orb K m s = K - 1) ∨
    (s = 4 * K - 7 ∧ orb K m s = 3 * K + m - 1) ∨
    (s = 4 * K - 6 ∧ orb K m s = 3 * K + m + 2) ∨
    (s = 4 * K - 5 ∧ orb K m s = K + 1) ∨
    (s = 4 * K - 4 ∧ orb K m s = 3 * K + m) ∨
    (s = 4 * K - 3 ∧ orb K m s = 3 * K + m + 1) ∨
    (s = 4 * K - 2 ∧ orb K m s = K) ∨
    (4 * K - 1 ≤ s ∧ orb K m s = 6 * K + m - 1 - s) := by
  have key : ∀ v, orb K m s = v →
      (s < 4 * (K - 2) ∧ s % 4 = 0 ∧ v = s / 4 + 1) ∨
      (s < 4 * (K - 2) ∧ s % 4 = 1 ∧ v = 2 * K + m + (s / 4 + 1)) ∨
      (s < 4 * (K - 2) ∧ s % 4 = 2 ∧ v = 4 * K + m - s / 4) ∨
      (s < 4 * (K - 2) ∧ s % 4 = 3 ∧ v = 2 * K - (s / 4 + 1)) ∨
      (s = 4 * K - 8 ∧ v = K - 1) ∨ (s = 4 * K - 7 ∧ v = 3 * K + m - 1) ∨
      (s = 4 * K - 6 ∧ v = 3 * K + m + 2) ∨ (s = 4 * K - 5 ∧ v = K + 1) ∨
      (s = 4 * K - 4 ∧ v = 3 * K + m) ∨ (s = 4 * K - 3 ∧ v = 3 * K + m + 1) ∨
      (s = 4 * K - 2 ∧ v = K) ∨ (4 * K - 1 ≤ s ∧ v = 6 * K + m - 1 - s) := by
    intro v hv; unfold orb at hv
    split_ifs at hv <;> (repeat (first | (left; omega) | right)); all_goals omega
  exact key _ rfl

theorem orb_range (K m s : ℕ) (hK : 2 ≤ K) (hs : s < 4 * K + m) :
    1 ≤ orb K m s ∧ orb K m s ≤ 4 * K + m := by
  rcases orb_spec K m s hK hs with h | h | h | h | h | h | h | h | h | h | h | h <;> omega

theorem orb_zero (K m : ℕ) (hK : 2 ≤ K) : orb K m 0 = 1 := by
  rcases orb_spec K m 0 hK (by omega) with h | h | h | h | h | h | h | h | h | h | h | h <;> omega

theorem orb_step (K m s : ℕ) (hK : 2 ≤ K) (hs : s + 1 < 4 * K + m) :
    piKm K m (orb K m s) = orb K m (s + 1) := by
  have h1 := orb_spec K m s hK (by omega)
  have h2 := orb_spec K m (s + 1) hK hs
  have hr := orb_range K m s hK (by omega)
  rcases val_cases K m (orb K m s) hK hr.1 hr.2 with h | h | h | h | h | h | h <;> omega

theorem orb_last (K m : ℕ) (hK : 2 ≤ K) : piKm K m (orb K m (4 * K + m - 1)) = 1 := by
  have h1 := orb_spec K m (4 * K + m - 1) hK (by omega)
  have hr := orb_range K m (4 * K + m - 1) hK (by omega)
  rcases val_cases K m (orb K m (4 * K + m - 1)) hK hr.1 hr.2 with h | h | h | h | h | h | h <;>
    omega

theorem orb_inj (K m s t : ℕ) (hK : 2 ≤ K) (hs : s < 4 * K + m) (ht : t < 4 * K + m)
    (h : orb K m s = orb K m t) : s = t := by
  rcases orb_spec K m s hK hs with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases orb_spec K m t hK ht with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    omega

theorem iterate_piKm (K m s : ℕ) (hK : 2 ≤ K) (hs : s < 4 * K + m) :
    (piKm K m)^[s] 1 = orb K m s := by
  induction s with
  | zero => simp [orb_zero K m hK]
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih (by omega), orb_step K m s hK hs]


/-! ## Permutations and cycles of full length -/

/-- `f` restricts to a permutation of `{1, …, n}` -/
def IsPermOf (f : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ n → 1 ≤ f k ∧ f k ≤ n) ∧
  (∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → f a = f b → a = b)

/-- `f` restricts to a cycle of length `n` on `{1, …, n}`: a permutation in which every element
lies in the orbit of `1` -/
def IsFullCycle (f : ℕ → ℕ) (n : ℕ) : Prop :=
  IsPermOf f n ∧ ∀ x, 1 ≤ x → x ≤ n → ∃ s < n, f^[s] 1 = x

theorem IsPermOf.surj {f : ℕ → ℕ} {n : ℕ} (h : IsPermOf f n) (v : ℕ) (hv1 : 1 ≤ v)
    (hv2 : v ≤ n) : ∃ k, 1 ≤ k ∧ k ≤ n ∧ f k = v := by
  have hs : Set.SurjOn f (Icc 1 n : Finset ℕ) (Icc 1 n : Finset ℕ) := by
    refine surjOn_of_injOn_of_card_le f ?_ ?_ le_rfl
    · intro k hk
      simp only [coe_Icc, Set.mem_Icc] at hk ⊢
      exact h.1 k hk.1 hk.2
    · intro a ha b hb hab
      simp only [coe_Icc, Set.mem_Icc] at ha hb
      exact h.2 a b ha.1 ha.2 hb.1 hb.2 hab
  obtain ⟨k, hk, hfk⟩ := hs (by simp only [coe_Icc, Set.mem_Icc]; exact ⟨hv1, hv2⟩)
  simp only [coe_Icc, Set.mem_Icc] at hk
  exact ⟨k, hk.1, hk.2, hfk⟩

theorem piKm_isFullCycle (K m : ℕ) (hK : 2 ≤ K) : IsFullCycle (piKm K m) (4 * K + m) := by
  refine ⟨⟨fun k h1 h2 => piKm_maps K m k hK h1 h2,
    fun a b ha1 ha2 hb1 hb2 h => piKm_inj K m a b hK ha1 ha2 hb1 hb2 h⟩, ?_⟩
  intro x hx1 hx2
  have hs : Set.SurjOn (orb K m) (range (4 * K + m) : Finset ℕ) (Icc 1 (4 * K + m) : Finset ℕ) := by
    refine surjOn_of_injOn_of_card_le (orb K m) ?_ ?_ (by simp)
    · intro s hs
      simp only [coe_range, Set.mem_Iio, coe_Icc, Set.mem_Icc] at hs ⊢
      exact orb_range K m s hK hs
    · intro s hs t ht hst
      simp only [coe_range, Set.mem_Iio] at hs ht
      exact orb_inj K m s t hK hs ht hst
  obtain ⟨s, hs', hsx⟩ := hs (by simp only [coe_Icc, Set.mem_Icc]; exact ⟨hx1, hx2⟩)
  simp only [coe_range, Set.mem_Iio] at hs'
  exact ⟨s, hs', by rw [iterate_piKm K m s hK hs', hsx]⟩

/-! ## The five-term inequality and the lower bound -/

theorem cnt_eq_sum (f : ℕ → ℕ) (n a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ n) :
    cnt f a b = ∑ k ∈ Icc 1 n,
      (if a ≤ k ∧ k ≤ b ∧ min (f a) (f b) ≤ f k ∧ f k ≤ max (f a) (f b) then 1 else 0) := by
  unfold cnt
  rw [← card_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by omega, by omega⟩, h1, h2, h3, h4⟩
  · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

set_option maxHeartbeats 2000000 in
/-- The five-term inequality (Lemma "five-term" of the paper). -/
theorem five_term (f : ℕ → ℕ) (n i0 j0 : ℕ)
    (hmaps : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ f k ∧ f k ≤ n)
    (hi0 : 1 ≤ i0) (hij : i0 < j0) (hj0 : j0 ≤ n) (hf1 : f i0 = 1) (hfn : f j0 = n) :
    n + 6 ≤ cnt f i0 j0 + cnt f 1 j0 + cnt f 1 i0 + cnt f i0 n + cnt f j0 n := by
  rw [cnt_eq_sum f n i0 j0 hi0 hj0, cnt_eq_sum f n 1 j0 le_rfl hj0, cnt_eq_sum f n 1 i0 le_rfl
    (by omega), cnt_eq_sum f n i0 n hi0 le_rfl, cnt_eq_sum f n j0 n (by omega) le_rfl,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  have h1n : (1 : ℕ) ∈ Icc 1 n := by simp only [mem_Icc]; omega
  have hi0n : i0 ∈ Icc 1 n := by simp only [mem_Icc]; omega
  have hj0n : j0 ∈ Icc 1 n := by simp only [mem_Icc]; omega
  have hnn : n ∈ Icc 1 n := by simp only [mem_Icc]; omega
  have hlow : n + 6 = ∑ k ∈ Icc 1 n, (1 + ((if k = 1 then 1 else 0) + (if k = i0 then 2 else 0) +
      (if k = j0 then 2 else 0) + (if k = n then 1 else 0))) := by
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq' _ _ _,
      sum_ite_eq' _ _ _, sum_ite_eq' _ _ _, sum_ite_eq' _ _ _]
    simp only [h1n, hi0n, hj0n, hnn, if_true, sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  rw [hlow]
  apply sum_le_sum
  intro k hk
  simp only [mem_Icc] at hk
  have hk' := hmaps k hk.1 hk.2
  have h1' := hmaps 1 le_rfl (by omega)
  have hn' := hmaps n (by omega) le_rfl
  have m1 : min 1 n = 1 := by omega
  have x1 : max 1 n = n := by omega
  have m2 : min (f 1) n = f 1 := by omega
  have x2 : max (f 1) n = n := by omega
  have m3 : min (f 1) 1 = 1 := by omega
  have x3 : max (f 1) 1 = f 1 := by omega
  have m4 : min 1 (f n) = 1 := by omega
  have x4 : max 1 (f n) = f n := by omega
  have m5 : min n (f n) = f n := by omega
  have x5 : max n (f n) = n := by omega
  have e1 : k = i0 → f k = 1 := fun h => h ▸ hf1
  have e2 : k = j0 → f k = n := fun h => h ▸ hfn
  have e3 : k = 1 → f k = f 1 := fun h => h ▸ rfl
  have e4 : k = n → f k = f n := fun h => h ▸ rfl
  have e5 : i0 = 1 → f 1 = 1 := fun h => h ▸ hf1
  have e6 : j0 = n → f n = n := fun h => h ▸ hfn
  simp only [hf1, hfn, m1, x1, m2, x2, m3, x3, m4, x4, m5, x5]
  split_ifs <;> omega

/-- `cnt` does not change when the values are reflected, `v ↦ n + 1 - v`. -/
theorem cnt_compl (f : ℕ → ℕ) (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (hmaps : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ f k ∧ f k ≤ n) :
    cnt (fun k => n + 1 - f k) a b = cnt f a b := by
  unfold cnt
  congr 1
  apply filter_congr
  intro k hk
  simp only [mem_Icc] at hk
  have := hmaps k (by omega) (by omega)
  have := hmaps a ha (by omega)
  have := hmaps b (by omega) hb
  simp only [min_def, max_def]
  split_ifs <;> omega

/-- Every permutation of `{1, …, n}`, `n ≥ 2`, has `c ≥ ⌊n/5⌋ + 2`
(Balachandran, Ramdas and Shankar; here via the five-term inequality). -/
theorem caged_lower (f : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) (hf : IsPermOf f n) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ n / 5 + 2 ≤ cnt f i j := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  obtain ⟨i0, hi1, hi2, hfi⟩ := hf.surj 1 le_rfl (by omega)
  obtain ⟨j0, hj1, hj2, hfj⟩ := hf.surj n (by omega) le_rfl
  have hne : i0 ≠ j0 := by intro h; subst h; omega
  have hdeg : ∀ a, cnt f a a ≤ 1 := fun a => (cnt_le_width f a a).trans (by omega)
  have hb : ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → cnt f a b ≤ n / 5 + 1 := by
    intro a b ha hab hbn
    rcases Nat.lt_or_ge a b with h | h
    · have := hcon a b ha h hbn; omega
    · have : a = b := by omega
      subst this; have := hdeg a; omega
  rcases Nat.lt_or_ge i0 j0 with h | h
  · have h5 := five_term f n i0 j0 hf.1 hi1 h hj2 hfi hfj
    have := hb i0 j0 hi1 h.le hj2
    have := hb 1 j0 le_rfl (by omega) hj2
    have := hb 1 i0 le_rfl hi1 hi2
    have := hb i0 n hi1 hi2 le_rfl
    have := hb j0 n hj1 hj2 le_rfl
    omega
  · have hlt : j0 < i0 := by omega
    set g : ℕ → ℕ := fun k => n + 1 - f k with hg
    have gmaps : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ g k ∧ g k ≤ n := by
      intro k h1 h2; have := hf.1 k h1 h2; simp only [hg]; omega
    have h5 := five_term g n j0 i0 gmaps hj1 hlt hi2 (by simp only [hg]; omega)
      (by simp only [hg]; omega)
    rw [cnt_compl f n j0 i0 hj1 hlt.le hi2 hf.1, cnt_compl f n 1 i0 le_rfl hi1 hi2 hf.1,
      cnt_compl f n 1 j0 le_rfl hj1 hj2 hf.1, cnt_compl f n j0 n hj1 hj2 le_rfl hf.1,
      cnt_compl f n i0 n hi1 hi2 le_rfl hf.1] at h5
    have := hb j0 i0 hj1 hlt.le hi2
    have := hb 1 i0 le_rfl hi1 hi2
    have := hb 1 j0 le_rfl hj1 hj2
    have := hb j0 n hj1 hj2 le_rfl
    have := hb i0 n hi1 hi2 le_rfl
    omega

/-! ## The minimum of `c` over cycles of full length -/

/-- one-line notation: `ofList l k` is the `k`-th entry of `l` (`k ≥ 1`) -/
def ofList (l : List ℕ) (k : ℕ) : ℕ := l.getD (k - 1) 0


/-! ## Six short cycles (kernel checks) -/

/-- a decidable form of `IsFullCycle` for a concrete map -/
theorem isFullCycle_of_check (f : ℕ → ℕ) (n : ℕ)
    (h1 : ∀ k < n + 1, 1 ≤ k → 1 ≤ f k ∧ f k ≤ n)
    (h2 : ∀ a < n + 1, ∀ b < n + 1, 1 ≤ a → 1 ≤ b → f a = f b → a = b)
    (h3 : ∀ x < n + 1, 1 ≤ x → ∃ s < n, f^[s] 1 = x) : IsFullCycle f n :=
  ⟨⟨fun k hk1 hk2 => h1 k (by omega) hk1,
    fun a b ha1 ha2 hb1 hb2 h => h2 a (by omega) b (by omega) ha1 hb1 h⟩,
    fun x hx1 hx2 => h3 x (by omega) hx1⟩

theorem small_cycle_5 : IsFullCycle (ofList [2, 3, 5, 1, 4]) 5 :=
  isFullCycle_of_check _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem small_cnt_5 : ∀ i j, 1 ≤ i → i < j → j ≤ 5 → cnt (ofList [2, 3, 5, 1, 4]) i j ≤ 3 := by
  have h : ∀ i < 6, ∀ j < 6, 1 ≤ i → i < j → cnt (ofList [2, 3, 5, 1, 4]) i j ≤ 3 := by
    decide +kernel
  exact fun i j hi hij hj => h i (by omega) j (by omega) hi hij

theorem small_cycle_6 : IsFullCycle (ofList [2, 3, 6, 5, 1, 4]) 6 :=
  isFullCycle_of_check _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem small_cnt_6 : ∀ i j, 1 ≤ i → i < j → j ≤ 6 → cnt (ofList [2, 3, 6, 5, 1, 4]) i j ≤ 3 := by
  have h : ∀ i < 7, ∀ j < 7, 1 ≤ i → i < j → cnt (ofList [2, 3, 6, 5, 1, 4]) i j ≤ 3 := by
    decide +kernel
  exact fun i j hi hij hj => h i (by omega) j (by omega) hi hij

theorem small_cycle_7 : IsFullCycle (ofList [2, 5, 7, 1, 6, 3, 4]) 7 :=
  isFullCycle_of_check _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem small_cnt_7 : ∀ i j, 1 ≤ i → i < j → j ≤ 7 → cnt (ofList [2, 5, 7, 1, 6, 3, 4]) i j ≤ 3 := by
  have h : ∀ i < 8, ∀ j < 8, 1 ≤ i → i < j → cnt (ofList [2, 5, 7, 1, 6, 3, 4]) i j ≤ 3 := by
    decide +kernel
  exact fun i j hi hij hj => h i (by omega) j (by omega) hi hij

theorem small_cycle_10 : IsFullCycle (ofList [2, 6, 9, 10, 1, 7, 8, 3, 4, 5]) 10 :=
  isFullCycle_of_check _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem small_cnt_10 : ∀ i j, 1 ≤ i → i < j → j ≤ 10 → cnt (ofList [2, 6, 9, 10, 1, 7, 8, 3, 4, 5]) i j ≤ 4 := by
  have h : ∀ i < 11, ∀ j < 11, 1 ≤ i → i < j → cnt (ofList [2, 6, 9, 10, 1, 7, 8, 3, 4, 5]) i j ≤ 4 := by
    decide +kernel
  exact fun i j hi hij hj => h i (by omega) j (by omega) hi hij

theorem small_cycle_11 : IsFullCycle (ofList [3, 7, 2, 10, 11, 1, 8, 9, 4, 5, 6]) 11 :=
  isFullCycle_of_check _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem small_cnt_11 : ∀ i j, 1 ≤ i → i < j → j ≤ 11 → cnt (ofList [3, 7, 2, 10, 11, 1, 8, 9, 4, 5, 6]) i j ≤ 4 := by
  have h : ∀ i < 12, ∀ j < 12, 1 ≤ i → i < j → cnt (ofList [3, 7, 2, 10, 11, 1, 8, 9, 4, 5, 6]) i j ≤ 4 := by
    decide +kernel
  exact fun i j hi hij hj => h i (by omega) j (by omega) hi hij

theorem small_cycle_15 : IsFullCycle (ofList [4, 3, 9, 2, 10, 14, 15, 1, 11, 13, 12, 5, 6, 7, 8]) 15 :=
  isFullCycle_of_check _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem small_cnt_15 : ∀ i j, 1 ≤ i → i < j → j ≤ 15 → cnt (ofList [4, 3, 9, 2, 10, 14, 15, 1, 11, 13, 12, 5, 6, 7, 8]) i j ≤ 5 := by
  have h : ∀ i < 16, ∀ j < 16, 1 ≤ i → i < j → cnt (ofList [4, 3, 9, 2, 10, 14, 15, 1, 11, 13, 12, 5, 6, 7, 8]) i j ≤ 5 := by
    decide +kernel
  exact fun i j hi hij hj => h i (by omega) j (by omega) hi hij

/-- For every `n ≥ 5` with `n % 5 ≠ 4` there is a cycle of length `n` on `{1, …, n}` with
`c = ⌊n/5⌋ + 2`, and no permutation of `{1, …, n}` has smaller `c`. -/
theorem cyc_exact (n : ℕ) (hn : 5 ≤ n) (h4 : n % 5 ≠ 4) :
    (∃ f, IsFullCycle f n ∧ ∀ i j, 1 ≤ i → i < j → j ≤ n → cnt f i j ≤ n / 5 + 2) ∧
    (∀ f, IsPermOf f n → ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ n / 5 + 2 ≤ cnt f i j) := by
  refine ⟨?_, fun f hf => caged_lower f n (by omega) hf⟩
  -- the general family: n = 4K + m with K = ⌊n/5⌋ + 1 and 0 ≤ m ≤ K - 2
  by_cases hbig : 4 * (n / 5 + 1) ≤ n
  · refine ⟨piKm (n / 5 + 1) (n - 4 * (n / 5 + 1)), ?_, ?_⟩
    · have := piKm_isFullCycle (n / 5 + 1) (n - 4 * (n / 5 + 1)) (by omega)
      rwa [show 4 * (n / 5 + 1) + (n - 4 * (n / 5 + 1)) = n by omega] at this
    · intro i j hi hij hj
      exact cnt_piKm_le _ _ i j (by omega) (by omega) hi hij (by omega)
  · -- the remaining lengths are 5, 6, 7, 10, 11, 15
    have hsmall : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 15 := by omega
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ofList [2, 3, 5, 1, 4], small_cycle_5, small_cnt_5⟩
    · exact ⟨ofList [2, 3, 6, 5, 1, 4], small_cycle_6, small_cnt_6⟩
    · exact ⟨ofList [2, 5, 7, 1, 6, 3, 4], small_cycle_7, small_cnt_7⟩
    · exact ⟨ofList [2, 6, 9, 10, 1, 7, 8, 3, 4, 5], small_cycle_10, small_cnt_10⟩
    · exact ⟨ofList [3, 7, 2, 10, 11, 1, 8, 9, 4, 5, 6], small_cycle_11, small_cnt_11⟩
    · exact ⟨ofList [4, 3, 9, 2, 10, 14, 15, 1, 11, 13, 12, 5, 6, 7, 8], small_cycle_15,
        small_cnt_15⟩

end LatticePaths.Caged
