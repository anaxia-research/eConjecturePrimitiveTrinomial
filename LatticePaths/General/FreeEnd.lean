import LatticePaths.General.Shankar

/-!
# Free endpoints and pairs of odd families

This file formalises, for all lengths:

* `free_step`: the splitting step of Theorem rect-free of the paper. A labelled family
  (a "`c`-family") of length `m + 2` splits into two labelled families of length `m` whose sizes
  add up to its size.
* `cfam_bound`: hence a `c`-family of length `m` has at most `2 ^ (m / 2) * N` members, where `N`
  bounds the families of length `m % 2`.
* `free_family_card_le`: a set of words of length `m` (free endpoints) whose members pairwise
  share a number of edges of the parity of `m` has at most `2 ^ (m / 2)` members
  (Theorem rect-free); in particular an odd family of paths from `(0,0)` to `(n+1,n)` has at most
  `2 ^ n` members (Corollary rect-free).
* `kappa_le`: two sets `V₀, V₁` of words of odd length `2 i + 1` and one weight, with an odd number
  of common edges inside each set and an even number between the sets, have at most `2 ^ i`
  members in all (Proposition reg-kappa).

Parities are stated with `% 2` on natural numbers, and the label function `c` takes values in `ℕ`;
only `c` modulo `2` matters.
-/

namespace LatticePaths

open Finset

variable {Λ : Type*} [DecidableEq Λ]

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- A labelled family of length `m`: distinct members `(u, λ)`, `(u', λ')` satisfy
`ce m u u' + c λ λ' ≡ m (mod 2)`. -/
def IsCFam (c : Λ → Λ → ℕ) (m : ℕ) (G : Finset (Word m × Λ)) : Prop :=
  ∀ p ∈ G, ∀ q ∈ G, p ≠ q → (ce m p.1 q.1 + c p.2 q.2) % 2 = m % 2

/-- Appending a last letter to the word of a labelled word. -/
def consL {m : ℕ} (a : Bool) (p : Word m × Λ) : Word (m + 1) × Λ := (consW a p.1, p.2)

theorem consL_inj {m : ℕ} {a b : Bool} {p q : Word m × Λ} (h : consL a p = consL b q) :
    a = b ∧ p = q := by
  simp only [consL, consW, Prod.mk.injEq, Fin.cons_inj] at h
  exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩

theorem consL_injective {m : ℕ} (a : Bool) : Function.Injective (consL (Λ := Λ) (m := m) a) :=
  fun _ _ h => (consL_inj h).2

/-- The labelled words whose extension by the last letter `a` lies in `G`. -/
noncomputable def slL {m : ℕ} (G : Finset (Word (m + 1) × Λ)) (a : Bool) : Finset (Word m × Λ) :=
  G.preimage (consL a) (consL_injective a).injOn

theorem mem_slL {m : ℕ} {G : Finset (Word (m + 1) × Λ)} {a : Bool} {p : Word m × Λ} :
    p ∈ slL G a ↔ consL a p ∈ G := by
  simp [slL]

theorem card_eq_slL {m : ℕ} (G : Finset (Word (m + 1) × Λ)) :
    G.card = (slL G false).card + (slL G true).card := by
  have hdisj : Disjoint ((slL G false).image (consL false)) ((slL G true).image (consL true)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨p, -, rfl⟩ := hx
    obtain ⟨q, -, hq⟩ := hx'
    exact absurd (consL_inj hq).1 (by decide)
  have hunion : G = (slL G false).image (consL false) ∪ (slL G true).image (consL true) := by
    ext x
    constructor
    · intro hx
      have hx' : consL (x.1 0) (Fin.tail x.1, x.2) = x := by
        simp [consL, consW, Fin.cons_self_tail]
      simp only [Finset.mem_union, Finset.mem_image]
      cases h : x.1 0
      · left
        exact ⟨(Fin.tail x.1, x.2), mem_slL.mpr (by rw [← h, hx']; exact hx), by rw [← h, hx']⟩
      · right
        exact ⟨(Fin.tail x.1, x.2), mem_slL.mpr (by rw [← h, hx']; exact hx), by rw [← h, hx']⟩
    · intro hx
      simp only [Finset.mem_union, Finset.mem_image] at hx
      rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> exact mem_slL.mp hp
  rw [show G.card = _ from congrArg Finset.card hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (consL_injective _),
    Finset.card_image_of_injective _ (consL_injective _)]

/-- The four parts of a family of length `m + 2`, sorted by the last two letters `s t`. -/
noncomputable def part {m : ℕ} (G : Finset (Word (m + 2) × Λ)) (s t : Bool) :
    Finset (Word m × Λ) :=
  slL (slL G t) s

theorem mem_part {m : ℕ} {G : Finset (Word (m + 2) × Λ)} {s t : Bool} {p : Word m × Λ} :
    p ∈ part G s t ↔ consL t (consL s p) ∈ G := by
  simp [part, mem_slL]

/-- `[b]` for a letter `b`. -/
def bv (b : Bool) : ℕ := if b = true then 1 else 0

/-- The basic identity of the proof of Theorem rect-free (equation rect-free-cross). -/
theorem cross {c : Λ → Λ → ℕ} {m : ℕ} {G : Finset (Word (m + 2) × Λ)}
    (hG : IsCFam c (m + 2) G) {s t s' t' : Bool} {p q : Word m × Λ}
    (hp : p ∈ part G s t) (hq : q ∈ part G s' t') (hne : p ≠ q ∨ s ≠ s' ∨ t ≠ t') :
    (ce m p.1 q.1 + c p.2 q.2 + m) % 2 =
      ((if s = s' ∧ wt p.1 = wt q.1 then 1 else 0) +
        (if t = t' ∧ wt p.1 + bv s = wt q.1 + bv s' then 1 else 0)) % 2 := by
  rw [mem_part] at hp hq
  have hPQ : consL t (consL s p) ≠ consL t' (consL s' q) := by
    intro h
    obtain ⟨h1, h2⟩ := consL_inj h
    obtain ⟨h3, h4⟩ := consL_inj h2
    rcases hne with h | h | h
    · exact h h4
    · exact h h3
    · exact h h1
  have h := hG _ hp _ hq hPQ
  simp only [consL, consW] at h
  rw [ce_cons, ce_cons, wt_cons, wt_cons] at h
  have hb : ∀ b : Bool, (if b = true then 1 else 0) = bv b := fun b => rfl
  simp only [hb] at h
  generalize (if s = s' ∧ wt p.1 = wt q.1 then 1 else 0) = i1 at h ⊢
  generalize (if t = t' ∧ wt p.1 + bv s = wt q.1 + bv s' then 1 else 0) = i2 at h ⊢
  omega

/-- The splitting step of Theorem rect-free. -/
theorem free_step {c : Λ → Λ → ℕ} (hc : ∀ l, c l l % 2 = 0) {m : ℕ}
    (G : Finset (Word (m + 2) × Λ)) (hG : IsCFam c (m + 2) G) :
    ∃ S₁ S₂ : Finset (Word m × Λ), IsCFam c m S₁ ∧ IsCFam c m S₂ ∧
      S₁.card + S₂.card = G.card := by
  set A := part G false false
  set B := part G false true
  set C := part G true false
  set D := part G true true
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h := cross hG hpA hpB (Or.inr (Or.inr (by decide)))
    rw [ce_self] at h
    have := hc p.2
    simp at h
    omega
  have hCD : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro p hpC hpD
    have h := cross hG hpC hpD (Or.inr (Or.inr (by decide)))
    rw [ce_self] at h
    have := hc p.2
    simp at h
    omega
  -- the parity goal from the value of `ce + c + m`
  have key : ∀ (p q : Word m × Λ) (v : ℕ), (ce m p.1 q.1 + c p.2 q.2 + m) % 2 = v % 2 →
      v % 2 = 0 → (ce m p.1 q.1 + c p.2 q.2) % 2 = m % 2 := by
    intro p q v h hv
    omega
  refine ⟨A ∪ D ∪ (B ∩ C), B ∪ C ∪ (A ∩ D), ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_union, Finset.mem_inter] at hp hq
    rcases hp with (hpA | hpD) | ⟨hpB, hpC⟩ <;> rcases hq with (hqA | hqD) | ⟨hqB, hqC⟩
    · have h := cross hG hpA hqA (Or.inl hpq)
      refine key p q _ h ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h := cross hG hpA hqD (Or.inl hpq)
      refine key p q _ h ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
    · have h1 := cross hG hpA hqB (Or.inl hpq)
      have h2 := cross hG hpA hqC (Or.inl hpq)
      refine key p q _ h1 ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h := cross hG hpD hqA (Or.inl hpq)
      refine key p q _ h ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
    · have h := cross hG hpD hqD (Or.inl hpq)
      refine key p q _ h ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h1 := cross hG hpD hqB (Or.inl hpq)
      have h2 := cross hG hpD hqC (Or.inl hpq)
      refine key p q _ h1 ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h1 := cross hG hpB hqA (Or.inl hpq)
      have h2 := cross hG hpC hqA (Or.inl hpq)
      refine key p q _ h1 ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h1 := cross hG hpB hqD (Or.inl hpq)
      have h2 := cross hG hpC hqD (Or.inl hpq)
      refine key p q _ h1 ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h := cross hG hpB hqB (Or.inl hpq)
      refine key p q _ h ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
  · intro p hp q hq hpq
    simp only [Finset.mem_union, Finset.mem_inter] at hp hq
    rcases hp with (hpB | hpC) | ⟨hpA, hpD⟩ <;> rcases hq with (hqB | hqC) | ⟨hqA, hqD⟩
    · have h := cross hG hpB hqB (Or.inl hpq)
      refine key p q _ h ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h := cross hG hpB hqC (Or.inl hpq)
      refine key p q _ h ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
    · have h1 := cross hG hpB hqA (Or.inl hpq)
      have h2 := cross hG hpB hqD (Or.inl hpq)
      refine key p q _ h1 ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h := cross hG hpC hqB (Or.inl hpq)
      refine key p q _ h ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
    · have h := cross hG hpC hqC (Or.inl hpq)
      refine key p q _ h ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h1 := cross hG hpC hqA (Or.inl hpq)
      have h2 := cross hG hpC hqD (Or.inl hpq)
      refine key p q _ h1 ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h1 := cross hG hpA hqB (Or.inl hpq)
      have h2 := cross hG hpD hqB (Or.inl hpq)
      refine key p q _ h1 ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h1 := cross hG hpA hqC (Or.inl hpq)
      have h2 := cross hG hpD hqC (Or.inl hpq)
      refine key p q _ h1 ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
    · have h := cross hG hpA hqA (Or.inl hpq)
      refine key p q _ h ?_
      simp only [bv, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, true_and,
        false_and, and_true, and_false, if_true, if_false, add_zero, zero_add] at *
      all_goals ((try split_ifs at *) <;> omega)
  · have hG4 : G.card = A.card + B.card + C.card + D.card := by
      rw [card_eq_slL G, card_eq_slL (slL G false), card_eq_slL (slL G true)]
      simp only [A, B, C, D, part]
      ring
    have h1 : (A ∪ D ∪ (B ∩ C)).card = (A ∪ D).card + (B ∩ C).card := by
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [Finset.mem_union, Finset.mem_inter] at hp hp'
      rcases hp with hp | hp
      · exact Finset.disjoint_left.mp hAB hp hp'.1
      · exact Finset.disjoint_left.mp hCD hp'.2 hp
    have h2 : (B ∪ C ∪ (A ∩ D)).card = (B ∪ C).card + (A ∩ D).card := by
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [Finset.mem_union, Finset.mem_inter] at hp hp'
      rcases hp with hp | hp
      · exact Finset.disjoint_left.mp hAB hp'.1 hp
      · exact Finset.disjoint_left.mp hCD hp hp'.2
    have h3 := Finset.card_union_add_card_inter A D
    have h4 := Finset.card_union_add_card_inter B C
    omega

/-- Theorem rect-free, in the labelled form: a `c`-family of length `m` has at most
`2 ^ (m / 2)` times as many members as the largest family of length `m % 2`. -/
theorem cfam_bound {c : Λ → Λ → ℕ} (hc : ∀ l, c l l % 2 = 0) (N₀ N₁ : ℕ)
    (h₀ : ∀ G : Finset (Word 0 × Λ), IsCFam c 0 G → G.card ≤ N₀)
    (h₁ : ∀ G : Finset (Word 1 × Λ), IsCFam c 1 G → G.card ≤ N₁) :
    ∀ (m : ℕ) (G : Finset (Word m × Λ)), IsCFam c m G →
      G.card ≤ 2 ^ (m / 2) * (if m % 2 = 0 then N₀ else N₁)
  | 0, G, hG => by simpa using h₀ G hG
  | 1, G, hG => by simpa using h₁ G hG
  | m + 2, G, hG => by
      obtain ⟨S₁, S₂, hS₁, hS₂, hcard⟩ := free_step hc G hG
      have b₁ := cfam_bound hc N₀ N₁ h₀ h₁ m S₁ hS₁
      have b₂ := cfam_bound hc N₀ N₁ h₀ h₁ m S₂ hS₂
      have e1 : (m + 2) / 2 = m / 2 + 1 := by omega
      have e2 : (m + 2) % 2 = m % 2 := by omega
      rw [e1, e2, pow_succ]
      calc G.card = S₁.card + S₂.card := hcard.symm
        _ ≤ 2 ^ (m / 2) * (if m % 2 = 0 then N₀ else N₁) +
            2 ^ (m / 2) * (if m % 2 = 0 then N₀ else N₁) := Nat.add_le_add b₁ b₂
        _ = 2 ^ (m / 2) * 2 * (if m % 2 = 0 then N₀ else N₁) := by ring

/-- Theorem rect-free (free endpoints): a set of words of length `m` whose members pairwise
share a number of edges of the parity of `m` has at most `2 ^ (m / 2)` members. -/
theorem free_family_card_le (m : ℕ) (F : Finset (Word m))
    (hF : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ce m x y % 2 = m % 2) : F.card ≤ 2 ^ (m / 2) := by
  let G : Finset (Word m × Unit) := F.map ⟨fun x => (x, ()), fun x y h => by simpa using h⟩
  have hG : IsCFam (fun _ _ => 0) m G := by
    intro p hp q hq hpq
    simp only [G, Finset.mem_map] at hp hq
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    have hxy : x ≠ y := fun h => hpq (by rw [h])
    show (ce m x y + 0) % 2 = m % 2
    simpa using hF x hx y hy hxy
  have h₀ : ∀ H : Finset (Word 0 × Unit), IsCFam (fun _ _ => 0) 0 H → H.card ≤ 1 := by
    intro H _
    apply Finset.card_le_one.mpr
    intro a _ b _
    exact Prod.ext (funext fun i => i.elim0) rfl
  have h₁ : ∀ H : Finset (Word 1 × Unit), IsCFam (fun _ _ => 0) 1 H → H.card ≤ 1 := by
    intro H hH
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    have h := hH a ha b hb hab
    have hne : a.1 0 ≠ b.1 0 := by
      intro h0
      apply hab
      exact Prod.ext (funext fun i => by fin_cases i; exact h0) rfl
    simp [ce, hne] at h
  have := cfam_bound (c := fun (_ : Unit) _ => 0) (fun _ => rfl) 1 1 h₀ h₁ m G hG
  simpa [G] using this

/-- Corollary rect-free(i): an odd family of paths from `(0,0)` to `(n+1,n)` has at most `2 ^ n`
members (the bound holds for any words of length `2 n + 1`). -/
theorem odd_family_card_le (n : ℕ) (F : Finset (Word (2 * n + 1)))
    (hF : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ce (2 * n + 1) x y % 2 = 1) : F.card ≤ 2 ^ n := by
  have h := free_family_card_le (2 * n + 1) F (fun x hx y hy hxy => by
    rw [hF x hx y hy hxy]; omega)
  have e : (2 * n + 1) / 2 = n := by omega
  rwa [e] at h

/-- Two labels with `c = [λ ≠ λ']`: such a family of even length `2 i` has at most `2 ^ i`
members. -/
theorem two_label_card_le (i : ℕ) (G : Finset (Word (2 * i) × Bool))
    (hG : IsCFam (fun a b => if a = b then 0 else 1) (2 * i) G) : G.card ≤ 2 ^ i := by
  have h₀ : ∀ H : Finset (Word 0 × Bool),
      IsCFam (fun a b => if a = b then 0 else 1) 0 H → H.card ≤ 1 := by
    intro H hH
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    have h := hH a ha b hb hab
    have hw : a.1 = b.1 := funext fun i => i.elim0
    have hl : a.2 ≠ b.2 := fun hl => hab (Prod.ext hw hl)
    simp [ce, hl] at h
  have h₁ : ∀ H : Finset (Word 1 × Bool),
      IsCFam (fun a b => if a = b then 0 else 1) 1 H → H.card ≤ 4 := by
    intro H _
    calc H.card ≤ (Finset.univ : Finset (Word 1 × Bool)).card := Finset.card_le_univ H
      _ = 4 := by rw [Finset.card_univ]; simp
  have := cfam_bound (c := fun (a b : Bool) => if a = b then 0 else 1) (fun _ => by simp) 1 4
    h₀ h₁ (2 * i) G hG
  have e1 : 2 * i / 2 = i := by omega
  have e2 : 2 * i % 2 = 0 := by omega
  simpa [e1, e2] using this

/-- The label identity in the proof of Proposition reg-kappa: with `μ = λ + e`,
`B(x, x') = [μ ≠ μ']` for the prefixes. -/
theorem label_merge (lx ly ex ey : Bool) (a : ℕ)
    (h : (a + (if ex = ey then 1 else 0)) % 2 = (if lx = ly then 1 else 0)) :
    (a + (if xor lx ex = xor ly ey then 0 else 1)) % 2 = 0 := by
  cases lx <;> cases ly <;> cases ex <;> cases ey <;> simp at h ⊢ <;> omega

/-- Proposition reg-kappa: two sets of words of length `2 i + 1` and one weight, any two
distinct members of one set sharing an odd number of edges and any member of the first set
sharing an even number of edges with any member of the second, have at most `2 ^ i` members in
all. -/
theorem kappa_le (i h : ℕ) (V₀ V₁ : Finset (Word (2 * i + 1)))
    (hw : ∀ x ∈ V₀ ∪ V₁, wt x = h)
    (h₀ : ∀ x ∈ V₀, ∀ y ∈ V₀, x ≠ y → ce (2 * i + 1) x y % 2 = 1)
    (h₁ : ∀ x ∈ V₁, ∀ y ∈ V₁, x ≠ y → ce (2 * i + 1) x y % 2 = 1)
    (h₀₁ : ∀ x ∈ V₀, ∀ y ∈ V₁, ce (2 * i + 1) x y % 2 = 0) :
    V₀.card + V₁.card ≤ 2 ^ i := by
  -- the prefix `Fin.tail x` with the label `μ = λ + e`
  let f₀ : Word (2 * i + 1) → Word (2 * i) × Bool := fun x => (Fin.tail x, xor false (x 0))
  let f₁ : Word (2 * i + 1) → Word (2 * i) × Bool := fun x => (Fin.tail x, xor true (x 0))
  have hwt : ∀ x : Word (2 * i + 1), wt x = wt (Fin.tail x) + bv (x 0) := by
    intro x
    have := wt_cons (x 0) (Fin.tail x)
    rw [Fin.cons_self_tail] at this
    exact this
  -- a word of weight `h` is determined by its prefix
  have hdet : ∀ x ∈ V₀ ∪ V₁, ∀ y ∈ V₀ ∪ V₁, Fin.tail x = Fin.tail y → x = y := by
    intro x hx y hy ht
    have e : x 0 = y 0 := by
      have a := hwt x
      have b := hwt y
      rw [hw x hx] at a
      rw [hw y hy, ← ht] at b
      cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp_all [bv]
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, e, ht]
  have hV : Disjoint V₀ V₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    have := h₀₁ x hx0 x hx1
    rw [ce_self] at this
    omega
  let G : Finset (Word (2 * i) × Bool) := V₀.image f₀ ∪ V₁.image f₁
  have hinj₀ : Set.InjOn f₀ V₀ := fun x hx y hy hxy =>
    hdet x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) (congrArg Prod.fst hxy)
  have hinj₁ : Set.InjOn f₁ V₁ := fun x hx y hy hxy =>
    hdet x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) (congrArg Prod.fst hxy)
  have hdisj : Disjoint (V₀.image f₀) (V₁.image f₁) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image] at hp hp'
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, hxy⟩ := hp'
    have ht : Fin.tail y = Fin.tail x := congrArg Prod.fst hxy
    have hl : xor true (y 0) = xor false (x 0) := congrArg Prod.snd hxy
    have := hdet y (Finset.mem_union_right _ hy) x (Finset.mem_union_left _ hx) ht
    rw [this] at hl
    cases x 0 <;> simp at hl
  have hcard : G.card = V₀.card + V₁.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₀,
      Finset.card_image_of_injOn hinj₁]
  -- the append rule with one weight
  have hce : ∀ x ∈ V₀ ∪ V₁, ∀ y ∈ V₀ ∪ V₁, ce (2 * i + 1) x y =
      ce (2 * i) (Fin.tail x) (Fin.tail y) + (if x 0 = y 0 then 1 else 0) := by
    intro x hx y hy
    have a := hwt x
    have b := hwt y
    rw [hw x hx] at a
    rw [hw y hy] at b
    simp only [ce]
    congr 1
    by_cases e : x 0 = y 0
    · rw [if_pos e, if_pos]
      exact ⟨e, by rw [e] at a; omega⟩
    · rw [if_neg e, if_neg]
      intro hh
      apply e
      cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp_all [bv] <;> omega
  have hGfam : IsCFam (fun a b => if a = b then 0 else 1) (2 * i) G := by
    intro p hp q hq hpq
    simp only [G, Finset.mem_union, Finset.mem_image] at hp hq
    have hev : (2 * i) % 2 = 0 := by omega
    rw [hev]
    rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hq with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have hxy : x ≠ y := fun e => hpq (by rw [e])
      have := h₀ x hx y hy hxy
      rw [hce x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)] at this
      exact label_merge false false (x 0) (y 0) _ (by simpa using this)
    · have := h₀₁ x hx y hy
      rw [hce x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy)] at this
      exact label_merge false true (x 0) (y 0) _ (by simpa using this)
    · have := h₀₁ y hy x hx
      rw [hce y (Finset.mem_union_left _ hy) x (Finset.mem_union_right _ hx), ce_comm] at this
      refine label_merge true false (x 0) (y 0) _ ?_
      have e : (y 0 = x 0) = (x 0 = y 0) := propext eq_comm
      simp only [e] at this
      simpa using this
    · have hxy : x ≠ y := fun e => hpq (by rw [e])
      have := h₁ x hx y hy hxy
      rw [hce x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)] at this
      exact label_merge true true (x 0) (y 0) _ (by simpa using this)
  rw [← hcard]
  exact two_label_card_le i G hGfam

end LatticePaths
