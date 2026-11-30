import LatticePaths.General.TwoRows

/-!
# Two rows of cells: mismatched families

We prove that the largest mismatched family of paths from `(0,0)` to `(a,2)` has
`⌊(5a-1)/4⌋` members for odd `a` and `⌊(5a-2)/4⌋` members for even `a ≥ 2`.

A path `(l, r)` is read as the integer interval `[l, r]`. Its *class* is given by the parities
of its two ends. In a mismatched family the two classes with ends of different parities cannot
both occur; the members of the one that occurs (parity `α` at the left end) form a laminar
family of *aligned* intervals, and `PiB α u v = ⌊3L/4⌋`, where `L` is the length of the largest
aligned interval in `[u, v]`, bounds such a family inside `[u, v]`.
-/

set_option linter.unusedVariables false

namespace LatticePaths.TwoRows

open Finset

/-- the size of a largest mismatched family -/
def fstar (a : ℕ) : ℕ := if a % 2 = 1 then (5 * a - 1) / 4 else (5 * a - 2) / 4

/-- the least integer `≥ u` of parity `α` -/
def lo' (α u : ℕ) : ℕ := u + (u + α) % 2

/-- the largest integer `≤ v` of parity `1 - α` (or `0`) -/
def hi' (α v : ℕ) : ℕ := v - (v + α + 1) % 2

/-- the number of integers of the largest aligned interval in `[u, v]` -/
def alen (α u v : ℕ) : ℕ := if lo' α u < hi' α v then hi' α v + 1 - lo' α u else 0

/-- `Π(u, v) = ⌊3L/4⌋` -/
def PiB (α u v : ℕ) : ℕ := 3 * alen α u v / 4

theorem PiB_mono {α u1 v1 u2 v2 : ℕ} (hα : α < 2) (h1 : u2 ≤ u1) (h2 : v1 ≤ v2) :
    PiB α u1 v1 ≤ PiB α u2 v2 := by
  unfold PiB alen lo' hi'; split_ifs <;> omega

theorem PiB_super {α u y v : ℕ} (hα : α < 2) (hz : (y + 1) % 2 = α) (h1 : u ≤ y + 1)
    (h2 : y ≤ v) : PiB α u y + PiB α (y + 1) v ≤ PiB α u v := by
  unfold PiB alen lo' hi'; split_ifs <;> omega

theorem PiB_int {α u v l r : ℕ} (hα : α < 2) (hl : l % 2 = α) (hr : r % 2 = 1 - α)
    (h1 : u ≤ l) (h2 : l < r) (h3 : r ≤ v) : 3 * (r + 1 - l) / 4 ≤ PiB α u v := by
  unfold PiB alen lo' hi'; split_ifs <;> omega

/-! ## The rules for mismatched families -/

/-- what `d ≡ 1` says about two distinct paths, by the classes of their ends -/
def MS (p q : ℕ × ℕ) : Prop :=
    (p.1 % 2 = p.2 % 2 → q.1 % 2 = q.2 % 2 → p.1 % 2 = q.1 % 2 → p.1 = q.1 ∨ p.2 = q.2) ∧
    (p.1 % 2 ≠ p.2 % 2 → p.1 % 2 = q.1 % 2 → p.2 % 2 = q.2 % 2 →
      p.2 < q.1 ∨ q.2 < p.1 ∨ p.1 = q.1 ∨ p.2 = q.2) ∧
    (p.1 % 2 = p.2 % 2 → q.1 % 2 = q.2 % 2 → p.1 % 2 ≠ q.1 % 2 → p.2 < q.1 ∨ q.2 < p.1) ∧
    (p.1 % 2 ≠ p.2 % 2 → q.1 % 2 ≠ q.2 % 2 → p.1 % 2 = q.1 % 2) ∧
    (p.1 % 2 = p.2 % 2 → q.1 % 2 ≠ q.2 % 2 → p.1 % 2 = q.1 % 2 → p.1 < q.2 ∧ p.1 ≠ q.1) ∧
    (p.1 % 2 = p.2 % 2 → q.1 % 2 ≠ q.2 % 2 → p.1 % 2 ≠ q.1 % 2 → q.1 < p.2 ∧ p.2 ≠ q.2)

theorem msrule {a : ℕ} {p q : ℕ × ℕ} (hp : p.1 ≤ p.2 ∧ p.2 ≤ a) (hq : q.1 ≤ q.2 ∧ q.2 ≤ a)
    (hne : p ≠ q) (h : common a p q % 2 = (a + 1) % 2) : MS p q := by
  rw [ne_iff'] at hne
  unfold common at h
  unfold MS
  split_ifs at h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega

theorem ms {a : ℕ} {F : Finset (ℕ × ℕ)} (hF : IsFam a 1 F) {p q : ℕ × ℕ} (hp : p ∈ F)
    (hq : q ∈ F) (hne : p ≠ q) : MS p q :=
  msrule (hF.1 p hp) (hF.1 q hq) hne (hF.2 p hp q hq hne)

/-- a set of intervals any two of which have a common end has all left ends equal or all
right ends equal -/
theorem star (S : Finset (ℕ × ℕ)) (h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 = q.1 ∨ p.2 = q.2)
    (s0 : ℕ × ℕ) (hs0 : s0 ∈ S) : (∀ p ∈ S, p.1 = s0.1) ∨ (∀ p ∈ S, p.2 = s0.2) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨p1, hp1, h1⟩, ⟨p2, hp2, h2⟩⟩ := hc
  have e1 : p1 ≠ s0 := by rintro rfl; exact h1 rfl
  have e2 : p2 ≠ s0 := by rintro rfl; exact h2 rfl
  have a1 := h p1 hp1 s0 hs0 e1
  have a2 := h p2 hp2 s0 hs0 e2
  have e3 : p1 ≠ p2 := by rintro rfl; omega
  have a3 := h p1 hp1 p2 hp2 e3
  omega

/-- the condition (M2): two members are disjoint or have a common end -/
def Lam (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.2 < q.1 ∨ q.2 < p.1 ∨ p.1 = q.1 ∨ p.2 = q.2

/-- the members inside one maximal member `[t1, t2]`: those with left end `t1` and those with
right end `t2` -/
theorem inner_count {α : ℕ} (hα : α < 2) (t1 t2 : ℕ) (S : Finset (ℕ × ℕ))
    (ht : t1 % 2 = α ∧ t2 % 2 = 1 - α ∧ t1 < t2)
    (hS : ∀ p ∈ S, p.1 % 2 = α ∧ p.2 % 2 = 1 - α ∧ p.1 ≤ p.2 ∧
      ((p.1 = t1 ∧ p.2 ≤ t2) ∨ (t1 < p.1 ∧ p.2 = t2)))
    (hM : Lam S) : S.card ≤ 3 * (t2 + 1 - t1) / 4 := by
  have b1 := card_le_of_inj (S := S)
      (fun p => if p.1 = t1 then (if p.2 = t2 then 0 else (p.2 + 1 - t1) / 2)
        else (p.1 - t1) / 2 + 1) 0 ((t2 + 1 - t1) / 2)
      (fun x hx => by
        obtain ⟨h1, h2, h3, h4⟩ := hS x hx
        split_ifs <;> omega)
      (fun x hx y hy hg => by
        by_contra hxy
        have hm := hM x hx y hy hxy
        have hxy2 := ne_iff'.mp hxy
        obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        obtain ⟨h1, h2, h3, h4⟩ := hS _ hx
        obtain ⟨k1, k2, k3, k4⟩ := hS _ hy
        dsimp only at h1 h2 h3 h4 k1 k2 k3 k4 hg hm hxy2
        rcases h4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases k4 with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
          split_ifs at hg <;> omega)
  have b2 := card_le_of_inj (S := S)
      (fun p => if p.1 = t1 then (if p.2 = t2 then t1 else p.2) else p.1) t1 (t2 - 1)
      (fun x hx => by
        obtain ⟨h1, h2, h3, h4⟩ := hS x hx
        split_ifs <;> omega)
      (fun x hx y hy hg => by
        by_contra hxy
        have hxy2 := ne_iff'.mp hxy
        obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        obtain ⟨h1, h2, h3, h4⟩ := hS _ hx
        obtain ⟨k1, k2, k3, k4⟩ := hS _ hy
        dsimp only at h1 h2 h3 h4 k1 k2 k3 k4 hg hxy2
        rcases h4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases k4 with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
          split_ifs at hg <;> omega)
  omega

/-- **Laminar lemma**: a family of aligned intervals in `[u, v]` satisfying (M2) has at most
`Π(u, v)` members -/
theorem laminar (α : ℕ) (hα : α < 2) (n : ℕ) : ∀ (u v : ℕ) (P : Finset (ℕ × ℕ)), v + 1 - u ≤ n →
    (∀ p ∈ P, p.1 % 2 = α ∧ p.2 % 2 = 1 - α ∧ p.1 ≤ p.2 ∧ u ≤ p.1 ∧ p.2 ≤ v) → Lam P →
    P.card ≤ PiB α u v := by
  induction n with
  | zero =>
    intro u v P hn hP hM
    have : P = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      have := hP p hp
      omega
    simp [this]
  | succ n ih =>
    intro u v P hn hP hM
    rcases P.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨t, ht, htmin⟩ := P.exists_min_image (fun p => p.1) h
    have hne : (P.filter (fun p : ℕ × ℕ => p.1 = t.1)).Nonempty := ⟨t, mem_filter.mpr ⟨ht, rfl⟩⟩
    obtain ⟨T, hT, hTmax⟩ := (P.filter (fun p : ℕ × ℕ => p.1 = t.1)).exists_max_image
      (fun p => p.2) hne
    have hT' := mem_filter.mp hT
    have hTP := hP T hT'.1
    have inside : ∀ p ∈ P, p.1 ≤ T.2 → (p.1 = T.1 ∧ p.2 ≤ T.2) ∨ (T.1 < p.1 ∧ p.2 = T.2) := by
      intro p hp hpl
      have hmin := htmin p hp
      have hpP := hP p hp
      by_cases h1 : p.1 = T.1
      · have := hTmax p (mem_filter.mpr ⟨hp, by omega⟩)
        left; omega
      · have hpT : p ≠ T := by rintro rfl; exact h1 rfl
        have hm := hM p hp T hT'.1 hpT
        right; omega
    have hs := card_filter_add_card_filter_not (s := P) (fun p : ℕ × ℕ => p.1 ≤ T.2)
    have b1 := inner_count hα T.1 T.2 (P.filter (fun p : ℕ × ℕ => p.1 ≤ T.2))
      ⟨hTP.1, hTP.2.1, by omega⟩
      (fun p hp => by
        have hp' := mem_filter.mp hp
        have := hP p hp'.1
        exact ⟨this.1, this.2.1, this.2.2.1, inside p hp'.1 hp'.2⟩)
      (fun p hp q hq hpq => hM p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq)
    have b3 := ih (T.2 + 1) v (P.filter (fun p : ℕ × ℕ => ¬ p.1 ≤ T.2)) (by omega)
      (fun p hp => by
        have hp' := mem_filter.mp hp
        have := hP p hp'.1
        omega)
      (fun p hp q hq hpq => hM p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq)
    have b4 := PiB_int hα hTP.1 hTP.2.1 hTP.2.2.2.1 (by omega) le_rfl (u := u) (v := T.2)
    have b5 := PiB_super (u := u) (y := T.2) (v := v) hα (by omega) (by omega) hTP.2.2.2.2
    omega


/-! ## Stars -/

/-- a nonempty set of intervals with pairwise common ends has a point in all its members -/
theorem centre (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 ≤ p.2)
    (h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 = q.1 ∨ p.2 = q.2) (hne : S.Nonempty) :
    ∃ c, ∀ p ∈ S, p.1 ≤ c ∧ c ≤ p.2 := by
  obtain ⟨s0, hs0⟩ := hne
  rcases star S h s0 hs0 with hl | hr
  · exact ⟨s0.1, fun p hp => ⟨(hl p hp).le, by have := hl p hp; have := hS p hp; omega⟩⟩
  · exact ⟨s0.2, fun p hp => ⟨by have := hr p hp; have := hS p hp; omega, (hr p hp).ge⟩⟩

/-- a set of intervals with both ends of parity `β` and pairwise common ends, inside `[lo, hi]`
with `lo ≡ β`, has at most `(hi - lo)/2 + 1` members (the free ends are distinct) -/
theorem star_card (β lo hi : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 % 2 = β ∧ p.2 % 2 = β ∧ lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ hi)
    (hlo : lo % 2 = β) (h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 = q.1 ∨ p.2 = q.2) :
    S.card ≤ (hi - lo) / 2 + 1 := by
  rcases S.eq_empty_or_nonempty with he | ⟨s0, hs0⟩
  · simp [he]
  rcases star S h s0 hs0 with hl | hr
  · have := card_le_of_inj (S := S) (fun p => (p.2 - lo) / 2) 0 ((hi - lo) / 2)
      (fun x hx => by have := hS x hx; constructor <;> omega)
      (fun x hx y hy hg => by
        have h1 := hS x hx; have h2 := hS y hy; have e1 := hl x hx; have e2 := hl y hy
        apply Prod.ext <;> omega)
    omega
  · have := card_le_of_inj (S := S) (fun p => (p.1 - lo) / 2) 0 ((hi - lo) / 2)
      (fun x hx => by have := hS x hx; constructor <;> omega)
      (fun x hx y hy hg => by
        have h1 := hS x hx; have h2 := hS y hy; have e1 := hr x hx; have e2 := hr y hy
        apply Prod.ext <;> omega)
    omega

/-- two stars whose members are pairwise disjoint lie one to the left of the other -/
theorem separate (S T : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 ≤ p.2) (hT : ∀ p ∈ T, p.1 ≤ p.2)
    (hSs : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 = q.1 ∨ p.2 = q.2)
    (hTs : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.1 = q.1 ∨ p.2 = q.2)
    (hd : ∀ p ∈ S, ∀ q ∈ T, p.2 < q.1 ∨ q.2 < p.1) (hSn : S.Nonempty) (hTn : T.Nonempty) :
    (∀ p ∈ S, ∀ q ∈ T, p.2 < q.1) ∨ (∀ p ∈ S, ∀ q ∈ T, q.2 < p.1) := by
  obtain ⟨c, hc⟩ := centre S hS hSs hSn
  obtain ⟨d, hd'⟩ := centre T hT hTs hTn
  obtain ⟨s0, hs0⟩ := hSn
  obtain ⟨t0, ht0⟩ := hTn
  have h0 := hd s0 hs0 t0 ht0
  have c0 := hc s0 hs0
  have d0 := hd' t0 ht0
  rcases lt_or_ge c d with hcd | hcd
  · left
    intro p hp q hq
    have := hd p hp q hq; have := hc p hp; have := hd' q hq
    omega
  · right
    intro p hp q hq
    have := hd p hp q hq; have := hc p hp; have := hd' q hq
    omega

/-! ## Cutting the class `𝒫` at a forbidden point -/

/-- the standing hypotheses on the class `𝒫`: aligned intervals with right ends at most `A` -/
def Al (α A : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, p.1 % 2 = α ∧ p.2 % 2 = 1 - α ∧ p.1 ≤ p.2 ∧ p.2 ≤ A

theorem PiB_refl {α u v c : ℕ} (hα : α < 2) (hc : c % 2 = 1) (hv : v ≤ c) :
    PiB α u v = PiB α (c - v) (c - u) := by
  unfold PiB alen lo' hi'; split_ifs <;> omega

/-- **Cut lemma** -/
theorem cut {α : ℕ} (hα : α < 2) (A v : ℕ) (P : Finset (ℕ × ℕ)) (hP : Al α A P) (hM : Lam P)
    (hv : v % 2 = α) (hvP : ∀ p ∈ P, v < p.2 ∧ v ≠ p.1) :
    ∃ z, z % 2 = α ∧ v + 2 ≤ z ∧ (∀ p ∈ P, p.2 < z ∨ z ≤ p.1) ∧
      (P.filter (fun p : ℕ × ℕ => p.2 < z)).card ≤ (v - α) / 2 + PiB α (α + 2) (z - 1) ∧
      ((z = v + 2 ∧ (P.filter (fun p : ℕ × ℕ => p.2 < z)).card = 0) ∨
       ((∃ p ∈ P, p.2 + 1 = z) ∧
        ((P.filter (fun p : ℕ × ℕ => p.2 < z)).card ≤ (v - α) / 2 + (z - v - 2) / 2 ∨
         (α + 2 ≤ v ∧ (P.filter (fun p : ℕ × ℕ => p.2 < z)).card ≤ (z - v + 2) / 2)))) := by
  by_cases hC : ∃ p ∈ P, p.1 < v
  swap
  · push Not at hC
    have h0 : (P.filter (fun p : ℕ × ℕ => p.2 < v + 2)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp
      have := hP p hp; have := hvP p hp; have := hC p hp
      omega
    refine ⟨v + 2, by omega, le_rfl, ?_, by omega, Or.inl ⟨rfl, h0⟩⟩
    intro p hp
    have := hP p hp; have := hvP p hp; have := hC p hp
    right; omega
  obtain ⟨c0, hc0P, hc0v⟩ := hC
  have hCne : (P.filter (fun p : ℕ × ℕ => p.1 < v)).Nonempty := ⟨c0, mem_filter.mpr ⟨hc0P, hc0v⟩⟩
  obtain ⟨s0, hs0, hs0max⟩ := (P.filter (fun p : ℕ × ℕ => p.1 < v)).exists_max_image
    (fun p => p.2) hCne
  have hs0' := mem_filter.mp hs0
  have hs0P := hP s0 hs0'.1
  have hs0v := hvP s0 hs0'.1
  have hCc : ∀ p ∈ P.filter (fun p : ℕ × ℕ => p.1 < v), ∀ q ∈ P.filter (fun p : ℕ × ℕ => p.1 < v),
      p ≠ q → p.1 = q.1 ∨ p.2 = q.2 := by
    intro p hp q hq hpq
    have hp' := mem_filter.mp hp; have hq' := mem_filter.mp hq
    have := hM p hp'.1 q hq'.1 hpq
    have := hvP p hp'.1; have := hvP q hq'.1
    omega
  have hD : ∀ p ∈ P, ¬ p.1 < v → s0.2 < p.1 ∨ p.2 = s0.2 := by
    intro p hp hpv
    have hpP := hP p hp
    have hpv' := hvP p hp
    have hps : p ≠ s0 := by rintro rfl; exact hpv hs0'.2
    have := hM p hp s0 hs0'.1 hps
    omega
  have hsep : ∀ p ∈ P, p.2 < s0.2 + 1 ∨ s0.2 + 1 ≤ p.1 := by
    intro p hp
    by_cases hpv : p.1 < v
    · left; have := hs0max p (mem_filter.mpr ⟨hp, hpv⟩); omega
    · rcases hD p hp hpv with h | h
      · right; omega
      · left; omega
  have hbc : (P.filter (fun p : ℕ × ℕ => p.2 < s0.2 + 1)).card ≤ (v - α) / 2 + (s0.2 - v - 1) / 2 ∨
      (α + 2 ≤ v ∧ (P.filter (fun p : ℕ × ℕ => p.2 < s0.2 + 1)).card ≤ (s0.2 - v + 3) / 2) := by
    rcases star _ hCc s0 hs0 with hl | hr
    · right
      refine ⟨by omega, ?_⟩
      have := card_le_of_inj (S := P.filter (fun p : ℕ × ℕ => p.2 < s0.2 + 1))
        (fun p => if p.1 < v then (if p.2 = s0.2 then (s0.2 - v + 1) / 2 else (p.2 - v - 1) / 2)
          else (p.1 - v) / 2) 0 ((s0.2 - v + 1) / 2)
        (fun x hx => by
          have hx' := mem_filter.mp hx
          have h1 := hP x hx'.1; have h2 := hvP x hx'.1
          by_cases hxv : x.1 < v
          · have := hl x (mem_filter.mpr ⟨hx'.1, hxv⟩)
            simp only [hxv, if_true]
            split_ifs <;> omega
          · have := hD x hx'.1 hxv
            simp only [hxv, if_false]
            omega)
        (fun x hx y hy hg => by
          have hx' := mem_filter.mp hx
          have hy' := mem_filter.mp hy
          by_contra hxy
          have hxy2 := ne_iff'.mp hxy
          have h1 := hP x hx'.1; have h2 := hvP x hx'.1
          have k1 := hP y hy'.1; have k2 := hvP y hy'.1
          by_cases hxv : x.1 < v <;> by_cases hyv : y.1 < v
          · have e1 := hl x (mem_filter.mpr ⟨hx'.1, hxv⟩)
            have e2 := hl y (mem_filter.mpr ⟨hy'.1, hyv⟩)
            simp only [hxv, hyv, if_true] at hg
            split_ifs at hg <;> omega
          · have e1 := hl x (mem_filter.mpr ⟨hx'.1, hxv⟩)
            have e2 := hD y hy'.1 hyv
            have hm := hM x hx'.1 y hy'.1 hxy
            simp only [hxv, hyv, if_true, if_false] at hg
            split_ifs at hg <;> omega
          · have e1 := hD x hx'.1 hxv
            have e2 := hl y (mem_filter.mpr ⟨hy'.1, hyv⟩)
            have hm := hM x hx'.1 y hy'.1 hxy
            simp only [hxv, hyv, if_true, if_false] at hg
            split_ifs at hg <;> omega
          · have e1 := hD x hx'.1 hxv
            have e2 := hD y hy'.1 hyv
            simp only [hxv, hyv, if_false] at hg
            omega)
      omega
    · left
      have := card_le_of_inj (S := P.filter (fun p : ℕ × ℕ => p.2 < s0.2 + 1))
        (fun p => if p.1 < v then p.1 / 2 else p.1 / 2 - 1) 0 ((s0.2 - 1) / 2 - 1)
        (fun x hx => by
          have hx' := mem_filter.mp hx
          have h1 := hP x hx'.1; have h2 := hvP x hx'.1
          by_cases hxv : x.1 < v
          · have := hr x (mem_filter.mpr ⟨hx'.1, hxv⟩)
            simp only [hxv, if_true]
            omega
          · have := hD x hx'.1 hxv
            simp only [hxv, if_false]
            omega)
        (fun x hx y hy hg => by
          have hx' := mem_filter.mp hx
          have hy' := mem_filter.mp hy
          by_contra hxy
          have hxy2 := ne_iff'.mp hxy
          have h1 := hP x hx'.1; have h2 := hvP x hx'.1
          have k1 := hP y hy'.1; have k2 := hvP y hy'.1
          have e1 : x.2 = s0.2 := by
            by_cases hxv : x.1 < v
            · exact hr x (mem_filter.mpr ⟨hx'.1, hxv⟩)
            · have := hD x hx'.1 hxv; omega
          have e2 : y.2 = s0.2 := by
            by_cases hyv : y.1 < v
            · exact hr y (mem_filter.mpr ⟨hy'.1, hyv⟩)
            · have := hD y hy'.1 hyv; omega
          split_ifs at hg <;> omega)
      omega
  refine ⟨s0.2 + 1, by omega, by omega, hsep, ?_, Or.inr ⟨⟨s0, hs0'.1, rfl⟩, ?_⟩⟩
  · rcases hbc with h | ⟨h1, h2⟩
    · by_cases hR : v + 3 ≤ s0.2
      · have := PiB_int (u := α + 2) (v := s0.2 + 1 - 1) hα (l := v + 2) (r := s0.2)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      · omega
    · have := PiB_int (u := α + 2) (v := s0.2 + 1 - 1) hα (l := α + 2) (r := s0.2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  · rcases hbc with h | ⟨h1, h2⟩
    · left; omega
    · right; exact ⟨h1, by omega⟩

/-- the members of `𝒫` split at `z` -/
theorem card_split (P : Finset (ℕ × ℕ)) (z : ℕ) (hle : ∀ p ∈ P, p.1 ≤ p.2)
    (h : ∀ p ∈ P, p.2 < z ∨ z ≤ p.1) :
    P.card = (P.filter (fun p : ℕ × ℕ => p.2 < z)).card +
      (P.filter (fun p : ℕ × ℕ => z ≤ p.1)).card := by
  rw [← card_filter_add_card_filter_not (s := P) (fun p : ℕ × ℕ => p.2 < z)]
  congr 2
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, h1⟩; exact ⟨hp, by have := h p hp; omega⟩
  · rintro ⟨hp, h1⟩
    exact ⟨hp, by have := hle p hp; omega⟩

/-- **Cut lemma, total form**: `|𝒫| ≤ (v - α)/2 + Π(α + 2, A)` -/
theorem cut_total {α : ℕ} (hα : α < 2) (A v : ℕ) (P : Finset (ℕ × ℕ)) (hP : Al α A P)
    (hM : Lam P) (hv : v % 2 = α) (hvP : ∀ p ∈ P, v < p.2 ∧ v ≠ p.1) :
    P.card ≤ (v - α) / 2 + PiB α (α + 2) A := by
  rcases P.eq_empty_or_nonempty with he | ⟨p0, hp0⟩
  · simp [he]
  obtain ⟨z, hz1, hz2, hsep, hN, hcase⟩ := cut hα A v P hP hM hv hvP
  have hzA : z - 1 ≤ A := by
    rcases hcase with ⟨h1, _⟩ | ⟨⟨p, hp, hpz⟩, _⟩
    · have := hP p0 hp0; have := hvP p0 hp0; omega
    · have := hP p hp; omega
  have hR := laminar α hα (A + 1) z A (P.filter (fun p : ℕ × ℕ => z ≤ p.1)) (by omega)
    (fun p hp => by
      have hp' := mem_filter.mp hp
      have := hP p hp'.1
      omega)
    (fun p hp q hq hpq => hM p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq)
  have hs := PiB_super (u := α + 2) (y := z - 1) (v := A) hα (by omega) (by omega) hzA
  have hsplit := card_split P z (fun p hp => (hP p hp).2.2.1) hsep
  have : z - 1 + 1 = z := by omega
  rw [this] at hs
  omega


/-! ## Reflection -/

/-- the reflection `t ↦ c - t` of an interval -/
def rf (c : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (c - p.2, c - p.1)

theorem rf_props {α A : ℕ} (hα : α < 2) (hA : A % 2 = 1 - α) (P : Finset (ℕ × ℕ))
    (hP : Al α A P) (hM : Lam P) :
    Al α A (P.image (rf (A + α))) ∧ Lam (P.image (rf (A + α))) ∧
      (P.image (rf (A + α))).card = P.card := by
  have hinj : Set.InjOn (rf (A + α)) P := by
    intro x hx y hy h
    have h1 := hP x hx; have h2 := hP y hy
    simp only [rf, Prod.mk.injEq] at h
    apply Prod.ext <;> omega
  refine ⟨?_, ?_, card_image_of_injOn hinj⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have := hP p hp
    simp only [rf]
    omega
  · intro q hq q' hq' hne
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hq'
    have hpp : p ≠ p' := by rintro rfl; exact hne rfl
    have := hM p hp p' hp' hpp
    have := hP p hp; have := hP p' hp'
    simp only [rf]
    omega

/-- **Cut lemma, reflected**: a forbidden point `w` on the right -/
theorem cutR {α : ℕ} (hα : α < 2) (A w : ℕ) (hA : A % 2 = 1 - α) (P : Finset (ℕ × ℕ))
    (hP : Al α A P) (hM : Lam P) (hne : P.Nonempty) (hw : w % 2 = 1 - α) (hwA : w ≤ A)
    (hwP : ∀ p ∈ P, p.1 < w ∧ p.2 ≠ w) :
    ∃ y, y % 2 = α ∧ y + 1 ≤ w ∧ (∀ p ∈ P, y ≤ p.1 ∨ p.2 < y) ∧
      (P.filter (fun p : ℕ × ℕ => y ≤ p.1)).card ≤ (A - w) / 2 + PiB α y (A - 2) ∧
      (y + 1 = w ∨ ∃ p ∈ P, p.1 = y) := by
  obtain ⟨hRA, hRM, hRc⟩ := rf_props hα hA P hP hM
  obtain ⟨p0, hp0⟩ := hne
  have hp0' := hP p0 hp0
  have hw0 := hwP p0 hp0
  obtain ⟨z, hz1, hz2, hsep, hN, hcase⟩ := cut hα A (A + α - w) _ hRA hRM (by omega)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have := hP p hp; have := hwP p hp
      simp only [rf]
      omega)
  have hzc : z ≤ A + α + 1 := by
    rcases hcase with ⟨h1, _⟩ | ⟨⟨q, hq, hqz⟩, _⟩
    · omega
    · have := hRA q hq; omega
  have hlast : A + α + 1 - z + 1 = w ∨ ∃ p ∈ P, p.1 = A + α + 1 - z := by
    rcases hcase with ⟨h1, _⟩ | ⟨⟨q, hq, hqz⟩, _⟩
    · left; omega
    · right
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have := hP p hp
      simp only [rf] at hqz
      exact ⟨p, hp, by omega⟩
  clear hcase
  refine ⟨A + α + 1 - z, ?_, ?_, ?_, ?_, hlast⟩
  all_goals clear hlast
  · omega
  · omega
  · intro p hp
    have h1 := hsep _ (mem_image_of_mem _ hp)
    have h2 := hP p hp
    simp only [rf] at h1
    omega
  · have hle : (P.filter (fun p : ℕ × ℕ => A + α + 1 - z ≤ p.1)).card ≤
        ((P.image (rf (A + α))).filter (fun p : ℕ × ℕ => p.2 < z)).card := by
      apply card_le_card_of_injOn (rf (A + α))
      · intro p hp
        have hp' := mem_filter.mp hp
        have := hP p hp'.1
        simp only [coe_filter, Set.mem_ofPred_eq]
        refine ⟨mem_image_of_mem _ hp'.1, ?_⟩
        simp only [rf]
        omega
      · intro x hx y hy h
        have h1 := hP x (mem_filter.mp hx).1; have h2 := hP y (mem_filter.mp hy).1
        simp only [rf, Prod.mk.injEq] at h
        apply Prod.ext <;> omega
    have hpi := PiB_refl (α := α) (u := α + 2) (v := z - 1) (c := A + α) hα (by omega) (by omega)
    have e1 : A + α - (z - 1) = A + α + 1 - z := by omega
    have e2 : A + α - (α + 2) = A - 2 := by omega
    rw [e1, e2] at hpi
    have e3 : (A + α - w - α) / 2 = (A - w) / 2 := by omega
    rw [e3] at hN
    omega

/-- **Cut lemma, reflected, total form**: `|𝒫| ≤ (A - w)/2 + Π(α, A - 2)` -/
theorem cutR_total {α : ℕ} (hα : α < 2) (A w : ℕ) (hA : A % 2 = 1 - α) (P : Finset (ℕ × ℕ))
    (hP : Al α A P) (hM : Lam P) (hw : w % 2 = 1 - α) (hwA : w ≤ A)
    (hwP : ∀ p ∈ P, p.1 < w ∧ p.2 ≠ w) :
    P.card ≤ (A - w) / 2 + PiB α α (A - 2) := by
  obtain ⟨hRA, hRM, hRc⟩ := rf_props hα hA P hP hM
  have h := cut_total hα A (A + α - w) _ hRA hRM (by omega)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have := hP p hp; have := hwP p hp
      simp only [rf]
      omega)
  have hpi := PiB_refl (α := α) (u := α + 2) (v := A) (c := A + α) hα (by omega) (by omega)
  have e1 : A + α - A = α := by omega
  have e2 : A + α - (α + 2) = A - 2 := by omega
  rw [e1, e2] at hpi
  have e3 : (A + α - w - α) / 2 = (A - w) / 2 := by omega
  rw [hRc, e3] at h
  omega

/-- the part of the two-cut lemma where the first cut `z` lies left of `w` -/
theorem twocut_left {α : ℕ} (hα : α < 2) (A v w z : ℕ) (hA : A % 2 = 1 - α)
    (P : Finset (ℕ × ℕ)) (hP : Al α A P) (hM : Lam P) (hv : v % 2 = α) (hw : w % 2 = 1 - α)
    (hwA : w ≤ A) (hwP : ∀ p ∈ P, p.1 < w ∧ p.2 ≠ w)
    (hz1 : z % 2 = α) (hz2 : v + 2 ≤ z) (hzw : z + 1 ≤ w) (hsep : ∀ p ∈ P, p.2 < z ∨ z ≤ p.1)
    (hN : (P.filter (fun p : ℕ × ℕ => p.2 < z)).card ≤ (v - α) / 2 + PiB α (α + 2) (z - 1)) :
    P.card ≤ (v - α) / 2 + (A - w) / 2 + PiB α (α + 2) (A - 2) := by
  have hle : ∀ p ∈ P, p.1 ≤ p.2 := fun p hp => (hP p hp).2.2.1
  have hsplit := card_split P z hle hsep
  set P' := P.filter (fun p : ℕ × ℕ => z ≤ p.1) with hP'def
  have hP'A : Al α A P' := fun p hp => hP p (mem_filter.mp hp).1
  have hP'M : Lam P' := fun p hp q hq hpq => hM p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq
  rcases P'.eq_empty_or_nonempty with he' | hne'
  · rw [he', card_empty] at hsplit
    have := PiB_mono (α := α) (u1 := α + 2) (v1 := z - 1) (u2 := α + 2) (v2 := A - 2) hα
      le_rfl (by omega)
    omega
  obtain ⟨y, hy1, hy2, hysep, hyN, hycase⟩ := cutR hα A w hA P' hP'A hP'M hne' hw hwA
    (fun p hp => hwP p (mem_filter.mp hp).1)
  have hyz : z ≤ y := by
    rcases hycase with h | ⟨p, hp, hpy⟩
    · omega
    · have := mem_filter.mp hp; omega
  clear hycase
  have hsplit' : P'.card = (P'.filter (fun p : ℕ × ℕ => p.2 < y)).card +
      (P'.filter (fun p : ℕ × ℕ => y ≤ p.1)).card := by
    rw [← card_filter_add_card_filter_not (s := P') (fun p : ℕ × ℕ => p.2 < y)]
    congr 2
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hp, h1⟩; exact ⟨hp, by have := hysep p hp; omega⟩
    · rintro ⟨hp, h1⟩
      exact ⟨hp, by have := hle p (mem_filter.mp hp).1; omega⟩
  have hmid := laminar α hα (A + 1) z (y - 1) (P'.filter (fun p : ℕ × ℕ => p.2 < y)) (by omega)
    (fun p hp => by
      have hp' := mem_filter.mp hp
      have hp'' := mem_filter.mp hp'.1
      have := hP p hp''.1
      omega)
    (fun p hp q hq hpq => hP'M p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq)
  have s1 := PiB_super (u := α + 2) (y := z - 1) (v := y - 1) hα (by omega) (by omega)
    (by omega)
  have s2 := PiB_super (u := α + 2) (y := y - 1) (v := A - 2) hα (by omega) (by omega)
    (by omega)
  have e1 : z - 1 + 1 = z := by omega
  have e2 : y - 1 + 1 = y := by omega
  rw [e1] at s1
  rw [e2] at s2
  omega

/-- **Two-cut lemma** -/
theorem twocut {α : ℕ} (hα : α < 2) (A v w : ℕ) (hA : A % 2 = 1 - α) (P : Finset (ℕ × ℕ))
    (hP : Al α A P) (hM : Lam P) (hv : v % 2 = α) (hw : w % 2 = 1 - α) (hvw : v < w)
    (hwA : w ≤ A) (hvP : ∀ p ∈ P, v < p.2 ∧ v ≠ p.1) (hwP : ∀ p ∈ P, p.1 < w ∧ p.2 ≠ w) :
    P.card ≤ (v - α) / 2 + (A - w) / 2 + PiB α (α + 2) (A - 2) := by
  rcases P.eq_empty_or_nonempty with he | ⟨p0, hp0⟩
  · simp [he]
  have hle : ∀ p ∈ P, p.1 ≤ p.2 := fun p hp => (hP p hp).2.2.1
  obtain ⟨z, hz1, hz2, hsep, hN, hcase⟩ := cut hα A v P hP hM hv hvP
  rcases hcase with ⟨h1, h2⟩ | ⟨⟨pz, hpz, hpzz⟩, hbc⟩
  · -- case (a): `z = v + 2`, nothing ends before `z`
    by_cases hvw' : v + 1 = w
    · exfalso
      have hs := hsep p0 hp0
      have := hwP p0 hp0
      have hnot : p0 ∉ P.filter (fun p : ℕ × ℕ => p.2 < z) := by
        rw [card_eq_zero] at h2; rw [h2]; exact Finset.notMem_empty _
      have hn2 : ¬ p0.2 < z := fun h => hnot (mem_filter.mpr ⟨hp0, h⟩)
      have := hle p0 hp0
      omega
    · exact twocut_left hα A v w z hA P hP hM hv hw hwA hwP hz1 hz2 (by omega) hsep hN
  · have hpzA := hP pz hpz
    have hpzw := hwP pz hpz
    rcases lt_or_gt_of_ne (show z - 1 ≠ w by omega) with hlt | hgt
    · exact twocut_left hα A v w z hA P hP hM hv hw hwA hwP hz1 hz2 (by omega) hsep hN
    -- every member ends before `z`
    have hsplit := card_split P z hle hsep
    have hall : (P.filter (fun p : ℕ × ℕ => z ≤ p.1)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp
      have := hwP p hp
      omega
    rcases hbc with h | ⟨h1, h2⟩
    · by_cases hR : v + 3 ≤ w
      · have := PiB_int (u := α + 2) (v := A - 2) hα (l := v + 2) (r := w)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      · omega
    · have := PiB_int (u := α + 2) (v := A - 2) hα (l := α + 2) (r := w)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      omega


end LatticePaths.TwoRows
