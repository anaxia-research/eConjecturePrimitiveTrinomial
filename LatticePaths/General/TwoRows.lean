import Mathlib

/-!
# Two rows of cells

A monotone lattice path from `(0,0)` to `(a,2)` is determined by the two lines `x = l` and
`x = r` (`l ≤ r ≤ a`) on which it takes its north steps; we write it as the pair `(l, r)`.
`common a p q` is the number of unit edges shared by the paths `p` and `q`: the first
`min l l'` edges of the bottom row, the vertical edge at height one if `l = l'`, the overlap of
`[l, r]` and `[l', r']` in the middle row, the vertical edge at height two if `r = r'`, and the
last `a - max r r'` edges of the top row.

A family `F` is *matching* (`IsFam a 0 F`) if any two members share a number of edges congruent
to the length `a + 2` modulo two, and *mismatched* (`IsFam a 1 F`) if the number has the other
parity. `M(a,2)` and `M*(a,2)` are the largest sizes of such families.

Main results:
* `matching_exact`: for `a ≥ 2` the largest matching family has `⌊a/2⌋ + 3` members.
-/

set_option linter.unusedVariables false

namespace LatticePaths.TwoRows

open Finset

/-- the number of common edges of the paths `p = (l, r)` and `q = (l', r')` to `(a, 2)` -/
def common (a : ℕ) (p q : ℕ × ℕ) : ℕ :=
  min p.1 q.1 + (if p.1 = q.1 then 1 else 0) + (min p.2 q.2 - max p.1 q.1)
    + (if p.2 = q.2 then 1 else 0) + (a - max p.2 q.2)

/-- `F` consists of paths to `(a, 2)`, any two of which share a number of edges congruent to
`a + e` modulo `2` (`e = 0`: matching family, `e = 1`: mismatched family) -/
def IsFam (a e : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ F, p.1 ≤ p.2 ∧ p.2 ≤ a) ∧
    ∀ p ∈ F, ∀ q ∈ F, p ≠ q → common a p q % 2 = (a + e) % 2

set_option hygiene false in
/-- split on the parities of the four ends of two paths `x`, `y` and simplify the hypothesis
`facts` accordingly -/
macro "psplit" x:term:max y:term:max : tactic => `(tactic| (
  rcases Nat.mod_two_eq_zero_or_one ($x).1 with hx1 | hx1 <;>
  rcases Nat.mod_two_eq_zero_or_one ($x).2 with hx2 | hx2 <;>
  rcases Nat.mod_two_eq_zero_or_one ($y).1 with hy1 | hy1 <;>
  rcases Nat.mod_two_eq_zero_or_one ($y).2 with hy2 | hy2 <;>
  simp only [hx1, hx2, hy1, hy2, true_implies, false_implies, implies_true, zero_ne_one,
    one_ne_zero, eq_self_iff_true, IsEmpty.forall_iff, forall_const, true_and, and_true,
    ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false] at facts))

theorem ne_iff' {p q : ℕ × ℕ} : p ≠ q ↔ (p.1 ≠ q.1 ∨ p.2 ≠ q.2) := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (Prod.ext h'.1 h'.2)
  · rintro (h | h) rfl <;> exact h rfl

/-- counting by an injection into an interval -/
theorem card_le_of_inj {S : Finset (ℕ × ℕ)} (g : ℕ × ℕ → ℕ) (lo hi : ℕ)
    (hmap : ∀ x ∈ S, lo ≤ g x ∧ g x ≤ hi) (hinj : ∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y) :
    S.card ≤ hi + 1 - lo := by
  have h := Finset.card_le_card_of_injOn g (s := S) (t := Finset.Icc lo hi)
    (fun x hx => by simpa [Finset.mem_Icc] using hmap x hx) (fun x hx y hy h => hinj x hx y hy h)
  simpa using h

/-! ## The rules for matching families -/

/-- what `d ≡ 0` says about two distinct paths `p`, `q`, according to the classes of their ends -/
def MR (p q : ℕ × ℕ) : Prop :=
    (p.1 % 2 = q.1 % 2 → p.2 % 2 = q.2 % 2 → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    (p.1 % 2 = q.1 % 2 → p.2 % 2 = q.2 % 2 → p.1 % 2 ≠ p.2 % 2 → p.1 ≤ q.2 ∧ q.1 ≤ p.2) ∧
    (p.1 % 2 = 1 → p.2 % 2 = 1 → q.1 % 2 = 0 → q.2 % 2 = 0 → p.1 < q.2 ∧ q.1 < p.2) ∧
    (p.1 % 2 = 0 → p.2 % 2 = 0 → q.1 % 2 = 0 → q.2 % 2 = 1 → q.2 < p.1 ∨ p.1 = q.1) ∧
    (p.1 % 2 = 1 → p.2 % 2 = 1 → q.1 % 2 = 0 → q.2 % 2 = 1 → p.2 < q.1 ∨ p.2 = q.2) ∧
    (p.1 % 2 = 1 → p.2 % 2 = 1 → q.1 % 2 = 1 → q.2 % 2 = 0 → q.2 < p.1 ∨ p.1 = q.1) ∧
    (p.1 % 2 = 0 → p.2 % 2 = 0 → q.1 % 2 = 1 → q.2 % 2 = 0 → p.2 < q.1 ∨ p.2 = q.2)

theorem mrule {a : ℕ} {p q : ℕ × ℕ} (hp : p.1 ≤ p.2 ∧ p.2 ≤ a) (hq : q.1 ≤ q.2 ∧ q.2 ≤ a)
    (hne : p ≠ q) (h : common a p q % 2 = (a + 0) % 2) : MR p q := by
  rw [ne_iff'] at hne
  unfold common at h
  unfold MR
  split_ifs at h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega

theorem mr {a : ℕ} {F : Finset (ℕ × ℕ)} (hF : IsFam a 0 F) {p q : ℕ × ℕ} (hp : p ∈ F)
    (hq : q ∈ F) (hne : p ≠ q) : MR p q :=
  mrule (hF.1 p hp) (hF.1 q hq) hne (hF.2 p hp q hq hne)

/-- if two paths have ends of different parities they are different -/
theorem ne_of_par {p q : ℕ × ℕ} (h : p.1 % 2 ≠ q.1 % 2 ∨ p.2 % 2 ≠ q.2 % 2) : p ≠ q := by
  rintro rfl; omega

/-- with two members in the class `P`, the class `E` lies to the right of `P` and `O` to its left -/
theorem P_two {a : ℕ} {F : Finset (ℕ × ℕ)} (hF : IsFam a 0 F)
    (hk : 1 < (F.filter (fun p : ℕ × ℕ => p.1 % 2 = 0 ∧ p.2 % 2 = 1)).card) :
    (∀ e ∈ F, ∀ p ∈ F, e.1 % 2 = 0 → e.2 % 2 = 0 → p.1 % 2 = 0 → p.2 % 2 = 1 → p.2 < e.1) ∧
    (∀ o ∈ F, ∀ p ∈ F, o.1 % 2 = 1 → o.2 % 2 = 1 → p.1 % 2 = 0 → p.2 % 2 = 1 → o.2 < p.1) := by
  constructor
  · intro e he p hp e1 e2 p1 p2
    have hpP : p ∈ F.filter (fun p : ℕ × ℕ => p.1 % 2 = 0 ∧ p.2 % 2 = 1) := by
      simp only [mem_filter]; exact ⟨hp, p1, p2⟩
    obtain ⟨p', hp', hne⟩ := Finset.exists_mem_ne hk p
    simp only [mem_filter] at hp'
    have h1 := (mr hF he hp (ne_of_par (by omega))).2.2.2.1 e1 e2 p1 p2
    have h2 := (mr hF he hp'.1 (ne_of_par (by omega))).2.2.2.1 e1 e2 hp'.2.1 hp'.2.2
    have h3 := mr hF hp hp'.1 (Ne.symm hne)
    have h4 := h3.1 (by omega) (by omega)
    have h5 := h3.2.1 (by omega) (by omega) (by omega)
    omega
  · intro o ho p hp o1 o2 p1 p2
    have hpP : p ∈ F.filter (fun p : ℕ × ℕ => p.1 % 2 = 0 ∧ p.2 % 2 = 1) := by
      simp only [mem_filter]; exact ⟨hp, p1, p2⟩
    obtain ⟨p', hp', hne⟩ := Finset.exists_mem_ne hk p
    simp only [mem_filter] at hp'
    have h1 := (mr hF ho hp (ne_of_par (by omega))).2.2.2.2.1 o1 o2 p1 p2
    have h2 := (mr hF ho hp'.1 (ne_of_par (by omega))).2.2.2.2.1 o1 o2 hp'.2.1 hp'.2.2
    have h3 := mr hF hp hp'.1 (Ne.symm hne)
    have h4 := h3.1 (by omega) (by omega)
    have h5 := h3.2.1 (by omega) (by omega) (by omega)
    omega

/-- with two members in the class `Q`, the class `E` lies to the left of `Q` and `O` to its right -/
theorem Q_two {a : ℕ} {F : Finset (ℕ × ℕ)} (hF : IsFam a 0 F)
    (hk : 1 < (F.filter (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 0)).card) :
    (∀ e ∈ F, ∀ q ∈ F, e.1 % 2 = 0 → e.2 % 2 = 0 → q.1 % 2 = 1 → q.2 % 2 = 0 → e.2 < q.1) ∧
    (∀ o ∈ F, ∀ q ∈ F, o.1 % 2 = 1 → o.2 % 2 = 1 → q.1 % 2 = 1 → q.2 % 2 = 0 → q.2 < o.1) := by
  constructor
  · intro e he q hq e1 e2 q1 q2
    have hqQ : q ∈ F.filter (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 0) := by
      simp only [mem_filter]; exact ⟨hq, q1, q2⟩
    obtain ⟨q', hq', hne⟩ := Finset.exists_mem_ne hk q
    simp only [mem_filter] at hq'
    have h1 := (mr hF he hq (ne_of_par (by omega))).2.2.2.2.2.2 e1 e2 q1 q2
    have h2 := (mr hF he hq'.1 (ne_of_par (by omega))).2.2.2.2.2.2 e1 e2 hq'.2.1 hq'.2.2
    have h3 := mr hF hq hq'.1 (Ne.symm hne)
    have h4 := h3.1 (by omega) (by omega)
    have h5 := h3.2.1 (by omega) (by omega) (by omega)
    omega
  · intro o ho q hq o1 o2 q1 q2
    have hqQ : q ∈ F.filter (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 0) := by
      simp only [mem_filter]; exact ⟨hq, q1, q2⟩
    obtain ⟨q', hq', hne⟩ := Finset.exists_mem_ne hk q
    simp only [mem_filter] at hq'
    have h1 := (mr hF ho hq (ne_of_par (by omega))).2.2.2.2.2.1 o1 o2 q1 q2
    have h2 := (mr hF ho hq'.1 (ne_of_par (by omega))).2.2.2.2.2.1 o1 o2 hq'.2.1 hq'.2.2
    have h3 := mr hF hq hq'.1 (Ne.symm hne)
    have h4 := h3.1 (by omega) (by omega)
    have h5 := h3.2.1 (by omega) (by omega) (by omega)
    omega

/-- in a matching family the members of one class `P` (`c = 0`) or `Q` (`c = 1`) pairwise
meet, so all their left ends lie below all their right ends; hence there are at most
`(a + 3) / 4` of them -/
theorem span_bound {a c : ℕ} {F : Finset (ℕ × ℕ)} (hF : IsFam a 0 F) (hc : c < 2) :
    4 * (F.filter (fun p : ℕ × ℕ => p.1 % 2 = c ∧ p.2 % 2 = 1 - c)).card ≤ a + 3 := by
  rcases (F.filter (fun p : ℕ × ℕ => p.1 % 2 = c ∧ p.2 % 2 = 1 - c)).eq_empty_or_nonempty
    with h | h
  · rw [h]; simp
  obtain ⟨m, hm, hmax⟩ := (F.filter (fun p : ℕ × ℕ => p.1 % 2 = c ∧ p.2 % 2 = 1 - c)).exists_max_image
    (fun p => p.1) h
  have hm' := mem_filter.mp hm
  have vm := hF.1 m hm'.1
  have key : ∀ x ∈ F.filter (fun p : ℕ × ℕ => p.1 % 2 = c ∧ p.2 % 2 = 1 - c),
      x.1 ≤ m.1 ∧ m.1 < x.2 := by
    intro x hx
    have hx' := mem_filter.mp hx
    refine ⟨hmax x hx, ?_⟩
    by_cases hxm : x = m
    · subst hxm; omega
    · have h1 := (mr hF hx'.1 hm'.1 hxm).2.1 (by omega) (by omega) (by omega)
      omega
  have b1 := card_le_of_inj (S := F.filter (fun p : ℕ × ℕ => p.1 % 2 = c ∧ p.2 % 2 = 1 - c))
    (fun x => x.1 / 2) 0 (m.1 / 2)
    (fun x hx => by have := key x hx; omega)
    (fun x hx y hy hg => by
      by_contra hne
      have hx' := mem_filter.mp hx
      have hy' := mem_filter.mp hy
      have h1 := (mr hF hx'.1 hy'.1 hne).1 (by omega) (by omega)
      omega)
  have b2 := card_le_of_inj (S := F.filter (fun p : ℕ × ℕ => p.1 % 2 = c ∧ p.2 % 2 = 1 - c))
    (fun x => x.2 / 2) ((m.1 + 1) / 2) ((a + c - 1) / 2)
    (fun x hx => by
      have := key x hx
      have hx' := mem_filter.mp hx
      have vx := hF.1 x hx'.1
      omega)
    (fun x hx y hy hg => by
      by_contra hne
      have hx' := mem_filter.mp hx
      have hy' := mem_filter.mp hy
      have h1 := (mr hF hx'.1 hy'.1 hne).1 (by omega) (by omega)
      omega)
  omega

/-- **Upper bound for matching families**: `M(a, 2) ≤ ⌊a/2⌋ + 3`. -/
theorem matching_upper (a : ℕ) (F : Finset (ℕ × ℕ)) (hF : IsFam a 0 F) :
    F.card ≤ a / 2 + 3 := by
  classical
  have hs1 := card_filter_add_card_filter_not (s := F) (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 0)
  have hs2 := card_filter_add_card_filter_not (s := F) (fun p : ℕ × ℕ => p.1 % 2 = 0 ∧ p.2 % 2 = 1)
  have hs3 := card_filter_add_card_filter_not (s := F) (fun p : ℕ × ℕ => p.1 % 2 = p.2 % 2)
  have hs4 := card_filter_add_card_filter_not
    (s := F.filter (fun p : ℕ × ℕ => ¬ p.1 % 2 = p.2 % 2)) (fun p : ℕ × ℕ => p.1 % 2 = 0)
  rw [filter_filter, filter_filter] at hs4
  have e1 : F.filter (fun p : ℕ × ℕ => ¬ p.1 % 2 = p.2 % 2 ∧ p.1 % 2 = 0) =
      F.filter (fun p : ℕ × ℕ => p.1 % 2 = 0 ∧ p.2 % 2 = 1) := by
    apply filter_congr; intro x _; constructor <;> intro h <;> omega
  have e2 : F.filter (fun p : ℕ × ℕ => ¬ p.1 % 2 = p.2 % 2 ∧ ¬ p.1 % 2 = 0) =
      F.filter (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 0) := by
    apply filter_congr; intro x _; constructor <;> intro h <;> omega
  rw [e1, e2] at hs4
  have sP := span_bound (c := 0) hF (by norm_num)
  have sQ := span_bound (c := 1) hF (by norm_num)
  simp only [Nat.sub_zero, Nat.sub_self] at sP sQ
  by_cases hP : 1 < (F.filter (fun p : ℕ × ℕ => p.1 % 2 = 0 ∧ p.2 % 2 = 1)).card <;>
    by_cases hQ : 1 < (F.filter (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 0)).card
  · -- two members in `P` and two in `Q`
    obtain ⟨hPE, hPO⟩ := P_two hF hP
    obtain ⟨hQE, hQO⟩ := Q_two hF hQ
    obtain ⟨p0, hp0⟩ := card_pos.mp
      (by omega : 0 < (F.filter (fun p : ℕ × ℕ => p.1 % 2 = 0 ∧ p.2 % 2 = 1)).card)
    have hp0' := mem_filter.mp hp0
    have vp0 := hF.1 p0 hp0'.1
    by_cases hE : ∃ e ∈ F, e.1 % 2 = 0 ∧ e.2 % 2 = 0
    · -- then `O` is empty, and `P`, `E`, `Q` follow each other from left to right
      obtain ⟨e0, he0, he01, he02⟩ := hE
      have ve0 := hF.1 e0 he0
      have noO : ∀ o ∈ F, o.1 % 2 = 1 → o.2 % 2 = 1 → False := by
        intro o ho o1 o2
        have h1 := (mr hF ho he0 (ne_of_par (by omega))).2.2.1 o1 o2 he01 he02
        have h2 := hPO o ho p0 hp0'.1 o1 o2 hp0'.2.1 hp0'.2.2
        have h3 := hPE e0 he0 p0 hp0'.1 he01 he02 hp0'.2.1 hp0'.2.2
        omega
      have b := card_le_of_inj (S := F) (fun x => (x.1 + 1) / 2) 0 ((a + 1) / 2)
        (fun x hx => by have := hF.1 x hx; omega)
        (fun x hx y hy hg => by
          by_contra hne
          have vx := hF.1 x hx
          have vy := hF.1 y hy
          have facts := And.intro (mr hF hx hy hne) <| And.intro (noO x hx) <| And.intro (noO y hy) <|
            And.intro (hPE x hx y hy) <| And.intro (hPE y hy x hx) <| And.intro (hQE x hx y hy) <|
            And.intro (hQE y hy x hx) <|
            And.intro (fun h1 h2 => hPE e0 he0 x hx he01 he02 h1 h2) <|
            And.intro (fun h1 h2 => hPE e0 he0 y hy he01 he02 h1 h2) <|
            And.intro (fun h1 h2 => hQE e0 he0 x hx he01 he02 h1 h2)
              (fun h1 h2 => hQE e0 he0 y hy he01 he02 h1 h2)
          unfold MR at facts
          psplit x y <;> omega)
      omega
    · by_cases hO : ∃ o ∈ F, o.1 % 2 = 1 ∧ o.2 % 2 = 1
      · -- then `E` is empty, and `Q`, `O`, `P` follow each other from left to right
        obtain ⟨o0, ho0, ho01, ho02⟩ := hO
        have vo0 := hF.1 o0 ho0
        have noE : ∀ e ∈ F, e.1 % 2 = 0 → e.2 % 2 = 0 → False :=
          fun e he e1 e2 => hE ⟨e, he, e1, e2⟩
        have b := card_le_of_inj (S := F) (fun x => x.1 / 2) 0 (a / 2)
          (fun x hx => by have := hF.1 x hx; omega)
          (fun x hx y hy hg => by
            by_contra hne
            have vx := hF.1 x hx
            have vy := hF.1 y hy
            have facts := And.intro (mr hF hx hy hne) <| And.intro (noE x hx) <|
              And.intro (noE y hy) <|
              And.intro (hPO x hx y hy) <| And.intro (hPO y hy x hx) <| And.intro (hQO x hx y hy) <|
              And.intro (hQO y hy x hx) <|
              And.intro (fun h1 h2 => hPO o0 ho0 x hx ho01 ho02 h1 h2) <|
              And.intro (fun h1 h2 => hPO o0 ho0 y hy ho01 ho02 h1 h2) <|
              And.intro (fun h1 h2 => hQO o0 ho0 x hx ho01 ho02 h1 h2)
                (fun h1 h2 => hQO o0 ho0 y hy ho01 ho02 h1 h2)
            unfold MR at facts
            psplit x y <;> omega)
        omega
      · -- only the classes `P` and `Q` occur
        have h0 : (F.filter (fun p : ℕ × ℕ => p.1 % 2 = p.2 % 2)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro x hx hx'
          rcases Nat.mod_two_eq_zero_or_one x.1 with h | h
          · exact hE ⟨x, hx, h, by omega⟩
          · exact hO ⟨x, hx, h, by omega⟩
        omega
  · -- two members in `P`, at most one in `Q`: `O`, `P`, `E` follow each other
    obtain ⟨hPE, hPO⟩ := P_two hF hP
    obtain ⟨p0, hp0⟩ := card_pos.mp
      (by omega : 0 < (F.filter (fun p : ℕ × ℕ => p.1 % 2 = 0 ∧ p.2 % 2 = 1)).card)
    have hp0' := mem_filter.mp hp0
    have vp0 := hF.1 p0 hp0'.1
    have b := card_le_of_inj (S := F.filter (fun p : ℕ × ℕ => ¬ (p.1 % 2 = 1 ∧ p.2 % 2 = 0)))
      (fun x => x.1 / 2) 0 (a / 2)
      (fun x hx => by have := hF.1 x (mem_filter.mp hx).1; omega)
      (fun x hx y hy hg => by
        by_contra hne
        have hx' := mem_filter.mp hx
        have hy' := mem_filter.mp hy
        have vx := hF.1 x hx'.1
        have vy := hF.1 y hy'.1
        have facts := And.intro (mr hF hx'.1 hy'.1 hne) <| And.intro hx'.2 <| And.intro hy'.2 <|
          And.intro (hPE x hx'.1 y hy'.1) <| And.intro (hPE y hy'.1 x hx'.1) <|
          And.intro (hPO x hx'.1 y hy'.1) <| And.intro (hPO y hy'.1 x hx'.1) <|
          And.intro (fun h1 h2 => hPE x hx'.1 p0 hp0'.1 h1 h2 hp0'.2.1 hp0'.2.2) <|
          And.intro (fun h1 h2 => hPE y hy'.1 p0 hp0'.1 h1 h2 hp0'.2.1 hp0'.2.2) <|
          And.intro (fun h1 h2 => hPO x hx'.1 p0 hp0'.1 h1 h2 hp0'.2.1 hp0'.2.2)
            (fun h1 h2 => hPO y hy'.1 p0 hp0'.1 h1 h2 hp0'.2.1 hp0'.2.2)
        unfold MR at facts
        psplit x y <;> omega)
    omega
  · -- two members in `Q`, at most one in `P`: `E`, `Q`, `O` follow each other
    obtain ⟨hQE, hQO⟩ := Q_two hF hQ
    obtain ⟨q0, hq0⟩ := card_pos.mp
      (by omega : 0 < (F.filter (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 0)).card)
    have hq0' := mem_filter.mp hq0
    have vq0 := hF.1 q0 hq0'.1
    have b := card_le_of_inj (S := F.filter (fun p : ℕ × ℕ => ¬ (p.1 % 2 = 0 ∧ p.2 % 2 = 1)))
      (fun x => (x.1 + 1) / 2) 0 ((a + 1) / 2)
      (fun x hx => by have := hF.1 x (mem_filter.mp hx).1; omega)
      (fun x hx y hy hg => by
        by_contra hne
        have hx' := mem_filter.mp hx
        have hy' := mem_filter.mp hy
        have vx := hF.1 x hx'.1
        have vy := hF.1 y hy'.1
        have facts := And.intro (mr hF hx'.1 hy'.1 hne) <| And.intro hx'.2 <| And.intro hy'.2 <|
          And.intro (hQE x hx'.1 y hy'.1) <| And.intro (hQE y hy'.1 x hx'.1) <|
          And.intro (hQO x hx'.1 y hy'.1) <| And.intro (hQO y hy'.1 x hx'.1) <|
          And.intro (fun h1 h2 => hQE x hx'.1 q0 hq0'.1 h1 h2 hq0'.2.1 hq0'.2.2) <|
          And.intro (fun h1 h2 => hQE y hy'.1 q0 hq0'.1 h1 h2 hq0'.2.1 hq0'.2.2) <|
          And.intro (fun h1 h2 => hQO x hx'.1 q0 hq0'.1 h1 h2 hq0'.2.1 hq0'.2.2)
            (fun h1 h2 => hQO y hy'.1 q0 hq0'.1 h1 h2 hq0'.2.1 hq0'.2.2)
        unfold MR at facts
        psplit x y <;> omega)
    omega
  · -- at most one member in each of `P` and `Q`: the classes `E` and `O`
    have b := card_le_of_inj (S := F.filter (fun p : ℕ × ℕ => p.1 % 2 = p.2 % 2))
      (fun x => if x.1 % 2 = 1 then x.1 / 2 else x.2 / 2) 0 (a / 2)
      (fun x hx => by
        have := hF.1 x (mem_filter.mp hx).1
        split_ifs <;> omega)
      (fun x hx y hy hg => by
        by_contra hne
        have hx' := mem_filter.mp hx
        have hy' := mem_filter.mp hy
        have vx := hF.1 x hx'.1
        have vy := hF.1 y hy'.1
        have facts := And.intro (mr hF hx'.1 hy'.1 hne) <| And.intro (mr hF hy'.1 hx'.1 (Ne.symm hne)) <|
          And.intro hx'.2 hy'.2
        unfold MR at facts
        psplit x y <;> split_ifs at hg <;> omega)
    omega

/-! ## The matching family -/

/-- the `i`-th member of the matching family: the points `(2i, 2i)` for `i ≤ ⌊a/2⌋`, then
`(0, 1)` and `(e - 1, e)` with `e = 2⌊a/2⌋` -/
def mfam (a i : ℕ) : ℕ × ℕ :=
  if i ≤ a / 2 then (2 * i, 2 * i)
  else if i = a / 2 + 1 then (0, 1) else (2 * (a / 2) - 1, 2 * (a / 2))

theorem mfam_injOn (a : ℕ) (ha : 2 ≤ a) : Set.InjOn (mfam a) (range (a / 2 + 3) : Set ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  unfold mfam at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

/-- **Lower bound for matching families**: a matching family with `⌊a/2⌋ + 3` members. -/
theorem matching_lower (a : ℕ) (ha : 2 ≤ a) :
    IsFam a 0 ((range (a / 2 + 3)).image (mfam a)) ∧
      ((range (a / 2 + 3)).image (mfam a)).card = a / 2 + 3 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    simp only [mem_image, mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    unfold mfam
    split_ifs <;> simp only <;> omega
  · intro p hp q hq hne
    simp only [mem_image, mem_range] at hp hq
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, rfl⟩ := hq
    rw [ne_iff'] at hne
    unfold mfam at hne ⊢
    unfold common
    split_ifs at hne ⊢ <;> simp only at hne ⊢ <;> omega
  · rw [card_image_of_injOn (mfam_injOn a ha), card_range]

/-- **Theorem.** For `a ≥ 2` the largest matching family of paths from `(0,0)` to `(a,2)` has
`⌊a/2⌋ + 3` members. -/
theorem matching_exact (a : ℕ) (ha : 2 ≤ a) :
    (∃ F, IsFam a 0 F ∧ F.card = a / 2 + 3) ∧ ∀ F, IsFam a 0 F → F.card ≤ a / 2 + 3 :=
  ⟨⟨_, matching_lower a ha⟩, matching_upper a⟩

end LatticePaths.TwoRows
