import LatticePaths.General.TwoRowsStar

/-!
# Two rows of cells: the largest mismatched families

The upper bound by the case analysis on the classes of a mismatched family, and the family that
attains it.
-/

set_option linter.unusedVariables false

namespace LatticePaths.TwoRows

open Finset

/-! ## The upper bound -/

theorem ar_lam {α a : ℕ} (hα : α < 2) (ha : 2 ≤ a) : PiB α 0 a ≤ fstar a := by
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl <;>
    (unfold fstar PiB alen lo' hi'; split_ifs <;> omega)

theorem ar_cut {α a κ : ℕ} (hα : α < 2) (ha : 2 ≤ a) (hκ : κ % 2 = α) (hκa : κ ≤ a) :
    (a - κ) / 2 + 1 + ((κ - α) / 2 + PiB α (α + 2) a) ≤ fstar a := by
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl <;>
    (unfold fstar PiB alen lo' hi'; split_ifs <;> omega)

theorem ar_cutR {α a τ : ℕ} (hα : α < 2) (ha : 2 ≤ a) (hτ : τ % 2 = 1 - α) (hτa : τ ≤ a) :
    (τ - (1 - α)) / 2 + 1 + ((a - (a + α + 1) % 2 - τ) / 2 + PiB α α (a - (a + α + 1) % 2 - 2))
      ≤ fstar a := by
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl <;>
    (unfold fstar PiB alen lo' hi'; split_ifs <;> omega)

theorem ar_two {α a κ μ τ : ℕ} (hα : α < 2) (ha : 2 ≤ a) (hκ : κ % 2 = α) (hμ : μ % 2 = α)
    (hκμ : κ ≤ μ) (hμτ : μ < τ) (hτ : τ % 2 = 1 - α) (hτa : τ ≤ a - (a + α + 1) % 2)
    (hA : α + 3 ≤ a - (a + α + 1) % 2) :
    (κ - α) / 2 + (a - (a + α + 1) % 2 - τ) / 2 + PiB α (α + 2) (a - (a + α + 1) % 2 - 2) +
      ((μ - κ) / 2 + 1) + ((τ - (μ + 1)) / 2 + 1) ≤ fstar a := by
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl <;>
    (unfold fstar PiB alen lo' hi'; split_ifs <;> omega)

theorem ar_3l {α a x : ℕ} (hα : α < 2) (ha : 2 ≤ a) (hx : x % 2 = α) (hx2 : α + 2 ≤ x)
    (hxa : x < a) :
    (a - x - 1) / 2 + 1 - 0 + ((a - x) / 2 + 1) + ((x - 1 - (1 - α)) / 2 + 1) ≤ fstar a := by
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl <;> (unfold fstar; split_ifs <;> omega)

theorem ar_3r {α a y : ℕ} (hα : α < 2) (ha : 2 ≤ a) (hy : y % 2 = 1 - α) (hya : y + 2 ≤ a)
    (hy1 : α < y) :
    (y - 1) / 2 + 1 - 0 + ((a - (y + 1)) / 2 + 1) + ((y - (1 - α)) / 2 + 1) ≤ fstar a := by
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl <;> (unfold fstar; split_ifs <;> omega)

/-- the members of a family split into the mixed class and the two pure classes -/
theorem card_three (F : Finset (ℕ × ℕ)) (α : ℕ) (hα : α < 2) :
    F.card = (F.filter (fun p : ℕ × ℕ => p.1 % 2 ≠ p.2 % 2)).card +
      (F.filter (fun p : ℕ × ℕ => p.1 % 2 = α ∧ p.2 % 2 = α)).card +
      (F.filter (fun p : ℕ × ℕ => p.1 % 2 = 1 - α ∧ p.2 % 2 = 1 - α)).card := by
  have h1 := card_filter_add_card_filter_not (s := F) (fun p : ℕ × ℕ => p.1 % 2 ≠ p.2 % 2)
  have h2 := card_filter_add_card_filter_not
    (s := F.filter (fun p : ℕ × ℕ => ¬ p.1 % 2 ≠ p.2 % 2)) (fun p : ℕ × ℕ => p.1 % 2 = α)
  have e1 : (F.filter (fun p : ℕ × ℕ => ¬ p.1 % 2 ≠ p.2 % 2)).filter
      (fun p : ℕ × ℕ => p.1 % 2 = α) = F.filter (fun p : ℕ × ℕ => p.1 % 2 = α ∧ p.2 % 2 = α) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  have e2 : (F.filter (fun p : ℕ × ℕ => ¬ p.1 % 2 ≠ p.2 % 2)).filter
      (fun p : ℕ × ℕ => ¬ p.1 % 2 = α) =
      F.filter (fun p : ℕ × ℕ => p.1 % 2 = 1 - α ∧ p.2 % 2 = 1 - α) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
  rw [e1, e2] at h2
  omega

/-- families with no member of the classes `P` and `Q` -/
theorem pure_upper (a : ℕ) (ha : 2 ≤ a) (F : Finset (ℕ × ℕ)) (hF : IsFam a 1 F)
    (hmix : ∀ m ∈ F, m.1 % 2 = m.2 % 2) : F.card ≤ fstar a := by
  have hb := hF.1
  have hsplit := card_filter_add_card_filter_not (s := F) (fun p : ℕ × ℕ => p.1 % 2 = 0)
  set E := F.filter (fun p : ℕ × ℕ => p.1 % 2 = 0) with hE
  set O := F.filter (fun p : ℕ × ℕ => ¬ p.1 % 2 = 0) with hO
  have hEs : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → p.1 = q.1 ∨ p.2 = q.2 := by
    intro p hp q hq hpq
    have hp' := mem_filter.mp hp; have hq' := mem_filter.mp hq
    have hm := (ms hF hp'.1 hq'.1 hpq).1
    have := hmix p hp'.1; have := hmix q hq'.1
    exact hm (by omega) (by omega) (by omega)
  have hOs : ∀ p ∈ O, ∀ q ∈ O, p ≠ q → p.1 = q.1 ∨ p.2 = q.2 := by
    intro p hp q hq hpq
    have hp' := mem_filter.mp hp; have hq' := mem_filter.mp hq
    have hm := (ms hF hp'.1 hq'.1 hpq).1
    have := hmix p hp'.1; have := hmix q hq'.1
    exact hm (by omega) (by omega) (by omega)
  have hEO : ∀ p ∈ E, ∀ q ∈ O, p.2 < q.1 ∨ q.2 < p.1 := by
    intro p hp q hq
    have hp' := mem_filter.mp hp; have hq' := mem_filter.mp hq
    have hpq : p ≠ q := by rintro rfl; exact hq'.2 hp'.2
    have hm := (ms hF hp'.1 hq'.1 hpq).2.2.1
    have := hmix p hp'.1; have := hmix q hq'.1
    exact hm (by omega) (by omega) (by omega)
  have hEi : ∀ p ∈ E, p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ p.1 ≤ p.2 ∧ p.2 ≤ a := by
    intro p hp
    have hp' := mem_filter.mp hp
    have := hmix p hp'.1; have := hb p hp'.1
    omega
  have hOi : ∀ p ∈ O, p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ a := by
    intro p hp
    have hp' := mem_filter.mp hp
    have := hmix p hp'.1; have := hb p hp'.1
    omega
  rcases E.eq_empty_or_nonempty with he | hEn
  · have := star_card 1 1 a O (fun p hp => by have := hOi p hp; omega) rfl hOs
    rw [he, card_empty] at hsplit
    unfold fstar; split_ifs <;> omega
  rcases O.eq_empty_or_nonempty with ho | hOn
  · have := star_card 0 0 a E (fun p hp => by have := hEi p hp; omega) rfl hEs
    rw [ho, card_empty] at hsplit
    unfold fstar; split_ifs <;> omega
  rcases separate E O (fun p hp => (hEi p hp).2.2.1) (fun p hp => (hOi p hp).2.2.1) hEs hOs hEO
    hEn hOn with hl | hr
  · obtain ⟨e, he, hemax⟩ := E.exists_max_image (fun p => p.2) hEn
    have he' := hEi e he
    obtain ⟨o0, ho0⟩ := hOn
    have := hl e he o0 ho0
    have := hOi o0 ho0
    have h1 := star_card 0 0 e.2 E
      (fun p hp => by have := hEi p hp; have := hemax p hp; omega) rfl hEs
    have h2 := star_card 1 (e.2 + 1) a O
      (fun p hp => by have := hOi p hp; have := hl e he p hp; omega) (by omega) hOs
    unfold fstar; split_ifs <;> omega
  · obtain ⟨o, ho, homax⟩ := O.exists_max_image (fun p => p.2) hOn
    have ho' := hOi o ho
    obtain ⟨e0, he0⟩ := hEn
    have := hr e0 he0 o ho
    have := hEi e0 he0
    have h1 := star_card 1 1 o.2 O
      (fun p hp => by have := hOi p hp; have := homax p hp; omega) rfl hOs
    have h2 := star_card 0 (o.2 + 1) a E
      (fun p hp => by have := hEi p hp; have := hr p hp o ho; omega) (by omega) hEs
    unfold fstar; split_ifs <;> omega

/-- Case 4 of the upper bound: `𝒳` lies to the left of `𝒴` -/
theorem case4 {α a : ℕ} (hα : α < 2) (ha : 2 ≤ a) (P X Y : Finset (ℕ × ℕ))
    (hPA : Al α (a - (a + α + 1) % 2) P) (hPM : Lam P)
    (hXi : ∀ p ∈ X, p.1 % 2 = α ∧ p.2 % 2 = α ∧ p.1 ≤ p.2 ∧ p.2 ≤ a)
    (hYi : ∀ p ∈ Y, p.1 % 2 = 1 - α ∧ p.2 % 2 = 1 - α ∧ p.1 ≤ p.2 ∧ p.2 ≤ a)
    (hXs : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → p.1 = q.1 ∨ p.2 = q.2)
    (hYs : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → p.1 = q.1 ∨ p.2 = q.2)
    (hl : ∀ p ∈ X, ∀ q ∈ Y, p.2 < q.1)
    (M3 : ∀ x ∈ X, ∀ p ∈ P, x.1 < p.2 ∧ x.1 ≠ p.1)
    (M4 : ∀ y ∈ Y, ∀ p ∈ P, p.1 < y.2 ∧ p.2 ≠ y.2)
    (m0 : ℕ × ℕ) (hm0 : m0 ∈ P) (hXn : X.Nonempty) (hYn : Y.Nonempty) :
    P.card + X.card + Y.card ≤ fstar a := by
  obtain ⟨x, hx, hxmin⟩ := X.exists_min_image (fun p => p.1) hXn
  obtain ⟨x', hx', hxmax⟩ := X.exists_max_image (fun p => p.2) hXn
  obtain ⟨y, hy, hymax⟩ := Y.exists_max_image (fun p => p.2) hYn
  obtain ⟨i11, i12, i13, i14⟩ := hXi x hx
  obtain ⟨i21, i22, i23, i24⟩ := hXi x' hx'
  obtain ⟨i31, i32, i33, i34⟩ := hYi y hy
  have hxx := hxmin x' hx'
  have hxy := hl x' hx' y hy
  obtain ⟨hm31, hm32⟩ := M3 x hx m0 hm0
  obtain ⟨m1, m2, m3, m4⟩ := hPA m0 hm0
  have hτA : y.2 ≤ a - (a + α + 1) % 2 := by clear * - hα i32 i34; omega
  have hA : α + 3 ≤ a - (a + α + 1) % 2 := by clear * - hα i11 hm31 hm32 m1 m2 m3 m4; omega
  have hAp : (a - (a + α + 1) % 2) % 2 = 1 - α := by clear * - hα ha; omega
  have hμ1 : (x'.2 + 1) % 2 = 1 - α := by clear * - hα i22; omega
  have hκτ : x.1 < y.2 := by clear * - hxx i23 hxy i33; omega
  have hμτ : x'.2 < y.2 := by clear * - hxy i33; omega
  have hκμ : x.1 ≤ x'.2 := by clear * - hxx i23; omega
  have h1 := star_card α x.1 x'.2 X
    (fun p hp => by
      obtain ⟨a1, a2, a3, a4⟩ := hXi p hp
      have b1 := hxmin p hp
      have b2 := hxmax p hp
      exact ⟨a1, a2, b1, a3, b2⟩)
    i11 hXs
  have h2 := star_card (1 - α) (x'.2 + 1) y.2 Y
    (fun p hp => by
      obtain ⟨a1, a2, a3, a4⟩ := hYi p hp
      have b1 := hymax p hp
      have b2 := hl x' hx' p hp
      exact ⟨a1, a2, b2, a3, b1⟩)
    hμ1 hYs
  have h3 := twocut hα (a - (a + α + 1) % 2) x.1 y.2 hAp P hPA hPM i11 i32
    hκτ hτA (fun p hp => M3 x hx p hp) (fun p hp => M4 y hy p hp)
  have key := add_le_add (add_le_add h3 h1) h2
  exact key.trans (ar_two hα ha i11 i22 hκμ hμτ i32 hτA hA)

/-- Case 3 of the upper bound: `𝒴` lies to the left of `𝒳` -/
theorem case3 {α a : ℕ} (hα : α < 2) (ha : 2 ≤ a) (P X Y : Finset (ℕ × ℕ))
    (hPi : ∀ p ∈ P, p.1 % 2 = α ∧ p.2 % 2 = 1 - α ∧ p.1 ≤ p.2 ∧ p.2 ≤ a) (hPM : Lam P)
    (hXi : ∀ p ∈ X, p.1 % 2 = α ∧ p.2 % 2 = α ∧ p.1 ≤ p.2 ∧ p.2 ≤ a)
    (hYi : ∀ p ∈ Y, p.1 % 2 = 1 - α ∧ p.2 % 2 = 1 - α ∧ p.1 ≤ p.2 ∧ p.2 ≤ a)
    (hXs : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → p.1 = q.1 ∨ p.2 = q.2)
    (hYs : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → p.1 = q.1 ∨ p.2 = q.2)
    (hr : ∀ p ∈ X, ∀ q ∈ Y, q.2 < p.1)
    (M3 : ∀ x ∈ X, ∀ p ∈ P, x.1 < p.2 ∧ x.1 ≠ p.1)
    (M4 : ∀ y ∈ Y, ∀ p ∈ P, p.1 < y.2 ∧ y.2 ≠ p.2)
    (m0 : ℕ × ℕ) (hm0 : m0 ∈ P) (hXn : X.Nonempty) (hYn : Y.Nonempty) :
    P.card + X.card + Y.card ≤ fstar a := by
  obtain ⟨x0, hx0⟩ := hXn
  obtain ⟨y0, hy0⟩ := hYn
  have hPs : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 = q.1 ∨ p.2 = q.2 := by
    intro p hp q hq hpq
    have c1 := hPM p hp q hq hpq
    have c2 := M3 x0 hx0 p hp
    have c3 := M3 x0 hx0 q hq
    have c4 := M4 y0 hy0 p hp
    have c5 := M4 y0 hy0 q hq
    have c6 := hr x0 hx0 y0 hy0
    clear * - c1 c2 c3 c4 c5 c6
    omega
  obtain ⟨x, hx, hxmin⟩ := X.exists_min_image (fun p => p.1) ⟨x0, hx0⟩
  obtain ⟨y, hy, hymax⟩ := Y.exists_max_image (fun p => p.2) ⟨y0, hy0⟩
  obtain ⟨i11, i12, i13, i14⟩ := hXi x hx
  obtain ⟨i31, i32, i33, i34⟩ := hYi y hy
  have hyx := hr x hx y hy
  obtain ⟨hm31, hm32⟩ := M3 x hx m0 hm0
  obtain ⟨hm41, hm42⟩ := M4 y hy m0 hm0
  obtain ⟨m1, m2, m3, m4⟩ := hPi m0 hm0
  rcases star P hPs m0 hm0 with hlP | hrP
  · -- common left end
    have hx2 : α + 2 ≤ x.1 := by clear * - hα i11 i32 hyx hm41 m1; omega
    have hxa : x.1 < a := by clear * - hm31 m4; omega
    have hpar : (1 - α) % 2 = 1 - α := by clear * - hα; omega
    have h1 := card_le_of_inj (S := P) (fun p => (p.2 - x.1 - 1) / 2) 0 ((a - x.1 - 1) / 2)
      (fun p hp => by
        obtain ⟨a1, a2, a3, a4⟩ := hPi p hp
        have b1 := M3 x hx p hp
        clear * - a1 a2 a3 a4 b1 i11 hα
        constructor <;> omega)
      (fun p hp q hq hg => by
        obtain ⟨a1, a2, a3, a4⟩ := hPi p hp
        obtain ⟨c1, c2, c3, c4⟩ := hPi q hq
        have e1 := hlP p hp
        have e2 := hlP q hq
        have b1 := M3 x hx p hp
        have b2 := M3 x hx q hq
        clear * - a1 a2 a3 a4 c1 c2 c3 c4 e1 e2 b1 b2 hg i11 hα
        apply Prod.ext <;> omega)
    have h2 := star_card α x.1 a X
      (fun p hp => by
        obtain ⟨a1, a2, a3, a4⟩ := hXi p hp
        exact ⟨a1, a2, hxmin p hp, a3, a4⟩) i11 hXs
    have h3 := star_card (1 - α) (1 - α) (x.1 - 1) Y
      (fun p hp => by
        obtain ⟨a1, a2, a3, a4⟩ := hYi p hp
        have b1 := hr x hx p hp
        clear * - a1 a2 a3 a4 b1 hα
        refine ⟨a1, a2, ?_, a3, ?_⟩ <;> omega) hpar hYs
    have key := add_le_add (add_le_add h1 h2) h3
    exact key.trans (ar_3l hα ha i11 hx2 hxa)
  · -- common right end
    have hya : y.2 + 2 ≤ a := by clear * - hyx hm31 m4 i11 i32 hα; omega
    have hy1 : α < y.2 := by clear * - hm41 m1 i32 hα; omega
    have hpar : (1 - α) % 2 = 1 - α := by clear * - hα; omega
    have hpar2 : (y.2 + 1) % 2 = α := by clear * - i32 hα; omega
    have h1 := card_le_of_inj (S := P) (fun p => p.1 / 2) 0 ((y.2 - 1) / 2)
      (fun p hp => by
        obtain ⟨a1, a2, a3, a4⟩ := hPi p hp
        have b1 := M4 y hy p hp
        clear * - a1 a2 a3 a4 b1 i32 hα
        constructor <;> omega)
      (fun p hp q hq hg => by
        obtain ⟨a1, a2, a3, a4⟩ := hPi p hp
        obtain ⟨c1, c2, c3, c4⟩ := hPi q hq
        have e1 := hrP p hp
        have e2 := hrP q hq
        clear * - a1 a2 a3 a4 c1 c2 c3 c4 e1 e2 hg hα
        apply Prod.ext <;> omega)
    have h2 := star_card α (y.2 + 1) a X
      (fun p hp => by
        obtain ⟨a1, a2, a3, a4⟩ := hXi p hp
        have b1 := hr p hp y hy
        exact ⟨a1, a2, b1, a3, a4⟩) hpar2 hXs
    have h3 := star_card (1 - α) (1 - α) y.2 Y
      (fun p hp => by
        obtain ⟨a1, a2, a3, a4⟩ := hYi p hp
        have b1 := hymax p hp
        clear * - a1 a2 a3 a4 b1 hα
        refine ⟨a1, a2, ?_, a3, b1⟩; omega) hpar hYs
    have key := add_le_add (add_le_add h1 h2) h3
    exact key.trans (ar_3r hα ha i32 hya hy1)

/-- **Upper bound for mismatched families.** -/
theorem mismatched_upper (a : ℕ) (ha : 2 ≤ a) (F : Finset (ℕ × ℕ)) (hF : IsFam a 1 F) :
    F.card ≤ fstar a := by
  have hb := hF.1
  by_cases hmix : ∃ m ∈ F, m.1 % 2 ≠ m.2 % 2
  swap
  · push Not at hmix
    exact pure_upper a ha F hF hmix
  -- the mixed class is present
  obtain ⟨m0, hm0, hm0'⟩ := hmix
  obtain ⟨α, hαdef⟩ : ∃ α, α = m0.1 % 2 := ⟨_, rfl⟩
  have hα : α < 2 := by omega
  have hcard := card_three F α hα
  set P := F.filter (fun p : ℕ × ℕ => p.1 % 2 ≠ p.2 % 2) with hPdef
  set X := F.filter (fun p : ℕ × ℕ => p.1 % 2 = α ∧ p.2 % 2 = α) with hXdef
  set Y := F.filter (fun p : ℕ × ℕ => p.1 % 2 = 1 - α ∧ p.2 % 2 = 1 - α) with hYdef
  have hPi : ∀ p ∈ P, p ∈ F ∧ p.1 % 2 = α ∧ p.2 % 2 = 1 - α ∧ p.1 ≤ p.2 ∧ p.2 ≤ a := by
    intro p hp
    have hp' := mem_filter.mp hp
    have := hb p hp'.1
    by_cases hpm : p = m0
    · subst hpm; exact ⟨hp'.1, by omega, by omega, by omega, by omega⟩
    · have := (ms hF hp'.1 hm0 hpm).2.2.2.1 hp'.2 hm0'
      exact ⟨hp'.1, by omega, by omega, by omega, by omega⟩
  have hXi : ∀ p ∈ X, p ∈ F ∧ p.1 % 2 = α ∧ p.2 % 2 = α ∧ p.1 ≤ p.2 ∧ p.2 ≤ a := by
    intro p hp
    have hp' := mem_filter.mp hp
    have := hb p hp'.1
    exact ⟨hp'.1, hp'.2.1, hp'.2.2, by omega, by omega⟩
  have hYi : ∀ p ∈ Y, p ∈ F ∧ p.1 % 2 = 1 - α ∧ p.2 % 2 = 1 - α ∧ p.1 ≤ p.2 ∧ p.2 ≤ a := by
    intro p hp
    have hp' := mem_filter.mp hp
    have := hb p hp'.1
    exact ⟨hp'.1, hp'.2.1, hp'.2.2, by omega, by omega⟩
  have hm0P : m0 ∈ P := mem_filter.mpr ⟨hm0, hm0'⟩
  have hPM : Lam P := by
    intro p hp q hq hpq
    have h1 := hPi p hp; have h2 := hPi q hq
    exact (ms hF h1.1 h2.1 hpq).2.1 (by omega) (by omega) (by omega)
  have hXs : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → p.1 = q.1 ∨ p.2 = q.2 := by
    intro p hp q hq hpq
    have h1 := hXi p hp; have h2 := hXi q hq
    exact (ms hF h1.1 h2.1 hpq).1 (by omega) (by omega) (by omega)
  have hYs : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → p.1 = q.1 ∨ p.2 = q.2 := by
    intro p hp q hq hpq
    have h1 := hYi p hp; have h2 := hYi q hq
    exact (ms hF h1.1 h2.1 hpq).1 (by omega) (by omega) (by omega)
  have hXY : ∀ p ∈ X, ∀ q ∈ Y, p.2 < q.1 ∨ q.2 < p.1 := by
    intro p hp q hq
    have h1 := hXi p hp; have h2 := hYi q hq
    have hpq : p ≠ q := by rintro rfl; omega
    exact (ms hF h1.1 h2.1 hpq).2.2.1 (by omega) (by omega) (by omega)
  have M3 : ∀ x ∈ X, ∀ p ∈ P, x.1 < p.2 ∧ x.1 ≠ p.1 := by
    intro x hx p hp
    have h1 := hXi x hx; have h2 := hPi p hp
    have hxp : x ≠ p := by rintro rfl; omega
    exact (ms hF h1.1 h2.1 hxp).2.2.2.2.1 (by omega) (by omega) (by omega)
  have M4 : ∀ y ∈ Y, ∀ p ∈ P, p.1 < y.2 ∧ y.2 ≠ p.2 := by
    intro y hy p hp
    have h1 := hYi y hy; have h2 := hPi p hp
    have hyp : y ≠ p := by rintro rfl; omega
    exact (ms hF h1.1 h2.1 hyp).2.2.2.2.2 (by omega) (by omega) (by omega)
  have hPA : Al α a P := fun p hp => by have := hPi p hp; omega
  have hPA' : Al α (a - (a + α + 1) % 2) P := fun p hp => by have := hPi p hp; omega
  have hm0i := hPi m0 hm0P
  rcases Y.eq_empty_or_nonempty with hYe | hYn
  · -- Case 1: `𝒴 = ∅`
    rw [hYe, card_empty] at hcard
    rcases X.eq_empty_or_nonempty with hXe | hXn
    · rw [hXe, card_empty] at hcard
      have := laminar α hα (a + 1) 0 a P (by omega) (fun p hp => by have := hPi p hp; omega) hPM
      have := ar_lam hα ha (α := α)
      omega
    obtain ⟨x, hx, hxmin⟩ := X.exists_min_image (fun p => p.1) hXn
    have hx' := hXi x hx
    have h1 := star_card α x.1 a X
      (fun p hp => by have := hXi p hp; have := hxmin p hp; omega) hx'.2.1 hXs
    have h2 := cut_total hα a x.1 P hPA hPM hx'.2.1 (fun p hp => M3 x hx p hp)
    have := ar_cut hα ha hx'.2.1 (by omega)
    omega
  rcases X.eq_empty_or_nonempty with hXe | hXn
  · -- Case 2: `𝒳 = ∅ ≠ 𝒴`
    rw [hXe, card_empty] at hcard
    obtain ⟨y, hy, hymax⟩ := Y.exists_max_image (fun p => p.2) hYn
    have hy' := hYi y hy
    have h1 := star_card (1 - α) (1 - α) y.2 Y
      (fun p hp => by have := hYi p hp; have := hymax p hp; omega) (by omega) hYs
    have h2 := cutR_total hα (a - (a + α + 1) % 2) y.2 (by omega) P hPA' hPM (by omega)
      (by omega) (fun p hp => ⟨(M4 y hy p hp).1, (M4 y hy p hp).2.symm⟩)
    have := ar_cutR hα ha (by omega) (by omega) (τ := y.2) (α := α)
    omega
  obtain ⟨y0, hy0⟩ := hYn
  obtain ⟨x0, hx0⟩ := hXn
  rcases separate X Y (fun p hp => (hXi p hp).2.2.2.1) (fun p hp => (hYi p hp).2.2.2.1) hXs hYs
    hXY ⟨x0, hx0⟩ ⟨y0, hy0⟩ with hl | hr
  · -- Case 4: `𝒳` lies to the left of `𝒴`
    rw [hcard]
    exact case4 hα ha P X Y hPA' hPM (fun p hp => (hXi p hp).2) (fun p hp => (hYi p hp).2)
      hXs hYs hl M3 (fun y hy p hp => ⟨(M4 y hy p hp).1, (M4 y hy p hp).2.symm⟩) m0 hm0P
      ⟨x0, hx0⟩ ⟨y0, hy0⟩
  · -- Case 3: `𝒴` lies to the left of `𝒳`
    rw [hcard]
    exact case3 hα ha P X Y (fun p hp => (hPi p hp).2) hPM (fun p hp => (hXi p hp).2)
      (fun p hp => (hYi p hp).2) hXs hYs hr M3 M4 m0 hm0P ⟨x0, hx0⟩ ⟨y0, hy0⟩

/-! ## The extremal family -/

/-- the extremal mismatched family, indexed by `i < fstar a` -/
def sfam (a i : ℕ) : ℕ × ℕ :=
  if i < (a - 1) / 2 then (2 * i + (a + 1) % 2, 2 * i + 1 + (a + 1) % 2)
  else if i < (a - 1) / 2 + (a - 1) / 2 / 2 then
    (4 * (i - (a - 1) / 2) + (a + 1) % 2, 4 * (i - (a - 1) / 2) + 3 + (a + 1) % 2)
  else if i ≤ 2 * ((a - 1) / 2) + (a - 1) / 2 / 2 then
    (2 * (i - (a - 1) / 2 - (a - 1) / 2 / 2) + 1 + (a + 1) % 2, a)
  else (0, a)

theorem sfam_count (a : ℕ) (ha : 2 ≤ a) :
    2 * ((a - 1) / 2) + (a - 1) / 2 / 2 + 1 + (a + 1) % 2 = fstar a := by
  unfold fstar; split_ifs <;> omega

theorem sfam_injOn (a : ℕ) (ha : 2 ≤ a) : Set.InjOn (sfam a) (range (fstar a) : Set ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  rw [← sfam_count a ha] at hi hj
  obtain ⟨m, hm⟩ : ∃ m, m = (a - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (a + 1) % 2 := ⟨_, rfl⟩
  unfold sfam at h
  rw [← hm, ← hs] at h
  rw [← hm, ← hs] at hi hj
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega


theorem sfam_bounds (a i : ℕ) (ha : 2 ≤ a) :
    (sfam a i).1 ≤ (sfam a i).2 ∧ (sfam a i).2 ≤ a := by
  unfold sfam
  split_ifs <;> simp only <;> omega

theorem sfam_pair (a i j : ℕ) (ha : 2 ≤ a) (hi : i < fstar a) (hj : j < fstar a)
    (hne : sfam a i ≠ sfam a j) : common a (sfam a i) (sfam a j) % 2 = (a + 1) % 2 := by
  rw [← sfam_count a ha] at hi hj
  rw [ne_iff'] at hne
  obtain ⟨m, hm⟩ : ∃ m, m = (a - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (a + 1) % 2 := ⟨_, rfl⟩
  have hms : 2 * m + 1 + s = a := by omega
  have hs2 : s < 2 := by omega
  unfold sfam at hne ⊢
  rw [← hm, ← hs] at hne ⊢
  rw [← hm, ← hs] at hi hj
  clear hm hs
  unfold common
  split_ifs at hne ⊢ <;> simp only at hne ⊢ <;> omega

/-- **Lower bound for mismatched families**: a mismatched family with `fstar a` members -/
theorem mismatched_lower (a : ℕ) (ha : 2 ≤ a) :
    IsFam a 1 ((range (fstar a)).image (sfam a)) ∧
      ((range (fstar a)).image (sfam a)).card = fstar a := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    simp only [mem_image, mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact sfam_bounds a i ha
  · intro p hp q hq hne
    simp only [mem_image, mem_range] at hp hq
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, rfl⟩ := hq
    exact sfam_pair a i j ha hi hj hne
  · rw [card_image_of_injOn (sfam_injOn a ha), card_range]

/-- **Theorem.** For `a ≥ 2` the largest mismatched family of paths from `(0,0)` to `(a,2)` has
`⌊(5a-1)/4⌋` members for odd `a` and `⌊(5a-2)/4⌋` members for even `a`. -/
theorem mismatched_exact (a : ℕ) (ha : 2 ≤ a) :
    (∃ F, IsFam a 1 F ∧ F.card = fstar a) ∧ ∀ F, IsFam a 1 F → F.card ≤ fstar a :=
  ⟨⟨_, mismatched_lower a ha⟩, fun F hF => mismatched_upper a ha F hF⟩

end LatticePaths.TwoRows
