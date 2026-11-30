import LatticePaths.Finite.EnumChecks

/-!
# First letters of deformed Dumont permutations (kernel checks)

`dumontFirst n j r` is the number of σ in S_(2n-1) with σ(i) ≤ i for even i, σ(i) ≥ i for odd
i ≥ 2(n-j)+1, and σ(1) = r. With f = n - j, the paper proves for f ≥ 2 and r ≥ 2f - 1 the
recurrence

  |D^r_(2n-1, j+1)| = |D^r_(2n-1, j)| - f (f - 1) |D^(r-2)_(2n-3, j)|,

and for r ≤ 2f the product formula |D^r_(2n-1, j)| = ⌈r/2⌉ |D_(2n-3, j)|. Both are checked here
by enumeration for every n ≤ 4, every admissible j and every first letter r.
-/

namespace LatticePaths.Finite.Enum

/-- the number of σ in D_(2n-1, j) with σ(1) = r (values in the list are 0, ..., 2n-2) -/
def dumontFirst (n j r : Nat) : Nat :=
  ((perms (2 * n - 1)).filter (fun p => p.head? == some (r - 1) && dumontOK n j 1 p)).length

/-- the recurrence in the first letter, for all n ≤ 4, j with f = n - j ≥ 2 and 2f - 1 ≤ r ≤ 2n - 1 -/
theorem dumont_first_letter_recurrence :
    [2, 3, 4].all (fun n => (List.range n).all fun j =>
      (n - j < 2) || (List.range (2 * n)).all fun r =>
        (r < 2 * (n - j) - 1) || r == 0 ||
        ((dumontFirst n (j + 1) r : Int) ==
          (dumontFirst n j r : Int) - ((n - j) * (n - j - 1) : Nat) *
            (if r ≥ 3 then (dumontFirst (n - 1) j (r - 2) : Int) else 0))) = true := by
  decide +kernel

/-- the lower-zone formula |D^r_(2n-1, j)| = ⌈r/2⌉ |D_(2n-3, j)| for 1 ≤ j ≤ n-1, 1 ≤ r ≤ 2(n-j),
checked for n ≤ 4 -/
theorem dumont_first_letter_lower :
    [2, 3, 4].all (fun n => (List.range n).all fun j =>
      j == 0 || (List.range (2 * (n - j) + 1)).all fun r =>
        r == 0 || dumontFirst n j r == (r + 1) / 2 * dumontCount (n - 1) j) = true := by
  decide +kernel

end LatticePaths.Finite.Enum

#print axioms LatticePaths.Finite.Enum.dumont_first_letter_recurrence
#print axioms LatticePaths.Finite.Enum.dumont_first_letter_lower
