# eConjecturePrimitiveTrinomial: Lean 4 and Julia programs for "Parity, Paths and Permutations"

Deep Bhattacharjee (ORCID 0000-0003-0466-750X)

This repository holds the machine checks for the paper *Parity, Paths and Permutations*. The
paper is an extended and elaborated version of the Hexagon deposit hexagon:2610.00474v1
(https://hexagonmath.org/2610.00474v1).

## Lean 4 (`LatticePaths/`)

Lean 4.33.1 with Mathlib v4.33.1. Build with `lake build`; check axioms with
`lake env lean Axioms.lean` (output in `axioms.txt`). There is no `sorry`. Every theorem in the
`LatticePaths` namespace (2026 theorems, including auxiliary ones) depends at most on the standard
axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `native_decide`.

### Formalised in general (all lengths)

`LatticePaths/General/Shankar.lean`:

| Lean name | statement | paper |
|---|---|---|
| `ce_cons` | the append rule for common edges | Lemma 2.1(b) |
| `ce_self`, `ce_comm` | `ce m x x = m`; symmetry | Lemma 2.1(a) |
| `split_lemma` | a set A^a can meet a set A'^b with a != b only if neither class is split | Lemma 2.4 |
| `admissible_G` | the systems G_0, G_1 of length m are admissible | Proposition 2.5(i) |
| `norm_le_G` | the norm of a system is at most the sum of the norms of G_0 and G_1 | Proposition 2.5(ii) |
| `shankar_inequality` | every admissible system of length m has sum of squared class sizes at most 2^m | Theorem 2.6 (Shankar) |
| `even_family_card_sq_le` | a one-weight family with pairwise common-edge counts of the parity of m has at most 2^(m/2) members | Example 2.4 + Theorem 2.6 |
| `even_family_square` | an even family of paths from (0,0) to (n,n) has at most 2^n members | Theorem 2.7(i) (Shankar) |

Convention: a word of length m is a map `Fin m → Bool`, `true` = north step, and the index `0`
is the *last* step. With this convention the common-edge count is defined by recursion on the
last step, which is exactly the append rule.

`LatticePaths/General/Caged.lean` (caged subsequences, all lengths):

| Lean name | statement | paper |
|---|---|---|
| `five_term` | the five-term inequality for a permutation of {1, ..., n} | Lemma (five-term inequality) |
| `caged_lower` | every permutation of {1, ..., n}, n >= 2, has c >= floor(n/5) + 2 | Balachandran–Ramdas–Shankar, Theorem 1.1 |
| `piKm_isFullCycle` | for K >= 2 the permutation pi_{K,m} of {1, ..., 4K+m} is one cycle of length 4K+m | Theorem (cycles of full length) |
| `cnt_piKm_le` | for K >= 2 and m <= K-2, pi_{K,m} has c <= K + 1 | Theorem (cycles of full length) |
| `cyc_exact` | for n >= 5 with n mod 5 != 4: some n-cycle has c = floor(n/5) + 2, and no permutation has smaller c | Theorem (cycles of full length) |

Here `cnt f i j` is the number of positions k in [i, j] with f(k) between f(i) and f(j), and
`IsFullCycle f n` says that f is a bijection of {1, ..., n} whose orbit of 1 is all of {1, ..., n}.

`LatticePaths/General/TwoRows.lean`, `TwoRowsStar.lean`, `TwoRowsStarMain.lean` (paths from (0,0)
to (a,2), every a >= 2):

| Lean name | statement | paper |
|---|---|---|
| `matching_upper` | a matching family has at most floor(a/2) + 3 members | Theorem (exact values for two rows), M(a,2) |
| `matching_lower` | the family of double steps on even lines with (0,1) and (e-1,e) is matching and has floor(a/2) + 3 members | Theorem (lower bounds for two rows) |
| `matching_exact` | M(a,2) = floor(a/2) + 3 | Theorem (exact values for two rows) |
| `laminar` | a laminar family of aligned intervals in [u,v] has at most floor(3L/4) members | Lemma (laminar families) |
| `cut`, `cutR`, `twocut` | the cut lemma, its reflection and the two-cut lemma | Lemmas (cut, two cuts) |
| `mismatched_upper` | a mismatched family has at most floor((5a-1)/4) (a odd) or floor((5a-2)/4) (a even) members | Theorem (mismatched families, two rows) |
| `mismatched_lower` | the families of the lower-bound construction are mismatched and attain this number | Theorem (lower bounds for two rows) |
| `mismatched_exact` | M*(a,2) = floor((5a-1)/4) for odd a and floor((5a-2)/4) for even a | Theorem (mismatched families, two rows) |

A path is the pair (l, r) of columns of its two north steps, read as the interval [l, r], and
`common a p q` is the number of common edges of two such paths.

### Formalised only for small cases (finite checks by `decide +kernel`)

`LatticePaths/Finite/PathChecks.lean` and `LatticePaths/Finite/EnumChecks.lean` are the 29 finite
checks of the earlier archive, ported to Lean 4.33. The only change is that the sums over
permutations are formed along the insertion tree, to keep the kernel evaluation shallow.

They cover:
- the rigidity lemma for k <= 6 and the canonical pairs for k <= 7;
- the skeleton identity for m <= 6 and the number C(m, floor(m/2)) of skeletons for m <= 12;
- the Catalan classification for n <= 3;
- the three-row and window families, and the odd families for n = 7, 8;
- block families in dimensions 3 to 5;
- the Eulerian, Mantaci and Desarmenien-Foata identities for n <= 7, plus P_5;
- a caged example and the deformed Dumont counts;
- the first-letter recurrence and the lower-zone formula for deformed Dumont sets, for n <= 4
  (`LatticePaths/Finite/DumontFirstLetter.lean`);
- Q_0..Q_24 and the two Hankel determinants;
- the 2-Steiner matrix for n <= 10.

**Not formalised.** The following are proved in the paper but are not formalised in general:
- the closed form and the first-letter recurrences for deformed Dumont sets (checked for n <= 4 only);
- that skeleton systems are extremal, and the Catalan classification;
- the general count of skeletons (ballot numbers);
- the binary rank of grid graphs;
- all analytic results (Section 8 onwards).

## Exact computations

- `python/`: Python and C programs that recompute every numerical statement of the paper in
  exact arithmetic (see `python/README.md`).
- `julia/`: the Julia programs of the earlier archive (`julia run_all.jl`).

## License

MIT (see `LICENSE`).
