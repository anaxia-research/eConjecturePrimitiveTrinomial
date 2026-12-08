# eConjecturePrimitiveTrinomial: Lean 4 and Julia programs for "Parity, Paths and Permutations"

Deep Bhattacharjee (ORCID 0000-0003-0466-750X)

This repository holds the machine checks for the paper *Parity, Paths and Permutations*. The
paper is an extended and elaborated version of the Hexagon deposit hexagon:2610.00474v1
(https://hexagonmath.org/2610.00474v1).

## Lean 4 (`LatticePaths/`)

Lean 4.33.1 with Mathlib v4.33.1. Build with `lake build`; check axioms with
`lake env lean Axioms.lean` (output in `axioms.txt`). There is no `sorry`. Every theorem in the
`LatticePaths` namespace (2080 theorems, including auxiliary ones) depends at most on the standard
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

`LatticePaths/General/FreeEnd.lean` (free endpoints and pairs of odd families, all lengths):

| Lean name | statement | paper |
|---|---|---|
| `free_step` | a labelled family of length m+2 splits into two labelled families of length m whose sizes add up to its size | proof of Theorem rect-free |
| `cfam_bound` | a labelled family of length m has at most 2^(m/2) times as many members as the largest one of length m mod 2 | Theorem rect-free (labelled form) |
| `free_family_card_le` | words of length m with pairwise common-edge counts of the parity of m (free endpoints): at most 2^(m/2) | Theorem rect-free |
| `odd_family_card_le` | an odd family of words of length 2n+1 has at most 2^n members; hence M_od(n+1,n) <= 2^n | Corollary rect-free(i) |
| `two_label_card_le` | two even families of length 2i with odd cross-intersections: at most 2^i members in all | proof of Proposition reg-kappa |
| `kappa_le` | two odd families of one weight and length 2i+1 with even cross-intersections: at most 2^i members in all | Proposition reg-kappa |

A labelled family is a set of pairs (u, lambda) with `ce m u u' + c lambda lambda' = m` modulo 2 for
distinct members; parities are stated with `% 2` on natural numbers.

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
- all analytic results (Section 8 onwards), among them the following result of version 4:

| author | result | Lean |
|---|---|---|
| Deep Bhattacharjee | the type D conjecture of Dey and Sivasubramanian: D_n^+ and D_n^- have only real zeros for every n >= 3 (Theorem eul-typeD, with the dominance Lemma eul-domD for n >= 100) | new mathematics, not formalized in Lean; proved in the paper (finite range 5 <= n <= 140 checked by `python/typeD/typed_dominance.py`) |
| Deep Bhattacharjee | the restricted Erdos-Ginzburg-Ziv constant at k = n/2 for n = 0 mod 4: s^(k)(Z_n) = n + k - 1 (Theorem zs-quarter, with Lemmas zs-triples and zs-kneserthree) | new mathematics, not formalized in Lean; proved in the paper (checks of Lemma zs-triples for n <= 200 and of the configurations of Step 2 for n <= 22 in `python/zerosum/half_modulus.py`) |

## Exact computations

- `python/`: Python and C programs that recompute every numerical statement of the paper in
  exact arithmetic (see `python/README.md`). Added for version 2 of the paper:
  - `v11_free_kappa.py`: maximum sets of words with free endpoints and their numbers; pairs of
    odd families of paths to (a, a-1) (the quantity kappa of Proposition reg-kappa) and the
    prefix-label identity used in its proof; the three-family example with 9 members;
  - `v12_oddcat.py`: the odd families of 2^n paths to (n+1, n) for n <= 6 and the deletion
    property of Proposition rect-delete;
  - `v13_peck4.py`: the perfect matching of Proposition eul-peck4 in Shankar's posets Q_{4,l};
  - `v14_box2222.py`: the value M_even(2,2,2,2) = 96 of Proposition hi-2222 (largest odd family
    of 24 paths in the box (1,2,2,2) by an exact clique search, and the block family of 96 paths);
  - `canon4/`: the polynomials Q_k(x) for k <= 120 (degree, log-concavity, nonreal zeros) and
    the classification of forbidden sets of four letters (146 classes, 95 sequences, 22 classes
    with forced blocks, 11194 sequences for canon permutations);
  - `peck/`: normalized matching in Shankar's posets Q_{n,l} by exact maximum flow.
  Added for version 3:
  - `v15_peck5.py`: the seven product routes behind the symmetric chain decomposition of
    Q_{5,l} for every l (Theorem eul-peck5), checked exactly, and explicit decompositions for
    l <= 2;
  - `perm7/`: an integer certificate, checked in exact arithmetic, that every odd family of
    permutations of seven letters has at most 48 members, which gives the values 48 and 384 for
    seven and eight letters (Proposition hi-perm8), and the program that produced it.
  - `v16_steiner_peak.py`: the 2-Steiner distance matrix of a path; exact characteristic polynomials
    for n <= 150 and the location of the largest coefficient (Theorems steiner-peak and steiner-asym);
  - `zerosum/`: the restricted Erdos-Ginzburg-Ziv constants s^(k)(Z_n) for n <= 16 by exhaustive
    search, with an independent check for n <= 9, and the zero-free sequences on two cosets of a
    subgroup (Proposition zs-small and Theorem zs-composite), which show that the conjecture
    s^(k)(Z_n) = n + k of Balachandran and Mazumdar fails in both directions;
  - `typeD/`: the descent polynomials of type D over even and odd elements, by direct enumeration for
    n <= 11 and with an exact certificate of real zeros for 3 <= n <= 100 (`typed_cert.py`).
  Added for version 6:
  - `zerosum/half_modulus.py`: checks for Theorem zs-quarter (Lemma zs-triples for 8 <= n <= 200, and the
    configurations 0^k d^k R of Step 2 for n = 2k <= 22, where the parity of k decides); log in
    `half_modulus.log`.
  Added for version 4:
  - `typeD/typed_dominance.py`: the finite range of Theorem eul-typeD. For 5 <= n <= 140 it checks
    in exact arithmetic the inequality (-1)^k D_n(t'_k) > (1 - t'_k)^n at rational points t'_k next
    to the test points of Lemma eul-domD, their ordering, and the resulting sign changes (n for
    D_n^+, n-2 for D_n^-/t); output in `typed_dominance.log` and `typed_dominance.json`.
- `julia/`: the Julia programs of the earlier archive (`julia run_all.jl`), and `julia/peck/`,
  the Julia version of the normalized matching check (`julia run_all.jl 5:11 6:5 7:3 9:2`).

## License

MIT (see `LICENSE`).
