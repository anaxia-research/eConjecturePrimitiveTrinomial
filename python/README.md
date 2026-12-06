# Exact checks in Python and C

These scripts recompute every numerical statement of the paper with exact arithmetic
(Python integers and rationals, sympy, python-flint). The two C programs are an exact maximum-clique
solver and a backtracking enumerator. Requirements: Python 3.11+, sympy, mpmath, python-flint,
networkx (not essential), gcc.

    gcc -O3 -o c/mc c/mc.c && gcc -O3 -o c/caged c/caged.c
    python3 v1_eulerian.py 60      # signed Eulerian identities (n <= 8 by brute force); real zeros, n <= 60
    python3 v1b_dominance.py 64    # numerical illustration of the dominance lemma, 50 <= n <= 64
    python3 v2_steiner.py          # 2-Steiner matrix: a_{2n-5}, peak index, n <= 60
    python3 v3_canon.py            # canon: B_k closed form, Jacobi expansion (k <= 40), real zeros (k <= 60)
    python3 v3b_canonQ.py          # Q_0..Q_24, multisum, Hankel determinants, k Q_k / 8^k
    python3 v5_dumont.py           # deformed Dumont counts, n <= 8; Proposition on first letters
    python3 v6a_paths.py           # grid rank (a,b <= 24), tau rule, skeleton counts, depth formula
    python3 v6b_cliques.py rect 400; python3 v6b_cliques.py oddsq 6 1500; python3 v6b_cliques.py freeend 9 1200
    python3 v6b_cliques.py catalan 5; python3 v6b_cliques.py oddcat 4
    python3 v6b_cliques.py tworows 22; python3 v6b_cliques.py rows 3 3 13 1500; python3 v6b_cliques.py rows 4 5 10 2000
    python3 v6c_higher.py          # the table of 26 boxes in dimensions 2 to 5
    python3 v7_sigma.py            # Theorem on sigma(M): construction for n <= 8, lower bound for M_0, n <= 6
    python3 v9_misc.py             # constructions, the 23-path family, window families, meander table
    python3 v10_misc2.py           # B_k moments (numerical), caged cycles and construction, block families
    c/caged n T                    # permutations of [n] with c(pi) <= T: counts, orbits, n-cycles

## Checks added for version 2 of the paper

    gcc -O3 -o c/mcount c/mcount.c       # clique program used by v11 and v12 (also built on demand)
    python3 v11_free_kappa.py free 9      # maximum sets of words of odd length m <= 9 with B = 1 on all pairs:
                                          # size 2^((m-1)/2) (Theorem rect-free) and 10, 126, 4942, 689542 of them
    python3 v11_free_kappa.py kappa 5     # kappa(a) = 2^(a-1) for a <= 5; the prefix-label identity of the proof of
                                          # Proposition reg-kappa on all extremal pairs, a <= 4; three odd families
                                          # of paths to (4,3) with B = 0 between them and 9 members in all
    python3 v12_oddcat.py 5               # odd families of 2^n paths to (n+1,n), n <= 5: C_{n+1} of them, all R_M,
                                          # each with an index where all members change, every deletion F_(j) of
                                          # size 2^(n-1) (Proposition rect-delete, Corollary cor:rect-delete);
                                          # python3 v12_oddcat.py 6 6 does n = 6 (about 5 minutes)
    python3 v13_peck4.py 3                # Q_{4,l}, l <= 3: the perfect matching of Proposition eul-peck4 between
                                          # ranks 1 and 2 is valid, and a maximum matching is perfect

    python3 v14_box2222.py                # Proposition hi-2222: largest odd family in the box (1,2,2,2) has 24 paths
                                          # (exact clique search on 630 paths), so M_even(2,2,2,2) <= 96; the block
                                          # family with pairs {0,1},{2,3} has 96 pairwise even paths

## Checks added for version 3 of the paper

    python3 v15_peck5.py 2                # Theorem eul-peck5: the seven one-coordinate routes of Table 7 (exact),
                                          # the coefficient identities and middle bounds (exact, l <= 200; all l in
                                          # the paper), and for l <= 2 an explicit symmetric chain decomposition of
                                          # Q_{5,l} by maximum flow (needs networkx)
    python3 perm7/check_certificate.py    # Proposition hi-perm8: exact integer check of the positive definite
                                          # function on S_7 stored in perm7/perm7_certificate.npz; every odd family
                                          # of permutations of [7] has at most 48 members (needs numpy)
    python3 perm7/make_certificate.py 7   # how the certificate was produced: semidefinite program over the
                                          # irreducible representations of S_7, then rounding (needs cvxpy)
    python3 v16_steiner_peak.py 150       # Theorems steiner-peak and steiner-asym: inverse of the 2-Steiner matrix
                                          # of the path, exact characteristic polynomials, the largest coefficient
                                          # strictly between 2(1-1/sqrt5)n-5 and 2(1-1/sqrt5)n, and |a_n| > |a_{n-1}|
                                          # for n >= 16 (needs python-flint)

`zerosum/` (run inside the folder; Section "Zero sums in restricted sequences"):

    gcc -O2 -o restricted_exact restricted_exact.c && ./restricted_exact 4 16
                                          # Proposition zs-small: s^(k)(Z_n) - (n+k) for 4 <= n <= 16 by exhaustive
                                          # search (output in restricted_exact_4_16.txt); ./restricted_exact 15 3 18
                                          # prints a zero-free sequence of length 18 with multiplicities <= 3
    python3 check_small.py 9              # independent pure-Python check for n <= 9, and the lower bound 2f_k(n-1)+1
    python3 composite_family.py 6         # Theorem zs-composite: the sequences on H u (1+H) are n-zero-free

`typeD/` (run inside the folder; Remark eul-typeD):

    gcc -O2 -o typed_enum typed_enum.c && for n in 2 3 4 5 6 7 8 9 10 11; do ./typed_enum $n; done > typed_enum.out
                                          # D_n^+ and D_n^- by direct enumeration of the group D_n
    python3 typed_cert.py 100             # checks the formula for 2D_n^{+-} against the enumeration (n <= 11) and
                                          # certifies all zeros real for 3 <= n <= 100 (needs python-flint)

`canon4/` (run inside the folder; Section 9 of the paper):

    python3 qk_fast.py 1 120              # Q_k(x) for k <= 120 by the three phases, written to data/Qk_k.txt
    python3 qk_compute.py 6               # the same polynomials by enumeration and by a transfer over prefixes
    python3 multisum_check.py 120         # Q_k(1) against Shankar's multisum
    python3 qk_analyze.py 120             # degree floor(3k/2)-1 and leading coefficient, positivity, log-concavity
                                          # and ultra-log-concavity for 2 <= k <= 120, smallest ratio q_j^2/(q_{j-1}q_{j+1})
    python3 zeros_sturm.py 1 55           # exact numbers of nonreal zeros of Q_k by Sturm sequences, k <= 55
    python3 lat4_dp_range.py 1 18         # distribution of M(w) over Lat_4^k, k <= 18 (data4/M_k.txt; the
                                          # folder data4 holds the output); |F_4| = 92 = |F_18|
    gcc -O2 -o lat4_brute lat4_brute.c && ./lat4_brute 5   # the same distribution by complete enumeration (k <= 6)
    python3 lat4_classes.py 16            # the 146 classes of forbidden sets and their counts for k <= 16
    python3 lat4_wilf.py                  # the 95 distinct sequences and the reverse-complement orbits
    python3 first_target.py               # the 22 classes with forced blocks and their closed forms (needs data/Qk_k.txt)
    python3 canon4_exact.py               # canon permutations of {1^k,...,4^k}: 11194 distinct sequences

`peck/` (Section 8 of the paper, Proposition eul-peck):

    gcc -O2 -o nmflow nmflow.c
    python3 check_nmp.py 5 3              # normalized matching between consecutive ranks of Q_{n,l} by exact max flow
                                          # (Python + C, 128-bit integers); the Julia version is julia/peck/run_all.jl:
                                          # julia run_all.jl 5:11 6:5 7:3 9:2   (n = 9, l = 2 takes about 5 minutes)
