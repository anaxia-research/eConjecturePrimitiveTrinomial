# Driver for the normalized matching checks of Shankar's posets Q_{n,l} (Proposition eul-peck).
# Usage:  julia run_all.jl selftest          (self-tests only)
#         julia run_all.jl 5:11 6:5 7:3 9:2  (the cases n:l given; every l' <= l is tested)
# The self-tests are written to selftest.txt in this folder; results go to standard output.
include(joinpath(@__DIR__, "qpeck.jl"))
dir = @__DIR__

function selftests()
    io = open(joinpath(dir, "selftest.txt"), "w")
    allok = true
    # 1. rank sizes against the recurrence, and normalized matching for small cases
    for n in 3:6, l in 1:3
        F = build_fibres(n)
        row = A_row(n, l)
        sizes = [sum(rank_orbits(F, n, l, k)[2]) for k in 0:n-1]
        okr = sizes == row
        oknm = all(test_pair(F, n, l, k; verbose = false)[1] for k in 0:n-2)
        println(io, "n=$n l=$l rank sizes $(sizes) recurrence $(okr ? "ok" : "MISMATCH") NM $(oknm)")
        allok &= okr && oknm
    end
    # 2. a non-normalized bipartite graph must be detected
    okf = selftest_fail()
    println(io, "known failing instance detected: $okf")
    allok &= okf
    println(io, allok ? "SELFTEST PASS" : "SELFTEST FAIL")
    close(io)
    println(allok ? "SELFTEST PASS" : "SELFTEST FAIL"); flush(stdout)
    allok
end

ok = selftests()
ok || exit(1)
(length(ARGS) == 0 || ARGS[1] == "selftest") && exit(0)

for arg in ARGS
    n, lmax = parse.(Int, split(arg, ":"))
    F = build_fibres(n)
    for l in 1:lmax
        allok = true
        for k in 0:n-2
            okk, NX, NY, oX, oY, nE, dt = test_pair(F, n, l, k; verbose = false)
            allok &= okk
        end
        println("n=$n l=$l rank sizes $(A_row(n, l)): normalized matching at all consecutive ranks: $allok")
        flush(stdout)
    end
end
