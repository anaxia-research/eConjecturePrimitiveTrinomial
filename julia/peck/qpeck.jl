# Normalized matching test for Shankar's posets Q_{n,l} (arXiv:2609.15651, Def. 1.4).
# Base Julia only.  Exact arithmetic (Int128 capacities, overflow checked with BigInt).
#
# Elements of Q_{n,l}: l-tuples of subexceedant maps with a common set B of block
# minima; f < g iff ker f_a properly coarsens ker g_a for all a.  Maps with the same
# kernels are twins, so we work with l-tuples of set partitions with minima set B,
# weighted by L(B)^l (L(B) = number of labellings), and we quotient by the symmetric
# group S_l permuting coordinates (exact for this flow problem).  For ranks k,k+1 the
# normalized matching property holds iff the max flow in
#   s -> x (cap w(x) N_{k+1}/g),  x -> y (cover, cap INF),  y -> t (cap w(y) N_k/g)
# saturates all source and sink edges (g = gcd(N_k, N_{k+1})).

const I128 = Int128

# ---------------------------------------------------------------- fibres
struct Fibre
    B::Vector{Int}
    mask::Int
    parts::Vector{Vector{Int8}}          # phi[i] = minimum of the block of i
    index::Dict{Vector{Int8},Int32}
    L::Int
end

function minima_sets(n)
    out = Vector{Vector{Int}}()
    for mask in 0:(1 << (n - 1)) - 1
        B = [1]
        for i in 2:n
            (mask >> (i - 2)) & 1 == 1 && push!(B, i)
        end
        push!(out, B)
    end
    out
end
bmask(B) = sum((1 << (i - 2)) for i in B if i > 1; init = 0)

function labellings(B, n)
    out = 1; d = 0
    for i in 1:n
        if i in B
            out *= 1 + d
        else
            d += 1
        end
    end
    out
end

function partitions_with_minima(B, n)
    choices = [i in B ? [i] : [m for m in B if m < i] for i in 1:n]
    res = Vector{Vector{Int8}}()
    cur = zeros(Int8, n)
    function rec(i)
        if i > n
            push!(res, copy(cur)); return
        end
        for c in choices[i]
            cur[i] = Int8(c); rec(i + 1)
        end
    end
    rec(1)
    res
end

function build_fibres(n)
    F = Dict{Int,Fibre}()
    for B in minima_sets(n)
        P = partitions_with_minima(B, n)
        idx = Dict{Vector{Int8},Int32}(p => Int32(i) for (i, p) in enumerate(P))
        F[bmask(B)] = Fibre(B, bmask(B), P, idx, labellings(B, n))
    end
    F
end

# ---------------------------------------------------------------- counting
function A_row(n, l)
    T = zeros(BigInt, n + 1, n + 1)        # T[m+1, k+1] = A_l(m, k)
    T[2, 1] = 1
    for m in 2:n, k in 0:m-1
        T[m+1, k+1] = BigInt(k + 1)^l * T[m, k+1] + (k > 0 ? BigInt(m - k)^l * T[m, k] : big(0))
    end
    [T[n+1, k+1] for k in 0:n-1]
end

function multinom(counts)
    s = sum(counts); r = factorial(big(s))
    for c in counts
        r = div(r, factorial(big(c)))
    end
    r
end

# multisets of size l from 1:P as nondecreasing vectors
function foreach_multiset(f, P, l)
    v = ones(Int, l)
    while true
        f(v)
        i = l
        while i >= 1 && v[i] == P
            i -= 1
        end
        i == 0 && return
        v[i] += 1
        for j in i+1:l
            v[j] = v[i]
        end
    end
end

encode(v, P) = foldl((acc, x) -> acc * P + (x - 1), v; init = Int64(0))   # v sorted
function decode(code, P, l)
    v = zeros(Int, l)
    for j in l:-1:1
        v[j] = Int(code % P) + 1; code = div(code, P)
    end
    v
end

# orbits of rank k: keys (mask, code) => id, and weights (BigInt)
function rank_orbits(F, n, l, k)
    keys = Dict{Tuple{Int,Int64},Int32}(); W = BigInt[]
    for (mask, fb) in F
        length(fb.B) - 1 == k || continue
        P = length(fb.parts); Ll = big(fb.L)^l
        foreach_multiset(P, l) do v
            counts = Int[]; i = 1
            while i <= l
                j = i
                while j < l && v[j+1] == v[i]
                    j += 1
                end
                push!(counts, j - i + 1); i = j + 1
            end
            push!(W, multinom(counts) * Ll)
            keys[(mask, encode(v, P))] = Int32(length(W))
        end
    end
    keys, W
end

# ---------------------------------------------------------------- lower covers
# merged[(mask', b)] : u x P' matrix of indices in the fibre of B' minus b
function merge_table(F, fbp::Fibre, j)
    b = fbp.B[j]; earlier = fbp.B[1:j-1]
    Bx = [x for x in fbp.B if x != b]; fbx = F[bmask(Bx)]
    M = zeros(Int32, length(earlier), length(fbp.parts))
    for (yi, phi) in enumerate(fbp.parts), (mi, m) in enumerate(earlier)
        psi = [v == b ? Int8(m) : v for v in phi]
        M[mi, yi] = fbx.index[psi]
    end
    M, fbx
end

# all x-multisets (codes) below the y-multiset v through step j
function lower_codes(v::Vector{Int}, M, Px::Int, l::Int)
    u = size(M, 1)
    # distinct partitions of y with multiplicities
    groups = Tuple{Int,Int}[]; i = 1
    while i <= l
        j = i
        while j < l && v[j+1] == v[i]
            j += 1
        end
        push!(groups, (v[i], j - i + 1)); i = j + 1
    end
    # for each group: list of possible index-multisets (as vectors)
    opts = Vector{Vector{Vector{Int}}}()
    for (yi, c) in groups
        o = Vector{Vector{Int}}()
        foreach_multiset(u, c) do ms
            push!(o, [Int(M[m, yi]) for m in ms])
        end
        push!(opts, o)
    end
    codes = Set{Int64}()
    choice = ones(Int, length(groups))
    buf = Int[]
    while true
        empty!(buf)
        for g in 1:length(groups)
            append!(buf, opts[g][choice[g]])
        end
        sort!(buf)
        push!(codes, encode(buf, Px))
        g = length(groups)
        while g >= 1 && choice[g] == length(opts[g])
            choice[g] = 1; g -= 1
        end
        g == 0 && break
        choice[g] += 1
    end
    codes
end

# ---------------------------------------------------------------- max flow (Dinic, iterative)
function maxflow(nX, nY, capX::Vector{I128}, capY::Vector{I128}, ex::Vector{Int32}, ey::Vector{Int32})
    N = nX + nY + 2; s = 1; t = N
    E = nX + nY + length(ex)
    deg = zeros(Int, N)
    deg[s] += nX; deg[t] += nY
    for x in 1:nX; deg[1+x] += 1; end
    for y in 1:nY; deg[1+nX+y] += 1; end
    for e in 1:length(ex)
        deg[1+ex[e]] += 1; deg[1+nX+ey[e]] += 1
    end
    start = zeros(Int, N + 1); start[1] = 1
    for v in 1:N; start[v+1] = start[v] + deg[v]; end
    fill_ = copy(start[1:N])
    to = zeros(Int32, 2E); rev = zeros(Int32, 2E); cap = zeros(I128, 2E)
    INF = sum(capX) + sum(capY) + 1
    function add!(a, b, c)
        i = fill_[a]; fill_[a] += 1; j = fill_[b]; fill_[b] += 1
        to[i] = b; cap[i] = c; rev[i] = j
        to[j] = a; cap[j] = 0; rev[j] = i
    end
    for x in 1:nX; add!(s, 1 + x, capX[x]); end
    for y in 1:nY; add!(1 + nX + y, t, capY[y]); end
    for e in 1:length(ex); add!(1 + ex[e], 1 + nX + ey[e], INF); end
    level = zeros(Int32, N); it = zeros(Int, N); queue = zeros(Int32, N)
    stack = Int[]
    flow = I128(0)
    while true
        fill!(level, -1); level[s] = 0; qh = 1; qt = 1; queue[1] = s
        while qh <= qt
            v = queue[qh]; qh += 1
            for e in start[v]:start[v+1]-1
                w = to[e]
                if cap[e] > 0 && level[w] < 0
                    level[w] = level[v] + 1; qt += 1; queue[qt] = w
                end
            end
        end
        level[t] < 0 && break
        for v in 1:N; it[v] = start[v]; end
        while true
            empty!(stack); v = s; pushed = I128(0)
            while true
                if v == t
                    bott = INF
                    for e in stack; bott = min(bott, cap[e]); end
                    for e in stack; cap[e] -= bott; cap[rev[e]] += bott; end
                    pushed = bott; break
                end
                adv = false
                while it[v] < start[v+1]
                    e = it[v]; w = to[e]
                    if cap[e] > 0 && level[w] == level[v] + 1
                        push!(stack, e); v = w; adv = true; break
                    end
                    it[v] += 1
                end
                if !adv
                    v == s && break
                    level[v] = -1
                    e = pop!(stack); v = to[rev[e]]; it[v] += 1
                end
            end
            pushed == 0 && break
            flow += pushed
        end
    end
    flow
end

# ---------------------------------------------------------------- one rank pair
function test_pair(F, n, l, k; verbose = true)
    t0 = time()
    kX, WX = rank_orbits(F, n, l, k)
    kY, WY = rank_orbits(F, n, l, k + 1)
    NX = sum(WX); NY = sum(WY)
    ex = Int32[]; ey = Int32[]
    for (mask, fbp) in F
        length(fbp.B) - 1 == k + 1 || continue
        Pp = length(fbp.parts)
        tabs = [merge_table(F, fbp, j) for j in 2:length(fbp.B)]
        foreach_multiset(Pp, l) do v
            yid = kY[(mask, encode(v, Pp))]
            for (M, fbx) in tabs
                for c in lower_codes(v, M, length(fbx.parts), l)
                    push!(ex, kX[(fbx.mask, c)]); push!(ey, yid)
                end
            end
        end
    end
    g = gcd(NX, NY)
    cX = [w * div(NY, g) for w in WX]; cY = [w * div(NX, g) for w in WY]
    tot = sum(cX)
    @assert tot == sum(cY)
    if 4 * (tot + 1) > big(typemax(I128))
        error("capacities exceed Int128 for n=$n l=$l k=$k")
    end
    f = maxflow(length(WX), length(WY), I128.(cX), I128.(cY), ex, ey)
    ok = (big(f) == tot)
    dt = time() - t0
    verbose && println("n=$n l=$l ranks $k->$(k+1): orbits $(length(WX))->$(length(WY)), edges $(length(ex)): ",
                       ok ? "NM holds" : "NM FAILS (flow $f of $tot)", "  [$(round(dt, digits=1)) s]")
    flush(stdout)
    return ok, NX, NY, length(WX), length(WY), length(ex), dt
end

# a deliberately non-normalized instance (fibre graph at n=6, B={1,2}, b=3)
function selftest_fail()
    n = 6; F = build_fibres(n)
    fbp = F[bmask([1, 2, 3])]; M, fbx = merge_table(F, fbp, 3)
    nX = length(fbx.parts); nY = length(fbp.parts)
    ex = Int32[]; ey = Int32[]
    for yi in 1:nY, mi in 1:size(M, 1)
        push!(ex, M[mi, yi]); push!(ey, yi)
    end
    f = maxflow(nX, nY, fill(I128(nY), nX), fill(I128(nX), nY), ex, ey)
    return f < nX * nY
end
