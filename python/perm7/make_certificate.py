"""Produce the integer certificate for Proposition hi-perm8 (run: python3 make_certificate.py 7).

Irreducible representations of S_d in Young's orthogonal form; the semidefinite program
  minimise sum_rho tr Y_rho  subject to  Y_rho PSD,  sum_rho <Y_rho, rho(g)> <= -1 (g in S_odd)
is solved numerically (cvxpy + Clarabel).  Each eigenvector y of Y_rho with eigenvalue l gives
the function u(x) = sqrt(l dim(rho)/d!) (rho(x) y)_1, so that sum of autocorrelations of the u's
equals sum_rho <Y_rho, rho(g)>.  The u's are scaled by K and rounded to integers; the rounded
functions are written to perm<d>_certificate.npz and checked by check_certificate.py.
Requires numpy and cvxpy.  For d = 5, 6 the optimum is 8 and 48, for d = 7 about 48.07.
"""
import itertools, numpy as np, cvxpy as cp, sys, time
d=int(sys.argv[1]) if len(sys.argv)>1 else 7
K=int(sys.argv[2]) if len(sys.argv)>2 else 10**5
def partitions(n, maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for p in range(min(n,maxp),0,-1):
        for rest in partitions(n-p,p): yield (p,)+rest
def syt(shape):
    n=sum(shape); res=[]
    def rec(T,k):
        if k==n+1: res.append(tuple(tuple(r) for r in T)); return
        for r in range(len(shape)):
            if len(T[r])<shape[r] and (r==0 or len(T[r-1])>len(T[r])):
                T[r].append(k); rec(T,k+1); T[r].pop()
    rec([[] for _ in shape],1); return res
def content_map(T):
    c={}
    for r,row in enumerate(T):
        for col,v in enumerate(row): c[v]=col-r
    return c
def swap(T,i):
    return tuple(tuple(i+1 if v==i else i if v==i+1 else v for v in row) for row in T)
def irrep_gens(shape):
    Ts=syt(shape); idx={T:k for k,T in enumerate(Ts)}; D=len(Ts)
    gens=[]
    for i in range(1,d):  # s_i swaps i,i+1 (1-based letters)
        M=np.zeros((D,D))
        for T in Ts:
            c=content_map(T); r=c[i+1]-c[i]; k=idx[T]
            M[k,k]=1.0/r
            T2=swap(T,i)
            if T2 in idx:
                M[idx[T2],k]=np.sqrt(1-1.0/r**2)
        gens.append(M)
    return gens
# group elements as tuples g with g[j]=image of j (0-based)
ident=tuple(range(d))
def compose(g,h): return tuple(g[h[j]] for j in range(d))
def B(x,y):
    c=0; sx=set(); sy=set()
    for i in range(d):
        if sx==sy and x[i]==y[i]: c+=1
        sx.add(x[i]); sy.add(y[i])
    return c
G=list(itertools.permutations(range(d)))
S=[g for g in G if g!=ident and B(ident,g)%2==d%2]
print('|G|',len(G),'|S|',len(S))
shapes=list(partitions(d))
reps={}
for sh in shapes:
    gens=irrep_gens(sh)
    rho={ident:np.eye(len(gens[0]))}
    frontier=[ident]
    while frontier:
        nf=[]
        for g in frontier:
            for i in range(d-1):
                s=list(range(d)); s[i],s[i+1]=s[i+1],s[i]; s=tuple(s)
                h=compose(s,g)
                if h not in rho:
                    rho[h]=gens[i]@rho[g]; nf.append(h)
        frontier=nf
    reps[sh]=rho
    # sanity: homomorphism check on few
print('dims',[len(reps[sh][ident]) for sh in shapes], sum(len(reps[sh][ident])**2 for sh in shapes))
g1,g2=G[17],G[1234 % len(G)]
for sh in shapes:
    assert np.allclose(reps[sh][compose(g1,g2)], reps[sh][g1]@reps[sh][g2])
# symmetric pairs
inv={g:tuple(np.argsort(g)) for g in S}
orb=[];seen=set()
for g in S:
    if g in seen: continue
    gi=tuple(int(v) for v in inv[g]); seen.add(g); seen.add(gi); orb.append((g,gi))
print('variables',len(orb))

Y={sh:cp.Variable((len(reps[sh][ident]),)*2,PSD=True) for sh in shapes}
cons=[sum(cp.trace(Y[sh].T@reps[sh][g]) for sh in shapes) <= -1 for g,gi in orb]
prob=cp.Problem(cp.Minimize(sum(cp.trace(Y[sh]) for sh in shapes)),cons)
prob.solve(solver='CLARABEL')
print('numerical bound 1 + sum tr Y =',1+prob.value)
funcs=[]
for sh in shapes:
    Ysh=(Y[sh].value+Y[sh].value.T)/2; D=len(Ysh)
    lam,V=np.linalg.eigh(Ysh)
    Rm=np.array([reps[sh][g][0,:] for g in G])
    for l,v in zip(lam,V.T):
        if l>1e-10:
            funcs.append(np.rint(np.sqrt(l*D/len(G))*(Rm@v)*K).astype(np.int64))
U=np.array(funcs)
np.savez_compressed(f'perm{d}_certificate.npz', U=U.astype(np.int32), K=np.array([K]))
print('wrote',U.shape[0],'functions to',f'perm{d}_certificate.npz')
