/* Exact max flow (Dinic) for the normalized matching test between two
   consecutive ranks.  Input (stdin):
     nX nY nE
     cap_x[0..nX-1]   (decimal, may exceed 64 bits)
     cap_y[0..nY-1]
     nE lines: i j    (edge x_i -> y_j, infinite capacity)
   Output: maxflow, total source capacity, total sink capacity, and
   "OK" if maxflow equals both totals.
   If a fourth header field "dump" is requested via argv[1], prints the
   set of X reachable from the source in the residual graph (a violating
   set when the flow is not saturating). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128;

static i128 parse(const char *s) { i128 v = 0; while (*s) { v = v * 10 + (*s - '0'); s++; } return v; }
static void pr(i128 v) { char b[64]; int p = 63; b[p] = 0; if (v == 0) { printf("0"); return; } int neg = v < 0; if (neg) v = -v; while (v) { b[--p] = '0' + (int)(v % 10); v /= 10; } if (neg) printf("-"); printf("%s", b + p); }

int N, M, *head, *nxt, *to, *lvl, *it, *q; i128 *cap; int ecnt = 0;
void add(int u, int v, i128 c) {
  to[ecnt] = v; cap[ecnt] = c; nxt[ecnt] = head[u]; head[u] = ecnt++;
  to[ecnt] = u; cap[ecnt] = 0; nxt[ecnt] = head[v]; head[v] = ecnt++;
}
int bfs(int s, int t) {
  for (int i = 0; i < N; i++) lvl[i] = -1;
  int qh = 0, qt = 0; q[qt++] = s; lvl[s] = 0;
  while (qh < qt) { int u = q[qh++]; for (int e = head[u]; e != -1; e = nxt[e]) if (cap[e] > 0 && lvl[to[e]] < 0) { lvl[to[e]] = lvl[u] + 1; q[qt++] = to[e]; } }
  return lvl[t] >= 0;
}
i128 dfs(int u, int t, i128 f) {
  if (u == t) return f;
  for (int *e = &it[u]; *e != -1; *e = nxt[*e]) {
    int v = to[*e];
    if (cap[*e] > 0 && lvl[v] == lvl[u] + 1) {
      i128 d = dfs(v, t, f < cap[*e] ? f : cap[*e]);
      if (d > 0) { cap[*e] -= d; cap[*e ^ 1] += d; return d; }
    }
  }
  return 0;
}
int main(int argc, char **argv) {
  int nX, nY, nE; char buf[128];
  if (scanf("%d %d %d", &nX, &nY, &nE) != 3) return 1;
  N = nX + nY + 2; M = 2 * (nX + nY + nE) + 4;
  head = malloc(sizeof(int) * N); nxt = malloc(sizeof(int) * M); to = malloc(sizeof(int) * M);
  cap = malloc(sizeof(i128) * M); lvl = malloc(sizeof(int) * N); it = malloc(sizeof(int) * N); q = malloc(sizeof(int) * N);
  for (int i = 0; i < N; i++) head[i] = -1;
  int s = nX + nY, t = s + 1; i128 sx = 0, sy = 0, INF;
  i128 *cx = malloc(sizeof(i128) * nX), *cy = malloc(sizeof(i128) * nY);
  for (int i = 0; i < nX; i++) { scanf("%s", buf); cx[i] = parse(buf); sx += cx[i]; }
  for (int i = 0; i < nY; i++) { scanf("%s", buf); cy[i] = parse(buf); sy += cy[i]; }
  INF = sx + sy + 1;
  for (int i = 0; i < nX; i++) add(s, i, cx[i]);
  for (int j = 0; j < nY; j++) add(nX + j, t, cy[j]);
  for (int e = 0; e < nE; e++) { int i, j; scanf("%d %d", &i, &j); add(i, nX + j, INF); }
  i128 flow = 0;
  while (bfs(s, t)) { for (int i = 0; i < N; i++) it[i] = head[i]; i128 f; while ((f = dfs(s, t, INF)) > 0) flow += f; }
  printf("flow "); pr(flow); printf(" sx "); pr(sx); printf(" sy "); pr(sy);
  printf(" %s\n", (flow == sx && flow == sy) ? "OK" : "FAIL");
  if (argc > 1 && flow != sx) { bfs(s, t); printf("reach"); for (int i = 0; i < nX; i++) if (lvl[i] >= 0) printf(" %d", i); printf("\n"); }
  return 0;
}
