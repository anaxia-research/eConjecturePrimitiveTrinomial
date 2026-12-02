/* Brute-force enumeration of all words of Lat_4^k (k-regular lattice words on [4]).
   For every word w the set M(w) of patterns of S_4 contained in w is computed
   directly (as the set of permutations of 1234 occurring as subsequences),
   and the number of words with each set M(w) is printed.
   Output lines: "<24-bit mask in hex> <count>", bit index = rank of the permutation
   in lexicographic order (0 = 1234, ..., 23 = 4321).
   Usage: lat4_brute k
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int K;
static int w[64];
static int cnt[5];
static uint64_t *tally;
static int perm[24][4];

static void gen_perms(void) {
    int idx = 0;
    for (int a = 1; a <= 4; a++) for (int b = 1; b <= 4; b++) for (int c = 1; c <= 4; c++)
        for (int d = 1; d <= 4; d++) {
            if (a == b || a == c || a == d || b == c || b == d || c == d) continue;
            perm[idx][0] = a; perm[idx][1] = b; perm[idx][2] = c; perm[idx][3] = d; idx++;
        }
}

static int is_subseq(const int *p, int len) {
    int j = 0;
    for (int i = 0; i < len && j < 4; i++) if (w[i] == p[j]) j++;
    return j == 4;
}

/* incremental mode: injective words over [4] of length 1..4 indexed 0..63 */
static int nwords = 0;
static int iw_len[64], iw_let[64][4];
static int ext[64][5];      /* index of u.a, or -1 */
static int single_idx[5];
static int perm_idx_of_word[64]; /* for length-4 words: index of the permutation */
static void build_words(void) {
    for (int a = 1; a <= 4; a++) { iw_len[nwords] = 1; iw_let[nwords][0] = a; single_idx[a] = nwords++; }
    for (int L = 1; L < 4; L++) {
        int start = nwords;
        for (int u = 0; u < start; u++) if (iw_len[u] == L)
            for (int a = 1; a <= 4; a++) {
                int ok = 1; for (int t = 0; t < L; t++) if (iw_let[u][t] == a) ok = 0;
                if (!ok) continue;
                iw_len[nwords] = L + 1; memcpy(iw_let[nwords], iw_let[u], sizeof(int) * 4);
                iw_let[nwords][L] = a; nwords++;
            }
    }
    for (int u = 0; u < 64; u++) for (int a = 1; a <= 4; a++) {
        ext[u][a] = -1;
        int ok = 1; for (int t = 0; t < iw_len[u]; t++) if (iw_let[u][t] == a) ok = 0;
        if (!ok || iw_len[u] == 4) continue;
        for (int v = 0; v < 64; v++) if (iw_len[v] == iw_len[u] + 1) {
            int same = 1; for (int t = 0; t < iw_len[u]; t++) if (iw_let[v][t] != iw_let[u][t]) same = 0;
            if (same && iw_let[v][iw_len[u]] == a) ext[u][a] = v;
        }
    }
    for (int v = 0; v < 64; v++) { perm_idx_of_word[v] = -1;
        if (iw_len[v] == 4) for (int t = 0; t < 24; t++)
            if (!memcmp(perm[t], iw_let[v], sizeof(int) * 4)) perm_idx_of_word[v] = t; }
}
static void rec_inc(int pos, uint64_t S) {
    if (pos == 4 * K) {
        uint32_t m = 0;
        for (int v = 0; v < 64; v++) if ((S >> v) & 1) if (perm_idx_of_word[v] >= 0) m |= 1u << perm_idx_of_word[v];
        tally[m]++;
        return;
    }
    for (int a = 1; a <= 4; a++) {
        if (cnt[a] >= K) continue;
        if (a > 1 && cnt[a - 1] <= cnt[a]) continue;
        uint64_t T = S | (1ULL << single_idx[a]);
        uint64_t R = S;
        while (R) { int u = __builtin_ctzll(R); R &= R - 1; int v = ext[u][a]; if (v >= 0) T |= 1ULL << v; }
        cnt[a]++; w[pos] = a;
        rec_inc(pos + 1, T);
        cnt[a]--;
    }
}
static void rec(int pos) {
    if (pos == 4 * K) {
        uint32_t m = 0;
        for (int t = 0; t < 24; t++) if (is_subseq(perm[t], pos)) m |= (1u << t);
        tally[m]++;
        return;
    }
    for (int a = 1; a <= 4; a++) {
        if (cnt[a] >= K) continue;
        if (a > 1 && cnt[a - 1] <= cnt[a]) continue;
        cnt[a]++; w[pos] = a;
        rec(pos + 1);
        cnt[a]--;
    }
}

int main(int argc, char **argv) {
    K = atoi(argv[1]);
    gen_perms();
    tally = calloc((size_t)1 << 24, sizeof(uint64_t));
    memset(cnt, 0, sizeof cnt);
    if (argc > 2 && argv[2][0] == 'i') { build_words(); rec_inc(0, 0); } else rec(0);
    for (uint32_t m = 0; m < (1u << 24); m++)
        if (tally[m]) printf("%06x %llu\n", m, (unsigned long long)tally[m]);
    return 0;
}
