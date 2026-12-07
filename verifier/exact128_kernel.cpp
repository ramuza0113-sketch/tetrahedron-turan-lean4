// Clean-room cross-platform C++17 128-bit zero-float exhaustive 13,051,375-extension verifier
// for Order-7 K_4^(3)-free flag-algebra certificates.
// Supports GCC/Clang (__int128) on Linux/macOS and MSVC (_umul128) on Windows x64.
// Zero floating-point types or operations appear anywhere in this file.

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <stdexcept>
#include <thread>
#include <utility>
#include <vector>

#ifdef _MSC_VER
#include <intrin.h>
#define EXPORT_SYM __declspec(dllexport)
static inline int ctz64(uint64_t x) {
    unsigned long idx;
    _BitScanForward64(&idx, x);
    return (int)idx;
}
struct Int128 {
    uint64_t lo;
    int64_t hi;
    Int128(int64_t v = 0) : lo((uint64_t)v), hi(v < 0 ? -1 : 0) {}
    Int128(uint64_t l, int64_t h) : lo(l), hi(h) {}
    Int128& operator+=(const Int128& o) {
        uint64_t nl = lo + o.lo;
        hi += o.hi + (nl < lo ? 1 : 0);
        lo = nl;
        return *this;
    }
    friend Int128 operator+(Int128 a, const Int128& b) { a += b; return a; }
    friend bool operator<(const Int128& a, const Int128& b) {
        return a.hi != b.hi ? a.hi < b.hi : a.lo < b.lo;
    }
    static Int128 mul_u64(uint64_t s, Int128 v) {
        if (s == 1ULL) return v;
        bool neg = v.hi < 0;
        uint64_t ulo = v.lo, uhi = (uint64_t)v.hi;
        if (neg) { ulo = ~ulo + 1ULL; uhi = ~uhi + (ulo == 0ULL ? 1ULL : 0ULL); }
        uint64_t p_hi = 0;
        uint64_t p_lo = _umul128(ulo, s, &p_hi);
        p_hi += uhi * s;
        if (neg) { p_lo = ~p_lo + 1ULL; p_hi = ~p_hi + (p_lo == 0ULL ? 1ULL : 0ULL); }
        return Int128(p_lo, (int64_t)p_hi);
    }
};
#else
#define EXPORT_SYM __attribute__((visibility("default")))
static inline int ctz64(uint64_t x) { return __builtin_ctzll(x); }
struct Int128 {
    __int128 val;
    Int128(int64_t v = 0) : val(v) {}
    Int128(uint64_t l, int64_t h) : val((((__int128)h) << 64) | (__int128)l) {}
    Int128& operator+=(const Int128& o) { val += o.val; return *this; }
    friend Int128 operator+(Int128 a, const Int128& b) { return Int128{a.val + b.val}; }
    friend bool operator<(const Int128& a, const Int128& b) { return a.val < b.val; }
    uint64_t lo_u64() const { return (uint64_t)((unsigned __int128)val); }
    int64_t hi_i64() const { return (int64_t)(((unsigned __int128)val) >> 64); }
    static Int128 mul_u64(uint64_t s, Int128 v) {
        Int128 r; r.val = ((__int128)s) * v.val; return r;
    }
private:
    Int128(__int128 raw, bool) : val(raw) {}
};
#endif

using namespace std;

static vector<array<int,3>> make_triples(int n) {
    vector<array<int,3>> out;
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++)
                out.push_back({a, b, c});
    return out;
}

static uint64_t extract_bits_soft(uint64_t src, const vector<pair<int,int>>& sorted_pos) {
    uint64_t res = 0;
    for (size_t i = 0; i < sorted_pos.size(); i++) {
        if ((src >> sorted_pos[i].first) & 1ULL) res |= (1ULL << sorted_pos[i].second);
    }
    return res;
}

struct ExactSevenUniverse {
    vector<array<int,3>> t4, t5, t6, t7;
    int ix5[5][5][5]{}, ix6[6][6][6]{}, ix7[7][7][7]{};
    vector<pair<int,int>> pairs6;
    int pairix6[6][6]{};

    vector<uint32_t> reps6;
    vector<int16_t> canon6;             // 1<<20 -> 0..963
    vector<vector<uint16_t>> links6;    // [964] admissible 15-bit extension links
    uint32_t base_del6[6][964]{};       // [d][h] -> 20-bit induced triples on [6]\{d}
    uint32_t ext_del6[6][32768]{};      // [d][am] -> 20-bit extension triples on ([6]\{d}) u {6}
    uint64_t base7[964]{};
    uint64_t ext7[32768]{};

    // (1, 4) block on 7 vertices (7 x 35 = 245 unordered-complement pairs? 7 x 10 = 70 ordered pairs -> 35 unordered per root = 245? Wait: 7 * C(6,3) = 140 ordered -> 70 unordered pairs!)
    struct OneEvent { uint8_t r; uint64_t m_u, m_v; int pos_u[4], pos_v[4]; };
    int16_t canon41_idx[16]{};
    int ut14[7][7]{};
    struct ChunkLut5 { uint32_t lut[5][128]{}; };
    vector<pair<int,int>> ev14_idx;     // indices into emb14
    vector<ChunkLut5> emb14;

    // (3, 5) blocks on 7 vertices (nonedge dim 236, edge dim 191)
    int dim35[2] = {236, 191};
    vector<int16_t> canon53_idx[2];     // [sig][1024] -> flag id
    vector<ChunkLut5> emb35;
    struct Ev35 { int sigma_bit, ea, eb; };
    vector<Ev35> ev35;

    // (5, 6) blocks on 7 vertices (21 unordered 5-subsets)
    vector<ChunkLut5> emb56;
    int16_t type50[1024]{};
    uint8_t cperm50[1024]{};
    vector<uint16_t> pair_perm5;
    vector<int16_t> flag_ids56;
    vector<int> dims56;
    vector<uint64_t> off56;

    // Genuine 7-vertex features: rho * H_4 (4) and [[d * F_5]]_1 (63)
    vector<pair<int,int>> comp4_pos[35];
    int16_t f40_lut[16]{};
    vector<pair<int,int>> df5_pos[35][3];
    int16_t f51_lut[1024]{};

    uint64_t total_extensions = 0;

    ExactSevenUniverse(
        const uint32_t* h_reps, int n_reps,
        const int16_t* f41_idx16,
        const int16_t* f53_ne1024, const int16_t* f53_ed1024,
        const int16_t* t50, const uint8_t* cp50, const uint16_t* pp5,
        const int16_t* fi56, const int32_t* d56, int n_t5,
        const int16_t* f40_16, const int16_t* f51_1024
    ) : reps6(h_reps, h_reps + n_reps), canon6(1 << 20, -1), links6(n_reps),
        pair_perm5(pp5, pp5 + 120 * 1024), flag_ids56(fi56, fi56 + n_t5 * 1024),
        dims56(d56, d56 + n_t5), off56(n_t5 + 1, 0)
    {
        t4 = make_triples(4); t5 = make_triples(5); t6 = make_triples(6); t7 = make_triples(7);
        for (int i = 0; i < 10; i++) { auto e = t5[i]; ix5[e[0]][e[1]][e[2]] = i; }
        for (int i = 0; i < 20; i++) { auto e = t6[i]; ix6[e[0]][e[1]][e[2]] = i; }
        for (int i = 0; i < 35; i++) { auto e = t7[i]; ix7[e[0]][e[1]][e[2]] = i; }
        for (int a = 0; a < 6; a++)
            for (int b = a + 1; b < 6; b++) {
                pairix6[a][b] = pairix6[b][a] = (int)pairs6.size();
                pairs6.push_back({a, b});
            }

        copy(f41_idx16, f41_idx16 + 16, canon41_idx);
        canon53_idx[0].assign(f53_ne1024, f53_ne1024 + 1024);
        canon53_idx[1].assign(f53_ed1024, f53_ed1024 + 1024);
        copy(t50, t50 + 1024, type50);
        copy(cp50, cp50 + 1024, cperm50);
        for (int i = 0; i < n_t5; i++) off56[i + 1] = off56[i] + (uint64_t)dims56[i] * dims56[i];
        copy(f40_16, f40_16 + 16, f40_lut);
        copy(f51_1024, f51_1024 + 1024, f51_lut);

        // 1. Canonical 6-graph lookup across all 720 permutations of [6]:
        array<int,6> p6 = {0, 1, 2, 3, 4, 5};
        do {
            for (int h = 0; h < n_reps; h++) {
                uint32_t z = 0, rh = reps6[h];
                for (int i = 0; i < 20; i++) if ((rh >> i) & 1u) {
                    auto e = t6[i];
                    array<int,3> q = {p6[e[0]], p6[e[1]], p6[e[2]]};
                    sort(q.begin(), q.end());
                    z |= (1u << ix6[q[0]][q[1]][q[2]]);
                }
                canon6[z] = (int16_t)h;
            }
        } while (next_permutation(p6.begin(), p6.end()));

        // 2. Admissible 15-bit one-point extensions of each rep[h] + deck deletion tables:
        for (int h = 0; h < n_reps; h++) {
            uint32_t rh = reps6[h];
            uint64_t b7 = 0;
            uint32_t forb[20]; int nf = 0;
            for (int i = 0; i < 20; i++) if ((rh >> i) & 1u) {
                auto e = t6[i];
                b7 |= (1ULL << ix7[e[0]][e[1]][e[2]]);
                forb[nf++] = (1u << pairix6[e[0]][e[1]]) | (1u << pairix6[e[0]][e[2]]) | (1u << pairix6[e[1]][e[2]]);
            }
            base7[h] = b7;
            for (uint32_t am = 0; am < 32768u; am++) {
                bool ok = true;
                for (int i = 0; i < nf; i++) if ((am & forb[i]) == forb[i]) { ok = false; break; }
                if (ok) links6[h].push_back((uint16_t)am);
            }
            total_extensions += links6[h].size();

            for (int d = 0; d < 6; d++) {
                vector<int> vs;
                for (int v = 0; v < 6; v++) if (v != d) vs.push_back(v);
                uint32_t bd = 0;
                for (int a = 0; a < 5; a++)
                    for (int b = a + 1; b < 5; b++)
                        for (int c = b + 1; c < 5; c++)
                            if ((rh >> ix6[vs[a]][vs[b]][vs[c]]) & 1u)
                                bd |= (1u << ix6[a][b][c]);
                base_del6[d][h] = bd;
            }
        }
        for (uint32_t am = 0; am < 32768u; am++) {
            uint64_t e7 = 0;
            for (int pr = 0; pr < 15; pr++) if ((am >> pr) & 1u) {
                e7 |= (1ULL << ix7[pairs6[pr].first][pairs6[pr].second][6]);
            }
            ext7[am] = e7;
            for (int d = 0; d < 6; d++) {
                vector<int> vs;
                for (int v = 0; v < 6; v++) if (v != d) vs.push_back(v);
                uint32_t ed = 0;
                for (int a = 0; a < 5; a++)
                    for (int b = a + 1; b < 5; b++)
                        if ((am >> pairix6[vs[a]][vs[b]]) & 1u)
                            ed |= (1u << ix6[a][b][5]);
                ext_del6[d][am] = ed;
            }
        }

        // 3. Build 5x7-bit chunk LUTs for (1, 4), (3, 5), and (5, 6):
        auto build_chunk5 = [&](const array<int,35>& dest) -> ChunkLut5 {
            ChunkLut5 C{};
            for (int ch = 0; ch < 5; ch++)
                for (int bits = 0; bits < 128; bits++)
                    for (int j = 0; j < 7; j++)
                        if (((bits >> j) & 1) && dest[7 * ch + j] >= 0)
                            C.lut[ch][bits] |= (1u << dest[7 * ch + j]);
            return C;
        };

        int upos = 0;
        for (int i = 0; i < 7; i++)
            for (int j = i; j < 7; j++)
                ut14[i][j] = ut14[j][i] = upos++;

        for (int r = 0; r < 7; r++) {
            vector<int> rem;
            for (int v = 0; v < 7; v++) if (v != r) rem.push_back(v);
            for (int c1 = 1; c1 < 6; c1++)
                for (int c2 = c1 + 1; c2 < 6; c2++) {
                    array<int,3> U = {rem[0], rem[c1], rem[c2]};
                    vector<int> V;
                    for (int x : rem) if (x != U[0] && x != U[1] && x != U[2]) V.push_back(x);
                    int idx_a = (int)emb14.size();
                    for (int side = 0; side < 2; side++) {
                        array<int,4> vs = {r, side ? V[0] : U[0], side ? V[1] : U[1], side ? V[2] : U[2]};
                        array<int,35> dest; dest.fill(-1);
                        for (int li = 0; li < 4; li++) {
                            auto q = t4[li];
                            array<int,3> g = {vs[q[0]], vs[q[1]], vs[q[2]]};
                            sort(g.begin(), g.end());
                            dest[ix7[g[0]][g[1]][g[2]]] = li;
                        }
                        emb14.push_back(build_chunk5(dest));
                    }
                    ev14_idx.push_back({idx_a, idx_a + 1});
                }
        }

        // (3, 5): 35 unordered 3-subsets R, each has 4 remaining vertices split into 3 unordered 2+2 partitions = 105 events!
        for (int a = 0; a < 7; a++)
            for (int b = a + 1; b < 7; b++)
                for (int c = b + 1; c < 7; c++) {
                    int sig_bit = ix7[a][b][c];
                    vector<int> rem;
                    for (int v = 0; v < 7; v++) if (v != a && v != b && v != c) rem.push_back(v);
                    for (int p_i = 1; p_i < 4; p_i++) {
                        array<int,2> U = {rem[0], rem[p_i]};
                        vector<int> V;
                        for (int x : rem) if (x != U[0] && x != U[1]) V.push_back(x);
                        int idx_a = (int)emb35.size();
                        for (int side = 0; side < 2; side++) {
                            array<int,5> vs = {a, b, c, side ? V[0] : U[0], side ? V[1] : U[1]};
                            array<int,35> dest; dest.fill(-1);
                            for (int li = 0; li < 10; li++) {
                                auto q = t5[li];
                                array<int,3> g = {vs[q[0]], vs[q[1]], vs[q[2]]};
                                sort(g.begin(), g.end());
                                dest[ix7[g[0]][g[1]][g[2]]] = li;
                            }
                            emb35.push_back(build_chunk5(dest));
                        }
                        ev35.push_back({sig_bit, idx_a, idx_a + 1});
                    }
                }

        // (5, 6): 21 pairs (u, v) of non-roots
        vector<pair<int,int>> pairs5;
        for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) pairs5.push_back({i, j});
        for (int u = 0; u < 7; u++)
            for (int v = u + 1; v < 7; v++) {
                array<int,5> roots{}; int z = 0;
                for (int w = 0; w < 7; w++) if (w != u && w != v) roots[z++] = w;
                array<int,35> dest; dest.fill(-1);
                for (int j = 0; j < 10; j++) {
                    auto e = t5[j];
                    dest[ix7[roots[e[0]]][roots[e[1]]][roots[e[2]]]] = j;
                    auto [pa, pb] = pairs5[j];
                    array<int,3> ea = {roots[pa], roots[pb], u}, eb = {roots[pa], roots[pb], v};
                    sort(ea.begin(), ea.end()); sort(eb.begin(), eb.end());
                    dest[ix7[ea[0]][ea[1]][ea[2]]] = 10 + j;
                    dest[ix7[eb[0]][eb[1]][eb[2]]] = 20 + j;
                }
                emb56.push_back(build_chunk5(dest));
            }

        // Genuine 7-vertex features rho * H_4 and [[d * F_5]]_1:
        for (int ei = 0; ei < 35; ei++) {
            auto e = t7[ei];
            vector<int> B;
            for (int v = 0; v < 7; v++) if (v != e[0] && v != e[1] && v != e[2]) B.push_back(v);
            for (int li = 0; li < 4; li++) {
                auto q = t4[li];
                array<int,3> g = {B[q[0]], B[q[1]], B[q[2]]};
                sort(g.begin(), g.end());
                comp4_pos[ei].push_back({ix7[g[0]][g[1]][g[2]], li});
            }
            for (int c = 0; c < 3; c++) {
                array<int,5> vs = {e[c], B[0], B[1], B[2], B[3]};
                for (int li = 0; li < 10; li++) {
                    auto q = t5[li];
                    array<int,3> g = {vs[q[0]], vs[q[1]], vs[q[2]]};
                    sort(g.begin(), g.end());
                    df5_pos[ei][c].push_back({ix7[g[0]][g[1]][g[2]], li});
                }
            }
        }
    }

    static inline uint32_t eval_chunk5(const ChunkLut5& C, uint64_t m) {
        return C.lut[0][m & 127ULL] | C.lut[1][(m >> 7) & 127ULL] | C.lut[2][(m >> 14) & 127ULL]
             | C.lut[3][(m >> 21) & 127ULL] | C.lut[4][(m >> 28) & 127ULL];
    }

    inline Int128 eval_z7(uint64_t m, const int64_t* q1, const int64_t* q3, const int64_t* q5,
                          const int64_t* w_r4, const int64_t* w_df5) const {
        Int128 z(0);
        for (auto [ia, ib] : ev14_idx) {
            int fa = canon41_idx[eval_chunk5(emb14[ia], m)];
            int fb = canon41_idx[eval_chunk5(emb14[ib], m)];
            z += Int128(q1[ut14[fa][fb]]);
        }
        for (auto& ev : ev35) {
            int sig = (int)((m >> ev.sigma_bit) & 1ULL);
            int fa = canon53_idx[sig][eval_chunk5(emb35[ev.ea], m)];
            int fb = canon53_idx[sig][eval_chunk5(emb35[ev.eb], m)];
            int off = sig ? 236 * 236 : 0;
            int d = dim35[sig];
            z += Int128(q3[off + fa * d + fb]);
        }
        for (auto& E : emb56) {
            uint32_t code = eval_chunk5(E, m);
            int root = (int)(code & 1023u);
            int t = type50[root];
            if (t >= 0) {
                int p = (int)cperm50[root] * 1024;
                int a = flag_ids56[t * 1024 + pair_perm5[p + ((code >> 10) & 1023u)]];
                int b = flag_ids56[t * 1024 + pair_perm5[p + (code >> 20)]];
                z += Int128(q5[off56[t] + (uint64_t)a * dims56[t] + b]);
            }
        }
        uint64_t tmp = m;
        while (tmp) {
            int ei = ctz64(tmp);
            tmp &= tmp - 1ULL;
            int u4 = f40_lut[extract_bits_soft(m, comp4_pos[ei])];
            z += Int128(w_r4[u4]);
            for (int c = 0; c < 3; c++) {
                int f5 = f51_lut[extract_bits_soft(m, df5_pos[ei][c])];
                z += Int128(w_df5[f5]);
            }
        }
        return z;
    }
};

static ExactSevenUniverse* U7 = nullptr;

extern "C" {
EXPORT_SYM uint64_t init_exact_universe(
    const uint32_t* h_reps, int n_reps,
    const int16_t* f41_idx16,
    const int16_t* f53_ne1024, const int16_t* f53_ed1024,
    const int16_t* t50, const uint8_t* cp50, const uint16_t* pp5,
    const int16_t* fi56, const int32_t* d56, int n_t5,
    const int16_t* f40_16, const int16_t* f51_1024
) {
    if (U7) delete U7;
    U7 = new ExactSevenUniverse(h_reps, n_reps, f41_idx16, f53_ne1024, f53_ed1024,
                                t50, cp50, pp5, fi56, d56, n_t5, f40_16, f51_1024);
    return U7->total_extensions;
}

EXPORT_SYM void verify_all_extensions_128(
    const int64_t* six_hi, const uint64_t* six_lo, uint64_t z7_scale,
    const int64_t* q1, const int64_t* q3, const int64_t* q5,
    const int64_t* w_r4, const int64_t* w_df5,
    int nth, int64_t* out_hi, uint64_t* out_lo, uint64_t* out_mask
) {
    int n_reps = (int)U7->reps6.size();
    vector<Int128> six128(n_reps);
    for (int h = 0; h < n_reps; h++) six128[h] = Int128(six_lo[h], six_hi[h]);

    atomic<int> next_h{0};
    vector<thread> workers;
    for (int t = 0; t < nth; t++) workers.emplace_back([&]{
        for (int h; (h = next_h++) < n_reps;) {
            Int128 best;
            uint64_t best_m = 0;
            bool has = false;
            for (uint16_t am : U7->links6[h]) {
                Int128 tot = six128[h];
                for (int d = 0; d < 6; d++) {
                    tot += six128[U7->canon6[U7->base_del6[d][h] | U7->ext_del6[d][am]]];
                }
                uint64_t m7 = U7->base7[h] | U7->ext7[am];
                Int128 z7 = U7->eval_z7(m7, q1, q3, q5, w_r4, w_df5);
                tot += Int128::mul_u64(z7_scale, z7);
                if (!has || best < tot || (!(tot < best) && m7 > best_m)) {
                    best = tot;
                    best_m = m7;
                    has = true;
                }
            }
#ifdef _MSC_VER
            out_hi[h] = best.hi;
            out_lo[h] = best.lo;
#else
            out_hi[h] = best.hi_i64();
            out_lo[h] = best.lo_u64();
#endif
            out_mask[h] = best_m;
        }
    });
    for (auto& w : workers) w.join();
}
}
