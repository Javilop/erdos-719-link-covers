// Triple families with packing number nine. See nine.pdf and eight.pdf.
// A failed search is reported and gives a nonzero exit status.
// First generate connected packings up to renaming the points and the rows.
#ifdef NDEBUG
#error Assertions are needed
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <thread>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using B = uint32_t;
constexpr int MAX_NODES = 9, MAX_POINTS = 19;
using Packing = array<B, MAX_NODES>;

int wt(B a) { return popcount(a); }
B one(B x) { return x & (-x); }
B low(int i) { return (B(1) << i) - 1; }
B ground(const Packing &p) {
    B v = 0;
    for (B a : p)
        v |= a;
    return v;
}
struct Cells {
    int n;
    B g[MAX_POINTS];
};
struct Canonical {
    // At depth d points are in ordered classes according to the first d rows.
    // Split each class into points in the next row first, then those outside.
    int m;
    const Packing &p;
    Packing best, code;
    B group[MAX_NODES];
    explicit Canonical(const Packing &q, int rows) : m(rows), p(q) {
        B all = ground(p);
        assert(wt(all) <= MAX_POINTS);
        best.fill(~B(0));
        code.fill(0);
        // Initial invariant groups save time on asymmetric packings.
        int desc[MAX_NODES] = {};
        for (int i = 0; i < m; i++) {
            int d = 0;
            for (int j = 0; j < m; j++)
                d += 1 << (4 * wt(p[i] & p[j]));
            desc[i] = d;
        }
        array<int, MAX_NODES> key{};
        copy(desc, desc + m, key.begin());
        sort(key.begin(), key.begin() + m);
        for (int i = 0; i < m; i++) {
            group[i] = 0;
            for (int j = 0; j < m; j++)
                if (desc[j] == key[i])
                    group[i] |= 1u << j;
        }
        Cells c{};
        c.n = 1;
        c.g[0] = all;
        rec(0, low(m), c);
    }
    void rec(int d, B avail, const Cells &c) {
        if (!avail) {
            if (code < best)
                best = code;
            return;
        }
        B smallest = ~B(0), ties = 0;
        for (B x = avail & group[d]; x; x -= one(x)) {
            B a = p[countr_zero(x)];
            int at = 0;
            B score = 0;
            for (int j = 0; j < c.n; j++) {
                score |= low(wt(c.g[j] & a)) << at;
                at += wt(c.g[j]);
            }
            if (score < smallest) {
                smallest = score;
                ties = 0;
            }
            if (score == smallest)
                ties |= one(x);
        }
        assert(ties);
        code[d] = smallest;
        if (!lexicographical_compare(best.begin(), best.begin() + d + 1, code.begin(),
                                     code.begin() + d + 1)) {
            for (B x = ties; x; x -= one(x)) {
                B a = p[countr_zero(x)];
                Cells next{};
                next.n = 0;
                for (int j = 0; j < c.n; j++) {
                    B u = c.g[j] & a, v = c.g[j] & ~a;
                    if (u)
                        next.g[next.n++] = u;
                    if (v)
                        next.g[next.n++] = v;
                }
                rec(d + 1, avail ^ one(x), next);
            }
        }
        code[d] = 0;
    }
};
template <class T> void compact(vector<T> &v) {
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
}
bool connected(const Packing &p, int m) {
    B seen = 1, queue = 1;
    while (queue) {
        int i = countr_zero(queue);
        queue -= one(queue);
        for (B b = low(m) ^ seen; b; b -= one(b)) {
            int j = countr_zero(b);
            if (wt(p[i] & p[j]) == 1) {
                seen |= one(b);
                queue |= one(b);
            }
        }
    }
    return seen == low(m);
}
template <class F> void expansions(Packing p, int m, F put) {
    int n = wt(ground(p));
    assert(ground(p) == low(n));
    for (B x = 7; x < (1u << (n + 2));) {
        B b = one(x), a = x + b, h = x;
        x = a | (((x ^ a) >> 2) / b);
        if (h >> (n + 1) && !(h & (B(1) << n)))
            continue;
        int touch = 0;
        for (int j = 0; j < m - 1; j++) {
            int d = wt(p[j] & h);
            if (d > 1) {
                touch = -1;
                break;
            }
            if (d == 1)
                touch++;
        }
        if (touch <= 0)
            continue;
        p[m - 1] = h;
        put(p);
    }
}
vector<Packing> grow(const vector<Packing> &old, int m, int nt) {
    vector<thread> threads;
    vector<vector<Packing>> G(nt);
    for (int t = 0; t < nt; t++)
        threads.emplace_back([&, t] {
            for (size_t j = t; j < old.size(); j += nt)
                expansions(old[j], m, [&](const Packing &p) { G[t].push_back(Canonical(p, m).best); });
            compact(G[t]);
        });
    for (auto &th : threads)
        th.join();
    vector<Packing> all;
    for (auto &g : G)
        all.insert(all.end(), g.begin(), g.end());
    compact(all);
    return all;
}

// Minimum priority among the spanning maximum packings first minimizes
// the number of meeting pairs of rows, then the canonical code.
constexpr int N = MAX_POINTS;
B b(int x) { return 1u << x; }
int id(B x) { return countr_zero(x); }
template <class F> void each(B x, F f) {
    for (; x; x -= one(x))
        f(id(x));
}
using Neigh = array<B, N>;
struct State {
    Packing P;
    Neigh edge{};
    explicit State(const Packing &p) : P(p) {
        for (B f : P)
            each(f, [&](int i) { edge[i] |= f ^ b(i); });
    }
};
constexpr int WS = 8;
using U = uint64_t;
struct Bits {
    U s[WS]{};
    void set(int i) { s[i >> 6] |= 1ULL << (i & 63); }
    void clr(int i) { s[i >> 6] &= ~(1ULL << (i & 63)); }
    bool has(int i) const { return (s[i >> 6] >> (i & 63)) & 1; }
    Bits without(const Bits &x) const {
        Bits y;
        for (int i = 0; i < WS; i++)
            y.s[i] = s[i] & ~x.s[i];
        return y;
    }
    int count(const Bits &x) const {
        int r = 0;
        for (int i = 0; i < WS; i++)
            r += popcount(s[i] & x.s[i]);
        return r;
    }
    template <class F> void iter(F f) const {
        for (int i = 0; i < WS; i++)
            for (U x = s[i]; x; x &= x - 1)
                f(64 * i + countr_zero(x));
    }
};
// U contains all possible neighbours. W consists of compulsory ones.
// Return the union of supports satisfying the link tests in the paper.
// Count components of order one or two of the surviving graph
// by adding each possible component to exactly the deletion sets that isolate it.
static bool small_components(const B *G, B Y, int q) {
    static thread_local unsigned stamp[1u << MAX_POINTS]{};
    static thread_local unsigned mark = 0;
    if ((mark += 32) == 0) {
        fill(stamp, stamp + (1u << MAX_POINTS), 0u);
        mark = 32;
    }
    const int half = q / 2;
    auto hit = [&](B C, B D) {
        D &= Y & ~C;
        int ds = wt(D);
        if (ds > half)
            return false;
        auto add = [&](B x, int d) {
            unsigned &t = stamp[x];
            if (t < mark)
                t = mark;
            return ++t - mark >= unsigned(d);
        };
        if (ds >= 2 && add(D, ds))
            return true;
        if (ds == half)
            return false;
        B all = Y & ~(C | D);
        for (B sub = all; sub; sub = (sub - 1) & all) {
            int d = ds + wt(sub);
            if (d <= half && d >= 2 && add(D | sub, d))
                return true;
        }
        return false;
    };
    for (B z = Y; z; z -= one(z)) {
        B r = one(z), adj = G[id(z)] & Y;
        if (hit(r, adj))
            return true;
        if (wt(adj) > half + 1)
            continue;
        for (B a = adj & (r - 1); a; a -= one(a))
            if (hit(r | one(a), adj | G[id(a)]))
                return true;
    }
    return false;
}
static B valid_neighbours(const B *G, B U, B W) {
    int n = wt(U);
    if (n < 5 || (W & ~U))
        return 0;
    int e = 0;
    for (B j = U; j; j -= one(j))
        e += wt(G[id(j)]);
    if (e < 16)
        return 0;
    B free = U & ~W, ok = 0;
    for (B v = free;; v = (v - 1) & free) {
        B Y = v | W;
        int q = wt(Y);
        if (q >= 5 && (Y & ~ok)) {
            int l = q == 5 ? 3 : q == 6 ? 4 : 2;
            int t = q == 5 ? 16 : q <= 7 ? 24 : q == 8 ? 30 : q == 9 ? 28 : (q <= 11 ? 2 * (q + 5) : 2 * q);
            bool good = e >= t;
            int ynum = 0;
            if (good) {
                for (B z = Y; z; z -= one(z)) {
                    int r = wt(G[id(z)] & Y);
                    if (r < l) {
                        good = false;
                        break;
                    }
                    ynum += r;
                }
                good = good && ynum >= t;
            }
            if (good && q >= 7 && q <= 10 && small_components(G, Y, q))
                good = false;
            if (good) {
                ok |= Y;
                if (ok == U)
                    return U;
            }
        }
        if (v == 0)
            break;
    }
    return ok;
}
struct Conf {
    const State &g;
    static constexpr int m = 9;
    const int n, depth;
    const uint64_t limit;
    vector<B> t, a;
    Bits on, core;
    vector<Bits> neg;
    uint64_t visits = 0;
    // Store contacts as a mask on the nine rows. One-row exchanges
    // are handled while making the list. A packing that loses support
    // does not contradict priority.
    Conf(const State &st, int num, int lim) : g(st), n(wt(ground(st.P))), depth(num), limit(lim) {
        for (int i = 2; i < n; i++)
            for (int j = 1; j < i; j++)
                for (int k = 0; k < j; k++) {
                    B f = b(i) | b(j) | b(k), touch = 0;
                    bool row = false;
                    for (int q = 0; q < m; q++) {
                        if (g.P[q] == f)
                            row = true;
                        if (wt(g.P[q] & f) >= 2)
                            touch |= b(q);
                    }
                    if (!touch)
                        continue;
                    if (!row && has_single_bit(touch)) {
                        Packing p = g.P;
                        p[id(touch)] = f;
                        if (lower(p))
                            continue;
                    }
                    int z = int(t.size());
                    assert(z < 64 * WS);
                    if (row)
                        core.set(z);
                    on.set(z);
                    t.push_back(f);
                    a.push_back(touch);
                }
        assert(core.count(core) == m);
        neg.resize(t.size());
    }
    bool lower(const Packing &p) const {
        if (!connected(p, m))
            return true;
        if (wt(ground(p)) < n)
            return false;
        int diff = 0;
        for (int i = 0; i < m; i++)
            for (int j = 0; j < i; j++)
                diff += int(bool(p[i] & p[j])) - int(bool(g.P[i] & g.P[j]));
        if (diff)
            return diff < 0;
        return Canonical(p, m).best < g.P;
    }
    void conflicts() {
        for (int i = 0; i < int(t.size()); i++)
            if (!core.has(i) && wt(a[i]) <= 2)
                for (int j = 0; j < i; j++)
                    if (!core.has(j) && wt(a[j]) <= 2) {
                        B c = a[i] | a[j];
                        if (wt(c) > 2 || wt(t[i] & t[j]) >= 2)
                            continue;
                        bool ban = wt(c) == 1;
                        if (!ban) {
                            int r = id(c), s = id(c ^ b(r));
                            Packing p = g.P;
                            p[r] = t[i];
                            p[s] = t[j];
                            ban = lower(p);
                        }
                        if (ban) {
                            neg[i].set(j);
                            neg[j].set(i);
                        }
                    }
    }
    struct L {
        B l[N][N]{};
        int score[N]{};
        void add(B f) {
            int i = id(f);
            f -= one(f);
            int j = id(f), k = id(f ^ b(j));
            l[i][j] |= b(k);
            l[i][k] |= b(j);
            l[j][i] |= b(k);
            l[j][k] |= b(i);
            l[k][j] |= b(i);
            l[k][i] |= b(j);
            score[i]++;
            score[j]++;
            score[k]++;
        }
        void rem(int i, int j, int k) {
            assert((l[i][j] & b(k)) && (l[i][k] & b(j)) && (l[j][k] & b(i)));
            l[i][j] ^= b(k);
            l[i][k] ^= b(j);
            l[j][i] ^= b(k);
            l[j][k] ^= b(i);
            l[k][j] ^= b(i);
            l[k][i] ^= b(j);
            score[i]--;
            score[j]--;
            score[k]--;
        }
    };

    // Cache a link query only after full equality of its key.
    struct Record {
        B graph[N]{}, req = 0, support = 0, ans = 0;
    };
    vector<Record> cache;
    B check_link(const B *G, B V, B W) {
        if (visits < 65)
            return valid_neighbours(G, V, W);
        if (cache.empty())
            cache.resize(4096);
        B pos = W ^ 83127u;
        for (int i = 0; i < n; ++i)
            pos = (pos * 524287u) ^ G[i];
        Record &z = cache[(pos ^ (pos >> 12)) & 4095];
        if (z.support == V && z.req == W && equal(G, G + n, z.graph))
            return z.ans;
        copy(G, G + n, z.graph);
        z.req = W;
        z.support = V;
        z.ans = valid_neighbours(G, V, W);
        return z.ans;
    }
    // 'have' is an upper bound, 'yes' a lower bound. Only delete a triple
    // when a necessary local test fails. The cheap tests may forget some
    // forced pairs but must never add one. At the end take the shadow cut.
    bool viable(Bits &have, Bits yes, bool strong, bool final) {
        L v;
        have.iter([&](int i) { v.add(t[i]); });
        Neigh want = g.edge;
        if (strong)
            yes.iter([&](int i) {
                B f = t[i];
                each(f, [&](int u) { want[u] |= f ^ b(u); });
            });
        Neigh supp{};
        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = 0; i < n; i++) {
                if (v.score[i] < 8)
                    return false;
                for (int j = 0; j < i; j++) {
                    B h = v.l[i][j];
                    if (!h)
                        continue;
                    if (has_single_bit(h)) {
                        if (want[i] & b(j))
                            return false;
                        v.rem(i, j, id(h));
                        changed = true;
                        continue;
                    }
                    for (B xy = h & low(j); xy; xy -= one(xy)) {
                        int k = id(xy);
                        B c = v.l[i][j] ^ b(k), d = v.l[i][k] ^ b(j), e = v.l[j][k] ^ b(i);
                        if (!c || !d || !e || wt(c | d) < 2 || wt(d | e) < 2 || wt(c | e) < 2) {
                            v.rem(i, j, k);
                            changed = true;
                        }
                    }
                }
            }
            for (int i = 0; i < n; i++) {
                if (v.score[i] < 8)
                    return false;
                B u = 0;
                for (int j = 0; j < n; j++)
                    if (v.l[i][j])
                        u |= b(j);
                if (wt(u) < 5 || (want[i] & ~u))
                    return false;
                // Fewer than ten available triples force true link order <=6
                // by the table for q<=9 and minimum degree two for q>=10.
                if (wt(u) <= 6 || v.score[i] < 10) {
                    B r = u;
                    for (B j = u; j; j -= one(j))
                        if (wt(v.l[i][id(j)]) < 3)
                            r ^= one(j);
                    if (wt(r) < 5 || (want[i] & ~r))
                        return false;
                    if (wt(r) < wt(u)) {
                        each(u ^ r, [&](int j) { each(v.l[i][j], [&](int k) { v.rem(i, j, k); }); });
                        changed = true;
                    }
                }
                if (strong && !changed) {
                    B uniongood = check_link(v.l[i], u, want[i]);
                    if (!uniongood)
                        return false;
                    if (uniongood != u) {
                        each(u ^ uniongood, [&](int j) { each(v.l[i][j], [&](int k) { v.rem(i, j, k); }); });
                        changed = true;
                    }
                }
                supp[i] = u;
            }
        }
        int q = 0;
        for (int i = 0; i < n; i++)
            q += wt(supp[i]);
        if ((q / 2) * ((n - 1) / 2) < (2 * m + 1) * (n - (n % 2 == 0)))
            return false;
        bool ok = true;
        have.iter([&](int h) {
            B f = t[h];
            int i = id(f);
            f -= one(f);
            int j = id(f);
            int k = id(f ^ b(j));
            if (!(v.l[i][j] & b(k))) {
                if (yes.has(h))
                    ok = false;
                have.clr(h);
            }
        });
        if (!ok || !strong)
            return ok;

        if (final && n <= 12) {
            for (B S = 0; S < b(n - 1); S++) {
                int cnt = 0;
                for (int i = 0; i < n; i++)
                    cnt += wt(supp[i] & low(i) & ((S & b(i)) ? S : ~S));
                if (cnt <= 2 * m)
                    return false;
            }
        }
        return true;
    }

    vector<Bits> cuts;
    vector<Bits> mem;
    vector<array<int, 3>> choices;
    vector<int> porder;

    // Incidence of potential pairs against the list of triples.
    vector<B> edge_mask;
    void prepare() {
        map<int, int> p;
        auto key = [&](int a, int d) {
            int z = a * N + d;
            if (auto i = p.find(z); i != p.end())
                return i->second;
            int j = int(p.size());
            p[z] = j;
            edge_mask.push_back(b(a) | b(d));
            mem.emplace_back();
            return j;
        };
        for (unsigned h = 0; h < t.size(); h++) {
            B f = t[h];
            int i = id(f);
            f -= one(f);
            int j = id(f), k = id(f ^ b(j));
            array<int, 3> c{key(i, j), key(i, k), key(j, k)};
            choices.push_back(c);
            for (auto q : c)
                mem[q].set(h);
        }
        for (int i = 0; i < int(mem.size()); i++)
            porder.push_back(i);
        sort(porder.begin(), porder.end(), [&](int i, int j) {
            int x = mem[i].count(on), y = mem[j].count(on);
            return x == y ? i < j : x > y;
        });
    }
    B gen = 3624357;
    B get() {
        gen ^= gen << 13;
        gen ^= gen >> 17;
        gen ^= gen << 5;
        return gen;
    }
    // Greedy covers have deterministic tie breaks for reproducibility.
    // Verify success against actual triples, including each reusable cut.
    bool quick_cover(Bits h, int budget) {

        int score[N * N];
        int chosen[2 * MAX_NODES];
        if (mem.empty())
            prepare();
        for (int attempt = 0; attempt < budget; attempt++) {
            Bits todo = h;
            int res = todo.count(todo);
            int count = 0;
            for (int p : porder)
                score[p] = mem[p].count(todo);
            while (res > 0 && count < 2 * m) {
                int best = 0, i = -1;
                unsigned choicesLeft = 0;
                for (int p : porder) {
                    int c = score[p];
                    if (c < best)
                        continue;
                    if (c > best) {
                        best = c;
                        choicesLeft = 1;
                        i = p;
                    } else if (attempt && c == best && get() % (++choicesLeft) == 0)
                        i = p;
                }
                if (best * (2 * m - count) < res)
                    break;
                assert(best > 0);
                chosen[count++] = i;
                res -= best;
                for (int s = 0; s < WS; s++) {
                    for (U z = todo.s[s] & mem[i].s[s]; z; z &= z - 1) {
                        int r = 64 * s + countr_zero(z);
                        for (int p : choices[r])
                            score[p]--;
                    }
                    todo.s[s] &= ~mem[i].s[s];
                }
            }
            if (!res) {
                Bits missing = on;
                for (int a = 0; a < count; a++)
                    missing = missing.without(mem[chosen[a]]);
                assert(!missing.count(h));
                assert(count <= 2 * m);
                on.iter([&](int w) {
                    if (missing.has(w))
                        return;
                    for (int s = 0; s < count; s++) {
                        B e = edge_mask[chosen[s]];
                        if (wt(e) == 2 && (e & t[w]) == e)
                            return;
                    }
                    assert(false);
                });
                if (cuts.size() < 20000)
                    cuts.push_back(missing);
                return true;
            }
        }
        return false;
    }
    bool st_cut(const Bits &h) {
        int stop = max(0, (int)cuts.size() - 75);
        for (int i = (int)cuts.size() - 1; i >= stop; i--)
            if (!h.count(cuts[i])) {
                return true;
            }
        return false;
    }

    // Each forbidden triple of alternatives produces a pair conflict
    // once an alternative is taken. Likewise four produce three.
    vector<vector<pair<int, int>>> third;

    void triples() {
        third.resize(t.size());
        vector<vector<int>> bi(t.size());
        for (int i = 0; i < int(t.size()); i++)
            if (on.has(i) && !core.has(i))
                for (int j = 0; j < i; j++)
                    if (on.has(j) && !core.has(j) && !neg[i].has(j) && wt(t[i] & t[j]) <= 1 &&
                        wt(a[i] | a[j]) <= 3)
                        bi[i].push_back(j);
        for (unsigned i = 0; i < t.size(); i++)
            for (int j : bi[i])
                for (int k : bi[j]) {
                    if (neg[i].has(k) || wt(t[i] & t[k]) >= 2)
                        continue;
                    B gmask = a[i] | a[j] | a[k];
                    int w = wt(gmask);
                    if (w > 3)
                        continue;
                    bool bad = w < 3;
                    if (!bad) {
                        Packing q = g.P;
                        q[id(gmask)] = t[i];
                        gmask -= one(gmask);
                        q[id(gmask)] = t[j];
                        gmask -= one(gmask);
                        q[id(gmask)] = t[k];
                        bad = lower(q);
                    }
                    if (bad) {
                        third[i].emplace_back(j, k);
                        third[j].emplace_back(i, k);
                        third[k].emplace_back(i, j);
                    }
                }
    }
    vector<pair<int, int>> changes;
    void push_at(int x, Bits take) {
        for (auto [i, j] : third[x])
            if (take.has(i) && take.has(j) && !neg[i].has(j)) {
                changes.emplace_back(i, j);
                neg[i].set(j);
                neg[j].set(i);
            }
    }
    void rollback(size_t len) {
        while (changes.size() > len) {
            auto [i, j] = changes.back();
            changes.pop_back();
            neg[i].clr(j);
            neg[j].clr(i);
        }
    }

    vector<vector<array<int, 3>>> forks;
    void fourth() {
        forks.resize(t.size());
        vector<vector<int>> bi(t.size());
        for (int i = 0; i < int(t.size()); i++)
            if (on.has(i) && !core.has(i))
                for (int j = 0; j < i; j++)
                    if (on.has(j) && !core.has(j) && !neg[i].has(j) && wt(t[i] & t[j]) <= 1 &&
                        wt(a[i] | a[j]) <= 4)
                        bi[i].push_back(j);
        vector<Bits> blocked(t.size() * t.size());
        for (unsigned i = 0; i < t.size(); i++)
            for (auto [j, k] : third[i]) {
                auto &x = blocked[i * t.size() + j], &y = blocked[i * t.size() + k];
                x.set(k);
                y.set(j);
            }
        for (unsigned i = 0; i < t.size(); i++)
            for (int j : bi[i])
                for (int k : bi[j]) {
                    if (neg[i].has(k) || wt(t[i] & t[k]) >= 2 || blocked[i * t.size() + j].has(k))
                        continue;
                    B u = a[i] | a[j] | a[k];
                    if (wt(u) > 4)
                        continue;
                    for (int l : bi[k]) {
                        if (neg[j].has(l) || neg[i].has(l) || wt(t[i] & t[l]) >= 2 || wt(t[j] & t[l]) >= 2)
                            continue;
                        B f = u | a[l];
                        int d = wt(f);
                        if (d > 4)
                            continue;
                        if (blocked[j * t.size() + k].has(l) || blocked[i * t.size() + k].has(l) ||
                            blocked[i * t.size() + j].has(l))
                            continue;
                        bool ban = d < 4;
                        if (!ban) {
                            Packing q = g.P;
                            q[id(f)] = t[i];
                            f -= one(f);
                            q[id(f)] = t[j];
                            f -= one(f);
                            q[id(f)] = t[k];
                            f -= one(f);
                            q[id(f)] = t[l];
                            ban = lower(q);
                        }
                        if (ban) {
                            forks[i].push_back({j, k, l});
                            forks[j].push_back({(int)i, k, l});
                            forks[k].push_back({(int)i, j, l});
                            forks[l].push_back({(int)i, j, k});
                        }
                    }
                }
    }
    vector<int> undo3;
    void pushmore(int x, const Bits &h) {
        if (forks.empty())
            return;
        for (auto [i, j, k] : forks[x])
            if (h.has(i) && h.has(j) && h.has(k)) {
                third[i].emplace_back(j, k);
                third[j].emplace_back(i, k);
                third[k].emplace_back(i, j);
                undo3.push_back(i);
                undo3.push_back(j);
                undo3.push_back(k);
            }
    }
    void popmore(size_t len) {
        while (undo3.size() > len) {
            int i = undo3.back();
            third[i].pop_back();
            undo3.pop_back();
        }
    }

    // A true return indicates an unresolved node, even for a budget stop.
    // On a split first keep x and shorten conflicts. Restore both stacks,
    // then run the branch omitting x as a continuation of this loop.
    // A required pair with only two possible completions needs both.
    int propagate(const Bits &have, const Bits &yes) {
        int need = -1;
        for (int p : porder) {
            if (!mem[p].count(yes) || mem[p].count(have) != 2)
                continue;
            for (int k = 0; k < WS; k++) {
                U z = mem[p].s[k] & have.s[k] & ~yes.s[k];
                if (z) {
                    need = 64 * k + countr_zero(z);
                    return need;
                }
            }
        }
        return need;
    }
    bool rec(Bits have, Bits yes) {
        ++visits;
        if (limit && visits >= limit)
            return true;
        if (st_cut(have) || !viable(have, yes, true, false))
            return false;
        int x = -1, best = 0;
        for (;;) {
            x = propagate(have, yes);
            bool force = x >= 0;
            best = 0;
            if (!force)
                have.iter([&](int h) {
                    int w = have.count(neg[h]);
                    if (w > best) {
                        best = w;
                        x = h;
                    }
                });
            if (x < 0) {
                if (!viable(have, yes, true, false) || quick_cover(have, 6))
                    return false;
                have.iter([&](int h) {
                    int w = 0;
                    if (yes.has(h) || int(third[h].size()) <= best)
                        return;
                    for (auto [i, j] : third[h])
                        if (have.has(i) && have.has(j))
                            w++;
                    if (w > best) {
                        best = w;
                        x = h;
                    }
                });
            }
            if (x < 0) {
                if (!viable(have, yes, true, true) || quick_cover(have, 120))
                    return false;
                return true;
            }
            if (st_cut(have))
                return false;
            if (!force && best < 7 && have.count(have) <= 84 && quick_cover(have, visits < 100 ? 2 : 1))
                return false;
            assert(!yes.has(x));
            Bits take = have.without(neg[x]), y = yes;
            y.set(x);
            if (!neg[x].count(yes)) {
                size_t len = changes.size();
                push_at(x, take);
                size_t s3 = undo3.size();
                pushmore(x, take);
                if (rec(take, y))
                    return true;
                rollback(len);
                popmore(s3);
            }
            if (force)
                return false;
            have.clr(x);
            if (!viable(have, yes, best < 12, false))
                return false;
        }
    }
    bool test() {
        if (!viable(on, core, true, false))
            return false;
        prepare();
        conflicts();
        if (depth >= 3)
            triples();
        else
            third.resize(t.size());
        if (depth == 4)
            fourth();
        return rec(on, core);
    }
};

string encode(B a) {
    string s;
    while (a) {
        s += "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"[countr_zero(a)];
        a -= one(a);
    }
    return s;
}

// The high-order fallback restarts at the root. It never uses the contents
// of an unfinished search tree. Only export information justified at the root.
void write_case(int i, const State &st, int depth) {
    Conf c(st, depth, 0);
    bool ok = c.viable(c.on, c.core, true, false);
    assert(ok);
    c.conflicts();
    c.triples();
    if (depth == 4)
        c.fourth();
    ofstream out("case-" + to_string(i) + "-" + to_string(depth) + ".txt");
    out.exceptions(ios_base::badbit | ios_base::failbit);
    out << i << " " << c.n << " " << c.m << " " << c.t.size() << " " << depth << "\n";
    for (unsigned h = 0; h < c.t.size(); h++)
        out << encode(c.t[h]) << " " << c.on.has(h) << " " << c.core.has(h) << "\n";
    for (int h = 0; h < int(c.t.size()); h++) {
        for (int j = 0; j < h; j++)
            if (c.neg[h].has(j))
                out << h << " " << j << "\n";
        for (auto [j, k] : c.third[h])
            if (h > j && j > k)
                out << h << " " << j << " " << k << "\n";
        if (depth == 4)
            for (auto [j, k, l] : c.forks[h])
                if (h > j && j > k && k > l)
                    out << h << " " << j << " " << k << " " << l << "\n";
    }
    out.close();
}
struct Result {
    int stage = 0;
    uint64_t calls = 0;
};
Result solve(const Packing &p, int i) {
    State st(p);
    Result r;
    int n = wt(ground(p));
    for (int d = 2; d <= 4; d++) {
        if (n >= 13 && d == 4) {
            write_case(i, st, 3);
            r.stage = 5;
            return r;
        }
        int budget = d == 2 ? 300 : (d == 3 ? (n >= 13 ? 6000 : 1200) : 0);
        Conf c(st, d, budget);
        bool remains = c.test();
        r.calls += c.visits;
        if (!remains) {
            r.stage = d;
            return r;
        }
    }
    return r;
}
void catalog(int jobs) {
    Packing p{};
    p[0] = 7;
    vector<Packing> rows{p};
    for (int m = 2; m <= 9; m++) {
        rows = grow(rows, m, jobs);
        cout << "rows " << m << ": " << rows.size() << endl;
    }
    assert(rows.size() == 188007);
    ofstream out("classes9.txt");
    out.exceptions(ios_base::badbit | ios_base::failbit);
    for (const auto &P : rows) {
        assert(connected(P, 9));
        for (int i = 0; i < 9; i++) {
            assert(wt(P[i]) == 3);
            for (int j = 0; j < i; j++)
                assert(wt(P[i] & P[j]) <= 1);
            out << P[i] << (i == 8 ? '\n' : ' ');
        }
        assert(ground(P) == low(wt(ground(P))));
    }
    out.close();
}
vector<Packing> read_catalog() {
    ifstream in("classes9.txt");
    in.exceptions(ios_base::badbit | ios_base::failbit);
    vector<Packing> rows(188007);
    for (auto &P : rows) {
        for (B &x : P) {
            in >> x;
            assert(wt(x) == 3 && x <= low(19));
        }
        assert(ground(P) == low(wt(ground(P))) && connected(P, 9));
        for (int i = 0; i < 9; i++)
            for (int j = 0; j < i; j++)
                assert(wt(P[i] & P[j]) <= 1);
    }
    in >> ws;
    assert(in.eof());
    assert(is_sorted(rows.begin(), rows.end()) && adjacent_find(rows.begin(), rows.end()) == rows.end());
    return rows;
}
int main(int argc, char **argv) {
    assert(argc >= 3);
    string cmd = argv[1];
    int jobs = stoi(argv[2]);
    assert(1 <= jobs && jobs <= 64);
    if (cmd == "catalog") {
        assert(argc == 3);
        catalog(jobs);
        return 0;
    }
    auto rows = read_catalog();
    vector<int> select;
    if (cmd == "four") {
        assert(argc > 3);
        for (int a = 3; a < argc; ++a) {
            int i = stoi(argv[a]);
            assert(i >= 0 && i < int(rows.size()) && wt(ground(rows[i])) >= 13);
            select.push_back(i);
        }
    } else {
        assert(argc == 7 && cmd == "solve");
        int lo = stoi(argv[3]), hi = stoi(argv[4]), part = stoi(argv[5]), parts = stoi(argv[6]);
        assert(9 <= lo && lo <= hi && hi <= 19 && 0 <= part && part < parts && parts <= 256);
        for (int i = part; i < int(rows.size()); i += parts) {
            int n = wt(ground(rows[i]));
            if (lo <= n && n <= hi)
                select.push_back(i);
        }
    }
    assert(!select.empty() && is_sorted(select.begin(), select.end()) &&
           adjacent_find(select.begin(), select.end()) == select.end());
    vector<Result> results(rows.size());
    atomic<unsigned> next{0};
    vector<thread> team;
    for (int k = 0; k < jobs; k++)
        team.emplace_back([&] {
            for (;;) {
                unsigned j = next.fetch_add(1);
                if (j >= select.size())
                    break;
                int i = select[j];
                if (cmd == "four")
                    write_case(i, State(rows[i]), 4);
                else
                    results[i] = solve(rows[i], i);
            }
        });
    for (auto &t : team)
        t.join();
    if (cmd == "four")
        return 0;
    ofstream out("ledger.txt");
    out.exceptions(ios_base::badbit | ios_base::failbit);
    int bins[20][6]{};
    for (int i : select) {
        int n = wt(ground(rows[i]));
        auto r = results[i];
        if (r.stage < 2 || r.stage > 5) {
            cerr << "Unresolved class " << i << endl;
            return 1;
        }
        out << i << " " << n << " " << r.stage << " " << r.calls << "\n";
        bins[n][r.stage]++;
    }
    out.close();
    for (int n = 9; n <= 19; n++) {
        auto a = bins[n];
        int cnt = accumulate(a + 2, a + 6, 0);
        if (cnt)
            cout << "n " << n << " total " << cnt << " directly " << a[2] << " " << a[3] << " " << a[4]
                 << " exported " << a[5] << endl;
    }
}
