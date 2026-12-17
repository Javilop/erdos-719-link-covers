// Connected packings of triples, up to renaming the points and the members.
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <tuple>
#include <vector>
using namespace std;
using B = uint32_t;
constexpr int MAX_NODES = 7, MAX_POINTS = 2 * MAX_NODES + 3;
using Packing = array<B, MAX_NODES>;

int wt(B a) {
    return popcount(a);
}
B one(B x) {
    return x & (-x);
}
B low(int i) {
    return (B(1) << i) - 1;
}
B ground(const Packing &p) {
    B v = 0;
    for (B a : p)
        v |= a;
    return v;
}
string encode(B a) {
    string s;
    while (a) {
        s += "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"[countr_zero(a)];
        a -= one(a);
    }
    return s;
}
string name(const Packing &p) {
    string s;
    for (B a : p)
        if (a) {
            if (s.size())
                s += ' ';
            s += encode(a);
        }
    return s;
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
                expansions(old[j], m,
                           [&](const Packing &p) { G[t].push_back(Canonical(p, m).best); });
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
#include <atomic>
#include <map>
constexpr int N = MAX_POINTS;
B b(int x) {
    return 1u << x;
}
int id(B x) {
    return countr_zero(x);
}
template <class F> void each(B x, F f) {
    for (; x; x -= one(x))
        f(id(x));
}
using Neigh = array<B, N>;
struct Move {
    int i, x, v, to;
};
struct State {
    int m = 0, n = 0, s = 0;
    Packing P{};
    int d[N]{};
    Neigh edge{}, base[N]{};
    vector<Move> moves;
    vector<B> always;
    State() = default;
    State(const Packing &w, int p) : m(p), s(wt(ground(w))), P(w) {
        for (int i = 0; i < m; i++)
            each(P[i], [&](int a) {
                ++d[a];
                edge[a] |= P[i] ^ b(a);
                each(P[i] ^ b(a), [&](int u) { base[a][u] |= P[i] ^ b(a) ^ b(u); });
            });
        for (int i = 0; i < s; i++)
            for (int j = 0; j < i; j++)
                for (int k = 0; k < j; k++) {
                    B t = b(i) | b(j) | b(k);
                    int r = 0;
                    for (int a = 0; a < m; a++)
                        if (wt(t & P[a]) >= 2)
                            r++;
                    if (r >= 2)
                        always.push_back(t);
                }
        for (int i = 0; i < m; i++)
            always.push_back(P[i]);
    }
    void options(const map<Packing, int> &pool) {
        for (int i = 0; i < m; i++)
            each(P[i], [&](int a) {
                B f = P[i] ^ b(a), L = low(s + 1) ^ P[i];
                each(f, [&](int u) { L &= ~edge[u]; });
                each(L, [&](int v) {
                    Packing Q = P;
                    Q[i] = f | b(v);
                    if (!connected(Q, m))
                        return;
                    auto it = pool.find(Canonical(Q, m).best);
                    assert(it != pool.end());
                    moves.push_back({i, a, v, it->second});
                });
            });
    }
};
// Lower bounds used here are also checked directly on all links of order
// at most six by verify_small(). A seven-cycle leaves three small components on deleting sites 0,
// 2, 4.
int ted(int q) {
    return q == 6 ? 12 : 8;
}
int t_min(int q) {
    return q <= 4 ? 99 : q == 5 ? 3 : q == 6 ? 4 : 2;
}

static inline bool can(const Neigh &G, B U, B W) {
    if (wt(U) < 5 || (W & ~U))
        return false;
    B d3 = 0;
    int e = 0;
    for (B t = U; t; t -= one(t)) {
        int j = id(t), v = wt(G[j] & U);
        e += v;
        if (v >= 3)
            d3 |= b(j);
    }
    if (e < 16)
        return false;
    if (wt(U) < 7) {
        if (wt(d3) < 5 || (W & ~d3))
            return false;
        U = d3;
    }
    B free = U & ~W;
    for (B x = free;; x = (x - 1) & free) {
        B Y = x | W;
        if (wt(Y) >= 5) {
            int n = wt(Y), edges = 0;
            int de = t_min(n);
            bool ok = true;
            for (B t = Y; t; t -= one(t)) {
                B j = one(t);
                int k = wt(G[id(j)] & Y);
                if (k < de) {
                    ok = false;
                    break;
                }
                edges += k;
            }
            if (ok && edges >= 2 * ted(n)) {
                if (n < 7)
                    return true;
                // If a nonempty proper X in Y has at least |X| components
                // of order one or two outside X, no irreducible spanning
                // subgraph can exist.
                for (B A = (Y - 1) & Y; A; A = (A - 1) & Y) {
                    int t = wt(A);
                    if (t * 2 > n || t == 1)
                        continue;
                    B Z = Y ^ A;
                    int iso = 0;
                    for (B k = Z; k; k -= one(k)) {
                        B i = one(k), nb = G[id(i)] & Z;
                        if (!nb)
                            ++iso;
                        else if (nb > i && has_single_bit(nb) && (G[id(nb)] & Z) == i)
                            ++iso;
                        if (iso >= t)
                            break;
                    }
                    if (iso >= t) {
                        ok = false;
                        break;
                    }
                }
                if (ok)
                    return true;
            }
        }
        if (!x)
            break;
    }
    return false;
}

struct Tester {
    const State &g;
    int m, n;
    const vector<int> &alive;
    B av;
    Neigh C[N]{}, supp{};
    B active[N][N]{};
    Tester(const State &t, int n1, const vector<int> &a)
        : g(t), m(t.m), n(n1), alive(a), av(low(n1)) {}
    void add(B t) {
        each(t, [&](int i) { each(t ^ b(i), [&](int u) { C[i][u] |= t ^ b(i) ^ b(u); }); });
    }
    void setup() {
        for (B f : g.always)
            add(f);
        for (auto M : g.moves)
            if (alive[M.to]) {
                B points = M.v < g.s ? b(M.v) : av & ~low(g.s);
                each(points, [&](int v) {
                    B t = (g.P[M.i] ^ b(M.x)) | b(v);
                    add(t);
                    active[M.i][M.x] |= b(v);
                });
            }
    }
    struct Opt {
        B x, v;
    };
    vector<Opt> opts[N];
    bool possible() {
        for (int i = 0; i < n; i++) {
            B u = 0;
            for (int j = 0; j < n; j++)
                if (wt(C[i][j]) >= 2)
                    u |= b(j);
            if (wt(u) < 5 || (g.edge[i] & ~u))
                return false;
            int e = 0;
            each(u, [&](int j) { e += wt(C[i][j] & u); });
            if (e < 16)
                return false;
            // The true link minus the endpoints of its one packed edge has at
            // least two edges. Otherwise there are two or more small components.
            if (g.d[i] == 1) {
                B z = u & ~g.edge[i];
                int out = 0;
                each(z, [&](int j) { out += wt(C[i][j] & z); });
                if (out < 4)
                    return false;
            }
            if (wt(u) < 7) {

                B r = u;
                for (;;) {
                    B pre = r;
                    each(pre, [&](int a) {
                        if (wt(C[i][a] & r) < 3)
                            r ^= b(a);
                    });
                    if (r == pre)
                        break;
                }
                if (wt(r) < 5 || (g.edge[i] & ~r))
                    return false;
            }
        }
        return true;
    }
    bool last() {
        Neigh G[N]{};
        for (int i = 0; i < n; i++)
            G[i] = C[i];
        // Every edge has two more distinct tips available across each pair of labels.
        bool changed = true, lost = false;
        while (changed) {
            changed = false;
            for (int i = 0; i < n; i++)
                for (int j = 0; j < i; j++) {
                    B h = G[i][j];
                    if (!h)
                        continue;
                    each(h & low(j), [&](int k) {
                        B a = G[i][j] ^ b(k), d = G[i][k] ^ b(j), e = G[j][k] ^ b(i);
                        if (!a || !d || !e || wt(a | d) < 2 || wt(a | e) < 2 || wt(d | e) < 2) {
                            if (g.base[i][j] & b(k)) {
                                lost = true;
                                return;
                            }
                            G[i][j] ^= b(k);
                            G[j][i] ^= b(k);
                            G[i][k] ^= b(j);
                            G[k][i] ^= b(j);
                            G[j][k] ^= b(i);
                            G[k][j] ^= b(i);
                            changed = true;
                        }
                    });
                    if (lost)
                        return false;
                }
        }
        for (int i = 0; i < n; i++) {
            B r = 0;
            int e = 0;
            for (int j = 0; j < n; j++)
                if (G[i][j]) {
                    r |= b(j);
                    e += wt(G[i][j]);
                }
            if (wt(r) < 5 || e < 16)
                return false;
            int h = 2 * g.d[i];
            if (h > wt(r))
                return false;
            if (wt(r) < 7) {
                B u = r;
                for (;;) {
                    B pre = u;
                    each(pre, [&](int a) {
                        if (wt(G[i][a] & u) < 3)
                            u ^= b(a);
                    });
                    if (u == pre)
                        break;
                }
                if (wt(u) < 5 || (g.edge[i] & ~u))
                    return false;
            }
            supp[i] = r;
        }
        for (int i = 0; i < n; ++i)
            if (!can(G[i], supp[i], g.edge[i]))
                return false;
        return true;
    }
    bool rec(B rows) {
        if (!rows)
            return last();
        B choices = 0;
        // Find a not yet decided row with few feasible settings.
        int row = -1;
        vector<int> left;
        int size = 99;
        while (rows ^ choices) {
            int i = id(rows ^ choices);
            choices |= b(i);
            if (opts[i].empty())
                continue;
            vector<int> todo;
            for (unsigned j = 0; j < opts[i].size() && int(todo.size()) < size; j++) {
                adjust(i, j);
                if (possible())
                    todo.push_back(j);
                adjust(i, j);
            }
            if (todo.empty())
                return false;
            if (int(todo.size()) < size) {
                row = i;
                size = int(todo.size());
                left = todo;
            }
            if (size == 1)
                break;
        }
        if (row < 0)
            return last();
        for (int j : left) {
            adjust(row, j);
            bool ok = rec(rows ^ b(row));
            adjust(row, j);
            if (ok)
                return true;
        }
        return false;
    }
    void adjust(int i, int j) {
        Opt a = opts[i][j];
        each(g.P[i] & ~a.x, [&](int x) {
            B f = g.P[i] ^ b(x);
            int u = id(f), v = id(f ^ b(u));
            B z = active[i][x] & ~a.v;
            C[u][v] ^= z;
            C[v][u] ^= z;
            each(z, [&](int h) {
                C[u][h] ^= b(v);
                C[h][u] ^= b(v);
                C[v][h] ^= b(u);
                C[h][v] ^= b(u);
            });
        });
    }
    bool orient() {
        B rows = 0;
        for (int i = 0; i < m; i++) {
            B f = 0, allpt = 0;
            each(g.P[i], [&](int x) {
                if (active[i][x]) {
                    f |= b(x);
                    allpt |= active[i][x];
                }
            });
            if (wt(f) < 2 || wt(allpt) < 2)
                continue;
            rows |= b(i);
            each(f, [&](int x) { opts[i].push_back({b(x), 0}); });
            each(allpt, [&](int u) {
                int c = 0;
                each(f, [&](int x) { c += bool(active[i][x] & b(u)); });
                if (c >= 2)
                    opts[i].push_back({0, b(u)});
            });
        }
        return possible() && rec(rows);
    }
};

// Direct enumeration of labelled graphs. For a proposed matching, pay its
// own edges and at most the same number of vertices for all remaining
// incident edges. Graphs with isolated vertices need not be tested.
void verify_small() {
    for (int n = 2; n <= 6; n++) {
        vector<B> all;
        for (int j = 0; j < n; j++)
            for (int i = 0; i < j; i++)
                all.push_back(b(i) | b(j));
        for (B z = 1; z < b(all.size()); z++) {
            Neigh g{};
            int delta = n;
            each(z, [&](int i) {
                B a = all[i];
                each(a, [&](int j) { g[j] |= a ^ b(j); });
            });
            for (int i = 0; i < n; i++)
                delta = min(delta, wt(g[i]));
            if (!delta || (n >= 5 && delta >= t_min(n) && wt(z) >= ted(n)))
                continue;
            bool ok = false;
            for (B a = z; a && !ok; a = (a - 1) & z) {
                if (2 * wt(a) > n)
                    continue;
                B u = 0;
                each(a, [&](int i) { u |= all[i]; });
                if (wt(u) != 2 * wt(a))
                    continue;
                for (B x = 0; x < b(n) && !ok; x++)
                    if (wt(x) <= wt(a)) {
                        ok = true;
                        each(z ^ a, [&](int i) {
                            if ((all[i] & u) && !(all[i] & x))
                                ok = false;
                        });
                    }
            }
            assert(ok);
        }
    }
}
int main(int argc, char **argv) {
    assert(argc == 3);
    int cpus = stoi(argv[1]);
    assert(cpus >= 1 && cpus <= 64);
    ofstream out(argv[2]);
    out.exceptions(ios_base::badbit | ios_base::failbit);
    verify_small();
    Packing first{};
    first[0] = 7;
    vector<Packing> V{first};
    const int totals[] = {0, 1, 1, 3, 10, 37, 209, 1513};
    long long count = 0;
    for (int m = 2; m <= 7; m++) {
        V = grow(V, m, cpus);
        assert(V.size() == size_t(totals[m]));
        if (m < 5)
            continue;
        map<Packing, int> pool;
        vector<State> S;
        for (unsigned i = 0; i < V.size(); i++) {
            assert(Canonical(V[i], m).best == V[i]);
            pool[V[i]] = i;
            S.emplace_back(V[i], m);
        }
        for (auto &g : S)
            g.options(pool);
        for (int n = 11; n <= 2 * m + 1; n++) {
            int sz = V.size();
            vector<int> alive(sz), next(sz), level(sz);
            for (int i = 0; i < sz; i++)
                alive[i] = S[i].s <= n;
            cout << "p=" << m << " n=" << n << " remaining "
                 << accumulate(alive.begin(), alive.end(), 0);
            for (int j = 1;; j++) {
                vector<thread> w;
                atomic<int> j0{0};
                for (int k = 0; k < cpus; k++)
                    w.emplace_back([&] {
                        for (;;) {
                            int i = j0.fetch_add(1);
                            if (i >= sz)
                                break;
                            if (alive[i]) {
                                Tester test(S[i], n, alive);
                                test.setup();
                                next[i] = test.orient();
                                if (!next[i])
                                    level[i] = j;
                            }
                        }
                    });
                for (auto &thr : w)
                    thr.join();
                assert(next != alive);
                int cnt = accumulate(next.begin(), next.end(), 0);
                cout << " " << cnt << flush;
                if (!cnt)
                    break;
                alive = next;
            }
            cout << endl;
            for (int i = 0; i < sz; i++)
                if (S[i].s <= n) {
                    assert(level[i] > 0);
                    out << m << " " << n << " " << level[i] << " " << name(V[i]) << "\n";
                    count++;
                }
        }
    }
    out.close();
    cout << "All " << count << " levels certified." << endl;
}
