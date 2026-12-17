// Finite part of the proof for arbitrary triple families on at most 10 points.
// Reads the integer prices Y3.dat ... Y9.dat from the working directory.
// Build with clang++/g++ -O3 -std=c++20 -pthread diez.cpp -o diez.
// Exit on any unmet proof obligation, regardless of NDEBUG.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>
using namespace std;
void fail(int line) {
    cerr << "check failed on line " << line << '\n';
    exit(1);
}
#define require(b)                                                                                 \
    do {                                                                                           \
        if (!(b))                                                                                  \
            fail(__LINE__);                                                                        \
    } while (false)
using M = unsigned;
using V = vector<int>;
using Key = pair<int, int>;
int bits(M x) {
    return popcount(x);
}
M first(M x) {
    return x & (-x);
}
M single(int v) {
    return 1u << v;
}
int id(M x) {
    return countr_zero(x);
}
struct Graph {
    int n, lo, hi;
    M universe;
    array<M, 12> adj{};
    V deg;
    unsigned long long tested = 0;
    Graph(int n, int lo, int hi) : n(n), lo(lo), hi(hi), universe(single(n) - 1), deg(n) {}
    // Nondecreasing degrees. Among still unprocessed vertices of equal degree
    // and identical previous columns put the neighbors of the current row first.
    template <class Func> void all(Func &f, int i = 0, int total = 0) {
        if (i == n) {
            if (!(total & 1))
                rows(f, 0);
            return;
        }
        for (deg[i] = (i ? deg[i - 1] : lo); deg[i] <= hi; deg[i]++)
            all(f, i + 1, total + deg[i]);
    }
    template <class Func> void rows(Func &f, int i) {
        if (i == n) {
            tested++;
            f(*this);
            return;
        }
        int k = deg[i] - bits(adj[i]);
        if (k < 0 || k >= n - i)
            return;
        cols(f, i, i + 1, k, false);
    }
    template <class Func> void cols(Func &f, int i, int j, int k, bool prev) {
        if (k == 0) {
            rows(f, i + 1);
            return;
        }
        if (n - j < k)
            return;
        if (bits(adj[j]) < deg[j] &&
            (j == i + 1 || prev || deg[j - 1] != deg[j] || adj[j - 1] != adj[j])) {
            adj[i] |= single(j);
            adj[j] |= single(i);
            cols(f, i, j + 1, k - 1, true);
            adj[i] ^= single(j);
            adj[j] ^= single(i);
        }
        cols(f, i, j + 1, k, false);
    }
    // Maximum size of a matching induced on the mask, capped in the caller.
    int match(M s) const {
        if (bits(s) < 2)
            return 0;
        M v = first(s);
        s -= v;
        int b = match(s);
        for (M a = adj[id(v)] & s; a; a -= first(a))
            b = max(b, 1 + match(s ^ first(a)));
        return b;
    }
    // Returns true only if no elementary matching reduction has been found.
    bool hard() const {
        for (M X = 1; X < universe; X++) {
            int k = bits(X);
            if (2 * k > n)
                continue;
            M A = universe ^ X, F = X;
            for (M a = A; a; a -= first(a)) {
                M v = first(a), U = adj[id(v)] & A;
                if (!U)
                    F |= v;
                else if (v < U && has_single_bit(U) && (adj[id(U)] & A) == v)
                    k--;
            }
            if (k <= 0 || (bits(F) >= 2 * k && match(F) >= k))
                return false;
        }
        return true;
    }
    int cut_cover() const {
        int best = n * n;
        for (M A = 0; A < single(n - 1); A++) {
            int c = 0;
            for (int i = 0; i < n; i++)
                c += bits(adj[i] & ((A & single(i)) ? A : universe ^ A));
            best = min(best, c / 2);
        }
        return best;
    }
    int edges() const {
        int e = 0;
        for (int a : deg)
            e += a;
        return e / 2;
    }
};
// Labelled graphs on seven sites, with isolated sites added as needed.
constexpr int L = 1044, J = 1 << 21;
using Price = array<int, L + 1>;
using Mark = bitset<L + 1>;
int orb[J], rep[L + 1], nclass = 0;
array<Price, 10> Y;
array<Price, 10> minimum;
Mark incident[10], special[3], valid9;
V matchings[4];
int order(int i, int j) {
    if (j < i)
        swap(i, j);
    return j * (j - 1) / 2 + i;
}
int matching_number(int g) {
    for (int i = 3; i >= 1; i--)
        for (int a : matchings[i])
            if (!(a & ~g))
                return i;
    return 0;
}
Price val, part[4], support[4], num[4];
void floor_table() {
    for (int g = 1; g < J; g++)
        if (bits(g) <= 3) {
            M u = 0;
            for (int i = 0; i < 7; i++)
                for (int j = 0; j < i; j++)
                    if (g & single(order(i, j)))
                        u |= single(i) | single(j);
            if (bits(u) == 2 * bits(g))
                matchings[bits(g)].push_back(g);
        }
    require(matchings[1].size() == 21 && matchings[2].size() == 105 && matchings[3].size() == 105);
    for (int g = 0; g < J; g++)
        if (!orb[g]) {
            int h = ++nclass;
            require(h <= L);
            rep[h] = g;
            V P(7);
            iota(P.begin(), P.end(), 0);
            do {
                int mask = 0;
                for (int i = 0; i < 7; i++)
                    for (int j = 0; j < i; j++)
                        if (g & single(order(i, j)))
                            mask |= single(order(P[i], P[j]));
                require(!orb[mask] || orb[mask] == h);
                orb[mask] = h;
            } while (next_permutation(P.begin(), P.end()));
        }
    require(nclass == L);
    for (int h = 1; h <= L; h++) {
        int g = rep[h];
        for (int u = 2; u <= 3; u++) {
            int mask = 0;
            for (int a : matchings[u])
                if (!(a & ~g)) {
                    mask |= a;
                    num[u][h]++;
                }
            support[u][h] = orb[mask];
        }
        int x = matching_number(g), b = x, c = x;
        for (int a : matchings[3]) {
            b = min(b, matching_number(g & ~a));
            for (int f : matchings[3])
                c = min(c, matching_number(g & ~(a | f)));
        }
        val[h] = 100 * x + 10 * b + c;
        part[1][h] = x;
        part[2][h] = b;
        part[3][h] = c;
    }
    for (int p = 3; p <= 9; p++) {
        ifstream in("Y" + to_string(p) + ".dat");
        require(bool(in));
        if (p <= 6) {
            Y[p].fill(-999999);
            for (int j = 0; j < 12; j++) {
                int t, w;
                require((in >> t >> w) && 0 < t && t < 334 && w >= -100000 && w <= 100000);
                for (int i = 1; i <= L; i++)
                    if (val[i] == t)
                        Y[p][i] = w;
            }
        } else {
            for (int i = 0; i <= L; i++)
                require((in >> Y[p][i]) && Y[p][i] >= -100000 && Y[p][i] <= 100000);
        }
        string junk;
        require(!(in >> junk));
        minimum[p].fill(200000000);
    }
    cout << "graphs on seven sites " << nclass << endl;
}
int after_removal(const Graph &g, M removed) {
    V v;
    for (int u = 0; u < g.n; u++)
        if (!(removed & single(u)))
            v.push_back(u);
    require(v.size() <= 7);
    int a = 0;
    for (int i = 0; i < v.size(); i++)
        for (int j = 0; j < i; j++)
            if (g.adj[v[i]] & single(v[j]))
                a |= single(order(i, j));
    return orb[a];
}
// Saving vs. all internal pairs of a balanced cut on 10 points.
// At most two mutually compatible triples incident at the pivot may stay uncovered.
bool saves_two(const Graph &g) {
    for (M a = 0; a <= g.universe; a++) {
        int count = 0;
        M spare = 0;
        for (M b = a; b; b -= first(b)) {
            M t = g.adj[id(b)] & ~a;
            if (!t)
                count++;
            if (has_single_bit(t))
                spare |= t;
        }
        for (int r = 0; r <= 9 - g.n; r++) {
            int dx = bits(a) + r - 4;
            if (r + count + min(2, bits(spare)) - dx * dx >= 2)
                return true;
        }
    }
    return false;
}
int emin[10], delta[10];
void possible_links(int q) {
    // Check without removing any degree-one vertex a priori.
    Graph enumG(q, 1, q - 1);
    long long kept = 0, kept9 = 0;
    emin[q] = 100;
    delta[q] = 100;
    auto f = [&](const Graph &g) {
        if (!g.hard())
            return;
        kept++;
        require(q >= 5);
        emin[q] = min(emin[q], g.edges());
        delta[q] = min(delta[q], g.deg[0]);
        bool q9 = (q >= 8 && !saves_two(g));
        kept9 += q9;
        int t[10] = {};
        for (int j = 0; j < q; j++)
            for (int k = 0; k < j; k++)
                if (g.adj[j] & single(k)) {
                    int h = after_removal(g, single(j) | single(k));
                    incident[q].set(h);
                    require(part[1][h] + part[2][h] >= 2 && part[1][h] >= 1 && part[2][h] >= 1);
                    if (q >= 6)
                        require(part[1][h] >= 2);
                    for (int p = 3; p <= 8; p++) {
                        require(Y[p][h] != -999999);
                        t[p] += Y[p][h];
                    }
                    if (q9) {
                        require(part[1][h] == 3);
                        int c = support[3][h];
                        valid9.set(c);
                        t[9] += Y[9][c];
                    }
                }
        for (int p = 3; p <= (q9 ? 9 : 8); p++)
            minimum[p][q] = min(minimum[p][q], t[p]);
        if (q == 7)
            special[0].set(after_removal(g, 0));
        if (q == 7 || q == 8)
            for (int j = 0; j < q; j++)
                special[q - 6].set(after_removal(g, single(j)));
    };
    enumG.all(f);
    if (q >= 5)
        require(kept > 0);
    cout << "links " << q << " tested " << enumG.tested << " retained " << kept << " rank9 "
         << kept9 << " types " << incident[q].count() << endl;
}
// If the estimates on a shadow are insufficient it must contain three
// distinguished vertices with the indicated links on the seven remaining sites.
bool exceptional(int p, const Graph &g) {
    if (g.n != 10 || p < 7 || p > 8)
        return false;
    // A 7-neighbor vertex x with two nonneighbors y,z.
    // For a missing triangle all three rows are A. For a missing path xyz,
    // its center gives A and each endpoint gives B (degree 7) or C (8).
    for (int i = 0; i < 10; i++)
        if (g.deg[i] == 7) {
            M z = g.universe ^ (g.adj[i] | single(i));
            int a = id(z), b = id(z & (z - 1));
            int low = min(g.deg[a], g.deg[b]), hi = max(g.deg[a], g.deg[b]);
            if (!(g.adj[a] & single(b))) {
                if (low == 7 && hi == 7)
                    return true; // AAA
            } else if (low == 7 && hi == 8)
                return true; // ABC
            else if (p == 7 && low == 7 && hi == 7)
                return true; // ABB
        }
    return false;
}
void all_shadows(int n) {
    Graph gen(n, 5, n - 1);
    map<V, int> values;
    int extras[10] = {};
    auto f = [&](const Graph &h) {
        for (int i = 0; i < n; i++) {
            M A = h.adj[i];
            int u = 0;
            for (M a = A; a; a -= first(a)) {
                int t = bits(h.adj[id(a)] & A);
                if (t < delta[h.deg[i]])
                    return;
                u += t;
            }
            if (u < 2 * emin[h.deg[i]])
                return;
        }
        int c = h.cut_cover();
        for (int p = 3; p <= 9 && 2 * p < c; p++) {
            int total = 0;
            for (int q : h.deg) {
                require(p < 8 || q >= 6);
                require(p < 9 || q >= 8);
                require(minimum[p][q] < 200000000);
                total += minimum[p][q];
            }
            if (total <= 0) {
                require(exceptional(p, h));
                extras[p]++;
            }
        }
        values[h.deg] = max(values[h.deg], c);
    };
    gen.all(f);
    cout << "shadows " << n << " tested " << gen.tested << " sequences " << values.size()
         << " path or triangle " << extras[7] << " " << extras[8] << endl;
}
void local() {
    floor_table();
    for (int q = 2; q <= 9; q++)
        possible_links(q);
    for (int p = 3; p <= 9; p++) {
        cout << "minimum p=" << p;
        for (int q = p == 9 ? 8 : 5; q <= 9; q++)
            cout << " " << minimum[p][q];
        cout << endl;
    }
    for (int n = 6; n <= 10; n++)
        all_shadows(n);
}

// Collections of the 105 matchings of a given size on seven sites.
using Wide = __uint128_t;
constexpr Wide ALL = (Wide(1) << 105) - 1;
int card(Wide a) {
    return popcount(uint64_t(a)) + popcount(uint64_t(a >> 64));
}
int low(Wide a) {
    return uint64_t(a) ? countr_zero(uint64_t(a)) : 64 + countr_zero(uint64_t(a >> 64));
}
struct Family {
    int size;
    vector<Wide> F;
    array<Mark, L + 1> below{};
    void prepare(int k) {
        size = k;
        F.assign(J, 0);
        // Enumerate the supergraphs of each matching, not the subgraphs of each graph.
        for (int a = 0; a < 105; a++) {
            int e = matchings[k][a], other = (J - 1) ^ e;
            for (int b = other;; b = (b - 1) & other) {
                F[e | b] |= Wide(1) << a;
                if (b == 0)
                    break;
            }
        }
        for (int i = 1; i <= L; i++) {
            require(num[k][i] == card(F[rep[i]]));
            for (int b = rep[i]; b; b = (b - 1) & rep[i])
                below[i].set(orb[b]);
        }
    }
    // Collect all possible supports of third rows whose every matching is in z.
    // If an extra matching lies in the union, any valid support omits
    // at least one of its edges. Delete that edge and repeat.
    void collect(Wide z, Mark &out) const {
        if (!z)
            return;
        M edges = 0;
        for (Wide a = z; a; a &= a - 1)
            edges |= matchings[size][low(a)];
        auto &m = below[orb[edges]];
        if ((m & ~out).none())
            return;
        Wide extra = F[edges] & ~z;
        if (!extra) {
            out |= m;
            return;
        }
        for (M a = matchings[size][low(extra)]; a; a -= first(a))
            collect(z & F[edges ^ first(a)], out);
    }
};
Family types2, types3;
struct Placed {
    Wide M;
    int key;
};
vector<Placed> secondRow;
struct Outcome {
    Mark two, three;
};
vector<Outcome> pair33[L + 1];
int max23[L + 1][L + 1];
Wide compatible[4][4][105];
void build_tables(int threads) {
    types2.prepare(2);
    types3.prepare(3);
    for (int u : {2, 3})
        for (int v : {2, 3})
            for (int j = 0; j < 105; j++)
                for (int k = 0; k < 105; k++)
                    if (!(matchings[u][j] & matchings[v][k]))
                        compatible[u][v][j] |= Wide(1) << k;
    Mark use2, use3;
    for (int q = 5; q <= 9; q++)
        for (int x = 1; x <= L; x++)
            if (incident[q][x]) {
                if (num[2][x])
                    use2.set(support[2][x]);
                if (num[3][x])
                    use3.set(support[3][x]);
            }
    for (auto &m : special)
        for (int i = 1; i <= L; i++)
            if (m[i]) {
                require(num[3][i]);
                use3.set(support[3][i]);
                use2.set(support[2][i]);
            }
    require((valid9 & ~use3).none());
    vector<pair<int, int>> jobs;
    for (int i = 1; i <= L; i++) {
        if (use3[i]) {
            jobs.emplace_back(3, i);
            pair33[i].resize(L + 1);
        }
        if (use2[i])
            jobs.emplace_back(2, i);
    }
    for (int g = 0; g < J; g++)
        if (use3[orb[g]])
            secondRow.push_back({types3.F[g], orb[g]});
    cout << "matching supports " << use2.count() << " " << use3.count() << " labelled "
         << secondRow.size() << endl;
    atomic<int> cursor = 0;
    auto worker = [&]() {
        for (;;) {
            int pos = cursor.fetch_add(1);
            if (pos >= int(jobs.size()))
                return;
            auto [u, i] = jobs[pos];
            Wide f = (u == 2 ? types2 : types3).F[rep[i]];
            // For a fixed 3-matching on row 2, tabulate forbidden row-3 matchings.
            Wide forbidden[4][105]{};
            for (int j = 0; j < 105; j++)
                for (int v = 2; v <= u; v++) {
                    Wide ok = 0;
                    for (Wide b = f & compatible[3][u][j]; b; b &= b - 1)
                        ok |= compatible[u][v][low(b)];
                    forbidden[v][j] = ALL ^ (ok & compatible[3][v][j]);
                }
            for (const auto &item : secondRow) {
                int h = item.key;
                if (u == 3 && h < i)
                    continue;
                Wide z = ALL, w = u == 3 ? ALL : 0;
                for (Wide a = item.M; a && (z | w); a &= a - 1) {
                    z &= forbidden[2][low(a)];
                    if (u == 3)
                        w &= forbidden[3][low(a)];
                }
                if (u == 2) {
                    if (z)
                        max23[i][h] = max(max23[i][h], card(z));
                } else {
                    if (z)
                        types2.collect(z, pair33[i][h].two);
                    if (w)
                        types3.collect(w, pair33[i][h].three);
                }
            }
        }
    };
    vector<thread> V;
    for (int k = 0; k < threads; k++)
        V.emplace_back(worker);
    for (auto &w : V)
        w.join();
}
bool one_order(int p, int a, int b, int c) {
    if (part[1][a] + part[2][b] + part[3][c] >= p)
        return true;
    if (p == 7 && num[2][a] && num[3][b])
        return num[2][c] > max23[support[2][a]][support[3][b]];
    if (p < 8 || !num[3][a] || !num[3][b])
        return false;
    int i = support[3][a], j = support[3][b];
    if (i > j)
        swap(i, j);
    const auto &d = pair33[i].at(j);
    if (p == 8)
        return num[2][c] && !d.two.test(support[2][c]);
    return num[3][c] && !d.three.test(support[3][c]);
}
bool always(int p, int a, int b, int c) {
    return one_order(p, a, b, c) || one_order(p, a, c, b) || one_order(p, b, a, c) ||
           one_order(p, b, c, a) || one_order(p, c, a, b) || one_order(p, c, b, a);
}
V keys(const Mark &m) {
    V k;
    for (int a = 1; a <= L; a++)
        if (m[a])
            k.push_back(a);
    return k;
}
void verify() {
    for (int p = 3; p <= 9; p++) {
        Mark D;
        if (p == 9)
            D = valid9;
        else
            for (int q = p == 8 ? 6 : 5; q <= 9; q++)
                D |= incident[q];
        if (p <= 6) {
            set<int> seen;
            for (int a : keys(D))
                if (!seen.insert(val[a]).second)
                    D.reset(a);
        }
        V t = keys(D);
        unsigned tested = 0;
        for (int a : t)
            for (int b : t)
                if (b >= a)
                    for (int c : t)
                        if (c >= b && Y[p][a] + Y[p][b] + Y[p][c] > 0) {
                            tested++;
                            if (!always(p, a, b, c)) {
                                cerr << "positive triple fails at " << p << " " << a << " " << b
                                     << " " << c << endl;
                                require(false);
                            }
                        }
        cout << "positive sums " << p << " classes " << t.size() << " checked " << tested << endl;
    }
    V A = keys(special[0]), B = keys(special[1]), C = keys(special[2]);
    for (int a : A) {
        for (int b : A)
            for (int c : A)
                require(always(9, a, b, c));
        for (int b : B)
            for (int c : B)
                require(always(8, a, b, c));
        for (int b : B)
            for (int c : C)
                require(always(9, a, b, c));
    }
    cout << "special sizes " << A.size() << " " << B.size() << " " << C.size() << endl;
}
int main(int argc, char **argv) {
    int threads = argc == 1 ? 4 : stoi(argv[1]);
    require(threads >= 1 && threads <= 64);
    local();
    build_tables(threads);
    verify();
    cout << "All finite checks passed." << endl;
    return 0;
}
