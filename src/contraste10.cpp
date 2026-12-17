// Independent verification. Needs graph6 lists prepared by audita10.py.
// Independent of diez.cpp. The only common input is the proposed
// price vector for each of the seven inequalities.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <utility>
#include <vector>
using namespace std;
void test(bool ok, int line) {
    if (!ok) {
        cerr << "verification failure " << line << '\n';
        exit(1);
    }
}
#define check(x) test(bool(x), __LINE__)
using V = vector<int>;
using u = uint32_t;
using Points = array<unsigned, 10>;
using Ids = bitset<1045>;
const int NN = (1 << 21);
int power(int i) {
    return 1 << i;
}
int enc(int a, int b) {
    int m = max(a, b);
    return power((m * m - m) / 2 + min(a, b));
}
Points decode(int n, const string &line) {
    check(line.size() == 1 + ((n * n - n) / 2 + 5) / 6 && line[0] == 63 + n);
    Points v{};
    int j = 0;
    for (int y = 1; y < n; y++)
        for (int x = 0; x < y; x++) {
            int t = line[1 + j / 6] - 63;
            check(t >= 0 && t < 64);
            if ((t << (j % 6)) & 32)
                v[x] += power(y), v[y] += power(x);
            j++;
        }
    return v;
}
int compressed(V values, const Points &g) {
    int result = 0;
    for (int i = 0; i < values.size(); i++)
        for (int j = 0; j < i; j++)
            if (g[values[i]] & power(values[j]))
                result += enc(i, j);
    return result;
}
int catalog[NN], key[1045], bins[1045], robust[1045][3], weight[10][1045], supt[4][1045];
V pairing[4], masks[1045];
int ednum[21][2];
void enumerate(V v, u pairs, int len) {
    pairing[len].push_back(pairs);
    if (len == 3 || v.size() < 2)
        return;
    int t = v[0];
    for (int i = 0; i + 1 < v.size(); i++) {
        t = v[i];
        V r(v.begin() + i + 1, v.end());
        for (int j = 0; j < r.size(); j++) {
            V w = r;
            int y = w[j];
            w.erase(w.begin() + j);
            enumerate(w, pairs + enc(t, y), len + 1);
        }
    }
}
int pack[NN];
int sizeM(int a) {
    if (!a)
        return 0;
    int &ans = pack[a];
    if (ans != 0)
        return ans;
    int e = countr_zero(u(a));
    int x = ednum[e][0], y = ednum[e][1];
    int b = a;
    for (int i = 0; i < 7; i++) {
        if (i != x)
            b &= ~enc(i, x);
        if (i != y)
            b &= ~enc(i, y);
    }
    return ans = max(1 + sizeM(b), sizeM(a - power(e)));
}
void make_types() {
    ifstream gen("audpath/all7");
    string line;
    vector<V> table;
    while (gen >> line) {
        Points g = decode(7, line);
        V v = {0, 1, 2, 3, 4, 5, 6}, C;
        do {
            C.push_back(compressed(v, g));
        } while (next_permutation(v.begin(), v.end()));
        sort(C.begin(), C.end());
        C.erase(unique(C.begin(), C.end()), C.end());
        table.push_back(std::move(C));
    }
    sort(table.begin(), table.end());
    check(table.size() == 1044);
    for (int i = 1; i <= 1044; i++) {
        masks[i] = std::move(table[i - 1]);
        key[i] = masks[i][0];
        for (int m : masks[i]) {
            check(!catalog[m]);
            catalog[m] = i;
        }
    }
    for (int id : catalog)
        check(id);
    enumerate({0, 1, 2, 3, 4, 5, 6}, 0, 0);
    for (int i = 1; i <= 3; i++) {
        sort(pairing[i].begin(), pairing[i].end(), greater<int>());
        check(pairing[i].size() == (i == 1 ? 21 : 105));
        check(adjacent_find(pairing[i].begin(), pairing[i].end()) == pairing[i].end());
    }
    for (int i = 0; i < 7; i++)
        for (int j = i + 1; j < 7; j++) {
            int e = countr_zero(u(enc(i, j)));
            ednum[e][0] = i;
            ednum[e][1] = j;
        }
    for (int i = 1; i <= 1044; i++) {
        for (int k = 2; k <= 3; k++) {
            int g = 0;
            for (int e : pairing[k])
                if ((key[i] & e) == e)
                    g |= e;
            supt[k][i] = catalog[g];
        }
        int x = sizeM(key[i]), y = x, z = x;
        for (int a : pairing[3]) {
            y = min(y, sizeM(key[i] & ~a));
            for (int b : pairing[3])
                z = min(z, sizeM(key[i] & ~(a | b)));
        }
        robust[i][0] = x;
        robust[i][1] = y;
        robust[i][2] = z;
        bins[i] = x * 100 + y * 10 + z;
    }
    for (int p = 3; p <= 9; p++) {
        ifstream f("Y" + to_string(p) + ".dat");
        check(f);
        if (p <= 6) {
            for (int i = 1; i <= 1044; i++)
                weight[p][i] = -999999;
            set<int> T;
            for (int j = 0; j < 12; j++) {
                int token, score;
                check(f >> token >> score);
                check(T.insert(token).second);
                check(-100000 <= score && score <= 100000);
                for (int i = 1; i <= 1044; i++)
                    if (bins[i] == token)
                        weight[p][i] = score;
            }
        } else {
            for (int i = 0; i <= 1044; i++) {
                check(f >> weight[p][i]);
                check(-100000 <= weight[p][i] && weight[p][i] <= 100000);
            }
        }
        string end;
        check(!(f >> end));
    }
    cout << "independent orbits " << table.size() << endl;
}
// Direct test of the original reduction: given the supports of a matching,
// is there a vertex cover for its incident edges apart from matching edges?
// Enumerate all possible matching sizes and their actual
// edge sets, then branch on each uncovered edge.
bool tiny_cover(Points g, unsigned S, int budget) {
    if (budget < 0)
        return false;
    while (S) {
        int i = countr_zero(S);
        S &= S - 1;
        if (g[i]) {
            if (!budget)
                return false;
            int j = countr_zero(g[i]);
            for (int a : {i, j}) {
                Points h = g;
                h[a] = 0;
                for (int y = 0; y < 10; y++)
                    h[y] &= ~power(a);
                if (tiny_cover(h, S | power(i), budget - 1))
                    return true;
            }
            return false;
        }
    }
    return true;
}
bool reduce(int n, const Points &a, u avail, Points &m, int len, int stop) {
    if (len == stop) {
        Points checkG{};
        unsigned active = 0;
        for (int i = 0; i < n; i++)
            if (m[i]) {
                checkG[i] = a[i] ^ m[i];
                active |= power(i);
            }
        for (int i = 0; i < n; i++)
            if (!m[i])
                checkG[i] = a[i] & active;
        return tiny_cover(checkG, power(n) - 1, len);
    }
    while (popcount(avail) >= 2 * (stop - len)) {
        int i = countr_zero(avail);
        avail -= power(i);
        for (u ns = a[i] & avail; ns; ns = ns & (ns - 1)) {
            int j = countr_zero(ns);
            m[i] = power(j);
            m[j] = power(i);
            bool good = reduce(n, a, avail - power(j), m, len + 1, stop);
            m[i] = m[j] = 0;
            if (good)
                return true;
        }
    }
    return false;
}
bool no_reduction(int n, const Points &g) {
    Points m{};
    for (int t = n / 2; t > 0; t--)
        if (reduce(n, g, power(n) - 1, m, 0, t))
            return false;
    return true;
}
// Pay every internal pair of a 9-point graph, then at most the remaining
// budget in spokes on one side of the partition. Test all such purchases.
bool inexpensive(const Points &g) {
    for (int s = 0; s < 512; s++) {
        int a = popcount(u(s)), b = 9 - a, c = (a * a - a + b * b - b) / 2;
        if (c > 18)
            continue;
        for (int paid = s;; paid = (paid - 1) & s) {
            if (c + popcount(u(paid)) <= 18) {
                u seen = 0;
                bool ok = true;
                for (u r = s ^ paid; r; r &= r - 1) {
                    u t = g[countr_zero(r)] & ~s;
                    if (popcount(t) > 1 || (seen & t) || popcount(t | seen) > 2) {
                        ok = false;
                        break;
                    }
                    seen |= t;
                }
                if (ok)
                    return true;
            }
            if (!paid)
                break;
        }
    }
    return false;
}
int mine[10], minlama[10], floorY[10][10];
Ids from_q[10], special[3], allowed;
void readlinks(int n, int threads) {
    static const int sizes[] = {0, 0, 1, 2, 7, 23, 122, 888, 11302, 262322};
    static const int totals[] = {0, 0, 0, 0, 0, 3, 4, 109, 406, 87252};
    ifstream src("audpath/l" + to_string(n));
    vector<Points> input;
    string line;
    while (src >> line)
        input.push_back(decode(n, line));
    check(input.size() == sizes[n]);
    atomic<int> cursor = 0;
    vector<int> h(input.size());
    vector<thread> T;
    for (int k = 0; k < threads; k++)
        T.emplace_back([&] {
            for (;;) {
                int i = cursor.fetch_add(1);
                if (i >= input.size())
                    return;
                if (!no_reduction(n, input[i]))
                    continue;
                h[i] = (n >= 8 && !inexpensive(input[i])) ? 2 : 1;
            }
        });
    for (auto &t : T)
        t.join();
    mine[n] = 100;
    minlama[n] = 100;
    int kept = 0, priced = 0;
    for (int p = 3; p <= 9; p++)
        floorY[p][n] = 10000000;
    for (int c = 0; c < input.size(); c++)
        if (h[c]) {
            auto &g = input[c];
            kept++;
            int d = 0;
            V end(10);
            priced += (h[c] == 2);
            auto erase = [&](int i, int j) {
                V v;
                for (int u = 0; u < n; u++)
                    if (u != i && u != j)
                        v.push_back(u);
                check(v.size() <= 7);
                return catalog[compressed(v, g)];
            };
            for (int i = 0; i < n; i++) {
                if (n == 7 || n == 8)
                    special[n - 6].set(erase(i, i));
                minlama[n] = min(minlama[n], popcount(g[i]));
                for (int j = 0; j < i; j++)
                    if (g[i] & power(j)) {
                        d++;
                        int k = erase(i, j);
                        from_q[n].set(k);
                        check(robust[k][0] >= 1 && robust[k][1] >= 1);
                        if (n >= 6)
                            check(robust[k][0] >= 2);
                        for (int p = 3; p <= 8; p++) {
                            check(weight[p][k] != -999999);
                            end[p] += weight[p][k];
                        }
                        if (h[c] == 2) {
                            check(robust[k][0] == 3);
                            int a = supt[3][k];
                            allowed.set(a);
                            end[9] += weight[9][a];
                        }
                    }
            }
            if (n == 7)
                special[0].set(erase(-1, -1));
            mine[n] = min(mine[n], d);
            for (int p = 3; p <= (h[c] == 2 ? 9 : 8); p++)
                floorY[p][n] = min(floorY[p][n], end[p]);
        }
    check(kept == totals[n]);
    cout << "geng links " << n << " tested " << input.size() << " retained " << kept << " rank9 "
         << priced << " types " << from_q[n].count() << endl;
}
void readshadows(int n) {
    static const int sizes[] = {0, 0, 0, 0, 0, 0, 1, 4, 46, 1165, 108376};
    ifstream src("audpath/s" + to_string(n));
    string g;
    int total = 0;
    set<V> profiles;
    int exceptional[10]{};
    while (src >> g) {
        total++;
        Points v = decode(n, g);
        V deg;
        bool bad = false;
        for (int i = 0; i < n; i++) {
            int q = popcount(v[i]);
            deg.push_back(q);
            int twice = 0;
            for (int j = 0; j < n; j++)
                if (v[i] & power(j)) {
                    int dx = popcount(v[j] & v[i]);
                    if (dx < minlama[q])
                        bad = true;
                    twice += dx;
                }
            if (twice < 2 * mine[q])
                bad = true;
        }
        if (bad)
            continue;
        int all = accumulate(deg.begin(), deg.end(), 0) / 2;
        // Number of edges crossing a cut by toggling one vertex at a time.
        int best = 0, prev = 0;
        for (int m = 0; m < power(n - 1); m++) {
            int z = m ^ (m >> 1);
            if (m) {
                int i = countr_zero(u(m));
                int s = deg[i] - 2 * popcount(v[i] & z);
                prev += z & power(i) ? s : -s;
            }
            best = max(best, prev);
        }
        sort(deg.begin(), deg.end());
        profiles.insert(deg);
        for (int p = 3; 2 * p < all - best; p++) {
            check(p <= 9);
            if (p == 8)
                check(deg[0] >= 6);
            if (p == 9)
                check(deg[0] >= 8);
            int base = 0;
            for (int q : deg) {
                check(floorY[p][q] < 10000000);
                base += floorY[p][q];
            }
            if (base > 0)
                continue;
            string word;
            for (int q : deg)
                word += char(48 + q);
            check((p == 7 && word == "7777777999") ||
                  (p == 8 && (word == "7779999999" || word == "7788999999")));
            exceptional[p]++;
        }
    }
    check(total == sizes[n]);
    cout << "shadows " << n << " tested " << total << " sequences " << profiles.size()
         << " path or triangle " << exceptional[7] << " " << exceptional[8] << endl;
}
void stage_one(int jobs) {
    make_types();
    for (int n = 2; n <= 9; n++)
        readlinks(n, jobs);
    for (int p = 3; p <= 9; p++) {
        cout << "minimum p=" << p;
        for (int q = p == 9 ? 8 : 5; q <= 9; q++)
            cout << " " << floorY[p][q];
        cout << endl;
    }
    for (int n = 6; n <= 10; n++)
        readshadows(n);
}
// An independent test for matching compatibility. Anchor a row of size
// three and filter possible matchings on the LAST row by processing the
// middle row. The compatibility matrix is built using disjoint edge masks.
using Collection = __uint128_t;
inline int index1(Collection f) {
    return uint64_t(f) ? countr_zero(uint64_t(f)) : 64 + countr_zero(uint64_t(f >> 64));
}
inline int nitems(Collection a) {
    return popcount(uint64_t(a)) + popcount(uint64_t(a >> 64));
}
struct Trial {
    int k;
    vector<Collection> match;
    vector<int> types;
    Ids contained[1045];
    int count[1045];
    Collection avoid[2][105]{}; // matchings of this size avoiding a specific 2- or 3-matching
    void setup(int order, Ids D) {
        k = order;
        match.resize(NN);
        Ids V;
        for (int i = 1; i <= 1044; i++) {
            for (int e : masks[i]) {
                Collection a = 0;
                for (int l = 104; l >= 0; l--)
                    a = (a << 1) + ((pairing[k][l] & e) == pairing[k][l]);
                match[e] = a;
            }
            count[i] = nitems(match[key[i]]);
            if (D.test(i) && count[i])
                V.set(supt[k][i]);
        }
        for (int i = 1; i <= 1044; i++) {
            if (V.test(i))
                types.push_back(i);
            // Deleting an edge goes to an earlier representative.
            int e = key[i];
            for (u b = e; b; b &= b - 1) {
                int d = catalog[e - (b & -b)];
                check(d < i);
                contained[i] |= contained[d];
            }
            if (V.test(i))
                contained[i].set(i);
        }
        for (int r : {2, 3})
            for (int a = 0; a < 105; a++)
                for (int j = 104; j >= 0; j--)
                    avoid[r - 2][a] = (avoid[r - 2][a] << 1) + (!(pairing[r][a] & pairing[k][j]));
    }
    // Enumerate possible third graphs. A graph which is a union of
    // k-matchings must be contained in the union of the allowed ones.
    // Branch on whether each edge of a forbidden matching is PRESENT first,
    // generating disjoint cases via the first omitted edge.
    void search(u graph, u must, Collection z, Ids &result) const {
        const Ids &potential = contained[catalog[graph]];
        if ((potential & ~result).none())
            return;
        Collection bad = match[graph] & ~z;
        if (!bad) {
            result |= potential;
            return;
        }
        int p = index1(bad);
        u clash = pairing[k][p] & ~must;
        while (clash) {
            u edge = power(31 - countl_zero(clash));
            clash -= edge;
            search(graph - edge, must, z, result);
            must += edge;
        }
    }
    void certify(Collection z, Ids &result) const {
        u g = 0;
        for (Collection f = z; f; f &= f - 1)
            g |= pairing[k][index1(f)];
        search(g, 0, z, result);
    }
};
Trial two, three;
struct Check {
    Ids bad2, bad3;
};
vector<Check> checks[1045];
int bound[1045][1045];
atomic<int> nextkey = 0;
void scanall(int jobs) {
    Ids rows = special[0] | special[1] | special[2];
    for (int i = 5; i <= 9; i++)
        rows |= from_q[i];
    two.setup(2, rows);
    three.setup(3, rows | allowed);
    for (int i : three.types)
        checks[i].resize(1045);
    auto work = [&]() {
        for (;;) {
            int e = nextkey.fetch_add(1);
            if (e >= three.types.size())
                return;
            int a = three.types[e];
            Collection first = three.match[key[a]];
            for (int q : {3, 2}) {
                auto &G = q == 3 ? three : two;
                Collection allow2[105]{}, allow3[105]{};
                for (int t = 0; t < 105; t++) {
                    for (Collection x = first & three.avoid[q - 2][t]; x; x &= x - 1) {
                        int i = index1(x);
                        allow2[t] |= two.avoid[1][i];
                        if (q == 3)
                            allow3[t] |= three.avoid[1][i];
                    }
                    allow2[t] &= two.avoid[q - 2][t];
                    allow3[t] &= three.avoid[q - 2][t];
                }
                const Collection full = (Collection(1) << 105) - 1;
                for (int b : G.types) {
                    if (q == 3 && b > a)
                        continue;
                    auto &status = checks[a][b];
                    int best = 0;
                    for (int g : masks[b]) {
                        Collection reach2 = 0, reach3 = q == 3 ? 0 : full;
                        for (Collection x = G.match[g]; x; x &= x - 1) {
                            int j = index1(x);
                            reach2 |= allow2[j];
                            reach3 |= allow3[j];
                            if ((reach2 & reach3) == full)
                                break;
                        }
                        if (q == 2) {
                            best = max(best, nitems(full ^ reach2));
                            if (best == 105)
                                break;
                        } else {
                            if (reach2 != full)
                                two.certify(full ^ reach2, status.bad2);
                            if (reach3 != full)
                                three.certify(full ^ reach3, status.bad3);
                        }
                    }
                    if (q == 2)
                        bound[a][b] = best;
                }
            }
        }
    };
    vector<thread> T;
    for (int k = 0; k < jobs; k++)
        T.emplace_back(work);
    for (auto &t : T)
        t.join();
    cout << "support sizes " << two.types.size() << " " << three.types.size() << endl;
}
bool ok(int p, int a, int b, int c) {
    if (robust[a][0] + robust[b][1] + robust[c][2] >= p)
        return true;
    int i = supt[3][a];
    if (p == 7)
        return three.count[a] && two.count[b] && bound[i][supt[2][b]] < two.count[c];
    if (p <= 6 || !three.count[a] || !three.count[b])
        return false;
    int j = supt[3][b];
    if (i < j)
        swap(i, j);
    const auto &d = checks[i].at(j);
    if (p == 8)
        return two.count[c] && !d.bad2.test(supt[2][c]);
    return three.count[c] && !d.bad3.test(supt[3][c]);
}
bool mixed(int p, int a, int b, int c) {
    for (int i = 0; i < 3; i++) {
        if (ok(p, a, b, c) || ok(p, b, a, c))
            return true;
        swap(a, b);
        swap(b, c);
    }
    return false;
}
V as_vector(Ids B) {
    V v;
    for (int k = 1044; k >= 1; k--)
        if (B.test(k))
            v.push_back(k);
    return v;
}
void finish() {
    for (int p = 3; p <= 9; p++) {
        Ids S = allowed;
        if (p != 9) {
            S.reset();
            for (int q = p == 8 ? 6 : 5; q <= 9; q++)
                S |= from_q[q];
        }
        V D;
        set<int> seen;
        for (int i : as_vector(S))
            if (p >= 7 || seen.insert(bins[i]).second)
                D.push_back(i);
        int pos = 0;
        for (int i = 0; i < D.size(); i++)
            for (int j = 0; j <= i; j++)
                for (int k = 0; k <= j; k++) {
                    int a = D[i], b = D[j], c = D[k];
                    if (weight[p][a] + weight[p][b] + weight[p][c] <= 0)
                        continue;
                    check(mixed(p, a, b, c));
                    pos++;
                }
        cout << "positive sums " << p << " classes " << D.size() << " checked " << pos << endl;
    }
    V A = as_vector(special[0]), B = as_vector(special[1]), C = as_vector(special[2]);
    for (int a : A) {
        for (int b : A)
            for (int c : A)
                check(mixed(9, a, b, c));
        for (int b : B)
            for (int c : B)
                check(mixed(8, c, a, b));
        for (int b : B)
            for (int c : C)
                check(mixed(9, b, c, a));
    }
    cout << "special sizes " << A.size() << " " << B.size() << " " << C.size() << endl;
}
int main(int argc, char **argv) {
    int jobs = argc == 1 ? 4 : stoi(argv[1]);
    check(jobs > 0 && jobs <= 64);
    stage_one(jobs);
    scanall(jobs);
    finish();
    cout << "Independent verification passed." << endl;
}
