// Independent check of a proposed list of positive levels for p=5,6,7.
// The file is untrusted. Generate all connected packings again by adding
// rows and canonicalize by permuting rows and sorting incidence columns.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;

void verify(bool ok, int line) {
    if (!ok) {
        cerr << "replay rejected at line " << line << endl;
        exit(1);
    }
}
#define need(x) verify(bool(x), __LINE__)
using U = unsigned;
using Blocks = vector<U>;
using Key = array<unsigned char, 15>;
U at(int i) {
    return 1U << i;
}
int card(U s) {
    return popcount(s);
}
template <class F> void visit(U s, F f) {
    for (; s; s = s & (s - 1))
        f(countr_zero(s));
}

U support(const Blocks &a) {
    U u = 0;
    for (auto t : a)
        u |= t;
    return u;
}
bool connected(const Blocks &b) {
    U u = b[0], last;
    do {
        last = u;
        for (U f : b)
            if (f & u)
                u |= f;
    } while (u != last);
    return u == support(b);
}

struct Canon {
    const Blocks &b;
    int p;
    array<int, 7> rank{}, order{}, end{};
    Key best{};
    Canon(const Blocks &a) : b(a), p(int(a.size())) {
        need(p > 0 && p <= 7 && card(support(a)) <= 15);
        // Order rows by the multiset of degrees of their three points.
        for (int i = 0; i < p; i++) {
            need(card(a[i]) == 3);
            order[i] = i;
            visit(a[i], [&](int v) {
                int d = 0;
                for (auto f : b)
                    d += bool(f & at(v));
                rank[i] += int(at(2 * d));
            });
        }
        sort(order.begin(), order.begin() + p, [&](int x, int y) { return rank[x] < rank[y]; });
        for (int i = 0, j; i < p; i = j) {
            j = i + 1;
            while (j < p && rank[order[i]] == rank[order[j]])
                j++;
            end[i] = j;
            sort(order.begin() + i, order.begin() + j);
        }
        best.fill(255);
        perm(0);
    }
    void perm(int d) {
        if (d == p) {
            Key w{};
            array<unsigned char, 17> columns{};
            for (int i = 0; i < p; i++)
                visit(b[order[i]], [&](int v) {
                    need(v < int(columns.size()));
                    columns[v] |= at(i);
                });
            int used = 0;
            for (auto t : columns)
                if (t)
                    w[used++] = t;
            sort(w.begin(), w.end());
            best = min(best, w);
            return;
        }
        do {
            perm(end[d]);
        } while (next_permutation(order.begin() + d, order.begin() + end[d]));
    }
};
using Classes = map<Key, Blocks>;
Classes extend(const Classes &cur) {
    Classes next;
    for (const auto &[_, rows] : cur) {
        int m = card(support(rows));
        need(support(rows) == at(m) - 1);
        for (int a = 0; a < m; a++)
            for (int b = a + 1; b < m + 2; b++)
                for (int c = b + 1; c < m + 2; c++) {
                    if (c > m && b != m)
                        continue;
                    U f = at(a) + at(b) + at(c);
                    bool good = true;
                    for (U r : rows)
                        if (card(r & f) > 1)
                            good = false;
                    if (!good)
                        continue;
                    Blocks t = rows;
                    t.push_back(f);
                    next.emplace(Canon(t).best, t);
                }
    }
    return next;
}
struct Triple {
    int a, b, c;
    U mask() const { return at(a) + at(b) + at(c); }
};
using Table = map<Key, int>;
using TripleList = vector<Triple>;
using Link = array<U, 15>;

struct Links {
    array<Link, 15> tip{};
    // Toggle one triple in the common adjacency tensor.
    void toggle(Triple t) {
        auto [a, b, c] = t;
        tip[a][b] ^= at(c);
        tip[a][c] ^= at(b);
        tip[b][a] ^= at(c);
        tip[b][c] ^= at(a);
        tip[c][a] ^= at(b);
        tip[c][b] ^= at(a);
    }
    static bool simple(U y, U forced, const Link &L) {
        int q = card(y);
        if ((forced & y) != forced || q < 5)
            return false;
        int e = 0, mindeg = 99;
        visit(y, [&](int x) {
            int t = card(y & L[x]);
            e += t;
            mindeg = min(mindeg, t);
        });
        if (e < 16 || mindeg < 2)
            return false;
        if (q == 5 && mindeg < 3)
            return false;
        if (q == 6 && mindeg < 4)
            return false;
        return true;
    }
    // Count components of size <=2 by a flood fill. It suffices to check
    // |X| up to half the size of the possible support.
    static bool component_test(U y, const Link &L) {
        for (U x = y; x; x = (x - 1) & y) {
            int k = card(x);
            if (2 * k > card(y))
                continue;
            U z = y ^ x;
            while (z) {
                U u = at(countr_zero(z));
                U front = u;
                while (front) {
                    U add = 0;
                    visit(front, [&](int i) { add |= L[i] & z; });
                    front = add & ~u;
                    u |= add;
                }
                if (card(u) < 3 && --k == 0)
                    return false;
                z ^= u;
            }
        }
        return true;
    }
    static bool feasible(U forced, const Link &L) {
        U r = 0;
        for (int i = 0; i < 15; i++)
            if (L[i])
                r |= at(i);
        for (U y = r; y; y = (y - 1) & r)
            if (simple(y, forced, L) && component_test(y, L))
                return true;
        return false;
    }
};
struct Choice {
    int row;
    vector<TripleList> omit;
};
using Record = tuple<int, int, int, Blocks>;
struct Check {
    int p, n, level;
    Blocks block;
    const Table &levels;
    Link forced{};
    TripleList all;
    Links maxL;
    vector<Choice> decisions;
    int num_checked = 0;
    Check(const Record &r, const Table &tab)
        : p(get<0>(r)), n(get<1>(r)), level(get<2>(r)), block(get<3>(r)), levels(tab) {}
    void start() {
        vector<TripleList> priv(p);
        for (U r : block)
            visit(r, [&](int i) { forced[i] |= r ^ at(i); });
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++)
                for (int c = b + 1; c < n; c++) {
                    Triple t{a, b, c};
                    U z = t.mask();
                    Blocks alt = block;
                    int i = -1;
                    for (int j = 0; j < p; j++)
                        if (card(block[j] & z) > 1) {
                            if (i == -1)
                                i = j;
                            else {
                                i = p;
                                break;
                            }
                        }
                    if (i < 0)
                        continue;
                    if (i != p && block[i] != z) {
                        alt[i] = z;
                        if (!connected(alt))
                            continue;
                        auto f = levels.find(Canon(alt).best);
                        need(f != levels.end());
                        if (f->second < level)
                            continue;
                        priv[i].push_back(t);
                    }
                    all.push_back(t);
                    maxL.toggle(t);
                }
        // A maximal mutually touching group is a common pair or a common
        // new point. It is harmless to try non-maximal groups as well.
        for (int i = 0; i < p; i++) {
            if (priv[i].size() < 2)
                continue;
            map<U, TripleList> drop;
            for (auto a : priv[i]) {
                U z = a.mask();
                drop[z & block[i]] = {};
                drop[z & ~block[i]] = {};
            }
            Choice ch{i, {}};
            bool any = false;
            for (auto &[key, list] : drop) {
                for (auto a : priv[i])
                    if ((a.mask() & key) != key)
                        list.push_back(a);
                if (list.empty()) {
                    any = true;
                    break;
                }
                if (card(key) == 2 || list.size() + 2 <= priv[i].size())
                    ch.omit.push_back(list);
            }
            if (!any) {
                need(!ch.omit.empty());
                decisions.push_back(ch);
            }
        }
        sort(decisions.begin(), decisions.end(),
             [](const auto &a, const auto &b) { return a.omit.size() < b.omit.size(); });
    }
    bool quick(int i) const {
        // Each true link has at least five vertices and minimum degree two.
        // Deleting the two forced neighbors at a point of multiplicity one
        // must leave at least two edges by the component condition.
        const auto &l = maxL.tip[i];
        U small = 0;
        for (int j = 0; j < n; j++)
            if (card(l[j]) >= 2)
                small |= at(j);
        if (card(small) < 5 || (forced[i] & ~small))
            return false;
        int e = 0, left = 0;
        visit(small, [&](int j) {
            e += card(l[j] & small);
            if (!(forced[i] & at(j)))
                left += card(l[j] & small & ~forced[i]);
        });
        if (e < 16 || (card(forced[i]) == 2 && left < 4))
            return false;
        if (card(small) < 7) {
            U high = 0;
            visit(small, [&](int j) {
                if (card(l[j] & small) >= 3)
                    high |= at(j);
            });
            if (card(high) < 5 || forced[i] & ~high)
                return false;
        }
        return true;
    }
    bool leaf() {
        Links l = maxL;
        bool again;
        do {
            again = false;
            for (auto t : all) {
                auto [a, b, c] = t;
                if (!(l.tip[a][b] & at(c)))
                    continue;
                U x = l.tip[a][b] & ~at(c), y = l.tip[a][c] & ~at(b), z = l.tip[b][c] & ~at(a);
                if (!x || !y || !z || card(x | y) < 2 || card(x | z) < 2 || card(y | z) < 2) {
                    if (find(block.begin(), block.end(), t.mask()) != block.end())
                        return false;
                    l.toggle(t);
                    again = true;
                }
            }
        } while (again);
        for (int i = 0; i < n; i++) {
            int e = 0;
            for (U z : l.tip[i])
                e += card(z);
            if (e < 16)
                return false;
        }
        for (int i = 0; i < n; i++)
            if (!Links::feasible(forced[i], l.tip[i]))
                return false;
        return true;
    }
    bool search(U free) {
        // A surviving branch would invalidate this line of the certificate.
        if (!free)
            return leaf();
        int selected = -1, limit = 100000;
        vector<int> keep;
        visit(free, [&](int i) {
            if (limit <= 1)
                return;
            const auto &q = decisions[i].omit;
            vector<int> viable;
            for (unsigned j = 0; j < q.size() && int(viable.size()) < limit; j++) {
                U sites = 0;
                for (auto t : q[j]) {
                    maxL.toggle(t);
                    sites |= t.mask();
                }
                bool ok = true;
                visit(sites, [&](int k) {
                    if (ok && !quick(k))
                        ok = false;
                });
                for (auto t : q[j])
                    maxL.toggle(t);
                if (ok)
                    viable.push_back(j);
            }
            if (int(viable.size()) < limit) {
                selected = i;
                keep = viable;
                limit = int(viable.size());
            }
        });
        need(selected >= 0);
        for (int j : keep) {
            const auto &o = decisions[selected].omit[j];
            for (auto t : o)
                maxL.toggle(t);
            if (search(free & ~at(selected)))
                return true;
            for (auto t : o)
                maxL.toggle(t);
        }
        return false;
    }
    bool pass() {
        start();
        for (int k = 0; k < n; k++)
            if (!quick(k))
                return true;
        return !search(at(decisions.size()) - 1);
    }
};

int main(int argc, char **argv) {
    need(argc == 3);
    int jobs = stoi(argv[1]);
    need(1 <= jobs && jobs <= 64);
    ifstream stream(argv[2]);
    need(stream.good());
    const string charset = "0123456789ABCDE";
    Table levels[8][16];
    vector<Record> cert;
    while (stream >> ws && stream.peek() != char_traits<char>::eof()) {
        int p, n, d;
        need(stream >> p >> n >> d);
        need(5 <= p && p <= 7 && 11 <= n && n <= 2 * p + 1 && d > 0);
        Blocks b(p);
        for (U &x : b) {
            string label;
            need(stream >> label);
            need(label.size() == 3);
            for (char c : label) {
                unsigned v = charset.find(c);
                need(v < unsigned(n));
                x |= at(v);
            }
            need(card(x) == 3);
        }
        for (int i = 0; i < p; i++)
            for (int j = 0; j < i; j++)
                need(card(b[i] & b[j]) <= 1);
        need(connected(b));
        need(levels[p][n].emplace(Canon(b).best, d).second);
        cert.emplace_back(p, n, d, b);
    }
    need(stream.eof());
    Blocks row{7};
    Classes cur{{Canon(row).best, row}};
    for (int m = 2; m <= 7; m++) {
        cur = extend(cur);
        cout << "class count " << m << " " << cur.size() << endl;
        for (int n = 11; n <= 2 * m + 1; n++) {
            int cnt = 0;
            for (const auto &[z, b] : cur)
                if (card(support(b)) <= n) {
                    need(levels[m][n].count(z) == 1);
                    cnt++;
                }
            need(levels[m][n].size() == size_t(cnt));
        }
    }
    cout << "level coverage checked for " << cert.size() << " packings with ambient size." << endl;
    atomic<int> cursor = 0;
    vector<thread> workers;
    for (int k = 0; k < jobs; k++)
        workers.emplace_back([&] {
            for (;;) {
                int i = cursor.fetch_add(1);
                if (i >= int(cert.size()))
                    break;
                const auto &r = cert[i];
                Check test(r, levels[get<0>(r)][get<1>(r)]);
                if (!test.pass()) {
                    cerr << "survivor on line " << i + 1 << " n=" << get<1>(r) << " p=" << get<0>(r)
                         << " " << get<2>(r) << endl;
                    need(false);
                }
            }
        });
    for (auto &t : workers)
        t.join();
    cout << "All " << cert.size() << " levels independently verified." << endl;
}
