// Independent class check for eight rows. Based on replay.cpp.
// Generate all connected packings again by adding rows. Here we
// permute rows with equal degree profiles and sort incidence columns.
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
using Key = array<unsigned char, 17>;
U at(int i) { return 1U << i; }
int card(U s) { return popcount(s); }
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
    array<int, 8> rank{}, order{}, end{};
    Key best{};
    Canon(const Blocks &a) : b(a), p(int(a.size())) {
        need(p > 0 && p <= 8 && card(support(a)) <= 17);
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

// The two labels are intentionally different. We need the input to
// represent every isomorphism class once, not the same choice of names.
int main(int argc, char **argv) {
    need(argc == 2);
    Blocks seed{7};
    Classes all{{Canon(seed).best, seed}};
    for (int d = 2; d <= 8; d++)
        all = extend(all);
    cout << "independent classes " << all.size() << endl;
    need(all.size() == 14843);
    ifstream input(argv[1]);
    need(input.good());
    int counts[18]{};
    U f;
    while (input >> f) {
        Blocks b{f};
        for (int i = 1; i < 8; i++) {
            need(input >> f);
            b.push_back(f);
        }
        U a = support(b);
        int n = card(a);
        need(8 <= n && n <= 17 && a == at(n) - 1);
        for (int i = 0; i < 8; i++) {
            need(card(b[i]) == 3);
            for (int j = 0; j < i; j++)
                need(card(b[i] & b[j]) <= 1);
        }
        need(connected(b));
        need(all.erase(Canon(b).best) == 1);
        counts[n]++;
    }
    need(input.eof() && all.empty());
    for (int i = 8; i <= 17; ++i)
        cout << "support " << i << ": " << counts[i] << endl;
    cout << "Every class represented exactly once." << endl;
}
