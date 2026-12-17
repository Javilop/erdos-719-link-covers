// Supplementary check of the selection lemma in Section 11.
// Each code at row i is (v,c). Use 0..t-1 for the fixed y and x indices.
// Beyond the fixed y indices, new names are assigned in order of first use.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct Code {
    int i, c, v;
};
struct Options {
    Code a, b;
};
bool conflict(Code a, Code b) {
    return (a.c == b.i && b.c == a.i && a.v == b.v) || (a.v == b.i && b.v == a.i && a.c == b.c);
}
struct Check {
    int t, unary;
    Options group[4];
    vector<Options> pool[4];
    unsigned long long tested = 0;
    bool choose(int i, Code *chosen) const {
        if (i == t)
            return true;
        for (auto x : {group[i].a, group[i].b}) {
            bool good = true;
            for (int j = 0; j < i; j++)
                if (conflict(x, chosen[j]))
                    good = false;
            if (!good)
                continue;
            chosen[i] = x;
            if (choose(i + 1, chosen))
                return true;
        }
        return false;
    }
    void all(int i, int next) {
        if (i == t) {
            ++tested;
            Code chosen[4];
            if (!choose(0, chosen)) {
                fprintf(stderr, "choice failure\n");
                exit(1);
            }
            return;
        }
        for (const auto &q : pool[i]) {
            if (q.a.v > next || q.b.v > max(q.a.v + 1, next))
                continue;
            group[i] = q;
            all(i + 1, max({next, q.a.v + 1, q.b.v + 1}));
        }
    }
    unsigned long long run(int n, int s) {
        t = n;
        unary = s;
        for (int i = 0; i < t; i++) {
            vector<Code> v;
            for (int a = 0; a < 4; a++)
                if (a != i)
                    for (int b = 0; b < 3 * t - s; b++)
                        if (b != i && (b >= t || b != a))
                            v.push_back({i, a, b});
            if (i < unary)
                for (auto x : v)
                    pool[i].push_back({x, x});
            else
                for (int a = 0; a < int(v.size()); a++)
                    for (int b = 0; b < a; b++)
                        if (v[a].c == v[b].c || v[a].v == v[b].v)
                            pool[i].push_back({v[b], v[a]});
        }
        all(0, t);
        printf("positions %d singletons %d choices %llu\n", t, unary, tested);
        return tested;
    }
};
int main() {
    unsigned long long total = 0;
    for (int t = 2; t <= 4; t++)
        for (int s = 0; s <= 1; s++)
            total += Check{}.run(t, s);
    if (total != 1453169)
        return 1;
    printf("All %llu code lists admit compatible choices.\n", total);
}
