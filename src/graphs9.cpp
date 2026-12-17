// The new finite link bounds and the two small block systems in nine.pdf.
// Stream graph6 without a header. An empty/truncated stream cannot pass.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using B = unsigned;
B bit(int i) { return 1u << i; }
B lowbit(B x) { return x & -x; }
using Graph = array<B, 12>;
bool cover(const Graph &a, B left, int k) {
    // Find an uncovered edge. Every cover contains one of its two ends.
    for (B x = left; x; x -= lowbit(x)) {
        int i = countr_zero(x);
        B z = a[i] & left;
        if (!z)
            continue;
        if (k == 0)
            return false;
        return cover(a, left ^ bit(i), k - 1) || cover(a, left ^ lowbit(z), k - 1);
    }
    return true;
}
bool reduce(Graph &a, B free, B used, int h, int n) {
    if (h) {
        Graph r{};
        for (int i = 0; i < n; ++i)
            r[i] = used & bit(i) ? a[i] : a[i] & used;
        if (cover(r, bit(n) - 1, h))
            return true;
    }
    while (free) {
        int i = countr_zero(free);
        free -= bit(i);
        for (B z = a[i] & free; z; z -= lowbit(z)) {
            int j = countr_zero(z);
            a[i] ^= bit(j);
            a[j] ^= bit(i);
            bool ok = reduce(a, free ^ bit(j), used | bit(i) | bit(j), h + 1, n);
            a[i] ^= bit(j);
            a[j] ^= bit(i);
            if (ok)
                return true;
        }
    }
    return false;
}
bool cut(const Graph &missing) {
    // On 12 points, K_12 less 16 edges has 50 edges. Find a cut
    // of at least 30 present edges. The last point fixes the orientation.
    for (B S = 0; S < bit(11); ++S) {
        int r = popcount(S), nb = r * (12 - r);
        if (nb < 30)
            continue;
        for (B z = S; z; z -= lowbit(z))
            nb -= popcount(missing[countr_zero(z)] & ~S);
        if (nb >= 30)
            return true;
    }
    return false;
}
void blocks() {
    vector<B> a, d;
    auto pair6 = [](int c, int j) {
        return j == 0 ? (bit(5) | bit(c)) : (bit((c + 5 - j) % 5) | bit((c + j) % 5));
    };
    for (int c = 0; c < 5; c++)
        for (int j = 0; j < 3; j++)
            for (int k = 0; k < 3; k++)
                a.push_back(pair6(c, j) | (pair6(c, k) << 6));
    for (int t = 0; t <= 6; t += 6)
        for (int j = 0; j < 3; j++)
            a.push_back((63u ^ pair6(0, j)) << t);
    int basis[13][4] = {{0, 1, 2, 6},  {0, 2, 4, 10}, {0, 1, 3, 4},   {0, 1, 5, 10}, {0, 3, 7, 10},
                        {0, 1, 7, 8},  {0, 1, 9, 13}, {0, 1, 11, 12}, {0, 5, 6, 11}, {0, 2, 5, 7},
                        {0, 2, 9, 11}, {0, 3, 6, 9},  {1, 3, 5, 9}};
    for (auto &row : basis)
        for (int j = 0; j < 14; j += 2) {
            B b = 0;
            for (auto x : row)
                b |= bit((x + j) % 14);
            d.push_back(b);
        }
    auto test = [](const vector<B> &v, int n, int count) {
        assert(int(v.size()) == count);
        for (int i = 0; i < count; i++) {
            assert(v[i] < bit(n) && popcount(v[i]) == 4);
            for (int j = 0; j < i; j++)
                assert(popcount(v[i] & v[j]) <= 2);
        }
        cout << "packing " << n << " points " << count << " blocks" << endl;
    };
    test(a, 12, 51);
    test(d, 14, 91);
    erase_if(d, [](B x) { return x & bit(13); });
    test(d, 13, 65);
}
int main(int argc, char **argv) {
    assert(argc == 2);
    int mode = stoi(argv[1]);
    if (mode == 0) {
        blocks();
        return 0;
    }
    assert(mode >= 10 && mode <= 12);
    int n = mode, tot = 0;
    string l;
    while (cin >> l) {
        int slots = n * (n - 1) / 2;
        assert(int(l.size()) == 1 + (slots + 5) / 6 && l[0] - 63 == n);
        Graph g{};
        int p = 0, m = 0;
        for (int i = 1; i < n; i++)
            for (int j = 0; j < i; j++, p++) {
                int w = l[1 + p / 6] - 63;
                assert(0 <= w && w < 64);
                if ((w >> (5 - p % 6)) & 1)
                    g[i] |= bit(j), g[j] |= bit(i), m++;
            }
        if (mode == 12) {
            assert(m == 16);
            for (int i = 0; i < n; i++)
                assert(popcount(g[i]) <= 6);
            assert(cut(g));
        } else {
            assert(n <= m && m <= n + 4);
            for (int i = 0; i < n; i++)
                assert(popcount(g[i]) >= 2);
            assert(reduce(g, bit(n) - 1, 0, 0, n));
        }
        ++tot;
    }
    assert(cin.eof() && tot == (mode == 10 ? 11058 : (mode == 11 ? 34050 : 2743400)));
    cout << n << " points checked " << tot << " graphs" << endl;
}