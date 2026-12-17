// Validator for the positive-hint fragment of LRAT. No SAT library.
// This reader only needs to handle DIMACS and the proof format produced by
// this project. A rejection includes unsupported proof steps (e.g. RAT).
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
void require(bool b) {
    if (!b)
        throw runtime_error("invalid CNF or RUP trace");
}
int main(int argc, char **argv) {
    try {
        require(argc == 3);
        ios::sync_with_stdio(false);
        ifstream cnf(argv[1]), pf(argv[2]);
        string header;
        int n = 0, m = 0;
        require(bool(cnf >> header) && header == "p");
        require(bool(cnf >> header >> n >> m) && header == "cnf" && 0 < n && n <= 5000 && 0 < m &&
                m <= 2000000);
        using Clause = vector<int>;
        vector<Clause> db(1);
        db.reserve(m + 16384);
        auto read = [&](istream &file) {
            Clause c;
            for (;;) {
                int x;
                require(bool(file >> x) && -n <= x && x <= n);
                if (!x)
                    return c;
                c.push_back(x);
            }
        };
        for (int i = 1; i <= m; i++)
            db.push_back(read(cnf));
        cnf >> ws;
        require(cnf.eof());
        vector<int> value(2 * n + 1);
        int number = 0, steps = 0;
        // value[n+x]==number signifies that x is assigned true at this step.
        while (pf >> number) {
            pf >> ws;
            if (pf.peek() == 'd') {
                // Keeping clauses is sound because every retained clause follows
                // from the original formula. Do not recycle clause ids.
                pf.ignore(numeric_limits<streamsize>::max(), '\n');
                continue;
            }
            require(number >= int(db.size()) && number < int(db.size()) + 100000);
            Clause c = read(pf);
            ++steps;
            bool conflict = false;
            for (int x : c) {
                if (value[n + x] == number)
                    conflict = true;
                value[n - x] = number;
            }
            for (;;) {
                int h;
                require(bool(pf >> h));
                if (!h)
                    break;
                require(h > 0 && h < int(db.size()) && !db[h].empty());
                if (conflict)
                    continue;
                int unit = 0;
                for (int x : db[h]) {
                    if (value[n - x] == number)
                        continue;
                    require(value[n + x] != number && (unit == 0 || unit == x));
                    unit = x;
                }
                if (unit)
                    value[n + unit] = number;
                else
                    conflict = true;
            }
            require(conflict);
            if (c.empty()) {
                cout << "verified " << steps << " RUP clauses including the empty clause." << endl;
                return 0;
            }
            db.resize(number);
            db.push_back(std::move(c));
        }
        throw runtime_error("missing derivation of the empty clause");
    } catch (const exception &ex) {
        cerr << ex.what() << endl;
        return 1;
    }
}
