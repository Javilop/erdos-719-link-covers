// Work only with the row intersection graph. A packing of p<9 rows is zero-padded.
using Score = array<int, 4>;
Score moments(const Packing &p) {
    int t[9]{}, a[9]{};
    Score s{};
    for (int i=0; i<9; ++i) if (p[i]) {
        t[i] = 3;
        for (int j=0; j<9; ++j) if (i!=j && (p[i]&p[j])) {
            ++t[i];
            if (i<j) ++s[0];
        }
    }
    for (int i=0; i<9; ++i) {
        for (int j=0; j<9; ++j) if (i!=j && (p[i]&p[j])) a[i]+=t[j];
        s[1]-=t[i]*t[i];
        s[2]-=t[i]*a[i];
        s[3]-=a[i]*a[i];
    }
    return s;
}

// A is symmetric. Frobenius products of A, A^2 and A^3 give tr(A^3),...,tr(A^6).
Score walks(const Packing &p) {
    B adj[9]{};
    int a2[9][9]{};
    Score s{};
    for (int i=0; i<9; ++i) for (int j=0; j<9; ++j)
        if (i!=j && (p[i]&p[j])) adj[i]|=b(j);
    for (int i=0; i<9; ++i) for (int j=0; j<9; ++j) {
        int u=a2[i][j]=wt(adj[i]&adj[j]);
        if (adj[i]&b(j)) s[0]-=u;
        s[1]-=u*u;
    }
    for (int i=0; i<9; ++i) for (int j=0; j<9; ++j) {
        int u=0;
        each(adj[i], [&](int k){ u+=a2[k][j]; });
        s[2]-=u*a2[i][j];
        s[3]-=u*u;
    }
    return s;
}

bool preferred(const Packing &q, const Packing &p) {
    auto x=moments(q), y=moments(p);
    return x!=y ? x<y : walks(q)<walks(p);
}
