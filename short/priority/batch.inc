// Input records are index, row count, point count and row masks.
// D2/D3/D4 = closed by direct search. R = unresolved. E3/E4 = exported only.
int main(int argc, char **argv) {
    assert(argc==2);
    int mode=stoi(argv[1]);
    assert(mode==0 || mode==3 || mode==4);
    int i, m, n;
    while (cin>>i) {
        assert(i>=0 && bool(cin>>m>>n));
        assert(3<=m && m<=9 && n>=5 && n<=2*m+1);
        Packing p{};
        for (int j=0; j<m; ++j) {
            assert(bool(cin>>p[j]) && wt(p[j])==3 && p[j]<b(n));
            for (int k=0; k<j; ++k) assert(wt(p[j]&p[k])<=1);
        }
        assert(connected(p,m) && ground(p)==low(n));
        Conf::m=m;
        State g(p);
        if (mode) {
            assert(n>=13);
            write_case(i,g,mode);
            cout<<i<<" E"<<mode<<endl;
            continue;
        }
        uint64_t visits=0;
        string label="R";
        for (int d=2; d<= (n>=13?3:4); ++d) {
            int cap=d==2 ? 300 : d==3 ? (n>=13?6000:1200) : 0;
            Conf check(g,d,cap);
            bool open=check.test();
            visits+=check.visits;
            if (!open) {
                label="D"+to_string(d);
                break;
            }
        }
        cout<<i<<" "<<label<<" "<<visits<<endl;
    }
    assert(cin.eof());
}
