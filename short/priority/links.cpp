#include <bit>
#include <array>
#include <iostream>
#include <cstdlib>
#include <string>
#include <stdexcept>
using namespace std;

using Mask=unsigned;
using Graph=array<Mask,12>;
static int idx(Mask bit) {return countr_zero(bit);}
static Mask one(Mask m){return m&-m;}
// Branch on both ends of a remaining edge.
static bool cover(const Graph &g,Mask support,int left){
    for(Mask row=support;row;row^=one(row)){
       Mask bit=one(row),adj=g[idx(bit)]&support;
       if(adj)return left>0&&(cover(g,support^bit,left-1)||cover(g,support^one(adj),left-1));
    }
    return true;
}
// Matched edges have been removed from g for this recursion path.
// At a leaf retain all other edges incident to a matched endpoint.
static bool reduction(Graph &g,Mask support,Mask unused,Mask ends){
    if(!unused){
        if(!ends)return false;
        Graph h=g;
        for(Mask i=support^ends;i;i^=one(i))h[idx(i)]&=ends;
        return cover(h,support,popcount(ends)/2);
    }
    Mask a=one(unused),rest=unused^a;
    for(Mask ne=g[idx(a)]&rest;ne;ne^=one(ne)){
        Mask b=one(ne);
        g[idx(a)]^=b;g[idx(b)]^=a;
        bool ok=reduction(g,support,rest^b,ends|a|b);
        g[idx(a)]|=b;g[idx(b)]|=a;
        if(ok)return true;
    }
    return reduction(g,support,rest,ends);
}
static Graph read(const string& s,int q){
    if(s.size()!=size_t(1+(q*(q-1)/2+5)/6)||s[0]!=q+63)throw runtime_error("order");
    Graph g{};
    for(int j=1,k=0;j<q;j++)for(int i=0;i<j;i++,k++){
       int z=s[1+k/6]-63;
       if(z<0||z>=64)throw runtime_error("graph6");
       if((z>>(5-k%6))&1)g[i]|=1U<<j,g[j]|=1U<<i;
    }
    const int padding=(6-(q*(q-1)/2)%6)%6;
    if((s.back()-63)&((1<<padding)-1))throw runtime_error("padding");
    return g;
}
int main(int argc,char **argv){
    if(argc!=2)return 2;
    int q=atoi(argv[1]);if(q<3||q>11)return 2;
    const int lower[12]={0,0,0,0,0,8,12,12,15,14,15,16};
    long long n=0,surv=0;string row;
    while(getline(cin,row)){
       Graph g=read(row,q);n++;
       int e=0,d=q;
       for(int i=0;i<q;i++){int deg=popcount(g[i]);e+=deg;d=min(deg,d);}
       if(d<2|| (q>=7&&e>=2*lower[q]))return 2;
       Mask all=(1U<<q)-1;
       if(!reduction(g,all,all,0)){
          if(q<5||e<2*lower[q]||(q<=6&&d<q-2)){cerr<<"exception "<<row<<"\n";return 1;}
          surv++;
       }
    }
    cout<<q<<" "<<n<<" "<<surv<<"\n";return n==0?2:0;
}
