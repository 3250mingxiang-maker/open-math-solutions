// Auxiliary witness generator. Run after verify_rebate.py in the same directory.
// Only numerical lower estimates are exported. The alternate verifier treats
// every one of them as untrusted, and permits an arbitrary subset of them.
#define main primary_checker_main
#include "check_rebate.cpp"
#undef main
int main(int argc,char**argv){
    assert(argc==2);
    int parity=stoi(argv[1]);assert(parity==0||parity==1);
    readData();readCenters("core6750000_1.txt");assert(C.size()==2993);
    for(auto [w,i]:idx)for(int d=0;d<6;d++)
        possibleCore[d].insert(_pext_u64(w,M[(d+3)%6]));
    readCenters("rebate_extra.in");read4("rebate.in");
    ofstream out("quotes"+to_string(parity)+".txt");
    assert(out);long long records=0;
    for(size_t i=parity;i<C.size();i+=2){
        verify(C[i]);
        out<<i<<" "<<C[i].word<<" "<<memo.size()<<"\n";
        for(auto &[k,x]:memo){
            auto [w,h,c,l,r]=k;assert(c==C[i].word);
            out<<w<<" "<<h<<" "<<l<<" "<<r<<" "<<x<<"\n";
            ++records;
        }
        if((i/2)%100==0)out.flush();
    }
    out.close();assert(out&&records==refined);
    cout<<"exported "<<parity<<" "<<records<<" bounds, floor "<<min_seen<<endl;
}

