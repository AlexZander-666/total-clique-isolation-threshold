"""Audit the common middle vertex used to combine two distance-two witnesses."""
from itertools import combinations
from controls import complete, link
def witness(G,u,v,k):
    V,E=G
    rem={a for a in V-{u,v} if link(a,u) not in E and link(a,v) not in E}
    return {frozenset(S) for S in combinations(sorted(rem),k) if complete(S)<=E}
for k in [3,4,5,6]:
    L=set(range(k+1)); M={v+k+1 for v in L}
    a,b,x,z=0,k+1,2*k+2,2*k+3
    A=L-{k}; B=M-{2*k+1}
    for count in (1,2):
        V=A|B|L|M|{x}|({z} if count==2 else set())
        E=complete(L)|complete(M)|{link(a,x),link(b,x)}
        if count==2:
            E|={link(1,z),link(b+1,z)}
        C,=witness((V,E),x,b,k)
        D,=witness((V,E),x,a,k)
        assert C==L-{a} and D==M-{b} and C.isdisjoint(D)
        assert len(C&A)==len(D&B)==k-1
        assert V-(C|D)==({a,b,x} if count==1 else {a,b,x,z})
        cut={e for e in E if len(set(e)&(C|{a}))==1}
        assert len(cut)==count
        print('k',k,'routes',count,'overlap',len(C&A),len(D&B),'outside',sorted(V-(C|D)),'cut',sorted(cut))
        if count==2:
            D1,=witness((V,E),z,1,k)
            assert D1!=D and b in D1 and D1 not in witness((V,E),x,a,k)
            print('mixed pair rejected: second witness contains',b,'adjacent to',x)
print('FIXED controls PASS')
