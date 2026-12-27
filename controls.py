"""Finite controls. Direct D definition and the edge condition implemented separately."""
from itertools import combinations, product

def link(u,v):
    assert u != v
    return tuple(sorted((u,v)))

def complete(V):
    return {link(x,y) for x,y in combinations(V,2)}

def connected(V,E):
    if not V: return False
    seen={min(V)}
    for _ in V:
        for x,y in E:
            if x in seen and y in V: seen.add(y)
            if y in seen and x in V: seen.add(x)
    return seen == V

def deletion(V,E):
    assert connected(V,E)
    return ([u for u in sorted(V) if not connected(V-{u},{e for e in E if u not in e})],
            [e for e in sorted(E) if not connected(V,E-{e})])

def valid(V,E,k,D):
    if any(not any(v != x and link(v,x) in E for x in D) for v in D): return False
    left={v for v in V-D if all(link(v,x) not in E for x in D)}
    return not any(complete(S)<=E for S in combinations(left,k))

def direct(V,E,k):
    for d in range(len(V)+1):
        for U in combinations(sorted(V),d):
            if valid(V,E,k,set(U)): return d,U
    raise ValueError('does not admit a total set')

def edge_test(V,E,k):
    N={v: {v} for v in V}
    for i,j in E: N[i].add(j); N[j].add(i)
    Cs={U for U in combinations(sorted(V),k) if all(b in N[a] for a,b in product(U,U))}
    Common=Cs.copy()
    rejected=[]
    for a,b in sorted(E):
        choices={U for U in Cs if (N[a]|N[b]).isdisjoint(U)}
        Common &= choices
        if not choices: rejected.append((a,b))
    return rejected, Common, len(Cs)

def two(k,l):
    A=set(range(k)); B={x+k for x in A}
    V=A|B; E=complete(A)|complete(B)
    for i in [0,1]:
        path=[i]+list(range(len(V),len(V)+l-1))+[k+i]
        V.update(path)
        E.update(link(u,v) for u,v in zip(path,path[1:]))
    return V,E

def check(name,G,k,expect,cv=0,ce=0):
    V,E=G
    cuts,bridges=deletion(V,E)
    d,certificate=direct(V,E,k)
    bad,common,count=edge_test(V,E,k)
    assert E and (d>=3)==(not bad)==expect
    assert not common and (len(cuts),len(bridges))==(cv,ce)
    print(name,'k',k,'n',len(V),'m',len(E),'cliques',count,'iota',d,certificate,
          'bad_edges',len(bad),bad[:1],'common',len(common),'cuts',cuts,'bridges',bridges,flush=True)

def first():
    for k in [3,4,5]:
        check('L4',two(k,4),k,True)
        check('L3',two(k,3),k,False)
    V=set(range(3)); E=complete(V)
    assert all(not valid(V,E,3,{x}) for x in V)
    assert valid(V,E,3,{0,1}) and not valid(V,E,3,set())
    assert valid(V,E-{(0,1)},3,set())
    check('K3',(V,E),3,False)
    check('K3-e',(V,E-{(0,1)}),3,False,1,2)
    check('bowtie',(set(range(5)),complete([0,1,2])|complete([0,3,4])),3,False,1,0)
    print('FIRST controls PASS')
if __name__=='__main__': first()
