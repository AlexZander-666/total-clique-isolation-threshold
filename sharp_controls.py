from controls import check, complete, link, direct, edge_test, deletion

def overlap(k,h=2):
    A=set(range(k+1)); B={x+k+1 for x in A}
    V=A|B; E=complete(A)|complete(B)
    for i in range(h):
        x=len(V)
        V.add(x)
        E.update({link(x,i),link(x,k+1+i)})
    return V,E

def dist1():
    blocks=[[0],[1,2],[3],[4,5],[6],[7,8]]
    E=set()
    for i in range(6):
        E.update(complete(blocks[i-1]+blocks[i]))
    return set(range(9)),E

def dist3(k):
    A=set(range(k)); B={x+k for x in A}
    x,y,z=2*k,2*k+1,2*k+2
    V=A|B|{x,y,z}
    E=complete(A|{z}) | complete(B)
    E.update([link(x,y),link(x,0),link(y,k)])
    return V,E

def dist4(k):
    A=set(range(k)); B={x+k for x in A}
    x,y,z=2*k,2*k+1,2*k+2
    V=A|B|{x,y,z}
    E=complete(A) | complete(B)
    E.update([link(0,x),link(1,x),link(x,y),link(y,z),link(z,k),link(z,k+1)])
    return V,E

check('D1-alternating',dist1(),3,True)
for k in [3,4,5,6]:
    check('D2-double',overlap(k),k,True)
    check('D2-single',overlap(k,1),k,True,3,2)
    check('D3-single',dist3(k),k,True,4,3)
    check('D4-single',dist4(k),k,True,3,2)
    V,E=overlap(k,1)
    E.add(link(1,k+2))
    assert deletion(V,E)==([],[])
    print('restored with direct edge',k, 'minimum and failed edge',direct(V,E,k),edge_test(V,E,k)[0][:1])
    assert direct(V,E,k)[0]==2
print('SHARP controls PASS')
