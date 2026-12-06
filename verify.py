"""Finite cores used by the reductions. Uses only Python's standard library."""
import itertools
from collections import defaultdict

def triangle(edges, center, fresh):
    a, b = fresh, fresh + 1
    edges.update({tuple(sorted(pair)) for pair in ((center,a),(a,b),(b,center))})
    return a, fresh + 2

def euler(edges, start, reverse=False):
    remaining = defaultdict(set)
    for a,b in edges:
        remaining[a].add(b)
        remaining[b].add(a)
    stack, back = [start], []
    while stack:
        v = stack[-1]
        if not remaining[v]:
            back.append(stack.pop())
        else:
            u = (max if reverse else min)(remaining[v])
            remaining[v].remove(u)
            remaining[u].remove(v)
            stack.append(u)
    path = back[::-1]
    used = [tuple(sorted(edge)) for edge in zip(path,path[1:])]
    assert len(used) == len(edges) and set(used) == edges
    return path

def check_shape(edges, rank):
    degree = defaultdict(int)
    for a,b in edges:
        degree[a] += 1
        degree[b] += 1
    assert len(edges)-len(degree)+1 == rank
    assert max(degree.values()) <= 4

def between(path, first, second):
    pairs = [tuple(sorted(edge)) for edge in zip(path,path[1:])]
    a,b = sorted((pairs.index(first), pairs.index(second)))
    return b-a-1

def main():
    tours = 0
    for k in range(8):
        for bits in itertools.product((0,1),repeat=k):
            edges = {(i,i+1) for i in range(k+2)}
            nxt = k+3
            for i,bit in enumerate(bits, 1):
                if bit:
                    _,nxt = triangle(edges,i,nxt)
            check_shape(edges,sum(bits))
            for root in (0,k+2):
                for order in (False,True):
                    path = euler(edges,root,order)
                    decoded = [between(path,(i-1,i),(i,i+1))//3 for i in range(1,k+1)]
                    assert tuple(decoded)==bits
                    tours += 1
    nested = 0
    for changes in range(33):
        for two_way in (False,True):
            edges = {(1,2),(2,3)}
            if two_way:
                edges.add((0,1))
            tip,nxt = 1,4
            for _ in range(changes):
                tip,nxt = triangle(edges,tip,nxt)
            check_shape(edges,changes)
            for order in (False,True):
                path = euler(edges,0 if two_way else 1,order)
                n = (between(path,(0,1),(1,2)) if two_way else path.index(2)-1)
                assert n==3*changes
                nested+=1
    print(f"{tours} finite Euler tours recovered all independent detour bits (0 to 7 sites).")
    print(f"{nested} finite rooted or two-sided cores recovered 0 to 32 nested changes.")
    print("Every graph passed the cycle-rank and maximum-degree-four checks.")

if __name__=="__main__":
    main()
