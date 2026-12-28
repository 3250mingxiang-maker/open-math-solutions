"""Independent Python implementation of the pivot passes. Requires no native library."""
if not __debug__:
    raise RuntimeError("assertions required")

from functools import lru_cache
from replay import pivot_image
from small_triples import canonical, inverse, rotations
from collections import defaultdict
from itertools import combinations


@lru_cache(maxsize=200000)
def eliminable(w):
    return any(w.count(c) + w.count(-c) == 1 for c in w)


def learn(search):
    words, ids = zip(*search.base)
    if words[0] != ():
        raise ValueError("Missing identity")
    for i, p in enumerate(words):
        if not eliminable(p):
            continue
        classes = {}
        for j, w in enumerate(words):
            if j == i:
                continue
            z = pivot_image(p, w)
            if z in classes:
                k = classes[z]
                search.add(-ids[i], -ids[k], ids[j])
                if k:
                    search.add(-ids[i], -ids[j], ids[k])
            else:
                classes[z] = j


def conditionals(words, pos):
    """Produce the first nonempty group of violated implications in this model."""
    false = sorted(set(range(1, len(words))) - set(pos))
    def choices(source):
        return sorted((len(source[i]), i) for i in pos
                      if len(source[i]) < 24 and eliminable(source[i]))
    for _, first in choices(words):
        source = words
        pick = first
        premises = []
        for depth in range(7):
            premises.append(pick)
            source = [pivot_image(source[pick], w) for w in source]
            known = {(): 0}
            for i in pos:
                known.setdefault(source[i], i)
            found = []
            for i in false:
                if source[i] in known:
                    extra = known[source[i]]
                    found.append((i, premises + ([extra] if extra else [])))
            if found:
                return found
            todo = choices(source)
            if not todo:
                break
            pick = todo[0][1]
    return []


def fast_refine(search):
    words, ids = zip(*search.base)
    lookup = {i: j for j, i in enumerate(ids) if j}
    for iteration in range(100000):
        if search.solver.solve() is False:
            return iteration
        pos = [lookup[i] for i in search.solver.get_model() if i in lookup]
        found = conditionals(words, pos)
        if not found:
            search.slow += 1
            slow_refine(search)
        for i, p in found:
            search.add(ids[i], *(-ids[t] for t in p))
    raise RuntimeError("Refinement limit")


def slow_refine(self):
    model=set(self.solver.get_model())
    pos={w:frozenset([i]) for w,i in self.base if i in model and w}
    goal={w:i for w,i in self.base if i not in model}
    for rnd in range(24):
        groups=defaultdict(list)
        # Cancellation of common prefixes of arbitrary rotations/inverses.
        # Try short-overlap consequences as well as Dehn shortening.
        for w,p in pos.items():
            if len(w)>24:continue
            for r in sorted(rotations(w)):
                for k in range(1,len(w)+1):
                    if k*2>=len(w)-3 or k>=3:
                        groups[r[:k]].append((r[k:],p))
        best={}
        for entries in groups.values():
            for (x,p),(y,q) in combinations(entries,2):
                if len(x)+len(y)>max(9,min(16,5+rnd)): continue
                if x and y and (x[0]==y[0] or x[-1]==y[-1]):continue
                z=canonical(x+inverse(y))
                if z in goal:
                    self.add(goal[z],*(-i for i in sorted(p|q)))
                    return
                if z and z not in pos and (z not in best or len(p|q)<len(best[z])):
                    best[z]=p|q
        if not best:break
        for z in sorted(best,key=lambda z:(len(z),len(best[z])))[:60]:
            pos[z]=best[z]
        if len(pos)>500:break
    raise RuntimeError('No implication found')
