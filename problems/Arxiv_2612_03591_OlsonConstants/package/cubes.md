# Choosing the first few deletions

This finite lemma is used **only** in the conditional claims of
[descent.md](descent.md). It needs the small-group result through order
128 in [effective.md](effective.md). That result is verified before this
test and does not use it.

Suppose $A$ is a generating free set in $G$ of order $N$ in one of the
specified cases, $|A|=m$, with no elements of order two. Write
$\sigma=\sum A\ne0$, $S(P)$ for the support of all subset sums including
the empty sum, and put
\[
 C(P)=S(P)\cup(\sigma+S(P)).
\]
For each job $(G,m,b)$ the claim is that we can order four distinct
terms of $A$ so that the first $j$ form a set $P_j$ with
\[
 |C(P_j)|=2^{j+1}\qquad (0\le j\le4).
\]
If $b>32$, we can choose these and a fifth term so that also
$|C(P_5)|\ge b$.

## How the bound enters the proof

Let $B=A\setminus P$, $B\ne\varnothing$. For any nonempty proper subset
of $B$ with sum $z$, and any $y\in S(P)$, the sum $z+y$ comes from a
nonempty proper subset of $A$. Hence $z+y$ is neither zero nor $\sigma$,
the latter by complementation. Thus $\sigma-z\notin C(P)$. The two
endpoint sums of $B$ each occur just once by the same argument. In
particular
\[
 |S(B)|+|C(P)|\le N+2.
\]
This is [`Cube.lean`](Cube.lean), `cube_limit`. Along the first four
deletions we can therefore use $N-2,N-6,N-14,N-30$, and when a fifth
term is specified use $N+2-b$. Use this order only as long as the group
stays the same. A deletion leaving a proper subgroup halves the support
exactly, which [descent.md](descent.md) checks separately. None of
these deletions needs to attain the largest loss. All later uses of the
earlier chain need only containment of the remaining positions and the
earlier support budgets.

## Directions and overlap

The axes of a cube will be $\sigma$ and some of the selected terms.
For any list $L$ of axes let $Q$ be its set of subset sums. Changing
signs of axes merely translates $Q$. Call the list independent here if
$|Q|=2^{|L|}$, equivalently there is no nontrivial relation with
coefficients in $\{-1,0,1\}$. In particular any sublist is independent.
Independence in this sense does not assert linear independence over
a field. We identify $x$ and $-x$ as a direction. A free set contains
at most one representative of each direction and never contains zero.
The special direction $\pm\sigma$ can occur among the directions of
$A$. All tests allow this.

For an independent list put
\[
 f(u)=|Q\cap (Q+u)|,\qquad D=Q-Q=\{u:f(u)>0\}.
\]
The new axis $v$ preserves independence exactly when $f(v)=0$.
In this case the new function is
\[
 f_{\rm new}(u)=2f(u)+f(u+v)+f(u-v).
\]
Indeed $Q$ and $Q+v$ are disjoint and one counts ordered pairs by their
two source sets. At the empty list $f$ is the indicator of zero.
For any $v$ the new support size is $2|Q|-f(v)$.

## Four terms

Take two distinct directions $x,y$ from $A$ other than $\pm\sigma$.
Dependence of $(\sigma,x,y)$ occurs exactly when $x+y$ or $x-y$
represents $\pm\sigma$. For independent triples the set $D$ has at
most $3^3=27$ elements. Let $a$ be the number of nonzero directions
in $D$ other than elements of order two. It is at most 13. At least
$m-a$ directions of $A$ are outside $D$. On all admissible outside
directions join $z,w$ if $z+w$ or $z-w$ lies in $D$. Two **nonadjacent**
directions extend the triple to an independent list of five axes, as
is seen by writing out the possible relation. Thus if the conclusion
fails, the outside directions must form a clique of size at least $m-a$.

The routine `lacks_proof` can discard a triple for any of the following
reasons.

* Each outside vertex $z$ has at most $|D|-1$ neighbors. They occur
  among the directions of $z+d$ with $0\ne d\in D$. A greedy coloring
  in increasing numerical order also bounds the clique size.
* For each possible least outside direction $z$ of a clique, enumerate
  cliques among its larger neighbors. There are at most 26 of these.
  The recursive test selects the next least member and intersects with
  its set of larger neighbors. Stop the branch if too few remain.
* Even when there is a clique, the three axes together with $z$ must
  generate $G$ for an actual obstruction. Indeed $D$ is contained in
  the span of the triple, and every other outside member is, up to
  sign, in $z+D$. The test `spans` closes the initial subgroup $\{0\}$
  under each additional generator. It scans the growing list until
  it is closed under addition of that generator.

In particular, if there are more than four nontrivial invariant
factors, no independent triple can be obstructed. For a prime dividing
the first factor the quotient $G/pG$ has dimension the number of factors.
There is an independent triple since after the special axis we can take
a second direction distinct up to sign, and after two independent axes
there are at most four nonzero directions in their difference set up to
sign. Here $m\ge26$.

Now fix the special direction. Form a graph on all nonzero directions
other than the special direction and all elements of order two. Include
every dependent pair as an edge. Include also a pair whenever the
independent triple survived the preceding tests. Failure would imply
a clique of size at least $m-1$ in this graph, allowing for one term in
the special direction. Repeatedly discard vertices with fewer than
$m-2$ active neighbors. If enough vertices remain, color greedily.

There is one more available bound. For an index $r$ dividing the last
invariant factor, last coordinates divisible by $r$ constitute a subgroup
of order $N/r$. When this order is at most 128, at most 16 terms can lie
inside by the earlier small-group check. Thus 16 plus a proper coloring
count on the outside bounds the number of clique members coming from
$A$. The routine `color_external` applies this refinement when needed.
The reported upper bound must be strictly less than $m-1$.

## A fifth term

Take any independent list of five axes as above. Failure of the desired
claim for **every** choice implies that each of the $m$ directions $v$
has
\[
 f(v)\ \ge\ 65-b.
\]
For terms not yet selected this follows from $64-f(v)<b$. For any
of the four actual selected terms, the matching pairs across its two
halves give $f(v)\ge16$, sufficient since $b\ge49$. Only the jobs
with $b>32$ use this test. As $65-b>0$, a failure implies that the
five axes generate the group. In particular more than five invariant
factors are impossible in this branch.

Enumerate independent lists of five directions with at most one
element of order two, using the symmetries below. Keep only those
with at least $m$ eligible directions $v$ (nonzero, of order other
than two, satisfying the displayed inequality) and which generate $G$.

For each possible placement of the special axis, require all other
axes to be eligible as terms. Start a complete graph with loops on
the eligible directions. Delete an ordinary axis in turn from the
list of five. For every eligible $y$ giving an independent list on
reinsertion in that position, recompute the required overlap for
each eligible $z$. If the overlap at $z$ is too small, remove both
orientations of the edge $y,z$. Indeed, if both were from $A$, this
new independent list would also have to satisfy the necessary
inequality. Independence guards against reusing a retained axis.

Iteratively delete vertices with fewer than $m$ remaining compatible
vertices, counting the loop when present. A real set of $m$ directions
survives, including all four ordinary axes. The routine `all_bad`
reports an obstruction if the remaining set is still large enough and
contains those axes. The proof requires that **no** obstruction be
reported. This is a necessary-condition test. It does not assume that
pairwise compatibility suffices to construct a counterexample.

## Enumeration and replay

[`cube.cpp`](cube.cpp) uses mixed radix with last coordinate varying
fastest. It stores a direction as the smaller integer of a pair of
opposites. The finite group of coordinatewise multiplications by units
acts on directions. Sort the orbits by decreasing size then by least
label, and use increasing labels in each orbit. Enumerate increasing
lists. At each step restrict the new direction to the least label in
its orbit under the subgroup fixing every preceding direction. This
loses no case. Among all images of a list take the lexicographically
least sorted one. A smaller image of the next direction fixing its
predecessors would make the sorted list smaller even if later elements
are reordered. Omitting some minimality tests simply allows repetitions.

For the four-term test one must account for the position of the
special direction when assembling the second graph. `mark_triple`
tries each possible placement, requiring any element of order two to
be special. It records all images of the pair under units sending
the special direction to its orbit representative. These are all
the images needed with that special direction. For the fifth-term
test each placement is checked in place since all compatibility
conditions are invariant under the units.

The one packed operation, `Count::many`, tests the overlap after
adjoining the fifth axis to an independent four-axis list. Consecutive
blocks of eight unsigned bytes hold the three rows used in the
recursion. Three periods of each last-coordinate row allow the two
shifted reads. In each lane the prior overlap is at most 16.
Twice the centre plus the other two entries is at most 64.
Adding $128-(65-b)$ cannot carry out of any byte. The high bit then
tests the required inequality. The mask omits padding and points equal
to their own negatives, including zero. Both signs are counted so the
comparison uses $2m$. The test is independent of byte order because
the mask is loaded in the same order. The scalar overlap recursion
uses at most 32 on each valid list. The 32-bit graph masks are only
used with at most 26 neighbors. Counters are signed 64-bit integers.

[`cubes.py`](cubes.py) reruns the required tests. The jobs come from
the independently checked claims, the invariant factors and the target
cardinalities. [`cubes.jsonl`](cubes.jsonl) records the group, $m,b$
and one or two sets of six integers. An empty list for a stage records
the invariant-factor argument above.

* Four-term counts give triples visited, triples reaching the coloring,
  triples marked, the largest final upper bound, $m-1$ and zero.
* Fifth-term counts give lists visited, lists with enough high overlaps,
  those also generating, special placements considered, placements
  surviving the degree test, and unresolved placements.

The verifier requires successful termination and an exact match of
all records. To replay just this part after checking the earlier
inputs use

```sh
python3 -B cubes.py
```

## A second enumeration

[`audit_cubes.py`](audit_cubes.py) imports only the standard library and
uses [`audit_cubes.cpp`](audit_cubes.cpp). It derives the jobs from the
projection table and the claims, then checks the group, size and required
bound in the records. None of the recorded counts is used to decide the
lemma. The program also tests removal, repetition and weakening of a job.

In this enumeration the first coordinate varies fastest. Each direction
is the **larger** of its two labels. To test four terms the second code
takes the special direction first, computes its stabilizer, and enumerates
pairs modulo that stabilizer. It constructs the eight subset sums directly.
To test the outside graph it fixes the largest outside vertex and looks for
a clique in its smaller neighbors, branching on a vertex of minimum degree
with both inclusion and exclusion. It then prunes the graph of pairs at
the special direction and colors it.

To test five terms, sort by decreasing order of the element and then by
decreasing label. Use the prefix stabilizers as before. Compute the
sixteen subset sums for the first four axes, tabulate their differences
and count eligible directions for each last axis by scalar addition.
The full supports of the retained lists and all their replacements are
computed by successive unions. The size after adding a sixth axis is
obtained by counting points outside the original support.

For generation, this code reduces modulo each prime $p$ dividing the
exponent. It keeps the coordinates divisible in order by $p$ and tests
the ordinary matrix rank over $\mathbb F_p$. A generating tuple must
pass all these tests. Conversely a proper subgroup lies in a maximal
subgroup of prime index, which gives a nonzero linear form on a
corresponding $G/pG$ vanishing on the tuple. Hence the two generation
tests are equivalent.

```sh
python3 -B audit_cubes.py
```

For the 111 jobs there are 108 four-term enumerations, three uses of the
rank shortcut at that stage, and 54 five-term enumerations. The primary
enumerator visits 6,944,290 triples and 5,336,172,116 five-axis lists.
Among the latter, 52,881 have enough eligible directions. Exactly 978
of those generate the ambient group. The totals by group are as follows.

| Group | Generating lists | Placements of the special direction |
|---|---:|---:|
| $C_{343}$ | 161 | 805 |
| $C_{345}$ | 212 | 1,060 |
| $C_5\times C_{75}$ | 159 | 795 |
| $C_{399}$ | 13 | 65 |
| $C_{420}$ | 433 | 1,409 |

None of the 4,134 placements survives the degree test. The different
orbit conventions allow the second program to visit a different number
of lists.
