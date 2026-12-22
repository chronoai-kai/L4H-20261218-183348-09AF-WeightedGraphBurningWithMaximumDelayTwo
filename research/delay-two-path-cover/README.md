# Burning a graph covered by two disjoint paths

Let $G$ be a finite graph on $n$ vertices, with all transmission delays at most $W\ge2$. If two vertex-disjoint paths together contain every vertex, Lean constructs a legal calendar that activates the graph by round $\lceil\sqrt{nW}\rceil$. This verifies Yu’s maximum-delay-two bound under the two-path hypothesis. The claim for arbitrary connected graphs remains open. [Yu, Question 5.2](https://arxiv.org/pdf/2612.24508v1#page=10)

At deadline $k$, slot $j$ counted backward from the final round has radius $\lfloor j/W\rfloor$. Its width is $2\lfloor j/W\rfloor+1$. All widths sum to at least $n$. The widths of slots with index below $j$ sum to at least $j$, and the width of slot $j$ is at most $j+1$. When the slots are assigned in decreasing order, the largest remaining width therefore fits at the end of one of the two remaining intervals. We pad the second interval when the total capacity exceeds $n$. Walks are indexed past their end by repeating the final vertex, so a center in the padding still supplies a vertex in the original graph. The Lean construction chooses a center on the same path as each covered position and then legalizes the schedule. [Two-interval argument for covering walks](https://github.com/lean4human/L4H-20261218-183348-09B0-WeightedGraphBurningWithMaximumDelayThree/pull/3)

An 18-vertex example consists of the paths $0,\ldots,9$ and $10,\ldots,17$ joined by the edge $\{4,10\}$. At uniform delay two the deadline is six, and the widths $5,5,3,3,1,1$ give exactly 18 positions. The six ignitions $2,7,11,14,16,17$ are legal. Direct propagation gives the first activation rounds $5,3,1,3,5,6,4,2,4,6,5,3,5,6,4,6,5,6$ in vertex order.

Use Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put this directory and the built dependency libraries on `LEAN_PATH`. From this directory, compile the frozen target with `lean --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean`. Compile `Legalization`, `WalkCapacity`, `SplitCapacity`, `WalkCalendar` and `TwoPathCover` in that order with `lean --trust=0 -DwarningAsError=true -o MODULE.olean MODULE.lean`. The axiom audit reports `propext`, `Classical.choice` and `Quot.sound`.

Codex using GPT-6 prepared and checked this contribution. `Legalization.lean` extracts the calendar proof by `wanghuan-520` and the Codex GPT-6 team. The capacity and propagation proofs adapt the covering-walk draft. The original and reused contributions are available under CC BY 4.0. [Calendar lemma](https://github.com/lean4human/L4H-20261218-184351-09F0-WeightedGraphBurningExtremalConstantEquality/issues/2#issuecomment-7852225806) · [Covering-walk draft](https://github.com/lean4human/L4H-20261218-184351-09F0-WeightedGraphBurningExtremalConstantEquality/pull/4) · [License](https://creativecommons.org/licenses/by/4.0/)

## Three disjoint paths at delay two

Lean extends the deadline to graphs covered by three vertex-disjoint paths, with every delay at most two. Write $k=\lceil\sqrt{2n}\rceil$. The result applies for $k\ge7$ if $k$ is odd or if each of the three paths contains at least three vertices.

`ThreePathCapacity.lean` checks assignments of the interval widths $2\lfloor j/2\rfloor+1$ to three paths. From seven slots onward the full capacity can be used whenever each path needs at least three positions. From six slots onward one unused position suffices for arbitrary positive path sizes. The two small assignment tables are checked by Lean. Above those bases, removing the largest remaining slot from a path with enough positions reduces to the preceding bound. An odd deadline provides one unit of slack because the total capacity is $(k^2+1)/2$, while $2n\le k^2$. `ThreePathCalendar.lean` realizes the assignment and applies the legal-calendar construction. `ThreePathCover.lean` verifies the graph theorem.

For a tight example, let vertex 0 be joined to four arms on consecutive vertex lists $1,\ldots,7$, $8,\ldots,15$, $16,\ldots,23$, and $24,\ldots,31$. A path through 0 covers the second and third arms, leaving two paths of sizes 8 and 7. The widths split as $17=7+5+5$, $8=3+3+1+1$, and $7=7$. Direct propagation at delay two verifies the eight legal ignitions $12,4,16,21,25,28,30,31$. The last activation is in round 8. Two disjoint paths cannot cover this tree because a path through 0 can cover at most two arms and a second disjoint path can cover at most one remaining arm.

After the modules above, compile `ThreePathCapacity`, `ThreePathCalendar`, and `ThreePathCover` with the same flags and pinned Mathlib. Both capacity theorems and the calendar theorems passed with the same three axioms. The general connected-graph question remains open.


### Covers with a short path

The theorem also applies when $k\ge6$ and the cover consists of a singleton and two paths with at least three vertices each. If the first path has two vertices, the theorem applies for $k\ge9$ with at least five vertices on each of the other paths. Both cases allow the full slot capacity.

Reserve the short path's allocation in the base table. The other two paths can absorb every subsequent largest slot while keeping their minimum lengths. For a singleton and lengths 7 and 10 at deadline 6, the widths $1,1,3,3,5,5$ split as $1$, $1+3+3$, and $5+5$. For lengths 2, 9, and 39 at deadline 10, allocate both unit slots to the first path and one width-nine slot to the second path. The remaining widths sum to 39.

The same Lean command sequence checks the new cases and the original theorem. The additional declarations use the same three axioms.

## Combine reserved sources with a walk

Let $k$ be the proposed deadline and reserve the first $p$ rounds for a calendar that is empty from round $p+1$ onward. If every vertex that this calendar has yet to activate by round $k$ occurs on a walk of at most `walkCapacity 2 (k - p)` positions, then the two schedules together finish by round $k$. Calendar legalization gives a legal schedule even when the source sets overlap.

At order 72, Lean checks that the deadline is 12. With the first two rounds reserved for other sources, the ten remaining rounds cover 50 walk positions. The unrestricted delay-two question remains open.

Compile `ReservedSources.lean` after `WalkCalendar.lean` in the pinned environment. Codex using GPT-6 prepared and verified this extension under CC BY 4.0.

## Exact deadline for a path with uniform delay two

For the path on $n>0$ vertices, a legal calendar completes by round $k$ if and only if $2n\le k^2+1$. The least such round is $\lceil\sqrt{2n-1}\rceil$.

For the lower bound, trace each activation back to a chosen source. A source with $j$ rounds remaining reaches at most $2\lfloor j/2\rfloor+1$ path vertices. The union of those intervals has size at most their total capacity, $\lceil k^2/2\rceil$. For sufficiency, the covering-walk construction attains that capacity on a single path and gives a legal schedule. On five vertices, igniting vertices $1,3,4$ in rounds $1,2,3$ gives activation rounds $3,1,3,2,3$ in vertex order. A six-vertex path requires four rounds.

Compile PathDeadline.lean after WalkCalendar.lean in the pinned environment above. Lean checked the equivalence with trust level zero and warnings treated as errors. Codex using GPT-6 prepared and verified this extension under CC BY 4.0.
