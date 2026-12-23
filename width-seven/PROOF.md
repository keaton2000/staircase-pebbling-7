# Proof guide

## Coordinates and the game

Column j, counted from one, has i−k = p+j−1 at a lattice point (i,k). The transverse coordinates i+k are 2,4,6 in a narrow column and 7,5,3,1 in a wide one. Label row r, counted from zero in that order, by 4j+r. Narrow columns have no row 3. The transverse coordinates of two points in consecutive columns differ in absolute value by one exactly when their row indices sum to 2 or 3. This gives the edge rule. Grid.lean proves the bijection and the edge equivalence. AllLengths.lean transports reachability by mapping each occurrence in a list, preserving permutations and every move.

## Upper bounds

The game permits different sequences for different targets. Thus if two strips overlap and their solvable placements agree on the shared columns, their union solves the whole graph. One plays the sequence in the piece containing the target, leaving all extra pebbles alone. Moving the start past k columns changes p to (p+k) mod 2. Glue.lean proves this rule, including disjoint concatenation.

For a primed strip of length 7+4t, place singles in the outer rows of columns 2 and 6+4t, and four pebbles in the central row of columns 4,8,…,4+4t. There are 8+4t pebbles. The first and last four columns each form a solvable piece. Between consecutive stacks the five columns including both stacks form another solvable piece. The move sequences for all their targets are checked in Pieces.lean as head7, mid7 and cap7. The shared stack is counted only once. Theorem prime7 in Upper.lean proves this construction by induction.

Write P for that variable primed piece. Write Uj and Vj for the finite unprimed and primed witnesses of length j. The following concatenations have the asserted sizes for n ≥ 15. Choose the length of P by subtraction.

| n mod 4 | Unprimed | Primed |
|---|---|---|
| 0 | U5 P | P U5 |
| 1 | U5 P U5 | V6 P |
| 2 | U7 P | P U7 |
| 3 | U7 P U5 for n ≥ 19, U5 V10 for n=15 | P |

For example, U5, U7 and V6 use 6, 8 and 7 pebbles. U5 V6 solves the unprimed strip of length 11 with 13. U7 V6 solves the one of length 13 with 15. The file Pieces.lean also supplies direct witnesses at both lengths. Final.lean combines the finite witnesses and the general ones.

## Projection to intervals

Represent a placement as a list A of columns, each a sorted list of row indices. Augment the graph by attaching one helper vertex to every ordinary vertex of the first column and another to every ordinary vertex of the last. Only ordinary vertices are targets. Write Possible(p,l,A,r) for solvability with l and r pebbles on these helpers and the canonical list conditions in Bridge.lean. For lower bounds, allowing inert entries at unused row labels in the enumeration is harmless. Every actual distribution is included by group_rows, and the checker only tests genuine targets.

Deleting the first column of size c changes the left supply to floor(l/2)+c and flips p. To see this, project every intermediate state by that same rule. A move from the old helper to the deleted column leaves the projected count unchanged. A move back decreases it. Skip both kinds of moves, retaining any surplus. Moves between the deleted column and its successor can be simulated on the new helper, and moves farther inside are unchanged. This proves reachability of every retained target. The symmetric right contraction leaves p unchanged. Fold.lean formalizes the simulation, including permutations of the initial bag.

Write R([])=0 and R(b::B)=|b|+floor(R(B)/2). Then R(B) is the right helper supply after discarding suffix B of a graph with an initially empty right helper. The analogous left fold gives the supply after discarding a prefix. Thus a single unreachable target in a contracted interval rules out a proposed global placement.

## A lower bound valid at every cut

Write D(A) for the number of pebbles in A minus its length in columns. We prove by strong induction that whenever Possible(p,l,A,0) holds and p is 0 or 1,

    D(A) ≥ V(p, length(A) mod 4, l, R(A)).

In Lower.lean, V is floor(r/2) − floor(l/2) plus a correction. The correction is zero for l ≥ 8, and −1 for l < 8 and r ≥ 8. Otherwise use entry 256p+64m+8l+r of the zero-indexed array bonus, where m is the remaining length modulo four. This table is a proposed inequality whose validity is checked in the proof.

Suppose A=b::B. Set c=|b|, y=R(B), x=floor(l/2)+c, r=c+floor(y/2), and m′=(m+3) mod 4. The next orientation is p′=1−p. If l ≥ 8 or r ≥ 8, lemma large proves

    V(p,m,l,r) ≤ c−1 + V(p′,m′,x,y).

Since D(A)=c−1+D(B), this proves the nonempty case in that range by induction. For the empty list r=0, and when l ≥ 8 the bound is nonpositive.

For smaller supplies, Tables.lean checks all 2 × 4 × 8 × 8 = 512 starting states. The traversal maintains the goal D(A)+s ≥ 0 for the current remainder. Initially s=−V. Enumerate c=0,…,r. For each c, the only possible y are 2(r−c) and 2(r−c)+1. The new credit is z=s+c−1. If z+V(p′,m′,x,y) ≥ 0 the induction hypothesis on B proves the goal. Otherwise enumerate every nondecreasing list of c row indices. For each such choice, either disprove it by contraction or continue the traversal with credit z.

A character of code point 256+u selects a descent if u=0. Otherwise it requests a trailing interval of floor(u/64) exposed columns and target label 4+(u mod 64), relative to that interval. Walk.lean checks the failure with the projected supplies and orientation. Weight.lean verifies that a directed move cannot increase the chosen weight sum. Cache.lean justifies reuse of previously proved failures. The move search terminates because each move decreases the bag length by one.

The checker tests an empty remainder whenever its length constraints permit it, m=0 and r=0. It still processes the nonempty continuations when permitted. Missing instructions, unresolved branches at depth 22 and unsuccessful exclusions cause rejection. Check.lean proves the traversal sound and Basic.lean applies it in the induction. The limit 22 applies to one induction step and imposes no restriction on n.

## Sharp lower bounds

For an ordinary placement both helpers start empty. To prove D(A) ≥ k take s=−k, fix the orientation and length residue and use the preceding inequality whenever it suffices. For r ≥ 8 it already gives at least 3. The End files handle outstanding small supplies with the same checked traversal. The lower length limit excludes premature empty remainders. An optional finite upper limit allows the traversal to stop once all columns are accounted for. In particular End0_15 and End0_17 settle the odd unprimed lengths in their two residue classes from 15 and 17 onward. Length two uses direct enumeration on the ordinary graph in Direct.lean because helper moves can be too generous.

Theorem exact7 combines both bounds on the labelled graph. The final theorems in AllLengths.lean transfer them to the original lattice and prove that no further unprimed exceptions occur for n ≥ 10.
